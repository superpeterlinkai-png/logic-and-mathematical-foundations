"""Audit finite, anchored joint readings. Python 3.10+, standard library.
Formulas are JSON trees, never executable input. See docs/methods/Checks.md.
"""
import argparse
import itertools
import json
import sys
from pathlib import Path
from transversals import block

def require(ok, reason):
    if not ok:
        raise ValueError(reason)

def keys(obj, required, optional=()):
    require(isinstance(obj, dict) and set(required) <= set(obj) <= set(required) | set(optional),
            f"expected keys {required} with optional {optional}")

def distinct(items, label, limit):
    require(isinstance(items, list) and 0 < len(items) <= limit and
            all(isinstance(s, str) and s.strip() for s in items) and len(set(items)) == len(items),
            f"{label}: expected 1..{limit} distinct names")

def formula(expr, names):
    if isinstance(expr, str) and expr in names:
        return lambda w: w[expr]
    if isinstance(expr, bool):
        return lambda w: expr
    require(isinstance(expr, list) and expr and isinstance(expr[0], str), f"unknown formula {expr!r}")
    op, *xs = expr
    require(op in ("not", "and", "or", "if", "iff") and
            (len(xs) == 1 if op == "not" else len(xs) == 2), f"bad operator or arity: {expr}")
    fs = [formula(x, names) for x in xs]
    if op == "not":
        return lambda w: not fs[0](w)
    a, b = fs
    if op == "and":
        return lambda w: a(w) and b(w)
    if op == "or":
        return lambda w: a(w) or b(w)
    if op == "if":
        return lambda w: not a(w) or b(w)
    return lambda w: a(w) == b(w)

def vectors(n):
    return {''.join(t) for t in itertools.product("01", repeat=n)}

def env(names, row):
    return dict(zip(names, (x == "1" for x in row), strict=True))

def rows(model, obs, context=True):
    keys(model, ["atoms","laws","observe"])
    atoms = model["atoms"]
    distinct(atoms, "atoms", 12)
    require(isinstance(model["laws"], list), "laws must be a list")
    keys(model["observe"], obs)
    laws = [formula(context, atoms)] + [formula(x, atoms) for x in model["laws"]]
    read = [formula(model["observe"][x], atoms) for x in obs]
    out = {}
    for raw in sorted(vectors(len(atoms))):
        w = env(atoms, raw)
        if all(f(w) for f in laws):
            v = ''.join("1" if f(w) else "0" for f in read)
            out.setdefault(v, raw)
    return out

def first(s):
    return min(s, default=None)

def status(every, some):
    require(not every or some, "inconsistent classification")
    return "all" if every else ("some" if some else "none")

def classify(lo, hi, a, b, rest):
    # Reading.every_support, some_support, every_change, some_change.
    robust = bool(lo & a) and not ((hi & a) - b)
    possible = not ((lo & a) - b) and bool(hi & a & b)
    return {"support": status(robust, possible),
            "withdraw": {k: status(robust and bool((lo & r) - b),
                                    possible and bool((hi & r) - b - a))
                         for k,r in rest.items()}}

def concrete(t, a, b, rest, premises):
    pos = t & a
    bad = pos - b
    out = {"status": "empty_model" if not t else "empty_antecedent" if not pos else
           "counterexample" if bad else "supported",
           "witness": first(pos & b), "counterexample": first(bad)}
    if pos and not bad:
        out["after_withdrawal"] = {k:first((t & r)-b) for k,r in rest.items()}
        # Each undesirable row must be excluded by a retained premise.
        # Full live support ensures every weaker premise set remains live.
        out["minimal_supports"] = ordered(block(
            [{k for k,v in premises.items() if x not in v} for x in sorted(t-b)]))
    return out

def ordered(sets):
    return sorted((sorted(s) for s in sets), key=lambda s:(len(s),s))

def gap(x, other, obs):
    diffs = [{obs[i] for i,v in enumerate(x) if y[i]!=v} for y in sorted(other)]
    return {"row":x, "smallest_distinguishing_set":ordered(block(diffs))[0]}

def audit(job):
    keys(job, ["observations","cases","models"])
    obs = job["observations"]
    distinct(obs, "observations", 10)
    universe = vectors(len(obs))
    def table(xs):
        require(isinstance(xs, list) and all(isinstance(x,str) and x in universe for x in xs)
                and len(set(xs)) == len(xs), "invalid/duplicate row")
        return set(xs)
    def truth(e):
        f = formula(e, obs)
        return {x for x in universe if f(env(obs,x))}
    cases = job["cases"]
    require(isinstance(cases,list) and 1 <= len(cases) <= 12, "expected 1..12 cases")
    mods = job["models"]
    require(isinstance(mods,dict) and mods and all(k.strip() for k in mods), "missing models")
    shared = None
    for model in mods.values():
        keys(model, ["atoms","laws","observe"])
        if shared is None:
            shared = model["atoms"]
        require(model["atoms"] == shared, "contexts require a common ordered atomic vocabulary")
    result, fails, empty, invalid = {}, {}, set(), set()
    for c in cases:
        keys(c, ["id","anchor","required","allowed","premises","goal","context"])
        key = c["id"]
        require(isinstance(key,str) and key.strip() and key not in result, "case id missing or duplicate")
        require(isinstance(c["anchor"],str) and c["anchor"].strip(), "missing source/context")
        lo,hi = table(c["required"]),table(c["allowed"])
        require(lo <= hi, f"{key}: required rows outside allowed set: {sorted(lo-hi)}")
        require(isinstance(c["premises"],dict) and len(c["premises"]) <= 12 and
                all(k.strip() for k in c["premises"]), "expected up to 12 named premises")
        ps = {k:truth(e) for k,e in c["premises"].items()}
        a = universe.intersection(*ps.values())
        b = truth(c["goal"])
        rest = {k:universe.intersection(*(v for i,v in ps.items() if i!=k)) for k in ps}
        entry = {"anchor":c["anchor"],"bounds":classify(lo,hi,a,b,rest),
                 "lower_witness":first(lo & a & b), "upper_counterexample":first((hi & a)-b),
                 "candidates":{}}
        result[key] = entry
        for name,model in mods.items():
            trace = rows(model, obs, c["context"])
            t = set(trace)
            lost, added = lo - t, t - hi
            if lost or added:
                fails.setdefault(name,set()).add(key)
            else:
                fails.setdefault(name,set())
            inf = concrete(t,a,b,rest,ps)
            if not t:
                empty.add(name)
            if inf["status"] != "supported":
                invalid.add(name)
            entry["candidates"][name] = {
                "within_bounds":not lost and not added,
                "models": trace, "lost":sorted(lost), "added":sorted(added),
                "lost_example":gap(min(lost),t,obs) if lost else None,
                "added_example":gap(min(added),hi,obs) if added else None,
                "inference":inf}
    ok = sorted(n for n,fail in fails.items() if not fail)
    # A set hitting the failed contexts of every candidate rules them all out.
    core = None if ok else ordered(block(fails.values()))[0]
    return {"observations":obs, "cases":result, "uniform_candidates":ok,
            "inhabited_candidates":sorted(set(ok)-empty),
            "supporting_candidates":sorted(set(ok)-invalid),
            "smallest_joint_conflict":core}

def no_duplicates(pairs):
    require(len(dict(pairs)) == len(pairs), "duplicate JSON key")
    return dict(pairs)

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("input",type=Path)
    p.add_argument("--strict",action="store_true",help="require one common nonempty candidate meeting all row bounds")
    p.add_argument("--require-support",action="store_true",help="also require live support for all inferences")
    args = p.parse_args()
    try:
        result=audit(json.loads(args.input.read_text(encoding="utf8"),object_pairs_hook=no_duplicates))
    except (ValueError,OSError,RecursionError) as exc:
        p.error(str(exc))
    print(json.dumps(result,indent=2,ensure_ascii=False))
    if args.require_support:
        return int(not result["supporting_candidates"])
    return int(args.strict and not result["inhabited_candidates"])

if __name__ == "__main__":
    sys.exit(main())
