"""Minimal transversals of finite hypergraphs. Input: JSON array of arrays."""
import json, sys, itertools
from pathlib import Path

def minimal(sets):
    acc=[]
    for s in sorted(set(map(frozenset,sets)),key=lambda x:(len(x),sorted(x))):
        if not any(t<=s for t in acc): acc.append(s)
    return acc

def block(routes):
    """Incremental transversal construction, for small positive families."""
    cuts=[frozenset()]
    for r in minimal(routes):
        cuts=minimal(y for c in cuts for y in ([c] if c&r else [c|{x} for x in r]))
    return cuts

def report(routes):
    routes=minimal(routes)
    cuts=block(routes)
    assert set(block(cuts))==set(routes)
    for row in cuts:
        assert all(row&r for r in routes)
        assert all(any(row&r=={x} for r in routes) for x in row)
    return {'supports':list(map(sorted,routes)),'cuts':list(map(sorted,cuts))}

def verify():
    for n in range(4):
        vs=set(range(n))
        candidates=[frozenset(q) for k in range(n+1) for q in itertools.combinations(vs,k)]
        for m in range(1<<len(candidates)):
            h=[r for i,r in enumerate(candidates) if m>>i&1]
            assert set(block(h))==set(minimal(d for d in candidates if all(d&e for e in h)))
    print("Verified all 278 hypergraphs on 0 to 3 labelled vertices.")

if __name__=="__main__":
    if len(sys.argv)==1:
        verify()
    else:
        print(json.dumps(report(json.loads(Path(sys.argv[1]).read_text(encoding='utf8'))),ensure_ascii=False,indent=2))
