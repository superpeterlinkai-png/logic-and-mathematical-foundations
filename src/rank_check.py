"""Reproduce the three finite checks in ContextRank.md, §6.

Run with Python 3 and the standard library. The reference procedure uses
simultaneous batches and extents. Only the subset procedure uses bit masks
to encode the antecedent and consequent as sets of positive attributes.
"""

from collections import deque
from itertools import combinations, product


def check(condition, *case):
    """Keep checks active under python -O, and identify a failing instance."""
    if not condition:
        raise AssertionError(case)


def object_rank(objects, rules):
    """Return None on incompatibility, otherwise (ranks, validity)."""
    remaining = set(objects)
    ranks = {}
    level = 0
    while remaining:
        batch = {
            x for x in remaining
            if all(x not in left or x in right for left, right in rules)
        }
        if not batch:
            return None
        ranks.update((x, level) for x in batch)
        remaining -= batch
        rules = [(a, b) for a, b in rules if not batch & a]
        level += 1
    # Any surviving rule has empty antecedent and defeats the older validity test.
    return ranks, not rules


def holds(ranks, left, right):
    """Check the entire minimum-rank tie, including the empty antecedent case."""
    if not left:
        return True
    level = min(ranks[x] for x in left)
    return all(x in right for x in left if ranks[x] == level)


def subset_rank(m, rows, rules):
    """Decremental upward propagation and incremental downward marking, §2.1."""
    bits = [1 << i for i in range(m)]
    subsets = range(1 << m)
    outputs = {}
    for a, b in rules:
        outputs[a] = outputs.get(a, 0) | b

    # inputs[b][x] counts live inputs of the OR at x for conclusion bit b.
    inputs = {b: [0] * len(subsets) for b in bits}
    blocked = [0] * len(subsets)
    for x in subsets:
        for b in bits:
            local = bool(outputs.get(x, 0) & b)
            inputs[b][x] = local + sum(
                inputs[b][x ^ a] > 0 for a in bits if x & a
            )
            if not x & b and inputs[b][x]:
                blocked[x] += 1

    ranks = {}
    marked = set()
    frontier = {x for x in rows if blocked[x] == 0}
    level = 0
    while frontier:
        ranks.update((x, level) for x in frontier)
        level += 1
        stack = list(frontier)
        frontier = set()
        revoked = deque()
        # The full subset lattice participates, but only actual rows start a batch.
        while stack:
            x = stack.pop()
            if x in marked:
                continue
            marked.add(x)
            stack.extend(x ^ a for a in bits if x & a)
            revoked.extend((x, b) for b in bits if outputs.get(x, 0) & b)

        while revoked:
            x, b = revoked.popleft()
            inputs[b][x] -= 1
            if inputs[b][x] == 0:
                if not x & b:
                    blocked[x] -= 1
                    if blocked[x] == 0 and x in rows:
                        frontier.add(x)
                revoked.extend((x | a, b) for a in bits if not x & a)
    if len(ranks) != len(rows):
        return None
    return ranks, outputs.keys() <= marked


def check_subsets():
    count = 0
    for m in range(3):
        masks = range(1 << m)
        for selection in range(1, 1 << len(masks)):
            rows = {x for x in masks if selection & (1 << x)}
            ext = {a: {x for x in rows if x & a == a} for a in masks}
            for size in range(4):
                for rules in combinations(product(masks, repeat=2), size):
                    expected = object_rank(rows, [(ext[a], ext[b]) for a, b in rules])
                    actual = subset_rank(m, rows, rules)
                    check(actual == expected, m, rows, rules, expected, actual)
                    count += 1
    return count


def gate_options(i):
    return [True, False] + [
        (op, x, y) for op in ("and", "or") for x in range(i) for y in range(i)
    ]


def circuit(gates):
    """Evaluate directly while independently building the requirement table."""
    values = []
    slots = []
    for i, gate in enumerate(gates):
        if isinstance(gate, bool):
            values.append(gate)
            if not gate:
                slots.append((i, set()))
        else:
            op, x, y = gate
            if op == "or":
                values.append(values[x] or values[y])
                slots.append((i, {x, y}))
            else:
                values.append(values[x] and values[y])
                slots.extend([(i, {x}), (i, {y})])
    return values[-1], slots


def check_circuits():
    count = 0
    for n in range(1, 5):
        for gates in product(*(gate_options(i) for i in range(n))):
            value, base = circuit(gates)
            output = n - 1
            for guard in (output, 2 * n):
                slots = list(base)
                if guard != output:
                    # Chain c_0,...,c_n occupies object numbers n,...,2n.
                    slots.extend((i, {i - 1}) for i in range(n + 1, 2 * n + 1))
                rules = []
                for x, candidates in slots:
                    group = candidates or {guard}
                    rules.append(({x} | group, group - {x}))
                result = object_rank(range(guard + 1), rules)
                if guard == output:
                    check((result is not None) == value, "feedback", gates, result)
                    check(result is None or result[1], "validity", gates, result)
                else:
                    check(result is not None and result[1], "promise", gates, result)
                    answer = holds(result[0], {output, guard}, {output})
                    check(answer == value, "clock", gates, result)
                count += 1
    return count


def check_relations():
    """Check every incidence relation E at the level of the table in §5.1."""
    count = 0
    for n in (1, 2, 3):
        source, reference, aggregate = n, n + 1, n + 2
        for relation in range(1 << (n * n)):
            columns = [
                {i for i in range(n) if relation & (1 << (i * n + j))}
                for j in range(n)
            ]
            for z in (source, aggregate):
                rules = [({z} | col, {z}) for col in columns]
                rules.extend(({i, aggregate}, set(range(n))) for i in range(n))
                rules.append(({source, reference}, {source}))
                result = object_rank(range(n + 3), rules)
                if z == source:
                    check(result is not None and result[1], "promise", n, relation)
                    expected = {i: int(any(i in col for col in columns)) for i in range(n)}
                    expected.update({source: 0, reference: 1, aggregate: 1 + bool(relation)})
                    check(result[0] == expected, "ranks", n, relation, result)
                    answer = holds(result[0], {reference, aggregate}, {reference})
                    check(answer == bool(relation), "query", n, relation, result)
                else:
                    check((result is None) == bool(relation), "cycle", n, relation, result)
                    check(result is None or result[1], "validity", n, relation, result)
                count += 1
    return count


def main():
    counts = (check_subsets(), check_circuits(), check_relations())
    check(counts == (10502, 3380, 1060), "case counts", counts)
    print("subsets=%d circuits=%d relations=%d" % counts)
    print("PASS total=%d" % sum(counts))


if __name__ == "__main__":
    main()
