"""Finite checks for S5Review.md, using only the Python standard library.

The worlds are labelled, accessibility is universal, and world 1 is the
designated point. Assign p and q independently at each world. Indices in
Python start at zero. No solver, external input or network is used.
"""
from itertools import product

# Tuples form an NNF syntax tree. A literal gives the bit number and polarity.
L0 = ("lit", 0, False)
P = ("lit", 0, True)
L1 = ("and", P, ("lit", 1, False))
L2 = ("and", P, ("lit", 1, True))
FIRST = ("and", L0, ("dia", L1))
SECOND = ("and", L1, ("dia", L2))
A2 = ("and", L0, ("box", ("or", ("or", L2, FIRST), SECOND)))
FLAT = ("and", L0, ("and", ("dia", L1), ("dia", L2)))


def degree(formula):
    """Caridroit et al., AAAI 2017, Definition 2 on NNF inputs."""
    tag, *args = formula
    if tag == "lit":
        return 0
    if tag == "box":
        return degree(args[0])
    if tag == "dia":
        return 1 + degree(args[0])
    if tag == "and":
        return degree(args[0]) + degree(args[1])
    if tag == "or":
        return max(degree(args[0]), degree(args[1]))
    raise ValueError(tag)


def holds(formula, worlds, i):
    """Evaluate each modal quantifier over every world, including i itself."""
    tag, *args = formula
    if tag == "lit":
        return worlds[i][args[0]] == args[1]
    if tag in ("box", "dia"):
        quantifier = all if tag == "box" else any
        return quantifier(holds(args[0], worlds, j) for j in range(len(worlds)))
    if tag == "and":
        return holds(args[0], worlds, i) and holds(args[1], worlds, i)
    if tag == "or":
        return holds(args[0], worlds, i) or holds(args[1], worlds, i)
    raise ValueError(tag)


def two_world_expansion(worlds):
    """Write out the four-variable propositional formula independently."""
    (p1, q1), (p2, q2) = worlds
    d1 = (p1 and not q1) or (p2 and not q2)
    d2 = (p1 and q1) or (p2 and q2)
    c1 = (p1 and q1) or (not p1 and d1) or (p1 and not q1 and d2)
    c2 = (p2 and q2) or (not p2 and d1) or (p2 and not q2 and d2)
    return not p1 and c1 and c2


def count(k):
    if k < 1:
        raise ValueError("A pointed model must be nonempty")
    types = tuple(product((False, True), repeat=2))
    total = 0
    for worlds in product(types, repeat=k):
        value = holds(A2, worlds, 0)
        if value != holds(FLAT, worlds, 0):
            raise AssertionError(("flattening", worlds))
        if k == 2 and value != two_world_expansion(worlds):
            raise AssertionError(("propositional expansion", worlds))
        total += value
    # Two choices at the root. Among the remaining worlds, both (1,0)
    # and (1,1) must appear. Count the possibilities by inclusion-exclusion.
    expected = 2 * (4**(k - 1) - 2 * 3**(k - 1) + 2**(k - 1))
    if total != expected:
        raise AssertionError(("inclusion-exclusion", k, total, expected))
    return total


def main():
    degrees = degree(A2), degree(FLAT)
    if degrees != (1, 2):
        raise AssertionError(degrees)
    print("dd(A2) = 1, dd(flat) = 2")
    print("worlds  assignments  satisfying")
    for k in range(1, 5):
        print(f"{k:6}  {4**k:11}  {count(k):10}")


if __name__ == "__main__":
    main()
