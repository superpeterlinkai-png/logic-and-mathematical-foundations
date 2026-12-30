"""Find every inclusion-minimal set of observations for finite FDE samples.
Each input value is a string of two bits, positive evidence then negative.
Labels use the same encoding. See Separation.md. No external packages.
"""
import json, sys, itertools
from pathlib import Path
from transversals import minimal, block

VALUES = ('00','10','01','11')

def obligations(samples, signs, exact=True):
    keys = {s[1:] for s in signs}
    if any(len(s)<2 or s[0] not in '+-' for s in signs):
        raise ValueError('A literal must start with + or -')
    rows = {}
    for i,(valuation,label) in enumerate(samples):
        if any(valuation[k] not in VALUES for k in keys):
            raise ValueError('Non-binary evidence')
        if (exact and label not in VALUES) or (not exact and label not in ('0','1')):
            raise ValueError('Bad label')
        for flip in range(2 if exact else 1):
            mask = frozenset(s for s in signs
                if int(valuation[s[1:]][(s[0]=='-') ^ flip]) != flip)
            want = int(label[flip]) ^ flip
            rows.setdefault((mask,want),(i,'mirror' if flip else 'input'))
    return rows

def solve(samples, signs, *, exact=True, group=False):
    """Set group=True to pay once per atom, False to pay for each sign."""
    signs = set(signs)
    def key(x): return x[1:] if group else x
    tab = obligations(samples,signs,exact)
    good = {v:k for (v,b),k in tab.items() if b}
    bad = {v:k for (v,b),k in tab.items() if not b}
    edges = {}
    for v,lo in good.items():
        for w,hi in bad.items():
            edge = frozenset(map(key,v-w))
            if not edge:
                return {'supports':[], 'obstruction':[lo,hi], 'solutions':[]}
            edges.setdefault(edge,(lo,hi))
    supports = block(edges)
    answers = []
    for support in supports:
        view = {x for x in signs if key(x) in support}
        clauses = minimal(v & view for v in good)
        for (r,b) in tab:
            if any(c <= r for c in clauses) != bool(b):
                raise AssertionError('wrong output')
        witness = {k:next(pair for e,pair in edges.items() if e & support == {k})
                   for k in sorted(support)}
        answers.append({'view':sorted(support),'dnf':[sorted(c) for c in clauses],
                        'drop_witness':witness})
    return {'supports':[sorted(s) for s in supports], 'solutions':answers}

def predict(samples, signs, point):
    """Possible two-bit outputs. The two tests on one point must agree."""
    rows = list(samples)
    return [b for b in VALUES if solve(rows+[(point,b)],signs)['supports']]
def powers(x):
    return [frozenset(s) for k in range(len(x)+1) for s in itertools.combinations(x,k)]

def truth_tables(X,L):
    # Independent closure under all binary conjunctions and disjunctions.
    full = {('10',)*len(X),('01',)*len(X)}
    for s in L:
        full.add(tuple(v[s[1:]][::1 if s[0]=='+' else -1] for v in X))
    while True:
        next_set = full.copy()
        for u,w in itertools.product(full,repeat=2):
            for p,n in ((min,max),(max,min)):
                next_set.add(tuple(p(a[0],b[0])+n(a[1],b[1]) for a,b in zip(u,w)))
        if full==next_set: return full
        full = next_set

def check():
    X = [{'a':v} for v in VALUES]
    lits = ['+a','-a']
    sub = powers(lits)
    tables = {s:truth_tables(X,s) for s in sub}
    tests = 0
    for y in itertools.product(VALUES+(None,),repeat=4):
        rows = [(v,b) for v,b in zip(X,y) if b is not None]
        can = {s for s,t in tables.items() if any(all(b is None or b==z
            for b,z in zip(y,row)) for row in t)}
        for allowed in sub:
            result = solve(rows,allowed)
            assert set(map(frozenset,result['supports'])) == set(minimal(s for s in can if s<=allowed))
            if not result['supports']:
                pair = [rows[i] for i,_ in result['obstruction']]
                assert not solve(pair,allowed)['supports']
            tests += 1
    assert solve([({'a':'10'},'11')],lits)['obstruction']==[(0,'input'),(0,'mirror')]
    assert solve([({'a':'00'},'0'),({'a':'11'},'1')],lits,exact=False)['supports']==[['+a'],['-a']]
    assert solve([({'a':'10'},'10'),({'a':'01'},'01')],lits,group=True)['supports']==[['a']]
    assert predict([],lits,{'a':'10'}) == ['10','01']
    assert predict([],lits,{'a':'00'}) == ['00','10','01']
    assert predict([],lits,{'a':'11'}) == ['10','01','11']
    print('Verified',tests,'partial one-atom tables / vocabularies by independent formula closure.')

if __name__=='__main__':
    if len(sys.argv)==1: check()
    else:
        data = json.loads(Path(sys.argv[1]).read_text(encoding='utf8'))
        print(json.dumps(solve(**data),ensure_ascii=False,indent=2))
