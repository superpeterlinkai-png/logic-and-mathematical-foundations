"""Independent finite tests for Agency §3 and Recall §2. No solver bound inferred."""
from itertools import product

def edges():
    nodes=range(3)
    pairs=list(product(nodes,repeat=2))
    eqs={tuple(frozenset(j for j in nodes if a[j]==a[i]) for i in nodes)
         for a in product(nodes,repeat=3)}
    cases=0
    for E,G in product(eqs,repeat=2):
        if not all(G[i]<=E[i] for i in nodes): continue
        def lifts(R):
            return all(any((w,z) in R for w in G[x]) for x,y in R for z in E[y])
        def maximum(C):
            return {(x,y) for x,y in C if all(any((w,z) in C for w in G[x]) for z in E[y])}
        graphs=[{e for i,e in enumerate(pairs) if b>>i&1} for b in range(512)]
        legal=[r for r in graphs if lifts(r)]
        for C in graphs:
            if maximum(C)!=set().union(*(r for r in legal if r<=C)):
                raise AssertionError((E,G,C))
            cases+=1
    if cases!=6144: raise AssertionError(cases)
    return cases

def finite_trace_tests():
    # Formula syntax. Output U is goal first, input U is guard first.
    def neg(a): return ('!',a)
    def conj(a,b): return ('&',a,b)
    def disj(a,b): return neg(conj(neg(a),neg(b)))
    def nxt(a,d=1): return ('X',a,d)
    def until(a,b): return ('U',a,b)
    def compile_f(f,k):
        if f=='e': return nxt('e',k)
        if f=='y': return nxt('y',1)
        if f=='z': return nxt('z',k)
        a=compile_f(f[1],k)
        if f[0]=='!': return neg(a)
        if f[0]=='X': return conj(neg(nxt('s',k+1)),nxt(a,k+2))
        b=compile_f(f[2],k)
        if f[0]=='&': return conj(a,b)
        return until(conj('p',b),conj(disj(neg('p'),a),neg('s')))
    def finite(f,w,t):
        if type(f)==str: return f in w[t]
        if f[0]=='!': return not finite(f[1],w,t)
        if f[0]=='&': return finite(f[1],w,t) and finite(f[2],w,t)
        if f[0]=='X': return t+1<len(w) and finite(f[1],w,t+1)
        for j in range(t,len(w)):
            if finite(f[2],w,j): return True
            if not finite(f[1],w,j): return False
        return False
    def infinite(f,w):  # last cell repeats. Least fixed point for strong U.
        end=len(w)-1
        if type(f)==str: return [f in cell for cell in w]
        a=infinite(f[1],w)
        if f[0]=='!': return [not x for x in a]
        if f[0]=='X': return [a[min(i+f[2],end)] for i in range(end+1)]
        b=infinite(f[2],w)
        if f[0]=='&': return [x and y for x,y in zip(a,b)]
        val=a.copy()
        for i in reversed(range(end)): val[i] |= b[i] and val[i+1]
        return val
    cases=0
    for k in (1,2):
        letters=['y','e']+(['z'] if k==2 else [])
        valuations=[{x for x,t in zip(letters,v) if t} for v in product([0,1],repeat=len(letters))]
        fs=letters+[until(a,b) for a,b in product(letters,repeat=2)]
        fs+= [nxt(a) for a in fs]+[neg(nxt(a)) for a in fs]
        fs+=[until(nxt(a),neg(b)) for a,b in product(letters,repeat=2)]
        fs+=[until(neg('y'),until('e',nxt('y'))),nxt(nxt('e')),conj('y',neg('e'))]
        translations=[(f,compile_f(f,k)) for f in fs]
        for length in range(1,4):
            for w in product(valuations,repeat=length):
                trace=[]
                for j,r in enumerate(w):
                    trace.extend([{'p'}, r & {'y'}])
                    if k==2: trace.append(r & {'z'})
                    trace[-1].update(r & {'e'})
                    trace.append({'s'} if j==length-1 else set())
                # Perturb the continuation beyond the first stop independently.
                for tail in [set(),{'e','y','z','p'}]:
                    for f,g in translations:
                        ans=infinite(g,trace+[tail])
                        for j in range(length):
                            if ans[j*(k+2)]!=finite(f,w,j):
                                raise AssertionError((w,f,g,j,tail))
                            cases+=1
    return cases

if __name__=='__main__':
    print('Max temporal edge graphs:',edges(),'/ finite trace readings:',finite_trace_tests())
