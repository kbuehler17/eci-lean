# Checks the 16-member S_6 family of ECI/S6.lean (S6fam): ECI, contains id, not closed
# (equivalently, since it contains id, not a double translate sigma Q tau), and = E u E(0 1), E even.
import itertools
n=6
F=[tuple(map(int,s)) for s in "012345 054321 324051 241503 230514 315042 503214 541230 102345 504321 234051 421503 320514 135042 053214 451230".split()]
comp=lambda a,b: tuple(a[b[i]] for i in range(n))
inv=lambda a: tuple(sorted(range(n),key=lambda i:a[i]))
def cyc(p):
    seen=set();L=[]
    for i in range(n):
        if i in seen: continue
        j=i;l=0
        while j not in seen: seen.add(j);j=p[j];l+=1
        L.append(l)
    return L
sign=lambda p: (-1)**sum(l-1 for l in cyc(p))
ev=lambda a,b: any(l%2==0 for l in cyc(comp(inv(a),b)))
S=set(F); e=tuple(range(n)); t=(1,0,2,3,4,5)
print("size",len(S),"ECI",all(ev(a,b) for a,b in itertools.permutations(F,2)),"has id",e in S,
      "closed",all(comp(a,b) in S for a in F for b in F))
E=F[:8]; print("E even",all(sign(p)==1 for p in E),"F = E u E(0 1)",S==set(E)|{comp(x,t) for x in E})
