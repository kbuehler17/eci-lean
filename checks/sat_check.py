# Independent check of max ECI family size in S_n via SAT (pysat, CaDiCaL), separate code from src/eci.c.
# Edge (conflict) between s,t iff t*s^{-1} has only odd cycles (same cycle type as s^{-1}t).
import sys, itertools, time
from pysat.formula import CNF
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153
n, k = int(sys.argv[1]), int(sys.argv[2]); fixid = len(sys.argv) > 3
perms = list(itertools.permutations(range(n))); ix = {p: i+1 for i, p in enumerate(perms)}
def cyc(p):
    seen=[0]*n; L=[]
    for i in range(n):
        if not seen[i]:
            l=0; j=i
            while not seen[j]: seen[j]=1; j=p[j]; l+=1
            L.append(l)
    return L
odd = [q for q in perms if all(l % 2 for l in cyc(q)) and q != tuple(range(n))]
cnf = CNF()
for s in perms:
    for q in odd:                      # t = q*s, i.e. t*s^{-1} = q
        t = tuple(q[s[i]] for i in range(n))
        if ix[s] < ix[t]: cnf.append([-ix[s], -ix[t]])
card = CardEnc.atleast(lits=list(range(1, len(perms)+1)), bound=k, top_id=len(perms), encoding=EncType.seqcounter)
cnf.extend(card.clauses)
if fixid: cnf.append([ix[tuple(range(n))]])
t0 = time.time()
with Cadical153(bootstrap_with=cnf.clauses) as S:
    r = S.solve()
    print(f"n={n} family size >= {k}: {'SAT' if r else 'UNSAT'} ({time.time()-t0:.1f}s, {len(odd)} odd-type nonidentity perms)")
    if r:
        m = S.get_model(); F = [perms[v-1] for v in m if 0 < v <= len(perms)]
        print("witness size", len(F))
