# Delsarte LP (Schrijver theta') bound for even-cycle-intersecting families in S_n,
# via the conjugacy-class association scheme. Characters by Murnaghan-Nakayama.
import sys
from fractions import Fraction
from functools import lru_cache
from math import factorial
from collections import Counter
from scipy.optimize import linprog
def partitions(n, m=None):
    if m is None: m = n
    if n == 0: yield (); return
    for k in range(min(n, m), 0, -1):
        for p in partitions(n-k, k): yield (k,)+p
def classsize(mu):
    n = sum(mu); z = 1
    for k, c in Counter(mu).items(): z *= k**c * factorial(c)
    return factorial(n)//z
@lru_cache(None)
def mn(lam, mu):
    # chi^lam(mu) by Murnaghan-Nakayama with beta-sets
    if not mu: return 1 if sum(lam)==0 else 0
    r, rest = mu[0], mu[1:]
    L = len(lam); beta = [lam[i] + (L-1-i) for i in range(L)]
    s = set(beta); tot = 0
    for b in beta:
        if b - r >= 0 and (b - r) not in s:
            sign = (-1)**sum(1 for x in beta if b - r < x < b)
            nb = sorted([x for x in beta if x != b] + [b-r], reverse=True)
            nl = tuple(nb[i] - (L-1-i) for i in range(L))
            nl = tuple(x for x in nl if x > 0)
            tot += sign * mn(nl, rest)
    return tot
n = int(sys.argv[1]); P = list(partitions(n))
classes = P; irreps = P
odd = [mu for mu in classes if all(k % 2 for k in mu)]
ident = tuple([1]*n)
var = [mu for mu in classes if mu not in odd]          # even-type classes (identity is all-odd, handled separately)
# f(id)=1, f=0 on odd non-identity, f>=0 on even-type classes. maximise sum |C| f(C).
c = [-classsize(mu) for mu in var]
A = []; b = []
for lam in irreps:   # sum_C |C| f(C) chi(C) >= -chi(id)  ->  -sum ... <= chi(id)
    A.append([-classsize(mu)*mn(lam, mu) for mu in var]); b.append(mn(lam, ident))
res = linprog(c, A_ub=A, b_ub=b, bounds=[(0, None)]*len(var), method="highs")
print(f"n={n}: Delsarte/theta' bound = {1 - res.fun:.6f}  (2^(n-1) = {2**(n-1)})")
# sanity: column orthogonality
assert sum(mn(l, ident)**2 for l in irreps) == factorial(n)

# ---- exact dual certificate: weights w_lam >= 0 with  sum_lam w_lam * (-chi_lam(C)) >= 1 for every even-type class C;
# then for any ECI family S: |S| = 1 + sum_C a_C <= 1 + sum_lam w_lam chi_lam(1).
dual = res.ineqlin.marginals   # <= 0 for minimisation with A_ub
w = [Fraction(-x).limit_denominator(10**6) for x in dual]
ok = all(x >= 0 for x in w)
for mu in var:
    lhs = sum(w[i]*(-mn(lam, mu)) for i, lam in enumerate(irreps))
    ok &= lhs >= 1
bound = 1 + sum(w[i]*mn(lam, ident) for i, lam in enumerate(irreps))
print("exact certificate valid:", ok, " bound =", bound, " weights:", {irreps[i]: w[i] for i in range(len(w)) if w[i]})
