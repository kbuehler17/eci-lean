# Check that a family of permutations is even-cycle-intersecting.
# Input: a text file, one permutation per line in one-line notation on {0,...,n-1}
# (e.g. "0123456" or "0 1 2 3 4 5 6"). Prints size, number of ordered pairs checked, verdict.
import sys
def parse(line):
    t = line.split()
    return tuple(int(x) for x in (t if len(t) > 1 else list(t[0])))
def has_even_cycle(p):
    n = len(p); seen = [False]*n
    for i in range(n):
        if not seen[i]:
            L = 0; j = i
            while not seen[j]: seen[j] = True; j = p[j]; L += 1
            if L % 2 == 0: return True
    return False
F = [parse(l) for l in open(sys.argv[1]) if l.strip() and not l.startswith('#')]
n = len(F[0]); assert all(sorted(p) == list(range(n)) for p in F)
inv = lambda p: tuple(sorted(range(n), key=lambda i: p[i]))
comp = lambda a, b: tuple(a[b[i]] for i in range(n))   # (a*b)(i) = a(b(i))
bad = [(s, t) for s in F for t in F if s != t and not has_even_cycle(comp(inv(s), t))]
print(f"n={n} |F|={len(F)} distinct={len(set(F))} ordered pairs={len(F)*(len(F)-1)} violations={len(bad)}")
print("ECI" if not bad and len(set(F)) == len(F) else "NOT ECI")
