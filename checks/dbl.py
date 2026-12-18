import sys, itertools
src, out = sys.argv[1], sys.argv[2]
F=[list(map(int,l.split())) for l in open(src) if l.strip() and not l.startswith('#')]
m=len(F[0]); G=[]
for s in F:
  for x in itertools.product([0,1],repeat=m):
    p=[0]*(2*m)
    for i in range(m):
      for b in range(2): p[2*i+b]=2*s[i]+(b^x[i])
    G.append(p)
open(out,'w').write('\n'.join(' '.join(map(str,p)) for p in G)+'\n')
print(len(G))
