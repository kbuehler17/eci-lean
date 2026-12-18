# Independent check of Theorem 1 (Clifford lifts over F_p). Fermat 18 Dec.
import sys, itertools, numpy as np
n=int(sys.argv[1]); p=int(sys.argv[2]); mode=sys.argv[3] if len(sys.argv)>3 else 'reps'
assert n%p==0
d=n-2; inv=lambda a: pow(int(a)%p,p-2,p)
# basis of W: u_k=e_k-e_{k+1}, k<d ; Gram
G=np.zeros((d,d),dtype=np.int64)
for k in range(d):
  G[k,k]=2
  if k+1<d: G[k,k+1]=G[k+1,k]=p-1
# diagonalize by congruence: find T (rows = new basis in u-coords) with T G T^t diagonal
T=np.eye(d,dtype=np.int64); A=G.copy()%p
for i in range(d):
  if A[i,i]%p==0:
    j=next((j for j in range(i+1,d) if A[j,j]%p),None)
    if j is not None:
      T[[i,j]]=T[[j,i]]; A[[i,j]]=A[[j,i]]; A[:,[i,j]]=A[:,[j,i]]
    else:
      j=next(j for j in range(i+1,d) if A[i,j]%p)
      T[i]=(T[i]+T[j])%p; A[i]=(A[i]+A[j])%p; A[:,i]=(A[:,i]+A[:,j])%p
  assert A[i,i]%p
  for j in range(i+1,d):
    c=A[j,i]*inv(A[i,i])%p
    T[j]=(T[j]-c*T[i])%p; A[j]=(A[j]-c*A[i])%p; A[:,j]=(A[:,j]-c*A[:,i])%p
q=[int(A[i,i]%p) for i in range(d)]
assert all((A[i,j]%p==0) for i in range(d) for j in range(d) if i!=j)
Tinv=np.round(np.linalg.inv(T.astype(float))).astype(np.int64)  # fallback below
# exact inverse mod p via gaussian
def matinv(M):
  M=M.copy()%p; m=len(M); I=np.eye(m,dtype=np.int64); Aug=np.concatenate([M,I],1)
  for c in range(m):
    r=next(r for r in range(c,m) if Aug[r,c]%p); Aug[[c,r]]=Aug[[r,c]]
    Aug[c]=Aug[c]*inv(Aug[c,c])%p
    for r in range(m):
      if r!=c and Aug[r,c]: Aug[r]=(Aug[r]-Aug[r,c]*Aug[c])%p
  return Aug[:,m:]
Ti=matinv(T)
def coords(x):  # x in F_p^n sum 0 -> coords in orthogonal basis
  x=[a%p for a in x]; assert sum(x)%p==0
  c=np.cumsum(x)[:n-1]%p  # x = sum c_k u_k, k=0..n-2
  lam=c[n-2]*inv(n-1)%p
  a=np.array([(c[k]-lam*(k+1))%p for k in range(d)],dtype=np.int64)
  return a.dot(Ti)%p   # a = b T  => b = a T^{-1}
N=1<<d
Cs=[]
for i in range(d):
  M=np.zeros((N,N),dtype=np.int64)
  for S in range(N):
    sgn=-1 if bin(S&((1<<i)-1)).count('1')%2 else 1
    coef=q[i] if S>>i&1 else 1
    M[S^(1<<i),S]=(sgn*coef)%p
  Cs.append(M)
def Cv(v): 
  b=coords(v); return sum(int(b[i])*Cs[i] for i in range(d))%p
# Clifford relation check
for i in range(d):
  for j in range(d):
    R=(Cs[i]@Cs[j]+Cs[j]@Cs[i])%p
    E=(2*q[i]*np.eye(N,dtype=np.int64))%p if i==j else 0
    assert np.array_equal(R,(E if i==j else np.zeros_like(R)))
def root(i,j):
  v=[0]*n; v[i]=1; v[j]=p-1; return Cv(v)
RC={}
def X(g):  # g as list; factor into transpositions via cycles
  M=np.eye(N,dtype=np.int64); seen=[0]*n
  for i in range(n):
    if seen[i]: continue
    cyc=[];j=i
    while not seen[j]: seen[j]=1;cyc.append(j);j=g[j]
    for k in range(len(cyc)-1,0,-1):  # (c0 c1 ... ) = (c0 c1)(c1 c2)... some order; any factorization ok
      key=(cyc[0],cyc[k])
      if key not in RC: RC[key]=root(*key)
      M=M@RC[key]%p
  return M
def cycles(g):
  seen=[0]*n;L=[]
  for i in range(n):
    if not seen[i]:
      l=0;j=i
      while not seen[j]: seen[j]=1;l+=1;j=g[j]
      L.append(l)
  return L
def ev(g): return any(l%2==0 for l in cycles(g))
def sign(g): return (-1)**sum(l-1 for l in cycles(g))
bad=0;cnt=0;nz=0
if mode=='all':
  perms=itertools.permutations(range(n))
else:
  def parts(m,mx):
    if m==0: yield []; return
    for k in range(min(m,mx),0,-1):
      for r in parts(m-k,k): yield [k]+r
  perms=[]
  for P in parts(n,n):
    g=list(range(n));s=0
    for l in P:
      for k in range(l): g[s+k]=s+(k+1)%l
      s+=l
    perms.append(g)
for g in perms:
  g=list(g); t=int(np.trace(X(g))%p); cnt+=1
  if ev(g) and t!=0: bad+=1
  if not ev(g) and t!=0: nz+=1
print(f"n={n} p={p} d={d} q={q} checked {cnt}, ECI-quotient with nonzero trace: {bad}, all-odd with nonzero trace: {nz}")
if len(sys.argv)>4:
  F=[list(map(int,l.split())) for l in open(sys.argv[4]) if l.strip() and not l.startswith('#')]
  Ms=[X(f).reshape(-1) for f in F]
  # rank mod p
  A=np.array(Ms)%p; r=0; rows,cols=A.shape
  for c in range(cols):
    piv=next((i for i in range(r,rows) if A[i,c]),None)
    if piv is None: continue
    A[[r,piv]]=A[[piv,r]]; A[r]=A[r]*inv(A[r,c])%p
    for i in range(rows):
      if i!=r and A[i,c]: A[i]=(A[i]-A[i,c]*A[r])%p
    r+=1
    if r==rows: break
  print("family size",len(F),"rank of lifts",r)
