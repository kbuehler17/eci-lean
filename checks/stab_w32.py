import itertools,sys
F=[tuple(int(c) for c in l.strip()) for l in open(sys.argv[1]) if l.strip()]
n=7
comp=lambda a,b: tuple(a[b[i]] for i in range(n))   # (a∘b)(i)=a(b(i))
inv=lambda a: tuple(sorted(range(n),key=lambda i:a[i]))
Fs=set(F); f0=F[0]; cnt=[]
for a in itertools.permutations(range(n)):
    af0=comp(a,f0)
    for f in F:
        # want a f0 b^{-1} = f  =>  b^{-1} = (a f0)^{-1} f  => b = f^{-1} a f0
        binv=comp(inv(af0),f)
        if all(comp(comp(a,g),binv) in Fs for g in F): cnt.append((a,inv(binv)))
print(len(F),len(Fs),"stabiliser size",len(cnt),cnt[:4])
