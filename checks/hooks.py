# Check: for odd n, Psi = sum over even k of chi^{(n-k,1^k)} vanishes on every permutation with an even cycle,
# and Psi(1) = 2^(n-2). Exact integers via Murnaghan-Nakayama (from delsarte.py).
import sys; sys.argv=[sys.argv[0],"3"]
exec(open("checks/delsarte.py").read().split("n = int(sys.argv[1])")[0])
for n in range(3, 16, 2):
    hooks=[tuple([n-k]+[1]*k) for k in range(0,n,2)]
    bad=[mu for mu in partitions(n) if any(x%2==0 for x in mu) and sum(mn(h,mu) for h in hooks)!=0]
    print(n, "Psi(1) =", sum(mn(h,tuple([1]*n)) for h in hooks), "= 2^(n-2)?", sum(mn(h,tuple([1]*n)) for h in hooks)==2**(n-2), " classes with even cycle where Psi != 0:", bad)
