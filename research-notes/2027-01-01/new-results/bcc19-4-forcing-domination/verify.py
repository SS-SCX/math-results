from itertools import permutations, product
from collections import Counter
p=11
a=(1,2,3,4,5)
N=[(1,)+tuple(s*t%p for s,t in zip(signs,q))
   for q in permutations((2,3,4,5))
   for signs in product((1,-1),repeat=4)]
dot=lambda u,v:sum(x*y for x,y in zip(u,v))%p
T=[(0,0,0,0,0),(8,0,1,0,0),(2,7,0,3,1)]
assert len(set(N))==384
assert all(dot(a,t)==0 for t in T)
assert [b for b in N if all(dot(b,t)==0 for t in T)]==[a]
C=Counter()
for v in product(range(p),repeat=4):
    d=((-sum((i+2)*x for i,x in enumerate(v)))%p,)+v
    if any(d):
        C[sum(dot(b,d)==0 for b in N)]+=1
assert sum(C.values())==14640 and min(C)==24
print(sorted(C.items()))
