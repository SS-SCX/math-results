from itertools import product

p='010201202101201020120210'
r='01021201021'
images=['0120212012102120210','1201020120210201021','2012101201021012102']
D='0'
for _ in range(2): D=''.join(images[int(c)] for c in D)
cases=[(p,6),(r,0)]
for w,j in cases:
 z=w+D[j:]
 m=len(w)
 assert len(z)>=9*m-1
 for i,q in product(range(m),range(1,4*m+1)):
  assert z[i:i+q]!=z[i+q:i+2*q],(w,i,q)
 print(f'PASS infinite extension certificate for {w}: {4*m*m} short squares excluded')
nodes=0
def suffix_square(t):
 return any(t[-2*d:-d]==t[-d:] for d in range(1,len(t)//2+1))
def lexleast(s,n):
 global nodes
 nodes+=1
 if len(s)==n:return s
 for c in '012':
  t=s+c
  if not suffix_square(t):
   v=lexleast(t,n)
   if v is not None:return v
 return None
assert lexleast('',24)==p and nodes==26
tab=[(1,'0','0'),(3,'0','0'),(3,'1','01'),(5,'0','0'),(6,'0',None),
     (6,'1','1'),(8,'0','0'),(8,'1','201'),(9,'0','20'),(11,'0','0'),
     (12,'0','10'),(12,'1','1'),(14,'0','0'),(16,'0','0'),(16,'1','01'),
     (18,'0','0'),(19,'0','2010'),(19,'1','1'),(21,'0','0'),(21,'1','201'),(22,'0','20')]
assert [(i,c) for i,c,_ in tab]==[(i,c) for i,d in enumerate(p) for c in '012' if c<d]
for i,c,u in tab:
 t=p[:i]+c
 if u is None:
  assert t=='0102010' and all(suffix_square(t+d) for d in '012')
 else: assert t.endswith(u*2)
print('PASS lex certificate: all smaller choices and finite DFS (26 nodes)')
for w,a,u in [(p,'0','0'),(p,'1','10'),(p,'02','0201'),(p,'12','1201020120210'),(p,'22','2'),(r,'0','0'),(r,'1','10'),(r,'2','201021')]:
 assert (a+w).startswith(u*2)
print('PASS all eight explicit left obstructions')

assert all(p[13:].startswith(v) for v in ('0','01','0102'))
print('PASS repeated first-occurrence prefixes for morphism addendum')
