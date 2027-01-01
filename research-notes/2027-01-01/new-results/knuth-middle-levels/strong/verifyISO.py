import subprocess,math
for n in range(1,13):
    L=2*n+1
    total=2*math.comb(L,n)
    B=total//L
    seen=bytearray(1<<(L-2))
    flips=[]
    p=subprocess.Popen(["./iso"],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
    p.stdin.write(f"{n}\n".encode());p.stdin.close()
    first=prev=None; count=0
    def edge(a,b,i):
        delta=a^b
        assert delta.bit_count()==2 and delta&(1<<L)
        pos=L-1-((delta^ (1<<L)).bit_length()-1)
        assert 0<=pos<L
        if i<B: flips.append(pos)
        else: assert pos==(flips[i%B]+i//B)%L
    for line in p.stdout:
        w=line.strip()
        assert len(w)==L+1 and all(c in (48,49) for c in w)
        q=int(w,2)
        assert q.bit_count()==n+1
        j,bit=divmod(q,8)
        assert not (seen[j]>>bit&1)
        seen[j]|=1<<bit
        if prev is not None: edge(prev,q,count-1)
        else: first=q
        prev=q;count+=1
    assert p.wait()==0 and count==total
    edge(prev,first,count-1)
    print(n,count,"shift 1 verified",flush=True)
