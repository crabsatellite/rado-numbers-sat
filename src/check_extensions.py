"""Check the finite Rado certificates, including triples with repeated entries.
Run python src/check_extensions.py from the checkout. Python 3.10+, standard library.
The command raises an exception on a discrepancy, including under python -O.
"""
import hashlib
import json
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
DIGEST = {243: "e8095a66ebd8b3cf0b6b25f801876ade8e15e3fc548ce68d96d096e93831b680",
          296: "942d4eada533da80cb45510f4384806299028815dac795ba3491fc3aad2b5ecf"}

def require(ok, context):
    if not ok:
        raise ValueError(context)

def load(n):
    path = HERE / "data" / "results" / f"R5_witness_{n}.json"
    raw = path.read_bytes().replace(b"\r\n", b"\n")
    require(hashlib.sha256(raw).hexdigest() == DIGEST[n], path)
    saved = json.loads(raw)
    require((saved["n"], saved["k"], saved["b"]) == (n,5,3), n)
    require(len(saved["coloring"]) == n, n)
    return [None]+[saved["coloring"][str(i)] for i in range(1,n+1)]

def verify(values, b, k):
    n = len(values)-1
    require(all(type(c) is int and 0<=c<k for c in values[1:]), "palette")
    triples = 0
    for d in range(1,n//b+1):
        x = b*d
        for y in range(1,n-d+1):
            z = y+d
            require(not (values[x]==values[y]==values[z]), (x,y,z,values[x]))
            triples += 1
    m = n//b
    require(triples==m*n-m*(m+1)//2, (n,triples))
    return dict(n=n, triples=triples, sizes=[values.count(i) for i in range(k)])

def key(i,a,p,t):
    v=0
    while i%a==0:
        v+=1
        i//=a
    return v%p,i%(a**t)

def finite_table(x):
    table = {}
    for n,c in enumerate(x[1:],1):
        j=key(n,5,4,4)
        require(j not in table,n)
        table[j]=c
    def lookup(n):
        return table.get(key(n,5,4,4),0)
    require(all(lookup(i)==x[i] for i in range(1,len(x))),"table")
    forced=(1875,3,628)
    u,v,w=forced
    require(u+3*v==3*w and len({key(i,5,4,4) for i in forced})==1,forced)
    return dict(keys=len(table),forced=forced)

def prefix(v, b, D, k):
    N=b*D
    A=Counter(v[j] for j in range(1,N-D) if v[j]==v[j+D])
    B=Counter(v[b*d] for d in range(1,D) if v[b*d]==v[N-d])
    L=v[N-D]
    counts=[]
    for c in range(k):
        u=v[:N]+[c]
        seen=sum(u[x]==u[y]==u[z] for x in range(b,N+1,b)
                 for z in range(x//b+1,N+1) for y in [z-x//b])
        require(seen==A[c]+B[c]+int(c==L),(N,c,seen))
        counts.append([A[c],B[c],int(c==L)])
    return counts

def sample80():
    groups=[[1,4,5,8,18],[3,6,12,15,21,24],[2,7,9,11,13,17,19,23,25],
            [10,14,16,20,22,26,27]]
    by_residue={r:c for c,g in enumerate(groups) for r in g}
    v=[None]+[by_residue[(i-1)%27+1] for i in range(1,81)]
    v[36]=v[63]=0
    v[72]=2
    result=verify(v,3,4)
    result["indices"]=[[d for d in range(1,27) if v[3*d]==c] for c in range(4)]
    require(all(result["indices"]), "missing color on multiples")
    result["blocks"]=prefix(v,3,27,4)
    return result

def main():
    records={}
    for n in [243,296]:
        v=load(n)
        r=verify(v,3,5)
        r["at_3_243"]=[v[3],v[243]]
        r["blocks_on_242"]=prefix(v,3,81,5)
        require(sum(r["blocks_on_242"][v[243]])==0, "actual extension")
        if n==243:
            require(v[243]==3 and v[5]==v[86]==0,"243 diagnostics")
        else:
            require(v[3]==2 and v[243]==0 and not any(r["blocks_on_242"][0]),
                    "296 diagnostics")
            r["table"]=finite_table(v)
            lifted=[None]+[v[i//3] if i%3==0 else 5 for i in range(1,3*(n+1))]
            r["lift"]=verify(lifted,3,6)
        records[str(n)]=r
    records["80"]=sample80()
    records["binary"]=prefix([None,0,1,0],2,2,2)
    records["exceptions"]=verify([None]+[min(2,2 if i%9==0 else int(i%3==0))
                                            for i in range(1,10)],3,3)
    return records

if __name__=="__main__":
    print(json.dumps(main(),indent=2,sort_keys=True))
