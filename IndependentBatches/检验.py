"""Run python -B -X utf8 检验.py. Deterministic. No network, no third-party packages."""
from itertools import combinations,product
from collections import Counter
import json,sys
from math import comb
from 分组判定 import certificate, report
def subsets(k):return range(1<<k)
def points(bits):return [i for i in range(bits.bit_length()) if bits>>i & 1]
def masks(k,sz):return [m for m in subsets(k) if m.bit_count()==sz]
def partitions(d,kind):
    D=d+2
    allrows=(1<<D)-1
    if kind=='A':
        for p,q in combinations(masks(D,2),2):
            if not p&q:
                yield (p,q)+tuple(1<<i for i in points(allrows^p^q))
    elif kind=='B':
        for p in masks(D,3):
            yield (p,)+tuple(1<<i for i in points(allrows^p))
    else:
        for t in masks(D,2 if d==2 else d-2):
            yield ((t,) if d==2 else tuple(1<<i for i in points(t)))
def support(d,p):
    return sum(1<<m for m in subsets(d+2) if any(m&b==b for b in p))
def position_masks(d,kind):
    """Independent direction: enumerate an actual coloured anchor, check clashes by colours."""
    D=d+2
    result=set()
    for rows in product(range(d),repeat=D):
        if len(set(rows))!=d:continue
        # Compress the list to the two types of prescribed rainbow core.
        inedges=[(i,j) for i,j in combinations(range(D),2) if rows[i]==rows[j]]
        if kind=='A':
            colours=[int(rows[i]==0) for i,j in inedges]
            if len(inedges)!=2 or len(set(colours))!=2:continue
        else:
            if len(inedges)!=3 or not all(rows[i]==0 for i,j in inedges):continue
            colours=[0,1,2]
        assert len(colours)==len(set(colours)) and 0 in colours
        ok=0
        for m in subsets(D):
            # New edges within part have colour 0 in B, part-colour in A,
            # cross edges are fresh, so each new vertex can be checked independently.
            for p in range(d):
                extra=[int(kind=='A' and p==0) for i in range(D) if rows[i]==p and not (m>>i&1)]
                if len(set(colours+extra))==len(colours)+len(extra):
                    ok|=1<<m
                    break
        result.add(ok)
    return result
def antichains(rem,prefix=0):
    yield prefix
    for i,m in enumerate(rem):
        yield from antichains([v for v in rem[i+1:] if v&m!=m and v&m!=v],prefix|1<<m)
def allows(templates,req):return any(t&req==req for t in templates)
def verify(d):
    tests={j:set(support(d,p) for p in partitions(d,j)) for j in ('A','B','CN')}
    direct={j:position_masks(d,j) for j in 'AB'}
    for j in 'AB':assert tests[j]==direct[j]
    count=Counter()
    for fam in antichains(list(subsets(d+2))):
        a,b,old=(allows(tests[j],fam) for j in ('A','B','CN'))
        assert not old or a and b
        ms=[set(points(m)) for m in points(fam)]
        assert a==(certificate(d,ms,'A') is not None)
        assert b==(certificate(d,ms,'B') is not None)
        low=sum(1<<m for m in points(fam) if m.bit_count()<=2)
        oldtail=allows(tests['CN'],low)
        assert not oldtail or a and b
        count['total']+=1
        count['A' if a else 'fail_A']+=1
        if a and b:count['A_and_B']+=1
        if a and not b:count['A_only']+=1
        if b and not a:count['B_only']+=1
        if oldtail:count['CN_allow_low_tail']+=1
        if a and b and not oldtail:count['both_outside_fixed_core_CN']+=1
    assert count['total']=={2:168,3:7581,4:7828354}[d]
    return dict(count)
def certificates(d,omitted):
    return {kind:[[points(x) for x in p] for p in partitions(d,kind) if
             all(any(x&m==x for x in p) for m in omitted)] for kind in ['A','B','CN']}
def scale(d,sizes):
    D=d+2
    h=2 if d==2 else d+1
    r=max(sizes);s=sum(sizes);m=len(sizes)
    L=(3*d+18)*m+(d-1)*r+s
    a=d*(L+r+s)
    u=d*d*L+3*D*(L+r+s+comb(D,h)*r)+100*d*D*D*a
    n=u+1+(u*u+2*d*L-1)//(2*d*L)
    assert 2*d*L*(n-u-1)>=u*u
    return dict(d=d,sizes=sizes,L=L,a=a,U=u,nstar=n)
def old_any_order(d,omitted):
    D=d+2
    V=set(range(D+len(omitted)))
    adj={i:set(range(D))-{i} for i in range(D)}
    for w,m in enumerate(omitted,D):
        adj[w]=set(range(D))-set(points(m))
        for i in adj[w]:adj[i].add(w)
    for K in combinations(sorted(V),D):
        if not all(j in adj[i] for i,j in combinations(K,2)):continue
        rest=V-set(K)
        while True:
            low={v for v in rest if len(adj[v]&(set(K)|rest))<=d-1}
            if not low:break
            rest-=low
        if any(adj[v]&rest for v in rest):continue
        rows=[sum(1<<i for i,u in enumerate(K) if u not in adj[v]) for v in rest]
        if certificates(d,rows)['CN']:return True
    return False
if __name__=='__main__':
    assert sys.flags.optimize==0
    for invalid in [{'d':1,'pieces':[{}]},{'d':2,'pieces':[]},
                    {'d':2,'pieces':[{'tail':[[0,1]]}]},
                    {'d':3,'pieces':[{'missing':[[3,5]]}]},
                    {'d':3,'pieces':[{'tail':[[5]]}]},
                    {'d':3,'pieces':[{'missing':[[2,2]]}]}]:
        try:report(invalid)
        except ValueError:continue
        raise AssertionError(invalid)
    assert not report({'d':2,'pieces':[{'missing':[[0]]}]})['all_A']
    assert report({'d':2,'pieces':[{}]})['all_A_and_B']
    H=[3,6,12,24]
    trial=certificates(3,H)
    assert trial['A'] and trial['B'] and not trial['CN']
    assert all(not old_any_order(3,H*m) for m in [1,2,3])
    a=certificates(2,[3,12])
    assert a['A'] and not a['B']
    for d in range(2,8):
        assert not certificates(d,[1<<i for i in range(d-1)])['A']
        assert not certificates(d,[1 if d==2 else 0])['A']
    print(json.dumps(dict(counts={d:verify(d) for d in [2,3]},H=trial,A_only=a,
        old_core_and_order_H=[old_any_order(3,H*m) for m in [1,2,3]],
        scales=[scale(3,[9]),scale(3,[9,10,13])]),ensure_ascii=False,indent=2))
