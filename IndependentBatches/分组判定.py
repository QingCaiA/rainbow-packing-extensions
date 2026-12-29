"""Read a UTF-8 JSON list of pieces. This checks specified orders; it does not search for alternative cores."""
from itertools import combinations
from math import comb
import json,sys
from pathlib import Path

def nat(x,name,minimum=0):
    if type(x)!=int or x<minimum:raise ValueError(f"{name} 应为至少 {minimum} 的整数")
    return x

def rows(items,limit,kind):
    if not isinstance(items,list):raise ValueError(f"{kind} 需要数组")
    for i,row in enumerate(items):
        if not isinstance(row,list):raise ValueError(f"{kind}[{i}] 需要数组")
        for x in row:
            if nat(x,kind)>=limit(i): raise ValueError(f"{kind}[{i}] 含越界标签")
        if len(row)!=len(set(row)):raise ValueError(f"{kind}[{i}] 含重复标签")
        yield set(row)

def layouts(d,kind):
    core=set(range(d+2))
    if kind=='A':
        for a,b,c,e in combinations(range(d+2),4):
            singles=sorted(core-{a,b,c,e})
            for u,v,w in ((b,c,e),(c,b,e),(e,b,c)):
                yield [[a,u],[v,w]]+[[i] for i in singles]
    else:
        for g in combinations(range(d+2),3):
            yield [list(g)]+[[i] for i in sorted(core-set(g))]

def certificate(d,missing,kind):
    for blocks in layouts(d,kind):
        idx=[]
        for m in missing:
            i=next((j for j,g in enumerate(blocks) if m.issuperset(g)),None)
            if i is None:break
            idx.append(i)
        else:
            return {'blocks':blocks,'group_for_each_vertex':idx}
    return None

def piece(d,item):
    D=d+2
    if not isinstance(item,dict) or set(item)-{'missing','tail'}:raise ValueError('每片只能有 missing 和 tail')
    ms=list(rows(item.get('missing',[]),lambda i:D,'missing'))
    tail=list(rows(item.get('tail',[]),lambda i:D+len(ms)+i,'tail'))
    if any(len(r)>d-1 for r in tail):raise ValueError('尾点较早邻点超过 d−1，不在本定理输入域')
    return dict(order=D+len(ms)+len(tail),A=certificate(d,ms,'A'),B=certificate(d,ms,'B'))

def report(data):
    if not isinstance(data,dict) or set(data)-{'d','pieces','n'}:raise ValueError('输入字段为 d、pieces 和可选的 n')
    d=nat(data.get('d'),'d',2)
    ps=data.get('pieces')
    if not isinstance(ps,list) or not ps:raise ValueError('pieces 需要非空数组')
    tests=[piece(d,p) for p in ps]
    m=len(tests);k=m-1;D=d+2
    sizes=[p['order'] for p in tests]
    S=sum(sizes);r=max(sizes)
    L=(3*d+18)*m+(d-1)*r+S
    a=d*(L+r+S)
    U=d*d*L+3*D*(L+r+S+comb(D,2 if d==2 else d+1)*r)+100*d*D*D*a
    n0=U+1+(U*U+2*d*L-1)//(2*d*L)
    A=all(p['A'] for p in tests)
    both=A and all(p['B'] for p in tests)
    result=dict(pieces=tests,S=S,r=r,L=L,U=U,n_star=n0,all_A=A,all_A_and_B=both)
    if not A:result['note']='未通过混合列表的充分条件。不能仅据此判定异质列表的极值。'
    if 'n' in data:
        n=nat(data['n'],'n')
        if n>U:
            result['loss_at_least_each_vertex']=n-((n-k-1)//d+L)
            result['preserve_given_cliques_if_loss_holds']=both
        if A and n>=n0:
            q,s=divmod(n-k,d)
            b=comb(n,2)-d*comb(q,2)-s*q+1
            result.update(max_P_avoiding=b,max_e_plus_c_avoiding=b+comb(n,2),
                          near_iff_when_P_strictly_above=b-L)
        elif n<n0:result['cutoff_note']='阶数未达到本定理的充分起点。'
    return result

if __name__=='__main__':
    if len(sys.argv)!=2:raise SystemExit('python -B -X utf8 分组判定.py 例子.json')
    try:
        print(json.dumps(report(json.loads(Path(sys.argv[1]).read_text(encoding='utf-8-sig'))),indent=2,ensure_ascii=False))
    except (ValueError,OSError) as e:raise SystemExit(str(e))
