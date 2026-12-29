import re,sys,json,os
sys.stdout.reconfigure(encoding='utf8')
R='src/Targets/Wasm/Build/proofs/'; W='src/Targets/shared/proofs/'
MODS=['walk_homes','walk_step','walk_go','walk_ends','walk_ok']
AL={'walk_homes':'H','walk_step':'S','walk_go':'G','walk_ends':'E','walk_ok':'O'}
def split(t):
    # header, [(name, text)] ; text includes the def up to the next top level thing
    ls=t.split('\n'); out=[]; cur=[]
    for l in ls:
        if re.match(r'(def|type|law) ',l): out.append(cur); cur=[l]
        elif re.match(r'\S',l) and cur and re.match(r'(def|type) ',cur[0]) and not l.startswith(' ') and l.startswith('#'):
            out.append(cur); cur=[l]
        else: cur.append(l)
    out.append(cur); return ['\n'.join(b) for b in out if b]
def close(t,i):
    # index after the paren that matches t[i]=='('
    d=0
    for j in range(i,len(t)):
        if t[j] in '([{': d+=1
        elif t[j] in ')]}':
            d-=1
            if d==0: return j+1
    raise Exception('paren '+t[i:i+80])
def analyse():
    need={} # (mod,name)-> (kind) 0 none 1 O 2 homes-type 3 homes-live
    body={}
    for m in MODS:
        for b in split(open(R+m+'.bend',encoding='utf8').read()):
            q=re.match(r'(?:def|type) ([\w.]+)',b)
            if q: body[(m,q[1])]=b
    for k,b in body.items():
        n=0
        if re.search(r'Bui\.(Seen|Got|Walk|Out|Program)|Ob\.Obj|H\.Item\b',b) or (k[0]=='walk_homes' and re.search(r'(?<![\w.])Item\b(?!s)',b)): n=1
        if re.search(r'Ob\.Obj\.homes|Bui\.Walk\.(got|if|round|go)|Bui\.Program\.walk',b): n=2
        need[k]=n
    ch=True
    while ch:
        ch=False
        for k,b in body.items():
            for (m,n) in refs(k[0],b):
                if (m,n) in need and need[(m,n)]>need[k]: need[k]=need[(m,n)]; ch=True
    for k,b in body.items():
        if need[k]==2 and not re.search(r'\) -> Data:',b): need[k]=3
    return need,body
def refs(mod,b):
    r=[(m,x) for m,a in AL.items() for x in re.findall(r'(?<![\w.])'+a+r'\.([\w.]*\w)',b)]
    r+=[(mod,x) for x in re.findall(r'(?<![\w.])([A-Za-z_][\w.]*\w|[a-z])',b)]
    return r
def rewrite(t,mod,need,al,O,HM,WK,build):
    # al: module -> alias in this file. build: the alias of WASM's Build
    B=re.escape(build)
    # Ob.Obj.homes(x, Nil{})
    if HM!='BUI':
        pass
    i=0
    while True:
        i=t.find('Ob.Obj.homes(',i)
        if i<0: break
        e=close(t,i+12); inner=t[i+13:e-1]
        if inner.endswith(', Nil{}'):
            t=t[:i]+HM+'('+inner[:-7]+')'+t[e:]
        i+=1
    T=r'(~?[A-Za-z][\w.]*)'
    t=re.sub(r'(?<![\w.])'+B+r'\.(Walk\.(?:got|if|round|go)|Program\.walk)\(~([\w.]+(?:\(\))?), ',lambda m:f'{WK}.{m[1]}(~{m[2]}, ~{O}, ~{HM}, ',t)
    t=re.sub(r'(?<![\w.])'+B+r'\.Seen\.obj\(',f'{WK}.Seen.obj({O}, ',t)
    t=re.sub(r'(?<![\w.])'+B+r'\.Homes\.has\(',f'{WK}.Homes.has(',t)
    t=re.sub(r'(?<![\w.])'+B+r'\.(Out\.(?:obj|log|names))\(',lambda m:f'{WK}.{m[1]}({O}, ',t)
    t=re.sub(r'(?<![\w.])'+B+r'\.(Got|Walk)<([^<>]+)>',lambda m:f'{WK}.{m[1]}<{m[2]}, {O}>',t)
    t=re.sub(r'(?<![\w.])'+B+r'\.(Got|Walk|Seen|Out)\{',lambda m:f'{WK}.{m[1]}{{',t)
    t=re.sub(r'(?<![\w.])'+B+r'\.(Seen|Out)(?![\w.{])(?!\.\w)',lambda m:f'{WK}.{m[1]}<{O}>',t)
    if O=='O':
        t=re.sub(r'(?<![\w.])Ob\.Obj(?![\w]|\.\w)','O',t)
    # items and calls
    names=[(m,n,k) for (m,n),k in need.items() if k]
    for m,a in al.items():
        d={n:k for (mm,n,k) in names if mm==m}
        pre=(a+'.') if a else ''
        def sub(q):
            n=q[1]; nx=t2[q.end():q.end()+1]
            if n not in d: return q[0]
            if n=='Item': return pre+'Item' if nx in '{<' else f'{pre}Item<{O}>'
            if nx!='(': 
                print('BARE',m,n,file=sys.stderr); return q[0]
            return q[0]+'\x00'+{1:f'{O}, ',2:f'{O}, {HM}, ',3:f'~{O}, ~{HM}, '}[d[n]]+'\x01'
        t2=t
        t=re.sub(r'(?<![\w.~])'+re.escape(pre)+r'([A-Za-z_][\w.]*\w|[a-z])(?![\w])',sub,t2) if d else t
    t=re.sub(r'\x00([^\x01]*)\x01\(',lambda q:'('+q[1],t)
    return t
def rewrite_consumer(t,need,al):
    keep='Ob.Obj.homes('; t=t.replace(keep,'\x03')
    r=rewrite(t,None,need,al,'Ob.Obj','Bui.Obj.homes','Wk','Bui')
    return r.replace('\x03',keep)
if __name__=='__main__':
    need,body=analyse()
    json.dump([[m,n,k] for (m,n),k in need.items()],open(os.path.dirname(__file__)+'/need.json','w'))
    os.makedirs(W,exist_ok=True)
    for m in MODS:
        t=open(R+m+'.bend',encoding='utf8').read(); parts=split(t); out=[]
        for b in parts:
            q=re.match(r'(def|type) ([\w.]+)',b)
            if q:
                k=need[(m,q[2])]
                head='\x02'+b[len(q[0]):]
                sig={0:'',1:'-O: Data, ',2:'-O: Data, -homes: O -> List<&2, Nt.Home>, ',3:'~O: Data, ~homes: O -> List<&2, Nt.Home>, '}[k]
                al={x:AL[x] for x in MODS if x!=m}; al[m]=''
                r=rewrite(head,m,need,al,'O','homes','Wk','Bui')
                if q[1]=='type': r=q[0]+'<-O: Data>'+r[1:]
                else: r=q[0]+'('+sig+r[2:]
                b=r
            else: b=b
            out.append(b)
        t='\n'.join(out)
        # imports
        t=t.replace('import ../impl.bend as Bui','import ../walk.bend as Wk').replace('import ../../Link/impl.bend as Lk','import ../../Wasm/Link/impl.bend as Lk').replace('import ../../Object/impl.bend as Ob\n','')
        t=t.replace('../../../../','../../../')
        open(W+m+'.bend','w',encoding='utf8',newline='\n').write(t)
