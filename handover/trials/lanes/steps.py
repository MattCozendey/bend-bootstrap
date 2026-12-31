# steps.py X.spirv FOLDER T GROUPS: the lane 0 of the module on saved buffers, and how many instructions it takes
import sys,struct,array,collections
prog,save,t,groups=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4])
b=open(prog,'rb').read(); w=struct.unpack('<%dI'%(len(b)//4),b[:len(b)//4*4]); n=w[1]; m=w[3:3+n]
bufs=[]
for k in range(4):
    a=array.array('I'); a.frombytes(open(f'{save}/b{k}','rb').read()); bufs.append(a)
bufs[0][0]=0; bufs[0][2]=t
bind={}; built={}; const={}; vs={}; blocks={}; cur=None; first=None; init={}
i=5; ops=collections.Counter()
while i<len(m):
    op=m[i]&65535; l=m[i]>>16; a=m[i+1:i+l]
    if op==71:
        if a[1]==33: bind[a[0]]=a[2]
        if a[1]==11: built[a[0]]=a[2]
    elif op==43: const[a[1]]=a[2]
    elif op==44: const[a[1]]=tuple(const[x] for x in a[2:])
    elif op==59: vs[a[1]]=a[2]; init[a[1]]=const[a[3]] if len(a)>3 else 0
    elif op==248:
        cur=a[0]; blocks[cur]=[]; first=first or cur
    elif cur is not None and op not in(246,247,56): blocks[cur].append((op,a)); ops[op]+=1
    i+=l
inp={28:(0,0,0),24:(groups,1,1),27:(0,0,0),26:(0,0,0),25:(1,1,1),41:0,29:0,36:0,38:groups}
val=dict(const); ref={}; mem={v:init[v] for v in vs}
for v,x in built.items(): mem[v]=inp[x]
M=0xffffffff; steps=0; at=first; prev=None; touched=0
while True:
    nxt=None
    for op,a in blocks[at]:
        steps+=1
        if op==61:
            p=a[2]; r=ref.get(p)
            if r is None: val[a[1]]=mem[p]
            elif r[0]=='b': val[a[1]]=bufs[r[1]][r[2]]
            else: val[a[1]]=mem[r[1]][r[2]]
        elif op==62:
            r=ref.get(a[0])
            if r is None: mem[a[0]]=val[a[1]]
            else: bufs[r[1]][r[2]]=val[a[1]]
        elif op==65:
            v=a[2]
            if v in bind: ref[a[1]]=('b',bind[v],val[a[-1]])
            else: ref[a[1]]=('v',v,val[a[3]])
        elif op==68: val[a[1]]=len(bufs[bind[a[2]]])
        elif op==81: val[a[1]]=val[a[2]][a[3]]
        elif op==128: val[a[1]]=(val[a[2]]+val[a[3]])&M
        elif op==130: val[a[1]]=(val[a[2]]-val[a[3]])&M
        elif op==132: val[a[1]]=(val[a[2]]*val[a[3]])&M
        elif op==134: val[a[1]]=val[a[2]]//val[a[3]]
        elif op==137: val[a[1]]=val[a[2]]%val[a[3]]
        elif op==169: val[a[1]]=val[a[3]] if val[a[2]] else val[a[4]]
        elif op==170: val[a[1]]=val[a[2]]==val[a[3]]
        elif op==171: val[a[1]]=val[a[2]]!=val[a[3]]
        elif op==174: val[a[1]]=val[a[2]]>=val[a[3]]
        elif op==176: val[a[1]]=val[a[2]]<val[a[3]]
        elif op==194: val[a[1]]=val[a[2]]>>val[a[3]]
        elif op==196: val[a[1]]=(val[a[2]]<<val[a[3]])&M
        elif op==197: val[a[1]]=val[a[2]]|val[a[3]]
        elif op==198: val[a[1]]=val[a[2]]^val[a[3]]
        elif op==199: val[a[1]]=val[a[2]]&val[a[3]]
        elif op==205: val[a[1]]=bin(val[a[2]]).count('1')
        elif op==249: nxt=a[0]
        elif op==250: nxt=a[1] if val[a[0]] else a[2]
        elif op==251:
            s=val[a[0]]; nxt=a[1]
            for q in range(2,len(a),2):
                if a[q]==s: nxt=a[q+1]; break
        elif op==253: nxt=-1
        else: raise SystemExit(f'op {op}')
    if nxt==-1: break
    at=nxt
print('built',built,'ops',sorted(ops),'binds',bind); two=bufs[3][4]; rel=128+32*two
print('two',two,'module words',n,'t',t,'steps',steps,'allowed',(1+t)*n,'over' if steps>(1+t)*n else 'fits','| parked',bufs[0][rel+119],'17',bufs[0][rel+17],'idle',bufs[0][rel+121])
