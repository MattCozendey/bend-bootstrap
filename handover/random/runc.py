# runc.py KIND SECONDS SEED : run c. Two runs at a time. Log: runc_KIND_SEED.log, a line for each bad case at once
import sys,os,subprocess,random,struct,time,threading,collections,re
kind,secs,seed=sys.argv[1],float(sys.argv[2]),int(sys.argv[3]); os.chdir(os.environ.get('LANES','.'))
rng=random.Random(f'{kind}{seed}'); T=f'rc_{kind}_{seed}'; os.makedirs(T,exist_ok=True)
log=open(f'runc_{kind}_{seed}.log','a',buffering=1); lock=threading.Lock(); C=collections.Counter(); W={}; L={}
ENV={**os.environ,'LP_NUM_THREADS':'1','MESA_SHADER_CACHE_DIR':os.getcwd()+'/warm'}
say=lambda *a: (print(*a,flush=True), print(*a,file=log))
def infile(p,v):
    f=f'{T}/{p}_{"_".join(map(str,v))}.in'
    if not os.path.exists(f): open(f,'wb').write(struct.pack(f'<{len(v)}I',*v))
    return f
def want(p,v):    # the value by the WASM target: no lanes, no SPIR-V
    k=(p,v)
    with lock:
        if k in W: return W[k]
    f=infile(p,v); o=f[:-3]+'.want'
    r=subprocess.run(['bun','src/Compiler/tests/host.ts',f'{p}.wasm',f,o],capture_output=True,text=True,timeout=60)
    w=open(o,'rb').read() if r.returncode==0 else None
    with lock: W[k]=w
    return w
def run(p,v,rounds,pages,check=True,limit=25,one=False):
    f=infile(p,v); e={**ENV}
    if check: e['CHECK']='1'
    try: r=subprocess.run(['host/release/spvhost','--stats','--max-pages',str(pages),'--rounds',rounds,f'{p}{".one" if one else ""}.spirv',f],capture_output=True,env=e,timeout=limit)
    except subprocess.TimeoutExpired: return None,b'',''
    return r.returncode,r.stdout,r.stderr.decode('latin1')
def least(p,v,one=False):    # the least pages with which one lane gives the value
    k=(p,v,one)
    with lock:
        if k in L: return L[k]
    w=want(p,v); ok=lambda m: (lambda r: r[0]==0 and r[1]==w)(run(p,v,'100000:1',m,False,40,one))
    lo,hi=0,2048
    if w is None or not ok(hi): x=None
    else:
        while hi-lo>1:
            m=(lo+hi)//2
            if ok(m): hi=m
            else: lo=m
        x=hi
    with lock: L[k]=x
    return x
def judge(p,v,rounds,pages,low=None):
    w=want(p,v)
    if w is None: C['no wanted value']+=1; return
    x,o,e=run(p,v,rounds,pages); C['runs']+=1
    if x is None: C['no verdict (time)']+=1; say('TIME',p,*v,'max',pages,'least',low,'rounds',rounds[:200]); return
    f=[l for l in e.split('\n') if 'CASE FALSE' in l]
    for t in ('LATER the parked program','LATER the parked first','mode many','WITNESS','BACK from','OFF after the way back','OFF after a refusal, with a ch','OFF after a refusal, without','OFF with noted','STOP begins, last 0, checkpoint true','STOP begins, last 1','STOP begins, last 2'):
        if t in e: C['reached: '+t]+=1
    s=re.search(r'"stops":(\d+)',e); C['with a stop']+= bool(s and int(s[1])>0)
    ok = x==0 and o==w; oom = x==4 and low is not None and pages<low
    C['right']+=ok; C['out of memory below the least']+=oom
    if f or not(ok or oom):
        C['BAD']+=1; n=C['BAD']; open(f'{T}/bad{n}.err','w').write(e)
        say(f'BAD {p} {" ".join(map(str,v))} max {pages} (least {low}) rounds {rounds[:300]}: exit {x} {"right" if o==w else "WRONG" if x==0 else "no value"} | {f[0][:300] if f else e.strip()[-250:]}')
TU=[100,300,500,700,1000,2000,3000,5000,20000,100000,300000]; LA=[1,2,2,3,4,8,8,8,16,32,64]
def rounds(r,least_t=300):
    t=[x for x in TU if x>=least_t]; a=r.random()
    if a<.45: return f'{r.choice(t)}:{r.choice(LA)}'
    if a<.8: return ','.join(f'{r.choice(t)}:{r.choice(LA)}' for _ in range(r.randint(2,9)))
    q=r.choice([6,18,36]); n=r.choice([2,2,3,8]); return ','.join([f'5000:{n}']*q+[f'{r.choice([100000,300000,700000,1000000])}:{n}']*25)
S1=lambda r: r.randint(1,99999)
GEN={'leak':lambda r:(r.randint(3,7),r.choice([50,300,1000,3000,9000]),S1(r),r.randint(0,3)),'large':lambda r:(r.choice([0,1,2,2,2,3,3,3,4]),r.randint(1,4),r.choice([500,3000,10000]),r.randint(1,3),r.choice([5,100,2000,9000]),S1(r)),
 'work':lambda r:(r.randint(0,5),r.randint(2,8),r.randint(20,900),S1(r)),'keep':lambda r:(r.randint(8,13),r.randint(3,40),S1(r)),
 'arrays':lambda r:(r.randint(0,1),r.choice([200,5000,20000,60000]),r.randint(1,6),r.choice([60,2000,9000,40000]),S1(r)),
 'grow':lambda r:(r.choice([2,6,12,24]),r.randint(50,400),r.randint(500,3400),r.randint(1000,16000),S1(r)),
 'deep':lambda r:(r.randint(1,3),r.randint(5,30),r.randint(0,8),r.randint(10,100),S1(r)),
 'later':lambda r:(r.choice([0,1,2,2,2,3,3,3,4]),r.randint(1,4),r.choice([500,3000,10000,20000,40000]),r.randint(1,3),r.choice([5,100,2000,9000]),S1(r))}
def jobs():
    if kind=='usual':
        for c,p in [('work8','work'),('work_four','work'),('work_chain','work'),('a0','arrays'),('a1','arrays'),('t','turns'),('keep11','keep'),('keep14','keep')]:
            b=open(c+'.in','rb').read(); v=struct.unpack(f'<{len(b)//4}I',b)
            for r in '1000000:1 100000:1 100000:2 300000:2 100000:8 400000:8'.split(): yield (p,v,r,2048,None)
        while True:
            p=rng.choice(['work','work','keep','arrays','grow','deep']); yield (p,GEN[p](rng),rounds(rng),2048,None)
    if kind=='later':
        while True: yield ('later',GEN['later'](rng),rounds(rng,500),2048,None)
    if kind=='pages':
        P=[('keep',(11,40,22)),('later',(2,3,3000,2,100,7)),('grow',(6,300,1200,3000,7)),('arrays',(1,5000,3,2000,7)),('work',(0,6,400,7)),('later',(3,3,3000,1,100,7)),('keep',(12,12,5)),('deep',(2,12,5,20,7)),('grow',(12,200,2000,6000,9)),('work',(1,12,300,5))]
        k=seed%len(P)
        while True:
            for p,v in P[k:]+P[:k]:
                l=least(p,v); o=least(p,v,True); say(f'LEAST {p} {v}: {l} pages for one lane, {o} in the module of one lane')
                if l is None: C['no least']+=1; continue
                if o is not None and l>o: C['BAD']+=1; say(f'BAD one lane needs more than in the module of one lane: {p} {v}')
                for m in range(max(1,l-3),l+70): yield (p,v,rounds(rng,1000),m,l)
            k=0; P=[(p,GEN[p](rng)) for p,_ in P]
    if kind=='arrays':    # work beside the parked program that wants arrays: few pages, and many
        while True:
            p=rng.choice(['leak','leak','large','later']); v=GEN[p](rng)
            if rng.random()<.5: yield (p,v,rounds(rng),2048,None); continue
            l=least(p,v)
            if l is None: C['no least']+=1; continue
            for _ in range(3): yield (p,v,rounds(rng),l+rng.randint(0,60),l)
    if kind=='arrpages':
        P=[('leak',(7,9000,5,0)),('leak',(5,3000,77,2)),('large',(2,3,3000,2,100,7)),('large',(3,2,3000,1,100,7)),('leak',(6,1000,9,3))]
        while True:
            for p,v in P:
                l=least(p,v); o=least(p,v,True); say(f'LEAST {p} {v}: {l} pages for one lane, {o} in the module of one lane')
                if l is None: C['no least']+=1; continue
                if o is not None and l>o: C['BAD']+=1; say(f'BAD one lane needs more than in the module of one lane: {p} {v}')
                for m in range(max(1,l-3),l+60): yield (p,v,rounds(rng,500),m,l)
            P=[(p,GEN[p](rng)) for p,_ in P]
    if kind=='memory':
        N={}
        while True:
            p=rng.choice(['work','keep','grow','arrays','later','deep','leak','large']); q=N.setdefault(p,[])
            if len(q)<4: q.append(GEN[p](rng))
            v=rng.choice(q); l=least(p,v)
            if l is None: C['no least']+=1; continue
            yield (p,v,rounds(rng),l+rng.choice([rng.randint(0,12),rng.randint(0,120),rng.randint(0,800),-rng.randint(1,8)]) if l>8 else l,l)
G=jobs(); end=time.time()+secs; gl=threading.Lock()
def work():
    while time.time()<end:
        with gl:
            j=next(G)
        try: judge(*j)
        except Exception as x: say('TOOL',j[0],j[1],repr(x)[:200]); C['tool']+=1
def beat():
    while time.time()<end: time.sleep(60); print('at',int(secs-(end-time.time())),dict(C),file=log)
threading.Thread(target=beat,daemon=True).start()
ts=[threading.Thread(target=work) for _ in range(2)]; [t.start() for t in ts]; [t.join() for t in ts]
say(f'END {kind} seed {seed}:',dict(C))
