# python3 handover/tools/recheck.py LIST OUT SIZE, from the root of the repo: judges the own defs of each file of LIST, SIZE files in one book
import subprocess,sys,re,os,shutil
fs=[l.split()[-1] for l in open(sys.argv[1])]; out=open(sys.argv[2],'a'); n=int(sys.argv[3])
fs=[f for f in fs if f.startswith('src/Targets/Spirv') and '/proofs' in f and os.path.exists(f) and 'lanes_grow_lane' not in f]
NAME=os.path.basename(sys.argv[2]).split('.')[0]
done=set()
try: done=set(l.split()[1] for l in open(sys.argv[2]) if l.startswith('ok '))
except Exception: pass
fs=[f for f in fs if f not in done]
def run(c,t):
    try:
        r=subprocess.run(c,shell=True,capture_output=True,text=True,timeout=t); return r.stdout+r.stderr
    except subprocess.TimeoutExpired: return 'TIMEOUT'
def mang(f,d): return f[:-5].replace('_','__').replace('/','_2f_')+'_3a_'+d.replace('_','__')
def lot(g,i):
    k='.cache/ask/shk-'+NAME; b='.cache/ask/%s.bendtt'%NAME
    shutil.rmtree(k,ignore_errors=True)
    if os.path.exists(b): os.remove(b)
    os.makedirs('.cache/ask',exist_ok=True)
    o=run('bun handover/tools/shake.ts $PWD %s %s'%(k,' '.join(g)),300)
    o+=run('UNCHECKED=1 timeout 900 bun tools/compile.ts %s/root.bend %s'%(k,b),950)
    if not os.path.exists(b):
        if len(g)>1:
            h=len(g)//2; lot(g[:h],i); lot(g[h:],i); return
        out.write('nobook %s %s\n'%(g[0],o[-500:].replace('\n',' '))); out.flush(); return
    heads=set(re.findall(r'^(?:opaque )?(\S+) ',open(b,errors='replace').read(),re.M))
    q=[];miss=0
    for f in g:
        for d in re.findall(r'^def ([A-Za-z0-9_.]+)',open(f).read(),re.M):
            m=mang(f,d)
            if m in heads: q.append(m)
            else: miss+=1
    a=''
    for j in range(0,len(q),900): a+=run('PROGRAM=bin/solver.wasm bash handover/tools/mem.sh 6000 timeout 420 bun src/Solver/scripts/solve.ts %s ask:%s'%(b,','.join(q[j:j+900])),1600)
    bad=[l for l in a.split('\n') if l.startswith('refused') or l.startswith('unknown') or 'rror' in l or 'TIMEOUT' in l]
    tot=re.findall(r'(\d+) found, (\d+) refused, (\d+) unknown',a)
    if len(tot)<(len(q)+899)//900 and len(g)>1:
        h=len(g)//2; lot(g[:h],i); lot(g[h:],i); return
    out.write('lot %d files %d asked %d missing %d: %s\n'%(i,len(g),len(q),miss,tot))
    for l in bad: out.write('  '+l.replace('src_2f_Targets_2f_Spirv_2f_','').replace('Build_2f_proofs_2f_','').replace('_2f_','/').replace('_3a_',':').replace('__','_')[:300]+'\n')
    if sum(int(t[0])+int(t[1])+int(t[2]) for t in tot)>=len(q):
        for f in g: out.write('ok %s\n'%f)
    out.flush()
for i in range(0,len(fs),n): lot(fs[i:i+n],i//n)
out.write('ALLDONE\n'); out.close()
