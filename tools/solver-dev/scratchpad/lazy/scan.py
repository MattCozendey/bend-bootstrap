# scan.py MODULE GROUP SECS TOTAL [WORKERS]: each def alone, in the order of use; roots of failures, slow ones
import re,sys,subprocess,threading,time,os,select,collections
W='/tmp/claude-0/s/922549226943/scratchpad/ss/'
M,Gp,T,TOT=sys.argv[1],sys.argv[2],float(sys.argv[3]),float(sys.argv[4]); K=int(sys.argv[5]) if len(sys.argv)>5 else 3
b=open(W+Gp+'.bendtt','rb').read(); st=[m.start() for m in re.finditer(rb'(?m)^\S',b)]+[len(b)]
ch=[b[st[i]:st[i+1]] for i in range(len(st)-1)]; nm=[c.split(b' ',1)[0] for c in ch]; ix={}
for i,n in enumerate(nm): ix.setdefault(n,i)
tok=re.compile(rb'(?<!\.)(?<![\w])[A-Za-z_][\w.]*')
use=[{ix[t] for t in set(tok.findall(c)) if t in ix}-{i} for i,c in enumerate(ch)]
order=[];seen=set()
for r in range(len(nm)):
  q=[(r,0)]
  while q:
    v,s=q.pop()
    if s: order.append(v); continue
    if v in seen: continue
    seen.add(v); q.append((v,1)); q.extend((u,0) for u in use[v] if u not in seen)
bad={};waits=set();times={};lock=threading.Lock();t0=time.time();pos=[0]
env=dict(os.environ,COMPUTE='0')
def nxt():
  with lock:
    while pos[0]<len(order):
      j=order[pos[0]];pos[0]+=1
      if any(u in bad or u in waits for u in use[j]): waits.add(j);continue
      return j
def work():
  p=None
  def start():
    p=subprocess.Popen(['bun',W+'child.ts',W+M+'.wasm',W+Gp+'.book'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,env=env); p.stdout.readline(); return p
  p=start()
  while time.time()-t0<TOT:
    j=nxt()
    if j is None: break
    p.stdin.write(b'%d\n'%j);p.stdin.flush()
    r,_,_=select.select([p.stdout],[],[],T)
    l=p.stdout.readline().split() if r else [b'',b'TIME',b'%d'%(T*1000)]
    if len(l)<3: l=[b'',b'DIED',b'0']
    with lock:
      times[j]=float(l[2])
      if l[1]!=b'1': bad[j]=l[1].decode()
    if l[1] in(b'TIME',b'MEM',b'DIED'): p.kill();p.wait();p=start()
  p.kill()
th=[threading.Thread(target=work) for _ in range(K)]
[t.start() for t in th];[t.join() for t in th]
print('%s %s: asked %d of %d, found %d, bad %d, waiting %d, %.0f s, sum %.0f ms'%(M,Gp,len(times),len(nm),len(times)-len(bad),len(bad),len(waits),time.time()-t0,sum(v for k,v in times.items() if k not in bad)))
for j in sorted(bad): print('BAD',j,bad[j],nm[j].decode().replace('_2f_','/').replace('_3a_',':'),len(ch[j]),'%.0f'%times[j])
for v,j in sorted(((times[j],j) for j in times if j not in bad),reverse=True)[:8]: print('slow %.0f'%v,j,nm[j].decode().replace('_2f_','/').replace('_3a_',':'),len(ch[j]))
