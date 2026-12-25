import re,random,sys
g,n,seed=sys.argv[2],int(sys.argv[3]),int(sys.argv[4]); random.seed(seed)
b=open(sys.argv[1]+'/%s.bendtt'%g).read(); st=[m.start() for m in re.finditer(r'(?m)^\S',b)]+[len(b)]
ch=[b[st[i]:st[i+1]] for i in range(len(st)-1)]
nm=[c.split(' ',1)[0] for c in ch]
out=[]
for i in range(n):
  j=random.randrange(len(ch)); c=ch[j]
  if c.startswith('opaque ') or len(c)>20000: continue
  h=c.index(' : '); body=c[h:]
  body=re.sub(r'(?<![\w.])'+re.escape(nm[j])+r'(?![\w.])','mut%d'%i,body)
  k=random.choice(['var','lab','quan','ref','swap','arg'])
  def sub(rx,f):
    global body
    ms=list(re.finditer(rx,body))
    if not ms: return False
    m=random.choice(ms); body=body[:m.start()]+f(m)+body[m.end():]; return True
  vs=sorted(set(re.findall(r'(?<![\w.])x\d+',body))); labs=sorted(set(re.findall(r'(?<=[({ ])\.[A-Z][\w.]*',body))); refs=[x for x in set(re.findall(r'(?<![\w.])[A-Z][\w.]*',body)) if x in nm]
  ok=False
  if k=='var' and len(vs)>1: ok=sub(r'(?<![\w.])x\d+(?![\w]| :| =>| =|,)',lambda m:random.choice(vs))
  if k=='lab' and len(labs)>1: ok=sub(r'(?<=[({ ])\.[A-Z][\w.]*(?=[, )])',lambda m:random.choice(labs))
  if k=='quan': ok=sub(r'(?<=[ (∀λΣ])[-+](?=[\w(.λ{])',lambda m:random.choice(['','-','+']))
  if k=='ref' and refs: ok=sub(r'(?<![\w.])(?:%s)(?![\w.])'%'|'.join(map(re.escape,refs)),lambda m:random.choice(refs))
  if k=='swap': ok=sub(r'\{==\}',lambda m:'()') if random.random()<.3 else sub(r'(?<=λ)x(\d+)(?= =>)',lambda m:'-x'+m.group(1))
  if k=='arg': ok=sub(r'(?<=[\w)}]) (?:[-+]?)(x\d+)(?=[ )])(?! [:=])',lambda m:'')
  if ok: out.append('mut%d'%i+body)
open(sys.argv[1]+'/m_%s%d.bendtt'%(g,seed),'w').write(''.join(out)+b); print(len(out),'mutants')
