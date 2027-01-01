import re,sys
f=sys.argv[1]; t=open(f).read()
t='\n'.join(l.split('#')[0] for l in t.split('\n') if not l.startswith('import'))
defs=set(re.findall(r'^(?:def|type) ([\w.]+)',t,re.M))
KW=set('def match case type Data Unit Empty Nat U32 Bool List Maybe True False Nil Con Some None Inl Inr Tuple _ Type is if else let'.split())
for b in re.split(r'\n(?=def )',t):
    m=re.match(r'\s*def ([\w.]+)',b)
    if not m: continue
    bound=set(re.findall(r'[+\-(,{ @]([a-z]\w*)\s*:',b))|set(re.findall(r'\+(\w+)',b))|set(re.findall(r'(\w+) =>',b))|set(re.findall(r'^\s*(\w+) = ',b,re.M))
    for p in re.findall(r'^\s*\((.*?)\) = ',b,re.M)+re.findall(r'case (.*?):$',b,re.M): bound|=set(re.findall(r'\w+',p))
    toks=set(re.findall(r'(?<![\w.])([a-z][\w.]*)',b))
    bad=[x for x in toks if x not in defs and x not in bound and x not in KW and x.split('.')[0] not in bound and not re.match(r'^\d',x)]
    if bad: print(m.group(1),sorted(bad))
