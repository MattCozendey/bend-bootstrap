import re,os,sys
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'tmpl.py'),encoding='utf8').read().split('n=[]\n')[0]; exec(src)
TL=('tree.same','tree.other','tree.again','tree.swap'); GL=('get.same','get.other','add.swap','add.again','drop.same','drop.other')
def calls(s,pre):
    for name in TL+GL:
        pat=re.compile(r'(?<![\w.])'+re.escape(pre+name)+r'\('); i=0
        while True:
            m=pat.search(s,i)
            if not m: break
            i=m.end()
            if s[max(0,m.start()-4):m.start()]=='def ': continue
            e=close(s,m.end()); a=split(s[m.end():e-1])
            if a[0].startswith('~'): continue
            if name in TL:
                k={'tree.same':4,'tree.other':5,'tree.again':5,'tree.swap':6}[name]; a=['~'+a[0],'~'+a[k]]+a[1:k]+a[k+1:]
            else: a[0]='~'+a[0]
            s=s[:m.end()]+', '.join(a)+s[e-1:]
    return s
p='src/Shared/proofs/tree.bend'; s=open(p,encoding='utf8',newline='').read()
s=calls(s,'')
for name in TL:
    s=re.sub(r'def '+re.escape(name)+r'\(-A: Data, (.*?), \+z: A(, |\) ->)',lambda m:f'def {name}(~A: Data, ~z: A, {m.group(1)}{m.group(2)}',s)
s=re.sub(r'def ((?:get|add|drop)\.\w+)\(-V: Data',r'def \1(~V: Data',s); open(p,'w',encoding='utf8',newline='').write(s)
U=[]
for d,ds,fs in os.walk('src'):
    ds[:]=[x for x in ds if x!='solver_contract']
    for f in fs:
        p=os.path.join(d,f).replace('\\','/')
        if not p.endswith('.bend') or p=='src/Shared/proofs/tree.bend': continue
        s=q=open(p,encoding='utf8',newline='').read(); m=re.search(r'^import \S*Shared/proofs/tree\.bend as (\w+)$',s,re.M)
        if m: s=calls(s,m.group(1)+'.'); U.append(p)
        if s!=q: open(p,'w',encoding='utf8',newline='').write(s)
print('\n'.join(U))
