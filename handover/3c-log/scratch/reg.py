# The registry of homes for any target. usage: reg.py [save]
import bendlib as B,re,sys,os,collections,subprocess
SAVE='save' in sys.argv; P=lambda p:B.norm(B.ROOT+'/'+p); rel=lambda p:p[len(B.ROOT)+1:]
NR=P('Targets/Wasm/Link/proofs/num_reg.bend'); NO=P('Targets/Wasm/Link/proofs/num_order.bend'); RG=P('Targets/shared/proofs/registry.bend'); HO=P('Targets/shared/proofs/home_order.bend')
LS=P('Targets/shared/proofs/label_sorted.bend'); LB=P('Targets/shared/label.bend'); LN=P('Targets/shared/proofs/label_names.bend'); OB=P('Targets/Wasm/Object/impl.bend'); NF=P('Targets/Wasm/Link/proofs/num_func.bend'); NB=P('Targets/Wasm/Link/numbers.bend')
fs=B.load(); old={p:f.text for p,f in fs.items()}
D={n for n in fs[NR].defs}; todo=collections.Counter(); cnt=collections.Counter()
SORT={'Has':lambda a,h:('Has',a),'Is':lambda a,h:('Is',a),'lows':lambda a,h:('lows',a),'self.all':lambda a,h:('self.all',a),'ext':lambda a,h:('ext',a),'Low':lambda a,h:('Low',[h(a[0]),a[1]]),
 'low.find':lambda a,h:('low.find',[a[0],h(a[1]),a[2]]),'low.trans':lambda a,h:('low.trans',[a[0],h(a[1]),h(a[2]),*a[3:]]),'set.find':lambda a,h:('set.find',[a[0],a[1],h(a[2])]),'cut.find':lambda a,h:('cut.find',[a[0],h(a[1]),h(a[2]),a[3]]),
 'set.is':lambda a,h:('set.is',a),'cut.is':lambda a,h:('cut.is',[a[0],h(a[1]),a[2]]),'after':lambda a,h:('after',[a[0],a[1],h(a[2]),a[3]])}
def conv(p,f):
    users=lambda q:any(B.resolve(fs,f,m.group())[0]==q for m in B.tokens(f) if '.' in m.group())
    if not users(NR) and p!=NR: return
    ob=f.need(OB,'Ob')+'.Obj'; g=[a for a,q in f.imports.items() if q==NR][0]
    def home(x):
        m=re.fullmatch(re.escape(g)+r'\.Key\((.*)\)',x,re.S)
        if m: return m[1]
        m=re.match(r'(\w+)\.Part\{',x)
        if m and x.endswith('}'):
            i=x.index('{'); y,_=B.args('('+x[i+1:-1]+')',0); return y[0]
        return f'{g}.home({x})'
    # right to left, so that inner calls are done first
    while True:
        hit=None
        for m in list(B.tokens(f))[::-1]:
            q,r,z=B.resolve(fs,f,m.group())
            if (q==LS and r in SORT or q==LB and r in('Sorted.find','Sorted.set','Sorted.cut')) and f.text[m.end():m.end()+1]=='(':
                a,e=B.args(f.text,m.end())
                if len(a)>1 and re.fullmatch(r'~\w+\.Part(\(\))?',a[0]) and a[1]==f'~{g}.cmp': hit=(m,r,[x for x in a if not x.startswith('~')],e,q); break
        if not hit: break
        m,r,a,e,q=hit
        if q==LB: n,b={'Sorted.find':('Find',[a[0],home(a[1])] if len(a)>1 else a),'Sorted.set':('Reg.add',a),'Sorted.cut':('Reg.cut',[a[0],home(a[1])])}[r]
        else: n,b=SORT[r](a,home)
        cnt['sorted '+r]+=1
        f.set(f.text[:m.start()]+f'{g}.{n}('+', '.join(b)+')'+f.text[e:])
    # the type of the objects, first
    new=set()
    out=[]; last=0; t=f.text; toks=list(B.tokens(f))
    for m in toks:
        q,r,z=B.resolve(fs,f,m.group())
        if q!=NR: continue
        n=t[m.end():m.end()+1]
        if r=='Obj': 
            assert t[m.end():m.end()+2]=='()',(rel(p),t[m.start()-40:m.end()+20]); out.append(t[last:m.start()]+f'Maybe<&2, {ob}>'); last=m.end()+2; cnt['Obj']+=1; continue
        if r in('Key','same','trans','flip','cmp') and n!='(' or r in('Key','same','trans','flip'): todo[(rel(p),r)]+=1
        if n!='(': todo[(rel(p),r+' as a value')]+=1; continue
        out.append(t[last:m.end()+1]+ob+('' if t[m.end()+1]==')' else ', ')); last=m.end()+1; cnt['arg']+=1
    f.set(''.join(out)+t[last:])
for p,f in list(fs.items()):
    if p!=NR: conv(p,f)
# the homes section of the old order goes to the shared part
o=fs[NO]
for p,f in fs.items():
    if p==NO: continue
    a=[x for x,q in f.imports.items() if q==NO]
    if not a: continue
    a=a[0]; need=[n for n in('Name','name.eq','name.refl') if re.search(r'(?<![\w.])'+a+r'\.'+re.escape(n)+r'(?![\w.])',f.text)]
    if need:
        l=f.need(LN,'Ln')
        for n in need: f.set(re.sub(r'(?<![\w.])'+a+r'\.'+re.escape(n)+r'(?![\w.])',l+'.'+n,f.text)); cnt['names']+=1
txt=o.text
for n in('Name','name.eq','name.refl'):
    k,a,b=o.defs[n]; txt=txt.replace(o.text[a:b],'')
txt=re.sub(r'# Names \(forwarded[^\n]*\n# -+\n+','',txt)
txt=txt.replace('# Link: the orders of the linker\n# ==============================','# The order of homes\n# ==================')
nf=fs[NF]; mv=''
for n in('home.same.l','home.same.r'):
    k,a,b=nf.defs[n]; s=nf.text[a:b]; mv+='\n'+s.rstrip().replace('O.home.eq','home.eq')+'\n'; nf.set(nf.text[:a]+nf.text[b:]); 
oa=[a for a,q in nf.imports.items() if q==NO][0]; nf.set(re.sub(r'(?<![\w.])home\.same\.([lr])\(',oa+r'.home.same.\1(',nf.text))
for p,f in fs.items():
    for a,q in list(f.imports.items()):
        if q==NF and re.search(r'(?<![\w.])'+a+r'\.home\.same\.[lr]',f.text): x=f.need(NO,'O'); f.set(re.sub(r'(?<![\w.])'+a+r'\.home\.same\.',x+'.home.same.',f.text))
txt=txt.rstrip()+'\n'+mv
txt=re.sub(r'^import (\.\S+) as (\w+)$',lambda m:'import '+(lambda r:r if r.startswith('.') else './'+r)(os.path.relpath(B.norm(os.path.join(os.path.dirname(NO),m[1])),os.path.dirname(HO)).replace('\\','/'))+' as '+m[2],txt,flags=re.M)
# paths
for p,f in fs.items():
    if p in(NR,NO): continue
    t=f.text
    for a,q in f.imports.items():
        n={NR:RG,NO:HO}.get(q)
        if n: t=re.sub(r'^import \S+ as '+a+r'$','import '+f.rel(n)+' as '+a,t,flags=re.M)
    f.set(t)
ch=[p for p in fs if fs[p].text!=old[p] and p not in(NR,NO)]
print(cnt); print('by hand',dict(todo))
b0=sum(len(old[p].encode()) for p in ch+[NR,NO]); reg=open('registry.bend',encoding='utf8').read(); b1=sum(len(fs[p].text.encode()) for p in ch)+len(reg.encode())+len(txt.encode()); print('files',len(ch),'bytes',b0,'->',b1)
if SAVE:
    for p in ch: fs[p].save()
    open(HO,'w',encoding='utf8',newline='').write(txt); open(RG,'w',encoding='utf8',newline='').write(reg); os.remove(NR); os.remove(NO)
    open('reg_files.txt','w').write('\n'.join('src/'+rel(p) for p in ch+[HO,RG])+'\n')
else:
    print(txt[:900]); print(txt[-900:])
    for p in ch:
        for l in fs[p].text.split('\n'):
            if re.search(r'\.(Key|same|trans|flip)\(Ob|find\.key|part\.refl',l) : print(rel(p).split('/')[-1],l.strip()[:230])
