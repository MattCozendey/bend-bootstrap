# Fair edits and the turns of a linker for any target. usage: fair.py [save]
import bendlib as B,re,sys,os,collections
SAVE='save' in sys.argv; P=lambda p:B.norm(B.ROOT+'/'+p)
NE=P('Targets/Wasm/Link/proofs/num_edit.bend'); TN=P('Incremental/Engine/proofs/turns.bend'); TU=P('Targets/shared/proofs/turns.bend'); OB=P('Targets/Wasm/Object/impl.bend'); BE=P('Targets/shared/backend.bend')
fs=B.load(); old={p:f.text for p,f in fs.items()}; cnt=collections.Counter(); odd=[]
f=B.File.__new__(B.File); f.path=TU; f.text=open('turns.bend',encoding='utf8').read(); f.parse(); fs[TU]=f
def drop(f,names):
    for n in names:
        k,a,b=f.defs[n]; t=f.text; c=t.rfind('\n\n',0,a)+2; 
        if not all(l.startswith('#') for l in t[c:a].split('\n') if l) or re.search(r'^# -+$',t[c:a],re.M): c=a
        f.set(t[:c]+t[b:])
# the WASM turns become names for the shared ones
t=fs[TN]
def conv(p,f):
    hit=[m for m in B.tokens(f) if (lambda r:(r[0]==NE and r[1] in('Fair','Edited','Edited.if','Edit.home','Def.is','Edit')) or (r[0]==TN and r[1]=='Turn'))(B.resolve(fs,f,m.group())) ]
    if not hit or p==TN: return
    tu=f.need(TU,'Tu'); ob=f.need(OB,'Ob')+'.Obj'; be=f.need(BE,'Be'); s=f.text; out=[]; last=0
    for m in list(B.tokens(f)):
        q,r,z=B.resolve(fs,f,m.group()); e=m.end(); n=s[e:e+1]
        if m.start()<last: continue
        if s[max(0,m.start()-4):m.start()]=='def ' : continue
        if q==NE and r in('Fair','Edited','Edited.if','Edit.home'):
            if n!='(': odd.append((p.split('/')[-1],m.group())); continue
            out.append(s[last:m.start()]+f'{tu}.{r}({ob}, '); last=e+1; cnt[r]+=1
        elif q==NE and r=='Def.is': out.append(s[last:m.start()]+f'{tu}.Home.is_def'); last=e; cnt[r]+=1
        elif q==NE and r=='Edit' and s[e:e+2]=='()': out.append(s[last:m.start()]+f'Maybe<&2, {be}.Edit<{ob}>>'); last=e+2; cnt[r]+=1
        elif q==TN and r=='Turn':
            if n=='{': out.append(s[last:m.start()]+f'{tu}.Turn'); last=e; cnt['Turn{']+=1
            elif n!='(': out.append(s[last:m.start()]+m.group()+'()'); last=e; cnt['Turn()']+=1
    f.set(''.join(out)+s[last:])
for p,f in list(fs.items()):
    if p!=TU: conv(p,f)
drop(fs[NE],['Edit','Edit.home','Edited.if','Edited','Def.is','Fair'])
f=t; tu=f.need(TU,'Tu'); 
O='Ob.Obj, Ob.Obj'
new={'Users':f'def Users() -> Data:\n  {tu}.Users()\n\n','Turn':f'def Turn() -> Data:\n  {tu}.Turn<{O}>\n\n','Turns':f'def Turns() -> Data:\n  {tu}.Turns({O})\n\n','Turns.homes':f'def Turns.homes(ts: Turns()) -> G.Reg(Ob.Obj):\n  {tu}.Turns.homes({O}, ts)\n\n'}
for x,ty in(('runtime','Ob.Obj'),('edits','List<&2, Be.Edit<Ob.Obj>>'),('users','Users()'),('odd','List<&2, Nt.Home>')): new['Turn.'+x]=f'def Turn.{x}(t: Turn()) -> {ty}:\n  {tu}.Turn.{x}({O}, t)\n\n'
s=f.text
for n,(k,a,b) in sorted(f.defs.items(),key=lambda z:-z[1][1]):
    if n in new: s=s[:a]+new[n]+s[b:]
    else:
        d=s[a:b]; d=re.sub(r'(?<![\w.])Turn(?![\w.({])','Turn()',d); d=re.sub(r'(?<![\w.])E\.Fair\(',f'{tu}.Fair(Ob.Obj, ',d); s=s[:a]+d+s[b:]
f.set(s)
ch=[p for p in fs if p==TU or fs[p].text!=old.get(p)]
print(cnt,odd[:20]); print('files',len(ch),'bytes',sum(len(old.get(p,'')) for p in ch),'->',sum(len(fs[p].text) for p in ch))
for p in ch:
    if p!=TU: B.prune(fs[p]) if False else None
if SAVE:
    for p in ch: fs[p].save()
print(fs[TN].text[600:4200])
