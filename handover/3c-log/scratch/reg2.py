import re
R='WORKTREE/src/'
E='Incremental/Engine/proofs/'; L='Targets/Wasm/Link/proofs/'
rd=lambda p:open(R+p,encoding='utf8').read()
def wr(p,t): open(R+p,'w',encoding='utf8',newline='').write(t)
def drop(t,n):
    t2,k=re.subn(r'(?:^# [^\n]*\n)*^def '+re.escape(n)+r'\(.*?(?=\n\n|\Z)\n*','',t,count=1,flags=re.M|re.S); assert k==1,n; return t2
O='Ob.Obj, '
p=E+'prog_items.bend'; t=rd(p)
for n in('part.refl','find.key'): t=drop(t,n)
t,k=re.subn(r'\(Equal\.cong\(Maybe<&2, Nb\.Part>, Maybe<&2, Ob\.Obj>, m => G\.Its\(Ob\.Obj, m\), G\.Find\(Ob\.Obj, g, h\).*?\n.*?find\.key\(g, h, o\), x\)\),\n\s*gets\.of','(G.has.get(Ob.Obj, g, h, o, x), gets.of',t,flags=re.S); assert k==1; wr(p,t)
p=E+'prog_one.bend'; t=rd(p)
for n in('find.key','get.has','has.if','has.get','part.refl'): t=drop(t,n)
t=t.replace('(has.get(e,','(G.get.has(Ob.Obj, e,').replace(' get.has(g, i, o, a)',' G.has.get(Ob.Obj, g, i, o, a)'); assert not re.search(r'(?<![.\w])(get\.has|has\.get)\(',t); wr(p,t)
p=E+'prog_test.bend'; t=rd(p); t=t.replace('Po.get.has(','G.has.get(Ob.Obj, '); wr(p,t)
p=L+'num_again.bend'; t=rd(p)
for n in('has.if','get.has','find.key','has.get'): t=drop(t,n)
t=re.sub(r'(?<![.\w])(get\.has|has\.get)\(',r'G.\1(Ob.Obj, ',t).replace('La.set.all(~Nb.Part, ~G.cmp, ','G.set.all(Ob.Obj, ').replace('La.cut.all(~Nb.Part, ~G.cmp, g, G.Key(Ob.Obj, h)','G.cut.all(Ob.Obj, g, h'); wr(p,t)
p=L+'num_pages.bend'; t=rd(p)
for n in('reg.key','reg.get','reg.refl'): t=drop(t,n)
t=re.sub(r'(?<![.\w])reg\.get\(','G.has.get(Ob.Obj, ',t); wr(p,t)
p=L+'num_many.bend'; t=rd(p); t=t.replace('Pg.reg.get(','G.has.get(Ob.Obj, '); wr(p,t)
p=L+'fn_laws.bend'; t=rd(p); t=t.replace('count.if(G.cmp(Ob.Obj, G.Key(Ob.Obj, h), Pt.Part{i, p}), ','count.if(Hm.Home.cmp(h, i), '); wr(p,t)
p='Targets/shared/proofs/registry.bend'; t=rd(p)
a='# Objects by their homes\n'; t=t.replace(a,'''def flip(-O: Data, +a: Pt.Part<O>, +b: Pt.Part<O>) -> {cmp(O, b, a) == Ord.flip(cmp(O, a, b)) : Cmp}:
  O.home.flip(home(O, a), home(O, b))

'''+a,1); wr(p,t)
