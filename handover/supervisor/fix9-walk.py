p='src/Incremental/Engine/proofs/found_gets.bend'
s=open(p,encoding='utf-8',newline='').read()
a=s.index('def stop.if(b: Bool'); b=s.index('# The links that are put in')
new='''# the stop at a name of links that are those of the defs t
def stop.if(b: Bool, +k: List<&2, Word(8n)>, +l: Links(), +t: Defs(), a: Alike(Fx.Link, l, Fx.Trie.links(t))) -> {Fx.Stop.if(b, k, l) == Li.Stop.at(Fx.Look.if(b, k, t)) : Fx.Stop}:
  match b:
    case True{}:
      {==}
    case False{}:
      %Np.get.find(Fx.Link, k, l) : {Fx.Stop.of(_) == Li.Stop.at(Fx.Look.of(Nm.Trie.get(Bk.Def, k, t))) : Fx.Stop}
      %Equal.sym(Maybe<&2, Fx.Link>, At(l, k), At(Fx.Trie.links(t), k), alike.at(Fx.Link, l, Fx.Trie.links(t), a, k)) : {Fx.Stop.of(_) == Li.Stop.at(Fx.Look.of(Nm.Trie.get(Bk.Def, k, t))) : Fx.Stop}
      %Equal.sym(Maybe<&2, Fx.Link>, At(Fx.Trie.links(t), k), Fx.Link.may(Nm.Trie.get(Bk.Def, k, t)), Li.get.links(t, k)) : {Fx.Stop.of(_) == Li.Stop.at(Fx.Look.of(Nm.Trie.get(Bk.Def, k, t))) : Fx.Stop}
      Li.stop.may(Nm.Trie.get(Bk.Def, k, t))

def go.same(n: Nat, ks: List<&2, List<&2, Word(8n)>>, +g: Links(), +t: Defs(), +w: Fx.Walk, +a: Alike(Fx.Link, g, Fx.Trie.links(t))) -> {Fx.Links.go(n, Fx.Runs.of(ks), g, Li.Visit.of(w)) == Li.Visit.of(Fx.Walk.go(n, ks, t, w)) : Fx.Visit}:
'''
q=open('src/Compiler/Facts/proofs/links.bend',encoding='utf-8',newline='').read()
import re
def body(name,nxt):
    i=q.index('def '+name+'('); i=q.index('\n',i)+1; return q[i:q.index(nxt,i)]
def port(x):
    x=re.sub(r'\bF\.',r'Fx.',x)
    x=re.sub(r'(?<![\w.])(Visit\.of|visit\.fail|visit\.has|Stop\.at|stop\.runs|stop\.enter|stop\.leave|runs\.names)\(',r'Li.\1(',x)
    return x.replace('Names()','List<&2, List<&2, Word(8n)>>')
g=port(body('go','def rounds('))
g=g.replace('      +g = Fx.Trie.links(t)\n','')
g=g.replace('stop.if(Fx.Walk.seen(w, k), k, t))','stop.if(Fx.Walk.seen(w, k), k, g, t, a))')
g=g.replace(', t, y)) :',', g, t, y, a)) :').replace('go(p, Fx.Look.names(l), g, t, y, a)','go.same(p, Fx.Look.names(l), g, t, y, a)')
g=g.replace('      go(1n+p, rest, t, z)','      go.same(1n+p, rest, g, t, z, a)')
new+=g
new+='def rounds.same(m: Nat, +n: Nat, +g: Links(), +t: Defs(), w: Fx.Walk, +a: Alike(Fx.Link, g, Fx.Trie.links(t))) -> {Fx.Links.rounds(m, n, g, Li.Visit.of(w)) == Fx.Walk.rounds(m, n, t, w) : Fx.Walk}:\n'
r=port(body('rounds','# FACT'))
W='Fx.Walk{seen, out, Nil{}, ok}'
r=r.replace('go(n, Con{k, ks}, t, '+W+')) :','go.same(n, Con{k, ks}, g, t, '+W+', a)) :').replace('Fx.Trie.links(t)','g')
r=r.replace('      rounds(l, n, t, Fx.Walk.go(n, Con{k, ks}, t, '+W+'))','      rounds.same(l, n, g, t, Fx.Walk.go(n, Con{k, ks}, t, '+W+'), a)')
new+=r
new+='''# FACT: so the walk from main, and the book that the solver gets, are the same
def walk.same(+n: Nat, +l: Links(), +t: Defs(), a: Alike(Fx.Link, l, Fx.Trie.links(t))) -> {Fx.Links.walk(n, l) == Fx.Links.walk(n, Fx.Trie.links(t)) : Fx.Walk}:
  Equal.trans(Fx.Walk, Fx.Links.walk(n, l), Fx.Used.walk(n, t), Fx.Links.walk(n, Fx.Trie.links(t)), rounds.same(n, n, l, t, Fx.Walk{Nm.Trie.empty{}, Nil{}, [Pg.Program.name.main()], True{}}, a),
    Equal.sym(Fx.Walk, Fx.Links.walk(n, Fx.Trie.links(t)), Fx.Used.walk(n, t), Li.walk(n, t)))

'''
s=s[:a]+new+s[b:]
# main.asks, links.found, links.whole: m is now the links of the defs t
def sub(name,s):
    i=s.index('def '+name+'('); j=s.index('\ndef ',i+5) if '\ndef ' in s[i+5:] else len(s)
    x=s[i:j]
    x=x.replace('+m: Links()','+t: Defs()').replace('Alike(Fx.Link, l, m)','Alike(Fx.Link, l, Fx.Trie.links(t))')
    x=re.sub(r'(?<![\w.])m(?![\w.])','Fx.Trie.links(t)',x)
    x=x.replace('walk.same(n, l, Fx.Trie.links(t), a)','walk.same(n, l, t, a)').replace('main.asks(d, Fx.Walk.room(), l, Fx.Trie.links(t), a','main.asks(d, Fx.Walk.room(), l, t, a')
    return s[:i]+x+s[j:]
for nme in ('main.asks','links.found','links.whole'): s=sub(nme,s)
s=s.replace('links.found(U32.from_nat(1n+p), Fx.Trie.links(t), Fx.Trie.links(u), ','links.found(U32.from_nat(1n+p), Fx.Trie.links(t), u, ')
s=s.replace('  links.whole(Fx.Trie.links(t), Fx.Trie.links(u), links.all','  links.whole(Fx.Trie.links(t), u, links.all')
open(p,'w',encoding='utf-8',newline='').write(s)
k='src/Incremental/Engine/proofs/kept.bend'
z=open(k,encoding='utf-8',newline='').read()
z=z.replace('Fg.links.whole(ls, Fx.Trie.links(t), a)','Fg.links.whole(ls, t, a)').replace('Fg.links.found(k, ls, Fx.Trie.links(t), a)','Fg.links.found(k, ls, t, a)')
open(k,'w',encoding='utf-8',newline='').write(z)
