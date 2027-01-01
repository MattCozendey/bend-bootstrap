import re,json,os,sys
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import gen
os.chdir('/tmp/walk_wasm')
need={(m,n):k for m,n,k in json.load(open(os.path.dirname(os.path.abspath(__file__))+'/need.json'))}
need={k:v for k,v in need.items() if k!=('walk_homes','or.none')}
rd=lambda p:open(p,encoding='utf8').read()
def wr(p,t): open(p,'w',encoding='utf8',newline='\n').write(t)
MODS=gen.MODS
# 1. impl
p='src/Targets/Wasm/Build/impl.bend'; t=rd(p)
a=t.index('# what the compiler makes of a def\n'); e=t.index('# the homes ts of hs are all new')
t=t[:a]+'''# Objects
# -------
#
# The walk over the homes of a program (Targets/shared/walk.bend), for objects of WASM.

# the homes that the object o names
def Obj.homes(o: Ob.Obj) -> List<&2, Nt.Home>:
  Ob.Obj.homes(o, Nil{})

# the object of the side s of the def d
def Known.out(kn: Bui.Known, s: Nt.Side, d: Bk.Def) -> Wk.Out<Ob.Obj>:
  Wk.Known.out(~Ob.Obj, ~Ob.Obj.of, kn, s, d)

def Known.made(d: Maybe<&2, Bk.Def>, kn: Bui.Known, s: Nt.Side) -> Maybe<&2, Wk.Out<Ob.Obj>>:
  Wk.Known.made(~Ob.Obj, ~Ob.Obj.of, d, kn, s)

def Book.get(b: Bui.Book, h: Nt.Home) -> Wk.Got<Bui.Book, Ob.Obj>:
  Wk.Book.get(~Ob.Obj, ~Ob.Obj.of, b, h)

# Programs
# --------

'''+t[e:]
t=t.replace('hs: Lk.Homes<Seen>','hs: Lk.Homes<Wk.Seen<Ob.Obj>>').replace('Seen.obj(Lk.Homes.get(Seen, h, hs))','Wk.Seen.obj(Ob.Obj, Lk.Homes.get(Wk.Seen<Ob.Obj>, h, hs))')
t=t.replace('w: Walk<Bui.Book>','w: Wk.Walk<Bui.Book, Ob.Obj>').replace('case Walk{_, hs','case Wk.Walk{_, hs')
t=t.replace('Program.walk(~Bui.Book, ~Book.get, Bui.Book.defs(b), Ob.Obj.homes(rt, Nil{}), b)','Wk.Program.walk(~Bui.Book, ~Ob.Obj, ~Obj.homes, ~Book.get, Bui.Book.defs(b), Obj.homes(rt), b)')
t=t.replace('import ../../../Compiler/Naive/impl.bend as Nv\n','').replace('import ../../../Compiler/Face/impl.bend as Fc\n','').replace('import ../../../Compiler/Drive/impl.bend as Dr\n','').replace('import ../../../Compiler/Select/impl.bend as Sl\n','')
t=t.replace('import ../../../Compiler/Build/impl.bend as Bui\n','import ../../../Compiler/Build/impl.bend as Bui\nimport ../../shared/walk.bend as Wk\n')
a=t.index('# a program that is too large is compiled again'); e=t.index('# the module of the book ds, given its core trie')
t=t[:a]+'''# (Targets/shared/walk.bend)
def Book.build.of(rt: Ob.Obj, ds: Nm.Trie<Bk.Def>, kn: Bui.Known) -> List<&2, Word(8n)>:
  Wk.Book.build(~Ob.Obj, ~Book.module, ~Book.module, ~Status.module, rt, ds, kn)

'''+t[e:]
wr(p,t)
# 2. walk_book and walk_prog of WASM keep only what is of WASM
p='src/Targets/Wasm/Build/proofs/walk_book.bend'; t=rd(p)
a=t.index('# Objects\n# -------'); e=t.index('# Parts\n# -----')
t=t[:a]+'''# Objects
# -------

# the object that the book b has for the home h
def Obj(b: Bd.Book, h: Nt.Home) -> Maybe<&2, Ob.Obj>:
  Swb.Obj(~Ob.Obj, ~Ob.Obj.of, b, h)

# FACT: what the walk of the book b from the homes ss gives (walk_ok.bend)
def book.walk(+b: Bd.Book, +ss: List<&2, Nt.Home>) -> O.Walked(Bd.Book, Bui.Program.walk(~Bd.Book, ~Bui.Book.get, Bd.Book.defs(b), ss, b), ss, g => Obj(b, g), y => q => {y == b : Bd.Book}):
  Swb.book.walk(~Ob.Obj, ~Bui.Obj.homes, ~Ob.Obj.of, b, ss)

# the same with the parts of the book
def defs.walk(+t: Nm.Trie<Bk.Def>, +kn: Bd.Known, +ss: List<&2, Nt.Home>) -> O.Walked(Bd.Book, Bui.Program.walk(~Bd.Book, ~Bui.Book.get, t, ss, Bd.Book{t, kn}), ss, g => Obj(Bd.Book{t, kn}, g), y => q => {y == Bd.Book{t, kn} : Bd.Book}):
  book.walk(Bd.Book{t, kn}, ss)

'''+t[e:]
a=t.index('# each item of ms is in qs'); e=t.index('def edits.same(')
t=t[:a]+t[e:]
t=t.replace('Found(','Swb.Found(Ob.Obj, ').replace('found.all(qs, ss','Swb.found.all(Ob.Obj, Bui.Obj.homes, qs, ss')
t=t.replace('import ../impl.bend as Bui\n','import ../impl.bend as Bui\nimport ../../../shared/proofs/walk_book.bend as Swb\n')
wr(p,t)
p='src/Targets/Wasm/Build/proofs/walk_prog.bend'; t=rd(p)
def cut(t,a,e):
    i=t.index(a); j=t.index(e,i); return t[:i]+t[j:]
t=cut(t,'# the homes of the items qs, the oldest first, then r','def none.some(')
t=cut(t,'def none.some(','def part.same(')
t=t.replace('obj.blocks(kn, s, d, o, e)','Swb.obj.blocks(~Ob.Obj, ~Ob.Obj.of, kn, s, d, o, e)').replace('      none.some({Objs(','      Swb.none.some(Ob.Obj, {Objs(')
t=cut(t,'# Each home once\n','# The program is closed\n')
t=cut(t,'# the parts of the items qs in the program of ds','def The.obj(')
t=t.replace('  Wb.Obj(Bd.Book{Bd.Defs.of(ds), Bd.Known.of(n, ds)}, g)\n','  P.The(~Ob.Obj, ~Ob.Obj.of, n, ds, g)\n',1)
t=cut(t,'def or.f(','# the homes that start the walk: those')
i=t.index('# the homes that start the walk: those')
names='''# x, when the tests before it hold
def names.if(a: Bool, b: Bool, c: Bool, -x: Bool, f: @p: Boo.True(a) -> @q: {b == False{} : Bool} -> @r: Boo.True(c) -> Boo.True(x)) -> Boo.True(Bool.or(Bool.not(a), Bool.or(b, Bool.or(Bool.not(c), x)))):
  match a b c:
    case False{} _ _:
      {==}
    case True{} True{} _:
      {==}
    case True{} False{} False{}:
      {==}
    case True{} False{} True{}:
      f({==}, {==}, {==})

def start.if(a: Bool, b: Bool, -x: Bool, f: @p: Boo.True(a) -> @r: Boo.True(b) -> Boo.True(x)) -> Boo.True(Bool.or(Bool.not(Bool.and(a, b)), x)):
  match a b:
    case False{} _:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      f({==}, {==})

# the object of the blocks bs of the home h names what these name, but for h
def names(+h: Nt.Home, +bs: List<&2, Fl.Block>, +s: Nt.Side, +k: List<&2, Word(8n)>) -> Boo.True(P.Names(Ob.Obj, Bui.Obj.homes, Ob.Obj.of, h, bs, s, k)):
  names.if(Fs.Blocks.are_of(bs, h, 0n), Nt.Home.is_eq(h, Nt.Home.def{s, k}), Fun.Funs.has(Sl.Home.funs(bs), s, k), Bp.Homes.has(Bui.Obj.homes(Ob.Obj.of(Sl.Home.funs(bs))), Nt.Home.def{s, k}),
    o => e => x => Wo.obj.homes(Ob.Obj.of(Sl.Home.funs(bs)), s, k, Wo.funs.has(Sl.Home.funs(bs), Ob.Obj.empty(), s, k, Boo.or.l(Fun.Funs.has(Sl.Home.funs(bs), s, k), Wo.Obj.has(Ob.Obj.empty(), s, k), x), Jn.home.apart(bs, h, 0n, s, k, o, e))))

# the object of the runtime rt, with the functions of the blocks bs
def Start.of(rt: Ob.Obj, bs: List<&2, Fl.Block>) -> List<&2, Nt.Home>:
  Bui.Obj.homes(Lk.Runtime.with(rt, Sl.Home.funs(bs)))

def start.names(+rt: Ob.Obj, +bs: List<&2, Fl.Block>, +s: Nt.Side, +k: List<&2, Word(8n)>) -> Boo.True(Bool.or(Bool.not(Bool.and(Fs.Blocks.are_of(bs, Nt.Home.rt{}, Fs.Prog.start()), Fun.Funs.has(Sl.Home.funs(bs), s, k))), Bp.Homes.has(Start.of(rt, bs), Nt.Home.def{s, k}))):
  start.if(Fs.Blocks.are_of(bs, Nt.Home.rt{}, Fs.Prog.start()), Fun.Funs.has(Sl.Home.funs(bs), s, k), Bp.Homes.has(Start.of(rt, bs), Nt.Home.def{s, k}),
    o => x => Wo.obj.homes(Lk.Runtime.with(rt, Sl.Home.funs(bs)), s, k, Wo.with.start(rt, Sl.Home.funs(bs), s, k, x, Jn.home.apart(bs, Nt.Home.rt{}, Fs.Prog.start(), s, k, o, {==}))))

'''
t=t[:i]+names+t[i:]
a=t.index('  (+io, (cs, cl)) = f\n'); e=t.index('# The module\n# ----------',a)
t=t[:a]+'''  P.old.ok(~Ob.Obj, ~Bui.Obj.homes, ~Ob.Obj.of, ~names, qs, n, ds, Start.homes(rt, Bd.Known.of(n, ds)), P.start.named(~Ob.Obj, ~Start.of, ~start.names, rt, n, ds), f)

'''+t[e:]
t=cut(t,'def start.same(','# the program that Build links')
t=cut(t,'def walk.facts(','def facts.items(')
t=cut(t,'def prog.source(','# what the walk of the book links')
t=t.replace('%prog.source(','%P.prog.source(').replace('%start.same(','%P.start.same(').replace('walk.facts(k, ','Swb.ended.facts(Ob.Obj, Bui.Obj.homes, Bd.Book, k, ').replace('Items.old(qs, ','P.Items.old(Ob.Obj, qs, ').replace('Items.old(rest, ','P.Items.old(Ob.Obj, rest, ')
t=t.replace('import ../impl.bend as Bui\n','import ../impl.bend as Bui\nimport ../../../shared/proofs/walk_book.bend as Swb\nimport ../../../shared/proofs/walk_prog.bend as P\n')
wr(p,t)
for m in MODS: os.remove(f'src/Targets/Wasm/Build/proofs/{m}.bend')
# 3. every user
files=[os.path.join(d,f) for d,_,fs in os.walk('src') for f in fs if f.endswith('.bend')]
n=0
for f in files:
    if f.startswith('src/Targets/shared') or '/Spirv/' in f or f=='src/Targets/Wasm/Build/impl.bend': continue
    t=rd(f)
    if not re.search(r'import \S*Wasm/Build/impl\.bend as Bui|import (\.\./|\./)impl\.bend as Bui',t) or ('Targets/Wasm/Build' not in f and 'Wasm/Build/impl.bend' not in t): 
        if not re.search(r'Wasm/Build/proofs/walk_(homes|step|go|ends|ok)\.bend',t): continue
    o=t; al={}
    for m in MODS:
        q=re.search(r'^import (\S*?(?:Targets/Wasm/Build/proofs/|\./))'+m+r'\.bend as (\w+)$',t,re.M)
        if q:
            al[m]=q[2]; up=q[1]
            new=('../../../shared/proofs/' if up=='./' else up.replace('Targets/Wasm/Build/proofs/','Targets/shared/proofs/'))
            t=t.replace(q[0],f'import {new}{m}.bend as {q[2]}')
    im,body=re.match(r'((?:(?!def |type |law ).*\n)*)([\s\S]*)',t).groups()
    if 'Wasm/Build/proofs/walk_prog' in f or f.endswith('Build/proofs/walk_book.bend') or 'Wp.' in body:
        for x in ('none.some','obj.blocks','start.same','walk.facts'):
            pass
    body=re.sub(r'(?<![\w.])Bui\.Out\.of\(','Wk.Out.of(~Ob.Obj, ~Ob.Obj.of, ',body)
    body=gen.rewrite.__globals__['rewrite_consumer'](body,need,al)
    if re.search(r'(?<![\w.])Wk\.',body):
        q=re.search(r'^import (\S*)Wasm/Build/impl\.bend as Bui$',im,re.M)
        if q: w=q[1]+'shared/walk.bend'
        else:
            k=re.search(r'^import (\.\.?/)impl\.bend as Bui$',im,re.M)
            w='../../../shared/walk.bend' if k[1]=='../' else '../../shared/walk.bend'
            q=k
        im=im.replace(q[0]+'\n',q[0]+'\nimport '+w+' as Wk\n')
    if re.search(r'(?<![\w.])Ob\.',body) and not re.search(r' as Ob$',im,re.M):
        q=re.search(r'^import (\S*)Wasm/Build/impl\.bend as Bui$',im,re.M)
        if q: w=q[1]+'Wasm/Object/impl.bend'
        else:
            q=re.search(r'^import (\.\.?/)impl\.bend as Bui$',im,re.M); w='../../Object/impl.bend' if q[1]=='../' else '../Object/impl.bend'
        im=im.replace(q[0]+'\n',q[0]+'\nimport '+w+' as Ob\n')
    t=im+body
    if t!=o: wr(f,t); n+=1
print('changed',n)
