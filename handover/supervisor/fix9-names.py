import re
CR={}
def rd(p):
    s=open(p,encoding='utf-8',newline='').read(); CR[p]='\r\n' in s; return s.replace('\r\n','\n')
OUT={}
def wr(p,s): OUT[p]=s
def one(s,a,b,n=1):
    assert s.count(a)==n,(s.count(a),a[:90]); return s.replace(a,b)
def cutdef(s,name,new):
    i=s.index('\ndef '+name+'(')+1; j=s.index('\n\n',i)+2; return s[:i]+new+s[j:]
# the Bool for apart
p='src/Compiler/Build/proofs/fun_names.bend'; s=rd(p)
s=one(s,'import ./kit.bend as K\n','import ./kit.bend as K\nimport ../../../Shared/proofs/kit.bend as Sk\n')
assert s.rstrip('\n').split('\ndef ')[-1].startswith('Funs.apart(')
s=s.rstrip('\n')+'\n\n'; j=len(s)
s=s[:j]+'''# the same as one Bool, which a template can take
def Funs.are_apart(fs: List<&2, Nt.Fun>, +s: Nt.Side, +k: Name()) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{f, rest}:
      Bool.and(Bool.not(Fun.is(f, s, k)), Funs.are_apart(rest, s, k))

def apart.is(fs: List<&2, Nt.Fun>, +s: Nt.Side, +k: Name(), h: Funs.apart(fs, s, k)) -> {Funs.are_apart(fs, s, k) == True{} : Bool}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      (e, r) = h
      Sk.and.i(Bool.not(Fun.is(f, s, k)), Funs.are_apart(rest, s, k), (%Equal.sym(Bool, Fun.is(f, s, k), False{}, e) : {Bool.not(_) == True{} : Bool}; {==}), apart.is(rest, s, k, r))

def apart.of(fs: List<&2, Nt.Fun>, +s: Nt.Side, +k: Name(), +h: {Funs.are_apart(fs, s, k) == True{} : Bool}) -> Funs.apart(fs, s, k):
  match fs:
    case Nil{}:
      Unit{}
    case Con{+f, +rest}:
      (Sk.not.t(Fun.is(f, s, k), Sk.and.l(Bool.not(Fun.is(f, s, k)), Funs.are_apart(rest, s, k), h)), apart.of(rest, s, k, Sk.and.r(Bool.not(Fun.is(f, s, k)), Funs.are_apart(rest, s, k), h)))
'''
wr(p,s)
# shared
p='src/Targets/shared/proofs/walk_prog.bend'; s=rd(p)
i=s.index('# the object of the blocks bs of the home h names def{s, k}'); j=s.index('\n\n',i)+2
s=s[:i]+'''# the object of the functions fs names def{s, k}, when these name it and none of them is one of it. This is one Bool, so
# that a template can take the proof of it (walk_step.bend: known.by). It speaks of any functions, and not of what the
# optimizer makes of blocks: a type at ~limits would have one instance for each target, which the solver does not compare
def Names(-O: Data, homes: O -> List<&2, Nt.Home>, of: List<&2, Nt.Fun> -> O, +fs: List<&2, Nt.Fun>, +s: Nt.Side, +k: List<&2, Word(8n)>) -> Bool:
  Bool.or(Bool.not(Bool.and(Fun.Funs.are_apart(fs, s, k), Fun.Funs.has(fs, s, k))), Bp.Homes.has(homes(of(fs)), Nt.Home.def{s, k}))

'''+s[j:]
old='~names: @+h: Nt.Home -> @+bs: List<&2, Fl.Block> -> @+s: Nt.Side -> @+k: List<&2, Word(8n)> -> Boo.True(Names(~limits, O, homes, of, h, bs, s, k))'
assert s.count(old)>=5; s=s.replace(old,'~names: @+fs: List<&2, Nt.Fun> -> @+s: Nt.Side -> @+k: List<&2, Word(8n)> -> Boo.True(Names(O, homes, of, fs, s, k))')
oldh='~hs: X -> List<&2, Fl.Block> -> List<&2, Nt.Home>, ~has: @+x: X -> @+bs: List<&2, Fl.Block> -> @+s: Nt.Side -> @+k: List<&2, Word(8n)> -> Boo.True(Bool.or(Bool.not(Bool.and(Fs.Blocks.are_of(bs, Nt.Home.rt{}, Fs.Prog.start()), Fun.Funs.has(Sl.Home.funs(~limits, bs), s, k))), Bp.Homes.has(hs(x, bs), Nt.Home.def{s, k})))'
s=one(s,oldh,'~hs: X -> List<&2, Nt.Fun> -> List<&2, Nt.Home>, ~has: @+x: X -> @+fs: List<&2, Nt.Fun> -> @+s: Nt.Side -> @+k: List<&2, Word(8n)> -> Boo.True(Bool.or(Bool.not(Bool.and(Fun.Funs.are_apart(fs, s, k), Fun.Funs.has(fs, s, k))), Bp.Homes.has(hs(x, fs), Nt.Home.def{s, k})))',2)
s=one(s,'-> Named.in(gs, hs(x, bs)):','-> Named.in(gs, hs(x, Sl.Home.funs(~limits, bs))):')
s=one(s,'hs(x, Bp.Start.blocks(~limits, Bd.Known.of(~limits, n, ds)))):','hs(x, Sl.Home.funs(~limits, Bp.Start.blocks(~limits, Bd.Known.of(~limits, n, ds))))):')
i=s.index('      (not.or(Bool.and(Fs.Blocks.are_of(bs, Nt.Home.rt{}'); j=s.index('\n',i)+1
s=s[:i]+'''      +fs = {Sl.Home.funs(~limits, bs) : List<&2, Nt.Fun>}
      (named.by(fs, s, k, Bp.Homes.has(hs(x, fs), Nt.Home.def{s, k}), Jn.home.apart(~limits, bs, Nt.Home.rt{}, Fs.Prog.start(), s, k, o, {==}), Jn.obj.has(~limits, bs, s, k, b, y), has(x, fs, s, k)),
'''+s[j:]
i=s.index('# the homes that the blocks bs name are in hs, when hs has')
s=s[:i]+'''def named.by(+fs: List<&2, Nt.Fun>, +s: Nt.Side, +k: List<&2, Word(8n)>, -c: Bool, a: Fun.Funs.apart(fs, s, k), h: Boo.True(Fun.Funs.has(fs, s, k)), o: Boo.True(Bool.or(Bool.not(Bool.and(Fun.Funs.are_apart(fs, s, k), Fun.Funs.has(fs, s, k))), c))) -> Boo.True(c):
  not.or(Bool.and(Fun.Funs.are_apart(fs, s, k), Fun.Funs.has(fs, s, k)), c, Boo.and.i(Fun.Funs.are_apart(fs, s, k), Fun.Funs.has(fs, s, k), Fun.apart.is(fs, s, k, a), h), o)

'''+s[i:]
s=cutdef(s,'or.drop','''def or.unless(b: Bool, -c: Bool, f: @e: {b == False{} : Bool} -> Boo.True(c)) -> Boo.True(Bool.or(b, c)):
  match b:
    case True{}:
      {==}
    case False{}:
      f({==})

''')
i=s.index('      +hs = {homes(of(Sl.Home.funs(~limits, bs))) : List<&2, Nt.Home>}'); j=s.index('        blocks.named(~limits, ~O, ~homes, ~of, ~names, rest',i)
s=s[:i]+'''      +fs = {Sl.Home.funs(~limits, bs) : List<&2, Nt.Fun>}
      (or.unless(Nt.Home.is_eq(h, Nt.Home.def{s, k}), Bp.Homes.has(homes(of(fs)), Nt.Home.def{s, k}),
        e => named.by(fs, s, k, Bp.Homes.has(homes(of(fs)), Nt.Home.def{s, k}), Jn.home.apart(~limits, bs, h, 0n, s, k, o, e), Jn.obj.has(~limits, bs, s, k, b, x), names(fs, s, k))),
'''+s[j:]
wr(p,s)
# WASM
p='src/Targets/Wasm/Build/proofs/walk_prog.bend'; s=rd(p)
i=s.index('# x, when the tests before it hold\ndef names.if('); j=s.index('def start.if(',i)
s=s[:i]+'# x, when the tests before it hold\n'+s[j:]
i=s.index('# the object of the blocks bs of the home h names what these name'); j=s.index('# the homes that start the walk',i)
s=s[:i]+'''# the object of the functions fs names what these name
def names(+fs: List<&2, Nt.Fun>, +s: Nt.Side, +k: List<&2, Word(8n)>) -> Boo.True(P.Names(Ob.Obj, Bui.Obj.homes, Ob.Obj.of, fs, s, k)):
  start.if(Fun.Funs.are_apart(fs, s, k), Fun.Funs.has(fs, s, k), Bp.Homes.has(Bui.Obj.homes(Ob.Obj.of(fs)), Nt.Home.def{s, k}),
    o => x => Wo.obj.homes(Ob.Obj.of(fs), s, k, Wo.funs.has(fs, Ob.Obj.empty(), s, k, Boo.or.l(Fun.Funs.has(fs, s, k), Wo.Obj.has(Ob.Obj.empty(), s, k), x), Fun.apart.of(fs, s, k, o))))

# the object of the runtime rt, with the functions fs
def Start.of(rt: Ob.Obj, fs: List<&2, Nt.Fun>) -> List<&2, Nt.Home>:
  Bui.Obj.homes(Lk.Runtime.with(rt, fs))

def start.names(+rt: Ob.Obj, +fs: List<&2, Nt.Fun>, +s: Nt.Side, +k: List<&2, Word(8n)>) -> Boo.True(Bool.or(Bool.not(Bool.and(Fun.Funs.are_apart(fs, s, k), Fun.Funs.has(fs, s, k))), Bp.Homes.has(Start.of(rt, fs), Nt.Home.def{s, k}))):
  start.if(Fun.Funs.are_apart(fs, s, k), Fun.Funs.has(fs, s, k), Bp.Homes.has(Start.of(rt, fs), Nt.Home.def{s, k}),
    o => x => Wo.obj.homes(Lk.Runtime.with(rt, fs), s, k, Wo.with.start(rt, fs, s, k, x, Fun.apart.of(fs, s, k, o))))

'''+s[j:]
wr(p,s)
# SPIR-V
p='src/Targets/Spirv/Build/proofs/walk_prog.bend'; s=rd(p)
i=s.index('# x, when one of the tests before it needs it\ndef names.if('); j=s.index('def start.if(',i)
s=s[:i]+'# x, when one of the tests before it needs it\n'+s[j:]
i=s.index('# the functions of the blocks bs name what these blocks name'); j=s.index('# the functions of the start: rt has',i)
s=s[:i]+'''# the bodies of the functions fs name what these name
def names(+fs: List<&2, Nt.Fun>, +s: Nt.Side, +k: List<&2, Word(8n)>) -> Boo.True(P.Names(Bs(), b => Sb.Bodies.homes(b), gs => Sb.Obj.of(gs), fs, s, k)):
  start.if(Fun.Funs.are_apart(fs, s, k), Fun.Funs.has(fs, s, k), Bp.Homes.has(Sb.Bodies.homes(Sb.Obj.of(fs)), Nt.Home.def{s, k}), x => Cn.funs.homes.has(fs, Nil{}, s, k, x))

'''+s[j:]
B='Sb.Bodies.homes(Sb.Funs.bodies(rt, Sb.Funs.bodies(fs, Nil{})))'
s=cutdef(s,'start.names','''def start.names(+rt: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +s: Nt.Side, +k: List<&2, Word(8n)>) -> Boo.True(Bool.or(Bool.not(Bool.and(Fun.Funs.are_apart(fs, s, k), Fun.Funs.has(fs, s, k))), Bp.Homes.has(%s, Nt.Home.def{s, k}))):
  start.if(Fun.Funs.are_apart(fs, s, k), Fun.Funs.has(fs, s, k), Bp.Homes.has(%s, Nt.Home.def{s, k}), x => Cn.start.homes.has(rt, fs, s, k, x))

'''%(B,B))
s=one(s,'~(+h => +bs => +s => +k => names(h, bs, s, k))','~(+fs => +s => +k => names(fs, s, k))')
s=one(s,'~(x => bs => Sb.Bodies.homes(Start.of(x, bs))), ~(+x => +bs => +s => +k => start.names(x, bs, s, k))','~(x => fs => Sb.Bodies.homes(Sb.Funs.bodies(x, Sb.Funs.bodies(fs, Nil{})))), ~(+x => +fs => +s => +k => start.names(x, fs, s, k))')
wr(p,s)
# the runtime
p='src/Targets/Wasm/Build/proofs/plain.bend'; s=rd(p)
assert not re.search(r' as (Fa|Csf)\n',s)
s=one(s,'import ../../../../Compiler/Runtime/impl.bend as Rt\n','import ../../../../Compiler/Runtime/impl.bend as Rt\nimport ../../../../Compiler/Flat/impl.bend as Fa\nimport ../../../../Compiler/Build/proofs/start_funs.bend as Csf\n')
s=one(s,'  Pr.both(Oj.Funs.put(rs), Pr.Start.of(ns, g), h, m, Pr.start.little(ns, g))\n','''  %Equal.sym(List<&2, Nt.Fun>, Bd.Start.funs(kn), Sl.Home.funs(~Tune.limits(), Fa.Start.flat(Rt.Rt.start(), ns, Nv.Book.start(Bd.Known.sigs(kn), Pg.Program.name.main()))), Csf.funs.is(~Tune.limits(), kn, ns)) :
    Pr.Small(Ws.Made(List.append(&2, Em.Body, Oj.Funs.put(rs), List.append(&2, Em.Body, Oj.Funs.put(_), Ws.Ends()))))
  Pr.both(Oj.Funs.put(rs), Pr.Start.of(ns, g), h, m, Pr.start.little(ns, g))
''')
wr(p,s)

for p,s in OUT.items(): open(p,'w',encoding='utf-8',newline='').write(s.replace('\n','\r\n') if CR[p] else s)
print('written',len(OUT))
