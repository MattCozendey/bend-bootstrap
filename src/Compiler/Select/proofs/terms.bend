# names for the terms that the proofs of this area write again and again

import Base
import ../../Native/impl.bend as Im
import ../../Runtime/impl.bend as Im2
import ../../../Book/impl.bend as Im3
import ../../Flow/impl.bend as Im4
import ../impl.bend as Im5
import ../../../Shared/shared.bend as Sh
import ../../../Program/impl.bend as Im6
import ../../../Session/impl.bend as Im7
import ../../Flow/spec.bend as Sp
import ../../Code/impl.bend as Im8
import ../../Runtime/program.bend as Pr
import ../../Names/impl.bend as Im9

def ret.nth(as: List<&2, Im4.Atom>) -> Im4.Code:
  Im4.Code.ret{Im5.Atoms.nth(as, 0n)}

def jump.Loc(f2: Im.Fn) -> Im4.Code:
  Im4.Code.jump{f2, [Im5.Loc(3n), Im5.Loc(2n), Im5.Loc(1n)]}

def app.L() -> Im.Ins:
  Im5.Ins.app(True{}, Im2.L(1n), Im2.L(2n), Im2.L(3n))

def If1.Q2() -> Im.Ins:
  Im2.If1(Im.Test.pair{Im3.Quan.Q2{}}, Im2.L(0n), Im2.Frame(Im4.Rt.pair_a(Im3.Quan.Q2{}), Im2.L(1n), Im.Exp.load{Im2.L(0n), 1n}, Im2.Go(Im5.Rt.eval(), [Im.Exp.load{Im2.L(0n), 0n}, Im2.L(2n)])), Im5.Ins.give(Im2.L(0n), Im2.L(1n)))

def If1.L(+t: Bool) -> Im.Ins:
  Im2.If1(Im.Test.nil{}, Im2.L(6n), Im2.Go(Im2.Rt.call(t), [Im2.L(3n), Im2.L(0n), Im2.L(5n), Im2.L(2n)]), Im2.Frame(Im4.Rt.apply(t), Im2.L(2n), Im2.L(6n), Im2.Go(Im2.Rt.call(t), [Im2.L(3n), Im2.L(0n), Im2.L(5n), Im2.L(7n)])))

def arm.nth(as: List<&2, Im4.Atom>, k: List<&2, Word(8n)>, +r: Nat, +z0: Nat, x: Im4.Code, +m: Nat, +env: List<&2, Im5.Sym>, +ks: List<&2, Im5.Known>, +ws: List<&2, Im5.Held>, +h: Im.Home, +all: List<&2, Im4.Block>, o: Im4.Code, y: Im4.Code) -> Im4.Code:
  Im4.Code.arm{Im5.Atoms.nth(as, 0n), k, r, Im5.Code.join(z0, x, Nat.add(r, m), Im5.Syms.more(env, r, m), ks, ws, h, all), Im5.Code.join(z0, o, m, env, ks, ws, h, all), Im5.Code.join(z0, y, m, env, ks, ws, h, all)}

def is_le.of5(left: Nat) -> Bool:
  Nat.is_le(Im4.Split.room(), left)

def join.op(z0: Nat, d: Im4.Code, +m: Nat, env: List<&2, Im5.Sym>, o: Im4.Op, as: List<&2, Im4.Atom>, ks: List<&2, Im5.Known>, ws: List<&2, Im5.Held>, h: Im.Home, all: List<&2, Im4.Block>) -> Im4.Code:
  Im5.Code.join(z0, d, 1n+m, Im5.Syms.more(env, 1n, m), Con{Im5.Known.op{m, Im5.Op.on(o, as)}, ks}, ws, h, all)

def of.loc(n: Nat) -> Im5.Env:
  Im5.Env.of(Im5.Held.env(n, Im.Exp.loc{0n}, 1n, 2n))

def of.env(n: Nat) -> Im5.Env:
  Im5.Env.of(Im5.Held.env(n, Im.Exp.loc{1n}, 0n, 1n))

def seen.named(l: List<&2, Word(8n)>, e: Im.Exp) -> Im.Exp:
  Im5.Exp.seen(Im5.Tree.named(l), e)

def con.con3(y: Im4.Val, j: List<&2, Word(8n)>, ws: Im4.Val) -> Im4.Val:
  Im4.Val.con{y, Im4.Val.con{Im4.Val.lab{j}, ws}}

def lab.quan3() -> Im.Wd:
  Im.Wd.lab{Im8.Name.quan(True{})}

def gen.with2(c: Im4.Code, +m: Nat, env: Im5.Env, k: Im.Exp) -> Im5.Gen:
  Im5.Code.gen(c, Im5.Env.with([Im.Exp.loc{1n+m}, Im.Exp.loc{2n+m}], env), k, 3n+m)

def append.of3(env: List<&2, Im5.Sym>, bs: List<&2, Im5.Sym>) -> List<&2,  Im5.Sym>:
  List.append(&2, Im5.Sym, env, bs)

def is_u32.nth(ks: List<&2, Im5.Known>, as: List<&2, Im4.Atom>) -> Bool:
  Im5.Atom.is_u32(ks, Im5.Atoms.nth(as, 0n))

def fits.most(b: Im4.Block) -> Bool:
  Im4.Block.fits(b, Sp.Room.most())

def op.add() -> Im.Exp:
  Im.Exp.op{Im.Op.add{}, Im2.L(2n), Im2.N(1n)}

def ctor.leaf(vs: Im4.Val) -> Im4.Val:
  Im4.Val.ctor{Im5.Name.leaf(), vs}

def not.of2(rest: List<&2, Sp.Part>, g: Im.Home) -> Bool:
  Bool.not(Sp.Parts.has(rest, g))

def val.half(+i: Nat, +n: Nat, +b: Im4.Val, +a: Im4.Val, +w: Im4.Val) -> Maybe<&2, Im4.Val>:
  Im4.Pick.val(Nat.is_lt(i, Im.Nat.half(n)), Maybe.map(&2, Im4.Val, Im4.Val, a1 => Im4.Node.val(a1, b), Im4.Val.write(a, Im.Nat.half(n), i, w)), Maybe.map(&2, Im4.Val, Im4.Val, b1 => Im4.Node.val(a, b1), Im4.Val.write(b, Im.Nat.half(n), Nat.sub(i, Im.Nat.half(n)), w)))

def lab.quan2() -> Im.Wd:
  Im.Wd.lab{Im8.Name.quan(False{})}

def gen.loc(c2: Im4.Code, env: Im5.Env, +n2: Nat) -> Im5.Gen:
  Im5.Code.gen(c2, env, Im.Exp.loc{n2}, 1n+n2)

def con.nil(w: Word(32n)) -> Im4.Val:
  Im4.Val.con{Im4.Val.word{32n, w}, Im4.Val.nil{}}

def Tup.Lab(j: List<&2, Word(8n)>, ws: Im4.Val) -> Im3.Term:
  Im3.Term.Tup{Im3.Quan.Q1{}, Im3.Term.Lab{j}, Sp.Val.term(ws, True{})}

def is_le.of4(left: Nat) -> Bool:
  Nat.is_le(Im4.Row.room(), left)

def run.is_ctor(v: Im.Wd) -> Maybe<&2, Bool>:
  Im.Test.run(Im.Test.is_ctor{}, v, Im.Wd.none{})

def exact.leaf() -> Im.Test:
  Im.Test.exact{Im5.Name.leaf(), 1n}

def and.jumps(c: Im4.Code, +B: List<&2, Im4.Block>, m: Im4.Code) -> Bool:
  Bool.and(Sp.Code.jumps(c, B), Sp.Code.jumps(m, B))

def run.Q2(w: Im.Wd) -> Maybe<&2, Bool>:
  Im.Test.run(Im.Test.pair{Im3.Quan.Q2{}}, w, Im.Wd.none{})

def run.pair(w: Im.Wd) -> Maybe<&2, Bool>:
  Im.Test.run(Im.Test.pair{Im3.Quan.Q1{}}, w, Im.Wd.none{})

def is_le.of3(q: Nat) -> Bool:
  Nat.is_le(Im2.Start.pages(), q)

def go.snoc(vs: Im4.Val, u: Im4.Val) -> Bool:
  Im4.Val.is_data.go(Im4.Val.snoc(vs, u), True{})

def same.node(j: List<&2, Word(8n)>) -> Bool:
  Im9.Name.same(j, Im5.Name.node())

def if.is_data(v: Im4.Val, k1: List<&2, Word(8n)>, p: Nat) -> Im5.Tree:
  Im5.Tree.if(Im4.Val.is_data(v), Im5.Tree.of(k1, 1n+p))

def new.fn(f2: Im.Fn, h: Im.Home, u: Nat) -> Im4.Code:
  Im5.Code.new(f2, Im.Home.fn(h, u))

def con.nat(n: Nat) -> Im4.Val:
  Im4.Val.con{Im4.Val.nat{n}, Im4.Val.nil{}}

def same.leaf(j: List<&2, Word(8n)>) -> Bool:
  Im9.Name.same(j, Im5.Name.leaf())

def is_lt.of2(vs1: Im4.Val) -> Bool:
  Nat.is_lt(Im4.Val.length(vs1), 16n)

def eq.L() -> Im.Ins:
  Im2.Eq(Im2.L(4n), Im2.N(1n), Im.Ins.ret{Im2.Op1(Im.Op.data{}, Im2.L(6n))}, Im.Ins.ret{Im2.L(6n)})

def of.locs(n: Nat) -> Im5.Env:
  Im5.Env.of(Im5.Exp.locs(n, 0n, Nil{}))

def ctor.nil() -> Im.Wd:
  Im.Wd.ctor{Im6.Program.name.nil()}

def is_le.of2(left: Nat) -> Bool:
  Nat.is_le(Im4.Put.room(), left)

def if.any(+env: Im5.Env, +a: Im4.Atom, +k: Im.Exp) -> Im.Ins:
  Im.Ins.if{Im.Test.exp{}, Im5.Atom.exp(env, a), Im5.Exp.any(), Im.Ins.goto{Im5.Exp.code(Im5.Atom.exp(env, a)), [Im5.Atom.exp(env, a), k]}, Im.Ins.jump{Im.Fn.rt{Im5.Rt.eval()}, [Im5.Atom.exp(env, a), k]}}

def ctor.node(vs: Im4.Val) -> Im4.Val:
  Im4.Val.ctor{Im5.Name.node(), vs}

def join.more(z0: Nat, d: Im4.Code, +m: Nat, env: List<&2, Im5.Sym>, ks: List<&2, Im5.Known>, ws: List<&2, Im5.Held>, h: Im.Home, all: List<&2, Im4.Block>) -> Im4.Code:
  Im5.Code.join(z0, d, 1n+m, Im5.Syms.more(env, 1n, m), ks, ws, h, all)

def with.locs2(r: Nat, n: Nat, env: Im5.Env) -> Im5.Env:
  Im5.Env.with(Im5.Exp.locs(r, n, Nil{}), env)

def op.node(lo: Bool) -> Im4.Code:
  Im4.Code.op{Im4.Op.ctor{Im5.Name.node(), Im5.Loc.halves(lo, 4n, 1n)}, Im5.Code.both(6n, Im5.Loc(5n), 7n)}

def join.ret(z: Nat, +n: Nat, b1: Im4.Atom, ks: List<&2, Im5.Known>, ws: List<&2, Im5.Held>, h: Im.Home, all: List<&2, Im4.Block>) -> Im4.Code:
  Im5.Code.join(z, Im4.Code.ret{Im5.Loc(0n)}, 1n+n, [Im5.Sym.pair(b1, Im5.Loc(n))], ks, ws, h, all)

def State.regs(max: Nat, oks: List<&2, Bool>) -> Im.State:
  Im.State{Nil{}, Pr.Start.regs(), Im2.Start.pages(), max, oks}

def is_eq.quan(q: List<&2, Word(8n)>) -> Bool:
  Sh.Name.is_eq(q, Im8.Name.quan(True{}))

def is_eq.wnil(k: List<&2, Word(8n)>) -> Bool:
  Sh.Name.is_eq(k, Im6.Program.name.wnil())

def ptr.pair(d: Bool, j: Nat) -> Im.Wd:
  Im.Wd.ptr{Im.Cell.pair{Im3.Quan.Q1{}}, d, j, True{}}

def with.loc3(+n: Nat, env: Im5.Env) -> Im5.Env:
  Im5.Env.with(Con{Im.Exp.loc{1n+n}, Im5.Exp.loads(2n, n, 0n)}, env)

def lab.quan(q: Im3.Quan) -> Im4.Val:
  Im4.Val.lab{Im8.Name.quan(Im8.Quan.is_dead(q))}

def next.State2(c2: Im4.Code, env24: Im4.Val, fs: List<&2, Im4.Frame>) -> Im4.Step:
  Im4.Step.next{Im4.State{c2, env24, fs}}

def run.none(x: Im.Wd) -> Maybe<&2, Bool>:
  Im.Exp.test.run(Im.Test.arr{}, Some{x}, Some{Im.Wd.none{}})

def with.locs(n: Nat, env: Im5.Env) -> Im5.Env:
  Im5.Env.with(Im5.Exp.locs(2n, n, Nil{}), env)

def not.rt(g: Im.Home) -> Bool:
  Bool.not(Im.Home.is_eq(g, Im.Home.rt{}))

def code.of(a: Im4.Atom, env: List<&2, Im5.Sym>, n: Nat, ws: List<&2, Im5.Held>) -> Im4.Code:
  Im5.Got.code(Im5.Gots.of([a], env, n), as => m => Im5.Helds.code(ws, ret.nth(as)))

def snoc.snoc(g: Im4.Val, x: Im4.Val, y: Im4.Val) -> Im4.Val:
  Im4.Val.snoc(Im4.Val.snoc(g, x), y)

def fits.room2(h: Im4.Code, left: Nat) -> Bool:
  Im4.Code.fits(h, Nat.sub(left, Im4.Row.room()))

def tup.lab(k1: List<&2, Word(8n)>, vs1: Im4.Val) -> Im4.Val:
  Im4.Val.tup{Im3.Quan.Q1{}, Im4.Val.lab{k1}, Im4.Val.chain(vs1)}

def unword.term(p: Nat, r: Im4.Val) -> Maybe<&2, Word(p)>:
  Im6.Program.unword(p, Sp.Val.term(r, False{}))

def size.fn(f: Im.Fn, h: Im.Home, u: Nat) -> Im4.Code:
  Im5.Code.size(f, Im.Home.fn(h, u))

def if.none(n: Nat, cm: Im.Ins, ch: Im.Ins) -> Im.Ins:
  Im.Ins.if{Im.Test.none{}, Im.Exp.loc{n}, Im5.Exp.any(), cm, ch}

def let.half(+l: Nat, c: Im.Ins) -> Im.Ins:
  Im.Ins.let{Im5.Exp.half(l, True{}), Im.Ins.let{Im5.Exp.half(l, False{}), c}}

def index.is_nil(b: Im4.Atom, +v: Im4.Val, y: Im4.Val, y2: Im4.Val) -> Maybe<&2, Maybe<&2, Im4.Val>>:
  Im4.Val.index(Im4.Atom.is_nil(b), v, y, y2, n0 => i0 => Im4.Val.look(v, n0, i0))

def con.word(n3: Nat, w: Word(n3)) -> Im4.Val:
  Im4.Val.con{Im4.Val.word{n3, w}, Im4.Val.nil{}}

def con.bool(d2: Bool, n3: Nat, w: Word(n3)) -> Im4.Val:
  Im4.Val.con{Im4.Val.bool(d2), con.word(n3, w)}

def con.ctor(h: List<&2, Word(8n)>, n: Nat, w: Word(n)) -> Im4.Val:
  Im4.Val.con{Im4.Val.ctor{h, Im4.Val.nil{}}, con.word(n, w)}

def words.len(xs: List<&2, Word(8n)>) -> Nat:
  Im.Byte.words(Sh.Name.len(xs))

def length.of3(rest: List<&2, Im4.Atom>) -> Nat:
  List.length(&2, Im4.Atom, rest)

def max.room(y: Im4.Code, z: Im4.Code) -> Nat:
  Nat.max(Im4.Code.room(y), Im4.Code.room(z))

def of.main() -> List<&2, Im.Fun>:
  Im2.Runtime.funs.of(Im2.Layout.main())

def con.con2(v2: Im4.Val, w3: Im4.Val, e2: Im4.Val) -> Im4.Val:
  Im4.Val.con{v2, Im4.Val.con{w3, e2}}

def words.of2(v: Im4.Val) -> Nat:
  Sp.Maybe.words(Some{v}, False{})

def add.of22(v: Im4.Val, v2: Im4.Val) -> Nat:
  Nat.add(words.of2(v), words.of2(v2))

def are_of.rt(bs: List<&2, Im4.Block>) -> Bool:
  Sp.Blocks.are_of(bs, Im.Home.rt{}, Sp.Prog.start())

def Tup.Q12(a: Im3.Term, b: Im3.Term) -> Im3.Term:
  Im3.Term.Tup{Im3.Quan.Q1{}, a, b}

def ptr.ctor(j: List<&2, Word(8n)>, c: Nat, d: Bool, a: Nat, u: Bool) -> Im.Wd:
  Im.Wd.ptr{Im.Cell.ctor{j, c}, d, a, u}

def ctor.length(+k2: List<&2, Word(8n)>, +vs2: Im4.Val, p2: Nat) -> Maybe<&2, Im4.Val>:
  Im4.Fields.ctor(Nat.is_le(Im4.Val.length(Im4.Val.con{Im4.Val.lab{k2}, vs2}), 1n+p2), Im4.Val.con{Im4.Val.lab{k2}, vs2})

def fits.room(h: Im4.Code, left: Nat) -> Bool:
  Im4.Code.fits(h, Nat.sub(left, Im4.Put.room()))

def run.arr(v: Im.Wd) -> Maybe<&2, Bool>:
  Im.Test.run(Im.Test.arr{}, v, Im.Wd.none{})

def if.data() -> Im.Exp:
  Im.Exp.if{Im.Test.data{}, Im2.L(6n), Im5.Exp.any(), Im2.L(4n), Im2.N(0n)}

def atom.imm() -> Im5.Sym:
  Im5.Sym.atom{Im4.Atom.imm{Im4.Val.opq{}}}

def with.loc2(+n: Nat, env: Im5.Env) -> Im5.Env:
  Im5.Env.with([Im.Exp.loc{n}, Im.Exp.loc{1n+n}], env)

def load.loc(j: Nat) -> Im.Exp:
  Im.Exp.load{Im.Exp.loc{j}, 0n}

def append.of2(st: List<&2, Im4.Block>, ps: List<&2, Sp.Part>) -> List<&2,  Im4.Block>:
  List.append(&2, Im4.Block, st, Sp.Parts.blocks(ps))

def tup.Q1(a: Im4.Val, b: Im4.Val) -> Im4.Val:
  Im4.Val.tup{Im3.Quan.Q1{}, a, b}

def add.of2(as: List<&2, Im4.Atom>) -> Nat:
  Nat.add(2n, List.length(&2, Im4.Atom, as))

def with.loads(n: Nat, env: Im5.Env) -> Im5.Env:
  Im5.Env.with(Im5.Exp.loads(2n, n, 0n), env)

def is_eq.leaf(j: List<&2, Word(8n)>) -> Bool:
  Sh.Name.is_eq(j, Im5.Name.leaf())

def default.imm(env: List<&2, Im5.Sym>, i: Nat) ->  Im5.Sym:
  Maybe.default(&2, Im5.Sym, List.get(&2, Im5.Sym, env, i), Im5.Sym.atom{Im4.Atom.imm{Im4.Val.opq{}}})

def gen.with(d: Im4.Code, +n: Nat, env: Im5.Env, k: Im.Exp) -> Im5.Gen:
  Im5.Code.gen(d, Im5.Env.with(Im5.Exp.loads(2n, n, 0n), env), k, 1n+n)

def con.lab(j: List<&2, Word(8n)>, a: Im4.Val, rest: Im4.Val) -> Im4.Val:
  Im4.Val.con{Im4.Val.lab{j}, Im4.Val.con{a, rest}}

def is_eq.of2(n: Nat, vs: Im4.Val) -> Bool:
  Nat.is_eq(n, Im4.Val.length(vs))

def next.State(mc: Im4.Code, env: Im4.Val, w: Im4.Val, fs: List<&2, Im4.Frame>) -> Im4.Step:
  Im4.Step.next{Im4.State{mc, Im4.Val.snoc(env, w), fs}}

def op.ctor() -> Im4.Code:
  Im4.Code.op{Im4.Op.ctor{Im5.Name.node(), [Im5.Loc(1n), Im5.Loc(0n)]}, Im4.Code.ret{Im5.Loc(2n)}}

def of.of(j: List<&2, Word(8n)>) -> Im5.Fields:
  Im5.Fields.of(Im.Special.of(j))

def is_exact.of2(+l: List<&2, Word(8n)>, c2: Im4.Code, c3: Im4.Code, a: Im4.Atom, r: Nat) -> Bool:
  Im5.Arm.is_exact(of.of(l), c2, c3, a, l, r)

def gen.of(+i: List<&2, Word(8n)>, +q: Nat, ea: Im.Exp, m: Nat, env: Im5.Env, c1: Im4.Code, k: Im.Exp) -> Im5.Gen:
  Im5.Arm.gen(of.of(i), Im5.Tree.of(i, q), q, i, ea, m, env, env2 => n2 => Im5.Code.gen(c1, env2, k, n2))

def snoc.loc(env: Im5.Env, n: Nat) -> Im5.Env:
  Im5.Env.snoc(env, Im.Exp.loc{1n+n})

def length.of2(env: Im5.Env, rest: List<&2, Im4.Atom>) -> Nat:
  List.length(&2, Im.Exp, Im5.Atom.exps(env, rest))

def hdr.of2(env: Im5.Env, rest: List<&2, Im4.Atom>, f: Im.Fn) -> Im.Wd:
  Im.Wd.hdr{2n+length.of2(env, rest), f}

def is_eq.wcon(k: List<&2, Word(8n)>) -> Bool:
  Sh.Name.is_eq(k, Im6.Program.name.wcon())

def if.exp(+ea: Im.Exp, +k: Im.Exp) -> Im.Ins:
  Im.Ins.if{Im.Test.exp{}, ea, Im5.Exp.any(), Im.Ins.goto{Im5.Exp.code(ea), [ea, k]}, Im.Ins.jump{Im.Fn.rt{Im5.Rt.eval()}, [ea, k]}}

def fix.ptr(+j: Nat, c: Im.Ins) -> Im.Ins:
  Im.Ins.fix{Im.Test.ptr{}, Im.Exp.loc{j}, Im5.Exp.any(), Im.Exp.load{Im.Exp.loc{j}, 0n}, Im5.Rt.leaf(), [Im.Exp.loc{j}], c}

def Tup.Q1(j: List<&2, Word(8n)>, v: Im3.Term) -> Im3.Term:
  Im3.Term.Tup{Im3.Quan.Q1{}, Im3.Term.Lab{j}, v}

def put.join(+b1: Im4.Atom, +b2: Im4.Atom, +b3: Im4.Atom, +b4: Im4.Atom, z: Nat, +n: Nat, ks: List<&2, Im5.Known>, +ws: List<&2, Im5.Held>, h: Im.Home, all: List<&2, Im4.Block>, f: Im.Fn, b0: Im4.Atom, b5: Im4.Atom) -> Im4.Code:
  Im4.Code.put{b1, b2, b3, b4, Im5.Code.join(z, Im4.Code.ret{Im5.Loc(0n)}, 2n+n, [Im5.Sym.pair(Im5.Loc(1n+n), Im5.Loc(n))], ks, ws, h, all), Im5.Helds.code(ws, Im4.Code.jump{f, [b0, b1, b2, b3, b4, b5]})}

def at.join(+b1: Im4.Atom, +b2: Im4.Atom, +b3: Im4.Atom, +b4: Im4.Atom, z: Nat, n: Nat, ks: List<&2, Im5.Known>, +ws: List<&2, Im5.Held>, h: Im.Home, all: List<&2, Im4.Block>, +f: Im.Fn, +b0: Im4.Atom, +b5: Im4.Atom) -> Im4.Code:
  Im4.Code.at{b1, b2, b3, put.join(b1, b2, b3, b4, z, n, ks, ws, h, all, f, b0, b5), Im5.Helds.code(ws, Im4.Code.jump{f, [b0, b1, b2, b3, b4, b5]})}

def goto.code() -> Im.Ins:
  Im.Ins.goto{Im5.Exp.code(Im2.L(0n)), [Im2.L(0n), Im2.L(1n)]}

def give.L() -> Im.Ins:
  Im5.Ins.give(Im2.L(0n), Im2.L(1n))

def with.loc(+n: Nat, env: Im5.Env) -> Im5.Env:
  Im5.Env.with([Im.Exp.loc{1n+n}, Im.Exp.loc{1n+1n+n}], env)

def is_eq.do(j: List<&2, Word(8n)>) -> Bool:
  Sh.Name.is_eq(j, Im7.Session.name.do())

def is_eq.nil(k: List<&2, Word(8n)>) -> Bool:
  Sh.Name.is_eq(k, Im6.Program.name.nil())

def is_eq.con(k: List<&2, Word(8n)>) -> Bool:
  Sh.Name.is_eq(k, Im6.Program.name.con())

def con.con(a: Im4.Val, b: Im4.Val) -> Im4.Val:
  Im4.Val.con{a, Im4.Val.con{b, Im4.Val.nil{}}}

def call.split() -> Im.Ins:
  Im.Ins.call{Im5.Rt.split(), [Im2.L(0n)], Im2.Go(Im5.Rt.eval(), [Im2.L(2n), Im2.L(1n)])}

def gen.snoc(d: Im4.Code, env: Im5.Env, +m: Nat, k: Im.Exp) -> Im5.Gen:
  Im5.Code.gen(d, Im5.Env.snoc(env, Im.Exp.loc{m}), k, 1n+m)

def If1.nil(+t: Bool) -> Im.Ins:
  If1.L(t)

def If1.pair() -> Im.Ins:
  Im2.If1(Im.Test.pair{Im3.Quan.Q0{}}, Im2.L(0n), Im2.Frame(Im4.Rt.pair_b(Im3.Quan.Q0{}), Im2.L(1n), Im.Exp.load{Im2.L(0n), 0n}, Im2.Go(Im5.Rt.eval(), [Im.Exp.load{Im2.L(0n), 1n}, Im2.L(2n)])), Im2.If1(Im.Test.pair{Im3.Quan.Q1{}}, Im2.L(0n), Im2.Frame(Im4.Rt.pair_a(Im3.Quan.Q1{}), Im2.L(1n), Im.Exp.load{Im2.L(0n), 1n}, Im2.Go(Im5.Rt.eval(), [Im.Exp.load{Im2.L(0n), 0n}, Im2.L(2n)])), If1.Q2()))

def If1.is_ctor() -> Im.Ins:
  Im2.If1(Im.Test.is_ctor{}, Im2.L(0n), call.split(), If1.pair())

def If1.exp() -> Im.Ins:
  Im2.If1(Im.Test.exp{}, Im2.L(0n), goto.code(), Im2.If1(Im.Test.is_ctor{}, Im2.L(0n), call.split(), If1.pair()))

def If1.data() -> Im.Ins:
  Im2.If1(Im.Test.data{}, Im2.L(0n), give.L(), If1.exp())

