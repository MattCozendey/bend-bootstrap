# collector: the code of Rt.collect in parts
# ==========================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_does.bend as D
import ./gc_held.bend as Hd
import ./gc_funs.bend as Fu
import ./gc_reserve.bend as Rs
import ./gc_steps.bend as St
import ./gc_locals.bend as Lo
import ../../../Shared/proofs/split.bend as Spl
import ../../Flow/impl.bend as Imp

def Code.loaded(+n: Nat) -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.L(3n+n), Rt.Ret(Nt.Status.memory()), Nt.Ins.goto{Rt.L(1n+n), Rt.Exp.loads(n, Rt.L(3n+n), 0n)})

def Code.args(+n: Nat) -> List<&2, Nt.Exp>:
  [Rt.L(2n+n), Rt.N(n), Rt.L(n), Rt.Reg(Nt.Reg.full())]

def Code.gather(+n: Nat) -> Nt.Ins:
  Nt.Ins.call{Rt.Rt.tidy(), Code.args(n), Code.loaded(n)}

def Code.saved(+n: Nat) -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.L(2n+n), Rt.Ret(Nt.Status.memory()), Rt.Ins.save(n, Rt.L(2n+n), 0n, Code.gather(n)))

def Code.all(+n: Nat) -> Nt.Ins:
  Nt.Ins.call{Rt.Rt.reserve(), [Rt.N(n)], Code.saved(n)}

# the locals: the words ws, then those that the code adds
def Ls(+ws: List<&2, Nt.Wd>, +a: Nat, +f: Nt.Fn, +xs: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  Lo.app(ws, Con{Nt.Wd.num{a}, Con{Nt.Wd.hdr{0n, f}, xs}})

def Collect(+k: Nat, +n: Nat, +ws: List<&2, Nt.Wd>, +a: Nat, +f: Nt.Fn, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Sl.Rt.collect(n)}, List.append(&2, Nt.Wd, ws, [Nt.Wd.num{a}, Nt.Wd.hdr{0n, f}]), s, fs)

def collect.code(+k: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +linked: Sp.in.of(y, fs), +n: Nat, +few: Sp.Le(n, 40n), +ws: List<&2, Nt.Wd>, +len: {List.length(&2, Nt.Wd, ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +s: Nt.State) ->
  {Collect(k, n, ws, a, f, s, fs) == Nt.Ins.run(k, Code.all(n), Ls(ws, a, f, []), s, fs) : Nt.Res}:
  -t4 = List.length(&2, Nt.Wd, Ls(ws, a, f, []))
  -t3 = Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.collect(n)})
  +t2 = Rt.Funs.collect(25n, 0n)
  +t1 = Rt.Fun.collect(n)
  St.fun.code(t1, k, Ls(ws, a, f, []), s, fs, {\{Tuple: +z => \{Tuple: +l => _ => Spl.bool.of(Nat.is_lt(n, 25n), b => {t3 == Some{t1} : Maybe<&2, Nt.Fun>}, e => Fu.find(Rt.Runtime.funs.with(y, z), Nat.add(42n, n), t1, fs, l, Fu.at.left(t2, n, List.append(&2, Nt.Fun, Sl.Home.funs(Imp.Rt.lists()), Con{Rt.Fun.head(), Con{Rt.Fun.tail(), Con{Rt.Fun.cons(), List.append(&2, Nt.Fun, Rt.Funs.array(y, z), Rt.Funs.collect(16n, 25n))}}}), t1, (%K.add.zero(n) : {Fu.Fun.at(t2, n) == Some{Rt.Fun.collect(_)} : Maybe<&2, Nt.Fun>}; Fu.at.collect(25n, 0n, n, K.lt.le(n, 25n, e)) : {Fu.Fun.at(t2, n) == Some{t1} : Maybe<&2, Nt.Fun>}))), e => (+m = Nat.sub(n, 25n); +q = K.le.sub(25n, n, K.lt.not(n, 25n, e)); %Equal.trans(Nat, Nat.add(m, 25n), Nat.add(25n, m), n, K.add.comm(m, 25n), q) : {Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.collect(_)}) == Some{Rt.Fun.collect(_)} : Maybe<&2, Nt.Fun>}; Fu.find(Rt.Runtime.funs.with(y, z), Nat.add(111n, m), Rt.Fun.collect(Nat.add(m, 25n)), fs, l, Fu.at.collect(16n, 25n, m, (%Equal.sym(Nat, Nat.add(25n, m), n, q) : Sp.Le(_, 40n); few))))); \{}}; \{}} : @h2: Hp.Ex(Nat, z2 => Fu.Sized(y, fs, z2)) -> {t3 == Some{t1} : Maybe<&2, Nt.Fun>}}(Fu.sized(y, fs, linked)),
    (%Equal.sym(Nat, t4, 2n+n, (%len : {List.length(&2, Nt.Wd, Lo.app(ws, [Nt.Wd.num{a}, Nt.Wd.hdr{0n, f}])) == 2n+_ : Nat}; Lo.len.two.of(ws, Nt.Wd.num{a}, Nt.Wd.hdr{0n, f}))) : K.Yes(Nat.is_eq(2n+n, _)); K.eq.refl(n) : K.Yes(Nat.is_eq(2n+n, t4))))

# Tests
# -----

def test.get(+o: Nt.Test, -a: Maybe<&2, Nt.Wd>, -w: Nt.Wd, -b: Bool, e: {a == Some{w} : Maybe<&2, Nt.Wd>}, h: {Nt.Test.run(o, w, Hd.any()) == Some{b} : Maybe<&2, Bool>}) -> {Nt.Exp.test.run(o, a, Some{Hd.any()}) == Some{b} : Maybe<&2, Bool>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, a, Some{w}, e) : {Nt.Exp.test.run(o, _, Some{Hd.any()}) == Some{b} : Maybe<&2, Bool>}
  h

# the word at the local j ends the run with the word v when it is none
def none.ends(+p: Nat, +ls: List<&2, Nt.Wd>, +j: Nat, +v: Nt.Wd, +d: Nt.Ins, t: Nt.State, +fs: List<&2, Nt.Fun>, +at: {Nt.Wds.get(ls, j) == Some{Nt.Wd.none{}} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Ins.run(1n+p, Rt.If1(Nt.Test.none{}, Rt.L(j), Rt.Ret(v), d), ls, t, fs) == Nt.Res.ret{v, t} : Nt.Res}:
  match t:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      St.if.yes(p, Nt.Test.none{}, Rt.L(j), Sl.Exp.any(), Rt.Ret(v), d, ls, t, fs, test.get(Nt.Test.none{}, Nt.Wds.get(ls, j), Nt.Wd.none{}, True{}, at, {==}))

def adr.goes(+p: Nat, +ls: List<&2, Nt.Wd>, +j: Nat, +v: Nt.Wd, +d: Nt.Ins, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +a: Nat, +at: {Nt.Wds.get(ls, j) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Ins.run(1n+p, Rt.If1(Nt.Test.none{}, Rt.L(j), Rt.Ret(v), d), ls, Hp.State.of(m, r, g), fs) == Nt.Ins.run(1n+p, d, ls, Hp.State.of(m, r, g), fs) : Nt.Res}:
  St.if.no(p, Nt.Test.none{}, Rt.L(j), Sl.Exp.any(), Rt.Ret(v), d, ls, Hp.State.of(m, r, g), fs, test.get(Nt.Test.none{}, Nt.Wds.get(ls, j), Nt.Wd.adr{a}, False{}, at, {==}))

# The first call
# --------------

def snoc.one(+ws: List<&2, Nt.Wd>, +a: Nat, +f: Nt.Fn, +w: Nt.Wd) -> {Nt.Wds.snoc(Ls(ws, a, f, []), w) == Ls(ws, a, f, [w]) : List<&2, Nt.Wd>}:
  Lo.snoc.app(ws, [Nt.Wd.num{a}, Nt.Wd.hdr{0n, f}], w)

# Rt.reserve needs more steps
def first.more(+p: Nat, +n: Nat, +ws: List<&2, Nt.Wd>, +a: Nat, +f: Nt.Fn, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, h: {Rs.Reserve(p, n, m, r, g, fs) == Nt.Res.more{} : Nt.Res}) ->
  {Nt.Ins.run(1n+p, Code.all(n), Ls(ws, a, f, []), Hp.State.of(m, r, g), fs) == Nt.Res.more{} : Nt.Res}:
  St.call.more(p, Rt.Rt.reserve(), [Rt.N(n)], Code.saved(n), Ls(ws, a, f, []), Hp.State.of(m, r, g), fs, [Nt.Wd.num{n}], {==}, h)

# The second call
# ---------------

def Gather.words(+at: Nat, +n: Nat, +a: Nat, +u: Nat) -> List<&2, Nt.Wd>:
  [Nt.Wd.adr{at}, Nt.Wd.num{n}, Nt.Wd.num{a}, Nt.Wd.adr{u}]

def Gather(+k: Nat, +at: Nat, +n: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.tidy()}, Gather.words(at, n, a, Rs.Regs.full(r)), Hp.State.of(m, r, g), fs)

def four(-a: Maybe<&2, Nt.Wd>, -b: Maybe<&2, Nt.Wd>, -c: Maybe<&2, Nt.Wd>, -d: Maybe<&2, Nt.Wd>, -x: Nt.Wd, -y: Nt.Wd, -z: Nt.Wd, -w: Nt.Wd, e: {a == Some{x} : Maybe<&2, Nt.Wd>}, f: {b == Some{y} : Maybe<&2, Nt.Wd>}, g: {c == Some{z} : Maybe<&2, Nt.Wd>}, h: {d == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Wds.cons(a, Nt.Wds.cons(b, Nt.Wds.cons(c, Nt.Wds.cons(d, Some{Nil{}})))) == Some{[x, y, z, w]} : Maybe<&2, List<&2, Nt.Wd>>}:
  -t1 = Nt.Wds.cons(d, Some{Nil{}})
  %Equal.sym(Maybe<&2, Nt.Wd>, a, Some{x}, e) : {Nt.Wds.cons(_, Nt.Wds.cons(b, Nt.Wds.cons(c, t1))) == Some{[x, y, z, w]} : Maybe<&2, List<&2, Nt.Wd>>}
  %Equal.sym(Maybe<&2, Nt.Wd>, b, Some{y}, f) : {Nt.Wds.cons(Some{x}, Nt.Wds.cons(_, Nt.Wds.cons(c, t1))) == Some{[x, y, z, w]} : Maybe<&2, List<&2, Nt.Wd>>}
  %Equal.sym(Maybe<&2, Nt.Wd>, c, Some{z}, g) : {Nt.Wds.cons(Some{x}, Nt.Wds.cons(Some{y}, Nt.Wds.cons(_, t1))) == Some{[x, y, z, w]} : Maybe<&2, List<&2, Nt.Wd>>}
  %Equal.sym(Maybe<&2, Nt.Wd>, d, Some{w}, h) : {Nt.Wds.cons(Some{x}, Nt.Wds.cons(Some{y}, Nt.Wds.cons(Some{z}, Nt.Wds.cons(_, Some{Nil{}})))) == Some{[x, y, z, w]} : Maybe<&2, List<&2, Nt.Wd>>}
  {==}

def gather.exps(+n: Nat, +ws: List<&2, Nt.Wd>, +len: {List.length(&2, Nt.Wd, ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +at: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng) ->
  {Nt.State.exps(Hp.State.of(m, r, g), Code.args(n), Ls(ws, a, f, [Nt.Wd.adr{at}])) == Some{Gather.words(at, n, a, Rs.Regs.full(r))} : Maybe<&2, List<&2, Nt.Wd>>}:
  +xs = {[Nt.Wd.num{a}, Nt.Wd.hdr{0n, f}, Nt.Wd.adr{at}] : List<&2, Nt.Wd>}
  four(Nt.Wds.get(Lo.app(ws, xs), 2n+n), Some{Nt.Wd.num{n}}, Nt.Wds.get(Lo.app(ws, xs), n), Nt.State.exp(Hp.State.of(m, r, g), Rt.Reg(Nt.Reg.full()), Lo.app(ws, xs)), Nt.Wd.adr{at}, Nt.Wd.num{n}, Nt.Wd.num{a}, Nt.Wd.adr{Rs.Regs.full(r)},
    Lo.local(ws, n, 2n, xs, len), {==}, Lo.local(ws, n, 0n, xs, len), {\{Sp.Regs: _ => _ => _ => _ => _ => _ => _ => _ => {==}; \{}} : @r2: Sp.Regs -> {Nt.State.exp(Hp.State.of(m, r2, g), Rt.Reg(Nt.Reg.full()), Lo.app(ws, xs)) == Some{Nt.Wd.adr{Rs.Regs.full(r2)}} : Maybe<&2, Nt.Wd>}}(r))

def second.step(+p: Nat, +n: Nat, +ws: List<&2, Nt.Wd>, +len: {List.length(&2, Nt.Wd, ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +at: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +t: Nt.State,
  h: {Gather(p, at, n, a, m, r, g, fs) == Nt.Res.ret{w, t} : Nt.Res}) ->
  {Nt.Ins.run(1n+p, Code.gather(n), Ls(ws, a, f, [Nt.Wd.adr{at}]), Hp.State.of(m, r, g), fs) == Nt.Ins.run(1n+p, Code.loaded(n), Ls(ws, a, f, [Nt.Wd.adr{at}, w]), t, fs) : Nt.Res}:
  %Lo.snoc.app(ws, [Nt.Wd.num{a}, Nt.Wd.hdr{0n, f}, Nt.Wd.adr{at}], w) : {Nt.Ins.run(1n+p, Code.gather(n), Ls(ws, a, f, [Nt.Wd.adr{at}]), Hp.State.of(m, r, g), fs) == Nt.Ins.run(1n+p, Code.loaded(n), _, t, fs) : Nt.Res}
  St.call.step(p, Rt.Rt.tidy(), Code.args(n), Code.loaded(n), Ls(ws, a, f, [Nt.Wd.adr{at}]), Hp.State.of(m, r, g), fs, Gather.words(at, n, a, Rs.Regs.full(r)), w, t, gather.exps(n, ws, len, a, f, at, m, r, g), h)
