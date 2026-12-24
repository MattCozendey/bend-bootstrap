# collector: the code of Rt.collect in parts
# ==========================================

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_does.bend as D
import ./gc_held.bend as Hd
import ./gc_funs.bend as Fu
import ./gc_reserve.bend as Rs
import ./gc_gather.bend as Ga
import ./gc_steps.bend as St
import ./gc_locals.bend as Lo

def Code.loaded(+n: Nat) -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.L(3n+n), Rt.Ret(Nt.Status.memory()), Nt.Ins.goto{Rt.L(1n+n), Rt.Exp.loads(n, Rt.L(3n+n), 0n)})

def Code.args(+n: Nat) -> List<&2, Nt.Exp>:
  [Rt.L(2n+n), Rt.N(n), Rt.L(n), Rt.Reg(Nt.Reg.full())]

def Code.gather(+n: Nat) -> Nt.Ins:
  Nt.Ins.call{Rt.Rt.gather(), Code.args(n), Code.loaded(n)}

def Code.saved(+n: Nat) -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.L(2n+n), Rt.Ret(Nt.Status.memory()), Rt.Ins.save(n, Rt.L(2n+n), 0n, Code.gather(n)))

def Code.all(+n: Nat) -> Nt.Ins:
  Nt.Ins.call{Rt.Rt.reserve(), [Rt.N(n)], Code.saved(n)}

# the locals: the words ws, then those that the code adds
def Ls(+ws: List<&2, Nt.Wd>, +a: Nat, +f: Nt.Fn, +xs: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  Lo.app(ws, Con{Nt.Wd.num{a}, Con{Nt.Wd.hdr{0n, f}, xs}})

def Collect(+k: Nat, +n: Nat, +ws: List<&2, Nt.Wd>, +a: Nat, +f: Nt.Fn, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Sl.Rt.collect(n)}, List.append(&2, Nt.Wd, ws, [Nt.Wd.num{a}, Nt.Wd.hdr{0n, f}]), s, fs)

def collect.code(+k: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs), +n: Nat, +few: Sp.Le(n, 24n), +ws: List<&2, Nt.Wd>, +len: {List.length(&2, Nt.Wd, ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +s: Nt.State) ->
  {Collect(k, n, ws, a, f, s, fs) == Nt.Ins.run(k, Code.all(n), Ls(ws, a, f, []), s, fs) : Nt.Res}:
  St.fun.code(Rt.Fun.collect(n), k, Ls(ws, a, f, []), s, fs, Fu.collect(y, fs, linked, n, few),
    (%Equal.sym(Nat, List.length(&2, Nt.Wd, Ls(ws, a, f, [])), 2n+n, Lo.len.two(ws, n, Nt.Wd.num{a}, Nt.Wd.hdr{0n, f}, len)) : {Nat.is_eq(2n+n, _) == True{} : Bool}; K.eq.refl(n) : {Nat.is_eq(2n+n, List.length(&2, Nt.Wd, Ls(ws, a, f, []))) == True{} : Bool}))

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
      St.if.yes(p, Nt.Test.none{}, Rt.L(j), Sl.Exp.any(), Rt.Ret(v), d, ls, Nt.State{m, gs, pages, max, oks}, fs, test.get(Nt.Test.none{}, Nt.Wds.get(ls, j), Nt.Wd.none{}, True{}, at, {==}))

def adr.goes(+p: Nat, +ls: List<&2, Nt.Wd>, +j: Nat, +v: Nt.Wd, +d: Nt.Ins, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +a: Nat, +at: {Nt.Wds.get(ls, j) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Ins.run(1n+p, Rt.If1(Nt.Test.none{}, Rt.L(j), Rt.Ret(v), d), ls, Hp.State.of(m, r, g), fs) == Nt.Ins.run(1n+p, d, ls, Hp.State.of(m, r, g), fs) : Nt.Res}:
  St.if.no(p, Nt.Test.none{}, Rt.L(j), Sl.Exp.any(), Rt.Ret(v), d, ls, Hp.State.of(m, r, g), fs, test.get(Nt.Test.none{}, Nt.Wds.get(ls, j), Nt.Wd.adr{a}, False{}, at, {==}))

# The first call
# --------------

def snoc.one(+ws: List<&2, Nt.Wd>, +a: Nat, +f: Nt.Fn, +w: Nt.Wd) -> {Nt.Wds.snoc(Ls(ws, a, f, []), w) == Ls(ws, a, f, [w]) : List<&2, Nt.Wd>}:
  Lo.snoc.app(ws, [Nt.Wd.num{a}, Nt.Wd.hdr{0n, f}], w)

def snoc.two(+ws: List<&2, Nt.Wd>, +a: Nat, +f: Nt.Fn, +v: Nt.Wd, +w: Nt.Wd) -> {Nt.Wds.snoc(Ls(ws, a, f, [v]), w) == Ls(ws, a, f, [v, w]) : List<&2, Nt.Wd>}:
  Lo.snoc.app(ws, [Nt.Wd.num{a}, Nt.Wd.hdr{0n, f}, v], w)

# Rt.reserve needs more steps
def first.more(+p: Nat, +n: Nat, +ws: List<&2, Nt.Wd>, +a: Nat, +f: Nt.Fn, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, h: {Rs.Reserve(p, n, m, r, g, fs) == Nt.Res.more{} : Nt.Res}) ->
  {Nt.Ins.run(1n+p, Code.all(n), Ls(ws, a, f, []), Hp.State.of(m, r, g), fs) == Nt.Res.more{} : Nt.Res}:
  St.call.more(p, Rt.Rt.reserve(), [Rt.N(n)], Code.saved(n), Ls(ws, a, f, []), Hp.State.of(m, r, g), fs, [Nt.Wd.num{n}], {==}, h)

# it finds no more memory
def first.none(+p: Nat, +n: Nat, +ws: List<&2, Nt.Wd>, +len: {List.length(&2, Nt.Wd, ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +t: Nt.State, h: {Rs.Reserve(p, n, m, r, g, fs) == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}) ->
  {Nt.Ins.run(1n+p, Code.all(n), Ls(ws, a, f, []), Hp.State.of(m, r, g), fs) == Nt.Res.ret{Nt.Status.memory(), t} : Nt.Res}:
  +ls = Ls(ws, a, f, [Nt.Wd.none{}])
  Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Code.all(n), Ls(ws, a, f, []), Hp.State.of(m, r, g), fs), Nt.Ins.run(1n+p, Code.saved(n), Nt.Wds.snoc(Ls(ws, a, f, []), Nt.Wd.none{}), t, fs), Nt.Res.ret{Nt.Status.memory(), t},
    St.call.step(p, Rt.Rt.reserve(), [Rt.N(n)], Code.saved(n), Ls(ws, a, f, []), Hp.State.of(m, r, g), fs, [Nt.Wd.num{n}], Nt.Wd.none{}, t, {==}, h),
    (%Equal.sym(List<&2, Nt.Wd>, Nt.Wds.snoc(Ls(ws, a, f, []), Nt.Wd.none{}), ls, snoc.one(ws, a, f, Nt.Wd.none{})) : {Nt.Ins.run(1n+p, Code.saved(n), _, t, fs) == Nt.Res.ret{Nt.Status.memory(), t} : Nt.Res};
      none.ends(p, ls, 2n+n, Nt.Status.memory(), Rt.Ins.save(n, Rt.L(2n+n), 0n, Code.gather(n)), t, fs, Lo.local(ws, n, 2n, [Nt.Wd.num{a}, Nt.Wd.hdr{0n, f}, Nt.Wd.none{}], len))
      : {Nt.Ins.run(1n+p, Code.saved(n), Nt.Wds.snoc(Ls(ws, a, f, []), Nt.Wd.none{}), t, fs) == Nt.Res.ret{Nt.Status.memory(), t} : Nt.Res}))

def saves.all(+p: Nat, +n: Nat, +ws: List<&2, Nt.Wd>, +len: {List.length(&2, Nt.Wd, ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +m: List<&2, Nt.Wd>, +fs: List<&2, Nt.Fun>, +at: Nat, +r1: Sp.Regs, +h: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, +le: Sp.Le(Nat.add(n, at), end), +two: Sp.Le(2n, at)) ->
  {Nt.Ins.run(1n+p, Rt.Ins.save(n, Rt.L(2n+n), 0n, Code.gather(n)), Ls(ws, a, f, [Nt.Wd.adr{at}]), Hp.State.of(m, r1, h), fs) == Nt.Ins.run(1n+p, Code.gather(n), Ls(ws, a, f, [Nt.Wd.adr{at}]), Hp.State.of(Nt.Mem.put(ws, m, at), r1, h), fs) : Nt.Res}:
  +xs = {[Nt.Wd.num{a}, Nt.Wd.hdr{0n, f}, Nt.Wd.adr{at}] : List<&2, Nt.Wd>}
  +ls = Lo.app(ws, xs)
  %len : {Nt.Ins.run(1n+p, Rt.Ins.save(_, Rt.L(2n+n), 0n, Code.gather(n)), ls, Hp.State.of(m, r1, h), fs) == Nt.Ins.run(1n+p, Code.gather(n), ls, Hp.State.of(Nt.Mem.put(ws, m, at), r1, h), fs) : Nt.Res}
  Lo.saves(ws, p, 2n+n, 0n, Code.gather(n), ls, m, r1, h, fs, at, end, pg, Lo.local(ws, n, 2n, xs, len), Lo.gets.app(ws, xs), (%Equal.sym(Nat, List.length(&2, Nt.Wd, ws), n, len) : Sp.Le(Nat.add(_, at), end); le : Sp.Le(Nat.add(List.length(&2, Nt.Wd, ws), at), end)), two)

# it gives the address at, and the words go there
def first.goes(+p: Nat, +n: Nat, +ws: List<&2, Nt.Wd>, +len: {List.length(&2, Nt.Wd, ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +at: Nat, +r1: Sp.Regs, +h: Hp.Eng, +end: Nat,
  +pg: {end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, +le: Sp.Le(Nat.add(n, at), end), +two: Sp.Le(2n, at), +run: {Rs.Reserve(p, n, m, r, g, fs) == Nt.Res.ret{Nt.Wd.adr{at}, Hp.State.of(m, r1, h)} : Nt.Res}) ->
  {Nt.Ins.run(1n+p, Code.all(n), Ls(ws, a, f, []), Hp.State.of(m, r, g), fs) == Nt.Ins.run(1n+p, Code.gather(n), Ls(ws, a, f, [Nt.Wd.adr{at}]), Hp.State.of(Nt.Mem.put(ws, m, at), r1, h), fs) : Nt.Res}:
  +ls0 = Ls(ws, a, f, [])
  +ls = Ls(ws, a, f, [Nt.Wd.adr{at}])
  +t = Hp.State.of(m, r1, h)
  +save = Rt.Ins.save(n, Rt.L(2n+n), 0n, Code.gather(n))
  +res = Nt.Ins.run(1n+p, Code.gather(n), ls, Hp.State.of(Nt.Mem.put(ws, m, at), r1, h), fs)
  Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Code.all(n), ls0, Hp.State.of(m, r, g), fs), Nt.Ins.run(1n+p, Code.saved(n), Nt.Wds.snoc(ls0, Nt.Wd.adr{at}), t, fs), res,
    St.call.step(p, Rt.Rt.reserve(), [Rt.N(n)], Code.saved(n), ls0, Hp.State.of(m, r, g), fs, [Nt.Wd.num{n}], Nt.Wd.adr{at}, t, {==}, run),
    (%Equal.sym(List<&2, Nt.Wd>, Nt.Wds.snoc(ls0, Nt.Wd.adr{at}), ls, snoc.one(ws, a, f, Nt.Wd.adr{at})) : {Nt.Ins.run(1n+p, Code.saved(n), _, t, fs) == res : Nt.Res};
      Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Code.saved(n), ls, t, fs), Nt.Ins.run(1n+p, save, ls, t, fs), res, adr.goes(p, ls, 2n+n, Nt.Status.memory(), save, m, r1, h, fs, at, Lo.local(ws, n, 2n, [Nt.Wd.num{a}, Nt.Wd.hdr{0n, f}, Nt.Wd.adr{at}], len)),
        saves.all(p, n, ws, len, a, f, m, fs, at, r1, h, end, pg, le, two))
      : {Nt.Ins.run(1n+p, Code.saved(n), Nt.Wds.snoc(ls0, Nt.Wd.adr{at}), t, fs) == res : Nt.Res}))

# The second call
# ---------------

# v: the limit below which the old space stays as it is
def Gather(+k: Nat, +at: Nat, +n: Nat, +a: Nat, +v: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.gather()}, Ga.Gather.words(at, n, a, v), Hp.State.of(m, r, g), fs)

def four(-a: Maybe<&2, Nt.Wd>, -b: Maybe<&2, Nt.Wd>, -c: Maybe<&2, Nt.Wd>, -d: Maybe<&2, Nt.Wd>, -x: Nt.Wd, -y: Nt.Wd, -z: Nt.Wd, -w: Nt.Wd, e: {a == Some{x} : Maybe<&2, Nt.Wd>}, f: {b == Some{y} : Maybe<&2, Nt.Wd>}, g: {c == Some{z} : Maybe<&2, Nt.Wd>}, h: {d == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Wds.cons(a, Nt.Wds.cons(b, Nt.Wds.cons(c, Nt.Wds.cons(d, Some{Nil{}})))) == Some{[x, y, z, w]} : Maybe<&2, List<&2, Nt.Wd>>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, a, Some{x}, e) : {Nt.Wds.cons(_, Nt.Wds.cons(b, Nt.Wds.cons(c, Nt.Wds.cons(d, Some{Nil{}})))) == Some{[x, y, z, w]} : Maybe<&2, List<&2, Nt.Wd>>}
  %Equal.sym(Maybe<&2, Nt.Wd>, b, Some{y}, f) : {Nt.Wds.cons(Some{x}, Nt.Wds.cons(_, Nt.Wds.cons(c, Nt.Wds.cons(d, Some{Nil{}})))) == Some{[x, y, z, w]} : Maybe<&2, List<&2, Nt.Wd>>}
  %Equal.sym(Maybe<&2, Nt.Wd>, c, Some{z}, g) : {Nt.Wds.cons(Some{x}, Nt.Wds.cons(Some{y}, Nt.Wds.cons(_, Nt.Wds.cons(d, Some{Nil{}})))) == Some{[x, y, z, w]} : Maybe<&2, List<&2, Nt.Wd>>}
  %Equal.sym(Maybe<&2, Nt.Wd>, d, Some{w}, h) : {Nt.Wds.cons(Some{x}, Nt.Wds.cons(Some{y}, Nt.Wds.cons(Some{z}, Nt.Wds.cons(_, Some{Nil{}})))) == Some{[x, y, z, w]} : Maybe<&2, List<&2, Nt.Wd>>}
  {==}

def full.exp(+m: List<&2, Nt.Wd>, r: Sp.Regs, +g: Hp.Eng, +ls: List<&2, Nt.Wd>) -> {Nt.State.exp(Hp.State.of(m, r, g), Rt.Reg(Nt.Reg.full()), ls) == Some{Nt.Wd.adr{Rs.Regs.full(r)}} : Maybe<&2, Nt.Wd>}:
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      {==}

def gather.exps(+n: Nat, +ws: List<&2, Nt.Wd>, +len: {List.length(&2, Nt.Wd, ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +at: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng) ->
  {Nt.State.exps(Hp.State.of(m, r, g), Code.args(n), Ls(ws, a, f, [Nt.Wd.adr{at}])) == Some{Ga.Gather.words(at, n, a, Rs.Regs.full(r))} : Maybe<&2, List<&2, Nt.Wd>>}:
  +xs = {[Nt.Wd.num{a}, Nt.Wd.hdr{0n, f}, Nt.Wd.adr{at}] : List<&2, Nt.Wd>}
  four(Nt.Wds.get(Lo.app(ws, xs), 2n+n), Some{Nt.Wd.num{n}}, Nt.Wds.get(Lo.app(ws, xs), n), Nt.State.exp(Hp.State.of(m, r, g), Rt.Reg(Nt.Reg.full()), Lo.app(ws, xs)), Nt.Wd.adr{at}, Nt.Wd.num{n}, Nt.Wd.num{a}, Nt.Wd.adr{Rs.Regs.full(r)},
    Lo.local(ws, n, 2n, xs, len), {==}, Lo.local(ws, n, 0n, xs, len), full.exp(m, r, g, Lo.app(ws, xs)))

def second.more(+p: Nat, +n: Nat, +ws: List<&2, Nt.Wd>, +len: {List.length(&2, Nt.Wd, ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +at: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, h: {Gather(p, at, n, a, Rs.Regs.full(r), m, r, g, fs) == Nt.Res.more{} : Nt.Res}) ->
  {Nt.Ins.run(1n+p, Code.gather(n), Ls(ws, a, f, [Nt.Wd.adr{at}]), Hp.State.of(m, r, g), fs) == Nt.Res.more{} : Nt.Res}:
  St.call.more(p, Rt.Rt.gather(), Code.args(n), Code.loaded(n), Ls(ws, a, f, [Nt.Wd.adr{at}]), Hp.State.of(m, r, g), fs, Ga.Gather.words(at, n, a, Rs.Regs.full(r)), gather.exps(n, ws, len, a, f, at, m, r, g), h)

def second.step(+p: Nat, +n: Nat, +ws: List<&2, Nt.Wd>, +len: {List.length(&2, Nt.Wd, ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +at: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +t: Nt.State,
  h: {Gather(p, at, n, a, Rs.Regs.full(r), m, r, g, fs) == Nt.Res.ret{w, t} : Nt.Res}) ->
  {Nt.Ins.run(1n+p, Code.gather(n), Ls(ws, a, f, [Nt.Wd.adr{at}]), Hp.State.of(m, r, g), fs) == Nt.Ins.run(1n+p, Code.loaded(n), Ls(ws, a, f, [Nt.Wd.adr{at}, w]), t, fs) : Nt.Res}:
  %snoc.two(ws, a, f, Nt.Wd.adr{at}, w) : {Nt.Ins.run(1n+p, Code.gather(n), Ls(ws, a, f, [Nt.Wd.adr{at}]), Hp.State.of(m, r, g), fs) == Nt.Ins.run(1n+p, Code.loaded(n), _, t, fs) : Nt.Res}
  St.call.step(p, Rt.Rt.gather(), Code.args(n), Code.loaded(n), Ls(ws, a, f, [Nt.Wd.adr{at}]), Hp.State.of(m, r, g), fs, Ga.Gather.words(at, n, a, Rs.Regs.full(r)), w, t, gather.exps(n, ws, len, a, f, at, m, r, g), h)

def second.none(+p: Nat, +n: Nat, +ws: List<&2, Nt.Wd>, +len: {List.length(&2, Nt.Wd, ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +at: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +t: Nt.State,
  h: {Gather(p, at, n, a, Rs.Regs.full(r), m, r, g, fs) == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}) ->
  {Nt.Ins.run(1n+p, Code.gather(n), Ls(ws, a, f, [Nt.Wd.adr{at}]), Hp.State.of(m, r, g), fs) == Nt.Res.ret{Nt.Status.memory(), t} : Nt.Res}:
  +ls = Ls(ws, a, f, [Nt.Wd.adr{at}, Nt.Wd.none{}])
  Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Code.gather(n), Ls(ws, a, f, [Nt.Wd.adr{at}]), Hp.State.of(m, r, g), fs), Nt.Ins.run(1n+p, Code.loaded(n), ls, t, fs), Nt.Res.ret{Nt.Status.memory(), t},
    second.step(p, n, ws, len, a, f, at, m, r, g, fs, Nt.Wd.none{}, t, h),
    none.ends(p, ls, 3n+n, Nt.Status.memory(), Nt.Ins.goto{Rt.L(1n+n), Rt.Exp.loads(n, Rt.L(3n+n), 0n)}, t, fs, Lo.local(ws, n, 3n, [Nt.Wd.num{a}, Nt.Wd.hdr{0n, f}, Nt.Wd.adr{at}, Nt.Wd.none{}], len)))

# the run goes on with the function f and the words at the address b
def second.goes(+p: Nat, +n: Nat, +ws: List<&2, Nt.Wd>, +len: {List.length(&2, Nt.Wd, ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +at: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +b: Nat, +m2: List<&2, Nt.Wd>, +r2: Sp.Regs, +h: Hp.Eng, +end: Nat,
  +pg: {end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, +le: Sp.Le(Nat.add(n, b), end), +run: {Gather(p, at, n, a, Rs.Regs.full(r), m, r, g, fs) == Nt.Res.ret{Nt.Wd.adr{b}, Hp.State.of(m2, r2, h)} : Nt.Res}) ->
  {Nt.Ins.run(1n+p, Code.gather(n), Ls(ws, a, f, [Nt.Wd.adr{at}]), Hp.State.of(m, r, g), fs) == Sp.Wd.run(p, Nt.Wd.hdr{0n, f}, Hp.Mem.words(n, m2, b), Hp.State.of(m2, r2, h), fs) : Nt.Res}:
  +xs = {[Nt.Wd.num{a}, Nt.Wd.hdr{0n, f}, Nt.Wd.adr{at}, Nt.Wd.adr{b}] : List<&2, Nt.Wd>}
  +ls = Ls(ws, a, f, [Nt.Wd.adr{at}, Nt.Wd.adr{b}])
  +t = Hp.State.of(m2, r2, h)
  +c = {Nt.Ins.goto{Rt.L(1n+n), Rt.Exp.loads(n, Rt.L(3n+n), 0n)} : Nt.Ins}
  +res = Sp.Wd.run(p, Nt.Wd.hdr{0n, f}, Hp.Mem.words(n, m2, b), t, fs)
  Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Code.gather(n), Ls(ws, a, f, [Nt.Wd.adr{at}]), Hp.State.of(m, r, g), fs), Nt.Ins.run(1n+p, Code.loaded(n), ls, t, fs), res, second.step(p, n, ws, len, a, f, at, m, r, g, fs, Nt.Wd.adr{b}, t, run),
    Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Code.loaded(n), ls, t, fs), Nt.Ins.run(1n+p, c, ls, t, fs), res, adr.goes(p, ls, 3n+n, Nt.Status.memory(), c, m2, r2, h, fs, b, Lo.local(ws, n, 3n, xs, len)),
      D.does.ok(c, p, ls, t, fs, res, (Hp.Mem.words(n, m2, b), (Nt.Wd.hdr{0n, f}, (Lo.loads(n, 3n+n, 0n, ls, m2, r2, h, b, end, pg, Lo.local(ws, n, 3n, xs, len), le), (Lo.local(ws, n, 1n, xs, len), {==})))))))
