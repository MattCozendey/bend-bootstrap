# collector of a lane: the code of Rt.collect in parts
# ====================================================
#
# As gc_code.bend, with the j frames that the machine watches. They are at 1 + w, and the word at w says how many they are. The word at 959 + w says how much
# fewer than 64 words may be kept. This is the code of Rl.Collect.code since that word is there.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/view.bend as Nv
import ../../Select/impl.bend as Sel
import ../impl.bend as Rt
import ../lanes.bend as Rl
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_does.bend as D
import ./gc_ops.bend as O
import ./gc_copy.bend as Cp
import ./gc_slide.bend as Sl
import ./gc_steps.bend as St
import ./gc_code.bend as Co
import ./gc_locals.bend as Lo
import ./gc_pass.bend as Ps
import ./gc_low.bend as Lw
import ./gc_fits.bend as Ft
import ./gc_gather.bend as Ga
import ./gc_reserve.bend as Rs
import ./lane_regs.bend as R
import ./lane_room.bend as Lm
import ./lane_reserve.bend as Rv

def Words() -> Data:
  List<&2, Nt.Wd>

def May() -> Data:
  Maybe<&2, Nt.Wd>

# Code
# ----

def Code.end(+n: Nat) -> Nt.Ins:
  Nt.Ins.goto{Rt.L(1n+n), Rt.Exp.loads(n, Rt.L(6n+n), 0n)}

def Code.back(+n: Nat) -> Nt.Ins:
  Nt.Ins.call{Rt.Rt.copy(), [Rt.Plus(Rt.L(6n+n), Rt.N(n)), Rt.L(2n+n), Rt.L(3n+n)], Code.end(n)}

def Code.tidied(+n: Nat) -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.L(6n+n), Rt.Ret(Nt.Status.memory()), Code.back(n))

def Code.tidy(+n: Nat) -> Nt.Ins:
  Nt.Ins.call{Rt.Rt.tidy(), [Rt.L(4n+n), Rt.Add(Rt.N(n), Rt.L(3n+n)), Rt.L(n), Rt.Reg(Nt.Reg.full())], Code.tidied(n)}

def Code.watch(+n: Nat) -> Nt.Ins:
  Nt.Ins.call{Rt.Rt.copy(), [Rt.L(2n+n), Rt.Plus(Rt.L(4n+n), Rt.N(n)), Rt.L(3n+n)], Code.tidy(n)}

def Code.save(+n: Nat) -> Nt.Ins:
  Rt.Ins.save(n, Rt.L(4n+n), 0n, Code.watch(n))

def Code.saved(+n: Nat) -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.L(4n+n), Rt.Ret(Nt.Status.memory()), Code.save(n))

def Code.reserve(+n: Nat) -> Nt.Ins:
  Nt.Ins.call{Rt.Rt.reserve(), [Rt.Add(Rt.N(n), Rt.L(3n+n))], Code.saved(n)}

def Code.count(+n: Nat) -> Nt.Ins:
  Nt.Ins.store{Rl.Watch.at(0n), 0n, Rt.L(3n+n), Code.reserve(n)}

# how many of the frames are kept
def Exp.most(+n: Nat) -> Nt.Exp:
  Rt.Sub(Rt.Sub(Rt.N(64n), Nt.Exp.load{Rl.Watch.at(959n), 0n}), Rt.N(n))

def Watch.most(+n: Nat) -> Nt.Exp:
  Nt.Exp.if{Nt.Test.lt{}, Exp.most(n), Nt.Exp.load{Rl.Watch.at(0n), 0n}, Exp.most(n), Nt.Exp.load{Rl.Watch.at(0n), 0n}}

def Code.all(+n: Nat) -> Nt.Ins:
  Nt.Ins.let{Rl.Watch.at(1n), Nt.Ins.let{Watch.most(n), Code.count(n)}}

def Collect.fun(+n: Nat) -> Nt.Fun:
  Nt.Fun{Nt.Fn.rt{Sel.Rt.collect(n)}, 2n+n, Code.all(n)}

# the locals: the words ws, those of the call, and those that the code adds
def Ls(+ws: Words(), +a: Nat, +f: Nt.Fn, +xs: Words()) -> Words():
  Co.Ls(ws, a, f, xs)

def At(+ws: Words(), +n: Nat, +a: Nat, +f: Nt.Fn, +i: Nat, +xs: Words(), e: {Nv.Wds.length(ws) == n : Nat}) -> {Nt.Wds.get(Ls(ws, a, f, xs), Nat.add(2n, Nat.add(i, n))) == Nt.Wds.get(xs, i) : May()}:
  Lo.local(ws, n, Nat.add(2n, i), Con{Nt.Wd.num{a}, Con{Nt.Wd.hdr{0n, f}, xs}}, e)

def snoc(+ws: Words(), +a: Nat, +f: Nt.Fn, +xs: Words(), +w: Nt.Wd) -> {Nt.Wds.snoc(Ls(ws, a, f, xs), w) == Ls(ws, a, f, Nt.Wds.snoc(xs, w)) : Words()}:
  Lo.snoc.app(ws, Con{Nt.Wd.num{a}, Con{Nt.Wd.hdr{0n, f}, xs}}, w)

# Steps
# -----

# the run of c ends as res with p steps; or it takes more, and p is below k
def Ends(+p: Nat, +k: Nat, +c: Nt.Ins, +ls: Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +res: Nt.Res) -> Data:
  St.Later(p, k, Nt.Ins.run(1n+p, c, ls, s, fs), res)

def ends.eq(+p: Nat, +k: Nat, +r: Nt.Res, +r2: Nt.Res, +res: Nt.Res, e: {r == r2 : Nt.Res}, h: St.Later(p, k, r2, res)) -> St.Later(p, k, r, res):
  %Equal.sym(Nt.Res, r, r2, e) : St.Later(p, k, _, res)
  h

def later.up(+p: Nat, +j: Nat, +k: Nat, +r: Nt.Res, +res: Nt.Res, +le: Sp.Le(j, k), h: St.Later(p, j, r, res)) -> St.Later(p, k, r, res):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{(e, lt)}:
      Inr{(e, K.lt.le.lt(p, j, k, lt, le))}

# a call, and what comes after it
def ends.call(+p: Nat, +k: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ws: Words(), +a: Nat, +f: Nt.Fn, +xs: Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +vs: Words(), +w: Nt.Wd, +t: Nt.State, +res: Nt.Res, +e: {Nt.State.exps(s, es, Ls(ws, a, f, xs)) == Some{vs} : Maybe<&2, Words()>},
  h: St.Later(p, k, Sp.Fn.run(p, Nt.Fn.rt{u}, vs, s, fs), Nt.Res.ret{w, t}), next: Ends(p, k, d, Ls(ws, a, f, Nt.Wds.snoc(xs, w)), t, fs, res)) -> Ends(p, k, Nt.Ins.call{u, es, d}, Ls(ws, a, f, xs), s, fs, res):
  match h:
    case Inl{g}:
      ends.eq(p, k, Nt.Ins.run(1n+p, Nt.Ins.call{u, es, d}, Ls(ws, a, f, xs), s, fs), Nt.Ins.run(1n+p, d, Nt.Wds.snoc(Ls(ws, a, f, xs), w), t, fs), res, St.call.step(p, u, es, d, Ls(ws, a, f, xs), s, fs, vs, w, t, e, g),
        (%Equal.sym(Words(), Nt.Wds.snoc(Ls(ws, a, f, xs), w), Ls(ws, a, f, Nt.Wds.snoc(xs, w)), snoc(ws, a, f, xs, w)) : Ends(p, k, d, _, t, fs, res); next))
    case Inr{(g, lt)}:
      Inr{(St.call.more(p, u, es, d, Ls(ws, a, f, xs), s, fs, vs, e, g), lt)}

def let.step(+p: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, h: {Nt.State.exp(s, e, ls) == Some{w} : May()}) -> {Nt.Ins.run(1n+p, Nt.Ins.let{e, d}, ls, s, fs) == Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs) : Nt.Res}:
  D.word.to(Nt.State.exp(s, e, ls), w, v => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, v), s, fs), Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), h, {==})

def ends.let(+p: Nat, +k: Nat, +x: Nt.Exp, +d: Nt.Ins, +ws: Words(), +a: Nat, +f: Nt.Fn, +xs: Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +res: Nt.Res, +e: {Nt.State.exp(s, x, Ls(ws, a, f, xs)) == Some{w} : May()}, next: Ends(p, k, d, Ls(ws, a, f, Nt.Wds.snoc(xs, w)), s, fs, res)) ->
  Ends(p, k, Nt.Ins.let{x, d}, Ls(ws, a, f, xs), s, fs, res):
  ends.eq(p, k, Nt.Ins.run(1n+p, Nt.Ins.let{x, d}, Ls(ws, a, f, xs), s, fs), Nt.Ins.run(1n+p, d, Nt.Wds.snoc(Ls(ws, a, f, xs), w), s, fs), res, let.step(p, x, d, Ls(ws, a, f, xs), s, fs, w, e),
    (%Equal.sym(Words(), Nt.Wds.snoc(Ls(ws, a, f, xs), w), Ls(ws, a, f, Nt.Wds.snoc(xs, w)), snoc(ws, a, f, xs, w)) : Ends(p, k, d, _, s, fs, res); next))

# the local i is an address
def ends.adr(+p: Nat, +k: Nat, +i: Nat, +d: Nt.Ins, +ls: Words(), +m: Words(), r: Sp.Regs, +g: Hp.Eng, +us: Words(), +fs: List<&2, Nt.Fun>, +b: Nat, +res: Nt.Res, +e: {Nt.Wds.get(ls, i) == Some{Nt.Wd.adr{b}} : May()}, next: Ends(p, k, d, ls, Lm.St(m, r, g, us), fs, res)) ->
  Ends(p, k, Rt.If1(Nt.Test.none{}, Rt.L(i), Rt.Ret(Nt.Status.memory()), d), ls, Lm.St(m, r, g, us), fs, res):
  match r next:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +nx} nn:
      +s = Lm.St(m, Sp.Regs{hp, lim, from, to, top, full, end, nx}, g, us)
      ends.eq(p, k, Nt.Ins.run(1n+p, Rt.If1(Nt.Test.none{}, Rt.L(i), Rt.Ret(Nt.Status.memory()), d), ls, s, fs), Nt.Ins.run(1n+p, d, ls, s, fs), res,
        St.if.no(p, Nt.Test.none{}, Rt.L(i), Sel.Exp.any(), Rt.Ret(Nt.Status.memory()), d, ls, s, fs, Co.test.get(Nt.Test.none{}, Nt.Wds.get(ls, i), Nt.Wd.adr{b}, False{}, e, {==})), nn)

# The words that the code computes
# --------------------------------

def get.base(+us: Words(), +i: Nat, +b: Nat, +c: Nat, +le: Sp.Le(Nat.sub(Rl.Watch.back(), i), b), +fit: {Nt.Nat.fits(Nat.sub(b, Nat.sub(Rl.Watch.back(), i))) == True{} : Bool}, +ec: {Nat.sub(b, Nat.sub(Rl.Watch.back(), i)) == c : Nat}, e: {Nt.Wds.get(us, 11n) == Some{Nt.Wd.adr{b}} : May()}) ->
  {Nt.Exp.op.run(Nt.Op.minus{}, Nt.Wds.get(us, 11n), Some{Nt.Wd.num{Nat.sub(Rl.Watch.back(), i)}}) == Some{Nt.Wd.adr{c}} : May()}:
  %Equal.sym(May(), Nt.Wds.get(us, 11n), Some{Nt.Wd.adr{b}}, e) : {Nt.Exp.op.run(Nt.Op.minus{}, _, Some{Nt.Wd.num{Nat.sub(Rl.Watch.back(), i)}}) == Some{Nt.Wd.adr{c}} : May()}
  %ec : {Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{b}, Nt.Wd.num{Nat.sub(Rl.Watch.back(), i)}) == Some{Nt.Wd.adr{_}} : May()}
  O.minus(b, Nat.sub(Rl.Watch.back(), i), le, fit)

def watch.exp(+m: Words(), r: Sp.Regs, +g: Hp.Eng, +us: Words(), +ls: Words(), +i: Nat, +c: Nat, e: {Nt.Exp.op.run(Nt.Op.minus{}, Nt.Wds.get(us, 11n), Some{Nt.Wd.num{Nat.sub(Rl.Watch.back(), i)}}) == Some{Nt.Wd.adr{c}} : May()}) -> {Nt.State.exp(Lm.St(m, r, g, us), Rl.Watch.at(i), ls) == Some{Nt.Wd.adr{c}} : May()}:
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      e

def load.exp(+m: Words(), +pages: Nat, +end: Nat, +us: Words(), +i: Nat, +w: Nat, +j: Nat, +pg: {end == Nat.mul(pages, Nt.Page.words()) : Nat}, +le: Sp.Le(1n+w, end), e: {Nt.Exp.op.run(Nt.Op.minus{}, Nt.Wds.get(us, 11n), Some{Nt.Wd.num{Nat.sub(Rl.Watch.back(), i)}}) == Some{Nt.Wd.adr{w}} : May()},
  +hj: {Nt.Mem.get(m, w) == Nt.Wd.num{j} : Nt.Wd}) -> {Nt.Exp.load.run(m, pages, Nt.Exp.op.run(Nt.Op.minus{}, Nt.Wds.get(us, 11n), Some{Nt.Wd.num{Nat.sub(Rl.Watch.back(), i)}}), 0n) == Some{Nt.Wd.num{j}} : May()}:
  %Equal.sym(May(), Nt.Exp.op.run(Nt.Op.minus{}, Nt.Wds.get(us, 11n), Some{Nt.Wd.num{Nat.sub(Rl.Watch.back(), i)}}), Some{Nt.Wd.adr{w}}, e) : {Nt.Exp.load.run(m, pages, _, 0n) == Some{Nt.Wd.num{j}} : May()}
  %hj : {Nt.Exp.load.run(m, pages, Some{Nt.Wd.adr{w}}, 0n) == Some{_} : May()}
  O.load(m, pages, end, w, 0n, pg, le)

# as many of all as there may be with n words, when x fewer than 64 may be kept
def Most(+x: Nat, +n: Nat) -> Nat:
  Nat.sub(Nat.sub(64n, x), n)

def Keep(+x: Nat, +n: Nat, +all: Nat) -> Nat:
  Bool.pick(Nat, Nat.is_lt(Most(x, n), all), Most(x, n), all)

def most.run(-v: May(), +x: Nat, +n: Nat, +hx: Sp.Le(x, 64n), +hn: Sp.Le(n, Nat.sub(64n, x)), +f1: {Nt.Nat.fits(Nat.sub(64n, x)) == True{} : Bool}, +f2: {Nt.Nat.fits(Most(x, n)) == True{} : Bool}, e: {v == Some{Nt.Wd.num{x}} : May()}) ->
  {Nt.Exp.op.run(Nt.Op.sub{}, Nt.Exp.op.run(Nt.Op.sub{}, Some{Nt.Wd.num{64n}}, v), Some{Nt.Wd.num{n}}) == Some{Nt.Wd.num{Most(x, n)}} : May()}:
  %Equal.sym(May(), v, Some{Nt.Wd.num{x}}, e) : {Nt.Exp.op.run(Nt.Op.sub{}, Nt.Exp.op.run(Nt.Op.sub{}, Some{Nt.Wd.num{64n}}, _), Some{Nt.Wd.num{n}}) == Some{Nt.Wd.num{Most(x, n)}} : May()}
  %Equal.sym(May(), Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{64n}, Nt.Wd.num{x}), Some{Nt.Wd.num{Nat.sub(64n, x)}}, O.sub(64n, x, hx, f1)) : {Nt.Exp.op.run(Nt.Op.sub{}, _, Some{Nt.Wd.num{n}}) == Some{Nt.Wd.num{Most(x, n)}} : May()}
  O.sub(Nat.sub(64n, x), n, hn, f2)

def pick.num(b: Bool, +x: Nat, +z: Nat) -> {Nt.Exp.if.run(Some{b}, Some{Nt.Wd.num{x}}, Some{Nt.Wd.num{z}}) == Some{Nt.Wd.num{Bool.pick(Nat, b, x, z)}} : May()}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def keep.run(-v: May(), -u: May(), +t: Nat, +all: Nat, e: {v == Some{Nt.Wd.num{t}} : May()}, h: {u == Some{Nt.Wd.num{all}} : May()}) -> {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, v, u), v, u) == Some{Nt.Wd.num{Bool.pick(Nat, Nat.is_lt(t, all), t, all)}} : May()}:
  %Equal.sym(May(), v, Some{Nt.Wd.num{t}}, e) : {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, _, u), _, u) == Some{Nt.Wd.num{Bool.pick(Nat, Nat.is_lt(t, all), t, all)}} : May()}
  %Equal.sym(May(), u, Some{Nt.Wd.num{all}}, h) : {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.num{t}}, _), Some{Nt.Wd.num{t}}, _) == Some{Nt.Wd.num{Bool.pick(Nat, Nat.is_lt(t, all), t, all)}} : May()}
  pick.num(Nat.is_lt(t, all), t, all)

# a sum of the number n and a local
def all.exp(+ls: Words(), +i: Nat, +n: Nat, +j: Nat, +f: {Nt.Nat.fits(Nat.add(j, n)) == True{} : Bool}, e: {Nt.Wds.get(ls, i) == Some{Nt.Wd.num{j}} : May()}) -> {Nt.Exp.op.run(Nt.Op.add{}, Some{Nt.Wd.num{n}}, Nt.Wds.get(ls, i)) == Some{Nt.Wd.num{Nat.add(j, n)}} : May()}:
  %Equal.sym(May(), Nt.Wds.get(ls, i), Some{Nt.Wd.num{j}}, e) : {Nt.Exp.op.run(Nt.Op.add{}, Some{Nt.Wd.num{n}}, _) == Some{Nt.Wd.num{Nat.add(j, n)}} : May()}
  O.add(n, j, f)

def past.exp(+ls: Words(), +i: Nat, +n: Nat, +b: Nat, +f: {Nt.Nat.fits(Nat.add(n, b)) == True{} : Bool}, e: {Nt.Wds.get(ls, i) == Some{Nt.Wd.adr{b}} : May()}) -> {Nt.Exp.op.run(Nt.Op.plus{}, Nt.Wds.get(ls, i), Some{Nt.Wd.num{n}}) == Some{Nt.Wd.adr{Nat.add(n, b)}} : May()}:
  %Equal.sym(May(), Nt.Wds.get(ls, i), Some{Nt.Wd.adr{b}}, e) : {Nt.Exp.op.run(Nt.Op.plus{}, _, Some{Nt.Wd.num{n}}) == Some{Nt.Wd.adr{Nat.add(n, b)}} : May()}
  O.plus(b, n, f)

# Saves and loads, as gc_locals.bend
# ----------------------------------

def store(+m: Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Words(), +end: Nat, +a: Nat, +w: Nt.Wd, e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, h: Sp.Le(1n+a, end), two: Sp.Le(2n, a)) -> {Nt.State.store(Lm.St(m, r, g, us), a, w) == Some{Lm.St(Nt.Wds.set(m, a, w), r, g, us)} : Maybe<&2, Nt.State>}:
  %Equal.sym(Bool, Nt.Mem.has(a, Hp.Eng.pages(g)), True{}, K.le.lt(a, Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), (%e : Sp.Le(1n+a, _); h : Sp.Le(1n+a, Nat.mul(Hp.Eng.pages(g), Nt.Page.words()))))) :
    {Nt.State.store.if(_ && Bool.not(Nat.is_eq(a, Nt.Flat.at())), a, w, m, R.app(Sp.Regs.words(r), us), Hp.Eng.pages(g), Hp.Eng.max(g), Hp.Eng.oks(g)) == Some{Lm.St(Nt.Wds.set(m, a, w), r, g, us)} : Maybe<&2, Nt.State>}
  %Equal.sym(Bool, Nat.is_eq(a, Nt.Flat.at()), False{}, O.not.flat(a, two)) :
    {Nt.State.store.if(Bool.not(_), a, w, m, R.app(Sp.Regs.words(r), us), Hp.Eng.pages(g), Hp.Eng.max(g), Hp.Eng.oks(g)) == Some{Lm.St(Nt.Wds.set(m, a, w), r, g, us)} : Maybe<&2, Nt.State>}
  {==}

def saves(vs: Words(), +q: Nat, +j: Nat, +i: Nat, +c: Nt.Ins, +ls: Words(), +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Words(), +fs: List<&2, Nt.Fun>, +a: Nat, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat},
  +at: {Nt.Wds.get(ls, j) == Some{Nt.Wd.adr{a}} : May()}, h: Lo.Gets(ls, i, vs), +le: Sp.Le(Nat.add(Nv.Wds.length(vs), Nat.add(i, a)), end), +two: Sp.Le(2n, a)) ->
  {Nt.Ins.run(1n+q, Rt.Ins.save(Nv.Wds.length(vs), Rt.L(j), i, c), ls, Lm.St(m, r, g, us), fs) == Nt.Ins.run(1n+q, c, ls, Lm.St(Nt.Mem.put(vs, m, Nat.add(i, a)), r, g, us), fs) : Nt.Res}:
  match vs h:
    case Nil{} _:
      {==}
    case Con{+w, +rest} Tuple{e, t}:
      +n = Nv.Wds.length(rest)
      +b = Nat.add(i, a)
      +d = Rt.Ins.save(n, Rt.L(j), 1n+i, c)
      +m2 = Nt.Wds.set(m, b, w)
      +res = Nt.Ins.run(1n+q, c, ls, Lm.St(Nt.Mem.put(rest, m2, 1n+b), r, g, us), fs)
      D.adr.to(Nt.Wd.plus(Nt.Wds.get(ls, j), i), b, b0 => Nt.Res.word(Nt.Wds.get(ls, i), w0 => Nt.Res.state(Nt.State.store(Lm.St(m, r, g, us), b0, w0), s2 => Nt.Ins.run(1n+q, d, ls, s2, fs))), res,
        (%Equal.sym(May(), Nt.Wds.get(ls, j), Some{Nt.Wd.adr{a}}, at) : {Nt.Wd.plus(_, i) == Some{b} : Maybe<&2, Nat>}; {==} : {Nt.Wd.plus(Nt.Wds.get(ls, j), i) == Some{b} : Maybe<&2, Nat>}),
        D.word.to(Nt.Wds.get(ls, i), w, w0 => Nt.Res.state(Nt.State.store(Lm.St(m, r, g, us), b, w0), s2 => Nt.Ins.run(1n+q, d, ls, s2, fs)), res, e,
          D.state.to(Nt.State.store(Lm.St(m, r, g, us), b, w), Lm.St(m2, r, g, us), s2 => Nt.Ins.run(1n+q, d, ls, s2, fs), res, store(m, r, g, us, end, b, w, pg, L.le.skip(1n, n, b, end, le), K.le.trans(2n, a, b, two, L.le.up(i, a))),
            saves(rest, q, j, 1n+i, c, ls, m2, r, g, us, fs, a, end, pg, at, t, L.le.slide(1n, n, b, end, le), two))))

def loads(n: Nat, +j: Nat, +i: Nat, +ls: Words(), +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Words(), +a: Nat, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +at: {Nt.Wds.get(ls, j) == Some{Nt.Wd.adr{a}} : May()},
  +le: Sp.Le(Nat.add(n, Nat.add(i, a)), end)) -> {Nt.State.exps(Lm.St(m, r, g, us), Rt.Exp.loads(n, Rt.L(j), i), ls) == Some{Hp.Mem.words(n, m, Nat.add(i, a))} : Maybe<&2, Words()>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +b = Nat.add(i, a)
      Lo.cons.to(Nt.Exp.load.run(m, Hp.Eng.pages(g), Nt.Wds.get(ls, j), i), Nt.State.exps(Lm.St(m, r, g, us), Rt.Exp.loads(p, Rt.L(j), 1n+i), ls), Nt.Mem.get(m, b), Hp.Mem.words(p, m, 1n+b),
        (%Equal.sym(May(), Nt.Wds.get(ls, j), Some{Nt.Wd.adr{a}}, at) : {Nt.Exp.load.run(m, Hp.Eng.pages(g), _, i) == Some{Nt.Mem.get(m, b)} : May()};
          O.load(m, Hp.Eng.pages(g), end, a, i, pg, L.le.skip(1n, p, b, end, le))
          : {Nt.Exp.load.run(m, Hp.Eng.pages(g), Nt.Wds.get(ls, j), i) == Some{Nt.Mem.get(m, b)} : May()}),
        loads(p, j, 1n+i, ls, m, r, g, us, a, end, pg, at, L.le.slide(1n, p, b, end, le)))

# The code from its end on
# ------------------------

def full.at(+m: Words(), r: Sp.Regs, +g: Hp.Eng, +us: Words(), +ls: Words()) -> {Nt.State.exp(Lm.St(m, r, g, us), Rt.Reg(Nt.Reg.full()), ls) == Some{Nt.Wd.adr{Rs.Regs.full(r)}} : May()}:
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      {==}

# what the locals are after the first two lets: where the frames are, and how many
def Locals(+w: Nat, +j: Nat, +xs: Words()) -> Words():
  Con{Nt.Wd.adr{1n+w}, Con{Nt.Wd.num{j}, xs}}

def Goes(+p: Nat, +n: Nat, +f: Nt.Fn, +b: Nat, +s: Nt.State, +m: Words(), +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Wd.run(p, Nt.Wd.hdr{0n, f}, Hp.Mem.words(n, m, b), s, fs)

def ends.end(+p: Nat, +k: Nat, +n: Nat, +ws: Words(), +len: {Nv.Wds.length(ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +w: Nat, +j: Nat, +at: Nat, +b: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Words(), +fs: List<&2, Nt.Fun>, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Sp.Le(Nat.add(n, b), end)) ->
  Ends(p, k, Code.end(n), Ls(ws, a, f, Locals(w, j, [Nt.Wd.adr{at}, Nt.Wd.num{0n}, Nt.Wd.adr{b}, Nt.Wd.num{0n}])), Lm.St(m, r, g, us), fs, Goes(p, n, f, b, Lm.St(m, r, g, us), m, fs)):
  +xs = Locals(w, j, [Nt.Wd.adr{at}, Nt.Wd.num{0n}, Nt.Wd.adr{b}, Nt.Wd.num{0n}])
  +ls = Ls(ws, a, f, xs)
  +s = Lm.St(m, r, g, us)
  Inl{D.does.ok(Code.end(n), p, ls, s, fs, Goes(p, n, f, b, s, m, fs), (Hp.Mem.words(n, m, b), (Nt.Wd.hdr{0n, f}, (loads(n, 6n+n, 0n, ls, m, r, g, us, b, end, pg, At(ws, n, a, f, 4n, xs, len), le),
    (Lo.local(ws, n, 1n, Con{Nt.Wd.num{a}, Con{Nt.Wd.hdr{0n, f}, xs}}, len), {==})))))}

def ends.back(+p: Nat, +k: Nat, +n: Nat, +ws: Words(), +len: {Nv.Wds.length(ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +w: Nat, +j: Nat, +at: Nat, +b: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Words(), +fs: List<&2, Nt.Fun>, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Sp.Le(Nat.add(n, b), end),
  +fit: {Nt.Nat.fits(Nat.add(n, b)) == True{} : Bool}, +m4: Words(), +copy: St.Later(p, k, Sp.Fn.run(p, Nt.Fn.rt{Rt.Rt.copy()}, [Nt.Wd.adr{Nat.add(n, b)}, Nt.Wd.adr{1n+w}, Nt.Wd.num{j}], Lm.St(m, r, g, us), fs), Nt.Res.ret{Nt.Wd.num{0n}, Lm.St(m4, r, g, us)})) ->
  Ends(p, k, Code.tidied(n), Ls(ws, a, f, Locals(w, j, [Nt.Wd.adr{at}, Nt.Wd.num{0n}, Nt.Wd.adr{b}])), Lm.St(m, r, g, us), fs, Goes(p, n, f, b, Lm.St(m4, r, g, us), m4, fs)):
  +xs = Locals(w, j, [Nt.Wd.adr{at}, Nt.Wd.num{0n}, Nt.Wd.adr{b}])
  +ls = Ls(ws, a, f, xs)
  +res = Goes(p, n, f, b, Lm.St(m4, r, g, us), m4, fs)
  ends.adr(p, k, 6n+n, Code.back(n), ls, m, r, g, us, fs, b, res, At(ws, n, a, f, 4n, xs, len),
    ends.call(p, k, Rt.Rt.copy(), [Rt.Plus(Rt.L(6n+n), Rt.N(n)), Rt.L(2n+n), Rt.L(3n+n)], Code.end(n), ws, a, f, xs, Lm.St(m, r, g, us), fs, [Nt.Wd.adr{Nat.add(n, b)}, Nt.Wd.adr{1n+w}, Nt.Wd.num{j}], Nt.Wd.num{0n}, Lm.St(m4, r, g, us), res,
      Cp.three(Nt.Exp.op.run(Nt.Op.plus{}, Nt.Wds.get(ls, 6n+n), Some{Nt.Wd.num{n}}), Nt.Wds.get(ls, 2n+n), Nt.Wds.get(ls, 3n+n), Nt.Wd.adr{Nat.add(n, b)}, Nt.Wd.adr{1n+w}, Nt.Wd.num{j}, past.exp(ls, 6n+n, n, b, fit, At(ws, n, a, f, 4n, xs, len)), At(ws, n, a, f, 0n, xs, len), At(ws, n, a, f, 1n, xs, len)),
      copy, ends.end(p, k, n, ws, len, a, f, w, j, at, b, m4, r, g, us, fs, end, pg, le)))

# Rt.tidy finds no more memory
def ends.none(+p: Nat, +k: Nat, +n: Nat, +ws: Words(), +len: {Nv.Wds.length(ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +w: Nat, +j: Nat, +at: Nat, +t: Nt.State, +fs: List<&2, Nt.Fun>) ->
  Ends(p, k, Code.tidied(n), Ls(ws, a, f, Locals(w, j, [Nt.Wd.adr{at}, Nt.Wd.num{0n}, Nt.Wd.none{}])), t, fs, Nt.Res.ret{Nt.Status.memory(), t}):
  +xs = Locals(w, j, [Nt.Wd.adr{at}, Nt.Wd.num{0n}, Nt.Wd.none{}])
  Inl{Co.none.ends(p, Ls(ws, a, f, xs), 6n+n, Nt.Status.memory(), Code.back(n), t, fs, At(ws, n, a, f, 4n, xs, len))}

def ends.short(+p: Nat, +k: Nat, +n: Nat, +ws: Words(), +len: {Nv.Wds.length(ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +w: Nat, +j: Nat, +t: Nt.State, +fs: List<&2, Nt.Fun>) ->
  Ends(p, k, Code.saved(n), Ls(ws, a, f, Locals(w, j, [Nt.Wd.none{}])), t, fs, Nt.Res.ret{Nt.Status.memory(), t}):
  +xs = Locals(w, j, [Nt.Wd.none{}])
  Inl{Co.none.ends(p, Ls(ws, a, f, xs), 4n+n, Nt.Status.memory(), Code.save(n), t, fs, At(ws, n, a, f, 2n, xs, len))}

# the words of Rt.tidy: the roots are at at, first the words ws and then the frames
def Tidy.words(+at: Nat, +n: Nat, +j: Nat, +a: Nat, +u: Nat) -> Words():
  Ga.Gather.words(at, Nat.add(j, n), a, u)

def tidy.exps(+n: Nat, +ws: Words(), +len: {Nv.Wds.length(ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +w: Nat, +j: Nat, +at: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Words(), +fit: {Nt.Nat.fits(Nat.add(j, n)) == True{} : Bool}) ->
  {Nt.State.exps(Lm.St(m, r, g, us), [Rt.L(4n+n), Rt.Add(Rt.N(n), Rt.L(3n+n)), Rt.L(n), Rt.Reg(Nt.Reg.full())], Ls(ws, a, f, Locals(w, j, [Nt.Wd.adr{at}, Nt.Wd.num{0n}]))) == Some{Tidy.words(at, n, j, a, Rs.Regs.full(r))} : Maybe<&2, Words()>}:
  +xs = Locals(w, j, [Nt.Wd.adr{at}, Nt.Wd.num{0n}])
  +ls = Ls(ws, a, f, xs)
  Co.four(Nt.Wds.get(ls, 4n+n), Nt.Exp.op.run(Nt.Op.add{}, Some{Nt.Wd.num{n}}, Nt.Wds.get(ls, 3n+n)), Nt.Wds.get(ls, n), Nt.State.exp(Lm.St(m, r, g, us), Rt.Reg(Nt.Reg.full()), ls), Nt.Wd.adr{at}, Nt.Wd.num{Nat.add(j, n)}, Nt.Wd.num{a}, Nt.Wd.adr{Rs.Regs.full(r)},
    At(ws, n, a, f, 2n, xs, len), all.exp(ls, 3n+n, n, j, fit, At(ws, n, a, f, 1n, xs, len)), Lo.local(ws, n, 0n, Con{Nt.Wd.num{a}, Con{Nt.Wd.hdr{0n, f}, xs}}, len), full.at(m, r, g, us, ls))

# the memory with the roots: the words ws, and then the frames
def Rooted(+ws: Words(), +n: Nat, +m: Words(), +w: Nat, +j: Nat, +at: Nat) -> Words():
  Cp.Copied(j, Nt.Mem.put(ws, m, at), 1n+w, Nat.add(n, at))

def save.all(+p: Nat, +n: Nat, +ws: Words(), +len: {Nv.Wds.length(ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +w: Nat, +j: Nat, +at: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Words(), +fs: List<&2, Nt.Fun>, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Sp.Le(Nat.add(n, at), end), +two: Sp.Le(2n, at)) ->
  {Nt.Ins.run(1n+p, Code.save(n), Ls(ws, a, f, Locals(w, j, [Nt.Wd.adr{at}])), Lm.St(m, r, g, us), fs) == Nt.Ins.run(1n+p, Code.watch(n), Ls(ws, a, f, Locals(w, j, [Nt.Wd.adr{at}])), Lm.St(Nt.Mem.put(ws, m, at), r, g, us), fs) : Nt.Res}:
  +xs = Locals(w, j, [Nt.Wd.adr{at}])
  +ls = Ls(ws, a, f, xs)
  %len : {Nt.Ins.run(1n+p, Rt.Ins.save(_, Rt.L(4n+n), 0n, Code.watch(n)), ls, Lm.St(m, r, g, us), fs) == Nt.Ins.run(1n+p, Code.watch(n), ls, Lm.St(Nt.Mem.put(ws, m, at), r, g, us), fs) : Nt.Res}
  saves(ws, p, 4n+n, 0n, Code.watch(n), ls, m, r, g, us, fs, at, end, pg, At(ws, n, a, f, 2n, xs, len), Lo.gets.app(ws, Con{Nt.Wd.num{a}, Con{Nt.Wd.hdr{0n, f}, xs}}), (%Equal.sym(Nat, Nv.Wds.length(ws), n, len) : Sp.Le(Nat.add(_, at), end); le : Sp.Le(Nat.add(Nv.Wds.length(ws), at), end)), two)

# from the address of Rt.reserve to the end of Rt.tidy
def ends.saved(+p: Nat, +k: Nat, +n: Nat, +ws: Words(), +len: {Nv.Wds.length(ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +w: Nat, +j: Nat, +at: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Words(), +fs: List<&2, Nt.Fun>, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Sp.Le(Nat.add(n, at), end), +two: Sp.Le(2n, at),
  +fit: {Nt.Nat.fits(Nat.add(n, at)) == True{} : Bool}, +fj: {Nt.Nat.fits(Nat.add(j, n)) == True{} : Bool},
  +copy: St.Later(p, k, Sp.Fn.run(p, Nt.Fn.rt{Rt.Rt.copy()}, [Nt.Wd.adr{1n+w}, Nt.Wd.adr{Nat.add(n, at)}, Nt.Wd.num{j}], Lm.St(Nt.Mem.put(ws, m, at), r, g, us), fs), Nt.Res.ret{Nt.Wd.num{0n}, Lm.St(Rooted(ws, n, m, w, j, at), r, g, us)}), +v: Nt.Wd, +t: Nt.State, +res: Nt.Res,
  +tidy: St.Later(p, k, Sp.Fn.run(p, Nt.Fn.rt{Rt.Rt.tidy()}, Tidy.words(at, n, j, a, Rs.Regs.full(r)), Lm.St(Rooted(ws, n, m, w, j, at), r, g, us), fs), Nt.Res.ret{v, t}), next: Ends(p, k, Code.tidied(n), Ls(ws, a, f, Locals(w, j, [Nt.Wd.adr{at}, Nt.Wd.num{0n}, v])), t, fs, res)) ->
  Ends(p, k, Code.saved(n), Ls(ws, a, f, Locals(w, j, [Nt.Wd.adr{at}])), Lm.St(m, r, g, us), fs, res):
  +xs = Locals(w, j, [Nt.Wd.adr{at}])
  +ls = Ls(ws, a, f, xs)
  +m1 = Nt.Mem.put(ws, m, at)
  +rest = {ends.call(p, k, Rt.Rt.copy(), [Rt.L(2n+n), Rt.Plus(Rt.L(4n+n), Rt.N(n)), Rt.L(3n+n)], Code.tidy(n), ws, a, f, xs, Lm.St(m1, r, g, us), fs, [Nt.Wd.adr{1n+w}, Nt.Wd.adr{Nat.add(n, at)}, Nt.Wd.num{j}], Nt.Wd.num{0n}, Lm.St(Rooted(ws, n, m, w, j, at), r, g, us), res,
      Cp.three(Nt.Wds.get(ls, 2n+n), Nt.Exp.op.run(Nt.Op.plus{}, Nt.Wds.get(ls, 4n+n), Some{Nt.Wd.num{n}}), Nt.Wds.get(ls, 3n+n), Nt.Wd.adr{1n+w}, Nt.Wd.adr{Nat.add(n, at)}, Nt.Wd.num{j}, At(ws, n, a, f, 0n, xs, len), past.exp(ls, 4n+n, n, at, fit, At(ws, n, a, f, 2n, xs, len)), At(ws, n, a, f, 1n, xs, len)),
      copy, ends.call(p, k, Rt.Rt.tidy(), [Rt.L(4n+n), Rt.Add(Rt.N(n), Rt.L(3n+n)), Rt.L(n), Rt.Reg(Nt.Reg.full())], Code.tidied(n), ws, a, f, Locals(w, j, [Nt.Wd.adr{at}, Nt.Wd.num{0n}]), Lm.St(Rooted(ws, n, m, w, j, at), r, g, us), fs, Tidy.words(at, n, j, a, Rs.Regs.full(r)), v, t, res,
        tidy.exps(n, ws, len, a, f, w, j, at, Rooted(ws, n, m, w, j, at), r, g, us, fj), tidy, next)) : Ends(p, k, Code.watch(n), ls, Lm.St(m1, r, g, us), fs, res)}
  ends.adr(p, k, 4n+n, Code.save(n), ls, m, r, g, us, fs, at, res, At(ws, n, a, f, 2n, xs, len),
    ends.eq(p, k, Nt.Ins.run(1n+p, Code.save(n), ls, Lm.St(m, r, g, us), fs), Nt.Ins.run(1n+p, Code.watch(n), ls, Lm.St(m1, r, g, us), fs), res, save.all(p, n, ws, len, a, f, w, j, at, m, r, g, us, fs, end, pg, le, two), rest))

# the word i before the base, which is 960 words past w
def watch.adr(+us: Words(), +base: Nat, +i: Nat, +w: Nat, +ew: {Nat.add(Nat.sub(Rl.Watch.back(), i), w) == base : Nat}, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +be: Sp.Le(base, end), +eb: {Nt.Wds.get(us, 11n) == Some{Nt.Wd.adr{base}} : May()}) ->
  {Nt.Exp.op.run(Nt.Op.minus{}, Nt.Wds.get(us, 11n), Some{Nt.Wd.num{Nat.sub(Rl.Watch.back(), i)}}) == Some{Nt.Wd.adr{w}} : May()}:
  +n = Nat.sub(Rl.Watch.back(), i)
  +le = {(%ew : Sp.Le(n, _); K.le.add(n, w)) : Sp.Le(n, base)}
  get.base(us, i, base, w, le, Ft.below(Nat.sub(base, n), end, c, K.le.trans(Nat.sub(base, n), base, end, Sl.sub.le(base, n, le), be)), Lw.sub.of(n, w, base, ew), eb)

# the word of the number of frames, and the last one before the base
def Marks(+m: Words(), +w: Nat, +all: Nat, +x: Nat) -> Data:
  Sp.And({Nt.Mem.get(m, w) == Nt.Wd.num{all} : Nt.Wd}, {Nt.Mem.get(m, Nat.add(959n, w)) == Nt.Wd.num{x} : Nt.Wd})

def keep.exp(+m: Words(), r: Sp.Regs, +g: Hp.Eng, +us: Words(), +ls: Words(), +n: Nat, +w: Nat, +all: Nat, +x: Nat, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +be: Sp.Le(Nat.add(Rl.Watch.back(), w), end),
  +eb: {Nt.Wds.get(us, 11n) == Some{Nt.Wd.adr{Nat.add(Rl.Watch.back(), w)}} : May()}, +marks: Marks(m, w, all, x), +hx: Sp.Le(x, 64n), +hn: Sp.Le(n, Nat.sub(64n, x))) -> {Nt.State.exp(Lm.St(m, r, g, us), Watch.most(n), ls) == Some{Nt.Wd.num{Keep(x, n, all)}} : May()}:
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      +hall = L.fst({Nt.Mem.get(m, w) == Nt.Wd.num{all} : Nt.Wd}, {Nt.Mem.get(m, Nat.add(959n, w)) == Nt.Wd.num{x} : Nt.Wd}, marks)
      +hq = L.snd({Nt.Mem.get(m, w) == Nt.Wd.num{all} : Nt.Wd}, {Nt.Mem.get(m, Nat.add(959n, w)) == Nt.Wd.num{x} : Nt.Wd}, marks)
      +pages = Hp.Eng.pages(g)
      +base = Nat.add(Rl.Watch.back(), w)
      +small = {K.le.trans(64n, Rl.Watch.back(), end, {==}, K.le.trans(Rl.Watch.back(), base, end, K.le.add(Rl.Watch.back(), w), be)) : Sp.Le(64n, end)}
      +s1 = {Sl.sub.le(64n, x, hx) : Sp.Le(Nat.sub(64n, x), 64n)}
      +s2 = {Sl.sub.le(Nat.sub(64n, x), n, hn) : Sp.Le(Most(x, n), Nat.sub(64n, x))}
      keep.run(Nt.Exp.op.run(Nt.Op.sub{}, Nt.Exp.op.run(Nt.Op.sub{}, Some{Nt.Wd.num{64n}}, Nt.Exp.load.run(m, pages, Nt.Exp.op.run(Nt.Op.minus{}, Nt.Wds.get(us, 11n), Some{Nt.Wd.num{Nat.sub(Rl.Watch.back(), 959n)}}), 0n)), Some{Nt.Wd.num{n}}),
        Nt.Exp.load.run(m, pages, Nt.Exp.op.run(Nt.Op.minus{}, Nt.Wds.get(us, 11n), Some{Nt.Wd.num{Nat.sub(Rl.Watch.back(), 0n)}}), 0n), Most(x, n), all,
        most.run(Nt.Exp.load.run(m, pages, Nt.Exp.op.run(Nt.Op.minus{}, Nt.Wds.get(us, 11n), Some{Nt.Wd.num{Nat.sub(Rl.Watch.back(), 959n)}}), 0n), x, n, hx, hn, Ft.below(Nat.sub(64n, x), end, c, K.le.trans(Nat.sub(64n, x), 64n, end, s1, small)),
          Ft.below(Most(x, n), end, c, K.le.trans(Most(x, n), Nat.sub(64n, x), end, s2, K.le.trans(Nat.sub(64n, x), 64n, end, s1, small))),
          load.exp(m, pages, end, us, 959n, Nat.add(959n, w), x, pg, be, watch.adr(us, base, 959n, Nat.add(959n, w), {==}, end, c, be, eb), hq)),
        load.exp(m, pages, end, us, 0n, w, all, pg, K.le.trans(1n+w, base, end, L.le.right(1n, Rl.Watch.back(), w, {==}), be), watch.adr(us, base, 0n, w, {==}, end, c, be, eb), hall))

def ends.store(+p: Nat, +k: Nat, +n: Nat, +ls: Words(), +m: Words(), r: Sp.Regs, +g: Hp.Eng, +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +j: Nat, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Sp.Le(1n+w, end), +two: Sp.Le(2n, w), +res: Nt.Res,
  +e: {Nt.Exp.op.run(Nt.Op.minus{}, Nt.Wds.get(us, 11n), Some{Nt.Wd.num{Nat.sub(Rl.Watch.back(), 0n)}}) == Some{Nt.Wd.adr{w}} : May()}, +at: {Nt.Wds.get(ls, 3n+n) == Some{Nt.Wd.num{j}} : May()}, next: Ends(p, k, Code.reserve(n), ls, Lm.St(Nt.Wds.set(m, w, Nt.Wd.num{j}), r, g, us), fs, res)) ->
  Ends(p, k, Code.count(n), ls, Lm.St(m, r, g, us), fs, res):
  match r next:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +en, +nx} nn:
      +rg = {Sp.Regs{hp, lim, from, to, top, full, en, nx} : Sp.Regs}
      +s = Lm.St(m, rg, g, us)
      +t = Lm.St(Nt.Wds.set(m, w, Nt.Wd.num{j}), rg, g, us)
      +r2 = Nt.Ins.run(1n+p, Code.reserve(n), ls, t, fs)
      ends.eq(p, k, Nt.Ins.run(1n+p, Code.count(n), ls, s, fs), r2, res,
        D.adr.to(Nt.Wd.plus(Nt.State.exp(s, Rl.Watch.at(0n), ls), 0n), w, b => Nt.Res.word(Nt.State.exp(s, Rt.L(3n+n), ls), v => Nt.Res.state(Nt.State.store(s, b, v), s2 => Nt.Ins.run(1n+p, Code.reserve(n), ls, s2, fs))), r2,
          (%Equal.sym(May(), Nt.Exp.op.run(Nt.Op.minus{}, Nt.Wds.get(us, 11n), Some{Nt.Wd.num{Nat.sub(Rl.Watch.back(), 0n)}}), Some{Nt.Wd.adr{w}}, e) : {Nt.Wd.plus(_, 0n) == Some{w} : Maybe<&2, Nat>}; {==}),
          D.word.to(Nt.State.exp(s, Rt.L(3n+n), ls), Nt.Wd.num{j}, v => Nt.Res.state(Nt.State.store(s, w, v), s2 => Nt.Ins.run(1n+p, Code.reserve(n), ls, s2, fs)), r2, at,
            D.state.to(Nt.State.store(s, w, Nt.Wd.num{j}), t, s2 => Nt.Ins.run(1n+p, Code.reserve(n), ls, s2, fs), r2, store(m, rg, g, us, end, w, Nt.Wd.num{j}, pg, le, two), {==}))), nn)

# from the start to the end of Rt.reserve: j of all frames are kept, and the word at w says so
def ends.all(+p: Nat, +k: Nat, +n: Nat, +ws: Words(), +len: {Nv.Wds.length(ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +w: Nat, +all: Nat, +x: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Words(), +fs: List<&2, Nt.Fun>, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end),
  +be: Sp.Le(Nat.add(Rl.Watch.back(), w), end), +two: Sp.Le(2n, w), +eb: {Nt.Wds.get(us, 11n) == Some{Nt.Wd.adr{Nat.add(Rl.Watch.back(), w)}} : May()}, +marks: Marks(m, w, all, x), +hx: Sp.Le(x, 64n), +hn: Sp.Le(n, Nat.sub(64n, x)), +j: Nat, +ej: {Keep(x, n, all) == j : Nat}, +fj: {Nt.Nat.fits(Nat.add(j, n)) == True{} : Bool},
  +v: Nt.Wd, +t: Nt.State, +res: Nt.Res, +reserve: St.Later(p, k, Rv.Reserve(p, Nat.add(j, n), Nt.Wds.set(m, w, Nt.Wd.num{j}), r, g, us, fs), Nt.Res.ret{v, t}), next: Ends(p, k, Code.saved(n), Ls(ws, a, f, Locals(w, j, [v])), t, fs, res)) ->
  Ends(p, k, Code.all(n), Ls(ws, a, f, Nil{}), Lm.St(m, r, g, us), fs, res):
  +s = Lm.St(m, r, g, us)
  +base = Nat.add(Rl.Watch.back(), w)
  +xs = {[Nt.Wd.adr{1n+w}] : Words()}
  +ls = Ls(ws, a, f, Locals(w, j, Nil{}))
  +at = {At(ws, n, a, f, 1n, Locals(w, j, Nil{}), len) : {Nt.Wds.get(ls, 3n+n) == Some{Nt.Wd.num{j}} : May()}}
  ends.let(p, k, Rl.Watch.at(1n), Nt.Ins.let{Watch.most(n), Code.count(n)}, ws, a, f, Nil{}, s, fs, Nt.Wd.adr{1n+w}, res, watch.exp(m, r, g, us, Ls(ws, a, f, Nil{}), 1n, 1n+w, watch.adr(us, base, 1n, 1n+w, K.add.succ(959n, w), end, c, be, eb)),
    ends.let(p, k, Watch.most(n), Code.count(n), ws, a, f, xs, s, fs, Nt.Wd.num{j}, res, (%ej : {Nt.State.exp(s, Watch.most(n), Ls(ws, a, f, xs)) == Some{Nt.Wd.num{_}} : May()}; keep.exp(m, r, g, us, Ls(ws, a, f, xs), n, w, all, x, end, pg, c, be, eb, marks, hx, hn)),
      ends.store(p, k, n, ls, m, r, g, us, fs, w, j, end, pg, K.le.trans(1n+w, base, end, L.le.right(1n, Rl.Watch.back(), w, {==}), be), two, res, watch.adr(us, base, 0n, w, {==}, end, c, be, eb), at,
        ends.call(p, k, Rt.Rt.reserve(), [Rt.Add(Rt.N(n), Rt.L(3n+n))], Code.saved(n), ws, a, f, Locals(w, j, Nil{}), Lm.St(Nt.Wds.set(m, w, Nt.Wd.num{j}), r, g, us), fs, [Nt.Wd.num{Nat.add(j, n)}], v, t, res,
          Ps.one(Nt.Exp.op.run(Nt.Op.add{}, Some{Nt.Wd.num{n}}, Nt.Wds.get(ls, 3n+n)), Nt.Wd.num{Nat.add(j, n)}, all.exp(ls, 3n+n, n, j, fj, at)), reserve, next))))
