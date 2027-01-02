# Link: the start of a function
# =============================
#
# start: a call finds the code of a function, with its words in the first locals. A function
# that starts itself again is a loop; Again is what its code knows of it, and whole is one round.

import Base
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Wasm/shared/shared/memory.bend as Mm
import ../../../../Wasm/shared/exec.bend as Ex
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../shared/proofs/index.bend as I
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/cost.bend as Co
import ../../shared/proofs/run.bend as R
import ../../shared/proofs/step.bend as S
import ../../shared/proofs/memstep.bend as Ms
import ../../shared/proofs/calls.bend as Ca
import ../../shared/proofs/func.bend as F
import ../../shared/proofs/frag.bend as Fg
import ../../shared/proofs/locals.bend as Lw
import ./nums.bend as Nu
import ./low.bend as Lo
import ./place.bend as Pc
import ./steps.bend as Ps
import ./state.bend as Sa
import ./codes.bend as Cd
import ./world.bend as Wl
import ./does.bend as Do
import ./moves.bend as Mo
import ./live.bend as Li
import ./ends.bend as En
import ./ins_exps.bend as Ie
import ./ins_ret.bend as Ir
import ./ins_load.bend as Ld
import ./bodies.bend as Bo
import ./locals.bend as Lc
import ./adds.bend as Ad
import ./cells.bend as Ce
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/arith.bend as A
import ./terms.bend as Te

# The locals
# ----------

def code.Len(c: Nt.Ins, us: Sa.Wds(), +mm: Nat, me: Em.Self) -> List<&2, Em.Instr>:
  Em.Ins.code(c, U32.from_nat(Sa.Len(us)), Em.At{U32.from_nat(mm), Em.Hp.local{U32.from_nat(1n+mm), 0}}, me)

def Zeros(d: Nat) -> Pc.Values():
  List.replicate(Sx.Wasm.Value, d, Ps.Value(0, 0))

# the words, then zeros
def locals(+vs: Pc.Values(), +l: U32) -> {Ca.Locals(vs, F.Locals.types(Some{l})) == List.append(&2, Sx.Wasm.Value, vs, Zeros(U32.to_nat(l))) : Pc.Values()}:
  +t1 = C.replicate.of2(l)
  %Equal.sym(List<&2, Sx.Wasm.Valtype>, K.app(Sx.Wasm.Valtype, t1, Nil{}), t1, K.app.nil(Sx.Wasm.Valtype, t1)) :
    {List.append(&2, Sx.Wasm.Value, vs, Ex.Wasm.defaults(_)) == List.append(&2, Sx.Wasm.Value, vs, Zeros(U32.to_nat(l))) : Pc.Values()}
  %Ca.defaults(U32.to_nat(l)) : {List.append(&2, Sx.Wasm.Value, vs, Ex.Wasm.defaults(t1)) == List.append(&2, Sx.Wasm.Value, vs, _) : Pc.Values()}
  {==}

def len(+vs: Pc.Values(), +d: Nat, +c: Nat, e: {K.len(Sx.Wasm.Value, vs) == c : Nat}) -> {Sa.LenV(List.append(&2, Sx.Wasm.Value, vs, Zeros(d))) == Nat.add(c, d) : Nat}:
  %e : {Sa.LenV(List.append(&2, Sx.Wasm.Value, vs, Zeros(d))) == Nat.add(_, d) : Nat}
  %K.len.rep(Sx.Wasm.Value, d, Ps.Value(0, 0)) : {K.len(Sx.Wasm.Value, K.app(Sx.Wasm.Value, vs, Zeros(d))) == Nat.add(K.len(Sx.Wasm.Value, vs), _) : Nat}
  K.len.app(Sx.Wasm.Value, vs, Zeros(d))

# a local after the words is 0
def zero.at(+vs: Pc.Values(), +d: Nat, +c: Nat, +i: Nat, e: {K.len(Sx.Wasm.Value, vs) == c : Nat}, +h: K.Yes(Nat.is_le(c, i)), l: K.Yes(Nat.is_lt(i, Nat.add(c, d)))) -> {List.get(&2, Sx.Wasm.Value, List.append(&2, Sx.Wasm.Value, vs, Zeros(d)), i) == Some{Ps.Value(0, 0)} : Maybe<&2, Sx.Wasm.Value>}:
  -t1 = List.append(&2, Sx.Wasm.Value, vs, Zeros(d))
  +j = Nat.sub(i, c)
  +s = {K.le.sub(c, i, h) : {Nat.add(c, j) == i : Nat}}
  %s : {List.get(&2, Sx.Wasm.Value, t1, _) == Some{Ps.Value(0, 0)} : Maybe<&2, Sx.Wasm.Value>}
  %e : {List.get(&2, Sx.Wasm.Value, t1, Nat.add(_, j)) == Some{Ps.Value(0, 0)} : Maybe<&2, Sx.Wasm.Value>}
  %I.get.rep(Sx.Wasm.Value, d, Ps.Value(0, 0), j, A.lt.cut(c, j, d, (%Equal.sym(Nat, Nat.add(c, j), i, s) : K.Yes(Nat.is_lt(_, Nat.add(c, d))); l : K.Yes(Nat.is_lt(Nat.add(c, j), Nat.add(c, d)))))) : {List.get(&2, Sx.Wasm.Value, t1, Nat.add(K.len(Sx.Wasm.Value, vs), j)) == _ : Maybe<&2, Sx.Wasm.Value>}
  I.get.past(Sx.Wasm.Value, vs, Zeros(d), j)

# so what is in it for a code
def tmp(+ls: Pc.Values(), +t: U32, h: {List.get(&2, Sx.Wasm.Value, ls, U32.to_nat(t)) == Some{Ps.Value(0, 0)} : Maybe<&2, Sx.Wasm.Value>}) -> {Fg.put(ls, t, Ps.Value(0, 0)) == ls : Pc.Values()}:
  %I.set.same(Sx.Wasm.Value, ls, U32.to_nat(t), Ps.Value(0, 0), h) : {Fg.put(ls, t, Ps.Value(0, 0)) == _ : Pc.Values()}
  Lw.put.set(ls, t, Ps.Value(0, 0))

# The state of the caller
# -----------------------
#
# mm: how many locals the code has on its longest way; its local for a word is the next one,
# and the one after that is for the register hp.

def few.fits(+mm: Nat, +f: K.Yes(N.fits(32n, 2n+mm))) -> K.Yes(N.fits(32n, mm)):
  N.fits.part(2n, 32n, mm, f)

def shape.few(+mm: Nat, +us: Sa.Wds(), +f: K.Yes(N.fits(32n, 2n+mm)), +hn: K.Yes(Nat.is_le(Sa.Len(us), mm))) -> K.Yes(Nat.is_le(Sa.Len(us), U32.to_nat(U32.from_nat(mm)))):
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(mm)), mm, U321.to.from(mm, few.fits(mm, f))) : K.Yes(Nat.is_le(Sa.Len(us), _))
  hn

# of any locals
def tmp.in(+t: U32, +ls: Pc.Values(), +r: K.Yes(Nat.is_lt(1n+U32.to_nat(t), Sa.LenV(ls)))) -> Fg.InLocals(t, ls):
  K.lt.pred(U32.to_nat(t), Sa.LenV(ls), r)

def last.few(+c: Nt.Ins, +mm: Nat, +us: Sa.Wds(), +hm: {Lc.Last(c, Sa.Len(us), 0n) == mm : Nat}, +f: K.Yes(N.fits(32n, 2n+mm))) -> K.Yes(Nat.is_le(Lc.Last(c, Sa.Len(us), 0n), U32.to_nat(U32.from_nat(mm)))):
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(mm)), mm, U321.to.from(mm, few.fits(mm, f))) : K.Yes(Nat.is_le(Lc.Last(c, Sa.Len(us), 0n), _))
  %Equal.sym(Nat, Lc.Last(c, Sa.Len(us), 0n), mm, hm) : K.Yes(Nat.is_le(_, mm))
  K.le.refl(mm)

def loaded(+me: Em.Self, +bs: En.Labels(), +c: Nt.Ins, +us: Sa.Wds(), +ls: Pc.Values(), +mm: Nat, +p: Nat, +z: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +callers: Do.Frames(), +cs: Do.Asks(), +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +m0: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>, +hm: {Lc.Last(c, Sa.Len(us), 0n) == mm : Nat}, +f: K.Yes(N.fits(32n, 2n+mm)), sim: @+hp: Em.Hp -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @lv: Li.Live(fx, n, hp, us, ls2, U32.from_nat(mm), gl, mem, m0, gs, pages, max) -> @rm: K.Yes(Cd.Ins.room(c, Sa.Len(us), Ad.Lim.at{U32.to_nat(U32.from_nat(mm))}, Ce.Hp.is_local(hp))) -> En.Code(Te.run.State(p, c, us, m0, gs, pages, max, oks, fs), p, fx, o, n, z, bs, callers, cs, Nil{}, ls2, U32.from_nat(mm), gl, mem, h2, l2, pages, oks, Em.Ins.code(c, U32.from_nat(Sa.Len(us)), Em.At{U32.from_nat(mm), hp}, me)),
  q: Ld.Loaded(fx, o, n, z, bs, callers, cs, Nil{}, ls, U32.from_nat(mm), gl, mem, h, l, us, m0, gs, pages, max, oks, Em.Hp.local{U32.from_nat(1n+mm), 0}, Nil{}, code.Len(c, us, mm, me))) -> En.Code(Te.run.State(p, c, us, m0, gs, pages, max, oks, fs), p, fx, o, n, z, bs, callers, cs, Nil{}, ls, U32.from_nat(mm), gl, mem, h, l, pages, oks, Em.Hp.load(Em.Hp.local{U32.from_nat(1n+mm), 0}, code.Len(c, us, mm, me))):
  (+ls2, q1) = q
  (+h2, q2) = q1
  (+l2, q3) = q2
  (lv2, to) = q3
  +t2 = code.Len(c, us, mm, me)
  +t1 = Em.Hp.load(Em.Hp.local{U32.from_nat(1n+mm), 0}, t2)
  En.go(Te.run.State(p, c, us, m0, gs, pages, max, oks, fs), p, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, t1, Nil{}, Nil{}, ls, U32.from_nat(mm), h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, t2, Nil{}, Nil{}, ls2, U32.from_nat(mm), h2, l2, Ms.St(o, gl, pages, mem, oks)), En.Depth(bs), Mo.Cost(t1, n, z), Mo.Cost(t2, n, z), o, n, callers, cs, to,
    sim(Em.Hp.local{U32.from_nat(1n+mm), 0}, ls2, h2, l2, lv2, Lc.room(c, Sa.Len(us), 0n, False{}, U32.to_nat(U32.from_nat(mm)), True{}, last.few(c, mm, us, hm, f), K.or.t(Bool.not(Lc.Cells(c, False{}))))))

# The code
# --------

# b: whether the code makes cells; then the register hp gets in its local first
def body(b: Bool, +me: Em.Self, +bs: En.Labels(), +c: Nt.Ins, +us: Sa.Wds(), +ls: Pc.Values(), +mm: Nat, +p: Nat, +z: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +callers: Do.Frames(), +cs: Do.Asks(), +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +m0: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>, +a: Sa.Locs(us, ls, n), +f: K.Yes(N.fits(32n, 2n+mm)), +hn: K.Yes(Nat.is_le(Sa.Len(us), mm)), +r: K.Yes(Nat.is_lt(1n+U32.to_nat(U32.from_nat(mm)), Sa.LenV(ls))), +gb: Do.Glob(fx, n, gl, mem, Nt.State{m0, gs, pages, max, oks}), +eb: {Lc.Cells(c, False{}) == b : Bool}, +hm: {Lc.Last(c, Sa.Len(us), 0n) == mm : Nat}, sim: @+hp: Em.Hp -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @lv: Li.Live(fx, n, hp, us, ls2, U32.from_nat(mm), gl, mem, m0, gs, pages, max) -> @rm: K.Yes(Cd.Ins.room(c, Sa.Len(us), Ad.Lim.at{U32.to_nat(U32.from_nat(mm))}, Ce.Hp.is_local(hp))) -> En.Code(Te.run.State(p, c, us, m0, gs, pages, max, oks, fs), p, fx, o, n, z, bs, callers, cs, Nil{}, ls2, U32.from_nat(mm), gl, mem, h2, l2, pages, oks, Em.Ins.code(c, U32.from_nat(Sa.Len(us)), Em.At{U32.from_nat(mm), hp}, me))) ->
  En.Code(Te.run.State(p, c, us, m0, gs, pages, max, oks, fs), p, fx, o, n, z, bs, callers, cs, Nil{}, ls, U32.from_nat(mm), gl, mem, h, l, pages, oks, Bo.Inner(Em.Seen{U32.from_nat(mm), b}, U32.from_nat(Sa.Len(us)), c, me)):
  match b:
    case False{}:
      sim(Em.Hp.global{}, ls, h, l, Ld.live(fx, n, gl, mem, m0, gs, pages, max, oks, Em.Hp.global{}, us, ls, U32.from_nat(mm), gb, a, Ir.regs.any(gs, gl, Nil{}, ls, n, Ld.glob.regs(fx, n, gl, mem, m0, gs, pages, max, oks, gb)), (shape.few(mm, us, f, hn), (tmp.in(U32.from_nat(mm), ls, r), r))),
        Lc.room(c, Sa.Len(us), 0n, b, U32.to_nat(U32.from_nat(mm)), b, last.few(c, mm, us, hm, f), (%Equal.sym(Bool, Lc.Cells(c, b), b, eb) : K.Yes(Lc.Imp(_, b)); {==} : K.Yes(Lc.Imp(Lc.Cells(c, b), b)))))
    case True{}:
      -t2 = U32.to_nat(U32.from_nat(mm))
      -t1 = U32.to_nat(U32.from_nat(1n+mm))
      loaded(me, bs, c, us, ls, mm, p, z, fx, o, n, callers, cs, gl, mem, h, l, m0, gs, pages, max, oks, fs, hm, f, sim,
        Ld.load(fx, o, n, z, bs, callers, cs, Nil{}, ls, U32.from_nat(mm), gl, mem, h, l, us, m0, gs, pages, max, oks, Em.Hp.local{U32.from_nat(1n+mm), 0}, Nil{}, code.Len(c, us, mm, me), a, (shape.few(mm, us, f, hn), (tmp.in(U32.from_nat(mm), ls, r), (+e = {(%Equal.sym(Nat, t2, mm, U321.to.from(mm, few.fits(mm, f))) : {t1 == 1n+_ : Nat}; U321.to.from(1n+mm, N.fits.part(1n, 32n, 1n+mm, f)) : {t1 == 1n+t2 : Nat}) : {t1 == 1n+t2 : Nat}}; (e, (%Equal.sym(Nat, t1, 1n+t2, e) : K.Yes(Nat.is_lt(_, Sa.LenV(ls))); r : K.Yes(Nat.is_lt(t1, Sa.LenV(ls)))))))), gb))

# The loop
# --------

# the code of the function f of k words, whose own jumps go to me
def Own(+c: Nt.Ins, +k: Nat, +me: Em.Self) -> Pc.Is():
  Bo.Inner(Em.Ins.seen(c, U32.from_nat(k), Em.Seen{0, False{}}), U32.from_nat(k), c, me)

# the label of its loop
def Lab(+f: Nt.Fn, +k: Nat, +c: Nt.Ins, +n: Nu.Nums) -> Ex.Wasm.Label:
  S.Round(C.As.code(Lo.Low.code(Own(c, k, Em.Self.loop{f, k, 0n}), n), Nil{}))

# what is so where the jumps of the function go to me: out of d blocks there is its loop
def Again(me: Em.Self, +fs: List<&2, Nt.Fun>, +n: Nu.Nums, +bs: En.Labels(), +t: U32) -> Data:
  match me:
    case Em.Self.none{}:
      Unit
    case Em.Self.loop{+f, +k, +d}:
      Sigma<&2, &2, Nt.Ins, c => K.P2({Nt.Fun.find(fs, f) == Some{Nt.Fun{f, k, c}} : Maybe<&2, Nt.Fun>}, K.P2(K.Yes(Bo.IsLoop(f, k, c)), K.P2(K.Yes(N.fits(32n, d)), K.P2({List.drop(&2, Ex.Wasm.Label, bs, d) == [Lab(f, k, c, n)] : En.Labels()}, {t == U32.from_nat(Lc.Last(c, k, 0n)) : U32}))))>

# what the code c does with the words us, wherever its jumps go
def Sim(+c: Nt.Ins, +us: Sa.Wds(), +p: Nat, +z: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +callers: Do.Frames(), +cs: Do.Asks(), +gl: Pc.Values(), +mem: Ms.Two, +m0: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>) -> Kind(&1):
  @+me: Em.Self -> @+bs: En.Labels() -> @+tl: En.Blocks(bs) -> @+hp: Em.Hp -> @+ls: Pc.Values() -> @+t: U32 -> @+h: U32 -> @+l: U32 -> @+rd: Again(me, fs, n, bs, t) -> @+lv: Li.Live(fx, n, hp, us, ls, t, gl, mem, m0, gs, pages, max) -> @+rm: K.Yes(Cd.Ins.room(c, Sa.Len(us), Ad.Lim.at{U32.to_nat(t)}, Ce.Hp.is_local(hp))) ->
    En.Code(Te.run.State(p, c, us, m0, gs, pages, max, oks, fs), p, fx, o, n, z, bs, callers, cs, Nil{}, ls, t, gl, mem, h, l, pages, oks, Sa.code.Len(c, us, t, hp, me))

# its locals are few
def fits.last(+c: Nt.Ins, +k: Nat, +fz: K.Yes(N.fits(32n, Nat.add(Cd.Ins.binds(c), 2n+k)))) -> K.Yes(N.fits(32n, 2n+Lc.Last(c, k, 0n))):
  +x = Nat.add(Cd.Ins.binds(c), k)
  N.fits.le(32n, 2n+Lc.Last(c, k, 0n), 2n+x, Lc.last.le(c, k, 0n, x, K.le.refl(x), K.le.of_zero(x)), (%K.add.swap(2n, Cd.Ins.binds(c), k) : K.Yes(N.fits(32n, _)); fz : K.Yes(N.fits(32n, 2n+x))))

def seen.is(+c: Nt.Ins, +k: Nat, +fz: K.Yes(N.fits(32n, Nat.add(Cd.Ins.binds(c), 2n+k)))) -> {Em.Ins.seen(c, U32.from_nat(k), Em.Seen{0, False{}}) == Em.Seen{U32.from_nat(Lc.Last(c, k, 0n)), Lc.Cells(c, False{})} : Em.Seen}:
  +x = Nat.add(Cd.Ins.binds(c), k)
  Lc.count(c, k, 0n, False{}, x, K.le.refl(x), K.le.of_zero(x), N.fits.part(2n, 32n, x, (%K.add.swap(2n, Cd.Ins.binds(c), k) : K.Yes(N.fits(32n, _)); fz : K.Yes(N.fits(32n, 2n+x)))))

# one round: the words are in the first locals
def whole(+me: Em.Self, +bs: En.Labels(), +tl: En.Blocks(bs), +ls: Pc.Values(), +h: U32, +l: U32, +c: Nt.Ins, +us: Sa.Wds(), +p: Nat, +z: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +callers: Do.Frames(), +cs: Do.Asks(), +gl: Pc.Values(), +mem: Ms.Two, +m0: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>, +rd: Again(me, fs, n, bs, U32.from_nat(Lc.Last(c, Sa.Len(us), 0n))), +a: Sa.Locs(us, ls, n), +fz: K.Yes(N.fits(32n, Nat.add(Cd.Ins.binds(c), 2n+Sa.Len(us)))), +r: K.Yes(Nat.is_lt(1n+U32.to_nat(U32.from_nat(Lc.Last(c, Sa.Len(us), 0n))), Sa.LenV(ls))), +gb: Do.Glob(fx, n, gl, mem, Nt.State{m0, gs, pages, max, oks}), sim: Sim(c, us, p, z, fx, o, n, callers, cs, gl, mem, m0, gs, pages, max, oks, fs)) ->
  En.Code(Te.run.State(p, c, us, m0, gs, pages, max, oks, fs), p, fx, o, n, z, bs, callers, cs, Nil{}, ls, U32.from_nat(Lc.Last(c, Sa.Len(us), 0n)), gl, mem, h, l, pages, oks, Own(c, Sa.Len(us), me)):
  +mm = Lc.Last(c, Sa.Len(us), 0n)
  %Equal.sym(Em.Seen, Em.Ins.seen(c, U32.from_nat(Sa.Len(us)), Em.Seen{0, False{}}), Em.Seen{U32.from_nat(mm), Lc.Cells(c, False{})}, seen.is(c, Sa.Len(us), fz)) : En.Code(Te.run.State(p, c, us, m0, gs, pages, max, oks, fs), p, fx, o, n, z, bs, callers, cs, Nil{}, ls, U32.from_nat(mm), gl, mem, h, l, pages, oks, Bo.Inner(_, U32.from_nat(Sa.Len(us)), c, me))
  body(Lc.Cells(c, False{}), me, bs, c, us, ls, mm, p, z, fx, o, n, callers, cs, gl, mem, h, l, m0, gs, pages, max, oks, fs, a, fits.last(c, Sa.Len(us), fz), Lc.last.n(c, Sa.Len(us), 0n), r, gb, {==}, {==}, hp => ls2 => h2 => l2 => lv => rm => sim(me, bs, tl, hp, ls2, U32.from_nat(mm), h2, l2, rd, lv, rm))

# b: whether the function is a loop
def start.if(b: Bool, +f: Nt.Fn, +ls: Pc.Values(), +c: Nt.Ins, +us: Sa.Wds(), +eb: {Bo.IsLoop(f, Sa.Len(us), c) == b : Bool}, +p: Nat, +z: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +callers: Do.Frames(), +cs: Do.Asks(), +gl: Pc.Values(), +mem: Ms.Two, +m0: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>, +ef: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, Sa.Len(us), c}} : Maybe<&2, Nt.Fun>}, +a: Sa.Locs(us, ls, n), +fz: K.Yes(N.fits(32n, Nat.add(Cd.Ins.binds(c), 2n+Sa.Len(us)))), +r: K.Yes(Nat.is_lt(1n+U32.to_nat(U32.from_nat(Lc.Last(c, Sa.Len(us), 0n))), Sa.LenV(ls))), +gb: Do.Glob(fx, n, gl, mem, Nt.State{m0, gs, pages, max, oks}), sim: Sim(c, us, p, z, fx, o, n, callers, cs, gl, mem, m0, gs, pages, max, oks, fs)) ->
  Do.Does(Te.run.State(p, c, us, m0, gs, pages, max, oks, fs), p, fx, S.At(S.Env.top(callers, cs), C.As.code(Lo.Low.code(Bo.Wrap(b, Own(c, Sa.Len(us), Bo.Me(b, f, Sa.Len(us)))), n), Nil{}), Nil{}, Fg.put(ls, U32.from_nat(Lc.Last(c, Sa.Len(us), 0n)), Ps.Value(0, 0)), Ms.St(o, gl, pages, mem, oks)), Co.Cost(Lo.Low.code(Bo.Wrap(b, Own(c, Sa.Len(us), Bo.Me(b, f, Sa.Len(us)))), n), z), o, n, callers, cs):
  match b:
    case False{}:
      whole(Em.Self.none{}, Nil{}, Unit{}, ls, 0, 0, c, us, p, z, fx, o, n, callers, cs, gl, mem, m0, gs, pages, max, oks, fs, Unit{}, a, fz, r, gb, sim)
    case True{}:
      +t3 = Te.run.State(p, c, us, m0, gs, pages, max, oks, fs)
      +me = {Em.Self.loop{f, Sa.Len(us), 0n} : Em.Self}
      +xs = Own(c, Sa.Len(us), me)
      +bs = {[Lab(f, Sa.Len(us), c, n)] : En.Labels()}
      +t = U32.from_nat(Lc.Last(c, Sa.Len(us), 0n))
      +t2 = Mo.Pos(S.Env{bs, 1n, callers, cs}, n, xs, Nil{}, Nil{}, ls, t, 0, 0, Ms.St(o, gl, pages, mem, oks))
      +t1 = S.At(S.Env.top(callers, cs), C.As.code(Lo.Low.code([Em.Instr.loop{xs}], n), Nil{}), Nil{}, Fg.put(ls, t, Ps.Value(0, 0)), Ms.St(o, gl, pages, mem, oks))
      %Equal.sym(Nat, Nat.add(Mo.Cost(xs, n, z), 1n), 1n+Mo.Cost(xs, n, z), K.add.comm(Mo.Cost(xs, n, z), 1n)) :
        Do.Does(t3, p, fx, t1, 1n+_, o, n, callers, cs)
      Do.step(t3, p, fx, t1, t2, 2n+Mo.Cost(xs, n, z), 1n+Mo.Cost(xs, n, z), o, n, callers, cs,
        R.one(fx, t1, t2, 1n+Mo.Cost(xs, n, z), {==}),
        whole(me, bs, ((0n, (Some{Lo.code.code(xs, n)}, (0n, {==}))), Unit{}), ls, 0, 0, c, us, p, z, fx, o, n, callers, cs, gl, mem, m0, gs, pages, max, oks, fs, (c, (ef, (eb, ({==}, ({==}, {==}))))), a, fz, r, gb, sim))
