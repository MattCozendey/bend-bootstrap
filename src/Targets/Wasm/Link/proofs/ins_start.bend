# Link: the start of a function
# =============================
#
# start: a call finds the code of a function, with its words in the first locals. A function
# that starts itself again is a loop; Again is what its code knows of it, and whole is one round.

import Base
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/shared/memory.bend as Mm
import ../../Model/shared/exec.bend as Ex
import ../../../../Compiler/Native/impl.bend as Nt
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
import ../../../../Shared/proofs/nums.bend as Nms

# The locals
# ----------

def Zeros(d: Nat) -> Pc.Values():
  List.replicate(Sx.Wasm.Value, d, Ps.Value(0, 0))

# the words, then zeros
def locals(+vs: Pc.Values(), +l: U32) -> {Ca.Locals(vs, F.Locals.types(Some{l})) == List.append(&2, Sx.Wasm.Value, vs, Zeros(U32.to_nat(l))) : Pc.Values()}:
  %Equal.sym(List<&2, Sx.Wasm.Valtype>, K.app(Sx.Wasm.Valtype, List.replicate(Sx.Wasm.Valtype, U32.to_nat(l), C.i64()), Nil{}), List.replicate(Sx.Wasm.Valtype, U32.to_nat(l), C.i64()), K.app.nil(Sx.Wasm.Valtype, List.replicate(Sx.Wasm.Valtype, U32.to_nat(l), C.i64()))) :
    {List.append(&2, Sx.Wasm.Value, vs, Ex.Wasm.defaults(_)) == List.append(&2, Sx.Wasm.Value, vs, Zeros(U32.to_nat(l))) : Pc.Values()}
  Equal.cong(Pc.Values(), Pc.Values(), z => List.append(&2, Sx.Wasm.Value, vs, z), Ex.Wasm.defaults(List.replicate(Sx.Wasm.Valtype, U32.to_nat(l), C.i64())), Zeros(U32.to_nat(l)), Ca.defaults(U32.to_nat(l)))

def len(+vs: Pc.Values(), +d: Nat, +c: Nat, e: {K.len(Sx.Wasm.Value, vs) == c : Nat}) -> {Sa.LenV(List.append(&2, Sx.Wasm.Value, vs, Zeros(d))) == Nat.add(c, d) : Nat}:
  %e : {Sa.LenV(List.append(&2, Sx.Wasm.Value, vs, Zeros(d))) == Nat.add(_, d) : Nat}
  Equal.trans(Nat, K.len(Sx.Wasm.Value, K.app(Sx.Wasm.Value, vs, Zeros(d))), Nat.add(K.len(Sx.Wasm.Value, vs), K.len(Sx.Wasm.Value, Zeros(d))), Nat.add(K.len(Sx.Wasm.Value, vs), d), K.len.app(Sx.Wasm.Value, vs, Zeros(d)),
    Equal.cong(Nat, Nat, x => Nat.add(K.len(Sx.Wasm.Value, vs), x), K.len(Sx.Wasm.Value, Zeros(d)), d, K.len.rep(Sx.Wasm.Value, d, Ps.Value(0, 0))))

def lt.cancel(k: Nat, -a: Nat, -b: Nat, h: {Nat.is_lt(Nat.add(k, a), Nat.add(k, b)) == True{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+j:
      lt.cancel(j, a, b, h)

# a local after the words is 0
def zero.at(+vs: Pc.Values(), +d: Nat, +c: Nat, +i: Nat, e: {K.len(Sx.Wasm.Value, vs) == c : Nat}, +h: {Nat.is_le(c, i) == True{} : Bool}, l: {Nat.is_lt(i, Nat.add(c, d)) == True{} : Bool}) -> {List.get(&2, Sx.Wasm.Value, List.append(&2, Sx.Wasm.Value, vs, Zeros(d)), i) == Some{Ps.Value(0, 0)} : Maybe<&2, Sx.Wasm.Value>}:
  +j = Nat.sub(i, c)
  +s = {K.le.sub(c, i, h) : {Nat.add(c, j) == i : Nat}}
  %s : {List.get(&2, Sx.Wasm.Value, List.append(&2, Sx.Wasm.Value, vs, Zeros(d)), _) == Some{Ps.Value(0, 0)} : Maybe<&2, Sx.Wasm.Value>}
  %e : {List.get(&2, Sx.Wasm.Value, List.append(&2, Sx.Wasm.Value, vs, Zeros(d)), Nat.add(_, j)) == Some{Ps.Value(0, 0)} : Maybe<&2, Sx.Wasm.Value>}
  Equal.trans(Maybe<&2, Sx.Wasm.Value>, List.get(&2, Sx.Wasm.Value, List.append(&2, Sx.Wasm.Value, vs, Zeros(d)), Nat.add(K.len(Sx.Wasm.Value, vs), j)), List.get(&2, Sx.Wasm.Value, Zeros(d), j), Some{Ps.Value(0, 0)}, I.get.past(Sx.Wasm.Value, vs, Zeros(d), j),
    I.get.rep(Sx.Wasm.Value, d, Ps.Value(0, 0), j, lt.cancel(c, j, d, (%Equal.sym(Nat, Nat.add(c, j), i, s) : {Nat.is_lt(_, Nat.add(c, d)) == True{} : Bool}; l : {Nat.is_lt(Nat.add(c, j), Nat.add(c, d)) == True{} : Bool}))))

# so what is in it for a code
def tmp(+ls: Pc.Values(), +t: U32, h: {List.get(&2, Sx.Wasm.Value, ls, U32.to_nat(t)) == Some{Ps.Value(0, 0)} : Maybe<&2, Sx.Wasm.Value>}) -> {Fg.put(ls, t, Ps.Value(0, 0)) == ls : Pc.Values()}:
  Equal.trans(Pc.Values(), Fg.put(ls, t, Ps.Value(0, 0)), List.set(&2, Sx.Wasm.Value, ls, U32.to_nat(t), Ps.Value(0, 0)), ls, Lw.put.set(ls, t, Ps.Value(0, 0)), I.set.same(Sx.Wasm.Value, ls, U32.to_nat(t), Ps.Value(0, 0), h))

# The state of the caller
# -----------------------
#
# mm: how many locals the code has on its longest way; its local for a word is the next one,
# and the one after that is for the register hp.

def few.fits(+mm: Nat, +f: {N.fits(Nms.n32(), 2n+mm) == True{} : Bool}) -> {N.fits(Nms.n32(), mm) == True{} : Bool}:
  N.fits.part(2n, Nms.n32(), mm, f)

def many(+mm: Nat, +us: Sa.Wds(), +xs: Pc.Els(), -n: Nu.Nums, +row: Ie.Row(n, us, xs), +f: {N.fits(Nms.n32(), 2n+mm) == True{} : Bool}, +hn: {Nat.is_le(Sa.Len(us), mm) == True{} : Bool}) -> {Sa.LenV(List.append(&2, Sx.Wasm.Value, Ie.Values(xs), Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us)))))))) == 2n+mm : Nat}:
  Equal.trans(Nat, Sa.LenV(List.append(&2, Sx.Wasm.Value, Ie.Values(xs), Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us)))))))), Nat.add(Sa.Len(us), U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us)))))), 2n+mm, len(Ie.Values(xs), U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us))))), Sa.Len(us), Ie.row.len(us, xs, n, row)), Bo.declared(mm, Sa.Len(us), hn, f))

def same(+mm: Nat, +us: Sa.Wds(), +xs: Pc.Els(), -n: Nu.Nums, +row: Ie.Row(n, us, xs), +f: {N.fits(Nms.n32(), 2n+mm) == True{} : Bool}, +hn: {Nat.is_le(Sa.Len(us), mm) == True{} : Bool}) -> {Fg.put(List.append(&2, Sx.Wasm.Value, Ie.Values(xs), Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us))))))), U32.from_nat(mm), Ps.Value(0, 0)) == List.append(&2, Sx.Wasm.Value, Ie.Values(xs), Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us))))))) : Pc.Values()}:
  tmp(List.append(&2, Sx.Wasm.Value, Ie.Values(xs), Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us))))))), U32.from_nat(mm), (%Equal.sym(Nat, U32.to_nat(U32.from_nat(mm)), mm, U321.to.from(mm, few.fits(mm, f))) : {List.get(&2, Sx.Wasm.Value, List.append(&2, Sx.Wasm.Value, Ie.Values(xs), Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us))))))), _) == Some{Ps.Value(0, 0)} : Maybe<&2, Sx.Wasm.Value>};
    zero.at(Ie.Values(xs), U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us))))), Sa.Len(us), mm, Ie.row.len(us, xs, n, row), hn, (%Equal.sym(Nat, Nat.add(Sa.Len(us), U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us)))))), 2n+mm, Bo.declared(mm, Sa.Len(us), hn, f)) : {Nat.is_lt(mm, _) == True{} : Bool}; K.le.lt(mm, 2n+mm, K.le.succ(mm, mm, K.le.refl(mm))) : {Nat.is_lt(mm, Nat.add(Sa.Len(us), U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us))))))) == True{} : Bool}))
    : {List.get(&2, Sx.Wasm.Value, List.append(&2, Sx.Wasm.Value, Ie.Values(xs), Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us))))))), U32.to_nat(U32.from_nat(mm))) == Some{Ps.Value(0, 0)} : Maybe<&2, Sx.Wasm.Value>}))

def shape.few(+mm: Nat, +us: Sa.Wds(), +f: {N.fits(Nms.n32(), 2n+mm) == True{} : Bool}, +hn: {Nat.is_le(Sa.Len(us), mm) == True{} : Bool}) -> {Nat.is_le(Sa.Len(us), U32.to_nat(U32.from_nat(mm))) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(mm)), mm, U321.to.from(mm, few.fits(mm, f))) : {Nat.is_le(Sa.Len(us), _) == True{} : Bool}
  hn

# of any locals
def tmp.in(+t: U32, +ls: Pc.Values(), +r: {Nat.is_lt(1n+U32.to_nat(t), Sa.LenV(ls)) == True{} : Bool}) -> Fg.InLocals(t, ls):
  K.lt.pred(U32.to_nat(t), Sa.LenV(ls), r)

def hp.at(+mm: Nat, +ls: Pc.Values(), +f: {N.fits(Nms.n32(), 2n+mm) == True{} : Bool}, +r: {Nat.is_lt(1n+U32.to_nat(U32.from_nat(mm)), Sa.LenV(ls)) == True{} : Bool}) -> Li.HpAt(Em.Hp.local{U32.from_nat(1n+mm), 0}, U32.from_nat(mm), ls):
  +e = {(%Equal.sym(Nat, U32.to_nat(U32.from_nat(mm)), mm, U321.to.from(mm, few.fits(mm, f))) : {U32.to_nat(U32.from_nat(1n+mm)) == 1n+_ : Nat}; U321.to.from(1n+mm, N.fits.part(1n, Nms.n32(), 1n+mm, f)) : {U32.to_nat(U32.from_nat(1n+mm)) == 1n+U32.to_nat(U32.from_nat(mm)) : Nat}) : {U32.to_nat(U32.from_nat(1n+mm)) == 1n+U32.to_nat(U32.from_nat(mm)) : Nat}}
  (e, (%Equal.sym(Nat, U32.to_nat(U32.from_nat(1n+mm)), 1n+U32.to_nat(U32.from_nat(mm)), e) : {Nat.is_lt(_, Sa.LenV(ls)) == True{} : Bool}; r : {Nat.is_lt(U32.to_nat(U32.from_nat(1n+mm)), Sa.LenV(ls)) == True{} : Bool}))

def room.two(+mm: Nat, +us: Sa.Wds(), +xs: Pc.Els(), -n: Nu.Nums, +row: Ie.Row(n, us, xs), +f: {N.fits(Nms.n32(), 2n+mm) == True{} : Bool}, +hn: {Nat.is_le(Sa.Len(us), mm) == True{} : Bool}) -> {Nat.is_lt(1n+U32.to_nat(U32.from_nat(mm)), Sa.LenV(List.append(&2, Sx.Wasm.Value, Ie.Values(xs), Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us))))))))) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(mm)), mm, U321.to.from(mm, few.fits(mm, f))) : {Nat.is_lt(1n+_, Sa.LenV(List.append(&2, Sx.Wasm.Value, Ie.Values(xs), Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us))))))))) == True{} : Bool}
  %Equal.sym(Nat, Sa.LenV(List.append(&2, Sx.Wasm.Value, Ie.Values(xs), Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us)))))))), 2n+mm, many(mm, us, xs, n, row, f, hn)) : {Nat.is_lt(1n+mm, _) == True{} : Bool}
  K.le.lt(1n+mm, 2n+mm, K.le.refl(2n+mm))

def last.few(+c: Nt.Ins, +mm: Nat, +us: Sa.Wds(), +hm: {Lc.Last(c, Sa.Len(us), 0n) == mm : Nat}, +f: {N.fits(Nms.n32(), 2n+mm) == True{} : Bool}) -> {Nat.is_le(Lc.Last(c, Sa.Len(us), 0n), U32.to_nat(U32.from_nat(mm))) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(mm)), mm, U321.to.from(mm, few.fits(mm, f))) : {Nat.is_le(Lc.Last(c, Sa.Len(us), 0n), _) == True{} : Bool}
  %Equal.sym(Nat, Lc.Last(c, Sa.Len(us), 0n), mm, hm) : {Nat.is_le(_, mm) == True{} : Bool}
  K.le.refl(mm)

def loaded(+me: Em.Self, +bs: En.Labels(), +c: Nt.Ins, +us: Sa.Wds(), +ls: Pc.Values(), +mm: Nat, +p: Nat, +z: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +callers: Do.Frames(), +cs: Do.Asks(), +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +m0: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>, +hm: {Lc.Last(c, Sa.Len(us), 0n) == mm : Nat}, +f: {N.fits(Nms.n32(), 2n+mm) == True{} : Bool}, sim: @+hp: Em.Hp -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @lv: Li.Live(fx, n, hp, us, ls2, U32.from_nat(mm), gl, mem, m0, gs, pages, max) -> @rm: {Cd.Ins.room(c, Sa.Len(us), Ad.Lim.at{U32.to_nat(U32.from_nat(mm))}, Ce.Hp.is_local(hp)) == True{} : Bool} -> En.Code(Nt.Ins.run(p, c, us, Nt.State{m0, gs, pages, max, oks}, fs), p, fx, o, n, z, bs, callers, cs, Nil{}, ls2, U32.from_nat(mm), gl, mem, h2, l2, pages, oks, Em.Ins.code(c, U32.from_nat(Sa.Len(us)), Em.At{U32.from_nat(mm), hp}, me)),
  q: Ld.Loaded(fx, o, n, z, bs, callers, cs, Nil{}, ls, U32.from_nat(mm), gl, mem, h, l, us, m0, gs, pages, max, oks, Em.Hp.local{U32.from_nat(1n+mm), 0}, Nil{}, Em.Ins.code(c, U32.from_nat(Sa.Len(us)), Em.At{U32.from_nat(mm), Em.Hp.local{U32.from_nat(1n+mm), 0}}, me))) -> En.Code(Nt.Ins.run(p, c, us, Nt.State{m0, gs, pages, max, oks}, fs), p, fx, o, n, z, bs, callers, cs, Nil{}, ls, U32.from_nat(mm), gl, mem, h, l, pages, oks, Em.Hp.load(Em.Hp.local{U32.from_nat(1n+mm), 0}, Em.Ins.code(c, U32.from_nat(Sa.Len(us)), Em.At{U32.from_nat(mm), Em.Hp.local{U32.from_nat(1n+mm), 0}}, me))):
  (+ls2, q1) = q
  (+h2, q2) = q1
  (+l2, q3) = q2
  (lv2, to) = q3
  En.go(Nt.Ins.run(p, c, us, Nt.State{m0, gs, pages, max, oks}, fs), p, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Hp.load(Em.Hp.local{U32.from_nat(1n+mm), 0}, Em.Ins.code(c, U32.from_nat(Sa.Len(us)), Em.At{U32.from_nat(mm), Em.Hp.local{U32.from_nat(1n+mm), 0}}, me)), Nil{}, Nil{}, ls, U32.from_nat(mm), h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Ins.code(c, U32.from_nat(Sa.Len(us)), Em.At{U32.from_nat(mm), Em.Hp.local{U32.from_nat(1n+mm), 0}}, me), Nil{}, Nil{}, ls2, U32.from_nat(mm), h2, l2, Ms.St(o, gl, pages, mem, oks)), En.Depth(bs), Mo.Cost(Em.Hp.load(Em.Hp.local{U32.from_nat(1n+mm), 0}, Em.Ins.code(c, U32.from_nat(Sa.Len(us)), Em.At{U32.from_nat(mm), Em.Hp.local{U32.from_nat(1n+mm), 0}}, me)), n, z), Mo.Cost(Em.Ins.code(c, U32.from_nat(Sa.Len(us)), Em.At{U32.from_nat(mm), Em.Hp.local{U32.from_nat(1n+mm), 0}}, me), n, z), o, n, callers, cs, to,
    sim(Em.Hp.local{U32.from_nat(1n+mm), 0}, ls2, h2, l2, lv2, Lc.room(c, Sa.Len(us), 0n, False{}, U32.to_nat(U32.from_nat(mm)), True{}, last.few(c, mm, us, hm, f), Bo.imp.true(Lc.Cells(c, False{})))))

# The code
# --------

# b: whether the code makes cells; then the register hp gets in its local first
def body(b: Bool, +me: Em.Self, +bs: En.Labels(), +c: Nt.Ins, +us: Sa.Wds(), +ls: Pc.Values(), +mm: Nat, +p: Nat, +z: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +callers: Do.Frames(), +cs: Do.Asks(), +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +m0: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>, +a: Sa.Locs(us, ls, n), +f: {N.fits(Nms.n32(), 2n+mm) == True{} : Bool}, +hn: {Nat.is_le(Sa.Len(us), mm) == True{} : Bool}, +r: {Nat.is_lt(1n+U32.to_nat(U32.from_nat(mm)), Sa.LenV(ls)) == True{} : Bool}, +gb: Do.Glob(fx, n, gl, mem, Nt.State{m0, gs, pages, max, oks}), +eb: {Lc.Cells(c, False{}) == b : Bool}, +hm: {Lc.Last(c, Sa.Len(us), 0n) == mm : Nat}, sim: @+hp: Em.Hp -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @lv: Li.Live(fx, n, hp, us, ls2, U32.from_nat(mm), gl, mem, m0, gs, pages, max) -> @rm: {Cd.Ins.room(c, Sa.Len(us), Ad.Lim.at{U32.to_nat(U32.from_nat(mm))}, Ce.Hp.is_local(hp)) == True{} : Bool} -> En.Code(Nt.Ins.run(p, c, us, Nt.State{m0, gs, pages, max, oks}, fs), p, fx, o, n, z, bs, callers, cs, Nil{}, ls2, U32.from_nat(mm), gl, mem, h2, l2, pages, oks, Em.Ins.code(c, U32.from_nat(Sa.Len(us)), Em.At{U32.from_nat(mm), hp}, me))) ->
  En.Code(Nt.Ins.run(p, c, us, Nt.State{m0, gs, pages, max, oks}, fs), p, fx, o, n, z, bs, callers, cs, Nil{}, ls, U32.from_nat(mm), gl, mem, h, l, pages, oks, Bo.Inner(Em.Seen{U32.from_nat(mm), b}, U32.from_nat(Sa.Len(us)), c, me)):
  match b:
    case False{}:
      sim(Em.Hp.global{}, ls, h, l, Ld.live(fx, n, gl, mem, m0, gs, pages, max, oks, Em.Hp.global{}, us, ls, U32.from_nat(mm), gb, a, Ir.regs.any(gs, gl, Nil{}, ls, n, Ld.glob.regs(fx, n, gl, mem, m0, gs, pages, max, oks, gb)), (shape.few(mm, us, f, hn), (tmp.in(U32.from_nat(mm), ls, r), r))),
        Lc.room(c, Sa.Len(us), 0n, False{}, U32.to_nat(U32.from_nat(mm)), False{}, last.few(c, mm, us, hm, f), (%Equal.sym(Bool, Lc.Cells(c, False{}), False{}, eb) : {Lc.Imp(_, False{}) == True{} : Bool}; {==} : {Lc.Imp(Lc.Cells(c, False{}), False{}) == True{} : Bool})))
    case True{}:
      loaded(me, bs, c, us, ls, mm, p, z, fx, o, n, callers, cs, gl, mem, h, l, m0, gs, pages, max, oks, fs, hm, f, sim,
        Ld.load(fx, o, n, z, bs, callers, cs, Nil{}, ls, U32.from_nat(mm), gl, mem, h, l, us, m0, gs, pages, max, oks, Em.Hp.local{U32.from_nat(1n+mm), 0}, Nil{}, Em.Ins.code(c, U32.from_nat(Sa.Len(us)), Em.At{U32.from_nat(mm), Em.Hp.local{U32.from_nat(1n+mm), 0}}, me), a, (shape.few(mm, us, f, hn), (tmp.in(U32.from_nat(mm), ls, r), hp.at(mm, ls, f, r))), gb))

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
      Sigma<&2, &2, Nt.Ins, c => K.P2({Nt.Fun.find(fs, f) == Some{Nt.Fun{f, k, c}} : Maybe<&2, Nt.Fun>}, K.P2({Bo.IsLoop(f, k, c) == True{} : Bool}, K.P2({N.fits(Nms.n32(), d) == True{} : Bool}, K.P2({List.drop(&2, Ex.Wasm.Label, bs, d) == [Lab(f, k, c, n)] : En.Labels()}, {t == U32.from_nat(Lc.Last(c, k, 0n)) : U32}))))>

# what the code c does with the words us, wherever its jumps go
def Sim(+c: Nt.Ins, +us: Sa.Wds(), +p: Nat, +z: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +callers: Do.Frames(), +cs: Do.Asks(), +gl: Pc.Values(), +mem: Ms.Two, +m0: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>) -> Kind(&1):
  @+me: Em.Self -> @+bs: En.Labels() -> @+tl: En.Blocks(bs) -> @+hp: Em.Hp -> @+ls: Pc.Values() -> @+t: U32 -> @+h: U32 -> @+l: U32 -> @+rd: Again(me, fs, n, bs, t) -> @+lv: Li.Live(fx, n, hp, us, ls, t, gl, mem, m0, gs, pages, max) -> @+rm: {Cd.Ins.room(c, Sa.Len(us), Ad.Lim.at{U32.to_nat(t)}, Ce.Hp.is_local(hp)) == True{} : Bool} ->
    En.Code(Nt.Ins.run(p, c, us, Nt.State{m0, gs, pages, max, oks}, fs), p, fx, o, n, z, bs, callers, cs, Nil{}, ls, t, gl, mem, h, l, pages, oks, Em.Ins.code(c, U32.from_nat(Sa.Len(us)), Em.At{t, hp}, me))

# its locals are few
def fits.last(+c: Nt.Ins, +k: Nat, +fz: {N.fits(Nms.n32(), Nat.add(Cd.Ins.binds(c), 2n+k)) == True{} : Bool}) -> {N.fits(Nms.n32(), 2n+Lc.Last(c, k, 0n)) == True{} : Bool}:
  +x = Nat.add(Cd.Ins.binds(c), k)
  N.fits.le(Nms.n32(), 2n+Lc.Last(c, k, 0n), 2n+x, Lc.last.le(c, k, 0n, x, K.le.refl(x), K.le.of_zero(x)), (%Bo.two(Cd.Ins.binds(c), k) : {N.fits(Nms.n32(), _) == True{} : Bool}; fz : {N.fits(Nms.n32(), 2n+x) == True{} : Bool}))

def seen.is(+c: Nt.Ins, +k: Nat, +fz: {N.fits(Nms.n32(), Nat.add(Cd.Ins.binds(c), 2n+k)) == True{} : Bool}) -> {Em.Ins.seen(c, U32.from_nat(k), Em.Seen{0, False{}}) == Em.Seen{U32.from_nat(Lc.Last(c, k, 0n)), Lc.Cells(c, False{})} : Em.Seen}:
  +x = Nat.add(Cd.Ins.binds(c), k)
  Lc.count(c, k, 0n, False{}, x, K.le.refl(x), K.le.of_zero(x), N.fits.part(2n, Nms.n32(), x, (%Bo.two(Cd.Ins.binds(c), k) : {N.fits(Nms.n32(), _) == True{} : Bool}; fz : {N.fits(Nms.n32(), 2n+x) == True{} : Bool})))

# one round: the words are in the first locals
def whole(+me: Em.Self, +bs: En.Labels(), +tl: En.Blocks(bs), +ls: Pc.Values(), +h: U32, +l: U32, +c: Nt.Ins, +us: Sa.Wds(), +p: Nat, +z: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +callers: Do.Frames(), +cs: Do.Asks(), +gl: Pc.Values(), +mem: Ms.Two, +m0: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>, +rd: Again(me, fs, n, bs, U32.from_nat(Lc.Last(c, Sa.Len(us), 0n))), +a: Sa.Locs(us, ls, n), +fz: {N.fits(Nms.n32(), Nat.add(Cd.Ins.binds(c), 2n+Sa.Len(us))) == True{} : Bool}, +r: {Nat.is_lt(1n+U32.to_nat(U32.from_nat(Lc.Last(c, Sa.Len(us), 0n))), Sa.LenV(ls)) == True{} : Bool}, +gb: Do.Glob(fx, n, gl, mem, Nt.State{m0, gs, pages, max, oks}), sim: Sim(c, us, p, z, fx, o, n, callers, cs, gl, mem, m0, gs, pages, max, oks, fs)) ->
  En.Code(Nt.Ins.run(p, c, us, Nt.State{m0, gs, pages, max, oks}, fs), p, fx, o, n, z, bs, callers, cs, Nil{}, ls, U32.from_nat(Lc.Last(c, Sa.Len(us), 0n)), gl, mem, h, l, pages, oks, Own(c, Sa.Len(us), me)):
  +mm = Lc.Last(c, Sa.Len(us), 0n)
  %Equal.sym(Em.Seen, Em.Ins.seen(c, U32.from_nat(Sa.Len(us)), Em.Seen{0, False{}}), Em.Seen{U32.from_nat(mm), Lc.Cells(c, False{})}, seen.is(c, Sa.Len(us), fz)) : En.Code(Nt.Ins.run(p, c, us, Nt.State{m0, gs, pages, max, oks}, fs), p, fx, o, n, z, bs, callers, cs, Nil{}, ls, U32.from_nat(mm), gl, mem, h, l, pages, oks, Bo.Inner(_, U32.from_nat(Sa.Len(us)), c, me))
  body(Lc.Cells(c, False{}), me, bs, c, us, ls, mm, p, z, fx, o, n, callers, cs, gl, mem, h, l, m0, gs, pages, max, oks, fs, a, fits.last(c, Sa.Len(us), fz), Lc.last.n(c, Sa.Len(us), 0n), r, gb, {==}, {==}, hp => ls2 => h2 => l2 => lv => rm => sim(me, bs, tl, hp, ls2, U32.from_nat(mm), h2, l2, rd, lv, rm))

def one.more(+x: Nat) -> {Nat.add(x, 1n) == 1n+x : Nat}:
  %Equal.sym(Nat, Nat.add(x, 1n), Nat.add(1n, x), K.add.comm(x, 1n)) : {_ == 1n+x : Nat}
  {==}

# b: whether the function is a loop
def start.if(b: Bool, +f: Nt.Fn, +ls: Pc.Values(), +c: Nt.Ins, +us: Sa.Wds(), +eb: {Bo.IsLoop(f, Sa.Len(us), c) == b : Bool}, +p: Nat, +z: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +callers: Do.Frames(), +cs: Do.Asks(), +gl: Pc.Values(), +mem: Ms.Two, +m0: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>, +ef: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, Sa.Len(us), c}} : Maybe<&2, Nt.Fun>}, +a: Sa.Locs(us, ls, n), +fz: {N.fits(Nms.n32(), Nat.add(Cd.Ins.binds(c), 2n+Sa.Len(us))) == True{} : Bool}, +r: {Nat.is_lt(1n+U32.to_nat(U32.from_nat(Lc.Last(c, Sa.Len(us), 0n))), Sa.LenV(ls)) == True{} : Bool}, +gb: Do.Glob(fx, n, gl, mem, Nt.State{m0, gs, pages, max, oks}), sim: Sim(c, us, p, z, fx, o, n, callers, cs, gl, mem, m0, gs, pages, max, oks, fs)) ->
  Do.Does(Nt.Ins.run(p, c, us, Nt.State{m0, gs, pages, max, oks}, fs), p, fx, S.At(S.Env.top(callers, cs), C.As.code(Lo.Low.code(Bo.Wrap(b, Own(c, Sa.Len(us), Bo.Me(b, f, Sa.Len(us)))), n), Nil{}), Nil{}, Fg.put(ls, U32.from_nat(Lc.Last(c, Sa.Len(us), 0n)), Ps.Value(0, 0)), Ms.St(o, gl, pages, mem, oks)), Co.Cost(Lo.Low.code(Bo.Wrap(b, Own(c, Sa.Len(us), Bo.Me(b, f, Sa.Len(us)))), n), z), o, n, callers, cs):
  match b:
    case False{}:
      whole(Em.Self.none{}, Nil{}, Unit{}, ls, 0, 0, c, us, p, z, fx, o, n, callers, cs, gl, mem, m0, gs, pages, max, oks, fs, Unit{}, a, fz, r, gb, sim)
    case True{}:
      +me = {Em.Self.loop{f, Sa.Len(us), 0n} : Em.Self}
      +xs = Own(c, Sa.Len(us), me)
      +bs = {[Lab(f, Sa.Len(us), c, n)] : En.Labels()}
      +t = U32.from_nat(Lc.Last(c, Sa.Len(us), 0n))
      %Equal.sym(Nat, Nat.add(Mo.Cost(xs, n, z), 1n), 1n+Mo.Cost(xs, n, z), one.more(Mo.Cost(xs, n, z))) :
        Do.Does(Nt.Ins.run(p, c, us, Nt.State{m0, gs, pages, max, oks}, fs), p, fx, S.At(S.Env.top(callers, cs), C.As.code(Lo.Low.code([Em.Instr.loop{xs}], n), Nil{}), Nil{}, Fg.put(ls, t, Ps.Value(0, 0)), Ms.St(o, gl, pages, mem, oks)), 1n+_, o, n, callers, cs)
      Do.step(Nt.Ins.run(p, c, us, Nt.State{m0, gs, pages, max, oks}, fs), p, fx, S.At(S.Env.top(callers, cs), C.As.code(Lo.Low.code([Em.Instr.loop{xs}], n), Nil{}), Nil{}, Fg.put(ls, t, Ps.Value(0, 0)), Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, xs, Nil{}, Nil{}, ls, t, 0, 0, Ms.St(o, gl, pages, mem, oks)), 2n+Mo.Cost(xs, n, z), 1n+Mo.Cost(xs, n, z), o, n, callers, cs,
        R.one(fx, S.At(S.Env.top(callers, cs), C.As.code(Lo.Low.code([Em.Instr.loop{xs}], n), Nil{}), Nil{}, Fg.put(ls, t, Ps.Value(0, 0)), Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, xs, Nil{}, Nil{}, ls, t, 0, 0, Ms.St(o, gl, pages, mem, oks)), 1n+Mo.Cost(xs, n, z), S.loop(fx, C.As.code(Lo.Low.code(xs, n), Nil{}), Fg.put(ls, t, Ps.Value(0, 0)), Ms.St(o, gl, pages, mem, oks), callers, cs)),
        whole(me, bs, ((0n, (Some{C.As.code(Lo.Low.code(xs, n), Nil{})}, (0n, {==}))), Unit{}), ls, 0, 0, c, us, p, z, fx, o, n, callers, cs, gl, mem, m0, gs, pages, max, oks, fs, (c, (ef, (eb, ({==}, ({==}, {==}))))), a, fz, r, gb, sim))

# the function f of the code c, with the words us
def start(+f: Nt.Fn, +xs: Pc.Els(), +c: Nt.Ins, +us: Sa.Wds(), +p: Nat, +z: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +callers: Do.Frames(), +cs: Do.Asks(), +gl: Pc.Values(), +mem: Ms.Two, +m0: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>, +ef: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, Sa.Len(us), c}} : Maybe<&2, Nt.Fun>}, +row: Ie.Row(n, us, xs), +gb: Do.Glob(fx, n, gl, mem, Nt.State{m0, gs, pages, max, oks}), +fz: {N.fits(Nms.n32(), Nat.add(Cd.Ins.binds(c), 2n+Sa.Len(us))) == True{} : Bool}, sim: Sim(c, us, p, z, fx, o, n, callers, cs, gl, mem, m0, gs, pages, max, oks, fs)) ->
  Do.Does(Nt.Ins.run(p, c, us, Nt.State{m0, gs, pages, max, oks}, fs), p, fx, S.At(S.Env.top(callers, cs), C.As.code(Lo.Low.code(Bo.Body.xs(Em.Fun.put(Nt.Fun{f, Sa.Len(us), c})), n), Nil{}), Nil{}, Ca.Locals(Ie.Values(xs), F.Locals.types(Wl.Body.ls(Em.Fun.put(Nt.Fun{f, Sa.Len(us), c})))), Ms.St(o, gl, pages, mem, oks)), Co.Cost(Lo.Low.code(Bo.Body.xs(Em.Fun.put(Nt.Fun{f, Sa.Len(us), c})), n), z), o, n, callers, cs):
  +mm = Lc.Last(c, Sa.Len(us), 0n)
  +b = Bo.IsLoop(f, Sa.Len(us), c)
  +fm = fits.last(c, Sa.Len(us), fz)
  +hn = Lc.last.n(c, Sa.Len(us), 0n)
  +ls = {List.append(&2, Sx.Wasm.Value, Ie.Values(xs), Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us))))))) : Pc.Values()}
  %Equal.sym(Em.Body, Em.Fun.put(Nt.Fun{f, Sa.Len(us), c}), Bo.Shape(b, Em.Ins.seen(c, U32.from_nat(Sa.Len(us)), Em.Seen{0, False{}}), f, Sa.Len(us), U32.from_nat(Sa.Len(us)), c), Bo.shape(f, Sa.Len(us), c)) :
    Do.Does(Nt.Ins.run(p, c, us, Nt.State{m0, gs, pages, max, oks}, fs), p, fx, S.At(S.Env.top(callers, cs), C.As.code(Lo.Low.code(Bo.Body.xs(_), n), Nil{}), Nil{}, Ca.Locals(Ie.Values(xs), F.Locals.types(Wl.Body.ls(_))), Ms.St(o, gl, pages, mem, oks)), Co.Cost(Lo.Low.code(Bo.Body.xs(_), n), z), o, n, callers, cs)
  %Equal.sym(Pc.Values(), Ca.Locals(Ie.Values(xs), F.Locals.types(Some{U32.add(2, U32.sub(Bo.Seen.locals(Em.Ins.seen(c, U32.from_nat(Sa.Len(us)), Em.Seen{0, False{}})), U32.from_nat(Sa.Len(us))))})), List.append(&2, Sx.Wasm.Value, Ie.Values(xs), Zeros(U32.to_nat(U32.add(2, U32.sub(Bo.Seen.locals(Em.Ins.seen(c, U32.from_nat(Sa.Len(us)), Em.Seen{0, False{}})), U32.from_nat(Sa.Len(us))))))), locals(Ie.Values(xs), U32.add(2, U32.sub(Bo.Seen.locals(Em.Ins.seen(c, U32.from_nat(Sa.Len(us)), Em.Seen{0, False{}})), U32.from_nat(Sa.Len(us)))))) :
    Do.Does(Nt.Ins.run(p, c, us, Nt.State{m0, gs, pages, max, oks}, fs), p, fx, S.At(S.Env.top(callers, cs), C.As.code(Lo.Low.code(Bo.Wrap(b, Own(c, Sa.Len(us), Bo.Me(b, f, Sa.Len(us)))), n), Nil{}), Nil{}, _, Ms.St(o, gl, pages, mem, oks)), Co.Cost(Lo.Low.code(Bo.Wrap(b, Own(c, Sa.Len(us), Bo.Me(b, f, Sa.Len(us)))), n), z), o, n, callers, cs)
  %Equal.sym(Em.Seen, Em.Ins.seen(c, U32.from_nat(Sa.Len(us)), Em.Seen{0, False{}}), Em.Seen{U32.from_nat(mm), Lc.Cells(c, False{})}, seen.is(c, Sa.Len(us), fz)) :
    Do.Does(Nt.Ins.run(p, c, us, Nt.State{m0, gs, pages, max, oks}, fs), p, fx, S.At(S.Env.top(callers, cs), C.As.code(Lo.Low.code(Bo.Wrap(b, Own(c, Sa.Len(us), Bo.Me(b, f, Sa.Len(us)))), n), Nil{}), Nil{}, List.append(&2, Sx.Wasm.Value, Ie.Values(xs), Zeros(U32.to_nat(U32.add(2, U32.sub(Bo.Seen.locals(_), U32.from_nat(Sa.Len(us))))))), Ms.St(o, gl, pages, mem, oks)), Co.Cost(Lo.Low.code(Bo.Wrap(b, Own(c, Sa.Len(us), Bo.Me(b, f, Sa.Len(us)))), n), z), o, n, callers, cs)
  %same(mm, us, xs, n, row, fm, hn) :
    Do.Does(Nt.Ins.run(p, c, us, Nt.State{m0, gs, pages, max, oks}, fs), p, fx, S.At(S.Env.top(callers, cs), C.As.code(Lo.Low.code(Bo.Wrap(b, Own(c, Sa.Len(us), Bo.Me(b, f, Sa.Len(us)))), n), Nil{}), Nil{}, _, Ms.St(o, gl, pages, mem, oks)), Co.Cost(Lo.Low.code(Bo.Wrap(b, Own(c, Sa.Len(us), Bo.Me(b, f, Sa.Len(us)))), n), z), o, n, callers, cs)
  start.if(b, f, ls, c, us, {==}, p, z, fx, o, n, callers, cs, gl, mem, m0, gs, pages, max, oks, fs, ef, Ie.row.locs(us, xs, Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us)))))), n, row), fz, room.two(mm, us, xs, n, row, fm, hn), gb, sim)
