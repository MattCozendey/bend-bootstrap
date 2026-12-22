# Link: the start of a function
# =============================
#
# start: a call finds the code of a function, with its words in the first locals.

import Base
import ../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../Wasm/shared/shared/memory.bend as Mm
import ../../../Wasm/shared/exec.bend as Ex
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/index.bend as I
import ../../shared/wasm/code.bend as C
import ../../shared/wasm/cost.bend as Co
import ../../shared/wasm/step.bend as S
import ../../shared/wasm/memstep.bend as Ms
import ../../shared/wasm/calls.bend as Ca
import ../../shared/wasm/func.bend as F
import ../../shared/wasm/frag.bend as Fg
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
  Equal.trans(Pc.Values(), Fg.put(ls, t, Ps.Value(0, 0)), List.set(&2, Sx.Wasm.Value, ls, U32.to_nat(t), Ps.Value(0, 0)), ls, Fg.put.set(ls, t, Ps.Value(0, 0)), I.set.same(Sx.Wasm.Value, ls, U32.to_nat(t), Ps.Value(0, 0), h))

# The state of the caller
# -----------------------
#
# mm: how many locals the code has on its longest way; its local for a word is the next one,
# and the one after that is for the register hp.

def few.fits(+mm: Nat, +f: {N.fits(32n, 2n+mm) == True{} : Bool}) -> {N.fits(32n, mm) == True{} : Bool}:
  N.fits.part(2n, 32n, mm, f)

def many(+mm: Nat, +us: Sa.Wds(), +xs: Pc.Els(), -n: Nu.Nums, +row: Ie.Row(n, us, xs), +f: {N.fits(32n, 2n+mm) == True{} : Bool}, +hn: {Nat.is_le(Sa.Len(us), mm) == True{} : Bool}) -> {Sa.LenV(List.append(&2, Sx.Wasm.Value, Ie.Values(xs), Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us)))))))) == 2n+mm : Nat}:
  Equal.trans(Nat, Sa.LenV(List.append(&2, Sx.Wasm.Value, Ie.Values(xs), Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us)))))))), Nat.add(Sa.Len(us), U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us)))))), 2n+mm, len(Ie.Values(xs), U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us))))), Sa.Len(us), Ie.row.len(us, xs, n, row)), Bo.declared(mm, Sa.Len(us), hn, f))

def ready(+mm: Nat, +us: Sa.Wds(), +xs: Pc.Els(), -n: Nu.Nums, +row: Ie.Row(n, us, xs), +f: {N.fits(32n, 2n+mm) == True{} : Bool}, +hn: {Nat.is_le(Sa.Len(us), mm) == True{} : Bool}) -> Fg.InLocals(U32.from_nat(mm), List.append(&2, Sx.Wasm.Value, Ie.Values(xs), Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us)))))))):
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(mm)), mm, I.to.from(mm, few.fits(mm, f))) : {Nat.is_lt(_, Sa.LenV(List.append(&2, Sx.Wasm.Value, Ie.Values(xs), Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us))))))))) == True{} : Bool}
  %Equal.sym(Nat, Sa.LenV(List.append(&2, Sx.Wasm.Value, Ie.Values(xs), Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us)))))))), 2n+mm, many(mm, us, xs, n, row, f, hn)) : {Nat.is_lt(mm, _) == True{} : Bool}
  K.le.lt(mm, 2n+mm, K.le.succ(mm, mm, K.le.refl(mm)))

def same(+mm: Nat, +us: Sa.Wds(), +xs: Pc.Els(), -n: Nu.Nums, +row: Ie.Row(n, us, xs), +f: {N.fits(32n, 2n+mm) == True{} : Bool}, +hn: {Nat.is_le(Sa.Len(us), mm) == True{} : Bool}) -> {Fg.put(List.append(&2, Sx.Wasm.Value, Ie.Values(xs), Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us))))))), U32.from_nat(mm), Ps.Value(0, 0)) == List.append(&2, Sx.Wasm.Value, Ie.Values(xs), Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us))))))) : Pc.Values()}:
  tmp(List.append(&2, Sx.Wasm.Value, Ie.Values(xs), Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us))))))), U32.from_nat(mm), (%Equal.sym(Nat, U32.to_nat(U32.from_nat(mm)), mm, I.to.from(mm, few.fits(mm, f))) : {List.get(&2, Sx.Wasm.Value, List.append(&2, Sx.Wasm.Value, Ie.Values(xs), Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us))))))), _) == Some{Ps.Value(0, 0)} : Maybe<&2, Sx.Wasm.Value>};
    zero.at(Ie.Values(xs), U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us))))), Sa.Len(us), mm, Ie.row.len(us, xs, n, row), hn, (%Equal.sym(Nat, Nat.add(Sa.Len(us), U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us)))))), 2n+mm, Bo.declared(mm, Sa.Len(us), hn, f)) : {Nat.is_lt(mm, _) == True{} : Bool}; K.le.lt(mm, 2n+mm, K.le.succ(mm, mm, K.le.refl(mm))) : {Nat.is_lt(mm, Nat.add(Sa.Len(us), U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us))))))) == True{} : Bool}))
    : {List.get(&2, Sx.Wasm.Value, List.append(&2, Sx.Wasm.Value, Ie.Values(xs), Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us))))))), U32.to_nat(U32.from_nat(mm))) == Some{Ps.Value(0, 0)} : Maybe<&2, Sx.Wasm.Value>}))

def shape.few(+mm: Nat, +us: Sa.Wds(), +xs: Pc.Els(), -n: Nu.Nums, +row: Ie.Row(n, us, xs), +f: {N.fits(32n, 2n+mm) == True{} : Bool}, +hn: {Nat.is_le(Sa.Len(us), mm) == True{} : Bool}) -> {Nat.is_le(Sa.Len(us), U32.to_nat(U32.from_nat(mm))) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(mm)), mm, I.to.from(mm, few.fits(mm, f))) : {Nat.is_le(Sa.Len(us), _) == True{} : Bool}
  hn

def hp.at(+mm: Nat, +us: Sa.Wds(), +xs: Pc.Els(), -n: Nu.Nums, +row: Ie.Row(n, us, xs), +f: {N.fits(32n, 2n+mm) == True{} : Bool}, +hn: {Nat.is_le(Sa.Len(us), mm) == True{} : Bool}) -> Li.HpAt(Em.Hp.local{U32.from_nat(1n+mm), 0}, U32.from_nat(mm), List.append(&2, Sx.Wasm.Value, Ie.Values(xs), Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us)))))))):
  +e = {I.to.from(1n+mm, N.fits.part(1n, 32n, 1n+mm, f)) : {U32.to_nat(U32.from_nat(1n+mm)) == 1n+mm : Nat}}
  ((%Equal.sym(Nat, U32.to_nat(U32.from_nat(mm)), mm, I.to.from(mm, few.fits(mm, f))) : {U32.to_nat(U32.from_nat(1n+mm)) == 1n+_ : Nat}; e : {U32.to_nat(U32.from_nat(1n+mm)) == 1n+U32.to_nat(U32.from_nat(mm)) : Nat}),
   (%Equal.sym(Nat, U32.to_nat(U32.from_nat(1n+mm)), 1n+mm, e) : {Nat.is_lt(_, Sa.LenV(List.append(&2, Sx.Wasm.Value, Ie.Values(xs), Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us))))))))) == True{} : Bool};
    %Equal.sym(Nat, Sa.LenV(List.append(&2, Sx.Wasm.Value, Ie.Values(xs), Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us)))))))), 2n+mm, many(mm, us, xs, n, row, f, hn)) : {Nat.is_lt(1n+mm, _) == True{} : Bool};
    K.le.lt(1n+mm, 2n+mm, K.le.refl(2n+mm))
    : {Nat.is_lt(U32.to_nat(U32.from_nat(1n+mm)), Sa.LenV(List.append(&2, Sx.Wasm.Value, Ie.Values(xs), Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us))))))))) == True{} : Bool}))

def last.few(+c: Nt.Ins, +mm: Nat, +us: Sa.Wds(), +hm: {Lc.Last(c, Sa.Len(us), 0n) == mm : Nat}, +f: {N.fits(32n, 2n+mm) == True{} : Bool}) -> {Nat.is_le(Lc.Last(c, Sa.Len(us), 0n), U32.to_nat(U32.from_nat(mm))) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(mm)), mm, I.to.from(mm, few.fits(mm, f))) : {Nat.is_le(Lc.Last(c, Sa.Len(us), 0n), _) == True{} : Bool}
  %Equal.sym(Nat, Lc.Last(c, Sa.Len(us), 0n), mm, hm) : {Nat.is_le(_, mm) == True{} : Bool}
  K.le.refl(mm)

def loaded(+c: Nt.Ins, +us: Sa.Wds(), +xs: Pc.Els(), +mm: Nat, +p: Nat, +z: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +callers: Do.Frames(), +cs: Do.Asks(), +gl: Pc.Values(), +mem: Mm.Wasm.Bytes, +m0: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>, +hm: {Lc.Last(c, Sa.Len(us), 0n) == mm : Nat}, +f: {N.fits(32n, 2n+mm) == True{} : Bool}, sim: @+hp: Em.Hp -> @+ls: Pc.Values() -> @+t: U32 -> @+h: U32 -> @+l: U32 -> @lv: Li.Live(fx, n, hp, us, ls, t, gl, mem, m0, gs, pages, max) -> @rm: {Cd.Ins.room(c, Sa.Len(us), Ad.Lim.at{U32.to_nat(t)}, Ce.Hp.is_local(hp)) == True{} : Bool} -> En.Code(Nt.Ins.run(p, c, us, Nt.State{m0, gs, pages, max, oks}, fs), p, fx, o, n, z, Nil{}, callers, cs, Nil{}, ls, t, gl, mem, h, l, pages, oks, Em.Ins.put(c, U32.from_nat(Sa.Len(us)), Em.At{t, hp})),
  q: Ld.Loaded(fx, o, n, z, Nil{}, callers, cs, Nil{}, List.append(&2, Sx.Wasm.Value, Ie.Values(xs), Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us))))))), U32.from_nat(mm), gl, mem, 0, 0, us, m0, gs, pages, max, oks, Em.Hp.local{U32.from_nat(1n+mm), 0}, Nil{}, Em.Ins.put(c, U32.from_nat(Sa.Len(us)), Em.At{U32.from_nat(mm), Em.Hp.local{U32.from_nat(1n+mm), 0}}))) -> Do.Does(Nt.Ins.run(p, c, us, Nt.State{m0, gs, pages, max, oks}, fs), p, fx, Mo.Pos(S.Env{Nil{}, 1n, callers, cs}, n, Em.Hp.load(Em.Hp.local{U32.from_nat(1n+mm), 0}, Em.Ins.put(c, U32.from_nat(Sa.Len(us)), Em.At{U32.from_nat(mm), Em.Hp.local{U32.from_nat(1n+mm), 0}})), Nil{}, Nil{}, List.append(&2, Sx.Wasm.Value, Ie.Values(xs), Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us))))))), U32.from_nat(mm), 0, 0, Ms.St(o, gl, pages, mem, oks)), Mo.Cost(Em.Hp.load(Em.Hp.local{U32.from_nat(1n+mm), 0}, Em.Ins.put(c, U32.from_nat(Sa.Len(us)), Em.At{U32.from_nat(mm), Em.Hp.local{U32.from_nat(1n+mm), 0}})), n, z), o, n, callers, cs):
  (+ls2, q1) = q
  (+h2, q2) = q1
  (+l2, q3) = q2
  (lv2, to) = q3
  Do.step(Nt.Ins.run(p, c, us, Nt.State{m0, gs, pages, max, oks}, fs), p, fx, Mo.Pos(S.Env{Nil{}, 1n, callers, cs}, n, Em.Hp.load(Em.Hp.local{U32.from_nat(1n+mm), 0}, Em.Ins.put(c, U32.from_nat(Sa.Len(us)), Em.At{U32.from_nat(mm), Em.Hp.local{U32.from_nat(1n+mm), 0}})), Nil{}, Nil{}, List.append(&2, Sx.Wasm.Value, Ie.Values(xs), Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us))))))), U32.from_nat(mm), 0, 0, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{Nil{}, 1n, callers, cs}, n, Em.Ins.put(c, U32.from_nat(Sa.Len(us)), Em.At{U32.from_nat(mm), Em.Hp.local{U32.from_nat(1n+mm), 0}}), Nil{}, Nil{}, ls2, U32.from_nat(mm), h2, l2, Ms.St(o, gl, pages, mem, oks)), Mo.Cost(Em.Hp.load(Em.Hp.local{U32.from_nat(1n+mm), 0}, Em.Ins.put(c, U32.from_nat(Sa.Len(us)), Em.At{U32.from_nat(mm), Em.Hp.local{U32.from_nat(1n+mm), 0}})), n, z), Mo.Cost(Em.Ins.put(c, U32.from_nat(Sa.Len(us)), Em.At{U32.from_nat(mm), Em.Hp.local{U32.from_nat(1n+mm), 0}}), n, z), o, n, callers, cs, to,
    sim(Em.Hp.local{U32.from_nat(1n+mm), 0}, ls2, U32.from_nat(mm), h2, l2, lv2, Lc.room(c, Sa.Len(us), 0n, False{}, U32.to_nat(U32.from_nat(mm)), True{}, last.few(c, mm, us, hm, f), Bo.imp.true(Lc.Cells(c, False{})))))

# The code
# --------

# b: whether the code makes cells; then the register hp gets in its local first
def start.if(b: Bool, +c: Nt.Ins, +us: Sa.Wds(), +xs: Pc.Els(), +ty: U32, +mm: Nat, +p: Nat, +z: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +callers: Do.Frames(), +cs: Do.Asks(), +gl: Pc.Values(), +mem: Mm.Wasm.Bytes, +m0: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>, +row: Ie.Row(n, us, xs), +f: {N.fits(32n, 2n+mm) == True{} : Bool}, +hn: {Nat.is_le(Sa.Len(us), mm) == True{} : Bool}, +gb: Do.Glob(fx, n, gl, mem, Nt.State{m0, gs, pages, max, oks}), +eb: {Lc.Cells(c, False{}) == b : Bool}, +hm: {Lc.Last(c, Sa.Len(us), 0n) == mm : Nat}, sim: @+hp: Em.Hp -> @+ls: Pc.Values() -> @+t: U32 -> @+h: U32 -> @+l: U32 -> @lv: Li.Live(fx, n, hp, us, ls, t, gl, mem, m0, gs, pages, max) -> @rm: {Cd.Ins.room(c, Sa.Len(us), Ad.Lim.at{U32.to_nat(t)}, Ce.Hp.is_local(hp)) == True{} : Bool} -> En.Code(Nt.Ins.run(p, c, us, Nt.State{m0, gs, pages, max, oks}, fs), p, fx, o, n, z, Nil{}, callers, cs, Nil{}, ls, t, gl, mem, h, l, pages, oks, Em.Ins.put(c, U32.from_nat(Sa.Len(us)), Em.At{t, hp}))) -> Do.Does(Nt.Ins.run(p, c, us, Nt.State{m0, gs, pages, max, oks}, fs), p, fx, S.At(S.Env.top(callers, cs), C.As.code(Lo.Low.code(Bo.Body.xs(Em.Fun.body(Em.Seen{U32.from_nat(mm), b}, ty, U32.from_nat(Sa.Len(us)), c)), n), Nil{}), Nil{}, Ca.Locals(Ie.Values(xs), F.Locals.types(Wl.Body.ls(Em.Fun.body(Em.Seen{U32.from_nat(mm), b}, ty, U32.from_nat(Sa.Len(us)), c)))), Ms.St(o, gl, pages, mem, oks)), Co.Cost(Lo.Low.code(Bo.Body.xs(Em.Fun.body(Em.Seen{U32.from_nat(mm), b}, ty, U32.from_nat(Sa.Len(us)), c)), n), z), o, n, callers, cs):
  match b:
    case False{}:
      %Equal.sym(Pc.Values(), Ca.Locals(Ie.Values(xs), F.Locals.types(Some{U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us))))})), List.append(&2, Sx.Wasm.Value, Ie.Values(xs), Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us))))))), locals(Ie.Values(xs), U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us)))))) : Do.Does(Nt.Ins.run(p, c, us, Nt.State{m0, gs, pages, max, oks}, fs), p, fx, S.At(S.Env.top(callers, cs), C.As.code(Lo.Low.code(Em.Ins.put(c, U32.from_nat(Sa.Len(us)), Em.At{U32.from_nat(mm), Em.Hp.global{}}), n), Nil{}), Nil{}, _, Ms.St(o, gl, pages, mem, oks)), Co.Cost(Lo.Low.code(Em.Ins.put(c, U32.from_nat(Sa.Len(us)), Em.At{U32.from_nat(mm), Em.Hp.global{}}), n), z), o, n, callers, cs)
      %same(mm, us, xs, n, row, f, hn) : Do.Does(Nt.Ins.run(p, c, us, Nt.State{m0, gs, pages, max, oks}, fs), p, fx, S.At(S.Env.top(callers, cs), C.As.code(Lo.Low.code(Em.Ins.put(c, U32.from_nat(Sa.Len(us)), Em.At{U32.from_nat(mm), Em.Hp.global{}}), n), Nil{}), Nil{}, _, Ms.St(o, gl, pages, mem, oks)), Co.Cost(Lo.Low.code(Em.Ins.put(c, U32.from_nat(Sa.Len(us)), Em.At{U32.from_nat(mm), Em.Hp.global{}}), n), z), o, n, callers, cs)
      sim(Em.Hp.global{}, List.append(&2, Sx.Wasm.Value, Ie.Values(xs), Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us))))))), U32.from_nat(mm), 0, 0,
        Ld.live(fx, n, gl, mem, m0, gs, pages, max, oks, Em.Hp.global{}, us, List.append(&2, Sx.Wasm.Value, Ie.Values(xs), Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us))))))), U32.from_nat(mm), gb, Ie.row.locs(us, xs, Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us)))))), n, row), Ir.regs.any(gs, gl, Nil{}, List.append(&2, Sx.Wasm.Value, Ie.Values(xs), Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us))))))), n, Ld.glob.regs(fx, n, gl, mem, m0, gs, pages, max, oks, gb)), (shape.few(mm, us, xs, n, row, f, hn), (ready(mm, us, xs, n, row, f, hn), Unit{}))),
        Lc.room(c, Sa.Len(us), 0n, False{}, U32.to_nat(U32.from_nat(mm)), False{}, last.few(c, mm, us, hm, f), (%Equal.sym(Bool, Lc.Cells(c, False{}), False{}, eb) : {Lc.Imp(_, False{}) == True{} : Bool}; {==} : {Lc.Imp(Lc.Cells(c, False{}), False{}) == True{} : Bool})))
    case True{}:
      %Equal.sym(Pc.Values(), Ca.Locals(Ie.Values(xs), F.Locals.types(Some{U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us))))})), List.append(&2, Sx.Wasm.Value, Ie.Values(xs), Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us))))))), locals(Ie.Values(xs), U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us)))))) : Do.Does(Nt.Ins.run(p, c, us, Nt.State{m0, gs, pages, max, oks}, fs), p, fx, S.At(S.Env.top(callers, cs), C.As.code(Lo.Low.code(Em.Hp.load(Em.Hp.local{U32.from_nat(1n+mm), 0}, Em.Ins.put(c, U32.from_nat(Sa.Len(us)), Em.At{U32.from_nat(mm), Em.Hp.local{U32.from_nat(1n+mm), 0}})), n), Nil{}), Nil{}, _, Ms.St(o, gl, pages, mem, oks)), Co.Cost(Lo.Low.code(Em.Hp.load(Em.Hp.local{U32.from_nat(1n+mm), 0}, Em.Ins.put(c, U32.from_nat(Sa.Len(us)), Em.At{U32.from_nat(mm), Em.Hp.local{U32.from_nat(1n+mm), 0}})), n), z), o, n, callers, cs)
      %same(mm, us, xs, n, row, f, hn) : Do.Does(Nt.Ins.run(p, c, us, Nt.State{m0, gs, pages, max, oks}, fs), p, fx, S.At(S.Env.top(callers, cs), C.As.code(Lo.Low.code(Em.Hp.load(Em.Hp.local{U32.from_nat(1n+mm), 0}, Em.Ins.put(c, U32.from_nat(Sa.Len(us)), Em.At{U32.from_nat(mm), Em.Hp.local{U32.from_nat(1n+mm), 0}})), n), Nil{}), Nil{}, _, Ms.St(o, gl, pages, mem, oks)), Co.Cost(Lo.Low.code(Em.Hp.load(Em.Hp.local{U32.from_nat(1n+mm), 0}, Em.Ins.put(c, U32.from_nat(Sa.Len(us)), Em.At{U32.from_nat(mm), Em.Hp.local{U32.from_nat(1n+mm), 0}})), n), z), o, n, callers, cs)
      loaded(c, us, xs, mm, p, z, fx, o, n, callers, cs, gl, mem, m0, gs, pages, max, oks, fs, hm, f, sim,
        Ld.load(fx, o, n, z, Nil{}, callers, cs, Nil{}, List.append(&2, Sx.Wasm.Value, Ie.Values(xs), Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us))))))), U32.from_nat(mm), gl, mem, 0, 0, us, m0, gs, pages, max, oks, Em.Hp.local{U32.from_nat(1n+mm), 0}, Nil{}, Em.Ins.put(c, U32.from_nat(Sa.Len(us)), Em.At{U32.from_nat(mm), Em.Hp.local{U32.from_nat(1n+mm), 0}}), Ie.row.locs(us, xs, Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us)))))), n, row), (shape.few(mm, us, xs, n, row, f, hn), (ready(mm, us, xs, n, row, f, hn), hp.at(mm, us, xs, n, row, f, hn))), gb))

# the function f of the code c, with the words us
def start(+f: Nt.Fn, +c: Nt.Ins, +us: Sa.Wds(), +xs: Pc.Els(), +p: Nat, +z: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +callers: Do.Frames(), +cs: Do.Asks(), +gl: Pc.Values(), +mem: Mm.Wasm.Bytes, +m0: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>, +row: Ie.Row(n, us, xs), +gb: Do.Glob(fx, n, gl, mem, Nt.State{m0, gs, pages, max, oks}), +fz: {N.fits(32n, Nat.add(Cd.Ins.binds(c), 2n+Sa.Len(us))) == True{} : Bool}, sim: @+hp: Em.Hp -> @+ls: Pc.Values() -> @+t: U32 -> @+h: U32 -> @+l: U32 -> @lv: Li.Live(fx, n, hp, us, ls, t, gl, mem, m0, gs, pages, max) -> @rm: {Cd.Ins.room(c, Sa.Len(us), Ad.Lim.at{U32.to_nat(t)}, Ce.Hp.is_local(hp)) == True{} : Bool} -> En.Code(Nt.Ins.run(p, c, us, Nt.State{m0, gs, pages, max, oks}, fs), p, fx, o, n, z, Nil{}, callers, cs, Nil{}, ls, t, gl, mem, h, l, pages, oks, Em.Ins.put(c, U32.from_nat(Sa.Len(us)), Em.At{t, hp}))) ->
  Do.Does(Nt.Ins.run(p, c, us, Nt.State{m0, gs, pages, max, oks}, fs), p, fx, S.At(S.Env.top(callers, cs), C.As.code(Wl.Code(Nt.Fun{f, Sa.Len(us), c}, n), Nil{}), Nil{}, Ca.Locals(Ie.Values(xs), F.Locals.types(Wl.Body.ls(Em.Fun.put(Nt.Fun{f, Sa.Len(us), c})))), Ms.St(o, gl, pages, mem, oks)), Co.Cost(Wl.Code(Nt.Fun{f, Sa.Len(us), c}, n), z), o, n, callers, cs):
  +x = Nat.add(Cd.Ins.binds(c), Sa.Len(us))
  +y = {Nat.add(Cd.Ins.binds(c), 2n+Sa.Len(us)) : Nat}
  +mm = Lc.Last(c, Sa.Len(us), 0n)
  +e2 = {Bo.two(Cd.Ins.binds(c), Sa.Len(us)) : {Nat.add(Cd.Ins.binds(c), 2n+Sa.Len(us)) == 2n+Nat.add(Cd.Ins.binds(c), Sa.Len(us)) : Nat}}
  +ml = {Lc.last.le(c, Sa.Len(us), 0n, x, K.le.refl(x), K.le.of_zero(x)) : {Nat.is_le(Lc.Last(c, Sa.Len(us), 0n), x) == True{} : Bool}}
  +fx2 = {(%e2 : {N.fits(32n, _) == True{} : Bool}; fz : {N.fits(32n, 2n+x) == True{} : Bool}) : {N.fits(32n, 2n+x) == True{} : Bool}}
  +fm = {N.fits.le(32n, 2n+mm, 2n+x, ml, fx2) : {N.fits(32n, 2n+mm) == True{} : Bool}}
  %Equal.sym(Em.Seen, Em.Ins.seen(c, U32.from_nat(Sa.Len(us)), Em.Seen{0, False{}}), Em.Seen{U32.from_nat(mm), Lc.Cells(c, False{})}, Lc.count(c, Sa.Len(us), 0n, False{}, x, K.le.refl(x), K.le.of_zero(x), N.fits.part(2n, 32n, x, fx2))) :
    Do.Does(Nt.Ins.run(p, c, us, Nt.State{m0, gs, pages, max, oks}, fs), p, fx, S.At(S.Env.top(callers, cs), C.As.code(Lo.Low.code(Bo.Body.xs(Em.Fun.body(_, Em.Type.words(Sa.Len(us)), U32.from_nat(Sa.Len(us)), c)), n), Nil{}), Nil{}, Ca.Locals(Ie.Values(xs), F.Locals.types(Wl.Body.ls(Em.Fun.body(_, Em.Type.words(Sa.Len(us)), U32.from_nat(Sa.Len(us)), c)))), Ms.St(o, gl, pages, mem, oks)), Co.Cost(Lo.Low.code(Bo.Body.xs(Em.Fun.body(_, Em.Type.words(Sa.Len(us)), U32.from_nat(Sa.Len(us)), c)), n), z), o, n, callers, cs)
  start.if(Lc.Cells(c, False{}), c, us, xs, Em.Type.words(Sa.Len(us)), mm, p, z, fx, o, n, callers, cs, gl, mem, m0, gs, pages, max, oks, fs, row, fm, Lc.last.n(c, Sa.Len(us), 0n), gb, {==}, {==}, sim)
