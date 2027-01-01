# selection: the memory for one byte more
# =======================================
#
# When the word of the byte is past the end of the memory, Rt.output calls Rt.ensure. It ends
# the turn when the memory can not grow. The steps of the code are stated for any program x:
# Bend would unfold all functions of a known one.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
import ../../Runtime/proofs/gc_mem.bend as M
import ../../Runtime/proofs/gc_ops.bend as O
import ../../Runtime/proofs/gc_write.bend as Wr
import ../../Runtime/proofs/gc_ensure.bend as En
import ../../Runtime/proofs/gc_grow.bend as Gr
import ../../Runtime/proofs/gc_funs.bend as Fu
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./sim_spec.bend as Ss
import ./sim_run.bend as Sr
import ./sim_good.bend as Sg
import ./sim_rstart.bend as Rs
import ./rt_kit.bend as Rk
import ./rt_fields.bend as Rf
import ./turn_bytes.bend as By
import ./done_spec.bend as Ds
import ./done_bytes.bend as Db
import ./done_later.bend as Dl
import ./done_put.bend as P

# Steps of Rt.ensure
# ------------------

# the run r1 of Rt.ensure, which had n steps, is e1; or n was too small
def Grown(+max: Nat, +n: Nat, +r1: Nt.Res, +e1: Nt.Res) -> Data:
  Gc.Alt({r1 == e1 : Nt.Res}, Gc.And({r1 == Nt.Res.more{} : Nt.Res}, Gc.Lt(n, 1n+Gc.Steps(max))))

def Fun.code(d: Nt.Fun) -> Nt.Ins:
  match d:
    case Nt.Fun{_, _, c}:
      c

# with no step it does what it does with one, or it needs more
def zero.of(+max: Nat, +r0: Nt.Res, +i0: Nt.Res, +r1: Nt.Res, +i1: Nt.Res, +e1: Nt.Res, +e0: {r0 == i0 : Nt.Res}, +f: {r1 == i1 : Nt.Res}, m: Gc.Alt({i0 == Nt.Res.more{} : Nt.Res}, {i1 == i0 : Nt.Res}), s: Gc.Runs(0n, max, r1, e1)) -> Grown(max, 0n, r0, e1):
  match m s:
    case Inl{q} _:
      Inr{(Equal.trans(Nt.Res, r0, i0, Nt.Res.more{}, e0, q), {==})}
    case Inr{q} Inl{t}:
      Inl{Equal.trans(Nt.Res, r0, i0, e1, e0, Equal.trans(Nt.Res, i0, i1, e1, Equal.sym(Nt.Res, i1, i0, q), Equal.trans(Nt.Res, i1, r1, e1, Equal.sym(Nt.Res, r1, i1, f), t)))}
    case Inr{q} Inr{Tuple{t, _}}:
      Inr{(Equal.trans(Nt.Res, r0, i0, Nt.Res.more{}, e0, Equal.trans(Nt.Res, i0, i1, Nt.Res.more{}, Equal.sym(Nt.Res, i1, i0, q), Equal.trans(Nt.Res, i1, r1, Nt.Res.more{}, Equal.sym(Nt.Res, r1, i1, f), t))), {==})}

def ensure.code(+n: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +linked: Gc.Funs.in(Rt.Runtime.funs.of(y), fs), +e: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng) ->
  {En.Ensure(n, e, m, r, g, fs) == Nt.Ins.run(n, Fun.code(Rt.Fun.ensure(y)), [Nt.Wd.adr{e}], Hp.State.of(m, r, g), fs) : Nt.Res}:
  Rk.fn.run(n, Nt.Fn.rt{Rt.Rt.ensure()}, 1n, Fun.code(Rt.Fun.ensure(y)), [Nt.Wd.adr{e}], Hp.State.of(m, r, g), fs, Fu.ensure(y, fs, linked), {==})

def runs.up(-p: Nat, -max: Nat, -r1: Nt.Res, -e1: Nt.Res, h: Gc.Runs(p, max, r1, e1)) -> Grown(max, 1n+p, r1, e1):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{Tuple{e, lt}}:
      Inr{(e, lt)}

def ensure.any(n: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +linked: Gc.Funs.in(Rt.Runtime.funs.of(y), fs), +max: Nat, +e: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +e1: Nt.Res, runs: @+p: Nat -> Gc.Runs(p, max, En.Ensure(1n+p, e, m, r, g, fs), e1)) -> Grown(max, n, En.Ensure(n, e, m, r, g, fs), e1):
  match n:
    case 0n:
      +c = Fun.code(Rt.Fun.ensure(y))
      zero.of(max, En.Ensure(0n, e, m, r, g, fs), Nt.Ins.run(0n, c, [Nt.Wd.adr{e}], Hp.State.of(m, r, g), fs), En.Ensure(1n, e, m, r, g, fs), Nt.Ins.run(1n, c, [Nt.Wd.adr{e}], Hp.State.of(m, r, g), fs), e1,
        ensure.code(0n, y, fs, linked, e, m, r, g), ensure.code(1n, y, fs, linked, e, m, r, g), Hp.more(0n, 1n, c, [Nt.Wd.adr{e}], Hp.State.of(m, r, g), fs), runs(0n))
    case 1n+(+p):
      runs.up(p, max, En.Ensure(1n+p, e, m, r, g, fs), e1, runs(p))

# what Rt.ensure does: h, ok and end are the engine, the answer and the end of the memory then
def Grows(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +e: Nat, +fs: List<&2, Nt.Fun>) -> Type:
  Sigma<&1, &1, Hp.Eng, h => Sigma<&1, &1, Bool, ok => Sigma<&1, &1, Nat, end => Sigma<&1, &1,
    Gc.And(Hp.Live(y, q, max, Hp.Regs.ended(r, end), h, new, old), Gc.Alt(Gc.And({ok == True{} : Bool}, Gc.Le(e, end)), Gc.And({ok == False{} : Bool}, {Hp.Lim.is_none(q) == True{} : Bool}))), u =>
      (@+p: Nat -> Gc.Runs(p, max, En.Ensure(1n+p, e, m, r, g, fs), Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end), h)}))>>>>

def ensure.named(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +e: Nat, +fs: List<&2, Nt.Fun>, h:
  &h: Hp.Eng -> &ok: Bool -> &end: Nat -> Gc.And(Hp.Live(y, q, max, Hp.Regs.ended(r, end), h, new, old), Gc.Alt(Gc.And({ok == True{} : Bool}, Gc.Le(e, end)), Gc.And({ok == False{} : Bool}, {Hp.Lim.is_none(q) == True{} : Bool}))) &
    (@+p: Nat -> Gc.Runs(p, max, Gc.Fn.run(1n+p, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], Hp.State.of(m, r, g), fs),
      Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end), h)}))) -> Grows(y, q, max, m, r, g, new, old, e, fs):
  (h, (ok, (end, (facts, runs)))) = h
  (h, (ok, (end, (facts, runs))))

def ensure.grows(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +fs: List<&2, Nt.Fun>, +linked: Gc.Funs.in(Rt.Runtime.funs.of(y), fs), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +e: Nat,
  +room: Gc.Alt({Hp.Lim.is_none(q) == True{} : Bool}, Gc.Le(Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), e), Nat.mul(max, Nt.Page.words())))) -> Grows(y, q, max, m, r, g, new, old, e, fs):
  ensure.named(y, q, max, m, r, g, new, old, e, fs, Hp.ensure(y, fine, fs, linked, q, max, m, r, g, new, old, live, e, room))

# The memory that q allows
# ------------------------

# q allows n words
def Need(q: Gc.Lim, +n: Nat) -> Data:
  match q:
    case Gc.Lim.none{}:
      Unit
    case Gc.Lim.most{l, _}:
      Gc.Le(n, l)

def words.le(n: Nat) -> Gc.Le(Nt.Byte.words(n), n):
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n+(+p):
      K.le.trans(Nt.Byte.words(p), p, 7n+p, words.le(p), L.le.up(7n, p))

# a grow to the byte after n bytes is in the bounds of q
def need.room(+y: Rt.Layout, +fine: Gc.Layout.fine(y), q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +a: Nat, +free: {Hp.Regs.free(y, r) == a : Nat}, +n: Nat, +need: Need(q, 1n+n)) ->
  Gc.Alt({Hp.Lim.is_none(q) == True{} : Bool}, Gc.Le(Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), 1n+P.To(n, a)), Nat.mul(max, Nt.Page.words()))):
  match q:
    case Gc.Lim.none{}:
      Inl{{==}}
    case Gc.Lim.most{+l, +k}:
      +b = Nt.Byte.words(1n+n)
      Inr{(%Equal.sym(Nat, 1n+P.To(n, a), Nat.add(b, a), Db.place.next(n, a)) : Gc.Le(Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), _), Nat.mul(max, Nt.Page.words()));
        K.le.trans(Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), Nat.add(b, a)), Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), Nat.add(l, a)), Nat.mul(max, Nt.Page.words()),
          K.le.mono(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), Nat.add(b, a), Nat.add(l, a), L.le.right(b, l, a, K.le.trans(b, 1n+n, l, words.le(1n+n), need))),
          (%free : Gc.Le(Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), Nat.add(l, _)), Nat.mul(max, Nt.Page.words())); Hp.free.le(y, fine, l, k, max, r, g, new, old, live))))}

# The steps
# ---------

def Grown.code() -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.L(9n), Rt.Ret(Nt.Status.memory()), Rt.Output.put())

def Grow.ins() -> Nt.Ins:
  Nt.Ins.call{Rt.Rt.ensure(), [Rt.Plus(Rt.L(8n), Rt.N(1n))], Grown.code()}

def Room.ins() -> Nt.Ins:
  Rt.Lt(Rt.L(8n), Rt.Reg(Nt.Reg.end()), Rt.Output.put(), Grow.ins())

def Put.code() -> Nt.Ins:
  Nt.Ins.let{Nt.Exp.op{Nt.Op.at{}, Rt.L(1n), Rt.L(2n)}, Room.ins()}

# the code after a call that ends with r1, in a run of n steps
def Then(+x: Ss.Fix, +n: Nat, +ls: List<&2, Nt.Wd>, r1: Nt.Res) -> Nt.Res:
  Nt.Res.then(r1, v => s2 => Nt.Ins.run(n, Grown.code(), Nt.Wds.snoc(ls, v), s2, Ss.Fix.fs(x)))

# the memory reaches the byte
def then.yes(+x: Ss.Fix, +p0: Nat, +w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +c: Nat, k: Ss.Here) -> {Then(x, p0, P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Nt.Res.ret{Nt.Wd.num{0n}, Ss.Here.state(k)}) == Rf.Runs(x, p0, Rt.Output.put(), P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}, Nt.Wd.num{0n}]), k) : Nt.Res}:
  match k:
    case Ss.Here{+m, +r, +g, _, _}:
      Sr.run.if(p0, False{}, Nt.Test.none{}, Rt.L(9n), Sl.Exp.any(), Rt.Ret(Nt.Status.memory()), Rt.Output.put(), P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}, Nt.Wd.num{0n}]), Hp.State.of(m, r, g), Ss.Fix.fs(x), {==})

# it does not
def then.no(+x: Ss.Fix, +p0: Nat, +w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +c: Nat, k: Ss.Here) -> {Then(x, p0, P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Nt.Res.ret{Nt.Wd.none{}, Ss.Here.state(k)}) == Nt.Res.ret{Nt.Status.memory(), Ss.Here.state(k)} : Nt.Res}:
  match k:
    case Ss.Here{+m, +r, +g, _, _}:
      +ls = P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}, Nt.Wd.none{}])
      Equal.trans(Nt.Res, Nt.Ins.run(p0, Grown.code(), ls, Hp.State.of(m, r, g), Ss.Fix.fs(x)), Nt.Ins.run(p0, Rt.Ret(Nt.Status.memory()), ls, Hp.State.of(m, r, g), Ss.Fix.fs(x)), Nt.Res.ret{Nt.Status.memory(), Hp.State.of(m, r, g)},
        Sr.run.if(p0, True{}, Nt.Test.none{}, Rt.L(9n), Sl.Exp.any(), Rt.Ret(Nt.Status.memory()), Rt.Output.put(), ls, Hp.State.of(m, r, g), Ss.Fix.fs(x), {==}),
        Sr.run.ret(p0, Rt.W(Nt.Status.memory()), ls, Hp.State.of(m, r, g), Ss.Fix.fs(x), Nt.Status.memory(), {==}))

def grow.none(+x: Ss.Fix, +ls: List<&2, Nt.Wd>, h: Ss.Here) -> {Rf.Runs(x, 0n, Grow.ins(), ls, h) == Nt.Res.more{} : Nt.Res}:
  match h:
    case Ss.Here{_, _, _, _, _}:
      {==}

def grow.call(+x: Ss.Fix, +p: Nat, +w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +c: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fits: {Nt.Nat.fits(1n+c) == True{} : Bool}) ->
  {Rf.Runs(x, 1n+p, Grow.ins(), P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Ss.Here{m, r, g, new, old}) == Then(x, 1n+p, P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), En.Ensure(p, 1n+c, m, r, g, Ss.Fix.fs(x))) : Nt.Res}:
  +ls = P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}])
  Sr.run.call(p, Rt.Rt.ensure(), [Rt.Plus(Rt.L(8n), Rt.N(1n))], Grown.code(), ls, Hp.State.of(m, r, g), Ss.Fix.fs(x), [Nt.Wd.adr{1n+c}], En.Ensure(p, 1n+c, m, r, g, Ss.Fix.fs(x)),
    Rk.exps.con(Ss.Here{m, r, g, new, old}, Rt.Plus(Rt.L(8n), Rt.N(1n)), Nil{}, ls, Nt.Wd.adr{1n+c}, Nil{}, O.plus(c, 1n, fits), Rk.exps.nil(Ss.Here{m, r, g, new, old}, ls)), {==})

def exp.end(+m: List<&2, Nt.Wd>, r: Gc.Regs, +g: Hp.Eng, +ls: List<&2, Nt.Wd>) -> {Nt.State.exp(Hp.State.of(m, r, g), Rt.Reg(Nt.Reg.end()), ls) == Some{Nt.Wd.adr{Gc.Regs.end(r)}} : Maybe<&2, Nt.Wd>}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

def room.no(+x: Ss.Fix, +p0: Nat, +w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +c: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +ge: Gc.Le(Gc.Regs.end(r), c)) ->
  {Rf.Runs(x, p0, Room.ins(), P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Ss.Here{m, r, g, new, old}) == Rf.Runs(x, p0, Grow.ins(), P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Ss.Here{m, r, g, new, old}) : Nt.Res}:
  +ls = P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}])
  Sr.run.if(p0, False{}, Nt.Test.lt{}, Rt.L(8n), Rt.Reg(Nt.Reg.end()), Rt.Output.put(), Grow.ins(), ls, Hp.State.of(m, r, g), Ss.Fix.fs(x),
    Rk.test.two(Ss.Here{m, r, g, new, old}, Nt.Test.lt{}, Rt.L(8n), Rt.Reg(Nt.Reg.end()), ls, Nt.Wd.adr{c}, Nt.Wd.adr{Gc.Regs.end(r)}, Some{False{}}, {==}, exp.end(m, r, g, ls), O.lt.no(c, Gc.Regs.end(r), ge)))

def room.yes(+x: Ss.Fix, +p0: Nat, +w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +c: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +lt: Gc.Le(1n+c, Gc.Regs.end(r))) ->
  {Rf.Runs(x, p0, Room.ins(), P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Ss.Here{m, r, g, new, old}) == Rf.Runs(x, p0, Rt.Output.put(), P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Ss.Here{m, r, g, new, old}) : Nt.Res}:
  +ls = P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{c}])
  Sr.run.if(p0, True{}, Nt.Test.lt{}, Rt.L(8n), Rt.Reg(Nt.Reg.end()), Rt.Output.put(), Grow.ins(), ls, Hp.State.of(m, r, g), Ss.Fix.fs(x),
    Rk.test.two(Ss.Here{m, r, g, new, old}, Nt.Test.lt{}, Rt.L(8n), Rt.Reg(Nt.Reg.end()), ls, Nt.Wd.adr{c}, Nt.Wd.adr{Gc.Regs.end(r)}, Some{True{}}, {==}, exp.end(m, r, g, ls), O.lt.yes(c, Gc.Regs.end(r), lt)))

def place.adr(p: Nt.Place) -> {Nt.Place.adr(p) == Nt.Wd.adr{Db.Place.a(p)} : Nt.Wd}:
  match p:
    case Nt.Place{_, _}:
      {==}

def at.op(+a: Nat, +n: Nat, +fits: {Nt.Nat.fits(P.To(n, a)) == True{} : Bool}) -> {Nt.Op.run(Nt.Op.at{}, Nt.Wd.adr{a}, Nt.Wd.num{n}) == Some{Nt.Wd.adr{P.To(n, a)}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Nt.Wd, Nt.Place.adr(Nt.Place.of(n, a)), Nt.Wd.adr{P.To(n, a)}, place.adr(Nt.Place.of(n, a))) : {Nt.Wd.fit(_) == Some{Nt.Wd.adr{P.To(n, a)}} : Maybe<&2, Nt.Wd>}
  O.fit.yes(Nt.Wd.adr{P.To(n, a)}, Nt.Nat.fits(P.To(n, a)), fits)

def put.let(+x: Ss.Fix, +p0: Nat, +w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +h: Ss.Here, +fits: {Nt.Nat.fits(1n+P.To(n, a)) == True{} : Bool}) -> {Rf.Runs(x, p0, Put.code(), P.Args(w, a, n, st1, w4, w5, w6, b, Nil{}), h) == Rf.Runs(x, p0, Room.ins(), P.Args(w, a, n, st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(n, a)}]), h) : Nt.Res}:
  +c = P.To(n, a)
  +ls = P.Args(w, a, n, st1, w4, w5, w6, b, Nil{})
  Sr.run.let(p0, Nt.Exp.op{Nt.Op.at{}, Rt.L(1n), Rt.L(2n)}, Room.ins(), ls, Ss.Here.state(h), Ss.Fix.fs(x), Nt.Wd.adr{c},
    Rk.exp.op(h, Nt.Op.at{}, Rt.L(1n), Rt.L(2n), ls, Nt.Wd.adr{a}, Nt.Wd.num{n}, Some{Nt.Wd.adr{c}}, Rk.exp.loc(h, 1n, ls, Nt.Wd.adr{a}, {==}), Rk.exp.loc(h, 2n, ls, Nt.Wd.num{n}, {==}), at.op(a, n, Sg.fits.less(c, 1n+c, Sg.le.one(c), fits))))

# The byte
# --------

# the run r0 of n steps puts the byte b after the bytes bs and goes on with the next round
def Puts(+x: Ss.Fix, +h: Ss.Here, +a: Nat, +bs: List<&2, Word(8n)>, +b: Word(8n), +n: Nat, +w6: Nt.Wd, +st1: Nt.Wd, +r0: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Nat.add(2n, Gc.Steps(Ss.Fix.max(x))), n, r0), Gc.Alt(Ds.Ends.full(x, r0), P.Done(x, h, a, bs, b, n, w6, st1, r0)))

def done.later(-x: Ss.Fix, +h: Ss.Here, +i: Ss.Here, +a: Nat, +bs: List<&2, Word(8n)>, +b: Word(8n), -n: Nat, -w6: Nt.Wd, -st1: Nt.Wd, -r0: Nt.Res, +later: Dl.Later(h, i), d: P.Done(x, i, a, bs, b, n, w6, st1, r0)) -> P.Done(x, h, a, bs, b, n, w6, st1, r0):
  match d:
    case Tuple{+k, Tuple{e, Tuple{live, Tuple{+two, bytes}}}}:
      (k, (e, (live, (Dl.later.trans(h, i, k, later, two), bytes))))

def ended.later(+m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +end: Nat, +i: Hp.Eng) -> Dl.Later(Ss.Here{m, r, g, new, old}, Ss.Here{m, Hp.Regs.ended(r, end), i, new, old}):
  (m, (end, (i, ({==}, Ah.keeps.refl(m, new, old)))))

# the memory k reaches the byte c, and r1 says so
def yes.puts(+x: Ss.Fix, +h: Ss.Here, +k: Ss.Here, +n: Nat, +a: Nat, +bs: List<&2, Word(8n)>, +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +c: Nat, +r1: Nt.Res, e: {r1 == Nt.Res.ret{Nt.Wd.num{0n}, Ss.Here.state(k)} : Nt.Res}, later: Dl.Later(h, k),
  d: P.Done(x, k, a, bs, b, n, w6, st1, Rf.Runs(x, n, Rt.Output.put(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}, Nt.Wd.num{0n}]), k))) -> Puts(x, h, a, bs, b, n, w6, st1, Then(x, n, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), r1)):
  +ls = P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}])
  +r2 = Rf.Runs(x, n, Rt.Output.put(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}, Nt.Wd.num{0n}]), k)
  %Equal.sym(Nt.Res, r1, Nt.Res.ret{Nt.Wd.num{0n}, Ss.Here.state(k)}, e) : Puts(x, h, a, bs, b, n, w6, st1, Then(x, n, ls, _))
  %Equal.sym(Nt.Res, Then(x, n, ls, Nt.Res.ret{Nt.Wd.num{0n}, Ss.Here.state(k)}), r2, then.yes(x, n, w, a, By.len(bs), st1, w4, w5, w6, b, c, k)) : Puts(x, h, a, bs, b, n, w6, st1, _)
  Inr{Inr{done.later(x, h, k, a, bs, b, n, w6, st1, r2, later, d)}}

def grown.any(ok: Bool, +x: Ss.Fix, +h: Ss.Here, +k: Ss.Here, +n: Nat, +a: Nat, +bs: List<&2, Word(8n)>, +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +c: Nat, +end: Nat, alt: Gc.Alt(Gc.And({ok == True{} : Bool}, Gc.Le(1n+c, end)), Gc.And({ok == False{} : Bool}, {Hp.Lim.is_none(Ss.Fix.q(x)) == True{} : Bool})), later: Dl.Later(h, k),
  yes: @le: Gc.Le(1n+c, end) -> P.Done(x, k, a, bs, b, n, w6, st1, Rf.Runs(x, n, Rt.Output.put(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}, Nt.Wd.num{0n}]), k))) -> Puts(x, h, a, bs, b, n, w6, st1, Then(x, n, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Ss.Here.state(k)})):
  match ok alt:
    case True{} Inl{Tuple{_, le}}:
      yes.puts(x, h, k, n, a, bs, w, st1, w4, w5, w6, b, c, Nt.Res.ret{Nt.Wd.num{0n}, Ss.Here.state(k)}, {==}, later, yes(le))
    case True{} Inr{Tuple{e, _}}:
      K.ft(Puts(x, h, a, bs, b, n, w6, st1, Then(x, n, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Nt.Res.ret{Bool.pick(Nt.Wd, True{}, Nt.Wd.num{0n}, Nt.Wd.none{}), Ss.Here.state(k)})), e)
    case False{} Inl{Tuple{e, _}}:
      K.ff(Puts(x, h, a, bs, b, n, w6, st1, Then(x, n, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Nt.Res.ret{Bool.pick(Nt.Wd, False{}, Nt.Wd.num{0n}, Nt.Wd.none{}), Ss.Here.state(k)})), e)
    case False{} Inr{Tuple{_, none}}:
      Inr{Inl{((Ss.Here.state(k), then.no(x, n, w, a, By.len(bs), st1, w4, w5, w6, b, c, k)), none)}}

# ok: the memory reaches the byte
def grown.goes(+ok: Bool, +n: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +flats: Ah.Flats(m, max), +a: Nat, +free: {Hp.Regs.free(y, r) == a : Nat}, +bs: List<&2, Word(8n)>, +ws: By.words(bs, m, a), +end: Nat, +i: Hp.Eng, +live2: Hp.Live(y, q, max, Hp.Regs.ended(r, end), i, new, old),
  alt: Gc.Alt(Gc.And({ok == True{} : Bool}, Gc.Le(1n+P.To(By.len(bs), a), end)), Gc.And({ok == False{} : Bool}, {Hp.Lim.is_none(q) == True{} : Bool})), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n)) -> Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, Then(Ss.Fix{y, q, max, st, ps}, n, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end), i)})):
  +r2 = Hp.Regs.ended(r, end)
  +k = {Ss.Here{m, r2, i, new, old} : Ss.Here}
  +same = {{==} : {Ss.Here.state(k) == Hp.State.of(m, r2, i) : Nt.State}}
  %same : Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, Then(Ss.Fix{y, q, max, st, ps}, n, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), _}))
  grown.any(ok, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, k, n, a, bs, w, st1, w4, w5, w6, b, P.To(By.len(bs), a), end, alt, ended.later(m, r, g, new, old, end, i),
    le => P.put.done(n, y, fine, q, max, st, ps, m, r2, i, new, old, live2, flats, a, Equal.trans(Nat, Hp.Regs.free(y, r2), Hp.Regs.free(y, r), a, Dl.ended.free(y, r, end), free), bs, ws,
      (%Equal.sym(Nat, Gc.Regs.end(r2), end, Dl.ended.end(r, end)) : Gc.Le(1n+P.To(By.len(bs), a), _); le), w, st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}, Nt.Wd.num{0n}], Db.put.byte(bs, b, m, a, ws)))

# r1: the run of Rt.ensure
def grow.end(+ok: Bool, +p: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +flats: Ah.Flats(m, max), +a: Nat, +free: {Hp.Regs.free(y, r) == a : Nat}, +bs: List<&2, Word(8n)>, +ws: By.words(bs, m, a), +end: Nat, +i: Hp.Eng,
  facts: Gc.And(Hp.Live(y, q, max, Hp.Regs.ended(r, end), i, new, old), Gc.Alt(Gc.And({ok == True{} : Bool}, Gc.Le(1n+P.To(By.len(bs), a), end)), Gc.And({ok == False{} : Bool}, {Hp.Lim.is_none(q) == True{} : Bool}))), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n),
  +r1: Nt.Res, any: Grown(max, p, r1, Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end), i)})) -> Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, 1n+p, w6, st1, Then(Ss.Fix{y, q, max, st, ps}, 1n+p, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), r1)):
  match facts any:
    case Tuple{+live2, alt} Inl{e}:
      %Equal.sym(Nt.Res, r1, Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end), i)}, e) : Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, 1n+p, w6, st1, Then(Ss.Fix{y, q, max, st, ps}, 1n+p, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), _))
      grown.goes(ok, 1n+p, y, fine, q, max, st, ps, m, r, g, new, old, live, flats, a, free, bs, ws, end, i, live2, alt, w, st1, w4, w5, w6, b)
    case Tuple{_, _} Inr{Tuple{e, lt}}:
      %Equal.sym(Nt.Res, r1, Nt.Res.more{}, e) : Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, 1n+p, w6, st1, Then(Ss.Fix{y, q, max, st, ps}, 1n+p, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), _))
      Inl{({==}, lt)}

def grow.split(+p: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +flats: Ah.Flats(m, max), +a: Nat, +free: {Hp.Regs.free(y, r) == a : Nat}, +bs: List<&2, Word(8n)>, +ws: By.words(bs, m, a), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), s: Grows(y, q, max, m, r, g, new, old, 1n+P.To(By.len(bs), a), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}))) -> Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, 1n+p, w6, st1, Then(Ss.Fix{y, q, max, st, ps}, 1n+p, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), En.Ensure(p, 1n+P.To(By.len(bs), a), m, r, g, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})))):
  match s:
    case Tuple{+i, Tuple{+ok, Tuple{+end, Tuple{facts, runs}}}}:
      grow.end(ok, p, y, fine, q, max, st, ps, m, r, g, new, old, live, flats, a, free, bs, ws, end, i, facts, w, st1, w4, w5, w6, b, En.Ensure(p, 1n+P.To(By.len(bs), a), m, r, g, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})),
        ensure.any(p, y, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}), Rs.linked(y, q, max, st, ps), max, 1n+P.To(By.len(bs), a), m, r, g, Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end), i)}, runs))

def grow.goes(n: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +flats: Ah.Flats(m, max), +a: Nat, +free: {Hp.Regs.free(y, r) == a : Nat}, +bs: List<&2, Word(8n)>, +ws: By.words(bs, m, a), +need: Need(q, 1n+By.len(bs)), +fits: {Nt.Nat.fits(1n+P.To(By.len(bs), a)) == True{} : Bool}, +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n)) -> Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, Rf.Runs(Ss.Fix{y, q, max, st, ps}, n, Grow.ins(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old})):
  match n:
    case 0n:
      Inl{(grow.none(Ss.Fix{y, q, max, st, ps}, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old}), {==})}
    case 1n+(+p):
      %Equal.sym(Nt.Res, Rf.Runs(Ss.Fix{y, q, max, st, ps}, 1n+p, Grow.ins(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old}), Then(Ss.Fix{y, q, max, st, ps}, 1n+p, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), En.Ensure(p, 1n+P.To(By.len(bs), a), m, r, g, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}))), grow.call(Ss.Fix{y, q, max, st, ps}, p, w, a, By.len(bs), st1, w4, w5, w6, b, P.To(By.len(bs), a), m, r, g, new, old, fits)) : Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, 1n+p, w6, st1, _)
      grow.split(p, y, fine, q, max, st, ps, m, r, g, new, old, live, flats, a, free, bs, ws, w, st1, w4, w5, w6, b,
        ensure.grows(y, fine, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}), Rs.linked(y, q, max, st, ps), q, max, m, r, g, new, old, live, 1n+P.To(By.len(bs), a), need.room(y, fine, q, max, r, g, new, old, live, a, free, By.len(bs), need)))

def room.goes(+n: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +flats: Ah.Flats(m, max), +a: Nat, +free: {Hp.Regs.free(y, r) == a : Nat}, +bs: List<&2, Word(8n)>, +ws: By.words(bs, m, a), +need: Need(q, 1n+By.len(bs)), +fits: {Nt.Nat.fits(1n+P.To(By.len(bs), a)) == True{} : Bool}, +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), o: Gc.Alt(Gc.Le(Gc.Regs.end(r), P.To(By.len(bs), a)), Gc.Le(1n+P.To(By.len(bs), a), Gc.Regs.end(r)))) -> Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, Rf.Runs(Ss.Fix{y, q, max, st, ps}, n, Room.ins(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old})):
  match o:
    case Inl{+ge}:
      %Equal.sym(Nt.Res, Rf.Runs(Ss.Fix{y, q, max, st, ps}, n, Room.ins(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old}), Rf.Runs(Ss.Fix{y, q, max, st, ps}, n, Grow.ins(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old}), room.no(Ss.Fix{y, q, max, st, ps}, n, w, a, By.len(bs), st1, w4, w5, w6, b, P.To(By.len(bs), a), m, r, g, new, old, ge)) : Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, _)
      grow.goes(n, y, fine, q, max, st, ps, m, r, g, new, old, live, flats, a, free, bs, ws, need, fits, w, st1, w4, w5, w6, b)
    case Inr{+lt}:
      %Equal.sym(Nt.Res, Rf.Runs(Ss.Fix{y, q, max, st, ps}, n, Room.ins(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old}), Rf.Runs(Ss.Fix{y, q, max, st, ps}, n, Rt.Output.put(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old}), room.yes(Ss.Fix{y, q, max, st, ps}, n, w, a, By.len(bs), st1, w4, w5, w6, b, P.To(By.len(bs), a), m, r, g, new, old, lt)) : Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, _)
      Inr{Inr{P.put.done(n, y, fine, q, max, st, ps, m, r, g, new, old, live, flats, a, free, bs, ws, lt, w, st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}], Db.put.byte(bs, b, m, a, ws))}}

# LEMMA: the byte b goes after the bytes bs, which are from the address a on
def put.goes(+n: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +flats: Ah.Flats(m, max), +a: Nat, +free: {Hp.Regs.free(y, r) == a : Nat}, +bs: List<&2, Word(8n)>, +ws: By.words(bs, m, a), +bound: Dl.Bound(bs, a, Gc.Regs.end(r)), +need: Need(q, 1n+By.len(bs)), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n)) -> Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, Rf.Runs(Ss.Fix{y, q, max, st, ps}, n, Put.code(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, Nil{}), Ss.Here{m, r, g, new, old})):
  +two = P.to.near(bs, a, Gc.Regs.end(r), (%free : Gc.Le(_, Nat.add(Gc.Regs.end(r), Gc.Regs.end(r))); P.free.two(y, fine, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, live))), bound)
  +fits = P.to.fits(y, q, max, r, g, new, old, live, P.To(By.len(bs), a), two)
  %Equal.sym(Nt.Res, Rf.Runs(Ss.Fix{y, q, max, st, ps}, n, Put.code(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, Nil{}), Ss.Here{m, r, g, new, old}), Rf.Runs(Ss.Fix{y, q, max, st, ps}, n, Room.ins(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old}), put.let(Ss.Fix{y, q, max, st, ps}, n, w, a, By.len(bs), st1, w4, w5, w6, b, Ss.Here{m, r, g, new, old}, fits)) : Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, _)
  room.goes(n, y, fine, q, max, st, ps, m, r, g, new, old, live, flats, a, free, bs, ws, need, fits, w, st1, w4, w5, w6, b, M.le.or(Gc.Regs.end(r), P.To(By.len(bs), a)))
