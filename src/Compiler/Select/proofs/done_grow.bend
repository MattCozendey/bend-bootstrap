# selection: the memory for one byte more
# =======================================
#
# When the word of the byte is past the end of the memory, Rt.output calls Rt.ensure. It ends
# the turn when the memory can not grow.

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_keep.bend as Hk
import ../../Runtime/proofs/gc_lin.bend as L
import ../../Runtime/proofs/gc_mem.bend as M
import ../../Runtime/proofs/gc_ops.bend as O
import ../../Runtime/proofs/gc_write.bend as Wr
import ../../Runtime/proofs/gc_free.bend as Fr
import ../../Runtime/proofs/gc_grow.bend as Gr
import ../../Runtime/proofs/gc_funs.bend as Fu
import ../../Runtime/proofs/gc_more.bend as Mo
import ./sim_spec.bend as Ss
import ./sim_run.bend as Sr
import ./sim_good.bend as Sg
import ./sim_rstart.bend as Rs
import ./find.bend as F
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

def ensure.code(+n: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +linked: Gc.Funs.in(Rt.Runtime.funs.of(y), fs), +e: Nat, +s: Nt.State) ->
  {Gc.Fn.run(n, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], s, fs) == Nt.Ins.run(n, Fun.code(Rt.Fun.ensure(y)), [Nt.Wd.adr{e}], s, fs) : Nt.Res}:
  Rk.fn.run(n, Nt.Fn.rt{Rt.Rt.ensure()}, 1n, Fun.code(Rt.Fun.ensure(y)), [Nt.Wd.adr{e}], s, fs, Fu.ensure(y, fs, linked), {==})

def runs.up(-p: Nat, -max: Nat, -r1: Nt.Res, -e1: Nt.Res, h: Gc.Runs(p, max, r1, e1)) -> Grown(max, 1n+p, r1, e1):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{Tuple{e, lt}}:
      Inr{(e, lt)}

def ensure.any(n: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +linked: Gc.Funs.in(Rt.Runtime.funs.of(y), fs), +max: Nat, +e: Nat, +s: Nt.State, +e1: Nt.Res, runs: @+p: Nat -> Gc.Runs(p, max, Gc.Fn.run(1n+p, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], s, fs), e1)) ->
  Grown(max, n, Gc.Fn.run(n, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], s, fs), e1):
  match n:
    case 0n:
      +c = Fun.code(Rt.Fun.ensure(y))
      zero.of(max, Gc.Fn.run(0n, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], s, fs), Nt.Ins.run(0n, c, [Nt.Wd.adr{e}], s, fs), Gc.Fn.run(1n, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], s, fs), Nt.Ins.run(1n, c, [Nt.Wd.adr{e}], s, fs), e1,
        ensure.code(0n, y, fs, linked, e, s), ensure.code(1n, y, fs, linked, e, s), Hp.more(0n, 1n, c, [Nt.Wd.adr{e}], s, fs), runs(0n))
    case 1n+(+p):
      runs.up(p, max, Gc.Fn.run(1n+p, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], s, fs), e1, runs(p))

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

# After Rt.ensure
# ---------------

def Grown.code() -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.L(9n), Rt.Ret(Nt.Status.memory()), Rt.Output.put())

# the code after a call that ends with r1, which had one step less than the n steps
def Then(+x: Ss.Fix, +n: Nat, +ls: List<&2, Nt.Wd>, r1: Nt.Res) -> Nt.Res:
  Nt.Res.then(r1, v => s2 => Nt.Ins.run(n, Grown.code(), Nt.Wds.snoc(ls, v), s2, Ss.Fix.fs(x)))

# the run r0 of n steps puts the byte b after the bytes bs and goes on with the next round
def Puts(+x: Ss.Fix, +h: Ss.Here, +a: Nat, +bs: List<&2, Word(8n)>, +b: Word(8n), +n: Nat, +w6: Nt.Wd, +st1: Nt.Wd, +r0: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Nat.add(2n, Gc.Steps(Ss.Fix.max(x))), n, r0), Gc.Alt(Ds.Ends.full(x, r0), P.Done(x, h, a, bs, b, n, w6, st1, r0)))

def done.later(-x: Ss.Fix, +h: Ss.Here, +i: Ss.Here, +a: Nat, +bs: List<&2, Word(8n)>, +b: Word(8n), -n: Nat, -w6: Nt.Wd, -st1: Nt.Wd, -r0: Nt.Res, +later: Dl.Later(h, i), d: P.Done(x, i, a, bs, b, n, w6, st1, r0)) -> P.Done(x, h, a, bs, b, n, w6, st1, r0):
  match d:
    case Tuple{+k, Tuple{e, Tuple{live, Tuple{+two, bytes}}}}:
      (k, (e, (live, (Dl.later.trans(h, i, k, later, two), bytes))))

def ended.later(+m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +end: Nat, +i: Hp.Eng) -> Dl.Later(Ss.Here{m, r, g, new, old}, Ss.Here{m, Hp.Regs.ended(r, end), i, new, old}):
  (m, (end, (i, ({==}, Hp.keeps.refl(m, new, old)))))

# ok: the memory reaches the byte
def grown.goes(ok: Bool, +p: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +a: Nat, +free: {Hp.Regs.free(y, r) == a : Nat}, +bs: List<&2, Word(8n)>, +ws: By.words(bs, m, a), +end: Nat, +i: Hp.Eng, +live2: Hp.Live(y, q, max, Hp.Regs.ended(r, end), i, new, old),
  alt: Gc.Alt(Gc.And({ok == True{} : Bool}, Gc.Le(1n+P.To(By.len(bs), a), end)), Gc.And({ok == False{} : Bool}, {Hp.Lim.is_none(q) == True{} : Bool})), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n)) -> Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, 1n+p, w6, st1, Then(Ss.Fix{y, q, max, st, ps}, 1n+p, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end), i)})):
  match ok alt:
    case True{} Inl{Tuple{_, le1}}:
      +le = {le1 : Gc.Le(1n+P.To(By.len(bs), a), end)}
      +ls = P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}, Nt.Wd.num{0n}])
      +r2 = Hp.Regs.ended(r, end)
      %Equal.sym(Nt.Res, Nt.Ins.run(1n+p, Grown.code(), ls, Hp.State.of(m, r2, i), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})), Nt.Ins.run(1n+p, Rt.Output.put(), ls, Hp.State.of(m, r2, i), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})),
        Sr.run.if(1n+p, False{}, Nt.Test.none{}, Rt.L(9n), Sl.Exp.any(), Rt.Ret(Nt.Status.memory()), Rt.Output.put(), ls, Hp.State.of(m, r2, i), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}), {==})) : Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, 1n+p, w6, st1, _)
      Inr{Inr{done.later(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, Ss.Here{m, r2, i, new, old}, a, bs, b, 1n+p, w6, st1, Rf.Runs(Ss.Fix{y, q, max, st, ps}, 1n+p, Rt.Output.put(), ls, Ss.Here{m, r2, i, new, old}), ended.later(m, r, g, new, old, end, i),
        P.put.done(1n+p, y, fine, q, max, st, ps, m, r2, i, new, old, live2, a, Equal.trans(Nat, Hp.Regs.free(y, r2), Hp.Regs.free(y, r), a, Dl.ended.free(y, r, end), free), bs, ws,
          (%Equal.sym(Nat, Gc.Regs.end(r2), end, Dl.ended.end(r, end)) : Gc.Le(1n+P.To(By.len(bs), a), _); le), w, st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}, Nt.Wd.num{0n}], Db.put.byte(bs, b, m, a, ws)))}}
    case True{} Inr{Tuple{e, _}}:
      K.ft(Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, 1n+p, w6, st1, Then(Ss.Fix{y, q, max, st, ps}, 1n+p, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Nt.Res.ret{Bool.pick(Nt.Wd, True{}, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end), i)})), e)
    case False{} Inl{Tuple{e, _}}:
      K.ff(Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, 1n+p, w6, st1, Then(Ss.Fix{y, q, max, st, ps}, 1n+p, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Nt.Res.ret{Bool.pick(Nt.Wd, False{}, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end), i)})), e)
    case False{} Inr{Tuple{_, none}}:
      Inr{Inl{((Hp.State.of(m, Hp.Regs.ended(r, end), i), {==}), none)}}

# r1: the run of Rt.ensure
def grow.end(+ok: Bool, +p: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +a: Nat, +free: {Hp.Regs.free(y, r) == a : Nat}, +bs: List<&2, Word(8n)>, +ws: By.words(bs, m, a), +end: Nat, +i: Hp.Eng,
  facts: Gc.And(Hp.Live(y, q, max, Hp.Regs.ended(r, end), i, new, old), Gc.Alt(Gc.And({ok == True{} : Bool}, Gc.Le(1n+P.To(By.len(bs), a), end)), Gc.And({ok == False{} : Bool}, {Hp.Lim.is_none(q) == True{} : Bool}))), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n),
  +r1: Nt.Res, any: Grown(max, p, r1, Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end), i)})) -> Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, 1n+p, w6, st1, Then(Ss.Fix{y, q, max, st, ps}, 1n+p, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), r1)):
  match facts any:
    case Tuple{+live2, alt} Inl{e}:
      %Equal.sym(Nt.Res, r1, Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end), i)}, e) : Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, 1n+p, w6, st1, Then(Ss.Fix{y, q, max, st, ps}, 1n+p, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), _))
      grown.goes(ok, p, y, fine, q, max, st, ps, m, r, g, new, old, live, a, free, bs, ws, end, i, live2, alt, w, st1, w4, w5, w6, b)
    case Tuple{_, _} Inr{Tuple{e, lt}}:
      %Equal.sym(Nt.Res, r1, Nt.Res.more{}, e) : Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, 1n+p, w6, st1, Then(Ss.Fix{y, q, max, st, ps}, 1n+p, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), _))
      Inl{({==}, lt)}

def grow.split(+p: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +a: Nat, +free: {Hp.Regs.free(y, r) == a : Nat}, +bs: List<&2, Word(8n)>, +ws: By.words(bs, m, a), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), s: Gr.Grows(y, q, max, m, r, g, new, old, 1n+P.To(By.len(bs), a), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}))) -> Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, 1n+p, w6, st1, Then(Ss.Fix{y, q, max, st, ps}, 1n+p, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Gc.Fn.run(p, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{1n+P.To(By.len(bs), a)}], Hp.State.of(m, r, g), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})))):
  match s:
    case Tuple{+i, Tuple{+ok, Tuple{+end, Tuple{facts, runs}}}}:
      grow.end(ok, p, y, fine, q, max, st, ps, m, r, g, new, old, live, a, free, bs, ws, end, i, facts, w, st1, w4, w5, w6, b, Gc.Fn.run(p, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{1n+P.To(By.len(bs), a)}], Hp.State.of(m, r, g), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})),
        ensure.any(p, y, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}), Rs.linked(y, q, max, st, ps), max, 1n+P.To(By.len(bs), a), Hp.State.of(m, r, g), Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end), i)}, runs))

# The call
# --------

def Grow.ins() -> Nt.Ins:
  Nt.Ins.call{Rt.Rt.ensure(), [Rt.Plus(Rt.L(8n), Rt.N(1n))], Grown.code()}

def grow.goes(n: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +a: Nat, +free: {Hp.Regs.free(y, r) == a : Nat}, +bs: List<&2, Word(8n)>, +ws: By.words(bs, m, a), +need: Need(q, 1n+By.len(bs)), +fits: {Nt.Nat.fits(1n+P.To(By.len(bs), a)) == True{} : Bool}, +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n)) -> Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, Rf.Runs(Ss.Fix{y, q, max, st, ps}, n, Grow.ins(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old})):
  match n:
    case 0n:
      Inl{({==}, {==})}
    case 1n+(+p):
      +ls = P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}])
      %Equal.sym(Nt.Res, Rf.Runs(Ss.Fix{y, q, max, st, ps}, 1n+p, Grow.ins(), ls, Ss.Here{m, r, g, new, old}), Then(Ss.Fix{y, q, max, st, ps}, 1n+p, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Gc.Fn.run(p, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{1n+P.To(By.len(bs), a)}], Hp.State.of(m, r, g), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}))),
        Sr.run.call(p, Rt.Rt.ensure(), [Rt.Plus(Rt.L(8n), Rt.N(1n))], Grown.code(), ls, Hp.State.of(m, r, g), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}), [Nt.Wd.adr{1n+P.To(By.len(bs), a)}], Gc.Fn.run(p, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{1n+P.To(By.len(bs), a)}], Hp.State.of(m, r, g), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})),
          Rk.exps.con(Ss.Here{m, r, g, new, old}, Rt.Plus(Rt.L(8n), Rt.N(1n)), Nil{}, ls, Nt.Wd.adr{1n+P.To(By.len(bs), a)}, Nil{}, O.plus(P.To(By.len(bs), a), 1n, fits), Rk.exps.nil(Ss.Here{m, r, g, new, old}, ls)), {==})) : Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, 1n+p, w6, st1, _)
      grow.split(p, y, fine, q, max, st, ps, m, r, g, new, old, live, a, free, bs, ws, w, st1, w4, w5, w6, b,
        Hp.ensure(y, fine, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}), Rs.linked(y, q, max, st, ps), q, max, m, r, g, new, old, live, 1n+P.To(By.len(bs), a), need.room(y, fine, q, max, r, g, new, old, live, a, free, By.len(bs), need)))

# The byte
# --------

def Room.ins() -> Nt.Ins:
  Rt.Lt(Rt.L(8n), Rt.Reg(Nt.Reg.end()), Rt.Output.put(), Grow.ins())

def Put.code() -> Nt.Ins:
  Nt.Ins.let{Nt.Exp.op{Nt.Op.at{}, Rt.L(1n), Rt.L(2n)}, Room.ins()}

def exp.end(+m: List<&2, Nt.Wd>, r: Gc.Regs, +g: Hp.Eng, +ls: List<&2, Nt.Wd>) -> {Nt.State.exp(Hp.State.of(m, r, g), Rt.Reg(Nt.Reg.end()), ls) == Some{Nt.Wd.adr{Gc.Regs.end(r)}} : Maybe<&2, Nt.Wd>}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

def place.adr(p: Nt.Place) -> {Nt.Place.adr(p) == Nt.Wd.adr{Db.Place.a(p)} : Nt.Wd}:
  match p:
    case Nt.Place{_, _}:
      {==}

def at.op(+a: Nat, +n: Nat, +fits: {Nt.Nat.fits(P.To(n, a)) == True{} : Bool}) -> {Nt.Op.run(Nt.Op.at{}, Nt.Wd.adr{a}, Nt.Wd.num{n}) == Some{Nt.Wd.adr{P.To(n, a)}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Nt.Wd, Nt.Place.adr(Nt.Place.of(n, a)), Nt.Wd.adr{P.To(n, a)}, place.adr(Nt.Place.of(n, a))) : {Nt.Wd.fit(_) == Some{Nt.Wd.adr{P.To(n, a)}} : Maybe<&2, Nt.Wd>}
  O.fit.yes(Nt.Wd.adr{P.To(n, a)}, Nt.Nat.fits(P.To(n, a)), fits)

def room.goes(+n: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +a: Nat, +free: {Hp.Regs.free(y, r) == a : Nat}, +bs: List<&2, Word(8n)>, +ws: By.words(bs, m, a), +need: Need(q, 1n+By.len(bs)), +fits: {Nt.Nat.fits(1n+P.To(By.len(bs), a)) == True{} : Bool}, +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), o: Gc.Alt(Gc.Le(Gc.Regs.end(r), P.To(By.len(bs), a)), Gc.Le(1n+P.To(By.len(bs), a), Gc.Regs.end(r)))) -> Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, Rf.Runs(Ss.Fix{y, q, max, st, ps}, n, Room.ins(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old})):
  match o:
    case Inl{+ge}:
      +ls = P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}])
      %Equal.sym(Nt.Res, Rf.Runs(Ss.Fix{y, q, max, st, ps}, n, Room.ins(), ls, Ss.Here{m, r, g, new, old}), Rf.Runs(Ss.Fix{y, q, max, st, ps}, n, Grow.ins(), ls, Ss.Here{m, r, g, new, old}),
        Sr.run.if(n, False{}, Nt.Test.lt{}, Rt.L(8n), Rt.Reg(Nt.Reg.end()), Rt.Output.put(), Grow.ins(), ls, Hp.State.of(m, r, g), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}),
          Rk.test.two(Ss.Here{m, r, g, new, old}, Nt.Test.lt{}, Rt.L(8n), Rt.Reg(Nt.Reg.end()), ls, Nt.Wd.adr{P.To(By.len(bs), a)}, Nt.Wd.adr{Gc.Regs.end(r)}, Some{False{}}, {==}, exp.end(m, r, g, ls), O.lt.no(P.To(By.len(bs), a), Gc.Regs.end(r), ge)))) : Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, _)
      grow.goes(n, y, fine, q, max, st, ps, m, r, g, new, old, live, a, free, bs, ws, need, fits, w, st1, w4, w5, w6, b)
    case Inr{+lt}:
      +ls = P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}])
      %Equal.sym(Nt.Res, Rf.Runs(Ss.Fix{y, q, max, st, ps}, n, Room.ins(), ls, Ss.Here{m, r, g, new, old}), Rf.Runs(Ss.Fix{y, q, max, st, ps}, n, Rt.Output.put(), ls, Ss.Here{m, r, g, new, old}),
        Sr.run.if(n, True{}, Nt.Test.lt{}, Rt.L(8n), Rt.Reg(Nt.Reg.end()), Rt.Output.put(), Grow.ins(), ls, Hp.State.of(m, r, g), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}),
          Rk.test.two(Ss.Here{m, r, g, new, old}, Nt.Test.lt{}, Rt.L(8n), Rt.Reg(Nt.Reg.end()), ls, Nt.Wd.adr{P.To(By.len(bs), a)}, Nt.Wd.adr{Gc.Regs.end(r)}, Some{True{}}, {==}, exp.end(m, r, g, ls), O.lt.yes(P.To(By.len(bs), a), Gc.Regs.end(r), lt)))) : Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, _)
      Inr{Inr{P.put.done(n, y, fine, q, max, st, ps, m, r, g, new, old, live, a, free, bs, ws, lt, w, st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}], Db.put.byte(bs, b, m, a, ws))}}

# LEMMA: the byte b goes after the bytes bs, which are from the address a on
def put.goes(+n: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +a: Nat, +free: {Hp.Regs.free(y, r) == a : Nat}, +bs: List<&2, Word(8n)>, +ws: By.words(bs, m, a), +bound: Dl.Bound(bs, a, Gc.Regs.end(r)), +need: Need(q, 1n+By.len(bs)), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n)) -> Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, Rf.Runs(Ss.Fix{y, q, max, st, ps}, n, Put.code(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, Nil{}), Ss.Here{m, r, g, new, old})):
  +c = P.To(By.len(bs), a)
  +two = P.to.near(bs, a, Gc.Regs.end(r), (%free : Gc.Le(_, Nat.add(Gc.Regs.end(r), Gc.Regs.end(r))); P.free.two(y, fine, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, live))), bound)
  +fits = P.to.fits(y, q, max, r, g, new, old, live, c, two)
  +ls = P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, Nil{})
  %Equal.sym(Nt.Res, Rf.Runs(Ss.Fix{y, q, max, st, ps}, n, Put.code(), ls, Ss.Here{m, r, g, new, old}), Rf.Runs(Ss.Fix{y, q, max, st, ps}, n, Room.ins(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old}),
    Sr.run.let(n, Nt.Exp.op{Nt.Op.at{}, Rt.L(1n), Rt.L(2n)}, Room.ins(), ls, Hp.State.of(m, r, g), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}), Nt.Wd.adr{c},
      Rk.exp.op(Ss.Here{m, r, g, new, old}, Nt.Op.at{}, Rt.L(1n), Rt.L(2n), ls, Nt.Wd.adr{a}, Nt.Wd.num{By.len(bs)}, Some{Nt.Wd.adr{c}}, {==}, {==}, at.op(a, By.len(bs), Sg.fits.less(c, 1n+c, Sg.le.one(c), fits))))) : Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, _)
  room.goes(n, y, fine, q, max, st, ps, m, r, g, new, old, live, a, free, bs, ws, need, fits, w, st1, w4, w5, w6, b, M.le.or(Gc.Regs.end(r), c))
