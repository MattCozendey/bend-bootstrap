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
import ../../../Shared/proofs/split.bend as Sz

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

def ensure.any(n: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +linked: Gc.Funs.in(Rt.Runtime.funs.of(y), fs), +max: Nat, +e: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +e1: Nt.Res, runs: @+p: Nat -> Gc.Runs(p, max, En.Ensure(1n+p, e, m, r, g, fs), e1)) -> Grown(max, n, En.Ensure(n, e, m, r, g, fs), e1):
  match n:
    case 0n:
      +c = Fun.code(Rt.Fun.ensure(y))
      zero.of(max, En.Ensure(0n, e, m, r, g, fs), Nt.Ins.run(0n, c, [Nt.Wd.adr{e}], Hp.State.of(m, r, g), fs), En.Ensure(1n, e, m, r, g, fs), Nt.Ins.run(1n, c, [Nt.Wd.adr{e}], Hp.State.of(m, r, g), fs), e1,
        ensure.code(0n, y, fs, linked, e, m, r, g), ensure.code(1n, y, fs, linked, e, m, r, g), Hp.more(0n, 1n, c, [Nt.Wd.adr{e}], Hp.State.of(m, r, g), fs), runs(0n))
    case 1n+(+p):
      {\{Inl: +w2144 => Inl{w2144}; \{Inr: \{Tuple: e2 => lt => Inr{(e2, lt)}; \{}}; \{}}} : @h2: Gc.Runs(p, max, En.Ensure(1n+p, e, m, r, g, fs), e1) -> Grown(max, 1n+p, En.Ensure(1n+p, e, m, r, g, fs), e1)}(runs(p))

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

def exp.end(+m: List<&2, Nt.Wd>, r: Gc.Regs, +g: Hp.Eng, +ls: List<&2, Nt.Wd>) -> {Nt.State.exp(Hp.State.of(m, r, g), Rt.Reg(Nt.Reg.end()), ls) == Some{Nt.Wd.adr{Gc.Regs.end(r)}} : Maybe<&2, Nt.Wd>}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

# The byte
# --------

# the run r0 of n steps puts the byte b after the bytes bs and goes on with the next round
def Puts(+x: Ss.Fix, +h: Ss.Here, +a: Nat, +bs: List<&2, Word(8n)>, +b: Word(8n), +n: Nat, +w6: Nt.Wd, +st1: Nt.Wd, +r0: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Nat.add(2n, Gc.Steps(Ss.Fix.max(x))), n, r0), Gc.Alt(Ds.Ends.full(x, r0), P.Done(x, h, a, bs, b, n, w6, st1, r0)))

def grown.any(ok: Bool, +x: Ss.Fix, +h: Ss.Here, +k: Ss.Here, +n: Nat, +a: Nat, +bs: List<&2, Word(8n)>, +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +c: Nat, +end: Nat, alt: Gc.Alt(Gc.And({ok == True{} : Bool}, Gc.Le(1n+c, end)), Gc.And({ok == False{} : Bool}, {Hp.Lim.is_none(Ss.Fix.q(x)) == True{} : Bool})), later: Dl.Later(h, k),
  yes: @le: Gc.Le(1n+c, end) -> P.Done(x, k, a, bs, b, n, w6, st1, Rf.Runs(x, n, Rt.Output.put(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}, Nt.Wd.num{0n}]), k))) -> Puts(x, h, a, bs, b, n, w6, st1, Then(x, n, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Ss.Here.state(k)})):
  match ok alt:
    case True{} Inl{Tuple{_, le}}:
      +ls2 = P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}])
      +r2 = Rf.Runs(x, n, Rt.Output.put(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}, Nt.Wd.num{0n}]), k)
      %Equal.sym(Nt.Res, Nt.Res.ret{Nt.Wd.num{0n}, Ss.Here.state(k)}, Nt.Res.ret{Nt.Wd.num{0n}, Ss.Here.state(k)}, {==}) : Puts(x, h, a, bs, b, n, w6, st1, Then(x, n, ls2, _))
      %Equal.sym(Nt.Res, Then(x, n, ls2, Nt.Res.ret{Nt.Wd.num{0n}, Ss.Here.state(k)}), r2, {\{Ss.Here: +m2 => +r3 => +g2 => _ => _ => Sr.run.if(n, False{}, Nt.Test.none{}, Rt.L(9n), Sl.Exp.any(), Rt.Ret(Nt.Status.memory()), Rt.Output.put(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}, Nt.Wd.num{0n}]), Hp.State.of(m2, r3, g2), Ss.Fix.fs(x), {==}); \{}} : @k22: Ss.Here -> {Then(x, n, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Nt.Res.ret{Nt.Wd.num{0n}, Ss.Here.state(k22)}) == Rf.Runs(x, n, Rt.Output.put(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}, Nt.Wd.num{0n}]), k22) : Nt.Res}}(k)) : Puts(x, h, a, bs, b, n, w6, st1, _)
      Inr{Inr{{\{Tuple: +k3 => \{Tuple: e2 => \{Tuple: live => \{Tuple: +two => bytes => (k3, (e2, (live, (Dl.later.trans(h, k, k3, later, two), bytes)))); \{}}; \{}}; \{}}; \{}} : @d2: P.Done(x, k, a, bs, b, n, w6, st1, r2) -> P.Done(x, h, a, bs, b, n, w6, st1, r2)}(yes(le))}}
    case True{} Inr{Tuple{e, _}}:
      K.ft(Puts(x, h, a, bs, b, n, w6, st1, Then(x, n, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Ss.Here.state(k)})), e)
    case False{} Inl{Tuple{e, _}}:
      K.ff(Puts(x, h, a, bs, b, n, w6, st1, Then(x, n, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Ss.Here.state(k)})), e)
    case False{} Inr{Tuple{_, none}}:
      Inr{Inl{((Ss.Here.state(k), {\{Ss.Here: +m => +r => +g => _ => _ => (+ls = P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}, Nt.Wd.none{}]); Equal.trans(Nt.Res, Nt.Ins.run(n, Grown.code(), ls, Hp.State.of(m, r, g), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Ret(Nt.Status.memory()), ls, Hp.State.of(m, r, g), Ss.Fix.fs(x)), Nt.Res.ret{Nt.Status.memory(), Hp.State.of(m, r, g)}, Sr.run.if(n, True{}, Nt.Test.none{}, Rt.L(9n), Sl.Exp.any(), Rt.Ret(Nt.Status.memory()), Rt.Output.put(), ls, Hp.State.of(m, r, g), Ss.Fix.fs(x), {==}), Sr.run.ret(n, Rt.W(Nt.Status.memory()), ls, Hp.State.of(m, r, g), Ss.Fix.fs(x), Nt.Status.memory(), {==}))); \{}} : @k2: Ss.Here -> {Then(x, n, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Nt.Res.ret{Nt.Wd.none{}, Ss.Here.state(k2)}) == Nt.Res.ret{Nt.Status.memory(), Ss.Here.state(k2)} : Nt.Res}}(k)), none)}}

# r1: the run of Rt.ensure
def grow.end(+ok: Bool, +p: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +flats: Ah.Flats(m, max), +a: Nat, +free: {Hp.Regs.free(y, r) == a : Nat}, +bs: List<&2, Word(8n)>, +ws: By.words(bs, m, a), +end: Nat, +i: Hp.Eng,
  facts: Gc.And(Hp.Live(y, q, max, Hp.Regs.ended(r, end), i, new, old), Gc.Alt(Gc.And({ok == True{} : Bool}, Gc.Le(1n+P.To(By.len(bs), a), end)), Gc.And({ok == False{} : Bool}, {Hp.Lim.is_none(q) == True{} : Bool}))), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n),
  +r1: Nt.Res, any: Grown(max, p, r1, Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end), i)})) -> Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, 1n+p, w6, st1, Then(Ss.Fix{y, q, max, st, ps}, 1n+p, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), r1)):
  match facts any:
    case Tuple{+live2, alt} Inl{e}:
      %Equal.sym(Nt.Res, r1, Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end), i)}, e) : Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, 1n+p, w6, st1, Then(Ss.Fix{y, q, max, st, ps}, 1n+p, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), _))
      +r2 = Hp.Regs.ended(r, end)
      +k = {Ss.Here{m, r2, i, new, old} : Ss.Here}
      +same = {{==} : {Ss.Here.state(k) == Hp.State.of(m, r2, i) : Nt.State}}
      %same : Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, 1n+p, w6, st1, Then(Ss.Fix{y, q, max, st, ps}, 1n+p, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), _}))
      grown.any(ok, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, k, 1n+p, a, bs, w, st1, w4, w5, w6, b, P.To(By.len(bs), a), end, alt, (m, (end, (i, ({==}, Ah.keeps.refl(m, new, old))))), le => P.put.done(1n+p, y, fine, q, max, st, ps, m, r2, i, new, old, live2, flats, a, Equal.trans(Nat, Hp.Regs.free(y, r2), Hp.Regs.free(y, r), a, Dl.ended.free(y, r, end), free), bs, ws, (%Equal.sym(Nat, Gc.Regs.end(r2), end, Dl.ended.end(r, end)) : Gc.Le(1n+P.To(By.len(bs), a), _); le), w, st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}, Nt.Wd.num{0n}], Db.put.byte(bs, b, m, a, ws)))
    case Tuple{_, _} Inr{Tuple{e, lt}}:
      %Equal.sym(Nt.Res, r1, Nt.Res.more{}, e) : Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, 1n+p, w6, st1, Then(Ss.Fix{y, q, max, st, ps}, 1n+p, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), _))
      Inl{({==}, lt)}

# LEMMA: the byte b goes after the bytes bs, which are from the address a on
def put.goes(+n: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +flats: Ah.Flats(m, max), +a: Nat, +free: {Hp.Regs.free(y, r) == a : Nat}, +bs: List<&2, Word(8n)>, +ws: By.words(bs, m, a), +bound: Dl.Bound(bs, a, Gc.Regs.end(r)), +need: Need(q, 1n+By.len(bs)), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n)) -> Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, Rf.Runs(Ss.Fix{y, q, max, st, ps}, n, Put.code(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, Nil{}), Ss.Here{m, r, g, new, old})):
  +two = P.to.near(bs, a, Gc.Regs.end(r), (%free : Gc.Le(_, Nat.add(Gc.Regs.end(r), Gc.Regs.end(r))); P.free.two(y, fine, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, live))), bound)
  +fits = P.to.fits(y, q, max, r, g, new, old, live, P.To(By.len(bs), a), two)
  %Equal.sym(Nt.Res, Rf.Runs(Ss.Fix{y, q, max, st, ps}, n, Put.code(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, Nil{}), Ss.Here{m, r, g, new, old}), Rf.Runs(Ss.Fix{y, q, max, st, ps}, n, Room.ins(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old}), (+c = P.To(By.len(bs), a); +ls = P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, Nil{}); Sr.run.let(n, Nt.Exp.op{Nt.Op.at{}, Rt.L(1n), Rt.L(2n)}, Room.ins(), ls, Ss.Here.state(Ss.Here{m, r, g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}), Nt.Wd.adr{c}, Rk.exp.op(Ss.Here{m, r, g, new, old}, Nt.Op.at{}, Rt.L(1n), Rt.L(2n), ls, Nt.Wd.adr{a}, Nt.Wd.num{By.len(bs)}, Some{Nt.Wd.adr{c}}, Rk.exp.loc(Ss.Here{m, r, g, new, old}, 1n, ls, Nt.Wd.adr{a}, {==}), Rk.exp.loc(Ss.Here{m, r, g, new, old}, 2n, ls, Nt.Wd.num{By.len(bs)}, {==}), (%Equal.sym(Nt.Wd, Nt.Place.adr(Nt.Place.of(By.len(bs), a)), Nt.Wd.adr{P.To(By.len(bs), a)}, {\{Nt.Place: _ => _ => {==}; \{}} : @p2: Nt.Place -> {Nt.Place.adr(p2) == Nt.Wd.adr{Db.Place.a(p2)} : Nt.Wd}}(Nt.Place.of(By.len(bs), a))) : {Nt.Wd.fit(_) == Some{Nt.Wd.adr{P.To(By.len(bs), a)}} : Maybe<&2, Nt.Wd>}; O.fit.yes(Nt.Wd.adr{P.To(By.len(bs), a)}, Nt.Nat.fits(P.To(By.len(bs), a)), Sg.fits.less(c, 1n+c, Sg.le.one(c), fits))))))) : Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, _)
  {\{Inl: +ge => (%Equal.sym(Nt.Res, Rf.Runs(Ss.Fix{y, q, max, st, ps}, n, Room.ins(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old}), Rf.Runs(Ss.Fix{y, q, max, st, ps}, n, Grow.ins(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old}), (+ls2 = P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]); Sr.run.if(n, False{}, Nt.Test.lt{}, Rt.L(8n), Rt.Reg(Nt.Reg.end()), Rt.Output.put(), Grow.ins(), ls2, Hp.State.of(m, r, g), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}), Rk.test.two(Ss.Here{m, r, g, new, old}, Nt.Test.lt{}, Rt.L(8n), Rt.Reg(Nt.Reg.end()), ls2, Nt.Wd.adr{P.To(By.len(bs), a)}, Nt.Wd.adr{Gc.Regs.end(r)}, Some{False{}}, {==}, exp.end(m, r, g, ls2), O.lt.no(P.To(By.len(bs), a), Gc.Regs.end(r), ge))))) : Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, _); Sz.nat(n, n2 => Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n2, w6, st1, Rf.Runs(Ss.Fix{y, q, max, st, ps}, n2, Grow.ins(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old})), Inl{({\{Ss.Here: _ => _ => _ => _ => _ => {==}; \{}} : @h2: Ss.Here -> {Rf.Runs(Ss.Fix{y, q, max, st, ps}, 0n, Grow.ins(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), h2) == Nt.Res.more{} : Nt.Res}}(Ss.Here{m, r, g, new, old}), {==})}, +p => (%Equal.sym(Nt.Res, Rf.Runs(Ss.Fix{y, q, max, st, ps}, 1n+p, Grow.ins(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old}), Then(Ss.Fix{y, q, max, st, ps}, 1n+p, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), En.Ensure(p, 1n+P.To(By.len(bs), a), m, r, g, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}))), (+ls4 = P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]); Sr.run.call(p, Rt.Rt.ensure(), [Rt.Plus(Rt.L(8n), Rt.N(1n))], Grown.code(), ls4, Hp.State.of(m, r, g), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}), [Nt.Wd.adr{1n+P.To(By.len(bs), a)}], En.Ensure(p, 1n+P.To(By.len(bs), a), m, r, g, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})), Rk.exps.con(Ss.Here{m, r, g, new, old}, Rt.Plus(Rt.L(8n), Rt.N(1n)), Nil{}, ls4, Nt.Wd.adr{1n+P.To(By.len(bs), a)}, Nil{}, O.plus(P.To(By.len(bs), a), 1n, fits), Rk.exps.nil(Ss.Here{m, r, g, new, old}, ls4)), {==}))) : Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, 1n+p, w6, st1, _); {\{Tuple: +i => \{Tuple: +ok => \{Tuple: +end => \{Tuple: facts => runs => grow.end(ok, p, y, fine, q, max, st, ps, m, r, g, new, old, live, flats, a, free, bs, ws, end, i, facts, w, st1, w4, w5, w6, b, En.Ensure(p, 1n+P.To(By.len(bs), a), m, r, g, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})), ensure.any(p, y, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}), Rs.linked(y, q, max, st, ps), max, 1n+P.To(By.len(bs), a), m, r, g, Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end), i)}, runs)); \{}}; \{}}; \{}}; \{}} : @s2: Grows(y, q, max, m, r, g, new, old, 1n+P.To(By.len(bs), a), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})) -> Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, 1n+p, w6, st1, Then(Ss.Fix{y, q, max, st, ps}, 1n+p, P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), En.Ensure(p, 1n+P.To(By.len(bs), a), m, r, g, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}))))}(ensure.named(y, q, max, m, r, g, new, old, 1n+P.To(By.len(bs), a), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}), Hp.ensure(y, fine, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}), Rs.linked(y, q, max, st, ps), q, max, m, r, g, new, old, live, 1n+P.To(By.len(bs), a), {\{Gc.Lim.none: +live2 => +need2 => Inl{{==}}; \{Gc.Lim.most: +l => +k => +live2 => +need2 => (+b2 = Nt.Byte.words(1n+By.len(bs)); Inr{(%Equal.sym(Nat, 1n+P.To(By.len(bs), a), Nat.add(b2, a), Db.place.next(By.len(bs), a)) : Gc.Le(Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), _), Nat.mul(max, Nt.Page.words())); K.le.trans(Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), Nat.add(b2, a)), Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), Nat.add(l, a)), Nat.mul(max, Nt.Page.words()), K.le.mono(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), Nat.add(b2, a), Nat.add(l, a), L.le.right(b2, l, a, K.le.trans(b2, 1n+By.len(bs), l, words.le(1n+By.len(bs)), need2))), (%free : Gc.Le(Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), Nat.add(l, _)), Nat.mul(max, Nt.Page.words())); Hp.free.le(y, fine, l, k, max, r, g, new, old, live2))))}); \{}}} : @q2: Gc.Lim -> @+live2: Hp.Live(y, q2, max, r, g, new, old) -> @+need2: Need(q2, 1n+By.len(bs)) -> Gc.Alt({Hp.Lim.is_none(q2) == True{} : Bool}, Gc.Le(Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), 1n+P.To(By.len(bs), a)), Nat.mul(max, Nt.Page.words())))}(q, live, need))))))); \{Inr: +lt => (%Equal.sym(Nt.Res, Rf.Runs(Ss.Fix{y, q, max, st, ps}, n, Room.ins(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old}), Rf.Runs(Ss.Fix{y, q, max, st, ps}, n, Rt.Output.put(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old}), (+ls3 = P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]); Sr.run.if(n, True{}, Nt.Test.lt{}, Rt.L(8n), Rt.Reg(Nt.Reg.end()), Rt.Output.put(), Grow.ins(), ls3, Hp.State.of(m, r, g), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}), Rk.test.two(Ss.Here{m, r, g, new, old}, Nt.Test.lt{}, Rt.L(8n), Rt.Reg(Nt.Reg.end()), ls3, Nt.Wd.adr{P.To(By.len(bs), a)}, Nt.Wd.adr{Gc.Regs.end(r)}, Some{True{}}, {==}, exp.end(m, r, g, ls3), O.lt.yes(P.To(By.len(bs), a), Gc.Regs.end(r), lt))))) : Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, _); Inr{Inr{P.put.done(n, y, fine, q, max, st, ps, m, r, g, new, old, live, flats, a, free, bs, ws, lt, w, st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}], Db.put.byte(bs, b, m, a, ws))}}); \{}}} : @o2: Gc.Alt(Gc.Le(Gc.Regs.end(r), P.To(By.len(bs), a)), Gc.Le(1n+P.To(By.len(bs), a), Gc.Regs.end(r))) -> Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, Rf.Runs(Ss.Fix{y, q, max, st, ps}, n, Room.ins(), P.Args(w, a, By.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(By.len(bs), a)}]), Ss.Here{m, r, g, new, old}))}(M.le.or(Gc.Regs.end(r), P.To(By.len(bs), a)))
