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
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/arith.bend as A
import ./sim_call.bend as Ssim_ca
import ../../../Shared/proofs/limits.bend as Slimits
import ../../Runtime/proofs/gc_free.bend as Gcf
import ../../Runtime/proofs/gc_num.bend as Gcn
import ../../Runtime/proofs/terms.bend as Te

# Steps of Rt.ensure
# ------------------

# the run r1 of Rt.ensure, which had n steps, is e1; or n was too small
def Args.len(w: Nt.Wd, +a: Nat, +bs: List<&2, Word(8n)>, st1: Nt.Wd, w4: Nt.Wd, w5: Nt.Wd, w6: Nt.Wd, b: Word(8n)) -> List<&2, Nt.Wd>:
  P.Args(w, a, Sd.Name.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(Sd.Name.len(bs), a)}])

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
      Inl{Equal.trans(Nt.Res, r0, i0, e1, e0, (%q : {_ == e1 : Nt.Res}; %f : {_ == e1 : Nt.Res}; t))}
    case Inr{q} Inr{Tuple{t, _}}:
      Inr{(Equal.trans(Nt.Res, r0, i0, Nt.Res.more{}, e0, (%q : {_ == Nt.Res.more{} : Nt.Res}; %f : {_ == Nt.Res.more{} : Nt.Res}; t)), {==})}

def ensure.code(+n: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +linked: Gc.in.of(y, fs), +e: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng) ->
  {En.Ensure(n, e, m, r, g, fs) == Nt.Ins.run(n, Fun.code(Rt.Fun.ensure(y)), [Nt.Wd.adr{e}], Hp.State.of(m, r, g), fs) : Nt.Res}:
  Sr.fn.run(n, Nt.Fn.rt{Rt.Rt.ensure()}, 1n, Fun.code(Rt.Fun.ensure(y)), [Nt.Wd.adr{e}], Hp.State.of(m, r, g), fs, Fu.ensure(y, fs, linked), {==})

def ensure.any(n: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +linked: Gc.in.of(y, fs), +max: Nat, +e: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +e1: Nt.Res, runs: @+p: Nat -> Gc.Runs(p, max, En.Ensure(1n+p, e, m, r, g, fs), e1)) -> Grown(max, n, En.Ensure(n, e, m, r, g, fs), e1):
  match n:
    case 0n:
      +c = Fun.code(Rt.Fun.ensure(y))
      zero.of(max, En.Ensure(0n, e, m, r, g, fs), Nt.Ins.run(0n, c, [Nt.Wd.adr{e}], Hp.State.of(m, r, g), fs), En.Ensure(1n, e, m, r, g, fs), Nt.Ins.run(1n, c, [Nt.Wd.adr{e}], Hp.State.of(m, r, g), fs), e1,
        ensure.code(0n, y, fs, linked, e, m, r, g), ensure.code(1n, y, fs, linked, e, m, r, g), Hp.more(0n, 1n, c, [Nt.Wd.adr{e}], Hp.State.of(m, r, g), fs), runs(0n))
    case 1n+(+p):
      {\{Inl: w2144 => Inl{w2144}; \{Inr: \{Tuple: e2 => lt => Inr{(e2, lt)}; \{}}; \{}}} : @h2: Gc.Runs(p, max, En.Ensure(1n+p, e, m, r, g, fs), e1) -> Grown(max, 1n+p, En.Ensure(1n+p, e, m, r, g, fs), e1)}(runs(p))

# what Rt.ensure does: h, ok and end are the engine, the answer and the end of the memory then
def Grows(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +e: Nat, +fs: List<&2, Nt.Fun>) -> Type:
  Sigma<&1, &1, Hp.Eng, h => Sigma<&1, &1, Bool, ok => Sigma<&1, &1, Nat, end => Sigma<&1, &1,
    Gc.And(Hp.Live(y, q, max, Hp.Regs.ended(r, end), h, new, old), Gc.Alt(Gc.And(K.Yes(ok), Gc.Le(e, end)), Gc.And(K.No(ok), K.Yes(Hp.Lim.is_none(q))))), u =>
      (@+p: Nat -> Gc.Runs(p, max, En.Ensure(1n+p, e, m, r, g, fs), Hp.ret.num(ok, m, r, end, h)))>>>>

def ensure.named(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +e: Nat, +fs: List<&2, Nt.Fun>, h:
  &h: Hp.Eng -> &ok: Bool -> &end: Nat -> Gc.And(Hp.Live(y, q, max, Hp.Regs.ended(r, end), h, new, old), Gc.Alt(Gc.And(K.Yes(ok), Gc.Le(e, end)), Gc.And(K.No(ok), K.Yes(Hp.Lim.is_none(q))))) &
    (@+p: Nat -> Gc.Runs(p, max, Gc.Fn.run(1n+p, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], Hp.State.of(m, r, g), fs),
      Hp.ret.num(ok, m, r, end, h)))) -> Grows(y, q, max, m, r, g, new, old, e, fs):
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

def grown.any(ok: Bool, +x: Ss.Fix, +h: Ss.Here, +k: Ss.Here, +n: Nat, +a: Nat, +bs: List<&2, Word(8n)>, +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +c: Nat, +end: Nat, alt: Gc.Alt(Gc.And(K.Yes(ok), Gc.Le(1n+c, end)), Gc.And(K.No(ok), K.Yes(Hp.Lim.is_none(Ss.Fix.q(x))))), later: Dl.Later(h, k),
  yes: @le: Gc.Le(1n+c, end) -> P.Done(x, k, a, bs, b, n, w6, st1, Rf.Runs(x, n, Rt.Output.put(), P.Args(w, a, Sd.Name.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}, Nt.Wd.num{0n}]), k))) -> Puts(x, h, a, bs, b, n, w6, st1, Then(x, n, P.Args(w, a, Sd.Name.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Ss.Here.state(k)})):
  match ok alt:
    case True{} Inl{Tuple{_, le}}:
      +t3 = P.Args(w, a, Sd.Name.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}])
      -t2: Nt.Res = Nt.Res.ret{Nt.Wd.num{0n}, Ss.Here.state(k)}
      +t1 = P.Args(w, a, Sd.Name.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}, Nt.Wd.num{0n}])
      +ls2 = t3
      +r2 = Rf.Runs(x, n, Rt.Output.put(), t1, k)
      %Equal.sym(Nt.Res, t2, t2, {==}) : Puts(x, h, a, bs, b, n, w6, st1, Then(x, n, ls2, _))
      %Equal.sym(Nt.Res, Then(x, n, ls2, t2), r2, {\{Ss.Here: m2 => r3 => g2 => _ => _ => Sr.run.if(n, False{}, Nt.Test.none{}, Rt.L(9n), Sl.Exp.any(), Rt.Ret(Nt.Status.memory()), Rt.Output.put(), t1, Hp.State.of(m2, r3, g2), Ss.Fix.fs(x), {==}); \{}} : @k22: Ss.Here -> {Then(x, n, t3, Nt.Res.ret{Nt.Wd.num{0n}, Ss.Here.state(k22)}) == Rf.Runs(x, n, Rt.Output.put(), t1, k22) : Nt.Res}}(k)) : Puts(x, h, a, bs, b, n, w6, st1, _)
      Inr{Inr{{\{Tuple: +k3 => \{Tuple: e2 => \{Tuple: live => \{Tuple: two => bytes => (k3, (e2, (live, (Dl.later.trans(h, k, k3, later, two), bytes)))); \{}}; \{}}; \{}}; \{}} : @d2: P.Done(x, k, a, bs, b, n, w6, st1, r2) -> P.Done(x, h, a, bs, b, n, w6, st1, r2)}(yes(le))}}
    case True{} Inr{Tuple{e, _}}:
      K.ft(Puts(x, h, a, bs, b, n, w6, st1, Then(x, n, P.Args(w, a, Sd.Name.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Ss.Here.state(k)})), e)
    case False{} Inl{Tuple{e, _}}:
      K.ff(Puts(x, h, a, bs, b, n, w6, st1, Then(x, n, P.Args(w, a, Sd.Name.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Ss.Here.state(k)})), e)
    case False{} Inr{Tuple{_, none}}:
      +t4 = Nt.Status.memory()
      Inr{Inl{((Ss.Here.state(k), {\{Ss.Here: +m => +r => +g => _ => _ => (+ls = P.Args(w, a, Sd.Name.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}, Nt.Wd.none{}]); (%Sr.run.ret(n, Rt.W(t4), ls, Hp.State.of(m, r, g), Ss.Fix.fs(x), t4, {==}) : {Nt.Ins.run(n, Grown.code(), ls, Hp.State.of(m, r, g), Ss.Fix.fs(x)) == _ : Nt.Res}; Sr.run.if(n, True{}, Nt.Test.none{}, Rt.L(9n), Sl.Exp.any(), Rt.Ret(t4), Rt.Output.put(), ls, Hp.State.of(m, r, g), Ss.Fix.fs(x), {==}))); \{}} : @k2: Ss.Here -> {Then(x, n, P.Args(w, a, Sd.Name.len(bs), st1, w4, w5, w6, b, [Nt.Wd.adr{c}]), Ss.ret.none(k2)) == Nt.Res.ret{t4, Ss.Here.state(k2)} : Nt.Res}}(k)), none)}}

# r1: the run of Rt.ensure
def grow.end(+ok: Bool, +p: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +flats: Ah.Flats(m, max), +a: Nat, +free: {Hp.Regs.free(y, r) == a : Nat}, +bs: List<&2, Word(8n)>, +ws: By.words(bs, m, a), +end: Nat, +i: Hp.Eng,
  facts: Gc.And(Hp.Live(y, q, max, Hp.Regs.ended(r, end), i, new, old), Gc.Alt(Gc.And(K.Yes(ok), Gc.Le(1n+P.To(Sd.Name.len(bs), a), end)), Gc.And(K.No(ok), K.Yes(Hp.Lim.is_none(q))))), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n),
  +r1: Nt.Res, any: Grown(max, p, r1, Hp.ret.num(ok, m, r, end, i))) -> Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, 1n+p, w6, st1, Then(Ss.Fix{y, q, max, st, ps}, 1n+p, Args.len(w, a, bs, st1, w4, w5, w6, b), r1)):
  match facts any:
    case Tuple{+live2, alt} Inl{e}:
      +t1: Ss.Fix = Ss.Fix{y, q, max, st, ps}
      %Equal.sym(Nt.Res, r1, Hp.ret.num(ok, m, r, end, i), e) : Puts(t1, Ss.Here{m, r, g, new, old}, a, bs, b, 1n+p, w6, st1, Then(t1, 1n+p, Args.len(w, a, bs, st1, w4, w5, w6, b), _))
      +r2 = Hp.Regs.ended(r, end)
      +k = {Ss.Here{m, r2, i, new, old} : Ss.Here}
      +same = {{==} : {Ss.Here.state(k) == Hp.State.of(m, r2, i) : Nt.State}}
      %same : Puts(t1, Ss.Here{m, r, g, new, old}, a, bs, b, 1n+p, w6, st1, Then(t1, 1n+p, Args.len(w, a, bs, st1, w4, w5, w6, b), Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), _}))
      grown.any(ok, t1, Ss.Here{m, r, g, new, old}, k, 1n+p, a, bs, w, st1, w4, w5, w6, b, P.To(Sd.Name.len(bs), a), end, alt, (m, (end, (i, ({==}, Ah.keeps.refl(m, new, old))))), le => P.put.done(1n+p, y, fine, q, max, st, ps, m, r2, i, new, old, live2, flats, a, (%free : {Hp.Regs.free(y, r2) == _ : Nat}; Dl.ended.free(y, r, end)), bs, ws, (%Equal.sym(Nat, Gc.Regs.end(r2), end, Dl.ended.end(r, end)) : Gc.Le(1n+P.To(Sd.Name.len(bs), a), _); le), w, st1, w4, w5, w6, b, [Nt.Wd.adr{P.To(Sd.Name.len(bs), a)}, Nt.Wd.num{0n}], Db.put.byte(bs, b, m, a, ws)))
    case Tuple{_, _} Inr{Tuple{e, lt}}:
      %Equal.sym(Nt.Res, r1, Nt.Res.more{}, e) : Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, 1n+p, w6, st1, Then(Ss.Fix{y, q, max, st, ps}, 1n+p, Args.len(w, a, bs, st1, w4, w5, w6, b), _))
      Inl{({==}, lt)}

# LEMMA: the byte b goes after the bytes bs, which are from the address a on
def put.goes(+n: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +flats: Ah.Flats(m, max), +a: Nat, +free: {Hp.Regs.free(y, r) == a : Nat}, +bs: List<&2, Word(8n)>, +ws: By.words(bs, m, a), +bound: Dl.Bound(bs, a, Gc.Regs.end(r)), +need: Need(q, 1n+Sd.Name.len(bs)), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n)) -> Puts(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, n, w6, st1, Rf.Runs(Ss.Fix{y, q, max, st, ps}, n, Put.code(), P.Args(w, a, Sd.Name.len(bs), st1, w4, w5, w6, b, Nil{}), Ss.Here{m, r, g, new, old})):
  +t10 = Gcf.end.cap(y, q, max, r, g, new, old, live)
  +t9 = Rt.Reg(Nt.Reg.end())
  +t8 = P.Args(w, a, Sd.Name.len(bs), st1, w4, w5, w6, b, Nil{})
  +t6: Nt.Wd = Nt.Wd.adr{P.To(Sd.Name.len(bs), a)}
  +t4 = Ss.fs.Fix(y, q, max, st, ps)
  -t3: Ss.Fix = Ss.Fix{y, q, max, st, ps}
  +t2 = Args.len(w, a, bs, st1, w4, w5, w6, b)
  +t1: Ss.Here = Ss.Here{m, r, g, new, old}
  -t7 = Rf.Runs(t3, n, Room.ins(), t2, t1)
  +two = P.to.near(bs, a, Gc.Regs.end(r), (%free : Gc.Le(_, Nat.add(Gc.Regs.end(r), Gc.Regs.end(r))); P.free.two(y, fine, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, live))), bound)
  +fits = Gcf.near.live(y, q, max, r, g, new, old, live, 1n+P.To(Sd.Name.len(bs), a), L.le([P.To(Sd.Name.len(bs), a), Gc.Regs.end(r), Hp.mul.words2(g), U32.to_nat(Gc.Ask.most())], [L.F{L.V{0n}, L.P{L.V{1n}, L.V{1n}}}, L.F{L.V{1n}, L.V{2n}}, L.F{L.V{1n}, L.V{2n}}, L.F{L.C{1n}, L.V{3n}}], L.P{L.C{1n}, L.V{0n}}, L.P{L.V{3n}, L.P{L.V{2n}, L.V{2n}}}, (two, (t10, (t10, (Gcn.lit.le(1, Gc.Ask.most(), {==}), {==}))))))
  %Equal.sym(Nt.Res, Rf.Runs(t3, n, Put.code(), t8, t1), t7, (+c = P.To(Sd.Name.len(bs), a); +ls = t8; Sr.run.let(n, Nt.Exp.op{Nt.Op.at{}, Rt.L(1n), Rt.L(2n)}, Room.ins(), ls, Ss.Here.state(t1), t4, Nt.Wd.adr{c}, Rk.exp.op(t1, Nt.Op.at{}, Rt.L(1n), Rt.L(2n), ls, Nt.Wd.adr{a}, Nt.Wd.num{Sd.Name.len(bs)}, Some{Nt.Wd.adr{c}}, Rk.exp.loc(t1, 1n, ls, Nt.Wd.adr{a}, {==}), Rk.exp.loc(t1, 2n, ls, Nt.Wd.num{Sd.Name.len(bs)}, {==}), (%Equal.sym(Nt.Wd, Nt.Place.adr(Nt.Place.of(Sd.Name.len(bs), a)), t6, {\{Nt.Place: _ => _ => {==}; \{}} : @p2: Nt.Place -> {Nt.Place.adr(p2) == Nt.Wd.adr{Db.Place.a(p2)} : Nt.Wd}}(Nt.Place.of(Sd.Name.len(bs), a))) : {Nt.Wd.fit(_) == Some{t6} : Maybe<&2, Nt.Wd>}; O.fit.yes(t6, Nt.Nat.fits(P.To(Sd.Name.len(bs), a)), Slimits.fits.le(c, 1n+c, A.le.next(c), fits))))))) : Puts(t3, t1, a, bs, b, n, w6, st1, _)
  {\{Inl: ge => (%Equal.sym(Nt.Res, t7, Rf.Runs(t3, n, Grow.ins(), t2, t1), (+ls2 = t2; Sr.run.if(n, False{}, Nt.Test.lt{}, Rt.L(8n), t9, Rt.Output.put(), Grow.ins(), ls2, Hp.State.of(m, r, g), t4, Rk.test.two(t1, Nt.Test.lt{}, Rt.L(8n), t9, ls2, t6, Nt.Wd.adr{Gc.Regs.end(r)}, Some{False{}}, {==}, exp.end(m, r, g, ls2), O.lt.no(P.To(Sd.Name.len(bs), a), Gc.Regs.end(r), ge))))) : Puts(t3, t1, a, bs, b, n, w6, st1, _); Sz.nat(n, n2 => Puts(t3, t1, a, bs, b, n2, w6, st1, Rf.Runs(t3, n2, Grow.ins(), t2, t1)), Inl{({\{Ss.Here: _ => _ => _ => _ => _ => {==}; \{}} : @h2: Ss.Here -> {Rf.Runs(t3, 0n, Grow.ins(), t2, h2) == Nt.Res.more{} : Nt.Res}}(t1), {==})}, +p => (+t5 = En.Ensure(p, 1n+P.To(Sd.Name.len(bs), a), m, r, g, t4); (%Equal.sym(Nt.Res, Rf.Runs(t3, 1n+p, Grow.ins(), t2, t1), Then(t3, 1n+p, t2, t5), (+ls4 = t2; Sr.run.call(p, Rt.Rt.ensure(), [Rt.Plus(Rt.L(8n), Rt.N(1n))], Grown.code(), ls4, Hp.State.of(m, r, g), t4, [Nt.Wd.adr{1n+P.To(Sd.Name.len(bs), a)}], t5, Rk.exps.con(t1, Rt.Plus(Rt.L(8n), Rt.N(1n)), Nil{}, ls4, Nt.Wd.adr{1n+P.To(Sd.Name.len(bs), a)}, Nil{}, O.plus(P.To(Sd.Name.len(bs), a), 1n, fits), Ssim_ca.exps.nil(t1, ls4)), {==}))) : Puts(t3, t1, a, bs, b, 1n+p, w6, st1, _); {\{Tuple: +i => \{Tuple: +ok => \{Tuple: +end => \{Tuple: facts => runs => grow.end(ok, p, y, fine, q, max, st, ps, m, r, g, new, old, live, flats, a, free, bs, ws, end, i, facts, w, st1, w4, w5, w6, b, t5, ensure.any(p, y, t4, Rs.linked(y, q, max, st, ps), max, 1n+P.To(Sd.Name.len(bs), a), m, r, g, Hp.ret.num(ok, m, r, end, i), runs)); \{}}; \{}}; \{}}; \{}} : @s2: Grows(y, q, max, m, r, g, new, old, 1n+P.To(Sd.Name.len(bs), a), t4) -> Puts(t3, t1, a, bs, b, 1n+p, w6, st1, Then(t3, 1n+p, t2, t5))}(ensure.named(y, q, max, m, r, g, new, old, 1n+P.To(Sd.Name.len(bs), a), t4, Hp.ensure(y, fine, t4, Rs.linked(y, q, max, st, ps), q, max, m, r, g, new, old, live, 1n+P.To(Sd.Name.len(bs), a), {\{Gc.Lim.none: live2 => need2 => Inl{{==}}; \{Gc.Lim.most: +l => k => live2 => need2 => (+b2 = Nt.Byte.words(1n+Sd.Name.len(bs)); Inr{(%Equal.sym(Nat, 1n+P.To(Sd.Name.len(bs), a), Nat.add(b2, a), Db.place.next(Sd.Name.len(bs), a)) : Gc.Le(Nat.add(Te.mul.words(y), _), Nat.mul(max, Nt.Page.words())); K.le.trans(Nat.add(Te.mul.words(y), Nat.add(b2, a)), Nat.add(Te.mul.words(y), Nat.add(l, a)), Nat.mul(max, Nt.Page.words()), K.le.mono(Te.mul.words(y), Nat.add(b2, a), Nat.add(l, a), L.le.right(b2, l, a, K.le.trans(b2, 1n+Sd.Name.len(bs), l, words.le(1n+Sd.Name.len(bs)), need2))), (%free : Gc.Le(Nat.add(Te.mul.words(y), Nat.add(l, _)), Nat.mul(max, Nt.Page.words())); Hp.free.le(y, fine, l, k, max, r, g, new, old, live2))))}); \{}}} : @q2: Gc.Lim -> @+live2: Hp.Live(y, q2, max, r, g, new, old) -> @+need2: Need(q2, 1n+Sd.Name.len(bs)) -> Gc.Alt(K.Yes(Hp.Lim.is_none(q2)), Gc.Le(Nat.add(Te.mul.words(y), 1n+P.To(Sd.Name.len(bs), a)), Nat.mul(max, Nt.Page.words())))}(q, live, need)))))))); \{Inr: +lt => (%Equal.sym(Nt.Res, t7, Rf.Runs(t3, n, Rt.Output.put(), t2, t1), (+ls3 = t2; Sr.run.if(n, True{}, Nt.Test.lt{}, Rt.L(8n), t9, Rt.Output.put(), Grow.ins(), ls3, Hp.State.of(m, r, g), t4, Rk.test.two(t1, Nt.Test.lt{}, Rt.L(8n), t9, ls3, t6, Nt.Wd.adr{Gc.Regs.end(r)}, Some{True{}}, {==}, exp.end(m, r, g, ls3), O.lt.yes(P.To(Sd.Name.len(bs), a), Gc.Regs.end(r), lt))))) : Puts(t3, t1, a, bs, b, n, w6, st1, _); Inr{Inr{P.put.done(n, y, fine, q, max, st, ps, m, r, g, new, old, live, flats, a, free, bs, ws, lt, w, st1, w4, w5, w6, b, [t6], Db.put.byte(bs, b, m, a, ws))}}); \{}}} : @o2: Gc.Alt(Gc.Le(Gc.Regs.end(r), P.To(Sd.Name.len(bs), a)), Gc.Le(1n+P.To(Sd.Name.len(bs), a), Gc.Regs.end(r))) -> Puts(t3, t1, a, bs, b, n, w6, st1, t7)}(M.le.or(Gc.Regs.end(r), P.To(Sd.Name.len(bs), a)))
