# selection: one byte more in the output
# ======================================
#
# Rt.output has a byte in its local 7. It makes the memory reach the word of the byte, puts the
# byte there, and calls itself for the rest.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_lin.bend as L
import ../../Runtime/proofs/gc_mem.bend as M
import ../../Runtime/proofs/gc_num.bend as Nu
import ../../Runtime/proofs/gc_fits.bend as Ft
import ../../Runtime/proofs/gc_write.bend as Wr
import ../../Runtime/proofs/gc_free.bend as Fr
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./sim_spec.bend as Ss
import ./sim_run.bend as Sr
import ./sim_good.bend as Sg
import ./rt_fields.bend as Rf
import ./turn_bytes.bend as By
import ./done_bytes.bend as Db
import ./done_later.bend as Dl
import ./sim_heap.bend as Sh
import ./rt_kit.bend as Rk

# Addresses
# ---------

# the address of the word that the byte after n bytes is in
def To(+n: Nat, +a: Nat) -> Nat:
  Db.Place.a(Nt.Place.of(n, a))

def to.most(n: Nat, +a: Nat) -> Gc.Le(Db.Place.a(Nt.Place.of(n, a)), Nat.add(Nt.Byte.words(n), a)):
  match n:
    case 0n:
      K.le.refl(a)
    case 1n:
      K.le.succ(a, a, K.le.refl(a))
    case 2n:
      K.le.succ(a, a, K.le.refl(a))
    case 3n:
      K.le.succ(a, a, K.le.refl(a))
    case 4n:
      K.le.succ(a, a, K.le.refl(a))
    case 5n:
      K.le.succ(a, a, K.le.refl(a))
    case 6n:
      K.le.succ(a, a, K.le.refl(a))
    case 7n:
      K.le.succ(a, a, K.le.refl(a))
    case 8n+(+p):
      %K.add.succ(Nt.Byte.words(p), a) : Gc.Le(Db.Place.a(Nt.Place.of(p, 1n+a)), _)
      to.most(p, 1n+a)

def free.two(+y: Rt.Layout, +fine: Gc.Layout.fine(y), r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fit: Gc.Regs.fit(y, r, new, old)) -> Gc.Le(Hp.Regs.free(y, r), Nat.add(Gc.Regs.end(r), Gc.Regs.end(r))):
  match r fit:
    case Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} Inl{near}:
      (_, (_, (_, (_, te)))) = near
      +rs = {Gc.Regs{hp, lim, from, to, top, full, end, next} : Gc.Regs}
      %Equal.sym(Nat, Hp.Regs.free(y, rs), top, Fr.free.of(y, rs, True{}, Wr.small.yes(y, rs, new, old, near))) : Gc.Le(_, Nat.add(end, end))
      K.le.trans(top, end, Nat.add(end, end), te, K.le.add(end, end))
    case Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} Inr{far}:
      (_, (_, (_, (hl, le)))) = far
      +rs = {Gc.Regs{hp, lim, from, to, top, full, end, next} : Gc.Regs}
      %Equal.sym(Nat, Hp.Regs.free(y, rs), Nat.add(Rt.Layout.spare(y), hp), Fr.free.of(y, rs, False{}, Wr.small.no(y, fine, rs, new, old, far))) : Gc.Le(_, Nat.add(end, end))
      L.lin([Rt.Layout.spare(y), hp, lim, end], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{3n}, L.V{3n}}, [L.F{L.V{1n}, L.P{L.V{0n}, L.V{2n}}}, L.F{L.P{L.V{0n}, L.V{2n}}, L.V{3n}}, L.F{L.P{L.V{0n}, L.V{2n}}, L.V{3n}}], (hl, (le, (le, Unit{}))), {==})

def to.near(bs: List<&2, Word(8n)>, +a: Nat, +end: Nat, +two: Gc.Le(a, Nat.add(end, end)), bound: Dl.Bound(bs, a, end)) -> Gc.Le(To(By.len(bs), a), Nat.add(end, end)):
  match bs:
    case Nil{}:
      two
    case Con{_, +rest}:
      K.le.trans(To(1n+By.len(rest), a), Nat.add(Nt.Byte.words(1n+By.len(rest)), a), Nat.add(end, end), to.most(1n+By.len(rest), a), K.le.trans(Nat.add(Nt.Byte.words(1n+By.len(rest)), a), end, Nat.add(end, end), bound, K.le.add(end, end)))

# Sums are compared for any numbers: Bend would count up to a large one
def near.sum(+p: Nat, +end: Nat, +cap: Nat, +ask: Nat, a: Gc.Le(p, Nat.add(end, end)), +b: Gc.Le(end, cap), c: Gc.Le(1n, ask)) -> Gc.Le(1n+p, Nat.add(ask, Nat.add(cap, cap))):
  L.lin([p, end, cap, ask], L.P{L.C{1n}, L.V{0n}}, L.P{L.V{3n}, L.P{L.V{2n}, L.V{2n}}}, [L.F{L.V{0n}, L.P{L.V{1n}, L.V{1n}}}, L.F{L.V{1n}, L.V{2n}}, L.F{L.V{1n}, L.V{2n}}, L.F{L.C{1n}, L.V{3n}}], (a, (b, (b, (c, Unit{})))), {==})

def one.le(+k: U32, h: {U32.is_le(1, k) == True{} : Bool}) -> Gc.Le(1n, U32.to_nat(k)):
  Nu.lit.le(1, k, h)

# the word after this one has an address of 32 bits
def to.fits(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +p: Nat, +two: Gc.Le(p, Nat.add(Gc.Regs.end(r), Gc.Regs.end(r)))) -> {Nt.Nat.fits(1n+p) == True{} : Bool}:
  Fr.near.live(y, q, max, r, g, new, old, live, 1n+p,
    near.sum(p, Gc.Regs.end(r), Nat.mul(Hp.Eng.max(g), Nt.Page.words()), U32.to_nat(Gc.Ask.most()), two, Fr.end.cap(y, q, max, r, g, new, old, live), one.le(Gc.Ask.most(), {==})))

# the memory has fewer than 2^32 bytes
def to.eight(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +p: Nat, +lt: Gc.Le(1n+p, Gc.Regs.end(r))) -> {Nt.Nat.fits8(p) == True{} : Bool}:
  Ft.eight(p, Nat.mul(Hp.Eng.max(g), Nt.Page.words()), Fr.cap(y, q, max, r, g, new, old, live), K.le.trans(1n+p, Gc.Regs.end(r), Nat.mul(Hp.Eng.max(g), Nt.Page.words()), lt, Fr.end.cap(y, q, max, r, g, new, old, live)))

def count.le(+n: Nat, a: Nat, low: Gc.Le(1n, a)) -> Gc.Le(1n+n, Db.eight(To(n, a))):
  match a:
    case 0n:
      K.ff(Gc.Le(1n+n, Db.eight(To(n, 0n))), low)
    case 1n+(+b):
      K.le.trans(1n+n, Nat.add(Db.eight(b), 1n+n), Db.eight(To(n, 1n+b)), L.le.up(Db.eight(b), 1n+n), Db.place.count(n, b))

# the count of the bytes fits, when the last one is in the memory
def count.fits(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +n: Nat, +a: Nat, +low: Gc.Le(1n, a), +lt: Gc.Le(1n+To(n, a), Gc.Regs.end(r))) -> {Nt.Nat.fits(1n+n) == True{} : Bool}:
  Sg.fits.less(1n+n, Db.eight(To(n, a)), count.le(n, a, low), to.eight(y, q, max, r, g, new, old, live, To(n, a), lt))

# Locals
# ------

# the locals after the word of a byte, and those that come later
def Args(+w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +tl: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  Con{w, Con{Nt.Wd.adr{a}, Con{Nt.Wd.num{n}, Con{st1, Con{w4, Con{w5, Con{w6, Con{Nt.Wd.word{8n, b}, tl}}}}}}}}

# the words for the next round
def Next(+w6: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd) -> List<&2, Nt.Wd>:
  [w6, Nt.Wd.adr{a}, Nt.Wd.num{n}, st1]

# the next round, which takes one step for the call
def Round(+x: Ss.Fix, n: Nat, +ws: List<&2, Nt.Wd>, +h: Ss.Here) -> Nt.Res:
  match n:
    case 0n:
      Nt.Res.more{}
    case 1n+(+p):
      Ss.Helper.run(x, p, Rt.Rt.output(), ws, h)

def Go.exps() -> List<&2, Nt.Exp>:
  [Rt.L(6n), Rt.L(1n), Nt.Exp.op{Nt.Op.add{}, Rt.L(2n), Rt.N(1n)}, Rt.L(3n)]

def exps.next(+w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +tl: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, fits: {Nt.Nat.fits(1n+n) == True{} : Bool}) ->
  {Nt.State.exps(Hp.State.of(m, r, g), Go.exps(), Args(w, a, n, st1, w4, w5, w6, b, tl)) == Some{Next(w6, a, 1n+n, st1)} : Maybe<&2, List<&2, Nt.Wd>>}:
  %Equal.sym(Bool, Nt.Nat.fits(1n+n), True{}, fits) : {Nt.Wds.cons(Some{w6}, Nt.Wds.cons(Some{Nt.Wd.adr{a}}, Nt.Wds.cons(Nt.Op.fit(_, Nt.Wd.num{1n+n}), Nt.Wds.cons(Some{st1}, Some{Nil{}})))) == Some{Next(w6, a, 1n+n, st1)} : Maybe<&2, List<&2, Nt.Wd>>}
  {==}

def Go.ins() -> Nt.Ins:
  Rt.Go(Rt.Rt.output(), Go.exps())

def go.run(p0: Nat, +x: Ss.Fix, +w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +tl: List<&2, Nt.Wd>, h: Ss.Here, +fits: {Nt.Nat.fits(1n+n) == True{} : Bool}) ->
  {Rf.Runs(x, p0, Go.ins(), Args(w, a, n, st1, w4, w5, w6, b, tl), h) == Round(x, p0, Next(w6, a, 1n+n, st1), h) : Nt.Res}:
  match p0 h:
    case 0n Ss.Here{_, _, _, _, _}:
      {==}
    case 1n+(+p) Ss.Here{+m, +r, +g, _, _}:
      Sr.run.jump(p, Nt.Fn.rt{Rt.Rt.output()}, Go.exps(), Args(w, a, n, st1, w4, w5, w6, b, tl), Hp.State.of(m, r, g), Ss.Fix.fs(x), Next(w6, a, 1n+n, st1), exps.next(w, a, n, st1, w4, w5, w6, b, tl, m, r, g, fits))

# The write
# ---------

def res.state(-s: Maybe<&2, Nt.State>, -t: Nt.State, -f: Nt.State -> Nt.Res, e: {s == Some{t} : Maybe<&2, Nt.State>}) -> {Nt.Res.state(s, f) == f(t) : Nt.Res}:
  %Equal.sym(Maybe<&2, Nt.State>, s, Some{t}, e) : {Nt.Res.state(_, f) == f(t) : Nt.Res}
  {==}

def put.run(p0: Nat, +x: Ss.Fix, +w: Nt.Wd, +a: Nat, +n: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +tl: List<&2, Nt.Wd>, h: Ss.Here, +k: Ss.Here, e: {Nt.State.put(Ss.Here.state(h), Nt.Place.of(n, a), b) == Some{Ss.Here.state(k)} : Maybe<&2, Nt.State>}) ->
  {Rf.Runs(x, p0, Rt.Output.put(), Args(w, a, n, st1, w4, w5, w6, b, tl), h) == Rf.Runs(x, p0, Go.ins(), Args(w, a, n, st1, w4, w5, w6, b, tl), k) : Nt.Res}:
  match p0 h:
    case 0n Ss.Here{+m, +r, +g, _, _}:
      res.state(Nt.State.put(Hp.State.of(m, r, g), Nt.Place.of(n, a), b), Ss.Here.state(k), s2 => Nt.Ins.run(0n, Go.ins(), Args(w, a, n, st1, w4, w5, w6, b, tl), s2, Ss.Fix.fs(x)), e)
    case 1n+(+p) Ss.Here{+m, +r, +g, _, _}:
      res.state(Nt.State.put(Hp.State.of(m, r, g), Nt.Place.of(n, a), b), Ss.Here.state(k), s2 => Nt.Ins.run(1n+p, Go.ins(), Args(w, a, n, st1, w4, w5, w6, b, tl), s2, Ss.Fix.fs(x)), e)

def put.state(p: Nt.Place, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +m: List<&2, Nt.Wd>, +b: Word(8n), +v: Nt.Wd, raw: {Nt.Raw.put(Db.Place.i(p), Nt.Mem.get(m, Db.Place.a(p)), b) == Some{v} : Maybe<&2, Nt.Wd>}, +lt: Gc.Le(1n+Db.Place.a(p), Gc.Regs.end(r)), +low: Gc.Le(4n, Db.Place.a(p))) ->
  {Nt.State.put(Hp.State.of(m, r, g), p, b) == Some{Hp.State.of(Nt.Wds.set(m, Db.Place.a(p), v), r, g)} : Maybe<&2, Nt.State>}:
  match p:
    case Nt.Place{+c, +i}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Raw.put(i, Nt.Mem.get(m, c), b), Some{v}, raw) : {Nt.State.put.of(_, Hp.State.of(m, r, g), c) == Some{Hp.State.of(Nt.Wds.set(m, c, v), r, g)} : Maybe<&2, Nt.State>}
      Hp.store(y, q, max, m, r, g, new, old, live, c, v, M.lt.of(c, Gc.Regs.end(r), lt), Rk.not.flat(c, low))

def bound.snoc(bs: List<&2, Word(8n)>, +b: Word(8n), +a: Nat, +end: Nat, h: Gc.Le(Nat.add(Nt.Byte.words(1n+By.len(bs)), a), end)) -> Dl.Bound(Db.snoc(bs, b), a, end):
  match bs:
    case Nil{}:
      h
    case Con{_, +rest}:
      %Equal.sym(Nat, By.len(Db.snoc(rest, b)), 1n+By.len(rest), Db.snoc.len(rest, b)) : Gc.Le(Nat.add(Nt.Byte.words(1n+_), a), end)
      h

# after the byte b comes the next round, in the heap k
def Done(+x: Ss.Fix, +h: Ss.Here, +a: Nat, +bs: List<&2, Word(8n)>, +b: Word(8n), +n: Nat, +w6: Nt.Wd, +st1: Nt.Wd, +r0: Nt.Res) -> Data:
  Hp.Ex(Ss.Here, k => Gc.And({r0 == Round(x, n, Next(w6, a, 1n+By.len(bs), st1), k) : Nt.Res}, Gc.And(Ss.Here.live(x, k), Gc.And(Dl.Later(h, k), Dl.Here.bytes(k, a, Db.snoc(bs, b))))))

def put.done(+p0: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +flats: Ah.Flats(m, max), +a: Nat, +free: {Hp.Regs.free(y, r) == a : Nat}, +bs: List<&2, Word(8n)>, +ws: By.words(bs, m, a), +lt: Gc.Le(1n+To(By.len(bs), a), Gc.Regs.end(r)), +w: Nt.Wd, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +b: Word(8n), +tl: List<&2, Nt.Wd>,
  put: Db.Put(Nt.Place.of(By.len(bs), a), b, m, Db.snoc(bs, b), a)) -> Done(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, a, bs, b, p0, w6, st1, Rf.Runs(Ss.Fix{y, q, max, st, ps}, p0, Rt.Output.put(), Args(w, a, By.len(bs), st1, w4, w5, w6, b, tl), Ss.Here{m, r, g, new, old})):
  match put:
    case Tuple{+v, Tuple{+raw, words}}:
      +n = By.len(bs)
      +c = To(n, a)
      +fit = Wr.live.fit(y, q, max, r, g, new, old, live)
      +from = {(%Equal.sym(Nat, Hp.Regs.free(y, r), a, free) : Gc.Le(_, c); Db.place.low(n, a)) : Gc.Le(Hp.Regs.free(y, r), c)}
      +low = {L.fst(Gc.Le(4n, a), Gc.And(Hp.Spots.apart(new, a, 1n), Hp.Spots.apart(old, a, 1n)), Hp.apart.free(y, fine, r, new, old, fit, a, 1n, (%Equal.sym(Nat, Hp.Regs.free(y, r), a, free) : Gc.Le(_, a); K.le.refl(a)))) : Gc.Le(4n, a)}
      +ap = Hp.apart.free(y, fine, r, new, old, fit, c, 1n, from)
      +c4 = {L.fst(Gc.Le(4n, c), Gc.And(Hp.Spots.apart(new, c, 1n), Hp.Spots.apart(old, c, 1n)), ap) : Gc.Le(4n, c)}
      +ab = L.snd(Gc.Le(4n, c), Gc.And(Hp.Spots.apart(new, c, 1n), Hp.Spots.apart(old, c, 1n)), ap)
      +n2 = Nt.Wds.set(m, c, v)
      +fits = count.fits(y, q, max, r, g, new, old, live, n, a, K.le.trans(1n, 4n, a, {==}, low), lt)
      +k = {Ss.Here{n2, r, g, new, old} : Ss.Here}
      (k, (Equal.trans(Nt.Res, Rf.Runs(Ss.Fix{y, q, max, st, ps}, p0, Rt.Output.put(), Args(w, a, By.len(bs), st1, w4, w5, w6, b, tl), Ss.Here{m, r, g, new, old}), Rf.Runs(Ss.Fix{y, q, max, st, ps}, p0, Go.ins(), Args(w, a, By.len(bs), st1, w4, w5, w6, b, tl), k), Round(Ss.Fix{y, q, max, st, ps}, p0, Next(w6, a, 1n+By.len(bs), st1), k),
          put.run(p0, Ss.Fix{y, q, max, st, ps}, w, a, By.len(bs), st1, w4, w5, w6, b, tl, Ss.Here{m, r, g, new, old}, k, put.state(Nt.Place.of(n, a), y, q, max, r, g, new, old, live, m, b, v, raw, lt, c4)),
          go.run(p0, Ss.Fix{y, q, max, st, ps}, w, a, By.len(bs), st1, w4, w5, w6, b, tl, k, fits)),
        (Sh.live.in(y, q, max, st, ps, n2, r, g, new, old, live, Ah.flats.put([v], m, c, max, c4, flats)), ((n2, (Gc.Regs.end(r), (g, (Equal.cong(Gc.Regs, Ss.Here, s => Ss.Here{n2, s, g, new, old}, r, Hp.Regs.ended(r, Gc.Regs.end(r)), Dl.ended.self(r)),
          Ah.put(m, new, old, [v], c, L.fst(Gc.Le(4n, c), Gc.And(Hp.Spots.apart(new, c, 1n), Hp.Spots.apart(old, c, 1n)), ap), L.fst(Hp.Spots.apart(new, c, 1n), Hp.Spots.apart(old, c, 1n), ab), L.snd(Hp.Spots.apart(new, c, 1n), Hp.Spots.apart(old, c, 1n), ab)))))),
          (words, bound.snoc(bs, b, a, Gc.Regs.end(r), (%Db.place.next(n, a) : Gc.Le(_, Gc.Regs.end(r)); lt)))))))
