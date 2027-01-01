# What another lane holds, it still holds
# =======================================
#
# For ./lanes_rest.bend. LEMMA known: Step gives what ./lanes_rest_seen.bend needs. LEMMA held: a lane other than l that saw v, and sees x now, holds what it held.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/passes_count.bend as Pc
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_now.bend as N
import ./lanes_saved.bend as Sa
import ./lanes_saved_memory.bend as Me2
import ./lanes_rest.bend as Re
import ./lanes_rest_ahead.bend as Wh
import ./lanes_rest_view.bend as Vi
import ./lanes_rest_places.bend as Pl
import ./lanes_rest_clear.bend as Cl
import ./lanes_rest_seen.bend as Sn

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

# From Step
# ---------

def fst(-A: Data, -B: Data, h: Gc.And(A, B)) -> A:
  match h:
    case Tuple{a, _}:
      a

def snd(-A: Data, -B: Data, h: Gc.And(A, B)) -> B:
  match h:
    case Tuple{_, b}:
      b

def low.app(ps: H.Spots(), +qs: H.Spots(), h: Hp.Spots.apart(Ap.app(ps, qs), 0n, 4n)) -> Hp.Spots.apart(qs, 0n, 4n):
  match ps h:
    case Nil{} h:
      h
    case Con{Gc.Spot{_, _}, +rest} Tuple{_, r}:
      low.app(rest, qs, r)

def parts.fit(+g: N.Prog, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, a: Gc.And(Gc.And(S.Yes(S.Spots.are_apart(notes)), Ap.Apart(notes, S.Spaces.spans(ss, N.Prog.layout(g)))), Gc.And(Gc.And(Ap.Apart(shown, notes), Ap.Apart(shown, S.Spaces.spans(ss, N.Prog.layout(g)))), S.Yes(S.Spots.are_apart(S.Spaces.spans(ss, N.Prog.layout(g)))))),
  b: Gc.And(Gc.And(Hp.Spots.apart(notes, 0n, 4n), Hp.Spots.apart(S.Spaces.spans(ss, N.Prog.layout(g)), 0n, 4n)), Wh.Held(N.Prog.layout(g), S.Cells{m, shown, notes, ss})), c: Gc.And(Me2.Fit(shown), Me2.Fit(List.append(&2, Gc.Spot, notes, S.Spaces.spans(ss, N.Prog.layout(g)))))) -> Sn.Parts(g, S.Cells{m, shown, notes, ss}):
  match a c:
    case Tuple{x, Tuple{z, q}} Tuple{f, r}:
      (x, (z, (q, (b, (f, Sn.fit.app(notes, S.Spaces.spans(ss, N.Prog.layout(g)), r))))))

def parts(+g: N.Prog, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +u: Mm.Buffers, +fine: S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, ss}), +h: N.Cells.real(N.Prog.layout(g), u, S.Cells{m, shown, notes, ss})) -> Sn.Parts(g, S.Cells{m, shown, notes, ss}):
  match h:
    case Tuple{_, Tuple{+z, Tuple{_, wi}}}:
      +y = N.Prog.layout(g)
      +all = S.Spaces.spans(ss, y)
      +ap = low.app(shown, List.append(&2, Gc.Spot, notes, all), Ap.places.low(y, m, shown, notes, ss, fine))
      parts.fit(g, m, shown, notes, ss, Sn.parts.are(shown, notes, all, Ap.places.are(y, m, shown, notes, ss, fine)), (Ap.apart.app(notes, all, 0n, 4n, ap), Wh.held(y, S.Cells{m, shown, notes, ss}, u, fine, h)), Sn.fit.app(shown, List.append(&2, Gc.Spot, notes, all), Cl.fits(List.append(&2, Gc.Spot, shown, List.append(&2, Gc.Spot, notes, all)), z, wi)))

def notes.fit(+g: N.Prog, +cs: S.Cells, p: Sn.Parts(g, cs)) -> Me2.Fit(N.Cells.notes(cs)):
  match p:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{f, _}}}}}}:
      f

def known.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +kp: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w), +rm: Re.Room(N.Prog.two(g)), +fi: Re.Links.fine(ls), +r: Re.Recs.now(rs, cs, u, w),
  +had: Re.All.had(gone, N.Cells.notes(cs)), +wr: S.Wrote(S.Cells.mem(cs), S.Cells.mem(cs2), Pl.Wrote.at(N.Prog.layout(g), l, N.Cells.lanes(cs), rs, gone)), +p: Sn.Parts(g, cs)) -> Gc.And(Sn.Known(g, l, rs, ls, gone, cs, cs2, u, w), Sn.Parts(g, cs)):
  ((kp, (rm, (fi, (r, (Cl.recs.fit(rs, cs, u, w, r, notes.fit(g, cs, p)), (had, wr)))))), p)

# LEMMA
def known(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), cs: S.Cells, cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), h: N.Cells.real(N.Prog.layout(g), u, cs)) ->
  Gc.And(Sn.Known(g, l, rs, ls, gone, cs, cs2, u, w), Sn.Parts(g, cs)):
  match cs cs2 st h:
    case S.Cells{+m, +shown, +notes, +ss} S.Cells{+m2, +shown2, +notes2, +ss2} Tuple{Tuple{_, rm}, Tuple{kp, Tuple{Tuple{Tuple{+fine, _}, Tuple{_, Tuple{Tuple{_, Tuple{had, _}}, Tuple{_, wr}}}}, Tuple{Tuple{_, r}, Tuple{fi, _}}}}} h:
      known.of(g, l, rs, ls, gone, S.Cells{m, shown, notes, ss}, S.Cells{m2, shown2, notes2, ss2}, u, w, kp, rm, fi, r, had, wr, parts(g, m, shown, notes, ss, u, fine, h))

# The first lane, when another one has the turn
# ---------------------------------------------

def below.apart(ps: H.Spots(), +old: Nat, +n: Nat, h: S.Spots.below(ps, old)) -> Hp.Spots.apart(ps, old, n):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+b, +k}, rest} Tuple{x, r}:
      (Inr{(%K.add.comm(b, k) : Gc.Le(_, old); x)}, below.apart(rest, old, n, r))

def Behind(+y: Rt.Layout, +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +old: Nat, +n: Nat) -> Data:
  Gc.And(Hp.Spots.apart(Re.Own.spans(ss, l, y), old, n), Hp.Spots.apart(notes, old, n))

def own.behind(+k: Nat, +s: S.Space, +rest: List<&2, S.Lane>, +y: Rt.Layout, +l: Nat, +old: Nat, +n: Nat, +e: {k == 0n : Nat}, +ne: No(Nat.is_eq(0n, l)), h: S.Spots.below(S.Spaces.spans(rest, y), old)) -> Hp.Spots.apart(Re.Own.spans(Con{S.Lane{k, s}, rest}, l, y), old, n):
  %Equal.sym(Nat, k, 0n, e) : Hp.Spots.apart(Re.Own.spans(Con{S.Lane{_, s}, rest}, l, y), old, n)
  %Equal.sym(Bool, Nat.is_eq(0n, l), False{}, ne) : Hp.Spots.apart(S.Spaces.spans(Bool.pick(List<&2, S.Lane>, _, [S.Lane{0n, s}], Re.Lanes.only(rest, l)), y), old, n)
  Cl.own(rest, l, y, old, n, below.apart(S.Spaces.spans(rest, y), old, n, h))

def of.first(+k: Nat, +s: S.Space, +t: S.Space, +rest: List<&2, S.Lane>, +e: {k == 0n : Nat}, h: Ap.Of(Con{S.Lane{k, s}, rest}, 0n, t)) -> {s == t : S.Space}:
  K.some.inj(S.Space, s, t, (%e : {Bool.pick(Maybe<&2, S.Space>, Nat.is_eq(_, 0n), Some{s}, S.Spaces.of(rest, 0n)) == Some{t} : Maybe<&2, S.Space>}; h))

def behind.of(+y: Rt.Layout, +notes: H.Spots(), +rest: List<&2, S.Lane>, +k: Nat, s: S.Space, +l: Nat, +n: Nat, +ne: No(Nat.is_eq(0n, l)), +shown: H.Spots(), h: S.Cells.last(y, shown, notes, Con{S.Lane{k, s}, rest})) -> Behind(y, notes, Con{S.Lane{k, s}, rest}, l, N.Space.old(s), n):
  match s h:
    case S.Space{+a, +b, +c, +old, +r, +q} Tuple{e, Tuple{_, Tuple{z, x}}}:
      (own.behind(k, S.Space{a, b, c, old, r, q}, rest, y, l, old, n, e, ne, x), below.apart(notes, old, n, z))

def last.first(+y: Rt.Layout, +shown: H.Spots(), +notes: H.Spots(), +rest: List<&2, S.Lane>, +k: Nat, s: S.Space, h: S.Cells.last(y, shown, notes, Con{S.Lane{k, s}, rest})) -> {k == 0n : Nat}:
  match s h:
    case S.Space{_, _, _, _, _, _} Tuple{e, _}:
      e

# nothing that l may write is behind the old space of the first lane
def behind(+y: Rt.Layout, +shown: H.Spots(), +notes: H.Spots(), ss: List<&2, S.Lane>, +l: Nat, +t: S.Space, +n: Nat, +ne: No(Nat.is_eq(0n, l)), +ei: Ap.Of(ss, 0n, t), +h: S.Cells.last(y, shown, notes, ss)) -> Behind(y, notes, ss, l, N.Space.old(t), n):
  match ss:
    case Nil{}:
      match h:
    case Con{S.Lane{+k, +s}, +rest}:
      %of.first(k, s, t, rest, last.first(y, shown, notes, rest, k, s, h), ei) : Behind(y, notes, Con{S.Lane{k, s}, rest}, l, N.Space.old(_), n)
      behind.of(y, notes, rest, k, s, l, n, ne, shown, h)

def past.clear(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +old: Nat, +n: Nat, +nz: No(Nat.is_eq(0n, l)), +k: Sn.Known(g, l, rs, ls, gone, cs, cs2, u, w), h: Behind(N.Prog.layout(g), N.Cells.notes(cs), N.Cells.lanes(cs), l, old, n)) -> Sn.Clear(g, l, rs, gone, cs, old, n):
  match h:
    case Tuple{x, z}:
      Sn.clear(g, l, rs, ls, gone, cs, cs2, u, w, old, n, k, Wh.join(N.Cells.lanes(cs), l, N.Prog.layout(g), old, n, x, Wh.none(l, N.Cells.lanes(cs), old, n, nz)), z)

# d + p is below n when p is below what is left of n after d
def past.sum(+p: Nat, n: Nat, d: Nat, h: Gc.Le(1n+p, Nat.sub(n, d))) -> Gc.Le(Nat.add(d, p), n):
  match n d h:
    case +n 0n +h:
      K.le.trans(p, 1n+p, n, K.le.succ(p, p, K.le.refl(p)), h)
    case 0n 1n++e h:
      K.ff(Gc.Le(Nat.add(1n+e, p), 0n), h)
    case 1n+m 1n+e h:
      past.sum(p, m, e, h)

def past.in(+p: Nat, +n: Nat, +old: Nat, +h: Gc.Le(1n+p, Nat.sub(n, Nat.double(old)))) -> Gc.Le(Nat.add(Nat.double(old), p), n):
  past.sum(p, n, Nat.double(old), h)

def past.half(+p: Nat, +n: Nat, +old: Nat, +h: Gc.Le(1n+p, Nat.sub(n, Nat.double(old)))) -> Gc.Le(1n+p, Nat.double(n)):
  K.le.trans(1n+p, Nat.sub(n, Nat.double(old)), Nat.double(n), h, K.le.trans(Nat.sub(n, Nat.double(old)), n, Nat.double(n), K.sub.le(n, Nat.double(old)), Li.le([n], Nil{}, Li.E.v{0n}, Li.E.d{Li.E.v{0n}}, Unit{}, {==})))

# the words up to the half z
def past(q: Nat, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +old: Nat, +z: U32, +hq: Gc.Le(q, Nat.sub(U32.to_nat(z), Nat.double(old))), +kp: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w), +r: Re.Recs.now(rs, cs, u, w), +rf: Pl.Recs.fit(rs),
  +own: Hp.Spots.apart(Re.Own.all(N.Cells.lanes(cs), l, N.Prog.layout(g)), old, U32.to_nat(z)), +tk: Hp.Spots.apart(gone, old, U32.to_nat(z)), +c: Pl.Recs.clear(rs, old, U32.to_nat(z))) -> S.Words.both(q, u, 1, Nat.double(old), w, 1, Nat.double(old)):
  match q:
    case 0n:
      Unit{}
    case 1n++p:
      +n = U32.to_nat(z)
      +hp = past.half(p, n, old, hq)
      (Me2.flip(u, w, Gr.U(Nat.add(Nat.double(old), p)), Pl.word(g, l, rs, ls, gone, cs, u, w, old, n, p, Nm.fits.le(Nu.n32(), Nat.add(Nat.double(old), p), n, past.in(p, n, old, hq), Na.to.fits(z)), hp, rf, own, tk, Pl.skip.of(rs, cs, u, w, old, n, p, hp, r, c), kp)),
        past(p, g, l, rs, ls, gone, cs, u, w, old, z, K.le.trans(p, 1n+p, Nat.sub(n, Nat.double(old)), K.le.succ(p, p, K.le.refl(p)), hq), kp, r, rf, own, tk, c))

def past.all(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +old: Nat, +z: U32, k: Sn.Known(g, l, rs, ls, gone, cs, cs2, u, w), h: Sn.Clear(g, l, rs, gone, cs, old, U32.to_nat(z))) ->
  S.Words.both(Nat.sub(U32.to_nat(z), Nat.double(old)), u, 1, Nat.double(old), w, 1, Nat.double(old)):
  match k h:
    case Tuple{+kp, Tuple{_, Tuple{_, Tuple{+r, Tuple{+rf, _}}}}} Tuple{+a, Tuple{+b, +c}}:
      past(Nat.sub(U32.to_nat(z), Nat.double(old)), g, l, rs, ls, gone, cs, u, w, old, z, K.le.refl(Nat.sub(U32.to_nat(z), Nat.double(old))), kp, r, rf, a, b, c)

def size.of(+u: Mm.Buffers, +w: Mm.Buffers, h: Sp.Same(u, w, 1, Gr.U(Nat.add(Nat.double(0n), 0n)))) -> {W.Size(w, 1) == W.Size(u, 1) : Mu()}:
  match h:
    case Tuple{_, e}:
      e

# LEMMA. The memory has the same size
def size(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, k: Sn.Known(g, l, rs, ls, gone, cs, cs2, u, w), h: Sn.Clear(g, l, rs, gone, cs, 0n, 1n)) -> {W.Size(w, 1) == W.Size(u, 1) : Mu()}:
  match k h:
    case Tuple{+kp, Tuple{_, Tuple{_, Tuple{+r, Tuple{+rf, _}}}}} Tuple{+a, Tuple{+b, +c}}:
      size.of(u, w, Pl.word(g, l, rs, ls, gone, cs, u, w, 0n, 1n, 0n, {==}, {==}, rf, a, b, Pl.skip.of(rs, cs, u, w, 0n, 1n, 0n, {==}, r, c), kp))

def first.of(+y: Rt.Layout, t: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +z: U32, +ev: Sc.Buffer.same(v, u, 1), +ex: Sc.Buffer.same(x, w, 1), +e2: Sc.Buffer.same(v, x, 2), +sz: {W.Size(u, 1) == Some{z} : Mu()}, +eq: {W.Size(w, 1) == W.Size(u, 1) : Mu()},
  lo: S.Words.both(4n, u, 1, 0n, w, 1, 0n), hi: S.Words.both(Nat.sub(U32.to_nat(z), Nat.double(N.Space.old(t))), u, 1, Nat.double(N.Space.old(t)), w, 1, Nat.double(N.Space.old(t)))) -> Se.Rest.both(0n, t, v, x):
  match t hi:
    case S.Space{_, _, _, +old, _, _} hi:
      (Sn.move(4n, u, w, v, x, 1, 0n, ev, ex, lo), (e2, (z, ((%Equal.sym(Mb(), Mm.Buffers.at(v, 1), Mm.Buffers.at(u, 1), ev) : {W.Size.of(_) == Some{z} : Mu()}; sz),
        ((%Equal.sym(Mb(), Mm.Buffers.at(x, 1), Mm.Buffers.at(w, 1), ex) : {W.Size.of(_) == Some{z} : Mu()}; Equal.trans(Mu(), W.Size(w, 1), W.Size(u, 1), Some{z}, eq, sz)), Sn.move(Nat.sub(U32.to_nat(z), Nat.double(old)), u, w, v, x, 1, Nat.double(old), ev, ex, hi))))))

# What is asked of the other lane
# -------------------------------

# z: the halves of the memory
def Memory(+g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +z: U32) -> Data:
  Gc.And({W.Size(u, 1) == Some{z} : Mu()}, S.Cells.last(N.Prog.layout(g), Se.Cells.shown(cs), N.Cells.notes(cs), N.Cells.lanes(cs)))

def one(+v: Mm.Buffers, +u: Mm.Buffers, h: Sc.Shared.same(v, u)) -> Sc.Buffer.same(v, u, 1):
  match h:
    case Tuple{a, _}:
      a

def two(+v: Mm.Buffers, +u: Mm.Buffers, h: Sc.Shared.same(v, u)) -> Sc.Buffer.same(v, u, 2):
  match h:
    case Tuple{_, Tuple{a, _}}:
      a

def three(+v: Mm.Buffers, +u: Mm.Buffers, h: Sc.Shared.same(v, u)) -> Sc.Buffer.same(v, u, 3):
  match h:
    case Tuple{_, Tuple{_, a}}:
      a

def through(+u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +b: U32, a: Sc.Buffer.same(v, u, b), c: Sc.Buffer.same(w, u, b), d: Sc.Buffer.same(x, w, b)) -> Sc.Buffer.same(v, x, b):
  K.trans3(Mb(), Mm.Buffers.at(v, b), Mm.Buffers.at(u, b), Mm.Buffers.at(w, b), Mm.Buffers.at(x, b), a, Equal.sym(Mb(), Mm.Buffers.at(w, b), Mm.Buffers.at(u, b), c), Equal.sym(Mb(), Mm.Buffers.at(x, b), Mm.Buffers.at(w, b), d))

def arrays(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +ne: No(Nat.is_eq(l, 0n)), k: Sn.Known(g, l, rs, ls, gone, cs, cs2, u, w), +sv: Sc.Shared.same(v, u), +sx: Sc.Shared.same(x, w)) -> Sc.Buffer.same(v, x, 2):
  match k:
    case Tuple{kp, _}:
      through(u, w, v, x, 2, two(v, u, sv), Vi.arrays(g, l, rs, ls, gone, cs, u, w, ne, kp), two(x, w, sx))

def program(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, k: Sn.Known(g, l, rs, ls, gone, cs, cs2, u, w), +sv: Sc.Shared.same(v, u), +sx: Sc.Shared.same(x, w)) -> Sc.Buffer.same(v, x, 3):
  match k:
    case Tuple{kp, _}:
      through(u, w, v, x, 3, three(v, u, sv), Vi.program(g, l, rs, ls, gone, cs, u, w, kp), three(x, w, sx))

def zero(l: Nat, h: No(Nat.is_eq(l, 0n))) -> No(Nat.is_eq(0n, l)):
  match l:
    case 0n:
      h
    case 1n+_:
      {==}

def rest(i: Nat, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +t: S.Space, +z: U32, +ne: No(Nat.is_eq(l, i)), +ei: Ap.Of(N.Cells.lanes(cs), i, t), +k: Sn.Known(g, l, rs, ls, gone, cs, cs2, u, w), +p: Sn.Parts(g, cs),
  h: Memory(g, cs, u, z), +sv: Sc.Shared.same(v, u), +sx: Sc.Shared.same(x, w)) -> Se.Rest.both(i, t, v, x):
  match i h:
    case 0n Tuple{+sz, +la}:
      +old = N.Space.old(t)
      first.of(N.Prog.layout(g), t, u, w, v, x, z, one(v, u, sv), one(x, w, sx), arrays(g, l, rs, ls, gone, cs, cs2, u, w, v, x, ne, k, sv, sx), sz, size(g, l, rs, ls, gone, cs, cs2, u, w, k, Sn.low(g, l, rs, ls, gone, cs, cs2, u, w, 0n, 1n, {==}, Inl{zero(l, ne)}, k, p)),
        Sn.both(g, l, rs, ls, gone, cs, cs2, u, w, 0n, 2n, {==}, k, Sn.low(g, l, rs, ls, gone, cs, cs2, u, w, 0n, 2n, {==}, Inl{zero(l, ne)}, k, p)),
        past.all(g, l, rs, ls, gone, cs, cs2, u, w, old, z, k, past.clear(g, l, rs, ls, gone, cs, cs2, u, w, old, U32.to_nat(z), zero(l, ne), k, behind(N.Prog.layout(g), Se.Cells.shown(cs), N.Cells.notes(cs), N.Cells.lanes(cs), l, t, U32.to_nat(z), zero(l, ne), ei, la))))
    case 1n+_ _:
      Unit{}

# LEMMA. All that the lane i may look at is as before
def view(+i: Nat, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +t: S.Space, +z: U32, +ne: No(Nat.is_eq(l, i)), +ei: Ap.Of(N.Cells.lanes(cs), i, t), +k: Sn.Known(g, l, rs, ls, gone, cs, cs2, u, w), +p: Sn.Parts(g, cs),
  +h: Memory(g, cs, u, z), +sv: Sc.Shared.same(v, u), new: Vi.New(v, w, x)) -> Se.Lane.view(i, N.Prog.layout(g), Se.Cells.shown(cs), t, v, x, N.Prog.two(g)):
  match new:
    case Tuple{+e0, +sx}:
      +y = N.Prog.layout(g)
      (Sn.moves(Con{Se.Bottom(), Se.Cells.shown(cs)}, u, w, v, x, one(v, u, sv), one(x, w, sx), snd(Hp.Spots.same(Con{Se.Bottom(), Se.Cells.shown(cs)}, S.Cells.mem(cs), S.Cells.mem(cs2)), Se.Spots.both(Con{Se.Bottom(), Se.Cells.shown(cs)}, u, w), Sn.seen(g, l, rs, ls, gone, cs, cs2, u, w, k, p))),
        (Sn.moves(S.Space.spans(y, t), u, w, v, x, one(v, u, sv), one(x, w, sx), Sn.spans(g, l, rs, ls, gone, cs, cs2, u, w, i, t, ne, ei, k, p)), (rest(i, g, l, rs, ls, gone, cs, cs2, u, w, v, x, t, z, ne, ei, k, p, h, sv, sx),
          (program(g, l, rs, ls, gone, cs, cs2, u, w, v, x, k, sv, sx), Sn.alike(Nat.sub(Sl.Slice.links(N.Prog.two(g)), 16n), v, x, 0, 16n, e0)))))

# its control is the same, and so is the mode in it
def mode(i: Nat, +two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +x: Mm.Buffers, new: Vi.New(v, w, x)) -> Se.Mode.goes(i, v, x, two):
  match i new:
    case 0n Tuple{+e, _}:
      +m => h => Equal.trans(Maybe<&2, U32>, S.Link(x, two, G.At.mode()), S.Link(v, two, G.At.mode()), Some{m}, Vi.at.read(v, x, 0, U32.add(Gr.U(Sl.Slice.links(two)), G.At.mode()), e), h)
    case 1n+_ _:
      Unit{}

# LEMMA. So it holds what it held: Se.held.keeps
def held(+i: Nat, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +t: S.Space, +z: U32, +ne: No(Nat.is_eq(l, i)), +ei: Ap.Of(N.Cells.lanes(cs), i, t), +k: Sn.Known(g, l, rs, ls, gone, cs, cs2, u, w), +p: Sn.Parts(g, cs),
  +h: Memory(g, cs, u, z), +sv: Sc.Shared.same(v, u), +new: Vi.New(v, w, x), +more: Hp.Spots.more(Se.Cells.shown(cs), Se.Cells.shown(cs2)), +ks: H.Spots(), +m: H.Mem(), +b: Mm.Buffers, a: Se.Lane.held(i, N.Prog.layout(g), ks, cs, t, m, b, v, N.Prog.two(g))) -> Se.Lane.held(i, N.Prog.layout(g), ks, cs2, t, m, b, x, N.Prog.two(g)):
  Se.held.keeps(i, N.Prog.layout(g), ks, cs, cs2, t, m, b, v, x, N.Prog.two(g), a, more, fst(Hp.Spots.same(Con{Se.Bottom(), Se.Cells.shown(cs)}, S.Cells.mem(cs), S.Cells.mem(cs2)), Se.Spots.both(Con{Se.Bottom(), Se.Cells.shown(cs)}, u, w), Sn.seen(g, l, rs, ls, gone, cs, cs2, u, w, k, p)),
    view(i, g, l, rs, ls, gone, cs, cs2, u, w, v, x, t, z, ne, ei, k, p, h, sv, new), mode(i, N.Prog.two(g), v, w, x, new))
