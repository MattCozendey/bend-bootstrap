# Records and notes that the other tasks speak of
# ===============================================
#
# For ./lanes_rest.bend. World: what Step gives, with the sizes of what the lane takes. LEMMA records: the frames of offers. LEMMA left: what a lane that leaves wrote down.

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
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Link/proofs/state.bend as Ls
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
import ./lanes_rest_shown.bend as Sh
import ./lanes_rest_held.bend as Hd

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

def Es() -> Data:
  List<&2, S.Entry>

# What Step gives
# ---------------

def World(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Sn.Known(g, l, rs, ls, gone, cs, cs2, u, w), Gc.And(Sn.Parts(g, cs), Gc.And(Re.All.had(N.Cells.notes(cs), List.append(&2, Gc.Spot, N.Cells.notes(cs2), gone)), Gc.And(Hp.Spots.more(Se.Cells.shown(cs), Se.Cells.shown(cs2)),
    Gc.And(Cl.Sizes(gone, 6n), Gc.And(Cl.Sizes(gone, 24n), Cl.Sizes(gone, Nat.add(24n, N.Prog.two(g)))))))))

def had.at(ps: H.Spots(), +qs: H.Spots(), +a: Nat, +n: Nat, h: Re.All.had(ps, qs), g: Gc.Spots.has(ps, a, n)) -> Gc.Spots.has(qs, a, n):
  match ps h g:
    case Nil{} _ e:
      match e:
    case Con{Gc.Spot{+x, +k}, _} Tuple{c, _} Inl{Tuple{+e, +f}}:
      %e : Gc.Spots.has(qs, _, n)
      %f : Gc.Spots.has(qs, x, _)
      c
    case Con{Gc.Spot{_, _}, rest} Tuple{_, h1} Inr{g1}:
      had.at(rest, qs, a, n, h1, g1)

def not.size(gs: H.Spots(), +a: Nat, +n: Nat, z: Cl.Sizes(gs, n), g: Gc.Spots.has(gs, a, n)) -> Empty:
  match gs z g:
    case Nil{} _ e:
      e
    case Con{Gc.Spot{_, +k}, _} Tuple{+c, _} Inl{Tuple{_, +f}}:
      K.ft(Empty, Equal.trans(Bool, True{}, Nat.is_eq(n, k), False{}, Equal.sym(Bool, Nat.is_eq(n, k), True{}, (%f : {Nat.is_eq(_, k) == True{} : Bool}; K.eq.refl(k))), c))
    case Con{Gc.Spot{_, _}, rest} Tuple{_, r} Inr{g1}:
      not.size(rest, a, n, r, g1)

def stays.in(ps: H.Spots(), +gs: H.Spots(), +a: Nat, +n: Nat, +z: Cl.Sizes(gs, n), g: Gc.Spots.has(List.append(&2, Gc.Spot, ps, gs), a, n)) -> Gc.Spots.has(ps, a, n):
  match ps g:
    case Nil{} g:
      Empty.absurd(Gc.Spots.has(Nil{}, a, n), not.size(gs, a, n, z, g))
    case Con{Gc.Spot{_, _}, _} Inl{e}:
      Inl{e}
    case Con{Gc.Spot{_, _}, rest} Inr{g1}:
      Inr{stays.in(rest, gs, a, n, z, g1)}

# LEMMA. A note of such a size is still one
def note(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +a: Nat, +n: Nat, +z: Cl.Sizes(gone, n), h: World(g, l, rs, ls, gone, cs, cs2, u, w), j: Gc.Spots.has(N.Cells.notes(cs), a, n)) -> Gc.Spots.has(N.Cells.notes(cs2), a, n):
  match h:
    case Tuple{_, Tuple{_, Tuple{had, _}}}:
      stays.in(N.Cells.notes(cs2), gone, a, n, z, had.at(N.Cells.notes(cs), List.append(&2, Gc.Spot, N.Cells.notes(cs2), gone), a, n, had, j))

# Words
# -----

def pick.if(b: Bool, +p: Nat, +m: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +i: Nat, +e: {Nat.is_eq(p, m) == b : Bool}, +lt: Gc.Le(1n+p, 1n+m), +h: {Me.Read(v, 1, Gr.U(Nat.add(i, m))) == Me.Read(x, 1, Gr.U(Nat.add(i, m))) : Mu()},
  next: Gc.Le(1n+p, m) -> {Me.Read(v, 1, Gr.U(Nat.add(i, p))) == Me.Read(x, 1, Gr.U(Nat.add(i, p))) : Mu()}) -> {Me.Read(v, 1, Gr.U(Nat.add(i, p))) == Me.Read(x, 1, Gr.U(Nat.add(i, p))) : Mu()}:
  match b:
    case True{}:
      %Equal.sym(Nat, p, m, K.eq.nat(p, m, e)) : {Me.Read(v, 1, Gr.U(Nat.add(i, _))) == Me.Read(x, 1, Gr.U(Nat.add(i, _))) : Mu()}
      h
    case False{}:
      next(K.lt.le(p, m, K.lt.before(p, m, K.le.lt(p, 1n+m, lt), e)))

# the half p of the words from i on
def pick(n: Nat, +p: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +i: Nat, +lt: Gc.Le(1n+p, n), h: S.Words.both(n, v, 1, i, x, 1, i)) -> {Me.Read(v, 1, Gr.U(Nat.add(i, p))) == Me.Read(x, 1, Gr.U(Nat.add(i, p))) : Mu()}:
  match n lt h:
    case 0n lt _:
      K.ff(({Me.Read(v, 1, Gr.U(Nat.add(i, p))) == Me.Read(x, 1, Gr.U(Nat.add(i, p))) : Mu()}), lt)
    case 1n++m +lt Tuple{+e, r}:
      pick.if(Nat.is_eq(p, m), p, m, v, x, i, {==}, lt, e, q => pick(m, p, v, x, i, q, r))

# the word q of the words from a on
def get(n: Nat, q: Nat, +m: H.Mem(), +k: H.Mem(), +a: Nat, lt: Gc.Le(1n+q, n), h: {Hp.Mem.words(n, k, a) == Hp.Mem.words(n, m, a) : H.Mem()}) -> {Nt.Mem.get(k, Nat.add(q, a)) == Nt.Mem.get(m, Nat.add(q, a)) : Nt.Wd}:
  match n q lt h:
    case 0n +q lt _:
      K.ff(({Nt.Mem.get(k, Nat.add(q, a)) == Nt.Mem.get(m, Nat.add(q, a)) : Nt.Wd}), lt)
    case 1n++p 0n _ h:
      Kp.words.first(1n+p, m, k, a, K.le.of_zero(p), h)
    case 1n++p 1n++q lt h:
      %Equal.sym(Nat, 1n+Nat.add(q, a), Nat.add(q, 1n+a), Equal.sym(Nat, Nat.add(q, 1n+a), 1n+Nat.add(q, a), K.add.succ(q, a))) : {Nt.Mem.get(k, _) == Nt.Mem.get(m, _) : Nt.Wd}
      get(p, q, m, k, 1n+a, lt, Kp.words.rest(p, m, k, a, h))

# where a half is
def index(+a: Nat, +i: U32) -> {U32.add(Ls.At(a), i) == Gr.U(Nat.add(Nat.double(a), U32.to_nat(i))) : U32}:
  %Equal.sym(U32, Ls.At(a), Gr.U(Nat.double(a)), Ls.at.u(a)) : {U32.add(_, i) == Gr.U(Nat.add(Nat.double(a), U32.to_nat(i))) : U32}
  %Equal.sym(U32, Gr.U(Nat.add(Nat.double(a), U32.to_nat(i))), U32.add(Gr.U(Nat.double(a)), Gr.U(U32.to_nat(i))), Gr.nat(Nat.double(a), U32.to_nat(i))) : {U32.add(Gr.U(Nat.double(a)), i) == _ : U32}
  %Equal.sym(U32, Gr.U(U32.to_nat(i)), i, Pc.u.to(i)) : {U32.add(Gr.U(Nat.double(a)), i) == U32.add(Gr.U(Nat.double(a)), _) : U32}
  {==}

def at(+v: Mm.Buffers, +x: Mm.Buffers, +a: Nat, +i: U32, +k: U32, +e: {Me.Read(v, 1, Gr.U(Nat.add(Nat.double(a), U32.to_nat(i)))) == Me.Read(x, 1, Gr.U(Nat.add(Nat.double(a), U32.to_nat(i)))) : Mu()}, h: S.Note.is(v, a, i, k)) -> S.Note.is(x, a, i, k):
  %Equal.sym(U32, U32.add(Ls.At(a), i), Gr.U(Nat.add(Nat.double(a), U32.to_nat(i))), index(a, i)) : {Me.Read(x, 1, _) == Some{k} : Mu()}
  Equal.trans(Mu(), Me.Read(x, 1, Gr.U(Nat.add(Nat.double(a), U32.to_nat(i)))), Me.Read(v, 1, Gr.U(Nat.add(Nat.double(a), U32.to_nat(i)))), Some{k}, Equal.sym(Mu(), Me.Read(v, 1, Gr.U(Nat.add(Nat.double(a), U32.to_nat(i)))), Me.Read(x, 1, Gr.U(Nat.add(Nat.double(a), U32.to_nat(i)))), e),
    (%index(a, i) : {Me.Read(v, 1, _) == Some{k} : Mu()}; h))

def spread(+q: Nat, +a: Nat, +i: Nat) -> {Nat.add(Nat.double(Nat.add(q, a)), i) == Nat.add(Nat.double(a), Nat.add(Nat.double(q), i)) : Nat}:
  Li.le.eq(Nat.add(Nat.double(Nat.add(q, a)), i), Nat.add(Nat.double(a), Nat.add(Nat.double(q), i)), Li.le([q, a, i], Nil{}, Li.E.a{Li.E.d{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n}}, Li.E.a{Li.E.d{Li.E.v{1n}}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.v{2n}}}, Unit{}, {==}), Li.le([q, a, i], Nil{}, Li.E.a{Li.E.d{Li.E.v{1n}}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.v{2n}}}, Li.E.a{Li.E.d{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n}}, Unit{}, {==}))

# LEMMA. The half i of the word q of a note of n words that is the same
def inside(+v: Mm.Buffers, +x: Mm.Buffers, +a: Nat, +n: Nat, +q: Nat, +i: U32, +k: U32, +lt: Gc.Le(1n+Nat.add(Nat.double(q), U32.to_nat(i)), n), +h: S.Words.both(n, v, 1, Nat.double(a), x, 1, Nat.double(a)), g: S.Note.is(v, Nat.add(q, a), i, k)) -> S.Note.is(x, Nat.add(q, a), i, k):
  at(v, x, Nat.add(q, a), i, k, (%Equal.sym(Nat, Nat.add(Nat.double(Nat.add(q, a)), U32.to_nat(i)), Nat.add(Nat.double(a), Nat.add(Nat.double(q), U32.to_nat(i))), spread(q, a, U32.to_nat(i))) : {Me.Read(v, 1, Gr.U(_)) == Me.Read(x, 1, Gr.U(_)) : Mu()};
    pick(n, Nat.add(Nat.double(q), U32.to_nat(i)), v, x, Nat.double(a), lt, h)), g)

# Records
# -------

def shrink(+a: Nat, +b: Nat, +k: Nat, h: Pl.Far(a, 6n, b, k)) -> Pl.Far(a, 1n, b, k):
  match h:
    case Inl{e}:
      Inl{K.le.trans(1n+a, 6n+a, b, K.le.right(5n, 1n+a), e)}
    case Inr{e}:
      Inr{e}

def above(+a: Nat, +c: Nat, +h: Gc.Le(1n, c)) -> Pl.Far(a, 1n, Nat.add(c, a), 1n):
  Inl{Li.le([a, c], [Li.Two{Li.E.k{1n}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, (h, Unit{}), {==})}

# a harmless half is not in the first word
def late(+u: Mm.Buffers, +id: Nat, +i: U32, +k: U32, h: Gc.Alt(Re.Half.unread(i), Re.Half.none(u, id, i, k))) -> Gc.Le(1n, U32.to_nat(U32.shrn(i, 1n))):
  match h:
    case Inl{Inl{+e}}:
      %Equal.sym(U32, i, 9, e) : Gc.Le(1n, U32.to_nat(U32.shrn(_, 1n)))
      {==}
    case Inl{Inr{+e}}:
      %Equal.sym(U32, i, 10, e) : Gc.Le(1n, U32.to_nat(U32.shrn(_, 1n)))
      {==}
    case Inr{Tuple{Inl{+e}, _}}:
      %Equal.sym(U32, i, 2, e) : Gc.Le(1n, U32.to_nat(U32.shrn(_, 1n)))
      {==}
    case Inr{Tuple{Inr{+e}, _}}:
      %Equal.sym(U32, i, 3, e) : Gc.Le(1n, U32.to_nat(U32.shrn(_, 1n)))
      {==}

def frame.if(b: Bool, +cs: S.Cells, +u: Mm.Buffers, +ids: Re.Nats(), +a: Nat, +id: Nat, +i: U32, +k: U32, +e: {Nat.is_eq(a, id) == b : Bool}, +hi: Gc.Le(1n+U32.to_nat(i), 12n), +iz: S.Yes(S.Nats.has(ids, a)), h: Gc.Alt(No(S.Nats.has(ids, id)), Gc.Alt(Re.Half.unread(i), Re.Half.none(u, id, i, k))),
  +are: S.Yes(S.Spots.are_apart(N.Cells.notes(cs))), +g: Gc.Spots.has(N.Cells.notes(cs), a, 6n), +j: Gc.Spots.has(N.Cells.notes(cs), id, 6n)) -> Pl.Far(a, 1n, Nat.add(U32.to_nat(U32.shrn(i, 1n)), id), 1n):
  match b h:
    case True{} Inl{no}:
      K.ft((Pl.Far(a, 1n, Nat.add(U32.to_nat(U32.shrn(i, 1n)), id), 1n)), Equal.trans(Bool, True{}, S.Nats.has(ids, a), False{}, Equal.sym(Bool, S.Nats.has(ids, a), True{}, iz), (%Equal.sym(Nat, a, id, K.eq.nat(a, id, e)) : No(S.Nats.has(ids, _)); no)))
    case True{} Inr{r}:
      %K.eq.nat(a, id, e) : Pl.Far(a, 1n, Nat.add(U32.to_nat(U32.shrn(i, 1n)), _), 1n)
      above(a, U32.to_nat(U32.shrn(i, 1n)), late(u, id, i, k, r))
    case False{} _:
      shrink(a, Nat.add(U32.to_nat(U32.shrn(i, 1n)), id), 1n, Pl.one.of(a, 6n, id, U32.to_nat(U32.shrn(i, 1n)), Pl.half.six(i, hi), Cl.has.other(N.Cells.notes(cs), a, 6n, id, 6n, e, are, g, j)))

def frame.recs(rs: Re.Recs(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +a: Nat, +iz: S.Yes(S.Nats.has(ids, a)), h: Re.Recs.harmless(rs, ids, u), r: Re.Recs.now(rs, cs, u, w), +are: S.Yes(S.Spots.are_apart(N.Cells.notes(cs))), +g: Gc.Spots.has(N.Cells.notes(cs), a, 6n)) ->
  Hp.Spots.apart(Re.Rec.spots(rs), a, 1n):
  match rs h r:
    case Nil{} _ _:
      Unit{}
    case Con{Re.Rec{+id, +i, +k}, rest} Tuple{h0, h1} Tuple{Tuple{j, hi}, Tuple{_, r1}}:
      (frame.if(Nat.is_eq(a, id), cs, u, ids, a, id, i, k, {==}, hi, iz, h0, are, g, j), frame.recs(rest, cs, u, w, ids, a, iz, h1, r1, are, g))

def one.word(+ls: H.Spots(), +a: Nat, h: Hp.Spots.apart(ls, a, 6n)) -> Hp.Spots.apart(ls, a, 1n):
  Ap.one.within(a, 6n+a, 6n, a, 1n, ls, K.le.refl(a), K.le.right(5n, 1n+a), K.le.refl(6n+a), h)

# LEMMA. The word of the frame of a record that somebody wants or works for
def frame(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +a: Nat, h: World(g, l, rs, ls, gone, cs, cs2, u, w), +iz: S.Yes(S.Nats.has(ids, a)), +hs: Re.Recs.harmless(rs, ids, u), +j: Gc.Spots.has(N.Cells.notes(cs), a, 6n)) ->
  {Nt.Mem.get(S.Cells.mem(cs2), a) == Nt.Mem.get(S.Cells.mem(cs), a) : Nt.Wd}:
  match h:
    case Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{+r, Tuple{_, Tuple{+had, +wr}}}}}}, Tuple{Tuple{Tuple{+are, +ap}, _}, Tuple{_, Tuple{_, Tuple{+z, _}}}}}:
      +y = N.Prog.layout(g)
      +ss = N.Cells.lanes(cs)
      Kp.words.first(1n, S.Cells.mem(cs), S.Cells.mem(cs2), a, {==}, Pl.wrote.words(S.Cells.mem(cs), S.Cells.mem(cs2), Pl.Wrote.at(y, l, ss, rs, gone), a, 1n, P.apart.join(Re.Own.spans(ss, l, y), List.append(&2, Gc.Spot, gone, Re.Rec.spots(rs)), a, 1n,
        one.word(Re.Own.spans(ss, l, y), a, Cl.own(ss, l, y, a, 6n, Cl.apart.at(N.Cells.notes(cs), S.Spaces.spans(ss, y), a, 6n, ap, j))), P.apart.join(gone, Re.Rec.spots(rs), a, 1n, one.word(gone, a, Cl.note.gone(gone, N.Cells.notes(cs), a, 6n, had, z, are, j)), frame.recs(rs, cs, u, w, ids, a, iz, hs, r, are, j))), wr))

# LEMMA. A half of it that a task reads
def half(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +a: Nat, +p: Nat, +hp: Cl.Half.read(p), h: World(g, l, rs, ls, gone, cs, cs2, u, w), +iz: S.Yes(S.Nats.has(ids, a)), +hs: Re.Recs.harmless(rs, ids, u), +j: Gc.Spots.has(N.Cells.notes(cs), a, 6n)) ->
  {Me.Read(u, 1, Gr.U(Nat.add(Nat.double(a), p))) == Me.Read(w, 1, Gr.U(Nat.add(Nat.double(a), p))) : Mu()}:
  match h:
    case Tuple{Tuple{+kp, Tuple{_, Tuple{_, Tuple{+r, Tuple{+rf, Tuple{+had, _}}}}}}, Tuple{Tuple{Tuple{+are, +ap}, Tuple{_, Tuple{_, Tuple{Tuple{_, +he}, Tuple{_, Tuple{+fn, _}}}}}}, Tuple{_, Tuple{_, Tuple{+z, _}}}}}:
      +y = N.Prog.layout(g)
      +ss = N.Cells.lanes(cs)
      Me2.flip(u, w, Gr.U(Nat.add(Nat.double(a), p)), Pl.word(g, l, rs, ls, gone, cs, u, w, a, 6n, p, Nm.fits.le(Nu.n32(), Nat.add(Nat.double(a), p), Nat.add(Nat.double(a), 12n), K.le.mono(Nat.double(a), p, 12n, K.le.trans(p, 1n+p, 12n, K.le.succ(p, p, K.le.refl(p)), Cl.read.few(p, hp))), Cl.fit.at(N.Cells.notes(cs), a, 6n, fn, j)),
        Cl.read.few(p, hp), rf, Wh.join(ss, l, y, a, 6n, Cl.own(ss, l, y, a, 6n, Cl.apart.at(N.Cells.notes(cs), S.Spaces.spans(ss, y), a, 6n, ap, j)), Cl.apart.at(N.Cells.notes(cs), Wh.Of(ss, l), a, 6n, Wh.notes(y, cs, l, he), j)), Cl.note.gone(gone, N.Cells.notes(cs), a, 6n, had, z, are, j), Cl.skip(rs, cs, u, w, ids, a, p, hp, iz, hs, r, are, j), kp))

def tree.of(+m: H.Mem(), +n: H.Mem(), +shown: H.Spots(), +shown2: H.Spots(), +z: Gc.Tree, +a: Nat, h: Hp.Spots.same(Con{Se.Bottom(), shown}, m, n), more: Hp.Spots.more(shown, shown2), +e: {Nt.Mem.get(n, a) == Nt.Mem.get(m, a) : Nt.Wd}, t: S.Holds.shown(m, shown, z, a)) -> S.Holds.shown(n, shown2, z, a):
  match h:
    case Tuple{low, same}:
      Sh.shown(m, n, shown, shown2, z, a, same, low, more, e, t)

# LEMMA. A tree that all can see, when its word is the same
def tree(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +z: Gc.Tree, +a: Nat, h: World(g, l, rs, ls, gone, cs, cs2, u, w), +e: {Nt.Mem.get(S.Cells.mem(cs2), a) == Nt.Mem.get(S.Cells.mem(cs), a) : Nt.Wd},
  t: S.Holds.shown(S.Cells.mem(cs), Se.Cells.shown(cs), z, a)) -> S.Holds.shown(S.Cells.mem(cs2), Se.Cells.shown(cs2), z, a):
  match h:
    case Tuple{+k, Tuple{+p, Tuple{_, Tuple{more, _}}}}:
      tree.of(S.Cells.mem(cs), S.Cells.mem(cs2), Se.Cells.shown(cs), Se.Cells.shown(cs2), z, a, Hd.fst(Hp.Spots.same(Con{Se.Bottom(), Se.Cells.shown(cs)}, S.Cells.mem(cs), S.Cells.mem(cs2)), Se.Spots.both(Con{Se.Bottom(), Se.Cells.shown(cs)}, u, w), Sn.seen(g, l, rs, ls, gone, cs, cs2, u, w, k, p)), more, e, t)
