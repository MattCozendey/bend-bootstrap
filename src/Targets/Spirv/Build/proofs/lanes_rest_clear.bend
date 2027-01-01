# What the others have is left alone
# ==================================
#
# For ./lanes_rest.bend: what is shown, the bottom frame, the spans of each other lane and each note that is no record are Clear (./lanes_rest_places.bend). In a record only the new halves may differ.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/passes_count.bend as Pc
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_areas.bend as Ar
import ./lanes_pieces.bend as P
import ./lanes_now.bend as N
import ./lanes_saved_memory.bend as Me2
import ./lanes_rest.bend as Re
import ./lanes_rest_ahead.bend as Wh
import ./lanes_rest_places.bend as Pl

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# Lists of places
# ---------------

def far.swap(+a: Nat, +n: Nat, +b: Nat, +k: Nat, h: Pl.Far(a, n, b, k)) -> Pl.Far(b, k, a, n):
  match h:
    case Inl{e}:
      Inr{e}
    case Inr{e}:
      Inl{e}

def apart.has(ps: H.Spots(), +a: Nat, +n: Nat, +b: Nat, +k: Nat, h: Hp.Spots.apart(ps, a, n), g: Gc.Spots.has(ps, b, k)) -> Pl.Far(a, n, b, k):
  match ps h g:
    case Nil{} _ e:
      match e:
    case Con{Gc.Spot{+x, +j}, _} Tuple{c, _} Inl{Tuple{+e, +f}}:
      %e : Pl.Far(a, n, _, k)
      %f : Pl.Far(a, n, x, _)
      c
    case Con{Gc.Spot{_, _}, rest} Tuple{_, h1} Inr{g1}:
      apart.has(rest, a, n, b, k, h1, g1)

def apart.at(ps: H.Spots(), +ls: H.Spots(), +a: Nat, +n: Nat, h: Ap.Apart(ps, ls), g: Gc.Spots.has(ps, a, n)) -> Hp.Spots.apart(ls, a, n):
  match ps h g:
    case Nil{} _ e:
      match e:
    case Con{Gc.Spot{+x, +j}, _} Tuple{c, _} Inl{Tuple{+e, +f}}:
      %e : Hp.Spots.apart(ls, _, n)
      %f : Hp.Spots.apart(ls, x, _)
      c
    case Con{Gc.Spot{_, _}, rest} Tuple{_, h1} Inr{g1}:
      apart.at(rest, ls, a, n, h1, g1)

def had.apart(gs: H.Spots(), +ps: H.Spots(), +a: Nat, +n: Nat, h: Re.All.had(gs, ps), +g: Hp.Spots.apart(ps, a, n)) -> Hp.Spots.apart(gs, a, n):
  match gs h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+b, +k}, rest} Tuple{x, r}:
      (apart.has(ps, a, n, b, k, g, x), had.apart(rest, ps, a, n, r, g))

def recs.far(rs: Re.Recs(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +a: Nat, +n: Nat, r: Re.Recs.now(rs, cs, u, w), +g: Hp.Spots.apart(N.Cells.notes(cs), a, n)) -> Pl.Recs.clear(rs, a, n):
  match rs r:
    case Nil{} _:
      Unit{}
    case Con{Re.Rec{+id, _, _}, rest} Tuple{Tuple{x, _}, Tuple{_, r1}}:
      (apart.has(N.Cells.notes(cs), a, n, id, 6n, g, x), recs.far(rest, cs, u, w, a, n, r1, g))

# the spans of one lane
def own.pick(b: Bool, +k: Nat, +s: S.Space, +only: List<&2, S.Lane>, +y: Rt.Layout, +a: Nat, +n: Nat, h: Hp.Spots.apart(S.Space.spans(y, s), a, n), g: Hp.Spots.apart(S.Spaces.spans(only, y), a, n)) ->
  Hp.Spots.apart(S.Spaces.spans(Bool.pick(List<&2, S.Lane>, b, [S.Lane{k, s}], only), y), a, n):
  match b:
    case True{}:
      P.apart.join(S.Space.spans(y, s), Nil{}, a, n, h, Unit{})
    case False{}:
      g

def own.of(+k: Nat, +s: S.Space, +l: Nat, +rest: List<&2, S.Lane>, +y: Rt.Layout, +a: Nat, +n: Nat, h: Gc.And(Hp.Spots.apart(S.Space.spans(y, s), a, n), Hp.Spots.apart(S.Spaces.spans(rest, y), a, n)),
  ih: Hp.Spots.apart(S.Spaces.spans(rest, y), a, n) -> Hp.Spots.apart(Re.Own.spans(rest, l, y), a, n)) -> Hp.Spots.apart(Re.Own.spans(Con{S.Lane{k, s}, rest}, l, y), a, n):
  match h:
    case Tuple{x, r}:
      own.pick(Nat.is_eq(k, l), k, s, Re.Lanes.only(rest, l), y, a, n, x, ih(r))

def own(ss: List<&2, S.Lane>, +l: Nat, +y: Rt.Layout, +a: Nat, +n: Nat, h: Hp.Spots.apart(S.Spaces.spans(ss, y), a, n)) -> Hp.Spots.apart(Re.Own.spans(ss, l, y), a, n):
  match ss h:
    case Nil{} _:
      Unit{}
    case Con{S.Lane{+k, +s}, +rest} h:
      own.of(k, s, l, rest, y, a, n, Ap.apart.app(S.Space.spans(y, s), S.Spaces.spans(rest, y), a, n, h), g => own(rest, l, y, a, n, g))

# LEMMA. A place that is apart from all spans and from the notes is Clear
def clear(+y: Rt.Layout, +l: Nat, +cs: S.Cells, +rs: Re.Recs(), +gone: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +a: Nat, +n: Nat, h: Hp.Spots.apart(Re.Own.all(N.Cells.lanes(cs), l, y), a, n), +g: Hp.Spots.apart(N.Cells.notes(cs), a, n), +had: Re.All.had(gone, N.Cells.notes(cs)),
  +r: Re.Recs.now(rs, cs, u, w)) -> Pl.Clear(y, l, N.Cells.lanes(cs), rs, gone, a, n):
  (h, (had.apart(gone, N.Cells.notes(cs), a, n, had, g), recs.far(rs, cs, u, w, a, n, r, g)))

# The spans of another lane
# -------------------------

def pick.none(b: Bool, +k: Nat, +s: S.Space, +rest: List<&2, S.Lane>, +l: Nat, +only: List<&2, S.Lane>, h: {Bool.pick(Maybe<&2, S.Space>, b, Some{s}, S.Spaces.of(rest, l)) == None{} : Maybe<&2, S.Space>}, ih: {S.Spaces.of(rest, l) == None{} : Maybe<&2, S.Space>} -> {only == Nil{} : List<&2, S.Lane>}) ->
  {Bool.pick(List<&2, S.Lane>, b, [S.Lane{k, s}], only) == Nil{} : List<&2, S.Lane>}:
  match b:
    case True{}:
      K.none.some(S.Space, {[S.Lane{k, s}] == Nil{} : List<&2, S.Lane>}, s, Equal.sym(Maybe<&2, S.Space>, Some{s}, None{}, h))
    case False{}:
      ih(h)

def only.none(ss: List<&2, S.Lane>, +l: Nat, h: {S.Spaces.of(ss, l) == None{} : Maybe<&2, S.Space>}) -> {Re.Lanes.only(ss, l) == Nil{} : List<&2, S.Lane>}:
  match ss:
    case Nil{}:
      {==}
    case Con{S.Lane{+k, +s}, +rest}:
      pick.none(Nat.is_eq(k, l), k, s, rest, l, Re.Lanes.only(rest, l), h, g => only.none(rest, l, g))

def pick.some(b: Bool, +k: Nat, +s: S.Space, +rest: List<&2, S.Lane>, +l: Nat, +only: List<&2, S.Lane>, +t: S.Space, +y: Rt.Layout, h: {Bool.pick(Maybe<&2, S.Space>, b, Some{s}, S.Spaces.of(rest, l)) == Some{t} : Maybe<&2, S.Space>},
  ih: {S.Spaces.of(rest, l) == Some{t} : Maybe<&2, S.Space>} -> {S.Spaces.spans(only, y) == List.append(&2, Gc.Spot, S.Space.spans(y, t), Nil{}) : H.Spots()}) -> {S.Spaces.spans(Bool.pick(List<&2, S.Lane>, b, [S.Lane{k, s}], only), y) == List.append(&2, Gc.Spot, S.Space.spans(y, t), Nil{}) : H.Spots()}:
  match b:
    case True{}:
      %K.some.inj(S.Space, s, t, h) : {List.append(&2, Gc.Spot, S.Space.spans(y, s), Nil{}) == List.append(&2, Gc.Spot, S.Space.spans(y, _), Nil{}) : H.Spots()}
      {==}
    case False{}:
      ih(h)

def only.some(ss: List<&2, S.Lane>, +l: Nat, +t: S.Space, +y: Rt.Layout, h: {S.Spaces.of(ss, l) == Some{t} : Maybe<&2, S.Space>}) -> {Re.Own.spans(ss, l, y) == List.append(&2, Gc.Spot, S.Space.spans(y, t), Nil{}) : H.Spots()}:
  match ss:
    case Nil{}:
      K.none.some(S.Space, {Re.Own.spans(Nil{}, l, y) == List.append(&2, Gc.Spot, S.Space.spans(y, t), Nil{}) : H.Spots()}, t, h)
    case Con{S.Lane{+k, +s}, +rest}:
      pick.some(Nat.is_eq(k, l), k, s, rest, l, Re.Lanes.only(rest, l), t, y, h, g => only.some(rest, l, t, y, g))

def apart.nil(ps: H.Spots()) -> Ap.Apart(ps, Nil{}):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{_, _}, rest}:
      (Unit{}, apart.nil(rest))

def other.of(q: Maybe<&2, S.Space>, +ss: List<&2, S.Lane>, +y: Rt.Layout, +l: Nat, +i: Nat, +t: S.Space, +e: {S.Spaces.of(ss, l) == q : Maybe<&2, S.Space>}, +ne: No(Nat.is_eq(l, i)), +ei: Ap.Of(ss, i, t), +are: S.Yes(S.Spots.are_apart(S.Spaces.spans(ss, y)))) -> Ap.Apart(S.Space.spans(y, t), Re.Own.spans(ss, l, y)):
  match q:
    case None{}:
      %Equal.sym(List<&2, S.Lane>, Re.Lanes.only(ss, l), Nil{}, only.none(ss, l, e)) : Ap.Apart(S.Space.spans(y, t), S.Spaces.spans(_, y))
      apart.nil(S.Space.spans(y, t))
    case Some{+s}:
      %Equal.sym(H.Spots(), Re.Own.spans(ss, l, y), List.append(&2, Gc.Spot, S.Space.spans(y, s), Nil{}), only.some(ss, l, s, y, e)) : Ap.Apart(S.Space.spans(y, t), _)
      P.apart.both(S.Space.spans(y, t), S.Space.spans(y, s), Nil{}, Ap.two(ss, y, l, i, s, t, ne, e, ei, are), apart.nil(S.Space.spans(y, t)))

# LEMMA
def other(+ss: List<&2, S.Lane>, +y: Rt.Layout, +l: Nat, +i: Nat, +t: S.Space, +ne: No(Nat.is_eq(l, i)), +ei: Ap.Of(ss, i, t), +are: S.Yes(S.Spots.are_apart(S.Spaces.spans(ss, y)))) -> Ap.Apart(S.Space.spans(y, t), Re.Own.spans(ss, l, y)):
  other.of(S.Spaces.of(ss, l), ss, y, l, i, t, {==}, ne, ei, are)

# Notes
# -----

# each place of gs has another size than n
def Sizes(gs: H.Spots(), +n: Nat) -> Data:
  match gs:
    case Nil{}:
      Unit
    case Con{Gc.Spot{_, +k}, rest}:
      Gc.And(No(Nat.is_eq(n, k)), Sizes(rest, n))

def note.gone(gs: H.Spots(), +ps: H.Spots(), +a: Nat, +n: Nat, h: Re.All.had(gs, ps), z: Sizes(gs, n), +are: S.Yes(S.Spots.are_apart(ps)), +g: Gc.Spots.has(ps, a, n)) -> Hp.Spots.apart(gs, a, n):
  match gs h z:
    case Nil{} _ _:
      Unit{}
    case Con{Gc.Spot{+b, +k}, rest} Tuple{x, r} Tuple{ne, zs}:
      (Ar.has.two(ps, a, n, b, k, ne, are, g, x), note.gone(rest, ps, a, n, r, zs, are, g))

def note.recs(rs: Re.Recs(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +a: Nat, +n: Nat, +ne: No(Nat.is_eq(n, 6n)), r: Re.Recs.now(rs, cs, u, w), +are: S.Yes(S.Spots.are_apart(N.Cells.notes(cs))), +g: Gc.Spots.has(N.Cells.notes(cs), a, n)) -> Pl.Recs.clear(rs, a, n):
  match rs r:
    case Nil{} _:
      Unit{}
    case Con{Re.Rec{+id, _, _}, rest} Tuple{Tuple{x, _}, Tuple{_, r1}}:
      (Ar.has.two(N.Cells.notes(cs), a, n, id, 6n, ne, are, g, x), note.recs(rest, cs, u, w, a, n, ne, r1, are, g))

# LEMMA. A note that is no record, and has not the size of a piece
def note(+y: Rt.Layout, +l: Nat, +cs: S.Cells, +rs: Re.Recs(), +gone: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +a: Nat, +n: Nat, +ne: No(Nat.is_eq(n, 6n)), +z: Sizes(gone, n), +had: Re.All.had(gone, N.Cells.notes(cs)), +r: Re.Recs.now(rs, cs, u, w), +are: S.Yes(S.Spots.are_apart(N.Cells.notes(cs))),
  +ap: Ap.Apart(N.Cells.notes(cs), S.Spaces.spans(N.Cells.lanes(cs), y)), +he: Wh.Held(y, cs), +g: Gc.Spots.has(N.Cells.notes(cs), a, n)) -> Pl.Clear(y, l, N.Cells.lanes(cs), rs, gone, a, n):
  (Wh.join(N.Cells.lanes(cs), l, y, a, n, own(N.Cells.lanes(cs), l, y, a, n, apart.at(N.Cells.notes(cs), S.Spaces.spans(N.Cells.lanes(cs), y), a, n, ap, g)), apart.at(N.Cells.notes(cs), Wh.Of(N.Cells.lanes(cs), l), a, n, Wh.notes(y, cs, l, he), g)), (note.gone(gone, N.Cells.notes(cs), a, n, had, z, are, g), note.recs(rs, cs, u, w, a, n, ne, r, are, g)))

# Records
# -------

# two notes that begin at another word are two notes
def has.other(ps: H.Spots(), +a: Nat, +n: Nat, +b: Nat, +m: Nat, +ne: No(Nat.is_eq(a, b)), +h: S.Yes(S.Spots.are_apart(ps)), g: Gc.Spots.has(ps, a, n), i: Gc.Spots.has(ps, b, m)) -> Pl.Far(a, n, b, m):
  match ps g i:
    case Nil{} e _:
      match e:
    case Con{Gc.Spot{+x, +k}, +rest} Inl{Tuple{+e, +f}} Inl{Tuple{+e2, _}}:
      K.ft(Pl.Far(a, n, b, m), Equal.trans(Bool, True{}, Nat.is_eq(a, b), False{}, Equal.sym(Bool, Nat.is_eq(a, b), True{}, (%e : {Nat.is_eq(_, b) == True{} : Bool}; %e2 : {Nat.is_eq(x, _) == True{} : Bool}; K.eq.refl(x))), ne))
    case Con{Gc.Spot{+x, +k}, +rest} Inl{Tuple{+e, +f}} Inr{i1}:
      Ar.head.apart(rest, x, k, a, n, b, m, e, f, K.and.l(S.Spots.miss(rest, Gc.Spot{x, k}), S.Spots.are_apart(rest), h), i1)
    case Con{Gc.Spot{+x, +k}, +rest} Inr{g1} Inl{Tuple{+e, +f}}:
      far.swap(b, m, a, n, Ar.head.apart(rest, x, k, b, m, a, n, e, f, K.and.l(S.Spots.miss(rest, Gc.Spot{x, k}), S.Spots.are_apart(rest), h), g1))
    case Con{Gc.Spot{+x, +k}, +rest} Inr{g1} Inr{i1}:
      has.other(rest, a, n, b, m, ne, K.and.r(S.Spots.miss(rest, Gc.Spot{x, k}), S.Spots.are_apart(rest), h), g1, i1)

# The halves of a record that a task reads: its frame, who left, and where. None of them is one that a harmless word may be
def Half.read(+p: Nat) -> Data:
  Gc.Alt(Gc.Le(1n+p, 2n), Gc.And(Gc.Le(6n, p), Gc.Le(1n+p, 9n)))

def side(+d: Nat, +p: Nat, +q: Nat, h: Gc.Alt(Gc.Le(1n+p, q), Gc.Le(1n+q, p))) -> Gc.Alt(Gc.Le(1n+Nat.add(d, p), Nat.add(d, q)), Gc.Le(1n+Nat.add(d, q), Nat.add(d, p))):
  match h:
    case Inl{+e}:
      Inl{Li.le([d, p, q], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, (e, Unit{}), {==})}
    case Inr{+e}:
      Inr{Li.le([d, p, q], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{2n}}}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (e, Unit{}), {==})}

def high(+p: Nat, +q: Nat, h: Half.read(p), +l: Gc.Le(9n, q)) -> Gc.Alt(Gc.Le(1n+p, q), Gc.Le(1n+q, p)):
  match h:
    case Inl{e}:
      Inl{K.le.trans(1n+p, 9n, q, K.le.trans(1n+p, 2n, 9n, e, {==}), l)}
    case Inr{Tuple{_, e}}:
      Inl{K.le.trans(1n+p, 9n, q, e, l)}

def middle(+p: Nat, +q: Nat, h: Half.read(p), +l: Gc.Le(2n, q), +m: Gc.Le(1n+q, 6n)) -> Gc.Alt(Gc.Le(1n+p, q), Gc.Le(1n+q, p)):
  match h:
    case Inl{e}:
      Inl{K.le.trans(1n+p, 2n, q, e, l)}
    case Inr{Tuple{e, _}}:
      Inr{K.le.trans(1n+q, 6n, p, m, e)}

def harmless(+u: Mm.Buffers, +id: Nat, +i: U32, +x: U32, +p: Nat, +hp: Half.read(p), h: Gc.Alt(Re.Half.unread(i), Re.Half.none(u, id, i, x))) -> Gc.Alt(Gc.Le(1n+p, U32.to_nat(i)), Gc.Le(1n+U32.to_nat(i), p)):
  match h:
    case Inl{Inl{+e}}:
      %Equal.sym(U32, i, 9, e) : Gc.Alt(Gc.Le(1n+p, U32.to_nat(_)), Gc.Le(1n+U32.to_nat(_), p))
      high(p, 9n, hp, {==})
    case Inl{Inr{+e}}:
      %Equal.sym(U32, i, 10, e) : Gc.Alt(Gc.Le(1n+p, U32.to_nat(_)), Gc.Le(1n+U32.to_nat(_), p))
      high(p, 10n, hp, {==})
    case Inr{Tuple{Inl{+e}, _}}:
      %Equal.sym(U32, i, 2, e) : Gc.Alt(Gc.Le(1n+p, U32.to_nat(_)), Gc.Le(1n+U32.to_nat(_), p))
      middle(p, 2n, hp, {==}, {==})
    case Inr{Tuple{Inr{+e}, _}}:
      %Equal.sym(U32, i, 3, e) : Gc.Alt(Gc.Le(1n+p, U32.to_nat(_)), Gc.Le(1n+U32.to_nat(_), p))
      middle(p, 3n, hp, {==}, {==})

def read.few(+p: Nat, h: Half.read(p)) -> Gc.Le(1n+p, 12n):
  match h:
    case Inl{e}:
      K.le.trans(1n+p, 2n, 12n, e, {==})
    case Inr{Tuple{_, e}}:
      K.le.trans(1n+p, 9n, 12n, e, {==})

def skip.if(b: Bool, +cs: S.Cells, +u: Mm.Buffers, +ids: Re.Nats(), +a: Nat, +id: Nat, +i: U32, +x: U32, +p: Nat, +e: {Nat.is_eq(a, id) == b : Bool}, +hp: Half.read(p), +hi: Gc.Le(1n+U32.to_nat(i), 12n), +iz: S.Yes(S.Nats.has(ids, a)), h: Gc.Alt(No(S.Nats.has(ids, id)), Gc.Alt(Re.Half.unread(i), Re.Half.none(u, id, i, x))),
  +are: S.Yes(S.Spots.are_apart(N.Cells.notes(cs))), +g: Gc.Spots.has(N.Cells.notes(cs), a, 6n), +j: Gc.Spots.has(N.Cells.notes(cs), id, 6n)) ->
  Gc.Alt(Gc.Le(1n+Nat.add(Nat.double(a), p), Nat.add(Nat.double(id), U32.to_nat(i))), Gc.Le(1n+Nat.add(Nat.double(id), U32.to_nat(i)), Nat.add(Nat.double(a), p))):
  match b h:
    case True{} Inl{no}:
      K.ft((Gc.Alt(Gc.Le(1n+Nat.add(Nat.double(a), p), Nat.add(Nat.double(id), U32.to_nat(i))), Gc.Le(1n+Nat.add(Nat.double(id), U32.to_nat(i)), Nat.add(Nat.double(a), p)))),
        Equal.trans(Bool, True{}, S.Nats.has(ids, a), False{}, Equal.sym(Bool, S.Nats.has(ids, a), True{}, iz), (%Equal.sym(Nat, a, id, K.eq.nat(a, id, e)) : No(S.Nats.has(ids, _)); no)))
    case True{} Inr{r}:
      %K.eq.nat(a, id, e) : Gc.Alt(Gc.Le(1n+Nat.add(Nat.double(a), p), Nat.add(Nat.double(_), U32.to_nat(i))), Gc.Le(1n+Nat.add(Nat.double(_), U32.to_nat(i)), Nat.add(Nat.double(a), p)))
      side(Nat.double(a), p, U32.to_nat(i), harmless(u, id, i, x, p, hp, r))
    case False{} _:
      Pl.skip.one(a, 6n, p, id, U32.to_nat(i), read.few(p, hp), hi, has.other(N.Cells.notes(cs), a, 6n, id, 6n, e, are, g, j))

# LEMMA. No harmless word is in a half that a task reads
def skip(rs: Re.Recs(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +a: Nat, +p: Nat, +hp: Half.read(p), +iz: S.Yes(S.Nats.has(ids, a)), h: Re.Recs.harmless(rs, ids, u), r: Re.Recs.now(rs, cs, u, w), +are: S.Yes(S.Spots.are_apart(N.Cells.notes(cs))), +g: Gc.Spots.has(N.Cells.notes(cs), a, 6n)) ->
  Pl.Skip(rs, Nat.add(Nat.double(a), p)):
  match rs h r:
    case Nil{} _ _:
      Unit{}
    case Con{Re.Rec{+id, +i, +x}, rest} Tuple{h0, h1} Tuple{Tuple{j, hi}, Tuple{_, r1}}:
      (skip.if(Nat.is_eq(a, id), cs, u, ids, a, id, i, x, p, {==}, hp, hi, iz, h0, are, g, j), skip(rest, cs, u, w, ids, a, p, hp, iz, h1, r1, are, g))

# Numbers of 32 bits
# ------------------

def fit.one(+a: Nat, +n: Nat, +z: U32, +h: Gc.Le(Nat.add(n, a), U32.to_nat(U32.shrn(z, 1n)))) -> Pc.Fits(Nat.add(Nat.double(a), Nat.double(n))):
  +q = U32.to_nat(U32.shrn(z, 1n))
  +t = U32.to_nat(z)
  Nm.fits.le(Nu.n32(), Nat.add(Nat.double(a), Nat.double(n)), t,
    Li.le([a, n, q, t], [Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Li.E.v{2n}}, Li.Two{Li.E.d{Li.E.v{2n}}, Li.E.v{3n}}], Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.d{Li.E.v{1n}}}, Li.E.v{3n}, (h, (h, (Pl.half.le(z), Unit{}))), {==}), Na.to.fits(z))

# LEMMA. All places in a memory of z halves
def fits(ps: H.Spots(), +z: U32, h: Ap.Within(ps, 0n, U32.to_nat(U32.shrn(z, 1n)))) -> Me2.Fit(ps):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{Tuple{_, x}, r}:
      (fit.one(a, n, z, x), fits(rest, z, r))

def fit.at(ps: H.Spots(), +a: Nat, +n: Nat, h: Me2.Fit(ps), g: Gc.Spots.has(ps, a, n)) -> Pc.Fits(Nat.add(Nat.double(a), Nat.double(n))):
  match ps h g:
    case Nil{} _ e:
      match e:
    case Con{Gc.Spot{+x, +k}, _} Tuple{c, _} Inl{Tuple{+e, +f}}:
      %e : Pc.Fits(Nat.add(Nat.double(_), Nat.double(n)))
      %f : Pc.Fits(Nat.add(Nat.double(x), Nat.double(_)))
      c
    case Con{Gc.Spot{_, _}, rest} Tuple{_, h1} Inr{g1}:
      fit.at(rest, a, n, h1, g1)

def recs.fit(rs: Re.Recs(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, r: Re.Recs.now(rs, cs, u, w), +f: Me2.Fit(N.Cells.notes(cs))) -> Pl.Recs.fit(rs):
  match rs r:
    case Nil{} _:
      Unit{}
    case Con{Re.Rec{+id, +i, _}, rest} Tuple{Tuple{x, +hi}, Tuple{_, r1}}:
      (Nm.fits.le(Nu.n32(), Nat.add(Nat.double(id), U32.to_nat(i)), Nat.add(Nat.double(id), 12n), K.le.mono(Nat.double(id), U32.to_nat(i), 12n, K.le.trans(U32.to_nat(i), 1n+U32.to_nat(i), 12n, K.le.succ(U32.to_nat(i), U32.to_nat(i), K.le.refl(U32.to_nat(i))), hi)), fit.at(N.Cells.notes(cs), id, 6n, f, x)),
        recs.fit(rest, cs, u, w, r1, f))
