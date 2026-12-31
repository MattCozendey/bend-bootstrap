import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/lane_major.bend as Ma
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/rel.bend as Lr
import ./lanes_words.bend as Lw
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_apart.bend as Ap
import ./lanes_now.bend as N
import ./lanes_pieces.bend as P
import ./lanes_saved.bend as Sa
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_cells_told.bend as Td

# A turn that shows no cell
# =========================
#
# The lane writes some halves of records (rs), and shows nothing, takes nothing and gives nothing back. Then only the words of these records are new in the memory of the state. Nobody asks what the halves say as a word, so
# there the memory says "any word". Step of ./lanes_rest.bend comes from what the turn writes (Keeps), and Told.new of ./lanes_rest_all.bend from nothing else.

def Mem() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

def Any() -> Nt.Wd:
  Nt.Wd.raw{Nil{}}

def Puts(rs: Re.Recs()) -> List<&2, S.Put>:
  match rs:
    case Nil{}:
      Nil{}
    case Con{Re.Rec{+id, +i, _}, rest}:
      Con{S.Put{Nat.add(Td.Words(i), id), Any()}, Puts(rest)}

def With(+rs: Re.Recs(), cs: S.Cells) -> S.Cells:
  match cs:
    case S.Cells{+m, +shown, +notes, +ss}:
      S.Cells{S.Puts.on(Puts(rs), m), shown, notes, ss}

# Lists of places
# ---------------

def had.more(ps: Spots(), +q: Gc.Spot, +qs: Spots(), h: Re.All.had(ps, qs)) -> Re.All.had(ps, Con{q, qs}):
  match ps q h:
    case Nil{} _ _:
      Unit{}
    case Con{Gc.Spot{_, _}, +rest} Gc.Spot{+b, +k} Tuple{a, r}:
      (Inr{a}, had.more(rest, Gc.Spot{b, k}, qs, r))

def had.self(ps: Spots()) -> Re.All.had(ps, ps):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest}:
      (Inl{({==}, {==})}, had.more(rest, Gc.Spot{a, n}, rest, had.self(rest)))

def right.in(xs: Spots(), +ys: Spots(), +hi: Nat, h: Ap.Within(List.append(&2, Gc.Spot, xs, ys), 0n, hi)) -> Ap.Within(ys, 0n, hi):
  match xs h:
    case Nil{} h:
      h
    case Con{Gc.Spot{_, _}, +rest} Tuple{_, r}:
      right.in(rest, ys, hi, r)

# What the memory says there
# --------------------------

def Is.any(+m: Mem(), +a: Nat) -> Data:
  {Nt.Wds.get(m, a) == Some{Any()} : Maybe<&2, Nt.Wd>}

def any.if(b: Bool, +m: Mem(), +p: Nat, +a: Nat, +e: {Nat.is_eq(p, a) == b : Bool}, h: Is.any(m, a)) -> Is.any(Nt.Wds.set(m, p, Any()), a):
  match b:
    case True{}:
      %K.eq.nat(p, a, e) : Is.any(Nt.Wds.set(m, p, Any()), _)
      Ma.get.set(m, p, Any())
    case False{}:
      Ma.get.other(m, p, a, Any(), Any(), e, h)

# it stays there
def stays(rs: Re.Recs(), +m: Mem(), +a: Nat, h: Is.any(m, a)) -> Is.any(S.Puts.on(Puts(rs), m), a):
  match rs:
    case Nil{}:
      h
    case Con{Re.Rec{+id, +i, _}, +rest}:
      +p = Nat.add(Td.Words(i), id)
      stays(rest, Nt.Wds.set(m, p, Any()), a, any.if(Nat.is_eq(p, a), m, p, a, {==}, h))

def five(w: Nat, h: Gc.Le(Nat.double(w), 11n)) -> Gc.Le(w, 5n):
  match w:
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
    case 6n+p:
      K.ff(Gc.Le(6n+p, 5n), h)

# the word of the record is before the end of the memory
def before(+id: Nat, +i: U32, +hi: Nat, +a: Gc.Le(Nat.add(6n, id), hi), +b: Gc.Le(1n+U32.to_nat(i), 12n)) -> Gc.Le(1n+Nat.add(Td.Words(i), id), hi):
  +l = {five(Td.Words(i), K.le.trans(Nat.double(Td.Words(i)), U32.to_nat(i), 11n, Td.words.low(i), b)) : Gc.Le(Td.Words(i), 5n)}
  Li.le([Td.Words(i), id, hi], [Li.Two{Li.E.a{Li.E.k{6n}, Li.E.v{1n}}, Li.E.v{2n}}, Li.Two{Li.E.v{0n}, Li.E.k{5n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n}, (a, (l, Unit{})), {==})

def told(rs: Re.Recs(), +m: Mem(), +nn: Lr.Nums, +ms: Lw.Marks(), +w: Mm.Buffers, +n: U32, +sz: {W.Size(w, 1) == Some{n} : Maybe<&2, U32>}, +mo: Td.Most(n), i: Td.Recs.in(rs, Td.Words(n))) -> Se.Spots.told(Re.Rec.spots(rs), nn, ms, S.Puts.on(Puts(rs), m), w):
  match rs i:
    case Nil{} _:
      Unit{}
    case Con{Re.Rec{+id, +i, +x}, +rest} Tuple{Tuple{+a, +b}, r}:
      +p = Nat.add(Td.Words(i), id)
      +g = {stays(rest, Nt.Wds.set(m, p, Any()), p, Ma.get.set(m, p, Any())) : Is.any(S.Puts.on(Puts(Con{Re.Rec{id, i, x}, rest}), m), p)}
      (((%Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(S.Puts.on(Puts(Con{Re.Rec{id, i, x}, rest}), m), p), Some{Any()}, g) : Se.Word.told(_, nn, ms, w, p); Td.raw(nn, ms, w, n, p, sz, mo, before(id, i, Td.Words(n), a, b))), Unit{}), told(rest, Nt.Wds.set(m, p, Any()), nn, ms, w, n, sz, mo, r))

def fits.of(+w: Mm.Buffers, +n: U32, +sz: {W.Size(w, 1) == Some{n} : Maybe<&2, U32>}, h: Re.Memory.fits(w)) -> Td.Most(n):
  match h:
    case Tuple{+k, Tuple{+e, f}}:
      (%K.some.inj(U32, k, n, Equal.trans(Maybe<&2, U32>, Some{k}, W.Size(w, 1), Some{n}, Equal.sym(Maybe<&2, U32>, W.Size(w, 1), Some{k}, e), sz)) : Td.Most(_); f)

def notes.in(+shown: Spots(), +notes: Spots(), +own: Spots(), +hi: Nat, h: Ap.Within(List.append(&2, Gc.Spot, shown, List.append(&2, Gc.Spot, notes, own)), 0n, hi)) -> Ap.Within(notes, 0n, hi):
  Td.within.left(notes, own, 0n, hi, right.in(shown, List.append(&2, Gc.Spot, notes, own), hi, h))

# LEMMA: the memory of the state is the one of the buffers there
def new(+g: N.Prog, +rs: Re.Recs(), cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +s: {W.Size(w, 1) == W.Size(u, 1) : Maybe<&2, U32>}, +r: N.Cells.real(N.Prog.layout(g), u, cs), +h: Re.Recs.now(rs, cs, u, w), +f: Re.Memory.fits(w)) -> Al.Told.new(g, rs, cs, With(rs, cs), w):
  match cs r h:
    case S.Cells{+m, +shown, +notes, +ss} Tuple{_, Tuple{+n, Tuple{+e, +i}}} +h:
      +sz = {Equal.trans(Maybe<&2, U32>, W.Size(w, 1), W.Size(u, 1), Some{n}, s, e) : {W.Size(w, 1) == Some{n} : Maybe<&2, U32>}}
      (Nil{}, (Nil{}, (notes, (({==}, ({==}, had.self(notes))), told(rs, m, N.Prog.nums(g), N.Prog.marks(g), w, n, sz, fits.of(w, n, sz, f),
        Td.recs.in(rs, S.Cells{m, shown, notes, ss}, u, w, Td.Words(n), notes.in(shown, notes, S.Spaces.spans(ss, N.Prog.layout(g)), Td.Words(n), i), h))))))

# The step
# --------

def puts.more(vs: List<&2, S.Put>, +q: Gc.Spot, +ls: Spots(), h: S.Puts.in(vs, ls)) -> S.Puts.in(vs, Con{q, ls}):
  match vs q h:
    case Nil{} _ _:
      Unit{}
    case Con{S.Put{_, _}, +rest} Gc.Spot{+b, +k} Tuple{a, r}:
      (Inr{a}, puts.more(rest, Gc.Spot{b, k}, ls, r))

# each word is one of its record
def puts.self(rs: Re.Recs()) -> S.Puts.in(Puts(rs), Re.Rec.spots(rs)):
  match rs:
    case Nil{}:
      Unit{}
    case Con{Re.Rec{+id, +i, _}, +rest}:
      +p = Nat.add(Td.Words(i), id)
      (Inl{(K.le.refl(p), K.le.refl(1n+p))}, puts.more(Puts(rest), Gc.Spot{p, 1n}, Re.Rec.spots(rest), puts.self(rest)))

def puts.left(qs: Spots(), +vs: List<&2, S.Put>, +ls: Spots(), h: S.Puts.in(vs, ls)) -> S.Puts.in(vs, List.append(&2, Gc.Spot, qs, ls)):
  match qs:
    case Nil{}:
      h
    case Con{+q, +rest}:
      puts.more(vs, q, List.append(&2, Gc.Spot, rest, ls), puts.left(rest, vs, ls, h))

def nil.app(xs: Spots()) -> {List.append(&2, Gc.Spot, xs, Nil{}) == xs : Spots()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(Spots(), Spots(), l => Con{x, l}, List.append(&2, Gc.Spot, rest, Nil{}), rest, nil.app(rest))

# the cells of the state after the turn
def cells(+y: Rt.Layout, +l: Nat, +rs: Re.Recs(), cs: S.Cells, +fine: S.Cells.fine(y, cs), o: N.Spaces.order(N.Cells.lanes(cs), y), f: N.Spaces.few(N.Cells.lanes(cs))) -> Re.Cells.step(y, l, rs, Nil{}, cs, With(rs, cs)):
  match cs fine o f:
    case S.Cells{+m, +shown, +notes, +ss} +fine o f:
      ((fine, fine), (((Nil{}, ({==}, Unit{})), {==}), (((((Nil{}, (notes, ({==}, (Unit{}, had.self(notes))))), (%Equal.sym(Spots(), List.append(&2, Gc.Spot, notes, Nil{}), notes, nil.app(notes)) : Re.All.had(notes, _); had.self(notes)))), (Unit{}, Unit{})),
        ((o, f), (Puts(rs), ({==}, puts.left(Re.Own.spans(ss, l, y), Puts(rs), Re.Rec.spots(rs), puts.self(rs))))))))

# LEMMA: the step
def step(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), k: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, Nil{}), u, w), +fine: S.Cells.fine(N.Prog.layout(g), cs), o: N.Spaces.order(N.Cells.lanes(cs), N.Prog.layout(g)), f: N.Spaces.few(N.Cells.lanes(cs)),
  n: Re.Recs.now(rs, cs, u, w), lf: Re.Links.fine(ls), e: Re.Ends.right(l, g, With(rs, cs), w), mf: Re.Memory.fits(w)) -> Re.Step(g, l, rs, ls, Nil{}, cs, With(rs, cs), u, w):
  ((hl, ro), (k, (cells(N.Prog.layout(g), l, rs, cs, fine, o, f), ((Inl{{==}}, n), (lf, (e, mf))))))
