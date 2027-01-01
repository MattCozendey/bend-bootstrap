# The start of a dispatch: the word that the first lane writes first of all
# ==========================================================================
#
# Started of ./lanes_now.bend is bs, or bs with the answer of the host in the word 34 or 38 of control. Here: no buffer gets longer or shorter, all other words stay, and after the first lane nothing is to be done. So the sizes that a dispatch needs (M.Fits) are as in bs.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_lane.bend as L
import ./lanes_host.bend as H

def Mu() -> Data:
  Maybe<&2, U32>

def Mbs() -> Data:
  Maybe<&2, Mm.Buffers>

def Ours(+j: U32) -> Data:
  Gc.Alt({j == 34 : U32}, {j == 38 : U32})

# u is bs, or bs with one word written
def Wrote(+bs: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.Alt({u == bs : Mm.Buffers}, Hp.Ex(U32, j => Hp.Ex(U32, q => Gc.And(Ours(j), {Me.Write(bs, 0, j, q) == Some{u} : Mbs()}))))

def Which(+m: Mu()) -> Data:
  Gc.Alt({m == None{} : Mu()}, Hp.Ex(U32, j => Gc.And(Ours(j), {m == Some{j} : Mu()})))

def which.two(a: Bool, b: Bool) -> Which(Bool.pick(Mu(), a, Some{34}, Bool.pick(Mu(), b, Some{38}, None{}))):
  match a b:
    case True{} _:
      Inr{(34, (Inl{{==}}, {==}))}
    case False{} True{}:
      Inr{(38, (Inr{{==}}, {==}))}
    case False{} False{}:
      Inl{{==}}

def which.if(a: Bool, +m: Mu(), h: Which(m)) -> Which(Bool.pick(Mu(), a, m, None{})):
  match a:
    case True{}:
      h
    case False{}:
      Inl{{==}}

def which(+two: Nat, +bs: Mm.Buffers) -> Which(N.Owed(two, bs)):
  which.if(N.Word.says(Me.Read(bs, 0, 0), 0), N.Owed.word(two, bs), which.two(Bool.or(N.Word.says(S.Link(bs, two, G.At.asks()), 1), N.Owed.own(two, bs)), N.Word.says(S.Link(bs, two, G.At.asks()), 2)))

def wrote.put(m: Mbs(), +bs: Mm.Buffers, +j: U32, +q: U32, +o: Ours(j), e: {Me.Write(bs, 0, j, q) == m : Mbs()}) -> Wrote(bs, N.Started.or(m, bs)):
  match m e:
    case None{} _:
      Inl{{==}}
    case Some{+u} e:
      Inr{(j, (q, (o, e)))}

def wrote.read(m: Mu(), +bs: Mm.Buffers, +j: U32, +o: Ours(j)) -> Wrote(bs, N.Started.or(Maybe.bind(&2, U32, Mm.Buffers, m, +q => Me.Write(bs, 0, j, q)), bs)):
  match m:
    case None{}:
      Inl{{==}}
    case Some{+q}:
      wrote.put(Me.Write(bs, 0, j, q), bs, j, q, o, {==})

def wrote.of(+i: Mu(), +bs: Mm.Buffers, h: Which(i)) -> Wrote(bs, N.Started.or(N.Started.put(i, bs), bs)):
  match h:
    case Inl{e}:
      %Equal.sym(Mu(), i, None{}, e) : Wrote(bs, N.Started.or(N.Started.put(_, bs), bs))
      Inl{{==}}
    case Inr{Tuple{+j, Tuple{+o, e}}}:
      %Equal.sym(Mu(), i, Some{j}, e) : Wrote(bs, N.Started.or(N.Started.put(_, bs), bs))
      wrote.read(Me.Read(bs, 0, 4), bs, j, o)

# LEMMA
def wrote(+two: Nat, +bs: Mm.Buffers) -> Wrote(bs, N.Started(two, bs)):
  wrote.of(N.Owed(two, bs), bs, which(two, bs))

def size.of(+bs: Mm.Buffers, +u: Mm.Buffers, +b: U32, h: Wrote(bs, u)) -> {W.Size(u, b) == W.Size(bs, b) : Mu()}:
  match h:
    case Inl{e}:
      %Equal.sym(Mm.Buffers, u, bs, e) : {W.Size(_, b) == W.Size(bs, b) : Mu()}
      {==}
    case Inr{Tuple{+j, Tuple{+q, Tuple{_, e}}}}:
      W.size(bs, 0, j, q, u, b, e)

# LEMMA: the sizes stay
def size(+two: Nat, +bs: Mm.Buffers, +b: U32) -> {W.Size(N.Started(two, bs), b) == W.Size(bs, b) : Mu()}:
  size.of(bs, N.Started(two, bs), b, wrote(two, bs))

def other.of(+bs: Mm.Buffers, +u: Mm.Buffers, +b: U32, +i: U32, h: Wrote(bs, u), +x: {W.Apart(0, 34, b, i) == True{} : Bool}, +y: {W.Apart(0, 38, b, i) == True{} : Bool}) -> {Me.Read(u, b, i) == Me.Read(bs, b, i) : Mu()}:
  match h:
    case Inl{e}:
      %Equal.sym(Mm.Buffers, u, bs, e) : {Me.Read(_, b, i) == Me.Read(bs, b, i) : Mu()}
      {==}
    case Inr{Tuple{+j, Tuple{+q, Tuple{Inl{o}, e}}}}:
      W.other(bs, 0, j, q, u, b, i, e, (%Equal.sym(U32, j, 34, o) : {W.Apart(0, _, b, i) == True{} : Bool}; x))
    case Inr{Tuple{+j, Tuple{+q, Tuple{Inr{o}, e}}}}:
      W.other(bs, 0, j, q, u, b, i, e, (%Equal.sym(U32, j, 38, o) : {W.Apart(0, _, b, i) == True{} : Bool}; y))

# LEMMA: all other words stay
def other(+two: Nat, +bs: Mm.Buffers, +b: U32, +i: U32, +x: {W.Apart(0, 34, b, i) == True{} : Bool}, +y: {W.Apart(0, 38, b, i) == True{} : Bool}) -> {Me.Read(N.Started(two, bs), b, i) == Me.Read(bs, b, i) : Mu()}:
  other.of(bs, N.Started(two, bs), b, i, wrote(two, bs), x, y)

# LEMMA: after the first lane nothing is owed
def later(l: Nat, +two: Nat, +bs: Mm.Buffers, h: Gc.Le(1n, l)) -> {N.Now(l, two, bs) == bs : Mm.Buffers}:
  match l h:
    case 0n h:
      K.ff({N.Now(0n, two, bs) == bs : Mm.Buffers}, h)
    case 1n+_ _:
      {==}

def whole(+two: Nat, +bs: Mm.Buffers, +b: U32, h: M.Whole(bs, b)) -> M.Whole(N.Started(two, bs), b):
  match h:
    case Tuple{+n, Tuple{s, p}}:
      (n, (Equal.trans(Mu(), W.Size(N.Started(two, bs), b), W.Size(bs, b), Some{n}, size(two, bs, b), s), p))

# LEMMA: what a dispatch needs of the buffers
def fits(d: M.Disp, +two: Nat, +w: Nat, +bs: Mm.Buffers, h: M.Fits(d, two, w, bs)) -> M.Fits(d, two, w, N.Started(two, bs)):
  match d h:
    case M.Disp{+n, +sz, +k} Tuple{a, Tuple{b, Tuple{Tuple{s, c}, Tuple{e, Tuple{r, Tuple{Tuple{+t, Tuple{g, f}}, Tuple{w1, w2}}}}}}}:
      (a, (b, ((Equal.trans(Mu(), W.Size(N.Started(two, bs), 0), W.Size(bs, 0), Some{sz}, size(two, bs, 0), s), c), (e, (Equal.trans(Mu(), Me.Read(N.Started(two, bs), 3, 4), Me.Read(bs, 3, 4), Some{Gr.U(two)}, other(two, bs, 3, 4, {==}, {==}), r),
        ((t, (Equal.trans(Mu(), Me.Read(N.Started(two, bs), 0, 2), Me.Read(bs, 0, 2), Some{t}, other(two, bs, 0, 2, {==}, {==}), g), f)), (whole(two, bs, 1, w1), whole(two, bs, 2, w2))))))))

# WHEN NOTHING IS OWED
# --------------------

def says.of(m: Mu(), +x: U32, +y: U32, e: {m == Some{y} : Mu()}) -> {N.Word.says(m, x) == U32.is_eq(y, x) : Bool}:
  match m e:
    case None{} e:
      K.none.some(U32, {N.Word.says(None{}, x) == U32.is_eq(y, x) : Bool}, y, e)
    case Some{+z} e:
      Equal.cong(U32, Bool, q => U32.is_eq(q, x), z, y, K.some.inj(U32, z, y, e))

def none.of(+two: Nat, +bs: Mm.Buffers, e: {N.Owed(two, bs) == None{} : Mu()}) -> {N.Started(two, bs) == bs : Mm.Buffers}:
  %Equal.sym(Mu(), N.Owed(two, bs), None{}, e) : {N.Started.or(N.Started.put(_, bs), bs) == bs : Mm.Buffers}
  {==}

def owed.asks(+two: Nat, +bs: Mm.Buffers, +s: U32, +hs: S.Control.is(bs, 0, s), h: H.No(U32.is_eq(s, 0))) -> {N.Owed(two, bs) == None{} : Mu()}:
  %Equal.sym(Bool, N.Word.says(Me.Read(bs, 0, 0), 0), False{}, Equal.trans(Bool, N.Word.says(Me.Read(bs, 0, 0), 0), U32.is_eq(s, 0), False{}, says.of(Me.Read(bs, 0, 0), 0, s, hs), h)) : {Bool.pick(Mu(), _, N.Owed.word(two, bs), None{}) == None{} : Mu()}
  {==}

def pick.none(b: Bool) -> {Bool.pick(Mu(), b, None{}, None{}) == None{} : Mu()}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def owed.quiet(+two: Nat, +bs: Mm.Buffers, +a: U32, +p: U32, +m: U32, +ha: S.Link.is(bs, two, G.At.asks(), a), +hp: S.Link.is(bs, two, G.At.short(), p), +hm: S.Link.is(bs, two, G.At.mode(), m), +e: {a == 0 : U32}, +np: H.No(U32.is_eq(p, 2)), +nm: H.No(U32.is_eq(m, G.Mode.asked()))) -> {N.Owed(two, bs) == None{} : Mu()}:
  +ask = {(%e : S.Link.is(bs, two, G.At.asks(), _); ha) : {S.Link(bs, two, G.At.asks()) == Some{0} : Mu()}}
  %Equal.sym(Mu(), S.Link(bs, two, G.At.asks()), Some{0}, ask) :
    {Bool.pick(Mu(), N.Word.says(Me.Read(bs, 0, 0), 0), Bool.pick(Mu(), Bool.or(N.Word.says(_, 1), Bool.and(N.Word.says(_, 0), Bool.or(N.Word.says(S.Link(bs, two, G.At.short()), 2), N.Word.says(S.Link(bs, two, G.At.mode()), G.Mode.asked())))), Some{34}, Bool.pick(Mu(), N.Word.says(_, 2), Some{38}, None{})), None{}) == None{} : Mu()}
  %Equal.sym(Bool, N.Word.says(S.Link(bs, two, G.At.short()), 2), False{}, Equal.trans(Bool, N.Word.says(S.Link(bs, two, G.At.short()), 2), U32.is_eq(p, 2), False{}, says.of(S.Link(bs, two, G.At.short()), 2, p, hp), np)) :
    {Bool.pick(Mu(), N.Word.says(Me.Read(bs, 0, 0), 0), Bool.pick(Mu(), Bool.or(_, N.Word.says(S.Link(bs, two, G.At.mode()), G.Mode.asked())), Some{34}, None{}), None{}) == None{} : Mu()}
  %Equal.sym(Bool, N.Word.says(S.Link(bs, two, G.At.mode()), G.Mode.asked()), False{}, Equal.trans(Bool, N.Word.says(S.Link(bs, two, G.At.mode()), G.Mode.asked()), U32.is_eq(m, G.Mode.asked()), False{}, says.of(S.Link(bs, two, G.At.mode()), G.Mode.asked(), m, hm), nm)) :
    {Bool.pick(Mu(), N.Word.says(Me.Read(bs, 0, 0), 0), Bool.pick(Mu(), _, Some{34}, None{}), None{}) == None{} : Mu()}
  pick.none(N.Word.says(Me.Read(bs, 0, 0), 0))

def owed.open(+two: Nat, +bs: Mm.Buffers, h: L.Question.open(bs, two)) -> {N.Owed(two, bs) == None{} : Mu()}:
  match h:
    case Tuple{+s, Tuple{+x, Tuple{+a, Tuple{+p, Tuple{+m, Tuple{Tuple{+hs, Tuple{_, Tuple{+ha, Tuple{+hp, +hm}}}}, Tuple{Tuple{+np, Inl{Tuple{_, Tuple{+e, +nm}}}}, _}}}}}}}:
      owed.quiet(two, bs, a, p, m, ha, hp, hm, e, np, nm)
    case Tuple{+s, Tuple{+x, Tuple{+a, Tuple{+p, Tuple{+m, Tuple{Tuple{+hs, _}, Tuple{Tuple{_, Inr{Tuple{+e4, _}}}, _}}}}}}}:
      owed.asks(two, bs, 4, (%e4 : S.Control.is(bs, 0, _); hs), {==})

# LEMMA: in the middle of a dispatch the first lane has the count already
def none(+two: Nat, +bs: Mm.Buffers, h: L.Question.open(bs, two)) -> {N.Started(two, bs) == bs : Mm.Buffers}:
  none.of(two, bs, owed.open(two, bs, h))
