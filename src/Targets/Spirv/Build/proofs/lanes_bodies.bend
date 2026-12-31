# The words of the lane compiler are those of the link
# ====================================================
#
# ../group.bend writes flags into the headers of frames, by the tables of a home. ../../Link/proofs/rel.bend says the same words from the
# marks of the whole program: a mark says for a body and a frame which flags the headers have. Here: for a body the two are the same, when
# the program has the marks of this body, and no others under its name.

import Base
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/same.bend as Same
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/forks.bend as Fk
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Re
import ../group.bend as Bg
import ../../../../Compiler/Build/program.bend as Bp
import ./lanes_words.bend as Lw
import ../../../shared/place.bend as Pl
import ../../../shared/label.bend as Lb
import ../../Link/proofs/layout.bend as Ly

def Ws() -> Data:
  List<&2, Cd.Word32>

def Forks() -> Data:
  Bt.BitTree<Fk.Entry>

def Gs() -> Data:
  List<&2, Nc.Rejoin>

# The flags of a frame
# --------------------

def Fork(+t: Forks(), +u: Bg.Loud(), +f: Nt.Fn) -> Bool:
  Bool.and(Bg.Entry.is_some(Fk.Frames.at(t, f)), Bg.Loud.is(Bt.BitTree.get32(Nt.Fn, u, U32.from_nat(Sl.Fn.num(f))), f))

# the flags that a header of f has in a body with the tables t, u and gs
def Flags(+t: Forks(), +u: Bg.Loud(), +gs: Gs(), +f: Nt.Fn) -> U32:
  Re.Bits(Fork(t, u, f), Bg.Rejoins.has(gs, f))

# One body
# --------

# the marks ms give each header of ws in the body c the flags of its tables
def Heads(ws: Ws(), +ms: Re.Marks(), +c: Nt.Fn, +t: Forks(), +u: Bg.Loud(), +gs: Gs()) -> Data:
  match ws:
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.k{_}, rest}}:
      K.P2({Re.Marks.bits(ms, c, f) == Flags(t, u, gs, f) : U32}, Heads(rest, ms, c, t, u, gs))
    case Con{_, Con{_, rest}}:
      Heads(rest, ms, c, t, u, gs)
    case _:
      Unit

def two(+a: Cd.Word32, +b: Cd.Word32, +xs: Ws(), +ys: Ws(), e: {xs == ys : Ws()}) -> {Con{a, Con{b, xs}} == Con{a, Con{b, ys}} : Ws()}:
  Equal.cong(Ws(), Ws(), z => Con{a, Con{b, z}}, xs, ys, e)

def words(ws: Ws(), +n: Re.Nums, +t: Forks(), +u: Bg.Loud(), +gs: Gs(), h: Heads(ws, Re.Nums.marks(n), Re.Marks.here(Re.Nums.marks(n)), t, u, gs)) -> {Bg.Words.flags(ws, t, u, gs) == Re.Words.here(n, ws) : Ws()}:
  match ws:
    case Nil{}:
      {==}
    case Con{Cd.Word32.fn{+f}, Nil{}}:
      {==}
    case Con{Cd.Word32.k{+x}, Nil{}}:
      {==}
    case Con{Cd.Word32.label{+k}, Nil{}}:
      {==}
    case Con{Cd.Word32.high{+k, +v}, Nil{}}:
      {==}
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.k{+x}, +rest}}:
      (+e, r) = h
      %Equal.sym(U32, Re.Marks.bits(Re.Nums.marks(n), Re.Marks.here(Re.Nums.marks(n)), f), Flags(t, u, gs, f), e) :
        {Bg.Words.flags(Con{Cd.Word32.fn{f}, Con{Cd.Word32.k{x}, rest}}, t, u, gs) == Con{Cd.Word32.fn{f}, Con{Cd.Word32.k{Bool.pick(U32, Bg.High.is_frame(x), U32.or(x, _), x)}, Re.Words.here(n, rest)}} : Ws()}
      two(Cd.Word32.fn{f}, Cd.Word32.k{Bool.pick(U32, Bg.High.is_frame(x), U32.or(x, Flags(t, u, gs, f)), x)}, Bg.Words.flags(rest, t, u, gs), Re.Words.here(n, rest), words(rest, n, t, u, gs, r))
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.label{+k}, +rest}}:
      two(Cd.Word32.fn{f}, Cd.Word32.label{k}, Bg.Words.flags(rest, t, u, gs), Re.Words.here(n, rest), words(rest, n, t, u, gs, h))
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.high{+k, +v}, +rest}}:
      two(Cd.Word32.fn{f}, Cd.Word32.high{k, v}, Bg.Words.flags(rest, t, u, gs), Re.Words.here(n, rest), words(rest, n, t, u, gs, h))
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.fn{+g}, +rest}}:
      two(Cd.Word32.fn{f}, Cd.Word32.fn{g}, Bg.Words.flags(rest, t, u, gs), Re.Words.here(n, rest), words(rest, n, t, u, gs, h))
    case Con{Cd.Word32.k{+x}, Con{+b, +rest}}:
      two(Cd.Word32.k{x}, b, Bg.Words.flags(rest, t, u, gs), Re.Words.here(n, rest), words(rest, n, t, u, gs, h))
    case Con{Cd.Word32.label{+k}, Con{+b, +rest}}:
      two(Cd.Word32.label{k}, b, Bg.Words.flags(rest, t, u, gs), Re.Words.here(n, rest), words(rest, n, t, u, gs, h))
    case Con{Cd.Word32.high{+k, +v}, Con{+b, +rest}}:
      two(Cd.Word32.high{k, v}, b, Bg.Words.flags(rest, t, u, gs), Re.Words.here(n, rest), words(rest, n, t, u, gs, h))

# What the marks of a program give
# --------------------------------

# each mark for a header in the body c has the flags of the tables of c
def Agrees(ms: Re.Marks(), +c: Nt.Fn, +t: Forks(), +u: Bg.Loud(), +gs: Gs()) -> Data:
  match ms:
    case Nil{}:
      Unit
    case Con{Re.Mark.at{_}, rest}:
      Agrees(rest, c, t, u, gs)
    case Con{Re.Mark.lane{}, rest}:
      Agrees(rest, c, t, u, gs)
    case Con{Re.Mark{+d, +f, +a, +b}, rest}:
      K.P2(Either<&2, &2, {Nt.Fn.is_eq(d, c) == False{} : Bool}, {Re.Bits(a, b) == Flags(t, u, gs, f) : U32}>, Agrees(rest, c, t, u, gs))

# there is a mark for a header of f in the body c
def Has(ms: Re.Marks(), +c: Nt.Fn, +f: Nt.Fn) -> Data:
  match ms:
    case Nil{}:
      Empty
    case Con{Re.Mark.at{_}, rest}:
      Has(rest, c, f)
    case Con{Re.Mark.lane{}, rest}:
      Has(rest, c, f)
    case Con{Re.Mark{+d, +g, _, _}, rest}:
      Either<&2, &2, {Bool.and(Nt.Fn.is_eq(d, c), Nt.Fn.is_eq(g, f)) == True{} : Bool}, Has(rest, c, f)>

def same.fn(+g: Nt.Fn, +f: Nt.Fn, +t: Forks(), +u: Bg.Loud(), +gs: Gs(), +x: U32, e: {x == Flags(t, u, gs, g) : U32}, q: {Nt.Fn.is_eq(g, f) == True{} : Bool}) -> {x == Flags(t, u, gs, f) : U32}:
  %Same.fn.eq(g, f, q) : {x == Flags(t, u, gs, _) : U32}
  e

def hit(z: Bool, +d: Nt.Fn, +g: Nt.Fn, +a: Bool, +b: Bool, +c: Nt.Fn, +f: Nt.Fn, +t: Forks(), +u: Bg.Loud(), +gs: Gs(), +r: U32, +q: {Bool.and(Nt.Fn.is_eq(d, c), Nt.Fn.is_eq(g, f)) == z : Bool},
  w: Either<&2, &2, {Nt.Fn.is_eq(d, c) == False{} : Bool}, {Re.Bits(a, b) == Flags(t, u, gs, g) : U32}>, i: {z == False{} : Bool} -> {r == Flags(t, u, gs, f) : U32}) -> {Bool.pick(U32, z, Re.Bits(a, b), r) == Flags(t, u, gs, f) : U32}:
  match z w:
    case False{} _:
      i({==})
    case True{} Inl{n}:
      K.ft({Re.Bits(a, b) == Flags(t, u, gs, f) : U32}, Equal.trans(Bool, True{}, Nt.Fn.is_eq(d, c), False{}, Equal.sym(Bool, Nt.Fn.is_eq(d, c), True{}, K.and.l(Nt.Fn.is_eq(d, c), Nt.Fn.is_eq(g, f), q)), n))
    case True{} Inr{e}:
      same.fn(g, f, t, u, gs, Re.Bits(a, b), e, K.and.r(Nt.Fn.is_eq(d, c), Nt.Fn.is_eq(g, f), q))

def later(-A: Data, +x: Bool, h: Either<&2, &2, {x == True{} : Bool}, A>, n: {x == False{} : Bool}) -> A:
  match h:
    case Inl{e}:
      K.ft(A, Equal.trans(Bool, True{}, x, False{}, Equal.sym(Bool, x, True{}, e), n))
    case Inr{a}:
      a

# LEMMA: the first mark is as good as each other
def finds(ms: Re.Marks(), +c: Nt.Fn, +f: Nt.Fn, +t: Forks(), +u: Bg.Loud(), +gs: Gs(), +o: U32, g: Agrees(ms, c, t, u, gs), h: Has(ms, c, f)) -> {Re.Marks.find(ms, c, f, o) == Flags(t, u, gs, f) : U32}:
  match ms:
    case Nil{}:
      Empty.absurd({o == Flags(t, u, gs, f) : U32}, h)
    case Con{Re.Mark.at{_}, +rest}:
      finds(rest, c, f, t, u, gs, o, g, h)
    case Con{Re.Mark.lane{}, +rest}:
      finds(rest, c, f, t, u, gs, o, g, h)
    case Con{Re.Mark{+d, +k, +a, +b}, +rest}:
      (w, g1) = g
      +o1 = Bool.pick(U32, Nt.Fn.is_eq(k, f), Re.Bits(a, b), o)
      hit(Bool.and(Nt.Fn.is_eq(d, c), Nt.Fn.is_eq(k, f)), d, k, a, b, c, f, t, u, gs, Re.Marks.find(rest, c, f, o1), {==}, w, n => finds(rest, c, f, t, u, gs, o1, g1, later(Has(rest, c, f), Bool.and(Nt.Fn.is_eq(d, c), Nt.Fn.is_eq(k, f)), h, n)))

# each header of ws has a mark
def Marked(ws: Ws(), +ms: Re.Marks(), +c: Nt.Fn) -> Data:
  match ws:
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.k{_}, rest}}:
      K.P2(Has(ms, c, f), Marked(rest, ms, c))
    case Con{_, Con{_, rest}}:
      Marked(rest, ms, c)
    case _:
      Unit

def heads(ws: Ws(), +ms: Re.Marks(), +c: Nt.Fn, +t: Forks(), +u: Bg.Loud(), +gs: Gs(), +g: Agrees(ms, c, t, u, gs), h: Marked(ws, ms, c)) -> Heads(ws, ms, c, t, u, gs):
  match ws:
    case Nil{}:
      Unit{}
    case Con{Cd.Word32.fn{+f}, Nil{}}:
      Unit{}
    case Con{Cd.Word32.k{_}, Nil{}}:
      Unit{}
    case Con{Cd.Word32.label{_}, Nil{}}:
      Unit{}
    case Con{Cd.Word32.high{_, _}, Nil{}}:
      Unit{}
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.k{_}, +rest}}:
      (i, r) = h
      (finds(ms, c, f, t, u, gs, Re.Bits(False{}, False{}), g, i), heads(rest, ms, c, t, u, gs, g, r))
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.label{_}, +rest}}:
      heads(rest, ms, c, t, u, gs, g, h)
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.high{_, _}, +rest}}:
      heads(rest, ms, c, t, u, gs, g, h)
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.fn{_}, +rest}}:
      heads(rest, ms, c, t, u, gs, g, h)
    case Con{Cd.Word32.k{_}, Con{_, +rest}}:
      heads(rest, ms, c, t, u, gs, g, h)
    case Con{Cd.Word32.label{_}, Con{_, +rest}}:
      heads(rest, ms, c, t, u, gs, g, h)
    case Con{Cd.Word32.high{_, _}, Con{_, +rest}}:
      heads(rest, ms, c, t, u, gs, g, h)

def Body.marked(ws: Ws(), +ms: Re.Marks(), +c: Nt.Fn) -> Data:
  match ws:
    case Con{_, rest}:
      Marked(rest, ms, c)
    case Nil{}:
      Unit

# LAW: the words of a body with its flags are those that the marks of the program give
def body(ws: Ws(), +n: Re.Nums, +t: Forks(), +u: Bg.Loud(), +gs: Gs(), +g: Agrees(Re.Nums.marks(n), Re.Marks.here(Re.Nums.marks(n)), t, u, gs), h: Body.marked(ws, Re.Nums.marks(n), Re.Marks.here(Re.Nums.marks(n)))) -> {Bg.Body.flags(ws, t, u, gs) == Re.Body.here(n, ws) : Ws()}:
  match ws:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      Equal.cong(Ws(), Ws(), z => Con{k, z}, Bg.Words.flags(rest, t, u, gs), Re.Words.here(n, rest), words(rest, n, t, u, gs, heads(rest, Re.Nums.marks(n), Re.Marks.here(Re.Nums.marks(n)), t, u, gs, g, h)))

# The marks of a home
# -------------------

def Bodies() -> Data:
  List<&2, Cd.Body>

def has.up(m: Re.Mark, +ms: Re.Marks(), +c: Nt.Fn, +f: Nt.Fn, h: Has(ms, c, f)) -> Has(Con{m, ms}, c, f):
  match m:
    case Re.Mark.at{_}:
      h
    case Re.Mark.lane{}:
      h
    case Re.Mark{_, _, _, _}:
      Inr{h}

def marked.up(ws: Ws(), +m: Re.Mark, +ms: Re.Marks(), +c: Nt.Fn, h: Marked(ws, ms, c)) -> Marked(ws, Con{m, ms}, c):
  match ws:
    case Nil{}:
      Unit{}
    case Con{Cd.Word32.fn{+f}, Nil{}}:
      Unit{}
    case Con{Cd.Word32.k{_}, Nil{}}:
      Unit{}
    case Con{Cd.Word32.label{_}, Nil{}}:
      Unit{}
    case Con{Cd.Word32.high{_, _}, Nil{}}:
      Unit{}
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.k{_}, +rest}}:
      (i, r) = h
      (has.up(m, ms, c, f, i), marked.up(rest, m, ms, c, r))
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.label{_}, +rest}}:
      marked.up(rest, m, ms, c, h)
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.high{_, _}, +rest}}:
      marked.up(rest, m, ms, c, h)
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.fn{_}, +rest}}:
      marked.up(rest, m, ms, c, h)
    case Con{Cd.Word32.k{_}, Con{_, +rest}}:
      marked.up(rest, m, ms, c, h)
    case Con{Cd.Word32.label{_}, Con{_, +rest}}:
      marked.up(rest, m, ms, c, h)
    case Con{Cd.Word32.high{_, _}, Con{_, +rest}}:
      marked.up(rest, m, ms, c, h)

def body.up(ws: Ws(), +m: Re.Mark, +ms: Re.Marks(), +c: Nt.Fn, h: Body.marked(ws, ms, c)) -> Body.marked(ws, Con{m, ms}, c):
  match ws:
    case Nil{}:
      Unit{}
    case Con{_, +rest}:
      marked.up(rest, m, ms, c, h)

# all bodies have their marks in ms
def All.marked(bs: Bodies(), +ms: Re.Marks()) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{Cd.Body{+f, _, _, +ws}, rest}:
      K.P2(Body.marked(ws, ms, f), All.marked(rest, ms))

def all.up(bs: Bodies(), +m: Re.Mark, +ms: Re.Marks(), h: All.marked(bs, ms)) -> All.marked(bs, Con{m, ms}):
  match bs:
    case Nil{}:
      Unit{}
    case Con{Cd.Body{+f, _, _, +ws}, +rest}:
      (a, r) = h
      (body.up(ws, m, ms, f, a), all.up(rest, m, ms, r))

def all.over(ws: Ws(), +bs: Bodies(), +c: Nt.Fn, +t: Forks(), +u: Bg.Loud(), +gs: Gs(), +ms: Re.Marks(), h: All.marked(bs, ms)) -> All.marked(bs, Lw.Words.marks(ws, c, t, u, gs, ms)):
  match ws:
    case Nil{}:
      h
    case Con{Cd.Word32.fn{+f}, Nil{}}:
      h
    case Con{Cd.Word32.k{_}, Nil{}}:
      h
    case Con{Cd.Word32.label{_}, Nil{}}:
      h
    case Con{Cd.Word32.high{_, _}, Nil{}}:
      h
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.k{_}, +rest}}:
      all.up(bs, Lw.Mark.of(c, f, t, u, gs), Lw.Words.marks(rest, c, t, u, gs, ms), all.over(rest, bs, c, t, u, gs, ms, h))
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.label{_}, +rest}}:
      all.over(rest, bs, c, t, u, gs, ms, h)
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.high{_, _}, +rest}}:
      all.over(rest, bs, c, t, u, gs, ms, h)
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.fn{_}, +rest}}:
      all.over(rest, bs, c, t, u, gs, ms, h)
    case Con{Cd.Word32.k{_}, Con{_, +rest}}:
      all.over(rest, bs, c, t, u, gs, ms, h)
    case Con{Cd.Word32.label{_}, Con{_, +rest}}:
      all.over(rest, bs, c, t, u, gs, ms, h)
    case Con{Cd.Word32.high{_, _}, Con{_, +rest}}:
      all.over(rest, bs, c, t, u, gs, ms, h)

# the words ws have the marks that they give
def own(ws: Ws(), +c: Nt.Fn, +t: Forks(), +u: Bg.Loud(), +gs: Gs(), +ms: Re.Marks()) -> Marked(ws, Lw.Words.marks(ws, c, t, u, gs, ms), c):
  match ws:
    case Nil{}:
      Unit{}
    case Con{Cd.Word32.fn{+f}, Nil{}}:
      Unit{}
    case Con{Cd.Word32.k{_}, Nil{}}:
      Unit{}
    case Con{Cd.Word32.label{_}, Nil{}}:
      Unit{}
    case Con{Cd.Word32.high{_, _}, Nil{}}:
      Unit{}
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.k{_}, +rest}}:
      (Inl{K.and.i(Nt.Fn.is_eq(c, c), Nt.Fn.is_eq(f, f), Same.fn.refl(c), Same.fn.refl(f))}, marked.up(rest, Lw.Mark.of(c, f, t, u, gs), Lw.Words.marks(rest, c, t, u, gs, ms), c, own(rest, c, t, u, gs, ms)))
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.label{_}, +rest}}:
      own(rest, c, t, u, gs, ms)
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.high{_, _}, +rest}}:
      own(rest, c, t, u, gs, ms)
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.fn{_}, +rest}}:
      own(rest, c, t, u, gs, ms)
    case Con{Cd.Word32.k{_}, Con{_, +rest}}:
      own(rest, c, t, u, gs, ms)
    case Con{Cd.Word32.label{_}, Con{_, +rest}}:
      own(rest, c, t, u, gs, ms)
    case Con{Cd.Word32.high{_, _}, Con{_, +rest}}:
      own(rest, c, t, u, gs, ms)

def all.body(ws: Ws(), +f: Nt.Fn, +t: Forks(), +u: Bg.Loud(), +gs: Gs(), +rest: Bodies(), +ms: Re.Marks(), h: All.marked(rest, ms)) -> K.P2(Body.marked(ws, Lw.Body.marks(ws, f, t, u, gs, ms), f), All.marked(rest, Lw.Body.marks(ws, f, t, u, gs, ms))):
  match ws:
    case Nil{}:
      (Unit{}, h)
    case Con{_, +xs}:
      (own(xs, f, t, u, gs, ms), all.over(xs, rest, f, t, u, gs, ms, h))

# LEMMA: so do all bodies of a home
def home.marked(bs: Bodies(), +t: Forks(), +u: Bg.Loud()) -> All.marked(bs, Lw.Bodies.marks(bs, t, u)):
  match bs:
    case Nil{}:
      Unit{}
    case Con{Cd.Body{+f, _, _, +ws}, +rest}:
      all.body(ws, f, t, u, Fk.Frames.first(t, f), rest, Lw.Bodies.marks(rest, t, u), home.marked(rest, t, u))

# The marks of a body agree with its tables
# -----------------------------------------

def agree.one(z: Bool, +c: Nt.Fn, +d: Nt.Fn, +f: Nt.Fn, +t: Forks(), +u: Bg.Loud(), +q: {Nt.Fn.is_eq(d, c) == z : Bool}) -> Either<&2, &2, {z == False{} : Bool}, {Flags(t, u, Fk.Frames.first(t, d), f) == Flags(t, u, Fk.Frames.first(t, c), f) : U32}>:
  match z:
    case False{}:
      Inl{{==}}
    case True{}:
      Inr{(%Same.fn.eq(d, c, q) : {Flags(t, u, Fk.Frames.first(t, d), f) == Flags(t, u, Fk.Frames.first(t, _), f) : U32}; {==})}

def agree.words(ws: Ws(), +c: Nt.Fn, +d: Nt.Fn, +t: Forks(), +u: Bg.Loud(), +ms: Re.Marks(), h: Agrees(ms, c, t, u, Fk.Frames.first(t, c))) -> Agrees(Lw.Words.marks(ws, d, t, u, Fk.Frames.first(t, d), ms), c, t, u, Fk.Frames.first(t, c)):
  match ws:
    case Nil{}:
      h
    case Con{Cd.Word32.fn{+f}, Nil{}}:
      h
    case Con{Cd.Word32.k{_}, Nil{}}:
      h
    case Con{Cd.Word32.label{_}, Nil{}}:
      h
    case Con{Cd.Word32.high{_, _}, Nil{}}:
      h
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.k{_}, +rest}}:
      (agree.one(Nt.Fn.is_eq(d, c), c, d, f, t, u, {==}), agree.words(rest, c, d, t, u, ms, h))
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.label{_}, +rest}}:
      agree.words(rest, c, d, t, u, ms, h)
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.high{_, _}, +rest}}:
      agree.words(rest, c, d, t, u, ms, h)
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.fn{_}, +rest}}:
      agree.words(rest, c, d, t, u, ms, h)
    case Con{Cd.Word32.k{_}, Con{_, +rest}}:
      agree.words(rest, c, d, t, u, ms, h)
    case Con{Cd.Word32.label{_}, Con{_, +rest}}:
      agree.words(rest, c, d, t, u, ms, h)
    case Con{Cd.Word32.high{_, _}, Con{_, +rest}}:
      agree.words(rest, c, d, t, u, ms, h)

def agree.body(ws: Ws(), +c: Nt.Fn, +d: Nt.Fn, +t: Forks(), +u: Bg.Loud(), +ms: Re.Marks(), h: Agrees(ms, c, t, u, Fk.Frames.first(t, c))) -> Agrees(Lw.Body.marks(ws, d, t, u, Fk.Frames.first(t, d), ms), c, t, u, Fk.Frames.first(t, c)):
  match ws:
    case Nil{}:
      h
    case Con{_, +rest}:
      agree.words(rest, c, d, t, u, ms, h)

# LEMMA: in the marks of its home
def home.agrees(bs: Bodies(), +c: Nt.Fn, +t: Forks(), +u: Bg.Loud()) -> Agrees(Lw.Bodies.marks(bs, t, u), c, t, u, Fk.Frames.first(t, c)):
  match bs:
    case Nil{}:
      Unit{}
    case Con{Cd.Body{+d, _, _, +ws}, +rest}:
      agree.body(ws, c, d, t, u, Lw.Bodies.marks(rest, t, u), home.agrees(rest, c, t, u))

# The marks of another home
# -------------------------

# no mark is for a header in the body c
def Others(ms: Re.Marks(), +c: Nt.Fn) -> Data:
  match ms:
    case Nil{}:
      Unit
    case Con{Re.Mark.at{_}, rest}:
      Others(rest, c)
    case Con{Re.Mark.lane{}, rest}:
      Others(rest, c)
    case Con{Re.Mark{+d, _, _, _}, rest}:
      K.P2({Nt.Fn.is_eq(d, c) == False{} : Bool}, Others(rest, c))

def others.words(ws: Ws(), +c: Nt.Fn, +d: Nt.Fn, +t: Forks(), +u: Bg.Loud(), +gs: Gs(), +ms: Re.Marks(), +n: {Nt.Fn.is_eq(d, c) == False{} : Bool}, h: Others(ms, c)) -> Others(Lw.Words.marks(ws, d, t, u, gs, ms), c):
  match ws:
    case Nil{}:
      h
    case Con{Cd.Word32.fn{+f}, Nil{}}:
      h
    case Con{Cd.Word32.k{_}, Nil{}}:
      h
    case Con{Cd.Word32.label{_}, Nil{}}:
      h
    case Con{Cd.Word32.high{_, _}, Nil{}}:
      h
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.k{_}, +rest}}:
      (n, others.words(rest, c, d, t, u, gs, ms, n, h))
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.label{_}, +rest}}:
      others.words(rest, c, d, t, u, gs, ms, n, h)
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.high{_, _}, +rest}}:
      others.words(rest, c, d, t, u, gs, ms, n, h)
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.fn{_}, +rest}}:
      others.words(rest, c, d, t, u, gs, ms, n, h)
    case Con{Cd.Word32.k{_}, Con{_, +rest}}:
      others.words(rest, c, d, t, u, gs, ms, n, h)
    case Con{Cd.Word32.label{_}, Con{_, +rest}}:
      others.words(rest, c, d, t, u, gs, ms, n, h)
    case Con{Cd.Word32.high{_, _}, Con{_, +rest}}:
      others.words(rest, c, d, t, u, gs, ms, n, h)

def others.body(ws: Ws(), +c: Nt.Fn, +d: Nt.Fn, +t: Forks(), +u: Bg.Loud(), +gs: Gs(), +ms: Re.Marks(), +n: {Nt.Fn.is_eq(d, c) == False{} : Bool}, h: Others(ms, c)) -> Others(Lw.Body.marks(ws, d, t, u, gs, ms), c):
  match ws:
    case Nil{}:
      h
    case Con{_, +rest}:
      others.words(rest, c, d, t, u, gs, ms, n, h)

# no body has the name c
def Not.in(bs: Bodies(), +c: Nt.Fn) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{Cd.Body{+d, _, _, _}, rest}:
      K.P2({Nt.Fn.is_eq(d, c) == False{} : Bool}, Not.in(rest, c))

def home.others(bs: Bodies(), +c: Nt.Fn, +t: Forks(), +u: Bg.Loud(), h: Not.in(bs, c)) -> Others(Lw.Bodies.marks(bs, t, u), c):
  match bs:
    case Nil{}:
      Unit{}
    case Con{Cd.Body{+d, _, _, +ws}, +rest}:
      (n, r) = h
      others.body(ws, c, d, t, u, Fk.Frames.first(t, d), Lw.Bodies.marks(rest, t, u), n, home.others(rest, c, t, u, r))

def others.agree(ms: Re.Marks(), +c: Nt.Fn, +t: Forks(), +u: Bg.Loud(), +gs: Gs(), h: Others(ms, c)) -> Agrees(ms, c, t, u, gs):
  match ms:
    case Nil{}:
      Unit{}
    case Con{Re.Mark.at{_}, +rest}:
      others.agree(rest, c, t, u, gs, h)
    case Con{Re.Mark.lane{}, +rest}:
      others.agree(rest, c, t, u, gs, h)
    case Con{Re.Mark{+d, +f, +a, +b}, +rest}:
      (n, r) = h
      (Inl{n}, others.agree(rest, c, t, u, gs, r))

# Marks one after the other
# -------------------------

def And(ms: Re.Marks(), ns: Re.Marks()) -> Re.Marks():
  List.append(&2, Re.Mark, ms, ns)

def agrees.and(ms: Re.Marks(), +ns: Re.Marks(), +c: Nt.Fn, +t: Forks(), +u: Bg.Loud(), +gs: Gs(), g: Agrees(ms, c, t, u, gs), h: Agrees(ns, c, t, u, gs)) -> Agrees(And(ms, ns), c, t, u, gs):
  match ms:
    case Nil{}:
      h
    case Con{Re.Mark.at{_}, +rest}:
      agrees.and(rest, ns, c, t, u, gs, g, h)
    case Con{Re.Mark.lane{}, +rest}:
      agrees.and(rest, ns, c, t, u, gs, g, h)
    case Con{Re.Mark{+d, +f, +a, +b}, +rest}:
      (x, r) = g
      (x, agrees.and(rest, ns, c, t, u, gs, r, h))

def all.after(ms: Re.Marks(), +ns: Re.Marks(), +bs: Bodies(), h: All.marked(bs, ns)) -> All.marked(bs, And(ms, ns)):
  match ms:
    case Nil{}:
      h
    case Con{+m, +rest}:
      all.up(bs, m, And(rest, ns), all.after(rest, ns, bs, h))

def has.before(ms: Re.Marks(), +ns: Re.Marks(), +c: Nt.Fn, +f: Nt.Fn, h: Has(ms, c, f)) -> Has(And(ms, ns), c, f):
  match ms:
    case Nil{}:
      Empty.absurd(Has(ns, c, f), h)
    case Con{Re.Mark.at{_}, +rest}:
      has.before(rest, ns, c, f, h)
    case Con{Re.Mark.lane{}, +rest}:
      has.before(rest, ns, c, f, h)
    case Con{Re.Mark{+d, +g, +a, +b}, +rest}:
      match h:
        case Inl{e}:
          Inl{e}
        case Inr{r}:
          Inr{has.before(rest, ns, c, f, r)}

def marked.before(ws: Ws(), +ms: Re.Marks(), +ns: Re.Marks(), +c: Nt.Fn, h: Marked(ws, ms, c)) -> Marked(ws, And(ms, ns), c):
  match ws:
    case Nil{}:
      Unit{}
    case Con{Cd.Word32.fn{+f}, Nil{}}:
      Unit{}
    case Con{Cd.Word32.k{_}, Nil{}}:
      Unit{}
    case Con{Cd.Word32.label{_}, Nil{}}:
      Unit{}
    case Con{Cd.Word32.high{_, _}, Nil{}}:
      Unit{}
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.k{_}, +rest}}:
      (i, r) = h
      (has.before(ms, ns, c, f, i), marked.before(rest, ms, ns, c, r))
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.label{_}, +rest}}:
      marked.before(rest, ms, ns, c, h)
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.high{_, _}, +rest}}:
      marked.before(rest, ms, ns, c, h)
    case Con{Cd.Word32.fn{+f}, Con{Cd.Word32.fn{_}, +rest}}:
      marked.before(rest, ms, ns, c, h)
    case Con{Cd.Word32.k{_}, Con{_, +rest}}:
      marked.before(rest, ms, ns, c, h)
    case Con{Cd.Word32.label{_}, Con{_, +rest}}:
      marked.before(rest, ms, ns, c, h)
    case Con{Cd.Word32.high{_, _}, Con{_, +rest}}:
      marked.before(rest, ms, ns, c, h)

def body.before(ws: Ws(), +ms: Re.Marks(), +ns: Re.Marks(), +c: Nt.Fn, h: Body.marked(ws, ms, c)) -> Body.marked(ws, And(ms, ns), c):
  match ws:
    case Nil{}:
      Unit{}
    case Con{_, +rest}:
      marked.before(rest, ms, ns, c, h)

def all.before(bs: Bodies(), +ms: Re.Marks(), +ns: Re.Marks(), h: All.marked(bs, ms)) -> All.marked(bs, And(ms, ns)):
  match bs:
    case Nil{}:
      Unit{}
    case Con{Cd.Body{+f, _, _, +ws}, +rest}:
      (a, r) = h
      (body.before(ws, ms, ns, f, a), all.before(rest, ms, ns, r))

# A program
# =========
#
# Its homes one after the other, each with its bodies before the flags and with its tables. The runtime and the start are homes with empty
# tables: their bodies stay as they are.

type Home is Data:
  Home{h: Nt.Home, bs: List<&2, Cd.Body>, t: Bt.BitTree<Fk.Entry>, u: Bt.BitTree<Nt.Fn>}

def Homes() -> Data:
  List<&2, Home>

def Homes.marks(hs: Homes()) -> Re.Marks():
  match hs:
    case Nil{}:
      Nil{}
    case Con{Home{_, bs, +t, +u}, rest}:
      And(Lw.Bodies.marks(bs, t, u), Homes.marks(rest))

def Homes.plain(hs: Homes()) -> Bodies():
  match hs:
    case Nil{}:
      Nil{}
    case Con{Home{_, bs, _, _}, rest}:
      List.append(&2, Cd.Body, bs, Homes.plain(rest))

def Homes.flags(hs: Homes()) -> Bodies():
  match hs:
    case Nil{}:
      Nil{}
    case Con{Home{_, bs, +t, +u}, rest}:
      List.append(&2, Cd.Body, Bg.Bodies.flags(bs, t, u), Homes.flags(rest))

# each body is of the home h
def Bodies.are_of(bs: Bodies(), +h: Nt.Home) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{Cd.Body{f, _, _, _}, rest}:
      Bool.and(Nt.Home.is_eq(Bp.Fn.home(f), h), Bodies.are_of(rest, h))

def Homes.have(hs: Homes(), +g: Nt.Home) -> Bool:
  match hs:
    case Nil{}:
      False{}
    case Con{Home{h, _, _, _}, rest}:
      Bool.or(Nt.Home.is_eq(h, g), Homes.have(rest, g))

# each home is there once, with its own bodies
def Homes.are_once(hs: Homes()) -> Bool:
  match hs:
    case Nil{}:
      True{}
    case Con{Home{+h, bs, _, _}, +rest}:
      Bool.and(Bodies.are_of(bs, h), Bool.and(Bool.not(Homes.have(rest, h)), Homes.are_once(rest)))

def T(b: Bool) -> Data:
  {b == True{} : Bool}

# names of two homes are not the same
def apart(z: Bool, +d: Nt.Fn, +c: Nt.Fn, +h: Nt.Home, +g: Nt.Home, +q: {Nt.Fn.is_eq(d, c) == z : Bool}, +a: T(Nt.Home.is_eq(Bp.Fn.home(d), h)), +b: T(Nt.Home.is_eq(Bp.Fn.home(c), g)), +n: {Nt.Home.is_eq(h, g) == False{} : Bool}) -> {z == False{} : Bool}:
  match z:
    case False{}:
      {==}
    case True{}:
      +e = {Equal.trans(Nt.Home, h, Bp.Fn.home(d), g, Equal.sym(Nt.Home, Bp.Fn.home(d), h, Same.home.eq(Bp.Fn.home(d), h, a)), Equal.trans(Nt.Home, Bp.Fn.home(d), Bp.Fn.home(c), g, Equal.cong(Nt.Fn, Nt.Home, x => Bp.Fn.home(x), d, c, Same.fn.eq(d, c, q)), Same.home.eq(Bp.Fn.home(c), g, b))) : {h == g : Nt.Home}}
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, Nt.Home.is_eq(h, g), False{}, (%e : {True{} == Nt.Home.is_eq(h, _) : Bool}; Equal.sym(Bool, Nt.Home.is_eq(h, h), True{}, Same.home.refl(h))), n))

def not.in(bs: Bodies(), +h: Nt.Home, +c: Nt.Fn, +g: Nt.Home, +a: T(Bodies.are_of(bs, h)), +b: T(Nt.Home.is_eq(Bp.Fn.home(c), g)), +n: {Nt.Home.is_eq(h, g) == False{} : Bool}) -> Not.in(bs, c):
  match bs:
    case Nil{}:
      Unit{}
    case Con{Cd.Body{+d, _, _, _}, +rest}:
      (apart(Nt.Fn.is_eq(d, c), d, c, h, g, {==}, K.and.l(Nt.Home.is_eq(Bp.Fn.home(d), h), Bodies.are_of(rest, h), a), b, n), not.in(rest, h, c, g, K.and.r(Nt.Home.is_eq(Bp.Fn.home(d), h), Bodies.are_of(rest, h), a), b, n))

def others.and(ms: Re.Marks(), +ns: Re.Marks(), +c: Nt.Fn, g: Others(ms, c), h: Others(ns, c)) -> Others(And(ms, ns), c):
  match ms:
    case Nil{}:
      h
    case Con{Re.Mark.at{_}, +rest}:
      others.and(rest, ns, c, g, h)
    case Con{Re.Mark.lane{}, +rest}:
      others.and(rest, ns, c, g, h)
    case Con{Re.Mark{+d, +f, +a, +b}, +rest}:
      (x, r) = g
      (x, others.and(rest, ns, c, r, h))

def or.false(a: Bool, b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> K.P2({a == False{} : Bool}, {b == False{} : Bool}):
  match a:
    case False{}:
      ({==}, h)
    case True{}:
      K.ft(K.P2({True{} == False{} : Bool}, {b == False{} : Bool}), h)

# the marks of homes that are not g
def homes.others(hs: Homes(), +c: Nt.Fn, +g: Nt.Home, +o: T(Homes.are_once(hs)), +b: T(Nt.Home.is_eq(Bp.Fn.home(c), g)), +n: {Homes.have(hs, g) == False{} : Bool}) -> Others(Homes.marks(hs), c):
  match hs:
    case Nil{}:
      Unit{}
    case Con{Home{+h, +bs, +t, +u}, +rest}:
      +p = or.false(Nt.Home.is_eq(h, g), Homes.have(rest, g), n)
      +l = Bool.and(Bool.not(Homes.have(rest, h)), Homes.are_once(rest))
      others.and(Lw.Bodies.marks(bs, t, u), Homes.marks(rest), c, home.others(bs, c, t, u, not.in(bs, h, c, g, K.and.l(Bodies.are_of(bs, h), l, o), b, K.p2.fst({Nt.Home.is_eq(h, g) == False{} : Bool}, {Homes.have(rest, g) == False{} : Bool}, p))),
        homes.others(rest, c, g, K.and.r(Bool.not(Homes.have(rest, h)), Homes.are_once(rest), K.and.r(Bodies.are_of(bs, h), l, o)), b, K.p2.snd({Nt.Home.is_eq(h, g) == False{} : Bool}, {Homes.have(rest, g) == False{} : Bool}, p)))

# each body of bs finds its marks in ms, and they agree with t and u
def Fits(bs: Bodies(), +ms: Re.Marks(), +t: Forks(), +u: Bg.Loud()) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{Cd.Body{+f, _, _, +ws}, rest}:
      K.P2(K.P2(Body.marked(ws, ms, f), Agrees(ms, f, t, u, Fk.Frames.first(t, f))), Fits(rest, ms, t, u))

def Homes.fit(hs: Homes(), +ms: Re.Marks()) -> Data:
  match hs:
    case Nil{}:
      Unit
    case Con{Home{_, bs, +t, +u}, rest}:
      K.P2(Fits(bs, ms, t, u), Homes.fit(rest, ms))

# the bodies cs of the first home bs
def fits.first(cs: Bodies(), +bs: Bodies(), +h: Nt.Home, +t: Forks(), +u: Bg.Loud(), +rest: Homes(), +a: T(Bodies.are_of(cs, h)), +o: T(Homes.are_once(rest)), +n: {Homes.have(rest, h) == False{} : Bool}, m: All.marked(cs, And(Lw.Bodies.marks(bs, t, u), Homes.marks(rest)))) ->
  Fits(cs, And(Lw.Bodies.marks(bs, t, u), Homes.marks(rest)), t, u):
  match cs:
    case Nil{}:
      Unit{}
    case Con{Cd.Body{+f, _, _, +ws}, +ds}:
      (x, r) = m
      +i = K.and.l(Nt.Home.is_eq(Bp.Fn.home(f), h), Bodies.are_of(ds, h), a)
      ((x, agrees.and(Lw.Bodies.marks(bs, t, u), Homes.marks(rest), f, t, u, Fk.Frames.first(t, f), home.agrees(bs, f, t, u), others.agree(Homes.marks(rest), f, t, u, Fk.Frames.first(t, f), homes.others(rest, f, h, o, i, n)))),
        fits.first(ds, bs, h, t, u, rest, K.and.r(Nt.Home.is_eq(Bp.Fn.home(f), h), Bodies.are_of(ds, h), a), o, n, r))

def body.after(ms: Re.Marks(), +ns: Re.Marks(), +ws: Ws(), +c: Nt.Fn, h: Body.marked(ws, ns, c)) -> Body.marked(ws, And(ms, ns), c):
  match ms:
    case Nil{}:
      h
    case Con{+m, +rest}:
      body.up(ws, m, And(rest, ns), c, body.after(rest, ns, ws, c, h))

def fits.after(cs: Bodies(), +bs: Bodies(), +h: Nt.Home, +g: Nt.Home, +t0: Forks(), +u0: Bg.Loud(), +ns: Re.Marks(), +t: Forks(), +u: Bg.Loud(), +a: T(Bodies.are_of(cs, g)), +b: T(Bodies.are_of(bs, h)), +n: {Nt.Home.is_eq(h, g) == False{} : Bool}, m: Fits(cs, ns, t, u)) ->
  Fits(cs, And(Lw.Bodies.marks(bs, t0, u0), ns), t, u):
  match cs:
    case Nil{}:
      Unit{}
    case Con{Cd.Body{+f, _, _, +ws}, +ds}:
      (x, r) = m
      (y, z) = x
      +i = K.and.l(Nt.Home.is_eq(Bp.Fn.home(f), g), Bodies.are_of(ds, g), a)
      ((body.after(Lw.Bodies.marks(bs, t0, u0), ns, ws, f, y), agrees.and(Lw.Bodies.marks(bs, t0, u0), ns, f, t, u, Fk.Frames.first(t, f), others.agree(Lw.Bodies.marks(bs, t0, u0), f, t, u, Fk.Frames.first(t, f), home.others(bs, f, t0, u0, not.in(bs, h, f, g, b, i, n))), z)),
        fits.after(ds, bs, h, g, t0, u0, ns, t, u, K.and.r(Nt.Home.is_eq(Bp.Fn.home(f), g), Bodies.are_of(ds, g), a), b, n, r))

def ne.sym(z: Bool, +h: Nt.Home, +g: Nt.Home, +q: {Nt.Home.is_eq(h, g) == z : Bool}, +n: {Nt.Home.is_eq(g, h) == False{} : Bool}) -> {z == False{} : Bool}:
  match z:
    case False{}:
      {==}
    case True{}:
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, Nt.Home.is_eq(g, h), False{}, (%Same.home.eq(h, g, q) : {True{} == Nt.Home.is_eq(_, h) : Bool}; Equal.sym(Bool, Nt.Home.is_eq(h, h), True{}, Same.home.refl(h))), n))

def homes.after(hs: Homes(), +bs: Bodies(), +h: Nt.Home, +t0: Forks(), +u0: Bg.Loud(), +ns: Re.Marks(), +b: T(Bodies.are_of(bs, h)), +o: T(Homes.are_once(hs)), +n: {Homes.have(hs, h) == False{} : Bool}, m: Homes.fit(hs, ns)) -> Homes.fit(hs, And(Lw.Bodies.marks(bs, t0, u0), ns)):
  match hs:
    case Nil{}:
      Unit{}
    case Con{Home{+g, +cs, +t, +u}, +rest}:
      (x, r) = m
      +p = or.false(Nt.Home.is_eq(g, h), Homes.have(rest, h), n)
      +l = Bool.and(Bool.not(Homes.have(rest, g)), Homes.are_once(rest))
      (fits.after(cs, bs, h, g, t0, u0, ns, t, u, K.and.l(Bodies.are_of(cs, g), l, o), b, ne.sym(Nt.Home.is_eq(h, g), h, g, {==}, K.p2.fst({Nt.Home.is_eq(g, h) == False{} : Bool}, {Homes.have(rest, h) == False{} : Bool}, p)), x),
        homes.after(rest, bs, h, t0, u0, ns, b, K.and.r(Bool.not(Homes.have(rest, g)), Homes.are_once(rest), K.and.r(Bodies.are_of(cs, g), l, o)), K.p2.snd({Nt.Home.is_eq(g, h) == False{} : Bool}, {Homes.have(rest, h) == False{} : Bool}, p), r))

# LEMMA: each body of a program finds its marks in those of the program
def homes.fit(hs: Homes(), +o: T(Homes.are_once(hs))) -> Homes.fit(hs, Homes.marks(hs)):
  match hs:
    case Nil{}:
      Unit{}
    case Con{Home{+h, +bs, +t, +u}, +rest}:
      +l = Bool.and(Bool.not(Homes.have(rest, h)), Homes.are_once(rest))
      +a = K.and.l(Bodies.are_of(bs, h), l, o)
      +n = K.not.t(Homes.have(rest, h), K.and.l(Bool.not(Homes.have(rest, h)), Homes.are_once(rest), K.and.r(Bodies.are_of(bs, h), l, o)))
      +o1 = K.and.r(Bool.not(Homes.have(rest, h)), Homes.are_once(rest), K.and.r(Bodies.are_of(bs, h), l, o))
      (fits.first(bs, bs, h, t, u, rest, a, o1, n, all.before(bs, Lw.Bodies.marks(bs, t, u), Homes.marks(rest), home.marked(bs, t, u))), homes.after(rest, bs, h, t, u, Homes.marks(rest), a, o1, n, homes.fit(rest, o1)))

# The words
# ---------

def bodies.here(bs: Bodies(), +ps: Pl.Places, +ls: Lb.Labels, +x: Nt.Fn, +ms: Re.Marks(), +t: Forks(), +u: Bg.Loud(), h: Fits(bs, ms, t, u)) -> {Bg.Bodies.flags(bs, t, u) == Ly.Bodies.at(Re.Nums{ps, ls, Con{Re.Mark.at{x}, ms}}, bs) : Bodies()}:
  match bs:
    case Nil{}:
      {==}
    case Con{Cd.Body{+f, +top, +k, +ws}, +rest}:
      (a, r) = h
      (m, +g) = a
      +n = {Re.Nums{ps, ls, Con{Re.Mark.at{x}, ms}} : Re.Nums}
      +nf = {Re.Nums{ps, ls, Con{Re.Mark.at{f}, ms}} : Re.Nums}
      %body(ws, nf, t, u, Fk.Frames.first(t, f), g, body.up(ws, Re.Mark.at{f}, ms, f, m)) : {Con{Cd.Body{f, top, k, Bg.Body.flags(ws, t, u, Fk.Frames.first(t, f))}, Bg.Bodies.flags(rest, t, u)} == Con{Cd.Body{f, top, k, _}, Ly.Bodies.at(n, rest)} : Bodies()}
      Equal.cong(Bodies(), Bodies(), z => Con{Cd.Body{f, top, k, Bg.Body.flags(ws, t, u, Fk.Frames.first(t, f))}, z}, Bg.Bodies.flags(rest, t, u), Ly.Bodies.at(n, rest), bodies.here(rest, ps, ls, x, ms, t, u, r))

def at.append(xs: Bodies(), +ys: Bodies(), +n: Re.Nums) -> {Ly.Bodies.at(n, List.append(&2, Cd.Body, xs, ys)) == List.append(&2, Cd.Body, Ly.Bodies.at(n, xs), Ly.Bodies.at(n, ys)) : Bodies()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      Equal.cong(Bodies(), Bodies(), z => Con{Ly.Body.at(n, b), z}, Ly.Bodies.at(n, List.append(&2, Cd.Body, rest, ys)), List.append(&2, Cd.Body, Ly.Bodies.at(n, rest), Ly.Bodies.at(n, ys)), at.append(rest, ys, n))

def homes.here(hs: Homes(), +ps: Pl.Places, +ls: Lb.Labels, +x: Nt.Fn, +ms: Re.Marks(), h: Homes.fit(hs, ms)) -> {Homes.flags(hs) == Ly.Bodies.at(Re.Nums{ps, ls, Con{Re.Mark.at{x}, ms}}, Homes.plain(hs)) : Bodies()}:
  match hs:
    case Nil{}:
      {==}
    case Con{Home{+g, +bs, +t, +u}, +rest}:
      (a, r) = h
      +n = {Re.Nums{ps, ls, Con{Re.Mark.at{x}, ms}} : Re.Nums}
      %Equal.sym(Bodies(), Ly.Bodies.at(n, List.append(&2, Cd.Body, bs, Homes.plain(rest))), List.append(&2, Cd.Body, Ly.Bodies.at(n, bs), Ly.Bodies.at(n, Homes.plain(rest))), at.append(bs, Homes.plain(rest), n)) : {List.append(&2, Cd.Body, Bg.Bodies.flags(bs, t, u), Homes.flags(rest)) == _ : Bodies()}
      %bodies.here(bs, ps, ls, x, ms, t, u, a) : {List.append(&2, Cd.Body, Bg.Bodies.flags(bs, t, u), Homes.flags(rest)) == List.append(&2, Cd.Body, _, Ly.Bodies.at(n, Homes.plain(rest))) : Bodies()}
      Equal.cong(Bodies(), Bodies(), z => List.append(&2, Cd.Body, Bg.Bodies.flags(bs, t, u), z), Homes.flags(rest), Ly.Bodies.at(n, Homes.plain(rest)), homes.here(rest, ps, ls, x, ms, r))

# LAW: the words of all homes with their flags are those that the marks of the program give
def program(+hs: Homes(), +ps: Pl.Places, +ls: Lb.Labels, +x: Nt.Fn, +o: T(Homes.are_once(hs))) -> {Homes.flags(hs) == Ly.Bodies.at(Re.Nums{ps, ls, Con{Re.Mark.at{x}, Homes.marks(hs)}}, Homes.plain(hs)) : Bodies()}:
  homes.here(hs, ps, ls, x, Homes.marks(hs), homes.fit(hs, o))
