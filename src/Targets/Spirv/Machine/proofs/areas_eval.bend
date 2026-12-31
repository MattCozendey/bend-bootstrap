import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./writes.bend as Wr
import ./board_text.bend as Bt
import ./lets.bend as L
import ./marks.bend as M
import ./rooms.bend as Ro
import ./cells.bend as C
import ./areas.bend as A

# An expression on known words of areas
# =====================================
#
# As ./cells.bend, but a word of the slice or of the memory may be an address, and the known words are those of some areas (./areas.bend). The area 0 is the machine: its first word is
# the start of the slice.

def Xs() -> Data:
  List<&2, U32>

type Fact is Data:
  Fact{i: U32, v: A.Val}

def Facts() -> Data:
  List<&2, Fact>

type Cell is Data:
  Cell{r: Nat, q: U32, v: A.Val}

def Cells() -> Data:
  List<&2, Cell>

# the variables, as numbers
def Un(us: Facts(), +rs: A.Areas()) -> L.Sets():
  match us:
    case Nil{}:
      Nil{}
    case Con{Fact{i, v}, rest}:
      Con{L.Known{i, A.Real(v, rs)}, Un(rest, rs)}

def Same(+r: Nat, +q: U32, +k: Nat, +j: U32) -> Bool:
  Nat.is_eq(r, k) && U32.is_eq(q, j)

def Find(ps: Cells(), +k: Nat, +j: U32) -> Maybe<&2, A.Val>:
  match ps:
    case Nil{}:
      None{}
    case Con{Cell{+r, +q, v}, rest}:
      Bool.pick(Maybe<&2, A.Val>, Same(r, q, k, j), Some{v}, Find(rest, k, j))

def Upd(ps: Cells(), +k: Nat, +j: U32, +w: A.Val) -> Cells():
  match ps:
    case Nil{}:
      Nil{}
    case Con{Cell{+r, +q, v}, rest}:
      Con{Cell{r, q, Bool.pick(A.Val, Same(r, q, k, j), w, v)}, Upd(rest, k, j, w)}

def Known(fs: Facts(), +i: U32) -> Maybe<&2, A.Val>:
  match fs:
    case Nil{}:
      None{}
    case Con{Fact{j, v}, rest}:
      Bool.pick(Maybe<&2, A.Val>, U32.is_eq(j, i), Some{v}, Known(rest, i))

# us was set since the start, and fs is of the start
def Var(us: Facts(), +fs: Facts(), +i: U32) -> Maybe<&2, A.Val>:
  match us:
    case Nil{}:
      Known(fs, i)
    case Con{Fact{j, v}, rest}:
      Bool.pick(Maybe<&2, A.Val>, U32.is_eq(j, i), Some{v}, Var(rest, fs, i))

# Places
# ------

type Spot is Data:
  Spot{r: Nat, q: U32}

# the area 0 starts at the word 0 of the slice
def Is.start(+rs: A.Areas()) -> Bool:
  A.Area.c(A.Nth(rs, 0n)) && Nat.is_eq(A.Area.a(A.Nth(rs, 0n)), 0n)

# the word of the buffer b that has the number v
def Aim(+b: U32, +r: Nat, +q: U32, +rs: A.Areas()) -> Maybe<&2, Spot>:
  Bool.pick(Maybe<&2, Spot>, U32.is_eq(b, A.Buf(rs, r)) && A.Has(rs, r, q), Some{Spot{r, q}}, None{})

def Place(v: A.Val, +b: U32, +rs: A.Areas()) -> Maybe<&2, Spot>:
  match v:
    case A.Num{x}:
      Bool.pick(Maybe<&2, Spot>, Is.start(rs), Aim(b, 0n, x, rs), None{})
    case A.Wrd{r, q}:
      Aim(b, r, q, rs)
    case _:
      None{}

def Got(+ps: Cells(), s: Spot) -> Maybe<&2, A.Val>:
  match s:
    case Spot{+r, +q}:
      Find(ps, r, q)

def Load(+b: U32, +v: A.Val, +ps: Cells(), +rs: A.Areas()) -> Maybe<&2, A.Val>:
  Maybe.bind(&2, Spot, A.Val, Place(v, b, rs), s => Got(ps, s))

def Picked(+c: U32, a: A.Val, b: A.Val) -> A.Val:
  match a b:
    case A.Num{x} A.Num{y}:
      A.Num{Me.Pick(c, x, y)}
    case +a +b:
      Bool.pick(A.Val, U32.is_ne(c, 0), a, b)

def Sx(e: Sh.Exp, +us: Facts(), +fs: Facts(), +ps: Cells(), +rs: A.Areas()) -> Maybe<&2, A.Val>:
  match e:
    case Sh.Exp.k{x}:
      Some{A.Num{x}}
    case Sh.Exp.var{+i}:
      Var(us, fs, i)
    case Sh.Exp.at{+b, i}:
      Maybe.bind(&2, A.Val, A.Val, Sx(i, us, fs, ps, rs), +v => Load(b, v, ps, rs))
    case Sh.Exp.op{+o, x, +y}:
      Maybe.bind(&2, A.Val, A.Val, Sx(x, us, fs, ps, rs), +a => Maybe.bind(&2, A.Val, A.Val, Sx(y, us, fs, ps, rs), +b => A.Op(C.Masked(y), o, a, b, rs)))
    case Sh.Exp.ones{x}:
      Maybe.bind(&2, A.Val, A.Val, Sx(x, us, fs, ps, rs), +a => Some{A.Num{Me.Ones(A.Real(a, rs))}})
    case Sh.Exp.pick{c, +x, +y}:
      Maybe.bind(&2, A.Val, A.Val, Sx(c, us, fs, ps, rs), +a => Maybe.bind(&2, A.Val, A.Val, Sx(x, us, fs, ps, rs), +b => Maybe.bind(&2, A.Val, A.Val, Sx(y, us, fs, ps, rs), +d => Some{Picked(A.Real(a, rs), b, d)})))
    case Sh.Exp.lane{}:
      None{}

# What the lists say of the buffers
# ---------------------------------

def Holds(+r: Nat, +q: U32, +x: U32, +rs: A.Areas(), +s: U32, +bs: Mm.Buffers) -> Data:
  K.P2({Me.Read(bs, A.Buf(rs, r), A.Addr(rs, s, r, q)) == Some{x} : Maybe<&2, U32>}, {A.Has(rs, r, q) == True{} : Bool})

def All(ps: Cells(), +rs: A.Areas(), +s: U32, +bs: Mm.Buffers) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Cell{+r, +q, +v}, rest}:
      K.P2(Holds(r, q, A.Real(v, rs), rs, s, bs), All(rest, rs, s, bs))

def Num(+e: Sh.Exp, +n: U32, +ws: Xs(), +bs: Mm.Buffers) -> Maybe<&2, U32>:
  Me.Exp.eval(M.X(e), n, ws, bs)

# Its proof
# ---------

def same.r(+r: Nat, +q: U32, +k: Nat, +j: U32, +h: {Same(r, q, k, j) == True{} : Bool}) -> {r == k : Nat}:
  K.eq.nat(r, k, K.and.l(Nat.is_eq(r, k), U32.is_eq(q, j), h))

def same.q(+r: Nat, +q: U32, +k: Nat, +j: U32, +h: {Same(r, q, k, j) == True{} : Bool}) -> {q == j : U32}:
  No.eq.of(q, j, K.and.r(Nat.is_eq(r, k), U32.is_eq(q, j), h))

def find.if(b: Bool, +r: Nat, +q: U32, +w: A.Val, +rest: Cells(), +k: Nat, +j: U32, +v: A.Val, +rs: A.Areas(), +s: U32, +bs: Mm.Buffers, +e: {Same(r, q, k, j) == b : Bool}, a: Holds(r, q, A.Real(w, rs), rs, s, bs), h: {Bool.pick(Maybe<&2, A.Val>, b, Some{w}, Find(rest, k, j)) == Some{v} : Maybe<&2, A.Val>},
    next: {Find(rest, k, j) == Some{v} : Maybe<&2, A.Val>} -> Holds(k, j, A.Real(v, rs), rs, s, bs)) -> Holds(k, j, A.Real(v, rs), rs, s, bs):
  match b:
    case True{}:
      %same.r(r, q, k, j, e) : Holds(_, j, A.Real(v, rs), rs, s, bs)
      %same.q(r, q, k, j, e) : Holds(r, _, A.Real(v, rs), rs, s, bs)
      %K.some.inj(A.Val, w, v, h) : Holds(r, q, A.Real(_, rs), rs, s, bs)
      a
    case False{}:
      next(h)

def find(ps: Cells(), +k: Nat, +j: U32, +v: A.Val, +rs: A.Areas(), +s: U32, +bs: Mm.Buffers, a: All(ps, rs, s, bs), h: {Find(ps, k, j) == Some{v} : Maybe<&2, A.Val>}) -> Holds(k, j, A.Real(v, rs), rs, s, bs):
  match ps a:
    case Nil{} _:
      K.none.some(A.Val, Holds(k, j, A.Real(v, rs), rs, s, bs), v, h)
    case Con{Cell{+r, +q, +w}, +rest} Tuple{b, more}:
      find.if(Same(r, q, k, j), r, q, w, rest, k, j, v, rs, s, bs, {==}, b, h, g => find(rest, k, j, v, rs, s, bs, more, g))

def known.if(q: Bool, +j: U32, +w: A.Val, +rest: Facts(), +vs: Xs(), +i: U32, +v: A.Val, +rs: A.Areas(), +e: {U32.is_eq(j, i) == q : Bool}, a: Bt.Vars.has(vs, j, A.Real(w, rs)), h: {Bool.pick(Maybe<&2, A.Val>, q, Some{w}, Known(rest, i)) == Some{v} : Maybe<&2, A.Val>},
    next: {Known(rest, i) == Some{v} : Maybe<&2, A.Val>} -> Bt.Vars.has(vs, i, A.Real(v, rs))) -> Bt.Vars.has(vs, i, A.Real(v, rs)):
  match q:
    case True{}:
      %No.eq.of(j, i, e) : Bt.Vars.has(vs, _, A.Real(v, rs))
      %K.some.inj(A.Val, w, v, h) : Bt.Vars.has(vs, j, A.Real(_, rs))
      a
    case False{}:
      next(h)

def known(fs: Facts(), +vs: Xs(), +i: U32, +v: A.Val, +rs: A.Areas(), a: L.Has.all(Un(fs, rs), vs), h: {Known(fs, i) == Some{v} : Maybe<&2, A.Val>}) -> Bt.Vars.has(vs, i, A.Real(v, rs)):
  match fs a:
    case Nil{} _:
      K.none.some(A.Val, Bt.Vars.has(vs, i, A.Real(v, rs)), v, h)
    case Con{Fact{+j, +w}, +rest} Tuple{b, more}:
      known.if(U32.is_eq(j, i), j, w, rest, vs, i, v, rs, {==}, b, h, g => known(rest, vs, i, v, rs, more, g))

def var.if(q: Bool, +w: A.Val, +m: Maybe<&2, A.Val>, +n: Maybe<&2, U32>, +v: A.Val, +rs: A.Areas(), h: {Bool.pick(Maybe<&2, A.Val>, q, Some{w}, m) == Some{v} : Maybe<&2, A.Val>}, next: {m == Some{v} : Maybe<&2, A.Val>} -> A.Gives(n, v, rs)) -> A.Gives(Bool.pick(Maybe<&2, U32>, q, Some{A.Real(w, rs)}, n), v, rs):
  match q:
    case True{}:
      %K.some.inj(A.Val, w, v, h) : A.Gives(Some{A.Real(w, rs)}, _, rs)
      {==}
    case False{}:
      next(h)

def var(us: Facts(), +vs: Xs(), +fs: Facts(), +i: U32, +v: A.Val, +rs: A.Areas(), +a: L.Has.all(Un(fs, rs), vs), h: {Var(us, fs, i) == Some{v} : Maybe<&2, A.Val>}) -> A.Gives(L.Look(Un(us, rs), vs, i), v, rs):
  match us:
    case Nil{}:
      known(fs, vs, i, v, rs, a, h)
    case Con{Fact{+j, +w}, +rest}:
      var.if(U32.is_eq(j, i), w, Var(rest, fs, i), L.Look(Un(rest, rs), vs, i), v, rs, h, g => var(rest, vs, fs, i, v, rs, a, g))

# the number that the code computes for the place s of the buffer b
def Index(+b: U32, +s: U32, +x: U32) -> U32:
  match b:
    case 0:
      U32.add(s, x)
    case _:
      x

# v is the number of the place p in the buffer b
def Aims(+b: U32, +v: A.Val, +rs: A.Areas(), +s: U32, p: Spot) -> Data:
  match p:
    case Spot{+r, +q}:
      K.P2({b == A.Buf(rs, r) : U32}, K.P2({A.Has(rs, r, q) == True{} : Bool}, {Index(b, s, A.Real(v, rs)) == A.Addr(rs, s, r, q) : U32}))

def aim.if(z: Bool, +r: Nat, +q: U32, +p: Spot, -P: Spot -> Data, h: {Bool.pick(Maybe<&2, Spot>, z, Some{Spot{r, q}}, None{}) == Some{p} : Maybe<&2, Spot>}, yes: {z == True{} : Bool} -> P(Spot{r, q})) -> P(p):
  match z:
    case True{}:
      %K.some.inj(Spot, Spot{r, q}, p, h) : P(_)
      yes({==})
    case False{}:
      K.none.some(Spot, P(p), p, h)

def index.c(c: Bool, +s: U32, +x: U32) -> {Index(Bool.pick(U32, c, 0, 1), s, x) == Bool.pick(U32, c, U32.add(s, x), x) : U32}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def aim(+b: U32, +r: Nat, +q: U32, +v: A.Val, +rs: A.Areas(), +s: U32, +e: {A.Real(v, rs) == U32.add(A.First(rs, r), q) : U32}, +h: {U32.is_eq(b, A.Buf(rs, r)) && A.Has(rs, r, q) == True{} : Bool}) -> Aims(b, v, rs, s, Spot{r, q}):
  +be = {No.eq.of(b, A.Buf(rs, r), K.and.l(U32.is_eq(b, A.Buf(rs, r)), A.Has(rs, r, q), h)) : {b == A.Buf(rs, r) : U32}}
  (be, (K.and.r(U32.is_eq(b, A.Buf(rs, r)), A.Has(rs, r, q), h), (%Equal.sym(U32, b, A.Buf(rs, r), be) : {Index(_, s, A.Real(v, rs)) == A.Addr(rs, s, r, q) : U32};
    %Equal.sym(U32, A.Real(v, rs), U32.add(A.First(rs, r), q), e) : {Index(A.Buf(rs, r), s, _) == A.Addr(rs, s, r, q) : U32}; index.c(A.Area.c(A.Nth(rs, r)), s, U32.add(A.First(rs, r), q)))))

def start.if(z: Bool, +b: U32, +x: U32, +rs: A.Areas(), +s: U32, +p: Spot, +e: {Is.start(rs) == z : Bool}, h: {Bool.pick(Maybe<&2, Spot>, z, Aim(b, 0n, x, rs), None{}) == Some{p} : Maybe<&2, Spot>}) -> Aims(b, A.Num{x}, rs, s, p):
  match z:
    case True{}:
      +z0 = {K.eq.nat(A.Area.a(A.Nth(rs, 0n)), 0n, K.and.r(A.Area.c(A.Nth(rs, 0n)), Nat.is_eq(A.Area.a(A.Nth(rs, 0n)), 0n), e)) : {A.Area.a(A.Nth(rs, 0n)) == 0n : Nat}}
      aim.if(U32.is_eq(b, A.Buf(rs, 0n)) && A.Has(rs, 0n, x), 0n, x, p, q => Aims(b, A.Num{x}, rs, s, q), h, g => aim(b, 0n, x, A.Num{x}, rs, s, (%Equal.sym(Nat, A.Area.a(A.Nth(rs, 0n)), 0n, z0) : {x == U32.add(Gr.U(Nat.double(_)), x) : U32}; Equal.sym(U32, U32.add(0, x), x, Gr.zero.l(x))), g))
    case False{}:
      K.none.some(Spot, Aims(b, A.Num{x}, rs, s, p), p, h)

def place(v: A.Val, +b: U32, +rs: A.Areas(), +s: U32, +p: Spot, h: {Place(v, b, rs) == Some{p} : Maybe<&2, Spot>}) -> Aims(b, v, rs, s, p):
  match v:
    case A.Num{+x}:
      start.if(Is.start(rs), b, x, rs, s, p, {==}, h)
    case A.Wrd{+r, +q}:
      aim.if(U32.is_eq(b, A.Buf(rs, r)) && A.Has(rs, r, q), r, q, p, o => Aims(b, A.Wrd{r, q}, rs, s, o), h, g => aim(b, r, q, A.Wrd{r, q}, rs, s, {==}, g))
    case A.Ptr{+r, +q}:
      K.none.some(Spot, Aims(b, A.Ptr{r, q}, rs, s, p), p, h)
    case A.Hlf{+r}:
      K.none.some(Spot, Aims(b, A.Hlf{r}, rs, s, p), p, h)

# An index of the code
def index.run(c: Bool, +e: Sh.Exp, +n: U32, +ws: Xs(), +bs: Mm.Buffers, +s: U32, +x: U32, +ba: Bt.Vars.has(ws, G.Base(), s), h: {Me.Exp.eval(e, n, ws, bs) == Some{x} : Maybe<&2, U32>}) -> {Me.Exp.eval(G.Group.index(Bool.pick(U32, c, 0, 1), e), n, ws, bs) == Some{Index(Bool.pick(U32, c, 0, 1), s, x)} : Maybe<&2, U32>}:
  match c:
    case True{}:
      %Equal.sym(Maybe<&2, U32>, Me.At(U32, ws, G.Base(), 0), Some{s}, ba) : {Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(e, n, ws, bs), y => Some{U32.add(a, y)})) == Some{U32.add(s, x)} : Maybe<&2, U32>}
      %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, n, ws, bs), Some{x}, h) : {Maybe.bind(&2, U32, U32, _, y => Some{U32.add(s, y)}) == Some{U32.add(s, x)} : Maybe<&2, U32>}
      {==}
    case False{}:
      h

# where the code reads or writes
def At(+b: U32, +i: Sh.Exp, +n: U32, +ws: Xs(), +bs: Mm.Buffers) -> Maybe<&2, U32>:
  Me.Exp.eval(G.Group.index(b, M.X(i)), n, ws, bs)

def Aimed(+b: U32, +m: Maybe<&2, U32>, +rs: A.Areas(), +s: U32, p: Spot) -> Data:
  match p:
    case Spot{+r, +q}:
      K.P2({b == A.Buf(rs, r) : U32}, K.P2({A.Has(rs, r, q) == True{} : Bool}, {m == Some{A.Addr(rs, s, r, q)} : Maybe<&2, U32>}))

def at.place(p: Spot, +b: U32, +i: Sh.Exp, +n: U32, +ws: Xs(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +w: A.Val, +ba: Bt.Vars.has(ws, G.Base(), s), h: A.Gives(Num(i, n, ws, bs), w, rs), a: Aims(b, w, rs, s, p)) -> Aimed(b, At(b, i, n, ws, bs), rs, s, p):
  match p a:
    case Spot{+r, +q} Tuple{+be, (+ha, ix)}:
      (be, (ha, (%Equal.sym(U32, b, A.Buf(rs, r), be) : {At(_, i, n, ws, bs) == Some{A.Addr(rs, s, r, q)} : Maybe<&2, U32>};
        Equal.trans(Maybe<&2, U32>, At(A.Buf(rs, r), i, n, ws, bs), Some{Index(A.Buf(rs, r), s, A.Real(w, rs))}, Some{A.Addr(rs, s, r, q)}, index.run(A.Area.c(A.Nth(rs, r)), M.X(i), n, ws, bs, s, A.Real(w, rs), ba, h),
          (%be : {Some{Index(_, s, A.Real(w, rs))} == Some{A.Addr(rs, s, r, q)} : Maybe<&2, U32>}; Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Index(b, s, A.Real(w, rs)), A.Addr(rs, s, r, q), ix))))))

def got(p: Spot, +b: U32, +m: Maybe<&2, U32>, +ps: Cells(), +rs: A.Areas(), +s: U32, +bs: Mm.Buffers, +v: A.Val, al: All(ps, rs, s, bs), a: Aimed(b, m, rs, s, p), h: {Got(ps, p) == Some{v} : Maybe<&2, A.Val>}) -> A.Gives(Maybe.bind(&2, U32, U32, m, j => Me.Read(bs, b, j)), v, rs):
  match p a:
    case Spot{+r, +q} Tuple{+be, (_, ix)}:
      %Equal.sym(Maybe<&2, U32>, m, Some{A.Addr(rs, s, r, q)}, ix) : A.Gives(Maybe.bind(&2, U32, U32, _, j => Me.Read(bs, b, j)), v, rs)
      %Equal.sym(U32, b, A.Buf(rs, r), be) : A.Gives(Me.Read(bs, _, A.Addr(rs, s, r, q)), v, rs)
      K.p2.fst({Me.Read(bs, A.Buf(rs, r), A.Addr(rs, s, r, q)) == Some{A.Real(v, rs)} : Maybe<&2, U32>}, {A.Has(rs, r, q) == True{} : Bool}, find(ps, r, q, v, rs, s, bs, al, h))

def load.of(+b: U32, +i: Sh.Exp, +n: U32, +ws: Xs(), +bs: Mm.Buffers, +ps: Cells(), +rs: A.Areas(), +s: U32, +w: A.Val, +v: A.Val, +ba: Bt.Vars.has(ws, G.Base(), s), +al: All(ps, rs, s, bs), +a: A.Gives(Num(i, n, ws, bs), w, rs), t: Sigma<Spot, p => {Place(w, b, rs) == Some{p} : Maybe<&2, Spot>} & {Got(ps, p) == Some{v} : Maybe<&2, A.Val>}>) ->
    A.Gives(Num(Sh.Exp.at{b, i}, n, ws, bs), v, rs):
  match t:
    case (+p, (e, f)):
      got(p, b, At(b, i, n, ws, bs), ps, rs, s, bs, v, al, at.place(p, b, i, n, ws, bs, rs, s, w, ba, a, place(w, b, rs, s, p, e)), f)

def load(+b: U32, +i: Sh.Exp, +n: U32, +ws: Xs(), +bs: Mm.Buffers, +ps: Cells(), +rs: A.Areas(), +s: U32, +v: A.Val, +m: Maybe<&2, A.Val>, +ba: Bt.Vars.has(ws, G.Base(), s), +al: All(ps, rs, s, bs), t: Sigma<A.Val, w => {m == Some{w} : Maybe<&2, A.Val>} & {Load(b, w, ps, rs) == Some{v} : Maybe<&2, A.Val>}>,
    next: @+w: A.Val -> {m == Some{w} : Maybe<&2, A.Val>} -> A.Gives(Num(i, n, ws, bs), w, rs)) -> A.Gives(Num(Sh.Exp.at{b, i}, n, ws, bs), v, rs):
  match t:
    case (+w, (e, f)):
      load.of(b, i, n, ws, bs, ps, rs, s, w, v, ba, al, next(w)(e), Ro.bind.split(Spot, A.Val, Place(w, b, rs), p => Got(ps, p), v, f))

# Two values, and three
# ---------------------

def Two(+o: Sh.Bin, +a: Maybe<&2, U32>, +b: Maybe<&2, U32>) -> Maybe<&2, U32>:
  Maybe.bind(&2, U32, U32, a, +x => Maybe.bind(&2, U32, U32, b, y => Me.Bin.eval(o, x, y)))

def two.end(+q: Bool, +o: Sh.Bin, +a: A.Val, +b: A.Val, +m: Maybe<&2, U32>, +mb: Maybe<&2, U32>, +rs: A.Areas(), +v: A.Val, +fi: A.Areas.fine(rs), ha: A.Gives(m, a, rs), +hb: A.Gives(mb, b, rs), l: @+z: U32 -> {q == True{} : Bool} -> {mb == Some{z} : Maybe<&2, U32>} -> C.Low(z),
    f: {A.Op(q, o, a, b, rs) == Some{v} : Maybe<&2, A.Val>}) -> A.Gives(Two(o, m, mb), v, rs):
  %Equal.sym(Maybe<&2, U32>, m, Some{A.Real(a, rs)}, ha) : A.Gives(Two(o, _, mb), v, rs)
  %Equal.sym(Maybe<&2, U32>, mb, Some{A.Real(b, rs)}, hb) : A.Gives(Two(o, Some{A.Real(a, rs)}, _), v, rs)
  A.op(q, o, a, b, rs, v, fi, e => l(A.Real(b, rs))(e)(hb), f)

def two.right(+q: Bool, +o: Sh.Bin, +a: A.Val, +m: Maybe<&2, U32>, +mb: Maybe<&2, U32>, +sb: Maybe<&2, A.Val>, +rs: A.Areas(), +v: A.Val, +fi: A.Areas.fine(rs), ha: A.Gives(m, a, rs), t: Sigma<A.Val, b => {sb == Some{b} : Maybe<&2, A.Val>} & {A.Op(q, o, a, b, rs) == Some{v} : Maybe<&2, A.Val>}>,
    next: @+b: A.Val -> {sb == Some{b} : Maybe<&2, A.Val>} -> A.Gives(mb, b, rs), l: @+z: U32 -> {q == True{} : Bool} -> {mb == Some{z} : Maybe<&2, U32>} -> C.Low(z)) -> A.Gives(Two(o, m, mb), v, rs):
  match t:
    case (+b, (e, f)):
      two.end(q, o, a, b, m, mb, rs, v, fi, ha, next(b)(e), l, f)

def two.left(+q: Bool, +o: Sh.Bin, +m: Maybe<&2, U32>, +mb: Maybe<&2, U32>, +sa: Maybe<&2, A.Val>, +sb: Maybe<&2, A.Val>, +rs: A.Areas(), +v: A.Val, +fi: A.Areas.fine(rs), t: Sigma<A.Val, a => {sa == Some{a} : Maybe<&2, A.Val>} & {Maybe.bind(&2, A.Val, A.Val, sb, +b => A.Op(q, o, a, b, rs)) == Some{v} : Maybe<&2, A.Val>}>,
    one: @+a: A.Val -> {sa == Some{a} : Maybe<&2, A.Val>} -> A.Gives(m, a, rs), next: @+b: A.Val -> {sb == Some{b} : Maybe<&2, A.Val>} -> A.Gives(mb, b, rs), l: @+z: U32 -> {q == True{} : Bool} -> {mb == Some{z} : Maybe<&2, U32>} -> C.Low(z)) -> A.Gives(Two(o, m, mb), v, rs):
  match t:
    case (+a, (e, f)):
      two.right(q, o, a, m, mb, sb, rs, v, fi, one(a)(e), Ro.bind.split(A.Val, A.Val, sb, +b => A.Op(q, o, a, b, rs), v, f), next, l)

def ones.of(+m: Maybe<&2, U32>, +sm: Maybe<&2, A.Val>, +rs: A.Areas(), +v: A.Val, t: Sigma<A.Val, a => {sm == Some{a} : Maybe<&2, A.Val>} & {Some{A.Num{Me.Ones(A.Real(a, rs))}} == Some{v} : Maybe<&2, A.Val>}>, one: @+a: A.Val -> {sm == Some{a} : Maybe<&2, A.Val>} -> A.Gives(m, a, rs)) -> A.Gives(Maybe.bind(&2, U32, U32, m, a => Some{Me.Ones(a)}), v, rs):
  match t:
    case (+a, (e, f)):
      %Equal.sym(Maybe<&2, U32>, m, Some{A.Real(a, rs)}, one(a)(e)) : A.Gives(Maybe.bind(&2, U32, U32, _, a => Some{Me.Ones(a)}), v, rs)
      %K.some.inj(A.Val, A.Num{Me.Ones(A.Real(a, rs))}, v, f) : A.Gives(Some{Me.Ones(A.Real(a, rs))}, _, rs)
      {==}

def Three(+a: Maybe<&2, U32>, +b: Maybe<&2, U32>, +c: Maybe<&2, U32>) -> Maybe<&2, U32>:
  Maybe.bind(&2, U32, U32, a, +x => Maybe.bind(&2, U32, U32, b, +y => Maybe.bind(&2, U32, U32, c, z => Some{Me.Pick(x, y, z)})))

def pick.real(q: Bool, +a: A.Val, +b: A.Val, +rs: A.Areas()) -> {Bool.pick(U32, q, A.Real(a, rs), A.Real(b, rs)) == A.Real(Bool.pick(A.Val, q, a, b), rs) : U32}:
  match q:
    case True{}:
      {==}
    case False{}:
      {==}

def picked(+c: U32, a: A.Val, b: A.Val, +rs: A.Areas()) -> {Me.Pick(c, A.Real(a, rs), A.Real(b, rs)) == A.Real(Picked(c, a, b), rs) : U32}:
  match a b:
    case A.Num{+x} A.Num{+y}:
      {==}
    case A.Num{+x} A.Ptr{+k, +j}:
      pick.real(U32.is_ne(c, 0), A.Num{x}, A.Ptr{k, j}, rs)
    case A.Num{+x} A.Wrd{+k, +j}:
      pick.real(U32.is_ne(c, 0), A.Num{x}, A.Wrd{k, j}, rs)
    case A.Num{+x} A.Hlf{+k}:
      pick.real(U32.is_ne(c, 0), A.Num{x}, A.Hlf{k}, rs)
    case A.Ptr{+r, +q} A.Num{+y}:
      pick.real(U32.is_ne(c, 0), A.Ptr{r, q}, A.Num{y}, rs)
    case A.Ptr{+r, +q} A.Ptr{+k, +j}:
      pick.real(U32.is_ne(c, 0), A.Ptr{r, q}, A.Ptr{k, j}, rs)
    case A.Ptr{+r, +q} A.Wrd{+k, +j}:
      pick.real(U32.is_ne(c, 0), A.Ptr{r, q}, A.Wrd{k, j}, rs)
    case A.Ptr{+r, +q} A.Hlf{+k}:
      pick.real(U32.is_ne(c, 0), A.Ptr{r, q}, A.Hlf{k}, rs)
    case A.Wrd{+r, +q} A.Num{+y}:
      pick.real(U32.is_ne(c, 0), A.Wrd{r, q}, A.Num{y}, rs)
    case A.Wrd{+r, +q} A.Ptr{+k, +j}:
      pick.real(U32.is_ne(c, 0), A.Wrd{r, q}, A.Ptr{k, j}, rs)
    case A.Wrd{+r, +q} A.Wrd{+k, +j}:
      pick.real(U32.is_ne(c, 0), A.Wrd{r, q}, A.Wrd{k, j}, rs)
    case A.Wrd{+r, +q} A.Hlf{+k}:
      pick.real(U32.is_ne(c, 0), A.Wrd{r, q}, A.Hlf{k}, rs)
    case A.Hlf{+r} A.Num{+y}:
      pick.real(U32.is_ne(c, 0), A.Hlf{r}, A.Num{y}, rs)
    case A.Hlf{+r} A.Ptr{+k, +j}:
      pick.real(U32.is_ne(c, 0), A.Hlf{r}, A.Ptr{k, j}, rs)
    case A.Hlf{+r} A.Wrd{+k, +j}:
      pick.real(U32.is_ne(c, 0), A.Hlf{r}, A.Wrd{k, j}, rs)
    case A.Hlf{+r} A.Hlf{+k}:
      pick.real(U32.is_ne(c, 0), A.Hlf{r}, A.Hlf{k}, rs)

def pick.c(+mc: Maybe<&2, U32>, +sc: Maybe<&2, A.Val>, +x: U32, +a: A.Val, +rs: A.Areas(), +v: A.Val, t: Sigma<A.Val, d => {sc == Some{d} : Maybe<&2, A.Val>} & {Some{Picked(x, a, d)} == Some{v} : Maybe<&2, A.Val>}>, lc: @+d: A.Val -> {sc == Some{d} : Maybe<&2, A.Val>} -> A.Gives(mc, d, rs)) -> A.Gives(Three(Some{x}, Some{A.Real(a, rs)}, mc), v, rs):
  match t:
    case (+d, (e, f)):
      %Equal.sym(Maybe<&2, U32>, mc, Some{A.Real(d, rs)}, lc(d)(e)) : A.Gives(Three(Some{x}, Some{A.Real(a, rs)}, _), v, rs)
      %K.some.inj(A.Val, Picked(x, a, d), v, f) : A.Gives(Some{Me.Pick(x, A.Real(a, rs), A.Real(d, rs))}, _, rs)
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Me.Pick(x, A.Real(a, rs), A.Real(d, rs)), A.Real(Picked(x, a, d), rs), picked(x, a, d, rs))

def Pick.c(+sc: Maybe<&2, A.Val>, +x: U32, +a: A.Val) -> Maybe<&2, A.Val>:
  Maybe.bind(&2, A.Val, A.Val, sc, +d => Some{Picked(x, a, d)})

def Pick.b(+sb: Maybe<&2, A.Val>, +sc: Maybe<&2, A.Val>, +x: U32) -> Maybe<&2, A.Val>:
  Maybe.bind(&2, A.Val, A.Val, sb, +b => Pick.c(sc, x, b))

def pick.b(+mb: Maybe<&2, U32>, +mc: Maybe<&2, U32>, +sb: Maybe<&2, A.Val>, +sc: Maybe<&2, A.Val>, +x: U32, +rs: A.Areas(), +v: A.Val, t: Sigma<A.Val, b => {sb == Some{b} : Maybe<&2, A.Val>} & {Pick.c(sc, x, b) == Some{v} : Maybe<&2, A.Val>}>,
    lb: @+d: A.Val -> {sb == Some{d} : Maybe<&2, A.Val>} -> A.Gives(mb, d, rs), lc: @+d: A.Val -> {sc == Some{d} : Maybe<&2, A.Val>} -> A.Gives(mc, d, rs)) -> A.Gives(Three(Some{x}, mb, mc), v, rs):
  match t:
    case (+b, (e, f)):
      %Equal.sym(Maybe<&2, U32>, mb, Some{A.Real(b, rs)}, lb(b)(e)) : A.Gives(Three(Some{x}, _, mc), v, rs)
      pick.c(mc, sc, x, b, rs, v, Ro.bind.split(A.Val, A.Val, sc, +d => Some{Picked(x, b, d)}, v, f), lc)

def pick.a(+ma: Maybe<&2, U32>, +mb: Maybe<&2, U32>, +mc: Maybe<&2, U32>, +sa: Maybe<&2, A.Val>, +sb: Maybe<&2, A.Val>, +sc: Maybe<&2, A.Val>, +rs: A.Areas(), +v: A.Val, t: Sigma<A.Val, a => {sa == Some{a} : Maybe<&2, A.Val>} & {Pick.b(sb, sc, A.Real(a, rs)) == Some{v} : Maybe<&2, A.Val>}>,
    la: @+d: A.Val -> {sa == Some{d} : Maybe<&2, A.Val>} -> A.Gives(ma, d, rs), lb: @+d: A.Val -> {sb == Some{d} : Maybe<&2, A.Val>} -> A.Gives(mb, d, rs), lc: @+d: A.Val -> {sc == Some{d} : Maybe<&2, A.Val>} -> A.Gives(mc, d, rs)) -> A.Gives(Three(ma, mb, mc), v, rs):
  match t:
    case (+a, (e, f)):
      %Equal.sym(Maybe<&2, U32>, ma, Some{A.Real(a, rs)}, la(a)(e)) : A.Gives(Three(_, mb, mc), v, rs)
      pick.b(mb, mc, sb, sc, A.Real(a, rs), rs, v, Ro.bind.split(A.Val, A.Val, sb, +b => Pick.c(sc, A.Real(a, rs), b), v, f), lb, lc)

# AN EXPRESSION has the value that Sx finds
def ex(e: Sh.Exp, +n: U32, +us: Facts(), +vs: Xs(), +fs: Facts(), +ps: Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +v: A.Val, +r: L.Room(vs), +g: L.Yes(L.Sets.ok(Un(us, rs))), +fi: A.Areas.fine(rs), +ha: L.Has.all(Un(fs, rs), vs), +ba: Bt.Vars.has(L.Puts(Un(us, rs), vs), G.Base(), s), +al: All(ps, rs, s, bs),
    h: {Sx(e, us, fs, ps, rs) == Some{v} : Maybe<&2, A.Val>}) -> A.Gives(Num(e, n, L.Puts(Un(us, rs), vs), bs), v, rs):
  match e:
    case Sh.Exp.k{+x}:
      %K.some.inj(A.Val, A.Num{x}, v, h) : A.Gives(Some{x}, _, rs)
      {==}
    case Sh.Exp.var{+i}:
      Equal.trans(Maybe<&2, U32>, Me.At(U32, L.Puts(Un(us, rs), vs), i, 0), L.Look(Un(us, rs), vs, i), Some{A.Real(v, rs)}, L.look(Un(us, rs), vs, i, r, g), var(us, vs, fs, i, v, rs, ha, h))
    case Sh.Exp.at{+b, +i}:
      load(b, i, n, L.Puts(Un(us, rs), vs), bs, ps, rs, s, v, Sx(i, us, fs, ps, rs), ba, al, Ro.bind.split(A.Val, A.Val, Sx(i, us, fs, ps, rs), +w => Load(b, w, ps, rs), v, h), +w => a => ex(i, n, us, vs, fs, ps, bs, rs, s, w, r, g, fi, ha, ba, al, a))
    case Sh.Exp.op{+o, +x, +y}:
      two.left(C.Masked(y), o, Num(x, n, L.Puts(Un(us, rs), vs), bs), Num(y, n, L.Puts(Un(us, rs), vs), bs), Sx(x, us, fs, ps, rs), Sx(y, us, fs, ps, rs), rs, v, fi, Ro.bind.split(A.Val, A.Val, Sx(x, us, fs, ps, rs), +a => Maybe.bind(&2, A.Val, A.Val, Sx(y, us, fs, ps, rs), +b => A.Op(C.Masked(y), o, a, b, rs)), v, h),
        +w => a => ex(x, n, us, vs, fs, ps, bs, rs, s, w, r, g, fi, ha, ba, al, a), +w => a => ex(y, n, us, vs, fs, ps, bs, rs, s, w, r, g, fi, ha, ba, al, a), +z => m => q => C.low(y, n, L.Puts(Un(us, rs), vs), bs, z, m, q))
    case Sh.Exp.ones{+x}:
      ones.of(Num(x, n, L.Puts(Un(us, rs), vs), bs), Sx(x, us, fs, ps, rs), rs, v, Ro.bind.split(A.Val, A.Val, Sx(x, us, fs, ps, rs), +a => Some{A.Num{Me.Ones(A.Real(a, rs))}}, v, h), +w => a => ex(x, n, us, vs, fs, ps, bs, rs, s, w, r, g, fi, ha, ba, al, a))
    case Sh.Exp.pick{+c, +x, +y}:
      pick.a(Num(c, n, L.Puts(Un(us, rs), vs), bs), Num(x, n, L.Puts(Un(us, rs), vs), bs), Num(y, n, L.Puts(Un(us, rs), vs), bs), Sx(c, us, fs, ps, rs), Sx(x, us, fs, ps, rs), Sx(y, us, fs, ps, rs), rs, v,
        Ro.bind.split(A.Val, A.Val, Sx(c, us, fs, ps, rs), +a => Pick.b(Sx(x, us, fs, ps, rs), Sx(y, us, fs, ps, rs), A.Real(a, rs)), v, h),
        +w => a => ex(c, n, us, vs, fs, ps, bs, rs, s, w, r, g, fi, ha, ba, al, a), +w => a => ex(x, n, us, vs, fs, ps, bs, rs, s, w, r, g, fi, ha, ba, al, a), +w => a => ex(y, n, us, vs, fs, ps, bs, rs, s, w, r, g, fi, ha, ba, al, a))
    case Sh.Exp.lane{}:
      K.none.some(A.Val, A.Gives(Num(Sh.Exp.lane{}, n, L.Puts(Un(us, rs), vs), bs), v, rs), v, h)
