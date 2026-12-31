import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/nums.bend as Nu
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

# Code of a slice as a computation on its known words
# ===================================================
#
# A list says what is known of the variables (./lets.bend), and another one, ps, what is known of the slice: the words of the machine, from its start on, and
# those of the links. Go runs a code on these two lists alone. When it comes to an end, the slice of the code does the same with the buffers, and changes no
# other word (go). So a long row of writes is one computation. Go knows only reads of words in ps, and writes to them; none of the other buffers.

def Xs() -> Data:
  List<&2, U32>

# far: a word of the links, else one of the machine
type Cell is Data:
  Cell{far: Bool, i: U32, x: U32}

def Cells() -> Data:
  List<&2, Cell>

# s: where the slice starts; k: where the links start in it
def Addr(far: Bool, +s: U32, +k: U32, +i: U32) -> U32:
  match far:
    case True{}:
      U32.add(s, U32.add(k, i))
    case False{}:
      U32.add(s, i)

def Both(a: Bool, b: Bool) -> Bool:
  match a b:
    case True{} True{}:
      True{}
    case False{} False{}:
      True{}
    case _ _:
      False{}

def Same(g: Bool, j: U32, f: Bool, i: U32) -> Bool:
  Both(g, f) && U32.is_eq(j, i)

def Find(ps: Cells(), +f: Bool, +i: U32) -> Maybe<&2, U32>:
  match ps:
    case Nil{}:
      None{}
    case Con{Cell{g, j, x}, rest}:
      Bool.pick(Maybe<&2, U32>, Same(g, j, f, i), Some{x}, Find(rest, f, i))

def Upd(ps: Cells(), +f: Bool, +i: U32, +x: U32) -> Cells():
  match ps:
    case Nil{}:
      Nil{}
    case Con{Cell{+g, +j, y}, rest}:
      Con{Cell{g, j, Bool.pick(U32, Same(g, j, f, i), x, y)}, Upd(rest, f, i, x)}

# Values: a number, or a number behind the start of the links
# ------------------------------------------------------------

type Val is Data:
  Val{far: Bool, x: U32}

def Near(m: Maybe<&2, U32>) -> Maybe<&2, Val>:
  Maybe.map(&2, U32, Val, x => Val{False{}, x}, m)

def Num.of(v: Val) -> Maybe<&2, U32>:
  match v:
    case Val{True{}, _}:
      None{}
    case Val{False{}, x}:
      Some{x}

def Real(+k: U32, v: Val) -> U32:
  match v:
    case Val{True{}, x}:
      U32.add(k, x)
    case Val{False{}, x}:
      x

def Is.add(o: Sh.Bin) -> Bool:
  match o:
    case Sh.Bin.add{}:
      True{}
    case _:
      False{}

def Op(+o: Sh.Bin, a: Val, b: Val) -> Maybe<&2, Val>:
  match a b:
    case Val{False{}, x} Val{False{}, y}:
      Near(Me.Bin.eval(o, x, y))
    case Val{True{}, x} Val{False{}, y}:
      Bool.pick(Maybe<&2, Val>, Is.add(o), Some{Val{True{}, U32.add(x, y)}}, None{})
    case _ _:
      None{}

def Found(ps: Cells(), v: Val) -> Maybe<&2, U32>:
  match v:
    case Val{+f, +i}:
      Find(ps, f, i)

# what is known of the variable i: us was set since the start, and fs is of the start
def Fact(fs: L.Sets(), +i: U32) -> Maybe<&2, U32>:
  match fs:
    case Nil{}:
      None{}
    case Con{L.Known{j, x}, rest}:
      Bool.pick(Maybe<&2, U32>, U32.is_eq(j, i), Some{x}, Fact(rest, i))

def Var(us: L.Sets(), +fs: L.Sets(), +i: U32) -> Maybe<&2, U32>:
  match us:
    case Nil{}:
      Fact(fs, i)
    case Con{L.Known{j, x}, rest}:
      Bool.pick(Maybe<&2, U32>, U32.is_eq(j, i), Some{x}, Var(rest, fs, i))

def Sx(e: Sh.Exp, +us: L.Sets(), +fs: L.Sets(), +ps: Cells()) -> Maybe<&2, Val>:
  match e:
    case Sh.Exp.k{x}:
      Some{Val{False{}, x}}
    case Sh.Exp.var{+i}:
      Bool.pick(Maybe<&2, Val>, U32.is_eq(i, G.Rel()), Some{Val{True{}, 0}}, Near(Var(us, fs, i)))
    case Sh.Exp.at{+b, i}:
      Bool.pick(Maybe<&2, Val>, U32.is_eq(b, 0), Maybe.bind(&2, Val, Val, Sx(i, us, fs, ps), v => Near(Found(ps, v))), None{})
    case Sh.Exp.op{+o, x, +y}:
      Maybe.bind(&2, Val, Val, Sx(x, us, fs, ps), +a => Maybe.bind(&2, Val, Val, Sx(y, us, fs, ps), b => Op(o, a, b)))
    case Sh.Exp.ones{x}:
      Maybe.bind(&2, U32, Val, Maybe.bind(&2, Val, U32, Sx(x, us, fs, ps), v => Num.of(v)), a => Some{Val{False{}, Me.Ones(a)}})
    case Sh.Exp.pick{c, +x, +y}:
      Maybe.bind(&2, U32, Val, Maybe.bind(&2, Val, U32, Sx(c, us, fs, ps), v => Num.of(v)), +a => Maybe.bind(&2, U32, Val, Maybe.bind(&2, Val, U32, Sx(x, us, fs, ps), v => Num.of(v)), +b =>
        Maybe.bind(&2, U32, Val, Maybe.bind(&2, Val, U32, Sx(y, us, fs, ps), v => Num.of(v)), d => Some{Val{False{}, Me.Pick(a, b, d)}})))
    case Sh.Exp.lane{}:
      None{}

# a number
def Sn(+e: Sh.Exp, +us: L.Sets(), +fs: L.Sets(), +ps: Cells()) -> Maybe<&2, U32>:
  Maybe.bind(&2, Val, U32, Sx(e, us, fs, ps), v => Num.of(v))

# The code
# --------

type State is Data:
  State{us: L.Sets(), ps: Cells()}

def State.us(s: State) -> L.Sets():
  match s:
    case State{us, _}:
      us

def State.ps(s: State) -> Cells():
  match s:
    case State{_, ps}:
      ps

def May(+i: U32) -> Bool:
  L.Ok(i) && (Bool.not(U32.is_eq(i, G.Rel())) && Bool.not(U32.is_eq(i, G.Base())))

def Upd.at(ps: Cells(), v: Val, +x: U32) -> Cells():
  match v:
    case Val{+f, +i}:
      Upd(ps, f, i, x)

def Go(c: Sh.Code, +us: L.Sets(), +fs: L.Sets(), +ps: Cells()) -> Maybe<&2, State>:
  match c:
    case Sh.Code.end{}:
      Some{State{us, ps}}
    case Sh.Code.set{+i, +e, +d}:
      Bool.pick(Maybe<&2, State>, May(i), Maybe.bind(&2, U32, State, Sn(e, us, fs, ps), x => Go(d, Con{L.Known{i, x}, us}, fs, ps)), None{})
    case Sh.Code.put{+b, +a, +e, +d}:
      Bool.pick(Maybe<&2, State>, U32.is_eq(b, 0), Maybe.bind(&2, Val, State, Sx(a, us, fs, ps), +v => Maybe.bind(&2, U32, State, Found(ps, v), _ => Maybe.bind(&2, U32, State, Sn(e, us, fs, ps), x => Go(d, us, fs, Upd.at(ps, v, x))))), None{})
    case Sh.Code.if{+t, +a, +b, +d}:
      Maybe.bind(&2, U32, State, Sn(t, us, fs, ps), +x => Maybe.bind(&2, State, State, Bool.pick(Maybe<&2, State>, U32.is_ne(x, 0), Go(a, us, fs, ps), Go(b, us, fs, ps)), +s => Go(d, State.us(s), fs, State.ps(s))))
    case Sh.Code.switch{_, _, _}:
      None{}
    case Sh.Code.case{_, _}:
      None{}

# What the lists say of the buffers
# ---------------------------------

# each word is there, and its number is below 128
def All(ps: Cells(), +s: U32, +k: U32, +bs: Mm.Buffers) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Cell{+f, +i, +x}, rest}:
      K.P2(K.P2({Me.Read(bs, 0, Addr(f, s, k, i)) == Some{x} : Maybe<&2, U32>}, {U32.is_lt(i, 128) == True{} : Bool}), All(rest, s, k, bs))

# the links come after the machine, and no number is too large
def Fits(+k: Nat) -> Data:
  K.P2(Li.Le(128n, k), {N.fits(Nu.n32(), Nat.add(k, 128n)) == True{} : Bool})

def Sure(+us: L.Sets(), +vs: Xs(), +fs: L.Sets(), +ps: Cells(), +bs: Mm.Buffers, +s: U32, +k: Nat) -> Data:
  K.P2(L.Has.all(fs, vs), K.P2(L.Yes(L.Sets.ok(us)), K.P2({L.Look(us, vs, G.Rel()) == Some{Gr.U(k)} : Maybe<&2, U32>}, K.P2({L.Look(us, vs, G.Base()) == Some{s} : Maybe<&2, U32>}, All(ps, s, Gr.U(k), bs)))))

# the word j of the buffer b is none of ps
def Miss(ps: Cells(), +s: U32, +k: U32, +b: U32, +j: U32) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Cell{+f, +i, _}, rest}:
      K.P2({Wr.Apart(0, Addr(f, s, k, i), b, j) == True{} : Bool}, Miss(rest, s, k, b, j))

def Kept(+bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +j: U32) -> Data:
  K.P2({Me.Read(cs, b, j) == Me.Read(bs, b, j) : Maybe<&2, U32>}, {Wr.Size(cs, b) == Wr.Size(bs, b) : Maybe<&2, U32>})

# the run r ends as the lists us and ps say
def Ends(+r: Maybe<&2, Me.St>, s: State, +vs: Xs(), +fs: L.Sets(), +bs: Mm.Buffers, +s0: U32, +k: Nat, +b: U32, +j: U32) -> Data:
  match s:
    case State{+us, +ps}:
      Sigma<&2, &2, Mm.Buffers, cs => K.P2({r == Some{Me.St{L.Puts(us, vs), cs}} : Maybe<&2, Me.St>}, K.P2(Sure(us, vs, fs, ps, cs, s0, k), K.P2(Miss(ps, s0, Gr.U(k), b, j), Kept(bs, cs, b, j))))>

# Two words are not one
# ---------------------

def over(l: Nat) -> {False{} == Nat.is_le(1n+l, l) : Bool}:
  match l:
    case 0n:
      {==}
    case 1n+(+p):
      over(p)

def below(+i: U32, h: {U32.is_lt(i, 128) == True{} : Bool}) -> Li.Le(1n+U32.to_nat(i), 128n):
  K.lt.le(U32.to_nat(i), 128n, Equal.trans(Bool, Nat.is_lt(U32.to_nat(i), 128n), U32.is_lt(i, 128), True{}, Equal.sym(Bool, U32.is_lt(i, 128), Nat.is_lt(U32.to_nat(i), 128n), Nt.lt.to(i, 128)), h))

def far.nat(+k: Nat, +i: U32, +f: {N.fits(Nu.n32(), Nat.add(k, 128n)) == True{} : Bool}, +h: Li.Le(1n+U32.to_nat(i), 128n)) -> {U32.to_nat(U32.add(Gr.U(k), i)) == Nat.add(k, U32.to_nat(i)) : Nat}:
  +m = U32.to_nat(i)
  +g = {K.le.mono(k, m, 128n, K.le.trans(m, 1n+m, 128n, K.le.succ(m, m, K.le.refl(m)), h)) : Li.Le(Nat.add(k, m), Nat.add(k, 128n))}
  %Nt.from.to(i) : {U32.to_nat(U32.add(Gr.U(k), _)) == Nat.add(k, m) : Nat}
  %Equal.sym(U32, U32.from_nat(m), Gr.U(m), N.u32.from(m)) : {U32.to_nat(U32.add(Gr.U(k), _)) == Nat.add(k, m) : Nat}
  %Gr.nat(k, m) : {U32.to_nat(_) == Nat.add(k, m) : Nat}
  N.fits.eq(Nu.n32(), Nat.add(k, m), N.fits.le(Nu.n32(), Nat.add(k, m), Nat.add(k, 128n), g, f))

def far.not(-A: Type, +k: Nat, +i: U32, +j: U32, +l: Li.Le(128n, k), +f: {N.fits(Nu.n32(), Nat.add(k, 128n)) == True{} : Bool}, +hi: {U32.is_lt(i, 128) == True{} : Bool}, +hj: {U32.is_lt(j, 128) == True{} : Bool}, e: {U32.add(Gr.U(k), i) == j : U32}) -> A:
  +m = U32.to_nat(i)
  +n = U32.to_nat(j)
  +q = {Equal.trans(Nat, Nat.add(k, m), U32.to_nat(U32.add(Gr.U(k), i)), n, Equal.sym(Nat, U32.to_nat(U32.add(Gr.U(k), i)), Nat.add(k, m), far.nat(k, i, f, below(i, hi))), Equal.cong(U32, Nat, x => U32.to_nat(x), U32.add(Gr.U(k), i), j, e)) : {Nat.add(k, m) == n : Nat}}
  K.ff(A, Equal.trans(Bool, False{}, Nat.is_le(1n+n, n), True{}, over(n), K.le.trans(1n+n, 128n, n, below(j, hj), K.le.trans(128n, k, n, l, (%q : Li.Le(k, _); K.le.add(k, m))))))

# no address is the start plus something else
def near.eq(+s: U32, +i: U32, +j: U32, h: {U32.add(s, i) == U32.add(s, j) : U32}) -> {i == j : U32}:
  Gr.cancel(i, j, s, Equal.trans(U32, U32.add(i, s), U32.add(s, i), U32.add(j, s), Gr.comm(i, s), Equal.trans(U32, U32.add(s, i), U32.add(s, j), U32.add(j, s), h, Gr.comm(s, j))))

def other.no(-A: Type, +i: U32, +j: U32, e: {i == j : U32}, h: {U32.is_eq(j, i) == False{} : Bool}) -> A:
  K.ft(A, Equal.trans(Bool, True{}, U32.is_eq(j, j), False{}, Equal.sym(Bool, U32.is_eq(j, j), True{}, No.eq.same(j)), (%e : {U32.is_eq(j, _) == False{} : Bool}; h)))

def addr.go(b: Bool, g: Bool, f: Bool, +s: U32, +k: Nat, +j: U32, +i: U32, +fi: Fits(k), +hi: {U32.is_lt(i, 128) == True{} : Bool}, +hj: {U32.is_lt(j, 128) == True{} : Bool}, h: {Same(g, j, f, i) == False{} : Bool}, +e: {U32.is_eq(Addr(g, s, Gr.U(k), j), Addr(f, s, Gr.U(k), i)) == b : Bool}) -> {b == False{} : Bool}:
  match b g f fi:
    case False{} _ _ _:
      {==}
    case True{} True{} True{} _:
      other.no(({True{} == False{} : Bool}), i, j, Equal.sym(U32, j, i, near.eq(Gr.U(k), j, i, near.eq(s, U32.add(Gr.U(k), j), U32.add(Gr.U(k), i), No.eq.of(U32.add(s, U32.add(Gr.U(k), j)), U32.add(s, U32.add(Gr.U(k), i)), e)))), h)
    case True{} False{} False{} _:
      other.no(({True{} == False{} : Bool}), i, j, Equal.sym(U32, j, i, near.eq(s, j, i, No.eq.of(U32.add(s, j), U32.add(s, i), e))), h)
    case True{} True{} False{} Tuple{+l, +q}:
      far.not(({True{} == False{} : Bool}), k, j, i, l, q, hj, hi, near.eq(s, U32.add(Gr.U(k), j), i, No.eq.of(U32.add(s, U32.add(Gr.U(k), j)), U32.add(s, i), e)))
    case True{} False{} True{} Tuple{+l, +q}:
      far.not(({True{} == False{} : Bool}), k, i, j, l, q, hi, hj, Equal.sym(U32, j, U32.add(Gr.U(k), i), near.eq(s, j, U32.add(Gr.U(k), i), No.eq.of(U32.add(s, j), U32.add(s, U32.add(Gr.U(k), i)), e))))

def addr(+g: Bool, +f: Bool, +s: U32, +k: Nat, +j: U32, +i: U32, +fi: Fits(k), +hi: {U32.is_lt(i, 128) == True{} : Bool}, +hj: {U32.is_lt(j, 128) == True{} : Bool}, h: {Same(g, j, f, i) == False{} : Bool}) -> {U32.is_eq(Addr(g, s, Gr.U(k), j), Addr(f, s, Gr.U(k), i)) == False{} : Bool}:
  addr.go(U32.is_eq(Addr(g, s, Gr.U(k), j), Addr(f, s, Gr.U(k), i)), g, f, s, k, j, i, fi, hi, hj, h, {==})

def both.eq(g: Bool, f: Bool, h: {Both(g, f) == True{} : Bool}) -> {g == f : Bool}:
  match g f:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{} True{}:
      K.ff({False{} == True{} : Bool}, h)

def same.addr(+g: Bool, +f: Bool, +s: U32, +k: U32, +j: U32, +i: U32, +h: {Same(g, j, f, i) == True{} : Bool}) -> {Addr(g, s, k, j) == Addr(f, s, k, i) : U32}:
  %both.eq(g, f, K.and.l(Both(g, f), U32.is_eq(j, i), h)) : {Addr(g, s, k, j) == Addr(_, s, k, i) : U32}
  %No.eq.of(j, i, K.and.r(Both(g, f), U32.is_eq(j, i), h)) : {Addr(g, s, k, j) == Addr(g, s, k, _) : U32}
  {==}

# Reads
# -----

def Holds(+f: Bool, +i: U32, +x: U32, +s: U32, +k: U32, +bs: Mm.Buffers) -> Data:
  K.P2({Me.Read(bs, 0, Addr(f, s, k, i)) == Some{x} : Maybe<&2, U32>}, {U32.is_lt(i, 128) == True{} : Bool})

def find.if(q: Bool, +g: Bool, +j: U32, +y: U32, +rest: Cells(), +f: Bool, +i: U32, +x: U32, +s: U32, +k: U32, +bs: Mm.Buffers, +e: {Same(g, j, f, i) == q : Bool}, a: Holds(g, j, y, s, k, bs), h: {Bool.pick(Maybe<&2, U32>, q, Some{y}, Find(rest, f, i)) == Some{x} : Maybe<&2, U32>}, next: {Find(rest, f, i) == Some{x} : Maybe<&2, U32>} -> Holds(f, i, x, s, k, bs)) -> Holds(f, i, x, s, k, bs):
  match q a:
    case True{} Tuple{r, l}:
      ((%same.addr(g, f, s, k, j, i, e) : {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}; %K.some.inj(U32, y, x, h) : {Me.Read(bs, 0, Addr(g, s, k, j)) == Some{_} : Maybe<&2, U32>}; r), (%No.eq.of(j, i, K.and.r(Both(g, f), U32.is_eq(j, i), e)) : {U32.is_lt(_, 128) == True{} : Bool}; l))
    case False{} _:
      next(h)

def find(ps: Cells(), +f: Bool, +i: U32, +x: U32, +s: U32, +k: U32, +bs: Mm.Buffers, a: All(ps, s, k, bs), h: {Find(ps, f, i) == Some{x} : Maybe<&2, U32>}) -> Holds(f, i, x, s, k, bs):
  match ps a:
    case Nil{} _:
      K.none.some(U32, Holds(f, i, x, s, k, bs), x, h)
    case Con{Cell{+g, +j, +y}, +rest} Tuple{b, more}:
      find.if(Same(g, j, f, i), g, j, y, rest, f, i, x, s, k, bs, {==}, b, h, r => find(rest, f, i, x, s, k, bs, more, r))

def Yields(+m: Maybe<&2, U32>, v: Val, +k: U32) -> Data:
  {m == Some{Real(k, v)} : Maybe<&2, U32>}

def Num(+e: Sh.Exp, +n: U32, +us: L.Sets(), +vs: Xs(), +bs: Mm.Buffers) -> Maybe<&2, U32>:
  Me.Exp.eval(M.X(e), n, L.Puts(us, vs), bs)

def near.inj(m: Maybe<&2, U32>, +k: U32, +v: Val, h: {Near(m) == Some{v} : Maybe<&2, Val>}) -> {m == Some{Real(k, v)} : Maybe<&2, U32>}:
  match m:
    case None{}:
      K.none.some(Val, ({None{} == Some{Real(k, v)} : Maybe<&2, U32>}), v, h)
    case Some{+x}:
      %K.some.inj(Val, Val{False{}, x}, v, h) : {Some{x} == Some{Real(k, _)} : Maybe<&2, U32>}
      {==}

def far.op(o: Sh.Bin, +x: U32, +y: U32, +k: U32, +v: Val, h: {Bool.pick(Maybe<&2, Val>, Is.add(o), Some{Val{True{}, U32.add(x, y)}}, None{}) == Some{v} : Maybe<&2, Val>}) -> {Me.Bin.eval(o, U32.add(k, x), y) == Some{Real(k, v)} : Maybe<&2, U32>}:
  match o:
    case Sh.Bin.add{}:
      %K.some.inj(Val, Val{True{}, U32.add(x, y)}, v, h) : {Some{U32.add(U32.add(k, x), y)} == Some{Real(k, _)} : Maybe<&2, U32>}
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.add(U32.add(k, x), y), U32.add(k, U32.add(x, y)), Gr.assoc(k, x, y))
    case Sh.Bin.sub{}:
      K.none.some(Val, {Me.Bin.eval(Sh.Bin.sub{}, U32.add(k, x), y) == Some{Real(k, v)} : Maybe<&2, U32>}, v, h)
    case Sh.Bin.mul{}:
      K.none.some(Val, {Me.Bin.eval(Sh.Bin.mul{}, U32.add(k, x), y) == Some{Real(k, v)} : Maybe<&2, U32>}, v, h)
    case Sh.Bin.div{}:
      K.none.some(Val, {Me.Bin.eval(Sh.Bin.div{}, U32.add(k, x), y) == Some{Real(k, v)} : Maybe<&2, U32>}, v, h)
    case Sh.Bin.mod{}:
      K.none.some(Val, {Me.Bin.eval(Sh.Bin.mod{}, U32.add(k, x), y) == Some{Real(k, v)} : Maybe<&2, U32>}, v, h)
    case Sh.Bin.and{}:
      K.none.some(Val, {Me.Bin.eval(Sh.Bin.and{}, U32.add(k, x), y) == Some{Real(k, v)} : Maybe<&2, U32>}, v, h)
    case Sh.Bin.or{}:
      K.none.some(Val, {Me.Bin.eval(Sh.Bin.or{}, U32.add(k, x), y) == Some{Real(k, v)} : Maybe<&2, U32>}, v, h)
    case Sh.Bin.xor{}:
      K.none.some(Val, {Me.Bin.eval(Sh.Bin.xor{}, U32.add(k, x), y) == Some{Real(k, v)} : Maybe<&2, U32>}, v, h)
    case Sh.Bin.shl{}:
      K.none.some(Val, {Me.Bin.eval(Sh.Bin.shl{}, U32.add(k, x), y) == Some{Real(k, v)} : Maybe<&2, U32>}, v, h)
    case Sh.Bin.shr{}:
      K.none.some(Val, {Me.Bin.eval(Sh.Bin.shr{}, U32.add(k, x), y) == Some{Real(k, v)} : Maybe<&2, U32>}, v, h)
    case Sh.Bin.eq{}:
      K.none.some(Val, {Me.Bin.eval(Sh.Bin.eq{}, U32.add(k, x), y) == Some{Real(k, v)} : Maybe<&2, U32>}, v, h)
    case Sh.Bin.ne{}:
      K.none.some(Val, {Me.Bin.eval(Sh.Bin.ne{}, U32.add(k, x), y) == Some{Real(k, v)} : Maybe<&2, U32>}, v, h)
    case Sh.Bin.lt{}:
      K.none.some(Val, {Me.Bin.eval(Sh.Bin.lt{}, U32.add(k, x), y) == Some{Real(k, v)} : Maybe<&2, U32>}, v, h)
    case Sh.Bin.ge{}:
      K.none.some(Val, {Me.Bin.eval(Sh.Bin.ge{}, U32.add(k, x), y) == Some{Real(k, v)} : Maybe<&2, U32>}, v, h)

def op(+o: Sh.Bin, a: Val, b: Val, +k: U32, +v: Val, h: {Op(o, a, b) == Some{v} : Maybe<&2, Val>}) -> {Me.Bin.eval(o, Real(k, a), Real(k, b)) == Some{Real(k, v)} : Maybe<&2, U32>}:
  match a b:
    case Val{False{}, +x} Val{False{}, +y}:
      near.inj(Me.Bin.eval(o, x, y), k, v, h)
    case Val{True{}, +x} Val{False{}, +y}:
      far.op(o, x, y, k, v, h)
    case Val{False{}, +x} Val{True{}, +y}:
      K.none.some(Val, ({Me.Bin.eval(o, x, U32.add(k, y)) == Some{Real(k, v)} : Maybe<&2, U32>}), v, h)
    case Val{True{}, +x} Val{True{}, +y}:
      K.none.some(Val, ({Me.Bin.eval(o, U32.add(k, x), U32.add(k, y)) == Some{Real(k, v)} : Maybe<&2, U32>}), v, h)

def num(v: Val, +k: U32, +x: U32, h: {Num.of(v) == Some{x} : Maybe<&2, U32>}) -> {Real(k, v) == x : U32}:
  match v:
    case Val{True{}, +y}:
      K.none.some(U32, ({U32.add(k, y) == x : U32}), x, h)
    case Val{False{}, +y}:
      K.some.inj(U32, y, x, h)

def Split(+m: Maybe<&2, Val>, +x: U32) -> Type:
  Sigma<Val, v => {m == Some{v} : Maybe<&2, Val>} & {Num.of(v) == Some{x} : Maybe<&2, U32>}>

# a number that Sx finds is the value
def as.num(+e: Sh.Exp, +n: U32, +us: L.Sets(), +vs: Xs(), +fs: L.Sets(), +ps: Cells(), +bs: Mm.Buffers, +k: U32, +x: U32, s: Split(Sx(e, us, fs, ps), x), next: @+v: Val -> {Sx(e, us, fs, ps) == Some{v} : Maybe<&2, Val>} -> Yields(Num(e, n, us, vs, bs), v, k)) -> {Num(e, n, us, vs, bs) == Some{x} : Maybe<&2, U32>}:
  match s:
    case (+v, (a, b)):
      %num(v, k, x, b) : {Num(e, n, us, vs, bs) == Some{_} : Maybe<&2, U32>}
      next(v)(a)

def sn.split(+e: Sh.Exp, +us: L.Sets(), +vs: Xs(), +fs: L.Sets(), +ps: Cells(), +x: U32, h: {Sn(e, us, fs, ps) == Some{x} : Maybe<&2, U32>}) -> Split(Sx(e, us, fs, ps), x):
  Ro.bind.split(Val, U32, Sx(e, us, fs, ps), v => Num.of(v), x, h)

def fact.if(q: Bool, +j: U32, +y: U32, +rest: L.Sets(), +vs: Xs(), +i: U32, +x: U32, +e: {U32.is_eq(j, i) == q : Bool}, a: Bt.Vars.has(vs, j, y), h: {Bool.pick(Maybe<&2, U32>, q, Some{y}, Fact(rest, i)) == Some{x} : Maybe<&2, U32>}, next: {Fact(rest, i) == Some{x} : Maybe<&2, U32>} -> Bt.Vars.has(vs, i, x)) -> Bt.Vars.has(vs, i, x):
  match q:
    case True{}:
      %No.eq.of(j, i, e) : Bt.Vars.has(vs, _, x)
      %K.some.inj(U32, y, x, h) : Bt.Vars.has(vs, j, _)
      a
    case False{}:
      next(h)

def fact(fs: L.Sets(), +vs: Xs(), +i: U32, +x: U32, a: L.Has.all(fs, vs), h: {Fact(fs, i) == Some{x} : Maybe<&2, U32>}) -> Bt.Vars.has(vs, i, x):
  match fs a:
    case Nil{} _:
      K.none.some(U32, Bt.Vars.has(vs, i, x), x, h)
    case Con{L.Known{+j, +y}, +rest} Tuple{b, more}:
      fact.if(U32.is_eq(j, i), j, y, rest, vs, i, x, {==}, b, h, g => fact(rest, vs, i, x, more, g))

def var.pick(q: Bool, +y: U32, +m: Maybe<&2, U32>, +n: Maybe<&2, U32>, +x: U32, h: {Bool.pick(Maybe<&2, U32>, q, Some{y}, m) == Some{x} : Maybe<&2, U32>}, next: {m == Some{x} : Maybe<&2, U32>} -> {n == Some{x} : Maybe<&2, U32>}) -> {Bool.pick(Maybe<&2, U32>, q, Some{y}, n) == Some{x} : Maybe<&2, U32>}:
  match q:
    case True{}:
      h
    case False{}:
      next(h)

def var(us: L.Sets(), +vs: Xs(), +fs: L.Sets(), +i: U32, +x: U32, +a: L.Has.all(fs, vs), h: {Var(us, fs, i) == Some{x} : Maybe<&2, U32>}) -> {L.Look(us, vs, i) == Some{x} : Maybe<&2, U32>}:
  match us:
    case Nil{}:
      fact(fs, vs, i, x, a, h)
    case Con{L.Known{+j, +y}, +rest}:
      var.pick(U32.is_eq(j, i), y, Var(rest, fs, i), L.Look(rest, vs, i), x, h, g => var(rest, vs, fs, i, x, a, g))

def var.if(q: Bool, +i: U32, +n: U32, +us: L.Sets(), +vs: Xs(), +fs: L.Sets(), +bs: Mm.Buffers, +s: U32, +k: Nat, +v: Val, +e: {U32.is_eq(i, G.Rel()) == q : Bool}, +r: L.Room(vs), +g: L.Yes(L.Sets.ok(us)), +ha: L.Has.all(fs, vs), +hr: {L.Look(us, vs, G.Rel()) == Some{Gr.U(k)} : Maybe<&2, U32>}, h: {Bool.pick(Maybe<&2, Val>, q, Some{Val{True{}, 0}}, Near(Var(us, fs, i))) == Some{v} : Maybe<&2, Val>}) ->
    Yields(Me.At(U32, L.Puts(us, vs), i, 0), v, Gr.U(k)):
  match q:
    case True{}:
      %K.some.inj(Val, Val{True{}, 0}, v, h) : Yields(Me.At(U32, L.Puts(us, vs), i, 0), _, Gr.U(k))
      %Equal.sym(U32, U32.add(Gr.U(k), 0), Gr.U(k), Gr.zero(Gr.U(k))) : {Me.At(U32, L.Puts(us, vs), i, 0) == Some{_} : Maybe<&2, U32>}
      %Equal.sym(U32, i, G.Rel(), No.eq.of(i, G.Rel(), e)) : {Me.At(U32, L.Puts(us, vs), _, 0) == Some{Gr.U(k)} : Maybe<&2, U32>}
      Equal.trans(Maybe<&2, U32>, Me.At(U32, L.Puts(us, vs), G.Rel(), 0), L.Look(us, vs, G.Rel()), Some{Gr.U(k)}, L.look(us, vs, G.Rel(), r, g), hr)
    case False{}:
      Equal.trans(Maybe<&2, U32>, Me.At(U32, L.Puts(us, vs), i, 0), L.Look(us, vs, i), Some{Real(Gr.U(k), v)}, L.look(us, vs, i, r, g), var(us, vs, fs, i, Real(Gr.U(k), v), ha, near.inj(Var(us, fs, i), Gr.U(k), v, h)))

def Bound(+a: Maybe<&2, U32>, +b: Maybe<&2, U32>, +bs: Mm.Buffers) -> Maybe<&2, U32>:
  Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, a, +x => Maybe.bind(&2, U32, U32, b, y => Some{U32.add(x, y)})), j => Me.Read(bs, 0, j))

def Addr.val(v: Val, +s: U32, +k: U32) -> U32:
  match v:
    case Val{f, +i}:
      Addr(f, s, k, i)

# the place in the slice
def place(v: Val, +s: U32, +k: U32) -> {U32.add(s, Real(k, v)) == Addr.val(v, s, k) : U32}:
  match v:
    case Val{True{}, _}:
      {==}
    case Val{False{}, _}:
      {==}

def found(v: Val, +ps: Cells(), +x: U32, +s: U32, +k: U32, +bs: Mm.Buffers, a: All(ps, s, k, bs), h: {Found(ps, v) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(bs, 0, Addr.val(v, s, k)) == Some{x} : Maybe<&2, U32>}:
  match v:
    case Val{+f, +i}:
      K.p2.fst({Me.Read(bs, 0, Addr(f, s, k, i)) == Some{x} : Maybe<&2, U32>}, {U32.is_lt(i, 128) == True{} : Bool}, find(ps, f, i, x, s, k, bs, a, h))

def Read.split(+m: Maybe<&2, Val>, +ps: Cells(), +v: Val) -> Type:
  Sigma<Val, w => {m == Some{w} : Maybe<&2, Val>} & {Near(Found(ps, w)) == Some{v} : Maybe<&2, Val>}>

def read.one(+i: Sh.Exp, +n: U32, +us: L.Sets(), +vs: Xs(), +fs: L.Sets(), +ps: Cells(), +bs: Mm.Buffers, +s: U32, +k: Nat, +v: Val, +ba: {Me.At(U32, L.Puts(us, vs), G.Base(), 0) == Some{s} : Maybe<&2, U32>}, +al: All(ps, s, Gr.U(k), bs), sp: Read.split(Sx(i, us, fs, ps), ps, v),
    next: @+w: Val -> {Sx(i, us, fs, ps) == Some{w} : Maybe<&2, Val>} -> Yields(Num(i, n, us, vs, bs), w, Gr.U(k))) -> {Bound(Me.At(U32, L.Puts(us, vs), G.Base(), 0), Num(i, n, us, vs, bs), bs) == Some{Real(Gr.U(k), v)} : Maybe<&2, U32>}:
  match sp:
    case (+w, (a, f)):
      +kk = Gr.U(k)
      %Equal.sym(Maybe<&2, U32>, Me.At(U32, L.Puts(us, vs), G.Base(), 0), Some{s}, ba) : {Bound(_, Num(i, n, us, vs, bs), bs) == Some{Real(kk, v)} : Maybe<&2, U32>}
      %Equal.sym(Maybe<&2, U32>, Num(i, n, us, vs, bs), Some{Real(kk, w)}, next(w)(a)) : {Bound(Some{s}, _, bs) == Some{Real(kk, v)} : Maybe<&2, U32>}
      %Equal.sym(U32, U32.add(s, Real(kk, w)), Addr.val(w, s, kk), place(w, s, kk)) : {Me.Read(bs, 0, _) == Some{Real(kk, v)} : Maybe<&2, U32>}
      found(w, ps, Real(kk, v), s, kk, bs, al, near.inj(Found(ps, w), kk, v, f))

def read.if(q: Bool, +b: U32, +i: Sh.Exp, +n: U32, +us: L.Sets(), +vs: Xs(), +fs: L.Sets(), +ps: Cells(), +bs: Mm.Buffers, +s: U32, +k: Nat, +v: Val, +e: {U32.is_eq(b, 0) == q : Bool}, +ba: {Me.At(U32, L.Puts(us, vs), G.Base(), 0) == Some{s} : Maybe<&2, U32>}, +al: All(ps, s, Gr.U(k), bs),
    h: {Bool.pick(Maybe<&2, Val>, q, Maybe.bind(&2, Val, Val, Sx(i, us, fs, ps), w => Near(Found(ps, w))), None{}) == Some{v} : Maybe<&2, Val>}, next: @+w: Val -> {Sx(i, us, fs, ps) == Some{w} : Maybe<&2, Val>} -> Yields(Num(i, n, us, vs, bs), w, Gr.U(k))) -> Yields(Num(Sh.Exp.at{b, i}, n, us, vs, bs), v, Gr.U(k)):
  match q:
    case True{}:
      %Equal.sym(U32, b, 0, No.eq.of(b, 0, e)) : Yields(Num(Sh.Exp.at{_, i}, n, us, vs, bs), v, Gr.U(k))
      read.one(i, n, us, vs, fs, ps, bs, s, k, v, ba, al, Ro.bind.split(Val, Val, Sx(i, us, fs, ps), w => Near(Found(ps, w)), v, h), next)
    case False{}:
      K.none.some(Val, Yields(Num(Sh.Exp.at{b, i}, n, us, vs, bs), v, Gr.U(k)), v, h)

def Two.split(+m: Maybe<&2, Val>, +o: Sh.Bin, +a: Val, +v: Val) -> Type:
  Sigma<Val, b => {m == Some{b} : Maybe<&2, Val>} & {Op(o, a, b) == Some{v} : Maybe<&2, Val>}>

def Two(+o: Sh.Bin, +a: Maybe<&2, U32>, +b: Maybe<&2, U32>) -> Maybe<&2, U32>:
  Maybe.bind(&2, U32, U32, a, +x => Maybe.bind(&2, U32, U32, b, y => Me.Bin.eval(o, x, y)))

def two.right(+o: Sh.Bin, +a: Val, +m: Maybe<&2, U32>, +mb: Maybe<&2, U32>, +sb: Maybe<&2, Val>, +k: U32, +v: Val, ha: Yields(m, a, k), t: Two.split(sb, o, a, v), next: @+b: Val -> {sb == Some{b} : Maybe<&2, Val>} -> Yields(mb, b, k)) -> Yields(Two(o, m, mb), v, k):
  match t:
    case (+b, (e, f)):
      %Equal.sym(Maybe<&2, U32>, m, Some{Real(k, a)}, ha) : Yields(Two(o, _, mb), v, k)
      %Equal.sym(Maybe<&2, U32>, mb, Some{Real(k, b)}, next(b)(e)) : Yields(Two(o, Some{Real(k, a)}, _), v, k)
      op(o, a, b, k, v, f)

def two.left(+o: Sh.Bin, +m: Maybe<&2, U32>, +mb: Maybe<&2, U32>, +sa: Maybe<&2, Val>, +sb: Maybe<&2, Val>, +k: U32, +v: Val, t: Sigma<Val, a => {sa == Some{a} : Maybe<&2, Val>} & {Maybe.bind(&2, Val, Val, sb, b => Op(o, a, b)) == Some{v} : Maybe<&2, Val>}>,
    one: @+a: Val -> {sa == Some{a} : Maybe<&2, Val>} -> Yields(m, a, k), next: @+b: Val -> {sb == Some{b} : Maybe<&2, Val>} -> Yields(mb, b, k)) -> Yields(Two(o, m, mb), v, k):
  match t:
    case (+a, (e, f)):
      two.right(o, a, m, mb, sb, k, v, one(a)(e), Ro.bind.split(Val, Val, sb, b => Op(o, a, b), v, f), next)

def ones.of(+m: Maybe<&2, U32>, +sm: Maybe<&2, U32>, +k: U32, +v: Val, t: Sigma<U32, a => {sm == Some{a} : Maybe<&2, U32>} & {Some{Val{False{}, Me.Ones(a)}} == Some{v} : Maybe<&2, Val>}>, one: @+a: U32 -> {sm == Some{a} : Maybe<&2, U32>} -> {m == Some{a} : Maybe<&2, U32>}) -> Yields(Maybe.bind(&2, U32, U32, m, a => Some{Me.Ones(a)}), v, k):
  match t:
    case (+a, (e, f)):
      %Equal.sym(Maybe<&2, U32>, m, Some{a}, one(a)(e)) : Yields(Maybe.bind(&2, U32, U32, _, a => Some{Me.Ones(a)}), v, k)
      %K.some.inj(Val, Val{False{}, Me.Ones(a)}, v, f) : Yields(Some{Me.Ones(a)}, _, k)
      {==}

def Three(+a: Maybe<&2, U32>, +b: Maybe<&2, U32>, +c: Maybe<&2, U32>) -> Maybe<&2, U32>:
  Maybe.bind(&2, U32, U32, a, +x => Maybe.bind(&2, U32, U32, b, +y => Maybe.bind(&2, U32, U32, c, z => Some{Me.Pick(x, y, z)})))

def Pick.c(+sc: Maybe<&2, U32>, +x: U32, +y: U32) -> Maybe<&2, Val>:
  Maybe.bind(&2, U32, Val, sc, z => Some{Val{False{}, Me.Pick(x, y, z)}})

def Pick.b(+sb: Maybe<&2, U32>, +sc: Maybe<&2, U32>, +x: U32) -> Maybe<&2, Val>:
  Maybe.bind(&2, U32, Val, sb, +y => Pick.c(sc, x, y))

def pick.c(+mc: Maybe<&2, U32>, +sc: Maybe<&2, U32>, +x: U32, +y: U32, +k: U32, +v: Val, t: Sigma<U32, z => {sc == Some{z} : Maybe<&2, U32>} & {Some{Val{False{}, Me.Pick(x, y, z)}} == Some{v} : Maybe<&2, Val>}>, lc: @+a: U32 -> {sc == Some{a} : Maybe<&2, U32>} -> {mc == Some{a} : Maybe<&2, U32>}) -> Yields(Three(Some{x}, Some{y}, mc), v, k):
  match t:
    case (+z, (e, f)):
      %Equal.sym(Maybe<&2, U32>, mc, Some{z}, lc(z)(e)) : Yields(Three(Some{x}, Some{y}, _), v, k)
      %K.some.inj(Val, Val{False{}, Me.Pick(x, y, z)}, v, f) : Yields(Some{Me.Pick(x, y, z)}, _, k)
      {==}

def pick.b(+mb: Maybe<&2, U32>, +mc: Maybe<&2, U32>, +sb: Maybe<&2, U32>, +sc: Maybe<&2, U32>, +x: U32, +k: U32, +v: Val, t: Sigma<U32, y => {sb == Some{y} : Maybe<&2, U32>} & {Pick.c(sc, x, y) == Some{v} : Maybe<&2, Val>}>,
    lb: @+a: U32 -> {sb == Some{a} : Maybe<&2, U32>} -> {mb == Some{a} : Maybe<&2, U32>}, lc: @+a: U32 -> {sc == Some{a} : Maybe<&2, U32>} -> {mc == Some{a} : Maybe<&2, U32>}) -> Yields(Three(Some{x}, mb, mc), v, k):
  match t:
    case (+y, (e, f)):
      %Equal.sym(Maybe<&2, U32>, mb, Some{y}, lb(y)(e)) : Yields(Three(Some{x}, _, mc), v, k)
      pick.c(mc, sc, x, y, k, v, Ro.bind.split(U32, Val, sc, z => Some{Val{False{}, Me.Pick(x, y, z)}}, v, f), lc)

def pick.a(+ma: Maybe<&2, U32>, +mb: Maybe<&2, U32>, +mc: Maybe<&2, U32>, +sa: Maybe<&2, U32>, +sb: Maybe<&2, U32>, +sc: Maybe<&2, U32>, +k: U32, +v: Val, t: Sigma<U32, x => {sa == Some{x} : Maybe<&2, U32>} & {Pick.b(sb, sc, x) == Some{v} : Maybe<&2, Val>}>,
    la: @+a: U32 -> {sa == Some{a} : Maybe<&2, U32>} -> {ma == Some{a} : Maybe<&2, U32>}, lb: @+a: U32 -> {sb == Some{a} : Maybe<&2, U32>} -> {mb == Some{a} : Maybe<&2, U32>}, lc: @+a: U32 -> {sc == Some{a} : Maybe<&2, U32>} -> {mc == Some{a} : Maybe<&2, U32>}) -> Yields(Three(ma, mb, mc), v, k):
  match t:
    case (+x, (e, f)):
      %Equal.sym(Maybe<&2, U32>, ma, Some{x}, la(x)(e)) : Yields(Three(_, mb, mc), v, k)
      pick.b(mb, mc, sb, sc, x, k, v, Ro.bind.split(U32, Val, sb, +y => Pick.c(sc, x, y), v, f), lb, lc)

# AN EXPRESSION has the value that Sx finds
def ex(e: Sh.Exp, +n: U32, +us: L.Sets(), +vs: Xs(), +fs: L.Sets(), +ps: Cells(), +bs: Mm.Buffers, +s: U32, +k: Nat, +v: Val, +r: L.Room(vs), +g: L.Yes(L.Sets.ok(us)), +ha: L.Has.all(fs, vs), +hr: {L.Look(us, vs, G.Rel()) == Some{Gr.U(k)} : Maybe<&2, U32>}, +ba: {Me.At(U32, L.Puts(us, vs), G.Base(), 0) == Some{s} : Maybe<&2, U32>}, +al: All(ps, s, Gr.U(k), bs),
    h: {Sx(e, us, fs, ps) == Some{v} : Maybe<&2, Val>}) -> Yields(Num(e, n, us, vs, bs), v, Gr.U(k)):
  match e:
    case Sh.Exp.k{+x}:
      %K.some.inj(Val, Val{False{}, x}, v, h) : Yields(Some{x}, _, Gr.U(k))
      {==}
    case Sh.Exp.var{+i}:
      var.if(U32.is_eq(i, G.Rel()), i, n, us, vs, fs, bs, s, k, v, {==}, r, g, ha, hr, h)
    case Sh.Exp.at{+b, +i}:
      read.if(U32.is_eq(b, 0), b, i, n, us, vs, fs, ps, bs, s, k, v, {==}, ba, al, h, +w => a => ex(i, n, us, vs, fs, ps, bs, s, k, w, r, g, ha, hr, ba, al, a))
    case Sh.Exp.op{+o, +x, +y}:
      two.left(o, Num(x, n, us, vs, bs), Num(y, n, us, vs, bs), Sx(x, us, fs, ps), Sx(y, us, fs, ps), Gr.U(k), v, Ro.bind.split(Val, Val, Sx(x, us, fs, ps), +a => Maybe.bind(&2, Val, Val, Sx(y, us, fs, ps), b => Op(o, a, b)), v, h),
        +w => a => ex(x, n, us, vs, fs, ps, bs, s, k, w, r, g, ha, hr, ba, al, a), +w => a => ex(y, n, us, vs, fs, ps, bs, s, k, w, r, g, ha, hr, ba, al, a))
    case Sh.Exp.ones{+x}:
      ones.of(Num(x, n, us, vs, bs), Sn(x, us, fs, ps), Gr.U(k), v, Ro.bind.split(U32, Val, Sn(x, us, fs, ps), a => Some{Val{False{}, Me.Ones(a)}}, v, h),
        +a => q => as.num(x, n, us, vs, fs, ps, bs, Gr.U(k), a, sn.split(x, us, vs, fs, ps, a, q), +w => b => ex(x, n, us, vs, fs, ps, bs, s, k, w, r, g, ha, hr, ba, al, b)))
    case Sh.Exp.pick{+c, +x, +y}:
      pick.a(Num(c, n, us, vs, bs), Num(x, n, us, vs, bs), Num(y, n, us, vs, bs), Sn(c, us, fs, ps), Sn(x, us, fs, ps), Sn(y, us, fs, ps), Gr.U(k), v, Ro.bind.split(U32, Val, Sn(c, us, fs, ps), +a => Pick.b(Sn(x, us, fs, ps), Sn(y, us, fs, ps), a), v, h),
        +a => q => as.num(c, n, us, vs, fs, ps, bs, Gr.U(k), a, sn.split(c, us, vs, fs, ps, a, q), +w => b => ex(c, n, us, vs, fs, ps, bs, s, k, w, r, g, ha, hr, ba, al, b)),
        +a => q => as.num(x, n, us, vs, fs, ps, bs, Gr.U(k), a, sn.split(x, us, vs, fs, ps, a, q), +w => b => ex(x, n, us, vs, fs, ps, bs, s, k, w, r, g, ha, hr, ba, al, b)),
        +a => q => as.num(y, n, us, vs, fs, ps, bs, Gr.U(k), a, sn.split(y, us, vs, fs, ps, a, q), +w => b => ex(y, n, us, vs, fs, ps, bs, s, k, w, r, g, ha, hr, ba, al, b)))
    case Sh.Exp.lane{}:
      K.none.some(Val, Yields(Num(Sh.Exp.lane{}, n, us, vs, bs), v, Gr.U(k)), v, h)
