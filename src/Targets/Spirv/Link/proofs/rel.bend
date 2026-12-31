import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../shared/place.bend as Pl
import ../../../shared/label.bend as Lb
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ../../../../Shared/proofs/nums.bend as Nu

# A word of Native in the machine
# ===============================
#
# Is(n, w, lo, hi) says that the halves lo and hi are the word w, in a program with the numbers n: they
# are what the linker writes for the constant w. Of bytes of the host (raw) only the first ones are known.

def Bs() -> Data:
  List<&2, Word(8n)>

# What the headers of the frames of a function say: whether a frame of it is a fork, and whether the call beside goes on under a frame of it
type Mark is Data:
  Mark{f: Nt.Fn, fork: Bool, beside: Bool}

def Marks() -> Data:
  List<&2, Mark>

# the places of the functions, the numbers of the labels, and the marks of the forks
type Nums is Data:
  Nums{ps: Pl.Places, ls: Lb.Labels, ms: Marks()}

def Number(n: Nums, w: Cd.Word32) -> U32:
  match n:
    case Nums{ps, ls, _}:
      Lk.Word32.number(w, ps, ls)

# the halves of the constant w
def Lo(n: Nums, r: Cd.Ref) -> U32:
  match r:
    case Cd.Ref.const{l, _}:
      Number(n, l)
    case _:
      0

def Hi(n: Nums, r: Cd.Ref) -> U32:
  match r:
    case Cd.Ref.const{_, h}:
      Number(n, h)
    case _:
      0

# What a word asks of the program
# -------------------------------

# the label k has a number, above the kinds that are fixed and below those of arrays
def Label.at(n: Nums, +k: Bs(), +x: U32) -> Data:
  match n:
    case Nums{_, ls, _}:
      K.P2({Lk.Label.of(k, ls) == x : U32}, K.P2({U32.is_lt(63, x) == True{} : Bool}, {U32.is_lt(x, 16777216) == True{} : Bool}))

def Label(+n: Nums, +k: Bs()) -> Data:
  Sigma<&2, &2, U32, x => Label.at(n, k, x)>

# the function f has a place
def Place.at(n: Nums, +f: Nt.Fn, +x: U32) -> Data:
  match n:
    case Nums{ps, _, _}:
      {Pl.Places.get(ps, Lk.Fn.key(f), 5) == Some{x} : Maybe<&2, U32>}

def Place(+n: Nums, +f: Nt.Fn) -> Data:
  Sigma<&2, &2, U32, x => Place.at(n, f, x)>

# a run has cells of the kind t: with labels of the program, and few fields
def Held(+n: Nums, t: Nt.Cell) -> Data:
  match t:
    case Nt.Cell.ctor{+k, +m}:
      K.P2(Label(n, k), K.P2({Nat.is_lt(0n, m) == True{} : Bool}, {Nat.is_lt(m, Nu.n16()) == True{} : Bool}))
    case _:
      Unit

def Sound(+n: Nums, w: Nt.Wd) -> Data:
  match w:
    case Nt.Wd.ptr{t, _, _, _}:
      Held(n, t)
    case Nt.Wd.ctor{+k}:
      Label(n, k)
    case Nt.Wd.odd{+k}:
      Label(n, k)
    case Nt.Wd.lab{+k}:
      Label(n, k)
    case Nt.Wd.hdr{+m, _}:
      {N.fits(Nu.n18(), m) == True{} : Bool}
    # bytes of the host are not a word that a code makes, and neither is the memory of arrays
    case Nt.Wd.raw{_}:
      Empty
    case Nt.Wd.flat{_, _}:
      Empty
    case _:
      Unit

# w has its word: 64 bits can hold it
def Ok(+n: Nums, +w: Nt.Wd) -> Data:
  K.P2({Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, Sound(n, w))

# The relation
# ------------

# the four bytes of x, the lowest one first, and then r
def Four(x: U32, r: Bs()) -> Bs():
  match x:
    case U32{+w}:
      +l = Sd.Word.low(Nu.n16(), Nu.n16(), w)
      +h = Sd.Word.high(Nu.n16(), Nu.n16(), w)
      Con{Sd.Word.low(8n, 8n, l), Con{Sd.Word.high(8n, 8n, l), Con{Sd.Word.low(8n, 8n, h), Con{Sd.Word.high(8n, 8n, h), r}}}}

# ys starts with xs
def Starts(xs: Bs(), ys: Bs()) -> Data:
  match xs ys:
    case Nil{} _:
      Unit
    case Con{+x, xr} Con{+y, yr}:
      K.P2({x == y : Word(8n)}, Starts(xr, yr))
    case Con{_, _} Nil{}:
      Empty

def Whole(+n: Nums, +w: Nt.Wd, +lo: U32, +hi: U32) -> Data:
  K.P2(Ok(n, w), K.P2({lo == Lo(n, Cd.Wd.ref(w)) : U32}, {hi == Hi(n, Cd.Wd.ref(w)) : U32}))

def whole.lo(+n: Nums, +w: Nt.Wd, +lo: U32, +hi: U32, r: Whole(n, w, lo, hi)) -> {lo == Lo(n, Cd.Wd.ref(w)) : U32}:
  (_, (el, _)) = r
  el

def whole.hi(+n: Nums, +w: Nt.Wd, +lo: U32, +hi: U32, r: Whole(n, w, lo, hi)) -> {hi == Hi(n, Cd.Wd.ref(w)) : U32}:
  (_, (_, eh)) = r
  eh

def Is(+n: Nums, w: Nt.Wd, +lo: U32, +hi: U32) -> Data:
  match w:
    case Nt.Wd.raw{bs}:
      Starts(bs, Four(lo, Four(hi, Nil{})))
    case Nt.Wd.flat{_, _}:
      Unit
    case +w0:
      Whole(n, w0, lo, hi)
