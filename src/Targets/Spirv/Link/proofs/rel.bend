import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../shared/place.bend as Pl
import ../../../shared/label.bend as Lb
import ../../Machine/impl.bend as Ma
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ../../../shared/word.bend as Wo
import ../../Build/group.bend as Bg
import ../../../../Shared/proofs/nums.bend as Nu

# A word of Native in the machine
# ===============================
#
# Is(n, w, lo, hi) says that the halves lo and hi are the word w, in a program with the numbers n: they
# are what the linker writes for the constant w. Of bytes of the host (raw) only the first ones are known.

def Bs() -> Data:
  List<&2, Word(8n)>

# What the headers of the frames say: a header of f that the body of the function c writes has these two flags, for a fork and for a frame that the call beside goes on under.
# Mark.at says which body runs now: it is the first element, when there is one. Mark.lane says that a lane among others reads the words: it asks the host for no pages, and control has no counts of them
type Mark is Data:
  Mark{c: Nt.Fn, f: Nt.Fn, fork: Bool, beside: Bool}
  Mark.at{c: Nt.Fn}
  Mark.lane{}

def Marks() -> Data:
  List<&2, Mark>

# the places of the functions, the numbers of the labels, and the marks of the forks
type Nums is Data:
  Nums{ps: Pl.Places, ls: Lb.Labels, ms: Marks()}

def Number(n: Nums, w: Cd.Word32) -> U32:
  match n:
    case Nums{ps, ls, _}:
      Lk.Word32.number(w, ps, ls)

def Nums.marks(n: Nums) -> Marks():
  match n:
    case Nums{_, _, ms}:
      ms

# a program has a host, but for that of a lane among others
def Marks.has_host(ms: Marks()) -> Bool:
  match ms:
    case Nil{}:
      True{}
    case Con{Mark.lane{}, _}:
      False{}
    case Con{_, rest}:
      Marks.has_host(rest)

def Nums.has_host(n: Nums) -> Bool:
  Marks.has_host(Nums.marks(n))

def Bits(a: Bool, b: Bool) -> U32:
  U32.or(Bg.Flag.of(a, 1), Bg.Flag.of(b, 2))

# the flags of a header of f from the body of c. A body that has no mark for f has the flags of another mark of f, so that no header lacks the flags
# that the program gives; o: none, when f has no mark
def Marks.find(ms: Marks(), +c: Nt.Fn, +f: Nt.Fn, +o: U32) -> U32:
  match ms:
    case Nil{}:
      o
    case Con{Mark.at{_}, rest}:
      Marks.find(rest, c, f, o)
    case Con{Mark.lane{}, rest}:
      Marks.find(rest, c, f, o)
    case Con{Mark{d, +g, +a, +b}, rest}:
      Bool.pick(U32, Bool.and(Nt.Fn.is_eq(d, c), Nt.Fn.is_eq(g, f)), Bits(a, b), Marks.find(rest, c, f, Bool.pick(U32, Nt.Fn.is_eq(g, f), Bits(a, b), o)))

def Marks.bits(ms: Marks(), +c: Nt.Fn, +f: Nt.Fn) -> U32:
  Marks.find(ms, c, f, Bits(False{}, False{}))

def Marks.here(ms: Marks()) -> Nt.Fn:
  match ms:
    case Con{Mark.at{c}, _}:
      c
    case _:
      Nt.Fn.rt{0n}

# the high half x of a constant whose low half is the function f, in the body of c: that of a header has flags
def Flagged.word(+n: Nums, +c: Nt.Fn, +f: Nt.Fn, +x: U32) -> Cd.Word32:
  Cd.Word32.k{Bool.pick(U32, Bg.High.is_frame(x), U32.or(x, Marks.bits(Nums.marks(n), c, f)), x)}

def Flagged(+n: Nums, +c: Nt.Fn, +f: Nt.Fn, +x: U32) -> U32:
  Number(n, Flagged.word(n, c, f, x))

def Hi.fn(+n: Nums, +f: Nt.Fn, h: Cd.Word32) -> Cd.Word32:
  match h:
    case Cd.Word32.k{+x}:
      Flagged.word(n, Marks.here(Nums.marks(n)), f, x)
    case Cd.Word32.label{k}:
      Cd.Word32.label{k}
    case Cd.Word32.high{k, u}:
      Cd.Word32.high{k, u}
    case Cd.Word32.fn{g}:
      Cd.Word32.fn{g}

# the high half of the constant l, h in the body that runs
def Hi.word(+n: Nums, l: Cd.Word32, +h: Cd.Word32) -> Cd.Word32:
  match l:
    case Cd.Word32.fn{+f}:
      Hi.fn(n, f, h)
    case Cd.Word32.k{_}:
      h
    case Cd.Word32.label{_}:
      h
    case Cd.Word32.high{_, _}:
      h

def Hi.of(+n: Nums, l: Cd.Word32, +h: Cd.Word32) -> U32:
  Number(n, Hi.word(n, l, h))

# the words of the constant r in the body that runs, and then tl
def Pool(+n: Nums, r: Cd.Ref, tl: List<&2, Cd.Word32>) -> List<&2, Cd.Word32>:
  match r:
    case Cd.Ref.const{+l, +h}:
      Con{l, Con{Hi.word(n, l, h), tl}}
    case Cd.Ref.local{_}:
      tl
    case Cd.Ref.cell{_, _}:
      tl
    case Cd.Ref.reg{_}:
      tl
    case Cd.Ref.any{}:
      tl

# the words ws, two for each constant and four for each instruction, in the body that runs. No instruction starts with a function
def Words.here(+n: Nums, ws: List<&2, Cd.Word32>) -> List<&2, Cd.Word32>:
  match ws:
    case Con{+l, Con{+h, rest}}:
      Con{l, Con{Hi.word(n, l, h), Words.here(n, rest)}}
    case Con{w, Nil{}}:
      Con{w, Nil{}}
    case Nil{}:
      Nil{}

# those of a body: how many values it has, and then its code
def Body.here(+n: Nums, ws: List<&2, Cd.Word32>) -> List<&2, Cd.Word32>:
  match ws:
    case Con{w, rest}:
      Con{w, Words.here(n, rest)}
    case Nil{}:
      Nil{}

# whether the jumps have marks: the program has marks, and the body of a def runs. The runtime and the start come to the program without them
def Marks.on(ms: Marks()) -> Bool:
  match ms:
    case Con{Mark.at{Nt.Fn.def{_, _, _}}, _}:
      True{}
    case _:
      False{}

# the instructions as such a program has them: a jump to a function of a def has a mark too
def Op.here(+n: Nums, o: Ma.Op, d: Cd.Word32) -> Ma.Op:
  Bg.Op.to(o, d, Marks.on(Nums.marks(n)))

def Instrs.here(+n: Nums, xs: List<&2, Cd.Instr>) -> List<&2, Cd.Instr>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{Cd.Instr{o, x, y, e, +d}, rest}:
      Con{Cd.Instr{Op.here(n, o, d), x, y, e, d}, Instrs.here(n, rest)}

def Out.here(+n: Nums, o: Cd.Out) -> Cd.Out:
  match o:
    case Cd.Out{c, top, xs}:
      Cd.Out{c, top, Instrs.here(n, xs)}

# the body of f runs
def Marks.at(ms: Marks(), f: Nt.Fn) -> Marks():
  match ms:
    case Con{Mark.at{_}, rest}:
      Con{Mark.at{f}, rest}
    case vs:
      vs

def host.at(ms: Marks(), +f: Nt.Fn) -> {Marks.has_host(ms) == Marks.has_host(Marks.at(ms, f)) : Bool}:
  match ms:
    case Nil{}:
      {==}
    case Con{Mark.at{_}, _}:
      {==}
    case Con{Mark.lane{}, _}:
      {==}
    case Con{Mark{_, _, _, _}, _}:
      {==}

def Nums.at(n: Nums, f: Nt.Fn) -> Nums:
  match n:
    case Nums{ps, ls, ms}:
      Nums{ps, ls, Marks.at(ms, f)}

# the halves of the constant w
def Lo(n: Nums, r: Cd.Ref) -> U32:
  match r:
    case Cd.Ref.const{l, _}:
      Number(n, l)
    case _:
      0

def Hi(+n: Nums, r: Cd.Ref) -> U32:
  match r:
    case Cd.Ref.const{l, h}:
      Hi.of(n, l, h)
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

# some body has written the header
def Header(+n: Nums, +m: Nat, +f: Nt.Fn, +lo: U32, +hi: U32) -> Data:
  Sigma<&2, &2, Nt.Fn, c => K.P2(Ok(n, Nt.Wd.hdr{m, f}), K.P2({lo == Number(n, Cd.Word32.fn{f}) : U32}, {hi == Flagged(n, c, f, Wo.High.hdr(m)) : U32}))>

# Is, of a word that a cell or a register has as one value
def Seen(+n: Nums, w: Nt.Wd, +lo: U32, +hi: U32) -> Data:
  match w:
    case Nt.Wd.hdr{+m, +f}:
      Header(n, m, f, lo, hi)
    case +w0:
      Whole(n, w0, lo, hi)

def Is(+n: Nums, w: Nt.Wd, +lo: U32, +hi: U32) -> Data:
  match w:
    case Nt.Wd.hdr{+m, +f}:
      Header(n, m, f, lo, hi)
    case Nt.Wd.raw{bs}:
      Starts(bs, Four(lo, Four(hi, Nil{})))
    case Nt.Wd.flat{_, _}:
      Unit
    case +w0:
      Whole(n, w0, lo, hi)
