import Base
import ../Wasm/shared/shared/num/float.bend as Fl

# The arithmetic of F32
# =====================
#
# On the 32 bits of a float, by the functions that define the instructions of WebAssembly (23n and 8n: how many bits of a
# binary32 are its fraction and its exponent). Rounding is to nearest, ties to even, and each NaN that an operation gives
# is 0x7fc00000 (README 5.3). A program has these functions in place of the operations of Base (../Front/Host/float.bend).

def Float32.bits(x: U32) -> Word(32n):
  match x:
    case U32{w}:
      w

def Float32.nan() -> Word(32n):
  Float32.bits(2143289344)

def Float32.canon.if(w: Word(32n), is_number: Bool) -> Word(32n):
  match is_number:
    case True{}:
      w
    case False{}:
      Float32.nan()

# w, or the one NaN for any NaN: without its sign, one is past the infinity 0x7f800000
def Float32.canon(+w: Word(32n)) -> Word(32n):
  Float32.canon.if(w, U32.is_lt(U32.and(U32{w}, 2147483647), 2139095041))

def Float32.out(r: Fl.Float.Out<32n>) -> Word(32n):
  match r:
    case Fl.Float.Out.val{w}:
      Float32.canon(w)
    case Fl.Float.Out.nan{_}:
      Float32.nan()

def Float32.add(x: Word(32n), y: Word(32n)) -> Word(32n):
  Float32.out(Fl.Float.add(23n, 8n, x, y))

def Float32.sub(x: Word(32n), y: Word(32n)) -> Word(32n):
  Float32.out(Fl.Float.sub(23n, 8n, x, y))

def Float32.mul(x: Word(32n), y: Word(32n)) -> Word(32n):
  Float32.out(Fl.Float.mul(23n, 8n, x, y))

def Float32.div(x: Word(32n), y: Word(32n)) -> Word(32n):
  Float32.out(Fl.Float.div(23n, 8n, x, y))

def Float32.sqrt(x: Word(32n)) -> Word(32n):
  Float32.out(Fl.Float.sqrt(23n, 8n, x))

def Float32.floor(x: Word(32n)) -> Word(32n):
  Float32.out(Fl.Float.integral(Fl.Float.Dir.floor{}, 23n, 8n, x))

def Float32.ceil(x: Word(32n)) -> Word(32n):
  Float32.out(Fl.Float.integral(Fl.Float.Dir.ceil{}, 23n, 8n, x))

def Float32.trunc(x: Word(32n)) -> Word(32n):
  Float32.out(Fl.Float.integral(Fl.Float.Dir.trunc{}, 23n, 8n, x))

# the float nearest to the number x
def Float32.convert(x: Word(32n)) -> Word(32n):
  Fl.Float.convert_u(23n, 8n, 32n, x)

# an operation that is one instruction of WebAssembly
type Flo is Data:
  Flo.add{}
  Flo.sub{}
  Flo.mul{}
  Flo.div{}
  Flo.sqrt{}
  Flo.floor{}
  Flo.ceil{}
  Flo.trunc{}
  Flo.convert{}

# x and y: the operands; y is any when the operation has one
def Flo.run(o: Flo, x: Word(32n), y: Word(32n)) -> Word(32n):
  match o:
    case Flo.add{}:
      Float32.add(x, y)
    case Flo.sub{}:
      Float32.sub(x, y)
    case Flo.mul{}:
      Float32.mul(x, y)
    case Flo.div{}:
      Float32.div(x, y)
    case Flo.sqrt{}:
      Float32.sqrt(x)
    case Flo.floor{}:
      Float32.floor(x)
    case Flo.ceil{}:
      Float32.ceil(x)
    case Flo.trunc{}:
      Float32.trunc(x)
    case Flo.convert{}:
      Float32.convert(x)

def Flo.is_two(o: Flo) -> Bool:
  match o:
    case Flo.add{}:
      True{}
    case Flo.sub{}:
      True{}
    case Flo.mul{}:
      True{}
    case Flo.div{}:
      True{}
    case _:
      False{}
