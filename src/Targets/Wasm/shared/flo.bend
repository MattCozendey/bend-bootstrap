import Base
import ../../../Shared/f32.bend as F

# The code of an operation on floats
# ==================================
#
# It takes the low halves of one or two words on the stack as the bits of floats, and leaves the
# bits of the result as a word. WebAssembly lets an engine choose the bits of a NaN, so the code
# gives each NaN the bits 0x7fc00000 at once (Canon).

type Is is Data:
  # the instruction of the operation
  Is.op{o: F.Flo}
  # an i32 of a word, and the float of the same bits
  Is.wrap{}
  Is.from{}
  # the i32 of the same bits as a float, and its word
  Is.bits{}
  Is.wide{}
  # one local
  Is.set{}
  Is.tee{}
  Is.get{}
  Is.num{hi: U32, lo: U32}
  Is.and{}
  Is.less{}
  Is.pick{}

# the opcode
def Flo.byte(o: F.Flo) -> U32:
  match o:
    case F.Flo.add{}:
      146
    case F.Flo.sub{}:
      147
    case F.Flo.mul{}:
      148
    case F.Flo.div{}:
      149
    case F.Flo.sqrt{}:
      145
    case F.Flo.floor{}:
      142
    case F.Flo.ceil{}:
      141
    case F.Flo.trunc{}:
      143
    case F.Flo.convert{}:
      179

# the word of the float on the stack, or 0x7fc00000 for a NaN; and the same in the local
def Canon() -> List<&2, Is>:
  [Is.bits{}, Is.wide{}, Is.tee{}, Is.num{0, 2143289344}, Is.get{}, Is.num{0, 2147483647}, Is.and{}, Is.num{0, 2139095041}, Is.less{}, Is.pick{}, Is.tee{}]

def Flo.one(o: F.Flo) -> List<&2, Is>:
  Con{Is.wrap{}, Con{Is.from{}, Con{Is.op{o}, Canon()}}}

def Flo.two(o: F.Flo) -> List<&2, Is>:
  Con{Is.set{}, Con{Is.wrap{}, Con{Is.from{}, Con{Is.get{}, Flo.one(o)}}}}

def Flo.code(o: F.Flo) -> List<&2, Is>:
  match o:
    case F.Flo.add{}:
      Flo.two(F.Flo.add{})
    case F.Flo.sub{}:
      Flo.two(F.Flo.sub{})
    case F.Flo.mul{}:
      Flo.two(F.Flo.mul{})
    case F.Flo.div{}:
      Flo.two(F.Flo.div{})
    case F.Flo.sqrt{}:
      Flo.one(F.Flo.sqrt{})
    case F.Flo.floor{}:
      Flo.one(F.Flo.floor{})
    case F.Flo.ceil{}:
      Flo.one(F.Flo.ceil{})
    case F.Flo.trunc{}:
      Flo.one(F.Flo.trunc{})
    case F.Flo.convert{}:
      # it gives no NaN
      [Is.wrap{}, Is.op{F.Flo.convert{}}, Is.bits{}, Is.wide{}, Is.tee{}]
