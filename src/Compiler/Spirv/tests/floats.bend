import Base
import ../../../Shared/shared.bend as Sd
import ../../../Shared/f32.bend as F
import ../Build/impl.bend as Bu

# The operations on floats as a program. The input is pairs of floats, 8 bytes each; of each pair it
# gives the 9 results, in the order of F.Flo. Those that take one float take the first
def Word.out(w: Word(32n), r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Bu.U32.bytes(U32{w}, r)

def Word.in(a: Word(8n), b: Word(8n), c: Word(8n), d: Word(8n)) -> Word(32n):
  Sd.Word.cat(8n, 24n, a, Sd.Word.cat(8n, 16n, b, Sd.Word.cat(8n, 8n, c, d)))

def Pair.out(+x: Word(32n), +y: Word(32n), r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Word.out(F.Float32.add(x, y), Word.out(F.Float32.sub(x, y), Word.out(F.Float32.mul(x, y), Word.out(F.Float32.div(x, y), Word.out(F.Float32.sqrt(x),
    Word.out(F.Float32.floor(x), Word.out(F.Float32.ceil(x), Word.out(F.Float32.trunc(x), Word.out(F.Float32.convert(x), r)))))))))

def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match i:
    case Con{a, Con{b, Con{c, Con{d, Con{e, Con{f, Con{g, Con{h, rest}}}}}}}}:
      Pair.out(Word.in(a, b, c, d), Word.in(e, f, g, h), main(rest))
    case _:
      Nil{}
