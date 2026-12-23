# the interpreter on a script that comes with the input: its first 14 bytes
import Base
import ../shared.bend as B
import ./shared.bend as I

def main(p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  B.u32_bytes(I.Script.run(14n, p, Nil{}, Nil{}))
