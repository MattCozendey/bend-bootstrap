# the interpreter on the script of run.ts, which this program knows when it is
# compiled: it skips the script in its input
import Base
import ../shared.bend as B
import ./shared.bend as I

def Script() -> List<&2, I.Op>:
  [I.Op.arg{}, I.Op.push{31}, I.Op.mul{}, I.Op.push{7}, I.Op.add{}, I.Op.arg{}, I.Op.xor{}, I.Op.push{17}, I.Op.mul{}, I.Op.arg{}, I.Op.add{}, I.Op.push{99}, I.Op.xor{}, I.Op.arg{}]

def main(p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  B.u32_bytes(I.Data.run(List.drop(&2, Word(8n), p, 14n), Script(), 0))
