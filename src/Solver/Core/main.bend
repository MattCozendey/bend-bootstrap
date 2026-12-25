# solver: one question, one answer
# ================================
#
# The program that Lean speaks of in found_def and found_book (../scripts/Lean): run_law.bend says what the bytes
# are, and proofs/main.bend proves it of main.

import Base
import ./run.bend as R

def main(+i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  R.Run.run(i)
