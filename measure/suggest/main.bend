# The suggest request as a program (src/Theory/suggest.bend): the request's bytes in, the offers' text or the
# book with the offered laws out
import Base
import ../../src/Theory/suggest.bend as Sg

def main(+p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Sg.Suggest.ask(p)
