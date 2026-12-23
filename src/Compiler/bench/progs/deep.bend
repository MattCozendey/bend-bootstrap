# a recursion that does its work after its own call returns: each byte keeps a frame
import Base

def put(x: Word(8n), r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match r:
    case Nil{}:
      Con{x, Nil{}}
    case Con{y, rest}:
      Con{y, Con{x, rest}}

def rotate(xs: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      put(x, rotate(rest))

def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  rotate(i)
