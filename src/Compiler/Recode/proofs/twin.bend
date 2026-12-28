# recode: two lists of blocks
# ===========================
#
# A turn of the new blocks goes as the turn of the old ones, in no more words, when each new block
# is the old one or has a code that Same.code takes.

import Base
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as Rc

def Bs() -> Data:
  List<&2, Fl.Block>

type Twin is Data:
  Twin{old: List<&2, Fl.Block>, new: List<&2, Fl.Block>}

def Raw(p: Twin) -> Bs():
  match p:
    case Twin{as, _}:
      as

def Mid(p: Twin) -> Bs():
  match p:
    case Twin{_, bs}:
      bs

# Same.code takes d in place of the code c of a block with n values
def Good(+c: Fl.Code, +d: Fl.Code, +n: Nat) -> Data:
  {Rc.Same.code(c, Rc.Mode.same{}, d, Rc.Levels.from(n, 0n), n, Nil{}) == True{} : Bool}

def Becomes(b: Fl.Block, +b2: Fl.Block) -> Data:
  match b:
    case Fl.Block{+f, +w, +n, +c}:
      Either<&2, &2, {Fl.Block{f, w, n, c} == b2 : Fl.Block}, Sigma<&2, &2, Fl.Code, +d => Sigma<&2, &2, Good(c, d, n), _ => {Fl.Block{f, w, n, d} == b2 : Fl.Block}>>>

def Pairs(a: Maybe<&2, Fl.Block>, b: Maybe<&2, Fl.Block>) -> Data:
  match a b:
    case None{} None{}:
      Unit
    case Some{+x} Some{+y}:
      Becomes(x, y)
    case _ _:
      Empty

def Each(as: Bs(), bs: Bs()) -> Data:
  match as bs:
    case Nil{} Nil{}:
      Unit
    case Con{+x, xs} Con{+y, ys}:
      K.P2(Becomes(x, y), Each(xs, ys))
    case _ _:
      Empty

# each block is the old one or a better one
def Ok(+p: Twin) -> Data:
  Each(Raw(p), Mid(p))

def becomes.at(x: Fl.Block, +y: Fl.Block, +f: Nt.Fn, h: Becomes(x, y)) -> {Fl.Block.is_at(x, f) == Fl.Block.is_at(y, f) : Bool}:
  match x:
    case Fl.Block{+f1, +w, +n, +c}:
      match h:
        case Inl{e}:
          Equal.cong(Fl.Block, Bool, b => Fl.Block.is_at(b, f), Fl.Block{f1, w, n, c}, y, e)
        case Inr{Tuple{+d, Tuple{_, e}}}:
          Equal.cong(Fl.Block, Bool, b => Fl.Block.is_at(b, f), Fl.Block{f1, w, n, d}, y, e)

def find.if(z: Bool, +x: Fl.Block, +y: Fl.Block, +r: Maybe<&2, Fl.Block>, +s: Maybe<&2, Fl.Block>, h: Becomes(x, y), k: Pairs(r, s)) -> Pairs(Fl.Block.find.if(z, x, u => r), Fl.Block.find.if(z, y, u => s)):
  match z:
    case True{}:
      h
    case False{}:
      k

def find(as: Bs(), bs: Bs(), +f: Nt.Fn, h: Each(as, bs)) -> Pairs(Fl.Block.find(as, f), Fl.Block.find(bs, f)):
  match as bs:
    case Nil{} Nil{}:
      Unit{}
    case Con{+x, +xs} Con{+y, +ys}:
      (+b, r) = h
      %becomes.at(x, y, f, b) : Pairs(Fl.Block.find.if(Fl.Block.is_at(x, f), x, u => Fl.Block.find(xs, f)), Fl.Block.find.if(_, y, u => Fl.Block.find(ys, f)))
      find.if(Fl.Block.is_at(x, f), x, y, Fl.Block.find(xs, f), Fl.Block.find(ys, f), b, find(xs, ys, f, r))
    case Nil{} Con{+y, +ys}:
      Empty.absurd(Pairs(Fl.Block.find(Nil{}, f), Fl.Block.find(Con{y, ys}, f)), h)
    case Con{+x, +xs} Nil{}:
      Empty.absurd(Pairs(Fl.Block.find(Con{x, xs}, f), Fl.Block.find(Nil{}, f)), h)
