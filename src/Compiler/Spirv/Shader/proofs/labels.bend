import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Spirv/shared/shared/syntax.bend as Sx
import ../../../../Spirv/shared/shared/tree.bend as Tr
import ../../../../Spirv/shared/shared/proofs/tree.bend as T
import ../../../../Spirv/shared/lane.bend as Ln
import ../../../../Spirv/shared/dispatch.bend as Ds
import ./facts.bend as F
import ./code.bend as C
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/numop.bend as Q

# Each block is at its label
# ==========================


def Blocks() -> Data:
  Tr.Tree<Sx.Block>

def With(b: Sx.Block, t: Blocks()) -> Blocks():
  match b:
    case Sx.Block{+l, _, _, _, _}:
      Tr.Tree.set(Sx.Block, t, l, b)

def Free(m: Maybe<&2, Sx.Block>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{_}:
      False{}

# whether each block has a label that none before it has
def Fresh(bs: List<&2, Sx.Block>, +t: Blocks()) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{+b, rest}:
      Free(Tr.Tree.get(Sx.Block, t, C.Label(b))) && Fresh(rest, With(b, t))

# a block that is there stays
def keep(bs: List<&2, Sx.Block>, +t: Blocks(), +k: U32, +x: Sx.Block, +h: {Tr.Tree.get(Sx.Block, t, k) == Some{x} : Maybe<&2, Sx.Block>}, +g: K.Yes(Fresh(bs, t))) ->
  {Tr.Tree.get(Sx.Block, Ds.Blocks.by_label(bs, t), k) == Some{x} : Maybe<&2, Sx.Block>}:
  match bs:
    case Nil{}:
      h
    case Con{Sx.Block{+l, +ps, +code, +m, +e}, +rest}:
      +b : Sx.Block = Sx.Block{l, ps, code, m, e}
      +t2 = Tr.Tree.set(Sx.Block, t, l, b)
      keep(rest, t2, k, x, (%h : {Tr.Tree.get(Sx.Block, t2, k) == _ : Maybe<&2, Sx.Block>}; T.other(Sx.Block, k, l, b, t, By.bool.of(U32.is_eq(k, l), b2 => K.No(b2), e2 => K.ft(K.No(True{}), (%K.and.l(Free(Tr.Tree.get(Sx.Block, t, l)), Fresh(rest, t2), g) : {_ == False{} : Bool}; (%Q.eq.of(k, l, e2) : K.No(Free(Tr.Tree.get(Sx.Block, t, _))); (%h : {Free(Tr.Tree.get(Sx.Block, t, k)) == Free(_) : Bool}; {==})))), e2 => {==}))),
        K.and.r(Free(Tr.Tree.get(Sx.Block, t, l)), Fresh(rest, t2), g))

def Code.blocks(c: Ln.Code) -> Blocks():
  match c:
    case Ln.Code{_, _, _, b}:
      b

# LAW: when the labels are new, each block of the list is found at its label
def placed.go(bs: List<&2, Sx.Block>, +t: Blocks(), +f: F.Fix, +all: Blocks(), +e: {all == Ds.Blocks.by_label(bs, t) : Blocks()},
  +c: {Code.blocks(F.Fix.c(f)) == all : Blocks()}, +g: K.Yes(Fresh(bs, t))) -> C.Placed(bs, f):
  match bs:
    case Nil{}:
      Unit{}
    case Con{Sx.Block{+l, +ps, +code, +m, +x}, +rest}:
      +b : Sx.Block = Sx.Block{l, ps, code, m, x}
      +t2 = Tr.Tree.set(Sx.Block, t, l, b)
      +g2 = K.and.r(Free(Tr.Tree.get(Sx.Block, t, l)), Fresh(rest, t2), g)
      ({\{Ln.Code: _ => _ => _ => blocks => e2 => (%Equal.sym(Blocks(), blocks, all, e2) : {Tr.Tree.get(Sx.Block, _, l) == Some{b} : Maybe<&2, Sx.Block>}; (%Equal.sym(Blocks(), all, Ds.Blocks.by_label(rest, t2), e) : {Tr.Tree.get(Sx.Block, _, l) == Some{b} : Maybe<&2, Sx.Block>}; keep(rest, t2, l, b, T.set(Sx.Block, l, b, t), g2))); \{}} : @c2: Ln.Code -> @e2: {Code.blocks(c2) == all : Blocks()} -> {Ln.Code.block(c2, l) == Some{b} : Maybe<&2, Sx.Block>}}(F.Fix.c(f), c), placed.go(rest, t2, f, all, e, c, g2))
