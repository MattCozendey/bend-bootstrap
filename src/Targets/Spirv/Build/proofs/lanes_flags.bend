# The flags of the headers of frames: what they say, and what they do not say
# ===========================================================================
#
# UNFINISHED

import Base
import ../../../../Shared/bittree.bend as Bt
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/forks.bend as Fk
import ../group.bend as Gb

# A FORK WITHOUT A CALL BESIDE
# ----------------------------
#
# The frame F holds c. When c is True, its block pushes G with the value that came and calls H, so there is a call beside. When c is False, it uses
# the value that came. The table of the forks looks at the code only, so F has the flag 1 for each c

def F() -> Nt.Fn:
  Nt.Fn.rt{101n}

def H() -> Nt.Fn:
  Nt.Fn.rt{102n}

def G() -> Nt.Fn:
  Nt.Fn.rt{103n}

def Both(m: Fl.Code) -> List<&2, Fl.Block>:
  [Fl.Block{F(), Fl.Way.frame{}, 2n, Fl.Code.mat{Fl.Atom.loc{1n}, Nt.Name.bool(True{}), Fl.Code.push{G(), [Fl.Atom.loc{0n}], Fl.Code.jump{H(), Nil{}}}, m}}]

def Fr(c: Bool) -> Fl.Frame:
  Fl.Frame{F(), Fl.Val.con{Fl.Val.lab{Nt.Name.bool(c)}, Fl.Val.nil{}}}

# the frame has the flag 1
def flagged(+m: Fl.Code) -> Bool:
  Gb.Entry.is_some(Fk.Frames.at(Fk.Frames.index(Both(m), Bt.BitTree.none{}), F()))

def Back() -> Fl.Code:
  Fl.Code.ret{Fl.Atom.loc{0n}}

def Add() -> Fl.Code:
  Fl.Code.op{Fl.Op.prim{Nt.Prim.u32_add{}, Fl.Atom.loc{0n}, Fl.Atom.loc{0n}}, Fl.Code.ret{Fl.Atom.loc{2n}}}

def flag.back() -> {flagged(Back()) == True{} : Bool}:
  {==}

def flag.add() -> {flagged(Add()) == True{} : Bool}:
  {==}

# with True there is a call beside, with False there is none
def some.back() -> {Maybe.is_some(&2, Nc.Beside, Nc.Frame.beside(9n, Both(Back()), [0n], Fr(True{}), Fl.Val.opq{})) == True{} : Bool}:
  {==}

def none.back() -> {Nc.Frame.beside(9n, Both(Back()), [0n], Fr(False{}), Fl.Val.opq{}) == None{} : Maybe<&2, Nc.Beside>}:
  {==}

def none.add() -> {Nc.Frame.beside(9n, Both(Add()), [0n], Fr(False{}), Fl.Val.opq{}) == None{} : Maybe<&2, Nc.Beside>}:
  {==}

# and a helper that enters F with a hole is wrong in Flow, before it calls anything
def wrong.add() -> {Fl.State.run(9n, Both(Add()), Fl.Step.ret(Both(Add()), Fl.Val.opq{}, [Fr(False{})])) == Fl.Step.wrong{} : Fl.Step}:
  {==}

# The test that leaves such a frame out
# -------------------------------------
#
# In the form of ../../../../Compiler/Select/forks.bend, for the compiler to take it. One walk of the code, as Code.scan of Native/calls.bend.

type Way is Data:
  # there and calls are those of Nc.Reads, so both together say that the code is a call beside. ok: on every branch no hole is used before the call beside
  # or the end of the block. The end may give a hole back, evaluate it or give it to a function, but not call it
  Way{there: Bool, calls: Bool, ok: Bool}

def Way.hide(there: Bool, w: Way) -> Way:
  match w:
    case Way{t, c, ok}:
      Way{there && t, c, ok}

def Way.op(there: Bool, hs: Maybe<&2, Nc.Holes()>, more: Nc.Holes() -> Way) -> Way:
  match hs:
    case Some{h}:
      Way.hide(there, more(h))
    case None{}:
      Way{False{}, True{}, False{}}

def Way.use(there: Bool, w: Way) -> Way:
  match there:
    case True{}:
      w
    case False{}:
      Way{False{}, True{}, False{}}

# the push of a frame with values that are there or not, before the code of w: when this code is a call beside, all is well from here on
def Way.push(there: Bool, w: Way) -> Way:
  match w:
    case Way{True{}, True{}, _}:
      Way{there, True{}, True{}}
    case Way{t, _, ok}:
      Way{t && there, True{}, ok}

def Way.both(a: Way, b: Way) -> Way:
  match a b:
    case Way{t, c, ok} Way{t2, c2, ok2}:
      Way{t && t2, Bool.or(c, c2), ok && ok2}

def Code.way(c: Fl.Code, +n: Nat, +hs: Nc.Holes()) -> Way:
  match c:
    case Fl.Code.op{+o, d}:
      Way.op(Nc.Op.is_there(o, hs), Nc.Op.holes(o, n, hs), h => Code.way(d, 1n+n, h))
    case Fl.Code.push{_, as, d}:
      Way.push(Nc.Atoms.are_there(as, hs), Code.way(d, n, hs))
    case Fl.Code.open{a, d}:
      Way.use(Nc.Atom.is_there(a, hs), Code.way(d, 2n+n, hs))
    case Fl.Code.split{_, a, d}:
      Way.use(Nc.Atom.is_there(a, hs), Code.way(d, 2n+n, hs))
    case Fl.Code.unpair{a, d}:
      Way.use(Nc.Atom.is_there(a, hs), Code.way(d, 3n+n, hs))
    case Fl.Code.pair{_, a, d}:
      Way.use(Nc.Atom.is_there(a, hs), Code.way(d, 2n+n, hs))
    case Fl.Code.data{a, d}:
      Way.use(Nc.Atom.is_there(a, hs), Code.way(d, n, hs))
    case Fl.Code.rfl{a, d}:
      Way.use(Nc.Atom.is_there(a, hs), Code.way(d, n, hs))
    case Fl.Code.mat{a, _, h, m}:
      Way.use(Nc.Atom.is_there(a, hs), Way.both(Code.way(h, n, hs), Code.way(m, n, hs)))
    case Fl.Code.norm{a, d}:
      Way.use(Nc.Atom.is_there(a, hs), Code.way(d, 1n+n, hs))
    case Fl.Code.arm{a, _, k, h, o, m}:
      Way.use(Nc.Atom.is_there(a, hs), Way.both(Code.way(h, Nat.add(k, n), hs), Way.both(Code.way(o, n, hs), Code.way(m, n, hs))))
    case Fl.Code.more{a, h, m}:
      Way.use(Nc.Atom.is_there(a, hs), Way.both(Code.way(h, n, hs), Code.way(m, n, hs)))
    case Fl.Code.num{_, a, h, m}:
      Way.use(Nc.Atom.is_there(a, hs), Way.both(Code.way(h, n, hs), Code.way(m, n, hs)))
    case Fl.Code.test{_, a, b, h, m}:
      Way.use(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(b, hs), Way.both(Code.way(h, n, hs), Code.way(m, n, hs)))
    case Fl.Code.len{a, h, m}:
      Way.use(Nc.Atom.is_there(a, hs), Way.both(Code.way(h, 1n+n, hs), Code.way(m, n, hs)))
    case Fl.Code.at{a, k, i, h, m}:
      Way.use(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(k, hs) && Nc.Atom.is_there(i, hs), Way.both(Code.way(h, 1n+n, hs), Code.way(m, n, hs)))
    case Fl.Code.put{a, k, i, x, h, m}:
      Way.use(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(k, hs) && Nc.Atom.is_there(i, hs) && Nc.Atom.is_there(x, hs), Way.both(Code.way(h, 1n+n, hs), Code.way(m, n, hs)))
    case Fl.Code.ret{a}:
      Way{Nc.Atom.is_there(a, hs), False{}, True{}}
    case Fl.Code.eval{a}:
      Way{Nc.Atom.is_there(a, hs), True{}, True{}}
    case Fl.Code.app{_, +f, x}:
      Way{Nc.Atom.is_there(f, hs) && Nc.Atom.is_there(x, hs), True{}, Nc.Atom.is_there(f, hs)}
    case Fl.Code.apply{_, f, p}:
      +t = Nc.Atom.is_there(f, hs) && Nc.Atom.is_there(p, hs)
      Way{t, True{}, t}
    case Fl.Code.jump{_, as}:
      Way{Nc.Atoms.are_there(as, hs), True{}, True{}}
    case Fl.Code.min{a, b}:
      +t = Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(b, hs)
      Way{t, False{}, t}
    case Fl.Code.stuck{}:
      Way{True{}, False{}, True{}}

def Way.is_ok(w: Way) -> Bool:
  match w:
    case Way{_, _, ok}:
      ok

# whether a helper may enter the block b with a hole in the place of the value that its frame waits for
def Block.is_quiet(b: Fl.Block) -> Bool:
  match b:
    case Fl.Block{_, _, n, c}:
      Way.is_ok(Code.way(c, n, [0n]))

def first(bs: List<&2, Fl.Block>) -> Bool:
  match bs:
    case Con{b, _}:
      Block.is_quiet(b)
    case Nil{}:
      False{}

# giving the hole back is quiet, a number operation on it is not
def quiet.back() -> {first(Both(Back())) == True{} : Bool}:
  {==}

def quiet.add() -> {first(Both(Add())) == False{} : Bool}:
  {==}
