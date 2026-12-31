# The value of a call is right for each place that the call stands for
# ====================================================================
#
# A sent call can stand for more than one real call (Offer.is_like of ../../../Pair/role.bend). A helper has one word for the values of all of
# them, and the row has one value of this word. The writer gives no row for a function, so this value is right for each of them.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../names.bend as Nm
import ./block_spec.bend as S
import ./state.bend as St
import ./tree_one.bend as O
import ./word_one.bend as W
import ./trees_like.bend as L

def level.like(-v: Fl.Val, -u: Fl.Val, h: St.Level.same(v, u)) -> Ro.Level.is_like(v, u):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{e}:
      Inr{e}

# the word w has a value u that the call b gives
def Comes(+bs: List<&2, Fl.Block>, +b: Nc.Beside, +m: W.Mem(), +new: W.Spots(), +old: W.Spots(), +w: Nt.Wd) -> Type:
  Sigma<Fl.Val, u => {Re.Val.is_good(u, Re.Place.value{}) == True{} : Bool} & Ah.Holds(Re.Tree.of(u), m, new, old, w) & Nc.Beside.gives(bs, b, u)>

# the word w has the value of the call t, which starts after k steps, for all frames that can wait for it
def Answers(+bs: List<&2, Fl.Block>, +k: Nat, +t: Pa.Offer, +m: W.Mem(), +new: W.Spots(), +old: W.Spots(), +w: Nt.Wd) -> Type:
  Sigma<Nc.Beside, b => {Pa.Offer.beside(k, bs, t) == Some{b} : Maybe<&2, Nc.Beside>} &
    (@+f: Fl.Frame -> @+fs: List<&2, Fl.Frame> -> Ro.Beside.is_safe(bs, b, f, fs) -> Comes(bs, b, m, new, old, w))>

# the word w has the value of each real call that o stands for
def Word.gives(+q: Fs.Prog, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +o: Pa.Offer, +m: W.Mem(), +new: W.Spots(), +old: W.Spots(), +w: Nt.Wd) -> Type:
  @+path: Pa.Path -> @+k: Nat -> @+t: Pa.Offer -> Pa.Fork.at(q, i, rs, path, k, t) -> Ro.Offer.is_like(o, t) -> Answers(Fs.Prog.blocks(q), k, t, m, new, old, w)

def comes.like(+bs: List<&2, Fl.Block>, +b: Nc.Beside, +v: Fl.Val, +ks: List<&2, Nm.Name()>, +m: W.Mem(), +new: W.Spots(), +old: W.Spots(), +w: Nt.Wd, +s: L.Sent(v, ks), +hv: Ah.Holds(Re.Tree.of(v), m, new, old, w),
  c: Comes(bs, b, m, new, old, w)) -> Sigma<Fl.Val, u => Ro.Level.is_like(v, u) & Nc.Beside.gives(bs, b, u)>:
  (+u, (+g, (+h, r))) = c
  (u, (level.like(v, u, L.word.like(v, u, ks, m, new, old, w, s, g, hv, h)), r))

def answers.like(+bs: List<&2, Fl.Block>, +k: Nat, +t: Pa.Offer, +v: Fl.Val, +ks: List<&2, Nm.Name()>, +m: W.Mem(), +new: W.Spots(), +old: W.Spots(), +w: Nt.Wd, +s: L.Sent(v, ks), +hv: Ah.Holds(Re.Tree.of(v), m, new, old, w),
  a: Answers(bs, k, t, m, new, old, w)) -> Sigma<Nc.Beside, b => {Pa.Offer.beside(k, bs, t) == Some{b} : Maybe<&2, Nc.Beside>} &
    (@+f: Fl.Frame -> @+fs: List<&2, Fl.Frame> -> Ro.Beside.is_safe(bs, b, f, fs) -> Sigma<Fl.Val, u => Ro.Level.is_like(v, u) & Nc.Beside.gives(bs, b, u)>)>:
  (+b, (e, go)) = a
  (b, (e, +f => +fs => safe => comes.like(bs, b, v, ks, m, new, old, w, s, hv, go(f, fs, safe))))

# LAW: the word w has the value of each real call that o stands for, and v is a term in it that goes over. Then v is a value of o
def word.offer(+q: Fs.Prog, +p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +o: Pa.Offer, +v: Fl.Val, +ks: List<&2, Nm.Name()>, +m: W.Mem(), +new: W.Spots(), +old: W.Spots(), +w: Nt.Wd,
  +s: L.Sent(v, ks), +hv: Ah.Holds(Re.Tree.of(v), m, new, old, w), gives: Word.gives(q, i, rs, o, m, new, old, w)) -> Ro.Offer.gives(Ro.Run{q, p, i, rs}, o, v):
  (K.p2.fst(O.T(Fl.Val.is_term(v)), Gc.And(O.T(Re.Val.is_good(v, Re.Place.value{})), O.T(S.Val.goes(v, ks))), s),
    +path => +k => +t => at => like => answers.like(Fs.Prog.blocks(q), k, t, v, ks, m, new, old, w, s, hv, gives(path, k, t, at, like)))
