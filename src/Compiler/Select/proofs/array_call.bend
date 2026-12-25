# selection: the two ways to read and write an array
# ===================================================
#
# What is true of the call for a size that is known, and of the call for a size that is left to
# the array, is true of the call that Select makes.

import Base
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl

def look(x: Fl.Atom, -P: Nt.Ins -> Type, -env: Sl.Env, -a: Fl.Atom, -i: Fl.Atom, -c: Nt.Ins,
  far: P(Nt.Ins.call{Sl.Rt.tree.at(), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, x), Sl.Atom.exp(env, i)], c}),
  near: P(Nt.Ins.call{Sl.Rt.near.at(), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, i)], c})) -> P(Sl.Look.call(x, env, a, i, c)):
  match x:
    case Fl.Atom.loc{+j}:
      far
    case Fl.Atom.imm{v0}:
      match v0:
        case Fl.Val.lab{+k1}:
          far
        case Fl.Val.rfl{}:
          far
        case Fl.Val.opq{}:
          far
        case Fl.Val.tup{+q1, +a1, +b1}:
          far
        case Fl.Val.ctor{+k1, +vs1}:
          far
        case Fl.Val.nat{+n1}:
          far
        case Fl.Val.u32{+u1}:
          far
        case Fl.Val.word{+n1, +w1}:
          far
        case Fl.Val.odd{+k1}:
          far
        case Fl.Val.fun{+f1, +vs1}:
          far
        case Fl.Val.exp{+f1, +vs1}:
          far
        case Fl.Val.nil{}:
          near
        case Fl.Val.con{+a1, +b1}:
          far

def write(x: Fl.Atom, -P: Nt.Ins -> Type, -env: Sl.Env, -a: Fl.Atom, -i: Fl.Atom, -v: Fl.Atom, -c: Nt.Ins,
  far: P(Nt.Ins.call{Sl.Rt.tree.put(), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, x), Sl.Atom.exp(env, v), Sl.Atom.exp(env, i)], c}),
  near: P(Nt.Ins.call{Sl.Rt.near.put(), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, i), Sl.Atom.exp(env, v)], c})) -> P(Sl.Write.call(x, env, a, i, v, c)):
  match x:
    case Fl.Atom.loc{+j}:
      far
    case Fl.Atom.imm{v0}:
      match v0:
        case Fl.Val.lab{+k1}:
          far
        case Fl.Val.rfl{}:
          far
        case Fl.Val.opq{}:
          far
        case Fl.Val.tup{+q1, +a1, +b1}:
          far
        case Fl.Val.ctor{+k1, +vs1}:
          far
        case Fl.Val.nat{+n1}:
          far
        case Fl.Val.u32{+u1}:
          far
        case Fl.Val.word{+n1, +w1}:
          far
        case Fl.Val.odd{+k1}:
          far
        case Fl.Val.fun{+f1, +vs1}:
          far
        case Fl.Val.exp{+f1, +vs1}:
          far
        case Fl.Val.nil{}:
          near
        case Fl.Val.con{+a1, +b1}:
          far
