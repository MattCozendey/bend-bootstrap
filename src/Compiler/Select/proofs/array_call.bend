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
    case Fl.Atom.loc{_}:
      far
    case Fl.Atom.imm{v0}:
      match v0:
        case Fl.Val.lab{_}:
          far
        case Fl.Val.rfl{}:
          far
        case Fl.Val.opq{}:
          far
        case Fl.Val.tup{_, _, _}:
          far
        case Fl.Val.ctor{_, _}:
          far
        case Fl.Val.nat{_}:
          far
        case Fl.Val.u32{_}:
          far
        case Fl.Val.word{_, _}:
          far
        case Fl.Val.odd{_}:
          far
        case Fl.Val.fun{_, _}:
          far
        case Fl.Val.exp{_, _}:
          far
        case Fl.Val.nil{}:
          near
        case Fl.Val.con{_, _}:
          far

def write(x: Fl.Atom, -P: Nt.Ins -> Type, -env: Sl.Env, -a: Fl.Atom, -i: Fl.Atom, -v: Fl.Atom, -c: Nt.Ins,
  far: P(Nt.Ins.call{Sl.Rt.tree.put(), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, x), Sl.Atom.exp(env, v), Sl.Atom.exp(env, i)], c}),
  near: P(Nt.Ins.call{Sl.Rt.near.put(), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, i), Sl.Atom.exp(env, v)], c})) -> P(Sl.Write.call(x, env, a, i, v, c)):
  match x:
    case Fl.Atom.loc{_}:
      far
    case Fl.Atom.imm{v0}:
      match v0:
        case Fl.Val.lab{_}:
          far
        case Fl.Val.rfl{}:
          far
        case Fl.Val.opq{}:
          far
        case Fl.Val.tup{_, _, _}:
          far
        case Fl.Val.ctor{_, _}:
          far
        case Fl.Val.nat{_}:
          far
        case Fl.Val.u32{_}:
          far
        case Fl.Val.word{_, _}:
          far
        case Fl.Val.odd{_}:
          far
        case Fl.Val.fun{_, _}:
          far
        case Fl.Val.exp{_, _}:
          far
        case Fl.Val.nil{}:
          near
        case Fl.Val.con{_, _}:
          far
