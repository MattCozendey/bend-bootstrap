# Drive: lists of templates with different names
# ==============================================
#
# In a list whose names are all different, each entry is the first one of its name. It
# stays so when a list with other names comes before it, or any list after it. The names
# in the list of a home are its numbers, going up or down.

import Base
import ../../../Shared/shared.bend as Sd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_kit.bend as K
import ./tab_nat.bend as T
import ./run.bend as N
import ./run_find.bend as F
import ./prog_find.bend as P
import ./prog_list.bend as L
import ./prog_opt.bend as O

# no entry of ss has the name f
def Fresh(-f: Nt.Fn, ss: List<&2, D.Spec>) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{D.Spec{j, _, _, _}, rest}:
      R.P2({Nt.Fn.is_eq(f, j) == False{} : Bool}, Fresh(f, rest))

# the names of ss are different
def Apart(ss: List<&2, D.Spec>) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{D.Spec{j, _, _, _}, +rest}:
      R.P2(Fresh(j, rest), Apart(rest))

# no name of pre is one of ss
def Others(pre: List<&2, D.Spec>, +ss: List<&2, D.Spec>) -> Data:
  match pre:
    case Nil{}:
      Unit
    case Con{D.Spec{j, _, _, _}, rest}:
      R.P2(Fresh(j, ss), Others(rest, ss))

# each entry of ss is the first one of its name in ts
def All(ss: List<&2, D.Spec>, -ts: List<&2, D.Spec>) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{D.Spec{f, t, l, g}, rest}:
      R.P2(F.At(ts, f, t, l, g), All(rest, ts))

def all.skip(ss: List<&2, D.Spec>, +j: Nt.Fn, +t0: Dr.Tpl, +l0: D.Fit, +g0: Bool, +ts: List<&2, D.Spec>, a: Fresh(j, ss), h: All(ss, ts)) -> All(ss, Con{D.Spec{j, t0, l0, g0}, ts}):
  match ss:
    case Nil{}:
      Unit{}
    case Con{D.Spec{+f, +t, +l, +g}, +rest}:
      (e, a2) = a
      (b, h2) = h
      (F.at.skip(j, t0, l0, g0, f, t, l, g, ts, e, b), all.skip(rest, j, t0, l0, g0, ts, a2, h2))

# after a list with other names
def all.after(pre: List<&2, D.Spec>, +ss: List<&2, D.Spec>, +ts: List<&2, D.Spec>, a: Others(pre, ss), h: All(ss, ts)) -> All(ss, List.append(&2, D.Spec, pre, ts)):
  match pre:
    case Nil{}:
      h
    case Con{D.Spec{+j, +t0, +l0, +g0}, +rest}:
      (b, a2) = a
      all.skip(ss, j, t0, l0, g0, List.append(&2, D.Spec, rest, ts), b, all.after(rest, ss, ts, a2, h))

# at the front of a list
def all.front(ss: List<&2, D.Spec>, +xs: List<&2, D.Spec>, a: Apart(ss)) -> All(ss, List.append(&2, D.Spec, ss, xs)):
  match ss:
    case Nil{}:
      Unit{}
    case Con{D.Spec{+f, +t, +l, +g}, +rest}:
      (b, a2) = a
      (F.at.here(f, f, t, l, g, List.append(&2, D.Spec, rest, xs), O.fn.refl(f)), all.skip(rest, f, t, l, g, List.append(&2, D.Spec, rest, xs), b, all.front(rest, xs, a2)))

# Names by their numbers
# ----------------------

# the names of ss are those of the home h, with numbers from lo on
def Named(ss: List<&2, D.Spec>, -h: Nt.Home, -lo: Nat) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{D.Spec{f, _, _, _}, rest}:
      R.P2(Sigma<&2, &2, Nat, u => R.P2({f == Nt.Home.fn(h, u) : Nt.Fn}, T.Le(lo, u))>, Named(rest, h, lo))

# the numbers of ss go up from m on
def Up(ss: List<&2, D.Spec>, -h: Nt.Home, -m: Nat) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{D.Spec{f, _, _, _}, rest}:
      R.P2({f == Nt.Home.fn(h, m) : Nt.Fn}, Up(rest, h, 1n+m))

def up.named(ss: List<&2, D.Spec>, -h: Nt.Home, +m: Nat, +lo: Nat, l: T.Le(lo, m), h1: Up(ss, h, m)) -> Named(ss, h, lo):
  match ss:
    case Nil{}:
      Unit{}
    case Con{D.Spec{f, _, _, _}, rest}:
      (e, r) = h1
      +l1 = {l : T.Le(lo, m)}
      ((m, (e, l1)), up.named(rest, h, 1n+m, lo, T.le.s(lo, m, l1), r))

# numbers that differ make names that differ
def fresh.up(ss: List<&2, D.Spec>, +h: Nt.Home, +v: Nat, +m: Nat, +l: T.Le(1n+v, m), h1: Up(ss, h, m)) -> Fresh(Nt.Home.fn(h, v), ss):
  match ss:
    case Nil{}:
      Unit{}
    case Con{D.Spec{+f, _, _, _}, rest}:
      (e, r) = h1
      ((%Equal.sym(Nt.Fn, f, Nt.Home.fn(h, m), e) : {Nt.Fn.is_eq(Nt.Home.fn(h, v), _) == False{} : Bool}; L.home.other(h, v, m, L.eq.less(v, m, l))), fresh.up(rest, h, v, 1n+m, T.le.s(1n+v, m, l), r))

def up.apart(ss: List<&2, D.Spec>, +h: Nt.Home, +m: Nat, h1: Up(ss, h, m)) -> Apart(ss):
  match ss:
    case Nil{}:
      Unit{}
    case Con{D.Spec{+f, _, _, _}, +rest}:
      (e, r0) = h1
      +r = {r0 : Up(rest, h, 1n+m)}
      ((%Equal.sym(Nt.Fn, f, Nt.Home.fn(h, m), e) : Fresh(_, rest); fresh.up(rest, h, m, 1n+m, T.le.refl(1n+m), r)), up.apart(rest, h, 1n+m, r))

# the names of two homes differ
def fresh.other(ss: List<&2, D.Spec>, +g: Nt.Home, +v: Nat, +h: Nt.Home, -lo: Nat, +e: {Nt.Home.is_eq(g, h) == False{} : Bool}, h1: Named(ss, h, lo)) -> Fresh(Nt.Home.fn(g, v), ss):
  match ss:
    case Nil{}:
      Unit{}
    case Con{D.Spec{+f, _, _, _}, rest}:
      ((+u, (a, _)), r) = h1
      ((%Equal.sym(Nt.Fn, f, Nt.Home.fn(h, u), a) : {Nt.Fn.is_eq(Nt.Home.fn(g, v), _) == False{} : Bool}; P.home.other(g, h, v, u, e)), fresh.other(rest, g, v, h, lo, e, r))

def others.home(pre: List<&2, D.Spec>, +ss: List<&2, D.Spec>, +g: Nt.Home, -lo0: Nat, +h: Nt.Home, -lo: Nat, +e: {Nt.Home.is_eq(g, h) == False{} : Bool}, h0: Named(pre, g, lo0), +h1: Named(ss, h, lo)) -> Others(pre, ss):
  match pre:
    case Nil{}:
      Unit{}
    case Con{D.Spec{+f, _, _, _}, rest}:
      ((+u, (a, _)), r) = h0
      ((%Equal.sym(Nt.Fn, f, Nt.Home.fn(g, u), a) : Fresh(_, ss); fresh.other(ss, g, u, h, lo, e, h1)), others.home(rest, ss, g, lo0, h, lo, e, r, h1))

# the numbers of ss go down from m on, without m
def Falls(ss: List<&2, D.Spec>, -h: Nt.Home, -m: Nat) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{D.Spec{f, _, _, _}, rest}:
      Sigma<&2, &2, Nat, v => R.P3({f == Nt.Home.fn(h, v) : Nt.Fn}, T.Le(1n+v, m), Falls(rest, h, v))>

def fresh.down(ss: List<&2, D.Spec>, +h: Nt.Home, +v: Nat, +m: Nat, +l: T.Le(m, v), h1: Falls(ss, h, m)) -> Fresh(Nt.Home.fn(h, v), ss):
  match ss:
    case Nil{}:
      Unit{}
    case Con{D.Spec{+f, _, _, _}, rest}:
      (+u, (e, (+a, r))) = h1
      +b = {T.le.trans(1n+u, m, v, a, l) : T.Le(1n+u, v)}
      ((%Equal.sym(Nt.Fn, f, Nt.Home.fn(h, u), e) : {Nt.Fn.is_eq(Nt.Home.fn(h, v), _) == False{} : Bool}; L.home.other(h, v, u, O.eq.more(v, u, b))), fresh.down(rest, h, v, u, T.le.trans(u, 1n+u, v, T.le.s(u, u, T.le.refl(u)), b), r))

def falls.apart(ss: List<&2, D.Spec>, +h: Nt.Home, -m: Nat, h1: Falls(ss, h, m)) -> Apart(ss):
  match ss:
    case Nil{}:
      Unit{}
    case Con{D.Spec{+f, _, _, _}, +rest}:
      (+u, (e, (_, r0))) = h1
      +r = {r0 : Falls(rest, h, u)}
      ((%Equal.sym(Nt.Fn, f, Nt.Home.fn(h, u), e) : Fresh(_, rest); fresh.down(rest, h, u, u, T.le.refl(u), r)), falls.apart(rest, h, u, r))

# Functions and thunks give a term
# --------------------------------

def Flag(w: Fl.Way, -g: Bool) -> Data:
  match w:
    case Fl.Way.fun{_}:
      {g == False{} : Bool}
    case Fl.Way.exp{}:
      {g == False{} : Bool}
    case _:
      Unit

# no function and no thunk of ss ends with a list
def Flags(ss: List<&2, D.Spec>) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{D.Spec{_, t, _, g}, rest}:
      R.P2(Flag(R.Tpl.way(t), g), Flags(rest))
