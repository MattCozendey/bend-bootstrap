# Naive: the measure of a term
# ============================
#
# uw(u, ws, a) is more than the moves of the machine that evaluate u and change
# no term, with a for what comes after. ws has the measures of the variables.

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ./kit.bend as K
import ./ghost.bend as Gh

def nw(ws: List<&2, Nat>, i: Nat) -> Nat:
  match ws i:
    case Nil{} _:
      0n
    case Con{w, _} 0n:
      w
    case Con{_, rest} 1n+p:
      nw(rest, p)

def ifw(dead: Bool, a: Nat, b: Nat) -> Nat:
  match dead:
    case True{}:
      a
    case False{}:
      b

def uw(u: Bk.Term, +ws: List<&2, Nat>, +a: Nat) -> Nat:
  match u:
    case Bk.Term.Var{i}:
      1n+Nat.add(nw(ws, i), a)
    case Bk.Term.App{q, f, x}:
      4n+uw(f, ws, ifw(Cd.Quan.is_dead(q), 2n+a, 1n+uw(x, ws, 2n+a)))
    case Bk.Term.Let{_, v, _}:
      1n+uw(v, ws, a)
    case Bk.Term.Min{x, y}:
      1n+uw(x, ws, 1n+uw(y, ws, a))
    case Bk.Term.Rwt{e, _, _}:
      1n+uw(e, ws, a)
    case Bk.Term.Tup{q, x, y}:
      +b = {1n+uw(y, ws, 1n+a) : Nat}
      ifw(Cd.Quan.is_dead(q), b, 1n+uw(x, ws, b))
    case _:
      1n+a

type GW is Data:
  GW.n{w: Nat}
  GW.l{ws: List<&2, Nat>}

def GW.num(w: GW) -> Nat:
  match w:
    case GW.n{n}:
      n
    case GW.l{_}:
      0n

def GW.lst(w: GW) -> List<&2, Nat>:
  match w:
    case GW.n{_}:
      Nil{}
    case GW.l{ws}:
      ws

def gwr(g: Gh.G) -> GW:
  match g:
    case Gh.G.tup{_, a, b}:
      GW.n{3n+Nat.add(GW.num(gwr(a)), GW.num(gwr(b)))}
    case Gh.G.thk{u, es}:
      GW.n{uw(u, GW.lst(gwr(es)), 0n)}
    case Gh.G.nil{}:
      GW.l{Nil{}}
    case Gh.G.con{_, a, b}:
      GW.l{Con{GW.num(gwr(a)), GW.lst(gwr(b))}}
    case _:
      GW.n{0n}

# the measure of a raw value
def gw(g: Gh.G) -> Nat:
  GW.num(gwr(g))

# the measures of an environment
def gws(g: Gh.G) -> List<&2, Nat>:
  GW.lst(gwr(g))

# Sums
# ----

def ifw.s(dead: Bool, -a: Nat, -b: Nat) -> {ifw(dead, 1n+a, 1n+b) == 1n+ifw(dead, a, b) : Nat}:
  match dead:
    case True{}:
      {==}
    case False{}:
      {==}

# one more after u is one more
def uw.s(u: Bk.Term, +ws: List<&2, Nat>, +a: Nat) -> {uw(u, ws, 1n+a) == 1n+uw(u, ws, a) : Nat}:
  match u:
    case Bk.Term.Var{+i}:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(nw(ws, i), 1n+a), 1n+Nat.add(nw(ws, i), a), K.add_succ(nw(ws, i), a))
    case Bk.Term.App{+q, +f, +x}:
      +d = Cd.Quan.is_dead(q)
      +b = {1n+uw(x, ws, 2n+a) : Nat}
      Equal.cong(Nat, Nat, n => 4n+n, uw(f, ws, ifw(d, 3n+a, 1n+uw(x, ws, 3n+a))), 1n+uw(f, ws, ifw(d, 2n+a, b)),
        (%Equal.sym(Nat, uw(x, ws, 3n+a), b, uw.s(x, ws, 2n+a)) : {uw(f, ws, ifw(d, 3n+a, 1n+_)) == 1n+uw(f, ws, ifw(d, 2n+a, b)) : Nat};
          (%Equal.sym(Nat, ifw(d, 3n+a, 1n+b), 1n+ifw(d, 2n+a, b), ifw.s(d, 2n+a, b)) : {uw(f, ws, _) == 1n+uw(f, ws, ifw(d, 2n+a, b)) : Nat};
            uw.s(f, ws, ifw(d, 2n+a, b)) : {uw(f, ws, ifw(d, 3n+a, 1n+b)) == 1n+uw(f, ws, ifw(d, 2n+a, b)) : Nat})
          : {uw(f, ws, ifw(d, 3n+a, 1n+uw(x, ws, 3n+a))) == 1n+uw(f, ws, ifw(d, 2n+a, b)) : Nat}))
    case Bk.Term.Let{_, +v, _}:
      Equal.cong(Nat, Nat, n => 1n+n, uw(v, ws, 1n+a), 1n+uw(v, ws, a), uw.s(v, ws, a))
    case Bk.Term.Min{+x, +y}:
      Equal.cong(Nat, Nat, n => 1n+n, uw(x, ws, 1n+uw(y, ws, 1n+a)), 1n+uw(x, ws, 1n+uw(y, ws, a)),
        (%Equal.sym(Nat, uw(y, ws, 1n+a), 1n+uw(y, ws, a), uw.s(y, ws, a)) : {uw(x, ws, 1n+_) == 1n+uw(x, ws, 1n+uw(y, ws, a)) : Nat};
          uw.s(x, ws, 1n+uw(y, ws, a)) : {uw(x, ws, 1n+uw(y, ws, 1n+a)) == 1n+uw(x, ws, 1n+uw(y, ws, a)) : Nat}))
    case Bk.Term.Rwt{+e, _, _}:
      Equal.cong(Nat, Nat, n => 1n+n, uw(e, ws, 1n+a), 1n+uw(e, ws, a), uw.s(e, ws, a))
    case Bk.Term.Tup{+q, +x, +y}:
      +d = Cd.Quan.is_dead(q)
      +b = {1n+uw(y, ws, 1n+a) : Nat}
      %Equal.sym(Nat, uw(y, ws, 2n+a), b, uw.s(y, ws, 1n+a)) : {ifw(d, 1n+_, 1n+uw(x, ws, 1n+_)) == 1n+ifw(d, b, 1n+uw(x, ws, b)) : Nat}
      %Equal.sym(Nat, uw(x, ws, 1n+b), 1n+uw(x, ws, b), uw.s(x, ws, b)) : {ifw(d, 1n+b, 1n+_) == 1n+ifw(d, b, 1n+uw(x, ws, b)) : Nat}
      ifw.s(d, b, 1n+uw(x, ws, b))
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}

def uw.add(b: Nat, +u: Bk.Term, +ws: List<&2, Nat>, +a: Nat) -> {uw(u, ws, Nat.add(b, a)) == Nat.add(b, uw(u, ws, a)) : Nat}:
  match b:
    case 0n:
      {==}
    case 1n++p:
      Equal.trans(Nat, uw(u, ws, 1n+Nat.add(p, a)), 1n+uw(u, ws, Nat.add(p, a)), 1n+Nat.add(p, uw(u, ws, a)), uw.s(u, ws, Nat.add(p, a)),
        Equal.cong(Nat, Nat, n => 1n+n, uw(u, ws, Nat.add(p, a)), Nat.add(p, uw(u, ws, a)), uw.add(p, u, ws, a)))

# what comes after a thunk
def uw.zero(+a: Nat, +u: Bk.Term, +ws: List<&2, Nat>) -> {Nat.add(uw(u, ws, 0n), a) == uw(u, ws, a) : Nat}:
  match a:
    case 0n:
      K.add_zero(uw(u, ws, 0n))
    case 1n++p:
      Equal.trans(Nat, Nat.add(uw(u, ws, 0n), 1n+p), 1n+Nat.add(uw(u, ws, 0n), p), uw(u, ws, 1n+p), K.add_succ(uw(u, ws, 0n), p),
        Equal.trans(Nat, 1n+Nat.add(uw(u, ws, 0n), p), 1n+uw(u, ws, p), uw(u, ws, 1n+p), Equal.cong(Nat, Nat, n => 1n+n, Nat.add(uw(u, ws, 0n), p), uw(u, ws, p), uw.zero(p, u, ws)),
          Equal.sym(Nat, uw(u, ws, 1n+p), 1n+uw(u, ws, p), uw.s(u, ws, p))))

def ng.w(es: Gh.G, i: Nat) -> {gw(Gh.ng(es, i)) == nw(gws(es), i) : Nat}:
  match es:
    case Gh.G.con{+t, +a, +b}:
      match i:
        case 0n:
          {==}
        case 1n+p:
          ng.w(b, p)
    case Gh.G.lab{_}:
      {==}
    case Gh.G.rfl{}:
      {==}
    case Gh.G.opq{_}:
      {==}
    case Gh.G.tup{_, _, _}:
      {==}
    case Gh.G.bad{_}:
      {==}
    case Gh.G.ref{_, _}:
      {==}
    case Gh.G.fun{_, _}:
      {==}
    case Gh.G.par{_, _, _, _, _}:
      {==}
    case Gh.G.thk{_, _}:
      {==}
    case Gh.G.nil{}:
      {==}
    case Gh.G.arg{_, _, _}:
      {==}
