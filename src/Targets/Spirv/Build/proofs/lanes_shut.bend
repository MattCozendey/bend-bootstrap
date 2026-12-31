# The rule of a lane lets it store in no place of the others
# ==========================================================
#
# FACT shut: Shut of lanes_says.bend (Turns.law asks for it) for the rule of lanes_kept.bend and the places N.Lane.others: the bottom frame, the shown cells, the words in between that are no cells, and the memory of each other lane.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../Compiler/Runtime/proofs/own_seen.bend as Os
import ../../../../Compiler/Runtime/proofs/own_kept.bend as Ok
import ../../../../Compiler/Runtime/proofs/wide_seen.bend as Gv9
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_block.bend as Bl
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./kept_here.bend as Hk
import ./lanes_kept.bend as Lk

# Spot.shut and Shut of lanes_says.bend, with the same text: q lets no word of ps be written
def Spot.shut(n: Nat, +q: Ck.Rule, +a: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n++p:
      Bool.not(Ck.Put.ok(q, Nat.add(a, p))) && Spot.shut(p, q, a)

def Shut(ps: Bl.Spots(), +q: Ck.Rule) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{Gc.Spot{+a, +n}, rest}:
      Spot.shut(n, q, a) && Shut(rest, q)

def none.not(b: Bool, h: {b == False{} : Bool}) -> {Bool.not(b) == True{} : Bool}:
  match b:
    case True{}:
      K.ft({Bool.not(True{}) == True{} : Bool}, h)
    case False{}:
      {==}

# a shown cell
def seen.no(+w: Nat, +ks: Bl.Spots(), +max: Nat, +n9: Nat, +x: Nat, +h: {Os.In(ks, x) == True{} : Bool}) -> {Ck.Put.ok(Gv9.rule(Hk.Wd(w, ks, max, n9)), x) == False{} : Bool}:
  +a = Bool.not(Ck.In(Gv9.Off(Hk.Wd(w, ks, max, n9)), x))
  %Equal.sym(Bool, Os.In(ks, x), True{}, h) : {(Nat.is_le(0n, x) && (a && Bool.not(_))) == False{} : Bool}
  Equal.trans(Bool, Nat.is_le(0n, x) && (a && False{}), Nat.is_le(0n, x) && False{}, False{}, Equal.cong(Bool, Bool, b => Nat.is_le(0n, x) && b, a && False{}, False{}, Ok.and.no(a)), Ok.and.no(Nat.is_le(0n, x)))

def spot.in(n: Nat, +w: Nat, +ks: Bl.Spots(), +max: Nat, +n9: Nat, +a: Nat, +m: Nat, +le: Gc.Le(n, m), +g: Gc.Spots.has(ks, a, m)) -> {Spot.shut(n, Gv9.rule(Hk.Wd(w, ks, max, n9)), a) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      +q = Gv9.rule(Hk.Wd(w, ks, max, n9))
      K.and.i(Bool.not(Ck.Put.ok(q, Nat.add(a, p))), Spot.shut(p, q, a), none.not(Ck.Put.ok(q, Nat.add(a, p)), seen.no(w, ks, max, n9, Nat.add(a, p), (%K.add.comm(p, a) : {Os.In(ks, _) == True{} : Bool}; Os.in.has(ks, a, m, p, le, g)))),
        spot.in(p, w, ks, max, n9, a, m, K.le.trans(p, 1n+p, m, K.le.succ(p, p, K.le.refl(p)), le), g))

def all.in(ps: Bl.Spots(), +w: Nat, +ks: Bl.Spots(), +max: Nat, +n9: Nat, +s: Sh.Sub(Bl.Some.words(ps), ks)) -> {Shut(ps, Gv9.rule(Hk.Wd(w, ks, max, n9))) == True{} : Bool}:
  match ps s:
    case Nil{} _:
      {==}
    case Con{Gc.Spot{+a, 0n}, +rest} +t:
      all.in(rest, w, ks, max, n9, t)
    case Con{Gc.Spot{+a, 1n+(+n)}, +rest} Tuple{+g, +t}:
      K.and.i(Spot.shut(1n+n, Gv9.rule(Hk.Wd(w, ks, max, n9)), a), Shut(rest, Gv9.rule(Hk.Wd(w, ks, max, n9))), spot.in(1n+n, w, ks, max, n9, a, 1n+n, K.le.refl(1n+n), g), all.in(rest, w, ks, max, n9, t))

# the bottom frame
def low.no(+w: Nat, +ks: Bl.Spots(), +max: Nat, +n9: Nat, +x: Nat, +h: {Ck.In(Gv9.Off(Hk.Wd(w, ks, max, n9)), x) == True{} : Bool}) -> {Ck.Put.ok(Gv9.rule(Hk.Wd(w, ks, max, n9)), x) == False{} : Bool}:
  %Equal.sym(Bool, Ck.In(Gv9.Off(Hk.Wd(w, ks, max, n9)), x), True{}, h) : {(Nat.is_le(0n, x) && (Bool.not(_) && Bool.not(Os.In(ks, x)))) == False{} : Bool}
  Ok.and.no(Nat.is_le(0n, x))

def bottom(+w: Nat, +ks: Bl.Spots(), +max: Nat, +n9: Nat, +x: Nat, +le: Gc.Le(1n, x), +lt: Gc.Le(1n+x, 4n)) -> {Ck.In(Gv9.Off(Hk.Wd(w, ks, max, n9)), x) == True{} : Bool}:
  +v = Nat.sub(w, 4n)
  Os.or.l(Nat.is_le(1n, x) && Nat.is_lt(x, Nat.add(3n+v, 1n)), Ck.In(Con{Ck.Span{Nat.mul(max, Nt.Page.words()), 1n+n9}, Nil{}}, x), K.and.i(Nat.is_le(1n, x), Nat.is_lt(x, Nat.add(3n+v, 1n)), le, (%K.add.comm(1n, 3n+v) : {Nat.is_lt(x, _) == True{} : Bool}; K.le.lt(x, 4n+v, K.le.trans(1n+x, 4n, 4n+v, lt, K.le.of_zero(v))))))

# FACT
def shut(+n9: Nat, x: Ss.Fix, +l: Nat, +y: Rt.Layout, +cs: S.Cells, s: S.Space, p: Bl.Where, h: Bl.Where.is(l, y, cs, s, p)) -> {Shut(N.Lane.others(l, y, cs), Lk.Rule(n9, x, p)) == True{} : Bool}:
  match x s p h:
    case Ss.Fix{_, _, +max, _, _} S.Space{_, _, _, _, _, _} Bl.Where{_, _, +ks, +w, _, _} Tuple{_, Tuple{+e, _}}:
      +q = Gv9.rule(Hk.Wd(w, ks, max, n9))
      +a = {none.not(Ck.Put.ok(q, 3n), low.no(w, ks, max, n9, 3n, bottom(w, ks, max, n9, 3n, {==}, {==}))) : {Bool.not(Ck.Put.ok(q, 3n)) == True{} : Bool}}
      +b = {none.not(Ck.Put.ok(q, 2n), low.no(w, ks, max, n9, 2n, bottom(w, ks, max, n9, 2n, {==}, {==}))) : {Bool.not(Ck.Put.ok(q, 2n)) == True{} : Bool}}
      K.and.i(Spot.shut(2n, q, 2n), Shut(N.Lane.apart(l, y, cs), q), K.and.i(Bool.not(Ck.Put.ok(q, 3n)), Spot.shut(1n, q, 2n), a, K.and.i(Bool.not(Ck.Put.ok(q, 2n)), True{}, b, {==})), all.in(N.Lane.apart(l, y, cs), w, ks, max, n9, (%e : Sh.Sub(_, ks); Sh.sub.refl(ks))))
