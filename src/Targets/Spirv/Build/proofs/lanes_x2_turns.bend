# X2: the laws of the lanes for a dispatch between two turns
# ==========================================================
#
# LAW turns: Turns.law of ./lanes_x2_begun.bend, from First.law of ./lanes_boots_turn.bend (`first` of ./lanes_boots_mids.bend gives it from Call.law) and Lane.law of ./lanes_lane.bend, which each other lane uses once. So Boots.law of ./lanes_x2_laws.bend has these premises and Boots.memory.law

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ./lanes_main.bend as M
import ./lanes_lane.bend as L
import ./lanes_bridge.bend as Bg
import ./lanes_boots_turn.bend as Tu
import ./lanes_boots_mids.bend as Mi
import ./lanes_x2.bend as X
import ./lanes_x2_laws.bend as Lw
import ./lanes_x2_legal.bend as Lg
import ./lanes_x2_limit.bend as Li
import ./lanes_x2_begun.bend as Be

def Lane.copies(k: Nat) -> Type:
  match k:
    case 0n:
      Unit
    case 1n+p:
      L.Lane.law() & Lane.copies(p)

def one(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Lw.Legal(z, s)) -> M.Right(X.Turn.of(z, s, r, e, w)):
  Lg.right(Li.bound(), z, s, r, e, w, l)

def rights(k: Nat, +z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Lw.Legal(z, s)) -> L.Rights(k, X.Turn.of(z, s, r, e, w)):
  match k:
    case 0n:
      Unit{}
    case 1n+p:
      (one(z, s, r, e, w, l), rights(p, z, s, r, e, w, l))

def rights.first(k: Nat, +z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Lw.Legal(z, s)) -> M.Rights(k, X.Turn.of(z, s, r, e, w)):
  match k:
    case 0n:
      Unit{}
    case 1n+p:
      (one(z, s, r, e, w, l), rights.first(p, z, s, r, e, w, l))

def lanes(n: Nat, +z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +l: Lw.Legal(z, s), laws: Lane.copies(n)) -> Tu.Lanes(n, X.Turn.of(z, s, r, e, w), d):
  match n laws:
    case 0n _:
      Unit{}
    case 1n+p Tuple{a, b}:
      ((a, rights(3n+M.Disp.k(d), z, s, r, e, w, l)), lanes(p, z, s, r, e, w, d, l, b))

def rests(n: Nat) -> M.Rest.laws(n):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      (Bg.rest(), rests(p))

# LAW: Turns.law of ./lanes_x2_begun.bend
def turns(calls: Mi.Call.law(), copies: @+k: Nat -> Lane.copies(k)) -> Be.Turns.law():
  +z => +s => +r => +e => +w => +d => +l =>
    ((Mi.first(calls), (rights.first(3n+M.Disp.k(d), z, s, r, e, w, l), rights.first(3n+M.Disp.k(d), z, s, r, e, w, l))), (lanes(Nat.sub(w, 1n), z, s, r, e, w, d, l, copies(Nat.sub(w, 1n))), rests(Nat.sub(M.Disp.n(d), w))))

# LAW: Boots.law of ./lanes_x2_laws.bend
def boots(calls: Mi.Call.law(), copies: @+k: Nat -> Lane.copies(k), memory: Be.Boots.memory.law()) -> Lw.Boots.law():
  Be.boots(turns(calls, copies), memory)
