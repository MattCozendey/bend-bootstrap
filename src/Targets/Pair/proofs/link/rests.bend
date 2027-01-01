# A role waits for something else
# ===============================
#
# What each question of the invariant says of a side after its last word.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../link.bend as L
import ../../role.bend as Ro
import ./inv.bend as I

def runs(s: L.Side) -> {L.Side.runs(L.Side.with_runs(s, False{})) == False{} : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def and.no(b: Bool) -> {b && False{} == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def names(s: L.Side, -x: L.Wait, -m: L.Marks(), -f: L.Us(), -j: U32) -> {I.has(I.Wait.names(L.Side.wait(L.Side.rests(s, x, m, f))), j) == I.has(I.Wait.names(x), j) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def wakes(s: L.Side, -x: L.Wait, -m: L.Marks(), -f: L.Us(), -j: U32) -> {I.has(I.Wait.wakes(L.Side.wait(L.Side.rests(s, x, m, f))), j) == I.has(I.Wait.wakes(x), j) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def user(s: L.Side, -x: L.Wait, -m: L.Marks(), -f: L.Us()) -> {I.is_user(L.Side.wait(L.Side.rests(s, x, m, f))) == I.is_user(x) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def awaits(s: L.Side, -x: L.Wait, -m: L.Marks(), -f: L.Us(), -j: U32) -> {L.Dict.has(~Unit, L.Side.awaits(L.Side.rests(s, x, m, f)), j) == L.Dict.has(~Unit, m, j) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def first(s: L.Side, -x: L.Wait, -m: L.Marks(), -f: L.Us(), -j: U32) -> {I.has(L.Side.first(L.Side.rests(s, x, m, f)), j) == I.has(f, j) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

# The step is taken in, and nothing is waited for
# -----------------------------------------------

def quit.runs(s: L.Side) -> {L.Side.runs(L.Side.with_wait(L.Side.with_runs(s, False{}), L.Wait.none{})) == False{} : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def quit.names(s: L.Side, -j: U32) -> {I.has(I.Wait.names(L.Side.wait(L.Side.with_wait(L.Side.with_runs(s, False{}), L.Wait.none{}))), j) == False{} : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def quit.wakes(s: L.Side, -j: U32) -> {I.has(I.Wait.wakes(L.Side.wait(L.Side.with_wait(L.Side.with_runs(s, False{}), L.Wait.none{}))), j) == False{} : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def quit.user(s: L.Side) -> {I.is_user(L.Side.wait(L.Side.with_wait(L.Side.with_runs(s, False{}), L.Wait.none{}))) == False{} : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
