# The side of a role that ended
# =============================
#
# Written by mkdie.py: what each question gets of it.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I

def dead(s: L.Side) -> {L.Side.is_dead(L.Side.end(s)) == True{} : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def none.Ce(s: L.Side, -k: U32, -j: U32) -> {I.is_at(Tr.Tree.get(~U32, L.View.cells(L.Side.view(L.Side.end(s))), k), j) == False{} : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def none.Ha(s: L.Side, -k: U32, -j: U32) -> {I.is_at(Tr.Tree.get(~U32, L.View.has(L.Side.view(L.Side.end(s))), k), j) == False{} : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def none.Ky(s: L.Side, -k: U32, -j: U32) -> {I.is_at(Tr.Tree.get(~U32, L.Side.keys(L.Side.end(s)), k), j) == False{} : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def none.Aws(s: L.Side, -k: U32) -> {L.Dict.has(~Unit, L.Side.awaits(L.Side.end(s)), k) == False{} : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def none.Nr(s: L.Side, -k: U32) -> {L.Dict.has(~Unit, L.Side.near(L.Side.end(s)), k) == False{} : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def none.Fs(s: L.Side, -k: U32) -> {I.has(L.Side.first(L.Side.end(s)), k) == False{} : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def none.Qa(s: L.Side, -k: U32) -> {I.in_queue(I.answers(L.Side.news(L.Side.end(s))), k) == False{} : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def none.Qs(s: L.Side, -k: U32) -> {I.in_queue(I.submits(L.Side.news(L.Side.end(s))), k) == False{} : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def none.Qc(s: L.Side, -k: U32) -> {I.in_queue(I.cancels(L.Side.news(L.Side.end(s))), k) == False{} : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def none.Nm(s: L.Side, -k: U32) -> {I.has(I.Wait.names(L.Side.wait(L.Side.end(s))), k) == False{} : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def none.Wak(s: L.Side, -k: U32) -> {I.has(I.Wait.wakes(L.Side.wait(L.Side.end(s))), k) == False{} : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def none.Wu(s: L.Side) -> {I.is_user(L.Side.wait(L.Side.end(s))) == False{} : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def none.Wd(s: L.Side) -> {Maybe.is_some(&2, Ro.Say<L.Body>, L.Side.user(L.Side.end(s))) == False{} : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def none.Rn(s: L.Side) -> {L.Side.runs(L.Side.end(s)) == False{} : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def keep.Tk(s: L.Side, -k: U32, -j: U32) -> {I.is_at(Tr.Tree.get(~U32, L.Side.open(L.Side.end(s)), k), j) == I.is_at(Tr.Tree.get(~U32, L.Side.open(s), k), j) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def keep.Wk(s: L.Side, -k: U32) -> {L.Dict.has(~Unit, L.Side.work(L.Side.end(s)), k) == L.Dict.has(~Unit, L.Side.work(s), k) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
