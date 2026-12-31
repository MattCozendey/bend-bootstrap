# The number of a pair has a bound
# ================================
#
# Bound of pair_last.bend for the number of pair_falls.bend: the calls of the outside are among the turns of all calls, and the free numbers bound those (dues.bend).

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./rows.bend as R
import ./row_start.bend as Rw
import ./sizes.bend as Sz
import ./dues.bend as Du
import ./outs.bend as Tu
import ./held.bend as H
import ./finds.bend as Fi
import ./says_law.bend as Sl
import ./launch_size.bend as Ls
import ./pair_last.bend as Pt
import ./pair_falls.bend as Pf

def runs(r: L.Runs) -> Tu.Le(Tu.Runs.out(r), Sz.Runs.turns(r)):
  match r:
    case L.Runs.none{}:
      {==}
    case L.Runs.new{L.Who.one{}}:
      {==}
    case L.Runs.new{L.Who.two{}}:
      {==}
    case L.Runs.new{L.Who.out{}}:
      {==}
    case L.Runs.at{L.Who.one{}}:
      {==}
    case L.Runs.at{L.Who.two{}}:
      {==}
    case L.Runs.at{L.Who.out{}}:
      {==}
    case L.Runs.stop{L.Who.one{}}:
      {==}
    case L.Runs.stop{L.Who.two{}}:
      {==}
    case L.Runs.stop{L.Who.out{}}:
      {==}

def call(+n: U32, x: L.Call) -> Tu.Le(Tu.Call.out(n, x), Sz.Call.turns(n, x)):
  match x:
    case L.Call{_, L.Who.out{}, _, _, _, True{}, +r, _, _, _}:
      Tu.add.le(I.one_if(True{}), Tu.Runs.out(r), I.one_if(True{}), Sz.Runs.turns(r), {==}, runs(r))
    case L.Call{_, L.Who.out{}, _, _, _, False{}, +r, _, _, _}:
      Tu.add.le(I.one_if(False{}), Tu.Runs.out(r), I.one_if(False{}), Sz.Runs.turns(r), {==}, runs(r))
    case L.Call{_, L.Who.one{}, _, _, _, True{}, +r, _, _, _}:
      Tu.add.le(I.one_if(False{}), Tu.Runs.out(r), I.one_if(True{}), Sz.Runs.turns(r), {==}, runs(r))
    case L.Call{_, L.Who.one{}, _, _, _, False{}, +r, _, _, _}:
      Tu.add.le(I.one_if(False{}), Tu.Runs.out(r), I.one_if(False{}), Sz.Runs.turns(r), {==}, runs(r))
    case L.Call{_, L.Who.two{}, _, _, _, True{}, +r, _, _, _}:
      Tu.add.le(I.one_if(False{}), Tu.Runs.out(r), I.one_if(True{}), Sz.Runs.turns(r), {==}, runs(r))
    case L.Call{_, L.Who.two{}, _, _, _, False{}, +r, _, _, _}:
      Tu.add.le(I.one_if(False{}), Tu.Runs.out(r), I.one_if(False{}), Sz.Runs.turns(r), {==}, runs(r))

def calls(t: L.Dict(L.Call), +n: U32) -> Tu.Le(I.sum(~L.Call, ~Tu.Call.out, t, n), I.sum(~L.Call, ~Sz.Call.turns, t, n)):
  match t:
    case Tr.Tree.none{}:
      {==}
    case Tr.Tree.node{None{}, +lo, +hi}:
      Tu.add.le(I.sum(~L.Call, ~Tu.Call.out, lo, n), I.sum(~L.Call, ~Tu.Call.out, hi, n), I.sum(~L.Call, ~Sz.Call.turns, lo, n), I.sum(~L.Call, ~Sz.Call.turns, hi, n), calls(lo, n), calls(hi, n))
    case Tr.Tree.node{Some{+x}, +lo, +hi}:
      Tu.add.le(Tu.Call.out(n, x), Nat.add(I.sum(~L.Call, ~Tu.Call.out, lo, n), I.sum(~L.Call, ~Tu.Call.out, hi, n)), Sz.Call.turns(n, x), Nat.add(I.sum(~L.Call, ~Sz.Call.turns, lo, n), I.sum(~L.Call, ~Sz.Call.turns, hi, n)), call(n, x),
        Tu.add.le(I.sum(~L.Call, ~Tu.Call.out, lo, n), I.sum(~L.Call, ~Tu.Call.out, hi, n), I.sum(~L.Call, ~Sz.Call.turns, lo, n), I.sum(~L.Call, ~Sz.Call.turns, hi, n), calls(lo, n), calls(hi, n)))

# LAW: what the outside has is a part of the turns
def turns(+l: L.Link) -> Tu.Le(Tu.of(l), Sz.turns(l)):
  calls(L.Link.calls(l), 0)

# The bound
# ---------

# n: more than each number
def most(+n: Nat) -> Nat:
  H.order(n, Nat.mul(4n, n), n, 1n)

def same() -> {Du.numbers() == H.top() : Nat}:
  {==}

def few(+l: L.Link, h: W.Counts(l)) -> Tu.Le(Tu.of(l), Nat.mul(4n, H.top())):
  %same() : Tu.Le(Tu.of(l), Nat.mul(4n, _))
  K.le.trans(Tu.of(l), Sz.turns(l), Nat.mul(4n, Du.numbers()), turns(l), Du.turns.limit(l, h))

# The bound is a number that is too large to write down. So it has a name here
def rank.of(+n: Nat, +w: Nat, +b: Nat, +z: Nat, h: Tu.Le(w, Nat.mul(4n, n)), +g: Tu.Le(b, n), i: Tu.Le(z, 1n)) -> Tu.Le(H.order(n, w, b, z), most(n)):
  H.order.most(n, w, Nat.mul(4n, n), b, z, h, g, i)

def rank.is(+w: Bool, +l: L.Link) -> {H.order(H.top(), Tu.of(l), H.of(l), Pf.bit(w || Fi.Finds(l))) == Pf.rank(w, l) : Nat}:
  {==}

# LAW
def rank(+w: Bool, +l: L.Link, h: W.Counts(l)) -> Tu.Le(Pf.rank(w, l), most(H.top())):
  %rank.is(w, l) : Tu.Le(_, most(H.top()))
  rank.of(H.top(), Tu.of(l), H.of(l), Pf.bit(w || Fi.Finds(l)), few(l, h), Pf.all(l), Pf.bit.most(w || Fi.Finds(l)))

def stands(+f: R.Fix, h: Sl.Stands(f)) -> W.Counts(R.Fix.l0(f)):
  match h:
    case Tuple{fl, _}:
      Ls.counts(R.Fix.l0(f), Rw.base(f), fl)

# LAW: between two steps
def starts(+w: Bool, +f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, h: Pt.Starts(f, a, b)) -> Tu.Le(Pf.rank(w, R.Fix.l0(f)), most(H.top())):
  match h:
    case Tuple{Tuple{st, _}, _}:
      rank(w, R.Fix.l0(f), stands(f, st))
