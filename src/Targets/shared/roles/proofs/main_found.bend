# roles: the functions that a main has for its messages
# =====================================================
#
# Ms.Main.built says that all functions of Ma.Role.funs are in the program of a main. Here is each one that an offer and a wait need.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../names.bend as Nm
import ../block.bend as Bl
import ../codec.bend as Cd
import ../collect.bend as Co
import ../pays.bend as Py
import ../slots.bend as Ss
import ../main.bend as Ma
import ./slots_run.bend as R
import ./message_fields.bend as Mf

def con.join(+u: Nt.Fn, +n: Nat, +c: Nt.Ins, +rest: List<&2, Nt.Fun>, +fs: R.Funs(), +ys: List<&2, Nt.Fun>, +e: {Nt.Fun.find(fs, u) == Some{Nt.Fun{u, n, c}} : Maybe<&2, Nt.Fun>}, h: Gc.And(Gc.Funs.in(rest, fs), Gc.Funs.in(ys, fs))) -> Gc.And(Gc.Funs.in(Con{Nt.Fun{u, n, c}, rest}, fs), Gc.Funs.in(ys, fs)):
  (a, b) = h
  ((e, a), b)

def con.in(f: Nt.Fun, +rest: List<&2, Nt.Fun>, +fs: R.Funs(), +ys: List<&2, Nt.Fun>, h: Gc.Funs.in(Con{f, List.append(&2, Nt.Fun, rest, ys)}, fs), more: Gc.Funs.in(List.append(&2, Nt.Fun, rest, ys), fs) -> Gc.And(Gc.Funs.in(rest, fs), Gc.Funs.in(ys, fs))) -> Gc.And(Gc.Funs.in(Con{f, rest}, fs), Gc.Funs.in(ys, fs)):
  match f h:
    case Nt.Fun{+u, +n, +c} Tuple{+e, h}:
      con.join(u, n, c, rest, fs, ys, e, more(h))

# FACT: two lists of functions
def funs.cut(xs: List<&2, Nt.Fun>, +ys: List<&2, Nt.Fun>, +fs: R.Funs(), h: Gc.Funs.in(List.append(&2, Nt.Fun, xs, ys), fs)) -> Gc.And(Gc.Funs.in(xs, fs), Gc.Funs.in(ys, fs)):
  match xs:
    case Nil{}:
      (Unit{}, h)
    case Con{+f, +rest}:
      con.in(f, rest, fs, ys, h, g => funs.cut(rest, ys, fs, g))

def one.of(-a: Data, h: Gc.And(a, Unit)) -> a:
  (x, _) = h
  x

def IsOffer(+b: Nat, +bs: Nat, +y: Rt.Layout, +pays: Py.Pays, +n: Nat, +fs: R.Funs()) -> Data:
  {Nt.Fun.find(fs, Nt.Fn.rt{Ma.Code.offer(b, n, bs)}) == Some{Ma.Fun.offer(b, bs, y, pays, n)} : Maybe<&2, Nt.Fun>}

def offer.pick(t: Bool, +n: Nat, +m: Nat, +b: Nat, +bs: Nat, +y: Rt.Layout, +pays: Py.Pays, +fs: R.Funs(), +e: {Nat.is_eq(n, m) == t : Bool}, +lt: Gc.Le(1n+n, 1n+m), last: IsOffer(b, bs, y, pays, m, fs), more: Gc.Le(1n+n, m) -> IsOffer(b, bs, y, pays, n, fs)) -> IsOffer(b, bs, y, pays, n, fs):
  match t:
    case True{}:
      %Equal.sym(Nat, n, m, K.eq.nat(n, m, e)) : IsOffer(b, bs, y, pays, _, fs)
      last
    case False{}:
      more(K.lt.le(n, m, K.lt.before(n, m, K.le.lt(n, 1n+m, lt), e)))

def offers.last(+k: Nat, +m: Nat, +b: Nat, +bs: Nat, +y: Rt.Layout, +pays: Py.Pays, +fs: R.Funs(), +n: Nat, +lt: Gc.Le(1n+n, 1n+m), h: Gc.And(Gc.Funs.in(Ma.Funs.offers(m, b, bs, y, pays), fs), Gc.Funs.in([Ma.Fun.offer(b, bs, y, pays, m)], fs)), more: Gc.Funs.in(Ma.Funs.offers(m, b, bs, y, pays), fs) -> Gc.Le(1n+n, m) -> IsOffer(b, bs, y, pays, n, fs)) -> IsOffer(b, bs, y, pays, n, fs):
  (a, (e, _)) = h
  offer.pick(Nat.is_eq(n, m), n, m, b, bs, y, pays, fs, {==}, lt, e, more(a))

# FACT: there is an offer for each number of words below k
def offers.at(k: Nat, +n: Nat, +b: Nat, +bs: Nat, +y: Rt.Layout, +pays: Py.Pays, +fs: R.Funs(), +lt: Gc.Le(1n+n, k), h: Gc.Funs.in(Ma.Funs.offers(k, b, bs, y, pays), fs)) -> IsOffer(b, bs, y, pays, n, fs):
  match k lt:
    case 0n lt:
      K.ff(IsOffer(b, bs, y, pays, n, fs), lt)
    case 1n+(+m) +lt:
      offers.last(m, m, b, bs, y, pays, fs, n, lt, funs.cut(Ma.Funs.offers(m, b, bs, y, pays), [Ma.Fun.offer(b, bs, y, pays, m)], fs, h), g => l => offers.at(m, n, b, bs, y, pays, fs, l, g))

# what the messages of a main need
def Found(+b: Nat, +bs: Nat, +y: Rt.Layout, +pays: Py.Pays, +a: Nat, +c: Nat, +blocks: List<&2, Nt.Fun>, +fs: R.Funs()) -> Data:
  Gc.And({Nt.Fun.find(fs, Nt.Fn.rt{Ma.Code.levels(b)}) == Some{Ma.Fun.levels(b)} : Maybe<&2, Nt.Fun>}, Gc.And({Nt.Fun.find(fs, Nt.Fn.rt{Ma.Code.join(b)}) == Some{Ma.Fun.join(b, y, Ss.Slots{a, c})} : Maybe<&2, Nt.Fun>},
    Gc.And({Nt.Fun.find(fs, Nt.Fn.rt{Ss.Code.put(Ma.Code.slots(b))}) == Some{Ss.Fun.put(Ma.Code.slots(b), Ss.Slots{a, c})} : Maybe<&2, Nt.Fun>}, Gc.And(Mf.Writes(Ma.Code.codec(b), fs), Gc.And(Gc.Funs.in(blocks, fs), Gc.Funs.in(Ma.Funs.offers(Ma.Args.most(), b, bs, y, pays), fs))))))

def found.tail(-p1: Data, -p2: Data, -p3: Data, -p4: Data, +blocks: List<&2, Nt.Fun>, +os: List<&2, Nt.Fun>, +fs: R.Funs(), one: p1, two: p2, three: p3, four: p4, h: Gc.Funs.in(List.append(&2, Nt.Fun, blocks, os), fs)) ->
  Gc.And(p1, Gc.And(p2, Gc.And(p3, Gc.And(p4, Gc.And(Gc.Funs.in(blocks, fs), Gc.Funs.in(os, fs)))))):
  (one, (two, (three, (four, funs.cut(blocks, os, fs, h)))))

# FACT: a main has them
def found(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +a: Nat, +c: Nat, +y0: Rt.Layout, +ns: Nm.Names, +bs: Nat, +eb: {List.length(&2, Nt.Fun, Bl.Block.funs(Ma.Code.block(b), ns, Bl.No())) == bs : Nat}, +fs: R.Funs(),
  h: Gc.Funs.in(Ma.Role.funs(b, y, pays, Ss.Slots{a, c}, Co.Collect.funs(Ma.Code.collect(b), y0), Bl.Block.funs(Ma.Code.block(b), ns, Bl.No())), fs)) -> Found(b, bs, y, pays, a, c, Bl.Block.funs(Ma.Code.block(b), ns, Bl.No()), fs):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{lev, Tuple{join, Tuple{_, Tuple{_, Tuple{put, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{fw, more}}}}}}}}}}}}}}}}:
      %eb : Found(b, _, y, pays, a, c, Bl.Block.funs(Ma.Code.block(b), ns, Bl.No()), fs)
      found.tail({Nt.Fun.find(fs, Nt.Fn.rt{Ma.Code.levels(b)}) == Some{Ma.Fun.levels(b)} : Maybe<&2, Nt.Fun>}, {Nt.Fun.find(fs, Nt.Fn.rt{Ma.Code.join(b)}) == Some{Ma.Fun.join(b, y, Ss.Slots{a, c})} : Maybe<&2, Nt.Fun>},
        {Nt.Fun.find(fs, Nt.Fn.rt{Ss.Code.put(Ma.Code.slots(b))}) == Some{Ss.Fun.put(Ma.Code.slots(b), Ss.Slots{a, c})} : Maybe<&2, Nt.Fun>}, Mf.Writes(Ma.Code.codec(b), fs), Bl.Block.funs(Ma.Code.block(b), ns, Bl.No()),
        Ma.Funs.offers(Ma.Args.most(), b, List.length(&2, Nt.Fun, Bl.Block.funs(Ma.Code.block(b), ns, Bl.No())), y, pays), fs, lev, join, put, fw, more)

# Each of them
# ------------

def found.levels(+b: Nat, +bs: Nat, +y: Rt.Layout, +pays: Py.Pays, +a: Nat, +c: Nat, +blocks: List<&2, Nt.Fun>, +fs: R.Funs(), h: Found(b, bs, y, pays, a, c, blocks, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Ma.Code.levels(b)}) == Some{Ma.Fun.levels(b)} : Maybe<&2, Nt.Fun>}:
  (x, _) = h
  x

def found.join(+b: Nat, +bs: Nat, +y: Rt.Layout, +pays: Py.Pays, +a: Nat, +c: Nat, +blocks: List<&2, Nt.Fun>, +fs: R.Funs(), h: Found(b, bs, y, pays, a, c, blocks, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Ma.Code.join(b)}) == Some{Ma.Fun.join(b, y, Ss.Slots{a, c})} : Maybe<&2, Nt.Fun>}:
  (_, (x, _)) = h
  x

def found.put(+b: Nat, +bs: Nat, +y: Rt.Layout, +pays: Py.Pays, +a: Nat, +c: Nat, +blocks: List<&2, Nt.Fun>, +fs: R.Funs(), h: Found(b, bs, y, pays, a, c, blocks, fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Ss.Code.put(Ma.Code.slots(b))}) == Some{Ss.Fun.put(Ma.Code.slots(b), Ss.Slots{a, c})} : Maybe<&2, Nt.Fun>}:
  (_, (_, (x, _))) = h
  x

def found.write(+b: Nat, +bs: Nat, +y: Rt.Layout, +pays: Py.Pays, +a: Nat, +c: Nat, +blocks: List<&2, Nt.Fun>, +fs: R.Funs(), h: Found(b, bs, y, pays, a, c, blocks, fs)) -> Mf.Writes(Ma.Code.codec(b), fs):
  (_, (_, (_, (x, _)))) = h
  x

def found.blocks(+b: Nat, +bs: Nat, +y: Rt.Layout, +pays: Py.Pays, +a: Nat, +c: Nat, +blocks: List<&2, Nt.Fun>, +fs: R.Funs(), h: Found(b, bs, y, pays, a, c, blocks, fs)) -> Gc.Funs.in(blocks, fs):
  (_, (_, (_, (_, (x, _))))) = h
  x

def found.offer(+b: Nat, +bs: Nat, +y: Rt.Layout, +pays: Py.Pays, +a: Nat, +c: Nat, +blocks: List<&2, Nt.Fun>, +fs: R.Funs(), +n: Nat, +lt: Gc.Le(1n+n, Ma.Args.most()), h: Found(b, bs, y, pays, a, c, blocks, fs)) -> IsOffer(b, bs, y, pays, n, fs):
  (_, (_, (_, (_, (_, x))))) = h
  offers.at(Ma.Args.most(), n, b, bs, y, pays, fs, lt, x)
