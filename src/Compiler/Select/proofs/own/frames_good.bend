# The frames of a call that are good for a heap
# =============================================
#
# As Frames.are_good of ../rel.bend and Call.is_good of ../sim_spec.bend. For a lane there are also the frames that waited at the start of the function: dp of them (Own.lane of ../../../Runtime/proofs/own_heap.bend). Made by handover/inside/own_good.py

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../Native/impl.bend as Nt
import ../../../Flow/impl.bend as Fl
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/proofs/lane_marked.bend as Mk
import ../../../Runtime/proofs/own_heap.bend as Ow
import ../rel.bend as Re
import ../sim_spec.bend as Ss

def Fms() -> Data:
  List<&2, Fl.Frame>

def Least(o: Ow.Own, +n: Nat) -> Bool:
  match o:
    case Ow.Own.all{}:
      True{}
    case Ow.Own.lane{_, _, _, _, _, _, _, _, +dp, _}:
      Nat.is_lt(dp, n)

def Frames.good(+o: Ow.Own, +fs: Fms()) -> Bool:
  Re.Frames.are_good(fs) && Least(o, 1n+List.length(&2, Fl.Frame, fs))

# a frame that gets its value is still there
def Way.good(+o: Ow.Own, w: Fl.Way, +fs: Fms()) -> Bool:
  match w:
    case Fl.Way.frame{}:
      Re.Frames.are_good(fs) && Least(o, 2n+List.length(&2, Fl.Frame, fs))
    case _:
      Frames.good(o, fs)

def Call.good(+o: Ow.Own, c: Ss.Call) -> Bool:
  match c:
    case Ss.Call.done{+v}:
      Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}) && Frames.good(o, Nil{})
    case Ss.Call.block{_, +w, +vs, +fs}:
      Ss.Way.suits(w, vs) && Re.Val.is_good(vs, Re.Place.held{}) && Way.good(o, w, fs)
    case Ss.Call.eval{+v, +fs}:
      Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}) && Frames.good(o, fs)
    case Ss.Call.apply{_, +f, p, +fs}:
      Fl.Val.is_term(f) && Re.Val.is_good(f, Re.Place.value{}) && Re.Val.is_good(p, Re.Place.value{}) && Frames.good(o, fs)
    case Ss.Call.call{_, _, +f, x, +fs}:
      Fl.Val.is_term(f) && Re.Val.is_good(f, Re.Place.value{}) && Re.Val.is_good(x, Re.Place.value{}) && Frames.good(o, fs)

def least.next(o: Ow.Own, +n: Nat, h: Ss.T(Least(o, n))) -> Ss.T(Least(o, 1n+n)):
  match o h:
    case Ow.Own.all{} _:
      {==}
    case Ow.Own.lane{_, _, _, _, _, _, _, _, +dp, _} h0:
      K.le.lt(dp, 1n+n, K.le.trans(1n+dp, n, 1n+n, K.lt.le(dp, n, h0), K.le.succ(n, n, K.le.refl(n))))

# LEMMAS: a frame more, and the parts of the first one
def push(+o: Ow.Own, +vs: Fl.Val, +fs: Fms(), a: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +g: Ss.T(Frames.good(o, fs))) -> Ss.T((Re.Val.is_good(vs, Re.Place.held{}) && Re.Frames.are_good(fs)) && Least(o, 2n+List.length(&2, Fl.Frame, fs))):
  K.and.i(Re.Val.is_good(vs, Re.Place.held{}) && Re.Frames.are_good(fs), Least(o, 2n+List.length(&2, Fl.Frame, fs)),
    K.and.i(Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), a, K.and.l(Re.Frames.are_good(fs), Least(o, 1n+List.length(&2, Fl.Frame, fs)), g)), least.next(o, 1n+List.length(&2, Fl.Frame, fs), K.and.r(Re.Frames.are_good(fs), Least(o, 1n+List.length(&2, Fl.Frame, fs)), g)))

def vals(+o: Ow.Own, +vs: Fl.Val, +fs: Fms(), g: Ss.T((Re.Val.is_good(vs, Re.Place.held{}) && Re.Frames.are_good(fs)) && Least(o, 2n+List.length(&2, Fl.Frame, fs)))) -> Ss.T(Re.Val.is_good(vs, Re.Place.held{})):
  K.and.l(Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), K.and.l(Re.Val.is_good(vs, Re.Place.held{}) && Re.Frames.are_good(fs), Least(o, 2n+List.length(&2, Fl.Frame, fs)), g))

def give(+o: Ow.Own, +vs: Fl.Val, +fs: Fms(), +g: Ss.T((Re.Val.is_good(vs, Re.Place.held{}) && Re.Frames.are_good(fs)) && Least(o, 2n+List.length(&2, Fl.Frame, fs)))) -> Ss.T(Way.good(o, Fl.Way.frame{}, fs)):
  K.and.i(Re.Frames.are_good(fs), Least(o, 2n+List.length(&2, Fl.Frame, fs)), K.and.r(Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), K.and.l(Re.Val.is_good(vs, Re.Place.held{}) && Re.Frames.are_good(fs), Least(o, 2n+List.length(&2, Fl.Frame, fs)), g)),
    K.and.r(Re.Val.is_good(vs, Re.Place.held{}) && Re.Frames.are_good(fs), Least(o, 2n+List.length(&2, Fl.Frame, fs)), g))

def ordinary(+o: Ow.Own, +fs: Fms(), g: Ss.T(Frames.good(o, fs))) -> Ss.T(Re.Frames.are_good(fs)):
  K.and.l(Re.Frames.are_good(fs), Least(o, 1n+List.length(&2, Fl.Frame, fs)), g)

def way.ordinary(+o: Ow.Own, w: Fl.Way, +fs: Fms(), g: Ss.T(Way.good(o, w, fs))) -> Ss.T(Re.Frames.are_good(fs)):
  match w:
    case Fl.Way.frame{}:
      K.and.l(Re.Frames.are_good(fs), Least(o, 2n+List.length(&2, Fl.Frame, fs)), g)
    case Fl.Way.run{}:
      ordinary(o, fs, g)
    case Fl.Way.exp{}:
      ordinary(o, fs, g)
    case Fl.Way.fun{_}:
      ordinary(o, fs, g)

def swap(+a: Bool, +b: Bool, +c: Bool, +g: Ss.T(a && b), f: Ss.T(b) -> Ss.T(c)) -> Ss.T(a && c):
  K.and.i(a, c, K.and.l(a, b, g), f(K.and.r(a, b, g)))

# LEMMA: such a call is good for the ordinary heap too
def plain(+o: Ow.Own, c: Ss.Call, g: Ss.T(Call.good(o, c))) -> Ss.T(Ss.Call.is_good(c)):
  match c:
    case Ss.Call.done{+v}:
      K.and.l(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}), Frames.good(o, Nil{}), g)
    case Ss.Call.block{_, +w, +vs, +fs}:
      swap(Ss.Way.suits(w, vs) && Re.Val.is_good(vs, Re.Place.held{}), Way.good(o, w, fs), Re.Frames.are_good(fs), g, h => way.ordinary(o, w, fs, h))
    case Ss.Call.eval{+v, +fs}:
      swap(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}), Frames.good(o, fs), Re.Frames.are_good(fs), g, h => ordinary(o, fs, h))
    case Ss.Call.apply{_, +f, +p, +fs}:
      swap(Fl.Val.is_term(f) && Re.Val.is_good(f, Re.Place.value{}) && Re.Val.is_good(p, Re.Place.value{}), Frames.good(o, fs), Re.Frames.are_good(fs), g, h => ordinary(o, fs, h))
    case Ss.Call.call{_, _, +f, +x, +fs}:
      swap(Fl.Val.is_term(f) && Re.Val.is_good(f, Re.Place.value{}) && Re.Val.is_good(x, Re.Place.value{}), Frames.good(o, fs), Re.Frames.are_good(fs), g, h => ordinary(o, fs, h))

# how many frames a tree has
def depth(fs: Fms()) -> {Mk.Depth(Re.Frames.tree(fs)) == 1n+List.length(&2, Fl.Frame, fs) : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{Fl.Frame{_, _}, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, Mk.Depth(Re.Frames.tree(rest)), 1n+List.length(&2, Fl.Frame, rest), depth(rest))

def fresh.at(o: Ow.Own, +h: Gc.Tree, +vs: Gc.Tree, +fs: Fms(), l: Ss.T(Least(o, 1n+List.length(&2, Fl.Frame, fs)))) -> Ow.Fresh.at(o, Gc.Tree.con{h, Gc.Tree.con{Re.Frames.tree(fs), vs}}):
  match o l:
    case Ow.Own.all{} _:
      Unit{}
    case Ow.Own.lane{_, _, _, _, _, _, _, _, +dp, _} l0:
      %Equal.sym(Nat, Mk.Depth(Re.Frames.tree(fs)), 1n+List.length(&2, Fl.Frame, fs), depth(fs)) : {Nat.is_eq(dp, _) == False{} : Bool}
      K.lt.ne(dp, 1n+List.length(&2, Fl.Frame, fs), l0)

# LEMMA: a frame on the frames fs is none of those that waited
def fresh(+o: Ow.Own, +h: Gc.Tree, +vs: Gc.Tree, +fs: Fms(), g: Ss.T(Frames.good(o, fs))) -> Ow.Fresh.at(o, Gc.Tree.con{h, Gc.Tree.con{Re.Frames.tree(fs), vs}}):
  fresh.at(o, h, vs, fs, K.and.r(Re.Frames.are_good(fs), Least(o, 1n+List.length(&2, Fl.Frame, fs)), g))
