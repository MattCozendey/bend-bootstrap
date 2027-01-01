# One cell holds one number of frames
# ===================================
#
# LEMMA same.len: two words that go to the same place hold as many frames.
# LEMMA apart: gs are the frames of a watched word x, one more than the b frames that waited below the call c. js are the frames of the next call, with the word w. When js has no more than b frames, or w is at another place than each watched word (Frames.new of handover/gaps/INSIDE.txt), w is at another place than x.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_sim.bend as Sm
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_now.bend as N
import ./lanes_halt_frames.bend as Hf
import ./lanes_place_fresh.bend as Fr

def Words() -> Data:
  List<&2, Nt.Wd>

def Len(fs: S.Frames()) -> Nat:
  List.length(&2, Fl.Frame, fs)

def ptr.of(+js: S.Frames(), +m: Words(), +new: H.Spots(), +old: H.Spots(), +shown: H.Spots(), +w: Nt.Wd, h: H.Points(Nt.Cell.frame{}, False{}, Fr.Body(js), m, new, old, shown, w)) -> Hf.Points(w):
  (+a, (+o, (+e, _))) = h
  (Nt.Cell.frame{}, (False{}, (a, (o, e))))

# a word that holds frames is a pointer
def points(js: S.Frames(), +m: Words(), +w: Nt.Wd, h: Fr.Held(js, m, w)) -> Hf.Points(w):
  match js h:
    case Nil{} Tuple{+new, Tuple{+old, Tuple{+shown, h}}}:
      ptr.of(Nil{}, m, new, old, shown, w, H.points(Nt.Cell.frame{}, False{}, Fr.Body(Nil{}), m, new, old, shown, w, h))
    case Con{Fl.Frame{+f, +vs}, +rest} Tuple{+new, Tuple{+old, Tuple{+shown, h}}}:
      ptr.of(Con{Fl.Frame{f, vs}, rest}, m, new, old, shown, w, H.points(Nt.Cell.frame{}, False{}, Fr.Body(Con{Fl.Frame{f, vs}, rest}), m, new, old, shown, w, h))

def none.held(+js: S.Frames(), +m: Words(), +w: Nt.Wd, +e: {w == Fr.None() : Nt.Wd}, h: Fr.Held(js, m, w)) -> Empty:
  Fr.none.not((%e : Hf.Points(_); points(js, m, w, h)))

def len.at(js: S.Frames(), gs: S.Frames(), +m: Words(), +w: Nt.Wd, h: Fr.Held(js, m, w), t: Fr.Held(gs, m, w)) -> {Len(js) == Len(gs) : Nat}:
  match js gs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+g, +gs}:
      Empty.absurd({0n == 1n+Len(gs) : Nat}, none.held(gs, m, N.Frame.next(m, w), Fr.under(Nil{}, m, w, h), Fr.under(Con{g, gs}, m, w, t)))
    case Con{+j, +js} Nil{}:
      Empty.absurd({1n+Len(js) == 0n : Nat}, none.held(js, m, N.Frame.next(m, w), Fr.under(Nil{}, m, w, t), Fr.under(Con{j, js}, m, w, h)))
    case Con{+j, +js} Con{+g, +gs}:
      Equal.cong(Nat, Nat, n => 1n+n, Len(js), Len(gs), len.at(js, gs, m, N.Frame.next(m, w), Fr.under(Con{j, js}, m, w, h), Fr.under(Con{g, gs}, m, w, t)))

def len.under(js: S.Frames(), gs: S.Frames(), +m: Words(), +u: Nt.Wd, +v: Nt.Wd, +e: {u == v : Nt.Wd}, h: Fr.Under(js, m, u), t: Fr.Under(gs, m, v)) -> {Len(js) == Len(gs) : Nat}:
  match js gs h t:
    case Nil{} Nil{} _ _:
      {==}
    case Nil{} Con{_, +gs} h t:
      Empty.absurd({0n == 1n+Len(gs) : Nat}, none.held(gs, m, v, Equal.trans(Nt.Wd, v, u, Fr.None(), Equal.sym(Nt.Wd, u, v, e), h), t))
    case Con{_, +js} Nil{} h t:
      Empty.absurd({1n+Len(js) == 0n : Nat}, none.held(js, m, u, Equal.trans(Nt.Wd, u, v, Fr.None(), e, t), h))
    case Con{_, +js} Con{_, +gs} h t:
      Equal.cong(Nat, Nat, n => 1n+n, Len(js), Len(gs), len.at(js, gs, m, v, (%e : Fr.Held(js, m, _); h), t))

# LEMMA
def same.len(+js: S.Frames(), +gs: S.Frames(), +m: Words(), +w: Nt.Wd, +x: Nt.Wd, s: Fr.Same(w, x), h: Fr.Held(js, m, w), t: Fr.Held(gs, m, x)) -> {Len(js) == Len(gs) : Nat}:
  len.under(js, gs, m, N.Frame.next(m, w), N.Frame.next(m, x), Fr.same.next(m, w, x, s), Fr.under(js, m, w, h), Fr.under(gs, m, x, t))

# The words of the watched frames
# -------------------------------

# the text of Frames.new, number 5 of handover/gaps/INSIDE.txt
def Apart(w: Nt.Wd, x: Nt.Wd) -> Data:
  match w x:
    case Nt.Wd.ptr{_, _, +a, _} Nt.Wd.ptr{_, _, +b, _}:
      {Nat.is_eq(a, b) == False{} : Bool}
    case _ _:
      Unit

def Lacks(xs: Words(), +w: Nt.Wd) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, rest}:
      Gc.And(Apart(w, x), Lacks(rest, w))

def none.apart(w: Nt.Wd) -> Apart(w, Nt.Wd.none{}):
  match w:
    case Nt.Wd.ptr{_, _, _, _}:
      Unit{}
    case Nt.Wd.ctor{_}:
      Unit{}
    case Nt.Wd.odd{_}:
      Unit{}
    case Nt.Wd.lab{_}:
      Unit{}
    case Nt.Wd.rfl{}:
      Unit{}
    case Nt.Wd.opq{}:
      Unit{}
    case Nt.Wd.nil{}:
      Unit{}
    case Nt.Wd.nat{_}:
      Unit{}
    case Nt.Wd.word{_, _}:
      Unit{}
    case Nt.Wd.u32{_}:
      Unit{}
    case Nt.Wd.fun{_}:
      Unit{}
    case Nt.Wd.exp{_}:
      Unit{}
    case Nt.Wd.none{}:
      Unit{}
    case Nt.Wd.hdr{_, _}:
      Unit{}
    case Nt.Wd.fwd{_}:
      Unit{}
    case Nt.Wd.adr{_}:
      Unit{}
    case Nt.Wd.num{_}:
      Unit{}
    case Nt.Wd.arr{_, _, _, _}:
      Unit{}
    case Nt.Wd.flat{_, _}:
      Unit{}
    case Nt.Wd.slot{_, _}:
      Unit{}
    case Nt.Wd.raw{_}:
      Unit{}

def At(xs: Words(), i: Nat) -> Nt.Wd:
  match xs i:
    case Nil{} _:
      Nt.Wd.none{}
    case Con{x, _} 0n:
      x
    case Con{_, rest} 1n+p:
      At(rest, p)

def apart.is(+w: Nt.Wd, +x: Nt.Wd, +t: Nt.Cell, +d: Bool, +a: Nat, +o: Bool, +t2: Nt.Cell, +d2: Bool, +b: Nat, +o2: Bool, +e1: {w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, +e2: {x == Nt.Wd.ptr{t2, d2, b, o2} : Nt.Wd}, +h: Apart(w, x), +e: {Sm.ptr.adr(w) == Sm.ptr.adr(x) : Nat}) -> Empty:
  +h1 = {(%e1 : Apart(_, x); h) : Apart(Nt.Wd.ptr{t, d, a, o}, x)}
  +h2 = {(%e2 : Apart(Nt.Wd.ptr{t, d, a, o}, _); h1) : {Nat.is_eq(a, b) == False{} : Bool}}
  +g1 = {(%e1 : {Sm.ptr.adr(_) == Sm.ptr.adr(x) : Nat}; e) : {a == Sm.ptr.adr(x) : Nat}}
  +g2 = {(%e2 : {a == Sm.ptr.adr(_) : Nat}; g1) : {a == b : Nat}}
  K.ft(Empty, Equal.trans(Bool, True{}, Nat.is_eq(a, a), False{}, Equal.sym(Bool, Nat.is_eq(a, a), True{}, K.eq.refl(a)), (%Equal.sym(Nat, a, b, g2) : {Nat.is_eq(a, _) == False{} : Bool}; h2)))

def apart.not(+w: Nt.Wd, +x: Nt.Wd, +h: Apart(w, x), s: Fr.Same(w, x)) -> Empty:
  (((+t, (+d, (+a, (+o, +e1)))), (+t2, (+d2, (+b, (+o2, +e2))))), +e) = s
  apart.is(w, x, t, d, a, o, t2, d2, b, o2, e1, e2, h, e)

def lacks.at(xs: Words(), i: Nat, +w: Nt.Wd, h: Lacks(xs, w)) -> Apart(w, At(xs, i)):
  match xs i h:
    case Nil{} _ _:
      none.apart(w)
    case Con{_, _} 0n Tuple{a, _}:
      a
    case Con{_, rest} 1n+p Tuple{_, r}:
      lacks.at(rest, p, w, r)

def irr(n: Nat, h: Gc.Le(1n+n, n)) -> Empty:
  match n:
    case 0n:
      K.ff(Empty, h)
    case 1n+p:
      irr(p, h)

# LEMMA
def apart(+js: S.Frames(), +gs: S.Frames(), +b: Nat, +i: Nat, +xs: Words(), +m: Words(), +w: Nt.Wd, +n: {Len(gs) == 1n+b : Nat}, h: Fr.Held(js, m, w), t: Fr.Held(gs, m, At(xs, i)), f: Gc.Alt(Gc.Le(Len(js), b), Lacks(xs, w)), +s: Fr.Same(w, At(xs, i))) -> Empty:
  match f:
    case Inl{+le}:
      irr(b, (%Equal.trans(Nat, Len(js), Len(gs), 1n+b, same.len(js, gs, m, w, At(xs, i), s, h, t), n) : Gc.Le(_, b); le))
    case Inr{g}:
      apart.not(w, At(xs, i), lacks.at(xs, i, w, g), s)
