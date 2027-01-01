# A frame is none of the frames below it
# ======================================
#
# LEMMA strict: the word w holds the frames js. The word k frames down, with 1 <= k <= the number of js, goes to another place than w: the way down has an end.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/rel.bend as Rl
import ../../../../Compiler/Select/impl.bend as Sl
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_now.bend as N
import ./lanes_next_watch.bend as Nw
import ./lanes_rest_shown.bend as Sh
import ./lanes_halt_frames.bend as Hf
import ../../../../Compiler/Runtime/proofs/gc_sim.bend as Sm

def Words() -> Data:
  List<&2, Nt.Wd>

def None() -> Nt.Wd:
  Nt.Wd.none{}

# both words go to the same place
def Same(+v: Nt.Wd, +w: Nt.Wd) -> Data:
  Gc.And(Gc.And(Hf.Points(v), Hf.Points(w)), {Sm.ptr.adr(v) == Sm.ptr.adr(w) : Nat})

def same.next(+m: Words(), +v: Nt.Wd, +w: Nt.Wd, h: Same(v, w)) -> {N.Frame.next(m, v) == N.Frame.next(m, w) : Nt.Wd}:
  ((pv, pw), e) = h
  Equal.trans(Nt.Wd, N.Frame.next(m, v), Nt.Mem.get(m, 1n+Sm.ptr.adr(v)), N.Frame.next(m, w), Hf.next.is(m, v, pv), Equal.trans(Nt.Wd, Nt.Mem.get(m, 1n+Sm.ptr.adr(v)), Nt.Mem.get(m, 1n+Sm.ptr.adr(w)), N.Frame.next(m, w),
    Equal.cong(Nat, Nt.Wd, x => Nt.Mem.get(m, 1n+x), Sm.ptr.adr(v), Sm.ptr.adr(w), e), Equal.sym(Nt.Wd, N.Frame.next(m, w), Nt.Mem.get(m, 1n+Sm.ptr.adr(w)), Hf.next.is(m, w, pw))))

def Is.ptr(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.ptr{_, _, _, _}:
      True{}
    case _:
      False{}

def none.not(h: Hf.Points(None())) -> Empty:
  (+t, (+d, (+a, (+o, +e)))) = h
  K.ff(Empty, Equal.cong(Nt.Wd, Bool, x => Is.ptr(x), None(), Nt.Wd.ptr{t, d, a, o}, e))

# The end of the way down
# -----------------------

def Held(+js: S.Frames(), +m: Words(), +w: Nt.Wd) -> Data:
  Hp.Ex(H.Spots(), new => Hp.Ex(H.Spots(), old => Hp.Ex(H.Spots(), shown => S.Holds.at(Rl.Frames.tree(js), m, new, old, shown, Gc.At.word{w}))))

def Body(js: S.Frames()) -> Gc.Tree:
  match js:
    case Nil{}:
      Rl.Pair.trees(Gc.Tree.leaf{Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}}}, Gc.Tree.leaf{None()})
    case Con{Fl.Frame{f, +vs}, rest}:
      Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(vs), f}}, Gc.Tree.con{Rl.Frames.tree(rest), Rl.Val.tree(vs, True{})}}

# the word below: none below the last frame, and else it holds the frames below
def Under(js: S.Frames(), +m: Words(), +w: Nt.Wd) -> Data:
  match js:
    case Nil{}:
      {w == None() : Nt.Wd}
    case Con{_, +rest}:
      Held(rest, m, w)

def under.list(js: S.Frames(), +m: Words(), +new: H.Spots(), +old: H.Spots(), +shown: H.Spots(), +a: Nat, h: S.Holds.at(Body(js), m, new, old, shown, Gc.At.list{a})) -> Under(js, m, Nt.Mem.get(m, 1n+a)):
  match js h:
    case Nil{} Tuple{_, Tuple{Tuple{+e, _}, _}}:
      Equal.sym(Nt.Wd, None(), Nt.Mem.get(m, 1n+a), e)
    case Con{Fl.Frame{_, _}, _} Tuple{_, Tuple{t, _}}:
      (new, (old, (shown, t)))

def under.leaves(js: S.Frames(), +m: Words(), +a: Nat, h: Gc.Holds.leaves(Body(js), m, a)) -> Under(js, m, Nt.Mem.get(m, 1n+a)):
  match js h:
    case Nil{} Tuple{_, Tuple{_, Tuple{+e, _}}}:
      Equal.sym(Nt.Wd, None(), Nt.Mem.get(m, 1n+a), e)
    case Con{Fl.Frame{_, +vs}, +rest} Tuple{_, Tuple{_, t}}:
      Empty.absurd(Under(Con{Fl.Frame{Nt.Fn.rt{Sl.Rt.done()}, vs}, rest}, m, Nt.Mem.get(m, 1n+a)), Sh.no.leaf(rest, Rl.Val.tree(vs, True{}), m, 1n+a, t))

def under.at(+js: S.Frames(), +m: Words(), +new: H.Spots(), +old: H.Spots(), +shown: H.Spots(), +w: Nt.Wd, h: H.Points(Nt.Cell.frame{}, False{}, Body(js), m, new, old, shown, w)) -> Under(js, m, N.Frame.next(m, w)):
  match h:
    case Tuple{+a, Tuple{+o, Tuple{+e, Tuple{_, Tuple{_, Inl{Tuple{_, t}}}}}}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, o}, e) : Under(js, m, N.Frame.next(m, _))
      under.list(js, m, new, old, shown, a, t)
    case Tuple{+a, Tuple{+o, Tuple{+e, Tuple{_, Tuple{_, Inr{Inl{Tuple{_, t}}}}}}}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, o}, e) : Under(js, m, N.Frame.next(m, _))
      under.list(js, m, Nil{}, Gc.Spots.gen(old, a), shown, a, t)
    case Tuple{+a, Tuple{+o, Tuple{+e, Tuple{_, Tuple{_, Inr{Inr{Inl{Tuple{_, Tuple{_, t}}}}}}}}}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, o}, e) : Under(js, m, N.Frame.next(m, _))
      under.list(js, m, Nil{}, Nil{}, shown, a, t)
    case Tuple{+a, Tuple{+o, Tuple{+e, Tuple{_, Tuple{_, Inr{Inr{Inr{Tuple{_, Tuple{_, Tuple{_, t}}}}}}}}}}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, o}, e) : Under(js, m, N.Frame.next(m, _))
      under.leaves(js, m, a, t)

def under(js: S.Frames(), +m: Words(), +w: Nt.Wd, h: Held(js, m, w)) -> Under(js, m, N.Frame.next(m, w)):
  match js h:
    case Nil{} Tuple{+new, Tuple{+old, Tuple{+shown, h}}}:
      under.at(Nil{}, m, new, old, shown, w, H.points(Nt.Cell.frame{}, False{}, Body(Nil{}), m, new, old, shown, w, h))
    case Con{Fl.Frame{+f, +vs}, +rest} Tuple{+new, Tuple{+old, Tuple{+shown, h}}}:
      under.at(Con{Fl.Frame{f, vs}, rest}, m, new, old, shown, w, H.points(Nt.Cell.frame{}, False{}, Body(Con{Fl.Frame{f, vs}, rest}), m, new, old, shown, w, h))

def ends(js: S.Frames(), +m: Words(), +w: Nt.Wd, h: Held(js, m, w)) -> {N.Frame.down(1n+List.length(&2, Fl.Frame, js), m, w) == None() : Nt.Wd}:
  match js:
    case Nil{}:
      under(Nil{}, m, w, h)
    case Con{+f, +rest}:
      ends(rest, m, N.Frame.next(m, w), under(Con{f, rest}, m, w, h))

# A turn round
# ------------

# the word 1+i down is the word one turn further down
def shift(+i: Nat, +k: Nat, +m: Words(), +w: Nt.Wd, +h: Same(N.Frame.down(1n+k, m, w), w)) -> {N.Frame.down(1n+i, m, w) == N.Frame.down(1n+Nat.add(k, 1n+i), m, w) : Nt.Wd}:
  %Nw.down.add(1n+k, 1n+i, m, w) : {N.Frame.down(1n+i, m, w) == _ : Nt.Wd}
  Equal.cong(Nt.Wd, Nt.Wd, x => N.Frame.down(i, m, x), N.Frame.next(m, w), N.Frame.next(m, N.Frame.down(1n+k, m, w)), Equal.sym(Nt.Wd, N.Frame.next(m, N.Frame.down(1n+k, m, w)), N.Frame.next(m, w), same.next(m, N.Frame.down(1n+k, m, w), w, h)))

# 1+i and r turns
def Turns(r: Nat, +k: Nat, i: Nat) -> Nat:
  match r:
    case 0n:
      1n+i
    case 1n+p:
      Turns(p, k, Nat.add(k, 1n+i))

def round(r: Nat, +k: Nat, +i: Nat, +m: Words(), +w: Nt.Wd, +h: Same(N.Frame.down(1n+k, m, w), w)) -> {N.Frame.down(1n+i, m, w) == N.Frame.down(Turns(r, k, i), m, w) : Nt.Wd}:
  match r:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nt.Wd, N.Frame.down(1n+i, m, w), N.Frame.down(1n+Nat.add(k, 1n+i), m, w), N.Frame.down(Turns(p, k, Nat.add(k, 1n+i)), m, w), shift(i, k, m, w, h), round(p, k, Nat.add(k, 1n+i), m, w, h))

def add.up(+a: Nat, +k: Nat, +i: Nat) -> {Nat.is_le(Nat.add(a, 1n+i), Nat.add(a, Nat.add(k, 1n+i))) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(a, Nat.add(k, 1n+i)), Nat.add(Nat.add(a, 1n+i), k), Equal.trans(Nat, Nat.add(a, Nat.add(k, 1n+i)), Nat.add(a, Nat.add(1n+i, k)), Nat.add(Nat.add(a, 1n+i), k), Equal.cong(Nat, Nat, x => Nat.add(a, x), Nat.add(k, 1n+i), Nat.add(1n+i, k), K.add.comm(k, 1n+i)), Equal.sym(Nat, Nat.add(Nat.add(a, 1n+i), k), Nat.add(a, Nat.add(1n+i, k)), K.add.assoc(a, 1n+i, k)))) : {Nat.is_le(Nat.add(a, 1n+i), _) == True{} : Bool}
  K.le.add(Nat.add(a, 1n+i), k)

# r turns go at least r down
def far(r: Nat, +k: Nat, +i: Nat) -> Gc.Le(Nat.add(r, 1n+i), Turns(r, k, i)):
  match r:
    case 0n:
      K.le.refl(1n+i)
    case 1n+(+p):
      K.le.trans(1n+Nat.add(p, 1n+i), Nat.add(p, 1n+Nat.add(k, 1n+i)), Turns(p, k, Nat.add(k, 1n+i)),
        (%Equal.sym(Nat, Nat.add(p, 1n+Nat.add(k, 1n+i)), 1n+Nat.add(p, Nat.add(k, 1n+i)), K.add.succ(p, Nat.add(k, 1n+i))) : {Nat.is_le(1n+Nat.add(p, 1n+i), _) == True{} : Bool}; add.up(p, k, i)), far(p, k, Nat.add(k, 1n+i)))

def none.from(+a: Nat, +b: Nat, +m: Words(), +w: Nt.Wd, +le: Gc.Le(a, b), +h: {N.Frame.down(a, m, w) == None() : Nt.Wd}) -> {N.Frame.down(b, m, w) == None() : Nt.Wd}:
  %K.le.sub(a, b, le) : {N.Frame.down(_, m, w) == None() : Nt.Wd}
  %Nw.down.add(a, Nat.sub(b, a), m, w) : {_ == None() : Nt.Wd}
  %Equal.sym(Nt.Wd, N.Frame.down(a, m, w), None(), h) : {N.Frame.down(Nat.sub(b, a), m, _) == None() : Nt.Wd}
  Hf.down.none(Nat.sub(b, a), m)

def points.of(+v: Nt.Wd, +w: Nt.Wd, h: Same(v, w)) -> Hf.Points(v):
  ((p, _), _) = h
  p

# LEMMA
def strict(+js: S.Frames(), +k: Nat, +m: Words(), +w: Nt.Wd, t: Held(js, m, w), +h: Same(N.Frame.down(1n+k, m, w), w)) -> Empty:
  +r = {1n+List.length(&2, Fl.Frame, js) : Nat}
  +l = {K.le.trans(r, Nat.add(r, 1n+k), Turns(r, k, k), K.le.add(r, 1n+k), far(r, k, k)) : Gc.Le(r, Turns(r, k, k))}
  +e = {Equal.trans(Nt.Wd, N.Frame.down(1n+k, m, w), N.Frame.down(Turns(r, k, k), m, w), None(), round(r, k, k, m, w, h), none.from(r, Turns(r, k, k), m, w, l, ends(js, m, w, t))) : {N.Frame.down(1n+k, m, w) == None() : Nt.Wd}}
  none.not((%e : Hf.Points(_); points.of(N.Frame.down(1n+k, m, w), w, h)))
