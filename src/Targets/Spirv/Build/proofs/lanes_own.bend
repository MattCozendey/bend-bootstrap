# A helper at the enter of the frame of its offer
# ===============================================
#
# S.Call.is_own says whether a call is this enter. A program has Val.opq as a value too, so the value alone does not tell. FACT enters: it is true at the start of the work. FACT same.call: where it is true, and the frames of the offer are
# below, the call is that enter. FACT inside: a call that gives a value to a frame with more frames below it is none, also when it gives Val.opq.
#
# One case is left that no function of the call can tell, since both are the same call: the call beside gives Val.opq to its own frame, and this frame is the frame of the offer again, on the same frames. So who gives the
# value of the work says where its walk was, and not that the call is none (Jump.said of lanes_jump_tasks.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/left.bend as L
import ../../../../Compiler/Native/proofs/same.bend as Same
import ../../../../Compiler/Native/proofs/value.bend as Nv
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_state.bend as S

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# FACT
def enters(+id: Nat, o: S.Offer, +fs: S.Frames()) -> {S.Call.is_own(Some{S.Own{id, o, fs}}, S.Offer.enter(o, fs)) == True{} : Bool}:
  match o:
    case S.Offer{Fl.Frame{+f, +vs}, +b}:
      K.and.i(Nt.Fn.is_eq(f, f), Bool.and(Nv.Val.same(vs, vs), Nat.is_eq(L.Len(fs), L.Len(fs))), Same.fn.refl(f), K.and.i(Nv.Val.same(vs, vs), Nat.is_eq(L.Len(fs), L.Len(fs)), Nv.val.refl(vs), K.eq.refl(L.Len(fs))))

# frames with as many as those at their end are these
def none.above(js: S.Frames(), +fs: S.Frames(), h: Yes(Nat.is_eq(L.Len(L.On(js, fs)), L.Len(fs)))) -> {L.On(js, fs) == fs : S.Frames()}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +r}:
      L.less.no({L.On(Con{j, r}, fs) == fs : S.Frames()}, L.Len(fs), (%K.eq.nat(1n+L.Len(L.On(r, fs)), L.Len(fs), h) : L.Le(1n+L.Len(fs), _); %Equal.sym(Nat, L.Len(L.On(r, fs)), Nat.add(L.Len(r), L.Len(fs)), L.len.on(r, fs)) : L.Le(L.Len(fs), _); L.le.right(L.Len(r), L.Len(fs))))

def same.of(+id: Nat, +f: Nt.Fn, +vs: Fl.Val, +b: Nc.Beside, +fs: S.Frames(), +h: Nt.Fn, +ws: Fl.Val, +js: S.Frames(), +y: Yes(Bool.and(Nt.Fn.is_eq(h, f), Bool.and(Nv.Val.same(ws, vs), Nat.is_eq(L.Len(L.On(js, fs)), L.Len(fs)))))) ->
  {Ss.Call.block{h, Fl.Way.frame{}, Fl.Val.con{Fl.Val.opq{}, ws}, L.On(js, fs)} == S.Offer.enter(S.Offer{Fl.Frame{f, vs}, b}, fs) : Ss.Call}:
  +z = {K.and.r(Nt.Fn.is_eq(h, f), Bool.and(Nv.Val.same(ws, vs), Nat.is_eq(L.Len(L.On(js, fs)), L.Len(fs))), y) : Yes(Bool.and(Nv.Val.same(ws, vs), Nat.is_eq(L.Len(L.On(js, fs)), L.Len(fs))))}
  %Same.fn.eq(h, f, K.and.l(Nt.Fn.is_eq(h, f), Bool.and(Nv.Val.same(ws, vs), Nat.is_eq(L.Len(L.On(js, fs)), L.Len(fs))), y)) : {Ss.Call.block{h, Fl.Way.frame{}, Fl.Val.con{Fl.Val.opq{}, ws}, L.On(js, fs)} == Ss.Call.block{_, Fl.Way.frame{}, Fl.Val.con{Fl.Val.opq{}, vs}, fs} : Ss.Call}
  %Nv.val.eq(ws, vs, K.and.l(Nv.Val.same(ws, vs), Nat.is_eq(L.Len(L.On(js, fs)), L.Len(fs)), z)) : {Ss.Call.block{h, Fl.Way.frame{}, Fl.Val.con{Fl.Val.opq{}, ws}, L.On(js, fs)} == Ss.Call.block{h, Fl.Way.frame{}, Fl.Val.con{Fl.Val.opq{}, _}, fs} : Ss.Call}
  Equal.cong(S.Frames(), Ss.Call, x => Ss.Call.block{h, Fl.Way.frame{}, Fl.Val.con{Fl.Val.opq{}, ws}, x}, L.On(js, fs), fs, none.above(js, fs, K.and.r(Nv.Val.same(ws, vs), Nat.is_eq(L.Len(L.On(js, fs)), L.Len(fs)), z)))

# FACT: the call gives Val.opq to a frame, and the frames below it end with those below the offer
def same.call(+id: Nat, o: S.Offer, +fs: S.Frames(), +h: Nt.Fn, +ws: Fl.Val, +js: S.Frames(), y: Yes(S.Call.is_own(Some{S.Own{id, o, fs}}, Ss.Call.block{h, Fl.Way.frame{}, Fl.Val.con{Fl.Val.opq{}, ws}, L.On(js, fs)}))) ->
  {Ss.Call.block{h, Fl.Way.frame{}, Fl.Val.con{Fl.Val.opq{}, ws}, L.On(js, fs)} == S.Offer.enter(o, fs) : Ss.Call}:
  match o:
    case S.Offer{Fl.Frame{+f, +vs}, +b}:
      same.of(id, f, vs, b, fs, h, ws, js, y)

def and.none(a: Bool, b: Bool, -c: Bool, h: {c == False{} : Bool}) -> {Bool.and(a, Bool.and(b, c)) == False{} : Bool}:
  match a b:
    case True{} True{}:
      h
    case True{} False{}:
      {==}
    case False{} _:
      {==}

def eq.back(a: Nat, b: Nat) -> {Nat.is_eq(a, b) == Nat.is_eq(b, a) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      eq.back(p, q)

def long.no(+j: Fl.Frame, +js: S.Frames(), +fs: S.Frames()) -> {Nat.is_eq(L.Len(L.On(Con{j, js}, fs)), L.Len(fs)) == False{} : Bool}:
  %Equal.sym(Nat, L.Len(L.On(js, fs)), Nat.add(L.Len(js), L.Len(fs)), L.len.on(js, fs)) : {Nat.is_eq(1n+_, L.Len(fs)) == False{} : Bool}
  %K.lt.ne(L.Len(fs), 1n+Nat.add(L.Len(js), L.Len(fs)), K.le.lt(L.Len(fs), 1n+Nat.add(L.Len(js), L.Len(fs)), L.le.right(L.Len(js), L.Len(fs)))) : {Nat.is_eq(1n+Nat.add(L.Len(js), L.Len(fs)), L.Len(fs)) == _ : Bool}
  eq.back(1n+Nat.add(L.Len(js), L.Len(fs)), L.Len(fs))

# FACT: a helper gives Val.opq to the frame h, ws inside its work, with the frame j and more between it and the frames below the offer
def inside(+id: Nat, o: S.Offer, +fs: S.Frames(), +h: Nt.Fn, +ws: Fl.Val, +j: Fl.Frame, +js: S.Frames()) -> {S.Call.is_own(Some{S.Own{id, o, fs}}, Ss.Give.call(Fl.Val.opq{}, Con{Fl.Frame{h, ws}, L.On(Con{j, js}, fs)})) == False{} : Bool}:
  match o:
    case S.Offer{Fl.Frame{+f, +vs}, +b}:
      and.none(Nt.Fn.is_eq(h, f), Nv.Val.same(ws, vs), Nat.is_eq(L.Len(L.On(Con{j, js}, fs)), L.Len(fs)), long.no(j, js, fs))

# FACT: it gives Val.opq to the frame of the call beside, whose function is another one than that of the offer
def outside(+id: Nat, +f: Nt.Fn, +vs: Fl.Val, +b: Nc.Beside, +fs: S.Frames(), +h: Nt.Fn, +ws: Fl.Val, +rs: S.Frames(), n: {Nt.Fn.is_eq(h, f) == False{} : Bool}) ->
  {S.Call.is_own(Some{S.Own{id, S.Offer{Fl.Frame{f, vs}, b}, fs}}, Ss.Give.call(Fl.Val.opq{}, Con{Fl.Frame{h, ws}, rs})) == False{} : Bool}:
  %Equal.sym(Bool, Nt.Fn.is_eq(h, f), False{}, n) : {Bool.and(_, Bool.and(Nv.Val.same(ws, vs), Nat.is_eq(L.Len(rs), L.Len(fs)))) == False{} : Bool}
  {==}
