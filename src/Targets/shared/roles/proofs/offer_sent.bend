# roles: the call that an offer sends stands for the one that the run needs
# =========================================================================
#
# state.bend has the offer of a frame as its row (Co.Row.offer). The block of the message says the levels as the memory has them: a list of one
# value is this value there. FACT held: the row with this call is right too (Held.fine). FACT real: it is a real offer (Offer.is_real of
# ../../../Pair/role.bend). FACT few: such a frame has at most 31 values.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../target.bend as T
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../cut.bend as Cu
import ./block_spec.bend as S
import ./talk_held.bend as Th
import ./cut_offer.bend as Co
import ./call_spec.bend as C
import ./role_fine.bend as Rf
import ./cut_real.bend as Cr
import ./mask_bits.bend as Mb
import ./offer_levels.bend as Lv
import ./offer_item.bend as Oi
import ./offer_next.bend as Nx
import ./state.bend as Sa
import ./steps.bend as St

# Levels
# ------

def tail.con(+a: Fl.Val, +c: Fl.Val, h: {Bool.and(Fl.Val.is_term(a), Sa.Val.is_list(c)) == True{} : Bool}, more: {Sa.Val.is_list(c) == True{} : Bool} -> {S.Tail.sent(c) == c : Fl.Val}) -> {S.Tail.sent(Fl.Val.con{a, c}) == Fl.Val.con{a, c} : Fl.Val}:
  Equal.cong(Fl.Val, Fl.Val, x => Fl.Val.con{a, x}, S.Tail.sent(c), c, more(K.and.r(Fl.Val.is_term(a), Sa.Val.is_list(c), h)))

def tail.same(+b: Fl.Val, h: {Sa.Val.is_list(b) == True{} : Bool}) -> {S.Tail.sent(b) == b : Fl.Val}:
  match b h:
    case Fl.Val.nil{} _:
      {==}
    case Fl.Val.con{+a, +c} h:
      tail.con(a, c, h, g => tail.same(c, g))
    case Fl.Val.lab{_} h:
      K.ff({S.Tail.sent(b) == b : Fl.Val}, h)
    case Fl.Val.rfl{} h:
      K.ff({S.Tail.sent(b) == b : Fl.Val}, h)
    case Fl.Val.opq{} h:
      K.ff({S.Tail.sent(b) == b : Fl.Val}, h)
    case Fl.Val.tup{_, _, _} h:
      K.ff({S.Tail.sent(b) == b : Fl.Val}, h)
    case Fl.Val.ctor{_, _} h:
      K.ff({S.Tail.sent(b) == b : Fl.Val}, h)
    case Fl.Val.nat{_} h:
      K.ff({S.Tail.sent(b) == b : Fl.Val}, h)
    case Fl.Val.u32{_} h:
      K.ff({S.Tail.sent(b) == b : Fl.Val}, h)
    case Fl.Val.word{_, _} h:
      K.ff({S.Tail.sent(b) == b : Fl.Val}, h)
    case Fl.Val.odd{_} h:
      K.ff({S.Tail.sent(b) == b : Fl.Val}, h)
    case Fl.Val.fun{_, _} h:
      K.ff({S.Tail.sent(b) == b : Fl.Val}, h)
    case Fl.Val.exp{_, _} h:
      K.ff({S.Tail.sent(b) == b : Fl.Val}, h)

def level.con(+a: Fl.Val, +b: Fl.Val, h: {Bool.and(Fl.Val.is_term(a), Sa.Val.is_list(b)) == True{} : Bool}) -> Sa.Level.same(S.Val.sent(Fl.Val.con{a, b}), Fl.Val.con{a, b}):
  match b h:
    case Fl.Val.nil{} _:
      Inr{{==}}
    case Fl.Val.con{+c, +d} h:
      Inl{Equal.cong(Fl.Val, Fl.Val, x => Fl.Val.con{a, x}, S.Tail.sent(Fl.Val.con{c, d}), Fl.Val.con{c, d}, tail.same(Fl.Val.con{c, d}, K.and.r(Fl.Val.is_term(a), Sa.Val.is_list(Fl.Val.con{c, d}), h)))}
    case Fl.Val.lab{_} h:
      K.ff(Sa.Level.same(S.Val.sent(Fl.Val.con{a, b}), Fl.Val.con{a, b}), K.and.r(Fl.Val.is_term(a), False{}, h))
    case Fl.Val.rfl{} h:
      K.ff(Sa.Level.same(S.Val.sent(Fl.Val.con{a, b}), Fl.Val.con{a, b}), K.and.r(Fl.Val.is_term(a), False{}, h))
    case Fl.Val.opq{} h:
      K.ff(Sa.Level.same(S.Val.sent(Fl.Val.con{a, b}), Fl.Val.con{a, b}), K.and.r(Fl.Val.is_term(a), False{}, h))
    case Fl.Val.tup{_, _, _} h:
      K.ff(Sa.Level.same(S.Val.sent(Fl.Val.con{a, b}), Fl.Val.con{a, b}), K.and.r(Fl.Val.is_term(a), False{}, h))
    case Fl.Val.ctor{_, _} h:
      K.ff(Sa.Level.same(S.Val.sent(Fl.Val.con{a, b}), Fl.Val.con{a, b}), K.and.r(Fl.Val.is_term(a), False{}, h))
    case Fl.Val.nat{_} h:
      K.ff(Sa.Level.same(S.Val.sent(Fl.Val.con{a, b}), Fl.Val.con{a, b}), K.and.r(Fl.Val.is_term(a), False{}, h))
    case Fl.Val.u32{_} h:
      K.ff(Sa.Level.same(S.Val.sent(Fl.Val.con{a, b}), Fl.Val.con{a, b}), K.and.r(Fl.Val.is_term(a), False{}, h))
    case Fl.Val.word{_, _} h:
      K.ff(Sa.Level.same(S.Val.sent(Fl.Val.con{a, b}), Fl.Val.con{a, b}), K.and.r(Fl.Val.is_term(a), False{}, h))
    case Fl.Val.odd{_} h:
      K.ff(Sa.Level.same(S.Val.sent(Fl.Val.con{a, b}), Fl.Val.con{a, b}), K.and.r(Fl.Val.is_term(a), False{}, h))
    case Fl.Val.fun{_, _} h:
      K.ff(Sa.Level.same(S.Val.sent(Fl.Val.con{a, b}), Fl.Val.con{a, b}), K.and.r(Fl.Val.is_term(a), False{}, h))
    case Fl.Val.exp{_, _} h:
      K.ff(Sa.Level.same(S.Val.sent(Fl.Val.con{a, b}), Fl.Val.con{a, b}), K.and.r(Fl.Val.is_term(a), False{}, h))

# FACT: a level that goes over
def level(+x: Fl.Val, h: {Bool.or(Fl.Val.is_term(x), Sa.Val.is_list(x)) == True{} : Bool}) -> Sa.Level.same(S.Val.sent(x), x):
  match x h:
    case Fl.Val.con{+a, +b} h:
      level.con(a, b, h)
    case Fl.Val.nil{} _:
      Inl{{==}}
    case Fl.Val.lab{_} _:
      Inl{{==}}
    case Fl.Val.rfl{} _:
      Inl{{==}}
    case Fl.Val.opq{} _:
      Inl{{==}}
    case Fl.Val.tup{_, _, _} _:
      Inl{{==}}
    case Fl.Val.ctor{_, _} _:
      Inl{{==}}
    case Fl.Val.nat{_} _:
      Inl{{==}}
    case Fl.Val.u32{_} _:
      Inl{{==}}
    case Fl.Val.word{_, _} _:
      Inl{{==}}
    case Fl.Val.odd{_} _:
      Inl{{==}}
    case Fl.Val.fun{_, _} _:
      Inl{{==}}
    case Fl.Val.exp{_, _} _:
      Inl{{==}}

def level.at(t: Bool, +x: Fl.Val, h: {Bool.or(Fl.Val.is_term(x), Sa.Val.is_list(x)) == True{} : Bool}) -> Sa.Level.same(Oi.Sent(t, x), Bool.pick(Fl.Val, Bool.not(t), x, Fl.Val.opq{})):
  match t:
    case True{}:
      Inl{{==}}
    case False{}:
      level(x, h)

def levels.con(+x: Fl.Val, +rest: Fl.Val, +m: U32, +i: Nat, +h: {Bool.and(Bool.or(Fl.Val.is_term(x), Sa.Val.is_list(x)), Sa.Levels.are_kinds(rest)) == True{} : Bool}, more: {Sa.Levels.are_kinds(rest) == True{} : Bool} -> Sa.Levels.same(Oi.Values(rest, m, 1n+i, Fl.Val.nil{}), Co.Row.values(rest, m, 1n+i))) ->
  Sa.Levels.same(Oi.Values(Fl.Val.con{x, rest}, m, i, Fl.Val.nil{}), Co.Row.values(Fl.Val.con{x, rest}, m, i)):
  +t = Bool.or(Fl.Val.is_term(x), Sa.Val.is_list(x))
  (level.at(Lv.Stays(m, i), x, K.and.l(t, Sa.Levels.are_kinds(rest), h)), more(K.and.r(t, Sa.Levels.are_kinds(rest), h)))

# FACT: all of them, with nothing for those that stay
def levels(vs: Fl.Val, +m: U32, +i: Nat, h: {Sa.Levels.are_kinds(vs) == True{} : Bool}) -> Sa.Levels.same(Oi.Values(vs, m, i, Fl.Val.nil{}), Co.Row.values(vs, m, i)):
  match vs h:
    case Fl.Val.con{+x, +rest} +h:
      levels.con(x, rest, m, i, h, g => levels(rest, m, 1n+i, g))
    case Fl.Val.nil{} _:
      Unit{}
    case Fl.Val.lab{_} _:
      Unit{}
    case Fl.Val.rfl{} _:
      Unit{}
    case Fl.Val.opq{} _:
      Unit{}
    case Fl.Val.tup{_, _, _} _:
      Unit{}
    case Fl.Val.ctor{_, _} _:
      Unit{}
    case Fl.Val.nat{_} _:
      Unit{}
    case Fl.Val.u32{_} _:
      Unit{}
    case Fl.Val.word{_, _} _:
      Unit{}
    case Fl.Val.odd{_} _:
      Unit{}
    case Fl.Val.fun{_, _} _:
      Unit{}
    case Fl.Val.exp{_, _} _:
      Unit{}

def hole.at(t: Bool, +i: Nat, +hs: Nc.Holes()) -> {Oi.Hole(t, i, hs) == Nc.Holes.add(Bool.not(t), i, hs) : Nc.Holes()}:
  match t:
    case True{}:
      {==}
    case False{}:
      {==}

# FACT: the levels of the holes
def holes(vs: Fl.Val, +m: U32, +i: Nat) -> {Oi.Holes(vs, m, i, Nil{}) == Co.Row.holes(vs, m, i) : Nc.Holes()}:
  match vs:
    case Fl.Val.con{+x, +rest}:
      %holes(rest, m, 1n+i) : {Oi.Holes(Fl.Val.con{x, rest}, m, i, Nil{}) == Nc.Holes.add(Mb.Goes(m, i), i, _) : Nc.Holes()}
      hole.at(Lv.Stays(m, i), i, Oi.Holes(rest, m, 1n+i, Nil{}))
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}

# The offer
# ---------

# FACT: the call that goes over is the one of the row, but for lists of one value
def offer(+f: Nt.Fn, +vs: Fl.Val, +m: U32, h: {Sa.Levels.are_kinds(vs) == True{} : Bool}) -> Sa.Offer.same(Nx.Offer(f, vs, m), Co.Row.offer(f, vs, m)):
  ({==}, (Equal.cong(Nc.Holes(), Nc.Holes(), hs => Con{0n, hs}, Oi.Holes(vs, m, 1n, Nil{}), Co.Row.holes(vs, m, 1n), holes(vs, m, 1n)), levels(vs, m, 1n, h)))

# the row says where the frame is
def fork(+cs: List<&2, Cu.Cut>, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +f: Nt.Fn, +vs: Fl.Val, +g: Nt.Fn, +path: Pa.Path, +k: Nat, +o: Pa.Offer, +u: Pa.Offer, +w: Th.Now, h: Sa.Held.fine(cs, Ro.Run{q, p, i, rs}, Fl.Frame{f, vs}, Sa.Held{g, path, k, o, Th.Mine{u, w}})) ->
  {Pa.Path.fork(Fs.Prog.blocks(q), path, i, rs) == Some{Pa.Place{Fl.Frame{f, vs}, [0n]}} : Maybe<&2, Pa.Place>}:
  (_, (e, _)) = h
  e

# FACT: the row with this call
def held(+cs: List<&2, Cu.Cut>, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +f: Nt.Fn, +vs: Fl.Val, +m: U32, +g: Nt.Fn, +path: Pa.Path, +k: Nat, +u: Pa.Offer, +w: Th.Now, +kinds: {Sa.Levels.are_kinds(vs) == True{} : Bool},
  h: Sa.Held.fine(cs, Ro.Run{q, p, i, rs}, Fl.Frame{f, vs}, Sa.Held{g, path, k, Co.Row.offer(f, vs, m), Th.Mine{u, w}})) -> Sa.Held.fine(cs, Ro.Run{q, p, i, rs}, Fl.Frame{f, vs}, Sa.Held{g, path, k, Co.Row.offer(f, vs, m), Th.Mine{Nx.Offer(f, vs, m), w}}):
  (a, (b, (c, (_, e)))) = h
  (a, (b, (c, (offer(f, vs, m, kinds), e))))

def level.like(-v: Fl.Val, -u: Fl.Val, h: Sa.Level.same(v, u)) -> Ro.Level.is_like(v, u):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{e}:
      Inr{e}

def levels.like(us: Fl.Val, vs: Fl.Val, h: Sa.Levels.same(us, vs)) -> Ro.Levels.are_like(us, vs):
  match us vs h:
    case Fl.Val.con{+x, +xs} Fl.Val.con{+y, +ys} Tuple{a, b}:
      (level.like(x, y, a), levels.like(xs, ys, b))
    case Fl.Val.nil{} Fl.Val.nil{} _:
      Unit{}
    case Fl.Val.con{_, _} Fl.Val.nil{} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.con{_, _} Fl.Val.lab{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.con{_, _} Fl.Val.rfl{} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.con{_, _} Fl.Val.opq{} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.con{_, _} Fl.Val.tup{_, _, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.con{_, _} Fl.Val.ctor{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.con{_, _} Fl.Val.nat{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.con{_, _} Fl.Val.u32{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.con{_, _} Fl.Val.word{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.con{_, _} Fl.Val.odd{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.con{_, _} Fl.Val.fun{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.con{_, _} Fl.Val.exp{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.nil{} Fl.Val.con{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.nil{} Fl.Val.lab{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.nil{} Fl.Val.rfl{} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.nil{} Fl.Val.opq{} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.nil{} Fl.Val.tup{_, _, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.nil{} Fl.Val.ctor{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.nil{} Fl.Val.nat{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.nil{} Fl.Val.u32{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.nil{} Fl.Val.word{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.nil{} Fl.Val.odd{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.nil{} Fl.Val.fun{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.nil{} Fl.Val.exp{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.lab{_} Fl.Val.con{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.lab{_} Fl.Val.nil{} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.lab{_} Fl.Val.lab{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.lab{_} Fl.Val.rfl{} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.lab{_} Fl.Val.opq{} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.lab{_} Fl.Val.tup{_, _, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.lab{_} Fl.Val.ctor{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.lab{_} Fl.Val.nat{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.lab{_} Fl.Val.u32{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.lab{_} Fl.Val.word{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.lab{_} Fl.Val.odd{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.lab{_} Fl.Val.fun{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.lab{_} Fl.Val.exp{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.rfl{} Fl.Val.con{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.rfl{} Fl.Val.nil{} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.rfl{} Fl.Val.lab{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.rfl{} Fl.Val.rfl{} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.rfl{} Fl.Val.opq{} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.rfl{} Fl.Val.tup{_, _, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.rfl{} Fl.Val.ctor{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.rfl{} Fl.Val.nat{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.rfl{} Fl.Val.u32{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.rfl{} Fl.Val.word{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.rfl{} Fl.Val.odd{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.rfl{} Fl.Val.fun{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.rfl{} Fl.Val.exp{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.opq{} Fl.Val.con{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.opq{} Fl.Val.nil{} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.opq{} Fl.Val.lab{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.opq{} Fl.Val.rfl{} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.opq{} Fl.Val.opq{} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.opq{} Fl.Val.tup{_, _, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.opq{} Fl.Val.ctor{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.opq{} Fl.Val.nat{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.opq{} Fl.Val.u32{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.opq{} Fl.Val.word{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.opq{} Fl.Val.odd{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.opq{} Fl.Val.fun{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.opq{} Fl.Val.exp{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.tup{_, _, _} Fl.Val.con{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.tup{_, _, _} Fl.Val.nil{} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.tup{_, _, _} Fl.Val.lab{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.tup{_, _, _} Fl.Val.rfl{} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.tup{_, _, _} Fl.Val.opq{} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.tup{_, _, _} Fl.Val.tup{_, _, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.tup{_, _, _} Fl.Val.ctor{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.tup{_, _, _} Fl.Val.nat{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.tup{_, _, _} Fl.Val.u32{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.tup{_, _, _} Fl.Val.word{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.tup{_, _, _} Fl.Val.odd{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.tup{_, _, _} Fl.Val.fun{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.tup{_, _, _} Fl.Val.exp{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.ctor{_, _} Fl.Val.con{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.ctor{_, _} Fl.Val.nil{} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.ctor{_, _} Fl.Val.lab{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.ctor{_, _} Fl.Val.rfl{} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.ctor{_, _} Fl.Val.opq{} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.ctor{_, _} Fl.Val.tup{_, _, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.ctor{_, _} Fl.Val.ctor{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.ctor{_, _} Fl.Val.nat{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.ctor{_, _} Fl.Val.u32{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.ctor{_, _} Fl.Val.word{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.ctor{_, _} Fl.Val.odd{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.ctor{_, _} Fl.Val.fun{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.ctor{_, _} Fl.Val.exp{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.nat{_} Fl.Val.con{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.nat{_} Fl.Val.nil{} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.nat{_} Fl.Val.lab{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.nat{_} Fl.Val.rfl{} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.nat{_} Fl.Val.opq{} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.nat{_} Fl.Val.tup{_, _, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.nat{_} Fl.Val.ctor{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.nat{_} Fl.Val.nat{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.nat{_} Fl.Val.u32{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.nat{_} Fl.Val.word{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.nat{_} Fl.Val.odd{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.nat{_} Fl.Val.fun{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.nat{_} Fl.Val.exp{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.u32{_} Fl.Val.con{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.u32{_} Fl.Val.nil{} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.u32{_} Fl.Val.lab{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.u32{_} Fl.Val.rfl{} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.u32{_} Fl.Val.opq{} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.u32{_} Fl.Val.tup{_, _, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.u32{_} Fl.Val.ctor{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.u32{_} Fl.Val.nat{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.u32{_} Fl.Val.u32{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.u32{_} Fl.Val.word{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.u32{_} Fl.Val.odd{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.u32{_} Fl.Val.fun{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.u32{_} Fl.Val.exp{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.word{_, _} Fl.Val.con{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.word{_, _} Fl.Val.nil{} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.word{_, _} Fl.Val.lab{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.word{_, _} Fl.Val.rfl{} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.word{_, _} Fl.Val.opq{} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.word{_, _} Fl.Val.tup{_, _, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.word{_, _} Fl.Val.ctor{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.word{_, _} Fl.Val.nat{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.word{_, _} Fl.Val.u32{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.word{_, _} Fl.Val.word{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.word{_, _} Fl.Val.odd{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.word{_, _} Fl.Val.fun{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.word{_, _} Fl.Val.exp{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.odd{_} Fl.Val.con{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.odd{_} Fl.Val.nil{} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.odd{_} Fl.Val.lab{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.odd{_} Fl.Val.rfl{} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.odd{_} Fl.Val.opq{} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.odd{_} Fl.Val.tup{_, _, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.odd{_} Fl.Val.ctor{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.odd{_} Fl.Val.nat{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.odd{_} Fl.Val.u32{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.odd{_} Fl.Val.word{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.odd{_} Fl.Val.odd{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.odd{_} Fl.Val.fun{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.odd{_} Fl.Val.exp{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.fun{_, _} Fl.Val.con{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.fun{_, _} Fl.Val.nil{} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.fun{_, _} Fl.Val.lab{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.fun{_, _} Fl.Val.rfl{} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.fun{_, _} Fl.Val.opq{} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.fun{_, _} Fl.Val.tup{_, _, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.fun{_, _} Fl.Val.ctor{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.fun{_, _} Fl.Val.nat{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.fun{_, _} Fl.Val.u32{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.fun{_, _} Fl.Val.word{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.fun{_, _} Fl.Val.odd{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.fun{_, _} Fl.Val.fun{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.fun{_, _} Fl.Val.exp{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.exp{_, _} Fl.Val.con{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.exp{_, _} Fl.Val.nil{} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.exp{_, _} Fl.Val.lab{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.exp{_, _} Fl.Val.rfl{} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.exp{_, _} Fl.Val.opq{} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.exp{_, _} Fl.Val.tup{_, _, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.exp{_, _} Fl.Val.ctor{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.exp{_, _} Fl.Val.nat{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.exp{_, _} Fl.Val.u32{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.exp{_, _} Fl.Val.word{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.exp{_, _} Fl.Val.odd{_} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.exp{_, _} Fl.Val.fun{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)
    case Fl.Val.exp{_, _} Fl.Val.exp{_, _} h:
      Empty.absurd(Ro.Levels.are_like(us, vs), h)

# A real offer
# ------------

# the place needs the call
def needed(+q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +f: Nt.Fn, +vs: Fl.Val, +m: U32, +path: Pa.Path, +k: Nat, +ok: {Fs.Prog.is_ok(q) == True{} : Bool}, safe: Fs.Safe(q, i, rs), +kinds: {Sa.Levels.are_kinds(vs) == True{} : Bool},
  +at: {Pa.Path.fork(Fs.Prog.blocks(q), path, i, rs) == Some{Pa.Place{Fl.Frame{f, vs}, [0n]}} : Maybe<&2, Pa.Place>}, +e: {Pa.Place.offer(k, Fs.Prog.blocks(q), Pa.Place{Fl.Frame{f, vs}, [0n]}) == Some{Co.Row.offer(f, vs, m)} : Maybe<&2, Pa.Offer>}) ->
  Ro.Offer.is_needed(Ro.Run{q, p, i, rs}, Nx.Offer(f, vs, m)):
  (path, (k, (Co.Row.offer(f, vs, m), ((ok, (safe, (%Equal.sym(Maybe<&2, Pa.Place>, Pa.Path.fork(Fs.Prog.blocks(q), path, i, rs), Some{Pa.Place{Fl.Frame{f, vs}, [0n]}}, at) :
      {Maybe.bind(&2, Pa.Place, Pa.Offer, _, x => Pa.Place.offer(k, Fs.Prog.blocks(q), x)) == Some{Co.Row.offer(f, vs, m)} : Maybe<&2, Pa.Offer>}; e))),
    ({==}, (Equal.cong(Nc.Holes(), Nc.Holes(), hs => Con{0n, hs}, Oi.Holes(vs, m, 1n, Nil{}), Co.Row.holes(vs, m, 1n), holes(vs, m, 1n)), levels.like(Oi.Values(vs, m, 1n, Fl.Val.nil{}), Co.Row.values(vs, m, 1n), levels(vs, m, 1n, kinds))))))))

# the frame gets stuck before
def stuck(+q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +f: Nt.Fn, +vs: Fl.Val, +m: U32, +path: Pa.Path, +k: Nat, +kinds: {Sa.Levels.are_kinds(vs) == True{} : Bool},
  +at: {Pa.Path.fork(Fs.Prog.blocks(q), path, i, rs) == Some{Pa.Place{Fl.Frame{f, vs}, [0n]}} : Maybe<&2, Pa.Place>}, +a: {Ro.Holes.are_in([0n], Con{0n, Co.Row.holes(vs, m, 1n)}) == True{} : Bool}, +l: {Co.Row.values(vs, m, 1n) == Ro.Values.left(vs, Con{0n, Co.Row.holes(vs, m, 1n)}, 1n) : Fl.Val},
  +s: {Ro.Step.sticks(k, Fs.Prog.blocks(q), Fl.Step.ret(Fs.Prog.blocks(q), Fl.Val.opq{}, [Fl.Frame{f, vs}]), Con{0n, Co.Row.holes(vs, m, 1n)}) == True{} : Bool}) -> Ro.Offer.is_stuck(Ro.Run{q, p, i, rs}, Nx.Offer(f, vs, m)):
  %Equal.sym(Nc.Holes(), Oi.Holes(vs, m, 1n, Nil{}), Co.Row.holes(vs, m, 1n), holes(vs, m, 1n)) : Ro.Offer.is_stuck(Ro.Run{q, p, i, rs}, Pa.Offer{f, Oi.Values(vs, m, 1n, Fl.Val.nil{}), Con{0n, _}})
  (path, (vs, ([0n], (k, (at, (a, ((%l : Ro.Levels.are_like(Oi.Values(vs, m, 1n, Fl.Val.nil{}), _); levels.like(Oi.Values(vs, m, 1n, Fl.Val.nil{}), Co.Row.values(vs, m, 1n), levels(vs, m, 1n, kinds))), s)))))))

def real.at(+q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +f: Nt.Fn, +vs: Fl.Val, +m: U32, +path: Pa.Path, +k: Nat, +ok: {Fs.Prog.is_ok(q) == True{} : Bool}, safe: Fs.Safe(q, i, rs), +kinds: {Sa.Levels.are_kinds(vs) == True{} : Bool},
  +at: {Pa.Path.fork(Fs.Prog.blocks(q), path, i, rs) == Some{Pa.Place{Fl.Frame{f, vs}, [0n]}} : Maybe<&2, Pa.Place>}, h: Sa.Place.has(Fs.Prog.blocks(q), Pa.Place{Fl.Frame{f, vs}, [0n]}, k, Co.Row.offer(f, vs, m))) -> Ro.Offer.is_real(Ro.Run{q, p, i, rs}, Nx.Offer(f, vs, m)):
  match h:
    case Inl{+e}:
      Inl{needed(q, p, i, rs, f, vs, m, path, k, ok, safe, kinds, at, e)}
    case Inr{Tuple{Tuple{_, +a}, Tuple{+l, +s}}}:
      Inr{stuck(q, p, i, rs, f, vs, m, path, k, kinds, at, a, l, s)}

# FACT: the call that goes over is a real one
def real(+cs: List<&2, Cu.Cut>, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +f: Nt.Fn, +vs: Fl.Val, +m: U32, +g: Nt.Fn, +path: Pa.Path, +k: Nat, +u: Pa.Offer, +w: Th.Now, +ok: {Fs.Prog.is_ok(q) == True{} : Bool}, safe: Fs.Safe(q, i, rs), +kinds: {Sa.Levels.are_kinds(vs) == True{} : Bool},
  h: Sa.Held.fine(cs, Ro.Run{q, p, i, rs}, Fl.Frame{f, vs}, Sa.Held{g, path, k, Co.Row.offer(f, vs, m), Th.Mine{u, w}})) -> Ro.Offer.is_real(Ro.Run{q, p, i, rs}, Nx.Offer(f, vs, m)):
  (_, (+at, (has, _))) = h
  real.at(q, p, i, rs, f, vs, m, path, k, ok, safe, kinds, at, has)

# How many values
# ---------------

# a cut of the list has the function f and k values besides the one that f waits for
def cut.has(cs: List<&2, Cu.Cut>, +f: Nt.Fn, +g: Nt.Fn, +k: Nat, +m: U32, h: St.Cuts.at(cs, f, g, k, m)) -> C.Cuts.has(cs, f, g, k):
  match cs h:
    case Nil{} h:
      h
    case Con{Cu.Cut{+u, +n, +j, Fl.Block{+v, +w, +l, +c}}, +rest} Inl{Tuple{Tuple{+a, +b}, Tuple{+e, _}}}:
      Inl{(a, (b, e))}
    case Con{Cu.Cut{+u, +n, +j, Fl.Block{+v, +w, +l, +c}}, +rest} Inr{h}:
      Inr{cut.has(rest, f, g, k, m, h)}

def few.of(+n: Nat, +k: Nat, +few: Gc.Le(n, 31n), +e: {Nat.sub(n, 1n) == k : Nat}) -> Gc.Le(k, 31n):
  %e : Gc.Le(_, 31n)
  K.le.trans(Nat.sub(n, 1n), n, 31n, K.sub.le(n, 1n), few)

def few.at(+bs: List<&2, Fl.Block>, x: Cu.Cut, +f: Nt.Fn, +g: Nt.Fn, +k: Nat, a: Cr.From(bs, x), b: Cr.Names(x, f, g, k)) -> Gc.Le(k, 31n):
  match x a b:
    case Cu.Cut{+h, +n, +m, Fl.Block{+u, +w, +l, +c}} Tuple{+d, Tuple{+r, Tuple{_, Tuple{_, Tuple{+few, _}}}}} Tuple{_, Tuple{_, +e}}:
      few.of(n, k, few, e)

def few.in(+q: Fs.Prog, +ok: {Fs.Prog.is_ok(q) == True{} : Bool}, +f: Nt.Fn, +g: Nt.Fn, +k: Nat, h: Hp.Ex(Cu.Cut, x => K.P2(Cr.Is.in(Cr.Prog.cuts(q), x), Cr.Names(x, f, g, k)))) -> Gc.Le(k, 31n):
  (+x, (a, b)) = h
  few.at(Fs.Prog.blocks(q), x, f, g, k, Cr.from(q, ok, x, a), b)

# FACT: a frame with a cut has at most 31 values
def few(q: Fs.Prog, +ok: {Fs.Prog.is_ok(q) == True{} : Bool}, +f: Nt.Fn, +g: Nt.Fn, +k: Nat, +m: U32, h: St.Cuts.at(Rf.Prog.cuts(q, Cu.End.value{}), f, g, k, m)) -> Gc.Le(k, 31n):
  match q ok h:
    case Fs.Prog{+st, +ps} +ok h:
      few.in(Fs.Prog{st, ps}, ok, f, g, k, Cr.has.in(Cr.Prog.cuts(Fs.Prog{st, ps}), f, g, k, cut.has(Cr.Prog.cuts(Fs.Prog{st, ps}), f, g, k, m, h)))
