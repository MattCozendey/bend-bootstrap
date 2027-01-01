# The end of a dispatch is no step up
# ===================================
#
# Rose of lanes_close.bend says what the end of a dispatch makes of the ghost a. LEMMA went: that is a step without progress from Seen of the last lane, as Went of lanes_went.bend counts, for any number r of turns that the first lane has left in its call.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_first_back.bend as Fb
import ./lanes_marks_shown.bend as Mr
import ./lanes_went.bend as W
import ./lanes_went_ends.bend as En
import ./lanes_close.bend as Cl

# The checkpoint
# --------------

def not.zero(+two: Nat, +bs: Mm.Buffers, +x: U32, l: S.Link.is(bs, two, G.At.ground(), x), ne: {U32.is_eq(x, 0) == False{} : Bool}) -> {W.At.is(two, bs, G.At.ground(), 0) == False{} : Bool}:
  %Equal.sym(Maybe<&2, U32>, S.Link(bs, two, G.At.ground()), Some{x}, l) : {Nat.is_eq(U32.to_nat(Maybe.default(&2, U32, _, 0)), U32.to_nat(0)) == False{} : Bool}
  Equal.trans(Bool, Nat.is_eq(U32.to_nat(x), U32.to_nat(0)), U32.is_eq(x, 0), False{}, Equal.sym(Bool, U32.is_eq(x, 0), Nat.is_eq(U32.to_nat(x), U32.to_nat(0)), Na.eq.to(x, 0)), ne)

def zero(+two: Nat, +bs: Mm.Buffers, l: S.Link.is(bs, two, G.At.ground(), 0)) -> {W.At.is(two, bs, G.At.ground(), 0) == True{} : Bool}:
  %Equal.sym(Maybe<&2, U32>, S.Link(bs, two, G.At.ground()), Some{0}, l) : {Nat.is_eq(U32.to_nat(Maybe.default(&2, U32, _, 0)), U32.to_nat(0)) == True{} : Bool}
  {==}

def same.none(+two: Nat, a: S.All, +bs: Mm.Buffers, h: {N.All.check(a) == None{} : Maybe<&2, Ss.Call>}) -> {W.Seen(two, a, bs) == a : S.All}:
  match a h:
    case S.All{+ts, +ss, +ck} h:
      %Equal.sym(Maybe<&2, Ss.Call>, ck, None{}, h) : {W.Seen(two, S.All{ts, ss, _}, bs) == S.All{ts, ss, _} : S.All}
      En.plain(two, ts, ss, bs)

def same(+two: Nat, +a: S.All, +bs: Mm.Buffers, +sm: Sw.Small(two), h: Cl.Grounded(two, N.All.check(a), bs)) -> {W.Seen(two, a, bs) == a : S.All}:
  match h:
    case Inl{Tuple{+v, Tuple{+vw, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+x, Tuple{l, ne}}}}}}}}}}:
      En.on(two, a, bs, not.zero(two, bs, x, Fb.from.slot(bs, two, 124n, G.At.ground(), x, {==}, Mr.link.of(bs, 0n, two, v, 124n, G.At.ground(), x, sm, vw, {==}, l)), ne))
    case Inr{Inl{Tuple{+x, Tuple{l, ne}}}}:
      En.on(two, a, bs, not.zero(two, bs, x, l, ne))
    case Inr{Inr{e}}:
      same.none(two, a, bs, e)

# A stop
# ------

# the first task of z, with the entries es
def Head(+es: List<&2, S.Entry>, z: S.All) -> S.Task:
  match z:
    case S.All{Con{S.Task{own, hd, p, _}, _}, _, _}:
      S.Task{own, hd, p, es}
    case S.All{Nil{}, _, _}:
      S.Task{None{}, S.Hand.parks{}, S.Point.call{Ss.Call.done{Fl.Val.rfl{}}}, es}

def Empty.is(z: S.All) -> Bool:
  match z:
    case S.All{Nil{}, _, _}:
      True{}
    case _:
      False{}

def stop.went(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +w: Nat, a: S.All, +c: Ss.Call, +r: Nat, +bs: Mm.Buffers, +h: {N.All.halt(a) == N.Alone(c, N.All.check(a)) : S.All}, o: S.All.once(a)) -> W.Went(N.Turn{g, q, s, r0, e, w}, 1n, a, r, bs, N.All.halt(a), r, bs):
  match a h o:
    case S.All{Nil{}, +ss, +ck} h _:
      K.ft(W.Went(N.Turn{g, q, s, r0, e, w}, 1n, S.All{Nil{}, ss, ck}, r, bs, S.All{Nil{}, ss, ck}, r, bs), Equal.cong(S.All, Bool, z => Empty.is(z), S.All{Nil{}, ss, ck}, N.Alone(c, ck), h))
    case S.All{Con{S.Task{+own, +hd, +p, +es}, +rest}, +ss, +ck} +h +o:
      +k = {Equal.sym(S.Task, S.Task{own, hd, p, es}, En.Main(c, es), Equal.cong(S.All, S.Task, z => Head(es, z), S.All{[S.Task{own, hd, p, Nil{}}], Nil{}, ck}, N.Alone(c, ck), h)) : {En.Main(c, es) == S.Task{own, hd, p, es} : S.Task}}
      %k : W.Went(N.Turn{g, q, s, r0, e, w}, 1n, S.All{Con{_, rest}, ss, ck}, r, bs, N.All.halt(S.All{Con{_, rest}, ss, ck}), r, bs)
      En.halt(g, q, s, r0, e, w, 0n, c, es, rest, ss, ck, r, bs, (%Equal.sym(S.Task, En.Main(c, es), S.Task{own, hd, p, es}, k) : S.All.once(S.All{Con{_, rest}, ss, ck}); o))

# The end of a dispatch
# ---------------------

# LEMMA
def went(t: N.Turn, +a: S.All, +b: S.All, +e: U32, +bs: Mm.Buffers, +r: Nat, +sm: Sw.Small(N.Turn.two(t)), h: Cl.Rose(N.Turn.two(t), a, b, e, bs)) -> W.Went(t, 1n, W.Seen(N.Turn.two(t), a, bs), r, bs, b, r, bs):
  match t h:
    case N.Turn{+g, +q, +s, +r0, +e0, +w} Tuple{_, Inl{Tuple{eb, gr}}}:
      %Equal.sym(S.All, b, a, eb) : W.Went(N.Turn{g, q, s, r0, e0, w}, 1n, W.Seen(N.Prog.two(g), a, bs), r, bs, _, r, bs)
      %Equal.sym(S.All, W.Seen(N.Prog.two(g), a, bs), a, same(N.Prog.two(g), a, bs, sm, gr)) : W.Went(N.Turn{g, q, s, r0, e0, w}, 1n, _, r, bs, a, r, bs)
      W.none(0n, N.Turn{g, q, s, r0, e0, w}, a, r, bs)
    case N.Turn{+g, +q, +s, +r0, +e0, +w} Tuple{_, Inr{Inl{Tuple{Tuple{+c, k}, Tuple{eb, Tuple{o, gr}}}}}}:
      %Equal.sym(S.All, b, N.All.halt(a), eb) : W.Went(N.Turn{g, q, s, r0, e0, w}, 1n, W.Seen(N.Prog.two(g), a, bs), r, bs, _, r, bs)
      %Equal.sym(S.All, W.Seen(N.Prog.two(g), a, bs), a, same(N.Prog.two(g), a, bs, sm, gr)) : W.Went(N.Turn{g, q, s, r0, e0, w}, 1n, _, r, bs, N.All.halt(a), r, bs)
      stop.went(g, q, s, r0, e0, w, a, c, r, bs, k, o)
    case N.Turn{+g, +q, +s, +r0, +e0, +w} Tuple{_, Inr{Inr{Tuple{eb, l}}}}:
      %Equal.sym(S.All, b, S.All.back(a), eb) : W.Went(N.Turn{g, q, s, r0, e0, w}, 1n, W.Seen(N.Prog.two(g), a, bs), r, bs, _, r, bs)
      %Equal.sym(S.All, W.Seen(N.Prog.two(g), a, bs), S.All.back(a), En.back(N.Prog.two(g), a, bs, zero(N.Prog.two(g), bs, l))) : W.Went(N.Turn{g, q, s, r0, e0, w}, 1n, _, r, bs, S.All.back(a), r, bs)
      W.none(0n, N.Turn{g, q, s, r0, e0, w}, S.All.back(a), r, bs)
