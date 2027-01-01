# Two turns from the same buffers, whose writes are in the zones
# ==============================================================
#
# The state after Show is joined with the state that the lane would have without it (./lanes_shows_split.bend). Both are ends of a run from the same buffers, and each run writes words of the zones only.
#
#   lists    LEMMA: the words of a list of writes, all in the zones, as lists for ./lanes_turn_keeps.bend
#   keeps    LEMMA: then only words of the zones are different in the two ends

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ./lanes_steps_known.bend as Kn
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/turn_touches.bend as Tt
import ./lanes_alike.bend as Al
import ./lanes_jumps.bend as J
import ./lanes_saved.bend as Sa
import ./lanes_shows_state.bend as Sm
import ./lanes_turn_keeps.bend as Tk

def Js() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# One write is in the zones
def One(+zs: Zo.Zones(), +start: U32, +b: U32, +i: U32) -> Data:
  Gc.Alt(Gc.And({b == 0 : U32}, Yes(Tt.Writes(zs, 0, U32.add(start, i)))), Gc.And({b == 1 : U32}, Yes(Tt.Writes(zs, 1, i))))

def Ins(cs: St.Stores(), +zs: Zo.Zones(), +start: U32) -> Data:
  match cs:
    case Nil{}:
      Unit
    case Con{St.Store{+b, +i, _}, rest}:
      Gc.And(One(zs, start, b, i), Ins(rest, zs, start))

# LEMMA
def over(as: St.Stores(), +cs: St.Stores(), +zs: Zo.Zones(), +start: U32, h: Ins(as, zs, start), +g: Ins(cs, zs, start)) -> Ins(Kn.Over(as, cs), zs, start):
  match as h:
    case Nil{} _:
      g
    case Con{St.Store{+b, +i, +x}, +rest} Tuple{a, more}:
      (a, over(rest, cs, zs, start, more, g))

# The lists
# ---------

def Of(+b: U32, +i: U32, +js: Js(), +ks: Js()) -> Data:
  Gc.Alt(Gc.And({b == 0 : U32}, J.Word.in(js, i)), Gc.And({b == 1 : U32}, J.Word.in(ks, i)))

def one.fst(+b: U32, +i: U32, +j: U32, +js: Js(), +ks: Js(), h: Of(b, i, js, ks)) -> Of(b, i, Con{j, js}, ks):
  match h:
    case Inl{Tuple{e, m}}:
      Inl{(e, Inr{m})}
    case Inr{h}:
      Inr{h}

def one.snd(+b: U32, +i: U32, +j: U32, +js: Js(), +ks: Js(), h: Of(b, i, js, ks)) -> Of(b, i, js, Con{j, ks}):
  match h:
    case Inl{h}:
      Inl{h}
    case Inr{Tuple{e, m}}:
      Inr{(e, Inr{m})}

def more.fst(cs: St.Stores(), +j: U32, +js: Js(), +ks: Js(), h: J.Stores.in(cs, js, ks)) -> J.Stores.in(cs, Con{j, js}, ks):
  match cs h:
    case Nil{} _:
      Unit{}
    case Con{St.Store{+b, +i, +x}, +rest} Tuple{a, more}:
      (one.fst(b, i, j, js, ks, a), more.fst(rest, j, js, ks, more))

def more.snd(cs: St.Stores(), +j: U32, +js: Js(), +ks: Js(), h: J.Stores.in(cs, js, ks)) -> J.Stores.in(cs, js, Con{j, ks}):
  match cs h:
    case Nil{} _:
      Unit{}
    case Con{St.Store{+b, +i, +x}, +rest} Tuple{a, more}:
      (one.snd(b, i, j, js, ks, a), more.snd(rest, j, js, ks, more))

def Lists(+cs: St.Stores(), +zs: Zo.Zones(), +start: U32) -> Data:
  Hp.Ex(Js(), js => Hp.Ex(Js(), ks => Gc.And(J.Stores.in(cs, js, ks), Gc.And(Tk.Control.in(js, zs, start), Tk.Cells.in(ks, zs)))))

def next(+b: U32, +i: U32, +x: U32, +rest: St.Stores(), +zs: Zo.Zones(), +start: U32, a: One(zs, start, b, i), h: Lists(rest, zs, start)) -> Lists(Con{St.Store{b, i, x}, rest}, zs, start):
  match a h:
    case Inl{Tuple{e, w}} Tuple{+js, Tuple{+ks, Tuple{s, Tuple{c, m}}}}:
      (Con{i, js}, (ks, ((Inl{(e, Inl{{==}})}, more.fst(rest, i, js, ks, s)), ((w, c), m))))
    case Inr{Tuple{e, w}} Tuple{+js, Tuple{+ks, Tuple{s, Tuple{c, m}}}}:
      (js, (Con{i, ks}, ((Inr{(e, Inl{{==}})}, more.snd(rest, i, js, ks, s)), (c, (w, m)))))

# LEMMA
def lists(cs: St.Stores(), +zs: Zo.Zones(), +start: U32, h: Ins(cs, zs, start)) -> Lists(cs, zs, start):
  match cs h:
    case Nil{} _:
      (Nil{}, (Nil{}, (Unit{}, (Unit{}, Unit{}))))
    case Con{St.Store{+b, +i, +x}, +rest} Tuple{a, more}:
      next(b, i, x, rest, zs, start, a, lists(rest, zs, start, more))

# Two runs
# --------

def like.of(+c: Sh.Code, +n: U32, +vs: Js(), +v: Mm.Buffers, +bs: Mm.Buffers, +ws: Js(), +ds: Mm.Buffers, +start: U32, +size: Nat, +cs: St.Stores(), +zs: Zo.Zones(), +o: Yes(Sa.Zones.on(zs, 0)), +t: Tk.Turn(c, n, vs, v, bs, ws, St.After(cs, v), ds, start, size), +th: St.There(cs, v), h: Lists(cs, zs, start)) -> Sa.Like(zs, bs, ds):
  match h:
    case Tuple{+js, Tuple{+ks, Tuple{s, Tuple{+c0, +c1}}}}:
      Tk.like(c, n, vs, v, bs, ws, St.After(cs, v), ds, start, size, js, ks, zs, o, t, c0, c1, (cs, ({==}, (th, s))))

# LEMMA: what one run leaves
def like(+c: Sh.Code, +n: U32, +vs: Js(), +v: Mm.Buffers, +bs: Mm.Buffers, +ws: Js(), +ds: Mm.Buffers, +start: U32, +size: Nat, +cs: St.Stores(), +zs: Zo.Zones(), +o: Yes(Sa.Zones.on(zs, 0)), +t: Tk.Turn(c, n, vs, v, bs, ws, St.After(cs, v), ds, start, size), +th: St.There(cs, v), h: Ins(cs, zs, start)) -> Sa.Like(zs, bs, ds):
  like.of(c, n, vs, v, bs, ws, ds, start, size, cs, zs, o, t, th, lists(cs, zs, start, h))

# LEMMA. ds, es: the two ends
def keeps(+c: Sh.Code, +d: Sh.Code, +n: U32, +vs: Js(), +v: Mm.Buffers, +bs: Mm.Buffers, +ws: Js(), +ds: Mm.Buffers, +ys: Js(), +es: Mm.Buffers, +start: U32, +size: Nat, +cs: St.Stores(), +cs2: St.Stores(), +zs: Zo.Zones(), +o: Yes(Sa.Zones.on(zs, 0)),
  +t: Tk.Turn(c, n, vs, v, bs, ws, St.After(cs, v), ds, start, size), +t2: Tk.Turn(d, n, vs, v, bs, ys, St.After(cs2, v), es, start, size), +th: St.There(cs, v), +th2: St.There(cs2, v), +h: Ins(cs, zs, start), +h2: Ins(cs2, zs, start)) -> Sa.Keeps(zs, ds, es):
  Al.keeps(zs, ds, es, Al.then(zs, ds, bs, es, Al.back(zs, bs, ds, like(c, n, vs, v, bs, ws, ds, start, size, cs, zs, o, t, th, h)), like(d, n, vs, v, bs, ys, es, start, size, cs2, zs, o, t2, th2, h2)))
