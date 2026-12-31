import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as U
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/dispatch.bend as Ds
import ../../Model/shared/proofs/alone.bend as Al
import ../../Model/shared/proofs/order.bend as Od
import ../../Shader/proofs/lane.bend as L
import ./together.bend as T
import ./together_writes.bend as Wr
import ./together_marks.bend as Ma
import ./together_step.bend as St

# Lanes that are apart, in each order
# ===================================
#
# Each lane alone ends, and touches only its own words. Then the dispatch ends in each order, and what it writes is what the lanes write one after the
# other.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Evs() -> Data:
  List<&2, Wr.Ev>

# A lane alone
# ------------

# the lane me ends within k steps, leaves the buffers t, and no step touches more than ts
def Goes(k: Nat, +c: Ln.Code, +me: Mm.Self, +ts: T.Touches(), +t: Mm.Buffers, +l: Ln.Lane, +bs: Mm.Buffers) -> Data:
  match k:
    case 0n:
      Empty
    case 1n+p:
      K.P2(St.Fair(l, c, me, ts, bs), L.After(Ln.Lane.step(l, c, bs), m => ds => Goes(p, c, me, ts, t, m, ds), t))

def Log.after(s: Maybe<&2, Ln.Stepped>, go: Ln.Lane -> Mm.Buffers -> Evs()) -> Evs():
  match s:
    case Some{Ln.Stepped{Some{m}, ds}}:
      go(m)(ds)
    case _:
      Nil{}

# what it does, step by step
def Log(k: Nat, +c: Ln.Code, +l: Ln.Lane, +bs: Mm.Buffers) -> Evs():
  match k:
    case 0n:
      Nil{}
    case 1n+p:
      Con{St.Ev(l, c), Log.after(Ln.Lane.step(l, c, bs), m => ds => Log(p, c, m, ds))}

def Ev.in(e: Maybe<&2, T.Touch>, ts: T.Touches()) -> Data:
  match e:
    case None{}:
      Unit
    case Some{t}:
      St.In(t, ts)

def Evs.in(es: Evs(), +ts: T.Touches()) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{e, rest}:
      K.P2(Ev.in(Wr.Ev.touch(e), ts), Evs.in(rest, ts))

def load.in(q: Maybe<&2, Ln.Pointer>, -s: Bool, +ts: T.Touches(), -bs: Mm.Buffers, h: St.Near(q, False{}, s, ts, bs)) -> Ev.in(Wr.Ev.touch(St.Ev.load(q)), ts):
  match q h:
    case None{} _:
      Unit{}
    case Some{Ln.Pointer{Sx.Place.local{_, _}, _}} _:
      Unit{}
    case Some{Ln.Pointer{Sx.Place.buffer{+b, +at}, _}} Tuple{_, (g, _)}:
      g

def store.in(q: Maybe<&2, Ln.Pointer>, v: Maybe<&2, Sx.Val>, -s: Bool, +ts: T.Touches(), -bs: Mm.Buffers, h: St.Near(q, True{}, s, ts, bs)) -> Ev.in(Wr.Ev.touch(St.Ev.store(q, v)), ts):
  match q v h:
    case None{} _ _:
      Unit{}
    case Some{Ln.Pointer{Sx.Place.local{_, _}, _}} _ _:
      Unit{}
    case Some{Ln.Pointer{Sx.Place.buffer{+b, +at}, _}} Some{Sx.Val.w32{_}} Tuple{_, (g, _)}:
      g
    case Some{Ln.Pointer{Sx.Place.buffer{+b, +at}, _}} None{} _:
      Unit{}
    case Some{Ln.Pointer{Sx.Place.buffer{+b, +at}, _}} Some{Sx.Val.undef{}} _:
      Unit{}
    case Some{Ln.Pointer{Sx.Place.buffer{+b, +at}, _}} Some{Sx.Val.bool{_}} _:
      Unit{}
    case Some{Ln.Pointer{Sx.Place.buffer{+b, +at}, _}} Some{Sx.Val.w64{_}} _:
      Unit{}
    case Some{Ln.Pointer{Sx.Place.buffer{+b, +at}, _}} Some{Sx.Val.f32{_}} _:
      Unit{}
    case Some{Ln.Pointer{Sx.Place.buffer{+b, +at}, _}} Some{Sx.Val.parts{_}} _:
      Unit{}
    case Some{Ln.Pointer{Sx.Place.buffer{+b, +at}, _}} Some{Sx.Val.pointer{_, _}} _:
      Unit{}

def ins.in(i: Sx.Ins, +l: Ln.Lane, +c: Ln.Code, +ts: T.Touches(), +bs: Mm.Buffers, h: St.Ins.fair(i, l, c, ts, bs)) -> Ev.in(Wr.Ev.touch(St.Ins.ev(i, l, c)), ts):
  match i:
    case Sx.Ins.load{_, _, +p, +s}:
      load.in(Ln.Lane.pointer(l, c, p), s, ts, bs, h)
    case Sx.Ins.store{+p, +x, +s}:
      store.in(Ln.Lane.pointer(l, c, p), Ln.Lane.val(l, c, x), s, ts, bs, K.p2.fst(St.Near(Ln.Lane.pointer(l, c, p), True{}, s, ts, bs), St.Whole(Ln.Lane.pointer(l, c, p), Ln.Lane.val(l, c, x)), h))
    case Sx.Ins.pure{_, _, _, _, _}:
      Unit{}
    case Sx.Ins.chain{_, _, _, _}:
      Unit{}
    case Sx.Ins.variable{_, _, _}:
      Unit{}
    case Sx.Ins.length{_, _, _, _}:
      Unit{}
    case Sx.Ins.copy{_, _, _}:
      Unit{}
    case Sx.Ins.atomic{_, _, _, _, _, _}:
      Unit{}
    case Sx.Ins.call{_, _, _, _}:
      Unit{}

def fair.in(l: Ln.Lane, +c: Ln.Code, +me: Mm.Self, +ts: T.Touches(), +bs: Mm.Buffers, h: St.Fair(l, c, me, ts, bs)) -> Ev.in(Wr.Ev.touch(St.Ev(l, c)), ts):
  match l h:
    case Ln.Lane{_, _, _, _, _, Nil{}, _, _, _} _:
      Unit{}
    case Ln.Lane{_, _, _, _, _, Con{_, _}, _, _, 0n} _:
      Unit{}
    case Ln.Lane{+x, +vs, +xs, +fs, +b, Con{+i, +rest}, +e, +y, 1n++p} Tuple{_, f}:
      ins.in(i, Ln.Lane{x, vs, xs, fs, b, rest, e, y, p}, c, ts, bs, f)

def log.after.in(s: Maybe<&2, Ln.Stepped>, -t: Mm.Buffers, -f: Ln.Lane -> Mm.Buffers -> Data, -g: Ln.Lane -> Mm.Buffers -> Evs(), +ts: T.Touches(), h: L.After(s, f, t),
  k: @+l: Ln.Lane -> @+bs: Mm.Buffers -> @x: f(l)(bs) -> Evs.in(g(l)(bs), ts)) -> Evs.in(Log.after(s, g), ts):
  match s:
    case None{}:
      Unit{}
    case Some{Ln.Stepped{None{}, _}}:
      Unit{}
    case Some{Ln.Stepped{Some{+m}, +ds}}:
      k(m)(ds)(h)

# LAW: all that it does is in ts
def log.in(k: Nat, +c: Ln.Code, +me: Mm.Self, +ts: T.Touches(), +t: Mm.Buffers, +l: Ln.Lane, +bs: Mm.Buffers, h: Goes(k, c, me, ts, t, l, bs)) -> Evs.in(Log(k, c, l, bs), ts):
  match k h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{f, a}:
      (fair.in(l, c, me, ts, bs, f), log.after.in(Ln.Lane.step(l, c, bs), t, m => ds => Goes(p, c, me, ts, t, m, ds), m => ds => Log(p, c, m, ds), ts, a,
        m => ds => x => log.in(p, c, me, ts, t, m, ds, x)))

# Lanes that are apart
# --------------------

def eq.go(b: Bool, +x: U32, +y: U32, e: {U32.is_eq(y, x) == b : Bool}) -> {U32.is_eq(x, y) == b : Bool}:
  match b:
    case True{}:
      %U.u32.eq(y, x, e) : Yes(U32.is_eq(_, y))
      Al.u32.same(y)
    case False{}:
      Wr.not.sym(x, y, e)

def eq.sym(+x: U32, +y: U32) -> {U32.is_eq(x, y) == U32.is_eq(y, x) : Bool}:
  eq.go(U32.is_eq(y, x), x, y, {==})

def touch.sym.go(p: Bool, q: Bool, v: Bool, w: Bool, +p2: Bool, +q2: Bool, ep: {p2 == p : Bool}, eq: {q2 == q : Bool},
  h: Yes(Bool.not(p) || Bool.not(q) || (Bool.not(v) && Bool.not(w)))) -> Yes(Bool.not(p2) || Bool.not(q2) || (Bool.not(w) && Bool.not(v))):
  match p q v w:
    case True{} True{} True{} True{}:
      K.ff(Yes(Bool.not(p2) || Bool.not(q2) || (Bool.not(True{}) && Bool.not(True{}))), h)
    case True{} True{} True{} False{}:
      K.ff(Yes(Bool.not(p2) || Bool.not(q2) || (Bool.not(False{}) && Bool.not(True{}))), h)
    case True{} True{} False{} True{}:
      K.ff(Yes(Bool.not(p2) || Bool.not(q2) || (Bool.not(True{}) && Bool.not(False{}))), h)
    case True{} True{} False{} False{}:
      %Equal.sym(Bool, p2, True{}, ep) : Yes(Bool.not(_) || Bool.not(q2) || (Bool.not(False{}) && Bool.not(False{})))
      %Equal.sym(Bool, q2, True{}, eq) : Yes(Bool.not(True{}) || Bool.not(_) || (Bool.not(False{}) && Bool.not(False{})))
      {==}
    case True{} False{} True{} True{}:
      %Equal.sym(Bool, p2, True{}, ep) : Yes(Bool.not(_) || Bool.not(q2) || (Bool.not(True{}) && Bool.not(True{})))
      %Equal.sym(Bool, q2, False{}, eq) : Yes(Bool.not(True{}) || Bool.not(_) || (Bool.not(True{}) && Bool.not(True{})))
      {==}
    case True{} False{} True{} False{}:
      %Equal.sym(Bool, p2, True{}, ep) : Yes(Bool.not(_) || Bool.not(q2) || (Bool.not(False{}) && Bool.not(True{})))
      %Equal.sym(Bool, q2, False{}, eq) : Yes(Bool.not(True{}) || Bool.not(_) || (Bool.not(False{}) && Bool.not(True{})))
      {==}
    case True{} False{} False{} True{}:
      %Equal.sym(Bool, p2, True{}, ep) : Yes(Bool.not(_) || Bool.not(q2) || (Bool.not(True{}) && Bool.not(False{})))
      %Equal.sym(Bool, q2, False{}, eq) : Yes(Bool.not(True{}) || Bool.not(_) || (Bool.not(True{}) && Bool.not(False{})))
      {==}
    case True{} False{} False{} False{}:
      %Equal.sym(Bool, p2, True{}, ep) : Yes(Bool.not(_) || Bool.not(q2) || (Bool.not(False{}) && Bool.not(False{})))
      %Equal.sym(Bool, q2, False{}, eq) : Yes(Bool.not(True{}) || Bool.not(_) || (Bool.not(False{}) && Bool.not(False{})))
      {==}
    case False{} True{} True{} True{}:
      %Equal.sym(Bool, p2, False{}, ep) : Yes(Bool.not(_) || Bool.not(q2) || (Bool.not(True{}) && Bool.not(True{})))
      %Equal.sym(Bool, q2, True{}, eq) : Yes(Bool.not(False{}) || Bool.not(_) || (Bool.not(True{}) && Bool.not(True{})))
      {==}
    case False{} True{} True{} False{}:
      %Equal.sym(Bool, p2, False{}, ep) : Yes(Bool.not(_) || Bool.not(q2) || (Bool.not(False{}) && Bool.not(True{})))
      %Equal.sym(Bool, q2, True{}, eq) : Yes(Bool.not(False{}) || Bool.not(_) || (Bool.not(False{}) && Bool.not(True{})))
      {==}
    case False{} True{} False{} True{}:
      %Equal.sym(Bool, p2, False{}, ep) : Yes(Bool.not(_) || Bool.not(q2) || (Bool.not(True{}) && Bool.not(False{})))
      %Equal.sym(Bool, q2, True{}, eq) : Yes(Bool.not(False{}) || Bool.not(_) || (Bool.not(True{}) && Bool.not(False{})))
      {==}
    case False{} True{} False{} False{}:
      %Equal.sym(Bool, p2, False{}, ep) : Yes(Bool.not(_) || Bool.not(q2) || (Bool.not(False{}) && Bool.not(False{})))
      %Equal.sym(Bool, q2, True{}, eq) : Yes(Bool.not(False{}) || Bool.not(_) || (Bool.not(False{}) && Bool.not(False{})))
      {==}
    case False{} False{} True{} True{}:
      %Equal.sym(Bool, p2, False{}, ep) : Yes(Bool.not(_) || Bool.not(q2) || (Bool.not(True{}) && Bool.not(True{})))
      %Equal.sym(Bool, q2, False{}, eq) : Yes(Bool.not(False{}) || Bool.not(_) || (Bool.not(True{}) && Bool.not(True{})))
      {==}
    case False{} False{} True{} False{}:
      %Equal.sym(Bool, p2, False{}, ep) : Yes(Bool.not(_) || Bool.not(q2) || (Bool.not(False{}) && Bool.not(True{})))
      %Equal.sym(Bool, q2, False{}, eq) : Yes(Bool.not(False{}) || Bool.not(_) || (Bool.not(False{}) && Bool.not(True{})))
      {==}
    case False{} False{} False{} True{}:
      %Equal.sym(Bool, p2, False{}, ep) : Yes(Bool.not(_) || Bool.not(q2) || (Bool.not(True{}) && Bool.not(False{})))
      %Equal.sym(Bool, q2, False{}, eq) : Yes(Bool.not(False{}) || Bool.not(_) || (Bool.not(True{}) && Bool.not(False{})))
      {==}
    case False{} False{} False{} False{}:
      %Equal.sym(Bool, p2, False{}, ep) : Yes(Bool.not(_) || Bool.not(q2) || (Bool.not(False{}) && Bool.not(False{})))
      %Equal.sym(Bool, q2, False{}, eq) : Yes(Bool.not(False{}) || Bool.not(_) || (Bool.not(False{}) && Bool.not(False{})))
      {==}

def touch.sym(x: T.Touch, y: T.Touch, h: Yes(T.Touch.is_apart(x, y))) -> Yes(T.Touch.is_apart(y, x)):
  match x y:
    case T.Touch{+v, +b, +i} T.Touch{+w, +c, +j}:
      touch.sym.go(U32.is_eq(b, c), U32.is_eq(i, j), v, w, U32.is_eq(c, b), U32.is_eq(j, i), eq.sym(c, b), eq.sym(j, i), h)

def are.at(ys: T.Touches(), +x: T.Touch, +y: T.Touch, h: T.Touches.are_apart(x, ys), g: St.In(y, ys)) -> Yes(T.Touch.is_apart(x, y)):
  match ys h g:
    case Nil{} _ z:
      Empty.absurd(Yes(T.Touch.is_apart(x, y)), z)
    case Con{+q, rest} Tuple{a, _} Inl{e}:
      %Equal.sym(T.Touch, y, q, e) : Yes(T.Touch.is_apart(x, _))
      a
    case Con{+q, rest} Tuple{_, b} Inr{z}:
      are.at(rest, x, y, b, z)

def apart.at(xs: T.Touches(), +ys: T.Touches(), +x: T.Touch, h: T.Touches.apart(xs, ys), g: St.In(x, xs)) -> T.Touches.are_apart(x, ys):
  match xs h g:
    case Nil{} _ z:
      Empty.absurd(T.Touches.are_apart(x, ys), z)
    case Con{+q, rest} Tuple{a, _} Inl{e}:
      %Equal.sym(T.Touch, x, q, e) : T.Touches.are_apart(_, ys)
      a
    case Con{+q, rest} Tuple{_, b} Inr{z}:
      apart.at(rest, ys, x, b, z)

# a step of the lane with ts, for the lane with xs
def aparts.go(xs: T.Touches(), +ts: T.Touches(), +e: Wr.Ev, t: Maybe<&2, T.Touch>, +q: {Wr.Ev.touch(e) == t : Maybe<&2, T.Touch>}, h: T.Touches.apart(xs, ts), +g: Ev.in(t, ts)) -> Ma.Aparts(xs, e):
  match xs t h:
    case Nil{} _ _:
      Unit{}
    case Con{+x, rest} None{} Tuple{_, b}:
      ((%Equal.sym(Maybe<&2, T.Touch>, Wr.Ev.touch(e), None{}, q) : Wr.Are.apart(Some{x}, _); Unit{}), aparts.go(rest, ts, e, None{}, q, b, g))
    case Con{+x, rest} Some{+y} Tuple{a, b}:
      ((%Equal.sym(Maybe<&2, T.Touch>, Wr.Ev.touch(e), Some{y}, q) : Wr.Are.apart(Some{x}, _); are.at(ts, x, y, a, g)), aparts.go(rest, ts, e, Some{y}, q, b, g))

def aparts(+xs: T.Touches(), +ts: T.Touches(), +e: Wr.Ev, h: T.Touches.apart(xs, ts), g: Ev.in(Wr.Ev.touch(e), ts)) -> Ma.Aparts(xs, e):
  aparts.go(xs, ts, e, Wr.Ev.touch(e), {==}, h, g)

# a step of the lane with xs, for the lane with ts
def back.go(ys: T.Touches(), +x: T.Touch, h: T.Touches.are_apart(x, ys), +e: Wr.Ev, +q: {Wr.Ev.touch(e) == Some{x} : Maybe<&2, T.Touch>}) -> Ma.Aparts(ys, e):
  match ys h:
    case Nil{} _:
      Unit{}
    case Con{+y, rest} Tuple{a, b}:
      ((%Equal.sym(Maybe<&2, T.Touch>, Wr.Ev.touch(e), Some{x}, q) : Wr.Are.apart(Some{y}, _); touch.sym(x, y, a)), back.go(rest, x, b, e, q))

def back.none(ys: T.Touches(), +e: Wr.Ev, +q: {Wr.Ev.touch(e) == None{} : Maybe<&2, T.Touch>}) -> Ma.Aparts(ys, e):
  match ys:
    case Nil{}:
      Unit{}
    case Con{+y, rest}:
      ((%Equal.sym(Maybe<&2, T.Touch>, Wr.Ev.touch(e), None{}, q) : Wr.Are.apart(Some{y}, _); Unit{}), back.none(rest, e, q))

def back.of(t: Maybe<&2, T.Touch>, +xs: T.Touches(), +ts: T.Touches(), +e: Wr.Ev, +q: {Wr.Ev.touch(e) == t : Maybe<&2, T.Touch>}, h: T.Touches.apart(xs, ts), g: Ev.in(t, xs)) -> Ma.Aparts(ts, e):
  match t:
    case None{}:
      back.none(ts, e, q)
    case Some{+x}:
      back.go(ts, x, apart.at(xs, ts, x, h, g), e, q)

def touched(t: Maybe<&2, T.Touch>, xs: T.Touches(), +e: Wr.Ev, h: Ev.in(t, xs), g: Ma.Aparts(xs, e)) -> Wr.Are.apart(t, Wr.Ev.touch(e)):
  match t xs h g:
    case None{} _ _ _:
      Unit{}
    case Some{+x} Nil{} z _:
      Empty.absurd(Wr.Are.apart(Some{x}, Wr.Ev.touch(e)), z)
    case Some{+x} Con{+y, rest} Inl{q} Tuple{a, _}:
      %Equal.sym(T.Touch, x, y, q) : Wr.Are.apart(Some{_}, Wr.Ev.touch(e))
      a
    case Some{+x} Con{+y, rest} Inr{z} Tuple{_, b}:
      touched(Some{x}, rest, e, z, b)

# LAW: what a lane does can go before all that another one does
def dos.past(es: Evs(), +xs: T.Touches(), +e: Wr.Ev, +m: Mm.Buffers, h: Evs.in(es, xs), +g: Ma.Aparts(xs, e)) -> {Wr.Dos(es, Wr.Do(e, m)) == Wr.Do(e, Wr.Dos(es, m)) : Mm.Buffers}:
  match es h:
    case Nil{} _:
      {==}
    case Con{+d, +rest} Tuple{a, b}:
      Equal.trans(Mm.Buffers, Wr.Dos(rest, Wr.Do(d, Wr.Do(e, m))), Wr.Dos(rest, Wr.Do(e, Wr.Do(d, m))), Wr.Do(e, Wr.Dos(rest, Wr.Do(d, m))),
        Equal.cong(Mm.Buffers, Mm.Buffers, z => Wr.Dos(rest, z), Wr.Do(d, Wr.Do(e, m)), Wr.Do(e, Wr.Do(d, m)),
          Equal.sym(Mm.Buffers, Wr.Do(e, Wr.Do(d, m)), Wr.Do(d, Wr.Do(e, m)), Wr.do.swap(d, e, m, touched(Wr.Ev.touch(d), xs, e, a, g)))),
        dos.past(rest, xs, e, Wr.Do(d, m), b, g))

def dos.append(es: Evs(), +fs: Evs(), +m: Mm.Buffers) -> {Wr.Dos(List.append(&2, Wr.Ev, es, fs), m) == Wr.Dos(fs, Wr.Dos(es, m)) : Mm.Buffers}:
  match es:
    case Nil{}:
      {==}
    case Con{+e, rest}:
      dos.append(rest, fs, Wr.Do(e, m))
