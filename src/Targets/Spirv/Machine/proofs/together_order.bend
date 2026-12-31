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

# All the lanes of a dispatch
# ---------------------------

# a lane in the middle of its part: k, a bound for its steps; bs, the buffers as it sees them alone; ts, all that it touches; t, what it leaves alone
type Part is Data:
  Part{k: Nat, l: Ln.Lane, bs: Mm.Buffers, me: Mm.Self, ts: T.Touches(), t: Mm.Buffers}

def Parts() -> Data:
  List<&2, Part>

def Lanes(ps: Parts()) -> Od.Lanes():
  match ps:
    case Nil{}:
      Nil{}
    case Con{Part{_, l, _, _, _, _}, rest}:
      Con{l, Lanes(rest)}

def Sum(ps: Parts()) -> Nat:
  match ps:
    case Nil{}:
      0n
    case Con{Part{k, _, _, _, _, _}, rest}:
      Nat.add(k, Sum(rest))

# all that they still do, one lane after the other
def Left(ps: Parts(), +c: Ln.Code) -> Evs():
  match ps:
    case Nil{}:
      Nil{}
    case Con{Part{k, l, bs, _, _, _}, rest}:
      List.append(&2, Wr.Ev, Log(k, c, l, bs), Left(rest, c))

def Words(ps: Parts()) -> List<&2, T.Touches()>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{Part{_, _, _, _, ts, _}, rest}:
      Con{ts, Words(rest)}

# each lane goes on, and sees the buffers rs of the dispatch as its own
def Held(+k: Nat, +l: Ln.Lane, +bs: Mm.Buffers, +me: Mm.Self, +ts: T.Touches(), +t: Mm.Buffers, +c: Ln.Code, +rs: Mm.Buffers) -> Data:
  K.P2(Goes(k, c, me, ts, t, l, bs), K.P2(Ma.View(ts, Mm.Self.lane(me), bs, bs), Ma.View(ts, Mm.Self.lane(me), bs, rs)))

def Helds(ps: Parts(), +c: Ln.Code, +rs: Mm.Buffers) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Part{+k, +l, +bs, +me, +ts, +t}, rest}:
      K.P2(Held(k, l, bs, me, ts, t, c, rs), Helds(rest, c, rs))

def From(+ts: T.Touches(), xs: List<&2, T.Touches()>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{x, rest}:
      K.P2(T.Touches.apart(ts, x), From(ts, rest))

# no two of them touch one word that one of them writes
def Apart(xs: List<&2, T.Touches()>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, +rest}:
      K.P2(From(x, rest), Apart(rest))

# xs: ys, some left out
def Some.of(ys: List<&2, T.Touches()>, xs: List<&2, T.Touches()>) -> Data:
  match ys xs:
    case Nil{} Nil{}:
      Unit
    case Nil{} Con{_, _}:
      Empty
    case Con{_, _} Nil{}:
      Unit
    case Con{y, +rest} Con{+x, +more}:
      Either<&2, &2, K.P2({x == y : T.Touches()}, Some.of(rest, more)), Some.of(rest, Con{x, more})>

def Among(e: Maybe<&2, T.Touch>, xs: List<&2, T.Touches()>) -> Data:
  match xs:
    case Nil{}:
      Empty
    case Con{x, rest}:
      Either<&2, &2, Ev.in(e, x), Among(e, rest)>

def some.all(xs: List<&2, T.Touches()>) -> Some.of(xs, xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, rest}:
      Inl{({==}, some.all(rest))}

def some.rest(+x: T.Touches(), xs: List<&2, T.Touches()>) -> Some.of(Con{x, xs}, xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+y, +rest}:
      Inr{some.all(Con{y, rest})}

def from.some(ys: List<&2, T.Touches()>, xs: List<&2, T.Touches()>, +ts: T.Touches(), h: Some.of(ys, xs), g: From(ts, ys)) -> From(ts, xs):
  match ys xs h g:
    case Nil{} Nil{} _ _:
      Unit{}
    case Nil{} Con{+x, +more} z _:
      Empty.absurd(From(ts, Con{x, more}), z)
    case Con{_, _} Nil{} _ _:
      Unit{}
    case Con{+y, +rest} Con{+x, +more} Inl{(e, h2)} Tuple{a, b}:
      ((%Equal.sym(T.Touches(), x, y, e) : T.Touches.apart(ts, _); a), from.some(rest, more, ts, h2, b))
    case Con{+y, +rest} Con{+x, +more} Inr{h2} Tuple{_, b}:
      from.some(rest, Con{x, more}, ts, h2, b)

# a step of one of the lanes ys, for a lane that is apart from them all
def among(ys: List<&2, T.Touches()>, +ts: T.Touches(), +e: Wr.Ev, h: Among(Wr.Ev.touch(e), ys), g: From(ts, ys)) -> Ma.Aparts(ts, e):
  match ys h g:
    case Nil{} z _:
      Empty.absurd(Ma.Aparts(ts, e), z)
    case Con{+y, rest} Inl{i} Tuple{a, _}:
      aparts(ts, y, e, a, i)
    case Con{+y, rest} Inr{i} Tuple{_, b}:
      among(rest, ts, e, i, b)

# the others, after a step of the lane with ts
def helds(ps: Parts(), +c: Ln.Code, +ts: T.Touches(), +me: Mm.Self, +e: Wr.Ev, +rs: Mm.Buffers, h: Helds(ps, c, rs), g: From(ts, Words(ps)), +i: Ev.in(Wr.Ev.touch(e), ts)) -> Helds(ps, c, Wr.Act(e, me, rs)):
  match ps h g:
    case Nil{} _ _:
      Unit{}
    case Con{Part{+k, +l, +bs, +own, +xs, +t}, rest} Tuple{(a, (b, d)), more} Tuple{x, y}:
      ((a, (b, Ma.view.other(xs, Mm.Self.lane(own), me, e, bs, rs, d, back.of(Wr.Ev.touch(e), ts, xs, e, {==}, x, i)))), helds(rest, c, ts, me, e, rs, more, y, i))

# A step
# ------

# the run r comes from the lanes ps by one step: qs, the lanes then. All that they write stays the same
def Turned(+ps: Parts(), +c: Ln.Code, +rs: Mm.Buffers, +n: Nat, +r: Ds.Run) -> Type:
  Sigma<&2, &1, Parts(), qs => Sigma<&2, &1, Wr.Ev, e => Sigma<&2, &1, Mm.Self, me => Sigma<&2, &1,
    K.P2(K.P2(K.P2({r == Ds.Run.on{Lanes(qs), Wr.Act(e, me, rs)} : Ds.Run}, L.Le(1n+Sum(qs), n)), K.P2(Helds(qs, c, Wr.Act(e, me, rs)), Apart(Words(qs)))),
      K.P2(Some.of(Words(ps), Words(qs)), Among(Wr.Ev.touch(e), Words(ps)))),
    _ => @+m: Mm.Buffers -> {Wr.Dos(Left(qs, c), Wr.Do(e, m)) == Wr.Dos(Left(ps, c), m) : Mm.Buffers}>>>>

def Buffers.of(s: Maybe<&2, Ln.Stepped>, bs: Mm.Buffers) -> Mm.Buffers:
  match s:
    case None{}:
      bs
    case Some{Ln.Stepped{_, ds}}:
      ds

# what the lanes ps with the first one after the step s still do
def Left.one(+e: Wr.Ev, s: Maybe<&2, Ln.Stepped>, +j: Nat, +c: Ln.Code, more: Evs()) -> Evs():
  Con{e, List.append(&2, Wr.Ev, Log.after(s, m => ds => Log(j, c, m, ds)), more)}

def one.go(s: Maybe<&2, Ln.Stepped>, +j: Nat, +l: Ln.Lane, +bs: Mm.Buffers, +me: Mm.Self, +ts: T.Touches(), +t: Mm.Buffers, +rest: Parts(), +c: Ln.Code, +rs: Mm.Buffers, +e: Wr.Ev,
  +i: Ev.in(Wr.Ev.touch(e), ts), a: L.After(s, m => ds => Goes(j, c, me, ts, t, m, ds), t), q: {s == St.Turn(s, Wr.Act(e, me, bs)) : Maybe<&2, Ln.Stepped>},
  +self: Ma.View(ts, Mm.Self.lane(me), bs, bs), +view: Ma.View(ts, Mm.Self.lane(me), bs, rs), h: Helds(rest, c, rs), +g: From(ts, Words(rest)), +g2: Apart(Words(rest)),
  z: {Left(Con{Part{1n+j, l, bs, me, ts, t}, rest}, c) == Left.one(e, s, j, c, Left(rest, c)) : Evs()}) ->
  Turned(Con{Part{1n+j, l, bs, me, ts, t}, rest}, c, rs, 1n+Nat.add(j, Sum(rest)), Ds.Run.after(St.Turn(s, Wr.Act(e, me, rs)), Nil{}, Lanes(rest))):
  match s:
    case None{}:
      Empty.absurd(Turned(Con{Part{1n+j, l, bs, me, ts, t}, rest}, c, rs, 1n+Nat.add(j, Sum(rest)), Ds.Run.unsupported{}), a)
    case Some{Ln.Stepped{None{}, +ds}}:
      (rest, (e, (me, (((({==}, K.le.right(j, Sum(rest))), (helds(rest, c, ts, me, e, rs, h, g, i), g2)), (some.rest(ts, Words(rest)), Inl{i})),
        +m => Equal.cong(Evs(), Mm.Buffers, x => Wr.Dos(x, m), Con{e, Left(rest, c)}, Left(Con{Part{1n+j, l, bs, me, ts, t}, rest}, c),
          Equal.sym(Evs(), Left(Con{Part{1n+j, l, bs, me, ts, t}, rest}, c), Con{e, Left(rest, c)}, z))))))
    case Some{Ln.Stepped{Some{+m2}, +ds}}:
      +d : {ds == Wr.Act(e, me, bs) : Mm.Buffers} = Equal.cong(Maybe<&2, Ln.Stepped>, Mm.Buffers, x => Buffers.of(x, bs), Some{Ln.Stepped{Some{m2}, ds}}, Some{Ln.Stepped{Some{m2}, Wr.Act(e, me, bs)}}, q)
      +d2 = Equal.sym(Mm.Buffers, ds, Wr.Act(e, me, bs), d)
      (Con{Part{j, m2, ds, me, ts, t}, rest}, (e, (me, (((({==}, K.le.refl(Nat.add(j, Sum(rest)))),
        (((a, ((%d2 : Ma.View(ts, Mm.Self.lane(me), _, _); Ma.view.own(ts, Mm.Self.lane(me), me, e, bs, bs, self, {==})), (%d2 : Ma.View(ts, Mm.Self.lane(me), _, Wr.Act(e, me, rs)); Ma.view.own(ts, Mm.Self.lane(me), me, e, bs, rs, view, {==})))),
          helds(rest, c, ts, me, e, rs, h, g, i)), (g, g2))), (some.all(Con{ts, Words(rest)}), Inl{i})),
        +m => Equal.cong(Evs(), Mm.Buffers, x => Wr.Dos(x, m), Con{e, List.append(&2, Wr.Ev, Log(j, c, m2, ds), Left(rest, c))}, Left(Con{Part{1n+j, l, bs, me, ts, t}, rest}, c),
          Equal.sym(Evs(), Left(Con{Part{1n+j, l, bs, me, ts, t}, rest}, c), Con{e, List.append(&2, Wr.Ev, Log(j, c, m2, ds), Left(rest, c))}, z))))))

def one(+j: Nat, +l: Ln.Lane, +bs: Mm.Buffers, +me: Mm.Self, +ts: T.Touches(), +t: Mm.Buffers, +rest: Parts(), +c: Ln.Code, +rs: Mm.Buffers,
  a: Held(1n+j, l, bs, me, ts, t, c, rs), h: Helds(rest, c, rs), +g: From(ts, Words(rest)), +g2: Apart(Words(rest))) ->
  Turned(Con{Part{1n+j, l, bs, me, ts, t}, rest}, c, rs, 1n+Nat.add(j, Sum(rest)), Ds.Run.after(Ln.Lane.step(l, c, rs), Nil{}, Lanes(rest))):
  match a:
    case ((+f, w), (+self, +view)):
      %Equal.sym(Maybe<&2, Ln.Stepped>, Ln.Lane.step(l, c, rs), St.Turn(Ln.Lane.step(l, c, bs), Wr.Act(St.Ev(l, c), me, rs)), St.step(l, ts, Mm.Self.lane(me), me, c, bs, rs, {==}, self, view, f)) :
        Turned(Con{Part{1n+j, l, bs, me, ts, t}, rest}, c, rs, 1n+Nat.add(j, Sum(rest)), Ds.Run.after(_, Nil{}, Lanes(rest)))
      one.go(Ln.Lane.step(l, c, bs), j, l, bs, me, ts, t, rest, c, rs, St.Ev(l, c), fair.in(l, c, me, ts, bs, f), w, St.step(l, ts, Mm.Self.lane(me), me, c, bs, bs, {==}, self, self, f), self, view, h, g, g2, {==})

def up(+k: Nat, +l: Ln.Lane, +bs: Mm.Buffers, +me: Mm.Self, +ts: T.Touches(), +t: Mm.Buffers, +ps: Parts(), +c: Ln.Code, +rs: Mm.Buffers, +n: Nat, +i: Nat,
  a: Held(k, l, bs, me, ts, t, c, rs), +g: From(ts, Words(ps)), h: Turned(ps, c, rs, n, Od.At(Lanes(ps), i, c, rs))) ->
  Turned(Con{Part{k, l, bs, me, ts, t}, ps}, c, rs, Nat.add(k, n), Od.At(Con{l, Lanes(ps)}, 1n+i, c, rs)):
  match a h:
    case Tuple{+go, (self, view)} Tuple{+qs, (+e, (+who, ((((r, le), (hs, ap)), (+so, +am)), same)))}:
      +x = among(Words(ps), ts, e, am, g)
      (Con{Part{k, l, bs, me, ts, t}, qs}, (e, (who, ((((Equal.trans(Ds.Run, Od.At(Con{l, Lanes(ps)}, 1n+i, c, rs), Od.Adds(l, Od.At(Lanes(ps), i, c, rs)), Ds.Run.on{Con{l, Lanes(qs)}, Wr.Act(e, who, rs)},
          Od.lane.con(List.drop(&2, Ln.Lane, Lanes(ps), i), l, List.take(&2, Ln.Lane, Lanes(ps), i), c, rs),
          Equal.cong(Ds.Run, Ds.Run, y => Od.Adds(l, y), Od.At(Lanes(ps), i, c, rs), Ds.Run.on{Lanes(qs), Wr.Act(e, who, rs)}, r)),
          (%K.add.succ(k, Sum(qs)) : L.Le(_, Nat.add(k, n)); K.le.mono(k, 1n+Sum(qs), n, le))),
        (((go, (self, Ma.view.other(ts, Mm.Self.lane(me), who, e, bs, rs, view, x))), hs), (from.some(Words(ps), Words(qs), ts, so, g), ap))), (Inl{({==}, so)}, Inr{am})),
        +m => K.trans4(Mm.Buffers, Wr.Dos(List.append(&2, Wr.Ev, Log(k, c, l, bs), Left(qs, c)), Wr.Do(e, m)), Wr.Dos(Left(qs, c), Wr.Dos(Log(k, c, l, bs), Wr.Do(e, m))),
          Wr.Dos(Left(qs, c), Wr.Do(e, Wr.Dos(Log(k, c, l, bs), m))), Wr.Dos(Left(ps, c), Wr.Dos(Log(k, c, l, bs), m)), Wr.Dos(List.append(&2, Wr.Ev, Log(k, c, l, bs), Left(ps, c)), m),
          dos.append(Log(k, c, l, bs), Left(qs, c), Wr.Do(e, m)),
          Equal.cong(Mm.Buffers, Mm.Buffers, y => Wr.Dos(Left(qs, c), y), Wr.Dos(Log(k, c, l, bs), Wr.Do(e, m)), Wr.Do(e, Wr.Dos(Log(k, c, l, bs), m)),
            dos.past(Log(k, c, l, bs), ts, e, m, log.in(k, c, me, ts, t, l, bs, go), x)),
          same(Wr.Dos(Log(k, c, l, bs), m)),
          Equal.sym(Mm.Buffers, Wr.Dos(List.append(&2, Wr.Ev, Log(k, c, l, bs), Left(ps, c)), m), Wr.Dos(Left(ps, c), Wr.Dos(Log(k, c, l, bs), m)), dos.append(Log(k, c, l, bs), Left(ps, c), m)))))))

def turn(ps: Parts(), i: Nat, +c: Ln.Code, +rs: Mm.Buffers, h: L.Le(1n+i, List.length(&2, Ln.Lane, Lanes(ps))), a: Helds(ps, c, rs), g: Apart(Words(ps))) ->
  Turned(ps, c, rs, Sum(ps), Od.At(Lanes(ps), i, c, rs)):
  match ps i a g:
    case Nil{} +i _ _:
      K.ff(Turned(Nil{}, c, rs, 0n, Od.At(Nil{}, i, c, rs)), h)
    case Con{Part{0n, +l, +bs, +me, +ts, +t}, +rest} +i Tuple{(z, _), _} _:
      Empty.absurd(Turned(Con{Part{0n, l, bs, me, ts, t}, rest}, c, rs, Sum(rest), Od.At(Con{l, Lanes(rest)}, i, c, rs)), z)
    case Con{Part{1n++j, +l, +bs, +me, +ts, +t}, +rest} 0n Tuple{x, y} Tuple{+u, +v}:
      one(j, l, bs, me, ts, t, rest, c, rs, x, y, u, v)
    case Con{Part{1n++j, +l, +bs, +me, +ts, +t}, +rest} 1n++i Tuple{x, y} Tuple{+u, +v}:
      up(1n+j, l, bs, me, ts, t, rest, c, rs, Sum(rest), i, x, u, turn(rest, i, c, rs, h, y, v))

# All steps
# ---------

# all that the lanes still do gives t
def Good(+k: Nat, +c: Ln.Code, +t: Mm.Buffers, r: Ds.Run) -> Type:
  match r:
    case Ds.Run.unsupported{}:
      Empty
    case Ds.Run.on{+ls, +rs}:
      Sigma<&2, &1, Parts(), ps => K.P2(K.P2({ls == Lanes(ps) : Od.Lanes()}, L.Le(Sum(ps), k)), K.P2(K.P2(Helds(ps, c, rs), Apart(Words(ps))), {Wr.Dos(Left(ps, c), Mm.Buffers.settle(rs)) == t : Mm.Buffers}))>

def next.of(+q: Nat, +c: Ln.Code, +t: Mm.Buffers, +ps: Parts(), +rs: Mm.Buffers, +r: Ds.Run, +le: L.Le(Sum(ps), 1n+q), +w: {Wr.Dos(Left(ps, c), Mm.Buffers.settle(rs)) == t : Mm.Buffers},
  h: Turned(ps, c, rs, Sum(ps), r)) -> Good(q, c, t, r):
  match h:
    case (+qs, (+e, (+me, ((((d, g), (hs, ap)), _), same)))):
      %Equal.sym(Ds.Run, r, Ds.Run.on{Lanes(qs), Wr.Act(e, me, rs)}, d) : Good(q, c, t, _)
      (qs, (({==}, K.le.trans(1n+Sum(qs), Sum(ps), 1n+q, g, le)), ((hs, ap),
        K.trans3(Mm.Buffers, Wr.Dos(Left(qs, c), Mm.Buffers.settle(Wr.Act(e, me, rs))), Wr.Dos(Left(qs, c), Wr.Do(e, Mm.Buffers.settle(rs))), Wr.Dos(Left(ps, c), Mm.Buffers.settle(rs)), t,
          Equal.cong(Mm.Buffers, Mm.Buffers, y => Wr.Dos(Left(qs, c), y), Mm.Buffers.settle(Wr.Act(e, me, rs)), Wr.Do(e, Mm.Buffers.settle(rs)), Wr.settled(e, me, rs)), same(Mm.Buffers.settle(rs)), w))))

def next(+q: Nat, +i: Nat, +c: Ln.Code, +t: Mm.Buffers, +ls: Od.Lanes(), +rs: Mm.Buffers, h: L.Le(1n+i, List.length(&2, Ln.Lane, ls)), g: Good(1n+q, c, t, Ds.Run.on{ls, rs})) -> Good(q, c, t, Od.At(ls, i, c, rs)):
  match g:
    case (+ps, ((+e, +le), ((hs, ap), w))):
      %Equal.sym(Od.Lanes(), ls, Lanes(ps), e) : Good(q, c, t, Od.At(_, i, c, rs))
      next.of(q, c, t, ps, rs, Od.At(Lanes(ps), i, c, rs), le, w, turn(ps, i, c, rs, (%e : L.Le(1n+i, List.length(&2, Ln.Lane, _)); h), hs, ap))

def none.left(ps: Parts(), +c: Ln.Code, +l: Ln.Lane, +ls: Od.Lanes(), +rs: Mm.Buffers, e: {Con{l, ls} == Lanes(ps) : Od.Lanes()}, le: L.Le(Sum(ps), 0n), h: Helds(ps, c, rs)) -> Empty:
  match ps h:
    case Nil{} _:
      K.ff(Empty, Equal.cong(Od.Lanes(), Bool, x => List.is_empty(&2, Ln.Lane, x), Con{l, ls}, Nil{}, e))
    case Con{Part{0n, _, _, _, _, _}, _} Tuple{(z, _), _}:
      z
    case Con{Part{1n+_, _, _, _, _, _}, _} _:
      K.ff(Empty, le)

def over.end(ps: Parts(), +c: Ln.Code, +t: Mm.Buffers, +rs: Mm.Buffers, e: {Nil{} == Lanes(ps) : Od.Lanes()}, w: {Wr.Dos(Left(ps, c), Mm.Buffers.settle(rs)) == t : Mm.Buffers}) -> L.End(rs, t):
  match ps:
    case Nil{}:
      w
    case Con{Part{+k, +l, +bs, +me, +ts, +t2}, +rest}:
      K.ff(L.End(rs, t), Equal.cong(Od.Lanes(), Bool, x => Bool.not(List.is_empty(&2, Ln.Lane, x)), Nil{}, Con{l, Lanes(rest)}, e))

def ends(k: Nat, +c: Ln.Code, +t: Mm.Buffers, r: Ds.Run, +order: List<&2, Nat>, g: Good(k, c, t, r)) -> Od.Done(k, c, t, r, order):
  match k r g:
    case +k Ds.Run.unsupported{} z:
      Empty.absurd(Od.Done(k, c, t, Ds.Run.unsupported{}, order), z)
    case +k Ds.Run.on{Nil{}, +rs} Tuple{+ps, ((e, _), (_, w))}:
      Od.done.now(k, c, t, rs, order, over.end(ps, c, t, rs, e, w))
    case 0n Ds.Run.on{Con{+l, +ls}, +rs} Tuple{+ps, ((e, le), ((hs, _), _))}:
      Empty.absurd(Od.Done(0n, c, t, Ds.Run.on{Con{l, ls}, rs}, order), none.left(ps, c, l, ls, rs, e, le, hs))
    case 1n++q Ds.Run.on{Con{+l, +ls}, +rs} g:
      +i = Od.Index(order, List.length(&2, Ln.Lane, ls))
      Od.done.next(q, c, t, l, ls, rs, order, ends(q, c, t, Od.At(Con{l, ls}, i, c, rs), Od.Rest(order), next(q, i, c, t, Con{l, ls}, rs, Od.index.le(order, List.length(&2, Ln.Lane, ls)), g)))

# LAW: lanes that are apart end in each order, and what they write is what they write one after the other
def any_order(+ps: Parts(), +c: Ln.Code, +rs: Mm.Buffers, +order: List<&2, Nat>, h: Helds(ps, c, rs), g: Apart(Words(ps))) ->
  Od.Done(Sum(ps), c, Wr.Dos(Left(ps, c), Mm.Buffers.settle(rs)), Ds.Run.on{Lanes(ps), rs}, order):
  ends(Sum(ps), c, Wr.Dos(Left(ps, c), Mm.Buffers.settle(rs)), Ds.Run.on{Lanes(ps), rs}, order, (ps, (({==}, K.le.refl(Sum(ps))), ((h, g), {==}))))
