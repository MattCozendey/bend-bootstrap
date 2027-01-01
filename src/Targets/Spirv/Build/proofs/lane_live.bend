# One hop of a run that keeps a rule
# ==================================
#
# A run that keeps the rule q and comes to the function of a stop, or ends well, is the run without the rule on its way: when that one goes to a function f first (Ho.run of ../../../../Compiler/Native/proofs/hop.bend), the run with the rule goes to f too.
# LEMMAs: on, back.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Native/proofs/leg.bend as Leg
import ../../../../Compiler/Native/proofs/hop.bend as Ho
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/checked_passes.bend as Pc
import ../../../../Compiler/Native/proofs/checked_same.bend as Cs
import ../../../../Compiler/Native/proofs/checked_leg.bend as Clg
import ../../../../Compiler/Native/proofs/checked_lives.bend as Cl
import ../../../../Compiler/Native/proofs/checked_hits.bend as Ch
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lane_ruled.bend as Ru
import ./lane_mute.bend as Mu

def Words() -> Data:
  List<&2, Nt.Wd>

def Funs() -> Data:
  List<&2, Nt.Fun>

# where a run goes: to the function of a stop, or to its end
type Aim is Data:
  Aim.go{g: P.Stop}
  Aim.end{r: Nt.Res}

def Live(+q: Ck.Rule, a: Aim, +n: Nat, +c: Nt.Ins, +ws: Words(), +s: Nt.State, +fs: Funs()) -> Data:
  match a:
    case Aim.go{+g}:
      Pc.Passes(q, n, c, ws, s, fs, g)
    case Aim.end{+r}:
      Gc.And({Ck.Ins.run(q, n, c, ws, s, fs) == r : Nt.Res}, {Cs.Bad(r) == False{} : Bool})

# the function f comes: it is that of the stop, or the run goes on in it
def At(+q: Ck.Rule, +a: Aim, +j: Nat, +f: Nt.Fn, +us: Words(), +t: Nt.State, +fs: Funs()) -> Data:
  Hp.Ex(Nt.Ins, b => Gc.And({Nt.Fun.code(Ck.Plain.find(q, fs, f), List.length(&2, Nt.Wd, us)) == Some{b} : Maybe<&2, Nt.Ins>}, Gc.Alt({a == Aim.go{P.Stop{j, f, us, t}} : Aim}, Live(q, a, j, b, us, t, fs))))

# The first jump
# --------------

def Shape(+r: Nt.Res, +j: Nat, +f: Nt.Fn, +us: Words(), +t: Nt.State, +fs: Funs()) -> Data:
  Hp.Ex(Nt.Ins, b => Gc.And({Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, us)) == Some{b} : Maybe<&2, Nt.Ins>},
    Gc.Alt({r == Leg.jump(j, f, us, t) : Nt.Res}, Hp.Ex(Nt.Wd, x => Gc.And({r == Leg.goto(j, x, us, t) : Nt.Res}, {Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>})))))

def Is.tail.fun(ws: Words(), n: Nat) -> Bool:
  match ws n:
    case Con{Nt.Wd.fun{_}, _} 1n+_:
      True{}
    case _ _:
      False{}

def Is.tail.wd(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.flat{ws, n}:
      Is.tail.fun(ws, n)
    case _:
      False{}

def Is.tail(r: Nt.Res) -> Bool:
  match r:
    case Nt.Res.ret{w, _}:
      Is.tail.wd(w)
    case _:
      False{}

def no(-G: Type, +r: Nt.Res, +j: Nat, +f: Nt.Fn, +us: Words(), +t: Nt.State, n: {Is.tail(r) == False{} : Bool}, e: {r == Ho.tail(j, f, us, t) : Nt.Res}) -> G:
  K.ft(G, Equal.trans(Bool, True{}, Is.tail(r), False{}, Equal.sym(Bool, Is.tail(r), True{}, Equal.cong(Nt.Res, Bool, x => Is.tail(x), r, Ho.tail(j, f, us, t), e)), n))

# what a tail has
def Get.n(r: Nt.Res) -> Nat:
  match r:
    case Nt.Res.ret{Nt.Wd.flat{_, 1n+p}, _}:
      p
    case _:
      0n

def Get.f(r: Nt.Res) -> Nt.Fn:
  match r:
    case Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.fun{f}, _}, _}, _}:
      f
    case _:
      Nt.Fn.rt{0n}

def Get.ws(r: Nt.Res) -> Words():
  match r:
    case Nt.Res.ret{Nt.Wd.flat{Con{_, ws}, _}, _}:
      ws
    case _:
      Nil{}

def Get.s(r: Nt.Res, s0: Nt.State) -> Nt.State:
  match r:
    case Nt.Res.ret{_, s}:
      s
    case _:
      s0

# two tails that are the same
def same(-P: Nat -> Nt.Fn -> Words() -> Nt.State -> Data, +j: Nat, +f: Nt.Fn, +us: Words(), +t: Nt.State, +j2: Nat, +f2: Nt.Fn, +us2: Words(), +t2: Nt.State, +e: {Ho.tail(j, f, us, t) == Ho.tail(j2, f2, us2, t2) : Nt.Res}, h: P(j)(f)(us)(t)) -> P(j2)(f2)(us2)(t2):
  %Equal.cong(Nt.Res, Nat, x => Get.n(x), Ho.tail(j, f, us, t), Ho.tail(j2, f2, us2, t2), e) : P(_)(f2)(us2)(t2)
  %Equal.cong(Nt.Res, Nt.Fn, x => Get.f(x), Ho.tail(j, f, us, t), Ho.tail(j2, f2, us2, t2), e) : P(j)(_)(us2)(t2)
  %Equal.cong(Nt.Res, Words(), x => Get.ws(x), Ho.tail(j, f, us, t), Ho.tail(j2, f2, us2, t2), e) : P(j)(f)(_)(t2)
  %Equal.cong(Nt.Res, Nt.State, x => Get.s(x, t), Ho.tail(j, f, us, t), Ho.tail(j2, f2, us2, t2), e) : P(j)(f)(us)(_)
  h

def shape.jump(b: Maybe<&2, Nt.Ins>, +p: Nat, +f0: Nt.Fn, +ws: Words(), +s: Nt.State, +fs: Funs(), +j: Nat, +f: Nt.Fn, +us: Words(), +t: Nt.State, +eb: {Nt.Fun.code(Nt.Fun.find(fs, f0), List.length(&2, Nt.Wd, ws)) == b : Maybe<&2, Nt.Ins>}, +e: {Nt.Res.code(b, _ => Ho.tail(p, f0, ws, s)) == Ho.tail(j, f, us, t) : Nt.Res}) ->
  Shape(Leg.jump(p, f0, ws, s), j, f, us, t, fs):
  match b:
    case Some{+c}:
      same(j9 => f9 => us9 => t9 => Shape(Leg.jump(p, f0, ws, s), j9, f9, us9, t9, fs), p, f0, ws, s, j, f, us, t, e, (c, (eb, Inl{{==}})))
    case None{}:
      no(Shape(Leg.jump(p, f0, ws, s), j, f, us, t, fs), Nt.Res.wrong{}, j, f, us, t, {==}, e)

def shape.goto.if(b: Bool, +c: Nt.Ins, +p: Nat, +x: Nt.Wd, +f0: Nt.Fn, +ws: Words(), +s: Nt.State, +fs: Funs(), +j: Nat, +f: Nt.Fn, +us: Words(), +t: Nt.State, +ex: {Nt.Wd.fn(x) == Some{f0} : Maybe<&2, Nt.Fn>},
  +eb: {Nt.Fun.code(Nt.Fun.find(fs, f0), List.length(&2, Nt.Wd, ws)) == Nt.Fun.code.if(b, c) : Maybe<&2, Nt.Ins>}, +e: {Nt.Res.goto.if(b, c, _ => Ho.tail(p, f0, ws, s)) == Ho.tail(j, f, us, t) : Nt.Res}) -> Shape(Leg.goto(p, x, ws, s), j, f, us, t, fs):
  match b:
    case True{}:
      same(j9 => f9 => us9 => t9 => Shape(Leg.goto(p, x, ws, s), j9, f9, us9, t9, fs), p, f0, ws, s, j, f, us, t, e, (c, (eb, Inr{(x, ({==}, ex))})))
    case False{}:
      no(Shape(Leg.goto(p, x, ws, s), j, f, us, t, fs), Nt.Res.trap{}, j, f, us, t, {==}, e)

def shape.goto.at(d: Maybe<&2, Nt.Fun>, +p: Nat, +x: Nt.Wd, +f0: Nt.Fn, +ws: Words(), +s: Nt.State, +fs: Funs(), +j: Nat, +f: Nt.Fn, +us: Words(), +t: Nt.State, +ex: {Nt.Wd.fn(x) == Some{f0} : Maybe<&2, Nt.Fn>}, +ed: {Nt.Fun.find(fs, f0) == d : Maybe<&2, Nt.Fun>},
  +e: {Nt.Res.goto(d, List.length(&2, Nt.Wd, ws), _ => Ho.tail(p, f0, ws, s)) == Ho.tail(j, f, us, t) : Nt.Res}) -> Shape(Leg.goto(p, x, ws, s), j, f, us, t, fs):
  match d:
    case Some{Nt.Fun{+g, +m, +c}}:
      shape.goto.if(Nat.is_eq(m, List.length(&2, Nt.Wd, ws)), c, p, x, f0, ws, s, fs, j, f, us, t, ex, Equal.cong(Maybe<&2, Nt.Fun>, Maybe<&2, Nt.Ins>, y => Nt.Fun.code(y, List.length(&2, Nt.Wd, ws)), Nt.Fun.find(fs, f0), Some{Nt.Fun{g, m, c}}, ed), e)
    case None{}:
      no(Shape(Leg.goto(p, x, ws, s), j, f, us, t, fs), Nt.Res.wrong{}, j, f, us, t, {==}, e)

def shape.goto(m: Maybe<&2, Nt.Fn>, +p: Nat, +x: Nt.Wd, +ws: Words(), +s: Nt.State, +fs: Funs(), +j: Nat, +f: Nt.Fn, +us: Words(), +t: Nt.State, +ex: {Nt.Wd.fn(x) == m : Maybe<&2, Nt.Fn>},
  +e: {Nt.Res.goto(Nt.Fun.named(fs, m), List.length(&2, Nt.Wd, ws), _ => Ho.tail(p, Ho.Name(m), ws, s)) == Ho.tail(j, f, us, t) : Nt.Res}) -> Shape(Leg.goto(p, x, ws, s), j, f, us, t, fs):
  match m:
    case Some{+f0}:
      shape.goto.at(Nt.Fun.find(fs, f0), p, x, f0, ws, s, fs, j, f, us, t, ex, {==}, e)
    case None{}:
      no(Shape(Leg.goto(p, x, ws, s), j, f, us, t, fs), Nt.Res.wrong{}, j, f, us, t, {==}, e)

def shape.none(ws: Words(), +p: Nat, +s: Nt.State, +j: Nat, +f: Nt.Fn, +us: Words(), +t: Nt.State, +fs: Funs(), +e: {Ru.Hop.goto(p, ws, s, fs) == Ho.tail(j, f, us, t) : Nt.Res}) -> Shape(Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.none{}, ws}, 1n+p}, s}, j, f, us, t, fs):
  match ws:
    case Con{+x, +vs}:
      shape.goto(Nt.Wd.fn(x), p, x, vs, s, fs, j, f, us, t, {==}, e)
    case Nil{}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.none{}, Nil{}}, 1n+p}, s}, j, f, us, t, fs), Nt.Res.wrong{}, j, f, us, t, {==}, e)

def shape.head(w: Nt.Wd, +vs: Words(), +p: Nat, +s: Nt.State, +j: Nat, +f: Nt.Fn, +us: Words(), +t: Nt.State, +fs: Funs(), +e: {Ru.Hop.fun(p, Con{w, vs}, s, fs) == Ho.tail(j, f, us, t) : Nt.Res}) -> Shape(Nt.Res.ret{Nt.Wd.flat{Con{w, vs}, 1n+p}, s}, j, f, us, t, fs):
  match w:
    case Nt.Wd.ptr{+t0, +d0, +a0, +u0}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.ptr{t0, d0, a0, u0}, vs}, 1n+p}, s}, j, f, us, t, fs), Nt.Res.wrong{}, j, f, us, t, {==}, e)
    case Nt.Wd.ctor{+k0}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.ctor{k0}, vs}, 1n+p}, s}, j, f, us, t, fs), Nt.Res.wrong{}, j, f, us, t, {==}, e)
    case Nt.Wd.odd{+k0}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.odd{k0}, vs}, 1n+p}, s}, j, f, us, t, fs), Nt.Res.wrong{}, j, f, us, t, {==}, e)
    case Nt.Wd.lab{+k0}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.lab{k0}, vs}, 1n+p}, s}, j, f, us, t, fs), Nt.Res.wrong{}, j, f, us, t, {==}, e)
    case Nt.Wd.rfl{}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.rfl{}, vs}, 1n+p}, s}, j, f, us, t, fs), Nt.Res.wrong{}, j, f, us, t, {==}, e)
    case Nt.Wd.opq{}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.opq{}, vs}, 1n+p}, s}, j, f, us, t, fs), Nt.Res.wrong{}, j, f, us, t, {==}, e)
    case Nt.Wd.nil{}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.nil{}, vs}, 1n+p}, s}, j, f, us, t, fs), Nt.Res.wrong{}, j, f, us, t, {==}, e)
    case Nt.Wd.nat{+n0}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.nat{n0}, vs}, 1n+p}, s}, j, f, us, t, fs), Nt.Res.wrong{}, j, f, us, t, {==}, e)
    case Nt.Wd.word{+n0, +w0}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.word{n0, w0}, vs}, 1n+p}, s}, j, f, us, t, fs), Nt.Res.wrong{}, j, f, us, t, {==}, e)
    case Nt.Wd.u32{+w0}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.u32{w0}, vs}, 1n+p}, s}, j, f, us, t, fs), Nt.Res.wrong{}, j, f, us, t, {==}, e)
    case Nt.Wd.fun{+f0}:
      shape.jump(Nt.Fun.code(Nt.Fun.find(fs, f0), List.length(&2, Nt.Wd, vs)), p, f0, vs, s, fs, j, f, us, t, {==}, e)
    case Nt.Wd.exp{+f0}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.exp{f0}, vs}, 1n+p}, s}, j, f, us, t, fs), Nt.Res.wrong{}, j, f, us, t, {==}, e)
    case Nt.Wd.none{}:
      shape.none(vs, p, s, j, f, us, t, fs, e)
    case Nt.Wd.hdr{+n0, +f0}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.hdr{n0, f0}, vs}, 1n+p}, s}, j, f, us, t, fs), Nt.Res.wrong{}, j, f, us, t, {==}, e)
    case Nt.Wd.fwd{+a0}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.fwd{a0}, vs}, 1n+p}, s}, j, f, us, t, fs), Nt.Res.wrong{}, j, f, us, t, {==}, e)
    case Nt.Wd.adr{+a0}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.adr{a0}, vs}, 1n+p}, s}, j, f, us, t, fs), Nt.Res.wrong{}, j, f, us, t, {==}, e)
    case Nt.Wd.num{+n0}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.num{n0}, vs}, 1n+p}, s}, j, f, us, t, fs), Nt.Res.wrong{}, j, f, us, t, {==}, e)
    case Nt.Wd.arr{+a0, +s0, +k0, +u0}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.arr{a0, s0, k0, u0}, vs}, 1n+p}, s}, j, f, us, t, fs), Nt.Res.wrong{}, j, f, us, t, {==}, e)
    case Nt.Wd.flat{+ws0, +n0}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.flat{ws0, n0}, vs}, 1n+p}, s}, j, f, us, t, fs), Nt.Res.wrong{}, j, f, us, t, {==}, e)
    case Nt.Wd.slot{+a0, +n0}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.slot{a0, n0}, vs}, 1n+p}, s}, j, f, us, t, fs), Nt.Res.wrong{}, j, f, us, t, {==}, e)
    case Nt.Wd.raw{+bs0}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.raw{bs0}, vs}, 1n+p}, s}, j, f, us, t, fs), Nt.Res.wrong{}, j, f, us, t, {==}, e)

def shape.zero.head(w: Nt.Wd, +vs: Words(), +s: Nt.State, +j: Nat, +f: Nt.Fn, +us: Words(), +t: Nt.State, +fs: Funs(), +e: {Nt.Res.ret{Nt.Wd.flat{Con{w, vs}, 0n}, s} == Ho.tail(j, f, us, t) : Nt.Res}) -> Shape(Nt.Res.ret{Nt.Wd.flat{Con{w, vs}, 0n}, s}, j, f, us, t, fs):
  match w:
    case Nt.Wd.ptr{+t0, +d0, +a0, +u0}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.ptr{t0, d0, a0, u0}, vs}, 0n}, s}, j, f, us, t, fs), Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.ptr{t0, d0, a0, u0}, vs}, 0n}, s}, j, f, us, t, {==}, e)
    case Nt.Wd.ctor{+k0}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.ctor{k0}, vs}, 0n}, s}, j, f, us, t, fs), Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.ctor{k0}, vs}, 0n}, s}, j, f, us, t, {==}, e)
    case Nt.Wd.odd{+k0}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.odd{k0}, vs}, 0n}, s}, j, f, us, t, fs), Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.odd{k0}, vs}, 0n}, s}, j, f, us, t, {==}, e)
    case Nt.Wd.lab{+k0}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.lab{k0}, vs}, 0n}, s}, j, f, us, t, fs), Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.lab{k0}, vs}, 0n}, s}, j, f, us, t, {==}, e)
    case Nt.Wd.rfl{}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.rfl{}, vs}, 0n}, s}, j, f, us, t, fs), Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.rfl{}, vs}, 0n}, s}, j, f, us, t, {==}, e)
    case Nt.Wd.opq{}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.opq{}, vs}, 0n}, s}, j, f, us, t, fs), Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.opq{}, vs}, 0n}, s}, j, f, us, t, {==}, e)
    case Nt.Wd.nil{}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.nil{}, vs}, 0n}, s}, j, f, us, t, fs), Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.nil{}, vs}, 0n}, s}, j, f, us, t, {==}, e)
    case Nt.Wd.nat{+n0}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.nat{n0}, vs}, 0n}, s}, j, f, us, t, fs), Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.nat{n0}, vs}, 0n}, s}, j, f, us, t, {==}, e)
    case Nt.Wd.word{+n0, +w0}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.word{n0, w0}, vs}, 0n}, s}, j, f, us, t, fs), Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.word{n0, w0}, vs}, 0n}, s}, j, f, us, t, {==}, e)
    case Nt.Wd.u32{+w0}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.u32{w0}, vs}, 0n}, s}, j, f, us, t, fs), Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.u32{w0}, vs}, 0n}, s}, j, f, us, t, {==}, e)
    case Nt.Wd.fun{+f0}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.fun{f0}, vs}, 0n}, s}, j, f, us, t, fs), Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.fun{f0}, vs}, 0n}, s}, j, f, us, t, {==}, e)
    case Nt.Wd.exp{+f0}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.exp{f0}, vs}, 0n}, s}, j, f, us, t, fs), Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.exp{f0}, vs}, 0n}, s}, j, f, us, t, {==}, e)
    case Nt.Wd.none{}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.none{}, vs}, 0n}, s}, j, f, us, t, fs), Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.none{}, vs}, 0n}, s}, j, f, us, t, {==}, e)
    case Nt.Wd.hdr{+n0, +f0}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.hdr{n0, f0}, vs}, 0n}, s}, j, f, us, t, fs), Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.hdr{n0, f0}, vs}, 0n}, s}, j, f, us, t, {==}, e)
    case Nt.Wd.fwd{+a0}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.fwd{a0}, vs}, 0n}, s}, j, f, us, t, fs), Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.fwd{a0}, vs}, 0n}, s}, j, f, us, t, {==}, e)
    case Nt.Wd.adr{+a0}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.adr{a0}, vs}, 0n}, s}, j, f, us, t, fs), Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.adr{a0}, vs}, 0n}, s}, j, f, us, t, {==}, e)
    case Nt.Wd.num{+n0}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.num{n0}, vs}, 0n}, s}, j, f, us, t, fs), Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.num{n0}, vs}, 0n}, s}, j, f, us, t, {==}, e)
    case Nt.Wd.arr{+a0, +s0, +k0, +u0}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.arr{a0, s0, k0, u0}, vs}, 0n}, s}, j, f, us, t, fs), Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.arr{a0, s0, k0, u0}, vs}, 0n}, s}, j, f, us, t, {==}, e)
    case Nt.Wd.flat{+ws0, +n0}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.flat{ws0, n0}, vs}, 0n}, s}, j, f, us, t, fs), Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.flat{ws0, n0}, vs}, 0n}, s}, j, f, us, t, {==}, e)
    case Nt.Wd.slot{+a0, +n0}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.slot{a0, n0}, vs}, 0n}, s}, j, f, us, t, fs), Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.slot{a0, n0}, vs}, 0n}, s}, j, f, us, t, {==}, e)
    case Nt.Wd.raw{+bs0}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.raw{bs0}, vs}, 0n}, s}, j, f, us, t, fs), Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.raw{bs0}, vs}, 0n}, s}, j, f, us, t, {==}, e)

def shape.zero(ws: Words(), +s: Nt.State, +j: Nat, +f: Nt.Fn, +us: Words(), +t: Nt.State, +fs: Funs(), +e: {Nt.Res.ret{Nt.Wd.flat{ws, 0n}, s} == Ho.tail(j, f, us, t) : Nt.Res}) -> Shape(Nt.Res.ret{Nt.Wd.flat{ws, 0n}, s}, j, f, us, t, fs):
  match ws:
    case Nil{}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Nil{}, 0n}, s}, j, f, us, t, fs), Nt.Res.ret{Nt.Wd.flat{Nil{}, 0n}, s}, j, f, us, t, {==}, e)
    case Con{+w, +vs}:
      shape.zero.head(w, vs, s, j, f, us, t, fs, e)

def shape.fun(ws: Words(), +p: Nat, +s: Nt.State, +j: Nat, +f: Nt.Fn, +us: Words(), +t: Nt.State, +fs: Funs(), +e: {Ru.Hop.fun(p, ws, s, fs) == Ho.tail(j, f, us, t) : Nt.Res}) -> Shape(Nt.Res.ret{Nt.Wd.flat{ws, 1n+p}, s}, j, f, us, t, fs):
  match ws:
    case Nil{}:
      no(Shape(Nt.Res.ret{Nt.Wd.flat{Nil{}, 1n+p}, s}, j, f, us, t, fs), Nt.Res.wrong{}, j, f, us, t, {==}, e)
    case Con{+w, +vs}:
      shape.head(w, vs, p, s, j, f, us, t, fs, e)

def shape.flat(n: Nat, +ws: Words(), +s: Nt.State, +j: Nat, +f: Nt.Fn, +us: Words(), +t: Nt.State, +fs: Funs(), +e: {Ru.Hop.at(n, ws, s, fs) == Ho.tail(j, f, us, t) : Nt.Res}) -> Shape(Nt.Res.ret{Nt.Wd.flat{ws, n}, s}, j, f, us, t, fs):
  match n:
    case 0n:
      shape.zero(ws, s, j, f, us, t, fs, e)
    case 1n+(+p):
      shape.fun(ws, p, s, j, f, us, t, fs, e)

def shape.wd(w: Nt.Wd, +s: Nt.State, +j: Nat, +f: Nt.Fn, +us: Words(), +t: Nt.State, +fs: Funs(), +e: {Ru.Hop.wd(w, s, fs) == Ho.tail(j, f, us, t) : Nt.Res}) -> Shape(Nt.Res.ret{w, s}, j, f, us, t, fs):
  match w:
    case Nt.Wd.ptr{+t0, +d0, +a0, +u0}:
      no(Shape(Nt.Res.ret{Nt.Wd.ptr{t0, d0, a0, u0}, s}, j, f, us, t, fs), Nt.Res.ret{Nt.Wd.ptr{t0, d0, a0, u0}, s}, j, f, us, t, {==}, e)
    case Nt.Wd.ctor{+k0}:
      no(Shape(Nt.Res.ret{Nt.Wd.ctor{k0}, s}, j, f, us, t, fs), Nt.Res.ret{Nt.Wd.ctor{k0}, s}, j, f, us, t, {==}, e)
    case Nt.Wd.odd{+k0}:
      no(Shape(Nt.Res.ret{Nt.Wd.odd{k0}, s}, j, f, us, t, fs), Nt.Res.ret{Nt.Wd.odd{k0}, s}, j, f, us, t, {==}, e)
    case Nt.Wd.lab{+k0}:
      no(Shape(Nt.Res.ret{Nt.Wd.lab{k0}, s}, j, f, us, t, fs), Nt.Res.ret{Nt.Wd.lab{k0}, s}, j, f, us, t, {==}, e)
    case Nt.Wd.rfl{}:
      no(Shape(Nt.Res.ret{Nt.Wd.rfl{}, s}, j, f, us, t, fs), Nt.Res.ret{Nt.Wd.rfl{}, s}, j, f, us, t, {==}, e)
    case Nt.Wd.opq{}:
      no(Shape(Nt.Res.ret{Nt.Wd.opq{}, s}, j, f, us, t, fs), Nt.Res.ret{Nt.Wd.opq{}, s}, j, f, us, t, {==}, e)
    case Nt.Wd.nil{}:
      no(Shape(Nt.Res.ret{Nt.Wd.nil{}, s}, j, f, us, t, fs), Nt.Res.ret{Nt.Wd.nil{}, s}, j, f, us, t, {==}, e)
    case Nt.Wd.nat{+n0}:
      no(Shape(Nt.Res.ret{Nt.Wd.nat{n0}, s}, j, f, us, t, fs), Nt.Res.ret{Nt.Wd.nat{n0}, s}, j, f, us, t, {==}, e)
    case Nt.Wd.word{+n0, +w0}:
      no(Shape(Nt.Res.ret{Nt.Wd.word{n0, w0}, s}, j, f, us, t, fs), Nt.Res.ret{Nt.Wd.word{n0, w0}, s}, j, f, us, t, {==}, e)
    case Nt.Wd.u32{+w0}:
      no(Shape(Nt.Res.ret{Nt.Wd.u32{w0}, s}, j, f, us, t, fs), Nt.Res.ret{Nt.Wd.u32{w0}, s}, j, f, us, t, {==}, e)
    case Nt.Wd.fun{+f0}:
      no(Shape(Nt.Res.ret{Nt.Wd.fun{f0}, s}, j, f, us, t, fs), Nt.Res.ret{Nt.Wd.fun{f0}, s}, j, f, us, t, {==}, e)
    case Nt.Wd.exp{+f0}:
      no(Shape(Nt.Res.ret{Nt.Wd.exp{f0}, s}, j, f, us, t, fs), Nt.Res.ret{Nt.Wd.exp{f0}, s}, j, f, us, t, {==}, e)
    case Nt.Wd.none{}:
      no(Shape(Nt.Res.ret{Nt.Wd.none{}, s}, j, f, us, t, fs), Nt.Res.ret{Nt.Wd.none{}, s}, j, f, us, t, {==}, e)
    case Nt.Wd.hdr{+n0, +f0}:
      no(Shape(Nt.Res.ret{Nt.Wd.hdr{n0, f0}, s}, j, f, us, t, fs), Nt.Res.ret{Nt.Wd.hdr{n0, f0}, s}, j, f, us, t, {==}, e)
    case Nt.Wd.fwd{+a0}:
      no(Shape(Nt.Res.ret{Nt.Wd.fwd{a0}, s}, j, f, us, t, fs), Nt.Res.ret{Nt.Wd.fwd{a0}, s}, j, f, us, t, {==}, e)
    case Nt.Wd.adr{+a0}:
      no(Shape(Nt.Res.ret{Nt.Wd.adr{a0}, s}, j, f, us, t, fs), Nt.Res.ret{Nt.Wd.adr{a0}, s}, j, f, us, t, {==}, e)
    case Nt.Wd.num{+n0}:
      no(Shape(Nt.Res.ret{Nt.Wd.num{n0}, s}, j, f, us, t, fs), Nt.Res.ret{Nt.Wd.num{n0}, s}, j, f, us, t, {==}, e)
    case Nt.Wd.arr{+a0, +s0, +k0, +u0}:
      no(Shape(Nt.Res.ret{Nt.Wd.arr{a0, s0, k0, u0}, s}, j, f, us, t, fs), Nt.Res.ret{Nt.Wd.arr{a0, s0, k0, u0}, s}, j, f, us, t, {==}, e)
    case Nt.Wd.flat{+ws0, +n0}:
      shape.flat(n0, ws0, s, j, f, us, t, fs, e)
    case Nt.Wd.slot{+a0, +n0}:
      no(Shape(Nt.Res.ret{Nt.Wd.slot{a0, n0}, s}, j, f, us, t, fs), Nt.Res.ret{Nt.Wd.slot{a0, n0}, s}, j, f, us, t, {==}, e)
    case Nt.Wd.raw{+bs0}:
      no(Shape(Nt.Res.ret{Nt.Wd.raw{bs0}, s}, j, f, us, t, fs), Nt.Res.ret{Nt.Wd.raw{bs0}, s}, j, f, us, t, {==}, e)

def shape(r: Nt.Res, +j: Nat, +f: Nt.Fn, +us: Words(), +t: Nt.State, +fs: Funs(), +e: {Ru.Hop(r, fs) == Ho.tail(j, f, us, t) : Nt.Res}) -> Shape(r, j, f, us, t, fs):
  match r:
    case Nt.Res.ret{+w, +s}:
      shape.wd(w, s, j, f, us, t, fs, e)
    case Nt.Res.trap{}:
      no(Shape(Nt.Res.trap{}, j, f, us, t, fs), Nt.Res.trap{}, j, f, us, t, {==}, e)
    case Nt.Res.more{}:
      no(Shape(Nt.Res.more{}, j, f, us, t, fs), Nt.Res.more{}, j, f, us, t, {==}, e)
    case Nt.Res.wrong{}:
      no(Shape(Nt.Res.wrong{}, j, f, us, t, fs), Nt.Res.wrong{}, j, f, us, t, {==}, e)

# The run with the rule has the same first jump
# ---------------------------------------------

def bad.of(x: Nt.Res, +q: Ck.Rule, +fs: Funs(), +r: Nt.Res, +e: {r == Clg.Last(q, x, fs) : Nt.Res}, +h: {Cs.Bad(r) == False{} : Bool}) -> {Cs.Bad(x) == False{} : Bool}:
  match x:
    case Nt.Res.ret{_, _}:
      {==}
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.more{}:
      (%e : {Cs.Bad(_) == False{} : Bool}; h)
    case Nt.Res.wrong{}:
      (%e : {Cs.Bad(_) == False{} : Bool}; h)

def good(+q: Ck.Rule, a: Aim, +n: Nat, +c: Nt.Ins, +ws: Words(), +s: Nt.State, +fs: Funs(), l: Live(q, a, n, c, ws, s, fs)) -> {Cs.Bad(Cs.Run(q, n, c, ws, s, fs)) == False{} : Bool}:
  match a:
    case Aim.go{+g}:
      Cl.lives(q, n, c, ws, s, fs, g, l)
    case Aim.end{+r}:
      (e, h) = l
      bad.of(Cs.Run(q, n, c, ws, s, fs), q, fs, r, Equal.trans(Nt.Res, r, Ck.Ins.run(q, n, c, ws, s, fs), Clg.Last(q, Cs.Run(q, n, c, ws, s, fs), fs), Equal.sym(Nt.Res, Ck.Ins.run(q, n, c, ws, s, fs), r, e), Clg.last(q, n, c, ws, s, fs)), h)

def one.of(+r: Nt.Res, +p: Nt.Res, +h: {Cs.Bad(r) == False{} : Bool}, u: Cs.Sub(r, p)) -> {r == p : Nt.Res}:
  match u:
    case Inl{z}:
      K.ft({r == p : Nt.Res}, Equal.trans(Bool, True{}, Cs.Bad(r), False{}, Equal.sym(Bool, Cs.Bad(r), True{}, z), h))
    case Inr{z}:
      z

def one(+q: Ck.Rule, +a: Aim, +n: Nat, +c: Nt.Ins, +ws: Words(), +s: Nt.State, +fs: Funs(), l: Live(q, a, n, c, ws, s, fs)) -> {Cs.Run(q, n, c, ws, s, fs) == Leg.run(n, c, ws, s, fs) : Nt.Res}:
  one.of(Cs.Run(q, n, c, ws, s, fs), Leg.run(n, c, ws, s, fs), good(q, a, n, c, ws, s, fs, l), Cs.leg(q, n, c, ws, s, fs))

def shape.run(+n: Nat, +c: Nt.Ins, +ws: Words(), +s: Nt.State, +fs: Funs(), +j: Nat, +f: Nt.Fn, +us: Words(), +t: Nt.State, +e: {Ho.run(n, c, ws, s, fs) == Ho.tail(j, f, us, t) : Nt.Res}) -> Shape(Leg.run(n, c, ws, s, fs), j, f, us, t, fs):
  shape(Leg.run(n, c, ws, s, fs), j, f, us, t, fs, Equal.trans(Nt.Res, Ru.Hop(Leg.run(n, c, ws, s, fs), fs), Ho.run(n, c, ws, s, fs), Ho.tail(j, f, us, t), Equal.sym(Nt.Res, Ho.run(n, c, ws, s, fs), Ru.Hop(Leg.run(n, c, ws, s, fs), fs), Mu.hopped(n, c, ws, s, fs)), e))

def go.same(+g: P.Stop, +g2: P.Stop, e: {g2 == g : P.Stop}) -> {Aim.go{g} == Aim.go{g2} : Aim}:
  %e : {Aim.go{_} == Aim.go{g2} : Aim}
  {==}

def at.go.or(+q: Ck.Rule, +g: P.Stop, +j: Nat, +f: Nt.Fn, +us: Words(), +t: Nt.State, +fs: Funs(), +b: Nt.Ins, h: P.Alt({P.Stop{j, f, us, t} == g : P.Stop}, Pc.Passes(q, j, b, us, t, fs, g))) -> Gc.Alt({Aim.go{g} == Aim.go{P.Stop{j, f, us, t}} : Aim}, Live(q, Aim.go{g}, j, b, us, t, fs)):
  match h:
    case Tuple{True{}, e}:
      Inl{go.same(g, P.Stop{j, f, us, t}, e)}
    case Tuple{False{}, k}:
      Inr{k}

# the function that comes, by a stop
def at.go(+q: Ck.Rule, +g: P.Stop, +j: Nat, +f: Nt.Fn, +us: Words(), +t: Nt.State, +fs: Funs(), h: Pc.Enter(q, j, f, us, t, fs, g, b => Pc.Passes(q, j, b, us, t, fs, g))) -> At(q, Aim.go{g}, j, f, us, t, fs):
  (+b, (e, o)) = h
  (b, (e, at.go.or(q, g, j, f, us, t, fs, b, o)))

# by the end
def at.end.code(m: Maybe<&2, Nt.Ins>, +q: Ck.Rule, +r: Nt.Res, +j: Nat, +f: Nt.Fn, +us: Words(), +t: Nt.State, +fs: Funs(), +em: {Nt.Fun.code(Ck.Plain.find(q, fs, f), List.length(&2, Nt.Wd, us)) == m : Maybe<&2, Nt.Ins>}, +h: {Cs.Bad(r) == False{} : Bool}, +e: {Nt.Res.code(m, b => Ck.Ins.run(q, j, b, us, t, fs)) == r : Nt.Res}) -> At(q, Aim.end{r}, j, f, us, t, fs):
  match m:
    case Some{+b}:
      (b, (em, Inr{(e, h)}))
    case None{}:
      K.ft(At(q, Aim.end{r}, j, f, us, t, fs), (%Equal.sym(Nt.Res, Nt.Res.wrong{}, r, e) : {Cs.Bad(_) == False{} : Bool}; h))

def at.end.goto(m: Bool, +q: Ck.Rule, +r: Nt.Res, +j: Nat, +f: Nt.Fn, +us: Words(), +t: Nt.State, +fs: Funs(), +b0: Nt.Ins, +em: {Ck.Plain.find(q, fs, f) == Bool.pick(Maybe<&2, Nt.Fun>, m, None{}, Nt.Fun.find(fs, f)) : Maybe<&2, Nt.Fun>}, +eb: {Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, us)) == Some{b0} : Maybe<&2, Nt.Ins>}, +h: {Cs.Bad(r) == False{} : Bool},
  +e: {Nt.Res.goto(Ck.Plain.find(q, fs, f), List.length(&2, Nt.Wd, us), b => Ck.Ins.run(q, j, b, us, t, fs)) == r : Nt.Res}) -> At(q, Aim.end{r}, j, f, us, t, fs):
  match m:
    case True{}:
      K.ft(At(q, Aim.end{r}, j, f, us, t, fs), (%Equal.trans(Nt.Res, r, Nt.Res.goto(Ck.Plain.find(q, fs, f), List.length(&2, Nt.Wd, us), b => Ck.Ins.run(q, j, b, us, t, fs)), Nt.Res.wrong{}, Equal.sym(Nt.Res, Nt.Res.goto(Ck.Plain.find(q, fs, f), List.length(&2, Nt.Wd, us), b => Ck.Ins.run(q, j, b, us, t, fs)), r, e),
        Equal.cong(Maybe<&2, Nt.Fun>, Nt.Res, y => Nt.Res.goto(y, List.length(&2, Nt.Wd, us), b => Ck.Ins.run(q, j, b, us, t, fs)), Ck.Plain.find(q, fs, f), None{}, em)) : {Cs.Bad(_) == False{} : Bool}; h))
    case False{}:
      +ec = {Equal.trans(Maybe<&2, Nt.Ins>, Nt.Fun.code(Ck.Plain.find(q, fs, f), List.length(&2, Nt.Wd, us)), Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, us)), Some{b0}, Equal.cong(Maybe<&2, Nt.Fun>, Maybe<&2, Nt.Ins>, y => Nt.Fun.code(y, List.length(&2, Nt.Wd, us)), Ck.Plain.find(q, fs, f), Nt.Fun.find(fs, f), em), eb) : {Nt.Fun.code(Ck.Plain.find(q, fs, f), List.length(&2, Nt.Wd, us)) == Some{b0} : Maybe<&2, Nt.Ins>}}
      (b0, (ec, Inr{(Equal.trans(Nt.Res, Ck.Ins.run(q, j, b0, us, t, fs), Nt.Res.goto(Ck.Plain.find(q, fs, f), List.length(&2, Nt.Wd, us), b => Ck.Ins.run(q, j, b, us, t, fs)), r,
        Equal.sym(Nt.Res, Nt.Res.goto(Ck.Plain.find(q, fs, f), List.length(&2, Nt.Wd, us), b => Ck.Ins.run(q, j, b, us, t, fs)), Ck.Ins.run(q, j, b0, us, t, fs), (%ec : {Nt.Res.goto(Ck.Plain.find(q, fs, f), List.length(&2, Nt.Wd, us), b => Ck.Ins.run(q, j, b, us, t, fs)) == Nt.Res.code(_, b => Ck.Ins.run(q, j, b, us, t, fs)) : Nt.Res};
          P.goto(Ck.Plain.find(q, fs, f), List.length(&2, Nt.Wd, us), b => Ck.Ins.run(q, j, b, us, t, fs), b0, ec))), e), h)}))

def name.of(+q: Ck.Rule, +g: P.Stop, +x: Nt.Wd, +j: Nat, +f: Nt.Fn, +us: Words(), +t: Nt.State, +fs: Funs(), +ex: {Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, h: Clg.Hits(q, Leg.goto(j, x, us, t), fs, g)) -> Pc.Enter(q, j, f, us, t, fs, g, b => Pc.Passes(q, j, b, us, t, fs, g)):
  (+f2, (a, k)) = h
  %K.some.inj(Nt.Fn, f2, f, Equal.trans(Maybe<&2, Nt.Fn>, Some{f2}, Nt.Wd.fn(x), Some{f}, Equal.sym(Maybe<&2, Nt.Fn>, Nt.Wd.fn(x), Some{f2}, a), ex)) : Pc.Enter(q, j, _, us, t, fs, g, b => Pc.Passes(q, j, b, us, t, fs, g))
  k

def on.go(+q: Ck.Rule, +g: P.Stop, +j: Nat, +f: Nt.Fn, +us: Words(), +t: Nt.State, +fs: Funs(), +r: Nt.Res, h: Clg.Hits(q, r, fs, g), k: Gc.Alt({r == Leg.jump(j, f, us, t) : Nt.Res}, Hp.Ex(Nt.Wd, x => Gc.And({r == Leg.goto(j, x, us, t) : Nt.Res}, {Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>})))) ->
  At(q, Aim.go{g}, j, f, us, t, fs):
  match k:
    case Inl{e}:
      at.go(q, g, j, f, us, t, fs, (%e : Clg.Hits(q, _, fs, g); h))
    case Inr{Tuple{+x, Tuple{e, ex}}}:
      at.go(q, g, j, f, us, t, fs, name.of(q, g, x, j, f, us, t, fs, ex, (%e : Clg.Hits(q, _, fs, g); h)))

def on.end(+q: Ck.Rule, +r0: Nt.Res, +j: Nat, +f: Nt.Fn, +us: Words(), +t: Nt.State, +fs: Funs(), +r: Nt.Res, +b0: Nt.Ins, +eb: {Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, us)) == Some{b0} : Maybe<&2, Nt.Ins>}, +h: {Clg.Last(q, r, fs) == r0 : Nt.Res}, +nb: {Cs.Bad(r0) == False{} : Bool},
  k: Gc.Alt({r == Leg.jump(j, f, us, t) : Nt.Res}, Hp.Ex(Nt.Wd, x => Gc.And({r == Leg.goto(j, x, us, t) : Nt.Res}, {Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>})))) -> At(q, Aim.end{r0}, j, f, us, t, fs):
  match k:
    case Inl{e}:
      at.end.code(Nt.Fun.code(Ck.Plain.find(q, fs, f), List.length(&2, Nt.Wd, us)), q, r0, j, f, us, t, fs, {==}, nb, (%e : {Clg.Last(q, _, fs) == r0 : Nt.Res}; h))
    case Inr{Tuple{+x, Tuple{e, ex}}}:
      at.end.goto(Ck.Marked(q, f), q, r0, j, f, us, t, fs, b0, {==}, eb, nb,
        (%ex : {Nt.Res.goto(Ck.Plain.named(q, fs, _), List.length(&2, Nt.Wd, us), b => Ck.Ins.run(q, j, b, us, t, fs)) == r0 : Nt.Res}; (%e : {Clg.Last(q, _, fs) == r0 : Nt.Res}; h)))

def on.go.by(+q: Ck.Rule, +g: P.Stop, +n: Nat, +c: Nt.Ins, +ws: Words(), +s: Nt.State, +fs: Funs(), +j: Nat, +f: Nt.Fn, +us: Words(), +t: Nt.State, +l: Pc.Passes(q, n, c, ws, s, fs, g), sh: Shape(Leg.run(n, c, ws, s, fs), j, f, us, t, fs)) -> At(q, Aim.go{g}, j, f, us, t, fs):
  (+b0, (eb, k)) = sh
  on.go(q, g, j, f, us, t, fs, Leg.run(n, c, ws, s, fs), (%one(q, Aim.go{g}, n, c, ws, s, fs, l) : Clg.Hits(q, _, fs, g); Ch.hits(q, n, c, ws, s, fs, g, l)), k)

def on.end.by(+q: Ck.Rule, +r: Nt.Res, +n: Nat, +c: Nt.Ins, +ws: Words(), +s: Nt.State, +fs: Funs(), +j: Nat, +f: Nt.Fn, +us: Words(), +t: Nt.State, +o: {Cs.Run(q, n, c, ws, s, fs) == Leg.run(n, c, ws, s, fs) : Nt.Res}, l: Live(q, Aim.end{r}, n, c, ws, s, fs), sh: Shape(Leg.run(n, c, ws, s, fs), j, f, us, t, fs)) -> At(q, Aim.end{r}, j, f, us, t, fs):
  (+e1, +nb) = l
  (+b0, (+eb, k)) = sh
  on.end(q, r, j, f, us, t, fs, Leg.run(n, c, ws, s, fs), b0, eb, (%o : {Clg.Last(q, _, fs) == r : Nt.Res}; Equal.trans(Nt.Res, Clg.Last(q, Cs.Run(q, n, c, ws, s, fs), fs), Ck.Ins.run(q, n, c, ws, s, fs), r, Equal.sym(Nt.Res, Ck.Ins.run(q, n, c, ws, s, fs), Clg.Last(q, Cs.Run(q, n, c, ws, s, fs), fs), Clg.last(q, n, c, ws, s, fs)), e1)), nb, k)

# LEMMA
def on(+q: Ck.Rule, a: Aim, +n: Nat, +c: Nt.Ins, +ws: Words(), +s: Nt.State, +fs: Funs(), +j: Nat, +f: Nt.Fn, +us: Words(), +t: Nt.State, +l: Live(q, a, n, c, ws, s, fs), +e: {Ho.run(n, c, ws, s, fs) == Ho.tail(j, f, us, t) : Nt.Res}) -> At(q, a, j, f, us, t, fs):
  match a:
    case Aim.go{+g}:
      on.go.by(q, g, n, c, ws, s, fs, j, f, us, t, l, shape.run(n, c, ws, s, fs, j, f, us, t, e))
    case Aim.end{+r}:
      on.end.by(q, r, n, c, ws, s, fs, j, f, us, t, one(q, Aim.end{r}, n, c, ws, s, fs, l), l, shape.run(n, c, ws, s, fs, j, f, us, t, e))

def back.of(+q: Ck.Rule, +g: P.Stop, +j: Nat, +f: Nt.Fn, +us: Words(), +t: Nt.State, +fs: Funs(), +r: Nt.Res, h: Pc.Enter(q, j, f, us, t, fs, g, b => Pc.Passes(q, j, b, us, t, fs, g)), k: Gc.Alt({r == Leg.jump(j, f, us, t) : Nt.Res}, Hp.Ex(Nt.Wd, x => Gc.And({r == Leg.goto(j, x, us, t) : Nt.Res}, {Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>})))) ->
  Clg.Hits(q, r, fs, g):
  match k:
    case Inl{e}:
      %Equal.sym(Nt.Res, r, Leg.jump(j, f, us, t), e) : Clg.Hits(q, _, fs, g)
      h
    case Inr{Tuple{+x, Tuple{e, ex}}}:
      %Equal.sym(Nt.Res, r, Leg.goto(j, x, us, t), e) : Clg.Hits(q, _, fs, g)
      (f, (ex, h))

def back.by(+q: Ck.Rule, +n: Nat, +c: Nt.Ins, +ws: Words(), +s: Nt.State, +fs: Funs(), +j: Nat, +f: Nt.Fn, +us: Words(), +t: Nt.State, +g2: P.Stop, o: {Cs.Run(q, n, c, ws, s, fs) == Leg.run(n, c, ws, s, fs) : Nt.Res}, sh: Shape(Leg.run(n, c, ws, s, fs), j, f, us, t, fs),
  h: Pc.Enter(q, j, f, us, t, fs, g2, b => Pc.Passes(q, j, b, us, t, fs, g2))) -> Pc.Passes(q, n, c, ws, s, fs, g2):
  (+b0, (_, k)) = sh
  Clg.passes(q, n, c, ws, s, fs, g2, (%Equal.sym(Nt.Res, Cs.Run(q, n, c, ws, s, fs), Leg.run(n, c, ws, s, fs), o) : Clg.Hits(q, _, fs, g2); back.of(q, g2, j, f, us, t, fs, Leg.run(n, c, ws, s, fs), h, k)))

# LEMMA: a run that keeps the rule on its way to a passes each g2 that the function f is or passes
def back(+q: Ck.Rule, +a: Aim, +n: Nat, +c: Nt.Ins, +ws: Words(), +s: Nt.State, +fs: Funs(), +j: Nat, +f: Nt.Fn, +us: Words(), +t: Nt.State, +g2: P.Stop, l: Live(q, a, n, c, ws, s, fs), +e: {Ho.run(n, c, ws, s, fs) == Ho.tail(j, f, us, t) : Nt.Res}, h: Pc.Enter(q, j, f, us, t, fs, g2, b => Pc.Passes(q, j, b, us, t, fs, g2))) ->
  Pc.Passes(q, n, c, ws, s, fs, g2):
  back.by(q, n, c, ws, s, fs, j, f, us, t, g2, one(q, a, n, c, ws, s, fs, l), shape.run(n, c, ws, s, fs, j, f, us, t, e), h)
