# The kinds of the levels that are no holes
# =========================================
#
# Kinds.law of steps.bend speaks of the levels of a frame that are no holes (Values.left of Pair/role.bend): a hole has a made-up value and never goes over.
# FACT offer: this is enough for the values of an offer. FACT stuck: and for those of a frame that gets stuck, whose holes have the ones of the place.
# FACT whole: a frame with no hole but the value that it waits for has all its levels.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/acts.bend as Ac
import ../../../../Compiler/Native/proofs/reach.bend as Re
import ../../../../Compiler/Native/proofs/walk.bend as Wa
import ../../target.bend as Tg
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../../../Pair/proofs/partner.bend as Pp
import ./state.bend as Sa

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def MP() -> Data:
  Maybe<&2, Pa.Place>

def Kinded(+x: Fl.Val) -> Bool:
  Bool.or(Fl.Val.is_term(x), Sa.Val.is_list(x))

def Left(+vs: Fl.Val, +gs: Nc.Holes(), +i: Nat) -> Data:
  T(Sa.Levels.are_kinds(Ro.Values.left(vs, gs, i)))

# One level
# ---------

# g: it is a hole of the place. Then it does not go over
def pick.offer(g: Bool, m: Bool, +x: Fl.Val, h: T(Kinded(Bool.pick(Fl.Val, g, Fl.Val.opq{}, x)))) -> T(Kinded(Bool.pick(Fl.Val, Bool.not(g) && m, x, Fl.Val.opq{}))):
  match g m:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      h
    case False{} False{}:
      {==}

def pick.more(g: Bool, w: Bool, +x: Fl.Val, i: T(g) -> T(w), h: T(Kinded(Bool.pick(Fl.Val, g, Fl.Val.opq{}, x)))) -> T(Kinded(Bool.pick(Fl.Val, w, Fl.Val.opq{}, x))):
  match g w:
    case True{} True{}:
      {==}
    case True{} False{}:
      K.ff(T(Kinded(x)), i({==}))
    case False{} True{}:
      {==}
    case False{} False{}:
      h

def has.or(b: Bool, +j: Nat, +rest: Nc.Holes(), +hs: Nc.Holes(), +i: Nat, +e: {Nat.is_eq(j, i) == b : Bool}, +a: T(Nc.Holes.has(hs, j) && Ro.Holes.are_in(rest, hs)), h: T(Bool.or(b, Nc.Holes.has(rest, i))), ih: T(Ro.Holes.are_in(rest, hs)) -> T(Nc.Holes.has(rest, i)) -> T(Nc.Holes.has(hs, i))) -> T(Nc.Holes.has(hs, i)):
  match b:
    case True{}:
      %K.eq.nat(j, i, e) : T(Nc.Holes.has(hs, _))
      K.and.l(Nc.Holes.has(hs, j), Ro.Holes.are_in(rest, hs), a)
    case False{}:
      ih(K.and.r(Nc.Holes.has(hs, j), Ro.Holes.are_in(rest, hs), a))(h)

def has.in(gs: Nc.Holes(), +hs: Nc.Holes(), +i: Nat, a: T(Ro.Holes.are_in(gs, hs)), h: T(Nc.Holes.has(gs, i))) -> T(Nc.Holes.has(hs, i)):
  match gs:
    case Nil{}:
      K.ff(T(Nc.Holes.has(hs, i)), h)
    case Con{+j, +rest}:
      has.or(Nat.is_eq(j, i), j, rest, hs, i, {==}, a, h, b => c => has.in(rest, hs, i, b, c))

# The levels
# ----------

# FACT: what goes over of a place
def values(vs: Fl.Val, +k: Nat, +bs: List<&2, Fl.Block>, +f: Fl.Frame, +gs: Nc.Holes(), +i: Nat, +h: Left(vs, gs, i)) -> T(Sa.Levels.are_kinds(Pa.Offer.values(k, bs, Pa.Place{f, gs}, vs, i))):
  match vs:
    case Fl.Val.con{+x, +rest}:
      +m = {Pa.Beside.is_none(Nc.Frame.beside(1n+k, bs, Con{i, gs}, f, Fl.Val.opq{})) : Bool}
      K.and.i(Kinded(Bool.pick(Fl.Val, Pa.Place.needs(k, bs, Pa.Place{f, gs}, i), x, Fl.Val.opq{})), Sa.Levels.are_kinds(Pa.Offer.values(k, bs, Pa.Place{f, gs}, rest, 1n+i)),
        pick.offer(Nc.Holes.has(gs, i), m, x, K.and.l(Kinded(Bool.pick(Fl.Val, Nc.Holes.has(gs, i), Fl.Val.opq{}, x)), Sa.Levels.are_kinds(Ro.Values.left(rest, gs, 1n+i)), h)), values(rest, k, bs, f, gs, 1n+i, K.and.r(Kinded(Bool.pick(Fl.Val, Nc.Holes.has(gs, i), Fl.Val.opq{}, x)), Sa.Levels.are_kinds(Ro.Values.left(rest, gs, 1n+i)), h)))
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
    case Fl.Val.nil{}:
      {==}

# FACT: the values that are left with more holes
def stuck(vs: Fl.Val, +gs: Nc.Holes(), +hs: Nc.Holes(), +i: Nat, +a: T(Ro.Holes.are_in(gs, hs)), +h: Left(vs, gs, i)) -> Left(vs, hs, i):
  match vs:
    case Fl.Val.con{+x, +rest}:
      K.and.i(Kinded(Bool.pick(Fl.Val, Nc.Holes.has(hs, i), Fl.Val.opq{}, x)), Sa.Levels.are_kinds(Ro.Values.left(rest, hs, 1n+i)),
        pick.more(Nc.Holes.has(gs, i), Nc.Holes.has(hs, i), x, b => has.in(gs, hs, i, a, b), K.and.l(Kinded(Bool.pick(Fl.Val, Nc.Holes.has(gs, i), Fl.Val.opq{}, x)), Sa.Levels.are_kinds(Ro.Values.left(rest, gs, 1n+i)), h)), stuck(rest, gs, hs, 1n+i, a, K.and.r(Kinded(Bool.pick(Fl.Val, Nc.Holes.has(gs, i), Fl.Val.opq{}, x)), Sa.Levels.are_kinds(Ro.Values.left(rest, gs, 1n+i)), h)))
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
    case Fl.Val.nil{}:
      {==}

def Offer.vals(u: Pa.Offer) -> Fl.Val:
  match u:
    case Pa.Offer{_, us, _}:
      us

def offer.if(b: Maybe<&2, Nc.Beside>, +k: Nat, +bs: List<&2, Fl.Block>, +f: Nt.Fn, +vs: Fl.Val, +gs: Nc.Holes(), +u: Pa.Offer, e: {Pa.Offer.if(b, Pa.Offer.make(k, bs, Pa.Place{Fl.Frame{f, vs}, gs})) == Some{u} : Maybe<&2, Pa.Offer>}, h: Left(vs, gs, 1n)) -> T(Sa.Levels.are_kinds(Offer.vals(u))):
  match b:
    case Some{_}:
      %K.some.inj(Pa.Offer, Pa.Offer.make(k, bs, Pa.Place{Fl.Frame{f, vs}, gs}), u, e) : T(Sa.Levels.are_kinds(Offer.vals(_)))
      values(vs, k, bs, Fl.Frame{f, vs}, gs, 1n, h)
    case None{}:
      K.none.some(Pa.Offer, T(Sa.Levels.are_kinds(Offer.vals(u))), u, e)

# FACT: u is an offer of the place
def offer(+k: Nat, +bs: List<&2, Fl.Block>, +f: Nt.Fn, +vs: Fl.Val, +gs: Nc.Holes(), +u: Pa.Offer, e: {Pa.Place.offer(k, bs, Pa.Place{Fl.Frame{f, vs}, gs}) == Some{u} : Maybe<&2, Pa.Offer>}, h: Left(vs, gs, 1n)) -> T(Sa.Levels.are_kinds(Offer.vals(u))):
  offer.if(Pa.Place.beside(k, bs, Pa.Place{Fl.Frame{f, vs}, gs}), k, bs, f, vs, gs, u, e, h)

# The values of a frame are a list
# --------------------------------

def Val.is_env(vs: Fl.Val) -> Bool:
  match vs:
    case Fl.Val.nil{}:
      True{}
    case Fl.Val.con{_, rest}:
      Val.is_env(rest)
    case _:
      False{}

def con.env(a: A.MV(), b: A.MV(), +ws: Fl.Val, ih: @+xs: Fl.Val -> {b == Some{xs} : A.MV()} -> T(Val.is_env(xs)), h: {Fl.Atom.vals.con(a, b) == Some{ws} : A.MV()}) -> T(Val.is_env(ws)):
  match a b:
    case Some{+x} Some{+xs}:
      %K.some.inj(Fl.Val, Fl.Val.con{x, xs}, ws, h) : T(Val.is_env(_))
      ih(xs)({==})
    case Some{_} None{}:
      K.none.some(Fl.Val, T(Val.is_env(ws)), ws, h)
    case None{} Some{_}:
      K.none.some(Fl.Val, T(Val.is_env(ws)), ws, h)
    case None{} None{}:
      K.none.some(Fl.Val, T(Val.is_env(ws)), ws, h)

def vals.env(+e: Fl.Val, as: List<&2, Fl.Atom>, +ws: Fl.Val, h: {Fl.Atom.vals(e, as) == Some{ws} : A.MV()}) -> T(Val.is_env(ws)):
  match as:
    case Nil{}:
      %K.some.inj(Fl.Val, Fl.Val.nil{}, ws, h) : T(Val.is_env(_))
      {==}
    case Con{+a, +rest}:
      con.env(Fl.Atom.val(e, a), Fl.Atom.vals(e, rest), ws, +xs => q => vals.env(e, rest, xs, q), h)

def Beside.env(b: Nc.Beside) -> Data:
  match b:
    case Nc.Beside{_, _, _, Fl.Frame{_, vs}, _, _}:
      T(Val.is_env(vs))

def with.env(ok: Bool, m: A.MV(), +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +js: Ac.Fs(), +b: Nc.Beside, p: {Fl.Atom.vals(e, as) == m : A.MV()},
  h: {Nc.Beside.with(ok, m, g, as, d, e, hs, js) == Some{b} : Wa.MB()}) -> Beside.env(b):
  match ok m:
    case True{} Some{+ws}:
      %K.some.inj(Nc.Beside, Nc.Beside{d, e, hs, Fl.Frame{g, ws}, Nc.Holes.frame(as, hs), js}, b, h) : Beside.env(_)
      vals.env(e, as, ws, p)
    case True{} None{}:
      K.none.some(Nc.Beside, Beside.env(b), b, h)
    case False{} Some{_}:
      K.none.some(Nc.Beside, Beside.env(b), b, h)
    case False{} None{}:
      K.none.some(Nc.Beside, Beside.env(b), b, h)

def here.env(c: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +js: Ac.Fs(), +b: Nc.Beside, h: {Nc.Beside.here(c, e, hs, js) == Some{b} : Wa.MB()}) -> Beside.env(b):
  match c:
    case Fl.Code.push{+g, +as, +d}:
      with.env(Re.Is.b(d, e, hs), Fl.Atom.vals(e, as), g, as, d, e, hs, js, b, {==}, h)
    case Fl.Code.op{_, _}:
      K.none.some(Nc.Beside, Beside.env(b), b, h)
    case Fl.Code.open{_, _}:
      K.none.some(Nc.Beside, Beside.env(b), b, h)
    case Fl.Code.split{_, _, _}:
      K.none.some(Nc.Beside, Beside.env(b), b, h)
    case Fl.Code.unpair{_, _}:
      K.none.some(Nc.Beside, Beside.env(b), b, h)
    case Fl.Code.pair{_, _, _}:
      K.none.some(Nc.Beside, Beside.env(b), b, h)
    case Fl.Code.data{_, _}:
      K.none.some(Nc.Beside, Beside.env(b), b, h)
    case Fl.Code.rfl{_, _}:
      K.none.some(Nc.Beside, Beside.env(b), b, h)
    case Fl.Code.mat{_, _, _, _}:
      K.none.some(Nc.Beside, Beside.env(b), b, h)
    case Fl.Code.norm{_, _}:
      K.none.some(Nc.Beside, Beside.env(b), b, h)
    case Fl.Code.arm{_, _, _, _, _, _}:
      K.none.some(Nc.Beside, Beside.env(b), b, h)
    case Fl.Code.more{_, _, _}:
      K.none.some(Nc.Beside, Beside.env(b), b, h)
    case Fl.Code.num{_, _, _, _}:
      K.none.some(Nc.Beside, Beside.env(b), b, h)
    case Fl.Code.test{_, _, _, _, _}:
      K.none.some(Nc.Beside, Beside.env(b), b, h)
    case Fl.Code.len{_, _, _}:
      K.none.some(Nc.Beside, Beside.env(b), b, h)
    case Fl.Code.at{_, _, _, _, _}:
      K.none.some(Nc.Beside, Beside.env(b), b, h)
    case Fl.Code.put{_, _, _, _, _, _}:
      K.none.some(Nc.Beside, Beside.env(b), b, h)
    case Fl.Code.ret{_}:
      K.none.some(Nc.Beside, Beside.env(b), b, h)
    case Fl.Code.eval{_}:
      K.none.some(Nc.Beside, Beside.env(b), b, h)
    case Fl.Code.app{_, _, _}:
      K.none.some(Nc.Beside, Beside.env(b), b, h)
    case Fl.Code.apply{_, _, _}:
      K.none.some(Nc.Beside, Beside.env(b), b, h)
    case Fl.Code.jump{_, _}:
      K.none.some(Nc.Beside, Beside.env(b), b, h)
    case Fl.Code.min{_, _}:
      K.none.some(Nc.Beside, Beside.env(b), b, h)
    case Fl.Code.stuck{}:
      K.none.some(Nc.Beside, Beside.env(b), b, h)

def or.env(m: Wa.MB(), hs: Maybe<&2, Nc.Holes()>, -more: Nc.Holes() -> Wa.MB(), +b: Nc.Beside, f: {m == Some{b} : Wa.MB()} -> Beside.env(b), g: @+k: Nc.Holes() -> {more(k) == Some{b} : Wa.MB()} -> Beside.env(b),
  h: {Nc.Beside.or(m, hs, more) == Some{b} : Wa.MB()}) -> Beside.env(b):
  match m hs:
    case Some{+x} Some{_}:
      f(h)
    case Some{+x} None{}:
      f(h)
    case None{} Some{+k}:
      g(k, h)
    case None{} None{}:
      K.none.some(Nc.Beside, Beside.env(b), b, h)

def find.env(k: Nat, +bs: List<&2, Fl.Block>, s: Fl.Step, +hs: Nc.Holes(), +b: Nc.Beside, h: {Nc.Beside.find(k, bs, s, hs) == Some{b} : Wa.MB()}) -> Beside.env(b):
  match k s:
    case 0n _:
      K.none.some(Nc.Beside, Beside.env(b), b, h)
    case 1n+(+m) Fl.Step.next{Fl.State{+c, +e, +js}}:
      or.env(Nc.Beside.here(c, e, hs, js), Nc.Code.holes(c, Fl.Val.length(e), hs), hs3 => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{c, e, js}), hs3), b,
        p => here.env(c, e, hs, js, b, p), +hs3 => p => find.env(m, bs, Fl.State.step(bs, Fl.State{c, e, js}), hs3, b, p), h)
    case 1n+_ Fl.Step.done{_}:
      K.none.some(Nc.Beside, Beside.env(b), b, h)
    case 1n+_ Fl.Step.stuck{}:
      K.none.some(Nc.Beside, Beside.env(b), b, h)
    case 1n+_ Fl.Step.wrong{}:
      K.none.some(Nc.Beside, Beside.env(b), b, h)

def Place.env(p: Pa.Place) -> Data:
  match p:
    case Pa.Place{Fl.Frame{_, vs}, _}:
      T(Val.is_env(vs))

def pushed.env(m: A.MV(), +f: Nt.Fn, +as: List<&2, Fl.Atom>, +e: Fl.Val, +p: Pa.Place, +q: {Fl.Atom.vals(e, as) == m : A.MV()}, h: {Maybe.bind(&2, Fl.Val, Pa.Place, m, vs => Some{Pa.Place{Fl.Frame{f, vs}, [0n]}}) == Some{p} : MP()}) -> Place.env(p):
  match m:
    case Some{+vs}:
      %K.some.inj(Pa.Place, Pa.Place{Fl.Frame{f, vs}, [0n]}, p, h) : Place.env(_)
      vals.env(e, as, vs, q)
    case None{}:
      K.none.some(Pa.Place, Place.env(p), p, h)

def step.env(s: Fl.Step, +p: Pa.Place, h: {Pa.Step.fork(s) == Some{p} : MP()}) -> Place.env(p):
  match s:
    case Fl.Step.next{Fl.State{Fl.Code.push{+f, +as, _}, +e, _}}:
      pushed.env(Fl.Atom.vals(e, as), f, as, e, p, {==}, h)
    case Fl.Step.next{Fl.State{Fl.Code.op{_, _}, _, _}}:
      K.none.some(Pa.Place, Place.env(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.open{_, _}, _, _}}:
      K.none.some(Pa.Place, Place.env(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.split{_, _, _}, _, _}}:
      K.none.some(Pa.Place, Place.env(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.unpair{_, _}, _, _}}:
      K.none.some(Pa.Place, Place.env(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.pair{_, _, _}, _, _}}:
      K.none.some(Pa.Place, Place.env(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.data{_, _}, _, _}}:
      K.none.some(Pa.Place, Place.env(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.rfl{_, _}, _, _}}:
      K.none.some(Pa.Place, Place.env(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.mat{_, _, _, _}, _, _}}:
      K.none.some(Pa.Place, Place.env(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.norm{_, _}, _, _}}:
      K.none.some(Pa.Place, Place.env(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.arm{_, _, _, _, _, _}, _, _}}:
      K.none.some(Pa.Place, Place.env(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.more{_, _, _}, _, _}}:
      K.none.some(Pa.Place, Place.env(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.num{_, _, _, _}, _, _}}:
      K.none.some(Pa.Place, Place.env(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.test{_, _, _, _, _}, _, _}}:
      K.none.some(Pa.Place, Place.env(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.len{_, _, _}, _, _}}:
      K.none.some(Pa.Place, Place.env(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.at{_, _, _, _, _}, _, _}}:
      K.none.some(Pa.Place, Place.env(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.put{_, _, _, _, _, _}, _, _}}:
      K.none.some(Pa.Place, Place.env(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.ret{_}, _, _}}:
      K.none.some(Pa.Place, Place.env(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.eval{_}, _, _}}:
      K.none.some(Pa.Place, Place.env(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.app{_, _, _}, _, _}}:
      K.none.some(Pa.Place, Place.env(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.apply{_, _, _}, _, _}}:
      K.none.some(Pa.Place, Place.env(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.jump{_, _}, _, _}}:
      K.none.some(Pa.Place, Place.env(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.min{_, _}, _, _}}:
      K.none.some(Pa.Place, Place.env(p), p, h)
    case Fl.Step.next{Fl.State{Fl.Code.stuck{}, _, _}}:
      K.none.some(Pa.Place, Place.env(p), p, h)
    case Fl.Step.done{_}:
      K.none.some(Pa.Place, Place.env(p), p, h)
    case Fl.Step.stuck{}:
      K.none.some(Pa.Place, Place.env(p), p, h)
    case Fl.Step.wrong{}:
      K.none.some(Pa.Place, Place.env(p), p, h)

def child.env(m: Wa.MB(), +bs: List<&2, Fl.Block>, +steps: Nat, +p: Pa.Place, h: {Pa.Child.fork(bs, steps, m) == Some{p} : MP()}) -> Place.env(p):
  match m:
    case Some{+c}:
      step.env(Fl.State.run(steps, bs, Nc.Beside.start(c, Nc.Beside.values(c), Nil{})), p, h)
    case None{}:
      K.none.some(Pa.Place, Place.env(p), p, h)

def after.env(t: Fs.Turn, -resume: Fl.Val -> MP(), +p: Pa.Place, g: @+v: Fl.Val -> {resume(v) == Some{p} : MP()} -> Place.env(p), h: {Pa.Turn.after(t, resume) == Some{p} : MP()}) -> Place.env(p):
  match t:
    case Fs.Turn.ask{_, +v}:
      g(v, h)
    case Fs.Turn.halt{_}:
      K.none.some(Pa.Place, Place.env(p), p, h)
    case Fs.Turn.none{}:
      K.none.some(Pa.Place, Place.env(p), p, h)
    case Fs.Turn.wrong{}:
      K.none.some(Pa.Place, Place.env(p), p, h)
    case Fs.Turn.more{}:
      K.none.some(Pa.Place, Place.env(p), p, h)

def turn.env(+bs: List<&2, Fl.Block>, +fuel: Nat, turn: Nat, +steps: Nat, +k: Maybe<&2, Fl.Val>, +i: Tg.Bytes(), rs: List<&2, Tg.Bytes()>, +p: Pa.Place, h: {Pa.Turn.fork(bs, fuel, turn, steps, k, i, rs) == Some{p} : MP()}) -> Place.env(p):
  match turn rs:
    case 0n Nil{}:
      step.env(Fl.State.run(steps, bs, Fl.Step.next{Fs.Turn.start(k, i)}), p, h)
    case 0n Con{_, _}:
      step.env(Fl.State.run(steps, bs, Fl.Step.next{Fs.Turn.start(k, i)}), p, h)
    case 1n+(+t) Con{+r, +rest}:
      after.env(Fs.Flow.turn(fuel, bs, k, i), next => Pa.Turn.fork(bs, fuel, t, steps, Some{next}, r, rest), p, +v => g => turn.env(bs, fuel, t, steps, Some{v}, r, rest, p, g), h)
    case 1n+_ Nil{}:
      K.none.some(Pa.Place, Place.env(p), p, h)

def beside.env(m: MP(), +k: Nat, +bs: List<&2, Fl.Block>, +b: Nc.Beside, h: {Maybe.bind(&2, Pa.Place, Nc.Beside, m, p => Pa.Place.beside(k, bs, p)) == Some{b} : Wa.MB()}) -> Beside.env(b):
  match m:
    case Some{Pa.Place{+f, +hs}}:
      find.env(1n+k, bs, Pp.Start(bs, f, Fl.Val.opq{}), hs, b, Pp.exact.find(k, bs, Pp.Start(bs, f, Fl.Val.opq{}), hs, b, Pp.beside.exact(k, bs, f, hs, b, h)))
    case None{}:
      K.none.some(Nc.Beside, Beside.env(b), b, h)

def next.env(m: Wa.MB(), +p: Pa.Place, fit: @+b: Nc.Beside -> {m == Some{b} : Wa.MB()} -> Beside.env(b), h: {Pa.Next.fork(m) == Some{p} : MP()}) -> Place.env(p):
  match m:
    case Some{Nc.Beside{+c, +e, +hs, Fl.Frame{+g, +vs}, +gs, +js}}:
      %K.some.inj(Pa.Place, Pa.Place{Fl.Frame{g, vs}, gs}, p, h) : Place.env(_)
      fit(Nc.Beside{c, e, hs, Fl.Frame{g, vs}, gs, js})({==})
    case None{}:
      K.none.some(Pa.Place, Place.env(p), p, h)

# FACT: so are those of each place
def path.env(x: Pa.Path, +bs: List<&2, Fl.Block>, +i: Tg.Bytes(), +rs: List<&2, Tg.Bytes()>, +p: Pa.Place, h: {Pa.Path.fork(bs, x, i, rs) == Some{p} : MP()}) -> Place.env(p):
  match x:
    case Pa.Path.turn{+fuel, +turn, +steps}:
      turn.env(bs, fuel, turn, steps, None{}, i, rs, p, h)
    case Pa.Path.child{+path, +k, +steps}:
      child.env(Maybe.bind(&2, Pa.Place, Nc.Beside, Pa.Path.fork(bs, path, i, rs), q => Pa.Place.beside(k, bs, q)), bs, steps, p, h)
    case Pa.Path.next{+path, +k}:
      next.env(Maybe.bind(&2, Pa.Place, Nc.Beside, Pa.Path.fork(bs, path, i, rs), q => Pa.Place.beside(k, bs, q)), p, +b => e => beside.env(Pa.Path.fork(bs, path, i, rs), k, bs, b, e), h)

# No other hole
# -------------

def left.none(vs: Fl.Val, +i: Nat, h: T(Val.is_env(vs))) -> {Ro.Values.left(vs, [0n], 1n+i) == vs : Fl.Val}:
  match vs:
    case Fl.Val.con{+x, +rest}:
      Equal.cong(Fl.Val, Fl.Val, z => Fl.Val.con{x, z}, Ro.Values.left(rest, [0n], 2n+i), rest, left.none(rest, 1n+i, h))
    case Fl.Val.lab{+x1}:
      K.ff({Fl.Val.nil{} == Fl.Val.lab{x1} : Fl.Val}, h)
    case Fl.Val.rfl{}:
      K.ff({Fl.Val.nil{} == Fl.Val.rfl{} : Fl.Val}, h)
    case Fl.Val.opq{}:
      K.ff({Fl.Val.nil{} == Fl.Val.opq{} : Fl.Val}, h)
    case Fl.Val.tup{+x1, +x2, +x3}:
      K.ff({Fl.Val.nil{} == Fl.Val.tup{x1, x2, x3} : Fl.Val}, h)
    case Fl.Val.ctor{+x1, +x2}:
      K.ff({Fl.Val.nil{} == Fl.Val.ctor{x1, x2} : Fl.Val}, h)
    case Fl.Val.nat{+x1}:
      K.ff({Fl.Val.nil{} == Fl.Val.nat{x1} : Fl.Val}, h)
    case Fl.Val.u32{+x1}:
      K.ff({Fl.Val.nil{} == Fl.Val.u32{x1} : Fl.Val}, h)
    case Fl.Val.word{+x1, +x2}:
      K.ff({Fl.Val.nil{} == Fl.Val.word{x1, x2} : Fl.Val}, h)
    case Fl.Val.odd{+x1}:
      K.ff({Fl.Val.nil{} == Fl.Val.odd{x1} : Fl.Val}, h)
    case Fl.Val.fun{+x1, +x2}:
      K.ff({Fl.Val.nil{} == Fl.Val.fun{x1, x2} : Fl.Val}, h)
    case Fl.Val.exp{+x1, +x2}:
      K.ff({Fl.Val.nil{} == Fl.Val.exp{x1, x2} : Fl.Val}, h)
    case Fl.Val.nil{}:
      {==}

# FACT: all levels of a frame with no hole but the value that it waits for
def whole(+path: Pa.Path, +bs: List<&2, Fl.Block>, +i: Tg.Bytes(), +rs: List<&2, Tg.Bytes()>, +f: Nt.Fn, +vs: Fl.Val, e: {Pa.Path.fork(bs, path, i, rs) == Some{Pa.Place{Fl.Frame{f, vs}, [0n]}} : MP()}, h: Left(vs, [0n], 1n)) -> T(Sa.Levels.are_kinds(vs)):
  %left.none(vs, 0n, path.env(path, bs, i, rs, Pa.Place{Fl.Frame{f, vs}, [0n]}, e)) : T(Sa.Levels.are_kinds(_))
  h
