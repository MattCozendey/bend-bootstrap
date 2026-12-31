# The answer to an offer, and the source program
# ==============================================
#
# A value x comes to the frame f, and the offer of its call B has the answer y. A main goes on with the cut of f, up to its hook,
# where it gives y to the frame that f pushed. The source program runs f as it is: it comes to B with the real values, and B gives a
# value u for which y stands. So both go on from the same pushed frame, each with its own frames below (js of the role, ks of the
# source). This is Now.give at a frame with an offer (state.bend, Rows.role).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/calls.bend as Cc
import ../../../../Compiler/Native/proofs/walk.bend as Wa
import ../../../../Compiler/Select/proofs/lanes_fork.bend as Lf
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../../../shared/target.bend as Tg
import ../cut.bend as Cu
import ./more_run.bend as M
import ./cut_quiet.bend as Q
import ./value_flow.bend as V
import ./value_helper.bend as H
import ./value_main.bend as Vm
import ./value_safe.bend as S

def MB() -> Data:
  Maybe<&2, Nc.Beside>

# Only the value that the frame waited for may differ
def alike.at(i: Nat, +x: Fl.Val, +vs: Fl.Val, h: {Nc.Holes.has([0n], i) == False{} : Bool}) -> {Fl.Val.at(Fl.Val.con{Fl.Val.opq{}, vs}, i) == Fl.Val.at(Fl.Val.con{x, vs}, i) : Maybe<&2, Fl.Val>}:
  match i:
    case 0n:
      K.ft({Fl.Val.at(Fl.Val.con{Fl.Val.opq{}, vs}, 0n) == Fl.Val.at(Fl.Val.con{x, vs}, 0n) : Maybe<&2, Fl.Val>}, h)
    case 1n+_:
      {==}

def alike(+x: Fl.Val, +vs: Fl.Val) -> Nc.Alike([0n], Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{x, vs}):
  ({==}, +i => h => alike.at(i, x, vs, h))

# What both do
# ------------

# r: the call B with the real values. The role is at its hook on the frames of r, and the source goes on there with a value u for which y stands
def Answered(+bs: M.Bs(), +cs: M.Bs(), +c2: Fl.Code, +f: Fl.Frame, +x: Fl.Val, +y: Fl.Val, +js: M.Fs(), +ks: M.Fs()) -> Type:
  match f:
    case Fl.Frame{+u, +vs}:
      Sigma<Nc.Beside, r => Vm.Goes(cs, Wa.St(c2, Fl.Val.con{x, vs}, js), Vm.Asks(Nc.Beside.frames(r, js))) &
        Sigma<Fl.Val, v => Ro.Level.is_like(y, v) & Vm.Goes(bs, Fl.Step.ret(bs, x, Con{Fl.Frame{u, vs}, ks}), Fl.Step.ret(bs, v, Nc.Beside.frames(r, ks)))>>

def answered.real(+bs: M.Bs(), +cs: M.Bs(), +c2: Fl.Code, +u: Nt.Fn, +vs: Fl.Val, +x: Fl.Val, +y: Fl.Val, +js: M.Fs(), +ks: M.Fs(), +b: Nc.Beside, +q: Cc.Free(b), +r: Nc.Beside, l: Nc.Beside.is_like(b, r),
  m: Vm.Real(bs, b, Fl.Step.ret(bs, x, Con{Fl.Frame{u, vs}, ks}), r, ks), a: Vm.Goes(cs, Wa.St(c2, Fl.Val.con{x, vs}, js), Vm.Asks(Nc.Beside.frames(r, js))),
  w: Vm.Right(bs, Fl.Step.ret(bs, x, Con{Fl.Frame{u, vs}, ks})), p: Vm.Promise(a0 => b0 => Ro.Level.is_like(a0, b0), bs, b, y)) -> Answered(bs, cs, c2, Fl.Frame{u, vs}, x, y, js, ks):
  (+to, need) = m
  (r, (a, Vm.use.promise(a0 => b0 => Ro.Level.is_like(a0, b0), bs, b, Fl.Step.ret(bs, x, Con{Fl.Frame{u, vs}, ks}), r, ks, y, need,
    p(S.Beside.frame(r), S.Beside.rest(r, ks), S.call.safe(bs, b, r, ks, q, l, Vm.right.on(bs, Fl.Step.ret(bs, x, Con{Fl.Frame{u, vs}, ks}), Lf.Beside.start_of(r, ks), to, w))))))

def answered.comes(+k: Nat, +bs: M.Bs(), +cs: M.Bs(), +hk: Vm.Has.hook(cs), +u: Nt.Fn, +g: Nt.Fn, +n: Nat, +c: Fl.Code, +c2: Fl.Code, +hs: Nc.Holes(), +i: Q.In([0n], hs), z: H.Cutting(bs, u, g, n, c, c2, Cu.End.value{}), +vs: Fl.Val, +x: Fl.Val, +y: Fl.Val, +js: M.Fs(), +ks: M.Fs(),
  +b: Nc.Beside, +q: Cc.Free(b), o: Nc.Beside.comes(k, bs, hs, b, Fl.Frame{u, vs}, x), w: Vm.Right(bs, Fl.Step.ret(bs, x, Con{Fl.Frame{u, vs}, ks})), p: Vm.Promise(a0 => b0 => Ro.Level.is_like(a0, b0), bs, b, y)) -> Answered(bs, cs, c2, Fl.Frame{u, vs}, x, y, js, ks):
  (+d, t) = z
  (+r, o1) = o
  (e, o2) = o1
  (l, m) = o2
  answered.real(bs, cs, c2, u, vs, x, y, js, ks, b, q, r, l, Vm.real.of(bs, b, r, Fl.Frame{u, vs}, x, ks, m),
    Vm.found.asks(cs, hk, c2, Fl.Val.con{x, vs}, r, js, H.frame.found(k, bs, cs, u, g, n, c, vs, hs, x, c2, Cu.End.value{}, r, js, i, d, t, e)), w, p)

def answered.or(+k: Nat, +bs: M.Bs(), +cs: M.Bs(), +hk: Vm.Has.hook(cs), +u: Nt.Fn, +g: Nt.Fn, +n: Nat, +c: Fl.Code, +c2: Fl.Code, +hs: Nc.Holes(), +i: Q.In([0n], hs), z: H.Cutting(bs, u, g, n, c, c2, Cu.End.value{}), +vs: Fl.Val, +x: Fl.Val, +y: Fl.Val, +js: M.Fs(), +ks: M.Fs(),
  +b: Nc.Beside, +q: Cc.Free(b), o: Either<Nc.Frame.is_wrong(bs, [0n], Fl.Frame{u, vs}, x), Nc.Beside.comes(k, bs, hs, b, Fl.Frame{u, vs}, x)>, w: Vm.Right(bs, Fl.Step.ret(bs, x, Con{Fl.Frame{u, vs}, ks})), p: Vm.Promise(a0 => b0 => Ro.Level.is_like(a0, b0), bs, b, y)) ->
  Answered(bs, cs, c2, Fl.Frame{u, vs}, x, y, js, ks):
  match o:
    case Inl{e}:
      Vm.wrong.not(Answered(bs, cs, c2, Fl.Frame{u, vs}, x, y, js, ks), bs, [0n], u, vs, x, ks, w, e)
    case Inr{m}:
      answered.comes(k, bs, cs, hk, u, g, n, c, c2, hs, i, z, vs, x, y, js, ks, b, q, m, w, p)

# The offer
# ---------

# the law of an offer, and the promise of its answer, for one call b
def Known(+k: Nat, +bs: M.Bs(), +u: Nt.Fn, +vs: Fl.Val, +t: Pa.Offer, +x: Fl.Val, +y: Fl.Val) -> Type:
  Sigma<Nc.Beside, b => {Pa.Offer.beside(k, bs, t) == Some{b} : MB()} & Either<Nc.Frame.is_wrong(bs, [0n], Fl.Frame{u, vs}, x), Nc.Beside.comes(1n+k, bs, Pa.Offer.gaps(t), b, Fl.Frame{u, vs}, x)> & Vm.Promise(a0 => b0 => Ro.Level.is_like(a0, b0), bs, b, y)>

def same.beside(+m: MB(), +a: Nc.Beside, +b: Nc.Beside, e: {m == Some{a} : MB()}, g: {m == Some{b} : MB()}) -> {b == a : Nc.Beside}:
  K.some.inj(Nc.Beside, b, a, Equal.trans(MB(), Some{b}, m, Some{a}, Equal.sym(MB(), m, Some{b}, g), e))

def Has.one(+n: MB()) -> Data:
  Sigma<&2, &2, Nc.Beside, b => {n == Some{b} : MB()}>

# an offer has its call
def found.of(m: MB(), +t: Pa.Offer, +t2: Pa.Offer, +n: MB(), +q: {n == m : MB()}, h: {Pa.Offer.if(m, t) == Some{t2} : Maybe<&2, Pa.Offer>}) -> Has.one(n):
  match m:
    case Some{+b}:
      (b, q)
    case None{}:
      K.none.some(Pa.Offer, Has.one(n), t2, h)

# what is known of a run: the program is well formed and never wrong
def Runs(+q: Fs.Prog, +i: Tg.Bytes(), +rs: List<&2, Tg.Bytes()>) -> Type:
  {Fs.Prog.is_ok(q) == True{} : Bool} & Fs.Safe(q, i, rs)

def known.both(+k: Nat, +bs: M.Bs(), +u: Nt.Fn, +vs: Fl.Val, +t: Pa.Offer, +x: Fl.Val, +y: Fl.Val, +b: Nc.Beside, +e: {Pa.Offer.beside(k, bs, t) == Some{b} : MB()},
  o: Either<Nc.Frame.is_wrong(bs, [0n], Fl.Frame{u, vs}, x), Nc.Beside.comes(1n+k, bs, Pa.Offer.gaps(t), b, Fl.Frame{u, vs}, x)>,
  h: Sigma<Nc.Beside, b2 => {Pa.Offer.beside(k, bs, t) == Some{b2} : MB()} & Vm.Promise(a0 => b0 => Ro.Level.is_like(a0, b0), bs, b2, y)>) -> Known(k, bs, u, vs, t, x, y):
  (+b2, h1) = h
  (+g, p) = h1
  (b, (e, (o, (%same.beside(Pa.Offer.beside(k, bs, t), b, b2, e, g) : Vm.Promise(a0 => b0 => Ro.Level.is_like(a0, b0), bs, _, y); p))))

# what the law an_offer_is_enough gives for the call r that the offer t comes to
def Enough(+k: Nat, +bs: M.Bs(), +b0: Nc.Beside, +u: Nt.Fn, +vs: Fl.Val, +t: Pa.Offer) -> Type:
  Sigma<Nc.Beside, r => {Pa.Offer.beside(k, bs, t) == Some{r} : MB()} & Pa.Offer.is_like(b0, r) & Nc.Beside.is_one(bs, r) &
    (@+ws: Fl.Val -> @+x1: Fl.Val -> Nc.Alike([0n], Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{x1, ws}) ->
      Either<Nc.Frame.is_wrong(bs, [0n], Fl.Frame{u, ws}, x1), Nc.Beside.comes(1n+k, bs, Pa.Offer.gaps(t), r, Fl.Frame{u, ws}, x1)>)>

def Promised(+k: Nat, +bs: M.Bs(), +t: Pa.Offer, +y: Fl.Val) -> Type:
  Sigma<Nc.Beside, b2 => {Pa.Offer.beside(k, bs, t) == Some{b2} : MB()} & Vm.Promise(a0 => b0 => Ro.Level.is_like(a0, b0), bs, b2, y)>

def known.of(+k: Nat, +bs: M.Bs(), +b0: Nc.Beside, +u: Nt.Fn, +vs: Fl.Val, +t: Pa.Offer, +x: Fl.Val, +y: Fl.Val, h: Enough(k, bs, b0, u, vs, t), g: Promised(k, bs, t, y)) -> Known(k, bs, u, vs, t, x, y):
  (+b, e1) = h
  (+e, e2) = e1
  (_, e3) = e2
  (_, all) = e3
  known.both(k, bs, u, vs, t, x, y, b, e, all(vs)(x)(alike(x, vs)), g)

def promised(+q: Fs.Prog, +w: Tg.Bytes(), +i: Tg.Bytes(), +rs: List<&2, Tg.Bytes()>, r: Runs(q, i, rs), +path: Pa.Path, +k: Nat, +u: Nt.Fn, +vs: Fl.Val, +t: Pa.Offer, +o: Pa.Offer, +y: Fl.Val,
  +pl: {Pa.Path.fork(Fs.Prog.blocks(q), path, i, rs) == Some{Pa.Place{Fl.Frame{u, vs}, [0n]}} : Maybe<&2, Pa.Place>},
  +of: {Pa.Place.offer(k, Fs.Prog.blocks(q), Pa.Place{Fl.Frame{u, vs}, [0n]}) == Some{t} : Maybe<&2, Pa.Offer>}, l: Ro.Offer.is_like(o, t), g: Ro.Offer.gives(Ro.Run{q, w, i, rs}, o, y)) -> Promised(k, Fs.Prog.blocks(q), t, y):
  (+ok, safe) = r
  (_, gives) = g
  +bs = Fs.Prog.blocks(q)
  gives(path)(k)(t)((ok, (safe, (%Equal.sym(Maybe<&2, Pa.Place>, Pa.Path.fork(bs, path, i, rs), Some{Pa.Place{Fl.Frame{u, vs}, [0n]}}, pl) : {Maybe.bind(&2, Pa.Place, Pa.Offer, _, z => Pa.Place.offer(k, bs, z)) == Some{t} : Maybe<&2, Pa.Offer>}; of))))(l)

# the value that the frame waited for is a hole of each offer
def gaps.if(m: MB(), +k: Nat, +bs: M.Bs(), +u: Nt.Fn, +vs: Fl.Val, +t: Pa.Offer, h: {Pa.Offer.if(m, Pa.Offer.make(k, bs, Pa.Place{Fl.Frame{u, vs}, [0n]})) == Some{t} : Maybe<&2, Pa.Offer>}) -> Q.In([0n], Pa.Offer.gaps(t)):
  match m:
    case Some{_}:
      %K.some.inj(Pa.Offer, Pa.Offer.make(k, bs, Pa.Place{Fl.Frame{u, vs}, [0n]}), t, h) : Q.In([0n], Pa.Offer.gaps(_))
      {==}
    case None{}:
      K.none.some(Pa.Offer, Q.In([0n], Pa.Offer.gaps(t)), t, h)

def free.of(+k: Nat, +bs: M.Bs(), t: Pa.Offer, +b: Nc.Beside, h: {Pa.Offer.beside(k, bs, t) == Some{b} : MB()}) -> Cc.Free(b):
  match t:
    case Pa.Offer{+f, +vs, +hs}:
      Cc.find.free(1n+k, bs, Fl.Step.ret(bs, Fl.Val.opq{}, [Fl.Frame{f, vs}]), hs, b, h)

def answered.known(+k: Nat, +bs: M.Bs(), +cs: M.Bs(), +hk: Vm.Has.hook(cs), +u: Nt.Fn, +g: Nt.Fn, +n: Nat, +c: Fl.Code, +c2: Fl.Code, z: H.Cutting(bs, u, g, n, c, c2, Cu.End.value{}), +vs: Fl.Val, +t: Pa.Offer, +i: Q.In([0n], Pa.Offer.gaps(t)), +x: Fl.Val, +y: Fl.Val, +js: M.Fs(), +ks: M.Fs(),
  w: Vm.Right(bs, Fl.Step.ret(bs, x, Con{Fl.Frame{u, vs}, ks})), h: Known(k, bs, u, vs, t, x, y)) -> Answered(bs, cs, c2, Fl.Frame{u, vs}, x, y, js, ks):
  (+b, h1) = h
  (+e, h2) = h1
  (o, p) = h2
  answered.or(1n+k, bs, cs, hk, u, g, n, c, c2, Pa.Offer.gaps(t), i, z, vs, x, y, js, ks, b, free.of(k, bs, t, b, e), o, w, p)

# LAW: main offered the call o of the frame of u and vs (Held.fine), and has the answer y (Claim.gives). A value x comes to the frame. Then main comes with the cut
# c2 to its hook, and the source program comes with a value v, for which y stands, to the same pushed frame. Each keeps its own frames below, js and ks
def the_answer_follows(+q: Fs.Prog, +w: Tg.Bytes(), +i: Tg.Bytes(), +rs: List<&2, Tg.Bytes()>, r: Runs(q, i, rs), +path: Pa.Path, +k: Nat, +u: Nt.Fn, +vs: Fl.Val, +b0: Nc.Beside, +t: Pa.Offer, +o: Pa.Offer, +x: Fl.Val, +y: Fl.Val,
  +pl: {Pa.Path.fork(Fs.Prog.blocks(q), path, i, rs) == Some{Pa.Place{Fl.Frame{u, vs}, [0n]}} : Maybe<&2, Pa.Place>}, +fo: {Pa.Place.beside(k, Fs.Prog.blocks(q), Pa.Place{Fl.Frame{u, vs}, [0n]}) == Some{b0} : MB()},
  +of: {Pa.Place.offer(k, Fs.Prog.blocks(q), Pa.Place{Fl.Frame{u, vs}, [0n]}) == Some{t} : Maybe<&2, Pa.Offer>}, l: Ro.Offer.is_like(o, t), g: Ro.Offer.gives(Ro.Run{q, w, i, rs}, o, y),
  +cs: M.Bs(), +hk: Vm.Has.hook(cs), +g2: Nt.Fn, +n: Nat, +c: Fl.Code, +c2: Fl.Code, z: H.Cutting(Fs.Prog.blocks(q), u, g2, n, c, c2, Cu.End.value{}), +js: M.Fs(), +ks: M.Fs(), right: Vm.Right(Fs.Prog.blocks(q), Fl.Step.ret(Fs.Prog.blocks(q), x, Con{Fl.Frame{u, vs}, ks}))) ->
  Answered(Fs.Prog.blocks(q), cs, c2, Fl.Frame{u, vs}, x, y, js, ks):
  +bs = Fs.Prog.blocks(q)
  answered.known(k, bs, cs, hk, u, g2, n, c, c2, z, vs, t, gaps.if(Pa.Place.beside(k, bs, Pa.Place{Fl.Frame{u, vs}, [0n]}), k, bs, u, vs, t, of), x, y, js, ks, right,
    known.of(k, bs, b0, u, vs, t, x, y, Pa.an_offer_is_enough(bs, path, i, rs, k, u, vs, [0n], b0, t, pl, fo, of), promised(q, w, i, rs, r, path, k, u, vs, t, o, y, pl, of, l, g)))
