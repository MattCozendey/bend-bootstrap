# The answer to an offer, and the source program
# ==============================================
#
# A value x comes to the frame f = F{u, vs}, whose offer has the answer y (Held.fine of state.bend, and Claim.gives). A main goes on with the cut of f.
# LAW the_answer_follows, one of these two:
# - Stays: f gets stuck before its call, and its cut too.
# - Answered: the cut comes to the hook on a new frame g over js, its own frames. The source program comes with a value v to g over ks, its own
#   frames, and y stands for v. It takes one step or more.
# js and ks are any frames: those of Rows.role and of Rows.real.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/calls.bend as Cc
import ../../../../Compiler/Native/proofs/walk.bend as Wa
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/lanes_fork.bend as Lf
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../Pair/partner.bend as Pa
import ../../../Pair/proofs/partner.bend as Pp
import ../../../Pair/role.bend as Ro
import ../../../shared/target.bend as Tg
import ../cut.bend as Cu
import ./cut_found.bend as F
import ./cut_offer.bend as Of
import ./cut_quiet.bend as Q
import ./cut_stuck.bend as Cs
import ./more_run.bend as M
import ./state.bend as St
import ./stick_same.bend as Sk
import ./talk_held.bend as Th
import ./turns_flow.bend as Tf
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

def Stays(+bs: M.Bs(), +cs: M.Bs(), +c2: Fl.Code, +u: Nt.Fn, +vs: Fl.Val, +x: Fl.Val, +js: M.Fs(), +ks: M.Fs()) -> Data:
  Gc.And(Vm.Goes(cs, Wa.St(c2, Fl.Val.con{x, vs}, js), Fl.Step.stuck{}), Vm.Goes(bs, Fl.Step.ret(bs, x, Con{Fl.Frame{u, vs}, ks}), Fl.Step.stuck{}))

def Answered(+bs: M.Bs(), +cs: M.Bs(), +c2: Fl.Code, +u: Nt.Fn, +vs: Fl.Val, +x: Fl.Val, +y: Fl.Val, +js: M.Fs(), +ks: M.Fs()) -> Data:
  Hp.Ex(Fl.Frame, g => Gc.And(Vm.Goes(cs, Wa.St(c2, Fl.Val.con{x, vs}, js), Vm.Asks(Con{g, js})),
    Hp.Ex(Fl.Val, v => Gc.And(St.Level.same(y, v), Hp.Ex(Nat, m => {Fl.State.run(1n+m, bs, Fl.Step.ret(bs, x, Con{Fl.Frame{u, vs}, ks})) == Fl.Step.ret(bs, v, Con{g, ks}) : Fl.Step})))))

def Follows(+bs: M.Bs(), +cs: M.Bs(), +c2: Fl.Code, +u: Nt.Fn, +vs: Fl.Val, +x: Fl.Val, +y: Fl.Val, +js: M.Fs(), +ks: M.Fs()) -> Data:
  Gc.Alt(Stays(bs, cs, c2, u, vs, x, js, ks), Answered(bs, cs, c2, u, vs, x, y, js, ks))

# The first step
# --------------

def Step.depth(s: Fl.Step) -> Nat:
  match s:
    case Fl.Step.next{Fl.State{_, _, fs}}:
      List.length(&2, Fl.Frame, fs)
    case _:
      0n

def length.over(js: M.Fs(), +ks: M.Fs()) -> {List.length(&2, Fl.Frame, List.append(&2, Fl.Frame, js, ks)) == Nat.add(List.length(&2, Fl.Frame, js), List.length(&2, Fl.Frame, ks)) : Nat}:
  match js:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Fl.Frame, List.append(&2, Fl.Frame, rest, ks)), Nat.add(List.length(&2, Fl.Frame, rest), List.length(&2, Fl.Frame, ks)), length.over(rest, ks))

def le.not(n: Nat) -> {Nat.is_le(1n+n, n) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+m):
      le.not(m)

# a call over frames has more frames than they are
def deep.not(+js: M.Fs(), +ks: M.Fs(), h: {List.length(&2, Fl.Frame, ks) == 1n+List.length(&2, Fl.Frame, List.append(&2, Fl.Frame, js, ks)) : Nat}) -> Empty:
  +n = List.length(&2, Fl.Frame, List.append(&2, Fl.Frame, js, ks))
  K.ff(Empty, Equal.trans(Bool, False{}, Nat.is_le(1n+n, n), True{}, Equal.sym(Bool, Nat.is_le(1n+n, n), False{}, le.not(n)),
    (%h : {Nat.is_le(_, n) == True{} : Bool}; (%Equal.sym(Nat, n, Nat.add(List.length(&2, Fl.Frame, js), List.length(&2, Fl.Frame, ks)), length.over(js, ks)) : {Nat.is_le(List.length(&2, Fl.Frame, ks), _) == True{} : Bool};
      K.le.right(List.length(&2, Fl.Frame, js), List.length(&2, Fl.Frame, ks))))))

def start.not(ok: Bool, +c: Fl.Code, +v: Fl.Val, +js: M.Fs(), +ks: M.Fs(), +d: Fl.Code, +e: Fl.Val, +g: Fl.Frame, h: {Fl.Step.start(ok, c, v, ks) == Wa.St(d, e, Con{g, List.append(&2, Fl.Frame, js, ks)}) : Fl.Step}) -> Empty:
  match ok:
    case True{}:
      deep.not(js, ks, Equal.cong(Fl.Step, Nat, s => Step.depth(s), Wa.St(c, v, ks), Wa.St(d, e, Con{g, List.append(&2, Fl.Frame, js, ks)}), h))
    case False{}:
      K.zero.succ(Empty, List.length(&2, Fl.Frame, List.append(&2, Fl.Frame, js, ks)), Equal.cong(Fl.Step, Nat, s => Step.depth(s), Fl.Step.wrong{}, Wa.St(d, e, Con{g, List.append(&2, Fl.Frame, js, ks)}), h))

# the frame f is not at its call yet
def ret.not(+bs: M.Bs(), +u: Nt.Fn, +g: Nt.Fn, +n: Nat, +c: Fl.Code, +vs: Fl.Val, +x: Fl.Val, +ks: M.Fs(), d: {Fl.Block.find(bs, u) == Some{Fl.Block{g, Fl.Way.frame{}, n, c}} : Maybe<&2, Fl.Block>}, r: Nc.Beside,
  h: {Fl.Step.ret(bs, x, Con{Fl.Frame{u, vs}, ks}) == Lf.Beside.start_of(r, ks) : Fl.Step}) -> Empty:
  match r:
    case Nc.Beside{+c3, +e, +hs, +g3, +gs, +js}:
      start.not(Nat.is_eq(n, Fl.Val.length(Fl.Val.con{x, vs})), c, Fl.Val.con{x, vs}, js, ks, c3, e, g3,
        (%d : {Fl.Step.enter(_, Fl.Way.frame{}, Fl.Val.con{x, vs}, ks) == Wa.St(c3, e, Con{g3, List.append(&2, Fl.Frame, js, ks)}) : Fl.Step}; h))

def Later(+bs: M.Bs(), +s: Fl.Step, +t: Fl.Step) -> Data:
  Hp.Ex(Nat, m => {Fl.State.run(1n+m, bs, s) == t : Fl.Step})

def run.zero(+bs: M.Bs(), s: Fl.Step, +t: Fl.Step, e: {Fl.State.run(0n, bs, s) == t : Fl.Step}) -> {s == t : Fl.Step}:
  match s:
    case Fl.Step.next{_}:
      e
    case Fl.Step.done{_}:
      e
    case Fl.Step.stuck{}:
      e
    case Fl.Step.wrong{}:
      e

def later(n: Nat, +bs: M.Bs(), +s: Fl.Step, +t: Fl.Step, e: {Fl.State.run(n, bs, s) == t : Fl.Step}, no: {s == t : Fl.Step} -> Empty) -> Later(bs, s, t):
  match n:
    case 0n:
      Empty.absurd(Later(bs, s, t), no(run.zero(bs, s, t, e)))
    case 1n+(+m):
      (m, e)

def later.on(+bs: M.Bs(), +s: Fl.Step, +t: Fl.Step, +z: Fl.Step, a: Later(bs, s, t), b: Cc.Reaches(bs, t, z)) -> Later(bs, s, z):
  (+m, e) = a
  (+n, g) = b
  (Nat.add(m, n), Equal.trans(Fl.Step, Fl.State.run(Nat.add(1n+m, n), bs, s), Fl.State.run(n, bs, Fl.State.run(1n+m, bs, s)), z, Rf.run.add(1n+m, n, bs, s), (%Equal.sym(Fl.Step, Fl.State.run(1n+m, bs, s), t, e) : {Fl.State.run(n, bs, _) == z : Fl.Step}; g)))

# The call with the real values
# -----------------------------

def like.data(b: Nc.Beside, r: Nc.Beside, l: Nc.Beside.is_like(b, r)) -> Wa.Like(b, r):
  match b r:
    case Nc.Beside{+c, +e, +hs, Fl.Frame{+g, +vs}, +gs, +js} Nc.Beside{+d, +u, +hs2, Fl.Frame{+h, +ws}, +gs2, +js2}:
      (p1, (p2, (p3, (p4, (s, s2))))) = l
      (p1, (p2, (p3, (p4, (A.same.of(hs, e, u, s), A.same.of(gs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{Fl.Val.opq{}, ws}, s2))))))

# what b gives, the call r with the real values gives to its frames
def call.back(+bs: M.Bs(), b: Nc.Beside, r: Nc.Beside, +ks: M.Fs(), +y: Fl.Val, +q: Cc.Free(b), l: Wa.Like(b, r), k: Nc.Beside.gives(bs, b, y)) -> Cc.Reaches(bs, Lf.Beside.start_of(r, ks), Fl.Step.ret(bs, y, Con{S.Beside.frame(r), S.Beside.rest(r, ks)})):
  match b r:
    case Nc.Beside{+c, +e, +hs, Fl.Frame{+g, +vs}, +gs, +js} Nc.Beside{+d, +u, +hs2, Fl.Frame{+h, +ws}, +gs2, +js2}:
      (+cd, (_, (_, (_, (+s, _))))) = l
      %cd : Cc.Reaches(bs, Wa.St(_, u, Con{Fl.Frame{h, ws}, List.append(&2, Fl.Frame, js2, ks)}), Fl.Step.ret(bs, y, Con{Fl.Frame{h, ws}, List.append(&2, Fl.Frame, js2, ks)}))
      Cc.gives.back(bs, c, e, u, hs, y, Fl.Frame{h, ws}, List.append(&2, Fl.Frame, js2, ks), q, s, k(Fl.Frame{h, ws}, List.append(&2, Fl.Frame, js2, ks)))

def level.same(+y: Fl.Val, +v: Fl.Val, h: Ro.Level.is_like(y, v)) -> St.Level.same(y, v):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{e}:
      Inr{e}

def frames.of(r: Nc.Beside, +fs: M.Fs(), j: {F.Beside.js(r) == Nil{} : M.Fs()}) -> {Nc.Beside.frames(r, fs) == Con{S.Beside.frame(r), fs} : M.Fs()}:
  match r:
    case Nc.Beside{+c, +e, +hs, +g, +gs, +js}:
      %Equal.sym(M.Fs(), js, Nil{}, j) : {Con{g, List.append(&2, Fl.Frame, _, fs)} == Con{g, fs} : M.Fs()}
      {==}

def rest.of(r: Nc.Beside, +fs: M.Fs(), j: {F.Beside.js(r) == Nil{} : M.Fs()}) -> {S.Beside.rest(r, fs) == fs : M.Fs()}:
  match r:
    case Nc.Beside{+c, +e, +hs, +g, +gs, +js}:
      %Equal.sym(M.Fs(), js, Nil{}, j) : {List.append(&2, Fl.Frame, _, fs) == fs : M.Fs()}
      {==}

def Said(+bs: M.Bs(), +b: Nc.Beside, +y: Fl.Val) -> Type:
  Sigma<Fl.Val, v => Ro.Level.is_like(y, v) & Nc.Beside.gives(bs, b, v)>

def answered.said(+bs: M.Bs(), +cs: M.Bs(), +c2: Fl.Code, +u: Nt.Fn, +vs: Fl.Val, +x: Fl.Val, +y: Fl.Val, +js: M.Fs(), +ks: M.Fs(), +b: Nc.Beside, +q: Cc.Free(b), +r: Nc.Beside, +l: Wa.Like(b, r), +j: {F.Beside.js(r) == Nil{} : M.Fs()},
  +a: Vm.Goes(cs, Wa.St(c2, Fl.Val.con{x, vs}, js), Vm.Asks(Nc.Beside.frames(r, js))), +to: Later(bs, Fl.Step.ret(bs, x, Con{Fl.Frame{u, vs}, ks}), Lf.Beside.start_of(r, ks)), p: Said(bs, b, y)) -> Answered(bs, cs, c2, u, vs, x, y, js, ks):
  (+v, p1) = p
  (e, k) = p1
  (S.Beside.frame(r), ((%frames.of(r, js, j) : Vm.Goes(cs, Wa.St(c2, Fl.Val.con{x, vs}, js), Vm.Asks(_)); a),
    (v, (level.same(y, v, e), (%rest.of(r, ks, j) : Later(bs, Fl.Step.ret(bs, x, Con{Fl.Frame{u, vs}, ks}), Fl.Step.ret(bs, v, Con{S.Beside.frame(r), _}));
      later.on(bs, Fl.Step.ret(bs, x, Con{Fl.Frame{u, vs}, ks}), Lf.Beside.start_of(r, ks), Fl.Step.ret(bs, v, Con{S.Beside.frame(r), S.Beside.rest(r, ks)}), to, call.back(bs, b, r, ks, v, q, l, k)))))))

def is.found(+cs: M.Bs(), +c: Fl.Code, +v: Fl.Val, +r: Nc.Beside, +fs: M.Fs(), f: F.Found(cs, c, v, Cu.End.value{}, r, Nil{}, fs)) -> {F.Beside.js(r) == Nil{} : M.Fs()}:
  (j, _) = f
  j

def to.start(+bs: M.Bs(), +s: Fl.Step, +t: Fl.Step, g: Vm.Goes(bs, s, t), no: {s == t : Fl.Step} -> Empty) -> Later(bs, s, t):
  (+n, e) = g
  later(n, bs, s, t, e, no)

def real.to(+bs: M.Bs(), +b: Nc.Beside, +s: Fl.Step, +r: Nc.Beside, +fs: M.Fs(), m: Vm.Real(bs, b, s, r, fs)) -> Vm.Goes(bs, s, Lf.Beside.start_of(r, fs)):
  (to, _) = m
  to

def answered.real(+bs: M.Bs(), +cs: M.Bs(), +hk: Vm.Has.hook(cs), +u: Nt.Fn, +g: Nt.Fn, +n: Nat, +c: Fl.Code, +c2: Fl.Code, +vs: Fl.Val, +x: Fl.Val, +y: Fl.Val, +js: M.Fs(), +ks: M.Fs(), +b: Nc.Beside, +q: Cc.Free(b), +r: Nc.Beside, +l: Wa.Like(b, r),
  +d: {Fl.Block.find(bs, u) == Some{Fl.Block{g, Fl.Way.frame{}, n, c}} : Maybe<&2, Fl.Block>}, +to: Vm.Goes(bs, Fl.Step.ret(bs, x, Con{Fl.Frame{u, vs}, ks}), Lf.Beside.start_of(r, ks)), +f: F.Found(cs, c2, Fl.Val.con{x, vs}, Cu.End.value{}, r, Nil{}, js),
  w: Vm.Right(bs, Fl.Step.ret(bs, x, Con{Fl.Frame{u, vs}, ks})), p: Vm.Promise(a0 => b0 => Ro.Level.is_like(a0, b0), bs, b, y)) -> Answered(bs, cs, c2, u, vs, x, y, js, ks):
  answered.said(bs, cs, c2, u, vs, x, y, js, ks, b, q, r, l, is.found(cs, c2, Fl.Val.con{x, vs}, r, js, f), Vm.found.asks(cs, hk, c2, Fl.Val.con{x, vs}, r, js, f),
    to.start(bs, Fl.Step.ret(bs, x, Con{Fl.Frame{u, vs}, ks}), Lf.Beside.start_of(r, ks), to, h => ret.not(bs, u, g, n, c, vs, x, ks, d, r, h)),
    p(S.Beside.frame(r), S.Beside.rest(r, ks), S.call.safe(bs, b, r, ks, q, Cc.is.like(b, r, l), Vm.right.on(bs, Fl.Step.ret(bs, x, Con{Fl.Frame{u, vs}, ks}), Lf.Beside.start_of(r, ks), to, w))))

def answered.comes(+k: Nat, +bs: M.Bs(), +cs: M.Bs(), +hk: Vm.Has.hook(cs), +u: Nt.Fn, +g: Nt.Fn, +n: Nat, +c: Fl.Code, +c2: Fl.Code, +hs: Nc.Holes(), +i: Q.In([0n], hs), z: H.Cutting(bs, u, g, n, c, c2, Cu.End.value{}), +vs: Fl.Val, +x: Fl.Val, +y: Fl.Val, +js: M.Fs(), +ks: M.Fs(),
  +b: Nc.Beside, +q: Cc.Free(b), o: Nc.Beside.comes(k, bs, hs, b, Fl.Frame{u, vs}, x), w: Vm.Right(bs, Fl.Step.ret(bs, x, Con{Fl.Frame{u, vs}, ks})), p: Vm.Promise(a0 => b0 => Ro.Level.is_like(a0, b0), bs, b, y)) -> Answered(bs, cs, c2, u, vs, x, y, js, ks):
  (+d, +t) = z
  (+r, o1) = o
  (+e, o2) = o1
  (l, m) = o2
  answered.real(bs, cs, hk, u, g, n, c, c2, vs, x, y, js, ks, b, q, r, like.data(b, r, l), d, real.to(bs, b, Fl.Step.ret(bs, x, Con{Fl.Frame{u, vs}, ks}), r, ks, Vm.real.of(bs, b, r, Fl.Frame{u, vs}, x, ks, m)),
    H.frame.found(k, bs, cs, u, g, n, c, vs, hs, x, c2, Cu.End.value{}, r, js, i, d, t, e), w, p)

def answered.or(+k: Nat, +bs: M.Bs(), +cs: M.Bs(), +hk: Vm.Has.hook(cs), +u: Nt.Fn, +g: Nt.Fn, +n: Nat, +c: Fl.Code, +c2: Fl.Code, +hs: Nc.Holes(), +i: Q.In([0n], hs), z: H.Cutting(bs, u, g, n, c, c2, Cu.End.value{}), +vs: Fl.Val, +x: Fl.Val, +y: Fl.Val, +js: M.Fs(), +ks: M.Fs(),
  +b: Nc.Beside, +q: Cc.Free(b), o: Either<Nc.Frame.is_wrong(bs, [0n], Fl.Frame{u, vs}, x), Nc.Beside.comes(k, bs, hs, b, Fl.Frame{u, vs}, x)>, w: Vm.Right(bs, Fl.Step.ret(bs, x, Con{Fl.Frame{u, vs}, ks})), p: Vm.Promise(a0 => b0 => Ro.Level.is_like(a0, b0), bs, b, y)) ->
  Answered(bs, cs, c2, u, vs, x, y, js, ks):
  match o:
    case Inl{e}:
      Vm.wrong.not(Answered(bs, cs, c2, u, vs, x, y, js, ks), bs, [0n], u, vs, x, ks, w, e)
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
  w: Vm.Right(bs, Fl.Step.ret(bs, x, Con{Fl.Frame{u, vs}, ks})), h: Known(k, bs, u, vs, t, x, y)) -> Answered(bs, cs, c2, u, vs, x, y, js, ks):
  (+b, h1) = h
  (+e, h2) = h1
  (o, p) = h2
  answered.or(1n+k, bs, cs, hk, u, g, n, c, c2, Pa.Offer.gaps(t), i, z, vs, x, y, js, ks, b, free.of(k, bs, t, b, e), o, w, p)

# A frame that gets stuck
# -----------------------

def in.zero(+hs: Nc.Holes(), h: {Ro.Holes.are_in([0n], hs) == True{} : Bool}) -> Q.In([0n], hs):
  +e = {K.and.l(Nc.Holes.has(hs, 0n), True{}, h) : {Nc.Holes.has(hs, 0n) == True{} : Bool}}
  %Equal.sym(Bool, Nc.Holes.has(hs, 0n), True{}, e) : A.T(Bool.or(_, _) && True{})
  {==}

def hole.at(i: Nat, +hs: Nc.Holes(), +x: Fl.Val, +vs: Fl.Val, +e: {Nc.Holes.has(hs, 0n) == True{} : Bool}, h: {Nc.Holes.has(hs, i) == False{} : Bool}) -> {Fl.Val.at(Fl.Val.con{Fl.Val.opq{}, vs}, i) == Fl.Val.at(Fl.Val.con{x, vs}, i) : Maybe<&2, Fl.Val>}:
  match i:
    case 0n:
      K.ft({Fl.Val.at(Fl.Val.con{Fl.Val.opq{}, vs}, 0n) == Fl.Val.at(Fl.Val.con{x, vs}, 0n) : Maybe<&2, Fl.Val>}, Equal.trans(Bool, True{}, Nc.Holes.has(hs, 0n), False{}, Equal.sym(Bool, Nc.Holes.has(hs, 0n), True{}, e), h))
    case 1n+_:
      {==}

def hole.same(+hs: Nc.Holes(), +x: Fl.Val, +vs: Fl.Val, +e: {Nc.Holes.has(hs, 0n) == True{} : Bool}) -> A.Same(hs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{x, vs}):
  A.same.of(hs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{x, vs}, ({==}, +i => h => hole.at(i, hs, x, vs, e, h)))

def Halts(+bs: M.Bs(), +cs: M.Bs(), +s: Fl.Step, +t: Fl.Step) -> Data:
  Gc.And(Vm.Goes(cs, t, Fl.Step.stuck{}), Vm.Goes(bs, s, Fl.Step.stuck{}))

def stays.same(+k: Nat, +bs: M.Bs(), +cs: M.Bs(), +c: Fl.Code, +c2: Fl.Code, +hs: Nc.Holes(), +v: Fl.Val, +js: M.Fs(), +ks: M.Fs(), +i: Q.In([0n], hs), t: {Cu.Code.cut(c, Fl.Val.length(v), [0n], Cu.End.value{}) == Some{c2} : Cs.MC()},
  z: A.T(Of.is.cut(c, Fl.Val.length(v), hs, Cu.End.value{})), h: Sk.Same(k, bs, hs, c, v, ks), w: Vm.Right(bs, Wa.St(c, v, ks))) -> Halts(bs, cs, Wa.St(c, v, ks), Wa.St(c2, v, js)):
  match h:
    case Inl{e}:
      Empty.absurd(Halts(bs, cs, Wa.St(c, v, ks), Wa.St(c2, v, js)), Vm.right.at(bs, Wa.St(c, v, ks), e, w))
    case Inr{+g}:
      (Cs.stuck(k, bs, cs, c, [0n], hs, v, c2, Cu.End.value{}, ks, js, i, t, z, g), Sk.ends(k, bs, Wa.St(c, v, ks), hs, g))

def stays.start(ok: Bool, +k: Nat, +bs: M.Bs(), +cs: M.Bs(), +n: Nat, +c: Fl.Code, +c2: Fl.Code, +hs: Nc.Holes(), +vs: Fl.Val, +x: Fl.Val, +js: M.Fs(), +ks: M.Fs(), +i: Q.In([0n], hs), +e: {Nc.Holes.has(hs, 0n) == True{} : Bool}, +q: {Nat.is_eq(n, 1n+Fl.Val.length(vs)) == ok : Bool},
  t: {Cu.Code.cut(c, n, [0n], Cu.End.value{}) == Some{c2} : Cs.MC()}, z: A.T(Of.is.cut(c, 1n+Fl.Val.length(vs), hs, Cu.End.value{})), h: Sk.Sticks(k, bs, Fl.Step.start(ok, c, Fl.Val.con{Fl.Val.opq{}, vs}, Nil{}), hs), w: Vm.Right(bs, Fl.Step.start(ok, c, Fl.Val.con{x, vs}, ks))) ->
  Halts(bs, cs, Fl.Step.start(ok, c, Fl.Val.con{x, vs}, ks), Wa.St(c2, Fl.Val.con{x, vs}, js)):
  match ok:
    case True{}:
      +l = {K.eq.nat(n, 1n+Fl.Val.length(vs), q) : {n == 1n+Fl.Val.length(vs) : Nat}}
      stays.same(k, bs, cs, c, c2, hs, Fl.Val.con{x, vs}, js, ks, i, (%l : {Cu.Code.cut(c, _, [0n], Cu.End.value{}) == Some{c2} : Cs.MC()}; t), z,
        Sk.same(k, bs, c, hs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{x, vs}, Nil{}, ks, hole.same(hs, x, vs, e), h), w)
    case False{}:
      Sk.not.sticks(Halts(bs, cs, Fl.Step.wrong{}, Wa.St(c2, Fl.Val.con{x, vs}, js)), Ro.Step.sticks(k, bs, Fl.Step.wrong{}, hs), Ro.Step.sticks(k, bs, Fl.Step.wrong{}, hs), {==}, Sk.sticks.wrong(k, bs, hs), h)

def stays(+k: Nat, +bs: M.Bs(), +cs: M.Bs(), +u: Nt.Fn, +g: Nt.Fn, +n: Nat, +c: Fl.Code, +c2: Fl.Code, +hs: Nc.Holes(), +vs: Fl.Val, +x: Fl.Val, +js: M.Fs(), +ks: M.Fs(), +e: {Ro.Holes.are_in([0n], hs) == True{} : Bool}, z: H.Cutting(bs, u, g, n, c, c2, Cu.End.value{}), y: A.T(St.Block.is_cut(Fl.Block.find(bs, u), 1n+Fl.Val.length(vs), hs)),
  h: Sk.Sticks(k, bs, Fl.Step.ret(bs, Fl.Val.opq{}, [Fl.Frame{u, vs}]), hs), w: Vm.Right(bs, Fl.Step.ret(bs, x, Con{Fl.Frame{u, vs}, ks}))) -> Stays(bs, cs, c2, u, vs, x, js, ks):
  (+d, t) = z
  %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(bs, u), Some{Fl.Block{g, Fl.Way.frame{}, n, c}}, d) : Halts(bs, cs, Fl.Step.enter(_, Fl.Way.frame{}, Fl.Val.con{x, vs}, ks), Wa.St(c2, Fl.Val.con{x, vs}, js))
  stays.start(Nat.is_eq(n, 1n+Fl.Val.length(vs)), k, bs, cs, n, c, c2, hs, vs, x, js, ks, in.zero(hs, e), K.and.l(Nc.Holes.has(hs, 0n), True{}, e), {==}, t, (%d : A.T(St.Block.is_cut(_, 1n+Fl.Val.length(vs), hs)); y),
    (%d : Sk.Sticks(k, bs, Fl.Step.enter(_, Fl.Way.frame{}, Fl.Val.con{Fl.Val.opq{}, vs}, Nil{}), hs); h), (%d : Vm.Right(bs, Fl.Step.enter(_, Fl.Way.frame{}, Fl.Val.con{x, vs}, ks)); w))

# The program is never wrong
# --------------------------

def turns.wrong(us: Tf.Bs(), +n: Nat, +bs: M.Bs()) -> {Fs.Flow.turns(us, Fs.Turn.wrong{}, n, bs) == Nt.End.wrong{} : Nt.End}:
  match us:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def pre.wrong(asked: Tf.Bs()) -> {Tf.Pre(asked, Nt.End.wrong{}) == Nt.End.wrong{} : Nt.End}:
  match asked:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      %Equal.sym(Nt.End, Tf.Pre(rest, Nt.End.wrong{}), Nt.End.wrong{}, pre.wrong(rest)) : {Nt.End.after(a, _) == Nt.End.wrong{} : Nt.End}
      {==}

def wrong.turn(+n0: Nat, +t: Nat, +m: Nat, +n: Nat, +bs: M.Bs(), +i: Tg.Bytes(), +rs: Tf.Bs(), +us: Tf.Bs(), +asked: Tf.Bs(), +k: Maybe<&2, Fl.Val>, +j: Tg.Bytes(), +s: Fl.Step, h: St.Turns.at(t, n0, bs, None{}, i, rs, us, asked, k, j),
  +e: {Fl.State.run(m, bs, Fl.Step.next{Fs.Turn.start(k, j)}) == s : Fl.Step}, +w: {Fl.State.run(n, bs, s) == Fl.Step.wrong{} : Fl.Step}) -> {Fs.Flow.run.of(Nat.add(n0, Nat.add(m, n)), bs, i, rs) == Nt.End.wrong{} : Nt.End}:
  +M = Nat.add(m, n)
  +g = {Equal.trans(Fl.Step, Fl.State.run(M, bs, Fl.Step.next{Fs.Turn.start(k, j)}), Fl.State.run(n, bs, Fl.State.run(m, bs, Fl.Step.next{Fs.Turn.start(k, j)})), Fl.Step.wrong{}, Rf.run.add(m, n, bs, Fl.Step.next{Fs.Turn.start(k, j)}),
    (%Equal.sym(Fl.Step, Fl.State.run(m, bs, Fl.Step.next{Fs.Turn.start(k, j)}), s, e) : {Fl.State.run(n, bs, _) == Fl.Step.wrong{} : Fl.Step}; w)) : {Fl.State.run(M, bs, Fl.Step.next{Fs.Turn.start(k, j)}) == Fl.Step.wrong{} : Fl.Step}}
  Equal.trans(Nt.End, Fs.Flow.run.of(Nat.add(n0, M), bs, i, rs), Tf.Pre(asked, Fs.Flow.turns(us, Fs.Turn.wrong{}, Nat.add(n0, M), bs)), Nt.End.wrong{},
    Tf.ends(t, n0, M, bs, i, rs, us, asked, k, j, Fs.Turn.wrong{}, {==}, h, Equal.cong(Fl.Step, Fs.Turn, x => Fs.Step.turn(x), Fl.State.run(M, bs, Fl.Step.next{Fs.Turn.start(k, j)}), Fl.Step.wrong{}, g)),
    (%Equal.sym(Nt.End, Fs.Flow.turns(us, Fs.Turn.wrong{}, Nat.add(n0, M), bs), Nt.End.wrong{}, turns.wrong(us, Nat.add(n0, M), bs)) : {Tf.Pre(asked, _) == Nt.End.wrong{} : Nt.End}; pre.wrong(asked)))

def right.then(+q: Fs.Prog, +i: Tg.Bytes(), +rs: Tf.Bs(), safe: Fs.Safe(q, i, rs), +n: Nat, h: {Fs.Flow.run(n, q, i, rs) == Nt.End.wrong{} : Nt.End}) -> Empty:
  safe(n)(h)

def Run.safe(r: Ro.Run) -> Type:
  match r:
    case Ro.Run{q, _, i, rs}:
      Fs.Safe(q, i, rs)

def Run.right(r: Ro.Run, +s: Fl.Step) -> Type:
  match r:
    case Ro.Run{q, _, _, _}:
      Vm.Right(Fs.Prog.blocks(q), s)

# FACT: a run that is never wrong is never wrong from any of its places on
def right.of(r: Ro.Run, p: St.Place, +s: Fl.Step, at: St.Run.at(r, p, s), safe: Run.safe(r)) -> Run.right(r, s):
  match r p:
    case Ro.Run{+q, +w, +i, +rs} St.Place{+t, +m, +k, +j, +us, +asked}:
      (+n0, h1) = at
      (+h, h2) = h1
      (+e, _) = h2
      +n => +x => right.then(q, i, rs, safe, Nat.add(n0, Nat.add(m, n)), wrong.turn(n0, t, m, n, Fs.Prog.blocks(q), i, rs, us, asked, k, j, s, h, e, x))

# Main.runs says where the source program is by the call that gives x to its frames. This is that step
def give.at(+bs: M.Bs(), +u: Nt.Fn, +vs: Fl.Val, +x: Fl.Val, +ks: M.Fs()) -> {Ss.Call.step(bs, Ss.Give.call(x, Con{Fl.Frame{u, vs}, ks})) == Fl.Step.ret(bs, x, Con{Fl.Frame{u, vs}, ks}) : Fl.Step}:
  {==}

# The law
# -------

def is.needed(+q: Fs.Prog, +w: Tg.Bytes(), +i: Tg.Bytes(), +rs: Tf.Bs(), r: Runs(q, i, rs), +path: Pa.Path, +k: Nat, +u: Nt.Fn, +vs: Fl.Val, +b0: Nc.Beside, +t: Pa.Offer, +o: Pa.Offer, +x: Fl.Val, +y: Fl.Val,
  +pl: {Pa.Path.fork(Fs.Prog.blocks(q), path, i, rs) == Some{Pa.Place{Fl.Frame{u, vs}, [0n]}} : Maybe<&2, Pa.Place>}, +fo: {Pa.Place.beside(k, Fs.Prog.blocks(q), Pa.Place{Fl.Frame{u, vs}, [0n]}) == Some{b0} : MB()},
  +of: {Pa.Place.offer(k, Fs.Prog.blocks(q), Pa.Place{Fl.Frame{u, vs}, [0n]}) == Some{t} : Maybe<&2, Pa.Offer>}, l: Ro.Offer.is_like(o, t), g: Ro.Offer.gives(Ro.Run{q, w, i, rs}, o, y),
  +cs: M.Bs(), +hk: Vm.Has.hook(cs), +g2: Nt.Fn, +n: Nat, +c: Fl.Code, +c2: Fl.Code, z: H.Cutting(Fs.Prog.blocks(q), u, g2, n, c, c2, Cu.End.value{}), +js: M.Fs(), +ks: M.Fs(), right: Vm.Right(Fs.Prog.blocks(q), Fl.Step.ret(Fs.Prog.blocks(q), x, Con{Fl.Frame{u, vs}, ks}))) ->
  Answered(Fs.Prog.blocks(q), cs, c2, u, vs, x, y, js, ks):
  +bs = Fs.Prog.blocks(q)
  answered.known(k, bs, cs, hk, u, g2, n, c, c2, z, vs, t, gaps.if(Pa.Place.beside(k, bs, Pa.Place{Fl.Frame{u, vs}, [0n]}), k, bs, u, vs, t, of), x, y, js, ks, right,
    known.of(k, bs, b0, u, vs, t, x, y, Pa.an_offer_is_enough(bs, path, i, rs, k, u, vs, [0n], b0, t, pl, fo, of), promised(q, w, i, rs, r, path, k, u, vs, t, o, y, pl, of, l, g)))

def level.like(+x: Fl.Val, +y: Fl.Val, h: St.Level.same(x, y)) -> Ro.Level.is_like(x, y):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{e}:
      Inr{e}

def levels.like(sent: Fl.Val, real: Fl.Val, h: St.Levels.same(sent, real)) -> Ro.Levels.are_like(sent, real):
  match sent real:
    case Fl.Val.con{+x, +xs} Fl.Val.con{+y, +ys}:
      (a, b) = h
      (level.like(x, y, a), levels.like(xs, ys, b))
    case Fl.Val.nil{} Fl.Val.nil{}:
      h
    case Fl.Val.con{+a0, +a1} Fl.Val.nil{}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.con{a0, a1}, Fl.Val.nil{}), h)
    case Fl.Val.con{+a0, +a1} Fl.Val.lab{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.con{a0, a1}, Fl.Val.lab{b0}), h)
    case Fl.Val.con{+a0, +a1} Fl.Val.rfl{}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.con{a0, a1}, Fl.Val.rfl{}), h)
    case Fl.Val.con{+a0, +a1} Fl.Val.opq{}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.con{a0, a1}, Fl.Val.opq{}), h)
    case Fl.Val.con{+a0, +a1} Fl.Val.tup{+b0, +b1, +b2}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.con{a0, a1}, Fl.Val.tup{b0, b1, b2}), h)
    case Fl.Val.con{+a0, +a1} Fl.Val.ctor{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.con{a0, a1}, Fl.Val.ctor{b0, b1}), h)
    case Fl.Val.con{+a0, +a1} Fl.Val.nat{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.con{a0, a1}, Fl.Val.nat{b0}), h)
    case Fl.Val.con{+a0, +a1} Fl.Val.u32{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.con{a0, a1}, Fl.Val.u32{b0}), h)
    case Fl.Val.con{+a0, +a1} Fl.Val.word{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.con{a0, a1}, Fl.Val.word{b0, b1}), h)
    case Fl.Val.con{+a0, +a1} Fl.Val.odd{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.con{a0, a1}, Fl.Val.odd{b0}), h)
    case Fl.Val.con{+a0, +a1} Fl.Val.fun{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.con{a0, a1}, Fl.Val.fun{b0, b1}), h)
    case Fl.Val.con{+a0, +a1} Fl.Val.exp{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.con{a0, a1}, Fl.Val.exp{b0, b1}), h)
    case Fl.Val.nil{} Fl.Val.con{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.nil{}, Fl.Val.con{b0, b1}), h)
    case Fl.Val.nil{} Fl.Val.lab{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.nil{}, Fl.Val.lab{b0}), h)
    case Fl.Val.nil{} Fl.Val.rfl{}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.nil{}, Fl.Val.rfl{}), h)
    case Fl.Val.nil{} Fl.Val.opq{}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.nil{}, Fl.Val.opq{}), h)
    case Fl.Val.nil{} Fl.Val.tup{+b0, +b1, +b2}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.nil{}, Fl.Val.tup{b0, b1, b2}), h)
    case Fl.Val.nil{} Fl.Val.ctor{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.nil{}, Fl.Val.ctor{b0, b1}), h)
    case Fl.Val.nil{} Fl.Val.nat{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.nil{}, Fl.Val.nat{b0}), h)
    case Fl.Val.nil{} Fl.Val.u32{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.nil{}, Fl.Val.u32{b0}), h)
    case Fl.Val.nil{} Fl.Val.word{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.nil{}, Fl.Val.word{b0, b1}), h)
    case Fl.Val.nil{} Fl.Val.odd{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.nil{}, Fl.Val.odd{b0}), h)
    case Fl.Val.nil{} Fl.Val.fun{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.nil{}, Fl.Val.fun{b0, b1}), h)
    case Fl.Val.nil{} Fl.Val.exp{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.nil{}, Fl.Val.exp{b0, b1}), h)
    case Fl.Val.lab{+a0} Fl.Val.con{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.lab{a0}, Fl.Val.con{b0, b1}), h)
    case Fl.Val.lab{+a0} Fl.Val.nil{}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.lab{a0}, Fl.Val.nil{}), h)
    case Fl.Val.lab{+a0} Fl.Val.lab{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.lab{a0}, Fl.Val.lab{b0}), h)
    case Fl.Val.lab{+a0} Fl.Val.rfl{}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.lab{a0}, Fl.Val.rfl{}), h)
    case Fl.Val.lab{+a0} Fl.Val.opq{}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.lab{a0}, Fl.Val.opq{}), h)
    case Fl.Val.lab{+a0} Fl.Val.tup{+b0, +b1, +b2}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.lab{a0}, Fl.Val.tup{b0, b1, b2}), h)
    case Fl.Val.lab{+a0} Fl.Val.ctor{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.lab{a0}, Fl.Val.ctor{b0, b1}), h)
    case Fl.Val.lab{+a0} Fl.Val.nat{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.lab{a0}, Fl.Val.nat{b0}), h)
    case Fl.Val.lab{+a0} Fl.Val.u32{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.lab{a0}, Fl.Val.u32{b0}), h)
    case Fl.Val.lab{+a0} Fl.Val.word{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.lab{a0}, Fl.Val.word{b0, b1}), h)
    case Fl.Val.lab{+a0} Fl.Val.odd{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.lab{a0}, Fl.Val.odd{b0}), h)
    case Fl.Val.lab{+a0} Fl.Val.fun{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.lab{a0}, Fl.Val.fun{b0, b1}), h)
    case Fl.Val.lab{+a0} Fl.Val.exp{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.lab{a0}, Fl.Val.exp{b0, b1}), h)
    case Fl.Val.rfl{} Fl.Val.con{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.rfl{}, Fl.Val.con{b0, b1}), h)
    case Fl.Val.rfl{} Fl.Val.nil{}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.rfl{}, Fl.Val.nil{}), h)
    case Fl.Val.rfl{} Fl.Val.lab{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.rfl{}, Fl.Val.lab{b0}), h)
    case Fl.Val.rfl{} Fl.Val.rfl{}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.rfl{}, Fl.Val.rfl{}), h)
    case Fl.Val.rfl{} Fl.Val.opq{}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.rfl{}, Fl.Val.opq{}), h)
    case Fl.Val.rfl{} Fl.Val.tup{+b0, +b1, +b2}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.rfl{}, Fl.Val.tup{b0, b1, b2}), h)
    case Fl.Val.rfl{} Fl.Val.ctor{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.rfl{}, Fl.Val.ctor{b0, b1}), h)
    case Fl.Val.rfl{} Fl.Val.nat{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.rfl{}, Fl.Val.nat{b0}), h)
    case Fl.Val.rfl{} Fl.Val.u32{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.rfl{}, Fl.Val.u32{b0}), h)
    case Fl.Val.rfl{} Fl.Val.word{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.rfl{}, Fl.Val.word{b0, b1}), h)
    case Fl.Val.rfl{} Fl.Val.odd{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.rfl{}, Fl.Val.odd{b0}), h)
    case Fl.Val.rfl{} Fl.Val.fun{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.rfl{}, Fl.Val.fun{b0, b1}), h)
    case Fl.Val.rfl{} Fl.Val.exp{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.rfl{}, Fl.Val.exp{b0, b1}), h)
    case Fl.Val.opq{} Fl.Val.con{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.opq{}, Fl.Val.con{b0, b1}), h)
    case Fl.Val.opq{} Fl.Val.nil{}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.opq{}, Fl.Val.nil{}), h)
    case Fl.Val.opq{} Fl.Val.lab{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.opq{}, Fl.Val.lab{b0}), h)
    case Fl.Val.opq{} Fl.Val.rfl{}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.opq{}, Fl.Val.rfl{}), h)
    case Fl.Val.opq{} Fl.Val.opq{}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.opq{}, Fl.Val.opq{}), h)
    case Fl.Val.opq{} Fl.Val.tup{+b0, +b1, +b2}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.opq{}, Fl.Val.tup{b0, b1, b2}), h)
    case Fl.Val.opq{} Fl.Val.ctor{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.opq{}, Fl.Val.ctor{b0, b1}), h)
    case Fl.Val.opq{} Fl.Val.nat{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.opq{}, Fl.Val.nat{b0}), h)
    case Fl.Val.opq{} Fl.Val.u32{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.opq{}, Fl.Val.u32{b0}), h)
    case Fl.Val.opq{} Fl.Val.word{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.opq{}, Fl.Val.word{b0, b1}), h)
    case Fl.Val.opq{} Fl.Val.odd{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.opq{}, Fl.Val.odd{b0}), h)
    case Fl.Val.opq{} Fl.Val.fun{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.opq{}, Fl.Val.fun{b0, b1}), h)
    case Fl.Val.opq{} Fl.Val.exp{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.opq{}, Fl.Val.exp{b0, b1}), h)
    case Fl.Val.tup{+a0, +a1, +a2} Fl.Val.con{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.tup{a0, a1, a2}, Fl.Val.con{b0, b1}), h)
    case Fl.Val.tup{+a0, +a1, +a2} Fl.Val.nil{}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.tup{a0, a1, a2}, Fl.Val.nil{}), h)
    case Fl.Val.tup{+a0, +a1, +a2} Fl.Val.lab{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.tup{a0, a1, a2}, Fl.Val.lab{b0}), h)
    case Fl.Val.tup{+a0, +a1, +a2} Fl.Val.rfl{}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.tup{a0, a1, a2}, Fl.Val.rfl{}), h)
    case Fl.Val.tup{+a0, +a1, +a2} Fl.Val.opq{}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.tup{a0, a1, a2}, Fl.Val.opq{}), h)
    case Fl.Val.tup{+a0, +a1, +a2} Fl.Val.tup{+b0, +b1, +b2}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.tup{a0, a1, a2}, Fl.Val.tup{b0, b1, b2}), h)
    case Fl.Val.tup{+a0, +a1, +a2} Fl.Val.ctor{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.tup{a0, a1, a2}, Fl.Val.ctor{b0, b1}), h)
    case Fl.Val.tup{+a0, +a1, +a2} Fl.Val.nat{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.tup{a0, a1, a2}, Fl.Val.nat{b0}), h)
    case Fl.Val.tup{+a0, +a1, +a2} Fl.Val.u32{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.tup{a0, a1, a2}, Fl.Val.u32{b0}), h)
    case Fl.Val.tup{+a0, +a1, +a2} Fl.Val.word{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.tup{a0, a1, a2}, Fl.Val.word{b0, b1}), h)
    case Fl.Val.tup{+a0, +a1, +a2} Fl.Val.odd{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.tup{a0, a1, a2}, Fl.Val.odd{b0}), h)
    case Fl.Val.tup{+a0, +a1, +a2} Fl.Val.fun{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.tup{a0, a1, a2}, Fl.Val.fun{b0, b1}), h)
    case Fl.Val.tup{+a0, +a1, +a2} Fl.Val.exp{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.tup{a0, a1, a2}, Fl.Val.exp{b0, b1}), h)
    case Fl.Val.ctor{+a0, +a1} Fl.Val.con{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.ctor{a0, a1}, Fl.Val.con{b0, b1}), h)
    case Fl.Val.ctor{+a0, +a1} Fl.Val.nil{}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.ctor{a0, a1}, Fl.Val.nil{}), h)
    case Fl.Val.ctor{+a0, +a1} Fl.Val.lab{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.ctor{a0, a1}, Fl.Val.lab{b0}), h)
    case Fl.Val.ctor{+a0, +a1} Fl.Val.rfl{}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.ctor{a0, a1}, Fl.Val.rfl{}), h)
    case Fl.Val.ctor{+a0, +a1} Fl.Val.opq{}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.ctor{a0, a1}, Fl.Val.opq{}), h)
    case Fl.Val.ctor{+a0, +a1} Fl.Val.tup{+b0, +b1, +b2}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.ctor{a0, a1}, Fl.Val.tup{b0, b1, b2}), h)
    case Fl.Val.ctor{+a0, +a1} Fl.Val.ctor{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.ctor{a0, a1}, Fl.Val.ctor{b0, b1}), h)
    case Fl.Val.ctor{+a0, +a1} Fl.Val.nat{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.ctor{a0, a1}, Fl.Val.nat{b0}), h)
    case Fl.Val.ctor{+a0, +a1} Fl.Val.u32{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.ctor{a0, a1}, Fl.Val.u32{b0}), h)
    case Fl.Val.ctor{+a0, +a1} Fl.Val.word{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.ctor{a0, a1}, Fl.Val.word{b0, b1}), h)
    case Fl.Val.ctor{+a0, +a1} Fl.Val.odd{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.ctor{a0, a1}, Fl.Val.odd{b0}), h)
    case Fl.Val.ctor{+a0, +a1} Fl.Val.fun{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.ctor{a0, a1}, Fl.Val.fun{b0, b1}), h)
    case Fl.Val.ctor{+a0, +a1} Fl.Val.exp{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.ctor{a0, a1}, Fl.Val.exp{b0, b1}), h)
    case Fl.Val.nat{+a0} Fl.Val.con{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.nat{a0}, Fl.Val.con{b0, b1}), h)
    case Fl.Val.nat{+a0} Fl.Val.nil{}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.nat{a0}, Fl.Val.nil{}), h)
    case Fl.Val.nat{+a0} Fl.Val.lab{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.nat{a0}, Fl.Val.lab{b0}), h)
    case Fl.Val.nat{+a0} Fl.Val.rfl{}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.nat{a0}, Fl.Val.rfl{}), h)
    case Fl.Val.nat{+a0} Fl.Val.opq{}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.nat{a0}, Fl.Val.opq{}), h)
    case Fl.Val.nat{+a0} Fl.Val.tup{+b0, +b1, +b2}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.nat{a0}, Fl.Val.tup{b0, b1, b2}), h)
    case Fl.Val.nat{+a0} Fl.Val.ctor{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.nat{a0}, Fl.Val.ctor{b0, b1}), h)
    case Fl.Val.nat{+a0} Fl.Val.nat{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.nat{a0}, Fl.Val.nat{b0}), h)
    case Fl.Val.nat{+a0} Fl.Val.u32{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.nat{a0}, Fl.Val.u32{b0}), h)
    case Fl.Val.nat{+a0} Fl.Val.word{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.nat{a0}, Fl.Val.word{b0, b1}), h)
    case Fl.Val.nat{+a0} Fl.Val.odd{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.nat{a0}, Fl.Val.odd{b0}), h)
    case Fl.Val.nat{+a0} Fl.Val.fun{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.nat{a0}, Fl.Val.fun{b0, b1}), h)
    case Fl.Val.nat{+a0} Fl.Val.exp{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.nat{a0}, Fl.Val.exp{b0, b1}), h)
    case Fl.Val.u32{+a0} Fl.Val.con{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.u32{a0}, Fl.Val.con{b0, b1}), h)
    case Fl.Val.u32{+a0} Fl.Val.nil{}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.u32{a0}, Fl.Val.nil{}), h)
    case Fl.Val.u32{+a0} Fl.Val.lab{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.u32{a0}, Fl.Val.lab{b0}), h)
    case Fl.Val.u32{+a0} Fl.Val.rfl{}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.u32{a0}, Fl.Val.rfl{}), h)
    case Fl.Val.u32{+a0} Fl.Val.opq{}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.u32{a0}, Fl.Val.opq{}), h)
    case Fl.Val.u32{+a0} Fl.Val.tup{+b0, +b1, +b2}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.u32{a0}, Fl.Val.tup{b0, b1, b2}), h)
    case Fl.Val.u32{+a0} Fl.Val.ctor{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.u32{a0}, Fl.Val.ctor{b0, b1}), h)
    case Fl.Val.u32{+a0} Fl.Val.nat{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.u32{a0}, Fl.Val.nat{b0}), h)
    case Fl.Val.u32{+a0} Fl.Val.u32{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.u32{a0}, Fl.Val.u32{b0}), h)
    case Fl.Val.u32{+a0} Fl.Val.word{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.u32{a0}, Fl.Val.word{b0, b1}), h)
    case Fl.Val.u32{+a0} Fl.Val.odd{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.u32{a0}, Fl.Val.odd{b0}), h)
    case Fl.Val.u32{+a0} Fl.Val.fun{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.u32{a0}, Fl.Val.fun{b0, b1}), h)
    case Fl.Val.u32{+a0} Fl.Val.exp{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.u32{a0}, Fl.Val.exp{b0, b1}), h)
    case Fl.Val.word{+a0, +a1} Fl.Val.con{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.word{a0, a1}, Fl.Val.con{b0, b1}), h)
    case Fl.Val.word{+a0, +a1} Fl.Val.nil{}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.word{a0, a1}, Fl.Val.nil{}), h)
    case Fl.Val.word{+a0, +a1} Fl.Val.lab{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.word{a0, a1}, Fl.Val.lab{b0}), h)
    case Fl.Val.word{+a0, +a1} Fl.Val.rfl{}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.word{a0, a1}, Fl.Val.rfl{}), h)
    case Fl.Val.word{+a0, +a1} Fl.Val.opq{}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.word{a0, a1}, Fl.Val.opq{}), h)
    case Fl.Val.word{+a0, +a1} Fl.Val.tup{+b0, +b1, +b2}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.word{a0, a1}, Fl.Val.tup{b0, b1, b2}), h)
    case Fl.Val.word{+a0, +a1} Fl.Val.ctor{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.word{a0, a1}, Fl.Val.ctor{b0, b1}), h)
    case Fl.Val.word{+a0, +a1} Fl.Val.nat{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.word{a0, a1}, Fl.Val.nat{b0}), h)
    case Fl.Val.word{+a0, +a1} Fl.Val.u32{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.word{a0, a1}, Fl.Val.u32{b0}), h)
    case Fl.Val.word{+a0, +a1} Fl.Val.word{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.word{a0, a1}, Fl.Val.word{b0, b1}), h)
    case Fl.Val.word{+a0, +a1} Fl.Val.odd{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.word{a0, a1}, Fl.Val.odd{b0}), h)
    case Fl.Val.word{+a0, +a1} Fl.Val.fun{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.word{a0, a1}, Fl.Val.fun{b0, b1}), h)
    case Fl.Val.word{+a0, +a1} Fl.Val.exp{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.word{a0, a1}, Fl.Val.exp{b0, b1}), h)
    case Fl.Val.odd{+a0} Fl.Val.con{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.odd{a0}, Fl.Val.con{b0, b1}), h)
    case Fl.Val.odd{+a0} Fl.Val.nil{}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.odd{a0}, Fl.Val.nil{}), h)
    case Fl.Val.odd{+a0} Fl.Val.lab{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.odd{a0}, Fl.Val.lab{b0}), h)
    case Fl.Val.odd{+a0} Fl.Val.rfl{}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.odd{a0}, Fl.Val.rfl{}), h)
    case Fl.Val.odd{+a0} Fl.Val.opq{}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.odd{a0}, Fl.Val.opq{}), h)
    case Fl.Val.odd{+a0} Fl.Val.tup{+b0, +b1, +b2}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.odd{a0}, Fl.Val.tup{b0, b1, b2}), h)
    case Fl.Val.odd{+a0} Fl.Val.ctor{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.odd{a0}, Fl.Val.ctor{b0, b1}), h)
    case Fl.Val.odd{+a0} Fl.Val.nat{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.odd{a0}, Fl.Val.nat{b0}), h)
    case Fl.Val.odd{+a0} Fl.Val.u32{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.odd{a0}, Fl.Val.u32{b0}), h)
    case Fl.Val.odd{+a0} Fl.Val.word{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.odd{a0}, Fl.Val.word{b0, b1}), h)
    case Fl.Val.odd{+a0} Fl.Val.odd{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.odd{a0}, Fl.Val.odd{b0}), h)
    case Fl.Val.odd{+a0} Fl.Val.fun{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.odd{a0}, Fl.Val.fun{b0, b1}), h)
    case Fl.Val.odd{+a0} Fl.Val.exp{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.odd{a0}, Fl.Val.exp{b0, b1}), h)
    case Fl.Val.fun{+a0, +a1} Fl.Val.con{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.fun{a0, a1}, Fl.Val.con{b0, b1}), h)
    case Fl.Val.fun{+a0, +a1} Fl.Val.nil{}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.fun{a0, a1}, Fl.Val.nil{}), h)
    case Fl.Val.fun{+a0, +a1} Fl.Val.lab{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.fun{a0, a1}, Fl.Val.lab{b0}), h)
    case Fl.Val.fun{+a0, +a1} Fl.Val.rfl{}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.fun{a0, a1}, Fl.Val.rfl{}), h)
    case Fl.Val.fun{+a0, +a1} Fl.Val.opq{}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.fun{a0, a1}, Fl.Val.opq{}), h)
    case Fl.Val.fun{+a0, +a1} Fl.Val.tup{+b0, +b1, +b2}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.fun{a0, a1}, Fl.Val.tup{b0, b1, b2}), h)
    case Fl.Val.fun{+a0, +a1} Fl.Val.ctor{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.fun{a0, a1}, Fl.Val.ctor{b0, b1}), h)
    case Fl.Val.fun{+a0, +a1} Fl.Val.nat{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.fun{a0, a1}, Fl.Val.nat{b0}), h)
    case Fl.Val.fun{+a0, +a1} Fl.Val.u32{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.fun{a0, a1}, Fl.Val.u32{b0}), h)
    case Fl.Val.fun{+a0, +a1} Fl.Val.word{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.fun{a0, a1}, Fl.Val.word{b0, b1}), h)
    case Fl.Val.fun{+a0, +a1} Fl.Val.odd{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.fun{a0, a1}, Fl.Val.odd{b0}), h)
    case Fl.Val.fun{+a0, +a1} Fl.Val.fun{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.fun{a0, a1}, Fl.Val.fun{b0, b1}), h)
    case Fl.Val.fun{+a0, +a1} Fl.Val.exp{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.fun{a0, a1}, Fl.Val.exp{b0, b1}), h)
    case Fl.Val.exp{+a0, +a1} Fl.Val.con{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.exp{a0, a1}, Fl.Val.con{b0, b1}), h)
    case Fl.Val.exp{+a0, +a1} Fl.Val.nil{}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.exp{a0, a1}, Fl.Val.nil{}), h)
    case Fl.Val.exp{+a0, +a1} Fl.Val.lab{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.exp{a0, a1}, Fl.Val.lab{b0}), h)
    case Fl.Val.exp{+a0, +a1} Fl.Val.rfl{}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.exp{a0, a1}, Fl.Val.rfl{}), h)
    case Fl.Val.exp{+a0, +a1} Fl.Val.opq{}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.exp{a0, a1}, Fl.Val.opq{}), h)
    case Fl.Val.exp{+a0, +a1} Fl.Val.tup{+b0, +b1, +b2}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.exp{a0, a1}, Fl.Val.tup{b0, b1, b2}), h)
    case Fl.Val.exp{+a0, +a1} Fl.Val.ctor{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.exp{a0, a1}, Fl.Val.ctor{b0, b1}), h)
    case Fl.Val.exp{+a0, +a1} Fl.Val.nat{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.exp{a0, a1}, Fl.Val.nat{b0}), h)
    case Fl.Val.exp{+a0, +a1} Fl.Val.u32{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.exp{a0, a1}, Fl.Val.u32{b0}), h)
    case Fl.Val.exp{+a0, +a1} Fl.Val.word{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.exp{a0, a1}, Fl.Val.word{b0, b1}), h)
    case Fl.Val.exp{+a0, +a1} Fl.Val.odd{+b0}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.exp{a0, a1}, Fl.Val.odd{b0}), h)
    case Fl.Val.exp{+a0, +a1} Fl.Val.fun{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.exp{a0, a1}, Fl.Val.fun{b0, b1}), h)
    case Fl.Val.exp{+a0, +a1} Fl.Val.exp{+b0, +b1}:
      Empty.absurd(Ro.Levels.are_like(Fl.Val.exp{a0, a1}, Fl.Val.exp{b0, b1}), h)

def offer.like(sent: Pa.Offer, real: Pa.Offer, h: St.Offer.same(sent, real)) -> Ro.Offer.is_like(sent, real):
  match sent real:
    case Pa.Offer{+f, +vs, +hs} Pa.Offer{+g, +us, +ks}:
      (a, (b, c)) = h
      (a, (b, levels.like(vs, us, c)))

# what the caller knows of the run at the frame: it is well formed and never wrong, and where it is
def Here(+q: Fs.Prog, +w: Tg.Bytes(), +i: Tg.Bytes(), +rs: Tf.Bs(), +p: St.Place, +s: Fl.Step) -> Type:
  Runs(q, i, rs) & Fs.Safe(q, i, rs) & St.Run.at(Ro.Run{q, w, i, rs}, p, s)

def by.offer(+q: Fs.Prog, +w: Tg.Bytes(), +i: Tg.Bytes(), +rs: Tf.Bs(), r: Runs(q, i, rs), +path: Pa.Path, +k: Nat, +u: Nt.Fn, +vs: Fl.Val, +t: Pa.Offer, +o: Pa.Offer, +x: Fl.Val, +y: Fl.Val, b: Has.one(Pa.Place.beside(k, Fs.Prog.blocks(q), Pa.Place{Fl.Frame{u, vs}, [0n]})),
  +pl: {Pa.Path.fork(Fs.Prog.blocks(q), path, i, rs) == Some{Pa.Place{Fl.Frame{u, vs}, [0n]}} : Maybe<&2, Pa.Place>}, +of: {Pa.Place.offer(k, Fs.Prog.blocks(q), Pa.Place{Fl.Frame{u, vs}, [0n]}) == Some{t} : Maybe<&2, Pa.Offer>}, l: Ro.Offer.is_like(o, t), g: Ro.Offer.gives(Ro.Run{q, w, i, rs}, o, y),
  +cs: M.Bs(), +hk: Vm.Has.hook(cs), +g2: Nt.Fn, +n: Nat, +c: Fl.Code, +c2: Fl.Code, z: H.Cutting(Fs.Prog.blocks(q), u, g2, n, c, c2, Cu.End.value{}), +js: M.Fs(), +ks: M.Fs(), right: Vm.Right(Fs.Prog.blocks(q), Fl.Step.ret(Fs.Prog.blocks(q), x, Con{Fl.Frame{u, vs}, ks}))) ->
  Answered(Fs.Prog.blocks(q), cs, c2, u, vs, x, y, js, ks):
  (+b0, fo) = b
  is.needed(q, w, i, rs, r, path, k, u, vs, b0, t, o, x, y, pl, fo, of, l, g, cs, hk, g2, n, c, c2, z, js, ks, right)

def by.place(+q: Fs.Prog, +w: Tg.Bytes(), +i: Tg.Bytes(), +rs: Tf.Bs(), r: Runs(q, i, rs), +path: Pa.Path, +k: Nat, +u: Nt.Fn, +vs: Fl.Val, +g3: Nt.Fn, +us: Fl.Val, +hs: Nc.Holes(), +o: Pa.Offer, +x: Fl.Val, +y: Fl.Val,
  +pl: {Pa.Path.fork(Fs.Prog.blocks(q), path, i, rs) == Some{Pa.Place{Fl.Frame{u, vs}, [0n]}} : Maybe<&2, Pa.Place>}, h: St.Place.has(Fs.Prog.blocks(q), Pa.Place{Fl.Frame{u, vs}, [0n]}, k, Pa.Offer{g3, us, hs}), l: Ro.Offer.is_like(o, Pa.Offer{g3, us, hs}), g: Ro.Offer.gives(Ro.Run{q, w, i, rs}, o, y),
  +cs: M.Bs(), +hk: Vm.Has.hook(cs), +g2: Nt.Fn, +n: Nat, +c: Fl.Code, +c2: Fl.Code, z: H.Cutting(Fs.Prog.blocks(q), u, g2, n, c, c2, Cu.End.value{}), v: A.T(St.Block.is_cut(Fl.Block.find(Fs.Prog.blocks(q), u), 1n+Fl.Val.length(vs), hs)), +js: M.Fs(), +ks: M.Fs(), right: Vm.Right(Fs.Prog.blocks(q), Fl.Step.ret(Fs.Prog.blocks(q), x, Con{Fl.Frame{u, vs}, ks}))) ->
  Follows(Fs.Prog.blocks(q), cs, c2, u, vs, x, y, js, ks):
  match h:
    case Inl{+of}:
      Inr{by.offer(q, w, i, rs, r, path, k, u, vs, Pa.Offer{g3, us, hs}, o, x, y, found.of(Pa.Place.beside(k, Fs.Prog.blocks(q), Pa.Place{Fl.Frame{u, vs}, [0n]}), Pa.Offer.make(k, Fs.Prog.blocks(q), Pa.Place{Fl.Frame{u, vs}, [0n]}), Pa.Offer{g3, us, hs}, Pa.Place.beside(k, Fs.Prog.blocks(q), Pa.Place{Fl.Frame{u, vs}, [0n]}), {==}, of),
        pl, of, l, g, cs, hk, g2, n, c, c2, z, js, ks, right)}
    case Inr{((_, e), (_, s))}:
      Inl{stays(k, Fs.Prog.blocks(q), cs, u, g2, n, c, c2, hs, vs, x, js, ks, e, z, v, s, right)}

# LAW: the offer real waits for the frame of u and vs, and main sent mine for it (Held.fine). y is the answer (Claim.gives). A value x comes to the frame.
# cs: the blocks of main. c2: the cut of the code c of the frame. js, ks: the frames of main and of the source
def the_answer_follows(+q: Fs.Prog, +w: Tg.Bytes(), +i: Tg.Bytes(), +rs: Tf.Bs(), +cuts: List<&2, Cu.Cut>, +u: Nt.Fn, +vs: Fl.Val, +g1: Nt.Fn, +path: Pa.Path, +k: Nat, real: Pa.Offer, +o: Pa.Offer, +tk: Th.Now, +x: Fl.Val, +y: Fl.Val,
  h: St.Held.fine(cuts, Ro.Run{q, w, i, rs}, Fl.Frame{u, vs}, St.Held{g1, path, k, real, Th.Mine{o, tk}}), g: Ro.Offer.gives(Ro.Run{q, w, i, rs}, o, y),
  +cs: M.Bs(), +hk: Vm.Has.hook(cs), +g2: Nt.Fn, +n: Nat, +c: Fl.Code, +c2: Fl.Code, z: H.Cutting(Fs.Prog.blocks(q), u, g2, n, c, c2, Cu.End.value{}), +js: M.Fs(), +ks: M.Fs(),
  +p: St.Place, at: Here(q, w, i, rs, p, Fl.Step.ret(Fs.Prog.blocks(q), x, Con{Fl.Frame{u, vs}, ks}))) -> Follows(Fs.Prog.blocks(q), cs, c2, u, vs, x, y, js, ks):
  match real:
    case Pa.Offer{+g3, +us, +hs}:
      (_, (+pl, (e, (l, v)))) = h
      (r, (safe, a)) = at
      by.place(q, w, i, rs, r, path, k, u, vs, g3, us, hs, o, x, y, pl, e, offer.like(o, Pa.Offer{g3, us, hs}, l), g, cs, hk, g2, n, c, c2, z, v, js, ks, right.of(Ro.Run{q, w, i, rs}, p, Fl.Step.ret(Fs.Prog.blocks(q), x, Con{Fl.Frame{u, vs}, ks}), a, safe))
