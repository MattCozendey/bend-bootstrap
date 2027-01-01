# A helper is never wrong for a real call
# =======================================
#
# Never.law of steps.bend, the end of the proof. The helper runs the cut g of the frame f over the hook.
# FACT needed: u is an offer that a place has, with the call b, and b is not wrong in the source program while some frames wait for it. Then the helper
# is never wrong.
# FACT stuck: u has the values of a frame that gets stuck before its call. Then the helper gets stuck.

import Base
import ../../target.bend as Tg
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/acts.bend as Ac
import ../../../../Compiler/Native/proofs/calls.bend as Cc
import ../../../../Compiler/Native/proofs/walk.bend as Wa
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/join_spec.bend as Js
import ../../../../Compiler/Select/proofs/lanes_fork.bend as Lf
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Program/impl.bend as Pg
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../../../Wasm/tuning.bend as Tune
import ../cut.bend as Cu
import ./cut_found.bend as F
import ./cut_names.bend as Cn
import ./cut_ok.bend as Ck
import ./cut_quiet.bend as Q
import ./cut_real.bend as Cr
import ./helper_ends.bend as He
import ./home_found.bend as Hf
import ./hook_source.bend as Hs
import ./more_run.bend as M
import ./never.bend as Nv
import ./role_fine.bend as Rf
import ./state.bend as Sa
import ./valid_hook.bend as Vh
import ./value_flow.bend as V
import ./value_helper.bend as H
import ./value_joined.bend as Vj
import ./value_show.bend as Sh
import ./helper_answer.bend as Ha
import ./cut_sticks.bend as Cy
import ./stick_same.bend as Sk
import ./stick_term.bend as St
import ../../../Pair/proofs/partner.bend as Pp
import ../../../../Compiler/Native/proofs/terms.bend as Te

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def MB() -> Data:
  Maybe<&2, Nc.Beside>

def Bs() -> Data:
  List<&2, Tg.Bytes()>

# The start
# ---------

# the helper starts its cut
def begins.if(ok: Bool, +cs: M.Bs(), +r: Fl.Code, +us: Fl.Val, +n: Nat, +q: {Nat.is_eq(n, 1n+Fl.Val.length(us)) == ok : Bool}, +l: {n == 1n+Fl.Val.length(us) : Nat}) ->
  V.Eq(Fl.Step.start(ok, r, Fl.Val.con{Ha.Nothing(), us}, [V.Hook()]), H.Hooked(r, us, Ha.Nothing())):
  match ok:
    case True{}:
      {==}
    case False{}:
      K.ft(V.Eq(Fl.Step.wrong{}, H.Hooked(r, us, Ha.Nothing())), Equal.trans(Bool, True{}, Nat.is_eq(n, 1n+Fl.Val.length(us)), False{},
        (%l : {True{} == Nat.is_eq(n, _) : Bool}; Equal.sym(Bool, Nat.is_eq(n, n), True{}, K.eq.refl(n))), q))

def begins(+cs: M.Bs(), +g: Nt.Fn, +us: Fl.Val, +n: Nat, +r: Fl.Code, d: {Fl.Block.find(cs, g) == Some{Fl.Block{g, Fl.Way.fun{False{}}, n, r}} : Maybe<&2, Fl.Block>}, +l: {n == 1n+Fl.Val.length(us) : Nat}) ->
  V.Eq(Ha.Start(cs, g, us), H.Hooked(r, us, Ha.Nothing())):
  %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(cs, g), Some{Fl.Block{g, Fl.Way.fun{False{}}, n, r}}, d) : V.Eq(Fl.Step.app.enter(_, False{}, Fl.Val.con{Ha.Nothing(), us}, [V.Hook()]), H.Hooked(r, us, Ha.Nothing()))
  begins.if(Nat.is_eq(n, 1n+Fl.Val.length(us)), cs, r, us, n, {==}, l)

# The call
# --------

def raw.not(+st: M.Bs(), +ps: List<&2, Fs.Part>, +c: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +q: Ac.Sees(c, hs), +f: Fl.Frame, +fs: Ac.Fs(), s: V.Safe(Js.Raw(Fs.Prog{st, ps}), c, e, f, fs), h: Vj.Wrong(Js.Raw(Fs.Prog{st, ps}), He.At(c, e, V.T()))) -> Empty:
  (+n, w) = h
  V.not.wrong(Empty, Fl.State.run(n, Js.Raw(Fs.Prog{st, ps}), He.At(c, e, V.T())), w, He.t.fine(Js.Raw(Fs.Prog{st, ps}), {==}, c, e, hs, q, f, fs, s, n))

# the run in the helper is wrong with T below the call. Then the call is wrong in the source program
def t.not(~limits: Cfg.Limits, +st: M.Bs(), +ps: List<&2, Fs.Part>, +ok: T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +ms: M.Bs(), +c: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +q: Ac.Sees(c, hs), +f: Fl.Frame, +fs: Ac.Fs(), s: V.Safe(Js.Raw(Fs.Prog{st, ps}), c, e, f, fs), +m: Nat,
  w: V.Eq(Fl.State.run(m, M.More(Js.New(~limits, Fs.Prog{st, ps}), ms), He.At(c, e, V.T())), Fl.Step.wrong{})) -> Empty:
  +p = {Fs.Prog{st, ps} : Fs.Prog}
  +s0 = {He.At(c, e, V.T()) : Fl.Step}
  raw.not(st, ps, c, e, hs, q, f, fs, s,
    He.both.wrong(Js.Raw(p), s0, Vj.new.raw(~limits, p, s0, s0, s0, Fl.Step.wrong{}, {==}, Vj.same.at(~limits, p, ok, s0), He.both.wrong(Js.New(~limits, p), s0, He.less(Js.New(~limits, p), ms, s0, Fl.Step.wrong{}, (m, w))))))

# the call b is never wrong in the helper
def call.fine(~limits: Cfg.Limits, +st: M.Bs(), +ps: List<&2, Fs.Part>, +ok: T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +ms: M.Bs(), +hk: V.Has.hook(M.More(Js.New(~limits, Fs.Prog{st, ps}), ms)), +c: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +q: Ac.Sees(c, hs), +f: Fl.Frame, +fs: Ac.Fs(),
  s: V.Safe(Js.Raw(Fs.Prog{st, ps}), c, e, f, fs), +n: Nat) -> V.Fine(Fl.State.run(n, M.More(Js.New(~limits, Fs.Prog{st, ps}), ms), He.At(c, e, V.Hook()))):
  +cs = {M.More(Js.New(~limits, Fs.Prog{st, ps}), ms) : M.Bs()}
  V.stage.fine(V.Way(cs, n, c, e, hs, q), V.Count(cs, n, c, e, hs, q), n, cs, c, e, V.T(), Nil{}, V.Hook(), Fl.Code.stuck{}, Fl.Val.nil{}, V.hook.ends(cs, hk), V.hook.stops(cs), V.kind.after(cs, n, c, e, hs, q),
    V.kind.at(cs, n, c, e, hs, q, V.Hook(), Nil{}), V.kind.at(cs, n, c, e, hs, q, V.T(), Nil{}), t.not(~limits, st, ps, ok, ms, c, e, hs, q, f, fs, s, V.Count(cs, n, c, e, hs, q)))

# the call b with its values, and r the same call with nothing in the place of the value
def like.fine(~limits: Cfg.Limits, +st: M.Bs(), +ps: List<&2, Fs.Part>, +ok: T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +hk: V.Has.hook(Ha.Flow(~limits, st, ps)), +c2: Fl.Code, +us: Fl.Val, b: Nc.Beside, r: Nc.Beside, +q: Cc.Free(r), l: Wa.Like(b, r),
  w: F.Found(Ha.Flow(~limits, st, ps), c2, Fl.Val.con{Ha.Nothing(), us}, Cu.End.call{}, r, Nil{}, [V.Hook()]), +f: Fl.Frame, +fs: Ac.Fs(), s: Ro.Beside.is_safe(Js.Raw(Fs.Prog{st, ps}), b, f, fs), +n: Nat) -> V.Fine(Fl.State.run(n, Ha.Flow(~limits, st, ps), H.Hooked(c2, us, Ha.Nothing()))):
  match b r:
    case Nc.Beside{+c, +e, +hs, Fl.Frame{+g, +vs}, +gs, +js} Nc.Beside{+d, +u, +hs2, Fl.Frame{+g2, +ws}, +gs2, +js2}:
      (+cd, (+hh, (_, (_, (+a, _))))) = l
      (_, w1) = w
      (+i, w2) = w1
      H.goes.if(Nat.is_le(i, n), i, n, Ha.Flow(~limits, st, ps), H.Hooked(c2, us, Ha.Nothing()), Fl.State{d, u, [V.Hook()]}, {==}, w2,
        (%Equal.sym(M.Bs(), Ha.Flow(~limits, st, ps), M.More(Js.New(~limits, Fs.Prog{st, ps}), Ha.Own(ps)), Ha.flow.is(~limits, st, ps)) : @+m: Nat -> V.Fine(Fl.State.run(m, _, He.At(d, u, V.Hook())));
          call.fine(~limits, st, ps, ok, Ha.Own(ps), (%Ha.flow.is(~limits, st, ps) : V.Has.hook(_); hk), d, u, hs2, q, f, fs,
            Ha.safe.like(Js.Raw(Fs.Prog{st, ps}), d, e, u, hs2, q, (%hh : A.Same(_, u, e); Ha.same.sym(hs, e, u, a)), f, fs, (%cd : V.Safe(Js.Raw(Fs.Prog{st, ps}), _, e, f, fs); s)))))

# The cut of the frame
# --------------------

# a frame that comes to a call has the number of its values
def long.if(ok: Bool, +k: Nat, +bs: M.Bs(), +c: Fl.Code, +us: Fl.Val, +hs: Nc.Holes(), +n: Nat, +r: Nc.Beside, +q: {Nat.is_eq(n, 1n+Fl.Val.length(us)) == ok : Bool}, h: {Nc.Beside.find(k, bs, Fl.Step.start(ok, c, Fl.Val.con{Ha.Nothing(), us}, Nil{}), hs) == Some{r} : MB()}) ->
  {n == 1n+Fl.Val.length(us) : Nat}:
  match ok:
    case True{}:
      K.eq.nat(n, 1n+Fl.Val.length(us), q)
    case False{}:
      K.none.some(Nc.Beside, {n == 1n+Fl.Val.length(us) : Nat}, r, Equal.trans(MB(), None{}, Nc.Beside.find(k, bs, Fl.Step.wrong{}, hs), Some{r}, Equal.sym(MB(), Nc.Beside.find(k, bs, Fl.Step.wrong{}, hs), None{}, Wa.find.wrong(k, bs, hs)), h))

def long(+k: Nat, +bs: M.Bs(), +f: Nt.Fn, +n: Nat, +c: Fl.Code, +us: Fl.Val, +hs: Nc.Holes(), +r: Nc.Beside, d: {Fl.Block.find(bs, f) == Some{Fl.Block{f, Fl.Way.frame{}, n, c}} : Maybe<&2, Fl.Block>}, h: {Nc.Frame.beside(k, bs, hs, Fl.Frame{f, us}, Ha.Nothing()) == Some{r} : MB()}) -> {n == 1n+Fl.Val.length(us) : Nat}:
  long.if(Nat.is_eq(n, 1n+Fl.Val.length(us)), k, bs, c, us, hs, n, r, {==}, (%d : {Nc.Beside.find(k, bs, Fl.Step.enter(_, Fl.Way.frame{}, Fl.Val.con{Ha.Nothing(), us}, Nil{}), hs) == Some{r} : MB()}; h))

# An offer of a place
# -------------------

def needed.run(~limits: Cfg.Limits, +st: M.Bs(), +ps: List<&2, Fs.Part>, +ok: T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +hk: V.Has.hook(Ha.Flow(~limits, st, ps)), +k: Nat, +f: Nt.Fn, +us: Fl.Val, +hs: Nc.Holes(), +g: Nt.Fn, +b: Nc.Beside, +w: Fl.Frame, +ws: Ac.Fs(), s: Ro.Beside.is_safe(Js.Raw(Fs.Prog{st, ps}), b, w, ws), +m: Nat, +z: {Ro.Holes.are_in([0n], hs) == True{} : Bool},
  u: Ha.Runs(Js.Raw(Fs.Prog{st, ps}), Ha.Flow(~limits, st, ps), f, g), a: Ha.Found(k, Js.Raw(Fs.Prog{st, ps}), f, us, hs, b)) -> V.Fine(Fl.State.run(m, Ha.Flow(~limits, st, ps), Ha.Start(Ha.Flow(~limits, st, ps), g, us))):
  (+n, (+c, (+c2, ((+d, +x), +d2)))) = u
  (+r, (+p, l)) = a
  +bs = Js.Raw(Fs.Prog{st, ps})
  +cs = Ha.Flow(~limits, st, ps)
  %Equal.sym(Fl.Step, Ha.Start(cs, g, us), H.Hooked(c2, us, Ha.Nothing()), begins(cs, g, us, n, c2, d2, long(k, bs, f, n, c, us, hs, r, d, p))) : V.Fine(Fl.State.run(m, cs, _))
  like.fine(~limits, st, ps, ok, hk, c2, us, b, r, H.offer.free(k, bs, f, us, hs, Ha.Nothing(), r, p), l, H.frame.found(k, bs, cs, f, f, n, c, us, hs, Ha.Nothing(), c2, Cu.End.call{}, r, [V.Hook()], Hs.in.zero(hs, z), d, x, p), w, ws, s, m)

def needed.at(~limits: Cfg.Limits, +st: M.Bs(), +ps: List<&2, Fs.Part>, +ok: T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +k: Nat, +f: Nt.Fn, +us: Fl.Val, +hs: Nc.Holes(), +g: Nt.Fn, +b: Nc.Beside, +w: Fl.Frame, +ws: Ac.Fs(), s: Ro.Beside.is_safe(Js.Raw(Fs.Prog{st, ps}), b, w, ws), +m: Nat,
  h: Rf.Prog.has(Fs.Prog{st, ps}, Cu.End.call{}, Ha.Flow(~limits, st, ps)), i: Nv.Is.cut(Fs.Prog{st, ps}, g, Pa.Offer{f, us, hs}), +e: {Pa.Offer.beside(k, Js.Raw(Fs.Prog{st, ps}), Pa.Offer{f, us, hs}) == Some{b} : MB()}, r: Ha.Real(k, Js.Raw(Fs.Prog{st, ps}), Pa.Offer{f, us, hs})) ->
  V.Fine(Nv.Helper.at(~limits, Fs.Prog{st, ps}, g, Pa.Offer{f, us, hs}, m)):
  (a, hk) = h
  ((+z, +y), _) = r
  needed.run(~limits, st, ps, ok, Ha.hook.has(Ha.Flow(~limits, st, ps), hk), 1n+k, f, us, hs, g, b, w, ws, s, m, z, Ha.runs.in(st, ps, ok, Ha.Flow(~limits, st, ps), f, g, Fl.Val.length(us), a, Cr.has.in(Cu.Parts.cuts(ps, 0n, Cu.End.call{}), f, g, Fl.Val.length(us), i)),
    Ha.found.with(1n+k, Js.Raw(Fs.Prog{st, ps}), f, us, hs, b, z, y, e))

# FACT: u is an offer of a place, b its call, and b is safe over the frames w, ws of the source program
def needed(~limits: Cfg.Limits, +st: M.Bs(), +ps: List<&2, Fs.Part>, +ok: T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +ap: T(Ck.Apart(Fs.Prog{st, ps})), +path: Pa.Path, +i: Tg.Bytes(), +rs: Bs(), +k: Nat, t: Pa.Offer,
  +of: {Maybe.bind(&2, Pa.Place, Pa.Offer, Pa.Path.fork(Js.Raw(Fs.Prog{st, ps}), path, i, rs), x => Pa.Place.offer(k, Js.Raw(Fs.Prog{st, ps}), x)) == Some{t} : Maybe<&2, Pa.Offer>}, +g: Nt.Fn, +cut: Nv.Is.cut(Fs.Prog{st, ps}, g, t), +b: Nc.Beside,
  +e: {Pa.Offer.beside(k, Js.Raw(Fs.Prog{st, ps}), t) == Some{b} : MB()}, +w: Fl.Frame, +ws: Ac.Fs(), s: Ro.Beside.is_safe(Js.Raw(Fs.Prog{st, ps}), b, w, ws), +m: Nat) -> V.Fine(Nv.Helper.at(~limits, Fs.Prog{st, ps}, g, t, m)):
  match t:
    case Pa.Offer{+f, +us, +hs}:
      +p = {Fs.Prog{st, ps} : Fs.Prog}
      needed.at(~limits, st, ps, ok, k, f, us, hs, g, b, w, ws, s, m, Rf.has(~limits, p, Cu.End.call{}, Rf.flow(~limits, p, Cu.End.call{}, ok, ap)), cut, e,
        Ha.real.at(Pa.Path.fork(Js.Raw(p), path, i, rs), k, Js.Raw(p), path, i, rs, Pa.Offer{f, us, hs}, {==}, of))

# Its frame gets stuck
# --------------------

def MV() -> Data:
  Maybe<&2, Fl.Val>

def Left(+vs: Fl.Val, +hs: Nc.Holes(), +i: Nat, +j: Nat) -> MV():
  Fl.Val.at(Ro.Values.left(vs, hs, i), j)

def left.first(b: Bool, +x: Fl.Val, h: {b == False{} : Bool}) -> {Some{x} == Some{Bool.pick(Fl.Val, b, Fl.Val.opq{}, x)} : MV()}:
  match b:
    case True{}:
      K.ft({Some{x} == Some{Fl.Val.opq{}} : MV()}, h)
    case False{}:
      {==}

def left.pick(b: Bool, +x: Fl.Val, h: T(Fl.Val.is_term(x))) -> T(Fl.Val.is_term(Bool.pick(Fl.Val, b, Fl.Val.opq{}, x))):
  match b:
    case True{}:
      {==}
    case False{}:
      h

def left.len(vs: Fl.Val, +hs: Nc.Holes(), +i: Nat) -> {Fl.Val.length(vs) == Fl.Val.length(Ro.Values.left(vs, hs, i)) : Nat}:
  match vs:
    case Fl.Val.con{+x, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, Fl.Val.length(rest), Fl.Val.length(Ro.Values.left(rest, hs, 1n+i)), left.len(rest, hs, 1n+i))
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

# a value that is no hole is there
def left.at(vs: Fl.Val, +hs: Nc.Holes(), +i: Nat, j: Nat, h: {Nc.Holes.has(hs, Nat.add(i, j)) == False{} : Bool}) -> {Fl.Val.at(vs, j) == Left(vs, hs, i, j) : MV()}:
  match vs:
    case Fl.Val.con{+x, +rest}:
      match j:
        case 0n:
          left.first(Nc.Holes.has(hs, i), x, (%K.add.zero(i) : {Nc.Holes.has(hs, _) == False{} : Bool}; h))
        case 1n+(+p):
          left.at(rest, hs, 1n+i, p, (%K.add.succ(i, p) : {Nc.Holes.has(hs, _) == False{} : Bool}; h))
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

# what is a term stays one
def left.term(vs: Fl.Val, +hs: Nc.Holes(), +i: Nat, j: Nat, h: T(Te.May.term(Fl.Val.at(vs, j)))) -> T(Te.May.term(Left(vs, hs, i, j))):
  match vs:
    case Fl.Val.con{+x, +rest}:
      match j:
        case 0n:
          left.pick(Nc.Holes.has(hs, i), x, h)
        case 1n+(+p):
          left.term(rest, hs, 1n+i, p, h)
    case Fl.Val.lab{_}:
      h
    case Fl.Val.rfl{}:
      h
    case Fl.Val.opq{}:
      h
    case Fl.Val.tup{_, _, _}:
      h
    case Fl.Val.ctor{_, _}:
      h
    case Fl.Val.nat{_}:
      h
    case Fl.Val.u32{_}:
      h
    case Fl.Val.word{_, _}:
      h
    case Fl.Val.odd{_}:
      h
    case Fl.Val.fun{_, _}:
      h
    case Fl.Val.exp{_, _}:
      h
    case Fl.Val.nil{}:
      h

def none.same(+vs: Fl.Val, +hs: Nc.Holes(), i: Nat, +z: {Nc.Holes.has(hs, 0n) == True{} : Bool}, h: {Nc.Holes.has(hs, i) == False{} : Bool}) -> {Fl.Val.at(Fl.Val.con{Fl.Val.opq{}, vs}, i) == Fl.Val.at(Fl.Val.con{Ha.Nothing(), Ro.Values.left(vs, hs, 1n)}, i) : MV()}:
  match i:
    case 0n:
      K.ft({Some{Fl.Val.opq{}} == Some{Ha.Nothing()} : MV()}, Equal.trans(Bool, True{}, Nc.Holes.has(hs, 0n), False{}, Equal.sym(Bool, Nc.Holes.has(hs, 0n), True{}, z), h))
    case 1n+(+p):
      left.at(vs, hs, 1n, p, h)

def none.term(+vs: Fl.Val, +hs: Nc.Holes(), i: Nat, h: T(Te.May.term(Fl.Val.at(Fl.Val.con{Fl.Val.opq{}, vs}, i)))) -> T(Te.May.term(Fl.Val.at(Fl.Val.con{Ha.Nothing(), Ro.Values.left(vs, hs, 1n)}, i))):
  match i:
    case 0n:
      {==}
    case 1n+(+p):
      left.term(vs, hs, 1n, p, h)

def stuck.fine.if(ok: Bool, +n: Nat, +m: Nat, +cs: M.Bs(), +s: Fl.Step, +q: {Nat.is_le(n, m) == ok : Bool}, +w: Bool, +qw: {M.Step.is_wrong(Fl.State.run(m, cs, s)) == w : Bool}, +e: V.Eq(Fl.State.run(n, cs, s), Fl.Step.stuck{})) -> V.Fine(Fl.State.run(m, cs, s)):
  match ok:
    case True{}:
      V.still.fine(n, m, cs, s, Fl.Step.stuck{}, q, e, +i => V.fine.to(Fl.State.run(i, cs, Fl.Step.stuck{}), Fl.Step.stuck{}, V.run.stuck(i, cs), {==}))
    case False{}:
      match w:
        case False{}:
          qw
        case True{}:
          +g = {H.is.wrong(Fl.State.run(m, cs, s), qw) : V.Eq(Fl.State.run(m, cs, s), Fl.Step.wrong{})}
          K.ff(V.Fine(Fl.State.run(m, cs, s)), Equal.cong(Fl.Step, Bool, x => V.is_stuck(x), Fl.Step.wrong{}, Fl.Step.stuck{}, Equal.trans(Fl.Step, Fl.Step.wrong{}, Fl.State.run(n, cs, s), Fl.Step.stuck{},
            Equal.sym(Fl.Step, Fl.State.run(n, cs, s), Fl.Step.wrong{}, Equal.trans(Fl.Step, Fl.State.run(n, cs, s), Fl.State.run(Nat.sub(n, m), cs, Fl.Step.wrong{}), Fl.Step.wrong{}, V.run.on(m, n, cs, s, Fl.Step.wrong{}, H.le.not(n, m, q), g), Wa.run.wrong(Nat.sub(n, m), cs))), e)))

# a run that gets stuck is never wrong
def stuck.fine(+m: Nat, +cs: M.Bs(), +s: Fl.Step, h: A.Ex(Nat, n => V.Eq(Fl.State.run(n, cs, s), Fl.Step.stuck{}))) -> V.Fine(Fl.State.run(m, cs, s)):
  (+n, e) = h
  stuck.fine.if(Nat.is_le(n, m), n, m, cs, s, {==}, M.Step.is_wrong(Fl.State.run(m, cs, s)), {==}, e)

def Entered(+n: Nat, +k: Nat, +bs: M.Bs(), +c: Fl.Code, +vs: Fl.Val, +hs: Nc.Holes()) -> Data:
  K.P2({n == 1n+Fl.Val.length(vs) : Nat}, Sk.Sticks(k, bs, Wa.St(c, Fl.Val.con{Fl.Val.opq{}, vs}, Nil{}), hs))

def enters.if(ok: Bool, +n: Nat, +k: Nat, +bs: M.Bs(), +c: Fl.Code, +vs: Fl.Val, +hs: Nc.Holes(), +q: {Nat.is_eq(n, 1n+Fl.Val.length(vs)) == ok : Bool}, h: Sk.Sticks(k, bs, Fl.Step.start(ok, c, Fl.Val.con{Fl.Val.opq{}, vs}, Nil{}), hs)) -> Entered(n, k, bs, c, vs, hs):
  match ok:
    case True{}:
      (K.eq.nat(n, 1n+Fl.Val.length(vs), q), h)
    case False{}:
      Sk.not.sticks(Entered(n, k, bs, c, vs, hs), Ro.Step.sticks(k, bs, Fl.Step.wrong{}, hs), Ro.Step.sticks(k, bs, Fl.Step.wrong{}, hs), {==}, Sk.sticks.wrong(k, bs, hs), h)

def enters(+k: Nat, +bs: M.Bs(), +f: Nt.Fn, +n: Nat, +c: Fl.Code, +vs: Fl.Val, +hs: Nc.Holes(), d: {Fl.Block.find(bs, f) == Some{Fl.Block{f, Fl.Way.frame{}, n, c}} : Maybe<&2, Fl.Block>}, h: Sk.Sticks(k, bs, Fl.Step.ret(bs, Fl.Val.opq{}, [Fl.Frame{f, vs}]), hs)) -> Entered(n, k, bs, c, vs, hs):
  enters.if(Nat.is_eq(n, 1n+Fl.Val.length(vs)), n, k, bs, c, vs, hs, {==}, (%d : Sk.Sticks(k, bs, Fl.Step.enter(_, Fl.Way.frame{}, Fl.Val.con{Fl.Val.opq{}, vs}, Nil{}), hs); h))

# the cut gets stuck on all frames
def cut.stuck(+bs: M.Bs(), +cs: M.Bs(), +k: Nat, +vs: Fl.Val, +hs: Nc.Holes(), +z: {Ro.Holes.are_in([0n], hs) == True{} : Bool}, +n: Nat, +c: Fl.Code, +c2: Fl.Code, +x: {Cu.Code.cut(c, n, [0n], Cu.End.call{}) == Some{c2} : Maybe<&2, Fl.Code>},
  +l: {n == 1n+Fl.Val.length(vs) : Nat}, h: Sk.Sticks(k, bs, Wa.St(c, Fl.Val.con{Fl.Val.opq{}, vs}, Nil{}), hs), +fs: Ac.Fs()) -> Cy.Stuck(cs, c2, Fl.Val.con{Ha.Nothing(), Ro.Values.left(vs, hs, 1n)}, fs):
  +us = {Ro.Values.left(vs, hs, 1n) : Fl.Val}
  +e0 = {K.and.l(Nc.Holes.has(hs, 0n), True{}, z) : {Nc.Holes.has(hs, 0n) == True{} : Bool}}
  +e1 = {Equal.cong(Nat, Nat, n0 => 1n+n0, Fl.Val.length(vs), Fl.Val.length(us), left.len(vs, hs, 1n)) : {1n+Fl.Val.length(vs) == 1n+Fl.Val.length(us) : Nat}}
  +l2 = {Equal.trans(Nat, n, 1n+Fl.Val.length(vs), 1n+Fl.Val.length(us), l, e1) : {n == 1n+Fl.Val.length(us) : Nat}}
  Cy.stuck(k, bs, cs, c, [0n], hs, Fl.Val.con{Ha.Nothing(), us}, c2, Nil{}, fs, Hs.in.zero(hs, z), (%l2 : {Cu.Code.cut(c, _, [0n], Cu.End.call{}) == Some{c2} : Maybe<&2, Fl.Code>}; x),
    St.same(k, bs, c, hs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{Ha.Nothing(), us}, Nil{}, Nil{},
      A.same.of(hs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{Ha.Nothing(), us}, (e1, +i => q => none.same(vs, hs, i, e0, q))),
      Te.terms.of(True{}, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{Ha.Nothing(), us}, +i => _ => t => none.term(vs, hs, i, t)), h))

def sticks.on(+bs: M.Bs(), +cs: M.Bs(), +k: Nat, +vs: Fl.Val, +hs: Nc.Holes(), +g: Nt.Fn, +z: {Ro.Holes.are_in([0n], hs) == True{} : Bool}, +n: Nat, +c: Fl.Code, +c2: Fl.Code, +x: {Cu.Code.cut(c, n, [0n], Cu.End.call{}) == Some{c2} : Maybe<&2, Fl.Code>},
  +d2: {Fl.Block.find(cs, g) == Some{Fl.Block{g, Fl.Way.fun{False{}}, n, c2}} : Maybe<&2, Fl.Block>}, a: Entered(n, k, bs, c, vs, hs), +m: Nat) -> V.Fine(Fl.State.run(m, cs, Ha.Start(cs, g, Ro.Values.left(vs, hs, 1n)))):
  (+l, h) = a
  +us = {Ro.Values.left(vs, hs, 1n) : Fl.Val}
  +e1 = {Equal.cong(Nat, Nat, n0 => 1n+n0, Fl.Val.length(vs), Fl.Val.length(us), left.len(vs, hs, 1n)) : {1n+Fl.Val.length(vs) == 1n+Fl.Val.length(us) : Nat}}
  +l2 = {Equal.trans(Nat, n, 1n+Fl.Val.length(vs), 1n+Fl.Val.length(us), l, e1) : {n == 1n+Fl.Val.length(us) : Nat}}
  %Equal.sym(Fl.Step, Ha.Start(cs, g, us), H.Hooked(c2, us, Ha.Nothing()), begins(cs, g, us, n, c2, d2, l2)) : V.Fine(Fl.State.run(m, cs, _))
  stuck.fine(m, cs, H.Hooked(c2, us, Ha.Nothing()), cut.stuck(bs, cs, k, vs, hs, z, n, c, c2, x, l, h, [V.Hook()]))

# FACT: the frame f with the values vs gets stuck before its call, and g is its cut. So the helper that starts g is never wrong
def sticks(+bs: M.Bs(), +cs: M.Bs(), +k: Nat, +f: Nt.Fn, +vs: Fl.Val, +hs: Nc.Holes(), +g: Nt.Fn, +z: {Ro.Holes.are_in([0n], hs) == True{} : Bool}, u: Ha.Runs(bs, cs, f, g),
  h: Sk.Sticks(k, bs, Fl.Step.ret(bs, Fl.Val.opq{}, [Fl.Frame{f, vs}]), hs), +m: Nat) -> V.Fine(Fl.State.run(m, cs, Ha.Start(cs, g, Ro.Values.left(vs, hs, 1n)))):
  (+n, (+c, (+c2, ((+d, +x), +d2)))) = u
  sticks.on(bs, cs, k, vs, hs, g, z, n, c, c2, x, d2, enters(k, bs, f, n, c, vs, hs, d, h), m)

# 0 is in gs, and gs in hs
def zero.in(gs: Nc.Holes(), +hs: Nc.Holes(), h: T(Nc.Holes.has(gs, 0n)), +a: T(Ro.Holes.are_in(gs, hs))) -> T(Ro.Holes.are_in([0n], hs)):
  match gs:
    case Nil{}:
      K.ff(T(Ro.Holes.are_in([0n], hs)), h)
    case Con{+j, +rest}:
      match j:
        case 0n:
          K.and.i(Nc.Holes.has(hs, 0n), True{}, K.and.l(Nc.Holes.has(hs, 0n), Ro.Holes.are_in(rest, hs), a), {==})
        case 1n+(+p):
          zero.in(rest, hs, h, K.and.r(Nc.Holes.has(hs, 1n+p), Ro.Holes.are_in(rest, hs), a))

def place.zero(+f: Nt.Fn, +vs: Fl.Val, +gs: Nc.Holes(), h: Pp.Ok(Pa.Place{Fl.Frame{f, vs}, gs})) -> T(Nc.Holes.has(gs, 0n)):
  (a, _) = h
  a

def stuck.at(~limits: Cfg.Limits, +st: M.Bs(), +ps: List<&2, Fs.Part>, +ok: T(Fs.Prog.is_ok(Fs.Prog{st, ps})), h: Rf.Prog.has(Fs.Prog{st, ps}, Cu.End.call{}, Ha.Flow(~limits, st, ps)), +g: Nt.Fn, +f: Nt.Fn, +vs: Fl.Val, +hs: Nc.Holes(), +k: Nat,
  i: Nv.Is.cut(Fs.Prog{st, ps}, g, Pa.Offer{f, Ro.Values.left(vs, hs, 1n), hs}), +z: {Ro.Holes.are_in([0n], hs) == True{} : Bool}, w: Sk.Sticks(k, Js.Raw(Fs.Prog{st, ps}), Fl.Step.ret(Js.Raw(Fs.Prog{st, ps}), Fl.Val.opq{}, [Fl.Frame{f, vs}]), hs), +m: Nat) ->
  V.Fine(Nv.Helper.at(~limits, Fs.Prog{st, ps}, g, Pa.Offer{f, Ro.Values.left(vs, hs, 1n), hs}, m)):
  (a, _) = h
  +n = Fl.Val.length(Ro.Values.left(vs, hs, 1n))
  sticks(Js.Raw(Fs.Prog{st, ps}), Ha.Flow(~limits, st, ps), k, f, vs, hs, g, z, Ha.runs.in(st, ps, ok, Ha.Flow(~limits, st, ps), f, g, n, a, Cr.has.in(Cu.Parts.cuts(ps, 0n, Cu.End.call{}), f, g, n, i)), w, m)

# FACT: u has the values of a frame of the run that gets stuck before its call
def stuck(~limits: Cfg.Limits, +st: M.Bs(), +ps: List<&2, Fs.Part>, +ok: T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +ap: T(Ck.Apart(Fs.Prog{st, ps})), +i: Tg.Bytes(), +rs: Bs(), u: Pa.Offer, h: Nv.Stuck(Fs.Prog{st, ps}, i, rs, u), +g: Nt.Fn, cut: Nv.Is.cut(Fs.Prog{st, ps}, g, u), +m: Nat) ->
  V.Fine(Nv.Helper.at(~limits, Fs.Prog{st, ps}, g, u, m)):
  match u h cut:
    case Pa.Offer{+f, +us, +hs} Tuple{+path, Tuple{+vs, Tuple{+gs, Tuple{+k, Tuple{+e, Tuple{+a, Tuple{+eq, w}}}}}}} cut:
      +p = {Fs.Prog{st, ps} : Fs.Prog}
      %Equal.sym(Fl.Val, us, Ro.Values.left(vs, hs, 1n), eq) : V.Fine(Nv.Helper.at(~limits, p, g, Pa.Offer{f, _, hs}, m))
      stuck.at(~limits, st, ps, ok, Rf.has(~limits, p, Cu.End.call{}, Rf.flow(~limits, p, Cu.End.call{}, ok, ap)), g, f, vs, hs, k, (%eq : Nv.Is.cut(p, g, Pa.Offer{f, _, hs}); cut),
        zero.in(gs, hs, place.zero(f, vs, gs, Pp.path.ok(Js.Raw(p), path, i, rs, Pa.Place{Fl.Frame{f, vs}, gs}, e)), a), w, m)

# with the limits of a target, so that the solver sees it
def wasm.needed(+st: M.Bs(), +ps: List<&2, Fs.Part>, +ok: T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +ap: T(Ck.Apart(Fs.Prog{st, ps})), +path: Pa.Path, +i: Tg.Bytes(), +rs: Bs(), +k: Nat, +t: Pa.Offer,
  +of: {Maybe.bind(&2, Pa.Place, Pa.Offer, Pa.Path.fork(Js.Raw(Fs.Prog{st, ps}), path, i, rs), x => Pa.Place.offer(k, Js.Raw(Fs.Prog{st, ps}), x)) == Some{t} : Maybe<&2, Pa.Offer>}, +g: Nt.Fn, +cut: Nv.Is.cut(Fs.Prog{st, ps}, g, t), +b: Nc.Beside,
  +e: {Pa.Offer.beside(k, Js.Raw(Fs.Prog{st, ps}), t) == Some{b} : MB()}, +w: Fl.Frame, +ws: Ac.Fs(), s: Ro.Beside.is_safe(Js.Raw(Fs.Prog{st, ps}), b, w, ws), +m: Nat) -> V.Fine(Nv.Helper.at(~Tune.limits(), Fs.Prog{st, ps}, g, t, m)):
  needed(~Tune.limits(), st, ps, ok, ap, path, i, rs, k, t, of, g, cut, b, e, w, ws, s, m)

def wasm.stuck(+st: M.Bs(), +ps: List<&2, Fs.Part>, +ok: T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +ap: T(Ck.Apart(Fs.Prog{st, ps})), +i: Tg.Bytes(), +rs: Bs(), +u: Pa.Offer, +h: Nv.Stuck(Fs.Prog{st, ps}, i, rs, u), +g: Nt.Fn, +cut: Nv.Is.cut(Fs.Prog{st, ps}, g, u), +m: Nat) ->
  V.Fine(Nv.Helper.at(~Tune.limits(), Fs.Prog{st, ps}, g, u, m)):
  stuck(~Tune.limits(), st, ps, ok, ap, i, rs, u, h, g, cut, m)
