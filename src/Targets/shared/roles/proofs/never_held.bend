# From the run of a place to the helper
# =====================================
#
# Never.law and Kinds.law of steps.bend. A place of the run has the frame f with the values vs, and those at gs are holes. The premise Held: with some
# value y and some real values ws the source program goes on from this frame, and it is never wrong.
# FACT safe: then the call of an offer of this place is safe. FACT never: so the helper is never wrong for a real offer.
# FACT gives: and when the helper gives v to its hook, the source program comes from the frame to the frame of the call, with v.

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

import ./never_end.bend as Ne
import ../../../Spirv/tuning.bend as Tuns

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def MB() -> Data:
  Maybe<&2, Nc.Beside>

def Bs() -> Data:
  List<&2, Tg.Bytes()>

# the frame f with the real values ws gets y
def On(+bs: M.Bs(), +f: Nt.Fn, +ws: Fl.Val, +y: Fl.Val, +fs: Ac.Fs()) -> Fl.Step:
  Fl.Step.ret(bs, y, Con{Fl.Frame{f, ws}, fs})

def Safe(+bs: M.Bs(), +s: Fl.Step) -> Type:
  @+n: Nat -> {Fl.State.run(n, bs, s) == Fl.Step.wrong{} : Fl.Step} -> Empty

def Held(+bs: M.Bs(), +f: Nt.Fn, +vs: Fl.Val, +gs: Nc.Holes()) -> Type:
  Sigma<Fl.Val, y => Sigma<Fl.Val, ws => Sigma<Ac.Fs(), fs => Nc.Alike(gs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{y, ws}) & Safe(bs, On(bs, f, ws, y, fs))>>>

# The call
# --------

# the program comes to the start of r
def Starts(+bs: M.Bs(), +s: Fl.Step, +r: Nc.Beside, +fs: Ac.Fs()) -> Data:
  A.Ex(Nat, n => {Fl.State.run(n, bs, s) == Nc.Beside.start(r, Nc.Beside.values(r), Nc.Beside.frames(r, fs)) : Fl.Step})

def later(+bs: M.Bs(), +s: Fl.Step, +t: Fl.Step, h: A.Ex(Nat, n => {Fl.State.run(n, bs, s) == t : Fl.Step}), w: Safe(bs, s)) -> Safe(bs, t):
  (+n, e) = h
  +m => x => w(Nat.add(n, m))(Sh.run.then(n, m, bs, s, t, Fl.Step.wrong{}, e, x))

# r is the call with the real values, and b the one of the offer
def safe.like(+bs: M.Bs(), +s: Fl.Step, b: Nc.Beside, r: Nc.Beside, +q: Cc.Free(b), +fs: Ac.Fs(), l: Wa.Like(b, r), h: Starts(bs, s, r, fs), w: Safe(bs, s)) -> Sigma<Fl.Frame, g => Sigma<Ac.Fs(), js => Ro.Beside.is_safe(bs, b, g, js)>>:
  match b r:
    case Nc.Beside{+c, +e, +hs, Fl.Frame{+g, +vs}, +gs, +js} Nc.Beside{+d, +u, +hs2, Fl.Frame{+g2, +ws}, +gs2, +js2}:
      (+cd, (_, (_, (_, (+a, _))))) = l
      (Fl.Frame{g2, ws}, (List.append(&2, Fl.Frame, js2, fs), Ha.safe.like(bs, c, u, e, hs, q, a, Fl.Frame{g2, ws}, List.append(&2, Fl.Frame, js2, fs),
        (%Equal.sym(Fl.Code, c, d, cd) : V.Safe(bs, _, u, Fl.Frame{g2, ws}, List.append(&2, Fl.Frame, js2, fs)); later(bs, s, Wa.St(d, u, Con{Fl.Frame{g2, ws}, List.append(&2, Fl.Frame, js2, fs)}), h, w)))))

def to.empty(-G: Type, +bs: M.Bs(), +s: Fl.Step, h: Sigma<Nat, n => {Fl.State.run(n, bs, s) == Fl.Step.wrong{} : Fl.Step}>, w: Safe(bs, s)) -> G:
  (+n, e) = h
  Empty.absurd(G, w(n)(e))

# what is proven of a call r with the real values
def Goal(+bs: M.Bs(), +b: Nc.Beside) -> Type:
  Sigma<Fl.Frame, g => Sigma<Ac.Fs(), js => Ro.Beside.is_safe(bs, b, g, js)>>

def starts.of(+bs: M.Bs(), +s: Fl.Step, +r: Nc.Beside, +fs: Ac.Fs(), h: Sigma<Nat, n => {Fl.State.run(n, bs, s) == Nc.Beside.start(r, Nc.Beside.values(r), Nc.Beside.frames(r, fs)) : Fl.Step}>) -> Starts(bs, s, r, fs):
  (+n, e) = h
  (n, e)

# what the program does with y, from the frame f
def Runs(+bs: M.Bs(), +f: Nt.Fn, +ws: Fl.Val, +y: Fl.Val, +fs: Ac.Fs(), +b: Nc.Beside, +r: Nc.Beside) -> Type:
  Sigma<Nat, n => {Fl.State.run(n, bs, On(bs, f, ws, y, fs)) == Nc.Beside.start(r, Nc.Beside.values(r), Nc.Beside.frames(r, fs)) : Fl.Step}> &
    (@+x: Fl.Val -> Nc.Beside.gives(bs, b, x) -> Sigma<Nat, n => {Fl.State.run(n, bs, On(bs, f, ws, y, fs)) == Fl.Step.ret(bs, x, Nc.Beside.frames(r, fs)) : Fl.Step}>)

def runs.safe(+bs: M.Bs(), +b: Nc.Beside, +r: Nc.Beside, +q: Cc.Free(b), +f: Nt.Fn, +ws: Fl.Val, +y: Fl.Val, +fs: Ac.Fs(), +l: Wa.Like(b, r), h: Runs(bs, f, ws, y, fs, b, r), w: Safe(bs, On(bs, f, ws, y, fs))) -> Goal(bs, b):
  (s, _) = h
  safe.like(bs, On(bs, f, ws, y, fs), b, r, q, fs, l, starts.of(bs, On(bs, f, ws, y, fs), r, fs, s), w)

def comes.safe(+k: Nat, +bs: M.Bs(), +hs: Nc.Holes(), +b: Nc.Beside, +q: Cc.Free(b), +f: Nt.Fn, +ws: Fl.Val, +y: Fl.Val, +fs: Ac.Fs(), h: Nc.Beside.comes(k, bs, hs, b, Fl.Frame{f, ws}, y), w: Safe(bs, On(bs, f, ws, y, fs))) -> Goal(bs, b):
  (+r, h1) = h
  (_, h2) = h1
  (l, n) = h2
  runs.safe(bs, b, r, q, f, ws, y, fs, Hs.like.data(b, r, l), n(fs), w)

def Ends(+k: Nat, +bs: M.Bs(), +gs: Nc.Holes(), +t: Pa.Offer, +b: Nc.Beside, +f: Nt.Fn, +ws: Fl.Val, +y: Fl.Val) -> Type:
  Either<Nc.Frame.is_wrong(bs, gs, Fl.Frame{f, ws}, y), Nc.Beside.comes(1n+k, bs, Pa.Offer.gaps(t), b, Fl.Frame{f, ws}, y)>

def ends.safe(+k: Nat, +bs: M.Bs(), +gs: Nc.Holes(), +t: Pa.Offer, +b: Nc.Beside, +q: Cc.Free(b), +f: Nt.Fn, +ws: Fl.Val, +y: Fl.Val, +fs: Ac.Fs(), h: Ends(k, bs, gs, t, b, f, ws, y), w: Safe(bs, On(bs, f, ws, y, fs))) -> Goal(bs, b):
  match h:
    case Inl{x}:
      (_, g) = x
      to.empty(Goal(bs, b), bs, On(bs, f, ws, y, fs), g(fs), w)
    case Inr{c}:
      comes.safe(1n+k, bs, Pa.Offer.gaps(t), b, q, f, ws, y, fs, c, w)

# the call b of the offer t, and how the program comes to it with real values
def Known(+k: Nat, +bs: M.Bs(), +gs: Nc.Holes(), +t: Pa.Offer, +f: Nt.Fn, +ws: Fl.Val, +y: Fl.Val) -> Type:
  Sigma<Nc.Beside, b => {Pa.Offer.beside(k, bs, t) == Some{b} : MB()} & Ends(k, bs, gs, t, b, f, ws, y)>

def known.at(+k: Nat, +bs: M.Bs(), +b0: Nc.Beside, +f: Nt.Fn, +gs: Nc.Holes(), +vs: Fl.Val, +t: Pa.Offer, +ws: Fl.Val, +y: Fl.Val, a: Nc.Alike(gs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{y, ws}),
  h: Sigma<Nc.Beside, r => {Pa.Offer.beside(k, bs, t) == Some{r} : MB()} & Pa.Offer.is_like(b0, r) & Nc.Beside.is_one(bs, r) & (@+ws: Fl.Val -> @+x: Fl.Val -> Nc.Alike(gs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{x, ws}) ->
    Either<Nc.Frame.is_wrong(bs, gs, Fl.Frame{f, ws}, x), Nc.Beside.comes(1n+k, bs, Pa.Offer.gaps(t), r, Fl.Frame{f, ws}, x)>)>) -> Known(k, bs, gs, t, f, ws, y):
  (+r, h1) = h
  (e, h2) = h1
  (_, h3) = h2
  (_, g) = h3
  (r, (e, g(ws)(y)(a)))

def known.of(+k: Nat, +bs: M.Bs(), +path: Pa.Path, +i: Tg.Bytes(), +rs: Bs(), +f: Nt.Fn, +vs: Fl.Val, +gs: Nc.Holes(), +t: Pa.Offer, +pl: {Pa.Path.fork(bs, path, i, rs) == Some{Pa.Place{Fl.Frame{f, vs}, gs}} : Maybe<&2, Pa.Place>},
  +of: {Pa.Place.offer(k, bs, Pa.Place{Fl.Frame{f, vs}, gs}) == Some{t} : Maybe<&2, Pa.Offer>}, +ws: Fl.Val, +y: Fl.Val, a: Nc.Alike(gs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{y, ws}), b: Hs.Has.one(Pa.Place.beside(k, bs, Pa.Place{Fl.Frame{f, vs}, gs}))) -> Known(k, bs, gs, t, f, ws, y):
  (+b0, fo) = b
  known.at(k, bs, b0, f, gs, vs, t, ws, y, a, Pa.an_offer_is_enough(bs, path, i, rs, k, f, vs, gs, b0, t, pl, fo, of))

def known(+k: Nat, +bs: M.Bs(), +path: Pa.Path, +i: Tg.Bytes(), +rs: Bs(), +f: Nt.Fn, +vs: Fl.Val, +gs: Nc.Holes(), +t: Pa.Offer, +pl: {Pa.Path.fork(bs, path, i, rs) == Some{Pa.Place{Fl.Frame{f, vs}, gs}} : Maybe<&2, Pa.Place>},
  +of: {Pa.Place.offer(k, bs, Pa.Place{Fl.Frame{f, vs}, gs}) == Some{t} : Maybe<&2, Pa.Offer>}, +ws: Fl.Val, +y: Fl.Val, a: Nc.Alike(gs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{y, ws})) -> Known(k, bs, gs, t, f, ws, y):
  +p = {Pa.Place{Fl.Frame{f, vs}, gs} : Pa.Place}
  known.of(k, bs, path, i, rs, f, vs, gs, t, pl, of, ws, y, a, Hs.found.of(Pa.Place.beside(k, bs, p), Pa.Offer.make(k, bs, p), t, Pa.Place.beside(k, bs, p), {==}, of))

# FACT: the call of t is safe on some frames
def Called(+k: Nat, +bs: M.Bs(), +t: Pa.Offer) -> Type:
  Sigma<Nc.Beside, b => {Pa.Offer.beside(k, bs, t) == Some{b} : MB()} & Goal(bs, b)>

def known.safe(+k: Nat, +bs: M.Bs(), +gs: Nc.Holes(), +t: Pa.Offer, +f: Nt.Fn, +ws: Fl.Val, +y: Fl.Val, +fs: Ac.Fs(), h: Known(k, bs, gs, t, f, ws, y), w: Safe(bs, On(bs, f, ws, y, fs))) -> Called(k, bs, t):
  (+b, h1) = h
  (+e, o) = h1
  (b, (e, ends.safe(k, bs, gs, t, b, Ha.free.of(k, bs, t, b, e), f, ws, y, fs, o, w)))

def safe(+k: Nat, +bs: M.Bs(), +path: Pa.Path, +i: Tg.Bytes(), +rs: Bs(), +f: Nt.Fn, +vs: Fl.Val, +gs: Nc.Holes(), +t: Pa.Offer, +pl: {Pa.Path.fork(bs, path, i, rs) == Some{Pa.Place{Fl.Frame{f, vs}, gs}} : Maybe<&2, Pa.Place>},
  +of: {Pa.Place.offer(k, bs, Pa.Place{Fl.Frame{f, vs}, gs}) == Some{t} : Maybe<&2, Pa.Offer>}, h: Held(bs, f, vs, gs)) -> Called(k, bs, t):
  (+y, h1) = h
  (+ws, h2) = h1
  (+fs, h3) = h2
  (a, w) = h3
  known.safe(k, bs, gs, t, f, ws, y, fs, known(k, bs, path, i, rs, f, vs, gs, t, pl, of, ws, y, a), w)

# The helper
# ----------

# each place of the run is Held
def All(+bs: M.Bs(), +i: Tg.Bytes(), +rs: Bs()) -> Type:
  @+path: Pa.Path -> @+f: Nt.Fn -> @+vs: Fl.Val -> @+gs: Nc.Holes() -> {Pa.Path.fork(bs, path, i, rs) == Some{Pa.Place{Fl.Frame{f, vs}, gs}} : Maybe<&2, Pa.Place>} -> Held(bs, f, vs, gs)

def fine.not(+s: Fl.Step, w: {s == Fl.Step.wrong{} : Fl.Step}, h: V.Fine(s)) -> Empty:
  V.not.wrong(Empty, s, w, h)

def needed.at(~limits: Cfg.Limits, +st: M.Bs(), +ps: List<&2, Fs.Part>, +ok: T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +ap: T(Ck.Apart(Fs.Prog{st, ps})), +path: Pa.Path, +i: Tg.Bytes(), +rs: Bs(), +k: Nat, +t: Pa.Offer,
  +of: {Maybe.bind(&2, Pa.Place, Pa.Offer, Pa.Path.fork(Js.Raw(Fs.Prog{st, ps}), path, i, rs), x => Pa.Place.offer(k, Js.Raw(Fs.Prog{st, ps}), x)) == Some{t} : Maybe<&2, Pa.Offer>}, +g: Nt.Fn, +cut: Nv.Is.cut(Fs.Prog{st, ps}, g, t),
  h: Called(k, Js.Raw(Fs.Prog{st, ps}), t), +m: Nat) -> V.Fine(Nv.Helper.at(~limits, Fs.Prog{st, ps}, g, t, m)):
  (+b, h1) = h
  (+e, h2) = h1
  (+w, h3) = h2
  (+ws, s) = h3
  Ne.needed(~limits, st, ps, ok, ap, path, i, rs, k, t, of, g, cut, b, e, w, ws, s, m)

def place.called(p: Maybe<&2, Pa.Place>, +bs: M.Bs(), +path: Pa.Path, +i: Tg.Bytes(), +rs: Bs(), +k: Nat, +t: Pa.Offer, +pl: {Pa.Path.fork(bs, path, i, rs) == p : Maybe<&2, Pa.Place>},
  +of: {Maybe.bind(&2, Pa.Place, Pa.Offer, p, x => Pa.Place.offer(k, bs, x)) == Some{t} : Maybe<&2, Pa.Offer>}, all: All(bs, i, rs)) -> Called(k, bs, t):
  match p:
    case Some{Pa.Place{Fl.Frame{+f, +vs}, +gs}}:
      safe(k, bs, path, i, rs, f, vs, gs, t, pl, of, all(path)(f)(vs)(gs)(pl))
    case None{}:
      K.none.some(Pa.Offer, Called(k, bs, t), t, of)

def needed(~limits: Cfg.Limits, +st: M.Bs(), +ps: List<&2, Fs.Part>, +ok: T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +ap: T(Ck.Apart(Fs.Prog{st, ps})), +i: Tg.Bytes(), +rs: Bs(), +t: Pa.Offer, h: Nv.Needed(Fs.Prog{st, ps}, i, rs, t), all: All(Js.Raw(Fs.Prog{st, ps}), i, rs),
  +g: Nt.Fn, +cut: Nv.Is.cut(Fs.Prog{st, ps}, g, t), +m: Nat) -> V.Fine(Nv.Helper.at(~limits, Fs.Prog{st, ps}, g, t, m)):
  (+path, h1) = h
  (+k, +of) = h1
  +bs = Js.Raw(Fs.Prog{st, ps})
  needed.at(~limits, st, ps, ok, ap, path, i, rs, k, t, of, g, cut, place.called(Pa.Path.fork(bs, path, i, rs), bs, path, i, rs, k, t, {==}, of, all), m)

def real(~limits: Cfg.Limits, +st: M.Bs(), +ps: List<&2, Fs.Part>, +ok: T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +ap: T(Ck.Apart(Fs.Prog{st, ps})), +i: Tg.Bytes(), +rs: Bs(), +t: Pa.Offer, h: Nv.Real(Fs.Prog{st, ps}, i, rs, t), all: All(Js.Raw(Fs.Prog{st, ps}), i, rs),
  +g: Nt.Fn, +cut: Nv.Is.cut(Fs.Prog{st, ps}, g, t), +m: Nat) -> V.Fine(Nv.Helper.at(~limits, Fs.Prog{st, ps}, g, t, m)):
  match h:
    case Inl{n}:
      needed(~limits, st, ps, ok, ap, i, rs, t, n, all, g, cut, m)
    case Inr{s}:
      Ne.stuck(~limits, st, ps, ok, ap, i, rs, t, s, g, cut, m)

# FACT: the helper is never wrong for a real offer of the program q, when each place of its run is Held
def never(~limits: Cfg.Limits, q: Fs.Prog, +ok: T(Fs.Prog.is_ok(q)), +ap: T(Ck.Apart(q)), +i: Tg.Bytes(), +rs: Bs(), +u: Pa.Offer, h: Nv.Real(q, i, rs, u), all: All(Fs.Prog.blocks(q), i, rs), +g: Nt.Fn, +cut: Nv.Is.cut(q, g, u), +m: Nat,
  w: {Nv.Helper.at(~limits, q, g, u, m) == Fl.Step.wrong{} : Fl.Step}) -> Empty:
  match q:
    case Fs.Prog{+st, +ps}:
      fine.not(Nv.Helper.at(~limits, Fs.Prog{st, ps}, g, u, m), w, real(~limits, st, ps, ok, ap, i, rs, u, h, all, g, cut, m))

# What the helper gives
# ---------------------

# the program comes from the frame f to the frame of the call, with v
def Gave(+bs: M.Bs(), +f: Nt.Fn, +ws: Fl.Val, +y: Fl.Val, +fs: Ac.Fs(), +b: Nc.Beside, +v: Fl.Val) -> Type:
  Sigma<Nc.Beside, r => Wa.Like(b, r) & Sigma<Nat, n => {Fl.State.run(n, bs, On(bs, f, ws, y, fs)) == Fl.Step.ret(bs, v, Nc.Beside.frames(r, fs)) : Fl.Step}>>

def safe.gives(+bs: M.Bs(), +b: Nc.Beside, +v: Fl.Val, g: Goal(bs, b), a: @+f: Fl.Frame -> @+fs: List<&2, Fl.Frame> -> Ro.Beside.is_safe(bs, b, f, fs) -> Nc.Beside.gives(bs, b, v)) -> Nc.Beside.gives(bs, b, v):
  (+w, h) = g
  (+ws, s) = h
  a(w)(ws)(s)

def runs.gives(+bs: M.Bs(), +b: Nc.Beside, +r: Nc.Beside, +q: Cc.Free(b), +f: Nt.Fn, +ws: Fl.Val, +y: Fl.Val, +fs: Ac.Fs(), +v: Fl.Val, +l: Wa.Like(b, r), h: Runs(bs, f, ws, y, fs, b, r), w: Safe(bs, On(bs, f, ws, y, fs)),
  a: @+f: Fl.Frame -> @+fs: List<&2, Fl.Frame> -> Ro.Beside.is_safe(bs, b, f, fs) -> Nc.Beside.gives(bs, b, v)) -> Gave(bs, f, ws, y, fs, b, v):
  (s, g) = h
  (r, (l, g(v)(safe.gives(bs, b, v, safe.like(bs, On(bs, f, ws, y, fs), b, r, q, fs, l, starts.of(bs, On(bs, f, ws, y, fs), r, fs, s), w), a))))

def comes.gives(+k: Nat, +bs: M.Bs(), +hs: Nc.Holes(), +b: Nc.Beside, +q: Cc.Free(b), +f: Nt.Fn, +ws: Fl.Val, +y: Fl.Val, +fs: Ac.Fs(), +v: Fl.Val, h: Nc.Beside.comes(k, bs, hs, b, Fl.Frame{f, ws}, y), w: Safe(bs, On(bs, f, ws, y, fs)),
  a: @+f: Fl.Frame -> @+fs: List<&2, Fl.Frame> -> Ro.Beside.is_safe(bs, b, f, fs) -> Nc.Beside.gives(bs, b, v)) -> Gave(bs, f, ws, y, fs, b, v):
  (+r, h1) = h
  (_, h2) = h1
  (l, n) = h2
  runs.gives(bs, b, r, q, f, ws, y, fs, v, Hs.like.data(b, r, l), n(fs), w, a)

def ends.gives(+k: Nat, +bs: M.Bs(), +gs: Nc.Holes(), +t: Pa.Offer, +b: Nc.Beside, +q: Cc.Free(b), +f: Nt.Fn, +ws: Fl.Val, +y: Fl.Val, +fs: Ac.Fs(), +v: Fl.Val, h: Ends(k, bs, gs, t, b, f, ws, y), w: Safe(bs, On(bs, f, ws, y, fs)),
  a: @+f: Fl.Frame -> @+fs: List<&2, Fl.Frame> -> Ro.Beside.is_safe(bs, b, f, fs) -> Nc.Beside.gives(bs, b, v)) -> Gave(bs, f, ws, y, fs, b, v):
  match h:
    case Inl{x}:
      (_, g) = x
      to.empty(Gave(bs, f, ws, y, fs, b, v), bs, On(bs, f, ws, y, fs), g(fs), w)
    case Inr{c}:
      comes.gives(1n+k, bs, Pa.Offer.gaps(t), b, q, f, ws, y, fs, v, c, w, a)

def Gives(+k: Nat, +bs: M.Bs(), +t: Pa.Offer, +f: Nt.Fn, +ws: Fl.Val, +y: Fl.Val, +fs: Ac.Fs(), +v: Fl.Val) -> Type:
  Sigma<Nc.Beside, b => {Pa.Offer.beside(k, bs, t) == Some{b} : MB()} & Gave(bs, f, ws, y, fs, b, v)>

def both.gives(+k: Nat, +bs: M.Bs(), +gs: Nc.Holes(), +t: Pa.Offer, +f: Nt.Fn, +ws: Fl.Val, +y: Fl.Val, +fs: Ac.Fs(), +v: Fl.Val, h: Known(k, bs, gs, t, f, ws, y), w: Safe(bs, On(bs, f, ws, y, fs)), a: Ha.Answer(k, bs, t, v)) -> Gives(k, bs, t, f, ws, y, fs, v):
  (+b, h1) = h
  (+e, o) = h1
  (+b2, a1) = a
  (+e2, a2) = a1
  (b, (e, ends.gives(k, bs, gs, t, b, Ha.free.of(k, bs, t, b, e), f, ws, y, fs, v, o, w, (%Hs.same.beside(Pa.Offer.beside(k, bs, t), b, b2, e, e2) : @+f: Fl.Frame -> @+fs: List<&2, Fl.Frame> -> Ro.Beside.is_safe(bs, _, f, fs) -> Nc.Beside.gives(bs, _, v); a2))))

def offer.of(+k: Nat, +bs: M.Bs(), +path: Pa.Path, +i: Tg.Bytes(), +rs: Bs(), +p: Pa.Place, +t: Pa.Offer, pl: {Pa.Path.fork(bs, path, i, rs) == Some{p} : Maybe<&2, Pa.Place>}, of: {Pa.Place.offer(k, bs, p) == Some{t} : Maybe<&2, Pa.Offer>}) ->
  {Maybe.bind(&2, Pa.Place, Pa.Offer, Pa.Path.fork(bs, path, i, rs), x => Pa.Place.offer(k, bs, x)) == Some{t} : Maybe<&2, Pa.Offer>}:
  %Equal.sym(Maybe<&2, Pa.Place>, Pa.Path.fork(bs, path, i, rs), Some{p}, pl) : {Maybe.bind(&2, Pa.Place, Pa.Offer, _, x => Pa.Place.offer(k, bs, x)) == Some{t} : Maybe<&2, Pa.Offer>}
  of

# FACT: t is an offer of the place that has the frame f with vs and the holes gs, and the helper gives v to its hook after m steps. With real values the
# program goes on from this frame and is never wrong. Then it comes to the frame of the call with v
def gives(~limits: Cfg.Limits, +q: Fs.Prog, +ok: T(Fs.Prog.is_ok(q)), +ap: T(Ck.Apart(q)), +path: Pa.Path, +i: Tg.Bytes(), +rs: Bs(), +k: Nat, +f: Nt.Fn, +vs: Fl.Val, +gs: Nc.Holes(), +t: Pa.Offer,
  +pl: {Pa.Path.fork(Fs.Prog.blocks(q), path, i, rs) == Some{Pa.Place{Fl.Frame{f, vs}, gs}} : Maybe<&2, Pa.Place>}, +of: {Pa.Place.offer(k, Fs.Prog.blocks(q), Pa.Place{Fl.Frame{f, vs}, gs}) == Some{t} : Maybe<&2, Pa.Offer>}, +g: Nt.Fn, +cut: Nv.Is.cut(q, g, t),
  +ws: Fl.Val, +y: Fl.Val, +fs: Ac.Fs(), a: Nc.Alike(gs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{y, ws}), w: Safe(Fs.Prog.blocks(q), On(Fs.Prog.blocks(q), f, ws, y, fs)), +m: Nat, +v: Fl.Val,
  +h: {Nv.Helper.at(~limits, q, g, t, m) == Ss.Call.step(Fs.Prog.blocks(Rf.Flow(~limits, q, Cu.End.call{})), Ss.Give.call(v, [Sa.Hook.frame()])) : Fl.Step}) -> Gives(k, Fs.Prog.blocks(q), t, f, ws, y, fs, v):
  both.gives(k, Fs.Prog.blocks(q), gs, t, f, ws, y, fs, v, known(k, Fs.Prog.blocks(q), path, i, rs, f, vs, gs, t, pl, of, ws, y, a), w,
    Ha.answer(~limits, q, ok, ap, path, i, rs, k, t, offer.of(k, Fs.Prog.blocks(q), path, i, rs, Pa.Place{Fl.Frame{f, vs}, gs}, t, pl, of), g, cut, m, v, h))

# With the limits of the targets, so that the solver sees them
# ------------------------------------------------------------

def never.wasm(+q: Fs.Prog, +ok: T(Fs.Prog.is_ok(q)), +ap: T(Ck.Apart(q)), +i: Tg.Bytes(), +rs: Bs(), +u: Pa.Offer, h: Nv.Real(q, i, rs, u), all: All(Fs.Prog.blocks(q), i, rs), +g: Nt.Fn, +cut: Nv.Is.cut(q, g, u), +m: Nat,
  w: {Nv.Helper.at(~Tune.limits(), q, g, u, m) == Fl.Step.wrong{} : Fl.Step}) -> Empty:
  never(~Tune.limits(), q, ok, ap, i, rs, u, h, all, g, cut, m, w)

def gives.wasm(+q: Fs.Prog, +ok: T(Fs.Prog.is_ok(q)), +ap: T(Ck.Apart(q)), +path: Pa.Path, +i: Tg.Bytes(), +rs: Bs(), +k: Nat, +f: Nt.Fn, +vs: Fl.Val, +gs: Nc.Holes(), +t: Pa.Offer,
  +pl: {Pa.Path.fork(Fs.Prog.blocks(q), path, i, rs) == Some{Pa.Place{Fl.Frame{f, vs}, gs}} : Maybe<&2, Pa.Place>}, +of: {Pa.Place.offer(k, Fs.Prog.blocks(q), Pa.Place{Fl.Frame{f, vs}, gs}) == Some{t} : Maybe<&2, Pa.Offer>}, +g: Nt.Fn, +cut: Nv.Is.cut(q, g, t),
  +ws: Fl.Val, +y: Fl.Val, +fs: Ac.Fs(), a: Nc.Alike(gs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{y, ws}), w: Safe(Fs.Prog.blocks(q), On(Fs.Prog.blocks(q), f, ws, y, fs)), +m: Nat, +v: Fl.Val,
  +h: {Nv.Helper.at(~Tune.limits(), q, g, t, m) == Ss.Call.step(Fs.Prog.blocks(Rf.Flow(~Tune.limits(), q, Cu.End.call{})), Ss.Give.call(v, [Sa.Hook.frame()])) : Fl.Step}) -> Gives(k, Fs.Prog.blocks(q), t, f, ws, y, fs, v):
  gives(~Tune.limits(), q, ok, ap, path, i, rs, k, f, vs, gs, t, pl, of, g, cut, ws, y, fs, a, w, m, v, h)

def never.spirv(+q: Fs.Prog, +ok: T(Fs.Prog.is_ok(q)), +ap: T(Ck.Apart(q)), +i: Tg.Bytes(), +rs: Bs(), +u: Pa.Offer, h: Nv.Real(q, i, rs, u), all: All(Fs.Prog.blocks(q), i, rs), +g: Nt.Fn, +cut: Nv.Is.cut(q, g, u), +m: Nat,
  w: {Nv.Helper.at(~Tuns.limits(), q, g, u, m) == Fl.Step.wrong{} : Fl.Step}) -> Empty:
  never(~Tuns.limits(), q, ok, ap, i, rs, u, h, all, g, cut, m, w)

def gives.spirv(+q: Fs.Prog, +ok: T(Fs.Prog.is_ok(q)), +ap: T(Ck.Apart(q)), +path: Pa.Path, +i: Tg.Bytes(), +rs: Bs(), +k: Nat, +f: Nt.Fn, +vs: Fl.Val, +gs: Nc.Holes(), +t: Pa.Offer,
  +pl: {Pa.Path.fork(Fs.Prog.blocks(q), path, i, rs) == Some{Pa.Place{Fl.Frame{f, vs}, gs}} : Maybe<&2, Pa.Place>}, +of: {Pa.Place.offer(k, Fs.Prog.blocks(q), Pa.Place{Fl.Frame{f, vs}, gs}) == Some{t} : Maybe<&2, Pa.Offer>}, +g: Nt.Fn, +cut: Nv.Is.cut(q, g, t),
  +ws: Fl.Val, +y: Fl.Val, +fs: Ac.Fs(), a: Nc.Alike(gs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{y, ws}), w: Safe(Fs.Prog.blocks(q), On(Fs.Prog.blocks(q), f, ws, y, fs)), +m: Nat, +v: Fl.Val,
  +h: {Nv.Helper.at(~Tuns.limits(), q, g, t, m) == Ss.Call.step(Fs.Prog.blocks(Rf.Flow(~Tuns.limits(), q, Cu.End.call{})), Ss.Give.call(v, [Sa.Hook.frame()])) : Fl.Step}) -> Gives(k, Fs.Prog.blocks(q), t, f, ws, y, fs, v):
  gives(~Tuns.limits(), q, ok, ap, path, i, rs, k, f, vs, gs, t, pl, of, g, cut, ws, y, fs, a, w, m, v, h)
