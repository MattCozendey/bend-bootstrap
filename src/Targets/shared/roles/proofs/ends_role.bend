# A helper ends
# =============
#
# q: a program, and Role: the blocks of its helper. The frame f with the values us has the cut g, and the run beside of the frame finds the call c. The program comes to c
# with some real values, and its run ends in b steps (Comes). FACT helper: then the helper of this cut ends in Time steps. This number depends only on b and on q.

import Base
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
import ../../../Wasm/tuning.bend as Tune
import ../cut.bend as Cu
import ./code_size.bend as Z
import ./cut_call.bend as Cl
import ./cut_ok.bend as Ck
import ./cut_quiet.bend as Q
import ./cut_real.bend as Cr
import ./cut_short.bend as Sh
import ./ends_call.bend as Ec
import ./ends_place.bend as E
import ./home_found.bend as Hf
import ./more_run.bend as M
import ./role_fine.bend as R
import ./steps_bound.bend as Sb
import ./valid_hook.bend as H
import ./value_flow.bend as V

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def MB() -> Data:
  Maybe<&2, Fl.Block>

def MC() -> Data:
  Maybe<&2, Fl.Code>

# The frame starts its cut
# ------------------------

def start.found(ok: Bool, +k: Nat, +bs: Z.Bs(), +cs: Z.Bs(), +n: Nat, +c: Fl.Code, +hs: Nc.Holes(), +v: Fl.Val, +c2: Fl.Code, +e: Cu.End, +b: Nc.Beside, +fs: Z.Fs(), +u: Q.In([0n], hs), +q: {Nat.is_eq(n, Fl.Val.length(v)) == ok : Bool},
  +t: {Cu.Code.cut(c, n, [0n], e) == Some{c2} : MC()}, h: {Nc.Beside.find(k, bs, Fl.Step.start(ok, c, v, Nil{}), hs) == Some{b} : Wa.MB()}) -> Sh.Found(cs, c2, v, e, b, Nil{}, fs):
  match ok:
    case True{}:
      Sh.found(k, bs, cs, c, [0n], hs, v, c2, e, b, Nil{}, fs, u, (%K.eq.nat(n, Fl.Val.length(v), q) : {Cu.Code.cut(c, _, [0n], e) == Some{c2} : MC()}; t), h)
    case False{}:
      Wa.not.found(Sh.Found(cs, c2, v, e, b, Nil{}, fs), Nc.Beside.find(k, bs, Fl.Step.wrong{}, hs), Nc.Beside.find(k, bs, Fl.Step.wrong{}, hs), b, {==}, Wa.find.wrong(k, bs, hs), h)

def frame.found(+k: Nat, +bs: Z.Bs(), +cs: Z.Bs(), +f: Nt.Fn, +g: Nt.Fn, +n: Nat, +c: Fl.Code, +vs: Fl.Val, +hs: Nc.Holes(), +x: Fl.Val, +c2: Fl.Code, +e: Cu.End, +b: Nc.Beside, +fs: Z.Fs(), +u: Q.In([0n], hs),
  +d: {Fl.Block.find(bs, f) == Some{Fl.Block{g, Fl.Way.frame{}, n, c}} : MB()}, +t: {Cu.Code.cut(c, n, [0n], e) == Some{c2} : MC()}, h: {Nc.Frame.beside(k, bs, hs, Fl.Frame{f, vs}, x) == Some{b} : Wa.MB()}) ->
  Sh.Found(cs, c2, Fl.Val.con{x, vs}, e, b, Nil{}, fs):
  start.found(Nat.is_eq(n, Fl.Val.length(Fl.Val.con{x, vs})), k, bs, cs, n, c, hs, Fl.Val.con{x, vs}, c2, e, b, fs, u, {==}, t,
    (%d : {Nc.Beside.find(k, bs, Fl.Step.enter(_, Fl.Way.frame{}, Fl.Val.con{x, vs}, Nil{}), hs) == Some{b} : Wa.MB()}; h))

# The blocks of a helper
# ----------------------

def Role(~limits: Cfg.Limits, +q: Fs.Prog) -> Z.Bs():
  Fs.Prog.blocks(R.Flow(~limits, q, Cu.End.call{}))

# the cuts and the hook
def Extra(q: Fs.Prog) -> Z.Bs():
  match q:
    case Fs.Prog{_, +ps}:
      Fs.Parts.blocks(Ck.Own(Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, Cu.End.call{})), [H.Hook.block(Cu.End.call{})]))

def role.is(~limits: Cfg.Limits, q: Fs.Prog) -> {M.More(Js.New(~limits, q), Extra(q)) == Role(~limits, q) : Z.Bs()}:
  match q:
    case Fs.Prog{+st, +ps}:
      +st2 = Sl.Home.blocks(~limits, st)
      +ps2 = Js.Parts.join(~limits, ps)
      +own = {Ck.Own(Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, Cu.End.call{})), [H.Hook.block(Cu.End.call{})]) : Ck.Pts()}
      Equal.sym(Z.Bs(), Ck.Raw(st2, Ck.And(ps2, own)), Ck.Cat(Ck.Raw(st2, ps2), Fs.Parts.blocks(own)), Ck.raw.more(st2, ps2, own))

# how many steps a helper needs, when the run of the program ends in b steps
def Few(~limits: Cfg.Limits, +q: Fs.Prog, +b: Nat) -> Nat:
  Sb.Few(~limits, q, b)

def Time(~limits: Cfg.Limits, +q: Fs.Prog, +b: Nat) -> Nat:
  Nat.add(Z.Blocks.size(Role(~limits, q)), 1n+Few(~limits, q, b))

def Room(~limits: Cfg.Limits, +q: Fs.Prog) -> Nat:
  Sb.Room(~limits, q)

def done.fine(+s: Fl.Step, +v: Fl.Val, h: {s == Fl.Step.done{v} : Fl.Step}) -> M.F(M.Step.is_wrong(s)):
  %Equal.sym(Fl.Step, s, Fl.Step.done{v}, h) : M.F(M.Step.is_wrong(_))
  {==}

# LEMMA: the run of the program from s ends in b steps, and that of a helper in Few
def role.ends(~limits: Cfg.Limits, +q: Fs.Prog, +ok: T(Fs.Prog.is_ok(q)), +b: Nat, +s: Fl.Step, +f: Z.Fits(s, Room(~limits, q)), en: E.Ends(b, Js.Raw(q), s)) -> E.Ends(Few(~limits, q, b), Role(~limits, q), s):
  (+v, +e) = en
  +n = {Sb.new(~limits, q, ok, s, Fl.Step.done{v}, ({==}, {==}), b, f, e) : {Fl.State.run(Few(~limits, q, b), Js.New(~limits, q), s) == Fl.Step.done{v} : Fl.Step}}
  (v, (%role.is(~limits, q) : {Fl.State.run(Few(~limits, q, b), _, s) == Fl.Step.done{v} : Fl.Step};
    Equal.trans(Fl.Step, Fl.State.run(Few(~limits, q, b), M.More(Js.New(~limits, q), Extra(q)), s), Fl.State.run(Few(~limits, q, b), Js.New(~limits, q), s), Fl.Step.done{v},
      Equal.sym(Fl.Step, Fl.State.run(Few(~limits, q, b), Js.New(~limits, q), s), Fl.State.run(Few(~limits, q, b), M.More(Js.New(~limits, q), Extra(q)), s),
        M.run(Few(~limits, q, b), Js.New(~limits, q), Extra(q), s)(done.fine(Fl.State.run(Few(~limits, q, b), Js.New(~limits, q), s), v, n))), n)))

# The program comes to the call
# -----------------------------

# as Real of ends_place.bend, and the code there is one of the program
def Comes(+b: Nat, +bs: Z.Bs(), +m: Nat, +c: Nc.Beside) -> Data:
  A.Ex(Nc.Beside, r => A.Ex(Z.Fs(), fs => K.P2(Wa.Like(c, r), K.P2(E.Ends(b, bs, Wa.Start(r, fs)), Z.Fits(Wa.Start(r, fs), m)))))

def real.at(+b: Nat, +bs: Z.Bs(), +m: Nat, +w: Z.Whole(bs, m), +c: Nc.Beside, +r: Nc.Beside, +fs: Z.Fs(), +s: Fl.Step, l: Wa.Like(c, r), +en: E.Ends(b, bs, s), +f: Z.Fits(s, m), h: Sigma<Nat, n => {Fl.State.run(n, bs, s) == Wa.Start(r, fs) : Fl.Step}>) -> Comes(b, bs, m, c):
  (+n, +e) = h
  (r, (fs, (l, (E.ends.at(n, b, bs, s, Wa.Start(r, fs), e, en), (%e : Z.Fits(_, m); Z.run.fits(n, bs, m, w, s, f))))))

def real.start(+b: Nat, +bs: Z.Bs(), +m: Nat, +w: Z.Whole(bs, m), +c: Nc.Beside, +r: Nc.Beside, +fs: Z.Fs(), +s: Fl.Step, -Y: Type, l: Wa.Like(c, r), +en: E.Ends(b, bs, s), +f: Z.Fits(s, m), h: Sigma<Nat, n => {Fl.State.run(n, bs, s) == Wa.Start(r, fs) : Fl.Step}> & Y) -> Comes(b, bs, m, c):
  (n0, _) = h
  real.at(b, bs, m, w, c, r, fs, s, l, en, f, n0)

# LEMMA
def comes(+k: Nat, +b: Nat, +bs: Z.Bs(), +m: Nat, +w: Z.Whole(bs, m), +hs: Nc.Holes(), +c: Nc.Beside, +f: Nt.Fn, +ws: Fl.Val, +x: Fl.Val, +fs: Z.Fs(), +en: E.Ends(b, bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, ws}, fs})), h: Cc.Ends(k, bs, hs, c, f, ws, x)) -> Comes(b, bs, m, c):
  match h:
    case Inl{Tuple{_, z}}:
      E.real.wrong(Comes(b, bs, m, c), b, bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, ws}, fs}), en, z(fs))
    case Inr{Tuple{+r, Tuple{_, Tuple{l, nd}}}}:
      real.start(b, bs, m, w, c, r, fs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, ws}, fs}), @+y: Fl.Val -> Nc.Beside.gives(bs, c, y) -> Sigma<Nat, n => {Fl.State.run(n, bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, ws}, fs})) == Fl.Step.ret(bs, y, Nc.Beside.frames(r, fs)) : Fl.Step}>,
        E.like.data(c, r, l), en, Z.ret.fits(bs, m, w, x, Con{Fl.Frame{f, ws}, fs}), nd(fs))

# The call in the helper
# ----------------------

def started.at(~limits: Cfg.Limits, +q: Fs.Prog, +ok: T(Fs.Prog.is_ok(q)), +hk: V.Has.hook(Role(~limits, q)), +b: Nat, +d: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +g: Nt.Fn, +vs: Fl.Val, +gs: Nc.Holes(), +js: Z.Fs(), +fr: Ac.Sees(d, hs), z: Nc.Beside, +fs: Z.Fs(),
  l: Wa.Like(Nc.Beside{d, e, hs, Fl.Frame{g, vs}, gs, js}, z), en: E.Ends(b, Js.Raw(q), Wa.Start(z, fs)), f: Z.Fits(Wa.Start(z, fs), Room(~limits, q))) -> Z.Over(Fl.State.run(1n+Few(~limits, q, b), Role(~limits, q), Wa.St(d, e, [V.Hook()]))):
  match z:
    case Nc.Beside{+d2, +u, +hs2, Fl.Frame{+h, +ws}, +gs2, +js2}:
      (+a1, (_, (_, (_, (s, _))))) = l
      Ec.hooked(Few(~limits, q, b), Role(~limits, q), hk, d, e, u, hs, fr, s, Fl.Frame{h, ws}, Wa.On(js2, fs),
        (%Equal.sym(Fl.Code, d, d2, a1) : E.Ends(Few(~limits, q, b), Role(~limits, q), Wa.St(_, u, Con{Fl.Frame{h, ws}, Wa.On(js2, fs)})); role.ends(~limits, q, ok, b, Wa.St(d2, u, Con{Fl.Frame{h, ws}, Wa.On(js2, fs)}), f, en)))

def started(~limits: Cfg.Limits, +q: Fs.Prog, +ok: T(Fs.Prog.is_ok(q)), +hk: V.Has.hook(Role(~limits, q)), +b: Nat, c: Nc.Beside, +fr: Cc.Free(c), h: Comes(b, Js.Raw(q), Room(~limits, q), c)) -> Ec.Started(Few(~limits, q, b), Role(~limits, q), c):
  match c:
    case Nc.Beside{+d, +e, +hs, Fl.Frame{+g, +vs}, +gs, +js}:
      (+z, (+fs, (l, (en, f)))) = h
      started.at(~limits, q, ok, hk, b, d, e, hs, g, vs, gs, js, fr, z, fs, l, en, f)

# The cut of the frame
# --------------------

def Cuts(q: Fs.Prog) -> Cr.Cuts():
  match q:
    case Fs.Prog{_, ps}:
      Cu.Parts.cuts(ps, 0n, Cu.End.call{})

def from(q: Fs.Prog, +ok: T(Fs.Prog.is_ok(q)), +x: Cu.Cut, h: Cr.Is.in(Cuts(q), x)) -> Cl.From(Js.Raw(q), x):
  match q:
    case Fs.Prog{+st, +ps}:
      Cl.from(st, ps, ok, x, h)

def found(q: Fs.Prog, +cs: Z.Bs(), +x: Cu.Cut, f: Hf.Founds(Cu.Cuts.blocks(R.Prog.cuts(q, Cu.End.call{})), cs), h: Cr.Is.in(Cuts(q), x)) -> Hf.Found(cs, Cl.Cut.block(x)):
  match q:
    case Fs.Prog{+st, +ps}:
      Cl.found(Cu.Parts.cuts(ps, 0n, Cu.End.call{}), cs, x, f, h)

def Started(~limits: Cfg.Limits, +q: Fs.Prog, +b: Nat, +g: Nt.Fn, +us: Fl.Val, +x: Fl.Val) -> Data:
  Z.Over(Fl.State.run(Time(~limits, q, b), Role(~limits, q), Fl.Step.app(Role(~limits, q), False{}, Fl.Val.fun{g, us}, x, [V.Hook()])))

# w, l, r: the way, the number of values and the code of the block of the cut
def with.block(~limits: Cfg.Limits, +q: Fs.Prog, +b: Nat, +f: Nt.Fn, +g: Nt.Fn, +us: Fl.Val, +x: Fl.Val, +k: Nat, +hs: Nc.Holes(), +i: Q.In([0n], hs), +c: Nc.Beside, +p: {Nc.Frame.beside(k, Js.Raw(q), hs, Fl.Frame{f, us}, x) == Some{c} : Wa.MB()},
  +o: Ec.Started(Few(~limits, q, b), Role(~limits, q), c), +n: Nat, +w: Fl.Way, +l: Nat, +r: Fl.Code, +a: {Fl.Block.find(Role(~limits, q), g) == Some{Fl.Block{g, w, l, r}} : MB()},
  h: A.Ex(Fl.Code, d => K.P2({Fl.Block.find(Js.Raw(q), f) == Some{Fl.Block{f, Fl.Way.frame{}, n, d}} : MB()}, K.P2({Cu.Code.cut(d, n, [0n], Cu.End.call{}) == Some{r} : MC()}, K.P2({w == Fl.Way.fun{False{}} : Fl.Way}, {l == n : Nat}))))) -> Started(~limits, q, b, g, us, x):
  (+d, (+e1, (+e2, (+e3, _)))) = h
  Ec.app(Few(~limits, q, b), Z.Blocks.size(Role(~limits, q)), Role(~limits, q), K.le.refl(Z.Blocks.size(Role(~limits, q))), g, l, r, us, x, c, (%e3 : {Fl.Block.find(Role(~limits, q), g) == Some{Fl.Block{g, _, l, r}} : MB()}; a),
    frame.found(k, Js.Raw(q), Role(~limits, q), f, f, n, d, us, hs, x, r, Cu.End.call{}, c, [V.Hook()], i, e1, e2, p), o)

def with.cut(~limits: Cfg.Limits, +q: Fs.Prog, +b: Nat, +f: Nt.Fn, +g: Nt.Fn, +us: Fl.Val, +x: Fl.Val, +k: Nat, +hs: Nc.Holes(), +i: Q.In([0n], hs), +c: Nc.Beside, +p: {Nc.Frame.beside(k, Js.Raw(q), hs, Fl.Frame{f, us}, x) == Some{c} : Wa.MB()},
  +o: Ec.Started(Few(~limits, q, b), Role(~limits, q), c), z: Cu.Cut, +j: Nat, +nm: Cr.Names(z, f, g, j), +fm: Cl.From(Js.Raw(q), z), +fd: Hf.Found(Role(~limits, q), Cl.Cut.block(z))) -> Started(~limits, q, b, g, us, x):
  match z:
    case Cu.Cut{+f0, +n, +m, Fl.Block{+g0, +w, +l, +r}}:
      (+e1, (+e2, _)) = nm
      with.block(~limits, q, b, f, g, us, x, k, hs, i, c, p, o, n, w, l, r, (%e2 : {Fl.Block.find(Role(~limits, q), _) == Some{Fl.Block{_, w, l, r}} : MB()}; fd),
        (%e1 : A.Ex(Fl.Code, d => K.P2({Fl.Block.find(Js.Raw(q), _) == Some{Fl.Block{_, Fl.Way.frame{}, n, d}} : MB()}, K.P2({Cu.Code.cut(d, n, [0n], Cu.End.call{}) == Some{r} : MC()}, K.P2({w == Fl.Way.fun{False{}} : Fl.Way}, {l == n : Nat})))); fm))

def with.some(~limits: Cfg.Limits, +q: Fs.Prog, +ok: T(Fs.Prog.is_ok(q)), +b: Nat, +f: Nt.Fn, +g: Nt.Fn, +us: Fl.Val, +x: Fl.Val, +k: Nat, +hs: Nc.Holes(), +i: Q.In([0n], hs), +c: Nc.Beside, +p: {Nc.Frame.beside(k, Js.Raw(q), hs, Fl.Frame{f, us}, x) == Some{c} : Wa.MB()},
  +o: Ec.Started(Few(~limits, q, b), Role(~limits, q), c), +fs: Hf.Founds(Cu.Cuts.blocks(R.Prog.cuts(q, Cu.End.call{})), Role(~limits, q)), +j: Nat, h: A.Ex(Cu.Cut, z => K.P2(Cr.Is.in(Cuts(q), z), Cr.Names(z, f, g, j)))) -> Started(~limits, q, b, g, us, x):
  (+z, (+a, nm)) = h
  with.cut(~limits, q, b, f, g, us, x, k, hs, i, c, p, o, z, j, nm, from(q, ok, z, a), found(q, Role(~limits, q), z, fs, a))

def with.role(~limits: Cfg.Limits, +q: Fs.Prog, +ok: T(Fs.Prog.is_ok(q)), +b: Nat, +f: Nt.Fn, +g: Nt.Fn, +us: Fl.Val, +x: Fl.Val, +k: Nat, +hs: Nc.Holes(), +i: Q.In([0n], hs), +c: Nc.Beside, +p: {Nc.Frame.beside(k, Js.Raw(q), hs, Fl.Frame{f, us}, x) == Some{c} : Wa.MB()},
  +r: Comes(b, Js.Raw(q), Room(~limits, q), c), +j: Nat, h: A.Ex(Cu.Cut, z => K.P2(Cr.Is.in(Cuts(q), z), Cr.Names(z, f, g, j))), has: R.Prog.has(q, Cu.End.call{}, Role(~limits, q))) -> Started(~limits, q, b, g, us, x):
  (+fs, (+hk, _)) = has
  with.some(~limits, q, ok, b, f, g, us, x, k, hs, i, c, p, started(~limits, q, ok, hk, b, c, Cc.find.free(k, Js.Raw(q), Fl.Step.ret(Js.Raw(q), x, [Fl.Frame{f, us}]), hs, c, p), r), fs, j, h)

# FACT
def helper(~limits: Cfg.Limits, +q: Fs.Prog, +ok: T(Fs.Prog.is_ok(q)), +ap: T(Ck.Apart(q)), +b: Nat, +f: Nt.Fn, +g: Nt.Fn, +us: Fl.Val, +x: Fl.Val, +k: Nat, +hs: Nc.Holes(), +i: Q.In([0n], hs), +c: Nc.Beside,
  +p: {Nc.Frame.beside(k, Js.Raw(q), hs, Fl.Frame{f, us}, x) == Some{c} : Wa.MB()}, +r: Comes(b, Js.Raw(q), Room(~limits, q), c), +j: Nat, h: A.Ex(Cu.Cut, z => K.P2(Cr.Is.in(Cuts(q), z), Cr.Names(z, f, g, j)))) -> Started(~limits, q, b, g, us, x):
  with.role(~limits, q, ok, b, f, g, us, x, k, hs, i, c, p, r, j, h, R.has(~limits, q, Cu.End.call{}, R.flow(~limits, q, Cu.End.call{}, ok, ap)))

def helper.wasm(+q: Fs.Prog, +ok: T(Fs.Prog.is_ok(q)), +ap: T(Ck.Apart(q)), +b: Nat, +f: Nt.Fn, +g: Nt.Fn, +us: Fl.Val, +x: Fl.Val, +k: Nat, +hs: Nc.Holes(), +i: Q.In([0n], hs), +c: Nc.Beside,
  +p: {Nc.Frame.beside(k, Js.Raw(q), hs, Fl.Frame{f, us}, x) == Some{c} : Wa.MB()}, +r: Comes(b, Js.Raw(q), Room(~Tune.limits(), q), c), +j: Nat, h: A.Ex(Cu.Cut, z => K.P2(Cr.Is.in(Cuts(q), z), Cr.Names(z, f, g, j)))) -> Started(~Tune.limits(), q, b, g, us, x):
  helper(~Tune.limits(), q, ok, ap, b, f, g, us, x, k, hs, i, c, p, r, j, h)
