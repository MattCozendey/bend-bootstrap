# Drive: a frame that K had gets a value
# ======================================
#
# K had the frames of the program, and with types it goes on from each of its frames (../../Naive/proofs/way_after.bend). FACT gift: so the
# program goes on from its frame f, with a type or with a list of types, beside the run of K that starts there.

import Base
import ../../shared.bend as Cfg
import ../../../Shared/proofs/kit.bend as Kp
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../../Targets/Spirv/tuning.bend as Tus
import ../../../Targets/Wasm/tuning.bend as Tune
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Code/proofs/fate.bend as Pf
import ../../Code/proofs/kinds.bend as Ki
import ../../Code/proofs/whole.bend as W
import ../../Naive/impl.bend as Nv
import ../../Naive/spec.bend as Sp
import ../../Naive/proofs/kit.bend as Nk
import ../../Naive/proofs/kept_frames.bend as Kf
import ../../Naive/proofs/way.bend as Wy
import ../../Naive/proofs/way_after.bend as Wf
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Build/program.bend as Bp
import ../../Build/proofs/whole.bend as Bw
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_kit.bend as K
import ./tab_nat.bend as Tn
import ./tab_spec.bend as T
import ./run.bend as N
import ./run_kit.bend as Rk
import ./run_long.bend as L
import ./run_pos.bend as Ps
import ./run_sane.bend as Rs
import ./run_spec.bend as S
import ./run_takes.bend as Tk
import ./prog_homes.bend as H
import ./prog_within.bend as Pw
import ./code_kit.bend as Ck
import ./step_enter.bend as En
import ./step_ret.bend as Sr
import ./waits_whole.bend as Ww
import ./live.bend as Lv
import ./live_next.bend as Ln
import ./live_walk.bend as Lw

def Kfs() -> Data:
  List<&2, Cd.Frame>

def MK() -> Data:
  Maybe<&2, Kfs()>

def Ap(+a: Kfs(), +b: Kfs()) -> Kfs():
  List.append(&2, Cd.Frame, a, b)

# The frames of K below a frame
# -----------------------------

def on.up(-a: Kfs(), -b: Kfs(), +c: Kfs(), h: Rk.On(a, b), g: Rk.On(b, c)) -> Rk.On(a, c):
  (+s, e) = h
  (+t, f) = g
  (Ap(s, t), Equal.trans(Kfs(), a, Ap(s, b), Ap(Ap(s, t), c), e, Equal.trans(Kfs(), Ap(s, b), Ap(s, Ap(t, c)), Ap(Ap(s, t), c), Equal.cong(Kfs(), Kfs(), z => Ap(s, z), b, Ap(t, c), f), Pf.app.app(s, t, c))))

def when.fx(ok: Bool, -v: Unit -> MK(), -kf: Kfs(), h: Ps.Fx(v(Unit{}), kf)) -> Ps.Fx(D.Frame.when(ok, v), kf):
  match ok:
    case True{}:
      h
    case False{}:
      Unit{}

def holds.fx(m: MK(), +ys: Cd.Val, +kf: Kfs(), h: Ps.Fx(m, kf)) -> Ps.Fx(D.Holds.frames(m, ys, kf), kf):
  match m:
    case Some{+gs}:
      when.fx(Nat.is_le(2n+Nat.add(D.Held.size(ys), Sp.Frames.words(kf)), Sp.Frames.words(gs)), u => Some{gs}, kf, h)
    case None{}:
      Unit{}

def body.fx(b: Dr.Body, +kd: List<&2, Cd.Def>, +r: D.Rho(), +kf: Kfs()) -> Ps.Fx(D.Frame.den.body(b, kd, r, kf), kf):
  match b:
    case Dr.Body.frs{+fs}:
      Ps.frs.fx(fs, kd, r, kf)
    case Dr.Body.fun{_, _}:
      Unit{}
    case Dr.Body.pap{_, _, _}:
      Unit{}
    case Dr.Body.args{_, _}:
      Unit{}
    case Dr.Body.go{_, _, _, _}:
      Unit{}

# the frames gs of a frame, on those of the others
def Below(-m: MK(), -gs: Kfs()) -> Data:
  Sigma<&2, &2, Kfs(), kf => R.P2({m == Some{kf} : MK()}, Rk.On(gs, kf))>

def some.fx(-m: MK(), -gs: Kfs(), -kf: Kfs(), e: {m == Some{gs} : MK()}, h: Ps.Fx(m, kf)) -> Rk.On(gs, kf):
  (%e : Ps.Fx(_, kf); h : Ps.Fx(Some{gs}, kf))

def frame.split(t: Maybe<&2, Dr.Tpl>, xs: Maybe<&2, Cd.Val>, m: MK(), +kd: List<&2, Cd.Def>, +l: D.Fit, +vs: Fl.Val, -gs: Kfs(), e: {D.Frame.den(t, kd, l, vs, xs, m) == Some{gs} : MK()}) -> Below(m, gs):
  match t xs m:
    case Some{Dr.Tpl{Fl.Way.frame{}, +b, +t2, _}} Some{+ys} Some{+kf}:
      (kf, ({==}, some.fx(D.Frame.when(Bool.and(D.Vals.fit(l, ys), D.Tab.fits(True{}, t2, Fl.Val.con{Fl.Val.nil{}, vs})), u => D.Holds.frames(D.Frame.den.body(b, kd, D.Tab.eval(kd, t2, Con{None{}, D.Rho.of(ys)}), kf), ys, kf)), gs, kf, e,
        when.fx(Bool.and(D.Vals.fit(l, ys), D.Tab.fits(True{}, t2, Fl.Val.con{Fl.Val.nil{}, vs})), u => D.Holds.frames(D.Frame.den.body(b, kd, D.Tab.eval(kd, t2, Con{None{}, D.Rho.of(ys)}), kf), ys, kf), kf,
          holds.fx(D.Frame.den.body(b, kd, D.Tab.eval(kd, t2, Con{None{}, D.Rho.of(ys)}), kf), ys, kf, body.fx(b, kd, D.Tab.eval(kd, t2, Con{None{}, D.Rho.of(ys)}), kf))))))
    case Some{Dr.Tpl{Fl.Way.frame{}, _, _, _}} Some{_} None{}:
      K.none.some(Kfs(), Below(None{}, gs), gs, e)
    case Some{Dr.Tpl{Fl.Way.frame{}, _, _, _}} None{} _:
      K.none.some(Kfs(), Below(m, gs), gs, e)
    case Some{Dr.Tpl{Fl.Way.run{}, _, _, _}} _ _:
      K.none.some(Kfs(), Below(m, gs), gs, e)
    case Some{Dr.Tpl{Fl.Way.fun{_}, _, _, _}} _ _:
      K.none.some(Kfs(), Below(m, gs), gs, e)
    case Some{Dr.Tpl{Fl.Way.exp{}, _, _, _}} _ _:
      K.none.some(Kfs(), Below(m, gs), gs, e)
    case None{} _ _:
      K.none.some(Kfs(), Below(m, gs), gs, e)

# what is known of the frames f, fs below others that are kf in K
def Part(-E: D.Env, -f: Fl.Frame, -fs: Lw.Frs(), -kf: Kfs()) -> Data:
  Sigma<&2, &2, Kfs(), gs => Sigma<&2, &2, Bool, g => R.P3({D.Stack.den(E, Con{f, fs}) == Some{gs} : MK()}, Rk.On(kf, gs), R.True(N.Stack.takes(E, Con{f, fs}, g)))>>

def part.up(-E: D.Env, -f: Fl.Frame, -fs: Lw.Frs(), -kf: Kfs(), -hs: Kfs(), o: Rk.On(kf, hs), h: Part(E, f, fs, hs)) -> Part(E, f, fs, kf):
  (+gs, (+g, (d, (o2, t)))) = h
  (gs, (g, (d, (on.up(kf, hs, gs, o, o2), t))))

def below.part(-E: D.Env, -f: Fl.Frame, -fs: Lw.Frs(), -kf: Kfs(), -m: MK(), b: Below(m, kf), h: @+hs: Kfs() -> @d: {m == Some{hs} : MK()} -> Part(E, f, fs, hs)) -> Part(E, f, fs, kf):
  (+hs, (d, o)) = b
  part.up(E, f, fs, kf, hs, o, h(hs)(d))

def stack.part(top: Lw.Frs(), +E: D.Env, +f: Fl.Frame, +fs: Lw.Frs(), +kf: Kfs(), +g: Bool, +d: {D.Stack.den(E, List.append(&2, Fl.Frame, top, Con{f, fs})) == Some{kf} : MK()}, t: R.True(N.Stack.takes(E, List.append(&2, Fl.Frame, top, Con{f, fs}), g))) -> Part(E, f, fs, kf):
  match top:
    case Nil{}:
      (kf, (g, (d, ((Nil{}, {==}), t))))
    case Con{Fl.Frame{+h, +vs}, +rest}:
      +r = List.append(&2, Fl.Frame, rest, Con{f, fs})
      below.part(E, f, fs, kf, D.Stack.den(E, r), frame.split(D.Spec.at(E, h), D.Val.den(E, vs), D.Stack.den(E, r), D.Env.defs(E), D.Fn.gets(E, h), vs, kf, d),
        +hs => d2 => stack.part(rest, E, f, fs, hs, N.Fn.gives(E, h), d2, Tk.rest(E, h, vs, r, g, t)))

# The gift in the program
# -----------------------

def Lst(n: Nat) -> Fl.Val:
  match n:
    case 0n:
      Fl.Val.con{Fl.Val.opq{}, Fl.Val.nil{}}
    case 1n+p:
      Fl.Val.con{Fl.Val.opq{}, Lst(p)}

def Val(g: Kf.Gift) -> Fl.Val:
  match g:
    case Kf.Gift.term{}:
      Fl.Val.opq{}
    case Kf.Gift.list{n}:
      Lst(n)

def con.den(-a: Maybe<&2, Cd.Val>, -b: Maybe<&2, Cd.Val>, -y: Cd.Val, -z: Cd.Val, e: {a == Some{y} : Maybe<&2, Cd.Val>}, f: {b == Some{z} : Maybe<&2, Cd.Val>}) -> {Cd.Atom.vals.con(a, b) == Some{Cd.Val.con{y, z}} : Maybe<&2, Cd.Val>}:
  %Equal.sym(Maybe<&2, Cd.Val>, a, Some{y}, e) : {Cd.Atom.vals.con(_, b) == Some{Cd.Val.con{y, z}} : Maybe<&2, Cd.Val>}
  %Equal.sym(Maybe<&2, Cd.Val>, b, Some{z}, f) : {Cd.Atom.vals.con(Some{y}, _) == Some{Cd.Val.con{y, z}} : Maybe<&2, Cd.Val>}
  {==}

def lst.den(n: Nat, +E: D.Env) -> R.Is(D.Val.den(E, Lst(n)), Kf.Types(n)):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      con.den(Some{Cd.Val.opq{}}, D.Val.den(E, Lst(p)), Cd.Val.opq{}, Kf.Types(p), {==}, lst.den(p, E))

def val.den(g: Kf.Gift, +E: D.Env) -> R.Is(D.Val.den(E, Val(g)), Kf.Gift.val(g)):
  match g:
    case Kf.Gift.term{}:
      {==}
    case Kf.Gift.list{+n}:
      lst.den(n, E)

def lst.terms(n: Nat) -> R.True(Ks.Val.are_terms(Kf.Types(n))):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      lst.terms(p)

def lst.long(n: Nat) -> R.True(D.Val.fits(1n, Kf.Types(n))):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      lst.terms(p)

def val.fits(g: Kf.Gift) -> R.True(D.Val.fits(D.Fit.sort(Kf.Gift.is_list(g)), Kf.Gift.val(g))):
  match g:
    case Kf.Gift.term{}:
      {==}
    case Kf.Gift.list{+n}:
      lst.long(n)

def lst.in(n: Nat, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>) -> R.True(H.Val.in(Lst(n), bk, ps)):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      lst.in(p, bk, ps)

def val.in(g: Kf.Gift, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>) -> R.True(H.Val.in(Val(g), bk, ps)):
  match g:
    case Kf.Gift.term{}:
      {==}
    case Kf.Gift.list{+n}:
      lst.in(n, bk, ps)

def lst.whole(n: Nat) -> {W.Val.all(Kf.Types(n)) == Kf.Types(n) : Cd.Val}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Cd.Val, Cd.Val, z => Cd.Val.con{Cd.Val.opq{}, z}, W.Val.all(Kf.Types(p)), Kf.Types(p), lst.whole(p))

def val.whole(g: Kf.Gift) -> {W.Val.all(Kf.Gift.val(g)) == Kf.Gift.val(g) : Cd.Val}:
  match g:
    case Kf.Gift.term{}:
      {==}
    case Kf.Gift.list{+n}:
      lst.whole(n)

# K had a frame there
# -------------------

# some gift for what the frame f waits for
def dummy(w: Bool) -> Kf.Gift:
  match w:
    case True{}:
      Kf.Gift.list{0n}
    case False{}:
      Kf.Gift.term{}

def dummy.is(w: Bool) -> {Kf.Gift.is_list(dummy(w)) == w : Bool}:
  match w:
    case True{}:
      {==}
    case False{}:
      {==}

def gift.fits(+g: Kf.Gift, -w: Bool, e: {Kf.Gift.is_list(g) == w : Bool}) -> R.True(D.Val.fits(D.Fit.sort(w), Kf.Gift.val(g))):
  %e : R.True(D.Val.fits(D.Fit.sort(_), Kf.Gift.val(g)))
  val.fits(g)

def starts(+E: D.Env, +f: Nt.Fn, +vs: Fl.Val, +fs: Lw.Frs(), +gs: Kfs(), d: {D.Stack.den(E, Con{Fl.Frame{f, vs}, fs}) == Some{gs} : MK()}, +g: Kf.Gift, e: {Kf.Gift.is_list(g) == N.Fn.waits(E, f) : Bool}) -> Sr.Starts(E, f, Fl.Val.con{Val(g), vs}, fs, Kf.Gift.val(g), gs):
  T.ret.starts(E, f, vs, fs, gs, d, Val(g), Kf.Gift.val(g), val.den(g, E), gift.fits(g, N.Fn.waits(E, f), e))

def is_none(gs: Kfs()) -> Bool:
  match gs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def ret.none(gs: Kfs(), -u: Cd.Val, -kf: Kfs(), h: Ps.Nx(Some{Cd.Step.ret(u, gs)}, kf)) -> {is_none(gs) == False{} : Bool}:
  match gs:
    case Nil{}:
      K.ff({True{} == False{} : Bool}, h)
    case Con{_, _}:
      {==}

def starts.some(+E: D.Env, +f: Nt.Fn, +env: Fl.Val, -fs: Lw.Frs(), -u: Cd.Val, +gs: Kfs(), h: Sr.Starts(E, f, env, fs, u, gs)) -> {is_none(gs) == False{} : Bool}:
  (+t, (+kf, (_, (_, (_, (_, (pos, _))))))) = h
  ret.none(gs, u, kf, (%pos : Ps.Nx(_, kf); Ps.pos.nx(D.Fn.gets(E, f), t, E, env, kf)))

# The run of K from a frame
# -------------------------

def Fw(b: Bool, fs: Kfs()) -> Kfs():
  match b:
    case True{}:
      W.Frames.whole(fs)
    case False{}:
      fs

# K goes on with g for its frame f, and with types; f waits for a list when g is one
def Kgift(+ds: List<&2, Bk.Def>, -g: Kf.Gift, -f: Cd.Frame, -fs: Kfs()) -> Data:
  R.P2(N.Typed(ds, Cd.Step.ret(Kf.Gift.val(g), Con{f, fs})), {D.Top.waits(Con{f, fs}) == Kf.Gift.is_list(g) : Bool})

# so does the code of the whole book (b) from its frames gs
def Goes(+ds: List<&2, Bk.Def>, -b: Bool, -gs: Kfs()) -> Data:
  Sigma<&2, &2, Kf.Gift, g => Sigma<&2, &2, Cd.Frame, f => Sigma<&2, &2, Kfs(), fs => R.P2(Kgift(ds, g, f, fs), {Fw(b, Con{f, fs}) == gs : Kfs()})>>>

def goes.of(+ds: List<&2, Bk.Def>, -b: Bool, -gs: Kfs(), +f: Cd.Frame, +fs: Kfs(), h: Wy.Got(ds, f, fs), e: {Fw(b, Con{f, fs}) == gs : Kfs()}) -> Goes(ds, b, gs):
  (+g, (n, (w, l))) = h
  (g, (f, (fs, (((n, w), l), e))))

# the frames that the call of a state makes, in the code of the whole book
def after.rest(b: Bool, m: Maybe<&2, Cd.Val>, +fs: Kfs()) -> {W.Frames.whole(Nk.After.rest(b, m, fs)) == Nk.After.rest(b, W.Mb.all(m), W.Frames.whole(fs)) : Kfs()}:
  match m:
    case None{}:
      {==}
    case Some{Cd.Val.con{Cd.Val.lab{_}, Cd.Val.con{_, +r}}}:
      W.apply.rest(b, r, fs)
    case Some{Cd.Val.lab{_}}:
      {==}
    case Some{Cd.Val.nil{}}:
      {==}
    case Some{Cd.Val.rfl{}}:
      {==}
    case Some{Cd.Val.opq{}}:
      {==}
    case Some{Cd.Val.tup{_, _, _}}:
      {==}
    case Some{Cd.Val.fun{_, _, _}}:
      {==}
    case Some{Cd.Val.exp{_, _}}:
      {==}
    case Some{Cd.Val.pap{_, _, _}}:
      {==}
    case Some{Cd.Val.con{Cd.Val.nil{}, _}}:
      {==}
    case Some{Cd.Val.con{Cd.Val.con{_, _}, _}}:
      {==}
    case Some{Cd.Val.con{Cd.Val.rfl{}, _}}:
      {==}
    case Some{Cd.Val.con{Cd.Val.opq{}, _}}:
      {==}
    case Some{Cd.Val.con{Cd.Val.tup{_, _, _}, _}}:
      {==}
    case Some{Cd.Val.con{Cd.Val.fun{_, _, _}, _}}:
      {==}
    case Some{Cd.Val.con{Cd.Val.exp{_, _}, _}}:
      {==}
    case Some{Cd.Val.con{Cd.Val.pap{_, _, _}, _}}:
      {==}
    case Some{Cd.Val.con{Cd.Val.lab{_}, Cd.Val.nil{}}}:
      {==}
    case Some{Cd.Val.con{Cd.Val.lab{_}, Cd.Val.lab{_}}}:
      {==}
    case Some{Cd.Val.con{Cd.Val.lab{_}, Cd.Val.rfl{}}}:
      {==}
    case Some{Cd.Val.con{Cd.Val.lab{_}, Cd.Val.opq{}}}:
      {==}
    case Some{Cd.Val.con{Cd.Val.lab{_}, Cd.Val.tup{_, _, _}}}:
      {==}
    case Some{Cd.Val.con{Cd.Val.lab{_}, Cd.Val.fun{_, _, _}}}:
      {==}
    case Some{Cd.Val.con{Cd.Val.lab{_}, Cd.Val.exp{_, _}}}:
      {==}
    case Some{Cd.Val.con{Cd.Val.lab{_}, Cd.Val.pap{_, _, _}}}:
      {==}

def after.whole(t: Cd.State, +kd: List<&2, Cd.Def>) -> {Nk.State.after(W.Defs.whole(kd), W.State.whole(t)) == W.Frames.whole(Nk.State.after(kd, t)) : Kfs()}:
  match t:
    case Cd.State{Cd.Code.apply{+b, _, +p}, +e, +fs}:
      %W.atom(kd, e, p) : {Nk.After.rest(b, _, W.Frames.whole(fs)) == W.Frames.whole(Nk.After.rest(b, Cd.Atom.val(kd, e, p), fs)) : Kfs()}
      Equal.sym(Kfs(), W.Frames.whole(Nk.After.rest(b, Cd.Atom.val(kd, e, p), fs)), Nk.After.rest(b, W.Mb.all(Cd.Atom.val(kd, e, p)), W.Frames.whole(fs)), after.rest(b, Cd.Atom.val(kd, e, p), fs))
    case Cd.State{Cd.Code.ret{_}, _, _}:
      {==}
    case Cd.State{Cd.Code.lit{_}, _, _}:
      {==}
    case Cd.State{Cd.Code.eval{_}, _, _}:
      {==}
    case Cd.State{Cd.Code.app{_, _, _}, _, _}:
      {==}
    case Cd.State{Cd.Code.call{_, _}, _, _}:
      {==}
    case Cd.State{Cd.Code.jump{_}, _, _}:
      {==}
    case Cd.State{Cd.Code.push{_, _, _}, _, _}:
      {==}
    case Cd.State{Cd.Code.tup{_, _, _, _}, _, _}:
      {==}
    case Cd.State{Cd.Code.con{_, _, _}, _, _}:
      {==}
    case Cd.State{Cd.Code.clo{_, _, _, _}, _, _}:
      {==}
    case Cd.State{Cd.Code.exp{_, _, _}, _, _}:
      {==}
    case Cd.State{Cd.Code.pap{_, _, _, _}, _, _}:
      {==}
    case Cd.State{Cd.Code.open{_, _}, _, _}:
      {==}
    case Cd.State{Cd.Code.split{_, _, _}, _, _}:
      {==}
    case Cd.State{Cd.Code.unpair{_, _}, _, _}:
      {==}
    case Cd.State{Cd.Code.data{_, _}, _, _}:
      {==}
    case Cd.State{Cd.Code.mat{_, _, _, _}, _, _}:
      {==}
    case Cd.State{Cd.Code.case{_, _, _, _, _}, _, _}:
      {==}
    case Cd.State{Cd.Code.rfl{_, _}, _, _}:
      {==}
    case Cd.State{Cd.Code.min{_, _}, _, _}:
      {==}
    case Cd.State{Cd.Code.cut{_, _}, _, _}:
      {==}
    case Cd.State{Cd.Code.more{_, _, _}, _, _}:
      {==}
    case Cd.State{Cd.Code.stuck{}, _, _}:
      {==}

# a step of the whole code is a state only when the step is
def Same(-r: Cd.Step, -t: Cd.State) -> Data:
  Sigma<&2, &2, Cd.State, t0 => R.P2({r == Cd.Step.next{t0} : Cd.Step}, {W.State.whole(t0) == t : Cd.State})>

def is_next(s: Cd.Step) -> Bool:
  match s:
    case Cd.Step.next{_}:
      True{}
    case _:
      False{}

def state(s: Cd.Step, z: Cd.State) -> Cd.State:
  match s:
    case Cd.Step.next{t}:
      t
    case _:
      z

def same.of(r: Cd.Step, +t: Cd.State, e: {W.Step.whole(r) == Cd.Step.next{t} : Cd.Step}) -> Same(r, t):
  match r:
    case Cd.Step.next{+t0}:
      (t0, ({==}, Equal.cong(Cd.Step, Cd.State, z => state(z, t), Cd.Step.next{W.State.whole(t0)}, Cd.Step.next{t}, e)))
    case Cd.Step.done{+v}:
      K.ff(Same(Cd.Step.done{v}, t), (%e : {False{} == is_next(_) : Bool}; {==}))
    case Cd.Step.stuck{}:
      K.ff(Same(Cd.Step.stuck{}, t), (%e : {False{} == is_next(_) : Bool}; {==}))
    case Cd.Step.wrong{}:
      K.ff(Same(Cd.Step.wrong{}, t), (%e : {False{} == is_next(_) : Bool}; {==}))

# the frames l0 of the whole code, below others, come from frames below others
def Cut(-l: Kfs(), -gs: Kfs()) -> Data:
  Sigma<&2, &2, Kfs(), top => Sigma<&2, &2, Cd.Frame, f => Sigma<&2, &2, Kfs(), fs => R.P2({l == Ap(top, Con{f, fs}) : Kfs()}, {W.Frames.whole(Con{f, fs}) == gs : Kfs()})>>>

def cut.con(+h: Cd.Frame, -l: Kfs(), -gs: Kfs(), c: Cut(l, gs)) -> Cut(Con{h, l}, gs):
  (+top, (+f, (+fs, (e, k)))) = c
  (Con{h, top}, (f, (fs, (Equal.cong(Kfs(), Kfs(), z => Con{h, z}, l, Ap(top, Con{f, fs}), e), k))))

def tl(fs: Kfs()) -> Kfs():
  match fs:
    case Con{_, r}:
      r
    case Nil{}:
      Nil{}

def cut.of(l: Kfs(), top: Kfs(), +f: Cd.Frame, +fs: Kfs(), e: {W.Frames.whole(l) == Ap(top, Con{f, fs}) : Kfs()}) -> Cut(l, Con{f, fs}):
  match l top:
    case Nil{} Nil{}:
      K.ft(Cut(Nil{}, Con{f, fs}), Equal.cong(Kfs(), Bool, z => is_none(z), Nil{}, Con{f, fs}, e))
    case Nil{} Con{+g, +r}:
      K.ft(Cut(Nil{}, Con{f, fs}), Equal.cong(Kfs(), Bool, z => is_none(z), Nil{}, Con{g, Ap(r, Con{f, fs})}, e))
    case Con{+h, +l0} Nil{}:
      (Nil{}, (h, (l0, ({==}, e))))
    case Con{Cd.Frame{+c, +vs}, +l0} Con{+g, +r}:
      cut.con(Cd.Frame{c, vs}, l0, Con{f, fs}, cut.of(l0, r, f, fs, Equal.cong(Kfs(), Kfs(), z => tl(z), W.Frames.whole(Con{Cd.Frame{c, vs}, l0}), Con{g, Ap(r, Con{f, fs})}, e)))

def plain.goes(+ds: List<&2, Bk.Def>, +s: Cd.Step, w: N.Typed(ds, s), +m: Nat, +t: Cd.State, +top: Kfs(), +f: Cd.Frame, +fs: Kfs(), at: {Cd.State.run(m, Nv.Book.code(ds), s) == Cd.Step.next{t} : Cd.Step}, a: {Nk.State.after(Nv.Book.code(ds), t) == Ap(top, Con{f, fs}) : Kfs()}) -> Goes(ds, False{}, Con{f, fs}):
  (x, _) = w
  goes.of(ds, False{}, Con{f, fs}, f, fs, Wf.aft(m, ds, s, x, t, top, f, fs, a, at), {==})

def cut.goes(+ds: List<&2, Bk.Def>, +s: Cd.Step, w: N.Typed(ds, s), +m: Nat, +t: Cd.State, -gs: Kfs(), at: {Cd.State.run(m, Nv.Book.code(ds), s) == Cd.Step.next{t} : Cd.Step}, c: Cut(Nk.State.after(Nv.Book.code(ds), t), gs)) -> Goes(ds, True{}, gs):
  (x, _) = w
  (+top, (+f, (+fs, (a, e)))) = c
  goes.of(ds, True{}, gs, f, fs, Wf.aft(m, ds, s, x, t, top, f, fs, a, at), e)

def same.goes(+ds: List<&2, Bk.Def>, +s: Cd.Step, w: N.Typed(ds, s), +m: Nat, -t: Cd.State, +top: Kfs(), +f: Cd.Frame, +fs: Kfs(), h: Same(Rs.At(ds, s, m), t), a: {Nk.State.after(W.Defs.whole(Nv.Book.code(ds)), t) == Ap(top, Con{f, fs}) : Kfs()}) -> Goes(ds, True{}, Con{f, fs}):
  (+t0, (at, e)) = h
  cut.goes(ds, s, w, m, t0, Con{f, fs}, at, cut.of(Nk.State.after(Nv.Book.code(ds), t0), top, f, fs,
    (%after.whole(t0, Nv.Book.code(ds)) : {_ == Ap(top, Con{f, fs}) : Kfs()}; (%Equal.sym(Cd.State, W.State.whole(t0), t, e) : {Nk.State.after(W.Defs.whole(Nv.Book.code(ds)), _) == Ap(top, Con{f, fs}) : Kfs()}; a))))

def goes.if(b: Bool, +ds: List<&2, Bk.Def>, +s: Cd.Step, +w: N.Typed(ds, s), +m: Nat, +t: Cd.State, +top: Kfs(), +f: Cd.Frame, +fs: Kfs(), at: {Cd.State.run(m, Bw.Defs.code(ds, b, Nv.Sigs.of(ds)), N.Step.with(b, s)) == Cd.Step.next{t} : Cd.Step},
  a: {Nk.State.after(Bw.Defs.code(ds, b, Nv.Sigs.of(ds)), t) == Ap(top, Con{f, fs}) : Kfs()}) -> Goes(ds, b, Con{f, fs}):
  match b:
    case False{}:
      plain.goes(ds, s, w, m, t, top, f, fs, (%Bw.code.plain(ds, Nv.Sigs.of(ds)) : {Cd.State.run(m, _, s) == Cd.Step.next{t} : Cd.Step}; at), (%Bw.code.plain(ds, Nv.Sigs.of(ds)) : {Nk.State.after(_, t) == Ap(top, Con{f, fs}) : Kfs()}; a))
    case True{}:
      same.goes(ds, s, w, m, t, top, f, fs, same.of(Rs.At(ds, s, m), t, (%Rs.whole.at(ds, s, w, m) : {_ == Cd.Step.next{t} : Cd.Step}; (%Bw.code.whole(ds, Nv.Sigs.of(ds)) : {Cd.State.run(m, _, W.Step.whole(s)) == Cd.Step.next{t} : Cd.Step}; at))),
        (%Bw.code.whole(ds, Nv.Sigs.of(ds)) : {Nk.State.after(_, t) == Ap(top, Con{f, fs}) : Kfs()}; a))

# FACT: K goes on from a frame that it had
def made.goes(x: R.Cx, real: N.Real(x), +f: Cd.Frame, +fs: Kfs(), h: R.Made(x, Con{f, fs})) -> Goes(D.Env.book(R.Cx.env(x)), Bw.Book.found(D.Env.book(R.Cx.env(x))), Con{f, fs}):
  match x:
    case R.Cx{+E, +s0, +w0, +nb, +kf, +pl}:
      (+s, (+w, e)) = real
      (+m, (+t, (+top, (at, a)))) = h
      +ds = D.Env.book(E)
      goes.if(Bw.Book.found(ds), ds, s, w, m, t, top, f, fs, (%e : {Cd.State.run(m, D.Env.defs(E), _) == Cd.Step.next{t} : Cd.Step}; at), a)

# The frame of K and the frame of the program wait for the same
# --------------------------------------------------------------

def count.whole(v: Cd.Val) -> {D.Val.count(W.Val.all(v)) == D.Val.count(v) : Nat}:
  match v:
    case Cd.Val.con{_, +b}:
      Equal.cong(Nat, Nat, n => 1n+n, D.Val.count(W.Val.all(b)), D.Val.count(b), count.whole(b))
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}

def top.whole(fs: Kfs()) -> {D.Top.waits(W.Frames.whole(fs)) == D.Top.waits(fs) : Bool}:
  match fs:
    case Nil{}:
      {==}
    case Con{Cd.Frame{+c, +vs}, _}:
      %Equal.sym(Nat, D.Val.count(W.Val.all(vs)), D.Val.count(vs), count.whole(vs)) : {Dr.List.waits(Cd.Code.whole(c), _) == Dr.List.waits(c, D.Val.count(vs)) : Bool}
      Ww.waits(c, D.Val.count(vs))

def top.fw(b: Bool, +fs: Kfs()) -> {D.Top.waits(Fw(b, fs)) == D.Top.waits(fs) : Bool}:
  match b:
    case True{}:
      top.whole(fs)
    case False{}:
      {==}

def gift.waits(+E: D.Env, +f: Nt.Fn, +vs: Fl.Val, +fs: Lw.Frs(), +gs: Kfs(), +g: Bool, +b: Bool, +ks: Kfs(), +l: Bool, d: {D.Stack.den(E, Con{Fl.Frame{f, vs}, fs}) == Some{gs} : MK()}, t: R.True(N.Stack.takes(E, Con{Fl.Frame{f, vs}, fs}, g)), e: {Fw(b, ks) == gs : Kfs()}, w: {D.Top.waits(ks) == l : Bool}) ->
  {l == N.Fn.waits(E, f) : Bool}:
  %w : {_ == N.Fn.waits(E, f) : Bool}
  %top.fw(b, ks) : {_ == N.Fn.waits(E, f) : Bool}
  %Equal.sym(Kfs(), Fw(b, ks), gs, e) : {D.Top.waits(_) == N.Fn.waits(E, f) : Bool}
  %d : {D.Tops.waits(_) == N.Fn.waits(E, f) : Bool}
  Tk.first(E, f, vs, fs, g, t)

# The run of K with the gift
# --------------------------

def Run(+E: D.Env, +g: Kf.Gift, +ks: Kfs(), +gs: Kfs()) -> R.Cx:
  R.Cx{E, N.Step.with(Bw.Book.found(D.Env.book(E)), Cd.Step.ret(Kf.Gift.val(g), ks)), R.Hands(Kf.Gift.val(g), gs), 0n, Nil{}, False{}}

def step.fw(b: Bool, +g: Kf.Gift, +ks: Kfs()) -> {N.Step.with(b, Cd.Step.ret(Kf.Gift.val(g), ks)) == Cd.Step.ret(Kf.Gift.val(g), Fw(b, ks)) : Cd.Step}:
  match b:
    case True{}:
      %W.ret(Kf.Gift.val(g), ks) : {_ == Cd.Step.ret(Kf.Gift.val(g), W.Frames.whole(ks)) : Cd.Step}
      Equal.cong(Cd.Val, Cd.Step, z => Cd.Step.ret(z, W.Frames.whole(ks)), W.Val.all(Kf.Gift.val(g)), Kf.Gift.val(g), val.whole(g))
    case False{}:
      {==}

def run.at(+E: D.Env, +g: Kf.Gift, +ks: Kfs(), +gs: Kfs(), e: {Fw(Bw.Book.found(D.Env.book(E)), ks) == gs : Kfs()}) -> {R.Cx.at(Run(E, g, ks, gs), 0n) == Cd.Step.ret(Kf.Gift.val(g), gs) : Cd.Step}:
  %e : {N.Step.with(Bw.Book.found(D.Env.book(E)), Cd.Step.ret(Kf.Gift.val(g), ks)) == Cd.Step.ret(Kf.Gift.val(g), _) : Cd.Step}
  step.fw(Bw.Book.found(D.Env.book(E)), g, ks)

def run.real(+E: D.Env, +g: Kf.Gift, +ks: Kfs(), +gs: Kfs(), n: Wy.Nx<D.Env.book(E), Cd.Step.ret(Kf.Gift.val(g), ks)>, kd: Ki.Wp(Cd.Step.ret(Kf.Gift.val(g), ks), Nv.Book.code(D.Env.book(E)))) -> N.Real(Run(E, g, ks, gs)):
  (Cd.Step.ret(Kf.Gift.val(g), ks), ((n, kd), {==}))

def run.held(+E: D.Env, +g: Kf.Gift, +ks: Kfs(), +gs: Kfs()) -> R.Held(Run(E, g, ks, gs), 0n, 4n, R.Hands(Kf.Gift.val(g), gs)):
  (True{}, (R.Hands(Kf.Gift.val(g), gs), ({==}, Ck.le.after(4n, R.Hands(Kf.Gift.val(g), gs)))))

def run.starts(+p: Fs.Prog, +E: D.Env, has: S.Has(p, E), +f: Nt.Fn, +env: Fl.Val, +fs: Lw.Frs(), +g: Kf.Gift, +ks: Kfs(), +gs: Kfs(), hf: R.True(H.Fn.in(f, S.Env.names(E), S.Prog.parts(p))), k: R.True(N.Stack.takes(E, fs, N.Fn.gives(E, f))),
  s: Sr.Starts(E, f, env, fs, Kf.Gift.val(g), gs), e: {Fw(Bw.Book.found(D.Env.book(E)), ks) == gs : Kfs()}) -> S.Step.right(Fl.Step.enter(Fl.Block.find(Fs.Prog.blocks(p), f), Fl.Way.frame{}, env, fs), p, Run(E, g, ks, gs), 0n, 8n):
  (+t, (+kf, (+a, (+way, (count, (d, (pos, fit))))))) = s
  En.enter.right(p, Run(E, g, ks, gs), f, t, Fl.Way.frame{}, env, fs, kf, 0n, 0n, 8n, En.found(p, E, has, f, t, hf, a), way, count, En.soon.if(False{}, 0n, 0n, 8n, f, t, ({==}, {==})),
    (a, ((d, k), (En.place.mk(D.Fn.gets(E, f), t, Run(E, g, ks, gs), 0n, env, kf, R.Hands(Kf.Gift.val(g), gs), Cd.Step.ret(Kf.Gift.val(g), gs), run.at(E, g, ks, gs, e), pos, fit, run.held(E, g, ks, gs)), Sr.called.not(R.Tpl.way(t), f, Run(E, g, ks, gs), 0n, way)))))

# The gift
# --------

def in.of(r: Fl.Step, +E: D.Env, +p: Fs.Prog, h: Pw.Step.in(r, S.Env.names(E), S.Prog.parts(p))) -> L.In(r, E, p):
  match r:
    case Fl.Step.next{+t}:
      Pw.back(Fl.Step.next{t}, S.Env.names(E), p, h)
    case Fl.Step.done{+v}:
      %Equal.sym(Bool, Bp.Homes.within(Bp.Val.homes(v, Nil{}), S.Env.names(E), S.Prog.parts(p)), Bool.and(H.Val.in(v, S.Env.names(E), S.Prog.parts(p)), True{}), H.val.in(v, Nil{}, S.Env.names(E), S.Prog.parts(p))) : R.True(_)
      K.and.i(H.Val.in(v, S.Env.names(E), S.Prog.parts(p)), True{}, h, {==})
    case Fl.Step.stuck{}:
      Unit{}
    case Fl.Step.wrong{}:
      Unit{}

def goes.got(~limits: Cfg.Limits, +p: Fs.Prog, +E: D.Env, +w: L.Whole(~limits, p, E), +f: Nt.Fn, +vs: Fl.Val, +fs: Lw.Frs(), +i: R.True(H.Frames.in(Con{Fl.Frame{f, vs}, fs}, S.Env.names(E), S.Prog.parts(p))), +gs: Kfs(), +l: Bool,
  +d: {D.Stack.den(E, Con{Fl.Frame{f, vs}, fs}) == Some{gs} : MK()}, +t: R.True(N.Stack.takes(E, Con{Fl.Frame{f, vs}, fs}, l)), h: Goes(D.Env.book(E), Bw.Book.found(D.Env.book(E)), gs)) ->
  Sigma<&2, &2, R.Cx, x2 => Sigma<&2, &2, Fl.Val, y => R.P2({R.Cx.env(x2) == E : D.Env}, Lv.Right(~limits, Fl.Step.ret(Fs.Prog.blocks(p), y, Con{Fl.Frame{f, vs}, fs}), p, x2))>>:
  (+g, (+k, (+ks, (((n, kd), wt), +e)))) = h
  +x2 = Run(E, g, Con{k, ks}, gs)
  +w2 = {w : L.Whole(~limits, p, R.Cx.env(Run(E, g, Con{k, ks}, gs)))}
  +real = {run.real(E, g, Con{k, ks}, gs, n, kd) : N.Real(Run(E, g, Con{k, ks}, gs))}
  +bk = S.Env.names(E)
  +ps = S.Prog.parts(p)
  +r = Fl.Step.ret(Fs.Prog.blocks(p), Val(g), Con{Fl.Frame{f, vs}, fs})
  (x2, (Val(g), ({==}, (w2, (real, (in.of(r, E, p, Pw.ret.in(Fs.Prog.blocks(p), Val(g), Con{Fl.Frame{f, vs}, fs}, bk, ps, Pw.blocks.in(p, bk, L.whole.closed(~limits, p, E, w)), val.in(g, bk, ps), i)),
    Lw.right.here(~limits, r, p, x2, w2, real, 0n, 8n,
      run.starts(p, E, L.whole.has(~limits, p, E, w), f, Fl.Val.con{Val(g), vs}, fs, g, Con{k, ks}, gs, K.and.l(H.Fn.in(f, bk, ps), H.Val.in(vs, bk, ps), K.and.l(Bool.and(H.Fn.in(f, bk, ps), H.Val.in(vs, bk, ps)), H.Frames.in(fs, bk, ps), i)), Tk.rest(E, f, vs, fs, l, t),
        starts(E, f, vs, fs, gs, d, g, gift.waits(E, f, vs, fs, gs, l, Bw.Book.found(D.Env.book(E)), Con{k, ks}, Kf.Gift.is_list(g), d, t, e, wt)), e))))))))

def made.got(~limits: Cfg.Limits, +p: Fs.Prog, +x: R.Cx, +w: L.Whole(~limits, p, R.Cx.env(x)), +real: N.Real(x), +f: Nt.Fn, +vs: Fl.Val, +fs: Lw.Frs(), +i: Ln.Named(Con{Fl.Frame{f, vs}, fs}, x, p), gs: Kfs(), +l: Bool,
  +d: {D.Stack.den(R.Cx.env(x), Con{Fl.Frame{f, vs}, fs}) == Some{gs} : MK()}, +t: R.True(N.Stack.takes(R.Cx.env(x), Con{Fl.Frame{f, vs}, fs}, l)), m: R.Made(x, gs), s: {is_none(gs) == False{} : Bool}) -> Ln.Got(~limits, p, x, Fl.Frame{f, vs}, fs):
  match gs:
    case Con{+k, +ks}:
      goes.got(~limits, p, R.Cx.env(x), w, f, vs, fs, i, Con{k, ks}, l, d, t, made.goes(x, real, k, ks, m))
    case Nil{}:
      K.ft(Ln.Got(~limits, p, x, Fl.Frame{f, vs}, fs), s)

def part.got(~limits: Cfg.Limits, +p: Fs.Prog, +x: R.Cx, +w: L.Whole(~limits, p, R.Cx.env(x)), +real: N.Real(x), +f: Nt.Fn, +vs: Fl.Val, +fs: Lw.Frs(), +i: Ln.Named(Con{Fl.Frame{f, vs}, fs}, x, p), +kf: Kfs(), m: R.Made(x, kf), h: Part(R.Cx.env(x), Fl.Frame{f, vs}, fs, kf)) ->
  Ln.Got(~limits, p, x, Fl.Frame{f, vs}, fs):
  (+gs, (+l, (+d, ((+top, o), +t)))) = h
  +E = R.Cx.env(x)
  +g = dummy(N.Fn.waits(E, f))
  made.got(~limits, p, x, w, real, f, vs, fs, i, gs, l, d, t, Rk.made.up(x, top, gs, (%o : R.Made(x, _); m)),
    starts.some(E, f, Fl.Val.con{Val(g), vs}, fs, Kf.Gift.val(g), gs, starts(E, f, vs, fs, gs, d, g, dummy.is(N.Fn.waits(E, f)))))

# FACT: the text of live_next.bend: Gift
def gift(~limits: Cfg.Limits, +p: Fs.Prog, +x: R.Cx, +w: L.Whole(~limits, p, R.Cx.env(x)), +real: N.Real(x), +top: Lw.Frs(), f: Fl.Frame, +fs: Lw.Frs(), +i: Ln.Named(Con{f, fs}, x, p), h: N.Stands(x, List.append(&2, Fl.Frame, top, Con{f, fs}))) ->
  Ln.Got(~limits, p, x, f, fs):
  match f:
    case Fl.Frame{+f0, +vs}:
      (+kf, ((d, t), m)) = h
      +E = R.Cx.env(x)
      part.got(~limits, p, x, w, real, f0, vs, fs, i, kf, m, stack.part(top, E, Fl.Frame{f0, vs}, fs, kf, N.Stack.top(E, List.append(&2, Fl.Frame, top, Con{Fl.Frame{f0, vs}, fs})), d, t))

def given(~limits: Cfg.Limits, +p: Fs.Prog) -> Ln.Gift(~limits, p):
  +x => +w => +real => +top => +f => +fs => +i => +h => gift(~limits, p, x, w, real, top, f, fs, i, h)

# With the limits of the targets, so that the solver sees them
# ------------------------------------------------------------

def wasm.given(+p: Fs.Prog) -> Ln.Gift(~Tune.limits(), p):
  given(~Tune.limits(), p)

def spirv.given(+p: Fs.Prog) -> Ln.Gift(~Tus.limits(), p):
  given(~Tus.limits(), p)
