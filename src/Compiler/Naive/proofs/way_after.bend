# Naive: the frames of a call that gets stuck at once
# ===================================================
#
# An apply makes a call and pushes a frame for its other arguments, in one step. When this call is stuck, no state has that frame. FACT aft: it too can go on
# with a type, as each frame of a state does (way.bend).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Code/proofs/fate.bend as F
import ../impl.bend as Nv
import ./kit.bend as K
import ./calm.bend as Ca
import ./kept.bend as Kp
import ./kept_frames.bend as Kf
import ./way.bend as W

def Fms() -> Data:
  List<&2, Cd.Frame>

# One step
# --------

def apply.if(+kd: List<&2, Cd.Def>, dead: Bool, t: Bool, +f: Cd.Val, +x: Cd.Val, +fs: Fms()) -> F.Move<Cd.Step.apply.if(kd, dead, t, f, x, fs), fs, False{}>:
  match dead t:
    case True{} _:
      F.mv.app(False{}, kd, True{}, f, x, fs)
    case False{} False{}:
      F.mv.app(False{}, kd, False{}, f, x, fs)
    case False{} True{}:
      F.Move.on{Cd.Code.eval{Cd.Atom.loc{0n}}, Cd.Val.con{x, Cd.Val.nil{}}, [Cd.Frame{Cd.Code.app{False{}, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, Cd.Val.con{f, Cd.Val.nil{}}}], {==}}

def apply.of(f: Maybe<&2, Cd.Val>, xs: Maybe<&2, Cd.Val>, +kd: List<&2, Cd.Def>, +t: Bool, +fs: Fms()) -> F.Move<Cd.Step.with2(f, xs, g => ys => Cd.Step.apply(kd, t, g, ys, fs)), K.After.rest(t, xs, fs), F.some.nilv(xs)>:
  match f xs:
    case Some{+g} Some{Cd.Val.con{Cd.Val.lab{+q}, Cd.Val.con{+x, +rest}}}:
      apply.if(kd, Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, g, x, Cd.Step.apply.rest(t, rest, fs))
    case Some{+g} Some{Cd.Val.nil{}}:
      F.Move.ret{g, {==}, {==}}
    case None{} Some{+ys}:
      F.Move.wrong{{==}}
    case Some{_} None{}:
      F.Move.wrong{{==}}
    case None{} None{}:
      F.Move.wrong{{==}}
    case Some{_} Some{Cd.Val.lab{_}}:
      F.Move.wrong{{==}}
    case Some{_} Some{Cd.Val.con{Cd.Val.lab{_}, Cd.Val.lab{_}}}:
      F.Move.wrong{{==}}
    case Some{_} Some{Cd.Val.rfl{}}:
      F.Move.wrong{{==}}
    case Some{_} Some{Cd.Val.con{Cd.Val.rfl{}, _}}:
      F.Move.wrong{{==}}
    case Some{_} Some{Cd.Val.con{Cd.Val.lab{_}, Cd.Val.rfl{}}}:
      F.Move.wrong{{==}}
    case Some{_} Some{Cd.Val.opq{}}:
      F.Move.wrong{{==}}
    case Some{_} Some{Cd.Val.con{Cd.Val.opq{}, _}}:
      F.Move.wrong{{==}}
    case Some{_} Some{Cd.Val.con{Cd.Val.lab{_}, Cd.Val.opq{}}}:
      F.Move.wrong{{==}}
    case Some{_} Some{Cd.Val.tup{_, _, _}}:
      F.Move.wrong{{==}}
    case Some{_} Some{Cd.Val.con{Cd.Val.tup{_, _, _}, _}}:
      F.Move.wrong{{==}}
    case Some{_} Some{Cd.Val.con{Cd.Val.lab{_}, Cd.Val.tup{_, _, _}}}:
      F.Move.wrong{{==}}
    case Some{_} Some{Cd.Val.fun{_, _, _}}:
      F.Move.wrong{{==}}
    case Some{_} Some{Cd.Val.con{Cd.Val.fun{_, _, _}, _}}:
      F.Move.wrong{{==}}
    case Some{_} Some{Cd.Val.con{Cd.Val.lab{_}, Cd.Val.fun{_, _, _}}}:
      F.Move.wrong{{==}}
    case Some{_} Some{Cd.Val.exp{_, _}}:
      F.Move.wrong{{==}}
    case Some{_} Some{Cd.Val.con{Cd.Val.exp{_, _}, _}}:
      F.Move.wrong{{==}}
    case Some{_} Some{Cd.Val.con{Cd.Val.lab{_}, Cd.Val.exp{_, _}}}:
      F.Move.wrong{{==}}
    case Some{_} Some{Cd.Val.pap{_, _, _}}:
      F.Move.wrong{{==}}
    case Some{_} Some{Cd.Val.con{Cd.Val.pap{_, _, _}, _}}:
      F.Move.wrong{{==}}
    case Some{_} Some{Cd.Val.con{Cd.Val.lab{_}, Cd.Val.pap{_, _, _}}}:
      F.Move.wrong{{==}}
    case Some{_} Some{Cd.Val.con{Cd.Val.nil{}, _}}:
      F.Move.wrong{{==}}
    case Some{_} Some{Cd.Val.con{Cd.Val.lab{_}, Cd.Val.nil{}}}:
      F.Move.wrong{{==}}
    case Some{_} Some{Cd.Val.con{Cd.Val.con{_, _}, _}}:
      F.Move.wrong{{==}}

# the step of the state, on the frames of the call that it makes
def step(c: Cd.Code, +kd: List<&2, Cd.Def>, +e: Cd.Val, +fs: Fms()) -> F.Move<Cd.State.step(kd, Cd.State{c, e, fs}), K.State.after(kd, Cd.State{c, e, fs}), F.Code.gives(kd, e, c)>:
  match c:
    case Cd.Code.apply{+t, +f, +p}:
      apply.of(Cd.Atom.val(kd, e, f), Cd.Atom.val(kd, e, p), kd, t, fs)
    case Cd.Code.ret{+y0}:
      F.move(kd, Cd.Code.ret{y0}, e, fs)
    case Cd.Code.lit{+y0}:
      F.move(kd, Cd.Code.lit{y0}, e, fs)
    case Cd.Code.eval{+y0}:
      F.move(kd, Cd.Code.eval{y0}, e, fs)
    case Cd.Code.app{+y0, +y1, +y2}:
      F.move(kd, Cd.Code.app{y0, y1, y2}, e, fs)
    case Cd.Code.call{+y0, +y1}:
      F.move(kd, Cd.Code.call{y0, y1}, e, fs)
    case Cd.Code.jump{+y0}:
      F.move(kd, Cd.Code.jump{y0}, e, fs)
    case Cd.Code.push{+y0, +y1, +y2}:
      F.move(kd, Cd.Code.push{y0, y1, y2}, e, fs)
    case Cd.Code.tup{+y0, +y1, +y2, +y3}:
      F.move(kd, Cd.Code.tup{y0, y1, y2, y3}, e, fs)
    case Cd.Code.con{+y0, +y1, +y2}:
      F.move(kd, Cd.Code.con{y0, y1, y2}, e, fs)
    case Cd.Code.clo{+y0, +y1, +y2, +y3}:
      F.move(kd, Cd.Code.clo{y0, y1, y2, y3}, e, fs)
    case Cd.Code.exp{+y0, +y1, +y2}:
      F.move(kd, Cd.Code.exp{y0, y1, y2}, e, fs)
    case Cd.Code.pap{+y0, +y1, +y2, +y3}:
      F.move(kd, Cd.Code.pap{y0, y1, y2, y3}, e, fs)
    case Cd.Code.open{+y0, +y1}:
      F.move(kd, Cd.Code.open{y0, y1}, e, fs)
    case Cd.Code.split{+y0, +y1, +y2}:
      F.move(kd, Cd.Code.split{y0, y1, y2}, e, fs)
    case Cd.Code.unpair{+y0, +y1}:
      F.move(kd, Cd.Code.unpair{y0, y1}, e, fs)
    case Cd.Code.data{+y0, +y1}:
      F.move(kd, Cd.Code.data{y0, y1}, e, fs)
    case Cd.Code.mat{+y0, +y1, +y2, +y3}:
      F.move(kd, Cd.Code.mat{y0, y1, y2, y3}, e, fs)
    case Cd.Code.case{+y0, +y1, +y2, +y3, +y4}:
      F.move(kd, Cd.Code.case{y0, y1, y2, y3, y4}, e, fs)
    case Cd.Code.rfl{+y0, +y1}:
      F.move(kd, Cd.Code.rfl{y0, y1}, e, fs)
    case Cd.Code.min{+y0, +y1}:
      F.move(kd, Cd.Code.min{y0, y1}, e, fs)
    case Cd.Code.cut{+y0, +y1}:
      F.move(kd, Cd.Code.cut{y0, y1}, e, fs)
    case Cd.Code.more{+y0, +y1, +y2}:
      F.move(kd, Cd.Code.more{y0, y1, y2}, e, fs)
    case Cd.Code.stuck{}:
      F.move(kd, Cd.Code.stuck{}, e, fs)

# Where they are
# --------------

def After(+kd: List<&2, Cd.Def>, -t: Cd.State, -top: Fms(), -f: Cd.Frame, -rest: Fms()) -> Data:
  {K.State.after(kd, t) == List.append(&2, Cd.Frame, top, Con{f, rest}) : Fms()}

def args.no(-X: Type, xs: Maybe<&2, Cd.Val>, -t: Bool, +top: Fms(), +f: Cd.Frame, +rest: Fms(), h: {F.some.nilv(xs) == True{} : Bool}, a: {K.After.rest(t, xs, Nil{}) == List.append(&2, Cd.Frame, top, Con{f, rest}) : Fms()}) -> X:
  match xs:
    case Some{Cd.Val.nil{}}:
      Kf.nil.no(X, top, f, rest, a)
    case None{}:
      K.ff(X, h)
    case Some{Cd.Val.lab{_}}:
      K.ff(X, h)
    case Some{Cd.Val.rfl{}}:
      K.ff(X, h)
    case Some{Cd.Val.opq{}}:
      K.ff(X, h)
    case Some{Cd.Val.tup{_, _, _}}:
      K.ff(X, h)
    case Some{Cd.Val.fun{_, _, _}}:
      K.ff(X, h)
    case Some{Cd.Val.exp{_, _}}:
      K.ff(X, h)
    case Some{Cd.Val.pap{_, _, _}}:
      K.ff(X, h)
    case Some{Cd.Val.con{_, _}}:
      K.ff(X, h)

# a state with frames for a call has some
def nil.no(-X: Type, c: Cd.Code, +kd: List<&2, Cd.Def>, +e: Cd.Val, +top: Fms(), +f: Cd.Frame, +rest: Fms(), h: {F.Code.gives(kd, e, c) == True{} : Bool}, z: {Bool.not(Ca.State.pops(kd, Cd.State{c, e, Nil{}})) == True{} : Bool}, a: After(kd, Cd.State{c, e, Nil{}}, top, f, rest)) -> X:
  match c:
    case Cd.Code.apply{+t, _, +p}:
      args.no(X, Cd.Atom.val(kd, e, p), t, top, f, rest, h, a)
    case Cd.Code.ret{_}:
      Kf.nil.no(X, top, f, rest, a)
    case Cd.Code.lit{_}:
      Kf.nil.no(X, top, f, rest, a)
    case Cd.Code.eval{_}:
      Kf.nil.no(X, top, f, rest, a)
    case Cd.Code.app{_, _, _}:
      Kf.nil.no(X, top, f, rest, a)
    case Cd.Code.call{_, _}:
      Kf.nil.no(X, top, f, rest, a)
    case Cd.Code.jump{_}:
      Kf.nil.no(X, top, f, rest, a)
    case Cd.Code.push{_, _, _}:
      Kf.nil.no(X, top, f, rest, a)
    case Cd.Code.tup{_, _, _, _}:
      Kf.nil.no(X, top, f, rest, a)
    case Cd.Code.con{_, _, _}:
      Kf.nil.no(X, top, f, rest, a)
    case Cd.Code.clo{_, _, _, _}:
      Kf.nil.no(X, top, f, rest, a)
    case Cd.Code.exp{_, _, _}:
      Kf.nil.no(X, top, f, rest, a)
    case Cd.Code.pap{_, _, _, _}:
      Kf.nil.no(X, top, f, rest, a)
    case Cd.Code.open{_, _}:
      Kf.nil.no(X, top, f, rest, a)
    case Cd.Code.split{_, _, _}:
      Kf.nil.no(X, top, f, rest, a)
    case Cd.Code.unpair{_, _}:
      Kf.nil.no(X, top, f, rest, a)
    case Cd.Code.data{_, _}:
      Kf.nil.no(X, top, f, rest, a)
    case Cd.Code.mat{_, _, _, _}:
      Kf.nil.no(X, top, f, rest, a)
    case Cd.Code.case{_, _, _, _, _}:
      Kf.nil.no(X, top, f, rest, a)
    case Cd.Code.rfl{_, _}:
      Kf.nil.no(X, top, f, rest, a)
    case Cd.Code.min{_, _}:
      Kf.nil.no(X, top, f, rest, a)
    case Cd.Code.cut{_, _}:
      Kf.nil.no(X, top, f, rest, a)
    case Cd.Code.more{_, _, _}:
      Kf.nil.no(X, top, f, rest, a)
    case Cd.Code.stuck{}:
      Kf.nil.no(X, top, f, rest, a)

# the next state has f too
def ret.no(fs: Fms(), -X: Type, +c: Cd.Code, +kd: List<&2, Cd.Def>, +e: Cd.Val, +top: Fms(), +f: Cd.Frame, +rest: Fms(), +h: {F.Code.gives(kd, e, c) == True{} : Bool}, +z: {Bool.not(Ca.State.pops(kd, Cd.State{c, e, fs})) == True{} : Bool}, a: After(kd, Cd.State{c, e, fs}, top, f, rest)) -> X:
  match fs:
    case Nil{}:
      nil.no(X, c, kd, e, top, f, rest, h, z, a)
    case Con{+g, +more}:
      K.ff(X, Equal.trans(Bool, False{}, F.Code.gives(kd, e, c), True{}, Equal.sym(Bool, F.Code.gives(kd, e, c), False{}, Ca.gives.no(c, kd, e, g, more, z)), h))

def next.of(+u: Cd.Step, +c: Cd.Code, +kd: List<&2, Cd.Def>, +e: Cd.Val, +fs: Fms(), +i: Nat, +top: Fms(), +f: Cd.Frame, +rest: Fms(), +z: {Bool.not(Ca.State.pops(kd, Cd.State{c, e, fs})) == True{} : Bool}, h: {Ca.calm(i, kd, u) == True{} : Bool},
  +a: After(kd, Cd.State{c, e, fs}, top, f, rest), m: F.Move<u, K.State.after(kd, Cd.State{c, e, fs}), F.Code.gives(kd, e, c)>) -> Ca.Kept(kd, i, u, f, rest):
  match m:
    case F.Move.on{+c2, +e2, +gs, +q}:
      +top2 = List.append(&2, Cd.Frame, gs, top)
      +q2 = {(%F.app.app(gs, top, Con{f, rest}) : {u == Cd.Step.next{Cd.State{c2, e2, _}} : Cd.Step}; (%a : {u == Cd.Step.next{Cd.State{c2, e2, List.append(&2, Cd.Frame, gs, _)}} : Cd.Step}; q)) : {u == F.On(c2, e2, top2, f, rest) : Cd.Step}}
      Ca.keep.eq(kd, i, u, F.On(c2, e2, top2, f, rest), f, rest, q2, Ca.keep(i, kd, f, rest, c2, e2, top2, (%q2 : {Ca.calm(i, kd, _) == True{} : Bool}; h)))
    case F.Move.ret{_, _, g}:
      ret.no(fs, Ca.Kept(kd, i, u, f, rest), c, kd, e, top, f, rest, g, z, a)
    case F.Move.stuck{q}:
      Ca.keep.eq(kd, i, u, Cd.Step.stuck{}, f, rest, q, Ca.Keep.stuck{F.run.stuck(i, kd)})
    case F.Move.wrong{q}:
      Ca.keep.eq(kd, i, u, Cd.Step.wrong{}, f, rest, q, Ca.Keep.wrong{F.run.wrong(i, kd)})

def next.keep(t: Cd.State, +i: Nat, +kd: List<&2, Cd.Def>, +top: Fms(), +f: Cd.Frame, +rest: Fms(), +a: After(kd, t, top, f, rest), +h: {Ca.calm(1n+i, kd, Cd.Step.next{t}) == True{} : Bool}) -> Ca.Kept(kd, 1n+i, Cd.Step.next{t}, f, rest):
  match t:
    case Cd.State{+c, +e, +fs}:
      +t0 = {Cd.State{c, e, fs} : Cd.State}
      next.of(Cd.State.step(kd, t0), c, kd, e, fs, i, top, f, rest, Ca.both.l(Bool.not(Ca.State.pops(kd, t0)), Ca.calm(i, kd, Cd.State.step(kd, t0)), h), Ca.both.r(Bool.not(Ca.State.pops(kd, t0)), Ca.calm(i, kd, Cd.State.step(kd, t0)), h), a, step(c, kd, e, fs))

# The run
# -------

def keep.on(+i: Nat, +t: Cd.State, +w: W.Wy, +ds: List<&2, Bk.Def>, +ok: W.Ok(w, ds), live: {Kp.is_stuck(W.den(ds, w)) == False{} : Bool}, +top: Fms(), +f: Cd.Frame, +rest: Fms(), a: After(Nv.Book.code(ds), t, top, f, rest), h: {Ca.calm(1n+i, Nv.Book.code(ds), Cd.Step.next{t}) == True{} : Bool},
  q: {Cd.State.run(1n+i, Nv.Book.code(ds), Cd.Step.next{t}) == W.den(ds, w) : Cd.Step}) -> W.Got(ds, f, rest):
  W.on.in(Cd.State.run(1n+i, Nv.Book.code(ds), Cd.Step.next{t}), w, ds, ok, live, f, rest, q, next.keep(t, i, Nv.Book.code(ds), top, f, rest, a, h))

def last.at(i: Nat, +t: Cd.State, +ds: List<&2, Bk.Def>, +L: Fms(), lf: W.Ls<ds, L>, +top: Fms(), +f: Cd.Frame, +rest: Fms(), +a: After(Nv.Book.code(ds), t, top, f, rest), h: {Ca.calm(i, Nv.Book.code(ds), Cd.Step.next{t}) == True{} : Bool},
  +q: {K.Step.after(Nv.Book.code(ds), Cd.State.run(i, Nv.Book.code(ds), Cd.Step.next{t})) == Some{L} : Kf.MF()}) -> W.Got(ds, f, rest):
  match i:
    case 0n:
      W.ls.in(L, ds, top, f, rest, lf, Kf.some.inj(L, List.append(&2, Cd.Frame, top, Con{f, rest}), (%q : {_ == Some{List.append(&2, Cd.Frame, top, Con{f, rest})} : Kf.MF()}; Equal.cong(Fms(), Kf.MF(), z => Some{z}, K.State.after(Nv.Book.code(ds), t), List.append(&2, Cd.Frame, top, Con{f, rest}), a))))
    case 1n+(+m):
      W.last.in(Cd.State.run(1n+m, Nv.Book.code(ds), Cd.Step.next{t}), L, ds, lf, f, rest, q, next.keep(t, m, Nv.Book.code(ds), top, f, rest, a, h))

def no.next(-X: Type, -s: Cd.Step, -t: Cd.State, h: {F.is_next(s) == False{} : Bool}, e: {s == Cd.Step.next{t} : Cd.Step}) -> X:
  K.ft(X, (%e : {F.is_next(_) == False{} : Bool}; h))

# the state t is the start
def now(+t: Cd.State, +ds: List<&2, Bk.Def>, x: W.Nx<ds, Cd.Step.next{t}>, +top: Fms(), +f: Cd.Frame, +rest: Fms(), a: After(Nv.Book.code(ds), t, top, f, rest)) -> W.Got(ds, f, rest):
  match x:
    case W.Nx.goes{+w, ok, live, (+j, (h, q))}:
      keep.on(j, t, w, ds, ok, live, top, f, rest, a, h, q)
    case W.Nx.last{_, _, _, +L, lf, (+j, (h, (g, _)))}:
      last.at(j, t, ds, L, lf, top, f, rest, a, h, g)
    case W.Nx.stuck{+L, lf, (+j, (h, (g, _)))}:
      last.at(j, t, ds, L, lf, top, f, rest, a, h, g)
    case W.Nx.now{e}:
      no.next(W.Got(ds, f, rest), Cd.Step.stuck{}, t, {==}, Equal.sym(Cd.Step, Cd.Step.next{t}, Cd.Step.stuck{}, e))
    case W.Nx.done{+v, e}:
      no.next(W.Got(ds, f, rest), Cd.Step.done{v}, t, {==}, Equal.sym(Cd.Step, Cd.Step.next{t}, Cd.Step.done{v}, e))

def Walk(-g: Nat, +ds: List<&2, Bk.Def>, -t: Cd.State, -f: Cd.Frame, -rest: Fms()) -> Type:
  @+m: Nat -> @+w: W.Wy -> @ok: W.Ok(w, ds) -> @le: {Nat.is_le(1n+m, g) == True{} : Bool} -> @q: {Cd.State.run(m, Nv.Book.code(ds), W.den(ds, w)) == Cd.Step.next{t} : Cd.Step} -> W.Got(ds, f, rest)

def on.at(i: Nat, +t: Cd.State, +w: W.Wy, +ds: List<&2, Bk.Def>, +ok: W.Ok(w, ds), live: {Kp.is_stuck(W.den(ds, w)) == False{} : Bool}, +top: Fms(), +f: Cd.Frame, +rest: Fms(), a: After(Nv.Book.code(ds), t, top, f, rest), h: {Ca.calm(i, Nv.Book.code(ds), Cd.Step.next{t}) == True{} : Bool},
  q: {Cd.State.run(i, Nv.Book.code(ds), Cd.Step.next{t}) == W.den(ds, w) : Cd.Step}) -> W.Got(ds, f, rest):
  match i:
    case 0n:
      now(t, ds, (%Equal.sym(Cd.Step, Cd.Step.next{t}, W.den(ds, w), q) : W.Nx<ds, _>; W.wy.nx(w, ds, ok)), top, f, rest, a)
    case 1n+(+m):
      keep.on(m, t, w, ds, ok, live, top, f, rest, a, h, q)

def at(+g: Nat, +n: Nat, le: {Nat.is_le(n, g) == True{} : Bool}, +ds: List<&2, Bk.Def>, +u: Cd.Step, +t: Cd.State, +top: Fms(), +f: Cd.Frame, +rest: Fms(), +a: After(Nv.Book.code(ds), t, top, f, rest), r: W.Reach<ds, n, u>, +q: {u == Cd.Step.next{t} : Cd.Step}, ih: Walk(g, ds, t, f, rest)) -> W.Got(ds, f, rest):
  match r:
    case W.Reach.far{+m, +d, +w, ok, l, p}:
      ih(m, w, ok, Kp.le.rest(d, 1n+m, g, (%Equal.sym(Nat, Nat.add(d, 1n+m), n, l) : {Nat.is_le(_, g) == True{} : Bool}; le)), Equal.trans(Cd.Step, Cd.State.run(m, Nv.Book.code(ds), W.den(ds, w)), u, Cd.Step.next{t}, p, q))
    case W.Reach.on{+i, +w, ok, live, h, p}:
      on.at(i, t, w, ds, ok, live, top, f, rest, a, (%q : {Ca.calm(i, Nv.Book.code(ds), _) == True{} : Bool}; h), (%q : {Cd.State.run(i, Nv.Book.code(ds), _) == W.den(ds, w) : Cd.Step}; p))
    case W.Reach.last{+i, +L, lf, h, p}:
      last.at(i, t, ds, L, lf, top, f, rest, a, (%q : {Ca.calm(i, Nv.Book.code(ds), _) == True{} : Bool}; h), (%q : {K.Step.after(Nv.Book.code(ds), Cd.State.run(i, Nv.Book.code(ds), _)) == Some{L} : Kf.MF()}; p))
    case W.Reach.stuck{p}:
      no.next(W.Got(ds, f, rest), Cd.Step.stuck{}, t, {==}, Equal.trans(Cd.Step, Cd.Step.stuck{}, u, Cd.Step.next{t}, p, q))
    case W.Reach.done{+v, p}:
      no.next(W.Got(ds, f, rest), Cd.Step.done{v}, t, {==}, Equal.trans(Cd.Step, Cd.Step.done{v}, u, Cd.Step.next{t}, p, q))

def go(g: Nat, +n: Nat, +le: {Nat.is_le(n, g) == True{} : Bool}, +ds: List<&2, Bk.Def>, +s: Cd.Step, x: W.Nx<ds, s>, +t: Cd.State, +top: Fms(), +f: Cd.Frame, +rest: Fms(), +a: After(Nv.Book.code(ds), t, top, f, rest), q: {Cd.State.run(n, Nv.Book.code(ds), s) == Cd.Step.next{t} : Cd.Step}) -> W.Got(ds, f, rest):
  match g:
    case 0n:
      at(0n, n, le, ds, Cd.State.run(n, Nv.Book.code(ds), s), t, top, f, rest, a, W.reach(n, ds, s, x), q, +m => +w => ok => l => q2 => Kp.le.zero(W.Got(ds, f, rest), m, l))
    case 1n+(+h):
      at(1n+h, n, le, ds, Cd.State.run(n, Nv.Book.code(ds), s), t, top, f, rest, a, W.reach(n, ds, s, x), q, +m => +w => ok => l => q2 => go(h, m, l, ds, W.den(ds, w), W.wy.nx(w, ds, ok), t, top, f, rest, a, q2))

# FACT: f is a frame of the call that the state t makes
def aft(+n: Nat, +ds: List<&2, Bk.Def>, +s: Cd.Step, x: W.Nx<ds, s>, +t: Cd.State, +top: Fms(), +f: Cd.Frame, +rest: Fms(), +a: After(Nv.Book.code(ds), t, top, f, rest), q: {Cd.State.run(n, Nv.Book.code(ds), s) == Cd.Step.next{t} : Cd.Step}) -> W.Got(ds, f, rest):
  go(n, n, Kp.le.refl(n), ds, s, x, t, top, f, rest, a, q)
