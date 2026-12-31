# frames in time: the end of a block, in both programs
# ====================================================

import Base
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Eval/impl.bend as El
import ../../../../Shared/shared.bend as Sd
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/proofs/join_blocks.bend as Jb
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../group.bend as Gb
import ./hoist_spec.bend as H
import ./hoist_table.bend as Ta
import ./hoist_stay.bend as Sy
import ./hoist_enter.bend as E
import ./both_step.bend as S
import ./both_find.bend as F
import ./both_enter.bend as Eb
import ../../../../Compiler/Select/proofs/join_spec.bend as J
import ./both_spec.bend as B

def Tr(b: Bool) -> Data:
  {b == True{} : Bool}

def Bls() -> Data:
  List<&2, Fl.Block>

def Pts() -> Data:
  List<&2, Fs.Part>

def May() -> Data:
  Maybe<&2, Fl.Block>

def Hm() -> Data:
  Maybe<&2, Gb.Hoist>

def Frs() -> Data:
  List<&2, Fl.Frame>

def Vm() -> Data:
  Maybe<&2, Fl.Val>

def O(+st: Bls(), +ps: Pts()) -> Bls():
  S.O(st, ps)

def N(+st: Bls(), +ps: Pts()) -> Bls():
  S.N(st, ps)

def C(c: Fl.Code, +t: Gb.Hoists()) -> Fl.Code:
  Gb.Code.hoist(c, t)

def Go(ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), c: Fl.Code) -> Data:
  S.Go(ps, h, all, t, c)

# Frames that both push
# ---------------------

# go on with c under a frame that both have
def under.none(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), +c: Fl.Code, +e: Fl.Val, +f: Nt.Fn, +vs: Fl.Val, +fs: Frs(), +zs: Frs(), +wn: Nat, +on: S.On(st, ps, wn, fs, zs), +gc: Go(ps, h, all, t, c)) -> S.Rel(st, ps, wn, Fl.Step.next{Fl.State{c, e, Con{Fl.Frame{f, vs}, fs}}}, Fl.Step.next{Fl.State{C(c, t), e, Con{Fl.Frame{f, vs}, zs}}}):
  S.go(st, ps, h, all, t, c, e, Con{Fl.Frame{f, vs}, fs}, Con{Fl.Frame{f, vs}, zs}, wn, S.on.push(st, ps, Fl.Frame{f, vs}, fs, zs, wn, on), gc)

# the value of a level under a frame of the runtime
def eval.next(+st: Bls(), +ps: Pts(), +e: Fl.Val, +f: Nt.Fn, +vs: Fl.Val, +fs: Frs(), +zs: Frs(), +wn: Nat, +on: S.On(st, ps, wn, fs, zs)) -> S.Rel(st, ps, wn, Fl.Step.next{Fl.State{Fl.Code.eval{Fl.Atom.loc{0n}}, e, Con{Fl.Frame{f, vs}, fs}}}, Fl.Step.next{Fl.State{Fl.Code.eval{Fl.Atom.loc{0n}}, e, Con{Fl.Frame{f, vs}, zs}}}):
  under.none(st, ps, Nt.Home.rt{}, Nil{}, Sy.E(), Fl.Code.eval{Fl.Atom.loc{0n}}, e, f, vs, fs, zs, wn, on, (Inl{({==}, {==})}, {==}))

# A value for a frame
# -------------------

def late(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +g: Nt.Fn, +as: E.Atoms(), +c: Fl.Code, +v: Fl.Val, +vs: Fl.Val, +us: Fl.Val, +fr: Frs(), +gr: Frs(), +wn: Nat, +i: J.Among(ps, h, all), +o: Tr(H.Code.is_framed(Fl.Code.push{g, as, c}, h, all)), +u: {B.Under(vs, as) == us : Fl.Val}, +k: B.Stacks(Fs.Prog{st, ps}, fr, gr), +n: {2n+S.Len(gr) == Nat.add(wn, 1n+S.Len(fr)) : Nat}, l: S.Alikes(v, Fl.Val.opq{}, vs, as)) ->
  S.Late(st, ps, wn, Fl.State{Fl.Code.push{g, as, c}, Fl.Val.con{v, vs}, fr}, Fl.State{C(c, H.Home.hoists(all)), Fl.Val.con{v, vs}, Con{Fl.Frame{g, us}, gr}}):
  (+r, l1) = l
  (+e1, +e2) = l1
  +e = {Fl.Val.con{v, vs} : Fl.Val}
  +q = {Equal.trans(Fl.Val, r, B.Under(vs, as), us, (%Equal.sym(Vm(), Fl.Atom.vals(Fl.Val.con{Fl.Val.opq{}, vs}, as), Some{r}, e2) : {r == Maybe.default(&2, Fl.Val, _, Fl.Val.nil{}) : Fl.Val}; {==}), u) : {r == us : Fl.Val}}
  +so = {(%Equal.sym(Vm(), Fl.Atom.vals(e, as), Some{r}, e1) : {Fl.Step.with(_, z => Fl.Step.next{Fl.State{c, e, Con{Fl.Frame{g, z}, fr}}}) == Fl.Step.next{Fl.State{c, e, Con{Fl.Frame{g, us}, fr}}} : Fl.Step};
    (%q : {Fl.Step.next{Fl.State{c, e, Con{Fl.Frame{g, r}, fr}}} == Fl.Step.next{Fl.State{c, e, Con{Fl.Frame{g, _}, fr}}} : Fl.Step}; {==})) : {Fl.State.step(O(st, ps), Fl.State{Fl.Code.push{g, as, c}, e, fr}) == Fl.Step.next{Fl.State{c, e, Con{Fl.Frame{g, us}, fr}}} : Fl.Step}}
  +gc = {(Inr{(i, Inr{{==}})}, K.and.r(H.Push.is_framed(g, List.length(&2, Fl.Atom, as), h, all), H.Code.is_framed(c, h, all), o)) : Go(ps, h, all, H.Home.hoists(all), c)}
  (Fl.State{c, e, Con{Fl.Frame{g, us}, fr}}, (so, (n, (h, (all, (H.Home.hoists(all), (gc, (({==}, {==}), S.on.stack(gr, st, ps, Fl.Frame{g, us}, fr, k)))))))))

def ret.if(z: Bool, +st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +g: Nt.Fn, +as: E.Atoms(), +c: Fl.Code, +m: Nat, +v: Fl.Val, +vs: Fl.Val, +us: Fl.Val, +fr: Frs(), +gr: Frs(), +wn: Nat, +q: {Nat.is_eq(m, 1n+Fl.Val.length(vs)) == z : Bool}, +i: J.Among(ps, h, all), +o: Tr(H.Code.is_framed(Fl.Code.push{g, as, c}, h, all)), +ie: Tr(H.Atoms.are_early(as)), +ib: Tr(H.Atoms.are_below(as, m)), +u: {B.Under(vs, as) == us : Fl.Val}, +k: B.Stacks(Fs.Prog{st, ps}, fr, gr), +n: {2n+S.Len(gr) == Nat.add(wn, 1n+S.Len(fr)) : Nat}) ->
  S.Rel(st, ps, wn, Fl.Step.start(z, Fl.Code.push{g, as, c}, Fl.Val.con{v, vs}, fr), Fl.Step.start(z, C(c, H.Home.hoists(all)), Fl.Val.con{v, vs}, Con{Fl.Frame{g, us}, gr})):
  match z:
    case False{}:
      Unit{}
    case True{}:
      Inr{late(st, ps, h, all, g, as, c, v, vs, us, fr, gr, wn, i, o, u, k, n, S.alikes(as, v, Fl.Val.opq{}, vs, ie, (%K.eq.nat(m, 1n+Fl.Val.length(vs), q) : Tr(H.Atoms.are_below(as, _)); ib)))}

def ret.early(+st: Bls(), +ps: Pts(), +f: Nt.Fn, +g: Nt.Fn, +as: E.Atoms(), +v: Fl.Val, +vs: Fl.Val, +us: Fl.Val, +fr: Frs(), +gr: Frs(), +wn: Nat, +u: {B.Under(vs, as) == us : Fl.Val}, +k: B.Stacks(Fs.Prog{st, ps}, fr, gr), +n: {2n+S.Len(gr) == Nat.add(wn, 1n+S.Len(fr)) : Nat}, r: Eb.Early(st, ps, f, g, as)) ->
  S.Rel(st, ps, wn, Fl.Step.enter(Fl.Block.find(O(st, ps), f), Fl.Way.frame{}, Fl.Val.con{v, vs}, fr), Fl.Step.enter(Fl.Block.find(N(st, ps), Gb.Fn.early(f)), Fl.Way.frame{}, Fl.Val.con{v, vs}, Con{Fl.Frame{g, us}, gr})):
  match r:
    case Tuple{+m, Tuple{+c, Tuple{+h, Tuple{+all, Tuple{Tuple{+i, +o}, Tuple{Tuple{+ie, Tuple{+ib, _}}, Tuple{+eo, +en}}}}}}}:
      %Equal.sym(May(), Fl.Block.find(O(st, ps), f), Some{Fl.Block{f, Fl.Way.frame{}, m, Fl.Code.push{g, as, c}}}, eo) :
        S.Rel(st, ps, wn, Fl.Step.enter(_, Fl.Way.frame{}, Fl.Val.con{v, vs}, fr), Fl.Step.enter(Fl.Block.find(N(st, ps), Gb.Fn.early(f)), Fl.Way.frame{}, Fl.Val.con{v, vs}, Con{Fl.Frame{g, us}, gr}))
      %Equal.sym(May(), Fl.Block.find(N(st, ps), Gb.Fn.early(f)), Some{Fl.Block{Gb.Fn.early(f), Fl.Way.frame{}, m, C(c, H.Home.hoists(all))}}, en) :
        S.Rel(st, ps, wn, Fl.Step.enter(Some{Fl.Block{f, Fl.Way.frame{}, m, Fl.Code.push{g, as, c}}}, Fl.Way.frame{}, Fl.Val.con{v, vs}, fr), Fl.Step.enter(_, Fl.Way.frame{}, Fl.Val.con{v, vs}, Con{Fl.Frame{g, us}, gr}))
      ret.if(Nat.is_eq(m, 1n+Fl.Val.length(vs)), st, ps, h, all, g, as, c, m, v, vs, us, fr, gr, wn, {==}, i, o, ie, ib, u, k, n)

def pred(+a: Nat, +b: Nat, e: {1n+a == 1n+b : Nat}) -> {a == b : Nat}:
  K.succ.inj(a, b, e)

def ret.frame(x: Fl.Frame, +st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), +v: Fl.Val, +fs: Frs(), +zs: Frs(), +wn: Nat, +on: S.On(st, ps, wn, fs, zs)) -> S.Rel(st, ps, wn, Fl.Step.ret(O(st, ps), v, Con{x, fs}), Fl.Step.ret(N(st, ps), v, Con{x, zs})):
  match x:
    case Fl.Frame{+f, +vs}:
      S.enter(st, ps, good, f, Fl.Way.frame{}, Fl.Val.con{v, vs}, fs, zs, wn, on)

def ret.same(+st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), +v: Fl.Val, +x: Fl.Frame, +y: Fl.Frame, +fr: Frs(), +gr: Frs(), +wn: Nat, e: {x == y : Fl.Frame}, +k: B.Stacks(Fs.Prog{st, ps}, fr, gr), +n: {1n+S.Len(gr) == Nat.add(wn, 1n+S.Len(fr)) : Nat}) -> S.Rel(st, ps, wn, Fl.Step.ret(O(st, ps), v, Con{x, fr}), Fl.Step.ret(N(st, ps), v, Con{y, gr})):
  %e : S.Rel(st, ps, wn, Fl.Step.ret(O(st, ps), v, Con{x, fr}), Fl.Step.ret(N(st, ps), v, Con{_, gr}))
  ret.frame(x, st, ps, good, v, fr, gr, wn, (k, pred(S.Len(gr), Nat.add(wn, S.Len(fr)), Equal.trans(Nat, 1n+S.Len(gr), Nat.add(wn, 1n+S.Len(fr)), 1n+Nat.add(wn, S.Len(fr)), n, K.add.succ(wn, S.Len(fr))))))

def ret.pair(x: Fl.Frame, y: Fl.Frame, z: Fl.Frame, +st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), +v: Fl.Val, +fr: Frs(), +gr: Frs(), +wn: Nat, h: B.Frame.pair(Fs.Prog{st, ps}, x, y, z), +k: B.Stacks(Fs.Prog{st, ps}, fr, gr), +n: {2n+S.Len(gr) == Nat.add(wn, 1n+S.Len(fr)) : Nat}) -> S.Rel(st, ps, wn, Fl.Step.ret(O(st, ps), v, Con{x, fr}), Fl.Step.ret(N(st, ps), v, Con{y, Con{z, gr}})):
  match x y z h:
    case Fl.Frame{+f, +vs} Fl.Frame{+w, +vs2} Fl.Frame{+g, +us} Tuple{+as, Tuple{+at, Tuple{+ew, Tuple{+ev, +u}}}}:
      %ew : S.Rel(st, ps, wn, Fl.Step.ret(O(st, ps), v, Con{Fl.Frame{f, vs}, fr}), Fl.Step.ret(N(st, ps), v, Con{Fl.Frame{_, vs2}, Con{Fl.Frame{g, us}, gr}}))
      %ev : S.Rel(st, ps, wn, Fl.Step.ret(O(st, ps), v, Con{Fl.Frame{f, vs}, fr}), Fl.Step.ret(N(st, ps), v, Con{Fl.Frame{Gb.Fn.early(f), _}, Con{Fl.Frame{g, us}, gr}}))
      ret.early(st, ps, f, g, as, v, vs, us, fr, gr, wn, u, k, n, Eb.early(st, ps, good, f, f, g, as, at))

def ret(+st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), +v: Fl.Val, fs: Frs(), zs: Frs(), +wn: Nat, on: S.On(st, ps, wn, fs, zs)) -> S.Rel(st, ps, wn, Fl.Step.ret(O(st, ps), v, fs), Fl.Step.ret(N(st, ps), v, zs)):
  match fs zs on:
    case Nil{} Nil{} _:
      {==}
    case Nil{} Con{+y, +gr} Tuple{k, _}:
      Empty.absurd(S.Rel(st, ps, wn, Fl.Step.ret(O(st, ps), v, Nil{}), Fl.Step.ret(N(st, ps), v, Con{y, gr})), k)
    case Con{+x, +fr} Nil{} Tuple{k, _}:
      Empty.absurd(S.Rel(st, ps, wn, Fl.Step.ret(O(st, ps), v, Con{x, fr}), Fl.Step.ret(N(st, ps), v, Nil{})), k)
    case Con{+x, +fr} Con{+y, Nil{}} Tuple{Tuple{e, k}, n}:
      ret.same(st, ps, good, v, x, y, fr, Nil{}, wn, e, k, n)
    case Con{+x, +fr} Con{+y, Con{+z, +gr}} Tuple{Inl{Tuple{e, k}}, n}:
      ret.same(st, ps, good, v, x, y, fr, Con{z, gr}, wn, e, k, n)
    case Con{+x, +fr} Con{+y, Con{+z, +gr}} Tuple{Inr{Tuple{h, k}}, n}:
      ret.pair(x, y, z, st, ps, good, v, fr, gr, wn, h, k, n)

# Values that run
# ---------------

def eval.pair(z: Bool, +st: Bls(), +ps: Pts(), +q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +fs: Frs(), +zs: Frs(), +wn: Nat, +on: S.On(st, ps, wn, fs, zs)) -> S.Rel(st, ps, wn, Fl.Step.eval.pair(z, q, a, b, fs), Fl.Step.eval.pair(z, q, a, b, zs)):
  match z:
    case True{}:
      eval.next(st, ps, Fl.Val.con{b, Fl.Val.nil{}}, Fl.Rt.pair_b(q), Fl.Val.con{a, Fl.Val.nil{}}, fs, zs, wn, on)
    case False{}:
      eval.next(st, ps, Fl.Val.con{a, Fl.Val.nil{}}, Fl.Rt.pair_a(q), Fl.Val.con{b, Fl.Val.nil{}}, fs, zs, wn, on)

def eval.two(tw: Maybe<&2, Fl.Two>, +st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), +v: Fl.Val, +fs: Frs(), +zs: Frs(), +wn: Nat, +on: S.On(st, ps, wn, fs, zs)) -> S.Rel(st, ps, wn, Fl.Step.eval.two(O(st, ps), tw, v, fs), Fl.Step.eval.two(N(st, ps), tw, v, zs)):
  match tw:
    case None{}:
      ret(st, ps, good, v, fs, zs, wn, on)
    case Some{Fl.Two{+q, +a, +b}}:
      eval.pair(Cd.Quan.is_dead(q), st, ps, q, a, b, fs, zs, wn, on)

def eval.run(v: Fl.Val, +st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), +fs: Frs(), +zs: Frs(), +wn: Nat, +on: S.On(st, ps, wn, fs, zs)) -> S.Rel(st, ps, wn, Fl.Step.eval.if(False{}, O(st, ps), v, fs), Fl.Step.eval.if(False{}, N(st, ps), v, zs)):
  match v:
    case Fl.Val.lab{+k0}:
      eval.two(Fl.Val.two(Fl.Val.lab{k0}), st, ps, good, Fl.Val.lab{k0}, fs, zs, wn, on)
    case Fl.Val.rfl{}:
      eval.two(Fl.Val.two(Fl.Val.rfl{}), st, ps, good, Fl.Val.rfl{}, fs, zs, wn, on)
    case Fl.Val.opq{}:
      eval.two(Fl.Val.two(Fl.Val.opq{}), st, ps, good, Fl.Val.opq{}, fs, zs, wn, on)
    case Fl.Val.tup{+q0, +a0, +b0}:
      eval.two(Fl.Val.two(Fl.Val.tup{q0, a0, b0}), st, ps, good, Fl.Val.tup{q0, a0, b0}, fs, zs, wn, on)
    case Fl.Val.ctor{+k0, +v0}:
      eval.two(Fl.Val.two(Fl.Val.ctor{k0, v0}), st, ps, good, Fl.Val.ctor{k0, v0}, fs, zs, wn, on)
    case Fl.Val.nat{+n0}:
      eval.two(Fl.Val.two(Fl.Val.nat{n0}), st, ps, good, Fl.Val.nat{n0}, fs, zs, wn, on)
    case Fl.Val.u32{+x0}:
      eval.two(Fl.Val.two(Fl.Val.u32{x0}), st, ps, good, Fl.Val.u32{x0}, fs, zs, wn, on)
    case Fl.Val.word{+n0, +w0}:
      eval.two(Fl.Val.two(Fl.Val.word{n0, w0}), st, ps, good, Fl.Val.word{n0, w0}, fs, zs, wn, on)
    case Fl.Val.odd{+k0}:
      eval.two(Fl.Val.two(Fl.Val.odd{k0}), st, ps, good, Fl.Val.odd{k0}, fs, zs, wn, on)
    case Fl.Val.fun{+f0, +v0}:
      eval.two(Fl.Val.two(Fl.Val.fun{f0, v0}), st, ps, good, Fl.Val.fun{f0, v0}, fs, zs, wn, on)
    case Fl.Val.exp{+f0, +v0}:
      S.enter(st, ps, good, f0, Fl.Way.exp{}, v0, fs, zs, wn, on)
    case Fl.Val.nil{}:
      eval.two(Fl.Val.two(Fl.Val.nil{}), st, ps, good, Fl.Val.nil{}, fs, zs, wn, on)
    case Fl.Val.con{+a0, +b0}:
      eval.two(Fl.Val.two(Fl.Val.con{a0, b0}), st, ps, good, Fl.Val.con{a0, b0}, fs, zs, wn, on)

def eval.if(z: Bool, +st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), +v: Fl.Val, +fs: Frs(), +zs: Frs(), +wn: Nat, +on: S.On(st, ps, wn, fs, zs)) -> S.Rel(st, ps, wn, Fl.Step.eval.if(z, O(st, ps), v, fs), Fl.Step.eval.if(z, N(st, ps), v, zs)):
  match z:
    case True{}:
      ret(st, ps, good, v, fs, zs, wn, on)
    case False{}:
      eval.run(v, st, ps, good, fs, zs, wn, on)

def app.if(z: Bool, +y: Bool, +st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), +c: Fl.Code, +vs: Fl.Val, +fs: Frs(), +zs: Frs(), +wn: Nat, +on: S.On(st, ps, wn, fs, zs), +gc: Go(ps, h, all, t, c)) -> S.Rel(st, ps, wn, Fl.Step.app.if(z, y, c, vs, fs), Fl.Step.app.if(z, y, C(c, t), vs, zs)):
  match z:
    case True{}:
      S.start(y, st, ps, h, all, t, c, vs, fs, zs, wn, on, gc)
    case False{}:
      Unit{}

def app.way(w: Fl.Way, +st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), +f: Nt.Fn, +n: Nat, +c: Fl.Code, +d: Bool, +vs: Fl.Val, +fs: Frs(), +zs: Frs(), +wn: Nat, +on: S.On(st, ps, wn, fs, zs), +gc: Go(ps, h, all, t, c)) -> S.Rel(st, ps, wn, Fl.Step.app.enter(Some{Fl.Block{f, w, n, c}}, d, vs, fs), Fl.Step.app.enter(Some{Fl.Block{f, w, n, C(c, t)}}, d, vs, zs)):
  match w:
    case Fl.Way.fun{+d2}:
      app.if(Nt.Bool.is_eq(d, d2), Nat.is_eq(n, Fl.Val.length(vs)), st, ps, h, all, t, c, vs, fs, zs, wn, on, gc)
    case Fl.Way.run{}:
      Unit{}
    case Fl.Way.exp{}:
      Unit{}
    case Fl.Way.frame{}:
      Unit{}

def app.plain(+st: Bls(), +ps: Pts(), +x: Fl.Block, +d: Bool, +vs: Fl.Val, +fs: Frs(), +zs: Frs(), +wn: Nat, +on: S.On(st, ps, wn, fs, zs), r: Eb.Plain(ps, x)) -> S.Rel(st, ps, wn, Fl.Step.app.enter(Some{x}, d, vs, fs), Fl.Step.app.enter(Some{x}, d, vs, zs)):
  (+f1, r1) = r
  (+w1, r2) = r1
  (+n, r3) = r2
  (+c, r4) = r3
  (+h, r5) = r4
  (+all, r6) = r5
  (gc, e) = r6
  %Equal.sym(Fl.Block, x, Fl.Block{f1, w1, n, c}, e) : S.Rel(st, ps, wn, Fl.Step.app.enter(Some{_}, d, vs, fs), Fl.Step.app.enter(Some{_}, d, vs, zs))
  %Sy.code.empty(c) : S.Rel(st, ps, wn, Fl.Step.app.enter(Some{Fl.Block{f1, w1, n, c}}, d, vs, fs), Fl.Step.app.enter(Some{Fl.Block{f1, w1, n, _}}, d, vs, zs))
  app.way(w1, st, ps, h, all, Sy.E(), f1, n, c, d, vs, fs, zs, wn, on, gc)

def app.of(a: May(), +b: May(), +st: Bls(), +ps: Pts(), +f: Nt.Fn, +d: Bool, +vs: Fl.Val, +fs: Frs(), +zs: Frs(), +wn: Nat, +on: S.On(st, ps, wn, fs, zs), r: F.Twins(ps, f, a, b)) -> S.Rel(st, ps, wn, Fl.Step.app.enter(a, d, vs, fs), Fl.Step.app.enter(b, d, vs, zs)):
  match a r:
    case None{} _:
      Unit{}
    case Some{+x} Tuple{+e, h}:
      %Equal.sym(May(), b, Some{x}, e) : S.Rel(st, ps, wn, Fl.Step.app.enter(Some{x}, d, vs, fs), Fl.Step.app.enter(_, d, vs, zs))
      app.plain(st, ps, x, d, vs, fs, zs, wn, on, Eb.plain(x, ps, f, h))

def app(v: Fl.Val, +st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), +d: Bool, +y: Fl.Val, +fs: Frs(), +zs: Frs(), +wn: Nat, +on: S.On(st, ps, wn, fs, zs)) -> S.Rel(st, ps, wn, Fl.Step.app(O(st, ps), d, v, y, fs), Fl.Step.app(N(st, ps), d, v, y, zs)):
  match v:
    case Fl.Val.lab{+k0}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{+q0, +a0, +b0}:
      Unit{}
    case Fl.Val.ctor{+k0, +v0}:
      Unit{}
    case Fl.Val.nat{+n0}:
      Unit{}
    case Fl.Val.u32{+x0}:
      Unit{}
    case Fl.Val.word{+n0, +w0}:
      Unit{}
    case Fl.Val.odd{+k0}:
      Unit{}
    case Fl.Val.fun{+f0, +v0}:
      app.of(Fl.Block.find(O(st, ps), f0), Fl.Block.find(N(st, ps), f0), st, ps, f0, d, Fl.Val.con{y, v0}, fs, zs, wn, on, Eb.twins(st, ps, good, f0))
    case Fl.Val.exp{+f0, +v0}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{+a0, +b0}:
      Unit{}

def rest(xs: Fl.Val, +st: Bls(), +ps: Pts(), +z: Bool, +fs: Frs(), +zs: Frs(), +wn: Nat, +on: S.On(st, ps, wn, fs, zs)) -> S.On(st, ps, wn, Fl.Step.apply.rest(z, xs, fs), Fl.Step.apply.rest(z, xs, zs)):
  match xs:
    case Fl.Val.lab{+k0}:
      S.on.push(st, ps, Fl.Frame{Fl.Rt.apply(z), Fl.Val.con{Fl.Val.lab{k0}, Fl.Val.nil{}}}, fs, zs, wn, on)
    case Fl.Val.rfl{}:
      S.on.push(st, ps, Fl.Frame{Fl.Rt.apply(z), Fl.Val.con{Fl.Val.rfl{}, Fl.Val.nil{}}}, fs, zs, wn, on)
    case Fl.Val.opq{}:
      S.on.push(st, ps, Fl.Frame{Fl.Rt.apply(z), Fl.Val.con{Fl.Val.opq{}, Fl.Val.nil{}}}, fs, zs, wn, on)
    case Fl.Val.tup{+q0, +a0, +b0}:
      S.on.push(st, ps, Fl.Frame{Fl.Rt.apply(z), Fl.Val.con{Fl.Val.tup{q0, a0, b0}, Fl.Val.nil{}}}, fs, zs, wn, on)
    case Fl.Val.ctor{+k0, +v0}:
      S.on.push(st, ps, Fl.Frame{Fl.Rt.apply(z), Fl.Val.con{Fl.Val.ctor{k0, v0}, Fl.Val.nil{}}}, fs, zs, wn, on)
    case Fl.Val.nat{+n0}:
      S.on.push(st, ps, Fl.Frame{Fl.Rt.apply(z), Fl.Val.con{Fl.Val.nat{n0}, Fl.Val.nil{}}}, fs, zs, wn, on)
    case Fl.Val.u32{+x0}:
      S.on.push(st, ps, Fl.Frame{Fl.Rt.apply(z), Fl.Val.con{Fl.Val.u32{x0}, Fl.Val.nil{}}}, fs, zs, wn, on)
    case Fl.Val.word{+n0, +w0}:
      S.on.push(st, ps, Fl.Frame{Fl.Rt.apply(z), Fl.Val.con{Fl.Val.word{n0, w0}, Fl.Val.nil{}}}, fs, zs, wn, on)
    case Fl.Val.odd{+k0}:
      S.on.push(st, ps, Fl.Frame{Fl.Rt.apply(z), Fl.Val.con{Fl.Val.odd{k0}, Fl.Val.nil{}}}, fs, zs, wn, on)
    case Fl.Val.fun{+f0, +v0}:
      S.on.push(st, ps, Fl.Frame{Fl.Rt.apply(z), Fl.Val.con{Fl.Val.fun{f0, v0}, Fl.Val.nil{}}}, fs, zs, wn, on)
    case Fl.Val.exp{+f0, +v0}:
      S.on.push(st, ps, Fl.Frame{Fl.Rt.apply(z), Fl.Val.con{Fl.Val.exp{f0, v0}, Fl.Val.nil{}}}, fs, zs, wn, on)
    case Fl.Val.nil{}:
      on
    case Fl.Val.con{+a0, +b0}:
      S.on.push(st, ps, Fl.Frame{Fl.Rt.apply(z), Fl.Val.con{Fl.Val.con{a0, b0}, Fl.Val.nil{}}}, fs, zs, wn, on)

def apply.if(d: Bool, z: Bool, +st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), +v: Fl.Val, +y: Fl.Val, +fs: Frs(), +zs: Frs(), +wn: Nat, +on: S.On(st, ps, wn, fs, zs)) -> S.Rel(st, ps, wn, Fl.Step.apply.if(d, z, O(st, ps), v, y, fs), Fl.Step.apply.if(d, z, N(st, ps), v, y, zs)):
  match d z:
    case True{} _:
      app(v, st, ps, good, True{}, y, fs, zs, wn, on)
    case False{} False{}:
      app(v, st, ps, good, False{}, y, fs, zs, wn, on)
    case False{} True{}:
      eval.next(st, ps, Fl.Val.con{y, Fl.Val.nil{}}, Fl.Rt.app(), Fl.Val.con{v, Fl.Val.nil{}}, fs, zs, wn, on)

def apply.tail(b: Fl.Val, +st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), +k: List<&2, Word(8n)>, +z: Bool, +v: Fl.Val, +fs: Frs(), +zs: Frs(), +wn: Nat, +on: S.On(st, ps, wn, fs, zs)) -> S.Rel(st, ps, wn, Fl.Step.apply(O(st, ps), z, v, Fl.Val.con{Fl.Val.lab{k}, b}, fs), Fl.Step.apply(N(st, ps), z, v, Fl.Val.con{Fl.Val.lab{k}, b}, zs)):
  match b:
    case Fl.Val.lab{+k0}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{+q0, +a0, +b0}:
      Unit{}
    case Fl.Val.ctor{+k0, +v0}:
      Unit{}
    case Fl.Val.nat{+n0}:
      Unit{}
    case Fl.Val.u32{+x0}:
      Unit{}
    case Fl.Val.word{+n0, +w0}:
      Unit{}
    case Fl.Val.odd{+k0}:
      Unit{}
    case Fl.Val.fun{+f0, +v0}:
      Unit{}
    case Fl.Val.exp{+f0, +v0}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{+a0, +b0}:
      apply.if(Sd.Name.is_eq(k, Cd.Name.quan(True{})), z, st, ps, good, v, a0, Fl.Step.apply.rest(z, b0, fs), Fl.Step.apply.rest(z, b0, zs), wn, rest(b0, st, ps, z, fs, zs, wn, on))

def apply.con(a: Fl.Val, +b: Fl.Val, +st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), +z: Bool, +v: Fl.Val, +fs: Frs(), +zs: Frs(), +wn: Nat, +on: S.On(st, ps, wn, fs, zs)) -> S.Rel(st, ps, wn, Fl.Step.apply(O(st, ps), z, v, Fl.Val.con{a, b}, fs), Fl.Step.apply(N(st, ps), z, v, Fl.Val.con{a, b}, zs)):
  match a:
    case Fl.Val.lab{+k0}:
      apply.tail(b, st, ps, good, k0, z, v, fs, zs, wn, on)
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{+q0, +a0, +b0}:
      Unit{}
    case Fl.Val.ctor{+k0, +v0}:
      Unit{}
    case Fl.Val.nat{+n0}:
      Unit{}
    case Fl.Val.u32{+x0}:
      Unit{}
    case Fl.Val.word{+n0, +w0}:
      Unit{}
    case Fl.Val.odd{+k0}:
      Unit{}
    case Fl.Val.fun{+f0, +v0}:
      Unit{}
    case Fl.Val.exp{+f0, +v0}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{+a0, +b0}:
      Unit{}

def apply(xs: Fl.Val, +st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), +z: Bool, +v: Fl.Val, +fs: Frs(), +zs: Frs(), +wn: Nat, +on: S.On(st, ps, wn, fs, zs)) -> S.Rel(st, ps, wn, Fl.Step.apply(O(st, ps), z, v, xs, fs), Fl.Step.apply(N(st, ps), z, v, xs, zs)):
  match xs:
    case Fl.Val.lab{+k0}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{+q0, +a0, +b0}:
      Unit{}
    case Fl.Val.ctor{+k0, +v0}:
      Unit{}
    case Fl.Val.nat{+n0}:
      Unit{}
    case Fl.Val.u32{+x0}:
      Unit{}
    case Fl.Val.word{+n0, +w0}:
      Unit{}
    case Fl.Val.odd{+k0}:
      Unit{}
    case Fl.Val.fun{+f0, +v0}:
      Unit{}
    case Fl.Val.exp{+f0, +v0}:
      Unit{}
    case Fl.Val.nil{}:
      ret(st, ps, good, v, fs, zs, wn, on)
    case Fl.Val.con{+a0, +b0}:
      apply.con(a0, b0, st, ps, good, z, v, fs, zs, wn, on)

def min.of(m: Maybe<Bk.Term>, +st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), +fs: Frs(), +zs: Frs(), +wn: Nat, +on: S.On(st, ps, wn, fs, zs)) -> S.Rel(st, ps, wn, Fl.Step.min.of(m, O(st, ps), fs), Fl.Step.min.of(m, N(st, ps), zs)):
  match m:
    case None{}:
      Unit{}
    case Some{Bk.Term.Var{+i}}:
      Unit{}
    case Some{Bk.Term.Ref{+k}}:
      Unit{}
    case Some{Bk.Term.Ann{+a, +b}}:
      Unit{}
    case Some{Bk.Term.Let{+q, +a, +b}}:
      Unit{}
    case Some{Bk.Term.Typ{+a}}:
      Unit{}
    case Some{Bk.Term.Min{+a, +b}}:
      Unit{}
    case Some{Bk.Term.All{+q, +a, +b}}:
      Unit{}
    case Some{Bk.Term.Lam{+q, +a}}:
      Unit{}
    case Some{Bk.Term.App{+q, +a, +b}}:
      Unit{}
    case Some{Bk.Term.Sig{+q, +a, +b}}:
      Unit{}
    case Some{Bk.Term.Tup{+q, +a, +b}}:
      Unit{}
    case Some{Bk.Term.Prj{+a}}:
      Unit{}
    case Some{Bk.Term.Enu{+ks}}:
      Unit{}
    case Some{Bk.Term.Lab{+k}}:
      ret(st, ps, good, Fl.Val.lab{k}, fs, zs, wn, on)
    case Some{Bk.Term.Mat{+k, +a, +b}}:
      Unit{}
    case Some{Bk.Term.Efq{}}:
      Unit{}
    case Some{Bk.Term.Eql{+a, +b, +c}}:
      Unit{}
    case Some{Bk.Term.Rfl{}}:
      Unit{}
    case Some{Bk.Term.Rwt{+a, +b, +c}}:
      Unit{}

def min.right(b: Fl.Val, +k: List<&2, Word(8n)>, +st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), +fs: Frs(), +zs: Frs(), +wn: Nat, +on: S.On(st, ps, wn, fs, zs)) -> S.Rel(st, ps, wn, Fl.Step.min(Fl.Val.lab{k}, b, O(st, ps), fs), Fl.Step.min(Fl.Val.lab{k}, b, N(st, ps), zs)):
  match b:
    case Fl.Val.lab{+k0}:
      min.of(El.Eval.meet(Bk.Term.Lab{k}, Bk.Term.Lab{k0}), st, ps, good, fs, zs, wn, on)
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{+q0, +a0, +b0}:
      Unit{}
    case Fl.Val.ctor{+k0, +v0}:
      Unit{}
    case Fl.Val.nat{+n0}:
      Unit{}
    case Fl.Val.u32{+x0}:
      Unit{}
    case Fl.Val.word{+n0, +w0}:
      Unit{}
    case Fl.Val.odd{+k0}:
      Unit{}
    case Fl.Val.fun{+f0, +v0}:
      Unit{}
    case Fl.Val.exp{+f0, +v0}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{+a0, +b0}:
      Unit{}

def min(a: Fl.Val, +b: Fl.Val, +st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), +fs: Frs(), +zs: Frs(), +wn: Nat, +on: S.On(st, ps, wn, fs, zs)) -> S.Rel(st, ps, wn, Fl.Step.min(a, b, O(st, ps), fs), Fl.Step.min(a, b, N(st, ps), zs)):
  match a:
    case Fl.Val.lab{+k0}:
      min.right(b, k0, st, ps, good, fs, zs, wn, on)
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{+q0, +a0, +b0}:
      Unit{}
    case Fl.Val.ctor{+k0, +v0}:
      Unit{}
    case Fl.Val.nat{+n0}:
      Unit{}
    case Fl.Val.u32{+x0}:
      Unit{}
    case Fl.Val.word{+n0, +w0}:
      Unit{}
    case Fl.Val.odd{+k0}:
      Unit{}
    case Fl.Val.fun{+f0, +v0}:
      Unit{}
    case Fl.Val.exp{+f0, +v0}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{+a0, +b0}:
      Unit{}
