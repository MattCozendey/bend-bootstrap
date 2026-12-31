# frames in time: the end of a block, and the step of each code
# ==============================================================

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
import ./hoist_step.bend as S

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

def X(+st: Bls(), +ps: Pts(), fs: Frs()) -> Frs():
  S.X(st, ps, fs)

def W(+st: Bls(), +ps: Pts(), fs: Frs()) -> Nat:
  S.W(st, ps, fs)

def C(c: Fl.Code, +t: Gb.Hoists()) -> Fl.Code:
  Gb.Code.hoist(c, t)

def Go(ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), c: Fl.Code) -> Data:
  S.Go(ps, h, all, t, c)

def SR(+st: Bls(), +ps: Pts(), +fs: Frs(), a: Fl.Step, b: Fl.Step) -> Data:
  S.SR(st, ps, fs, a, b)

def At(ps: Pts(), +f: Nt.Fn) -> Hm():
  H.Parts.at(ps, f)

# Frames that do nothing
# ----------------------

def stack.none(+st: Bls(), +ps: Pts(), +f: Nt.Fn, +vs: Fl.Val, +fs: Frs(), e: {At(ps, f) == None{} : Hm()}) -> {X(st, ps, Con{Fl.Frame{f, vs}, fs}) == Con{Fl.Frame{f, vs}, X(st, ps, fs)} : Frs()}:
  %Equal.sym(Hm(), At(ps, f), None{}, e) : {Con{Fl.Frame{f, vs}, H.Hoist.under(_, vs, X(st, ps, fs))} == Con{Fl.Frame{f, vs}, X(st, ps, fs)} : Frs()}
  {==}

def more.none(+st: Bls(), +ps: Pts(), +f: Nt.Fn, +vs: Fl.Val, +fs: Frs(), e: {At(ps, f) == None{} : Hm()}) -> {W(st, ps, Con{Fl.Frame{f, vs}, fs}) == W(st, ps, fs) : Nat}:
  %Equal.sym(Hm(), At(ps, f), None{}, e) : {Nat.add(H.Hoist.count(_), W(st, ps, fs)) == W(st, ps, fs) : Nat}
  {==}

# go on with c under a frame that does nothing
def under.none(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), +c: Fl.Code, +e: Fl.Val, +f: Nt.Fn, +vs: Fl.Val, +fs: Frs(), +n: {At(ps, f) == None{} : Hm()}, +gc: Go(ps, h, all, t, c)) -> SR(st, ps, fs, Fl.Step.next{Fl.State{c, e, Con{Fl.Frame{f, vs}, fs}}}, Fl.Step.next{Fl.State{C(c, t), e, Con{Fl.Frame{f, vs}, X(st, ps, fs)}}}):
  Inl{(more.none(st, ps, f, vs, fs, n), (h, (all, (t, (gc, Equal.cong(Frs(), Fl.State, z => Fl.State{C(c, t), e, z}, X(st, ps, Con{Fl.Frame{f, vs}, fs}), Con{Fl.Frame{f, vs}, X(st, ps, fs)}, stack.none(st, ps, f, vs, fs, n)))))))}

# the value of a level under a frame of the runtime
def eval.next(+st: Bls(), +ps: Pts(), +e: Fl.Val, +f: Nt.Fn, +vs: Fl.Val, +fs: Frs(), +r: Tr(H.Fn.is_rt(f))) -> SR(st, ps, fs, Fl.Step.next{Fl.State{Fl.Code.eval{Fl.Atom.loc{0n}}, e, Con{Fl.Frame{f, vs}, fs}}}, Fl.Step.next{Fl.State{Fl.Code.eval{Fl.Atom.loc{0n}}, e, Con{Fl.Frame{f, vs}, X(st, ps, fs)}}}):
  under.none(st, ps, Nt.Home.rt{}, Nil{}, Sy.E(), Fl.Code.eval{Fl.Atom.loc{0n}}, e, f, vs, fs, E.at.rt(ps, f, r), (Inl{({==}, {==})}, {==}))

# A value for a frame
# -------------------

def late(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), +g: Nt.Fn, +as: E.Atoms(), +c: Fl.Code, +v: Fl.Val, +vs: Fl.Val, +fs: Frs(), +w: E.Where(ps, h, all, t), +o: Tr(H.Code.is_framed(Fl.Code.push{g, as, c}, h, all)), +n: {At(ps, g) == None{} : Hm()}, k: S.Alikes(v, Fl.Val.opq{}, vs, as)) ->
  S.Late(st, ps, 1n+W(st, ps, fs), Fl.State{Fl.Code.push{g, as, c}, Fl.Val.con{v, vs}, fs}, Fl.State{C(c, t), Fl.Val.con{v, vs}, Con{Fl.Frame{g, Maybe.default(&2, Fl.Val, Fl.Atom.vals(Fl.Val.con{Fl.Val.opq{}, vs}, as), Fl.Val.nil{})}, X(st, ps, fs)}}):
  (+r, k1) = k
  (e1, e2) = k1
  +e = {Fl.Val.con{v, vs} : Fl.Val}
  (Fl.State{c, e, Con{Fl.Frame{g, r}, fs}},
    ((%Equal.sym(Vm(), Fl.Atom.vals(e, as), Some{r}, e1) : {Fl.Step.with(_, z => Fl.Step.next{Fl.State{c, e, Con{Fl.Frame{g, z}, fs}}}) == Fl.Step.next{Fl.State{c, e, Con{Fl.Frame{g, r}, fs}}} : Fl.Step}; {==}),
    (Equal.cong(Nat, Nat, z => 1n+z, W(st, ps, Con{Fl.Frame{g, r}, fs}), W(st, ps, fs), more.none(st, ps, g, r, fs, n)),
    (h, (all, (t, ((w, K.and.r(H.Push.is_framed(g, List.length(&2, Fl.Atom, as), h, all), H.Code.is_framed(c, h, all), o)),
      (%Equal.sym(Vm(), Fl.Atom.vals(Fl.Val.con{Fl.Val.opq{}, vs}, as), Some{r}, e2) : {Fl.State{C(c, t), e, X(st, ps, Con{Fl.Frame{g, r}, fs})} == Fl.State{C(c, t), e, Con{Fl.Frame{g, Maybe.default(&2, Fl.Val, _, Fl.Val.nil{})}, X(st, ps, fs)}} : Fl.State};
        Equal.cong(Frs(), Fl.State, z => Fl.State{C(c, t), e, z}, X(st, ps, Con{Fl.Frame{g, r}, fs}), Con{Fl.Frame{g, r}, X(st, ps, fs)}, stack.none(st, ps, g, r, fs, n))))))))))

def ret.early.if(z: Bool, +st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), +g: Nt.Fn, +as: E.Atoms(), +c: Fl.Code, +n: Nat, +v: Fl.Val, +vs: Fl.Val, +fs: Frs(), +q: {Nat.is_eq(n, 1n+Fl.Val.length(vs)) == z : Bool}, +w: E.Where(ps, h, all, t), +o: Tr(H.Code.is_framed(Fl.Code.push{g, as, c}, h, all)), +i: Tr(Gb.Atoms.are_early(as)), +b: Tr(H.Atoms.are_below(as, n)), +m: {At(ps, g) == None{} : Hm()}) ->
  S.Rel(st, ps, 1n+W(st, ps, fs), Fl.Step.start(z, Fl.Code.push{g, as, c}, Fl.Val.con{v, vs}, fs), Fl.Step.start(z, C(c, t), Fl.Val.con{v, vs}, Con{Fl.Frame{g, Maybe.default(&2, Fl.Val, Fl.Atom.vals(Fl.Val.con{Fl.Val.opq{}, vs}, as), Fl.Val.nil{})}, X(st, ps, fs)})):
  match z:
    case False{}:
      Unit{}
    case True{}:
      Inr{late(st, ps, h, all, t, g, as, c, v, vs, fs, w, o, m, S.alikes(as, v, Fl.Val.opq{}, vs, i, (%K.eq.nat(n, 1n+Fl.Val.length(vs), q) : Tr(H.Atoms.are_below(as, _)); b)))}

def To.frame(+st: Bls(), +ps: Pts(), +m: Hm(), +a: Fl.Block, +b: Fl.Block, +v: Fl.Val, +vs: Fl.Val, +fs: Frs()) -> Data:
  S.Rel(st, ps, Nat.add(H.Hoist.count(m), W(st, ps, fs)), Fl.Step.enter(Some{a}, Fl.Way.frame{}, Fl.Val.con{v, vs}, fs), Fl.Step.enter(Some{b}, Fl.Way.frame{}, Fl.Val.con{v, vs}, H.Hoist.under(m, vs, X(st, ps, fs))))

def ret.early(+st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +f: Nt.Fn, +a: Fl.Block, +b: Fl.Block, +v: Fl.Val, +vs: Fl.Val, +fs: Frs(), r: E.Early(ps, f, a, b)) -> To.frame(st, ps, At(ps, f), a, b, v, vs, fs):
  (+g, r1) = r
  (+as, r2) = r1
  (+n, r3) = r2
  (+c, r4) = r3
  (+h, r5) = r4
  (+all, r6) = r5
  (+t, r7) = r6
  (w1, r8) = r7
  (+w, +o) = w1
  (b1, r9) = r8
  (+i, b2) = b1
  (+u, +m) = b2
  (at, r10) = r9
  (ea, eb) = r10
  %Equal.sym(Fl.Block, a, Fl.Block{f, Fl.Way.frame{}, n, Fl.Code.push{g, as, c}}, ea) : To.frame(st, ps, At(ps, f), _, b, v, vs, fs)
  %Equal.sym(Fl.Block, b, Fl.Block{f, Fl.Way.frame{}, n, C(c, t)}, eb) : To.frame(st, ps, At(ps, f), Fl.Block{f, Fl.Way.frame{}, n, Fl.Code.push{g, as, c}}, _, v, vs, fs)
  %Equal.sym(Hm(), At(ps, f), Some{Gb.Hoist{f, g, as}}, at) : To.frame(st, ps, _, Fl.Block{f, Fl.Way.frame{}, n, Fl.Code.push{g, as, c}}, Fl.Block{f, Fl.Way.frame{}, n, C(c, t)}, v, vs, fs)
  ret.early.if(Nat.is_eq(n, 1n+Fl.Val.length(vs)), st, ps, h, all, t, g, as, c, n, v, vs, fs, {==}, w, o, i, u,
    Equal.trans(Hm(), At(ps, g), Gb.Hoists.get(t, g), None{}, E.push.at(ps, g, List.length(&2, Fl.Atom, as), h, all, t, w, S.named(st, ps, good), K.and.l(H.Push.is_framed(g, List.length(&2, Fl.Atom, as), h, all), H.Code.is_framed(c, h, all), o)), m))

def still.none(+ps: Pts(), +f: Nt.Fn, +a: Fl.Block, +b: Fl.Block, r: E.Still(ps, f, a, b)) -> {At(ps, f) == None{} : Hm()}:
  (+f1, r1) = r
  (+w1, r2) = r1
  (+n, r3) = r2
  (+c, r4) = r3
  (+h, r5) = r4
  (+all, r6) = r5
  (+t, r7) = r6
  (_, r8) = r7
  (e, _) = r8
  e

def early.some(+ps: Pts(), +f: Nt.Fn, +a: Fl.Block, +b: Fl.Block, r: E.Early(ps, f, a, b), e: {At(ps, f) == None{} : Hm()}) -> Empty:
  (+g, r1) = r
  (+as, r2) = r1
  (+n, r3) = r2
  (+c, r4) = r3
  (+h, r5) = r4
  (+all, r6) = r5
  (+t, r7) = r6
  (_, r8) = r7
  (_, r9) = r8
  (at, _) = r9
  K.none.some(Gb.Hoist, Empty, Gb.Hoist{f, g, as}, Equal.trans(Hm(), None{}, At(ps, f), Some{Gb.Hoist{f, g, as}}, Equal.sym(Hm(), At(ps, f), None{}, e), at))

def ret.of(a: May(), b: May(), +st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +f: Nt.Fn, +v: Fl.Val, +vs: Fl.Val, +fs: Frs(), r: E.Entered(ps, f, a, b)) ->
  S.Rel(st, ps, Nat.add(H.Hoist.count(At(ps, f)), W(st, ps, fs)), Fl.Step.enter(a, Fl.Way.frame{}, Fl.Val.con{v, vs}, fs), Fl.Step.enter(b, Fl.Way.frame{}, Fl.Val.con{v, vs}, H.Hoist.under(At(ps, f), vs, X(st, ps, fs)))):
  match a b r:
    case None{} None{} _:
      Unit{}
    case Some{+x} Some{+y} Inl{+z}:
      %Equal.sym(Hm(), At(ps, f), None{}, still.none(ps, f, x, y, z)) : To.frame(st, ps, _, x, y, v, vs, fs)
      S.enter.still(st, ps, f, x, y, Fl.Way.frame{}, Fl.Val.con{v, vs}, fs, z)
    case Some{+x} Some{+y} Inr{z}:
      ret.early(st, ps, good, f, x, y, v, vs, fs, z)
    case None{} Some{+y} z:
      Empty.absurd(S.Rel(st, ps, Nat.add(H.Hoist.count(At(ps, f)), W(st, ps, fs)), Fl.Step.enter(None{}, Fl.Way.frame{}, Fl.Val.con{v, vs}, fs), Fl.Step.enter(Some{y}, Fl.Way.frame{}, Fl.Val.con{v, vs}, H.Hoist.under(At(ps, f), vs, X(st, ps, fs)))), z)
    case Some{+x} None{} z:
      Empty.absurd(S.Rel(st, ps, Nat.add(H.Hoist.count(At(ps, f)), W(st, ps, fs)), Fl.Step.enter(Some{x}, Fl.Way.frame{}, Fl.Val.con{v, vs}, fs), Fl.Step.enter(None{}, Fl.Way.frame{}, Fl.Val.con{v, vs}, H.Hoist.under(At(ps, f), vs, X(st, ps, fs)))), z)

def ret(fs: Frs(), +st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +v: Fl.Val) -> SR(st, ps, fs, Fl.Step.ret(O(st, ps), v, fs), Fl.Step.ret(N(st, ps), v, X(st, ps, fs))):
  match fs:
    case Nil{}:
      ({==}, {==})
    case Con{Fl.Frame{+f, +vs}, +rest}:
      ret.of(Fl.Block.find(O(st, ps), f), Fl.Block.find(N(st, ps), f), st, ps, good, f, v, vs, rest, S.entered(st, ps, good, f))

# Values that run
# ---------------

def rt.a(q: Bk.Quan) -> Tr(H.Fn.is_rt(Fl.Rt.pair_a(q))):
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def rt.b(q: Bk.Quan) -> Tr(H.Fn.is_rt(Fl.Rt.pair_b(q))):
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def rt.apply(z: Bool) -> Tr(H.Fn.is_rt(Fl.Rt.apply(z))):
  match z:
    case False{}:
      {==}
    case True{}:
      {==}

def eval.pair(z: Bool, +st: Bls(), +ps: Pts(), +q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +fs: Frs()) -> SR(st, ps, fs, Fl.Step.eval.pair(z, q, a, b, fs), Fl.Step.eval.pair(z, q, a, b, X(st, ps, fs))):
  match z:
    case True{}:
      eval.next(st, ps, Fl.Val.con{b, Fl.Val.nil{}}, Fl.Rt.pair_b(q), Fl.Val.con{a, Fl.Val.nil{}}, fs, rt.b(q))
    case False{}:
      eval.next(st, ps, Fl.Val.con{a, Fl.Val.nil{}}, Fl.Rt.pair_a(q), Fl.Val.con{b, Fl.Val.nil{}}, fs, rt.a(q))

def eval.two(tw: Maybe<&2, Fl.Two>, +st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +v: Fl.Val, +fs: Frs()) -> SR(st, ps, fs, Fl.Step.eval.two(O(st, ps), tw, v, fs), Fl.Step.eval.two(N(st, ps), tw, v, X(st, ps, fs))):
  match tw:
    case None{}:
      ret(fs, st, ps, good, v)
    case Some{Fl.Two{+q, +a, +b}}:
      eval.pair(Cd.Quan.is_dead(q), st, ps, q, a, b, fs)

def eval.run(v: Fl.Val, +st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +fs: Frs()) -> SR(st, ps, fs, Fl.Step.eval.if(False{}, O(st, ps), v, fs), Fl.Step.eval.if(False{}, N(st, ps), v, X(st, ps, fs))):
  match v:
    case Fl.Val.lab{+k0}:
      eval.two(Fl.Val.two(Fl.Val.lab{k0}), st, ps, good, Fl.Val.lab{k0}, fs)
    case Fl.Val.rfl{}:
      eval.two(Fl.Val.two(Fl.Val.rfl{}), st, ps, good, Fl.Val.rfl{}, fs)
    case Fl.Val.opq{}:
      eval.two(Fl.Val.two(Fl.Val.opq{}), st, ps, good, Fl.Val.opq{}, fs)
    case Fl.Val.tup{+q0, +a0, +b0}:
      eval.two(Fl.Val.two(Fl.Val.tup{q0, a0, b0}), st, ps, good, Fl.Val.tup{q0, a0, b0}, fs)
    case Fl.Val.ctor{+k0, +v0}:
      eval.two(Fl.Val.two(Fl.Val.ctor{k0, v0}), st, ps, good, Fl.Val.ctor{k0, v0}, fs)
    case Fl.Val.nat{+n0}:
      eval.two(Fl.Val.two(Fl.Val.nat{n0}), st, ps, good, Fl.Val.nat{n0}, fs)
    case Fl.Val.u32{+x0}:
      eval.two(Fl.Val.two(Fl.Val.u32{x0}), st, ps, good, Fl.Val.u32{x0}, fs)
    case Fl.Val.word{+n0, +w0}:
      eval.two(Fl.Val.two(Fl.Val.word{n0, w0}), st, ps, good, Fl.Val.word{n0, w0}, fs)
    case Fl.Val.odd{+k0}:
      eval.two(Fl.Val.two(Fl.Val.odd{k0}), st, ps, good, Fl.Val.odd{k0}, fs)
    case Fl.Val.fun{+f0, +v0}:
      eval.two(Fl.Val.two(Fl.Val.fun{f0, v0}), st, ps, good, Fl.Val.fun{f0, v0}, fs)
    case Fl.Val.exp{+f0, +v0}:
      S.enter(st, ps, good, f0, Fl.Way.exp{}, v0, fs, {==})
    case Fl.Val.nil{}:
      eval.two(Fl.Val.two(Fl.Val.nil{}), st, ps, good, Fl.Val.nil{}, fs)
    case Fl.Val.con{+a0, +b0}:
      eval.two(Fl.Val.two(Fl.Val.con{a0, b0}), st, ps, good, Fl.Val.con{a0, b0}, fs)

def eval.if(z: Bool, +st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +v: Fl.Val, +fs: Frs()) -> SR(st, ps, fs, Fl.Step.eval.if(z, O(st, ps), v, fs), Fl.Step.eval.if(z, N(st, ps), v, X(st, ps, fs))):
  match z:
    case True{}:
      ret(fs, st, ps, good, v)
    case False{}:
      eval.run(v, st, ps, good, fs)

# Calls
# -----

def app.if(z: Bool, +y: Bool, +st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), +c: Fl.Code, +vs: Fl.Val, +fs: Frs(), +gc: Go(ps, h, all, t, c)) -> SR(st, ps, fs, Fl.Step.app.if(z, y, c, vs, fs), Fl.Step.app.if(z, y, C(c, t), vs, X(st, ps, fs))):
  match z:
    case True{}:
      S.start(y, st, ps, h, all, t, c, vs, fs, gc)
    case False{}:
      Unit{}

def app.way(w: Fl.Way, +st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), +f: Nt.Fn, +n: Nat, +c: Fl.Code, +d: Bool, +vs: Fl.Val, +fs: Frs(), +gc: Go(ps, h, all, t, c)) -> SR(st, ps, fs, Fl.Step.app.enter(Some{Fl.Block{f, w, n, c}}, d, vs, fs), Fl.Step.app.enter(Some{Fl.Block{f, w, n, C(c, t)}}, d, vs, X(st, ps, fs))):
  match w:
    case Fl.Way.fun{+d2}:
      app.if(Nt.Bool.is_eq(d, d2), Nat.is_eq(n, Fl.Val.length(vs)), st, ps, h, all, t, c, vs, fs, gc)
    case Fl.Way.run{}:
      Unit{}
    case Fl.Way.exp{}:
      Unit{}
    case Fl.Way.frame{}:
      Unit{}

def app.still(+st: Bls(), +ps: Pts(), +f: Nt.Fn, +a: Fl.Block, +b: Fl.Block, +d: Bool, +vs: Fl.Val, +fs: Frs(), r: E.Still(ps, f, a, b)) -> SR(st, ps, fs, Fl.Step.app.enter(Some{a}, d, vs, fs), Fl.Step.app.enter(Some{b}, d, vs, X(st, ps, fs))):
  (+f1, r1) = r
  (+w1, r2) = r1
  (+n, r3) = r2
  (+c, r4) = r3
  (+h, r5) = r4
  (+all, r6) = r5
  (+t, r7) = r6
  (gc, r8) = r7
  (_, r9) = r8
  (ea, eb) = r9
  %Equal.sym(Fl.Block, a, Fl.Block{f1, w1, n, c}, ea) : SR(st, ps, fs, Fl.Step.app.enter(Some{_}, d, vs, fs), Fl.Step.app.enter(Some{b}, d, vs, X(st, ps, fs)))
  %Equal.sym(Fl.Block, b, Fl.Block{f1, w1, n, C(c, t)}, eb) : SR(st, ps, fs, Fl.Step.app.enter(Some{Fl.Block{f1, w1, n, c}}, d, vs, fs), Fl.Step.app.enter(Some{_}, d, vs, X(st, ps, fs)))
  app.way(w1, st, ps, h, all, t, f1, n, c, d, vs, fs, gc)

def app.early(+st: Bls(), +ps: Pts(), +f: Nt.Fn, +a: Fl.Block, +b: Fl.Block, +d: Bool, +vs: Fl.Val, +fs: Frs(), r: E.Early(ps, f, a, b)) -> SR(st, ps, fs, Fl.Step.app.enter(Some{a}, d, vs, fs), Fl.Step.app.enter(Some{b}, d, vs, X(st, ps, fs))):
  (+g, r1) = r
  (+as, r2) = r1
  (+n, r3) = r2
  (+c, r4) = r3
  (+h, r5) = r4
  (+all, r6) = r5
  (+t, r7) = r6
  (_, r8) = r7
  (_, r9) = r8
  (_, r10) = r9
  (ea, eb) = r10
  %Equal.sym(Fl.Block, a, Fl.Block{f, Fl.Way.frame{}, n, Fl.Code.push{g, as, c}}, ea) : SR(st, ps, fs, Fl.Step.app.enter(Some{_}, d, vs, fs), Fl.Step.app.enter(Some{b}, d, vs, X(st, ps, fs)))
  %Equal.sym(Fl.Block, b, Fl.Block{f, Fl.Way.frame{}, n, C(c, t)}, eb) : SR(st, ps, fs, Fl.Step.app.enter(Some{Fl.Block{f, Fl.Way.frame{}, n, Fl.Code.push{g, as, c}}}, d, vs, fs), Fl.Step.app.enter(Some{_}, d, vs, X(st, ps, fs)))
  Unit{}

def app.of(a: May(), b: May(), +st: Bls(), +ps: Pts(), +f: Nt.Fn, +d: Bool, +vs: Fl.Val, +fs: Frs(), r: E.Entered(ps, f, a, b)) -> SR(st, ps, fs, Fl.Step.app.enter(a, d, vs, fs), Fl.Step.app.enter(b, d, vs, X(st, ps, fs))):
  match a b r:
    case None{} None{} _:
      Unit{}
    case Some{+x} Some{+y} Inl{z}:
      app.still(st, ps, f, x, y, d, vs, fs, z)
    case Some{+x} Some{+y} Inr{z}:
      app.early(st, ps, f, x, y, d, vs, fs, z)
    case None{} Some{+y} z:
      Empty.absurd(SR(st, ps, fs, Fl.Step.app.enter(None{}, d, vs, fs), Fl.Step.app.enter(Some{y}, d, vs, X(st, ps, fs))), z)
    case Some{+x} None{} z:
      Empty.absurd(SR(st, ps, fs, Fl.Step.app.enter(Some{x}, d, vs, fs), Fl.Step.app.enter(None{}, d, vs, X(st, ps, fs))), z)

def app(v: Fl.Val, +st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +d: Bool, +y: Fl.Val, +fs: Frs()) -> SR(st, ps, fs, Fl.Step.app(O(st, ps), d, v, y, fs), Fl.Step.app(N(st, ps), d, v, y, X(st, ps, fs))):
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
      app.of(Fl.Block.find(O(st, ps), f0), Fl.Block.find(N(st, ps), f0), st, ps, f0, d, Fl.Val.con{y, v0}, fs, S.entered(st, ps, good, f0))
    case Fl.Val.exp{+f0, +v0}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{+a0, +b0}:
      Unit{}

def Rest(+st: Bls(), +ps: Pts(), +z: Bool, +xs: Fl.Val, +fs: Frs()) -> Data:
  K.P2({X(st, ps, Fl.Step.apply.rest(z, xs, fs)) == Fl.Step.apply.rest(z, xs, X(st, ps, fs)) : Frs()}, {W(st, ps, Fl.Step.apply.rest(z, xs, fs)) == W(st, ps, fs) : Nat})

def rest(xs: Fl.Val, +st: Bls(), +ps: Pts(), +z: Bool, +fs: Frs()) -> Rest(st, ps, z, xs, fs):
  match xs:
    case Fl.Val.lab{+k0}:
      (stack.none(st, ps, Fl.Rt.apply(z), Fl.Val.con{Fl.Val.lab{k0}, Fl.Val.nil{}}, fs, E.at.rt(ps, Fl.Rt.apply(z), rt.apply(z))), more.none(st, ps, Fl.Rt.apply(z), Fl.Val.con{Fl.Val.lab{k0}, Fl.Val.nil{}}, fs, E.at.rt(ps, Fl.Rt.apply(z), rt.apply(z))))
    case Fl.Val.rfl{}:
      (stack.none(st, ps, Fl.Rt.apply(z), Fl.Val.con{Fl.Val.rfl{}, Fl.Val.nil{}}, fs, E.at.rt(ps, Fl.Rt.apply(z), rt.apply(z))), more.none(st, ps, Fl.Rt.apply(z), Fl.Val.con{Fl.Val.rfl{}, Fl.Val.nil{}}, fs, E.at.rt(ps, Fl.Rt.apply(z), rt.apply(z))))
    case Fl.Val.opq{}:
      (stack.none(st, ps, Fl.Rt.apply(z), Fl.Val.con{Fl.Val.opq{}, Fl.Val.nil{}}, fs, E.at.rt(ps, Fl.Rt.apply(z), rt.apply(z))), more.none(st, ps, Fl.Rt.apply(z), Fl.Val.con{Fl.Val.opq{}, Fl.Val.nil{}}, fs, E.at.rt(ps, Fl.Rt.apply(z), rt.apply(z))))
    case Fl.Val.tup{+q0, +a0, +b0}:
      (stack.none(st, ps, Fl.Rt.apply(z), Fl.Val.con{Fl.Val.tup{q0, a0, b0}, Fl.Val.nil{}}, fs, E.at.rt(ps, Fl.Rt.apply(z), rt.apply(z))), more.none(st, ps, Fl.Rt.apply(z), Fl.Val.con{Fl.Val.tup{q0, a0, b0}, Fl.Val.nil{}}, fs, E.at.rt(ps, Fl.Rt.apply(z), rt.apply(z))))
    case Fl.Val.ctor{+k0, +v0}:
      (stack.none(st, ps, Fl.Rt.apply(z), Fl.Val.con{Fl.Val.ctor{k0, v0}, Fl.Val.nil{}}, fs, E.at.rt(ps, Fl.Rt.apply(z), rt.apply(z))), more.none(st, ps, Fl.Rt.apply(z), Fl.Val.con{Fl.Val.ctor{k0, v0}, Fl.Val.nil{}}, fs, E.at.rt(ps, Fl.Rt.apply(z), rt.apply(z))))
    case Fl.Val.nat{+n0}:
      (stack.none(st, ps, Fl.Rt.apply(z), Fl.Val.con{Fl.Val.nat{n0}, Fl.Val.nil{}}, fs, E.at.rt(ps, Fl.Rt.apply(z), rt.apply(z))), more.none(st, ps, Fl.Rt.apply(z), Fl.Val.con{Fl.Val.nat{n0}, Fl.Val.nil{}}, fs, E.at.rt(ps, Fl.Rt.apply(z), rt.apply(z))))
    case Fl.Val.u32{+x0}:
      (stack.none(st, ps, Fl.Rt.apply(z), Fl.Val.con{Fl.Val.u32{x0}, Fl.Val.nil{}}, fs, E.at.rt(ps, Fl.Rt.apply(z), rt.apply(z))), more.none(st, ps, Fl.Rt.apply(z), Fl.Val.con{Fl.Val.u32{x0}, Fl.Val.nil{}}, fs, E.at.rt(ps, Fl.Rt.apply(z), rt.apply(z))))
    case Fl.Val.word{+n0, +w0}:
      (stack.none(st, ps, Fl.Rt.apply(z), Fl.Val.con{Fl.Val.word{n0, w0}, Fl.Val.nil{}}, fs, E.at.rt(ps, Fl.Rt.apply(z), rt.apply(z))), more.none(st, ps, Fl.Rt.apply(z), Fl.Val.con{Fl.Val.word{n0, w0}, Fl.Val.nil{}}, fs, E.at.rt(ps, Fl.Rt.apply(z), rt.apply(z))))
    case Fl.Val.odd{+k0}:
      (stack.none(st, ps, Fl.Rt.apply(z), Fl.Val.con{Fl.Val.odd{k0}, Fl.Val.nil{}}, fs, E.at.rt(ps, Fl.Rt.apply(z), rt.apply(z))), more.none(st, ps, Fl.Rt.apply(z), Fl.Val.con{Fl.Val.odd{k0}, Fl.Val.nil{}}, fs, E.at.rt(ps, Fl.Rt.apply(z), rt.apply(z))))
    case Fl.Val.fun{+f0, +v0}:
      (stack.none(st, ps, Fl.Rt.apply(z), Fl.Val.con{Fl.Val.fun{f0, v0}, Fl.Val.nil{}}, fs, E.at.rt(ps, Fl.Rt.apply(z), rt.apply(z))), more.none(st, ps, Fl.Rt.apply(z), Fl.Val.con{Fl.Val.fun{f0, v0}, Fl.Val.nil{}}, fs, E.at.rt(ps, Fl.Rt.apply(z), rt.apply(z))))
    case Fl.Val.exp{+f0, +v0}:
      (stack.none(st, ps, Fl.Rt.apply(z), Fl.Val.con{Fl.Val.exp{f0, v0}, Fl.Val.nil{}}, fs, E.at.rt(ps, Fl.Rt.apply(z), rt.apply(z))), more.none(st, ps, Fl.Rt.apply(z), Fl.Val.con{Fl.Val.exp{f0, v0}, Fl.Val.nil{}}, fs, E.at.rt(ps, Fl.Rt.apply(z), rt.apply(z))))
    case Fl.Val.nil{}:
      ({==}, {==})
    case Fl.Val.con{+a0, +b0}:
      (stack.none(st, ps, Fl.Rt.apply(z), Fl.Val.con{Fl.Val.con{a0, b0}, Fl.Val.nil{}}, fs, E.at.rt(ps, Fl.Rt.apply(z), rt.apply(z))), more.none(st, ps, Fl.Rt.apply(z), Fl.Val.con{Fl.Val.con{a0, b0}, Fl.Val.nil{}}, fs, E.at.rt(ps, Fl.Rt.apply(z), rt.apply(z))))

def apply.if(d: Bool, z: Bool, +st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +v: Fl.Val, +y: Fl.Val, +fs: Frs()) -> SR(st, ps, fs, Fl.Step.apply.if(d, z, O(st, ps), v, y, fs), Fl.Step.apply.if(d, z, N(st, ps), v, y, X(st, ps, fs))):
  match d z:
    case True{} _:
      app(v, st, ps, good, True{}, y, fs)
    case False{} False{}:
      app(v, st, ps, good, False{}, y, fs)
    case False{} True{}:
      eval.next(st, ps, Fl.Val.con{y, Fl.Val.nil{}}, Fl.Rt.app(), Fl.Val.con{v, Fl.Val.nil{}}, fs, {==})

def apply.rest(+st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +d: Bool, +z: Bool, +v: Fl.Val, +y: Fl.Val, +xs: Fl.Val, +fs: Frs(), r: Rest(st, ps, z, xs, fs)) ->
  SR(st, ps, fs, Fl.Step.apply.if(d, z, O(st, ps), v, y, Fl.Step.apply.rest(z, xs, fs)), Fl.Step.apply.if(d, z, N(st, ps), v, y, Fl.Step.apply.rest(z, xs, X(st, ps, fs)))):
  (e, w) = r
  +fs2 = Fl.Step.apply.rest(z, xs, fs)
  %w : S.Rel(st, ps, _, Fl.Step.apply.if(d, z, O(st, ps), v, y, fs2), Fl.Step.apply.if(d, z, N(st, ps), v, y, Fl.Step.apply.rest(z, xs, X(st, ps, fs))))
  %e : S.Rel(st, ps, W(st, ps, fs2), Fl.Step.apply.if(d, z, O(st, ps), v, y, fs2), Fl.Step.apply.if(d, z, N(st, ps), v, y, _))
  apply.if(d, z, st, ps, good, v, y, fs2)

def apply.tail(b: Fl.Val, +st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +k: List<&2, Word(8n)>, +z: Bool, +v: Fl.Val, +fs: Frs()) -> SR(st, ps, fs, Fl.Step.apply(O(st, ps), z, v, Fl.Val.con{Fl.Val.lab{k}, b}, fs), Fl.Step.apply(N(st, ps), z, v, Fl.Val.con{Fl.Val.lab{k}, b}, X(st, ps, fs))):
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
      apply.rest(st, ps, good, Sd.Name.is_eq(k, Cd.Name.quan(True{})), z, v, a0, b0, fs, rest(b0, st, ps, z, fs))

def apply.con(a: Fl.Val, +b: Fl.Val, +st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +z: Bool, +v: Fl.Val, +fs: Frs()) -> SR(st, ps, fs, Fl.Step.apply(O(st, ps), z, v, Fl.Val.con{a, b}, fs), Fl.Step.apply(N(st, ps), z, v, Fl.Val.con{a, b}, X(st, ps, fs))):
  match a:
    case Fl.Val.lab{+k0}:
      apply.tail(b, st, ps, good, k0, z, v, fs)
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

def apply(xs: Fl.Val, +st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +z: Bool, +v: Fl.Val, +fs: Frs()) -> SR(st, ps, fs, Fl.Step.apply(O(st, ps), z, v, xs, fs), Fl.Step.apply(N(st, ps), z, v, xs, X(st, ps, fs))):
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
      ret(fs, st, ps, good, v)
    case Fl.Val.con{+a0, +b0}:
      apply.con(a0, b0, st, ps, good, z, v, fs)

def min.of(m: Maybe<Bk.Term>, +st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +fs: Frs()) -> SR(st, ps, fs, Fl.Step.min.of(m, O(st, ps), fs), Fl.Step.min.of(m, N(st, ps), X(st, ps, fs))):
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
      ret(fs, st, ps, good, Fl.Val.lab{k})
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

def min.right(b: Fl.Val, +k: List<&2, Word(8n)>, +st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +fs: Frs()) -> SR(st, ps, fs, Fl.Step.min(Fl.Val.lab{k}, b, O(st, ps), fs), Fl.Step.min(Fl.Val.lab{k}, b, N(st, ps), X(st, ps, fs))):
  match b:
    case Fl.Val.lab{+k0}:
      min.of(El.Eval.meet(Bk.Term.Lab{k}, Bk.Term.Lab{k0}), st, ps, good, fs)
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

def min(a: Fl.Val, +b: Fl.Val, +st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +fs: Frs()) -> SR(st, ps, fs, Fl.Step.min(a, b, O(st, ps), fs), Fl.Step.min(a, b, N(st, ps), X(st, ps, fs))):
  match a:
    case Fl.Val.lab{+k0}:
      min.right(b, k0, st, ps, good, fs)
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
