# frames in time: runs
# ====================
#
# The step of each code, then the run: H.Turns.follow.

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
import ./hoist_act.bend as A
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf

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

# Pushes
# ------

def Inv2(+x: Vm(), +y: Vm(), +vs: Fl.Val) -> Data:
  Sigma<&2, &2, Fl.Val, +a => Sigma<&2, &2, Fl.Val, +b => K.P2(K.P2({x == Some{a} : Vm()}, {y == Some{b} : Vm()}), {Fl.Val.con{a, b} == vs : Fl.Val})>>

def con.inv(x: Vm(), y: Vm(), +vs: Fl.Val, e: {Fl.Atom.vals.con(x, y) == Some{vs} : Vm()}) -> Inv2(x, y, vs):
  match x y:
    case Some{+a} Some{+b}:
      (a, (b, (({==}, {==}), K.some.inj(Fl.Val, Fl.Val.con{a, b}, vs, e))))
    case Some{+a} None{}:
      K.none.some(Fl.Val, Inv2(Some{a}, None{}, vs), vs, e)
    case None{} Some{+b}:
      K.none.some(Fl.Val, Inv2(None{}, Some{b}, vs), vs, e)
    case None{} None{}:
      K.none.some(Fl.Val, Inv2(None{}, None{}, vs), vs, e)

def Atoms() -> Data:
  List<&2, Fl.Atom>

def As(as: Atoms(), p: Nat) -> Fl.Atom:
  Maybe.default(&2, Fl.Atom, List.get(&2, Fl.Atom, as, p), Fl.Atom.loc{0n})

def vals.at.con(+e: Fl.Val, +a: Fl.Atom, +rest: Atoms(), p: Nat, +vs: Fl.Val, +l: Tr(Nat.is_lt(p, 1n+List.length(&2, Fl.Atom, rest))), h: Inv2(Fl.Atom.val(e, a), Fl.Atom.vals(e, rest), vs),
  ih: @+q: Nat -> @+ws: Fl.Val -> @l: Tr(Nat.is_lt(q, List.length(&2, Fl.Atom, rest))) -> @g: {Fl.Atom.vals(e, rest) == Some{ws} : Vm()} -> {Fl.Atom.val(e, As(rest, q)) == Fl.Val.at(ws, q) : Vm()}) -> {Fl.Atom.val(e, As(Con{a, rest}, p)) == Fl.Val.at(vs, p) : Vm()}:
  match p h:
    case 0n Tuple{+x, Tuple{+xs, Tuple{Tuple{e1, _}, q}}}:
      %q : {Fl.Atom.val(e, As(Con{a, rest}, 0n)) == Fl.Val.at(_, 0n) : Vm()}
      e1
    case 1n+(+p1) Tuple{+x, Tuple{+xs, Tuple{Tuple{_, e2}, q}}}:
      %q : {Fl.Atom.val(e, As(Con{a, rest}, 1n+p1)) == Fl.Val.at(_, 1n+p1) : Vm()}
      ih(p1, xs, l, e2)

# the value of the level p of a frame with the values as
def vals.at(as: Atoms(), +e: Fl.Val, +p: Nat, +vs: Fl.Val, +l: Tr(Nat.is_lt(p, List.length(&2, Fl.Atom, as))), +h: {Fl.Atom.vals(e, as) == Some{vs} : Vm()}) -> {Fl.Atom.val(e, As(as, p)) == Fl.Val.at(vs, p) : Vm()}:
  match as:
    case Nil{}:
      K.lt.zero({Fl.Atom.val(e, As(Nil{}, p)) == Fl.Val.at(vs, p) : Vm()}, p, l)
    case Con{+a, +rest}:
      vals.at.con(e, a, rest, p, vs, l, con.inv(Fl.Atom.val(e, a), Fl.Atom.vals(e, rest), vs, h), +q => +ws => l2 => g => vals.at(rest, e, q, ws, l2, g))

def len.con(+e: Fl.Val, +a: Fl.Atom, +rest: Atoms(), +vs: Fl.Val, h: Inv2(Fl.Atom.val(e, a), Fl.Atom.vals(e, rest), vs), ih: @+ws: Fl.Val -> @g: {Fl.Atom.vals(e, rest) == Some{ws} : Vm()} -> {Fl.Val.length(ws) == List.length(&2, Fl.Atom, rest) : Nat}) -> {Fl.Val.length(vs) == 1n+List.length(&2, Fl.Atom, rest) : Nat}:
  (+x, h1) = h
  (+xs, h2) = h1
  (h3, q) = h2
  (_, e2) = h3
  %q : {Fl.Val.length(_) == 1n+List.length(&2, Fl.Atom, rest) : Nat}
  Equal.cong(Nat, Nat, z => 1n+z, Fl.Val.length(xs), List.length(&2, Fl.Atom, rest), ih(xs, e2))

def vals.len(as: Atoms(), +e: Fl.Val, +vs: Fl.Val, +h: {Fl.Atom.vals(e, as) == Some{vs} : Vm()}) -> {Fl.Val.length(vs) == List.length(&2, Fl.Atom, as) : Nat}:
  match as:
    case Nil{}:
      %K.some.inj(Fl.Val, Fl.Val.nil{}, vs, h) : {Fl.Val.length(_) == 0n : Nat}
      {==}
    case Con{+a, +rest}:
      len.con(e, a, rest, vs, con.inv(Fl.Atom.val(e, a), Fl.Atom.vals(e, rest), vs, h), +ws => g => vals.len(rest, e, ws, g))

def before.atom(a: Fl.Atom, +as: Atoms(), +e: Fl.Val, +vs: Fl.Val, +x: Fl.Val, +i: Tr(Gb.Atom.is_early(a)), +b: Tr(H.Atom.is_below(a, 1n+List.length(&2, Fl.Atom, as))), +h: {Fl.Atom.vals(e, as) == Some{vs} : Vm()}) -> {Fl.Atom.val(e, Gb.Atom.before(a, as)) == Fl.Atom.val(Fl.Val.con{x, vs}, a) : Vm()}:
  match a:
    case Fl.Atom.imm{+v}:
      {==}
    case Fl.Atom.loc{0n}:
      K.ff({Fl.Atom.val(e, Gb.Atom.before(Fl.Atom.loc{0n}, as)) == Fl.Atom.val(Fl.Val.con{x, vs}, Fl.Atom.loc{0n}) : Vm()}, i)
    case Fl.Atom.loc{1n+(+p)}:
      vals.at(as, e, p, vs, b, h)

# the values of g are the same before f waits
def before(bs: Atoms(), +as: Atoms(), +e: Fl.Val, +vs: Fl.Val, +x: Fl.Val, +i: Tr(Gb.Atoms.are_early(bs)), +b: Tr(H.Atoms.are_below(bs, 1n+List.length(&2, Fl.Atom, as))), +h: {Fl.Atom.vals(e, as) == Some{vs} : Vm()}) -> {Fl.Atom.vals(e, Gb.Atoms.before(bs, as)) == Fl.Atom.vals(Fl.Val.con{x, vs}, bs) : Vm()}:
  match bs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      +n = {1n+List.length(&2, Fl.Atom, as) : Nat}
      %before.atom(a, as, e, vs, x, K.and.l(Gb.Atom.is_early(a), Gb.Atoms.are_early(rest), i), K.and.l(H.Atom.is_below(a, n), H.Atoms.are_below(rest, n), b), h) : {Fl.Atom.vals.con(Fl.Atom.val(e, Gb.Atom.before(a, as)), Fl.Atom.vals(e, Gb.Atoms.before(rest, as))) == Fl.Atom.vals.con(_, Fl.Atom.vals(Fl.Val.con{x, vs}, rest)) : Vm()}
      Equal.cong(Vm(), Vm(), z => Fl.Atom.vals.con(Fl.Atom.val(e, Gb.Atom.before(a, as)), z), Fl.Atom.vals(e, Gb.Atoms.before(rest, as)), Fl.Atom.vals(Fl.Val.con{x, vs}, rest),
        before(rest, as, e, vs, x, K.and.r(Gb.Atom.is_early(a), Gb.Atoms.are_early(rest), i), K.and.r(H.Atom.is_below(a, n), H.Atoms.are_below(rest, n), b), h))

# What a step of p and one or two of the hoisted program do
# ---------------------------------------------------------

def Adv(+st: Bls(), +ps: Pts(), +s: Fl.State, +u: Fl.State) -> Data:
  Either<&2, &2, S.Rel(st, ps, W(st, ps, H.State.frames(s)), Fl.State.step(O(st, ps), s), Fl.State.step(N(st, ps), u)),
    S.Twice(st, ps, W(st, ps, H.State.frames(s)), Fl.State.step(O(st, ps), s), Fl.State.run(1n, N(st, ps), Fl.State.step(N(st, ps), u)))>

# the hoisted program pushes G with the values m, then f with the values mv, which p pushes too
def Push.new(+st: Bls(), +ps: Pts(), mv: Vm(), m: Vm(), +g: Nt.Fn, +f: Nt.Fn, +as: Atoms(), +d: Fl.Code, +e: Fl.Val, +gs: Frs()) -> Fl.Step:
  Fl.State.run(1n, N(st, ps), Fl.Step.with(m, z => Fl.Step.next{Fl.State{Fl.Code.push{f, as, d}, e, Con{Fl.Frame{g, z}, gs}}}))

def push.wrong(m: Vm(), +st: Bls(), +ps: Pts(), +w: Nat, +g: Nt.Fn, +f: Nt.Fn, +as: Atoms(), +d: Fl.Code, +e: Fl.Val, +gs: Frs(), +n: {Fl.Atom.vals(e, as) == None{} : Vm()}) -> S.Twice(st, ps, w, Fl.Step.wrong{}, Push.new(st, ps, None{}, m, g, f, as, d, e, gs)):
  match m:
    case None{}:
      Unit{}
    case Some{+z}:
      %Equal.sym(Vm(), Fl.Atom.vals(e, as), None{}, n) : S.Twice(st, ps, w, Fl.Step.wrong{}, Fl.State.run(0n, N(st, ps), Fl.Step.with(_, y => Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{f, y}, Con{Fl.Frame{g, z}, gs}}}})))
      Unit{}

def push.right(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), +f: Nt.Fn, +f0: Nt.Fn, +g: Nt.Fn, +as: Atoms(), +bs: Atoms(), +d: Fl.Code, +e: Fl.Val, +vs: Fl.Val, +fs: Frs(), +gd: Go(ps, h, all, t, d), +at: {At(ps, f) == Some{Gb.Hoist{f0, g, bs}} : Hm()}, +n: {Fl.Atom.vals(e, as) == Some{vs} : Vm()}, +b: {Fl.Atom.vals(e, Gb.Atoms.before(bs, as)) == Fl.Atom.vals(Fl.Val.con{Fl.Val.opq{}, vs}, bs) : Vm()}, k: S.Alikes(Fl.Val.opq{}, Fl.Val.opq{}, vs, bs)) ->
  S.Twice(st, ps, W(st, ps, fs), Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{f, vs}, fs}}}, Push.new(st, ps, Some{vs}, Fl.Atom.vals(e, Gb.Atoms.before(bs, as)), g, f, as, C(d, t), e, X(st, ps, fs))):
  (+r, k1) = k
  (+e1, _) = k1
  +F = {Fl.Frame{f, vs} : Fl.Frame}
  %Equal.sym(Vm(), Fl.Atom.vals(e, Gb.Atoms.before(bs, as)), Some{r}, Equal.trans(Vm(), Fl.Atom.vals(e, Gb.Atoms.before(bs, as)), Fl.Atom.vals(Fl.Val.con{Fl.Val.opq{}, vs}, bs), Some{r}, b, e1)) :
    S.Twice(st, ps, W(st, ps, fs), Fl.Step.next{Fl.State{d, e, Con{F, fs}}}, Push.new(st, ps, Some{vs}, _, g, f, as, C(d, t), e, X(st, ps, fs)))
  %Equal.sym(Vm(), Fl.Atom.vals(e, as), Some{vs}, n) :
    S.Twice(st, ps, W(st, ps, fs), Fl.Step.next{Fl.State{d, e, Con{F, fs}}}, Fl.State.run(0n, N(st, ps), Fl.Step.with(_, y => Fl.Step.next{Fl.State{C(d, t), e, Con{Fl.Frame{f, y}, Con{Fl.Frame{g, r}, X(st, ps, fs)}}}})))
  ((%Equal.sym(Hm(), At(ps, f), Some{Gb.Hoist{f0, g, bs}}, at) : {Nat.add(H.Hoist.count(_), W(st, ps, fs)) == 1n+W(st, ps, fs) : Nat}; {==}),
    (h, (all, (t, (gd, (%Equal.sym(Hm(), At(ps, f), Some{Gb.Hoist{f0, g, bs}}, at) : {Fl.State{C(d, t), e, Con{F, H.Hoist.under(_, vs, X(st, ps, fs))}} == Fl.State{C(d, t), e, Con{F, Con{Fl.Frame{g, r}, X(st, ps, fs)}}} : Fl.State};
      (%Equal.sym(Vm(), Fl.Atom.vals(Fl.Val.con{Fl.Val.opq{}, vs}, bs), Some{r}, e1) : {Fl.State{C(d, t), e, Con{F, Con{Fl.Frame{g, Maybe.default(&2, Fl.Val, _, Fl.Val.nil{})}, X(st, ps, fs)}}} == Fl.State{C(d, t), e, Con{F, Con{Fl.Frame{g, r}, X(st, ps, fs)}}} : Fl.State}; {==})))))))

def push.vals(mv: Vm(), +st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), +f: Nt.Fn, +f0: Nt.Fn, +g: Nt.Fn, +as: Atoms(), +bs: Atoms(), +d: Fl.Code, +e: Fl.Val, +fs: Frs(), +gd: Go(ps, h, all, t, d), +at: {At(ps, f) == Some{Gb.Hoist{f0, g, bs}} : Hm()}, +n: {Fl.Atom.vals(e, as) == mv : Vm()}, +i: Tr(Gb.Atoms.are_early(bs)), +b: Tr(H.Atoms.are_below(bs, 1n+List.length(&2, Fl.Atom, as)))) ->
  S.Twice(st, ps, W(st, ps, fs), Fl.Step.with(mv, vs => Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{f, vs}, fs}}}), Push.new(st, ps, mv, Fl.Atom.vals(e, Gb.Atoms.before(bs, as)), g, f, as, C(d, t), e, X(st, ps, fs))):
  match mv:
    case None{}:
      push.wrong(Fl.Atom.vals(e, Gb.Atoms.before(bs, as)), st, ps, W(st, ps, fs), g, f, as, C(d, t), e, X(st, ps, fs), n)
    case Some{+vs}:
      push.right(st, ps, h, all, t, f, f0, g, as, bs, d, e, vs, fs, gd, at, n, before(bs, as, e, vs, Fl.Val.opq{}, i, b, n),
        S.alikes(bs, Fl.Val.opq{}, Fl.Val.opq{}, vs, i, (%Equal.sym(Nat, Fl.Val.length(vs), List.length(&2, Fl.Atom, as), vals.len(as, e, vs, n)) : Tr(H.Atoms.are_below(bs, 1n+_)); b)))

def framed.parts(+st: Bls(), +ps: Pts(), good: S.Good(st, ps)) -> Tr(H.Parts.are_framed(ps)):
  K.and.r(H.Blocks.are_framed(st, Nt.Home.rt{}, st), H.Parts.are_framed(ps), K.p2.snd(Tr(Fs.Prog.is_ok(Fs.Prog{st, ps})), Tr(H.Prog.is_framed(Fs.Prog{st, ps})), good))

def push.if(m: Hm(), +st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), +good: S.Good(st, ps), +f: Nt.Fn, +as: Atoms(), +d: Fl.Code, +e: Fl.Val, +fs: Frs(), +w: E.Where(ps, h, all, t), +o: Tr(H.Code.is_framed(Fl.Code.push{f, as, d}, h, all)), +q: {Gb.Hoists.get(t, f) == m : Hm()}, +at: {At(ps, f) == Gb.Hoists.get(t, f) : Hm()}) ->
  Adv(st, ps, Fl.State{Fl.Code.push{f, as, d}, e, fs}, Fl.State{Gb.Hoist.push(m, f, as, C(d, t)), e, X(st, ps, fs)}):
  match m:
    case None{}:
      Inl{S.with(Fl.Atom.vals(e, as), st, ps, fs, vs => Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{f, vs}, fs}}}, vs => Fl.Step.next{Fl.State{C(d, t), e, Con{Fl.Frame{f, vs}, X(st, ps, fs)}}},
        +vs => A.under.none(st, ps, h, all, t, d, e, f, vs, fs, Equal.trans(Hm(), At(ps, f), Gb.Hoists.get(t, f), None{}, at, q), (w, K.and.r(H.Push.is_framed(f, List.length(&2, Fl.Atom, as), h, all), H.Code.is_framed(d, h, all), o))))}
    case Some{Gb.Hoist{+f0, +g, +bs}}:
      +k = E.push.bound(ps, f, List.length(&2, Fl.Atom, as), h, all, t, w, S.named(st, ps, good), framed.parts(st, ps, good), K.and.l(H.Push.is_framed(f, List.length(&2, Fl.Atom, as), h, all), H.Code.is_framed(d, h, all), o), f0, g, bs, q)
      +i = K.p2.fst(Tr(Gb.Atoms.are_early(bs)), Tr(H.Atoms.are_below(bs, 1n+List.length(&2, Fl.Atom, as))), k)
      +b = K.p2.snd(Tr(Gb.Atoms.are_early(bs)), Tr(H.Atoms.are_below(bs, 1n+List.length(&2, Fl.Atom, as))), k)
      Inr{push.vals(Fl.Atom.vals(e, as), st, ps, h, all, t, f, f0, g, as, bs, d, e, fs, (w, K.and.r(H.Push.is_framed(f, List.length(&2, Fl.Atom, as), h, all), H.Code.is_framed(d, h, all), o)), Equal.trans(Hm(), At(ps, f), Gb.Hoists.get(t, f), Some{Gb.Hoist{f0, g, bs}}, at, q), {==}, i, b)}

# Jumps
# -----

# a step to a block that waits for a value is wrong
def jump.early(+st: Bls(), +ps: Pts(), +f: Nt.Fn, +a: Fl.Block, +b: Fl.Block, +vs: Fl.Val, +fs: Frs(), +gs: Frs(), r: E.Early(ps, f, a, b)) -> K.P2({Fl.Step.enter(Some{a}, Fl.Way.run{}, vs, fs) == Fl.Step.wrong{} : Fl.Step}, {Fl.Step.enter(Some{b}, Fl.Way.run{}, vs, gs) == Fl.Step.wrong{} : Fl.Step}):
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
  ((%Equal.sym(Fl.Block, a, Fl.Block{f, Fl.Way.frame{}, n, Fl.Code.push{g, as, c}}, ea) : {Fl.Step.enter(Some{_}, Fl.Way.run{}, vs, fs) == Fl.Step.wrong{} : Fl.Step}; {==}),
    (%Equal.sym(Fl.Block, b, Fl.Block{f, Fl.Way.frame{}, n, C(c, t)}, eb) : {Fl.Step.enter(Some{_}, Fl.Way.run{}, vs, gs) == Fl.Step.wrong{} : Fl.Step}; {==}))

def Wrongs(a: May(), b: May(), +vs: Fl.Val, +fs: Frs(), +gs: Frs()) -> Data:
  K.P2({Fl.Step.enter(a, Fl.Way.run{}, vs, fs) == Fl.Step.wrong{} : Fl.Step}, {Fl.Step.enter(b, Fl.Way.run{}, vs, gs) == Fl.Step.wrong{} : Fl.Step})

def jump.wrong(a: May(), b: May(), +st: Bls(), +ps: Pts(), +f: Nt.Fn, +vs: Fl.Val, +fs: Frs(), +gs: Frs(), +y: Gb.Hoist, +at: {At(ps, f) == Some{y} : Hm()}, r: E.Entered(ps, f, a, b)) -> Wrongs(a, b, vs, fs, gs):
  match a b r:
    case None{} None{} _:
      ({==}, {==})
    case Some{+x} Some{+z} Inl{q}:
      K.none.some(Gb.Hoist, Wrongs(Some{x}, Some{z}, vs, fs, gs), y, (%A.still.none(ps, f, x, z, q) : {_ == Some{y} : Hm()}; at))
    case Some{+x} Some{+z} Inr{q}:
      jump.early(st, ps, f, x, z, vs, fs, gs, q)
    case None{} Some{+z} q:
      Empty.absurd(Wrongs(None{}, Some{z}, vs, fs, gs), q)
    case Some{+x} None{} q:
      Empty.absurd(Wrongs(Some{x}, None{}, vs, fs, gs), q)

def at.of(+all: Bls(), +h: Nt.Home, +f: Nt.Fn, +f0: Nt.Fn, +g: Nt.Fn, +bs: Atoms(), +o: Tr(Fs.Blocks.are_of(all, h, 0n)), +r: Tr(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))), w: K.P2({f0 == f : Nt.Fn}, Ta.Entry(all, Ta.All(all), Gb.Hoist{f0, g, bs}))) -> Tr(H.Fn.is_of(f, h)):
  (+n, w1) = w
  (+b, w2) = w1
  (q, _) = w2
  E.found.of(all, h, 0n, f, b, o, r, (%n : {Fl.Block.find(all, _) == Some{b} : May()}; q))

# a frame of the table of a code does the same in p
def at.table(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), +f: Nt.Fn, +f0: Nt.Fn, +g: Nt.Fn, +bs: Atoms(), +n: Tr(Fs.Parts.are_named(ps)), w: E.Where(ps, h, all, t), +q: {Gb.Hoists.get(t, f) == Some{Gb.Hoist{f0, g, bs}} : Hm()}) -> {At(ps, f) == Some{Gb.Hoist{f0, g, bs}} : Hm()}:
  match w:
    case Inl{x}:
      (_, b) = x
      K.none.some(Gb.Hoist, {At(ps, f) == Some{Gb.Hoist{f0, g, bs}} : Hm()}, Gb.Hoist{f0, g, bs}, (%Sy.get.none(f) : {_ == Some{Gb.Hoist{f0, g, bs}} : Hm()}; (%b : {Gb.Hoists.get(_, f) == Some{Gb.Hoist{f0, g, bs}} : Hm()}; q)))
    case Inr{x}:
      (+i, +b) = x
      +s = {(%b : {Gb.Hoists.get(_, f) == Some{Gb.Hoist{f0, g, bs}} : Hm()}; q) : {Gb.Hoists.get(H.Home.hoists(all), f) == Some{Gb.Hoist{f0, g, bs}} : Hm()}}
      +k = Jb.among.of(ps, h, all, i, n)
      +o = K.p2.fst(Tr(Fs.Blocks.are_of(all, h, 0n)), Tr(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))), k)
      +r = K.p2.snd(Tr(Fs.Blocks.are_of(all, h, 0n)), Tr(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))), k)
      Equal.trans(Hm(), At(ps, f), Gb.Hoists.get(H.Home.hoists(all), f), Some{Gb.Hoist{f0, g, bs}}, E.at.here(ps, f, h, all, n, i, at.of(all, h, f, f0, g, bs, o, r, Ta.entry(all, h, o, f, Gb.Hoist{f0, g, bs}, s))), s)

def jump.old(mv: Vm(), +st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +f: Nt.Fn, +fs: Frs(), +y: Gb.Hoist, +at: {At(ps, f) == Some{y} : Hm()}) -> {Fl.Step.with(mv, vs => Fl.Step.enter(Fl.Block.find(O(st, ps), f), Fl.Way.run{}, vs, fs)) == Fl.Step.wrong{} : Fl.Step}:
  match mv:
    case None{}:
      {==}
    case Some{+vs}:
      K.p2.fst({Fl.Step.enter(Fl.Block.find(O(st, ps), f), Fl.Way.run{}, vs, fs) == Fl.Step.wrong{} : Fl.Step}, {Fl.Step.enter(Fl.Block.find(N(st, ps), f), Fl.Way.run{}, vs, fs) == Fl.Step.wrong{} : Fl.Step},
        jump.wrong(Fl.Block.find(O(st, ps), f), Fl.Block.find(N(st, ps), f), st, ps, f, vs, fs, fs, y, at, S.entered(st, ps, good, f)))

def jump.new(mv: Vm(), +st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +f: Nt.Fn, +fs: Frs(), +y: Gb.Hoist, +at: {At(ps, f) == Some{y} : Hm()}) -> {Fl.Step.with(mv, vs => Fl.Step.enter(Fl.Block.find(N(st, ps), f), Fl.Way.run{}, vs, fs)) == Fl.Step.wrong{} : Fl.Step}:
  match mv:
    case None{}:
      {==}
    case Some{+vs}:
      K.p2.snd({Fl.Step.enter(Fl.Block.find(O(st, ps), f), Fl.Way.run{}, vs, fs) == Fl.Step.wrong{} : Fl.Step}, {Fl.Step.enter(Fl.Block.find(N(st, ps), f), Fl.Way.run{}, vs, fs) == Fl.Step.wrong{} : Fl.Step},
        jump.wrong(Fl.Block.find(O(st, ps), f), Fl.Block.find(N(st, ps), f), st, ps, f, vs, fs, fs, y, at, S.entered(st, ps, good, f)))

def jump.two(m: Vm(), +st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +w: Nat, +f: Nt.Fn, +g: Nt.Fn, +as: Atoms(), +e: Fl.Val, +gs: Frs(), +y: Gb.Hoist, +at: {At(ps, f) == Some{y} : Hm()}) ->
  S.Twice(st, ps, w, Fl.Step.wrong{}, Fl.State.run(1n, N(st, ps), Fl.Step.with(m, z => Fl.Step.next{Fl.State{Fl.Code.jump{f, as}, e, Con{Fl.Frame{g, z}, gs}}}))):
  match m:
    case None{}:
      Unit{}
    case Some{+z}:
      %Equal.sym(Fl.Step, Fl.Step.with(Fl.Atom.vals(e, as), vs => Fl.Step.enter(Fl.Block.find(N(st, ps), f), Fl.Way.run{}, vs, Con{Fl.Frame{g, z}, gs})), Fl.Step.wrong{}, jump.new(Fl.Atom.vals(e, as), st, ps, good, f, Con{Fl.Frame{g, z}, gs}, y, at)) : S.Twice(st, ps, w, Fl.Step.wrong{}, Fl.State.run(0n, N(st, ps), _))
      Unit{}

def jump.if(m: Hm(), +st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), +good: S.Good(st, ps), +f: Nt.Fn, +as: Atoms(), +e: Fl.Val, +fs: Frs(), +w: E.Where(ps, h, all, t), +q: {Gb.Hoists.get(t, f) == m : Hm()}) ->
  Adv(st, ps, Fl.State{Fl.Code.jump{f, as}, e, fs}, Fl.State{Gb.Hoist.jump(m, f, as), e, X(st, ps, fs)}):
  match m:
    case None{}:
      Inl{S.with(Fl.Atom.vals(e, as), st, ps, fs, vs => Fl.Step.enter(Fl.Block.find(O(st, ps), f), Fl.Way.run{}, vs, fs), vs => Fl.Step.enter(Fl.Block.find(N(st, ps), f), Fl.Way.run{}, vs, X(st, ps, fs)), +vs => S.enter(st, ps, good, f, Fl.Way.run{}, vs, fs, {==}))}
    case Some{Gb.Hoist{+f0, +g, +bs}}:
      +y = {Gb.Hoist{f0, g, bs} : Gb.Hoist}
      +at = at.table(st, ps, h, all, t, f, f0, g, bs, S.named(st, ps, good), w, q)
      Inr{(%Equal.sym(Fl.Step, Fl.Step.with(Fl.Atom.vals(e, as), vs => Fl.Step.enter(Fl.Block.find(O(st, ps), f), Fl.Way.run{}, vs, fs)), Fl.Step.wrong{}, jump.old(Fl.Atom.vals(e, as), st, ps, good, f, fs, y, at)) :
        S.Twice(st, ps, W(st, ps, fs), _, Fl.State.run(1n, N(st, ps), Fl.Step.with(Fl.Atom.vals(e, Gb.Atoms.within(bs, as)), z => Fl.Step.next{Fl.State{Fl.Code.jump{f, as}, e, Con{Fl.Frame{g, z}, X(st, ps, fs)}}})));
        jump.two(Fl.Atom.vals(e, Gb.Atoms.within(bs, as)), st, ps, good, W(st, ps, fs), f, g, as, e, X(st, ps, fs), y, at))}

# The step of each code
# ---------------------

def ret.step(fs: Frs(), +st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +a: Fl.Atom, +e: Fl.Val) -> SR(st, ps, fs, Fl.State.step(O(st, ps), Fl.State{Fl.Code.ret{a}, e, fs}), Fl.State.step(N(st, ps), Fl.State{Fl.Code.ret{a}, e, X(st, ps, fs)})):
  match fs:
    case Nil{}:
      S.fine(Fl.Ret.is_fine(e, a, Nil{}), st, ps, Nil{}, Fl.State{Fl.Code.ret{a}, e, Nil{}}, Fl.State{Fl.Code.ret{a}, e, X(st, ps, Nil{})}, S.with(Fl.Atom.val(e, a), st, ps, Nil{}, v => Fl.Step.ret(O(st, ps), v, Nil{}), v => Fl.Step.ret(N(st, ps), v, X(st, ps, Nil{})), +v => A.ret(Nil{}, st, ps, good, v)))
    case Con{Fl.Frame{+f, +vs}, +rest}:
      S.fine(Fl.Ret.is_fine(e, a, Con{Fl.Frame{f, vs}, rest}), st, ps, Con{Fl.Frame{f, vs}, rest}, Fl.State{Fl.Code.ret{a}, e, Con{Fl.Frame{f, vs}, rest}}, Fl.State{Fl.Code.ret{a}, e, X(st, ps, Con{Fl.Frame{f, vs}, rest})}, S.with(Fl.Atom.val(e, a), st, ps, Con{Fl.Frame{f, vs}, rest}, v => Fl.Step.ret(O(st, ps), v, Con{Fl.Frame{f, vs}, rest}), v => Fl.Step.ret(N(st, ps), v, X(st, ps, Con{Fl.Frame{f, vs}, rest})), +v => A.ret(Con{Fl.Frame{f, vs}, rest}, st, ps, good, v)))

def step(c: Fl.Code, +st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), +good: S.Good(st, ps), +e: Fl.Val, +fs: Frs(), +w: E.Where(ps, h, all, t), +o: Tr(H.Code.is_framed(c, h, all))) -> Adv(st, ps, Fl.State{c, e, fs}, Fl.State{C(c, t), e, X(st, ps, fs)}):
  match c:
    case Fl.Code.op{+oo, +d}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.op{oo, d}, e, fs}), st, ps, fs, Fl.State{Fl.Code.op{oo, d}, e, fs}, Fl.State{Fl.Code.op{oo, C(d, t)}, e, X(st, ps, fs)}, S.with(Fl.Op.run(oo, e), st, ps, fs, v => Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, v => Fl.Step.next{Fl.State{C(d, t), Fl.Val.snoc(e, v), X(st, ps, fs)}}, +v => S.go(st, ps, h, all, t, d, Fl.Val.snoc(e, v), fs, (w, o))))}
    case Fl.Code.open{+a, +d}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.open{a, d}, e, fs}), st, ps, fs, Fl.State{Fl.Code.open{a, d}, e, fs}, Fl.State{Fl.Code.open{a, C(d, t)}, e, X(st, ps, fs)}, S.with(Fl.Atom.val(e, a), st, ps, fs, v => Fl.Step.open(v, d, e, fs), v => Fl.Step.open(v, C(d, t), e, X(st, ps, fs)), +v => S.open(st, ps, h, all, t, v, d, e, fs, (w, o))))}
    case Fl.Code.split{+q, +a, +d}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.split{q, a, d}, e, fs}), st, ps, fs, Fl.State{Fl.Code.split{q, a, d}, e, fs}, Fl.State{Fl.Code.split{q, a, C(d, t)}, e, X(st, ps, fs)}, S.with(Fl.Atom.val(e, a), st, ps, fs, v => Fl.Step.split(q, Fl.Val.two(v), d, e, fs), v => Fl.Step.split(q, Fl.Val.two(v), C(d, t), e, X(st, ps, fs)), +v => S.split(st, ps, h, all, t, Fl.Val.two(v), q, d, e, fs, (w, o))))}
    case Fl.Code.unpair{+a, +d}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.unpair{a, d}, e, fs}), st, ps, fs, Fl.State{Fl.Code.unpair{a, d}, e, fs}, Fl.State{Fl.Code.unpair{a, C(d, t)}, e, X(st, ps, fs)}, S.with(Fl.Atom.val(e, a), st, ps, fs, v => Fl.Step.unpair(Fl.Val.two(v), d, e, fs), v => Fl.Step.unpair(Fl.Val.two(v), C(d, t), e, X(st, ps, fs)), +v => S.unpair(st, ps, h, all, t, Fl.Val.two(v), d, e, fs, (w, o))))}
    case Fl.Code.pair{+q, +a, +d}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.pair{q, a, d}, e, fs}), st, ps, fs, Fl.State{Fl.Code.pair{q, a, d}, e, fs}, Fl.State{Fl.Code.pair{q, a, C(d, t)}, e, X(st, ps, fs)}, S.with(Fl.Atom.val(e, a), st, ps, fs, v => Fl.Step.split(q, Fl.Val.pair(v), d, e, fs), v => Fl.Step.split(q, Fl.Val.pair(v), C(d, t), e, X(st, ps, fs)), +v => S.split(st, ps, h, all, t, Fl.Val.pair(v), q, d, e, fs, (w, o))))}
    case Fl.Code.data{+a, +d}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.data{a, d}, e, fs}), st, ps, fs, Fl.State{Fl.Code.data{a, d}, e, fs}, Fl.State{Fl.Code.data{a, C(d, t)}, e, X(st, ps, fs)}, S.with(Fl.Atom.val(e, a), st, ps, fs, v => Fl.Step.if(Fl.Val.is_data(v), Fl.State{d, e, fs}), v => Fl.Step.if(Fl.Val.is_data(v), Fl.State{C(d, t), e, X(st, ps, fs)}), +v => S.ifs(st, ps, h, all, t, Fl.Val.is_data(v), d, e, fs, (w, o))))}
    case Fl.Code.rfl{+a, +d}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.rfl{a, d}, e, fs}), st, ps, fs, Fl.State{Fl.Code.rfl{a, d}, e, fs}, Fl.State{Fl.Code.rfl{a, C(d, t)}, e, X(st, ps, fs)}, S.with(Fl.Atom.val(e, a), st, ps, fs, v => Fl.Step.rfl(v, Fl.State{d, e, fs}), v => Fl.Step.rfl(v, Fl.State{C(d, t), e, X(st, ps, fs)}), +v => S.rfl(st, ps, h, all, t, v, d, e, fs, (w, o))))}
    case Fl.Code.norm{+a, +d}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.norm{a, d}, e, fs}), st, ps, fs, Fl.State{Fl.Code.norm{a, d}, e, fs}, Fl.State{Fl.Code.norm{a, C(d, t)}, e, X(st, ps, fs)}, S.with(Fl.Atom.val(e, a), st, ps, fs, v => Fl.Step.bind(Fl.Val.norm(v), d, e, fs), v => Fl.Step.bind(Fl.Val.norm(v), C(d, t), e, X(st, ps, fs)), +v => S.bind(st, ps, h, all, t, Fl.Val.norm(v), d, e, fs, (w, o))))}
    case Fl.Code.mat{+a, +k, +y, +m}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.mat{a, k, y, m}, e, fs}), st, ps, fs, Fl.State{Fl.Code.mat{a, k, y, m}, e, fs}, Fl.State{Fl.Code.mat{a, k, C(y, t), C(m, t)}, e, X(st, ps, fs)}, S.with(Fl.Atom.val(e, a), st, ps, fs, v => Fl.Step.mat(v, k, y, m, e, fs), v => Fl.Step.mat(v, k, C(y, t), C(m, t), e, X(st, ps, fs)), +v => S.mat(st, ps, h, all, t, v, k, y, m, e, fs, (w, K.and.l(H.Code.is_framed(y, h, all), H.Code.is_framed(m, h, all), o)), (w, K.and.r(H.Code.is_framed(y, h, all), H.Code.is_framed(m, h, all), o)))))}
    case Fl.Code.more{+a, +y, +m}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.more{a, y, m}, e, fs}), st, ps, fs, Fl.State{Fl.Code.more{a, y, m}, e, fs}, Fl.State{Fl.Code.more{a, C(y, t), C(m, t)}, e, X(st, ps, fs)}, S.with(Fl.Atom.val(e, a), st, ps, fs, v => Fl.Step.more(v, y, m, e, fs), v => Fl.Step.more(v, C(y, t), C(m, t), e, X(st, ps, fs)), +v => S.more(st, ps, h, all, t, v, y, m, e, fs, (w, K.and.l(H.Code.is_framed(y, h, all), H.Code.is_framed(m, h, all), o)), (w, K.and.r(H.Code.is_framed(y, h, all), H.Code.is_framed(m, h, all), o)))))}
    case Fl.Code.arm{+a, +k, +n, +y, +r, +m}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.arm{a, k, n, y, r, m}, e, fs}), st, ps, fs, Fl.State{Fl.Code.arm{a, k, n, y, r, m}, e, fs}, Fl.State{Fl.Code.arm{a, k, n, C(y, t), C(r, t), C(m, t)}, e, X(st, ps, fs)}, S.with(Fl.Atom.val(e, a), st, ps, fs, v => Fl.Step.arm(v, k, n, y, r, m, e, fs), v => Fl.Step.arm(v, k, n, C(y, t), C(r, t), C(m, t), e, X(st, ps, fs)), +v => S.arm(st, ps, h, all, t, v, k, n, y, r, m, e, fs, (w, K.and.l(H.Code.is_framed(y, h, all), Bool.and(H.Code.is_framed(r, h, all), H.Code.is_framed(m, h, all)), o)), (w, K.and.l(H.Code.is_framed(r, h, all), H.Code.is_framed(m, h, all), K.and.r(H.Code.is_framed(y, h, all), Bool.and(H.Code.is_framed(r, h, all), H.Code.is_framed(m, h, all)), o))), (w, K.and.r(H.Code.is_framed(r, h, all), H.Code.is_framed(m, h, all), K.and.r(H.Code.is_framed(y, h, all), Bool.and(H.Code.is_framed(r, h, all), H.Code.is_framed(m, h, all)), o))))))}
    case Fl.Code.num{+ty, +a, +y, +m}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.num{ty, a, y, m}, e, fs}), st, ps, fs, Fl.State{Fl.Code.num{ty, a, y, m}, e, fs}, Fl.State{Fl.Code.num{ty, a, C(y, t), C(m, t)}, e, X(st, ps, fs)}, S.with(Fl.Atom.val(e, a), st, ps, fs, v => Fl.Step.pick(Fl.Val.is_num(ty, v), y, m, e, fs), v => Fl.Step.pick(Fl.Val.is_num(ty, v), C(y, t), C(m, t), e, X(st, ps, fs)), +v => S.pick(st, ps, h, all, t, Fl.Val.is_num(ty, v), y, m, e, fs, (w, K.and.l(H.Code.is_framed(y, h, all), H.Code.is_framed(m, h, all), o)), (w, K.and.r(H.Code.is_framed(y, h, all), H.Code.is_framed(m, h, all), o)))))}
    case Fl.Code.test{+r, +a, +b, +y, +m}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.test{r, a, b, y, m}, e, fs}), st, ps, fs, Fl.State{Fl.Code.test{r, a, b, y, m}, e, fs}, Fl.State{Fl.Code.test{r, a, b, C(y, t), C(m, t)}, e, X(st, ps, fs)}, S.with2(Fl.Atom.val(e, a), Fl.Atom.val(e, b), st, ps, fs, v => z => Fl.Step.test(Fl.Rel.run(r, v, z), y, m, e, fs), v => z => Fl.Step.test(Fl.Rel.run(r, v, z), C(y, t), C(m, t), e, X(st, ps, fs)), +v => +z => S.test(st, ps, h, all, t, Fl.Rel.run(r, v, z), y, m, e, fs, (w, K.and.l(H.Code.is_framed(y, h, all), H.Code.is_framed(m, h, all), o)), (w, K.and.r(H.Code.is_framed(y, h, all), H.Code.is_framed(m, h, all), o)))))}
    case Fl.Code.len{+a, +y, +m}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.len{a, y, m}, e, fs}), st, ps, fs, Fl.State{Fl.Code.len{a, y, m}, e, fs}, Fl.State{Fl.Code.len{a, C(y, t), C(m, t)}, e, X(st, ps, fs)}, S.with(Fl.Atom.val(e, a), st, ps, fs, v => Fl.Step.found(Fl.Val.size(v), y, m, e, fs), v => Fl.Step.found(Fl.Val.size(v), C(y, t), C(m, t), e, X(st, ps, fs)), +v => S.found(st, ps, h, all, t, Fl.Val.size(v), y, m, e, fs, (w, K.and.l(H.Code.is_framed(y, h, all), H.Code.is_framed(m, h, all), o)), (w, K.and.r(H.Code.is_framed(y, h, all), H.Code.is_framed(m, h, all), o)))))}
    case Fl.Code.at{+a, +n, +i, +y, +m}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.at{a, n, i, y, m}, e, fs}), st, ps, fs, Fl.State{Fl.Code.at{a, n, i, y, m}, e, fs}, Fl.State{Fl.Code.at{a, n, i, C(y, t), C(m, t)}, e, X(st, ps, fs)}, S.with(Fl.Atom.val(e, a), st, ps, fs, v => Fl.Step.with2(Fl.Atom.val(e, n), Fl.Atom.val(e, i), i1 => i2 => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(n), v, i1, i2, n0 => i0 => Fl.Val.look(v, n0, i0)), y, m, e, fs)), v => Fl.Step.with2(Fl.Atom.val(e, n), Fl.Atom.val(e, i), i1 => i2 => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(n), v, i1, i2, n0 => i0 => Fl.Val.look(v, n0, i0)), C(y, t), C(m, t), e, X(st, ps, fs))), +v => S.with2(Fl.Atom.val(e, n), Fl.Atom.val(e, i), st, ps, fs, i1 => i2 => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(n), v, i1, i2, n0 => i0 => Fl.Val.look(v, n0, i0)), y, m, e, fs), i1 => i2 => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(n), v, i1, i2, n0 => i0 => Fl.Val.look(v, n0, i0)), C(y, t), C(m, t), e, X(st, ps, fs)), +i1 => +i2 => S.array(st, ps, h, all, t, Fl.Val.index(Fl.Atom.is_nil(n), v, i1, i2, n0 => i0 => Fl.Val.look(v, n0, i0)), y, m, e, fs, (w, K.and.l(H.Code.is_framed(y, h, all), H.Code.is_framed(m, h, all), o)), (w, K.and.r(H.Code.is_framed(y, h, all), H.Code.is_framed(m, h, all), o))))))}
    case Fl.Code.put{+a, +n, +i, +b, +y, +m}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.put{a, n, i, b, y, m}, e, fs}), st, ps, fs, Fl.State{Fl.Code.put{a, n, i, b, y, m}, e, fs}, Fl.State{Fl.Code.put{a, n, i, b, C(y, t), C(m, t)}, e, X(st, ps, fs)}, S.with2(Fl.Atom.val(e, a), Fl.Atom.val(e, b), st, ps, fs, v => z => Fl.Step.with2(Fl.Atom.val(e, n), Fl.Atom.val(e, i), i1 => i2 => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(n), v, i1, i2, n0 => i0 => Fl.Val.write(v, n0, i0, z)), y, m, e, fs)), v => z => Fl.Step.with2(Fl.Atom.val(e, n), Fl.Atom.val(e, i), i1 => i2 => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(n), v, i1, i2, n0 => i0 => Fl.Val.write(v, n0, i0, z)), C(y, t), C(m, t), e, X(st, ps, fs))), +v => +z => S.with2(Fl.Atom.val(e, n), Fl.Atom.val(e, i), st, ps, fs, i1 => i2 => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(n), v, i1, i2, n0 => i0 => Fl.Val.write(v, n0, i0, z)), y, m, e, fs), i1 => i2 => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(n), v, i1, i2, n0 => i0 => Fl.Val.write(v, n0, i0, z)), C(y, t), C(m, t), e, X(st, ps, fs)), +i1 => +i2 => S.array(st, ps, h, all, t, Fl.Val.index(Fl.Atom.is_nil(n), v, i1, i2, n0 => i0 => Fl.Val.write(v, n0, i0, z)), y, m, e, fs, (w, K.and.l(H.Code.is_framed(y, h, all), H.Code.is_framed(m, h, all), o)), (w, K.and.r(H.Code.is_framed(y, h, all), H.Code.is_framed(m, h, all), o))))))}
    case Fl.Code.eval{+a}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.eval{a}, e, fs}), st, ps, fs, Fl.State{Fl.Code.eval{a}, e, fs}, Fl.State{Fl.Code.eval{a}, e, X(st, ps, fs)}, S.with(Fl.Atom.val(e, a), st, ps, fs, v => Fl.Step.eval(O(st, ps), v, fs), v => Fl.Step.eval(N(st, ps), v, X(st, ps, fs)), +v => A.eval.if(Fl.Val.is_data(v), st, ps, good, v, fs)))}
    case Fl.Code.app{+q, +a, +b}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.app{q, a, b}, e, fs}), st, ps, fs, Fl.State{Fl.Code.app{q, a, b}, e, fs}, Fl.State{Fl.Code.app{q, a, b}, e, X(st, ps, fs)}, S.with2(Fl.Atom.val(e, a), Fl.Atom.val(e, b), st, ps, fs, v => z => Fl.Step.app(O(st, ps), q, v, z, fs), v => z => Fl.Step.app(N(st, ps), q, v, z, X(st, ps, fs)), +v => +z => A.app(v, st, ps, good, q, z, fs)))}
    case Fl.Code.apply{+q, +a, +b}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.apply{q, a, b}, e, fs}), st, ps, fs, Fl.State{Fl.Code.apply{q, a, b}, e, fs}, Fl.State{Fl.Code.apply{q, a, b}, e, X(st, ps, fs)}, S.with2(Fl.Atom.val(e, a), Fl.Atom.val(e, b), st, ps, fs, v => z => Fl.Step.apply(O(st, ps), q, v, z, fs), v => z => Fl.Step.apply(N(st, ps), q, v, z, X(st, ps, fs)), +v => +z => A.apply(z, st, ps, good, q, v, fs)))}
    case Fl.Code.min{+a, +b}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.min{a, b}, e, fs}), st, ps, fs, Fl.State{Fl.Code.min{a, b}, e, fs}, Fl.State{Fl.Code.min{a, b}, e, X(st, ps, fs)}, S.with2(Fl.Atom.val(e, a), Fl.Atom.val(e, b), st, ps, fs, v => z => Fl.Step.min(v, z, O(st, ps), fs), v => z => Fl.Step.min(v, z, N(st, ps), X(st, ps, fs)), +v => +z => A.min(v, z, st, ps, good, fs)))}
    case Fl.Code.ret{+a}:
      Inl{ret.step(fs, st, ps, good, a, e)}
    case Fl.Code.stuck{}:
      Inl{Unit{}}
    case Fl.Code.push{+f, +as, +d}:
      push.if(Gb.Hoists.get(t, f), st, ps, h, all, t, good, f, as, d, e, fs, w, o, {==}, E.push.at(ps, f, List.length(&2, Fl.Atom, as), h, all, t, w, S.named(st, ps, good), K.and.l(H.Push.is_framed(f, List.length(&2, Fl.Atom, as), h, all), H.Code.is_framed(d, h, all), o)))
    case Fl.Code.jump{+f, +as}:
      jump.if(Gb.Hoists.get(t, f), st, ps, h, all, t, good, f, as, e, fs, w, {==})

