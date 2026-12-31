# frames in time: runs
# ====================
#
# The step of each code.

import Base
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Eval/impl.bend as El
import ../../../../Shared/shared.bend as Sd
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/proofs/join_blocks.bend as Jb
import ../../../../Compiler/Select/proofs/join_spec.bend as J
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../group.bend as Gb
import ./hoist_spec.bend as H
import ./hoist_table.bend as Ta
import ./hoist_stay.bend as Sy
import ./hoist_enter.bend as E
import ./hoist_step.bend as S
import ./hoist_both.bend as Hb
import ./hoist_early.bend as Ea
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

def N(+st: Bls(), +ps: Pts(), +ch: Bool) -> Bls():
  S.N(st, ps, ch)

def C(c: Fl.Code, +t: Gb.Hoists()) -> Fl.Code:
  Gb.Code.hoist(c, t)

def Go(+ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), +c: Fl.Code) -> Data:
  S.Go(ps, h, all, t, c)

def Sk(+ps: Pts(), +w: Nat, +fs: Frs(), +gs: Frs()) -> Data:
  S.Sk(ps, w, fs, gs)

def SR(+st: Bls(), +ps: Pts(), +w: Nat, a: Fl.Step, b: Fl.Step) -> Data:
  S.SR(st, ps, w, a, b)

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

def before.atom(a: Fl.Atom, +as: Atoms(), +e: Fl.Val, +vs: Fl.Val, +x: Fl.Val, +i: Tr(H.Atom.is_early(a)), +b: Tr(H.Atom.is_below(a, 1n+List.length(&2, Fl.Atom, as))), +h: {Fl.Atom.vals(e, as) == Some{vs} : Vm()}) -> {Fl.Atom.val(e, Gb.Atom.before(a, as)) == Fl.Atom.val(Fl.Val.con{x, vs}, a) : Vm()}:
  match a:
    case Fl.Atom.imm{+v}:
      {==}
    case Fl.Atom.loc{0n}:
      K.ff({Fl.Atom.val(e, Gb.Atom.before(Fl.Atom.loc{0n}, as)) == Fl.Atom.val(Fl.Val.con{x, vs}, Fl.Atom.loc{0n}) : Vm()}, i)
    case Fl.Atom.loc{1n+(+p)}:
      vals.at(as, e, p, vs, b, h)

# the values of g are the same before f waits
def before(bs: Atoms(), +as: Atoms(), +e: Fl.Val, +vs: Fl.Val, +x: Fl.Val, +i: Tr(H.Atoms.are_early(bs)), +b: Tr(H.Atoms.are_below(bs, 1n+List.length(&2, Fl.Atom, as))), +h: {Fl.Atom.vals(e, as) == Some{vs} : Vm()}) -> {Fl.Atom.vals(e, Gb.Atoms.before(bs, as)) == Fl.Atom.vals(Fl.Val.con{x, vs}, bs) : Vm()}:
  match bs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      +n = {1n+List.length(&2, Fl.Atom, as) : Nat}
      %before.atom(a, as, e, vs, x, K.and.l(H.Atom.is_early(a), H.Atoms.are_early(rest), i), K.and.l(H.Atom.is_below(a, n), H.Atoms.are_below(rest, n), b), h) : {Fl.Atom.vals.con(Fl.Atom.val(e, Gb.Atom.before(a, as)), Fl.Atom.vals(e, Gb.Atoms.before(rest, as))) == Fl.Atom.vals.con(_, Fl.Atom.vals(Fl.Val.con{x, vs}, rest)) : Vm()}
      Equal.cong(Vm(), Vm(), z => Fl.Atom.vals.con(Fl.Atom.val(e, Gb.Atom.before(a, as)), z), Fl.Atom.vals(e, Gb.Atoms.before(rest, as)), Fl.Atom.vals(Fl.Val.con{x, vs}, rest),
        before(rest, as, e, vs, x, K.and.r(H.Atom.is_early(a), H.Atoms.are_early(rest), i), K.and.r(H.Atom.is_below(a, n), H.Atoms.are_below(rest, n), b), h))

# What a step of p and one or two of the other run do
# ---------------------------------------------------

# the other run is between two pushes after its step, and then, with any choice, where p is after one step. Or p is wrong
def Mid(+st: Bls(), +ps: Pts(), +ch: Bool, +w: Nat, +s: Fl.State, +u: Fl.State) -> Data:
  Either<&2, &2, {Fl.State.step(O(st, ps), s) == Fl.Step.wrong{} : Fl.Step},
    Sigma<&2, &2, Fl.State, +s2 => Sigma<&2, &2, Fl.State, +m => Sigma<&2, &2, Fl.State, +u2 => K.P2(K.P2({Fl.State.step(O(st, ps), s) == Fl.Step.next{s2} : Fl.Step}, {Fl.State.step(N(st, ps, ch), u) == Fl.Step.next{m} : Fl.Step}),
      K.P2(K.P2({Fl.State.step(N(st, ps, False{}), m) == Fl.Step.next{u2} : Fl.Step}, {Fl.State.step(N(st, ps, True{}), m) == Fl.Step.next{u2} : Fl.Step}), S.Same(st, ps, 1n+w, s2, u2)))>>>>

def Adv(+st: Bls(), +ps: Pts(), +ch: Bool, +w: Nat, +s: Fl.State, +u: Fl.State) -> Data:
  Either<&2, &2, S.Rel(st, ps, w, Fl.State.step(O(st, ps), s), Fl.State.step(N(st, ps, ch), u)), Mid(st, ps, ch, w, s, u)>

# a push of values that are there
def pushes(+bs: Bls(), +f: Nt.Fn, +as: Atoms(), +d: Fl.Code, +e: Fl.Val, +xs: Fl.Val, +gs: Frs(), h: {Fl.Atom.vals(e, as) == Some{xs} : Vm()}) -> {Fl.State.step(bs, Fl.State{Fl.Code.push{f, as, d}, e, gs}) == Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{f, xs}, gs}}} : Fl.Step}:
  %Equal.sym(Vm(), Fl.Atom.vals(e, as), Some{xs}, h) : {Fl.Step.with(_, z => Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{f, z}, gs}}}) == Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{f, xs}, gs}}} : Fl.Step}
  {==}

def push.right(+st: Bls(), +ps: Pts(), +ch: Bool, +h: Nt.Home, +all: Bls(), +i: J.Among(ps, h, all), +f: Nt.Fn, +g: Nt.Fn, +as: Atoms(), +bs: Atoms(), +d: Fl.Code, +e: Fl.Val, +vs: Fl.Val, +ww: Nat, +fs: Frs(), +gs: Frs(), +sk: Sk(ps, ww, fs, gs), +gd: Tr(H.Code.is_framed(d, h, all)), +q: {Gb.Hoists.get(H.Home.hoists(all), f) == Some{Gb.Hoist{f, g, bs}} : Hm()},
  +n: {Fl.Atom.vals(e, as) == Some{vs} : Vm()}, +b: {Fl.Atom.vals(e, Gb.Atoms.before(bs, as)) == Fl.Atom.vals(Fl.Val.con{Fl.Val.opq{}, vs}, bs) : Vm()}, k: S.Alikes(Fl.Val.opq{}, Fl.Val.opq{}, vs, bs)) ->
  Mid(st, ps, ch, ww, Fl.State{Fl.Code.push{f, as, d}, e, fs}, Fl.State{Fl.Code.push{g, Gb.Atoms.before(bs, as), Fl.Code.push{Gb.Fn.early(f), as, C(d, H.Home.hoists(all))}}, e, gs}):
  (+r, k1) = k
  (+e1, _) = k1
  +t = H.Home.hoists(all)
  +c2 = {Fl.Code.push{Gb.Fn.early(f), as, C(d, t)} : Fl.Code}
  +g2 = {Con{Fl.Frame{g, r}, gs} : Frs()}
  +g3 = {Con{Fl.Frame{Gb.Fn.early(f), vs}, g2} : Frs()}
  Inr{(Fl.State{d, e, Con{Fl.Frame{f, vs}, fs}}, (Fl.State{c2, e, g2}, (Fl.State{C(d, t), e, g3},
    ((pushes(O(st, ps), f, as, d, e, vs, fs, n), pushes(N(st, ps, ch), g, Gb.Atoms.before(bs, as), c2, e, r, gs, Equal.trans(Vm(), Fl.Atom.vals(e, Gb.Atoms.before(bs, as)), Fl.Atom.vals(Fl.Val.con{Fl.Val.opq{}, vs}, bs), Some{r}, b, e1))),
    ((pushes(N(st, ps, False{}), Gb.Fn.early(f), as, C(d, t), e, vs, g2, n), pushes(N(st, ps, True{}), Gb.Fn.early(f), as, C(d, t), e, vs, g2, n)),
      (h, (all, (t, (g3, ((Inr{((i, {==}), gd)}, Inr{(h, (all, (g, (bs, (r, (ww, (gs, (i, (q, (e1, ({==}, ({==}, sk))))))))))))}), {==}))))))))))}

def push.vals(mv: Vm(), +st: Bls(), +ps: Pts(), +ch: Bool, +h: Nt.Home, +all: Bls(), +i: J.Among(ps, h, all), +f: Nt.Fn, +g: Nt.Fn, +as: Atoms(), +bs: Atoms(), +d: Fl.Code, +e: Fl.Val, +ww: Nat, +fs: Frs(), +gs: Frs(), +sk: Sk(ps, ww, fs, gs), +gd: Tr(H.Code.is_framed(d, h, all)), +q: {Gb.Hoists.get(H.Home.hoists(all), f) == Some{Gb.Hoist{f, g, bs}} : Hm()},
  +n: {Fl.Atom.vals(e, as) == mv : Vm()}, +a: Tr(H.Atoms.are_early(bs)), +b: Tr(H.Atoms.are_below(bs, 1n+List.length(&2, Fl.Atom, as)))) ->
  Mid(st, ps, ch, ww, Fl.State{Fl.Code.push{f, as, d}, e, fs}, Fl.State{Fl.Code.push{g, Gb.Atoms.before(bs, as), Fl.Code.push{Gb.Fn.early(f), as, C(d, H.Home.hoists(all))}}, e, gs}):
  match mv:
    case None{}:
      Inl{(%Equal.sym(Vm(), Fl.Atom.vals(e, as), None{}, n) : {Fl.Step.with(_, z => Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{f, z}, fs}}}) == Fl.Step.wrong{} : Fl.Step}; {==})}
    case Some{+vs}:
      push.right(st, ps, ch, h, all, i, f, g, as, bs, d, e, vs, ww, fs, gs, sk, gd, q, n, before(bs, as, e, vs, Fl.Val.opq{}, a, b, n),
        S.alikes(bs, Fl.Val.opq{}, Fl.Val.opq{}, vs, a, (%Equal.sym(Nat, Fl.Val.length(vs), List.length(&2, Fl.Atom, as), vals.len(as, e, vs, n)) : Tr(H.Atoms.are_below(bs, 1n+_)); b)))

# an entry has the name that it is found under
def own.name(+all: Bls(), +h: Nt.Home, +o: Tr(Fs.Blocks.are_of(all, h, 0n)), +f: Nt.Fn, +f0: Nt.Fn, +g: Nt.Fn, +bs: Atoms(), +q: {Gb.Hoists.get(H.Home.hoists(all), f) == Some{Gb.Hoist{f0, g, bs}} : Hm()}) -> {Gb.Hoists.get(H.Home.hoists(all), f) == Some{Gb.Hoist{f, g, bs}} : Hm()}:
  (%K.p2.fst({f0 == f : Nt.Fn}, Ta.Entry(all, Ta.All(all), Gb.Hoist{f0, g, bs}), Ta.entry(all, h, o, f, Gb.Hoist{f0, g, bs}, q)) : {Gb.Hoists.get(H.Home.hoists(all), f) == Some{Gb.Hoist{_, g, bs}} : Hm()}; q)

def push.some(+st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +ch: Bool, +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), +f: Nt.Fn, +f0: Nt.Fn, +g: Nt.Fn, +bs: Atoms(), +as: Atoms(), +d: Fl.Code, +e: Fl.Val, +ww: Nat, +fs: Frs(), +gs: Frs(), +sk: Sk(ps, ww, fs, gs), g0: Go(ps, h, all, t, Fl.Code.push{f, as, d}), +q: {Gb.Hoists.get(t, f) == Some{Gb.Hoist{f0, g, bs}} : Hm()}) ->
  Mid(st, ps, ch, ww, Fl.State{Fl.Code.push{f, as, d}, e, fs}, Fl.State{Fl.Code.push{g, Gb.Atoms.before(bs, as), Fl.Code.push{Gb.Fn.early(f), as, C(d, t)}}, e, gs}):
  match g0:
    case Inl{+a}:
      K.none.some(Gb.Hoist, Mid(st, ps, ch, ww, Fl.State{Fl.Code.push{f, as, d}, e, fs}, Fl.State{Fl.Code.push{g, Gb.Atoms.before(bs, as), Fl.Code.push{Gb.Fn.early(f), as, C(d, t)}}, e, gs}), Gb.Hoist{f0, g, bs}, (%Sy.get.none(f) : {_ == Some{Gb.Hoist{f0, g, bs}} : Hm()}; (%a : {Gb.Hoists.get(_, f) == Some{Gb.Hoist{f0, g, bs}} : Hm()}; q)))
    case Inr{Tuple{Tuple{+i, +a}, +o}}:
      %Equal.sym(Gb.Hoists(), t, H.Home.hoists(all), a) : Mid(st, ps, ch, ww, Fl.State{Fl.Code.push{f, as, d}, e, fs}, Fl.State{Fl.Code.push{g, Gb.Atoms.before(bs, as), Fl.Code.push{Gb.Fn.early(f), as, C(d, _)}}, e, gs})
      +q1 = {(%a : {Gb.Hoists.get(_, f) == Some{Gb.Hoist{f0, g, bs}} : Hm()}; q) : {Gb.Hoists.get(H.Home.hoists(all), f) == Some{Gb.Hoist{f0, g, bs}} : Hm()}}
      +m = List.length(&2, Fl.Atom, as)
      +k = E.push.bound(ps, f, m, h, all, i, S.named(st, ps, good), S.framed(st, ps, good), K.and.l(H.Push.is_framed(f, m, h, all), H.Code.is_framed(d, h, all), o), f0, g, bs, q1)
      +x = K.p2.fst(Tr(H.Atoms.are_early(bs)), Tr(H.Atoms.are_below(bs, 1n+m)), k)
      +y = K.p2.snd(Tr(H.Atoms.are_early(bs)), Tr(H.Atoms.are_below(bs, 1n+m)), k)
      +z = K.p2.fst(Tr(Fs.Blocks.are_of(all, h, 0n)), Tr(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))), Jb.among.of(ps, h, all, i, S.named(st, ps, good)))
      push.vals(Fl.Atom.vals(e, as), st, ps, ch, h, all, i, f, g, as, bs, d, e, ww, fs, gs, sk, K.and.r(H.Push.is_framed(f, m, h, all), H.Code.is_framed(d, h, all), o), own.name(all, h, z, f, f0, g, bs, q1), {==}, x, y)

def push.if(m: Hm(), +st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +ch: Bool, +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), +f: Nt.Fn, +as: Atoms(), +d: Fl.Code, +e: Fl.Val, +ww: Nat, +fs: Frs(), +gs: Frs(), +sk: Sk(ps, ww, fs, gs), +g0: Go(ps, h, all, t, Fl.Code.push{f, as, d}), +q: {Gb.Hoists.get(t, f) == m : Hm()}) ->
  Adv(st, ps, ch, ww, Fl.State{Fl.Code.push{f, as, d}, e, fs}, Fl.State{Gb.Hoist.push(m, f, as, C(d, t)), e, gs}):
  match m:
    case None{}:
      Inl{S.with(Fl.Atom.vals(e, as), st, ps, ww, fs, gs, sk, vs => Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{f, vs}, fs}}}, vs => Fl.Step.next{Fl.State{C(d, t), e, Con{Fl.Frame{f, vs}, gs}}},
        +vs => A.under.none(st, ps, h, all, t, d, e, f, vs, ww, fs, gs, sk, E.go.on(ps, h, all, t, Fl.Code.push{f, as, d}, d, g0, o => K.and.r(H.Push.is_framed(f, List.length(&2, Fl.Atom, as), h, all), H.Code.is_framed(d, h, all), o))))}
    case Some{Gb.Hoist{+f0, +g, +bs}}:
      Inr{push.some(st, ps, good, ch, h, all, t, f, f0, g, bs, as, d, e, ww, fs, gs, sk, g0, q)}

# Jumps
# -----

# a step to a block that waits for a value is wrong
def jump.vals(mv: Vm(), +bs: Bls(), +f: Nt.Fn, +n: Nat, +c: Fl.Code, +fs: Frs(), +q: {Fl.Block.find(bs, f) == Some{Fl.Block{f, Fl.Way.frame{}, n, c}} : May()}) -> {Fl.Step.with(mv, vs => Fl.Step.enter(Fl.Block.find(bs, f), Fl.Way.run{}, vs, fs)) == Fl.Step.wrong{} : Fl.Step}:
  match mv:
    case None{}:
      {==}
    case Some{+vs}:
      %Equal.sym(May(), Fl.Block.find(bs, f), Some{Fl.Block{f, Fl.Way.frame{}, n, c}}, q) : {Fl.Step.enter(_, Fl.Way.run{}, vs, fs) == Fl.Step.wrong{} : Fl.Step}
      {==}

def jump.wrong(+st: Bls(), +ps: Pts(), +ch: Bool, +h: Nt.Home, +all: Bls(), +f: Nt.Fn, +g: Nt.Fn, +bs: Atoms(), +as: Atoms(), +e: Fl.Val, +fs: Frs(), w: Ea.Waits(ch, st, ps, h, all, f, g, bs)) -> {Fl.State.step(O(st, ps), Fl.State{Fl.Code.jump{f, as}, e, fs}) == Fl.Step.wrong{} : Fl.Step}:
  (+n, w1) = w
  (+c, w2) = w1
  (w3, _) = w2
  (q, _) = w3
  jump.vals(Fl.Atom.vals(e, as), O(st, ps), f, n, Fl.Code.push{g, bs, c}, fs, q)

def jump.some(+st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +ch: Bool, +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), +f: Nt.Fn, +f0: Nt.Fn, +g: Nt.Fn, +bs: Atoms(), +as: Atoms(), +e: Fl.Val, +fs: Frs(), g0: Go(ps, h, all, t, Fl.Code.jump{f, as}), +q: {Gb.Hoists.get(t, f) == Some{Gb.Hoist{f0, g, bs}} : Hm()}) ->
  {Fl.State.step(O(st, ps), Fl.State{Fl.Code.jump{f, as}, e, fs}) == Fl.Step.wrong{} : Fl.Step}:
  match g0:
    case Inl{+a}:
      K.none.some(Gb.Hoist, {Fl.State.step(O(st, ps), Fl.State{Fl.Code.jump{f, as}, e, fs}) == Fl.Step.wrong{} : Fl.Step}, Gb.Hoist{f0, g, bs}, (%Sy.get.none(f) : {_ == Some{Gb.Hoist{f0, g, bs}} : Hm()}; (%a : {Gb.Hoists.get(_, f) == Some{Gb.Hoist{f0, g, bs}} : Hm()}; q)))
    case Inr{Tuple{Tuple{+i, +a}, _}}:
      jump.wrong(st, ps, ch, h, all, f, g, bs, as, e, fs, A.waits(st, ps, good, ch, h, all, f, f0, g, bs, i, (%a : {Gb.Hoists.get(_, f) == Some{Gb.Hoist{f0, g, bs}} : Hm()}; q)))

def jump.if(m: Hm(), +st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +ch: Bool, +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), +f: Nt.Fn, +as: Atoms(), +e: Fl.Val, +ww: Nat, +fs: Frs(), +gs: Frs(), +sk: Sk(ps, ww, fs, gs), +g0: Go(ps, h, all, t, Fl.Code.jump{f, as}), +q: {Gb.Hoists.get(t, f) == m : Hm()}) ->
  Adv(st, ps, ch, ww, Fl.State{Fl.Code.jump{f, as}, e, fs}, Fl.State{Gb.Hoist.jump(m, f, as), e, gs}):
  match m:
    case None{}:
      Inl{S.with(Fl.Atom.vals(e, as), st, ps, ww, fs, gs, sk, vs => Fl.Step.enter(Fl.Block.find(O(st, ps), f), Fl.Way.run{}, vs, fs), vs => Fl.Step.enter(Fl.Block.find(N(st, ps, ch), f), Fl.Way.run{}, vs, gs), +vs => S.enter(st, ps, good, ch, f, Fl.Way.run{}, vs, ww, fs, gs, sk))}
    case Some{Gb.Hoist{+f0, +g, +bs}}:
      Inr{Inl{jump.some(st, ps, good, ch, h, all, t, f, f0, g, bs, as, e, fs, g0, q)}}

# The step of each code
# ---------------------

def Is.con(fs: Frs()) -> Nat:
  match fs:
    case Nil{}:
      0n
    case Con{_, _}:
      1n

def nil.con(+ps: Pts(), +w: Nat, +x: Fl.Frame, +hs: Frs(), k: Sk(ps, w, Nil{}, Con{x, hs})) -> Empty:
  (_, e) = k
  K.zero.succ(Empty, 0n, Equal.sym(Nat, 1n, 0n, Equal.cong(Frs(), Nat, z => Is.con(z), Con{x, hs}, Nil{}, e)))

def con.nil(+ps: Pts(), +w: Nat, +f: Nt.Fn, +vs: Fl.Val, +rest: Frs(), k: Sk(ps, w, Con{Fl.Frame{f, vs}, rest}, Nil{})) -> Empty:
  match k:
    case Inl{Tuple{+hs, Tuple{e, _}}}:
      K.zero.succ(Empty, 0n, Equal.cong(Frs(), Nat, z => Is.con(z), Nil{}, Con{Fl.Frame{f, vs}, hs}, e))
    case Inr{Tuple{+h, Tuple{+all, Tuple{+g, Tuple{+as, Tuple{+xs, Tuple{+u, Tuple{+hs, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{e, _}}}}}}}}}}}}}:
      K.zero.succ(Empty, 0n, Equal.cong(Frs(), Nat, z => Is.con(z), Nil{}, Con{Fl.Frame{Gb.Fn.early(f), vs}, Con{Fl.Frame{g, xs}, hs}}, e))

def ret.step(fs: Frs(), +st: Bls(), +ps: Pts(), +good: S.Good(st, ps), +ch: Bool, +a: Fl.Atom, +e: Fl.Val, +ww: Nat, gs: Frs(), +sk: Sk(ps, ww, fs, gs)) -> SR(st, ps, ww, Fl.State.step(O(st, ps), Fl.State{Fl.Code.ret{a}, e, fs}), Fl.State.step(N(st, ps, ch), Fl.State{Fl.Code.ret{a}, e, gs})):
  match fs gs:
    case Nil{} Nil{}:
      S.fine(Fl.Ret.is_fine(e, a, Nil{}), st, ps, ch, ww, Nil{}, Nil{}, sk, Fl.State{Fl.Code.ret{a}, e, Nil{}}, Fl.State{Fl.Code.ret{a}, e, Nil{}}, S.with(Fl.Atom.val(e, a), st, ps, ww, Nil{}, Nil{}, sk, v => Fl.Step.ret(O(st, ps), v, Nil{}), v => Fl.Step.ret(N(st, ps, ch), v, Nil{}), +v => A.ret(Nil{}, st, ps, good, ch, v, ww, Nil{}, sk)))
    case Con{Fl.Frame{+f, +vs}, +rest} Con{+x, +hs}:
      S.fine(Fl.Ret.is_fine(e, a, Con{Fl.Frame{f, vs}, rest}), st, ps, ch, ww, Con{Fl.Frame{f, vs}, rest}, Con{x, hs}, sk, Fl.State{Fl.Code.ret{a}, e, Con{Fl.Frame{f, vs}, rest}}, Fl.State{Fl.Code.ret{a}, e, Con{x, hs}}, S.with(Fl.Atom.val(e, a), st, ps, ww, Con{Fl.Frame{f, vs}, rest}, Con{x, hs}, sk, v => Fl.Step.ret(O(st, ps), v, Con{Fl.Frame{f, vs}, rest}), v => Fl.Step.ret(N(st, ps, ch), v, Con{x, hs}), +v => A.ret(Con{Fl.Frame{f, vs}, rest}, st, ps, good, ch, v, ww, Con{x, hs}, sk)))
    case Nil{} Con{+x, +hs}:
      Empty.absurd(SR(st, ps, ww, Fl.State.step(O(st, ps), Fl.State{Fl.Code.ret{a}, e, Nil{}}), Fl.State.step(N(st, ps, ch), Fl.State{Fl.Code.ret{a}, e, Con{x, hs}})), nil.con(ps, ww, x, hs, sk))
    case Con{Fl.Frame{+f, +vs}, +rest} Nil{}:
      Empty.absurd(SR(st, ps, ww, Fl.State.step(O(st, ps), Fl.State{Fl.Code.ret{a}, e, Con{Fl.Frame{f, vs}, rest}}), Fl.State.step(N(st, ps, ch), Fl.State{Fl.Code.ret{a}, e, Nil{}})), con.nil(ps, ww, f, vs, rest, sk))

def step(c: Fl.Code, +st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), +good: S.Good(st, ps), +ch: Bool, +e: Fl.Val, +ww: Nat, +fs: Frs(), +gs: Frs(), +sk: Sk(ps, ww, fs, gs), +g0: Go(ps, h, all, t, c)) -> Adv(st, ps, ch, ww, Fl.State{c, e, fs}, Fl.State{C(c, t), e, gs}):
  match c:
    case Fl.Code.op{+oo, +d}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.op{oo, d}, e, fs}), st, ps, ch, ww, fs, gs, sk, Fl.State{Fl.Code.op{oo, d}, e, fs}, Fl.State{Fl.Code.op{oo, C(d, t)}, e, gs}, S.with(Fl.Op.run(oo, e), st, ps, ww, fs, gs, sk, v => Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, v => Fl.Step.next{Fl.State{C(d, t), Fl.Val.snoc(e, v), gs}}, +v => S.go(st, ps, h, all, t, d, Fl.Val.snoc(e, v), ww, fs, gs, sk, g0)))}
    case Fl.Code.open{+a, +d}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.open{a, d}, e, fs}), st, ps, ch, ww, fs, gs, sk, Fl.State{Fl.Code.open{a, d}, e, fs}, Fl.State{Fl.Code.open{a, C(d, t)}, e, gs}, S.with(Fl.Atom.val(e, a), st, ps, ww, fs, gs, sk, v => Fl.Step.open(v, d, e, fs), v => Fl.Step.open(v, C(d, t), e, gs), +v => S.open(st, ps, h, all, t, v, d, e, ww, fs, gs, sk, g0)))}
    case Fl.Code.split{+q, +a, +d}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.split{q, a, d}, e, fs}), st, ps, ch, ww, fs, gs, sk, Fl.State{Fl.Code.split{q, a, d}, e, fs}, Fl.State{Fl.Code.split{q, a, C(d, t)}, e, gs}, S.with(Fl.Atom.val(e, a), st, ps, ww, fs, gs, sk, v => Fl.Step.split(q, Fl.Val.two(v), d, e, fs), v => Fl.Step.split(q, Fl.Val.two(v), C(d, t), e, gs), +v => S.split(st, ps, h, all, t, Fl.Val.two(v), q, d, e, ww, fs, gs, sk, g0)))}
    case Fl.Code.unpair{+a, +d}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.unpair{a, d}, e, fs}), st, ps, ch, ww, fs, gs, sk, Fl.State{Fl.Code.unpair{a, d}, e, fs}, Fl.State{Fl.Code.unpair{a, C(d, t)}, e, gs}, S.with(Fl.Atom.val(e, a), st, ps, ww, fs, gs, sk, v => Fl.Step.unpair(Fl.Val.two(v), d, e, fs), v => Fl.Step.unpair(Fl.Val.two(v), C(d, t), e, gs), +v => S.unpair(st, ps, h, all, t, Fl.Val.two(v), d, e, ww, fs, gs, sk, g0)))}
    case Fl.Code.pair{+q, +a, +d}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.pair{q, a, d}, e, fs}), st, ps, ch, ww, fs, gs, sk, Fl.State{Fl.Code.pair{q, a, d}, e, fs}, Fl.State{Fl.Code.pair{q, a, C(d, t)}, e, gs}, S.with(Fl.Atom.val(e, a), st, ps, ww, fs, gs, sk, v => Fl.Step.split(q, Fl.Val.pair(v), d, e, fs), v => Fl.Step.split(q, Fl.Val.pair(v), C(d, t), e, gs), +v => S.split(st, ps, h, all, t, Fl.Val.pair(v), q, d, e, ww, fs, gs, sk, g0)))}
    case Fl.Code.data{+a, +d}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.data{a, d}, e, fs}), st, ps, ch, ww, fs, gs, sk, Fl.State{Fl.Code.data{a, d}, e, fs}, Fl.State{Fl.Code.data{a, C(d, t)}, e, gs}, S.with(Fl.Atom.val(e, a), st, ps, ww, fs, gs, sk, v => Fl.Step.if(Fl.Val.is_data(v), Fl.State{d, e, fs}), v => Fl.Step.if(Fl.Val.is_data(v), Fl.State{C(d, t), e, gs}), +v => S.ifs(st, ps, h, all, t, Fl.Val.is_data(v), d, e, ww, fs, gs, sk, g0)))}
    case Fl.Code.rfl{+a, +d}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.rfl{a, d}, e, fs}), st, ps, ch, ww, fs, gs, sk, Fl.State{Fl.Code.rfl{a, d}, e, fs}, Fl.State{Fl.Code.rfl{a, C(d, t)}, e, gs}, S.with(Fl.Atom.val(e, a), st, ps, ww, fs, gs, sk, v => Fl.Step.rfl(v, Fl.State{d, e, fs}), v => Fl.Step.rfl(v, Fl.State{C(d, t), e, gs}), +v => S.rfl(st, ps, h, all, t, v, d, e, ww, fs, gs, sk, g0)))}
    case Fl.Code.norm{+a, +d}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.norm{a, d}, e, fs}), st, ps, ch, ww, fs, gs, sk, Fl.State{Fl.Code.norm{a, d}, e, fs}, Fl.State{Fl.Code.norm{a, C(d, t)}, e, gs}, S.with(Fl.Atom.val(e, a), st, ps, ww, fs, gs, sk, v => Fl.Step.bind(Fl.Val.norm(v), d, e, fs), v => Fl.Step.bind(Fl.Val.norm(v), C(d, t), e, gs), +v => S.bind(st, ps, h, all, t, Fl.Val.norm(v), d, e, ww, fs, gs, sk, g0)))}
    case Fl.Code.mat{+a, +k, +y, +m}:
      +gy = {E.go.on(ps, h, all, t, Fl.Code.mat{a, k, y, m}, y, g0, o => K.and.l(H.Code.is_framed(y, h, all), H.Code.is_framed(m, h, all), o)) : Go(ps, h, all, t, y)}
      +gm = {E.go.on(ps, h, all, t, Fl.Code.mat{a, k, y, m}, m, g0, o => K.and.r(H.Code.is_framed(y, h, all), H.Code.is_framed(m, h, all), o)) : Go(ps, h, all, t, m)}
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.mat{a, k, y, m}, e, fs}), st, ps, ch, ww, fs, gs, sk, Fl.State{Fl.Code.mat{a, k, y, m}, e, fs}, Fl.State{Fl.Code.mat{a, k, C(y, t), C(m, t)}, e, gs}, S.with(Fl.Atom.val(e, a), st, ps, ww, fs, gs, sk, v => Fl.Step.mat(v, k, y, m, e, fs), v => Fl.Step.mat(v, k, C(y, t), C(m, t), e, gs), +v => S.mat(st, ps, h, all, t, v, k, y, m, e, ww, fs, gs, sk, gy, gm)))}
    case Fl.Code.more{+a, +y, +m}:
      +gy = {E.go.on(ps, h, all, t, Fl.Code.more{a, y, m}, y, g0, o => K.and.l(H.Code.is_framed(y, h, all), H.Code.is_framed(m, h, all), o)) : Go(ps, h, all, t, y)}
      +gm = {E.go.on(ps, h, all, t, Fl.Code.more{a, y, m}, m, g0, o => K.and.r(H.Code.is_framed(y, h, all), H.Code.is_framed(m, h, all), o)) : Go(ps, h, all, t, m)}
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.more{a, y, m}, e, fs}), st, ps, ch, ww, fs, gs, sk, Fl.State{Fl.Code.more{a, y, m}, e, fs}, Fl.State{Fl.Code.more{a, C(y, t), C(m, t)}, e, gs}, S.with(Fl.Atom.val(e, a), st, ps, ww, fs, gs, sk, v => Fl.Step.more(v, y, m, e, fs), v => Fl.Step.more(v, C(y, t), C(m, t), e, gs), +v => S.more(st, ps, h, all, t, v, y, m, e, ww, fs, gs, sk, gy, gm)))}
    case Fl.Code.arm{+a, +k, +n, +y, +r, +m}:
      +gy = {E.go.on(ps, h, all, t, Fl.Code.arm{a, k, n, y, r, m}, y, g0, o => K.and.l(H.Code.is_framed(y, h, all), Bool.and(H.Code.is_framed(r, h, all), H.Code.is_framed(m, h, all)), o)) : Go(ps, h, all, t, y)}
      +gr = {E.go.on(ps, h, all, t, Fl.Code.arm{a, k, n, y, r, m}, r, g0, o => K.and.l(H.Code.is_framed(r, h, all), H.Code.is_framed(m, h, all), K.and.r(H.Code.is_framed(y, h, all), Bool.and(H.Code.is_framed(r, h, all), H.Code.is_framed(m, h, all)), o))) : Go(ps, h, all, t, r)}
      +gm = {E.go.on(ps, h, all, t, Fl.Code.arm{a, k, n, y, r, m}, m, g0, o => K.and.r(H.Code.is_framed(r, h, all), H.Code.is_framed(m, h, all), K.and.r(H.Code.is_framed(y, h, all), Bool.and(H.Code.is_framed(r, h, all), H.Code.is_framed(m, h, all)), o))) : Go(ps, h, all, t, m)}
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.arm{a, k, n, y, r, m}, e, fs}), st, ps, ch, ww, fs, gs, sk, Fl.State{Fl.Code.arm{a, k, n, y, r, m}, e, fs}, Fl.State{Fl.Code.arm{a, k, n, C(y, t), C(r, t), C(m, t)}, e, gs}, S.with(Fl.Atom.val(e, a), st, ps, ww, fs, gs, sk, v => Fl.Step.arm(v, k, n, y, r, m, e, fs), v => Fl.Step.arm(v, k, n, C(y, t), C(r, t), C(m, t), e, gs), +v => S.arm(st, ps, h, all, t, v, k, n, y, r, m, e, ww, fs, gs, sk, gy, gr, gm)))}
    case Fl.Code.num{+ty, +a, +y, +m}:
      +gy = {E.go.on(ps, h, all, t, Fl.Code.num{ty, a, y, m}, y, g0, o => K.and.l(H.Code.is_framed(y, h, all), H.Code.is_framed(m, h, all), o)) : Go(ps, h, all, t, y)}
      +gm = {E.go.on(ps, h, all, t, Fl.Code.num{ty, a, y, m}, m, g0, o => K.and.r(H.Code.is_framed(y, h, all), H.Code.is_framed(m, h, all), o)) : Go(ps, h, all, t, m)}
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.num{ty, a, y, m}, e, fs}), st, ps, ch, ww, fs, gs, sk, Fl.State{Fl.Code.num{ty, a, y, m}, e, fs}, Fl.State{Fl.Code.num{ty, a, C(y, t), C(m, t)}, e, gs}, S.with(Fl.Atom.val(e, a), st, ps, ww, fs, gs, sk, v => Fl.Step.pick(Fl.Val.is_num(ty, v), y, m, e, fs), v => Fl.Step.pick(Fl.Val.is_num(ty, v), C(y, t), C(m, t), e, gs), +v => S.pick(st, ps, h, all, t, Fl.Val.is_num(ty, v), y, m, e, ww, fs, gs, sk, gy, gm)))}
    case Fl.Code.test{+r, +a, +b, +y, +m}:
      +gy = {E.go.on(ps, h, all, t, Fl.Code.test{r, a, b, y, m}, y, g0, o => K.and.l(H.Code.is_framed(y, h, all), H.Code.is_framed(m, h, all), o)) : Go(ps, h, all, t, y)}
      +gm = {E.go.on(ps, h, all, t, Fl.Code.test{r, a, b, y, m}, m, g0, o => K.and.r(H.Code.is_framed(y, h, all), H.Code.is_framed(m, h, all), o)) : Go(ps, h, all, t, m)}
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.test{r, a, b, y, m}, e, fs}), st, ps, ch, ww, fs, gs, sk, Fl.State{Fl.Code.test{r, a, b, y, m}, e, fs}, Fl.State{Fl.Code.test{r, a, b, C(y, t), C(m, t)}, e, gs}, S.with2(Fl.Atom.val(e, a), Fl.Atom.val(e, b), st, ps, ww, fs, gs, sk, v => z => Fl.Step.test(Fl.Rel.run(r, v, z), y, m, e, fs), v => z => Fl.Step.test(Fl.Rel.run(r, v, z), C(y, t), C(m, t), e, gs), +v => +z => S.test(st, ps, h, all, t, Fl.Rel.run(r, v, z), y, m, e, ww, fs, gs, sk, gy, gm)))}
    case Fl.Code.len{+a, +y, +m}:
      +gy = {E.go.on(ps, h, all, t, Fl.Code.len{a, y, m}, y, g0, o => K.and.l(H.Code.is_framed(y, h, all), H.Code.is_framed(m, h, all), o)) : Go(ps, h, all, t, y)}
      +gm = {E.go.on(ps, h, all, t, Fl.Code.len{a, y, m}, m, g0, o => K.and.r(H.Code.is_framed(y, h, all), H.Code.is_framed(m, h, all), o)) : Go(ps, h, all, t, m)}
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.len{a, y, m}, e, fs}), st, ps, ch, ww, fs, gs, sk, Fl.State{Fl.Code.len{a, y, m}, e, fs}, Fl.State{Fl.Code.len{a, C(y, t), C(m, t)}, e, gs}, S.with(Fl.Atom.val(e, a), st, ps, ww, fs, gs, sk, v => Fl.Step.found(Fl.Val.size(v), y, m, e, fs), v => Fl.Step.found(Fl.Val.size(v), C(y, t), C(m, t), e, gs), +v => S.found(st, ps, h, all, t, Fl.Val.size(v), y, m, e, ww, fs, gs, sk, gy, gm)))}
    case Fl.Code.at{+a, +n, +i, +y, +m}:
      +gy = {E.go.on(ps, h, all, t, Fl.Code.at{a, n, i, y, m}, y, g0, o => K.and.l(H.Code.is_framed(y, h, all), H.Code.is_framed(m, h, all), o)) : Go(ps, h, all, t, y)}
      +gm = {E.go.on(ps, h, all, t, Fl.Code.at{a, n, i, y, m}, m, g0, o => K.and.r(H.Code.is_framed(y, h, all), H.Code.is_framed(m, h, all), o)) : Go(ps, h, all, t, m)}
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.at{a, n, i, y, m}, e, fs}), st, ps, ch, ww, fs, gs, sk, Fl.State{Fl.Code.at{a, n, i, y, m}, e, fs}, Fl.State{Fl.Code.at{a, n, i, C(y, t), C(m, t)}, e, gs}, S.with(Fl.Atom.val(e, a), st, ps, ww, fs, gs, sk, v => Fl.Step.with2(Fl.Atom.val(e, n), Fl.Atom.val(e, i), i1 => i2 => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(n), v, i1, i2, n0 => i0 => Fl.Val.look(v, n0, i0)), y, m, e, fs)), v => Fl.Step.with2(Fl.Atom.val(e, n), Fl.Atom.val(e, i), i1 => i2 => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(n), v, i1, i2, n0 => i0 => Fl.Val.look(v, n0, i0)), C(y, t), C(m, t), e, gs)), +v => S.with2(Fl.Atom.val(e, n), Fl.Atom.val(e, i), st, ps, ww, fs, gs, sk, i1 => i2 => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(n), v, i1, i2, n0 => i0 => Fl.Val.look(v, n0, i0)), y, m, e, fs), i1 => i2 => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(n), v, i1, i2, n0 => i0 => Fl.Val.look(v, n0, i0)), C(y, t), C(m, t), e, gs), +i1 => +i2 => S.array(st, ps, h, all, t, Fl.Val.index(Fl.Atom.is_nil(n), v, i1, i2, n0 => i0 => Fl.Val.look(v, n0, i0)), y, m, e, ww, fs, gs, sk, gy, gm))))}
    case Fl.Code.put{+a, +n, +i, +b, +y, +m}:
      +gy = {E.go.on(ps, h, all, t, Fl.Code.put{a, n, i, b, y, m}, y, g0, o => K.and.l(H.Code.is_framed(y, h, all), H.Code.is_framed(m, h, all), o)) : Go(ps, h, all, t, y)}
      +gm = {E.go.on(ps, h, all, t, Fl.Code.put{a, n, i, b, y, m}, m, g0, o => K.and.r(H.Code.is_framed(y, h, all), H.Code.is_framed(m, h, all), o)) : Go(ps, h, all, t, m)}
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.put{a, n, i, b, y, m}, e, fs}), st, ps, ch, ww, fs, gs, sk, Fl.State{Fl.Code.put{a, n, i, b, y, m}, e, fs}, Fl.State{Fl.Code.put{a, n, i, b, C(y, t), C(m, t)}, e, gs}, S.with2(Fl.Atom.val(e, a), Fl.Atom.val(e, b), st, ps, ww, fs, gs, sk, v => z => Fl.Step.with2(Fl.Atom.val(e, n), Fl.Atom.val(e, i), i1 => i2 => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(n), v, i1, i2, n0 => i0 => Fl.Val.write(v, n0, i0, z)), y, m, e, fs)), v => z => Fl.Step.with2(Fl.Atom.val(e, n), Fl.Atom.val(e, i), i1 => i2 => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(n), v, i1, i2, n0 => i0 => Fl.Val.write(v, n0, i0, z)), C(y, t), C(m, t), e, gs)), +v => +z => S.with2(Fl.Atom.val(e, n), Fl.Atom.val(e, i), st, ps, ww, fs, gs, sk, i1 => i2 => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(n), v, i1, i2, n0 => i0 => Fl.Val.write(v, n0, i0, z)), y, m, e, fs), i1 => i2 => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(n), v, i1, i2, n0 => i0 => Fl.Val.write(v, n0, i0, z)), C(y, t), C(m, t), e, gs), +i1 => +i2 => S.array(st, ps, h, all, t, Fl.Val.index(Fl.Atom.is_nil(n), v, i1, i2, n0 => i0 => Fl.Val.write(v, n0, i0, z)), y, m, e, ww, fs, gs, sk, gy, gm))))}
    case Fl.Code.eval{+a}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.eval{a}, e, fs}), st, ps, ch, ww, fs, gs, sk, Fl.State{Fl.Code.eval{a}, e, fs}, Fl.State{Fl.Code.eval{a}, e, gs}, S.with(Fl.Atom.val(e, a), st, ps, ww, fs, gs, sk, v => Fl.Step.eval(O(st, ps), v, fs), v => Fl.Step.eval(N(st, ps, ch), v, gs), +v => A.eval.if(Fl.Val.is_data(v), st, ps, good, ch, v, ww, fs, gs, sk)))}
    case Fl.Code.app{+q, +a, +b}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.app{q, a, b}, e, fs}), st, ps, ch, ww, fs, gs, sk, Fl.State{Fl.Code.app{q, a, b}, e, fs}, Fl.State{Fl.Code.app{q, a, b}, e, gs}, S.with2(Fl.Atom.val(e, a), Fl.Atom.val(e, b), st, ps, ww, fs, gs, sk, v => z => Fl.Step.app(O(st, ps), q, v, z, fs), v => z => Fl.Step.app(N(st, ps, ch), q, v, z, gs), +v => +z => A.app(v, st, ps, good, ch, q, z, ww, fs, gs, sk)))}
    case Fl.Code.apply{+q, +a, +b}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.apply{q, a, b}, e, fs}), st, ps, ch, ww, fs, gs, sk, Fl.State{Fl.Code.apply{q, a, b}, e, fs}, Fl.State{Fl.Code.apply{q, a, b}, e, gs}, S.with2(Fl.Atom.val(e, a), Fl.Atom.val(e, b), st, ps, ww, fs, gs, sk, v => z => Fl.Step.apply(O(st, ps), q, v, z, fs), v => z => Fl.Step.apply(N(st, ps, ch), q, v, z, gs), +v => +z => A.apply(z, st, ps, good, ch, q, v, ww, fs, gs, sk)))}
    case Fl.Code.min{+a, +b}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.min{a, b}, e, fs}), st, ps, ch, ww, fs, gs, sk, Fl.State{Fl.Code.min{a, b}, e, fs}, Fl.State{Fl.Code.min{a, b}, e, gs}, S.with2(Fl.Atom.val(e, a), Fl.Atom.val(e, b), st, ps, ww, fs, gs, sk, v => z => Fl.Step.min(v, z, O(st, ps), fs), v => z => Fl.Step.min(v, z, N(st, ps, ch), gs), +v => +z => A.min(v, z, st, ps, good, ch, ww, fs, gs, sk)))}
    case Fl.Code.ret{+a}:
      Inl{ret.step(fs, st, ps, good, ch, a, e, ww, gs, sk)}
    case Fl.Code.stuck{}:
      Inl{Unit{}}
    case Fl.Code.push{+f, +as, +d}:
      push.if(Gb.Hoists.get(t, f), st, ps, good, ch, h, all, t, f, as, d, e, ww, fs, gs, sk, g0, {==})
    case Fl.Code.jump{+f, +as}:
      jump.if(Gb.Hoists.get(t, f), st, ps, good, ch, h, all, t, f, as, e, ww, fs, gs, sk, g0, {==})

