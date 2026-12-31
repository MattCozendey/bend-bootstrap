# frames in time: the step of each code, in both programs
# =======================================================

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
import ./both_find.bend as F
import ./both_enter.bend as Eb
import ./both_step.bend as S
import ./both_act.bend as A
import ./both_spec.bend as B
import ../../../../Compiler/Select/proofs/join_spec.bend as J
import ../../../../Compiler/Select/impl.bend as Sl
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

def C(c: Fl.Code, +t: Gb.Hoists()) -> Fl.Code:
  Gb.Code.hoist(c, t)

def Go(ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), c: Fl.Code) -> Data:
  S.Go(ps, h, all, t, c)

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

def before(bs: Atoms(), +as: Atoms(), +e: Fl.Val, +vs: Fl.Val, +x: Fl.Val, +i: Tr(H.Atoms.are_early(bs)), +b: Tr(H.Atoms.are_below(bs, 1n+List.length(&2, Fl.Atom, as))), +h: {Fl.Atom.vals(e, as) == Some{vs} : Vm()}) -> {Fl.Atom.vals(e, Gb.Atoms.before(bs, as)) == Fl.Atom.vals(Fl.Val.con{x, vs}, bs) : Vm()}:
  match bs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      +n = {1n+List.length(&2, Fl.Atom, as) : Nat}
      %before.atom(a, as, e, vs, x, K.and.l(H.Atom.is_early(a), H.Atoms.are_early(rest), i), K.and.l(H.Atom.is_below(a, n), H.Atoms.are_below(rest, n), b), h) : {Fl.Atom.vals.con(Fl.Atom.val(e, Gb.Atom.before(a, as)), Fl.Atom.vals(e, Gb.Atoms.before(rest, as))) == Fl.Atom.vals.con(_, Fl.Atom.vals(Fl.Val.con{x, vs}, rest)) : Vm()}
      Equal.cong(Vm(), Vm(), z => Fl.Atom.vals.con(Fl.Atom.val(e, Gb.Atom.before(a, as)), z), Fl.Atom.vals(e, Gb.Atoms.before(rest, as)), Fl.Atom.vals(Fl.Val.con{x, vs}, rest),
        before(rest, as, e, vs, x, K.and.r(H.Atom.is_early(a), H.Atoms.are_early(rest), i), K.and.r(H.Atom.is_below(a, n), H.Atoms.are_below(rest, n), b), h))

# What a step of p and one or two of the other program do
# -------------------------------------------------------

# the code c goes on with a push of a frame f' of the home h, in the new block
def Between(+ps: Pts(), +c: Fl.Code) -> Data:
  Sigma<&2, &2, Nt.Home, +h => Sigma<&2, &2, Bls(), +all => Sigma<&2, &2, Nt.Fn, +f => Sigma<&2, &2, Atoms(), +as => Sigma<&2, &2, Fl.Code, +d => Sigma<&2, &2, Gb.Hoist, +x =>
    K.P2(K.P2(J.Among(ps, h, all), Tr(H.Code.is_framed(d, h, all))), K.P2({E.Get(H.Home.hoists(all), f) == Some{x} : Hm()}, {c == Fl.Code.push{Gb.Fn.early(f), as, C(d, H.Home.hoists(all))} : Fl.Code}))>>>>>>

# p goes from s to s1; the other program goes from u to m, where it has pushed g, and then to u1, where it has pushed f' too
def Mid(+st: Bls(), +ps: Pts(), +wn: Nat, +s: Fl.State, +u: Fl.State) -> Data:
  Sigma<&2, &2, Fl.State, +s1 => Sigma<&2, &2, Fl.State, +m => Sigma<&2, &2, Fl.State, +u1 => K.P2(K.P2({Fl.State.step(O(st, ps), s) == Fl.Step.next{s1} : Fl.Step}, K.P2({Fl.State.step(N(st, ps), u) == Fl.Step.next{m} : Fl.Step}, {Fl.State.step(N(st, ps), m) == Fl.Step.next{u1} : Fl.Step})),
    K.P2(Between(ps, H.State.code(m)), K.P2({S.Len(H.State.frames(u1)) == 1n+Nat.add(wn, S.Len(H.State.frames(s1))) : Nat}, S.Same(st, ps, s1, u1))))>>>

def Adv(+st: Bls(), +ps: Pts(), +wn: Nat, +s: Fl.State, +u: Fl.State) -> Data:
  Either<&2, &2, S.Rel(st, ps, wn, Fl.State.step(O(st, ps), s), Fl.State.step(N(st, ps), u)), Mid(st, ps, wn, s, u)>

# a code with an entry is one of a new block
def where.some(+ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), +f: Nt.Fn, +x: Gb.Hoist, +q: {E.Get(t, f) == Some{x} : Hm()}, w: Eb.Where(ps, h, all, t)) -> K.P2(J.Among(ps, h, all), {t == H.Home.hoists(all) : Gb.Hoists()}):
  match w:
    case Inl{Tuple{_, b}}:
      K.none.some(Gb.Hoist, K.P2(J.Among(ps, h, all), {t == H.Home.hoists(all) : Gb.Hoists()}), x, (%Sy.get.none(f) : {_ == Some{x} : Hm()}; (%b : {E.Get(_, f) == Some{x} : Hm()}; q)))
    case Inr{Tuple{i, Inl{b}}}:
      K.none.some(Gb.Hoist, K.P2(J.Among(ps, h, all), {t == H.Home.hoists(all) : Gb.Hoists()}), x, (%Sy.get.none(f) : {_ == Some{x} : Hm()}; (%b : {E.Get(_, f) == Some{x} : Hm()}; q)))
    case Inr{Tuple{i, Inr{b}}}:
      (i, b)

# the values of g, from those of f
def push.mid(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +f: Nt.Fn, +g: Nt.Fn, +as: Atoms(), +bs: Atoms(), +d: Fl.Code, +e: Fl.Val, +vs: Fl.Val, +fs: Frs(), +zs: Frs(), +wn: Nat, on: S.On(st, ps, wn, fs, zs), +i: J.Among(ps, h, all), +o: Tr(H.Code.is_framed(d, h, all)), +x: Gb.Hoist, +q: {E.Get(H.Home.hoists(all), f) == Some{x} : Hm()},
  +at: {At(ps, f) == Some{Gb.Hoist{f, g, bs}} : Hm()}, +n: {Fl.Atom.vals(e, as) == Some{vs} : Vm()}, +b: {Fl.Atom.vals(e, Gb.Atoms.before(bs, as)) == Fl.Atom.vals(Fl.Val.con{Fl.Val.opq{}, vs}, bs) : Vm()}, l: S.Alikes(Fl.Val.opq{}, Fl.Val.opq{}, vs, bs)) ->
  Mid(st, ps, wn, Fl.State{Fl.Code.push{f, as, d}, e, fs}, Fl.State{Fl.Code.push{g, Gb.Atoms.before(bs, as), Fl.Code.push{Gb.Fn.early(f), as, C(d, H.Home.hoists(all))}}, e, zs}):
  match on l:
    case Tuple{+k, +cn} Tuple{+r, Tuple{+e1, _}}:
      +t = H.Home.hoists(all)
      +w = Gb.Fn.early(f)
      +z = {Fl.Frame{g, r} : Fl.Frame}
      +y = {Fl.Frame{w, vs} : Fl.Frame}
      +vg = Equal.trans(Vm(), Fl.Atom.vals(e, Gb.Atoms.before(bs, as)), Fl.Atom.vals(Fl.Val.con{Fl.Val.opq{}, vs}, bs), Some{r}, b, e1)
      +under = {(%Equal.sym(Vm(), Fl.Atom.vals(Fl.Val.con{Fl.Val.opq{}, vs}, bs), Some{r}, e1) : {Maybe.default(&2, Fl.Val, _, Fl.Val.nil{}) == r : Fl.Val}; {==}) : {B.Under(vs, bs) == r : Fl.Val}}
      +len = {Equal.cong(Nat, Nat, a => 2n+a, S.Len(zs), Nat.add(wn, S.Len(fs)), cn) : {2n+S.Len(zs) == 2n+Nat.add(wn, S.Len(fs)) : Nat}}
      +so = {(%Equal.sym(Vm(), Fl.Atom.vals(e, as), Some{vs}, n) : {Fl.Step.with(_, a => Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{f, a}, fs}}}) == Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{f, vs}, fs}}} : Fl.Step}; {==}) : {Fl.State.step(O(st, ps), Fl.State{Fl.Code.push{f, as, d}, e, fs}) == Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{f, vs}, fs}}} : Fl.Step}}
      +s1 = {(%Equal.sym(Vm(), Fl.Atom.vals(e, Gb.Atoms.before(bs, as)), Some{r}, vg) : {Fl.Step.with(_, a => Fl.Step.next{Fl.State{Fl.Code.push{w, as, C(d, t)}, e, Con{Fl.Frame{g, a}, zs}}}) == Fl.Step.next{Fl.State{Fl.Code.push{w, as, C(d, t)}, e, Con{z, zs}}} : Fl.Step}; {==}) :
        {Fl.State.step(N(st, ps), Fl.State{Fl.Code.push{g, Gb.Atoms.before(bs, as), Fl.Code.push{w, as, C(d, t)}}, e, zs}) == Fl.Step.next{Fl.State{Fl.Code.push{w, as, C(d, t)}, e, Con{z, zs}}} : Fl.Step}}
      +s2 = {(%Equal.sym(Vm(), Fl.Atom.vals(e, as), Some{vs}, n) : {Fl.Step.with(_, a => Fl.Step.next{Fl.State{C(d, t), e, Con{Fl.Frame{w, a}, Con{z, zs}}}}) == Fl.Step.next{Fl.State{C(d, t), e, Con{y, Con{z, zs}}}} : Fl.Step}; {==}) :
        {Fl.State.step(N(st, ps), Fl.State{Fl.Code.push{w, as, C(d, t)}, e, Con{z, zs}}) == Fl.Step.next{Fl.State{C(d, t), e, Con{y, Con{z, zs}}}} : Fl.Step}}
      +count = {Equal.trans(Nat, 2n+S.Len(zs), 2n+Nat.add(wn, S.Len(fs)), 1n+Nat.add(wn, 1n+S.Len(fs)), len, Equal.cong(Nat, Nat, a => 1n+a, 1n+Nat.add(wn, S.Len(fs)), Nat.add(wn, 1n+S.Len(fs)), Equal.sym(Nat, Nat.add(wn, 1n+S.Len(fs)), 1n+Nat.add(wn, S.Len(fs)), K.add.succ(wn, S.Len(fs))))) : {2n+S.Len(zs) == 1n+Nat.add(wn, 1n+S.Len(fs)) : Nat}}
      +between = {(h, (all, (f, (as, (d, (x, ((i, o), (q, {==})))))))) : Between(ps, Fl.Code.push{w, as, C(d, t)})}
      +pair = {(bs, (at, ({==}, ({==}, under)))) : B.Frame.pair(Fs.Prog{st, ps}, Fl.Frame{f, vs}, y, z)}
      +same = {(h, (all, (t, ((Inr{(i, Inr{{==}})}, o), (({==}, {==}), Inr{(pair, k)}))))) : S.Same(st, ps, Fl.State{d, e, Con{Fl.Frame{f, vs}, fs}}, Fl.State{C(d, t), e, Con{y, Con{z, zs}}})}
      (Fl.State{d, e, Con{Fl.Frame{f, vs}, fs}}, (Fl.State{Fl.Code.push{w, as, C(d, t)}, e, Con{z, zs}}, (Fl.State{C(d, t), e, Con{y, Con{z, zs}}}, ((so, (s1, s2)), (between, (count, same))))))

def push.vals(mv: Vm(), +st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +f: Nt.Fn, +g: Nt.Fn, +as: Atoms(), +bs: Atoms(), +d: Fl.Code, +e: Fl.Val, +fs: Frs(), +zs: Frs(), +wn: Nat, +on: S.On(st, ps, wn, fs, zs), +i: J.Among(ps, h, all), +o: Tr(H.Code.is_framed(d, h, all)), +x: Gb.Hoist, +q: {E.Get(H.Home.hoists(all), f) == Some{x} : Hm()},
  +at: {At(ps, f) == Some{Gb.Hoist{f, g, bs}} : Hm()}, +n: {Fl.Atom.vals(e, as) == mv : Vm()}, +ie: Tr(H.Atoms.are_early(bs)), +ib: Tr(H.Atoms.are_below(bs, 1n+List.length(&2, Fl.Atom, as)))) ->
  Adv(st, ps, wn, Fl.State{Fl.Code.push{f, as, d}, e, fs}, Fl.State{Fl.Code.push{g, Gb.Atoms.before(bs, as), Fl.Code.push{Gb.Fn.early(f), as, C(d, H.Home.hoists(all))}}, e, zs}):
  match mv:
    case None{}:
      Inl{(%Equal.sym(Vm(), Fl.Atom.vals(e, as), None{}, n) : S.Rel(st, ps, wn, Fl.Step.with(_, a => Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{f, a}, fs}}}), Fl.State.step(N(st, ps), Fl.State{Fl.Code.push{g, Gb.Atoms.before(bs, as), Fl.Code.push{Gb.Fn.early(f), as, C(d, H.Home.hoists(all))}}, e, zs})); Unit{})}
    case Some{+vs}:
      Inr{push.mid(st, ps, h, all, f, g, as, bs, d, e, vs, fs, zs, wn, on, i, o, x, q, at, n, before(bs, as, e, vs, Fl.Val.opq{}, ie, ib, n),
        S.alikes(bs, Fl.Val.opq{}, Fl.Val.opq{}, vs, ie, (%Equal.sym(Nat, Fl.Val.length(vs), List.length(&2, Fl.Atom, as), vals.len(as, e, vs, n)) : Tr(H.Atoms.are_below(bs, 1n+_)); ib)))}

# the entry of f has the name f
def entry.name(+st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), +h: Nt.Home, +all: Bls(), +i: J.Among(ps, h, all), +f: Nt.Fn, +f0: Nt.Fn, +g: Nt.Fn, +bs: Atoms(), +q: {E.Get(H.Home.hoists(all), f) == Some{Gb.Hoist{f0, g, bs}} : Hm()}) -> {f0 == f : Nt.Fn}:
  K.p2.fst({f0 == f : Nt.Fn}, Ta.Entry(all, Ta.All(all), Gb.Hoist{f0, g, bs}), Ta.entry(all, h, K.p2.fst(Tr(Fs.Blocks.are_of(all, h, 0n)), Tr(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))), Jb.among.of(ps, h, all, i, Eb.named(st, ps, good))), f, Gb.Hoist{f0, g, bs}, q))

def push.some(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), +good: Eb.Good(st, ps), +f: Nt.Fn, +as: Atoms(), +d: Fl.Code, +e: Fl.Val, +fs: Frs(), +zs: Frs(), +wn: Nat, +on: S.On(st, ps, wn, fs, zs), +o: Tr(H.Code.is_framed(Fl.Code.push{f, as, d}, h, all)), +f0: Nt.Fn, +g: Nt.Fn, +bs: Atoms(), +q: {E.Get(t, f) == Some{Gb.Hoist{f0, g, bs}} : Hm()}, w: K.P2(J.Among(ps, h, all), {t == H.Home.hoists(all) : Gb.Hoists()})) ->
  Adv(st, ps, wn, Fl.State{Fl.Code.push{f, as, d}, e, fs}, Fl.State{Fl.Code.push{g, Gb.Atoms.before(bs, as), Fl.Code.push{Gb.Fn.early(f), as, C(d, t)}}, e, zs}):
  (+i, +b) = w
  +T = H.Home.hoists(all)
  +n = List.length(&2, Fl.Atom, as)
  +q1 = {(%b : {E.Get(_, f) == Some{Gb.Hoist{f0, g, bs}} : Hm()}; q) : {E.Get(T, f) == Some{Gb.Hoist{f0, g, bs}} : Hm()}}
  +pf = K.and.l(H.Push.is_framed(f, n, h, all), H.Code.is_framed(d, h, all), o)
  +ew = {Inr{(i, {==})} : E.Where(ps, h, all, T)}
  +nm = entry.name(st, ps, good, h, all, i, f, f0, g, bs, q1)
  +at = {(%nm : {At(ps, f) == Some{Gb.Hoist{_, g, bs}} : Hm()}; Equal.trans(Hm(), At(ps, f), E.Get(T, f), Some{Gb.Hoist{f0, g, bs}}, E.push.at(ps, f, n, h, all, T, ew, Eb.named(st, ps, good), pf), q1)) : {At(ps, f) == Some{Gb.Hoist{f, g, bs}} : Hm()}}
  +k = E.push.bound(ps, f, n, h, all, T, ew, Eb.named(st, ps, good), Eb.framed(st, ps, good), pf, f0, g, bs, q1)
  %Equal.sym(Gb.Hoists(), t, T, b) : Adv(st, ps, wn, Fl.State{Fl.Code.push{f, as, d}, e, fs}, Fl.State{Fl.Code.push{g, Gb.Atoms.before(bs, as), Fl.Code.push{Gb.Fn.early(f), as, C(d, _)}}, e, zs})
  push.vals(Fl.Atom.vals(e, as), st, ps, h, all, f, g, as, bs, d, e, fs, zs, wn, on, i, K.and.r(H.Push.is_framed(f, n, h, all), H.Code.is_framed(d, h, all), o), Gb.Hoist{f0, g, bs}, q1, at, {==},
    K.p2.fst(Tr(H.Atoms.are_early(bs)), Tr(H.Atoms.are_below(bs, 1n+n)), k), K.p2.snd(Tr(H.Atoms.are_early(bs)), Tr(H.Atoms.are_below(bs, 1n+n)), k))

def push.if(m: Hm(), +st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), +good: Eb.Good(st, ps), +f: Nt.Fn, +as: Atoms(), +d: Fl.Code, +e: Fl.Val, +fs: Frs(), +zs: Frs(), +wn: Nat, +on: S.On(st, ps, wn, fs, zs), +w: Eb.Where(ps, h, all, t), +o: Tr(H.Code.is_framed(Fl.Code.push{f, as, d}, h, all)), +q: {E.Get(t, f) == m : Hm()}) ->
  Adv(st, ps, wn, Fl.State{Fl.Code.push{f, as, d}, e, fs}, Fl.State{Gb.Hoist.push(m, f, as, C(d, t)), e, zs}):
  match m:
    case None{}:
      Inl{S.with(Fl.Atom.vals(e, as), st, ps, wn, vs => Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{f, vs}, fs}}}, vs => Fl.Step.next{Fl.State{C(d, t), e, Con{Fl.Frame{f, vs}, zs}}},
        +vs => A.under.none(st, ps, h, all, t, d, e, f, vs, fs, zs, wn, on, (w, K.and.r(H.Push.is_framed(f, List.length(&2, Fl.Atom, as), h, all), H.Code.is_framed(d, h, all), o))))}
    case Some{Gb.Hoist{+f0, +g, +bs}}:
      push.some(st, ps, h, all, t, good, f, as, d, e, fs, zs, wn, on, o, f0, g, bs, q, where.some(ps, h, all, t, f, Gb.Hoist{f0, g, bs}, q, w))

# Jumps
# -----

def at.of(+all: Bls(), +h: Nt.Home, +f: Nt.Fn, +f0: Nt.Fn, +g: Nt.Fn, +bs: Atoms(), +o: Tr(Fs.Blocks.are_of(all, h, 0n)), +r: Tr(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))), w: K.P2({f0 == f : Nt.Fn}, Ta.Entry(all, Ta.All(all), Gb.Hoist{f0, g, bs}))) -> Tr(H.Fn.is_of(f, h)):
  (+n, w1) = w
  (+b, w2) = w1
  (q, _) = w2
  E.found.of(all, h, 0n, f, b, o, r, (%n : {Fl.Block.find(all, _) == Some{b} : May()}; q))

# a frame of the table of a home does the same in p
def at.table(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +f: Nt.Fn, +f0: Nt.Fn, +g: Nt.Fn, +bs: Atoms(), +n: Tr(Fs.Parts.are_named(ps)), +i: J.Among(ps, h, all), +q: {E.Get(H.Home.hoists(all), f) == Some{Gb.Hoist{f0, g, bs}} : Hm()}) -> {At(ps, f) == Some{Gb.Hoist{f0, g, bs}} : Hm()}:
  +k = Jb.among.of(ps, h, all, i, n)
  +o = K.p2.fst(Tr(Fs.Blocks.are_of(all, h, 0n)), Tr(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))), k)
  +r = K.p2.snd(Tr(Fs.Blocks.are_of(all, h, 0n)), Tr(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))), k)
  Equal.trans(Hm(), At(ps, f), E.Get(H.Home.hoists(all), f), Some{Gb.Hoist{f0, g, bs}}, E.at.here(ps, f, h, all, n, i, at.of(all, h, f, f0, g, bs, o, r, Ta.entry(all, h, o, f, Gb.Hoist{f0, g, bs}, q))), q)

# a jump to a block that waits for a value is wrong
def jump.wrong(mv: Vm(), +st: Bls(), +ps: Pts(), +f: Nt.Fn, +g: Nt.Fn, +as: Atoms(), +fs: Frs(), r: Eb.Early(st, ps, f, g, as)) -> {Fl.Step.with(mv, vs => Fl.Step.enter(Fl.Block.find(O(st, ps), f), Fl.Way.run{}, vs, fs)) == Fl.Step.wrong{} : Fl.Step}:
  match mv r:
    case None{} _:
      {==}
    case Some{+vs} Tuple{+m, Tuple{+c, Tuple{+h, Tuple{+all, Tuple{_, Tuple{_, Tuple{+eo, _}}}}}}}:
      %Equal.sym(May(), Fl.Block.find(O(st, ps), f), Some{Fl.Block{f, Fl.Way.frame{}, m, Fl.Code.push{g, as, c}}}, eo) : {Fl.Step.enter(_, Fl.Way.run{}, vs, fs) == Fl.Step.wrong{} : Fl.Step}
      {==}

def jump.some(+st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), +good: Eb.Good(st, ps), +wn: Nat, +f: Nt.Fn, +as: Atoms(), +e: Fl.Val, +fs: Frs(), +b: Fl.Step, +f0: Nt.Fn, +g: Nt.Fn, +bs: Atoms(), +q: {E.Get(t, f) == Some{Gb.Hoist{f0, g, bs}} : Hm()}, w: K.P2(J.Among(ps, h, all), {t == H.Home.hoists(all) : Gb.Hoists()})) ->
  S.Rel(st, ps, wn, Fl.Step.with(Fl.Atom.vals(e, as), vs => Fl.Step.enter(Fl.Block.find(O(st, ps), f), Fl.Way.run{}, vs, fs)), b):
  (+i, +j) = w
  +q1 = {(%j : {E.Get(_, f) == Some{Gb.Hoist{f0, g, bs}} : Hm()}; q) : {E.Get(H.Home.hoists(all), f) == Some{Gb.Hoist{f0, g, bs}} : Hm()}}
  %Equal.sym(Fl.Step, Fl.Step.with(Fl.Atom.vals(e, as), vs => Fl.Step.enter(Fl.Block.find(O(st, ps), f), Fl.Way.run{}, vs, fs)), Fl.Step.wrong{},
    jump.wrong(Fl.Atom.vals(e, as), st, ps, f, g, bs, fs, Eb.early(st, ps, good, f, f0, g, bs, at.table(st, ps, h, all, f, f0, g, bs, Eb.named(st, ps, good), i, q1)))) : S.Rel(st, ps, wn, _, b)
  Unit{}

def jump.if(m: Hm(), +st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), +good: Eb.Good(st, ps), +f: Nt.Fn, +as: Atoms(), +e: Fl.Val, +fs: Frs(), +zs: Frs(), +wn: Nat, +on: S.On(st, ps, wn, fs, zs), +w: Eb.Where(ps, h, all, t), +q: {E.Get(t, f) == m : Hm()}) ->
  Adv(st, ps, wn, Fl.State{Fl.Code.jump{f, as}, e, fs}, Fl.State{Gb.Hoist.jump(m, f, as), e, zs}):
  match m:
    case None{}:
      Inl{S.with(Fl.Atom.vals(e, as), st, ps, wn, vs => Fl.Step.enter(Fl.Block.find(O(st, ps), f), Fl.Way.run{}, vs, fs), vs => Fl.Step.enter(Fl.Block.find(N(st, ps), f), Fl.Way.run{}, vs, zs), +vs => S.enter(st, ps, good, f, Fl.Way.run{}, vs, fs, zs, wn, on))}
    case Some{Gb.Hoist{+f0, +g, +bs}}:
      Inl{jump.some(st, ps, h, all, t, good, wn, f, as, e, fs, Fl.State.step(N(st, ps), Fl.State{Gb.Hoist.jump(Some{Gb.Hoist{f0, g, bs}}, f, as), e, zs}), f0, g, bs, q, where.some(ps, h, all, t, f, Gb.Hoist{f0, g, bs}, q, w))}

# The step of each code
# ---------------------

def ret.step(+st: Bls(), +ps: Pts(), +good: Eb.Good(st, ps), +a: Fl.Atom, +e: Fl.Val, fs: Frs(), zs: Frs(), +wn: Nat, on: S.On(st, ps, wn, fs, zs)) -> S.Rel(st, ps, wn, Fl.State.step(O(st, ps), Fl.State{Fl.Code.ret{a}, e, fs}), Fl.State.step(N(st, ps), Fl.State{Fl.Code.ret{a}, e, zs})):
  match fs zs on:
    case Nil{} Nil{} +k:
      S.fine(Fl.Ret.is_fine(e, a, Nil{}), st, ps, wn, Fl.State{Fl.Code.ret{a}, e, Nil{}}, Fl.State{Fl.Code.ret{a}, e, Nil{}}, S.with(Fl.Atom.val(e, a), st, ps, wn, v => Fl.Step.ret(O(st, ps), v, Nil{}), v => Fl.Step.ret(N(st, ps), v, Nil{}), +v => A.ret(st, ps, good, v, Nil{}, Nil{}, wn, k)))
    case Con{+x, +fr} Con{+y, +gr} +k:
      S.fine(Fl.Ret.is_fine(e, a, Con{x, fr}), st, ps, wn, Fl.State{Fl.Code.ret{a}, e, Con{x, fr}}, Fl.State{Fl.Code.ret{a}, e, Con{y, gr}}, S.with(Fl.Atom.val(e, a), st, ps, wn, v => Fl.Step.ret(O(st, ps), v, Con{x, fr}), v => Fl.Step.ret(N(st, ps), v, Con{y, gr}), +v => A.ret(st, ps, good, v, Con{x, fr}, Con{y, gr}, wn, k)))
    case Nil{} Con{+y, +gr} Tuple{k, _}:
      Empty.absurd(S.Rel(st, ps, wn, Fl.State.step(O(st, ps), Fl.State{Fl.Code.ret{a}, e, Nil{}}), Fl.State.step(N(st, ps), Fl.State{Fl.Code.ret{a}, e, Con{y, gr}})), k)
    case Con{+x, +fr} Nil{} Tuple{k, _}:
      Empty.absurd(S.Rel(st, ps, wn, Fl.State.step(O(st, ps), Fl.State{Fl.Code.ret{a}, e, Con{x, fr}}), Fl.State.step(N(st, ps), Fl.State{Fl.Code.ret{a}, e, Nil{}})), k)

def step(c: Fl.Code, +st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), +good: Eb.Good(st, ps), +e: Fl.Val, +fs: Frs(), +zs: Frs(), +wn: Nat, +on: S.On(st, ps, wn, fs, zs), +w: Eb.Where(ps, h, all, t), +o: Tr(H.Code.is_framed(c, h, all))) -> Adv(st, ps, wn, Fl.State{c, e, fs}, Fl.State{C(c, t), e, zs}):
  match c:
    case Fl.Code.op{+oo, +d}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.op{oo, d}, e, fs}), st, ps, wn, Fl.State{Fl.Code.op{oo, d}, e, fs}, Fl.State{Fl.Code.op{oo, C(d, t)}, e, zs}, S.with(Fl.Op.run(oo, e), st, ps, wn, v => Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, v => Fl.Step.next{Fl.State{C(d, t), Fl.Val.snoc(e, v), zs}}, +v => S.go(st, ps, h, all, t, d, Fl.Val.snoc(e, v), fs, zs, wn, on, (w, o))))}
    case Fl.Code.open{+a, +d}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.open{a, d}, e, fs}), st, ps, wn, Fl.State{Fl.Code.open{a, d}, e, fs}, Fl.State{Fl.Code.open{a, C(d, t)}, e, zs}, S.with(Fl.Atom.val(e, a), st, ps, wn, v => Fl.Step.open(v, d, e, fs), v => Fl.Step.open(v, C(d, t), e, zs), +v => S.open(st, ps, h, all, t, v, d, e, fs, zs, wn, on, (w, o))))}
    case Fl.Code.split{+q, +a, +d}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.split{q, a, d}, e, fs}), st, ps, wn, Fl.State{Fl.Code.split{q, a, d}, e, fs}, Fl.State{Fl.Code.split{q, a, C(d, t)}, e, zs}, S.with(Fl.Atom.val(e, a), st, ps, wn, v => Fl.Step.split(q, Fl.Val.two(v), d, e, fs), v => Fl.Step.split(q, Fl.Val.two(v), C(d, t), e, zs), +v => S.split(st, ps, h, all, t, Fl.Val.two(v), q, d, e, fs, zs, wn, on, (w, o))))}
    case Fl.Code.unpair{+a, +d}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.unpair{a, d}, e, fs}), st, ps, wn, Fl.State{Fl.Code.unpair{a, d}, e, fs}, Fl.State{Fl.Code.unpair{a, C(d, t)}, e, zs}, S.with(Fl.Atom.val(e, a), st, ps, wn, v => Fl.Step.unpair(Fl.Val.two(v), d, e, fs), v => Fl.Step.unpair(Fl.Val.two(v), C(d, t), e, zs), +v => S.unpair(st, ps, h, all, t, Fl.Val.two(v), d, e, fs, zs, wn, on, (w, o))))}
    case Fl.Code.pair{+q, +a, +d}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.pair{q, a, d}, e, fs}), st, ps, wn, Fl.State{Fl.Code.pair{q, a, d}, e, fs}, Fl.State{Fl.Code.pair{q, a, C(d, t)}, e, zs}, S.with(Fl.Atom.val(e, a), st, ps, wn, v => Fl.Step.split(q, Fl.Val.pair(v), d, e, fs), v => Fl.Step.split(q, Fl.Val.pair(v), C(d, t), e, zs), +v => S.split(st, ps, h, all, t, Fl.Val.pair(v), q, d, e, fs, zs, wn, on, (w, o))))}
    case Fl.Code.data{+a, +d}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.data{a, d}, e, fs}), st, ps, wn, Fl.State{Fl.Code.data{a, d}, e, fs}, Fl.State{Fl.Code.data{a, C(d, t)}, e, zs}, S.with(Fl.Atom.val(e, a), st, ps, wn, v => Fl.Step.if(Fl.Val.is_data(v), Fl.State{d, e, fs}), v => Fl.Step.if(Fl.Val.is_data(v), Fl.State{C(d, t), e, zs}), +v => S.ifs(st, ps, h, all, t, Fl.Val.is_data(v), d, e, fs, zs, wn, on, (w, o))))}
    case Fl.Code.rfl{+a, +d}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.rfl{a, d}, e, fs}), st, ps, wn, Fl.State{Fl.Code.rfl{a, d}, e, fs}, Fl.State{Fl.Code.rfl{a, C(d, t)}, e, zs}, S.with(Fl.Atom.val(e, a), st, ps, wn, v => Fl.Step.rfl(v, Fl.State{d, e, fs}), v => Fl.Step.rfl(v, Fl.State{C(d, t), e, zs}), +v => S.rfl(st, ps, h, all, t, v, d, e, fs, zs, wn, on, (w, o))))}
    case Fl.Code.norm{+a, +d}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.norm{a, d}, e, fs}), st, ps, wn, Fl.State{Fl.Code.norm{a, d}, e, fs}, Fl.State{Fl.Code.norm{a, C(d, t)}, e, zs}, S.with(Fl.Atom.val(e, a), st, ps, wn, v => Fl.Step.bind(Fl.Val.norm(v), d, e, fs), v => Fl.Step.bind(Fl.Val.norm(v), C(d, t), e, zs), +v => S.bind(st, ps, h, all, t, Fl.Val.norm(v), d, e, fs, zs, wn, on, (w, o))))}
    case Fl.Code.mat{+a, +k, +y, +m}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.mat{a, k, y, m}, e, fs}), st, ps, wn, Fl.State{Fl.Code.mat{a, k, y, m}, e, fs}, Fl.State{Fl.Code.mat{a, k, C(y, t), C(m, t)}, e, zs}, S.with(Fl.Atom.val(e, a), st, ps, wn, v => Fl.Step.mat(v, k, y, m, e, fs), v => Fl.Step.mat(v, k, C(y, t), C(m, t), e, zs), +v => S.mat(st, ps, h, all, t, v, k, y, m, e, fs, zs, wn, on, (w, K.and.l(H.Code.is_framed(y, h, all), H.Code.is_framed(m, h, all), o)), (w, K.and.r(H.Code.is_framed(y, h, all), H.Code.is_framed(m, h, all), o)))))}
    case Fl.Code.more{+a, +y, +m}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.more{a, y, m}, e, fs}), st, ps, wn, Fl.State{Fl.Code.more{a, y, m}, e, fs}, Fl.State{Fl.Code.more{a, C(y, t), C(m, t)}, e, zs}, S.with(Fl.Atom.val(e, a), st, ps, wn, v => Fl.Step.more(v, y, m, e, fs), v => Fl.Step.more(v, C(y, t), C(m, t), e, zs), +v => S.more(st, ps, h, all, t, v, y, m, e, fs, zs, wn, on, (w, K.and.l(H.Code.is_framed(y, h, all), H.Code.is_framed(m, h, all), o)), (w, K.and.r(H.Code.is_framed(y, h, all), H.Code.is_framed(m, h, all), o)))))}
    case Fl.Code.arm{+a, +k, +n, +y, +r, +m}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.arm{a, k, n, y, r, m}, e, fs}), st, ps, wn, Fl.State{Fl.Code.arm{a, k, n, y, r, m}, e, fs}, Fl.State{Fl.Code.arm{a, k, n, C(y, t), C(r, t), C(m, t)}, e, zs}, S.with(Fl.Atom.val(e, a), st, ps, wn, v => Fl.Step.arm(v, k, n, y, r, m, e, fs), v => Fl.Step.arm(v, k, n, C(y, t), C(r, t), C(m, t), e, zs), +v => S.arm(st, ps, h, all, t, v, k, n, y, r, m, e, fs, zs, wn, on, (w, K.and.l(H.Code.is_framed(y, h, all), Bool.and(H.Code.is_framed(r, h, all), H.Code.is_framed(m, h, all)), o)), (w, K.and.l(H.Code.is_framed(r, h, all), H.Code.is_framed(m, h, all), K.and.r(H.Code.is_framed(y, h, all), Bool.and(H.Code.is_framed(r, h, all), H.Code.is_framed(m, h, all)), o))), (w, K.and.r(H.Code.is_framed(r, h, all), H.Code.is_framed(m, h, all), K.and.r(H.Code.is_framed(y, h, all), Bool.and(H.Code.is_framed(r, h, all), H.Code.is_framed(m, h, all)), o))))))}
    case Fl.Code.num{+ty, +a, +y, +m}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.num{ty, a, y, m}, e, fs}), st, ps, wn, Fl.State{Fl.Code.num{ty, a, y, m}, e, fs}, Fl.State{Fl.Code.num{ty, a, C(y, t), C(m, t)}, e, zs}, S.with(Fl.Atom.val(e, a), st, ps, wn, v => Fl.Step.pick(Fl.Val.is_num(ty, v), y, m, e, fs), v => Fl.Step.pick(Fl.Val.is_num(ty, v), C(y, t), C(m, t), e, zs), +v => S.pick(st, ps, h, all, t, Fl.Val.is_num(ty, v), y, m, e, fs, zs, wn, on, (w, K.and.l(H.Code.is_framed(y, h, all), H.Code.is_framed(m, h, all), o)), (w, K.and.r(H.Code.is_framed(y, h, all), H.Code.is_framed(m, h, all), o)))))}
    case Fl.Code.test{+r, +a, +b, +y, +m}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.test{r, a, b, y, m}, e, fs}), st, ps, wn, Fl.State{Fl.Code.test{r, a, b, y, m}, e, fs}, Fl.State{Fl.Code.test{r, a, b, C(y, t), C(m, t)}, e, zs}, S.with2(Fl.Atom.val(e, a), Fl.Atom.val(e, b), st, ps, wn, v => z => Fl.Step.test(Fl.Rel.run(r, v, z), y, m, e, fs), v => z => Fl.Step.test(Fl.Rel.run(r, v, z), C(y, t), C(m, t), e, zs), +v => +z => S.test(st, ps, h, all, t, Fl.Rel.run(r, v, z), y, m, e, fs, zs, wn, on, (w, K.and.l(H.Code.is_framed(y, h, all), H.Code.is_framed(m, h, all), o)), (w, K.and.r(H.Code.is_framed(y, h, all), H.Code.is_framed(m, h, all), o)))))}
    case Fl.Code.len{+a, +y, +m}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.len{a, y, m}, e, fs}), st, ps, wn, Fl.State{Fl.Code.len{a, y, m}, e, fs}, Fl.State{Fl.Code.len{a, C(y, t), C(m, t)}, e, zs}, S.with(Fl.Atom.val(e, a), st, ps, wn, v => Fl.Step.found(Fl.Val.size(v), y, m, e, fs), v => Fl.Step.found(Fl.Val.size(v), C(y, t), C(m, t), e, zs), +v => S.found(st, ps, h, all, t, Fl.Val.size(v), y, m, e, fs, zs, wn, on, (w, K.and.l(H.Code.is_framed(y, h, all), H.Code.is_framed(m, h, all), o)), (w, K.and.r(H.Code.is_framed(y, h, all), H.Code.is_framed(m, h, all), o)))))}
    case Fl.Code.at{+a, +n, +i, +y, +m}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.at{a, n, i, y, m}, e, fs}), st, ps, wn, Fl.State{Fl.Code.at{a, n, i, y, m}, e, fs}, Fl.State{Fl.Code.at{a, n, i, C(y, t), C(m, t)}, e, zs}, S.with(Fl.Atom.val(e, a), st, ps, wn, v => Fl.Step.with2(Fl.Atom.val(e, n), Fl.Atom.val(e, i), i1 => i2 => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(n), v, i1, i2, n0 => i0 => Fl.Val.look(v, n0, i0)), y, m, e, fs)), v => Fl.Step.with2(Fl.Atom.val(e, n), Fl.Atom.val(e, i), i1 => i2 => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(n), v, i1, i2, n0 => i0 => Fl.Val.look(v, n0, i0)), C(y, t), C(m, t), e, zs)), +v => S.with2(Fl.Atom.val(e, n), Fl.Atom.val(e, i), st, ps, wn, i1 => i2 => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(n), v, i1, i2, n0 => i0 => Fl.Val.look(v, n0, i0)), y, m, e, fs), i1 => i2 => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(n), v, i1, i2, n0 => i0 => Fl.Val.look(v, n0, i0)), C(y, t), C(m, t), e, zs), +i1 => +i2 => S.array(st, ps, h, all, t, Fl.Val.index(Fl.Atom.is_nil(n), v, i1, i2, n0 => i0 => Fl.Val.look(v, n0, i0)), y, m, e, fs, zs, wn, on, (w, K.and.l(H.Code.is_framed(y, h, all), H.Code.is_framed(m, h, all), o)), (w, K.and.r(H.Code.is_framed(y, h, all), H.Code.is_framed(m, h, all), o))))))}
    case Fl.Code.put{+a, +n, +i, +b, +y, +m}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.put{a, n, i, b, y, m}, e, fs}), st, ps, wn, Fl.State{Fl.Code.put{a, n, i, b, y, m}, e, fs}, Fl.State{Fl.Code.put{a, n, i, b, C(y, t), C(m, t)}, e, zs}, S.with2(Fl.Atom.val(e, a), Fl.Atom.val(e, b), st, ps, wn, v => z => Fl.Step.with2(Fl.Atom.val(e, n), Fl.Atom.val(e, i), i1 => i2 => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(n), v, i1, i2, n0 => i0 => Fl.Val.write(v, n0, i0, z)), y, m, e, fs)), v => z => Fl.Step.with2(Fl.Atom.val(e, n), Fl.Atom.val(e, i), i1 => i2 => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(n), v, i1, i2, n0 => i0 => Fl.Val.write(v, n0, i0, z)), C(y, t), C(m, t), e, zs)), +v => +z => S.with2(Fl.Atom.val(e, n), Fl.Atom.val(e, i), st, ps, wn, i1 => i2 => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(n), v, i1, i2, n0 => i0 => Fl.Val.write(v, n0, i0, z)), y, m, e, fs), i1 => i2 => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(n), v, i1, i2, n0 => i0 => Fl.Val.write(v, n0, i0, z)), C(y, t), C(m, t), e, zs), +i1 => +i2 => S.array(st, ps, h, all, t, Fl.Val.index(Fl.Atom.is_nil(n), v, i1, i2, n0 => i0 => Fl.Val.write(v, n0, i0, z)), y, m, e, fs, zs, wn, on, (w, K.and.l(H.Code.is_framed(y, h, all), H.Code.is_framed(m, h, all), o)), (w, K.and.r(H.Code.is_framed(y, h, all), H.Code.is_framed(m, h, all), o))))))}
    case Fl.Code.eval{+a}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.eval{a}, e, fs}), st, ps, wn, Fl.State{Fl.Code.eval{a}, e, fs}, Fl.State{Fl.Code.eval{a}, e, zs}, S.with(Fl.Atom.val(e, a), st, ps, wn, v => Fl.Step.eval(O(st, ps), v, fs), v => Fl.Step.eval(N(st, ps), v, zs), +v => A.eval.if(Fl.Val.is_data(v), st, ps, good, v, fs, zs, wn, on)))}
    case Fl.Code.app{+q, +a, +b}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.app{q, a, b}, e, fs}), st, ps, wn, Fl.State{Fl.Code.app{q, a, b}, e, fs}, Fl.State{Fl.Code.app{q, a, b}, e, zs}, S.with2(Fl.Atom.val(e, a), Fl.Atom.val(e, b), st, ps, wn, v => z => Fl.Step.app(O(st, ps), q, v, z, fs), v => z => Fl.Step.app(N(st, ps), q, v, z, zs), +v => +z => A.app(v, st, ps, good, q, z, fs, zs, wn, on)))}
    case Fl.Code.apply{+q, +a, +b}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.apply{q, a, b}, e, fs}), st, ps, wn, Fl.State{Fl.Code.apply{q, a, b}, e, fs}, Fl.State{Fl.Code.apply{q, a, b}, e, zs}, S.with2(Fl.Atom.val(e, a), Fl.Atom.val(e, b), st, ps, wn, v => z => Fl.Step.apply(O(st, ps), q, v, z, fs), v => z => Fl.Step.apply(N(st, ps), q, v, z, zs), +v => +z => A.apply(z, st, ps, good, q, v, fs, zs, wn, on)))}
    case Fl.Code.min{+a, +b}:
      Inl{S.fine(Fl.State.is_fine(Fl.State{Fl.Code.min{a, b}, e, fs}), st, ps, wn, Fl.State{Fl.Code.min{a, b}, e, fs}, Fl.State{Fl.Code.min{a, b}, e, zs}, S.with2(Fl.Atom.val(e, a), Fl.Atom.val(e, b), st, ps, wn, v => z => Fl.Step.min(v, z, O(st, ps), fs), v => z => Fl.Step.min(v, z, N(st, ps), zs), +v => +z => A.min(v, z, st, ps, good, fs, zs, wn, on)))}
    case Fl.Code.ret{+a}:
      Inl{ret.step(st, ps, good, a, e, fs, zs, wn, on)}
    case Fl.Code.stuck{}:
      Inl{Unit{}}
    case Fl.Code.push{+f, +as, +d}:
      push.if(E.Get(t, f), st, ps, h, all, t, good, f, as, d, e, fs, zs, wn, on, w, o, {==})
    case Fl.Code.jump{+f, +as}:
      jump.if(E.Get(t, f), st, ps, h, all, t, good, f, as, e, fs, zs, wn, on, w, {==})
