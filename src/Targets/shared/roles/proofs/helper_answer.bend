# What a helper gives for a call of a run
# =======================================
#
# t: an offer of a place of the run. g: the cut of its frame. The helper runs g with the values of t, and it comes to its hook with v (Helper.at of never.bend).
# FACT answer: then t has its call b, and b gives v in the source program, for all frames with which b is not wrong.
#
# The helper has the blocks that Select compiled; helper_ends.bend goes from them to the source program.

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

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def MB() -> Data:
  Maybe<&2, Nc.Beside>

def Cuts() -> Data:
  List<&2, Cu.Cut>

# The cuts of a helper
# --------------------

# f has the code c with n values, and r is its cut
def Site(+bs: M.Bs(), +f: Nt.Fn, +n: Nat, +c: Fl.Code, +r: Fl.Code) -> Data:
  K.P2({Fl.Block.find(bs, f) == Some{Fl.Block{f, Fl.Way.frame{}, n, c}} : Maybe<&2, Fl.Block>}, {Cu.Code.cut(c, n, [0n], Cu.End.call{}) == Some{r} : Maybe<&2, Fl.Code>})

def Block.is(b: Fl.Block, +n: Nat, +r: Fl.Code) -> Data:
  match b:
    case Fl.Block{_, +w, +m, +d}:
      K.P2({w == Fl.Way.fun{False{}} : Fl.Way}, K.P2({m == n : Nat}, {d == r : Fl.Code}))

# where the cut x comes from
def From(+bs: M.Bs(), x: Cu.Cut) -> Data:
  match x:
    case Cu.Cut{+f, +n, _, +b}:
      A.Ex(Fl.Code, c => A.Ex(Fl.Code, r => K.P2(Site(bs, f, n, c, r), Block.is(b, n, r))))

def Maybe.from(z: Maybe<&2, Cu.Cut>, +bs: M.Bs()) -> Data:
  match z:
    case Some{x}:
      From(bs, x)
    case None{}:
      Unit

def when.from(z: Maybe<&2, Fl.Code>, +bs: M.Bs(), +f: Nt.Fn, +n: Nat, +c: Fl.Code, +g: Nt.Fn, +h: {Fl.Block.find(bs, f) == Some{Fl.Block{f, Fl.Way.frame{}, n, c}} : Maybe<&2, Fl.Block>}, +q: {Cu.Code.cut(c, n, [0n], Cu.End.call{}) == z : Maybe<&2, Fl.Code>}) ->
  Maybe.from(Cu.Cut.when(z, f, n, c, g, Cu.End.call{}), bs):
  match z:
    case Some{+r}:
      (c, (r, ((h, q), ({==}, ({==}, {==})))))
    case None{}:
      Unit{}

def of.from(few: Bool, +bs: M.Bs(), +f: Nt.Fn, +n: Nat, +c: Fl.Code, +g: Nt.Fn, +h: {Fl.Block.find(bs, f) == Some{Fl.Block{f, Fl.Way.frame{}, n, c}} : Maybe<&2, Fl.Block>}) -> Maybe.from(Cu.Cut.of(few, f, n, c, g, Cu.End.call{}), bs):
  match few:
    case True{}:
      when.from(Cu.Code.cut(c, n, [0n], Cu.End.call{}), bs, f, n, c, g, h, {==})
    case False{}:
      Unit{}

def block.from(b: Fl.Block, +bs: M.Bs(), +g: Nt.Fn, h: Hf.Found(bs, b)) -> Maybe.from(Cu.Block.cut(b, g, Cu.End.call{}), bs):
  match b h:
    case Fl.Block{+f, Fl.Way.frame{}, +n, +c} +h:
      of.from(Nat.is_le(n, 31n), bs, f, n, c, g, h)
    case Fl.Block{_, Fl.Way.run{}, _, _} _:
      Unit{}
    case Fl.Block{_, Fl.Way.fun{_}, _, _} _:
      Unit{}
    case Fl.Block{_, Fl.Way.exp{}, _, _} _:
      Unit{}

def add.from(z: Maybe<&2, Cu.Cut>, +bs: M.Bs(), +x: Cu.Cut, +u: Nat, more: Nat -> Cuts(), a: Maybe.from(z, bs), h: Cr.Is.in(Cu.Cuts.add(z, u, more), x), ih: @+v: Nat -> Cr.Is.in(more(v), x) -> From(bs, x)) -> From(bs, x):
  match z h:
    case None{} h:
      ih(u)(h)
    case Some{+y} Inl{e}:
      %e : From(bs, _)
      a
    case Some{+y} Inr{h}:
      ih(1n+u)(h)

def blocks.from(cs: List<&2, Fl.Block>, +bs: M.Bs(), +u: Nat, +x: Cu.Cut, f: Hf.Founds(cs, bs), h: Cr.Is.in(Cu.Blocks.cuts(cs, u, Cu.End.call{}), x)) -> From(bs, x):
  match cs f:
    case Nil{} _:
      Empty.absurd(From(bs, x), h)
    case Con{+b, +rest} Tuple{a, +g}:
      add.from(Cu.Block.cut(b, Nt.Home.fn(Cu.Home.cuts(), u), Cu.End.call{}), bs, x, u, v => Cu.Blocks.cuts(rest, v, Cu.End.call{}), block.from(b, bs, Nt.Home.fn(Cu.Home.cuts(), u), a), h, +v => i => blocks.from(rest, bs, v, x, g, i))

def parts.from(ps: List<&2, Fs.Part>, +bs: M.Bs(), +u: Nat, +x: Cu.Cut, f: Cr.Parts.found(ps, bs), h: Cr.Is.in(Cu.Parts.cuts(ps, u, Cu.End.call{}), x)) -> From(bs, x):
  match ps f:
    case Nil{} _:
      Empty.absurd(From(bs, x), h)
    case Con{Fs.Part{+g, +cs}, +rest} Tuple{+a, +b}:
      +ds = {Cu.Blocks.cuts(cs, u, Cu.End.call{}) : Cuts()}
      +w = Nat.add(List.length(&2, Cu.Cut, ds), u)
      Cr.alt(Cr.Is.in(ds, x), Cr.Is.in(Cu.Parts.cuts(rest, w, Cu.End.call{}), x), From(bs, x), Cr.in.app(ds, Cu.Parts.cuts(rest, w, Cu.End.call{}), x, h), i => blocks.from(cs, bs, u, x, a, i), i => parts.from(rest, bs, w, x, b, i))

def from(+st: M.Bs(), +ps: List<&2, Fs.Part>, +ok: T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +x: Cu.Cut, h: Cr.Is.in(Cu.Parts.cuts(ps, 0n, Cu.End.call{}), x)) -> From(Js.Raw(Fs.Prog{st, ps}), x):
  parts.from(ps, Js.Raw(Fs.Prog{st, ps}), 0n, x, Cr.parts.found(ps, Nil{}, st, ok), h)

# the block of a cut of the list
def Cut.block(x: Cu.Cut) -> Fl.Block:
  match x:
    case Cu.Cut{_, _, _, b}:
      b

def founds.in(cs: Cuts(), +B: M.Bs(), +x: Cu.Cut, f: Hf.Founds(Cu.Cuts.blocks(cs), B), h: Cr.Is.in(cs, x)) -> Hf.Found(B, Cut.block(x)):
  match cs f h:
    case Nil{} _ h:
      Empty.absurd(Hf.Found(B, Cut.block(x)), h)
    case Con{Cu.Cut{_, _, _, _}, _} Tuple{a, _} Inl{e}:
      %e : Hf.Found(B, Cut.block(_))
      a
    case Con{Cu.Cut{_, _, _, _}, +rest} Tuple{_, b} Inr{i}:
      founds.in(rest, B, x, b, i)

# The start of a helper
# ---------------------

# the frame function f of the program bs has the code c, and the function g of the helper cs is its cut r
def Runs(+bs: M.Bs(), +cs: M.Bs(), +f: Nt.Fn, +g: Nt.Fn) -> Data:
  A.Ex(Nat, n => A.Ex(Fl.Code, c => A.Ex(Fl.Code, r => K.P2(Site(bs, f, n, c, r), {Fl.Block.find(cs, g) == Some{Fl.Block{g, Fl.Way.fun{False{}}, n, r}} : Maybe<&2, Fl.Block>}))))

def runs.of(x: Cu.Cut, +bs: M.Bs(), +cs: M.Bs(), +f: Nt.Fn, +g: Nt.Fn, +k: Nat, n: Cr.Names(x, f, g, k), h: From(bs, x), b: Hf.Found(cs, Cut.block(x))) -> Runs(bs, cs, f, g):
  match x n h:
    case Cu.Cut{+h1, +n1, +m1, Fl.Block{+u, +w, +l, +d}} Tuple{e1, Tuple{e2, _}} Tuple{+c, Tuple{+r, Tuple{s, Tuple{a1, Tuple{a2, a3}}}}}:
      %e1 : Runs(bs, cs, _, g)
      %e2 : Runs(bs, cs, h1, _)
      (n1, (c, (r, (s, (%a1 : {Fl.Block.find(cs, u) == Some{Fl.Block{u, _, n1, r}} : Maybe<&2, Fl.Block>}; (%a2 : {Fl.Block.find(cs, u) == Some{Fl.Block{u, w, _, r}} : Maybe<&2, Fl.Block>};
        (%a3 : {Fl.Block.find(cs, u) == Some{Fl.Block{u, w, l, _}} : Maybe<&2, Fl.Block>}; b)))))))

def runs.in(+st: M.Bs(), +ps: List<&2, Fs.Part>, +ok: T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +cs: M.Bs(), +f: Nt.Fn, +g: Nt.Fn, +k: Nat, a: Hf.Founds(Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, Cu.End.call{})), cs),
  h: A.Ex(Cu.Cut, x => K.P2(Cr.Is.in(Cu.Parts.cuts(ps, 0n, Cu.End.call{}), x), Cr.Names(x, f, g, k)))) -> Runs(Js.Raw(Fs.Prog{st, ps}), cs, f, g):
  (+x, h1) = h
  (+i, n) = h1
  runs.of(x, Js.Raw(Fs.Prog{st, ps}), cs, f, g, k, n, from(st, ps, ok, x, i), founds.in(Cu.Parts.cuts(ps, 0n, Cu.End.call{}), cs, x, a, i))

# nothing, in the place of the value that the frame waits for
def Nothing() -> Fl.Val:
  Fl.Val.nullary(Pg.Program.name.nil())

def Start(+cs: M.Bs(), +g: Nt.Fn, +us: Fl.Val) -> Fl.Step:
  Fl.Step.app(cs, False{}, Fl.Val.fun{g, us}, Nothing(), [V.Hook()])

def Hooks(+cs: M.Bs(), +s: Fl.Step, +v: Fl.Val) -> Data:
  Vj.Ended(cs, s, V.At(Fl.Code.stuck{}, Fl.Val.nil{}, v))

def start.not(-G: Type, +cs: M.Bs(), +v: Fl.Val, h: Hooks(cs, Fl.Step.wrong{}, v)) -> G:
  (+n, e) = h
  V.wrong.not(G, Fl.Code.stuck{}, Fl.Val.nil{}, v, Equal.trans(Fl.Step, Fl.Step.wrong{}, Fl.State.run(n, cs, Fl.Step.wrong{}), V.At(Fl.Code.stuck{}, Fl.Val.nil{}, v), Equal.sym(Fl.Step, Fl.State.run(n, cs, Fl.Step.wrong{}), Fl.Step.wrong{}, Wa.run.wrong(n, cs)), e))

def start.if(ok: Bool, +cs: M.Bs(), +r: Fl.Code, +us: Fl.Val, +v: Fl.Val, h: Hooks(cs, Fl.Step.start(ok, r, Fl.Val.con{Nothing(), us}, [V.Hook()]), v)) -> Hooks(cs, H.Hooked(r, us, Nothing()), v):
  match ok:
    case True{}:
      h
    case False{}:
      start.not(Hooks(cs, H.Hooked(r, us, Nothing()), v), cs, v, h)

def start.is(+cs: M.Bs(), +g: Nt.Fn, +us: Fl.Val, +n: Nat, +r: Fl.Code, +v: Fl.Val, d: {Fl.Block.find(cs, g) == Some{Fl.Block{g, Fl.Way.fun{False{}}, n, r}} : Maybe<&2, Fl.Block>}, h: Hooks(cs, Start(cs, g, us), v)) -> Hooks(cs, H.Hooked(r, us, Nothing()), v):
  start.if(Nat.is_eq(n, 1n+Fl.Val.length(us)), cs, r, us, v, (%d : Hooks(cs, Fl.Step.app.enter(_, False{}, Fl.Val.con{Nothing(), us}, [V.Hook()]), v); h))

# from the start of the helper to the start of the call b
def to.call(+cs: M.Bs(), +r: Fl.Code, +us: Fl.Val, +v: Fl.Val, +c: Fl.Code, +e: Fl.Val, f: Vj.Ended(cs, H.Hooked(r, us, Nothing()), He.At(c, e, V.Hook())), h: Hooks(cs, H.Hooked(r, us, Nothing()), v)) -> Hooks(cs, He.At(c, e, V.Hook()), v):
  (+i, w) = f
  (+n, g) = h
  H.rest.if(Nat.is_le(i, n), i, n, cs, H.Hooked(r, us, Nothing()), c, e, V.Hook(), Nil{}, Fl.Code.stuck{}, Fl.Val.nil{}, v, V.hook.stops(cs), {==}, w, g)

# The offer
# ---------

# a list before the values v
def Put(xs: List<&2, Fl.Val>, +v: Fl.Val) -> Fl.Val:
  match xs:
    case Nil{}:
      v
    case Con{x, rest}:
      Fl.Val.con{x, Put(rest, v)}

def len(xs: List<&2, Fl.Val>) -> Nat:
  List.length(&2, Fl.Val, xs)

def put.at(xs: List<&2, Fl.Val>, +y: Fl.Val, +z: Fl.Val) -> {Fl.Val.at(Put(xs, Fl.Val.con{y, z}), len(xs)) == Some{y} : Maybe<&2, Fl.Val>}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      put.at(rest, y, z)

def put.next(xs: List<&2, Fl.Val>, +y: Fl.Val, +z: Fl.Val) -> {Put(List.append(&2, Fl.Val, xs, [y]), z) == Put(xs, Fl.Val.con{y, z}) : Fl.Val}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(Fl.Val, Fl.Val, k => Fl.Val.con{x, k}, Put(List.append(&2, Fl.Val, rest, [y]), z), Put(rest, Fl.Val.con{y, z}), put.next(rest, y, z))

def put.len(xs: List<&2, Fl.Val>, +y: Fl.Val) -> {len(List.append(&2, Fl.Val, xs, [y])) == 1n+len(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, k => 1n+k, len(List.append(&2, Fl.Val, rest, [y])), 1n+len(rest), put.len(rest, y))

def Terms(+hs: Nc.Holes(), +e: Fl.Val) -> Data:
  T(Nc.Holes.are_terms(hs, e))

# a level that does not go over has nothing, and this is a term
def hole.term(b: Bool, +x: Fl.Val, +xs: List<&2, Fl.Val>, +z: Fl.Val, +hs: Nc.Holes(), h: Terms(hs, Put(xs, Fl.Val.con{Bool.pick(Fl.Val, b, x, Fl.Val.opq{}), z}))) -> Terms(Nc.Holes.add(b, len(xs), hs), Put(xs, Fl.Val.con{Bool.pick(Fl.Val, b, x, Fl.Val.opq{}), z})):
  match b:
    case True{}:
      h
    case False{}:
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.at(Put(xs, Fl.Val.con{Fl.Val.opq{}, z}), len(xs)), Some{Fl.Val.opq{}}, put.at(xs, Fl.Val.opq{}, z)) :
        T(Fl.Val.is_term(Maybe.default(&2, Fl.Val, _, Fl.Val.opq{})) && Nc.Holes.are_terms(hs, Put(xs, Fl.Val.con{Fl.Val.opq{}, z})))
      h

def terms(vs: Fl.Val, +k: Nat, +bs: M.Bs(), +p: Pa.Place, +xs: List<&2, Fl.Val>) -> Terms(Pa.Offer.holes(k, bs, p, vs, len(xs)), Put(xs, Pa.Offer.values(k, bs, p, vs, len(xs)))):
  match vs:
    case Fl.Val.con{+x, +rest}:
      +i = len(xs)
      +y = {Bool.pick(Fl.Val, Pa.Place.needs(k, bs, p, i), x, Fl.Val.opq{}) : Fl.Val}
      hole.term(Pa.Place.needs(k, bs, p, i), x, xs, Pa.Offer.values(k, bs, p, rest, 1n+i), Pa.Offer.holes(k, bs, p, rest, 1n+i),
        (%put.next(xs, y, Pa.Offer.values(k, bs, p, rest, 1n+i)) : Terms(Pa.Offer.holes(k, bs, p, rest, 1n+i), _);
          (%put.len(xs, y) : Terms(Pa.Offer.holes(k, bs, p, rest, _), Put(List.append(&2, Fl.Val, xs, [y]), Pa.Offer.values(k, bs, p, rest, _))); terms(rest, k, bs, p, List.append(&2, Fl.Val, xs, [y])))))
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

# what is known of an offer: nothing stands in the place of the value that its frame waits for, and its holes have terms
def Good(t: Pa.Offer) -> Data:
  match t:
    case Pa.Offer{_, +us, +hs}:
      K.P2({Ro.Holes.are_in([0n], hs) == True{} : Bool}, Terms(hs, Fl.Val.con{Nothing(), us}))

def make.good(+k: Nat, +bs: M.Bs(), p: Pa.Place) -> Good(Pa.Offer.make(k, bs, p)):
  match p:
    case Pa.Place{Fl.Frame{+f, +vs}, +gs}:
      ({==}, terms(vs, k, bs, Pa.Place{Fl.Frame{f, vs}, gs}, [Nothing()]))

def if.good(m: MB(), +k: Nat, +bs: M.Bs(), +p: Pa.Place, +t: Pa.Offer, h: {Pa.Offer.if(m, Pa.Offer.make(k, bs, p)) == Some{t} : Maybe<&2, Pa.Offer>}) -> Good(t):
  match m:
    case Some{_}:
      %K.some.inj(Pa.Offer, Pa.Offer.make(k, bs, p), t, h) : Good(_)
      make.good(k, bs, p)
    case None{}:
      K.none.some(Pa.Offer, Good(t), t, h)

def Called(+k: Nat, +bs: M.Bs(), +t: Pa.Offer) -> Data:
  A.Ex(Nc.Beside, b => {Pa.Offer.beside(k, bs, t) == Some{b} : MB()})

def called.at(+k: Nat, +bs: M.Bs(), +b0: Nc.Beside, +f: Nt.Fn, +gs: Nc.Holes(), +vs: Fl.Val, +t: Pa.Offer,
  h: Sigma<Nc.Beside, r => {Pa.Offer.beside(k, bs, t) == Some{r} : MB()} & Pa.Offer.is_like(b0, r) & Nc.Beside.is_one(bs, r) & (@+ws: Fl.Val -> @+x: Fl.Val -> Nc.Alike(gs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{x, ws}) ->
    Either<Nc.Frame.is_wrong(bs, gs, Fl.Frame{f, ws}, x), Nc.Beside.comes(1n+k, bs, Pa.Offer.gaps(t), r, Fl.Frame{f, ws}, x)>)>) -> Called(k, bs, t):
  (+r, h1) = h
  (e, _) = h1
  (r, e)

def called.of(+k: Nat, +bs: M.Bs(), +path: Pa.Path, +i: Tg.Bytes(), +rs: List<&2, Tg.Bytes()>, +f: Nt.Fn, +vs: Fl.Val, +gs: Nc.Holes(), +t: Pa.Offer, +pl: {Pa.Path.fork(bs, path, i, rs) == Some{Pa.Place{Fl.Frame{f, vs}, gs}} : Maybe<&2, Pa.Place>},
  +of: {Pa.Place.offer(k, bs, Pa.Place{Fl.Frame{f, vs}, gs}) == Some{t} : Maybe<&2, Pa.Offer>}, b: Hs.Has.one(Pa.Place.beside(k, bs, Pa.Place{Fl.Frame{f, vs}, gs}))) -> Called(k, bs, t):
  (+b0, fo) = b
  called.at(k, bs, b0, f, gs, vs, t, Pa.an_offer_is_enough(bs, path, i, rs, k, f, vs, gs, b0, t, pl, fo, of))

def Real(+k: Nat, +bs: M.Bs(), +t: Pa.Offer) -> Data:
  K.P2(Good(t), Called(k, bs, t))

def real.at(m: Maybe<&2, Pa.Place>, +k: Nat, +bs: M.Bs(), +path: Pa.Path, +i: Tg.Bytes(), +rs: List<&2, Tg.Bytes()>, +t: Pa.Offer, +e: {Pa.Path.fork(bs, path, i, rs) == m : Maybe<&2, Pa.Place>}, +h: {Maybe.bind(&2, Pa.Place, Pa.Offer, m, x => Pa.Place.offer(k, bs, x)) == Some{t} : Maybe<&2, Pa.Offer>}) -> Real(k, bs, t):
  match m:
    case Some{Pa.Place{Fl.Frame{+f, +vs}, +gs}}:
      +p = {Pa.Place{Fl.Frame{f, vs}, gs} : Pa.Place}
      (if.good(Pa.Place.beside(k, bs, p), k, bs, p, t, h), called.of(k, bs, path, i, rs, f, vs, gs, t, e, h, Hs.found.of(Pa.Place.beside(k, bs, p), Pa.Offer.make(k, bs, p), t, Pa.Place.beside(k, bs, p), {==}, h)))
    case None{}:
      K.none.some(Pa.Offer, Real(k, bs, t), t, h)

# The call with nothing in the place of the value
# -----------------------------------------------

def Found(+k: Nat, +bs: M.Bs(), +f: Nt.Fn, +us: Fl.Val, +hs: Nc.Holes(), +b: Nc.Beside) -> Data:
  A.Ex(Nc.Beside, r => K.P2({Nc.Frame.beside(k, bs, hs, Fl.Frame{f, us}, Nothing()) == Some{r} : MB()}, Wa.Like(b, r)))

def found.comes(+k: Nat, +bs: M.Bs(), +f: Nt.Fn, +us: Fl.Val, +hs: Nc.Holes(), +b: Nc.Beside, h: Nc.Beside.comes(k, bs, hs, b, Fl.Frame{f, us}, Nothing())) -> Found(k, bs, f, us, hs, b):
  (+r, h1) = h
  (e, h2) = h1
  (l, _) = h2
  (r, (e, Hs.like.data(b, r, l)))

def found.not(-G: Type, +bs: M.Bs(), +hs: Nc.Holes(), +f: Nt.Fn, +us: Fl.Val, +t: Terms(hs, Fl.Val.con{Nothing(), us}), h: Nc.Frame.is_wrong(bs, hs, Fl.Frame{f, us}, Nothing())) -> G:
  (e, _) = h
  K.ft(G, Equal.trans(Bool, True{}, Nc.Holes.are_terms(hs, Fl.Val.con{Nothing(), us}), False{}, Equal.sym(Bool, Nc.Holes.are_terms(hs, Fl.Val.con{Nothing(), us}), True{}, t), e))

def found.or(+k: Nat, +bs: M.Bs(), +f: Nt.Fn, +us: Fl.Val, +hs: Nc.Holes(), +b: Nc.Beside, +t: Terms(hs, Fl.Val.con{Nothing(), us}), h: Cc.Ends(k, bs, hs, b, f, us, Nothing())) -> Found(k, bs, f, us, hs, b):
  match h:
    case Inl{w}:
      found.not(Found(k, bs, f, us, hs, b), bs, hs, f, us, t, w)
    case Inr{c}:
      found.comes(k, bs, f, us, hs, b, c)

def found.with(+k: Nat, +bs: M.Bs(), +f: Nt.Fn, +us: Fl.Val, +hs: Nc.Holes(), +b: Nc.Beside, +z: {Ro.Holes.are_in([0n], hs) == True{} : Bool}, +t: Terms(hs, Fl.Val.con{Nothing(), us}), +e: {Nc.Frame.beside(k, bs, hs, Fl.Frame{f, us}, Fl.Val.opq{}) == Some{b} : MB()}) -> Found(k, bs, f, us, hs, b):
  found.or(k, bs, f, us, hs, b, t, Cc.both(k, bs, hs, f, us, Fl.Val.opq{}, b, e, H.offer.free(k, bs, f, us, hs, Fl.Val.opq{}, b, e), us, Nothing(), Hs.hole.same(hs, Nothing(), us, K.and.l(Nc.Holes.has(hs, 0n), True{}, z))))

# Two calls that are alike
# ------------------------

def alike.sym(+hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, h: Nc.Alike(hs, e, u)) -> Nc.Alike(hs, u, e):
  (n, f) = h
  (Equal.sym(Nat, Fl.Val.length(e), Fl.Val.length(u), n), +i => x => Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.at(e, i), Fl.Val.at(u, i), f(i)(x)))

def same.sym(+hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +s: A.Same(hs, e, u)) -> A.Same(hs, u, e):
  A.same.of(hs, u, e, alike.sym(hs, e, u, A.alike.of(hs, e, u, s)))

# the end of the call r in the source program p, and in p with the hook that shows
def Shown(+bs: M.Bs(), +sh: M.Bs(), r: Nc.Beside, +v: Fl.Val) -> Data:
  match r:
    case Nc.Beside{+c, +e, _, _, _, _}:
      He.Ended(bs, sh, c, e, v)

def safe.like(+bs: M.Bs(), +c: Fl.Code, +e: Fl.Val, +u: Fl.Val, +hs: Nc.Holes(), +q: Ac.Sees(c, hs), +s: A.Same(hs, u, e), +g: Fl.Frame, +fs: Ac.Fs(), h: V.Safe(bs, c, e, g, fs)) -> V.Safe(bs, c, u, g, fs):
  +n => w => h(n)(Lf.call.wrong(n, bs, c, u, e, hs, g, fs, q, s, w))

def gives.like(+bs: M.Bs(), +c: Fl.Code, +e: Fl.Val, +u: Fl.Val, +hs: Nc.Holes(), +q: Ac.Sees(c, hs), +s: A.Same(hs, u, e), +y: Fl.Val, h: V.Gives(bs, c, u, y)) -> V.Gives(bs, c, e, y):
  +g => +fs => Cc.gives.back(bs, c, u, e, hs, y, g, fs, q, s, h(g)(fs))

def shown.gives(+bs: M.Bs(), +ha: V.Has.app(bs), +sh: Sh.Shows(M.More(bs, [Sh.Show()])), b: Nc.Beside, r: Nc.Beside, +q: Cc.Free(b), l: Wa.Like(b, r), +v: Fl.Val, h: Shown(bs, M.More(bs, [Sh.Show()]), r, v), +f: Fl.Frame, +fs: Ac.Fs(), s: Ro.Beside.is_safe(bs, b, f, fs)) -> Nc.Beside.gives(bs, b, v):
  match b r:
    case Nc.Beside{+c, +e, +hs, Fl.Frame{+g, +vs}, +gs, +js} Nc.Beside{+d, +u, +hs2, Fl.Frame{+g2, +ws}, +gs2, +js2}:
      (+cd, (_, (_, (_, (+a, _))))) = l
      gives.like(bs, c, e, u, hs, q, same.sym(hs, e, u, a), v, He.gives(bs, ha, sh, c, u, hs, q, v, (%Equal.sym(Fl.Code, c, d, cd) : He.Ended(bs, M.More(bs, [Sh.Show()]), _, u, v); h), f, fs, safe.like(bs, c, e, u, hs, q, same.sym(hs, e, u, a), f, fs, s)))

# The helper
# ----------

def Flow(~limits: Cfg.Limits, +st: M.Bs(), +ps: List<&2, Fs.Part>) -> M.Bs():
  Fs.Prog.blocks(Rf.Flow(~limits, Fs.Prog{st, ps}, Cu.End.call{}))

# the blocks that the helper has more than what Select compiled
def Own(+ps: List<&2, Fs.Part>) -> M.Bs():
  Fs.Parts.blocks(Ck.Own(Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, Cu.End.call{})), [Vh.Hook.block(Cu.End.call{})]))

def flow.is(~limits: Cfg.Limits, +st: M.Bs(), +ps: List<&2, Fs.Part>) -> {Flow(~limits, st, ps) == M.More(Js.New(~limits, Fs.Prog{st, ps}), Own(ps)) : M.Bs()}:
  Ck.raw.more(Sl.Home.blocks(~limits, st), Js.Parts.join(~limits, ps), Ck.Own(Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, Cu.End.call{})), [Vh.Hook.block(Cu.End.call{})]))

def hook.has(+cs: M.Bs(), h: Hf.Founds([Vh.Hook.block(Cu.End.call{})], cs)) -> V.Has.hook(cs):
  (a, _) = h
  a

# the helper comes to the call r, and from there to the hook with v
def shown.at(~limits: Cfg.Limits, +st: M.Bs(), +ps: List<&2, Fs.Part>, +ok: T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +ok2: T(Fs.Prog.is_ok(He.Shown(st, ps))), +hk: V.Has.hook(Flow(~limits, st, ps)), +c2: Fl.Code, +us: Fl.Val, +v: Fl.Val, r: Nc.Beside, +q: Cc.Free(r),
  f: F.Found(Flow(~limits, st, ps), c2, Fl.Val.con{Nothing(), us}, Cu.End.call{}, r, Nil{}, [V.Hook()]), h: Hooks(Flow(~limits, st, ps), H.Hooked(c2, us, Nothing()), v)) -> Shown(Js.Raw(Fs.Prog{st, ps}), Js.Raw(He.Shown(st, ps)), r, v):
  match r:
    case Nc.Beside{+c, +e, +hs, +g, +gs, +js}:
      (_, w) = f
      He.ended(~limits, st, ps, ok, ok2, Own(ps), (%flow.is(~limits, st, ps) : V.Has.hook(_); hk), c, e, hs, q, v, (%flow.is(~limits, st, ps) : Hooks(_, He.At(c, e, V.Hook()), v); to.call(Flow(~limits, st, ps), c2, us, v, c, e, w, h)))

# all of it as Data: the call b of the offer, the same call r with nothing in the place of the value, and its end
def Answers(+k: Nat, +bs: M.Bs(), +sh: M.Bs(), +t: Pa.Offer, +v: Fl.Val) -> Data:
  A.Ex(Nc.Beside, b => A.Ex(Nc.Beside, r => K.P2({Pa.Offer.beside(k, bs, t) == Some{b} : MB()}, K.P2(Wa.Like(b, r), Shown(bs, sh, r, v)))))

def answers.at(~limits: Cfg.Limits, +st: M.Bs(), +ps: List<&2, Fs.Part>, +ok: T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +ok2: T(Fs.Prog.is_ok(He.Shown(st, ps))), +hk: V.Has.hook(Flow(~limits, st, ps)), +k: Nat, +f: Nt.Fn, +us: Fl.Val, +hs: Nc.Holes(), +g: Nt.Fn, +v: Fl.Val, +b: Nc.Beside,
  +e: {Pa.Offer.beside(k, Js.Raw(Fs.Prog{st, ps}), Pa.Offer{f, us, hs}) == Some{b} : MB()}, +z: {Ro.Holes.are_in([0n], hs) == True{} : Bool}, u: Runs(Js.Raw(Fs.Prog{st, ps}), Flow(~limits, st, ps), f, g), a: Found(1n+k, Js.Raw(Fs.Prog{st, ps}), f, us, hs, b), h: Hooks(Flow(~limits, st, ps), Start(Flow(~limits, st, ps), g, us), v)) ->
  Answers(k, Js.Raw(Fs.Prog{st, ps}), Js.Raw(He.Shown(st, ps)), Pa.Offer{f, us, hs}, v):
  (+n, (+c, (+c2, ((+d, +x), +d2)))) = u
  (+r, (+p, l)) = a
  +bs = Js.Raw(Fs.Prog{st, ps})
  +cs = Flow(~limits, st, ps)
  (b, (r, (e, (l, shown.at(~limits, st, ps, ok, ok2, hk, c2, us, v, r, H.offer.free(1n+k, bs, f, us, hs, Nothing(), r, p), H.frame.found(1n+k, bs, cs, f, f, n, c, us, hs, Nothing(), c2, Cu.End.call{}, r, [V.Hook()], Hs.in.zero(hs, z), d, x, p), start.is(cs, g, us, n, c2, v, d2, h))))))

def answers.good(~limits: Cfg.Limits, +st: M.Bs(), +ps: List<&2, Fs.Part>, +ok: T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +ok2: T(Fs.Prog.is_ok(He.Shown(st, ps))), +k: Nat, t: Pa.Offer, +g: Nt.Fn, +v: Fl.Val, w: Rf.Prog.has(Fs.Prog{st, ps}, Cu.End.call{}, Flow(~limits, st, ps)),
  i: Nv.Is.cut(Fs.Prog{st, ps}, g, t), r: Real(k, Js.Raw(Fs.Prog{st, ps}), t), +m: Nat, h: V.Eq(Nv.Helper.at(~limits, Fs.Prog{st, ps}, g, t, m), V.At(Fl.Code.stuck{}, Fl.Val.nil{}, v))) -> Answers(k, Js.Raw(Fs.Prog{st, ps}), Js.Raw(He.Shown(st, ps)), t, v):
  match t:
    case Pa.Offer{+f, +us, +hs}:
      (a, hk) = w
      ((+z, +y), (+b, +e)) = r
      answers.at(~limits, st, ps, ok, ok2, hook.has(Flow(~limits, st, ps), hk), k, f, us, hs, g, v, b, e, z, runs.in(st, ps, ok, Flow(~limits, st, ps), f, g, Fl.Val.length(us), a, Cr.has.in(Cu.Parts.cuts(ps, 0n, Cu.End.call{}), f, g, Fl.Val.length(us), i)),
        found.with(1n+k, Js.Raw(Fs.Prog{st, ps}), f, us, hs, b, z, y, e), (m, h))

def free.of(+k: Nat, +bs: M.Bs(), t: Pa.Offer, +b: Nc.Beside, h: {Pa.Offer.beside(k, bs, t) == Some{b} : MB()}) -> Cc.Free(b):
  Hs.free.of(k, bs, t, b, h)

def Answer(+k: Nat, +bs: M.Bs(), +t: Pa.Offer, +v: Fl.Val) -> Type:
  Sigma<Nc.Beside, b => {Pa.Offer.beside(k, bs, t) == Some{b} : MB()} & (@+f: Fl.Frame -> @+fs: List<&2, Fl.Frame> -> Ro.Beside.is_safe(bs, b, f, fs) -> Nc.Beside.gives(bs, b, v))>

def answer.of(+k: Nat, +bs: M.Bs(), +ha: V.Has.app(bs), +sh: Sh.Shows(M.More(bs, [Sh.Show()])), +t: Pa.Offer, +v: Fl.Val, h: Answers(k, bs, M.More(bs, [Sh.Show()]), t, v)) -> Answer(k, bs, t, v):
  (+b, (+r, (+e, (+l, +z)))) = h
  (b, (e, +f => +fs => s => shown.gives(bs, ha, sh, b, r, free.of(k, bs, t, b, e), l, v, z, f, fs, s)))

# FACT: the helper of the program st, ps. No home of it has the name of the cuts or of the hook
def answer.at(~limits: Cfg.Limits, +st: M.Bs(), +ps: List<&2, Fs.Part>, +ok: T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +ap: T(Ck.Apart(Fs.Prog{st, ps})), +path: Pa.Path, +i: Tg.Bytes(), +rs: List<&2, Tg.Bytes()>, +k: Nat, +t: Pa.Offer,
  +of: {Maybe.bind(&2, Pa.Place, Pa.Offer, Pa.Path.fork(Js.Raw(Fs.Prog{st, ps}), path, i, rs), x => Pa.Place.offer(k, Js.Raw(Fs.Prog{st, ps}), x)) == Some{t} : Maybe<&2, Pa.Offer>}, +g: Nt.Fn, +cut: Nv.Is.cut(Fs.Prog{st, ps}, g, t), +m: Nat, +v: Fl.Val,
  +h: V.Eq(Nv.Helper.at(~limits, Fs.Prog{st, ps}, g, t, m), V.At(Fl.Code.stuck{}, Fl.Val.nil{}, v))) -> Answer(k, Js.Raw(Fs.Prog{st, ps}), t, v):
  +p = {Fs.Prog{st, ps} : Fs.Prog}
  +bs = Js.Raw(p)
  +ok2 = {He.shown.ok(st, ps, ok, Cn.parts.apart(ps, ap)) : T(Fs.Prog.is_ok(He.Shown(st, ps)))}
  answer.of(k, bs, {==}, (%He.raw.is(st, ps) : Sh.Shows(_); He.raw.shows(st, ps, ok2)), t, v,
    (%He.raw.is(st, ps) : Answers(k, bs, _, t, v); answers.good(~limits, st, ps, ok, ok2, k, t, g, v, Rf.has(~limits, p, Cu.End.call{}, Rf.flow(~limits, p, Cu.End.call{}, ok, ap)), cut,
      real.at(Pa.Path.fork(bs, path, i, rs), k, bs, path, i, rs, t, {==}, of), m, h)))

# where the call that gives v to the hook is
def gives.at(~limits: Cfg.Limits, +q: Fs.Prog, +w: Rf.Prog.has(q, Cu.End.call{}, Fs.Prog.blocks(Rf.Flow(~limits, q, Cu.End.call{}))), +v: Fl.Val) ->
  {Ss.Call.step(Fs.Prog.blocks(Rf.Flow(~limits, q, Cu.End.call{})), Ss.Give.call(v, [Sa.Hook.frame()])) == V.At(Fl.Code.stuck{}, Fl.Val.nil{}, v) : Fl.Step}:
  V.hook.ends(Fs.Prog.blocks(Rf.Flow(~limits, q, Cu.End.call{})), hook.has(Fs.Prog.blocks(Rf.Flow(~limits, q, Cu.End.call{})), K.p2.snd(Hf.Founds(Cu.Cuts.blocks(Rf.Prog.cuts(q, Cu.End.call{})), Fs.Prog.blocks(Rf.Flow(~limits, q, Cu.End.call{}))),
    Hf.Founds([Vh.Hook.block(Cu.End.call{})], Fs.Prog.blocks(Rf.Flow(~limits, q, Cu.End.call{}))), w)))(v)

# LAW: t is an offer that the run of q has itself, g is the cut of its frame, and the helper gives v to its hook after m steps. Then the call of t gives v
def answer(~limits: Cfg.Limits, q: Fs.Prog, +ok: T(Fs.Prog.is_ok(q)), +ap: T(Ck.Apart(q)), +path: Pa.Path, +i: Tg.Bytes(), +rs: List<&2, Tg.Bytes()>, +k: Nat, +t: Pa.Offer,
  +of: {Maybe.bind(&2, Pa.Place, Pa.Offer, Pa.Path.fork(Fs.Prog.blocks(q), path, i, rs), x => Pa.Place.offer(k, Fs.Prog.blocks(q), x)) == Some{t} : Maybe<&2, Pa.Offer>}, +g: Nt.Fn, +cut: Nv.Is.cut(q, g, t), +m: Nat, +v: Fl.Val,
  +h: {Nv.Helper.at(~limits, q, g, t, m) == Ss.Call.step(Fs.Prog.blocks(Rf.Flow(~limits, q, Cu.End.call{})), Ss.Give.call(v, [Sa.Hook.frame()])) : Fl.Step}) -> Answer(k, Fs.Prog.blocks(q), t, v):
  match q:
    case Fs.Prog{+st, +ps}:
      +p = {Fs.Prog{st, ps} : Fs.Prog}
      answer.at(~limits, st, ps, ok, ap, path, i, rs, k, t, of, g, cut, m, v, Equal.trans(Fl.Step, Nv.Helper.at(~limits, p, g, t, m), Ss.Call.step(Fs.Prog.blocks(Rf.Flow(~limits, p, Cu.End.call{})), Ss.Give.call(v, [Sa.Hook.frame()])), V.At(Fl.Code.stuck{}, Fl.Val.nil{}, v), h,
        gives.at(~limits, p, Rf.has(~limits, p, Cu.End.call{}, Rf.flow(~limits, p, Cu.End.call{}, ok, ap)), v)))

# with the limits of a target, so that the solver sees it
def wasm.answer(+q: Fs.Prog, +ok: T(Fs.Prog.is_ok(q)), +ap: T(Ck.Apart(q)), +path: Pa.Path, +i: Tg.Bytes(), +rs: List<&2, Tg.Bytes()>, +k: Nat, +t: Pa.Offer,
  +of: {Maybe.bind(&2, Pa.Place, Pa.Offer, Pa.Path.fork(Fs.Prog.blocks(q), path, i, rs), x => Pa.Place.offer(k, Fs.Prog.blocks(q), x)) == Some{t} : Maybe<&2, Pa.Offer>}, +g: Nt.Fn, +cut: Nv.Is.cut(q, g, t), +m: Nat, +v: Fl.Val,
  +h: {Nv.Helper.at(~Tune.limits(), q, g, t, m) == Ss.Call.step(Fs.Prog.blocks(Rf.Flow(~Tune.limits(), q, Cu.End.call{})), Ss.Give.call(v, [Sa.Hook.frame()])) : Fl.Step}) -> Answer(k, Fs.Prog.blocks(q), t, v):
  answer(~Tune.limits(), q, ok, ap, path, i, rs, k, t, of, g, cut, m, v, h)
