# frames in time: what a frame does, and the blocks that a step enters
# ====================================================================

import Base
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/same.bend as Same
import ../../../../Compiler/Drive/proofs/prog_find.bend as P
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/join_blocks.bend as Jb
import ../../../../Compiler/Select/proofs/join_spec.bend as J
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../group.bend as Gb
import ./hoist_spec.bend as H
import ./hoist_table.bend as Ta
import ./hoist_stay.bend as St
import ./hoist_find.bend as F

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

def Get(t: Gb.Hoists(), +f: Nt.Fn) -> Hm():
  Gb.Hoists.get(t, f)

# where a code is: in the home h with the blocks all, whose table is t
def Where(ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists()) -> Data:
  Either<&2, &2, K.P2({h == Nt.Home.rt{} : Nt.Home}, {t == St.E() : Gb.Hoists()}), K.P2(J.Among(ps, h, all), {t == H.Home.hoists(all) : Gb.Hoists()})>

# Frames of the runtime
# ---------------------

def at.rt(ps: Pts(), f: Nt.Fn, r: Tr(H.Fn.is_rt(f))) -> {H.Parts.at(ps, f) == None{} : Hm()}:
  match ps f:
    case Nil{} _:
      {==}
    case Con{Fs.Part{+g, +bs}, +rest} Nt.Fn.rt{+u}:
      at.rt(rest, Nt.Fn.rt{u}, {==})
    case Con{Fs.Part{+g, +bs}, +rest} Nt.Fn.def{+s, +k, +u}:
      K.ff({H.Parts.at(Con{Fs.Part{g, bs}, rest}, Nt.Fn.def{s, k, u}) == None{} : Hm()}, r)

def entry.home(+all: Bls(), +a: Gb.Hoists(), +h: Nt.Home, +u: Nat, +f0: Nt.Fn, +g0: Nt.Fn, +as0: List<&2, Fl.Atom>, +e: {Nt.Home.is_eq(h, Nt.Home.rt{}) == False{} : Bool}, +o: Tr(Fs.Blocks.are_of(all, h, 0n)), w: K.P2({f0 == Nt.Fn.rt{u} : Nt.Fn}, Ta.Entry(all, a, Gb.Hoist{f0, g0, as0}))) -> Empty:
  (n, r) = w
  (+b, r1) = r
  (q, _) = r1
  K.none.some(Fl.Block, Empty, b, (%P.find.other(all, h, 0n, Nt.Home.rt{}, u, e, o) : {_ == Some{b} : May()}; (%n : {Fl.Block.find(all, _) == Some{b} : May()}; q)))

def get.rt.if(m: Hm(), +all: Bls(), +h: Nt.Home, +u: Nat, +e: {Nt.Home.is_eq(h, Nt.Home.rt{}) == False{} : Bool}, +o: Tr(Fs.Blocks.are_of(all, h, 0n)), +q: {Get(H.Home.hoists(all), Nt.Fn.rt{u}) == m : Hm()}) -> {m == None{} : Hm()}:
  match m:
    case None{}:
      {==}
    case Some{Gb.Hoist{+f0, +g0, +as0}}:
      Empty.absurd({Some{Gb.Hoist{f0, g0, as0}} == None{} : Hm()}, entry.home(all, Ta.All(all), h, u, f0, g0, as0, e, o, Ta.entry(all, h, o, Nt.Fn.rt{u}, Gb.Hoist{f0, g0, as0}, q)))

def get.rt(f: Nt.Fn, +all: Bls(), +h: Nt.Home, r: Tr(H.Fn.is_rt(f)), +w: K.P2(Tr(Fs.Blocks.are_of(all, h, 0n)), Tr(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))))) -> {Get(H.Home.hoists(all), f) == None{} : Hm()}:
  match f:
    case Nt.Fn.rt{+u}:
      get.rt.if(Get(H.Home.hoists(all), Nt.Fn.rt{u}), all, h, u, K.not.t(Nt.Home.is_eq(h, Nt.Home.rt{}), K.p2.snd(Tr(Fs.Blocks.are_of(all, h, 0n)), Tr(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))), w)), K.p2.fst(Tr(Fs.Blocks.are_of(all, h, 0n)), Tr(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))), w), {==})
    case Nt.Fn.def{+s, +k, +u}:
      K.ff({Get(H.Home.hoists(all), Nt.Fn.def{s, k, u}) == None{} : Hm()}, r)

# Frames of a home
# ----------------

def of.home(f: Nt.Fn, +h: Nt.Home, o: Tr(H.Fn.is_of(f, h))) -> {P.Fn.home(f) == h : Nt.Home}:
  match f:
    case Nt.Fn.def{+s, +k, +u}:
      Same.home.eq(Nt.Home.def{s, k}, h, o)
    case Nt.Fn.rt{+u}:
      K.ff({Nt.Home.rt{} == h : Nt.Home}, o)

def at.if(z: Bool, +g: Nt.Home, +bs: Bls(), +rest: Pts(), +f: Nt.Fn, +h: Nt.Home, +q: {H.Fn.is_of(f, g) == z : Bool}, +o: Tr(H.Fn.is_of(f, h)), +n: {Fs.Parts.has(rest, g) == False{} : Bool}, +i: Tr(Fs.Parts.has(rest, h))) -> {z == False{} : Bool}:
  match z:
    case False{}:
      {==}
    case True{}:
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, Fs.Parts.has(rest, g), False{}, (%Equal.trans(Nt.Home, h, P.Fn.home(f), g, Equal.sym(Nt.Home, P.Fn.home(f), h, of.home(f, h, o)), of.home(f, g, q)) : {True{} == Fs.Parts.has(rest, _) : Bool}; Equal.sym(Bool, Fs.Parts.has(rest, h), True{}, i)), n))

def at.here(ps: Pts(), +f: Nt.Fn, +h: Nt.Home, +all: Bls(), +n: Tr(Fs.Parts.are_named(ps)), i: J.Among(ps, h, all), +o: Tr(H.Fn.is_of(f, h))) -> {H.Parts.at(ps, f) == Get(H.Home.hoists(all), f) : Hm()}:
  match ps:
    case Nil{}:
      Empty.absurd({H.Parts.at(Nil{}, f) == Get(H.Home.hoists(all), f) : Hm()}, i)
    case Con{Fs.Part{+g, +bs}, +rest}:
      match i:
        case Inl{x}:
          (e, q) = x
          %q : {Bool.pick(Hm(), H.Fn.is_of(f, g), Get(H.Home.hoists(bs), f), H.Parts.at(rest, f)) == Get(H.Home.hoists(_), f) : Hm()}
          %Equal.sym(Bool, H.Fn.is_of(f, g), True{}, (%Equal.sym(Nt.Home, g, h, e) : Tr(H.Fn.is_of(f, _)); o)) : {Bool.pick(Hm(), _, Get(H.Home.hoists(bs), f), H.Parts.at(rest, f)) == Get(H.Home.hoists(bs), f) : Hm()}
          {==}
        case Inr{+j}:
          %Equal.sym(Bool, H.Fn.is_of(f, g), False{}, at.if(H.Fn.is_of(f, g), g, bs, rest, f, h, {==}, o, Jb.named.new(g, bs, rest, n), Jb.among.has(rest, h, all, j))) : {Bool.pick(Hm(), _, Get(H.Home.hoists(bs), f), H.Parts.at(rest, f)) == Get(H.Home.hoists(all), f) : Hm()}
          at.here(rest, f, h, all, Jb.named.rest(g, bs, rest, n), j, o)

# LAW: what a frame does that the code of a home pushes is in the table of this home
def rt.own(f: Nt.Fn, -n: Nat, -all: Bls(), e: Tr(H.Push.is_framed(f, n, Nt.Home.rt{}, all))) -> Tr(H.Fn.is_rt(f)):
  match f:
    case Nt.Fn.rt{_}:
      {==}
    case Nt.Fn.def{_, _, _}:
      e

def push.if(z: Bool, +ps: Pts(), +f: Nt.Fn, +n: Nat, +h: Nt.Home, +all: Bls(), +q: {H.Fn.is_rt(f) == z : Bool}, +o: Tr(Fs.Parts.are_named(ps)), +i: J.Among(ps, h, all), e: Tr(Bool.or(z, Bool.and(H.Fn.is_of(f, h), H.Frame.holds(Fl.Block.find(all, f), n))))) -> {H.Parts.at(ps, f) == Get(H.Home.hoists(all), f) : Hm()}:
  match z:
    case True{}:
      Equal.trans(Hm(), H.Parts.at(ps, f), None{}, Get(H.Home.hoists(all), f), at.rt(ps, f, q), Equal.sym(Hm(), Get(H.Home.hoists(all), f), None{}, get.rt(f, all, h, q, Jb.among.of(ps, h, all, i, o))))
    case False{}:
      at.here(ps, f, h, all, o, i, K.and.l(H.Fn.is_of(f, h), H.Frame.holds(Fl.Block.find(all, f), n), e))

def push.at(+ps: Pts(), +f: Nt.Fn, +n: Nat, +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), w: Where(ps, h, all, t), +o: Tr(Fs.Parts.are_named(ps)), +e: Tr(H.Push.is_framed(f, n, h, all))) -> {H.Parts.at(ps, f) == Get(t, f) : Hm()}:
  match w:
    case Inl{x}:
      (a, b) = x
      %Equal.sym(Gb.Hoists(), t, St.E(), b) : {H.Parts.at(ps, f) == Get(_, f) : Hm()}
      Equal.trans(Hm(), H.Parts.at(ps, f), None{}, Get(St.E(), f), at.rt(ps, f, rt.own(f, n, all, (%a : Tr(H.Push.is_framed(f, n, _, all)); e))), Equal.sym(Hm(), Get(St.E(), f), None{}, St.get.none(f)))
    case Inr{x}:
      (a, b) = x
      %Equal.sym(Gb.Hoists(), t, H.Home.hoists(all), b) : {H.Parts.at(ps, f) == Get(_, f) : Hm()}
      push.if(H.Fn.is_rt(f), ps, f, n, h, all, {==}, o, a, e)

# The blocks that a step enters
# -----------------------------

def Atoms() -> Data:
  List<&2, Fl.Atom>

# x and y are the block f of p and of the hoisted program, and f does nothing
def Still(+ps: Pts(), +f: Nt.Fn, +x: Fl.Block, +y: Fl.Block) -> Data:
  Sigma<&2, &2, Nt.Fn, +f1 => Sigma<&2, &2, Fl.Way, +w => Sigma<&2, &2, Nat, +n => Sigma<&2, &2, Fl.Code, +c => Sigma<&2, &2, Nt.Home, +h => Sigma<&2, &2, Bls(), +all => Sigma<&2, &2, Gb.Hoists(), +t =>
    K.P2(K.P2(Where(ps, h, all, t), Tr(H.Code.is_framed(c, h, all))), K.P2({H.Parts.at(ps, f) == None{} : Hm()}, K.P2({x == Fl.Block{f1, w, n, c} : Fl.Block}, {y == Fl.Block{f1, w, n, Gb.Code.hoist(c, t)} : Fl.Block})))>>>>>>>

# the same, and the block of f does not push g any more
def Early(+ps: Pts(), +f: Nt.Fn, +x: Fl.Block, +y: Fl.Block) -> Data:
  Sigma<&2, &2, Nt.Fn, +g => Sigma<&2, &2, Atoms(), +as => Sigma<&2, &2, Nat, +n => Sigma<&2, &2, Fl.Code, +c => Sigma<&2, &2, Nt.Home, +h => Sigma<&2, &2, Bls(), +all => Sigma<&2, &2, Gb.Hoists(), +t =>
    K.P2(K.P2(Where(ps, h, all, t), Tr(H.Code.is_framed(Fl.Code.push{g, as, c}, h, all))), K.P2(K.P2(Tr(H.Atoms.are_early(as)), K.P2(Tr(H.Atoms.are_below(as, n)), {Get(t, g) == None{} : Hm()})),
      K.P2({H.Parts.at(ps, f) == Some{Gb.Hoist{f, g, as}} : Hm()}, K.P2({x == Fl.Block{f, Fl.Way.frame{}, n, Fl.Code.push{g, as, c}} : Fl.Block}, {y == Fl.Block{f, Fl.Way.frame{}, n, Gb.Code.hoist(c, t)} : Fl.Block}))))>>>>>>>

def Entered(+ps: Pts(), +f: Nt.Fn, a: May(), b: May()) -> Data:
  match a b:
    case None{} None{}:
      Unit
    case Some{+x} Some{+y}:
      Either<&2, &2, Still(ps, f, x, y), Early(ps, f, x, y)>
    case _ _:
      Empty

def still.rt(x: Fl.Block, +ps: Pts(), +f: Nt.Fn, +y: Fl.Block, +all: Bls(), o: Tr(H.Block.is_framed(x, Nt.Home.rt{}, all)), +e: {x == y : Fl.Block}, r: Tr(H.Fn.is_rt(f))) -> Still(ps, f, x, y):
  match x:
    case Fl.Block{+f1, +w, +n, +c}:
      (f1, (w, (n, (c, (Nt.Home.rt{}, (all, (St.E(), ((Inl{({==}, {==})}, o), (at.rt(ps, f, r), ({==},
        (%Equal.sym(Fl.Code, Gb.Code.hoist(c, St.E()), c, St.code.empty(c)) : {y == Fl.Block{f1, w, n, _} : Fl.Block}; Equal.sym(Fl.Block, Fl.Block{f1, w, n, c}, y, e))))))))))))

def name.if(z: Bool, +c: Fl.Block, +rest: Bls(), +f: Nt.Fn, +x: Fl.Block, +q: {Fl.Block.is_at(c, f) == z : Bool}, e: {Fl.Block.find.if(z, c, u => Fl.Block.find(rest, f)) == Some{x} : May()}, ih: @e: {Fl.Block.find(rest, f) == Some{x} : May()} -> {Jb.Name.of(x) == f : Nt.Fn}) -> {Jb.Name.of(x) == f : Nt.Fn}:
  match z:
    case False{}:
      ih(e)
    case True{}:
      %K.some.inj(Fl.Block, c, x, e) : {Jb.Name.of(_) == f : Nt.Fn}
      Jb.at.name(c, f, q)

def is_of.fn(h: Nt.Home, +u: Nat, r: Tr(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{})))) -> Tr(H.Fn.is_of(Nt.Home.fn(h, u), h)):
  match h:
    case Nt.Home.def{+s, +k}:
      Same.home.refl(Nt.Home.def{s, k})
    case Nt.Home.rt{}:
      r

def of.if(z: Bool, +c: Fl.Block, +rest: Bls(), +h: Nt.Home, +u: Nat, +f: Nt.Fn, +x: Fl.Block, +q: {Fl.Block.is_at(c, f) == z : Bool}, +o: Tr(Fl.Block.is_at(c, Nt.Home.fn(h, u))), +r: Tr(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))), e: {Fl.Block.find.if(z, c, u => Fl.Block.find(rest, f)) == Some{x} : May()}, ih: @e: {Fl.Block.find(rest, f) == Some{x} : May()} -> Tr(H.Fn.is_of(f, h))) -> Tr(H.Fn.is_of(f, h)):
  match z:
    case False{}:
      ih(e)
    case True{}:
      %Equal.trans(Nt.Fn, Nt.Home.fn(h, u), Jb.Name.of(c), f, Equal.sym(Nt.Fn, Jb.Name.of(c), Nt.Home.fn(h, u), Jb.at.name(c, Nt.Home.fn(h, u), o)), Jb.at.name(c, f, q)) : Tr(H.Fn.is_of(_, h))
      is_of.fn(h, u, r)

# a block that find gives has the name, so it is of the home
def found.name(cs: Bls(), +f: Nt.Fn, +x: Fl.Block, +e: {Fl.Block.find(cs, f) == Some{x} : May()}) -> {Jb.Name.of(x) == f : Nt.Fn}:
  match cs:
    case Nil{}:
      K.none.some(Fl.Block, {Jb.Name.of(x) == f : Nt.Fn}, x, e)
    case Con{+c, +rest}:
      name.if(Fl.Block.is_at(c, f), c, rest, f, x, {==}, e, e2 => found.name(rest, f, x, e2))

def found.of(cs: Bls(), +h: Nt.Home, +u: Nat, +f: Nt.Fn, +x: Fl.Block, +o: Tr(Fs.Blocks.are_of(cs, h, u)), +r: Tr(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))), +e: {Fl.Block.find(cs, f) == Some{x} : May()}) -> Tr(H.Fn.is_of(f, h)):
  match cs:
    case Nil{}:
      K.none.some(Fl.Block, Tr(H.Fn.is_of(f, h)), x, e)
    case Con{+c, +rest}:
      of.if(Fl.Block.is_at(c, f), c, rest, h, u, f, x, {==}, K.and.l(Fl.Block.is_at(c, Nt.Home.fn(h, u)), Fs.Blocks.are_of(rest, h, 1n+u), o), r, e, e2 => found.of(rest, h, 1n+u, f, x, K.and.r(Fl.Block.is_at(c, Nt.Home.fn(h, u)), Fs.Blocks.are_of(rest, h, 1n+u), o), r, e2))

def block.same(+a: Fl.Block, +t: Gb.Hoists(), +y: Fl.Block, +x: Fl.Block, e: {x == a : Fl.Block}, h: {Gb.Block.hoist(x, t) == y : Fl.Block}) -> {y == Gb.Block.hoist(a, t) : Fl.Block}:
  %e : {y == Gb.Block.hoist(_, t) : Fl.Block}
  Equal.sym(Fl.Block, Gb.Block.hoist(x, t), y, h)

def body.some(+f: Nt.Fn, +n: Nat, +g: Nt.Fn, +as: Atoms(), +c: Fl.Code, +t: Gb.Hoists(), +x: Gb.Hoist, h: {Get(t, f) == Some{x} : Hm()}) -> {Gb.Block.hoist(Fl.Block{f, Fl.Way.frame{}, n, Fl.Code.push{g, as, c}}, t) == Fl.Block{f, Fl.Way.frame{}, n, Gb.Code.hoist(c, t)} : Fl.Block}:
  %Equal.sym(Hm(), Get(t, f), Some{x}, h) : {Fl.Block{f, Fl.Way.frame{}, n, Gb.Code.hoist(Gb.Body.hoist(Fl.Way.frame{}, _, Fl.Code.push{g, as, c}), t)} == Fl.Block{f, Fl.Way.frame{}, n, Gb.Code.hoist(c, t)} : Fl.Block}
  {==}

# a level that the table takes is one of the block, and not the first one
def split.atom(a: Fl.Atom, +n: Nat, w: Tr(Gb.Atom.is_early(a, n))) -> K.P2(Tr(H.Atom.is_early(a)), Tr(H.Atom.is_below(a, n))):
  match a:
    case Fl.Atom.imm{+v}:
      ({==}, {==})
    case Fl.Atom.loc{0n}:
      K.ff(K.P2(Tr(H.Atom.is_early(Fl.Atom.loc{0n})), Tr(H.Atom.is_below(Fl.Atom.loc{0n}, n))), w)
    case Fl.Atom.loc{1n+(+p)}:
      ({==}, w)

def split.con(+a: Fl.Atom, +as: Atoms(), +n: Nat, x: K.P2(Tr(H.Atom.is_early(a)), Tr(H.Atom.is_below(a, n))), y: K.P2(Tr(H.Atoms.are_early(as)), Tr(H.Atoms.are_below(as, n)))) -> K.P2(Tr(H.Atoms.are_early(Con{a, as})), Tr(H.Atoms.are_below(Con{a, as}, n))):
  (i, j) = x
  (k, l) = y
  (K.and.i(H.Atom.is_early(a), H.Atoms.are_early(as), i, k), K.and.i(H.Atom.is_below(a, n), H.Atoms.are_below(as, n), j, l))

def split.atoms(as: Atoms(), +n: Nat, +w: Tr(Gb.Atoms.are_early(as, n))) -> K.P2(Tr(H.Atoms.are_early(as)), Tr(H.Atoms.are_below(as, n))):
  match as:
    case Nil{}:
      ({==}, {==})
    case Con{+a, +rest}:
      split.con(a, rest, n, split.atom(a, n, K.and.l(Gb.Atom.is_early(a, n), Gb.Atoms.are_early(rest, n), w)), split.atoms(rest, n, K.and.r(Gb.Atom.is_early(a, n), Gb.Atoms.are_early(rest, n), w)))

def last.split(+n: Nat, +f: Nt.Fn, +g: Nt.Fn, +as: Atoms(), +all: Bls(), l: Tr(Ta.Is.last(n, Ta.All(all), f, g, as))) -> K.P2(Tr(H.Atoms.are_early(as)), Tr(H.Atoms.are_below(as, n))):
  split.atoms(as, n, K.and.l(Gb.Atoms.are_early(as, n), Maybe.is_none(&2, Gb.Hoist, Get(Ta.All(all), g)), K.and.r(Nt.Nat.fits(Sl.Fn.num(f)), Bool.and(Gb.Atoms.are_early(as, n), Maybe.is_none(&2, Gb.Hoist, Get(Ta.All(all), g))), l)))

# Facts of an entry whose block is x
def Fact(+f: Nt.Fn, +g: Nt.Fn, +as: Atoms(), +all: Bls(), +x: Fl.Block) -> Data:
  K.P2({Ta.Start(x) == Some{Gb.Hoist{f, g, as}} : Hm()}, Tr(Ta.Is.last(Ta.Size(x), Ta.All(all), f, g, as)))

def fact(+f: Nt.Fn, +f0: Nt.Fn, +g: Nt.Fn, +as: Atoms(), +all: Bls(), +x: Fl.Block, +e: {Fl.Block.find(all, f) == Some{x} : May()}, w: K.P2({f0 == f : Nt.Fn}, Ta.Entry(all, Ta.All(all), Gb.Hoist{f0, g, as}))) -> K.P2({f0 == f : Nt.Fn}, Fact(f, g, as, all, x)):
  (+n, r) = w
  (+b, r1) = r
  (q, r2) = r1
  (s, l) = r2
  +bx = K.some.inj(Fl.Block, b, x, Equal.trans(May(), Some{b}, Fl.Block.find(all, f), Some{x}, (%n : {Some{b} == Fl.Block.find(all, _) : May()}; Equal.sym(May(), Fl.Block.find(all, f0), Some{b}, q)), e))
  (n, ((%bx : {Ta.Start(_) == Some{Gb.Hoist{f, g, as}} : Hm()}; (%n : {Ta.Start(b) == Some{Gb.Hoist{_, g, as}} : Hm()}; s)), (%bx : Tr(Ta.Is.last(Ta.Size(_), Ta.All(all), f, g, as)); (%n : Tr(Ta.Is.last(Ta.Size(b), Ta.All(all), _, g, as)); l))))

def early.of(+ps: Pts(), +f: Nt.Fn, +x: Fl.Block, +y: Fl.Block, +h: Nt.Home, +all: Bls(), +i: J.Among(ps, h, all), +o: Tr(Fs.Blocks.are_of(all, h, 0n)), +f0: Nt.Fn, +g: Nt.Fn, +as: Atoms(), +q: {Get(H.Home.hoists(all), f) == Some{Gb.Hoist{f0, g, as}} : Hm()}, +at: {H.Parts.at(ps, f) == Get(H.Home.hoists(all), f) : Hm()},
  +u: Tr(H.Block.is_framed(x, h, all)), +e: {Gb.Block.hoist(x, H.Home.hoists(all)) == y : Fl.Block}, w: K.P2({f0 == f : Nt.Fn}, Fact(f, g, as, all, x))) -> Early(ps, f, x, y):
  (+n0, r) = w
  (+s, +l) = r
  +t = H.Home.hoists(all)
  Ta.start.is(x, z => @u: Tr(H.Block.is_framed(z, h, all)) -> @+l: Tr(Ta.Is.last(Ta.Size(z), Ta.All(all), f, g, as)) -> @e: {Gb.Block.hoist(z, H.Home.hoists(all)) == y : Fl.Block} -> Early(ps, f, z, y), f, g, as, s,
    +n => +c => +v => +l1 => e1 => (g, (as, (n, (c, (h, (all, (t, ((Inr{(i, {==})}, v),
      ((K.p2.fst(Tr(H.Atoms.are_early(as)), Tr(H.Atoms.are_below(as, n)), last.split(n, f, g, as, all, l1)), (K.p2.snd(Tr(H.Atoms.are_early(as)), Tr(H.Atoms.are_below(as, n)), last.split(n, f, g, as, all, l1)), Ta.entry.last(n, all, h, o, f, g, as, l1))),
      (Equal.trans(Hm(), H.Parts.at(ps, f), Get(t, f), Some{Gb.Hoist{f, g, as}}, at, (%n0 : {Get(H.Home.hoists(all), f) == Some{Gb.Hoist{_, g, as}} : Hm()}; q)),
      ({==}, Equal.trans(Fl.Block, y, Gb.Block.hoist(Fl.Block{f, Fl.Way.frame{}, n, Fl.Code.push{g, as, c}}, t), Fl.Block{f, Fl.Way.frame{}, n, Gb.Code.hoist(c, t)},
        Equal.sym(Fl.Block, Gb.Block.hoist(Fl.Block{f, Fl.Way.frame{}, n, Fl.Code.push{g, as, c}}, t), y, e1), body.some(f, n, g, as, c, t, Gb.Hoist{f0, g, as}, q))))))))))))))(u, l, e)

def still.of(x: Fl.Block, +ps: Pts(), +f: Nt.Fn, +y: Fl.Block, +h: Nt.Home, +all: Bls(), +i: J.Among(ps, h, all), +nm: {Jb.Name.of(x) == f : Nt.Fn}, +q: {Get(H.Home.hoists(all), f) == None{} : Hm()}, +at: {H.Parts.at(ps, f) == Get(H.Home.hoists(all), f) : Hm()},
  +u: Tr(H.Block.is_framed(x, h, all)), +e: {Gb.Block.hoist(x, H.Home.hoists(all)) == y : Fl.Block}) -> Still(ps, f, x, y):
  match x:
    case Fl.Block{+f1, +w, +n, +c}:
      (f1, (w, (n, (c, (h, (all, (H.Home.hoists(all), ((Inr{(i, {==})}, u), (Equal.trans(Hm(), H.Parts.at(ps, f), Get(H.Home.hoists(all), f), None{}, at, q), ({==},
        Equal.trans(Fl.Block, y, Gb.Block.hoist(Fl.Block{f1, w, n, c}, H.Home.hoists(all)), Fl.Block{f1, w, n, Gb.Code.hoist(c, H.Home.hoists(all))}, Equal.sym(Fl.Block, Gb.Block.hoist(Fl.Block{f1, w, n, c}, H.Home.hoists(all)), y, e),
          St.block.none(f1, w, n, c, H.Home.hoists(all), (%Equal.sym(Nt.Fn, f1, f, nm) : {Get(H.Home.hoists(all), _) == None{} : Hm()}; q)))))))))))))

def home.if(m: Hm(), +ps: Pts(), +f: Nt.Fn, +x: Fl.Block, +y: Fl.Block, +h: Nt.Home, +all: Bls(), +i: J.Among(ps, h, all), +o: Tr(Fs.Blocks.are_of(all, h, 0n)), +q: {Get(H.Home.hoists(all), f) == m : Hm()}, +at: {H.Parts.at(ps, f) == Get(H.Home.hoists(all), f) : Hm()},
  +u: Tr(H.Block.is_framed(x, h, all)), +e: {Gb.Block.hoist(x, H.Home.hoists(all)) == y : Fl.Block}, +fd: {Fl.Block.find(all, f) == Some{x} : May()}) -> Either<&2, &2, Still(ps, f, x, y), Early(ps, f, x, y)>:
  match m:
    case None{}:
      Inl{still.of(x, ps, f, y, h, all, i, found.name(all, f, x, fd), q, at, u, e)}
    case Some{Gb.Hoist{+f0, +g, +as}}:
      Inr{early.of(ps, f, x, y, h, all, i, o, f0, g, as, q, at, u, e, fact(f, f0, g, as, all, x, fd, Ta.entry(all, h, o, f, Gb.Hoist{f0, g, as}, q)))}

def home.of(+ps: Pts(), +f: Nt.Fn, +x: Fl.Block, +y: Fl.Block, +h: Nt.Home, +all: Bls(), +n: Tr(Fs.Parts.are_named(ps)), +i: J.Among(ps, h, all), +u: Tr(H.Block.is_framed(x, h, all)), +e: {Gb.Block.hoist(x, H.Home.hoists(all)) == y : Fl.Block}, +fd: {Fl.Block.find(all, f) == Some{x} : May()}, w: K.P2(Tr(Fs.Blocks.are_of(all, h, 0n)), Tr(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))))) -> Either<&2, &2, Still(ps, f, x, y), Early(ps, f, x, y)>:
  (+o, r) = w
  home.if(Get(H.Home.hoists(all), f), ps, f, x, y, h, all, i, o, {==}, at.here(ps, f, h, all, n, i, found.of(all, h, 0n, f, x, o, r, fd)), u, e, fd)

def twin.of(+ps: Pts(), +f: Nt.Fn, +x: Fl.Block, +y: Fl.Block, +n: Tr(Fs.Parts.are_named(ps)), h: F.Twin(ps, f, x, y)) -> Either<&2, &2, Still(ps, f, x, y), Early(ps, f, x, y)>:
  match h:
    case Inl{Tuple{+all, Tuple{o, Tuple{e, r}}}}:
      Inl{still.rt(x, ps, f, y, all, o, e, r)}
    case Inr{Tuple{+g, Tuple{+all, Tuple{+i, Tuple{+u, Tuple{+e, +fd}}}}}}:
      home.of(ps, f, x, y, g, all, n, i, u, e, fd, Jb.among.of(ps, g, all, i, n))

def twins.of(+ps: Pts(), +f: Nt.Fn, a: May(), b: May(), +n: Tr(Fs.Parts.are_named(ps)), h: F.Twins(ps, f, a, b)) -> Entered(ps, f, a, b):
  match a b:
    case None{} None{}:
      Unit{}
    case Some{+x} Some{+y}:
      twin.of(ps, f, x, y, n, h)
    case None{} Some{+y}:
      h
    case Some{+x} None{}:
      h

# LAW: the block of each name, in p and in the hoisted program
def entered(+st: Bls(), +ps: Pts(), +ok: Tr(Fs.Prog.is_ok(Fs.Prog{st, ps})), +o: Tr(H.Prog.is_framed(Fs.Prog{st, ps})), +f: Nt.Fn) -> Entered(ps, f, Fl.Block.find(H.Old(Fs.Prog{st, ps}), f), Fl.Block.find(H.New(Fs.Prog{st, ps}), f)):
  twins.of(ps, f, Fl.Block.find(H.Old(Fs.Prog{st, ps}), f), Fl.Block.find(H.New(Fs.Prog{st, ps}), f), Jb.ok.parts(st, ps, H.Old(Fs.Prog{st, ps}), ok), F.pairs(st, ps, f, ok, o))

# What a push says of the frame that it pushes
# --------------------------------------------

def among.framed(ps: Pts(), +h: Nt.Home, +all: Bls(), i: J.Among(ps, h, all), +o: Tr(H.Parts.are_framed(ps))) -> Tr(H.Blocks.are_framed(all, h, all)):
  match ps:
    case Nil{}:
      Empty.absurd(Tr(H.Blocks.are_framed(all, h, all)), i)
    case Con{Fs.Part{+g, +bs}, +rest}:
      match i:
        case Inl{x}:
          (e, q) = x
          %e : Tr(H.Blocks.are_framed(all, _, all))
          %q : Tr(H.Blocks.are_framed(_, g, _))
          K.and.l(H.Blocks.are_framed(bs, g, bs), H.Parts.are_framed(rest), o)
        case Inr{j}:
          among.framed(rest, h, all, j, K.and.r(H.Blocks.are_framed(bs, g, bs), H.Parts.are_framed(rest), o))

# the values as of g, when f holds n more than the one that it waits for
def Bound(+as: Atoms(), +n: Nat) -> Data:
  K.P2(Tr(H.Atoms.are_early(as)), Tr(H.Atoms.are_below(as, 1n+n)))

def holds.at(+x: Fl.Block, +f: Nt.Fn, +g: Nt.Fn, +as: Atoms(), +n: Nat, +all: Bls(), e: {Ta.Start(x) == Some{Gb.Hoist{f, g, as}} : Hm()}, o: Tr(H.Frame.holds(Some{x}, n)), l: Tr(Ta.Is.last(Ta.Size(x), Ta.All(all), f, g, as))) -> Bound(as, n):
  Ta.start.is(x, z => @o: Tr(H.Frame.holds(Some{z}, n)) -> @l: Tr(Ta.Is.last(Ta.Size(z), Ta.All(all), f, g, as)) -> Bound(as, n), f, g, as, e,
    +m => +c => o1 => l1 => last.split(1n+n, f, g, as, all, (%K.eq.nat(m, 1n+n, o1) : Tr(Ta.Is.last(_, Ta.All(all), f, g, as)); l1)))(o, l)

def own.held(z: Bool, +f: Nt.Fn, +n: Nat, +h: Nt.Home, +all: Bls(), +q: {H.Fn.is_rt(f) == z : Bool}, +i: K.P2(Tr(Fs.Blocks.are_of(all, h, 0n)), Tr(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{})))), +x: Gb.Hoist, +s: {Get(H.Home.hoists(all), f) == Some{x} : Hm()}, e: Tr(Bool.or(z, Bool.and(H.Fn.is_of(f, h), H.Frame.holds(Fl.Block.find(all, f), n))))) -> Tr(H.Frame.holds(Fl.Block.find(all, f), n)):
  match z:
    case True{}:
      K.none.some(Gb.Hoist, Tr(H.Frame.holds(Fl.Block.find(all, f), n)), x, (%get.rt(f, all, h, q, i) : {_ == Some{x} : Hm()}; s))
    case False{}:
      K.and.r(H.Fn.is_of(f, h), H.Frame.holds(Fl.Block.find(all, f), n), e)

def bound.of(+f: Nt.Fn, +n: Nat, +h: Nt.Home, +all: Bls(), +f0: Nt.Fn, +g: Nt.Fn, +as: Atoms(), +u: Tr(H.Blocks.are_framed(all, h, all)), +o: Tr(H.Frame.holds(Fl.Block.find(all, f), n)), w: K.P2({f0 == f : Nt.Fn}, Ta.Entry(all, Ta.All(all), Gb.Hoist{f0, g, as}))) -> Bound(as, n):
  (+e, r) = w
  (+b, r1) = r
  (+q, r2) = r1
  (+s, +l) = r2
  holds.at(b, f0, g, as, n, all, s, (%q : Tr(H.Frame.holds(_, n)); (%Equal.sym(Nt.Fn, f0, f, e) : Tr(H.Frame.holds(Fl.Block.find(all, _), n)); o)), l)

# LAW: g takes no value that f waits for, and none that f has not
def push.bound(+ps: Pts(), +f: Nt.Fn, +n: Nat, +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), w: Where(ps, h, all, t), +o: Tr(Fs.Parts.are_named(ps)), +r: Tr(H.Parts.are_framed(ps)), +e: Tr(H.Push.is_framed(f, n, h, all)), +f0: Nt.Fn, +g: Nt.Fn, +as: Atoms(), +s: {Get(t, f) == Some{Gb.Hoist{f0, g, as}} : Hm()}) -> Bound(as, n):
  match w:
    case Inl{x}:
      (_, b) = x
      K.none.some(Gb.Hoist, Bound(as, n), Gb.Hoist{f0, g, as}, (%St.get.none(f) : {_ == Some{Gb.Hoist{f0, g, as}} : Hm()}; (%b : {Get(_, f) == Some{Gb.Hoist{f0, g, as}} : Hm()}; s)))
    case Inr{x}:
      (+i, +b) = x
      +s1 = {(%b : {Get(_, f) == Some{Gb.Hoist{f0, g, as}} : Hm()}; s) : {Get(H.Home.hoists(all), f) == Some{Gb.Hoist{f0, g, as}} : Hm()}}
      +k = Jb.among.of(ps, h, all, i, o)
      bound.of(f, n, h, all, f0, g, as, among.framed(ps, h, all, i, r), own.held(H.Fn.is_rt(f), f, n, h, all, {==}, k, Gb.Hoist{f0, g, as}, s1, e), Ta.entry(all, h, K.p2.fst(Tr(Fs.Blocks.are_of(all, h, 0n)), Tr(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))), k), f, Gb.Hoist{f0, g, as}, s1))
