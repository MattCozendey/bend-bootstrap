# frames in time: the block of a name
# ===================================
#
# What a step of the run with both versions finds (hoist_both.bend). Under a name of p it finds the block of p, or that with the code of
# the new one. Under the new name of a frame that has an entry it finds the block without its first push.

import Base
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/same.bend as Same
import ../../../../Compiler/Drive/proofs/prog_find.bend as P
import ../../../../Compiler/Drive/proofs/run_blocks.bend as Rb
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/join_blocks.bend as Jb
import ../../../../Compiler/Select/proofs/join_spec.bend as J
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../group.bend as Gb
import ./hoist_spec.bend as H
import ./hoist_both.bend as Hb
import ./hoist_table.bend as Ta
import ./hoist_stay.bend as Sy
import ./hoist_enter.bend as E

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

def Look(bs: Bls(), +f: Nt.Fn) -> May():
  Fl.Block.find(bs, f)

# One block
# ---------

# y is x, or x with the code of the new block
def Alike(+t: Gb.Hoists(), +x: Fl.Block, +y: Fl.Block) -> Data:
  Either<&2, &2, {x == y : Fl.Block}, Sigma<&2, &2, Nt.Fn, +f => Sigma<&2, &2, Fl.Way, +w => Sigma<&2, &2, Nat, +n => Sigma<&2, &2, Fl.Code, +c =>
    K.P2({x == Fl.Block{f, w, n, c} : Fl.Block}, {y == Fl.Block{f, w, n, Gb.Code.hoist(c, t)} : Fl.Block})>>>>>

def Alikes(+t: Gb.Hoists(), a: May(), b: May()) -> Data:
  match a b:
    case None{} None{}:
      Unit
    case Some{+x} Some{+y}:
      Alike(t, x, y)
    case _ _:
      Empty

def Number(e: Gb.Early) -> Nat:
  match e:
    case Gb.Early.none{}:
      0n
    case Gb.Early.frame{}:
      1n
    case Gb.Early.block{}:
      2n

# the kind of a block, from its entry m, and from z: whether its code does anything
def Kinds(m: Hm(), z: Bool) -> Gb.Early:
  Bool.pick(Unit -> Gb.Early, Maybe.is_some(&2, Gb.Hoist, m), u => Gb.Early.frame{}, u => Bool.pick(Gb.Early, z, Gb.Early.block{}, Gb.Early.none{}))(Unit{})

def kind.none(m: Hm(), z: Bool, h: {Kinds(m, z) == Gb.Early.block{} : Gb.Early}) -> {m == None{} : Hm()}:
  match m z:
    case None{} _:
      {==}
    case Some{+x} _:
      K.zero.succ({Some{x} == None{} : Hm()}, 0n, Equal.cong(Gb.Early, Nat, e => Nat.sub(Number(e), 1n), Gb.Early.frame{}, Gb.Early.block{}, h))

def enter.if(e: Gb.Early, +f: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code, +t: Gb.Hoists(), +q: {Gb.Block.early(Fl.Block{f, w, n, c}, t) == e : Gb.Early}) -> Alike(t, Fl.Block{f, w, n, c}, Hb.Block.enter(e, Fl.Block{f, w, n, c}, t)):
  match e:
    case Gb.Early.none{}:
      Inl{{==}}
    case Gb.Early.frame{}:
      Inl{{==}}
    case Gb.Early.block{}:
      Inr{(f, (w, (n, (c, ({==}, Equal.cong(Fl.Block, Fl.Block, z => Hb.Block.as(f, z), Gb.Block.hoist(Fl.Block{f, w, n, c}, t), Fl.Block{Gb.Fn.early(f), w, n, Gb.Code.hoist(c, t)},
        Sy.block.none(f, w, n, c, t, kind.none(Gb.Hoists.get(t, f), Gb.Code.does(c, t), q))))))))}

def enter.pair(c: Fl.Block, +t: Gb.Hoists()) -> Alike(t, c, Hb.Block.enter(Gb.Block.early(c, t), c, t)):
  match c:
    case Fl.Block{+f, +w, +n, +d}:
      enter.if(Gb.Block.early(Fl.Block{f, w, n, d}, t), f, w, n, d, t, {==})

def as.name(+f: Nt.Fn, b: Fl.Block) -> {Jb.Name.of(Hb.Block.as(f, b)) == f : Nt.Fn}:
  match b:
    case Fl.Block{_, _, _, _}:
      {==}

def enter.name(e: Gb.Early, c: Fl.Block, +t: Gb.Hoists()) -> {Jb.Name.of(Hb.Block.enter(e, c, t)) == Jb.Name.of(c) : Nt.Fn}:
  match e c:
    case Gb.Early.none{} Fl.Block{+f, +w, +n, +d}:
      {==}
    case Gb.Early.frame{} Fl.Block{+f, +w, +n, +d}:
      {==}
    case Gb.Early.block{} Fl.Block{+f, +w, +n, +d}:
      as.name(f, Gb.Block.hoist(Fl.Block{f, w, n, d}, t))

# The blocks of a home under their own names
# ------------------------------------------

def pairs.if(z: Bool, +t: Gb.Hoists(), +x: Fl.Block, +y: Fl.Block, +a: May(), +b: May(), p: Alike(t, x, y), r: Alikes(t, a, b)) -> Alikes(t, Fl.Block.find.if(z, x, u => a), Fl.Block.find.if(z, y, u => b)):
  match z:
    case True{}:
      p
    case False{}:
      r

def enter.find(cs: Bls(), +t: Gb.Hoists(), +f: Nt.Fn) -> Alikes(t, Look(cs, f), Look(Hb.Blocks.enter(cs, t), f)):
  match cs:
    case Nil{}:
      Unit{}
    case Con{+c, +rest}:
      +y = Hb.Block.enter(Gb.Block.early(c, t), c, t)
      %Jb.is.same(c, y, f, Equal.sym(Nt.Fn, Jb.Name.of(y), Jb.Name.of(c), enter.name(Gb.Block.early(c, t), c, t))) :
        Alikes(t, Fl.Block.find.if(Fl.Block.is_at(c, f), c, u => Look(rest, f)), Fl.Block.find.if(_, y, u => Look(Hb.Blocks.enter(rest, t), f)))
      pairs.if(Fl.Block.is_at(c, f), t, c, y, Look(rest, f), Look(Hb.Blocks.enter(rest, t), f), enter.pair(c, t), enter.find(rest, t, f))

def pairs.same(m: May(), +t: Gb.Hoists()) -> Alikes(t, m, m):
  match m:
    case None{}:
      Unit{}
    case Some{+x}:
      Inl{{==}}

def home.find(go: Bool, +bs: Bls(), +f: Nt.Fn) -> Alikes(H.Home.hoists(bs), Look(bs, f), Look(Hb.Home.enter(go, bs), f)):
  match go:
    case True{}:
      enter.find(bs, H.Home.hoists(bs), f)
    case False{}:
      pairs.same(Look(bs, f), H.Home.hoists(bs))

def pairs.none(b: May(), +t: Gb.Hoists(), h: Alikes(t, None{}, b)) -> {b == None{} : May()}:
  match b:
    case None{}:
      {==}
    case Some{+y}:
      Empty.absurd({Some{y} == None{} : May()}, h)

def home.none(+go: Bool, +bs: Bls(), +f: Nt.Fn, +e: {Look(bs, f) == None{} : May()}) -> {Look(Hb.Home.enter(go, bs), f) == None{} : May()}:
  pairs.none(Look(Hb.Home.enter(go, bs), f), H.Home.hoists(bs), (%e : Alikes(H.Home.hoists(bs), _, Look(Hb.Home.enter(go, bs), f)); home.find(go, bs, f)))

# The new names of a home
# -----------------------

def hoist.name(b: Fl.Block, +t: Gb.Hoists()) -> {Jb.Name.of(Gb.Block.hoist(b, t)) == Gb.Fn.early(Jb.Name.of(b)) : Nt.Fn}:
  match b:
    case Fl.Block{_, _, _, _}:
      {==}

def early.of(f: Nt.Fn, +g: Nt.Home) -> {H.Fn.is_of(Gb.Fn.early(f), g) == H.Fn.is_of(f, g) : Bool}:
  match f:
    case Nt.Fn.def{_, _, _}:
      {==}
    case Nt.Fn.rt{_}:
      {==}

# a home has no block of another one
def none.if(z: Bool, +c: Fl.Block, +r: May(), +f: Nt.Fn, +g: Nt.Home, +q: {Fl.Block.is_at(c, f) == z : Bool}, +o: Tr(H.Fn.is_of(Jb.Name.of(c), g)), +n: {H.Fn.is_of(f, g) == False{} : Bool}, e: {r == None{} : May()}) -> {Fl.Block.find.if(z, c, u => r) == None{} : May()}:
  match z:
    case False{}:
      e
    case True{}:
      K.ft({Some{c} == None{} : May()}, Equal.trans(Bool, True{}, H.Fn.is_of(f, g), False{}, Equal.sym(Bool, H.Fn.is_of(f, g), True{}, (%Jb.at.name(c, f, q) : Tr(H.Fn.is_of(_, g)); o)), n))

def name.of(+c: Fl.Block, +g: Nt.Home, +u: Nat, +r: Tr(Bool.not(Nt.Home.is_eq(g, Nt.Home.rt{}))), o: Tr(Fl.Block.is_at(c, Nt.Home.fn(g, u)))) -> Tr(H.Fn.is_of(Jb.Name.of(c), g)):
  %Equal.sym(Nt.Fn, Jb.Name.of(c), Nt.Home.fn(g, u), Jb.at.name(c, Nt.Home.fn(g, u), o)) : Tr(H.Fn.is_of(_, g))
  E.is_of.fn(g, u, r)

def other.none(cs: Bls(), +g: Nt.Home, +u: Nat, +f: Nt.Fn, +o: Tr(Fs.Blocks.are_of(cs, g, u)), +r: Tr(Bool.not(Nt.Home.is_eq(g, Nt.Home.rt{}))), +n: {H.Fn.is_of(f, g) == False{} : Bool}) -> {Look(cs, f) == None{} : May()}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      none.if(Fl.Block.is_at(c, f), c, Look(rest, f), f, g, {==}, name.of(c, g, u, r, K.and.l(Fl.Block.is_at(c, Nt.Home.fn(g, u)), Fs.Blocks.are_of(rest, g, 1n+u), o)), n,
        other.none(rest, g, 1n+u, f, K.and.r(Fl.Block.is_at(c, Nt.Home.fn(g, u)), Fs.Blocks.are_of(rest, g, 1n+u), o), r, n))

def add.cases(e: Gb.Early, +c: Fl.Block, +t: Gb.Hoists(), +l: Bls(), +f: Nt.Fn, i: {Look(l, f) == None{} : May()}, j: {Look(Con{Gb.Block.hoist(c, t), l}, f) == None{} : May()}) -> {Look(Gb.Blocks.add(e, c, t, l), f) == None{} : May()}:
  match e:
    case Gb.Early.none{}:
      i
    case Gb.Early.frame{}:
      j
    case Gb.Early.block{}:
      j

def add.none(e: Gb.Early, +c: Fl.Block, +t: Gb.Hoists(), +l: Bls(), +f: Nt.Fn, +g: Nt.Home, +o: Tr(H.Fn.is_of(Jb.Name.of(c), g)), +n: {H.Fn.is_of(f, g) == False{} : Bool}, +i: {Look(l, f) == None{} : May()}) -> {Look(Gb.Blocks.add(e, c, t, l), f) == None{} : May()}:
  +y = Gb.Block.hoist(c, t)
  +oy = {(%Equal.sym(Nt.Fn, Jb.Name.of(y), Gb.Fn.early(Jb.Name.of(c)), hoist.name(c, t)) : Tr(H.Fn.is_of(_, g)); Equal.trans(Bool, H.Fn.is_of(Gb.Fn.early(Jb.Name.of(c)), g), H.Fn.is_of(Jb.Name.of(c), g), True{}, early.of(Jb.Name.of(c), g), o)) : Tr(H.Fn.is_of(Jb.Name.of(y), g))}
  add.cases(e, c, t, l, f, i, none.if(Fl.Block.is_at(y, f), y, Look(l, f), f, g, {==}, oy, n, i))

def news.none(cs: Bls(), +t: Gb.Hoists(), +g: Nt.Home, +u: Nat, +f: Nt.Fn, +o: Tr(Fs.Blocks.are_of(cs, g, u)), +r: Tr(Bool.not(Nt.Home.is_eq(g, Nt.Home.rt{}))), +n: {H.Fn.is_of(f, g) == False{} : Bool}) -> {Look(Gb.Blocks.early(cs, t), f) == None{} : May()}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      add.none(Gb.Block.early(c, t), c, t, Gb.Blocks.early(rest, t), f, g, name.of(c, g, u, r, K.and.l(Fl.Block.is_at(c, Nt.Home.fn(g, u)), Fs.Blocks.are_of(rest, g, 1n+u), o)), n,
        news.none(rest, t, g, 1n+u, f, K.and.r(Fl.Block.is_at(c, Nt.Home.fn(g, u)), Fs.Blocks.are_of(rest, g, 1n+u), o), r, n))

# all blocks of a home in the other run
def Both(+go: Bool, +bs: Bls()) -> Bls():
  List.append(&2, Fl.Block, Hb.Home.enter(go, bs), Gb.Blocks.early(bs, H.Home.hoists(bs)))

def both.none(+go: Bool, +bs: Bls(), +g: Nt.Home, +f: Nt.Fn, +o: Tr(Fs.Blocks.are_of(bs, g, 0n)), +r: Tr(Bool.not(Nt.Home.is_eq(g, Nt.Home.rt{}))), +n: {H.Fn.is_of(f, g) == False{} : Bool}) -> {Look(Both(go, bs), f) == None{} : May()}:
  Equal.trans(May(), Look(Both(go, bs), f), Look(Gb.Blocks.early(bs, H.Home.hoists(bs)), f), None{}, P.find.skip(Hb.Home.enter(go, bs), Gb.Blocks.early(bs, H.Home.hoists(bs)), f, home.none(go, bs, f, other.none(bs, g, 0n, f, o, r, n))),
    news.none(bs, H.Home.hoists(bs), g, 0n, f, o, r, n))

# The parts under their own names
# -------------------------------

def framed.if(z: Bool, +c: Fl.Block, +rest: Bls(), +h: Nt.Home, +all: Bls(), +f: Nt.Fn, +x: Fl.Block, +o: Tr(H.Blocks.are_framed(Con{c, rest}, h, all)), e: {Fl.Block.find.if(z, c, u => Look(rest, f)) == Some{x} : May()}, ih: @e: {Look(rest, f) == Some{x} : May()} -> Tr(H.Block.is_framed(x, h, all))) -> Tr(H.Block.is_framed(x, h, all)):
  match z:
    case False{}:
      ih(e)
    case True{}:
      %K.some.inj(Fl.Block, c, x, e) : Tr(H.Block.is_framed(_, h, all))
      K.and.l(H.Block.is_framed(c, h, all), H.Blocks.are_framed(rest, h, all), o)

def find.framed(cs: Bls(), +h: Nt.Home, +all: Bls(), +f: Nt.Fn, +x: Fl.Block, +o: Tr(H.Blocks.are_framed(cs, h, all)), +e: {Look(cs, f) == Some{x} : May()}) -> Tr(H.Block.is_framed(x, h, all)):
  match cs:
    case Nil{}:
      K.none.some(Fl.Block, Tr(H.Block.is_framed(x, h, all)), x, e)
    case Con{+c, +rest}:
      framed.if(Fl.Block.is_at(c, f), c, rest, h, all, f, x, o, e, e2 => find.framed(rest, h, all, f, x, K.and.r(H.Block.is_framed(c, h, all), H.Blocks.are_framed(rest, h, all), o), e2))

# a block that stays
def still.same(x: Fl.Block, +ps: Pts()) -> E.Still(ps, x, x):
  match x:
    case Fl.Block{+f, +w, +n, +c}:
      (f, (w, (n, (c, (Nt.Home.rt{}, (Nil{}, (Sy.E(), (Inl{{==}}, ({==}, (%Equal.sym(Fl.Code, Gb.Code.hoist(c, Sy.E()), c, Sy.code.empty(c)) : {Fl.Block{f, w, n, c} == Fl.Block{f, w, n, _} : Fl.Block}; {==}))))))))))

def still.pair(+ps: Pts(), +h: Nt.Home, +all: Bls(), +x: Fl.Block, +y: Fl.Block, +i: J.Among(ps, h, all), +o: Tr(H.Block.is_framed(x, h, all)), p: Alike(H.Home.hoists(all), x, y)) -> E.Still(ps, x, y):
  match p:
    case Inl{e}:
      %e : E.Still(ps, x, _)
      still.same(x, ps)
    case Inr{Tuple{+f, Tuple{+w, Tuple{+n, Tuple{+c, Tuple{+a, +b}}}}}}:
      (f, (w, (n, (c, (h, (all, (H.Home.hoists(all), (Inr{((i, {==}), (%a : Tr(H.Block.is_framed(_, h, all)); o))}, (a, b)))))))))

def go.up(+q: Fs.Part, +ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists(), +c: Fl.Code, g: E.Go(ps, h, all, t, c)) -> E.Go(Con{q, ps}, h, all, t, c):
  match q g:
    case Fs.Part{_, _} Inl{e}:
      Inl{e}
    case Fs.Part{_, _} Inr{Tuple{Tuple{i, e}, o}}:
      Inr{((Inr{i}, e), o)}

def still.up(+q: Fs.Part, +ps: Pts(), +x: Fl.Block, +y: Fl.Block, s: E.Still(ps, x, y)) -> E.Still(Con{q, ps}, x, y):
  (+f, s1) = s
  (+w, s2) = s1
  (+n, s3) = s2
  (+c, s4) = s3
  (+h, s5) = s4
  (+all, s6) = s5
  (+t, s7) = s6
  (g, e) = s7
  (f, (w, (n, (c, (h, (all, (t, (go.up(q, ps, h, all, t, c, g), e))))))))

def entered.up(+q: Fs.Part, +ps: Pts(), a: May(), b: May(), h: E.Entered(ps, a, b)) -> E.Entered(Con{q, ps}, a, b):
  match a b:
    case None{} _:
      Unit{}
    case Some{+x} Some{+y}:
      still.up(q, ps, x, y, h)
    case Some{+x} None{}:
      Empty.absurd(E.Entered(Con{q, ps}, Some{x}, None{}), h)

# the home of a block that the parts have
def Owns(+ps: Pts(), +f: Nt.Fn) -> Data:
  Sigma<&2, &2, Nt.Home, +h => K.P2(Tr(H.Fn.is_of(f, h)), Tr(Fs.Parts.has(ps, h)))>

def own.up(+g: Nt.Home, +bs: Bls(), +rest: Pts(), +f: Nt.Fn, w: Owns(rest, f)) -> Owns(Con{Fs.Part{g, bs}, rest}, f):
  (+h, w1) = w
  (o, i) = w1
  (h, (o, (%Equal.sym(Bool, Fs.Parts.has(rest, h), True{}, i) : Tr(Bool.or(Nt.Home.is_eq(g, h), _)); K.or.t(Nt.Home.is_eq(g, h)))))

def own.if(m: May(), +g: Nt.Home, +bs: Bls(), +rest: Pts(), +f: Nt.Fn, +x: Fl.Block, +q: {Look(bs, f) == m : May()}, +o: Tr(Fs.Blocks.are_of(bs, g, 0n)), +r: Tr(Bool.not(Nt.Home.is_eq(g, Nt.Home.rt{}))), e: {P.Find.or(m, Look(Fs.Parts.blocks(rest), f)) == Some{x} : May()},
  ih: @e: {Look(Fs.Parts.blocks(rest), f) == Some{x} : May()} -> Owns(rest, f)) -> Owns(Con{Fs.Part{g, bs}, rest}, f):
  match m:
    case None{}:
      own.up(g, bs, rest, f, ih(e))
    case Some{+y}:
      (g, (E.found.of(bs, g, 0n, f, y, o, r, q), (%Equal.sym(Bool, Nt.Home.is_eq(g, g), True{}, Same.home.refl(g)) : Tr(Bool.or(_, Fs.Parts.has(rest, g))); {==})))

def own.of(ps: Pts(), +f: Nt.Fn, +x: Fl.Block, +n: Tr(Fs.Parts.are_named(ps)), +e: {Look(Fs.Parts.blocks(ps), f) == Some{x} : May()}) -> Owns(ps, f):
  match ps:
    case Nil{}:
      K.none.some(Fl.Block, Owns(Nil{}, f), x, e)
    case Con{Fs.Part{+g, +bs}, +rest}:
      own.if(Look(bs, f), g, bs, rest, f, x, {==}, Jb.named.of(g, bs, rest, n), Jb.named.rt(g, bs, rest, n), (%P.find.append(bs, Fs.Parts.blocks(rest), f) : {_ == Some{x} : May()}; e), e2 => own.of(rest, f, x, Jb.named.rest(g, bs, rest, n), e2))

def own.not(+g: Nt.Home, +bs: Bls(), +rest: Pts(), +f: Nt.Fn, +n: Tr(Fs.Parts.are_named(Con{Fs.Part{g, bs}, rest})), w: Owns(rest, f)) -> {H.Fn.is_of(f, g) == False{} : Bool}:
  (+h, w1) = w
  (+o, +i) = w1
  E.at.if(H.Fn.is_of(f, g), g, bs, rest, f, h, {==}, o, Jb.named.new(g, bs, rest, n), i)

# one part, then the others. m and k: what p and the other run find in it
def later(a: May(), +go: Bool, +g: Nt.Home, +bs: Bls(), +rest: Pts(), +f: Nt.Fn, +b: May(), +n: Tr(Fs.Parts.are_named(Con{Fs.Part{g, bs}, rest})), +q: {Look(Fs.Parts.blocks(rest), f) == a : May()}, r: E.Entered(rest, a, b)) -> E.Entered(Con{Fs.Part{g, bs}, rest}, a, P.Find.or(Look(Both(go, bs), f), b)):
  match a:
    case None{}:
      Unit{}
    case Some{+x}:
      %Equal.sym(May(), Look(Both(go, bs), f), None{}, both.none(go, bs, g, f, Jb.named.of(g, bs, rest, n), Jb.named.rt(g, bs, rest, n), own.not(g, bs, rest, f, n, own.of(rest, f, x, Jb.named.rest(g, bs, rest, n), q)))) : E.Entered(Con{Fs.Part{g, bs}, rest}, Some{x}, P.Find.or(_, b))
      entered.up(Fs.Part{g, bs}, rest, Some{x}, b, r)

def here(k: May(), +g: Nt.Home, +bs: Bls(), +rest: Pts(), +l: May(), +b: May(), +x: Fl.Block, +o: Tr(H.Block.is_framed(x, g, bs)), p: Alikes(H.Home.hoists(bs), Some{x}, k)) -> E.Entered(Con{Fs.Part{g, bs}, rest}, Some{x}, P.Find.or(P.Find.or(k, l), b)):
  match k:
    case None{}:
      Empty.absurd(E.Entered(Con{Fs.Part{g, bs}, rest}, Some{x}, P.Find.or(P.Find.or(None{}, l), b)), p)
    case Some{+y}:
      still.pair(Con{Fs.Part{g, bs}, rest}, g, bs, x, y, Inl{({==}, {==})}, o, p)

def part.or(m: May(), +go: Bool, +g: Nt.Home, +bs: Bls(), +rest: Pts(), +f: Nt.Fn, +b: May(), +n: Tr(Fs.Parts.are_named(Con{Fs.Part{g, bs}, rest})), +e: {Look(bs, f) == m : May()}, +o: Tr(H.Blocks.are_framed(bs, g, bs)), r: E.Entered(rest, Look(Fs.Parts.blocks(rest), f), b)) ->
  E.Entered(Con{Fs.Part{g, bs}, rest}, P.Find.or(m, Look(Fs.Parts.blocks(rest), f)), P.Find.or(Look(Both(go, bs), f), b)):
  match m:
    case None{}:
      later(Look(Fs.Parts.blocks(rest), f), go, g, bs, rest, f, b, n, {==}, r)
    case Some{+x}:
      +l = Gb.Blocks.early(bs, H.Home.hoists(bs))
      %Equal.sym(May(), Look(Both(go, bs), f), P.Find.or(Look(Hb.Home.enter(go, bs), f), Look(l, f)), P.find.append(Hb.Home.enter(go, bs), l, f)) : E.Entered(Con{Fs.Part{g, bs}, rest}, Some{x}, P.Find.or(_, b))
      here(Look(Hb.Home.enter(go, bs), f), g, bs, rest, Look(l, f), b, x, find.framed(bs, g, bs, f, x, o, e), (%e : Alikes(H.Home.hoists(bs), _, Look(Hb.Home.enter(go, bs), f)); home.find(go, bs, f)))

def parts.pairs(ps: Pts(), +go: Bool, +f: Nt.Fn, +n: Tr(Fs.Parts.are_named(ps)), +o: Tr(H.Parts.are_framed(ps))) -> E.Entered(ps, Look(Fs.Parts.blocks(ps), f), Look(Fs.Parts.blocks(Hb.Parts.enter(ps, go)), f)):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Fs.Part{+g, +bs}, +rest}:
      +q = {Con{Fs.Part{g, bs}, rest} : Pts()}
      +a = Fs.Parts.blocks(rest)
      +b = Fs.Parts.blocks(Hb.Parts.enter(rest, go))
      %Equal.sym(May(), Look(List.append(&2, Fl.Block, bs, a), f), P.Find.or(Look(bs, f), Look(a, f)), P.find.append(bs, a, f)) : E.Entered(q, _, Look(List.append(&2, Fl.Block, Both(go, bs), b), f))
      %Equal.sym(May(), Look(List.append(&2, Fl.Block, Both(go, bs), b), f), P.Find.or(Look(Both(go, bs), f), Look(b, f)), P.find.append(Both(go, bs), b, f)) : E.Entered(q, P.Find.or(Look(bs, f), Look(a, f)), _)
      part.or(Look(bs, f), go, g, bs, rest, f, Look(b, f), n, {==}, K.and.l(H.Blocks.are_framed(bs, g, bs), H.Parts.are_framed(rest), o), parts.pairs(rest, go, f, Jb.named.rest(g, bs, rest, n), K.and.r(H.Blocks.are_framed(bs, g, bs), H.Parts.are_framed(rest), o)))

# The blocks before the parts
# ---------------------------

def pre.if(z: Bool, +c: Fl.Block, +ps: Pts(), +a: May(), +b: May(), r: E.Entered(ps, a, b)) -> E.Entered(ps, Fl.Block.find.if(z, c, u => a), Fl.Block.find.if(z, c, u => b)):
  match z:
    case False{}:
      r
    case True{}:
      still.same(c, ps)

def pre.app(cs: Bls(), +xs: Bls(), +ys: Bls(), +ps: Pts(), +f: Nt.Fn, r: E.Entered(ps, Look(xs, f), Look(ys, f))) -> E.Entered(ps, Look(List.append(&2, Fl.Block, cs, xs), f), Look(List.append(&2, Fl.Block, cs, ys), f)):
  match cs:
    case Nil{}:
      r
    case Con{+c, +rest}:
      pre.if(Fl.Block.is_at(c, f), c, ps, Look(List.append(&2, Fl.Block, rest, xs), f), Look(List.append(&2, Fl.Block, rest, ys), f), pre.app(rest, xs, ys, ps, f, r))

# LAW: the blocks of p and of the other run, for each name of p
def entered(+go: Bool, +st: Bls(), +ps: Pts(), +f: Nt.Fn, +n: Tr(Fs.Parts.are_named(ps)), +o: Tr(H.Parts.are_framed(ps))) -> E.Entered(ps, Look(H.Old(Fs.Prog{st, ps}), f), Look(Hb.New(Fs.Prog{st, ps}, go), f)):
  +a = Fs.Parts.blocks(ps)
  +b = Fs.Parts.blocks(Hb.Parts.enter(ps, go))
  +a1 = List.append(&2, Fl.Block, st, a)
  +b1 = List.append(&2, Fl.Block, st, b)
  +a2 = {Con{Fl.Rt.thunk(), a1} : Bls()}
  +b2 = {Con{Fl.Rt.thunk(), b1} : Bls()}
  pre.app(Fl.Rt.blocks(), List.append(&2, Fl.Block, Fl.Rt.lists(), a2), List.append(&2, Fl.Block, Fl.Rt.lists(), b2), ps, f,
    pre.app(Fl.Rt.lists(), a2, b2, ps, f, pre.app([Fl.Rt.thunk()], a1, b1, ps, f, pre.app(st, a, b, ps, f, parts.pairs(ps, go, f, n, o)))))
