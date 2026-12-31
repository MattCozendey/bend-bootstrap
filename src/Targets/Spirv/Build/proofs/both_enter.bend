# frames in time: the blocks that a step enters, in both programs
# ===============================================================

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
import ./hoist_stay.bend as Sy
import ./hoist_enter.bend as E
import ./both_find.bend as F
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

def O(+st: Bls(), +ps: Pts()) -> Bls():
  H.Old(Fs.Prog{st, ps})

def N(+st: Bls(), +ps: Pts()) -> Bls():
  H.New(Fs.Prog{st, ps})

def Good(+st: Bls(), +ps: Pts()) -> Data:
  K.P2(K.P2(Tr(Fs.Prog.is_ok(Fs.Prog{st, ps})), Tr(H.Prog.is_framed(Fs.Prog{st, ps}))), Tr(B.Parts.are_few(ps)))

def good.ok(+st: Bls(), +ps: Pts(), g: Good(st, ps)) -> Tr(Fs.Prog.is_ok(Fs.Prog{st, ps})):
  match g:
    case Tuple{Tuple{a, _}, _}:
      a

def good.framed(+st: Bls(), +ps: Pts(), g: Good(st, ps)) -> Tr(H.Prog.is_framed(Fs.Prog{st, ps})):
  match g:
    case Tuple{Tuple{_, a}, _}:
      a

def good.few(+st: Bls(), +ps: Pts(), g: Good(st, ps)) -> Tr(B.Parts.are_few(ps)):
  match g:
    case Tuple{_, a}:
      a

def named(+st: Bls(), +ps: Pts(), +g: Good(st, ps)) -> Tr(Fs.Parts.are_named(ps)):
  Jb.ok.parts(st, ps, O(st, ps), good.ok(st, ps, g))

def framed(+st: Bls(), +ps: Pts(), +g: Good(st, ps)) -> Tr(H.Parts.are_framed(ps)):
  K.and.r(H.Blocks.are_framed(st, Nt.Home.rt{}, st), H.Parts.are_framed(ps), good.framed(st, ps, g))

# The blocks before the homes
# ---------------------------

def Rts(cs: Bls()) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{+b, rest}:
      Bool.and(H.Fn.is_rt(Jb.Name.of(b)), Rts(rest))

def rts.if(z: Bool, +c: Fl.Block, +ps: Pts(), +f: Nt.Fn, +all: Bls(), +a: May(), +b: May(), +q: {Fl.Block.is_at(c, f) == z : Bool}, +n: Tr(H.Fn.is_rt(Jb.Name.of(c))), +o: Tr(H.Block.is_framed(c, Nt.Home.rt{}, all)), r: F.Twins(ps, f, a, b)) -> F.Twins(ps, f, Fl.Block.find.if(z, c, u => a), Fl.Block.find.if(z, c, u => b)):
  match z:
    case False{}:
      r
    case True{}:
      ({==}, Inl{(all, (o, (%Jb.at.name(c, f, q) : Tr(H.Fn.is_rt(_)); n)))})

def rts.app(cs: Bls(), +xs: Bls(), +ys: Bls(), +ps: Pts(), +f: Nt.Fn, +all: Bls(), +n: Tr(Rts(cs)), +o: Tr(H.Blocks.are_framed(cs, Nt.Home.rt{}, all)), r: F.Twins(ps, f, Fl.Block.find(xs, f), Fl.Block.find(ys, f))) -> F.Twins(ps, f, Fl.Block.find(List.append(&2, Fl.Block, cs, xs), f), Fl.Block.find(List.append(&2, Fl.Block, cs, ys), f)):
  match cs:
    case Nil{}:
      r
    case Con{+c, +rest}:
      rts.if(Fl.Block.is_at(c, f), c, ps, f, all, Fl.Block.find(List.append(&2, Fl.Block, rest, xs), f), Fl.Block.find(List.append(&2, Fl.Block, rest, ys), f), {==}, K.and.l(H.Fn.is_rt(Jb.Name.of(c)), Rts(rest), n), K.and.l(H.Block.is_framed(c, Nt.Home.rt{}, all), H.Blocks.are_framed(rest, Nt.Home.rt{}, all), o),
        rts.app(rest, xs, ys, ps, f, all, K.and.r(H.Fn.is_rt(Jb.Name.of(c)), Rts(rest), n), K.and.r(H.Block.is_framed(c, Nt.Home.rt{}, all), H.Blocks.are_framed(rest, Nt.Home.rt{}, all), o), r))

def rts.of(cs: Bls(), +u: Nat, +n: Tr(Fs.Blocks.are_of(cs, Nt.Home.rt{}, u))) -> Tr(Rts(cs)):
  match cs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      K.and.i(H.Fn.is_rt(Jb.Name.of(b)), Rts(rest), (%Equal.sym(Nt.Fn, Jb.Name.of(b), Nt.Fn.rt{u}, Jb.at.name(b, Nt.Fn.rt{u}, K.and.l(Fl.Block.is_at(b, Nt.Fn.rt{u}), Fs.Blocks.are_of(rest, Nt.Home.rt{}, 1n+u), n))) : Tr(H.Fn.is_rt(_)); {==}),
        rts.of(rest, 1n+u, K.and.r(Fl.Block.is_at(b, Nt.Fn.rt{u}), Fs.Blocks.are_of(rest, Nt.Home.rt{}, 1n+u), n)))

# a name of a home is none of these
def rt.ne(a: Nt.Fn, h: Nt.Home, +u: Nat, r: Tr(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))), n: Tr(H.Fn.is_rt(a))) -> {Nt.Fn.is_eq(a, Nt.Home.fn(h, u)) == False{} : Bool}:
  match a h:
    case Nt.Fn.rt{+i} Nt.Home.def{+s, +k}:
      {==}
    case Nt.Fn.rt{+i} Nt.Home.rt{}:
      K.ff({Nt.Fn.is_eq(Nt.Fn.rt{i}, Nt.Home.fn(Nt.Home.rt{}, u)) == False{} : Bool}, r)
    case Nt.Fn.def{+s, +k, +i} +g:
      K.ff({Nt.Fn.is_eq(Nt.Fn.def{s, k, i}, Nt.Home.fn(g, u)) == False{} : Bool}, n)

def skip(+c: Fl.Block, +m: May(), +h: Nt.Home, +u: Nat, +r: Tr(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))), +n: Tr(H.Fn.is_rt(Jb.Name.of(c)))) -> {Fl.Block.find.if(Fl.Block.is_at(c, Nt.Home.fn(h, u)), c, z => m) == m : May()}:
  F.miss(Fl.Block.is_at(c, Nt.Home.fn(h, u)), c, m, Equal.trans(Bool, Fl.Block.is_at(c, Nt.Home.fn(h, u)), Nt.Fn.is_eq(Jb.Name.of(c), Nt.Home.fn(h, u)), False{}, Jb.is.name(c, Nt.Home.fn(h, u)), rt.ne(Jb.Name.of(c), h, u, r, n)))

def rts.skip(cs: Bls(), +xs: Bls(), +h: Nt.Home, +u: Nat, +r: Tr(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))), +n: Tr(Rts(cs))) -> {Fl.Block.find(List.append(&2, Fl.Block, cs, xs), Nt.Home.fn(h, u)) == Fl.Block.find(xs, Nt.Home.fn(h, u)) : May()}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      Equal.trans(May(), Fl.Block.find.if(Fl.Block.is_at(c, Nt.Home.fn(h, u)), c, z => Fl.Block.find(List.append(&2, Fl.Block, rest, xs), Nt.Home.fn(h, u))), Fl.Block.find(List.append(&2, Fl.Block, rest, xs), Nt.Home.fn(h, u)), Fl.Block.find(xs, Nt.Home.fn(h, u)),
        skip(c, Fl.Block.find(List.append(&2, Fl.Block, rest, xs), Nt.Home.fn(h, u)), h, u, r, K.and.l(H.Fn.is_rt(Jb.Name.of(c)), Rts(rest), n)), rts.skip(rest, xs, h, u, r, K.and.r(H.Fn.is_rt(Jb.Name.of(c)), Rts(rest), n)))

# what a program has for a name of a home, its homes have
def parts.only(+st: Bls(), +xs: Bls(), +h: Nt.Home, +u: Nat, +r: Tr(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))), +n: Tr(Rts(st))) ->
  {Fl.Block.find(List.append(&2, Fl.Block, Fl.Rt.blocks(), List.append(&2, Fl.Block, Fl.Rt.lists(), Con{Fl.Rt.thunk(), List.append(&2, Fl.Block, st, xs)})), Nt.Home.fn(h, u)) == Fl.Block.find(xs, Nt.Home.fn(h, u)) : May()}:
  +f = Nt.Home.fn(h, u)
  +a1 = List.append(&2, Fl.Block, st, xs)
  +a2 = {Con{Fl.Rt.thunk(), a1} : Bls()}
  +a3 = List.append(&2, Fl.Block, Fl.Rt.lists(), a2)
  K.trans4(May(), Fl.Block.find(List.append(&2, Fl.Block, Fl.Rt.blocks(), a3), f), Fl.Block.find(a3, f), Fl.Block.find(a2, f), Fl.Block.find(a1, f), Fl.Block.find(xs, f),
    rts.skip(Fl.Rt.blocks(), a3, h, u, r, {==}), rts.skip(Fl.Rt.lists(), a2, h, u, r, {==}), rts.skip([Fl.Rt.thunk()], a1, h, u, r, {==}), rts.skip(st, xs, h, u, r, n))

def start.rts(+st: Bls(), +ps: Pts(), +g: Good(st, ps)) -> Tr(Rts(st)):
  rts.of(st, Fs.Prog.start(), Jb.ok.start(st, ps, O(st, ps), good.ok(st, ps, g)))

# Names of a home
# ---------------

def is.fn(f: Nt.Fn, +h: Nt.Home, o: Tr(H.Fn.is_of(f, h))) -> {Nt.Home.fn(h, Sl.Fn.num(f)) == f : Nt.Fn}:
  match f:
    case Nt.Fn.def{+s, +k, +u}:
      %Same.home.eq(Nt.Home.def{s, k}, h, o) : {Nt.Home.fn(_, u) == Nt.Fn.def{s, k, u} : Nt.Fn}
      {==}
    case Nt.Fn.rt{+u}:
      K.ff({Nt.Home.fn(h, u) == Nt.Fn.rt{u} : Nt.Fn}, o)

def few.at(ps: Pts(), +h: Nt.Home, +all: Bls(), i: J.Among(ps, h, all), +o: Tr(B.Parts.are_few(ps))) -> Tr(Nat.is_le(List.length(&2, Fl.Block, all), F.Big())):
  match ps:
    case Nil{}:
      Empty.absurd(Tr(Nat.is_le(List.length(&2, Fl.Block, all), F.Big())), i)
    case Con{Fs.Part{+g, +bs}, +rest}:
      match i:
        case Inl{x}:
          (_, q) = x
          %q : Tr(Nat.is_le(List.length(&2, Fl.Block, _), F.Big()))
          K.and.l(Nat.is_le(List.length(&2, Fl.Block, bs), F.Big()), B.Parts.are_few(rest), o)
        case Inr{j}:
          few.at(rest, h, all, j, K.and.r(Nat.is_le(List.length(&2, Fl.Block, bs), F.Big()), B.Parts.are_few(rest), o))

# In p
def old.at(+st: Bls(), +ps: Pts(), +g: Good(st, ps), +h: Nt.Home, +all: Bls(), +i: J.Among(ps, h, all), +u: Nat) -> {Fl.Block.find(O(st, ps), Nt.Home.fn(h, u)) == Fl.Block.find(all, Nt.Home.fn(h, u)) : May()}:
  +w = Jb.among.of(ps, h, all, i, named(st, ps, g))
  Equal.trans(May(), Fl.Block.find(O(st, ps), Nt.Home.fn(h, u)), Fl.Block.find(Fs.Parts.blocks(ps), Nt.Home.fn(h, u)), Fl.Block.find(all, Nt.Home.fn(h, u)),
    parts.only(st, Fs.Parts.blocks(ps), h, u, K.p2.snd(Tr(Fs.Blocks.are_of(all, h, 0n)), Tr(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))), w), start.rts(st, ps, g)), Jb.among.find(ps, h, all, u, i, named(st, ps, g)))

# In the other program
def new.at(+st: Bls(), +ps: Pts(), +g: Good(st, ps), +h: Nt.Home, +all: Bls(), +i: J.Among(ps, h, all), +u: Nat) -> {Fl.Block.find(N(st, ps), Nt.Home.fn(h, u)) == P.Find.or(Fl.Block.find(all, Nt.Home.fn(h, u)), Fl.Block.find(Gb.Blocks.early(all, H.Home.hoists(all)), Nt.Home.fn(h, u))) : May()}:
  +w = Jb.among.of(ps, h, all, i, named(st, ps, g))
  +f = Nt.Home.fn(h, u)
  +e = Gb.Blocks.early(all, H.Home.hoists(all))
  K.trans3(May(), Fl.Block.find(N(st, ps), f), Fl.Block.find(Fs.Parts.blocks(H.Parts.hoist(ps)), f), Fl.Block.find(List.append(&2, Fl.Block, all, e), f), P.Find.or(Fl.Block.find(all, f), Fl.Block.find(e, f)),
    parts.only(st, Fs.Parts.blocks(H.Parts.hoist(ps)), h, u, K.p2.snd(Tr(Fs.Blocks.are_of(all, h, 0n)), Tr(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))), w), start.rts(st, ps, g)), F.among.find(ps, h, all, u, i, named(st, ps, g)), P.find.append(all, e, f))

def or.some(+m: May(), +n: May(), +x: Fl.Block, e: {m == Some{x} : May()}) -> {P.Find.or(m, n) == Some{x} : May()}:
  %Equal.sym(May(), m, Some{x}, e) : {P.Find.or(_, n) == Some{x} : May()}
  {==}

def or.none(+m: May(), +n: May(), e: {m == None{} : May()}) -> {P.Find.or(m, n) == n : May()}:
  %Equal.sym(May(), m, None{}, e) : {P.Find.or(_, n) == n : May()}
  {==}

# LAW: a block of a home is in the other program too
def new.same(+st: Bls(), +ps: Pts(), +g: Good(st, ps), +h: Nt.Home, +all: Bls(), +i: J.Among(ps, h, all), +u: Nat, +x: Fl.Block, +e: {Fl.Block.find(all, Nt.Home.fn(h, u)) == Some{x} : May()}) -> {Fl.Block.find(N(st, ps), Nt.Home.fn(h, u)) == Some{x} : May()}:
  +f = Nt.Home.fn(h, u)
  +n = Fl.Block.find(Gb.Blocks.early(all, H.Home.hoists(all)), f)
  Equal.trans(May(), Fl.Block.find(N(st, ps), f), P.Find.or(Fl.Block.find(all, f), n), Some{x}, new.at(st, ps, g, h, all, i, u), or.some(Fl.Block.find(all, f), n, x, e))

# p has nothing under a new name
def past.at(+st: Bls(), +ps: Pts(), +g: Good(st, ps), +h: Nt.Home, +all: Bls(), +i: J.Among(ps, h, all), +u: Nat) -> {Fl.Block.find(all, Nt.Home.fn(h, Nat.add(F.Big(), u))) == None{} : May()}:
  +n = List.length(&2, Fl.Block, all)
  +v = Nat.add(F.Big(), u)
  F.find.past(all, h, 0n, v, K.p2.fst(Tr(Fs.Blocks.are_of(all, h, 0n)), Tr(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))), Jb.among.of(ps, h, all, i, named(st, ps, g))),
    (%Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : Tr(Nat.is_le(_, v)); K.le.trans(n, F.Big(), v, few.at(ps, h, all, i, good.few(st, ps, g)), K.le.add(F.Big(), u))))

def early.name(+st: Bls(), +ps: Pts(), +g: Good(st, ps), +h: Nt.Home, +all: Bls(), +i: J.Among(ps, h, all), +f: Nt.Fn, +o: Tr(H.Fn.is_of(f, h))) -> {Gb.Fn.early(f) == Nt.Home.fn(h, Nat.add(F.Big(), Sl.Fn.num(f))) : Nt.Fn}:
  +u = Sl.Fn.num(f)
  Equal.trans(Nt.Fn, Gb.Fn.early(f), Gb.Fn.early(Nt.Home.fn(h, u)), Nt.Home.fn(h, Nat.add(F.Big(), u)), Equal.cong(Nt.Fn, Nt.Fn, z => Gb.Fn.early(z), f, Nt.Home.fn(h, u), Equal.sym(Nt.Fn, Nt.Home.fn(h, u), f, is.fn(f, h, o))),
    F.early.fn(h, u, K.p2.snd(Tr(Fs.Blocks.are_of(all, h, 0n)), Tr(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))), Jb.among.of(ps, h, all, i, named(st, ps, g)))))

def old.none(+st: Bls(), +ps: Pts(), +g: Good(st, ps), +h: Nt.Home, +all: Bls(), +i: J.Among(ps, h, all), +f: Nt.Fn, +o: Tr(H.Fn.is_of(f, h))) -> {Fl.Block.find(O(st, ps), Gb.Fn.early(f)) == None{} : May()}:
  +v = Nat.add(F.Big(), Sl.Fn.num(f))
  %Equal.sym(Nt.Fn, Gb.Fn.early(f), Nt.Home.fn(h, v), early.name(st, ps, g, h, all, i, f, o)) : {Fl.Block.find(O(st, ps), _) == None{} : May()}
  Equal.trans(May(), Fl.Block.find(O(st, ps), Nt.Home.fn(h, v)), Fl.Block.find(all, Nt.Home.fn(h, v)), None{}, old.at(st, ps, g, h, all, i, v), past.at(st, ps, g, h, all, i, Sl.Fn.num(f)))

# LAW: and its new block, under the new name
def new.early(+st: Bls(), +ps: Pts(), +g: Good(st, ps), +h: Nt.Home, +all: Bls(), +i: J.Among(ps, h, all), +f: Nt.Fn, +x: Fl.Block, +o: Tr(H.Fn.is_of(f, h)), +e: {Fl.Block.find(all, f) == Some{x} : May()}, +has: Tr(F.Has(Gb.Block.early(x, H.Home.hoists(all))))) ->
  {Fl.Block.find(N(st, ps), Gb.Fn.early(f)) == Some{Gb.Block.hoist(x, H.Home.hoists(all))} : May()}:
  +t = H.Home.hoists(all)
  +u = Sl.Fn.num(f)
  +v = Nat.add(F.Big(), u)
  +a = early.name(st, ps, g, h, all, i, f, o)
  +past = past.at(st, ps, g, h, all, i, u)
  Equal.trans(May(), Fl.Block.find(N(st, ps), Gb.Fn.early(f)), Fl.Block.find(Gb.Blocks.early(all, t), Gb.Fn.early(f)), Some{Gb.Block.hoist(x, t)},
    (%Equal.sym(Nt.Fn, Gb.Fn.early(f), Nt.Home.fn(h, v), a) : {Fl.Block.find(N(st, ps), _) == Fl.Block.find(Gb.Blocks.early(all, t), _) : May()};
      Equal.trans(May(), Fl.Block.find(N(st, ps), Nt.Home.fn(h, v)), P.Find.or(Fl.Block.find(all, Nt.Home.fn(h, v)), Fl.Block.find(Gb.Blocks.early(all, t), Nt.Home.fn(h, v))), Fl.Block.find(Gb.Blocks.early(all, t), Nt.Home.fn(h, v)), new.at(st, ps, g, h, all, i, v), or.none(Fl.Block.find(all, Nt.Home.fn(h, v)), Fl.Block.find(Gb.Blocks.early(all, t), Nt.Home.fn(h, v)), past))),
    F.early.find(all, t, f, x, e, has))

# A block that both programs have
# -------------------------------

def parts.in(+st: Bls(), +ps: Pts(), +g: Good(st, ps), +f: Nt.Fn, +x: Fl.Block, +k: Nt.Home, +all: Bls(), +i: J.Among(ps, k, all), +e: {Fl.Block.find(all, f) == Some{x} : May()}, w: K.P2(Tr(Fs.Blocks.are_of(all, k, 0n)), Tr(Bool.not(Nt.Home.is_eq(k, Nt.Home.rt{}))))) -> K.P2({Fl.Block.find(Fs.Parts.blocks(H.Parts.hoist(ps)), f) == Some{x} : May()}, F.Twin(ps, f, x)):
  (+a, +r) = w
  +u = Sl.Fn.num(f)
  +m = is.fn(f, k, E.found.of(all, k, 0n, f, x, a, r, e))
  +n = Gb.Blocks.early(all, H.Home.hoists(all))
  ((%m : {Fl.Block.find(Fs.Parts.blocks(H.Parts.hoist(ps)), _) == Some{x} : May()};
    K.trans3(May(), Fl.Block.find(Fs.Parts.blocks(H.Parts.hoist(ps)), Nt.Home.fn(k, u)), Fl.Block.find(List.append(&2, Fl.Block, all, n), Nt.Home.fn(k, u)), P.Find.or(Fl.Block.find(all, Nt.Home.fn(k, u)), Fl.Block.find(n, Nt.Home.fn(k, u))), Some{x},
      F.among.find(ps, k, all, u, i, named(st, ps, g)), P.find.append(all, n, Nt.Home.fn(k, u)), or.some(Fl.Block.find(all, Nt.Home.fn(k, u)), Fl.Block.find(n, Nt.Home.fn(k, u)), x, (%Equal.sym(Nt.Fn, Nt.Home.fn(k, u), f, m) : {Fl.Block.find(all, _) == Some{x} : May()}; e)))),
    Inr{(k, (all, (i, (F.find.framed(all, k, all, f, x, E.among.framed(ps, k, all, i, framed(st, ps, g)), e), e))))})

def parts.of(+st: Bls(), +ps: Pts(), +g: Good(st, ps), +f: Nt.Fn, +x: Fl.Block, h: F.Homed(ps, f, x)) -> K.P2({Fl.Block.find(Fs.Parts.blocks(H.Parts.hoist(ps)), f) == Some{x} : May()}, F.Twin(ps, f, x)):
  (+k, r) = h
  (+all, r1) = r
  (+i, +e) = r1
  parts.in(st, ps, g, f, x, k, all, i, e, Jb.among.of(ps, k, all, i, named(st, ps, g)))

def parts.if(m: May(), +st: Bls(), +ps: Pts(), +g: Good(st, ps), +f: Nt.Fn, +e: {Fl.Block.find(Fs.Parts.blocks(ps), f) == m : May()}) -> F.Twins(ps, f, m, Fl.Block.find(Fs.Parts.blocks(H.Parts.hoist(ps)), f)):
  match m:
    case None{}:
      Unit{}
    case Some{+x}:
      parts.of(st, ps, g, f, x, F.homed(ps, f, x, e))

# LAW: a block of p is one of the other program
def twins(+st: Bls(), +ps: Pts(), +g: Good(st, ps), +f: Nt.Fn) -> F.Twins(ps, f, Fl.Block.find(O(st, ps), f), Fl.Block.find(N(st, ps), f)):
  +a = Fs.Parts.blocks(ps)
  +b = Fs.Parts.blocks(H.Parts.hoist(ps))
  +a1 = List.append(&2, Fl.Block, st, a)
  +b1 = List.append(&2, Fl.Block, st, b)
  +a2 = {Con{Fl.Rt.thunk(), a1} : Bls()}
  +b2 = {Con{Fl.Rt.thunk(), b1} : Bls()}
  rts.app(Fl.Rt.blocks(), List.append(&2, Fl.Block, Fl.Rt.lists(), a2), List.append(&2, Fl.Block, Fl.Rt.lists(), b2), ps, f, Nil{}, {==}, {==},
    rts.app(Fl.Rt.lists(), a2, b2, ps, f, Nil{}, {==}, {==},
      rts.app([Fl.Rt.thunk()], a1, b1, ps, f, Nil{}, {==}, {==},
        rts.app(st, a, b, ps, f, st, start.rts(st, ps, g), K.and.l(H.Blocks.are_framed(st, Nt.Home.rt{}, st), H.Parts.are_framed(ps), good.framed(st, ps, g)),
          parts.if(Fl.Block.find(a, f), st, ps, g, f, {==})))))

# Where a code is
# ---------------

# in the home h with the blocks all. t: the table of the home when the code is that of a new block, else an empty one
def Where(ps: Pts(), +h: Nt.Home, +all: Bls(), +t: Gb.Hoists()) -> Data:
  Either<&2, &2, K.P2({h == Nt.Home.rt{} : Nt.Home}, {t == Sy.E() : Gb.Hoists()}), K.P2(J.Among(ps, h, all), Either<&2, &2, {t == Sy.E() : Gb.Hoists()}, {t == H.Home.hoists(all) : Gb.Hoists()}>)>

# the block x of p that is there as it is
def Plain(+ps: Pts(), +x: Fl.Block) -> Data:
  Sigma<&2, &2, Nt.Fn, +f => Sigma<&2, &2, Fl.Way, +w => Sigma<&2, &2, Nat, +n => Sigma<&2, &2, Fl.Code, +c => Sigma<&2, &2, Nt.Home, +h => Sigma<&2, &2, Bls(), +all =>
    K.P2(K.P2(Where(ps, h, all, Sy.E()), Tr(H.Code.is_framed(c, h, all))), {x == Fl.Block{f, w, n, c} : Fl.Block})>>>>>>

def plain(x: Fl.Block, +ps: Pts(), +f: Nt.Fn, h: F.Twin(ps, f, x)) -> Plain(ps, x):
  match x h:
    case Fl.Block{+f1, +w, +n, +c} Inl{Tuple{+all, Tuple{+o, _}}}:
      (f1, (w, (n, (c, (Nt.Home.rt{}, (all, ((Inl{({==}, {==})}, o), {==})))))))
    case Fl.Block{+f1, +w, +n, +c} Inr{Tuple{+g, Tuple{+all, Tuple{+i, Tuple{+o, _}}}}}:
      (f1, (w, (n, (c, (g, (all, ((Inr{(i, Inl{{==}})}, o), {==})))))))

# A frame with a new block
# ------------------------

# f pushes g with as first. Its new block does not
def Early(+st: Bls(), +ps: Pts(), +f: Nt.Fn, +g: Nt.Fn, +as: List<&2, Fl.Atom>) -> Data:
  Sigma<&2, &2, Nat, +n => Sigma<&2, &2, Fl.Code, +c => Sigma<&2, &2, Nt.Home, +h => Sigma<&2, &2, Bls(), +all =>
    K.P2(K.P2(J.Among(ps, h, all), Tr(H.Code.is_framed(Fl.Code.push{g, as, c}, h, all))), K.P2(K.P2(Tr(H.Atoms.are_early(as)), K.P2(Tr(H.Atoms.are_below(as, n)), {H.Parts.at(ps, g) == None{} : Hm()})),
      K.P2({Fl.Block.find(O(st, ps), f) == Some{Fl.Block{f, Fl.Way.frame{}, n, Fl.Code.push{g, as, c}}} : May()}, {Fl.Block.find(N(st, ps), Gb.Fn.early(f)) == Some{Fl.Block{Gb.Fn.early(f), Fl.Way.frame{}, n, Gb.Code.hoist(c, H.Home.hoists(all))}} : May()})))>>>>

def Listed(+ps: Pts(), +f: Nt.Fn, +x: Gb.Hoist) -> Data:
  Sigma<&2, &2, Nt.Home, +h => Sigma<&2, &2, Bls(), +all => K.P2(J.Among(ps, h, all), K.P2(Tr(H.Fn.is_of(f, h)), {E.Get(H.Home.hoists(all), f) == Some{x} : Hm()}))>>

def listed.up(+q: Fs.Part, +ps: Pts(), +f: Nt.Fn, +x: Gb.Hoist, r: Listed(ps, f, x)) -> Listed(Con{q, ps}, f, x):
  match q r:
    case Fs.Part{_, _} Tuple{+h, Tuple{+all, Tuple{i, k}}}:
      (h, (all, (Inr{i}, k)))

def listed.if(z: Bool, +g: Nt.Home, +bs: Bls(), +rest: Pts(), +f: Nt.Fn, +x: Gb.Hoist, +q: {H.Fn.is_of(f, g) == z : Bool}, +e: {Bool.pick(Hm(), z, E.Get(H.Home.hoists(bs), f), H.Parts.at(rest, f)) == Some{x} : Hm()}, ih: @e: {H.Parts.at(rest, f) == Some{x} : Hm()} -> Listed(rest, f, x)) -> Listed(Con{Fs.Part{g, bs}, rest}, f, x):
  match z:
    case True{}:
      (g, (bs, (Inl{({==}, {==})}, (q, e))))
    case False{}:
      listed.up(Fs.Part{g, bs}, rest, f, x, ih(e))

def listed(ps: Pts(), +f: Nt.Fn, +x: Gb.Hoist, +e: {H.Parts.at(ps, f) == Some{x} : Hm()}) -> Listed(ps, f, x):
  match ps:
    case Nil{}:
      K.none.some(Gb.Hoist, Listed(Nil{}, f, x), x, e)
    case Con{Fs.Part{+g, +bs}, +rest}:
      listed.if(H.Fn.is_of(f, g), g, bs, rest, f, x, {==}, e, e2 => listed(rest, f, x, e2))

def frame.has(+f: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code, +t: Gb.Hoists(), +x: Gb.Hoist, +e: {E.Get(t, f) == Some{x} : Hm()}) -> Tr(F.Has(Gb.Block.early(Fl.Block{f, w, n, c}, t))):
  %Equal.sym(Hm(), E.Get(t, f), Some{x}, e) : Tr(F.Has(Bool.pick(Unit -> Gb.Early, Maybe.is_some(&2, Gb.Hoist, _), u => Gb.Early.frame{}, u => Bool.pick(Gb.Early, Gb.Code.does(c, t), Gb.Early.block{}, Gb.Early.none{}))(Unit{})))
  {==}

def early.atoms(+as: List<&2, Fl.Atom>, +n: Nat, -G: Data, g: G, h: K.P2(Tr(H.Atoms.are_early(as)), Tr(H.Atoms.are_below(as, n)))) -> K.P2(Tr(H.Atoms.are_early(as)), K.P2(Tr(H.Atoms.are_below(as, n)), G)):
  (a, b) = h
  (a, (b, g))

# g has no new block
def last.none(+st: Bls(), +ps: Pts(), +good: Good(st, ps), +f: Nt.Fn, +g: Nt.Fn, +as: List<&2, Fl.Atom>, +n: Nat, +c: Fl.Code, +h: Nt.Home, +all: Bls(), +i: J.Among(ps, h, all), +v: Tr(H.Code.is_framed(Fl.Code.push{g, as, c}, h, all)), +l: Tr(Ta.Is.last(n, Ta.All(all), f, g, as))) -> {H.Parts.at(ps, g) == None{} : Hm()}:
  Equal.trans(Hm(), H.Parts.at(ps, g), E.Get(H.Home.hoists(all), g), None{}, E.push.at(ps, g, List.length(&2, Fl.Atom, as), h, all, H.Home.hoists(all), Inr{(i, {==})}, named(st, ps, good), K.and.l(H.Push.is_framed(g, List.length(&2, Fl.Atom, as), h, all), H.Code.is_framed(c, h, all), v)),
    Ta.entry.last(n, all, h, K.p2.fst(Tr(Fs.Blocks.are_of(all, h, 0n)), Tr(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))), Jb.among.of(ps, h, all, i, named(st, ps, good))), f, g, as, l))

def early.go(+st: Bls(), +ps: Pts(), +good: Good(st, ps), +f: Nt.Fn, +g: Nt.Fn, +as: List<&2, Fl.Atom>, +h: Nt.Home, +all: Bls(), +i: J.Among(ps, h, all), +o: Tr(H.Fn.is_of(f, h)), +f0: Nt.Fn, +q: {E.Get(H.Home.hoists(all), f) == Some{Gb.Hoist{f0, g, as}} : Hm()}, +x: Fl.Block, +fd: {Fl.Block.find(all, f) == Some{x} : May()}, +u: Tr(H.Block.is_framed(x, h, all)), w: K.P2({f0 == f : Nt.Fn}, E.Fact(f, g, as, all, x))) -> Early(st, ps, f, g, as):
  (_, r) = w
  (+s, +l) = r
  +t = H.Home.hoists(all)
  +m = is.fn(f, h, o)
  +old = {(%m : {Fl.Block.find(O(st, ps), _) == Some{x} : May()}; Equal.trans(May(), Fl.Block.find(O(st, ps), Nt.Home.fn(h, Sl.Fn.num(f))), Fl.Block.find(all, Nt.Home.fn(h, Sl.Fn.num(f))), Some{x}, old.at(st, ps, good, h, all, i, Sl.Fn.num(f)), (%Equal.sym(Nt.Fn, Nt.Home.fn(h, Sl.Fn.num(f)), f, m) : {Fl.Block.find(all, _) == Some{x} : May()}; fd))) : {Fl.Block.find(O(st, ps), f) == Some{x} : May()}}
  Ta.start.is(x, z => @u: Tr(H.Block.is_framed(z, h, all)) -> @+l: Tr(Ta.Is.last(Ta.Size(z), Ta.All(all), f, g, as)) -> @fd: {Fl.Block.find(all, f) == Some{z} : May()} -> @old: {Fl.Block.find(O(st, ps), f) == Some{z} : May()} -> Early(st, ps, f, g, as), f, g, as, s,
    +n => +c => +v => +l1 => +fd1 => old1 => (n, (c, (h, (all, ((i, v), (early.atoms(as, n, {H.Parts.at(ps, g) == None{} : Hm()}, last.none(st, ps, good, f, g, as, n, c, h, all, i, v, l1), E.last.split(n, f, g, as, all, l1)), (old1,
      Equal.trans(May(), Fl.Block.find(N(st, ps), Gb.Fn.early(f)), Some{Gb.Block.hoist(Fl.Block{f, Fl.Way.frame{}, n, Fl.Code.push{g, as, c}}, t)}, Some{Fl.Block{Gb.Fn.early(f), Fl.Way.frame{}, n, Gb.Code.hoist(c, t)}},
        new.early(st, ps, good, h, all, i, f, Fl.Block{f, Fl.Way.frame{}, n, Fl.Code.push{g, as, c}}, o, fd1, frame.has(f, Fl.Way.frame{}, n, Fl.Code.push{g, as, c}, t, Gb.Hoist{f0, g, as}, q)),
        Equal.cong(Fl.Block, May(), z => Some{z}, Gb.Block.hoist(Fl.Block{f, Fl.Way.frame{}, n, Fl.Code.push{g, as, c}}, t), Fl.Block{Gb.Fn.early(f), Fl.Way.frame{}, n, Gb.Code.hoist(c, t)}, E.body.some(f, n, g, as, c, t, Gb.Hoist{f0, g, as}, q)))))))))))(u, l, fd, old)

def early.at(+st: Bls(), +ps: Pts(), +good: Good(st, ps), +f: Nt.Fn, +g: Nt.Fn, +as: List<&2, Fl.Atom>, +h: Nt.Home, +all: Bls(), +i: J.Among(ps, h, all), +o: Tr(H.Fn.is_of(f, h)), +f0: Nt.Fn, +q: {E.Get(H.Home.hoists(all), f) == Some{Gb.Hoist{f0, g, as}} : Hm()}, w: K.P2({f0 == f : Nt.Fn}, Ta.Entry(all, Ta.All(all), Gb.Hoist{f0, g, as}))) -> Early(st, ps, f, g, as):
  (+n, r) = w
  (+b, r1) = r
  (+fb, r2) = r1
  +e = {(%n : {Fl.Block.find(all, _) == Some{b} : May()}; fb) : {Fl.Block.find(all, f) == Some{b} : May()}}
  early.go(st, ps, good, f, g, as, h, all, i, o, f0, q, b, e, F.find.framed(all, h, all, f, b, E.among.framed(ps, h, all, i, framed(st, ps, good)), e), E.fact(f, f0, g, as, all, b, e, (n, (b, (fb, r2)))))

def early.of(+st: Bls(), +ps: Pts(), +good: Good(st, ps), +f: Nt.Fn, +f0: Nt.Fn, +g: Nt.Fn, +as: List<&2, Fl.Atom>, r: Listed(ps, f, Gb.Hoist{f0, g, as})) -> Early(st, ps, f, g, as):
  (+h, r1) = r
  (+all, r2) = r1
  (+i, r3) = r2
  (+o, +q) = r3
  early.at(st, ps, good, f, g, as, h, all, i, o, f0, q, Ta.entry(all, h, K.p2.fst(Tr(Fs.Blocks.are_of(all, h, 0n)), Tr(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))), Jb.among.of(ps, h, all, i, named(st, ps, good))), f, Gb.Hoist{f0, g, as}, q))

# LAW: the block of a frame that pushes its first frame early, and its new one
def early(+st: Bls(), +ps: Pts(), +good: Good(st, ps), +f: Nt.Fn, +f0: Nt.Fn, +g: Nt.Fn, +as: List<&2, Fl.Atom>, +e: {H.Parts.at(ps, f) == Some{Gb.Hoist{f0, g, as}} : Hm()}) -> Early(st, ps, f, g, as):
  early.of(st, ps, good, f, f0, g, as, listed(ps, f, Gb.Hoist{f0, g, as}, e))
