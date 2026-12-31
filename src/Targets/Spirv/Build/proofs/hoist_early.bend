# frames in time: the block of a new name
# =======================================
#
# A frame f that has an entry waits under its new name in the other run. Its block there is that of f without the first push.

import Base
import ../../../../Shared/shared.bend as Sd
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

def Look(bs: Bls(), +f: Nt.Fn) -> May():
  F.Look(bs, f)

# Numbers
# -------

def eq.add(k: Nat, +i: Nat, +j: Nat) -> {Nat.is_eq(Nat.add(k, i), Nat.add(k, j)) == Nat.is_eq(i, j) : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      eq.add(p, i, j)

def le.lt(a: Nat, b: Nat, h: Tr(Nat.is_le(1n+a, b))) -> Tr(Nat.is_lt(a, b)):
  match a b:
    case 0n 0n:
      K.ff(Tr(Nat.is_lt(0n, 0n)), h)
    case 0n 1n+(+q):
      {==}
    case 1n+(+p) 0n:
      K.ff(Tr(Nat.is_lt(1n+p, 0n)), h)
    case 1n+(+p) 1n+(+q):
      le.lt(p, q, h)

def eq.early(f: Nt.Fn, g: Nt.Fn) -> {Nt.Fn.is_eq(Gb.Fn.early(f), Gb.Fn.early(g)) == Nt.Fn.is_eq(f, g) : Bool}:
  match f g:
    case Nt.Fn.def{+s, +k, +i} Nt.Fn.def{+t, +h, +j}:
      Equal.cong(Bool, Bool, z => Bool.and(Bool.and(Nt.Side.is_eq(s, t), Sd.Name.is_eq(k, h)), z), Nat.is_eq(Nat.add(U32.to_nat(1048576), i), Nat.add(U32.to_nat(1048576), j)), Nat.is_eq(i, j), eq.add(U32.to_nat(1048576), i, j))
    case Nt.Fn.def{_, _, _} Nt.Fn.rt{_}:
      {==}
    case Nt.Fn.rt{_} Nt.Fn.def{_, _, _}:
      {==}
    case Nt.Fn.rt{_} Nt.Fn.rt{_}:
      {==}

def early.fn(h: Nt.Home, +u: Nat, r: Tr(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{})))) -> {Gb.Fn.early(Nt.Home.fn(h, u)) == Nt.Home.fn(h, Nat.add(U32.to_nat(1048576), u)) : Nt.Fn}:
  match h:
    case Nt.Home.def{_, _}:
      {==}
    case Nt.Home.rt{}:
      K.ff({Gb.Fn.early(Nt.Home.fn(Nt.Home.rt{}, u)) == Nt.Home.fn(Nt.Home.rt{}, Nat.add(U32.to_nat(1048576), u)) : Nt.Fn}, r)

# In the home
# -----------

# no block has a number of k or more
def big.none(cs: Bls(), +h: Nt.Home, +i: Nat, +k: Nat, +u: Nat, +o: Tr(Fs.Blocks.are_of(cs, h, i)), +l: Tr(Nat.is_le(Nat.add(i, List.length(&2, Fl.Block, cs)), k))) -> {Look(cs, Nt.Home.fn(h, Nat.add(k, u))) == None{} : May()}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +m = List.length(&2, Fl.Block, rest)
      +l1 = {(%K.add.succ(i, m) : Tr(Nat.is_le(_, k)); l) : Tr(Nat.is_le(1n+Nat.add(i, m), k))}
      +lt = {le.lt(i, k, K.le.trans(1n+i, 1n+Nat.add(i, m), k, K.le.add(1n+i, m), l1)) : Tr(Nat.is_lt(i, k))}
      P.none.if(Fl.Block.is_at(c, Nt.Home.fn(h, Nat.add(k, u))), c, Look(rest, Nt.Home.fn(h, Nat.add(k, u))),
        Equal.trans(Bool, Fl.Block.is_at(c, Nt.Home.fn(h, Nat.add(k, u))), Nt.Fn.is_eq(Nt.Home.fn(h, i), Nt.Home.fn(h, Nat.add(k, u))), False{}, P.at.name(c, Nt.Home.fn(h, i), Nt.Home.fn(h, Nat.add(k, u)), K.and.l(Fl.Block.is_at(c, Nt.Home.fn(h, i)), Fs.Blocks.are_of(rest, h, 1n+i), o)),
          Equal.trans(Bool, Nt.Fn.is_eq(Nt.Home.fn(h, i), Nt.Home.fn(h, Nat.add(k, u))), Nat.is_eq(i, Nat.add(k, u)), False{}, Rb.fn.number(h, i, Nat.add(k, u)), K.lt.ne(i, Nat.add(k, u), K.lt.add(i, k, u, lt)))),
        big.none(rest, h, 1n+i, k, u, K.and.r(Fl.Block.is_at(c, Nt.Home.fn(h, i)), Fs.Blocks.are_of(rest, h, 1n+i), o), l1))

# the number of a block
def Place(+h: Nt.Home, +f: Nt.Fn) -> Data:
  Sigma<&2, &2, Nat, +u => {f == Nt.Home.fn(h, u) : Nt.Fn}>

def place.if(z: Bool, +c: Fl.Block, +r: May(), +h: Nt.Home, +i: Nat, +f: Nt.Fn, +x: Fl.Block, +q: {Fl.Block.is_at(c, f) == z : Bool}, +o: Tr(Fl.Block.is_at(c, Nt.Home.fn(h, i))), e: {Fl.Block.find.if(z, c, u => r) == Some{x} : May()}, ih: @e: {r == Some{x} : May()} -> Place(h, f)) -> Place(h, f):
  match z:
    case False{}:
      ih(e)
    case True{}:
      (i, Equal.trans(Nt.Fn, f, Jb.Name.of(c), Nt.Home.fn(h, i), Equal.sym(Nt.Fn, Jb.Name.of(c), f, Jb.at.name(c, f, q)), Jb.at.name(c, Nt.Home.fn(h, i), o)))

def place(cs: Bls(), +h: Nt.Home, +i: Nat, +f: Nt.Fn, +x: Fl.Block, +o: Tr(Fs.Blocks.are_of(cs, h, i)), +e: {Look(cs, f) == Some{x} : May()}) -> Place(h, f):
  match cs:
    case Nil{}:
      K.none.some(Fl.Block, Place(h, f), x, e)
    case Con{+c, +rest}:
      place.if(Fl.Block.is_at(c, f), c, Look(rest, f), h, i, f, x, {==}, K.and.l(Fl.Block.is_at(c, Nt.Home.fn(h, i)), Fs.Blocks.are_of(rest, h, 1n+i), o), e, e2 => place(rest, h, 1n+i, f, x, K.and.r(Fl.Block.is_at(c, Nt.Home.fn(h, i)), Fs.Blocks.are_of(rest, h, 1n+i), o), e2))

def new.at(+c: Fl.Block, +t: Gb.Hoists(), +f: Nt.Fn) -> {Fl.Block.is_at(Gb.Block.hoist(c, t), Gb.Fn.early(f)) == Fl.Block.is_at(c, f) : Bool}:
  +y = Gb.Block.hoist(c, t)
  K.trans4(Bool, Fl.Block.is_at(y, Gb.Fn.early(f)), Nt.Fn.is_eq(Jb.Name.of(y), Gb.Fn.early(f)), Nt.Fn.is_eq(Gb.Fn.early(Jb.Name.of(c)), Gb.Fn.early(f)), Nt.Fn.is_eq(Jb.Name.of(c), f), Fl.Block.is_at(c, f),
    Jb.is.name(y, Gb.Fn.early(f)), Equal.cong(Nt.Fn, Bool, z => Nt.Fn.is_eq(z, Gb.Fn.early(f)), Jb.Name.of(y), Gb.Fn.early(Jb.Name.of(c)), F.hoist.name(c, t)), eq.early(Jb.Name.of(c), f), Equal.sym(Bool, Fl.Block.is_at(c, f), Nt.Fn.is_eq(Jb.Name.of(c), f), Jb.is.name(c, f)))

def miss(e: Gb.Early, +c: Fl.Block, +t: Gb.Hoists(), +l: Bls(), +f: Nt.Fn, +r: May(), i: {Look(l, f) == r : May()}, j: {Look(Con{Gb.Block.hoist(c, t), l}, f) == r : May()}) -> {Look(Gb.Blocks.add(e, c, t, l), f) == r : May()}:
  match e:
    case Gb.Early.none{}:
      i
    case Gb.Early.frame{}:
      j
    case Gb.Early.block{}:
      j

def news.if(z: Bool, +c: Fl.Block, +rest: Bls(), +t: Gb.Hoists(), +f: Nt.Fn, +x: Fl.Block, +q: {Fl.Block.is_at(c, f) == z : Bool}, +k: {Gb.Block.early(x, t) == Gb.Early.frame{} : Gb.Early}, +e: {Fl.Block.find.if(z, c, u => Look(rest, f)) == Some{x} : May()}, ih: @e: {Look(rest, f) == Some{x} : May()} -> {Look(Gb.Blocks.early(rest, t), Gb.Fn.early(f)) == Some{Gb.Block.hoist(x, t)} : May()}) ->
  {Look(Gb.Blocks.add(Gb.Block.early(c, t), c, t, Gb.Blocks.early(rest, t)), Gb.Fn.early(f)) == Some{Gb.Block.hoist(x, t)} : May()}:
  match z:
    case True{}:
      %K.some.inj(Fl.Block, c, x, e) : {Look(Gb.Blocks.add(Gb.Block.early(c, t), c, t, Gb.Blocks.early(rest, t)), Gb.Fn.early(f)) == Some{Gb.Block.hoist(_, t)} : May()}
      %Equal.sym(Gb.Early, Gb.Block.early(c, t), Gb.Early.frame{}, (%Equal.sym(Fl.Block, c, x, K.some.inj(Fl.Block, c, x, e)) : {Gb.Block.early(_, t) == Gb.Early.frame{} : Gb.Early}; k)) : {Look(Gb.Blocks.add(_, c, t, Gb.Blocks.early(rest, t)), Gb.Fn.early(f)) == Some{Gb.Block.hoist(c, t)} : May()}
      %Equal.sym(Bool, Fl.Block.is_at(Gb.Block.hoist(c, t), Gb.Fn.early(f)), True{}, Equal.trans(Bool, Fl.Block.is_at(Gb.Block.hoist(c, t), Gb.Fn.early(f)), Fl.Block.is_at(c, f), True{}, new.at(c, t, f), q)) : {Fl.Block.find.if(_, Gb.Block.hoist(c, t), u => Look(Gb.Blocks.early(rest, t), Gb.Fn.early(f))) == Some{Gb.Block.hoist(c, t)} : May()}
      {==}
    case False{}:
      +i = ih(e)
      miss(Gb.Block.early(c, t), c, t, Gb.Blocks.early(rest, t), Gb.Fn.early(f), Some{Gb.Block.hoist(x, t)}, i,
        (%Equal.sym(Bool, Fl.Block.is_at(Gb.Block.hoist(c, t), Gb.Fn.early(f)), False{}, Equal.trans(Bool, Fl.Block.is_at(Gb.Block.hoist(c, t), Gb.Fn.early(f)), Fl.Block.is_at(c, f), False{}, new.at(c, t, f), q)) : {Fl.Block.find.if(_, Gb.Block.hoist(c, t), u => Look(Gb.Blocks.early(rest, t), Gb.Fn.early(f))) == Some{Gb.Block.hoist(x, t)} : May()}; i))

# the new block of x is behind the others
def news(cs: Bls(), +t: Gb.Hoists(), +f: Nt.Fn, +x: Fl.Block, +k: {Gb.Block.early(x, t) == Gb.Early.frame{} : Gb.Early}, +e: {Look(cs, f) == Some{x} : May()}) -> {Look(Gb.Blocks.early(cs, t), Gb.Fn.early(f)) == Some{Gb.Block.hoist(x, t)} : May()}:
  match cs:
    case Nil{}:
      K.none.some(Fl.Block, {None{} == Some{Gb.Block.hoist(x, t)} : May()}, x, e)
    case Con{+c, +rest}:
      news.if(Fl.Block.is_at(c, f), c, rest, t, f, x, {==}, k, e, e2 => news(rest, t, f, x, k, e2))

def both(+go: Bool, +all: Bls(), +h: Nt.Home, +f: Nt.Fn, +x: Fl.Block, +o: Tr(Fs.Blocks.are_of(all, h, 0n)), +r: Tr(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))), +s: Tr(Nat.is_le(List.length(&2, Fl.Block, all), U32.to_nat(1048576))),
  +k: {Gb.Block.early(x, H.Home.hoists(all)) == Gb.Early.frame{} : Gb.Early}, +e: {Look(all, f) == Some{x} : May()}, w: Place(h, f)) -> {Look(F.Both(go, all), Gb.Fn.early(f)) == Some{Gb.Block.hoist(x, H.Home.hoists(all))} : May()}:
  (+u, +q) = w
  +n = {(%Equal.sym(Nt.Fn, f, Nt.Home.fn(h, u), q) : {Look(all, Gb.Fn.early(_)) == None{} : May()}; (%Equal.sym(Nt.Fn, Gb.Fn.early(Nt.Home.fn(h, u)), Nt.Home.fn(h, Nat.add(U32.to_nat(1048576), u)), early.fn(h, u, r)) : {Look(all, _) == None{} : May()}; big.none(all, h, 0n, U32.to_nat(1048576), u, o, s))) : {Look(all, Gb.Fn.early(f)) == None{} : May()}}
  Equal.trans(May(), Look(F.Both(go, all), Gb.Fn.early(f)), Look(Gb.Blocks.early(all, H.Home.hoists(all)), Gb.Fn.early(f)), Some{Gb.Block.hoist(x, H.Home.hoists(all))},
    P.find.skip(Hb.Home.enter(go, all), Gb.Blocks.early(all, H.Home.hoists(all)), Gb.Fn.early(f), F.home.none(go, all, Gb.Fn.early(f), n)), news(all, H.Home.hoists(all), f, x, k, e))

# In the program
# --------------

def part.or(+go: Bool, +g: Nt.Home, +bs: Bls(), +rest: Pts(), +h: Nt.Home, +all: Bls(), +f: Nt.Fn, +y: Fl.Block, +n: Tr(Fs.Parts.are_named(Con{Fs.Part{g, bs}, rest})), i: J.Among(Con{Fs.Part{g, bs}, rest}, h, all), +o: Tr(H.Fn.is_of(f, h)), +e: {Look(F.Both(go, all), f) == Some{y} : May()},
  ih: @j: J.Among(rest, h, all) -> {Look(Fs.Parts.blocks(Hb.Parts.enter(rest, go)), f) == Some{y} : May()}) -> {P.Find.or(Look(F.Both(go, bs), f), Look(Fs.Parts.blocks(Hb.Parts.enter(rest, go)), f)) == Some{y} : May()}:
  match i:
    case Inl{Tuple{_, q}}:
      %Equal.sym(May(), Look(F.Both(go, bs), f), Some{y}, (%Equal.sym(Bls(), bs, all, q) : {Look(F.Both(go, _), f) == Some{y} : May()}; e)) : {P.Find.or(_, Look(Fs.Parts.blocks(Hb.Parts.enter(rest, go)), f)) == Some{y} : May()}
      {==}
    case Inr{+j}:
      %Equal.sym(May(), Look(F.Both(go, bs), f), None{}, F.both.none(go, bs, g, f, Jb.named.of(g, bs, rest, n), Jb.named.rt(g, bs, rest, n), E.at.if(H.Fn.is_of(f, g), g, bs, rest, f, h, {==}, o, Jb.named.new(g, bs, rest, n), Jb.among.has(rest, h, all, j)))) : {P.Find.or(_, Look(Fs.Parts.blocks(Hb.Parts.enter(rest, go)), f)) == Some{y} : May()}
      ih(j)

# a block of the home h, among all parts of the other run
def parts(ps: Pts(), +go: Bool, +h: Nt.Home, +all: Bls(), +f: Nt.Fn, +y: Fl.Block, +n: Tr(Fs.Parts.are_named(ps)), i: J.Among(ps, h, all), +o: Tr(H.Fn.is_of(f, h)), +e: {Look(F.Both(go, all), f) == Some{y} : May()}) -> {Look(Fs.Parts.blocks(Hb.Parts.enter(ps, go)), f) == Some{y} : May()}:
  match ps:
    case Nil{}:
      Empty.absurd({None{} == Some{y} : May()}, i)
    case Con{Fs.Part{+g, +bs}, +rest}:
      +b = Fs.Parts.blocks(Hb.Parts.enter(rest, go))
      %Equal.sym(May(), Look(List.append(&2, Fl.Block, F.Both(go, bs), b), f), P.Find.or(Look(F.Both(go, bs), f), Look(b, f)), P.find.append(F.Both(go, bs), b, f)) : {_ == Some{y} : May()}
      part.or(go, g, bs, rest, h, all, f, y, n, i, o, e, j => parts(rest, go, h, all, f, y, Jb.named.rest(g, bs, rest, n), j, o, e))

def Rts(cs: Bls()) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{+b, rest}:
      Bool.and(H.Fn.is_rt(Jb.Name.of(b)), Rts(rest))

def rts.of(cs: Bls(), +u: Nat, +n: Tr(Fs.Blocks.are_of(cs, Nt.Home.rt{}, u))) -> Tr(Rts(cs)):
  match cs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      K.and.i(H.Fn.is_rt(Jb.Name.of(b)), Rts(rest), (%Equal.sym(Nt.Fn, Jb.Name.of(b), Nt.Fn.rt{u}, Jb.at.name(b, Nt.Fn.rt{u}, K.and.l(Fl.Block.is_at(b, Nt.Fn.rt{u}), Fs.Blocks.are_of(rest, Nt.Home.rt{}, 1n+u), n))) : Tr(H.Fn.is_rt(_)); {==}),
        rts.of(rest, 1n+u, K.and.r(Fl.Block.is_at(b, Nt.Fn.rt{u}), Fs.Blocks.are_of(rest, Nt.Home.rt{}, 1n+u), n)))

def not.rt(f: Nt.Fn, +h: Nt.Home, o: Tr(H.Fn.is_of(f, h))) -> {H.Fn.is_rt(f) == False{} : Bool}:
  match f:
    case Nt.Fn.def{_, _, _}:
      {==}
    case Nt.Fn.rt{_}:
      K.ff({True{} == False{} : Bool}, o)

def skip.if(z: Bool, +c: Fl.Block, +r: May(), +f: Nt.Fn, +a: May(), +q: {Fl.Block.is_at(c, f) == z : Bool}, +n: Tr(H.Fn.is_rt(Jb.Name.of(c))), +o: {H.Fn.is_rt(f) == False{} : Bool}, e: {r == a : May()}) -> {Fl.Block.find.if(z, c, u => r) == a : May()}:
  match z:
    case False{}:
      e
    case True{}:
      K.ft({Some{c} == a : May()}, Equal.trans(Bool, True{}, H.Fn.is_rt(f), False{}, Equal.sym(Bool, H.Fn.is_rt(f), True{}, (%Jb.at.name(c, f, q) : Tr(H.Fn.is_rt(_)); n)), o))

def skip(cs: Bls(), +xs: Bls(), +f: Nt.Fn, +a: May(), +n: Tr(Rts(cs)), +o: {H.Fn.is_rt(f) == False{} : Bool}, e: {Look(xs, f) == a : May()}) -> {Look(List.append(&2, Fl.Block, cs, xs), f) == a : May()}:
  match cs:
    case Nil{}:
      e
    case Con{+c, +rest}:
      skip.if(Fl.Block.is_at(c, f), c, Look(List.append(&2, Fl.Block, rest, xs), f), f, a, {==}, K.and.l(H.Fn.is_rt(Jb.Name.of(c)), Rts(rest), n), o, skip(rest, xs, f, a, K.and.r(H.Fn.is_rt(Jb.Name.of(c)), Rts(rest), n), o, e))

# the blocks of a program find what its parts have
def prog(+st: Bls(), +ps: Pts(), +f: Nt.Fn, +a: May(), +s: Tr(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), +o: {H.Fn.is_rt(f) == False{} : Bool}, e: {Look(Fs.Parts.blocks(ps), f) == a : May()}) -> {Look(Fs.Prog.blocks(Fs.Prog{st, ps}), f) == a : May()}:
  +b = Fs.Parts.blocks(ps)
  +b1 = List.append(&2, Fl.Block, st, b)
  +b2 = {Con{Fl.Rt.thunk(), b1} : Bls()}
  skip(Fl.Rt.blocks(), List.append(&2, Fl.Block, Fl.Rt.lists(), b2), f, a, {==}, o, skip(Fl.Rt.lists(), b2, f, a, {==}, o, skip([Fl.Rt.thunk()], b1, f, a, {==}, o, skip(st, b, f, a, rts.of(st, Fs.Prog.start(), s), o, e))))

# What a frame with an entry finds
# --------------------------------

def Atoms() -> Data:
  List<&2, Fl.Atom>

def Waits(+go: Bool, +st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +f: Nt.Fn, +g: Nt.Fn, +as: Atoms()) -> Data:
  Sigma<&2, &2, Nat, +n => Sigma<&2, &2, Fl.Code, +c =>
    K.P2(K.P2({Look(H.Old(Fs.Prog{st, ps}), f) == Some{Fl.Block{f, Fl.Way.frame{}, n, Fl.Code.push{g, as, c}}} : May()}, {Look(Hb.New(Fs.Prog{st, ps}, go), Gb.Fn.early(f)) == Some{Fl.Block{Gb.Fn.early(f), Fl.Way.frame{}, n, Gb.Code.hoist(c, H.Home.hoists(all))}} : May()}),
      K.P2(Tr(H.Code.is_framed(Fl.Code.push{g, as, c}, h, all)), K.P2(Tr(H.Atoms.are_early(as)), Tr(H.Atoms.are_below(as, n)))))>>

# the block x of the home, and its new one
def Both.of(+go: Bool, +ps: Pts(), +st: Bls(), +f: Nt.Fn, +t: Gb.Hoists(), +x: Fl.Block) -> Data:
  K.P2({Look(H.Old(Fs.Prog{st, ps}), f) == Some{x} : May()}, {Look(Hb.New(Fs.Prog{st, ps}, go), Gb.Fn.early(f)) == Some{Gb.Block.hoist(x, t)} : May()})

def body.some(+f: Nt.Fn, +n: Nat, +g: Nt.Fn, +as: Atoms(), +c: Fl.Code, +t: Gb.Hoists(), +x: Gb.Hoist, h: {Gb.Hoists.get(t, f) == Some{x} : Hm()}) -> {Gb.Block.hoist(Fl.Block{f, Fl.Way.frame{}, n, Fl.Code.push{g, as, c}}, t) == Fl.Block{Gb.Fn.early(f), Fl.Way.frame{}, n, Gb.Code.hoist(c, t)} : Fl.Block}:
  %Equal.sym(Hm(), Gb.Hoists.get(t, f), Some{x}, h) : {Fl.Block{Gb.Fn.early(f), Fl.Way.frame{}, n, Gb.Code.hoist(Gb.Body.hoist(Fl.Way.frame{}, _, Fl.Code.push{g, as, c}), t)} == Fl.Block{Gb.Fn.early(f), Fl.Way.frame{}, n, Gb.Code.hoist(c, t)} : Fl.Block}
  {==}

def kind.some(x: Fl.Block, +t: Gb.Hoists(), +f: Nt.Fn, +y: Gb.Hoist, +n: {Jb.Name.of(x) == f : Nt.Fn}, +h: {Gb.Hoists.get(t, f) == Some{y} : Hm()}) -> {Gb.Block.early(x, t) == Gb.Early.frame{} : Gb.Early}:
  match x:
    case Fl.Block{+f1, +w, +m, +c}:
      %Equal.sym(Hm(), Gb.Hoists.get(t, f1), Some{y}, (%Equal.sym(Nt.Fn, f1, f, n) : {Gb.Hoists.get(t, _) == Some{y} : Hm()}; h)) : {F.Kinds(_, Gb.Code.does(c, t)) == Gb.Early.frame{} : Gb.Early}
      {==}

def finds(+go: Bool, +st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +f: Nt.Fn, +x: Fl.Block, +y: Gb.Hoist, +i: J.Among(ps, h, all), +a: Tr(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), +n: Tr(Fs.Parts.are_named(ps)), +s: Tr(Nat.is_le(List.length(&2, Fl.Block, all), U32.to_nat(1048576))),
  +o: Tr(Fs.Blocks.are_of(all, h, 0n)), +r: Tr(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))), +q: {Gb.Hoists.get(H.Home.hoists(all), f) == Some{y} : Hm()}, +e: {Look(all, f) == Some{x} : May()}, w: Place(h, f)) -> Both.of(go, ps, st, f, H.Home.hoists(all), x):
  (+u, +p) = w
  +fo = {E.found.of(all, h, 0n, f, x, o, r, e) : Tr(H.Fn.is_of(f, h))}
  +t = H.Home.hoists(all)
  +eo = {Equal.trans(Bool, H.Fn.is_of(Gb.Fn.early(f), h), H.Fn.is_of(f, h), True{}, F.early.of(f, h), fo) : Tr(H.Fn.is_of(Gb.Fn.early(f), h))}
  (prog(st, ps, f, Some{x}, a, not.rt(f, h, fo), Equal.trans(May(), Look(Fs.Parts.blocks(ps), f), Look(all, f), Some{x},
      (%Equal.sym(Nt.Fn, f, Nt.Home.fn(h, u), p) : {Look(Fs.Parts.blocks(ps), _) == Look(all, _) : May()}; Jb.among.find(ps, h, all, u, i, n)), e)),
    prog(st, Hb.Parts.enter(ps, go), Gb.Fn.early(f), Some{Gb.Block.hoist(x, t)}, a, not.rt(Gb.Fn.early(f), h, eo),
      parts(ps, go, h, all, Gb.Fn.early(f), Gb.Block.hoist(x, t), n, i, eo, both(go, all, h, f, x, o, r, s, kind.some(x, t, f, y, E.found.name(all, f, x, e), q), e, (u, p)))))

def waits.is(+go: Bool, +st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +f: Nt.Fn, +f0: Nt.Fn, +g: Nt.Fn, +as: Atoms(), +n: Nat, +c: Fl.Code, +q: {Gb.Hoists.get(H.Home.hoists(all), f) == Some{Gb.Hoist{f0, g, as}} : Hm()}, v: Tr(H.Code.is_framed(Fl.Code.push{g, as, c}, h, all)), l: K.P2(Tr(H.Atoms.are_early(as)), Tr(H.Atoms.are_below(as, n))),
  b: Both.of(go, ps, st, f, H.Home.hoists(all), Fl.Block{f, Fl.Way.frame{}, n, Fl.Code.push{g, as, c}})) -> Waits(go, st, ps, h, all, f, g, as):
  (x, y) = b
  (n, (c, ((x, (%body.some(f, n, g, as, c, H.Home.hoists(all), Gb.Hoist{f0, g, as}, q) : {Look(Hb.New(Fs.Prog{st, ps}, go), Gb.Fn.early(f)) == Some{_} : May()}; y)), (v, l))))

def waits.of(+go: Bool, +st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +f: Nt.Fn, +f0: Nt.Fn, +g: Nt.Fn, +as: Atoms(), +x: Fl.Block, +q: {Gb.Hoists.get(H.Home.hoists(all), f) == Some{Gb.Hoist{f0, g, as}} : Hm()}, w: E.Fact(f, g, as, all, x), +u: Tr(H.Block.is_framed(x, h, all)), +b: Both.of(go, ps, st, f, H.Home.hoists(all), x)) -> Waits(go, st, ps, h, all, f, g, as):
  (+s, +l) = w
  +t = H.Home.hoists(all)
  Ta.start.is(x, z => @u: Tr(H.Block.is_framed(z, h, all)) -> @+l: Tr(Ta.Is.last(Ta.Size(z), Ta.All(all), f, g, as)) -> @b: Both.of(go, ps, st, f, t, z) -> Waits(go, st, ps, h, all, f, g, as), f, g, as, s,
    +n => +c => v => +l1 => b1 => waits.is(go, st, ps, h, all, f, f0, g, as, n, c, q, v, E.last.split(n, f, g, as, all, l1), b1))(u, l, b)

def waits.in(+go: Bool, +st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +f: Nt.Fn, +f0: Nt.Fn, +g: Nt.Fn, +as: Atoms(), +i: J.Among(ps, h, all), +a: Tr(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), +n: Tr(Fs.Parts.are_named(ps)),
  +s: Tr(Nat.is_le(List.length(&2, Fl.Block, all), U32.to_nat(1048576))), +q: {Gb.Hoists.get(H.Home.hoists(all), f) == Some{Gb.Hoist{f0, g, as}} : Hm()}, +o: Tr(Fs.Blocks.are_of(all, h, 0n)), +r: Tr(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))), +m: Tr(H.Blocks.are_framed(all, h, all)),
  w: K.P2({f0 == f : Nt.Fn}, Ta.Entry(all, Ta.All(all), Gb.Hoist{f0, g, as}))) -> Waits(go, st, ps, h, all, f, g, as):
  (+e, w1) = w
  (+x, w2) = w1
  (+d, w3) = w2
  +d1 = {(%e : {Look(all, _) == Some{x} : May()}; d) : {Look(all, f) == Some{x} : May()}}
  waits.of(go, st, ps, h, all, f, f0, g, as, x, q, (%e : E.Fact(_, g, as, all, x); w3), F.find.framed(all, h, all, f, x, m, d1), finds(go, st, ps, h, all, f, x, Gb.Hoist{f0, g, as}, i, a, n, s, o, r, q, d1, place(all, h, 0n, f, x, o, d1)))

# LAW: the blocks of a frame that has an entry
def waits(+go: Bool, +st: Bls(), +ps: Pts(), +h: Nt.Home, +all: Bls(), +f: Nt.Fn, +f0: Nt.Fn, +g: Nt.Fn, +as: Atoms(), +i: J.Among(ps, h, all), +a: Tr(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), +n: Tr(Fs.Parts.are_named(ps)), +m: Tr(H.Parts.are_framed(ps)),
  +s: Tr(Nat.is_le(List.length(&2, Fl.Block, all), U32.to_nat(1048576))), +q: {Gb.Hoists.get(H.Home.hoists(all), f) == Some{Gb.Hoist{f0, g, as}} : Hm()}) -> Waits(go, st, ps, h, all, f, g, as):
  +k = Jb.among.of(ps, h, all, i, n)
  +o = K.p2.fst(Tr(Fs.Blocks.are_of(all, h, 0n)), Tr(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))), k)
  +r = K.p2.snd(Tr(Fs.Blocks.are_of(all, h, 0n)), Tr(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))), k)
  waits.in(go, st, ps, h, all, f, f0, g, as, i, a, n, s, q, o, r, E.among.framed(ps, h, all, i, m), Ta.entry(all, h, o, f, Gb.Hoist{f0, g, as}, q))
