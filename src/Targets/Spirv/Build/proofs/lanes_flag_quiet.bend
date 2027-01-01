# The block of a frame with the flag 1 is quiet
# =============================================
#
# quiet: from the header of the frame f in the memory, with the flag 1, and the block a that the program has for f. The mark of f comes from the tables of one home (./lanes_flag_fork.bend). Its tables are made of
# the blocks of the home and of the new ones. A new one has a number that no block of the program has in this home, so the block is one of the program, which has one block for a name.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as Uw
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/bittree.bend as Bt
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/same.bend as Sa
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Select/forks.bend as Fk
import ../../../../Compiler/Select/proofs/find.bend as Fi
import ../../Link/proofs/rel.bend as Lr
import ../../../shared/word.bend as Wo
import ../group.bend as Gb
import ./both_find.bend as Bf
import ./lane_named_both.bend as Nb
import ./lane_named_bridge.bend as Br
import ./lanes_bodies.bend as Lb
import ./lanes_homes.bend as Lh
import ./lanes_marks.bend as M
import ./lanes_names.bend as Na
import ./lanes_program.bend as Pr
import ./lanes_record_code.bend as Rc
import ./lanes_words.bend as Lw
import ../../../../Compiler/Drive/proofs/run_blocks.bend as Rb
import ./lanes_flag_fork.bend as Ff

def Bs() -> Data:
  List<&2, Fl.Block>

def Pts() -> Data:
  List<&2, Fs.Part>

# b is one of the blocks
def In(bs: Bs(), +b: Fl.Block) -> Data:
  match bs:
    case Nil{}:
      Empty
    case Con{x, rest}:
      Gc.Alt({x == b : Fl.Block}, In(rest, b))

def in.at(xs: Bs(), +b: Fl.Block, +ys: Bs()) -> In(Na.On(xs, Con{b, ys}), b):
  match xs:
    case Nil{}:
      Inl{{==}}
    case Con{+x, +rest}:
      Inr{in.at(rest, b, ys)}

def in.left(xs: Bs(), +ys: Bs(), +b: Fl.Block, h: In(xs, b)) -> In(Na.On(xs, ys), b):
  match xs h:
    case Nil{} h0:
      Empty.absurd(In(ys, b), h0)
    case Con{+x, +rest} Inl{e}:
      Inl{e}
    case Con{+x, +rest} Inr{m}:
      Inr{in.left(rest, ys, b, m)}

def in.right(xs: Bs(), +ys: Bs(), +b: Fl.Block, h: In(ys, b)) -> In(Na.On(xs, ys), b):
  match xs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      Inr{in.right(rest, ys, b, h)}

def in.next(+x: Fl.Block, +rest: Bs(), +ys: Bs(), +b: Fl.Block, h: Gc.Alt(In(rest, b), In(ys, b))) -> Gc.Alt(In(Con{x, rest}, b), In(ys, b)):
  match h:
    case Inl{m}:
      Inl{Inr{m}}
    case Inr{m}:
      Inr{m}

def in.or(xs: Bs(), +ys: Bs(), +b: Fl.Block, h: In(Na.On(xs, ys), b)) -> Gc.Alt(In(xs, b), In(ys, b)):
  match xs h:
    case Nil{} h0:
      Inr{h0}
    case Con{+x, +rest} Inl{e}:
      Inl{Inl{e}}
    case Con{+x, +rest} Inr{m}:
      in.next(x, rest, ys, b, in.or(rest, ys, b, m))

def Split(+bs: Bs(), +b: Fl.Block) -> Data:
  Hp.Ex(Bs(), xs => Hp.Ex(Bs(), ys => {bs == Na.On(xs, Con{b, ys}) : Bs()}))

def split.con(+x: Fl.Block, +rest: Bs(), +b: Fl.Block, h: Split(rest, b)) -> Split(Con{x, rest}, b):
  (+xs, (+ys, e)) = h
  (Con{x, xs}, (ys, Equal.cong(Bs(), Bs(), z => Con{x, z}, rest, Na.On(xs, Con{b, ys}), e)))

def split(bs: Bs(), +b: Fl.Block, h: In(bs, b)) -> Split(bs, b):
  match bs h:
    case Nil{} h0:
      Empty.absurd(Split(Nil{}, b), h0)
    case Con{+x, +rest} Inl{e}:
      (Nil{}, (rest, Equal.cong(Fl.Block, Bs(), z => Con{z, rest}, x, b, e)))
    case Con{+x, +rest} Inr{m}:
      split.con(x, rest, b, split(rest, b, m))

# the program has one block for a name
def once.at(+bs: Bs(), +b: Fl.Block, +a: Na.Yes(Na.Apart(bs)), h: Split(bs, b)) -> {Fl.Block.find(bs, Fi.Name.of(b)) == Some{b} : Maybe<&2, Fl.Block>}:
  (+xs, (+ys, +e)) = h
  Na.once.in(bs, xs, b, ys, a, e)

# a name that no block has
def lacks.none(bs: Bs(), +f: Nt.Fn, +l: Na.Yes(Na.Lacks(bs, f))) -> {Fl.Block.find(bs, f) == None{} : Maybe<&2, Fl.Block>}:
  match bs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %Equal.sym(Bool, Fl.Block.is_at(x, f), False{}, K.not.t(Fl.Block.is_at(x, f), K.and.l(Bool.not(Fl.Block.is_at(x, f)), Na.Lacks(rest, f), l))) : {Fl.Block.find.if(_, x, z => Fl.Block.find(rest, f)) == None{} : Maybe<&2, Fl.Block>}
      lacks.none(rest, f, K.and.r(Bool.not(Fl.Block.is_at(x, f)), Na.Lacks(rest, f), l))

# The names of the new blocks
# ---------------------------

def Early(+h: Nt.Home, +b: Fl.Block) -> Data:
  Hp.Ex(Nat, u => {Fi.Name.of(b) == Nt.Home.fn(h, Nat.add(Bf.Big(), u)) : Nt.Fn})

def early.add(e: Gb.Early, +c: Fl.Block, +t: Gb.Hoists(), +l: Bs(), +b: Fl.Block, h: In(Gb.Blocks.add(e, c, t, l), b)) -> Gc.Alt({Gb.Block.hoist(c, t) == b : Fl.Block}, In(l, b)):
  match e:
    case Gb.Early.none{}:
      Inr{h}
    case Gb.Early.frame{}:
      h
    case Gb.Early.block{}:
      h

def early.one(+h: Nt.Home, +i: Nat, +c: Fl.Block, +t: Gb.Hoists(), +l: Bs(), +b: Fl.Block, +a: Na.Yes(Fl.Block.is_at(c, Nt.Home.fn(h, i))), +r: Nb.Own(h), x: Gc.Alt({Gb.Block.hoist(c, t) == b : Fl.Block}, In(l, b)), k: In(l, b) -> Early(h, b)) -> Early(h, b):
  match x:
    case Inl{e}:
      (i, (%e : {Fi.Name.of(_) == Nt.Home.fn(h, Nat.add(Bf.Big(), i)) : Nt.Fn}; Fi.at.name(Gb.Block.hoist(c, t), Nt.Home.fn(h, Nat.add(Bf.Big(), i)), Nb.new.at(c, t, h, i, a, r))))
    case Inr{m}:
      k(m)

def early(cs: Bs(), +t: Gb.Hoists(), +h: Nt.Home, +i: Nat, +o: Na.Yes(Fs.Blocks.are_of(cs, h, i)), +r: Nb.Own(h), +b: Fl.Block, m: In(Gb.Blocks.early(cs, t), b)) -> Early(h, b):
  match cs:
    case Nil{}:
      Empty.absurd(Early(h, b), m)
    case Con{+c, +rest}:
      +q = Fs.Blocks.are_of(rest, h, 1n+i)
      early.one(h, i, c, t, Gb.Blocks.early(rest, t), b, K.and.l(Fl.Block.is_at(c, Nt.Home.fn(h, i)), q, o), r, early.add(Gb.Block.early(c, t), c, t, Gb.Blocks.early(rest, t), b, m), z => early(rest, t, h, 1n+i, K.and.r(Fl.Block.is_at(c, Nt.Home.fn(h, i)), q, o), r, b, z))

# the number v is behind those of the home
def big.ne(i: Nat, n: Nat, v: Nat, +l: Gc.Le(Nat.add(i, 1n+n), v)) -> {Nat.is_eq(i, v) == False{} : Bool}:
  match i v:
    case 0n 0n:
      K.ff({True{} == False{} : Bool}, l)
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+(+i0) 1n+(+v0):
      big.ne(i0, n, v0, l)

def big.lacks(bs: Bs(), +h: Nt.Home, +i: Nat, +v: Nat, +a: Na.Yes(Fs.Blocks.are_of(bs, h, i)), +l: Gc.Le(Nat.add(i, List.length(&2, Fl.Block, bs)), v)) -> Na.Yes(Na.Lacks(bs, Nt.Home.fn(h, v))):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +n = List.length(&2, Fl.Block, rest)
      +q = Fs.Blocks.are_of(rest, h, 1n+i)
      K.and.i(Bool.not(Fl.Block.is_at(b, Nt.Home.fn(h, v))), Na.Lacks(rest, Nt.Home.fn(h, v)),
        Na.named.not(b, Nt.Home.fn(h, v), Nt.Home.fn(h, i), K.and.l(Fl.Block.is_at(b, Nt.Home.fn(h, i)), q, a), Equal.trans(Bool, Nt.Fn.is_eq(Nt.Home.fn(h, i), Nt.Home.fn(h, v)), Nat.is_eq(i, v), False{}, Rb.fn.number(h, i, v), big.ne(i, n, v, l))),
        big.lacks(rest, h, 1n+i, v, K.and.r(Fl.Block.is_at(b, Nt.Home.fn(h, i)), q, a), (%K.add.succ(i, n) : Gc.Le(_, v); l)))

# The home in the program
# -----------------------

# the part of the home h has the blocks bs
def Part(ps: Pts(), +h: Nt.Home, +bs: Bs()) -> Data:
  match ps:
    case Nil{}:
      Empty
    case Con{Fs.Part{g, cs}, rest}:
      Gc.Alt(Gc.And({g == h : Nt.Home}, {cs == bs : Bs()}), Part(rest, h, bs))

def or.yes(a: Bool, +b: Bool, h: Na.Yes(b)) -> Na.Yes(Bool.or(a, b)):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def part.has(ps: Pts(), +h: Nt.Home, +bs: Bs(), i: Part(ps, h, bs)) -> Na.Yes(Fs.Parts.has(ps, h)):
  match ps i:
    case Nil{} i0:
      Empty.absurd(Na.Yes(False{}), i0)
    case Con{Fs.Part{+g, +cs}, +rest} Inl{Tuple{+e, _}}:
      %e : Na.Yes(Bool.or(Nt.Home.is_eq(g, _), Fs.Parts.has(rest, _)))
      %Equal.sym(Bool, Nt.Home.is_eq(g, g), True{}, Sa.home.refl(g)) : Na.Yes(Bool.or(_, Fs.Parts.has(rest, g)))
      {==}
    case Con{Fs.Part{+g, +cs}, +rest} Inr{m}:
      or.yes(Nt.Home.is_eq(g, h), Fs.Parts.has(rest, h), part.has(rest, h, bs, m))

def ne.if(z: Bool, +g: Nt.Home, +h: Nt.Home, +rest: Pts(), +e: {Nt.Home.is_eq(g, h) == z : Bool}, +n: Na.No(Fs.Parts.has(rest, g)), +y: Na.Yes(Fs.Parts.has(rest, h))) -> Na.No(z):
  match z:
    case False{}:
      {==}
    case True{}:
      Equal.trans(Bool, True{}, Fs.Parts.has(rest, g), False{}, Equal.sym(Bool, Fs.Parts.has(rest, g), True{}, (%Equal.sym(Nt.Home, g, h, Sa.home.eq(g, h, e)) : Na.Yes(Fs.Parts.has(rest, _)); y)), n)

# what are_named says of the first part
def Own.part(+g: Nt.Home, +cs: Bs(), +rest: Pts()) -> Data:
  Gc.And(Gc.And(Na.Yes(Bool.not(Nt.Home.is_eq(g, Nt.Home.rt{}))), Na.No(Fs.Parts.has(rest, g))), Gc.And(Na.Yes(Fs.Blocks.are_of(cs, g, 0n)), Na.Yes(Fs.Parts.are_named(rest))))

def own.part(+g: Nt.Home, +cs: Bs(), +rest: Pts(), +n: Na.Yes(Fs.Parts.are_named(Con{Fs.Part{g, cs}, rest}))) -> Own.part(g, cs, rest):
  +x = Bool.not(Nt.Home.is_eq(g, Nt.Home.rt{}))
  +y = Bool.not(Fs.Parts.has(rest, g))
  +z = Fs.Blocks.are_of(cs, g, 0n)
  +a1 = K.and.l(x && y && z, Fs.Parts.are_named(rest), n)
  +a2 = K.and.l(x && y, z, a1)
  ((K.and.l(x, y, a2), K.not.t(Fs.Parts.has(rest, g), K.and.r(x, y, a2))), (K.and.r(x && y, z, a1), K.and.r(x && y && z, Fs.Parts.are_named(rest), n)))

def own.a(+g: Nt.Home, +cs: Bs(), +rest: Pts(), h: Own.part(g, cs, rest)) -> Na.Yes(Bool.not(Nt.Home.is_eq(g, Nt.Home.rt{}))):
  ((+x, _), _) = h
  x

def own.b(+g: Nt.Home, +cs: Bs(), +rest: Pts(), h: Own.part(g, cs, rest)) -> Na.No(Fs.Parts.has(rest, g)):
  ((_, +x), _) = h
  x

def own.c(+g: Nt.Home, +cs: Bs(), +rest: Pts(), h: Own.part(g, cs, rest)) -> Na.Yes(Fs.Blocks.are_of(cs, g, 0n)):
  (_, (+x, _)) = h
  x

def own.d(+g: Nt.Home, +cs: Bs(), +rest: Pts(), h: Own.part(g, cs, rest)) -> Na.Yes(Fs.Parts.are_named(rest)):
  (_, (_, +x)) = h
  x

def part.own(ps: Pts(), +h: Nt.Home, +bs: Bs(), +n: Na.Yes(Fs.Parts.are_named(ps)), i: Part(ps, h, bs)) -> Gc.And(Nb.Own(h), Na.Yes(Fs.Blocks.are_of(bs, h, 0n))):
  match ps i:
    case Nil{} i0:
      Empty.absurd(Gc.And(Nb.Own(h), Na.Yes(Fs.Blocks.are_of(bs, h, 0n))), i0)
    case Con{Fs.Part{+g, +cs}, +rest} Inl{Tuple{+e, +q}}:
      +x = own.a(g, cs, rest, own.part(g, cs, rest, n))
      +z = own.c(g, cs, rest, own.part(g, cs, rest, n))
      %e : Gc.And(Nb.Own(_), Na.Yes(Fs.Blocks.are_of(bs, _, 0n)))
      %q : Gc.And(Nb.Own(g), Na.Yes(Fs.Blocks.are_of(_, g, 0n)))
      (x, z)
    case Con{Fs.Part{+g, +cs}, +rest} Inr{m}:
      +r = own.d(g, cs, rest, own.part(g, cs, rest, n))
      part.own(rest, h, bs, r, m)

def part.in(ps: Pts(), +h: Nt.Home, +bs: Bs(), i: Part(ps, h, bs), +b: Fl.Block, m: In(bs, b)) -> In(Fs.Parts.blocks(ps), b):
  match ps i:
    case Nil{} i0:
      Empty.absurd(In(Nil{}, b), i0)
    case Con{Fs.Part{+g, +cs}, +rest} Inl{Tuple{_, +q}}:
      in.left(cs, Fs.Parts.blocks(rest), b, (%Equal.sym(Bs(), cs, bs, q) : In(_, b); m))
    case Con{Fs.Part{+g, +cs}, +rest} Inr{j}:
      in.right(cs, Fs.Parts.blocks(rest), b, part.in(rest, h, bs, j, b, m))

def part.lacks(ps: Pts(), +h: Nt.Home, +bs: Bs(), +v: Nat, +l: Gc.Le(List.length(&2, Fl.Block, bs), v), +n: Na.Yes(Fs.Parts.are_named(ps)), i: Part(ps, h, bs)) -> Na.Yes(Na.Lacks(Fs.Parts.blocks(ps), Nt.Home.fn(h, v))):
  match ps i:
    case Nil{} i0:
      {==}
    case Con{Fs.Part{+g, +cs}, +rest} Inl{Tuple{+e, +q}}:
      +y = own.b(g, cs, rest, own.part(g, cs, rest, n))
      +z = own.c(g, cs, rest, own.part(g, cs, rest, n))
      +r = own.d(g, cs, rest, own.part(g, cs, rest, n))
      %e : Na.Yes(Na.Lacks(Na.On(cs, Fs.Parts.blocks(rest)), Nt.Home.fn(_, v)))
      Na.lacks.on(cs, Fs.Parts.blocks(rest), Nt.Home.fn(g, v), big.lacks(cs, g, 0n, v, z, (%Equal.sym(Bs(), cs, bs, q) : Gc.Le(List.length(&2, Fl.Block, _), v); l)), Na.parts.lacks(rest, g, v, y, r))
    case Con{Fs.Part{+g, +cs}, +rest} Inr{+m}:
      +y = own.b(g, cs, rest, own.part(g, cs, rest, n))
      +z = own.c(g, cs, rest, own.part(g, cs, rest, n))
      +r = own.d(g, cs, rest, own.part(g, cs, rest, n))
      Na.lacks.on(cs, Fs.Parts.blocks(rest), Nt.Home.fn(h, v), Na.other.lacks(cs, g, 0n, h, v, ne.if(Nt.Home.is_eq(g, h), g, h, rest, {==}, y, part.has(rest, h, bs, m)), z), part.lacks(rest, h, bs, v, l, r, m))

# The whole program
# -----------------

def Whole(+st: Bs(), +ps: Pts()) -> Bs():
  Fs.Prog.blocks(Fs.Prog{st, ps})

def rt.lacks(h: Nt.Home, +v: Nat, r: Nb.Own(h)) -> Na.Yes(Na.Lacks(Fi.Prog.rt(), Nt.Home.fn(h, v))):
  match h:
    case Nt.Home.rt{}:
      K.ff(Na.Yes(Na.Lacks(Fi.Prog.rt(), Nt.Fn.rt{v})), r)
    case Nt.Home.def{+s, +k}:
      {==}

def not.sym(z: Bool, +g: Nt.Home, +h: Nt.Home, +e: {Nt.Home.is_eq(g, h) == z : Bool}, +r: Na.Yes(Bool.not(Nt.Home.is_eq(h, g)))) -> Na.No(z):
  match z:
    case False{}:
      {==}
    case True{}:
      K.ff(Na.No(True{}), (%Sa.home.refl(h) : Na.Yes(Bool.not(_)); (%Sa.home.eq(g, h, e) : Na.Yes(Bool.not(Nt.Home.is_eq(h, _))); r)))

# LEMMA: the program has no block with the number v of the home, when v is behind its blocks
def whole.lacks(+st: Bs(), +ps: Pts(), +h: Nt.Home, +bs: Bs(), +v: Nat, +l: Gc.Le(List.length(&2, Fl.Block, bs), v), +s: Na.Yes(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), +n: Na.Yes(Fs.Parts.are_named(ps)), +r: Nb.Own(h), i: Part(ps, h, bs)) ->
  Na.Yes(Na.Lacks(Whole(st, ps), Nt.Home.fn(h, v))):
  Na.lacks.on(Fi.Prog.rt(), Na.On(st, Fs.Parts.blocks(ps)), Nt.Home.fn(h, v), rt.lacks(h, v, r),
    Na.lacks.on(st, Fs.Parts.blocks(ps), Nt.Home.fn(h, v), Na.other.lacks(st, Nt.Home.rt{}, Fs.Prog.start(), h, v, not.sym(Nt.Home.is_eq(Nt.Home.rt{}, h), Nt.Home.rt{}, h, {==}, r), s), part.lacks(ps, h, bs, v, l, n, i)))

def Quiet(+a: Fl.Block) -> Data:
  Na.Yes(Fk.Block.is_quiet(a))

def some.none(-X: Type, +m: Maybe<&2, Fl.Block>, +a: Fl.Block, h: {m == Some{a} : Maybe<&2, Fl.Block>}, n: {m == None{} : Maybe<&2, Fl.Block>}) -> X:
  K.none.some(Fl.Block, X, a, Equal.trans(Maybe<&2, Fl.Block>, None{}, m, Some{a}, Equal.sym(Maybe<&2, Fl.Block>, m, None{}, n), h))

# a new block has no name of the program
def new.at(+st: Bs(), +ps: Pts(), +h: Nt.Home, +bs: Bs(), +f: Nt.Fn, +a: Fl.Block, +b: Fl.Block, +nb: {Fi.Name.of(b) == f : Nt.Fn}, +s: Na.Yes(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), +n: Na.Yes(Fs.Parts.are_named(ps)), +r: Nb.Own(h), +i: Part(ps, h, bs),
  +l: Gc.Le(List.length(&2, Fl.Block, bs), Bf.Big()), +e: {Fl.Block.find(Whole(st, ps), f) == Some{a} : Maybe<&2, Fl.Block>}, x: Early(h, b)) -> Empty:
  (+u, +q) = x
  some.none(Empty, Fl.Block.find(Whole(st, ps), f), a, e,
    (%Equal.trans(Nt.Fn, Nt.Home.fn(h, Nat.add(Bf.Big(), u)), Fi.Name.of(b), f, Equal.sym(Nt.Fn, Fi.Name.of(b), Nt.Home.fn(h, Nat.add(Bf.Big(), u)), q), nb) : {Fl.Block.find(Whole(st, ps), _) == None{} : Maybe<&2, Fl.Block>};
      lacks.none(Whole(st, ps), Nt.Home.fn(h, Nat.add(Bf.Big(), u)), whole.lacks(st, ps, h, bs, Nat.add(Bf.Big(), u), K.le.trans(List.length(&2, Fl.Block, bs), Bf.Big(), Nat.add(Bf.Big(), u), l, K.le.add(Bf.Big(), u)), s, n, r, i))))

def new.if(+st: Bs(), +ps: Pts(), +h: Nt.Home, +bs: Bs(), +f: Nt.Fn, +a: Fl.Block, +b: Fl.Block, +nb: {Fi.Name.of(b) == f : Nt.Fn}, +s: Na.Yes(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), +n: Na.Yes(Fs.Parts.are_named(ps)), +r: Nb.Own(h), +o: Na.Yes(Fs.Blocks.are_of(bs, h, 0n)), +i: Part(ps, h, bs),
  +e: {Fl.Block.find(Whole(st, ps), f) == Some{a} : Maybe<&2, Fl.Block>}, +m: In(Lh.Added(bs), b), t: Br.Tested(bs)) -> Empty:
  match t:
    case Inl{+l}:
      new.at(st, ps, h, bs, f, a, b, nb, s, n, r, i, K.lt.weak(List.length(&2, Fl.Block, bs), Bf.Big(), K.le.lt(List.length(&2, Fl.Block, bs), Bf.Big(), l)), e, early(bs, Gb.Blocks.hoists(bs), h, 0n, o, r, b, m))
    case Inr{z}:
      %Br.early.no(bs) : In(_, b)
      (%z : In(Gb.Blocks.early(bs, _), b); m)

def old.at(+st: Bs(), +ps: Pts(), +f: Nt.Fn, +a: Fl.Block, +b: Fl.Block, +nb: {Fi.Name.of(b) == f : Nt.Fn}, +qb: Quiet(b), +s: Na.Yes(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), +n: Na.Yes(Fs.Parts.are_named(ps)), +e: {Fl.Block.find(Whole(st, ps), f) == Some{a} : Maybe<&2, Fl.Block>}, m: In(Whole(st, ps), b)) -> Quiet(a):
  %K.some.inj(Fl.Block, b, a, Equal.trans(Maybe<&2, Fl.Block>, Some{b}, Fl.Block.find(Whole(st, ps), f), Some{a}, Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(Whole(st, ps), f), Some{b},
    (%nb : {Fl.Block.find(Whole(st, ps), _) == Some{b} : Maybe<&2, Fl.Block>}; once.at(Whole(st, ps), b, Na.whole.apart(st, ps, s, n), split(Whole(st, ps), b, m)))), e)) : Quiet(_)
  qb

def table.or(+st: Bs(), +ps: Pts(), +h: Nt.Home, +bs: Bs(), +f: Nt.Fn, +a: Fl.Block, +b: Fl.Block, +nb: {Fi.Name.of(b) == f : Nt.Fn}, +qb: Quiet(b), +s: Na.Yes(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), +n: Na.Yes(Fs.Parts.are_named(ps)), +i: Part(ps, h, bs),
  +e: {Fl.Block.find(Whole(st, ps), f) == Some{a} : Maybe<&2, Fl.Block>}, m: Gc.Alt(In(bs, b), In(Lh.Added(bs), b)), ro: Gc.And(Nb.Own(h), Na.Yes(Fs.Blocks.are_of(bs, h, 0n)))) -> Quiet(a):
  match m:
    case Inl{x}:
      old.at(st, ps, f, a, b, nb, qb, s, n, e, in.right(Fi.Prog.rt(), Na.On(st, Fs.Parts.blocks(ps)), b, in.right(st, Fs.Parts.blocks(ps), b, part.in(ps, h, bs, i, b, x))))
    case Inr{+x}:
      (+r, +o) = ro
      Empty.absurd(Quiet(a), new.if(st, ps, h, bs, f, a, b, nb, s, n, r, o, i, e, x, Br.tested(bs)))

def table.of(+st: Bs(), +ps: Pts(), +h: Nt.Home, +bs: Bs(), +f: Nt.Fn, +a: Fl.Block, +s: Na.Yes(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), +n: Na.Yes(Fs.Parts.are_named(ps)), +i: Part(ps, h, bs), +e: {Fl.Block.find(Whole(st, ps), f) == Some{a} : Maybe<&2, Fl.Block>},
  w: Hp.Ex(Fk.Entry, y => M.Of(Lh.Tables(bs), f, y))) -> Quiet(a):
  (+y, (+xs, (+k, (+c, (+ys, (q, (_, +z))))))) = w
  +b = {Fl.Block{f, Fl.Way.frame{}, k, c} : Fl.Block}
  table.or(st, ps, h, bs, f, a, b, {==}, z, s, n, i, e, in.or(bs, Lh.Added(bs), b, (%Equal.sym(Bs(), Lh.Tables(bs), Na.On(xs, Con{b, ys}), q) : In(_, b); in.at(xs, b, ys))), part.own(ps, h, bs, n, i))

# qs: the parts from one on
def parts(qs: Pts(), +st: Bs(), +ps: Pts(), +f: Nt.Fn, +a: Fl.Block, +s: Na.Yes(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), +n: Na.Yes(Fs.Parts.are_named(ps)), +e: {Fl.Block.find(Whole(st, ps), f) == Some{a} : Maybe<&2, Fl.Block>}, sub: @+h: Nt.Home -> @+bs: Bs() -> Part(qs, h, bs) -> Part(ps, h, bs), h: Ff.Homes.have(qs, f)) -> Quiet(a):
  match qs h:
    case Nil{} h0:
      Empty.absurd(Quiet(a), h0)
    case Con{Fs.Part{+g, +bs}, +rest} Inl{x}:
      table.of(st, ps, g, bs, f, a, s, n, sub(g)(bs)(Inl{({==}, {==})}), e, M.flag()(Lh.Tables(bs), Gb.Blocks.loud(Lh.Tables(bs), Bt.BitTree.none{}), f, x))
    case Con{Fs.Part{+g, +bs}, +rest} Inr{x}:
      parts(rest, st, ps, f, a, s, n, e, +h => +cs => i => sub(h)(cs)(Inr{i}), x)

# The header
# ----------

def no.bit(-X: Type, h: {Uw.Bit(Lr.Bits(False{}, False{})) == True{} : Bool}) -> X:
  K.ft(X, Equal.sym(Bool, False{}, True{}, h))

def forks.of(+ms: Lr.Marks(), +f: Nt.Fn, h: Gc.Alt(Ff.Forks(ms, f), {Uw.Bit(Lr.Bits(False{}, False{})) == True{} : Bool})) -> Ff.Forks(ms, f):
  match h:
    case Inl{x}:
      x
    case Inr{y}:
      no.bit(Ff.Forks(ms, f), y)

def bit.or(x: U32, y: U32, h: {Uw.Bit(U32.or(x, y)) == True{} : Bool}, e: {Uw.Bit(x) == False{} : Bool}) -> {Uw.Bit(y) == True{} : Bool}:
  match x y:
    case U32{WCon{True{}, +p}} U32{WCon{+d, +q}}:
      K.ft({d == True{} : Bool}, e)
    case U32{WCon{False{}, +p}} U32{WCon{+d, +q}}:
      h

def bit.hdr(+m: Nat) -> {Uw.Bit(Wo.High.hdr(m)) == False{} : Bool}:
  Lw.even(U32.shln(Wo.Kind.hdr(m), 6n))

def flag.if(z: Bool, +m: Nat, +y: U32, h: {Uw.Bit(Bool.pick(U32, z, U32.or(Wo.High.hdr(m), y), Wo.High.hdr(m))) == True{} : Bool}) -> {Uw.Bit(y) == True{} : Bool}:
  match z:
    case True{}:
      bit.or(Wo.High.hdr(m), y, h, bit.hdr(m))
    case False{}:
      K.ft({Uw.Bit(y) == True{} : Bool}, Equal.trans(Bool, True{}, Uw.Bit(Wo.High.hdr(m)), False{}, Equal.sym(Bool, Uw.Bit(Wo.High.hdr(m)), True{}, h), bit.hdr(m)))

def waits.if(b: Bool, +w: Word(Nu.n31()), h: {U32.is_ne(Bool.to_u32(Uw.Bit(U32{WCon{b, w}})), 0) == True{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.ft({False{} == True{} : Bool}, Equal.sym(Bool, False{}, True{}, h))

def waits.bit(x: U32, h: {Rc.Waits(x) == True{} : Bool}) -> {Uw.Bit(x) == True{} : Bool}:
  match x:
    case U32{WCon{+b, +w}}:
      waits.if(b, w, (%Uw.and.one(U32{WCon{b, w}}) : {U32.is_ne(_, 0) == True{} : Bool}; h))

# LEMMA
def quiet(+n: Lr.Nums, +y: Rt.Layout, +st: Bs(), +ps: Pts(), +m: Nat, +f: Nt.Fn, +lo: U32, +hi: U32, +a: Fl.Block, +nd: Fi.Named(st, ps), +e: {Fl.Block.find(Whole(st, ps), f) == Some{a} : Maybe<&2, Fl.Block>}, h: Lr.Header(Lw.Marked(n, Pr.Marks(y, st, ps)), m, f, lo, hi), w: {Rc.Waits(hi) == True{} : Bool}) -> Quiet(a):
  (+s, +na) = nd
  (+c, (_, (_, q))) = h
  parts(ps, st, ps, f, a, s, na, e, +g => +bs => i => i, Ff.homes(ps, y, st, f, forks.of(Pr.Marks(y, st, ps), f, Ff.finds(Pr.Marks(y, st, ps), c, f, Lr.Bits(False{}, False{}),
    flag.if(Gb.High.is_frame(Wo.High.hdr(m)), m, Lr.Marks.bits(Pr.Marks(y, st, ps), c, f), (%q : {Uw.Bit(_) == True{} : Bool}; waits.bit(hi, w)))))))
