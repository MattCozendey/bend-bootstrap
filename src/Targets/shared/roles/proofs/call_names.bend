# roles: the law reads the number of each frame of a program as this frame
# ========================================================================
#
# The name of a function has the number of its block as a U32 (../names.bend, Fn.name). So two frames of one def, 2^32
# blocks apart, have one name, and one number: no list of names can tell them apart. Small says that no number is so large,
# and the build of a role tests it (Nm.Names.are_few).

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Names/impl.bend as Nn
import ../../../../Compiler/Names/proof.bend as Np
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../Pair/body.bend as B
import ../../label.bend as Lb
import ../../proofs/label_cells.bend as La
import ../../proofs/label_laws.bend as Ll
import ../../proofs/label_names.bend as O
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/double.bend as Db
import ../../../../Shared/proofs/u32.bend as U
import ../names.bend as Nm
import ../cut.bend as Cu
import ../../../../Session/Server/proofs/wire.bend as R
import ./names_fine.bend as Nf
import ./names_spec.bend as Ns
import ./call_spec.bend as C

def Fns() -> Data:
  List<&2, Nt.Fn>

# A name says its function
# ------------------------

def Fits(+u: Nat) -> Data:
  {U32.to_nat(U32.from_nat(u)) == u : Nat}

def Fn.fits(f: Nt.Fn) -> Data:
  match f:
    case Nt.Fn.rt{+u}: Fits(u)
    case Nt.Fn.def{_, _, +u}: Fits(u)

def Small(fs: Fns()) -> Data:
  match fs:
    case Nil{}: Unit
    case Con{f, rest}: Gc.And(Fn.fits(f), Small(rest))

def Byte0(k: Nm.Name()) -> U32:
  match k:
    case Con{a, _}: Sd.Byte.to_u32(a)
    case Nil{}: 0

def Back(k: Nm.Name()) -> U32:
  match k:
    case Con{_, Con{a, Con{b, Con{c, Con{d, _}}}}}: R.Cat(a, b, c, d)
    case _: 0

def Tail(k: Nm.Name()) -> Nm.Name():
  match k:
    case Con{_, Con{_, Con{_, Con{_, Con{_, r}}}}}: r
    case _: Nil{}

def num.same(+u: Nat, +v: Nat, +fu: Fits(u), +fv: Fits(v), +e: {U32.from_nat(u) == U32.from_nat(v) : U32}) -> {u == v : Nat}:
  Equal.trans(Nat, u, U32.to_nat(U32.from_nat(u)), v, Equal.sym(Nat, U32.to_nat(U32.from_nat(u)), u, fu), Equal.trans(Nat, U32.to_nat(U32.from_nat(u)), U32.to_nat(U32.from_nat(v)), v, Equal.cong(U32, Nat, x => U32.to_nat(x), U32.from_nat(u), U32.from_nat(v), e), fv))

def back.of(+a: Word(8n), +x: U32, +k: Nm.Name()) -> {Back(Con{a, Nm.Number.name(x, k)}) == x : U32}:
  R.number.cat(x)

# the numbers of two names that are the same
def back.same(+a: Word(8n), +b: Word(8n), +u: Nat, +v: Nat, +j: Nm.Name(), +k: Nm.Name(), +fu: Fits(u), +fv: Fits(v), +e: {Con{a, Nm.Number.name(U32.from_nat(u), j)} == Con{b, Nm.Number.name(U32.from_nat(v), k)} : Nm.Name()}) -> {u == v : Nat}:
  num.same(u, v, fu, fv, Equal.trans(U32, U32.from_nat(u), Back(Con{a, Nm.Number.name(U32.from_nat(u), j)}), U32.from_nat(v), Equal.sym(U32, Back(Con{a, Nm.Number.name(U32.from_nat(u), j)}), U32.from_nat(u), back.of(a, U32.from_nat(u), j)),
    Equal.trans(U32, Back(Con{a, Nm.Number.name(U32.from_nat(u), j)}), Back(Con{b, Nm.Number.name(U32.from_nat(v), k)}), U32.from_nat(v), Equal.cong(Nm.Name(), U32, x => Back(x), Con{a, Nm.Number.name(U32.from_nat(u), j)}, Con{b, Nm.Number.name(U32.from_nat(v), k)}, e), back.of(b, U32.from_nat(v), k))))

def side.no(-d: Data, +j: Nm.Name(), +k: Nm.Name(), +ne: {U32.is_eq(Byte0(j), Byte0(k)) == False{} : Bool}, +e: {j == k : Nm.Name()}) -> d:
  K.ft(d, Equal.trans(Bool, True{}, U32.is_eq(Byte0(k), Byte0(k)), False{}, Equal.sym(Bool, U32.is_eq(Byte0(k), Byte0(k)), True{}, Nf.eq.refl(Byte0(k))), (%e : {U32.is_eq(Byte0(_), Byte0(k)) == False{} : Bool}; ne)))

def side.same(s: Nt.Side, t: Nt.Side, +u: Nat, +v: Nat, +j: Nm.Name(), +k: Nm.Name(), +e: {Nm.Fn.name(Nt.Fn.def{s, j, u}) == Nm.Fn.name(Nt.Fn.def{t, k, v}) : Nm.Name()}) -> {s == t : Nt.Side}:
  match s t e:
    case Nt.Side.call{} Nt.Side.call{} _: {==}
    case Nt.Side.value{} Nt.Side.value{} _: {==}
    case Nt.Side.tree{} Nt.Side.tree{} _: {==}
    case Nt.Side.call{} Nt.Side.value{} +e1: side.no({Nt.Side.call{} == Nt.Side.value{} : Nt.Side}, Nm.Fn.name(Nt.Fn.def{Nt.Side.call{}, j, u}), Nm.Fn.name(Nt.Fn.def{Nt.Side.value{}, k, v}), {==}, e1)
    case Nt.Side.call{} Nt.Side.tree{} +e1: side.no({Nt.Side.call{} == Nt.Side.tree{} : Nt.Side}, Nm.Fn.name(Nt.Fn.def{Nt.Side.call{}, j, u}), Nm.Fn.name(Nt.Fn.def{Nt.Side.tree{}, k, v}), {==}, e1)
    case Nt.Side.value{} Nt.Side.call{} +e1: side.no({Nt.Side.value{} == Nt.Side.call{} : Nt.Side}, Nm.Fn.name(Nt.Fn.def{Nt.Side.value{}, j, u}), Nm.Fn.name(Nt.Fn.def{Nt.Side.call{}, k, v}), {==}, e1)
    case Nt.Side.value{} Nt.Side.tree{} +e1: side.no({Nt.Side.value{} == Nt.Side.tree{} : Nt.Side}, Nm.Fn.name(Nt.Fn.def{Nt.Side.value{}, j, u}), Nm.Fn.name(Nt.Fn.def{Nt.Side.tree{}, k, v}), {==}, e1)
    case Nt.Side.tree{} Nt.Side.call{} +e1: side.no({Nt.Side.tree{} == Nt.Side.call{} : Nt.Side}, Nm.Fn.name(Nt.Fn.def{Nt.Side.tree{}, j, u}), Nm.Fn.name(Nt.Fn.def{Nt.Side.call{}, k, v}), {==}, e1)
    case Nt.Side.tree{} Nt.Side.value{} +e1: side.no({Nt.Side.tree{} == Nt.Side.value{} : Nt.Side}, Nm.Fn.name(Nt.Fn.def{Nt.Side.tree{}, j, u}), Nm.Fn.name(Nt.Fn.def{Nt.Side.value{}, k, v}), {==}, e1)

def side.byte(s: Nt.Side) -> {U32.is_eq(Sd.Byte.to_u32(Sd.Byte.from_u32(Nm.Side.byte(s))), 0) == False{} : Bool}:
  match s:
    case Nt.Side.call{}: {==}
    case Nt.Side.value{}: {==}
    case Nt.Side.tree{}: {==}

def def.same(+s: Nt.Side, +t: Nt.Side, +j: Nm.Name(), +k: Nm.Name(), +u: Nat, +v: Nat, +es: {s == t : Nt.Side}, +ek: {j == k : Nm.Name()}, +eu: {u == v : Nat}) -> {Nt.Fn.def{s, j, u} == Nt.Fn.def{t, k, v} : Nt.Fn}:
  %es : {Nt.Fn.def{s, j, u} == Nt.Fn.def{_, k, v} : Nt.Fn}
  %ek : {Nt.Fn.def{s, j, u} == Nt.Fn.def{s, _, v} : Nt.Fn}
  %eu : {Nt.Fn.def{s, j, u} == Nt.Fn.def{s, j, _} : Nt.Fn}
  {==}

# FACT
def fn.same(f: Nt.Fn, g: Nt.Fn, ff: Fn.fits(f), fg: Fn.fits(g), e: {Nm.Fn.name(f) == Nm.Fn.name(g) : Nm.Name()}) -> {f == g : Nt.Fn}:
  match f g ff fg e:
    case Nt.Fn.rt{+u} Nt.Fn.rt{+v} +fu +fv +e1: Equal.cong(Nat, Nt.Fn, n => Nt.Fn.rt{n}, u, v, back.same(Sd.Byte.from_u32(0), Sd.Byte.from_u32(0), u, v, Nil{}, Nil{}, fu, fv, e1))
    case Nt.Fn.def{+s, +j, +u} Nt.Fn.def{+t, +k, +v} +fu +fv +e1:
      def.same(s, t, j, k, u, v, side.same(s, t, u, v, j, k, e1), Equal.cong(Nm.Name(), Nm.Name(), x => Tail(x), Nm.Fn.name(Nt.Fn.def{s, j, u}), Nm.Fn.name(Nt.Fn.def{t, k, v}), e1), back.same(Sd.Byte.from_u32(Nm.Side.byte(s)), Sd.Byte.from_u32(Nm.Side.byte(t)), u, v, j, k, fu, fv, e1))
    case Nt.Fn.def{+s, +j, +u} Nt.Fn.rt{+v} _ _ +e1: side.no({Nt.Fn.def{s, j, u} == Nt.Fn.rt{v} : Nt.Fn}, Nm.Fn.name(Nt.Fn.def{s, j, u}), Nm.Fn.name(Nt.Fn.rt{v}), side.byte(s), e1)
    case Nt.Fn.rt{+v} Nt.Fn.def{+s, +j, +u} _ _ +e1: side.no({Nt.Fn.rt{v} == Nt.Fn.def{s, j, u} : Nt.Fn}, Nm.Fn.name(Nt.Fn.def{s, j, u}), Nm.Fn.name(Nt.Fn.rt{v}), side.byte(s), Equal.sym(Nm.Name(), Nm.Fn.name(Nt.Fn.rt{v}), Nm.Fn.name(Nt.Fn.def{s, j, u}), e1))

# The frames are in use
# ---------------------

def T() -> Data:
  Nn.Trie<Unit>

def In(t: T(), +k: Nm.Name()) -> Data:
  Ll.Pos(La.Nodes(Unit, t, k))

def in.sum(+a: Nat, +b: Nat, +c: Nat, h: Gc.Alt(Ll.Pos(a), Gc.Alt(Ll.Pos(b), Ll.Pos(c)))) -> Ll.Pos(Nat.add(a, Nat.add(b, c))):
  match h:
    case Inl{x}: Ll.pos.l(a, Nat.add(b, c), x)
    case Inr{Inl{x}}: Ll.pos.r(a, Nat.add(b, c), Ll.pos.l(b, c, x))
    case Inr{Inr{x}}: Ll.pos.r(a, Nat.add(b, c), Ll.pos.r(b, c, x))

def pos.or(a: Nat, +b: Nat, h: Ll.Pos(Nat.add(a, b))) -> Gc.Alt(Ll.Pos(a), Ll.Pos(b)):
  match a h:
    case 0n x: Inr{x}
    case 1n+_ _: Inl{{==}}

def out.sum(+a: Nat, +b: Nat, +c: Nat, h: Gc.Alt(Ll.Pos(a), Ll.Pos(Nat.add(b, c)))) -> Gc.Alt(Ll.Pos(a), Gc.Alt(Ll.Pos(b), Ll.Pos(c))):
  match h:
    case Inl{x}: Inl{x}
    case Inr{x}: Inr{pos.or(b, c, x)}

def At(+k: Nm.Name(), +j: Nm.Name()) -> Nat:
  La.Pick(Lb.Name.cmp(k, j), 1n, 0n)

def at.same(+k: Nm.Name()) -> Ll.Pos(At(k, k)):
  %Equal.sym(Cmp, Lb.Name.cmp(k, k), EQ{}, O.name.refl(k)) : Ll.Pos(La.Pick(_, 1n, 0n))
  {==}

def Node(+i: U32, +j: Nm.Name(), +u: Maybe<&2, Unit>, +lo: T(), +hi: T(), +k: Nm.Name()) -> Data:
  Gc.Alt(In(hi, k), Gc.Alt(In(lo, k), Ll.Pos(At(k, j))))

def node.in(+i: U32, +j: Nm.Name(), +u: Maybe<&2, Unit>, +lo: T(), +hi: T(), +k: Nm.Name(), h: Node(i, j, u, lo, hi, k)) -> In(Nn.Trie.node{i, j, u, lo, hi}, k):
  in.sum(La.Nodes(Unit, hi, k), La.Nodes(Unit, lo, k), At(k, j), h)

def node.out(+i: U32, +j: Nm.Name(), +u: Maybe<&2, Unit>, +lo: T(), +hi: T(), +k: Nm.Name(), h: In(Nn.Trie.node{i, j, u, lo, hi}, k)) -> Node(i, j, u, lo, hi, k):
  out.sum(La.Nodes(Unit, hi, k), La.Nodes(Unit, lo, k), At(k, j), pos.or(La.Nodes(Unit, hi, k), Nat.add(La.Nodes(Unit, lo, k), At(k, j)), h))

def same.of(b: Bool, +j: Nm.Name(), +k: Nm.Name(), h: {Nn.Same.if(b, j, k) == True{} : Bool}) -> {j == k : Nm.Name()}:
  match b h:
    case True{} e: Np.same.eq(j, k, e)
    case False{} e: K.ff({j == k : Nm.Name()}, e)

def put.if(a: Bool, z: Bool, +k: Nm.Name(), -x: Unit -> T(), -y: Unit -> T(), -w: Unit -> T(), hx: {a == True{} : Bool} -> In(x(Unit{}), k), hy: In(y(Unit{}), k), hw: In(w(Unit{}), k)) -> In(Nn.Put.if(Unit, a, z, x, y, w), k):
  match a z:
    case True{} True{}: hx({==})
    case True{} False{}: hx({==})
    case False{} True{}: hy
    case False{} False{}: hw

# a name that is put is there
def put.new(t: T(), +b: U32, +h: U32, +k: Nm.Name()) -> In(Nn.Trie.put(Unit, t, b, h, k, Some{Unit{}}), k):
  match t:
    case Nn.Trie.empty{}: at.same(k)
    case Nn.Trie.node{+i, +j, +u, +lo, +hi}:
      +v = {Some{Unit{}} : Maybe<&2, Unit>}
      +l = Nn.Trie.put(Unit, lo, U32.shr(b), h, k, v)
      +r = Nn.Trie.put(Unit, hi, U32.shr(b), h, k, v)
      put.if(Nn.Node.has(i, j, h, k), Nn.Bit.is_zero(b), k, x => Nn.Trie.node{i, j, v, lo, hi}, x => Nn.Trie.node{i, j, u, l, hi}, x => Nn.Trie.node{i, j, u, lo, r},
        +e => node.in(i, j, v, lo, hi, k, Inr{Inr{(%same.of(U32.is_eq(i, h), j, k, e) : Ll.Pos(At(_, j)); at.same(j))}}), node.in(i, j, u, l, hi, k, Inr{Inl{put.new(lo, U32.shr(b), h, k)}}), node.in(i, j, u, lo, r, k, Inl{put.new(hi, U32.shr(b), h, k)}))

def stay(a: Bool, z: Bool, +i: U32, +j: Nm.Name(), +u: Maybe<&2, Unit>, +v: Maybe<&2, Unit>, +lo: T(), +hi: T(), +l: T(), +r: T(), +k: Nm.Name(), h: Node(i, j, u, lo, hi, k), fl: In(lo, k) -> In(l, k), fr: In(hi, k) -> In(r, k)) ->
  In(Nn.Put.if(Unit, a, z, x => Nn.Trie.node{i, j, v, lo, hi}, x => Nn.Trie.node{i, j, u, l, hi}, x => Nn.Trie.node{i, j, u, lo, r}), k):
  match a z h:
    case True{} True{} x: node.in(i, j, v, lo, hi, k, x)
    case True{} False{} x: node.in(i, j, v, lo, hi, k, x)
    case False{} True{} Inl{x}: node.in(i, j, u, l, hi, k, Inl{x})
    case False{} True{} Inr{Inl{x}}: node.in(i, j, u, l, hi, k, Inr{Inl{fl(x)}})
    case False{} True{} Inr{Inr{x}}: node.in(i, j, u, l, hi, k, Inr{Inr{x}})
    case False{} False{} Inl{x}: node.in(i, j, u, lo, r, k, Inl{fr(x)})
    case False{} False{} Inr{x}: node.in(i, j, u, lo, r, k, Inr{x})

# and those before stay
def put.old(t: T(), +b: U32, +h: U32, +n: Nm.Name(), +k: Nm.Name(), i: In(t, k)) -> In(Nn.Trie.put(Unit, t, b, h, n, Some{Unit{}}), k):
  match t i:
    case Nn.Trie.empty{} e: K.ft(In(Nn.Trie.put(Unit, Nn.Trie.empty{}, b, h, n, Some{Unit{}}), k), e)
    case Nn.Trie.node{+i1, +j, +u, +lo, +hi} e:
      stay(Nn.Node.has(i1, j, h, n), Nn.Bit.is_zero(b), i1, j, u, Some{Unit{}}, lo, hi, Nn.Trie.put(Unit, lo, U32.shr(b), h, n, Some{Unit{}}), Nn.Trie.put(Unit, hi, U32.shr(b), h, n, Some{Unit{}}), k, node.out(i1, j, u, lo, hi, k, e),
        x => put.old(lo, U32.shr(b), h, n, k, x), x => put.old(hi, U32.shr(b), h, n, k, x))

def All.in(fs: Fns(), +t: T()) -> Data:
  match fs:
    case Nil{}: Unit
    case Con{f, rest}: Gc.And(In(t, Nm.Fn.name(f)), All.in(rest, t))

def all.add(fs: Fns(), +t: T(), +k: Nm.Name(), h: All.in(fs, t)) -> All.in(fs, Nm.Keys.add(k, t)):
  match fs h:
    case Nil{} _: Unit{}
    case Con{+f, +rest} Tuple{a, b}: (put.old(t, Nn.Name.hash(k), Nn.Name.hash(k), k, Nm.Fn.name(f), a), all.add(rest, t, k, b))

def Seen.in(n: Nm.Seen) -> Data:
  match n:
    case Nm.Seen{_, gs, fs}: All.in(fs, gs)

def seen.block(b: Fl.Block, n: Nm.Seen, h: Seen.in(n)) -> Seen.in(Nm.Seen.block(b, n)):
  match b n h:
    case Fl.Block{+f, Fl.Way.frame{}, _, _} Nm.Seen{_, +gs, +fs} h1: (put.new(gs, Nn.Name.hash(Nm.Fn.name(f)), Nn.Name.hash(Nm.Fn.name(f)), Nm.Fn.name(f)), all.add(fs, gs, Nm.Fn.name(f), h1))
    case Fl.Block{_, Fl.Way.run{}, _, _} Nm.Seen{_, _, _} h1: h1
    case Fl.Block{_, Fl.Way.fun{_}, _, _} Nm.Seen{_, _, _} h1: h1
    case Fl.Block{_, Fl.Way.exp{}, _, _} Nm.Seen{_, _, _} h1: h1

def seen.blocks(bs: List<&2, Fl.Block>, +n: Nm.Seen, h: Seen.in(n)) -> Seen.in(Nm.Seen.blocks(bs, n)):
  match bs:
    case Nil{}: h
    case Con{+b, +rest}: seen.blocks(rest, Nm.Seen.block(b, n), seen.block(b, n, h))

# The number leads back
# ---------------------

def Named(+t: T(), +ls: Lb.Labels, +ks: List<&2, Nm.Name()>, +fs: Fns()) -> Nm.Names:
  Nm.Names{ls, Lb.Labels.more(Unit, t, Lb.Labels.none()), ks, fs}

def Has(fs: Fns(), +f: Nt.Fn) -> Data:
  match fs:
    case Nil{}: Empty
    case Con{g, rest}: Gc.Alt({g == f : Nt.Fn}, Has(rest, f))

def Frame(+t: T(), +f: Nt.Fn) -> U32:
  Nm.Number.of(Nm.Fn.name(f), Lb.Labels.more(Unit, t, Lb.Labels.none()))

def Few(+t: T()) -> Data:
  Ll.Few(Lb.Labels.more(Unit, t, Lb.Labels.none()))

def count.of(+t: T(), +k: Nm.Name(), h: In(t, k)) -> Ll.Pos(La.Count(La.More(Unit, t, Nil{}), k)):
  %Equal.sym(Nat, La.Count(La.More(Unit, t, Nil{}), k), Nat.add(La.Nodes(Unit, t, k), La.Count(Nil{}, k)), La.count.more(Unit, t, Nil{}, k)) : Ll.Pos(_)
  Ll.pos.l(La.Nodes(Unit, t, k), La.Count(Nil{}, k), h)

# two frames with one number are one
def frame.same(+t: T(), +f: Nt.Fn, +g: Nt.Fn, +few: Few(t), +pf: In(t, Nm.Fn.name(f)), +pg: In(t, Nm.Fn.name(g)), +ff: Fn.fits(f), +fg: Fn.fits(g), +e: {Frame(t, f) == Frame(t, g) : U32}) -> {f == g : Nt.Fn}:
  +os = La.More(Unit, t, Nil{})
  +er = {La.run.more(Unit, t, Nil{}) : {La.Run(os) == Lb.Labels.more(Unit, t, Lb.Labels.none()) : Lb.Labels}}
  fn.same(f, g, ff, fg, Ll.number.two(os, Nm.Fn.name(f), Nm.Fn.name(g), (%Equal.sym(Lb.Labels, La.Run(os), Lb.Labels.more(Unit, t, Lb.Labels.none()), er) : Ll.Few(_); few), count.of(t, Nm.Fn.name(f), pf), count.of(t, Nm.Fn.name(g), pg),
    (%Equal.sym(Lb.Labels, La.Run(os), Lb.Labels.more(Unit, t, Lb.Labels.none()), er) : {Nm.Number.of(Nm.Fn.name(f), _) == Nm.Number.of(Nm.Fn.name(g), _) : U32}; e)))

def has.at(fs: Fns(), +t: T(), +f: Nt.Fn, i: All.in(fs, t), s: Small(fs), h: Has(fs, f)) -> Gc.And(In(t, Nm.Fn.name(f)), Fn.fits(f)):
  match fs i s h:
    case Nil{} _ _ e: Empty.absurd(Gc.And(In(t, Nm.Fn.name(f)), Fn.fits(f)), e)
    case Con{+g, +rest} Tuple{a, _} Tuple{b, _} Inl{+e}: (%e : Gc.And(In(t, Nm.Fn.name(_)), Fn.fits(_)); (a, b))
    case Con{+g, +rest} Tuple{_, a} Tuple{_, b} Inr{x}: has.at(rest, t, f, a, b, x)

def find.if(b: Bool, +g: Nt.Fn, +f: Nt.Fn, +x: U32, +y: U32, -r: Maybe<&2, Nt.Fn>, +e: {U32.is_eq(x, y) == b : Bool}, same: {x == y : U32} -> {g == f : Nt.Fn}, h: Gc.Alt({x == y : U32}, {r == Some{f} : Maybe<&2, Nt.Fn>})) -> {Bool.pick(Maybe<&2, Nt.Fn>, b, Some{g}, r) == Some{f} : Maybe<&2, Nt.Fn>}:
  match b h:
    case True{} _: Equal.cong(Nt.Fn, Maybe<&2, Nt.Fn>, z => Some{z}, g, f, same(Nf.eq.same(x, y, e)))
    case False{} Inl{+x1}: K.ft({r == Some{f} : Maybe<&2, Nt.Fn>}, Equal.trans(Bool, True{}, U32.is_eq(y, y), False{}, Equal.sym(Bool, U32.is_eq(y, y), True{}, Nf.eq.refl(y)), (%x1 : {U32.is_eq(_, y) == False{} : Bool}; e)))
    case False{} Inr{x1}: x1

def find(js: Fns(), +t: T(), +ls: Lb.Labels, +ks: List<&2, Nm.Name()>, +fs: Fns(), +f: Nt.Fn, +few: Few(t), +pf: In(t, Nm.Fn.name(f)), +ff: Fn.fits(f), i: All.in(js, t), s: Small(js), h: Has(js, f)) -> {B.Funcs.find(Ns.Funcs.of(js, Named(t, ls, ks, fs)), Frame(t, f)) == Some{f} : Maybe<&2, Nt.Fn>}:
  match js i s h:
    case Nil{} _ _ e: Empty.absurd({None{} == Some{f} : Maybe<&2, Nt.Fn>}, e)
    case Con{+g, +rest} Tuple{+pg, _} Tuple{+fg, _} Inl{+e}:
      find.if(U32.is_eq(Frame(t, g), Frame(t, f)), g, f, Frame(t, g), Frame(t, f), B.Funcs.find(Ns.Funcs.of(rest, Named(t, ls, ks, fs)), Frame(t, f)), {==}, x => frame.same(t, g, f, few, pg, pf, fg, ff, x), Inl{Equal.cong(Nt.Fn, U32, z => Frame(t, z), g, f, e)})
    case Con{+g, +rest} Tuple{+pg, i1} Tuple{+fg, s1} Inr{x1}:
      find.if(U32.is_eq(Frame(t, g), Frame(t, f)), g, f, Frame(t, g), Frame(t, f), B.Funcs.find(Ns.Funcs.of(rest, Named(t, ls, ks, fs)), Frame(t, f)), {==}, x => frame.same(t, g, f, few, pg, pf, fg, ff, x), Inr{find(rest, t, ls, ks, fs, f, few, pf, ff, i1, s1, x1)})

# The cuts are cuts of frames
# ---------------------------

def Cuts.in(cs: List<&2, Cu.Cut>, +fs: Fns()) -> Data:
  match cs:
    case Nil{}: Unit
    case Con{Cu.Cut{f, _, _, _}, rest}: Gc.And(Has(fs, f), Cuts.in(rest, fs))

def find.at(+t: T(), +ls: Lb.Labels, +ks: List<&2, Nm.Name()>, +fs: Fns(), +f: Nt.Fn, +few: Few(t), +i: All.in(fs, t), +s: Small(fs), +h: Has(fs, f), p: Gc.And(In(t, Nm.Fn.name(f)), Fn.fits(f))) -> {B.Funcs.find(Ns.Funcs.of(fs, Named(t, ls, ks, fs)), Frame(t, f)) == Some{f} : Maybe<&2, Nt.Fn>}:
  (+a, +b) = p
  find(fs, t, ls, ks, fs, f, few, a, b, i, s, h)

def named.of(cs: List<&2, Cu.Cut>, +t: T(), +ls: Lb.Labels, +ks: List<&2, Nm.Name()>, +fs: Fns(), +few: Few(t), +i: All.in(fs, t), +s: Small(fs), h: Cuts.in(cs, fs)) -> C.Cuts.named(cs, Named(t, ls, ks, fs), Ns.Funcs.of(fs, Named(t, ls, ks, fs))):
  match cs h:
    case Nil{} _: Unit{}
    case Con{Cu.Cut{+f, _, _, _}, +rest} Tuple{+a, b}: (find.at(t, ls, ks, fs, f, few, i, s, a, has.at(fs, t, f, i, s, a)), named.of(rest, t, ls, ks, fs, few, i, s, b))

def has.head(fs: Fns(), +g: Nt.Fn, +f: Nt.Fn, h: Has(fs, f)) -> Has(Con{g, fs}, f):
  Inr{h}

def Seen.has(n: Nm.Seen, +f: Nt.Fn) -> Data:
  match n:
    case Nm.Seen{_, _, fs}: Has(fs, f)

def has.block(b: Fl.Block, n: Nm.Seen, +f: Nt.Fn, h: Seen.has(n, f)) -> Seen.has(Nm.Seen.block(b, n), f):
  match b n h:
    case Fl.Block{_, Fl.Way.frame{}, _, _} Nm.Seen{_, _, _} x: Inr{x}
    case Fl.Block{_, Fl.Way.run{}, _, _} Nm.Seen{_, _, _} x: x
    case Fl.Block{_, Fl.Way.fun{_}, _, _} Nm.Seen{_, _, _} x: x
    case Fl.Block{_, Fl.Way.exp{}, _, _} Nm.Seen{_, _, _} x: x

def has.blocks(bs: List<&2, Fl.Block>, +n: Nm.Seen, +f: Nt.Fn, h: Seen.has(n, f)) -> Seen.has(Nm.Seen.blocks(bs, n), f):
  match bs:
    case Nil{}: h
    case Con{+b, +rest}: has.blocks(rest, Nm.Seen.block(b, n), f, has.block(b, n, f, h))

# f is a frame of bs
def Of(bs: List<&2, Fl.Block>, +f: Nt.Fn) -> Data:
  match bs:
    case Nil{}: Empty
    case Con{Fl.Block{g, Fl.Way.frame{}, _, _}, rest}: Gc.Alt({g == f : Nt.Fn}, Of(rest, f))
    case Con{_, rest}: Of(rest, f)

def of.first(n: Nm.Seen, +g: Nt.Fn, +a: Nat, +c: Fl.Code, +f: Nt.Fn, e: {g == f : Nt.Fn}) -> Seen.has(Nm.Seen.block(Fl.Block{g, Fl.Way.frame{}, a, c}, n), f):
  match n:
    case Nm.Seen{_, _, _}: Inl{e}

def of.has(bs: List<&2, Fl.Block>, +n: Nm.Seen, +f: Nt.Fn, h: Of(bs, f)) -> Seen.has(Nm.Seen.blocks(bs, n), f):
  match bs h:
    case Nil{} e: Empty.absurd(Seen.has(n, f), e)
    case Con{Fl.Block{+g, Fl.Way.frame{}, +a, +c}, +rest} Inl{e}: has.blocks(rest, Nm.Seen.block(Fl.Block{g, Fl.Way.frame{}, a, c}, n), f, of.first(n, g, a, c, f, e))
    case Con{Fl.Block{+g, Fl.Way.frame{}, +a, +c}, +rest} Inr{x}: of.has(rest, Nm.Seen.block(Fl.Block{g, Fl.Way.frame{}, a, c}, n), f, x)
    case Con{Fl.Block{+g, Fl.Way.run{}, +a, +c}, +rest} x: of.has(rest, Nm.Seen.block(Fl.Block{g, Fl.Way.run{}, a, c}, n), f, x)
    case Con{Fl.Block{+g, Fl.Way.fun{+d}, +a, +c}, +rest} x: of.has(rest, Nm.Seen.block(Fl.Block{g, Fl.Way.fun{d}, a, c}, n), f, x)
    case Con{Fl.Block{+g, Fl.Way.exp{}, +a, +c}, +rest} x: of.has(rest, Nm.Seen.block(Fl.Block{g, Fl.Way.exp{}, a, c}, n), f, x)

def of.more(b: Fl.Block, +bs: List<&2, Fl.Block>, +f: Nt.Fn, h: Of(bs, f)) -> Of(Con{b, bs}, f):
  match b:
    case Fl.Block{_, Fl.Way.frame{}, _, _}: Inr{h}
    case Fl.Block{_, Fl.Way.run{}, _, _}: h
    case Fl.Block{_, Fl.Way.fun{_}, _, _}: h
    case Fl.Block{_, Fl.Way.exp{}, _, _}: h

def of.r(as: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +f: Nt.Fn, h: Of(bs, f)) -> Of(List.append(&2, Fl.Block, as, bs), f):
  match as:
    case Nil{}: h
    case Con{+a, +rest}: of.more(a, List.append(&2, Fl.Block, rest, bs), f, of.r(rest, bs, f, h))

def of.l(as: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +f: Nt.Fn, h: Of(as, f)) -> Of(List.append(&2, Fl.Block, as, bs), f):
  match as h:
    case Nil{} e: Empty.absurd(Of(bs, f), e)
    case Con{Fl.Block{_, Fl.Way.frame{}, _, _}, _} Inl{e}: Inl{e}
    case Con{Fl.Block{_, Fl.Way.frame{}, _, _}, +rest} Inr{x}: Inr{of.l(rest, bs, f, x)}
    case Con{Fl.Block{_, Fl.Way.run{}, _, _}, +rest} x: of.l(rest, bs, f, x)
    case Con{Fl.Block{_, Fl.Way.fun{_}, _, _}, +rest} x: of.l(rest, bs, f, x)
    case Con{Fl.Block{_, Fl.Way.exp{}, _, _}, +rest} x: of.l(rest, bs, f, x)

def All.of(cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>) -> Data:
  match cs:
    case Nil{}: Unit
    case Con{Cu.Cut{f, _, _, _}, rest}: Gc.And(Of(bs, f), All.of(rest, bs))

def all.more(cs: List<&2, Cu.Cut>, +b: Fl.Block, +bs: List<&2, Fl.Block>, h: All.of(cs, bs)) -> All.of(cs, Con{b, bs}):
  match cs h:
    case Nil{} _: Unit{}
    case Con{Cu.Cut{+f, _, _, _}, +rest} Tuple{x, y}: (of.more(b, bs, f, x), all.more(rest, b, bs, y))

def all.r(cs: List<&2, Cu.Cut>, +as: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>, h: All.of(cs, bs)) -> All.of(cs, List.append(&2, Fl.Block, as, bs)):
  match cs h:
    case Nil{} _: Unit{}
    case Con{Cu.Cut{+f, _, _, _}, +rest} Tuple{x, y}: (of.r(as, bs, f, x), all.r(rest, as, bs, y))

def all.l(cs: List<&2, Cu.Cut>, +as: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>, h: All.of(cs, as)) -> All.of(cs, List.append(&2, Fl.Block, as, bs)):
  match cs h:
    case Nil{} _: Unit{}
    case Con{Cu.Cut{+f, _, _, _}, +rest} Tuple{x, y}: (of.l(as, bs, f, x), all.l(rest, as, bs, y))

def all.app(cs: List<&2, Cu.Cut>, +ds: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, h: All.of(cs, bs), g: All.of(ds, bs)) -> All.of(List.append(&2, Cu.Cut, cs, ds), bs):
  match cs h:
    case Nil{} _: g
    case Con{Cu.Cut{_, _, _, _}, +rest} Tuple{x, y}: (x, all.app(rest, ds, bs, y, g))

def Maybe.of(c: Maybe<&2, Cu.Cut>, +bs: List<&2, Fl.Block>) -> Data:
  match c:
    case None{}: Unit
    case Some{Cu.Cut{f, _, _, _}}: Of(bs, f)

def when.of(d: Maybe<&2, Fl.Code>, +f: Nt.Fn, +n: Nat, +c: Fl.Code, +g: Nt.Fn, +e: Cu.End, +rest: List<&2, Fl.Block>) -> Maybe.of(Cu.Cut.when(d, f, n, c, g, e), Con{Fl.Block{f, Fl.Way.frame{}, n, c}, rest}):
  match d:
    case Some{_}: Inl{{==}}
    case None{}: Unit{}

def few.of(b: Bool, +f: Nt.Fn, +n: Nat, +c: Fl.Code, +g: Nt.Fn, +e: Cu.End, +rest: List<&2, Fl.Block>) -> Maybe.of(Cu.Cut.of(b, f, n, c, g, e), Con{Fl.Block{f, Fl.Way.frame{}, n, c}, rest}):
  match b:
    case True{}: when.of(Cu.Code.cut(c, n, [0n], e), f, n, c, g, e, rest)
    case False{}: Unit{}

def cut.of(b: Fl.Block, +g: Nt.Fn, +e: Cu.End, +rest: List<&2, Fl.Block>) -> Maybe.of(Cu.Block.cut(b, g, e), Con{b, rest}):
  match b:
    case Fl.Block{+f, Fl.Way.frame{}, +n, +c}: few.of(Nat.is_le(n, 31n), f, n, c, g, e, rest)
    case Fl.Block{_, Fl.Way.run{}, _, _}: Unit{}
    case Fl.Block{_, Fl.Way.fun{_}, _, _}: Unit{}
    case Fl.Block{_, Fl.Way.exp{}, _, _}: Unit{}

def add.of(c: Maybe<&2, Cu.Cut>, +u: Nat, +bs: List<&2, Fl.Block>, -more: Nat -> List<&2, Cu.Cut>, h: Maybe.of(c, bs), f: @+v: Nat -> All.of(more(v), bs)) -> All.of(Cu.Cuts.add(c, u, more), bs):
  match c h:
    case None{} _: f(u)
    case Some{Cu.Cut{_, _, _, _}} x: (x, f(1n+u))

def blocks.of(bs: List<&2, Fl.Block>, +u: Nat, +e: Cu.End) -> All.of(Cu.Blocks.cuts(bs, u, e), bs):
  match bs:
    case Nil{}: Unit{}
    case Con{+b, +rest}: add.of(Cu.Block.cut(b, Nt.Home.fn(Cu.Home.cuts(), u), e), u, Con{b, rest}, v => Cu.Blocks.cuts(rest, v, e), cut.of(b, Nt.Home.fn(Cu.Home.cuts(), u), e, rest), +v => all.more(Cu.Blocks.cuts(rest, v, e), b, rest, blocks.of(rest, v, e)))

def parts.of(ps: List<&2, Fs.Part>, +u: Nat, +e: Cu.End) -> All.of(Cu.Parts.cuts(ps, u, e), Fs.Parts.blocks(ps)):
  match ps:
    case Nil{}: Unit{}
    case Con{Fs.Part{_, +bs}, +rest}:
      +cs = Cu.Blocks.cuts(bs, u, e)
      +w = Nat.add(List.length(&2, Cu.Cut, cs), u)
      all.app(cs, Cu.Parts.cuts(rest, w, e), List.append(&2, Fl.Block, bs, Fs.Parts.blocks(rest)), all.l(cs, bs, Fs.Parts.blocks(rest), blocks.of(bs, u, e)), all.r(Cu.Parts.cuts(rest, w, e), bs, Fs.Parts.blocks(rest), parts.of(rest, w, e)))

def Cuts.seen(cs: List<&2, Cu.Cut>, +n: Nm.Seen) -> Data:
  match cs:
    case Nil{}: Unit
    case Con{Cu.Cut{f, _, _, _}, rest}: Gc.And(Seen.has(n, f), Cuts.seen(rest, n))

def cuts.seen(cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +n: Nm.Seen, h: All.of(cs, bs)) -> Cuts.seen(cs, Nm.Seen.blocks(bs, n)):
  match cs h:
    case Nil{} _: Unit{}
    case Con{Cu.Cut{+f, _, _, _}, +rest} Tuple{x, y}: (of.has(bs, n, f, x), cuts.seen(rest, bs, n, y))

def seen.cuts(cs: List<&2, Cu.Cut>, +ls: Nm.Keys(), +gs: Nm.Keys(), +fs: Fns(), h: Cuts.seen(cs, Nm.Seen{ls, gs, fs})) -> Cuts.in(cs, fs):
  match cs h:
    case Nil{} _: Unit{}
    case Con{Cu.Cut{_, _, _, _}, +rest} Tuple{x, y}: (x, seen.cuts(rest, ls, gs, fs, y))

# The program
# -----------

def Names.few(ns: Nm.Names) -> Data:
  match ns:
    case Nm.Names{_, gs, _, _}: Ll.Few(gs)

def Names.small(ns: Nm.Names) -> Data:
  match ns:
    case Nm.Names{_, _, _, fs}: Small(fs)

def seen.named(n: Nm.Seen, +cs: List<&2, Cu.Cut>, few: Names.few(Nm.Names.of(n)), small: Names.small(Nm.Names.of(n)), i: Seen.in(n), h: Cuts.seen(cs, n)) -> C.Cuts.named(cs, Nm.Names.of(n), Ns.Names.funcs(Nm.Names.of(n))):
  match n few small i h:
    case Nm.Seen{+ls, +gs, +fs} +few1 +small1 +i1 h1: named.of(cs, gs, Lb.Labels.more(Unit, ls, Lb.Labels.none()), Nm.Keys.names(ls, Nil{}), fs, few1, i1, small1, seen.cuts(cs, ls, gs, fs, h1))

def blocks.named(+bs: List<&2, Fl.Block>, +n: Nm.Seen, +cs: List<&2, Cu.Cut>, +few: Names.few(Nm.Names.of(Nm.Seen.blocks(bs, n))), +small: Names.small(Nm.Names.of(Nm.Seen.blocks(bs, n))), +i: Seen.in(n), h: All.of(cs, bs)) ->
  C.Cuts.named(cs, Nm.Names.of(Nm.Seen.blocks(bs, n)), Ns.Names.funcs(Nm.Names.of(Nm.Seen.blocks(bs, n)))):
  seen.named(Nm.Seen.blocks(bs, n), cs, few, small, seen.blocks(bs, n, i), cuts.seen(cs, bs, n, h))

# FACT: the premise named of the law call.read (call_laws.bend), for the cuts of a program
def prog(+st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +e: Cu.End, +few: Names.few(Nm.Prog.names(Fs.Prog{st, ps})), +small: Names.small(Nm.Prog.names(Fs.Prog{st, ps}))) ->
  C.Cuts.named(Cu.Parts.cuts(ps, 0n, e), Nm.Prog.names(Fs.Prog{st, ps}), Ns.Names.funcs(Nm.Prog.names(Fs.Prog{st, ps}))):
  +cs = Cu.Parts.cuts(ps, 0n, e)
  +b0 = Fs.Parts.blocks(ps)
  +b1 = {Con{Fl.Rt.thunk(), List.append(&2, Fl.Block, st, b0)} : List<&2, Fl.Block>}
  blocks.named(Fs.Prog.blocks(Fs.Prog{st, ps}), Nm.Seen{Nm.Keys.all(Nm.Labels.known(), Nn.Trie.empty{}), Nn.Trie.empty{}, Nil{}}, cs, few, small, Unit{},
    all.r(cs, Fl.Rt.blocks(), List.append(&2, Fl.Block, Fl.Rt.lists(), b1), all.r(cs, Fl.Rt.lists(), b1, all.more(cs, Fl.Rt.thunk(), List.append(&2, Fl.Block, st, b0), all.r(cs, st, b0, parts.of(ps, 0n, e))))))

# The test of the build
# ---------------------

# the largest number of 23 bits, as a U32
def Ones(n: Nat) -> Word(n):
  match n:
    case 0n: WNil{}
    case 1n+p: WCon{True{}, Ones(p)}

def Top() -> Word(32n):
  Sd.Word.pad(23n, 9n, Ones(23n))

def top.next() -> {U32{Word.inc(32n, Top())} == 8388608 : U32}:
  {==}

def top.nat() -> {U32.to_nat(8388608) == 1n+Word.to_nat(23n, Ones(23n)) : Nat}:
  %top.next() : {U32.to_nat(_) == 1n+Word.to_nat(23n, Ones(23n)) : Nat}
  Equal.trans(Nat, Word.to_nat(32n, Word.inc(32n, Top())), 1n+Word.to_nat(32n, Top()), 1n+Word.to_nat(23n, Ones(23n)), N.inc.nat(32n, Top()), Equal.cong(Nat, Nat, n => 1n+n, Word.to_nat(32n, Top()), Word.to_nat(23n, Ones(23n)), N.to.pad(23n, 9n, Ones(23n))))

# with any number t in the place of the large one: a proof with the number itself makes the kernel count to it
def lt.fits.of(+n: Nat, +w: Nat, +t: Nat, +x: Word(w), +e: {t == 1n+N.to(w, x) : Nat}, h: {Nat.is_lt(n, t) == True{} : Bool}) -> {N.fits(w, n) == True{} : Bool}:
  N.fits.le(w, n, N.to(w, x), K.lt.le(n, 1n+N.to(w, x), (%e : {Nat.is_lt(n, _) == True{} : Bool}; h)), Db.fits.to(w, x))

def lt.fits(+n: Nat, +h: {Nat.is_lt(n, U32.to_nat(8388608)) == True{} : Bool}) -> {N.fits(23n, n) == True{} : Bool}:
  lt.fits.of(n, 23n, U32.to_nat(8388608), Ones(23n), top.nat(), h)

# FACT: a role is built only for a program with few frames
def names.few(ns: Nm.Names, h: {Nm.Names.are_few(ns) == True{} : Bool}) -> Names.few(ns):
  match ns h:
    case Nm.Names{+ls, +gs, _, +fs} e: lt.fits(List.length(&2, Nm.Name(), Lb.Labels.others(gs)), K.and.l(Nm.Labels.are_few(gs), Nm.Fns.are_small(fs), K.and.r(Nm.Labels.are_few(ls), Nm.Labels.are_few(gs) && Nm.Fns.are_small(fs), e)))

def u32.fits(x: U32) -> {N.fits(32n, U32.to_nat(x)) == True{} : Bool}:
  match x:
    case U32{+w}: Db.fits.to(32n, w)

def small.nat(+u: Nat, +h: {Nat.is_le(u, U32.to_nat(4294967295)) == True{} : Bool}) -> Fits(u):
  U.to.from(u, N.fits.le(32n, u, U32.to_nat(4294967295), h, u32.fits(4294967295)))

def small.fn(f: Nt.Fn, h: {Nm.Fn.is_small(f) == True{} : Bool}) -> Fn.fits(f):
  match f h:
    case Nt.Fn.rt{+u} e: small.nat(u, e)
    case Nt.Fn.def{_, _, +u} e: small.nat(u, e)

def small.all(fs: Fns(), +h: {Nm.Fns.are_small(fs) == True{} : Bool}) -> Small(fs):
  match fs h:
    case Nil{} _: Unit{}
    case Con{+f, +rest} +e: (small.fn(f, K.and.l(Nm.Fn.is_small(f), Nm.Fns.are_small(rest), e)), small.all(rest, K.and.r(Nm.Fn.is_small(f), Nm.Fns.are_small(rest), e)))

# FACT: and one with small numbers
def names.small(ns: Nm.Names, h: {Nm.Names.are_few(ns) == True{} : Bool}) -> Names.small(ns):
  match ns h:
    case Nm.Names{+ls, +gs, _, +fs} e: small.all(fs, K.and.r(Nm.Labels.are_few(gs), Nm.Fns.are_small(fs), K.and.r(Nm.Labels.are_few(ls), Nm.Labels.are_few(gs) && Nm.Fns.are_small(fs), e)))

# FACT: so the law reads each frame of the cuts of a role that is built
def built(+st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +e: Cu.End, +few: {Nm.Names.are_few(Nm.Prog.names(Fs.Prog{st, ps})) == True{} : Bool}) ->
  C.Cuts.named(Cu.Parts.cuts(ps, 0n, e), Nm.Prog.names(Fs.Prog{st, ps}), Ns.Names.funcs(Nm.Prog.names(Fs.Prog{st, ps}))):
  prog(st, ps, e, names.few(Nm.Prog.names(Fs.Prog{st, ps}), few), names.small(Nm.Prog.names(Fs.Prog{st, ps}), few))
