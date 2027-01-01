# roles: a program with the blocks of its cuts is well formed
# ===========================================================
#
# FACT more: when the program p is, and no home of it has a name of a role, then so is p with a block for each frame that can wait and
# with the hook. So what is said of these two homes asks nothing more of p.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Flow/proof.bend as Fp
import ../../../../Compiler/Select/proofs/join_blocks.bend as Jb
import ../../../../Compiler/Select/proofs/join_ok.bend as Jo
import ../cut.bend as Cu
import ./cut_names.bend as Cn
import ./valid_hook.bend as H

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def Bls() -> Data:
  List<&2, Fl.Block>

def Pts() -> Data:
  List<&2, Fs.Part>

def Cat(as: Bls(), bs: Bls()) -> Bls():
  List.append(&2, Fl.Block, as, bs)

# More blocks
# -----------

def find.if(t: Bool, +b: Fl.Block, +rest: Bls(), +xs: Bls(), +f: Nt.Fn, +n: Nat, h: T(Fs.Block.takes(Fl.Block.find.if(t, b, u => Fl.Block.find(rest, f)), n)), ih: T(Fs.Block.takes(Fl.Block.find(rest, f), n)) -> T(Fs.Block.takes(Fl.Block.find(Cat(rest, xs), f), n))) ->
  T(Fs.Block.takes(Fl.Block.find.if(t, b, u => Fl.Block.find(Cat(rest, xs), f)), n)):
  match t:
    case True{}:
      h
    case False{}:
      ih(h)

def find.more(bs: Bls(), +xs: Bls(), +f: Nt.Fn, +n: Nat, h: T(Fs.Block.takes(Fl.Block.find(bs, f), n))) -> T(Fs.Block.takes(Fl.Block.find(Cat(bs, xs), f), n)):
  match bs:
    case Nil{}:
      K.ff(T(Fs.Block.takes(Fl.Block.find(xs, f), n)), h)
    case Con{+b, +rest}:
      find.if(Fl.Block.is_at(b, f), b, rest, xs, f, n, h, g => find.more(rest, xs, f, n, g))

def both(+a: Bool, +b: Bool, +a2: Bool, -b2: Bool, +h: T(Bool.and(a, b)), f: T(a) -> T(a2), g: T(b) -> T(b2)) -> T(Bool.and(a2, b2)):
  K.and.i(a2, b2, f(K.and.l(a, b, h)), g(K.and.r(a, b, h)))

def J(+c: Fl.Code, +bs: Bls()) -> Bool:
  Fs.Code.jumps(c, bs)

def two(+x: Fl.Code, +y: Fl.Code, +bs: Bls(), +xs: Bls(), +h: T(Bool.and(J(x, bs), J(y, bs))), f: T(J(x, bs)) -> T(J(x, Cat(bs, xs))), g: T(J(y, bs)) -> T(J(y, Cat(bs, xs)))) -> T(Bool.and(J(x, Cat(bs, xs)), J(y, Cat(bs, xs)))):
  both(J(x, bs), J(y, bs), J(x, Cat(bs, xs)), J(y, Cat(bs, xs)), h, f, g)

def jumps.more(c: Fl.Code, +bs: Bls(), +xs: Bls(), +h: T(Fs.Code.jumps(c, bs))) -> T(Fs.Code.jumps(c, Cat(bs, xs))):
  match c:
    case Fl.Code.op{_, +d}:
      jumps.more(d, bs, xs, h)
    case Fl.Code.push{_, _, +d}:
      jumps.more(d, bs, xs, h)
    case Fl.Code.open{_, +d}:
      jumps.more(d, bs, xs, h)
    case Fl.Code.split{_, _, +d}:
      jumps.more(d, bs, xs, h)
    case Fl.Code.unpair{_, +d}:
      jumps.more(d, bs, xs, h)
    case Fl.Code.pair{_, _, +d}:
      jumps.more(d, bs, xs, h)
    case Fl.Code.data{_, +d}:
      jumps.more(d, bs, xs, h)
    case Fl.Code.rfl{_, +d}:
      jumps.more(d, bs, xs, h)
    case Fl.Code.norm{_, +d}:
      jumps.more(d, bs, xs, h)
    case Fl.Code.mat{_, _, +x, +y}:
      two(x, y, bs, xs, h, g => jumps.more(x, bs, xs, g), g => jumps.more(y, bs, xs, g))
    case Fl.Code.arm{_, _, _, +x, +o, +y}:
      both(Bool.and(J(x, bs), J(o, bs)), J(y, bs), Bool.and(J(x, Cat(bs, xs)), J(o, Cat(bs, xs))), J(y, Cat(bs, xs)), h, (+g) => two(x, o, bs, xs, g, g => jumps.more(x, bs, xs, g), g => jumps.more(o, bs, xs, g)), g => jumps.more(y, bs, xs, g))
    case Fl.Code.more{_, +x, +y}:
      two(x, y, bs, xs, h, g => jumps.more(x, bs, xs, g), g => jumps.more(y, bs, xs, g))
    case Fl.Code.num{_, _, +x, +y}:
      two(x, y, bs, xs, h, g => jumps.more(x, bs, xs, g), g => jumps.more(y, bs, xs, g))
    case Fl.Code.test{_, _, _, +x, +y}:
      two(x, y, bs, xs, h, g => jumps.more(x, bs, xs, g), g => jumps.more(y, bs, xs, g))
    case Fl.Code.len{_, +x, +y}:
      two(x, y, bs, xs, h, g => jumps.more(x, bs, xs, g), g => jumps.more(y, bs, xs, g))
    case Fl.Code.at{_, _, _, +x, +y}:
      two(x, y, bs, xs, h, g => jumps.more(x, bs, xs, g), g => jumps.more(y, bs, xs, g))
    case Fl.Code.put{_, _, _, _, +x, +y}:
      two(x, y, bs, xs, h, g => jumps.more(x, bs, xs, g), g => jumps.more(y, bs, xs, g))
    case Fl.Code.jump{+f, +as}:
      find.more(bs, xs, f, List.length(&2, Fl.Atom, as), h)
    case Fl.Code.ret{_}:
      {==}
    case Fl.Code.eval{_}:
      {==}
    case Fl.Code.app{_, _, _}:
      {==}
    case Fl.Code.apply{_, _, _}:
      {==}
    case Fl.Code.min{_, _}:
      {==}
    case Fl.Code.stuck{}:
      {==}

def block.more(b: Fl.Block, +bs: Bls(), +xs: Bls(), +h: T(Fs.Block.is_ok(b, bs))) -> T(Fs.Block.is_ok(b, Cat(bs, xs))):
  match b:
    case Fl.Block{+f, +w, +n, +c}:
      +b0 = {Fl.Block{f, w, n, c} : Fl.Block}
      both(Fl.Block.fits(b0, Fs.Room.most()), J(c, bs), Fl.Block.fits(b0, Fs.Room.most()), J(c, Cat(bs, xs)), h, g => g, (+g) => jumps.more(c, bs, xs, g))

def blocks.more(cs: Bls(), +bs: Bls(), +xs: Bls(), +h: T(Fs.Blocks.are_ok(cs, bs))) -> T(Fs.Blocks.are_ok(cs, Cat(bs, xs))):
  match cs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      both(Fs.Block.is_ok(b, bs), Fs.Blocks.are_ok(rest, bs), Fs.Block.is_ok(b, Cat(bs, xs)), Fs.Blocks.are_ok(rest, Cat(bs, xs)), h, (+g) => block.more(b, bs, xs, g), (+g) => blocks.more(rest, bs, xs, g))

# The code of a cut
# -----------------

def MC() -> Data:
  Maybe<&2, Fl.Code>

# c fits in l words, and its jumps are right
def Ok(+c: Fl.Code, +l: Nat, +B: Bls()) -> Data:
  K.P2(T(Fl.Code.fits(c, l)), T(J(c, B)))

# the cut z of the next code d, which is in the code f(d)
def bind.map(z: MC(), -f: Fl.Code -> Fl.Code, +r: Fl.Code, +l: Nat, +l2: Nat, +B: Bls(), e: {Maybe.map(&2, Fl.Code, Fl.Code, f, z) == Some{r} : MC()}, up: @+x: Fl.Code -> Ok(x, l, B) -> Ok(f(x), l2, B), ih: @+x: Fl.Code -> {z == Some{x} : MC()} -> Ok(x, l, B)) -> Ok(r, l2, B):
  match z:
    case Some{+x}:
      %Equal.sym(Fl.Code, r, f(x), K.some.inj(Fl.Code, r, f(x), Equal.sym(MC(), Some{f(x)}, Some{r}, e))) : Ok(_, l2, B)
      up(x, ih(x, {==}))
    case None{}:
      K.none.some(Fl.Code, Ok(r, l2, B), r, e)

def bind.ok(hs: Maybe<&2, Nc.Holes()>, -f: Fl.Code -> Fl.Code, +d: Fl.Code, +n: Nat, +e: Cu.End, +r: Fl.Code, +l: Nat, +l2: Nat, +B: Bls(), q: {Cu.Code.bind(hs, h => Cu.Code.cut(d, n, h, e), f) == Some{r} : MC()},
  up: @+x: Fl.Code -> Ok(x, l, B) -> Ok(f(x), l2, B), ih: @+h: Nc.Holes() -> @+x: Fl.Code -> {Cu.Code.cut(d, n, h, e) == Some{x} : MC()} -> Ok(x, l, B)) -> Ok(r, l2, B):
  match hs:
    case Some{+h}:
      bind.map(Cu.Code.cut(d, n, h, e), f, r, l, l2, B, q, up, ih(h))
    case None{}:
      K.none.some(Fl.Code, Ok(r, l2, B), r, q)

# an instruction before d: ok says of its atoms and of its room what d has nothing to do with
def up.of(+ok: Bool, +x: Fl.Code, +l: Nat, +B: Bls(), h: T(ok), i: Ok(x, l, B)) -> K.P2(T(Bool.and(ok, Fl.Code.fits(x, l))), T(J(x, B))):
  match i:
    case Tuple{a, b}:
      (K.and.i(ok, Fl.Code.fits(x, l), h, a), b)

def end.ok(e: Cu.End, +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +l: Nat, +B: Bls(), i: Ok(Fl.Code.push{g, as, d}, l, B)) -> Ok(Cu.End.code(e, g, as, d), l, B):
  match e i:
    case Cu.End.value{} Tuple{+a, _}:
      +n = Fl.Frame.room(as)
      +k = Bool.and(Fl.Atoms.hold(as, 2n), Nat.is_le(n, l))
      (K.and.i(k, True{}, K.and.l(k, Fl.Code.fits(d, Nat.sub(l, n)), a), {==}), {==})
    case Cu.End.call{} Tuple{+a, b}:
      +n = Fl.Frame.room(as)
      (Fp.code.more(d, Nat.sub(l, n), l, K.and.r(Bool.and(Fl.Atoms.hold(as, 2n), Nat.is_le(n, l)), Fl.Code.fits(d, Nat.sub(l, n)), a), K.sub.le(l, n)), b)

def when.ok(t: Bool, +c: Fl.Code, +r: Fl.Code, +l: Nat, +B: Bls(), i: Ok(c, l, B), q: {Cu.Code.when(t, c) == Some{r} : MC()}) -> Ok(r, l, B):
  match t:
    case True{}:
      %K.some.inj(Fl.Code, c, r, q) : Ok(_, l, B)
      i
    case False{}:
      K.none.some(Fl.Code, Ok(r, l, B), r, q)

def code.ok(c: Fl.Code, +n: Nat, +hs: Nc.Holes(), +e: Cu.End, +r: Fl.Code, +l: Nat, +B: Bls(), +a: T(Fl.Code.fits(c, l)), +b: T(J(c, B)), +q: {Cu.Code.cut(c, n, hs, e) == Some{r} : MC()}) -> Ok(r, l, B):
  match c:
    case Fl.Code.push{+g, +as, +d}:
      when.ok(Cu.Reads.is_last(Nc.Code.scan(d, n, hs, Nil{})), Cu.End.code(e, g, as, d), r, l, B, end.ok(e, g, as, d, l, B, (a, b)), q)
    case Fl.Code.op{+o, +d}:
      +k = Bool.and(Fl.Op.fits(o), Nat.is_le(Fl.Op.room(o), l))
      +l1 = Nat.sub(l, Fl.Op.room(o))
      bind.ok(Nc.Op.holes(o, n, hs), x => Fl.Code.op{o, x}, d, 1n+n, e, r, l1, l, B, q, +x => i => up.of(k, x, l1, B, K.and.l(k, Fl.Code.fits(d, l1), a), i),
        +h => +x => +z => code.ok(d, 1n+n, h, e, x, l1, B, K.and.r(k, Fl.Code.fits(d, l1), a), b, z))
    case Fl.Code.open{+u, +d}:
      +k = Fl.Atom.fits(u)
      bind.ok(Nc.Holes.when(Nc.Atom.is_there(u, hs), hs), x => Fl.Code.open{u, x}, d, 2n+n, e, r, l, l, B, q, +x => i => up.of(k, x, l, B, K.and.l(k, Fl.Code.fits(d, l), a), i),
        +h => +x => +z => code.ok(d, 2n+n, h, e, x, l, B, K.and.r(k, Fl.Code.fits(d, l), a), b, z))
    case Fl.Code.split{+p, +u, +d}:
      +k = Bool.and(Fl.Atom.fits(u), Nat.is_le(Fl.Split.room(), l))
      +l1 = Nat.sub(l, Fl.Split.room())
      bind.ok(Nc.Holes.when(Nc.Atom.is_there(u, hs), hs), x => Fl.Code.split{p, u, x}, d, 2n+n, e, r, l1, l, B, q, +x => i => up.of(k, x, l1, B, K.and.l(k, Fl.Code.fits(d, l1), a), i),
        +h => +x => +z => code.ok(d, 2n+n, h, e, x, l1, B, K.and.r(k, Fl.Code.fits(d, l1), a), b, z))
    case Fl.Code.unpair{+u, +d}:
      +k = Bool.and(Fl.Atom.fits(u), Nat.is_le(Fl.Split.room(), l))
      +l1 = Nat.sub(l, Fl.Split.room())
      bind.ok(Nc.Holes.when(Nc.Atom.is_there(u, hs), hs), x => Fl.Code.unpair{u, x}, d, 3n+n, e, r, l1, l, B, q, +x => i => up.of(k, x, l1, B, K.and.l(k, Fl.Code.fits(d, l1), a), i),
        +h => +x => +z => code.ok(d, 3n+n, h, e, x, l1, B, K.and.r(k, Fl.Code.fits(d, l1), a), b, z))
    case Fl.Code.pair{+p, +u, +d}:
      +k = Fl.Atom.fits(u)
      bind.ok(Nc.Holes.when(Nc.Atom.is_there(u, hs), hs), x => Fl.Code.pair{p, u, x}, d, 2n+n, e, r, l, l, B, q, +x => i => up.of(k, x, l, B, K.and.l(k, Fl.Code.fits(d, l), a), i),
        +h => +x => +z => code.ok(d, 2n+n, h, e, x, l, B, K.and.r(k, Fl.Code.fits(d, l), a), b, z))
    case Fl.Code.data{+u, +d}:
      +k = Fl.Atom.fits(u)
      bind.ok(Nc.Holes.when(Nc.Atom.is_there(u, hs), hs), x => Fl.Code.data{u, x}, d, n, e, r, l, l, B, q, +x => i => up.of(k, x, l, B, K.and.l(k, Fl.Code.fits(d, l), a), i),
        +h => +x => +z => code.ok(d, n, h, e, x, l, B, K.and.r(k, Fl.Code.fits(d, l), a), b, z))
    case Fl.Code.rfl{+u, +d}:
      +k = Fl.Atom.fits(u)
      bind.ok(Nc.Holes.when(Nc.Atom.is_there(u, hs), hs), x => Fl.Code.rfl{u, x}, d, n, e, r, l, l, B, q, +x => i => up.of(k, x, l, B, K.and.l(k, Fl.Code.fits(d, l), a), i),
        +h => +x => +z => code.ok(d, n, h, e, x, l, B, K.and.r(k, Fl.Code.fits(d, l), a), b, z))
    case Fl.Code.norm{+u, +d}:
      +k = Bool.and(Fl.Atom.fits(u), Nat.is_le(Fl.Norm.room(), l))
      +l1 = Nat.sub(l, Fl.Norm.room())
      bind.ok(Nc.Holes.when(Nc.Atom.is_there(u, hs), hs), x => Fl.Code.norm{u, x}, d, 1n+n, e, r, l1, l, B, q, +x => i => up.of(k, x, l1, B, K.and.l(k, Fl.Code.fits(d, l1), a), i),
        +h => +x => +z => code.ok(d, 1n+n, h, e, x, l1, B, K.and.r(k, Fl.Code.fits(d, l1), a), b, z))
    case Fl.Code.mat{_, _, _, _}:
      K.none.some(Fl.Code, Ok(r, l, B), r, q)
    case Fl.Code.arm{_, _, _, _, _, _}:
      K.none.some(Fl.Code, Ok(r, l, B), r, q)
    case Fl.Code.more{_, _, _}:
      K.none.some(Fl.Code, Ok(r, l, B), r, q)
    case Fl.Code.num{_, _, _, _}:
      K.none.some(Fl.Code, Ok(r, l, B), r, q)
    case Fl.Code.test{_, _, _, _, _}:
      K.none.some(Fl.Code, Ok(r, l, B), r, q)
    case Fl.Code.len{_, _, _}:
      K.none.some(Fl.Code, Ok(r, l, B), r, q)
    case Fl.Code.at{_, _, _, _, _}:
      K.none.some(Fl.Code, Ok(r, l, B), r, q)
    case Fl.Code.put{_, _, _, _, _, _}:
      K.none.some(Fl.Code, Ok(r, l, B), r, q)
    case Fl.Code.ret{_}:
      K.none.some(Fl.Code, Ok(r, l, B), r, q)
    case Fl.Code.eval{_}:
      K.none.some(Fl.Code, Ok(r, l, B), r, q)
    case Fl.Code.app{_, _, _}:
      K.none.some(Fl.Code, Ok(r, l, B), r, q)
    case Fl.Code.apply{_, _, _}:
      K.none.some(Fl.Code, Ok(r, l, B), r, q)
    case Fl.Code.jump{_, _}:
      K.none.some(Fl.Code, Ok(r, l, B), r, q)
    case Fl.Code.min{_, _}:
      K.none.some(Fl.Code, Ok(r, l, B), r, q)
    case Fl.Code.stuck{}:
      K.none.some(Fl.Code, Ok(r, l, B), r, q)

# The blocks of the cuts
# ----------------------

def Name(+u: Nat) -> Nt.Fn:
  Nt.Home.fn(Cu.Home.cuts(), u)

# the block of the cut is the one with the number u, and it is right
def Cut.ok(c: Maybe<&2, Cu.Cut>, +u: Nat, +m: U32, +B: Bls()) -> Data:
  match c:
    case None{}:
      Unit
    case Some{Cu.Cut{_, _, _, +b}}:
      K.P2(T(Fl.Block.is_at(b, Name(u))), T(Bool.and(Fl.Block.fits(b, m), Fs.Block.jumps(b, B))))

def way.ok(e: Cu.End, +n: Nat, h: T(Fl.Held.fits(n))) -> T(Fl.Way.fits(Cu.End.way(e), n)):
  match e:
    case Cu.End.value{}:
      h
    case Cu.End.call{}:
      h

def named(+u: Nat) -> T(Nt.Fn.is_eq(Name(u), Name(u))):
  K.eq.refl(u)

def cut.when(z: MC(), +f: Nt.Fn, +n: Nat, +c: Fl.Code, +u: Nat, +e: Cu.End, +m: U32, +B: Bls(), +q: {Cu.Code.cut(c, n, [0n], e) == z : MC()}, +h: T(Fl.Held.fits(n)), +a: T(Fl.Code.fits(c, U32.to_nat(m))), +b: T(J(c, B))) -> Cut.ok(Cu.Cut.when(z, f, n, c, Name(u), e), u, m, B):
  match z:
    case Some{+d}:
      +o = {code.ok(c, n, [0n], e, d, U32.to_nat(m), B, a, b, q) : Ok(d, U32.to_nat(m), B)}
      +w = Fl.Way.fits(Cu.End.way(e), n)
      (named(u), K.and.i(Bool.and(w, Fl.Code.fits(d, U32.to_nat(m))), J(d, B), K.and.i(w, Fl.Code.fits(d, U32.to_nat(m)), way.ok(e, n, h), K.p2.fst(T(Fl.Code.fits(d, U32.to_nat(m))), T(J(d, B)), o)), K.p2.snd(T(Fl.Code.fits(d, U32.to_nat(m))), T(J(d, B)), o)))
    case None{}:
      Unit{}

def cut.of(few: Bool, +f: Nt.Fn, +n: Nat, +c: Fl.Code, +u: Nat, +e: Cu.End, +m: U32, +B: Bls(), +h: T(Fl.Held.fits(n)), +a: T(Fl.Code.fits(c, U32.to_nat(m))), +b: T(J(c, B))) -> Cut.ok(Cu.Cut.of(few, f, n, c, Name(u), e), u, m, B):
  match few:
    case True{}:
      cut.when(Cu.Code.cut(c, n, [0n], e), f, n, c, u, e, m, B, {==}, h, a, b)
    case False{}:
      Unit{}

def block.cut(b: Fl.Block, +u: Nat, +e: Cu.End, +m: U32, +B: Bls(), +h: T(Bool.and(Fl.Block.fits(b, m), Fs.Block.jumps(b, B)))) -> Cut.ok(Cu.Block.cut(b, Name(u), e), u, m, B):
  match b:
    case Fl.Block{+f, Fl.Way.frame{}, +n, +c}:
      +w = Bool.and(Fl.Held.fits(n), Fl.Code.fits(c, U32.to_nat(m)))
      +v = {K.and.l(w, J(c, B), h) : T(w)}
      cut.of(Nat.is_le(n, 31n), f, n, c, u, e, m, B, K.and.l(Fl.Held.fits(n), Fl.Code.fits(c, U32.to_nat(m)), v), K.and.r(Fl.Held.fits(n), Fl.Code.fits(c, U32.to_nat(m)), v), K.and.r(w, J(c, B), h))
    case Fl.Block{_, Fl.Way.run{}, _, _}:
      Unit{}
    case Fl.Block{_, Fl.Way.fun{_}, _, _}:
      Unit{}
    case Fl.Block{_, Fl.Way.exp{}, _, _}:
      Unit{}

# the blocks of cs are right, and have the names from the number u on
def Fine(cs: List<&2, Cu.Cut>, +u: Nat, +B: Bls()) -> Data:
  K.P2(T(Fs.Blocks.are_of(Cu.Cuts.blocks(cs), Cu.Home.cuts(), u)), T(Fs.Blocks.are_ok(Cu.Cuts.blocks(cs), B)))

def fine.add(c: Maybe<&2, Cu.Cut>, +u: Nat, +B: Bls(), more: Nat -> List<&2, Cu.Cut>, h: Cut.ok(c, u, Fs.Room.most(), B), ih: @+v: Nat -> Fine(more(v), v, B)) -> Fine(Cu.Cuts.add(c, u, more), u, B):
  match c h:
    case None{} _:
      ih(u)
    case Some{Cu.Cut{+f, +n, +k, +b}} Tuple{+a, +o}:
      +r = more(1n+u)
      +i = {ih(1n+u) : Fine(r, 1n+u, B)}
      (K.and.i(Fl.Block.is_at(b, Name(u)), Fs.Blocks.are_of(Cu.Cuts.blocks(r), Cu.Home.cuts(), 1n+u), a, K.p2.fst(T(Fs.Blocks.are_of(Cu.Cuts.blocks(r), Cu.Home.cuts(), 1n+u)), T(Fs.Blocks.are_ok(Cu.Cuts.blocks(r), B)), i)), K.and.i(Fs.Block.is_ok(b, B), Fs.Blocks.are_ok(Cu.Cuts.blocks(r), B), o, K.p2.snd(T(Fs.Blocks.are_of(Cu.Cuts.blocks(r), Cu.Home.cuts(), 1n+u)), T(Fs.Blocks.are_ok(Cu.Cuts.blocks(r), B)), i)))

def fine.blocks(bs: Bls(), +u: Nat, +e: Cu.End, +B: Bls(), +h: T(Fs.Blocks.are_ok(bs, B))) -> Fine(Cu.Blocks.cuts(bs, u, e), u, B):
  match bs:
    case Nil{}:
      ({==}, {==})
    case Con{+b, +rest}:
      fine.add(Cu.Block.cut(b, Name(u), e), u, B, v => Cu.Blocks.cuts(rest, v, e), block.cut(b, u, e, Fs.Room.most(), B, K.and.l(Fs.Block.is_ok(b, B), Fs.Blocks.are_ok(rest, B), h)),
        +v => fine.blocks(rest, v, e, B, K.and.r(Fs.Block.is_ok(b, B), Fs.Blocks.are_ok(rest, B), h)))

def fine.app(cs: List<&2, Cu.Cut>, +ds: List<&2, Cu.Cut>, +u: Nat, +B: Bls(), h: Fine(cs, u, B), g: Fine(ds, Nat.add(List.length(&2, Cu.Cut, cs), u), B)) -> Fine(List.append(&2, Cu.Cut, cs, ds), u, B):
  match cs h:
    case Nil{} _:
      g
    case Con{Cu.Cut{+f, +n, +k, +b}, +rest} Tuple{+a, +o}:
      +r = Cu.Cuts.blocks(rest)
      +w = {(K.and.r(Fl.Block.is_at(b, Name(u)), Fs.Blocks.are_of(r, Cu.Home.cuts(), 1n+u), a), K.and.r(Fs.Block.is_ok(b, B), Fs.Blocks.are_ok(r, B), o)) : Fine(rest, 1n+u, B)}
      +all = Cu.Cuts.blocks(List.append(&2, Cu.Cut, rest, ds))
      +i = {fine.app(rest, ds, 1n+u, B, w, (%Equal.sym(Nat, Nat.add(List.length(&2, Cu.Cut, rest), 1n+u), 1n+Nat.add(List.length(&2, Cu.Cut, rest), u), K.add.succ(List.length(&2, Cu.Cut, rest), u)) : Fine(ds, _, B); g)) : Fine(List.append(&2, Cu.Cut, rest, ds), 1n+u, B)}
      (K.and.i(Fl.Block.is_at(b, Name(u)), Fs.Blocks.are_of(all, Cu.Home.cuts(), 1n+u), K.and.l(Fl.Block.is_at(b, Name(u)), Fs.Blocks.are_of(r, Cu.Home.cuts(), 1n+u), a), K.p2.fst(T(Fs.Blocks.are_of(all, Cu.Home.cuts(), 1n+u)), T(Fs.Blocks.are_ok(all, B)), i)),
        K.and.i(Fs.Block.is_ok(b, B), Fs.Blocks.are_ok(all, B), K.and.l(Fs.Block.is_ok(b, B), Fs.Blocks.are_ok(r, B), o), K.p2.snd(T(Fs.Blocks.are_of(all, Cu.Home.cuts(), 1n+u)), T(Fs.Blocks.are_ok(all, B)), i)))

def fine.parts(ps: Pts(), +u: Nat, +e: Cu.End, +B: Bls(), +h: T(Fs.Blocks.are_ok(Fs.Parts.blocks(ps), B))) -> Fine(Cu.Parts.cuts(ps, u, e), u, B):
  match ps:
    case Nil{}:
      ({==}, {==})
    case Con{Fs.Part{+g, +bs}, +rest}:
      +cs = {Cu.Blocks.cuts(bs, u, e) : List<&2, Cu.Cut>}
      +w = Nat.add(List.length(&2, Cu.Cut, cs), u)
      fine.app(cs, Cu.Parts.cuts(rest, w, e), u, B, fine.blocks(bs, u, e, B, Jo.app.l(bs, Fs.Parts.blocks(rest), B, h)), fine.parts(rest, w, e, B, Jo.app.r(bs, Fs.Parts.blocks(rest), B, h)))

# The homes
# ---------

def side.sym(s: Nt.Side, t: Nt.Side) -> {Nt.Side.is_eq(s, t) == Nt.Side.is_eq(t, s) : Bool}:
  match s t:
    case Nt.Side.call{} Nt.Side.call{}:
      {==}
    case Nt.Side.call{} Nt.Side.value{}:
      {==}
    case Nt.Side.call{} Nt.Side.tree{}:
      {==}
    case Nt.Side.value{} Nt.Side.call{}:
      {==}
    case Nt.Side.value{} Nt.Side.value{}:
      {==}
    case Nt.Side.value{} Nt.Side.tree{}:
      {==}
    case Nt.Side.tree{} Nt.Side.call{}:
      {==}
    case Nt.Side.tree{} Nt.Side.value{}:
      {==}
    case Nt.Side.tree{} Nt.Side.tree{}:
      {==}

# a home without a name
def home.sym(h: Nt.Home, +s: Nt.Side) -> {Nt.Home.is_eq(h, Nt.Home.def{s, Nil{}}) == Nt.Home.is_eq(Nt.Home.def{s, Nil{}}, h) : Bool}:
  match h:
    case Nt.Home.rt{}:
      {==}
    case Nt.Home.def{+t, Nil{}}:
      %side.sym(t, s) : {Bool.and(Nt.Side.is_eq(t, s), True{}) == Bool.and(_, True{}) : Bool}
      {==}
    case Nt.Home.def{+t, Con{+c, +k}}:
      %side.sym(t, s) : {Bool.and(Nt.Side.is_eq(t, s), False{}) == Bool.and(_, False{}) : Bool}
      {==}

# the homes of a role
def Own(+cs: Bls(), +hs: Bls()) -> Pts():
  [Fs.Part{Cu.Home.cuts(), cs}, Fs.Part{Cu.Home.hook(), hs}]

def And(ps: Pts(), qs: Pts()) -> Pts():
  List.append(&2, Fs.Part, ps, qs)

def or.no(a: Bool, +b: Bool, h: {a == False{} : Bool}, g: {b == False{} : Bool}) -> {Bool.or(a, b) == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      g

def has.no(ps: Pts(), +cs: Bls(), +hs: Bls(), +g: Nt.Home, +a: Cn.Apart(g, Cu.Home.cuts()), +b: Cn.Apart(g, Cu.Home.hook()), +n: {Fs.Parts.has(ps, g) == False{} : Bool}) -> {Fs.Parts.has(And(ps, Own(cs, hs)), g) == False{} : Bool}:
  match ps:
    case Nil{}:
      or.no(Nt.Home.is_eq(Cu.Home.cuts(), g), Bool.or(Nt.Home.is_eq(Cu.Home.hook(), g), False{}), (%home.sym(g, Nt.Side.call{}) : {_ == False{} : Bool}; a),
        or.no(Nt.Home.is_eq(Cu.Home.hook(), g), False{}, (%home.sym(g, Nt.Side.value{}) : {_ == False{} : Bool}; b), {==}))
    case Con{Fs.Part{+i, +bs}, +rest}:
      +t = Nt.Home.is_eq(i, g)
      or.no(t, Fs.Parts.has(And(rest, Own(cs, hs)), g), Cn.not.l(t, Fs.Parts.has(rest, g), n), has.no(rest, cs, hs, g, a, b, Cn.not.r(t, Fs.Parts.has(rest, g), n)))

def not.yes(a: Bool, h: {a == False{} : Bool}) -> T(Bool.not(a)):
  match a:
    case True{}:
      K.ff(T(Bool.not(True{})), Equal.sym(Bool, True{}, False{}, h))
    case False{}:
      {==}

def named.more(ps: Pts(), +cs: Bls(), +hs: Bls(), +x: T(Fs.Blocks.are_of(cs, Cu.Home.cuts(), 0n)), +y: T(Fs.Blocks.are_of(hs, Cu.Home.hook(), 0n)), +n: T(Fs.Parts.are_named(ps)), a: Cn.All.apart(ps, Cu.Home.cuts()), b: Cn.All.apart(ps, Cu.Home.hook())) -> T(Fs.Parts.are_named(And(ps, Own(cs, hs)))):
  match ps a b:
    case Nil{} _ _:
      K.and.i(Fs.Blocks.are_of(cs, Cu.Home.cuts(), 0n), Bool.and(Fs.Blocks.are_of(hs, Cu.Home.hook(), 0n), True{}), x, K.and.i(Fs.Blocks.are_of(hs, Cu.Home.hook(), 0n), True{}, y, {==}))
    case Con{Fs.Part{+h, +bs}, +rest} Tuple{+a, as} Tuple{+b, bs2}:
      +more = And(rest, Own(cs, hs))
      +rt = Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))
      +no = Bool.not(Fs.Parts.has(more, h))
      K.and.i(Bool.and(Bool.and(rt, no), Fs.Blocks.are_of(bs, h, 0n)), Fs.Parts.are_named(more),
        K.and.i(Bool.and(rt, no), Fs.Blocks.are_of(bs, h, 0n), K.and.i(rt, no, Jb.named.rt(h, bs, rest, n), not.yes(Fs.Parts.has(more, h), has.no(rest, cs, hs, h, a, b, Jb.named.new(h, bs, rest, n)))), Jb.named.of(h, bs, rest, n)),
        named.more(rest, cs, hs, x, y, Jb.named.rest(h, bs, rest, n), as, bs2))

# The program
# -----------

def parts.blocks(ps: Pts(), +qs: Pts()) -> {Fs.Parts.blocks(And(ps, qs)) == Cat(Fs.Parts.blocks(ps), Fs.Parts.blocks(qs)) : Bls()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+h, +bs}, +rest}:
      %Equal.sym(Bls(), Fs.Parts.blocks(And(rest, qs)), Cat(Fs.Parts.blocks(rest), Fs.Parts.blocks(qs)), parts.blocks(rest, qs)) : {Cat(bs, _) == Cat(Cat(bs, Fs.Parts.blocks(rest)), Fs.Parts.blocks(qs)) : Bls()}
      Equal.sym(Bls(), Cat(Cat(bs, Fs.Parts.blocks(rest)), Fs.Parts.blocks(qs)), Cat(bs, Cat(Fs.Parts.blocks(rest), Fs.Parts.blocks(qs))), K.app.assoc(Fl.Block, bs, Fs.Parts.blocks(rest), Fs.Parts.blocks(qs)))

def own.blocks(+st: Bls(), +ps: Pts(), +qs: Pts()) -> {Cat(st, Fs.Parts.blocks(And(ps, qs))) == Cat(Cat(st, Fs.Parts.blocks(ps)), Fs.Parts.blocks(qs)) : Bls()}:
  %Equal.sym(Bls(), Fs.Parts.blocks(And(ps, qs)), Cat(Fs.Parts.blocks(ps), Fs.Parts.blocks(qs)), parts.blocks(ps, qs)) : {Cat(st, _) == Cat(Cat(st, Fs.Parts.blocks(ps)), Fs.Parts.blocks(qs)) : Bls()}
  Equal.sym(Bls(), Cat(Cat(st, Fs.Parts.blocks(ps)), Fs.Parts.blocks(qs)), Cat(st, Cat(Fs.Parts.blocks(ps), Fs.Parts.blocks(qs))), K.app.assoc(Fl.Block, st, Fs.Parts.blocks(ps), Fs.Parts.blocks(qs)))

def Raw(+st: Bls(), +ps: Pts()) -> Bls():
  Fs.Prog.blocks(Fs.Prog{st, ps})

# with other blocks at the end of all of them
def raw.more(+st: Bls(), +ps: Pts(), +qs: Pts()) -> {Raw(st, And(ps, qs)) == Cat(Raw(st, ps), Fs.Parts.blocks(qs)) : Bls()}:
  +all = {Cat(st, Fs.Parts.blocks(ps)) : Bls()}
  %Equal.sym(Bls(), Cat(st, Fs.Parts.blocks(And(ps, qs))), Cat(all, Fs.Parts.blocks(qs)), own.blocks(st, ps, qs)) : {Cat(Fl.Rt.blocks(), Cat(Fl.Rt.lists(), Con{Fl.Rt.thunk(), _})) == Cat(Raw(st, ps), Fs.Parts.blocks(qs)) : Bls()}
  {==}

def hook.ok(e: Cu.End, +B: Bls()) -> K.P2(T(Fs.Blocks.are_of([H.Hook.block(e)], Cu.Home.hook(), 0n)), T(Fs.Blocks.are_ok([H.Hook.block(e)], B))):
  match e:
    case Cu.End.value{}:
      ({==}, {==})
    case Cu.End.call{}:
      ({==}, {==})

def more.of(+st: Bls(), +ps: Pts(), +cs: Bls(), +hs: Bls(), +ok: T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +n: T(Fs.Parts.are_named(And(ps, Own(cs, hs)))), +x: T(Fs.Blocks.are_ok(cs, Raw(st, ps))), +y: T(Fs.Blocks.are_ok(hs, Raw(st, ps)))) -> T(Fs.Prog.is_ok(Fs.Prog{st, And(ps, Own(cs, hs))})):
  +qs = {Own(cs, hs) : Pts()}
  +B = {Raw(st, ps) : Bls()}
  +zs = {Fs.Parts.blocks(qs) : Bls()}
  +names = Bool.and(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start()), Fs.Parts.are_named(And(ps, qs)))
  +all = {Cat(st, Fs.Parts.blocks(ps)) : Bls()}
  %Equal.sym(Bls(), Raw(st, And(ps, qs)), Cat(B, zs), raw.more(st, ps, qs)) : T(Fs.Prog.is_ok.of(st, And(ps, qs), _))
  K.and.i(Bool.and(names, Fs.Block.takes(Fl.Block.find(Cat(B, zs), Nt.Fn.rt{Fs.Prog.start()}), 1n)), Fs.Blocks.are_ok(Cat(st, Fs.Parts.blocks(And(ps, qs))), Cat(B, zs)),
    K.and.i(names, Fs.Block.takes(Fl.Block.find(Cat(B, zs), Nt.Fn.rt{Fs.Prog.start()}), 1n), K.and.i(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start()), Fs.Parts.are_named(And(ps, qs)), Jb.ok.start(st, ps, B, ok), n),
      find.more(B, zs, Nt.Fn.rt{Fs.Prog.start()}, 1n, Jb.ok.first(st, ps, B, ok))),
    (%Equal.sym(Bls(), Cat(st, Fs.Parts.blocks(And(ps, qs))), Cat(all, zs), own.blocks(st, ps, qs)) : T(Fs.Blocks.are_ok(_, Cat(B, zs)));
      blocks.more(Cat(all, zs), B, zs, Jo.app.i(all, zs, B, Jb.ok.all(st, ps, B, ok), Jo.app.i(cs, Cat(hs, Nil{}), B, x, Jo.app.i(hs, Nil{}, B, y, {==}))))))

def more.with(+st: Bls(), +ps: Pts(), +e: Cu.End, +ok: T(Fs.Prog.is_ok(Fs.Prog{st, ps})), a: Cn.All.apart(ps, Cu.Home.cuts()) & Cn.All.apart(ps, Cu.Home.hook()),
  c: Fine(Cu.Parts.cuts(ps, 0n, e), 0n, Raw(st, ps)), h: K.P2(T(Fs.Blocks.are_of([H.Hook.block(e)], Cu.Home.hook(), 0n)), T(Fs.Blocks.are_ok([H.Hook.block(e)], Raw(st, ps))))) -> T(Fs.Prog.is_ok(H.Prog.more(Fs.Prog{st, ps}, e))):
  match a c h:
    case Tuple{a1, a2} Tuple{+x, +x1} Tuple{+y, +y1}:
      +cs = {Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, e)) : Bls()}
      +hs = {[H.Hook.block(e)] : Bls()}
      more.of(st, ps, cs, hs, ok, named.more(ps, cs, hs, x, y, Jb.ok.parts(st, ps, Raw(st, ps), ok), a1, a2), x1, y1)

# the homes of a program have no name of a role
def Apart(p: Fs.Prog) -> Bool:
  match p:
    case Fs.Prog{_, +ps}:
      Cu.Parts.are_apart(ps)

# FACT
def more(p: Fs.Prog, +e: Cu.End, +ok: T(Fs.Prog.is_ok(p)), +a: T(Apart(p))) -> T(Fs.Prog.is_ok(H.Prog.more(p, e))):
  match p:
    case Fs.Prog{+st, +ps}:
      +B = {Raw(st, ps) : Bls()}
      more.with(st, ps, e, ok, Cn.parts.apart(ps, a), fine.parts(ps, 0n, e, B, Jo.app.r(st, Fs.Parts.blocks(ps), B, Jb.ok.all(st, ps, B, ok))), hook.ok(e, B))

