# Build: blocks that lose nothing in Select
# =========================================
#
# When no constant of a block has a cell, the word that Select writes for it is all of it,
# also the function that it names. And a block that gets its values from a jump gets few of
# them. Both hold for each def of a book, however large it is: a block that fits is such a
# block (block.fits), and so is one of the plain code (goods).

import Base
import ../../Names/impl.bend as Nm
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../../Flat/impl.bend as Fa
import ../../Flat/proofs/good.bend as Gd
import ../../Drive/impl.bend as Dr
import ../../../Shared/proofs/kit.bend as Ki
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Select/proofs/valid.bend as V
import ../../Select/proofs/valid_head.bend as Vh
import ./kit.bend as K
import ../../../Shared/proofs/bools.bend as Boo

# The test
# --------

def Val.is_bare(v: Fl.Val) -> Bool:
  match v:
    case Fl.Val.tup{_, _, _}:
      False{}
    case Fl.Val.con{_, _}:
      False{}
    case Fl.Val.ctor{_, vs}:
      Fl.Val.is_nil(vs)
    case Fl.Val.fun{_, vs}:
      Fl.Val.is_nil(vs)
    case Fl.Val.exp{_, vs}:
      Fl.Val.is_nil(vs)
    case _:
      True{}

def Atom.is_bare(a: Fl.Atom) -> Bool:
  match a:
    case Fl.Atom.loc{_}:
      True{}
    case Fl.Atom.imm{v}:
      Val.is_bare(v)

def Atoms.are_bare(as: List<&2, Fl.Atom>) -> Bool:
  match as:
    case Nil{}:
      True{}
    case Con{a, rest}:
      Bool.and(Atom.is_bare(a), Atoms.are_bare(rest))

def Op.is_bare(o: Fl.Op) -> Bool:
  match o:
    case Fl.Op.tup{_, a, b}:
      Bool.and(Atom.is_bare(a), Atom.is_bare(b))
    case Fl.Op.con{a, b}:
      Bool.and(Atom.is_bare(a), Atom.is_bare(b))
    case Fl.Op.ctor{_, as}:
      Atoms.are_bare(as)
    case Fl.Op.fun{_, as}:
      Atoms.are_bare(as)
    case Fl.Op.exp{_, as}:
      Atoms.are_bare(as)
    case Fl.Op.prim{_, a, b}:
      Bool.and(Atom.is_bare(a), Atom.is_bare(b))
    case Fl.Op.pick{_, a, b, x, y}:
      Bool.and(Bool.and(Atom.is_bare(a), Atom.is_bare(b)), Bool.and(Atom.is_bare(x), Atom.is_bare(y)))
    case Fl.Op.whole{x}:
      Atom.is_bare(x)

def Code.is_bare(c: Fl.Code) -> Bool:
  match c:
    case Fl.Code.op{o, d}:
      Bool.and(Op.is_bare(o), Code.is_bare(d))
    case Fl.Code.push{_, as, d}:
      Bool.and(Atoms.are_bare(as), Code.is_bare(d))
    case Fl.Code.open{a, d}:
      Bool.and(Atom.is_bare(a), Code.is_bare(d))
    case Fl.Code.split{_, a, d}:
      Bool.and(Atom.is_bare(a), Code.is_bare(d))
    case Fl.Code.unpair{a, d}:
      Bool.and(Atom.is_bare(a), Code.is_bare(d))
    case Fl.Code.pair{_, a, d}:
      Bool.and(Atom.is_bare(a), Code.is_bare(d))
    case Fl.Code.data{a, d}:
      Bool.and(Atom.is_bare(a), Code.is_bare(d))
    case Fl.Code.rfl{a, d}:
      Bool.and(Atom.is_bare(a), Code.is_bare(d))
    case Fl.Code.mat{a, _, h, m}:
      Bool.and(Atom.is_bare(a), Bool.and(Code.is_bare(h), Code.is_bare(m)))
    case Fl.Code.norm{a, d}:
      Bool.and(Atom.is_bare(a), Code.is_bare(d))
    case Fl.Code.arm{a, _, _, h, o, m}:
      Bool.and(Atom.is_bare(a), Bool.and(Code.is_bare(h), Bool.and(Code.is_bare(o), Code.is_bare(m))))
    case Fl.Code.more{a, h, m}:
      Bool.and(Atom.is_bare(a), Bool.and(Code.is_bare(h), Code.is_bare(m)))
    case Fl.Code.num{_, a, h, m}:
      Bool.and(Atom.is_bare(a), Bool.and(Code.is_bare(h), Code.is_bare(m)))
    case Fl.Code.test{_, a, b, h, m}:
      Bool.and(Bool.and(Atom.is_bare(a), Atom.is_bare(b)), Bool.and(Code.is_bare(h), Code.is_bare(m)))
    case Fl.Code.len{a, h, m}:
      Bool.and(Atom.is_bare(a), Bool.and(Code.is_bare(h), Code.is_bare(m)))
    case Fl.Code.at{a, n, i, h, m}:
      Bool.and(Atom.is_bare(a), Bool.and(Atom.is_bare(n), Bool.and(Atom.is_bare(i), Bool.and(Code.is_bare(h), Code.is_bare(m)))))
    case Fl.Code.put{a, n, i, v, h, m}:
      Bool.and(Atom.is_bare(a), Bool.and(Atom.is_bare(n), Bool.and(Atom.is_bare(i), Bool.and(Atom.is_bare(v), Bool.and(Code.is_bare(h), Code.is_bare(m))))))
    case Fl.Code.ret{a}:
      Atom.is_bare(a)
    case Fl.Code.eval{a}:
      Atom.is_bare(a)
    case Fl.Code.app{_, f, x}:
      Bool.and(Atom.is_bare(f), Atom.is_bare(x))
    case Fl.Code.apply{_, f, p}:
      Bool.and(Atom.is_bare(f), Atom.is_bare(p))
    case Fl.Code.jump{_, as}:
      Atoms.are_bare(as)
    case Fl.Code.min{a, b}:
      Bool.and(Atom.is_bare(a), Atom.is_bare(b))
    case Fl.Code.stuck{}:
      True{}

def Block.is_bare(b: Fl.Block) -> Bool:
  match b:
    case Fl.Block{_, w, n, c}:
      Bool.and(Fl.Way.fits(w, n), Code.is_bare(c))

def Blocks.are_bare(bs: List<&2, Fl.Block>) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{b, rest}:
      Bool.and(Block.is_bare(b), Blocks.are_bare(rest))

# Blocks that fit
# ---------------

def val.fits(v: Fl.Val, h: Boo.True(Fl.Val.is_flat(v))) -> Boo.True(Val.is_bare(v)):
  match v:
    case Fl.Val.tup{_, _, _}:
      h
    case Fl.Val.con{_, _}:
      h
    case Fl.Val.ctor{_, _}:
      h
    case Fl.Val.fun{_, _}:
      h
    case Fl.Val.exp{_, _}:
      h
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.nil{}:
      {==}

def atom.fits(a: Fl.Atom, h: Boo.True(Fl.Atom.fits(a))) -> Boo.True(Atom.is_bare(a)):
  match a:
    case Fl.Atom.loc{_}:
      {==}
    case Fl.Atom.imm{v}:
      val.fits(v, h)

def atoms.fits(as: List<&2, Fl.Atom>, +h: Boo.True(Fl.Atoms.fit(as))) -> Boo.True(Atoms.are_bare(as)):
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      Boo.and.i(Atom.is_bare(a), Atoms.are_bare(rest), atom.fits(a, K.and.l(Fl.Atom.fits(a), Fl.Atoms.fit(rest), h)), atoms.fits(rest, K.and.r(Fl.Atom.fits(a), Fl.Atoms.fit(rest), h)))

# le: a cell holds so many. Bend counts up to the most words of a cell when it compares two
# forms of this, so the types are written as in valid_head.bend
def hold.two(+a: Fl.Atom, +rest: List<&2, Fl.Atom>, -le: Data, h: Ki.P2(V.T(Fl.Atom.fits(a) && Fl.Atoms.fit(rest)), le)) -> Boo.True(Atoms.are_bare(Con{a, rest})):
  (+x, _) = h
  atoms.fits(Con{a, rest}, x)

def hold.fits(as: List<&2, Fl.Atom>, +i: Nat, h: V.T(Fl.Atoms.hold(as, i))) -> Boo.True(Atoms.are_bare(as)):
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      hold.two(a, rest, {Nat.is_le(Nat.add(i, 1n+List.length(&2, Fl.Atom, rest)), Nt.Cell.limit()) == True{} : Bool}, Vh.hold.con(a, rest, i, h))

def two.fits(+a: Fl.Atom, +b: Fl.Atom, +h: Boo.True(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(b)))) -> Boo.True(Bool.and(Atom.is_bare(a), Atom.is_bare(b))):
  Boo.and.i(Atom.is_bare(a), Atom.is_bare(b), atom.fits(a, K.and.l(Fl.Atom.fits(a), Fl.Atom.fits(b), h)), atom.fits(b, K.and.r(Fl.Atom.fits(a), Fl.Atom.fits(b), h)))

def op.fits(o: Fl.Op, +h: Boo.True(Fl.Op.fits(o))) -> Boo.True(Op.is_bare(o)):
  match o:
    case Fl.Op.tup{_, +a, +b}:
      two.fits(a, b, h)
    case Fl.Op.con{+a, +b}:
      two.fits(a, b, h)
    case Fl.Op.ctor{_, +as}:
      atoms.fits(as, K.and.l(Fl.Atoms.fit(as), Fl.Fields.fit(List.length(&2, Fl.Atom, as)), h))
    case Fl.Op.fun{_, +as}:
      hold.fits(as, 1n, h)
    case Fl.Op.exp{_, +as}:
      hold.fits(as, 1n, h)
    case Fl.Op.prim{+p, +a, +b}:
      +v = Nt.Op.is_valid(Nt.Op.prim{p})
      Boo.and.i(Atom.is_bare(a), Atom.is_bare(b), atom.fits(a, K.and.r(v, Fl.Atom.fits(a), K.and.l(Bool.and(v, Fl.Atom.fits(a)), Fl.Atom.fits(b), h))), atom.fits(b, K.and.r(Bool.and(v, Fl.Atom.fits(a)), Fl.Atom.fits(b), h)))
    case Fl.Op.pick{_, +a, +b, +x, +y}:
      +t = Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(b))
      +g = {K.and.l(Bool.and(t, Fl.Atom.fits(x)), Fl.Atom.fits(y), h) : Boo.True(Bool.and(t, Fl.Atom.fits(x)))}
      Boo.and.i(Bool.and(Atom.is_bare(a), Atom.is_bare(b)), Bool.and(Atom.is_bare(x), Atom.is_bare(y)), two.fits(a, b, K.and.l(t, Fl.Atom.fits(x), g)), Boo.and.i(Atom.is_bare(x), Atom.is_bare(y), atom.fits(x, K.and.r(t, Fl.Atom.fits(x), g)), atom.fits(y, K.and.r(Bool.and(t, Fl.Atom.fits(x)), Fl.Atom.fits(y), h))))
    case Fl.Op.whole{+x}:
      atom.fits(x, h)

# the code c, whose cells take at most left words
def code.fits(c: Fl.Code, +left: Nat, +h: Boo.True(Fl.Code.fits(c, left))) -> Boo.True(Code.is_bare(c)):
  match c:
    case Fl.Code.op{+o, +d}:
      +n = Fl.Op.room(o)
      +le = Nat.is_le(n, left)
      Boo.and.i(Op.is_bare(o), Code.is_bare(d), op.fits(o, K.and.l(Fl.Op.fits(o), le, K.and.l(Bool.and(Fl.Op.fits(o), le), Fl.Code.fits(d, Nat.sub(left, n)), h))), code.fits(d, Nat.sub(left, n), K.and.r(Bool.and(Fl.Op.fits(o), le), Fl.Code.fits(d, Nat.sub(left, n)), h)))
    case Fl.Code.push{_, +as, +d}:
      +n = Fl.Frame.room(as)
      +le = Nat.is_le(n, left)
      Boo.and.i(Atoms.are_bare(as), Code.is_bare(d), hold.fits(as, 2n, K.and.l(Fl.Atoms.hold(as, 2n), le, K.and.l(Bool.and(Fl.Atoms.hold(as, 2n), le), Fl.Code.fits(d, Nat.sub(left, n)), h))), code.fits(d, Nat.sub(left, n), K.and.r(Bool.and(Fl.Atoms.hold(as, 2n), le), Fl.Code.fits(d, Nat.sub(left, n)), h)))
    case Fl.Code.open{+a, +d}:
      Boo.and.i(Atom.is_bare(a), Code.is_bare(d), atom.fits(a, K.and.l(Fl.Atom.fits(a), Fl.Code.fits(d, left), h)), code.fits(d, left, K.and.r(Fl.Atom.fits(a), Fl.Code.fits(d, left), h)))
    case Fl.Code.pair{_, +a, +d}:
      Boo.and.i(Atom.is_bare(a), Code.is_bare(d), atom.fits(a, K.and.l(Fl.Atom.fits(a), Fl.Code.fits(d, left), h)), code.fits(d, left, K.and.r(Fl.Atom.fits(a), Fl.Code.fits(d, left), h)))
    case Fl.Code.data{+a, +d}:
      Boo.and.i(Atom.is_bare(a), Code.is_bare(d), atom.fits(a, K.and.l(Fl.Atom.fits(a), Fl.Code.fits(d, left), h)), code.fits(d, left, K.and.r(Fl.Atom.fits(a), Fl.Code.fits(d, left), h)))
    case Fl.Code.rfl{+a, +d}:
      Boo.and.i(Atom.is_bare(a), Code.is_bare(d), atom.fits(a, K.and.l(Fl.Atom.fits(a), Fl.Code.fits(d, left), h)), code.fits(d, left, K.and.r(Fl.Atom.fits(a), Fl.Code.fits(d, left), h)))
    case Fl.Code.split{_, +a, +d}:
      Boo.and.i(Atom.is_bare(a), Code.is_bare(d), atom.fits(a, K.and.l(Fl.Atom.fits(a), Nat.is_le(Fl.Split.room(), left), K.and.l(Bool.and(Fl.Atom.fits(a), Nat.is_le(Fl.Split.room(), left)), Fl.Code.fits(d, Nat.sub(left, Fl.Split.room())), h))), code.fits(d, Nat.sub(left, Fl.Split.room()), K.and.r(Bool.and(Fl.Atom.fits(a), Nat.is_le(Fl.Split.room(), left)), Fl.Code.fits(d, Nat.sub(left, Fl.Split.room())), h)))
    case Fl.Code.unpair{+a, +d}:
      Boo.and.i(Atom.is_bare(a), Code.is_bare(d), atom.fits(a, K.and.l(Fl.Atom.fits(a), Nat.is_le(Fl.Split.room(), left), K.and.l(Bool.and(Fl.Atom.fits(a), Nat.is_le(Fl.Split.room(), left)), Fl.Code.fits(d, Nat.sub(left, Fl.Split.room())), h))), code.fits(d, Nat.sub(left, Fl.Split.room()), K.and.r(Bool.and(Fl.Atom.fits(a), Nat.is_le(Fl.Split.room(), left)), Fl.Code.fits(d, Nat.sub(left, Fl.Split.room())), h)))
    case Fl.Code.norm{+a, +d}:
      Boo.and.i(Atom.is_bare(a), Code.is_bare(d), atom.fits(a, K.and.l(Fl.Atom.fits(a), Nat.is_le(Fl.Norm.room(), left), K.and.l(Bool.and(Fl.Atom.fits(a), Nat.is_le(Fl.Norm.room(), left)), Fl.Code.fits(d, Nat.sub(left, Fl.Norm.room())), h))), code.fits(d, Nat.sub(left, Fl.Norm.room()), K.and.r(Bool.and(Fl.Atom.fits(a), Nat.is_le(Fl.Norm.room(), left)), Fl.Code.fits(d, Nat.sub(left, Fl.Norm.room())), h)))
    case Fl.Code.mat{+a, _, +h1, +m}:
      +g = {K.and.l(Bool.and(Fl.Atom.fits(a), Fl.Code.fits(h1, left)), Fl.Code.fits(m, left), h) : Boo.True(Bool.and(Fl.Atom.fits(a), Fl.Code.fits(h1, left)))}
      Boo.and.i(Atom.is_bare(a), Bool.and(Code.is_bare(h1), Code.is_bare(m)), atom.fits(a, K.and.l(Fl.Atom.fits(a), Fl.Code.fits(h1, left), g)), Boo.and.i(Code.is_bare(h1), Code.is_bare(m), code.fits(h1, left, K.and.r(Fl.Atom.fits(a), Fl.Code.fits(h1, left), g)), code.fits(m, left, K.and.r(Bool.and(Fl.Atom.fits(a), Fl.Code.fits(h1, left)), Fl.Code.fits(m, left), h))))
    case Fl.Code.more{+a, +h1, +m}:
      +g = {K.and.l(Bool.and(Fl.Atom.fits(a), Fl.Code.fits(h1, left)), Fl.Code.fits(m, left), h) : Boo.True(Bool.and(Fl.Atom.fits(a), Fl.Code.fits(h1, left)))}
      Boo.and.i(Atom.is_bare(a), Bool.and(Code.is_bare(h1), Code.is_bare(m)), atom.fits(a, K.and.l(Fl.Atom.fits(a), Fl.Code.fits(h1, left), g)), Boo.and.i(Code.is_bare(h1), Code.is_bare(m), code.fits(h1, left, K.and.r(Fl.Atom.fits(a), Fl.Code.fits(h1, left), g)), code.fits(m, left, K.and.r(Bool.and(Fl.Atom.fits(a), Fl.Code.fits(h1, left)), Fl.Code.fits(m, left), h))))
    case Fl.Code.arm{+a, +j, +r, +h1, +o, +m}:
      +f = {K.and.l(Bool.and(Bool.and(Bool.and(Fl.Atom.fits(a), Nat.is_le(Fl.Arm.room(j, r), left)), Fl.Code.fits(h1, Nat.sub(left, Fl.Arm.room(j, r)))), Fl.Code.fits(o, left)), Fl.Code.fits(m, left), h) : Boo.True(Bool.and(Bool.and(Bool.and(Fl.Atom.fits(a), Nat.is_le(Fl.Arm.room(j, r), left)), Fl.Code.fits(h1, Nat.sub(left, Fl.Arm.room(j, r)))), Fl.Code.fits(o, left)))}
      +g = {K.and.l(Bool.and(Bool.and(Fl.Atom.fits(a), Nat.is_le(Fl.Arm.room(j, r), left)), Fl.Code.fits(h1, Nat.sub(left, Fl.Arm.room(j, r)))), Fl.Code.fits(o, left), f) : Boo.True(Bool.and(Bool.and(Fl.Atom.fits(a), Nat.is_le(Fl.Arm.room(j, r), left)), Fl.Code.fits(h1, Nat.sub(left, Fl.Arm.room(j, r)))))}
      Boo.and.i(Atom.is_bare(a), Bool.and(Code.is_bare(h1), Bool.and(Code.is_bare(o), Code.is_bare(m))), atom.fits(a, K.and.l(Fl.Atom.fits(a), Nat.is_le(Fl.Arm.room(j, r), left), K.and.l(Bool.and(Fl.Atom.fits(a), Nat.is_le(Fl.Arm.room(j, r), left)), Fl.Code.fits(h1, Nat.sub(left, Fl.Arm.room(j, r))), g))), Boo.and.i(Code.is_bare(h1), Bool.and(Code.is_bare(o), Code.is_bare(m)), code.fits(h1, Nat.sub(left, Fl.Arm.room(j, r)), K.and.r(Bool.and(Fl.Atom.fits(a), Nat.is_le(Fl.Arm.room(j, r), left)), Fl.Code.fits(h1, Nat.sub(left, Fl.Arm.room(j, r))), g)), Boo.and.i(Code.is_bare(o), Code.is_bare(m), code.fits(o, left, K.and.r(Bool.and(Bool.and(Fl.Atom.fits(a), Nat.is_le(Fl.Arm.room(j, r), left)), Fl.Code.fits(h1, Nat.sub(left, Fl.Arm.room(j, r)))), Fl.Code.fits(o, left), f)), code.fits(m, left, K.and.r(Bool.and(Bool.and(Bool.and(Fl.Atom.fits(a), Nat.is_le(Fl.Arm.room(j, r), left)), Fl.Code.fits(h1, Nat.sub(left, Fl.Arm.room(j, r)))), Fl.Code.fits(o, left)), Fl.Code.fits(m, left), h)))))
    case Fl.Code.num{+t, +a, +h1, +m}:
      +f = {K.and.l(Bool.and(Bool.and(Nt.Num.is_valid(t), Fl.Atom.fits(a)), Fl.Code.fits(h1, left)), Fl.Code.fits(m, left), h) : Boo.True(Bool.and(Bool.and(Nt.Num.is_valid(t), Fl.Atom.fits(a)), Fl.Code.fits(h1, left)))}
      Boo.and.i(Atom.is_bare(a), Bool.and(Code.is_bare(h1), Code.is_bare(m)), atom.fits(a, K.and.r(Nt.Num.is_valid(t), Fl.Atom.fits(a), K.and.l(Bool.and(Nt.Num.is_valid(t), Fl.Atom.fits(a)), Fl.Code.fits(h1, left), f))), Boo.and.i(Code.is_bare(h1), Code.is_bare(m), code.fits(h1, left, K.and.r(Bool.and(Nt.Num.is_valid(t), Fl.Atom.fits(a)), Fl.Code.fits(h1, left), f)), code.fits(m, left, K.and.r(Bool.and(Bool.and(Nt.Num.is_valid(t), Fl.Atom.fits(a)), Fl.Code.fits(h1, left)), Fl.Code.fits(m, left), h))))
    case Fl.Code.test{_, +a, +b, +h1, +m}:
      +f = {K.and.l(Bool.and(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(b)), Fl.Code.fits(h1, left)), Fl.Code.fits(m, left), h) : Boo.True(Bool.and(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(b)), Fl.Code.fits(h1, left)))}
      Boo.and.i(Bool.and(Atom.is_bare(a), Atom.is_bare(b)), Bool.and(Code.is_bare(h1), Code.is_bare(m)), two.fits(a, b, K.and.l(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(b)), Fl.Code.fits(h1, left), f)), Boo.and.i(Code.is_bare(h1), Code.is_bare(m), code.fits(h1, left, K.and.r(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(b)), Fl.Code.fits(h1, left), f)), code.fits(m, left, K.and.r(Bool.and(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(b)), Fl.Code.fits(h1, left)), Fl.Code.fits(m, left), h))))
    case Fl.Code.len{+a, +h1, +m}:
      Boo.and.i(Atom.is_bare(a), Bool.and(Code.is_bare(h1), Code.is_bare(m)), atom.fits(a, K.and.l(Fl.Atom.fits(a), Fl.Code.fits(h1, left), K.and.l(Bool.and(Fl.Atom.fits(a), Fl.Code.fits(h1, left)), Fl.Code.fits(m, left), h))), Boo.and.i(Code.is_bare(h1), Code.is_bare(m), code.fits(h1, left, K.and.r(Fl.Atom.fits(a), Fl.Code.fits(h1, left), K.and.l(Bool.and(Fl.Atom.fits(a), Fl.Code.fits(h1, left)), Fl.Code.fits(m, left), h))), code.fits(m, left, K.and.r(Bool.and(Fl.Atom.fits(a), Fl.Code.fits(h1, left)), Fl.Code.fits(m, left), h))))
    case Fl.Code.at{+a, +n, +i, +h1, +m}:
      Boo.and.i(Atom.is_bare(a), Bool.and(Atom.is_bare(n), Bool.and(Atom.is_bare(i), Bool.and(Code.is_bare(h1), Code.is_bare(m)))), atom.fits(a, K.and.l(Fl.Atom.fits(a), Fl.Atom.fits(n), K.and.l(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(n)), Fl.Atom.fits(i), K.and.l(Bool.and(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(n)), Fl.Atom.fits(i)), Nat.is_le(Fl.Row.room(), left), K.and.l(Bool.and(Bool.and(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(n)), Fl.Atom.fits(i)), Nat.is_le(Fl.Row.room(), left)), Fl.Code.fits(h1, Nat.sub(left, Fl.Row.room())), K.and.l(Bool.and(Bool.and(Bool.and(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(n)), Fl.Atom.fits(i)), Nat.is_le(Fl.Row.room(), left)), Fl.Code.fits(h1, Nat.sub(left, Fl.Row.room()))), Fl.Code.fits(m, Nat.sub(left, Fl.Row.room())), h)))))), Boo.and.i(Atom.is_bare(n), Bool.and(Atom.is_bare(i), Bool.and(Code.is_bare(h1), Code.is_bare(m))), atom.fits(n, K.and.r(Fl.Atom.fits(a), Fl.Atom.fits(n), K.and.l(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(n)), Fl.Atom.fits(i), K.and.l(Bool.and(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(n)), Fl.Atom.fits(i)), Nat.is_le(Fl.Row.room(), left), K.and.l(Bool.and(Bool.and(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(n)), Fl.Atom.fits(i)), Nat.is_le(Fl.Row.room(), left)), Fl.Code.fits(h1, Nat.sub(left, Fl.Row.room())), K.and.l(Bool.and(Bool.and(Bool.and(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(n)), Fl.Atom.fits(i)), Nat.is_le(Fl.Row.room(), left)), Fl.Code.fits(h1, Nat.sub(left, Fl.Row.room()))), Fl.Code.fits(m, Nat.sub(left, Fl.Row.room())), h)))))), Boo.and.i(Atom.is_bare(i), Bool.and(Code.is_bare(h1), Code.is_bare(m)), atom.fits(i, K.and.r(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(n)), Fl.Atom.fits(i), K.and.l(Bool.and(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(n)), Fl.Atom.fits(i)), Nat.is_le(Fl.Row.room(), left), K.and.l(Bool.and(Bool.and(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(n)), Fl.Atom.fits(i)), Nat.is_le(Fl.Row.room(), left)), Fl.Code.fits(h1, Nat.sub(left, Fl.Row.room())), K.and.l(Bool.and(Bool.and(Bool.and(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(n)), Fl.Atom.fits(i)), Nat.is_le(Fl.Row.room(), left)), Fl.Code.fits(h1, Nat.sub(left, Fl.Row.room()))), Fl.Code.fits(m, Nat.sub(left, Fl.Row.room())), h))))), Boo.and.i(Code.is_bare(h1), Code.is_bare(m), code.fits(h1, Nat.sub(left, Fl.Row.room()), K.and.r(Bool.and(Bool.and(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(n)), Fl.Atom.fits(i)), Nat.is_le(Fl.Row.room(), left)), Fl.Code.fits(h1, Nat.sub(left, Fl.Row.room())), K.and.l(Bool.and(Bool.and(Bool.and(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(n)), Fl.Atom.fits(i)), Nat.is_le(Fl.Row.room(), left)), Fl.Code.fits(h1, Nat.sub(left, Fl.Row.room()))), Fl.Code.fits(m, Nat.sub(left, Fl.Row.room())), h))), code.fits(m, Nat.sub(left, Fl.Row.room()), K.and.r(Bool.and(Bool.and(Bool.and(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(n)), Fl.Atom.fits(i)), Nat.is_le(Fl.Row.room(), left)), Fl.Code.fits(h1, Nat.sub(left, Fl.Row.room()))), Fl.Code.fits(m, Nat.sub(left, Fl.Row.room())), h))))))
    case Fl.Code.put{+a, +n, +i, +v, +h1, +m}:
      Boo.and.i(Atom.is_bare(a), Bool.and(Atom.is_bare(n), Bool.and(Atom.is_bare(i), Bool.and(Atom.is_bare(v), Bool.and(Code.is_bare(h1), Code.is_bare(m))))), atom.fits(a, K.and.l(Fl.Atom.fits(a), Fl.Atom.fits(n), K.and.l(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(n)), Fl.Atom.fits(i), K.and.l(Bool.and(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(n)), Fl.Atom.fits(i)), Fl.Atom.fits(v), K.and.l(Bool.and(Bool.and(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(n)), Fl.Atom.fits(i)), Fl.Atom.fits(v)), Nat.is_le(Fl.Put.room(), left), K.and.l(Bool.and(Bool.and(Bool.and(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(n)), Fl.Atom.fits(i)), Fl.Atom.fits(v)), Nat.is_le(Fl.Put.room(), left)), Fl.Code.fits(h1, Nat.sub(left, Fl.Put.room())), K.and.l(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(n)), Fl.Atom.fits(i)), Fl.Atom.fits(v)), Nat.is_le(Fl.Put.room(), left)), Fl.Code.fits(h1, Nat.sub(left, Fl.Put.room()))), Fl.Code.fits(m, Nat.sub(left, Fl.Put.room())), h))))))), Boo.and.i(Atom.is_bare(n), Bool.and(Atom.is_bare(i), Bool.and(Atom.is_bare(v), Bool.and(Code.is_bare(h1), Code.is_bare(m)))), atom.fits(n, K.and.r(Fl.Atom.fits(a), Fl.Atom.fits(n), K.and.l(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(n)), Fl.Atom.fits(i), K.and.l(Bool.and(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(n)), Fl.Atom.fits(i)), Fl.Atom.fits(v), K.and.l(Bool.and(Bool.and(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(n)), Fl.Atom.fits(i)), Fl.Atom.fits(v)), Nat.is_le(Fl.Put.room(), left), K.and.l(Bool.and(Bool.and(Bool.and(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(n)), Fl.Atom.fits(i)), Fl.Atom.fits(v)), Nat.is_le(Fl.Put.room(), left)), Fl.Code.fits(h1, Nat.sub(left, Fl.Put.room())), K.and.l(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(n)), Fl.Atom.fits(i)), Fl.Atom.fits(v)), Nat.is_le(Fl.Put.room(), left)), Fl.Code.fits(h1, Nat.sub(left, Fl.Put.room()))), Fl.Code.fits(m, Nat.sub(left, Fl.Put.room())), h))))))), Boo.and.i(Atom.is_bare(i), Bool.and(Atom.is_bare(v), Bool.and(Code.is_bare(h1), Code.is_bare(m))), atom.fits(i, K.and.r(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(n)), Fl.Atom.fits(i), K.and.l(Bool.and(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(n)), Fl.Atom.fits(i)), Fl.Atom.fits(v), K.and.l(Bool.and(Bool.and(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(n)), Fl.Atom.fits(i)), Fl.Atom.fits(v)), Nat.is_le(Fl.Put.room(), left), K.and.l(Bool.and(Bool.and(Bool.and(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(n)), Fl.Atom.fits(i)), Fl.Atom.fits(v)), Nat.is_le(Fl.Put.room(), left)), Fl.Code.fits(h1, Nat.sub(left, Fl.Put.room())), K.and.l(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(n)), Fl.Atom.fits(i)), Fl.Atom.fits(v)), Nat.is_le(Fl.Put.room(), left)), Fl.Code.fits(h1, Nat.sub(left, Fl.Put.room()))), Fl.Code.fits(m, Nat.sub(left, Fl.Put.room())), h)))))), Boo.and.i(Atom.is_bare(v), Bool.and(Code.is_bare(h1), Code.is_bare(m)), atom.fits(v, K.and.r(Bool.and(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(n)), Fl.Atom.fits(i)), Fl.Atom.fits(v), K.and.l(Bool.and(Bool.and(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(n)), Fl.Atom.fits(i)), Fl.Atom.fits(v)), Nat.is_le(Fl.Put.room(), left), K.and.l(Bool.and(Bool.and(Bool.and(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(n)), Fl.Atom.fits(i)), Fl.Atom.fits(v)), Nat.is_le(Fl.Put.room(), left)), Fl.Code.fits(h1, Nat.sub(left, Fl.Put.room())), K.and.l(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(n)), Fl.Atom.fits(i)), Fl.Atom.fits(v)), Nat.is_le(Fl.Put.room(), left)), Fl.Code.fits(h1, Nat.sub(left, Fl.Put.room()))), Fl.Code.fits(m, Nat.sub(left, Fl.Put.room())), h))))), Boo.and.i(Code.is_bare(h1), Code.is_bare(m), code.fits(h1, Nat.sub(left, Fl.Put.room()), K.and.r(Bool.and(Bool.and(Bool.and(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(n)), Fl.Atom.fits(i)), Fl.Atom.fits(v)), Nat.is_le(Fl.Put.room(), left)), Fl.Code.fits(h1, Nat.sub(left, Fl.Put.room())), K.and.l(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(n)), Fl.Atom.fits(i)), Fl.Atom.fits(v)), Nat.is_le(Fl.Put.room(), left)), Fl.Code.fits(h1, Nat.sub(left, Fl.Put.room()))), Fl.Code.fits(m, Nat.sub(left, Fl.Put.room())), h))), code.fits(m, Nat.sub(left, Fl.Put.room()), K.and.r(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Fl.Atom.fits(a), Fl.Atom.fits(n)), Fl.Atom.fits(i)), Fl.Atom.fits(v)), Nat.is_le(Fl.Put.room(), left)), Fl.Code.fits(h1, Nat.sub(left, Fl.Put.room()))), Fl.Code.fits(m, Nat.sub(left, Fl.Put.room())), h)))))))
    case Fl.Code.ret{+a}:
      atom.fits(a, h)
    case Fl.Code.eval{+a}:
      atom.fits(a, h)
    case Fl.Code.app{_, +a, +b}:
      two.fits(a, b, h)
    case Fl.Code.apply{_, +a, +b}:
      two.fits(a, b, h)
    case Fl.Code.min{+a, +b}:
      two.fits(a, b, h)
    case Fl.Code.jump{_, +as}:
      atoms.fits(as, h)
    case Fl.Code.stuck{}:
      {==}

# FACT: a block that fits, in however many words
def block.fits(b: Fl.Block, +most: U32, +h: Boo.True(Fl.Block.fits(b, most))) -> Boo.True(Block.is_bare(b)):
  match b:
    case Fl.Block{_, +w, +n, +c}:
      Boo.and.i(Fl.Way.fits(w, n), Code.is_bare(c), K.and.l(Fl.Way.fits(w, n), Fl.Code.fits(c, U32.to_nat(most)), h), code.fits(c, U32.to_nat(most), K.and.r(Fl.Way.fits(w, n), Fl.Code.fits(c, U32.to_nat(most)), h)))

# those that the optimizer keeps
def kept.fits(bs: List<&2, Fl.Block>, +h: Boo.True(Dr.Blocks.fit(bs))) -> Boo.True(Blocks.are_bare(bs)):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      Boo.and.i(Block.is_bare(b), Blocks.are_bare(rest), block.fits(b, Dr.Room.limit(), K.and.l(Fl.Block.fits(b, Dr.Room.limit()), Dr.Blocks.fit(rest), h)), kept.fits(rest, K.and.r(Fl.Block.fits(b, Dr.Room.limit()), Dr.Blocks.fit(rest), h)))

# bs from the last one on, then r
def rev.bare(bs: List<&2, Fl.Block>, +r: List<&2, Fl.Block>, +h: Boo.True(Blocks.are_bare(bs)), g: Boo.True(Blocks.are_bare(r))) -> Boo.True(Blocks.are_bare(Fa.Blocks.rev(bs, r))):
  match bs:
    case Nil{}:
      g
    case Con{+b, +rest}:
      rev.bare(rest, Con{b, r}, K.and.r(Block.is_bare(b), Blocks.are_bare(rest), h), Boo.and.i(Block.is_bare(b), Blocks.are_bare(r), K.and.l(Block.is_bare(b), Blocks.are_bare(rest), h), g))

# Plain blocks
# ------------

def good(c: Fl.Code, +sg: Gd.Sigs, +ns: Nm.Trie<Fc.Info>, h: Gd.Good(c, sg, ns)) -> Boo.True(Code.is_bare(c)):
  match c:
    case Fl.Code.op{+o, +d}:
      (a1, d1) = h
      Boo.and.i(Op.is_bare(o), Code.is_bare(d), op.fits(o, a1), good(d, sg, ns, d1))
    case Fl.Code.push{_, +as, +d}:
      (a1, d1) = h
      Boo.and.i(Atoms.are_bare(as), Code.is_bare(d), hold.fits(as, 2n, a1), good(d, sg, ns, d1))
    case Fl.Code.open{+a, +d}:
      (a1, d1) = h
      Boo.and.i(Atom.is_bare(a), Code.is_bare(d), atom.fits(a, a1), good(d, sg, ns, d1))
    case Fl.Code.split{_, +a, +d}:
      (a1, d1) = h
      Boo.and.i(Atom.is_bare(a), Code.is_bare(d), atom.fits(a, a1), good(d, sg, ns, d1))
    case Fl.Code.unpair{+a, +d}:
      (a1, d1) = h
      Boo.and.i(Atom.is_bare(a), Code.is_bare(d), atom.fits(a, a1), good(d, sg, ns, d1))
    case Fl.Code.pair{_, +a, +d}:
      (a1, d1) = h
      Boo.and.i(Atom.is_bare(a), Code.is_bare(d), atom.fits(a, a1), good(d, sg, ns, d1))
    case Fl.Code.data{+a, +d}:
      (a1, d1) = h
      Boo.and.i(Atom.is_bare(a), Code.is_bare(d), atom.fits(a, a1), good(d, sg, ns, d1))
    case Fl.Code.rfl{+a, +d}:
      (a1, d1) = h
      Boo.and.i(Atom.is_bare(a), Code.is_bare(d), atom.fits(a, a1), good(d, sg, ns, d1))
    case Fl.Code.norm{+a, +d}:
      (a1, d1) = h
      Boo.and.i(Atom.is_bare(a), Code.is_bare(d), atom.fits(a, a1), good(d, sg, ns, d1))
    case Fl.Code.mat{+a, _, +h1, +m}:
      (a1, (h2, m1)) = h
      Boo.and.i(Atom.is_bare(a), Bool.and(Code.is_bare(h1), Code.is_bare(m)), atom.fits(a, a1), Boo.and.i(Code.is_bare(h1), Code.is_bare(m), good(h1, sg, ns, h2), good(m, sg, ns, m1)))
    case Fl.Code.more{+a, +h1, +m}:
      (a1, (h2, m1)) = h
      Boo.and.i(Atom.is_bare(a), Bool.and(Code.is_bare(h1), Code.is_bare(m)), atom.fits(a, a1), Boo.and.i(Code.is_bare(h1), Code.is_bare(m), good(h1, sg, ns, h2), good(m, sg, ns, m1)))
    case Fl.Code.arm{+a, _, _, +h1, +o, +m}:
      (a1, (h2, (o1, m1))) = h
      Boo.and.i(Atom.is_bare(a), Bool.and(Code.is_bare(h1), Bool.and(Code.is_bare(o), Code.is_bare(m))), atom.fits(a, a1), Boo.and.i(Code.is_bare(h1), Bool.and(Code.is_bare(o), Code.is_bare(m)), good(h1, sg, ns, h2), Boo.and.i(Code.is_bare(o), Code.is_bare(m), good(o, sg, ns, o1), good(m, sg, ns, m1))))
    case Fl.Code.num{+t, +a, +h1, +m}:
      K.ff(Boo.True(Code.is_bare(Fl.Code.num{t, a, h1, m})), h)
    case Fl.Code.test{+t, +a, +b, +h1, +m}:
      K.ff(Boo.True(Code.is_bare(Fl.Code.test{t, a, b, h1, m})), h)
    case Fl.Code.len{+a, +h1, +m}:
      K.ff(Boo.True(Code.is_bare(Fl.Code.len{a, h1, m})), h)
    case Fl.Code.at{+a, +n, +i, +h1, +m}:
      K.ff(Boo.True(Code.is_bare(Fl.Code.at{a, n, i, h1, m})), h)
    case Fl.Code.put{+a, +n, +i, +v, +h1, +m}:
      K.ff(Boo.True(Code.is_bare(Fl.Code.put{a, n, i, v, h1, m})), h)
    case Fl.Code.ret{+a}:
      atom.fits(a, h)
    case Fl.Code.eval{+a}:
      atom.fits(a, h)
    case Fl.Code.app{_, +a, +b}:
      (a1, b1) = h
      Boo.and.i(Atom.is_bare(a), Atom.is_bare(b), atom.fits(a, a1), atom.fits(b, b1))
    case Fl.Code.apply{_, +a, +b}:
      (a1, b1) = h
      Boo.and.i(Atom.is_bare(a), Atom.is_bare(b), atom.fits(a, a1), atom.fits(b, b1))
    case Fl.Code.min{+a, +b}:
      (a1, b1) = h
      Boo.and.i(Atom.is_bare(a), Atom.is_bare(b), atom.fits(a, a1), atom.fits(b, b1))
    case Fl.Code.jump{_, +as}:
      (a1, _) = h
      atoms.fits(as, a1)
    case Fl.Code.stuck{}:
      {==}

# FACT: the blocks of the plain code, without a word on the room for their cells
def goods(bs: List<&2, Fl.Block>, +sg: Gd.Sigs, +ns: Nm.Trie<Fc.Info>, h: Gd.Goods(bs, sg, ns)) -> Boo.True(Blocks.are_bare(bs)):
  match bs:
    case Nil{}:
      {==}
    case Con{Fl.Block{+f, +w, +n, +c}, +rest}:
      ((a, b), d) = h
      Boo.and.i(Bool.and(Fl.Way.fits(w, n), Code.is_bare(c)), Blocks.are_bare(rest), Boo.and.i(Fl.Way.fits(w, n), Code.is_bare(c), a, good(c, sg, ns, b)), goods(rest, sg, ns, d))
