# The flag of a frame says that its block is quiet
# ================================================
#
# The header of a frame in the memory has the flags that the compiler gave it (Header of ../../Link/proofs/rel.bend with the marks of ./lanes_program.bend). When the flag 1 is there, and the program has the block of the
# frame, this block is quiet: the tables of a home are made of its own blocks and of the new ones, and the names of the new ones are no names of the program.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as Uw
import ../../../../Shared/bittree.bend as Bt
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/same.bend as Sa
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Select/forks.bend as Fk
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/find.bend as F
import ../../Link/proofs/rel.bend as Lr
import ../../Code/impl.bend as Cd
import ../group.bend as Gb
import ../impl.bend as Bui
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Shared/proofs/bittree.bend as Bp
import ./lanes_bodies.bend as Lb
import ./lanes_homes.bend as Lh
import ./lanes_marks.bend as M
import ./lanes_names.bend as Na
import ./lanes_program.bend as Pr
import ./lanes_words.bend as Lw
import ./lanes_record_code.bend as Rc
import ./hoist_act.bend as Ha
import ./hoist_find.bend as Hf

def Marks() -> Data:
  Lr.Marks()

# a mark of f that says fork
def Forks(ms: Marks(), +f: Nt.Fn) -> Data:
  match ms:
    case Nil{}:
      Empty
    case Con{Lr.Mark{_, +g, +a, _}, rest}:
      Gc.Alt(Gc.And({g == f : Nt.Fn}, {a == True{} : Bool}), Forks(rest, f))
    case Con{_, rest}:
      Forks(rest, f)

# the marks of the lists
# ----------------------

def bits.a(a: Bool, +b: Bool, h: {Uw.Bit(Lr.Bits(a, b)) == True{} : Bool}) -> {a == True{} : Bool}:
  match a b:
    case True{} _:
      {==}
    case False{} True{}:
      K.ft({False{} == True{} : Bool}, Equal.sym(Bool, False{}, True{}, h))
    case False{} False{}:
      K.ft({False{} == True{} : Bool}, Equal.sym(Bool, False{}, True{}, h))

def and.r(a: Bool, +b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      K.ff({b == True{} : Bool}, h)

def found.up(+d: Nt.Fn, +g: Nt.Fn, +a: Bool, +b: Bool, +rest: Marks(), +f: Nt.Fn, +o: U32, +ey: {Nt.Fn.is_eq(g, f) == True{} : Bool}, h: Gc.Alt(Forks(rest, f), {Uw.Bit(Lr.Bits(a, b)) == True{} : Bool})) -> Gc.Alt(Gc.Alt(Gc.And({g == f : Nt.Fn}, {a == True{} : Bool}), Forks(rest, f)), {Uw.Bit(o) == True{} : Bool}):
  match h:
    case Inl{x}:
      Inl{Inr{x}}
    case Inr{y}:
      Inl{Inl{(Sa.fn.eq(g, f, ey), bits.a(a, b, y))}}

def found.on(+g: Nt.Fn, +a: Bool, +rest: Marks(), +f: Nt.Fn, +o: U32, h: Gc.Alt(Forks(rest, f), {Uw.Bit(o) == True{} : Bool})) -> Gc.Alt(Gc.Alt(Gc.And({g == f : Nt.Fn}, {a == True{} : Bool}), Forks(rest, f)), {Uw.Bit(o) == True{} : Bool}):
  match h:
    case Inl{x}:
      Inl{Inr{x}}
    case Inr{y}:
      Inr{y}

# what finds gives is a mark of f or the word o
def found.in(z: Bool, y: Bool, +d: Nt.Fn, +g: Nt.Fn, +a: Bool, +b: Bool, +rest: Marks(), +c: Nt.Fn, +f: Nt.Fn, +o: U32, +ez: {Bool.and(Nt.Fn.is_eq(d, c), Nt.Fn.is_eq(g, f)) == z : Bool}, +ey: {Nt.Fn.is_eq(g, f) == y : Bool},
  h: {Uw.Bit(Bool.pick(U32, z, Lr.Bits(a, b), Lr.Marks.find(rest, c, f, Bool.pick(U32, y, Lr.Bits(a, b), o)))) == True{} : Bool},
  ih: @+p: U32 -> {Uw.Bit(Lr.Marks.find(rest, c, f, p)) == True{} : Bool} -> Gc.Alt(Forks(rest, f), {Uw.Bit(p) == True{} : Bool})) -> Gc.Alt(Gc.Alt(Gc.And({g == f : Nt.Fn}, {a == True{} : Bool}), Forks(rest, f)), {Uw.Bit(o) == True{} : Bool}):
  match z y:
    case True{} _:
      Inl{Inl{(Sa.fn.eq(g, f, and.r(Nt.Fn.is_eq(d, c), Nt.Fn.is_eq(g, f), ez)), bits.a(a, b, h))}}
    case False{} True{}:
      found.up(d, g, a, b, rest, f, o, ey, ih(Lr.Bits(a, b))(h))
    case False{} False{}:
      found.on(g, a, rest, f, o, ih(o)(h))

def finds(ms: Marks(), +c: Nt.Fn, +f: Nt.Fn, +o: U32, h: {Uw.Bit(Lr.Marks.find(ms, c, f, o)) == True{} : Bool}) -> Gc.Alt(Forks(ms, f), {Uw.Bit(o) == True{} : Bool}):
  match ms:
    case Nil{}:
      Inr{h}
    case Con{Lr.Mark.at{+d}, +rest}:
      finds(rest, c, f, o, h)
    case Con{Lr.Mark.lane{}, +rest}:
      finds(rest, c, f, o, h)
    case Con{Lr.Mark{+d, +g, +a, +b}, +rest}:
      found.in(Bool.and(Nt.Fn.is_eq(d, c), Nt.Fn.is_eq(g, f)), Nt.Fn.is_eq(g, f), d, g, a, b, rest, c, f, o, {==}, {==}, h, +p => q => finds(rest, c, f, p, q))

# a mark that says fork is in the table t, u
def Table(+t: Lb.Forks(), +u: Gb.Loud(), +f: Nt.Fn) -> Data:
  {M.Fork(t, u, f) == True{} : Bool}

def words.or(+t: Lb.Forks(), +u: Gb.Loud(), +r: Marks(), +rest: Marks(), +f: Nt.Fn, +g: Nt.Fn, h: Gc.Alt(Gc.And({g == f : Nt.Fn}, {M.Fork(t, u, g) == True{} : Bool}), Forks(rest, f)), k: Forks(rest, f) -> Gc.Alt(Table(t, u, f), Forks(r, f))) -> Gc.Alt(Table(t, u, f), Forks(r, f)):
  match h:
    case Inl{Tuple{+e, +a}}:
      Inl{(%e : Table(t, u, _); a)}
    case Inr{x}:
      k(x)

def words.fn(+ws: List<&2, Cd.Word32>, +c: Nt.Fn, +t: Lb.Forks(), +u: Gb.Loud(), +gs: List<&2, Nc.Rejoin>, +r: Marks(), +f: Nt.Fn, +g: Nt.Fn, h: Forks(Con{Lw.Mark.of(c, g, t, u, gs), Lw.Words.marks(ws, c, t, u, gs, r)}, f),
  k: Forks(Lw.Words.marks(ws, c, t, u, gs, r), f) -> Gc.Alt(Table(t, u, f), Forks(r, f))) -> Gc.Alt(Table(t, u, f), Forks(r, f)):
  words.or(t, u, r, Lw.Words.marks(ws, c, t, u, gs, r), f, g, h, k)

def words(ws: List<&2, Cd.Word32>, +c: Nt.Fn, +t: Lb.Forks(), +u: Gb.Loud(), +gs: List<&2, Nc.Rejoin>, +r: Marks(), +f: Nt.Fn, h: Forks(Lw.Words.marks(ws, c, t, u, gs, r), f)) -> Gc.Alt(Table(t, u, f), Forks(r, f)):
  match ws:
    case Nil{}:
      Inr{h}
    case Con{Cd.Word32.fn{+g}, Nil{}}:
      Inr{h}
    case Con{Cd.Word32.k{+x}, Nil{}}:
      Inr{h}
    case Con{Cd.Word32.label{+x}, Nil{}}:
      Inr{h}
    case Con{Cd.Word32.high{+x, +y}, Nil{}}:
      Inr{h}
    case Con{Cd.Word32.fn{+g}, Con{Cd.Word32.k{+x}, +rest}}:
      words.fn(rest, c, t, u, gs, r, f, g, h, q => words(rest, c, t, u, gs, r, f, q))
    case Con{Cd.Word32.fn{+g}, Con{Cd.Word32.fn{+x}, +rest}}:
      words(rest, c, t, u, gs, r, f, h)
    case Con{Cd.Word32.fn{+g}, Con{Cd.Word32.label{+x}, +rest}}:
      words(rest, c, t, u, gs, r, f, h)
    case Con{Cd.Word32.fn{+g}, Con{Cd.Word32.high{+x, +y}, +rest}}:
      words(rest, c, t, u, gs, r, f, h)
    case Con{Cd.Word32.k{+x}, Con{+w, +rest}}:
      words(rest, c, t, u, gs, r, f, h)
    case Con{Cd.Word32.label{+x}, Con{+w, +rest}}:
      words(rest, c, t, u, gs, r, f, h)
    case Con{Cd.Word32.high{+x, +y}, Con{+w, +rest}}:
      words(rest, c, t, u, gs, r, f, h)

def body(ws: List<&2, Cd.Word32>, +c: Nt.Fn, +t: Lb.Forks(), +u: Gb.Loud(), +gs: List<&2, Nc.Rejoin>, +r: Marks(), +f: Nt.Fn, h: Forks(Lw.Body.marks(ws, c, t, u, gs, r), f)) -> Gc.Alt(Table(t, u, f), Forks(r, f)):
  match ws:
    case Nil{}:
      Inr{h}
    case Con{+w, +rest}:
      words(rest, c, t, u, gs, r, f, h)

def bodies.or(+t: Lb.Forks(), +u: Gb.Loud(), +r: Marks(), +f: Nt.Fn, h: Gc.Alt(Table(t, u, f), Forks(r, f)), k: Forks(r, f) -> Table(t, u, f)) -> Table(t, u, f):
  match h:
    case Inl{x}:
      x
    case Inr{y}:
      k(y)

def bodies(bs: List<&2, Cd.Body>, +t: Lb.Forks(), +u: Gb.Loud(), +f: Nt.Fn, h: Forks(Lw.Bodies.marks(bs, t, u), f)) -> Table(t, u, f):
  match bs:
    case Nil{}:
      Empty.absurd(Table(t, u, f), h)
    case Con{Cd.Body{+c, +x, +y, +ws}, +rest}:
      bodies.or(t, u, Lw.Bodies.marks(rest, t, u), f, body(ws, c, t, u, Fk.Frames.first(t, c), Lw.Bodies.marks(rest, t, u), f, h), q => bodies(rest, t, u, f, q))

def and.back(+g: Nt.Fn, +a: Bool, +rest: Marks(), +ns: Marks(), +f: Nt.Fn, h: Gc.Alt(Forks(rest, f), Forks(ns, f))) -> Gc.Alt(Gc.Alt(Gc.And({g == f : Nt.Fn}, {a == True{} : Bool}), Forks(rest, f)), Forks(ns, f)):
  match h:
    case Inl{x}:
      Inl{Inr{x}}
    case Inr{y}:
      Inr{y}

def and.one(+g: Nt.Fn, +a: Bool, +rest: Marks(), +ns: Marks(), +f: Nt.Fn, h: Gc.Alt(Gc.And({g == f : Nt.Fn}, {a == True{} : Bool}), Forks(Lb.And(rest, ns), f)), k: Forks(Lb.And(rest, ns), f) -> Gc.Alt(Forks(rest, f), Forks(ns, f))) ->
  Gc.Alt(Gc.Alt(Gc.And({g == f : Nt.Fn}, {a == True{} : Bool}), Forks(rest, f)), Forks(ns, f)):
  match h:
    case Inl{x}:
      Inl{Inl{x}}
    case Inr{y}:
      and.back(g, a, rest, ns, f, k(y))

def and.split(ms: Marks(), +ns: Marks(), +f: Nt.Fn, h: Forks(Lb.And(ms, ns), f)) -> Gc.Alt(Forks(ms, f), Forks(ns, f)):
  match ms:
    case Nil{}:
      Inr{h}
    case Con{Lr.Mark.at{+d}, +rest}:
      and.split(rest, ns, f, h)
    case Con{Lr.Mark.lane{}, +rest}:
      and.split(rest, ns, f, h)
    case Con{Lr.Mark{+d, +g, +a, +b}, +rest}:
      and.one(g, a, rest, ns, f, h, q => and.split(rest, ns, f, q))

# The home
# --------

# the table of one of the homes has f
def Homes.have(ps: List<&2, Fs.Part>, +f: Nt.Fn) -> Data:
  match ps:
    case Nil{}:
      Empty
    case Con{Fs.Part{_, +bs}, rest}:
      Gc.Alt({M.Fork(M.Table(Lh.Tables(bs)), Gb.Blocks.loud(Lh.Tables(bs), Bt.BitTree.none{}), f) == True{} : Bool}, Homes.have(rest, f))

def Last(+y: Rt.Layout, +st: Pr.Blocks()) -> List<&2, Cd.Body>:
  Bui.Funs.bodies(Rl.Runtime.funs(y), Bui.Funs.bodies(Sl.Blocks.sel(st), Nil{}))

def none.at(+f: Nt.Fn) -> {Fk.Frames.at(Bt.BitTree.none{}, f) == None{} : Maybe<&2, Fk.Entry>}:
  %Equal.sym(Maybe<&2, Fk.Entry>, Bt.BitTree.get32(Fk.Entry, Bt.BitTree.none{}, U32.from_nat(Sl.Fn.num(f))), None{}, Bp.get32.none(Fk.Entry, U32.from_nat(Sl.Fn.num(f)))) : {Fk.Entry.at(f, _) == None{} : Maybe<&2, Fk.Entry>}
  {==}

def last.or(+y: Rt.Layout, +st: Pr.Blocks(), +f: Nt.Fn, h: Gc.Alt(Forks(Lw.Bodies.marks(Last(y, st), Bt.BitTree.none{}, Bt.BitTree.none{}), f), Empty), k: Forks(Lw.Bodies.marks(Last(y, st), Bt.BitTree.none{}, Bt.BitTree.none{}), f) -> Table(Bt.BitTree.none{}, Bt.BitTree.none{}, f)) -> Table(Bt.BitTree.none{}, Bt.BitTree.none{}, f):
  match h:
    case Inl{x}:
      k(x)
    case Inr{e}:
      Empty.absurd(Table(Bt.BitTree.none{}, Bt.BitTree.none{}, f), e)

# the runtime and the start have no tables
def none.not(+f: Nt.Fn, h: Table(Bt.BitTree.none{}, Bt.BitTree.none{}, f)) -> Empty:
  K.ff(Empty, (%none.at(f) : {Bool.and(Gb.Entry.is_some(_), Gb.Loud.is(Bt.BitTree.get32(Nt.Fn, Bt.BitTree.none{}, U32.from_nat(Sl.Fn.num(f))), f)) == True{} : Bool}; h))

def last.of(+y: Rt.Layout, +st: Pr.Blocks(), +f: Nt.Fn, h: Forks(Lb.Homes.marks(Pr.Homes(Nil{}, y, st)), f)) -> Table(Bt.BitTree.none{}, Bt.BitTree.none{}, f):
  last.or(y, st, f, and.split(Lw.Bodies.marks(Last(y, st), Bt.BitTree.none{}, Bt.BitTree.none{}), Nil{}, f, h), q => bodies(Last(y, st), Bt.BitTree.none{}, Bt.BitTree.none{}, f, q))

def homes.or(+bs: Pr.Blocks(), +rest: List<&2, Fs.Part>, +y: Rt.Layout, +st: Pr.Blocks(), +f: Nt.Fn, h: Gc.Alt(Forks(Lw.Bodies.marks(Gb.Funs.bodies(Lh.Funs.both(bs)), M.Table(Lh.Tables(bs)), Gb.Blocks.loud(Lh.Tables(bs), Bt.BitTree.none{})), f), Forks(Lb.Homes.marks(Pr.Homes(rest, y, st)), f)),
  k: Forks(Lb.Homes.marks(Pr.Homes(rest, y, st)), f) -> Homes.have(rest, f)) -> Homes.have(Con{Fs.Part{Nt.Home.rt{}, bs}, rest}, f):
  match h:
    case Inl{x}:
      Inl{bodies(Gb.Funs.bodies(Lh.Funs.both(bs)), M.Table(Lh.Tables(bs)), Gb.Blocks.loud(Lh.Tables(bs), Bt.BitTree.none{}), f, x)}
    case Inr{z}:
      Inr{k(z)}

def homes(ps: List<&2, Fs.Part>, +y: Rt.Layout, +st: Pr.Blocks(), +f: Nt.Fn, h: Forks(Lb.Homes.marks(Pr.Homes(ps, y, st)), f)) -> Homes.have(ps, f):
  match ps:
    case Nil{}:
      Empty.absurd(Empty, none.not(f, last.of(y, st, f, h)))
    case Con{Fs.Part{+g, +bs}, +rest}:
      homes.or(bs, rest, y, st, f, and.split(Lw.Bodies.marks(Gb.Funs.bodies(Lh.Funs.both(bs)), M.Table(Lh.Tables(bs)), Gb.Blocks.loud(Lh.Tables(bs), Bt.BitTree.none{})), Lb.Homes.marks(Pr.Homes(rest, y, st)), f, h), q => homes(rest, y, st, f, q))
