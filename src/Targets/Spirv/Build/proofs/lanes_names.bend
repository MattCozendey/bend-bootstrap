# The names of the blocks of a program
# ====================================
#
# Each name is there once: so a block that stands in the program is the one that Flow finds by its name. And the function of the block of a frame has the code of
# this block, one instruction after another: only a block that is called with arguments can be Array.new, which has another code.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/bittree.bend as Bt
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/same.bend as Sa
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/forks.bend as Fk
import ../../../../Compiler/Select/proofs/find.bend as Fi
import ../../../../Compiler/Drive/proofs/prog_find.bend as Pf
import ../../../../Compiler/Drive/proofs/run_blocks.bend as Rb
import ../group.bend as Gb
import ./lanes_marks.bend as M

def Bs() -> Data:
  List<&2, Fl.Block>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def On(xs: Bs(), ys: Bs()) -> Bs():
  List.append(&2, Fl.Block, xs, ys)

# Statements
# ----------

# STATEMENT: b stands somewhere in the program p, so Flow finds it by its name
def Prog.once() -> Type:
  @+p: Fs.Prog -> Yes(Fs.Prog.is_ok(p)) -> @+xs: Bs() -> @+b: Fl.Block -> @+ys: Bs() -> {Fs.Prog.blocks(p) == On(xs, Con{b, ys}) : Bs()} -> {Fl.Block.find(Fs.Prog.blocks(p), Fi.Name.of(b)) == Some{b} : Maybe<&2, Fl.Block>}

# STATEMENT: the same for the blocks of one home, as the compiler of the lanes gets them
def Home.once() -> Type:
  @+h: Nt.Home -> @+u: Nat -> @+bs: Bs() -> Yes(Fs.Blocks.are_of(bs, h, u)) -> @+xs: Bs() -> @+b: Fl.Block -> @+ys: Bs() -> {bs == On(xs, Con{b, ys}) : Bs()} -> {Fl.Block.find(bs, Fi.Name.of(b)) == Some{b} : Maybe<&2, Fl.Block>}

# STATEMENT: a header with the flag 1 of a frame g, in the home h with the blocks bs: Flow finds the block of g, it is one of a frame, and it is quiet
def Flag.finds() -> Type:
  @+h: Nt.Home -> @+k: Nat -> @+bs: Bs() -> Yes(Fs.Blocks.are_of(bs, h, k)) -> @+u: Gb.Loud() -> @+g: Nt.Fn -> Yes(M.Fork(M.Table(bs), u, g)) ->
    Hp.Ex(Nat, n => Hp.Ex(Fl.Code, c => Gc.And({Fl.Block.find(bs, g) == Some{Fl.Block{g, Fl.Way.frame{}, n, c}} : Maybe<&2, Fl.Block>}, Yes(Fk.Block.is_quiet(Fl.Block{g, Fl.Way.frame{}, n, c})))))

# STATEMENT: the hoist of frames keeps the names of a home
def Hoist.names() -> Type:
  @+h: Nt.Home -> @+u: Nat -> @+bs: Bs() -> Yes(Fs.Blocks.are_of(bs, h, u)) -> Yes(Fs.Blocks.are_of(Gb.Blocks.hoist(bs), h, u))

# STATEMENT: the function of the block of a frame
def Frame.fun() -> Type:
  @+h: Nt.Home -> @+all: Bs() -> @+f: Nt.Fn -> @+n: Nat -> @+c: Fl.Code ->
    {Sl.Fun.walk(Sl.Walk.of(h, all, Fl.Block{f, Fl.Way.frame{}, n, c}), Fl.Block{f, Fl.Way.frame{}, n, c}) == Sl.Block.fun(Fl.Block{f, Fl.Way.frame{}, n, c}) : Nt.Fun}

# Lists of blocks whose names are not the same
# --------------------------------------------

# no block of bs has the name f
def Lacks(bs: Bs(), +f: Nt.Fn) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{b, rest}:
      Bool.not(Fl.Block.is_at(b, f)) && Lacks(rest, f)

def Apart(bs: Bs()) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{b, +rest}:
      Lacks(rest, Fi.Name.of(b)) && Apart(rest)

# no block of xs has a name of ys
def Cross(xs: Bs(), +ys: Bs()) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{b, rest}:
      Lacks(ys, Fi.Name.of(b)) && Cross(rest, ys)

def not.of(b: Bool, h: No(b)) -> Yes(Bool.not(b)):
  match b:
    case True{}:
      Equal.sym(Bool, True{}, False{}, h)
    case False{}:
      {==}

def lacks.on(xs: Bs(), +ys: Bs(), +f: Nt.Fn, +a: Yes(Lacks(xs, f)), +b: Yes(Lacks(ys, f))) -> Yes(Lacks(On(xs, ys), f)):
  match xs:
    case Nil{}:
      b
    case Con{+x, +rest}:
      K.and.i(Bool.not(Fl.Block.is_at(x, f)), Lacks(On(rest, ys), f), K.and.l(Bool.not(Fl.Block.is_at(x, f)), Lacks(rest, f), a), lacks.on(rest, ys, f, K.and.r(Bool.not(Fl.Block.is_at(x, f)), Lacks(rest, f), a), b))

def apart.on(xs: Bs(), +ys: Bs(), +a: Yes(Apart(xs)), +b: Yes(Apart(ys)), +c: Yes(Cross(xs, ys))) -> Yes(Apart(On(xs, ys))):
  match xs:
    case Nil{}:
      b
    case Con{+x, +rest}:
      K.and.i(Lacks(On(rest, ys), Fi.Name.of(x)), Apart(On(rest, ys)), lacks.on(rest, ys, Fi.Name.of(x), K.and.l(Lacks(rest, Fi.Name.of(x)), Apart(rest), a), K.and.l(Lacks(ys, Fi.Name.of(x)), Cross(rest, ys), c)),
        apart.on(rest, ys, K.and.r(Lacks(rest, Fi.Name.of(x)), Apart(rest), a), b, K.and.r(Lacks(ys, Fi.Name.of(x)), Cross(rest, ys), c)))

def find.here(b: Fl.Block, +rest: Bs()) -> {Fl.Block.find(Con{b, rest}, Fi.Name.of(b)) == Some{b} : Maybe<&2, Fl.Block>}:
  match b:
    case Fl.Block{+f, +w, +n, +c}:
      %Equal.sym(Bool, Nt.Fn.is_eq(f, f), True{}, Sa.fn.refl(f)) : {Fl.Block.find.if(_, Fl.Block{f, w, n, c}, z => Fl.Block.find(rest, f)) == Some{Fl.Block{f, w, n, c}} : Maybe<&2, Fl.Block>}
      {==}

# a block after others whose names it has not
def lacks.at(xs: Bs(), +b: Fl.Block, +ys: Bs(), +f: Nt.Fn, +h: Yes(Lacks(On(xs, Con{b, ys}), f))) -> No(Fl.Block.is_at(b, f)):
  match xs:
    case Nil{}:
      K.not.t(Fl.Block.is_at(b, f), K.and.l(Bool.not(Fl.Block.is_at(b, f)), Lacks(ys, f), h))
    case Con{+x, +rest}:
      lacks.at(rest, b, ys, f, K.and.r(Bool.not(Fl.Block.is_at(x, f)), Lacks(On(rest, Con{b, ys}), f), h))

def self.at(b: Fl.Block) -> Yes(Fl.Block.is_at(b, Fi.Name.of(b))):
  match b:
    case Fl.Block{+f, _, _, _}:
      Sa.fn.refl(f)

def turn.if(b: Bool, +x: Fl.Block, +y: Fl.Block, +e: {Fl.Block.is_at(x, Fi.Name.of(y)) == b : Bool}, h: No(Fl.Block.is_at(y, Fi.Name.of(x)))) -> No(b):
  match b:
    case False{}:
      {==}
    case True{}:
      Equal.trans(Bool, True{}, Fl.Block.is_at(y, Fi.Name.of(x)), False{}, Equal.sym(Bool, Fl.Block.is_at(y, Fi.Name.of(x)), True{}, (%Equal.sym(Nt.Fn, Fi.Name.of(x), Fi.Name.of(y), Fi.at.name(x, Fi.Name.of(y), e)) : Yes(Fl.Block.is_at(y, _)); self.at(y))), h)

def once.if(b: Bool, +x: Fl.Block, +f: Nt.Fn, +rest: Bs(), +y: Fl.Block, n: No(b), h: {Fl.Block.find(rest, f) == Some{y} : Maybe<&2, Fl.Block>}) -> {Fl.Block.find.if(b, x, z => Fl.Block.find(rest, f)) == Some{y} : Maybe<&2, Fl.Block>}:
  match b:
    case True{}:
      K.ft({Some{x} == Some{y} : Maybe<&2, Fl.Block>}, n)
    case False{}:
      h

def once(xs: Bs(), +b: Fl.Block, +ys: Bs(), +h: Yes(Apart(On(xs, Con{b, ys})))) -> {Fl.Block.find(On(xs, Con{b, ys}), Fi.Name.of(b)) == Some{b} : Maybe<&2, Fl.Block>}:
  match xs:
    case Nil{}:
      find.here(b, ys)
    case Con{+x, +rest}:
      once.if(Fl.Block.is_at(x, Fi.Name.of(b)), x, Fi.Name.of(b), On(rest, Con{b, ys}), b,
        turn.if(Fl.Block.is_at(x, Fi.Name.of(b)), x, b, {==}, lacks.at(rest, b, ys, Fi.Name.of(x), K.and.l(Lacks(On(rest, Con{b, ys}), Fi.Name.of(x)), Apart(On(rest, Con{b, ys})), h))),
        once(rest, b, ys, K.and.r(Lacks(On(rest, Con{b, ys}), Fi.Name.of(x)), Apart(On(rest, Con{b, ys})), h)))

# One home
# --------

def Fn(+h: Nt.Home, +u: Nat) -> Nt.Fn:
  Nt.Home.fn(h, u)

def less.not(u: Nat, v: Nat, l: Gc.Le(1n+u, v)) -> No(Nat.is_eq(v, u)):
  match u v:
    case 0n 0n:
      Equal.sym(Bool, False{}, True{}, l)
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+(+m) 1n+(+k):
      less.not(m, k, l)

def named.at(b: Fl.Block, +f: Nt.Fn, +g: Nt.Fn, a: Yes(Fl.Block.is_at(b, g)), n: No(Nt.Fn.is_eq(g, f))) -> No(Fl.Block.is_at(b, f)):
  match b:
    case Fl.Block{+x, _, _, _}:
      %Equal.sym(Nt.Fn, x, g, Sa.fn.eq(x, g, a)) : No(Nt.Fn.is_eq(_, f))
      n

def named.not(+b: Fl.Block, +f: Nt.Fn, +g: Nt.Fn, +a: Yes(Fl.Block.is_at(b, g)), n: No(Nt.Fn.is_eq(g, f))) -> Yes(Bool.not(Fl.Block.is_at(b, f))):
  not.of(Fl.Block.is_at(b, f), named.at(b, f, g, a, n))

# the numbers from v on are not u
def home.lacks(bs: Bs(), +h: Nt.Home, +u: Nat, +v: Nat, +l: Gc.Le(1n+u, v), +a: Yes(Fs.Blocks.are_of(bs, h, v))) -> Yes(Lacks(bs, Fn(h, u))):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      K.and.i(Bool.not(Fl.Block.is_at(b, Fn(h, u))), Lacks(rest, Fn(h, u)),
        named.not(b, Fn(h, u), Fn(h, v), K.and.l(Fl.Block.is_at(b, Fn(h, v)), Fs.Blocks.are_of(rest, h, 1n+v), a), Equal.trans(Bool, Nt.Fn.is_eq(Fn(h, v), Fn(h, u)), Nat.is_eq(v, u), False{}, Rb.fn.number(h, v, u), less.not(u, v, l))),
        home.lacks(rest, h, u, 1n+v, K.le.trans(1n+u, v, 1n+v, l, K.le.right(1n, v)), K.and.r(Fl.Block.is_at(b, Fn(h, v)), Fs.Blocks.are_of(rest, h, 1n+v), a)))

def home.apart(bs: Bs(), +h: Nt.Home, +u: Nat, +a: Yes(Fs.Blocks.are_of(bs, h, u))) -> Yes(Apart(bs)):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +r = K.and.r(Fl.Block.is_at(b, Fn(h, u)), Fs.Blocks.are_of(rest, h, 1n+u), a)
      K.and.i(Lacks(rest, Fi.Name.of(b)), Apart(rest), (%Equal.sym(Nt.Fn, Fi.Name.of(b), Fn(h, u), Fi.at.name(b, Fn(h, u), K.and.l(Fl.Block.is_at(b, Fn(h, u)), Fs.Blocks.are_of(rest, h, 1n+u), a))) : Yes(Lacks(rest, _));
        home.lacks(rest, h, u, 1n+u, K.le.refl(1n+u), r)), home.apart(rest, h, 1n+u, r))

# another home
def other.lacks(bs: Bs(), +g: Nt.Home, +v: Nat, +h: Nt.Home, +u: Nat, +n: No(Nt.Home.is_eq(g, h)), +a: Yes(Fs.Blocks.are_of(bs, g, v))) -> Yes(Lacks(bs, Fn(h, u))):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      K.and.i(Bool.not(Fl.Block.is_at(b, Fn(h, u))), Lacks(rest, Fn(h, u)), named.not(b, Fn(h, u), Fn(g, v), K.and.l(Fl.Block.is_at(b, Fn(g, v)), Fs.Blocks.are_of(rest, g, 1n+v), a), Pf.home.other(g, h, v, u, n)),
        other.lacks(rest, g, 1n+v, h, u, n, K.and.r(Fl.Block.is_at(b, Fn(g, v)), Fs.Blocks.are_of(rest, g, 1n+v), a)))

# The homes of a program
# ----------------------

def or.l(a: Bool, -b: Bool, h: No(Bool.or(a, b))) -> No(a):
  match a:
    case True{}:
      h
    case False{}:
      {==}

def or.r(a: Bool, b: Bool, h: No(Bool.or(a, b))) -> No(b):
  match a:
    case True{}:
      K.ft(No(b), h)
    case False{}:
      h

def parts.lacks(ps: List<&2, Fs.Part>, +h: Nt.Home, +u: Nat, +n: No(Fs.Parts.has(ps, h)), +a: Yes(Fs.Parts.are_named(ps))) -> Yes(Lacks(Fs.Parts.blocks(ps), Fn(h, u))):
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+g, +bs}, +rest}:
      +a1 = K.and.l(Bool.not(Nt.Home.is_eq(g, Nt.Home.rt{})) && Bool.not(Fs.Parts.has(rest, g)) && Fs.Blocks.are_of(bs, g, 0n), Fs.Parts.are_named(rest), a)
      lacks.on(bs, Fs.Parts.blocks(rest), Fn(h, u), other.lacks(bs, g, 0n, h, u, or.l(Nt.Home.is_eq(g, h), Fs.Parts.has(rest, h), n), K.and.r(Bool.not(Nt.Home.is_eq(g, Nt.Home.rt{})) && Bool.not(Fs.Parts.has(rest, g)), Fs.Blocks.are_of(bs, g, 0n), a1)),
        parts.lacks(rest, h, u, or.r(Nt.Home.is_eq(g, h), Fs.Parts.has(rest, h), n), K.and.r(Bool.not(Nt.Home.is_eq(g, Nt.Home.rt{})) && Bool.not(Fs.Parts.has(rest, g)) && Fs.Blocks.are_of(bs, g, 0n), Fs.Parts.are_named(rest), a)))

# the home of the runtime is none of them
def parts.rt(ps: List<&2, Fs.Part>, +a: Yes(Fs.Parts.are_named(ps))) -> No(Fs.Parts.has(ps, Nt.Home.rt{})):
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+g, +bs}, +rest}:
      +a1 = K.and.l(Bool.not(Nt.Home.is_eq(g, Nt.Home.rt{})) && Bool.not(Fs.Parts.has(rest, g)) && Fs.Blocks.are_of(bs, g, 0n), Fs.Parts.are_named(rest), a)
      +a2 = K.and.l(Bool.not(Nt.Home.is_eq(g, Nt.Home.rt{})) && Bool.not(Fs.Parts.has(rest, g)), Fs.Blocks.are_of(bs, g, 0n), a1)
      %Equal.sym(Bool, Nt.Home.is_eq(g, Nt.Home.rt{}), False{}, K.not.t(Nt.Home.is_eq(g, Nt.Home.rt{}), K.and.l(Bool.not(Nt.Home.is_eq(g, Nt.Home.rt{})), Bool.not(Fs.Parts.has(rest, g)), a2))) : No(Bool.or(_, Fs.Parts.has(rest, Nt.Home.rt{})))
      parts.rt(rest, K.and.r(Bool.not(Nt.Home.is_eq(g, Nt.Home.rt{})) && Bool.not(Fs.Parts.has(rest, g)) && Fs.Blocks.are_of(bs, g, 0n), Fs.Parts.are_named(rest), a))

# the blocks xs of the home h have no name of the other homes
def home.cross.parts(xs: Bs(), +ps: List<&2, Fs.Part>, +h: Nt.Home, +u: Nat, +a: Yes(Fs.Blocks.are_of(xs, h, u)), +n: No(Fs.Parts.has(ps, h)), +r: Yes(Fs.Parts.are_named(ps))) -> Yes(Cross(xs, Fs.Parts.blocks(ps))):
  match xs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      K.and.i(Lacks(Fs.Parts.blocks(ps), Fi.Name.of(b)), Cross(rest, Fs.Parts.blocks(ps)),
        (%Equal.sym(Nt.Fn, Fi.Name.of(b), Fn(h, u), Fi.at.name(b, Fn(h, u), K.and.l(Fl.Block.is_at(b, Fn(h, u)), Fs.Blocks.are_of(rest, h, 1n+u), a))) : Yes(Lacks(Fs.Parts.blocks(ps), _)); parts.lacks(ps, h, u, n, r)),
        home.cross.parts(rest, ps, h, 1n+u, K.and.r(Fl.Block.is_at(b, Fn(h, u)), Fs.Blocks.are_of(rest, h, 1n+u), a), n, r))

def parts.apart(ps: List<&2, Fs.Part>, +a: Yes(Fs.Parts.are_named(ps))) -> Yes(Apart(Fs.Parts.blocks(ps))):
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+g, +bs}, +rest}:
      +a1 = K.and.l(Bool.not(Nt.Home.is_eq(g, Nt.Home.rt{})) && Bool.not(Fs.Parts.has(rest, g)) && Fs.Blocks.are_of(bs, g, 0n), Fs.Parts.are_named(rest), a)
      +a2 = K.and.l(Bool.not(Nt.Home.is_eq(g, Nt.Home.rt{})) && Bool.not(Fs.Parts.has(rest, g)), Fs.Blocks.are_of(bs, g, 0n), a1)
      +r = K.and.r(Bool.not(Nt.Home.is_eq(g, Nt.Home.rt{})) && Bool.not(Fs.Parts.has(rest, g)) && Fs.Blocks.are_of(bs, g, 0n), Fs.Parts.are_named(rest), a)
      +o = K.and.r(Bool.not(Nt.Home.is_eq(g, Nt.Home.rt{})) && Bool.not(Fs.Parts.has(rest, g)), Fs.Blocks.are_of(bs, g, 0n), a1)
      +n = K.not.t(Fs.Parts.has(rest, g), K.and.r(Bool.not(Nt.Home.is_eq(g, Nt.Home.rt{})), Bool.not(Fs.Parts.has(rest, g)), a2))
      apart.on(bs, Fs.Parts.blocks(rest), home.apart(bs, g, 0n, o), parts.apart(rest, r), home.cross.parts(bs, rest, g, 0n, o, n, r))

# The whole program
# -----------------

# the names are of the runtime and have small numbers
def Fn.small(f: Nt.Fn) -> Bool:
  match f:
    case Nt.Fn.rt{u}:
      Nat.is_le(1n+u, 127n)
    case Nt.Fn.def{_, _, _}:
      False{}

def Small(xs: Bs()) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{b, rest}:
      Fn.small(Fi.Name.of(b)) && Small(rest)

def small.lacks(f: Nt.Fn, +st: Bs(), +ps: List<&2, Fs.Part>, +s: Yes(Fn.small(f)), +a: Yes(Fs.Blocks.are_of(st, Nt.Home.rt{}, 127n)), +n: Yes(Fs.Parts.are_named(ps))) -> Yes(Lacks(On(st, Fs.Parts.blocks(ps)), f)):
  match f:
    case Nt.Fn.rt{+u}:
      lacks.on(st, Fs.Parts.blocks(ps), Nt.Fn.rt{u}, home.lacks(st, Nt.Home.rt{}, u, 127n, s, a), parts.lacks(ps, Nt.Home.rt{}, u, parts.rt(ps, n), n))
    case Nt.Fn.def{+x, +y, +z}:
      K.ff(Yes(Lacks(On(st, Fs.Parts.blocks(ps)), Nt.Fn.def{x, y, z})), s)

def small.cross(xs: Bs(), +st: Bs(), +ps: List<&2, Fs.Part>, +s: Yes(Small(xs)), +a: Yes(Fs.Blocks.are_of(st, Nt.Home.rt{}, 127n)), +n: Yes(Fs.Parts.are_named(ps))) -> Yes(Cross(xs, On(st, Fs.Parts.blocks(ps)))):
  match xs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      K.and.i(Lacks(On(st, Fs.Parts.blocks(ps)), Fi.Name.of(b)), Cross(rest, On(st, Fs.Parts.blocks(ps))), small.lacks(Fi.Name.of(b), st, ps, K.and.l(Fn.small(Fi.Name.of(b)), Small(rest), s), a, n), small.cross(rest, st, ps, K.and.r(Fn.small(Fi.Name.of(b)), Small(rest), s), a, n))

def whole.apart(+st: Bs(), +ps: List<&2, Fs.Part>, +a: Yes(Fs.Blocks.are_of(st, Nt.Home.rt{}, 127n)), +n: Yes(Fs.Parts.are_named(ps))) -> Yes(Apart(On(Fi.Prog.rt(), On(st, Fs.Parts.blocks(ps))))):
  apart.on(Fi.Prog.rt(), On(st, Fs.Parts.blocks(ps)), {==}, apart.on(st, Fs.Parts.blocks(ps), home.apart(st, Nt.Home.rt{}, 127n, a), parts.apart(ps, n), home.cross.parts(st, ps, Nt.Home.rt{}, 127n, a, parts.rt(ps, n), n)), small.cross(Fi.Prog.rt(), st, ps, {==}, a, n))

def prog.apart(p: Fs.Prog, +ok: Yes(Fs.Prog.is_ok(p))) -> Yes(Apart(Fs.Prog.blocks(p))):
  match p:
    case Fs.Prog{+st, +ps}:
      +bs = Fs.Prog.blocks(Fs.Prog{st, ps})
      +a = K.and.l(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start()) && Fs.Parts.are_named(ps) && Fs.Block.takes(Fl.Block.find(bs, Nt.Fn.rt{Fs.Prog.start()}), 1n), Fs.Blocks.are_ok(On(st, Fs.Parts.blocks(ps)), bs), ok)
      +b = K.and.l(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start()) && Fs.Parts.are_named(ps), Fs.Block.takes(Fl.Block.find(bs, Nt.Fn.rt{Fs.Prog.start()}), 1n), a)
      whole.apart(st, ps, K.and.l(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start()), Fs.Parts.are_named(ps), b), K.and.r(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start()), Fs.Parts.are_named(ps), b))

def once.in(+bs: Bs(), +xs: Bs(), +b: Fl.Block, +ys: Bs(), a: Yes(Apart(bs)), +e: {bs == On(xs, Con{b, ys}) : Bs()}) -> {Fl.Block.find(bs, Fi.Name.of(b)) == Some{b} : Maybe<&2, Fl.Block>}:
  %Equal.sym(Bs(), bs, On(xs, Con{b, ys}), e) : {Fl.Block.find(_, Fi.Name.of(b)) == Some{b} : Maybe<&2, Fl.Block>}
  once(xs, b, ys, (%e : Yes(Apart(_)); a))

def prog.once() -> Prog.once():
  +p => +ok => +xs => +b => +ys => +e => once.in(Fs.Prog.blocks(p), xs, b, ys, prog.apart(p, ok), e)

def home.once() -> Home.once():
  +h => +u => +bs => +a => +xs => +b => +ys => +e => once.in(bs, xs, b, ys, home.apart(bs, h, u, a), e)

# The flag 1
# ----------

def flag.of(+h: Nt.Home, +k: Nat, +bs: Bs(), +a: Yes(Fs.Blocks.are_of(bs, h, k)), +g: Nt.Fn, w: Hp.Ex(Fk.Entry, e => M.Of(bs, g, e))) ->
  Hp.Ex(Nat, n => Hp.Ex(Fl.Code, c => Gc.And({Fl.Block.find(bs, g) == Some{Fl.Block{g, Fl.Way.frame{}, n, c}} : Maybe<&2, Fl.Block>}, Yes(Fk.Block.is_quiet(Fl.Block{g, Fl.Way.frame{}, n, c}))))):
  (+e, (+xs, (+n, (+c, (+ys, (q, (_, z))))))) = w
  (n, (c, (home.once()(h, k, bs, a, xs, Fl.Block{g, Fl.Way.frame{}, n, c}, ys, q), z)))

def flag.finds() -> Flag.finds():
  +h => +k => +bs => +a => +u => +g => f => flag.of(h, k, bs, a, g, M.flag()(bs, u, g, f))

def hoist.at(b: Fl.Block, +t: Gb.Hoists(), +f: Nt.Fn) -> {Fl.Block.is_at(Gb.Block.hoist(b, t), f) == Fl.Block.is_at(b, f) : Bool}:
  match b:
    case Fl.Block{+g, +w, +n, +c}:
      {==}

def hoist.in(bs: Bs(), +t: Gb.Hoists(), +h: Nt.Home, +u: Nat, +a: Yes(Fs.Blocks.are_of(bs, h, u))) -> Yes(Fs.Blocks.are_of(Gb.Blocks.hoist.in(bs, t), h, u)):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      K.and.i(Fl.Block.is_at(Gb.Block.hoist(b, t), Fn(h, u)), Fs.Blocks.are_of(Gb.Blocks.hoist.in(rest, t), h, 1n+u),
        Equal.trans(Bool, Fl.Block.is_at(Gb.Block.hoist(b, t), Fn(h, u)), Fl.Block.is_at(b, Fn(h, u)), True{}, hoist.at(b, t, Fn(h, u)), K.and.l(Fl.Block.is_at(b, Fn(h, u)), Fs.Blocks.are_of(rest, h, 1n+u), a)),
        hoist.in(rest, t, h, 1n+u, K.and.r(Fl.Block.is_at(b, Fn(h, u)), Fs.Blocks.are_of(rest, h, 1n+u), a)))

def hoist() -> Hoist.names():
  +h => +u => +bs => +a => hoist.in(bs, Gb.Hoists.of(bs, Gb.Hoists.all(bs, Bt.BitTree.none{}), Bt.BitTree.none{}), h, u, a)

# The function of a frame
# -----------------------

def new.not(+u: Nat, +v: Nat, +h: Nt.Home, +all: Bs(), +f: Nt.Fn, +n: Nat, +c: Fl.Code) -> No(Sl.Walk.is(Sl.Walk.new{u, v}, h, all, Fl.Block{f, Fl.Way.frame{}, n, c})):
  %Equal.sym(Bool, Bool.and(Nt.Fn.is_eq(f, f), False{}), False{}, K.and.f(Nt.Fn.is_eq(f, f))) :
    No(Bool.and(_, Sl.Blocks.has(all, u, Nt.Home.fn(h, u), Fl.Way.frame{}, 4n, Fl.Code.push{Nt.Home.fn(h, v), [Sl.Loc(0n)], Fl.Code.jump{f, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}) &&
      Sl.Blocks.has(all, v, Nt.Home.fn(h, v), Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Fl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}})))
  {==}

def new.fun(b: Bool, +u: Nat, +v: Nat, +f: Nt.Fn, +n: Nat, +c: Fl.Code, h: No(b)) -> {Sl.Fun.walk(Sl.Walk.if(b, Sl.Walk.new{u, v}), Fl.Block{f, Fl.Way.frame{}, n, c}) == Sl.Block.fun(Fl.Block{f, Fl.Way.frame{}, n, c}) : Nt.Fun}:
  match b:
    case False{}:
      {==}
    case True{}:
      K.ft({Sl.Fun.fast(Fl.Block{f, Fl.Way.frame{}, n, c}) == Sl.Block.fun(Fl.Block{f, Fl.Way.frame{}, n, c}) : Nt.Fun}, h)

def Walk.is_new(t: Sl.Walk) -> Bool:
  match t:
    case Sl.Walk.new{_, _}:
      True{}
    case Sl.Walk.none{}:
      False{}
    case Sl.Walk.size{_, _}:
      False{}
    case Sl.Walk.get{_, _}:
      False{}
    case Sl.Walk.set{_, _}:
      False{}

def other.fun(b: Bool, t: Sl.Walk, +f: Nt.Fn, +n: Nat, +c: Fl.Code, h: No(Walk.is_new(t))) -> {Sl.Fun.walk(Sl.Walk.if(b, t), Fl.Block{f, Fl.Way.frame{}, n, c}) == Sl.Block.fun(Fl.Block{f, Fl.Way.frame{}, n, c}) : Nt.Fun}:
  match b t:
    case False{} _:
      {==}
    case True{} Sl.Walk.none{}:
      {==}
    case True{} Sl.Walk.size{_, _}:
      {==}
    case True{} Sl.Walk.get{_, _}:
      {==}
    case True{} Sl.Walk.set{_, _}:
      {==}
    case True{} Sl.Walk.new{_, _}:
      K.ft({Sl.Fun.fast(Fl.Block{f, Fl.Way.frame{}, n, c}) == Sl.Block.fun(Fl.Block{f, Fl.Way.frame{}, n, c}) : Nt.Fun}, h)

def fun.of(t: Sl.Walk, +h: Nt.Home, +all: Bs(), +f: Nt.Fn, +n: Nat, +c: Fl.Code) ->
  {Sl.Fun.walk(Sl.Walk.sure(t, h, all, Fl.Block{f, Fl.Way.frame{}, n, c}), Fl.Block{f, Fl.Way.frame{}, n, c}) == Sl.Block.fun(Fl.Block{f, Fl.Way.frame{}, n, c}) : Nt.Fun}:
  match t:
    case Sl.Walk.new{+u, +v}:
      new.fun(Sl.Walk.is(Sl.Walk.new{u, v}, h, all, Fl.Block{f, Fl.Way.frame{}, n, c}), u, v, f, n, c, new.not(u, v, h, all, f, n, c))
    case Sl.Walk.none{}:
      {==}
    case Sl.Walk.size{+u, +g}:
      other.fun(Sl.Walk.is(Sl.Walk.size{u, g}, h, all, Fl.Block{f, Fl.Way.frame{}, n, c}), Sl.Walk.size{u, g}, f, n, c, {==})
    case Sl.Walk.get{+u, +v}:
      other.fun(Sl.Walk.is(Sl.Walk.get{u, v}, h, all, Fl.Block{f, Fl.Way.frame{}, n, c}), Sl.Walk.get{u, v}, f, n, c, {==})
    case Sl.Walk.set{+u, +v}:
      other.fun(Sl.Walk.is(Sl.Walk.set{u, v}, h, all, Fl.Block{f, Fl.Way.frame{}, n, c}), Sl.Walk.set{u, v}, f, n, c, {==})

def frame.fun() -> Frame.fun():
  +h => +all => +f => +n => +c => fun.of(Sl.Walk.guess(n, Sl.Code.frames(Sl.Walk.depth(), c, Nil{}), all), h, all, f, n, c)
