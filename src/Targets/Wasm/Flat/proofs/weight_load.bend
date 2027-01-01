# flat: the load of some blocks is a sum
# ======================================
#
# The table of names of an object does not change how many bytes its functions take. So the load
# of some blocks is the sum of the loads of each, which evaluate also for unknown names.

import Base
import ../../../../Shared/proofs/kit.bend as Kt
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/impl.bend as Sl
import ../../Emit/impl.bend as Em
import ../../shared/flo.bend as Fo
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../Link/proofs/out.bend as Ou
import ../../Build/proofs/status_code.bend as Sc
import ./plain.bend as Pla
import ./weight_spec.bend as prw
import ../../../../Shared/proofs/u32.bend as U321

def Fun.load(f: Nt.Fun) -> Nat:
  7n+Sc.Fun.size(Em.Fun.put(f))

def Sum(bs: List<&2, Fl.Block>) -> Nat:
  match bs:
    case Nil{}:
      0n
    case Con{b, rest}:
      Nat.add(Fun.load(Sl.Block.fun(b)), Sum(rest))

def with.load(o: Ob.Out, +t: U32, +n: Nat, +z: Nat, +bs: List<&2, Ob.Body>) -> {Pla.Obj.load(Ob.Obj.with(o, t, n, z, bs)) == Nat.add(7n+Ou.size(o), Pla.Bodies.load(bs)) : Nat}:
  match o:
    case Ob.Out{_, _, _, _, _}:
      {==}

def add.load(b: Em.Body, o: Ob.Obj) -> {Pla.Obj.load(Ob.Obj.add(b, o)) == Nat.add(7n+Sc.Fun.size(b), Pla.Obj.load(o)) : Nat}:
  match b o:
    case Em.Body{+t, +ls, +xs} Ob.Obj{+n, +z, +bs, +tb}:
      %Sc.fun.size(Em.Body{t, ls, xs}, tb) : {Pla.Obj.load(Ob.Obj.add(Em.Body{t, ls, xs}, Ob.Obj{n, z, bs, tb})) == Nat.add(7n+_, Pla.Bodies.load(bs)) : Nat}
      with.load(Sc.Fun.out(Em.Body{t, ls, xs}, tb), t, n, z, bs)

def funs.load(bs: List<&2, Fl.Block>, +o: Ob.Obj) -> {Pla.Obj.load(Ob.Obj.funs(Sl.Blocks.each(bs), o)) == Nat.add(Sum(bs), Pla.Obj.load(o)) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +f = Em.Fun.put(Sl.Block.fun(b))
      +x = Fun.load(Sl.Block.fun(b))
      Equal.trans(Nat, Pla.Obj.load(Ob.Obj.funs(Sl.Blocks.each(rest), Ob.Obj.add(f, o))), Nat.add(Sum(rest), Pla.Obj.load(Ob.Obj.add(f, o))), Nat.add(Nat.add(x, Sum(rest)), Pla.Obj.load(o)), funs.load(rest, Ob.Obj.add(f, o)),
        (%Equal.sym(Nat, Pla.Obj.load(Ob.Obj.add(f, o)), Nat.add(x, Pla.Obj.load(o)), add.load(f, o)) : {Nat.add(Sum(rest), _) == Nat.add(Nat.add(x, Sum(rest)), Pla.Obj.load(o)) : Nat}; Sc.swap(x, Sum(rest), Pla.Obj.load(o))))

# FACT: the load is the sum
def load(+bs: List<&2, Fl.Block>) -> {prw.Blocks.load(bs) == Sum(bs) : Nat}:
  Equal.trans(Nat, prw.Blocks.load(bs), Nat.add(Sum(bs), 0n), Sum(bs), funs.load(bs, Ob.Obj.empty()), Kt.add.zero(Sum(bs)))

# The size of a code, quickly
# ---------------------------
#
# The word of nil has a long constant. A size that evaluates counts its bytes again at each
# place, so Quick knows them.

def Room.if(hi.is: Bool, lo.is: Bool, +hi: U32, +lo: U32) -> Nat:
  match hi.is lo.is:
    case True{} True{}:
      6n
    case _ _:
      Sc.Sleb.room(10n, hi, lo)

def Room(+hi: U32, +lo: U32) -> Nat:
  Room.if(U32.is_eq(hi, 256), U32.is_eq(lo, 0), hi, lo)

def nil.room() -> {6n == Sc.Sleb.room(10n, 256, 0) : Nat}:
  {==}

def room.if(a: Bool, b: Bool, +hi: U32, +lo: U32, h: {U32.is_eq(hi, 256) == a : Bool}, g: {U32.is_eq(lo, 0) == b : Bool}) -> {Room.if(a, b, hi, lo) == Sc.Sleb.room(10n, hi, lo) : Nat}:
  match a b:
    case True{} True{}:
      %Equal.sym(U32, hi, 256, U321.u32.eq(hi, 256, h)) : {6n == Sc.Sleb.room(10n, _, lo) : Nat}
      %Equal.sym(U32, lo, 0, U321.u32.eq(lo, 0, g)) : {6n == Sc.Sleb.room(10n, 256, _) : Nat}
      nil.room()
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def room(+hi: U32, +lo: U32) -> {Room(hi, lo) == Sc.Sleb.room(10n, hi, lo) : Nat}:
  room.if(U32.is_eq(hi, 256), U32.is_eq(lo, 0), hi, lo, {==}, {==})

# Sc.Code.size, with Room for the constants
def Quick(xs: List<&2, Em.Instr>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{Em.Instr.get{i}, rest}:
      1n+Nat.add(Lk.Uleb.room(i), Quick(rest))
    case Con{Em.Instr.op{_}, rest}:
      1n+Quick(rest)
    case Con{Em.Instr.i64{hi, lo}, rest}:
      1n+Nat.add(Room(hi, lo), Quick(rest))
    case Con{Em.Instr.load{a}, rest}:
      2n+Nat.add(Lk.Uleb.room(a), Quick(rest))
    case Con{Em.Instr.set{i}, rest}:
      1n+Nat.add(Lk.Uleb.room(i), Quick(rest))
    case Con{Em.Instr.tee{i}, rest}:
      1n+Nat.add(Lk.Uleb.room(i), Quick(rest))
    case Con{Em.Instr.store{a}, rest}:
      2n+Nat.add(Lk.Uleb.room(a), Quick(rest))
    case Con{Em.Instr.if{a, b}, rest}:
      2n+Nat.add(Quick(a), 1n+Nat.add(Quick(b), 1n+Quick(rest)))
    case Con{Em.Instr.ctor{_, _, _}, rest}:
      11n+Quick(rest)
    case Con{Em.Instr.kind{_}, rest}:
      5n+Quick(rest)
    case Con{Em.Instr.reg{_}, rest}:
      2n+Quick(rest)
    case Con{Em.Instr.reg_set{_}, rest}:
      2n+Quick(rest)
    case Con{Em.Instr.ref{hi, _, _, _}, rest}:
      5n+Nat.add(Sc.High.size(hi), Quick(rest))
    case Con{Em.Instr.call{u}, rest}:
      1n+Nat.add(Lk.Uleb.room(u), Quick(rest))
    case Con{Em.Instr.br{u}, rest}:
      1n+Nat.add(Lk.Uleb.room(u), Quick(rest))
    case Con{Em.Instr.jump{f}, rest}:
      1n+Nat.add(Sc.Fn.size(f), Quick(rest))
    case Con{Em.Instr.goto{y}, rest}:
      1n+Nat.add(Lk.Uleb.room(y), 1n+Quick(rest))
    case Con{Em.Instr.mask{m}, rest}:
      1n+Nat.add(Sc.Mask.size(m), Quick(rest))
    case Con{Em.Instr.i32{_}, rest}:
      2n+Quick(rest)
    case Con{Em.Instr.lab{_}, rest}:
      5n+Nat.add(Sc.High.size(Em.Hi(Em.Kind.lab(), Em.Flag.data())), Quick(rest))
    case Con{Em.Instr.when{a}, rest}:
      2n+Nat.add(Quick(a), 1n+Quick(rest))
    case Con{Em.Instr.loop{a}, rest}:
      2n+Nat.add(Quick(a), 1n+Quick(rest))
    case Con{Em.Instr.load8{}, rest}:
      3n+Quick(rest)
    case Con{Em.Instr.store8{}, rest}:
      3n+Quick(rest)
    case Con{Em.Instr.grow{}, rest}:
      2n+Quick(rest)
    case Con{Em.Instr.flat_load{}, rest}:
      4n+Quick(rest)
    case Con{Em.Instr.flat_store{}, rest}:
      4n+Quick(rest)
    case Con{Em.Instr.flo{o, t}, rest}:
      Nat.add(Sc.Flo.size(Fo.Flo.code(o), t), Quick(rest))
    case Con{Em.Instr.flat_grow{}, rest}:
      2n+Quick(rest)

def quick(xs: List<&2, Em.Instr>) -> {Quick(xs) == Sc.Code.size(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{Em.Instr.get{+i}, +rest}:
      %Equal.sym(Nat, Quick(rest), Sc.Code.size(rest), quick(rest)) : {1n+Nat.add(Lk.Uleb.room(i), _) == Sc.Code.size(Con{Em.Instr.get{i}, rest}) : Nat}
      {==}
    case Con{Em.Instr.op{+x0}, +rest}:
      %Equal.sym(Nat, Quick(rest), Sc.Code.size(rest), quick(rest)) : {1n+_ == Sc.Code.size(Con{Em.Instr.op{x0}, rest}) : Nat}
      {==}
    case Con{Em.Instr.i64{+hi, +lo}, +rest}:
      %Equal.sym(Nat, Quick(rest), Sc.Code.size(rest), quick(rest)) : {1n+Nat.add(Room(hi, lo), _) == Sc.Code.size(Con{Em.Instr.i64{hi, lo}, rest}) : Nat}
      %Equal.sym(Nat, Room(hi, lo), Sc.Sleb.room(10n, hi, lo), room(hi, lo)) : {1n+Nat.add(_, Sc.Code.size(rest)) == Sc.Code.size(Con{Em.Instr.i64{hi, lo}, rest}) : Nat}
      {==}
    case Con{Em.Instr.load{+a}, +rest}:
      %Equal.sym(Nat, Quick(rest), Sc.Code.size(rest), quick(rest)) : {2n+Nat.add(Lk.Uleb.room(a), _) == Sc.Code.size(Con{Em.Instr.load{a}, rest}) : Nat}
      {==}
    case Con{Em.Instr.set{+i}, +rest}:
      %Equal.sym(Nat, Quick(rest), Sc.Code.size(rest), quick(rest)) : {1n+Nat.add(Lk.Uleb.room(i), _) == Sc.Code.size(Con{Em.Instr.set{i}, rest}) : Nat}
      {==}
    case Con{Em.Instr.tee{+i}, +rest}:
      %Equal.sym(Nat, Quick(rest), Sc.Code.size(rest), quick(rest)) : {1n+Nat.add(Lk.Uleb.room(i), _) == Sc.Code.size(Con{Em.Instr.tee{i}, rest}) : Nat}
      {==}
    case Con{Em.Instr.store{+a}, +rest}:
      %Equal.sym(Nat, Quick(rest), Sc.Code.size(rest), quick(rest)) : {2n+Nat.add(Lk.Uleb.room(a), _) == Sc.Code.size(Con{Em.Instr.store{a}, rest}) : Nat}
      {==}
    case Con{Em.Instr.if{+a, +b}, +rest}:
      %Equal.sym(Nat, Quick(a), Sc.Code.size(a), quick(a)) : {2n+Nat.add(_, 1n+Nat.add(Quick(b), 1n+Quick(rest))) == Sc.Code.size(Con{Em.Instr.if{a, b}, rest}) : Nat}
      %Equal.sym(Nat, Quick(b), Sc.Code.size(b), quick(b)) : {2n+Nat.add(Sc.Code.size(a), 1n+Nat.add(_, 1n+Quick(rest))) == Sc.Code.size(Con{Em.Instr.if{a, b}, rest}) : Nat}
      %Equal.sym(Nat, Quick(rest), Sc.Code.size(rest), quick(rest)) : {2n+Nat.add(Sc.Code.size(a), 1n+Nat.add(Sc.Code.size(b), 1n+_)) == Sc.Code.size(Con{Em.Instr.if{a, b}, rest}) : Nat}
      {==}
    case Con{Em.Instr.ctor{+x0, +x1, +x2}, +rest}:
      %Equal.sym(Nat, Quick(rest), Sc.Code.size(rest), quick(rest)) : {11n+_ == Sc.Code.size(Con{Em.Instr.ctor{x0, x1, x2}, rest}) : Nat}
      {==}
    case Con{Em.Instr.kind{+x0}, +rest}:
      %Equal.sym(Nat, Quick(rest), Sc.Code.size(rest), quick(rest)) : {5n+_ == Sc.Code.size(Con{Em.Instr.kind{x0}, rest}) : Nat}
      {==}
    case Con{Em.Instr.reg{+x0}, +rest}:
      %Equal.sym(Nat, Quick(rest), Sc.Code.size(rest), quick(rest)) : {2n+_ == Sc.Code.size(Con{Em.Instr.reg{x0}, rest}) : Nat}
      {==}
    case Con{Em.Instr.reg_set{+x0}, +rest}:
      %Equal.sym(Nat, Quick(rest), Sc.Code.size(rest), quick(rest)) : {2n+_ == Sc.Code.size(Con{Em.Instr.reg_set{x0}, rest}) : Nat}
      {==}
    case Con{Em.Instr.ref{+hi, +x1, +x2, +x3}, +rest}:
      %Equal.sym(Nat, Quick(rest), Sc.Code.size(rest), quick(rest)) : {5n+Nat.add(Sc.High.size(hi), _) == Sc.Code.size(Con{Em.Instr.ref{hi, x1, x2, x3}, rest}) : Nat}
      {==}
    case Con{Em.Instr.call{+u}, +rest}:
      %Equal.sym(Nat, Quick(rest), Sc.Code.size(rest), quick(rest)) : {1n+Nat.add(Lk.Uleb.room(u), _) == Sc.Code.size(Con{Em.Instr.call{u}, rest}) : Nat}
      {==}
    case Con{Em.Instr.br{+u}, +rest}:
      %Equal.sym(Nat, Quick(rest), Sc.Code.size(rest), quick(rest)) : {1n+Nat.add(Lk.Uleb.room(u), _) == Sc.Code.size(Con{Em.Instr.br{u}, rest}) : Nat}
      {==}
    case Con{Em.Instr.jump{+f}, +rest}:
      %Equal.sym(Nat, Quick(rest), Sc.Code.size(rest), quick(rest)) : {1n+Nat.add(Sc.Fn.size(f), _) == Sc.Code.size(Con{Em.Instr.jump{f}, rest}) : Nat}
      {==}
    case Con{Em.Instr.goto{+y}, +rest}:
      %Equal.sym(Nat, Quick(rest), Sc.Code.size(rest), quick(rest)) : {1n+Nat.add(Lk.Uleb.room(y), 1n+_) == Sc.Code.size(Con{Em.Instr.goto{y}, rest}) : Nat}
      {==}
    case Con{Em.Instr.mask{+m}, +rest}:
      %Equal.sym(Nat, Quick(rest), Sc.Code.size(rest), quick(rest)) : {1n+Nat.add(Sc.Mask.size(m), _) == Sc.Code.size(Con{Em.Instr.mask{m}, rest}) : Nat}
      {==}
    case Con{Em.Instr.i32{+x0}, +rest}:
      %Equal.sym(Nat, Quick(rest), Sc.Code.size(rest), quick(rest)) : {2n+_ == Sc.Code.size(Con{Em.Instr.i32{x0}, rest}) : Nat}
      {==}
    case Con{Em.Instr.lab{+x0}, +rest}:
      %Equal.sym(Nat, Quick(rest), Sc.Code.size(rest), quick(rest)) : {5n+Nat.add(Sc.High.size(Em.Hi(Em.Kind.lab(), Em.Flag.data())), _) == Sc.Code.size(Con{Em.Instr.lab{x0}, rest}) : Nat}
      {==}
    case Con{Em.Instr.when{+a}, +rest}:
      %Equal.sym(Nat, Quick(a), Sc.Code.size(a), quick(a)) : {2n+Nat.add(_, 1n+Quick(rest)) == Sc.Code.size(Con{Em.Instr.when{a}, rest}) : Nat}
      %Equal.sym(Nat, Quick(rest), Sc.Code.size(rest), quick(rest)) : {2n+Nat.add(Sc.Code.size(a), 1n+_) == Sc.Code.size(Con{Em.Instr.when{a}, rest}) : Nat}
      {==}
    case Con{Em.Instr.loop{+a}, +rest}:
      %Equal.sym(Nat, Quick(a), Sc.Code.size(a), quick(a)) : {2n+Nat.add(_, 1n+Quick(rest)) == Sc.Code.size(Con{Em.Instr.loop{a}, rest}) : Nat}
      %Equal.sym(Nat, Quick(rest), Sc.Code.size(rest), quick(rest)) : {2n+Nat.add(Sc.Code.size(a), 1n+_) == Sc.Code.size(Con{Em.Instr.loop{a}, rest}) : Nat}
      {==}
    case Con{Em.Instr.load8{}, +rest}:
      %Equal.sym(Nat, Quick(rest), Sc.Code.size(rest), quick(rest)) : {3n+_ == Sc.Code.size(Con{Em.Instr.load8{}, rest}) : Nat}
      {==}
    case Con{Em.Instr.store8{}, +rest}:
      %Equal.sym(Nat, Quick(rest), Sc.Code.size(rest), quick(rest)) : {3n+_ == Sc.Code.size(Con{Em.Instr.store8{}, rest}) : Nat}
      {==}
    case Con{Em.Instr.grow{}, +rest}:
      %Equal.sym(Nat, Quick(rest), Sc.Code.size(rest), quick(rest)) : {2n+_ == Sc.Code.size(Con{Em.Instr.grow{}, rest}) : Nat}
      {==}
    case Con{Em.Instr.flat_load{}, +rest}:
      %Equal.sym(Nat, Quick(rest), Sc.Code.size(rest), quick(rest)) : {4n+_ == Sc.Code.size(Con{Em.Instr.flat_load{}, rest}) : Nat}
      {==}
    case Con{Em.Instr.flat_store{}, +rest}:
      %Equal.sym(Nat, Quick(rest), Sc.Code.size(rest), quick(rest)) : {4n+_ == Sc.Code.size(Con{Em.Instr.flat_store{}, rest}) : Nat}
      {==}
    case Con{Em.Instr.flo{+o, +t}, +rest}:
      Equal.cong(Nat, Nat, n => Nat.add(Sc.Flo.size(Fo.Flo.code(o), t), n), Quick(rest), Sc.Code.size(rest), quick(rest))
    case Con{Em.Instr.flat_grow{}, +rest}:
      %Equal.sym(Nat, Quick(rest), Sc.Code.size(rest), quick(rest)) : {2n+_ == Sc.Code.size(Con{Em.Instr.flat_grow{}, rest}) : Nat}
      {==}

def Body.quick(b: Em.Body) -> Nat:
  match b:
    case Em.Body{_, ls, xs}:
      Nat.add(Sc.Locals.size(ls), Nat.add(Quick(xs), 1n))

def body.quick(b: Em.Body) -> {Body.quick(b) == Sc.Fun.size(b) : Nat}:
  match b:
    case Em.Body{_, +ls, +xs}:
      %quick(xs) : {Nat.add(Sc.Locals.size(ls), Nat.add(Quick(xs), 1n)) == Nat.add(Sc.Locals.size(ls), Nat.add(_, 1n)) : Nat}
      {==}

# FACT: a load by the quick size is at most n, so the load is
def by.quick(+f: Nt.Fun, +n: Nat, h: {Nat.is_le(7n+Body.quick(Em.Fun.put(f)), n) == True{} : Bool}) -> {Nat.is_le(Fun.load(f), n) == True{} : Bool}:
  %body.quick(Em.Fun.put(f)) : {Nat.is_le(7n+_, n) == True{} : Bool}
  h

def Sum.quick(bs: List<&2, Fl.Block>) -> Nat:
  match bs:
    case Nil{}:
      0n
    case Con{b, rest}:
      Nat.add(7n+Body.quick(Em.Fun.put(Sl.Block.fun(b))), Sum.quick(rest))

def sum.quick(bs: List<&2, Fl.Block>) -> {Sum.quick(bs) == Sum(bs) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      %body.quick(Em.Fun.put(Sl.Block.fun(b))) : {Nat.add(7n+Body.quick(Em.Fun.put(Sl.Block.fun(b))), Sum.quick(rest)) == Nat.add(7n+_, Sum(rest)) : Nat}
      %sum.quick(rest) : {Nat.add(7n+Body.quick(Em.Fun.put(Sl.Block.fun(b))), Sum.quick(rest)) == Nat.add(7n+Body.quick(Em.Fun.put(Sl.Block.fun(b))), _) : Nat}
      {==}
