# roles: the functions of the codec are valid code
# =================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/head.bend as Nh
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../codec.bend as Cd
import ./valid_spec.bend as S

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def Fun.ins(d: Nt.Fun) -> Nt.Ins:
  match d:
    case Nt.Fun{_, _, c}:
      c

# a function that fs has may go on with itself
def self(+f: Nt.Fn, +n: Nat, +c: Nt.Ins, +fs: List<&2, Nt.Fun>, +d: Nat, h: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, n, c}} : Maybe<&2, Nt.Fun>}) ->
  T(Nt.Fun.is_in(fs, f, n) && Nat.is_le(d, d)):
  %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f), Some{Nt.Fun{f, n, c}}, h) : T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(_, n)) && Nat.is_le(d, d))
  %Equal.sym(Bool, Nat.is_eq(n, n), True{}, K.eq.refl(n)) : T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code.if(_, c)) && Nat.is_le(d, d))
  K.le.refl(d)

# one function before the others
def con(+f: Nt.Fn, +n: Nat, +c: Nt.Ins, +rest: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, small: T(Nat.is_lt(n, Nt.Fun.limit())), hc: T(Nt.Ins.is_valid(c, n, fs, ds, Nt.Fn.depth(f, ds))),
  hr: T(Nt.Fun.all_valid(rest, fs, ds))) -> T(Nt.Fun.all_valid(Con{Nt.Fun{f, n, c}, rest}, fs, ds)):
  +a = Nat.is_lt(n, Nt.Fun.limit())
  +b = Nt.Ins.is_valid(c, n, fs, ds, Nt.Fn.depth(f, ds))
  %Equal.sym(Bool, Nt.Fun.all_valid(Con{Nt.Fun{f, n, c}, rest}, fs, ds), a && b && Nt.Fun.all_valid(rest, fs, ds), Nh.all.con(f, n, c, rest, fs, ds)) : T(_)
  K.and.i(a && b, Nt.Fun.all_valid(rest, fs, ds), K.and.i(a, b, small, hc), hr)

def codec.of(+b: Nat, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, linked: Gc.Funs.in(Cd.Codec.funs(b), fs)) -> T(Nt.Fun.all_valid(Cd.Codec.funs(b), fs, ds)):
  match linked:
    case Tuple{r, Tuple{w, _}}:
      +fr = {Nt.Fn.rt{Cd.Code.field.read(b)} : Nt.Fn}
      +fw = {Nt.Fn.rt{Cd.Code.field.write(b)} : Nt.Fn}
      +cr = Fun.ins(Cd.Fun.field.read(b))
      +cw = Fun.ins(Cd.Fun.field.write(b))
      con(fr, 4n, cr, [Cd.Fun.field.write(b)], fs, ds, {==}, self(fr, 4n, cr, fs, Nt.Fn.depth(fr, ds), r),
        con(fw, 3n, cw, Nil{}, fs, ds, {==}, self(fw, 3n, cw, fs, Nt.Fn.depth(fw, ds), w), {==}))

def S.codec.valid(b, fs, ds, linked):
  codec.of(b, fs, ds, linked)
