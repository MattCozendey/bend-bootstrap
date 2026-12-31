# roles: the first part of a frame is valid code
# ===============================================
#
# The code of a frame function up to its push, with one local more. What it goes on with, the frame function went on with too.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Select/proofs/valid.bend as V
import ../cut.bend as Cu
import ./valid_more.bend as M
import ./valid_need.bend as N

def Funs() -> Data:
  List<&2, Nt.Fun>

def Nats() -> Data:
  List<&2, Nat>

def Code(c: Nt.Ins, n: Nat, +fs: Funs(), +ds: Nats(), +d: Nat) -> Data:
  V.T(Nt.Ins.is_valid(c, n, fs, ds, d))

# One local more
# --------------

def both(+a: Bool, +b: Bool, +c: Bool, +d: Bool, f: V.T(a) -> V.T(b), g: V.T(c) -> V.T(d), +h: V.T(a && c)) -> V.T(b && d):
  K.and.i(b, d, f(K.and.l(a, c, h)), g(K.and.r(a, c, h)))

def loc.shift(i: Nat, +n: Nat, h: V.T(Nat.is_lt(i, n))) -> V.T(Nt.Exp.is_valid(Cu.Exp.shift(Nt.Exp.loc{i}), 1n+n)):
  match i:
    case 0n:
      {==}
    case 1n:
      K.lt.succ(1n, n, h)
    case 2n+_:
      h

def exp.shift(e: Nt.Exp, +n: Nat, +h: V.T(Nt.Exp.is_valid(e, n))) -> V.T(Nt.Exp.is_valid(Cu.Exp.shift(e), 1n+n)):
  match e:
    case Nt.Exp.loc{+i}:
      loc.shift(i, n, h)
    case Nt.Exp.imm{_}:
      h
    case Nt.Exp.reg{_}:
      h
    case Nt.Exp.load{+x, _}:
      exp.shift(x, n, h)
    case Nt.Exp.field{_, +x, _}:
      exp.shift(x, n, h)
    case Nt.Exp.byte{+x, +y}:
      both(Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(Cu.Exp.shift(x), 1n+n), Nt.Exp.is_valid(y, n), Nt.Exp.is_valid(Cu.Exp.shift(y), 1n+n), z => exp.shift(x, n, z), z => exp.shift(y, n, z), h)
    case Nt.Exp.op{+o, +x, +y}:
      +v = Nt.Op.is_valid(o)
      +x1 = Nt.Exp.is_valid(Cu.Exp.shift(x), 1n+n)
      both(v && Nt.Exp.is_valid(x, n), v && x1, Nt.Exp.is_valid(y, n), Nt.Exp.is_valid(Cu.Exp.shift(y), 1n+n), both(v, v, Nt.Exp.is_valid(x, n), x1, z => z, z => exp.shift(x, n, z)), z => exp.shift(y, n, z), h)
    case Nt.Exp.if{+o, +x, +y, +a, +b}:
      +v = Nt.Test.is_valid(o)
      +x0 = Nt.Exp.is_valid(x, n)
      +y0 = Nt.Exp.is_valid(y, n)
      +a0 = Nt.Exp.is_valid(a, n)
      +x1 = Nt.Exp.is_valid(Cu.Exp.shift(x), 1n+n)
      +y1 = Nt.Exp.is_valid(Cu.Exp.shift(y), 1n+n)
      +a1 = Nt.Exp.is_valid(Cu.Exp.shift(a), 1n+n)
      both(v && x0 && y0 && a0, v && x1 && y1 && a1, Nt.Exp.is_valid(b, n), Nt.Exp.is_valid(Cu.Exp.shift(b), 1n+n),
        both(v && x0 && y0, v && x1 && y1, a0, a1, both(v && x0, v && x1, y0, y1, both(v, v, x0, x1, z => z, z => exp.shift(x, n, z)), z => exp.shift(y, n, z)), z => exp.shift(a, n, z)), z => exp.shift(b, n, z), h)

def exps.shift(es: List<&2, Nt.Exp>, +n: Nat, +h: V.T(Nt.Exp.all_valid(es, n))) -> V.T(Nt.Exp.all_valid(Cu.Exps.shift(es), 1n+n)):
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      both(Nt.Exp.is_valid(e, n), Nt.Exp.is_valid(Cu.Exp.shift(e), 1n+n), Nt.Exp.all_valid(rest, n), Nt.Exp.all_valid(Cu.Exps.shift(rest), 1n+n), z => exp.shift(e, n, z), z => exps.shift(rest, n, z), h)

def len.shift(es: List<&2, Nt.Exp>) -> {List.length(&2, Nt.Exp, es) == List.length(&2, Nt.Exp, Cu.Exps.shift(es)) : Nat}:
  match es:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Nt.Exp, rest), List.length(&2, Nt.Exp, Cu.Exps.shift(rest)), len.shift(rest))

def call.shift(+u: Nat, +es: List<&2, Nt.Exp>, +fs: Funs(), +ds: Nats(), +d0: Nat, h: V.T(Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d0))) -> V.T(Nt.Call.is_valid(u, List.length(&2, Nt.Exp, Cu.Exps.shift(es)), fs, ds, d0)):
  %len.shift(es) : V.T(Nt.Call.is_valid(u, _, fs, ds, d0))
  h

# what comes before the code d of an instruction, with one local more
def ins.shift(c: Nt.Ins, +n: Nat, +fs: Funs(), +ds: Nats(), +d0: Nat, +h: Code(c, n, fs, ds, d0)) -> Code(Cu.Ins.shift(c), 1n+n, fs, ds, d0):
  match c:
    case Nt.Ins.let{+x, +d}:
      both(Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(Cu.Exp.shift(x), 1n+n), Nt.Ins.is_valid(d, 1n+n, fs, ds, d0), Nt.Ins.is_valid(Cu.Ins.shift(d), 1n+1n+n, fs, ds, d0),
        z => exp.shift(x, n, z), z => ins.shift(d, 1n+n, fs, ds, d0, z), h)
    case Nt.Ins.cell{+t, +es, +d}:
      both(Nt.Exp.all_valid(es, n), Nt.Exp.all_valid(Cu.Exps.shift(es), 1n+n), Nt.Ins.is_valid(d, 1n+n, fs, ds, d0), Nt.Ins.is_valid(Cu.Ins.shift(d), 1n+1n+n, fs, ds, d0),
        z => exps.shift(es, n, z), z => ins.shift(d, 1n+n, fs, ds, d0, z), h)
    case Nt.Ins.store{+a, +i, +x, +d}:
      both(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(Cu.Exp.shift(a), 1n+n) && Nt.Exp.is_valid(Cu.Exp.shift(x), 1n+n), Nt.Ins.is_valid(d, n, fs, ds, d0), Nt.Ins.is_valid(Cu.Ins.shift(d), 1n+n, fs, ds, d0),
        both(Nt.Exp.is_valid(a, n), Nt.Exp.is_valid(Cu.Exp.shift(a), 1n+n), Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(Cu.Exp.shift(x), 1n+n), z => exp.shift(a, n, z), z => exp.shift(x, n, z)), z => ins.shift(d, n, fs, ds, d0, z), h)
    case Nt.Ins.set{+i, +x, +d}:
      both(Nat.is_lt(i, 8n) && Nt.Exp.is_valid(x, n), Nat.is_lt(i, 8n) && Nt.Exp.is_valid(Cu.Exp.shift(x), 1n+n), Nt.Ins.is_valid(d, n, fs, ds, d0), Nt.Ins.is_valid(Cu.Ins.shift(d), 1n+n, fs, ds, d0),
        both(Nat.is_lt(i, 8n), Nat.is_lt(i, 8n), Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(Cu.Exp.shift(x), 1n+n), z => z, z => exp.shift(x, n, z)), z => ins.shift(d, n, fs, ds, d0, z), h)
    case Nt.Ins.put{+a, +y, +x, +d}:
      both(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(Cu.Exp.shift(a), 1n+n) && Nt.Exp.is_valid(Cu.Exp.shift(y), 1n+n) && Nt.Exp.is_valid(Cu.Exp.shift(x), 1n+n), Nt.Ins.is_valid(d, n, fs, ds, d0), Nt.Ins.is_valid(Cu.Ins.shift(d), 1n+n, fs, ds, d0),
        both(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(y, n), Nt.Exp.is_valid(Cu.Exp.shift(a), 1n+n) && Nt.Exp.is_valid(Cu.Exp.shift(y), 1n+n), Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(Cu.Exp.shift(x), 1n+n), both(Nt.Exp.is_valid(a, n), Nt.Exp.is_valid(Cu.Exp.shift(a), 1n+n), Nt.Exp.is_valid(y, n), Nt.Exp.is_valid(Cu.Exp.shift(y), 1n+n), z => exp.shift(a, n, z), z => exp.shift(y, n, z)), z => exp.shift(x, n, z)), z => ins.shift(d, n, fs, ds, d0, z), h)
    case Nt.Ins.grow{+x, +d}:
      both(Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(Cu.Exp.shift(x), 1n+n), Nt.Ins.is_valid(d, 1n+n, fs, ds, d0), Nt.Ins.is_valid(Cu.Ins.shift(d), 1n+1n+n, fs, ds, d0),
        z => exp.shift(x, n, z), z => ins.shift(d, 1n+n, fs, ds, d0, z), h)
    case Nt.Ins.flat_get{+x, +d}:
      both(Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(Cu.Exp.shift(x), 1n+n), Nt.Ins.is_valid(d, 1n+n, fs, ds, d0), Nt.Ins.is_valid(Cu.Ins.shift(d), 1n+1n+n, fs, ds, d0),
        z => exp.shift(x, n, z), z => ins.shift(d, 1n+n, fs, ds, d0, z), h)
    case Nt.Ins.flat_set{+a, +x, +d}:
      both(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(Cu.Exp.shift(a), 1n+n) && Nt.Exp.is_valid(Cu.Exp.shift(x), 1n+n), Nt.Ins.is_valid(d, n, fs, ds, d0), Nt.Ins.is_valid(Cu.Ins.shift(d), 1n+n, fs, ds, d0),
        both(Nt.Exp.is_valid(a, n), Nt.Exp.is_valid(Cu.Exp.shift(a), 1n+n), Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(Cu.Exp.shift(x), 1n+n), z => exp.shift(a, n, z), z => exp.shift(x, n, z)), z => ins.shift(d, n, fs, ds, d0, z), h)
    case Nt.Ins.flat_grow{+x, +d}:
      both(Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(Cu.Exp.shift(x), 1n+n), Nt.Ins.is_valid(d, 1n+n, fs, ds, d0), Nt.Ins.is_valid(Cu.Ins.shift(d), 1n+1n+n, fs, ds, d0),
        z => exp.shift(x, n, z), z => ins.shift(d, 1n+n, fs, ds, d0, z), h)
    case Nt.Ins.call{+u, +es, +d}:
      both(Nt.Exp.all_valid(es, n) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d0), Nt.Exp.all_valid(Cu.Exps.shift(es), 1n+n) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, Cu.Exps.shift(es)), fs, ds, d0), Nt.Ins.is_valid(d, 1n+n, fs, ds, d0), Nt.Ins.is_valid(Cu.Ins.shift(d), 1n+1n+n, fs, ds, d0),
        both(Nt.Exp.all_valid(es, n), Nt.Exp.all_valid(Cu.Exps.shift(es), 1n+n), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d0), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, Cu.Exps.shift(es)), fs, ds, d0), z => exps.shift(es, n, z), z => call.shift(u, es, fs, ds, d0, z)), z => ins.shift(d, 1n+n, fs, ds, d0, z), h)
    case Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d}:
      both(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n) && Nt.Exp.all_valid(es, n) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d0), Nt.Test.is_valid(o) && Nt.Exp.is_valid(Cu.Exp.shift(x), 1n+n) && Nt.Exp.is_valid(Cu.Exp.shift(y), 1n+n) && Nt.Exp.is_valid(Cu.Exp.shift(a), 1n+n) && Nt.Exp.all_valid(Cu.Exps.shift(es), 1n+n) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, Cu.Exps.shift(es)), fs, ds, d0), Nt.Ins.is_valid(d, 1n+n, fs, ds, d0), Nt.Ins.is_valid(Cu.Ins.shift(d), 1n+1n+n, fs, ds, d0),
        both(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n) && Nt.Exp.all_valid(es, n), Nt.Test.is_valid(o) && Nt.Exp.is_valid(Cu.Exp.shift(x), 1n+n) && Nt.Exp.is_valid(Cu.Exp.shift(y), 1n+n) && Nt.Exp.is_valid(Cu.Exp.shift(a), 1n+n) && Nt.Exp.all_valid(Cu.Exps.shift(es), 1n+n), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d0), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, Cu.Exps.shift(es)), fs, ds, d0), both(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n), Nt.Test.is_valid(o) && Nt.Exp.is_valid(Cu.Exp.shift(x), 1n+n) && Nt.Exp.is_valid(Cu.Exp.shift(y), 1n+n) && Nt.Exp.is_valid(Cu.Exp.shift(a), 1n+n), Nt.Exp.all_valid(es, n), Nt.Exp.all_valid(Cu.Exps.shift(es), 1n+n), both(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n), Nt.Test.is_valid(o) && Nt.Exp.is_valid(Cu.Exp.shift(x), 1n+n) && Nt.Exp.is_valid(Cu.Exp.shift(y), 1n+n), Nt.Exp.is_valid(a, n), Nt.Exp.is_valid(Cu.Exp.shift(a), 1n+n), both(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n), Nt.Test.is_valid(o) && Nt.Exp.is_valid(Cu.Exp.shift(x), 1n+n), Nt.Exp.is_valid(y, n), Nt.Exp.is_valid(Cu.Exp.shift(y), 1n+n), both(Nt.Test.is_valid(o), Nt.Test.is_valid(o), Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(Cu.Exp.shift(x), 1n+n), z => z, z => exp.shift(x, n, z)), z => exp.shift(y, n, z)), z => exp.shift(a, n, z)), z => exps.shift(es, n, z)), z => call.shift(u, es, fs, ds, d0, z)), z => ins.shift(d, 1n+n, fs, ds, d0, z), h)
    case Nt.Ins.if{+o, +x, +y, +a, +b}:
      both(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Ins.is_valid(a, n, fs, ds, d0), Nt.Test.is_valid(o) && Nt.Exp.is_valid(Cu.Exp.shift(x), 1n+n) && Nt.Exp.is_valid(Cu.Exp.shift(y), 1n+n) && Nt.Ins.is_valid(Cu.Ins.shift(a), 1n+n, fs, ds, d0), Nt.Ins.is_valid(b, n, fs, ds, d0), Nt.Ins.is_valid(Cu.Ins.shift(b), 1n+n, fs, ds, d0),
        both(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n), Nt.Test.is_valid(o) && Nt.Exp.is_valid(Cu.Exp.shift(x), 1n+n) && Nt.Exp.is_valid(Cu.Exp.shift(y), 1n+n), Nt.Ins.is_valid(a, n, fs, ds, d0), Nt.Ins.is_valid(Cu.Ins.shift(a), 1n+n, fs, ds, d0), both(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n), Nt.Test.is_valid(o) && Nt.Exp.is_valid(Cu.Exp.shift(x), 1n+n), Nt.Exp.is_valid(y, n), Nt.Exp.is_valid(Cu.Exp.shift(y), 1n+n), both(Nt.Test.is_valid(o), Nt.Test.is_valid(o), Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(Cu.Exp.shift(x), 1n+n), z => z, z => exp.shift(x, n, z)), z => exp.shift(y, n, z)), z => ins.shift(a, n, fs, ds, d0, z)), z => ins.shift(b, n, fs, ds, d0, z), h)
    case Nt.Ins.jump{+f, +es}:
      %len.shift(es) : V.T(Nt.Exp.all_valid(Cu.Exps.shift(es), 1n+n) && Nt.Fun.is_in(fs, f, _) && Nat.is_le(Nt.Fn.depth(f, ds), d0))
      +p = Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es))
      +l = Nat.is_le(Nt.Fn.depth(f, ds), d0)
      both(Nt.Exp.all_valid(es, n) && p, Nt.Exp.all_valid(Cu.Exps.shift(es), 1n+n) && p, l, l, both(Nt.Exp.all_valid(es, n), Nt.Exp.all_valid(Cu.Exps.shift(es), 1n+n), p, p, z => exps.shift(es, n, z), z => z), z => z, h)
    case Nt.Ins.goto{+x, +es}:
      %len.shift(es) : V.T(Nt.Exp.is_valid(Cu.Exp.shift(x), 1n+n) && Nt.Exp.all_valid(Cu.Exps.shift(es), 1n+n) && Nt.Fun.any_takes(fs, _) && Nat.is_le(Nt.Call.limit(), d0))
      +p = Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es))
      +l = Nat.is_le(Nt.Call.limit(), d0)
      +x0 = Nt.Exp.is_valid(x, n)
      +x1 = Nt.Exp.is_valid(Cu.Exp.shift(x), 1n+n)
      +e0 = Nt.Exp.all_valid(es, n)
      +e1 = Nt.Exp.all_valid(Cu.Exps.shift(es), 1n+n)
      both(x0 && e0 && p, x1 && e1 && p, l, l, both(x0 && e0, x1 && e1, p, p, both(x0, x1, e0, e1, z => exp.shift(x, n, z), z => exps.shift(es, n, z)), z => z), z => z, h)
    case Nt.Ins.ret{+x}:
      exp.shift(x, n, h)
    case Nt.Ins.trap{}:
      {==}

# The first part
# --------------

# r is valid when it is there
def Good(r: Maybe<&2, Nt.Ins>, +n: Nat, +fs: Funs(), +ds: Nats()) -> Data:
  match r:
    case None{}:
      Unit
    case Some{c}:
      Code(c, n, fs, ds, 14n)

def good.map(r: Maybe<&2, Nt.Ins>, +n: Nat, +m: Nat, +fs: Funs(), +ds: Nats(), f: Nt.Ins -> Nt.Ins, g: @+c: Nt.Ins -> Code(c, n, fs, ds, 14n) -> Code(f(c), m, fs, ds, 14n), h: Good(r, n, fs, ds)) -> Good(Cu.Ins.map(r, f), m, fs, ds):
  match r:
    case None{}:
      Unit{}
    case Some{+c}:
      g(c, h)

def good.both(a: Maybe<&2, Nt.Ins>, b: Maybe<&2, Nt.Ins>, +n: Nat, +fs: Funs(), +ds: Nats(), f: Nt.Ins -> Nt.Ins -> Nt.Ins, g: @+c: Nt.Ins -> @+d: Nt.Ins -> Code(c, n, fs, ds, 14n) -> Code(d, n, fs, ds, 14n) -> Code(f(c, d), n, fs, ds, 14n),
  ha: Good(a, n, fs, ds), hb: Good(b, n, fs, ds)) -> Good(Cu.Maybe.both(a, b, f), n, fs, ds):
  match a b:
    case Some{+c} Some{+d}:
      g(c, d, ha, hb)
    case None{} None{}:
      Unit{}
    case None{} Some{_}:
      Unit{}
    case Some{_} None{}:
      Unit{}

# the push gives the word to the frame, or goes on with it
def push.ok(ok: Bool, e: Cu.End, +k: Nat, +es: List<&2, Nt.Exp>, +c: Nt.Ins, +fs: Funs(), +ds: Nats(), two: V.T(Nt.Fun.any_takes(fs, 2n)), +he: V.T(Nt.Exp.all_valid(es, 3n+k)), hc: Code(c, 4n+k, fs, ds, 14n)) ->
  Good(Cu.Cut.push(ok, e, 3n+k, es, c), 3n+k, fs, ds):
  match ok e:
    case True{} Cu.End.value{}:
      +t = Nt.Fun.any_takes(fs, 2n)
      +l = Nat.is_lt(3n+k, 4n+k)
      +hl = {K.lt.next(3n+k) : V.T(l)}
      K.and.i(Nt.Exp.all_valid(es, 3n+k), l && (True{} && (l && True{})) && t && True{}, he,
        K.and.i(l && (True{} && (l && True{})) && t, True{}, K.and.i(l && (True{} && (l && True{})), t, K.and.i(l, l && True{}, hl, K.and.i(l, True{}, hl, {==})), two), {==}))
    case True{} Cu.End.frame{}:
      hc
    case False{} Cu.End.value{}:
      Unit{}
    case False{} Cu.End.frame{}:
      Unit{}

def cell.ok(f: Maybe<&2, Nt.Fn>, +g: Nt.Fn, e: Cu.End, +k: Nat, +es: List<&2, Nt.Exp>, +c: Nt.Ins, +fs: Funs(), +ds: Nats(), more: Unit -> Maybe<&2, Nt.Ins>, two: V.T(Nt.Fun.any_takes(fs, 2n)), +he: V.T(Nt.Exp.all_valid(es, 3n+k)), hc: Code(c, 4n+k, fs, ds, 14n),
  hm: Good(more(Unit{}), 3n+k, fs, ds)) -> Good(Cu.Cut.cell(f, g, e, 3n+k, es, c, more), 3n+k, fs, ds):
  match f:
    case Some{+h}:
      push.ok(Nt.Fn.is_eq(h, g), e, k, es, c, fs, ds, two, he, hc)
    case None{}:
      hm

# n is 2 + k: the value and the frame are there
def cut.ok(c: Nt.Ins, +g: Nt.Fn, +e: Cu.End, +k: Nat, +fs: Funs(), +ds: Nats(), +two: V.T(Nt.Fun.any_takes(fs, 2n)), +h: Code(c, 2n+k, fs, ds, 14n)) -> Good(Cu.Cut.ins(c, g, e, 3n+k), 3n+k, fs, ds):
  match c:
    case Nt.Ins.let{+x, +d}:
      good.map(Cu.Cut.ins(d, g, e, 4n+k), 4n+k, 3n+k, fs, ds, r => Nt.Ins.let{Cu.Exp.shift(x), r},
        +c2 => z => K.and.i(Nt.Exp.is_valid(Cu.Exp.shift(x), 3n+k), Nt.Ins.is_valid(c2, 4n+k, fs, ds, 14n), exp.shift(x, 2n+k, K.and.l(Nt.Exp.is_valid(x, 2n+k), Nt.Ins.is_valid(d, 3n+k, fs, ds, 14n), h)), z), cut.ok(d, g, e, 1n+k, fs, ds, two, K.and.r(Nt.Exp.is_valid(x, 2n+k), Nt.Ins.is_valid(d, 3n+k, fs, ds, 14n), h)))
    case Nt.Ins.cell{+t, +es, +d}:
      cell.ok(Cu.Frame.fn(t, es), g, e, k, Cu.Exps.shift(es), Cu.Ins.shift(d), fs, ds, u => Cu.Ins.map(Cu.Cut.ins(d, g, e, 4n+k), r => Nt.Ins.cell{t, Cu.Exps.shift(es), r}), two, exps.shift(es, 2n+k, K.and.l(Nt.Exp.all_valid(es, 2n+k), Nt.Ins.is_valid(d, 3n+k, fs, ds, 14n), h)), ins.shift(d, 3n+k, fs, ds, 14n, K.and.r(Nt.Exp.all_valid(es, 2n+k), Nt.Ins.is_valid(d, 3n+k, fs, ds, 14n), h)),
        good.map(Cu.Cut.ins(d, g, e, 4n+k), 4n+k, 3n+k, fs, ds, r => Nt.Ins.cell{t, Cu.Exps.shift(es), r},
        +c2 => z => K.and.i(Nt.Exp.all_valid(Cu.Exps.shift(es), 3n+k), Nt.Ins.is_valid(c2, 4n+k, fs, ds, 14n), exps.shift(es, 2n+k, K.and.l(Nt.Exp.all_valid(es, 2n+k), Nt.Ins.is_valid(d, 3n+k, fs, ds, 14n), h)), z), cut.ok(d, g, e, 1n+k, fs, ds, two, K.and.r(Nt.Exp.all_valid(es, 2n+k), Nt.Ins.is_valid(d, 3n+k, fs, ds, 14n), h))))
    case Nt.Ins.store{+a, +i, +x, +d}:
      good.map(Cu.Cut.ins(d, g, e, 3n+k), 3n+k, 3n+k, fs, ds, r => Nt.Ins.store{Cu.Exp.shift(a), i, Cu.Exp.shift(x), r},
        +c2 => z => K.and.i(Nt.Exp.is_valid(Cu.Exp.shift(a), 3n+k) && Nt.Exp.is_valid(Cu.Exp.shift(x), 3n+k), Nt.Ins.is_valid(c2, 3n+k, fs, ds, 14n), both(Nt.Exp.is_valid(a, 2n+k), Nt.Exp.is_valid(Cu.Exp.shift(a), 3n+k), Nt.Exp.is_valid(x, 2n+k), Nt.Exp.is_valid(Cu.Exp.shift(x), 3n+k), z => exp.shift(a, 2n+k, z), z => exp.shift(x, 2n+k, z), K.and.l(Nt.Exp.is_valid(a, 2n+k) && Nt.Exp.is_valid(x, 2n+k), Nt.Ins.is_valid(d, 2n+k, fs, ds, 14n), h)), z), cut.ok(d, g, e, k, fs, ds, two, K.and.r(Nt.Exp.is_valid(a, 2n+k) && Nt.Exp.is_valid(x, 2n+k), Nt.Ins.is_valid(d, 2n+k, fs, ds, 14n), h)))
    case Nt.Ins.set{+i, +x, +d}:
      good.map(Cu.Cut.ins(d, g, e, 3n+k), 3n+k, 3n+k, fs, ds, r => Nt.Ins.set{i, Cu.Exp.shift(x), r},
        +c2 => z => K.and.i(Nat.is_lt(i, 8n) && Nt.Exp.is_valid(Cu.Exp.shift(x), 3n+k), Nt.Ins.is_valid(c2, 3n+k, fs, ds, 14n), both(Nat.is_lt(i, 8n), Nat.is_lt(i, 8n), Nt.Exp.is_valid(x, 2n+k), Nt.Exp.is_valid(Cu.Exp.shift(x), 3n+k), z => z, z => exp.shift(x, 2n+k, z), K.and.l(Nat.is_lt(i, 8n) && Nt.Exp.is_valid(x, 2n+k), Nt.Ins.is_valid(d, 2n+k, fs, ds, 14n), h)), z), cut.ok(d, g, e, k, fs, ds, two, K.and.r(Nat.is_lt(i, 8n) && Nt.Exp.is_valid(x, 2n+k), Nt.Ins.is_valid(d, 2n+k, fs, ds, 14n), h)))
    case Nt.Ins.put{_, _, _, _}:
      Unit{}
    case Nt.Ins.grow{_, _}:
      Unit{}
    case Nt.Ins.flat_get{_, _}:
      Unit{}
    case Nt.Ins.flat_set{_, _, _}:
      Unit{}
    case Nt.Ins.flat_grow{_, _}:
      Unit{}
    case Nt.Ins.call{+u, +es, +d}:
      good.map(Cu.Cut.ins(d, g, e, 4n+k), 4n+k, 3n+k, fs, ds, r => Nt.Ins.call{u, Cu.Exps.shift(es), r},
        +c2 => z => K.and.i(Nt.Exp.all_valid(Cu.Exps.shift(es), 3n+k) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, Cu.Exps.shift(es)), fs, ds, 14n), Nt.Ins.is_valid(c2, 4n+k, fs, ds, 14n), both(Nt.Exp.all_valid(es, 2n+k), Nt.Exp.all_valid(Cu.Exps.shift(es), 3n+k), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, 14n), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, Cu.Exps.shift(es)), fs, ds, 14n), z => exps.shift(es, 2n+k, z), z => call.shift(u, es, fs, ds, 14n, z), K.and.l(Nt.Exp.all_valid(es, 2n+k) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, 14n), Nt.Ins.is_valid(d, 3n+k, fs, ds, 14n), h)), z), cut.ok(d, g, e, 1n+k, fs, ds, two, K.and.r(Nt.Exp.all_valid(es, 2n+k) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, 14n), Nt.Ins.is_valid(d, 3n+k, fs, ds, 14n), h)))
    case Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d}:
      good.map(Cu.Cut.ins(d, g, e, 4n+k), 4n+k, 3n+k, fs, ds, r => Nt.Ins.fix{o, Cu.Exp.shift(x), Cu.Exp.shift(y), Cu.Exp.shift(a), u, Cu.Exps.shift(es), r},
        +c2 => z => K.and.i(Nt.Test.is_valid(o) && Nt.Exp.is_valid(Cu.Exp.shift(x), 3n+k) && Nt.Exp.is_valid(Cu.Exp.shift(y), 3n+k) && Nt.Exp.is_valid(Cu.Exp.shift(a), 3n+k) && Nt.Exp.all_valid(Cu.Exps.shift(es), 3n+k) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, Cu.Exps.shift(es)), fs, ds, 14n), Nt.Ins.is_valid(c2, 4n+k, fs, ds, 14n), both(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, 2n+k) && Nt.Exp.is_valid(y, 2n+k) && Nt.Exp.is_valid(a, 2n+k) && Nt.Exp.all_valid(es, 2n+k), Nt.Test.is_valid(o) && Nt.Exp.is_valid(Cu.Exp.shift(x), 3n+k) && Nt.Exp.is_valid(Cu.Exp.shift(y), 3n+k) && Nt.Exp.is_valid(Cu.Exp.shift(a), 3n+k) && Nt.Exp.all_valid(Cu.Exps.shift(es), 3n+k), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, 14n), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, Cu.Exps.shift(es)), fs, ds, 14n), both(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, 2n+k) && Nt.Exp.is_valid(y, 2n+k) && Nt.Exp.is_valid(a, 2n+k), Nt.Test.is_valid(o) && Nt.Exp.is_valid(Cu.Exp.shift(x), 3n+k) && Nt.Exp.is_valid(Cu.Exp.shift(y), 3n+k) && Nt.Exp.is_valid(Cu.Exp.shift(a), 3n+k), Nt.Exp.all_valid(es, 2n+k), Nt.Exp.all_valid(Cu.Exps.shift(es), 3n+k), both(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, 2n+k) && Nt.Exp.is_valid(y, 2n+k), Nt.Test.is_valid(o) && Nt.Exp.is_valid(Cu.Exp.shift(x), 3n+k) && Nt.Exp.is_valid(Cu.Exp.shift(y), 3n+k), Nt.Exp.is_valid(a, 2n+k), Nt.Exp.is_valid(Cu.Exp.shift(a), 3n+k), both(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, 2n+k), Nt.Test.is_valid(o) && Nt.Exp.is_valid(Cu.Exp.shift(x), 3n+k), Nt.Exp.is_valid(y, 2n+k), Nt.Exp.is_valid(Cu.Exp.shift(y), 3n+k), both(Nt.Test.is_valid(o), Nt.Test.is_valid(o), Nt.Exp.is_valid(x, 2n+k), Nt.Exp.is_valid(Cu.Exp.shift(x), 3n+k), z => z, z => exp.shift(x, 2n+k, z)), z => exp.shift(y, 2n+k, z)), z => exp.shift(a, 2n+k, z)), z => exps.shift(es, 2n+k, z)), z => call.shift(u, es, fs, ds, 14n, z), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, 2n+k) && Nt.Exp.is_valid(y, 2n+k) && Nt.Exp.is_valid(a, 2n+k) && Nt.Exp.all_valid(es, 2n+k) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, 14n), Nt.Ins.is_valid(d, 3n+k, fs, ds, 14n), h)), z), cut.ok(d, g, e, 1n+k, fs, ds, two, K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, 2n+k) && Nt.Exp.is_valid(y, 2n+k) && Nt.Exp.is_valid(a, 2n+k) && Nt.Exp.all_valid(es, 2n+k) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, 14n), Nt.Ins.is_valid(d, 3n+k, fs, ds, 14n), h)))
    case Nt.Ins.if{+o, +x, +y, +a, +b}:
      good.both(Cu.Cut.ins(a, g, e, 3n+k), Cu.Cut.ins(b, g, e, 3n+k), 3n+k, fs, ds, p => q => Nt.Ins.if{o, Cu.Exp.shift(x), Cu.Exp.shift(y), p, q},
        +p => +q => zp => zq => K.and.i(Nt.Test.is_valid(o) && Nt.Exp.is_valid(Cu.Exp.shift(x), 3n+k) && Nt.Exp.is_valid(Cu.Exp.shift(y), 3n+k) && Nt.Ins.is_valid(p, 3n+k, fs, ds, 14n), Nt.Ins.is_valid(q, 3n+k, fs, ds, 14n), K.and.i(Nt.Test.is_valid(o) && Nt.Exp.is_valid(Cu.Exp.shift(x), 3n+k) && Nt.Exp.is_valid(Cu.Exp.shift(y), 3n+k), Nt.Ins.is_valid(p, 3n+k, fs, ds, 14n), both(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, 2n+k), Nt.Test.is_valid(o) && Nt.Exp.is_valid(Cu.Exp.shift(x), 3n+k), Nt.Exp.is_valid(y, 2n+k), Nt.Exp.is_valid(Cu.Exp.shift(y), 3n+k), both(Nt.Test.is_valid(o), Nt.Test.is_valid(o), Nt.Exp.is_valid(x, 2n+k), Nt.Exp.is_valid(Cu.Exp.shift(x), 3n+k), z => z, z => exp.shift(x, 2n+k, z)), z => exp.shift(y, 2n+k, z), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, 2n+k) && Nt.Exp.is_valid(y, 2n+k), Nt.Ins.is_valid(a, 2n+k, fs, ds, 14n), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, 2n+k) && Nt.Exp.is_valid(y, 2n+k) && Nt.Ins.is_valid(a, 2n+k, fs, ds, 14n), Nt.Ins.is_valid(b, 2n+k, fs, ds, 14n), h))), zp), zq),
        cut.ok(a, g, e, k, fs, ds, two, K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, 2n+k) && Nt.Exp.is_valid(y, 2n+k), Nt.Ins.is_valid(a, 2n+k, fs, ds, 14n), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, 2n+k) && Nt.Exp.is_valid(y, 2n+k) && Nt.Ins.is_valid(a, 2n+k, fs, ds, 14n), Nt.Ins.is_valid(b, 2n+k, fs, ds, 14n), h))), cut.ok(b, g, e, k, fs, ds, two, K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, 2n+k) && Nt.Exp.is_valid(y, 2n+k) && Nt.Ins.is_valid(a, 2n+k, fs, ds, 14n), Nt.Ins.is_valid(b, 2n+k, fs, ds, 14n), h)))
    case Nt.Ins.ret{+x}:
      exp.shift(x, 2n+k, h)
    case Nt.Ins.trap{}:
      {==}
    case Nt.Ins.jump{_, _}:
      Unit{}
    case Nt.Ins.goto{_, _}:
      Unit{}

# The test for room
# -----------------

# the number is one that a code may have, and the code after the test is valid
def Fine(b: Cu.Body, +fs: Funs(), +ds: Nats()) -> Data:
  match b:
    case Cu.Body{+m, c}:
      K.P2(V.T(Nt.Wd.is_const(Nt.Wd.num{m})), Code(c, 2n, fs, ds, 14n))

def body.wd(w: Nt.Wd, +x: Nt.Exp, +a: Nt.Ins, +d: Nt.Ins, +fs: Funs(), +ds: Nats(), +h: Code(Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.reg{1n}, Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.imm{w}}, a, d}, 2n, fs, ds, 14n)) -> Fine(Cu.Body.of(Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.reg{1n}, Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.imm{w}}, a, d}), fs, ds):
  match w:
    case Nt.Wd.ptr{_, _, _, _}:
      ({==}, h)
    case Nt.Wd.ctor{_}:
      ({==}, h)
    case Nt.Wd.odd{_}:
      ({==}, h)
    case Nt.Wd.lab{_}:
      ({==}, h)
    case Nt.Wd.rfl{}:
      ({==}, h)
    case Nt.Wd.opq{}:
      ({==}, h)
    case Nt.Wd.nil{}:
      ({==}, h)
    case Nt.Wd.nat{_}:
      ({==}, h)
    case Nt.Wd.word{_, _}:
      ({==}, h)
    case Nt.Wd.u32{_}:
      ({==}, h)
    case Nt.Wd.fun{_}:
      ({==}, h)
    case Nt.Wd.exp{_}:
      ({==}, h)
    case Nt.Wd.none{}:
      ({==}, h)
    case Nt.Wd.hdr{_, _}:
      ({==}, h)
    case Nt.Wd.fwd{_}:
      ({==}, h)
    case Nt.Wd.adr{_}:
      ({==}, h)
    case Nt.Wd.num{+m}:
      +e = Nt.Exp.is_valid(x, 2n)
      +c = Nt.Wd.is_const(Nt.Wd.num{m})
      +p = Nt.Ins.is_valid(a, 2n, fs, ds, 14n)
      +q = Nt.Ins.is_valid(d, 2n, fs, ds, 14n)
      (K.and.r(e, c, K.and.l(e && c, p, K.and.l(e && c && p, q, h))), K.and.r(e && c && p, q, h))
    case Nt.Wd.arr{_, _, _, _}:
      ({==}, h)
    case Nt.Wd.flat{_, _}:
      ({==}, h)
    case Nt.Wd.slot{_, _}:
      ({==}, h)
    case Nt.Wd.raw{_}:
      ({==}, h)

def body.to(y: Nt.Exp, +x: Nt.Exp, +a: Nt.Ins, +d: Nt.Ins, +fs: Funs(), +ds: Nats(), +h: Code(Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.reg{1n}, Nt.Exp.op{Nt.Op.plus{}, x, y}, a, d}, 2n, fs, ds, 14n)) -> Fine(Cu.Body.of(Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.reg{1n}, Nt.Exp.op{Nt.Op.plus{}, x, y}, a, d}), fs, ds):
  match y:
    case Nt.Exp.loc{_}:
      ({==}, h)
    case Nt.Exp.imm{+w}:
      body.wd(w, x, a, d, fs, ds, h)
    case Nt.Exp.reg{_}:
      ({==}, h)
    case Nt.Exp.load{_, _}:
      ({==}, h)
    case Nt.Exp.field{_, _, _}:
      ({==}, h)
    case Nt.Exp.byte{_, _}:
      ({==}, h)
    case Nt.Exp.op{_, _, _}:
      ({==}, h)
    case Nt.Exp.if{_, _, _, _, _}:
      ({==}, h)

def body.op(o: Nt.Op, +x: Nt.Exp, +a: Nt.Ins, +d: Nt.Ins, +y: Nt.Exp, +fs: Funs(), +ds: Nats(), +h: Code(Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.reg{1n}, Nt.Exp.op{o, x, y}, a, d}, 2n, fs, ds, 14n)) -> Fine(Cu.Body.of(Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.reg{1n}, Nt.Exp.op{o, x, y}, a, d}), fs, ds):
  match o:
    case Nt.Op.q1{}:
      ({==}, h)
    case Nt.Op.succ{}:
      ({==}, h)
    case Nt.Op.cons{}:
      ({==}, h)
    case Nt.Op.snoc{}:
      ({==}, h)
    case Nt.Op.to_u32{}:
      ({==}, h)
    case Nt.Op.label{}:
      ({==}, h)
    case Nt.Op.build{}:
      ({==}, h)
    case Nt.Op.odd{}:
      ({==}, h)
    case Nt.Op.data{}:
      ({==}, h)
    case Nt.Op.prim{_}:
      ({==}, h)
    case Nt.Op.move{}:
      ({==}, h)
    case Nt.Op.adr{}:
      ({==}, h)
    case Nt.Op.fwd{}:
      ({==}, h)
    case Nt.Op.size{}:
      ({==}, h)
    case Nt.Op.plus{}:
      body.to(y, x, a, d, fs, ds, h)
    case Nt.Op.minus{}:
      ({==}, h)
    case Nt.Op.at{}:
      ({==}, h)
    case Nt.Op.span{}:
      ({==}, h)
    case Nt.Op.add{}:
      ({==}, h)
    case Nt.Op.sub{}:
      ({==}, h)
    case Nt.Op.half{}:
      ({==}, h)
    case Nt.Op.words{}:
      ({==}, h)
    case Nt.Op.slot{}:
      ({==}, h)
    case Nt.Op.left{}:
      ({==}, h)
    case Nt.Op.right{}:
      ({==}, h)
    case Nt.Op.from{}:
      ({==}, h)
    case Nt.Op.count{}:
      ({==}, h)
    case Nt.Op.arr{}:
      ({==}, h)
    case Nt.Op.num{}:
      ({==}, h)
    case Nt.Op.mul{}:
      ({==}, h)
    case Nt.Op.u32_of_num{}:
      ({==}, h)
    case Nt.Op.share{}:
      ({==}, h)
    case Nt.Op.keep{}:
      ({==}, h)
    case Nt.Op.own{}:
      ({==}, h)
    case Nt.Op.fresh{}:
      ({==}, h)

def body.sum(y: Nt.Exp, +a: Nt.Ins, +d: Nt.Ins, +fs: Funs(), +ds: Nats(), +h: Code(Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.reg{1n}, y, a, d}, 2n, fs, ds, 14n)) -> Fine(Cu.Body.of(Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.reg{1n}, y, a, d}), fs, ds):
  match y:
    case Nt.Exp.loc{_}:
      ({==}, h)
    case Nt.Exp.imm{_}:
      ({==}, h)
    case Nt.Exp.reg{_}:
      ({==}, h)
    case Nt.Exp.load{_, _}:
      ({==}, h)
    case Nt.Exp.field{_, _, _}:
      ({==}, h)
    case Nt.Exp.byte{_, _}:
      ({==}, h)
    case Nt.Exp.op{+o, +x, +z}:
      body.op(o, x, a, d, z, fs, ds, h)
    case Nt.Exp.if{_, _, _, _, _}:
      ({==}, h)

def body.num(i: Nat, +y: Nt.Exp, +a: Nt.Ins, +d: Nt.Ins, +fs: Funs(), +ds: Nats(), +h: Code(Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.reg{i}, y, a, d}, 2n, fs, ds, 14n)) -> Fine(Cu.Body.of(Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.reg{i}, y, a, d}), fs, ds):
  match i:
    case 0n:
      ({==}, h)
    case 1n:
      body.sum(y, a, d, fs, ds, h)
    case 2n+_:
      ({==}, h)

def body.reg(x: Nt.Exp, +y: Nt.Exp, +a: Nt.Ins, +d: Nt.Ins, +fs: Funs(), +ds: Nats(), +h: Code(Nt.Ins.if{Nt.Test.lt{}, x, y, a, d}, 2n, fs, ds, 14n)) -> Fine(Cu.Body.of(Nt.Ins.if{Nt.Test.lt{}, x, y, a, d}), fs, ds):
  match x:
    case Nt.Exp.loc{_}:
      ({==}, h)
    case Nt.Exp.imm{_}:
      ({==}, h)
    case Nt.Exp.reg{+i}:
      body.num(i, y, a, d, fs, ds, h)
    case Nt.Exp.load{_, _}:
      ({==}, h)
    case Nt.Exp.field{_, _, _}:
      ({==}, h)
    case Nt.Exp.byte{_, _}:
      ({==}, h)
    case Nt.Exp.op{_, _, _}:
      ({==}, h)
    case Nt.Exp.if{_, _, _, _, _}:
      ({==}, h)

def body.lt(o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Ins, +d: Nt.Ins, +fs: Funs(), +ds: Nats(), +h: Code(Nt.Ins.if{o, x, y, a, d}, 2n, fs, ds, 14n)) -> Fine(Cu.Body.of(Nt.Ins.if{o, x, y, a, d}), fs, ds):
  match o:
    case Nt.Test.eq{}:
      ({==}, h)
    case Nt.Test.lt{}:
      body.reg(x, y, a, d, fs, ds, h)
    case Nt.Test.is_ctor{}:
      ({==}, h)
    case Nt.Test.ctor{_}:
      ({==}, h)
    case Nt.Test.count{_, _}:
      ({==}, h)
    case Nt.Test.exact{_, _}:
      ({==}, h)
    case Nt.Test.is_pair{}:
      ({==}, h)
    case Nt.Test.pair{_}:
      ({==}, h)
    case Nt.Test.live{}:
      ({==}, h)
    case Nt.Test.fun{}:
      ({==}, h)
    case Nt.Test.exp{}:
      ({==}, h)
    case Nt.Test.is_lab{}:
      ({==}, h)
    case Nt.Test.lab{_}:
      ({==}, h)
    case Nt.Test.same{}:
      ({==}, h)
    case Nt.Test.rfl{}:
      ({==}, h)
    case Nt.Test.nil{}:
      ({==}, h)
    case Nt.Test.con{}:
      ({==}, h)
    case Nt.Test.none{}:
      ({==}, h)
    case Nt.Test.small{}:
      ({==}, h)
    case Nt.Test.bits{}:
      ({==}, h)
    case Nt.Test.num{_}:
      ({==}, h)
    case Nt.Test.rel{_}:
      ({==}, h)
    case Nt.Test.ptr{}:
      ({==}, h)
    case Nt.Test.data{}:
      ({==}, h)
    case Nt.Test.fwd{}:
      ({==}, h)
    case Nt.Test.arr{}:
      ({==}, h)
    case Nt.Test.unique{}:
      ({==}, h)

def body.ok(c: Nt.Ins, +fs: Funs(), +ds: Nats(), +h: Code(c, 2n, fs, ds, 14n)) -> Fine(Cu.Body.of(c), fs, ds):
  match c:
    case Nt.Ins.let{_, _}:
      ({==}, h)
    case Nt.Ins.if{+o, +x, +y, +a, +d}:
      body.lt(o, x, y, a, d, fs, ds, h)
    case Nt.Ins.cell{_, _, _}:
      ({==}, h)
    case Nt.Ins.call{_, _, _}:
      ({==}, h)
    case Nt.Ins.fix{_, _, _, _, _, _, _}:
      ({==}, h)
    case Nt.Ins.store{_, _, _, _}:
      ({==}, h)
    case Nt.Ins.set{_, _, _}:
      ({==}, h)
    case Nt.Ins.put{_, _, _, _}:
      ({==}, h)
    case Nt.Ins.grow{_, _}:
      ({==}, h)
    case Nt.Ins.flat_get{_, _}:
      ({==}, h)
    case Nt.Ins.flat_set{_, _, _}:
      ({==}, h)
    case Nt.Ins.flat_grow{_, _}:
      ({==}, h)
    case Nt.Ins.jump{_, _}:
      ({==}, h)
    case Nt.Ins.goto{_, _}:
      ({==}, h)
    case Nt.Ins.ret{_}:
      ({==}, h)
    case Nt.Ins.trap{}:
      ({==}, h)

# Functions
# ---------

# what the program has for them: a function that takes a value and a frame, and the collection for a function of three words
def Has(+fs: Funs()) -> Data:
  K.P2(V.T(Nt.Fun.any_takes(fs, 2n)), V.T(Nt.Fun.is_in(fs, Nt.Fn.rt{Sl.Rt.collect(3n)}, 5n)))

# r is a valid function when it is there
def Made(r: Maybe<&2, Nt.Fun>, +fs: Funs(), +ds: Nats()) -> Data:
  match r:
    case None{}:
      Unit
    case Some{f}:
      N.Is(f, 14n, fs, ds)

def room.ok(m: Nat, +f: Nt.Fn, +c: Nt.Ins, +fs: Funs(), +ds: Nats(), +has: V.T(Nt.Fun.is_in(fs, Nt.Fn.rt{Sl.Rt.collect(3n)}, 5n)), +hm: V.T(Nt.Wd.is_const(Nt.Wd.num{m})), +h: Code(c, 3n, fs, ds, 14n)) -> N.Is(Sl.Fun.of(m, f, 3n, c), 14n, fs, ds):
  match m:
    case 0n:
      ({==}, h)
    case 1n+(+p):
      +k = Nt.Wd.is_const(Nt.Wd.num{1n+p})
      +i = Nt.Fun.is_in(fs, Nt.Fn.rt{Sl.Rt.collect(3n)}, 5n)
      +l = Nat.is_le(Nt.Fn.depth(Nt.Fn.rt{Sl.Rt.collect(3n)}, ds), 14n)
      ({==}, K.and.i(k && ((k && True{}) && i && l), Nt.Ins.is_valid(c, 3n, fs, ds, 14n), K.and.i(k, (k && True{}) && i && l, hm, K.and.i((k && True{}) && i, l, K.and.i(k && True{}, i, K.and.i(k, True{}, hm, {==}), has), V.min.le(Maybe.default(&2, Nat, List.get(&2, Nat, ds, Sl.Rt.collect(3n)), Nt.Call.limit()), Nt.Call.limit()))), h))

def made.of(r: Maybe<&2, Nt.Ins>, +m: Nat, +f: Nt.Fn, +fs: Funs(), +ds: Nats(), +has: V.T(Nt.Fun.is_in(fs, Nt.Fn.rt{Sl.Rt.collect(3n)}, 5n)), +hm: V.T(Nt.Wd.is_const(Nt.Wd.num{m})), h: Good(r, 3n, fs, ds)) ->
  Made(Maybe.map(&2, Nt.Ins, Nt.Fun, d => Sl.Fun.of(m, f, 3n, d), r), fs, ds):
  match r:
    case None{}:
      Unit{}
    case Some{+c}:
      room.ok(m, f, c, fs, ds, has, hm, h)

def made.ok(b: Cu.Body, +f: Nt.Fn, +g: Nt.Fn, +e: Cu.End, +fs: Funs(), +ds: Nats(), has: Has(fs), h: Fine(b, fs, ds)) -> Made(Cu.Cut.made(f, b, g, e), fs, ds):
  match b has h:
    case Cu.Body{+m, +c} Tuple{two, coll} Tuple{hm, hc}:
      made.of(Cu.Cut.ins(c, g, e, 3n), m, f, fs, ds, coll, hm, cut.ok(c, g, e, 0n, fs, ds, two, hc))

def fun.cut(x: Nt.Fun, +f: Nt.Fn, +g: Nt.Fn, +e: Cu.End, +fs: Funs(), +ds: Nats(), has: Has(fs), h: N.Is(x, 14n, fs, ds)) -> Made(Cu.Fun.cut(x, f, g, e), fs, ds):
  match x h:
    case Nt.Fun{_, 0n, _} _:
      Unit{}
    case Nt.Fun{_, 1n, _} _:
      Unit{}
    case Nt.Fun{_, 2n, +c} Tuple{_, hc}:
      made.ok(Cu.Body.of(c), f, g, e, fs, ds, has, body.ok(c, fs, ds, hc))
    case Nt.Fun{_, 3n+_, _} _:
      Unit{}
