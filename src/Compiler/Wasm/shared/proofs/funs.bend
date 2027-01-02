# Facts about Wasm: the functions of an instance
# ==============================================
#
# What the facts on calls ask for, for the instance of a module of ours: each
# function is at its number (fun), also in the table (entry). invoked: a call of an
# export by the host.

import Base
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Wasm/shared/shared/memory.bend as Mm
import ../../../../Wasm/shared/valid.bend as Vd
import ../../../../Wasm/shared/exec.bend as Ex
import ../../../../Wasm/impl.bend as Wm
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ./index.bend as I
import ./code.bend as C
import ./func.bend as F
import ./items.bend as It
import ./module.bend as M
import ./valid.bend as V
import ./modvalid.bend as Mv
import ./run.bend as R
import ./model.bend as Ml
import ./memstep.bend as Ms
import ./calls.bend as Ca
import ./table.bend as Tb
import ./inst.bend as In
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/half.bend as Hal
import ../../../../Shared/proofs/numop.bend as Num
import ./terms.bend as Te

# Items by index
# --------------

# the validator and the run find items in the same way
def at.same(-A: Data, xs: List<&2, A>, +i: U32) -> {Ex.Wasm.at(A, xs, i) == Vd.Wasm.at(A, xs, i) : Maybe<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      By.bool(U32.is_zero(i), z => {Ex.Wasm.at.if(A, z, x, u => Ex.Wasm.at(A, rest, U32.sub(i, 1))) == Vd.Wasm.at.if(A, z, x, u => Vd.Wasm.at(A, rest, U32.sub(i, 1))) : Maybe<&2, A>}, {==}, at.same(A, rest, U32.sub(i, 1)))

def funcs.get(fs: List<&2, F.Fn>, i: Nat, -f: F.Fn, h: {List.get(&2, F.Fn, fs, i) == Some{f} : Maybe<&2, F.Fn>}) -> {List.get(&2, Sx.Wasm.Func, F.Fns.funcs(fs), i) == Some{F.Fn.func(f)} : Maybe<&2, Sx.Wasm.Func>}:
  match fs i:
    case Nil{} _:
      K.none.some(F.Fn, {None{} == Some{F.Fn.func(f)} : Maybe<&2, Sx.Wasm.Func>}, f, h)
    case Con{+g, _} 0n:
      Equal.cong(F.Fn, Maybe<&2, Sx.Wasm.Func>, x => Some{F.Fn.func(x)}, g, f, K.some.inj(F.Fn, g, f, h))
    case Con{_, rest} 1n+p:
      funcs.get(rest, p, f, h)

# The functions
# -------------

# the function i of m is f
def Has(-m: M.Mod, -i: Nat, -f: F.Fn) -> Data:
  {List.get(&2, F.Fn, Mv.Mod.fs(m), i) == Some{f} : Maybe<&2, F.Fn>}

# the type t of m is ty
def Types(-m: M.Mod, -t: U32, -ty: It.Ty) -> Data:
  {V.Cn.type(Mv.Mod.cn(m), t) == Some{ty} : Maybe<&2, It.Ty>}

def func(m: M.Mod, -lim: Word(64n), -bits: List<&2, Bool>, +i: Nat, -f: F.Fn, +hi: K.Yes(N.fits(32n, i)), +h: Has(m, i, f)) ->
  {Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(In.Fx(m, lim, bits)), U32.from_nat(i)) == Some{F.Fn.func(f)} : Maybe<&2, Sx.Wasm.Func>}:
  match m:
    case M.Mod{_, +fs, _, _, _, _}:
      %funcs.get(fs, i, f, h) : {Ex.Wasm.at(Sx.Wasm.Func, F.Fns.funcs(fs), U32.from_nat(i)) == _ : Maybe<&2, Sx.Wasm.Func>}
      I.at(Sx.Wasm.Func, F.Fns.funcs(fs), i, hi)
# The table
# ---------


# Exports
# -------

# a call of a function by the host: the engine's first answer grants its frame
def Begin(fr: Ex.Wasm.Frame, s: Ex.Wasm.Store, +cs: List<&2, Nat>) -> R.Cfg:
  R.Cfg.called(Wm.Wasm.grants.call(cs, 1n), [fr], s, List.drop(&2, Nat, cs, 1n))

# what the host gets of a call of the export nm, the function x
def invoked(-fuel: Nat, +fx: Ex.Wasm.Fixed, -s: Ex.Wasm.Store, +cs: List<&2, Nat>, -nm: List<&2, Word(8n)>, -x: U32, -t: U32, -ps: List<&2, Sx.Wasm.Valtype>, -q: Sx.Wasm.Valtype, -vs: List<&2, Sx.Wasm.Valtype>, -body: List<&2, Sx.Wasm.Instr>,
  -args: List<&2, Sx.Wasm.Value>, hx: {Wm.Wasm.export(Wm.Wasm.fixed.exports(fx), nm) == Some{Sx.Wasm.Externidx.func{x}} : Maybe<&2, Sx.Wasm.Externidx>},
  hf: {Te.at.funcs(fx, x) == Some{Sx.Wasm.Func{t, vs, body}} : Maybe<&2, Sx.Wasm.Func>},
  ht: {Te.at.types(fx, t) == Some{Sx.Wasm.Functype{ps, [q]}} : Maybe<&2, Sx.Wasm.Functype>}, ha: K.Yes(Wm.Wasm.are_of(fx, args, ps))) ->
  {Wm.Wasm.invoke(fuel, Wm.Wasm.Instance{fx, s, cs}, nm, args) == Wm.Wasm.invoked(Ml.resume(fuel, 0n, fx, Begin(Ca.Callee(body, Ca.Locals(args, vs)), s, cs)), fx) : Wm.Wasm.Invoked}:
  -t3 = List.drop(&2, Nat, cs, 1n)
  -t2 = Ca.Callee(body, Ca.Locals(args, vs))
  -t1 = Wm.Wasm.invoked(Ml.resume(fuel, 0n, fx, Begin(t2, s, cs)), fx)
  %Equal.sym(Maybe<&2, Sx.Wasm.Externidx>, Wm.Wasm.export(Wm.Wasm.fixed.exports(fx), nm), Some{Sx.Wasm.Externidx.func{x}}, hx) :
    {Wm.Wasm.invoke.found(_, fuel, fx, args, s, cs) == t1 : Wm.Wasm.Invoked}
  %Equal.sym(Maybe<&2, Sx.Wasm.Func>, Te.at.funcs(fx, x), Some{Sx.Wasm.Func{t, vs, body}}, hf) :
    {Wm.Wasm.invoke.func(_, fuel, fx, args, s, cs) == t1 : Wm.Wasm.Invoked}
  %Equal.sym(Maybe<&2, Sx.Wasm.Functype>, Te.at.types(fx, t), Some{Sx.Wasm.Functype{ps, [q]}}, ht) :
    {Wm.Wasm.invoke.typed(_, Sx.Wasm.Func{t, vs, body}, fuel, fx, args, s, cs) == t1 : Wm.Wasm.Invoked}
  %Equal.sym(Bool, Wm.Wasm.are_of(fx, args, ps), True{}, ha) :
    {Wm.Wasm.invoke.arity(_, fuel, fx, 1n, Sx.Wasm.Func{t, vs, body}, args, s, cs) == t1 : Wm.Wasm.Invoked}
  %By.bool(Wm.Wasm.grants.call(cs, 1n), ok => {Wm.Wasm.call.pushed(ok, [t2], s, t3, a2 => b2 => c2 => Wm.Wasm.call.go(fuel, 0n, fx, a2, b2, c2)) == Ml.resume(fuel, 0n, fx, R.Cfg.called(ok, [t2], s, t3)) : Wm.Wasm.Call}, {==}, {==}) : {Wm.Wasm.invoked(Wm.Wasm.call.pushed(Wm.Wasm.grants.call(cs, 1n), [t2], s, t3, a => b => c => Wm.Wasm.call.go(fuel, 0n, fx, a, b, c)), fx) == Wm.Wasm.invoked(_, fx) : Wm.Wasm.Invoked}
  {==}
