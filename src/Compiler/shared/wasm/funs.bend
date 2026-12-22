# Facts about Wasm: the functions of an instance
# ==============================================
#
# What the facts on calls ask for, for the instance of a module of ours: each
# function is at its number (fun), also in the table (entry), and its type is the
# same as itself (canon). invoked: a call of an export by the host.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../Wasm/shared/shared/memory.bend as Mm
import ../../../Wasm/shared/valid.bend as Vd
import ../../../Wasm/shared/exec.bend as Ex
import ../../../Wasm/impl.bend as Wm
import ./kit.bend as K
import ./word.bend as W
import ./num.bend as N
import ./index.bend as I
import ./access.bend as A
import ./code.bend as C
import ./func.bend as F
import ./items.bend as It
import ./module.bend as M
import ./valid.bend as V
import ./modvalid.bend as Mv
import ./run.bend as R
import ./step.bend as S
import ./memstep.bend as Ms
import ./calls.bend as Ca
import ./table.bend as Tb
import ./inst.bend as In

# Items by index
# --------------

def at.if(-A: Data, z: Bool, -x: A, -a: Maybe<&2, A>, -b: Maybe<&2, A>, h: {a == b : Maybe<&2, A>}) -> {Ex.Wasm.at.if(A, z, x, u => a) == Vd.Wasm.at.if(A, z, x, u => b) : Maybe<&2, A>}:
  match z:
    case True{}:
      {==}
    case False{}:
      h

# the validator and the run find items in the same way
def at.same(-A: Data, xs: List<&2, A>, +i: U32) -> {Ex.Wasm.at(A, xs, i) == Vd.Wasm.at(A, xs, i) : Maybe<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      at.if(A, U32.is_zero(i), x, Ex.Wasm.at(A, rest, U32.sub(i, 1)), Vd.Wasm.at(A, rest, U32.sub(i, 1)), at.same(A, rest, U32.sub(i, 1)))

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

def func(m: M.Mod, -lim: Word(64n), -bits: List<&2, Bool>, +i: Nat, -f: F.Fn, +hi: {N.fits(32n, i) == True{} : Bool}, +h: Has(m, i, f)) ->
  {Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(In.Fx(m, lim, bits)), U32.from_nat(i)) == Some{F.Fn.func(f)} : Maybe<&2, Sx.Wasm.Func>}:
  match m:
    case M.Mod{+ts, +fs, +p, +gs, +xs, +ns}:
      Equal.trans(Maybe<&2, Sx.Wasm.Func>, Ex.Wasm.at(Sx.Wasm.Func, F.Fns.funcs(fs), U32.from_nat(i)), List.get(&2, Sx.Wasm.Func, F.Fns.funcs(fs), i), Some{F.Fn.func(f)},
        I.at(Sx.Wasm.Func, F.Fns.funcs(fs), i, hi), funcs.get(fs, i, f, h))

def sig(m: M.Mod, -lim: Word(64n), -bits: List<&2, Bool>, +t: U32, +ty: It.Ty, +h: Types(m, t, ty)) ->
  {Ex.Wasm.at(Sx.Wasm.Functype, Ex.Wasm.Fixed.types(In.Fx(m, lim, bits)), t) == Some{It.Ty.type(ty)} : Maybe<&2, Sx.Wasm.Functype>}:
  match m:
    case M.Mod{+ts, +fs, +p, +gs, +xs, +ns}:
      Equal.trans(Maybe<&2, Sx.Wasm.Functype>, Ex.Wasm.at(Sx.Wasm.Functype, It.Tys.types(ts), t), Vd.Wasm.at(Sx.Wasm.Functype, It.Tys.types(ts), t), Some{It.Ty.type(ty)},
        at.same(Sx.Wasm.Functype, It.Tys.types(ts), t),
        Equal.trans(Maybe<&2, Sx.Wasm.Functype>, Vd.Wasm.at(Sx.Wasm.Functype, It.Tys.types(ts), t), V.Type.of(Vd.Wasm.at(It.Ty, ts, t)), Some{It.Ty.type(ty)},
          V.types.at(ts, t), Equal.cong(Maybe<&2, It.Ty>, Maybe<&2, Sx.Wasm.Functype>, x => V.Type.of(x), Vd.Wasm.at(It.Ty, ts, t), Some{ty}, h)))

# the function i, for a call from the code of a function
def fun(+m: M.Mod, -lim: Word(64n), -bits: List<&2, Bool>, +i: Nat, +t: U32, -ls: Maybe<&2, U32>, -xs: List<&2, C.As>, +p: Nat, +hi: {N.fits(32n, i) == True{} : Bool}, +hf: Has(m, i, F.Fn{t, ls, xs}),
  +ht: Types(m, t, It.Ty{p, True{}})) -> Ca.Is(In.Fx(m, lim, bits), U32.from_nat(i), t, List.replicate(Sx.Wasm.Valtype, p, C.i64()), F.Locals.types(ls), C.As.code(xs, Nil{})):
  (func(m, lim, bits, i, F.Fn{t, ls, xs}, hi, hf), sig(m, lim, bits, t, It.Ty{p, True{}}, ht))

# The types
# ---------

def snoc.len(xs: List<&2, U32>, -y: U32) -> {List.length(&2, U32, List.append(&2, U32, xs, [y])) == 1n+List.length(&2, U32, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, U32, List.append(&2, U32, rest, [y])), 1n+List.length(&2, U32, rest), snoc.len(rest, y))

def canon.len(ts: List<&2, Sx.Wasm.Functype>, +all: List<&2, Sx.Wasm.Functype>, +c: List<&2, U32>, +i: U32) ->
  {List.length(&2, U32, Vd.Wasm.valid.canon(ts, all, c, i)) == Nat.add(List.length(&2, Sx.Wasm.Functype, ts), List.length(&2, U32, c)) : Nat}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      +d = List.append(&2, U32, c, [Vd.Wasm.valid.canon.of(all, c, i, t, 0)])
      %K.add.succ(List.length(&2, Sx.Wasm.Functype, rest), List.length(&2, U32, c)) : {List.length(&2, U32, Vd.Wasm.valid.canon(rest, all, d, U32.inc(i))) == _ : Nat}
      %snoc.len(c, Vd.Wasm.valid.canon.of(all, c, i, t, 0)) : {List.length(&2, U32, Vd.Wasm.valid.canon(rest, all, d, U32.inc(i))) == Nat.add(List.length(&2, Sx.Wasm.Functype, rest), _) : Nat}
      canon.len(rest, all, d, U32.inc(i))

def types.len(ts: List<&2, It.Ty>) -> {List.length(&2, Sx.Wasm.Functype, It.Tys.types(ts)) == List.length(&2, It.Ty, ts) : Nat}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Sx.Wasm.Functype, It.Tys.types(rest)), List.length(&2, It.Ty, rest), types.len(rest))

def found(+ts: List<&2, It.Ty>, +t: U32, -ty: It.Ty, h: {Vd.Wasm.at(It.Ty, ts, t) == Some{ty} : Maybe<&2, It.Ty>}) -> {Nat.is_lt(U32.to_nat(t), List.length(&2, It.Ty, ts)) == True{} : Bool}:
  I.get.len(It.Ty, ts, U32.to_nat(t), ty,
    (%I.vat(It.Ty, ts, U32.to_nat(t), A.fits.u32(t)) : {_ == Some{ty} : Maybe<&2, It.Ty>};
     %Equal.sym(U32, U32.from_nat(U32.to_nat(t)), t, V.back(t)) : {Vd.Wasm.at(It.Ty, ts, _) == Some{ty} : Maybe<&2, It.Ty>};
     h
     : {List.get(&2, It.Ty, ts, U32.to_nat(t)) == Some{ty} : Maybe<&2, It.Ty>}))

def same.of(+c: List<&2, U32>, +t: U32, +h: {Nat.is_lt(U32.to_nat(t), List.length(&2, U32, c)) == True{} : Bool}) -> {Ex.Wasm.is_same(c, t, t) == True{} : Bool}:
  +y = K.Maybe.or_else(U32, List.get(&2, U32, c, U32.to_nat(t)), 0)
  %V.back(t) : {Ex.Wasm.is_same(c, _, _) == True{} : Bool}
  %Equal.sym(Maybe<&2, U32>, Ex.Wasm.at(U32, c, U32.from_nat(U32.to_nat(t))), Some{y},
    Equal.trans(Maybe<&2, U32>, Ex.Wasm.at(U32, c, U32.from_nat(U32.to_nat(t))), List.get(&2, U32, c, U32.to_nat(t)), Some{y}, I.at(U32, c, U32.to_nat(t), A.fits.u32(t)), Mv.get.has(c, U32.to_nat(t), h))) :
    {Ex.Wasm.is_same.of(_, _) == True{} : Bool}
  Mv.u32.same(y)

# a type of m is the same as itself
def canon(m: M.Mod, -lim: Word(64n), -bits: List<&2, Bool>, +t: U32, -ty: It.Ty, +h: Types(m, t, ty)) -> {Ex.Wasm.is_same(Ex.Wasm.Fixed.canon(In.Fx(m, lim, bits)), t, t) == True{} : Bool}:
  match m:
    case M.Mod{+ts, +fs, +p, +gs, +xs, +ns}:
      +fts = It.Tys.types(ts)
      same.of(Vd.Wasm.valid.canon(fts, fts, Nil{}, 0), t,
        (%Equal.sym(Nat, List.length(&2, U32, Vd.Wasm.valid.canon(fts, fts, Nil{}, 0)), Nat.add(List.length(&2, Sx.Wasm.Functype, fts), 0n), canon.len(fts, fts, Nil{}, 0)) : {Nat.is_lt(U32.to_nat(t), _) == True{} : Bool};
         %Equal.sym(Nat, Nat.add(List.length(&2, Sx.Wasm.Functype, fts), 0n), List.length(&2, Sx.Wasm.Functype, fts), K.add.zero(List.length(&2, Sx.Wasm.Functype, fts))) : {Nat.is_lt(U32.to_nat(t), _) == True{} : Bool};
         %Equal.sym(Nat, List.length(&2, Sx.Wasm.Functype, fts), List.length(&2, It.Ty, ts), types.len(ts)) : {Nat.is_lt(U32.to_nat(t), _) == True{} : Bool};
         found(ts, t, ty, h)
         : {Nat.is_lt(U32.to_nat(t), List.length(&2, U32, Vd.Wasm.valid.canon(fts, fts, Nil{}, 0))) == True{} : Bool}))

# The table
# ---------

# the function i is in the table of each store of the instance
def entry(+m: M.Mod, -bits: List<&2, Bool>, -gs: List<&2, Sx.Wasm.Value>, -p: Nat, -b: Mm.Wasm.Bytes, -gr: List<&2, Bool>, +i: Nat, +hn: {N.fits(32n, In.Mod.count(m)) == True{} : Bool}, +h: {Nat.is_lt(i, In.Mod.count(m)) == True{} : Bool}) ->
  Ca.Entry(Ms.St(In.Out(m, bits), gs, p, b, gr), U32.from_nat(i), U32.from_nat(i)):
  Tb.entry(In.Mod.count(m), i, hn, h)

# Exports
# -------

# a call of a function by the host: the engine's first answer grants its frame
def Begin(fr: Ex.Wasm.Frame, s: Ex.Wasm.Store, +cs: List<&2, Nat>) -> R.Cfg:
  R.Cfg.called(Wm.Wasm.grants.call(cs, 1n), [fr], s, List.drop(&2, Nat, cs, 1n))

def pushed(ok: Bool, -fuel: Nat, -fx: Ex.Wasm.Fixed, -frs: List<&2, Ex.Wasm.Frame>, -s: Ex.Wasm.Store, -cs: List<&2, Nat>) ->
  {Wm.Wasm.call.pushed(ok, frs, s, cs, a => b => c => Wm.Wasm.call.go(fuel, 0n, fx, a, b, c)) == R.resume(fuel, 0n, fx, R.Cfg.called(ok, frs, s, cs)) : Wm.Wasm.Call}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

# what the host gets of a call of the export nm, the function x
def invoked(-fuel: Nat, +fx: Ex.Wasm.Fixed, -s: Ex.Wasm.Store, +cs: List<&2, Nat>, -nm: List<&2, Word(8n)>, -x: U32, -t: U32, -ps: List<&2, Sx.Wasm.Valtype>, -q: Sx.Wasm.Valtype, -vs: List<&2, Sx.Wasm.Valtype>, -body: List<&2, Sx.Wasm.Instr>,
  -args: List<&2, Sx.Wasm.Value>, hx: {Wm.Wasm.export(Wm.Wasm.fixed.exports(fx), nm) == Some{Sx.Wasm.Externidx.func{x}} : Maybe<&2, Sx.Wasm.Externidx>},
  hf: {Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), x) == Some{Sx.Wasm.Func{t, vs, body}} : Maybe<&2, Sx.Wasm.Func>},
  ht: {Ex.Wasm.at(Sx.Wasm.Functype, Ex.Wasm.Fixed.types(fx), t) == Some{Sx.Wasm.Functype{ps, [q]}} : Maybe<&2, Sx.Wasm.Functype>}, ha: {Wm.Wasm.are_of(fx, args, ps) == True{} : Bool}) ->
  {Wm.Wasm.invoke(fuel, Wm.Wasm.Instance{fx, s, cs}, nm, args) == Wm.Wasm.invoked(R.resume(fuel, 0n, fx, Begin(Ca.Callee(body, Ca.Locals(args, vs)), s, cs)), fx) : Wm.Wasm.Invoked}:
  %Equal.sym(Maybe<&2, Sx.Wasm.Externidx>, Wm.Wasm.export(Wm.Wasm.fixed.exports(fx), nm), Some{Sx.Wasm.Externidx.func{x}}, hx) :
    {Wm.Wasm.invoke.found(_, fuel, fx, args, s, cs) == Wm.Wasm.invoked(R.resume(fuel, 0n, fx, Begin(Ca.Callee(body, Ca.Locals(args, vs)), s, cs)), fx) : Wm.Wasm.Invoked}
  %Equal.sym(Maybe<&2, Sx.Wasm.Func>, Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), x), Some{Sx.Wasm.Func{t, vs, body}}, hf) :
    {Wm.Wasm.invoke.func(_, fuel, fx, args, s, cs) == Wm.Wasm.invoked(R.resume(fuel, 0n, fx, Begin(Ca.Callee(body, Ca.Locals(args, vs)), s, cs)), fx) : Wm.Wasm.Invoked}
  %Equal.sym(Maybe<&2, Sx.Wasm.Functype>, Ex.Wasm.at(Sx.Wasm.Functype, Ex.Wasm.Fixed.types(fx), t), Some{Sx.Wasm.Functype{ps, [q]}}, ht) :
    {Wm.Wasm.invoke.typed(_, Sx.Wasm.Func{t, vs, body}, fuel, fx, args, s, cs) == Wm.Wasm.invoked(R.resume(fuel, 0n, fx, Begin(Ca.Callee(body, Ca.Locals(args, vs)), s, cs)), fx) : Wm.Wasm.Invoked}
  %Equal.sym(Bool, Wm.Wasm.are_of(fx, args, ps), True{}, ha) :
    {Wm.Wasm.invoke.arity(_, fuel, fx, 1n, Sx.Wasm.Func{t, vs, body}, args, s, cs) == Wm.Wasm.invoked(R.resume(fuel, 0n, fx, Begin(Ca.Callee(body, Ca.Locals(args, vs)), s, cs)), fx) : Wm.Wasm.Invoked}
  Equal.cong(Wm.Wasm.Call, Wm.Wasm.Invoked, c => Wm.Wasm.invoked(c, fx),
    Wm.Wasm.call.pushed(Wm.Wasm.grants.call(cs, 1n), [Ca.Callee(body, Ca.Locals(args, vs))], s, List.drop(&2, Nat, cs, 1n), a => b => c => Wm.Wasm.call.go(fuel, 0n, fx, a, b, c)),
    R.resume(fuel, 0n, fx, Begin(Ca.Callee(body, Ca.Locals(args, vs)), s, cs)),
    pushed(Wm.Wasm.grants.call(cs, 1n), fuel, fx, [Ca.Callee(body, Ca.Locals(args, vs))], s, List.drop(&2, Nat, cs, 1n)))
