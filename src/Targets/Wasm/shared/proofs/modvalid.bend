# Facts about Wasm: a valid module
# ================================
#
# The module of m is valid when Mod.valid(m) holds (valid): each function passes
# the check of typed.bend, each global starts with a constant, the memory has at
# most 2^16 pages, and what the exports name exists.

import Base
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/decode.bend as Dc
import ../../Model/shared/valid.bend as Vd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ./index.bend as I
import ./code.bend as C
import ./func.bend as F
import ./items.bend as It
import ./sections.bend as Sc
import ./module.bend as M
import ./valid.bend as V
import ./typed.bend as T
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/double.bend as Dou

# Functions
# ---------

# outside of all functions
def Outer(n: V.Cn) -> Vd.Wasm.Ctx:
  match n:
    case V.Cn{ts, canon, fs, tl, ml, g, refs}:
      Vd.Wasm.Ctx{It.Tys.types(ts), canon, fs, [Sx.Wasm.Tabletype{Sx.Wasm.Addrtype.i32{}, tl, True{}, Sx.Wasm.Heaptype.func{}}], [Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i32{}, ml}, It.Far()],
        List.replicate(Sx.Wasm.Globaltype, g, V.Global()), Nil{}, [Sx.Wasm.Valtype.ref{False{}, Sx.Wasm.Heaptype.func{}}], 0, refs, Nil{}, Nil{}}

def rep.add(-A: Data, n: Nat, +m: Nat, +x: A) -> {List.append(&2, A, List.replicate(A, n, x), List.replicate(A, m, x)) == List.replicate(A, Nat.add(n, m), x) : List<&2, A>}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(List<&2, A>, List<&2, A>, l => Con{x, l}, List.append(&2, A, List.replicate(A, p, x), List.replicate(A, m, x)), List.replicate(A, Nat.add(p, m), x), rep.add(A, p, m, x))

def locals.par(p: Nat, +w: Bool) -> {Vd.Wasm.valid.locals(List.replicate(Sx.Wasm.Valtype, p, It.Width.type(w)), True{}) == V.Ls(w, p) : List<&2, Vd.Wasm.Local>}:
  match p:
    case 0n:
      {==}
    case 1n++q:
      Equal.cong(List<&2, Vd.Wasm.Local>, List<&2, Vd.Wasm.Local>, l => Con{V.Local(w), l}, Vd.Wasm.valid.locals(List.replicate(Sx.Wasm.Valtype, q, It.Width.type(w)), True{}), V.Ls(w, q), locals.par(q, w))

def locals.own(p: Nat) -> {Vd.Wasm.valid.locals(List.replicate(Sx.Wasm.Valtype, p, C.i64()), False{}) == V.Ls(True{}, p) : List<&2, Vd.Wasm.Local>}:
  match p:
    case 0n:
      {==}
    case 1n++q:
      Equal.cong(List<&2, Vd.Wasm.Local>, List<&2, Vd.Wasm.Local>, l => Con{V.Local(True{}), l}, Vd.Wasm.valid.locals(List.replicate(Sx.Wasm.Valtype, q, C.i64()), False{}), V.Ls(True{}, q), locals.own(q))

# how many locals a function has besides its parameters
def Locals.count(ls: Maybe<&2, U32>) -> Nat:
  match ls:
    case None{}:
      0n
    case Some{n}:
      U32.to_nat(n)

# they have 64 bits, and the parameters w
def Locals.fine(ls: Maybe<&2, U32>, w: Bool) -> Bool:
  match ls w:
    case None{} _:
      True{}
    case Some{_} b:
      b

def locals.all(+p: Nat, w: Bool, ls: Maybe<&2, U32>, h: {Locals.fine(ls, w) == True{} : Bool}) ->
  {List.append(&2, Vd.Wasm.Local, Vd.Wasm.valid.locals(List.replicate(Sx.Wasm.Valtype, p, It.Width.type(w)), True{}), Vd.Wasm.valid.locals(F.Locals.types(ls), False{})) == V.Ls(w, Nat.add(p, Locals.count(ls))) : List<&2, Vd.Wasm.Local>}:
  match w ls:
    case +w0 None{}:
      %Equal.sym(List<&2, Vd.Wasm.Local>, Vd.Wasm.valid.locals(List.replicate(Sx.Wasm.Valtype, p, It.Width.type(w0)), True{}), V.Ls(w0, p), locals.par(p, w0)) :
        {List.append(&2, Vd.Wasm.Local, _, Nil{}) == V.Ls(w0, Nat.add(p, 0n)) : List<&2, Vd.Wasm.Local>}
      %Equal.sym(Nat, Nat.add(p, 0n), p, K.add.zero(p)) : {List.append(&2, Vd.Wasm.Local, V.Ls(w0, p), Nil{}) == V.Ls(w0, _) : List<&2, Vd.Wasm.Local>}
      K.app.nil(Vd.Wasm.Local, V.Ls(w0, p))
    case True{} Some{+n}:
      %Equal.sym(List<&2, Vd.Wasm.Local>, Vd.Wasm.valid.locals(List.replicate(Sx.Wasm.Valtype, p, It.Width.type(True{})), True{}), V.Ls(True{}, p), locals.par(p, True{})) :
        {List.append(&2, Vd.Wasm.Local, _, Vd.Wasm.valid.locals(F.Locals.types(Some{n}), False{})) == V.Ls(True{}, Nat.add(p, U32.to_nat(n))) : List<&2, Vd.Wasm.Local>}
      %Equal.sym(List<&2, Sx.Wasm.Valtype>, F.Locals.types(Some{n}), List.replicate(Sx.Wasm.Valtype, U32.to_nat(n), C.i64()), K.app.nil(Sx.Wasm.Valtype, List.replicate(Sx.Wasm.Valtype, U32.to_nat(n), C.i64()))) :
        {List.append(&2, Vd.Wasm.Local, V.Ls(True{}, p), Vd.Wasm.valid.locals(_, False{})) == V.Ls(True{}, Nat.add(p, U32.to_nat(n))) : List<&2, Vd.Wasm.Local>}
      %Equal.sym(List<&2, Vd.Wasm.Local>, Vd.Wasm.valid.locals(List.replicate(Sx.Wasm.Valtype, U32.to_nat(n), C.i64()), False{}), V.Ls(True{}, U32.to_nat(n)), locals.own(U32.to_nat(n))) :
        {List.append(&2, Vd.Wasm.Local, V.Ls(True{}, p), _) == V.Ls(True{}, Nat.add(p, U32.to_nat(n))) : List<&2, Vd.Wasm.Local>}
      rep.add(Vd.Wasm.Local, p, U32.to_nat(n), V.Local(True{}))
    case False{} Some{+n}:
      K.ff({List.append(&2, Vd.Wasm.Local, Vd.Wasm.valid.locals(List.replicate(Sx.Wasm.Valtype, p, It.Width.type(False{})), True{}), Vd.Wasm.valid.locals(F.Locals.types(Some{n}), False{})) == V.Ls(False{}, Nat.add(p, U32.to_nat(n))) : List<&2, Vd.Wasm.Local>}, h)

def vals.ok(p: Nat, -n: U32) -> {Vd.Wasm.valid.is_vals_ok(n, List.replicate(Sx.Wasm.Valtype, p, C.i64())) == True{} : Bool}:
  match p:
    case 0n:
      {==}
    case 1n+q:
      vals.ok(q, n)

def locals.ok(ls: Maybe<&2, U32>, -n: U32) -> {Vd.Wasm.valid.is_vals_ok(n, F.Locals.types(ls)) == True{} : Bool}:
  match ls:
    case None{}:
      {==}
    case Some{+k}:
      %Equal.sym(List<&2, Sx.Wasm.Valtype>, F.Locals.types(Some{k}), List.replicate(Sx.Wasm.Valtype, U32.to_nat(k), C.i64()), K.app.nil(Sx.Wasm.Valtype, List.replicate(Sx.Wasm.Valtype, U32.to_nat(k), C.i64()))) :
        {Vd.Wasm.valid.is_vals_ok(n, _) == True{} : Bool}
      vals.ok(U32.to_nat(k), n)

# the code xs, in k locals of the width w, gives a word of that width
def Code.valid(+xs: List<&2, C.As>, +n: V.Cn, +w: Bool, k: Nat) -> Bool:
  T.Ends.one(T.As.typed(xs, n, w, [[It.Width.type(w)]], Nil{}), w) && T.As.seen(xs, n, k)

def code.end(r: Maybe<&2, T.Out>, +xs: List<&2, C.As>, +n: V.Cn, w: Bool, -c: Vd.Wasm.Ctx, +k: Nat, h: {T.Ends.one(r, w) == True{} : Bool}, +hs: {T.As.seen(xs, n, k) == True{} : Bool}, +e: {T.As.typed(xs, n, w, [[It.Width.type(w)]], Nil{}) == r : Maybe<&2, T.Out>}) ->
  {Vd.Wasm.valid.is_end(c, V.go(C.As.code(xs, Nil{}), n, w, [[It.Width.type(w)]], V.St(w, Nil{}, k)), [It.Width.type(w)]) == True{} : Bool}:
  match r w:
    case Some{T.Out.live{Con{True{}, Nil{}}}} True{}:
      %Equal.sym(Maybe<&2, Vd.Wasm.Stack>, V.go(C.As.code(xs, Nil{}), n, True{}, [[C.i64()]], V.St(True{}, Nil{}, k)), Some{V.St(True{}, [True{}], k)}, T.sound(xs, n, True{}, [[C.i64()]], Nil{}, k, T.Out.live{[True{}]}, hs, e)) :
        {Vd.Wasm.valid.is_end(c, _, [C.i64()]) == True{} : Bool}
      {==}
    case Some{T.Out.live{Con{False{}, Nil{}}}} False{}:
      %Equal.sym(Maybe<&2, Vd.Wasm.Stack>, V.go(C.As.code(xs, Nil{}), n, False{}, [[It.Width.type(False{})]], V.St(False{}, Nil{}, k)), Some{V.St(False{}, [False{}], k)}, T.sound(xs, n, False{}, [[It.Width.type(False{})]], Nil{}, k, T.Out.live{[False{}]}, hs, e)) :
        {Vd.Wasm.valid.is_end(c, _, [It.Width.type(False{})]) == True{} : Bool}
      {==}
    case Some{T.Out.dead{}} +w0:
      %Equal.sym(Maybe<&2, Vd.Wasm.Stack>, V.go(C.As.code(xs, Nil{}), n, w0, [[It.Width.type(w0)]], V.St(w0, Nil{}, k)), Some{V.Dead(w0, k)}, T.sound(xs, n, w0, [[It.Width.type(w0)]], Nil{}, k, T.Out.dead{}, hs, e)) :
        {Vd.Wasm.valid.is_end(c, _, [It.Width.type(w0)]) == True{} : Bool}
      {==}
    case Some{T.Out.live{Con{True{}, Nil{}}}} False{}:
      K.ff({Vd.Wasm.valid.is_end(c, V.go(C.As.code(xs, Nil{}), n, False{}, [[It.Width.type(False{})]], V.St(False{}, Nil{}, k)), [It.Width.type(False{})]) == True{} : Bool}, h)
    case Some{T.Out.live{Con{False{}, Nil{}}}} True{}:
      K.ff({Vd.Wasm.valid.is_end(c, V.go(C.As.code(xs, Nil{}), n, True{}, [[It.Width.type(True{})]], V.St(True{}, Nil{}, k)), [It.Width.type(True{})]) == True{} : Bool}, h)
    case Some{T.Out.live{Nil{}}} +w0:
      K.ff({Vd.Wasm.valid.is_end(c, V.go(C.As.code(xs, Nil{}), n, w0, [[It.Width.type(w0)]], V.St(w0, Nil{}, k)), [It.Width.type(w0)]) == True{} : Bool}, h)
    case Some{T.Out.live{Con{_, Con{_, _}}}} +w0:
      K.ff({Vd.Wasm.valid.is_end(c, V.go(C.As.code(xs, Nil{}), n, w0, [[It.Width.type(w0)]], V.St(w0, Nil{}, k)), [It.Width.type(w0)]) == True{} : Bool}, h)
    case None{} +w0:
      K.ff({Vd.Wasm.valid.is_end(c, V.go(C.As.code(xs, Nil{}), n, w0, [[It.Width.type(w0)]], V.St(w0, Nil{}, k)), [It.Width.type(w0)]) == True{} : Bool}, h)

def Sig.valid(t: Maybe<&2, It.Ty>, +ls: Maybe<&2, U32>, +xs: List<&2, C.As>, +n: V.Cn) -> Bool:
  match t:
    case Some{It.Ty{p, +w}}:
      Locals.fine(ls, w) && Code.valid(xs, n, w, Nat.add(p, Locals.count(ls)))
    case None{}:
      False{}

# the function f of the module of n
def Fn.valid(f: F.Fn, +n: V.Cn) -> Bool:
  match f:
    case F.Fn{t, ls, xs}:
      Sig.valid(V.Cn.type(n, t), ls, xs, n)

def Fns.valid(fs: List<&2, F.Fn>, +n: V.Cn) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{f, rest}:
      Fn.valid(f, n) && Fns.valid(rest, n)

def outer.type(n: V.Cn, +t: U32) -> {Vd.Wasm.valid.functype(Outer(n), t) == V.Type.of(V.Cn.type(n, t)) : Maybe<&2, Sx.Wasm.Functype>}:
  match n:
    case V.Cn{+ts, _, _, _, _, _, _}:
      V.types.at(ts, t)

def outer.func(n: V.Cn, -w: Bool) -> {Vd.Wasm.Ctx.func(Outer(n), [It.Width.type(w)]) == V.Cx(n, w, [[It.Width.type(w)]]) : Vd.Wasm.Ctx}:
  match n:
    case V.Cn{_, _, _, _, _, _, _}:
      {==}

def fn.of(+n: V.Cn, +p: Nat, +w: Bool, +ls: Maybe<&2, U32>, +xs: List<&2, C.As>, +h: {Bool.and(Locals.fine(ls, w), Code.valid(xs, n, w, Nat.add(p, Locals.count(ls)))) == True{} : Bool}) ->
  {Vd.Wasm.valid.is_func.of(Outer(n), Some{It.Ty.type(It.Ty{p, w})}, F.Locals.types(ls), C.As.code(xs, Nil{})) == True{} : Bool}:
  +k = Nat.add(p, Locals.count(ls))
  +hc = K.and.r(Locals.fine(ls, w), Code.valid(xs, n, w, k), h)
  +rs = {[It.Width.type(w)] : List<&2, Sx.Wasm.Valtype>}
  %Equal.sym(Bool, Vd.Wasm.valid.is_vals_ok(Vd.Wasm.Ctx.ntypes(Outer(n)), F.Locals.types(ls)), True{}, locals.ok(ls, Vd.Wasm.Ctx.ntypes(Outer(n)))) :
    {Bool.and(_, Vd.Wasm.valid.is_end(Outer(n), Vd.Wasm.valid.go(C.As.code(xs, Nil{}), Vd.Wasm.Ctx.func(Outer(n), rs), Vd.Wasm.Stack{[], False{},
      List.append(&2, Vd.Wasm.Local, Vd.Wasm.valid.locals(List.replicate(Sx.Wasm.Valtype, p, It.Width.type(w)), True{}), Vd.Wasm.valid.locals(F.Locals.types(ls), False{}))}), rs)) == True{} : Bool}
  %Equal.sym(List<&2, Vd.Wasm.Local>, List.append(&2, Vd.Wasm.Local, Vd.Wasm.valid.locals(List.replicate(Sx.Wasm.Valtype, p, It.Width.type(w)), True{}), Vd.Wasm.valid.locals(F.Locals.types(ls), False{})), V.Ls(w, k), locals.all(p, w, ls, K.and.l(Locals.fine(ls, w), Code.valid(xs, n, w, k), h))) :
    {Vd.Wasm.valid.is_end(Outer(n), Vd.Wasm.valid.go(C.As.code(xs, Nil{}), Vd.Wasm.Ctx.func(Outer(n), rs), Vd.Wasm.Stack{[], False{}, _}), rs) == True{} : Bool}
  %Equal.sym(Vd.Wasm.Ctx, Vd.Wasm.Ctx.func(Outer(n), rs), V.Cx(n, w, [rs]), outer.func(n, w)) :
    {Vd.Wasm.valid.is_end(Outer(n), Vd.Wasm.valid.go(C.As.code(xs, Nil{}), _, Vd.Wasm.Stack{[], False{}, V.Ls(w, k)}), rs) == True{} : Bool}
  code.end(T.As.typed(xs, n, w, [[It.Width.type(w)]], Nil{}), xs, n, w, Outer(n), k, K.and.l(T.Ends.one(T.As.typed(xs, n, w, [[It.Width.type(w)]], Nil{}), w), T.As.seen(xs, n, k), hc), K.and.r(T.Ends.one(T.As.typed(xs, n, w, [[It.Width.type(w)]], Nil{}), w), T.As.seen(xs, n, k), hc), {==})

def fn.sig(s: Maybe<&2, It.Ty>, +n: V.Cn, +ls: Maybe<&2, U32>, +xs: List<&2, C.As>, +h: {Sig.valid(s, ls, xs, n) == True{} : Bool}) ->
  {Vd.Wasm.valid.is_func.of(Outer(n), V.Type.of(s), F.Locals.types(ls), C.As.code(xs, Nil{})) == True{} : Bool}:
  match s:
    case Some{It.Ty{+p, +w}}:
      fn.of(n, p, w, ls, xs, h)
    case None{}:
      h

def fns(fs: List<&2, F.Fn>, +n: V.Cn, +h: {Fns.valid(fs, n) == True{} : Bool}) -> {Vd.Wasm.valid.is_funcs(F.Fns.funcs(fs), Outer(n)) == True{} : Bool}:
  match fs:
    case Nil{}:
      {==}
    case Con{F.Fn{+t, +ls, +xs}, +rest}:
      K.and.i(Vd.Wasm.valid.is_func.of(Outer(n), Vd.Wasm.valid.functype(Outer(n), t), F.Locals.types(ls), C.As.code(xs, Nil{})), Vd.Wasm.valid.is_funcs(F.Fns.funcs(rest), Outer(n)),
        (%Equal.sym(Maybe<&2, Sx.Wasm.Functype>, Vd.Wasm.valid.functype(Outer(n), t), V.Type.of(V.Cn.type(n, t)), outer.type(n, t)) : {Vd.Wasm.valid.is_func.of(Outer(n), _, F.Locals.types(ls), C.As.code(xs, Nil{})) == True{} : Bool};
         fn.sig(V.Cn.type(n, t), n, ls, xs, K.and.l(Fn.valid(F.Fn{t, ls, xs}, n), Fns.valid(rest, n), h))
         : {Vd.Wasm.valid.is_func.of(Outer(n), Vd.Wasm.valid.functype(Outer(n), t), F.Locals.types(ls), C.As.code(xs, Nil{})) == True{} : Bool}),
        fns(rest, n, K.and.r(Fn.valid(F.Fn{t, ls, xs}, n), Fns.valid(rest, n), h)))

# Types
# -----

def width.ok(p: Nat, w: Bool, -n: U32) -> {Vd.Wasm.valid.is_vals_ok(n, List.replicate(Sx.Wasm.Valtype, p, It.Width.type(w))) == True{} : Bool}:
  match p w:
    case 0n _:
      {==}
    case 1n+q True{}:
      width.ok(q, True{}, n)
    case 1n+q False{}:
      width.ok(q, False{}, n)

def types(ts: List<&2, It.Ty>, +i: U32) -> {Vd.Wasm.valid.is_types(It.Tys.types(ts), i) == True{} : Bool}:
  match ts:
    case Nil{}:
      {==}
    case Con{It.Ty{+p, +w}, +rest}:
      %Equal.sym(Bool, Vd.Wasm.valid.is_vals_ok(U32.inc(i), List.replicate(Sx.Wasm.Valtype, p, It.Width.type(w))), True{}, width.ok(p, w, U32.inc(i))) :
        {Bool.and(Bool.and(_, Vd.Wasm.valid.is_vals_ok(U32.inc(i), [It.Width.type(w)])), Vd.Wasm.valid.is_types(It.Tys.types(rest), U32.inc(i))) == True{} : Bool}
      %Equal.sym(Bool, Vd.Wasm.valid.is_vals_ok(U32.inc(i), [It.Width.type(w)]), True{}, width.ok(1n, w, U32.inc(i))) :
        {Bool.and(_, Vd.Wasm.valid.is_types(It.Tys.types(rest), U32.inc(i))) == True{} : Bool}
      types(rest, U32.inc(i))

# Globals
# -------

# a constant of 64 bits
def As.is_const(x: C.As) -> Bool:
  match x:
    case C.As.i64{_, _}:
      True{}
    case C.As.ten{_, _}:
      True{}
    case C.As.low{_, _}:
      True{}
    case C.As.four{_}:
      True{}
    case C.As.mask{_}:
      True{}
    case _:
      False{}

# each global starts with one
def Gls.const(gs: List<&2, List<&2, C.As>>) -> Bool:
  match gs:
    case Nil{}:
      True{}
    case Con{Con{x, Nil{}}, rest}:
      As.is_const(x) && Gls.const(rest)
    case _:
      False{}

def global(x: C.As, -c: Vd.Wasm.Ctx, -hs: List<&2, Sx.Wasm.Globaltype>, h: {As.is_const(x) == True{} : Bool}) -> {Vd.Wasm.valid.is_global(c, hs, V.Global(), C.As.code([x], Nil{})) == True{} : Bool}:
  match x:
    case C.As.op{+o}:
      K.ff({Vd.Wasm.valid.is_global(c, hs, V.Global(), C.As.code([C.As.op{o}], Nil{})) == True{} : Bool}, h)
    case C.As.i32{+x}:
      K.ff({Vd.Wasm.valid.is_global(c, hs, V.Global(), C.As.code([C.As.i32{x}], Nil{})) == True{} : Bool}, h)
    case C.As.i64{_, _}:
      {==}
    case C.As.ten{_, _}:
      {==}
    case C.As.low{_, _}:
      {==}
    case C.As.four{_}:
      {==}
    case C.As.mask{_}:
      {==}
    case C.As.get{+i}:
      K.ff({Vd.Wasm.valid.is_global(c, hs, V.Global(), C.As.code([C.As.get{i}], Nil{})) == True{} : Bool}, h)
    case C.As.set{+i}:
      K.ff({Vd.Wasm.valid.is_global(c, hs, V.Global(), C.As.code([C.As.set{i}], Nil{})) == True{} : Bool}, h)
    case C.As.tee{+i}:
      K.ff({Vd.Wasm.valid.is_global(c, hs, V.Global(), C.As.code([C.As.tee{i}], Nil{})) == True{} : Bool}, h)
    case C.As.flo{+o, +i}:
      K.ff({Vd.Wasm.valid.is_global(c, hs, V.Global(), C.As.code([C.As.flo{o, i}], Nil{})) == True{} : Bool}, h)
    case C.As.reg{+i}:
      K.ff({Vd.Wasm.valid.is_global(c, hs, V.Global(), C.As.code([C.As.reg{i}], Nil{})) == True{} : Bool}, h)
    case C.As.reg_set{+i}:
      K.ff({Vd.Wasm.valid.is_global(c, hs, V.Global(), C.As.code([C.As.reg_set{i}], Nil{})) == True{} : Bool}, h)
    case C.As.load{+o}:
      K.ff({Vd.Wasm.valid.is_global(c, hs, V.Global(), C.As.code([C.As.load{o}], Nil{})) == True{} : Bool}, h)
    case C.As.store{+o}:
      K.ff({Vd.Wasm.valid.is_global(c, hs, V.Global(), C.As.code([C.As.store{o}], Nil{})) == True{} : Bool}, h)
    case C.As.load8{}:
      K.ff({Vd.Wasm.valid.is_global(c, hs, V.Global(), C.As.code([C.As.load8{}], Nil{})) == True{} : Bool}, h)
    case C.As.store8{}:
      K.ff({Vd.Wasm.valid.is_global(c, hs, V.Global(), C.As.code([C.As.store8{}], Nil{})) == True{} : Bool}, h)
    case C.As.grow{}:
      K.ff({Vd.Wasm.valid.is_global(c, hs, V.Global(), C.As.code([C.As.grow{}], Nil{})) == True{} : Bool}, h)
    case C.As.far_load{}:
      K.ff({Vd.Wasm.valid.is_global(c, hs, V.Global(), C.As.code([C.As.far_load{}], Nil{})) == True{} : Bool}, h)
    case C.As.far_store{}:
      K.ff({Vd.Wasm.valid.is_global(c, hs, V.Global(), C.As.code([C.As.far_store{}], Nil{})) == True{} : Bool}, h)
    case C.As.far_grow{}:
      K.ff({Vd.Wasm.valid.is_global(c, hs, V.Global(), C.As.code([C.As.far_grow{}], Nil{})) == True{} : Bool}, h)
    case C.As.call{+f}:
      K.ff({Vd.Wasm.valid.is_global(c, hs, V.Global(), C.As.code([C.As.call{f}], Nil{})) == True{} : Bool}, h)
    case C.As.tail{+y, +f}:
      K.ff({Vd.Wasm.valid.is_global(c, hs, V.Global(), C.As.code([C.As.tail{y, f}], Nil{})) == True{} : Bool}, h)
    case C.As.goto{+t}:
      K.ff({Vd.Wasm.valid.is_global(c, hs, V.Global(), C.As.code([C.As.goto{t}], Nil{})) == True{} : Bool}, h)
    case C.As.if{+a, +b}:
      K.ff({Vd.Wasm.valid.is_global(c, hs, V.Global(), C.As.code([C.As.if{a, b}], Nil{})) == True{} : Bool}, h)
    case C.As.when{+a}:
      K.ff({Vd.Wasm.valid.is_global(c, hs, V.Global(), C.As.code([C.As.when{a}], Nil{})) == True{} : Bool}, h)
    case C.As.loop{+a}:
      K.ff({Vd.Wasm.valid.is_global(c, hs, V.Global(), C.As.code([C.As.loop{a}], Nil{})) == True{} : Bool}, h)
    case C.As.br{+d}:
      K.ff({Vd.Wasm.valid.is_global(c, hs, V.Global(), C.As.code([C.As.br{d}], Nil{})) == True{} : Bool}, h)

def globals.rev(gs: List<&2, List<&2, C.As>>, +c: Vd.Wasm.Ctx, +hs: List<&2, Sx.Wasm.Globaltype>, +h: {Gls.const(gs) == True{} : Bool}) -> {Vd.Wasm.valid.globals.rev(It.Gls.globals(gs), c, hs) == True{} : Bool}:
  match gs:
    case Nil{}:
      {==}
    case Con{Con{+x, Nil{}}, +rest}:
      +scope = Sx.Wasm.Global.scope(Sx.Wasm.Globaltype, C.As.code([x], Nil{}), hs)
      K.and.i(Vd.Wasm.valid.is_global(c, scope, V.Global(), C.As.code([x], Nil{})), Vd.Wasm.valid.globals.rev(It.Gls.globals(rest), c, Con{V.Global(), hs}),
        global(x, c, scope, K.and.l(As.is_const(x), Gls.const(rest), h)), globals.rev(rest, c, Con{V.Global(), hs}, K.and.r(As.is_const(x), Gls.const(rest), h)))
    case Con{Nil{}, +rest}:
      K.ff({Vd.Wasm.valid.globals.rev(It.Gls.globals(Con{Nil{}, rest}), c, hs) == True{} : Bool}, h)
    case Con{Con{+x, Con{+y, +zs}}, +rest}:
      K.ff({Vd.Wasm.valid.globals.rev(It.Gls.globals(Con{Con{x, Con{y, zs}}, rest}), c, hs) == True{} : Bool}, h)

def globals(gs: List<&2, List<&2, C.As>>, +c: Vd.Wasm.Ctx, +hs: List<&2, Sx.Wasm.Globaltype>, +h: {Gls.const(gs) == True{} : Bool}) -> {Vd.Wasm.valid.is_globals(It.Gls.globals(gs), c, hs) == True{} : Bool}:
  globals.rev(gs, c, List.reverse(&2, Sx.Wasm.Globaltype, hs), h)

def global.types(gs: List<&2, List<&2, C.As>>) -> {Vd.Wasm.valid.globals(It.Gls.globals(gs)) == List.replicate(Sx.Wasm.Globaltype, List.length(&2, List<&2, C.As>, gs), V.Global()) : List<&2, Sx.Wasm.Globaltype>}:
  match gs:
    case Nil{}:
      {==}
    case Con{+g, +rest}:
      Equal.cong(List<&2, Sx.Wasm.Globaltype>, List<&2, Sx.Wasm.Globaltype>, l => Con{V.Global(), l}, Vd.Wasm.valid.globals(It.Gls.globals(rest)), List.replicate(Sx.Wasm.Globaltype, List.length(&2, List<&2, C.As>, rest), V.Global()), global.types(rest))

# Memory and table
# ----------------

def low.le(+p: U32, +q: U32) -> {Vd.Wasm.valid.is_le64(H.W64(0, p), H.W64(0, q)) == U32.is_le(p, q) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_le(c), Word.cmp(64n, H.W64(0, p), H.W64(0, q)), U32.cmp(p, q), H.cmp(0, p, 0, q))

def mem(+p: U32, h: {U32.is_le(p, 65536) == True{} : Bool}) -> {Vd.Wasm.valid.is_mems([Sc.Mem.of(p), It.Far()]) == True{} : Bool}:
  %Equal.sym(Bool, Vd.Wasm.valid.is_le64(H.W64(0, p), H.W64(0, 65536)), U32.is_le(p, 65536), low.le(p, 65536)) : {Bool.and(_, True{}) == True{} : Bool}
  %Equal.sym(Bool, U32.is_le(p, 65536), True{}, h) : {Bool.and(_, True{}) == True{} : Bool}
  {==}

def ones.most.fin(a: Bool, c: Cmp, h: {Cmp.is_le(c) == True{} : Bool}) -> {Cmp.is_le(Word.cmp.fin(a, True{}, c)) == True{} : Bool}:
  match a c:
    case True{} LT{}:
      {==}
    case True{} EQ{}:
      {==}
    case True{} GT{}:
      h
    case False{} LT{}:
      {==}
    case False{} EQ{}:
      {==}
    case False{} GT{}:
      h

def ones.most(n: Nat, a: Word(n)) -> {Cmp.is_le(Word.cmp(n, a, W.ones(n))) == True{} : Bool}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{b, +t}:
      ones.most.fin(b, Word.cmp(p, t, W.ones(p)), ones.most(p, t))

def most(u: U32) -> {U32.is_le(u, 4294967295) == True{} : Bool}:
  match u:
    case U32{w}:
      ones.most(32n, w)

def table(+n: U32, -c: Vd.Wasm.Ctx) -> {Vd.Wasm.valid.is_tables([Sc.Table.of(n)], c) == True{} : Bool}:
  %Equal.sym(Bool, Vd.Wasm.valid.is_le64(H.W64(0, n), H.W64(0, 4294967295)), U32.is_le(n, 4294967295), low.le(n, 4294967295)) :
    {Bool.and(Bool.and(Bool.and(_, True{}), Vd.Wasm.valid.is_expr(c, [Sx.Wasm.Instr.ref_null{Sx.Wasm.Heaptype.func{}}], Sx.Wasm.Valtype.ref{True{}, Sx.Wasm.Heaptype.func{}})), True{}) == True{} : Bool}
  %Equal.sym(Bool, U32.is_le(n, 4294967295), True{}, most(n)) :
    {Bool.and(Bool.and(Bool.and(_, True{}), Vd.Wasm.valid.is_expr(c, [Sx.Wasm.Instr.ref_null{Sx.Wasm.Heaptype.func{}}], Sx.Wasm.Valtype.ref{True{}, Sx.Wasm.Heaptype.func{}})), True{}) == True{} : Bool}
  {==}

# Elements
# --------

def Funcref() -> Sx.Wasm.Valtype:
  Sx.Wasm.Valtype.ref{False{}, Sx.Wasm.Heaptype.func{}}

# the functions that ref.func may name: those of the element segment, then r
def Refs(p: Nat, +i: Nat, r: List<&2, U32>) -> List<&2, U32>:
  Vd.Wasm.valid.refs.exprs(Dc.Wasm.elem.funcs(M.Upto(p, i)), r)

def has(xs: List<&2, U32>, +x: U32) -> Bool:
  List.contains(~U32, ~U32.is_eq, xs, x)

def has.more(b: Bool, -m: Bool, h: {m == True{} : Bool}) -> {List.any.if(u => m, b) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      h

def u32.same(u: U32) -> {U32.is_eq(u, u) == True{} : Bool}:
  match u:
    case U32{+w}:
      Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(32n, w, w), EQ{}, W.cmp.same(32n, w))

def refs.has(p: Nat, +i: Nat, d: Nat, +r: List<&2, U32>, h: {Nat.is_lt(d, p) == True{} : Bool}) -> {has(Refs(p, i, r), U32.from_nat(Nat.add(d, i))) == True{} : Bool}:
  match p d:
    case 0n +d0:
      K.lt.zero({has(Refs(0n, i, r), U32.from_nat(Nat.add(d0, i))) == True{} : Bool}, d0, h)
    case 1n++q 0n:
      Equal.cong(Bool, Bool, b => List.any.if(u => has(Refs(q, 1n+i, r), U32.from_nat(i)), b), U32.is_eq(U32.from_nat(i), U32.from_nat(i)), True{}, u32.same(U32.from_nat(i)))
    case 1n++q 1n++e:
      has.more(U32.is_eq(U32.from_nat(i), U32.from_nat(1n+Nat.add(e, i))), has(Refs(q, 1n+i, r), U32.from_nat(1n+Nat.add(e, i))),
        (%K.add.succ(e, i) : {has(Refs(q, 1n+i, r), U32.from_nat(_)) == True{} : Bool}; refs.has(q, 1n+i, e, r, h) : {has(Refs(q, 1n+i, r), U32.from_nat(1n+Nat.add(e, i))) == True{} : Bool}))

def get.has(xs: List<&2, U32>, i: Nat, h: {Nat.is_lt(i, List.length(&2, U32, xs)) == True{} : Bool}) -> {List.get(&2, U32, xs, i) == Some{K.Maybe.or_else(U32, List.get(&2, U32, xs, i), 0)} : Maybe<&2, U32>}:
  match xs i:
    case Nil{} +i0:
      K.lt.zero({None{} == Some{0} : Maybe<&2, U32>}, i0, h)
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+p:
      get.has(rest, p, h)

# an element: a reference to the function y
def ref(n: V.Cn, +y: U32, -x: U32, hr: {has(Vd.Wasm.Ctx.refs(Outer(n)), y) == True{} : Bool}, hf: {Vd.Wasm.at(U32, Vd.Wasm.Ctx.funcs(Outer(n)), y) == Some{x} : Maybe<&2, U32>}) ->
  {Vd.Wasm.valid.is_expr(Outer(n), [Sx.Wasm.Instr.ref_func{y}], Funcref()) == True{} : Bool}:
  match n:
    case V.Cn{+ts, +canon, +fs, +tl, +ml, +g, +refs}:
      +c = Outer(V.Cn{ts, canon, fs, tl, ml, g, refs})
      %Equal.sym(Bool, has(refs, y), True{}, hr) :
        {Vd.Wasm.valid.is_end(c, Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.apply(c, Vd.Wasm.valid.ref_func.of(_, Vd.Wasm.at(U32, fs, y)), Vd.Wasm.Stack{[], False{}, []}), e => Some{e}), [Funcref()]) == True{} : Bool}
      %Equal.sym(Maybe<&2, U32>, Vd.Wasm.at(U32, fs, y), Some{x}, hf) :
        {Vd.Wasm.valid.is_end(c, Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.apply(c, Vd.Wasm.valid.ref_func.of(True{}, _), Vd.Wasm.Stack{[], False{}, []}), e => Some{e}), [Funcref()]) == True{} : Bool}
      {==}

def lt.sum(+p: Nat, +i: Nat) -> {Nat.is_lt(i, 1n+Nat.add(p, i)) == True{} : Bool}:
  %K.add.comm(i, p) : {Nat.is_lt(i, 1n+_) == True{} : Bool}
  K.le.lt(i, 1n+Nat.add(i, p), K.le.add(i, p))

def outer.refs(n: V.Cn) -> List<&2, U32>:
  Vd.Wasm.Ctx.refs(Outer(n))

def outer.fs(n: V.Cn) -> List<&2, U32>:
  Vd.Wasm.Ctx.funcs(Outer(n))

# the element i of the m that there are, when 1 + q + i == m
def upto.lt(+q: Nat, +i: Nat, +m: Nat, e: {1n+Nat.add(q, i) == m : Nat}) -> {Nat.is_lt(i, m) == True{} : Bool}:
  %e : {Nat.is_lt(i, _) == True{} : Bool}
  lt.sum(q, i)

def upto.ref(+i: Nat, +m: Nat, +n: V.Cn, +r: List<&2, U32>, +hr: {outer.refs(n) == Refs(m, 0n, r) : List<&2, U32>}, h: {Nat.is_lt(i, m) == True{} : Bool}) -> {has(outer.refs(n), U32.from_nat(i)) == True{} : Bool}:
  %Equal.sym(List<&2, U32>, outer.refs(n), Refs(m, 0n, r), hr) : {has(_, U32.from_nat(i)) == True{} : Bool}
  %K.add.zero(i) : {has(Refs(m, 0n, r), U32.from_nat(_)) == True{} : Bool}
  refs.has(m, 0n, i, r, h)

def func.at(+i: Nat, +m: Nat, +fs: List<&2, U32>, +hf: {List.length(&2, U32, fs) == m : Nat}, +hm: {N.fits(32n, m) == True{} : Bool}, +h: {Nat.is_lt(i, m) == True{} : Bool}) ->
  {Vd.Wasm.at(U32, fs, U32.from_nat(i)) == Some{K.Maybe.or_else(U32, List.get(&2, U32, fs, i), 0)} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Vd.Wasm.at(U32, fs, U32.from_nat(i)), List.get(&2, U32, fs, i), Some{K.Maybe.or_else(U32, List.get(&2, U32, fs, i), 0)},
    I.vat(U32, fs, i, N.fits.le(32n, i, m, K.le.trans(i, 1n+i, m, K.le.succ(i, i, K.le.refl(i)), K.lt.le(i, m, h)), hm)),
    get.has(fs, i, (%Equal.sym(Nat, List.length(&2, U32, fs), m, hf) : {Nat.is_lt(i, _) == True{} : Bool}; h : {Nat.is_lt(i, List.length(&2, U32, fs)) == True{} : Bool})))

# the elements i to i + p of the m that there are
def exprs(p: Nat, +i: Nat, +m: Nat, +n: V.Cn, +r: List<&2, U32>, +e: {Nat.add(p, i) == m : Nat}, +hr: {outer.refs(n) == Refs(m, 0n, r) : List<&2, U32>},
  +hf: {List.length(&2, U32, outer.fs(n)) == m : Nat}, +hm: {N.fits(32n, m) == True{} : Bool}) -> {Vd.Wasm.valid.is_exprs(Dc.Wasm.elem.funcs(M.Upto(p, i)), Outer(n), Funcref()) == True{} : Bool}:
  match p:
    case 0n:
      {==}
    case 1n++q:
      K.and.i(Vd.Wasm.valid.is_expr(Outer(n), [Sx.Wasm.Instr.ref_func{U32.from_nat(i)}], Funcref()), Vd.Wasm.valid.is_exprs(Dc.Wasm.elem.funcs(M.Upto(q, 1n+i)), Outer(n), Funcref()),
        ref(n, U32.from_nat(i), K.Maybe.or_else(U32, List.get(&2, U32, outer.fs(n), i), 0), upto.ref(i, m, n, r, hr, upto.lt(q, i, m, e)), func.at(i, m, outer.fs(n), hf, hm, upto.lt(q, i, m, e))),
        exprs(q, 1n+i, m, n, r, (%Equal.sym(Nat, Nat.add(q, 1n+i), 1n+Nat.add(q, i), K.add.succ(q, i)) : {_ == m : Nat}; e : {Nat.add(q, 1n+i) == m : Nat}), hr, hf, hm))

def elem.mode(n: V.Cn) -> {Vd.Wasm.valid.is_elem.mode(Outer(n), Sc.start(), Funcref()) == True{} : Bool}:
  match n:
    case V.Cn{_, _, _, _, _, _, _}:
      {==}

def elems(+m: Nat, +n: V.Cn, +r: List<&2, U32>, +hr: {outer.refs(n) == Refs(m, 0n, r) : List<&2, U32>}, +hf: {List.length(&2, U32, outer.fs(n)) == m : Nat}, +hm: {N.fits(32n, m) == True{} : Bool}) ->
  {Vd.Wasm.valid.is_elems([Sc.Elem.of(M.Upto(m, 0n))], Outer(n)) == True{} : Bool}:
  %Equal.sym(Bool, Vd.Wasm.valid.is_exprs(Dc.Wasm.elem.funcs(M.Upto(m, 0n)), Outer(n), Funcref()), True{}, exprs(m, 0n, m, n, r, K.add.zero(m), hr, hf, hm)) :
    {Bool.and(Bool.and(Bool.and(True{}, _), Vd.Wasm.valid.is_elem.mode(Outer(n), Sc.start(), Funcref())), True{}) == True{} : Bool}
  %Equal.sym(Bool, Vd.Wasm.valid.is_elem.mode(Outer(n), Sc.start(), Funcref()), True{}, elem.mode(n)) : {Bool.and(_, True{}) == True{} : Bool}
  {==}

# Exports
# -------

# one of the two memories, or one of the m functions
def Xp.has(mem: Bool, +x: U32, m: Nat) -> Bool:
  match mem:
    case True{}:
      U32.is_zero(x) || U32.is_zero(U32.sub(x, 1))
    case False{}:
      Nat.is_lt(U32.to_nat(x), m)

# each export is of something, and has its own name
def Xps.valid(xs: List<&2, It.Xp>, +m: Nat) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{It.Xp{nm, mem, x}, +rest}:
      Xp.has(mem, x, m) && (Vd.Wasm.valid.is_new(nm, It.Xps.exports(rest)) && Xps.valid(rest, m))

def export.if(z: Bool, y: Bool, x: Sx.Wasm.Memtype, h: {Bool.or(z, y) == True{} : Bool}) ->
  {Maybe.is_some(&2, Sx.Wasm.Addrtype, Vd.Wasm.valid.mem.of(Vd.Wasm.at.if(Sx.Wasm.Memtype, z, x, u => Vd.Wasm.at.if(Sx.Wasm.Memtype, y, It.Far(), v => None{})))) == True{} : Bool}:
  match z y x:
    case True{} _ Sx.Wasm.Memtype{_, _}:
      {==}
    case False{} True{} Sx.Wasm.Memtype{_, _}:
      {==}
    case False{} False{} Sx.Wasm.Memtype{_, _}:
      K.ff({False{} == True{} : Bool}, h)

def export.of(mem: Bool, +n: V.Cn, +x: U32, +m: Nat, +hf: {List.length(&2, U32, outer.fs(n)) == m : Nat}, h: {Xp.has(mem, x, m) == True{} : Bool}) -> {Vd.Wasm.valid.is_externidx(Outer(n), It.Kind.of(mem, x)) == True{} : Bool}:
  match mem n:
    case True{} V.Cn{+ts, +canon, +fs, +tl, +ml, +g, +refs}:
      export.if(U32.is_zero(x), U32.is_zero(U32.sub(x, 1)), Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i32{}, ml}, h)
    case False{} V.Cn{+ts, +canon, +fs, +tl, +ml, +g, +refs}:
      %U321.back(x) : {Maybe.is_some(&2, U32, Vd.Wasm.at(U32, fs, _)) == True{} : Bool}
      %Equal.sym(Maybe<&2, U32>, Vd.Wasm.at(U32, fs, U32.from_nat(U32.to_nat(x))), List.get(&2, U32, fs, U32.to_nat(x)), I.vat(U32, fs, U32.to_nat(x), Dou.fits.u32(x))) : {Maybe.is_some(&2, U32, _) == True{} : Bool}
      %Equal.sym(Maybe<&2, U32>, List.get(&2, U32, fs, U32.to_nat(x)), Some{K.Maybe.or_else(U32, List.get(&2, U32, fs, U32.to_nat(x)), 0)},
        get.has(fs, U32.to_nat(x), (%Equal.sym(Nat, List.length(&2, U32, fs), m, hf) : {Nat.is_lt(U32.to_nat(x), _) == True{} : Bool}; h : {Nat.is_lt(U32.to_nat(x), List.length(&2, U32, fs)) == True{} : Bool}))) : {Maybe.is_some(&2, U32, _) == True{} : Bool}
      {==}

def exports(xs: List<&2, It.Xp>, +n: V.Cn, +m: Nat, +hf: {List.length(&2, U32, outer.fs(n)) == m : Nat}, +h: {Xps.valid(xs, m) == True{} : Bool}) -> {Vd.Wasm.valid.is_exports(It.Xps.exports(xs), Outer(n)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{It.Xp{+nm, +mem, +x}, +rest}:
      +new = Vd.Wasm.valid.is_new(nm, It.Xps.exports(rest))
      +h2 = K.and.r(Xp.has(mem, x, m), Bool.and(new, Xps.valid(rest, m)), h)
      K.and.i(Bool.and(Vd.Wasm.valid.is_externidx(Outer(n), It.Kind.of(mem, x)), new), Vd.Wasm.valid.is_exports(It.Xps.exports(rest), Outer(n)),
        K.and.i(Vd.Wasm.valid.is_externidx(Outer(n), It.Kind.of(mem, x)), new, export.of(mem, n, x, m, hf, K.and.l(Xp.has(mem, x, m), Bool.and(new, Xps.valid(rest, m)), h)), K.and.l(new, Xps.valid(rest, m), h2)),
        exports(rest, n, m, hf, K.and.r(new, Xps.valid(rest, m), h2)))

# The module
# ----------

# what the validator knows of the module of m
def Mod.cn(m: M.Mod) -> V.Cn:
  match m:
    case M.Mod{+ts, +fs, pages, gs, xs, _}:
      +n = List.length(&2, F.Fn, fs)
      V.Cn{ts, Vd.Wasm.valid.canon(It.Tys.types(ts), It.Tys.types(ts), [], 0), F.Fns.types(fs), Sx.Wasm.Limits{H.W64(0, U32.from_nat(n)), None{}}, Sx.Wasm.Limits{H.W64(0, pages), None{}},
        List.length(&2, List<&2, C.As>, gs), Refs(n, 0n, Vd.Wasm.valid.refs.exports(It.Xps.exports(xs)))}

def Mod.valid(+m: M.Mod) -> Bool:
  match m:
    case M.Mod{+ts, +fs, +pages, +gs, +xs, +ns}:
      Fns.valid(fs, Mod.cn(M.Mod{ts, fs, pages, gs, xs, ns})) && (Gls.const(gs) && (U32.is_le(pages, 65536) && Xps.valid(xs, List.length(&2, F.Fn, fs))))

def funcs.types(fs: List<&2, F.Fn>) -> {Vd.Wasm.valid.funcs(F.Fns.funcs(fs)) == F.Fns.types(fs) : List<&2, U32>}:
  match fs:
    case Nil{}:
      {==}
    case Con{F.Fn{+t, _, _}, +rest}:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{t, l}, Vd.Wasm.valid.funcs(F.Fns.funcs(rest)), F.Fns.types(rest), funcs.types(rest))

# a constant names no function
def const.refs(x: C.As, -r: List<&2, U32>, h: {As.is_const(x) == True{} : Bool}) -> {Vd.Wasm.valid.refs.expr(C.As.code([x], Nil{}), r) == r : List<&2, U32>}:
  match x:
    case C.As.op{+o}:
      K.ff({Vd.Wasm.valid.refs.expr(C.As.code([C.As.op{o}], Nil{}), r) == r : List<&2, U32>}, h)
    case C.As.i32{+x}:
      K.ff({Vd.Wasm.valid.refs.expr(C.As.code([C.As.i32{x}], Nil{}), r) == r : List<&2, U32>}, h)
    case C.As.i64{_, _}:
      {==}
    case C.As.ten{_, _}:
      {==}
    case C.As.low{_, _}:
      {==}
    case C.As.four{_}:
      {==}
    case C.As.mask{_}:
      {==}
    case C.As.get{+i}:
      K.ff({Vd.Wasm.valid.refs.expr(C.As.code([C.As.get{i}], Nil{}), r) == r : List<&2, U32>}, h)
    case C.As.set{+i}:
      K.ff({Vd.Wasm.valid.refs.expr(C.As.code([C.As.set{i}], Nil{}), r) == r : List<&2, U32>}, h)
    case C.As.tee{+i}:
      K.ff({Vd.Wasm.valid.refs.expr(C.As.code([C.As.tee{i}], Nil{}), r) == r : List<&2, U32>}, h)
    case C.As.flo{+o, +i}:
      K.ff({Vd.Wasm.valid.refs.expr(C.As.code([C.As.flo{o, i}], Nil{}), r) == r : List<&2, U32>}, h)
    case C.As.reg{+i}:
      K.ff({Vd.Wasm.valid.refs.expr(C.As.code([C.As.reg{i}], Nil{}), r) == r : List<&2, U32>}, h)
    case C.As.reg_set{+i}:
      K.ff({Vd.Wasm.valid.refs.expr(C.As.code([C.As.reg_set{i}], Nil{}), r) == r : List<&2, U32>}, h)
    case C.As.load{+o}:
      K.ff({Vd.Wasm.valid.refs.expr(C.As.code([C.As.load{o}], Nil{}), r) == r : List<&2, U32>}, h)
    case C.As.store{+o}:
      K.ff({Vd.Wasm.valid.refs.expr(C.As.code([C.As.store{o}], Nil{}), r) == r : List<&2, U32>}, h)
    case C.As.load8{}:
      K.ff({Vd.Wasm.valid.refs.expr(C.As.code([C.As.load8{}], Nil{}), r) == r : List<&2, U32>}, h)
    case C.As.store8{}:
      K.ff({Vd.Wasm.valid.refs.expr(C.As.code([C.As.store8{}], Nil{}), r) == r : List<&2, U32>}, h)
    case C.As.grow{}:
      K.ff({Vd.Wasm.valid.refs.expr(C.As.code([C.As.grow{}], Nil{}), r) == r : List<&2, U32>}, h)
    case C.As.far_load{}:
      K.ff({Vd.Wasm.valid.refs.expr(C.As.code([C.As.far_load{}], Nil{}), r) == r : List<&2, U32>}, h)
    case C.As.far_store{}:
      K.ff({Vd.Wasm.valid.refs.expr(C.As.code([C.As.far_store{}], Nil{}), r) == r : List<&2, U32>}, h)
    case C.As.far_grow{}:
      K.ff({Vd.Wasm.valid.refs.expr(C.As.code([C.As.far_grow{}], Nil{}), r) == r : List<&2, U32>}, h)
    case C.As.call{+f}:
      K.ff({Vd.Wasm.valid.refs.expr(C.As.code([C.As.call{f}], Nil{}), r) == r : List<&2, U32>}, h)
    case C.As.tail{+y, +f}:
      K.ff({Vd.Wasm.valid.refs.expr(C.As.code([C.As.tail{y, f}], Nil{}), r) == r : List<&2, U32>}, h)
    case C.As.goto{+t}:
      K.ff({Vd.Wasm.valid.refs.expr(C.As.code([C.As.goto{t}], Nil{}), r) == r : List<&2, U32>}, h)
    case C.As.if{+a, +b}:
      K.ff({Vd.Wasm.valid.refs.expr(C.As.code([C.As.if{a, b}], Nil{}), r) == r : List<&2, U32>}, h)
    case C.As.when{+a}:
      K.ff({Vd.Wasm.valid.refs.expr(C.As.code([C.As.when{a}], Nil{}), r) == r : List<&2, U32>}, h)
    case C.As.loop{+a}:
      K.ff({Vd.Wasm.valid.refs.expr(C.As.code([C.As.loop{a}], Nil{}), r) == r : List<&2, U32>}, h)
    case C.As.br{+d}:
      K.ff({Vd.Wasm.valid.refs.expr(C.As.code([C.As.br{d}], Nil{}), r) == r : List<&2, U32>}, h)

def global.refs(gs: List<&2, List<&2, C.As>>, +r: List<&2, U32>, +h: {Gls.const(gs) == True{} : Bool}) -> {Vd.Wasm.valid.refs.globals(It.Gls.globals(gs), r) == r : List<&2, U32>}:
  match gs:
    case Nil{}:
      {==}
    case Con{Con{+x, Nil{}}, +rest}:
      Equal.trans(List<&2, U32>, Vd.Wasm.valid.refs.expr(C.As.code([x], Nil{}), Vd.Wasm.valid.refs.globals(It.Gls.globals(rest), r)), Vd.Wasm.valid.refs.globals(It.Gls.globals(rest), r), r,
        const.refs(x, Vd.Wasm.valid.refs.globals(It.Gls.globals(rest), r), K.and.l(As.is_const(x), Gls.const(rest), h)), global.refs(rest, r, K.and.r(As.is_const(x), Gls.const(rest), h)))
    case Con{Nil{}, +rest}:
      K.ff({Vd.Wasm.valid.refs.globals(It.Gls.globals(Con{Nil{}, rest}), r) == r : List<&2, U32>}, h)
    case Con{Con{+x, Con{+y, +zs}}, +rest}:
      K.ff({Vd.Wasm.valid.refs.globals(It.Gls.globals(Con{Con{x, Con{y, zs}}, rest}), r) == r : List<&2, U32>}, h)

# the checks of a module, in the context c
def Whole(+c: Vd.Wasm.Ctx, types: List<&2, Sx.Wasm.Functype>, funcs: List<&2, Sx.Wasm.Func>, tables: List<&2, Sx.Wasm.Table>, mems: List<&2, Sx.Wasm.Memtype>, globals: List<&2, Sx.Wasm.Global>,
  elems: List<&2, Sx.Wasm.Elem>, exports: List<&2, Sx.Wasm.Export>) -> Bool:
  Vd.Wasm.valid.is_types(types, 0) && Vd.Wasm.valid.is_tags(Nil{}, c) && Vd.Wasm.valid.is_globals(globals, c, []) &&
    Vd.Wasm.valid.is_mems(mems) && Vd.Wasm.valid.is_tables(tables, Vd.Wasm.Ctx.with_globals(c, [])) &&
    Vd.Wasm.valid.is_funcs(funcs, c) && Vd.Wasm.valid.is_datas(Nil{}, c) && Vd.Wasm.valid.is_elems(elems, c) &&
    Vd.Wasm.valid.is_start(c, None{}) && Vd.Wasm.valid.is_exports(exports, c)

def and7(-a: Bool, -b: Bool, -c: Bool, -d: Bool, -e: Bool, -f: Bool, -g: Bool, ha: {a == True{} : Bool}, hb: {b == True{} : Bool}, hc: {c == True{} : Bool}, hd: {d == True{} : Bool}, he: {e == True{} : Bool}, hf: {f == True{} : Bool}, hg: {g == True{} : Bool}) ->
  {(a && True{} && b && c && d && e && True{} && f && True{} && g) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, ha) : {(_ && True{} && b && c && d && e && True{} && f && True{} && g) == True{} : Bool}
  %Equal.sym(Bool, b, True{}, hb) : {(_ && c && d && e && True{} && f && True{} && g) == True{} : Bool}
  %Equal.sym(Bool, c, True{}, hc) : {(_ && d && e && True{} && f && True{} && g) == True{} : Bool}
  %Equal.sym(Bool, d, True{}, hd) : {(_ && e && True{} && f && True{} && g) == True{} : Bool}
  %Equal.sym(Bool, e, True{}, he) : {(_ && True{} && f && True{} && g) == True{} : Bool}
  %Equal.sym(Bool, f, True{}, hf) : {(_ && True{} && g) == True{} : Bool}
  hg

# the context that the validator makes, from the lists of the module
def Made(+ts: List<&2, Sx.Wasm.Functype>, fs: List<&2, U32>, tabs: List<&2, Sx.Wasm.Table>, mems: List<&2, Sx.Wasm.Memtype>, gs: List<&2, Sx.Wasm.Globaltype>, refs: List<&2, U32>, els: List<&2, Sx.Wasm.Elem>) -> Vd.Wasm.Ctx:
  Vd.Wasm.Ctx{ts, Vd.Wasm.valid.canon(ts, ts, [], 0), fs, Vd.Wasm.valid.tables(tabs), mems, gs, Nil{}, Vd.Wasm.valid.elems(els), Vd.Wasm.valid.count(Sx.Wasm.Data, Nil{}), refs, [], []}

def made(+ts: List<&2, It.Ty>, +fs: List<&2, F.Fn>, +pages: U32, +gs: List<&2, List<&2, C.As>>, +xs: List<&2, It.Xp>, -ns: Maybe<&2, List<&2, Word(8n)>>, +h: {Gls.const(gs) == True{} : Bool}) ->
  {Made(It.Tys.types(ts), Vd.Wasm.valid.funcs(F.Fns.funcs(fs)), [Sc.Table.of(U32.from_nat(List.length(&2, F.Fn, fs)))], [Sc.Mem.of(pages), It.Far()], Vd.Wasm.valid.globals(It.Gls.globals(gs)),
    Vd.Wasm.valid.refs.globals(It.Gls.globals(gs), Refs(List.length(&2, F.Fn, fs), 0n, Vd.Wasm.valid.refs.exports(It.Xps.exports(xs)))), [Sc.Elem.of(M.Upto(List.length(&2, F.Fn, fs), 0n))]) ==
    Outer(Mod.cn(M.Mod{ts, fs, pages, gs, xs, ns})) : Vd.Wasm.Ctx}:
  +n = List.length(&2, F.Fn, fs)
  +r = Refs(n, 0n, Vd.Wasm.valid.refs.exports(It.Xps.exports(xs)))
  %Equal.sym(List<&2, U32>, Vd.Wasm.valid.funcs(F.Fns.funcs(fs)), F.Fns.types(fs), funcs.types(fs)) :
    {Made(It.Tys.types(ts), _, [Sc.Table.of(U32.from_nat(n))], [Sc.Mem.of(pages), It.Far()], Vd.Wasm.valid.globals(It.Gls.globals(gs)), Vd.Wasm.valid.refs.globals(It.Gls.globals(gs), r), [Sc.Elem.of(M.Upto(n, 0n))]) ==
      Outer(Mod.cn(M.Mod{ts, fs, pages, gs, xs, ns})) : Vd.Wasm.Ctx}
  %Equal.sym(List<&2, Sx.Wasm.Globaltype>, Vd.Wasm.valid.globals(It.Gls.globals(gs)), List.replicate(Sx.Wasm.Globaltype, List.length(&2, List<&2, C.As>, gs), V.Global()), global.types(gs)) :
    {Made(It.Tys.types(ts), F.Fns.types(fs), [Sc.Table.of(U32.from_nat(n))], [Sc.Mem.of(pages), It.Far()], _, Vd.Wasm.valid.refs.globals(It.Gls.globals(gs), r), [Sc.Elem.of(M.Upto(n, 0n))]) ==
      Outer(Mod.cn(M.Mod{ts, fs, pages, gs, xs, ns})) : Vd.Wasm.Ctx}
  %Equal.sym(List<&2, U32>, Vd.Wasm.valid.refs.globals(It.Gls.globals(gs), r), r, global.refs(gs, r, h)) :
    {Made(It.Tys.types(ts), F.Fns.types(fs), [Sc.Table.of(U32.from_nat(n))], [Sc.Mem.of(pages), It.Far()], List.replicate(Sx.Wasm.Globaltype, List.length(&2, List<&2, C.As>, gs), V.Global()), _, [Sc.Elem.of(M.Upto(n, 0n))]) ==
      Outer(Mod.cn(M.Mod{ts, fs, pages, gs, xs, ns})) : Vd.Wasm.Ctx}
  {==}

def Mod.fs(m: M.Mod) -> List<&2, F.Fn>:
  match m:
    case M.Mod{_, fs, _, _, _, _}:
      fs

# the module of m is valid
def valid(m: M.Mod, +h: {Mod.valid(m) == True{} : Bool}, +e: {N.fits(32n, List.length(&2, F.Fn, Mod.fs(m))) == True{} : Bool}) -> {Vd.Wasm.valid.module(M.Mod.module(m)) == True{} : Bool}:
  match m:
    case M.Mod{+ts, +fs, +pages, +gs, +xs, +ns}:
      +n = List.length(&2, F.Fn, fs)
      +cn = Mod.cn(M.Mod{ts, fs, pages, gs, xs, ns})
      +h1 = K.and.l(Fns.valid(fs, cn), Bool.and(Gls.const(gs), Bool.and(U32.is_le(pages, 65536), Xps.valid(xs, n))), h)
      +h2 = K.and.r(Fns.valid(fs, cn), Bool.and(Gls.const(gs), Bool.and(U32.is_le(pages, 65536), Xps.valid(xs, n))), h)
      +h3 = K.and.r(Gls.const(gs), Bool.and(U32.is_le(pages, 65536), Xps.valid(xs, n)), h2)
      +hg = K.and.l(Gls.const(gs), Bool.and(U32.is_le(pages, 65536), Xps.valid(xs, n)), h2)
      +r = Vd.Wasm.valid.refs.exports(It.Xps.exports(xs))
      +hl = M.types.len(fs)
      Equal.trans(Bool, Vd.Wasm.valid.module(M.Mod.module(M.Mod{ts, fs, pages, gs, xs, ns})),
        Whole(Outer(cn), It.Tys.types(ts), F.Fns.funcs(fs), [Sc.Table.of(U32.from_nat(n))], [Sc.Mem.of(pages), It.Far()], It.Gls.globals(gs), [Sc.Elem.of(M.Upto(n, 0n))], It.Xps.exports(xs)), True{},
        Equal.cong(Vd.Wasm.Ctx, Bool, c => Whole(c, It.Tys.types(ts), F.Fns.funcs(fs), [Sc.Table.of(U32.from_nat(n))], [Sc.Mem.of(pages), It.Far()], It.Gls.globals(gs), [Sc.Elem.of(M.Upto(n, 0n))], It.Xps.exports(xs)),
          Made(It.Tys.types(ts), Vd.Wasm.valid.funcs(F.Fns.funcs(fs)), [Sc.Table.of(U32.from_nat(n))], [Sc.Mem.of(pages), It.Far()], Vd.Wasm.valid.globals(It.Gls.globals(gs)),
            Vd.Wasm.valid.refs.globals(It.Gls.globals(gs), Refs(n, 0n, r)), [Sc.Elem.of(M.Upto(n, 0n))]), Outer(cn), made(ts, fs, pages, gs, xs, ns, hg)),
        and7(Vd.Wasm.valid.is_types(It.Tys.types(ts), 0), Vd.Wasm.valid.is_globals(It.Gls.globals(gs), Outer(cn), []), Vd.Wasm.valid.is_mems([Sc.Mem.of(pages), It.Far()]),
          Vd.Wasm.valid.is_tables([Sc.Table.of(U32.from_nat(n))], Vd.Wasm.Ctx.with_globals(Outer(cn), [])), Vd.Wasm.valid.is_funcs(F.Fns.funcs(fs), Outer(cn)), Vd.Wasm.valid.is_elems([Sc.Elem.of(M.Upto(n, 0n))], Outer(cn)),
          Vd.Wasm.valid.is_exports(It.Xps.exports(xs), Outer(cn)),
          types(ts, 0), globals(gs, Outer(cn), [], hg), mem(pages, K.and.l(U32.is_le(pages, 65536), Xps.valid(xs, n), h3)), table(U32.from_nat(n), Vd.Wasm.Ctx.with_globals(Outer(cn), [])),
          fns(fs, cn, h1), elems(n, cn, r, {==}, hl, e), exports(xs, cn, n, hl, K.and.r(U32.is_le(pages, 65536), Xps.valid(xs, n), h3))))
