# Facts about Wasm: a valid module
# ================================
#
# The module of m is valid when Mod.valid(m) holds (valid): each function passes
# the check of typed.bend, each global starts with a constant, the memory has at
# most 2^16 pages, and what the exports name exists.

import Base
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Wasm/shared/decode.bend as Dc
import ../../../../Wasm/shared/valid.bend as Vd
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
import ../../../../Shared/proofs/split.bend as By

# Functions
# ---------

# outside of all functions
def is_end.go(c: Vd.Wasm.Ctx, xs: List<&2, C.As>, n: V.Cn, +w: Bool, k: Nat) -> Bool:
  Vd.Wasm.valid.is_end(c, V.go(C.As.code(xs, Nil{}), n, w, [[It.Width.type(w)]], V.St(w, Nil{}, k)), [It.Width.type(w)])

def expr.code(x: C.As, r: List<&2, U32>) -> List<&2, U32>:
  Vd.Wasm.valid.refs.expr(C.As.code([x], Nil{}), r)

def ff.Yes(-c: Vd.Wasm.Ctx, -hs: List<&2, Sx.Wasm.Globaltype>, -x: C.As, h: {False{} == True{} : Bool}) -> K.Yes(Vd.Wasm.valid.is_global(c, hs, V.Global(), C.As.code([x], Nil{}))):
  K.ff(K.Yes(Vd.Wasm.valid.is_global(c, hs, V.Global(), C.As.code([x], Nil{}))), h)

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
      %rep.add(A, p, m, x) : {Con{x, List.append(&2, A, List.replicate(A, p, x), List.replicate(A, m, x))} == Con{x, _} : List<&2, A>}
      {==}

def locals.par(p: Nat, +w: Bool) -> {Vd.Wasm.valid.locals(It.replicate.of2(p, w), True{}) == V.Ls(w, p) : List<&2, Vd.Wasm.Local>}:
  match p:
    case 0n:
      {==}
    case 1n++q:
      %locals.par(q, w) : {Con{V.Local(w), Vd.Wasm.valid.locals(It.replicate.of2(q, w), True{})} == Con{V.Local(w), _} : List<&2, Vd.Wasm.Local>}
      {==}

def locals.own(p: Nat) -> {Vd.Wasm.valid.locals(List.replicate(Sx.Wasm.Valtype, p, C.i64()), False{}) == V.Ls(True{}, p) : List<&2, Vd.Wasm.Local>}:
  match p:
    case 0n:
      {==}
    case 1n++q:
      %locals.own(q) : {Con{V.Local(True{}), Vd.Wasm.valid.locals(List.replicate(Sx.Wasm.Valtype, q, C.i64()), False{})} == Con{V.Local(True{}), _} : List<&2, Vd.Wasm.Local>}
      {==}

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

def locals.all(+p: Nat, w: Bool, ls: Maybe<&2, U32>, h: K.Yes(Locals.fine(ls, w))) ->
  {List.append(&2, Vd.Wasm.Local, Vd.Wasm.valid.locals(It.replicate.of2(p, w), True{}), Vd.Wasm.valid.locals(F.Locals.types(ls), False{})) == V.Ls(w, Nat.add(p, Locals.count(ls))) : List<&2, Vd.Wasm.Local>}:
  match w ls:
    case +w0 None{}:
      %Equal.sym(List<&2, Vd.Wasm.Local>, Vd.Wasm.valid.locals(It.replicate.of2(p, w0), True{}), V.Ls(w0, p), locals.par(p, w0)) :
        {List.append(&2, Vd.Wasm.Local, _, Nil{}) == V.Ls(w0, Nat.add(p, 0n)) : List<&2, Vd.Wasm.Local>}
      %Equal.sym(Nat, Nat.add(p, 0n), p, K.add.zero(p)) : {List.append(&2, Vd.Wasm.Local, V.Ls(w0, p), Nil{}) == V.Ls(w0, _) : List<&2, Vd.Wasm.Local>}
      K.app.nil(Vd.Wasm.Local, V.Ls(w0, p))
    case True{} Some{+n}:
      -t1 = V.Ls(w, Nat.add(p, U32.to_nat(n)))
      %Equal.sym(List<&2, Vd.Wasm.Local>, Vd.Wasm.valid.locals(It.replicate.of2(p, w), w), V.Ls(w, p), locals.par(p, w)) :
        {List.append(&2, Vd.Wasm.Local, _, Vd.Wasm.valid.locals(F.Locals.types(ls), False{})) == t1 : List<&2, Vd.Wasm.Local>}
      %Equal.sym(List<&2, Sx.Wasm.Valtype>, F.Locals.types(ls), C.replicate.of2(n), K.app.nil(Sx.Wasm.Valtype, C.replicate.of2(n))) :
        {List.append(&2, Vd.Wasm.Local, V.Ls(w, p), Vd.Wasm.valid.locals(_, False{})) == t1 : List<&2, Vd.Wasm.Local>}
      %Equal.sym(List<&2, Vd.Wasm.Local>, Vd.Wasm.valid.locals(C.replicate.of2(n), False{}), V.Ls(w, U32.to_nat(n)), locals.own(U32.to_nat(n))) :
        {List.append(&2, Vd.Wasm.Local, V.Ls(w, p), _) == t1 : List<&2, Vd.Wasm.Local>}
      rep.add(Vd.Wasm.Local, p, U32.to_nat(n), V.Local(w))
    case False{} Some{+n}:
      K.ff({List.append(&2, Vd.Wasm.Local, Vd.Wasm.valid.locals(It.replicate.of2(p, w), True{}), Vd.Wasm.valid.locals(F.Locals.types(ls), w)) == V.Ls(w, Nat.add(p, U32.to_nat(n))) : List<&2, Vd.Wasm.Local>}, h)

def vals.ok(p: Nat, -n: U32) -> K.Yes(Vd.Wasm.valid.is_vals_ok(n, List.replicate(Sx.Wasm.Valtype, p, C.i64()))):
  match p:
    case 0n:
      {==}
    case 1n+q:
      vals.ok(q, n)

# the code xs, in k locals of the width w, gives a word of that width
def Code.valid(+xs: List<&2, C.As>, +n: V.Cn, +w: Bool, k: Nat) -> Bool:
  T.Ends.one(T.As.typed(xs, n, w, [[It.Width.type(w)]], Nil{}), w) && T.As.seen(xs, n, k)

def code.end(r: Maybe<&2, T.Out>, +xs: List<&2, C.As>, +n: V.Cn, w: Bool, -c: Vd.Wasm.Ctx, +k: Nat, h: K.Yes(T.Ends.one(r, w)), +hs: K.Yes(T.As.seen(xs, n, k)), +e: {T.As.typed(xs, n, w, [[It.Width.type(w)]], Nil{}) == r : Maybe<&2, T.Out>}) ->
  K.Yes(is_end.go(c, xs, n, w, k)):
  match r w:
    case Some{T.Out.live{Con{True{}, Nil{}}}} True{}:
      %Equal.sym(Maybe<&2, Vd.Wasm.Stack>, V.go(C.As.code(xs, Nil{}), n, w, [[C.i64()]], V.St(w, Nil{}, k)), Some{V.St(w, [w], k)}, T.sound(xs, n, w, [[C.i64()]], Nil{}, k, T.Out.live{[w]}, hs, e)) :
        {Vd.Wasm.valid.is_end(c, _, [C.i64()]) == w : Bool}
      {==}
    case Some{T.Out.live{Con{False{}, Nil{}}}} False{}:
      %Equal.sym(Maybe<&2, Vd.Wasm.Stack>, V.go(C.As.code(xs, Nil{}), n, w, [[It.Width.type(w)]], V.St(w, Nil{}, k)), Some{V.St(w, [w], k)}, T.sound(xs, n, w, [[It.Width.type(w)]], Nil{}, k, T.Out.live{[w]}, hs, e)) :
        K.Yes(Vd.Wasm.valid.is_end(c, _, [It.Width.type(w)]))
      {==}
    case Some{T.Out.dead{}} +w0:
      %Equal.sym(Maybe<&2, Vd.Wasm.Stack>, V.go(C.As.code(xs, Nil{}), n, w0, [[It.Width.type(w0)]], V.St(w0, Nil{}, k)), Some{V.Dead(w0, k)}, T.sound(xs, n, w0, [[It.Width.type(w0)]], Nil{}, k, T.Out.dead{}, hs, e)) :
        K.Yes(Vd.Wasm.valid.is_end(c, _, [It.Width.type(w0)]))
      {==}
    case Some{T.Out.live{Con{True{}, Nil{}}}} False{}:
      K.ff(K.Yes(is_end.go(c, xs, n, w, k)), h)
    case Some{T.Out.live{Con{False{}, Nil{}}}} True{}:
      K.ff({is_end.go(c, xs, n, w, k) == w : Bool}, h)
    case Some{T.Out.live{Nil{}}} +w0:
      K.ff(K.Yes(is_end.go(c, xs, n, w0, k)), h)
    case Some{T.Out.live{Con{_, Con{_, _}}}} +w0:
      K.ff(K.Yes(is_end.go(c, xs, n, w0, k)), h)
    case None{} +w0:
      K.ff(K.Yes(is_end.go(c, xs, n, w0, k)), h)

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

def fns(fs: List<&2, F.Fn>, +n: V.Cn, +h: K.Yes(Fns.valid(fs, n))) -> K.Yes(Vd.Wasm.valid.is_funcs(F.Fns.funcs(fs), Outer(n))):
  match fs:
    case Nil{}:
      {==}
    case Con{F.Fn{+t, +ls, +xs}, +rest}:
      -t6 = F.Locals.types(ls)
      -t5 = Vd.Wasm.Ctx.ntypes(Outer(n))
      -t4 = C.As.code(xs, Nil{})
      -t2 = Vd.Wasm.valid.is_func.of(Outer(n), Vd.Wasm.valid.functype(Outer(n), t), t6, t4)
      K.and.i(t2, Vd.Wasm.valid.is_funcs(F.Fns.funcs(rest), Outer(n)),
        (%Equal.sym(Maybe<&2, Sx.Wasm.Functype>, Vd.Wasm.valid.functype(Outer(n), t), V.Type.of(V.Cn.type(n, t)), {\{V.Cn: ts => _ => _ => _ => _ => _ => _ => V.types.at(ts, t); \{}} : @n2: V.Cn -> {Vd.Wasm.valid.functype(Outer(n2), t) == V.Type.of(V.Cn.type(n2, t)) : Maybe<&2, Sx.Wasm.Functype>}}(n)) : K.Yes(Vd.Wasm.valid.is_func.of(Outer(n), _, t6, t4));
         {\{Some: \{It.Ty: +p => +w => +h2 => (+t8 = It.Width.type(w); (+t3 = T.As.typed(xs, n, w, [[t8]], Nil{}); (-t1 = List.append(&2, Vd.Wasm.Local, Vd.Wasm.valid.locals(It.replicate.of2(p, w), True{}), Vd.Wasm.valid.locals(t6, False{})); (+k = Nat.add(p, Locals.count(ls)); +hc = K.and.r(Locals.fine(ls, w), Code.valid(xs, n, w, k), h2); +rs = {[t8] : List<&2, Sx.Wasm.Valtype>}; -t7 = Vd.Wasm.Ctx.func(Outer(n), rs); %Equal.sym(Bool, Vd.Wasm.valid.is_vals_ok(t5, t6), True{}, By.maybe(U32, ls, ls2 => K.Yes(Vd.Wasm.valid.is_vals_ok(t5, F.Locals.types(ls2))), {==}, +k2 => (%Equal.sym(List<&2, Sx.Wasm.Valtype>, F.Locals.types(Some{k2}), C.replicate.of2(k2), K.app.nil(Sx.Wasm.Valtype, C.replicate.of2(k2))) : K.Yes(Vd.Wasm.valid.is_vals_ok(t5, _)); vals.ok(U32.to_nat(k2), t5)))) : K.Yes(Bool.and(_, Vd.Wasm.valid.is_end(Outer(n), Vd.Wasm.valid.go(t4, t7, Vd.Wasm.Stack{[], False{}, t1}), rs))); %Equal.sym(List<&2, Vd.Wasm.Local>, t1, V.Ls(w, k), locals.all(p, w, ls, K.and.l(Locals.fine(ls, w), Code.valid(xs, n, w, k), h2))) : K.Yes(Vd.Wasm.valid.is_end(Outer(n), Vd.Wasm.valid.go(t4, t7, Vd.Wasm.Stack{[], False{}, _}), rs)); %Equal.sym(Vd.Wasm.Ctx, t7, V.Cx(n, w, [rs]), {\{V.Cn: _ => _ => _ => _ => _ => _ => _ => {==}; \{}} : @n22: V.Cn -> {Vd.Wasm.Ctx.func(Outer(n22), [t8]) == V.Cx(n22, w, [[t8]]) : Vd.Wasm.Ctx}}(n)) : K.Yes(Vd.Wasm.valid.is_end(Outer(n), Vd.Wasm.valid.go(t4, _, Vd.Wasm.Stack{[], False{}, V.Ls(w, k)}), rs)); code.end(t3, xs, n, w, Outer(n), k, K.and.l(T.Ends.one(t3, w), T.As.seen(xs, n, k), hc), K.and.r(T.Ends.one(t3, w), T.As.seen(xs, n, k), hc), {==}))))); \{}}; \{None: h2 => h2; \{}}} : @s2: Maybe<&2, It.Ty> -> @+h2: K.Yes(Sig.valid(s2, ls, xs, n)) -> K.Yes(Vd.Wasm.valid.is_func.of(Outer(n), V.Type.of(s2), t6, t4))}(V.Cn.type(n, t), K.and.l(Fn.valid(F.Fn{t, ls, xs}, n), Fns.valid(rest, n), h))
         : K.Yes(t2)),
        fns(rest, n, K.and.r(Fn.valid(F.Fn{t, ls, xs}, n), Fns.valid(rest, n), h)))

# Types
# -----

def width.ok(p: Nat, w: Bool, -n: U32) -> K.Yes(Vd.Wasm.valid.is_vals_ok(n, It.replicate.of2(p, w))):
  match p w:
    case 0n _:
      {==}
    case 1n+q True{}:
      width.ok(q, w, n)
    case 1n+q False{}:
      width.ok(q, w, n)

def types(ts: List<&2, It.Ty>, +i: U32) -> K.Yes(Vd.Wasm.valid.is_types(It.Tys.types(ts), i)):
  match ts:
    case Nil{}:
      {==}
    case Con{It.Ty{+p, +w}, +rest}:
      -t2 = Vd.Wasm.valid.is_types(It.Tys.types(rest), U32.inc(i))
      -t1 = Vd.Wasm.valid.is_vals_ok(U32.inc(i), [It.Width.type(w)])
      %Equal.sym(Bool, Vd.Wasm.valid.is_vals_ok(U32.inc(i), It.replicate.of2(p, w)), True{}, width.ok(p, w, U32.inc(i))) :
        K.Yes(Bool.and(Bool.and(_, t1), t2))
      %Equal.sym(Bool, t1, True{}, width.ok(1n, w, U32.inc(i))) :
        K.Yes(Bool.and(_, t2))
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

def global(x: C.As, -c: Vd.Wasm.Ctx, -hs: List<&2, Sx.Wasm.Globaltype>, h: K.Yes(As.is_const(x))) -> K.Yes(Vd.Wasm.valid.is_global(c, hs, V.Global(), C.As.code([x], Nil{}))):
  match x:
    case C.As.op{_}:
      ff.Yes(c, hs, x, h)
    case C.As.i32{+x}:
      K.ff(K.Yes(Vd.Wasm.valid.is_global(c, hs, V.Global(), C.As.code([C.As.i32{x}], Nil{}))), h)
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
    case C.As.get{_}:
      ff.Yes(c, hs, x, h)
    case C.As.set{_}:
      ff.Yes(c, hs, x, h)
    case C.As.tee{_}:
      ff.Yes(c, hs, x, h)
    case C.As.flo{_, _}:
      ff.Yes(c, hs, x, h)
    case C.As.reg{_}:
      ff.Yes(c, hs, x, h)
    case C.As.reg_set{_}:
      ff.Yes(c, hs, x, h)
    case C.As.load{_}:
      ff.Yes(c, hs, x, h)
    case C.As.store{_}:
      ff.Yes(c, hs, x, h)
    case C.As.load8{}:
      ff.Yes(c, hs, x, h)
    case C.As.store8{}:
      ff.Yes(c, hs, x, h)
    case C.As.grow{}:
      ff.Yes(c, hs, x, h)
    case C.As.far_load{}:
      ff.Yes(c, hs, x, h)
    case C.As.far_store{}:
      ff.Yes(c, hs, x, h)
    case C.As.far_grow{}:
      ff.Yes(c, hs, x, h)
    case C.As.call{_}:
      ff.Yes(c, hs, x, h)
    case C.As.tail{_, _}:
      ff.Yes(c, hs, x, h)
    case C.As.goto{_}:
      ff.Yes(c, hs, x, h)
    case C.As.if{_, _}:
      ff.Yes(c, hs, x, h)
    case C.As.when{_}:
      ff.Yes(c, hs, x, h)
    case C.As.loop{_}:
      ff.Yes(c, hs, x, h)
    case C.As.br{_}:
      ff.Yes(c, hs, x, h)

def globals(gs: List<&2, List<&2, C.As>>, +c: Vd.Wasm.Ctx, +hs: List<&2, Sx.Wasm.Globaltype>, +h: K.Yes(Gls.const(gs))) -> K.Yes(Vd.Wasm.valid.is_globals(It.Gls.globals(gs), c, hs)):
  match gs:
    case Nil{}:
      {==}
    case Con{Con{+x, Nil{}}, +rest}:
      K.and.i(Vd.Wasm.valid.is_global(c, hs, V.Global(), C.As.code([x], Nil{})), Vd.Wasm.valid.is_globals(It.Gls.globals(rest), c, List.append(&2, Sx.Wasm.Globaltype, hs, [V.Global()])),
        global(x, c, hs, K.and.l(As.is_const(x), Gls.const(rest), h)), globals(rest, c, List.append(&2, Sx.Wasm.Globaltype, hs, [V.Global()]), K.and.r(As.is_const(x), Gls.const(rest), h)))
    case Con{Nil{}, _}:
      K.ff(K.Yes(Vd.Wasm.valid.is_globals(It.Gls.globals(gs), c, hs)), h)
    case Con{Con{_, Con{_, _}}, _}:
      K.ff(K.Yes(Vd.Wasm.valid.is_globals(It.Gls.globals(gs), c, hs)), h)

def global.types(gs: List<&2, List<&2, C.As>>) -> {Vd.Wasm.valid.globals(It.Gls.globals(gs)) == List.replicate(Sx.Wasm.Globaltype, C.length.of2(gs), V.Global()) : List<&2, Sx.Wasm.Globaltype>}:
  match gs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      %global.types(rest) : {Con{V.Global(), Vd.Wasm.valid.globals(It.Gls.globals(rest))} == Con{V.Global(), _} : List<&2, Sx.Wasm.Globaltype>}
      {==}

# Memory and table
# ----------------

def low.le(+p: U32, +q: U32) -> {Vd.Wasm.valid.is_le64(H.W64(0, p), H.W64(0, q)) == U32.is_le(p, q) : Bool}:
  %H.cmp(0, p, 0, q) : {Cmp.is_le(Word.cmp(64n, H.W64(0, p), H.W64(0, q))) == Cmp.is_le(_) : Bool}
  {==}

def mem(+p: U32, h: K.Yes(U32.is_le(p, 65536))) -> K.Yes(Vd.Wasm.valid.is_mems([Sc.Mem.of(p), It.Far()])):
  %Equal.sym(Bool, Vd.Wasm.valid.is_le64(H.W64(0, p), H.W64(0, 65536)), U32.is_le(p, 65536), low.le(p, 65536)) : K.Yes(Bool.and(_, True{}))
  %Equal.sym(Bool, U32.is_le(p, 65536), True{}, h) : K.Yes(Bool.and(_, True{}))
  {==}

def ones.most(n: Nat, a: Word(n)) -> K.Yes(Cmp.is_le(Word.cmp(n, a, W.ones(n)))):
  match n a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{b, +t}:
      {\{True: \{LT: h2 => {==}; \{EQ: h2 => {==}; \{GT: h2 => h2; \{}}}}; \{False: \{LT: h2 => {==}; \{EQ: h2 => {==}; \{GT: h2 => h2; \{}}}}; \{}}} : @a2: Bool -> @c2: Cmp -> @h2: K.Yes(Cmp.is_le(c2)) -> K.Yes(Cmp.is_le(Word.cmp.fin(a2, True{}, c2)))}(b, Word.cmp(p, t, W.ones(p)), ones.most(p, t))

# Elements
# --------

def Funcref() -> Sx.Wasm.Valtype:
  Sx.Wasm.Valtype.ref{False{}, Sx.Wasm.Heaptype.func{}}

# the functions that ref.func may name: those of the element segment, then r
def Refs(p: Nat, +i: Nat, r: List<&2, U32>) -> List<&2, U32>:
  Vd.Wasm.valid.refs.exprs(Dc.Wasm.elem.funcs(M.Upto(p, i)), r)

def has(xs: List<&2, U32>, +x: U32) -> Bool:
  List.contains(~U32, ~U32.is_eq, xs, x)

def refs.has(p: Nat, +i: Nat, d: Nat, +r: List<&2, U32>, h: K.Yes(Nat.is_lt(d, p))) -> K.Yes(has(Refs(p, i, r), U32.from_nat(Nat.add(d, i)))):
  match p d:
    case 0n +d0:
      K.lt.zero(K.Yes(has(Refs(0n, i, r), U32.from_nat(Nat.add(d0, i)))), d0, h)
    case 1n++q 0n:
      Equal.cong(Bool, Bool, b => List.any.if(u => has(Refs(q, 1n+i, r), U32.from_nat(i)), b), U32.is_eq(U32.from_nat(i), U32.from_nat(i)), True{}, {\{U32: +w => (%W.cmp.same(32n, w) : {Cmp.is_eq(Word.cmp(32n, w, w)) == Cmp.is_eq(_) : Bool}; {==}); \{}} : @u3: U32 -> K.Yes(U32.is_eq(u3, u3))}(U32.from_nat(i)))
    case 1n++q 1n++e:
      -t1 = has(Refs(q, 1n+i, r), U32.from_nat(1n+Nat.add(e, i)))
      By.bool(U32.is_eq(U32.from_nat(i), U32.from_nat(1n+Nat.add(e, i))), b2 => {List.any.if(u2 => t1, b2) == True{} : Bool}, {==}, (%K.add.succ(e, i) : K.Yes(has(Refs(q, 1n+i, r), U32.from_nat(_))); refs.has(q, 1n+i, e, r, h) : K.Yes(t1)))

def get.has(xs: List<&2, U32>, i: Nat, h: K.Yes(Nat.is_lt(i, List.length(&2, U32, xs)))) -> {List.get(&2, U32, xs, i) == Some{K.Maybe.or_else(U32, List.get(&2, U32, xs, i), 0)} : Maybe<&2, U32>}:
  match xs i:
    case Nil{} +i0:
      K.lt.zero({None{} == Some{0} : Maybe<&2, U32>}, i0, h)
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+p:
      get.has(rest, p, h)

# an element: a reference to the function y
def ref(n: V.Cn, +y: U32, -x: U32, hr: K.Yes(has(Vd.Wasm.Ctx.refs(Outer(n)), y)), hf: {Vd.Wasm.at(U32, Vd.Wasm.Ctx.funcs(Outer(n)), y) == Some{x} : Maybe<&2, U32>}) ->
  K.Yes(Vd.Wasm.valid.is_expr(Outer(n), [Sx.Wasm.Instr.ref_func{y}], Funcref())):
  match n:
    case V.Cn{+ts, +canon, +fs, +tl, +ml, +g, +refs}:
      +c = Outer(n)
      %Equal.sym(Bool, has(refs, y), True{}, hr) :
        {Vd.Wasm.valid.is_end(c, Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.apply(c, Vd.Wasm.valid.ref_func.of(_, Vd.Wasm.at(U32, fs, y)), Vd.Wasm.Stack{[], False{}, []}), e => Some{e}), [Funcref()]) == True{} : Bool}
      %Equal.sym(Maybe<&2, U32>, Vd.Wasm.at(U32, fs, y), Some{x}, hf) :
        {Vd.Wasm.valid.is_end(c, Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.apply(c, Vd.Wasm.valid.ref_func.of(True{}, _), Vd.Wasm.Stack{[], False{}, []}), e => Some{e}), [Funcref()]) == True{} : Bool}
      {==}

def outer.refs(n: V.Cn) -> List<&2, U32>:
  Vd.Wasm.Ctx.refs(Outer(n))

def outer.fs(n: V.Cn) -> List<&2, U32>:
  Vd.Wasm.Ctx.funcs(Outer(n))

# the element i of the m that there are, when 1 + q + i == m
def upto.lt(+q: Nat, +i: Nat, +m: Nat, e: {1n+Nat.add(q, i) == m : Nat}) -> K.Yes(Nat.is_lt(i, m)):
  %e : K.Yes(Nat.is_lt(i, _))
  %K.add.comm(i, q) : K.Yes(Nat.is_lt(i, 1n+_))
  K.le.lt(i, 1n+Nat.add(i, q), K.le.add(i, q))

# the elements i to i + p of the m that there are
def exprs(p: Nat, +i: Nat, +m: Nat, +n: V.Cn, +r: List<&2, U32>, +e: {Nat.add(p, i) == m : Nat}, +hr: {outer.refs(n) == Refs(m, 0n, r) : List<&2, U32>},
  +hf: {List.length(&2, U32, outer.fs(n)) == m : Nat}, +hm: K.Yes(N.fits(32n, m))) -> K.Yes(Vd.Wasm.valid.is_exprs(Dc.Wasm.elem.funcs(M.Upto(p, i)), Outer(n), Funcref())):
  match p:
    case 0n:
      {==}
    case 1n++q:
      K.and.i(Vd.Wasm.valid.is_expr(Outer(n), [Sx.Wasm.Instr.ref_func{U32.from_nat(i)}], Funcref()), Vd.Wasm.valid.is_exprs(Dc.Wasm.elem.funcs(M.Upto(q, 1n+i)), Outer(n), Funcref()),
        ref(n, U32.from_nat(i), K.Maybe.or_else(U32, List.get(&2, U32, outer.fs(n), i), 0), (%Equal.sym(List<&2, U32>, outer.refs(n), Refs(m, 0n, r), hr) : K.Yes(has(_, U32.from_nat(i))); %K.add.zero(i) : K.Yes(has(Refs(m, 0n, r), U32.from_nat(_))); refs.has(m, 0n, i, r, upto.lt(q, i, m, e))), (%get.has(outer.fs(n), i, (%Equal.sym(Nat, List.length(&2, U32, outer.fs(n)), m, hf) : K.Yes(Nat.is_lt(i, _)); upto.lt(q, i, m, e) : K.Yes(Nat.is_lt(i, List.length(&2, U32, outer.fs(n)))))) : {Vd.Wasm.at(U32, outer.fs(n), U32.from_nat(i)) == _ : Maybe<&2, U32>}; I.vat(U32, outer.fs(n), i, N.fits.le(32n, i, m, K.le.trans(i, 1n+i, m, K.le.succ(i, i, K.le.refl(i)), K.lt.le(i, m, upto.lt(q, i, m, e))), hm)))),
        exprs(q, 1n+i, m, n, r, (%Equal.sym(Nat, Nat.add(q, 1n+i), 1n+Nat.add(q, i), K.add.succ(q, i)) : {_ == m : Nat}; e : {Nat.add(q, 1n+i) == m : Nat}), hr, hf, hm))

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

def export.if(z: Bool, y: Bool, x: Sx.Wasm.Memtype, h: K.Yes(Bool.or(z, y))) ->
  {Maybe.is_some(&2, Sx.Wasm.Addrtype, Vd.Wasm.valid.mem.of(Vd.Wasm.at.if(Sx.Wasm.Memtype, z, x, u => Vd.Wasm.at.if(Sx.Wasm.Memtype, y, It.Far(), v => None{})))) == True{} : Bool}:
  match z y x:
    case True{} _ Sx.Wasm.Memtype{_, _}:
      {==}
    case False{} True{} Sx.Wasm.Memtype{_, _}:
      {==}
    case False{} False{} Sx.Wasm.Memtype{_, _}:
      K.ff(K.Yes(z), h)

def exports(xs: List<&2, It.Xp>, +n: V.Cn, +m: Nat, +hf: {List.length(&2, U32, outer.fs(n)) == m : Nat}, +h: K.Yes(Xps.valid(xs, m))) -> K.Yes(Vd.Wasm.valid.is_exports(It.Xps.exports(xs), Outer(n))):
  match xs:
    case Nil{}:
      {==}
    case Con{It.Xp{+nm, +mem, +x}, +rest}:
      -t3 = Xps.valid(rest, m)
      -t2 = Vd.Wasm.valid.is_externidx(Outer(n), It.Kind.of(mem, x))
      +new = Vd.Wasm.valid.is_new(nm, It.Xps.exports(rest))
      +h2 = K.and.r(Xp.has(mem, x, m), Bool.and(new, t3), h)
      K.and.i(Bool.and(t2, new), Vd.Wasm.valid.is_exports(It.Xps.exports(rest), Outer(n)),
        K.and.i(t2, new, {\{True: \{V.Cn: _ => _ => _ => _ => ml => _ => _ => hf2 => h3 => export.if(U32.is_zero(x), U32.is_zero(U32.sub(x, 1)), Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i32{}, ml}, h3); \{}}; \{False: \{V.Cn: _ => _ => +fs => _ => _ => _ => _ => hf2 => h3 => (-t1 = List.get(&2, U32, fs, U32.to_nat(x)); (%U321.back(x) : K.Yes(Maybe.is_some(&2, U32, Vd.Wasm.at(U32, fs, _))); %Equal.sym(Maybe<&2, U32>, Vd.Wasm.at(U32, fs, U32.from_nat(U32.to_nat(x))), t1, I.vat(U32, fs, U32.to_nat(x), Dou.fits.u32(x))) : K.Yes(Maybe.is_some(&2, U32, _)); %Equal.sym(Maybe<&2, U32>, t1, Some{K.Maybe.or_else(U32, t1, 0)}, get.has(fs, U32.to_nat(x), (%Equal.sym(Nat, List.length(&2, U32, fs), m, hf2) : K.Yes(Nat.is_lt(U32.to_nat(x), _)); h3 : K.Yes(Nat.is_lt(U32.to_nat(x), List.length(&2, U32, fs)))))) : K.Yes(Maybe.is_some(&2, U32, _)); {==})); \{}}; \{}}} : @mem2: Bool -> @+n2: V.Cn -> @+hf2: {List.length(&2, U32, outer.fs(n2)) == m : Nat} -> @h3: K.Yes(Xp.has(mem2, x, m)) -> K.Yes(Vd.Wasm.valid.is_externidx(Outer(n2), It.Kind.of(mem2, x)))}(mem, n, hf, K.and.l(Xp.has(mem, x, m), Bool.and(new, t3), h)), K.and.l(new, t3, h2)),
        exports(rest, n, m, hf, K.and.r(new, t3, h2)))

# The module
# ----------

# what the validator knows of the module of m
def Mod.cn(m: M.Mod) -> V.Cn:
  match m:
    case M.Mod{+ts, +fs, pages, gs, xs, _}:
      +n = List.length(&2, F.Fn, fs)
      V.Cn{ts, Vd.Wasm.valid.canon(It.Tys.types(ts), It.Tys.types(ts), [], 0), F.Fns.types(fs), Sx.Wasm.Limits{H.W64(0, U32.from_nat(n)), None{}}, Sx.Wasm.Limits{H.W64(0, pages), None{}},
        C.length.of2(gs), Refs(n, 0n, Vd.Wasm.valid.refs.exports(It.Xps.exports(xs)))}

def Mod.valid(+m: M.Mod) -> Bool:
  match m:
    case M.Mod{+ts, +fs, +pages, +gs, +xs, +ns}:
      Fns.valid(fs, Mod.cn(m)) && (Gls.const(gs) && (U32.is_le(pages, 65536) && Xps.valid(xs, List.length(&2, F.Fn, fs))))

def funcs.types(fs: List<&2, F.Fn>) -> {Vd.Wasm.valid.funcs(F.Fns.funcs(fs)) == F.Fns.types(fs) : List<&2, U32>}:
  match fs:
    case Nil{}:
      {==}
    case Con{F.Fn{+t, _, _}, +rest}:
      %funcs.types(rest) : {Con{t, Vd.Wasm.valid.funcs(F.Fns.funcs(rest))} == Con{t, _} : List<&2, U32>}
      {==}

# a constant names no function
def const.refs(x: C.As, -r: List<&2, U32>, h: K.Yes(As.is_const(x))) -> {expr.code(x, r) == r : List<&2, U32>}:
  match x:
    case C.As.op{_}:
      K.ff({expr.code(x, r) == r : List<&2, U32>}, h)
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
    case C.As.get{_}:
      K.ff({expr.code(x, r) == r : List<&2, U32>}, h)
    case C.As.set{_}:
      K.ff({expr.code(x, r) == r : List<&2, U32>}, h)
    case C.As.tee{_}:
      K.ff({expr.code(x, r) == r : List<&2, U32>}, h)
    case C.As.flo{_, _}:
      K.ff({expr.code(x, r) == r : List<&2, U32>}, h)
    case C.As.reg{_}:
      K.ff({expr.code(x, r) == r : List<&2, U32>}, h)
    case C.As.reg_set{_}:
      K.ff({expr.code(x, r) == r : List<&2, U32>}, h)
    case C.As.load{_}:
      K.ff({expr.code(x, r) == r : List<&2, U32>}, h)
    case C.As.store{_}:
      K.ff({expr.code(x, r) == r : List<&2, U32>}, h)
    case C.As.load8{}:
      K.ff({expr.code(x, r) == r : List<&2, U32>}, h)
    case C.As.store8{}:
      K.ff({expr.code(x, r) == r : List<&2, U32>}, h)
    case C.As.grow{}:
      K.ff({expr.code(x, r) == r : List<&2, U32>}, h)
    case C.As.far_load{}:
      K.ff({expr.code(x, r) == r : List<&2, U32>}, h)
    case C.As.far_store{}:
      K.ff({expr.code(x, r) == r : List<&2, U32>}, h)
    case C.As.far_grow{}:
      K.ff({expr.code(x, r) == r : List<&2, U32>}, h)
    case C.As.call{_}:
      K.ff({expr.code(x, r) == r : List<&2, U32>}, h)
    case C.As.tail{_, _}:
      K.ff({expr.code(x, r) == r : List<&2, U32>}, h)
    case C.As.goto{_}:
      K.ff({expr.code(x, r) == r : List<&2, U32>}, h)
    case C.As.if{_, _}:
      K.ff({expr.code(x, r) == r : List<&2, U32>}, h)
    case C.As.when{_}:
      K.ff({expr.code(x, r) == r : List<&2, U32>}, h)
    case C.As.loop{_}:
      K.ff({expr.code(x, r) == r : List<&2, U32>}, h)
    case C.As.br{_}:
      K.ff({expr.code(x, r) == r : List<&2, U32>}, h)

def global.refs(gs: List<&2, List<&2, C.As>>, +r: List<&2, U32>, +h: K.Yes(Gls.const(gs))) -> {Vd.Wasm.valid.refs.globals(It.Gls.globals(gs), r) == r : List<&2, U32>}:
  match gs:
    case Nil{}:
      {==}
    case Con{Con{+x, Nil{}}, +rest}:
      -t1 = Vd.Wasm.valid.refs.globals(It.Gls.globals(rest), r)
      %global.refs(rest, r, K.and.r(As.is_const(x), Gls.const(rest), h)) : {Vd.Wasm.valid.refs.expr(C.As.code([x], Nil{}), t1) == _ : List<&2, U32>}
      const.refs(x, t1, K.and.l(As.is_const(x), Gls.const(rest), h))
    case Con{Nil{}, _}:
      K.ff({Vd.Wasm.valid.refs.globals(It.Gls.globals(gs), r) == r : List<&2, U32>}, h)
    case Con{Con{_, Con{_, _}}, _}:
      K.ff({Vd.Wasm.valid.refs.globals(It.Gls.globals(gs), r) == r : List<&2, U32>}, h)

def and7(-a: Bool, -b: Bool, -c: Bool, -d: Bool, -e: Bool, -f: Bool, -g: Bool, ha: K.Yes(a), hb: K.Yes(b), hc: K.Yes(c), hd: K.Yes(d), he: K.Yes(e), hf: K.Yes(f), hg: K.Yes(g)) ->
  K.Yes((a && True{} && b && c && d && e && True{} && f && True{} && g)):
  %Equal.sym(Bool, a, True{}, ha) : K.Yes((_ && True{} && b && c && d && e && True{} && f && True{} && g))
  %Equal.sym(Bool, b, True{}, hb) : K.Yes((_ && c && d && e && True{} && f && True{} && g))
  %Equal.sym(Bool, c, True{}, hc) : K.Yes((_ && d && e && True{} && f && True{} && g))
  %Equal.sym(Bool, d, True{}, hd) : K.Yes((_ && e && True{} && f && True{} && g))
  %Equal.sym(Bool, e, True{}, he) : K.Yes((_ && True{} && f && True{} && g))
  %Equal.sym(Bool, f, True{}, hf) : K.Yes((_ && True{} && g))
  hg

# the context that the validator makes, from the lists of the module
def Made(+ts: List<&2, Sx.Wasm.Functype>, fs: List<&2, U32>, tabs: List<&2, Sx.Wasm.Table>, mems: List<&2, Sx.Wasm.Memtype>, gs: List<&2, Sx.Wasm.Globaltype>, refs: List<&2, U32>, els: List<&2, Sx.Wasm.Elem>) -> Vd.Wasm.Ctx:
  Vd.Wasm.Ctx{ts, Vd.Wasm.valid.canon(ts, ts, [], 0), fs, Vd.Wasm.valid.tables(tabs), mems, gs, Nil{}, Vd.Wasm.valid.elems(els), Vd.Wasm.valid.count(Sx.Wasm.Data, Nil{}), refs, [], []}

def Mod.fs(m: M.Mod) -> List<&2, F.Fn>:
  match m:
    case M.Mod{_, fs, _, _, _, _}:
      fs

# the module of m is valid
def valid(m: M.Mod, +h: K.Yes(Mod.valid(m)), +e: K.Yes(N.fits(32n, List.length(&2, F.Fn, Mod.fs(m))))) -> K.Yes(Vd.Wasm.valid.module(M.Mod.module(m))):
  match m:
    case M.Mod{+ts, +fs, +pages, +gs, +xs, +ns}:
      +t15 = It.Xps.exports(xs)
      -t9 = List.replicate(Sx.Wasm.Globaltype, C.length.of2(gs), V.Global())
      -t6 = Sc.Mem.of(pages)
      -t5 = It.Tys.types(ts)
      -t4 = Outer(Mod.cn(M.Mod{ts, fs, pages, gs, xs, ns}))
      -t3 = It.Gls.globals(gs)
      -t14 = Vd.Wasm.valid.globals(t3)
      +n = List.length(&2, F.Fn, fs)
      -t13 = Sc.Elem.of(M.Upto(n, 0n))
      -t11 = Sc.Table.of(U32.from_nat(n))
      -t2 = Bool.and(U32.is_le(pages, 65536), Xps.valid(xs, n))
      +cn = Mod.cn(m)
      -t8 = Vd.Wasm.valid.is_elem.mode(Outer(cn), Sc.start(), Funcref())
      -t1 = Vd.Wasm.valid.is_expr(Vd.Wasm.Ctx.with_globals(Outer(cn), []), [Sx.Wasm.Instr.ref_null{Sx.Wasm.Heaptype.func{}}], Sx.Wasm.Valtype.ref{True{}, Sx.Wasm.Heaptype.func{}})
      +h1 = K.and.l(Fns.valid(fs, cn), Bool.and(Gls.const(gs), t2), h)
      +h2 = K.and.r(Fns.valid(fs, cn), Bool.and(Gls.const(gs), t2), h)
      +h3 = K.and.r(Gls.const(gs), t2, h2)
      +hg = K.and.l(Gls.const(gs), t2, h2)
      +r = Vd.Wasm.valid.refs.exports(t15)
      +hl = M.types.len(fs)
      %and7(Vd.Wasm.valid.is_types(t5, 0), Vd.Wasm.valid.is_globals(t3, Outer(cn), []), Vd.Wasm.valid.is_mems([t6, It.Far()]),
          Vd.Wasm.valid.is_tables([t11], Vd.Wasm.Ctx.with_globals(Outer(cn), [])), Vd.Wasm.valid.is_funcs(F.Fns.funcs(fs), Outer(cn)), Vd.Wasm.valid.is_elems([t13], Outer(cn)),
          Vd.Wasm.valid.is_exports(t15, Outer(cn)),
          types(ts, 0), globals(gs, Outer(cn), [], hg), mem(pages, K.and.l(U32.is_le(pages, 65536), Xps.valid(xs, n), h3)), (%Equal.sym(Bool, Vd.Wasm.valid.is_le64(H.W64(0, U32.from_nat(n)), H.W64(0, 4294967295)), U32.is_le(U32.from_nat(n), 4294967295), low.le(U32.from_nat(n), 4294967295)) : K.Yes(Bool.and(Bool.and(Bool.and(_, True{}), t1), True{})); %Equal.sym(Bool, U32.is_le(U32.from_nat(n), 4294967295), True{}, {\{U32: w => ones.most(32n, w); \{}} : @u2: U32 -> K.Yes(U32.is_le(u2, 4294967295))}(U32.from_nat(n))) : K.Yes(Bool.and(Bool.and(Bool.and(_, True{}), t1), True{})); {==}),
          fns(fs, cn, h1), (%Equal.sym(Bool, Vd.Wasm.valid.is_exprs(Dc.Wasm.elem.funcs(M.Upto(n, 0n)), Outer(cn), Funcref()), True{}, exprs(n, 0n, n, cn, r, K.add.zero(n), {==}, hl, e)) : K.Yes(Bool.and(Bool.and(Bool.and(True{}, _), t8), True{})); %Equal.sym(Bool, t8, True{}, {\{V.Cn: _ => _ => _ => _ => _ => _ => _ => {==}; \{}} : @n2: V.Cn -> K.Yes(Vd.Wasm.valid.is_elem.mode(Outer(n2), Sc.start(), Funcref()))}(cn)) : K.Yes(Bool.and(_, True{})); {==}), exports(xs, cn, n, hl, K.and.r(U32.is_le(pages, 65536), Xps.valid(xs, n), h3))) : {Vd.Wasm.valid.module(M.Mod.module(m)) == _ : Bool}
      Equal.cong(Vd.Wasm.Ctx, Bool, c => Vd.Wasm.valid.is_types(t5, 0) && Vd.Wasm.valid.is_tags(Nil{}, c) && Vd.Wasm.valid.is_globals(t3, c, []) && Vd.Wasm.valid.is_mems([t6, It.Far()]) && Vd.Wasm.valid.is_tables([t11], Vd.Wasm.Ctx.with_globals(c, [])) && Vd.Wasm.valid.is_funcs(F.Fns.funcs(fs), c) && Vd.Wasm.valid.is_datas(Nil{}, c) && Vd.Wasm.valid.is_elems([t13], c) && Vd.Wasm.valid.is_start(c, None{}) && Vd.Wasm.valid.is_exports(t15, c),
          Made(t5, Vd.Wasm.valid.funcs(F.Fns.funcs(fs)), [t11], [t6, It.Far()], t14,
            Vd.Wasm.valid.refs.globals(t3, Refs(n, 0n, r)), [t13]), Outer(cn), (+n2 = List.length(&2, F.Fn, fs); -t12 = Sc.Elem.of(M.Upto(n2, 0n)); -t10 = Sc.Table.of(U32.from_nat(n2)); +r2 = Refs(n2, 0n, Vd.Wasm.valid.refs.exports(t15)); -t7 = Vd.Wasm.valid.refs.globals(t3, r2); %Equal.sym(List<&2, U32>, Vd.Wasm.valid.funcs(F.Fns.funcs(fs)), F.Fns.types(fs), funcs.types(fs)) : {Made(t5, _, [t10], [t6, It.Far()], t14, t7, [t12]) == t4 : Vd.Wasm.Ctx}; %Equal.sym(List<&2, Sx.Wasm.Globaltype>, t14, t9, global.types(gs)) : {Made(t5, F.Fns.types(fs), [t10], [t6, It.Far()], _, t7, [t12]) == t4 : Vd.Wasm.Ctx}; %Equal.sym(List<&2, U32>, t7, r2, global.refs(gs, r2, hg)) : {Made(t5, F.Fns.types(fs), [t10], [t6, It.Far()], t9, _, [t12]) == t4 : Vd.Wasm.Ctx}; {==}))
