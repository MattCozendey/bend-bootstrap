# Link: one instruction at a place
# ================================
#
# The instructions that the fragments (frag.bend) do not have: locals other than t,
# registers, loads, and blocks whose branches have any code.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/exec.bend as Ex
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../shared/proofs/access.bend as A
import ../../shared/proofs/index.bend as I
import ../../../../Shared/proofs/eight.bend as Ei
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/step.bend as S
import ../../shared/proofs/run.bend as R
import ../../shared/proofs/cost.bend as Co
import ../../shared/proofs/memstep.bend as Ms
import ../../shared/proofs/frag.bend as Fg
import ../../shared/proofs/locals.bend as Lc
import ./nums.bend as Nu
import ./low.bend as Lo
import ./place.bend as Pc
import ../../../../Shared/proofs/nums.bend as Nms

def Pl.gl(p: Pc.Pl) -> Pc.Values():
  match p:
    case Pc.Pl{_, _, _, _, _, _, _, _, gl, _, _, _}:
      gl

def Pl.pages(p: Pc.Pl) -> Nat:
  match p:
    case Pc.Pl{_, _, _, _, _, _, _, _, _, pages, _, _}:
      pages

# the word j of the memory
def Pl.word(p: Pc.Pl, j: Nat) -> Word(Nms.n64()):
  match p:
    case Pc.Pl{_, _, _, _, _, _, _, _, _, _, mem, _}:
      Ms.Mem.word(j, mem)

def Value(hi: U32, lo: U32) -> Sx.Wasm.Value:
  S.V(H.W64(hi, lo))

# Locals and registers
# --------------------

# a local that is not t, whatever is in t
def local(+ls: Pc.Values(), +t: U32, +i: Nat, +v: Sx.Wasm.Value, +x: Sx.Wasm.Value, +fi: {N.fits(Nms.n32(), i) == True{} : Bool}, +ne: {Nat.is_eq(U32.to_nat(t), i) == False{} : Bool}, e: {List.get(&2, Sx.Wasm.Value, ls, i) == Some{x} : Maybe<&2, Sx.Wasm.Value>}) ->
  {Ex.Wasm.at(Sx.Wasm.Value, Fg.put(ls, t, v), U32.from_nat(i)) == Some{x} : Maybe<&2, Sx.Wasm.Value>}:
  +us = List.set(&2, Sx.Wasm.Value, ls, U32.to_nat(t), v)
  %Equal.sym(Pc.Values(), Fg.put(ls, t, v), us, Lc.put.set(ls, t, v)) : {Ex.Wasm.at(Sx.Wasm.Value, _, U32.from_nat(i)) == Some{x} : Maybe<&2, Sx.Wasm.Value>}
  Equal.trans(Maybe<&2, Sx.Wasm.Value>, Ex.Wasm.at(Sx.Wasm.Value, us, U32.from_nat(i)), List.get(&2, Sx.Wasm.Value, us, i), Some{x}, I.at(Sx.Wasm.Value, us, i, fi),
    Equal.trans(Maybe<&2, Sx.Wasm.Value>, List.get(&2, Sx.Wasm.Value, us, i), List.get(&2, Sx.Wasm.Value, ls, i), Some{x}, I.get.other(Sx.Wasm.Value, ls, U32.to_nat(t), i, v, ne), e))

def get(p: Pc.Pl, +i: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hi: U32, +lo: U32, +fi: {N.fits(Nms.n32(), i) == True{} : Bool}, +ne: {Nat.is_eq(U32.to_nat(Pc.Pl.t(p)), i) == False{} : Bool}, +e: {List.get(&2, Sx.Wasm.Value, Pc.Pl.ls(p), i) == Some{Value(hi, lo)} : Maybe<&2, Sx.Wasm.Value>}) ->
  Pc.Runs(p, Con{Em.Instr.get{U32.from_nat(i)}, ps}, st, h, l, ps, Con{Fg.El.w{hi, lo}, st}):
  match p:
    case Pc.Pl{+fx, +o, +n, +z, +en, +base, +ls, +t, +gl, +pages, +mem, +gr}:
      +s = Ms.St(o, gl, pages, mem, gr)
      +k = Lo.Low.code(ps, n)
      (h, (l, R.one(fx, Fg.Pos(en, Con{C.As.get{U32.from_nat(i)}, k}, st, base, ls, t, h, l, s), Fg.Pos(en, k, Con{Fg.El.w{hi, lo}, st}, base, ls, t, h, l, s), Co.Cost(k, z),
        S.get(fx, en, U32.from_nat(i), Value(hi, lo), C.As.code(k, Nil{}), Fg.Vals(st, base), Fg.put(ls, t, Value(h, l)), s, local(ls, t, i, Value(h, l), Value(hi, lo), fi, ne, e)))))

def reg(p: Pc.Pl, +i: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hi: U32, +lo: U32, +fi: {N.fits(Nms.n32(), i) == True{} : Bool}, +e: {List.get(&2, Sx.Wasm.Value, Pl.gl(p), i) == Some{Value(hi, lo)} : Maybe<&2, Sx.Wasm.Value>}) ->
  Pc.Runs(p, Con{Em.Instr.reg{U32.from_nat(i)}, ps}, st, h, l, ps, Con{Fg.El.w{hi, lo}, st}):
  match p:
    case Pc.Pl{+fx, +o, +n, +z, +en, +base, +ls, +t, +gl, +pages, +mem, +gr}:
      +s = Ms.St(o, gl, pages, mem, gr)
      +k = Lo.Low.code(ps, n)
      (h, (l, R.one(fx, Fg.Pos(en, Con{C.As.reg{U32.from_nat(i)}, k}, st, base, ls, t, h, l, s), Fg.Pos(en, k, Con{Fg.El.w{hi, lo}, st}, base, ls, t, h, l, s), Co.Cost(k, z),
        S.reg(fx, en, U32.from_nat(i), Value(hi, lo), C.As.code(k, Nil{}), Fg.Vals(st, base), Fg.put(ls, t, Value(h, l)), s,
          (%Equal.sym(Pc.Values(), Ex.Wasm.Store.globals(s), gl, Ms.st.globals(o, gl, pages, mem, gr)) : {Ex.Wasm.at(Sx.Wasm.Value, _, U32.from_nat(i)) == Some{Value(hi, lo)} : Maybe<&2, Sx.Wasm.Value>};
           Equal.trans(Maybe<&2, Sx.Wasm.Value>, Ex.Wasm.at(Sx.Wasm.Value, gl, U32.from_nat(i)), List.get(&2, Sx.Wasm.Value, gl, i), Some{Value(hi, lo)}, I.at(Sx.Wasm.Value, gl, i, fi), e)
           : {Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.Store.globals(s), U32.from_nat(i)) == Some{Value(hi, lo)} : Maybe<&2, Sx.Wasm.Value>})))))

# Loads
# -----

def Whole(+w: Word(Nms.n64())) -> Fg.El:
  Fg.El.w{H.hi(w), H.lo(w)}

# the types of these runs are large, so both sides of a step have the form of the step's lemma
def pos.load(-en: S.Env, -i: Nat, -a: Nat, -k: List<&2, C.As>, -st: Pc.Els(), -base: Pc.Values(), -vs: Pc.Values(), -s: Ex.Wasm.Store) ->
  {S.At(en, Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(U32.from_nat(Q.times2(3n, i)))}, C.As.code(k, Nil{})}, Con{Ms.Num(Q.times2(3n, a)), Fg.Vals(st, base)}, vs, s) ==
    S.At(en, C.As.code(Con{C.As.load{U32.from_nat(Q.times2(3n, i))}, k}, Nil{}), Fg.Vals(Con{Fg.El.u{U32.from_nat(Q.times2(3n, a))}, st}, base), vs, s) : R.Cfg}:
  {==}

def pos.word(-en: S.Env, +w: Word(Nms.n64()), -k: List<&2, C.As>, -st: Pc.Els(), -base: Pc.Values(), -vs: Pc.Values(), -s: Ex.Wasm.Store) ->
  {S.At(en, C.As.code(k, Nil{}), Con{S.V(w), Fg.Vals(st, base)}, vs, s) == S.At(en, C.As.code(k, Nil{}), Fg.Vals(Con{Whole(w), st}, base), vs, s) : R.Cfg}:
  %H.eta(w) : {S.At(en, C.As.code(k, Nil{}), Con{S.V(_), Fg.Vals(st, base)}, vs, s) == S.At(en, C.As.code(k, Nil{}), Fg.Vals(Con{Whole(w), st}, base), vs, s) : R.Cfg}
  {==}

# i64.load, with the address 8a as an i32 and the offset 8i. w is the word there: a run
# does not look at it. q: a comparison of the pages in a type would count them
def load32(p: Pc.Pl, +q: Nat, +a: Nat, +i: Nat, +w: Word(Nms.n64()), +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +eq: {Pl.pages(p) == q : Nat}, +few: A.Few(q), +has: A.Has(q, Nat.add(a, i)), ew: {Pl.word(p, Nat.add(a, i)) == w : Word(Nms.n64())}) ->
  Pc.Runs(p, Con{Em.Instr.load{U32.from_nat(Q.times2(3n, i))}, ps}, Con{Fg.El.u{U32.from_nat(Q.times2(3n, a))}, st}, h, l, ps, Con{Whole(w), st}):
  match p:
    case Pc.Pl{+fx, +o, +n, +z, +en, +base, +ls, +t, +gl, +pages, +mem, +gr}:
      +s = Ms.St(o, gl, pages, mem, gr)
      +k = Lo.Low.code(ps, n)
      +x = U32.from_nat(Q.times2(3n, i))
      +y = U32.from_nat(Q.times2(3n, a))
      +vs = Fg.put(ls, t, Value(h, l))
      (h, (l, R.one(fx, Fg.Pos(en, Con{C.As.load{x}, k}, Con{Fg.El.u{y}, st}, base, ls, t, h, l, s), Fg.Pos(en, k, Con{Whole(w), st}, base, ls, t, h, l, s), Co.Cost(k, z),
        (%pos.load(en, i, a, k, st, base, vs, s) : {R.Cfg.step(fx, _) == S.At(en, C.As.code(k, Nil{}), Fg.Vals(Con{Whole(w), st}, base), vs, s) : R.Cfg};
         %pos.word(en, w, k, st, base, vs, s) : {R.Cfg.step(fx, S.At(en, Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(U32.from_nat(Q.times2(3n, i)))}, C.As.code(k, Nil{})}, Con{Ms.Num(Q.times2(3n, a)), Fg.Vals(st, base)}, vs, s)) == _ : R.Cfg};
         %ew : {R.Cfg.step(fx, S.At(en, Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, C.arg8(U32.from_nat(Q.times2(3n, i)))}, C.As.code(k, Nil{})}, Con{Ms.Num(Q.times2(3n, a)), Fg.Vals(st, base)}, vs, s)) == S.At(en, C.As.code(k, Nil{}), Con{S.V(_), Fg.Vals(st, base)}, vs, s) : R.Cfg};
         Ms.load(fx, en, o, gl, pages, mem, gr, a, i, C.As.code(k, Nil{}), Fg.Vals(st, base), vs, (%Equal.sym(Nat, pages, q, eq) : A.Few(_); few : A.Few(pages)), (%Equal.sym(Nat, pages, q, eq) : A.Has(_, Nat.add(a, i)); has : A.Has(pages, Nat.add(a, i))))
         : {R.Cfg.step(fx, S.At(en, C.As.code(Con{C.As.load{x}, k}, Nil{}), Fg.Vals(Con{Fg.El.u{y}, st}, base), vs, s)) == S.At(en, C.As.code(k, Nil{}), Fg.Vals(Con{Whole(w), st}, base), vs, s) : R.Cfg}))))

# 8 times a number of 29 bits
def eight(+i: Nat, h: {N.fits(Nms.n32(), Q.times2(3n, i)) == True{} : Bool}) -> {Em.Eight(i) == U32.from_nat(Q.times2(3n, i)) : U32}:
  K.p2.snd({U32.shrn(U.U(i), Nms.n29()) == 0 : U32}, {U32.shln(U.U(i), 3n) == U.U(Q.times2(3n, i)) : U32}, Ei.small(i, h))

# the low half of the address a, and the offset i, in bytes
def sum.fits(+p: Pc.Pl, +a: Nat, +i: Nat, +few: A.Few(Pl.pages(p)), +has: A.Has(Pl.pages(p), Nat.add(a, i))) -> {N.fits(Nms.n32(), Nat.add(Q.times2(3n, a), Q.times2(3n, i))) == True{} : Bool}:
  Ms.has.fits.sum(Pl.pages(p), a, i, few, has)

# the word i after the address a, of a word whose low half is this address
def load(+p: Pc.Pl, +a: Nat, +i: Nat, +w: Word(Nms.n64()), +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hi: U32, +r: Pc.Ready(p), +few: A.Few(Pl.pages(p)), +has: A.Has(Pl.pages(p), Nat.add(a, i)), +ew: {Pl.word(p, Nat.add(a, i)) == w : Word(Nms.n64())}) ->
  Pc.Runs(p, Em.Put.load(i, ps), Con{Fg.El.w{hi, Em.Eight(a)}, st}, h, l, ps, Con{Whole(w), st}):
  +f = sum.fits(p, a, i, few, has)
  %Equal.sym(U32, Em.Eight(i), U32.from_nat(Q.times2(3n, i)), eight(i, N.fits.part(Q.times2(3n, a), Nms.n32(), Q.times2(3n, i), f))) : Pc.Runs(p, Em.Put.wrap(Con{Em.Instr.load{_}, ps}), Con{Fg.El.w{hi, Em.Eight(a)}, st}, h, l, ps, Con{Whole(w), st})
  %Equal.sym(U32, Em.Eight(a), U32.from_nat(Q.times2(3n, a)), eight(a, N.fits.add(Nms.n32(), Q.times2(3n, a), Q.times2(3n, i), f))) : Pc.Runs(p, Em.Put.wrap(Con{Em.Instr.load{U32.from_nat(Q.times2(3n, i))}, ps}), Con{Fg.El.w{hi, _}, st}, h, l, ps, Con{Whole(w), st})
  +xs = {Con{Em.Instr.load{U32.from_nat(Q.times2(3n, i))}, ps} : Pc.Is()}
  Pc.then(p, Em.Put.wrap(xs), Con{Fg.El.w{hi, U32.from_nat(Q.times2(3n, a))}, st}, h, l, xs, Con{Fg.El.u{U32.from_nat(Q.times2(3n, a))}, st}, ps, Con{Whole(w), st},
    Pc.frag(p, Em.Put.wrap(xs), xs, [Fg.Fr.as{C.As.op{C.Op.wrap{}}}], Con{Fg.El.w{hi, U32.from_nat(Q.times2(3n, a))}, st}, h, l, Con{Fg.El.u{U32.from_nat(Q.times2(3n, a))}, st}, h, l, r, {==}, {==}),
    h2 => l2 => load32(p, Pl.pages(p), a, i, w, ps, st, h2, l2, {==}, few, has, ew))

# the byte b0 + 2 b1 + 4 b2 of the word j
def Byte.at(p: Pc.Pl, b0: Bool, b1: Bool, b2: Bool, j: Nat) -> Word(8n):
  match p:
    case Pc.Pl{_, _, _, _, _, _, _, _, _, _, mem, _}:
      Ms.Mem.byte(b0, b1, b2, j, mem)

def pos.load8(-en: S.Env, -b0: Bool, -b1: Bool, -b2: Bool, -j: Nat, -k: List<&2, C.As>, -st: Pc.Els(), -base: Pc.Values(), -vs: Pc.Values(), -s: Ex.Wasm.Store) ->
  {S.At(en, Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{8n, False{}}}, C.arg1()}, C.As.code(k, Nil{})}, Con{Ms.Num(A.Addr(b0, b1, b2, j)), Fg.Vals(st, base)}, vs, s) ==
    S.At(en, C.As.code(Con{C.As.load8{}, k}, Nil{}), Fg.Vals(Con{Fg.El.u{U32.from_nat(A.Addr(b0, b1, b2, j))}, st}, base), vs, s) : R.Cfg}:
  {==}

def pos.byte(-en: S.Env, -b: Word(8n), -k: List<&2, C.As>, -st: Pc.Els(), -base: Pc.Values(), -vs: Pc.Values(), -s: Ex.Wasm.Store) ->
  {S.At(en, C.As.code(k, Nil{}), Con{S.V(H.W64(0, Ms.Byte(b))), Fg.Vals(st, base)}, vs, s) == S.At(en, C.As.code(k, Nil{}), Fg.Vals(Con{Fg.El.w{0, Ms.Byte(b)}, st}, base), vs, s) : R.Cfg}:
  {==}

def load8.of(p: Pc.Pl, +q: Nat, +b0: Bool, +b1: Bool, +b2: Bool, +j: Nat, +b: Word(8n), +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +eq: {Pl.pages(p) == q : Nat}, +few: A.Few(q), +has: A.Has(q, j), eb: {Byte.at(p, b0, b1, b2, j) == b : Word(8n)}) ->
  Pc.Runs(p, Con{Em.Instr.load8{}, ps}, Con{Fg.El.u{U32.from_nat(A.Addr(b0, b1, b2, j))}, st}, h, l, ps, Con{Fg.El.w{0, Ms.Byte(b)}, st}):
  match p:
    case Pc.Pl{+fx, +o, +n, +z, +en, +base, +ls, +t, +gl, +pages, +mem, +gr}:
      +s = Ms.St(o, gl, pages, mem, gr)
      +k = Lo.Low.code(ps, n)
      +vs = Fg.put(ls, t, Value(h, l))
      (h, (l, R.one(fx, Fg.Pos(en, Con{C.As.load8{}, k}, Con{Fg.El.u{U32.from_nat(A.Addr(b0, b1, b2, j))}, st}, base, ls, t, h, l, s), Fg.Pos(en, k, Con{Fg.El.w{0, Ms.Byte(b)}, st}, base, ls, t, h, l, s), Co.Cost(k, z),
        (%pos.load8(en, b0, b1, b2, j, k, st, base, vs, s) : {R.Cfg.step(fx, _) == S.At(en, C.As.code(k, Nil{}), Fg.Vals(Con{Fg.El.w{0, Ms.Byte(b)}, st}, base), vs, s) : R.Cfg};
         %pos.byte(en, b, k, st, base, vs, s) : {R.Cfg.step(fx, S.At(en, Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{8n, False{}}}, C.arg1()}, C.As.code(k, Nil{})}, Con{Ms.Num(A.Addr(b0, b1, b2, j)), Fg.Vals(st, base)}, vs, s)) == _ : R.Cfg};
         %eb : {R.Cfg.step(fx, S.At(en, Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{8n, False{}}}, C.arg1()}, C.As.code(k, Nil{})}, Con{Ms.Num(A.Addr(b0, b1, b2, j)), Fg.Vals(st, base)}, vs, s)) == S.At(en, C.As.code(k, Nil{}), Con{S.V(H.W64(0, Ms.Byte(_))), Fg.Vals(st, base)}, vs, s) : R.Cfg};
         Ms.load8(fx, en, o, gl, pages, mem, gr, b0, b1, b2, j, C.As.code(k, Nil{}), Fg.Vals(st, base), vs, (%Equal.sym(Nat, pages, q, eq) : A.Few(_); few : A.Few(pages)), (%Equal.sym(Nat, pages, q, eq) : A.Has(_, j); has : A.Has(pages, j)))
         : {R.Cfg.step(fx, S.At(en, C.As.code(Con{C.As.load8{}, k}, Nil{}), Fg.Vals(Con{Fg.El.u{U32.from_nat(A.Addr(b0, b1, b2, j))}, st}, base), vs, s)) == S.At(en, C.As.code(k, Nil{}), Fg.Vals(Con{Fg.El.w{0, Ms.Byte(b)}, st}, base), vs, s) : R.Cfg}))))

def load8(+p: Pc.Pl, +b0: Bool, +b1: Bool, +b2: Bool, +j: Nat, +b: Word(8n), +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +few: A.Few(Pl.pages(p)), +has: A.Has(Pl.pages(p), j), eb: {Byte.at(p, b0, b1, b2, j) == b : Word(8n)}) ->
  Pc.Runs(p, Con{Em.Instr.load8{}, ps}, Con{Fg.El.u{U32.from_nat(A.Addr(b0, b1, b2, j))}, st}, h, l, ps, Con{Fg.El.w{0, Ms.Byte(b)}, st}):
  load8.of(p, Pl.pages(p), b0, b1, b2, j, b, ps, st, h, l, {==}, few, has, eb)

# Blocks
# ------

# the place in a block, after which the code ps comes on the stack st
def In(p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els()) -> Pc.Pl:
  match p:
    case Pc.Pl{fx, o, +n, z, e, +base, ls, t, gl, pages, mem, gr}:
      Pc.Pl{fx, o, n, z, Fg.Env.block(e, C.As.code(Lo.Low.code(ps, n), Nil{}), Fg.Vals(st, base)), base, ls, t, gl, pages, mem, gr}

def In.n(p: Pc.Pl, -ps: Pc.Is(), -st: Pc.Els()) -> {Pc.Pl.n(In(p, ps, st)) == Pc.Pl.n(p) : Nu.Nums}:
  match p:
    case Pc.Pl{_, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

# a branch that leaves su, then the rest
def if.of(p: Pc.Pl, c: Bool, +xa: Pc.Is(), +xb: Pc.Is(), +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +su: Pc.Els(), +h2: U32, +l2: U32,
  hr: Pc.To(In(p, ps, st), Bool.pick(Pc.Is(), c, xa, xb), st, h, l, Nil{}, su, h2, l2)) -> Pc.To(p, Con{Em.Instr.if{xa, xb}, ps}, Con{Fg.El.t{c}, st}, h, l, ps, su, h2, l2):
  match p c:
    case Pc.Pl{+fx, +o, +n, +z, +en, +base, +ls, +t, +gl, +pages, +mem, +gr} True{}:
      +s = Ms.St(o, gl, pages, mem, gr)
      +k = Lo.Low.code(ps, n)
      +a = Lo.Low.code(xa, n)
      +b = Lo.Low.code(xb, n)
      +w = Co.Cost(k, z)
      +r = Nat.add(Co.Cost(b, z), w)
      +d = Fg.Env.block(en, C.As.code(k, Nil{}), Fg.Vals(st, base))
      R.then(fx, Fg.Pos(en, Con{C.As.if{a, b}, k}, Con{Fg.El.t{True{}}, st}, base, ls, t, h, l, s), Fg.Pos(d, a, st, base, ls, t, h, l, s), Fg.Pos(en, k, su, base, ls, t, h2, l2, s), Nat.add(Co.Cost(a, z), r), w,
        S.if(fx, en, True{}, C.As.code(a, Nil{}), C.As.code(b, Nil{}), C.As.code(k, Nil{}), Fg.Vals(st, base), Fg.put(ls, t, Value(h, l)), s),
        R.wide(fx, Fg.Pos(d, a, st, base, ls, t, h, l, s), Fg.Pos(en, k, su, base, ls, t, h2, l2, s), Nat.add(Co.Cost(a, z), r), r, Nat.add(Co.Cost(a, z), r), w,
          R.block(fx, Fg.Pos(d, a, st, base, ls, t, h, l, s), Fg.Pos(d, Nil{}, su, base, ls, t, h2, l2, s), Fg.Pos(en, k, su, base, ls, t, h2, l2, s), Co.Cost(a, z), r, hr,
            S.end(fx, en, 1n, Nat.sub(List.length(&2, Sx.Wasm.Value, Fg.Vals(st, base)), 0n), C.As.code(k, Nil{}), Fg.Vals(su, base), Fg.put(ls, t, Value(h2, l2)), s)),
          K.le.refl(Nat.add(Co.Cost(a, z), r)), K.le.right(Co.Cost(b, z), w)))
    case Pc.Pl{+fx, +o, +n, +z, +en, +base, +ls, +t, +gl, +pages, +mem, +gr} False{}:
      +s = Ms.St(o, gl, pages, mem, gr)
      +k = Lo.Low.code(ps, n)
      +a = Lo.Low.code(xa, n)
      +b = Lo.Low.code(xb, n)
      +w = Co.Cost(k, z)
      +r = Nat.add(Co.Cost(a, z), w)
      +d = Fg.Env.block(en, C.As.code(k, Nil{}), Fg.Vals(st, base))
      %K.add.swap(Co.Cost(a, z), Co.Cost(b, z), w) : R.Goes(fx, Fg.Pos(en, Con{C.As.if{a, b}, k}, Con{Fg.El.t{False{}}, st}, base, ls, t, h, l, s), Fg.Pos(en, k, su, base, ls, t, h2, l2, s), 1n+_, w)
      R.then(fx, Fg.Pos(en, Con{C.As.if{a, b}, k}, Con{Fg.El.t{False{}}, st}, base, ls, t, h, l, s), Fg.Pos(d, b, st, base, ls, t, h, l, s), Fg.Pos(en, k, su, base, ls, t, h2, l2, s), Nat.add(Co.Cost(b, z), r), w,
        S.if(fx, en, False{}, C.As.code(a, Nil{}), C.As.code(b, Nil{}), C.As.code(k, Nil{}), Fg.Vals(st, base), Fg.put(ls, t, Value(h, l)), s),
        R.wide(fx, Fg.Pos(d, b, st, base, ls, t, h, l, s), Fg.Pos(en, k, su, base, ls, t, h2, l2, s), Nat.add(Co.Cost(b, z), r), r, Nat.add(Co.Cost(b, z), r), w,
          R.block(fx, Fg.Pos(d, b, st, base, ls, t, h, l, s), Fg.Pos(d, Nil{}, su, base, ls, t, h2, l2, s), Fg.Pos(en, k, su, base, ls, t, h2, l2, s), Co.Cost(b, z), r, hr,
            S.end(fx, en, 1n, Nat.sub(List.length(&2, Sx.Wasm.Value, Fg.Vals(st, base)), 0n), C.As.code(k, Nil{}), Fg.Vals(su, base), Fg.put(ls, t, Value(h2, l2)), s)),
          K.le.refl(Nat.add(Co.Cost(b, z), r)), K.le.right(Co.Cost(a, z), w)))

def if(+p: Pc.Pl, +c: Bool, +xa: Pc.Is(), +xb: Pc.Is(), +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +su: Pc.Els(), hr: Pc.Runs(In(p, ps, st), Bool.pick(Pc.Is(), c, xa, xb), st, h, l, Nil{}, su)) -> Pc.Runs(p, Con{Em.Instr.if{xa, xb}, ps}, Con{Fg.El.t{c}, st}, h, l, ps, su):
  (+h2, q) = hr
  (+l2, g) = q
  (h2, (l2, if.of(p, c, xa, xb, ps, st, h, l, su, h2, l2, g)))
