# Link: one instruction at a place
# ================================
#
# The instructions that the fragments (frag.bend) do not have: locals other than t,
# registers, loads, and blocks whose branches have any code.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Wasm/shared/exec.bend as Ex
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
import ../../../../Shared/proofs/lin.bend as L
import ../../../../Wasm/shared/shared/memory.bend as Mem

def Pl.gl(p: Pc.Pl) -> Pc.Values():
  match p:
    case Pc.Pl{_, _, _, _, _, _, _, _, gl, _, _, _}:
      gl

def Pl.pages(p: Pc.Pl) -> Nat:
  match p:
    case Pc.Pl{_, _, _, _, _, _, _, _, _, pages, _, _}:
      pages

# the word j of the memory
def Pl.word(p: Pc.Pl, j: Nat) -> Word(64n):
  match p:
    case Pc.Pl{_, _, _, _, _, _, _, _, _, _, mem, _}:
      Ms.Mem.word(j, mem)

def Value(hi: U32, lo: U32) -> Sx.Wasm.Value:
  S.V(H.W64(hi, lo))

def set.of2(ls: List<&2, Sx.Wasm.Value>, t: U32, h: U32, l: U32) -> List<&2,  Sx.Wasm.Value>:
  List.set(&2, Sx.Wasm.Value, ls, U32.to_nat(t), Value(h, l))


def get(p: Pc.Pl, +i: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hi: U32, +lo: U32, +fi: K.Yes(N.fits(32n, i)), +ne: K.No(Nat.is_eq(U32.to_nat(Pc.Pl.t(p)), i)), +e: {List.get(&2, Sx.Wasm.Value, Pc.Pl.ls(p), i) == Some{Value(hi, lo)} : Maybe<&2, Sx.Wasm.Value>}) ->
  Pc.Runs(p, Con{Em.Instr.get{U32.from_nat(i)}, ps}, st, h, l, ps, Con{Fg.El.w{hi, lo}, st}):
  match p:
    case Pc.Pl{+fx, +o, +n, +z, +en, +base, +ls, +t, +gl, +pages, +mem, +gr}:
      -t1 = U32.from_nat(i)
      +s = Ms.St(o, gl, pages, mem, gr)
      +k = Lo.Low.code(ps, n)
      (h, (l, R.one(fx, Fg.Pos(en, Con{C.As.get{t1}, k}, st, base, ls, t, h, l, s), Fg.Pos(en, k, Con{Fg.El.w{hi, lo}, st}, base, ls, t, h, l, s), Co.Cost(k, z),
        S.get(fx, en, t1, Value(hi, lo), C.As.code(k, Nil{}), Fg.Vals(st, base), Fg.put(ls, t, Value(h, l)), s, (+us = set.of2(ls, t, h, l); %Equal.sym(Pc.Values(), Fg.put(ls, t, Value(h, l)), us, Lc.put.set(ls, t, Value(h, l))) : {Ex.Wasm.at(Sx.Wasm.Value, _, t1) == Some{Value(hi, lo)} : Maybe<&2, Sx.Wasm.Value>}; (%e : {Ex.Wasm.at(Sx.Wasm.Value, us, t1) == _ : Maybe<&2, Sx.Wasm.Value>}; %I.get.other(Sx.Wasm.Value, ls, U32.to_nat(t), i, Value(h, l), ne) : {Ex.Wasm.at(Sx.Wasm.Value, us, t1) == _ : Maybe<&2, Sx.Wasm.Value>}; I.at(Sx.Wasm.Value, us, i, fi)))))))

def reg(p: Pc.Pl, +i: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hi: U32, +lo: U32, +fi: K.Yes(N.fits(32n, i)), +e: {List.get(&2, Sx.Wasm.Value, Pl.gl(p), i) == Some{Value(hi, lo)} : Maybe<&2, Sx.Wasm.Value>}) ->
  Pc.Runs(p, Con{Em.Instr.reg{U32.from_nat(i)}, ps}, st, h, l, ps, Con{Fg.El.w{hi, lo}, st}):
  match p:
    case Pc.Pl{+fx, +o, +n, +z, +en, +base, +ls, +t, +gl, +pages, +mem, +gr}:
      -t1 = U32.from_nat(i)
      +s = Ms.St(o, gl, pages, mem, gr)
      +k = Lo.Low.code(ps, n)
      (h, (l, R.one(fx, Fg.Pos(en, Con{C.As.reg{t1}, k}, st, base, ls, t, h, l, s), Fg.Pos(en, k, Con{Fg.El.w{hi, lo}, st}, base, ls, t, h, l, s), Co.Cost(k, z),
        S.reg(fx, en, t1, Value(hi, lo), C.As.code(k, Nil{}), Fg.Vals(st, base), Fg.put(ls, t, Value(h, l)), s,
          (%Equal.sym(Pc.Values(), Ex.Wasm.Store.globals(s), gl, Ms.st.globals(o, gl, pages, mem, gr)) : {Ex.Wasm.at(Sx.Wasm.Value, _, t1) == Some{Value(hi, lo)} : Maybe<&2, Sx.Wasm.Value>};
           %e : {Ex.Wasm.at(Sx.Wasm.Value, gl, t1) == _ : Maybe<&2, Sx.Wasm.Value>}
           I.at(Sx.Wasm.Value, gl, i, fi)
           : {Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.Store.globals(s), t1) == Some{Value(hi, lo)} : Maybe<&2, Sx.Wasm.Value>})))))

# Loads
# -----

def Whole(+w: Word(64n)) -> Fg.El:
  Fg.El.w{H.hi(w), H.lo(w)}

# i64.load, with the address 8a as an i32 and the offset 8i. w is the word there: a run
# does not look at it. q: a comparison of the pages in a type would count them
def load32(p: Pc.Pl, +q: Nat, +a: Nat, +i: Nat, +w: Word(64n), +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +eq: {Pl.pages(p) == q : Nat}, +few: A.Few(q), +has: A.Has(q, Nat.add(a, i)), ew: {Pl.word(p, Nat.add(a, i)) == w : Word(64n)}) ->
  Pc.Runs(p, Con{Em.Instr.load{U32.from_nat(Q.times2(3n, i))}, ps}, Con{Fg.El.u{U32.from_nat(Q.times2(3n, a))}, st}, h, l, ps, Con{Whole(w), st}):
  match p:
    case Pc.Pl{+fx, +o, +n, +z, +en, +base, +ls, +t, +gl, +pages, +mem, +gr}:
      -t4 = Fg.Vals(st, base)
      +s = Ms.St(o, gl, pages, mem, gr)
      +k = Lo.Low.code(ps, n)
      -t3 = C.As.code(k, Nil{})
      +x = U32.from_nat(Q.times2(3n, i))
      +y = U32.from_nat(Q.times2(3n, a))
      +vs = Fg.put(ls, t, Value(h, l))
      -t2 = S.At(en, t3, Fg.Vals(Con{Whole(w), st}, base), vs, s)
      -t1 = S.At(en, Con{C.load.arg8(i), t3}, Con{Ms.Num(Q.times2(3n, a)), t4}, vs, s)
      (h, (l, R.one(fx, Fg.Pos(en, Con{C.As.load{x}, k}, Con{Fg.El.u{y}, st}, base, ls, t, h, l, s), Fg.Pos(en, k, Con{Whole(w), st}, base, ls, t, h, l, s), Co.Cost(k, z),
        (%{{==} : {t1 == S.At(en, C.As.code(Con{C.As.load{U32.from_nat(Q.times2(3n, i))}, k}, Nil{}), Fg.Vals(Con{Fg.El.u{U32.from_nat(Q.times2(3n, a))}, st}, base), vs, s) : R.Cfg}} : {R.Cfg.step(fx, _) == t2 : R.Cfg};
         %{(%H.eta(w) : {S.At(en, t3, Con{S.V(_), t4}, vs, s) == t2 : R.Cfg}; {==}) : {S.At(en, t3, Con{S.V(w), t4}, vs, s) == t2 : R.Cfg}} : {R.Cfg.step(fx, t1) == _ : R.Cfg};
         %ew : {R.Cfg.step(fx, t1) == S.At(en, t3, Con{S.V(_), t4}, vs, s) : R.Cfg};
         -t6 = N.from(64n, Q.times2(3n, a))
         -t5 = Ms.Num(Q.times2(3n, a))
         +t42 = Ms.has.fits.sum(pages, a, i, (%Equal.sym(Nat, pages, q, eq) : A.Few(_); few : A.Few(pages)), (%Equal.sym(Nat, pages, q, eq) : A.Has(_, Nat.add(a, i)); has : A.Has(pages, Nat.add(a, i))))
         +t8 = N.fits.add(32n, Q.times2(3n, a), Q.times2(3n, i), t42)
         +t7 = N.fits.part(Q.times2(3n, a), 32n, Q.times2(3n, i), t42)
         -t32 = U32.from_nat(Q.times2(3n, i))
         -t2 = S.V(Ms.Mem.word(Nat.add(a, i), mem))
         Ms.plain(fx, en, C.load.arg8(i), Ex.Wasm.exec.load(Sx.Wasm.Numtype.i64{}, None{}, C.arg8(t32), Con{t5, t4}, Ms.St(o, gl, pages, mem, gr)), t3, Con{t5, t4}, Con{t2, t4}, vs, Ms.St(o, gl, pages, mem, gr), Ms.St(o, gl, pages, mem, gr), {==}, labels => results => {==}, {\{Ms.Out: +ts => +es => +ds => +xs => +bits => (-t1 = Ms.St(Ms.Out{ts, es, ds, xs, bits}, gl, pages, mem, gr); (%Equal.sym(Word(64n), Ex.Wasm.addr(t5), t6, Ms.addr(Q.times2(3n, a), t8)) : {Ex.Wasm.loaded(64n, Mem.Wasm.Mem.load(8n, A.Pages(pages, Ms.Two.b(mem)), _, H.W64(0, t32)), w => Sx.Wasm.Value.i64{w}, t4, t1) == Ex.Wasm.Plain.ok{Con{t2, t4}, t1} : Ex.Wasm.Plain}; %Equal.sym(Word(64n), H.W64(0, t32), N.from(64n, Q.times2(3n, i)), Q.wide(Q.times2(3n, i), t7)) : {Ex.Wasm.loaded(64n, Mem.Wasm.Mem.load(8n, A.Pages(pages, Ms.Two.b(mem)), t6, _), w => Sx.Wasm.Value.i64{w}, t4, t1) == Ex.Wasm.Plain.ok{Con{t2, t4}, t1} : Ex.Wasm.Plain}; Equal.cong(Maybe<&2, Word(64n)>, Ex.Wasm.Plain, r => Ex.Wasm.loaded(64n, r, w => Sx.Wasm.Value.i64{w}, t4, t1), Mem.Wasm.Mem.load(8n, A.Pages(pages, Ms.Two.b(mem)), t6, N.from(64n, Q.times2(3n, i))), Some{A.Mem.word(Nat.add(a, i), Ms.Two.b(mem))}, A.load.word(a, i, pages, Ms.Two.b(mem), Ms.few.fits(pages, (%Equal.sym(Nat, pages, q, eq) : A.Few(_); few : A.Few(pages))), N.fits.more(32n, 32n, Q.times2(3n, a), t8), N.fits.more(32n, 32n, Q.times2(3n, i), t7), (%Equal.sym(Nat, pages, q, eq) : A.Has(_, Nat.add(a, i)); has : A.Has(pages, Nat.add(a, i))))))); \{}} : @o2: Ms.Out -> {Ex.Wasm.exec.load(Sx.Wasm.Numtype.i64{}, None{}, C.arg8(t32), Con{t5, t4}, Ms.St(o2, gl, pages, mem, gr)) == Ex.Wasm.Plain.ok{Con{t2, t4}, Ms.St(o2, gl, pages, mem, gr)} : Ex.Wasm.Plain}}(o))
         : {R.Cfg.step(fx, S.At(en, C.As.code(Con{C.As.load{x}, k}, Nil{}), Fg.Vals(Con{Fg.El.u{y}, st}, base), vs, s)) == t2 : R.Cfg}))))

# 8 times a number of 29 bits
def eight(+i: Nat, h: Q.Yes.fits(i)) -> {Em.Eight(i) == U32.from_nat(Q.times2(3n, i)) : U32}:
  K.p2.snd({U32.shrn(U.U(i), 29n) == 0 : U32}, {U32.shln(U.U(i), 3n) == U.U(Q.times2(3n, i)) : U32}, Ei.small(i, h))

# the byte b0 + 2 b1 + 4 b2 of the word j
def Byte.at(p: Pc.Pl, b0: Bool, b1: Bool, b2: Bool, j: Nat) -> Word(8n):
  match p:
    case Pc.Pl{_, _, _, _, _, _, _, _, _, _, mem, _}:
      Ms.Mem.byte(b0, b1, b2, j, mem)

# Blocks
# ------

# the place in a block, after which the code ps comes on the stack st
def In(p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els()) -> Pc.Pl:
  match p:
    case Pc.Pl{fx, o, +n, z, e, +base, ls, t, gl, pages, mem, gr}:
      Pc.Pl{fx, o, n, z, Fg.Env.block(e, Lo.code.code(ps, n), Fg.Vals(st, base)), base, ls, t, gl, pages, mem, gr}

def In.n(p: Pc.Pl, -ps: Pc.Is(), -st: Pc.Els()) -> {Pc.Pl.n(In(p, ps, st)) == Pc.Pl.n(p) : Nu.Nums}:
  match p:
    case Pc.Pl{_, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def if(+p: Pc.Pl, +c: Bool, +xa: Pc.Is(), +xb: Pc.Is(), +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +su: Pc.Els(), hr: Pc.Runs(In(p, ps, st), Bool.pick(Pc.Is(), c, xa, xb), st, h, l, Nil{}, su)) -> Pc.Runs(p, Con{Em.Instr.if{xa, xb}, ps}, Con{Fg.El.t{c}, st}, h, l, ps, su):
  (+h2, q) = hr
  (+l2, g) = q
  (h2, (l2, {\{Pc.Pl: +fx => +o => +n => +z => +en => +base => +ls => +t => +gl => +pages => +mem => +gr => (+t4 = Fg.Vals(st, base); -t7 = Nat.sub(List.length(&2, Sx.Wasm.Value, t4), 0n); \{True: hr2 => (+s = Ms.St(o, gl, pages, mem, gr); +k = Lo.Low.code(ps, n); -t3 = Fg.Pos(en, k, su, base, ls, t, h2, l2, s); +a = Lo.Low.code(xa, n); +b = Lo.Low.code(xb, n); +w = Co.Cost(k, z); +r = Nat.add(Co.Cost(b, z), w); +d = Fg.Env.block(en, C.As.code(k, Nil{}), t4); -t5 = Fg.Pos(d, a, st, base, ls, t, h, l, s); R.then(fx, Fg.Pos(en, Con{C.As.if{a, b}, k}, Con{Fg.El.t{True{}}, st}, base, ls, t, h, l, s), t5, t3, Nat.add(Co.Cost(a, z), r), w, S.if(fx, en, True{}, C.As.code(a, Nil{}), C.As.code(b, Nil{}), C.As.code(k, Nil{}), t4, Fg.put(ls, t, Value(h, l)), s), R.wide(fx, t5, t3, Nat.add(Co.Cost(a, z), r), r, Nat.add(Co.Cost(a, z), r), w, R.block(fx, t5, Fg.Pos(d, Nil{}, su, base, ls, t, h2, l2, s), t3, Co.Cost(a, z), r, hr2, S.end(fx, en, 1n, t7, C.As.code(k, Nil{}), Fg.Vals(su, base), Fg.put(ls, t, Value(h2, l2)), s)), K.le.refl(Nat.add(Co.Cost(a, z), r)), L.le.up(Co.Cost(b, z), w)))); \{False: hr2 => (+s = Ms.St(o, gl, pages, mem, gr); +k = Lo.Low.code(ps, n); -t1 = Fg.Pos(en, k, su, base, ls, t, h2, l2, s); +a = Lo.Low.code(xa, n); +b = Lo.Low.code(xb, n); -t2 = Fg.Pos(en, Con{C.As.if{a, b}, k}, Con{Fg.El.t{False{}}, st}, base, ls, t, h, l, s); +w = Co.Cost(k, z); +r = Nat.add(Co.Cost(a, z), w); +d = Fg.Env.block(en, C.As.code(k, Nil{}), t4); -t6 = Fg.Pos(d, b, st, base, ls, t, h, l, s); %K.add.swap(Co.Cost(a, z), Co.Cost(b, z), w) : R.Goes(fx, t2, t1, 1n+_, w); R.then(fx, t2, t6, t1, Nat.add(Co.Cost(b, z), r), w, S.if(fx, en, False{}, C.As.code(a, Nil{}), C.As.code(b, Nil{}), C.As.code(k, Nil{}), t4, Fg.put(ls, t, Value(h, l)), s), R.wide(fx, t6, t1, Nat.add(Co.Cost(b, z), r), r, Nat.add(Co.Cost(b, z), r), w, R.block(fx, t6, Fg.Pos(d, Nil{}, su, base, ls, t, h2, l2, s), t1, Co.Cost(b, z), r, hr2, S.end(fx, en, 1n, t7, C.As.code(k, Nil{}), Fg.Vals(su, base), Fg.put(ls, t, Value(h2, l2)), s)), K.le.refl(Nat.add(Co.Cost(b, z), r)), L.le.up(Co.Cost(a, z), w)))); \{}}}); \{}} : @p2: Pc.Pl -> @c2: Bool -> @hr2: Pc.To(In(p2, ps, st), Bool.pick(Pc.Is(), c2, xa, xb), st, h, l, Nil{}, su, h2, l2) -> Pc.To(p2, Con{Em.Instr.if{xa, xb}, ps}, Con{Fg.El.t{c2}, st}, h, l, ps, su, h2, l2)}(p, c, g)))
