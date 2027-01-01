# A word that a rule shuts is not stored along a run
# ==================================================
#
# q0 and q are two rules, and q0 does not let the lane store the words of the part pt (Bars). Both runs are the one without a rule (checked_same.bend), so where q0 is kept on the way, the run with q is the same one, and it stores those words nowhere.
#   FACT ends     for a run that returns
#   FACT passes   for a run that comes to a stop

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/checked_same.bend as Cs
import ../../../../Compiler/Native/proofs/checked_passes.bend as Pc
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Native/proofs/same_res.bend as Sm
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../Compiler/Runtime/proofs/bulk_mark.bend as Bm
import ../../../../Compiler/Runtime/proofs/checked_kept.bend as Kp
import ../../Machine/proofs/host/more.bend as Mo
import ../../Link/proofs/asked.bend as Ad
import ./lanes_hops_asked_walk.bend as Aw

def T(b: Bool) -> Data:
  {b == True{} : Bool}

# q0 does not let the lane store the word a
def Shut(+q0: Ck.Rule, +a: Nat) -> Data:
  {Ck.Put.ok(q0, a) == False{} : Bool}

# q0 does not let the lane store the words of pt
def Bars(pt: Aw.Part, +q0: Ck.Rule) -> Data:
  match pt:
    case Aw.Part.zero{+a}:
      P.And(Shut(q0, 0n), P.And(Shut(q0, a), Shut(q0, Nat.add(Mo.Last(), a))))
    case Aw.Part.count{+a}:
      P.And(Shut(q0, a), Shut(q0, Nat.add(Mo.Last(), a)))
    case Aw.Part.sets{}:
      Empty
    case Aw.Part.ends{}:
      Empty
    case Aw.Part.frames{_}:
      Empty

# the run returns
def Fin(r: Nt.Res) -> Data:
  match r:
    case Nt.Res.ret{_, _}:
      Unit
    case Nt.Res.trap{}:
      Empty
    case Nt.Res.wrong{}:
      Empty
    case Nt.Res.more{}:
      Empty

# Two rules, one run
# ------------------

# x0 and x are the same value, or one is none
def Co(-A: Data, +x0: Maybe<&2, A>, +x: Maybe<&2, A>) -> Data:
  Sp.Alt({x0 == None{} : Maybe<&2, A>}, Sp.Alt({x == None{} : Maybe<&2, A>}, {x0 == x : Maybe<&2, A>}))

def Com(+x0: Nt.Made, +x: Nt.Made) -> Data:
  Sp.Alt({x0 == Nt.Made.wrong{} : Nt.Made}, Sp.Alt({x == Nt.Made.wrong{} : Nt.Made}, {x0 == x : Nt.Made}))

def Cor(+x0: Nt.Res, +x: Nt.Res) -> Data:
  Sp.Alt({Cs.Bad(x0) == True{} : Bool}, Sp.Alt({Cs.Bad(x) == True{} : Bool}, {x0 == x : Nt.Res}))

def co(-A: Data, +x0: Maybe<&2, A>, +x: Maybe<&2, A>, -y: Maybe<&2, A>, a: Cs.Un(A, x0, y), b: Cs.Un(A, x, y)) -> Co(A, x0, x):
  match a b:
    case Inl{e} _:
      Inl{e}
    case Inr{e} Inl{g}:
      Inr{Inl{g}}
    case Inr{e} Inr{g}:
      Inr{Inr{Equal.trans(Maybe<&2, A>, x0, y, x, e, Equal.sym(Maybe<&2, A>, x, y, g))}}

def com(+x0: Nt.Made, +x: Nt.Made, -y: Nt.Made, a: Cs.Mub(x0, y), b: Cs.Mub(x, y)) -> Com(x0, x):
  match a b:
    case Inl{e} _:
      Inl{e}
    case Inr{e} Inl{g}:
      Inr{Inl{g}}
    case Inr{e} Inr{g}:
      Inr{Inr{Equal.trans(Nt.Made, x0, y, x, e, Equal.sym(Nt.Made, x, y, g))}}

def cor(+x0: Nt.Res, +x: Nt.Res, -y: Nt.Res, a: Cs.Sub(x0, y), b: Cs.Sub(x, y)) -> Cor(x0, x):
  match a b:
    case Inl{e} _:
      Inl{e}
    case Inr{e} Inl{g}:
      Inr{Inl{g}}
    case Inr{e} Inr{g}:
      Inr{Inr{Equal.trans(Nt.Res, x0, y, x, e, Equal.sym(Nt.Res, x, y, g))}}

def c.exp(+q0: Ck.Rule, +q: Ck.Rule, +s: Nt.State, +e: Nt.Exp, +ls: Ad.Wds()) -> Co(Nt.Wd, Ck.State.exp(q0, s, e, ls), Ck.State.exp(q, s, e, ls)):
  co(Nt.Wd, Ck.State.exp(q0, s, e, ls), Ck.State.exp(q, s, e, ls), Nt.State.exp(s, e, ls), Cs.s.exp(q0, s, e, ls), Cs.s.exp(q, s, e, ls))

def c.exps(+q0: Ck.Rule, +q: Ck.Rule, +s: Nt.State, +es: List<&2, Nt.Exp>, +ls: Ad.Wds()) -> Co(List<&2, Nt.Wd>, Ck.State.exps(q0, s, es, ls), Ck.State.exps(q, s, es, ls)):
  co(List<&2, Nt.Wd>, Ck.State.exps(q0, s, es, ls), Ck.State.exps(q, s, es, ls), Nt.State.exps(s, es, ls), Cs.s.exps(q0, s, es, ls), Cs.s.exps(q, s, es, ls))

def c.test(+q0: Ck.Rule, +q: Ck.Rule, +s: Nt.State, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +ls: Ad.Wds()) -> Co(Bool, Ck.State.test(q0, s, o, x, y, ls), Ck.State.test(q, s, o, x, y, ls)):
  co(Bool, Ck.State.test(q0, s, o, x, y, ls), Ck.State.test(q, s, o, x, y, ls), Nt.State.test(s, o, x, y, ls), Cs.s.test(q0, s, o, x, y, ls), Cs.s.test(q, s, o, x, y, ls))

def c.store(+q0: Ck.Rule, +q: Ck.Rule, +s: Nt.State, +a: Nat, +w: Nt.Wd) -> Co(Nt.State, Ck.State.store(q0, s, a, w), Ck.State.store(q, s, a, w)):
  co(Nt.State, Ck.State.store(q0, s, a, w), Ck.State.store(q, s, a, w), Nt.State.store(s, a, w), Cs.s.store(q0, s, a, w), Cs.s.store(q, s, a, w))

def c.put(+q0: Ck.Rule, +q: Ck.Rule, +s: Nt.State, +p: Nt.Place, +b: Word(8n)) -> Co(Nt.State, Ck.State.put(q0, s, p, b), Ck.State.put(q, s, p, b)):
  co(Nt.State, Ck.State.put(q0, s, p, b), Ck.State.put(q, s, p, b), Nt.State.put(s, p, b), Cs.s.put(q0, s, p, b), Cs.s.put(q, s, p, b))

def c.cell(+q0: Ck.Rule, +q: Ck.Rule, +s: Nt.State, +t: Nt.Cell, +ws: Ad.Wds()) -> Com(Ck.State.cell(q0, s, t, ws), Ck.State.cell(q, s, t, ws)):
  com(Ck.State.cell(q0, s, t, ws), Ck.State.cell(q, s, t, ws), Nt.State.cell(s, t, ws), Cs.s.cell(q0, s, t, ws), Cs.s.cell(q, s, t, ws))

def c.flat(+q0: Ck.Rule, +q: Ck.Rule, +s: Nt.State, +a: Nt.Exp, +ls: Ad.Wds()) -> Co(Nt.Wd, Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(q0, s, a, ls)), Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(q, s, a, ls))):
  co(Nt.Wd, Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(q0, s, a, ls)), Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(q, s, a, ls)), Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, a, ls)), Cs.s.flat(q0, s, a, ls), Cs.s.flat(q, s, a, ls))

def c.set(+q0: Ck.Rule, +q: Ck.Rule, +s: Nt.State, +a: Nt.Exp, +ls: Ad.Wds(), +v: Nt.Wd) -> Co(Nt.State, Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(q0, s, a, ls), v), s), Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(q, s, a, ls), v), s)):
  co(Nt.State, Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(q0, s, a, ls), v), s), Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(q, s, a, ls), v), s), Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), v), s), Cs.s.set(q0, s, a, ls, v), Cs.s.set(q, s, a, ls, v))

def c.adr(+q0: Ck.Rule, +q: Ck.Rule, +s: Nt.State, +a: Nt.Exp, +ls: Ad.Wds(), +i: Nat) -> Co(Nat, Nt.Wd.plus(Ck.State.exp(q0, s, a, ls), i), Nt.Wd.plus(Ck.State.exp(q, s, a, ls), i)):
  co(Nat, Nt.Wd.plus(Ck.State.exp(q0, s, a, ls), i), Nt.Wd.plus(Ck.State.exp(q, s, a, ls), i), Nt.Wd.plus(Nt.State.exp(s, a, ls), i), Cs.s.adr(q0, s, a, ls, i), Cs.s.adr(q, s, a, ls, i))

def c.place(+q0: Ck.Rule, +q: Ck.Rule, +s: Nt.State, +a: Nt.Exp, +x: Nt.Exp, +ls: Ad.Wds()) -> Co(Nt.Place, Nt.Wd.place(Ck.State.exp(q0, s, a, ls), Ck.State.exp(q0, s, x, ls)), Nt.Wd.place(Ck.State.exp(q, s, a, ls), Ck.State.exp(q, s, x, ls))):
  co(Nt.Place, Nt.Wd.place(Ck.State.exp(q0, s, a, ls), Ck.State.exp(q0, s, x, ls)), Nt.Wd.place(Ck.State.exp(q, s, a, ls), Ck.State.exp(q, s, x, ls)), Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), Cs.place.un(Ck.State.exp(q0, s, a, ls), Nt.State.exp(s, a, ls), Ck.State.exp(q0, s, x, ls), Nt.State.exp(s, x, ls), Cs.s.exp(q0, s, a, ls), Cs.s.exp(q0, s, x, ls)), Cs.place.un(Ck.State.exp(q, s, a, ls), Nt.State.exp(s, a, ls), Ck.State.exp(q, s, x, ls), Nt.State.exp(s, x, ls), Cs.s.exp(q, s, a, ls), Cs.s.exp(q, s, x, ls)))

def c.code(+q0: Ck.Rule, +q: Ck.Rule, +fs: P.Fs(), +f: Nt.Fn, +n: Nat) -> Co(Nt.Ins, Nt.Fun.code(Ck.Plain.find(q0, fs, f), n), Nt.Fun.code(Ck.Plain.find(q, fs, f), n)):
  co(Nt.Ins, Nt.Fun.code(Ck.Plain.find(q0, fs, f), n), Nt.Fun.code(Ck.Plain.find(q, fs, f), n), Nt.Fun.code(Nt.Fun.find(fs, f), n), Cs.s.code(q0, fs, f, n), Cs.s.code(q, fs, f, n))

def named.code(+q: Ck.Rule, +fs: P.Fs(), +m: Maybe<&2, Nt.Fn>, +n: Nat) -> Cs.Un(Nt.Ins, Nt.Fun.code(Ck.Plain.named(q, fs, m), n), Nt.Fun.code(Nt.Fun.named(fs, m), n)):
  Cs.chain(Nt.Fun, Nt.Ins, Ck.Plain.named(q, fs, m), Nt.Fun.named(fs, m), x => Nt.Fun.code(x, n), x => Nt.Fun.code(x, n), Cs.s.named(q, fs, m), {==}, Inr{{==}})

def c.named(+q0: Ck.Rule, +q: Ck.Rule, +fs: P.Fs(), +m: Maybe<&2, Nt.Fn>, +n: Nat) -> Co(Nt.Ins, Nt.Fun.code(Ck.Plain.named(q0, fs, m), n), Nt.Fun.code(Ck.Plain.named(q, fs, m), n)):
  co(Nt.Ins, Nt.Fun.code(Ck.Plain.named(q0, fs, m), n), Nt.Fun.code(Ck.Plain.named(q, fs, m), n), Nt.Fun.code(Nt.Fun.named(fs, m), n), named.code(q0, fs, m, n), named.code(q, fs, m, n))

def c.ins(+q0: Ck.Rule, +q: Ck.Rule, +p: Nat, +b: Nt.Ins, +ls: Ad.Wds(), +s: Nt.State, +fs: P.Fs()) -> Cor(Ck.Ins.run(q0, p, b, ls, s, fs), Ck.Ins.run(q, p, b, ls, s, fs)):
  cor(Ck.Ins.run(q0, p, b, ls, s, fs), Ck.Ins.run(q, p, b, ls, s, fs), Nt.Ins.run(p, b, ls, s, fs), Cs.ins(q0, p, b, ls, s, fs), Cs.ins(q, p, b, ls, s, fs))

def c.call(+q0: Ck.Rule, +q: Ck.Rule, +f: Nt.Fn, +p: Nat, +b: Nt.Ins, +ws: Ad.Wds(), +s: Nt.State, +fs: P.Fs()) -> Cor(Ck.Call.run(q0, f, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(q0, p, b, ws2, s0, fs)), Ck.Call.run(q, f, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(q, p, b, ws2, s0, fs))):
  cor(Ck.Call.run(q0, f, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(q0, p, b, ws2, s0, fs)), Ck.Call.run(q, f, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(q, p, b, ws2, s0, fs)), Nt.Ins.run(p, b, ws, s, fs), Cs.call(q0, f, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(q0, p, b, ws2, s0, fs), Cs.ins(q0, p, b, ws, s, fs)), Cs.call(q, f, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(q, p, b, ws2, s0, fs), Cs.ins(q, p, b, ws, s, fs)))

# both rules ask of a mark, or none does
def Marks(q0: Ck.Rule, q: Ck.Rule) -> Data:
  match q0 q:
    case Ck.Rule{_, _, _, _, _, +m0} Ck.Rule{_, _, _, _, _, +m}:
      {m0 == m : Bool}

def marked(q0: Ck.Rule, q: Ck.Rule, +f: Nt.Fn, mo: Marks(q0, q)) -> {Ck.Marked(q0, f) == Ck.Marked(q, f) : Bool}:
  match q0 q:
    case Ck.Rule{+a0, +b0, +c0, +d0, +e0, +m0} Ck.Rule{+a, +b, +c, +d, +e, +m}:
      %mo : {Ck.Marked(Ck.Rule{a0, b0, c0, d0, e0, m0}, f) == Ck.Marked(Ck.Rule{a, b, c, d, e, _}, f) : Bool}
      {==}

# The checks
# ----------

def apart.if(b: Bool, +q0: Ck.Rule, +x: Nat, +y: Nat, +no: {Ck.Put.ok(q0, x) == False{} : Bool}, +h: T(Ck.Put.ok(q0, y)), +e: {Nat.is_eq(x, y) == b : Bool}) -> T(Bool.not(b)):
  match b:
    case True{}:
      K.ft({False{} == True{} : Bool}, Equal.trans(Bool, True{}, Ck.Put.ok(q0, y), False{}, Equal.sym(Bool, Ck.Put.ok(q0, y), True{}, h), (%K.eq.nat(x, y, e) : {Ck.Put.ok(q0, _) == False{} : Bool}; no)))
    case False{}:
      {==}

def apart(+q0: Ck.Rule, +x: Nat, +y: Nat, +no: {Ck.Put.ok(q0, x) == False{} : Bool}, +h: T(Ck.Put.ok(q0, y))) -> T(Bool.not(Nat.is_eq(x, y))):
  apart.if(Nat.is_eq(x, y), q0, x, y, no, h, {==})

def or.l(a: Bool, -b: Bool, h: T(a)) -> T(a || b):
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff(T(False{} || b), h)

def or.r(a: Bool, -b: Bool, h: T(b)) -> T(a || b):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def nor(a: Bool, b: Bool, x: T(Bool.not(a)), y: T(Bool.not(b))) -> T(Bool.not(a || b)):
  match a:
    case True{}:
      K.ft(T(Bool.not(True{} || b)), Equal.sym(Bool, False{}, True{}, x))
    case False{}:
      y

# b is none of the two words
def two(+q0: Ck.Rule, +a: Nat, +b: Nat, ba: P.And(Shut(q0, a), Shut(q0, Nat.add(Mo.Last(), a))), +h: T(Ck.Put.ok(q0, b))) -> T(Bool.not(Aw.Two(a, b))):
  (+u, +v) = ba
  nor(Nat.is_eq(a, b), Nat.is_eq(Nat.add(Mo.Last(), a), b), apart(q0, a, b, u, h), apart(q0, Nat.add(Mo.Last(), a), b, v, h))

def store.ok(pt: Aw.Part, +q0: Ck.Rule, +b: Nat, +w: Nt.Wd, ba: Bars(pt, q0), +h: T(Ck.Put.ok(q0, b))) -> T(Aw.At.store(pt, b, w)):
  match pt ba:
    case Aw.Part.zero{+a} Tuple{+z, no}:
      K.and.i(Bool.not(Nat.is_eq(0n, b)), Mo.Then(Aw.Two(a, b), Ad.Low(w)), apart(q0, 0n, b, z, h), or.l(Bool.not(Aw.Two(a, b)), Ad.Low(w), two(q0, a, b, no, h)))
    case Aw.Part.count{+a} no:
      or.l(Bool.not(Aw.Two(a, b)), Ad.Low(w), two(q0, a, b, no, h))
    case Aw.Part.sets{} no:
      {==}
    case Aw.Part.ends{} no:
      {==}
    case Aw.Part.frames{_} no:
      {==}

def put.of(pt: Aw.Part, +q0: Ck.Rule, +b: Nat, ba: Bars(pt, q0), +h: T(Ck.Put.ok(q0, b))) -> T(Aw.At.put.of(pt, b)):
  match pt ba:
    case Aw.Part.zero{+a} Tuple{+z, no}:
      K.and.i(Bool.not(Nat.is_eq(0n, b)), Bool.not(Aw.Two(a, b)), apart(q0, 0n, b, z, h), two(q0, a, b, no, h))
    case Aw.Part.count{+a} no:
      two(q0, a, b, no, h)
    case Aw.Part.sets{} no:
      {==}
    case Aw.Part.ends{} no:
      {==}
    case Aw.Part.frames{_} no:
      {==}

def back(+a: Nat, +x: Nat, +l: T(Nat.is_le(a, x))) -> {Nat.add(Nat.sub(x, a), a) == x : Nat}:
  Equal.trans(Nat, Nat.add(Nat.sub(x, a), a), Nat.add(a, Nat.sub(x, a)), x, K.add.comm(Nat.sub(x, a), a), K.le.sub(a, x, l))

def less.add(m: Nat, n: Nat, +a: Nat, h: T(Nat.is_lt(Nat.add(m, a), Nat.add(n, a)))) -> T(Nat.is_le(1n+m, n)):
  match m n h:
    case 0n 0n +h0:
      K.ft(T(Nat.is_le(1n, 0n)), Equal.trans(Bool, True{}, Nat.is_eq(a, a), False{}, Equal.sym(Bool, Nat.is_eq(a, a), True{}, K.eq.refl(a)), K.lt.ne(a, a, h0)))
    case 1n+(+p) 0n +h0:
      K.ff(T(Nat.is_le(2n+p, 0n)), less.add(p, 0n, a, K.lt.pred(Nat.add(p, a), a, h0)))
    case 0n 1n+(+k) _:
      K.le.of_zero(k)
    case 1n+(+p) 1n+(+k) h0:
      less.add(p, k, a, h0)

def less.back(n: Nat, +m: Nat, +a: Nat, h: T(Nat.is_lt(Nat.add(m, a), Nat.add(n, a)))) -> T(Nat.is_le(1n+m, n)):
  less.add(m, n, a, h)

def off.if(b: Bool, +q0: Ck.Rule, +x: Nat, +a: Nat, +n: Nat, +no: {Ck.Put.ok(q0, x) == False{} : Bool}, +h: T(Ck.Puts.ok(q0, a, n)), +e: {(Nat.is_le(a, x) && Nat.is_lt(x, Nat.add(n, a))) == b : Bool}) -> T(Bool.not(b)):
  match b:
    case True{}:
      +l = K.and.l(Nat.is_le(a, x), Nat.is_lt(x, Nat.add(n, a)), e)
      +u = K.and.r(Nat.is_le(a, x), Nat.is_lt(x, Nat.add(n, a)), e)
      +eq = back(a, x, l)
      +i = Nat.sub(x, a)
      +lt = less.back(n, i, a, (%Equal.sym(Nat, Nat.add(i, a), x, eq) : T(Nat.is_lt(_, Nat.add(n, a))); u))
      K.ft({False{} == True{} : Bool}, Equal.trans(Bool, True{}, Ck.Put.ok(q0, x), False{}, Equal.sym(Bool, Ck.Put.ok(q0, x), True{}, (%eq : T(Ck.Put.ok(q0, _)); Kp.puts.at(q0, a, n, i, lt, h))), no))
    case False{}:
      {==}

def off(+q0: Ck.Rule, +x: Nat, +a: Nat, +n: Nat, +no: {Ck.Put.ok(q0, x) == False{} : Bool}, +h: T(Ck.Puts.ok(q0, a, n))) -> T(Ad.Off(Some{x}, a, n)):
  off.if(Nat.is_le(a, x) && Nat.is_lt(x, Nat.add(n, a)), q0, x, a, n, no, h, {==})

def offs(ps: List<&2, Sp.Spot>, +q0: Ck.Rule, +x: Nat, +no: {Ck.Put.ok(q0, x) == False{} : Bool}, +h: T(Ck.Spots.ok(q0, ps))) -> T(Ad.Offs(ps, Some{x})):
  match ps:
    case Nil{}:
      {==}
    case Con{Sp.Spot{+a, +n}, +r}:
      K.and.i(Ad.Off(Some{x}, a, n), Ad.Offs(r, Some{x}), off(q0, x, a, n, no, K.and.l(Ck.Puts.ok(q0, a, n), Ck.Spots.ok(q0, r), h)), offs(r, q0, x, no, K.and.r(Ck.Puts.ok(q0, a, n), Ck.Spots.ok(q0, r), h)))

def off.two(+ps: List<&2, Sp.Spot>, +q0: Ck.Rule, +a: Nat, ba: P.And(Shut(q0, a), Shut(q0, Nat.add(Mo.Last(), a))), +h: T(Ck.Spots.ok(q0, ps))) -> T(Ad.Offs(ps, Some{a}) && Ad.Offs(ps, Some{Nat.add(Mo.Last(), a)})):
  (+u, +v) = ba
  K.and.i(Ad.Offs(ps, Some{a}), Ad.Offs(ps, Some{Nat.add(Mo.Last(), a)}), offs(ps, q0, a, u, h), offs(ps, q0, Nat.add(Mo.Last(), a), v, h))

def clears.ok(pt: Aw.Part, +q0: Ck.Rule, +ps: List<&2, Sp.Spot>, ba: Bars(pt, q0), +h: T(Ck.Spots.ok(q0, ps))) -> T(Aw.At.clears(pt, ps)):
  match pt ba:
    case Aw.Part.zero{+a} Tuple{+z, no}:
      K.and.i(Ad.Offs(ps, Some{0n}), Ad.Offs(ps, Some{a}) && Ad.Offs(ps, Some{Nat.add(Mo.Last(), a)}), offs(ps, q0, 0n, z, h), off.two(ps, q0, a, no, h))
    case Aw.Part.count{+a} no:
      off.two(ps, q0, a, no, h)
    case Aw.Part.sets{} no:
      {==}
    case Aw.Part.ends{} no:
      {==}
    case Aw.Part.frames{_} no:
      {==}

def last.ok(pt: Aw.Part, -q0: Ck.Rule, +ws: Ad.Wds(), ba: Bars(pt, q0)) -> T(Aw.At.last(pt, ws)):
  match pt ba:
    case Aw.Part.zero{_} no:
      {==}
    case Aw.Part.count{_} no:
      {==}
    case Aw.Part.sets{} no:
      Empty.absurd(T(Aw.At.last(Aw.Part.sets{}, ws)), no)
    case Aw.Part.ends{} no:
      Empty.absurd(T(Aw.At.last(Aw.Part.ends{}, ws)), no)
    case Aw.Part.frames{+zo} no:
      Empty.absurd(T(Aw.At.last(Aw.Part.frames{zo}, ws)), no)

def frame.ok(pt: Aw.Part, -q0: Ck.Rule, +w: Nt.Wd, ba: Bars(pt, q0)) -> T(Aw.At.frame(pt, w)):
  match pt ba:
    case Aw.Part.zero{_} no:
      {==}
    case Aw.Part.count{_} no:
      {==}
    case Aw.Part.sets{} no:
      Empty.absurd(T(Aw.At.frame(Aw.Part.sets{}, w)), no)
    case Aw.Part.ends{} no:
      Empty.absurd(T(Aw.At.frame(Aw.Part.ends{}, w)), no)
    case Aw.Part.frames{+zo} no:
      Empty.absurd(T(Aw.At.frame(Aw.Part.frames{zo}, w)), no)

def set.ok(pt: Aw.Part, -q0: Ck.Rule, +i: Nat, +w: Nt.Wd, +s: Nt.State, ba: Bars(pt, q0)) -> T(Aw.At.set(pt, i, w, s)):
  match pt ba:
    case Aw.Part.zero{_} no:
      {==}
    case Aw.Part.count{_} no:
      {==}
    case Aw.Part.sets{} no:
      Empty.absurd(T(Aw.At.set(Aw.Part.sets{}, i, w, s)), no)
    case Aw.Part.ends{} no:
      Empty.absurd(T(Aw.At.set(Aw.Part.ends{}, i, w, s)), no)
    case Aw.Part.frames{+zo} no:
      Empty.absurd(T(Aw.At.set(Aw.Part.frames{zo}, i, w, s)), no)

# a step that the run with q0 makes is one that q0 allows
def may.state(b: Bool, -x: Maybe<&2, Nt.State>, -g: Nt.State -> Data, h: P.In.state(Bool.pick(Maybe<&2, Nt.State>, b, x, None{}), g)) -> T(b):
  match b:
    case True{}:
      {==}
    case False{}:
      Empty.absurd(T(False{}), h)

def may.made(b: Bool, -x: Nt.Made, -g: Nt.Wd -> Nt.State -> Data, h: P.In.made(Bool.pick(Nt.Made, b, x, Nt.Made.wrong{}), g)) -> T(b):
  match b:
    case True{}:
      {==}
    case False{}:
      Empty.absurd(T(False{}), h)

def may.put.of(w: Maybe<&2, Nt.Wd>, +q0: Ck.Rule, +s: Nt.State, +a: Nat, -g: Nt.State -> Data, h: P.In.state(Ck.State.put.of(q0, w, s, a), g)) -> T(Ck.Put.ok(q0, a)):
  match w:
    case Some{+x}:
      K.and.r(Ck.Rule.past0(q0, a), Ck.Put.ok(q0, a), may.state(Ck.Byte.ok(q0, a), Nt.State.store(s, a, x), g, h))
    case None{}:
      Empty.absurd(T(Ck.Put.ok(q0, a)), h)

def may.put(p: Nt.Place, +pt: Aw.Part, +q0: Ck.Rule, +s: Nt.State, +b: Word(8n), -g: Nt.State -> Data, +ba: Bars(pt, q0), h: P.In.state(Ck.State.put(q0, s, p, b), g)) -> T(Aw.At.put(pt, p)):
  match p:
    case Nt.Place{+a, +i}:
      put.of(pt, q0, a, ba, may.put.of(Nt.Raw.put(i, Nt.State.get(s, a), b), q0, s, a, g, h))

def may.cell(+pt: Aw.Part, +q0: Ck.Rule, +s: Nt.State, +t: Nt.Cell, +ws: Ad.Wds(), -g: Nt.Wd -> Nt.State -> Data, +ba: Bars(pt, q0), h: P.In.made(Ck.State.cell(q0, s, t, ws), g)) -> T(Aw.At.clears(pt, [Sp.Spot{Ck.State.next(s), List.length(&2, Nt.Wd, ws)}])):
  +a = Ck.State.next(s)
  +n = List.length(&2, Nt.Wd, ws)
  clears.ok(pt, q0, [Sp.Spot{a, n}], ba, K.and.i(Ck.Puts.ok(q0, a, n), True{}, K.and.r(Ck.Fork.ok(q0, t, a), Ck.Puts.ok(q0, a, n), may.made(Ck.Cell.ok(q0, t, a, n), Nt.State.cell(s, t, ws), g, h)), {==}))

# The steps
# ---------
#
# p: x0 is what the run with q0 reads, and x what the run with q reads. f: a run that returns has the step

def p.word.at(x: Maybe<&2, Nt.Wd>, -g: Nt.Wd -> Data, -k: Nt.Wd -> Bool, i: P.In.word(x, g), next: @+w: Nt.Wd -> g(w) -> T(k(w))) -> T(Ad.On.word(x, k)):
  match x:
    case Some{+w}:
      next(w)(i)
    case None{}:
      {==}

def p.word(+x0: Maybe<&2, Nt.Wd>, -x: Maybe<&2, Nt.Wd>, -g: Nt.Wd -> Data, -k: Nt.Wd -> Bool, un: Co(Nt.Wd, x0, x), i: P.In.word(x0, g), next: @+w: Nt.Wd -> g(w) -> T(k(w))) -> T(Ad.On.word(x, k)):
  match un:
    case Inl{e}:
      Empty.absurd(T(Ad.On.word(x, k)), (%e : P.In.word(_, g); i))
    case Inr{Inl{e}}:
      %Equal.sym(Maybe<&2, Nt.Wd>, x, None{}, e) : T(Ad.On.word(_, k))
      {==}
    case Inr{Inr{e}}:
      %e : T(Ad.On.word(_, k))
      p.word.at(x0, g, k, i, next)

def f.word(x: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, h: Fin(Nt.Res.word(x, f))) -> P.In.word(x, w => Fin(f(w))):
  match x:
    case Some{_}:
      h
    case None{}:
      h

def p.words.at(x: Maybe<&2, List<&2, Nt.Wd>>, -g: List<&2, Nt.Wd> -> Data, -k: List<&2, Nt.Wd> -> Bool, i: P.In.words(x, g), next: @+w: List<&2, Nt.Wd> -> g(w) -> T(k(w))) -> T(Ad.On.words(x, k)):
  match x:
    case Some{+w}:
      next(w)(i)
    case None{}:
      {==}

def p.words(+x0: Maybe<&2, List<&2, Nt.Wd>>, -x: Maybe<&2, List<&2, Nt.Wd>>, -g: List<&2, Nt.Wd> -> Data, -k: List<&2, Nt.Wd> -> Bool, un: Co(List<&2, Nt.Wd>, x0, x), i: P.In.words(x0, g), next: @+w: List<&2, Nt.Wd> -> g(w) -> T(k(w))) -> T(Ad.On.words(x, k)):
  match un:
    case Inl{e}:
      Empty.absurd(T(Ad.On.words(x, k)), (%e : P.In.words(_, g); i))
    case Inr{Inl{e}}:
      %Equal.sym(Maybe<&2, List<&2, Nt.Wd>>, x, None{}, e) : T(Ad.On.words(_, k))
      {==}
    case Inr{Inr{e}}:
      %e : T(Ad.On.words(_, k))
      p.words.at(x0, g, k, i, next)

def f.words(x: Maybe<&2, List<&2, Nt.Wd>>, -f: List<&2, Nt.Wd> -> Nt.Res, h: Fin(Nt.Res.words(x, f))) -> P.In.words(x, w => Fin(f(w))):
  match x:
    case Some{_}:
      h
    case None{}:
      h

def p.adr.at(x: Maybe<&2, Nat>, -g: Nat -> Data, -k: Nat -> Bool, i: P.In.adr(x, g), next: @+w: Nat -> g(w) -> T(k(w))) -> T(Ad.On.adr(x, k)):
  match x:
    case Some{+w}:
      next(w)(i)
    case None{}:
      {==}

def p.adr(+x0: Maybe<&2, Nat>, -x: Maybe<&2, Nat>, -g: Nat -> Data, -k: Nat -> Bool, un: Co(Nat, x0, x), i: P.In.adr(x0, g), next: @+w: Nat -> g(w) -> T(k(w))) -> T(Ad.On.adr(x, k)):
  match un:
    case Inl{e}:
      Empty.absurd(T(Ad.On.adr(x, k)), (%e : P.In.adr(_, g); i))
    case Inr{Inl{e}}:
      %Equal.sym(Maybe<&2, Nat>, x, None{}, e) : T(Ad.On.adr(_, k))
      {==}
    case Inr{Inr{e}}:
      %e : T(Ad.On.adr(_, k))
      p.adr.at(x0, g, k, i, next)

def f.adr(x: Maybe<&2, Nat>, -f: Nat -> Nt.Res, h: Fin(Nt.Res.adr(x, f))) -> P.In.adr(x, w => Fin(f(w))):
  match x:
    case Some{_}:
      h
    case None{}:
      h

def p.place.at(x: Maybe<&2, Nt.Place>, -g: Nt.Place -> Data, -k: Nt.Place -> Bool, i: P.In.place(x, g), next: @+w: Nt.Place -> g(w) -> T(k(w))) -> T(Ad.On.place(x, k)):
  match x:
    case Some{+w}:
      next(w)(i)
    case None{}:
      {==}

def p.place(+x0: Maybe<&2, Nt.Place>, -x: Maybe<&2, Nt.Place>, -g: Nt.Place -> Data, -k: Nt.Place -> Bool, un: Co(Nt.Place, x0, x), i: P.In.place(x0, g), next: @+w: Nt.Place -> g(w) -> T(k(w))) -> T(Ad.On.place(x, k)):
  match un:
    case Inl{e}:
      Empty.absurd(T(Ad.On.place(x, k)), (%e : P.In.place(_, g); i))
    case Inr{Inl{e}}:
      %Equal.sym(Maybe<&2, Nt.Place>, x, None{}, e) : T(Ad.On.place(_, k))
      {==}
    case Inr{Inr{e}}:
      %e : T(Ad.On.place(_, k))
      p.place.at(x0, g, k, i, next)

def f.place(x: Maybe<&2, Nt.Place>, -f: Nt.Place -> Nt.Res, h: Fin(Nt.Res.place(x, f))) -> P.In.place(x, w => Fin(f(w))):
  match x:
    case Some{_}:
      h
    case None{}:
      h

def p.state.at(x: Maybe<&2, Nt.State>, -g: Nt.State -> Data, -k: Nt.State -> Bool, i: P.In.state(x, g), next: @+w: Nt.State -> g(w) -> T(k(w))) -> T(Ad.On.state(x, k)):
  match x:
    case Some{+w}:
      next(w)(i)
    case None{}:
      {==}

def p.state(+x0: Maybe<&2, Nt.State>, -x: Maybe<&2, Nt.State>, -g: Nt.State -> Data, -k: Nt.State -> Bool, un: Co(Nt.State, x0, x), i: P.In.state(x0, g), next: @+w: Nt.State -> g(w) -> T(k(w))) -> T(Ad.On.state(x, k)):
  match un:
    case Inl{e}:
      Empty.absurd(T(Ad.On.state(x, k)), (%e : P.In.state(_, g); i))
    case Inr{Inl{e}}:
      %Equal.sym(Maybe<&2, Nt.State>, x, None{}, e) : T(Ad.On.state(_, k))
      {==}
    case Inr{Inr{e}}:
      %e : T(Ad.On.state(_, k))
      p.state.at(x0, g, k, i, next)

def f.state(x: Maybe<&2, Nt.State>, -f: Nt.State -> Nt.Res, h: Fin(Nt.Res.state(x, f))) -> P.In.state(x, w => Fin(f(w))):
  match x:
    case Some{_}:
      h
    case None{}:
      h

def p.code.at(x: Maybe<&2, Nt.Ins>, -g: Nt.Ins -> Data, -k: Nt.Ins -> Bool, i: P.In.code(x, g), next: @+w: Nt.Ins -> g(w) -> T(k(w))) -> T(Ad.On.code(x, k)):
  match x:
    case Some{+w}:
      next(w)(i)
    case None{}:
      {==}

def p.code(+x0: Maybe<&2, Nt.Ins>, -x: Maybe<&2, Nt.Ins>, -g: Nt.Ins -> Data, -k: Nt.Ins -> Bool, un: Co(Nt.Ins, x0, x), i: P.In.code(x0, g), next: @+w: Nt.Ins -> g(w) -> T(k(w))) -> T(Ad.On.code(x, k)):
  match un:
    case Inl{e}:
      Empty.absurd(T(Ad.On.code(x, k)), (%e : P.In.code(_, g); i))
    case Inr{Inl{e}}:
      %Equal.sym(Maybe<&2, Nt.Ins>, x, None{}, e) : T(Ad.On.code(_, k))
      {==}
    case Inr{Inr{e}}:
      %e : T(Ad.On.code(_, k))
      p.code.at(x0, g, k, i, next)

def f.code(x: Maybe<&2, Nt.Ins>, -f: Nt.Ins -> Nt.Res, h: Fin(Nt.Res.code(x, f))) -> P.In.code(x, w => Fin(f(w))):
  match x:
    case Some{_}:
      h
    case None{}:
      h

def p.made.at(x: Nt.Made, -g: Nt.Wd -> Nt.State -> Data, -k: Nt.Wd -> Nt.State -> Bool, i: P.In.made(x, g), next: @+w: Nt.Wd -> @+s: Nt.State -> g(w)(s) -> T(k(w)(s))) -> T(Ad.On.made(x, k)):
  match x:
    case Nt.Made{+w, +s}:
      next(w)(s)(i)
    case Nt.Made.wrong{}:
      {==}

def p.made(+x0: Nt.Made, -x: Nt.Made, -g: Nt.Wd -> Nt.State -> Data, -k: Nt.Wd -> Nt.State -> Bool, un: Com(x0, x), i: P.In.made(x0, g), next: @+w: Nt.Wd -> @+s: Nt.State -> g(w)(s) -> T(k(w)(s))) -> T(Ad.On.made(x, k)):
  match un:
    case Inl{e}:
      Empty.absurd(T(Ad.On.made(x, k)), (%e : P.In.made(_, g); i))
    case Inr{Inl{e}}:
      %Equal.sym(Nt.Made, x, Nt.Made.wrong{}, e) : T(Ad.On.made(_, k))
      {==}
    case Inr{Inr{e}}:
      %e : T(Ad.On.made(_, k))
      p.made.at(x0, g, k, i, next)

def f.made(x: Nt.Made, -f: Nt.Wd -> Nt.State -> Nt.Res, h: Fin(Nt.Res.made(x, f))) -> P.In.made(x, w => s => Fin(f(w)(s))):
  match x:
    case Nt.Made{_, _}:
      h
    case Nt.Made.wrong{}:
      h

def p.then.at(x: Nt.Res, -g: Nt.Wd -> Nt.State -> Data, -k: Nt.Wd -> Nt.State -> Bool, i: P.In.then(x, g), next: @+w: Nt.Wd -> @+s: Nt.State -> g(w)(s) -> T(k(w)(s))) -> T(Ad.On.then(x, k)):
  match x:
    case Nt.Res.ret{+w, +s}:
      next(w)(s)(i)
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      {==}

def not.bad(r: Nt.Res, -G: Type, h: Fin(r), e: {Cs.Bad(r) == True{} : Bool}) -> G:
  match r:
    case Nt.Res.ret{_, _}:
      K.ff(G, e)
    case Nt.Res.trap{}:
      Empty.absurd(G, h)
    case Nt.Res.wrong{}:
      Empty.absurd(G, h)
    case Nt.Res.more{}:
      Empty.absurd(G, h)

def then.fin(r: Nt.Res, -g: Nt.Wd -> Nt.State -> Data, h: P.In.then(r, g)) -> Fin(r):
  match r:
    case Nt.Res.ret{_, _}:
      Unit{}
    case Nt.Res.trap{}:
      h
    case Nt.Res.wrong{}:
      h
    case Nt.Res.more{}:
      h

def no.then(x: Nt.Res, -k: Nt.Wd -> Nt.State -> Bool, e: {Cs.Bad(x) == True{} : Bool}) -> T(Ad.On.then(x, k)):
  match x:
    case Nt.Res.ret{+w, +s}:
      K.ff(T(Ad.On.then(Nt.Res.ret{w, s}, k)), e)
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      {==}

def p.then(+x0: Nt.Res, +x: Nt.Res, -g: Nt.Wd -> Nt.State -> Data, -k: Nt.Wd -> Nt.State -> Bool, un: Cor(x0, x), +i: P.In.then(x0, g), next: @+w: Nt.Wd -> @+s: Nt.State -> g(w)(s) -> T(k(w)(s))) -> T(Ad.On.then(x, k)):
  match un:
    case Inl{e}:
      not.bad(x0, T(Ad.On.then(x, k)), then.fin(x0, g, i), e)
    case Inr{Inl{e}}:
      no.then(x, k, e)
    case Inr{Inr{e}}:
      %e : T(Ad.On.then(_, k))
      p.then.at(x0, g, k, i, next)

def f.then(x: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, h: Fin(Nt.Res.then(x, f))) -> P.In.then(x, w => s => Fin(f(w)(s))):
  match x:
    case Nt.Res.ret{_, _}:
      h
    case Nt.Res.trap{}:
      h
    case Nt.Res.wrong{}:
      h
    case Nt.Res.more{}:
      h

# what comes behind a test for none
def Rest(b: Maybe<&2, Bool>, G: Data) -> Data:
  match b:
    case Some{True{}}:
      Unit
    case Some{False{}}:
      G
    case None{}:
      Empty

# a function that may end the run with no value: what In.need of ../../../../Compiler/Native/proofs/passes.bend says, or the run ends there
def Need(r: Nt.Res, -g: Nt.Wd -> Nt.State -> Data) -> Data:
  Sigma<&2, &2, Fin(r), _ => P.In.then(r, w => s => Rest(Nt.Test.run(Nt.Test.none{}, w, w), g(w)(s)))>

def need.of(+r: Nt.Res, -g: Nt.Wd -> Nt.State -> Data, h: P.In.need(r, g)) -> Need(r, g):
  (+w, (+s, (a, (b, i)))) = h
  %Equal.sym(Nt.Res, r, Nt.Res.ret{w, s}, a) : Need(_, g)
  (Unit{}, (%Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.none{}, w, w), Some{False{}}, b) : Rest(_, g(w)(s)); i))

def need.if(b: Maybe<&2, Bool>, +w: Nt.Wd, +s: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, h: Fin(Nt.Res.need.if(b, w, s, f))) -> Rest(b, Fin(f(w)(s))):
  match b:
    case Some{True{}}:
      Unit{}
    case Some{False{}}:
      h
    case None{}:
      h

def f.need(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, h: Fin(Nt.Res.need(r, f))) -> Need(r, w => s => Fin(f(w)(s))):
  match r:
    case Nt.Res.ret{+w, +s}:
      (Unit{}, need.if(Nt.Test.run(Nt.Test.none{}, w, w), w, s, f, h))
    case Nt.Res.trap{}:
      Empty.absurd(Need(Nt.Res.trap{}, w => s => Fin(f(w)(s))), h)
    case Nt.Res.wrong{}:
      Empty.absurd(Need(Nt.Res.wrong{}, w => s => Fin(f(w)(s))), h)
    case Nt.Res.more{}:
      Empty.absurd(Need(Nt.Res.more{}, w => s => Fin(f(w)(s))), h)

def need.fin(-r: Nt.Res, -g: Nt.Wd -> Nt.State -> Data, h: Need(r, g)) -> Fin(r):
  (a, _) = h
  a

def need.some(b: Maybe<&2, Bool>, -G: Data, -k: Bool, h: Rest(b, G), next: G -> T(k)) -> T(Ad.On.some(b, k)):
  match b:
    case Some{True{}}:
      {==}
    case Some{False{}}:
      next(h)
    case None{}:
      {==}

def p.need.at(x: Nt.Res, -g: Nt.Wd -> Nt.State -> Data, -k: Nt.Wd -> Nt.State -> Bool, i: P.In.then(x, w => s => Rest(Nt.Test.run(Nt.Test.none{}, w, w), g(w)(s))), next: @+w: Nt.Wd -> @+s: Nt.State -> g(w)(s) -> T(k(w)(s))) -> T(Ad.On.need(x, k)):
  match x:
    case Nt.Res.ret{+w, +s}:
      need.some(Nt.Test.run(Nt.Test.none{}, w, w), g(w)(s), k(w)(s), i, next(w)(s))
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      {==}

def no.need(x: Nt.Res, -k: Nt.Wd -> Nt.State -> Bool, e: {Cs.Bad(x) == True{} : Bool}) -> T(Ad.On.need(x, k)):
  match x:
    case Nt.Res.ret{+w, +s}:
      K.ff(T(Ad.On.need(Nt.Res.ret{w, s}, k)), e)
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      {==}

def p.need.by(+x0: Nt.Res, +x: Nt.Res, -g: Nt.Wd -> Nt.State -> Data, -k: Nt.Wd -> Nt.State -> Bool, un: Cor(x0, x), fi: Fin(x0), th: P.In.then(x0, w => s => Rest(Nt.Test.run(Nt.Test.none{}, w, w), g(w)(s))), next: @+w: Nt.Wd -> @+s: Nt.State -> g(w)(s) -> T(k(w)(s))) -> T(Ad.On.need(x, k)):
  match un:
    case Inl{e}:
      not.bad(x0, T(Ad.On.need(x, k)), fi, e)
    case Inr{Inl{e}}:
      no.need(x, k, e)
    case Inr{Inr{e}}:
      %e : T(Ad.On.need(_, k))
      p.need.at(x0, g, k, th, next)

def p.need(+x0: Nt.Res, +x: Nt.Res, -g: Nt.Wd -> Nt.State -> Data, -k: Nt.Wd -> Nt.State -> Bool, un: Cor(x0, x), i: Need(x0, g), next: @+w: Nt.Wd -> @+s: Nt.State -> g(w)(s) -> T(k(w)(s))) -> T(Ad.On.need(x, k)):
  (fi, th) = i
  p.need.by(x0, x, g, k, un, fi, th, next)

# a number, a byte
def has(x: Maybe<&2, Nt.Wd>) -> Bool:
  match x:
    case Some{_}:
      True{}
    case None{}:
      False{}

def none.some(-G: Type, +w: Nt.Wd, e: {None{} == Some{w} : Maybe<&2, Nt.Wd>}) -> G:
  K.ff(G, Equal.cong(Maybe<&2, Nt.Wd>, Bool, x => has(x), None{}, Some{w}, e))

def p.num.by(+x0: Maybe<&2, Nt.Wd>, -x: Maybe<&2, Nt.Wd>, -g: Nat -> Data, -k: Nat -> Bool, un: Co(Nt.Wd, x0, x), +n: Nat, +a: {x0 == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}, j: g(n), next: @+w: Nat -> g(w) -> T(k(w))) -> T(Ad.On.num(x, k)):
  match un:
    case Inl{e}:
      none.some(T(Ad.On.num(x, k)), Nt.Wd.num{n}, Equal.trans(Maybe<&2, Nt.Wd>, None{}, x0, Some{Nt.Wd.num{n}}, Equal.sym(Maybe<&2, Nt.Wd>, x0, None{}, e), a))
    case Inr{Inl{e}}:
      %Equal.sym(Maybe<&2, Nt.Wd>, x, None{}, e) : T(Ad.On.num(_, k))
      {==}
    case Inr{Inr{e}}:
      %Equal.trans(Maybe<&2, Nt.Wd>, Some{Nt.Wd.num{n}}, x0, x, Equal.sym(Maybe<&2, Nt.Wd>, x0, Some{Nt.Wd.num{n}}, a), e) : T(Ad.On.num(_, k))
      next(n)(j)

def p.num(+x0: Maybe<&2, Nt.Wd>, -x: Maybe<&2, Nt.Wd>, -g: Nat -> Data, -k: Nat -> Bool, un: Co(Nt.Wd, x0, x), i: P.In.num(x0, g), next: @+w: Nat -> g(w) -> T(k(w))) -> T(Ad.On.num(x, k)):
  (+n, (+a, j)) = i
  p.num.by(x0, x, g, k, un, n, a, j, next)

def p.byte.by(+x0: Maybe<&2, Nt.Wd>, -x: Maybe<&2, Nt.Wd>, -g: Word(8n) -> Data, -k: Word(8n) -> Bool, un: Co(Nt.Wd, x0, x), +n: Word(8n), +a: {x0 == Some{Nt.Wd.word{8n, n}} : Maybe<&2, Nt.Wd>}, j: g(n), next: @+w: Word(8n) -> g(w) -> T(k(w))) -> T(Ad.On.byte(x, k)):
  match un:
    case Inl{e}:
      none.some(T(Ad.On.byte(x, k)), Nt.Wd.word{8n, n}, Equal.trans(Maybe<&2, Nt.Wd>, None{}, x0, Some{Nt.Wd.word{8n, n}}, Equal.sym(Maybe<&2, Nt.Wd>, x0, None{}, e), a))
    case Inr{Inl{e}}:
      %Equal.sym(Maybe<&2, Nt.Wd>, x, None{}, e) : T(Ad.On.byte(_, k))
      {==}
    case Inr{Inr{e}}:
      %Equal.trans(Maybe<&2, Nt.Wd>, Some{Nt.Wd.word{8n, n}}, x0, x, Equal.sym(Maybe<&2, Nt.Wd>, x0, Some{Nt.Wd.word{8n, n}}, a), e) : T(Ad.On.byte(_, k))
      next(n)(j)

def p.byte(+x0: Maybe<&2, Nt.Wd>, -x: Maybe<&2, Nt.Wd>, -g: Word(8n) -> Data, -k: Word(8n) -> Bool, un: Co(Nt.Wd, x0, x), i: P.In.byte(x0, g), next: @+w: Word(8n) -> g(w) -> T(k(w))) -> T(Ad.On.byte(x, k)):
  (+n, (+a, j)) = i
  p.byte.by(x0, x, g, k, un, n, a, j, next)

def f.num(x: Maybe<&2, Nt.Wd>, -f: Nat -> Nt.Res, h: Fin(Nt.Res.num(x, f))) -> P.In.num(x, n => Fin(f(n))):
  match x:
    case Some{Nt.Wd.num{+n}}:
      (n, ({==}, h))
    case Some{Nt.Wd.ptr{+a, +b, +c, +d}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.ptr{a, b, c, d}}, n => Fin(f(n))), h)
    case Some{Nt.Wd.ctor{+a}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.ctor{a}}, n => Fin(f(n))), h)
    case Some{Nt.Wd.odd{+a}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.odd{a}}, n => Fin(f(n))), h)
    case Some{Nt.Wd.lab{+a}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.lab{a}}, n => Fin(f(n))), h)
    case Some{Nt.Wd.rfl{}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.rfl{}}, n => Fin(f(n))), h)
    case Some{Nt.Wd.opq{}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.opq{}}, n => Fin(f(n))), h)
    case Some{Nt.Wd.nil{}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.nil{}}, n => Fin(f(n))), h)
    case Some{Nt.Wd.nat{+a}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.nat{a}}, n => Fin(f(n))), h)
    case Some{Nt.Wd.u32{+a}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.u32{a}}, n => Fin(f(n))), h)
    case Some{Nt.Wd.fun{+a}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.fun{a}}, n => Fin(f(n))), h)
    case Some{Nt.Wd.exp{+a}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.exp{a}}, n => Fin(f(n))), h)
    case Some{Nt.Wd.none{}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.none{}}, n => Fin(f(n))), h)
    case Some{Nt.Wd.hdr{+a, +b}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.hdr{a, b}}, n => Fin(f(n))), h)
    case Some{Nt.Wd.fwd{+a}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.fwd{a}}, n => Fin(f(n))), h)
    case Some{Nt.Wd.adr{+a}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.adr{a}}, n => Fin(f(n))), h)
    case Some{Nt.Wd.arr{+a, +b, +c, +d}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.arr{a, b, c, d}}, n => Fin(f(n))), h)
    case Some{Nt.Wd.flat{+a, +b}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.flat{a, b}}, n => Fin(f(n))), h)
    case Some{Nt.Wd.slot{+a, +b}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.slot{a, b}}, n => Fin(f(n))), h)
    case Some{Nt.Wd.raw{+a}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.raw{a}}, n => Fin(f(n))), h)
    case Some{Nt.Wd.word{+a, +b}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.word{a, b}}, n => Fin(f(n))), h)
    case None{}:
      Empty.absurd(P.In.num(None{}, n => Fin(f(n))), h)

def f.byte.n(n: Nat, +b: Word(n), -f: Word(8n) -> Nt.Res, h: Fin(Nt.Res.byte(Some{Nt.Wd.word{n, b}}, f))) -> P.In.byte(Some{Nt.Wd.word{n, b}}, n => Fin(f(n))):
  match n b h:
    case 0n +b0 h0:
      Empty.absurd(P.In.byte(Some{Nt.Wd.word{0n, b0}}, n => Fin(f(n))), h0)
    case 1n +b0 h0:
      Empty.absurd(P.In.byte(Some{Nt.Wd.word{1n, b0}}, n => Fin(f(n))), h0)
    case 2n +b0 h0:
      Empty.absurd(P.In.byte(Some{Nt.Wd.word{2n, b0}}, n => Fin(f(n))), h0)
    case 3n +b0 h0:
      Empty.absurd(P.In.byte(Some{Nt.Wd.word{3n, b0}}, n => Fin(f(n))), h0)
    case 4n +b0 h0:
      Empty.absurd(P.In.byte(Some{Nt.Wd.word{4n, b0}}, n => Fin(f(n))), h0)
    case 5n +b0 h0:
      Empty.absurd(P.In.byte(Some{Nt.Wd.word{5n, b0}}, n => Fin(f(n))), h0)
    case 6n +b0 h0:
      Empty.absurd(P.In.byte(Some{Nt.Wd.word{6n, b0}}, n => Fin(f(n))), h0)
    case 7n +b0 h0:
      Empty.absurd(P.In.byte(Some{Nt.Wd.word{7n, b0}}, n => Fin(f(n))), h0)
    case 8n +b0 h0:
      (b0, ({==}, h0))
    case 9n+(+p) +b0 h0:
      Empty.absurd(P.In.byte(Some{Nt.Wd.word{9n+p, b0}}, n => Fin(f(n))), h0)

def f.byte(x: Maybe<&2, Nt.Wd>, -f: Word(8n) -> Nt.Res, h: Fin(Nt.Res.byte(x, f))) -> P.In.byte(x, n => Fin(f(n))):
  match x:
    case Some{Nt.Wd.word{+n, +b}}:
      f.byte.n(n, b, f, h)
    case Some{Nt.Wd.ptr{+a, +b, +c, +d}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.ptr{a, b, c, d}}, n => Fin(f(n))), h)
    case Some{Nt.Wd.ctor{+a}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.ctor{a}}, n => Fin(f(n))), h)
    case Some{Nt.Wd.odd{+a}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.odd{a}}, n => Fin(f(n))), h)
    case Some{Nt.Wd.lab{+a}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.lab{a}}, n => Fin(f(n))), h)
    case Some{Nt.Wd.rfl{}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.rfl{}}, n => Fin(f(n))), h)
    case Some{Nt.Wd.opq{}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.opq{}}, n => Fin(f(n))), h)
    case Some{Nt.Wd.nil{}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.nil{}}, n => Fin(f(n))), h)
    case Some{Nt.Wd.nat{+a}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.nat{a}}, n => Fin(f(n))), h)
    case Some{Nt.Wd.u32{+a}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.u32{a}}, n => Fin(f(n))), h)
    case Some{Nt.Wd.fun{+a}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.fun{a}}, n => Fin(f(n))), h)
    case Some{Nt.Wd.exp{+a}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.exp{a}}, n => Fin(f(n))), h)
    case Some{Nt.Wd.none{}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.none{}}, n => Fin(f(n))), h)
    case Some{Nt.Wd.hdr{+a, +b}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.hdr{a, b}}, n => Fin(f(n))), h)
    case Some{Nt.Wd.fwd{+a}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.fwd{a}}, n => Fin(f(n))), h)
    case Some{Nt.Wd.adr{+a}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.adr{a}}, n => Fin(f(n))), h)
    case Some{Nt.Wd.arr{+a, +b, +c, +d}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.arr{a, b, c, d}}, n => Fin(f(n))), h)
    case Some{Nt.Wd.flat{+a, +b}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.flat{a, b}}, n => Fin(f(n))), h)
    case Some{Nt.Wd.slot{+a, +b}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.slot{a, b}}, n => Fin(f(n))), h)
    case Some{Nt.Wd.raw{+a}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.raw{a}}, n => Fin(f(n))), h)
    case Some{Nt.Wd.num{+a}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.num{a}}, n => Fin(f(n))), h)
    case None{}:
      Empty.absurd(P.In.byte(None{}, n => Fin(f(n))), h)

# a test, and a word that may be there already
def p.if.at(x: Maybe<&2, Bool>, -F: Unit -> Data, -G: Unit -> Data, -k: Unit -> Bool, -m: Unit -> Bool, i: P.In.if(x, F, G), yes: F(Unit{}) -> T(k(Unit{})), no: G(Unit{}) -> T(m(Unit{}))) -> T(Ad.On.test(x, k, m)):
  match x:
    case Some{True{}}:
      yes(i)
    case Some{False{}}:
      no(i)
    case None{}:
      {==}

def p.if(+x0: Maybe<&2, Bool>, -x: Maybe<&2, Bool>, -F: Unit -> Data, -G: Unit -> Data, -k: Unit -> Bool, -m: Unit -> Bool, un: Co(Bool, x0, x), i: P.In.if(x0, F, G), yes: F(Unit{}) -> T(k(Unit{})), no: G(Unit{}) -> T(m(Unit{}))) -> T(Ad.On.test(x, k, m)):
  match un:
    case Inl{e}:
      Empty.absurd(T(Ad.On.test(x, k, m)), (%e : P.In.if(_, F, G); i))
    case Inr{Inl{e}}:
      %Equal.sym(Maybe<&2, Bool>, x, None{}, e) : T(Ad.On.test(_, k, m))
      {==}
    case Inr{Inr{e}}:
      %e : T(Ad.On.test(_, k, m))
      p.if.at(x0, F, G, k, m, i, yes, no)

def f.if(x: Maybe<&2, Bool>, -f: Unit -> Nt.Res, -g: Unit -> Nt.Res, h: Fin(Nt.Res.if(x, f, g))) -> P.In.if(x, u => Fin(f(u)), u => Fin(g(u))):
  match x:
    case Some{True{}}:
      h
    case Some{False{}}:
      h
    case None{}:
      h

def p.fix.at(x: Maybe<&2, Bool>, +a0: Maybe<&2, Nt.Wd>, -a: Maybe<&2, Nt.Wd>, -F: Nt.Wd -> Data, -G: Unit -> Data, -k: Nt.Wd -> Bool, -m: Unit -> Bool, ua: Co(Nt.Wd, a0, a), i: P.In.fix(x, a0, F, G), yes: @+w: Nt.Wd -> F(w) -> T(k(w)), no: G(Unit{}) -> T(m(Unit{}))) -> T(Ad.On.test(x, u => Ad.On.word(a, k), m)):
  match x:
    case Some{True{}}:
      p.word(a0, a, F, k, ua, i, yes)
    case Some{False{}}:
      no(i)
    case None{}:
      {==}

def p.fix(+x0: Maybe<&2, Bool>, -x: Maybe<&2, Bool>, +a0: Maybe<&2, Nt.Wd>, -a: Maybe<&2, Nt.Wd>, -F: Nt.Wd -> Data, -G: Unit -> Data, -k: Nt.Wd -> Bool, -m: Unit -> Bool, un: Co(Bool, x0, x), ua: Co(Nt.Wd, a0, a), i: P.In.fix(x0, a0, F, G), yes: @+w: Nt.Wd -> F(w) -> T(k(w)), no: G(Unit{}) -> T(m(Unit{}))) -> T(Ad.On.test(x, u => Ad.On.word(a, k), m)):
  match un:
    case Inl{e}:
      Empty.absurd(T(Ad.On.test(x, u => Ad.On.word(a, k), m)), (%e : P.In.fix(_, a0, F, G); i))
    case Inr{Inl{e}}:
      %Equal.sym(Maybe<&2, Bool>, x, None{}, e) : T(Ad.On.test(_, u => Ad.On.word(a, k), m))
      {==}
    case Inr{Inr{e}}:
      %e : T(Ad.On.test(_, u => Ad.On.word(a, k), m))
      p.fix.at(x0, a0, a, F, G, k, m, ua, i, yes, no)

def f.fix(x: Maybe<&2, Bool>, +a: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -g: Unit -> Nt.Res, h: Fin(Nt.Res.fix(x, a, f, g))) -> P.In.fix(x, a, w => Fin(f(w)), u => Fin(g(u))):
  match x:
    case Some{True{}}:
      f.word(a, f, h)
    case Some{False{}}:
      h
    case None{}:
      h

def f.goto.if(b: Bool, +c: Nt.Ins, -f: Nt.Ins -> Nt.Res, h: Fin(Nt.Res.goto.if(b, c, f))) -> P.In.code(Nt.Fun.code.if(b, c), w => Fin(f(w))):
  match b:
    case True{}:
      h
    case False{}:
      h

def f.goto(d: Maybe<&2, Nt.Fun>, +n: Nat, -f: Nt.Ins -> Nt.Res, h: Fin(Nt.Res.goto(d, n, f))) -> P.In.code(Nt.Fun.code(d, n), w => Fin(f(w))):
  match d:
    case Some{Nt.Fun{_, +m, +c}}:
      f.goto.if(Nat.is_eq(m, n), c, f, h)
    case None{}:
      h

# a function that is called
# -------------------------

def meet.same(b: Bool, +r: Nt.Res, h: Fin(Bool.pick(Nt.Res, b, r, Nt.Res.wrong{}))) -> Fin(r):
  match b:
    case True{}:
      h
    case False{}:
      Empty.absurd(Fin(r), h)

def meet.more(b: Bool, +c: Bool, +r: Nt.Res, h: Fin(Bool.pick(Nt.Res, b, Nt.Res.more{}, Bool.pick(Nt.Res, c, r, Nt.Res.wrong{})))) -> Fin(r):
  match b:
    case True{}:
      Empty.absurd(Fin(r), h)
    case False{}:
      meet.same(c, r, h)

def mark.ok(b: Bool, +all: Nt.Res, +r: Nt.Res, h: Fin(Bool.pick(Nt.Res, b, Ck.Meet(all, r), Nt.Res.wrong{}))) -> P.And(T(b), Fin(r)):
  match b:
    case True{}:
      ({==}, meet.more(Ck.Is.more(all) || Ck.Is.more(r), Sm.Same(all, r), r, h))
    case False{}:
      Empty.absurd(P.And(T(False{}), Fin(r)), h)

def mark.two(-b: Bool, -c: Bool, -r: Nt.Res, -k: Bool, h: P.And(T(b), Fin(r)), l: T(b) -> T(c), m: Fin(r) -> T(k)) -> P.And(T(c), T(k)):
  (x, y) = h
  (l(x), m(y))

def both(a: Bool, -b: Bool, h: P.And(T(a), T(b))) -> T(a && b):
  (x, y) = h
  K.and.i(a, b, x, y)

def mark(e: Maybe<&2, Bm.Entry>, +pt: Aw.Part, +q0: Ck.Rule, +ba: Bars(pt, q0), +ps: List<&2, Sp.Spot>, +all: Nt.Res, go: @+ws: Ad.Wds() -> @+s: Nt.State -> Nt.Res, -k: @+ws: Ad.Wds() -> @+s: Nt.State -> Bool, h: Fin(Ck.Mark.run(e, Ck.Spots.ok(q0, ps), all, go)), next: @+ws: Ad.Wds() -> @+s: Nt.State -> Fin(go(ws)(s)) -> T(k(ws)(s))) -> T(Aw.At.clears(pt, ps) && Ad.On.mark(e, k)):
  match e:
    case Some{Bm.Entry{+ws, +s}}:
      both(Aw.At.clears(pt, ps), k(ws)(s), mark.two(Ck.Spots.ok(q0, ps), Aw.At.clears(pt, ps), go(ws)(s), k(ws)(s), mark.ok(Ck.Spots.ok(q0, ps), all, go(ws)(s), h), +x => clears.ok(pt, q0, ps, ba, x), next(ws)(s)))
    case None{}:
      Empty.absurd(T(Aw.At.clears(pt, ps) && Ad.On.mark(None{}, k)), h)

def called.if(b: Bool, +pt: Aw.Part, +q0: Ck.Rule, +ba: Bars(pt, q0), +f: Nt.Fn, +ws: Ad.Wds(), +s: Nt.State, +all: Nt.Res, go: @+ws: Ad.Wds() -> @+s: Nt.State -> Nt.Res, -k: @+ws: Ad.Wds() -> @+s: Nt.State -> Bool, h: Fin(Ck.Call.if(b, q0, f, ws, s, all, go)), next: @+ws: Ad.Wds() -> @+s: Nt.State -> Fin(go(ws)(s)) -> T(k(ws)(s))) -> T(Aw.On.call(b, pt, f, ws, s, k)):
  match b:
    case True{}:
      mark(Bm.Fn.entry(f, ws, s), pt, q0, ba, Bm.Fn.writes(f, ws, s), all, go, k, h, next)
    case False{}:
      next(ws)(s)(h)

def called(+pt: Aw.Part, +q0: Ck.Rule, +q: Ck.Rule, +ba: Bars(pt, q0), +mo: Marks(q0, q), +f: Nt.Fn, +ws: Ad.Wds(), +s: Nt.State, +all: Nt.Res, go: @+ws: Ad.Wds() -> @+s: Nt.State -> Nt.Res, -k: @+ws: Ad.Wds() -> @+s: Nt.State -> Bool, h: Fin(Ck.Call.run(q0, f, ws, s, all, go)), next: @+ws: Ad.Wds() -> @+s: Nt.State -> Fin(go(ws)(s)) -> T(k(ws)(s))) -> T(Aw.On.call(Ck.Marked(q, f), pt, f, ws, s, k)):
  %marked(q0, q, f, mo) : T(Aw.On.call(_, pt, f, ws, s, k))
  called.if(Ck.Marked(q0, f), pt, q0, ba, f, ws, s, all, go, k, h, next)

# the function of a jump: it is the stop, or the run goes on in it
# ----------------------------------------------------------------

def left(g: P.Stop) -> Nat:
  match g:
    case P.Stop{j, _, _, _}:
      j

def enter.if(b: Bool, +p: Nat, +f: Nt.Fn, +ws: Ad.Wds(), +s: Nt.State, +j: Nat, +f9: Nt.Fn, +us: Ad.Wds(), +t: Nt.State, -G: Data, -k: Bool, h: P.Pick(b, {P.Stop{p, f, ws, s} == P.Stop{j, f9, us, t} : P.Stop}, G), next: G -> T(k)) -> T(Ad.Here(Some{j}, p) || k):
  match b:
    case True{}:
      or.l(Nat.is_le(p, j), k, (%Equal.cong(P.Stop, Nat, g => left(g), P.Stop{p, f, ws, s}, P.Stop{j, f9, us, t}, h) : T(Nat.is_le(p, _)); K.le.refl(p)))
    case False{}:
      or.r(Nat.is_le(p, j), k, next(h))

def enter(+q0: Ck.Rule, -x: Maybe<&2, Nt.Ins>, +p: Nat, +f: Nt.Fn, +ws: Ad.Wds(), +s: Nt.State, +fs: P.Fs(), +j: Nat, +f9: Nt.Fn, +us: Ad.Wds(), +t: Nt.State, -G: Nt.Ins -> Data, -k: Nt.Ins -> Bool, un: Co(Nt.Ins, Nt.Fun.code(Ck.Plain.find(q0, fs, f), List.length(&2, Nt.Wd, ws)), x), h: Pc.Enter(q0, p, f, ws, s, fs, P.Stop{j, f9, us, t}, G), next: @+b: Nt.Ins -> G(b) -> T(k(b))) -> T(Ad.Here(Some{j}, p) || Ad.On.code(x, k)):
  (+c, (+e, (+b, i))) = h
  enter.if(b, p, f, ws, s, j, f9, us, t, G(c), Ad.On.code(x, k), i, +g => p.code(Nt.Fun.code(Ck.Plain.find(q0, fs, f), List.length(&2, Nt.Wd, ws)), x, d => {d == c : Nt.Ins}, k, un, (%Equal.sym(Maybe<&2, Nt.Ins>, Nt.Fun.code(Ck.Plain.find(q0, fs, f), List.length(&2, Nt.Wd, ws)), Some{c}, e) : P.In.code(_, d => {d == c : Nt.Ins}); {==}), +d => ed => (%Equal.sym(Nt.Ins, d, c, ed) : T(k(_)); next(c)(g))))

def enter.named(+q0: Ck.Rule, +q: Ck.Rule, +mo: Marks(q0, q), +v: Nt.Wd, +p: Nat, +ws: Ad.Wds(), +s: Nt.State, +fs: P.Fs(), +j: Nat, +f9: Nt.Fn, +us: Ad.Wds(), +t: Nt.State, -G: Nt.Ins -> Data, -k: Nt.Ins -> Bool, h: Sigma<&2, &2, Nt.Fn, f => P.And({Nt.Wd.fn(v) == Some{f} : Maybe<&2, Nt.Fn>}, Pc.Enter(q0, p, f, ws, s, fs, P.Stop{j, f9, us, t}, G))>, next: @+b: Nt.Ins -> G(b) -> T(k(b))) -> T(Ad.Here(Some{j}, p) || Ad.On.fn(Ck.Plain.named(q, fs, Nt.Wd.fn(v)), List.length(&2, Nt.Wd, ws), k)):
  (+f, (a, i)) = h
  %Equal.sym(Maybe<&2, Nt.Fn>, Nt.Wd.fn(v), Some{f}, a) : T(Ad.Here(Some{j}, p) || Ad.On.fn(Ck.Plain.named(q, fs, _), List.length(&2, Nt.Wd, ws), k))
  enter(q0, Nt.Fun.code(Ck.Plain.find(q, fs, f), List.length(&2, Nt.Wd, ws)), p, f, ws, s, fs, j, f9, us, t, G, k, c.code(q0, q, fs, f, List.length(&2, Nt.Wd, ws)), i, next)

# Two checks at one step
# ----------------------

def put.by(+x0: Maybe<&2, Nt.Wd>, +pt: Aw.Part, +q0: Ck.Rule, +s: Nt.State, +p9: Nt.Place, -g: Word(8n) -> Nt.State -> Data, +ba: Bars(pt, q0), i: P.In.byte(x0, b => P.In.state(Ck.State.put(q0, s, p9, b), g(b)))) -> T(Aw.At.put(pt, p9)):
  (+b, (_, j)) = i
  may.put(p9, pt, q0, s, b, g(b), ba, j)

def in.byte.by(-x0: Maybe<&2, Nt.Wd>, +q0: Ck.Rule, +s: Nt.State, +p9: Nt.Place, -f: Nt.State -> Nt.Res, h: P.In.byte(x0, b => Fin(Nt.Res.state(Ck.State.put(q0, s, p9, b), f)))) -> P.In.byte(x0, b => P.In.state(Ck.State.put(q0, s, p9, b), s2 => Fin(f(s2)))):
  (+b, (e, j)) = h
  (b, (e, f.state(Ck.State.put(q0, s, p9, b), f, j)))

def in.byte.state(+x0: Maybe<&2, Nt.Wd>, +q0: Ck.Rule, +s: Nt.State, +p9: Nt.Place, -f: Nt.State -> Nt.Res, h: Fin(Nt.Res.byte(x0, b => Nt.Res.state(Ck.State.put(q0, s, p9, b), f)))) -> P.In.byte(x0, b => P.In.state(Ck.State.put(q0, s, p9, b), s2 => Fin(f(s2)))):
  in.byte.by(x0, q0, s, p9, f, f.byte(x0, b => Nt.Res.state(Ck.State.put(q0, s, p9, b), f), h))

def need.both(+pt: Aw.Part, +q0: Ck.Rule, +q: Ck.Rule, +ba: Bars(pt, q0), +x0: Nt.Res, +x: Nt.Res, -g: Nt.Wd -> Nt.State -> Data, a: Bool, -k: Nt.Wd -> Nt.State -> Bool, un: Cor(x0, x), +i: Need(x0, g), l: Fin(x0) -> T(a), next: @+w: Nt.Wd -> @+s: Nt.State -> g(w)(s) -> T(k(w)(s))) -> T(a && Ad.On.need(x, k)):
  K.and.i(a, Ad.On.need(x, k), l(need.fin(x0, g, i)), p.need(x0, x, g, k, un, i, next))

# The runs
# --------

# FACT: the run with q0 returns
def ends(+pt: Aw.Part, +q0: Ck.Rule, +q: Ck.Rule, +ba: Bars(pt, q0), +mo: Marks(q0, q), n: Nat, c: Nt.Ins, +j: Maybe<&2, Nat>, +ls: Ad.Wds(), +s: Nt.State, +fs: P.Fs(), h: Fin(Ck.Ins.run(q0, n, c, ls, s, fs))) -> T(Aw.Walk(pt, q, n, c, j, ls, s, fs)):
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      p.word(Ck.State.exp(q0, s, e, ls), Ck.State.exp(q, s, e, ls), w => Fin(Ck.Ins.run(q0, n0, d, Nt.Wds.snoc(ls, w), s, fs)), +w => Aw.Walk(pt, q, n0, d, j, Nt.Wds.snoc(ls, w), s, fs), c.exp(q0, q, s, e, ls), f.word(Ck.State.exp(q0, s, e, ls), w => Ck.Ins.run(q0, n0, d, Nt.Wds.snoc(ls, w), s, fs), h), +w => +i1word => ends(pt, q0, q, ba, mo, n0, d, j, Nt.Wds.snoc(ls, w), s, fs, i1word))
    case +n0 Nt.Ins.if{+o, +x, +y, +a9, +b9}:
      p.if(Ck.State.test(q0, s, o, x, y, ls), Ck.State.test(q, s, o, x, y, ls), u => Fin(Ck.Ins.run(q0, n0, a9, ls, s, fs)), u => Fin(Ck.Ins.run(q0, n0, b9, ls, s, fs)), u => Aw.Walk(pt, q, n0, a9, j, ls, s, fs), u => Aw.Walk(pt, q, n0, b9, j, ls, s, fs), c.test(q0, q, s, o, x, y, ls), f.if(Ck.State.test(q0, s, o, x, y, ls), u => Ck.Ins.run(q0, n0, a9, ls, s, fs), u => Ck.Ins.run(q0, n0, b9, ls, s, fs), h), +i => ends(pt, q0, q, ba, mo, n0, a9, j, ls, s, fs, i), +i => ends(pt, q0, q, ba, mo, n0, b9, j, ls, s, fs, i))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      p.words(Ck.State.exps(q0, s, es, ls), Ck.State.exps(q, s, es, ls), ws => Fin(Nt.Res.made(Ck.State.cell(q0, s, t, ws), w => s2 => Ck.Ins.run(q0, n0, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => (Aw.At.clears(pt, [Sp.Spot{Ck.State.next(s), List.length(&2, Nt.Wd, ws)}]) && Ad.On.made(Ck.State.cell(q, s, t, ws), +w => +s2 => (Aw.At.frame(pt, w) && Aw.Walk(pt, q, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs)))), c.exps(q0, q, s, es, ls), f.words(Ck.State.exps(q0, s, es, ls), ws => Nt.Res.made(Ck.State.cell(q0, s, t, ws), w => s2 => Ck.Ins.run(q0, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), h), +ws => +i1words => K.and.i(Aw.At.clears(pt, [Sp.Spot{Ck.State.next(s), List.length(&2, Nt.Wd, ws)}]), Ad.On.made(Ck.State.cell(q, s, t, ws), +w => +s2 => (Aw.At.frame(pt, w) && Aw.Walk(pt, q, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs))), may.cell(pt, q0, s, t, ws, w => s2 => Fin(Ck.Ins.run(q0, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), ba, f.made(Ck.State.cell(q0, s, t, ws), w => s2 => Ck.Ins.run(q0, n0, d, Nt.Wds.snoc(ls, w), s2, fs), i1words)), p.made(Ck.State.cell(q0, s, t, ws), Ck.State.cell(q, s, t, ws), w => s2 => Fin(Ck.Ins.run(q0, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), +w => +s2 => (Aw.At.frame(pt, w) && Aw.Walk(pt, q, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs)), c.cell(q0, q, s, t, ws), f.made(Ck.State.cell(q0, s, t, ws), w => s2 => Ck.Ins.run(q0, n0, d, Nt.Wds.snoc(ls, w), s2, fs), i1words), +w => +s2 => +i2made => K.and.i(Aw.At.frame(pt, w), Aw.Walk(pt, q, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs), frame.ok(pt, q0, w, ba), ends(pt, q0, q, ba, mo, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs, i2made)))))
    case +n0 Nt.Ins.store{+a, +i9, +e, +d}:
      p.adr(Nt.Wd.plus(Ck.State.exp(q0, s, a, ls), i9), Nt.Wd.plus(Ck.State.exp(q, s, a, ls), i9), b => Fin(Nt.Res.word(Ck.State.exp(q0, s, e, ls), w => Nt.Res.state(Ck.State.store(q0, s, b, w), s2 => Ck.Ins.run(q0, n0, d, ls, s2, fs)))), +b => Ad.On.word(Ck.State.exp(q, s, e, ls), +w => (Aw.At.store(pt, b, w) && Ad.On.state(Ck.State.store(q, s, b, w), +s2 => Aw.Walk(pt, q, n0, d, j, ls, s2, fs)))), c.adr(q0, q, s, a, ls, i9), f.adr(Nt.Wd.plus(Ck.State.exp(q0, s, a, ls), i9), b => Nt.Res.word(Ck.State.exp(q0, s, e, ls), w => Nt.Res.state(Ck.State.store(q0, s, b, w), s2 => Ck.Ins.run(q0, n0, d, ls, s2, fs))), h), +b => +i1adr => p.word(Ck.State.exp(q0, s, e, ls), Ck.State.exp(q, s, e, ls), w => Fin(Nt.Res.state(Ck.State.store(q0, s, b, w), s2 => Ck.Ins.run(q0, n0, d, ls, s2, fs))), +w => (Aw.At.store(pt, b, w) && Ad.On.state(Ck.State.store(q, s, b, w), +s2 => Aw.Walk(pt, q, n0, d, j, ls, s2, fs))), c.exp(q0, q, s, e, ls), f.word(Ck.State.exp(q0, s, e, ls), w => Nt.Res.state(Ck.State.store(q0, s, b, w), s2 => Ck.Ins.run(q0, n0, d, ls, s2, fs)), i1adr), +w => +i1word => K.and.i(Aw.At.store(pt, b, w), Ad.On.state(Ck.State.store(q, s, b, w), +s2 => Aw.Walk(pt, q, n0, d, j, ls, s2, fs)), store.ok(pt, q0, b, w, ba, may.state(Ck.Put.ok(q0, b), Nt.State.store(s, b, w), s2 => Fin(Ck.Ins.run(q0, n0, d, ls, s2, fs)), f.state(Ck.State.store(q0, s, b, w), s2 => Ck.Ins.run(q0, n0, d, ls, s2, fs), i1word))), p.state(Ck.State.store(q0, s, b, w), Ck.State.store(q, s, b, w), s2 => Fin(Ck.Ins.run(q0, n0, d, ls, s2, fs)), +s2 => Aw.Walk(pt, q, n0, d, j, ls, s2, fs), c.store(q0, q, s, b, w), f.state(Ck.State.store(q0, s, b, w), s2 => Ck.Ins.run(q0, n0, d, ls, s2, fs), i1word), +s2 => +i1state => ends(pt, q0, q, ba, mo, n0, d, j, ls, s2, fs, i1state)))))
    case +n0 Nt.Ins.set{+i9, +e, +d}:
      p.word(Ck.State.exp(q0, s, e, ls), Ck.State.exp(q, s, e, ls), w => Fin(Ck.Ins.run(q0, n0, d, ls, Nt.State.set(s, i9, w), fs)), +w => (Aw.At.set(pt, i9, w, s) && Aw.Walk(pt, q, n0, d, j, ls, Nt.State.set(s, i9, w), fs)), c.exp(q0, q, s, e, ls), f.word(Ck.State.exp(q0, s, e, ls), w => Ck.Ins.run(q0, n0, d, ls, Nt.State.set(s, i9, w), fs), h), +w => +i1word => K.and.i(Aw.At.set(pt, i9, w, s), Aw.Walk(pt, q, n0, d, j, ls, Nt.State.set(s, i9, w), fs), set.ok(pt, q0, i9, w, s, ba), ends(pt, q0, q, ba, mo, n0, d, j, ls, Nt.State.set(s, i9, w), fs, i1word)))
    case +n0 Nt.Ins.put{+a, +x, +e, +d}:
      p.place(Nt.Wd.place(Ck.State.exp(q0, s, a, ls), Ck.State.exp(q0, s, x, ls)), Nt.Wd.place(Ck.State.exp(q, s, a, ls), Ck.State.exp(q, s, x, ls)), p9 => Fin(Nt.Res.byte(Ck.State.exp(q0, s, e, ls), b => Nt.Res.state(Ck.State.put(q0, s, p9, b), s2 => Ck.Ins.run(q0, n0, d, ls, s2, fs)))), +p9 => (Aw.At.put(pt, p9) && Ad.On.byte(Ck.State.exp(q, s, e, ls), +b => Ad.On.state(Ck.State.put(q, s, p9, b), +s2 => Aw.Walk(pt, q, n0, d, j, ls, s2, fs)))), c.place(q0, q, s, a, x, ls), f.place(Nt.Wd.place(Ck.State.exp(q0, s, a, ls), Ck.State.exp(q0, s, x, ls)), p9 => Nt.Res.byte(Ck.State.exp(q0, s, e, ls), b => Nt.Res.state(Ck.State.put(q0, s, p9, b), s2 => Ck.Ins.run(q0, n0, d, ls, s2, fs))), h), +p9 => +i1place => K.and.i(Aw.At.put(pt, p9), Ad.On.byte(Ck.State.exp(q, s, e, ls), +b => Ad.On.state(Ck.State.put(q, s, p9, b), +s2 => Aw.Walk(pt, q, n0, d, j, ls, s2, fs))), put.by(Ck.State.exp(q0, s, e, ls), pt, q0, s, p9, b => s2 => Fin(Ck.Ins.run(q0, n0, d, ls, s2, fs)), ba, in.byte.state(Ck.State.exp(q0, s, e, ls), q0, s, p9, s2 => Ck.Ins.run(q0, n0, d, ls, s2, fs), i1place)), p.byte(Ck.State.exp(q0, s, e, ls), Ck.State.exp(q, s, e, ls), b => Fin(Nt.Res.state(Ck.State.put(q0, s, p9, b), s2 => Ck.Ins.run(q0, n0, d, ls, s2, fs))), +b => Ad.On.state(Ck.State.put(q, s, p9, b), +s2 => Aw.Walk(pt, q, n0, d, j, ls, s2, fs)), c.exp(q0, q, s, e, ls), f.byte(Ck.State.exp(q0, s, e, ls), b => Nt.Res.state(Ck.State.put(q0, s, p9, b), s2 => Ck.Ins.run(q0, n0, d, ls, s2, fs)), i1place), +b => +i1byte => p.state(Ck.State.put(q0, s, p9, b), Ck.State.put(q, s, p9, b), s2 => Fin(Ck.Ins.run(q0, n0, d, ls, s2, fs)), +s2 => Aw.Walk(pt, q, n0, d, j, ls, s2, fs), c.put(q0, q, s, p9, b), f.state(Ck.State.put(q0, s, p9, b), s2 => Ck.Ins.run(q0, n0, d, ls, s2, fs), i1byte), +s2 => +i1state => ends(pt, q0, q, ba, mo, n0, d, j, ls, s2, fs, i1state)))))
    case +n0 Nt.Ins.grow{+e, +d}:
      p.num(Ck.State.exp(q0, s, e, ls), Ck.State.exp(q, s, e, ls), k0 => Fin(Nt.Res.made(Nt.State.grow(s, k0), w => s2 => Ck.Ins.run(q0, n0, d, Nt.Wds.snoc(ls, w), s2, fs))), +k0 => Ad.On.made(Nt.State.grow(s, k0), +w => +s2 => Aw.Walk(pt, q, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs)), c.exp(q0, q, s, e, ls), f.num(Ck.State.exp(q0, s, e, ls), k0 => Nt.Res.made(Nt.State.grow(s, k0), w => s2 => Ck.Ins.run(q0, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), h), +k0 => +i1num => p.made(Nt.State.grow(s, k0), Nt.State.grow(s, k0), w => s2 => Fin(Ck.Ins.run(q0, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), +w => +s2 => Aw.Walk(pt, q, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs), Inr{Inr{{==}}}, f.made(Nt.State.grow(s, k0), w => s2 => Ck.Ins.run(q0, n0, d, Nt.Wds.snoc(ls, w), s2, fs), i1num), +w => +s2 => +i2made => ends(pt, q0, q, ba, mo, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs, i2made)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      p.num(Ck.State.exp(q0, s, e, ls), Ck.State.exp(q, s, e, ls), k0 => Fin(Nt.Res.made(Nt.State.flat.grow(s, k0), w => s2 => Ck.Ins.run(q0, n0, d, Nt.Wds.snoc(ls, w), s2, fs))), +k0 => Ad.On.made(Nt.State.flat.grow(s, k0), +w => +s2 => Aw.Walk(pt, q, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs)), c.exp(q0, q, s, e, ls), f.num(Ck.State.exp(q0, s, e, ls), k0 => Nt.Res.made(Nt.State.flat.grow(s, k0), w => s2 => Ck.Ins.run(q0, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), h), +k0 => +i1num => p.made(Nt.State.flat.grow(s, k0), Nt.State.flat.grow(s, k0), w => s2 => Fin(Ck.Ins.run(q0, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), +w => +s2 => Aw.Walk(pt, q, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs), Inr{Inr{{==}}}, f.made(Nt.State.flat.grow(s, k0), w => s2 => Ck.Ins.run(q0, n0, d, Nt.Wds.snoc(ls, w), s2, fs), i1num), +w => +s2 => +i2made => ends(pt, q0, q, ba, mo, n0, d, j, Nt.Wds.snoc(ls, w), s2, fs, i2made)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      p.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(q0, s, e, ls)), Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(q, s, e, ls)), w => Fin(Ck.Ins.run(q0, n0, d, Nt.Wds.snoc(ls, w), s, fs)), +w => Aw.Walk(pt, q, n0, d, j, Nt.Wds.snoc(ls, w), s, fs), c.flat(q0, q, s, e, ls), f.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(q0, s, e, ls)), w => Ck.Ins.run(q0, n0, d, Nt.Wds.snoc(ls, w), s, fs), h), +w => +i1word => ends(pt, q0, q, ba, mo, n0, d, j, Nt.Wds.snoc(ls, w), s, fs, i1word))
    case +n0 Nt.Ins.flat_set{+a, +e, +d}:
      p.word(Ck.State.exp(q0, s, e, ls), Ck.State.exp(q, s, e, ls), w => Fin(Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(q0, s, a, ls), w), s), s2 => Ck.Ins.run(q0, n0, d, ls, s2, fs))), +w => Ad.On.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(q, s, a, ls), w), s), +s2 => Aw.Walk(pt, q, n0, d, j, ls, s2, fs)), c.exp(q0, q, s, e, ls), f.word(Ck.State.exp(q0, s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(q0, s, a, ls), w), s), s2 => Ck.Ins.run(q0, n0, d, ls, s2, fs)), h), +w => +i1word => p.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(q0, s, a, ls), w), s), Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(q, s, a, ls), w), s), s2 => Fin(Ck.Ins.run(q0, n0, d, ls, s2, fs)), +s2 => Aw.Walk(pt, q, n0, d, j, ls, s2, fs), c.set(q0, q, s, a, ls, w), f.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(q0, s, a, ls), w), s), s2 => Ck.Ins.run(q0, n0, d, ls, s2, fs), i1word), +s2 => +i1state => ends(pt, q0, q, ba, mo, n0, d, j, ls, s2, fs, i1state)))
    case 0n Nt.Ins.call{_, _, _}:
      {==}
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      p.words(Ck.State.exps(q0, s, es, ls), Ck.State.exps(q, s, es, ls), ws => Fin(Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Ck.Call.run(q0, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(q0, p, b, ws2, s0, fs)), w => s2 => Ck.Ins.run(q0, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), +ws => Ad.On.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => (Aw.On.call(Ck.Marked(q, Nt.Fn.rt{f}), pt, Nt.Fn.rt{f}, ws, s, +ws2 => +s0 => Aw.Walk(pt, q, p, b, None{}, ws2, s0, fs)) && Ad.On.then(Ck.Call.run(q, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(q, p, b, ws2, s0, fs)), +w => +s2 => Aw.Walk(pt, q, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs)))), c.exps(q0, q, s, es, ls), f.words(Ck.State.exps(q0, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Ck.Call.run(q0, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(q0, p, b, ws2, s0, fs)), w => s2 => Ck.Ins.run(q0, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), h), +ws => +i1words => p.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Fin(Nt.Res.then(Ck.Call.run(q0, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(q0, p, b, ws2, s0, fs)), w => s2 => Ck.Ins.run(q0, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +b => (Aw.On.call(Ck.Marked(q, Nt.Fn.rt{f}), pt, Nt.Fn.rt{f}, ws, s, +ws2 => +s0 => Aw.Walk(pt, q, p, b, None{}, ws2, s0, fs)) && Ad.On.then(Ck.Call.run(q, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(q, p, b, ws2, s0, fs)), +w => +s2 => Aw.Walk(pt, q, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs))), Inr{Inr{{==}}}, f.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Ck.Call.run(q0, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(q0, p, b, ws2, s0, fs)), w => s2 => Ck.Ins.run(q0, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), i1words), +b => +i1code => K.and.i(Aw.On.call(Ck.Marked(q, Nt.Fn.rt{f}), pt, Nt.Fn.rt{f}, ws, s, +ws2 => +s0 => Aw.Walk(pt, q, p, b, None{}, ws2, s0, fs)), Ad.On.then(Ck.Call.run(q, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(q, p, b, ws2, s0, fs)), +w => +s2 => Aw.Walk(pt, q, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs)), called(pt, q0, q, ba, mo, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(q0, p, b, ws2, s0, fs), +ws2 => +s0 => Aw.Walk(pt, q, p, b, None{}, ws2, s0, fs), then.fin(Ck.Call.run(q0, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(q0, p, b, ws2, s0, fs)), w => s2 => Fin(Ck.Ins.run(q0, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), f.then(Ck.Call.run(q0, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(q0, p, b, ws2, s0, fs)), w => s2 => Ck.Ins.run(q0, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), i1code)), +ws2 => +s0 => +i9 => ends(pt, q0, q, ba, mo, p, b, None{}, ws2, s0, fs, i9)), p.then(Ck.Call.run(q0, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(q0, p, b, ws2, s0, fs)), Ck.Call.run(q, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(q, p, b, ws2, s0, fs)), w => s2 => Fin(Ck.Ins.run(q0, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), +w => +s2 => Aw.Walk(pt, q, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs), c.call(q0, q, Nt.Fn.rt{f}, p, b, ws, s, fs), f.then(Ck.Call.run(q0, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(q0, p, b, ws2, s0, fs)), w => s2 => Ck.Ins.run(q0, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), i1code), +w => +s2 => +i2then => ends(pt, q0, q, ba, mo, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs, i2then)))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, _, _, +d}:
      p.fix(Ck.State.test(q0, s, o, x, y, ls), Ck.State.test(q, s, o, x, y, ls), Ck.State.exp(q0, s, a, ls), Ck.State.exp(q, s, a, ls), w => Fin(Ck.Ins.run(q0, 0n, d, Nt.Wds.snoc(ls, w), s, fs)), u => Empty, w => Aw.Walk(pt, q, 0n, d, j, Nt.Wds.snoc(ls, w), s, fs), u => True{}, c.test(q0, q, s, o, x, y, ls), c.exp(q0, q, s, a, ls), f.fix(Ck.State.test(q0, s, o, x, y, ls), Ck.State.exp(q0, s, a, ls), w => Ck.Ins.run(q0, 0n, d, Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.more{}, h), +w => +i => ends(pt, q0, q, ba, mo, 0n, d, j, Nt.Wds.snoc(ls, w), s, fs, i), +i => {==})
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      p.fix(Ck.State.test(q0, s, o, x, y, ls), Ck.State.test(q, s, o, x, y, ls), Ck.State.exp(q0, s, a, ls), Ck.State.exp(q, s, a, ls), w => Fin(Ck.Ins.run(q0, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs)), u => Fin(Nt.Res.words(Ck.State.exps(q0, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(q0, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(q0, p, b, ws, s, fs), w => s2 => Ck.Ins.run(q0, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))))), w => Aw.Walk(pt, q, 1n+p, d, j, Nt.Wds.snoc(ls, w), s, fs), u => Ad.On.words(Ck.State.exps(q, s, es, ls), +ws => Ad.On.code(Nt.Fun.code(Ck.Plain.find(q, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => (Aw.Walk(pt, q, p, b, None{}, ws, s, fs) && Ad.On.need(Ck.Ins.run(q, p, b, ws, s, fs), w => s2 => Aw.Walk(pt, q, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs))))), c.test(q0, q, s, o, x, y, ls), c.exp(q0, q, s, a, ls), f.fix(Ck.State.test(q0, s, o, x, y, ls), Ck.State.exp(q0, s, a, ls), w => Ck.Ins.run(q0, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.words(Ck.State.exps(q0, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(q0, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(q0, p, b, ws, s, fs), w => s2 => Ck.Ins.run(q0, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), h), +w => +i => ends(pt, q0, q, ba, mo, 1n+p, d, j, Nt.Wds.snoc(ls, w), s, fs, i), +i => p.words(Ck.State.exps(q0, s, es, ls), Ck.State.exps(q, s, es, ls), ws => Fin(Nt.Res.code(Nt.Fun.code(Ck.Plain.find(q0, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(q0, p, b, ws, s, fs), w => s2 => Ck.Ins.run(q0, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), +ws => Ad.On.code(Nt.Fun.code(Ck.Plain.find(q, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => (Aw.Walk(pt, q, p, b, None{}, ws, s, fs) && Ad.On.need(Ck.Ins.run(q, p, b, ws, s, fs), w => s2 => Aw.Walk(pt, q, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs)))), c.exps(q0, q, s, es, ls), f.words(Ck.State.exps(q0, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(q0, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(q0, p, b, ws, s, fs), w => s2 => Ck.Ins.run(q0, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), i), +ws => +i1words => p.code(Nt.Fun.code(Ck.Plain.find(q0, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), Nt.Fun.code(Ck.Plain.find(q, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Fin(Nt.Res.need(Ck.Ins.run(q0, p, b, ws, s, fs), w => s2 => Ck.Ins.run(q0, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +b => (Aw.Walk(pt, q, p, b, None{}, ws, s, fs) && Ad.On.need(Ck.Ins.run(q, p, b, ws, s, fs), w => s2 => Aw.Walk(pt, q, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs))), c.code(q0, q, fs, Nt.Fn.rt{f}, List.length(&2, Nt.Wd, ws)), f.code(Nt.Fun.code(Ck.Plain.find(q0, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(q0, p, b, ws, s, fs), w => s2 => Ck.Ins.run(q0, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), i1words), +b => +i1code => need.both(pt, q0, q, ba, Ck.Ins.run(q0, p, b, ws, s, fs), Ck.Ins.run(q, p, b, ws, s, fs), w => s2 => Fin(Ck.Ins.run(q0, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), Aw.Walk(pt, q, p, b, None{}, ws, s, fs), w => s2 => Aw.Walk(pt, q, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs), c.ins(q0, q, p, b, ws, s, fs), f.need(Ck.Ins.run(q0, p, b, ws, s, fs), w => s2 => Ck.Ins.run(q0, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), i1code), +i9 => ends(pt, q0, q, ba, mo, p, b, None{}, ws, s, fs, i9), +w => +s2 => +i9 => ends(pt, q0, q, ba, mo, 1n+p, d, j, Nt.Wds.snoc(ls, w), s2, fs, i9)))))
    case 0n Nt.Ins.jump{_, _}:
      {==}
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      p.words(Ck.State.exps(q0, s, es, ls), Ck.State.exps(q, s, es, ls), ws => Fin(Nt.Res.code(Nt.Fun.code(Ck.Plain.find(q0, fs, f), List.length(&2, Nt.Wd, ws)), b => Ck.Ins.run(q0, p, b, ws, s, fs))), +ws => (Aw.At.last(pt, ws) && (Ad.Here(j, p) || Ad.On.code(Nt.Fun.code(Ck.Plain.find(q, fs, f), List.length(&2, Nt.Wd, ws)), b => Aw.Walk(pt, q, p, b, j, ws, s, fs)))), c.exps(q0, q, s, es, ls), f.words(Ck.State.exps(q0, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(q0, fs, f), List.length(&2, Nt.Wd, ws)), b => Ck.Ins.run(q0, p, b, ws, s, fs)), h), +ws => +i1words => K.and.i(Aw.At.last(pt, ws), (Ad.Here(j, p) || Ad.On.code(Nt.Fun.code(Ck.Plain.find(q, fs, f), List.length(&2, Nt.Wd, ws)), b => Aw.Walk(pt, q, p, b, j, ws, s, fs))), last.ok(pt, q0, ws, ba), or.r(Ad.Here(j, p), Ad.On.code(Nt.Fun.code(Ck.Plain.find(q, fs, f), List.length(&2, Nt.Wd, ws)), b => Aw.Walk(pt, q, p, b, j, ws, s, fs)), p.code(Nt.Fun.code(Ck.Plain.find(q0, fs, f), List.length(&2, Nt.Wd, ws)), Nt.Fun.code(Ck.Plain.find(q, fs, f), List.length(&2, Nt.Wd, ws)), b => Fin(Ck.Ins.run(q0, p, b, ws, s, fs)), b => Aw.Walk(pt, q, p, b, j, ws, s, fs), c.code(q0, q, fs, f, List.length(&2, Nt.Wd, ws)), f.code(Nt.Fun.code(Ck.Plain.find(q0, fs, f), List.length(&2, Nt.Wd, ws)), b => Ck.Ins.run(q0, p, b, ws, s, fs), i1words), +b => +i9 => ends(pt, q0, q, ba, mo, p, b, j, ws, s, fs, i9)))))
    case 0n Nt.Ins.goto{_, _}:
      {==}
    case 1n+(+p) Nt.Ins.goto{+i8, +es}:
      p.words(Ck.State.exps(q0, s, es, ls), Ck.State.exps(q, s, es, ls), ws => Fin(Nt.Res.word(Ck.State.exp(q0, s, i8, ls), v => Nt.Res.goto(Ck.Plain.named(q0, fs, Nt.Wd.fn(v)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(q0, p, b, ws, s, fs)))), +ws => Ad.On.word(Ck.State.exp(q, s, i8, ls), +v => (Aw.At.last(pt, ws) && (Ad.Here(j, p) || Ad.On.code(Nt.Fun.code(Ck.Plain.named(q, fs, Nt.Wd.fn(v)), List.length(&2, Nt.Wd, ws)), b => Aw.Walk(pt, q, p, b, j, ws, s, fs))))), c.exps(q0, q, s, es, ls), f.words(Ck.State.exps(q0, s, es, ls), ws => Nt.Res.word(Ck.State.exp(q0, s, i8, ls), v => Nt.Res.goto(Ck.Plain.named(q0, fs, Nt.Wd.fn(v)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(q0, p, b, ws, s, fs))), h), +ws => +i1words => p.word(Ck.State.exp(q0, s, i8, ls), Ck.State.exp(q, s, i8, ls), v => Fin(Nt.Res.goto(Ck.Plain.named(q0, fs, Nt.Wd.fn(v)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(q0, p, b, ws, s, fs))), +v => (Aw.At.last(pt, ws) && (Ad.Here(j, p) || Ad.On.code(Nt.Fun.code(Ck.Plain.named(q, fs, Nt.Wd.fn(v)), List.length(&2, Nt.Wd, ws)), b => Aw.Walk(pt, q, p, b, j, ws, s, fs)))), c.exp(q0, q, s, i8, ls), f.word(Ck.State.exp(q0, s, i8, ls), v => Nt.Res.goto(Ck.Plain.named(q0, fs, Nt.Wd.fn(v)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(q0, p, b, ws, s, fs)), i1words), +v => +i1word => K.and.i(Aw.At.last(pt, ws), (Ad.Here(j, p) || Ad.On.code(Nt.Fun.code(Ck.Plain.named(q, fs, Nt.Wd.fn(v)), List.length(&2, Nt.Wd, ws)), b => Aw.Walk(pt, q, p, b, j, ws, s, fs))), last.ok(pt, q0, ws, ba), or.r(Ad.Here(j, p), Ad.On.code(Nt.Fun.code(Ck.Plain.named(q, fs, Nt.Wd.fn(v)), List.length(&2, Nt.Wd, ws)), b => Aw.Walk(pt, q, p, b, j, ws, s, fs)), p.code(Nt.Fun.code(Ck.Plain.named(q0, fs, Nt.Wd.fn(v)), List.length(&2, Nt.Wd, ws)), Nt.Fun.code(Ck.Plain.named(q, fs, Nt.Wd.fn(v)), List.length(&2, Nt.Wd, ws)), b => Fin(Ck.Ins.run(q0, p, b, ws, s, fs)), b => Aw.Walk(pt, q, p, b, j, ws, s, fs), c.named(q0, q, fs, Nt.Wd.fn(v), List.length(&2, Nt.Wd, ws)), f.goto(Ck.Plain.named(q0, fs, Nt.Wd.fn(v)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(q0, p, b, ws, s, fs), i1word), +b => +i9 => ends(pt, q0, q, ba, mo, p, b, j, ws, s, fs, i9))))))
    case 0n Nt.Ins.ret{_}:
      {==}
    case 0n Nt.Ins.trap{}:
      {==}
    case 1n+_ Nt.Ins.ret{_}:
      {==}
    case 1n+_ Nt.Ins.trap{}:
      {==}

# FACT: the run with q0 comes to a stop
def passes(+pt: Aw.Part, +q0: Ck.Rule, +q: Ck.Rule, +ba: Bars(pt, q0), +mo: Marks(q0, q), n: Nat, c: Nt.Ins, +ls: Ad.Wds(), +s: Nt.State, +fs: P.Fs(), +j: Nat, +f9: Nt.Fn, +us9: Ad.Wds(), +t9: Nt.State, h: Pc.Passes(q0, n, c, ls, s, fs, P.Stop{j, f9, us9, t9})) -> T(Aw.Walk(pt, q, n, c, Some{j}, ls, s, fs)):
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      p.word(Ck.State.exp(q0, s, e, ls), Ck.State.exp(q, s, e, ls), w => Pc.Passes(q0, n0, d, Nt.Wds.snoc(ls, w), s, fs, P.Stop{j, f9, us9, t9}), +w => Aw.Walk(pt, q, n0, d, Some{j}, Nt.Wds.snoc(ls, w), s, fs), c.exp(q0, q, s, e, ls), h, +w => +i1word => passes(pt, q0, q, ba, mo, n0, d, Nt.Wds.snoc(ls, w), s, fs, j, f9, us9, t9, i1word))
    case +n0 Nt.Ins.if{+o, +x, +y, +a9, +b9}:
      p.if(Ck.State.test(q0, s, o, x, y, ls), Ck.State.test(q, s, o, x, y, ls), u => Pc.Passes(q0, n0, a9, ls, s, fs, P.Stop{j, f9, us9, t9}), u => Pc.Passes(q0, n0, b9, ls, s, fs, P.Stop{j, f9, us9, t9}), u => Aw.Walk(pt, q, n0, a9, Some{j}, ls, s, fs), u => Aw.Walk(pt, q, n0, b9, Some{j}, ls, s, fs), c.test(q0, q, s, o, x, y, ls), h, +i => passes(pt, q0, q, ba, mo, n0, a9, ls, s, fs, j, f9, us9, t9, i), +i => passes(pt, q0, q, ba, mo, n0, b9, ls, s, fs, j, f9, us9, t9, i))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      p.words(Ck.State.exps(q0, s, es, ls), Ck.State.exps(q, s, es, ls), ws => P.In.made(Ck.State.cell(q0, s, t, ws), w => s2 => Pc.Passes(q0, n0, d, Nt.Wds.snoc(ls, w), s2, fs, P.Stop{j, f9, us9, t9})), +ws => (Aw.At.clears(pt, [Sp.Spot{Ck.State.next(s), List.length(&2, Nt.Wd, ws)}]) && Ad.On.made(Ck.State.cell(q, s, t, ws), +w => +s2 => (Aw.At.frame(pt, w) && Aw.Walk(pt, q, n0, d, Some{j}, Nt.Wds.snoc(ls, w), s2, fs)))), c.exps(q0, q, s, es, ls), h, +ws => +i1words => K.and.i(Aw.At.clears(pt, [Sp.Spot{Ck.State.next(s), List.length(&2, Nt.Wd, ws)}]), Ad.On.made(Ck.State.cell(q, s, t, ws), +w => +s2 => (Aw.At.frame(pt, w) && Aw.Walk(pt, q, n0, d, Some{j}, Nt.Wds.snoc(ls, w), s2, fs))), may.cell(pt, q0, s, t, ws, w => s2 => Pc.Passes(q0, n0, d, Nt.Wds.snoc(ls, w), s2, fs, P.Stop{j, f9, us9, t9}), ba, i1words), p.made(Ck.State.cell(q0, s, t, ws), Ck.State.cell(q, s, t, ws), w => s2 => Pc.Passes(q0, n0, d, Nt.Wds.snoc(ls, w), s2, fs, P.Stop{j, f9, us9, t9}), +w => +s2 => (Aw.At.frame(pt, w) && Aw.Walk(pt, q, n0, d, Some{j}, Nt.Wds.snoc(ls, w), s2, fs)), c.cell(q0, q, s, t, ws), i1words, +w => +s2 => +i2made => K.and.i(Aw.At.frame(pt, w), Aw.Walk(pt, q, n0, d, Some{j}, Nt.Wds.snoc(ls, w), s2, fs), frame.ok(pt, q0, w, ba), passes(pt, q0, q, ba, mo, n0, d, Nt.Wds.snoc(ls, w), s2, fs, j, f9, us9, t9, i2made)))))
    case +n0 Nt.Ins.store{+a, +i9, +e, +d}:
      p.adr(Nt.Wd.plus(Ck.State.exp(q0, s, a, ls), i9), Nt.Wd.plus(Ck.State.exp(q, s, a, ls), i9), b => P.In.word(Ck.State.exp(q0, s, e, ls), w => P.In.state(Ck.State.store(q0, s, b, w), s2 => Pc.Passes(q0, n0, d, ls, s2, fs, P.Stop{j, f9, us9, t9}))), +b => Ad.On.word(Ck.State.exp(q, s, e, ls), +w => (Aw.At.store(pt, b, w) && Ad.On.state(Ck.State.store(q, s, b, w), +s2 => Aw.Walk(pt, q, n0, d, Some{j}, ls, s2, fs)))), c.adr(q0, q, s, a, ls, i9), h, +b => +i1adr => p.word(Ck.State.exp(q0, s, e, ls), Ck.State.exp(q, s, e, ls), w => P.In.state(Ck.State.store(q0, s, b, w), s2 => Pc.Passes(q0, n0, d, ls, s2, fs, P.Stop{j, f9, us9, t9})), +w => (Aw.At.store(pt, b, w) && Ad.On.state(Ck.State.store(q, s, b, w), +s2 => Aw.Walk(pt, q, n0, d, Some{j}, ls, s2, fs))), c.exp(q0, q, s, e, ls), i1adr, +w => +i1word => K.and.i(Aw.At.store(pt, b, w), Ad.On.state(Ck.State.store(q, s, b, w), +s2 => Aw.Walk(pt, q, n0, d, Some{j}, ls, s2, fs)), store.ok(pt, q0, b, w, ba, may.state(Ck.Put.ok(q0, b), Nt.State.store(s, b, w), s2 => Pc.Passes(q0, n0, d, ls, s2, fs, P.Stop{j, f9, us9, t9}), i1word)), p.state(Ck.State.store(q0, s, b, w), Ck.State.store(q, s, b, w), s2 => Pc.Passes(q0, n0, d, ls, s2, fs, P.Stop{j, f9, us9, t9}), +s2 => Aw.Walk(pt, q, n0, d, Some{j}, ls, s2, fs), c.store(q0, q, s, b, w), i1word, +s2 => +i1state => passes(pt, q0, q, ba, mo, n0, d, ls, s2, fs, j, f9, us9, t9, i1state)))))
    case +n0 Nt.Ins.set{+i9, +e, +d}:
      p.word(Ck.State.exp(q0, s, e, ls), Ck.State.exp(q, s, e, ls), w => Pc.Passes(q0, n0, d, ls, Nt.State.set(s, i9, w), fs, P.Stop{j, f9, us9, t9}), +w => (Aw.At.set(pt, i9, w, s) && Aw.Walk(pt, q, n0, d, Some{j}, ls, Nt.State.set(s, i9, w), fs)), c.exp(q0, q, s, e, ls), h, +w => +i1word => K.and.i(Aw.At.set(pt, i9, w, s), Aw.Walk(pt, q, n0, d, Some{j}, ls, Nt.State.set(s, i9, w), fs), set.ok(pt, q0, i9, w, s, ba), passes(pt, q0, q, ba, mo, n0, d, ls, Nt.State.set(s, i9, w), fs, j, f9, us9, t9, i1word)))
    case +n0 Nt.Ins.put{+a, +x, +e, +d}:
      p.place(Nt.Wd.place(Ck.State.exp(q0, s, a, ls), Ck.State.exp(q0, s, x, ls)), Nt.Wd.place(Ck.State.exp(q, s, a, ls), Ck.State.exp(q, s, x, ls)), p9 => P.In.byte(Ck.State.exp(q0, s, e, ls), b => P.In.state(Ck.State.put(q0, s, p9, b), s2 => Pc.Passes(q0, n0, d, ls, s2, fs, P.Stop{j, f9, us9, t9}))), +p9 => (Aw.At.put(pt, p9) && Ad.On.byte(Ck.State.exp(q, s, e, ls), +b => Ad.On.state(Ck.State.put(q, s, p9, b), +s2 => Aw.Walk(pt, q, n0, d, Some{j}, ls, s2, fs)))), c.place(q0, q, s, a, x, ls), h, +p9 => +i1place => K.and.i(Aw.At.put(pt, p9), Ad.On.byte(Ck.State.exp(q, s, e, ls), +b => Ad.On.state(Ck.State.put(q, s, p9, b), +s2 => Aw.Walk(pt, q, n0, d, Some{j}, ls, s2, fs))), put.by(Ck.State.exp(q0, s, e, ls), pt, q0, s, p9, b => s2 => Pc.Passes(q0, n0, d, ls, s2, fs, P.Stop{j, f9, us9, t9}), ba, i1place), p.byte(Ck.State.exp(q0, s, e, ls), Ck.State.exp(q, s, e, ls), b => P.In.state(Ck.State.put(q0, s, p9, b), s2 => Pc.Passes(q0, n0, d, ls, s2, fs, P.Stop{j, f9, us9, t9})), +b => Ad.On.state(Ck.State.put(q, s, p9, b), +s2 => Aw.Walk(pt, q, n0, d, Some{j}, ls, s2, fs)), c.exp(q0, q, s, e, ls), i1place, +b => +i1byte => p.state(Ck.State.put(q0, s, p9, b), Ck.State.put(q, s, p9, b), s2 => Pc.Passes(q0, n0, d, ls, s2, fs, P.Stop{j, f9, us9, t9}), +s2 => Aw.Walk(pt, q, n0, d, Some{j}, ls, s2, fs), c.put(q0, q, s, p9, b), i1byte, +s2 => +i1state => passes(pt, q0, q, ba, mo, n0, d, ls, s2, fs, j, f9, us9, t9, i1state)))))
    case +n0 Nt.Ins.grow{+e, +d}:
      p.num(Ck.State.exp(q0, s, e, ls), Ck.State.exp(q, s, e, ls), k0 => P.In.made(Nt.State.grow(s, k0), w => s2 => Pc.Passes(q0, n0, d, Nt.Wds.snoc(ls, w), s2, fs, P.Stop{j, f9, us9, t9})), +k0 => Ad.On.made(Nt.State.grow(s, k0), +w => +s2 => Aw.Walk(pt, q, n0, d, Some{j}, Nt.Wds.snoc(ls, w), s2, fs)), c.exp(q0, q, s, e, ls), h, +k0 => +i1num => p.made(Nt.State.grow(s, k0), Nt.State.grow(s, k0), w => s2 => Pc.Passes(q0, n0, d, Nt.Wds.snoc(ls, w), s2, fs, P.Stop{j, f9, us9, t9}), +w => +s2 => Aw.Walk(pt, q, n0, d, Some{j}, Nt.Wds.snoc(ls, w), s2, fs), Inr{Inr{{==}}}, i1num, +w => +s2 => +i2made => passes(pt, q0, q, ba, mo, n0, d, Nt.Wds.snoc(ls, w), s2, fs, j, f9, us9, t9, i2made)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      p.num(Ck.State.exp(q0, s, e, ls), Ck.State.exp(q, s, e, ls), k0 => P.In.made(Nt.State.flat.grow(s, k0), w => s2 => Pc.Passes(q0, n0, d, Nt.Wds.snoc(ls, w), s2, fs, P.Stop{j, f9, us9, t9})), +k0 => Ad.On.made(Nt.State.flat.grow(s, k0), +w => +s2 => Aw.Walk(pt, q, n0, d, Some{j}, Nt.Wds.snoc(ls, w), s2, fs)), c.exp(q0, q, s, e, ls), h, +k0 => +i1num => p.made(Nt.State.flat.grow(s, k0), Nt.State.flat.grow(s, k0), w => s2 => Pc.Passes(q0, n0, d, Nt.Wds.snoc(ls, w), s2, fs, P.Stop{j, f9, us9, t9}), +w => +s2 => Aw.Walk(pt, q, n0, d, Some{j}, Nt.Wds.snoc(ls, w), s2, fs), Inr{Inr{{==}}}, i1num, +w => +s2 => +i2made => passes(pt, q0, q, ba, mo, n0, d, Nt.Wds.snoc(ls, w), s2, fs, j, f9, us9, t9, i2made)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      p.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(q0, s, e, ls)), Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(q, s, e, ls)), w => Pc.Passes(q0, n0, d, Nt.Wds.snoc(ls, w), s, fs, P.Stop{j, f9, us9, t9}), +w => Aw.Walk(pt, q, n0, d, Some{j}, Nt.Wds.snoc(ls, w), s, fs), c.flat(q0, q, s, e, ls), h, +w => +i1word => passes(pt, q0, q, ba, mo, n0, d, Nt.Wds.snoc(ls, w), s, fs, j, f9, us9, t9, i1word))
    case +n0 Nt.Ins.flat_set{+a, +e, +d}:
      p.word(Ck.State.exp(q0, s, e, ls), Ck.State.exp(q, s, e, ls), w => P.In.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(q0, s, a, ls), w), s), s2 => Pc.Passes(q0, n0, d, ls, s2, fs, P.Stop{j, f9, us9, t9})), +w => Ad.On.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(q, s, a, ls), w), s), +s2 => Aw.Walk(pt, q, n0, d, Some{j}, ls, s2, fs)), c.exp(q0, q, s, e, ls), h, +w => +i1word => p.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(q0, s, a, ls), w), s), Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(q, s, a, ls), w), s), s2 => Pc.Passes(q0, n0, d, ls, s2, fs, P.Stop{j, f9, us9, t9}), +s2 => Aw.Walk(pt, q, n0, d, Some{j}, ls, s2, fs), c.set(q0, q, s, a, ls, w), i1word, +s2 => +i1state => passes(pt, q0, q, ba, mo, n0, d, ls, s2, fs, j, f9, us9, t9, i1state)))
    case 0n Nt.Ins.call{_, _, _}:
      {==}
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      p.words(Ck.State.exps(q0, s, es, ls), Ck.State.exps(q, s, es, ls), ws => P.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => P.In.then(Ck.Call.run(q0, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(q0, p, b, ws2, s0, fs)), w => s2 => Pc.Passes(q0, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, P.Stop{j, f9, us9, t9}))), +ws => Ad.On.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => (Aw.On.call(Ck.Marked(q, Nt.Fn.rt{f}), pt, Nt.Fn.rt{f}, ws, s, +ws2 => +s0 => Aw.Walk(pt, q, p, b, None{}, ws2, s0, fs)) && Ad.On.then(Ck.Call.run(q, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(q, p, b, ws2, s0, fs)), +w => +s2 => Aw.Walk(pt, q, 1n+p, d, Some{j}, Nt.Wds.snoc(ls, w), s2, fs)))), c.exps(q0, q, s, es, ls), h, +ws => +i1words => p.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => P.In.then(Ck.Call.run(q0, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(q0, p, b, ws2, s0, fs)), w => s2 => Pc.Passes(q0, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, P.Stop{j, f9, us9, t9})), +b => (Aw.On.call(Ck.Marked(q, Nt.Fn.rt{f}), pt, Nt.Fn.rt{f}, ws, s, +ws2 => +s0 => Aw.Walk(pt, q, p, b, None{}, ws2, s0, fs)) && Ad.On.then(Ck.Call.run(q, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(q, p, b, ws2, s0, fs)), +w => +s2 => Aw.Walk(pt, q, 1n+p, d, Some{j}, Nt.Wds.snoc(ls, w), s2, fs))), Inr{Inr{{==}}}, i1words, +b => +i1code => K.and.i(Aw.On.call(Ck.Marked(q, Nt.Fn.rt{f}), pt, Nt.Fn.rt{f}, ws, s, +ws2 => +s0 => Aw.Walk(pt, q, p, b, None{}, ws2, s0, fs)), Ad.On.then(Ck.Call.run(q, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(q, p, b, ws2, s0, fs)), +w => +s2 => Aw.Walk(pt, q, 1n+p, d, Some{j}, Nt.Wds.snoc(ls, w), s2, fs)), called(pt, q0, q, ba, mo, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(q0, p, b, ws2, s0, fs), +ws2 => +s0 => Aw.Walk(pt, q, p, b, None{}, ws2, s0, fs), then.fin(Ck.Call.run(q0, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(q0, p, b, ws2, s0, fs)), w => s2 => Pc.Passes(q0, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, P.Stop{j, f9, us9, t9}), i1code), +ws2 => +s0 => +i9 => ends(pt, q0, q, ba, mo, p, b, None{}, ws2, s0, fs, i9)), p.then(Ck.Call.run(q0, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(q0, p, b, ws2, s0, fs)), Ck.Call.run(q, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(q, p, b, ws2, s0, fs)), w => s2 => Pc.Passes(q0, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, P.Stop{j, f9, us9, t9}), +w => +s2 => Aw.Walk(pt, q, 1n+p, d, Some{j}, Nt.Wds.snoc(ls, w), s2, fs), c.call(q0, q, Nt.Fn.rt{f}, p, b, ws, s, fs), i1code, +w => +s2 => +i2then => passes(pt, q0, q, ba, mo, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, j, f9, us9, t9, i2then)))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, _, _, +d}:
      p.fix(Ck.State.test(q0, s, o, x, y, ls), Ck.State.test(q, s, o, x, y, ls), Ck.State.exp(q0, s, a, ls), Ck.State.exp(q, s, a, ls), w => Pc.Passes(q0, 0n, d, Nt.Wds.snoc(ls, w), s, fs, P.Stop{j, f9, us9, t9}), u => Empty, w => Aw.Walk(pt, q, 0n, d, Some{j}, Nt.Wds.snoc(ls, w), s, fs), u => True{}, c.test(q0, q, s, o, x, y, ls), c.exp(q0, q, s, a, ls), h, +w => +i => passes(pt, q0, q, ba, mo, 0n, d, Nt.Wds.snoc(ls, w), s, fs, j, f9, us9, t9, i), +i => {==})
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      p.fix(Ck.State.test(q0, s, o, x, y, ls), Ck.State.test(q, s, o, x, y, ls), Ck.State.exp(q0, s, a, ls), Ck.State.exp(q, s, a, ls), w => Pc.Passes(q0, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, P.Stop{j, f9, us9, t9}), u => P.In.words(Ck.State.exps(q0, s, es, ls), ws => P.In.code(Nt.Fun.code(Ck.Plain.find(q0, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => P.In.need(Ck.Ins.run(q0, p, b, ws, s, fs), w => s2 => Pc.Passes(q0, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, P.Stop{j, f9, us9, t9})))), w => Aw.Walk(pt, q, 1n+p, d, Some{j}, Nt.Wds.snoc(ls, w), s, fs), u => Ad.On.words(Ck.State.exps(q, s, es, ls), +ws => Ad.On.code(Nt.Fun.code(Ck.Plain.find(q, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => (Aw.Walk(pt, q, p, b, None{}, ws, s, fs) && Ad.On.need(Ck.Ins.run(q, p, b, ws, s, fs), w => s2 => Aw.Walk(pt, q, 1n+p, d, Some{j}, Nt.Wds.snoc(ls, w), s2, fs))))), c.test(q0, q, s, o, x, y, ls), c.exp(q0, q, s, a, ls), h, +w => +i => passes(pt, q0, q, ba, mo, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, j, f9, us9, t9, i), +i => p.words(Ck.State.exps(q0, s, es, ls), Ck.State.exps(q, s, es, ls), ws => P.In.code(Nt.Fun.code(Ck.Plain.find(q0, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => P.In.need(Ck.Ins.run(q0, p, b, ws, s, fs), w => s2 => Pc.Passes(q0, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, P.Stop{j, f9, us9, t9}))), +ws => Ad.On.code(Nt.Fun.code(Ck.Plain.find(q, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => (Aw.Walk(pt, q, p, b, None{}, ws, s, fs) && Ad.On.need(Ck.Ins.run(q, p, b, ws, s, fs), w => s2 => Aw.Walk(pt, q, 1n+p, d, Some{j}, Nt.Wds.snoc(ls, w), s2, fs)))), c.exps(q0, q, s, es, ls), i, +ws => +i1words => p.code(Nt.Fun.code(Ck.Plain.find(q0, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), Nt.Fun.code(Ck.Plain.find(q, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => P.In.need(Ck.Ins.run(q0, p, b, ws, s, fs), w => s2 => Pc.Passes(q0, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, P.Stop{j, f9, us9, t9})), +b => (Aw.Walk(pt, q, p, b, None{}, ws, s, fs) && Ad.On.need(Ck.Ins.run(q, p, b, ws, s, fs), w => s2 => Aw.Walk(pt, q, 1n+p, d, Some{j}, Nt.Wds.snoc(ls, w), s2, fs))), c.code(q0, q, fs, Nt.Fn.rt{f}, List.length(&2, Nt.Wd, ws)), i1words, +b => +i1code => need.both(pt, q0, q, ba, Ck.Ins.run(q0, p, b, ws, s, fs), Ck.Ins.run(q, p, b, ws, s, fs), w => s2 => Pc.Passes(q0, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, P.Stop{j, f9, us9, t9}), Aw.Walk(pt, q, p, b, None{}, ws, s, fs), w => s2 => Aw.Walk(pt, q, 1n+p, d, Some{j}, Nt.Wds.snoc(ls, w), s2, fs), c.ins(q0, q, p, b, ws, s, fs), need.of(Ck.Ins.run(q0, p, b, ws, s, fs), w => s2 => Pc.Passes(q0, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, P.Stop{j, f9, us9, t9}), i1code), +i9 => ends(pt, q0, q, ba, mo, p, b, None{}, ws, s, fs, i9), +w => +s2 => +i9 => passes(pt, q0, q, ba, mo, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, j, f9, us9, t9, i9)))))
    case 0n Nt.Ins.jump{_, _}:
      {==}
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      p.words(Ck.State.exps(q0, s, es, ls), Ck.State.exps(q, s, es, ls), ws => Pc.Enter(q0, p, f, ws, s, fs, P.Stop{j, f9, us9, t9}, b => Pc.Passes(q0, p, b, ws, s, fs, P.Stop{j, f9, us9, t9})), +ws => (Aw.At.last(pt, ws) && (Ad.Here(Some{j}, p) || Ad.On.code(Nt.Fun.code(Ck.Plain.find(q, fs, f), List.length(&2, Nt.Wd, ws)), b => Aw.Walk(pt, q, p, b, Some{j}, ws, s, fs)))), c.exps(q0, q, s, es, ls), h, +ws => +i1words => K.and.i(Aw.At.last(pt, ws), (Ad.Here(Some{j}, p) || Ad.On.code(Nt.Fun.code(Ck.Plain.find(q, fs, f), List.length(&2, Nt.Wd, ws)), b => Aw.Walk(pt, q, p, b, Some{j}, ws, s, fs))), last.ok(pt, q0, ws, ba), enter(q0, Nt.Fun.code(Ck.Plain.find(q, fs, f), List.length(&2, Nt.Wd, ws)), p, f, ws, s, fs, j, f9, us9, t9, b => Pc.Passes(q0, p, b, ws, s, fs, P.Stop{j, f9, us9, t9}), b => Aw.Walk(pt, q, p, b, Some{j}, ws, s, fs), c.code(q0, q, fs, f, List.length(&2, Nt.Wd, ws)), i1words, +b => +i9 => passes(pt, q0, q, ba, mo, p, b, ws, s, fs, j, f9, us9, t9, i9))))
    case 0n Nt.Ins.goto{_, _}:
      {==}
    case 1n+(+p) Nt.Ins.goto{+i8, +es}:
      p.words(Ck.State.exps(q0, s, es, ls), Ck.State.exps(q, s, es, ls), ws => P.In.word(Ck.State.exp(q0, s, i8, ls), v => Sigma<&2, &2, Nt.Fn, f => P.And({Nt.Wd.fn(v) == Some{f} : Maybe<&2, Nt.Fn>}, Pc.Enter(q0, p, f, ws, s, fs, P.Stop{j, f9, us9, t9}, b => Pc.Passes(q0, p, b, ws, s, fs, P.Stop{j, f9, us9, t9})))>), +ws => Ad.On.word(Ck.State.exp(q, s, i8, ls), +v => (Aw.At.last(pt, ws) && (Ad.Here(Some{j}, p) || Ad.On.code(Nt.Fun.code(Ck.Plain.named(q, fs, Nt.Wd.fn(v)), List.length(&2, Nt.Wd, ws)), b => Aw.Walk(pt, q, p, b, Some{j}, ws, s, fs))))), c.exps(q0, q, s, es, ls), h, +ws => +i1words => p.word(Ck.State.exp(q0, s, i8, ls), Ck.State.exp(q, s, i8, ls), v => Sigma<&2, &2, Nt.Fn, f => P.And({Nt.Wd.fn(v) == Some{f} : Maybe<&2, Nt.Fn>}, Pc.Enter(q0, p, f, ws, s, fs, P.Stop{j, f9, us9, t9}, b => Pc.Passes(q0, p, b, ws, s, fs, P.Stop{j, f9, us9, t9})))>, +v => (Aw.At.last(pt, ws) && (Ad.Here(Some{j}, p) || Ad.On.code(Nt.Fun.code(Ck.Plain.named(q, fs, Nt.Wd.fn(v)), List.length(&2, Nt.Wd, ws)), b => Aw.Walk(pt, q, p, b, Some{j}, ws, s, fs)))), c.exp(q0, q, s, i8, ls), i1words, +v => +i1word => K.and.i(Aw.At.last(pt, ws), (Ad.Here(Some{j}, p) || Ad.On.code(Nt.Fun.code(Ck.Plain.named(q, fs, Nt.Wd.fn(v)), List.length(&2, Nt.Wd, ws)), b => Aw.Walk(pt, q, p, b, Some{j}, ws, s, fs))), last.ok(pt, q0, ws, ba), enter.named(q0, q, mo, v, p, ws, s, fs, j, f9, us9, t9, b => Pc.Passes(q0, p, b, ws, s, fs, P.Stop{j, f9, us9, t9}), b => Aw.Walk(pt, q, p, b, Some{j}, ws, s, fs), i1word, +b => +i9 => passes(pt, q0, q, ba, mo, p, b, ws, s, fs, j, f9, us9, t9, i9)))))
    case 0n Nt.Ins.ret{_}:
      {==}
    case 0n Nt.Ins.trap{}:
      {==}
    case 1n+_ Nt.Ins.ret{_}:
      {==}
    case 1n+_ Nt.Ins.trap{}:
      {==}

