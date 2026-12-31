# The low words of a main while a turn ends
# =========================================
#
# Rt.strict puts the fields of a constructor at the address 8, at most 15 of them, and Rt.byte reads a byte with it. All else that they
# write is past the cells. So the words from 24 to the first cell stay (low_kept.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./closed.bend as Cl
import ./low_kept.bend as Lo

def P(+k: Nat, +m0: Lo.Ws(), +r: Nt.Res) -> Data:
  Lo.P(k, m0, r)

# a function of us or Nil{}, when the codes with p steps keep the words
def enter.own(+k: Nat, +m0: Lo.Ws(), +us: Cl.Us(), +x: Ss.Fix, +a: Lo.Tames(us, us, Nil{}, Ss.Fix.fs(x)), +u: Nat, +p: Nat, +ws: Lo.Ws(), +s: Nt.State, o: Lo.Knows(us, Nil{}, u), +h: Lo.Safe(k, m0, s), go: @+b: Nt.Ins -> Lo.Tame(b, us, Nil{}) -> P(k, m0, Nt.Ins.run(p, b, ws, s, Ss.Fix.fs(x)))) ->
  P(k, m0, Gc.Fn.run(p, Nt.Fn.rt{u}, ws, s, Ss.Fix.fs(x))):
  match o:
    case Inl{+i}:
      +d = Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{u})
      Lo.code(k, m0, Nt.Fun.code(d, List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, s, Ss.Fix.fs(x)), +b => e => go(b)(Lo.code.in(d, List.length(&2, Nt.Wd, ws), b, us, Nil{}, e, Lo.tames.at(us, u, us, Nil{}, Ss.Fix.fs(x), a, i))))
    case Inr{+i}:
      K.ff(P(k, m0, Gc.Fn.run(p, Nt.Fn.rt{u}, ws, s, Ss.Fix.fs(x))), i)

# FACT: a code of this form keeps the words
def goes.own(n: Nat, c: Nt.Ins, +k: Nat, +m0: Lo.Ws(), +us: Cl.Us(), +x: Ss.Fix, +a: Lo.Tames(us, us, Nil{}, Ss.Fix.fs(x)), +ls: Lo.Ws(), +s: Nt.State, t: Lo.Tame(c, us, Nil{}), +h: Lo.Safe(k, m0, s)) -> P(k, m0, Nt.Ins.run(n, c, ls, s, Ss.Fix.fs(x))):
  match n c t:
    case +n0 Nt.Ins.let{+e, +d} +t:
      Lo.word(k, m0, Nt.State.exp(s, e, ls), w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s, Ss.Fix.fs(x)), +w => goes.own(n0, d, k, m0, us, x, a, Nt.Wds.snoc(ls, w), s, t, h))
    case +n0 Nt.Ins.if{+o, +y, +z, +c1, +c2} Tuple{+t1, +t2}:
      Lo.test(k, m0, Nt.State.test(s, o, y, z, ls), Nt.Ins.run(n0, c1, ls, s, Ss.Fix.fs(x)), Nt.Ins.run(n0, c2, ls, s, Ss.Fix.fs(x)), goes.own(n0, c1, k, m0, us, x, a, ls, s, t1, h), goes.own(n0, c2, k, m0, us, x, a, ls, s, t2, h))
    case +n0 Nt.Ins.cell{+y, +es, +d} +t:
      Lo.words(k, m0, Nt.State.exps(s, es, ls), ws => Nt.Res.made(Nt.State.cell(s, y, ws), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, Ss.Fix.fs(x))), +ws =>
        Lo.made(k, m0, Nt.State.cell(s, y, ws), Lo.cell(k, m0, s, y, ws, h), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, Ss.Fix.fs(x)), +w => +s2 => +h2 => goes.own(n0, d, k, m0, us, x, a, Nt.Wds.snoc(ls, w), s2, t, h2)))
    case +n0 Nt.Ins.store{+b, +i, +e, +d} Tuple{+f, +t}:
      Lo.adr(k, m0, Nt.State.exp(s, b, ls), i, Lo.past.run(k, m0, s, b, ls, f, h), q => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, q, w), s2 => Nt.Ins.run(n0, d, ls, s2, Ss.Fix.fs(x)))), +q => +o =>
        Lo.word(k, m0, Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, q, w), s2 => Nt.Ins.run(n0, d, ls, s2, Ss.Fix.fs(x))), +w =>
          Lo.state(k, m0, Nt.State.store(s, q, w), Lo.store(k, m0, s, q, w, o, h), s2 => Nt.Ins.run(n0, d, ls, s2, Ss.Fix.fs(x)), +s2 => +h2 => goes.own(n0, d, k, m0, us, x, a, ls, s2, t, h2))))
    case +n0 Nt.Ins.set{+i, +e, +d} Tuple{Inl{+f}, +t}:
      Lo.word.far(k, m0, Nt.State.exp(s, e, ls), Lo.past.run(k, m0, s, e, ls, f, h), w => Nt.Ins.run(n0, d, ls, Nt.State.set(s, i, w), Ss.Fix.fs(x)), +w => fw => goes.own(n0, d, k, m0, us, x, a, ls, Nt.State.set(s, i, w), t, Lo.set(k, m0, s, i, w, Inl{fw}, h)))
    case +n0 Nt.Ins.set{+i, +e, +d} Tuple{Inr{+f}, +t}:
      Lo.word(k, m0, Nt.State.exp(s, e, ls), w => Nt.Ins.run(n0, d, ls, Nt.State.set(s, i, w), Ss.Fix.fs(x)), +w => goes.own(n0, d, k, m0, us, x, a, ls, Nt.State.set(s, i, w), t, Lo.set(k, m0, s, i, w, Inr{f}, h)))
    case +n0 Nt.Ins.put{+b, +y, +e, +d} t:
      Empty.absurd(P(k, m0, Nt.Ins.run(n0, Nt.Ins.put{b, y, e, d}, ls, s, Ss.Fix.fs(x))), t)
    case +n0 Nt.Ins.grow{+e, +d} +t:
      Lo.num(k, m0, Nt.State.exp(s, e, ls), j => Nt.Res.made(Nt.State.grow(s, j), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, Ss.Fix.fs(x))), +j =>
        Lo.made(k, m0, Nt.State.grow(s, j), Lo.grow(k, m0, s, j, h), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, Ss.Fix.fs(x)), +w => +s2 => +h2 => goes.own(n0, d, k, m0, us, x, a, Nt.Wds.snoc(ls, w), s2, t, h2)))
    case +n0 Nt.Ins.flat_get{+e, +d} +t:
      Lo.word(k, m0, Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s, Ss.Fix.fs(x)), +w => goes.own(n0, d, k, m0, us, x, a, Nt.Wds.snoc(ls, w), s, t, h))
    case +n0 Nt.Ins.flat_set{+b, +e, +d} t:
      Empty.absurd(P(k, m0, Nt.Ins.run(n0, Nt.Ins.flat_set{b, e, d}, ls, s, Ss.Fix.fs(x))), t)
    case +n0 Nt.Ins.flat_grow{+e, +d} t:
      Empty.absurd(P(k, m0, Nt.Ins.run(n0, Nt.Ins.flat_grow{e, d}, ls, s, Ss.Fix.fs(x))), t)
    case 0n Nt.Ins.call{_, _, _} _:
      Unit{}
    case 1n+(+p) Nt.Ins.call{+u, +es, +d} Tuple{+o, +t}:
      Lo.words(k, m0, Nt.State.exps(s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, Ss.Fix.fs(x)), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, Ss.Fix.fs(x)))), +ws =>
        Lo.after.call(k, m0, Nt.Fun.code(Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, s, Ss.Fix.fs(x)), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, Ss.Fix.fs(x)),
          enter.own(k, m0, us, x, a, u, p, ws, s, o, h, +b => +tb => goes.own(p, b, k, m0, us, x, a, ws, s, tb, h)), +w => +s2 => +h2 => goes.own(1n+p, d, k, m0, us, x, a, Nt.Wds.snoc(ls, w), s2, t, h2)))
    case 0n Nt.Ins.fix{+o, +y, +z, +b, +u, _, +d} Tuple{_, +t}:
      Lo.fix(k, m0, Nt.State.test(s, o, y, z, ls), Nt.State.exp(s, b, ls), w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, Ss.Fix.fs(x)), Nt.Res.more{}, +w => goes.own(0n, d, k, m0, us, x, a, Nt.Wds.snoc(ls, w), s, t, h), Unit{})
    case 1n+(+p) Nt.Ins.fix{+o, +y, +z, +b, +u, +es, +d} Tuple{+q, +t}:
      Lo.fix(k, m0, Nt.State.test(s, o, y, z, ls), Nt.State.exp(s, b, ls), w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s, Ss.Fix.fs(x)),
        Nt.Res.words(Nt.State.exps(s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), v => Nt.Res.need(Nt.Ins.run(p, v, ws, s, Ss.Fix.fs(x)), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, Ss.Fix.fs(x))))),
        +w => goes.own(1n+p, d, k, m0, us, x, a, Nt.Wds.snoc(ls, w), s, t, h),
        Lo.words(k, m0, Nt.State.exps(s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), v => Nt.Res.need(Nt.Ins.run(p, v, ws, s, Ss.Fix.fs(x)), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, Ss.Fix.fs(x)))), +ws =>
          Lo.after.fix(k, m0, Nt.Fun.code(Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), v => Nt.Ins.run(p, v, ws, s, Ss.Fix.fs(x)), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, Ss.Fix.fs(x)),
            enter.own(k, m0, us, x, a, u, p, ws, s, q, h, +b => +tb => goes.own(p, b, k, m0, us, x, a, ws, s, tb, h)), +w => +s2 => +h2 => goes.own(1n+p, d, k, m0, us, x, a, Nt.Wds.snoc(ls, w), s2, t, h2))))
    case 0n Nt.Ins.jump{_, _} _:
      Unit{}
    case 1n+(+p) Nt.Ins.jump{+f, +es} Tuple{+u, Tuple{+e, +o}}:
      Lo.words(k, m0, Nt.State.exps(s, es, ls), ws => Gc.Fn.run(p, f, ws, s, Ss.Fix.fs(x)), +ws =>
        (%Equal.sym(Nt.Fn, f, Nt.Fn.rt{u}, e) : P(k, m0, Gc.Fn.run(p, _, ws, s, Ss.Fix.fs(x)));
          enter.own(k, m0, us, x, a, u, p, ws, s, o, h, +b => +tb => goes.own(p, b, k, m0, us, x, a, ws, s, tb, h))))
    case +n0 Nt.Ins.goto{+i, +es} t:
      Empty.absurd(P(k, m0, Nt.Ins.run(n0, Nt.Ins.goto{i, es}, ls, s, Ss.Fix.fs(x))), t)
    case _ Nt.Ins.ret{+e} _:
      Lo.word(k, m0, Nt.State.exp(s, e, ls), w => Nt.Res.ret{w, s}, +w => h)
    case _ Nt.Ins.trap{} _:
      Unit{}

# FACT: so does a function with such a code, which calls others like it
def fun.own(+k: Nat, +m0: Lo.Ws(), +us: Cl.Us(), +x: Ss.Fix, +a: Lo.Tames(us, us, Nil{}, Ss.Fix.fs(x)), +u: Nat, +i: Cl.T(Cl.has(us, u)), +n: Nat, +ws: Lo.Ws(), +s: Nt.State, +h: Lo.Safe(k, m0, s)) -> P(k, m0, Gc.Fn.run(n, Nt.Fn.rt{u}, ws, s, Ss.Fix.fs(x))):
  enter.own(k, m0, us, x, a, u, n, ws, s, Inl{i}, h, +b => +tb => goes.own(n, b, k, m0, us, x, a, ws, s, tb, h))

# Rt.split and what it calls
def Splits() -> Cl.Us():
  [2n, 20n, 72n, 73n, 74n, 84n, 85n]

def Fun.code(d: Nt.Fun) -> Nt.Ins:
  match d:
    case Nt.Fun{_, _, c}:
      c

def split.one(+c: Nt.Ins, +h: Cl.T(Lo.is.tame(c, Splits(), Nil{}))) -> Lo.Tame(c, Splits(), Nil{}):
  Lo.tame.of(c, Splits(), Nil{}, h)

def split.tame(x: Ss.Fix) -> Lo.Tames(Splits(), Splits(), Nil{}, Ss.Fix.fs(x)):
  match x:
    case Ss.Fix{_, _, _, _, _}:
      (split.one(Fun.code(Rt.Fun.split()), {==}), (split.one(Fun.code(Rt.Fun.chain()), {==}), (split.one(Fun.code(Rt.Fun.leaf()), {==}), (split.one(Fun.code(Rt.Fun.array.get()), {==}),
        (split.one(Fun.code(Rt.Fun.array.old()), {==}), (split.one(Fun.code(Rt.Fun.array.find()), {==}), (split.one(Fun.code(Rt.Fun.array.cell()), {==}), Unit{})))))))

def split(+x: Ss.Fix, +n: Nat, +ws: Lo.Ws(), +s: Nt.State, +k: Nat, +m0: Lo.Ws(), +h: Lo.Safe(k, m0, s)) -> P(k, m0, Gc.Fn.run(n, Nt.Fn.rt{Sl.Rt.split()}, ws, s, Ss.Fix.fs(x))):
  fun.own(k, m0, Splits(), x, split.tame(x), Sl.Rt.split(), {==}, n, ws, s, h)

# One step, for any number of steps
# ---------------------------------

def run.let(n: Nat, +x: Ss.Fix, +k: Nat, +m0: Lo.Ws(), +e: Nt.Exp, +d: Nt.Ins, +ls: Lo.Ws(), +s: Nt.State, h: P(k, m0, Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Ins.run(n, d, Nt.Wds.snoc(ls, w), s, Ss.Fix.fs(x))))) -> P(k, m0, Nt.Ins.run(n, Nt.Ins.let{e, d}, ls, s, Ss.Fix.fs(x))):
  match n:
    case 0n:
      h
    case 1n+_:
      h

def run.set(n: Nat, +x: Ss.Fix, +k: Nat, +m0: Lo.Ws(), +i: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: Lo.Ws(), +s: Nt.State, h: P(k, m0, Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Ins.run(n, d, ls, Nt.State.set(s, i, w), Ss.Fix.fs(x))))) -> P(k, m0, Nt.Ins.run(n, Nt.Ins.set{i, e, d}, ls, s, Ss.Fix.fs(x))):
  match n:
    case 0n:
      h
    case 1n+_:
      h

def run.if(n: Nat, +x: Ss.Fix, +k: Nat, +m0: Lo.Ws(), +o: Nt.Test, +y: Nt.Exp, +z: Nt.Exp, +c: Nt.Ins, +d: Nt.Ins, +ls: Lo.Ws(), +s: Nt.State, h: P(k, m0, Nt.Res.if(Nt.State.test(s, o, y, z, ls), u => Nt.Ins.run(n, c, ls, s, Ss.Fix.fs(x)), u => Nt.Ins.run(n, d, ls, s, Ss.Fix.fs(x))))) -> P(k, m0, Nt.Ins.run(n, Nt.Ins.if{o, y, z, c, d}, ls, s, Ss.Fix.fs(x))):
  match n:
    case 0n:
      h
    case 1n+_:
      h

def run.store(n: Nat, +x: Ss.Fix, +k: Nat, +m0: Lo.Ws(), +a: Nt.Exp, +i: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: Lo.Ws(), +s: Nt.State, h: P(k, m0, Nt.Res.adr(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(n, d, ls, s2, Ss.Fix.fs(x))))))) ->
  P(k, m0, Nt.Ins.run(n, Nt.Ins.store{a, i, e, d}, ls, s, Ss.Fix.fs(x))):
  match n:
    case 0n:
      h
    case 1n+_:
      h

# Rt.fields
# ---------

def Fields() -> Nt.Ins:
  Fun.code(Rt.Fun.fields())

# i fields are at the address 8
def Args(+t: Nt.Wd, +i: Nat, +l: Nt.Wd, +d: Nt.Wd) -> Lo.Ws():
  [t, Nt.Wd.adr{8n}, Nt.Wd.num{i}, l, d, Nt.Wd.num{1n}]

def Run(+n: Nat, +c: Nt.Ins, +ls: Lo.Ws(), +s: Nt.State, +x: Ss.Fix) -> Nt.Res:
  Nt.Ins.run(n, c, ls, s, Ss.Fix.fs(x))

def Loop(+x: Ss.Fix, +k: Nat, +m0: Lo.Ws(), n: Nat) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+(+p):
      @+t: Nt.Wd -> @+i: Nat -> @+l: Nt.Wd -> @+d: Nt.Wd -> @+s: Nt.State -> Gc.Le(i, 15n) -> Lo.Safe(k, m0, s) -> P(k, m0, Run(p, Fields(), Args(t, i, l, d), s, x))

def tame.run(+n: Nat, +c: Nt.Ins, +ls: Lo.Ws(), +s: Nt.State, +x: Ss.Fix, +k: Nat, +m0: Lo.Ws(), +t: Cl.T(Lo.is.tame(c, Splits(), Nil{})), +h: Lo.Safe(k, m0, s)) -> P(k, m0, Run(n, c, ls, s, x)):
  goes.own(n, c, k, m0, Splits(), x, split.tame(x), ls, s, Lo.tame.of(c, Splits(), Nil{}, t), h)

# the next round, whose words are known but for three
def again.words(+k: Nat, +m0: Lo.Ws(), w: Maybe<&2, Nt.Wd>, ok: Bool, v: Maybe<&2, Nt.Wd>, +i: Nat, +l: Nt.Wd, -f: Lo.Ws() -> Nt.Res, h: @+t: Nt.Wd -> @+d: Nt.Wd -> P(k, m0, f(Args(t, i, l, d)))) ->
  P(k, m0, Nt.Res.words(Nt.Wds.cons(w, Nt.Wds.cons(Some{Nt.Wd.adr{8n}}, Nt.Wds.cons(Nt.Op.fit(ok, Nt.Wd.num{i}), Nt.Wds.cons(Some{l}, Nt.Wds.cons(v, Nt.Wds.cons(Some{Nt.Wd.num{1n}}, Some{Nil{}})))))), ws => f(ws))):
  match w ok v:
    case Some{+t} True{} Some{+d}:
      h(t)(d)
    case Some{_} True{} None{}:
      Unit{}
    case Some{_} False{} Some{_}:
      Unit{}
    case Some{_} False{} None{}:
      Unit{}
    case None{} _ _:
      Unit{}

def Go.next() -> Nt.Ins:
  Rt.Go(Rt.Rt.fields(), [Nt.Exp.load{Rt.L(0n), 1n}, Rt.L(1n), Nt.Exp.op{Nt.Op.add{}, Rt.L(2n), Rt.N(1n)}, Rt.L(3n), Nt.Exp.if{Nt.Test.data{}, Rt.L(6n), Sl.Exp.any(), Rt.L(4n), Rt.N(0n)}, Rt.L(5n)])

def fields.fn(+p: Nat, x: Ss.Fix, +ws: Lo.Ws(), +s: Nt.State, +k: Nat, +m0: Lo.Ws(), +n6: {List.length(&2, Nt.Wd, ws) == 6n : Nat}, h: P(k, m0, Run(p, Fields(), ws, s, x))) -> P(k, m0, Gc.Fn.run(p, Nt.Fn.rt{Rt.Rt.fields()}, ws, s, Ss.Fix.fs(x))):
  match x:
    case Ss.Fix{+y, +q, +max, +st, +ps}:
      %Equal.sym(Nat, List.length(&2, Nt.Wd, ws), 6n, n6) : P(k, m0, Nt.Res.code(Nt.Fun.code(Some{Rt.Fun.fields()}, _), c => Nt.Ins.run(p, c, ws, s, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}))))
      h

def next.of(n: Nat, +x: Ss.Fix, +k: Nat, +m0: Lo.Ws(), +t: Nt.Wd, +i: Nat, +l: Nt.Wd, +d: Nt.Wd, +w: Nt.Wd, s: Nt.State, +le: Gc.Le(1n+i, 15n), loop: Loop(x, k, m0, n), +h: Lo.Safe(k, m0, s)) -> P(k, m0, Run(n, Go.next(), Nt.Wds.snoc(Args(t, i, l, d), w), s, x)):
  match n s:
    case 0n _:
      Unit{}
    case 1n+(+p) Nt.State{+m, +gs, +pages, +max, +oks}:
      +z = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +ls = Nt.Wds.snoc(Args(t, i, l, d), w)
      again.words(k, m0, Nt.State.exp(z, Nt.Exp.load{Rt.L(0n), 1n}, ls), Nt.Nat.fits(1n+i), Nt.State.exp(z, Nt.Exp.if{Nt.Test.data{}, Rt.L(6n), Sl.Exp.any(), Rt.L(4n), Rt.N(0n)}, ls), 1n+i, l, ws => Gc.Fn.run(p, Nt.Fn.rt{Rt.Rt.fields()}, ws, z, Ss.Fix.fs(x)),
        +t2 => +d2 => fields.fn(p, x, Args(t2, 1n+i, l, d2), z, k, m0, {==}, loop(t2)(1n+i)(l)(d2)(z)(le)(h)))

# the write of a field
def low.adr(+k: Nat, +m0: Lo.Ws(), ok: Bool, +a: Nat, -g: Nat -> Nt.Res, h: P(k, m0, g(a))) -> P(k, m0, Nt.Res.adr(Nt.Wd.plus(Nt.Op.fit(ok, Nt.Wd.adr{a}), 0n), b => g(b))):
  match ok:
    case True{}:
      h
    case False{}:
      Unit{}

def Store.ins() -> Nt.Ins:
  Nt.Ins.store{Rt.Plus(Rt.L(1n), Rt.L(2n)), 0n, Rt.L(6n), Go.next()}

def store.of(+n: Nat, +x: Ss.Fix, +k: Nat, +m0: Lo.Ws(), +t: Nt.Wd, +i: Nat, +l: Nt.Wd, +d: Nt.Wd, +w: Nt.Wd, s: Nt.State, +le: Gc.Le(1n+i, 15n), loop: Loop(x, k, m0, n), +h: Lo.Safe(k, m0, s)) -> P(k, m0, Run(n, Store.ins(), Nt.Wds.snoc(Args(t, i, l, d), w), s, x)):
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +z = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +a = Nat.add(i, 8n)
      +ls = Nt.Wds.snoc(Args(t, i, l, d), w)
      run.store(n, x, k, m0, Rt.Plus(Rt.L(1n), Rt.L(2n)), 0n, Rt.L(6n), Go.next(), ls, z, low.adr(k, m0, Nt.Nat.fits(a), a, b => Nt.Res.state(Nt.State.store(z, b, w), s2 => Run(n, Go.next(), ls, s2, x)),
        Lo.state(k, m0, Nt.State.store(z, a, w), Lo.store(k, m0, z, a, w, Inr{L.lin([i], L.P{L.C{1n}, L.P{L.V{0n}, L.C{8n}}}, L.C{24n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.C{15n}}], (le, Unit{}), {==})}, h), s2 => Run(n, Go.next(), ls, s2, x), +s2 => +h2 => next.of(n, x, k, m0, t, i, l, d, w, s2, le, loop, h2))))

def Take.ins() -> Nt.Ins:
  Nt.Ins.let{Nt.Exp.load{Rt.L(0n), 0n}, Store.ins()}

def take.of(+n: Nat, +x: Ss.Fix, +k: Nat, +m0: Lo.Ws(), +t: Nt.Wd, +i: Nat, +l: Nt.Wd, +d: Nt.Wd, +s: Nt.State, +le: Gc.Le(1n+i, 15n), loop: Loop(x, k, m0, n), +h: Lo.Safe(k, m0, s)) -> P(k, m0, Run(n, Take.ins(), Args(t, i, l, d), s, x)):
  run.let(n, x, k, m0, Nt.Exp.load{Rt.L(0n), 0n}, Store.ins(), Args(t, i, l, d), s, Lo.word(k, m0, Nt.State.exp(s, Nt.Exp.load{Rt.L(0n), 0n}, Args(t, i, l, d)), w => Run(n, Store.ins(), Nt.Wds.snoc(Args(t, i, l, d), w), s, x), +w => store.of(n, x, k, m0, t, i, l, d, w, s, le, loop, h)))

# the pairs of a constructor
def Split.ins() -> Nt.Ins:
  Nt.Ins.call{Sl.Rt.split(), [Rt.L(0n)], Rt.Go(Rt.Rt.fields(), [Rt.L(6n), Rt.L(1n), Rt.L(2n), Rt.L(3n), Rt.L(4n), Rt.L(5n)])}

def split.next(n: Nat, +x: Ss.Fix, +k: Nat, +m0: Lo.Ws(), +t: Nt.Wd, +i: Nat, +l: Nt.Wd, +d: Nt.Wd, +w: Nt.Wd, s: Nt.State, +le: Gc.Le(i, 15n), loop: Loop(x, k, m0, n), +h: Lo.Safe(k, m0, s)) ->
  P(k, m0, Run(n, Rt.Go(Rt.Rt.fields(), [Rt.L(6n), Rt.L(1n), Rt.L(2n), Rt.L(3n), Rt.L(4n), Rt.L(5n)]), Nt.Wds.snoc(Args(t, i, l, d), w), s, x)):
  match n s:
    case 0n _:
      Unit{}
    case 1n+(+p) Nt.State{+m, +gs, +pages, +max, +oks}:
      +z = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      fields.fn(p, x, Args(w, i, l, d), z, k, m0, {==}, loop(w)(i)(l)(d)(z)(le)(h))

def split.of(n: Nat, +x: Ss.Fix, +k: Nat, +m0: Lo.Ws(), +t: Nt.Wd, +i: Nat, +l: Nt.Wd, +d: Nt.Wd, +s: Nt.State, +le: Gc.Le(i, 15n), loop: Loop(x, k, m0, n), +h: Lo.Safe(k, m0, s)) -> P(k, m0, Run(n, Split.ins(), Args(t, i, l, d), s, x)):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      +g = {Rt.Go(Rt.Rt.fields(), [Rt.L(6n), Rt.L(1n), Rt.L(2n), Rt.L(3n), Rt.L(4n), Rt.L(5n)]) : Nt.Ins}
      +ls = Args(t, i, l, d)
      Lo.words(k, m0, Nt.State.exps(s, [Rt.L(0n)], ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{Sl.Rt.split()}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Run(p, b, ws, s, x), w => s2 => Run(1n+p, g, Nt.Wds.snoc(ls, w), s2, x))), +ws =>
        Lo.after.call(k, m0, Nt.Fun.code(Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{Sl.Rt.split()}), List.length(&2, Nt.Wd, ws)), b => Run(p, b, ws, s, x), w => s2 => Run(1n+p, g, Nt.Wds.snoc(ls, w), s2, x), split(x, p, ws, s, k, m0, h),
          +w => +s2 => +h2 => split.next(1n+p, x, k, m0, t, i, l, d, w, s2, le, loop, h2)))

# Its tests
# ---------

def Odd() -> Nt.Ins:
  Rt.Ins.odd()

def Tree.ins() -> Nt.Ins:
  Rt.If1(Nt.Test.exact{Sl.Name.leaf(), 1n}, Sl.Exp.tree(Rt.L(0n)), Rt.Eq(Rt.L(5n), Rt.N(0n), Rt.If1(Nt.Test.arr{}, Rt.L(0n), Rt.Fields.leaf(), Split.ins()), Odd()), Split.ins())

def Other.ins() -> Nt.Ins:
  Rt.If1(Nt.Test.is_ctor{}, Rt.L(0n), Tree.ins(), Odd())

def Rest.ins() -> Nt.Ins:
  Rt.Live(Rt.L(0n), Rt.L(5n), Take.ins(), Other.ins())

# one of two codes that use the loop: the test says which one
def one.of(+k: Nat, +m0: Lo.Ws(), b: Maybe<&2, Bool>, -A: Type, a: A, -f: Nt.Res, -g: Nt.Res, h: A -> P(k, m0, f), i: A -> P(k, m0, g)) -> P(k, m0, Nt.Res.if(b, u => f, u => g)):
  match b:
    case Some{True{}}:
      h(a)
    case Some{False{}}:
      i(a)
    case None{}:
      Unit{}

def odd.of(+n: Nat, +x: Ss.Fix, +k: Nat, +m0: Lo.Ws(), +ls: Lo.Ws(), +s: Nt.State, +h: Lo.Safe(k, m0, s)) -> P(k, m0, Run(n, Odd(), ls, s, x)):
  tame.run(n, Odd(), ls, s, x, k, m0, {==}, h)

# the words before the address 8 are needed only when the last word is 0, and it is 1
def tree.zero(+n: Nat, +x: Ss.Fix, +k: Nat, +m0: Lo.Ws(), +t: Nt.Wd, +i: Nat, +l: Nt.Wd, +d: Nt.Wd, s: Nt.State, +c: Nt.Ins, +h: Lo.Safe(k, m0, s)) -> P(k, m0, Run(n, Rt.Eq(Rt.L(5n), Rt.N(0n), c, Odd()), Args(t, i, l, d), s, x)):
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      run.if(n, x, k, m0, Nt.Test.eq{}, Rt.L(5n), Rt.N(0n), c, Odd(), Args(t, i, l, d), Nt.State{m, gs, pages, max, oks}, odd.of(n, x, k, m0, Args(t, i, l, d), Nt.State{m, gs, pages, max, oks}, h))

def tree.of(+n: Nat, +x: Ss.Fix, +k: Nat, +m0: Lo.Ws(), +t: Nt.Wd, +i: Nat, +l: Nt.Wd, +d: Nt.Wd, +s: Nt.State, +le: Gc.Le(i, 15n), loop: Loop(x, k, m0, n), +h: Lo.Safe(k, m0, s)) -> P(k, m0, Run(n, Tree.ins(), Args(t, i, l, d), s, x)):
  +ls = Args(t, i, l, d)
  +c = {Rt.If1(Nt.Test.arr{}, Rt.L(0n), Rt.Fields.leaf(), Split.ins()) : Nt.Ins}
  run.if(n, x, k, m0, Nt.Test.exact{Sl.Name.leaf(), 1n}, Sl.Exp.tree(Rt.L(0n)), Sl.Exp.any(), Rt.Eq(Rt.L(5n), Rt.N(0n), c, Odd()), Split.ins(), ls, s, one.of(k, m0, Nt.State.test(s, Nt.Test.exact{Sl.Name.leaf(), 1n}, Sl.Exp.tree(Rt.L(0n)), Sl.Exp.any(), ls), Loop(x, k, m0, n), loop, Run(n, Rt.Eq(Rt.L(5n), Rt.N(0n), c, Odd()), ls, s, x), Run(n, Split.ins(), ls, s, x),
    _ => tree.zero(n, x, k, m0, t, i, l, d, s, c, h), lo => split.of(n, x, k, m0, t, i, l, d, s, le, lo, h)))

def other.of(+n: Nat, +x: Ss.Fix, +k: Nat, +m0: Lo.Ws(), +t: Nt.Wd, +i: Nat, +l: Nt.Wd, +d: Nt.Wd, +s: Nt.State, +le: Gc.Le(i, 15n), loop: Loop(x, k, m0, n), +h: Lo.Safe(k, m0, s)) -> P(k, m0, Run(n, Other.ins(), Args(t, i, l, d), s, x)):
  +ls = Args(t, i, l, d)
  run.if(n, x, k, m0, Nt.Test.is_ctor{}, Rt.L(0n), Sl.Exp.any(), Tree.ins(), Odd(), ls, s, one.of(k, m0, Nt.State.test(s, Nt.Test.is_ctor{}, Rt.L(0n), Sl.Exp.any(), ls), Loop(x, k, m0, n), loop, Run(n, Tree.ins(), ls, s, x), Run(n, Odd(), ls, s, x),
    lo => tree.of(n, x, k, m0, t, i, l, d, s, le, lo, h), _ => odd.of(n, x, k, m0, ls, s, h)))

def rest.zero(+n: Nat, +x: Ss.Fix, +k: Nat, +m0: Lo.Ws(), +t: Nt.Wd, +i: Nat, +l: Nt.Wd, +d: Nt.Wd, s: Nt.State, +le: Gc.Le(i, 15n), loop: Loop(x, k, m0, n), +h: Lo.Safe(k, m0, s)) -> P(k, m0, Run(n, Rt.Eq(Rt.L(5n), Rt.N(0n), Take.ins(), Other.ins()), Args(t, i, l, d), s, x)):
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      run.if(n, x, k, m0, Nt.Test.eq{}, Rt.L(5n), Rt.N(0n), Take.ins(), Other.ins(), Args(t, i, l, d), Nt.State{m, gs, pages, max, oks}, other.of(n, x, k, m0, t, i, l, d, Nt.State{m, gs, pages, max, oks}, le, loop, h))

def rest.of(+n: Nat, +x: Ss.Fix, +k: Nat, +m0: Lo.Ws(), +t: Nt.Wd, +i: Nat, +l: Nt.Wd, +d: Nt.Wd, +s: Nt.State, +le: Gc.Le(1n+i, 15n), loop: Loop(x, k, m0, n), +h: Lo.Safe(k, m0, s)) -> P(k, m0, Run(n, Rest.ins(), Args(t, i, l, d), s, x)):
  +ls = Args(t, i, l, d)
  +li = {K.le.trans(i, 1n+i, 15n, L.le.up(1n, i), le) : Gc.Le(i, 15n)}
  +two = {Rt.If1(Nt.Test.pair{Bk.Quan.Q2{}}, Rt.L(0n), Rt.Eq(Rt.L(5n), Rt.N(0n), Take.ins(), Other.ins()), Other.ins()) : Nt.Ins}
  run.if(n, x, k, m0, Nt.Test.pair{Bk.Quan.Q1{}}, Rt.L(0n), Sl.Exp.any(), Take.ins(), two, ls, s, one.of(k, m0, Nt.State.test(s, Nt.Test.pair{Bk.Quan.Q1{}}, Rt.L(0n), Sl.Exp.any(), ls), Loop(x, k, m0, n), loop, Run(n, Take.ins(), ls, s, x), Run(n, two, ls, s, x),
    lo => take.of(n, x, k, m0, t, i, l, d, s, le, lo, h),
    lo => run.if(n, x, k, m0, Nt.Test.pair{Bk.Quan.Q2{}}, Rt.L(0n), Sl.Exp.any(), Rt.Eq(Rt.L(5n), Rt.N(0n), Take.ins(), Other.ins()), Other.ins(), ls, s, one.of(k, m0, Nt.State.test(s, Nt.Test.pair{Bk.Quan.Q2{}}, Rt.L(0n), Sl.Exp.any(), ls), Loop(x, k, m0, n), lo, Run(n, Rt.Eq(Rt.L(5n), Rt.N(0n), Take.ins(), Other.ins()), ls, s, x), Run(n, Other.ins(), ls, s, x),
      lo2 => rest.zero(n, x, k, m0, t, i, l, d, s, li, lo2, h), lo2 => other.of(n, x, k, m0, t, i, l, d, s, li, lo2, h)))))

# 15 fields are the most
def full.if(b: Bool, +n: Nat, +x: Ss.Fix, +k: Nat, +m0: Lo.Ws(), +t: Nt.Wd, +i: Nat, +l: Nt.Wd, +d: Nt.Wd, +s: Nt.State, +le: Gc.Le(i, 15n), loop: Loop(x, k, m0, n), +h: Lo.Safe(k, m0, s), +e: {Nat.is_eq(i, 15n) == b : Bool}) -> P(k, m0, Nt.Res.if(Some{b}, u => Run(n, Odd(), Args(t, i, l, d), s, x), u => Run(n, Rest.ins(), Args(t, i, l, d), s, x))):
  match b:
    case True{}:
      odd.of(n, x, k, m0, Args(t, i, l, d), s, h)
    case False{}:
      rest.of(n, x, k, m0, t, i, l, d, s, K.lt.le(i, 15n, K.lt.before(i, 15n, K.le.lt(i, 16n, le), e)), loop, h)

def full.of(+n: Nat, +x: Ss.Fix, +k: Nat, +m0: Lo.Ws(), +t: Nt.Wd, +i: Nat, +l: Nt.Wd, +d: Nt.Wd, s: Nt.State, +le: Gc.Le(i, 15n), loop: Loop(x, k, m0, n), +h: Lo.Safe(k, m0, s)) -> P(k, m0, Run(n, Rt.Eq(Rt.L(2n), Rt.N(15n), Odd(), Rest.ins()), Args(t, i, l, d), s, x)):
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      run.if(n, x, k, m0, Nt.Test.eq{}, Rt.L(2n), Rt.N(15n), Odd(), Rest.ins(), Args(t, i, l, d), Nt.State{m, gs, pages, max, oks}, full.if(Nat.is_eq(i, 15n), n, x, k, m0, t, i, l, d, Nt.State{m, gs, pages, max, oks}, le, loop, h, {==}))

def End.ins() -> Nt.Ins:
  Rt.Eq(Rt.L(2n), Rt.N(0n), Nt.Ins.ret{Nt.Exp.op{Nt.Op.build{}, Rt.L(3n), Rt.N(0n)}},
    Nt.Ins.let{Nt.Exp.op{Nt.Op.move{}, Nt.Exp.op{Nt.Op.build{}, Rt.L(3n), Rt.L(2n)}, Rt.L(1n)}, Rt.Eq(Rt.L(4n), Rt.N(1n), Nt.Ins.ret{Rt.Op1(Nt.Op.data{}, Rt.L(6n))}, Nt.Ins.ret{Rt.L(6n)})})

def round(+n: Nat, +x: Ss.Fix, +k: Nat, +m0: Lo.Ws(), +t: Nt.Wd, +i: Nat, +l: Nt.Wd, +d: Nt.Wd, +s: Nt.State, +le: Gc.Le(i, 15n), loop: Loop(x, k, m0, n), +h: Lo.Safe(k, m0, s)) -> P(k, m0, Run(n, Fields(), Args(t, i, l, d), s, x)):
  +ls = Args(t, i, l, d)
  run.if(n, x, k, m0, Nt.Test.lab{Pg.Program.name.unit()}, Rt.L(0n), Sl.Exp.any(), End.ins(), Rt.Eq(Rt.L(2n), Rt.N(15n), Odd(), Rest.ins()), ls, s, one.of(k, m0, Nt.State.test(s, Nt.Test.lab{Pg.Program.name.unit()}, Rt.L(0n), Sl.Exp.any(), ls), Loop(x, k, m0, n), loop, Run(n, End.ins(), ls, s, x), Run(n, Rt.Eq(Rt.L(2n), Rt.N(15n), Odd(), Rest.ins()), ls, s, x),
    _ => tame.run(n, End.ins(), ls, s, x, k, m0, {==}, h), lo => full.of(n, x, k, m0, t, i, l, d, s, le, lo, h)))

# FACT: Rt.fields at the address 8
def fields(n: Nat, +x: Ss.Fix, +k: Nat, +m0: Lo.Ws(), +t: Nt.Wd, +i: Nat, +l: Nt.Wd, +d: Nt.Wd, +s: Nt.State, +le: Gc.Le(i, 15n), +h: Lo.Safe(k, m0, s)) -> P(k, m0, Run(n, Fields(), Args(t, i, l, d), s, x)):
  match n:
    case 0n:
      round(0n, x, k, m0, t, i, l, d, s, le, Unit{}, h)
    case 1n+(+p):
      round(1n+p, x, k, m0, t, i, l, d, s, le, +t2 => +i2 => +l2 => +d2 => +s2 => +le2 => +h2 => fields(p, x, k, m0, t2, i2, l2, d2, s2, le2, h2), h)

# Rt.strict
# ---------

def Back.ins() -> Nt.Ins:
  Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(2n), Rt.N(0n)), Nt.Ins.ret{Rt.L(3n)}}

def Call.ins() -> Nt.Ins:
  Nt.Ins.call{Rt.Rt.fields(), [Nt.Exp.load{Rt.L(0n), 1n}, Rt.A(Rt.Strict.fields()), Rt.N(0n), Rt.L(1n), Rt.N(1n), Rt.N(1n)], Back.ins()}

def At.ins() -> Nt.Ins:
  Nt.Ins.let{Rt.Reg(Nt.Reg.hp()), Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(2n), Rt.N(0n)), Call.ins()}}

def Lab.ins() -> Nt.Ins:
  Nt.Ins.let{Nt.Exp.load{Rt.L(0n), 0n}, Rt.If1(Nt.Test.is_lab{}, Rt.L(1n), At.ins(), Rt.Ret(Nt.Wd.odd{Pg.Program.name.unit()}))}

# the local 2 is the address a, and Reg.hp gets it
def set.two(+n: Nat, +x: Ss.Fix, +k: Nat, +m0: Lo.Ws(), +ls: Lo.Ws(), +a: Nat, s: Nt.State, +d: Nt.Ins, +e: {Nt.Wds.get(ls, 2n) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}, +le: Gc.Le(Nat.add(k, 24n), a), +h: Lo.Safe(k, m0, s), go: @+s2: Nt.State -> Lo.Safe(k, m0, s2) -> P(k, m0, Run(n, d, ls, s2, x))) ->
  P(k, m0, Run(n, Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(2n), Rt.N(0n)), d}, ls, s, x)):
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +z = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      run.set(n, x, k, m0, 0n, Rt.Plus(Rt.L(2n), Rt.N(0n)), d, ls, z, (%Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(ls, 2n), Some{Nt.Wd.adr{a}}, e) : P(k, m0, Nt.Res.word(Nt.Exp.op.run(Nt.Op.plus{}, _, Some{Nt.Wd.num{0n}}), w => Run(n, d, ls, Nt.State.set(z, 0n, w), x)));
        Lo.word.far(k, m0, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{a}}, Some{Nt.Wd.num{0n}}), Lo.far.plus(k, a, Some{Nt.Wd.num{0n}}, le), w => Run(n, d, ls, Nt.State.set(z, 0n, w), x), +w => f => go(Nt.State.set(z, 0n, w))(Lo.set(k, m0, z, 0n, w, Inl{f}, h)))))

def call.words(+k: Nat, +m0: Lo.Ws(), w: Maybe<&2, Nt.Wd>, +l: Nt.Wd, -f: Lo.Ws() -> Nt.Res, h: @+t: Nt.Wd -> P(k, m0, f(Args(t, 0n, l, Nt.Wd.num{1n})))) ->
  P(k, m0, Nt.Res.words(Nt.Wds.cons(w, Some{[Nt.Wd.adr{8n}, Nt.Wd.num{0n}, l, Nt.Wd.num{1n}, Nt.Wd.num{1n}]}), ws => f(ws))):
  match w:
    case Some{+t}:
      h(t)
    case None{}:
      Unit{}

def call.of(n: Nat, +x: Ss.Fix, +k: Nat, +m0: Lo.Ws(), +v: Nt.Wd, +l: Nt.Wd, +a: Nat, s: Nt.State, +le: Gc.Le(Nat.add(k, 24n), a), +h: Lo.Safe(k, m0, s)) -> P(k, m0, Run(n, Call.ins(), [v, l, Nt.Wd.adr{a}], s, x)):
  match n s:
    case 0n _:
      Unit{}
    case 1n+(+p) Nt.State{+m, +gs, +pages, +max, +oks}:
      +z = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      +ls = {[v, l, Nt.Wd.adr{a}] : Lo.Ws()}
      +f = {Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{Rt.Rt.fields()}) : Maybe<&2, Nt.Fun>}
      call.words(k, m0, Nt.State.exp(z, Nt.Exp.load{Rt.L(0n), 1n}, ls), l, ws => Nt.Res.code(Nt.Fun.code(f, List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Run(p, b, ws, z, x), w => s2 => Run(1n+p, Back.ins(), Nt.Wds.snoc(ls, w), s2, x))), +t =>
        Lo.after.call(k, m0, Nt.Fun.code(f, 6n), b => Run(p, b, Args(t, 0n, l, Nt.Wd.num{1n}), z, x), w => s2 => Run(1n+p, Back.ins(), Nt.Wds.snoc(ls, w), s2, x), fields.fn(p, x, Args(t, 0n, l, Nt.Wd.num{1n}), z, k, m0, {==}, fields(p, x, k, m0, t, 0n, l, Nt.Wd.num{1n}, z, {==}, h)),
          +w => +s2 => +h2 => set.two(1n+p, x, k, m0, [v, l, Nt.Wd.adr{a}, w], a, s2, Nt.Ins.ret{Rt.L(3n)}, {==}, le, h2, +s3 => +h3 => tame.run(1n+p, Nt.Ins.ret{Rt.L(3n)}, [v, l, Nt.Wd.adr{a}, w], s3, x, k, m0, {==}, h3))))

def hp.at(+n: Nat, +x: Ss.Fix, +k: Nat, +m0: Lo.Ws(), +v: Nt.Wd, +l: Nt.Wd, +m: Lo.Ws(), +gs: Lo.Ws(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, hi: Lo.High(k, gs), +eq: Lo.Same(k, m0, m)) -> P(k, m0, Run(n, At.ins(), [v, l], Nt.State{m, gs, pages, max, oks}, x)):
  match hi:
    case Tuple{+a, Tuple{+rest, Tuple{+e, +le}}}:
      %Equal.sym(Lo.Ws(), gs, Con{Nt.Wd.adr{a}, rest}, e) : P(k, m0, Run(n, At.ins(), [v, l], Nt.State{m, _, pages, max, oks}, x))
      run.let(n, x, k, m0, Rt.Reg(Nt.Reg.hp()), Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(2n), Rt.N(0n)), Call.ins()}, [v, l], Nt.State{m, Con{Nt.Wd.adr{a}, rest}, pages, max, oks}, set.two(n, x, k, m0, [v, l, Nt.Wd.adr{a}], a, Nt.State{m, Con{Nt.Wd.adr{a}, rest}, pages, max, oks}, Call.ins(), {==}, le, ((a, (rest, ({==}, le))), eq), +s2 => +h2 => call.of(n, x, k, m0, v, l, a, s2, le, h2)))

def hp.of(+n: Nat, +x: Ss.Fix, +k: Nat, +m0: Lo.Ws(), +v: Nt.Wd, +l: Nt.Wd, s: Nt.State, h: Lo.Safe(k, m0, s)) -> P(k, m0, Run(n, At.ins(), [v, l], s, x)):
  match s h:
    case Nt.State{+m, +gs, +pages, +max, +oks} Tuple{hi, +eq}:
      hp.at(n, x, k, m0, v, l, m, gs, pages, max, oks, hi, eq)

def Odd.ins() -> Nt.Ins:
  Rt.Ret(Nt.Wd.odd{Pg.Program.name.unit()})

def lab.of(+n: Nat, +x: Ss.Fix, +k: Nat, +m0: Lo.Ws(), +v: Nt.Wd, +s: Nt.State, +h: Lo.Safe(k, m0, s)) -> P(k, m0, Run(n, Lab.ins(), [v], s, x)):
  run.let(n, x, k, m0, Nt.Exp.load{Rt.L(0n), 0n}, Rt.If1(Nt.Test.is_lab{}, Rt.L(1n), At.ins(), Odd.ins()), [v], s, Lo.word(k, m0, Nt.State.exp(s, Nt.Exp.load{Rt.L(0n), 0n}, [v]), w => Run(n, Rt.If1(Nt.Test.is_lab{}, Rt.L(1n), At.ins(), Odd.ins()), [v, w], s, x), +l =>
    run.if(n, x, k, m0, Nt.Test.is_lab{}, Rt.L(1n), Sl.Exp.any(), At.ins(), Odd.ins(), [v, l], s, Lo.test(k, m0, Nt.State.test(s, Nt.Test.is_lab{}, Rt.L(1n), Sl.Exp.any(), [v, l]), Run(n, At.ins(), [v, l], s, x), Run(n, Odd.ins(), [v, l], s, x), hp.of(n, x, k, m0, v, l, s, h), tame.run(n, Odd.ins(), [v, l], s, x, k, m0, {==}, h)))))

def Strict.code() -> Nt.Ins:
  Rt.Live(Rt.L(0n), Rt.N(1n), Lab.ins(), Odd.ins())

def strict.zero(+n: Nat, +x: Ss.Fix, +k: Nat, +m0: Lo.Ws(), +v: Nt.Wd, s: Nt.State, +h: Lo.Safe(k, m0, s)) -> P(k, m0, Run(n, Rt.Eq(Rt.N(1n), Rt.N(0n), Lab.ins(), Odd.ins()), [v], s, x)):
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      run.if(n, x, k, m0, Nt.Test.eq{}, Rt.N(1n), Rt.N(0n), Lab.ins(), Odd.ins(), [v], Nt.State{m, gs, pages, max, oks}, tame.run(n, Odd.ins(), [v], Nt.State{m, gs, pages, max, oks}, x, k, m0, {==}, h))

def strict.of(+n: Nat, +x: Ss.Fix, +k: Nat, +m0: Lo.Ws(), +v: Nt.Wd, +s: Nt.State, +h: Lo.Safe(k, m0, s)) -> P(k, m0, Run(n, Strict.code(), [v], s, x)):
  +two = {Rt.If1(Nt.Test.pair{Bk.Quan.Q2{}}, Rt.L(0n), Rt.Eq(Rt.N(1n), Rt.N(0n), Lab.ins(), Odd.ins()), Odd.ins()) : Nt.Ins}
  run.if(n, x, k, m0, Nt.Test.pair{Bk.Quan.Q1{}}, Rt.L(0n), Sl.Exp.any(), Lab.ins(), two, [v], s, Lo.test(k, m0, Nt.State.test(s, Nt.Test.pair{Bk.Quan.Q1{}}, Rt.L(0n), Sl.Exp.any(), [v]), Run(n, Lab.ins(), [v], s, x), Run(n, two, [v], s, x), lab.of(n, x, k, m0, v, s, h),
    run.if(n, x, k, m0, Nt.Test.pair{Bk.Quan.Q2{}}, Rt.L(0n), Sl.Exp.any(), Rt.Eq(Rt.N(1n), Rt.N(0n), Lab.ins(), Odd.ins()), Odd.ins(), [v], s, Lo.test(k, m0, Nt.State.test(s, Nt.Test.pair{Bk.Quan.Q2{}}, Rt.L(0n), Sl.Exp.any(), [v]), Run(n, Rt.Eq(Rt.N(1n), Rt.N(0n), Lab.ins(), Odd.ins()), [v], s, x), Run(n, Odd.ins(), [v], s, x),
      strict.zero(n, x, k, m0, v, s, h), tame.run(n, Odd.ins(), [v], s, x, k, m0, {==}, h)))))

# FACT: Rt.strict
def strict(+n: Nat, x: Ss.Fix, ws: Lo.Ws(), +s: Nt.State, +k: Nat, +m0: Lo.Ws(), +h: Lo.Safe(k, m0, s)) -> P(k, m0, Gc.Fn.run(n, Nt.Fn.rt{Rt.Rt.strict()}, ws, s, Ss.Fix.fs(x))):
  match x ws:
    case Ss.Fix{_, _, _, _, _} Nil{}:
      Unit{}
    case Ss.Fix{+y, +q, +max, +st, +ps} Con{+v, Nil{}}:
      strict.of(n, Ss.Fix{y, q, max, st, ps}, k, m0, v, s, h)
    case Ss.Fix{_, _, _, _, _} Con{_, Con{_, _}}:
      Unit{}

# Rt.byte
# -------

def Bytes.us() -> Cl.Us():
  [28n, 29n, 30n]

def or.none(b: Bool, h: Cl.T(Bool.or(b, False{}))) -> Cl.T(b):
  match b:
    case True{}:
      {==}
    case False{}:
      h

# u is 31
def only(+u: Nat, h: Cl.T(Cl.has([31n], u))) -> {31n == u : Nat}:
  K.eq.nat(31n, u, or.none(Nat.is_eq(31n, u), h))

# a function of us or [31n], when the codes with p steps keep the words
def enter.with(+k: Nat, +m0: Lo.Ws(), +us: Cl.Us(), +x: Ss.Fix, +a: Lo.Tames(us, us, [31n], Ss.Fix.fs(x)), +u: Nat, +p: Nat, +ws: Lo.Ws(), +s: Nt.State, o: Lo.Knows(us, [31n], u), +h: Lo.Safe(k, m0, s), go: @+b: Nt.Ins -> Lo.Tame(b, us, [31n]) -> P(k, m0, Nt.Ins.run(p, b, ws, s, Ss.Fix.fs(x)))) ->
  P(k, m0, Gc.Fn.run(p, Nt.Fn.rt{u}, ws, s, Ss.Fix.fs(x))):
  match o:
    case Inl{+i}:
      +d = Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{u})
      Lo.code(k, m0, Nt.Fun.code(d, List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, s, Ss.Fix.fs(x)), +b => e => go(b)(Lo.code.in(d, List.length(&2, Nt.Wd, ws), b, us, [31n], e, Lo.tames.at(us, u, us, [31n], Ss.Fix.fs(x), a, i))))
    case Inr{+i}:
      (%only(u, i) : P(k, m0, Gc.Fn.run(p, Nt.Fn.rt{_}, ws, s, Ss.Fix.fs(x))); strict(p, x, ws, s, k, m0, h))

# FACT: a code of this form keeps the words
def goes.with(n: Nat, c: Nt.Ins, +k: Nat, +m0: Lo.Ws(), +us: Cl.Us(), +x: Ss.Fix, +a: Lo.Tames(us, us, [31n], Ss.Fix.fs(x)), +ls: Lo.Ws(), +s: Nt.State, t: Lo.Tame(c, us, [31n]), +h: Lo.Safe(k, m0, s)) -> P(k, m0, Nt.Ins.run(n, c, ls, s, Ss.Fix.fs(x))):
  match n c t:
    case +n0 Nt.Ins.let{+e, +d} +t:
      Lo.word(k, m0, Nt.State.exp(s, e, ls), w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s, Ss.Fix.fs(x)), +w => goes.with(n0, d, k, m0, us, x, a, Nt.Wds.snoc(ls, w), s, t, h))
    case +n0 Nt.Ins.if{+o, +y, +z, +c1, +c2} Tuple{+t1, +t2}:
      Lo.test(k, m0, Nt.State.test(s, o, y, z, ls), Nt.Ins.run(n0, c1, ls, s, Ss.Fix.fs(x)), Nt.Ins.run(n0, c2, ls, s, Ss.Fix.fs(x)), goes.with(n0, c1, k, m0, us, x, a, ls, s, t1, h), goes.with(n0, c2, k, m0, us, x, a, ls, s, t2, h))
    case +n0 Nt.Ins.cell{+y, +es, +d} +t:
      Lo.words(k, m0, Nt.State.exps(s, es, ls), ws => Nt.Res.made(Nt.State.cell(s, y, ws), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, Ss.Fix.fs(x))), +ws =>
        Lo.made(k, m0, Nt.State.cell(s, y, ws), Lo.cell(k, m0, s, y, ws, h), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, Ss.Fix.fs(x)), +w => +s2 => +h2 => goes.with(n0, d, k, m0, us, x, a, Nt.Wds.snoc(ls, w), s2, t, h2)))
    case +n0 Nt.Ins.store{+b, +i, +e, +d} Tuple{+f, +t}:
      Lo.adr(k, m0, Nt.State.exp(s, b, ls), i, Lo.past.run(k, m0, s, b, ls, f, h), q => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, q, w), s2 => Nt.Ins.run(n0, d, ls, s2, Ss.Fix.fs(x)))), +q => +o =>
        Lo.word(k, m0, Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, q, w), s2 => Nt.Ins.run(n0, d, ls, s2, Ss.Fix.fs(x))), +w =>
          Lo.state(k, m0, Nt.State.store(s, q, w), Lo.store(k, m0, s, q, w, o, h), s2 => Nt.Ins.run(n0, d, ls, s2, Ss.Fix.fs(x)), +s2 => +h2 => goes.with(n0, d, k, m0, us, x, a, ls, s2, t, h2))))
    case +n0 Nt.Ins.set{+i, +e, +d} Tuple{Inl{+f}, +t}:
      Lo.word.far(k, m0, Nt.State.exp(s, e, ls), Lo.past.run(k, m0, s, e, ls, f, h), w => Nt.Ins.run(n0, d, ls, Nt.State.set(s, i, w), Ss.Fix.fs(x)), +w => fw => goes.with(n0, d, k, m0, us, x, a, ls, Nt.State.set(s, i, w), t, Lo.set(k, m0, s, i, w, Inl{fw}, h)))
    case +n0 Nt.Ins.set{+i, +e, +d} Tuple{Inr{+f}, +t}:
      Lo.word(k, m0, Nt.State.exp(s, e, ls), w => Nt.Ins.run(n0, d, ls, Nt.State.set(s, i, w), Ss.Fix.fs(x)), +w => goes.with(n0, d, k, m0, us, x, a, ls, Nt.State.set(s, i, w), t, Lo.set(k, m0, s, i, w, Inr{f}, h)))
    case +n0 Nt.Ins.put{+b, +y, +e, +d} t:
      Empty.absurd(P(k, m0, Nt.Ins.run(n0, Nt.Ins.put{b, y, e, d}, ls, s, Ss.Fix.fs(x))), t)
    case +n0 Nt.Ins.grow{+e, +d} +t:
      Lo.num(k, m0, Nt.State.exp(s, e, ls), j => Nt.Res.made(Nt.State.grow(s, j), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, Ss.Fix.fs(x))), +j =>
        Lo.made(k, m0, Nt.State.grow(s, j), Lo.grow(k, m0, s, j, h), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, Ss.Fix.fs(x)), +w => +s2 => +h2 => goes.with(n0, d, k, m0, us, x, a, Nt.Wds.snoc(ls, w), s2, t, h2)))
    case +n0 Nt.Ins.flat_get{+e, +d} +t:
      Lo.word(k, m0, Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s, Ss.Fix.fs(x)), +w => goes.with(n0, d, k, m0, us, x, a, Nt.Wds.snoc(ls, w), s, t, h))
    case +n0 Nt.Ins.flat_set{+b, +e, +d} t:
      Empty.absurd(P(k, m0, Nt.Ins.run(n0, Nt.Ins.flat_set{b, e, d}, ls, s, Ss.Fix.fs(x))), t)
    case +n0 Nt.Ins.flat_grow{+e, +d} t:
      Empty.absurd(P(k, m0, Nt.Ins.run(n0, Nt.Ins.flat_grow{e, d}, ls, s, Ss.Fix.fs(x))), t)
    case 0n Nt.Ins.call{_, _, _} _:
      Unit{}
    case 1n+(+p) Nt.Ins.call{+u, +es, +d} Tuple{+o, +t}:
      Lo.words(k, m0, Nt.State.exps(s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, Ss.Fix.fs(x)), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, Ss.Fix.fs(x)))), +ws =>
        Lo.after.call(k, m0, Nt.Fun.code(Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, s, Ss.Fix.fs(x)), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, Ss.Fix.fs(x)),
          enter.with(k, m0, us, x, a, u, p, ws, s, o, h, +b => +tb => goes.with(p, b, k, m0, us, x, a, ws, s, tb, h)), +w => +s2 => +h2 => goes.with(1n+p, d, k, m0, us, x, a, Nt.Wds.snoc(ls, w), s2, t, h2)))
    case 0n Nt.Ins.fix{+o, +y, +z, +b, +u, _, +d} Tuple{_, +t}:
      Lo.fix(k, m0, Nt.State.test(s, o, y, z, ls), Nt.State.exp(s, b, ls), w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, Ss.Fix.fs(x)), Nt.Res.more{}, +w => goes.with(0n, d, k, m0, us, x, a, Nt.Wds.snoc(ls, w), s, t, h), Unit{})
    case 1n+(+p) Nt.Ins.fix{+o, +y, +z, +b, +u, +es, +d} Tuple{+q, +t}:
      Lo.fix(k, m0, Nt.State.test(s, o, y, z, ls), Nt.State.exp(s, b, ls), w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s, Ss.Fix.fs(x)),
        Nt.Res.words(Nt.State.exps(s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), v => Nt.Res.need(Nt.Ins.run(p, v, ws, s, Ss.Fix.fs(x)), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, Ss.Fix.fs(x))))),
        +w => goes.with(1n+p, d, k, m0, us, x, a, Nt.Wds.snoc(ls, w), s, t, h),
        Lo.words(k, m0, Nt.State.exps(s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), v => Nt.Res.need(Nt.Ins.run(p, v, ws, s, Ss.Fix.fs(x)), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, Ss.Fix.fs(x)))), +ws =>
          Lo.after.fix(k, m0, Nt.Fun.code(Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), v => Nt.Ins.run(p, v, ws, s, Ss.Fix.fs(x)), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, Ss.Fix.fs(x)),
            enter.with(k, m0, us, x, a, u, p, ws, s, q, h, +b => +tb => goes.with(p, b, k, m0, us, x, a, ws, s, tb, h)), +w => +s2 => +h2 => goes.with(1n+p, d, k, m0, us, x, a, Nt.Wds.snoc(ls, w), s2, t, h2))))
    case 0n Nt.Ins.jump{_, _} _:
      Unit{}
    case 1n+(+p) Nt.Ins.jump{+f, +es} Tuple{+u, Tuple{+e, +o}}:
      Lo.words(k, m0, Nt.State.exps(s, es, ls), ws => Gc.Fn.run(p, f, ws, s, Ss.Fix.fs(x)), +ws =>
        (%Equal.sym(Nt.Fn, f, Nt.Fn.rt{u}, e) : P(k, m0, Gc.Fn.run(p, _, ws, s, Ss.Fix.fs(x)));
          enter.with(k, m0, us, x, a, u, p, ws, s, o, h, +b => +tb => goes.with(p, b, k, m0, us, x, a, ws, s, tb, h))))
    case +n0 Nt.Ins.goto{+i, +es} t:
      Empty.absurd(P(k, m0, Nt.Ins.run(n0, Nt.Ins.goto{i, es}, ls, s, Ss.Fix.fs(x))), t)
    case _ Nt.Ins.ret{+e} _:
      Lo.word(k, m0, Nt.State.exp(s, e, ls), w => Nt.Res.ret{w, s}, +w => h)
    case _ Nt.Ins.trap{} _:
      Unit{}

# FACT: so does a function with such a code, which calls others like it
def fun.with(+k: Nat, +m0: Lo.Ws(), +us: Cl.Us(), +x: Ss.Fix, +a: Lo.Tames(us, us, [31n], Ss.Fix.fs(x)), +u: Nat, +i: Cl.T(Cl.has(us, u)), +n: Nat, +ws: Lo.Ws(), +s: Nt.State, +h: Lo.Safe(k, m0, s)) -> P(k, m0, Gc.Fn.run(n, Nt.Fn.rt{u}, ws, s, Ss.Fix.fs(x))):
  enter.with(k, m0, us, x, a, u, n, ws, s, Inl{i}, h, +b => +tb => goes.with(n, b, k, m0, us, x, a, ws, s, tb, h))

def byte.one(+c: Nt.Ins, +h: Cl.T(Lo.is.tame(c, Bytes.us(), [31n]))) -> Lo.Tame(c, Bytes.us(), [31n]):
  Lo.tame.of(c, Bytes.us(), [31n], h)

def byte.tame(x: Ss.Fix) -> Lo.Tames(Bytes.us(), Bytes.us(), [31n], Ss.Fix.fs(x)):
  match x:
    case Ss.Fix{_, _, _, _, _}:
      (byte.one(Fun.code(Rt.Fun.byte()), {==}), (byte.one(Fun.code(Rt.Fun.bits()), {==}), (byte.one(Fun.code(Rt.Fun.bit()), {==}), Unit{})))

# FACT: Rt.byte
def byte(+n: Nat, +x: Ss.Fix, +ws: Lo.Ws(), +s: Nt.State, +k: Nat, +m0: Lo.Ws(), +h: Lo.Safe(k, m0, s)) -> P(k, m0, Gc.Fn.run(n, Nt.Fn.rt{Rt.Rt.byte()}, ws, s, Ss.Fix.fs(x))):
  fun.with(k, m0, Bytes.us(), x, byte.tame(x), Rt.Rt.byte(), {==}, n, ws, s, h)
