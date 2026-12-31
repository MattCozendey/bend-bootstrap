# N code: a run with fewer steps
# ==============================
#
# D.Does says what a code does with enough steps for the functions that it calls. A stretch of a role goes on with a goto at its end, and the run
# of the goto has all steps that the code had, less one. Here is that this also holds with fewer steps, or the run has too few: a call inside gives the same with
# fewer steps, or it has too few itself.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do

def Ws() -> Data:
  List<&2, Nt.Wd>

# the way that d takes through the code c ends with a goto of the word x with the words us in the state t
def Ends(c: Nt.Ins, +q: Nat, +ls: Ws(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res, d: Do.Does(c, q, ls, s, fs, r), +x: Nt.Wd, +us: Ws(), +t: Nt.State) -> Data:
  match c d:
    case Nt.Ins.let{+e, +c1} Tuple{+w, Tuple{_, k}}:
      Ends(c1, q, Nt.Wds.snoc(ls, w), s, fs, r, k, x, us, t)
    case Nt.Ins.if{+o, +a, +b, +c1, +c2} Inl{Tuple{_, k}}:
      Ends(c1, q, ls, s, fs, r, k, x, us, t)
    case Nt.Ins.if{+o, +a, +b, +c1, +c2} Inr{Tuple{_, k}}:
      Ends(c2, q, ls, s, fs, r, k, x, us, t)
    case Nt.Ins.cell{+u, +es, +c1} Tuple{+ws, Tuple{+w, Tuple{+s2, Tuple{_, Tuple{_, k}}}}}:
      Ends(c1, q, Nt.Wds.snoc(ls, w), s2, fs, r, k, x, us, t)
    case Nt.Ins.call{+u, +es, +c1} Tuple{+ws, Tuple{+w, Tuple{+s2, Tuple{_, Tuple{_, k}}}}}:
      Ends(c1, q, Nt.Wds.snoc(ls, w), s2, fs, r, k, x, us, t)
    case Nt.Ins.store{+a, +i, +e, +c1} Tuple{+b, Tuple{+w, Tuple{+s2, Tuple{_, Tuple{_, Tuple{_, k}}}}}}:
      Ends(c1, q, ls, s2, fs, r, k, x, us, t)
    case Nt.Ins.set{+i, +e, +c1} Tuple{+w, Tuple{_, k}}:
      Ends(c1, q, ls, Nt.State.set(s, i, w), fs, r, k, x, us, t)
    case Nt.Ins.goto{_, _} Tuple{+ws, Tuple{+w, _}}:
      Gc.And({w == x : Nt.Wd}, Gc.And({ws == us : Ws()}, {s == t : Nt.State}))
    case Nt.Ins.jump{_, _} _:
      Empty
    case Nt.Ins.ret{_} _:
      Empty
    case Nt.Ins.trap{} _:
      Empty
    case Nt.Ins.fix{_, _, _, _, _, _, _} _:
      Empty
    case Nt.Ins.put{_, _, _, _} _:
      Empty
    case Nt.Ins.grow{_, _} _:
      Empty
    case Nt.Ins.flat_get{_, _} _:
      Empty
    case Nt.Ins.flat_set{_, _, _} _:
      Empty
    case Nt.Ins.flat_grow{_, _} _:
      Empty

# the run e has too few steps, or it is the goto with q steps
def Tail(+e: Nt.Res, +q: Nat, +x: Nt.Wd, +us: Ws(), +t: Nt.State, +fs: List<&2, Nt.Fun>) -> Data:
  Gc.Alt({e == Nt.Res.more{} : Nt.Res}, {e == Gc.Wd.run(q, x, us, t, fs) : Nt.Res})

def then.tail(+e: Nt.Res, +g: Nt.Res, +w: Nt.Wd, +s2: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, +q: Nat, +x: Nt.Wd, +us: Ws(), +t: Nt.State, +fs: List<&2, Nt.Fun>, +eg: {g == Nt.Res.ret{w, s2} : Nt.Res}, o: Gc.Alt({e == Nt.Res.more{} : Nt.Res}, {g == e : Nt.Res}), h: Tail(f(w)(s2), q, x, us, t, fs)) ->
  Tail(Nt.Res.then(e, f), q, x, us, t, fs):
  match o:
    case Inl{+m}:
      %Equal.sym(Nt.Res, e, Nt.Res.more{}, m) : Tail(Nt.Res.then(_, f), q, x, us, t, fs)
      Inl{{==}}
    case Inr{+m}:
      %Equal.sym(Nt.Res, e, Nt.Res.ret{w, s2}, Equal.trans(Nt.Res, e, g, Nt.Res.ret{w, s2}, Equal.sym(Nt.Res, g, e, m), eg)) : Tail(Nt.Res.then(_, f), q, x, us, t, fs)
      h

def call.tail(m: Maybe<&2, Nt.Ins>, +k: Nat, +q: Nat, +ws: Ws(), +s: Nt.State, +w: Nt.Wd, +s2: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, +x: Nt.Wd, +us: Ws(), +t: Nt.State, +fs: List<&2, Nt.Fun>, eg: {Nt.Res.code(m, c => Nt.Ins.run(Nat.add(k, q), c, ws, s, fs)) == Nt.Res.ret{w, s2} : Nt.Res},
  h: Tail(f(w)(s2), q, x, us, t, fs)) -> Tail(Nt.Res.code(m, c => Nt.Res.then(Nt.Ins.run(q, c, ws, s, fs), f)), q, x, us, t, fs):
  match m:
    case Some{+c}:
      then.tail(Nt.Ins.run(q, c, ws, s, fs), Nt.Ins.run(Nat.add(k, q), c, ws, s, fs), w, s2, f, q, x, us, t, fs, eg, Hp.more(q, k, c, ws, s, fs), h)
    case None{}:
      K.ft(Tail(Nt.Res.wrong{}, q, x, us, t, fs), Equal.cong(Nt.Res, Bool, r => Do.is_wrong(r), Nt.Res.wrong{}, Nt.Res.ret{w, s2}, eg))

# FACT: with q steps the code comes to the same goto as with k + q, or it has too few steps
def tail(c: Nt.Ins, +k: Nat, +q: Nat, +ls: Ws(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res, d: Do.Does(c, Nat.add(k, q), ls, s, fs, r), +x: Nt.Wd, +us: Ws(), +t: Nt.State, h: Ends(c, Nat.add(k, q), ls, s, fs, r, d, x, us, t)) -> Tail(Nt.Ins.run(1n+q, c, ls, s, fs), q, x, us, t, fs):
  match c d h:
    case Nt.Ins.let{+e, +c1} Tuple{+w, Tuple{+g, d1}} h:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(s, e, ls), Some{w}, g) : Tail(Nt.Res.word(_, w0 => Nt.Ins.run(1n+q, c1, Nt.Wds.snoc(ls, w0), s, fs)), q, x, us, t, fs)
      tail(c1, k, q, Nt.Wds.snoc(ls, w), s, fs, r, d1, x, us, t, h)
    case Nt.Ins.if{+o, +a, +b, +c1, +c2} Inl{Tuple{+g, d1}} h:
      %Equal.sym(Maybe<&2, Bool>, Nt.State.test(s, o, a, b, ls), Some{True{}}, g) : Tail(Nt.Res.if(_, u => Nt.Ins.run(1n+q, c1, ls, s, fs), u => Nt.Ins.run(1n+q, c2, ls, s, fs)), q, x, us, t, fs)
      tail(c1, k, q, ls, s, fs, r, d1, x, us, t, h)
    case Nt.Ins.if{+o, +a, +b, +c1, +c2} Inr{Tuple{+g, d1}} h:
      %Equal.sym(Maybe<&2, Bool>, Nt.State.test(s, o, a, b, ls), Some{False{}}, g) : Tail(Nt.Res.if(_, u => Nt.Ins.run(1n+q, c1, ls, s, fs), u => Nt.Ins.run(1n+q, c2, ls, s, fs)), q, x, us, t, fs)
      tail(c2, k, q, ls, s, fs, r, d1, x, us, t, h)
    case Nt.Ins.cell{+u, +es, +c1} Tuple{+ws, Tuple{+w, Tuple{+s2, Tuple{+g1, Tuple{+g2, d1}}}}} h:
      %Equal.sym(Maybe<&2, Ws()>, Nt.State.exps(s, es, ls), Some{ws}, g1) : Tail(Nt.Res.words(_, vs => Nt.Res.made(Nt.State.cell(s, u, vs), w0 => s0 => Nt.Ins.run(1n+q, c1, Nt.Wds.snoc(ls, w0), s0, fs))), q, x, us, t, fs)
      %Equal.sym(Nt.Made, Nt.State.cell(s, u, ws), Nt.Made{w, s2}, g2) : Tail(Nt.Res.made(_, w0 => s0 => Nt.Ins.run(1n+q, c1, Nt.Wds.snoc(ls, w0), s0, fs)), q, x, us, t, fs)
      tail(c1, k, q, Nt.Wds.snoc(ls, w), s2, fs, r, d1, x, us, t, h)
    case Nt.Ins.call{+u, +es, +c1} Tuple{+ws, Tuple{+w, Tuple{+s2, Tuple{+g1, Tuple{+g2, d1}}}}} h:
      %Equal.sym(Maybe<&2, Ws()>, Nt.State.exps(s, es, ls), Some{ws}, g1) :
        Tail(Nt.Res.words(_, +vs => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Nv.Wds.length(vs)), b => Nt.Res.then(Nt.Ins.run(q, b, vs, s, fs), w0 => s0 => Nt.Ins.run(1n+q, c1, Nt.Wds.snoc(ls, w0), s0, fs)))), q, x, us, t, fs)
      call.tail(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), k, q, ws, s, w, s2, w0 => s0 => Nt.Ins.run(1n+q, c1, Nt.Wds.snoc(ls, w0), s0, fs), x, us, t, fs, g2, tail(c1, k, q, Nt.Wds.snoc(ls, w), s2, fs, r, d1, x, us, t, h))
    case Nt.Ins.store{+a, +i, +e, +c1} Tuple{+b, Tuple{+w, Tuple{+s2, Tuple{+g1, Tuple{+g2, Tuple{+g3, d1}}}}}} h:
      %Equal.sym(Maybe<&2, Nat>, Nt.Wd.plus(Nt.State.exp(s, a, ls), i), Some{b}, g1) : Tail(Nt.Res.adr(_, b0 => Nt.Res.word(Nt.State.exp(s, e, ls), w0 => Nt.Res.state(Nt.State.store(s, b0, w0), s0 => Nt.Ins.run(1n+q, c1, ls, s0, fs)))), q, x, us, t, fs)
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(s, e, ls), Some{w}, g2) : Tail(Nt.Res.word(_, w0 => Nt.Res.state(Nt.State.store(s, b, w0), s0 => Nt.Ins.run(1n+q, c1, ls, s0, fs))), q, x, us, t, fs)
      %Equal.sym(Maybe<&2, Nt.State>, Nt.State.store(s, b, w), Some{s2}, g3) : Tail(Nt.Res.state(_, s0 => Nt.Ins.run(1n+q, c1, ls, s0, fs)), q, x, us, t, fs)
      tail(c1, k, q, ls, s2, fs, r, d1, x, us, t, h)
    case Nt.Ins.set{+i, +e, +c1} Tuple{+w, Tuple{+g, d1}} h:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(s, e, ls), Some{w}, g) : Tail(Nt.Res.word(_, w0 => Nt.Ins.run(1n+q, c1, ls, Nt.State.set(s, i, w0), fs)), q, x, us, t, fs)
      tail(c1, k, q, ls, Nt.State.set(s, i, w), fs, r, d1, x, us, t, h)
    case Nt.Ins.goto{+i, +es} Tuple{+ws, Tuple{+w, Tuple{+g1, Tuple{+g2, _}}}} Tuple{+ex, Tuple{+eu, +et}}:
      %Equal.sym(Maybe<&2, Ws()>, Nt.State.exps(s, es, ls), Some{ws}, g1) : Tail(Nt.Res.words(_, +vs => Nt.Res.word(Nt.State.exp(s, i, ls), w0 => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(w0)), Nv.Wds.length(vs), b => Nt.Ins.run(q, b, vs, s, fs)))), q, x, us, t, fs)
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(s, i, ls), Some{w}, g2) : Tail(Nt.Res.word(_, w0 => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(w0)), Nv.Wds.length(ws), b => Nt.Ins.run(q, b, ws, s, fs))), q, x, us, t, fs)
      %ex : Tail(Gc.Wd.run(q, w, ws, s, fs), q, _, us, t, fs)
      %eu : Tail(Gc.Wd.run(q, w, ws, s, fs), q, w, _, t, fs)
      %et : Tail(Gc.Wd.run(q, w, ws, s, fs), q, w, ws, _, fs)
      Inr{{==}}
    case Nt.Ins.jump{+f, +es} _ h:
      match h:
    case Nt.Ins.ret{+e} _ h:
      match h:
    case Nt.Ins.trap{} _ h:
      match h:
    case Nt.Ins.fix{+o, +a, +b, +e, +u, +es, +c1} _ h:
      match h:
    case Nt.Ins.put{+a, +e, +i, +c1} _ h:
      match h:
    case Nt.Ins.grow{+e, +c1} _ h:
      match h:
    case Nt.Ins.flat_get{+e, +c1} _ h:
      match h:
    case Nt.Ins.flat_set{+a, +e, +c1} _ h:
      match h:
    case Nt.Ins.flat_grow{+e, +c1} _ h:
      match h:

# FACT: the same for a function
def fun.tail(d: Nt.Fun, +k: Nat, +q: Nat, +ws: Ws(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res, +find: {Nt.Fun.find(fs, Do.Fun.name(d)) == Some{d} : Maybe<&2, Nt.Fun>}, +len: {Nat.is_eq(Do.Fun.takes(d), Nv.Wds.length(ws)) == True{} : Bool}, h: Do.Does(Do.Fun.body(d), Nat.add(k, q), ws, s, fs, r),
  +x: Nt.Wd, +us: Ws(), +t: Nt.State, g: Ends(Do.Fun.body(d), Nat.add(k, q), ws, s, fs, r, h, x, us, t)) -> Tail(Gc.Fn.run(1n+q, Do.Fun.name(d), ws, s, fs), q, x, us, t, fs):
  match d:
    case Nt.Fun{+f, +n, +c}:
      %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f), Some{Nt.Fun{f, n, c}}, find) : Tail(Nt.Res.code(Nt.Fun.code(_, Nv.Wds.length(ws)), c0 => Nt.Ins.run(1n+q, c0, ws, s, fs)), q, x, us, t, fs)
      %Equal.sym(Bool, Nat.is_eq(n, Nv.Wds.length(ws)), True{}, len) : Tail(Nt.Res.code(Nt.Fun.code.if(_, c), c0 => Nt.Ins.run(1n+q, c0, ws, s, fs)), q, x, us, t, fs)
      tail(c, k, q, ws, s, fs, r, h, x, us, t, g)

# FACT: with no step it has too few
def zero(c: Nt.Ins, +q: Nat, +ls: Ws(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res, d: Do.Does(c, q, ls, s, fs, r), +x: Nt.Wd, +us: Ws(), +t: Nt.State, h: Ends(c, q, ls, s, fs, r, d, x, us, t)) -> {Nt.Ins.run(0n, c, ls, s, fs) == Nt.Res.more{} : Nt.Res}:
  match c d h:
    case Nt.Ins.let{+e, +c1} Tuple{+w, Tuple{+g, d1}} h:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(s, e, ls), Some{w}, g) : {Nt.Res.word(_, w0 => Nt.Ins.run(0n, c1, Nt.Wds.snoc(ls, w0), s, fs)) == Nt.Res.more{} : Nt.Res}
      zero(c1, q, Nt.Wds.snoc(ls, w), s, fs, r, d1, x, us, t, h)
    case Nt.Ins.if{+o, +a, +b, +c1, +c2} Inl{Tuple{+g, d1}} h:
      %Equal.sym(Maybe<&2, Bool>, Nt.State.test(s, o, a, b, ls), Some{True{}}, g) : {Nt.Res.if(_, u => Nt.Ins.run(0n, c1, ls, s, fs), u => Nt.Ins.run(0n, c2, ls, s, fs)) == Nt.Res.more{} : Nt.Res}
      zero(c1, q, ls, s, fs, r, d1, x, us, t, h)
    case Nt.Ins.if{+o, +a, +b, +c1, +c2} Inr{Tuple{+g, d1}} h:
      %Equal.sym(Maybe<&2, Bool>, Nt.State.test(s, o, a, b, ls), Some{False{}}, g) : {Nt.Res.if(_, u => Nt.Ins.run(0n, c1, ls, s, fs), u => Nt.Ins.run(0n, c2, ls, s, fs)) == Nt.Res.more{} : Nt.Res}
      zero(c2, q, ls, s, fs, r, d1, x, us, t, h)
    case Nt.Ins.cell{+u, +es, +c1} Tuple{+ws, Tuple{+w, Tuple{+s2, Tuple{+g1, Tuple{+g2, d1}}}}} h:
      %Equal.sym(Maybe<&2, Ws()>, Nt.State.exps(s, es, ls), Some{ws}, g1) : {Nt.Res.words(_, vs => Nt.Res.made(Nt.State.cell(s, u, vs), w0 => s0 => Nt.Ins.run(0n, c1, Nt.Wds.snoc(ls, w0), s0, fs))) == Nt.Res.more{} : Nt.Res}
      %Equal.sym(Nt.Made, Nt.State.cell(s, u, ws), Nt.Made{w, s2}, g2) : {Nt.Res.made(_, w0 => s0 => Nt.Ins.run(0n, c1, Nt.Wds.snoc(ls, w0), s0, fs)) == Nt.Res.more{} : Nt.Res}
      zero(c1, q, Nt.Wds.snoc(ls, w), s2, fs, r, d1, x, us, t, h)
    case Nt.Ins.call{+u, +es, +c1} _ _:
      {==}
    case Nt.Ins.store{+a, +i, +e, +c1} Tuple{+b, Tuple{+w, Tuple{+s2, Tuple{+g1, Tuple{+g2, Tuple{+g3, d1}}}}}} h:
      %Equal.sym(Maybe<&2, Nat>, Nt.Wd.plus(Nt.State.exp(s, a, ls), i), Some{b}, g1) : {Nt.Res.adr(_, b0 => Nt.Res.word(Nt.State.exp(s, e, ls), w0 => Nt.Res.state(Nt.State.store(s, b0, w0), s0 => Nt.Ins.run(0n, c1, ls, s0, fs)))) == Nt.Res.more{} : Nt.Res}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(s, e, ls), Some{w}, g2) : {Nt.Res.word(_, w0 => Nt.Res.state(Nt.State.store(s, b, w0), s0 => Nt.Ins.run(0n, c1, ls, s0, fs))) == Nt.Res.more{} : Nt.Res}
      %Equal.sym(Maybe<&2, Nt.State>, Nt.State.store(s, b, w), Some{s2}, g3) : {Nt.Res.state(_, s0 => Nt.Ins.run(0n, c1, ls, s0, fs)) == Nt.Res.more{} : Nt.Res}
      zero(c1, q, ls, s2, fs, r, d1, x, us, t, h)
    case Nt.Ins.set{+i, +e, +c1} Tuple{+w, Tuple{+g, d1}} h:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(s, e, ls), Some{w}, g) : {Nt.Res.word(_, w0 => Nt.Ins.run(0n, c1, ls, Nt.State.set(s, i, w0), fs)) == Nt.Res.more{} : Nt.Res}
      zero(c1, q, ls, Nt.State.set(s, i, w), fs, r, d1, x, us, t, h)
    case Nt.Ins.goto{+i, +es} _ _:
      {==}
    case Nt.Ins.jump{+f, +es} _ h:
      match h:
    case Nt.Ins.ret{+e} _ h:
      match h:
    case Nt.Ins.trap{} _ h:
      match h:
    case Nt.Ins.fix{+o, +a, +b, +e, +u, +es, +c1} _ h:
      match h:
    case Nt.Ins.put{+a, +e, +i, +c1} _ h:
      match h:
    case Nt.Ins.grow{+e, +c1} _ h:
      match h:
    case Nt.Ins.flat_get{+e, +c1} _ h:
      match h:
    case Nt.Ins.flat_set{+a, +e, +c1} _ h:
      match h:
    case Nt.Ins.flat_grow{+e, +c1} _ h:
      match h:

def fun.zero(d: Nt.Fun, +q: Nat, +ws: Ws(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res, +find: {Nt.Fun.find(fs, Do.Fun.name(d)) == Some{d} : Maybe<&2, Nt.Fun>}, +len: {Nat.is_eq(Do.Fun.takes(d), Nv.Wds.length(ws)) == True{} : Bool}, h: Do.Does(Do.Fun.body(d), q, ws, s, fs, r),
  +x: Nt.Wd, +us: Ws(), +t: Nt.State, g: Ends(Do.Fun.body(d), q, ws, s, fs, r, h, x, us, t)) -> {Gc.Fn.run(0n, Do.Fun.name(d), ws, s, fs) == Nt.Res.more{} : Nt.Res}:
  match d:
    case Nt.Fun{+f, +n, +c}:
      %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f), Some{Nt.Fun{f, n, c}}, find) : {Nt.Res.code(Nt.Fun.code(_, Nv.Wds.length(ws)), c0 => Nt.Ins.run(0n, c0, ws, s, fs)) == Nt.Res.more{} : Nt.Res}
      %Equal.sym(Bool, Nat.is_eq(n, Nv.Wds.length(ws)), True{}, len) : {Nt.Res.code(Nt.Fun.code.if(_, c), c0 => Nt.Ins.run(0n, c0, ws, s, fs)) == Nt.Res.more{} : Nt.Res}
      zero(c, q, ws, s, fs, r, h, x, us, t, g)

def fun.more(+n: Nat, +k: Nat, +ws: Ws(), +s: Nt.State, +fs: List<&2, Nt.Fun>, m: Maybe<&2, Nt.Ins>) -> Gc.Alt({Nt.Res.code(m, c => Nt.Ins.run(n, c, ws, s, fs)) == Nt.Res.more{} : Nt.Res}, {Nt.Res.code(m, c => Nt.Ins.run(Nat.add(k, n), c, ws, s, fs)) == Nt.Res.code(m, c => Nt.Ins.run(n, c, ws, s, fs)) : Nt.Res}):
  match m:
    case Some{+c}:
      Hp.more(n, k, c, ws, s, fs)
    case None{}:
      Inr{{==}}

# FACT: a function gives the same with more steps, or it had too few
def fn.more(+n: Nat, +k: Nat, +f: Nt.Fn, +ws: Ws(), +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Gc.Alt({Gc.Fn.run(n, f, ws, s, fs) == Nt.Res.more{} : Nt.Res}, {Gc.Fn.run(Nat.add(k, n), f, ws, s, fs) == Gc.Fn.run(n, f, ws, s, fs) : Nt.Res}):
  fun.more(n, k, ws, s, fs, Nt.Fun.code(Nt.Fun.find(fs, f), Nv.Wds.length(ws)))
