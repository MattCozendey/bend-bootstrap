# The words by which a hop goes
# =============================
#
# For ./lanes_hops_clear.bend, about the run of ../../../../Compiler/Native/proofs/tagged_hop.bend. LEMMA goes: when a function comes, the run has used a step; and when each way out of the code is a goto by the local k, with one word or more, then the
# word of the goto is this local. LEMMA collects: so it is for the two codes of the collector, which go back by the word of the function that asked.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/hop.bend as Own
import ../../../../Compiler/Native/proofs/checked_hop.bend as Hoc
import ../../../../Compiler/Native/proofs/tagged_hop.bend as Tg
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./lane_twice.bend as Tw

# the local k, which is the word x
type Out is Data:
  Out{k: Nat, x: Nt.Wd}

def Outs() -> Data:
  Maybe<&2, Out>

# What is shown of a result
# -------------------------

def Left.word(ws: P.Wds(), +x: Nt.Wd) -> Data:
  match ws:
    case Con{Nt.Wd.flat{Con{+y, _}, 0n}, Con{_, _}}:
      {y == x : Nt.Wd}
    case _:
      Empty

def Left.at(m: Outs(), +ws: P.Wds()) -> Data:
  match m:
    case None{}:
      Unit
    case Some{Out{_, +x}}:
      Left.word(ws, x)

# the function that comes, comes by a goto of the word of m
def Left(r: Nt.Res, +m: Outs()) -> Data:
  match r:
    case Nt.Res.ret{Nt.Wd.flat{+ws, 1n+_}, _}:
      Left.at(m, ws)
    case _:
      Unit

# a function that comes has fewer steps than n
def Low(r: Nt.Res, +n: Nat) -> Data:
  match r:
    case Nt.Res.ret{Nt.Wd.flat{_, 1n+(+p)}, _}:
      Gc.Le(1n+p, n)
    case _:
      Unit

def Fine(+m: Outs(), +n: Nat, +r: Nt.Res) -> Data:
  Gc.And(Low(r, n), Left(r, m))

# What is asked of the code
# -------------------------

def No(m: Outs()) -> Data:
  match m:
    case None{}:
      Unit
    case Some{_}:
      Empty

def Some.words(es: List<&2, Nt.Exp>) -> Data:
  match es:
    case Nil{}:
      Empty
    case Con{_, _}:
      Unit

def By.goto(m: Outs(), +i: Nt.Exp, +es: List<&2, Nt.Exp>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{Out{+k, _}}:
      Gc.And({i == Nt.Exp.loc{k} : Nt.Exp}, Some.words(es))

# each way out of c to a function is a goto by the local of m
def By(c: Nt.Ins, +m: Outs()) -> Data:
  match c:
    case Nt.Ins.let{_, d}:
      By(d, m)
    case Nt.Ins.if{_, _, _, a, b}:
      Gc.And(By(a, m), By(b, m))
    case Nt.Ins.cell{_, _, d}:
      By(d, m)
    case Nt.Ins.store{_, _, _, d}:
      By(d, m)
    case Nt.Ins.set{_, _, d}:
      By(d, m)
    case Nt.Ins.put{_, _, _, d}:
      By(d, m)
    case Nt.Ins.grow{_, d}:
      By(d, m)
    case Nt.Ins.flat_get{_, d}:
      By(d, m)
    case Nt.Ins.flat_set{_, _, d}:
      By(d, m)
    case Nt.Ins.flat_grow{_, d}:
      By(d, m)
    case Nt.Ins.call{_, _, d}:
      By(d, m)
    case Nt.Ins.fix{_, _, _, _, _, _, d}:
      By(d, m)
    case Nt.Ins.jump{_, _}:
      No(m)
    case Nt.Ins.goto{+i, +es}:
      By.goto(m, i, es)
    case Nt.Ins.ret{_}:
      Unit
    case Nt.Ins.trap{}:
      Unit

def At(m: Outs(), +ls: P.Wds()) -> Data:
  match m:
    case None{}:
      Unit
    case Some{Out{+k, +x}}:
      {Nt.Wds.get(ls, k) == Some{x} : Maybe<&2, Nt.Wd>}

def get.snoc(ls: P.Wds(), k: Nat, +w: Nt.Wd, +x: Nt.Wd, h: {Nt.Wds.get(ls, k) == Some{x} : Maybe<&2, Nt.Wd>}) -> {Nt.Wds.get(Nt.Wds.snoc(ls, w), k) == Some{x} : Maybe<&2, Nt.Wd>}:
  match ls k h:
    case Nil{} 0n e:
      K.none.some(Nt.Wd, {Some{w} == Some{x} : Maybe<&2, Nt.Wd>}, x, e)
    case Nil{} 1n+_ e:
      e
    case Con{_, _} 0n e:
      e
    case Con{_, rest} 1n+p e:
      get.snoc(rest, p, w, x, e)

def at.snoc(m: Outs(), +ls: P.Wds(), +w: Nt.Wd, h: At(m, ls)) -> At(m, Nt.Wds.snoc(ls, w)):
  match m h:
    case None{} _:
      Unit{}
    case Some{Out{+k, +x}} e:
      get.snoc(ls, k, w, x, e)

# The steps of a run
# ------------------

def on.word(+m: Outs(), +n: Nat, w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, next: @+x: Nt.Wd -> Fine(m, n, f(x))) -> Fine(m, n, Nt.Res.word(w, f)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      (Unit{}, Unit{})

def on.words(+m: Outs(), +n: Nat, w: Maybe<&2, P.Wds()>, -f: P.Wds() -> Nt.Res, next: @+x: P.Wds() -> Fine(m, n, f(x))) -> Fine(m, n, Nt.Res.words(w, f)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      (Unit{}, Unit{})

def on.state(+m: Outs(), +n: Nat, w: Maybe<&2, Nt.State>, -f: Nt.State -> Nt.Res, next: @+x: Nt.State -> Fine(m, n, f(x))) -> Fine(m, n, Nt.Res.state(w, f)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      (Unit{}, Unit{})

def on.place(+m: Outs(), +n: Nat, w: Maybe<&2, Nt.Place>, -f: Nt.Place -> Nt.Res, next: @+x: Nt.Place -> Fine(m, n, f(x))) -> Fine(m, n, Nt.Res.place(w, f)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      (Unit{}, Unit{})

def on.adr(+m: Outs(), +n: Nat, w: Maybe<&2, Nat>, -f: Nat -> Nt.Res, next: @+x: Nat -> Fine(m, n, f(x))) -> Fine(m, n, Nt.Res.adr(w, f)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      (Unit{}, Unit{})

def on.code(+m: Outs(), +n: Nat, w: Maybe<&2, Nt.Ins>, -f: Nt.Ins -> Nt.Res, next: @+x: Nt.Ins -> Fine(m, n, f(x))) -> Fine(m, n, Nt.Res.code(w, f)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      (Unit{}, Unit{})

def on.made(+m: Outs(), +n: Nat, r: Nt.Made, -f: Nt.Wd -> Nt.State -> Nt.Res, next: @+w: Nt.Wd -> @+s: Nt.State -> Fine(m, n, f(w)(s))) -> Fine(m, n, Nt.Res.made(r, f)):
  match r:
    case Nt.Made{+w, +s}:
      next(w)(s)
    case Nt.Made.wrong{}:
      (Unit{}, Unit{})

def on.then(+m: Outs(), +n: Nat, r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, next: @+w: Nt.Wd -> @+s: Nt.State -> Fine(m, n, f(w)(s))) -> Fine(m, n, Nt.Res.then(r, f)):
  match r:
    case Nt.Res.ret{+w, +s}:
      next(w)(s)
    case Nt.Res.trap{}:
      (Unit{}, Unit{})
    case Nt.Res.wrong{}:
      (Unit{}, Unit{})
    case Nt.Res.more{}:
      (Unit{}, Unit{})

def on.need.if(+m: Outs(), +n: Nat, b: Maybe<&2, Bool>, +w: Nt.Wd, +s: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, next: Fine(m, n, f(w)(s))) -> Fine(m, n, Own.need.if(b, w, s, f)):
  match b:
    case Some{True{}}:
      (Unit{}, Unit{})
    case Some{False{}}:
      next
    case None{}:
      (Unit{}, Unit{})

def on.need(+m: Outs(), +n: Nat, r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, next: @+w: Nt.Wd -> @+s: Nt.State -> Fine(m, n, f(w)(s))) -> Fine(m, n, Own.need(r, f)):
  match r:
    case Nt.Res.ret{+w, +s}:
      on.need.if(m, n, Nt.Test.run(Nt.Test.none{}, w, w), w, s, f, next(w)(s))
    case Nt.Res.trap{}:
      (Unit{}, Unit{})
    case Nt.Res.wrong{}:
      (Unit{}, Unit{})
    case Nt.Res.more{}:
      (Unit{}, Unit{})

def on.if(+m: Outs(), +n: Nat, b: Maybe<&2, Bool>, -f: Unit -> Nt.Res, -g: Unit -> Nt.Res, yes: Fine(m, n, f(Unit{})), no: Fine(m, n, g(Unit{}))) -> Fine(m, n, Nt.Res.if(b, f, g)):
  match b:
    case Some{True{}}:
      yes
    case Some{False{}}:
      no
    case None{}:
      (Unit{}, Unit{})

def on.fix(+m: Outs(), +n: Nat, b: Maybe<&2, Bool>, w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -g: Unit -> Nt.Res, yes: @+x: Nt.Wd -> Fine(m, n, f(x)), no: Fine(m, n, g(Unit{}))) -> Fine(m, n, Nt.Res.fix(b, w, f, g)):
  match b:
    case Some{True{}}:
      on.word(m, n, w, f, yes)
    case Some{False{}}:
      no
    case None{}:
      (Unit{}, Unit{})

def on.num(+m: Outs(), +n: Nat, w: Maybe<&2, Nt.Wd>, -f: Nat -> Nt.Res, next: @+x: Nat -> Fine(m, n, f(x))) -> Fine(m, n, Nt.Res.num(w, f)):
  match w:
    case Some{Nt.Wd.num{+x}}:
      next(x)
    case Some{Nt.Wd.ptr{_, _, _, _}}:
      (Unit{}, Unit{})
    case Some{Nt.Wd.ctor{_}}:
      (Unit{}, Unit{})
    case Some{Nt.Wd.odd{_}}:
      (Unit{}, Unit{})
    case Some{Nt.Wd.lab{_}}:
      (Unit{}, Unit{})
    case Some{Nt.Wd.rfl{}}:
      (Unit{}, Unit{})
    case Some{Nt.Wd.opq{}}:
      (Unit{}, Unit{})
    case Some{Nt.Wd.nil{}}:
      (Unit{}, Unit{})
    case Some{Nt.Wd.nat{_}}:
      (Unit{}, Unit{})
    case Some{Nt.Wd.u32{_}}:
      (Unit{}, Unit{})
    case Some{Nt.Wd.fun{_}}:
      (Unit{}, Unit{})
    case Some{Nt.Wd.exp{_}}:
      (Unit{}, Unit{})
    case Some{Nt.Wd.none{}}:
      (Unit{}, Unit{})
    case Some{Nt.Wd.hdr{_, _}}:
      (Unit{}, Unit{})
    case Some{Nt.Wd.fwd{_}}:
      (Unit{}, Unit{})
    case Some{Nt.Wd.adr{_}}:
      (Unit{}, Unit{})
    case Some{Nt.Wd.arr{_, _, _, _}}:
      (Unit{}, Unit{})
    case Some{Nt.Wd.flat{_, _}}:
      (Unit{}, Unit{})
    case Some{Nt.Wd.slot{_, _}}:
      (Unit{}, Unit{})
    case Some{Nt.Wd.raw{_}}:
      (Unit{}, Unit{})
    case Some{Nt.Wd.word{_, _}}:
      (Unit{}, Unit{})
    case None{}:
      (Unit{}, Unit{})

def on.byte.n(+m: Outs(), +n: Nat, l: Nat, +b: Word(l), -f: Word(8n) -> Nt.Res, next: @+x: Word(8n) -> Fine(m, n, f(x))) -> Fine(m, n, Nt.Res.byte(Some{Nt.Wd.word{l, b}}, f)):
  match l b:
    case 0n _:
      (Unit{}, Unit{})
    case 1n _:
      (Unit{}, Unit{})
    case 2n _:
      (Unit{}, Unit{})
    case 3n _:
      (Unit{}, Unit{})
    case 4n _:
      (Unit{}, Unit{})
    case 5n _:
      (Unit{}, Unit{})
    case 6n _:
      (Unit{}, Unit{})
    case 7n _:
      (Unit{}, Unit{})
    case 8n +b0:
      next(b0)
    case 9n+_ _:
      (Unit{}, Unit{})

def on.byte(+m: Outs(), +n: Nat, w: Maybe<&2, Nt.Wd>, -f: Word(8n) -> Nt.Res, next: @+x: Word(8n) -> Fine(m, n, f(x))) -> Fine(m, n, Nt.Res.byte(w, f)):
  match w:
    case Some{Nt.Wd.word{+l, +b}}:
      on.byte.n(m, n, l, b, f, next)
    case Some{Nt.Wd.ptr{_, _, _, _}}:
      (Unit{}, Unit{})
    case Some{Nt.Wd.ctor{_}}:
      (Unit{}, Unit{})
    case Some{Nt.Wd.odd{_}}:
      (Unit{}, Unit{})
    case Some{Nt.Wd.lab{_}}:
      (Unit{}, Unit{})
    case Some{Nt.Wd.rfl{}}:
      (Unit{}, Unit{})
    case Some{Nt.Wd.opq{}}:
      (Unit{}, Unit{})
    case Some{Nt.Wd.nil{}}:
      (Unit{}, Unit{})
    case Some{Nt.Wd.nat{_}}:
      (Unit{}, Unit{})
    case Some{Nt.Wd.u32{_}}:
      (Unit{}, Unit{})
    case Some{Nt.Wd.fun{_}}:
      (Unit{}, Unit{})
    case Some{Nt.Wd.exp{_}}:
      (Unit{}, Unit{})
    case Some{Nt.Wd.none{}}:
      (Unit{}, Unit{})
    case Some{Nt.Wd.hdr{_, _}}:
      (Unit{}, Unit{})
    case Some{Nt.Wd.fwd{_}}:
      (Unit{}, Unit{})
    case Some{Nt.Wd.adr{_}}:
      (Unit{}, Unit{})
    case Some{Nt.Wd.arr{_, _, _, _}}:
      (Unit{}, Unit{})
    case Some{Nt.Wd.flat{_, _}}:
      (Unit{}, Unit{})
    case Some{Nt.Wd.slot{_, _}}:
      (Unit{}, Unit{})
    case Some{Nt.Wd.raw{_}}:
      (Unit{}, Unit{})
    case Some{Nt.Wd.num{_}}:
      (Unit{}, Unit{})
    case None{}:
      (Unit{}, Unit{})

# The ends of a run
# -----------------

def no.tail(m: Outs(), +ws: P.Wds(), h: No(m)) -> Left.at(m, ws):
  match m h:
    case None{} _:
      Unit{}
    case Some{_} x:
      match x:

def jump.code(+m: Outs(), c: Maybe<&2, Nt.Ins>, +p: Nat, +f: Nt.Fn, +ws: P.Wds(), +s: Nt.State, by: No(m)) -> Fine(m, 1n+p, Nt.Res.code(c, _ => Own.tail(p, f, ws, s))):
  match c:
    case Some{_}:
      (K.le.refl(1n+p), no.tail(m, Con{Nt.Wd.fun{f}, ws}, by))
    case None{}:
      (Unit{}, Unit{})

# the word and the words of a goto
def loc(+nr: Ck.Rule, s: Nt.State, +ls: P.Wds(), +k: Nat) -> {Ck.State.exp(nr, s, Nt.Exp.loc{k}, ls) == Nt.Wds.get(ls, k) : Maybe<&2, Nt.Wd>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      {==}

def Full(ws: P.Wds()) -> Data:
  match ws:
    case Nil{}:
      Empty
    case Con{_, _}:
      Unit

def cons.full(a: Maybe<&2, Nt.Wd>, b: Maybe<&2, P.Wds()>, +ws: P.Wds(), e: {Nt.Wds.cons(a, b) == Some{ws} : Maybe<&2, P.Wds()>}) -> Full(ws):
  match a b:
    case Some{+x} Some{+y}:
      %K.some.inj(P.Wds(), Con{x, y}, ws, e) : Full(_)
      Unit{}
    case Some{_} None{}:
      K.none.some(P.Wds(), Full(ws), ws, e)
    case None{} _:
      K.none.some(P.Wds(), Full(ws), ws, e)

def full(+nr: Ck.Rule, s: Nt.State, es: List<&2, Nt.Exp>, +ls: P.Wds(), +ws: P.Wds(), h: Some.words(es), e: {Ck.State.exps(nr, s, es, ls) == Some{ws} : Maybe<&2, P.Wds()>}) -> Full(ws):
  match s es h:
    case Nt.State{_, _, _, _, _} Nil{} x:
      match x:
    case Nt.State{+mm, +gs, +pg, _, _} Con{+a, +rest} _:
      cons.full(Ck.Exp.run(nr, a, ls, mm, gs, pg), Ck.Exp.runs(nr, rest, ls, mm, gs, pg), ws, e)

def word.of(ws: P.Wds(), +x: Nt.Wd, +y: Nt.Wd, +f: Nt.Fn, +e: {x == y : Nt.Wd}, h: Full(ws)) -> Left.word(Con{Nt.Wd.flat{Con{x, Con{Nt.Wd.fun{f}, Nil{}}}, 0n}, ws}, y):
  match ws h:
    case Nil{} z:
      match z:
    case Con{_, _} _:
      e

def goto.left(m: Outs(), +nr: Ck.Rule, +i: Nt.Exp, +es: List<&2, Nt.Exp>, +ls: P.Wds(), +s: Nt.State, by: By.goto(m, i, es), at: At(m, ls), +ws: P.Wds(), +x: Nt.Wd, +f: Nt.Fn, +e1: {Ck.State.exps(nr, s, es, ls) == Some{ws} : Maybe<&2, P.Wds()>}, +e2: {Ck.State.exp(nr, s, i, ls) == Some{x} : Maybe<&2, Nt.Wd>}) -> Left.at(m, Con{Nt.Wd.flat{Con{x, Con{Nt.Wd.fun{f}, Nil{}}}, 0n}, ws}):
  match m by at:
    case None{} _ _:
      Unit{}
    case Some{Out{+k, +y}} Tuple{+ei, +so} +a:
      word.of(ws, x, y, f, K.some.inj(Nt.Wd, x, y, K.trans3(Maybe<&2, Nt.Wd>, Some{x}, Ck.State.exp(nr, s, i, ls), Ck.State.exp(nr, s, Nt.Exp.loc{k}, ls), Some{y},
        Equal.sym(Maybe<&2, Nt.Wd>, Ck.State.exp(nr, s, i, ls), Some{x}, e2), Equal.cong(Nt.Exp, Maybe<&2, Nt.Wd>, z => Ck.State.exp(nr, s, z, ls), i, Nt.Exp.loc{k}, ei),
        Equal.trans(Maybe<&2, Nt.Wd>, Ck.State.exp(nr, s, Nt.Exp.loc{k}, ls), Nt.Wds.get(ls, k), Some{y}, loc(nr, s, ls, k), a))), full(nr, s, es, ls, ws, so, e1))

def goto.if(ok: Bool, +m: Outs(), +c: Nt.Ins, +p: Nat, +x: Nt.Wd, +f: Nt.Fn, +ws: P.Wds(), +s: Nt.State, h: Left.at(m, Con{Nt.Wd.flat{Con{x, Con{Nt.Wd.fun{f}, Nil{}}}, 0n}, ws})) -> Fine(m, 1n+p, Nt.Res.goto.if(ok, c, _ => Tg.gone(p, x, f, ws, s))):
  match ok:
    case True{}:
      (K.le.refl(1n+p), h)
    case False{}:
      (Unit{}, Unit{})

def goto.fun(d: Maybe<&2, Nt.Fun>, +m: Outs(), +n: Nat, +p: Nat, +x: Nt.Wd, +f: Nt.Fn, +ws: P.Wds(), +s: Nt.State, h: Left.at(m, Con{Nt.Wd.flat{Con{x, Con{Nt.Wd.fun{f}, Nil{}}}, 0n}, ws})) -> Fine(m, 1n+p, Nt.Res.goto(d, n, _ => Tg.gone(p, x, f, ws, s))):
  match d:
    case Some{Nt.Fun{_, +k, +c}}:
      goto.if(Nat.is_eq(k, n), m, c, p, x, f, ws, s, h)
    case None{}:
      (Unit{}, Unit{})

def goto.word(+m: Outs(), +nr: Ck.Rule, +p: Nat, +i: Nt.Exp, +es: List<&2, Nt.Exp>, +ls: P.Wds(), +s: Nt.State, +fs: P.Fs(), by: By.goto(m, i, es), at: At(m, ls), +ws: P.Wds(), +e1: {Ck.State.exps(nr, s, es, ls) == Some{ws} : Maybe<&2, P.Wds()>}, w: Maybe<&2, Nt.Wd>, e2: {Ck.State.exp(nr, s, i, ls) == w : Maybe<&2, Nt.Wd>}) ->
  Fine(m, 1n+p, Nt.Res.word(w, +x => Nt.Res.goto(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), _ => Tg.gone(p, x, Own.Name(Nt.Wd.fn(x)), ws, s)))):
  match w e2:
    case Some{+x} +e2:
      goto.fun(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), m, List.length(&2, Nt.Wd, ws), p, x, Own.Name(Nt.Wd.fn(x)), ws, s, goto.left(m, nr, i, es, ls, s, by, at, ws, x, Own.Name(Nt.Wd.fn(x)), e1, e2))
    case None{} _:
      (Unit{}, Unit{})

def goto.words(+m: Outs(), +nr: Ck.Rule, +p: Nat, +i: Nt.Exp, +es: List<&2, Nt.Exp>, +ls: P.Wds(), +s: Nt.State, +fs: P.Fs(), by: By.goto(m, i, es), at: At(m, ls), w: Maybe<&2, P.Wds()>, e1: {Ck.State.exps(nr, s, es, ls) == w : Maybe<&2, P.Wds()>}) ->
  Fine(m, 1n+p, Nt.Res.words(w, +ws => Nt.Res.word(Ck.State.exp(nr, s, i, ls), +x => Nt.Res.goto(Ck.Plain.named(nr, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), _ => Tg.gone(p, x, Own.Name(Nt.Wd.fn(x)), ws, s))))):
  match w e1:
    case Some{+ws} +e1:
      goto.word(m, nr, p, i, es, ls, s, fs, by, at, ws, e1, Ck.State.exp(nr, s, i, ls), {==})
    case None{} _:
      (Unit{}, Unit{})

# LEMMA
def goes(+m: Outs(), +nr: Ck.Rule, n: Nat, c: Nt.Ins, +ls: P.Wds(), +s: Nt.State, +fs: P.Fs(), +by: By(c, m), +at: At(m, ls)) -> Fine(m, n, Tg.run(nr, n, c, ls, s, fs)):
  match n c by:
    case +n0 Nt.Ins.let{+e, +d} +by:
      on.word(m, n0, Ck.State.exp(nr, s, e, ls), w => Tg.run(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs), +w => goes(m, nr, n0, d, Nt.Wds.snoc(ls, w), s, fs, by, at.snoc(m, ls, w, at)))
    case +n0 Nt.Ins.if{+o, +x, +y, +a, +b} +by:
      on.if(m, n0, Ck.State.test(nr, s, o, x, y, ls), _ => Tg.run(nr, n0, a, ls, s, fs), _ => Tg.run(nr, n0, b, ls, s, fs), goes(m, nr, n0, a, ls, s, fs, K.p2.fst(By(a, m), By(b, m), by), at), goes(m, nr, n0, b, ls, s, fs, K.p2.snd(By(a, m), By(b, m), by), at))
    case +n0 Nt.Ins.cell{+t, +es, +d} +by:
      on.words(m, n0, Ck.State.exps(nr, s, es, ls), ws => Nt.Res.made(Ck.State.cell(nr, s, t, ws), w => s2 => Tg.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), +ws => on.made(m, n0, Ck.State.cell(nr, s, t, ws), w => s2 => Tg.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => goes(m, nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, by, at.snoc(m, ls, w, at))))
    case +n0 Nt.Ins.store{+a, +i, +e, +d} +by:
      on.adr(m, n0, Nt.Wd.plus(Ck.State.exp(nr, s, a, ls), i), b => Nt.Res.word(Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Ck.State.store(nr, s, b, w), s2 => Tg.run(nr, n0, d, ls, s2, fs))), +b => on.word(m, n0, Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Ck.State.store(nr, s, b, w), s2 => Tg.run(nr, n0, d, ls, s2, fs)), +w => on.state(m, n0, Ck.State.store(nr, s, b, w), s2 => Tg.run(nr, n0, d, ls, s2, fs), +s2 => goes(m, nr, n0, d, ls, s2, fs, by, at))))
    case +n0 Nt.Ins.set{+i, +e, +d} +by:
      on.word(m, n0, Ck.State.exp(nr, s, e, ls), w => Tg.run(nr, n0, d, ls, Nt.State.set(s, i, w), fs), +w => goes(m, nr, n0, d, ls, Nt.State.set(s, i, w), fs, by, at))
    case +n0 Nt.Ins.put{+a, +x, +e, +d} +by:
      on.place(m, n0, Nt.Wd.place(Ck.State.exp(nr, s, a, ls), Ck.State.exp(nr, s, x, ls)), q => Nt.Res.byte(Ck.State.exp(nr, s, e, ls), b => Nt.Res.state(Ck.State.put(nr, s, q, b), s2 => Tg.run(nr, n0, d, ls, s2, fs))), +q => on.byte(m, n0, Ck.State.exp(nr, s, e, ls), b => Nt.Res.state(Ck.State.put(nr, s, q, b), s2 => Tg.run(nr, n0, d, ls, s2, fs)), +b => on.state(m, n0, Ck.State.put(nr, s, q, b), s2 => Tg.run(nr, n0, d, ls, s2, fs), +s2 => goes(m, nr, n0, d, ls, s2, fs, by, at))))
    case +n0 Nt.Ins.grow{+e, +d} +by:
      on.num(m, n0, Ck.State.exp(nr, s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Tg.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), +k => on.made(m, n0, Nt.State.grow(s, k), w => s2 => Tg.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => goes(m, nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, by, at.snoc(m, ls, w, at))))
    case +n0 Nt.Ins.flat_grow{+e, +d} +by:
      on.num(m, n0, Ck.State.exp(nr, s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Tg.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), +k => on.made(m, n0, Nt.State.flat.grow(s, k), w => s2 => Tg.run(nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => goes(m, nr, n0, d, Nt.Wds.snoc(ls, w), s2, fs, by, at.snoc(m, ls, w, at))))
    case +n0 Nt.Ins.flat_get{+e, +d} +by:
      on.word(m, n0, Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(nr, s, e, ls)), w => Tg.run(nr, n0, d, Nt.Wds.snoc(ls, w), s, fs), +w => goes(m, nr, n0, d, Nt.Wds.snoc(ls, w), s, fs, by, at.snoc(m, ls, w, at)))
    case +n0 Nt.Ins.flat_set{+a, +e, +d} +by:
      on.word(m, n0, Ck.State.exp(nr, s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Tg.run(nr, n0, d, ls, s2, fs)), +w => on.state(m, n0, Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(nr, s, a, ls), w), s), s2 => Tg.run(nr, n0, d, ls, s2, fs), +s2 => goes(m, nr, n0, d, ls, s2, fs, by, at)))
    case 0n Nt.Ins.call{+f, +es, +d} +by:
      (Unit{}, Unit{})
    case 1n+(+p) Nt.Ins.call{+f, +es, +d} +by:
      on.words(m, 1n+p, Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Nt.Res.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Tg.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => on.code(m, 1n+p, Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), +b => Nt.Res.then(Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Tg.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), +b => on.then(m, 1n+p, Ck.Call.run(nr, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)), w => s2 => Tg.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => goes(m, nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, by, at.snoc(m, ls, w, at)))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d} +by:
      on.fix(m, 0n, Ck.State.test(nr, s, o, x, y, ls), Ck.State.exp(nr, s, a, ls), w => Tg.run(nr, 0n, d, Nt.Wds.snoc(ls, w), s, fs), _ => Nt.Res.more{}, +w => goes(m, nr, 0n, d, Nt.Wds.snoc(ls, w), s, fs, by, at.snoc(m, ls, w, at)), (Unit{}, Unit{}))
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d} +by:
      on.fix(m, 1n+p, Ck.State.test(nr, s, o, x, y, ls), Ck.State.exp(nr, s, a, ls), w => Tg.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), _ => Nt.Res.words(Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Own.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Tg.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), +w => goes(m, nr, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, by, at.snoc(m, ls, w, at)), on.words(m, 1n+p, Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Own.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Tg.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => on.code(m, 1n+p, Nt.Fun.code(Ck.Plain.find(nr, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Own.need(Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Tg.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), +b => on.need(m, 1n+p, Ck.Ins.run(nr, p, b, ws, s, fs), w => s2 => Tg.run(nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => goes(m, nr, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, by, at.snoc(m, ls, w, at))))))
    case 0n Nt.Ins.jump{+f, +es} +by:
      (Unit{}, Unit{})
    case 1n+(+p) Nt.Ins.jump{+f, +es} +by:
      on.words(m, 1n+p, Ck.State.exps(nr, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), _ => Own.tail(p, f, ws, s)), +ws => jump.code(m, Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), p, f, ws, s, by))
    case 0n Nt.Ins.goto{+i, +es} +by:
      (Unit{}, Unit{})
    case 1n+(+p) Nt.Ins.goto{+i, +es} +by:
      goto.words(m, nr, p, i, es, ls, s, fs, by, at, Ck.State.exps(nr, s, es, ls), {==})
    case 0n Nt.Ins.ret{+e} +by:
      on.word(m, 0n, Ck.State.exp(nr, s, e, ls), w => Own.done(w, s), +w => (Unit{}, Unit{}))
    case 0n Nt.Ins.trap{} +by:
      (Unit{}, Unit{})
    case 1n+(+p) Nt.Ins.ret{+e} +by:
      on.word(m, 1n+p, Ck.State.exp(nr, s, e, ls), w => Own.done(w, s), +w => (Unit{}, Unit{}))
    case 1n+_ Nt.Ins.trap{} +by:
      (Unit{}, Unit{})

# The collector
# -------------

def saves(n: Nat, +a: Nt.Exp, +i: Nat, +c: Nt.Ins, +m: Outs(), h: By(c, m)) -> By(Rt.Ins.save(n, a, i, c), m):
  match n:
    case 0n:
      h
    case 1n+p:
      saves(p, a, 1n+i, c, m, h)

def behind(-B: Data, b: B) -> Gc.And(Unit, B):
  (Unit{}, b)

def Ins.of(d: Nt.Fun) -> Nt.Ins:
  match d:
    case Nt.Fun{_, _, e}:
      e

# the collector of n + 1 words goes back by the local behind them and the wish
def collector(+p: Nat, +x: Nt.Wd) -> By(Rl.Collect.code(1n+p), Some{Out{2n+p, x}}):
  +m = {Some{Out{2n+p, x}} : Outs()}
  +n = {1n+p : Nat}
  +q = Rt.L(6n+n)
  behind(By(Rt.Ins.save(n, Rt.L(4n+n), 0n, Nt.Ins.call{Rt.Rt.copy(), [Rt.L(2n+n), Rt.Plus(Rt.L(4n+n), Rt.N(n)), Rt.L(3n+n)], Nt.Ins.call{Rt.Rt.tidy(), [Rt.L(4n+n), Rt.Add(Rt.N(n), Rt.L(3n+n)), Rt.L(n), Rt.Reg(Nt.Reg.full())], Rt.If1(Nt.Test.none{}, q, Rt.Ret(Nt.Status.memory()), Nt.Ins.call{Rt.Rt.copy(), [Rt.Plus(q, Rt.N(n)), Rt.L(2n+n), Rt.L(3n+n)], Nt.Ins.goto{Rt.L(1n+n), Rt.Exp.loads(n, q, 0n)}})}}), m), saves(n, Rt.L(4n+n), 0n, Nt.Ins.call{Rt.Rt.copy(), [Rt.L(2n+n), Rt.Plus(Rt.L(4n+n), Rt.N(n)), Rt.L(3n+n)],
      Nt.Ins.call{Rt.Rt.tidy(), [Rt.L(4n+n), Rt.Add(Rt.N(n), Rt.L(3n+n)), Rt.L(n), Rt.Reg(Nt.Reg.full())], Rt.If1(Nt.Test.none{}, q, Rt.Ret(Nt.Status.memory()),
        Nt.Ins.call{Rt.Rt.copy(), [Rt.Plus(q, Rt.N(n)), Rt.L(2n+n), Rt.L(3n+n)], Nt.Ins.goto{Rt.L(1n+n), Rt.Exp.loads(n, q, 0n)}})}}, m, (Unit{}, ({==}, Unit{}))))

def collector.run(+p: Nat, +x: Nt.Wd) -> By(Ins.of(Rt.Fun.collect(1n+p)), Some{Out{2n+p, x}}):
  +m = {Some{Out{2n+p, x}} : Outs()}
  +n = {1n+p : Nat}
  behind(By(Rt.Ins.save(n, Rt.L(2n+n), 0n, Nt.Ins.call{Rt.Rt.tidy(), [Rt.L(2n+n), Rt.N(n), Rt.L(n), Rt.Reg(Nt.Reg.full())], Rt.If1(Nt.Test.none{}, Rt.L(3n+n), Rt.Ret(Nt.Status.memory()), Nt.Ins.goto{Rt.L(1n+n), Rt.Exp.loads(n, Rt.L(3n+n), 0n)})}), m), saves(n, Rt.L(2n+n), 0n, Nt.Ins.call{Rt.Rt.tidy(), [Rt.L(2n+n), Rt.N(n), Rt.L(n), Rt.Reg(Nt.Reg.full())], Rt.If1(Nt.Test.none{}, Rt.L(3n+n), Rt.Ret(Nt.Status.memory()),
      Nt.Ins.goto{Rt.L(1n+n), Rt.Exp.loads(n, Rt.L(3n+n), 0n)})}, m, (Unit{}, ({==}, Unit{}))))

def code.if(b: Bool, +x: Nt.Ins, +c: Nt.Ins, e: {Nt.Fun.code.if(b, x) == Some{c} : Maybe<&2, Nt.Ins>}) -> {x == c : Nt.Ins}:
  match b:
    case True{}:
      K.some.inj(Nt.Ins, x, c, e)
    case False{}:
      K.none.some(Nt.Ins, {x == c : Nt.Ins}, c, e)

def code.eq(d: Nt.Fun, +n: Nat, +c: Nt.Ins, e: {Nt.Fun.code(Some{d}, n) == Some{c} : Maybe<&2, Nt.Ins>}) -> {Ins.of(d) == c : Nt.Ins}:
  match d:
    case Nt.Fun{_, +k, +x}:
      code.if(Nat.is_eq(k, n), x, c, e)

def get.behind(ws: P.Wds(), +w: Nt.Wd, +x: Nt.Wd) -> {Nt.Wds.get(List.append(&2, Nt.Wd, ws, [w, x]), 1n+List.length(&2, Nt.Wd, ws)) == Some{x} : Maybe<&2, Nt.Wd>}:
  match ws:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      get.behind(rest, w, x)

def Wish(+vs: P.Wds(), +g: Nt.Fn) -> Outs():
  Some{Out{2n+List.length(&2, Nt.Wd, vs), Nt.Wd.hdr{0n, g}}}

def code.of(+vs: P.Wds(), +d: Maybe<&2, Nt.Fun>, +n: Nat, +x: Nt.Wd, +c: Nt.Ins, +e: {Nt.Fun.code(d, n) == Some{c} : Maybe<&2, Nt.Ins>},
  h: Gc.Alt({Nt.Fun.code(d, n) == Some{Rl.Collect.code(1n+List.length(&2, Nt.Wd, vs))} : Maybe<&2, Nt.Ins>}, {d == Some{Rt.Fun.collect(1n+List.length(&2, Nt.Wd, vs))} : Maybe<&2, Nt.Fun>})) -> By(c, Some{Out{2n+List.length(&2, Nt.Wd, vs), x}}):
  match h:
    case Inl{+a}:
      %K.some.inj(Nt.Ins, Rl.Collect.code(1n+List.length(&2, Nt.Wd, vs)), c, Equal.trans(Maybe<&2, Nt.Ins>, Some{Rl.Collect.code(1n+List.length(&2, Nt.Wd, vs))}, Nt.Fun.code(d, n), Some{c}, Equal.sym(Maybe<&2, Nt.Ins>, Nt.Fun.code(d, n), Some{Rl.Collect.code(1n+List.length(&2, Nt.Wd, vs))}, a), e)) : By(_, Some{Out{2n+List.length(&2, Nt.Wd, vs), x}})
      collector(List.length(&2, Nt.Wd, vs), x)
    case Inr{+a}:
      %code.eq(Rt.Fun.collect(1n+List.length(&2, Nt.Wd, vs)), n, c, (%a : {Nt.Fun.code(_, n) == Some{c} : Maybe<&2, Nt.Ins>}; e)) : By(_, Some{Out{2n+List.length(&2, Nt.Wd, vs), x}})
      collector.run(List.length(&2, Nt.Wd, vs), x)

# LEMMA
def collects(+nr: Ck.Rule, +p: Nat, +s: Nt.State, +fs: P.Fs(), +f: Nt.Fn, +v: Nt.Wd, +vs: P.Wds(), +w: Nt.Wd, +us: P.Wds(), +g: Nt.Fn, +c: Nt.Ins, h: Tw.Asked(fs, f, Con{v, vs}, w, us, g), +e: {Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, us)) == Some{c} : Maybe<&2, Nt.Ins>}) -> Left(Tg.run(nr, p, c, us, s, fs), Wish(vs, g)):
  (_, (+eu, +cd)) = h
  +m = Wish(vs, g)
  K.p2.snd(Low(Tg.run(nr, p, c, us, s, fs), p), Left(Tg.run(nr, p, c, us, s, fs), m), goes(m, nr, p, c, us, s, fs, code.of(vs, Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, us), Nt.Wd.hdr{0n, g}, c, e, cd),
    (%Equal.sym(P.Wds(), us, List.append(&2, Nt.Wd, Con{v, vs}, [w, Nt.Wd.hdr{0n, g}]), eu) : At(m, _); get.behind(Con{v, vs}, w, Nt.Wd.hdr{0n, g}))))
