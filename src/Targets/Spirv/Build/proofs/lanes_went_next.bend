# What a lane did when its next call begins
# =========================================
#
# For the kinds of turns that end a call (Count.law of the kind joins, and all others that keep the entries of the task). The lane l went with its task from the call c to the call e, by n steps of Flow or by none (Goes.over). FACT next:
# this is Went, for any words that the turn and the save leave (Same of ./lanes_went_still.bend). The first lane has then all the turns of a call left; another lane changes nothing of that.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_then.bend as Th
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_went.bend as W
import ./lanes_went_steps.bend as St
import ./lanes_went_ends.bend as En
import ./lanes_went_still.bend as Sl

def Runs(+l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>) -> S.Task:
  S.Task{own, S.Hand.runs{l}, S.Point.call{c}, es}

def At(+xs: W.Tasks(), +t: S.Task, +ys: W.Tasks()) -> W.Tasks():
  St.Cat(xs, Con{t, ys})

def All(+xs: W.Tasks(), +t: S.Task, +ys: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>) -> S.All:
  S.All{At(xs, t, ys), ss, ck}

# FLOW FROM c TO e. By steps: then the call c was not the end of the turn, and the task is as W.Task.new says. Or c goes over into e
def Steps(+bl: S.Blocks(), +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +n: Nat) -> Data:
  Gc.And(W.Point.went(own, bl, S.Point.call{c}, S.Point.call{e}, n), Gc.Alt(Gc.And(Gc.Le(1n, n), Gc.And({W.Step.is_done(Ss.Call.step(bl, c)) == False{} : Bool}, W.Task.new(bl, Runs(l, own, e, es)))), Gc.And({n == 0n : Nat}, Th.Goes.over(c, e))))

# The same offers
# ---------------

def owns.top(own: Maybe<&2, S.Own>, +l: Nat, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +ys: W.Tasks()) -> {S.Tasks.owns(Con{Runs(l, own, c, es), ys}) == S.Tasks.owns(Con{Runs(l, own, e, es), ys}) : W.Nats()}:
  match own:
    case None{}:
      {==}
    case Some{S.Own{_, _, _}}:
      {==}

def owns(xs: W.Tasks(), +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +ys: W.Tasks()) -> {S.Tasks.owns(At(xs, Runs(l, own, c, es), ys)) == S.Tasks.owns(At(xs, Runs(l, own, e, es), ys)) : W.Nats()}:
  match xs:
    case Nil{}:
      owns.top(own, l, c, e, es, ys)
    case Con{S.Task{None{}, _, _, _}, +rest}:
      owns(rest, l, own, c, e, es, ys)
    case Con{S.Task{Some{S.Own{+id, _, _}}, _, _, _}, +rest}:
      Equal.cong(W.Nats(), W.Nats(), z => Con{id, z}, S.Tasks.owns(At(rest, Runs(l, own, c, es), ys)), S.Tasks.owns(At(rest, Runs(l, own, e, es), ys)), owns(rest, l, own, c, e, es, ys))

def wants(xs: W.Tasks(), +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +ys: W.Tasks()) -> {S.Tasks.wants(At(xs, Runs(l, own, c, es), ys)) == S.Tasks.wants(At(xs, Runs(l, own, e, es), ys)) : W.Nats()}:
  match xs:
    case Nil{}:
      {==}
    case Con{S.Task{_, _, +p, +fs}, +rest}:
      Equal.cong(W.Nats(), W.Nats(), z => List.append(&2, Nat, S.Point.ids(p), List.append(&2, Nat, S.Entries.ids(fs), z)), S.Tasks.wants(At(rest, Runs(l, own, c, es), ys)), S.Tasks.wants(At(rest, Runs(l, own, e, es), ys)), wants(rest, l, own, c, e, es, ys))

def Had.of(+ts: W.Nats(), +ss: List<&2, S.Said>, +ls: W.Nats()) -> W.Nats():
  List.append(&2, Nat, ts, List.append(&2, Nat, S.Said.ids(ss), ls))

def had(+xs: W.Tasks(), +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +ys: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +v: Mm.Buffers) ->
  {W.Had(All(xs, Runs(l, own, c, es), ys, ss, ck), W.Lost(All(xs, Runs(l, own, c, es), ys, ss, ck), v)) == W.Had(All(xs, Runs(l, own, e, es), ys, ss, ck), W.Lost(All(xs, Runs(l, own, e, es), ys, ss, ck), v)) : W.Nats()}:
  +oc = {S.Tasks.owns(At(xs, Runs(l, own, c, es), ys)) : W.Nats()}
  +wc = {S.Tasks.wants(At(xs, Runs(l, own, c, es), ys)) : W.Nats()}
  %owns(xs, l, own, c, e, es, ys) : {Had.of(oc, ss, W.Lost.of(wc, v)) == Had.of(_, ss, W.Lost.of(S.Tasks.wants(At(xs, Runs(l, own, e, es), ys)), v)) : W.Nats()}
  %wants(xs, l, own, c, e, es, ys) : {Had.of(oc, ss, W.Lost.of(wc, v)) == Had.of(oc, ss, W.Lost.of(_, v)) : W.Nats()}
  {==}

def grown(+xs: W.Tasks(), +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +ys: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +v: Mm.Buffers) ->
  St.Grown(W.Had(All(xs, Runs(l, own, c, es), ys, ss, ck), W.Lost(All(xs, Runs(l, own, c, es), ys, ss, ck), v)), W.Had(All(xs, Runs(l, own, e, es), ys, ss, ck), W.Lost(All(xs, Runs(l, own, e, es), ys, ss, ck), v))):
  +hs = {W.Had(All(xs, Runs(l, own, c, es), ys, ss, ck), W.Lost(All(xs, Runs(l, own, c, es), ys, ss, ck), v)) : W.Nats()}
  %had(xs, l, own, c, e, es, ys, ss, ck, v) : St.Grown(hs, _)
  Sl.grown.all(hs)

# A call that goes over
# ---------------------

def Passes(+c: Ss.Call, m: Th.Then) -> Data:
  match m:
    case Th.Then.pass{d}:
      Gc.Le(1n+W.Call.passes(d), W.Call.passes(c))
    case _:
      Unit

def give(+v: Fl.Val, fs: List<&2, Fl.Frame>) -> {W.Call.passes(Ss.Give.call(v, fs)) == 0n : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{Fl.Frame{_, _}, _}:
      {==}

def eval.one(v: Fl.Val) -> Gc.Le(1n, W.Eval.passes(v)):
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{_, _}:
      {==}

def eval.give(+v: Fl.Val, +w: Fl.Val, +fs: List<&2, Fl.Frame>) -> Passes(Ss.Call.eval{v, fs}, Th.Then.pass{Ss.Give.call(w, fs)}):
  %Equal.sym(Nat, W.Call.passes(Ss.Give.call(w, fs)), 0n, give(w, fs)) : Gc.Le(1n+_, W.Eval.passes(v))
  eval.one(v)

def pair(dead: Bool, +q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +c: Ss.Call, +fs: List<&2, Fl.Frame>) -> Passes(c, Th.Pair.then(dead, q, a, b, fs)):
  match dead:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def two(t: Maybe<&2, Fl.Two>, +v: Fl.Val, +fs: List<&2, Fl.Frame>) -> Passes(Ss.Call.eval{v, fs}, Th.Two.then(t, v, fs)):
  match t:
    case Some{Fl.Two{+q, +a, +b}}:
      pair(Cd.Quan.is_dead(q), q, a, b, Ss.Call.eval{v, fs}, fs)
    case None{}:
      eval.give(v, v, fs)

def not(v: Fl.Val, +fs: List<&2, Fl.Frame>) -> Passes(Ss.Call.eval{v, fs}, Th.Not.then(v, fs)):
  match v:
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.lab{+x1}:
      two(Fl.Val.two(Fl.Val.lab{x1}), Fl.Val.lab{x1}, fs)
    case Fl.Val.rfl{}:
      two(Fl.Val.two(Fl.Val.rfl{}), Fl.Val.rfl{}, fs)
    case Fl.Val.opq{}:
      two(Fl.Val.two(Fl.Val.opq{}), Fl.Val.opq{}, fs)
    case Fl.Val.tup{+x1, +x2, +x3}:
      two(Fl.Val.two(Fl.Val.tup{x1, x2, x3}), Fl.Val.tup{x1, x2, x3}, fs)
    case Fl.Val.ctor{+x1, +x2}:
      two(Fl.Val.two(Fl.Val.ctor{x1, x2}), Fl.Val.ctor{x1, x2}, fs)
    case Fl.Val.nat{+x1}:
      two(Fl.Val.two(Fl.Val.nat{x1}), Fl.Val.nat{x1}, fs)
    case Fl.Val.u32{+x1}:
      two(Fl.Val.two(Fl.Val.u32{x1}), Fl.Val.u32{x1}, fs)
    case Fl.Val.word{+x1, +x2}:
      two(Fl.Val.two(Fl.Val.word{x1, x2}), Fl.Val.word{x1, x2}, fs)
    case Fl.Val.odd{+x1}:
      two(Fl.Val.two(Fl.Val.odd{x1}), Fl.Val.odd{x1}, fs)
    case Fl.Val.fun{+x1, +x2}:
      two(Fl.Val.two(Fl.Val.fun{x1, x2}), Fl.Val.fun{x1, x2}, fs)
    case Fl.Val.nil{}:
      two(Fl.Val.two(Fl.Val.nil{}), Fl.Val.nil{}, fs)
    case Fl.Val.con{+x1, +x2}:
      two(Fl.Val.two(Fl.Val.con{x1, x2}), Fl.Val.con{x1, x2}, fs)

def eval(data: Bool, +v: Fl.Val, +fs: List<&2, Fl.Frame>) -> Passes(Ss.Call.eval{v, fs}, Th.Eval.then(data, v, fs)):
  match data:
    case True{}:
      eval.give(v, v, fs)
    case False{}:
      not(v, fs)

def list.two(q: Fl.Val, r: Fl.Val, +t: Bool, +f: Fl.Val, +fs: List<&2, Fl.Frame>) -> Passes(Ss.Call.apply{t, f, Fl.Val.con{q, r}, fs}, Th.List.then(t, f, Fl.Val.con{q, r}, fs)):
  match q r:
    case Fl.Val.lab{_} Fl.Val.con{_, _}:
      {==}
    case Fl.Val.lab{_} Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.lab{_} Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.lab{_} Fl.Val.opq{}:
      Unit{}
    case Fl.Val.lab{_} Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.lab{_} Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.lab{_} Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.lab{_} Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.lab{_} Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.lab{_} Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.lab{_} Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.lab{_} Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.lab{_} Fl.Val.nil{}:
      Unit{}
    case Fl.Val.rfl{} _:
      Unit{}
    case Fl.Val.opq{} _:
      Unit{}
    case Fl.Val.tup{_, _, _} _:
      Unit{}
    case Fl.Val.ctor{_, _} _:
      Unit{}
    case Fl.Val.nat{_} _:
      Unit{}
    case Fl.Val.u32{_} _:
      Unit{}
    case Fl.Val.word{_, _} _:
      Unit{}
    case Fl.Val.odd{_} _:
      Unit{}
    case Fl.Val.fun{_, _} _:
      Unit{}
    case Fl.Val.exp{_, _} _:
      Unit{}
    case Fl.Val.nil{} _:
      Unit{}
    case Fl.Val.con{_, _} _:
      Unit{}

def list(xs: Fl.Val, +t: Bool, +f: Fl.Val, +fs: List<&2, Fl.Frame>) -> Passes(Ss.Call.apply{t, f, xs, fs}, Th.List.then(t, f, xs, fs)):
  match xs:
    case Fl.Val.nil{}:
      %Equal.sym(Nat, W.Call.passes(Ss.Give.call(f, fs)), 0n, give(f, fs)) : Gc.Le(1n+_, 2n)
      {==}
    case Fl.Val.con{+q, +r}:
      list.two(q, r, t, f, fs)
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}

def app(f: Fl.Val, +d: Bool, +x: Fl.Val, +fs: List<&2, Fl.Frame>, +c: Ss.Call, +one: {W.Call.passes(c) == 1n : Nat}) -> Passes(c, Th.App.then(d, f, x, fs)):
  match f:
    case Fl.Val.fun{_, _}:
      %Equal.sym(Nat, W.Call.passes(c), 1n, one) : Gc.Le(1n, _)
      {==}
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{_, _}:
      Unit{}

def apply(dead: Bool, t: Bool, +f: Fl.Val, +x: Fl.Val, +fs: List<&2, Fl.Frame>, +c: Ss.Call, +one: {W.Call.passes(c) == 1n : Nat}) -> Passes(c, Th.Apply.then(dead, t, f, x, fs)):
  match dead t:
    case True{} _:
      app(f, True{}, x, fs, c, one)
    case False{} False{}:
      app(f, False{}, x, fs, c, one)
    case False{} True{}:
      Unit{}

def then(c: Ss.Call) -> Passes(c, Th.Call.then(c)):
  match c:
    case Ss.Call.done{_}:
      Unit{}
    case Ss.Call.block{_, _, _, _}:
      Unit{}
    case Ss.Call.eval{+v, +fs}:
      eval(Fl.Val.is_data(v), v, fs)
    case Ss.Call.apply{+t, +f, +xs, +fs}:
      list(xs, t, f, fs)
    case Ss.Call.call{+t, +q, +f, +x, +fs}:
      apply(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, f, x, fs, Ss.Call.call{t, q, f, x, fs}, {==})

# LEMMA: then Passes falls
def over(+c: Ss.Call, +d: Ss.Call, h: Th.Goes.over(c, d)) -> Gc.Le(1n+W.Call.passes(d), W.Call.passes(c)):
  match h:
    case Inl{e}:
      (%e : Passes(c, _); then(c))
    case Inr{Tuple{+k, Tuple{+vs, Tuple{+fs, Tuple{ec, Tuple{ed, _}}}}}}:
      %Equal.sym(Ss.Call, c, Ss.Call.eval{Fl.Val.ctor{k, vs}, fs}, ec) : Gc.Le(1n+W.Call.passes(d), W.Call.passes(_))
      %Equal.sym(Ss.Call, d, Ss.Call.eval{Th.Pair.val(k, vs), fs}, ed) : Gc.Le(1n+W.Call.passes(_), 2n)
      {==}

# the task went from c to e
def task(+bl: S.Blocks(), +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +n: Nat, +hs: W.Nats(), +hs1: W.Nats(), +g: St.Grown(hs, hs1), h: Steps(bl, l, own, c, e, es, n)) -> W.Task.went(bl, hs, hs1, Runs(l, own, c, es), Runs(l, own, e, es), n):
  match h:
    case Tuple{p, Inl{Tuple{a, Tuple{_, t}}}}:
      ({==}, (p, Inl{(a, t)}))
    case Tuple{p, Inr{Tuple{z, o}}}:
      ({==}, (p, Inr{(z, Inl{(K.le.trans(W.Call.passes(e), 1n+W.Call.passes(e), W.Call.passes(c), K.le.right(1n, W.Call.passes(e)), over(c, e, o)), St.entries.free(es, hs, hs1, g))})}))

# The parts before
# ----------------

def begun(c: Ss.Call, +bl: S.Blocks(), h: {W.Step.is_done(Ss.Call.step(bl, c)) == False{} : Bool}) -> {W.Point.live(S.Point.call{c}) == 1n : Nat}:
  match c:
    case Ss.Call.done{+v}:
      K.ft({W.Point.live(S.Point.call{Ss.Call.done{v}}) == 1n : Nat}, h)
    case Ss.Call.block{_, _, _, _}:
      {==}
    case Ss.Call.eval{_, _}:
      {==}
    case Ss.Call.apply{_, _, _, _}:
      {==}
    case Ss.Call.call{_, _, _, _, _}:
      {==}

def None.is(m: Th.Then) -> Data:
  match m:
    case Th.Then.none{}:
      Unit
    case _:
      Empty

def none.pass(-X: Type, +d: Ss.Call, h: {Th.Then.none{} == Th.Then.pass{d} : Th.Then}) -> X:
  Empty.absurd(X, (%h : None.is(_); Unit{}))

def Done.is(c: Ss.Call) -> Data:
  match c:
    case Ss.Call.done{_}:
      Unit
    case _:
      Empty

def begun.over(c: Ss.Call, +d: Ss.Call, h: Th.Goes.over(c, d)) -> {W.Point.live(S.Point.call{c}) == 1n : Nat}:
  match c h:
    case Ss.Call.done{+v} Inl{e}:
      none.pass({W.Point.live(S.Point.call{Ss.Call.done{v}}) == 1n : Nat}, d, e)
    case Ss.Call.done{+v} Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{ec, _}}}}}:
      Empty.absurd({W.Point.live(S.Point.call{Ss.Call.done{v}}) == 1n : Nat}, (%ec : Done.is(_); Unit{}))
    case Ss.Call.block{_, _, _, _} _:
      {==}
    case Ss.Call.eval{_, _} _:
      {==}
    case Ss.Call.apply{_, _, _, _} _:
      {==}
    case Ss.Call.call{_, _, _, _, _} _:
      {==}

def live(+bl: S.Blocks(), +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +n: Nat, h: Steps(bl, l, own, c, e, es, n)) -> {W.Point.live(S.Point.call{c}) == 1n : Nat}:
  match h:
    case Tuple{_, Inl{Tuple{_, Tuple{d, _}}}}:
      begun(c, bl, d)
    case Tuple{_, Inr{Tuple{_, o}}}:
      begun.over(c, e, o)

# is there a way back: yes with a checkpoint, else while the program lives and the mode is not off
def Again(ck: Maybe<&2, Ss.Call>, +off: Bool, +lv: Nat) -> Nat:
  match ck:
    case Some{_}:
      1n
    case None{}:
      Bool.pick(Nat, off, 0n, lv)

def again(+t: S.Task, +ys: W.Tasks(), +ss: List<&2, S.Said>, ck: Maybe<&2, Ss.Call>, +off: Bool) -> {W.Again(S.All{Con{t, ys}, ss, ck}, off) == Again(ck, off, W.Root(S.All{Con{t, ys}, ss, None{}}, p => W.Point.live(p))) : Nat}:
  match ck:
    case Some{_}:
      {==}
    case None{}:
      {==}

def Fore(+ck: Maybe<&2, Ss.Call>, +off: Bool, +lv: Nat, +more: W.Nats()) -> W.Nats():
  Con{Again(ck, off, lv), Con{lv, more}}

# the program ended
def ended(ck: Maybe<&2, Ss.Call>, off: Bool, +tl: W.Nats(), -more: Data) -> W.Lex(Fore(ck, off, 1n, tl), Fore(ck, off, 0n, tl), more):
  match ck off:
    case Some{_} _:
      Inr{({==}, Inl{{==}})}
    case None{} True{}:
      Inr{({==}, Inl{{==}})}
    case None{} False{}:
      Inl{{==}}

def fore(e: Ss.Call, +ck: Maybe<&2, Ss.Call>, +off: Bool, +tl: W.Nats(), -more: Data, h: more) -> W.Lex(Fore(ck, off, 1n, tl), Fore(ck, off, W.Point.live(S.Point.call{e}), tl), more):
  match e:
    case Ss.Call.done{_}:
      ended(ck, off, tl, more)
    case Ss.Call.block{_, _, _, _}:
      Sl.lex.same(Fore(ck, off, 1n, tl), more, h)
    case Ss.Call.eval{_, _}:
      Sl.lex.same(Fore(ck, off, 1n, tl), more, h)
    case Ss.Call.apply{_, _, _, _}:
      Sl.lex.same(Fore(ck, off, 1n, tl), more, h)
    case Ss.Call.call{_, _, _, _, _}:
      Sl.lex.same(Fore(ck, off, 1n, tl), more, h)

def Tail(+two: Nat, +v: Mm.Buffers) -> W.Nats():
  [Bool.pick(Nat, W.At.is(two, v, G.At.mode(), G.Mode.off()), 0n, 1n), W.Room(v, 1), W.Room(v, 2), Nat.sub(N.Pages.most(), W.Pages(v)), Nat.sub(3n, W.At(two, v, G.At.class())), Nat.sub(6n, W.At(two, v, G.At.less()))]

def before.is(+two: Nat, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +ys: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +v: Mm.Buffers) ->
  {W.Before(two, All(Nil{}, Runs(l, own, c, es), ys, ss, ck), v) == Fore(ck, W.At.is(two, v, G.At.mode(), G.Mode.off()), W.Point.live(S.Point.call{c}), Tail(two, v)) : W.Nats()}:
  Equal.cong(Nat, W.Nats(), z => Con{z, Con{W.Point.live(S.Point.call{c}), Tail(two, v)}}, W.Again(All(Nil{}, Runs(l, own, c, es), ys, ss, ck), W.At.is(two, v, G.At.mode(), G.Mode.off())), Again(ck, W.At.is(two, v, G.At.mode(), G.Mode.off()), W.Point.live(S.Point.call{c})), again(Runs(l, own, c, es), ys, ss, ck, W.At.is(two, v, G.At.mode(), G.Mode.off())))

def before(+bl: S.Blocks(), +two: Nat, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +ys: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +v: Mm.Buffers, lc: {W.Point.live(S.Point.call{c}) == 1n : Nat}, -more: Data, h: more) ->
  W.Lex(W.Before(two, All(Nil{}, Runs(l, own, c, es), ys, ss, ck), v), W.Before(two, All(Nil{}, Runs(l, own, e, es), ys, ss, ck), v), more):
  +off = {W.At.is(two, v, G.At.mode(), G.Mode.off()) : Bool}
  %Equal.sym(W.Nats(), W.Before(two, All(Nil{}, Runs(l, own, c, es), ys, ss, ck), v), Fore(ck, off, W.Point.live(S.Point.call{c}), Tail(two, v)), before.is(two, l, own, c, es, ys, ss, ck, v)) : W.Lex(_, W.Before(two, All(Nil{}, Runs(l, own, e, es), ys, ss, ck), v), more)
  %Equal.sym(W.Nats(), W.Before(two, All(Nil{}, Runs(l, own, e, es), ys, ss, ck), v), Fore(ck, off, W.Point.live(S.Point.call{e}), Tail(two, v)), before.is(two, l, own, e, es, ys, ss, ck, v)) : W.Lex(Fore(ck, off, W.Point.live(S.Point.call{c}), Tail(two, v)), _, more)
  %Equal.sym(Nat, W.Point.live(S.Point.call{c}), 1n, lc) : W.Lex(Fore(ck, off, _, Tail(two, v)), Fore(ck, off, W.Point.live(S.Point.call{e}), Tail(two, v)), more)
  fore(e, ck, off, Tail(two, v), more, h)

# What the hand of the first lane does
# ------------------------------------

def lane.has(m: Bool, +b: Bool, h: {b == True{} : Bool}) -> {Bool.or(m, b) == True{} : Bool}:
  match m:
    case True{}:
      {==}
    case False{}:
      h

# the first lane has a task behind these
def has(xs: W.Tasks(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +ys: W.Tasks()) -> {S.Nats.has(S.Tasks.lanes(At(xs, Runs(0n, own, c, es), ys)), 0n) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{S.Task{_, S.Hand.runs{+m}, _, _}, +rest}:
      lane.has(Nat.is_eq(0n, m), S.Nats.has(S.Tasks.lanes(At(rest, Runs(0n, own, c, es), ys)), 0n), has(rest, own, c, es, ys))
    case Con{S.Task{_, S.Hand.leaves{+m}, _, _}, +rest}:
      lane.has(Nat.is_eq(0n, m), S.Nats.has(S.Tasks.lanes(At(rest, Runs(0n, own, c, es), ys)), 0n), has(rest, own, c, es, ys))
    case Con{S.Task{_, S.Hand.left{}, _, _}, +rest}:
      has(rest, own, c, es, ys)
    case Con{S.Task{_, S.Hand.parks{}, _, _}, +rest}:
      has(rest, own, c, es, ys)

# so the lane m is another one
def other(m: Nat, +ls: W.Nats(), +h: {S.Nats.has(ls, 0n) == True{} : Bool}, o: S.Yes(Bool.not(S.Nats.has(ls, m)) && S.Nats.once(ls))) -> {Nat.is_eq(m, 0n) == False{} : Bool}:
  match m:
    case 0n:
      K.ff({True{} == False{} : Bool}, (%h : {Bool.not(_) == True{} : Bool}; K.and.l(Bool.not(S.Nats.has(ls, 0n)), S.Nats.once(ls), o)))
    case 1n+_:
      {==}

def Lanes(+xs: W.Tasks(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +ys: W.Tasks()) -> Data:
  S.Yes(S.Nats.once(S.Tasks.lanes(At(xs, Runs(0n, own, c, es), ys))))

# the hand and the passes are those of this task
def Both(+xs: W.Tasks(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +ys: W.Tasks(), +idle: Nat) -> Data:
  Gc.And({W.Hands(At(xs, Runs(0n, own, c, es), ys), idle) == W.Hand.number(S.Hand.runs{0n}, W.Point.is_new(S.Point.call{c})) : Nat}, {W.Passes(At(xs, Runs(0n, own, c, es), ys)) == W.Call.passes(c) : Nat})

def both.next(b: Bool, +x: Nat, +y: Nat, +hs: Nat, +ps: Nat, +h: Nat, +p: Nat, e: {b == False{} : Bool}, k: Gc.And({hs == h : Nat}, {ps == p : Nat})) -> Gc.And({Bool.pick(Nat, b, x, hs) == h : Nat}, {Bool.pick(Nat, b, y, ps) == p : Nat}):
  match b:
    case True{}:
      K.ft(Gc.And({x == h : Nat}, {y == p : Nat}), e)
    case False{}:
      k

def both(xs: W.Tasks(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +ys: W.Tasks(), +idle: Nat, +o: Lanes(xs, own, c, es, ys)) -> Both(xs, own, c, es, ys, idle):
  match xs:
    case Nil{}:
      ({==}, {==})
    case Con{S.Task{_, S.Hand.runs{+m}, +p, _}, +rest}:
      +ts = {At(rest, Runs(0n, own, c, es), ys) : W.Tasks()}
      +ls = {S.Tasks.lanes(ts) : W.Nats()}
      both.next(Nat.is_eq(m, 0n), W.Hand.number(S.Hand.runs{m}, W.Point.is_new(p)), W.Point.passes(p), W.Hands(ts, idle), W.Passes(ts), W.Hand.number(S.Hand.runs{0n}, W.Point.is_new(S.Point.call{c})), W.Call.passes(c), other(m, ls, has(rest, own, c, es, ys), o),
        both(rest, own, c, es, ys, idle, K.and.r(Bool.not(S.Nats.has(ls, m)), S.Nats.once(ls), o)))
    case Con{S.Task{_, S.Hand.leaves{+m}, +p, _}, +rest}:
      +ts = {At(rest, Runs(0n, own, c, es), ys) : W.Tasks()}
      +ls = {S.Tasks.lanes(ts) : W.Nats()}
      both.next(Nat.is_eq(m, 0n), W.Hand.number(S.Hand.leaves{m}, W.Point.is_new(p)), W.Point.passes(p), W.Hands(ts, idle), W.Passes(ts), W.Hand.number(S.Hand.runs{0n}, W.Point.is_new(S.Point.call{c})), W.Call.passes(c), other(m, ls, has(rest, own, c, es, ys), o),
        both(rest, own, c, es, ys, idle, K.and.r(Bool.not(S.Nats.has(ls, m)), S.Nats.once(ls), o)))
    case Con{S.Task{_, S.Hand.left{}, _, _}, +rest}:
      both(rest, own, c, es, ys, idle, o)
    case Con{S.Task{_, S.Hand.parks{}, _, _}, +rest}:
      both(rest, own, c, es, ys, idle, o)

# another lane: the numbers of the first one are the same
def far.next(b: Bool, +x: Nat, +y: Nat, +hs: Nat, +hs1: Nat, +ps: Nat, +ps1: Nat, k: Gc.And({hs == hs1 : Nat}, {ps == ps1 : Nat})) -> Gc.And({Bool.pick(Nat, b, x, hs) == Bool.pick(Nat, b, x, hs1) : Nat}, {Bool.pick(Nat, b, y, ps) == Bool.pick(Nat, b, y, ps1) : Nat}):
  match b:
    case True{}:
      ({==}, {==})
    case False{}:
      k

def far(xs: W.Tasks(), +m: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +ys: W.Tasks(), +idle: Nat) -> Gc.And({W.Hands(At(xs, Runs(1n+m, own, c, es), ys), idle) == W.Hands(At(xs, Runs(1n+m, own, e, es), ys), idle) : Nat},
  {W.Passes(At(xs, Runs(1n+m, own, c, es), ys)) == W.Passes(At(xs, Runs(1n+m, own, e, es), ys)) : Nat}):
  match xs:
    case Nil{}:
      ({==}, {==})
    case Con{S.Task{_, +h, +p, _}, +rest}:
      far.next(W.Is.first(h), W.Hand.number(h, W.Point.is_new(p)), W.Point.passes(p), W.Hands(At(rest, Runs(1n+m, own, c, es), ys), idle), W.Hands(At(rest, Runs(1n+m, own, e, es), ys), idle), W.Passes(At(rest, Runs(1n+m, own, c, es), ys)), W.Passes(At(rest, Runs(1n+m, own, e, es), ys)),
        far(rest, m, own, c, e, es, ys, idle))

# a call that can go over is not new
def old(c: Ss.Call, +d: Ss.Call, h: Gc.Le(1n+W.Call.passes(d), W.Call.passes(c))) -> {W.Point.is_new(S.Point.call{c}) == False{} : Bool}:
  match c:
    case Ss.Call.done{_}:
      {==}
    case Ss.Call.block{+f, +w, +vs, +fs}:
      K.ff({W.Point.is_new(S.Point.call{Ss.Call.block{f, w, vs, fs}}) == False{} : Bool}, h)
    case Ss.Call.eval{_, _}:
      {==}
    case Ss.Call.apply{_, _, _, _}:
      {==}
    case Ss.Call.call{_, _, _, _, _}:
      {==}

def hand.or(b: Bool, +x: Nat, +y: Nat, +r: Nat, +q: Nat, h: Gc.Le(1n+y, x)) -> W.Lex([W.Hand.number(S.Hand.runs{0n}, False{}), x, r], [W.Hand.number(S.Hand.runs{0n}, b), y, q], W.No()):
  match b:
    case True{}:
      Inl{{==}}
    case False{}:
      Inr{({==}, Inl{h})}

# The program itself
# ------------------

def not.done(+bl: S.Blocks(), +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +n: Nat, h: Steps(bl, l, own, c, e, es, n)) -> Gc.Alt({n == 0n : Nat}, {W.Step.is_done(Ss.Call.step(bl, c)) == False{} : Bool}):
  match h:
    case Tuple{_, Inl{Tuple{_, Tuple{d, _}}}}:
      Inr{d}
    case Tuple{_, Inr{Tuple{z, _}}}:
      Inl{z}

# steps of the program, or one pass fewer
def Less(+n: Nat, +c: Ss.Call, +e: Ss.Call) -> Data:
  Gc.Alt(Gc.Le(1n, n), Gc.Le(1n+W.Call.passes(e), W.Call.passes(c)))

def less(+bl: S.Blocks(), +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +n: Nat, h: Steps(bl, l, own, c, e, es, n)) -> Less(n, c, e):
  match h:
    case Tuple{_, Inl{Tuple{a, _}}}:
      Inl{a}
    case Tuple{_, Inr{Tuple{_, o}}}:
      Inr{over(c, e, o)}

def Main(+c: Ss.Call, +es: List<&2, S.Entry>, +ys: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>) -> S.All:
  All(Nil{}, Runs(0n, None{}, c, es), ys, ss, ck)

def More(+bl: S.Blocks(), +two: Nat, +n: Nat, +a: S.All, +r: Nat, +b: S.All, +q: Nat, +v: Mm.Buffers) -> Data:
  Gc.Alt(W.Ran(n, a, b), W.Lex(W.Place(two, a, v), W.Place(two, b, v), Gc.Alt(W.Jobs.fell(bl, a, W.Lost(a, v), b, W.Lost(b, v)), W.Lex(W.After(two, a, r, v), W.After(two, b, q, v), W.No()))))

def main.more(+bl: S.Blocks(), +two: Nat, +n: Nat, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +ys: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +r: Nat, +q: Nat, +v: Mm.Buffers, h: Less(n, c, e)) -> More(bl, two, n, Main(c, es, ys, ss, ck), r, Main(e, es, ys, ss, ck), q, v):
  match h:
    case Inl{l}:
      Inl{Inl{l}}
    case Inr{p}:
      Inr{Sl.lex.same(W.Place(two, Main(c, es, ys, ss, ck), v), Gc.Alt(W.Jobs.fell(bl, Main(c, es, ys, ss, ck), W.Lost(Main(c, es, ys, ss, ck), v), Main(e, es, ys, ss, ck), W.Lost(Main(e, es, ys, ss, ck), v)), W.Lex(W.After(two, Main(c, es, ys, ss, ck), r, v), W.After(two, Main(e, es, ys, ss, ck), q, v), W.No())),
        Inr{Inr{({==}, Inl{p})}})}

def main(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +w: Nat, +n: Nat, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +ys: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +r: Nat, +q: Nat, +v: Mm.Buffers, o: S.All.once(Main(e, es, ys, ss, ck)), +h: Steps(N.Prog.blocks(g), 0n, None{}, c, e, es, n)) ->
  W.Went(N.Turn{g, x, s, r0, e0, w}, 0n, Main(c, es, ys, ss, ck), r, v, Main(e, es, ys, ss, ck), q, v):
  +a = {Main(c, es, ys, ss, ck) : S.All}
  +b = {Main(e, es, ys, ss, ck) : S.All}
  +bl = {N.Prog.blocks(g) : S.Blocks()}
  +two = {N.Prog.two(g) : Nat}
  +gr = {grown(Nil{}, 0n, None{}, c, e, es, ys, ss, ck, v) : St.Grown(W.Had(a, W.Lost(a, v)), W.Had(b, W.Lost(b, v)))}
  St.forth(g, x, s, r0, e0, w, n, a, r, v, b, q, v, (not.done(bl, 0n, None{}, c, e, es, n, h), task(bl, 0n, None{}, c, e, es, n, W.Had(a, W.Lost(a, v)), W.Had(b, W.Lost(b, v)), gr, h)), o,
    St.stay(ys, bl, ys, W.Free(a, W.Lost(a, v)), W.Had(a, W.Lost(a, v)), W.Had(b, W.Lost(b, v)), St.among.all(ys), gr),
    before(bl, two, 0n, None{}, c, e, es, ys, ss, ck, v, live(bl, 0n, None{}, c, e, es, n, h), More(bl, two, n, a, r, b, q, v), main.more(bl, two, n, c, e, es, ys, ss, ck, r, q, v, less(bl, 0n, None{}, c, e, es, n, h))))

# A job
# -----

# t: the program
def Job(+t: S.Task, +xs: W.Tasks(), +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +ys: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>) -> S.All:
  All(Con{t, xs}, Runs(l, own, c, es), ys, ss, ck)

def job.before(t: S.Task, +us: W.Tasks(), +vs: W.Tasks(), +ss: List<&2, S.Said>, ck: Maybe<&2, Ss.Call>, +two: Nat, +v: Mm.Buffers) -> {W.Before(two, S.All{Con{t, us}, ss, ck}, v) == W.Before(two, S.All{Con{t, vs}, ss, ck}, v) : W.Nats()}:
  match t ck:
    case S.Task{_, _, _, _} Some{_}:
      {==}
    case S.Task{_, _, _, _} None{}:
      {==}

def job.place(t: S.Task, +us: W.Tasks(), +vs: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +two: Nat, +v: Mm.Buffers) -> {W.Place(two, S.All{Con{t, us}, ss, ck}, v) == W.Place(two, S.All{Con{t, vs}, ss, ck}, v) : W.Nats()}:
  match t:
    case S.Task{_, _, _, _}:
      {==}

def lanes.rest(t: S.Task, +ts: W.Tasks(), h: S.Yes(S.Nats.once(S.Tasks.lanes(Con{t, ts})))) -> S.Yes(S.Nats.once(S.Tasks.lanes(ts))):
  match t:
    case S.Task{_, S.Hand.runs{+m}, _, _}:
      K.and.r(Bool.not(S.Nats.has(S.Tasks.lanes(ts), m)), S.Nats.once(S.Tasks.lanes(ts)), h)
    case S.Task{_, S.Hand.leaves{+m}, _, _}:
      K.and.r(Bool.not(S.Nats.has(S.Tasks.lanes(ts), m)), S.Nats.once(S.Tasks.lanes(ts)), h)
    case S.Task{_, S.Hand.left{}, _, _}:
      h
    case S.Task{_, S.Hand.parks{}, _, _}:
      h

def lanes.of(a: S.All, h: S.All.once(a)) -> S.Yes(S.Nats.once(S.Tasks.lanes(N.All.tasks(a)))):
  match a h:
    case S.All{_, _, _} Tuple{_, Tuple{_, Tuple{l, _}}}:
      l

# the hand of the first lane stays or falls, and the call has one pass fewer
def job.after(+hc: Nat, +he: Nat, +pc: Nat, +pe: Nat, +c: Ss.Call, +e: Ss.Call, +r: Nat, +q: Nat, +p: Gc.Le(1n+W.Call.passes(e), W.Call.passes(c)), a: Gc.And({hc == W.Hand.number(S.Hand.runs{0n}, W.Point.is_new(S.Point.call{c})) : Nat}, {pc == W.Call.passes(c) : Nat}),
  b: Gc.And({he == W.Hand.number(S.Hand.runs{0n}, W.Point.is_new(S.Point.call{e})) : Nat}, {pe == W.Call.passes(e) : Nat})) -> W.Lex([hc, pc, r], [he, pe, q], W.No()):
  match a b:
    case Tuple{a1, a2} Tuple{b1, b2}:
      %Equal.sym(Nat, hc, W.Hand.number(S.Hand.runs{0n}, W.Point.is_new(S.Point.call{c})), a1) : W.Lex([_, pc, r], [he, pe, q], W.No())
      %Equal.sym(Nat, pc, W.Call.passes(c), a2) : W.Lex([W.Hand.number(S.Hand.runs{0n}, W.Point.is_new(S.Point.call{c})), _, r], [he, pe, q], W.No())
      %Equal.sym(Nat, he, W.Hand.number(S.Hand.runs{0n}, W.Point.is_new(S.Point.call{e})), b1) : W.Lex([W.Hand.number(S.Hand.runs{0n}, W.Point.is_new(S.Point.call{c})), W.Call.passes(c), r], [_, pe, q], W.No())
      %Equal.sym(Nat, pe, W.Call.passes(e), b2) : W.Lex([W.Hand.number(S.Hand.runs{0n}, W.Point.is_new(S.Point.call{c})), W.Call.passes(c), r], [W.Hand.number(S.Hand.runs{0n}, W.Point.is_new(S.Point.call{e})), _, q], W.No())
      %Equal.sym(Bool, W.Point.is_new(S.Point.call{c}), False{}, old(c, e, p)) : W.Lex([W.Hand.number(S.Hand.runs{0n}, _), W.Call.passes(c), r], [W.Hand.number(S.Hand.runs{0n}, W.Point.is_new(S.Point.call{e})), W.Call.passes(e), q], W.No())
      hand.or(W.Point.is_new(S.Point.call{e}), W.Call.passes(c), W.Call.passes(e), r, q, p)

def two.of(-A: Data, -B: Data, -C: Data, -D: Data, a: Gc.And(A, B), b: Gc.And(C, D)) -> Gc.And(A, D):
  match a b:
    case Tuple{x, _} Tuple{_, y}:
      (x, y)

# the job did a step, or its call has a pass fewer
def job.more(+bl: S.Blocks(), +two: Nat, +n: Nat, +t: S.Task, +xs: W.Tasks(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +ys: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +r: Nat, +q: Nat, +v: Mm.Buffers,
  w: W.Task.went(bl, W.Had(Job(t, xs, 0n, own, c, es, ys, ss, ck), W.Lost(Job(t, xs, 0n, own, c, es, ys, ss, ck), v)), W.Had(Job(t, xs, 0n, own, e, es, ys, ss, ck), W.Lost(Job(t, xs, 0n, own, e, es, ys, ss, ck), v)), Runs(0n, own, c, es), Runs(0n, own, e, es), n),
  +oa: Lanes(Con{t, xs}, own, c, es, ys), +ob: Lanes(Con{t, xs}, own, e, es, ys), h: Less(n, c, e)) ->
  Gc.Alt(W.Jobs.fell(bl, Job(t, xs, 0n, own, c, es, ys, ss, ck), W.Lost(Job(t, xs, 0n, own, c, es, ys, ss, ck), v), Job(t, xs, 0n, own, e, es, ys, ss, ck), W.Lost(Job(t, xs, 0n, own, e, es, ys, ss, ck), v)), W.Lex(W.After(two, Job(t, xs, 0n, own, c, es, ys, ss, ck), r, v), W.After(two, Job(t, xs, 0n, own, e, es, ys, ss, ck), q, v), W.No())):
  match h:
    case Inl{l}:
      Inl{Inr{(Runs(0n, own, c, es), (Runs(0n, own, e, es), (n, (l, ((Inl{St.task.right(xs, Con{Runs(0n, own, c, es), ys}, Runs(0n, own, c, es), Inl{{==}})}, St.task.right(xs, Con{Runs(0n, own, e, es), ys}, Runs(0n, own, e, es), Inl{{==}})), w)))))}}
    case Inr{p}:
      +i = {W.At(two, v, G.At.idle()) : Nat}
      +ta = {At(xs, Runs(0n, own, c, es), ys) : W.Tasks()}
      +tb = {At(xs, Runs(0n, own, e, es), ys) : W.Tasks()}
      Inr{job.after(W.Hands(ta, i), W.Hands(tb, i), W.Passes(Con{t, ta}), W.Passes(Con{t, tb}), c, e, r, q, p,
        two.of({W.Hands(ta, i) == W.Hand.number(S.Hand.runs{0n}, W.Point.is_new(S.Point.call{c})) : Nat}, {W.Passes(ta) == W.Call.passes(c) : Nat}, {W.Hands(Con{t, ta}, i) == W.Hand.number(S.Hand.runs{0n}, W.Point.is_new(S.Point.call{c})) : Nat}, {W.Passes(Con{t, ta}) == W.Call.passes(c) : Nat}, both(xs, own, c, es, ys, i, lanes.rest(t, ta, oa)), both(Con{t, xs}, own, c, es, ys, i, oa)),
        two.of({W.Hands(tb, i) == W.Hand.number(S.Hand.runs{0n}, W.Point.is_new(S.Point.call{e})) : Nat}, {W.Passes(tb) == W.Call.passes(e) : Nat}, {W.Hands(Con{t, tb}, i) == W.Hand.number(S.Hand.runs{0n}, W.Point.is_new(S.Point.call{e})) : Nat}, {W.Passes(Con{t, tb}) == W.Call.passes(e) : Nat}, both(xs, own, e, es, ys, i, lanes.rest(t, tb, ob)), both(Con{t, xs}, own, e, es, ys, i, ob)))}

# the lanes do not change with the call
def lanes.same(xs: W.Tasks(), +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +ys: W.Tasks()) -> {S.Tasks.lanes(At(xs, Runs(l, own, e, es), ys)) == S.Tasks.lanes(At(xs, Runs(l, own, c, es), ys)) : W.Nats()}:
  match xs:
    case Nil{}:
      {==}
    case Con{S.Task{_, +h, _, _}, +rest}:
      Equal.cong(W.Nats(), W.Nats(), z => List.append(&2, Nat, S.Hand.lane(h), z), S.Tasks.lanes(At(rest, Runs(l, own, e, es), ys)), S.Tasks.lanes(At(rest, Runs(l, own, c, es), ys)), lanes.same(rest, l, own, c, e, es, ys))

def job.first(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +w: Nat, +n: Nat, +t: S.Task, +xs: W.Tasks(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +ys: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +r: Nat, +q: Nat, +v: Mm.Buffers, +o: S.All.once(Job(t, xs, 0n, own, e, es, ys, ss, ck)),
  +h: Steps(N.Prog.blocks(g), 0n, own, c, e, es, n)) -> W.Went(N.Turn{g, x, s, r0, e0, w}, 0n, Job(t, xs, 0n, own, c, es, ys, ss, ck), r, v, Job(t, xs, 0n, own, e, es, ys, ss, ck), q, v):
  +a = {Job(t, xs, 0n, own, c, es, ys, ss, ck) : S.All}
  +b = {Job(t, xs, 0n, own, e, es, ys, ss, ck) : S.All}
  +bl = {N.Prog.blocks(g) : S.Blocks()}
  +two = {N.Prog.two(g) : Nat}
  +hs = {W.Had(a, W.Lost(a, v)) : W.Nats()}
  +hs1 = {W.Had(b, W.Lost(b, v)) : W.Nats()}
  +gr = {grown(Con{t, xs}, 0n, own, c, e, es, ys, ss, ck, v) : St.Grown(hs, hs1)}
  +tw = {task(bl, 0n, own, c, e, es, n, hs, hs1, gr, h) : W.Task.went(bl, hs, hs1, Runs(0n, own, c, es), Runs(0n, own, e, es), n)}
  +ob = {lanes.of(b, o) : Lanes(Con{t, xs}, own, e, es, ys)}
  +oa = {(%lanes.same(Con{t, xs}, 0n, own, c, e, es, ys) : S.Yes(S.Nats.once(_)); ob) : Lanes(Con{t, xs}, own, c, es, ys)}
  +ua = {At(xs, Runs(0n, own, c, es), ys) : W.Tasks()}
  +ub = {At(xs, Runs(0n, own, e, es), ys) : W.Tasks()}
  St.forth(g, x, s, r0, e0, w, 0n, a, r, v, b, q, v, St.root.stays(N.All.tasks(a), N.All.tasks(b), bl, hs, hs1, {==}, gr), o, St.changed(xs, Runs(0n, own, c, es), Runs(0n, own, e, es), ys, n, bl, W.Free(a, W.Lost(a, v)), hs, hs1, tw, gr),
    Sl.lex(W.Before(two, a, v), W.Before(two, b, v), More(bl, two, 0n, a, r, b, q, v), job.before(t, ua, ub, ss, ck, two, v),
      Inr{Sl.lex(W.Place(two, a, v), W.Place(two, b, v), Gc.Alt(W.Jobs.fell(bl, a, W.Lost(a, v), b, W.Lost(b, v)), W.Lex(W.After(two, a, r, v), W.After(two, b, q, v), W.No())), job.place(t, ua, ub, ss, ck, two, v), job.more(bl, two, n, t, xs, own, c, e, es, ys, ss, ck, r, q, v, tw, oa, ob, less(bl, 0n, own, c, e, es, n, h)))}))

def pair.eq(+x: Nat, +y: Nat, +x1: Nat, +y1: Nat, +r: Nat, a: {x == x1 : Nat}, b: {y == y1 : Nat}) -> {[x, y, r] == [x1, y1, r] : W.Nats()}:
  %a : {[x, y, r] == [_, y1, r] : W.Nats()}
  %b : {[x, y, r] == [x, _, r] : W.Nats()}
  {==}

def job.other(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +w: Nat, +n: Nat, +m: Nat, +t: S.Task, +xs: W.Tasks(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +ys: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +r: Nat, +v: Mm.Buffers, +o: S.All.once(Job(t, xs, 1n+m, own, e, es, ys, ss, ck)),
  +h: Steps(N.Prog.blocks(g), 1n+m, own, c, e, es, n)) -> W.Went(N.Turn{g, x, s, r0, e0, w}, 1n+m, Job(t, xs, 1n+m, own, c, es, ys, ss, ck), r, v, Job(t, xs, 1n+m, own, e, es, ys, ss, ck), r, v):
  +a = {Job(t, xs, 1n+m, own, c, es, ys, ss, ck) : S.All}
  +b = {Job(t, xs, 1n+m, own, e, es, ys, ss, ck) : S.All}
  +bl = {N.Prog.blocks(g) : S.Blocks()}
  +two = {N.Prog.two(g) : Nat}
  +hs = {W.Had(a, W.Lost(a, v)) : W.Nats()}
  +hs1 = {W.Had(b, W.Lost(b, v)) : W.Nats()}
  +gr = {grown(Con{t, xs}, 1n+m, own, c, e, es, ys, ss, ck, v) : St.Grown(hs, hs1)}
  +ua = {At(xs, Runs(1n+m, own, c, es), ys) : W.Tasks()}
  +ub = {At(xs, Runs(1n+m, own, e, es), ys) : W.Tasks()}
  +i = {W.At(two, v, G.At.idle()) : Nat}
  St.quiet(g, x, s, r0, e0, w, m, a, r, v, b, v, {==}, gr, o, St.changed(xs, Runs(1n+m, own, c, es), Runs(1n+m, own, e, es), ys, n, bl, W.Free(a, W.Lost(a, v)), hs, hs1, task(bl, 1n+m, own, c, e, es, n, hs, hs1, gr, h), gr),
    job.before(t, ua, ub, ss, ck, two, v), job.place(t, ua, ub, ss, ck, two, v),
    pair.eq(W.Hands(ua, i), W.Passes(Con{t, ua}), W.Hands(ub, i), W.Passes(Con{t, ub}), r, K.p2.fst({W.Hands(ua, i) == W.Hands(ub, i) : Nat}, {W.Passes(ua) == W.Passes(ub) : Nat}, far(xs, m, own, c, e, es, ys, i)),
      K.p2.snd({W.Hands(Con{t, ua}, i) == W.Hands(Con{t, ub}, i) : Nat}, {W.Passes(Con{t, ua}) == W.Passes(Con{t, ub}) : Nat}, far(Con{t, xs}, m, own, c, e, es, ys, i))))

# FACT, with the same words
def lead(a: S.All, h: S.All.once(a)) -> S.Tasks.lead(N.All.tasks(a)):
  Sl.lead(a, h)

def main.of(own: Maybe<&2, S.Own>, l: Nat, +g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +w: Nat, +n: Nat, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +ys: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +r: Nat, +q: Nat, +v: Mm.Buffers, +o: S.All.once(All(Nil{}, Runs(l, own, e, es), ys, ss, ck)),
  +h: Steps(N.Prog.blocks(g), l, own, c, e, es, n)) -> W.Went(N.Turn{g, x, s, r0, e0, w}, l, All(Nil{}, Runs(l, own, c, es), ys, ss, ck), r, v, All(Nil{}, Runs(l, own, e, es), ys, ss, ck), q, v):
  match own l:
    case None{} 0n:
      main(g, x, s, r0, e0, w, n, c, e, es, ys, ss, ck, r, q, v, o, h)
    case None{} 1n+(+m):
      K.zero.succ(W.Went(N.Turn{g, x, s, r0, e0, w}, 1n+m, All(Nil{}, Runs(1n+m, None{}, c, es), ys, ss, ck), r, v, All(Nil{}, Runs(1n+m, None{}, e, es), ys, ss, ck), q, v), m, Equal.sym(Nat, 1n+m, 0n, lead(All(Nil{}, Runs(1n+m, None{}, e, es), ys, ss, ck), o)))
    case Some{+z} +l0:
      Empty.absurd(W.Went(N.Turn{g, x, s, r0, e0, w}, l0, All(Nil{}, Runs(l0, Some{z}, c, es), ys, ss, ck), r, v, All(Nil{}, Runs(l0, Some{z}, e, es), ys, ss, ck), q, v), lead(All(Nil{}, Runs(l0, Some{z}, e, es), ys, ss, ck), o))

def job.of(l: Nat, +g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +w: Nat, +n: Nat, +t: S.Task, +xs: W.Tasks(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +ys: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +r: Nat, +q: Nat, +v: Mm.Buffers, +o: S.All.once(Job(t, xs, l, own, e, es, ys, ss, ck)),
  +h: Steps(N.Prog.blocks(g), l, own, c, e, es, n), k: Gc.Alt({l == 0n : Nat}, {r == q : Nat})) -> W.Went(N.Turn{g, x, s, r0, e0, w}, l, Job(t, xs, l, own, c, es, ys, ss, ck), r, v, Job(t, xs, l, own, e, es, ys, ss, ck), q, v):
  match l k:
    case 0n _:
      job.first(g, x, s, r0, e0, w, n, t, xs, own, c, e, es, ys, ss, ck, r, q, v, o, h)
    case 1n+(+m) Inl{z}:
      K.zero.succ(W.Went(N.Turn{g, x, s, r0, e0, w}, 1n+m, Job(t, xs, 1n+m, own, c, es, ys, ss, ck), r, v, Job(t, xs, 1n+m, own, e, es, ys, ss, ck), q, v), m, Equal.sym(Nat, 1n+m, 0n, z))
    case 1n+(+m) Inr{z}:
      %z : W.Went(N.Turn{g, x, s, r0, e0, w}, 1n+m, Job(t, xs, 1n+m, own, c, es, ys, ss, ck), r, v, Job(t, xs, 1n+m, own, e, es, ys, ss, ck), _, v)
      job.other(g, x, s, r0, e0, w, n, m, t, xs, own, c, e, es, ys, ss, ck, r, v, o, h)

def same.words(xs: W.Tasks(), +g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +w: Nat, +l: Nat, +n: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +ys: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +r: Nat, +q: Nat, +v: Mm.Buffers, +o: S.All.once(All(xs, Runs(l, own, e, es), ys, ss, ck)),
  +h: Steps(N.Prog.blocks(g), l, own, c, e, es, n), k: Gc.Alt({l == 0n : Nat}, {r == q : Nat})) -> W.Went(N.Turn{g, x, s, r0, e0, w}, l, All(xs, Runs(l, own, c, es), ys, ss, ck), r, v, All(xs, Runs(l, own, e, es), ys, ss, ck), q, v):
  match xs:
    case Nil{}:
      main.of(own, l, g, x, s, r0, e0, w, n, c, e, es, ys, ss, ck, r, q, v, o, h)
    case Con{+t, +rest}:
      job.of(l, g, x, s, r0, e0, w, n, t, rest, own, c, e, es, ys, ss, ck, r, q, v, o, h, k)

# FACT: r, q: the turns that the first lane has left, before and after. v: the words that the lane would save before the turn, u: those that it saves after it
def next(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +w: Nat, +l: Nat, +n: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +xs: W.Tasks(), +ys: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +r: Nat, +q: Nat, +v: Mm.Buffers, +u: Mm.Buffers,
  +o: S.All.once(All(xs, Runs(l, own, e, es), ys, ss, ck)), +h: Steps(N.Prog.blocks(g), l, own, c, e, es, n), k: Gc.Alt({l == 0n : Nat}, {r == q : Nat}), +m: Sl.Same(N.Prog.two(g), v, u), j: Sl.Asks(l, N.Prog.two(g), v, u)) ->
  W.Went(N.Turn{g, x, s, r0, e0, w}, l, All(xs, Runs(l, own, c, es), ys, ss, ck), r, v, All(xs, Runs(l, own, e, es), ys, ss, ck), q, u):
  Sl.still.of(g, x, s, r0, e0, w, l, All(xs, Runs(l, own, c, es), ys, ss, ck), r, v, All(xs, Runs(l, own, e, es), ys, ss, ck), q, v, u, o, m, j, same.words(xs, g, x, s, r0, e0, w, l, n, own, c, e, es, ys, ss, ck, r, q, v, o, h, k))

# As After of ./lanes_lane.bend has it
# ------------------------------------

# there is no checkpoint, or the first lane is not on its way back to it
def Stands(+two: Nat, +ck: Maybe<&2, Ss.Call>, +v: Mm.Buffers) -> Data:
  Gc.Alt({W.At.is(two, v, G.At.ground(), 0) == False{} : Bool}, {ck == None{} : Maybe<&2, Ss.Call>})

def seen(+two: Nat, +ts: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +v: Mm.Buffers, h: Stands(two, ck, v)) -> {W.Seen(two, S.All{ts, ss, ck}, v) == S.All{ts, ss, ck} : S.All}:
  match h:
    case Inl{b}:
      En.on(two, S.All{ts, ss, ck}, v, b)
    case Inr{e}:
      %Equal.sym(Maybe<&2, Ss.Call>, ck, None{}, e) : {W.Seen(two, S.All{ts, ss, _}, v) == S.All{ts, ss, _} : S.All}
      En.plain(two, ts, ss, v)

# FACT
def next.seen(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +w: Nat, +l: Nat, +n: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +xs: W.Tasks(), +ys: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +r: Nat, +q: Nat, +v: Mm.Buffers, +u: Mm.Buffers,
  +o: S.All.once(All(xs, Runs(l, own, e, es), ys, ss, ck)), +h: Steps(N.Prog.blocks(g), l, own, c, e, es, n), k: Gc.Alt({l == 0n : Nat}, {r == q : Nat}), +m: Sl.Same(N.Prog.two(g), v, u), j: Sl.Asks(l, N.Prog.two(g), v, u), +st: Stands(N.Prog.two(g), ck, v)) ->
  W.Went(N.Turn{g, x, s, r0, e0, w}, l, W.Seen(N.Prog.two(g), All(xs, Runs(l, own, c, es), ys, ss, ck), v), r, v, W.Seen(N.Prog.two(g), All(xs, Runs(l, own, e, es), ys, ss, ck), u), q, u):
  +two = {N.Prog.two(g) : Nat}
  +a = {All(xs, Runs(l, own, c, es), ys, ss, ck) : S.All}
  +b = {All(xs, Runs(l, own, e, es), ys, ss, ck) : S.All}
  %Equal.sym(S.All, W.Seen(two, a, v), a, seen(two, At(xs, Runs(l, own, c, es), ys), ss, ck, v, st)) : W.Went(N.Turn{g, x, s, r0, e0, w}, l, _, r, v, W.Seen(two, b, u), q, u)
  %Sl.seen(two, b, v, u, m) : W.Went(N.Turn{g, x, s, r0, e0, w}, l, a, r, v, _, q, u)
  %Equal.sym(S.All, W.Seen(two, b, v), b, seen(two, At(xs, Runs(l, own, e, es), ys), ss, ck, v, st)) : W.Went(N.Turn{g, x, s, r0, e0, w}, l, a, r, v, _, q, u)
  next(g, x, s, r0, e0, w, l, n, own, c, e, es, xs, ys, ss, ck, r, q, v, u, o, h, k, m, j)
