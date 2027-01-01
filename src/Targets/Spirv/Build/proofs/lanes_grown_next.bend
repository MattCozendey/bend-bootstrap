# What a lane did, when its next call begins and it may show its calls there
# ==========================================================================
#
# LEMMA next: as `next` of ./lanes_went_next.bend, for any more offers (Grown of ./lanes_grown.bend). LEMMA behind: the same behind something else that the lane did before in this turn. LEMMA gone: on
# the way back to a checkpoint the tasks of the others count no more, so new offers change nothing.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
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
import ./lanes_went_next.bend as Nx
import ./lanes_grown.bend as Gw

def Es() -> Data:
  List<&2, S.Entry>

def Add(+es: Es(), +ds: Es()) -> Es():
  List.append(&2, S.Entry, es, ds)

# The offers that somebody has
# ----------------------------

def trans(xs: W.Nats(), +ys: W.Nats(), +zs: W.Nats(), h: St.Grown(xs, ys), +k: St.Grown(ys, zs)) -> St.Grown(xs, zs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      (a, b) = h
      (St.grown.at(ys, zs, x, k, a), trans(rest, ys, zs, b, k))

def on(ps: W.Nats(), +xs: W.Nats(), +ys: W.Nats(), h: St.Grown(xs, ys)) -> St.Grown(List.append(&2, Nat, ps, xs), List.append(&2, Nat, ps, ys)):
  match ps:
    case Nil{}:
      h
    case Con{+p, +rest}:
      ((%Equal.sym(Bool, Nat.is_eq(p, p), True{}, K.eq.refl(p)) : {Bool.or(_, S.Nats.has(List.append(&2, Nat, rest, ys), p)) == True{} : Bool}; {==}), Sl.grown.up(List.append(&2, Nat, rest, xs), List.append(&2, Nat, rest, ys), p, on(rest, xs, ys, h)))

def same(+xs: W.Nats(), +ys: W.Nats(), e: {xs == ys : W.Nats()}) -> St.Grown(xs, ys):
  %e : St.Grown(xs, _)
  Sl.grown.all(xs)

# the lost ones
def lost.both(b: Bool, +x: Nat, +xs: W.Nats(), +ys: W.Nats(), h: St.Grown(xs, ys)) -> St.Grown(Bool.pick(W.Nats(), b, Con{x, xs}, xs), Bool.pick(W.Nats(), b, Con{x, ys}, ys)):
  match b:
    case True{}:
      on([x], xs, ys, h)
    case False{}:
      h

def lost.more(b: Bool, +x: Nat, +xs: W.Nats(), +ys: W.Nats(), h: St.Grown(xs, ys)) -> St.Grown(xs, Bool.pick(W.Nats(), b, Con{x, ys}, ys)):
  match b:
    case True{}:
      Sl.grown.up(xs, ys, x, h)
    case False{}:
      h

def lost.on(ps: W.Nats(), +xs: W.Nats(), +ys: W.Nats(), +v: Mm.Buffers, h: St.Grown(W.Lost.of(xs, v), W.Lost.of(ys, v))) -> St.Grown(W.Lost.of(List.append(&2, Nat, ps, xs), v), W.Lost.of(List.append(&2, Nat, ps, ys), v)):
  match ps:
    case Nil{}:
      h
    case Con{+p, +rest}:
      lost.both(W.Is.lost(v, p), p, W.Lost.of(List.append(&2, Nat, rest, xs), v), W.Lost.of(List.append(&2, Nat, rest, ys), v), lost.on(rest, xs, ys, v, h))

def lost.new(ds: Es(), +ws: W.Nats(), +v: Mm.Buffers) -> St.Grown(W.Lost.of(ws, v), W.Lost.of(List.append(&2, Nat, S.Entries.ids(ds), ws), v)):
  match ds:
    case Nil{}:
      Sl.grown.all(W.Lost.of(ws, v))
    case Con{S.Entry{+id, _, _, _}, +rest}:
      lost.more(W.Is.lost(v, id), id, W.Lost.of(ws, v), W.Lost.of(List.append(&2, Nat, S.Entries.ids(rest), ws), v), lost.new(rest, ws, v))
    case Con{S.Entry.closed{_, _}, +rest}:
      lost.new(rest, ws, v)

def lost.add(es: Es(), +ds: Es(), +ws: W.Nats(), +v: Mm.Buffers) -> St.Grown(W.Lost.of(List.append(&2, Nat, S.Entries.ids(es), ws), v), W.Lost.of(List.append(&2, Nat, S.Entries.ids(Add(es, ds)), ws), v)):
  match es:
    case Nil{}:
      lost.new(ds, ws, v)
    case Con{S.Entry{+id, _, _, _}, +rest}:
      lost.both(W.Is.lost(v, id), id, W.Lost.of(List.append(&2, Nat, S.Entries.ids(rest), ws), v), W.Lost.of(List.append(&2, Nat, S.Entries.ids(Add(rest, ds)), ws), v), lost.add(rest, ds, ws, v))
    case Con{S.Entry.closed{_, _}, +rest}:
      lost.add(rest, ds, ws, v)

def lost.tasks(xs: W.Tasks(), +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: Es(), +ds: Es(), +ys: W.Tasks(), +v: Mm.Buffers) ->
  St.Grown(W.Lost.of(S.Tasks.wants(Nx.At(xs, Nx.Runs(l, own, e, es), ys)), v), W.Lost.of(S.Tasks.wants(Nx.At(xs, Nx.Runs(l, own, e, Add(es, ds)), ys)), v)):
  match xs:
    case Nil{}:
      lost.add(es, ds, S.Tasks.wants(ys), v)
    case Con{S.Task{_, _, +p, +fs}, +rest}:
      +ws = {S.Tasks.wants(Nx.At(rest, Nx.Runs(l, own, e, es), ys)) : W.Nats()}
      +us = {S.Tasks.wants(Nx.At(rest, Nx.Runs(l, own, e, Add(es, ds)), ys)) : W.Nats()}
      lost.on(S.Point.ids(p), List.append(&2, Nat, S.Entries.ids(fs), ws), List.append(&2, Nat, S.Entries.ids(fs), us), v, lost.on(S.Entries.ids(fs), ws, us, v, lost.tasks(rest, l, own, e, es, ds, ys, v)))

def owns.top(own: Maybe<&2, S.Own>, +l: Nat, +e: Ss.Call, +es: Es(), +fs: Es(), +ys: W.Tasks()) -> {S.Tasks.owns(Con{Nx.Runs(l, own, e, es), ys}) == S.Tasks.owns(Con{Nx.Runs(l, own, e, fs), ys}) : W.Nats()}:
  match own:
    case None{}:
      {==}
    case Some{S.Own{_, _, _}}:
      {==}

def owns(xs: W.Tasks(), +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: Es(), +fs: Es(), +ys: W.Tasks()) -> {S.Tasks.owns(Nx.At(xs, Nx.Runs(l, own, e, es), ys)) == S.Tasks.owns(Nx.At(xs, Nx.Runs(l, own, e, fs), ys)) : W.Nats()}:
  match xs:
    case Nil{}:
      owns.top(own, l, e, es, fs, ys)
    case Con{S.Task{None{}, _, _, _}, +rest}:
      owns(rest, l, own, e, es, fs, ys)
    case Con{S.Task{Some{S.Own{+id, _, _}}, _, _, _}, +rest}:
      Equal.cong(W.Nats(), W.Nats(), z => Con{id, z}, S.Tasks.owns(Nx.At(rest, Nx.Runs(l, own, e, es), ys)), S.Tasks.owns(Nx.At(rest, Nx.Runs(l, own, e, fs), ys)), owns(rest, l, own, e, es, fs, ys))

# from the words v, before the turn, to z
def had(+xs: W.Tasks(), +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: Es(), +ds: Es(), +ys: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +v: Mm.Buffers, +z: Mm.Buffers, g: St.Grown(W.Lost(Nx.All(xs, Nx.Runs(l, own, e, es), ys, ss, ck), v), W.Lost(Nx.All(xs, Nx.Runs(l, own, e, es), ys, ss, ck), z))) ->
  St.Grown(W.Had(Nx.All(xs, Nx.Runs(l, own, e, es), ys, ss, ck), W.Lost(Nx.All(xs, Nx.Runs(l, own, e, es), ys, ss, ck), v)), W.Had(Nx.All(xs, Nx.Runs(l, own, e, Add(es, ds)), ys, ss, ck), W.Lost(Nx.All(xs, Nx.Runs(l, own, e, Add(es, ds)), ys, ss, ck), z))):
  +b = {Nx.All(xs, Nx.Runs(l, own, e, es), ys, ss, ck) : S.All}
  +c = {Nx.All(xs, Nx.Runs(l, own, e, Add(es, ds)), ys, ss, ck) : S.All}
  +os = {S.Tasks.owns(Nx.At(xs, Nx.Runs(l, own, e, es), ys)) : W.Nats()}
  %owns(xs, l, own, e, es, Add(es, ds), ys) : St.Grown(W.Had(b, W.Lost(b, v)), Nx.Had.of(_, ss, W.Lost(c, z)))
  on(os, List.append(&2, Nat, S.Said.ids(ss), W.Lost(b, v)), List.append(&2, Nat, S.Said.ids(ss), W.Lost(c, z)), on(S.Said.ids(ss), W.Lost(b, v), W.Lost(c, z), trans(W.Lost(b, v), W.Lost(b, z), W.Lost(c, z), g, lost.tasks(xs, l, own, e, es, ds, ys, z))))

# The numbers
# -----------

def before(xs: W.Tasks(), +two: Nat, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: Es(), +fs: Es(), +ys: W.Tasks(), +ss: List<&2, S.Said>, ck: Maybe<&2, Ss.Call>, +z: Mm.Buffers) ->
  {W.Before(two, Nx.All(xs, Nx.Runs(l, own, e, es), ys, ss, ck), z) == W.Before(two, Nx.All(xs, Nx.Runs(l, own, e, fs), ys, ss, ck), z) : W.Nats()}:
  match xs ck:
    case Nil{} None{}:
      {==}
    case Nil{} Some{_}:
      {==}
    case Con{S.Task{_, _, _, _}, _} None{}:
      {==}
    case Con{S.Task{_, _, _, _}, _} Some{_}:
      {==}

def place(xs: W.Tasks(), +two: Nat, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: Es(), +fs: Es(), +ys: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +z: Mm.Buffers) ->
  {W.Place(two, Nx.All(xs, Nx.Runs(l, own, e, es), ys, ss, ck), z) == W.Place(two, Nx.All(xs, Nx.Runs(l, own, e, fs), ys, ss, ck), z) : W.Nats()}:
  match xs:
    case Nil{}:
      {==}
    case Con{S.Task{_, _, _, _}, _}:
      {==}

def hands(xs: W.Tasks(), +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: Es(), +fs: Es(), +ys: W.Tasks(), +i: Nat) ->
  Gc.And({W.Hands(Nx.At(xs, Nx.Runs(l, own, e, es), ys), i) == W.Hands(Nx.At(xs, Nx.Runs(l, own, e, fs), ys), i) : Nat}, {W.Passes(Nx.At(xs, Nx.Runs(l, own, e, es), ys)) == W.Passes(Nx.At(xs, Nx.Runs(l, own, e, fs), ys)) : Nat}):
  match xs:
    case Nil{}:
      ({==}, {==})
    case Con{S.Task{_, +h, +p, _}, +rest}:
      Nx.far.next(W.Is.first(h), W.Hand.number(h, W.Point.is_new(p)), W.Point.passes(p), W.Hands(Nx.At(rest, Nx.Runs(l, own, e, es), ys), i), W.Hands(Nx.At(rest, Nx.Runs(l, own, e, fs), ys), i), W.Passes(Nx.At(rest, Nx.Runs(l, own, e, es), ys)), W.Passes(Nx.At(rest, Nx.Runs(l, own, e, fs), ys)),
        hands(rest, l, own, e, es, fs, ys, i))

# One step
# --------

# by steps of Flow, or the call c goes over into e, maybe by more calls
def How(+bl: S.Blocks(), +c: Ss.Call, +e: Ss.Call, +n: Nat) -> Data:
  Gc.Alt(Gc.And(Gc.Le(1n, n), {W.Step.is_done(Ss.Call.step(bl, c)) == False{} : Bool}), Gc.And({n == 0n : Nat}, Gc.Le(1n+W.Call.passes(e), W.Call.passes(c))))

# the task went on, and has the offers ds too. v: the words before, z: those after
def Did(+bl: S.Blocks(), +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +fs: Es(), +n: Nat) -> Data:
  Gc.And(How(bl, c, e, n), Gc.And(W.Point.went(own, bl, S.Point.call{c}, S.Point.call{e}, n), W.Task.new(bl, Nx.Runs(l, own, e, fs))))

def task(+bl: S.Blocks(), +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: Es(), +fs: Es(), +n: Nat, +hs: W.Nats(), +hs1: W.Nats(), h: Did(bl, l, own, c, e, fs, n)) -> W.Task.went(bl, hs, hs1, Nx.Runs(l, own, c, es), Nx.Runs(l, own, e, fs), n):
  match h:
    case Tuple{Inl{Tuple{a, _}}, Tuple{p, t}}:
      ({==}, (p, Inl{(a, t)}))
    case Tuple{Inr{Tuple{z, o}}, Tuple{p, t}}:
      ({==}, (p, Inr{(z, Inr{(o, t)})}))

def less(+bl: S.Blocks(), +c: Ss.Call, +e: Ss.Call, +n: Nat, h: How(bl, c, e, n)) -> Nx.Less(n, c, e):
  match h:
    case Inl{Tuple{a, _}}:
      Inl{a}
    case Inr{Tuple{_, o}}:
      Inr{o}

def not.done(+bl: S.Blocks(), +c: Ss.Call, +e: Ss.Call, +n: Nat, h: How(bl, c, e, n)) -> Gc.Alt({n == 0n : Nat}, {W.Step.is_done(Ss.Call.step(bl, c)) == False{} : Bool}):
  match h:
    case Inl{Tuple{_, d}}:
      Inr{d}
    case Inr{Tuple{z, _}}:
      Inl{z}

def live.over(c: Ss.Call, +k: Nat, h: Gc.Le(1n+k, W.Call.passes(c))) -> {W.Point.live(S.Point.call{c}) == 1n : Nat}:
  match c:
    case Ss.Call.done{+v}:
      K.ff({W.Point.live(S.Point.call{Ss.Call.done{v}}) == 1n : Nat}, h)
    case Ss.Call.block{_, _, _, _}:
      {==}
    case Ss.Call.eval{_, _}:
      {==}
    case Ss.Call.apply{_, _, _, _}:
      {==}
    case Ss.Call.call{_, _, _, _, _}:
      {==}

def live(+bl: S.Blocks(), +c: Ss.Call, +e: Ss.Call, +n: Nat, h: How(bl, c, e, n)) -> {W.Point.live(S.Point.call{c}) == 1n : Nat}:
  match h:
    case Inl{Tuple{_, d}}:
      Nx.begun(c, bl, d)
    case Inr{Tuple{_, o}}:
      live.over(c, W.Call.passes(e), o)

# The words
# ---------

def Fore(+a: S.All, +md: Nat, +m: Nat, +f: Nat, +pg: Nat, +cl: Nat, +ls: Nat) -> W.Nats():
  [W.Again(a, Sl.Off(md)), W.Root(a, p => W.Point.live(p)), Bool.pick(Nat, Sl.Off(md), 0n, 1n), m, f, Nat.sub(N.Pages.most(), pg), Nat.sub(3n, cl), Nat.sub(6n, ls)]

def fore.eq(+a: S.All, +md: Nat, +m: Nat, +f: Nat, +pg: Nat, +cl: Nat, +ls: Nat, +md1: Nat, +m1: Nat, +f1: Nat, +pg1: Nat, +cl1: Nat, +ls1: Nat, a1: {md == md1 : Nat}, a2: {m == m1 : Nat}, a3: {f == f1 : Nat}, a4: {pg == pg1 : Nat}, a5: {cl == cl1 : Nat}, a6: {ls == ls1 : Nat}) ->
  {Fore(a, md, m, f, pg, cl, ls) == Fore(a, md1, m1, f1, pg1, cl1, ls1) : W.Nats()}:
  %a1 : {Fore(a, md, m, f, pg, cl, ls) == Fore(a, _, m1, f1, pg1, cl1, ls1) : W.Nats()}
  %a2 : {Fore(a, md, m, f, pg, cl, ls) == Fore(a, md, _, f1, pg1, cl1, ls1) : W.Nats()}
  %a3 : {Fore(a, md, m, f, pg, cl, ls) == Fore(a, md, m, _, pg1, cl1, ls1) : W.Nats()}
  %a4 : {Fore(a, md, m, f, pg, cl, ls) == Fore(a, md, m, f, _, cl1, ls1) : W.Nats()}
  %a5 : {Fore(a, md, m, f, pg, cl, ls) == Fore(a, md, m, f, pg, _, ls1) : W.Nats()}
  %a6 : {Fore(a, md, m, f, pg, cl, ls) == Fore(a, md, m, f, pg, cl, _) : W.Nats()}
  {==}

# FACT: each state counts the same
def counts.before(+two: Nat, +a: S.All, +u: Mm.Buffers, +v: Mm.Buffers, h: Gw.Counts(two, u, v)) -> {W.Before(two, a, u) == W.Before(two, a, v) : W.Nats()}:
  match h:
    case Tuple{Tuple{b1, Tuple{b2, pg}}, Tuple{Tuple{md, Tuple{cl, ls}}, _}}:
      fore.eq(a, W.At(two, u, G.At.mode()), W.Room(u, 1), W.Room(u, 2), W.Pages(u), W.At(two, u, G.At.class()), W.At(two, u, G.At.less()), W.At(two, v, G.At.mode()), W.Room(v, 1), W.Room(v, 2), W.Pages(v), W.At(two, v, G.At.class()), W.At(two, v, G.At.less()), md, b1, b2, pg, cl, ls)

def counts.place(+two: Nat, +a: S.All, +u: Mm.Buffers, +v: Mm.Buffers, h: Gw.Counts(two, u, v)) -> {W.Place(two, a, u) == W.Place(two, a, v) : W.Nats()}:
  match h:
    case Tuple{_, Tuple{Tuple{md, _}, Tuple{Tuple{la, sh}, _}}}:
      Sl.place(two, a, u, v, Sl.mode.eq(W.At(two, u, G.At.last()), W.At(two, u, G.At.mode()), W.At(two, v, G.At.last()), W.At(two, v, G.At.mode()), la, md), sh)

def counts.idle(+two: Nat, +u: Mm.Buffers, +v: Mm.Buffers, h: Gw.Counts(two, u, v)) -> Gw.Num(two, u, v, G.At.idle()):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{i, _}}}}:
      i

def counts.ground(+two: Nat, +u: Mm.Buffers, +v: Mm.Buffers, h: Gw.Counts(two, u, v)) -> Gw.Num(two, u, v, G.At.ground()):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, g}}}}:
      g

# what counts is the same in v and z, but for new offers
def Words(+two: Nat, +b: S.All, +v: Mm.Buffers, +z: Mm.Buffers) -> Data:
  Gc.And(Gc.And({W.Before(two, b, v) == W.Before(two, b, z) : W.Nats()}, {W.Place(two, b, v) == W.Place(two, b, z) : W.Nats()}), Gc.And(Gw.Num(two, v, z, G.At.idle()), St.Grown(W.Lost(b, v), W.Lost(b, z))))

def More(+bl: S.Blocks(), +two: Nat, +a: S.All, +r: Nat, +v: Mm.Buffers, +b: S.All, +q: Nat, +z: Mm.Buffers) -> Data:
  Gc.Alt(W.Jobs.fell(bl, a, W.Lost(a, v), b, W.Lost(b, z)), W.Lex(W.After(two, a, r, v), W.After(two, b, q, z), W.No()))

def Moves(+bl: S.Blocks(), +two: Nat, +n: Nat, +a: S.All, +r: Nat, +v: Mm.Buffers, +b: S.All, +q: Nat, +z: Mm.Buffers) -> Data:
  Gc.Alt(W.Ran(n, a, b), W.Lex(W.Place(two, a, v), W.Place(two, b, z), More(bl, two, a, r, v, b, q, z)))

def idle.after(+two: Nat, +b: S.All, +q: Nat, +v: Mm.Buffers, +z: Mm.Buffers, e: Gw.Num(two, v, z, G.At.idle())) -> {W.After(two, b, q, v) == W.After(two, b, q, z) : W.Nats()}:
  Equal.cong(Nat, W.Nats(), x => Sl.After(b, q, x), W.At(two, v, G.At.idle()), W.At(two, z, G.At.idle()), e)

def main.moves(+bl: S.Blocks(), +two: Nat, +n: Nat, +c: Ss.Call, +e: Ss.Call, +es: Es(), +ds: Es(), +ys: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +r: Nat, +q: Nat, +v: Mm.Buffers, +z: Mm.Buffers, h: Nx.Less(n, c, e),
  ep: {W.Place(two, Nx.Main(e, es, ys, ss, ck), v) == W.Place(two, Nx.Main(e, es, ys, ss, ck), z) : W.Nats()}, ei: Gw.Num(two, v, z, G.At.idle())) -> Moves(bl, two, n, Nx.Main(c, es, ys, ss, ck), r, v, Nx.Main(e, Add(es, ds), ys, ss, ck), q, z):
  match h:
    case Inl{l}:
      Inl{Inl{l}}
    case Inr{p}:
      +a = {Nx.Main(c, es, ys, ss, ck) : S.All}
      +b = {Nx.Main(e, Add(es, ds), ys, ss, ck) : S.All}
      Inr{Sl.lex(W.Place(two, a, v), W.Place(two, b, z), More(bl, two, a, r, v, b, q, z), ep, Inr{(%idle.after(two, b, q, v, z, ei) : W.Lex(W.After(two, a, r, v), _, W.No()); Inr{({==}, Inl{p})})})}

def main(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +w: Nat, +n: Nat, +c: Ss.Call, +e: Ss.Call, +es: Es(), +ds: Es(), +ys: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +r: Nat, +q: Nat, +v: Mm.Buffers, +z: Mm.Buffers, o: S.All.once(Nx.All(Nil{}, Nx.Runs(0n, None{}, e, Add(es, ds)), ys, ss, ck)),
  +h: Did(N.Prog.blocks(g), 0n, None{}, c, e, Add(es, ds), n), k: Words(N.Prog.two(g), Nx.All(Nil{}, Nx.Runs(0n, None{}, e, es), ys, ss, ck), v, z)) ->
  W.Went(N.Turn{g, x, s, r0, e0, w}, 0n, Nx.All(Nil{}, Nx.Runs(0n, None{}, c, es), ys, ss, ck), r, v, Nx.All(Nil{}, Nx.Runs(0n, None{}, e, Add(es, ds)), ys, ss, ck), q, z):
  match k:
    case Tuple{Tuple{eb, ep}, Tuple{ei, lo}}:
      +a = {Nx.All(Nil{}, Nx.Runs(0n, None{}, c, es), ys, ss, ck) : S.All}
      +m = {Nx.All(Nil{}, Nx.Runs(0n, None{}, e, es), ys, ss, ck) : S.All}
      +b = {Nx.All(Nil{}, Nx.Runs(0n, None{}, e, Add(es, ds)), ys, ss, ck) : S.All}
      +bl = {N.Prog.blocks(g) : S.Blocks()}
      +two = {N.Prog.two(g) : Nat}
      +hs = {W.Had(a, W.Lost(a, v)) : W.Nats()}
      +hs1 = {W.Had(b, W.Lost(b, z)) : W.Nats()}
      +gr = {trans(hs, W.Had(m, W.Lost(m, v)), hs1, Nx.grown(Nil{}, 0n, None{}, c, e, es, ys, ss, ck, v), had(Nil{}, 0n, None{}, e, es, ds, ys, ss, ck, v, z, lo)) : St.Grown(hs, hs1)}
      +how = {K.p2.fst(How(bl, c, e, n), Gc.And(W.Point.went(None{}, bl, S.Point.call{c}, S.Point.call{e}, n), W.Task.new(bl, Nx.Runs(0n, None{}, e, Add(es, ds)))), h) : How(bl, c, e, n)}
      St.forth(g, x, s, r0, e0, w, n, a, r, v, b, q, z, (not.done(bl, c, e, n, how), task(bl, 0n, None{}, c, e, es, Add(es, ds), n, hs, hs1, h)), o,
        St.stay(ys, bl, ys, W.Free(a, W.Lost(a, v)), hs, hs1, St.among.all(ys), gr),
        (%before(Nil{}, two, 0n, None{}, e, es, Add(es, ds), ys, ss, ck, z) : W.Lex(W.Before(two, a, v), _, Moves(bl, two, n, a, r, v, b, q, z));
          (%eb : W.Lex(W.Before(two, a, v), _, Moves(bl, two, n, a, r, v, b, q, z));
            Nx.before(bl, two, 0n, None{}, c, e, es, ys, ss, ck, v, live(bl, c, e, n, how), Moves(bl, two, n, a, r, v, b, q, z), main.moves(bl, two, n, c, e, es, ds, ys, ss, ck, r, q, v, z, less(bl, c, e, n, how), ep, ei)))))

def same.before(+t: S.Task, +xs: W.Tasks(), +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: Es(), +fs: Es(), +ys: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +two: Nat, +v: Mm.Buffers, +z: Mm.Buffers,
  eb: {W.Before(two, Nx.Job(t, xs, l, own, e, es, ys, ss, ck), v) == W.Before(two, Nx.Job(t, xs, l, own, e, es, ys, ss, ck), z) : W.Nats()}) -> {W.Before(two, Nx.Job(t, xs, l, own, c, es, ys, ss, ck), v) == W.Before(two, Nx.Job(t, xs, l, own, e, fs, ys, ss, ck), z) : W.Nats()}:
  +a = {Nx.Job(t, xs, l, own, c, es, ys, ss, ck) : S.All}
  +m = {Nx.Job(t, xs, l, own, e, es, ys, ss, ck) : S.All}
  Equal.trans(W.Nats(), W.Before(two, a, v), W.Before(two, m, v), W.Before(two, Nx.Job(t, xs, l, own, e, fs, ys, ss, ck), z), Nx.job.before(t, Nx.At(xs, Nx.Runs(l, own, c, es), ys), Nx.At(xs, Nx.Runs(l, own, e, es), ys), ss, ck, two, v),
    Equal.trans(W.Nats(), W.Before(two, m, v), W.Before(two, m, z), W.Before(two, Nx.Job(t, xs, l, own, e, fs, ys, ss, ck), z), eb, before(Con{t, xs}, two, l, own, e, es, fs, ys, ss, ck, z)))

def same.place(+t: S.Task, +xs: W.Tasks(), +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: Es(), +fs: Es(), +ys: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +two: Nat, +v: Mm.Buffers, +z: Mm.Buffers,
  eb: {W.Place(two, Nx.Job(t, xs, l, own, e, es, ys, ss, ck), v) == W.Place(two, Nx.Job(t, xs, l, own, e, es, ys, ss, ck), z) : W.Nats()}) -> {W.Place(two, Nx.Job(t, xs, l, own, c, es, ys, ss, ck), v) == W.Place(two, Nx.Job(t, xs, l, own, e, fs, ys, ss, ck), z) : W.Nats()}:
  +a = {Nx.Job(t, xs, l, own, c, es, ys, ss, ck) : S.All}
  +m = {Nx.Job(t, xs, l, own, e, es, ys, ss, ck) : S.All}
  Equal.trans(W.Nats(), W.Place(two, a, v), W.Place(two, m, v), W.Place(two, Nx.Job(t, xs, l, own, e, fs, ys, ss, ck), z), Nx.job.place(t, Nx.At(xs, Nx.Runs(l, own, c, es), ys), Nx.At(xs, Nx.Runs(l, own, e, es), ys), ss, ck, two, v),
    Equal.trans(W.Nats(), W.Place(two, m, v), W.Place(two, m, z), W.Place(two, Nx.Job(t, xs, l, own, e, fs, ys, ss, ck), z), eb, place(Con{t, xs}, two, l, own, e, es, fs, ys, ss, ck, z)))

# the job of the first lane did a step, or its call has fewer goes left
def job.more(+bl: S.Blocks(), +two: Nat, +n: Nat, +t: S.Task, +xs: W.Tasks(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: Es(), +fs: Es(), +ys: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +r: Nat, +q: Nat, +v: Mm.Buffers, +z: Mm.Buffers,
  w: W.Task.went(bl, W.Had(Nx.Job(t, xs, 0n, own, c, es, ys, ss, ck), W.Lost(Nx.Job(t, xs, 0n, own, c, es, ys, ss, ck), v)), W.Had(Nx.Job(t, xs, 0n, own, e, fs, ys, ss, ck), W.Lost(Nx.Job(t, xs, 0n, own, e, fs, ys, ss, ck), z)), Nx.Runs(0n, own, c, es), Nx.Runs(0n, own, e, fs), n),
  +oa: Nx.Lanes(Con{t, xs}, own, c, es, ys), +ob: Nx.Lanes(Con{t, xs}, own, e, fs, ys), h: Nx.Less(n, c, e), ei: Gw.Num(two, v, z, G.At.idle())) -> More(bl, two, Nx.Job(t, xs, 0n, own, c, es, ys, ss, ck), r, v, Nx.Job(t, xs, 0n, own, e, fs, ys, ss, ck), q, z):
  match h:
    case Inl{l}:
      Inl{Inr{(Nx.Runs(0n, own, c, es), (Nx.Runs(0n, own, e, fs), (n, (l, ((Inl{St.task.right(xs, Con{Nx.Runs(0n, own, c, es), ys}, Nx.Runs(0n, own, c, es), Inl{{==}})}, St.task.right(xs, Con{Nx.Runs(0n, own, e, fs), ys}, Nx.Runs(0n, own, e, fs), Inl{{==}})), w)))))}}
    case Inr{p}:
      +i = {W.At(two, v, G.At.idle()) : Nat}
      +ta = {Nx.At(xs, Nx.Runs(0n, own, c, es), ys) : W.Tasks()}
      +tb = {Nx.At(xs, Nx.Runs(0n, own, e, fs), ys) : W.Tasks()}
      Inr{(%idle.after(two, Nx.Job(t, xs, 0n, own, e, fs, ys, ss, ck), q, v, z, ei) : W.Lex(W.After(two, Nx.Job(t, xs, 0n, own, c, es, ys, ss, ck), r, v), _, W.No());
        Nx.job.after(W.Hands(ta, i), W.Hands(tb, i), W.Passes(Con{t, ta}), W.Passes(Con{t, tb}), c, e, r, q, p,
        Nx.two.of({W.Hands(ta, i) == W.Hand.number(S.Hand.runs{0n}, W.Point.is_new(S.Point.call{c})) : Nat}, {W.Passes(ta) == W.Call.passes(c) : Nat}, {W.Hands(Con{t, ta}, i) == W.Hand.number(S.Hand.runs{0n}, W.Point.is_new(S.Point.call{c})) : Nat}, {W.Passes(Con{t, ta}) == W.Call.passes(c) : Nat}, Nx.both(xs, own, c, es, ys, i, Nx.lanes.rest(t, ta, oa)), Nx.both(Con{t, xs}, own, c, es, ys, i, oa)),
        Nx.two.of({W.Hands(tb, i) == W.Hand.number(S.Hand.runs{0n}, W.Point.is_new(S.Point.call{e})) : Nat}, {W.Passes(tb) == W.Call.passes(e) : Nat}, {W.Hands(Con{t, tb}, i) == W.Hand.number(S.Hand.runs{0n}, W.Point.is_new(S.Point.call{e})) : Nat}, {W.Passes(Con{t, tb}) == W.Call.passes(e) : Nat}, Nx.both(xs, own, e, fs, ys, i, Nx.lanes.rest(t, tb, ob)), Nx.both(Con{t, xs}, own, e, fs, ys, i, ob))))}

# the lanes do not change with the offers
def lanes.same(xs: W.Tasks(), +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: Es(), +fs: Es(), +ys: W.Tasks()) -> {S.Tasks.lanes(Nx.At(xs, Nx.Runs(l, own, e, fs), ys)) == S.Tasks.lanes(Nx.At(xs, Nx.Runs(l, own, e, es), ys)) : W.Nats()}:
  match xs:
    case Nil{}:
      {==}
    case Con{S.Task{_, +h, _, _}, +rest}:
      Equal.cong(W.Nats(), W.Nats(), z => List.append(&2, Nat, S.Hand.lane(h), z), S.Tasks.lanes(Nx.At(rest, Nx.Runs(l, own, e, fs), ys)), S.Tasks.lanes(Nx.At(rest, Nx.Runs(l, own, e, es), ys)), lanes.same(rest, l, own, e, es, fs, ys))

def first(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +w: Nat, +n: Nat, +t: S.Task, +xs: W.Tasks(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: Es(), +ds: Es(), +ys: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +r: Nat, +q: Nat, +v: Mm.Buffers, +z: Mm.Buffers,
  +o: S.All.once(Nx.Job(t, xs, 0n, own, e, Add(es, ds), ys, ss, ck)), +h: Did(N.Prog.blocks(g), 0n, own, c, e, Add(es, ds), n), k: Words(N.Prog.two(g), Nx.Job(t, xs, 0n, own, e, es, ys, ss, ck), v, z)) ->
  W.Went(N.Turn{g, x, s, r0, e0, w}, 0n, Nx.Job(t, xs, 0n, own, c, es, ys, ss, ck), r, v, Nx.Job(t, xs, 0n, own, e, Add(es, ds), ys, ss, ck), q, z):
  match k:
    case Tuple{Tuple{eb, ep}, Tuple{ei, lo}}:
      +a = {Nx.Job(t, xs, 0n, own, c, es, ys, ss, ck) : S.All}
      +m = {Nx.Job(t, xs, 0n, own, e, es, ys, ss, ck) : S.All}
      +b = {Nx.Job(t, xs, 0n, own, e, Add(es, ds), ys, ss, ck) : S.All}
      +bl = {N.Prog.blocks(g) : S.Blocks()}
      +two = {N.Prog.two(g) : Nat}
      +hs = {W.Had(a, W.Lost(a, v)) : W.Nats()}
      +hs1 = {W.Had(b, W.Lost(b, z)) : W.Nats()}
      +ta = {Nx.Runs(0n, own, c, es) : S.Task}
      +tb = {Nx.Runs(0n, own, e, Add(es, ds)) : S.Task}
      +gr = {trans(hs, W.Had(m, W.Lost(m, v)), hs1, Nx.grown(Con{t, xs}, 0n, own, c, e, es, ys, ss, ck, v), had(Con{t, xs}, 0n, own, e, es, ds, ys, ss, ck, v, z, lo)) : St.Grown(hs, hs1)}
      +tw = {task(bl, 0n, own, c, e, es, Add(es, ds), n, hs, hs1, h) : W.Task.went(bl, hs, hs1, ta, tb, n)}
      +ob = {Nx.lanes.of(b, o) : Nx.Lanes(Con{t, xs}, own, e, Add(es, ds), ys)}
      +oe = {(%lanes.same(Con{t, xs}, 0n, own, e, es, Add(es, ds), ys) : S.Yes(S.Nats.once(_)); ob) : Nx.Lanes(Con{t, xs}, own, e, es, ys)}
      +oa = {(%Nx.lanes.same(Con{t, xs}, 0n, own, c, e, es, ys) : S.Yes(S.Nats.once(_)); oe) : Nx.Lanes(Con{t, xs}, own, c, es, ys)}
      St.forth(g, x, s, r0, e0, w, 0n, a, r, v, b, q, z, St.root.stays(N.All.tasks(a), N.All.tasks(b), bl, hs, hs1, {==}, gr), o, St.changed(xs, ta, tb, ys, n, bl, W.Free(a, W.Lost(a, v)), hs, hs1, tw, gr),
        Sl.lex(W.Before(two, a, v), W.Before(two, b, z), Gc.Alt(W.Ran(0n, a, b), W.Lex(W.Place(two, a, v), W.Place(two, b, z), More(bl, two, a, r, v, b, q, z))), same.before(t, xs, 0n, own, c, e, es, Add(es, ds), ys, ss, ck, two, v, z, eb),
          Inr{Sl.lex(W.Place(two, a, v), W.Place(two, b, z), More(bl, two, a, r, v, b, q, z), same.place(t, xs, 0n, own, c, e, es, Add(es, ds), ys, ss, ck, two, v, z, ep),
            job.more(bl, two, n, t, xs, own, c, e, es, Add(es, ds), ys, ss, ck, r, q, v, z, tw, oa, ob, less(bl, c, e, n, K.p2.fst(How(bl, c, e, n), Gc.And(W.Point.went(own, bl, S.Point.call{c}, S.Point.call{e}, n), W.Task.new(bl, tb)), h)), ei))}))

def after(+t: S.Task, +xs: W.Tasks(), +m: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: Es(), +fs: Es(), +ys: W.Tasks(), +r: Nat, +i: Nat, +j: Nat, ei: {i == j : Nat}) ->
  {[W.Hands(Nx.At(xs, Nx.Runs(1n+m, own, c, es), ys), i), W.Passes(Con{t, Nx.At(xs, Nx.Runs(1n+m, own, c, es), ys)}), r] == [W.Hands(Nx.At(xs, Nx.Runs(1n+m, own, e, fs), ys), j), W.Passes(Con{t, Nx.At(xs, Nx.Runs(1n+m, own, e, fs), ys)}), r] : W.Nats()}:
  +ua = {Nx.At(xs, Nx.Runs(1n+m, own, c, es), ys) : W.Tasks()}
  +um = {Nx.At(xs, Nx.Runs(1n+m, own, e, es), ys) : W.Tasks()}
  +ub = {Nx.At(xs, Nx.Runs(1n+m, own, e, fs), ys) : W.Tasks()}
  %ei : {[W.Hands(ua, i), W.Passes(Con{t, ua}), r] == [W.Hands(ub, _), W.Passes(Con{t, ub}), r] : W.Nats()}
  Nx.pair.eq(W.Hands(ua, i), W.Passes(Con{t, ua}), W.Hands(ub, i), W.Passes(Con{t, ub}), r,
    Equal.trans(Nat, W.Hands(ua, i), W.Hands(um, i), W.Hands(ub, i), K.p2.fst({W.Hands(ua, i) == W.Hands(um, i) : Nat}, {W.Passes(ua) == W.Passes(um) : Nat}, Nx.far(xs, m, own, c, e, es, ys, i)),
      K.p2.fst({W.Hands(um, i) == W.Hands(ub, i) : Nat}, {W.Passes(um) == W.Passes(ub) : Nat}, hands(xs, 1n+m, own, e, es, fs, ys, i))),
    Equal.trans(Nat, W.Passes(Con{t, ua}), W.Passes(Con{t, um}), W.Passes(Con{t, ub}), K.p2.snd({W.Hands(Con{t, ua}, i) == W.Hands(Con{t, um}, i) : Nat}, {W.Passes(Con{t, ua}) == W.Passes(Con{t, um}) : Nat}, Nx.far(Con{t, xs}, m, own, c, e, es, ys, i)),
      K.p2.snd({W.Hands(Con{t, um}, i) == W.Hands(Con{t, ub}, i) : Nat}, {W.Passes(Con{t, um}) == W.Passes(Con{t, ub}) : Nat}, hands(Con{t, xs}, 1n+m, own, e, es, fs, ys, i))))

def other(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +w: Nat, +n: Nat, +l: Nat, +t: S.Task, +xs: W.Tasks(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: Es(), +ds: Es(), +ys: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +r: Nat, +v: Mm.Buffers, +z: Mm.Buffers,
  o: S.All.once(Nx.Job(t, xs, 1n+l, own, e, Add(es, ds), ys, ss, ck)), +h: Did(N.Prog.blocks(g), 1n+l, own, c, e, Add(es, ds), n), k: Words(N.Prog.two(g), Nx.Job(t, xs, 1n+l, own, e, es, ys, ss, ck), v, z)) ->
  W.Went(N.Turn{g, x, s, r0, e0, w}, 1n+l, Nx.Job(t, xs, 1n+l, own, c, es, ys, ss, ck), r, v, Nx.Job(t, xs, 1n+l, own, e, Add(es, ds), ys, ss, ck), r, z):
  match k:
    case Tuple{Tuple{eb, ep}, Tuple{ei, lo}}:
      +a = {Nx.Job(t, xs, 1n+l, own, c, es, ys, ss, ck) : S.All}
      +m = {Nx.Job(t, xs, 1n+l, own, e, es, ys, ss, ck) : S.All}
      +b = {Nx.Job(t, xs, 1n+l, own, e, Add(es, ds), ys, ss, ck) : S.All}
      +bl = {N.Prog.blocks(g) : S.Blocks()}
      +two = {N.Prog.two(g) : Nat}
      +hs = {W.Had(a, W.Lost(a, v)) : W.Nats()}
      +hs1 = {W.Had(b, W.Lost(b, z)) : W.Nats()}
      +ta = {Nx.Runs(1n+l, own, c, es) : S.Task}
      +tb = {Nx.Runs(1n+l, own, e, Add(es, ds)) : S.Task}
      +gr = {trans(hs, W.Had(m, W.Lost(m, v)), hs1, Nx.grown(Con{t, xs}, 1n+l, own, c, e, es, ys, ss, ck, v), had(Con{t, xs}, 1n+l, own, e, es, ds, ys, ss, ck, v, z, lo)) : St.Grown(hs, hs1)}
      St.quiet(g, x, s, r0, e0, w, l, a, r, v, b, z, {==}, gr, o, St.changed(xs, ta, tb, ys, n, bl, W.Free(a, W.Lost(a, v)), hs, hs1, task(bl, 1n+l, own, c, e, es, Add(es, ds), n, hs, hs1, h), gr),
        same.before(t, xs, 1n+l, own, c, e, es, Add(es, ds), ys, ss, ck, two, v, z, eb), same.place(t, xs, 1n+l, own, c, e, es, Add(es, ds), ys, ss, ck, two, v, z, ep),
        after(t, xs, l, own, c, e, es, Add(es, ds), ys, r, W.At(two, v, G.At.idle()), W.At(two, z, G.At.idle()), ei))

# of any lane
def root.of(own: Maybe<&2, S.Own>, l: Nat, +g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +w: Nat, +n: Nat, +c: Ss.Call, +e: Ss.Call, +es: Es(), +ds: Es(), +ys: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +r: Nat, +q: Nat, +v: Mm.Buffers, +z: Mm.Buffers, +o: S.All.once(Nx.All(Nil{}, Nx.Runs(l, own, e, Add(es, ds)), ys, ss, ck)),
  h: Did(N.Prog.blocks(g), l, own, c, e, Add(es, ds), n), k: Words(N.Prog.two(g), Nx.All(Nil{}, Nx.Runs(l, own, e, es), ys, ss, ck), v, z)) -> W.Went(N.Turn{g, x, s, r0, e0, w}, l, Nx.All(Nil{}, Nx.Runs(l, own, c, es), ys, ss, ck), r, v, Nx.All(Nil{}, Nx.Runs(l, own, e, Add(es, ds)), ys, ss, ck), q, z):
  match own l:
    case None{} 0n:
      main(g, x, s, r0, e0, w, n, c, e, es, ds, ys, ss, ck, r, q, v, z, o, h, k)
    case None{} 1n+(+m):
      K.zero.succ(W.Went(N.Turn{g, x, s, r0, e0, w}, 1n+m, Nx.All(Nil{}, Nx.Runs(1n+m, None{}, c, es), ys, ss, ck), r, v, Nx.All(Nil{}, Nx.Runs(1n+m, None{}, e, Add(es, ds)), ys, ss, ck), q, z), m, Equal.sym(Nat, 1n+m, 0n, Sl.lead(Nx.All(Nil{}, Nx.Runs(1n+m, None{}, e, Add(es, ds)), ys, ss, ck), o)))
    case Some{+y} +l0:
      Empty.absurd(W.Went(N.Turn{g, x, s, r0, e0, w}, l0, Nx.All(Nil{}, Nx.Runs(l0, Some{y}, c, es), ys, ss, ck), r, v, Nx.All(Nil{}, Nx.Runs(l0, Some{y}, e, Add(es, ds)), ys, ss, ck), q, z), Sl.lead(Nx.All(Nil{}, Nx.Runs(l0, Some{y}, e, Add(es, ds)), ys, ss, ck), o))

def job.of(l: Nat, +g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +w: Nat, +n: Nat, +t: S.Task, +xs: W.Tasks(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: Es(), +ds: Es(), +ys: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +r: Nat, +q: Nat, +v: Mm.Buffers, +z: Mm.Buffers, o: S.All.once(Nx.Job(t, xs, l, own, e, Add(es, ds), ys, ss, ck)),
  h: Did(N.Prog.blocks(g), l, own, c, e, Add(es, ds), n), k: Words(N.Prog.two(g), Nx.Job(t, xs, l, own, e, es, ys, ss, ck), v, z), j: Gc.Alt({l == 0n : Nat}, {r == q : Nat})) ->
  W.Went(N.Turn{g, x, s, r0, e0, w}, l, Nx.Job(t, xs, l, own, c, es, ys, ss, ck), r, v, Nx.Job(t, xs, l, own, e, Add(es, ds), ys, ss, ck), q, z):
  match l j:
    case 0n _:
      first(g, x, s, r0, e0, w, n, t, xs, own, c, e, es, ds, ys, ss, ck, r, q, v, z, o, h, k)
    case 1n+(+m) Inl{a}:
      K.zero.succ(W.Went(N.Turn{g, x, s, r0, e0, w}, 1n+m, Nx.Job(t, xs, 1n+m, own, c, es, ys, ss, ck), r, v, Nx.Job(t, xs, 1n+m, own, e, Add(es, ds), ys, ss, ck), q, z), m, Equal.sym(Nat, 1n+m, 0n, a))
    case 1n+(+m) Inr{a}:
      %a : W.Went(N.Turn{g, x, s, r0, e0, w}, 1n+m, Nx.Job(t, xs, 1n+m, own, c, es, ys, ss, ck), r, v, Nx.Job(t, xs, 1n+m, own, e, Add(es, ds), ys, ss, ck), _, z)
      other(g, x, s, r0, e0, w, n, m, t, xs, own, c, e, es, ds, ys, ss, ck, r, v, z, o, h, k)

# LEMMA: the task did n steps, and has the offers ds too
def step(xs: W.Tasks(), +g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +w: Nat, +l: Nat, +n: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: Es(), +ds: Es(), +ys: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +r: Nat, +q: Nat, +v: Mm.Buffers, +z: Mm.Buffers,
  +o: S.All.once(Nx.All(xs, Nx.Runs(l, own, e, Add(es, ds)), ys, ss, ck)), h: Did(N.Prog.blocks(g), l, own, c, e, Add(es, ds), n), k: Words(N.Prog.two(g), Nx.All(xs, Nx.Runs(l, own, e, es), ys, ss, ck), v, z), j: Gc.Alt({l == 0n : Nat}, {r == q : Nat})) ->
  W.Went(N.Turn{g, x, s, r0, e0, w}, l, Nx.All(xs, Nx.Runs(l, own, c, es), ys, ss, ck), r, v, Nx.All(xs, Nx.Runs(l, own, e, Add(es, ds)), ys, ss, ck), q, z):
  match xs:
    case Nil{}:
      root.of(own, l, g, x, s, r0, e0, w, n, c, e, es, ds, ys, ss, ck, r, q, v, z, o, h, k)
    case Con{+t, +rest}:
      job.of(l, g, x, s, r0, e0, w, n, t, rest, own, c, e, es, ds, ys, ss, ck, r, q, v, z, o, h, k, j)

# THE OFFERS OF THE LANE
# ----------------------

def more.lanes.if(b: Bool, +own: Maybe<&2, S.Own>, +h: S.Hand, +p: S.Point, +es: Es(), +rest: W.Tasks(), +l: Nat, +ds: Es(), e: {S.Tasks.lanes(Gw.Tasks.more(rest, l, ds)) == S.Tasks.lanes(rest) : W.Nats()}) ->
  {S.Tasks.lanes(Bool.pick(W.Tasks(), b, Con{S.Task{own, h, p, Add(es, ds)}, rest}, Con{S.Task{own, h, p, es}, Gw.Tasks.more(rest, l, ds)})) == S.Tasks.lanes(Con{S.Task{own, h, p, es}, rest}) : W.Nats()}:
  match b:
    case True{}:
      {==}
    case False{}:
      Equal.cong(W.Nats(), W.Nats(), z => List.append(&2, Nat, S.Hand.lane(h), z), S.Tasks.lanes(Gw.Tasks.more(rest, l, ds)), S.Tasks.lanes(rest), e)

def more.lanes(ts: W.Tasks(), +l: Nat, +ds: Es()) -> {S.Tasks.lanes(Gw.Tasks.more(ts, l, ds)) == S.Tasks.lanes(ts) : W.Nats()}:
  match ts:
    case Nil{}:
      {==}
    case Con{S.Task{+own, +h, +p, +es}, +rest}:
      more.lanes.if(Gw.Task.runs(S.Task{own, h, p, es}, l), own, h, p, es, rest, l, ds, more.lanes(rest, l, ds))

# the lane l has a task behind these
def has(xs: W.Tasks(), +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: Es(), +ys: W.Tasks()) -> {S.Nats.has(S.Tasks.lanes(Nx.At(xs, Nx.Runs(l, own, e, es), ys)), l) == True{} : Bool}:
  match xs:
    case Nil{}:
      %Equal.sym(Bool, Nat.is_eq(l, l), True{}, K.eq.refl(l)) : {Bool.or(_, S.Nats.has(S.Tasks.lanes(ys), l)) == True{} : Bool}
      {==}
    case Con{S.Task{_, S.Hand.runs{+m}, _, _}, +rest}:
      Nx.lane.has(Nat.is_eq(l, m), S.Nats.has(S.Tasks.lanes(Nx.At(rest, Nx.Runs(l, own, e, es), ys)), l), has(rest, l, own, e, es, ys))
    case Con{S.Task{_, S.Hand.leaves{+m}, _, _}, +rest}:
      Nx.lane.has(Nat.is_eq(l, m), S.Nats.has(S.Tasks.lanes(Nx.At(rest, Nx.Runs(l, own, e, es), ys)), l), has(rest, l, own, e, es, ys))
    case Con{S.Task{_, S.Hand.left{}, _, _}, +rest}:
      has(rest, l, own, e, es, ys)
    case Con{S.Task{_, S.Hand.parks{}, _, _}, +rest}:
      has(rest, l, own, e, es, ys)

def other.if(b: Bool, +m: Nat, +l: Nat, +ls: W.Nats(), +z: {Nat.is_eq(m, l) == b : Bool}, +h: {S.Nats.has(ls, l) == True{} : Bool}, +o: S.Yes(Bool.not(S.Nats.has(ls, m)) && S.Nats.once(ls))) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, (%h : {Bool.not(_) == True{} : Bool}; (%K.eq.nat(m, l, z) : {Bool.not(S.Nats.has(ls, _)) == True{} : Bool}; K.and.l(Bool.not(S.Nats.has(ls, m)), S.Nats.once(ls), o))))
    case False{}:
      {==}

# so a task before it is of another lane
def other.task(t: S.Task, +l: Nat, +rest: W.Tasks(), h: {S.Nats.has(S.Tasks.lanes(rest), l) == True{} : Bool}, o: S.Yes(S.Nats.once(S.Tasks.lanes(Con{t, rest})))) -> {Gw.Task.runs(t, l) == False{} : Bool}:
  match t:
    case S.Task{_, S.Hand.runs{+m}, _, _}:
      other.if(Nat.is_eq(m, l), m, l, S.Tasks.lanes(rest), {==}, h, o)
    case S.Task{_, S.Hand.leaves{_}, _, _}:
      {==}
    case S.Task{_, S.Hand.left{}, _, _}:
      {==}
    case S.Task{_, S.Hand.parks{}, _, _}:
      {==}

def Once(+xs: W.Tasks(), +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: Es(), +ys: W.Tasks()) -> Data:
  S.Yes(S.Nats.once(S.Tasks.lanes(Nx.At(xs, Nx.Runs(l, own, e, es), ys))))

# FACT: the task of the lane has them
def more.at(xs: W.Tasks(), +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: Es(), +ds: Es(), +ys: W.Tasks(), +o: Once(xs, l, own, e, es, ys)) -> {Gw.Tasks.more(Nx.At(xs, Nx.Runs(l, own, e, es), ys), l, ds) == Nx.At(xs, Nx.Runs(l, own, e, Add(es, ds)), ys) : W.Tasks()}:
  match xs:
    case Nil{}:
      %Equal.sym(Bool, Nat.is_eq(l, l), True{}, K.eq.refl(l)) : {Bool.pick(W.Tasks(), _, Con{Nx.Runs(l, own, e, Add(es, ds)), ys}, Con{Nx.Runs(l, own, e, es), Gw.Tasks.more(ys, l, ds)}) == Con{Nx.Runs(l, own, e, Add(es, ds)), ys} : W.Tasks()}
      {==}
    case Con{+t, +rest}:
      +ts = {Nx.At(rest, Nx.Runs(l, own, e, es), ys) : W.Tasks()}
      %Equal.sym(Bool, Gw.Task.runs(t, l), False{}, other.task(t, l, ts, has(rest, l, own, e, es, ys), o)) : {Bool.pick(W.Tasks(), _, Con{Gw.Task.more(t, ds), ts}, Con{t, Gw.Tasks.more(ts, l, ds)}) == Con{t, Nx.At(rest, Nx.Runs(l, own, e, Add(es, ds)), ys)} : W.Tasks()}
      Equal.cong(W.Tasks(), W.Tasks(), q => Con{t, q}, Gw.Tasks.more(ts, l, ds), Nx.At(rest, Nx.Runs(l, own, e, Add(es, ds)), ys), more.at(rest, l, own, e, es, ds, ys, Nx.lanes.rest(t, ts, o)))

# and what is said of its offers is said of this task
def fit.at(xs: W.Tasks(), +bl: S.Blocks(), +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +fs: Es(), +ys: W.Tasks(), +o: Once(xs, l, own, e, fs, ys), h: Gw.Tasks.fit(Nx.At(xs, Nx.Runs(l, own, e, fs), ys), bl, l)) -> Gw.Task.fits(bl, Nx.Runs(l, own, e, fs)):
  match xs:
    case Nil{}:
      (%K.eq.refl(l) : Bool.pick(Data, _, Gw.Task.fits(bl, Nx.Runs(l, own, e, fs)), Gw.Tasks.fit(ys, bl, l)); h)
    case Con{+t, +rest}:
      +ts = {Nx.At(rest, Nx.Runs(l, own, e, fs), ys) : W.Tasks()}
      fit.at(rest, bl, l, own, e, fs, ys, Nx.lanes.rest(t, ts, o), (%other.task(t, l, ts, has(rest, l, own, e, fs, ys), o) : Bool.pick(Data, _, Gw.Task.fits(bl, t), Gw.Tasks.fit(ts, bl, l)); h))

def idle(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, h: Sl.Same(two, v, u)) -> Gw.Num(two, v, u, G.At.idle()):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{i, _}}}}:
      Sl.num(two, v, u, G.At.idle(), i)

def ground(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, h: Sl.Same(two, v, u)) -> Gw.Num(two, v, u, G.At.ground()):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, g}}}}:
      Sl.num(two, v, u, G.At.ground(), g)

# WHAT THE LANE DID, WITH MORE OFFERS
# -----------------------------------

# the task went on, and is at the call e
def Stepped(+bl: S.Blocks(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +n: Nat) -> Data:
  Gc.And(How(bl, c, e, n), Gc.And(W.Point.went(own, bl, S.Point.call{c}, S.Point.call{e}, n), W.Point.begun(own, S.Point.call{e})))

def stepped(+bl: S.Blocks(), +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +fs: Es(), +n: Nat, h: Stepped(bl, own, c, e, n), k: Gw.Task.fits(bl, Nx.Runs(l, own, e, fs))) -> Did(bl, l, own, c, e, fs, n):
  match h k:
    case Tuple{d, Tuple{p, b}} Tuple{m, o}:
      (d, (p, (b, (m, o))))

# the turn left all that counts (Same of ./lanes_went_still.bend) from v to u
def words(+two: Nat, +b: S.All, +v: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +m: Sl.Same(two, v, u), sh: Sl.Keeps(two, v, u, G.At.short()), k: Gw.Kept(two, b, u, z)) -> Words(two, b, v, z):
  match k:
    case Tuple{+c, lo}:
      ((Equal.trans(W.Nats(), W.Before(two, b, v), W.Before(two, b, u), W.Before(two, b, z), Sl.before(two, b, v, u, m), counts.before(two, b, u, z, c)),
        Equal.trans(W.Nats(), W.Place(two, b, v), W.Place(two, b, u), W.Place(two, b, z), Sl.place(two, b, v, u, Sl.mode(two, v, u, m), Sl.num(two, v, u, G.At.short(), sh)), counts.place(two, b, u, z, c))),
        (Equal.trans(Nat, W.At(two, v, G.At.idle()), W.At(two, u, G.At.idle()), W.At(two, z, G.At.idle()), idle(two, v, u, m), counts.idle(two, u, z, c)),
          (%Equal.sym(W.Nats(), W.Lost(b, v), W.Lost(b, u), Sl.lost(b, v, u, Sl.first(two, v, u, m))) : St.Grown(_, W.Lost(b, z)); lo)))

def stands(+two: Nat, +ck: Maybe<&2, Ss.Call>, +v: Mm.Buffers, +z: Mm.Buffers, e: Gw.Num(two, v, z, G.At.ground()), h: Nx.Stands(two, ck, v)) -> Nx.Stands(two, ck, z):
  match h:
    case Inl{b}:
      Inl{(%e : {Nat.is_eq(_, U32.to_nat(0)) == False{} : Bool}; b)}
    case Inr{c}:
      Inr{c}

def kept.ground(+two: Nat, +b: S.All, +u: Mm.Buffers, +z: Mm.Buffers, k: Gw.Kept(two, b, u, z)) -> Gw.Num(two, u, z, G.At.ground()):
  match k:
    case Tuple{c, _}:
      counts.ground(two, u, z, c)

# the offers in the place of the task
def next.at(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +w: Nat, +l: Nat, +n: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: Es(), +ds: Es(), +xs: W.Tasks(), +ys: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +r: Nat, +q: Nat, +v: Mm.Buffers, +z: Mm.Buffers,
  +o: S.All.once(Nx.All(xs, Nx.Runs(l, own, e, Add(es, ds)), ys, ss, ck)), +fi: Gw.Tasks.fit(Nx.At(xs, Nx.Runs(l, own, e, Add(es, ds)), ys), N.Prog.blocks(g), l), h: Stepped(N.Prog.blocks(g), own, c, e, n), j: Gc.Alt({l == 0n : Nat}, {r == q : Nat}), k: Words(N.Prog.two(g), Nx.All(xs, Nx.Runs(l, own, e, es), ys, ss, ck), v, z), st: Nx.Stands(N.Prog.two(g), ck, z)) ->
  W.Went(N.Turn{g, x, s, r0, e0, w}, l, Nx.All(xs, Nx.Runs(l, own, c, es), ys, ss, ck), r, v, W.Seen(N.Prog.two(g), Nx.All(xs, Nx.Runs(l, own, e, Add(es, ds)), ys, ss, ck), z), q, z):
  +b = {Nx.All(xs, Nx.Runs(l, own, e, Add(es, ds)), ys, ss, ck) : S.All}
  %Equal.sym(S.All, W.Seen(N.Prog.two(g), b, z), b, Nx.seen(N.Prog.two(g), Nx.At(xs, Nx.Runs(l, own, e, Add(es, ds)), ys), ss, ck, z, st)) : W.Went(N.Turn{g, x, s, r0, e0, w}, l, Nx.All(xs, Nx.Runs(l, own, c, es), ys, ss, ck), r, v, _, q, z)
  step(xs, g, x, s, r0, e0, w, l, n, own, c, e, es, ds, ys, ss, ck, r, q, v, z, o, stepped(N.Prog.blocks(g), l, own, c, e, Add(es, ds), n, h, fit.at(xs, N.Prog.blocks(g), l, own, e, Add(es, ds), ys, Nx.lanes.of(b, o), fi)), k, j)

# the lanes of the state with more offers are those of the state
def once.lanes(+xs: W.Tasks(), +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: Es(), +ds: Es(), +ys: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, o: S.All.once(Gw.All.more(Nx.All(xs, Nx.Runs(l, own, e, es), ys, ss, ck), l, ds))) -> Once(xs, l, own, e, es, ys):
  %more.lanes(Nx.At(xs, Nx.Runs(l, own, e, es), ys), l, ds) : S.Yes(S.Nats.once(_))
  Nx.lanes.of(Gw.All.more(Nx.All(xs, Nx.Runs(l, own, e, es), ys, ss, ck), l, ds), o)

# LEMMA. v: the words that the lane would save before the turn, u: those that it saves behind the jump
def next(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +w: Nat, +l: Nat, +n: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: Es(), +xs: W.Tasks(), +ys: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +r: Nat, +q: Nat, +v: Mm.Buffers, +u: Mm.Buffers,
  +h: Stepped(N.Prog.blocks(g), own, c, e, n), +j: Gc.Alt({l == 0n : Nat}, {r == q : Nat}), +m: Sl.Same(N.Prog.two(g), v, u), +sh: Sl.Keeps(N.Prog.two(g), v, u, G.At.short()), +st: Nx.Stands(N.Prog.two(g), ck, v)) ->
  Gw.Grown(N.Turn{g, x, s, r0, e0, w}, l, Nx.All(xs, Nx.Runs(l, own, c, es), ys, ss, ck), r, v, Nx.All(xs, Nx.Runs(l, own, e, es), ys, ss, ck), q, u):
  ds => z => fi => o => k =>
    +two = {N.Prog.two(g) : Nat}
    +k1 = {k : Gw.Kept(two, Nx.All(xs, Nx.Runs(l, own, e, es), ys, ss, ck), u, z)}
    +o1 = {o : S.All.once(Gw.All.more(Nx.All(xs, Nx.Runs(l, own, e, es), ys, ss, ck), l, ds))}
    +eq = {more.at(xs, l, own, e, es, ds, ys, once.lanes(xs, l, own, e, es, ds, ys, ss, ck, o1)) : {Gw.Tasks.more(Nx.At(xs, Nx.Runs(l, own, e, es), ys), l, ds) == Nx.At(xs, Nx.Runs(l, own, e, Add(es, ds)), ys) : W.Tasks()}}
    %Equal.sym(W.Tasks(), Gw.Tasks.more(Nx.At(xs, Nx.Runs(l, own, e, es), ys), l, ds), Nx.At(xs, Nx.Runs(l, own, e, Add(es, ds)), ys), eq) : W.Went(N.Turn{g, x, s, r0, e0, w}, l, Nx.All(xs, Nx.Runs(l, own, c, es), ys, ss, ck), r, v, W.Seen(two, S.All{_, ss, ck}, z), q, z)
    next.at(g, x, s, r0, e0, w, l, n, own, c, e, es, ds, xs, ys, ss, ck, r, q, v, z, (%eq : S.All.once(S.All{_, ss, ck}); o1), (%eq : Gw.Tasks.fit(_, N.Prog.blocks(g), l); fi), h, j,
      words(two, Nx.All(xs, Nx.Runs(l, own, e, es), ys, ss, ck), v, u, z, m, sh, k1), stands(two, ck, v, z, Equal.trans(Nat, W.At(two, v, G.At.ground()), W.At(two, u, G.At.ground()), W.At(two, z, G.At.ground()), ground(two, v, u, m), kept.ground(two, Nx.All(xs, Nx.Runs(l, own, e, es), ys, ss, ck), u, z, k1)), st))

# LEMMA: behind what the lane did before, which is progress only if it is the first one
def first.any(l: Nat, p: Bool, +t: N.Turn, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, +c: S.All, +i: Nat, +v: Mm.Buffers, e: Gc.Alt({l == 0n : Nat}, {p == False{} : Bool}), h: W.Moved(p, t, a, r, bs, b, q, u), k: W.Went(t, l, b, q, u, c, i, v)) -> W.Went(t, l, a, r, bs, c, i, v):
  match l p e:
    case 0n True{} _:
      W.after(True{}, True{}, t, a, r, bs, b, q, u, c, i, v, h, k)
    case 0n False{} _:
      W.after(False{}, True{}, t, a, r, bs, b, q, u, c, i, v, h, k)
    case 1n+_ False{} _:
      W.after(False{}, False{}, t, a, r, bs, b, q, u, c, i, v, h, k)
    case 1n+(+m) True{} Inl{z}:
      K.zero.succ(W.Went(t, 1n+m, a, r, bs, c, i, v), m, Equal.sym(Nat, 1n+m, 0n, z))
    case 1n+(+m) True{} Inr{z}:
      K.ft(W.Went(t, 1n+m, a, r, bs, c, i, v), z)

def behind(+p: Bool, +l: Nat, t: N.Turn, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, +c: S.All, +i: Nat, +v: Mm.Buffers, +e: Gc.Alt({l == 0n : Nat}, {p == False{} : Bool}), +h: W.Moved(p, t, a, r, bs, b, q, u), k: Gw.Grown(t, l, b, q, u, c, i, v)) -> Gw.Grown(t, l, a, r, bs, c, i, v):
  match t:
    case N.Turn{+g, +x, +s, +r0, +e0, +w}:
      ds => z => fi => o => ke => first.any(l, p, N.Turn{g, x, s, r0, e0, w}, a, r, bs, b, q, u, W.Seen(N.Prog.two(g), Gw.All.more(c, l, ds), z), i, z, e, h, k(ds)(z)(fi)(o)(ke))

# LEMMA: the first lane went back to the checkpoint c
def gone.step(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +w: Nat, +c: Ss.Call, +q: Nat, +u: Mm.Buffers, +z: Mm.Buffers, +k: Gw.Counts(N.Prog.two(g), u, z)) -> W.Went(N.Turn{g, x, s, r0, e0, w}, 1n, N.Alone(c, None{}), q, u, N.Alone(c, None{}), q, z):
  +a = {N.Alone(c, None{}) : S.All}
  +two = {N.Prog.two(g) : Nat}
  St.quiet(g, x, s, r0, e0, w, 0n, a, q, u, a, z, {==}, Unit{}, ({==}, (Unit{}, ({==}, ({==}, {==})))), Unit{}, counts.before(two, a, u, z, k), counts.place(two, a, u, z, k),
    Equal.cong(Nat, W.Nats(), i => Sl.After(a, q, i), W.At(two, u, G.At.idle()), W.At(two, z, G.At.idle()), counts.idle(two, u, z, k)))

def gone(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +w: Nat, +l: Nat, +a: S.All, +r: Nat, +bs: Mm.Buffers, +ts: W.Tasks(), +ss: List<&2, S.Said>, +c: Ss.Call, +q: Nat, +u: Mm.Buffers, +gd: {W.At.is(N.Prog.two(g), u, G.At.ground(), 0) == True{} : Bool}, +h: W.Went(N.Turn{g, x, s, r0, e0, w}, l, a, r, bs, N.Alone(c, None{}), q, u)) ->
  Gw.Grown(N.Turn{g, x, s, r0, e0, w}, l, a, r, bs, S.All{ts, ss, Some{c}}, q, u):
  ds => z => _ => _ => k =>
    +two = {N.Prog.two(g) : Nat}
    +k1 = {k : Gw.Kept(two, S.All{ts, ss, Some{c}}, u, z)}
    +b = {Gw.All.more(S.All{ts, ss, Some{c}}, l, ds) : S.All}
    %Equal.sym(S.All, W.Seen(two, b, z), S.All.back(b), En.back(two, b, z, (%kept.ground(two, S.All{ts, ss, Some{c}}, u, z, k1) : {Nat.is_eq(_, U32.to_nat(0)) == True{} : Bool}; gd))) : W.Went(N.Turn{g, x, s, r0, e0, w}, l, a, r, bs, _, q, z)
    Sl.then.quiet(l, N.Turn{g, x, s, r0, e0, w}, a, r, bs, N.Alone(c, None{}), q, u, z, h, gone.step(g, x, s, r0, e0, w, c, q, u, z, K.p2.fst(Gw.Counts(two, u, z), St.Grown(W.Lost(S.All{ts, ss, Some{c}}, u), W.Lost(S.All{ts, ss, Some{c}}, z)), k1)))
