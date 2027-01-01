# A lane gives offers away: what counts stays
# ===========================================
#
# FACT gave: from a state to the one after Gv.All.give of ./lanes_give.bend is a step without progress (./lanes_went.bend), with the same memory. An offer that is given is free no more, and all else is as it was.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as Gr
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_went.bend as W
import ./lanes_went_steps.bend as St
import ./lanes_give.bend as Gv
import ./lanes_went_still.bend as Sl

# The offers
# ----------

def in.con(b: Bool, +xs: W.Names(), +ys: W.Names(), +y: S.Named, h: W.All.in(ys, xs)) -> W.All.in(ys, Bool.pick(W.Names(), b, xs, Con{y, xs})):
  match b:
    case True{}:
      h
    case False{}:
      St.in.up(xs, ys, y, h)

def free(g: Nat, es: List<&2, S.Entry>, +had: W.Nats()) -> W.All.in(W.Entries.free(Gv.Give(g, es), had), W.Entries.free(es, had)):
  match g es:
    case 0n +es0:
      St.entries.free(es0, had, had, Sl.grown.all(had))
    case 1n+_ Nil{}:
      Unit{}
    case 1n+(+k) Con{S.Entry{+id, +o, S.Phase.open{}, +fs}, +rest}:
      in.con(S.Nats.has(had, id), W.Entries.free(rest, had), W.Entries.free(Gv.Give(k, rest), had), S.Named{id, o}, free(k, rest, had))
    case 1n+(+k) Con{S.Entry{+id, +o, S.Phase.given{}, +fs}, +rest}:
      free(1n+k, rest, had)
    case 1n+(+k) Con{S.Entry{+id, +o, S.Phase.self{+r}, +fs}, +rest}:
      free(1n+k, rest, had)
    case 1n+(+k) Con{S.Entry.closed{+f, +fs}, +rest}:
      free(1n+k, rest, had)

def free.if(b: Bool, +g: Nat, +es: List<&2, S.Entry>, +had: W.Nats()) -> W.All.in(W.Entries.free(Gv.Give.if(b, g, es), had), W.Entries.free(es, had)):
  match b:
    case True{}:
      free(g, es, had)
    case False{}:
      free(0n, es, had)

# The tasks
# ---------

def task(u: S.Task, +l: Nat, +g: Nat, +bl: S.Blocks(), +had: W.Nats()) -> W.Task.went(bl, had, had, u, Gv.Task.give(l, g, u), 0n):
  match u:
    case S.Task{+own, S.Hand.runs{+k}, +p, +es}:
      ({==}, (St.point.stays(own, bl, p), Inr{({==}, Inl{(K.le.refl(W.Point.passes(p)), free.if(Nat.is_eq(k, l), g, es, had))})}))
    case S.Task{+own, S.Hand.leaves{+k}, +p, +es}:
      St.stays(S.Task{own, S.Hand.leaves{k}, p, es}, bl, had, had, Sl.grown.all(had))
    case S.Task{+own, S.Hand.left{}, +p, +es}:
      St.stays(S.Task{own, S.Hand.left{}, p, es}, bl, had, had, Sl.grown.all(had))
    case S.Task{+own, S.Hand.parks{}, +p, +es}:
      St.stays(S.Task{own, S.Hand.parks{}, p, es}, bl, had, had, Sl.grown.all(had))

def jobs(us: W.Tasks(), +l: Nat, +g: Nat, +bl: S.Blocks(), +ts: W.Tasks(), +xs: W.Names(), +had: W.Nats(), h: St.Among(us, ts)) -> W.Jobs.went(Gv.Tasks.give(l, g, us), bl, ts, xs, had, had):
  match us h:
    case Nil{} _:
      Unit{}
    case Con{+u, +rest} Tuple{a, r}:
      ((u, (0n, (Inl{a}, task(u, l, g, bl, had)))), jobs(rest, l, g, bl, ts, xs, had, r))

def root(ts: W.Tasks(), +l: Nat, +g: Nat, +bl: S.Blocks(), +had: W.Nats(), h: S.Tasks.lead(ts)) -> W.Root.went(ts, Gv.Tasks.give(l, g, ts), bl, had, had, 0n):
  match ts h:
    case Nil{} h:
      Empty.absurd(W.Root.went(Nil{}, Nil{}, bl, had, had, 0n), h)
    case Con{+t, _} _:
      (Inl{{==}}, task(t, l, g, bl, had))

# The numbers
# -----------

def root.of(ts: W.Tasks(), +l: Nat, +g: Nat, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, -f: S.Point -> Nat) -> {W.Root(S.All{Gv.Tasks.give(l, g, ts), ss, ck}, f) == W.Root(S.All{ts, ss, ck}, f) : Nat}:
  match ts:
    case Nil{}:
      {==}
    case Con{S.Task{_, S.Hand.runs{_}, _, _}, _}:
      {==}
    case Con{S.Task{_, S.Hand.leaves{_}, _, _}, _}:
      {==}
    case Con{S.Task{_, S.Hand.left{}, _, _}, _}:
      {==}
    case Con{S.Task{_, S.Hand.parks{}, _, _}, _}:
      {==}

def again(ck: Maybe<&2, Ss.Call>, +ts: W.Tasks(), +l: Nat, +g: Nat, +ss: List<&2, S.Said>, +off: Bool) -> {W.Again(S.All{Gv.Tasks.give(l, g, ts), ss, ck}, off) == W.Again(S.All{ts, ss, ck}, off) : Nat}:
  match ck:
    case Some{_}:
      {==}
    case None{}:
      Equal.cong(Nat, Nat, x => Bool.pick(Nat, off, 0n, x), W.Root(S.All{Gv.Tasks.give(l, g, ts), ss, None{}}, p => W.Point.live(p)), W.Root(S.All{ts, ss, None{}}, p => W.Point.live(p)), root.of(ts, l, g, ss, None{}, p => W.Point.live(p)))

def hands(ts: W.Tasks(), +l: Nat, +g: Nat, +idle: Nat) -> {W.Hands(Gv.Tasks.give(l, g, ts), idle) == W.Hands(ts, idle) : Nat}:
  match ts:
    case Nil{}:
      {==}
    case Con{S.Task{_, S.Hand.runs{+k}, +p, _}, +rest}:
      Equal.cong(Nat, Nat, x => Bool.pick(Nat, Nat.is_eq(k, 0n), W.Hand.number(S.Hand.runs{k}, W.Point.is_new(p)), x), W.Hands(Gv.Tasks.give(l, g, rest), idle), W.Hands(rest, idle), hands(rest, l, g, idle))
    case Con{S.Task{_, S.Hand.leaves{+k}, +p, _}, +rest}:
      Equal.cong(Nat, Nat, x => Bool.pick(Nat, Nat.is_eq(k, 0n), W.Hand.number(S.Hand.leaves{k}, W.Point.is_new(p)), x), W.Hands(Gv.Tasks.give(l, g, rest), idle), W.Hands(rest, idle), hands(rest, l, g, idle))
    case Con{S.Task{_, S.Hand.left{}, _, _}, +rest}:
      hands(rest, l, g, idle)
    case Con{S.Task{_, S.Hand.parks{}, _, _}, +rest}:
      hands(rest, l, g, idle)

def passes(ts: W.Tasks(), +l: Nat, +g: Nat) -> {W.Passes(Gv.Tasks.give(l, g, ts)) == W.Passes(ts) : Nat}:
  match ts:
    case Nil{}:
      {==}
    case Con{S.Task{_, S.Hand.runs{+k}, +p, _}, +rest}:
      Equal.cong(Nat, Nat, x => Bool.pick(Nat, Nat.is_eq(k, 0n), W.Point.passes(p), x), W.Passes(Gv.Tasks.give(l, g, rest)), W.Passes(rest), passes(rest, l, g))
    case Con{S.Task{_, S.Hand.leaves{+k}, +p, _}, +rest}:
      Equal.cong(Nat, Nat, x => Bool.pick(Nat, Nat.is_eq(k, 0n), W.Point.passes(p), x), W.Passes(Gv.Tasks.give(l, g, rest)), W.Passes(rest), passes(rest, l, g))
    case Con{S.Task{_, S.Hand.left{}, _, _}, +rest}:
      passes(rest, l, g)
    case Con{S.Task{_, S.Hand.parks{}, _, _}, +rest}:
      passes(rest, l, g)

# The step
# --------

def Fore(+ag: Nat, +rt: Nat, +more: W.Nats()) -> W.Nats():
  Con{ag, Con{rt, more}}

def before(+two: Nat, +ts: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +l: Nat, +g: Nat, +bs: Mm.Buffers) -> {W.Before(two, S.All{Gv.Tasks.give(l, g, ts), ss, ck}, bs) == W.Before(two, S.All{ts, ss, ck}, bs) : W.Nats()}:
  +off = {W.At.is(two, bs, Gr.At.mode(), Gr.Mode.off()) : Bool}
  +more = {[Bool.pick(Nat, off, 0n, 1n), W.Room(bs, 1), W.Room(bs, 2), Nat.sub(N.Pages.most(), W.Pages(bs)), Nat.sub(3n, W.At(two, bs, Gr.At.class())), Nat.sub(6n, W.At(two, bs, Gr.At.less()))] : W.Nats()}
  +b = {S.All{Gv.Tasks.give(l, g, ts), ss, ck} : S.All}
  %again(ck, ts, l, g, ss, off) : {W.Before(two, b, bs) == Fore(_, W.Root(S.All{ts, ss, ck}, p => W.Point.live(p)), more) : W.Nats()}
  %root.of(ts, l, g, ss, ck, p => W.Point.live(p)) : {W.Before(two, b, bs) == Fore(W.Again(b, off), _, more) : W.Nats()}
  {==}

def place(+two: Nat, +ts: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +l: Nat, +g: Nat, +bs: Mm.Buffers) -> {W.Place(two, S.All{Gv.Tasks.give(l, g, ts), ss, ck}, bs) == W.Place(two, S.All{ts, ss, ck}, bs) : W.Nats()}:
  +md = {W.Mode(W.At.is(two, bs, Gr.At.last(), 2), W.At(two, bs, Gr.At.mode())) : Nat}
  +sh = {Nat.sub(3n, W.At(two, bs, Gr.At.short())) : Nat}
  %root.of(ts, l, g, ss, ck, p => W.Point.parked(p)) : {W.Place(two, S.All{Gv.Tasks.give(l, g, ts), ss, ck}, bs) == [md, sh, _] : W.Nats()}
  {==}

def hands.rest(ts: W.Tasks(), +l: Nat, +g: Nat, +idle: Nat) -> {W.Hands(S.Tasks.rest(Gv.Tasks.give(l, g, ts)), idle) == W.Hands(S.Tasks.rest(ts), idle) : Nat}:
  match ts:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      hands(rest, l, g, idle)

def after(+two: Nat, +ts: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +l: Nat, +g: Nat, +r: Nat, +bs: Mm.Buffers) -> {W.After(two, S.All{Gv.Tasks.give(l, g, ts), ss, ck}, r, bs) == W.After(two, S.All{ts, ss, ck}, r, bs) : W.Nats()}:
  +i = {W.At(two, bs, Gr.At.idle()) : Nat}
  +b = {S.All{Gv.Tasks.give(l, g, ts), ss, ck} : S.All}
  %hands.rest(ts, l, g, i) : {W.After(two, b, r, bs) == [_, W.Passes(ts), r] : W.Nats()}
  %passes(ts, l, g) : {W.After(two, b, r, bs) == [W.Hands(S.Tasks.rest(Gv.Tasks.give(l, g, ts)), i), _, r] : W.Nats()}
  {==}

def Had.of(+os: W.Nats(), +ids: W.Nats(), +ss: List<&2, S.Said>, +bs: Mm.Buffers) -> W.Nats():
  List.append(&2, Nat, os, List.append(&2, Nat, S.Said.ids(ss), W.Lost.of(ids, bs)))

def had(+ts: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +l: Nat, +g: Nat, +bs: Mm.Buffers) ->
  {W.Had(S.All{Gv.Tasks.give(l, g, ts), ss, ck}, W.Lost(S.All{Gv.Tasks.give(l, g, ts), ss, ck}, bs)) == W.Had(S.All{ts, ss, ck}, W.Lost(S.All{ts, ss, ck}, bs)) : W.Nats()}:
  +b = {S.All{Gv.Tasks.give(l, g, ts), ss, ck} : S.All}
  %Gv.owns(ts, l, g) : {W.Had(b, W.Lost(b, bs)) == Had.of(_, S.Tasks.wants(ts), ss, bs) : W.Nats()}
  %Gv.wants(ts, l, g) : {W.Had(b, W.Lost(b, bs)) == Had.of(S.Tasks.owns(Gv.Tasks.give(l, g, ts)), _, ss, bs) : W.Nats()}
  {==}

def rest(ts: W.Tasks(), +l: Nat, +g: Nat, +bl: S.Blocks(), +xs: W.Names(), +hd: W.Nats()) -> W.Jobs.went(S.Tasks.rest(Gv.Tasks.give(l, g, ts)), bl, S.Tasks.rest(ts), xs, hd, hd):
  match ts:
    case Nil{}:
      Unit{}
    case Con{_, +r}:
      jobs(r, l, g, bl, r, xs, hd, St.among.all(r))

# FACT
def gave(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +w: Nat, +l: Nat, a: S.All, +r: Nat, +bs: Mm.Buffers, +k: Nat, +n: Nat, +o: S.All.once(a)) -> W.Went(N.Turn{g, x, s, r0, e, w}, 1n+l, a, r, bs, Gv.All.give(k, n, a), r, bs):
  match a o:
    case S.All{+ts, +ss, +ck} +o:
      +two = {N.Prog.two(g) : Nat}
      +bl = {N.Prog.blocks(g) : S.Blocks()}
      +a0 = {S.All{ts, ss, ck} : S.All}
      +b = {S.All{Gv.Tasks.give(k, n, ts), ss, ck} : S.All}
      +hd = {W.Had(a0, W.Lost(a0, bs)) : W.Nats()}
      +hb = {W.Had(b, W.Lost(b, bs)) : W.Nats()}
      +eh = {Equal.sym(W.Nats(), hb, hd, had(ts, ss, ck, k, n, bs)) : {hd == hb : W.Nats()}}
      W.one(False{}, N.Turn{g, x, s, r0, e, w}, a0, r, bs, b, r, bs, ((%eh : W.Root.went(ts, Gv.Tasks.give(k, n, ts), bl, hd, _, 0n); root(ts, k, n, bl, hd, Sl.lead(a0, o))),
        ((Gv.once(ts, ss, ck, k, n, o), (%eh : W.Jobs.went(S.Tasks.rest(Gv.Tasks.give(k, n, ts)), bl, S.Tasks.rest(ts), W.Free(a0, W.Lost(a0, bs)), hd, _); rest(ts, k, n, bl, W.Free(a0, W.Lost(a0, bs)), hd))),
          ({==}, (Equal.sym(W.Nats(), W.Before(two, b, bs), W.Before(two, a0, bs), before(two, ts, ss, ck, k, n, bs)), (Equal.sym(W.Nats(), W.Place(two, b, bs), W.Place(two, a0, bs), place(two, ts, ss, ck, k, n, bs)), Equal.sym(W.Nats(), W.After(two, b, r, bs), W.After(two, a0, r, bs), after(two, ts, ss, ck, k, n, r, bs))))))))
