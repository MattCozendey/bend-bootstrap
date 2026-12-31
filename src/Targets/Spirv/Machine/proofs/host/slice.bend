# The resident machine is the model up to its first request
# =========================================================
#
# law.bend speaks of a whole run. A resident machine takes one input and stops at the next request. LEMMA meets: when the model comes from a
# start without requests to c in n steps, the host stops at the first request on the way; or ends as c does; or is still at work.

import Base
import ../../../../shared/outcome.bend as Oc
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/nums.bend as Nu
import ../../../../Pair/Model/host.bend as H
import ../../../Model/impl.bend as Sv
import ../../../Model/host.bend as Sh
import ../../../Model/proofs/open.bend as Op
import ../../../Model/shared/shared/syntax.bend as Sx
import ../../../Model/shared/memory.bend as Mm
import ../../../Model/shared/lane.bend as Ln
import ../../../Model/shared/dispatch.bend as Ds
import ../../../Model/shared/proofs/order.bend as Od
import ../../../Shader/proofs/lane.bend as L
import ../../../Shader/proofs/code.bend as C
import ../../../Shader/proofs/meaning.bend as Me
import ../../../Shader/proofs/shader.bend as S
import ../../impl.bend as Ma
import ../checks.bend as Ck
import ../turn.bend as T
import ../dispatch.bend as D
import ./law.bend as Lw
import ./model.bend as M
import ./serve.bend as Sr
import ./turns.bend as Tu
import ./one.bend as On
import ./run.bend as R
import ./proof.bend as Pr
import ./past.bend as Pa

# A slice of the host
# -------------------

def Slice() -> Data:
  Maybe<&2, H.Pulse<Sh.Spirv.Resident>>

# f steps from n on, with a guard that protects nothing. i: the slot of the machine
def Adv(i: Nat, f: Nat, h: Sv.Spirv.Host, n: Sv.Spirv.Next) -> Slice():
  Sh.Spirv.advance(Op.Open(i), f, Sh.Spirv.Window.local{}, h, n)

def Ends(o: Oc.Outcome) -> Slice():
  Some{Sh.Spirv.closed(o)}

def ended(f: Nat, +i: Nat, +o: Oc.Outcome, +h: Sv.Spirv.Host) -> {Adv(i, f, h, Sv.Spirv.Next.end{o}) == Ends(o) : Slice()}:
  match f:
    case 0n:
      {==}
    case 1n+_:
      {==}

def step.some(+i: Nat, +f: Nat, +h: Sv.Spirv.Host, +x: Sv.Spirv.State) ->
  {Sh.Spirv.guarded(Sh.Spirv.allowed(Op.Open(i), Sh.Spirv.Window.local{}, x), _ => Adv(i, f, h, Sv.Spirv.step(x, h))) == Adv(i, f, h, Sv.Spirv.step(x, h)) : Slice()}:
  %Equal.sym(Bool, Sh.Spirv.allowed(Op.Open(i), Sh.Spirv.Window.local{}, x), True{}, Op.allowed.open(x, i)) : {Sh.Spirv.guarded(_, _ => Adv(i, f, h, Sv.Spirv.step(x, h))) == Adv(i, f, h, Sv.Spirv.step(x, h)) : Slice()}
  {==}

# a step without a request
def step(+i: Nat, +f: Nat, +h: Sv.Spirv.Host, +r: Ds.Run, +c: Ln.Code, +order: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), xs: M.Bytes()) ->
  {Adv(i, 1n+f, h, Sv.Spirv.Next.go{Sv.Spirv.State{r, c, order, ts, gs, xs, Nil{}}}) == Adv(i, f, h, Sv.Spirv.step(Sv.Spirv.State{r, c, order, ts, gs, xs, Nil{}}, h)) : Slice()}:
  match xs:
    case Nil{}:
      step.some(i, f, h, Sv.Spirv.State{r, c, order, ts, gs, Nil{}, Nil{}})
    case Con{+x, +rest}:
      step.some(i, f, h, Sv.Spirv.State{r, c, order, ts, gs, Con{x, rest}, Nil{}})

def begun(+i: Nat, +h: Sv.Spirv.Host, +r: Ds.Run, +c: Ln.Code, +order: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), xs: M.Bytes()) ->
  {Adv(i, 0n, h, Sv.Spirv.Next.go{Sv.Spirv.State{r, c, order, ts, gs, xs, Nil{}}}) == Ends(Oc.Outcome.not_done{}) : Slice()}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def stops(f: Nat, +i: Nat, +h: Sv.Spirv.Host, +r: Ds.Run, +c: Ln.Code, +order: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +q: Pa.Bs()) ->
  {Adv(i, f, h, Sv.Spirv.Next.go{Sv.Spirv.State{r, c, order, ts, gs, Nil{}, [q]}}) == Some{Sh.Spirv.accept(h, r, c, order, ts, gs, q)} : Slice()}:
  match f:
    case 0n:
      {==}
    case 1n+_:
      {==}

def twice(f: Nat, +i: Nat, +h: Sv.Spirv.Host, +r: Ds.Run, +c: Ln.Code, +order: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +q: Pa.Bs(), +q1: Pa.Bs(), +qs: M.Bytes()) ->
  {Adv(i, f, h, Sv.Spirv.Next.go{Sv.Spirv.State{r, c, order, ts, gs, Nil{}, Con{q, Con{q1, qs}}}}) == Ends(Oc.Outcome.unsupported{}) : Slice()}:
  match f:
    case 0n:
      {==}
    case 1n+_:
      {==}

def unread(f: Nat, +i: Nat, +h: Sv.Spirv.Host, +r: Ds.Run, +c: Ln.Code, +order: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +x: Pa.Bs(), +xs: M.Bytes(), +q: Pa.Bs(), +qs: M.Bytes()) ->
  {Adv(i, f, h, Sv.Spirv.Next.go{Sv.Spirv.State{r, c, order, ts, gs, Con{x, xs}, Con{q, qs}}}) == Ends(Oc.Outcome.unsupported{}) : Slice()}:
  match f:
    case 0n:
      {==}
    case 1n+_:
      {==}

# LEMMA: a slice is not done after f steps, or g more give the same
def more.at(+i: Nat, +p: Nat, +g: Nat, +h: Sv.Spirv.Host, +x: Sv.Spirv.State,
  h1: {Adv(i, p, h, Sv.Spirv.step(x, h)) == Ends(Oc.Outcome.not_done{}) : Slice()} | {Adv(i, Nat.add(p, g), h, Sv.Spirv.step(x, h)) == Adv(i, p, h, Sv.Spirv.step(x, h)) : Slice()},
  a: {Adv(i, 1n+p, h, Sv.Spirv.Next.go{x}) == Adv(i, p, h, Sv.Spirv.step(x, h)) : Slice()}, b: {Adv(i, 1n+Nat.add(p, g), h, Sv.Spirv.Next.go{x}) == Adv(i, Nat.add(p, g), h, Sv.Spirv.step(x, h)) : Slice()}) ->
  {Adv(i, 1n+p, h, Sv.Spirv.Next.go{x}) == Ends(Oc.Outcome.not_done{}) : Slice()} | {Adv(i, 1n+Nat.add(p, g), h, Sv.Spirv.Next.go{x}) == Adv(i, 1n+p, h, Sv.Spirv.Next.go{x}) : Slice()}:
  match h1:
    case Inl{e}:
      Inl{Equal.trans(Slice(), Adv(i, 1n+p, h, Sv.Spirv.Next.go{x}), Adv(i, p, h, Sv.Spirv.step(x, h)), Ends(Oc.Outcome.not_done{}), a, e)}
    case Inr{e}:
      Inr{Equal.trans(Slice(), Adv(i, 1n+Nat.add(p, g), h, Sv.Spirv.Next.go{x}), Adv(i, Nat.add(p, g), h, Sv.Spirv.step(x, h)), Adv(i, 1n+p, h, Sv.Spirv.Next.go{x}), b,
        Equal.trans(Slice(), Adv(i, Nat.add(p, g), h, Sv.Spirv.step(x, h)), Adv(i, p, h, Sv.Spirv.step(x, h)), Adv(i, 1n+p, h, Sv.Spirv.Next.go{x}), e,
          Equal.sym(Slice(), Adv(i, 1n+p, h, Sv.Spirv.Next.go{x}), Adv(i, p, h, Sv.Spirv.step(x, h)), a)))}

def more(f: Nat, +i: Nat, +g: Nat, +h: Sv.Spirv.Host, n: Sv.Spirv.Next) ->
  {Adv(i, f, h, n) == Ends(Oc.Outcome.not_done{}) : Slice()} | {Adv(i, Nat.add(f, g), h, n) == Adv(i, f, h, n) : Slice()}:
  match f n:
    case +f1 Sv.Spirv.Next.end{+o}:
      Inr{Equal.trans(Slice(), Adv(i, Nat.add(f1, g), h, Sv.Spirv.Next.end{o}), Ends(o), Adv(i, f1, h, Sv.Spirv.Next.end{o}), ended(Nat.add(f1, g), i, o, h), Equal.sym(Slice(), Adv(i, f1, h, Sv.Spirv.Next.end{o}), Ends(o), ended(f1, i, o, h)))}
    case 0n Sv.Spirv.Next.go{Sv.Spirv.State{+r, +c, +order, +ts, +gs, +xs, Nil{}}}:
      Inl{begun(i, h, r, c, order, ts, gs, xs)}
    case 1n++p Sv.Spirv.Next.go{Sv.Spirv.State{+r, +c, +order, +ts, +gs, +xs, Nil{}}}:
      +x : Sv.Spirv.State = Sv.Spirv.State{r, c, order, ts, gs, xs, Nil{}}
      more.at(i, p, g, h, x, more(p, i, g, h, Sv.Spirv.step(x, h)), step(i, p, h, r, c, order, ts, gs, xs), step(i, Nat.add(p, g), h, r, c, order, ts, gs, xs))
    case 0n Sv.Spirv.Next.go{Sv.Spirv.State{+r, +c, +order, +ts, +gs, Nil{}, Con{+q, Nil{}}}}:
      Inr{stops(g, i, h, r, c, order, ts, gs, q)}
    case 1n++p Sv.Spirv.Next.go{Sv.Spirv.State{+r, +c, +order, +ts, +gs, Nil{}, Con{+q, Nil{}}}}:
      Inr{{==}}
    case 0n Sv.Spirv.Next.go{Sv.Spirv.State{+r, +c, +order, +ts, +gs, Nil{}, Con{+q, Con{+q1, +qs}}}}:
      Inr{twice(g, i, h, r, c, order, ts, gs, q, q1, qs)}
    case 1n++p Sv.Spirv.Next.go{Sv.Spirv.State{+r, +c, +order, +ts, +gs, Nil{}, Con{+q, Con{+q1, +qs}}}}:
      Inr{{==}}
    case 0n Sv.Spirv.Next.go{Sv.Spirv.State{+r, +c, +order, +ts, +gs, Con{+x, +xs}, Con{+q, +qs}}}:
      Inr{unread(g, i, h, r, c, order, ts, gs, x, xs, q, qs)}
    case 1n++p Sv.Spirv.Next.go{Sv.Spirv.State{+r, +c, +order, +ts, +gs, Con{+x, +xs}, Con{+q, +qs}}}:
      Inr{{==}}

# A dispatch
# ----------

def On(+i: Nat, x: Ds.Ran, +c: Ln.Code, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), +h: Sv.Spirv.Host) -> Slice():
  match x:
    case Ds.Ran{r, f, order}:
      Adv(i, f, h, Sv.Spirv.Next.go{Sv.Spirv.State{r, c, order, ts, gs, xs, Nil{}}})

def on.over(f: Nat, +i: Nat, +r: Ds.Run, +c: Ln.Code, +order: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), +h: Sv.Spirv.Host) ->
  {Adv(i, f, h, Sv.Spirv.Next.go{Sv.Spirv.State{r, c, order, ts, gs, xs, Nil{}}}) == On(i, Ds.Run.go.if(f, True{}, r, c, order), c, ts, gs, xs, h) : Slice()}:
  match f:
    case 0n:
      {==}
    case 1n+_:
      {==}

# LEMMA: Ds.Run.go is what the slice does between two dispatches
def on(f: Nat, +i: Nat, r: Ds.Run, +c: Ln.Code, order: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), +h: Sv.Spirv.Host) ->
  {Adv(i, f, h, Sv.Spirv.Next.go{Sv.Spirv.State{r, c, order, ts, gs, xs, Nil{}}}) == On(i, Ds.Run.go(f, r, c, order), c, ts, gs, xs, h) : Slice()}:
  match f r order:
    case +f1 Ds.Run.unsupported{} +order1:
      on.over(f1, i, Ds.Run.unsupported{}, c, order1, ts, gs, xs, h)
    case +f1 Ds.Run.on{Nil{}, +bs} +order1:
      on.over(f1, i, Ds.Run.on{Nil{}, bs}, c, order1, ts, gs, xs, h)
    case 0n Ds.Run.on{Con{+l, +ls}, +bs} +order1:
      {==}
    case 1n++p Ds.Run.on{Con{+l, +ls}, +bs} Nil{}:
      +s = Ds.Run.first(Ds.Run.on{Con{l, ls}, bs}, c)
      Equal.trans(Slice(), Adv(i, 1n+p, h, Sv.Spirv.Next.go{Sv.Spirv.State{Ds.Run.on{Con{l, ls}, bs}, c, Nil{}, ts, gs, xs, Nil{}}}), Adv(i, p, h, Sv.Spirv.Next.go{Sv.Spirv.State{s, c, Nil{}, ts, gs, xs, Nil{}}}),
        On(i, Ds.Run.go(p, s, c, Nil{}), c, ts, gs, xs, h), step(i, p, h, Ds.Run.on{Con{l, ls}, bs}, c, Nil{}, ts, gs, xs), on(p, i, s, c, Nil{}, ts, gs, xs, h))
    case 1n++p Ds.Run.on{Con{+l, +ls}, +bs} Con{+o, +rest}:
      +s = Ds.Run.step(Ds.Run.on{Con{l, ls}, bs}, c, Nat.mod(o, List.length(&2, Ln.Lane, Con{l, ls})))
      Equal.trans(Slice(), Adv(i, 1n+p, h, Sv.Spirv.Next.go{Sv.Spirv.State{Ds.Run.on{Con{l, ls}, bs}, c, Con{o, rest}, ts, gs, xs, Nil{}}}), Adv(i, p, h, Sv.Spirv.Next.go{Sv.Spirv.State{s, c, rest, ts, gs, xs, Nil{}}}),
        On(i, Ds.Run.go(p, s, c, rest), c, ts, gs, xs, h), step(i, p, h, Ds.Run.on{Con{l, ls}, bs}, c, Con{o, rest}, ts, gs, xs), on(p, i, s, c, rest, ts, gs, xs, h))

def Served(+i: Nat, +k: Nat, +h: Sv.Spirv.Host, +c: Ln.Code, +t: Mm.Buffers, +x: Sv.Spirv.Next, +order: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes()) -> Type:
  Sigma<&2, &1, Nat, u => Sigma<&2, &1, Mm.Buffers, ds => Sigma<&2, &1, K.P2(L.Le(u, k), L.End(ds, t)), _ =>
    @+f: Nat -> {Adv(i, Nat.add(u, f), h, x) == Adv(i, f, h, Sv.Spirv.Next.go{Sv.Spirv.State{Ds.Run.on{Nil{}, ds}, c, List.drop(&2, Nat, order, u), ts, gs, xs, Nil{}}}) : Slice()}>>>

def served(+i: Nat, +k: Nat, +h: Sv.Spirv.Host, +c: Ln.Code, +t: Mm.Buffers, +r: Ds.Run, +order: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), d: Od.Done(k, c, t, r, order)) ->
  Served(i, k, h, c, t, Sv.Spirv.Next.go{Sv.Spirv.State{r, c, order, ts, gs, xs, Nil{}}}, order, ts, gs, xs):
  match d:
    case (+u, (+ds, (p, g))):
      (u, (ds, (p, +f => Equal.trans(Slice(), Adv(i, Nat.add(u, f), h, Sv.Spirv.Next.go{Sv.Spirv.State{r, c, order, ts, gs, xs, Nil{}}}), On(i, Ds.Run.go(Nat.add(u, f), r, c, order), c, ts, gs, xs, h),
        On(i, Ds.Ran{Ds.Run.on{Nil{}, ds}, f, List.drop(&2, Nat, order, u)}, c, ts, gs, xs, h), on(Nat.add(u, f), i, r, c, order, ts, gs, xs, h),
        Equal.cong(Ds.Ran, Slice(), x => On(i, x, c, ts, gs, xs, h), Ds.Run.go(Nat.add(u, f), r, c, order), Ds.Ran{Ds.Run.on{Nil{}, ds}, f, List.drop(&2, Nat, order, u)}, g(f))))))

def dispatch.of(+i: Nat, +m: Sx.Module, +c: Ln.Code, +w: Nat, +k: Nat, +t: Mm.Buffers, +g: U32, +most: U32, +ds: Mm.Buffers, +order: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(),
  +one: {Sv.Spirv.control(ds, 1) == 0 : U32}, +size: {Sx.Module.words(m) == w : Nat}, d: Od.Done(k, c, t, Ds.Run.new(m, c, D.Groups(Sv.Spirv.groups(ts, g)), Nat.mul(1n+Sv.Spirv.turn(ts), w), On.Fresh(ds, Sv.Spirv.turn(ts))), order)) ->
  Served(i, k, Sv.Spirv.Host{[Sv.Spirv.Part{m, c}], g, most}, c, t, Sv.Spirv.dispatch(Sv.Spirv.Host{[Sv.Spirv.Part{m, c}], g, most}, ds, order, ts, gs, xs, Nil{}), order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs):
  +r = Ds.Run.new(m, c, D.Groups(Sv.Spirv.groups(ts, g)), Nat.mul(1n+Sv.Spirv.turn(ts), w), On.Fresh(ds, Sv.Spirv.turn(ts)))
  %Equal.sym(Sv.Spirv.Next, Sv.Spirv.dispatch(Sv.Spirv.Host{[Sv.Spirv.Part{m, c}], g, most}, ds, order, ts, gs, xs, Nil{}), Sv.Spirv.Next.go{Sv.Spirv.State{r, c, order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, Nil{}}},
    On.opens(m, c, w, g, most, ds, order, ts, gs, xs, Nil{}, one, size)) :
    Served(i, k, Sv.Spirv.Host{[Sv.Spirv.Part{m, c}], g, most}, c, t, _, order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs)
  served(i, k, Sv.Spirv.Host{[Sv.Spirv.Part{m, c}], g, most}, c, t, r, order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, d)

# the most steps of a dispatch of j turns
def Cost(+j: Nat, +w: U32) -> Nat:
  Nat.add(Nat.add(Nu.n28(), Nat.add(Nu.n28(), T.Cost(j))), Nat.mul(K.pred(U32.to_nat(w)), Nu.n71()))

def dispatch(+i: Nat, +words: Nat, +g: U32, +most: U32, +ds: Mm.Buffers, +order: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), +j: Nat, +s: Me.St, +few: L.Le(Lw.Single(), words),
  +some: D.Yes(U32.is_lt(0, Sv.Spirv.groups(ts, g))), +one: {Sv.Spirv.control(ds, 1) == 0 : U32}, +le: L.Le(j, 1n+Sv.Spirv.turn(ts)),
  +run: {S.Shader.run(Ma.Machine.shader(), j, 0, M.Ready(Mm.Buffers.settle(ds), Sv.Spirv.turn(ts))) == Some{s} : Maybe<&2, Me.St>}) ->
  Served(i, Cost(j, Sv.Spirv.groups(ts, g)), Lw.Host(words, g, most), Ds.Code.of(Ck.Tree(words)), C.St.bs(s), Sv.Spirv.dispatch(Lw.Host(words, g, most), ds, order, ts, gs, xs, Nil{}), order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs):
  %On.host(words, g, most) : Served(i, Cost(j, Sv.Spirv.groups(ts, g)), _, Ds.Code.of(Ck.Tree(words)), C.St.bs(s), Sv.Spirv.dispatch(_, ds, order, ts, gs, xs, Nil{}), order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs)
  dispatch.of(i, Ck.Tree(words), Ds.Code.of(Ck.Tree(words)), words, Cost(j, Sv.Spirv.groups(ts, g)), C.St.bs(s), g, most, ds, order, ts, gs, xs, one, On.size(words),
    On.done(words, Sv.Spirv.groups(ts, g), Sv.Spirv.turn(ts), On.Fresh(ds, Sv.Spirv.turn(ts)), order, j, s, few, some, le,
      (%On.ready(ds, Sv.Spirv.turn(ts)) : {S.Shader.run(Ma.Machine.shader(), j, 0, _) == Some{s} : Maybe<&2, Me.St>}; run)))

# x comes to y in one step more than the lanes take, and y is where the model is with d
def Joined(+i: Nat, +b: Nat, +h: Sv.Spirv.Host, +ts: List<&2, Sv.Spirv.Round>, +x: Sv.Spirv.Next, +d: M.Cfg) -> Type:
  Sigma<&2, &1, Nat, u => Sigma<&2, &1, Sv.Spirv.Next, y => Sigma<&2, &1, List<&2, Nat>, os => Sigma<&2, &1, K.P2(L.Le(u, b), Sr.Rel(h, os, ts, y, d)), _ =>
    @+f: Nat -> {Adv(i, Nat.add(u, 1n+f), h, x) == Adv(i, f, h, y) : Slice()}>>>>

def joined(+i: Nat, +b: Nat, +h: Sv.Spirv.Host, +lc: Ln.Code, +s: Me.St, +x: Sv.Spirv.Next, +order: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), +sm: {M.Has.host(Sv.Spirv.Host.most(h)) == True{} : Bool},
  v: Served(i, b, h, lc, C.St.bs(s), x, order, ts, gs, xs)) -> Joined(i, b, h, ts, x, M.Over(Some{s}, M.Rest{ts, gs, xs, Nil{}}, Sv.Spirv.Host.most(h))):
  match v:
    case (+u, (+ds, ((+a, +t), g))):
      +os = List.drop(&2, Nat, order, u)
      (u, (Sv.Spirv.serve(Sv.Spirv.control(ds, 0), h, ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), os, ts, gs, xs, Nil{}), (os,
        ((a, R.over(h, ds, os, ts, gs, xs, Nil{}, s, sm, t)), +f => Equal.trans(Slice(), Adv(i, Nat.add(u, 1n+f), h, x), Adv(i, 1n+f, h, Sv.Spirv.Next.go{Sv.Spirv.State{Ds.Run.on{Nil{}, ds}, lc, os, ts, gs, xs, Nil{}}}),
          Adv(i, f, h, Sv.Spirv.serve(Sv.Spirv.control(ds, 0), h, ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), os, ts, gs, xs, Nil{})), g(1n+f), step(i, f, h, Ds.Run.on{Nil{}, ds}, lc, os, ts, gs, xs))))))

# The model comes to c
# --------------------

def Next(+words: Nat, +g: U32, +most: U32, +ds: Mm.Buffers, +order: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes()) -> Sv.Spirv.Next:
  Sv.Spirv.dispatch(Lw.Host(words, g, most), ds, order, ts, gs, xs, qs)

# the first request on the way from c0 to c: the host x is there after u steps, and the model after n0 of n
def Asked(+i: Nat, +words: Nat, +g: U32, +most: U32, +b: Nat, +n: Nat, +x: Sv.Spirv.Next, +c0: M.Cfg, +c: M.Cfg) -> Type:
  Sigma<&2, &1, Nat, u => Sigma<&2, &1, Nat, n0 => Sigma<&2, &1, Nat, n1 => Sigma<&2, &1, Mm.Buffers, ds => Sigma<&2, &1, List<&2, Nat>, os => Sigma<&2, &1, List<&2, Sv.Spirv.Round>, ts =>
    Sigma<&2, &1, Sr.Grows(), gs => Sigma<&2, &1, M.Bytes(), xs => Sigma<&2, &1, Pa.Bs(), q => Sigma<&2, &1, M.Bytes(), qs => Sigma<&2, &1,
      K.P2(L.Le(u, b), K.P2({n == Nat.add(n0, n1) : Nat}, K.P2({M.Steps(n0, c0, most) == M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, xs, Con{q, qs}}) : M.Cfg},
        {M.Steps(n1, M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, xs, Con{q, qs}}), most) == c : M.Cfg}))), _ =>
      @+f: Nat -> {Adv(i, Nat.add(u, f), Lw.Host(words, g, most), x) == Adv(i, f, Lw.Host(words, g, most), Next(words, g, most, ds, os, ts, gs, xs, Con{q, qs})) : Slice()}>>>>>>>>>>>

def Over(+i: Nat, +words: Nat, +g: U32, +most: U32, +b: Nat, +x: Sv.Spirv.Next, +c: M.Cfg) -> Type:
  Sigma<&2, &1, Nat, u => Sigma<&2, &1, Oc.Outcome, o => Sigma<&2, &1, K.P2(L.Le(u, b), {c == M.Cfg.end{o} : M.Cfg}), _ => @+f: Nat -> {Adv(i, Nat.add(u, f), Lw.Host(words, g, most), x) == Ends(o) : Slice()}>>>

def Inside(+i: Nat, +words: Nat, +g: U32, +most: U32, +n: Nat, +ts: List<&2, Sv.Spirv.Round>, +x: Sv.Spirv.Next, +c: M.Cfg) -> Type:
  Sigma<&2, &1, M.Rest, r => Sigma<&2, &1, K.P2({Tu.rest.of(c) == Some{r} : Maybe<&2, M.Rest>}, {M.Rest.reqs(r) == Nil{} : M.Bytes()}), _ =>
    @+f: Nat -> L.Le(Lw.Long(f, ts), n) -> {Adv(i, f, Lw.Host(words, g, most), x) == Ends(Oc.Outcome.not_done{}) : Slice()}>>

def Meets(+i: Nat, +words: Nat, +g: U32, +most: U32, +n: Nat, +ts: List<&2, Sv.Spirv.Round>, +x: Sv.Spirv.Next, +c0: M.Cfg, +c: M.Cfg) -> Type:
  Either<&1, &1, Asked(i, words, g, most, Lw.Bound(n, Lw.Peak(g, ts)), n, x, c0, c), Either<&1, &1, Over(i, words, g, most, Lw.Bound(n, Lw.Peak(g, ts)), x, c), Inside(i, words, g, most, n, ts, x, c)>>

def steps.add(a: Nat, +b: Nat, +c: M.Cfg, +most: U32) -> {M.Steps(Nat.add(a, b), c, most) == M.Steps(b, M.Steps(a, c, most), most) : M.Cfg}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      steps.add(p, b, M.Step(c, most), most)

# u steps to y, one more, and v from there on
def then(+i: Nat, +u: Nat, +v: Nat, +f: Nat, +h: Sv.Spirv.Host, +x: Sv.Spirv.Next, +y: Sv.Spirv.Next, go: {Adv(i, Nat.add(u, 1n+Nat.add(v, f)), h, x) == Adv(i, Nat.add(v, f), h, y) : Slice()}) ->
  {Adv(i, Nat.add(Nat.add(u, 1n+v), f), h, x) == Adv(i, Nat.add(v, f), h, y) : Slice()}:
  %Equal.sym(Nat, Nat.add(Nat.add(u, 1n+v), f), Nat.add(u, 1n+Nat.add(v, f)), K.add.assoc(u, 1n+v, f)) : {Adv(i, _, h, x) == Adv(i, Nat.add(v, f), h, y) : Slice()}
  go

# the bound of n turns holds the steps of this dispatch and those of the rest
def bound.then(+g: U32, +ts: List<&2, Sv.Spirv.Round>, +j: Nat, +k: Nat, +u: Nat, +v: Nat, +hu: L.Le(u, Cost(j, Sv.Spirv.groups(ts, g))), +hv: L.Le(v, Lw.Bound(k, Lw.Peak(g, Sv.Spirv.rest(Sv.Spirv.Round, ts))))) ->
  L.Le(Nat.add(u, 1n+v), Lw.Bound(1n+Nat.add(j, k), Lw.Peak(g, ts))):
  %Equal.sym(Nat, Nat.add(u, 1n+v), Nat.add(1n+u, v), Pr.split(u, v)) : L.Le(_, Lw.Bound(1n+Nat.add(j, k), Lw.Peak(g, ts)))
  K.le.trans(Nat.add(1n+u, v), Nat.add(1n+u, Lw.Bound(k, Lw.Peak(g, ts))), Lw.Bound(1n+Nat.add(j, k), Lw.Peak(g, ts)),
    K.le.mono(1n+u, v, Lw.Bound(k, Lw.Peak(g, ts)), K.le.trans(v, Lw.Bound(k, Lw.Peak(g, Sv.Spirv.rest(Sv.Spirv.Round, ts))), Lw.Bound(k, Lw.Peak(g, ts)), hv,
      Pr.bound.width(k, Lw.Peak(g, Sv.Spirv.rest(Sv.Spirv.Round, ts)), Lw.Peak(g, ts), Pr.peak.rest(ts, g)))),
    Pr.bound(Lw.Peak(g, ts), Sv.Spirv.groups(ts, g), j, k, u, hu, Pr.peak.first(ts, g)))

# the lemma for fewer than n steps
def Ih(+i: Nat, +words: Nat, +g: U32, +most: U32, +n: Nat, +c: M.Cfg) -> Type:
  @+k: Nat -> @+lt: L.Le(1n+k, n) -> @+ds: Mm.Buffers -> @+order: List<&2, Nat> -> @+ts: List<&2, Sv.Spirv.Round> -> @+gs: Sr.Grows() -> @+xs: M.Bytes() ->
    @+e: {M.Steps(k, M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, xs, Nil{}}), most) == c : M.Cfg} ->
    Meets(i, words, g, most, k, ts, Next(words, g, most, ds, order, ts, gs, xs, Nil{}), M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, xs, Nil{}}), c)

def Go(+i: Nat, +h: Sv.Spirv.Host, +u: Nat, +x: Sv.Spirv.Next, +y: Sv.Spirv.Next) -> Type:
  @+f: Nat -> {Adv(i, Nat.add(u, 1n+f), h, x) == Adv(i, f, h, y) : Slice()}

# fewer steps than those of the dispatch and f more
def fewer(+i: Nat, +f: Nat, +u: Nat, +h: Sv.Spirv.Host, +x: Sv.Spirv.Next, +e: {Adv(i, Nat.add(u, 1n+f), h, x) == Ends(Oc.Outcome.not_done{}) : Slice()},
  m: {Adv(i, 1n+f, h, x) == Ends(Oc.Outcome.not_done{}) : Slice()} | {Adv(i, Nat.add(1n+f, u), h, x) == Adv(i, 1n+f, h, x) : Slice()}) -> {Adv(i, 1n+f, h, x) == Ends(Oc.Outcome.not_done{}) : Slice()}:
  match m:
    case Inl{a}:
      a
    case Inr{+a}:
      Equal.trans(Slice(), Adv(i, 1n+f, h, x), Adv(i, Nat.add(1n+f, u), h, x), Ends(Oc.Outcome.not_done{}), Equal.sym(Slice(), Adv(i, Nat.add(1n+f, u), h, x), Adv(i, 1n+f, h, x), a),
        (%K.add.comm(u, 1n+f) : {Adv(i, _, h, x) == Ends(Oc.Outcome.not_done{}) : Slice()}; e))

def begins.of(+i: Nat, +m: Sx.Module, +lc: Ln.Code, +g: U32, +most: U32, +ds: Mm.Buffers, +order: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), +h: Sv.Spirv.Host, +one: {Sv.Spirv.control(ds, 1) == 0 : U32}) ->
  {Adv(i, 0n, h, Sv.Spirv.dispatch(Sv.Spirv.Host{[Sv.Spirv.Part{m, lc}], g, most}, ds, order, ts, gs, xs, Nil{})) == Ends(Oc.Outcome.not_done{}) : Slice()}:
  +r = Ds.Run.new(m, lc, D.Groups(Sv.Spirv.groups(ts, g)), Nat.mul(1n+Sv.Spirv.turn(ts), Sx.Module.words(m)), On.Fresh(ds, Sv.Spirv.turn(ts)))
  %Equal.sym(Sv.Spirv.Next, Sv.Spirv.dispatch(Sv.Spirv.Host{[Sv.Spirv.Part{m, lc}], g, most}, ds, order, ts, gs, xs, Nil{}), Sv.Spirv.Next.go{Sv.Spirv.State{r, lc, order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, Nil{}}},
    On.opens(m, lc, Sx.Module.words(m), g, most, ds, order, ts, gs, xs, Nil{}, one, {==})) : {Adv(i, 0n, h, _) == Ends(Oc.Outcome.not_done{}) : Slice()}
  begun(i, h, r, lc, order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs)

def begins(+i: Nat, +words: Nat, +g: U32, +most: U32, +ds: Mm.Buffers, +order: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), +one: {Sv.Spirv.control(ds, 1) == 0 : U32}) ->
  {Adv(i, 0n, Lw.Host(words, g, most), Next(words, g, most, ds, order, ts, gs, xs, Nil{})) == Ends(Oc.Outcome.not_done{}) : Slice()}:
  %On.host(words, g, most) : {Adv(i, 0n, Lw.Host(words, g, most), Sv.Spirv.dispatch(_, ds, order, ts, gs, xs, Nil{})) == Ends(Oc.Outcome.not_done{}) : Slice()}
  begins.of(i, Ck.Tree(words), Ds.Code.of(Ck.Tree(words)), g, most, ds, order, ts, gs, xs, Lw.Host(words, g, most), one)

# the model does not leave the dispatch
def inside.same(f: Nat, +i: Nat, +words: Nat, +g: U32, +most: U32, +n: Nat, +ts: List<&2, Sv.Spirv.Round>, +x: Sv.Spirv.Next, +b: L.Le(n, 1n+Sv.Spirv.turn(ts)), +z: {Adv(i, 0n, Lw.Host(words, g, most), x) == Ends(Oc.Outcome.not_done{}) : Slice()}, +le: L.Le(Lw.Long(f, ts), n)) ->
  {Adv(i, f, Lw.Host(words, g, most), x) == Ends(Oc.Outcome.not_done{}) : Slice()}:
  match f:
    case 0n:
      z
    case 1n++p:
      K.ff({Adv(i, 1n+p, Lw.Host(words, g, most), x) == Ends(Oc.Outcome.not_done{}) : Slice()}, Pr.long.not(Sv.Spirv.turn(ts), Lw.Long(p, Sv.Spirv.rest(Sv.Spirv.Round, ts)), n, le, b))

# it is still at work in a later one
def inside.later(f: Nat, +i: Nat, +words: Nat, +g: U32, +most: U32, +j: Nat, +k: Nat, +ts: List<&2, Sv.Spirv.Round>, +x: Sv.Spirv.Next, +y: Sv.Spirv.Next, +u: Nat, +b: L.Le(j, 1n+Sv.Spirv.turn(ts)),
  +z: {Adv(i, 0n, Lw.Host(words, g, most), x) == Ends(Oc.Outcome.not_done{}) : Slice()}, go: Go(i, Lw.Host(words, g, most), u, x, y),
  ih: @+f: Nat -> L.Le(Lw.Long(f, Sv.Spirv.rest(Sv.Spirv.Round, ts)), k) -> {Adv(i, f, Lw.Host(words, g, most), y) == Ends(Oc.Outcome.not_done{}) : Slice()}, +le: L.Le(Lw.Long(f, ts), 1n+Nat.add(j, k))) ->
  {Adv(i, f, Lw.Host(words, g, most), x) == Ends(Oc.Outcome.not_done{}) : Slice()}:
  match f:
    case 0n:
      z
    case 1n++p:
      fewer(i, p, u, Lw.Host(words, g, most), x, Equal.trans(Slice(), Adv(i, Nat.add(u, 1n+p), Lw.Host(words, g, most), x), Adv(i, p, Lw.Host(words, g, most), y), Ends(Oc.Outcome.not_done{}), go(p),
        ih(p)(Pr.long.rest(Sv.Spirv.turn(ts), Lw.Long(p, Sv.Spirv.rest(Sv.Spirv.Round, ts)), j, k, le, b))), more(1n+p, i, u, Lw.Host(words, g, most), x))

# from the end of this dispatch on
def later(+i: Nat, +words: Nat, +g: U32, +most: U32, +j: Nat, +k: Nat, +ts: List<&2, Sv.Spirv.Round>, +x: Sv.Spirv.Next, +y: Sv.Spirv.Next, +u: Nat, +c0: M.Cfg, +d: M.Cfg, +c: M.Cfg, +hu: L.Le(u, Cost(j, Sv.Spirv.groups(ts, g))), +b: L.Le(j, 1n+Sv.Spirv.turn(ts)),
  +z: {Adv(i, 0n, Lw.Host(words, g, most), x) == Ends(Oc.Outcome.not_done{}) : Slice()}, go: Go(i, Lw.Host(words, g, most), u, x, y), +w: {M.Steps(1n+j, c0, most) == d : M.Cfg},
  m: Meets(i, words, g, most, k, Sv.Spirv.rest(Sv.Spirv.Round, ts), y, d, c)) -> Meets(i, words, g, most, 1n+Nat.add(j, k), ts, x, c0, c):
  match m:
    case Inl{(+v, (+n0, (+n1, (+ds, (+os, (+us, (+gs, (+xs, (+q, (+qs, ((+hv, (+en, (+e0, +e1))), a)))))))))))}:
      Inl{(Nat.add(u, 1n+v), (Nat.add(1n+j, n0), (n1, (ds, (os, (us, (gs, (xs, (q, (qs, ((bound.then(g, ts, j, k, u, v, hu, hv),
        ((%Equal.sym(Nat, k, Nat.add(n0, n1), en) : {1n+Nat.add(j, _) == Nat.add(Nat.add(1n+j, n0), n1) : Nat}; Equal.sym(Nat, Nat.add(Nat.add(1n+j, n0), n1), Nat.add(1n+j, Nat.add(n0, n1)), K.add.assoc(1n+j, n0, n1))),
          (Equal.trans(M.Cfg, M.Steps(Nat.add(1n+j, n0), c0, most), M.Steps(n0, M.Steps(1n+j, c0, most), most), M.Next(Mm.Buffers.settle(ds), M.Rest{us, gs, xs, Con{q, qs}}), steps.add(1n+j, n0, c0, most),
            (%Equal.sym(M.Cfg, M.Steps(1n+j, c0, most), d, w) : {M.Steps(n0, _, most) == M.Next(Mm.Buffers.settle(ds), M.Rest{us, gs, xs, Con{q, qs}}) : M.Cfg}; e0)), e1))),
        +f => Equal.trans(Slice(), Adv(i, Nat.add(Nat.add(u, 1n+v), f), Lw.Host(words, g, most), x), Adv(i, Nat.add(v, f), Lw.Host(words, g, most), y), Adv(i, f, Lw.Host(words, g, most), Next(words, g, most, ds, os, us, gs, xs, Con{q, qs})),
          then(i, u, v, f, Lw.Host(words, g, most), x, y, go(Nat.add(v, f))), a(f)))))))))))))}
    case Inr{Inl{(+v, (+o, ((+hv, +ec), a)))}}:
      Inr{Inl{(Nat.add(u, 1n+v), (o, ((bound.then(g, ts, j, k, u, v, hu, hv), ec),
        +f => Equal.trans(Slice(), Adv(i, Nat.add(Nat.add(u, 1n+v), f), Lw.Host(words, g, most), x), Adv(i, Nat.add(v, f), Lw.Host(words, g, most), y), Ends(o),
          then(i, u, v, f, Lw.Host(words, g, most), x, y, go(Nat.add(v, f))), a(f)))))}}
    case Inr{Inr{(+r, (+p, ih))}}:
      Inr{Inr{(r, (p, +f => +le => inside.later(f, i, words, g, most, j, k, ts, x, y, u, b, z, go, ih, le)))}}

# the host has made the request q and is at the start of the next dispatch
def asks(+i: Nat, +words: Nat, +g: U32, +most: U32, +k: Nat, +ds: Mm.Buffers, +os: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), qs: M.Bytes(), +c: M.Cfg, +n: Nat, +lt: L.Le(1n+k, n),
  +e: {M.Steps(k, M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, xs, qs}), most) == c : M.Cfg}, ih: Ih(i, words, g, most, n, c)) ->
  Meets(i, words, g, most, k, ts, Next(words, g, most, ds, os, ts, gs, xs, qs), M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, xs, qs}), c):
  match qs:
    case Nil{}:
      ih(k)(lt)(ds)(os)(ts)(gs)(xs)(e)
    case Con{+q, +more}:
      Inl{(0n, (0n, (k, (ds, (os, (ts, (gs, (xs, (q, (more, ((K.le.of_zero(Lw.Bound(k, Lw.Peak(g, ts))), ({==}, ({==}, e))), +f => {==})))))))))))}

def rel(+i: Nat, +words: Nat, +g: U32, +most: U32, +k: Nat, +n: Nat, +lt: L.Le(1n+k, n), +os: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +y: Sv.Spirv.Next, +d: M.Cfg, +c: M.Cfg, +ok: {Tu.is_bad(c) == False{} : Bool}, +e: {M.Steps(k, d, most) == c : M.Cfg},
  ih: Ih(i, words, g, most, n, c), h: Sr.Rel(Lw.Host(words, g, most), os, ts, y, d)) -> Meets(i, words, g, most, k, ts, y, d, c):
  match h:
    case Inl{+b}:
      Tu.not_bad(Meets(i, words, g, most, k, ts, y, d, c), k, most, c, (%b : {M.Steps(k, _, most) == c : M.Cfg}; e), ok)
    case Inr{Inl{(+o, (+a, +b))}}:
      Inr{Inl{(0n, (o, ((K.le.of_zero(Lw.Bound(k, Lw.Peak(g, ts))), Equal.trans(M.Cfg, c, M.Steps(k, M.Cfg.end{o}, most), M.Cfg.end{o},
        Equal.sym(M.Cfg, M.Steps(k, M.Cfg.end{o}, most), c, (%b : {M.Steps(k, _, most) == c : M.Cfg}; e)), Tu.ended(k, o, most))),
        +f => (%Equal.sym(Sv.Spirv.Next, y, Sv.Spirv.Next.end{o}, a) : {Adv(i, f, Lw.Host(words, g, most), _) == Ends(o) : Slice()}; ended(f, i, o, Lw.Host(words, g, most))))))}}
    case Inr{Inr{(+ds, (+gs, (+xs, (+qs, (+a, +b)))))}}:
      %Equal.sym(Sv.Spirv.Next, y, Next(words, g, most, ds, os, ts, gs, xs, qs), a) : Meets(i, words, g, most, k, ts, _, d, c)
      %Equal.sym(M.Cfg, d, M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, xs, qs}), b) : Meets(i, words, g, most, k, ts, Next(words, g, most, ds, os, ts, gs, xs, qs), _, c)
      asks(i, words, g, most, k, ds, os, ts, gs, xs, qs, c, n, lt, (%b : {M.Steps(k, _, most) == c : M.Cfg}; e), ih)

# the start of a dispatch that names the module
def next.on(+m: Mm.Buffers, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes(), +one: {Sv.Spirv.control(m, 1) == 0 : U32}) ->
  {M.Next(m, M.Rest{ts, gs, xs, qs}) == M.On(M.Load(M.Ready(m, Sv.Spirv.turn(ts))), 1n+Sv.Spirv.turn(ts), R.Later(ts, gs, xs, qs)) : M.Cfg}:
  %Equal.sym(U32, Sv.Spirv.control(m, 1), 0, one) : {Bool.pick(M.Cfg, U32.is_eq(_, 0), M.On(M.Load(M.Ready(m, Sv.Spirv.turn(ts))), 1n+Sv.Spirv.turn(ts), R.Later(ts, gs, xs, qs)), M.Cfg.bad{}) == M.On(M.Load(M.Ready(m, Sv.Spirv.turn(ts))), 1n+Sv.Spirv.turn(ts), R.Later(ts, gs, xs, qs)) : M.Cfg}
  {==}

def whole.of(+i: Nat, +words: Nat, +g: U32, +most: U32, +j: Nat, +k: Nat, +n: Nat, +lt: L.Le(1n+k, n), +ts: List<&2, Sv.Spirv.Round>, +x: Sv.Spirv.Next, +c0: M.Cfg, +d: M.Cfg, +c: M.Cfg, +ok: {Tu.is_bad(c) == False{} : Bool}, +b: L.Le(j, 1n+Sv.Spirv.turn(ts)),
  +z: {Adv(i, 0n, Lw.Host(words, g, most), x) == Ends(Oc.Outcome.not_done{}) : Slice()}, +w: {M.Steps(1n+j, c0, most) == d : M.Cfg}, +e: {M.Steps(k, d, most) == c : M.Cfg}, ih: Ih(i, words, g, most, n, c),
  h: Joined(i, Cost(j, Sv.Spirv.groups(ts, g)), Lw.Host(words, g, most), Sv.Spirv.rest(Sv.Spirv.Round, ts), x, d)) -> Meets(i, words, g, most, 1n+Nat.add(j, k), ts, x, c0, c):
  match h:
    case (+u, (+y, (+os, ((+hu, r), go)))):
      later(i, words, g, most, j, k, ts, x, y, u, c0, d, c, hu, b, z, go, w, rel(i, words, g, most, k, n, lt, os, Sv.Spirv.rest(Sv.Spirv.Round, ts), y, d, c, ok, e, ih, r))

def meets.at(+i: Nat, +words: Nat, +g: U32, +most: U32, +few: L.Le(Lw.Single(), words), +some: R.Fits(g, most), +n: Nat, +ds: Mm.Buffers, +order: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), +c: M.Cfg, +ok: {Tu.is_bad(c) == False{} : Bool},
  ih: Ih(i, words, g, most, n, c), h: R.Goes(n, Sv.Spirv.turn(ts), Mm.Buffers.settle(ds), R.Later(ts, gs, xs, Nil{}), most, c)) ->
  Meets(i, words, g, most, n, ts, Next(words, g, most, ds, order, ts, gs, xs, Nil{}), M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, xs, Nil{}}), c):
  match h:
    case (+one, Inr{(+b, +on)}):
      Inr{Inr{(R.Later(ts, gs, xs, Nil{}), ((on, {==}), +f => +le => inside.same(f, i, words, g, most, n, ts, Next(words, g, most, ds, order, ts, gs, xs, Nil{}), b, begins(i, words, g, most, ds, order, ts, gs, xs, R.only(ds, one)), le)))}}
    case (+one, Inl{(+j, (+s, (+k, ((+a, +run), (+en, (+w, +e))))))}):
      %Equal.sym(Nat, n, 1n+Nat.add(j, k), en) : Meets(i, words, g, most, _, ts, Next(words, g, most, ds, order, ts, gs, xs, Nil{}), M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, xs, Nil{}}), c)
      whole.of(i, words, g, most, j, k, n, (%Equal.sym(Nat, n, 1n+Nat.add(j, k), en) : L.Le(1n+k, _); K.le.right(j, k)), ts, Next(words, g, most, ds, order, ts, gs, xs, Nil{}), M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, xs, Nil{}}), M.Over(Some{s}, R.Later(ts, gs, xs, Nil{}), most), c, ok, a,
        begins(i, words, g, most, ds, order, ts, gs, xs, R.only(ds, one)),
        (%Equal.sym(M.Cfg, M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, xs, Nil{}}), M.On(M.Load(M.Ready(Mm.Buffers.settle(ds), Sv.Spirv.turn(ts))), 1n+Sv.Spirv.turn(ts), R.Later(ts, gs, xs, Nil{})), next.on(Mm.Buffers.settle(ds), ts, gs, xs, Nil{}, one)) :
          {M.Steps(1n+j, _, most) == M.Over(Some{s}, R.Later(ts, gs, xs, Nil{}), most) : M.Cfg}; w), e, ih,
        (%R.most.is(words, g, most) : Joined(i, Cost(j, Sv.Spirv.groups(ts, g)), Lw.Host(words, g, most), Sv.Spirv.rest(Sv.Spirv.Round, ts), Next(words, g, most, ds, order, ts, gs, xs, Nil{}), M.Over(Some{s}, R.Later(ts, gs, xs, Nil{}), _));
          joined(i, Cost(j, Sv.Spirv.groups(ts, g)), Lw.Host(words, g, most), Ds.Code.of(Ck.Tree(words)), s, Next(words, g, most, ds, order, ts, gs, xs, Nil{}), order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs,
            (%Equal.sym(U32, Sv.Spirv.Host.most(Lw.Host(words, g, most)), most, R.most.is(words, g, most)) : {M.Has.host(_) == True{} : Bool}; K.p2.snd(R.Yes(U32.is_lt(0, g)), {M.Has.host(most) == True{} : Bool}, some)),
            dispatch(i, words, g, most, ds, order, ts, gs, xs, j, s, few, R.groups.live(ts, g, K.p2.fst(R.Yes(U32.is_lt(0, g)), {M.Has.host(most) == True{} : Bool}, some)), R.only(ds, one), a, run))))

# LEMMA, by the most steps that the model may still take
def meets(l: Nat, +i: Nat, +words: Nat, +g: U32, +most: U32, +few: L.Le(Lw.Single(), words), +some: R.Fits(g, most), +n: Nat, +le: L.Le(n, l), +ds: Mm.Buffers, +order: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), +c: M.Cfg, +ok: {Tu.is_bad(c) == False{} : Bool},
  +e: {M.Steps(n, M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, xs, Nil{}}), most) == c : M.Cfg}) ->
  Meets(i, words, g, most, n, ts, Next(words, g, most, ds, order, ts, gs, xs, Nil{}), M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, xs, Nil{}}), c):
  match l:
    case 0n:
      meets.at(i, words, g, most, few, some, n, ds, order, ts, gs, xs, c, ok, +k => +lt => +ds => +order => +ts => +gs => +xs => +e =>
        K.ff(Meets(i, words, g, most, k, ts, Next(words, g, most, ds, order, ts, gs, xs, Nil{}), M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, xs, Nil{}}), c), K.le.trans(1n+k, n, 0n, lt, le)),
        R.model(n, Mm.Buffers.settle(ds), ts, gs, xs, Nil{}, most, c, ok, e))
    case 1n++p:
      meets.at(i, words, g, most, few, some, n, ds, order, ts, gs, xs, c, ok, +k => +lt => +ds => +order => +ts => +gs => +xs => +e =>
        meets(p, i, words, g, most, few, some, k, K.le.trans(1n+k, n, 1n+p, lt, le), ds, order, ts, gs, xs, c, ok, e),
        R.model(n, Mm.Buffers.settle(ds), ts, gs, xs, Nil{}, most, c, ok, e))
