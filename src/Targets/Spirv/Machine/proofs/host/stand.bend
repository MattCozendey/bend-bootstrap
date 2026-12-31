# The resident machine between two inputs
# =======================================
#
# LEMMA works: while the model goes on without a request, the slice is not done.
# LEMMA stops: when the model ends without one, the slice ends in the same way.
# LEMMA asks: when the model makes its first request, the slice replies with it, and the machine waits at the start of a dispatch from which the
# model goes on in the same way.

import Base
import ../../../../shared/outcome.bend as Oc
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/u32.bend as U
import ../../../../Pair/Model/host.bend as H
import ../../../Model/impl.bend as Sv
import ../../../Model/host.bend as Sh
import ../../../Model/proofs/open.bend as Op
import ../../../Model/shared/memory.bend as Mm
import ../../../Model/shared/lane.bend as Ln
import ../../../Model/shared/dispatch.bend as Ds
import ../../../Shader/proofs/lane.bend as L
import ../../../Shader/proofs/meaning.bend as Me
import ../checks.bend as Ck
import ../dispatch.bend as D
import ./law.bend as Lw
import ./model.bend as M
import ./serve.bend as Sr
import ./turns.bend as Tu
import ./one.bend as On
import ./run.bend as R
import ./past.bend as Pa
import ./slice.bend as Sl

# A machine that waits
# --------------------

def State.of(+c: Ln.Code, r: Ds.Run, +os: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes()) -> Sv.Spirv.State:
  Sv.Spirv.State{r, c, os, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs}

def Run.of(+words: Nat, +g: U32, +ds: Mm.Buffers, +ts: List<&2, Sv.Spirv.Round>) -> Ds.Run:
  Ds.Run.new(Ck.Tree(words), Ds.Code.of(Ck.Tree(words)), D.Groups(Sv.Spirv.groups(ts, g)), Nat.mul(1n+Sv.Spirv.turn(ts), words), On.Fresh(ds, Sv.Spirv.turn(ts)))

def Live(+words: Nat, +g: U32, +most: U32, +ds: Mm.Buffers, +os: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows()) -> Sh.Spirv.Resident:
  Sh.Spirv.Resident.live{Lw.Host(words, g, most), State.of(Ds.Code.of(Ck.Tree(words)), Run.of(words, g, ds, ts), os, ts, gs, Nil{}, Nil{})}

def opens(+words: Nat, +g: U32, +most: U32, +ds: Mm.Buffers, +os: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes(), +one: {Sv.Spirv.control(ds, 1) == 0 : U32}) ->
  {Sl.Next(words, g, most, ds, os, ts, gs, xs, qs) == Sv.Spirv.Next.go{State.of(Ds.Code.of(Ck.Tree(words)), Run.of(words, g, ds, ts), os, ts, gs, xs, qs)} : Sv.Spirv.Next}:
  %On.host(words, g, most) : {Sv.Spirv.dispatch(_, ds, os, ts, gs, xs, qs) == Sv.Spirv.Next.go{State.of(Ds.Code.of(Ck.Tree(words)), Run.of(words, g, ds, ts), os, ts, gs, xs, qs)} : Sv.Spirv.Next}
  On.opens(Ck.Tree(words), Ds.Code.of(Ck.Tree(words)), words, g, most, ds, os, ts, gs, xs, qs, one, On.size(words))

# LEMMA: a waiting machine takes its input like a new dispatch
def takes(+i: Nat, +f: Nat, +words: Nat, +g: U32, +most: U32, +ds: Mm.Buffers, +os: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +x: Pa.Bs(), +one: {Sv.Spirv.control(ds, 1) == 0 : U32}) ->
  {Sh.Spirv.drive(Op.Open(i), Sh.Spirv.Window.local{}, f, Live(words, g, most, ds, os, ts, gs), x) == Sl.Adv(i, f, Lw.Host(words, g, most), Sl.Next(words, g, most, ds, os, ts, gs, [x], Nil{})) : Sl.Slice()}:
  %Equal.sym(Sv.Spirv.Next, Sl.Next(words, g, most, ds, os, ts, gs, [x], Nil{}), Sv.Spirv.Next.go{State.of(Ds.Code.of(Ck.Tree(words)), Run.of(words, g, ds, ts), os, ts, gs, [x], Nil{})}, opens(words, g, most, ds, os, ts, gs, [x], Nil{}, one)) :
    {Sh.Spirv.drive(Op.Open(i), Sh.Spirv.Window.local{}, f, Live(words, g, most, ds, os, ts, gs), x) == Sl.Adv(i, f, Lw.Host(words, g, most), _) : Sl.Slice()}
  {==}

def accepted(r: Ds.Run, +ls: List<&2, Ln.Lane>, +bs: Mm.Buffers, +h: Sv.Spirv.Host, +c: Ln.Code, +os: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +q: Pa.Bs(), e: {r == Ds.Run.on{ls, bs} : Ds.Run}) ->
  {Some{Sh.Spirv.accept(h, r, c, os, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, q)} == Some{H.Pulse.reply{Sh.Spirv.Resident.live{h, State.of(c, r, os, ts, gs, Nil{}, Nil{})}, q}} : Sl.Slice()}:
  %Equal.sym(Ds.Run, r, Ds.Run.on{ls, bs}, e) : {Some{Sh.Spirv.accept(h, _, c, os, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, q)} == Some{H.Pulse.reply{Sh.Spirv.Resident.live{h, State.of(c, _, os, ts, gs, Nil{}, Nil{})}, q}} : Sl.Slice()}
  {==}

# LEMMA: at a request it replies and waits
def replies(+i: Nat, +f: Nat, +words: Nat, +g: U32, +most: U32, +ds: Mm.Buffers, +os: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +q: Pa.Bs(), +one: {Sv.Spirv.control(ds, 1) == 0 : U32}) ->
  {Sl.Adv(i, f, Lw.Host(words, g, most), Sl.Next(words, g, most, ds, os, ts, gs, Nil{}, [q])) == Some{H.Pulse.reply{Live(words, g, most, ds, os, ts, gs), q}} : Sl.Slice()}:
  %Equal.sym(Sv.Spirv.Next, Sl.Next(words, g, most, ds, os, ts, gs, Nil{}, [q]), Sv.Spirv.Next.go{State.of(Ds.Code.of(Ck.Tree(words)), Run.of(words, g, ds, ts), os, ts, gs, Nil{}, [q])}, opens(words, g, most, ds, os, ts, gs, Nil{}, [q], one)) :
    {Sl.Adv(i, f, Lw.Host(words, g, most), _) == Some{H.Pulse.reply{Live(words, g, most, ds, os, ts, gs), q}} : Sl.Slice()}
  Equal.trans(Sl.Slice(), Sl.Adv(i, f, Lw.Host(words, g, most), Sv.Spirv.Next.go{State.of(Ds.Code.of(Ck.Tree(words)), Run.of(words, g, ds, ts), os, ts, gs, Nil{}, [q])}),
    Some{Sh.Spirv.accept(Lw.Host(words, g, most), Run.of(words, g, ds, ts), Ds.Code.of(Ck.Tree(words)), os, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, q)}, Some{H.Pulse.reply{Live(words, g, most, ds, os, ts, gs), q}},
    Sl.stops(f, i, Lw.Host(words, g, most), Run.of(words, g, ds, ts), Ds.Code.of(Ck.Tree(words)), os, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, q),
    accepted(Run.of(words, g, ds, ts), D.Later(U32.to_nat(Sv.Spirv.groups(ts, g)), 0n, Nat.mul(1n+Sv.Spirv.turn(ts), words)), Mm.Buffers.settle(On.Fresh(ds, Sv.Spirv.turn(ts))), Lw.Host(words, g, most), Ds.Code.of(Ck.Tree(words)), os, ts, gs, q,
      D.new(words, Sv.Spirv.groups(ts, g), Nat.mul(1n+Sv.Spirv.turn(ts), words), On.Fresh(ds, Sv.Spirv.turn(ts)))))

# The start of a dispatch of the model
# ------------------------------------

def View(+m: Mm.Buffers, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes()) -> Data:
  K.P2({Sv.Spirv.control(m, 1) == 0 : U32}, Sigma<&2, &2, List<&2, U32>, vs => Sigma<&2, &2, Mm.Buffers, ds => {M.Next(m, M.Rest{ts, gs, xs, qs}) == M.Cfg.on{vs, ds, 1n+Sv.Spirv.turn(ts), M.Rest{Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs}} : M.Cfg}>>)

def view.on(y: Maybe<&2, Me.St>, +k: Nat, +m: Mm.Buffers, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes(), +most: U32, +c: M.Cfg, ok: {Tu.is_bad(c) == False{} : Bool}, +one: {Sv.Spirv.control(m, 1) == 0 : U32},
  +l: {M.Load(M.Ready(m, Sv.Spirv.turn(ts))) == y : Maybe<&2, Me.St>}, e: {M.Steps(k, M.On(y, 1n+Sv.Spirv.turn(ts), M.Rest{Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs}), most) == c : M.Cfg}) -> View(m, ts, gs, xs, qs):
  match y:
    case None{}:
      Tu.not_bad(View(m, ts, gs, xs, qs), k, most, c, e, ok)
    case Some{Me.St{+vs, +ds}}:
      (one, (vs, (ds, Equal.trans(M.Cfg, M.Next(m, M.Rest{ts, gs, xs, qs}), M.On(M.Load(M.Ready(m, Sv.Spirv.turn(ts))), 1n+Sv.Spirv.turn(ts), M.Rest{Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs}), M.Cfg.on{vs, ds, 1n+Sv.Spirv.turn(ts), M.Rest{Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs}},
        Sl.next.on(m, ts, gs, xs, qs, one), (%Equal.sym(Maybe<&2, Me.St>, M.Load(M.Ready(m, Sv.Spirv.turn(ts))), Some{Me.St{vs, ds}}, l) : {M.On(_, 1n+Sv.Spirv.turn(ts), M.Rest{Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs}) == M.Cfg.on{vs, ds, 1n+Sv.Spirv.turn(ts), M.Rest{Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs}} : M.Cfg}; {==})))))

def view.if(z: Bool, +k: Nat, +m: Mm.Buffers, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes(), +most: U32, +c: M.Cfg, +ok: {Tu.is_bad(c) == False{} : Bool}, +h: {U32.is_eq(Sv.Spirv.control(m, 1), 0) == z : Bool},
  e: {M.Steps(k, Bool.pick(M.Cfg, z, M.On(M.Load(M.Ready(m, Sv.Spirv.turn(ts))), 1n+Sv.Spirv.turn(ts), M.Rest{Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs}), M.Cfg.bad{}), most) == c : M.Cfg}) -> View(m, ts, gs, xs, qs):
  match z:
    case True{}:
      view.on(M.Load(M.Ready(m, Sv.Spirv.turn(ts))), k, m, ts, gs, xs, qs, most, c, ok, U.u32.eq(Sv.Spirv.control(m, 1), 0, h), {==}, e)
    case False{}:
      Tu.not_bad(View(m, ts, gs, xs, qs), k, most, c, e, ok)

def view(+k: Nat, +m: Mm.Buffers, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes(), +most: U32, +c: M.Cfg, +ok: {Tu.is_bad(c) == False{} : Bool}, +e: {M.Steps(k, M.Next(m, M.Rest{ts, gs, xs, qs}), most) == c : M.Cfg}) -> View(m, ts, gs, xs, qs):
  view.if(U32.is_eq(Sv.Spirv.control(m, 1), 0), k, m, ts, gs, xs, qs, most, c, ok, {==}, e)

# What cannot be
# --------------

def is_nil(xs: M.Bytes()) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def no.nil(-G: Type, pre: M.Bytes(), +q: Pa.Bs(), +qs: M.Bytes(), e: {Nil{} == List.append(&2, Pa.Bs(), pre, Con{q, qs}) : M.Bytes()}) -> G:
  match pre:
    case Nil{}:
      K.ft(G, Equal.cong(M.Bytes(), Bool, x => is_nil(x), Nil{}, Con{q, qs}, e))
    case Con{+p, +rest}:
      K.ft(G, Equal.cong(M.Bytes(), Bool, x => is_nil(x), Nil{}, Con{p, List.append(&2, Pa.Bs(), rest, Con{q, qs})}, e))

def never.quiet.of(-G: Type, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), +q: Pa.Bs(), +qs: M.Bytes(), +r: M.Rest, +er: {M.Rest.reqs(r) == Nil{} : M.Bytes()}, h: Pa.Past(M.Rest{Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, Con{q, qs}}, r)) -> G:
  ((+pre, +e), _) = h
  no.nil(G, pre, q, qs, Equal.trans(M.Bytes(), Nil{}, M.Rest.reqs(r), List.append(&2, Pa.Bs(), pre, Con{q, qs}), Equal.sym(M.Bytes(), M.Rest.reqs(r), Nil{}, er), e))

# after a request there is no state without one
def never.quiet(-G: Type, +k: Nat, +m: Mm.Buffers, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), +q: Pa.Bs(), +qs: M.Bytes(), +most: U32, +vs: List<&2, U32>, +ds: Mm.Buffers, +b: Nat, +r: M.Rest, +er: {M.Rest.reqs(r) == Nil{} : M.Bytes()},
  +e: {M.Steps(k, M.Next(m, M.Rest{ts, gs, xs, Con{q, qs}}), most) == M.Cfg.on{vs, ds, b, r} : M.Cfg}) -> G:
  never.quiet.of(G, ts, gs, xs, q, qs, r, er, (%e : Pa.Grown(M.Rest{Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, Con{q, qs}}, _); Pa.steps.past(k, M.Rest{Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, Con{q, qs}}, M.Next(m, M.Rest{ts, gs, xs, Con{q, qs}}), most,
    Pa.next.past(m, M.Rest{Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, Con{q, qs}}, ts, gs, xs, Con{q, qs}, Pa.self(M.Rest{Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, Con{q, qs}})))))

def end.on(-G: Type, +o: Oc.Outcome, +vs: List<&2, U32>, +ds: Mm.Buffers, +b: Nat, +r: M.Rest, e: {M.Cfg.end{o} == M.Cfg.on{vs, ds, b, r} : M.Cfg}) -> G:
  K.none.some(M.Rest, G, r, Equal.cong(M.Cfg, Maybe<&2, M.Rest>, c => Tu.rest.of(c), M.Cfg.end{o}, M.Cfg.on{vs, ds, b, r}, e))

def first(xs: M.Bytes(), d: Pa.Bs()) -> Pa.Bs():
  match xs:
    case Nil{}:
      d
    case Con{x, _}:
      x

def tail(xs: M.Bytes()) -> M.Bytes():
  match xs:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

# the first request is the last one of one
def only.one(pre: M.Bytes(), +q: Pa.Bs(), +qs: M.Bytes(), +p: Pa.Bs(), e: {[p] == List.append(&2, Pa.Bs(), pre, Con{q, qs}) : M.Bytes()}) -> K.P2({q == p : Pa.Bs()}, {qs == Nil{} : M.Bytes()}):
  match pre:
    case Nil{}:
      +e0 : {[p] == Con{q, qs} : M.Bytes()} = e
      (Equal.sym(Pa.Bs(), p, q, Equal.cong(M.Bytes(), Pa.Bs(), x => first(x, p), [p], Con{q, qs}, e0)), Equal.sym(M.Bytes(), Nil{}, qs, Equal.cong(M.Bytes(), M.Bytes(), x => tail(x), [p], Con{q, qs}, e0)))
    case Con{+a, +rest}:
      no.nil(K.P2({q == p : Pa.Bs()}, {qs == Nil{} : M.Bytes()}), rest, q, qs, Equal.cong(M.Bytes(), M.Bytes(), x => tail(x), [p], Con{a, List.append(&2, Pa.Bs(), rest, Con{q, qs})}, e))

# no input came back
def none.left(gone: M.Bytes(), xs: M.Bytes(), e: {Nil{} == List.append(&2, Pa.Bs(), gone, xs) : M.Bytes()}) -> {xs == Nil{} : M.Bytes()}:
  match gone xs:
    case _ Nil{}:
      {==}
    case +g Con{+x, +rest}:
      no.nil({Con{x, rest} == Nil{} : M.Bytes()}, g, x, rest, e)

# a and b: one is the other and some more
def Order(+a: Nat, +b: Nat) -> Data:
  Either<&2, &2, Sigma<&2, &2, Nat, d => {a == Nat.add(b, d) : Nat}>, Sigma<&2, &2, Nat, d => {b == Nat.add(1n+a, d) : Nat}>>

def order.up(+a: Nat, +b: Nat, h: Order(a, b)) -> Order(1n+a, 1n+b):
  match h:
    case Inl{(+d, +e)}:
      Inl{(d, Equal.cong(Nat, Nat, x => 1n+x, a, Nat.add(b, d), e))}
    case Inr{(+d, +e)}:
      Inr{(d, Equal.cong(Nat, Nat, x => 1n+x, b, Nat.add(1n+a, d), e))}

def order(a: Nat, b: Nat) -> Order(a, b):
  match a b:
    case +a0 0n:
      Inl{(a0, {==})}
    case 0n 1n++q:
      Inr{(q, {==})}
    case 1n++p 1n++q:
      order.up(p, q, order(p, q))

# The model goes on
# -----------------

def on.ok(+vs: List<&2, U32>, +ds: Mm.Buffers, +b: Nat, +r: M.Rest) -> {Tu.is_bad(M.Cfg.on{vs, ds, b, r}) == False{} : Bool}:
  {==}

def works.of(+i: Nat, +words: Nat, +g: U32, +most: U32, +n: Nat, +ts: List<&2, Sv.Spirv.Round>, +x: Sv.Spirv.Next, +c0: M.Cfg, +vs: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +r: M.Rest, +er: {M.Rest.reqs(r) == Nil{} : M.Bytes()}, +f: Nat, +long: L.Le(Lw.Long(f, ts), n),
  h: Sl.Meets(i, words, g, most, n, ts, x, c0, M.Cfg.on{vs, m, b, r})) -> {Sl.Adv(i, f, Lw.Host(words, g, most), x) == Sl.Ends(Oc.Outcome.not_done{}) : Sl.Slice()}:
  match h:
    case Inl{(_, (_, (+n1, (+ds, (_, (+us, (+gs, (+xs, (+q, (+qs, ((_, (_, (_, +e1))), _)))))))))))}:
      never.quiet({Sl.Adv(i, f, Lw.Host(words, g, most), x) == Sl.Ends(Oc.Outcome.not_done{}) : Sl.Slice()}, n1, Mm.Buffers.settle(ds), us, gs, xs, q, qs, most, vs, m, b, r, er, e1)
    case Inr{Inl{(_, (+o, ((_, +ec), _)))}}:
      end.on({Sl.Adv(i, f, Lw.Host(words, g, most), x) == Sl.Ends(Oc.Outcome.not_done{}) : Sl.Slice()}, o, vs, m, b, r, Equal.sym(M.Cfg, M.Cfg.on{vs, m, b, r}, M.Cfg.end{o}, ec))
    case Inr{Inr{(_, (_, go))}}:
      go(f)(long)

# LEMMA
def works(+i: Nat, +words: Nat, +g: U32, +most: U32, +few: L.Le(Lw.Single(), words), +some: R.Yes(U32.is_lt(0, g)), +n: Nat, +ds: Mm.Buffers, +os: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(),
  +vs: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +r: M.Rest, +er: {M.Rest.reqs(r) == Nil{} : M.Bytes()}, +e: {M.Steps(n, M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, xs, Nil{}}), most) == M.Cfg.on{vs, m, b, r} : M.Cfg}, +f: Nat, +long: L.Le(Lw.Long(f, ts), n)) ->
  {Sl.Adv(i, f, Lw.Host(words, g, most), Sl.Next(words, g, most, ds, os, ts, gs, xs, Nil{})) == Sl.Ends(Oc.Outcome.not_done{}) : Sl.Slice()}:
  works.of(i, words, g, most, n, ts, Sl.Next(words, g, most, ds, os, ts, gs, xs, Nil{}), M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, xs, Nil{}}), vs, m, b, r, er, f, long,
    Sl.meets(n, i, words, g, most, few, some, n, K.le.refl(n), ds, os, ts, gs, xs, M.Cfg.on{vs, m, b, r}, {==}, e))

# u steps come to s, and more steps change nothing
def Comes(+i: Nat, +words: Nat, +g: U32, +most: U32, +bound: Nat, +x: Sv.Spirv.Next, +s: Sl.Slice()) -> Type:
  Sigma<&2, &1, Nat, u => Sigma<&2, &1, L.Le(u, bound), _ => @+f: Nat -> {Sl.Adv(i, Nat.add(u, f), Lw.Host(words, g, most), x) == s : Sl.Slice()}>>

# where the first request is: not before the quiet state after a steps
def early.no(-G: Type, +n0: Nat, +d: Nat, +a: Nat, +c0: M.Cfg, +m: Mm.Buffers, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), +q: Pa.Bs(), +qs: M.Bytes(), +most: U32, +vs: List<&2, U32>, +ds: Mm.Buffers, +b: Nat, +r: M.Rest, +er: {M.Rest.reqs(r) == Nil{} : M.Bytes()},
  +ea: {a == Nat.add(n0, d) : Nat}, +e0: {M.Steps(n0, c0, most) == M.Next(m, M.Rest{ts, gs, xs, Con{q, qs}}) : M.Cfg}, +e: {M.Steps(a, c0, most) == M.Cfg.on{vs, ds, b, r} : M.Cfg}) -> G:
  never.quiet(G, d, m, ts, gs, xs, q, qs, most, vs, ds, b, r, er,
    Equal.trans(M.Cfg, M.Steps(d, M.Next(m, M.Rest{ts, gs, xs, Con{q, qs}}), most), M.Steps(Nat.add(n0, d), c0, most), M.Cfg.on{vs, ds, b, r},
      Equal.sym(M.Cfg, M.Steps(Nat.add(n0, d), c0, most), M.Steps(d, M.Next(m, M.Rest{ts, gs, xs, Con{q, qs}}), most), (%e0 : {M.Steps(Nat.add(n0, d), c0, most) == M.Steps(d, _, most) : M.Cfg}; Sl.steps.add(n0, d, c0, most))),
      (%ea : {M.Steps(_, c0, most) == M.Cfg.on{vs, ds, b, r} : M.Cfg}; e)))

# d steps after the state c1, which the model has after a steps
def after(+a: Nat, +d: Nat, +n0: Nat, +c0: M.Cfg, +c1: M.Cfg, +c2: M.Cfg, +most: U32, +en: {n0 == Nat.add(a, d) : Nat}, +e1: {M.Steps(a, c0, most) == c1 : M.Cfg}, +e0: {M.Steps(n0, c0, most) == c2 : M.Cfg}) -> {M.Steps(d, c1, most) == c2 : M.Cfg}:
  %e1 : {M.Steps(d, _, most) == c2 : M.Cfg}
  Equal.trans(M.Cfg, M.Steps(d, M.Steps(a, c0, most), most), M.Steps(Nat.add(a, d), c0, most), c2, Equal.sym(M.Cfg, M.Steps(Nat.add(a, d), c0, most), M.Steps(d, M.Steps(a, c0, most), most), Sl.steps.add(a, d, c0, most)),
    (%en : {M.Steps(_, c0, most) == c2 : M.Cfg}; e0))

def late.no.of(-G: Type, +d: Nat, +o: Oc.Outcome, +m: Mm.Buffers, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes(), +most: U32, +e: {M.Steps(d, M.Cfg.end{o}, most) == M.Next(m, M.Rest{ts, gs, xs, qs}) : M.Cfg}, v: View(m, ts, gs, xs, qs)) -> G:
  (_, (+vs, (+ds, +ev))) = v
  end.on(G, o, vs, ds, 1n+Sv.Spirv.turn(ts), M.Rest{Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs}, Equal.trans(M.Cfg, M.Cfg.end{o}, M.Steps(d, M.Cfg.end{o}, most), M.Cfg.on{vs, ds, 1n+Sv.Spirv.turn(ts), M.Rest{Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs}},
    Equal.sym(M.Cfg, M.Steps(d, M.Cfg.end{o}, most), M.Cfg.end{o}, Tu.ended(d, o, most)), Equal.trans(M.Cfg, M.Steps(d, M.Cfg.end{o}, most), M.Next(m, M.Rest{ts, gs, xs, qs}), M.Cfg.on{vs, ds, 1n+Sv.Spirv.turn(ts), M.Rest{Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs}}, e, ev)))

def late.no(-G: Type, +d: Nat, +o: Oc.Outcome, +n1: Nat, +m: Mm.Buffers, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes(), +most: U32, +e1: {M.Steps(n1, M.Next(m, M.Rest{ts, gs, xs, qs}), most) == M.Cfg.end{o} : M.Cfg},
  +e: {M.Steps(d, M.Cfg.end{o}, most) == M.Next(m, M.Rest{ts, gs, xs, qs}) : M.Cfg}) -> G:
  late.no.of(G, d, o, m, ts, gs, xs, qs, most, e, view(n1, m, ts, gs, xs, qs, most, M.Cfg.end{o}, {==}, e1))

def stops.asked(-G: Type, +a: Nat, +n0: Nat, +n1: Nat, +c0: M.Cfg, +m0: Mm.Buffers, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), +q: Pa.Bs(), +qs: M.Bytes(), +most: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +r: M.Rest, +er: {M.Rest.reqs(r) == Nil{} : M.Bytes()},
  +e: {M.Steps(a, c0, most) == M.Cfg.on{vs, m, b, r} : M.Cfg}, +o: Oc.Outcome, +end: {M.Steps(1n+a, c0, most) == M.Cfg.end{o} : M.Cfg}, +e0: {M.Steps(n0, c0, most) == M.Next(m0, M.Rest{ts, gs, xs, Con{q, qs}}) : M.Cfg}, +e1: {M.Steps(n1, M.Next(m0, M.Rest{ts, gs, xs, Con{q, qs}}), most) == M.Cfg.end{o} : M.Cfg}, w: Order(a, n0)) -> G:
  match w:
    case Inl{(+d, +ed)}:
      early.no(G, n0, d, a, c0, m0, ts, gs, xs, q, qs, most, vs, m, b, r, er, ed, e0, e)
    case Inr{(+d, +ed)}:
      late.no(G, d, o, n1, m0, ts, gs, xs, Con{q, qs}, most, e1, after(1n+a, d, n0, c0, M.Cfg.end{o}, M.Next(m0, M.Rest{ts, gs, xs, Con{q, qs}}), most, ed, end, e0))

def out(c: M.Cfg, d: Oc.Outcome) -> Oc.Outcome:
  match c:
    case M.Cfg.end{o}:
      o
    case _:
      d

def end.inj(+o: Oc.Outcome, +p: Oc.Outcome, e: {M.Cfg.end{o} == M.Cfg.end{p} : M.Cfg}) -> {p == o : Oc.Outcome}:
  Equal.sym(Oc.Outcome, o, p, Equal.cong(M.Cfg, Oc.Outcome, c => out(c, o), M.Cfg.end{o}, M.Cfg.end{p}, e))

def stops.of(+i: Nat, +words: Nat, +g: U32, +most: U32, +a: Nat, +ts: List<&2, Sv.Spirv.Round>, +x: Sv.Spirv.Next, +c0: M.Cfg, +vs: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +r: M.Rest, +er: {M.Rest.reqs(r) == Nil{} : M.Bytes()}, +e: {M.Steps(a, c0, most) == M.Cfg.on{vs, m, b, r} : M.Cfg}, +o: Oc.Outcome,
  +end: {M.Steps(1n+a, c0, most) == M.Cfg.end{o} : M.Cfg}, h: Sl.Meets(i, words, g, most, 1n+a, ts, x, c0, M.Cfg.end{o})) -> Comes(i, words, g, most, Lw.Bound(1n+a, Lw.Peak(g, ts)), x, Sl.Ends(o)):
  match h:
    case Inl{(_, (+n0, (+n1, (+ds, (_, (+us, (+gs, (+xs, (+q, (+qs, ((_, (_, (+e0, +e1))), _)))))))))))}:
      stops.asked(Comes(i, words, g, most, Lw.Bound(1n+a, Lw.Peak(g, ts)), x, Sl.Ends(o)), a, n0, n1, c0, Mm.Buffers.settle(ds), us, gs, xs, q, qs, most, vs, m, b, r, er, e, o, end, e0, e1, order(a, n0))
    case Inr{Inl{(+u, (+p, ((+hu, +ec), go)))}}:
      %end.inj(o, p, ec) : Comes(i, words, g, most, Lw.Bound(1n+a, Lw.Peak(g, ts)), x, Sl.Ends(_))
      (u, (hu, go))
    case Inr{Inr{(+q, ((+no, _), _))}}:
      K.none.some(M.Rest, Comes(i, words, g, most, Lw.Bound(1n+a, Lw.Peak(g, ts)), x, Sl.Ends(o)), q, no)

# LEMMA
def stops(+i: Nat, +words: Nat, +g: U32, +most: U32, +few: L.Le(Lw.Single(), words), +some: R.Yes(U32.is_lt(0, g)), +a: Nat, +ds: Mm.Buffers, +os: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(),
  +vs: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +r: M.Rest, +er: {M.Rest.reqs(r) == Nil{} : M.Bytes()}, +e: {M.Steps(a, M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, xs, Nil{}}), most) == M.Cfg.on{vs, m, b, r} : M.Cfg}, +o: Oc.Outcome,
  +end: {M.Steps(1n+a, M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, xs, Nil{}}), most) == M.Cfg.end{o} : M.Cfg}) ->
  Comes(i, words, g, most, Lw.Bound(1n+a, Lw.Peak(g, ts)), Sl.Next(words, g, most, ds, os, ts, gs, xs, Nil{}), Sl.Ends(o)):
  stops.of(i, words, g, most, a, ts, Sl.Next(words, g, most, ds, os, ts, gs, xs, Nil{}), M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, xs, Nil{}}), vs, m, b, r, er, e, o, end,
    Sl.meets(1n+a, i, words, g, most, few, some, 1n+a, K.le.refl(1n+a), ds, os, ts, gs, xs, M.Cfg.end{o}, {==}, end))

# The first request
# -----------------

# the host is at the start of a dispatch with the request q, from which the model comes to c in j steps, fewer than k
def Waits(+i: Nat, +words: Nat, +g: U32, +most: U32, +bound: Nat, +k: Nat, +x: Sv.Spirv.Next, +q: Pa.Bs(), +c: M.Cfg) -> Type:
  Sigma<&2, &1, Mm.Buffers, ds => Sigma<&2, &1, List<&2, Nat>, os => Sigma<&2, &1, List<&2, Sv.Spirv.Round>, ts => Sigma<&2, &1, Sr.Grows(), gs => Sigma<&2, &1, Nat, j =>
    Sigma<&2, &1, K.P2({Sv.Spirv.control(ds, 1) == 0 : U32}, K.P2(L.Le(1n+j, k), {M.Steps(j, M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, Nil{}, [q]}), most) == c : M.Cfg})), _ =>
      Comes(i, words, g, most, bound, x, Some{H.Pulse.reply{Live(words, g, most, ds, os, ts, gs), q}})>>>>>>

def request.ins(+s: M.Rest, +r: M.Rest, +xs: M.Bytes(), +ei: {M.Rest.ins(r) == Nil{} : M.Bytes()}, +es: {M.Rest.ins(s) == xs : M.Bytes()}, h: Pa.Past(r, s)) -> {xs == Nil{} : M.Bytes()}:
  (_, (+gone, +e)) = h
  none.left(gone, xs, (%es : {Nil{} == List.append(&2, Pa.Bs(), gone, _) : M.Bytes()}; Equal.trans(M.Bytes(), Nil{}, M.Rest.ins(r), List.append(&2, Pa.Bs(), gone, M.Rest.ins(s)), Equal.sym(M.Bytes(), M.Rest.ins(r), Nil{}, ei), e)))

def request.one(+s: M.Rest, +r: M.Rest, +p: Pa.Bs(), +ps: M.Bytes(), +q: Pa.Bs(), +es: {M.Rest.reqs(s) == Con{p, ps} : M.Bytes()}, +eq: {M.Rest.reqs(r) == [q] : M.Bytes()}, h: Pa.Past(s, r)) -> K.P2({p == q : Pa.Bs()}, {ps == Nil{} : M.Bytes()}):
  ((+pre, +e), _) = h
  only.one(pre, p, ps, q, (%es : {[q] == List.append(&2, Pa.Bs(), pre, _) : M.Bytes()}; Equal.trans(M.Bytes(), [q], M.Rest.reqs(r), List.append(&2, Pa.Bs(), pre, M.Rest.reqs(s)), Equal.sym(M.Bytes(), M.Rest.reqs(r), [q], eq), e)))

# the request of the start is q, and no input is left there
def request(+d: Nat, +n1: Nat, +m0: Mm.Buffers, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), +p: Pa.Bs(), +ps: M.Bytes(), +most: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +r: M.Rest, +ei: {M.Rest.ins(r) == Nil{} : M.Bytes()},
  +ws: List<&2, U32>, +m3: Mm.Buffers, +b3: Nat, +r3: M.Rest, +q: Pa.Bs(), +eq: {M.Rest.reqs(r3) == [q] : M.Bytes()}, +ed: {M.Steps(d, M.Cfg.on{vs, m, b, r}, most) == M.Next(m0, M.Rest{ts, gs, xs, Con{p, ps}}) : M.Cfg},
  +e1: {M.Steps(n1, M.Next(m0, M.Rest{ts, gs, xs, Con{p, ps}}), most) == M.Cfg.on{ws, m3, b3, r3} : M.Cfg}, v: View(m0, ts, gs, xs, Con{p, ps})) ->
  K.P2({Sv.Spirv.control(m0, 1) == 0 : U32}, K.P2({xs == Nil{} : M.Bytes()}, K.P2({p == q : Pa.Bs()}, {ps == Nil{} : M.Bytes()}))):
  (+one, (+us, (+mv, +ev))) = v
  (one, (request.ins(M.Rest{Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, Con{p, ps}}, r, xs, ei, {==},
      (%ev : Pa.Grown(r, _); %ed : Pa.Grown(r, _); Pa.steps.past(d, r, M.Cfg.on{vs, m, b, r}, most, Pa.self(r)))),
    request.one(M.Rest{Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, Con{p, ps}}, r3, p, ps, q, {==}, eq,
      (%e1 : Pa.Grown(M.Rest{Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, Con{p, ps}}, _);
        Pa.steps.past(n1, M.Rest{Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, Con{p, ps}}, M.Next(m0, M.Rest{ts, gs, xs, Con{p, ps}}), most, Pa.next.past(m0, M.Rest{Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, Con{p, ps}}, ts, gs, xs, Con{p, ps}, Pa.self(M.Rest{Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, Con{p, ps}})))))))

def cancel(a: Nat, +b: Nat, +c: Nat, e: {Nat.add(a, b) == Nat.add(a, c) : Nat}) -> {b == c : Nat}:
  match a:
    case 0n:
      e
    case 1n++p:
      cancel(p, b, c, Equal.cong(Nat, Nat, x => K.pred(x), 1n+Nat.add(p, b), 1n+Nat.add(p, c), e))

# fewer than k steps are left
def left(+a: Nat, +d: Nat, +n0: Nat, +n1: Nat, +k: Nat, +en: {Nat.add(a, k) == Nat.add(n0, n1) : Nat}, +ed: {n0 == Nat.add(1n+a, d) : Nat}) -> L.Le(1n+n1, k):
  %Equal.sym(Nat, k, Nat.add(1n+d, n1), cancel(a, k, Nat.add(1n+d, n1), Equal.trans(Nat, Nat.add(a, k), Nat.add(n0, n1), Nat.add(a, Nat.add(1n+d, n1)), en,
    (%Equal.sym(Nat, n0, Nat.add(1n+a, d), ed) : {Nat.add(_, n1) == Nat.add(a, Nat.add(1n+d, n1)) : Nat};
      Equal.trans(Nat, Nat.add(Nat.add(1n+a, d), n1), 1n+Nat.add(a, Nat.add(d, n1)), Nat.add(a, Nat.add(1n+d, n1)), Equal.cong(Nat, Nat, x => 1n+x, Nat.add(Nat.add(a, d), n1), Nat.add(a, Nat.add(d, n1)), K.add.assoc(a, d, n1)),
        Equal.sym(Nat, Nat.add(a, 1n+Nat.add(d, n1)), 1n+Nat.add(a, Nat.add(d, n1)), K.add.succ(a, Nat.add(d, n1)))))))) : L.Le(1n+n1, _)
  K.le.right(d, n1)

def asks.at(+i: Nat, +words: Nat, +g: U32, +most: U32, +bound: Nat, +k: Nat, +x: Sv.Spirv.Next, +n1: Nat, +ds: Mm.Buffers, +os: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), +p: Pa.Bs(), +ps: M.Bytes(), +q: Pa.Bs(), +c: M.Cfg, +u: Nat, +hu: L.Le(u, bound), +hk: L.Le(1n+n1, k),
  +e1: {M.Steps(n1, M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, xs, Con{p, ps}}), most) == c : M.Cfg}, go: @+f: Nat -> {Sl.Adv(i, Nat.add(u, f), Lw.Host(words, g, most), x) == Sl.Adv(i, f, Lw.Host(words, g, most), Sl.Next(words, g, most, ds, os, ts, gs, xs, Con{p, ps})) : Sl.Slice()},
  h: K.P2({Sv.Spirv.control(Mm.Buffers.settle(ds), 1) == 0 : U32}, K.P2({xs == Nil{} : M.Bytes()}, K.P2({p == q : Pa.Bs()}, {ps == Nil{} : M.Bytes()})))) -> Waits(i, words, g, most, bound, k, x, q, c):
  (+one, (+ex, (+ep, +es))) = h
  +one1 = R.only(ds, one)
  (ds, (os, (ts, (gs, (n1, ((one1, (hk, (%ep : {M.Steps(n1, M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, Nil{}, [_]}), most) == c : M.Cfg}; %es : {M.Steps(n1, M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, Nil{}, Con{p, _}}), most) == c : M.Cfg};
      %ex : {M.Steps(n1, M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, _, Con{p, ps}}), most) == c : M.Cfg}; e1))),
    (u, (hu, +f => Equal.trans(Sl.Slice(), Sl.Adv(i, Nat.add(u, f), Lw.Host(words, g, most), x), Sl.Adv(i, f, Lw.Host(words, g, most), Sl.Next(words, g, most, ds, os, ts, gs, xs, Con{p, ps})), Some{H.Pulse.reply{Live(words, g, most, ds, os, ts, gs), q}}, go(f),
      (%Equal.sym(M.Bytes(), xs, Nil{}, ex) : {Sl.Adv(i, f, Lw.Host(words, g, most), Sl.Next(words, g, most, ds, os, ts, gs, _, Con{p, ps})) == Some{H.Pulse.reply{Live(words, g, most, ds, os, ts, gs), q}} : Sl.Slice()};
        %Equal.sym(Pa.Bs(), p, q, ep) : {Sl.Adv(i, f, Lw.Host(words, g, most), Sl.Next(words, g, most, ds, os, ts, gs, Nil{}, Con{_, ps})) == Some{H.Pulse.reply{Live(words, g, most, ds, os, ts, gs), q}} : Sl.Slice()};
        %Equal.sym(M.Bytes(), ps, Nil{}, es) : {Sl.Adv(i, f, Lw.Host(words, g, most), Sl.Next(words, g, most, ds, os, ts, gs, Nil{}, Con{q, _})) == Some{H.Pulse.reply{Live(words, g, most, ds, os, ts, gs), q}} : Sl.Slice()};
        replies(i, f, words, g, most, ds, os, ts, gs, q, one1)))))))))))

def asks.where(+i: Nat, +words: Nat, +g: U32, +most: U32, +bound: Nat, +a: Nat, +k: Nat, +x: Sv.Spirv.Next, +c0: M.Cfg, +vs: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +r: M.Rest, +ei: {M.Rest.ins(r) == Nil{} : M.Bytes()}, +er: {M.Rest.reqs(r) == Nil{} : M.Bytes()}, +e: {M.Steps(a, c0, most) == M.Cfg.on{vs, m, b, r} : M.Cfg},
  +ws: List<&2, U32>, +m3: Mm.Buffers, +b3: Nat, +r3: M.Rest, +q: Pa.Bs(), +eq: {M.Rest.reqs(r3) == [q] : M.Bytes()}, +n0: Nat, +n1: Nat, +ds: Mm.Buffers, +os: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), +p: Pa.Bs(), +ps: M.Bytes(), +u: Nat, +hu: L.Le(u, bound),
  +en: {Nat.add(a, k) == Nat.add(n0, n1) : Nat}, +e0: {M.Steps(n0, c0, most) == M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, xs, Con{p, ps}}) : M.Cfg}, +e1: {M.Steps(n1, M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, xs, Con{p, ps}}), most) == M.Cfg.on{ws, m3, b3, r3} : M.Cfg},
  go: @+f: Nat -> {Sl.Adv(i, Nat.add(u, f), Lw.Host(words, g, most), x) == Sl.Adv(i, f, Lw.Host(words, g, most), Sl.Next(words, g, most, ds, os, ts, gs, xs, Con{p, ps})) : Sl.Slice()}, w: Order(a, n0)) -> Waits(i, words, g, most, bound, k, x, q, M.Cfg.on{ws, m3, b3, r3}):
  match w:
    case Inl{(+d, +ed)}:
      early.no(Waits(i, words, g, most, bound, k, x, q, M.Cfg.on{ws, m3, b3, r3}), n0, d, a, c0, Mm.Buffers.settle(ds), ts, gs, xs, p, ps, most, vs, m, b, r, er, ed, e0, e)
    case Inr{(+d, +ed)}:
      asks.at(i, words, g, most, bound, k, x, n1, ds, os, ts, gs, xs, p, ps, q, M.Cfg.on{ws, m3, b3, r3}, u, hu, left(a, d, n0, n1, k, en, ed), e1, go,
        request(1n+d, n1, Mm.Buffers.settle(ds), ts, gs, xs, p, ps, most, vs, m, b, r, ei, ws, m3, b3, r3, q, eq,
          after(a, 1n+d, n0, c0, M.Cfg.on{vs, m, b, r}, M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, xs, Con{p, ps}}), most, Equal.trans(Nat, n0, Nat.add(1n+a, d), Nat.add(a, 1n+d), ed, Equal.sym(Nat, Nat.add(a, 1n+d), Nat.add(1n+a, d), K.add.succ(a, d))), e, e0), e1,
          view(n1, Mm.Buffers.settle(ds), ts, gs, xs, Con{p, ps}, most, M.Cfg.on{ws, m3, b3, r3}, {==}, e1)))

def quiet.asked(-G: Type, +r: M.Rest, +r3: M.Rest, +q: Pa.Bs(), +e: {Some{r3} == Some{r} : Maybe<&2, M.Rest>}, +er: {M.Rest.reqs(r) == Nil{} : M.Bytes()}, +eq: {M.Rest.reqs(r3) == [q] : M.Bytes()}) -> G:
  no.nil(G, Nil{}, q, Nil{}, Equal.trans(M.Bytes(), Nil{}, M.Rest.reqs(r), [q], Equal.sym(M.Bytes(), M.Rest.reqs(r), Nil{}, er), (%K.some.inj(M.Rest, r3, r, e) : {M.Rest.reqs(_) == [q] : M.Bytes()}; eq)))

def asks.of(+i: Nat, +words: Nat, +g: U32, +most: U32, +bound: Nat, +a: Nat, +k: Nat, +ts: List<&2, Sv.Spirv.Round>, +x: Sv.Spirv.Next, +c0: M.Cfg, +vs: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +r: M.Rest, +ei: {M.Rest.ins(r) == Nil{} : M.Bytes()}, +er: {M.Rest.reqs(r) == Nil{} : M.Bytes()}, +e: {M.Steps(a, c0, most) == M.Cfg.on{vs, m, b, r} : M.Cfg},
  +ws: List<&2, U32>, +m3: Mm.Buffers, +b3: Nat, +r3: M.Rest, +q: Pa.Bs(), +eq: {M.Rest.reqs(r3) == [q] : M.Bytes()},
  h: Either<&1, &1, Sl.Asked(i, words, g, most, bound, Nat.add(a, k), x, c0, M.Cfg.on{ws, m3, b3, r3}), Either<&1, &1, Sl.Over(i, words, g, most, bound, x, M.Cfg.on{ws, m3, b3, r3}), Sl.Inside(i, words, g, most, Nat.add(a, k), ts, x, M.Cfg.on{ws, m3, b3, r3})>>) ->
  Waits(i, words, g, most, bound, k, x, q, M.Cfg.on{ws, m3, b3, r3}):
  match h:
    case Inl{(+u, (+n0, (+n1, (+ds, (+os, (+us, (+gs, (+xs, (+p, (+ps, ((+hu, (+en, (+e0, +e1))), go)))))))))))}:
      asks.where(i, words, g, most, bound, a, k, x, c0, vs, m, b, r, ei, er, e, ws, m3, b3, r3, q, eq, n0, n1, ds, os, us, gs, xs, p, ps, u, hu, en, e0, e1, go, order(a, n0))
    case Inr{Inl{(_, (+o, ((_, +ec), _)))}}:
      end.on(Waits(i, words, g, most, bound, k, x, q, M.Cfg.on{ws, m3, b3, r3}), o, ws, m3, b3, r3, Equal.sym(M.Cfg, M.Cfg.on{ws, m3, b3, r3}, M.Cfg.end{o}, ec))
    case Inr{Inr{(+p, ((+e1, +e2), _))}}:
      quiet.asked(Waits(i, words, g, most, bound, k, x, q, M.Cfg.on{ws, m3, b3, r3}), p, r3, q, e1, e2, eq)

# LEMMA. After a steps no input is left and there is no request, and k steps later there is one
def asks(+i: Nat, +words: Nat, +g: U32, +most: U32, +few: L.Le(Lw.Single(), words), +some: R.Yes(U32.is_lt(0, g)), +a: Nat, +k: Nat, +ds: Mm.Buffers, +os: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(),
  +vs: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +r: M.Rest, +ei: {M.Rest.ins(r) == Nil{} : M.Bytes()}, +er: {M.Rest.reqs(r) == Nil{} : M.Bytes()}, +e: {M.Steps(a, M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, xs, Nil{}}), most) == M.Cfg.on{vs, m, b, r} : M.Cfg},
  +ws: List<&2, U32>, +m3: Mm.Buffers, +b3: Nat, +r3: M.Rest, +q: Pa.Bs(), +eq: {M.Rest.reqs(r3) == [q] : M.Bytes()}, +e3: {M.Steps(k, M.Cfg.on{vs, m, b, r}, most) == M.Cfg.on{ws, m3, b3, r3} : M.Cfg}) ->
  Waits(i, words, g, most, Lw.Bound(Nat.add(a, k), Lw.Peak(g, ts)), k, Sl.Next(words, g, most, ds, os, ts, gs, xs, Nil{}), q, M.Cfg.on{ws, m3, b3, r3}):
  asks.of(i, words, g, most, Lw.Bound(Nat.add(a, k), Lw.Peak(g, ts)), a, k, ts, Sl.Next(words, g, most, ds, os, ts, gs, xs, Nil{}), M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, xs, Nil{}}), vs, m, b, r, ei, er, e, ws, m3, b3, r3, q, eq,
    Sl.meets(Nat.add(a, k), i, words, g, most, few, some, Nat.add(a, k), K.le.refl(Nat.add(a, k)), ds, os, ts, gs, xs, M.Cfg.on{ws, m3, b3, r3}, {==},
      Equal.trans(M.Cfg, M.Steps(Nat.add(a, k), M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, xs, Nil{}}), most), M.Steps(k, M.Steps(a, M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, xs, Nil{}}), most), most), M.Cfg.on{ws, m3, b3, r3},
        Sl.steps.add(a, k, M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, xs, Nil{}}), most), (%Equal.sym(M.Cfg, M.Steps(a, M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, xs, Nil{}}), most), M.Cfg.on{vs, m, b, r}, e) : {M.Steps(k, _, most) == M.Cfg.on{ws, m3, b3, r3} : M.Cfg}; e3))))

# Other inputs
# ------------

def shift.of(+xs: M.Bytes(), +ps: M.Bytes(), +vs: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +ys: M.Bytes(), +qs: M.Bytes(), +ws: List<&2, U32>, +ds: Mm.Buffers, +a: Nat, +us: List<&2, Sv.Spirv.Round>, +hs: Sr.Grows(), +zs: M.Bytes(), +os: M.Bytes(),
  e: {M.Cfg.on{vs, m, b, M.Rest{ts, gs, ys, qs}} == M.Cfg.on{ws, ds, a, M.Rest{us, hs, zs, os}} : M.Cfg}) -> {M.Cfg.on{vs, m, b, M.Rest{ts, gs, xs, ps}} == M.Cfg.on{ws, ds, a, M.Rest{us, hs, xs, ps}} : M.Cfg}:
  Equal.cong(M.Cfg, M.Cfg, c => Pa.Shift(xs, ps, c), M.Cfg.on{vs, m, b, M.Rest{ts, gs, ys, qs}}, M.Cfg.on{ws, ds, a, M.Rest{us, hs, zs, os}}, e)

def Steady(+k: Nat, +qs: M.Bytes(), +xs: M.Bytes(), +ps: M.Bytes(), +most: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, +a: Nat, +us: List<&2, Sv.Spirv.Round>, +hs: Sr.Grows(), +zs: M.Bytes()) -> Type:
  @+vs: List<&2, U32> -> @+m: Mm.Buffers -> @+b: Nat -> @+ts: List<&2, Sv.Spirv.Round> -> @+gs: Sr.Grows() -> @+e: {M.Steps(k, M.Cfg.on{vs, m, b, M.Rest{ts, gs, Nil{}, qs}}, most) == M.Cfg.on{ws, ds, a, M.Rest{us, hs, zs, qs}} : M.Cfg} ->
    {M.Steps(k, M.Cfg.on{vs, m, b, M.Rest{ts, gs, xs, ps}}, most) == M.Cfg.on{ws, ds, a, M.Rest{us, hs, xs, ps}} : M.Cfg}

def steady.next(c: M.Cfg, +d: M.Cfg, +k: Nat, +qs: M.Bytes(), +xs: M.Bytes(), +ps: M.Bytes(), +most: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, +a: Nat, +us: List<&2, Sv.Spirv.Round>, +hs: Sr.Grows(), +zs: M.Bytes(),
  s: Pa.Same(qs, xs, ps, c, d), +e: {M.Steps(k, c, most) == M.Cfg.on{ws, ds, a, M.Rest{us, hs, zs, qs}} : M.Cfg}, ih: Steady(k, qs, xs, ps, most, ws, ds, a, us, hs, zs)) -> {M.Steps(k, d, most) == M.Cfg.on{ws, ds, a, M.Rest{us, hs, xs, ps}} : M.Cfg}:
  match c s:
    case M.Cfg.on{+vs, +m, +b, M.Rest{+ts, +gs, +ys, +os}} Inl{(+q, +eo)}:
      Pa.no.return({M.Steps(k, d, most) == M.Cfg.on{ws, ds, a, M.Rest{us, hs, xs, ps}} : M.Cfg}, k, M.Cfg.on{vs, m, b, M.Rest{ts, gs, ys, os}}, vs, m, b, M.Rest{ts, gs, ys, os}, q, qs, ws, ds, a, M.Rest{us, hs, zs, qs}, most, {==}, eo, e, {==})
    case M.Cfg.on{+vs, +m, +b, M.Rest{+ts, +gs, +ys, +os}} Inr{(+ey, (+eo, +ed))}:
      %Equal.sym(M.Cfg, d, M.Cfg.on{vs, m, b, M.Rest{ts, gs, xs, ps}}, ed) : {M.Steps(k, _, most) == M.Cfg.on{ws, ds, a, M.Rest{us, hs, xs, ps}} : M.Cfg}
      ih(vs)(m)(b)(ts)(gs)((%ey : {M.Steps(k, M.Cfg.on{vs, m, b, M.Rest{ts, gs, _, qs}}, most) == M.Cfg.on{ws, ds, a, M.Rest{us, hs, zs, qs}} : M.Cfg}; %eo : {M.Steps(k, M.Cfg.on{vs, m, b, M.Rest{ts, gs, ys, _}}, most) == M.Cfg.on{ws, ds, a, M.Rest{us, hs, zs, qs}} : M.Cfg}; e))
    case M.Cfg.end{+o} _:
      end.on({M.Steps(k, d, most) == M.Cfg.on{ws, ds, a, M.Rest{us, hs, xs, ps}} : M.Cfg}, o, ws, ds, a, M.Rest{us, hs, zs, qs}, Equal.trans(M.Cfg, M.Cfg.end{o}, M.Steps(k, M.Cfg.end{o}, most), M.Cfg.on{ws, ds, a, M.Rest{us, hs, zs, qs}}, Equal.sym(M.Cfg, M.Steps(k, M.Cfg.end{o}, most), M.Cfg.end{o}, Tu.ended(k, o, most)), e))
    case M.Cfg.bad{} _:
      Tu.not_bad({M.Steps(k, d, most) == M.Cfg.on{ws, ds, a, M.Rest{us, hs, xs, ps}} : M.Cfg}, k, most, M.Cfg.on{ws, ds, a, M.Rest{us, hs, zs, qs}}, e, {==})

# a run without an input that makes no request
def steady(k: Nat, +qs: M.Bytes(), +xs: M.Bytes(), +ps: M.Bytes(), +most: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, +a: Nat, +us: List<&2, Sv.Spirv.Round>, +hs: Sr.Grows(), +zs: M.Bytes()) -> Steady(k, qs, xs, ps, most, ws, ds, a, us, hs, zs):
  match k:
    case 0n:
      +vs => +m => +b => +ts => +gs => +e => shift.of(xs, ps, vs, m, b, ts, gs, Nil{}, qs, ws, ds, a, us, hs, zs, qs, e)
    case 1n++p:
      +vs => +m => +b => +ts => +gs => +e => steady.next(M.Step.on(Me.At(U32, vs, 0, 0), vs, m, b, M.Rest{ts, gs, Nil{}, qs}, most), M.Step.on(Me.At(U32, vs, 0, 0), vs, m, b, M.Rest{ts, gs, xs, ps}, most), p, qs, xs, ps, most, ws, ds, a, us, hs, zs,
        Pa.step.same(Me.At(U32, vs, 0, 0), vs, m, b, ts, gs, qs, xs, ps, most), e, steady(p, qs, xs, ps, most, ws, ds, a, us, hs, zs))

# LEMMA: from the start of a dispatch, the model comes with another input to the same place
def other(+k: Nat, +m0: Mm.Buffers, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +qs: M.Bytes(), +xs: M.Bytes(), +ps: M.Bytes(), +most: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, +a: Nat, +us: List<&2, Sv.Spirv.Round>, +hs: Sr.Grows(), +zs: M.Bytes(),
  +e: {M.Steps(k, M.Next(m0, M.Rest{ts, gs, Nil{}, qs}), most) == M.Cfg.on{ws, ds, a, M.Rest{us, hs, zs, qs}} : M.Cfg}) -> {M.Steps(k, M.Next(m0, M.Rest{ts, gs, xs, ps}), most) == M.Cfg.on{ws, ds, a, M.Rest{us, hs, xs, ps}} : M.Cfg}:
  steady.next(M.Next(m0, M.Rest{ts, gs, Nil{}, qs}), M.Next(m0, M.Rest{ts, gs, xs, ps}), k, qs, xs, ps, most, ws, ds, a, us, hs, zs, Pa.next.same(m0, ts, gs, qs, xs, ps), e, steady(k, qs, xs, ps, most, ws, ds, a, us, hs, zs))
