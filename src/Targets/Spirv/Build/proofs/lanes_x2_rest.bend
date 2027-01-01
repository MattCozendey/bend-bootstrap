# X2: the rest of a run in the first module
# =========================================
#
# The state of the first module has, as data, what happened so far (Way of ./lanes_x2.bend) and how many turns are enough (./lanes_x2_enough.bend). LEMMA rest: whatever the driver does from here on, the machine ends as Flow does.
# It is closed, so one may use it for each dispatch as often as one wants. LEMMA reach: after the steps of the way the machine is where the way says.

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Build/program.bend as Pr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../shared/target.bend as T
import ../../Model/impl.bend as Sv
import ../../Model/proofs/pages.bend as Mp0
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/once.bend as Oe
import ../../Machine/proofs/host/may.bend as May
import ../../Machine/proofs/host/slice.bend as Sl
import ../../tuning.bend as Tune
import ./lanes_four.bend as R
import ./lanes_x2.bend as X
import ./lanes_x2_enough.bend as En
import ./alone_x2.bend as Ax
import ./lanes_native.bend as Na
import ./lanes_may.bend as My
import ./lanes_x2_one.bend as O

# The answer of the host
# ----------------------

def MT() -> Data:
  Maybe<&2, X.Told>

def Nothing(x: MT()) -> Type:
  match x:
    case None{}:
      Unit
    case Some{_}:
      Empty

def no(-G: Type, +t: X.Told, h: {None{} == Some{t} : MT()}) -> G:
  Empty.absurd(G, (%h : Nothing(_); Unit{} : Empty))

def then(x: MT(), +ts: X.Rounds(), +gs: X.Grows()) -> Md.Cfg:
  match x:
    case Some{X.Told{+m, +xs, +qs}}:
      Md.Next(m, Md.Rest{ts, gs, xs, qs})
    case None{}:
      Md.Cfg.bad{}

def with(q: Maybe<&2, Mm.Buffers>, +xs: X.Bs(), +qs: X.Bs(), +ts: X.Rounds(), +gs: X.Grows()) -> {Md.Next.if(q, Md.Rest{ts, gs, xs, qs}) == then(X.Told.with(q, xs, qs), ts, gs) : Md.Cfg}:
  match q:
    case Some{+d}:
      {==}
    case None{}:
      {==}

def input(ok: Bool, +m: Mm.Buffers, +a: U32, +n: U32, +x: T.Bytes(), +xs: X.Bs(), +qs: X.Bs(), +ts: X.Rounds(), +gs: X.Grows(), +t: X.Told, h: {X.Told.input(ok, m, a, n, x, xs, qs) == Some{t} : MT()}) ->
  {Md.Input.if(ok, m, a, n, x, xs, ts, gs, qs) == then(X.Told.input(ok, m, a, n, x, xs, qs), ts, gs) : Md.Cfg}:
  match ok h:
    case True{} _:
      with(Sv.Spirv.put(m, a, n, x), Bool.pick(X.Bs(), Sv.Spirv.is_short(x, n), Con{x, xs}, xs), qs, ts, gs)
    case False{} h0:
      no({Md.Input.if(False{}, m, a, n, x, xs, ts, gs, qs) == Md.Cfg.bad{} : Md.Cfg}, t, h0)

def ask(x: Maybe<&2, T.Bytes()>, +m: Mm.Buffers, +xs: X.Bs(), +qs: X.Bs(), +ts: X.Rounds(), +gs: X.Grows()) -> {Md.Ask(x, m, Md.Rest{ts, gs, xs, qs}) == then(X.Told.ask(x, m, xs, qs), ts, gs) : Md.Cfg}:
  match x:
    case Some{+y}:
      {==}
    case None{}:
      {==}

def serve(k: X.Asking, +u: Mm.Buffers, +a: U32, +n: U32, xs: X.Bs(), +qs: X.Bs(), +most: U32, +ts: X.Rounds(), +gs: X.Grows(), +t: X.Told, h: {X.Answer(k, u, a, n, xs, qs, most) == Some{t} : MT()}) ->
  {Md.Serve(X.Asking.status(k), u, a, n, Md.Rest{ts, X.Asking.grows(k, gs), xs, qs}, most) == then(X.Answer(k, u, a, n, xs, qs, most), ts, gs) : Md.Cfg}:
  match k xs h:
    case X.Asking.none{} +ys _:
      {==}
    case X.Asking.input{} Con{+x, +ys} h0:
      input(Sv.Spirv.input.fits(List.length(&2, Word(8n), x)), u, a, n, x, ys, qs, ts, gs, t, h0)
    case X.Asking.input{} Nil{} h0:
      no({Md.Serve(1, u, a, n, Md.Rest{ts, gs, Nil{}, qs}, most) == Md.Cfg.bad{} : Md.Cfg}, t, h0)
    case X.Asking.said{} +ys _:
      ask(Sv.Spirv.said(u, a, n), u, ys, qs, ts, gs)
    case X.Asking.pages{+x} +ys _:
      with(Md.Granted(u, a, n, x, most), ys, qs, ts, gs)

# LEMMA: the host goes on with what it told
def answer(+k: X.Asking, +u: Mm.Buffers, +xs: X.Bs(), +qs: X.Bs(), +most: U32, +ts: X.Rounds(), +gs: X.Grows(), +m: Mm.Buffers, +xs1: X.Bs(), +qs1: X.Bs(), +s: {Sv.Spirv.control(u, 0) == X.Asking.status(k) : U32}, +h: {X.Served(k, u, xs, qs, most) == Some{X.Told{m, xs1, qs1}} : MT()}) ->
  {X.One.next(False{}, u, Md.Rest{ts, X.Asking.grows(k, gs), xs, qs}, most) == Md.Next(m, Md.Rest{ts, gs, xs1, qs1}) : Md.Cfg}:
  %Equal.sym(U32, Sv.Spirv.control(u, 0), X.Asking.status(k), s) : {Md.Serve(_, u, Sv.Spirv.control(u, 3), Sv.Spirv.control(u, 4), Md.Rest{ts, X.Asking.grows(k, gs), xs, qs}, most) == Md.Next(m, Md.Rest{ts, gs, xs1, qs1}) : Md.Cfg}
  Equal.trans(Md.Cfg, Md.Serve(X.Asking.status(k), u, Sv.Spirv.control(u, 3), Sv.Spirv.control(u, 4), Md.Rest{ts, X.Asking.grows(k, gs), xs, qs}, most), then(X.Served(k, u, xs, qs, most), ts, gs), Md.Next(m, Md.Rest{ts, gs, xs1, qs1}),
    serve(k, u, Sv.Spirv.control(u, 3), Sv.Spirv.control(u, 4), xs, qs, most, ts, gs, X.Told{m, xs1, qs1}, h), Equal.cong(MT(), Md.Cfg, x => then(x, ts, gs), X.Served(k, u, xs, qs, most), Some{X.Told{m, xs1, qs1}}, h))

# The way
# -------

# the rounds and the grows of the whole run, when ts and gs are those behind the way
def Ts(hs: X.Hops(), +ts: X.Rounds()) -> X.Rounds():
  match hs:
    case Nil{}:
      ts
    case Con{X.Hop.ran{+t, _, _}, hs1}:
      Ts(hs1, Con{Sv.Spirv.Round{t, N.from(Nu.n16(), 0n), False{}}, ts})
    case Con{X.Hop.host{_, _, _, _}, hs1}:
      Ts(hs1, ts)

def Gs(hs: X.Hops(), +gs: X.Grows()) -> X.Grows():
  match hs:
    case Nil{}:
      gs
    case Con{X.Hop.ran{_, _, _}, hs1}:
      Gs(hs1, gs)
    case Con{X.Hop.host{+k, _, _, _}, hs1}:
      Gs(hs1, X.Asking.grows(k, gs))

def Begin(+z: X.Fixed, +ts: X.Rounds(), +gs: X.Grows()) -> Md.Cfg:
  O.Begin(O.Fixed.code(z), X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z)), ts, gs)

def At(+hs: X.Hops(), +said: Bool, +z: X.Fixed, +m: Mm.Buffers, +xs: X.Bs(), +qs: X.Bs(), +ts: X.Rounds(), +gs: X.Grows()) -> Data:
  {Md.Steps(X.Way.steps(hs), Begin(z, Ts(hs, ts), Gs(hs, gs)), X.Fixed.most(z)) == X.One.next(said, m, Md.Rest{ts, gs, xs, qs}, X.Fixed.most(z)) : Md.Cfg}

def start(+z: X.Fixed, +m: Mm.Buffers, +xs: X.Bs(), +qs: X.Bs(), +ts: X.Rounds(), +gs: X.Grows(), +em: {m == Sv.Spirv.first(O.Fixed.code(z)) : Mm.Buffers}, +ex: {xs == Con{X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z))} : X.Bs()}, +eq: {qs == Nil{} : X.Bs()}) -> At(Nil{}, True{}, z, m, xs, qs, ts, gs):
  %Equal.sym(Mm.Buffers, m, Sv.Spirv.first(O.Fixed.code(z)), em) : At(Nil{}, True{}, z, _, xs, qs, ts, gs)
  %Equal.sym(X.Bs(), xs, Con{X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z))}, ex) : At(Nil{}, True{}, z, Sv.Spirv.first(O.Fixed.code(z)), _, qs, ts, gs)
  %Equal.sym(X.Bs(), qs, Nil{}, eq) : At(Nil{}, True{}, z, Sv.Spirv.first(O.Fixed.code(z)), Con{X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z))}, _, ts, gs)
  {==}

def ran(+t: Nat, +m0: Mm.Buffers, +ws: List<&2, U32>, +hs: X.Hops(), +z: X.Fixed, +m: Mm.Buffers, +xs: X.Bs(), +qs: X.Bs(), +ts: X.Rounds(), +gs: X.Grows(), +one: {Sv.Spirv.control(m0, 1) == 0 : U32}, +run: Oe.EndsIn(m0, t, ws, m), +ih: At(hs, True{}, z, m0, xs, qs, Con{Sv.Spirv.Round{t, N.from(Nu.n16(), 0n), False{}}, ts}, gs)) -> At(Con{X.Hop.ran{t, m0, ws}, hs}, False{}, z, m, xs, qs, ts, gs):
  +ts1 = {Con{Sv.Spirv.Round{t, N.from(Nu.n16(), 0n), False{}}, ts} : X.Rounds()}
  +b = {Begin(z, Ts(hs, ts1), Gs(hs, gs)) : Md.Cfg}
  +most = {X.Fixed.most(z) : U32}
  Equal.trans(Md.Cfg, Md.Steps(Nat.add(X.Way.steps(hs), 1n+Oe.Long(m0, t)), b, most), Md.Steps(1n+Oe.Long(m0, t), Md.Steps(X.Way.steps(hs), b, most), most), X.One.next(False{}, m, Md.Rest{ts, gs, xs, qs}, most), Sl.steps.add(X.Way.steps(hs), 1n+Oe.Long(m0, t), b, most),
    (%Equal.sym(Md.Cfg, Md.Steps(X.Way.steps(hs), b, most), Md.Next(m0, Oe.Begin(t, ts, gs, xs, qs)), ih) : {Md.Steps(1n+Oe.Long(m0, t), _, most) == Oe.Served(m, Md.Rest{ts, gs, xs, qs}, most) : Md.Cfg};
      Oe.once(m0, t, ts, gs, xs, qs, most, ws, m, one, run)))

# LEMMA
def reach(hs: X.Hops(), said: Bool, +z: X.Fixed, +m: Mm.Buffers, +xs: X.Bs(), +qs: X.Bs(), +ts: X.Rounds(), +gs: X.Grows(), h: X.Way(hs, said, z, m, xs, qs)) -> At(hs, said, z, m, xs, qs, ts, gs):
  match hs said h:
    case Nil{} True{} Tuple{+em, Tuple{+ex, +eq}}:
      start(z, m, xs, qs, ts, gs, em, ex, eq)
    case Nil{} False{} f:
      K.ft(At(Nil{}, False{}, z, m, xs, qs, ts, gs), f)
    case Con{X.Hop.ran{+t, +m0, +ws}, +hs1} False{} Tuple{+w, Tuple{+one, +run}}:
      ran(t, m0, ws, hs1, z, m, xs, qs, ts, gs, one, run, reach(hs1, True{}, z, m0, xs, qs, Con{Sv.Spirv.Round{t, N.from(Nu.n16(), 0n), False{}}, ts}, gs, w))
    case Con{X.Hop.ran{+t, +m0, +ws}, +hs1} True{} f:
      K.ft(At(Con{X.Hop.ran{t, m0, ws}, hs1}, True{}, z, m, xs, qs, ts, gs), f)
    case Con{X.Hop.host{+k, +u, +xs0, +qs0}, +hs1} True{} Tuple{+w, Tuple{_, Tuple{+s, +e}}}:
      Equal.trans(Md.Cfg, Md.Steps(X.Way.steps(hs1), Begin(z, Ts(hs1, ts), Gs(hs1, X.Asking.grows(k, gs))), X.Fixed.most(z)), X.One.next(False{}, u, Md.Rest{ts, X.Asking.grows(k, gs), xs0, qs0}, X.Fixed.most(z)), Md.Next(m, Md.Rest{ts, gs, xs, qs}),
        reach(hs1, False{}, z, u, xs0, qs0, ts, X.Asking.grows(k, gs), w), answer(k, u, xs0, qs0, X.Fixed.most(z), ts, gs, m, xs, qs, s, e))
    case Con{X.Hop.host{+k, +u, +xs0, +qs0}, +hs1} False{} f:
      K.ft(At(Con{X.Hop.host{k, u, xs0, qs0}, hs1}, False{}, z, m, xs, qs, ts, gs), f)

# a driver that is free granted all
def grants.pages(free: Bool, x: Maybe<&2, Nat>, +gs: X.Grows(), a: X.Grants(free, Con{x, Nil{}}), b: X.Grants(free, gs)) -> X.Grants(free, Con{x, gs}):
  match free x a b:
    case True{} Some{_} _ b0:
      b0
    case True{} None{} a0 _:
      a0
    case False{} _ _ _:
      Unit{}

def grants.one(k: X.Asking, +free: Bool, +gs: X.Grows(), a: X.Grants(free, X.Asking.grows(k, Nil{})), b: X.Grants(free, gs)) -> X.Grants(free, X.Asking.grows(k, gs)):
  match k a:
    case X.Asking.none{} _:
      b
    case X.Asking.input{} _:
      b
    case X.Asking.said{} _:
      b
    case X.Asking.pages{+x} a0:
      grants.pages(free, x, gs, a0, b)

def grants(hs: X.Hops(), said: Bool, +z: X.Fixed, +m: Mm.Buffers, +xs: X.Bs(), +qs: X.Bs(), +gs: X.Grows(), h: X.Way(hs, said, z, m, xs, qs), +gr: X.Grants(X.Run.free(X.Fixed.run(z)), gs)) -> X.Grants(X.Run.free(X.Fixed.run(z)), Gs(hs, gs)):
  match hs said h:
    case Nil{} _ _:
      gr
    case Con{X.Hop.ran{+t, +m0, +ws}, +hs1} False{} Tuple{+w, _}:
      grants(hs1, True{}, z, m0, xs, qs, gs, w, gr)
    case Con{X.Hop.ran{+t, +m0, +ws}, +hs1} True{} f:
      K.ft(X.Grants(X.Run.free(X.Fixed.run(z)), Gs(hs1, gs)), f)
    case Con{X.Hop.host{+k, +u, +xs0, +qs0}, +hs1} True{} Tuple{+w, Tuple{+g, _}}:
      grants(hs1, False{}, z, u, xs0, qs0, X.Asking.grows(k, gs), w, grants.one(k, X.Run.free(X.Fixed.run(z)), gs, g, gr))
    case Con{X.Hop.host{+k, +u, +xs0, +qs0}, +hs1} False{} f:
      K.ft(X.Grants(X.Run.free(X.Fixed.run(z)), Gs(hs1, X.Asking.grows(k, gs))), f)

# The start of the run
# --------------------

def First(+z: X.Fixed, +c: Maybe<&2, Nat>, +n: Nat) -> Type:
  X.Rest.one(True{}, c, n, z, Con{X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z))}, Nil{}, Sv.Spirv.first(O.Fixed.code(z)))

def stops.at(c: Maybe<&2, Nat>, +z: X.Fixed, +b: Nat, +x: Md.Cfg, h: O.Stops(z, b, x)) -> X.One.stops(c, b, x, X.Fixed.most(z)):
  match c:
    case None{}:
      Unit{}
    case Some{_}:
      O.stops.stops(z, b, x, h)

# with f0 steps the run in Native ends, so the machine ends
def stops.by(+q: Fs.Prog, +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +free: Bool, +pages: Word(64n), +k: Word(16n), +lim: Gc.Lim, +f0: Nat, +ts: X.Rounds(), +gs: X.Grows(), a: O.Sure0(q, i, rs, free, pages, f0), b: O.Sure0(q, i, rs, free, pages, f0), h: O.Native(q, X.Made.code(m), i, rs, free, Sv.Spirv.most(pages), f0, ts, gs)) -> O.Stops(O.Of(q, m, i, rs, free, pages, k, lim), En.Whole(q, rs, f0), O.Begin(X.Made.code(m), i, rs, ts, gs)):
  O.out.stops(q, m, i, rs, free, pages, k, lim, f0, En.Whole(q, rs, f0), O.Begin(X.Made.code(m), i, rs, ts, gs), a, O.out(q, X.Made.code(m), i, rs, free, Sv.Spirv.most(pages), Md.shared.not(Sv.Spirv.most(pages), Mp0.most(pages)), f0, ts, gs, O.sure.fair(q, i, rs, free, pages, f0, b), h))

def first.sure(+q: Fs.Prog, +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +free: Bool, +pages: Word(64n), +k: Word(16n), +lim: Gc.Lim, +fi: X.Fixed.fine(O.Of(q, m, i, rs, free, pages, k, lim)), +c: Maybe<&2, Nat>, +f0: Nat, a: O.Sure0(q, i, rs, free, pages, f0), b: O.Sure0(q, i, rs, free, pages, f0), c1: O.Sure0(q, i, rs, free, pages, f0), d: O.Sure0(q, i, rs, free, pages, f0), mays: My.Mays(O.Of(q, m, i, rs, free, pages, k, lim))) ->
  First(O.Of(q, m, i, rs, free, pages, k, lim), c, En.Whole(q, rs, f0)):
  +z = {O.Of(q, m, i, rs, free, pages, k, lim) : X.Fixed}
  +ts => +gs => +gr => Tuple{+f => O.stops.fine(z, En.Whole(q, rs, f0), O.Begin(X.Made.code(m), i, rs, ts, gs), f, stops.by(q, m, i, rs, free, pages, k, lim, f0, ts, gs, a, b, Na.native()(z)(f0)(ts)(gs)(fi)(gr))),
    (stops.at(c, z, En.Whole(q, rs, f0), O.Begin(X.Made.code(m), i, rs, ts, gs), stops.by(q, m, i, rs, free, pages, k, lim, f0, ts, gs, c1, d, Na.native()(z)(f0)(ts)(gs)(fi)(gr))), mays(ts)(gs)(gr))}

# nothing is known of the run, and the driver has limits
def first.any(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hk: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +ok: {Fs.Prog.is_ok(R.Prog(n, ds, hs)) == True{} : Bool}, +d: Ax.Dist(X.Joined(n, ds, hs)), +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n), +k: Word(16n), +lim: Gc.Lim, +fi: X.Fixed.fine(O.Of(X.Joined(n, ds, hs), m, i, rs, False{}, pages, k, lim)), +p: Nat) -> First(O.Of(X.Joined(n, ds, hs), m, i, rs, False{}, pages, k, lim), None{}, p):
  +q = {X.Joined(n, ds, hs) : Fs.Prog}
  +z = {O.Of(q, m, i, rs, False{}, pages, k, lim) : X.Fixed}
  +ts => +gs => +gr => Tuple{+f => O.out.fine(z, f, En.Whole(q, rs, f), O.Begin(X.Made.code(m), i, rs, ts, gs), O.out.weak(q, m, i, rs, False{}, pages, k, lim, f, En.Whole(q, rs, f), O.Begin(X.Made.code(m), i, rs, ts, gs),
    O.out(q, X.Made.code(m), i, rs, False{}, Sv.Spirv.most(pages), Md.shared.not(Sv.Spirv.most(pages), Mp0.most(pages)), f, ts, gs, +oks => _ => O.fair(n, ds, hs, hk, ok, d, i, rs, False{}, pages, f, oks, _ => {==}), Na.native()(z)(f)(ts)(gs)(fi)(gr)))), (Unit{}, My.mays(n, ds, hs, hk, ok, d, m, i, rs, False{}, pages, k, lim, fi)(ts)(gs)(gr))}

# f0 steps are enough in Native
def first.ended(free: Bool, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hk: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +ok: {Fs.Prog.is_ok(R.Prog(n, ds, hs)) == True{} : Bool}, +d: Ax.Dist(X.Joined(n, ds, hs)), +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n), +k: Word(16n), +lim: Gc.Lim, +fi: X.Fixed.fine(O.Of(X.Joined(n, ds, hs), m, i, rs, free, pages, k, lim)), +c: Maybe<&2, Nat>, +f0: Nat, h: En.Ended(free, X.Joined(n, ds, hs), i, rs, pages, f0)) ->
  First(O.Of(X.Joined(n, ds, hs), m, i, rs, free, pages, k, lim), c, En.Whole(X.Joined(n, ds, hs), rs, f0)):
  match free fi h:
    case True{} +fi1 Tuple{+tr, +g}:
      first.sure(X.Joined(n, ds, hs), m, i, rs, True{}, pages, k, lim, fi1, c, f0, O.sure.free.at(n, ds, hs, hk, ok, d, i, rs, pages, tr, f0, g), O.sure.free.at(n, ds, hs, hk, ok, d, i, rs, pages, tr, f0, g), O.sure.free.at(n, ds, hs, hk, ok, d, i, rs, pages, tr, f0, g), O.sure.free.at(n, ds, hs, hk, ok, d, i, rs, pages, tr, f0, g),
        My.mays(n, ds, hs, hk, ok, d, m, i, rs, True{}, pages, k, lim, fi1))
    case False{} +fi1 Tuple{+tr, Tuple{+p, Tuple{+e, +ef}}}:
      %Equal.sym(Nat, f0, Ax.Steps(p, X.Joined(n, ds, hs), i, rs), ef) : First(O.Of(X.Joined(n, ds, hs), m, i, rs, False{}, pages, k, lim), c, En.Whole(X.Joined(n, ds, hs), rs, _))
      first.sure(X.Joined(n, ds, hs), m, i, rs, False{}, pages, k, lim, fi1, c, Ax.Steps(p, X.Joined(n, ds, hs), i, rs), O.sure.limits.at(n, ds, hs, hk, ok, d, i, rs, pages, tr, p, e), O.sure.limits.at(n, ds, hs, hk, ok, d, i, rs, pages, tr, p, e), O.sure.limits.at(n, ds, hs, hk, ok, d, i, rs, pages, tr, p, e), O.sure.limits.at(n, ds, hs, hk, ok, d, i, rs, pages, tr, p, e),
        My.mays(n, ds, hs, hk, ok, d, m, i, rs, False{}, pages, k, lim, fi1))

def first.counted(+free: Bool, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hk: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +ok: {Fs.Prog.is_ok(R.Prog(n, ds, hs)) == True{} : Bool}, +d: Ax.Dist(X.Joined(n, ds, hs)), +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n), +k: Word(16n), +lim: Gc.Lim, +fi: X.Fixed.fine(O.Of(X.Joined(n, ds, hs), m, i, rs, free, pages, k, lim)), +c: Maybe<&2, Nat>, +p: Nat, h: En.Counted(free, X.Joined(n, ds, hs), i, rs, pages, p)) ->
  First(O.Of(X.Joined(n, ds, hs), m, i, rs, free, pages, k, lim), c, p):
  match h:
    case Tuple{+f0, Tuple{+ep, +g}}:
      %Equal.sym(Nat, p, En.Whole(X.Joined(n, ds, hs), rs, f0), ep) : First(O.Of(X.Joined(n, ds, hs), m, i, rs, free, pages, k, lim), c, _)
      first.ended(free, n, ds, hs, hk, ok, d, m, i, rs, pages, k, lim, fi, c, f0, g)

def first.if(free: Bool, c: Maybe<&2, Nat>, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hk: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +ok: {Fs.Prog.is_ok(R.Prog(n, ds, hs)) == True{} : Bool}, +d: Ax.Dist(X.Joined(n, ds, hs)), +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n), +k: Word(16n), +lim: Gc.Lim, +fi: X.Fixed.fine(O.Of(X.Joined(n, ds, hs), m, i, rs, free, pages, k, lim)), +p: Nat, h: En.Enough(free, c, X.Joined(n, ds, hs), i, rs, pages, p)) ->
  First(O.Of(X.Joined(n, ds, hs), m, i, rs, free, pages, k, lim), c, p):
  match free c fi h:
    case True{} +c0 +fi1 h1:
      first.counted(True{}, n, ds, hs, hk, ok, d, m, i, rs, pages, k, lim, fi1, c0, p, h1)
    case False{} Some{+a} +fi1 h1:
      first.counted(False{}, n, ds, hs, hk, ok, d, m, i, rs, pages, k, lim, fi1, Some{a}, p, h1)
    case False{} None{} +fi1 _:
      first.any(n, ds, hs, hk, ok, d, m, i, rs, pages, k, lim, fi1, p)

def made(+z: X.Fixed, fi: X.Fixed.fine(z)) -> X.Made.fine(X.Fixed.m(z), X.Run.q(X.Fixed.run(z))):
  match fi:
    case Tuple{+a, _}:
      a

def source(+z: X.Fixed, fi: X.Fixed.fine(z)) -> X.Fixed.source(z):
  match fi:
    case Tuple{_, Tuple{_, +s}}:
      s

def first.of(+q: Fs.Prog, +m: X.Made, +i: T.Bytes(), +rs: X.Bs(), +free: Bool, +pages: Word(64n), +k: Word(16n), +lim: Gc.Lim, +fi: X.Fixed.fine(O.Of(q, m, i, rs, free, pages, k, lim)), +c: Maybe<&2, Nat>, +p: Nat, +en: En.Enough(free, c, q, i, rs, pages, p), h: X.Source(R.Run{q, i, rs, free}, pages, lim)) -> First(O.Of(q, m, i, rs, free, pages, k, lim), c, p):
  match h:
    case Tuple{+n, Tuple{+ds, Tuple{+hs, Tuple{+hk, Tuple{+ok, Tuple{+eq, _}}}}}}:
      +fj = {(%eq : X.Fixed.fine(O.Of(_, m, i, rs, free, pages, k, lim)); fi) : X.Fixed.fine(O.Of(X.Joined(n, ds, hs), m, i, rs, free, pages, k, lim))}
      %Equal.sym(Fs.Prog, q, X.Joined(n, ds, hs), eq) : First(O.Of(_, m, i, rs, free, pages, k, lim), c, p)
      first.if(free, c, n, ds, hs, hk, ok, (%eq : Ax.Dist(_); Na.dist(m, q, made(O.Of(q, m, i, rs, free, pages, k, lim), fi))), m, i, rs, pages, k, lim, fj, p, (%eq : En.Enough(free, c, _, i, rs, pages, p); en))

def first(z: X.Fixed, +c: Maybe<&2, Nat>, +p: Nat, +fi: X.Fixed.fine(z), +en: X.Fixed.enough(z, c, p)) -> First(z, c, p):
  match z fi en:
    case X.Fixed{R.Run{+q, +i, +rs, +free}, +m, +pages, +k, +lim} +fi1 +en1:
      first.of(q, m, i, rs, free, pages, k, lim, fi1, c, p, en1, source(O.Of(q, m, i, rs, free, pages, k, lim), fi1))

# From the start to here
# ----------------------

def IsEnd(+n: Nat, +x: Md.Cfg, +most: U32) -> Data:
  {X.Cfg.is_end(Md.Steps(n, x, most)) == True{} : Bool}

def end.step(x: Md.Cfg, +most: U32, h: {X.Cfg.is_end(x) == True{} : Bool}) -> {X.Cfg.is_end(Md.Step(x, most)) == True{} : Bool}:
  match x h:
    case Md.Cfg.on{+vs, +m, +b, +r} h0:
      K.ff({X.Cfg.is_end(Md.Step(Md.Cfg.on{vs, m, b, r}, most)) == True{} : Bool}, h0)
    case Md.Cfg.end{+o} _:
      {==}
    case Md.Cfg.bad{} h0:
      h0

def end.pred(n: Nat, +x: Md.Cfg, +most: U32, h: IsEnd(n, x, most)) -> IsEnd(X.Pred(n), Md.Step(x, most), most):
  match n h:
    case 0n h0:
      end.step(x, most, h0)
    case 1n+k h0:
      h0

def end.less(f: Nat, +n: Nat, +x: Md.Cfg, +most: U32, h: IsEnd(n, x, most)) -> IsEnd(X.Less(f, n), Md.Steps(f, x, most), most):
  match f:
    case 0n:
      h
    case 1n+g:
      end.less(g, X.Pred(n), Md.Step(x, most), most, end.pred(n, x, most, h))

def stops.less(c: Maybe<&2, Nat>, +f: Nat, +n: Nat, +x: Md.Cfg, +most: U32, h: X.One.stops(c, n, x, most)) -> X.One.stops(c, X.Less(f, n), Md.Steps(f, x, most), most):
  match c h:
    case None{} _:
      Unit{}
    case Some{_} h0:
      end.less(f, n, x, most, h0)

def Known(+z: X.Fixed, +c: Maybe<&2, Nat>, +n: Nat, +x: Md.Cfg) -> Type:
  (@+f: Nat -> X.One.fine(Md.Steps(f, x, X.Fixed.most(z)), z)) & X.One.stops(c, n, x, X.Fixed.most(z)) & (@+f: Nat -> {May.Steps.may(f, x, X.Fixed.most(z)) == True{} : Bool})

def later(+z: X.Fixed, +c: Maybe<&2, Nat>, +n: Nat, +k: Nat, +x: Md.Cfg, +y: Md.Cfg, +e: {Md.Steps(k, x, X.Fixed.most(z)) == y : Md.Cfg}, h: Known(z, c, n, x)) -> Known(z, c, X.Less(k, n), y):
  match h:
    case Tuple{fine, Tuple{+stops, may}}:
      %e : Known(z, c, X.Less(k, n), _)
      Tuple{+f => (%Sl.steps.add(k, f, x, X.Fixed.most(z)) : X.One.fine(_, z); fine(Nat.add(k, f))), Tuple{stops.less(c, k, n, x, X.Fixed.most(z), stops), +f => May.later(k, f, x, X.Fixed.most(z), may(Nat.add(k, f)))}}

def rest.of(+said: Bool, +c: Maybe<&2, Nat>, +n: Nat, +hs: X.Hops(), +z: X.Fixed, +xs: X.Bs(), +qs: X.Bs(), +m: Mm.Buffers, +way: X.Way(hs, said, z, m, xs, qs), h: First(z, c, n)) -> X.Rest.one(said, c, X.Less(X.Way.steps(hs), n), z, xs, qs, m):
  +ts => +gs => +gr => later(z, c, n, X.Way.steps(hs), Begin(z, Ts(hs, ts), Gs(hs, gs)), X.One.next(said, m, Md.Rest{ts, gs, xs, qs}, X.Fixed.most(z)), reach(hs, said, z, m, xs, qs, ts, gs, way), h(Ts(hs, ts))(Gs(hs, gs))(grants(hs, said, z, m, xs, qs, gs, way, gr)))

# LEMMA: what the state of the first module says of the machine alone
def rest(+said: Bool, +c: Maybe<&2, Nat>, +n: Nat, +hs: X.Hops(), +z: X.Fixed, +xs: X.Bs(), +qs: X.Bs(), +m: Mm.Buffers, +fi: X.Fixed.fine(z), h: X.Came(said, c, n, hs, z, xs, qs, m)) -> X.Rest.one(said, c, X.Less(X.Way.steps(hs), n), z, xs, qs, m):
  match h:
    case Tuple{+en, +way}:
      rest.of(said, c, n, hs, z, xs, qs, m, way, first(z, c, n, fi, en))
