import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/num.bend as N
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../shared/outcome.bend as Oc
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/serve.bend as Sr
import ../../Machine/proofs/host/settle.bend as Se
import ./lanes_x2.bend as X
import ./lanes_x2_both.bend as Bo

# X2: what the host does after a dispatch of the first module
# ===========================================================
#
# As ../../Machine/proofs/host/serve.bend, but the model has the buffers m of the machine with one lane (Stage of ./lanes_x2_both.bend). LEMMA serve: for a status that is no question, the model is where nothing is defined, or both end the same way, or the next dispatch begins, and both are alike again.
# LEMMA told: what the answer is for the model, whatever the driver does later

def MS() -> Data:
  Maybe<&2, Mm.Buffers>

def Told.of(+k: X.Asking, +m: Mm.Buffers, +a: U32, +n: U32, +xs: X.Bs(), +qs: X.Bs(), +most: U32, +t: X.Told) -> Data:
  {X.Answer(k, m, a, n, xs, qs, most) == Some{t} : Maybe<&2, X.Told>}

# the next dispatch begins with ds1. k: what the program asked for
def Begins(+free: Bool, +nm: U32, +h: Sv.Spirv.Host, +order: List<&2, Nat>, +ts: X.Rounds(), +s: U32, +m: Mm.Buffers, +a: U32, +n: U32, +xs: X.Bs(), +qs: X.Bs(), +y: Sv.Spirv.Next) -> Data:
  Hp.Ex(X.Asking, k => Hp.Ex(Mm.Buffers, ds1 => Hp.Ex(Mm.Buffers, m1 => Hp.Ex(X.Grows(), gs1 => Hp.Ex(X.Bs(), xs1 => Hp.Ex(X.Bs(), qs1 =>
    Gc.And({y == Sv.Spirv.dispatch(h, ds1, order, ts, gs1, xs1, qs1) : Sv.Spirv.Next}, Gc.And(Gc.And({s == X.Asking.status(k) : U32}, Told.of(k, m, a, n, xs, qs, Sv.Spirv.Host.most(h), X.Told{m1, xs1, qs1})),
      Gc.And(Hp.Ex(Nat, size => Bo.Stage(size, nm, Mm.Buffers.settle(ds1), m1)), Gc.And(X.Grants(free, gs1), X.Grants(free, X.Asking.grows(k, Nil{}))))))))))))

def Ends(+y: Sv.Spirv.Next, +c: Md.Cfg) -> Data:
  Hp.Ex(Oc.Outcome, o => Gc.And({y == Sv.Spirv.Next.end{o} : Sv.Spirv.Next}, {c == Md.Cfg.end{o} : Md.Cfg}))

def Rel(+free: Bool, +nm: U32, +h: Sv.Spirv.Host, +order: List<&2, Nat>, +ts: X.Rounds(), +s: U32, +m: Mm.Buffers, +a: U32, +n: U32, +xs: X.Bs(), +qs: X.Bs(), +y: Sv.Spirv.Next, +c: Md.Cfg) -> Data:
  Gc.Alt({c == Md.Cfg.bad{} : Md.Cfg}, Gc.Alt(Ends(y, c), Begins(free, nm, h, order, ts, s, m, a, n, xs, qs, y)))

# Buffers that the host made
# --------------------------

def Unstill(x: MS(), +w: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, ds => Gc.And({x == Some{ds} : MS()}, {Mm.Buffers.settle(ds) == w : Mm.Buffers}))

def unstill(x: MS(), +w: Mm.Buffers, h: {Se.Still(x) == Some{w} : MS()}) -> Unstill(x, w):
  match x h:
    case None{} e:
      K.none.some(Mm.Buffers, Unstill(None{}, w), w, e)
    case Some{+d} e:
      Tuple{d, Tuple{{==}, K.some.inj(Mm.Buffers, Mm.Buffers.settle(d), w, e)}}

# the real buffers x behind an answer, without their marks, against those of the model
def Both(+nm: U32, x: MS(), +m1: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, ds => Gc.And({x == Some{ds} : MS()}, Hp.Ex(Nat, size => Bo.Stage(size, nm, Mm.Buffers.settle(ds), m1))))

def both.un(+nm: U32, +x: MS(), +m1: Mm.Buffers, +size: Nat, +w: Mm.Buffers, +st: Bo.Stage(size, nm, w, m1), h: Unstill(x, w)) -> Both(nm, x, m1):
  match h:
    case Tuple{+ds, Tuple{+e, +f}}:
      Tuple{ds, Tuple{e, Tuple{size, (%Equal.sym(Mm.Buffers, Mm.Buffers.settle(ds), w, f) : Bo.Stage(size, nm, _, m1); st)}}}

def both.of(+nm: U32, +x: MS(), +m1: Mm.Buffers, h: Bo.Done(nm, m1, Se.Still(x))) -> Both(nm, x, m1):
  match h:
    case Tuple{+size, Tuple{+w, Tuple{+e, +st}}}:
      both.un(nm, x, m1, size, w, st, unstill(x, w, e))

def put(+size: Nat, +nm: U32, +ds: Mm.Buffers, +m: Mm.Buffers, +a: U32, +n: U32, +x: List<&2, Word(8n)>, +m1: Mm.Buffers, +st: Bo.Stage(size, nm, Mm.Buffers.settle(ds), m), +h: {Sv.Spirv.put(m, a, n, x) == Some{m1} : MS()}) -> Both(nm, Sv.Spirv.put(ds, a, n, x), m1):
  both.of(nm, Sv.Spirv.put(ds, a, n, x), m1, Tuple{size, (%Se.put(ds, a, n, x) : Bo.Out(size, nm, m1, _); Bo.put(size, nm, Mm.Buffers.settle(ds), m, a, n, x, m1, st, h))})

def grow(+size: Nat, +nm: U32, +ds: Mm.Buffers, +m: Mm.Buffers, +a: U32, +n: U32, +x: Maybe<&2, Nat>, +most: U32, +m1: Mm.Buffers, +hm: Bo.Low(most), +st: Bo.Stage(size, nm, Mm.Buffers.settle(ds), m), +h: {Sv.Spirv.grow(m, a, n, x, most) == Some{m1} : MS()}) -> Both(nm, Sv.Spirv.grow(ds, a, n, x, most), m1):
  both.of(nm, Sv.Spirv.grow(ds, a, n, x, most), m1, (%Se.grow(ds, a, n, x, most) : Bo.Done(nm, m1, _); Bo.grow(size, nm, Mm.Buffers.settle(ds), m, a, n, x, most, m1, hm, st, h)))

# The answers
# -----------

# one grant, and the others
def grants.first(free: Bool, gs: X.Grows(), g: X.Grants(free, gs)) -> X.Grants(free, [Sv.Spirv.answer(gs)]):
  match free gs g:
    case False{} _ _:
      Unit{}
    case True{} Nil{} _:
      {==}
    case True{} Con{None{}, _} g0:
      g0
    case True{} Con{Some{_}, _} _:
      {==}

def grants.rest(free: Bool, gs: X.Grows(), g: X.Grants(free, gs)) -> X.Grants(free, Sv.Spirv.rest(Maybe<&2, Nat>, gs)):
  match free gs g:
    case False{} _ _:
      Unit{}
    case True{} Nil{} _:
      {==}
    case True{} Con{None{}, +r} g0:
      K.ft({Sv.Spirv.grants(r) == True{} : Bool}, Equal.sym(Bool, False{}, True{}, g0))
    case True{} Con{Some{_}, _} g0:
      g0

def grants.nil(free: Bool) -> X.Grants(free, Nil{}):
  match free:
    case True{}:
      {==}
    case False{}:
      Unit{}

# both have the buffers of the answer, so the next dispatch begins
def begins(+free: Bool, +nm: U32, +h: Sv.Spirv.Host, +order: List<&2, Nat>, +ts: X.Rounds(), +k: X.Asking, +m: Mm.Buffers, +a: U32, +n: U32, +xs: X.Bs(), +qs: X.Bs(), +x: MS(), +m1: Mm.Buffers, +gs1: X.Grows(), +xs1: X.Bs(), +qs1: X.Bs(), +c: Md.Cfg,
  +t: Told.of(k, m, a, n, xs, qs, Sv.Spirv.Host.most(h), X.Told{m1, xs1, qs1}), +g1: X.Grants(free, gs1), +g2: X.Grants(free, X.Asking.grows(k, Nil{})), b: Both(nm, x, m1)) ->
  Rel(free, nm, h, order, ts, X.Asking.status(k), m, a, n, xs, qs, Sv.Spirv.or_bad(Maybe.map(&2, Mm.Buffers, Sv.Spirv.Next, cs => Sv.Spirv.dispatch(h, cs, order, ts, gs1, xs1, qs1), x)), c):
  match b:
    case Tuple{+ds1, Tuple{+e, +st}}:
      %Equal.sym(MS(), x, Some{ds1}, e) : Rel(free, nm, h, order, ts, X.Asking.status(k), m, a, n, xs, qs, Sv.Spirv.or_bad(Maybe.map(&2, Mm.Buffers, Sv.Spirv.Next, cs => Sv.Spirv.dispatch(h, cs, order, ts, gs1, xs1, qs1), _)), c)
      Inr{Inr{Tuple{k, Tuple{ds1, Tuple{m1, Tuple{gs1, Tuple{xs1, Tuple{qs1, Tuple{{==}, Tuple{Tuple{{==}, t}, Tuple{st, Tuple{g1, g2}}}}}}}}}}}}

def given(r: MS(), +free: Bool, +nm: U32, +h: Sv.Spirv.Host, +order: List<&2, Nat>, +ts: X.Rounds(), +m: Mm.Buffers, +a: U32, +n: U32, +y: List<&2, Word(8n)>, +rest: X.Bs(), +qs: X.Bs(), +size: Nat, +ds: Mm.Buffers, +gs: X.Grows(), +g: X.Grants(free, gs), +st: Bo.Stage(size, nm, Mm.Buffers.settle(ds), m),
  +ok: {Sv.Spirv.input.fits(List.length(&2, Word(8n), y)) == True{} : Bool}, +e: {Sv.Spirv.put(m, a, n, y) == r : MS()}) ->
  Rel(free, nm, h, order, ts, 1, m, a, n, Con{y, rest}, qs, Sv.Spirv.input.if(True{}, y, rest, h, ds, a, n, order, ts, gs, qs), Md.Next.if(r, Md.Rest{ts, gs, Bool.pick(X.Bs(), Sv.Spirv.is_short(y, n), Con{y, rest}, rest), qs})):
  match r:
    case None{}:
      Inl{{==}}
    case Some{+m1}:
      +xs1 = {Bool.pick(X.Bs(), Sv.Spirv.is_short(y, n), Con{y, rest}, rest) : X.Bs()}
      begins(free, nm, h, order, ts, X.Asking.input{}, m, a, n, Con{y, rest}, qs, Sv.Spirv.put(ds, a, n, y), m1, gs, xs1, qs, Md.Next(m1, Md.Rest{ts, gs, xs1, qs}),
        (%Equal.sym(Bool, Sv.Spirv.input.fits(List.length(&2, Word(8n), y)), True{}, ok) : {X.Told.input(_, m, a, n, y, rest, qs) == Some{X.Told{m1, xs1, qs}} : Maybe<&2, X.Told>};
          %Equal.sym(MS(), Sv.Spirv.put(m, a, n, y), Some{m1}, e) : {X.Told.with(_, xs1, qs) == Some{X.Told{m1, xs1, qs}} : Maybe<&2, X.Told>}; {==}),
        g, grants.nil(free), put(size, nm, ds, m, a, n, y, m1, st, e))

def input.if(ok: Bool, +free: Bool, +nm: U32, +h: Sv.Spirv.Host, +order: List<&2, Nat>, +ts: X.Rounds(), +m: Mm.Buffers, +a: U32, +n: U32, +y: List<&2, Word(8n)>, +rest: X.Bs(), +qs: X.Bs(), +size: Nat, +ds: Mm.Buffers, +gs: X.Grows(), +g: X.Grants(free, gs), +st: Bo.Stage(size, nm, Mm.Buffers.settle(ds), m),
  +e: {Sv.Spirv.input.fits(List.length(&2, Word(8n), y)) == ok : Bool}) ->
  Rel(free, nm, h, order, ts, 1, m, a, n, Con{y, rest}, qs, Sv.Spirv.input.if(ok, y, rest, h, ds, a, n, order, ts, gs, qs), Md.Input.if(ok, m, a, n, y, rest, ts, gs, qs)):
  match ok:
    case True{}:
      given(Sv.Spirv.put(m, a, n, y), free, nm, h, order, ts, m, a, n, y, rest, qs, size, ds, gs, g, st, e, {==})
    case False{}:
      Inr{Inl{Tuple{Oc.Outcome.out_of_memory{}, Tuple{{==}, {==}}}}}

def input(ins: X.Bs(), +free: Bool, +nm: U32, +h: Sv.Spirv.Host, +order: List<&2, Nat>, +ts: X.Rounds(), +m: Mm.Buffers, +a: U32, +n: U32, +qs: X.Bs(), +size: Nat, +ds: Mm.Buffers, +gs: X.Grows(), +g: X.Grants(free, gs), +st: Bo.Stage(size, nm, Mm.Buffers.settle(ds), m)) ->
  Rel(free, nm, h, order, ts, 1, m, a, n, ins, qs, Sv.Spirv.input(ins, h, ds, a, n, order, ts, gs, qs), Md.Input(m, a, n, Md.Rest{ts, gs, ins, qs})):
  match ins:
    case Nil{}:
      Inr{Inl{Tuple{Oc.Outcome.yield{List.reverse(&2, List<&2, Word(8n)>, qs)}, Tuple{{==}, {==}}}}}
    case Con{+y, +rest}:
      input.if(Sv.Spirv.input.fits(List.length(&2, Word(8n), y)), free, nm, h, order, ts, m, a, n, y, rest, qs, size, ds, gs, g, st, {==})

def halt(out: Maybe<&2, List<&2, Word(8n)>>, +free: Bool, +nm: U32, +h: Sv.Spirv.Host, +order: List<&2, Nat>, +ts: X.Rounds(), +m: Mm.Buffers, +a: U32, +n: U32, +xs: X.Bs(), +qs: X.Bs(), +gs: X.Grows()) ->
  Rel(free, nm, h, order, ts, 2, m, a, n, xs, qs, Sv.Spirv.or_bad(Maybe.map(&2, List<&2, Word(8n)>, Sv.Spirv.Next, out => Sv.Spirv.Next.end{Oc.Outcome.halt{List.reverse(&2, List<&2, Word(8n)>, qs), out}}, out)),
    Md.Halt(out, Md.Rest{ts, gs, xs, qs})):
  match out:
    case None{}:
      Inl{{==}}
    case Some{+y}:
      Inr{Inl{Tuple{Oc.Outcome.halt{List.reverse(&2, List<&2, Word(8n)>, qs), y}, Tuple{{==}, {==}}}}}

def ask(q: Maybe<&2, List<&2, Word(8n)>>, +free: Bool, +nm: U32, +h: Sv.Spirv.Host, +order: List<&2, Nat>, +ts: X.Rounds(), +m: Mm.Buffers, +a: U32, +n: U32, +xs: X.Bs(), +qs: X.Bs(), +size: Nat, +ds: Mm.Buffers, +gs: X.Grows(), +g: X.Grants(free, gs), +st: Bo.Stage(size, nm, Mm.Buffers.settle(ds), m),
  +e: {Sv.Spirv.said(m, a, n) == q : Maybe<&2, List<&2, Word(8n)>>}) ->
  Rel(free, nm, h, order, ts, 3, m, a, n, xs, qs, Sv.Spirv.or_bad(Maybe.map(&2, List<&2, Word(8n)>, Sv.Spirv.Next, q => Sv.Spirv.dispatch(h, ds, order, ts, gs, xs, Con{q, qs}), q)), Md.Ask(q, m, Md.Rest{ts, gs, xs, qs})):
  match q:
    case None{}:
      Inl{{==}}
    case Some{+y}:
      Inr{Inr{Tuple{X.Asking.said{}, Tuple{ds, Tuple{m, Tuple{gs, Tuple{xs, Tuple{Con{y, qs}, Tuple{{==}, Tuple{Tuple{{==},
        (%Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Sv.Spirv.said(m, a, n), Some{y}, e) : {X.Told.ask(_, m, xs, qs) == Some{X.Told{m, xs, Con{y, qs}}} : Maybe<&2, X.Told>}; {==})}, Tuple{Tuple{size, st}, Tuple{g, grants.nil(free)}}}}}}}}}}}}

def pages(r: MS(), +free: Bool, +nm: U32, +h: Sv.Spirv.Host, +order: List<&2, Nat>, +ts: X.Rounds(), +m: Mm.Buffers, +a: U32, +n: U32, +xs: X.Bs(), +qs: X.Bs(), +size: Nat, +ds: Mm.Buffers, +gs: X.Grows(), +g: X.Grants(free, gs), +sm: Bo.Low(Sv.Spirv.Host.most(h)), +st: Bo.Stage(size, nm, Mm.Buffers.settle(ds), m),
  +e: {Md.Granted(m, a, n, Sv.Spirv.answer(gs), Sv.Spirv.Host.most(h)) == r : MS()}) ->
  Rel(free, nm, h, order, ts, 4, m, a, n, xs, qs, Sv.Spirv.or_bad(Maybe.map(&2, Mm.Buffers, Sv.Spirv.Next, cs => Sv.Spirv.dispatch(h, cs, order, ts, Sv.Spirv.rest(Maybe<&2, Nat>, gs), xs, qs), Sv.Spirv.grow(ds, a, n, Sv.Spirv.answer(gs), Sv.Spirv.Host.most(h)))),
    Md.Next.if(r, Md.Rest{ts, Sv.Spirv.rest(Maybe<&2, Nat>, gs), xs, qs})):
  match r:
    case None{}:
      Inl{{==}}
    case Some{+m1}:
      +x = Sv.Spirv.answer(gs)
      +most = Sv.Spirv.Host.most(h)
      begins(free, nm, h, order, ts, X.Asking.pages{x}, m, a, n, xs, qs, Sv.Spirv.grow(ds, a, n, x, most), m1, Sv.Spirv.rest(Maybe<&2, Nat>, gs), xs, qs, Md.Next(m1, Md.Rest{ts, Sv.Spirv.rest(Maybe<&2, Nat>, gs), xs, qs}),
        (%Equal.sym(MS(), Md.Granted(m, a, n, x, most), Some{m1}, e) : {X.Told.with(_, xs, qs) == Some{X.Told{m1, xs, qs}} : Maybe<&2, X.Told>}; {==}),
        grants.rest(free, gs, g), grants.first(free, gs, g), grow(size, nm, ds, m, a, n, x, most, m1, sm, st, Equal.trans(MS(), Sv.Spirv.grow(m, a, n, x, most), Md.Granted(m, a, n, x, most), Some{m1}, Equal.sym(MS(), Md.Granted(m, a, n, x, most), Sv.Spirv.grow(m, a, n, x, most), Md.granted.host(m, a, n, x, most, sm)), e)))

# what the program said is in the memory, which both have
def said.same(+size: Nat, +nm: U32, +ds: Mm.Buffers, +m: Mm.Buffers, +a: U32, +n: U32, +st: Bo.Stage(size, nm, Mm.Buffers.settle(ds), m)) -> {Sv.Spirv.said(ds, a, n) == Sv.Spirv.said(m, a, n) : Maybe<&2, List<&2, Word(8n)>>}:
  +e = {K.p2.fst(Sc.Buffer.same(Mm.Buffers.settle(ds), m, 1), K.P2(Sc.Buffer.same(Mm.Buffers.settle(ds), m, 2), Sc.Buffer.same(Mm.Buffers.settle(ds), m, 3)), Bo.memory(size, nm, Mm.Buffers.settle(ds), m, st)) : {Mm.Buffers.at(Mm.Buffers.settle(ds), 1) == Mm.Buffers.at(m, 1) : Maybe<&2, Mm.Buffer>}}
  Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Sv.Spirv.said(ds, a, n), Sv.Spirv.said(Mm.Buffers.settle(ds), a, n), Sv.Spirv.said(m, a, n), Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Sv.Spirv.said(Mm.Buffers.settle(ds), a, n), Sv.Spirv.said(ds, a, n), Se.said(ds, a, n)),
    Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, List<&2, Word(8n)>>, b => Maybe.bind(&2, Mm.Buffer, List<&2, Word(8n)>, b, c => Sv.Spirv.read(c, a, n)), Mm.Buffers.at(Mm.Buffers.settle(ds), 1), Mm.Buffers.at(m, 1), e))

# The statuses
# ------------

def low(b0: Bool, b1: Bool, b2: Bool, +free: Bool, +nm: U32, +h: Sv.Spirv.Host, +order: List<&2, Nat>, +ts: X.Rounds(), +m: Mm.Buffers, +a: U32, +n: U32, +xs: X.Bs(), +qs: X.Bs(), +size: Nat, +ds: Mm.Buffers, +gs: X.Grows(), +g: X.Grants(free, gs), +sm: Bo.Low(Sv.Spirv.Host.most(h)), +st: Bo.Stage(size, nm, Mm.Buffers.settle(ds), m)) ->
  Rel(free, nm, h, order, ts, U32{WCon{b0, WCon{b1, WCon{b2, Word.zero(Nu.n29())}}}}, m, a, n, xs, qs, Sv.Spirv.serve(U32{WCon{b0, WCon{b1, WCon{b2, Word.zero(Nu.n29())}}}}, h, ds, a, n, order, ts, gs, xs, qs), Md.Serve(U32{WCon{b0, WCon{b1, WCon{b2, Word.zero(Nu.n29())}}}}, m, a, n, Md.Rest{ts, gs, xs, qs}, Sv.Spirv.Host.most(h))):
  match b0 b1 b2:
    case False{} False{} False{}:
      Inr{Inr{Tuple{X.Asking.none{}, Tuple{ds, Tuple{m, Tuple{gs, Tuple{xs, Tuple{qs, Tuple{{==}, Tuple{Tuple{{==}, {==}}, Tuple{Tuple{size, st}, Tuple{g, grants.nil(free)}}}}}}}}}}}}
    case True{} False{} False{}:
      input(xs, free, nm, h, order, ts, m, a, n, qs, size, ds, gs, g, st)
    case False{} True{} False{}:
      %said.same(size, nm, ds, m, a, n, st) : Rel(free, nm, h, order, ts, 2, m, a, n, xs, qs, Sv.Spirv.serve(2, h, ds, a, n, order, ts, gs, xs, qs), Md.Halt(_, Md.Rest{ts, gs, xs, qs}))
      halt(Sv.Spirv.said(ds, a, n), free, nm, h, order, ts, m, a, n, xs, qs, gs)
    case True{} True{} False{}:
      %said.same(size, nm, ds, m, a, n, st) : Rel(free, nm, h, order, ts, 3, m, a, n, xs, qs, Sv.Spirv.serve(3, h, ds, a, n, order, ts, gs, xs, qs), Md.Ask(_, m, Md.Rest{ts, gs, xs, qs}))
      ask(Sv.Spirv.said(ds, a, n), free, nm, h, order, ts, m, a, n, xs, qs, size, ds, gs, g, st, Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Sv.Spirv.said(ds, a, n), Sv.Spirv.said(m, a, n), said.same(size, nm, ds, m, a, n, st)))
    case False{} False{} True{}:
      pages(Md.Granted(m, a, n, Sv.Spirv.answer(gs), Sv.Spirv.Host.most(h)), free, nm, h, order, ts, m, a, n, xs, qs, size, ds, gs, g, sm, st, {==})
    case True{} False{} True{}:
      Inr{Inl{Tuple{Oc.Outcome.out_of_memory{}, Tuple{{==}, {==}}}}}
    case False{} True{} True{}:
      Inr{Inl{Tuple{Oc.Outcome.no_result{}, Tuple{{==}, {==}}}}}
    case True{} True{} True{}:
      Inl{{==}}

def by(z: Bool, +b0: Bool, +b1: Bool, +b2: Bool, +w: Word(Nu.n29()), +free: Bool, +nm: U32, +h: Sv.Spirv.Host, +order: List<&2, Nat>, +ts: X.Rounds(), +m: Mm.Buffers, +a: U32, +n: U32, +xs: X.Bs(), +qs: X.Bs(), +size: Nat, +ds: Mm.Buffers, +gs: X.Grows(), +g: X.Grants(free, gs), +sm: Bo.Low(Sv.Spirv.Host.most(h)), +st: Bo.Stage(size, nm, Mm.Buffers.settle(ds), m), e: {Sr.Zero(Nu.n29(), w) == z : Bool}) ->
  Rel(free, nm, h, order, ts, U32{WCon{b0, WCon{b1, WCon{b2, w}}}}, m, a, n, xs, qs, Sv.Spirv.serve(U32{WCon{b0, WCon{b1, WCon{b2, w}}}}, h, ds, a, n, order, ts, gs, xs, qs), Md.Serve(U32{WCon{b0, WCon{b1, WCon{b2, w}}}}, m, a, n, Md.Rest{ts, gs, xs, qs}, Sv.Spirv.Host.most(h))):
  match z:
    case True{}:
      %Equal.sym(Word(Nu.n29()), w, Word.zero(Nu.n29()), Sr.zero.is(Nu.n29(), w, e)) :
        Rel(free, nm, h, order, ts, U32{WCon{b0, WCon{b1, WCon{b2, _}}}}, m, a, n, xs, qs, Sv.Spirv.serve(U32{WCon{b0, WCon{b1, WCon{b2, _}}}}, h, ds, a, n, order, ts, gs, xs, qs), Md.Serve(U32{WCon{b0, WCon{b1, WCon{b2, _}}}}, m, a, n, Md.Rest{ts, gs, xs, qs}, Sv.Spirv.Host.most(h)))
      low(b0, b1, b2, free, nm, h, order, ts, m, a, n, xs, qs, size, ds, gs, g, sm, st)
    case False{}:
      Inl{Sr.high(b0, b1, b2, w, m, a, n, Md.Rest{ts, gs, xs, qs}, Sv.Spirv.Host.most(h), e)}

# LEMMA
def serve(s: U32, +free: Bool, +nm: U32, +h: Sv.Spirv.Host, +order: List<&2, Nat>, +ts: X.Rounds(), +m: Mm.Buffers, +a: U32, +n: U32, +xs: X.Bs(), +qs: X.Bs(), +size: Nat, +ds: Mm.Buffers, +gs: X.Grows(), +g: X.Grants(free, gs), +sm: Bo.Low(Sv.Spirv.Host.most(h)), +st: Bo.Stage(size, nm, Mm.Buffers.settle(ds), m)) ->
  Rel(free, nm, h, order, ts, s, m, a, n, xs, qs, Sv.Spirv.serve(s, h, ds, a, n, order, ts, gs, xs, qs), Md.Serve(s, m, a, n, Md.Rest{ts, gs, xs, qs}, Sv.Spirv.Host.most(h))):
  match s:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, +w}}}}:
      by(Sr.Zero(Nu.n29(), w), b0, b1, b2, w, free, nm, h, order, ts, m, a, n, xs, qs, size, ds, gs, g, sm, st, {==})

# The model alone
# ---------------

def Next.told(t: X.Told, +ts: X.Rounds(), +gs: X.Grows()) -> Md.Cfg:
  match t:
    case X.Told{+m, +xs, +qs}:
      Md.Next(m, Md.Rest{ts, gs, xs, qs})

def told.with(r: MS(), +ys: X.Bs(), +qs: X.Bs(), +ts: X.Rounds(), +gs: X.Grows(), +m1: Mm.Buffers, +xs1: X.Bs(), +qs1: X.Bs(), h: {X.Told.with(r, ys, qs) == Some{X.Told{m1, xs1, qs1}} : Maybe<&2, X.Told>}) -> {Md.Next.if(r, Md.Rest{ts, gs, ys, qs}) == Md.Next(m1, Md.Rest{ts, gs, xs1, qs1}) : Md.Cfg}:
  match r h:
    case None{} e:
      K.none.some(X.Told, {Md.Cfg.bad{} == Md.Next(m1, Md.Rest{ts, gs, xs1, qs1}) : Md.Cfg}, X.Told{m1, xs1, qs1}, e)
    case Some{+d} e:
      Equal.cong(X.Told, Md.Cfg, t => Next.told(t, ts, gs), X.Told{d, ys, qs}, X.Told{m1, xs1, qs1}, K.some.inj(X.Told, X.Told{d, ys, qs}, X.Told{m1, xs1, qs1}, e))

def told.input(ok: Bool, +m: Mm.Buffers, +a: U32, +n: U32, +x: List<&2, Word(8n)>, +xs: X.Bs(), +qs: X.Bs(), +ts: X.Rounds(), +gs: X.Grows(), +m1: Mm.Buffers, +xs1: X.Bs(), +qs1: X.Bs(), h: {X.Told.input(ok, m, a, n, x, xs, qs) == Some{X.Told{m1, xs1, qs1}} : Maybe<&2, X.Told>}) ->
  {Md.Input.if(ok, m, a, n, x, xs, ts, gs, qs) == Md.Next(m1, Md.Rest{ts, gs, xs1, qs1}) : Md.Cfg}:
  match ok h:
    case True{} e:
      told.with(Sv.Spirv.put(m, a, n, x), Bool.pick(X.Bs(), Sv.Spirv.is_short(x, n), Con{x, xs}, xs), qs, ts, gs, m1, xs1, qs1, e)
    case False{} e:
      K.none.some(X.Told, {Md.Input.if(False{}, m, a, n, x, xs, ts, gs, qs) == Md.Next(m1, Md.Rest{ts, gs, xs1, qs1}) : Md.Cfg}, X.Told{m1, xs1, qs1}, e)

def told.ask(q: Maybe<&2, List<&2, Word(8n)>>, +m: Mm.Buffers, +xs: X.Bs(), +qs: X.Bs(), +ts: X.Rounds(), +gs: X.Grows(), +m1: Mm.Buffers, +xs1: X.Bs(), +qs1: X.Bs(), h: {X.Told.ask(q, m, xs, qs) == Some{X.Told{m1, xs1, qs1}} : Maybe<&2, X.Told>}) ->
  {Md.Ask(q, m, Md.Rest{ts, gs, xs, qs}) == Md.Next(m1, Md.Rest{ts, gs, xs1, qs1}) : Md.Cfg}:
  match q h:
    case None{} e:
      K.none.some(X.Told, {Md.Cfg.bad{} == Md.Next(m1, Md.Rest{ts, gs, xs1, qs1}) : Md.Cfg}, X.Told{m1, xs1, qs1}, e)
    case Some{+y} e:
      Equal.cong(X.Told, Md.Cfg, t => Next.told(t, ts, gs), X.Told{m, xs, Con{y, qs}}, X.Told{m1, xs1, qs1}, K.some.inj(X.Told, X.Told{m, xs, Con{y, qs}}, X.Told{m1, xs1, qs1}, e))

# LEMMA
def told(k: X.Asking, xs: X.Bs(), +m: Mm.Buffers, +a: U32, +n: U32, +qs: X.Bs(), +most: U32, +ts: X.Rounds(), +gs: X.Grows(), +m1: Mm.Buffers, +xs1: X.Bs(), +qs1: X.Bs(), h: Told.of(k, m, a, n, xs, qs, most, X.Told{m1, xs1, qs1})) ->
  {Md.Serve(X.Asking.status(k), m, a, n, Md.Rest{ts, X.Asking.grows(k, gs), xs, qs}, most) == Md.Next(m1, Md.Rest{ts, gs, xs1, qs1}) : Md.Cfg}:
  match k xs h:
    case X.Asking.none{} +ys e:
      Equal.cong(X.Told, Md.Cfg, t => Next.told(t, ts, gs), X.Told{m, ys, qs}, X.Told{m1, xs1, qs1}, K.some.inj(X.Told, X.Told{m, ys, qs}, X.Told{m1, xs1, qs1}, e))
    case X.Asking.input{} Nil{} e:
      K.none.some(X.Told, {Md.Input(m, a, n, Md.Rest{ts, gs, Nil{}, qs}) == Md.Next(m1, Md.Rest{ts, gs, xs1, qs1}) : Md.Cfg}, X.Told{m1, xs1, qs1}, e)
    case X.Asking.input{} Con{+x, +ys} e:
      told.input(Sv.Spirv.input.fits(List.length(&2, Word(8n), x)), m, a, n, x, ys, qs, ts, gs, m1, xs1, qs1, e)
    case X.Asking.said{} +ys e:
      told.ask(Sv.Spirv.said(m, a, n), m, ys, qs, ts, gs, m1, xs1, qs1, e)
    case X.Asking.pages{+x} +ys e:
      told.with(Md.Granted(m, a, n, x, most), ys, qs, ts, gs, m1, xs1, qs1, e)
