# The kinds calls and notes, when the jump is Firm
# ================================================
#
# The same four facts for both kinds: the fetch runs, the jump is sure, no call of the machine is open, and the lane is not before the call beside (Join is 0). The last one is why Firm asks for a frame: the kind calls says nothing of
# Join when the jump goes on with no frame (./lanes_kind_calls.bend).

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/names.bend as Nm
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_behind_firm.bend as Fm
import ./lanes_behind_leads.bend as Bls
import ./lanes_behind_low.bend as Lo
import ./lanes_firm_facts.bend as Ff
import ./lanes_kind_calls.bend as Kc
import ./lanes_kinds.bend as Kd
import ./lanes_lane.bend as L
import ./lanes_now.bend as N
import ./lanes_steps.bend as T
import ./lanes_turn_last.bend as Tl

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Framed(+n: U32, +x: Me.St) -> Bool:
  L.Is(G.IsFrame(G.V(G.KH())), n, x)

# the two facts that the mark and the keys give. x: after the head
def Free(+x: Me.St) -> Data:
  Gc.And(L.Var(x, Ma.Sp(), 1), {T.D(C.St.vs(x), G.Join()) == 0 : U32})

def calls.keys(-X: Type, +n: U32, +k: Me.St, +fr: Yes(Framed(n, k)), h: Gc.Alt(No(Kc.Framed(n, k)), Gc.And(Yes(Kc.Framed(n, k)), Kc.Passes(n, k))), f: No(Kd.Joins(n, k)) -> X) -> X:
  match h:
    case Inl{+e}:
      K.ft(X, Equal.trans(Bool, True{}, Framed(n, k), False{}, Equal.sym(Bool, Framed(n, k), True{}, fr), e))
    case Inr{Tuple{_, Tuple{_, Tuple{+j, _}}}}:
      f(j)

def calls.by(+o: Ma.Op, +n: U32, +x: Me.St, +l: Tl.Long(x), +w: {Nm.Never(G.Group.op(o), G.Join()) == True{} : Bool}, +ws: {Nm.Never(G.Group.op(o), Ma.Sp()) == True{} : Bool}, +fe: {Framed(n, Kd.Keys(n, Kd.Op(o, n, x))) == Framed(n, Kd.Keys(n, x)) : Bool}, +fr: Yes(Framed(n, Kd.Keys(n, x))), h: Kc.By(o, n, x)) -> Free(x):
  match h:
    case Tuple{_, Tuple{_, Tuple{+sa, Tuple{_, Tuple{_, Tuple{_, +j}}}}}}:
      (Ff.safe(o, n, x, l, ws, sa), calls.keys({T.D(C.St.vs(x), G.Join()) == 0 : U32}, n, Kd.Keys(n, Kd.Op(o, n, x)), Equal.trans(Bool, Framed(n, Kd.Keys(n, Kd.Op(o, n, x))), Framed(n, Kd.Keys(n, x)), True{}, fe, fr), j, e => Lo.joined(o, n, x, l, w, e)))

def calls.of(+n: U32, +x: Me.St, +l: Tl.Long(x), +fr: Yes(Framed(n, Kd.Keys(n, x))), h: Kc.Jumps(n, x)) -> Free(x):
  match h:
    case Inl{+m}:
      calls.by(Ma.Op.jump_one{}, n, x, l, {==}, {==}, Ff.framed(Ma.Op.jump_one{}, n, x, l, {==}, {==}, {==}), fr, m)
    case Inr{Inl{+m}}:
      calls.by(Ma.Op.jump_two{}, n, x, l, {==}, {==}, Ff.framed(Ma.Op.jump_two{}, n, x, l, {==}, {==}, {==}), fr, m)
    case Inr{Inr{+m}}:
      calls.by(Ma.Op.goto_one{}, n, x, l, {==}, {==}, Ff.framed(Ma.Op.goto_one{}, n, x, l, {==}, {==}, {==}), fr, m)

def notes.by(+o: Ma.Op, +n: U32, +x: Me.St, +l: Tl.Long(x), +ws: {Nm.Never(G.Group.op(o), Ma.Sp()) == True{} : Bool}, h: Kd.Marked(2n, n, Kd.Op(o, n, x))) -> L.Var(x, Ma.Sp(), 1):
  match h:
    case Tuple{_, Tuple{+sa, _}}:
      Ff.safe(o, n, x, l, ws, sa)

def notes.of(+n: U32, +x: Me.St, +l: Tl.Long(x), h: Kd.Jumps(2n, n, x)) -> L.Var(x, Ma.Sp(), 1):
  match h:
    case Inl{Tuple{_, +m}}:
      notes.by(Ma.Op.jump_one{}, n, x, l, {==}, m)
    case Inr{Inl{Tuple{_, +m}}}:
      notes.by(Ma.Op.jump_two{}, n, x, l, {==}, m)
    case Inr{Inr{Tuple{_, +m}}}:
      notes.by(Ma.Op.goto_one{}, n, x, l, {==}, m)

# THE FACTS. x: the lane before its turn
def Firms(+n: U32, +x: Me.St) -> Data:
  Gc.And(Yes(L.Is(N.Sure(), n, Kd.Fetched(n, x))), Gc.And(L.Var(Kd.Fetched(n, x), Ma.Sp(), 1), Gc.And({T.D(C.St.vs(x), G.Join()) == 0 : U32}, Hp.Ex(Me.St, y => {L.Does(L.Fetch.code(), n, x) == Some{y} : Maybe<&2, Me.St>}))))

def halves(+n: U32, +x: Me.St, h: Yes(Fm.Firm(n, x))) -> Gc.And(Yes(L.Is(N.Sure(), n, Kd.Fetched(n, x))), Yes(Framed(n, Kd.Keys(n, Kd.Fetched(n, x))))):
  Tl.both(L.Is(N.Sure(), n, Kd.Fetched(n, x)), Framed(n, Kd.Keys(n, Kd.Fetched(n, x))), Fm.framed(n, x, h))

def ran.of(+n: U32, +m: Maybe<&2, Me.St>, h: Kc.Of(L.Deed.ran(n, m))) -> Hp.Ex(Me.St, y => {m == Some{y} : Maybe<&2, Me.St>}):
  match m:
    case None{}:
      Kc.both(Hp.Ex(Me.St, y => {None{} == Some{y} : Maybe<&2, Me.St>}), L.Deed.plain{}, h, {==})
    case Some{+y}:
      (y, {==})

def ran(+n: U32, +x: Me.St, +e: {L.Deed.of(n, x) == L.Deed.calls{} : L.Deed}) -> Hp.Ex(Me.St, y => {L.Does(L.Fetch.code(), n, x) == Some{y} : Maybe<&2, Me.St>}):
  +m = {L.Does(L.Fetch.code(), n, x) : Maybe<&2, Me.St>}
  ran.of(n, m, K.p2.snd(No(Kd.Fails(n, x)), Kc.Of(L.Deed.ran(n, m)), Kc.second(Kd.Fails(n, x), L.Deed.fails{}, L.Deed.ran(n, m), (%Equal.sym(L.Deed, L.Deed.of(n, x), L.Deed.calls{}, e) : Kc.Of(_); {==}), {==})))

def calls.with(+n: U32, +x: Me.St, +l: Tl.Long(x), +e: {L.Deed.of(n, x) == L.Deed.calls{} : L.Deed}, h: Gc.And(Yes(L.Is(N.Sure(), n, Kd.Fetched(n, x))), Yes(Framed(n, Kd.Keys(n, Kd.Fetched(n, x))))), g: Kc.Is.calls(n, x)) -> Firms(n, x):
  (+s, +fr) = h
  (_, +j) = g
  +ly = {Tl.len(L.Fetch.code(), n, x, l) : Tl.Long(Kd.Fetched(n, x))}
  +f = {calls.of(n, Kd.Fetched(n, x), ly, fr, j) : Free(Kd.Fetched(n, x))}
  +a = {K.p2.fst(L.Var(Kd.Fetched(n, x), Ma.Sp(), 1), {T.D(C.St.vs(Kd.Fetched(n, x)), G.Join()) == 0 : U32}, f) : L.Var(Kd.Fetched(n, x), Ma.Sp(), 1)}
  (s, (a, (Lo.fetched(n, x, K.p2.snd(L.Var(Kd.Fetched(n, x), Ma.Sp(), 1), {T.D(C.St.vs(Kd.Fetched(n, x)), G.Join()) == 0 : U32}, f)), ran(n, x, e))))

# LEMMAs
def calls(+n: U32, +x: Me.St, +l: Tl.Long(x), h: Fm.Deeds(L.Deed.calls{}, n, x)) -> Firms(n, x):
  (+e, +f) = h
  calls.with(n, x, l, e, halves(n, x, f), Kc.is.calls(n, x, e))

def notes(+n: U32, +x: Me.St, +l: Tl.Long(x), h: Fm.Deeds(L.Deed.notes{}, n, x)) -> Firms(n, x):
  (+e, +f) = h
  (K.p2.fst(Yes(L.Is(N.Sure(), n, Kd.Fetched(n, x))), Yes(Framed(n, Kd.Keys(n, Kd.Fetched(n, x)))), halves(n, x, f)),
    (notes.of(n, Kd.Fetched(n, x), Tl.len(L.Fetch.code(), n, x, l), K.p2.snd(No(Kd.Fails(n, x)), Kd.Jumps(2n, n, Kd.Fetched(n, x)), Kd.is.notes(n, x, e))), (Lo.notes(n, x, l, e), Bls.came(n, x, L.Deed.notes{}, 2n, e, {==}, {==}))))

# for a kind q
def Facts(+q: L.Deed) -> Type:
  @+n: U32 -> @+x: Me.St -> @+l: Tl.Long(x) -> @+h: Fm.Deeds(q, n, x) -> Firms(n, x)
