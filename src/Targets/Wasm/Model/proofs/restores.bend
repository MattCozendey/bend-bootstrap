# A replay with the requests so far is the session of the ordinary module on all responses
# ========================================================================================
#
# LEMMA restore_is_run. Sent is a function, and a function is used once. So the search for a request that is not the one of the program goes
# first, without it (Found), and Sent is used once, at the place that the search gives.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../Pair/Model/host.bend as H
import ../../../Pair/Model/proofs/host.bend as S
import ../../../shared/target.bend as T
import ../../../shared/outcome.bend as Oc
import ../impl.bend as W
import ../host.bend as Wh

# The statement
# -------------

# a session with less responses gave o, and it is right about the requests qs: a trace is just these requests with no result
def Fits(o: Oc.Outcome, qs: List<&2, T.Bytes()>) -> Type:
  match o:
    case Oc.Outcome.halt{_, _}: Empty
    case Oc.Outcome.yield{ps}: {ps == qs : List<&2, T.Bytes()>}
    case _: Unit

# qs are the first requests of the program: with the first k responses it stops at the request k + 1 of them, or at a limit
def Sent(run: Nat -> List<&2, T.Bytes()> -> Oc.Outcome, +rs: List<&2, T.Bytes()>, +qs: List<&2, T.Bytes()>) -> Type:
  @+g: Nat -> @+k: Nat -> {Nat.is_lt(k, List.length(&2, T.Bytes(), qs)) == True{} : Bool} ->
    Fits(run(g)(List.take(&2, T.Bytes(), rs, k)), List.take(&2, T.Bytes(), qs, 1n+k))

# WASM, for any module w, any engine d and any fuel f. Each request of qs has a response
def Wasm.restore_is_run() -> Type:
  @+f: Nat -> @+w: T.Bytes() -> @+i: T.Bytes() -> @+rs: List<&2, T.Bytes()> -> @+d: W.Wasm.Engine -> @+qs: List<&2, T.Bytes()> ->
    {Nat.is_le(List.length(&2, T.Bytes(), qs), List.length(&2, T.Bytes(), rs)) == True{} : Bool} ->
    Sent(g => xs => W.Wasm.run_session(g, w, i, xs, d), rs, qs) ->
    {Wh.Wasm.restore(f, w, i, rs, d, qs) == W.Wasm.run_session(f, w, i, rs, d) : Oc.Outcome}

# Requests that are alike
# -----------------------

def Bss() -> Data:
  List<&2, T.Bytes()>

def Len(xs: Bss()) -> Nat:
  List.length(&2, T.Bytes(), xs)

def Take(xs: Bss(), n: Nat) -> Bss():
  List.take(&2, T.Bytes(), xs, n)

def Alike(ps: Bss(), qs: Bss()) -> Bool:
  match ps qs:
    case Nil{} Nil{}:
      True{}
    case Con{p, ps2} Con{q, qs2}:
      Bool.and(H.Request.same(q, p), Alike(ps2, qs2))
    case _ _:
      False{}

def byte.same(+x: Word(8n)) -> {Sd.Byte.is_eq(x, x) == True{} : Bool}:
  %Equal.sym(Cmp, Word.cmp(8n, x, x), Nat.cmp(Word.to_nat(8n, x), Word.to_nat(8n, x)), Q.cmp.to(8n, x, x)) : {Cmp.is_eq(_) == True{} : Bool}
  K.eq.refl(Word.to_nat(8n, x))

def same.refl(xs: T.Bytes()) -> {H.Request.same(xs, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      K.and.i(Sd.Byte.is_eq(x, x), H.Request.same(rest, rest), byte.same(x), same.refl(rest))

def alike.refl(qs: Bss()) -> {Alike(qs, qs) == True{} : Bool}:
  match qs:
    case Nil{}:
      {==}
    case Con{+q, +rest}:
      K.and.i(H.Request.same(q, q), Alike(rest, rest), same.refl(q), alike.refl(rest))

# the outcome is not right about the requests qs
def Bad(o: Oc.Outcome, +qs: Bss()) -> Data:
  match o:
    case Oc.Outcome.halt{_, _}:
      Unit
    case Oc.Outcome.yield{ps}:
      {Alike(ps, qs) == False{} : Bool}
    case _:
      Empty

def alike.no(+ps: Bss(), +qs: Bss(), +e: {ps == qs : Bss()}, h: {Alike(ps, qs) == False{} : Bool}) -> Empty:
  K.ft(Empty, Equal.trans(Bool, True{}, Alike(ps, ps), False{}, Equal.sym(Bool, Alike(ps, ps), True{}, alike.refl(ps)), (%Equal.sym(Bss(), ps, qs, e) : {Alike(ps, _) == False{} : Bool}; h)))

def fits.no(o: Oc.Outcome, +qs: Bss(), f: Fits(o, qs), b: Bad(o, qs)) -> Empty:
  match o:
    case Oc.Outcome.halt{_, _}:
      f
    case Oc.Outcome.yield{+ps}:
      alike.no(ps, qs, f, b)
    case Oc.Outcome.out_of_memory{}:
      b
    case Oc.Outcome.out_of_stack{}:
      b
    case Oc.Outcome.refused{}:
      b
    case Oc.Outcome.no_result{}:
      b
    case Oc.Outcome.unsupported{}:
      b
    case Oc.Outcome.trap{}:
      b
    case Oc.Outcome.not_done{}:
      b

def bad.cons(o: Oc.Outcome, +p: T.Bytes(), +q: T.Bytes(), +qs: Bss(), +e: {H.Request.same(q, p) == True{} : Bool}, b: Bad(o, qs)) -> Bad(W.Wasm.session.cons(p, o), Con{q, qs}):
  match o:
    case Oc.Outcome.halt{_, _}:
      Unit{}
    case Oc.Outcome.yield{+ps}:
      %Equal.sym(Bool, H.Request.same(q, p), True{}, e) : {Bool.and(_, Alike(ps, qs)) == False{} : Bool}
      b
    case Oc.Outcome.out_of_memory{}:
      b
    case Oc.Outcome.out_of_stack{}:
      b
    case Oc.Outcome.refused{}:
      b
    case Oc.Outcome.no_result{}:
      b
    case Oc.Outcome.unsupported{}:
      b
    case Oc.Outcome.trap{}:
      b
    case Oc.Outcome.not_done{}:
      b

# The search
# ----------

def Miss(+rs: Bss(), +qs: Bss(), +t: W.Wasm.Turn, +k: Nat) -> Data:
  K.P2({Nat.is_lt(k, Len(qs)) == True{} : Bool}, Bad(W.Wasm.run_session.turn(Take(rs, k), t), Take(qs, 1n+k)))

def Found(+rs: Bss(), +qs: Bss(), +t: W.Wasm.Turn) -> Data:
  S.Any({Wh.Wasm.replay(rs, qs, t) == W.Wasm.run_session.turn(rs, t) : Oc.Outcome}, S.Ex(Nat, k => Miss(rs, qs, t, k)))

def first(+qs: Bss()) -> {Nat.is_lt(0n, 1n+Len(qs)) == True{} : Bool}:
  K.le.lt(0n, 1n+Len(qs), K.le.of_zero(Len(qs)))

def next(+r: T.Bytes(), +rest: Bss(), +old: T.Bytes(), +more: Bss(), +q: T.Bytes(), +x: W.Wasm.Instance, +left: Nat, +e: {H.Request.same(old, q) == True{} : Bool}, h: Found(rest, more, W.Wasm.turn(left, x, r))) ->
  Found(Con{r, rest}, Con{old, more}, W.Wasm.Turn.effect{q, x, left}):
  match h:
    case Inl{i}:
      Inl{(%Equal.sym(Bool, H.Request.same(old, q), True{}, e) : {Wh.Wasm.checked(_, q, u => Wh.Wasm.replay(rest, more, W.Wasm.turn(left, x, r))) == W.Wasm.session.cons(q, W.Wasm.run_session.turn(rest, W.Wasm.turn(left, x, r))) : Oc.Outcome};
        Equal.cong(Oc.Outcome, Oc.Outcome, o => W.Wasm.session.cons(q, o), Wh.Wasm.replay(rest, more, W.Wasm.turn(left, x, r)), W.Wasm.run_session.turn(rest, W.Wasm.turn(left, x, r)), i))}
    case Inr{(+k, (+l, +b))}:
      Inr{(1n+k, (l, bad.cons(W.Wasm.run_session.turn(Take(rest, k), W.Wasm.turn(left, x, r)), q, old, Take(more, 1n+k), e, b)))}

def next.if(ok: Bool, +r: T.Bytes(), +rest: Bss(), +old: T.Bytes(), +more: Bss(), +q: T.Bytes(), +x: W.Wasm.Instance, +left: Nat, +e: {H.Request.same(old, q) == ok : Bool}, h: Found(rest, more, W.Wasm.turn(left, x, r))) ->
  Found(Con{r, rest}, Con{old, more}, W.Wasm.Turn.effect{q, x, left}):
  match ok:
    case True{}:
      next(r, rest, old, more, q, x, left, e, h)
    case False{}:
      Inr{(0n, (first(more), (%Equal.sym(Bool, H.Request.same(old, q), False{}, e) : {Bool.and(_, Alike(Nil{}, Take(more, 0n))) == False{} : Bool}; {==})))}

def found(rs: Bss(), qs: Bss(), t: W.Wasm.Turn, +l: {Nat.is_le(Len(qs), Len(rs)) == True{} : Bool}) -> Found(rs, qs, t):
  match rs qs t:
    case Nil{} Nil{} _:
      Inl{{==}}
    case Con{_, _} Nil{} _:
      Inl{{==}}
    case Nil{} Con{+old, +more} +t2:
      K.ff(Found(Nil{}, Con{old, more}, t2), l)
    case Con{+r, +rest} Con{+old, +more} W.Wasm.Turn.effect{+q, +x, +left}:
      next.if(H.Request.same(old, q), r, rest, old, more, q, x, left, {==}, found(rest, more, W.Wasm.turn(left, x, r), l))
    case Con{_, _} Con{_, +more} W.Wasm.Turn.halt{_}:
      Inr{(0n, (first(more), Unit{}))}
    case Con{_, _} Con{_, _} W.Wasm.Turn.out_of_memory{}:
      Inl{{==}}
    case Con{_, _} Con{_, _} W.Wasm.Turn.out_of_stack{}:
      Inl{{==}}
    case Con{_, _} Con{_, _} W.Wasm.Turn.no_result{}:
      Inl{{==}}
    case Con{_, _} Con{_, _} W.Wasm.Turn.unsupported{}:
      Inl{{==}}
    case Con{_, _} Con{_, _} W.Wasm.Turn.trap{}:
      Inl{{==}}
    case Con{_, _} Con{_, _} W.Wasm.Turn.not_done{}:
      Inl{{==}}

# The replay
# ----------

def replay.of(+rs: Bss(), +qs: Bss(), +t: W.Wasm.Turn, r: Found(rs, qs, t), h: @+k: Nat -> {Nat.is_lt(k, Len(qs)) == True{} : Bool} -> Fits(W.Wasm.run_session.turn(Take(rs, k), t), Take(qs, 1n+k))) ->
  {Wh.Wasm.replay(rs, qs, t) == W.Wasm.run_session.turn(rs, t) : Oc.Outcome}:
  match r:
    case Inl{e}:
      e
    case Inr{(+k, (+l, +b))}:
      Empty.absurd({Wh.Wasm.replay(rs, qs, t) == W.Wasm.run_session.turn(rs, t) : Oc.Outcome}, fits.no(W.Wasm.run_session.turn(Take(rs, k), t), Take(qs, 1n+k), h(k)(l), b))

def retry(ok: Bool, +f: Nat, +x: W.Wasm.Instance, +i: T.Bytes(), +rs: Bss(), +qs: Bss(), +l: {Nat.is_le(Len(qs), Len(rs)) == True{} : Bool}, h: @+k: Nat -> {Nat.is_lt(k, Len(qs)) == True{} : Bool} -> Fits(W.Wasm.run_session.instance(ok, f, x, i, Take(rs, k)), Take(qs, 1n+k))) ->
  {Wh.Wasm.retry(ok, f, x, i, rs, qs) == W.Wasm.run_session.instance(ok, f, x, i, rs) : Oc.Outcome}:
  match ok:
    case True{}:
      replay.of(rs, qs, W.Wasm.turn(f, x, i), found(rs, qs, W.Wasm.turn(f, x, i), l), h)
    case False{}:
      {==}

def remake(m: W.Wasm.Made, +f: Nat, +i: T.Bytes(), +rs: Bss(), +qs: Bss(), +l: {Nat.is_le(Len(qs), Len(rs)) == True{} : Bool}, h: @+k: Nat -> {Nat.is_lt(k, Len(qs)) == True{} : Bool} -> Fits(W.Wasm.run_session.made(f, m, i, Take(rs, k)), Take(qs, 1n+k))) ->
  {Wh.Wasm.remake(f, m, i, rs, qs) == W.Wasm.run_session.made(f, m, i, rs) : Oc.Outcome}:
  match m:
    case W.Wasm.Made.instance{+x, +used}:
      retry(W.Wasm.run.is_host(x), Nat.sub(f, used), x, i, rs, qs, l, h)
    case W.Wasm.Made.unsupported{}:
      {==}
    case W.Wasm.Made.refused{}:
      {==}
    case W.Wasm.Made.out_of_memory{}:
      {==}
    case W.Wasm.Made.trap{}:
      {==}
    case W.Wasm.Made.exception{}:
      {==}
    case W.Wasm.Made.out_of_stack{}:
      {==}
    case W.Wasm.Made.not_done{}:
      {==}

# LEMMA
def restore_is_run() -> Wasm.restore_is_run():
  +f => +w => +i => +rs => +d => +qs => +l => h => remake(W.Wasm.instantiate(f, w, d), f, i, rs, qs, l, +k => g => h(f)(k)(g))
