# Facts about X86: multi-step execution calculus for Exec.step
# ============================================================

import Base
import ../../../X86/shared/word.bend as XW
import ../../../X86/shared/exec.bend as XE
import ../../../X86/impl.bend as X8
import ../wasm/kit.bend as K

def Bs() -> Data:
  List<&2, Word(8n)>

# Multi-step next relation
# ------------------------

def Steps(k: Nat, +s0: XE.State, +s1: XE.State) -> Data:
  match k:
    case 0n:
      {s0 == s1 : XE.State}
    case 1n+p:
      Sigma<&2, &2, XE.State, sm => K.P2({XE.Exec.step(s0) == XE.Step.next{sm} : XE.Step}, Steps(p, sm, s1))>

def steps.refl(+s: XE.State) -> Steps(0n, s, s):
  {==}

def steps.one(+s0: XE.State, +s1: XE.State, h: {XE.Exec.step(s0) == XE.Step.next{s1} : XE.Step}) -> Steps(1n, s0, s1):
  (s1, (h, {==}))

def steps.trans(k1: Nat, +k2: Nat, +s0: XE.State, +s1: XE.State, +s2: XE.State, p1: Steps(k1, s0, s1), p2: Steps(k2, s1, s2)) ->
  Steps(Nat.add(k1, k2), s0, s2):
  match k1:
    case 0n:
      %Equal.sym(XE.State, s0, s1, p1) : Steps(k2, _, s2)
      p2
    case 1n++q:
      (+sm, r) = p1
      (e, rest) = r
      (sm, (e, steps.trans(q, k2, sm, s1, s2, rest, p2)))

# Session loop over Steps
# -----------------------

def steps.session.add(k: Nat, +r: Nat, +s0: XE.State, +s1: XE.State, p: Steps(k, s0, s1)) ->
  {X8.X86.session.loop(Nat.add(k, r), s0) == X8.X86.session.loop(r, s1) : X8.X86.SessionOutcome}:
  match k:
    case 0n:
      %p : {X8.X86.session.loop(r, s0) == X8.X86.session.loop(r, _) : X8.X86.SessionOutcome}
      {==}
    case 1n++q:
      (+sm, qr) = p
      (e, rest) = qr
      %Equal.sym(XE.Step, XE.Exec.step(s0), XE.Step.next{sm}, e) :
        {X8.X86.session.step(_, s2 => X8.X86.session.loop(Nat.add(q, r), s2)) == X8.X86.session.loop(r, s1) : X8.X86.SessionOutcome}
      steps.session.add(q, r, sm, s1, rest)

def steps.session.short(k: Nat, f: Nat, +s0: XE.State, +s1: XE.State, p: Steps(k, s0, s1), h: {Nat.is_le(f, k) == True{} : Bool}) ->
  {X8.X86.session.loop(f, s0) == X8.X86.SessionOutcome.not_done{} : X8.X86.SessionOutcome}:
  match k f:
    case 0n 0n:
      {==}
    case 0n 1n+g:
      K.ff({X8.X86.session.loop(1n+g, s0) == X8.X86.SessionOutcome.not_done{} : X8.X86.SessionOutcome}, h)
    case 1n+_ 0n:
      {==}
    case 1n++q 1n++g:
      (+sm, qr) = p
      (e, rest) = qr
      %Equal.sym(XE.Step, XE.Exec.step(s0), XE.Step.next{sm}, e) :
        {X8.X86.session.step(_, s2 => X8.X86.session.loop(g, s2)) == X8.X86.SessionOutcome.not_done{} : X8.X86.SessionOutcome}
      steps.session.short(q, g, sm, s1, rest, h)

def le.false.le(f: Nat, k: Nat, e: {Nat.is_le(f, k) == False{} : Bool}) -> {Nat.is_le(k, f) == True{} : Bool}:
  match f k:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      K.ft({Nat.is_le(1n+q, 0n) == True{} : Bool}, e)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      le.false.le(p, q, e)

def le.or.gt.if(b: Bool, +f: Nat, +k: Nat, e: {Nat.is_le(f, k) == b : Bool}) ->
  Either<&2, &2, {Nat.is_le(f, k) == True{} : Bool}, {Nat.add(k, Nat.sub(f, k)) == f : Nat}>:
  match b:
    case True{}:
      Inl{e}
    case False{}:
      Inr{K.le.sub(k, f, le.false.le(f, k, e))}

def steps.session.split.of(+k: Nat, +f: Nat, e: Either<&2, &2, {Nat.is_le(f, k) == True{} : Bool}, {Nat.add(k, Nat.sub(f, k)) == f : Nat}>, +s0: XE.State, +s1: XE.State, p: Steps(k, s0, s1)) ->
  Either<&2, &2, {X8.X86.session.loop(f, s0) == X8.X86.SessionOutcome.not_done{} : X8.X86.SessionOutcome},
    Sigma<&2, &2, Nat, r => K.P2({Nat.add(k, r) == f : Nat}, {X8.X86.session.loop(f, s0) == X8.X86.session.loop(r, s1) : X8.X86.SessionOutcome})>>:
  match e:
    case Inl{hl}:
      Inl{steps.session.short(k, f, s0, s1, p, hl)}
    case Inr{+es}:
      +r = Nat.sub(f, k)
      Inr{(r, (es, (%es : {X8.X86.session.loop(_, s0) == X8.X86.session.loop(r, s1) : X8.X86.SessionOutcome}; steps.session.add(k, r, s0, s1, p))))}

def steps.session.split(+k: Nat, +f: Nat, +s0: XE.State, +s1: XE.State, p: Steps(k, s0, s1)) ->
  Either<&2, &2, {X8.X86.session.loop(f, s0) == X8.X86.SessionOutcome.not_done{} : X8.X86.SessionOutcome},
    Sigma<&2, &2, Nat, r => K.P2({Nat.add(k, r) == f : Nat}, {X8.X86.session.loop(f, s0) == X8.X86.session.loop(r, s1) : X8.X86.SessionOutcome})>>:
  steps.session.split.of(k, f, le.or.gt.if(Nat.is_le(f, k), f, k, {==}), s0, s1, p)

def steps.session.ge(+k: Nat, +f: Nat, +s0: XE.State, +s1: XE.State, p: Steps(k, s0, s1), h: {Nat.is_le(k, f) == True{} : Bool}) ->
  {X8.X86.session.loop(f, s0) == X8.X86.session.loop(Nat.sub(f, k), s1) : X8.X86.SessionOutcome}:
  +es = K.le.sub(k, f, h)
  %es : {X8.X86.session.loop(_, s0) == X8.X86.session.loop(Nat.sub(f, k), s1) : X8.X86.SessionOutcome}
  steps.session.add(k, Nat.sub(f, k), s0, s1, p)

# Batch loop over Steps
# ---------------------

def steps.batch.add(k: Nat, +r: Nat, +s0: XE.State, +s1: XE.State, p: Steps(k, s0, s1)) ->
  {X8.X86.batch.loop(Nat.add(k, r), s0) == X8.X86.batch.loop(r, s1) : X8.X86.Outcome}:
  match k:
    case 0n:
      %p : {X8.X86.batch.loop(r, s0) == X8.X86.batch.loop(r, _) : X8.X86.Outcome}
      {==}
    case 1n++q:
      (+sm, qr) = p
      (e, rest) = qr
      %Equal.sym(XE.Step, XE.Exec.step(s0), XE.Step.next{sm}, e) :
        {X8.X86.batch.step(_, s2 => X8.X86.batch.loop(Nat.add(q, r), s2)) == X8.X86.batch.loop(r, s1) : X8.X86.Outcome}
      steps.batch.add(q, r, sm, s1, rest)

def steps.batch.short(k: Nat, f: Nat, +s0: XE.State, +s1: XE.State, p: Steps(k, s0, s1), h: {Nat.is_le(f, k) == True{} : Bool}) ->
  {X8.X86.batch.loop(f, s0) == X8.X86.Outcome.not_done{} : X8.X86.Outcome}:
  match k f:
    case 0n 0n:
      {==}
    case 0n 1n+g:
      K.ff({X8.X86.batch.loop(1n+g, s0) == X8.X86.Outcome.not_done{} : X8.X86.Outcome}, h)
    case 1n+_ 0n:
      {==}
    case 1n++q 1n++g:
      (+sm, qr) = p
      (e, rest) = qr
      %Equal.sym(XE.Step, XE.Exec.step(s0), XE.Step.next{sm}, e) :
        {X8.X86.batch.step(_, s2 => X8.X86.batch.loop(g, s2)) == X8.X86.Outcome.not_done{} : X8.X86.Outcome}
      steps.batch.short(q, g, sm, s1, rest, h)

def steps.batch.split.of(+k: Nat, +f: Nat, e: Either<&2, &2, {Nat.is_le(f, k) == True{} : Bool}, {Nat.add(k, Nat.sub(f, k)) == f : Nat}>, +s0: XE.State, +s1: XE.State, p: Steps(k, s0, s1)) ->
  Either<&2, &2, {X8.X86.batch.loop(f, s0) == X8.X86.Outcome.not_done{} : X8.X86.Outcome},
    Sigma<&2, &2, Nat, r => K.P2({Nat.add(k, r) == f : Nat}, {X8.X86.batch.loop(f, s0) == X8.X86.batch.loop(r, s1) : X8.X86.Outcome})>>:
  match e:
    case Inl{hl}:
      Inl{steps.batch.short(k, f, s0, s1, p, hl)}
    case Inr{+es}:
      +r = Nat.sub(f, k)
      Inr{(r, (es, (%es : {X8.X86.batch.loop(_, s0) == X8.X86.batch.loop(r, s1) : X8.X86.Outcome}; steps.batch.add(k, r, s0, s1, p))))}

def steps.batch.split(+k: Nat, +f: Nat, +s0: XE.State, +s1: XE.State, p: Steps(k, s0, s1)) ->
  Either<&2, &2, {X8.X86.batch.loop(f, s0) == X8.X86.Outcome.not_done{} : X8.X86.Outcome},
    Sigma<&2, &2, Nat, r => K.P2({Nat.add(k, r) == f : Nat}, {X8.X86.batch.loop(f, s0) == X8.X86.batch.loop(r, s1) : X8.X86.Outcome})>>:
  steps.batch.split.of(k, f, le.or.gt.if(Nat.is_le(f, k), f, k, {==}), s0, s1, p)

def steps.batch.ge(+k: Nat, +f: Nat, +s0: XE.State, +s1: XE.State, p: Steps(k, s0, s1), h: {Nat.is_le(k, f) == True{} : Bool}) ->
  {X8.X86.batch.loop(f, s0) == X8.X86.batch.loop(Nat.sub(f, k), s1) : X8.X86.Outcome}:
  +es = K.le.sub(k, f, h)
  %es : {X8.X86.batch.loop(_, s0) == X8.X86.batch.loop(Nat.sub(f, k), s1) : X8.X86.Outcome}
  steps.batch.add(k, Nat.sub(f, k), s0, s1, p)

# Terminal outcomes (exit, yield, out_of_stack, trap)
# ---------------------------------------------------

def Session.is_unsup(o: X8.X86.SessionOutcome) -> Bool:
  match o:
    case X8.X86.SessionOutcome.unsupported{}:
      True{}
    case _:
      False{}

def Batch.is_unsup(o: X8.X86.Outcome) -> Bool:
  match o:
    case X8.X86.Outcome.unsupported{}:
      True{}
    case _:
      False{}

def session.not_unsup(+o: X8.X86.SessionOutcome, h: {Session.is_unsup(o) == False{} : Bool}) ->
  {o != X8.X86.SessionOutcome.unsupported{} : X8.X86.SessionOutcome}:
  e => K.ff(Empty, Equal.trans(Bool, False{}, Session.is_unsup(o), True{}, Equal.sym(Bool, Session.is_unsup(o), False{}, h), Equal.cong(X8.X86.SessionOutcome, Bool, x => Session.is_unsup(x), o, X8.X86.SessionOutcome.unsupported{}, e)))

def batch.not_unsup(+o: X8.X86.Outcome, h: {Batch.is_unsup(o) == False{} : Bool}) ->
  {o != X8.X86.Outcome.unsupported{} : X8.X86.Outcome}:
  e => K.ff(Empty, Equal.trans(Bool, False{}, Batch.is_unsup(o), True{}, Equal.sym(Bool, Batch.is_unsup(o), False{}, h), Equal.cong(X8.X86.Outcome, Bool, x => Batch.is_unsup(x), o, X8.X86.Outcome.unsupported{}, e)))

def steps.session.not_unsup.of(+k: Nat, +f: Nat, +s0: XE.State, +s1: XE.State,
  sp: Either<&2, &2, {X8.X86.session.loop(f, s0) == X8.X86.SessionOutcome.not_done{} : X8.X86.SessionOutcome},
    Sigma<&2, &2, Nat, r => K.P2({Nat.add(k, r) == f : Nat}, {X8.X86.session.loop(f, s0) == X8.X86.session.loop(r, s1) : X8.X86.SessionOutcome})>>,
  h: @+r: Nat -> {X8.X86.session.loop(r, s1) != X8.X86.SessionOutcome.unsupported{} : X8.X86.SessionOutcome}) ->
  {X8.X86.session.loop(f, s0) != X8.X86.SessionOutcome.unsupported{} : X8.X86.SessionOutcome}:
  match sp:
    case Inl{e}:
      %Equal.sym(X8.X86.SessionOutcome, X8.X86.session.loop(f, s0), X8.X86.SessionOutcome.not_done{}, e) :
        {_ != X8.X86.SessionOutcome.unsupported{} : X8.X86.SessionOutcome}
      session.not_unsup(X8.X86.SessionOutcome.not_done{}, {==})
    case Inr{(+r, (_, e))}:
      %Equal.sym(X8.X86.SessionOutcome, X8.X86.session.loop(f, s0), X8.X86.session.loop(r, s1), e) :
        {_ != X8.X86.SessionOutcome.unsupported{} : X8.X86.SessionOutcome}
      h(r)

def steps.session.not_unsup(+k: Nat, +f: Nat, +s0: XE.State, +s1: XE.State, p: Steps(k, s0, s1),
  h: @+r: Nat -> {X8.X86.session.loop(r, s1) != X8.X86.SessionOutcome.unsupported{} : X8.X86.SessionOutcome}) ->
  {X8.X86.session.loop(f, s0) != X8.X86.SessionOutcome.unsupported{} : X8.X86.SessionOutcome}:
  steps.session.not_unsup.of(k, f, s0, s1, steps.session.split(k, f, s0, s1, p), h)

def steps.batch.not_unsup.of(+k: Nat, +f: Nat, +s0: XE.State, +s1: XE.State,
  sp: Either<&2, &2, {X8.X86.batch.loop(f, s0) == X8.X86.Outcome.not_done{} : X8.X86.Outcome},
    Sigma<&2, &2, Nat, r => K.P2({Nat.add(k, r) == f : Nat}, {X8.X86.batch.loop(f, s0) == X8.X86.batch.loop(r, s1) : X8.X86.Outcome})>>,
  h: @+r: Nat -> {X8.X86.batch.loop(r, s1) != X8.X86.Outcome.unsupported{} : X8.X86.Outcome}) ->
  {X8.X86.batch.loop(f, s0) != X8.X86.Outcome.unsupported{} : X8.X86.Outcome}:
  match sp:
    case Inl{e}:
      %Equal.sym(X8.X86.Outcome, X8.X86.batch.loop(f, s0), X8.X86.Outcome.not_done{}, e) :
        {_ != X8.X86.Outcome.unsupported{} : X8.X86.Outcome}
      batch.not_unsup(X8.X86.Outcome.not_done{}, {==})
    case Inr{(+r, (_, e))}:
      %Equal.sym(X8.X86.Outcome, X8.X86.batch.loop(f, s0), X8.X86.batch.loop(r, s1), e) :
        {_ != X8.X86.Outcome.unsupported{} : X8.X86.Outcome}
      h(r)

def steps.batch.not_unsup(+k: Nat, +f: Nat, +s0: XE.State, +s1: XE.State, p: Steps(k, s0, s1),
  h: @+r: Nat -> {X8.X86.batch.loop(r, s1) != X8.X86.Outcome.unsupported{} : X8.X86.Outcome}) ->
  {X8.X86.batch.loop(f, s0) != X8.X86.Outcome.unsupported{} : X8.X86.Outcome}:
  steps.batch.not_unsup.of(k, f, s0, s1, steps.batch.split(k, f, s0, s1, p), h)

# Terminal single-step lemmas for session and batch
def session.step.done(f: Nat, +s: XE.State, +out: X8.X86.SessionOutcome,
  h: @g: (XE.State -> X8.X86.SessionOutcome) -> {X8.X86.session.step(XE.Exec.step(s), g) == out : X8.X86.SessionOutcome}) ->
  Either<&2, &2, {X8.X86.session.loop(f, s) == X8.X86.SessionOutcome.not_done{} : X8.X86.SessionOutcome}, {X8.X86.session.loop(f, s) == out : X8.X86.SessionOutcome}>:
  match f:
    case 0n:
      Inl{{==}}
    case 1n+p:
      Inr{h(s2 => X8.X86.session.loop(p, s2))}

def session.step.ge(f: Nat, +s: XE.State, +out: X8.X86.SessionOutcome, h1: {Nat.is_le(1n, f) == True{} : Bool},
  h: @g: (XE.State -> X8.X86.SessionOutcome) -> {X8.X86.session.step(XE.Exec.step(s), g) == out : X8.X86.SessionOutcome}) ->
  {X8.X86.session.loop(f, s) == out : X8.X86.SessionOutcome}:
  match f:
    case 0n:
      K.ff({X8.X86.SessionOutcome.not_done{} == out : X8.X86.SessionOutcome}, h1)
    case 1n+p:
      h(s2 => X8.X86.session.loop(p, s2))

def batch.step.done(f: Nat, +s: XE.State, +out: X8.X86.Outcome,
  h: @g: (XE.State -> X8.X86.Outcome) -> {X8.X86.batch.step(XE.Exec.step(s), g) == out : X8.X86.Outcome}) ->
  Either<&2, &2, {X8.X86.batch.loop(f, s) == X8.X86.Outcome.not_done{} : X8.X86.Outcome}, {X8.X86.batch.loop(f, s) == out : X8.X86.Outcome}>:
  match f:
    case 0n:
      Inl{{==}}
    case 1n+p:
      Inr{h(s2 => X8.X86.batch.loop(p, s2))}

def batch.step.ge(f: Nat, +s: XE.State, +out: X8.X86.Outcome, h1: {Nat.is_le(1n, f) == True{} : Bool},
  h: @g: (XE.State -> X8.X86.Outcome) -> {X8.X86.batch.step(XE.Exec.step(s), g) == out : X8.X86.Outcome}) ->
  {X8.X86.batch.loop(f, s) == out : X8.X86.Outcome}:
  match f:
    case 0n:
      K.ff({X8.X86.Outcome.not_done{} == out : X8.X86.Outcome}, h1)
    case 1n+p:
      h(s2 => X8.X86.batch.loop(p, s2))
