import Base
import ../Book/impl.bend as Bk
import ../Eval/impl.bend as El
import ../Program/impl.bend as Pg
import ../Supercompiler/impl.bend as Opt
import ../Supercompiler/book_proof.bend as BP
import ../Supercompiler/book_complete.bend as BC
import ./impl.bend as Sn

# Whole-Book Supercompiler Session Equivalence Proof
# ==================================================
#
# Proves that optimizing EVERY def in ANY book ds (typed or untyped, stuck or
# looping) with Opt.book_safe(fuel, ds) preserves multi-turn Session.gives
# traces (README 1.3 session form) in BOTH directions:
#   1. `SBC.turn_sound` / `SBC.session_sound`: any Halt or Yield trace of the
#      supercompiled book is an exact trace of the original book ds.
#   2. `SBC.turn_complete` / `SBC.session_complete`: any Halt or Yield trace
#      of ds is produced by the supercompiled book with fewer or equal steps
#      on every single turn.

def SBC.is_none_step(m: Maybe<&2, Sn.Session.Step>) -> Type:
  match m:
    case None{}: Unit
    case Some{_}: Empty

def SBC.is_none_trace(m: Maybe<&2, Sn.Session.Trace>) -> Type:
  match m:
    case None{}: Unit
    case Some{_}: Empty

def SBC.step_of_val(
  +ds: List<&2, Bk.Def>, +v: Bk.Term, +st: Sn.Session.Step,
  ok: Bool, hok: {El.Eval.vals(ds, v, False{}) == ok : Bool},
  h: {Sn.Session.step_of.if(ok, v) == Some{st} : Maybe<&2, Sn.Session.Step>}
) -> Sigma<{El.Eval.vals(ds, v, False{}) == True{} : Bool}, _ => {Sn.Session.unstep(v) == Some{st} : Maybe<&2, Sn.Session.Step>}>:
  match ok:
    case True{}:
      Tuple{hok, h}
    case False{}:
      Empty.absurd(
        Sigma<{El.Eval.vals(ds, v, False{}) == True{} : Bool}, _ => {Sn.Session.unstep(v) == Some{st} : Maybe<&2, Sn.Session.Step>}>,
        (%h : SBC.is_none_step(_); Unit{}))

def SBC.mk_step_of(
  +ds: List<&2, Bk.Def>, -r: Maybe<Bk.Term>, +v: Bk.Term, +st: Sn.Session.Step,
  hr: {r == Some{v} : Maybe<Bk.Term>},
  hv: {El.Eval.vals(ds, v, False{}) == True{} : Bool},
  hu: {Sn.Session.unstep(v) == Some{st} : Maybe<&2, Sn.Session.Step>}
) -> {Sn.Session.step_of(ds, r) == Some{st} : Maybe<&2, Sn.Session.Step>}:
  %Equal.sym(Maybe<Bk.Term>, r, Some{v}, hr) : {Sn.Session.step_of(ds, _) == Some{st} : Maybe<&2, Sn.Session.Step>}
  %Equal.sym(Bool, El.Eval.vals(ds, v, False{}), True{}, hv) : {Sn.Session.step_of.if(_, v) == Some{st} : Maybe<&2, Sn.Session.Step>}
  hu

def SBC.step_of_sound.pack(
  +ds: List<&2, Bk.Def>, +fuel: U32, +t: Bk.Term, +v: Bk.Term, +st: Sn.Session.Step,
  pr: Sigma<{El.Eval.vals(Opt.Opt.book_safe(fuel, ds), v, False{}) == True{} : Bool},
            _ => {Sn.Session.unstep(v) == Some{st} : Maybe<&2, Sn.Session.Step>}>,
  sub: Sigma<Nat, n => {El.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>}>
) -> Sigma<Nat, n => {Sn.Session.step_of(ds, El.Eval.steps(n, ds, t)) == Some{st} : Maybe<&2, Sn.Session.Step>}>:
  match pr sub:
    case Tuple{hv_opt, hu} Tuple{+n, hn}:
      +hv_ds = Equal.trans(Bool, El.Eval.vals(ds, v, False{}), El.Eval.vals(Opt.Opt.book_safe(fuel, ds), v, False{}), True{},
        Equal.sym(Bool, El.Eval.vals(Opt.Opt.book_safe(fuel, ds), v, False{}), El.Eval.vals(ds, v, False{}), BP.BP.vals_opt_eq(fuel, ds, v, False{})),
        hv_opt)
      Tuple{n, SBC.mk_step_of(ds, El.Eval.steps(n, ds, t), v, st, hn, hv_ds, hu)}

def SBC.step_of_sound.of(
  +ds: List<&2, Bk.Def>, +fuel: U32, +k: Nat, +t: Bk.Term, +st: Sn.Session.Step,
  r: Maybe<Bk.Term>, hr: {El.Eval.steps(k, Opt.Opt.book_safe(fuel, ds), t) == r : Maybe<Bk.Term>},
  hs: {Sn.Session.step_of(Opt.Opt.book_safe(fuel, ds), r) == Some{st} : Maybe<&2, Sn.Session.Step>}
) -> Sigma<Nat, n => {Sn.Session.step_of(ds, El.Eval.steps(n, ds, t)) == Some{st} : Maybe<&2, Sn.Session.Step>}>:
  match r:
    case None{}:
      Empty.absurd(Sigma<Nat, n => {Sn.Session.step_of(ds, El.Eval.steps(n, ds, t)) == Some{st} : Maybe<&2, Sn.Session.Step>}>,
        (%hs : SBC.is_none_step(_); Unit{}))
    case Some{+v}:
      SBC.step_of_sound.pack(ds, fuel, t, v, st,
        SBC.step_of_val(Opt.Opt.book_safe(fuel, ds), v, st, El.Eval.vals(Opt.Opt.book_safe(fuel, ds), v, False{}), {==}, hs),
        BP.BP.book_safe_sound(k, ds, fuel, t, v)(hr))

def SBC.step_of_sound(
  +ds: List<&2, Bk.Def>, +fuel: U32, +k: Nat, +t: Bk.Term, +st: Sn.Session.Step,
  hs: {Sn.Session.step_of(Opt.Opt.book_safe(fuel, ds), El.Eval.steps(k, Opt.Opt.book_safe(fuel, ds), t)) == Some{st} : Maybe<&2, Sn.Session.Step>}
) -> Sigma<Nat, n => {Sn.Session.step_of(ds, El.Eval.steps(n, ds, t)) == Some{st} : Maybe<&2, Sn.Session.Step>}>:
  SBC.step_of_sound.of(ds, fuel, k, t, st, El.Eval.steps(k, Opt.Opt.book_safe(fuel, ds), t), {==}, hs)

def SBC.step_of_complete.pack(
  +ds: List<&2, Bk.Def>, +fuel: U32, +n: Nat, +t: Bk.Term, +v: Bk.Term, +st: Sn.Session.Step,
  hv_ds: {El.Eval.vals(ds, v, False{}) == True{} : Bool},
  hu: {Sn.Session.unstep(v) == Some{st} : Maybe<&2, Sn.Session.Step>},
  sub: Sigma<Nat, k => Sigma<{Nat.is_le(k, n) == True{} : Bool}, _ => {El.Eval.steps(k, Opt.Opt.book_safe(fuel, ds), t) == Some{v} : Maybe<Bk.Term>}>>
) -> Sigma<Nat, k => Sigma<{Nat.is_le(k, n) == True{} : Bool}, _ => {Sn.Session.step_of(Opt.Opt.book_safe(fuel, ds), El.Eval.steps(k, Opt.Opt.book_safe(fuel, ds), t)) == Some{st} : Maybe<&2, Sn.Session.Step>}>>:
  match sub:
    case Tuple{+k, Tuple{hle, hk}}:
      +hv_opt = Equal.trans(Bool, El.Eval.vals(Opt.Opt.book_safe(fuel, ds), v, False{}), El.Eval.vals(ds, v, False{}), True{},
        BP.BP.vals_opt_eq(fuel, ds, v, False{}), hv_ds)
      Tuple{k, Tuple{hle, SBC.mk_step_of(Opt.Opt.book_safe(fuel, ds), El.Eval.steps(k, Opt.Opt.book_safe(fuel, ds), t), v, st, hk, hv_opt, hu)}}

def SBC.step_of_complete.val(
  +ds: List<&2, Bk.Def>, +fuel: U32, +n: Nat, +t: Bk.Term, +v: Bk.Term, +st: Sn.Session.Step,
  hr: {El.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>},
  pr: Sigma<{El.Eval.vals(ds, v, False{}) == True{} : Bool}, _ => {Sn.Session.unstep(v) == Some{st} : Maybe<&2, Sn.Session.Step>}>
) -> Sigma<Nat, k => Sigma<{Nat.is_le(k, n) == True{} : Bool}, _ => {Sn.Session.step_of(Opt.Opt.book_safe(fuel, ds), El.Eval.steps(k, Opt.Opt.book_safe(fuel, ds), t)) == Some{st} : Maybe<&2, Sn.Session.Step>}>>:
  match pr:
    case Tuple{hv_ds, hu}:
      BP.BP.dup_eq(Bool, El.Eval.vals(ds, v, False{}), True{}, hv_ds,
        Sigma<Nat, k => Sigma<{Nat.is_le(k, n) == True{} : Bool}, _ => {Sn.Session.step_of(Opt.Opt.book_safe(fuel, ds), El.Eval.steps(k, Opt.Opt.book_safe(fuel, ds), t)) == Some{st} : Maybe<&2, Sn.Session.Step>}>>)(
        hv1 => hv2 =>
          SBC.step_of_complete.pack(ds, fuel, n, t, v, st, hv1, hu, BC.BC.book_safe_complete(ds, fuel, n, t, v)(hv2, hr)))

def SBC.step_of_complete.of(
  +ds: List<&2, Bk.Def>, +fuel: U32, +n: Nat, +t: Bk.Term, +st: Sn.Session.Step,
  r: Maybe<Bk.Term>, hr: {El.Eval.steps(n, ds, t) == r : Maybe<Bk.Term>},
  hs: {Sn.Session.step_of(ds, r) == Some{st} : Maybe<&2, Sn.Session.Step>}
) -> Sigma<Nat, k => Sigma<{Nat.is_le(k, n) == True{} : Bool}, _ => {Sn.Session.step_of(Opt.Opt.book_safe(fuel, ds), El.Eval.steps(k, Opt.Opt.book_safe(fuel, ds), t)) == Some{st} : Maybe<&2, Sn.Session.Step>}>>:
  match r:
    case None{}:
      Empty.absurd(
        Sigma<Nat, k => Sigma<{Nat.is_le(k, n) == True{} : Bool}, _ => {Sn.Session.step_of(Opt.Opt.book_safe(fuel, ds), El.Eval.steps(k, Opt.Opt.book_safe(fuel, ds), t)) == Some{st} : Maybe<&2, Sn.Session.Step>}>>,
        (%hs : SBC.is_none_step(_); Unit{}))
    case Some{+v}:
      SBC.step_of_complete.val(ds, fuel, n, t, v, st, hr,
        SBC.step_of_val(ds, v, st, El.Eval.vals(ds, v, False{}), {==}, hs))

def SBC.step_of_complete(
  +ds: List<&2, Bk.Def>, +fuel: U32, +n: Nat, +t: Bk.Term, +st: Sn.Session.Step,
  hs: {Sn.Session.step_of(ds, El.Eval.steps(n, ds, t)) == Some{st} : Maybe<&2, Sn.Session.Step>}
) -> Sigma<Nat, k => Sigma<{Nat.is_le(k, n) == True{} : Bool}, _ => {Sn.Session.step_of(Opt.Opt.book_safe(fuel, ds), El.Eval.steps(k, Opt.Opt.book_safe(fuel, ds), t)) == Some{st} : Maybe<&2, Sn.Session.Step>}>>:
  SBC.step_of_complete.of(ds, fuel, n, t, st, El.Eval.steps(n, ds, t), {==}, hs)

# Multi-turn trace preservation (soundness & completeness)
# --------------------------------------------------------

def SBC.cons_some(
  +req: List<&2, Word(8n)>, +tr: Sn.Session.Trace, m: Maybe<&2, Sn.Session.Trace>,
  h: {Sn.Session.trace.cons(req, m) == Some{tr} : Maybe<&2, Sn.Session.Trace>}
) -> Sigma<Sn.Session.Trace, tr2 => Sigma<{m == Some{tr2} : Maybe<&2, Sn.Session.Trace>}, _ => {Sn.Session.trace.cons(req, Some{tr2}) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>>:
  match m:
    case None{}:
      Empty.absurd(
        Sigma<Sn.Session.Trace, tr2 => Sigma<{None{} == Some{tr2} : Maybe<&2, Sn.Session.Trace>}, _ => {Sn.Session.trace.cons(req, Some{tr2}) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>>,
        (%h : SBC.is_none_trace(_); Unit{}))
    case Some{tr2}:
      Tuple{tr2, Tuple{{==}, h}}

def SBC.turn_sound.step_join(
  +ds: List<&2, Bk.Def>, +r: List<&2, Word(8n)>, +rs2: List<&2, List<&2, Word(8n)>>,
  +req: List<&2, Word(8n)>, +k: Bk.Term, +st2: Sn.Session.Step, +tr: Sn.Session.Trace, +tr2: Sn.Session.Trace,
  hcons: {Sn.Session.trace.cons(req, Some{tr2}) == Some{tr} : Maybe<&2, Sn.Session.Trace>},
  s_step: Sigma<Nat, n => {Sn.Session.step_of(ds, El.Eval.steps(n, ds, Sn.Session.resume(k, r))) == Some{st2} : Maybe<&2, Sn.Session.Step>}>,
  s_rest: Sigma<List<&2, Nat>, ns2 => {Sn.Session.gives.turn(ds, rs2, Some{st2}, ns2) == Some{tr2} : Maybe<&2, Sn.Session.Trace>}>
) -> Sigma<List<&2, Nat>, ns => {Sn.Session.gives.turn(ds, Con{r, rs2}, Some{Sn.Session.Step.do{req, k}}, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>:
  match s_step s_rest:
    case Tuple{+n, hn} Tuple{+ns2, hns2}:
      Tuple{Con{n, ns2},
        (%Equal.sym(Maybe<&2, Sn.Session.Step>, Sn.Session.step_of(ds, El.Eval.steps(n, ds, Sn.Session.resume(k, r))), Some{st2}, hn) :
          {Sn.Session.trace.cons(req, Sn.Session.gives.turn(ds, rs2, _, ns2)) == Some{tr} : Maybe<&2, Sn.Session.Trace>};
          %Equal.sym(Maybe<&2, Sn.Session.Trace>, Sn.Session.gives.turn(ds, rs2, Some{st2}, ns2), Some{tr2}, hns2) :
            {Sn.Session.trace.cons(req, _) == Some{tr} : Maybe<&2, Sn.Session.Trace>};
          hcons)}

def SBC.turn_none_eq(
  +ds: List<&2, Bk.Def>, rs: List<&2, List<&2, Word(8n)>>, +ns: List<&2, Nat>,
  +req: List<&2, Word(8n)>, +tr: Sn.Session.Trace,
  h: {Sn.Session.trace.cons(req, Sn.Session.gives.turn(ds, rs, None{}, ns)) == Some{tr} : Maybe<&2, Sn.Session.Trace>}
) -> {None{} == Some{tr} : Maybe<&2, Sn.Session.Trace>}:
  match rs:
    case Nil{}: h
    case Con{_, _}: h

def SBC.turn_sound.unpack(
  +ds: List<&2, Bk.Def>, +fuel: U32, +r: List<&2, Word(8n)>, +rs2: List<&2, List<&2, Word(8n)>>,
  +req: List<&2, Word(8n)>, +k: Bk.Term, +n0: Nat, +ns2: List<&2, Nat>, +st2: Sn.Session.Step, +tr: Sn.Session.Trace,
  hm_st: {Sn.Session.step_of(Opt.Opt.book_safe(fuel, ds), El.Eval.steps(n0, Opt.Opt.book_safe(fuel, ds), Sn.Session.resume(k, r))) == Some{st2} : Maybe<&2, Sn.Session.Step>},
  cs: Sigma<Sn.Session.Trace, tr2 => Sigma<{Sn.Session.gives.turn(Opt.Opt.book_safe(fuel, ds), rs2, Some{st2}, ns2) == Some{tr2} : Maybe<&2, Sn.Session.Trace>}, _ => {Sn.Session.trace.cons(req, Some{tr2}) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>>,
  ih_st2: @+tr2: Sn.Session.Trace ->
    {Sn.Session.gives.turn(Opt.Opt.book_safe(fuel, ds), rs2, Some{st2}, ns2) == Some{tr2} : Maybe<&2, Sn.Session.Trace>} ->
    Sigma<List<&2, Nat>, ns_out => {Sn.Session.gives.turn(ds, rs2, Some{st2}, ns_out) == Some{tr2} : Maybe<&2, Sn.Session.Trace>}>
) -> Sigma<List<&2, Nat>, ns => {Sn.Session.gives.turn(ds, Con{r, rs2}, Some{Sn.Session.Step.do{req, k}}, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>:
  match cs:
    case Tuple{+tr2, Tuple{htr2, hcons}}:
      SBC.turn_sound.step_join(ds, r, rs2, req, k, st2, tr, tr2, hcons,
        SBC.step_of_sound(ds, fuel, n0, Sn.Session.resume(k, r), st2, hm_st),
        ih_st2(tr2, htr2))

def SBC.turn_sound.of_next(
  +ds: List<&2, Bk.Def>, +fuel: U32, +r: List<&2, Word(8n)>, +rs2: List<&2, List<&2, Word(8n)>>,
  +req: List<&2, Word(8n)>, +k: Bk.Term, +n0: Nat, +ns2: List<&2, Nat>, +tr: Sn.Session.Trace,
  m_st: Maybe<&2, Sn.Session.Step>,
  hm_st: {Sn.Session.step_of(Opt.Opt.book_safe(fuel, ds), El.Eval.steps(n0, Opt.Opt.book_safe(fuel, ds), Sn.Session.resume(k, r))) == m_st : Maybe<&2, Sn.Session.Step>},
  ih: @+st2: Sn.Session.Step -> @+tr2: Sn.Session.Trace ->
    {Sn.Session.gives.turn(Opt.Opt.book_safe(fuel, ds), rs2, Some{st2}, ns2) == Some{tr2} : Maybe<&2, Sn.Session.Trace>} ->
    Sigma<List<&2, Nat>, ns_out => {Sn.Session.gives.turn(ds, rs2, Some{st2}, ns_out) == Some{tr2} : Maybe<&2, Sn.Session.Trace>}>,
  h: {Sn.Session.trace.cons(req, Sn.Session.gives.turn(Opt.Opt.book_safe(fuel, ds), rs2, m_st, ns2)) == Some{tr} : Maybe<&2, Sn.Session.Trace>}
) -> Sigma<List<&2, Nat>, ns => {Sn.Session.gives.turn(ds, Con{r, rs2}, Some{Sn.Session.Step.do{req, k}}, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>:
  match m_st:
    case None{}:
      Empty.absurd(
        Sigma<List<&2, Nat>, ns => {Sn.Session.gives.turn(ds, Con{r, rs2}, Some{Sn.Session.Step.do{req, k}}, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>,
        (%SBC.turn_none_eq(Opt.Opt.book_safe(fuel, ds), rs2, ns2, req, tr, h) : SBC.is_none_trace(_); Unit{}))
    case Some{+st2}:
      SBC.turn_sound.unpack(ds, fuel, r, rs2, req, k, n0, ns2, st2, tr, hm_st,
        SBC.cons_some(req, tr, Sn.Session.gives.turn(Opt.Opt.book_safe(fuel, ds), rs2, Some{st2}, ns2), h),
        ih(st2))

def SBC.turn_sound(
  +ds: List<&2, Bk.Def>, +fuel: U32,
  rs: List<&2, List<&2, Word(8n)>>, st: Sn.Session.Step, ns_in: List<&2, Nat>, +tr: Sn.Session.Trace
) ->
  {Sn.Session.gives.turn(Opt.Opt.book_safe(fuel, ds), rs, Some{st}, ns_in) == Some{tr} : Maybe<&2, Sn.Session.Trace>} ->
  Sigma<List<&2, Nat>, ns => {Sn.Session.gives.turn(ds, rs, Some{st}, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>:
  match rs st ns_in:
    case Nil{} Sn.Session.Step.halt{_} _:
      h => Tuple{[], h}
    case Con{_, _} Sn.Session.Step.halt{_} _:
      h => Tuple{[], h}
    case Nil{} Sn.Session.Step.do{_, _} _:
      h => Tuple{[], h}
    case Con{r, rs2} Sn.Session.Step.do{req, k} Nil{}:
      h => Empty.absurd(
        Sigma<List<&2, Nat>, ns => {Sn.Session.gives.turn(ds, Con{r, rs2}, Some{Sn.Session.Step.do{req, k}}, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>,
        (%h : SBC.is_none_trace(_); Unit{}))
    case Con{+r, +rs2} Sn.Session.Step.do{+req, +k} Con{+n0, +ns2}:
      h => SBC.turn_sound.of_next(ds, fuel, r, rs2, req, k, n0, ns2, tr,
        Sn.Session.step_of(Opt.Opt.book_safe(fuel, ds), El.Eval.steps(n0, Opt.Opt.book_safe(fuel, ds), Sn.Session.resume(k, r))),
        {==},
        +st2 => +tr2 => h2 => SBC.turn_sound(ds, fuel, rs2, st2, ns2, tr2)(h2),
        h)

def SBC.session_sound.join(
  +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>,
  +st0: Sn.Session.Step, +tr: Sn.Session.Trace,
  s0: Sigma<Nat, n0 => {Sn.Session.step_of(ds, El.Eval.steps(n0, ds, Pg.Program.start(i))) == Some{st0} : Maybe<&2, Sn.Session.Step>}>,
  s1: Sigma<List<&2, Nat>, ns2 => {Sn.Session.gives.turn(ds, rs, Some{st0}, ns2) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>
) -> Sigma<List<&2, Nat>, ns => {Sn.Session.gives.of(Some{ds}, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>:
  match s0 s1:
    case Tuple{+n0, hn0} Tuple{+ns2, hns2}:
      Tuple{Con{n0, ns2},
        (%Equal.sym(Maybe<&2, Sn.Session.Step>, Sn.Session.step_of(ds, El.Eval.steps(n0, ds, Pg.Program.start(i))), Some{st0}, hn0) :
          {Sn.Session.gives.turn(ds, rs, _, ns2) == Some{tr} : Maybe<&2, Sn.Session.Trace>};
          hns2)}

def SBC.turn_none_direct(
  +ds: List<&2, Bk.Def>, rs: List<&2, List<&2, Word(8n)>>, +ns: List<&2, Nat>, +tr: Sn.Session.Trace,
  h: {Sn.Session.gives.turn(ds, rs, None{}, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}
) -> {None{} == Some{tr} : Maybe<&2, Sn.Session.Trace>}:
  match rs:
    case Nil{}: h
    case Con{_, _}: h

def SBC.session_sound.of0(
  +ds: List<&2, Bk.Def>, +fuel: U32, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>,
  +k0: Nat, +ks2: List<&2, Nat>, +tr: Sn.Session.Trace,
  m0: Maybe<&2, Sn.Session.Step>,
  hm0: {Sn.Session.step_of(Opt.Opt.book_safe(fuel, ds), El.Eval.steps(k0, Opt.Opt.book_safe(fuel, ds), Pg.Program.start(i))) == m0 : Maybe<&2, Sn.Session.Step>},
  h: {Sn.Session.gives.turn(Opt.Opt.book_safe(fuel, ds), rs, m0, ks2) == Some{tr} : Maybe<&2, Sn.Session.Trace>}
) -> Sigma<List<&2, Nat>, ns => {Sn.Session.gives.of(Some{ds}, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>:
  match m0:
    case None{}:
      Empty.absurd(
        Sigma<List<&2, Nat>, ns => {Sn.Session.gives.of(Some{ds}, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>,
        (%SBC.turn_none_direct(Opt.Opt.book_safe(fuel, ds), rs, ks2, tr, h) : SBC.is_none_trace(_); Unit{}))
    case Some{+st0}:
      SBC.session_sound.join(ds, i, rs, st0, tr,
        SBC.step_of_sound(ds, fuel, k0, Pg.Program.start(i), st0, hm0),
        SBC.turn_sound(ds, fuel, rs, st0, ks2, tr)(h))

# MAIN THEOREM 1 (Session Soundness): Every Halt/Yield trace of Opt.book_safe(fuel, ds)
# is an exact Halt/Yield trace of the original book ds!
def SBC.session_book_safe_sound(
  +ds: List<&2, Bk.Def>, +fuel: U32, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>,
  ks: List<&2, Nat>, +tr: Sn.Session.Trace
) ->
  {Sn.Session.gives.of(Some{Opt.Opt.book_safe(fuel, ds)}, ks, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>} ->
  Sigma<List<&2, Nat>, ns => {Sn.Session.gives.of(Some{ds}, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>:
  match ks:
    case Nil{}:
      h => Empty.absurd(
        Sigma<List<&2, Nat>, ns => {Sn.Session.gives.of(Some{ds}, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>,
        (%h : SBC.is_none_trace(_); Unit{}))
    case Con{+k0, +ks2}:
      h => SBC.session_sound.of0(ds, fuel, i, rs, k0, ks2, tr,
        Sn.Session.step_of(Opt.Opt.book_safe(fuel, ds), El.Eval.steps(k0, Opt.Opt.book_safe(fuel, ds), Pg.Program.start(i))),
        {==}, h)

# Symmetric Session Completeness (every trace of ds is produced by Opt.book_safe(fuel, ds)!)
def SBC.turn_complete.step_join(
  +ds: List<&2, Bk.Def>, +fuel: U32, +r: List<&2, Word(8n)>, +rs2: List<&2, List<&2, Word(8n)>>,
  +req: List<&2, Word(8n)>, +k: Bk.Term, +n0: Nat, +st2: Sn.Session.Step, +tr: Sn.Session.Trace, +tr2: Sn.Session.Trace,
  hcons: {Sn.Session.trace.cons(req, Some{tr2}) == Some{tr} : Maybe<&2, Sn.Session.Trace>},
  s_step: Sigma<Nat, k0 => Sigma<{Nat.is_le(k0, n0) == True{} : Bool}, _ => {Sn.Session.step_of(Opt.Opt.book_safe(fuel, ds), El.Eval.steps(k0, Opt.Opt.book_safe(fuel, ds), Sn.Session.resume(k, r))) == Some{st2} : Maybe<&2, Sn.Session.Step>}>>,
  s_rest: Sigma<List<&2, Nat>, ks2 => {Sn.Session.gives.turn(Opt.Opt.book_safe(fuel, ds), rs2, Some{st2}, ks2) == Some{tr2} : Maybe<&2, Sn.Session.Trace>}>
) -> Sigma<List<&2, Nat>, ks => {Sn.Session.gives.turn(Opt.Opt.book_safe(fuel, ds), Con{r, rs2}, Some{Sn.Session.Step.do{req, k}}, ks) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>:
  match s_step s_rest:
    case Tuple{+k0, Tuple{_, hk0}} Tuple{+ks2, hks2}:
      Tuple{Con{k0, ks2},
        (%Equal.sym(Maybe<&2, Sn.Session.Step>, Sn.Session.step_of(Opt.Opt.book_safe(fuel, ds), El.Eval.steps(k0, Opt.Opt.book_safe(fuel, ds), Sn.Session.resume(k, r))), Some{st2}, hk0) :
          {Sn.Session.trace.cons(req, Sn.Session.gives.turn(Opt.Opt.book_safe(fuel, ds), rs2, _, ks2)) == Some{tr} : Maybe<&2, Sn.Session.Trace>};
          %Equal.sym(Maybe<&2, Sn.Session.Trace>, Sn.Session.gives.turn(Opt.Opt.book_safe(fuel, ds), rs2, Some{st2}, ks2), Some{tr2}, hks2) :
            {Sn.Session.trace.cons(req, _) == Some{tr} : Maybe<&2, Sn.Session.Trace>};
          hcons)}

def SBC.turn_complete.unpack(
  +ds: List<&2, Bk.Def>, +fuel: U32, +r: List<&2, Word(8n)>, +rs2: List<&2, List<&2, Word(8n)>>,
  +req: List<&2, Word(8n)>, +k: Bk.Term, +n0: Nat, +ns2: List<&2, Nat>, +st2: Sn.Session.Step, +tr: Sn.Session.Trace,
  hm_st: {Sn.Session.step_of(ds, El.Eval.steps(n0, ds, Sn.Session.resume(k, r))) == Some{st2} : Maybe<&2, Sn.Session.Step>},
  cs: Sigma<Sn.Session.Trace, tr2 => Sigma<{Sn.Session.gives.turn(ds, rs2, Some{st2}, ns2) == Some{tr2} : Maybe<&2, Sn.Session.Trace>}, _ => {Sn.Session.trace.cons(req, Some{tr2}) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>>,
  ih_st2: @+tr2: Sn.Session.Trace ->
    {Sn.Session.gives.turn(ds, rs2, Some{st2}, ns2) == Some{tr2} : Maybe<&2, Sn.Session.Trace>} ->
    Sigma<List<&2, Nat>, ks_out => {Sn.Session.gives.turn(Opt.Opt.book_safe(fuel, ds), rs2, Some{st2}, ks_out) == Some{tr2} : Maybe<&2, Sn.Session.Trace>}>
) -> Sigma<List<&2, Nat>, ks => {Sn.Session.gives.turn(Opt.Opt.book_safe(fuel, ds), Con{r, rs2}, Some{Sn.Session.Step.do{req, k}}, ks) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>:
  match cs:
    case Tuple{+tr2, Tuple{htr2, hcons}}:
      SBC.turn_complete.step_join(ds, fuel, r, rs2, req, k, n0, st2, tr, tr2, hcons,
        SBC.step_of_complete(ds, fuel, n0, Sn.Session.resume(k, r), st2, hm_st),
        ih_st2(tr2, htr2))

def SBC.turn_complete.of_next(
  +ds: List<&2, Bk.Def>, +fuel: U32, +r: List<&2, Word(8n)>, +rs2: List<&2, List<&2, Word(8n)>>,
  +req: List<&2, Word(8n)>, +k: Bk.Term, +n0: Nat, +ns2: List<&2, Nat>, +tr: Sn.Session.Trace,
  m_st: Maybe<&2, Sn.Session.Step>,
  hm_st: {Sn.Session.step_of(ds, El.Eval.steps(n0, ds, Sn.Session.resume(k, r))) == m_st : Maybe<&2, Sn.Session.Step>},
  ih: @+st2: Sn.Session.Step -> @+tr2: Sn.Session.Trace ->
    {Sn.Session.gives.turn(ds, rs2, Some{st2}, ns2) == Some{tr2} : Maybe<&2, Sn.Session.Trace>} ->
    Sigma<List<&2, Nat>, ks_out => {Sn.Session.gives.turn(Opt.Opt.book_safe(fuel, ds), rs2, Some{st2}, ks_out) == Some{tr2} : Maybe<&2, Sn.Session.Trace>}>,
  h: {Sn.Session.trace.cons(req, Sn.Session.gives.turn(ds, rs2, m_st, ns2)) == Some{tr} : Maybe<&2, Sn.Session.Trace>}
) -> Sigma<List<&2, Nat>, ks => {Sn.Session.gives.turn(Opt.Opt.book_safe(fuel, ds), Con{r, rs2}, Some{Sn.Session.Step.do{req, k}}, ks) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>:
  match m_st:
    case None{}:
      Empty.absurd(
        Sigma<List<&2, Nat>, ks => {Sn.Session.gives.turn(Opt.Opt.book_safe(fuel, ds), Con{r, rs2}, Some{Sn.Session.Step.do{req, k}}, ks) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>,
        (%SBC.turn_none_eq(ds, rs2, ns2, req, tr, h) : SBC.is_none_trace(_); Unit{}))
    case Some{+st2}:
      SBC.turn_complete.unpack(ds, fuel, r, rs2, req, k, n0, ns2, st2, tr, hm_st,
        SBC.cons_some(req, tr, Sn.Session.gives.turn(ds, rs2, Some{st2}, ns2), h),
        ih(st2))

def SBC.turn_complete(
  +ds: List<&2, Bk.Def>, +fuel: U32,
  rs: List<&2, List<&2, Word(8n)>>, st: Sn.Session.Step, ns_in: List<&2, Nat>, +tr: Sn.Session.Trace
) ->
  {Sn.Session.gives.turn(ds, rs, Some{st}, ns_in) == Some{tr} : Maybe<&2, Sn.Session.Trace>} ->
  Sigma<List<&2, Nat>, ks => {Sn.Session.gives.turn(Opt.Opt.book_safe(fuel, ds), rs, Some{st}, ks) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>:
  match rs st ns_in:
    case Nil{} Sn.Session.Step.halt{_} _:
      h => Tuple{[], h}
    case Con{_, _} Sn.Session.Step.halt{_} _:
      h => Tuple{[], h}
    case Nil{} Sn.Session.Step.do{_, _} _:
      h => Tuple{[], h}
    case Con{r, rs2} Sn.Session.Step.do{req, k} Nil{}:
      h => Empty.absurd(
        Sigma<List<&2, Nat>, ks => {Sn.Session.gives.turn(Opt.Opt.book_safe(fuel, ds), Con{r, rs2}, Some{Sn.Session.Step.do{req, k}}, ks) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>,
        (%h : SBC.is_none_trace(_); Unit{}))
    case Con{+r, +rs2} Sn.Session.Step.do{+req, +k} Con{+n0, +ns2}:
      h => SBC.turn_complete.of_next(ds, fuel, r, rs2, req, k, n0, ns2, tr,
        Sn.Session.step_of(ds, El.Eval.steps(n0, ds, Sn.Session.resume(k, r))),
        {==},
        +st2 => +tr2 => h2 => SBC.turn_complete(ds, fuel, rs2, st2, ns2, tr2)(h2),
        h)

def SBC.session_complete.join(
  +ds: List<&2, Bk.Def>, +fuel: U32, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>,
  +n0: Nat, +st0: Sn.Session.Step, +tr: Sn.Session.Trace,
  s0: Sigma<Nat, k0 => Sigma<{Nat.is_le(k0, n0) == True{} : Bool}, _ => {Sn.Session.step_of(Opt.Opt.book_safe(fuel, ds), El.Eval.steps(k0, Opt.Opt.book_safe(fuel, ds), Pg.Program.start(i))) == Some{st0} : Maybe<&2, Sn.Session.Step>}>>,
  s1: Sigma<List<&2, Nat>, ks2 => {Sn.Session.gives.turn(Opt.Opt.book_safe(fuel, ds), rs, Some{st0}, ks2) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>
) -> Sigma<List<&2, Nat>, ks => {Sn.Session.gives.of(Some{Opt.Opt.book_safe(fuel, ds)}, ks, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>:
  match s0 s1:
    case Tuple{+k0, Tuple{_, hk0}} Tuple{+ks2, hks2}:
      Tuple{Con{k0, ks2},
        (%Equal.sym(Maybe<&2, Sn.Session.Step>, Sn.Session.step_of(Opt.Opt.book_safe(fuel, ds), El.Eval.steps(k0, Opt.Opt.book_safe(fuel, ds), Pg.Program.start(i))), Some{st0}, hk0) :
          {Sn.Session.gives.turn(Opt.Opt.book_safe(fuel, ds), rs, _, ks2) == Some{tr} : Maybe<&2, Sn.Session.Trace>};
          hks2)}

def SBC.session_complete.of0(
  +ds: List<&2, Bk.Def>, +fuel: U32, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>,
  +n0: Nat, +ns2: List<&2, Nat>, +tr: Sn.Session.Trace,
  m0: Maybe<&2, Sn.Session.Step>,
  hm0: {Sn.Session.step_of(ds, El.Eval.steps(n0, ds, Pg.Program.start(i))) == m0 : Maybe<&2, Sn.Session.Step>},
  h: {Sn.Session.gives.turn(ds, rs, m0, ns2) == Some{tr} : Maybe<&2, Sn.Session.Trace>}
) -> Sigma<List<&2, Nat>, ks => {Sn.Session.gives.of(Some{Opt.Opt.book_safe(fuel, ds)}, ks, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>:
  match m0:
    case None{}:
      Empty.absurd(
        Sigma<List<&2, Nat>, ks => {Sn.Session.gives.of(Some{Opt.Opt.book_safe(fuel, ds)}, ks, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>,
        (%SBC.turn_none_direct(ds, rs, ns2, tr, h) : SBC.is_none_trace(_); Unit{}))
    case Some{+st0}:
      SBC.session_complete.join(ds, fuel, i, rs, n0, st0, tr,
        SBC.step_of_complete(ds, fuel, n0, Pg.Program.start(i), st0, hm0),
        SBC.turn_complete(ds, fuel, rs, st0, ns2, tr)(h))

# MAIN THEOREM 2 (Session Completeness): Every Halt/Yield trace of ds is
# produced by Opt.book_safe(fuel, ds) with fewer or equal steps on every turn!
def SBC.session_book_safe_complete(
  +ds: List<&2, Bk.Def>, +fuel: U32, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>,
  ns: List<&2, Nat>, +tr: Sn.Session.Trace
) ->
  {Sn.Session.gives.of(Some{ds}, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>} ->
  Sigma<List<&2, Nat>, ks => {Sn.Session.gives.of(Some{Opt.Opt.book_safe(fuel, ds)}, ks, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>:
  match ns:
    case Nil{}:
      h => Empty.absurd(
        Sigma<List<&2, Nat>, ks => {Sn.Session.gives.of(Some{Opt.Opt.book_safe(fuel, ds)}, ks, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>,
        (%h : SBC.is_none_trace(_); Unit{}))
    case Con{+n0, +ns2}:
      h => SBC.session_complete.of0(ds, fuel, i, rs, n0, ns2, tr,
        Sn.Session.step_of(ds, El.Eval.steps(n0, ds, Pg.Program.start(i))),
        {==}, h)
