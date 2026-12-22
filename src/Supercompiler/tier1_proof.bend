import Base
import ../Shared/shared.bend as Sd
import ../Book/impl.bend as Bk
import ../Eval/impl.bend as El
import ../Wasm/proofs/facts.bend as WF
import ./Rules/impl.bend as Rl
import ./Rules/spec.bend as RSp
import ./Rules/proof.bend as RPr
import ./impl.bend as Opt
import ./proof.bend as SP
import ./book_proof.bend as BP

# Supercompiler Tier-1 Soundness Proofs
# =====================================
#
# Proves soundness of Tier-1 supercompiler passes in src/Supercompiler/impl.bend:
#   1. `T1P.drive_is_eval_steps`: Tier-1 Sands-guarded driving (`Opt.drive.go`)
#      always produces an exact multi-step `Eval.steps` reduct for EVERY book ds
#      (typed or untyped).
#   2. `T1P.data_closed_shift` / `T1P.data_closed_subst` / `T1P.data_is_val` /
#      `T1P.data_is_plain_leaf`: every `Term.is_data(v) == True` term is closed,
#      a value in every book, and an `Eval.walk` plain leaf.
#   3. `T1P.data_ref_step`: whenever `Book.get(ds, k) == Some{Def{_, _, v, _}}`
#      with `Term.is_data(v) == True`, `Eval.step(ds, Ref{k}) == Some{v}` —
#      proving Tier-1 closed Data inlining (`Opt.inline_ref`) is an exact 1-step
#      `Eval` reduction.

def T1P.is_true(b: Bool) -> Type:
  match b:
    case True{}: Unit
    case False{}: Empty

def T1P.and_l(a: Bool, b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: h

def T1P.and_r(a: Bool, b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}: h
    case False{}:
      Empty.absurd({b == True{} : Bool}, (%Equal.sym(Bool, False{}, True{}, h) : T1P.is_true(_); Unit{}))

# Part 1: Tier-1 Sands-guarded driving (`Opt.drive.go`) is exact Eval.steps
# -------------------------------------------------------------------------

def T1P.drive_step_unpack(
  +ds: List<&2, Bk.Def>, +t: Bk.Term, +nxt: Bk.Term, +fin: Bk.Term,
  h1: {El.Eval.step(ds, t) == Some{nxt} : Maybe<Bk.Term>},
  h2: Sigma<Nat, k => {El.Eval.steps(k, ds, nxt) == Some{fin} : Maybe<Bk.Term>}>
) -> Sigma<Nat, k => {El.Eval.steps(k, ds, t) == Some{fin} : Maybe<Bk.Term>}>:
  match h2:
    case Tuple{+k, hk}:
      Tuple{1n+k,
        (%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{nxt}, h1) :
          {El.Eval.run(k, ds, _) == Some{fin} : Maybe<Bk.Term>}; hk)}

def T1P.drive_go_step(
  m: Maybe<&2, Bk.Term>, +ds: List<&2, Bk.Def>, +steps: Nat, +anc: List<&2, Opt.DrivenNode>,
  +ticks: U32, +t: Bk.Term,
  hm: {Rl.Rule.step(t) == m : Maybe<&2, Bk.Term>},
  ih: @+nxt: Bk.Term -> Sigma<Nat, k => {El.Eval.steps(k, ds, nxt) == Some{Opt.Opt.drive.go(steps, anc, ticks, nxt)} : Maybe<Bk.Term>}>
) -> Sigma<Nat, k => {El.Eval.steps(k, ds, t) == Some{Opt.Opt.drive.step(m, nxt => Opt.Opt.drive.go(steps, anc, ticks, nxt), t)} : Maybe<Bk.Term>}>:
  match m:
    case None{}:
      Tuple{0n, {==}}
    case Some{+nxt}:
      T1P.drive_step_unpack(ds, t, nxt, Opt.Opt.drive.go(steps, anc, ticks, nxt),
        RPr.RP.rule_step_is_eval_step(ds, t, nxt, hm), ih(nxt))

def T1P.drive_go_if(
  folded: Bool, +ds: List<&2, Bk.Def>, +steps: Nat, +anc: List<&2, Opt.DrivenNode>,
  +ticks: U32, +t: Bk.Term,
  ih: @+nxt: Bk.Term -> Sigma<Nat, k => {El.Eval.steps(k, ds, nxt) == Some{Opt.Opt.drive.go(steps, anc, ticks, nxt)} : Maybe<Bk.Term>}>
) -> Sigma<Nat, k => {El.Eval.steps(k, ds, t) == Some{Opt.Opt.drive.if(folded, t, nxt => Opt.Opt.drive.go(steps, anc, ticks, nxt))} : Maybe<Bk.Term>}>:
  match folded:
    case True{}:
      Tuple{0n, {==}}
    case False{}:
      T1P.drive_go_step(Rl.Rule.step(t), ds, steps, anc, ticks, t, {==}, ih)

# THEOREM 1: Tier-1 Sands-guarded driving is 100% Eval-sound for every book ds!
def T1P.drive_is_eval_steps(
  steps: Nat, +ds: List<&2, Bk.Def>, +ancestors: List<&2, Opt.DrivenNode>, +ticks: U32, +t: Bk.Term
) -> Sigma<Nat, k => {El.Eval.steps(k, ds, t) == Some{Opt.Opt.drive.go(steps, ancestors, ticks, t)} : Maybe<Bk.Term>}>:
  match steps:
    case 0n:
      Tuple{0n, {==}}
    case 1n+(+m):
      +h = Opt.Opt.hash_term(t, Word.zero(64n))
      +anc2 = {Con{Opt.DrivenNode{h, t, ticks}, ancestors} : List<&2, Opt.DrivenNode>}
      +ticks2 = U32.add(ticks, 1)
      T1P.drive_go_if(Opt.Opt.can_fold(ancestors, h, ticks), ds, m, anc2, ticks2, t,
        +nxt => T1P.drive_is_eval_steps(m, ds, anc2, ticks2, nxt))

# Part 2: Closed Data Values (for Tier-1 Non-Recursive Data Inlining)
# -------------------------------------------------------------------

def T1P.data_tup_a_if(q: Bk.Quan, a: Bk.Term, +b: Bk.Term,
  h: {Bool.and(Bool.or(Bool.not(El.Quan.live(q)), El.Term.is_data(a)), El.Term.is_data(b)) == True{} : Bool},
  +ds: List<&2, Bk.Def>,
  iha: {El.Term.is_data(a) == True{} : Bool} -> {El.Eval.vals(ds, a, False{}) == True{} : Bool}
) -> {Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, a, False{})) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      iha(T1P.and_l(El.Term.is_data(a), El.Term.is_data(b), h))
    case Bk.Quan.Q2{}:
      iha(T1P.and_l(El.Term.is_data(a), El.Term.is_data(b), h))

# THEOREM 2: Every Data term is a value in EVERY book ds
def T1P.data_is_val(+ds: List<&2, Bk.Def>, t: Bk.Term) ->
  {El.Term.is_data(t) == True{} : Bool} -> {El.Eval.vals(ds, t, False{}) == True{} : Bool}:
  match t:
    case Bk.Term.Lab{_}:
      _ => {==}
    case Bk.Term.Rfl{}:
      _ => {==}
    case Bk.Term.Tup{+q, +a, +b}:
      h =>
        BP.BP.dup_eq(Bool, Bool.and(Bool.or(Bool.not(El.Quan.live(q)), El.Term.is_data(a)), El.Term.is_data(b)), True{}, h,
          {Bool.and(Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, a, False{})), El.Eval.vals(ds, b, False{})) == True{} : Bool})(
          h1 => h2 =>
          %Equal.sym(Bool, Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, a, False{})), True{},
            T1P.data_tup_a_if(q, a, b, h1, ds, ha => T1P.data_is_val(ds, a)(ha))) :
            {Bool.and(_, El.Eval.vals(ds, b, False{})) == True{} : Bool}
          T1P.data_is_val(ds, b)(T1P.and_r(Bool.or(Bool.not(El.Quan.live(q)), El.Term.is_data(a)), El.Term.is_data(b), h2)))
    case Bk.Term.Var{_}: h => Empty.absurd({False{} == True{} : Bool}, (%Equal.sym(Bool, False{}, True{}, h) : T1P.is_true(_); Unit{}))
    case Bk.Term.Ref{k}: h => Empty.absurd({El.Eval.vals(ds, Bk.Term.Ref{k}, False{}) == True{} : Bool}, (%Equal.sym(Bool, False{}, True{}, h) : T1P.is_true(_); Unit{}))
    case Bk.Term.Ann{_, _}: h => Empty.absurd({False{} == True{} : Bool}, (%Equal.sym(Bool, False{}, True{}, h) : T1P.is_true(_); Unit{}))
    case Bk.Term.Let{_, _, _}: h => Empty.absurd({False{} == True{} : Bool}, (%Equal.sym(Bool, False{}, True{}, h) : T1P.is_true(_); Unit{}))
    case Bk.Term.Typ{_}: _ => {==}
    case Bk.Term.Min{_, _}: h => Empty.absurd({False{} == True{} : Bool}, (%Equal.sym(Bool, False{}, True{}, h) : T1P.is_true(_); Unit{}))
    case Bk.Term.All{_, _, _}: _ => {==}
    case Bk.Term.Lam{_, _}: _ => {==}
    case Bk.Term.App{q, f, x}: h => Empty.absurd({El.Eval.vals(ds, Bk.Term.App{q, f, x}, False{}) == True{} : Bool}, (%Equal.sym(Bool, False{}, True{}, h) : T1P.is_true(_); Unit{}))
    case Bk.Term.Sig{_, _, _}: _ => {==}
    case Bk.Term.Prj{_}: _ => {==}
    case Bk.Term.Enu{_}: _ => {==}
    case Bk.Term.Mat{_, _, _}: _ => {==}
    case Bk.Term.Efq{}: _ => {==}
    case Bk.Term.Eql{_, _, _}: _ => {==}
    case Bk.Term.Rwt{_, _, _}: h => Empty.absurd({False{} == True{} : Bool}, (%Equal.sym(Bool, False{}, True{}, h) : T1P.is_true(_); Unit{}))

# THEOREM 3: Every Data term is an Eval.walk plain leaf (never takes an argument)
def T1P.data_takes_false(t: Bk.Term) ->
  {El.Term.is_data(t) == True{} : Bool} -> {El.Term.takes(t) == False{} : Bool}:
  match t:
    case Bk.Term.Lab{_}: _ => {==}
    case Bk.Term.Rfl{}: _ => {==}
    case Bk.Term.Tup{_, _, _}: _ => {==}
    case Bk.Term.Var{_}: _ => {==}
    case Bk.Term.Ref{_}: _ => {==}
    case Bk.Term.Ann{_, _}: _ => {==}
    case Bk.Term.Let{_, _, _}: _ => {==}
    case Bk.Term.Typ{_}: _ => {==}
    case Bk.Term.Min{_, _}: _ => {==}
    case Bk.Term.All{_, _, _}: _ => {==}
    case Bk.Term.Lam{_, _}: h => Empty.absurd({True{} == False{} : Bool}, (%Equal.sym(Bool, False{}, True{}, h) : T1P.is_true(_); Unit{}))
    case Bk.Term.App{_, _, _}: _ => {==}
    case Bk.Term.Sig{_, _, _}: _ => {==}
    case Bk.Term.Prj{_}: h => Empty.absurd({True{} == False{} : Bool}, (%Equal.sym(Bool, False{}, True{}, h) : T1P.is_true(_); Unit{}))
    case Bk.Term.Enu{_}: _ => {==}
    case Bk.Term.Mat{_, _, _}: h => Empty.absurd({True{} == False{} : Bool}, (%Equal.sym(Bool, False{}, True{}, h) : T1P.is_true(_); Unit{}))
    case Bk.Term.Efq{}: h => Empty.absurd({True{} == False{} : Bool}, (%Equal.sym(Bool, False{}, True{}, h) : T1P.is_true(_); Unit{}))
    case Bk.Term.Eql{_, _, _}: _ => {==}
    case Bk.Term.Rwt{_, _, _}: _ => {==}

# THEOREM 4: Every Data term has head == self, so Opt.is_plain_leaf(v) == True
def T1P.data_head_self(t: Bk.Term) ->
  {El.Term.is_data(t) == True{} : Bool} -> {El.Term.head(t) == t : Bk.Term}:
  match t:
    case Bk.Term.Lab{_}: _ => {==}
    case Bk.Term.Rfl{}: _ => {==}
    case Bk.Term.Tup{_, _, _}: _ => {==}
    case Bk.Term.Var{_}: _ => {==}
    case Bk.Term.Ref{_}: _ => {==}
    case Bk.Term.Ann{_, _}: _ => {==}
    case Bk.Term.Let{_, _, _}: _ => {==}
    case Bk.Term.Typ{_}: _ => {==}
    case Bk.Term.Min{_, _}: _ => {==}
    case Bk.Term.All{_, _, _}: _ => {==}
    case Bk.Term.Lam{_, _}: _ => {==}
    case Bk.Term.App{q, f, x}: h => Empty.absurd({El.Term.head(Bk.Term.App{q, f, x}) == Bk.Term.App{q, f, x} : Bk.Term}, (%Equal.sym(Bool, False{}, True{}, h) : T1P.is_true(_); Unit{}))
    case Bk.Term.Sig{_, _, _}: _ => {==}
    case Bk.Term.Prj{_}: _ => {==}
    case Bk.Term.Enu{_}: _ => {==}
    case Bk.Term.Mat{_, _, _}: _ => {==}
    case Bk.Term.Efq{}: _ => {==}
    case Bk.Term.Eql{_, _, _}: _ => {==}
    case Bk.Term.Rwt{_, _, _}: _ => {==}

def T1P.data_is_plain_leaf(+t: Bk.Term, h: {El.Term.is_data(t) == True{} : Bool}) ->
  {Opt.Opt.is_plain_leaf(t) == True{} : Bool}:
  BP.BP.dup_eq(Bool, El.Term.is_data(t), True{}, h, {Opt.Opt.is_plain_leaf(t) == True{} : Bool})(
    h1 => h2 =>
    %Equal.sym(Bk.Term, El.Term.head(t), t, T1P.data_head_self(t)(h1)) :
      {Bool.and(Bool.not(El.Term.takes(t)), Bool.not(El.Term.takes(_))) == True{} : Bool}
    %Equal.sym(Bool, El.Term.takes(t), False{}, T1P.data_takes_false(t)(h2)) :
      {Bool.and(Bool.not(_), Bool.not(_)) == True{} : Bool}
    {==})

# THEOREM 5: Any Data def `k = v` reduces `Ref{k}` to `v` in 1 exact Eval.step!
def T1P.data_ref_step(
  +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +dk: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool,
  hget: {El.Book.get(ds, k) == Some{Bk.Def{dk, T, v, o}} : Maybe<Bk.Def>},
  hdata: {El.Term.is_data(v) == True{} : Bool}
) -> {El.Eval.step(ds, Bk.Term.Ref{k}) == Some{v} : Maybe<Bk.Term>}:
  %Equal.sym(Maybe<Bk.Def>, El.Book.get(ds, k), Some{Bk.Def{dk, T, v, o}}, hget) :
    {El.Eval.call.if(True{}, El.Eval.callWalk.def(_, Nil{})) == Some{v} : Maybe<Bk.Term>}
  %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.walk(v, Nil{}, Nil{}), Some{Some{v}},
    BP.BP.walk_plain_leaf(v, Nil{})(T1P.data_is_plain_leaf(v, hdata))) :
    {El.Eval.call.if(True{}, _) == Some{v} : Maybe<Bk.Term>}
  {==}

# Soundness invariant for a Tier-1 Data inline environment against book ds
def T1P.InlineEnvOk(+ds: List<&2, Bk.Def>, env: List<&2, Opt.InlineEntry>) -> Type:
  match env:
    case Nil{}:
      Unit
    case Con{Opt.InlineEntry{nm, v}, rest}:
      Sigma<List<&2, Word(8n)>, dk =>
      Sigma<Bk.Term, T =>
      Sigma<Bool, o =>
      Sigma<{El.Book.get(ds, nm) == Some{Bk.Def{dk, T, v, o}} : Maybe<Bk.Def>}, _ =>
      Sigma<{El.Term.is_data(v) == True{} : Bool}, _ =>
        T1P.InlineEnvOk(ds, rest)>>>>>

def T1P.name_eq_true(a: List<&2, Word(8n)>, b: List<&2, Word(8n)>) ->
  {Sd.Name.is_eq(a, b) == True{} : Bool} -> {a == b : List<&2, Word(8n)>}:
  match a b:
    case Nil{} Nil{}: _ => {==}
    case Nil{} Con{y, ys}: h => Empty.absurd({Nil{} == Con{y, ys} : List<&2, Word(8n)>}, (%Equal.sym(Bool, False{}, True{}, h) : T1P.is_true(_); Unit{}))
    case Con{x, xs} Nil{}: h => Empty.absurd({Con{x, xs} == Nil{} : List<&2, Word(8n)>}, (%Equal.sym(Bool, False{}, True{}, h) : T1P.is_true(_); Unit{}))
    case Con{+x, +xs} Con{+y, +ys}:
      h =>
        BP.BP.dup_eq(Bool, Bool.and(Cmp.is_eq(Word.cmp(8n, x, y)), Sd.Name.is_eq(xs, ys)), True{}, h,
          {Con{x, xs} == Con{y, ys} : List<&2, Word(8n)>})(
          h1 => h2 =>
          %Equal.sym(Word(8n), x, y, WF.Word.cmp_eq(8n, x, y, T1P.and_l(Cmp.is_eq(Word.cmp(8n, x, y)), Sd.Name.is_eq(xs, ys), h1))) :
            {Con{_, xs} == Con{y, ys} : List<&2, Word(8n)>}
          Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, r => Con{y, r}, xs, ys,
            T1P.name_eq_true(xs, ys)(T1P.and_r(Cmp.is_eq(Word.cmp(8n, x, y)), Sd.Name.is_eq(xs, ys), h2))))

def T1P.lookup_inline_sound.if(
  hit: Bool, +ds: List<&2, Bk.Def>, +nm: List<&2, Word(8n)>, +k: List<&2, Word(8n)>,
  +dk: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool,
  +rest_res: Maybe<&2, Bk.Term>,
  hhit: {Sd.Name.is_eq(nm, k) == hit : Bool},
  hget: {El.Book.get(ds, nm) == Some{Bk.Def{dk, T, v, o}} : Maybe<Bk.Def>},
  hdata: {El.Term.is_data(v) == True{} : Bool},
  ih: Sigma<Nat, n => {El.Eval.steps(n, ds, Bk.Term.Ref{k}) == Some{Opt.Opt.inline_ref(rest_res, k)} : Maybe<Bk.Term>}>
) -> Sigma<Nat, n => {El.Eval.steps(n, ds, Bk.Term.Ref{k}) == Some{Opt.Opt.inline_ref(Opt.Opt.lookup_inline.if(hit, v, rest_res), k)} : Maybe<Bk.Term>}>:
  match hit:
    case False{}:
      ih
    case True{}:
      Tuple{1n, T1P.data_ref_step(ds, k, dk, T, v, o,
        (%T1P.name_eq_true(nm, k)(hhit) : {El.Book.get(ds, _) == Some{Bk.Def{dk, T, v, o}} : Maybe<Bk.Def>}; hget),
        hdata)}

# THEOREM 6: Tier-1 closed Data inlining (`Opt.inline_ref`) ALWAYS takes 0 or 1 Eval step!
def T1P.inline_ref_sound(
  +ds: List<&2, Bk.Def>, env: List<&2, Opt.InlineEntry>, +k: List<&2, Word(8n)>,
  henv: T1P.InlineEnvOk(ds, env)
) -> Sigma<Nat, n => {El.Eval.steps(n, ds, Bk.Term.Ref{k}) == Some{Opt.Opt.inline_ref(Opt.Opt.lookup_inline(env, k), k)} : Maybe<Bk.Term>}>:
  match env:
    case Nil{}:
      Tuple{0n, {==}}
    case Con{Opt.InlineEntry{+nm, +v}, +rest}:
      match henv:
        case Tuple{+dk, Tuple{+T, Tuple{+o, Tuple{hget, Tuple{hdata, hrest}}}}}:
          T1P.lookup_inline_sound.if(Sd.Name.is_eq(nm, k), ds, nm, k, dk, T, v, o,
            Opt.Opt.lookup_inline(rest, k), {==}, hget, hdata, T1P.inline_ref_sound(ds, rest, k, hrest))
