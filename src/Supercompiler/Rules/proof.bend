import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Incremental/impl.bend as Inc
import ../../Incremental/proof.bend as IncP
import ./impl.bend as Rl
import ./spec.bend as Sp

# Proof of Supercompiler/Rules/spec.bend
# ======================================
#
# Proves that every atomic Rule.step(t) equals one exact step of Eval.step(ds, t)
# for every book ds, and that fuel-bounded Rule.reduce(fuel, t) reaches its
# output in an exact finite number of Eval.steps.

def RP.is_none_ty(-A: Data, m: Maybe<&2, A>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{_}:
      Empty

def RP.none_ne_some(-A: Data, -B: Type, +x: A, h: {None{} == Some{x} : Maybe<&2, A>}) -> B:
  Empty.absurd(B, {(%h : RP.is_none_ty(A, _); Unit{}) : Empty})

def RP.and_split(+a: Bool, +b: Bool, h: {(a && b) == True{} : Bool}) ->
  Pair({a == True{} : Bool}, {b == True{} : Bool}):
  match a:
    case True{}:
      Tuple{{==}, h}
    case False{}:
      IncP.Fuel.ft(Pair({False{} == True{} : Bool}, {b == True{} : Bool}), h)

def RP.or_not_split(live: Bool, +a: Bool, h: {(Bool.not(live) || a) == True{} : Bool}) ->
  Pair({live == False{} : Bool} -> {live == False{} : Bool}, {live == True{} : Bool} -> {a == True{} : Bool}):
  match live:
    case False{}:
      Tuple{_ => {==}, hl => IncP.Fuel.ft({a == True{} : Bool}, hl)}
    case True{}:
      Tuple{hl => IncP.Fuel.tf({True{} == False{} : Bool}, hl), _ => h}

# 1. Syntactic value -> Eval.vals == True
# ---------------------------------------

def RP.val_is_eval_val.tup(+ds: List<&2, Bk.Def>, q: Bk.Quan, +a: Bk.Term, +b: Bk.Term,
  pr: Pair({(Bool.not(El.Quan.live(q)) || Rl.Rule.is_val(a)) == True{} : Bool}, {Rl.Rule.is_val(b) == True{} : Bool}),
  iha: {Rl.Rule.is_val(a) == True{} : Bool} -> {El.Eval.vals(ds, a, False{}) == True{} : Bool},
  ihb: {Rl.Rule.is_val(b) == True{} : Bool} -> {El.Eval.vals(ds, b, False{}) == True{} : Bool}) ->
  {((Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, a, False{})) && El.Eval.vals(ds, b, False{})) == True{} : Bool}:
  match q pr:
    case Bk.Quan.Q0{} Tuple{_, hb}:
      %Equal.sym(Bool, El.Eval.vals(ds, b, False{}), True{}, ihb(hb)) : {(True{} && _) == True{} : Bool}
      {==}
    case Bk.Quan.Q1{} Tuple{ha, hb}:
      %Equal.sym(Bool, El.Eval.vals(ds, b, False{}), True{}, ihb(hb)) : {(El.Eval.vals(ds, a, False{}) && _) == True{} : Bool}
      %Equal.sym(Bool, El.Eval.vals(ds, a, False{}), True{}, iha(ha)) : {(_ && True{}) == True{} : Bool}
      {==}
    case Bk.Quan.Q2{} Tuple{ha, hb}:
      %Equal.sym(Bool, El.Eval.vals(ds, b, False{}), True{}, ihb(hb)) : {(El.Eval.vals(ds, a, False{}) && _) == True{} : Bool}
      %Equal.sym(Bool, El.Eval.vals(ds, a, False{}), True{}, iha(ha)) : {(_ && True{}) == True{} : Bool}
      {==}

def RP.val_is_eval_val(+ds: List<&2, Bk.Def>, t: Bk.Term, h: {Rl.Rule.is_val(t) == True{} : Bool}) ->
  {El.Eval.vals(ds, t, False{}) == True{} : Bool}:
  match t:
    case Bk.Term.Tup{+q, +a, +b}:
      RP.val_is_eval_val.tup(ds, q, a, b,
        RP.and_split(Bool.not(El.Quan.live(q)) || Rl.Rule.is_val(a), Rl.Rule.is_val(b), h),
        ha => RP.val_is_eval_val(ds, a, ha),
        hb => RP.val_is_eval_val(ds, b, hb))
    case Bk.Term.App{_, _, _}:
      IncP.Fuel.ft({El.Eval.vals(ds, t, False{}) == True{} : Bool}, h)
    case Bk.Term.Ref{_}:
      IncP.Fuel.ft({El.Eval.vals(ds, t, False{}) == True{} : Bool}, h)
    case Bk.Term.Var{_}:
      h
    case Bk.Term.Ann{_, _}:
      h
    case Bk.Term.Let{_, _, _}:
      h
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      h
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      h

# 2. Syntactic value -> Eval.step == None
# ---------------------------------------

def RP.val_no_step.tup(+ds: List<&2, Bk.Def>, q: Bk.Quan, +a: Bk.Term, +b: Bk.Term,
  pr: Pair({(Bool.not(El.Quan.live(q)) || Rl.Rule.is_val(a)) == True{} : Bool}, {Rl.Rule.is_val(b) == True{} : Bool}),
  iha: {Rl.Rule.is_val(a) == True{} : Bool} -> {El.Eval.step(ds, a) == None{} : Maybe<Bk.Term>},
  ihb: {Rl.Rule.is_val(b) == True{} : Bool} -> {El.Eval.step(ds, b) == None{} : Maybe<Bk.Term>}) ->
  {El.Eval.step.tup(q, a, b, El.Quan.live(q), El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}), El.Eval.step(ds, b)) == None{} : Maybe<Bk.Term>}:
  match q pr:
    case Bk.Quan.Q0{} Tuple{_, hb}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, b), None{}, ihb(hb)) :
        {El.Eval.step.tup(Bk.Quan.Q0{}, a, b, False{}, El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}), _) == None{} : Maybe<Bk.Term>}
      {==}
    case Bk.Quan.Q1{} Tuple{+ha, hb}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, b), None{}, ihb(hb)) :
        {El.Eval.step.tup(Bk.Quan.Q1{}, a, b, True{}, El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}), _) == None{} : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, iha(ha)) :
        {El.Eval.step.tup(Bk.Quan.Q1{}, a, b, True{}, _, El.Eval.vals(ds, a, False{}), None{}) == None{} : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(ds, a, False{}), True{}, RP.val_is_eval_val(ds, a, ha)) :
        {El.Eval.step.tup(Bk.Quan.Q1{}, a, b, True{}, None{}, _, None{}) == None{} : Maybe<Bk.Term>}
      {==}
    case Bk.Quan.Q2{} Tuple{+ha, hb}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, b), None{}, ihb(hb)) :
        {El.Eval.step.tup(Bk.Quan.Q2{}, a, b, True{}, El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}), _) == None{} : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, iha(ha)) :
        {El.Eval.step.tup(Bk.Quan.Q2{}, a, b, True{}, _, El.Eval.vals(ds, a, False{}), None{}) == None{} : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(ds, a, False{}), True{}, RP.val_is_eval_val(ds, a, ha)) :
        {El.Eval.step.tup(Bk.Quan.Q2{}, a, b, True{}, None{}, _, None{}) == None{} : Maybe<Bk.Term>}
      {==}

def RP.val_no_step(+ds: List<&2, Bk.Def>, t: Bk.Term, h: {Rl.Rule.is_val(t) == True{} : Bool}) ->
  {El.Eval.step(ds, t) == None{} : Maybe<Bk.Term>}:
  match t:
    case Bk.Term.Tup{+q, +a, +b}:
      RP.val_no_step.tup(ds, q, a, b,
        RP.and_split(Bool.not(El.Quan.live(q)) || Rl.Rule.is_val(a), Rl.Rule.is_val(b), h),
        ha => RP.val_no_step(ds, a, ha),
        hb => RP.val_no_step(ds, b, hb))
    case Bk.Term.App{_, _, _}:
      IncP.Fuel.ft({El.Eval.step(ds, t) == None{} : Maybe<Bk.Term>}, h)
    case Bk.Term.Ref{_}:
      IncP.Fuel.ft({El.Eval.step(ds, t) == None{} : Maybe<Bk.Term>}, h)
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      IncP.Fuel.ft({El.Eval.step(ds, t) == None{} : Maybe<Bk.Term>}, h)
    case Bk.Term.Let{_, _, _}:
      IncP.Fuel.ft({El.Eval.step(ds, t) == None{} : Maybe<Bk.Term>}, h)
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      IncP.Fuel.ft({El.Eval.step(ds, t) == None{} : Maybe<Bk.Term>}, h)
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      IncP.Fuel.ft({El.Eval.step(ds, t) == None{} : Maybe<Bk.Term>}, h)

# 3. Rule.redex and Rule.meet match Eval.redex and Eval.meet
# ----------------------------------------------------------

def RP.maybe2_to_1(-A: Data, m: Maybe<&2, A>) -> Maybe<A>:
  match m:
    case None{}:
      None{}
    case Some{v}:
      Some{v}

def RP.maybe12_id(-A: Data, m: Maybe<A>) -> {RP.maybe2_to_1(A, Rl.Rule.maybe1_to_2(A, m)) == m : Maybe<A>}:
  match m:
    case None{}:
      {==}
    case Some{_}:
      {==}

def RP.from_maybe12(-A: Data, m: Maybe<A>, +v: A, h: {Rl.Rule.maybe1_to_2(A, m) == Some{v} : Maybe<&2, A>}) -> {m == Some{v} : Maybe<A>}:
  match m:
    case None{}:
      RP.none_ne_some(A, {None{} == Some{v} : Maybe<A>}, v, h)
    case Some{x}:
      Equal.cong(Maybe<&2, A>, Maybe<A>, RP.maybe2_to_1(A), Some{x}, Some{v}, h)

def RP.redex_prj(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +hh: Bk.Term, x: Bk.Term, +t2: Bk.Term,
  h: {Rl.Rule.redex(q, Bk.Term.Prj{hh}, x) == Some{t2} : Maybe<&2, Bk.Term>}) ->
  {El.Eval.redex(ds, q, Bk.Term.Prj{hh}, x) == Some{t2} : Maybe<Bk.Term>}:
  match x:
    case Bk.Term.Tup{r, a, b}:
      RP.from_maybe12(Bk.Term, El.Eval.redex.if(El.Quan.live(q), Bk.Term.App{q, Bk.Term.App{El.Quan.fld(r, q), hh, a}, b}), t2, h)
    case Bk.Term.Var{_}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, Bk.Term.Prj{hh}, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Ref{_}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, Bk.Term.Prj{hh}, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Ann{_, _}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, Bk.Term.Prj{hh}, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Let{_, _, _}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, Bk.Term.Prj{hh}, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Typ{_}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, Bk.Term.Prj{hh}, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Min{_, _}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, Bk.Term.Prj{hh}, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.All{_, _, _}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, Bk.Term.Prj{hh}, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Lam{_, _}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, Bk.Term.Prj{hh}, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.App{_, _, _}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, Bk.Term.Prj{hh}, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Sig{_, _, _}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, Bk.Term.Prj{hh}, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Prj{_}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, Bk.Term.Prj{hh}, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Enu{_}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, Bk.Term.Prj{hh}, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Lab{_}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, Bk.Term.Prj{hh}, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Mat{_, _, _}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, Bk.Term.Prj{hh}, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Efq{}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, Bk.Term.Prj{hh}, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Eql{_, _, _}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, Bk.Term.Prj{hh}, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Rfl{}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, Bk.Term.Prj{hh}, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Rwt{_, _, _}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, Bk.Term.Prj{hh}, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)

def RP.redex_mat(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +k: List<&2, Word(8n)>, +hh: Bk.Term, +m: Bk.Term, x: Bk.Term, +t2: Bk.Term,
  h: {Rl.Rule.redex(q, Bk.Term.Mat{k, hh, m}, x) == Some{t2} : Maybe<&2, Bk.Term>}) ->
  {El.Eval.redex(ds, q, Bk.Term.Mat{k, hh, m}, x) == Some{t2} : Maybe<Bk.Term>}:
  match x:
    case Bk.Term.Lab{+j}:
      RP.from_maybe12(Bk.Term, El.Eval.redex.if(El.Quan.live(q), El.Eval.redex.pick(Sd.Name.is_eq(j, k), hh, Bk.Term.App{q, m, Bk.Term.Lab{j}})), t2, h)
    case Bk.Term.Var{_}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, Bk.Term.Mat{k, hh, m}, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Ref{_}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, Bk.Term.Mat{k, hh, m}, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Ann{_, _}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, Bk.Term.Mat{k, hh, m}, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Let{_, _, _}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, Bk.Term.Mat{k, hh, m}, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Typ{_}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, Bk.Term.Mat{k, hh, m}, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Min{_, _}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, Bk.Term.Mat{k, hh, m}, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.All{_, _, _}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, Bk.Term.Mat{k, hh, m}, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Lam{_, _}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, Bk.Term.Mat{k, hh, m}, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.App{_, _, _}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, Bk.Term.Mat{k, hh, m}, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Sig{_, _, _}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, Bk.Term.Mat{k, hh, m}, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Tup{_, _, _}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, Bk.Term.Mat{k, hh, m}, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Prj{_}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, Bk.Term.Mat{k, hh, m}, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Enu{_}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, Bk.Term.Mat{k, hh, m}, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Mat{_, _, _}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, Bk.Term.Mat{k, hh, m}, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Efq{}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, Bk.Term.Mat{k, hh, m}, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Eql{_, _, _}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, Bk.Term.Mat{k, hh, m}, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Rfl{}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, Bk.Term.Mat{k, hh, m}, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Rwt{_, _, _}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, Bk.Term.Mat{k, hh, m}, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)

def RP.redex_eq_eval(+ds: List<&2, Bk.Def>, +q: Bk.Quan, f: Bk.Term, +x: Bk.Term, +t2: Bk.Term,
  h: {Rl.Rule.redex(q, f, x) == Some{t2} : Maybe<&2, Bk.Term>}) ->
  {El.Eval.redex(ds, q, f, x) == Some{t2} : Maybe<Bk.Term>}:
  match f:
    case Bk.Term.Lam{p, b}:
      RP.from_maybe12(Bk.Term, El.Eval.redex.if(El.Quan.binds(p, q, x), El.Term.inst(b, x)), t2, h)
    case Bk.Term.Prj{hh}:
      RP.redex_prj(ds, q, hh, x, t2, h)
    case Bk.Term.Mat{k, hh, m}:
      RP.redex_mat(ds, q, k, hh, m, x, t2, h)
    case Bk.Term.Var{_}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, f, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Ref{_}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, f, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Ann{_, _}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, f, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Let{_, _, _}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, f, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Typ{_}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, f, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Min{_, _}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, f, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.All{_, _, _}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, f, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.App{_, _, _}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, f, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Sig{_, _, _}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, f, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Tup{_, _, _}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, f, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Enu{_}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, f, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Lab{_}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, f, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Efq{}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, f, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Eql{_, _, _}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, f, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Rfl{}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, f, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Rwt{_, _, _}: RP.none_ne_some(Bk.Term, {El.Eval.redex(ds, q, f, x) == Some{t2} : Maybe<Bk.Term>}, t2, h)

# 4. Law 1: rule_step_is_eval_step
# --------------------------------

def RP.step_app_x(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term,
  sx: Maybe<&2, Bk.Term>, hsx: {Rl.Rule.step(x) == sx : Maybe<&2, Bk.Term>},
  vx: Bool, +hvx: {Rl.Rule.is_val(x) == vx : Bool}, +t2: Bk.Term,
  h: {Rl.Rule.step.app_x(q, f, x, sx, vx) == Some{t2} : Maybe<&2, Bk.Term>},
  ihx: @+x2: Bk.Term -> {Rl.Rule.step(x) == Some{x2} : Maybe<&2, Bk.Term>} -> {El.Eval.step(ds, x) == Some{x2} : Maybe<Bk.Term>}) ->
  {El.Eval.step.app(q, f, x, None{}, True{}, True{}, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == Some{t2} : Maybe<Bk.Term>}:
  match sx:
    case Some{+x2}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, x), Some{x2}, ihx(x2, hsx)) :
        {El.Eval.step.app(q, f, x, None{}, True{}, True{}, _, El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == Some{t2} : Maybe<Bk.Term>}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<Bk.Term>, RP.maybe2_to_1(Bk.Term), Some{Bk.Term.App{q, f, x2}}, Some{t2}, h)
    case None{}:
      match vx:
        case False{}:
          RP.none_ne_some(Bk.Term,
            {El.Eval.step.app(q, f, x, None{}, True{}, True{}, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == Some{t2} : Maybe<Bk.Term>},
            t2, h)
        case True{}:
          %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, x), None{}, RP.val_no_step(ds, x, hvx)) :
            {El.Eval.step.app(q, f, x, None{}, True{}, True{}, _, El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == Some{t2} : Maybe<Bk.Term>}
          %Equal.sym(Bool, El.Eval.vals(ds, x, False{}), True{}, RP.val_is_eval_val(ds, x, hvx)) :
            {El.Eval.step.app(q, f, x, None{}, True{}, True{}, None{}, _, El.Eval.redex(ds, q, f, x)) == Some{t2} : Maybe<Bk.Term>}
          RP.redex_eq_eval(ds, q, f, x, t2, h)

def RP.step_app_f(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term,
  sf: Maybe<&2, Bk.Term>, hsf: {Rl.Rule.step(f) == sf : Maybe<&2, Bk.Term>},
  vf: Bool, +hvf: {Rl.Rule.is_val(f) == vf : Bool},
  live: Bool, hlive: {El.Quan.live(q) == live : Bool},
  +t2: Bk.Term,
  h: {Rl.Rule.step.app_f(q, f, x, sf, vf, live, Rl.Rule.step(x), Rl.Rule.is_val(x)) == Some{t2} : Maybe<&2, Bk.Term>},
  ihf: @+f2: Bk.Term -> {Rl.Rule.step(f) == Some{f2} : Maybe<&2, Bk.Term>} -> {El.Eval.step(ds, f) == Some{f2} : Maybe<Bk.Term>},
  ihx: @+x2: Bk.Term -> {Rl.Rule.step(x) == Some{x2} : Maybe<&2, Bk.Term>} -> {El.Eval.step(ds, x) == Some{x2} : Maybe<Bk.Term>}) ->
  {El.Eval.step.app(q, f, x, El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == Some{t2} : Maybe<Bk.Term>}:
  match sf:
    case Some{+f2}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, f), Some{f2}, ihf(f2, hsf)) :
        {El.Eval.step.app(q, f, x, _, El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == Some{t2} : Maybe<Bk.Term>}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<Bk.Term>, RP.maybe2_to_1(Bk.Term), Some{Bk.Term.App{q, f2, x}}, Some{t2}, h)
    case None{}:
      match vf live:
        case False{} _:
          RP.none_ne_some(Bk.Term,
            {El.Eval.step.app(q, f, x, El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == Some{t2} : Maybe<Bk.Term>},
            t2, h)
        case True{} False{}:
          %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, f), None{}, RP.val_no_step(ds, f, hvf)) :
            {El.Eval.step.app(q, f, x, _, El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == Some{t2} : Maybe<Bk.Term>}
          %Equal.sym(Bool, El.Eval.vals(ds, f, False{}), True{}, RP.val_is_eval_val(ds, f, hvf)) :
            {El.Eval.step.app(q, f, x, None{}, _, El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == Some{t2} : Maybe<Bk.Term>}
          %Equal.sym(Bool, El.Quan.live(q), False{}, hlive) :
            {El.Eval.step.app(q, f, x, None{}, True{}, _, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == Some{t2} : Maybe<Bk.Term>}
          RP.redex_eq_eval(ds, q, f, x, t2, h)
        case True{} True{}:
          %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, f), None{}, RP.val_no_step(ds, f, hvf)) :
            {El.Eval.step.app(q, f, x, _, El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == Some{t2} : Maybe<Bk.Term>}
          %Equal.sym(Bool, El.Eval.vals(ds, f, False{}), True{}, RP.val_is_eval_val(ds, f, hvf)) :
            {El.Eval.step.app(q, f, x, None{}, _, El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == Some{t2} : Maybe<Bk.Term>}
          %Equal.sym(Bool, El.Quan.live(q), True{}, hlive) :
            {El.Eval.step.app(q, f, x, None{}, True{}, _, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == Some{t2} : Maybe<Bk.Term>}
          RP.step_app_x(ds, q, f, x, Rl.Rule.step(x), {==}, Rl.Rule.is_val(x), {==}, t2, h, ihx)

def RP.step_let_v(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +v: Bk.Term, +f: Bk.Term,
  live: Bool, hlive: {El.Quan.live(q) == live : Bool},
  sv: Maybe<&2, Bk.Term>, hsv: {Rl.Rule.step(v) == sv : Maybe<&2, Bk.Term>},
  vv: Bool, +hvv: {Rl.Rule.is_val(v) == vv : Bool},
  fits: Bool, hfits: {El.Quan.fits(q, v) == fits : Bool},
  +t2: Bk.Term,
  h: {Rl.Rule.step.let_v(q, v, f, live, sv, vv, fits) == Some{t2} : Maybe<&2, Bk.Term>},
  ihv: @+v2: Bk.Term -> {Rl.Rule.step(v) == Some{v2} : Maybe<&2, Bk.Term>} -> {El.Eval.step(ds, v) == Some{v2} : Maybe<Bk.Term>}) ->
  {El.Eval.step.let(q, v, f, El.Quan.live(q), El.Eval.step(ds, v), El.Eval.vals(ds, v, False{}), El.Quan.fits(q, v)) == Some{t2} : Maybe<Bk.Term>}:
  match live sv vv fits:
    case False{} _ _ True{}:
      %Equal.sym(Bool, El.Quan.live(q), False{}, hlive) :
        {El.Eval.step.let(q, v, f, _, El.Eval.step(ds, v), El.Eval.vals(ds, v, False{}), El.Quan.fits(q, v)) == Some{t2} : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Quan.fits(q, v), True{}, hfits) :
        {El.Eval.step.unlet(_, f, v) == Some{t2} : Maybe<Bk.Term>}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<Bk.Term>, RP.maybe2_to_1(Bk.Term), Some{El.Term.inst(f, v)}, Some{t2}, h)
    case False{} _ _ False{}:
      RP.none_ne_some(Bk.Term,
        {El.Eval.step.let(q, v, f, El.Quan.live(q), El.Eval.step(ds, v), El.Eval.vals(ds, v, False{}), El.Quan.fits(q, v)) == Some{t2} : Maybe<Bk.Term>},
        t2, h)
    case True{} Some{+v2} _ _:
      %Equal.sym(Bool, El.Quan.live(q), True{}, hlive) :
        {El.Eval.step.let(q, v, f, _, El.Eval.step(ds, v), El.Eval.vals(ds, v, False{}), El.Quan.fits(q, v)) == Some{t2} : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, v), Some{v2}, ihv(v2, hsv)) :
        {El.Eval.step.let(q, v, f, True{}, _, El.Eval.vals(ds, v, False{}), El.Quan.fits(q, v)) == Some{t2} : Maybe<Bk.Term>}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<Bk.Term>, RP.maybe2_to_1(Bk.Term), Some{Bk.Term.Let{q, v2, f}}, Some{t2}, h)
    case True{} None{} True{} True{}:
      %Equal.sym(Bool, El.Quan.live(q), True{}, hlive) :
        {El.Eval.step.let(q, v, f, _, El.Eval.step(ds, v), El.Eval.vals(ds, v, False{}), El.Quan.fits(q, v)) == Some{t2} : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, v), None{}, RP.val_no_step(ds, v, hvv)) :
        {El.Eval.step.let(q, v, f, True{}, _, El.Eval.vals(ds, v, False{}), El.Quan.fits(q, v)) == Some{t2} : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(ds, v, False{}), True{}, RP.val_is_eval_val(ds, v, hvv)) :
        {El.Eval.step.let(q, v, f, True{}, None{}, _, El.Quan.fits(q, v)) == Some{t2} : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Quan.fits(q, v), True{}, hfits) :
        {El.Eval.step.unlet(_, f, v) == Some{t2} : Maybe<Bk.Term>}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<Bk.Term>, RP.maybe2_to_1(Bk.Term), Some{El.Term.inst(f, v)}, Some{t2}, h)
    case True{} None{} False{} _:
      RP.none_ne_some(Bk.Term,
        {El.Eval.step.let(q, v, f, El.Quan.live(q), El.Eval.step(ds, v), El.Eval.vals(ds, v, False{}), El.Quan.fits(q, v)) == Some{t2} : Maybe<Bk.Term>},
        t2, h)
    case True{} None{} True{} False{}:
      RP.none_ne_some(Bk.Term,
        {El.Eval.step.let(q, v, f, El.Quan.live(q), El.Eval.step(ds, v), El.Eval.vals(ds, v, False{}), El.Quan.fits(q, v)) == Some{t2} : Maybe<Bk.Term>},
        t2, h)

def RP.step_tup_b(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term,
  sb: Maybe<&2, Bk.Term>, hsb: {Rl.Rule.step(b) == sb : Maybe<&2, Bk.Term>}, +t2: Bk.Term,
  h: {Rl.Rule.step.tup_b(q, a, sb) == Some{t2} : Maybe<&2, Bk.Term>},
  ihb: @+b2: Bk.Term -> {Rl.Rule.step(b) == Some{b2} : Maybe<&2, Bk.Term>} -> {El.Eval.step(ds, b) == Some{b2} : Maybe<Bk.Term>}) ->
  {El.Eval.step.tup_b(q, a, El.Eval.step(ds, b)) == Some{t2} : Maybe<Bk.Term>}:
  match sb:
    case Some{+b2}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, b), Some{b2}, ihb(b2, hsb)) :
        {El.Eval.step.tup_b(q, a, _) == Some{t2} : Maybe<Bk.Term>}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<Bk.Term>, RP.maybe2_to_1(Bk.Term), Some{Bk.Term.Tup{q, a, b2}}, Some{t2}, h)
    case None{}:
      RP.none_ne_some(Bk.Term, {El.Eval.step.tup_b(q, a, El.Eval.step(ds, b)) == Some{t2} : Maybe<Bk.Term>}, t2, h)

def RP.step_tup_a(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term,
  live: Bool, hlive: {El.Quan.live(q) == live : Bool},
  sa: Maybe<&2, Bk.Term>, hsa: {Rl.Rule.step(a) == sa : Maybe<&2, Bk.Term>},
  va: Bool, +hva: {Rl.Rule.is_val(a) == va : Bool},
  +t2: Bk.Term,
  h: {Rl.Rule.step.tup_a(q, a, b, live, sa, va, Rl.Rule.step(b)) == Some{t2} : Maybe<&2, Bk.Term>},
  iha: @+a2: Bk.Term -> {Rl.Rule.step(a) == Some{a2} : Maybe<&2, Bk.Term>} -> {El.Eval.step(ds, a) == Some{a2} : Maybe<Bk.Term>},
  ihb: @+b2: Bk.Term -> {Rl.Rule.step(b) == Some{b2} : Maybe<&2, Bk.Term>} -> {El.Eval.step(ds, b) == Some{b2} : Maybe<Bk.Term>}) ->
  {El.Eval.step.tup(q, a, b, El.Quan.live(q), El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}), El.Eval.step(ds, b)) == Some{t2} : Maybe<Bk.Term>}:
  match live sa va:
    case False{} _ _:
      %Equal.sym(Bool, El.Quan.live(q), False{}, hlive) :
        {El.Eval.step.tup(q, a, b, _, El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}), El.Eval.step(ds, b)) == Some{t2} : Maybe<Bk.Term>}
      RP.step_tup_b(ds, q, a, b, Rl.Rule.step(b), {==}, t2, h, ihb)
    case True{} Some{+a2} _:
      %Equal.sym(Bool, El.Quan.live(q), True{}, hlive) :
        {El.Eval.step.tup(q, a, b, _, El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}), El.Eval.step(ds, b)) == Some{t2} : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), Some{a2}, iha(a2, hsa)) :
        {El.Eval.step.tup(q, a, b, True{}, _, El.Eval.vals(ds, a, False{}), El.Eval.step(ds, b)) == Some{t2} : Maybe<Bk.Term>}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<Bk.Term>, RP.maybe2_to_1(Bk.Term), Some{Bk.Term.Tup{q, a2, b}}, Some{t2}, h)
    case True{} None{} False{}:
      RP.none_ne_some(Bk.Term,
        {El.Eval.step.tup(q, a, b, El.Quan.live(q), El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}), El.Eval.step(ds, b)) == Some{t2} : Maybe<Bk.Term>},
        t2, h)
    case True{} None{} True{}:
      %Equal.sym(Bool, El.Quan.live(q), True{}, hlive) :
        {El.Eval.step.tup(q, a, b, _, El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}), El.Eval.step(ds, b)) == Some{t2} : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, RP.val_no_step(ds, a, hva)) :
        {El.Eval.step.tup(q, a, b, True{}, _, El.Eval.vals(ds, a, False{}), El.Eval.step(ds, b)) == Some{t2} : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(ds, a, False{}), True{}, RP.val_is_eval_val(ds, a, hva)) :
        {El.Eval.step.tup(q, a, b, True{}, None{}, _, El.Eval.step(ds, b)) == Some{t2} : Maybe<Bk.Term>}
      RP.step_tup_b(ds, q, a, b, Rl.Rule.step(b), {==}, t2, h, ihb)

def RP.step_rwt_e(+ds: List<&2, Bk.Def>, se: Maybe<&2, Bk.Term>, ve: Bool, +e: Bk.Term, +P: Bk.Term, +f: Bk.Term,
  hse: {Rl.Rule.step(e) == se : Maybe<&2, Bk.Term>},
  +hve: {Rl.Rule.is_val(e) == ve : Bool}, +t2: Bk.Term,
  h: {Rl.Rule.step.rwt_e(se, ve, e, P, f) == Some{t2} : Maybe<&2, Bk.Term>},
  ihe: @+e2: Bk.Term -> {Rl.Rule.step(e) == Some{e2} : Maybe<&2, Bk.Term>} -> {El.Eval.step(ds, e) == Some{e2} : Maybe<Bk.Term>}) ->
  {El.Eval.step.rwt(e, P, f, El.Eval.step(ds, e), El.Eval.vals(ds, e, False{})) == Some{t2} : Maybe<Bk.Term>}:
  match se ve:
    case Some{+e2} _:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, e), Some{e2}, ihe(e2, hse)) :
        {El.Eval.step.rwt(e, P, f, _, El.Eval.vals(ds, e, False{})) == Some{t2} : Maybe<Bk.Term>}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<Bk.Term>, RP.maybe2_to_1(Bk.Term), Some{Bk.Term.Rwt{e2, P, f}}, Some{t2}, h)
    case None{} True{}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, e), None{}, RP.val_no_step(ds, e, hve)) :
        {El.Eval.step.rwt(e, P, f, _, El.Eval.vals(ds, e, False{})) == Some{t2} : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(ds, e, False{}), True{}, RP.val_is_eval_val(ds, e, hve)) :
        {El.Eval.step.rwt(e, P, f, None{}, _) == Some{t2} : Maybe<Bk.Term>}
      RP.from_maybe12(Bk.Term, El.Eval.step.cast(e, f), t2, h)
    case None{} False{}:
      RP.none_ne_some(Bk.Term,
        {El.Eval.step.rwt(e, P, f, El.Eval.step(ds, e), El.Eval.vals(ds, e, False{})) == Some{t2} : Maybe<Bk.Term>},
        t2, h)

def RP.step_min_of(+ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term,
  sa: Maybe<&2, Bk.Term>, hsa: {Rl.Rule.step(a) == sa : Maybe<&2, Bk.Term>},
  va: Bool, +hva: {Rl.Rule.is_val(a) == va : Bool},
  sb: Maybe<&2, Bk.Term>, hsb: {Rl.Rule.step(b) == sb : Maybe<&2, Bk.Term>},
  vb: Bool, +hvb: {Rl.Rule.is_val(b) == vb : Bool},
  +t2: Bk.Term,
  h: {Rl.Rule.step.min_of(a, b, sa, va, sb, vb) == Some{t2} : Maybe<&2, Bk.Term>},
  iha: @+a2: Bk.Term -> {Rl.Rule.step(a) == Some{a2} : Maybe<&2, Bk.Term>} -> {El.Eval.step(ds, a) == Some{a2} : Maybe<Bk.Term>},
  ihb: @+b2: Bk.Term -> {Rl.Rule.step(b) == Some{b2} : Maybe<&2, Bk.Term>} -> {El.Eval.step(ds, b) == Some{b2} : Maybe<Bk.Term>}) ->
  {El.Eval.step.min(a, b, El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}), El.Eval.step(ds, b), El.Eval.vals(ds, b, False{}), El.Eval.meet(a, b)) == Some{t2} : Maybe<Bk.Term>}:
  match sa va sb vb:
    case Some{+a2} _ _ _:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), Some{a2}, iha(a2, hsa)) :
        {El.Eval.step.min(a, b, _, El.Eval.vals(ds, a, False{}), El.Eval.step(ds, b), El.Eval.vals(ds, b, False{}), El.Eval.meet(a, b)) == Some{t2} : Maybe<Bk.Term>}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<Bk.Term>, RP.maybe2_to_1(Bk.Term), Some{Bk.Term.Min{a2, b}}, Some{t2}, h)
    case None{} False{} _ _:
      RP.none_ne_some(Bk.Term,
        {El.Eval.step.min(a, b, El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}), El.Eval.step(ds, b), El.Eval.vals(ds, b, False{}), El.Eval.meet(a, b)) == Some{t2} : Maybe<Bk.Term>},
        t2, h)
    case None{} True{} Some{+b2} _:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, RP.val_no_step(ds, a, hva)) :
        {El.Eval.step.min(a, b, _, El.Eval.vals(ds, a, False{}), El.Eval.step(ds, b), El.Eval.vals(ds, b, False{}), El.Eval.meet(a, b)) == Some{t2} : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(ds, a, False{}), True{}, RP.val_is_eval_val(ds, a, hva)) :
        {El.Eval.step.min(a, b, None{}, _, El.Eval.step(ds, b), El.Eval.vals(ds, b, False{}), El.Eval.meet(a, b)) == Some{t2} : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, b), Some{b2}, ihb(b2, hsb)) :
        {El.Eval.step.min(a, b, None{}, True{}, _, El.Eval.vals(ds, b, False{}), El.Eval.meet(a, b)) == Some{t2} : Maybe<Bk.Term>}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<Bk.Term>, RP.maybe2_to_1(Bk.Term), Some{Bk.Term.Min{a, b2}}, Some{t2}, h)
    case None{} True{} None{} False{}:
      RP.none_ne_some(Bk.Term,
        {El.Eval.step.min(a, b, El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}), El.Eval.step(ds, b), El.Eval.vals(ds, b, False{}), El.Eval.meet(a, b)) == Some{t2} : Maybe<Bk.Term>},
        t2, h)
    case None{} True{} None{} True{}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, RP.val_no_step(ds, a, hva)) :
        {El.Eval.step.min(a, b, _, El.Eval.vals(ds, a, False{}), El.Eval.step(ds, b), El.Eval.vals(ds, b, False{}), El.Eval.meet(a, b)) == Some{t2} : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(ds, a, False{}), True{}, RP.val_is_eval_val(ds, a, hva)) :
        {El.Eval.step.min(a, b, None{}, _, El.Eval.step(ds, b), El.Eval.vals(ds, b, False{}), El.Eval.meet(a, b)) == Some{t2} : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, b), None{}, RP.val_no_step(ds, b, hvb)) :
        {El.Eval.step.min(a, b, None{}, True{}, _, El.Eval.vals(ds, b, False{}), El.Eval.meet(a, b)) == Some{t2} : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(ds, b, False{}), True{}, RP.val_is_eval_val(ds, b, hvb)) :
        {El.Eval.step.min(a, b, None{}, True{}, None{}, _, El.Eval.meet(a, b)) == Some{t2} : Maybe<Bk.Term>}
      RP.from_maybe12(Bk.Term, El.Eval.meet(a, b), t2, h)

def RP.step_is_eval(+ds: List<&2, Bk.Def>, t: Bk.Term, +t2: Bk.Term,
  h: {Rl.Rule.step(t) == Some{t2} : Maybe<&2, Bk.Term>}) ->
  {El.Eval.step(ds, t) == Some{t2} : Maybe<Bk.Term>}:
  match t:
    case Bk.Term.Ann{x, _}:
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<Bk.Term>, RP.maybe2_to_1(Bk.Term), Some{x}, Some{t2}, h)
    case Bk.Term.App{+q, +f, +x}:
      RP.step_app_f(ds, q, f, x, Rl.Rule.step(f), {==}, Rl.Rule.is_val(f), {==}, El.Quan.live(q), {==}, t2, h,
        +f2 => hf => RP.step_is_eval(ds, f, f2, hf),
        +x2 => hx => RP.step_is_eval(ds, x, x2, hx))
    case Bk.Term.Let{+q, +v, f}:
      RP.step_let_v(ds, q, v, f, El.Quan.live(q), {==}, Rl.Rule.step(v), {==}, Rl.Rule.is_val(v), {==}, El.Quan.fits(q, v), {==}, t2, h,
        +v2 => hv => RP.step_is_eval(ds, v, v2, hv))
    case Bk.Term.Tup{+q, +a, +b}:
      RP.step_tup_a(ds, q, a, b, El.Quan.live(q), {==}, Rl.Rule.step(a), {==}, Rl.Rule.is_val(a), {==}, t2, h,
        +a2 => ha => RP.step_is_eval(ds, a, a2, ha),
        +b2 => hb => RP.step_is_eval(ds, b, b2, hb))
    case Bk.Term.Rwt{+e, P, f}:
      RP.step_rwt_e(ds, Rl.Rule.step(e), Rl.Rule.is_val(e), e, P, f, {==}, {==}, t2, h,
        +e2 => he => RP.step_is_eval(ds, e, e2, he))
    case Bk.Term.Min{+a, +b}:
      RP.step_min_of(ds, a, b, Rl.Rule.step(a), {==}, Rl.Rule.is_val(a), {==}, Rl.Rule.step(b), {==}, Rl.Rule.is_val(b), {==}, t2, h,
        +a2 => ha => RP.step_is_eval(ds, a, a2, ha),
        +b2 => hb => RP.step_is_eval(ds, b, b2, hb))
    case Bk.Term.Var{_}: RP.none_ne_some(Bk.Term, {El.Eval.step(ds, t) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Ref{_}: RP.none_ne_some(Bk.Term, {El.Eval.step(ds, t) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Typ{_}: RP.none_ne_some(Bk.Term, {El.Eval.step(ds, t) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.All{_, _, _}: RP.none_ne_some(Bk.Term, {El.Eval.step(ds, t) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Lam{_, _}: RP.none_ne_some(Bk.Term, {El.Eval.step(ds, t) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Sig{_, _, _}: RP.none_ne_some(Bk.Term, {El.Eval.step(ds, t) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Prj{_}: RP.none_ne_some(Bk.Term, {El.Eval.step(ds, t) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Enu{_}: RP.none_ne_some(Bk.Term, {El.Eval.step(ds, t) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Lab{_}: RP.none_ne_some(Bk.Term, {El.Eval.step(ds, t) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Mat{_, _, _}: RP.none_ne_some(Bk.Term, {El.Eval.step(ds, t) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Efq{}: RP.none_ne_some(Bk.Term, {El.Eval.step(ds, t) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Eql{_, _, _}: RP.none_ne_some(Bk.Term, {El.Eval.step(ds, t) == Some{t2} : Maybe<Bk.Term>}, t2, h)
    case Bk.Term.Rfl{}: RP.none_ne_some(Bk.Term, {El.Eval.step(ds, t) == Some{t2} : Maybe<Bk.Term>}, t2, h)

def RP.rule_step_is_eval_step(
  +ds: List<&2, Bk.Def>, +t: Bk.Term, +t2: Bk.Term,
  h: {Rl.Rule.step(t) == Some{t2} : Maybe<&2, Bk.Term>}
) -> {El.Eval.step(ds, t) == Some{t2} : Maybe<Bk.Term>}:
  RP.step_is_eval(ds, t, t2, h)

# 5. Law 2: rule_reduce_is_eval_steps
# -----------------------------------

def RP.iter_steps.cons(+ds: List<&2, Bk.Def>, +m: Nat, +t: Bk.Term, +t2: Bk.Term, +l: U32,
  hstep: {El.Eval.step(ds, t) == Some{t2} : Maybe<Bk.Term>},
  sub: Sigma<Nat, k => Sigma<{Nat.is_le(k, m) == True{} : Bool},
    _ => {El.Eval.steps(k, ds, t2) == Some{Rl.Rule.state(IncP.Fuel.iter(~Bk.Term, ~Rl.Rule.step, m, Inc.FuelResult{t2, Inc.FuelStatus.out_of_fuel{}, Inc.U32.dec(l)}))} : Maybe<Bk.Term>}>>) ->
  Sigma<Nat, k => Sigma<{Nat.is_le(k, 1n+m) == True{} : Bool},
    _ => {El.Eval.steps(k, ds, t) == Some{Rl.Rule.state(IncP.Fuel.iter(~Bk.Term, ~Rl.Rule.step, m, Inc.FuelResult{t2, Inc.FuelStatus.out_of_fuel{}, Inc.U32.dec(l)}))} : Maybe<Bk.Term>}>>:
  match sub:
    case Tuple{+k2, Tuple{hle, hk2}}:
      Tuple{1n+k2, Tuple{hle,
        Equal.trans(Maybe<Bk.Term>,
          El.Eval.run(k2, ds, El.Eval.step(ds, t)),
          El.Eval.run(k2, ds, Some{t2}),
          Some{Rl.Rule.state(IncP.Fuel.iter(~Bk.Term, ~Rl.Rule.step, m, Inc.FuelResult{t2, Inc.FuelStatus.out_of_fuel{}, Inc.U32.dec(l)}))},
          Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, r => El.Eval.run(k2, ds, r), El.Eval.step(ds, t), Some{t2}, hstep),
          hk2)}}

def RP.iter_steps.of(+ds: List<&2, Bk.Def>, +m: Nat, +t: Bk.Term, +l: U32,
  next: Maybe<&2, Bk.Term>, hnext: {Rl.Rule.step(t) == next : Maybe<&2, Bk.Term>},
  ih: @+t2: Bk.Term -> @+st2: Inc.FuelStatus -> @+l2: U32 ->
    Sigma<Nat, k => Sigma<{Nat.is_le(k, m) == True{} : Bool},
      _ => {El.Eval.steps(k, ds, t2) == Some{Rl.Rule.state(IncP.Fuel.iter(~Bk.Term, ~Rl.Rule.step, m, Inc.FuelResult{t2, st2, l2}))} : Maybe<Bk.Term>}>>) ->
  Sigma<Nat, k => Sigma<{Nat.is_le(k, 1n+m) == True{} : Bool},
    _ => {El.Eval.steps(k, ds, t) == Some{Rl.Rule.state(IncP.Fuel.iter(~Bk.Term, ~Rl.Rule.step, m, Inc.Fuel.step_one.of(Bk.Term, next, t, l)))} : Maybe<Bk.Term>}>>:
  match next:
    case None{}:
      Tuple{0n, Tuple{{==},
        Equal.cong(Inc.FuelResult<Bk.Term>, Maybe<Bk.Term>, r => Some{Rl.Rule.state(r)},
          Inc.FuelResult{t, Inc.FuelStatus.fixpoint{}, l},
          IncP.Fuel.iter(~Bk.Term, ~Rl.Rule.step, m, Inc.FuelResult{t, Inc.FuelStatus.fixpoint{}, l}),
          Equal.sym(Inc.FuelResult<Bk.Term>,
            IncP.Fuel.iter(~Bk.Term, ~Rl.Rule.step, m, Inc.FuelResult{t, Inc.FuelStatus.fixpoint{}, l}),
            Inc.FuelResult{t, Inc.FuelStatus.fixpoint{}, l},
            IncP.Fuel.iter_fix(~Bk.Term, ~Rl.Rule.step, m, t, l)))}}
    case Some{+t2}:
      RP.iter_steps.cons(ds, m, t, t2, l, RP.step_is_eval(ds, t, t2, hnext),
        ih(t2, Inc.FuelStatus.out_of_fuel{}, Inc.U32.dec(l)))

def RP.iter_steps(+ds: List<&2, Bk.Def>, n: Nat, +t: Bk.Term, st: Inc.FuelStatus, +l: U32) ->
  Sigma<Nat, k => Sigma<{Nat.is_le(k, n) == True{} : Bool},
    _ => {El.Eval.steps(k, ds, t) == Some{Rl.Rule.state(IncP.Fuel.iter(~Bk.Term, ~Rl.Rule.step, n, Inc.FuelResult{t, st, l}))} : Maybe<Bk.Term>}>>:
  match n:
    case 0n:
      Tuple{0n, Tuple{{==}, {==}}}
    case 1n+(+m):
      match st:
        case Inc.FuelStatus.fixpoint{}:
          Tuple{0n, Tuple{{==},
            Equal.cong(Inc.FuelResult<Bk.Term>, Maybe<Bk.Term>, r => Some{Rl.Rule.state(r)},
              Inc.FuelResult{t, Inc.FuelStatus.fixpoint{}, l},
              IncP.Fuel.iter(~Bk.Term, ~Rl.Rule.step, m, Inc.FuelResult{t, Inc.FuelStatus.fixpoint{}, l}),
              Equal.sym(Inc.FuelResult<Bk.Term>,
                IncP.Fuel.iter(~Bk.Term, ~Rl.Rule.step, m, Inc.FuelResult{t, Inc.FuelStatus.fixpoint{}, l}),
                Inc.FuelResult{t, Inc.FuelStatus.fixpoint{}, l},
                IncP.Fuel.iter_fix(~Bk.Term, ~Rl.Rule.step, m, t, l)))}}
        case Inc.FuelStatus.out_of_fuel{}:
          RP.iter_steps.of(ds, m, t, l, Rl.Rule.step(t), {==},
            +t2 => +st2 => +l2 => RP.iter_steps(ds, m, t2, st2, l2))

def RP.rule_reduce_is_eval_steps(
  +ds: List<&2, Bk.Def>, +fuel: U32, +t: Bk.Term
) -> Sigma<Nat, k =>
  Sigma<{Nat.is_le(k, U32.to_nat(fuel)) == True{} : Bool},
    _ => {El.Eval.steps(k, ds, t) == Some{Rl.Rule.state(Rl.Rule.reduce(fuel, t))} : Maybe<Bk.Term>}>>:
  %Equal.sym(Inc.FuelResult<Bk.Term>,
    Inc.Fuel.advance(~Bk.Term, ~Rl.Rule.step, fuel, t),
    IncP.Fuel.iter(~Bk.Term, ~Rl.Rule.step, U32.to_nat(fuel), Inc.FuelResult{t, Inc.FuelStatus.out_of_fuel{}, fuel}),
    IncP.Fuel.advance_eq_iter(~Bk.Term, ~Rl.Rule.step, fuel, t)) :
    Sigma<Nat, k => Sigma<{Nat.is_le(k, U32.to_nat(fuel)) == True{} : Bool},
      _ => {El.Eval.steps(k, ds, t) == Some{Rl.Rule.state(_)} : Maybe<Bk.Term>}>>
  RP.iter_steps(ds, U32.to_nat(fuel), t, Inc.FuelStatus.out_of_fuel{}, fuel)
