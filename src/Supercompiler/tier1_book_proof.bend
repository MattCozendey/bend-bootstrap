import Base
import ../Shared/shared.bend as Sd
import ../Book/impl.bend as Bk
import ../Eval/impl.bend as El
import ../Program/impl.bend as Pg
import ../Incremental/proof.bend as IncP
import ./impl.bend as Opt
import ./proof.bend as OPr
import ./book_proof.bend as BP
import ./book_complete.bend as BC
import ./tier1_proof.bend as T1P

# Whole-Book Tier-1 Closed Data Inlining Soundness & Completeness Proof
# =====================================================================
#
# Proves that replacing plain-leaf `Ref{k}` def bodies with their closed `Data`
# value `v` across EVERY def in ANY book `ds` (typed or untyped, stuck or looping)
# preserves whole-book `Eval` semantics in BOTH directions:
#   1. `T1B.inline_leaf` / `T1B.book_inline`: safe leaf-level closed Data inlining.
#   2. `T1B.vals_eq`: `Eval.vals(T1B.book_inline(env, ds), t, as_args) == Eval.vals(ds, t, as_args)`.
#   3. `T1B.book_inline_sound`: Every `Program.result` of `T1B.book_inline(env, ds)` is a
#      `Program.result` of `ds`.
#   4. `T1B.book_inline_complete`: Every `Program.result` of `ds` in `n` steps is reached
#      by `T1B.book_inline(env, ds)` in `k <= n` steps.
#   5. `T1B.collect_env` / `T1B.env_ok_collect`: Collecting all active closed `Data` defs
#      from any book `ds` unconditionally satisfies `T1P.InlineEnvOk(ds, env)`.

# 1. Safe Leaf-Level Closed Data Inlining Pass
# --------------------------------------------

def T1B.inline_leaf(env: List<&2, Opt.InlineEntry>, t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Ref{+k}:
      Opt.Opt.inline_ref(Opt.Opt.lookup_inline(env, k), k)
    case u:
      u

def T1B.def_inline(env: List<&2, Opt.InlineEntry>, d: Bk.Def) -> Bk.Def:
  match d:
    case Bk.Def{k, T, v, o}:
      Bk.Def{k, T, T1B.inline_leaf(env, v), o}

def T1B.book_inline(+env: List<&2, Opt.InlineEntry>, ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      []
    case Con{d, rest}:
      Con{T1B.def_inline(env, d), T1B.book_inline(env, rest)}

# 2. InlineEnvOk Helpers, Collection & Book.get Commutation
# ---------------------------------------------------------

def T1B.dup_env_ok(
  +ds: List<&2, Bk.Def>, env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env), -R: Type
) -> (T1P.T1P.InlineEnvOk(ds, env) -> T1P.T1P.InlineEnvOk(ds, env) -> R) -> R:
  match env henv:
    case Nil{} _:
      k => k(Unit{}, Unit{})
    case Con{Opt.InlineEntry{+nm, +v}, +rest} Tuple{+dk, Tuple{+T, Tuple{+o, Tuple{hget, Tuple{hdata, hrest}}}}}:
      k =>
        BP.BP.dup_eq(Maybe<Bk.Def>, El.Book.get(ds, nm), Some{Bk.Def{dk, T, v, o}}, hget, R)(
          hget1 => hget2 =>
            BP.BP.dup_eq(Bool, El.Term.is_data(v), True{}, hdata, R)(
              hdata1 => hdata2 =>
                T1B.dup_env_ok(ds, rest, hrest, R)(
                  hr1 => hr2 =>
                    k(Tuple{dk, Tuple{T, Tuple{o, Tuple{hget1, Tuple{hdata1, hr1}}}}},
                      Tuple{dk, Tuple{T, Tuple{o, Tuple{hget2, Tuple{hdata2, hr2}}}}}))))

def T1B.collect_env.if(
  is_d: Bool, k: List<&2, Word(8n)>, v: Bk.Term, rest: List<&2, Opt.InlineEntry>
) -> List<&2, Opt.InlineEntry>:
  match is_d:
    case True{}:
      Con{Opt.InlineEntry{k, v}, rest}
    case False{}:
      rest

def T1B.collect_env.def(
  m: Maybe<Bk.Def>, k: List<&2, Word(8n)>, rest: List<&2, Opt.InlineEntry>
) -> List<&2, Opt.InlineEntry>:
  match m:
    case None{}:
      rest
    case Some{Bk.Def{_, _, +v, _}}:
      T1B.collect_env.if(El.Term.is_data(v), k, v, rest)

def T1B.collect_env.go(+ds: List<&2, Bk.Def>, scan: List<&2, Bk.Def>) -> List<&2, Opt.InlineEntry>:
  match scan:
    case Nil{}:
      []
    case Con{Bk.Def{+k, _, _, _}, rest}:
      T1B.collect_env.def(El.Book.get(ds, k), k, T1B.collect_env.go(ds, rest))

def T1B.collect_env(+ds: List<&2, Bk.Def>) -> List<&2, Opt.InlineEntry>:
  T1B.collect_env.go(ds, ds)

def T1B.env_ok_collect.if(
  is_d: Bool, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>,
  +dk: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool,
  +rest: List<&2, Opt.InlineEntry>,
  his_d: {El.Term.is_data(v) == is_d : Bool},
  hget: {El.Book.get(ds, k) == Some{Bk.Def{dk, T, v, o}} : Maybe<Bk.Def>},
  hrest: T1P.T1P.InlineEnvOk(ds, rest)
) -> T1P.T1P.InlineEnvOk(ds, T1B.collect_env.if(is_d, k, v, rest)):
  match is_d:
    case True{}:
      Tuple{dk, Tuple{T, Tuple{o, Tuple{hget, Tuple{his_d, hrest}}}}}
    case False{}:
      hrest

def T1B.env_ok_collect.def(
  m: Maybe<Bk.Def>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +rest: List<&2, Opt.InlineEntry>,
  hm: {El.Book.get(ds, k) == m : Maybe<Bk.Def>},
  hrest: T1P.T1P.InlineEnvOk(ds, rest)
) -> T1P.T1P.InlineEnvOk(ds, T1B.collect_env.def(m, k, rest)):
  match m:
    case None{}:
      hrest
    case Some{Bk.Def{+dk, +T, +v, +o}}:
      T1B.env_ok_collect.if(El.Term.is_data(v), ds, k, dk, T, v, o, rest, {==}, hm, hrest)

def T1B.env_ok_collect.go(+ds: List<&2, Bk.Def>, scan: List<&2, Bk.Def>) ->
  T1P.T1P.InlineEnvOk(ds, T1B.collect_env.go(ds, scan)):
  match scan:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+k, _, _, _}, +rest}:
      T1B.env_ok_collect.def(El.Book.get(ds, k), ds, k, T1B.collect_env.go(ds, rest), {==},
        T1B.env_ok_collect.go(ds, rest))

# THEOREM 5: Collecting all active closed Data defs from ds satisfies InlineEnvOk(ds, env)
def T1B.env_ok_collect(+ds: List<&2, Bk.Def>) -> T1P.T1P.InlineEnvOk(ds, T1B.collect_env(ds)):
  T1B.env_ok_collect.go(ds, ds)

def T1B.map_def_inline(env: List<&2, Opt.InlineEntry>, m: Maybe<Bk.Def>) -> Maybe<Bk.Def>:
  match m:
    case None{}:
      None{}
    case Some{d}:
      Some{T1B.def_inline(env, d)}

def T1B.book_get_inline.if(
  hit: Bool, +env: List<&2, Opt.InlineEntry>, +d: Bk.Def, +rest: List<&2, Bk.Def>, +k: List<&2, Word(8n)>,
  ih: {El.Book.get(T1B.book_inline(env, rest), k) == T1B.map_def_inline(env, El.Book.get(rest, k)) : Maybe<Bk.Def>}
) -> {El.Book.get.if(hit, T1B.def_inline(env, d), El.Book.get(T1B.book_inline(env, rest), k))
  == T1B.map_def_inline(env, El.Book.get.if(hit, d, El.Book.get(rest, k))) : Maybe<Bk.Def>}:
  match hit:
    case True{}:
      {==}
    case False{}:
      ih

def T1B.book_get_inline(+env: List<&2, Opt.InlineEntry>, ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) ->
  {El.Book.get(T1B.book_inline(env, ds), k) == T1B.map_def_inline(env, El.Book.get(ds, k)) : Maybe<Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      T1B.book_get_inline.if(Sd.Name.is_eq(n, k), env, Bk.Def{n, T, v, o}, rest, k,
        T1B.book_get_inline(env, rest, k))

# 3. Eval.vals Invariance (`T1B.vals_eq`)
# ---------------------------------------

def T1B.lookup_plain.if(
  hit: Bool, +k: List<&2, Word(8n)>, +v: Bk.Term, +rest_res: Maybe<&2, Bk.Term>,
  hdata: {El.Term.is_data(v) == True{} : Bool},
  ih: {Opt.Opt.is_plain_leaf(Opt.Opt.inline_ref(rest_res, k)) == True{} : Bool}
) -> {Opt.Opt.is_plain_leaf(Opt.Opt.inline_ref(Opt.Opt.lookup_inline.if(hit, v, rest_res), k)) == True{} : Bool}:
  match hit:
    case False{}:
      ih
    case True{}:
      T1P.T1P.data_is_plain_leaf(v, hdata)

def T1B.inline_ref_plain(
  +ds: List<&2, Bk.Def>, env: List<&2, Opt.InlineEntry>, +k: List<&2, Word(8n)>,
  henv: T1P.T1P.InlineEnvOk(ds, env)
) -> {Opt.Opt.is_plain_leaf(Opt.Opt.inline_ref(Opt.Opt.lookup_inline(env, k), k)) == True{} : Bool}:
  match env henv:
    case Nil{} _:
      {==}
    case Con{Opt.InlineEntry{+nm, +v}, +rest} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{hdata, hrest}}}}}:
      T1B.lookup_plain.if(Sd.Name.is_eq(nm, k), k, v, Opt.Opt.lookup_inline(rest, k), hdata,
        T1B.inline_ref_plain(ds, rest, k, hrest))

def T1B.waits_eq.term(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  v: Bk.Term, +xs: List<&2, El.Arg>
) -> {El.Eval.waits(El.Eval.walk(T1B.inline_leaf(env, v), [], xs)) == El.Eval.waits(El.Eval.walk(v, [], xs)) : Bool}:
  match v:
    case Bk.Term.Ref{+k}:
      +v2 = Opt.Opt.inline_ref(Opt.Opt.lookup_inline(env, k), k)
      +h1 = BP.BP.walk_plain_leaf(Bk.Term.Ref{k}, xs)({==})
      +h2 = BP.BP.walk_plain_leaf(v2, xs)(T1B.inline_ref_plain(ds, env, k, henv))
      %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.walk(v2, [], xs), Some{Some{El.Term.spine(xs, v2)}}, h2) :
        {El.Eval.waits(_) == El.Eval.waits(El.Eval.walk(Bk.Term.Ref{k}, [], xs)) : Bool}
      %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Bk.Term.Ref{k}, [], xs), Some{Some{El.Term.spine(xs, Bk.Term.Ref{k})}}, h1) :
        {False{} == El.Eval.waits(_) : Bool}
      {==}
    case Bk.Term.Var{_}: {==}
    case Bk.Term.Ann{_, _}: {==}
    case Bk.Term.Let{_, _, _}: {==}
    case Bk.Term.Typ{_}: {==}
    case Bk.Term.Min{_, _}: {==}
    case Bk.Term.All{_, _, _}: {==}
    case Bk.Term.Lam{_, _}: {==}
    case Bk.Term.App{_, _, _}: {==}
    case Bk.Term.Sig{_, _, _}: {==}
    case Bk.Term.Tup{_, _, _}: {==}
    case Bk.Term.Prj{_}: {==}
    case Bk.Term.Enu{_}: {==}
    case Bk.Term.Lab{_}: {==}
    case Bk.Term.Mat{_, _, _}: {==}
    case Bk.Term.Efq{}: {==}
    case Bk.Term.Eql{_, _, _}: {==}
    case Bk.Term.Rfl{}: {==}
    case Bk.Term.Rwt{_, _, _}: {==}

def T1B.waits_eq.def(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  m: Maybe<Bk.Def>, +xs: List<&2, El.Arg>
) -> {El.Eval.waits(El.Eval.callWalk.def(T1B.map_def_inline(env, m), xs)) == El.Eval.waits(El.Eval.callWalk.def(m, xs)) : Bool}:
  match m:
    case None{}:
      {==}
    case Some{Bk.Def{_, _, +v, _}}:
      T1B.waits_eq.term(ds, env, henv, v, xs)

def T1B.waits_eq.head(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  h: Bk.Term, +xs: List<&2, El.Arg>
) -> {El.Eval.waits(El.Eval.callWalk.head(T1B.book_inline(env, ds), h, xs)) == El.Eval.waits(El.Eval.callWalk.head(ds, h, xs)) : Bool}:
  match h:
    case Bk.Term.Ref{+k}:
      %Equal.sym(Maybe<Bk.Def>, El.Book.get(T1B.book_inline(env, ds), k), T1B.map_def_inline(env, El.Book.get(ds, k)),
        T1B.book_get_inline(env, ds, k)) :
        {El.Eval.waits(El.Eval.callWalk.def(_, xs)) == El.Eval.waits(El.Eval.callWalk.def(El.Book.get(ds, k), xs)) : Bool}
      T1B.waits_eq.def(ds, env, henv, El.Book.get(ds, k), xs)
    case Bk.Term.Var{_}: {==}
    case Bk.Term.Ann{_, _}: {==}
    case Bk.Term.Let{_, _, _}: {==}
    case Bk.Term.Typ{_}: {==}
    case Bk.Term.Min{_, _}: {==}
    case Bk.Term.All{_, _, _}: {==}
    case Bk.Term.Lam{_, _}: {==}
    case Bk.Term.App{_, _, _}: {==}
    case Bk.Term.Sig{_, _, _}: {==}
    case Bk.Term.Tup{_, _, _}: {==}
    case Bk.Term.Prj{_}: {==}
    case Bk.Term.Enu{_}: {==}
    case Bk.Term.Lab{_}: {==}
    case Bk.Term.Mat{_, _, _}: {==}
    case Bk.Term.Efq{}: {==}
    case Bk.Term.Eql{_, _, _}: {==}
    case Bk.Term.Rfl{}: {==}
    case Bk.Term.Rwt{_, _, _}: {==}

def T1B.waits_eq(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env), +t: Bk.Term
) -> {El.Eval.waits(El.Eval.callWalk(T1B.book_inline(env, ds), t)) == El.Eval.waits(El.Eval.callWalk(ds, t)) : Bool}:
  T1B.waits_eq.head(ds, env, henv, El.Term.head(t), El.Term.args(t, []))

# THEOREM 2: Eval.vals is IDENTICAL on T1B.book_inline(env, ds) and ds!
def T1B.vals_eq(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, t: Bk.Term, +as_args: Bool,
  henv: T1P.T1P.InlineEnvOk(ds, env)
) -> {El.Eval.vals(T1B.book_inline(env, ds), t, as_args) == El.Eval.vals(ds, t, as_args) : Bool}:
  match t:
    case Bk.Term.Tup{+q, +a, +b}:
      match as_args:
        case True{}:
          {==}
        case False{}:
          T1B.dup_env_ok(ds, env, henv,
            {((Bool.not(El.Quan.live(q)) || El.Eval.vals(T1B.book_inline(env, ds), a, False{})) && El.Eval.vals(T1B.book_inline(env, ds), b, False{}))
              == ((Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, a, False{})) && El.Eval.vals(ds, b, False{})) : Bool})(
            he1 => he2 =>
              %Equal.sym(Bool, El.Eval.vals(T1B.book_inline(env, ds), a, False{}), El.Eval.vals(ds, a, False{}),
                T1B.vals_eq(ds, env, a, False{}, he1)) :
                {((Bool.not(El.Quan.live(q)) || _) && El.Eval.vals(T1B.book_inline(env, ds), b, False{}))
                  == ((Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, a, False{})) && El.Eval.vals(ds, b, False{})) : Bool}
              %Equal.sym(Bool, El.Eval.vals(T1B.book_inline(env, ds), b, False{}), El.Eval.vals(ds, b, False{}),
                T1B.vals_eq(ds, env, b, False{}, he2)) :
                {((Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, a, False{})) && _)
                  == ((Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, a, False{})) && El.Eval.vals(ds, b, False{})) : Bool}
              {==})
    case Bk.Term.App{+q, +f, +x}:
      match as_args:
        case True{}:
          T1B.dup_env_ok(ds, env, henv,
            {(El.Eval.vals(T1B.book_inline(env, ds), f, True{}) && (Bool.not(El.Quan.live(q)) || El.Eval.vals(T1B.book_inline(env, ds), x, False{})))
              == (El.Eval.vals(ds, f, True{}) && (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{}))) : Bool})(
            he1 => he2 =>
              %Equal.sym(Bool, El.Eval.vals(T1B.book_inline(env, ds), f, True{}), El.Eval.vals(ds, f, True{}),
                T1B.vals_eq(ds, env, f, True{}, he1)) :
                {(_ && (Bool.not(El.Quan.live(q)) || El.Eval.vals(T1B.book_inline(env, ds), x, False{})))
                  == (El.Eval.vals(ds, f, True{}) && (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{}))) : Bool}
              %Equal.sym(Bool, El.Eval.vals(T1B.book_inline(env, ds), x, False{}), El.Eval.vals(ds, x, False{}),
                T1B.vals_eq(ds, env, x, False{}, he2)) :
                {(El.Eval.vals(ds, f, True{}) && (Bool.not(El.Quan.live(q)) || _))
                  == (El.Eval.vals(ds, f, True{}) && (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{}))) : Bool}
              {==})
        case False{}:
          T1B.dup_env_ok(ds, env, henv,
            {((El.Eval.vals(T1B.book_inline(env, ds), f, True{}) && (Bool.not(El.Quan.live(q)) || El.Eval.vals(T1B.book_inline(env, ds), x, False{}))) && El.Eval.waits(El.Eval.callWalk(T1B.book_inline(env, ds), Bk.Term.App{q, f, x})))
              == ((El.Eval.vals(ds, f, True{}) && (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{}))) && El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, f, x}))) : Bool})(
            he1 => he23 =>
              T1B.dup_env_ok(ds, env, he23,
                {((El.Eval.vals(T1B.book_inline(env, ds), f, True{}) && (Bool.not(El.Quan.live(q)) || El.Eval.vals(T1B.book_inline(env, ds), x, False{}))) && El.Eval.waits(El.Eval.callWalk(T1B.book_inline(env, ds), Bk.Term.App{q, f, x})))
                  == ((El.Eval.vals(ds, f, True{}) && (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{}))) && El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, f, x}))) : Bool})(
                he2 => he3 =>
                  %Equal.sym(Bool, El.Eval.vals(T1B.book_inline(env, ds), f, True{}), El.Eval.vals(ds, f, True{}),
                    T1B.vals_eq(ds, env, f, True{}, he1)) :
                    {((_ && (Bool.not(El.Quan.live(q)) || El.Eval.vals(T1B.book_inline(env, ds), x, False{}))) && El.Eval.waits(El.Eval.callWalk(T1B.book_inline(env, ds), Bk.Term.App{q, f, x})))
                      == ((El.Eval.vals(ds, f, True{}) && (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{}))) && El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, f, x}))) : Bool}
                  %Equal.sym(Bool, El.Eval.vals(T1B.book_inline(env, ds), x, False{}), El.Eval.vals(ds, x, False{}),
                    T1B.vals_eq(ds, env, x, False{}, he2)) :
                    {((El.Eval.vals(ds, f, True{}) && (Bool.not(El.Quan.live(q)) || _)) && El.Eval.waits(El.Eval.callWalk(T1B.book_inline(env, ds), Bk.Term.App{q, f, x})))
                      == ((El.Eval.vals(ds, f, True{}) && (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{}))) && El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, f, x}))) : Bool}
                  %Equal.sym(Bool, El.Eval.waits(El.Eval.callWalk(T1B.book_inline(env, ds), Bk.Term.App{q, f, x})), El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, f, x})),
                    T1B.waits_eq(ds, env, he3, Bk.Term.App{q, f, x})) :
                    {((El.Eval.vals(ds, f, True{}) && (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{}))) && _)
                      == ((El.Eval.vals(ds, f, True{}) && (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{}))) && El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, f, x}))) : Bool}
                  {==}))
    case Bk.Term.Ref{+k}:
      match as_args:
        case True{}:
          {==}
        case False{}:
          T1B.waits_eq(ds, env, henv, Bk.Term.Ref{k})
    case Bk.Term.Var{_}: {==}
    case Bk.Term.Ann{_, _}: {==}
    case Bk.Term.Let{_, _, _}: {==}
    case Bk.Term.Typ{_}: {==}
    case Bk.Term.Min{_, _}: {==}
    case Bk.Term.All{_, _, _}: {==}
    case Bk.Term.Lam{_, _}: {==}
    case Bk.Term.Sig{_, _, _}: {==}
    case Bk.Term.Prj{_}: {==}
    case Bk.Term.Enu{_}: {==}
    case Bk.Term.Lab{_}: {==}
    case Bk.Term.Mat{_, _, _}: {==}
    case Bk.Term.Efq{}: {==}
    case Bk.Term.Eql{_, _, _}: {==}
    case Bk.Term.Rfl{}: {==}
    case Bk.Term.Rwt{_, _, _}: {==}

def T1B.vals_inl_to_ds(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +t: Bk.Term, +as_args: Bool,
  h: {El.Eval.vals(T1B.book_inline(env, ds), t, as_args) == True{} : Bool}
) -> {El.Eval.vals(ds, t, as_args) == True{} : Bool}:
  Equal.trans(Bool, El.Eval.vals(ds, t, as_args), El.Eval.vals(T1B.book_inline(env, ds), t, as_args), True{},
    Equal.sym(Bool, El.Eval.vals(T1B.book_inline(env, ds), t, as_args), El.Eval.vals(ds, t, as_args),
      T1B.vals_eq(ds, env, t, as_args, henv)),
    h)

def T1B.vals_ds_to_inl(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +t: Bk.Term, +as_args: Bool,
  h: {El.Eval.vals(ds, t, as_args) == True{} : Bool}
) -> {El.Eval.vals(T1B.book_inline(env, ds), t, as_args) == True{} : Bool}:
  Equal.trans(Bool, El.Eval.vals(T1B.book_inline(env, ds), t, as_args), El.Eval.vals(ds, t, as_args), True{},
    T1B.vals_eq(ds, env, t, as_args, henv), h)

# 4. Forward Simulation & Soundness (`T1B.book_inline_sound`)
# -----------------------------------------------------------

def T1B.call_inl.same(
  +ds: List<&2, Bk.Def>, +t: Bk.Term, +v: Bk.Term, +xs: List<&2, El.Arg>, +t2: Bk.Term,
  hv_ds: {El.Eval.vals(ds, t, True{}) == True{} : Bool},
  hcw_eq: {El.Eval.callWalk(ds, t) == El.Eval.walk(v, [], xs) : Maybe<Maybe<Bk.Term>>},
  hcw_inl: {El.Eval.walk(v, [], xs) == Some{Some{t2}} : Maybe<Maybe<Bk.Term>>}
) -> BP.BP.CallSim(ds, t, t2):
  Tuple{t2, Tuple{0n, Tuple{
    BP.BP.call_opt.mk_call(ds, t, t2, hv_ds,
      Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, t), El.Eval.walk(v, [], xs), Some{Some{t2}},
        hcw_eq, hcw_inl)),
    {==}}}}

def T1B.call_inl.term(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +t: Bk.Term, v: Bk.Term, +xs: List<&2, El.Arg>, +t2: Bk.Term,
  hv_ds: {El.Eval.vals(ds, t, True{}) == True{} : Bool},
  hcw_eq: {El.Eval.callWalk(ds, t) == El.Eval.walk(v, [], xs) : Maybe<Maybe<Bk.Term>>},
  hcw_inl: {El.Eval.walk(T1B.inline_leaf(env, v), [], xs) == Some{Some{t2}} : Maybe<Maybe<Bk.Term>>}
) -> BP.BP.CallSim(ds, t, t2):
  match v:
    case Bk.Term.Ref{+rk}:
      T1B.dup_env_ok(ds, env, henv, BP.BP.CallSim(ds, t, t2))(
        he1 => he2 =>
          +v2 = Opt.Opt.inline_ref(Opt.Opt.lookup_inline(env, rk), rk)
          BP.BP.call_opt.pack(ds, t, xs, Bk.Term.Ref{rk}, v2, t2,
            BP.BP.call_opt.mk_call(ds, t, El.Term.spine(xs, Bk.Term.Ref{rk}), hv_ds,
              Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, t), El.Eval.walk(Bk.Term.Ref{rk}, [], xs), Some{Some{El.Term.spine(xs, Bk.Term.Ref{rk})}},
                hcw_eq, BP.BP.walk_plain_leaf(Bk.Term.Ref{rk}, xs)({==}))),
            BP.BP.some_mm_inj(El.Term.spine(xs, v2), t2,
              Equal.trans(Maybe<Maybe<Bk.Term>>, Some{Some{El.Term.spine(xs, v2)}}, El.Eval.walk(v2, [], xs), Some{Some{t2}},
                Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.walk(v2, [], xs), Some{Some{El.Term.spine(xs, v2)}},
                  BP.BP.walk_plain_leaf(v2, xs)(T1B.inline_ref_plain(ds, env, rk, he1))), hcw_inl)),
            T1P.T1P.inline_ref_sound(ds, env, rk, he2)))
    case Bk.Term.Var{i}: T1B.call_inl.same(ds, t, Bk.Term.Var{i}, xs, t2, hv_ds, hcw_eq, hcw_inl)
    case Bk.Term.Ann{a, T}: T1B.call_inl.same(ds, t, Bk.Term.Ann{a, T}, xs, t2, hv_ds, hcw_eq, hcw_inl)
    case Bk.Term.Let{q, a, f}: T1B.call_inl.same(ds, t, Bk.Term.Let{q, a, f}, xs, t2, hv_ds, hcw_eq, hcw_inl)
    case Bk.Term.Typ{q}: T1B.call_inl.same(ds, t, Bk.Term.Typ{q}, xs, t2, hv_ds, hcw_eq, hcw_inl)
    case Bk.Term.Min{a, b}: T1B.call_inl.same(ds, t, Bk.Term.Min{a, b}, xs, t2, hv_ds, hcw_eq, hcw_inl)
    case Bk.Term.All{q, A, B}: T1B.call_inl.same(ds, t, Bk.Term.All{q, A, B}, xs, t2, hv_ds, hcw_eq, hcw_inl)
    case Bk.Term.Lam{q, f}: T1B.call_inl.same(ds, t, Bk.Term.Lam{q, f}, xs, t2, hv_ds, hcw_eq, hcw_inl)
    case Bk.Term.App{q, f, x}: T1B.call_inl.same(ds, t, Bk.Term.App{q, f, x}, xs, t2, hv_ds, hcw_eq, hcw_inl)
    case Bk.Term.Sig{q, A, B}: T1B.call_inl.same(ds, t, Bk.Term.Sig{q, A, B}, xs, t2, hv_ds, hcw_eq, hcw_inl)
    case Bk.Term.Tup{q, a, b}: T1B.call_inl.same(ds, t, Bk.Term.Tup{q, a, b}, xs, t2, hv_ds, hcw_eq, hcw_inl)
    case Bk.Term.Prj{h}: T1B.call_inl.same(ds, t, Bk.Term.Prj{h}, xs, t2, hv_ds, hcw_eq, hcw_inl)
    case Bk.Term.Enu{ks}: T1B.call_inl.same(ds, t, Bk.Term.Enu{ks}, xs, t2, hv_ds, hcw_eq, hcw_inl)
    case Bk.Term.Lab{k}: T1B.call_inl.same(ds, t, Bk.Term.Lab{k}, xs, t2, hv_ds, hcw_eq, hcw_inl)
    case Bk.Term.Mat{k, h, m}: T1B.call_inl.same(ds, t, Bk.Term.Mat{k, h, m}, xs, t2, hv_ds, hcw_eq, hcw_inl)
    case Bk.Term.Efq{}: T1B.call_inl.same(ds, t, Bk.Term.Efq{}, xs, t2, hv_ds, hcw_eq, hcw_inl)
    case Bk.Term.Eql{a, b, T}: T1B.call_inl.same(ds, t, Bk.Term.Eql{a, b, T}, xs, t2, hv_ds, hcw_eq, hcw_inl)
    case Bk.Term.Rfl{}: T1B.call_inl.same(ds, t, Bk.Term.Rfl{}, xs, t2, hv_ds, hcw_eq, hcw_inl)
    case Bk.Term.Rwt{e, P, f}: T1B.call_inl.same(ds, t, Bk.Term.Rwt{e, P, f}, xs, t2, hv_ds, hcw_eq, hcw_inl)

def T1B.call_inl.def(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +t: Bk.Term, +xs: List<&2, El.Arg>, +t2: Bk.Term,
  m: Maybe<Bk.Def>,
  hv_ds: {El.Eval.vals(ds, t, True{}) == True{} : Bool},
  hcw_eq: {El.Eval.callWalk(ds, t) == El.Eval.callWalk.def(m, xs) : Maybe<Maybe<Bk.Term>>},
  hcw_inl: {El.Eval.callWalk.def(T1B.map_def_inline(env, m), xs) == Some{Some{t2}} : Maybe<Maybe<Bk.Term>>}
) -> BP.BP.CallSim(ds, t, t2):
  match m:
    case None{}:
      Empty.absurd(BP.BP.CallSim(ds, t, t2), (%hcw_inl : BP.BP.is_none_mm(_); Unit{}))
    case Some{Bk.Def{_, _, +v, _}}:
      T1B.call_inl.term(ds, env, henv, t, v, xs, t2, hv_ds, hcw_eq, hcw_inl)

def T1B.call_inl.head(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +t: Bk.Term, h: Bk.Term, +xs: List<&2, El.Arg>, +t2: Bk.Term,
  hv_ds: {El.Eval.vals(ds, t, True{}) == True{} : Bool},
  hh: {El.Term.head(t) == h : Bk.Term},
  hxs: {El.Term.args(t, []) == xs : List<&2, El.Arg>},
  hcw_inl: {El.Eval.callWalk.head(T1B.book_inline(env, ds), h, xs) == Some{Some{t2}} : Maybe<Maybe<Bk.Term>>}
) -> BP.BP.CallSim(ds, t, t2):
  match h:
    case Bk.Term.Ref{+k}:
      T1B.call_inl.def(ds, env, henv, t, xs, t2, El.Book.get(ds, k), hv_ds,
        BP.BP.call_opt.mk_cw_eq(ds, t, Bk.Term.Ref{k}, xs, hh, hxs),
        Equal.trans(Maybe<Maybe<Bk.Term>>,
          El.Eval.callWalk.def(T1B.map_def_inline(env, El.Book.get(ds, k)), xs),
          El.Eval.callWalk.def(El.Book.get(T1B.book_inline(env, ds), k), xs),
          Some{Some{t2}},
          Equal.cong(Maybe<Bk.Def>, Maybe<Maybe<Bk.Term>>, dm => El.Eval.callWalk.def(dm, xs),
            T1B.map_def_inline(env, El.Book.get(ds, k)), El.Book.get(T1B.book_inline(env, ds), k),
            Equal.sym(Maybe<Bk.Def>, El.Book.get(T1B.book_inline(env, ds), k), T1B.map_def_inline(env, El.Book.get(ds, k)),
              T1B.book_get_inline(env, ds, k))),
          hcw_inl))
    case Bk.Term.Var{_}: Empty.absurd(BP.BP.CallSim(ds, t, t2), (%hcw_inl : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Ann{_, _}: Empty.absurd(BP.BP.CallSim(ds, t, t2), (%hcw_inl : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Let{_, _, _}: Empty.absurd(BP.BP.CallSim(ds, t, t2), (%hcw_inl : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Typ{_}: Empty.absurd(BP.BP.CallSim(ds, t, t2), (%hcw_inl : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Min{_, _}: Empty.absurd(BP.BP.CallSim(ds, t, t2), (%hcw_inl : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.All{_, _, _}: Empty.absurd(BP.BP.CallSim(ds, t, t2), (%hcw_inl : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Lam{_, _}: Empty.absurd(BP.BP.CallSim(ds, t, t2), (%hcw_inl : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.App{_, _, _}: Empty.absurd(BP.BP.CallSim(ds, t, t2), (%hcw_inl : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Sig{_, _, _}: Empty.absurd(BP.BP.CallSim(ds, t, t2), (%hcw_inl : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Tup{_, _, _}: Empty.absurd(BP.BP.CallSim(ds, t, t2), (%hcw_inl : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Prj{_}: Empty.absurd(BP.BP.CallSim(ds, t, t2), (%hcw_inl : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Enu{_}: Empty.absurd(BP.BP.CallSim(ds, t, t2), (%hcw_inl : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Lab{_}: Empty.absurd(BP.BP.CallSim(ds, t, t2), (%hcw_inl : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Mat{_, _, _}: Empty.absurd(BP.BP.CallSim(ds, t, t2), (%hcw_inl : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Efq{}: Empty.absurd(BP.BP.CallSim(ds, t, t2), (%hcw_inl : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Eql{_, _, _}: Empty.absurd(BP.BP.CallSim(ds, t, t2), (%hcw_inl : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Rfl{}: Empty.absurd(BP.BP.CallSim(ds, t, t2), (%hcw_inl : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Rwt{_, _, _}: Empty.absurd(BP.BP.CallSim(ds, t, t2), (%hcw_inl : BP.BP.is_none_mm(_); Unit{}))

def T1B.call_inl_sim.of(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +t: Bk.Term, +t2: Bk.Term,
  pr: Sigma<{El.Eval.vals(T1B.book_inline(env, ds), t, True{}) == True{} : Bool},
           _ => {El.Eval.callWalk(T1B.book_inline(env, ds), t) == Some{Some{t2}} : Maybe<Maybe<Bk.Term>>}>
) -> BP.BP.CallSim(ds, t, t2):
  match pr:
    case Tuple{hv_inl, hcw_inl}:
      T1B.dup_env_ok(ds, env, henv, BP.BP.CallSim(ds, t, t2))(
        he1 => he2 =>
          T1B.call_inl.head(ds, env, he2, t, El.Term.head(t), El.Term.args(t, []), t2,
            T1B.vals_inl_to_ds(ds, env, he1, t, True{}, hv_inl), {==}, {==}, hcw_inl))

def T1B.call_inl_sim(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +t: Bk.Term, +t2: Bk.Term,
  h: {El.Eval.call(T1B.book_inline(env, ds), t) == Some{t2} : Maybe<Bk.Term>}
) -> BP.BP.CallSim(ds, t, t2):
  T1B.call_inl_sim.of(ds, env, henv, t, t2,
    BP.BP.call_if_some(El.Eval.vals(T1B.book_inline(env, ds), t, True{}),
      El.Eval.callWalk(T1B.book_inline(env, ds), t), t2, h))

def T1B.call_inl_sim_at(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +app_t: Bk.Term, +t2: Bk.Term,
  hstep: @+u: Bk.Term -> {El.Eval.call(ds, app_t) == Some{u} : Maybe<Bk.Term>} ->
    {El.Eval.step(ds, app_t) == Some{u} : Maybe<Bk.Term>},
  hr: {El.Eval.call(T1B.book_inline(env, ds), app_t) == Some{t2} : Maybe<Bk.Term>}
) -> Sigma<Nat, m => {El.Eval.steps(1n+m, ds, app_t) == Some{t2} : Maybe<Bk.Term>}>:
  BP.BP.call_to_step_sim(ds, app_t, t2, hstep, T1B.call_inl_sim(ds, env, henv, app_t, t2, hr))

def T1B.redex_inl_prj(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +q: Bk.Quan, +h: Bk.Term, x: Bk.Term, +t2: Bk.Term,
  hstep_redex: @+u: Bk.Term -> {El.Eval.redex(ds, q, Bk.Term.Prj{h}, x) == Some{u} : Maybe<Bk.Term>} ->
    {El.Eval.step(ds, Bk.Term.App{q, Bk.Term.Prj{h}, x}) == Some{u} : Maybe<Bk.Term>},
  hr: {El.Eval.redex(T1B.book_inline(env, ds), q, Bk.Term.Prj{h}, x) == Some{t2} : Maybe<Bk.Term>}
) -> Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.App{q, Bk.Term.Prj{h}, x}) == Some{t2} : Maybe<Bk.Term>}>:
  match x:
    case Bk.Term.Tup{_, _, _}: Tuple{0n, hstep_redex(t2, hr)}
    case Bk.Term.Var{i}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Var{i}}, t2, hstep_redex, hr)
    case Bk.Term.Ref{k}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Ref{k}}, t2, hstep_redex, hr)
    case Bk.Term.Ann{a, T}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Ann{a, T}}, t2, hstep_redex, hr)
    case Bk.Term.Let{ql, v, g}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Let{ql, v, g}}, t2, hstep_redex, hr)
    case Bk.Term.Typ{qt}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Typ{qt}}, t2, hstep_redex, hr)
    case Bk.Term.Min{a, b}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Min{a, b}}, t2, hstep_redex, hr)
    case Bk.Term.All{qa, A, B}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.All{qa, A, B}}, t2, hstep_redex, hr)
    case Bk.Term.Lam{ql, g}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Lam{ql, g}}, t2, hstep_redex, hr)
    case Bk.Term.App{qa, g, y}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.App{qa, g, y}}, t2, hstep_redex, hr)
    case Bk.Term.Sig{qs, A, B}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Sig{qs, A, B}}, t2, hstep_redex, hr)
    case Bk.Term.Prj{g}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Prj{g}}, t2, hstep_redex, hr)
    case Bk.Term.Enu{ks}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Enu{ks}}, t2, hstep_redex, hr)
    case Bk.Term.Lab{k}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Lab{k}}, t2, hstep_redex, hr)
    case Bk.Term.Mat{k, g, m}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Mat{k, g, m}}, t2, hstep_redex, hr)
    case Bk.Term.Efq{}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Efq{}}, t2, hstep_redex, hr)
    case Bk.Term.Eql{a, b, T}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Eql{a, b, T}}, t2, hstep_redex, hr)
    case Bk.Term.Rfl{}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Rfl{}}, t2, hstep_redex, hr)
    case Bk.Term.Rwt{e, P, g}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Rwt{e, P, g}}, t2, hstep_redex, hr)

def T1B.redex_inl_mat(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +q: Bk.Quan, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, x: Bk.Term, +t2: Bk.Term,
  hstep_redex: @+u: Bk.Term -> {El.Eval.redex(ds, q, Bk.Term.Mat{k, h, m}, x) == Some{u} : Maybe<Bk.Term>} ->
    {El.Eval.step(ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, x}) == Some{u} : Maybe<Bk.Term>},
  hr: {El.Eval.redex(T1B.book_inline(env, ds), q, Bk.Term.Mat{k, h, m}, x) == Some{t2} : Maybe<Bk.Term>}
) -> Sigma<Nat, n => {El.Eval.steps(1n+n, ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, x}) == Some{t2} : Maybe<Bk.Term>}>:
  match x:
    case Bk.Term.Lab{_}: Tuple{0n, hstep_redex(t2, hr)}
    case Bk.Term.Var{i}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Var{i}}, t2, hstep_redex, hr)
    case Bk.Term.Ref{r}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Ref{r}}, t2, hstep_redex, hr)
    case Bk.Term.Ann{a, T}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Ann{a, T}}, t2, hstep_redex, hr)
    case Bk.Term.Let{ql, v, g}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Let{ql, v, g}}, t2, hstep_redex, hr)
    case Bk.Term.Typ{qt}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Typ{qt}}, t2, hstep_redex, hr)
    case Bk.Term.Min{a, b}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Min{a, b}}, t2, hstep_redex, hr)
    case Bk.Term.All{qa, A, B}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.All{qa, A, B}}, t2, hstep_redex, hr)
    case Bk.Term.Lam{ql, g}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lam{ql, g}}, t2, hstep_redex, hr)
    case Bk.Term.App{qa, g, y}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.App{qa, g, y}}, t2, hstep_redex, hr)
    case Bk.Term.Sig{qs, A, B}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Sig{qs, A, B}}, t2, hstep_redex, hr)
    case Bk.Term.Tup{qt, a, b}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Tup{qt, a, b}}, t2, hstep_redex, hr)
    case Bk.Term.Prj{g}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Prj{g}}, t2, hstep_redex, hr)
    case Bk.Term.Enu{ks}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Enu{ks}}, t2, hstep_redex, hr)
    case Bk.Term.Mat{k2, g, m2}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Mat{k2, g, m2}}, t2, hstep_redex, hr)
    case Bk.Term.Efq{}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Efq{}}, t2, hstep_redex, hr)
    case Bk.Term.Eql{a, b, T}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Eql{a, b, T}}, t2, hstep_redex, hr)
    case Bk.Term.Rfl{}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Rfl{}}, t2, hstep_redex, hr)
    case Bk.Term.Rwt{e, P, g}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Rwt{e, P, g}}, t2, hstep_redex, hr)

def T1B.redex_inl_sim(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +q: Bk.Quan, f: Bk.Term, +x: Bk.Term, +t2: Bk.Term,
  hstep_redex: @+u: Bk.Term -> {El.Eval.redex(ds, q, f, x) == Some{u} : Maybe<Bk.Term>} ->
    {El.Eval.step(ds, Bk.Term.App{q, f, x}) == Some{u} : Maybe<Bk.Term>},
  hr: {El.Eval.redex(T1B.book_inline(env, ds), q, f, x) == Some{t2} : Maybe<Bk.Term>}
) -> Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.App{q, f, x}) == Some{t2} : Maybe<Bk.Term>}>:
  match f:
    case Bk.Term.Lam{_, _}: Tuple{0n, hstep_redex(t2, hr)}
    case Bk.Term.Prj{h}: T1B.redex_inl_prj(ds, env, henv, q, h, x, t2, hstep_redex, hr)
    case Bk.Term.Mat{k, h, m}: T1B.redex_inl_mat(ds, env, henv, q, k, h, m, x, t2, hstep_redex, hr)
    case Bk.Term.Ref{k}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Ref{k}, x}, t2, hstep_redex, hr)
    case Bk.Term.App{q0, f0, x0}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.App{q0, f0, x0}, x}, t2, hstep_redex, hr)
    case Bk.Term.Var{i}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Var{i}, x}, t2, hstep_redex, hr)
    case Bk.Term.Ann{a, T}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Ann{a, T}, x}, t2, hstep_redex, hr)
    case Bk.Term.Let{ql, v, g}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Let{ql, v, g}, x}, t2, hstep_redex, hr)
    case Bk.Term.Typ{qt}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Typ{qt}, x}, t2, hstep_redex, hr)
    case Bk.Term.Min{a, b}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Min{a, b}, x}, t2, hstep_redex, hr)
    case Bk.Term.All{qa, A, B}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.All{qa, A, B}, x}, t2, hstep_redex, hr)
    case Bk.Term.Sig{qs, A, B}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Sig{qs, A, B}, x}, t2, hstep_redex, hr)
    case Bk.Term.Tup{qt, a, b}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Tup{qt, a, b}, x}, t2, hstep_redex, hr)
    case Bk.Term.Enu{ks}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Enu{ks}, x}, t2, hstep_redex, hr)
    case Bk.Term.Lab{k}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Lab{k}, x}, t2, hstep_redex, hr)
    case Bk.Term.Efq{}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Efq{}, x}, t2, hstep_redex, hr)
    case Bk.Term.Eql{a, b, T}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Eql{a, b, T}, x}, t2, hstep_redex, hr)
    case Bk.Term.Rfl{}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Rfl{}, x}, t2, hstep_redex, hr)
    case Bk.Term.Rwt{e, P, g}: T1B.call_inl_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Rwt{e, P, g}, x}, t2, hstep_redex, hr)

def T1B.step_inl.app(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +t2: Bk.Term,
  sf: Maybe<Bk.Term>, vf: Bool, live: Bool, sx: Maybe<Bk.Term>, vx: Bool,
  hsf: {El.Eval.step(T1B.book_inline(env, ds), f) == sf : Maybe<Bk.Term>},
  hvf: {El.Eval.vals(T1B.book_inline(env, ds), f, False{}) == vf : Bool},
  hlq: {El.Quan.live(q) == live : Bool},
  hsx: {El.Eval.step(T1B.book_inline(env, ds), x) == sx : Maybe<Bk.Term>},
  hvx: {El.Eval.vals(T1B.book_inline(env, ds), x, False{}) == vx : Bool},
  ihf: @+f2: Bk.Term -> T1P.T1P.InlineEnvOk(ds, env) -> {El.Eval.step(T1B.book_inline(env, ds), f) == Some{f2} : Maybe<Bk.Term>} ->
    Sigma<Nat, m => {El.Eval.steps(1n+m, ds, f) == Some{f2} : Maybe<Bk.Term>}>,
  ihx: @+x2: Bk.Term -> T1P.T1P.InlineEnvOk(ds, env) -> {El.Eval.step(T1B.book_inline(env, ds), x) == Some{x2} : Maybe<Bk.Term>} ->
    Sigma<Nat, m => {El.Eval.steps(1n+m, ds, x) == Some{x2} : Maybe<Bk.Term>}>,
  h: {El.Eval.step.app(q, f, x, sf, vf, live, sx, vx, El.Eval.redex(T1B.book_inline(env, ds), q, f, x)) == Some{t2} : Maybe<Bk.Term>}
) -> Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.App{q, f, x}) == Some{t2} : Maybe<Bk.Term>}>:
  match sf vf live sx vx:
    case Some{+f2} _ _ _ _:
      BP.BP.lift_step_sim(ds, BP.BP.Ctx.spine{[El.Arg{q, x}]}, Unit{}, f, f2, t2,
        BP.BP.some1_inj(Bk.Term, Bk.Term.App{q, f2, x}, t2, h), ihf(f2, henv, hsf))
    case None{} False{} _ _ _:
      Empty.absurd(Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.App{q, f, x}) == Some{t2} : Maybe<Bk.Term>}>,
        (%h : OPr.SP.is_none_1(_); Unit{}))
    case None{} True{} False{} _ _:
      T1B.dup_env_ok(ds, env, henv, Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.App{q, f, x}) == Some{t2} : Maybe<Bk.Term>}>)(
        he1 => he2 =>
          +hvf_ds = T1B.vals_inl_to_ds(ds, env, he1, f, False{}, hvf)
          T1B.redex_inl_sim(ds, env, he2, q, f, x, t2,
            +u => hr => BP.BP.step_app_redex_dead(ds, q, f, x, u, hvf_ds, hlq, hr), h))
    case None{} True{} True{} Some{+x2} _:
      T1B.dup_env_ok(ds, env, henv, Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.App{q, f, x}) == Some{t2} : Maybe<Bk.Term>}>)(
        he1 => he2 =>
          BP.BP.dup_eq(Bool, El.Eval.vals(ds, f, False{}), True{},
            T1B.vals_inl_to_ds(ds, env, he1, f, False{}, hvf),
            Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.App{q, f, x}) == Some{t2} : Maybe<Bk.Term>}>)(
            hvf1 => hvf2 =>
              BP.BP.lift_step_sim(ds, BP.BP.Ctx.app_x{q, f}, Tuple{BP.BP.val_no_step(ds, f)(hvf1), Tuple{hvf2, hlq}}, x, x2, t2,
                BP.BP.some1_inj(Bk.Term, Bk.Term.App{q, f, x2}, t2, h), ihx(x2, he2, hsx))))
    case None{} True{} True{} None{} True{}:
      T1B.dup_env_ok(ds, env, henv, Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.App{q, f, x}) == Some{t2} : Maybe<Bk.Term>}>)(
        he1 => he23 =>
          T1B.dup_env_ok(ds, env, he23, Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.App{q, f, x}) == Some{t2} : Maybe<Bk.Term>}>)(
            he2 => he3 =>
              +hvf_ds = T1B.vals_inl_to_ds(ds, env, he1, f, False{}, hvf)
              +hvx_ds = T1B.vals_inl_to_ds(ds, env, he2, x, False{}, hvx)
              T1B.redex_inl_sim(ds, env, he3, q, f, x, t2,
                +u => hr => BP.BP.step_app_redex_live(ds, q, f, x, u, hvf_ds, hlq, hvx_ds, hr), h)))
    case None{} True{} True{} None{} False{}:
      Empty.absurd(Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.App{q, f, x}) == Some{t2} : Maybe<Bk.Term>}>,
        (%h : OPr.SP.is_none_1(_); Unit{}))

def T1B.step_inl.let(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +q: Bk.Quan, +v: Bk.Term, +f: Bk.Term, +t2: Bk.Term,
  live: Bool, sv: Maybe<Bk.Term>, vv: Bool,
  hlq: {El.Quan.live(q) == live : Bool},
  hsv: {El.Eval.step(T1B.book_inline(env, ds), v) == sv : Maybe<Bk.Term>},
  hvv: {El.Eval.vals(T1B.book_inline(env, ds), v, False{}) == vv : Bool},
  ihv: @+v2: Bk.Term -> T1P.T1P.InlineEnvOk(ds, env) -> {El.Eval.step(T1B.book_inline(env, ds), v) == Some{v2} : Maybe<Bk.Term>} ->
    Sigma<Nat, m => {El.Eval.steps(1n+m, ds, v) == Some{v2} : Maybe<Bk.Term>}>,
  h: {El.Eval.step.let(q, v, f, live, sv, vv, El.Quan.fits(q, v)) == Some{t2} : Maybe<Bk.Term>}
) -> Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Let{q, v, f}) == Some{t2} : Maybe<Bk.Term>}>:
  match live sv vv:
    case False{} _ _:
      Tuple{0n,
        (%Equal.sym(Bool, El.Quan.live(q), False{}, hlq) :
          {El.Eval.step.let(q, v, f, _, El.Eval.step(ds, v), El.Eval.vals(ds, v, False{}), El.Quan.fits(q, v)) == Some{t2} : Maybe<Bk.Term>};
          h)}
    case True{} Some{+v2} _:
      BP.BP.lift_step_sim(ds, BP.BP.Ctx.let_v{q, f}, hlq, v, v2, t2,
        BP.BP.some1_inj(Bk.Term, Bk.Term.Let{q, v2, f}, t2, h), ihv(v2, henv, hsv))
    case True{} None{} True{}:
      BP.BP.dup_eq(Bool, El.Eval.vals(ds, v, False{}), True{},
        T1B.vals_inl_to_ds(ds, env, henv, v, False{}, hvv),
        Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Let{q, v, f}) == Some{t2} : Maybe<Bk.Term>}>)(
        hvv1 => hvv2 =>
          Tuple{0n,
            (%Equal.sym(Bool, El.Quan.live(q), True{}, hlq) :
              {El.Eval.step.let(q, v, f, _, El.Eval.step(ds, v), El.Eval.vals(ds, v, False{}), El.Quan.fits(q, v)) == Some{t2} : Maybe<Bk.Term>};
              %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, v), None{}, BP.BP.val_no_step(ds, v)(hvv1)) :
                {El.Eval.step.let(q, v, f, True{}, _, El.Eval.vals(ds, v, False{}), El.Quan.fits(q, v)) == Some{t2} : Maybe<Bk.Term>};
              %Equal.sym(Bool, El.Eval.vals(ds, v, False{}), True{}, hvv2) :
                {El.Eval.step.let(q, v, f, True{}, None{}, _, El.Quan.fits(q, v)) == Some{t2} : Maybe<Bk.Term>};
              h)})
    case True{} None{} False{}:
      Empty.absurd(Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Let{q, v, f}) == Some{t2} : Maybe<Bk.Term>}>,
        (%h : OPr.SP.is_none_1(_); Unit{}))

def T1B.step_inl.tup(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +t2: Bk.Term,
  live: Bool, sa: Maybe<Bk.Term>, va: Bool, sb: Maybe<Bk.Term>,
  hlq: {El.Quan.live(q) == live : Bool},
  hsa: {El.Eval.step(T1B.book_inline(env, ds), a) == sa : Maybe<Bk.Term>},
  hva: {El.Eval.vals(T1B.book_inline(env, ds), a, False{}) == va : Bool},
  hsb: {El.Eval.step(T1B.book_inline(env, ds), b) == sb : Maybe<Bk.Term>},
  iha: @+a2: Bk.Term -> T1P.T1P.InlineEnvOk(ds, env) -> {El.Eval.step(T1B.book_inline(env, ds), a) == Some{a2} : Maybe<Bk.Term>} ->
    Sigma<Nat, m => {El.Eval.steps(1n+m, ds, a) == Some{a2} : Maybe<Bk.Term>}>,
  ihb: @+b2: Bk.Term -> T1P.T1P.InlineEnvOk(ds, env) -> {El.Eval.step(T1B.book_inline(env, ds), b) == Some{b2} : Maybe<Bk.Term>} ->
    Sigma<Nat, m => {El.Eval.steps(1n+m, ds, b) == Some{b2} : Maybe<Bk.Term>}>,
  h: {El.Eval.step.tup(q, a, b, live, sa, va, sb) == Some{t2} : Maybe<Bk.Term>}
) -> Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Tup{q, a, b}) == Some{t2} : Maybe<Bk.Term>}>:
  match live sa va sb:
    case False{} _ _ Some{+b2}:
      BP.BP.lift_step_sim(ds, BP.BP.Ctx.tup_b{q, a}, Inl{hlq}, b, b2, t2,
        BP.BP.some1_inj(Bk.Term, Bk.Term.Tup{q, a, b2}, t2, h), ihb(b2, henv, hsb))
    case False{} _ _ None{}:
      Empty.absurd(Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Tup{q, a, b}) == Some{t2} : Maybe<Bk.Term>}>,
        (%h : OPr.SP.is_none_1(_); Unit{}))
    case True{} Some{+a2} _ _:
      BP.BP.lift_step_sim(ds, BP.BP.Ctx.tup_a{q, b}, hlq, a, a2, t2,
        BP.BP.some1_inj(Bk.Term, Bk.Term.Tup{q, a2, b}, t2, h), iha(a2, henv, hsa))
    case True{} None{} True{} Some{+b2}:
      T1B.dup_env_ok(ds, env, henv, Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Tup{q, a, b}) == Some{t2} : Maybe<Bk.Term>}>)(
        he1 => he2 =>
          BP.BP.dup_eq(Bool, El.Eval.vals(ds, a, False{}), True{},
            T1B.vals_inl_to_ds(ds, env, he1, a, False{}, hva),
            Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Tup{q, a, b}) == Some{t2} : Maybe<Bk.Term>}>)(
            hva1 => hva2 =>
              BP.BP.lift_step_sim(ds, BP.BP.Ctx.tup_b{q, a}, Inr{Tuple{BP.BP.val_no_step(ds, a)(hva1), hva2}}, b, b2, t2,
                BP.BP.some1_inj(Bk.Term, Bk.Term.Tup{q, a, b2}, t2, h), ihb(b2, he2, hsb))))
    case True{} None{} True{} None{}:
      Empty.absurd(Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Tup{q, a, b}) == Some{t2} : Maybe<Bk.Term>}>,
        (%h : OPr.SP.is_none_1(_); Unit{}))
    case True{} None{} False{} _:
      Empty.absurd(Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Tup{q, a, b}) == Some{t2} : Maybe<Bk.Term>}>,
        (%h : OPr.SP.is_none_1(_); Unit{}))

def T1B.step_inl.rwt(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +e: Bk.Term, +P: Bk.Term, +f: Bk.Term, +t2: Bk.Term,
  se: Maybe<Bk.Term>, ve: Bool,
  hse: {El.Eval.step(T1B.book_inline(env, ds), e) == se : Maybe<Bk.Term>},
  hve: {El.Eval.vals(T1B.book_inline(env, ds), e, False{}) == ve : Bool},
  ihe: @+e2: Bk.Term -> T1P.T1P.InlineEnvOk(ds, env) -> {El.Eval.step(T1B.book_inline(env, ds), e) == Some{e2} : Maybe<Bk.Term>} ->
    Sigma<Nat, m => {El.Eval.steps(1n+m, ds, e) == Some{e2} : Maybe<Bk.Term>}>,
  h: {El.Eval.step.rwt(e, P, f, se, ve) == Some{t2} : Maybe<Bk.Term>}
) -> Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Rwt{e, P, f}) == Some{t2} : Maybe<Bk.Term>}>:
  match se ve:
    case Some{+e2} _:
      BP.BP.lift_step_sim(ds, BP.BP.Ctx.rwt_e{P, f}, Unit{}, e, e2, t2,
        BP.BP.some1_inj(Bk.Term, Bk.Term.Rwt{e2, P, f}, t2, h), ihe(e2, henv, hse))
    case None{} True{}:
      BP.BP.dup_eq(Bool, El.Eval.vals(ds, e, False{}), True{},
        T1B.vals_inl_to_ds(ds, env, henv, e, False{}, hve),
        Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Rwt{e, P, f}) == Some{t2} : Maybe<Bk.Term>}>)(
        hve1 => hve2 =>
          Tuple{0n,
            (%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, e), None{}, BP.BP.val_no_step(ds, e)(hve1)) :
              {El.Eval.step.rwt(e, P, f, _, El.Eval.vals(ds, e, False{})) == Some{t2} : Maybe<Bk.Term>};
              %Equal.sym(Bool, El.Eval.vals(ds, e, False{}), True{}, hve2) :
                {El.Eval.step.rwt(e, P, f, None{}, _) == Some{t2} : Maybe<Bk.Term>};
              h)})
    case None{} False{}:
      Empty.absurd(Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Rwt{e, P, f}) == Some{t2} : Maybe<Bk.Term>}>,
        (%h : OPr.SP.is_none_1(_); Unit{}))

def T1B.step_inl.min(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +a: Bk.Term, +b: Bk.Term, +t2: Bk.Term,
  sa: Maybe<Bk.Term>, va: Bool, sb: Maybe<Bk.Term>, vb: Bool,
  hsa: {El.Eval.step(T1B.book_inline(env, ds), a) == sa : Maybe<Bk.Term>},
  hva: {El.Eval.vals(T1B.book_inline(env, ds), a, False{}) == va : Bool},
  hsb: {El.Eval.step(T1B.book_inline(env, ds), b) == sb : Maybe<Bk.Term>},
  hvb: {El.Eval.vals(T1B.book_inline(env, ds), b, False{}) == vb : Bool},
  iha: @+a2: Bk.Term -> T1P.T1P.InlineEnvOk(ds, env) -> {El.Eval.step(T1B.book_inline(env, ds), a) == Some{a2} : Maybe<Bk.Term>} ->
    Sigma<Nat, m => {El.Eval.steps(1n+m, ds, a) == Some{a2} : Maybe<Bk.Term>}>,
  ihb: @+b2: Bk.Term -> T1P.T1P.InlineEnvOk(ds, env) -> {El.Eval.step(T1B.book_inline(env, ds), b) == Some{b2} : Maybe<Bk.Term>} ->
    Sigma<Nat, m => {El.Eval.steps(1n+m, ds, b) == Some{b2} : Maybe<Bk.Term>}>,
  h: {El.Eval.step.min(a, b, sa, va, sb, vb, El.Eval.meet(a, b)) == Some{t2} : Maybe<Bk.Term>}
) -> Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Min{a, b}) == Some{t2} : Maybe<Bk.Term>}>:
  match sa va sb vb:
    case Some{+a2} _ _ _:
      BP.BP.lift_step_sim(ds, BP.BP.Ctx.min_a{b}, Unit{}, a, a2, t2,
        BP.BP.some1_inj(Bk.Term, Bk.Term.Min{a2, b}, t2, h), iha(a2, henv, hsa))
    case None{} False{} _ _:
      Empty.absurd(Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Min{a, b}) == Some{t2} : Maybe<Bk.Term>}>,
        (%h : OPr.SP.is_none_1(_); Unit{}))
    case None{} True{} Some{+b2} _:
      T1B.dup_env_ok(ds, env, henv, Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Min{a, b}) == Some{t2} : Maybe<Bk.Term>}>)(
        he1 => he2 =>
          BP.BP.dup_eq(Bool, El.Eval.vals(ds, a, False{}), True{},
            T1B.vals_inl_to_ds(ds, env, he1, a, False{}, hva),
            Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Min{a, b}) == Some{t2} : Maybe<Bk.Term>}>)(
            hva1 => hva2 =>
              BP.BP.lift_step_sim(ds, BP.BP.Ctx.min_b{a}, Tuple{BP.BP.val_no_step(ds, a)(hva1), hva2}, b, b2, t2,
                BP.BP.some1_inj(Bk.Term, Bk.Term.Min{a, b2}, t2, h), ihb(b2, he2, hsb))))
    case None{} True{} None{} True{}:
      T1B.dup_env_ok(ds, env, henv, Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Min{a, b}) == Some{t2} : Maybe<Bk.Term>}>)(
        he1 => he2 =>
          BP.BP.dup_eq(Bool, El.Eval.vals(ds, a, False{}), True{},
            T1B.vals_inl_to_ds(ds, env, he1, a, False{}, hva),
            Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Min{a, b}) == Some{t2} : Maybe<Bk.Term>}>)(
            hva1 => hva2 =>
              BP.BP.dup_eq(Bool, El.Eval.vals(ds, b, False{}), True{},
                T1B.vals_inl_to_ds(ds, env, he2, b, False{}, hvb),
                Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Min{a, b}) == Some{t2} : Maybe<Bk.Term>}>)(
                hvb1 => hvb2 =>
                  Tuple{0n,
                    (%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, BP.BP.val_no_step(ds, a)(hva1)) :
                      {El.Eval.step.min(a, b, _, El.Eval.vals(ds, a, False{}), El.Eval.step(ds, b), El.Eval.vals(ds, b, False{}), El.Eval.meet(a, b)) == Some{t2} : Maybe<Bk.Term>};
                      %Equal.sym(Bool, El.Eval.vals(ds, a, False{}), True{}, hva2) :
                        {El.Eval.step.min(a, b, None{}, _, El.Eval.step(ds, b), El.Eval.vals(ds, b, False{}), El.Eval.meet(a, b)) == Some{t2} : Maybe<Bk.Term>};
                      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, b), None{}, BP.BP.val_no_step(ds, b)(hvb1)) :
                        {El.Eval.step.min(a, b, None{}, True{}, _, El.Eval.vals(ds, b, False{}), El.Eval.meet(a, b)) == Some{t2} : Maybe<Bk.Term>};
                      %Equal.sym(Bool, El.Eval.vals(ds, b, False{}), True{}, hvb2) :
                        {El.Eval.step.min(a, b, None{}, True{}, None{}, _, El.Eval.meet(a, b)) == Some{t2} : Maybe<Bk.Term>};
                      h)})))
    case None{} True{} None{} False{}:
      Empty.absurd(Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Min{a, b}) == Some{t2} : Maybe<Bk.Term>}>,
        (%h : OPr.SP.is_none_1(_); Unit{}))

def T1B.step_inl_sim(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, t: Bk.Term, +t2: Bk.Term,
  henv: T1P.T1P.InlineEnvOk(ds, env)
) -> {El.Eval.step(T1B.book_inline(env, ds), t) == Some{t2} : Maybe<Bk.Term>} ->
  Sigma<Nat, m => {El.Eval.steps(1n+m, ds, t) == Some{t2} : Maybe<Bk.Term>}>:
  match t:
    case Bk.Term.Ann{x, _}:
      h => Tuple{0n, h}
    case Bk.Term.Ref{+k}:
      h => BP.BP.call_to_step_sim(ds, Bk.Term.Ref{k}, t2, +u => hc => hc,
        T1B.call_inl_sim(ds, env, henv, Bk.Term.Ref{k}, t2, h))
    case Bk.Term.App{+q, +f, +x}:
      h => T1B.step_inl.app(ds, env, henv, q, f, x, t2,
        El.Eval.step(T1B.book_inline(env, ds), f),
        El.Eval.vals(T1B.book_inline(env, ds), f, False{}),
        El.Quan.live(q),
        El.Eval.step(T1B.book_inline(env, ds), x),
        El.Eval.vals(T1B.book_inline(env, ds), x, False{}),
        {==}, {==}, {==}, {==}, {==},
        +f2 => he => hf => T1B.step_inl_sim(ds, env, f, f2, he)(hf),
        +x2 => he => hx => T1B.step_inl_sim(ds, env, x, x2, he)(hx),
        h)
    case Bk.Term.Let{+q, +v, +f}:
      h => T1B.step_inl.let(ds, env, henv, q, v, f, t2,
        El.Quan.live(q),
        El.Eval.step(T1B.book_inline(env, ds), v),
        El.Eval.vals(T1B.book_inline(env, ds), v, False{}),
        {==}, {==}, {==},
        +v2 => he => hv => T1B.step_inl_sim(ds, env, v, v2, he)(hv),
        h)
    case Bk.Term.Tup{+q, +a, +b}:
      h => T1B.step_inl.tup(ds, env, henv, q, a, b, t2,
        El.Quan.live(q),
        El.Eval.step(T1B.book_inline(env, ds), a),
        El.Eval.vals(T1B.book_inline(env, ds), a, False{}),
        El.Eval.step(T1B.book_inline(env, ds), b),
        {==}, {==}, {==}, {==},
        +a2 => he => ha => T1B.step_inl_sim(ds, env, a, a2, he)(ha),
        +b2 => he => hb => T1B.step_inl_sim(ds, env, b, b2, he)(hb),
        h)
    case Bk.Term.Rwt{+e, +P, +f}:
      h => T1B.step_inl.rwt(ds, env, henv, e, P, f, t2,
        El.Eval.step(T1B.book_inline(env, ds), e),
        El.Eval.vals(T1B.book_inline(env, ds), e, False{}),
        {==}, {==},
        +e2 => he => hse => T1B.step_inl_sim(ds, env, e, e2, he)(hse),
        h)
    case Bk.Term.Min{+a, +b}:
      h => T1B.step_inl.min(ds, env, henv, a, b, t2,
        El.Eval.step(T1B.book_inline(env, ds), a),
        El.Eval.vals(T1B.book_inline(env, ds), a, False{}),
        El.Eval.step(T1B.book_inline(env, ds), b),
        El.Eval.vals(T1B.book_inline(env, ds), b, False{}),
        {==}, {==}, {==}, {==},
        +a2 => he => ha => T1B.step_inl_sim(ds, env, a, a2, he)(ha),
        +b2 => he => hb => T1B.step_inl_sim(ds, env, b, b2, he)(hb),
        h)
    case Bk.Term.Var{i}: h => Empty.absurd(Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Var{i}) == Some{t2} : Maybe<Bk.Term>}>, (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.Typ{q}: h => Empty.absurd(Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Typ{q}) == Some{t2} : Maybe<Bk.Term>}>, (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.All{q, A, B}: h => Empty.absurd(Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.All{q, A, B}) == Some{t2} : Maybe<Bk.Term>}>, (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.Lam{q, f}: h => Empty.absurd(Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Lam{q, f}) == Some{t2} : Maybe<Bk.Term>}>, (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.Sig{q, A, B}: h => Empty.absurd(Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Sig{q, A, B}) == Some{t2} : Maybe<Bk.Term>}>, (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.Prj{g}: h => Empty.absurd(Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Prj{g}) == Some{t2} : Maybe<Bk.Term>}>, (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.Enu{ks}: h => Empty.absurd(Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Enu{ks}) == Some{t2} : Maybe<Bk.Term>}>, (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.Lab{k}: h => Empty.absurd(Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Lab{k}) == Some{t2} : Maybe<Bk.Term>}>, (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.Mat{k, g, mm}: h => Empty.absurd(Sigma<Nat, n => {El.Eval.steps(1n+n, ds, Bk.Term.Mat{k, g, mm}) == Some{t2} : Maybe<Bk.Term>}>, (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.Efq{}: h => Empty.absurd(Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Efq{}) == Some{t2} : Maybe<Bk.Term>}>, (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.Eql{a, b, T}: h => Empty.absurd(Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Eql{a, b, T}) == Some{t2} : Maybe<Bk.Term>}>, (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.Rfl{}: h => Empty.absurd(Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Rfl{}) == Some{t2} : Maybe<Bk.Term>}>, (%h : OPr.SP.is_none_1(_); Unit{}))

def T1B.steps_inl.next(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +m: Nat, +t: Bk.Term, +v: Bk.Term,
  st: Maybe<Bk.Term>, hst: {El.Eval.step(T1B.book_inline(env, ds), t) == st : Maybe<Bk.Term>},
  ih: @+t1: Bk.Term -> T1P.T1P.InlineEnvOk(ds, env) ->
    {El.Eval.steps(m, T1B.book_inline(env, ds), t1) == Some{v} : Maybe<Bk.Term>} ->
    Sigma<Nat, n => {El.Eval.steps(n, ds, t1) == Some{v} : Maybe<Bk.Term>}>
) ->
  {El.Eval.run(m, T1B.book_inline(env, ds), El.Eval.step(T1B.book_inline(env, ds), t)) == Some{v} : Maybe<Bk.Term>} ->
  Sigma<Nat, n => {El.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>}>:
  match st:
    case None{}:
      h =>
        Empty.absurd(Sigma<Nat, n => {El.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>}>,
          (%BP.BP.run_none(m, T1B.book_inline(env, ds), v,
            Equal.trans(Maybe<Bk.Term>,
              El.Eval.run(m, T1B.book_inline(env, ds), None{}),
              El.Eval.run(m, T1B.book_inline(env, ds), El.Eval.step(T1B.book_inline(env, ds), t)),
              Some{v},
              Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, r => El.Eval.run(m, T1B.book_inline(env, ds), r),
                None{}, El.Eval.step(T1B.book_inline(env, ds), t),
                Equal.sym(Maybe<Bk.Term>, El.Eval.step(T1B.book_inline(env, ds), t), None{}, hst)), h)) : OPr.SP.is_none_1(_); Unit{}))
    case Some{+t1}:
      h =>
        T1B.dup_env_ok(ds, env, henv, Sigma<Nat, n => {El.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>}>)(
          he1 => he2 =>
            BP.BP.dup_eq(Maybe<Bk.Term>, El.Eval.step(T1B.book_inline(env, ds), t), Some{t1}, hst,
              Sigma<Nat, n => {El.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>}>)(
              hst1 => hst2 =>
                BP.BP.steps_opt.join(ds, t, t1, v,
                  T1B.step_inl_sim(ds, env, t, t1, he1)(hst1),
                  ih(t1, he2, Equal.trans(Maybe<Bk.Term>,
                    El.Eval.run(m, T1B.book_inline(env, ds), Some{t1}),
                    El.Eval.run(m, T1B.book_inline(env, ds), El.Eval.step(T1B.book_inline(env, ds), t)),
                    Some{v},
                    Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, r => El.Eval.run(m, T1B.book_inline(env, ds), r),
                      Some{t1}, El.Eval.step(T1B.book_inline(env, ds), t),
                      Equal.sym(Maybe<Bk.Term>, El.Eval.step(T1B.book_inline(env, ds), t), Some{t1}, hst2)), h)))))

def T1B.steps_inline_sound(
  k: Nat, +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +t: Bk.Term, +v: Bk.Term
) -> {El.Eval.steps(k, T1B.book_inline(env, ds), t) == Some{v} : Maybe<Bk.Term>} ->
  Sigma<Nat, n => {El.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>}>:
  match k:
    case 0n:
      h => Tuple{0n, h}
    case 1n+(+m):
      T1B.steps_inl.next(ds, env, henv, m, t, v, El.Eval.step(T1B.book_inline(env, ds), t), {==},
        +t1 => he => h1 => T1B.steps_inline_sound(m, ds, env, he, t1, v)(h1))

def T1B.result_sound.pack(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +t: Bk.Term, +v: Bk.Term, +o: List<&2, Word(8n)>,
  hres: {Pg.Program.result.if(El.Eval.vals(T1B.book_inline(env, ds), v, False{}), v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  sub: Sigma<Nat, n => {El.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>}>
) -> Sigma<Nat, n => {Pg.Program.result(ds, El.Eval.steps(n, ds, t)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>:
  match sub:
    case Tuple{+n, hn}:
      Tuple{n,
        (%Equal.sym(Maybe<Bk.Term>, El.Eval.steps(n, ds, t), Some{v}, hn) :
          {Pg.Program.result(ds, _) == Some{o} : Maybe<&2, List<&2, Word(8n)>>};
          %T1B.vals_eq(ds, env, v, False{}, henv) :
            {Pg.Program.result.if(_, v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>};
          hres)}

def T1B.result_sound.of(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +k: Nat, +t: Bk.Term, +o: List<&2, Word(8n)>,
  r: Maybe<Bk.Term>, hr: {El.Eval.steps(k, T1B.book_inline(env, ds), t) == r : Maybe<Bk.Term>},
  hres: {Pg.Program.result(T1B.book_inline(env, ds), r) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
) -> Sigma<Nat, n => {Pg.Program.result(ds, El.Eval.steps(n, ds, t)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>:
  match r:
    case None{}:
      Empty.absurd(Sigma<Nat, n => {Pg.Program.result(ds, El.Eval.steps(n, ds, t)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>,
        (%hres : BP.BP.is_none_2(_); Unit{}))
    case Some{+v}:
      T1B.dup_env_ok(ds, env, henv,
        Sigma<Nat, n => {Pg.Program.result(ds, El.Eval.steps(n, ds, t)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>)(
        he1 => he2 =>
          T1B.result_sound.pack(ds, env, he1, t, v, o, hres, T1B.steps_inline_sound(k, ds, env, he2, t, v)(hr)))

# THEOREM 3: Whole-book Tier-1 Data inlining preserves Program.result soundness!
def T1B.book_inline_sound(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +i: List<&2, Word(8n)>, +k: Nat, +o: List<&2, Word(8n)>,
  hres: {Pg.Program.result(T1B.book_inline(env, ds), El.Eval.steps(k, T1B.book_inline(env, ds), Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
) -> Sigma<Nat, n => {Pg.Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>:
  T1B.result_sound.of(ds, env, henv, k, Pg.Program.start(i), o,
    El.Eval.steps(k, T1B.book_inline(env, ds), Pg.Program.start(i)), {==}, hres)

# 5. Reverse Simulation & Completeness (`T1B.book_inline_complete`)
# -----------------------------------------------------------------

def T1B.CallSim(+ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, +t: Bk.Term, +u: Bk.Term) -> Type:
  Sigma<Bk.Term, u2 => Sigma<Nat, m =>
    Sigma<{El.Eval.call(T1B.book_inline(env, ds), t) == Some{u2} : Maybe<Bk.Term>},
      _ => {El.Eval.steps(m, ds, u) == Some{u2} : Maybe<Bk.Term>}>>>

def T1B.StepSim(+ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, +t: Bk.Term, +u: Bk.Term) -> Type:
  Sigma<Bk.Term, u2 => Sigma<Nat, m =>
    Sigma<{El.Eval.step(T1B.book_inline(env, ds), t) == Some{u2} : Maybe<Bk.Term>},
      _ => {El.Eval.steps(m, ds, u) == Some{u2} : Maybe<Bk.Term>}>>>

def T1B.call_ds.same(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, +t: Bk.Term, +v: Bk.Term, +xs: List<&2, El.Arg>, +u: Bk.Term,
  hv_inl: {El.Eval.vals(T1B.book_inline(env, ds), t, True{}) == True{} : Bool},
  hcw_inl_eq: {El.Eval.callWalk(T1B.book_inline(env, ds), t) == El.Eval.walk(v, [], xs) : Maybe<Maybe<Bk.Term>>},
  hcw_ds: {El.Eval.walk(v, [], xs) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}
) -> T1B.CallSim(ds, env, t, u):
  Tuple{u, Tuple{0n, Tuple{
    BP.BP.call_opt.mk_call(T1B.book_inline(env, ds), t, u, hv_inl,
      Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(T1B.book_inline(env, ds), t), El.Eval.walk(v, [], xs), Some{Some{u}},
        hcw_inl_eq, hcw_ds)),
    {==}}}}

def T1B.call_ds.pack(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, +t: Bk.Term, +xs: List<&2, El.Arg>,
  +v: Bk.Term, +v2: Bk.Term, +u: Bk.Term,
  hcall_inl: {El.Eval.call(T1B.book_inline(env, ds), t) == Some{El.Term.spine(xs, v2)} : Maybe<Bk.Term>},
  eq_sp_u: {El.Term.spine(xs, v) == u : Bk.Term},
  sub: Sigma<Nat, m => {El.Eval.steps(m, ds, v) == Some{v2} : Maybe<Bk.Term>}>
) -> T1B.CallSim(ds, env, t, u):
  match sub:
    case Tuple{+m, hm}:
      +hs = BP.BP.steps_ctx(m, ds, BP.BP.Ctx.spine{xs}, Unit{}, v, v2)(hm)
      Tuple{El.Term.spine(xs, v2), Tuple{m, Tuple{hcall_inl,
        (%eq_sp_u : {El.Eval.steps(m, ds, _) == Some{El.Term.spine(xs, v2)} : Maybe<Bk.Term>}; hs)}}}

def T1B.call_ds.term(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +t: Bk.Term, v: Bk.Term, +xs: List<&2, El.Arg>, +u: Bk.Term,
  hv_inl: {El.Eval.vals(T1B.book_inline(env, ds), t, True{}) == True{} : Bool},
  hcw_inl_eq: {El.Eval.callWalk(T1B.book_inline(env, ds), t) == El.Eval.walk(T1B.inline_leaf(env, v), [], xs) : Maybe<Maybe<Bk.Term>>},
  hcw_ds: {El.Eval.walk(v, [], xs) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}
) -> T1B.CallSim(ds, env, t, u):
  match v:
    case Bk.Term.Ref{+rk}:
      T1B.dup_env_ok(ds, env, henv, T1B.CallSim(ds, env, t, u))(
        he1 => he2 =>
          +v2 = Opt.Opt.inline_ref(Opt.Opt.lookup_inline(env, rk), rk)
          +hwalk_v = BP.BP.walk_plain_leaf(Bk.Term.Ref{rk}, xs)({==})
          +hwalk_v2 = BP.BP.walk_plain_leaf(v2, xs)(T1B.inline_ref_plain(ds, env, rk, he1))
          T1B.call_ds.pack(ds, env, t, xs, Bk.Term.Ref{rk}, v2, u,
            BP.BP.call_opt.mk_call(T1B.book_inline(env, ds), t, El.Term.spine(xs, v2), hv_inl,
              Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(T1B.book_inline(env, ds), t), El.Eval.walk(v2, [], xs), Some{Some{El.Term.spine(xs, v2)}},
                hcw_inl_eq, hwalk_v2)),
            BP.BP.some_mm_inj(El.Term.spine(xs, Bk.Term.Ref{rk}), u,
              Equal.trans(Maybe<Maybe<Bk.Term>>, Some{Some{El.Term.spine(xs, Bk.Term.Ref{rk})}}, El.Eval.walk(Bk.Term.Ref{rk}, [], xs), Some{Some{u}},
                Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Bk.Term.Ref{rk}, [], xs), Some{Some{El.Term.spine(xs, Bk.Term.Ref{rk})}}, hwalk_v),
                hcw_ds)),
            T1P.T1P.inline_ref_sound(ds, env, rk, he2)))
    case Bk.Term.Var{i}: T1B.call_ds.same(ds, env, t, Bk.Term.Var{i}, xs, u, hv_inl, hcw_inl_eq, hcw_ds)
    case Bk.Term.Ann{a, T}: T1B.call_ds.same(ds, env, t, Bk.Term.Ann{a, T}, xs, u, hv_inl, hcw_inl_eq, hcw_ds)
    case Bk.Term.Let{q, a, f}: T1B.call_ds.same(ds, env, t, Bk.Term.Let{q, a, f}, xs, u, hv_inl, hcw_inl_eq, hcw_ds)
    case Bk.Term.Typ{q}: T1B.call_ds.same(ds, env, t, Bk.Term.Typ{q}, xs, u, hv_inl, hcw_inl_eq, hcw_ds)
    case Bk.Term.Min{a, b}: T1B.call_ds.same(ds, env, t, Bk.Term.Min{a, b}, xs, u, hv_inl, hcw_inl_eq, hcw_ds)
    case Bk.Term.All{q, A, B}: T1B.call_ds.same(ds, env, t, Bk.Term.All{q, A, B}, xs, u, hv_inl, hcw_inl_eq, hcw_ds)
    case Bk.Term.Lam{q, f}: T1B.call_ds.same(ds, env, t, Bk.Term.Lam{q, f}, xs, u, hv_inl, hcw_inl_eq, hcw_ds)
    case Bk.Term.App{q, f, x}: T1B.call_ds.same(ds, env, t, Bk.Term.App{q, f, x}, xs, u, hv_inl, hcw_inl_eq, hcw_ds)
    case Bk.Term.Sig{q, A, B}: T1B.call_ds.same(ds, env, t, Bk.Term.Sig{q, A, B}, xs, u, hv_inl, hcw_inl_eq, hcw_ds)
    case Bk.Term.Tup{q, a, b}: T1B.call_ds.same(ds, env, t, Bk.Term.Tup{q, a, b}, xs, u, hv_inl, hcw_inl_eq, hcw_ds)
    case Bk.Term.Prj{h}: T1B.call_ds.same(ds, env, t, Bk.Term.Prj{h}, xs, u, hv_inl, hcw_inl_eq, hcw_ds)
    case Bk.Term.Enu{ks}: T1B.call_ds.same(ds, env, t, Bk.Term.Enu{ks}, xs, u, hv_inl, hcw_inl_eq, hcw_ds)
    case Bk.Term.Lab{k}: T1B.call_ds.same(ds, env, t, Bk.Term.Lab{k}, xs, u, hv_inl, hcw_inl_eq, hcw_ds)
    case Bk.Term.Mat{k, h, m}: T1B.call_ds.same(ds, env, t, Bk.Term.Mat{k, h, m}, xs, u, hv_inl, hcw_inl_eq, hcw_ds)
    case Bk.Term.Efq{}: T1B.call_ds.same(ds, env, t, Bk.Term.Efq{}, xs, u, hv_inl, hcw_inl_eq, hcw_ds)
    case Bk.Term.Eql{a, b, T}: T1B.call_ds.same(ds, env, t, Bk.Term.Eql{a, b, T}, xs, u, hv_inl, hcw_inl_eq, hcw_ds)
    case Bk.Term.Rfl{}: T1B.call_ds.same(ds, env, t, Bk.Term.Rfl{}, xs, u, hv_inl, hcw_inl_eq, hcw_ds)
    case Bk.Term.Rwt{e, P, f}: T1B.call_ds.same(ds, env, t, Bk.Term.Rwt{e, P, f}, xs, u, hv_inl, hcw_inl_eq, hcw_ds)

def T1B.call_ds.def(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +t: Bk.Term, +xs: List<&2, El.Arg>, +u: Bk.Term,
  m: Maybe<Bk.Def>,
  hv_inl: {El.Eval.vals(T1B.book_inline(env, ds), t, True{}) == True{} : Bool},
  hcw_inl_eq: {El.Eval.callWalk(T1B.book_inline(env, ds), t) == El.Eval.callWalk.def(T1B.map_def_inline(env, m), xs) : Maybe<Maybe<Bk.Term>>},
  hcw_ds: {El.Eval.callWalk.def(m, xs) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}
) -> T1B.CallSim(ds, env, t, u):
  match m:
    case None{}:
      Empty.absurd(T1B.CallSim(ds, env, t, u), (%hcw_ds : BP.BP.is_none_mm(_); Unit{}))
    case Some{Bk.Def{_, _, +v, _}}:
      T1B.call_ds.term(ds, env, henv, t, v, xs, u, hv_inl, hcw_inl_eq, hcw_ds)

def T1B.call_ds.head(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +t: Bk.Term, h: Bk.Term, +xs: List<&2, El.Arg>, +u: Bk.Term,
  hv_inl: {El.Eval.vals(T1B.book_inline(env, ds), t, True{}) == True{} : Bool},
  hh: {El.Term.head(t) == h : Bk.Term},
  hxs: {El.Term.args(t, []) == xs : List<&2, El.Arg>},
  hcw_ds: {El.Eval.callWalk.head(ds, h, xs) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}
) -> T1B.CallSim(ds, env, t, u):
  match h:
    case Bk.Term.Ref{+k}:
      T1B.call_ds.def(ds, env, henv, t, xs, u, El.Book.get(ds, k), hv_inl,
        Equal.trans(Maybe<Maybe<Bk.Term>>,
          El.Eval.callWalk(T1B.book_inline(env, ds), t),
          El.Eval.callWalk.def(El.Book.get(T1B.book_inline(env, ds), k), xs),
          El.Eval.callWalk.def(T1B.map_def_inline(env, El.Book.get(ds, k)), xs),
          BP.BP.call_opt.mk_cw_eq(T1B.book_inline(env, ds), t, Bk.Term.Ref{k}, xs, hh, hxs),
          Equal.cong(Maybe<Bk.Def>, Maybe<Maybe<Bk.Term>>, dm => El.Eval.callWalk.def(dm, xs),
            El.Book.get(T1B.book_inline(env, ds), k), T1B.map_def_inline(env, El.Book.get(ds, k)),
            T1B.book_get_inline(env, ds, k))),
        hcw_ds)
    case Bk.Term.Var{_}: Empty.absurd(T1B.CallSim(ds, env, t, u), (%hcw_ds : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Ann{_, _}: Empty.absurd(T1B.CallSim(ds, env, t, u), (%hcw_ds : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Let{_, _, _}: Empty.absurd(T1B.CallSim(ds, env, t, u), (%hcw_ds : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Typ{_}: Empty.absurd(T1B.CallSim(ds, env, t, u), (%hcw_ds : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Min{_, _}: Empty.absurd(T1B.CallSim(ds, env, t, u), (%hcw_ds : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.All{_, _, _}: Empty.absurd(T1B.CallSim(ds, env, t, u), (%hcw_ds : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Lam{_, _}: Empty.absurd(T1B.CallSim(ds, env, t, u), (%hcw_ds : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.App{_, _, _}: Empty.absurd(T1B.CallSim(ds, env, t, u), (%hcw_ds : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Sig{_, _, _}: Empty.absurd(T1B.CallSim(ds, env, t, u), (%hcw_ds : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Tup{_, _, _}: Empty.absurd(T1B.CallSim(ds, env, t, u), (%hcw_ds : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Prj{_}: Empty.absurd(T1B.CallSim(ds, env, t, u), (%hcw_ds : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Enu{_}: Empty.absurd(T1B.CallSim(ds, env, t, u), (%hcw_ds : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Lab{_}: Empty.absurd(T1B.CallSim(ds, env, t, u), (%hcw_ds : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Mat{_, _, _}: Empty.absurd(T1B.CallSim(ds, env, t, u), (%hcw_ds : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Efq{}: Empty.absurd(T1B.CallSim(ds, env, t, u), (%hcw_ds : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Eql{_, _, _}: Empty.absurd(T1B.CallSim(ds, env, t, u), (%hcw_ds : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Rfl{}: Empty.absurd(T1B.CallSim(ds, env, t, u), (%hcw_ds : BP.BP.is_none_mm(_); Unit{}))
    case Bk.Term.Rwt{_, _, _}: Empty.absurd(T1B.CallSim(ds, env, t, u), (%hcw_ds : BP.BP.is_none_mm(_); Unit{}))

def T1B.call_ds_sim.of(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +t: Bk.Term, +u: Bk.Term,
  pr: Sigma<{El.Eval.vals(ds, t, True{}) == True{} : Bool},
           _ => {El.Eval.callWalk(ds, t) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}>
) -> T1B.CallSim(ds, env, t, u):
  match pr:
    case Tuple{hv_ds, hcw_ds}:
      T1B.dup_env_ok(ds, env, henv, T1B.CallSim(ds, env, t, u))(
        he1 => he2 =>
          T1B.call_ds.head(ds, env, he2, t, El.Term.head(t), El.Term.args(t, []), u,
            T1B.vals_ds_to_inl(ds, env, he1, t, True{}, hv_ds), {==}, {==}, hcw_ds))

def T1B.call_ds_sim(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +t: Bk.Term, +u: Bk.Term,
  h: {El.Eval.call(ds, t) == Some{u} : Maybe<Bk.Term>}
) -> T1B.CallSim(ds, env, t, u):
  T1B.call_ds_sim.of(ds, env, henv, t, u,
    BP.BP.call_if_some(El.Eval.vals(ds, t, True{}), El.Eval.callWalk(ds, t), u, h))

def T1B.lift_step_ds_sim(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, +c: BP.BP.Ctx,
  ok_inl: BP.BP.ctx_ok(T1B.book_inline(env, ds), c),
  ok_ds: BP.BP.ctx_ok(ds, c),
  +a: Bk.Term, +a1: Bk.Term, +u: Bk.Term,
  eq: {BP.BP.ctx_plug(c, a1) == u : Bk.Term},
  sub: T1B.StepSim(ds, env, a, a1)
) -> T1B.StepSim(ds, env, BP.BP.ctx_plug(c, a), u):
  match sub:
    case Tuple{+a2, Tuple{+m, Tuple{hstep_inl, hm}}}:
      Tuple{BP.BP.ctx_plug(c, a2), Tuple{m, Tuple{
        BP.BP.step_ctx(T1B.book_inline(env, ds), c, ok_inl, a, a2, hstep_inl),
        (%eq : {El.Eval.steps(m, ds, _) == Some{BP.BP.ctx_plug(c, a2)} : Maybe<Bk.Term>};
          BP.BP.steps_ctx(m, ds, c, ok_ds, a1, a2)(hm))}}}

def T1B.call_ds_to_step(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, +t: Bk.Term, +u: Bk.Term,
  h_eq: @+u2: Bk.Term -> {El.Eval.call(T1B.book_inline(env, ds), t) == Some{u2} : Maybe<Bk.Term>} ->
    {El.Eval.step(T1B.book_inline(env, ds), t) == Some{u2} : Maybe<Bk.Term>},
  cs: T1B.CallSim(ds, env, t, u)
) -> T1B.StepSim(ds, env, t, u):
  match cs:
    case Tuple{+u2, Tuple{+m, Tuple{hc, hs}}}:
      Tuple{u2, Tuple{m, Tuple{h_eq(u2, hc), hs}}}

def T1B.call_ds_sim_at(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +app_t: Bk.Term, +u: Bk.Term,
  hstep: @+u2: Bk.Term -> {El.Eval.call(T1B.book_inline(env, ds), app_t) == Some{u2} : Maybe<Bk.Term>} ->
    {El.Eval.step(T1B.book_inline(env, ds), app_t) == Some{u2} : Maybe<Bk.Term>},
  hr: {El.Eval.call(ds, app_t) == Some{u} : Maybe<Bk.Term>}
) -> T1B.StepSim(ds, env, app_t, u):
  T1B.call_ds_to_step(ds, env, app_t, u, hstep, T1B.call_ds_sim(ds, env, henv, app_t, u, hr))

def T1B.redex_ds_prj(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +q: Bk.Quan, +h: Bk.Term, x: Bk.Term, +u: Bk.Term,
  hstep_redex: @+u2: Bk.Term -> {El.Eval.redex(T1B.book_inline(env, ds), q, Bk.Term.Prj{h}, x) == Some{u2} : Maybe<Bk.Term>} ->
    {El.Eval.step(T1B.book_inline(env, ds), Bk.Term.App{q, Bk.Term.Prj{h}, x}) == Some{u2} : Maybe<Bk.Term>},
  hr: {El.Eval.redex(ds, q, Bk.Term.Prj{h}, x) == Some{u} : Maybe<Bk.Term>}
) -> T1B.StepSim(ds, env, Bk.Term.App{q, Bk.Term.Prj{h}, x}, u):
  match x:
    case Bk.Term.Tup{_, _, _}: Tuple{u, Tuple{0n, Tuple{hstep_redex(u, hr), {==}}}}
    case Bk.Term.Var{i}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Var{i}}, u, hstep_redex, hr)
    case Bk.Term.Ref{k}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Ref{k}}, u, hstep_redex, hr)
    case Bk.Term.Ann{a, T}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Ann{a, T}}, u, hstep_redex, hr)
    case Bk.Term.Let{ql, v, g}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Let{ql, v, g}}, u, hstep_redex, hr)
    case Bk.Term.Typ{qt}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Typ{qt}}, u, hstep_redex, hr)
    case Bk.Term.Min{a, b}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Min{a, b}}, u, hstep_redex, hr)
    case Bk.Term.All{qa, A, B}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.All{qa, A, B}}, u, hstep_redex, hr)
    case Bk.Term.Lam{ql, g}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Lam{ql, g}}, u, hstep_redex, hr)
    case Bk.Term.App{qa, g, y}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.App{qa, g, y}}, u, hstep_redex, hr)
    case Bk.Term.Sig{qs, A, B}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Sig{qs, A, B}}, u, hstep_redex, hr)
    case Bk.Term.Prj{g}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Prj{g}}, u, hstep_redex, hr)
    case Bk.Term.Enu{ks}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Enu{ks}}, u, hstep_redex, hr)
    case Bk.Term.Lab{k}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Lab{k}}, u, hstep_redex, hr)
    case Bk.Term.Mat{k, g, m}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Mat{k, g, m}}, u, hstep_redex, hr)
    case Bk.Term.Efq{}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Efq{}}, u, hstep_redex, hr)
    case Bk.Term.Eql{a, b, T}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Eql{a, b, T}}, u, hstep_redex, hr)
    case Bk.Term.Rfl{}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Rfl{}}, u, hstep_redex, hr)
    case Bk.Term.Rwt{e, P, g}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Rwt{e, P, g}}, u, hstep_redex, hr)

def T1B.redex_ds_mat(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +q: Bk.Quan, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, x: Bk.Term, +u: Bk.Term,
  hstep_redex: @+u2: Bk.Term -> {El.Eval.redex(T1B.book_inline(env, ds), q, Bk.Term.Mat{k, h, m}, x) == Some{u2} : Maybe<Bk.Term>} ->
    {El.Eval.step(T1B.book_inline(env, ds), Bk.Term.App{q, Bk.Term.Mat{k, h, m}, x}) == Some{u2} : Maybe<Bk.Term>},
  hr: {El.Eval.redex(ds, q, Bk.Term.Mat{k, h, m}, x) == Some{u} : Maybe<Bk.Term>}
) -> T1B.StepSim(ds, env, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, x}, u):
  match x:
    case Bk.Term.Lab{_}: Tuple{u, Tuple{0n, Tuple{hstep_redex(u, hr), {==}}}}
    case Bk.Term.Var{i}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Var{i}}, u, hstep_redex, hr)
    case Bk.Term.Ref{r}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Ref{r}}, u, hstep_redex, hr)
    case Bk.Term.Ann{a, T}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Ann{a, T}}, u, hstep_redex, hr)
    case Bk.Term.Let{ql, v, g}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Let{ql, v, g}}, u, hstep_redex, hr)
    case Bk.Term.Typ{qt}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Typ{qt}}, u, hstep_redex, hr)
    case Bk.Term.Min{a, b}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Min{a, b}}, u, hstep_redex, hr)
    case Bk.Term.All{qa, A, B}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.All{qa, A, B}}, u, hstep_redex, hr)
    case Bk.Term.Lam{ql, g}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lam{ql, g}}, u, hstep_redex, hr)
    case Bk.Term.App{qa, g, y}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.App{qa, g, y}}, u, hstep_redex, hr)
    case Bk.Term.Sig{qs, A, B}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Sig{qs, A, B}}, u, hstep_redex, hr)
    case Bk.Term.Tup{qt, a, b}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Tup{qt, a, b}}, u, hstep_redex, hr)
    case Bk.Term.Prj{g}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Prj{g}}, u, hstep_redex, hr)
    case Bk.Term.Enu{ks}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Enu{ks}}, u, hstep_redex, hr)
    case Bk.Term.Mat{k2, g, m2}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Mat{k2, g, m2}}, u, hstep_redex, hr)
    case Bk.Term.Efq{}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Efq{}}, u, hstep_redex, hr)
    case Bk.Term.Eql{a, b, T}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Eql{a, b, T}}, u, hstep_redex, hr)
    case Bk.Term.Rfl{}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Rfl{}}, u, hstep_redex, hr)
    case Bk.Term.Rwt{e, P, g}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Rwt{e, P, g}}, u, hstep_redex, hr)

def T1B.redex_ds_sim(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +q: Bk.Quan, f: Bk.Term, +x: Bk.Term, +u: Bk.Term,
  hstep_redex: @+u2: Bk.Term -> {El.Eval.redex(T1B.book_inline(env, ds), q, f, x) == Some{u2} : Maybe<Bk.Term>} ->
    {El.Eval.step(T1B.book_inline(env, ds), Bk.Term.App{q, f, x}) == Some{u2} : Maybe<Bk.Term>},
  hr: {El.Eval.redex(ds, q, f, x) == Some{u} : Maybe<Bk.Term>}
) -> T1B.StepSim(ds, env, Bk.Term.App{q, f, x}, u):
  match f:
    case Bk.Term.Lam{_, _}: Tuple{u, Tuple{0n, Tuple{hstep_redex(u, hr), {==}}}}
    case Bk.Term.Prj{h}: T1B.redex_ds_prj(ds, env, henv, q, h, x, u, hstep_redex, hr)
    case Bk.Term.Mat{k, h, m}: T1B.redex_ds_mat(ds, env, henv, q, k, h, m, x, u, hstep_redex, hr)
    case Bk.Term.Ref{k}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Ref{k}, x}, u, hstep_redex, hr)
    case Bk.Term.App{q0, f0, x0}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.App{q0, f0, x0}, x}, u, hstep_redex, hr)
    case Bk.Term.Var{i}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Var{i}, x}, u, hstep_redex, hr)
    case Bk.Term.Ann{a, T}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Ann{a, T}, x}, u, hstep_redex, hr)
    case Bk.Term.Let{ql, v, g}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Let{ql, v, g}, x}, u, hstep_redex, hr)
    case Bk.Term.Typ{qt}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Typ{qt}, x}, u, hstep_redex, hr)
    case Bk.Term.Min{a, b}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Min{a, b}, x}, u, hstep_redex, hr)
    case Bk.Term.All{qa, A, B}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.All{qa, A, B}, x}, u, hstep_redex, hr)
    case Bk.Term.Sig{qs, A, B}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Sig{qs, A, B}, x}, u, hstep_redex, hr)
    case Bk.Term.Tup{qt, a, b}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Tup{qt, a, b}, x}, u, hstep_redex, hr)
    case Bk.Term.Enu{ks}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Enu{ks}, x}, u, hstep_redex, hr)
    case Bk.Term.Lab{k}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Lab{k}, x}, u, hstep_redex, hr)
    case Bk.Term.Efq{}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Efq{}, x}, u, hstep_redex, hr)
    case Bk.Term.Eql{a, b, T}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Eql{a, b, T}, x}, u, hstep_redex, hr)
    case Bk.Term.Rfl{}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Rfl{}, x}, u, hstep_redex, hr)
    case Bk.Term.Rwt{e, P, g}: T1B.call_ds_sim_at(ds, env, henv, Bk.Term.App{q, Bk.Term.Rwt{e, P, g}, x}, u, hstep_redex, hr)

def T1B.step_ds.app(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +u: Bk.Term,
  sf: Maybe<Bk.Term>, vf: Bool, live: Bool, sx: Maybe<Bk.Term>, vx: Bool,
  hsf: {El.Eval.step(ds, f) == sf : Maybe<Bk.Term>},
  hvf: {El.Eval.vals(ds, f, False{}) == vf : Bool},
  hlq: {El.Quan.live(q) == live : Bool},
  hsx: {El.Eval.step(ds, x) == sx : Maybe<Bk.Term>},
  hvx: {El.Eval.vals(ds, x, False{}) == vx : Bool},
  ihf: @+f1: Bk.Term -> T1P.T1P.InlineEnvOk(ds, env) -> {El.Eval.step(ds, f) == Some{f1} : Maybe<Bk.Term>} -> T1B.StepSim(ds, env, f, f1),
  ihx: @+x1: Bk.Term -> T1P.T1P.InlineEnvOk(ds, env) -> {El.Eval.step(ds, x) == Some{x1} : Maybe<Bk.Term>} -> T1B.StepSim(ds, env, x, x1),
  h: {El.Eval.step.app(q, f, x, sf, vf, live, sx, vx, El.Eval.redex(ds, q, f, x)) == Some{u} : Maybe<Bk.Term>}
) -> T1B.StepSim(ds, env, Bk.Term.App{q, f, x}, u):
  match sf vf live sx vx:
    case Some{+f1} _ _ _ _:
      T1B.lift_step_ds_sim(ds, env, BP.BP.Ctx.spine{[El.Arg{q, x}]}, Unit{}, Unit{}, f, f1, u,
        BP.BP.some1_inj(Bk.Term, Bk.Term.App{q, f1, x}, u, h), ihf(f1, henv, hsf))
    case None{} False{} _ _ _:
      Empty.absurd(T1B.StepSim(ds, env, Bk.Term.App{q, f, x}, u), (%h : OPr.SP.is_none_1(_); Unit{}))
    case None{} True{} False{} _ _:
      T1B.dup_env_ok(ds, env, henv, T1B.StepSim(ds, env, Bk.Term.App{q, f, x}, u))(
        he1 => he2 =>
          +hvf_inl = T1B.vals_ds_to_inl(ds, env, he1, f, False{}, hvf)
          T1B.redex_ds_sim(ds, env, he2, q, f, x, u,
            +u2 => hr => BP.BP.step_app_redex_dead(T1B.book_inline(env, ds), q, f, x, u2, hvf_inl, hlq, hr), h))
    case None{} True{} True{} Some{+x1} _:
      T1B.dup_env_ok(ds, env, henv, T1B.StepSim(ds, env, Bk.Term.App{q, f, x}, u))(
        he1 => he2 =>
          BP.BP.dup_eq(Bool, El.Eval.vals(ds, f, False{}), True{}, hvf, T1B.StepSim(ds, env, Bk.Term.App{q, f, x}, u))(
            hvf1 => hvf2 =>
              BP.BP.dup_eq(Bool, El.Eval.vals(T1B.book_inline(env, ds), f, False{}), True{},
                T1B.vals_ds_to_inl(ds, env, he1, f, False{}, hvf2),
                T1B.StepSim(ds, env, Bk.Term.App{q, f, x}, u))(
                hvf_inl1 => hvf_inl2 =>
                  BP.BP.dup_eq(Bool, El.Quan.live(q), True{}, hlq, T1B.StepSim(ds, env, Bk.Term.App{q, f, x}, u))(
                    hlq1 => hlq2 =>
                      T1B.lift_step_ds_sim(ds, env, BP.BP.Ctx.app_x{q, f},
                        Tuple{BP.BP.val_no_step(T1B.book_inline(env, ds), f)(hvf_inl1), Tuple{hvf_inl2, hlq1}},
                        Tuple{hsf, Tuple{hvf1, hlq2}},
                        x, x1, u,
                        BP.BP.some1_inj(Bk.Term, Bk.Term.App{q, f, x1}, u, h), ihx(x1, he2, hsx))))))
    case None{} True{} True{} None{} True{}:
      T1B.dup_env_ok(ds, env, henv, T1B.StepSim(ds, env, Bk.Term.App{q, f, x}, u))(
        he1 => he23 =>
          T1B.dup_env_ok(ds, env, he23, T1B.StepSim(ds, env, Bk.Term.App{q, f, x}, u))(
            he2 => he3 =>
              +hvf_inl = T1B.vals_ds_to_inl(ds, env, he1, f, False{}, hvf)
              +hvx_inl = T1B.vals_ds_to_inl(ds, env, he2, x, False{}, hvx)
              T1B.redex_ds_sim(ds, env, he3, q, f, x, u,
                +u2 => hr => BP.BP.step_app_redex_live(T1B.book_inline(env, ds), q, f, x, u2, hvf_inl, hlq, hvx_inl, hr), h)))
    case None{} True{} True{} None{} False{}:
      Empty.absurd(T1B.StepSim(ds, env, Bk.Term.App{q, f, x}, u), (%h : OPr.SP.is_none_1(_); Unit{}))

def T1B.step_ds.let(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +q: Bk.Quan, +v: Bk.Term, +f: Bk.Term, +u: Bk.Term,
  live: Bool, sv: Maybe<Bk.Term>, vv: Bool,
  hlq: {El.Quan.live(q) == live : Bool},
  hsv: {El.Eval.step(ds, v) == sv : Maybe<Bk.Term>},
  hvv: {El.Eval.vals(ds, v, False{}) == vv : Bool},
  ihv: @+v1: Bk.Term -> T1P.T1P.InlineEnvOk(ds, env) -> {El.Eval.step(ds, v) == Some{v1} : Maybe<Bk.Term>} -> T1B.StepSim(ds, env, v, v1),
  h: {El.Eval.step.let(q, v, f, live, sv, vv, El.Quan.fits(q, v)) == Some{u} : Maybe<Bk.Term>}
) -> T1B.StepSim(ds, env, Bk.Term.Let{q, v, f}, u):
  match live sv vv:
    case False{} _ _:
      Tuple{u, Tuple{0n, Tuple{
        (%Equal.sym(Bool, El.Quan.live(q), False{}, hlq) :
          {El.Eval.step.let(q, v, f, _, El.Eval.step(T1B.book_inline(env, ds), v), El.Eval.vals(T1B.book_inline(env, ds), v, False{}), El.Quan.fits(q, v)) == Some{u} : Maybe<Bk.Term>};
          h),
        {==}}}}
    case True{} Some{+v1} _:
      BP.BP.dup_eq(Bool, El.Quan.live(q), True{}, hlq, T1B.StepSim(ds, env, Bk.Term.Let{q, v, f}, u))(
        hlq1 => hlq2 =>
          T1B.lift_step_ds_sim(ds, env, BP.BP.Ctx.let_v{q, f}, hlq1, hlq2, v, v1, u,
            BP.BP.some1_inj(Bk.Term, Bk.Term.Let{q, v1, f}, u, h), ihv(v1, henv, hsv)))
    case True{} None{} True{}:
      BP.BP.dup_eq(Bool, El.Eval.vals(T1B.book_inline(env, ds), v, False{}), True{},
        T1B.vals_ds_to_inl(ds, env, henv, v, False{}, hvv),
        T1B.StepSim(ds, env, Bk.Term.Let{q, v, f}, u))(
        hvv1 => hvv2 =>
          Tuple{u, Tuple{0n, Tuple{
            (%Equal.sym(Bool, El.Quan.live(q), True{}, hlq) :
              {El.Eval.step.let(q, v, f, _, El.Eval.step(T1B.book_inline(env, ds), v), El.Eval.vals(T1B.book_inline(env, ds), v, False{}), El.Quan.fits(q, v)) == Some{u} : Maybe<Bk.Term>};
              %Equal.sym(Maybe<Bk.Term>, El.Eval.step(T1B.book_inline(env, ds), v), None{}, BP.BP.val_no_step(T1B.book_inline(env, ds), v)(hvv1)) :
                {El.Eval.step.let(q, v, f, True{}, _, El.Eval.vals(T1B.book_inline(env, ds), v, False{}), El.Quan.fits(q, v)) == Some{u} : Maybe<Bk.Term>};
              %Equal.sym(Bool, El.Eval.vals(T1B.book_inline(env, ds), v, False{}), True{}, hvv2) :
                {El.Eval.step.let(q, v, f, True{}, None{}, _, El.Quan.fits(q, v)) == Some{u} : Maybe<Bk.Term>};
              h),
            {==}}}})
    case True{} None{} False{}:
      Empty.absurd(T1B.StepSim(ds, env, Bk.Term.Let{q, v, f}, u), (%h : OPr.SP.is_none_1(_); Unit{}))

def T1B.step_ds.tup(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +u: Bk.Term,
  live: Bool, sa: Maybe<Bk.Term>, va: Bool, sb: Maybe<Bk.Term>,
  hlq: {El.Quan.live(q) == live : Bool},
  hsa: {El.Eval.step(ds, a) == sa : Maybe<Bk.Term>},
  hva: {El.Eval.vals(ds, a, False{}) == va : Bool},
  hsb: {El.Eval.step(ds, b) == sb : Maybe<Bk.Term>},
  iha: @+a1: Bk.Term -> T1P.T1P.InlineEnvOk(ds, env) -> {El.Eval.step(ds, a) == Some{a1} : Maybe<Bk.Term>} -> T1B.StepSim(ds, env, a, a1),
  ihb: @+b1: Bk.Term -> T1P.T1P.InlineEnvOk(ds, env) -> {El.Eval.step(ds, b) == Some{b1} : Maybe<Bk.Term>} -> T1B.StepSim(ds, env, b, b1),
  h: {El.Eval.step.tup(q, a, b, live, sa, va, sb) == Some{u} : Maybe<Bk.Term>}
) -> T1B.StepSim(ds, env, Bk.Term.Tup{q, a, b}, u):
  match live sa va sb:
    case False{} _ _ Some{+b1}:
      BP.BP.dup_eq(Bool, El.Quan.live(q), False{}, hlq, T1B.StepSim(ds, env, Bk.Term.Tup{q, a, b}, u))(
        hlq1 => hlq2 =>
          T1B.lift_step_ds_sim(ds, env, BP.BP.Ctx.tup_b{q, a}, Inl{hlq1}, Inl{hlq2}, b, b1, u,
            BP.BP.some1_inj(Bk.Term, Bk.Term.Tup{q, a, b1}, u, h), ihb(b1, henv, hsb)))
    case False{} _ _ None{}:
      Empty.absurd(T1B.StepSim(ds, env, Bk.Term.Tup{q, a, b}, u), (%h : OPr.SP.is_none_1(_); Unit{}))
    case True{} Some{+a1} _ _:
      BP.BP.dup_eq(Bool, El.Quan.live(q), True{}, hlq, T1B.StepSim(ds, env, Bk.Term.Tup{q, a, b}, u))(
        hlq1 => hlq2 =>
          T1B.lift_step_ds_sim(ds, env, BP.BP.Ctx.tup_a{q, b}, hlq1, hlq2, a, a1, u,
            BP.BP.some1_inj(Bk.Term, Bk.Term.Tup{q, a1, b}, u, h), iha(a1, henv, hsa)))
    case True{} None{} True{} Some{+b1}:
      T1B.dup_env_ok(ds, env, henv, T1B.StepSim(ds, env, Bk.Term.Tup{q, a, b}, u))(
        he1 => he2 =>
          BP.BP.dup_eq(Bool, El.Eval.vals(ds, a, False{}), True{}, hva, T1B.StepSim(ds, env, Bk.Term.Tup{q, a, b}, u))(
            hva1 => hva2 =>
              BP.BP.dup_eq(Bool, El.Eval.vals(T1B.book_inline(env, ds), a, False{}), True{},
                T1B.vals_ds_to_inl(ds, env, he1, a, False{}, hva2),
                T1B.StepSim(ds, env, Bk.Term.Tup{q, a, b}, u))(
                hva_inl1 => hva_inl2 =>
                  T1B.lift_step_ds_sim(ds, env, BP.BP.Ctx.tup_b{q, a},
                    Inr{Tuple{BP.BP.val_no_step(T1B.book_inline(env, ds), a)(hva_inl1), hva_inl2}},
                    Inr{Tuple{hsa, hva1}},
                    b, b1, u,
                    BP.BP.some1_inj(Bk.Term, Bk.Term.Tup{q, a, b1}, u, h), ihb(b1, he2, hsb)))))
    case True{} None{} True{} None{}:
      Empty.absurd(T1B.StepSim(ds, env, Bk.Term.Tup{q, a, b}, u), (%h : OPr.SP.is_none_1(_); Unit{}))
    case True{} None{} False{} _:
      Empty.absurd(T1B.StepSim(ds, env, Bk.Term.Tup{q, a, b}, u), (%h : OPr.SP.is_none_1(_); Unit{}))

def T1B.step_ds.rwt(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +e: Bk.Term, +P: Bk.Term, +f: Bk.Term, +u: Bk.Term,
  se: Maybe<Bk.Term>, ve: Bool,
  hse: {El.Eval.step(ds, e) == se : Maybe<Bk.Term>},
  hve: {El.Eval.vals(ds, e, False{}) == ve : Bool},
  ihe: @+e1: Bk.Term -> T1P.T1P.InlineEnvOk(ds, env) -> {El.Eval.step(ds, e) == Some{e1} : Maybe<Bk.Term>} -> T1B.StepSim(ds, env, e, e1),
  h: {El.Eval.step.rwt(e, P, f, se, ve) == Some{u} : Maybe<Bk.Term>}
) -> T1B.StepSim(ds, env, Bk.Term.Rwt{e, P, f}, u):
  match se ve:
    case Some{+e1} _:
      T1B.lift_step_ds_sim(ds, env, BP.BP.Ctx.rwt_e{P, f}, Unit{}, Unit{}, e, e1, u,
        BP.BP.some1_inj(Bk.Term, Bk.Term.Rwt{e1, P, f}, u, h), ihe(e1, henv, hse))
    case None{} True{}:
      BP.BP.dup_eq(Bool, El.Eval.vals(T1B.book_inline(env, ds), e, False{}), True{},
        T1B.vals_ds_to_inl(ds, env, henv, e, False{}, hve),
        T1B.StepSim(ds, env, Bk.Term.Rwt{e, P, f}, u))(
        hve1 => hve2 =>
          Tuple{u, Tuple{0n, Tuple{
            (%Equal.sym(Maybe<Bk.Term>, El.Eval.step(T1B.book_inline(env, ds), e), None{}, BP.BP.val_no_step(T1B.book_inline(env, ds), e)(hve1)) :
              {El.Eval.step.rwt(e, P, f, _, El.Eval.vals(T1B.book_inline(env, ds), e, False{})) == Some{u} : Maybe<Bk.Term>};
              %Equal.sym(Bool, El.Eval.vals(T1B.book_inline(env, ds), e, False{}), True{}, hve2) :
                {El.Eval.step.rwt(e, P, f, None{}, _) == Some{u} : Maybe<Bk.Term>};
              h),
            {==}}}})
    case None{} False{}:
      Empty.absurd(T1B.StepSim(ds, env, Bk.Term.Rwt{e, P, f}, u), (%h : OPr.SP.is_none_1(_); Unit{}))

def T1B.step_ds.min(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +a: Bk.Term, +b: Bk.Term, +u: Bk.Term,
  sa: Maybe<Bk.Term>, va: Bool, sb: Maybe<Bk.Term>, vb: Bool,
  hsa: {El.Eval.step(ds, a) == sa : Maybe<Bk.Term>},
  hva: {El.Eval.vals(ds, a, False{}) == va : Bool},
  hsb: {El.Eval.step(ds, b) == sb : Maybe<Bk.Term>},
  hvb: {El.Eval.vals(ds, b, False{}) == vb : Bool},
  iha: @+a1: Bk.Term -> T1P.T1P.InlineEnvOk(ds, env) -> {El.Eval.step(ds, a) == Some{a1} : Maybe<Bk.Term>} -> T1B.StepSim(ds, env, a, a1),
  ihb: @+b1: Bk.Term -> T1P.T1P.InlineEnvOk(ds, env) -> {El.Eval.step(ds, b) == Some{b1} : Maybe<Bk.Term>} -> T1B.StepSim(ds, env, b, b1),
  h: {El.Eval.step.min(a, b, sa, va, sb, vb, El.Eval.meet(a, b)) == Some{u} : Maybe<Bk.Term>}
) -> T1B.StepSim(ds, env, Bk.Term.Min{a, b}, u):
  match sa va sb vb:
    case Some{+a1} _ _ _:
      T1B.lift_step_ds_sim(ds, env, BP.BP.Ctx.min_a{b}, Unit{}, Unit{}, a, a1, u,
        BP.BP.some1_inj(Bk.Term, Bk.Term.Min{a1, b}, u, h), iha(a1, henv, hsa))
    case None{} False{} _ _:
      Empty.absurd(T1B.StepSim(ds, env, Bk.Term.Min{a, b}, u), (%h : OPr.SP.is_none_1(_); Unit{}))
    case None{} True{} Some{+b1} _:
      T1B.dup_env_ok(ds, env, henv, T1B.StepSim(ds, env, Bk.Term.Min{a, b}, u))(
        he1 => he2 =>
          BP.BP.dup_eq(Bool, El.Eval.vals(ds, a, False{}), True{}, hva, T1B.StepSim(ds, env, Bk.Term.Min{a, b}, u))(
            hva1 => hva2 =>
              BP.BP.dup_eq(Bool, El.Eval.vals(T1B.book_inline(env, ds), a, False{}), True{},
                T1B.vals_ds_to_inl(ds, env, he1, a, False{}, hva2),
                T1B.StepSim(ds, env, Bk.Term.Min{a, b}, u))(
                hva_inl1 => hva_inl2 =>
                  T1B.lift_step_ds_sim(ds, env, BP.BP.Ctx.min_b{a},
                    Tuple{BP.BP.val_no_step(T1B.book_inline(env, ds), a)(hva_inl1), hva_inl2},
                    Tuple{hsa, hva1},
                    b, b1, u,
                    BP.BP.some1_inj(Bk.Term, Bk.Term.Min{a, b1}, u, h), ihb(b1, he2, hsb)))))
    case None{} True{} None{} True{}:
      T1B.dup_env_ok(ds, env, henv, T1B.StepSim(ds, env, Bk.Term.Min{a, b}, u))(
        he1 => he2 =>
          BP.BP.dup_eq(Bool, El.Eval.vals(T1B.book_inline(env, ds), a, False{}), True{},
            T1B.vals_ds_to_inl(ds, env, he1, a, False{}, hva),
            T1B.StepSim(ds, env, Bk.Term.Min{a, b}, u))(
            hva1 => hva2 =>
              BP.BP.dup_eq(Bool, El.Eval.vals(T1B.book_inline(env, ds), b, False{}), True{},
                T1B.vals_ds_to_inl(ds, env, he2, b, False{}, hvb),
                T1B.StepSim(ds, env, Bk.Term.Min{a, b}, u))(
                hvb1 => hvb2 =>
                  Tuple{u, Tuple{0n, Tuple{
                    (%Equal.sym(Maybe<Bk.Term>, El.Eval.step(T1B.book_inline(env, ds), a), None{}, BP.BP.val_no_step(T1B.book_inline(env, ds), a)(hva1)) :
                      {El.Eval.step.min(a, b, _, El.Eval.vals(T1B.book_inline(env, ds), a, False{}), El.Eval.step(T1B.book_inline(env, ds), b), El.Eval.vals(T1B.book_inline(env, ds), b, False{}), El.Eval.meet(a, b)) == Some{u} : Maybe<Bk.Term>};
                      %Equal.sym(Bool, El.Eval.vals(T1B.book_inline(env, ds), a, False{}), True{}, hva2) :
                        {El.Eval.step.min(a, b, None{}, _, El.Eval.step(T1B.book_inline(env, ds), b), El.Eval.vals(T1B.book_inline(env, ds), b, False{}), El.Eval.meet(a, b)) == Some{u} : Maybe<Bk.Term>};
                      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(T1B.book_inline(env, ds), b), None{}, BP.BP.val_no_step(T1B.book_inline(env, ds), b)(hvb1)) :
                        {El.Eval.step.min(a, b, None{}, True{}, _, El.Eval.vals(T1B.book_inline(env, ds), b, False{}), El.Eval.meet(a, b)) == Some{u} : Maybe<Bk.Term>};
                      %Equal.sym(Bool, El.Eval.vals(T1B.book_inline(env, ds), b, False{}), True{}, hvb2) :
                        {El.Eval.step.min(a, b, None{}, True{}, None{}, _, El.Eval.meet(a, b)) == Some{u} : Maybe<Bk.Term>};
                      h),
                    {==}}}})))
    case None{} True{} None{} False{}:
      Empty.absurd(T1B.StepSim(ds, env, Bk.Term.Min{a, b}, u), (%h : OPr.SP.is_none_1(_); Unit{}))

def T1B.step_ds_sim(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, t: Bk.Term, +u: Bk.Term,
  henv: T1P.T1P.InlineEnvOk(ds, env)
) -> {El.Eval.step(ds, t) == Some{u} : Maybe<Bk.Term>} -> T1B.StepSim(ds, env, t, u):
  match t:
    case Bk.Term.Ann{x, _}:
      h => Tuple{u, Tuple{0n, Tuple{h, {==}}}}
    case Bk.Term.Ref{+k}:
      h => T1B.call_ds_to_step(ds, env, Bk.Term.Ref{k}, u, +u2 => hc => hc,
        T1B.call_ds_sim(ds, env, henv, Bk.Term.Ref{k}, u, h))
    case Bk.Term.App{+q, +f, +x}:
      h => T1B.step_ds.app(ds, env, henv, q, f, x, u,
        El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Quan.live(q),
        El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}),
        {==}, {==}, {==}, {==}, {==},
        +f1 => he => hf => T1B.step_ds_sim(ds, env, f, f1, he)(hf),
        +x1 => he => hx => T1B.step_ds_sim(ds, env, x, x1, he)(hx),
        h)
    case Bk.Term.Let{+q, +v, +f}:
      h => T1B.step_ds.let(ds, env, henv, q, v, f, u,
        El.Quan.live(q), El.Eval.step(ds, v), El.Eval.vals(ds, v, False{}),
        {==}, {==}, {==},
        +v1 => he => hv => T1B.step_ds_sim(ds, env, v, v1, he)(hv),
        h)
    case Bk.Term.Tup{+q, +a, +b}:
      h => T1B.step_ds.tup(ds, env, henv, q, a, b, u,
        El.Quan.live(q), El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}), El.Eval.step(ds, b),
        {==}, {==}, {==}, {==},
        +a1 => he => ha => T1B.step_ds_sim(ds, env, a, a1, he)(ha),
        +b1 => he => hb => T1B.step_ds_sim(ds, env, b, b1, he)(hb),
        h)
    case Bk.Term.Rwt{+e, +P, +f}:
      h => T1B.step_ds.rwt(ds, env, henv, e, P, f, u,
        El.Eval.step(ds, e), El.Eval.vals(ds, e, False{}),
        {==}, {==},
        +e1 => he => hse => T1B.step_ds_sim(ds, env, e, e1, he)(hse),
        h)
    case Bk.Term.Min{+a, +b}:
      h => T1B.step_ds.min(ds, env, henv, a, b, u,
        El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}),
        El.Eval.step(ds, b), El.Eval.vals(ds, b, False{}),
        {==}, {==}, {==}, {==},
        +a1 => he => ha => T1B.step_ds_sim(ds, env, a, a1, he)(ha),
        +b1 => he => hb => T1B.step_ds_sim(ds, env, b, b1, he)(hb),
        h)
    case Bk.Term.Var{i}: h => Empty.absurd(T1B.StepSim(ds, env, Bk.Term.Var{i}, u), (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.Typ{q}: h => Empty.absurd(T1B.StepSim(ds, env, Bk.Term.Typ{q}, u), (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.All{q, A, B}: h => Empty.absurd(T1B.StepSim(ds, env, Bk.Term.All{q, A, B}, u), (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.Lam{q, f}: h => Empty.absurd(T1B.StepSim(ds, env, Bk.Term.Lam{q, f}, u), (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.Sig{q, A, B}: h => Empty.absurd(T1B.StepSim(ds, env, Bk.Term.Sig{q, A, B}, u), (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.Prj{g}: h => Empty.absurd(T1B.StepSim(ds, env, Bk.Term.Prj{g}, u), (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.Enu{ks}: h => Empty.absurd(T1B.StepSim(ds, env, Bk.Term.Enu{ks}, u), (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.Lab{k}: h => Empty.absurd(T1B.StepSim(ds, env, Bk.Term.Lab{k}, u), (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.Mat{k, g, mm}: h => Empty.absurd(T1B.StepSim(ds, env, Bk.Term.Mat{k, g, mm}, u), (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.Efq{}: h => Empty.absurd(T1B.StepSim(ds, env, Bk.Term.Efq{}, u), (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.Eql{a, b, T}: h => Empty.absurd(T1B.StepSim(ds, env, Bk.Term.Eql{a, b, T}, u), (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.Rfl{}: h => Empty.absurd(T1B.StepSim(ds, env, Bk.Term.Rfl{}, u), (%h : OPr.SP.is_none_1(_); Unit{}))

def T1B.complete.after_ih(
  +np: Nat, +m: Nat, +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, +t: Bk.Term, +u2: Bk.Term, +v: Bk.Term,
  hstep_inl: {El.Eval.step(T1B.book_inline(env, ds), t) == Some{u2} : Maybe<Bk.Term>},
  res: Sigma<Nat, k => Sigma<{Nat.is_le(k, Nat.sub(np, m)) == True{} : Bool},
    _ => {El.Eval.steps(k, T1B.book_inline(env, ds), u2) == Some{v} : Maybe<Bk.Term>}>>
) -> Sigma<Nat, k => Sigma<{Nat.is_le(k, 1n+np) == True{} : Bool},
  _ => {El.Eval.steps(k, T1B.book_inline(env, ds), t) == Some{v} : Maybe<Bk.Term>}>>:
  match res:
    case Tuple{+k1, Tuple{hk1_le, hk1_steps}}:
      Tuple{1n+k1, Tuple{
        BC.BC.nat_le_trans(k1, Nat.sub(np, m), np)(hk1_le, BC.BC.sub_le(np, m)),
        (%Equal.sym(Maybe<Bk.Term>, El.Eval.step(T1B.book_inline(env, ds), t), Some{u2}, hstep_inl) :
          {El.Eval.run(k1, T1B.book_inline(env, ds), _) == Some{v} : Maybe<Bk.Term>};
          hk1_steps)}}

def T1B.complete.after_skip(
  +bp: Nat, +np: Nat, +m: Nat, +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +t: Bk.Term, +u2: Bk.Term, +v: Bk.Term,
  hle: {Nat.is_le(np, bp) == True{} : Bool},
  hval: {El.Eval.vals(ds, v, False{}) == True{} : Bool},
  hstep_inl: {El.Eval.step(T1B.book_inline(env, ds), t) == Some{u2} : Maybe<Bk.Term>},
  sk: Sigma<{Nat.is_le(m, np) == True{} : Bool},
    _ => {El.Eval.steps(Nat.sub(np, m), ds, u2) == Some{v} : Maybe<Bk.Term>}>,
  ih: @+n2: Nat -> @+t2: Bk.Term -> T1P.T1P.InlineEnvOk(ds, env) ->
    {Nat.is_le(n2, bp) == True{} : Bool} ->
    {El.Eval.vals(ds, v, False{}) == True{} : Bool} ->
    {El.Eval.steps(n2, ds, t2) == Some{v} : Maybe<Bk.Term>} ->
    Sigma<Nat, k => Sigma<{Nat.is_le(k, n2) == True{} : Bool},
      _ => {El.Eval.steps(k, T1B.book_inline(env, ds), t2) == Some{v} : Maybe<Bk.Term>}>>
) -> Sigma<Nat, k => Sigma<{Nat.is_le(k, 1n+np) == True{} : Bool},
  _ => {El.Eval.steps(k, T1B.book_inline(env, ds), t) == Some{v} : Maybe<Bk.Term>}>>:
  match sk:
    case Tuple{_, hrem}:
      +h_sub_le_bp = BC.BC.nat_le_trans(Nat.sub(np, m), np, bp)(BC.BC.sub_le(np, m), hle)
      T1B.complete.after_ih(np, m, ds, env, t, u2, v, hstep_inl,
        ih(Nat.sub(np, m), u2, henv, h_sub_le_bp, hval, hrem))

def T1B.complete.unpack(
  +bp: Nat, +np: Nat, +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +t: Bk.Term, +u: Bk.Term, +v: Bk.Term,
  hle: {Nat.is_le(np, bp) == True{} : Bool},
  hval: {El.Eval.vals(ds, v, False{}) == True{} : Bool},
  hnp: {El.Eval.steps(np, ds, u) == Some{v} : Maybe<Bk.Term>},
  sim: T1B.StepSim(ds, env, t, u),
  ih: @+n2: Nat -> @+t2: Bk.Term -> T1P.T1P.InlineEnvOk(ds, env) ->
    {Nat.is_le(n2, bp) == True{} : Bool} ->
    {El.Eval.vals(ds, v, False{}) == True{} : Bool} ->
    {El.Eval.steps(n2, ds, t2) == Some{v} : Maybe<Bk.Term>} ->
    Sigma<Nat, k => Sigma<{Nat.is_le(k, n2) == True{} : Bool},
      _ => {El.Eval.steps(k, T1B.book_inline(env, ds), t2) == Some{v} : Maybe<Bk.Term>}>>
) -> Sigma<Nat, k => Sigma<{Nat.is_le(k, 1n+np) == True{} : Bool},
  _ => {El.Eval.steps(k, T1B.book_inline(env, ds), t) == Some{v} : Maybe<Bk.Term>}>>:
  match sim:
    case Tuple{+u2, Tuple{+m, Tuple{hstep_inl, hm}}}:
      BP.BP.dup_eq(Bool, El.Eval.vals(ds, v, False{}), True{}, hval,
        Sigma<Nat, k => Sigma<{Nat.is_le(k, 1n+np) == True{} : Bool},
          _ => {El.Eval.steps(k, T1B.book_inline(env, ds), t) == Some{v} : Maybe<Bk.Term>}>>)(
        hval1 => hval2 =>
          T1B.complete.after_skip(bp, np, m, ds, env, henv, t, u2, v, hle, hval2, hstep_inl,
            BC.BC.steps_skip(m, np, ds, u, u2, v)(hval1, hnp, hm), ih))

def T1B.complete.step(
  +bp: Nat, +np: Nat, +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +t: Bk.Term, +v: Bk.Term,
  st: Maybe<Bk.Term>, hst: {El.Eval.step(ds, t) == st : Maybe<Bk.Term>},
  hle: {Nat.is_le(np, bp) == True{} : Bool},
  hval: {El.Eval.vals(ds, v, False{}) == True{} : Bool},
  hn: {El.Eval.run(np, ds, El.Eval.step(ds, t)) == Some{v} : Maybe<Bk.Term>},
  ih: @+n2: Nat -> @+t2: Bk.Term -> T1P.T1P.InlineEnvOk(ds, env) ->
    {Nat.is_le(n2, bp) == True{} : Bool} ->
    {El.Eval.vals(ds, v, False{}) == True{} : Bool} ->
    {El.Eval.steps(n2, ds, t2) == Some{v} : Maybe<Bk.Term>} ->
    Sigma<Nat, k => Sigma<{Nat.is_le(k, n2) == True{} : Bool},
      _ => {El.Eval.steps(k, T1B.book_inline(env, ds), t2) == Some{v} : Maybe<Bk.Term>}>>
) -> Sigma<Nat, k => Sigma<{Nat.is_le(k, 1n+np) == True{} : Bool},
  _ => {El.Eval.steps(k, T1B.book_inline(env, ds), t) == Some{v} : Maybe<Bk.Term>}>>:
  match st:
    case None{}:
      Empty.absurd(
        Sigma<Nat, k => Sigma<{Nat.is_le(k, 1n+np) == True{} : Bool},
          _ => {El.Eval.steps(k, T1B.book_inline(env, ds), t) == Some{v} : Maybe<Bk.Term>}>>,
        (%BP.BP.run_none(np, ds, v,
          Equal.trans(Maybe<Bk.Term>, El.Eval.run(np, ds, None{}), El.Eval.run(np, ds, El.Eval.step(ds, t)), Some{v},
            Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, r => El.Eval.run(np, ds, r), None{}, El.Eval.step(ds, t),
              Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), None{}, hst)), hn)) : OPr.SP.is_none_1(_); Unit{}))
    case Some{+u}:
      T1B.dup_env_ok(ds, env, henv,
        Sigma<Nat, k => Sigma<{Nat.is_le(k, 1n+np) == True{} : Bool},
          _ => {El.Eval.steps(k, T1B.book_inline(env, ds), t) == Some{v} : Maybe<Bk.Term>}>>)(
        he1 => he2 =>
          BP.BP.dup_eq(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, hst,
            Sigma<Nat, k => Sigma<{Nat.is_le(k, 1n+np) == True{} : Bool},
              _ => {El.Eval.steps(k, T1B.book_inline(env, ds), t) == Some{v} : Maybe<Bk.Term>}>>)(
            hst1 => hst2 =>
              T1B.complete.unpack(bp, np, ds, env, he2, t, u, v, hle, hval,
                Equal.trans(Maybe<Bk.Term>, El.Eval.run(np, ds, Some{u}), El.Eval.run(np, ds, El.Eval.step(ds, t)), Some{v},
                  Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, r => El.Eval.run(np, ds, r), Some{u}, El.Eval.step(ds, t),
                    Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, hst1)), hn),
                T1B.step_ds_sim(ds, env, t, u, he1)(hst2),
                ih)))

def T1B.steps_inline_complete.go(
  bound: Nat, n: Nat, +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +t: Bk.Term, +v: Bk.Term
) ->
  {Nat.is_le(n, bound) == True{} : Bool} ->
  {El.Eval.vals(ds, v, False{}) == True{} : Bool} ->
  {El.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>} ->
  Sigma<Nat, k => Sigma<{Nat.is_le(k, n) == True{} : Bool},
    _ => {El.Eval.steps(k, T1B.book_inline(env, ds), t) == Some{v} : Maybe<Bk.Term>}>>:
  match bound n:
    case 0n 0n:
      _ => _ => hn => Tuple{0n, Tuple{{==}, hn}}
    case 0n 1n+np:
      hle => _ => _ =>
        Empty.absurd(
          Sigma<Nat, k => Sigma<{Nat.is_le(k, 1n+np) == True{} : Bool},
            _ => {El.Eval.steps(k, T1B.book_inline(env, ds), t) == Some{v} : Maybe<Bk.Term>}>>,
          BP.BP.false_ne_true(hle))
    case 1n+_ 0n:
      _ => _ => hn => Tuple{0n, Tuple{{==}, hn}}
    case 1n+(+bp) 1n+(+np):
      hle => hval => hn =>
        T1B.complete.step(bp, np, ds, env, henv, t, v, El.Eval.step(ds, t), {==}, hle, hval, hn,
          +n2 => +t2 => he => hle2 => hval2 => hn2 => T1B.steps_inline_complete.go(bp, n2, ds, env, he, t2, v)(hle2, hval2, hn2))

def T1B.steps_inline_complete(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +n: Nat, +t: Bk.Term, +v: Bk.Term
) ->
  {El.Eval.vals(ds, v, False{}) == True{} : Bool} ->
  {El.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>} ->
  Sigma<Nat, k => Sigma<{Nat.is_le(k, n) == True{} : Bool},
    _ => {El.Eval.steps(k, T1B.book_inline(env, ds), t) == Some{v} : Maybe<Bk.Term>}>>:
  hval => hn =>
    T1B.steps_inline_complete.go(n, n, ds, env, henv, t, v)(IncP.Fuel.nat_le_refl(n), hval, hn)

def T1B.result_complete.pack(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +n: Nat, +t: Bk.Term, +v: Bk.Term, +o: List<&2, Word(8n)>,
  hval: {El.Eval.vals(ds, v, False{}) == True{} : Bool},
  hres: {Pg.Program.unbytes(v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  sub: Sigma<Nat, k => Sigma<{Nat.is_le(k, n) == True{} : Bool},
    _ => {El.Eval.steps(k, T1B.book_inline(env, ds), t) == Some{v} : Maybe<Bk.Term>}>>
) -> Sigma<Nat, k => Sigma<{Nat.is_le(k, n) == True{} : Bool},
  _ => {Pg.Program.result(T1B.book_inline(env, ds), El.Eval.steps(k, T1B.book_inline(env, ds), t)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>>:
  match sub:
    case Tuple{+k, Tuple{hle, hk}}:
      Tuple{k, Tuple{hle,
        (%Equal.sym(Maybe<Bk.Term>, El.Eval.steps(k, T1B.book_inline(env, ds), t), Some{v}, hk) :
          {Pg.Program.result(T1B.book_inline(env, ds), _) == Some{o} : Maybe<&2, List<&2, Word(8n)>>};
          %Equal.sym(Bool, El.Eval.vals(T1B.book_inline(env, ds), v, False{}), True{},
            T1B.vals_ds_to_inl(ds, env, henv, v, False{}, hval)) :
            {Pg.Program.result.if(_, v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>};
          hres)}}

def T1B.result_complete.val(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +n: Nat, +t: Bk.Term, +v: Bk.Term, +o: List<&2, Word(8n)>,
  b: Bool, hb: {El.Eval.vals(ds, v, False{}) == b : Bool},
  hr: {El.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>},
  hres: {Pg.Program.result.if(b, v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
) -> Sigma<Nat, k => Sigma<{Nat.is_le(k, n) == True{} : Bool},
  _ => {Pg.Program.result(T1B.book_inline(env, ds), El.Eval.steps(k, T1B.book_inline(env, ds), t)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>>:
  match b:
    case False{}:
      Empty.absurd(
        Sigma<Nat, k => Sigma<{Nat.is_le(k, n) == True{} : Bool},
          _ => {Pg.Program.result(T1B.book_inline(env, ds), El.Eval.steps(k, T1B.book_inline(env, ds), t)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>>,
        (%hres : BP.BP.is_none_2(_); Unit{}))
    case True{}:
      T1B.dup_env_ok(ds, env, henv,
        Sigma<Nat, k => Sigma<{Nat.is_le(k, n) == True{} : Bool},
          _ => {Pg.Program.result(T1B.book_inline(env, ds), El.Eval.steps(k, T1B.book_inline(env, ds), t)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>>)(
        he1 => he2 =>
          BP.BP.dup_eq(Bool, El.Eval.vals(ds, v, False{}), True{}, hb,
            Sigma<Nat, k => Sigma<{Nat.is_le(k, n) == True{} : Bool},
              _ => {Pg.Program.result(T1B.book_inline(env, ds), El.Eval.steps(k, T1B.book_inline(env, ds), t)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>>)(
            hb1 => hb2 =>
              T1B.result_complete.pack(ds, env, he1, n, t, v, o, hb1, hres,
                T1B.steps_inline_complete(ds, env, he2, n, t, v)(hb2, hr))))

def T1B.result_complete.of(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +n: Nat, +t: Bk.Term, +o: List<&2, Word(8n)>,
  r: Maybe<Bk.Term>, hr: {El.Eval.steps(n, ds, t) == r : Maybe<Bk.Term>},
  hres: {Pg.Program.result(ds, r) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
) -> Sigma<Nat, k => Sigma<{Nat.is_le(k, n) == True{} : Bool},
  _ => {Pg.Program.result(T1B.book_inline(env, ds), El.Eval.steps(k, T1B.book_inline(env, ds), t)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>>:
  match r:
    case None{}:
      Empty.absurd(
        Sigma<Nat, k => Sigma<{Nat.is_le(k, n) == True{} : Bool},
          _ => {Pg.Program.result(T1B.book_inline(env, ds), El.Eval.steps(k, T1B.book_inline(env, ds), t)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>>,
        (%hres : BP.BP.is_none_2(_); Unit{}))
    case Some{+v}:
      T1B.result_complete.val(ds, env, henv, n, t, v, o, El.Eval.vals(ds, v, False{}), {==}, hr, hres)

# THEOREM 4: Whole-book Tier-1 Data inlining preserves Program.result completeness in k <= n steps!
def T1B.book_inline_complete(
  +ds: List<&2, Bk.Def>, +env: List<&2, Opt.InlineEntry>, henv: T1P.T1P.InlineEnvOk(ds, env),
  +i: List<&2, Word(8n)>, +n: Nat, +o: List<&2, Word(8n)>,
  hres: {Pg.Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
) -> Sigma<Nat, k => Sigma<{Nat.is_le(k, n) == True{} : Bool},
  _ => {Pg.Program.result(T1B.book_inline(env, ds), El.Eval.steps(k, T1B.book_inline(env, ds), Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>>:
  T1B.result_complete.of(ds, env, henv, n, Pg.Program.start(i), o,
    El.Eval.steps(n, ds, Pg.Program.start(i)), {==}, hres)
