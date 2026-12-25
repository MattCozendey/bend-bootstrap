import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as Th
import ../claims.bend as Cl
import ./par.bend as P
import ./pars.bend as PS
import ./subst.bend as SU
import ../../Compiler/Prims/proofs/kit.bend as Pk
import ../live.bend as Lv
import ./run_live_steps.bend as LS

# A step is a reduction
# =====================
#
# Claim.reduces: each step of Eval is a run of parallel steps. A call takes one step to the
# body of its def, and one for each argument that the case tree takes.

# Spines
# ------

def par_spine(-ds: List<&2, Bk.Def>, xs: List<&2, Ev.Arg>, +f: Bk.Term, +g: Bk.Term, p: Th.Par<ds, f, g>) -> Th.Par<ds, Ev.Term.spine(xs, f), Ev.Term.spine(xs, g)>:
  match xs:
    case Nil{}:
      p
    case Con{Ev.Arg{+q, +x}, rest}:
      par_spine(ds, rest, Bk.Term.App{q, f, x}, Bk.Term.App{q, g, x}, Th.Par.app{q, f, g, x, x, p, P.refl(ds, x), {==}, {==}})

# a term is its head on its arguments
def spine_args(t: Bk.Term, +xs: List<&2, Ev.Arg>) -> {Ev.Term.spine(Ev.Term.args(t, xs), Ev.Term.head(t)) == Ev.Term.spine(xs, t) : Bk.Term}:
  match t:
    case Bk.Term.App{+q, f, +x}:
      spine_args(f, Con{Ev.Arg{q, x}, xs})
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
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
      {==}

# Walks
# -----

def walk_pars(+ds: List<&2, Bk.Def>, -t: Bk.Term, -e0: List<&2, Bk.Term>, -xs: List<&2, Ev.Arg>, -u: Bk.Term, w: LS.Walk<t, e0, xs, u>, +e: List<&2, Bk.Term>, +e2: {e0 == e : List<&2, Bk.Term>}, +xs1: List<&2, Ev.Arg>, +e1: {xs == xs1 : List<&2, Ev.Arg>}) -> Th.Pars<ds, Ev.Term.spine(xs1, Ev.Term.subst(t, e, 0n)), u>:
  match w:
    case LS.Walk.lam{+p, +f, +q, +x, +rest, hb, w, et, ex}:
      %e1 : Th.Pars<ds, Ev.Term.spine(_, Ev.Term.subst(t, e, 0n)), u>
      %Equal.sym(Bk.Term, t, Bk.Term.Lam{p, f}, et) : Th.Pars<ds, Ev.Term.spine(xs, Ev.Term.subst(_, e, 0n)), u>
      %Equal.sym(List<&2, Ev.Arg>, xs, Con{Ev.Arg{q, x}, rest}, ex) : Th.Pars<ds, Ev.Term.spine(_, Ev.Term.subst(Bk.Term.Lam{p, f}, e, 0n)), u>
      Th.Pars.step{Ev.Term.spine(rest, Ev.Term.subst(f, Con{x, e}, 0n)), par_spine(ds, rest, Bk.Term.App{q, Bk.Term.Lam{p, Ev.Term.subst(f, e, 1n)}, x}, Ev.Term.subst(f, Con{x, e}, 0n), Th.Par.beta{q, p, Ev.Term.subst(f, e, 1n), Ev.Term.subst(f, e, 1n), x, x, P.refl(ds, Ev.Term.subst(f, e, 1n)), P.refl(ds, x), {==}, Equal.sym(Bk.Term, Ev.Term.inst(Ev.Term.subst(f, e, 1n), x), Ev.Term.subst(f, Con{x, e}, 0n), SU.subst_inst(f, e, x))}), walk_pars(ds, f, Con{x, e0}, rest, u, w, Con{x, e}, Equal.cong(List<&2, Bk.Term>, List<&2, Bk.Term>, z => Con{x, z}, e0, e, e2), rest, {==})}
    case LS.Walk.prj{+h, +q, +r, +a, +b, +rest, hq, w, et, ex}:
      %e1 : Th.Pars<ds, Ev.Term.spine(_, Ev.Term.subst(t, e, 0n)), u>
      %Equal.sym(Bk.Term, t, Bk.Term.Prj{h}, et) : Th.Pars<ds, Ev.Term.spine(xs, Ev.Term.subst(_, e, 0n)), u>
      %Equal.sym(List<&2, Ev.Arg>, xs, Con{Ev.Arg{q, Bk.Term.Tup{r, a, b}}, rest}, ex) : Th.Pars<ds, Ev.Term.spine(_, Ev.Term.subst(Bk.Term.Prj{h}, e, 0n)), u>
      +h1 = Ev.Term.subst(h, e, 0n)
      Th.Pars.step{Ev.Term.spine(rest, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h1, a}, b}), par_spine(ds, rest, Bk.Term.App{q, Bk.Term.Prj{h1}, Bk.Term.Tup{r, a, b}}, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h1, a}, b}, Th.Par.split{q, r, h1, h1, a, a, b, b, P.refl(ds, h1), P.refl(ds, a), P.refl(ds, b), {==}, {==}}), walk_pars(ds, h, e0, Con{Ev.Arg{Ev.Quan.fld(r, q), a}, Con{Ev.Arg{q, b}, rest}}, u, w, e, e2, Con{Ev.Arg{Ev.Quan.fld(r, q), a}, Con{Ev.Arg{q, b}, rest}}, {==})}
    case LS.Walk.hit{+k, +h, +m, +q, +rest, hq, w, et, ex}:
      %e1 : Th.Pars<ds, Ev.Term.spine(_, Ev.Term.subst(t, e, 0n)), u>
      %Equal.sym(Bk.Term, t, Bk.Term.Mat{k, h, m}, et) : Th.Pars<ds, Ev.Term.spine(xs, Ev.Term.subst(_, e, 0n)), u>
      %Equal.sym(List<&2, Ev.Arg>, xs, Con{Ev.Arg{q, Bk.Term.Lab{k}}, rest}, ex) : Th.Pars<ds, Ev.Term.spine(_, Ev.Term.subst(Bk.Term.Mat{k, h, m}, e, 0n)), u>
      +h1 = Ev.Term.subst(h, e, 0n)
      +m1 = Ev.Term.subst(m, e, 0n)
      Th.Pars.step{Ev.Term.spine(rest, h1), par_spine(ds, rest, Bk.Term.App{q, Bk.Term.Mat{k, h1, m1}, Bk.Term.Lab{k}}, h1, Th.Par.hit{q, k, h1, m1, P.refl(ds, h1), {==}}), walk_pars(ds, h, e0, rest, u, w, e, e2, rest, {==})}
    case LS.Walk.miss{+k, +h, +m, +q, +j, +rest, hj, hq, w, et, ex}:
      %e1 : Th.Pars<ds, Ev.Term.spine(_, Ev.Term.subst(t, e, 0n)), u>
      %Equal.sym(Bk.Term, t, Bk.Term.Mat{k, h, m}, et) : Th.Pars<ds, Ev.Term.spine(xs, Ev.Term.subst(_, e, 0n)), u>
      %Equal.sym(List<&2, Ev.Arg>, xs, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}, ex) : Th.Pars<ds, Ev.Term.spine(_, Ev.Term.subst(Bk.Term.Mat{k, h, m}, e, 0n)), u>
      +h1 = Ev.Term.subst(h, e, 0n)
      +m1 = Ev.Term.subst(m, e, 0n)
      Th.Pars.step{Ev.Term.spine(rest, Bk.Term.App{q, m1, Bk.Term.Lab{j}}), par_spine(ds, rest, Bk.Term.App{q, Bk.Term.Mat{k, h1, m1}, Bk.Term.Lab{j}}, Bk.Term.App{q, m1, Bk.Term.Lab{j}}, Th.Par.miss{q, j, k, h1, m1, m1, P.refl(ds, m1), hj, {==}, {==}}), walk_pars(ds, m, e0, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}, u, w, e, e2, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}, {==})}
    case LS.Walk.app{+q, +f, +v, hn, w, et}:
      %Equal.sym(Bk.Term, t, Bk.Term.App{q, f, Bk.Term.Var{v}}, et) : Th.Pars<ds, Ev.Term.spine(xs1, Ev.Term.subst(_, e, 0n)), u>
      walk_pars(ds, f, e0, Con{Ev.Arg{q, Ev.Env.sub(e0, v)}, xs}, u, w, e, e2, Con{Ev.Arg{q, Ev.Env.sub(e, v)}, xs1}, (%e1 : {Con{Ev.Arg{q, Ev.Env.sub(e0, v)}, xs} == Con{Ev.Arg{q, Ev.Env.sub(e, v)}, _} : List<&2, Ev.Arg>}; %e2 : {Con{Ev.Arg{q, Ev.Env.sub(e0, v)}, xs} == Con{Ev.Arg{q, Ev.Env.sub(_, v)}, xs} : List<&2, Ev.Arg>}; {==}))
    case LS.Walk.done{hn, eu}:
      %e1 : Th.Pars<ds, Ev.Term.spine(_, Ev.Term.subst(t, e, 0n)), u>
      %e2 : Th.Pars<ds, Ev.Term.spine(xs, Ev.Term.subst(t, _, 0n)), u>
      Th.Pars.refl{Equal.sym(Bk.Term, u, Ev.Term.spine(xs, Ev.Term.subst(t, e0, 0n)), eu)}

# Calls
# -----

def Get.Closed(m: Maybe<Bk.Def>) -> Type:
  match m:
    case Some{Bk.Def{_, _, v, _}}:
      {Th.Term.is_closed(v, 0n) == True{} : Bool}
    case None{}:
      Unit

def get_closed.at(b: Bool, +d: Bk.Def, m: Maybe<Bk.Def>, h: Get.Closed(Some{d}), r: Get.Closed(m)) -> Get.Closed(Ev.Book.get.if(b, d, m)):
  match b:
    case True{}:
      h
    case False{}:
      r

# the body of each def of a live book is closed
def get_closed(rest: List<&2, Bk.Def>, +i: Nat, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +h: {Cl.Defs.are_live(rest, i, ds) == True{} : Bool}) -> Get.Closed(Ev.Book.get(rest, k)):
  match rest:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+n, +T, +v, +o}, +tail}:
      +a = Th.Term.is_closed(v, 0n)
      +b = Lv.Def.is_live(ds, i, v)
      +c = Cl.Defs.are_live(tail, 1n+i, ds)
      get_closed.at(Sd.Name.is_eq(n, k), Bk.Def{n, T, v, o}, Ev.Book.get(tail, k), K.and.l(a, b, K.and.l(a && b, c, h)), get_closed(tail, 1n+i, ds, k, K.and.r(a && b, c, h)))

def call_pars(+ds: List<&2, Bk.Def>, +book: {Cl.Book.is_live(ds) == True{} : Bool}, +t: Bk.Term, -u: Bk.Term, +k: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool, hh: {Ev.Term.head(t) == Bk.Term.Ref{k} : Bk.Term}, +hd: {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}, w: LS.Walk<v, Nil{}, Ev.Term.args(t, Nil{}), u>) -> Th.Pars<ds, t, u>:
  +xs = Ev.Term.args(t, Nil{})
  %(spine_args(t, Nil{})) : Th.Pars<ds, _, u>
  %Equal.sym(Bk.Term, Ev.Term.head(t), Bk.Term.Ref{k}, hh) : Th.Pars<ds, Ev.Term.spine(xs, _), u>
  Th.Pars.step{Ev.Term.spine(xs, v), par_spine(ds, xs, Bk.Term.Ref{k}, v, Th.Par.delta{k, n, T, o, hd, (%hd : Get.Closed(_); get_closed(ds, 0n, ds, k, book)), {==}}), (%Equal.sym(Bk.Term, v, Ev.Term.subst(v, Nil{}, 0n), SU.subst_nil(v, 0n)) : Th.Pars<ds, Ev.Term.spine(xs, _), u>; walk_pars(ds, v, Nil{}, xs, u, w, Nil{}, {==}, xs, {==}))}

# Steps
# -----

def Read.Is(m: Maybe<Bk.Quan>) -> Type:
  match m:
    case Some{_}:
      Empty
    case None{}:
      Unit

def Read.or(m: Maybe<Bk.Quan>) -> Bk.Quan:
  match m:
    case Some{q}:
      q
    case None{}:
      Bk.Quan.Q0{}

def none_some(-X: Data, -q: Bk.Quan, h: {None{} == Some{q} : Maybe<Bk.Quan>}) -> X:
  Empty.absurd(X, (%h : Read.Is(_); Unit{}))

def Read.r2(+k: List<&2, Word(8n)>) -> Maybe<Bk.Quan>:
  Ev.Quan.read.if(Sd.Name.is_eq(k, Ev.Quan.name(Bk.Quan.Q2{})), Bk.Quan.Q2{}, None{})

def Read.r1(+k: List<&2, Word(8n)>) -> Maybe<Bk.Quan>:
  Ev.Quan.read.if(Sd.Name.is_eq(k, Ev.Quan.name(Bk.Quan.Q1{})), Bk.Quan.Q1{}, Read.r2(k))

def read_name.if(b: Bool, +k: List<&2, Word(8n)>, +q: Bk.Quan, +p: Bk.Quan, r: Maybe<Bk.Quan>, eb: {Sd.Name.is_eq(k, Ev.Quan.name(q)) == b : Bool}, h: {Ev.Quan.read.if(b, q, r) == Some{p} : Maybe<Bk.Quan>}, f: @x: {r == Some{p} : Maybe<Bk.Quan>} -> {k == Ev.Quan.name(p) : List<&2, Word(8n)>}) -> {k == Ev.Quan.name(p) : List<&2, Word(8n)>}:
  match b:
    case True{}:
      %Equal.cong(Maybe<Bk.Quan>, Bk.Quan, Read.or, Some{q}, Some{p}, h) : {k == Ev.Quan.name(_) : List<&2, Word(8n)>}
      Pk.name.eq(k, Ev.Quan.name(q), eb)
    case False{}:
      f(h)

# a label that reads as the quantity p is the name of p
def read_name(+k: List<&2, Word(8n)>, +p: Bk.Quan, h: {Ev.Quan.read(k) == Some{p} : Maybe<Bk.Quan>}) -> {k == Ev.Quan.name(p) : List<&2, Word(8n)>}:
  read_name.if(Sd.Name.is_eq(k, Ev.Quan.name(Bk.Quan.Q0{})), k, Bk.Quan.Q0{}, p, Read.r1(k), {==}, h, h1 => read_name.if(Sd.Name.is_eq(k, Ev.Quan.name(Bk.Quan.Q1{})), k, Bk.Quan.Q1{}, p, Read.r2(k), {==}, h1, h2 => read_name.if(Sd.Name.is_eq(k, Ev.Quan.name(Bk.Quan.Q2{})), k, Bk.Quan.Q2{}, p, None{}, {==}, h2, h3 => none_some({k == Ev.Quan.name(p) : List<&2, Word(8n)>}, p, h3))))

def meet_quan(p: Bk.Quan, q: Bk.Quan) -> {Th.Term.qmin(Th.Term.quan(p), Th.Term.quan(q)) == Th.Term.quan(Ev.Quan.min(p, q)) : Bk.Term}:
  match p q:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      {==}

def step_pars(+ds: List<&2, Bk.Def>, +book: {Cl.Book.is_live(ds) == True{} : Bool}, -t: Bk.Term, -u: Bk.Term, s: LS.Step<ds, t, u>, +t1: Bk.Term, +e1: {t == t1 : Bk.Term}) -> Th.Pars<ds, t1, u>:
  match s:
    case LS.Step.ann{+x, +T, et, eu}:
      %e1 : Th.Pars<ds, _, u>
      %Equal.sym(Bk.Term, u, x, eu) : Th.Pars<ds, t, _>
      %Equal.sym(Bk.Term, t, Bk.Term.Ann{x, T}, et) : Th.Pars<ds, _, x>
      P.one(ds, Bk.Term.Ann{x, T}, x, Th.Par.unann{x, T, P.refl(ds, x), {==}})
    case LS.Step.app_f{+q, +f, +g, +x, s, et, eu}:
      %e1 : Th.Pars<ds, _, u>
      %Equal.sym(Bk.Term, u, Bk.Term.App{q, g, x}, eu) : Th.Pars<ds, t, _>
      %Equal.sym(Bk.Term, t, Bk.Term.App{q, f, x}, et) : Th.Pars<ds, _, Bk.Term.App{q, g, x}>
      PS.app_f(ds, q, x, f, g, step_pars(ds, book, f, g, s, f, {==}), f, {==})
    case LS.Step.app_x{+q, +f, +x, +y, vf, hq, s, et, eu}:
      %e1 : Th.Pars<ds, _, u>
      %Equal.sym(Bk.Term, u, Bk.Term.App{q, f, y}, eu) : Th.Pars<ds, t, _>
      %Equal.sym(Bk.Term, t, Bk.Term.App{q, f, x}, et) : Th.Pars<ds, _, Bk.Term.App{q, f, y}>
      PS.app_x(ds, q, f, x, y, step_pars(ds, book, x, y, s, x, {==}), x, {==})
    case LS.Step.let_v{+q, +v, +w, +f, hq, s, et, eu}:
      %e1 : Th.Pars<ds, _, u>
      %Equal.sym(Bk.Term, u, Bk.Term.Let{q, w, f}, eu) : Th.Pars<ds, t, _>
      %Equal.sym(Bk.Term, t, Bk.Term.Let{q, v, f}, et) : Th.Pars<ds, _, Bk.Term.Let{q, w, f}>
      PS.let_v(ds, q, f, v, w, step_pars(ds, book, v, w, s, v, {==}), v, {==})
    case LS.Step.tup_a{+q, +a, +c, +b, hq, s, et, eu}:
      %e1 : Th.Pars<ds, _, u>
      %Equal.sym(Bk.Term, u, Bk.Term.Tup{q, c, b}, eu) : Th.Pars<ds, t, _>
      %Equal.sym(Bk.Term, t, Bk.Term.Tup{q, a, b}, et) : Th.Pars<ds, _, Bk.Term.Tup{q, c, b}>
      PS.tup_a(ds, q, b, a, c, step_pars(ds, book, a, c, s, a, {==}), a, {==})
    case LS.Step.tup_b{+q, +a, +b, +c, va, s, et, eu}:
      %e1 : Th.Pars<ds, _, u>
      %Equal.sym(Bk.Term, u, Bk.Term.Tup{q, a, c}, eu) : Th.Pars<ds, t, _>
      %Equal.sym(Bk.Term, t, Bk.Term.Tup{q, a, b}, et) : Th.Pars<ds, _, Bk.Term.Tup{q, a, c}>
      PS.tup_b(ds, q, a, b, c, step_pars(ds, book, b, c, s, b, {==}), b, {==})
    case LS.Step.rwt{+e, +c, +Q, +f, s, et, eu}:
      %e1 : Th.Pars<ds, _, u>
      %Equal.sym(Bk.Term, u, Bk.Term.Rwt{c, Q, f}, eu) : Th.Pars<ds, t, _>
      %Equal.sym(Bk.Term, t, Bk.Term.Rwt{e, Q, f}, et) : Th.Pars<ds, _, Bk.Term.Rwt{c, Q, f}>
      PS.rwt_e(ds, Q, f, e, c, step_pars(ds, book, e, c, s, e, {==}), e, {==})
    case LS.Step.min_a{+a, +c, +b, s, et, eu}:
      %e1 : Th.Pars<ds, _, u>
      %Equal.sym(Bk.Term, u, Bk.Term.Min{c, b}, eu) : Th.Pars<ds, t, _>
      %Equal.sym(Bk.Term, t, Bk.Term.Min{a, b}, et) : Th.Pars<ds, _, Bk.Term.Min{c, b}>
      PS.min_a(ds, b, a, c, step_pars(ds, book, a, c, s, a, {==}), a, {==})
    case LS.Step.min_b{+a, +b, +c, va, s, et, eu}:
      %e1 : Th.Pars<ds, _, u>
      %Equal.sym(Bk.Term, u, Bk.Term.Min{a, c}, eu) : Th.Pars<ds, t, _>
      %Equal.sym(Bk.Term, t, Bk.Term.Min{a, b}, et) : Th.Pars<ds, _, Bk.Term.Min{a, c}>
      PS.min_b(ds, a, b, c, step_pars(ds, book, b, c, s, b, {==}), b, {==})
    case LS.Step.beta{+p, +f, +q, +x, vx, hb, et, eu}:
      %e1 : Th.Pars<ds, _, u>
      %Equal.sym(Bk.Term, u, Ev.Term.inst(f, x), eu) : Th.Pars<ds, t, _>
      %Equal.sym(Bk.Term, t, Bk.Term.App{q, Bk.Term.Lam{p, f}, x}, et) : Th.Pars<ds, _, Ev.Term.inst(f, x)>
      P.one(ds, Bk.Term.App{q, Bk.Term.Lam{p, f}, x}, Ev.Term.inst(f, x), Th.Par.beta{q, p, f, f, x, x, P.refl(ds, f), P.refl(ds, x), {==}, {==}})
    case LS.Step.split{+h, +q, +r, +a, +b, vx, hq, et, eu}:
      %e1 : Th.Pars<ds, _, u>
      %Equal.sym(Bk.Term, u, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h, a}, b}, eu) : Th.Pars<ds, t, _>
      P.one(ds, t, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h, a}, b}, Th.Par.split{q, r, h, h, a, a, b, b, P.refl(ds, h), P.refl(ds, a), P.refl(ds, b), et, {==}})
    case LS.Step.hit{+k, +h, +m, +q, hq, et, eu}:
      %e1 : Th.Pars<ds, _, u>
      %Equal.sym(Bk.Term, u, h, eu) : Th.Pars<ds, t, _>
      P.one(ds, t, h, Th.Par.hit{q, k, h, m, P.refl(ds, h), et})
    case LS.Step.miss{+k, +h, +m, +q, +j, hj, hq, et, eu}:
      %e1 : Th.Pars<ds, _, u>
      %Equal.sym(Bk.Term, u, Bk.Term.App{q, m, Bk.Term.Lab{j}}, eu) : Th.Pars<ds, t, _>
      P.one(ds, t, Bk.Term.App{q, m, Bk.Term.Lab{j}}, Th.Par.miss{q, j, k, h, m, m, P.refl(ds, m), hj, et, {==}})
    case LS.Step.call{+k, +n, +T, +v, +o, hh, +hd, va, w}:
      call_pars(ds, book, t1, u, k, n, T, v, o, (%e1 : {Ev.Term.head(_) == Bk.Term.Ref{k} : Bk.Term}; hh), hd, (%e1 : LS.Walk<v, Nil{}, Ev.Term.args(_, Nil{}), u>; w))
    case LS.Step.unlet{+q, +v, +f, vv, hf, et, eu}:
      %e1 : Th.Pars<ds, _, u>
      %Equal.sym(Bk.Term, u, Ev.Term.inst(f, v), eu) : Th.Pars<ds, t, _>
      P.one(ds, t, Ev.Term.inst(f, v), Th.Par.unlet{q, v, v, f, f, P.refl(ds, v), P.refl(ds, f), et, {==}})
    case LS.Step.cast{+Q, +f, et, eu}:
      %e1 : Th.Pars<ds, _, u>
      %Equal.sym(Bk.Term, u, f, eu) : Th.Pars<ds, t, _>
      P.one(ds, t, f, Th.Par.cast{Q, f, P.refl(ds, f), et})
    case LS.Step.meet{+i, +j, +p, +q, hi, hj, et, eu}:
      %e1 : Th.Pars<ds, _, u>
      %Equal.sym(Bk.Term, u, Bk.Term.Lab{Ev.Quan.name(Ev.Quan.min(p, q))}, eu) : Th.Pars<ds, t, _>
      P.one(ds, t, Bk.Term.Lab{Ev.Quan.name(Ev.Quan.min(p, q))}, Th.Par.meet{Bk.Term.Lab{i}, Bk.Term.Lab{i}, Bk.Term.Lab{j}, Bk.Term.Lab{j}, P.refl(ds, Bk.Term.Lab{i}), P.refl(ds, Bk.Term.Lab{j}), et, (%Equal.sym(List<&2, Word(8n)>, i, Ev.Quan.name(p), read_name(i, p, hi)) : {Bk.Term.Lab{Ev.Quan.name(Ev.Quan.min(p, q))} == Th.Term.qmin(Bk.Term.Lab{_}, Bk.Term.Lab{j}) : Bk.Term}; %Equal.sym(List<&2, Word(8n)>, j, Ev.Quan.name(q), read_name(j, q, hj)) : {Bk.Term.Lab{Ev.Quan.name(Ev.Quan.min(p, q))} == Th.Term.qmin(Bk.Term.Lab{Ev.Quan.name(p)}, Bk.Term.Lab{_}) : Bk.Term}; Equal.sym(Bk.Term, Th.Term.qmin(Th.Term.quan(p), Th.Term.quan(q)), Th.Term.quan(Ev.Quan.min(p, q)), meet_quan(p, q)))})

# (Lean: eval_pars)
def reduces() -> Cl.Claim.reduces():
  ds => book => t => u => step => step_pars(ds, book, t, u, LS.step_rel(ds, t, u, step), t, {==})
