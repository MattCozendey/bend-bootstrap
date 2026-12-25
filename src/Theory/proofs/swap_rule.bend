import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as Th
import ../live.bend as Lv
import ../claims.bend as Cl
import ../swaps.bend as Sw
import ./meta_subst.bend as MS
import ./run_live_alive.bend as A
import ./run_live_subst.bend as Sb
import ./run_ends_size.bend as Z
import ../ends.bend as En
import ../rewrites.bend as Rw
import ./typed_data.bend as TD
import ./typed_open.bend as TO
import ./subst.bend as S
import ./run_type_fits.bend as RF
import ./run_type_gen.bend as RG
import ./run_type.bend as RT
import ./run_live.bend as RL
import ./run_ends.bend as RE
import ./run_rewrite.bend as RW
import ./swap_subst.bend as SS
import ./swap_keeps.bend as SK

# A call of slow flips to the other side of its law
# =================================================

# The arguments of the law
# ------------------------

# the arguments xs of slow, at the quantities of the law
def Law.args(bs: List<&2, Sw.Bind>, xs: List<&2, Ev.Arg>) -> List<&2, Ev.Arg>:
  match bs xs:
    case Con{Sw.Bind{r, _, _}, rest} Con{Ev.Arg{_, x}, more}:
      Con{Ev.Arg{r, x}, Law.args(rest, more)}
    case _ _:
      Nil{}

def quan.eq(q: Bk.Quan, p: Bk.Quan, h: {Th.Quan.is_eq(q, p) == True{} : Bool}) -> {q == p : Bk.Quan}:
  match q p:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      K.ff({Bk.Quan.Q0{} == Bk.Quan.Q1{} : Bk.Quan}, h)
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      K.ff({Bk.Quan.Q0{} == Bk.Quan.Q2{} : Bk.Quan}, h)
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      K.ff({Bk.Quan.Q1{} == Bk.Quan.Q0{} : Bk.Quan}, h)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      K.ff({Bk.Quan.Q1{} == Bk.Quan.Q2{} : Bk.Quan}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      K.ff({Bk.Quan.Q2{} == Bk.Quan.Q0{} : Bk.Quan}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      K.ff({Bk.Quan.Q2{} == Bk.Quan.Q1{} : Bk.Quan}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      {==}

def env_skip(xs: List<&2, Ev.Arg>, -e: List<&2, Bk.Term>, +j: Nat) -> {Ev.Env.sub(Sw.Args.env(xs, e), Nat.add(List.length(&2, Ev.Arg, xs), j)) == Ev.Env.sub(e, j) : Bk.Term}:
  match xs:
    case Nil{}:
      {==}
    case Con{Ev.Arg{q, x}, +rest}:
      %K.add.succ(List.length(&2, Ev.Arg, rest), j) : {Ev.Env.sub(Sw.Args.env(rest, Con{x, e}), _) == Ev.Env.sub(e, j) : Bk.Term}
      env_skip(rest, Con{x, e}, 1n+j)

def env_at(+bs: List<&2, Sw.Bind>, +xs: List<&2, Ev.Arg>, -e: List<&2, Bk.Term>, -x: Bk.Term, full: {Sw.Binds.take(bs, xs) == True{} : Bool}) -> {Ev.Env.sub(Sw.Args.env(xs, Con{x, e}), List.length(&2, Sw.Bind, bs)) == x : Bk.Term}:
  %Equal.sym(Nat, List.length(&2, Sw.Bind, bs), List.length(&2, Ev.Arg, xs), SS.take.len(bs, xs, full)) : {Ev.Env.sub(Sw.Args.env(xs, Con{x, e}), _) == x : Bk.Term}
  %K.add.zero(List.length(&2, Ev.Arg, xs)) : {Ev.Env.sub(Sw.Args.env(xs, Con{x, e}), _) == x : Bk.Term}
  env_skip(xs, Con{x, e}, 0n)

# the variables of slow's arguments, with the arguments put in
def args_back(bs: List<&2, Sw.Bind>, xs: List<&2, Ev.Arg>, -f: Bk.Term, -e: List<&2, Bk.Term>, +full: {Sw.Binds.take(bs, xs) == True{} : Bool}) -> {Ev.Term.subst(Ev.Term.spine(Sw.Binds.args(bs), f), Sw.Args.env(xs, e), 0n) == Ev.Term.spine(xs, Ev.Term.subst(f, Sw.Args.env(xs, e), 0n)) : Bk.Term}:
  match bs xs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+y, +more}:
      K.ff({Ev.Term.subst(Ev.Term.spine(Sw.Binds.args(Nil{}), f), Sw.Args.env(Con{y, more}, e), 0n) == Ev.Term.spine(Con{y, more}, Ev.Term.subst(f, Sw.Args.env(Con{y, more}, e), 0n)) : Bk.Term}, full)
    case Con{Sw.Bind{+r, +q, +D}, +rest} Nil{}:
      K.ff({Ev.Term.subst(Ev.Term.spine(Sw.Binds.args(Con{Sw.Bind{r, q, D}, rest}), f), Sw.Args.env(Nil{}, e), 0n) == Ev.Term.spine(Nil{}, Ev.Term.subst(f, Sw.Args.env(Nil{}, e), 0n)) : Bk.Term}, full)
    case Con{Sw.Bind{+r, +q, +D}, +rest} Con{Ev.Arg{+p, +x}, +more}:
      +hq = {K.and.l(Th.Quan.is_eq(q, p), Sw.Binds.take(rest, more), full) : {Th.Quan.is_eq(q, p) == True{} : Bool}}
      +hr = {K.and.r(Th.Quan.is_eq(q, p), Sw.Binds.take(rest, more), full) : {Sw.Binds.take(rest, more) == True{} : Bool}}
      %quan.eq(q, p, hq) : {Ev.Term.subst(Ev.Term.spine(Sw.Binds.args(rest), Bk.Term.App{q, f, Bk.Term.Var{List.length(&2, Sw.Bind, rest)}}), Sw.Args.env(more, Con{x, e}), 0n) == Ev.Term.spine(more, Bk.Term.App{_, Ev.Term.subst(f, Sw.Args.env(more, Con{x, e}), 0n), x}) : Bk.Term}
      %env_at(rest, more, e, x, hr) : {Ev.Term.subst(Ev.Term.spine(Sw.Binds.args(rest), Bk.Term.App{q, f, Bk.Term.Var{List.length(&2, Sw.Bind, rest)}}), Sw.Args.env(more, Con{x, e}), 0n) == Ev.Term.spine(more, Bk.Term.App{q, Ev.Term.subst(f, Sw.Args.env(more, Con{x, e}), 0n), _}) : Bk.Term}
      args_back(rest, more, Bk.Term.App{q, f, Bk.Term.Var{List.length(&2, Sw.Bind, rest)}}, Con{x, e}, hr)

# The types of the call
# ---------------------

def least_spine(-ds: List<&2, Bk.Def>, bs: List<&2, Sw.Bind>, xs: List<&2, Ev.Arg>, +f: Bk.Term, +R: Bk.Term, +e: List<&2, Bk.Term>, +full: {Sw.Binds.take(bs, xs) == True{} : Bool}, l: SK.Least<ds, f, Ev.Term.subst(Sw.Binds.fun(bs, R), e, 0n)>) -> SK.Least<ds, Ev.Term.spine(xs, f), Ev.Term.subst(R, Sw.Args.env(xs, e), 0n)>:
  match bs xs:
    case Nil{} Nil{}:
      l
    case Nil{} Con{+y, +more}:
      K.ff(SK.Least<ds, Ev.Term.spine(Con{y, more}, f), Ev.Term.subst(R, Sw.Args.env(Con{y, more}, e), 0n)>, full)
    case Con{Sw.Bind{+r, +q, +D}, +rest} Nil{}:
      K.ff(SK.Least<ds, Ev.Term.spine(Nil{}, f), Ev.Term.subst(R, Sw.Args.env(Nil{}, e), 0n)>, full)
    case Con{Sw.Bind{+r, +q, +D}, +rest} Con{Ev.Arg{+p, +x}, +more}:
      +hq = {K.and.l(Th.Quan.is_eq(q, p), Sw.Binds.take(rest, more), full) : {Th.Quan.is_eq(q, p) == True{} : Bool}}
      +hr = {K.and.r(Th.Quan.is_eq(q, p), Sw.Binds.take(rest, more), full) : {Sw.Binds.take(rest, more) == True{} : Bool}}
      %quan.eq(q, p, hq) : SK.Least<ds, Ev.Term.spine(more, Bk.Term.App{_, f, x}), Ev.Term.subst(R, Sw.Args.env(more, Con{x, e}), 0n)>
      least_spine(ds, rest, more, Bk.Term.App{q, f, x}, R, Con{x, e}, hr, SK.Least.app{q, f, x, Ev.Term.subst(D, e, 0n), Ev.Term.subst(Sw.Binds.fun(rest, R), e, 1n), l, {==}, Equal.sym(Bk.Term, Ev.Term.inst(Ev.Term.subst(Sw.Binds.fun(rest, R), e, 1n), x), Ev.Term.subst(Sw.Binds.fun(rest, R), Con{x, e}, 0n), S.subst_inst(Sw.Binds.fun(rest, R), e, x))})

type Has<-ds: List<&2, Bk.Def>, -f: Bk.Term> is Data:
  Has{U: Bk.Term, p: TD.TypedD<ds, Nil{}, f, U>}

def has_fun(-ds: List<&2, Bk.Def>, +q: Bk.Quan, -f: Bk.Term, -x: Bk.Term, -U: Bk.Term, y: RG.Typed<ds, Nil{}, Bk.Term.App{q, f, x}, U>) -> Has<ds, f>:
  match y:
    case RG.Typed{+U0, RG.GenApp{+A, +C, pf, _, _}, _}:
      Has{Bk.Term.All{q, A, C}, pf}

def has_at(-ds: List<&2, Bk.Def>, +q: Bk.Quan, -f: Bk.Term, -x: Bk.Term, y: Has<ds, Bk.Term.App{q, f, x}>) -> Has<ds, f>:
  match y:
    case Has{+U, p}:
      has_fun(ds, q, f, x, U, RG.gen(ds, Nil{}, Bk.Term.App{q, f, x}, U, p, U, {==}))

# the front of a typed call is typed
def front(-ds: List<&2, Bk.Def>, xs: List<&2, Ev.Arg>, -f: Bk.Term, h: Has<ds, Ev.Term.spine(xs, f)>) -> Has<ds, f>:
  match xs:
    case Nil{}:
      h
    case Con{Ev.Arg{+q, +x}, rest}:
      has_at(ds, q, f, x, front(ds, rest, Bk.Term.App{q, f, x}, h))

def dom_fits(+ds: List<&2, Bk.Def>, -x: Bk.Term, -q: Bk.Quan, +D: Bk.Term, -B: Bk.Term, +A: Bk.Term, -C: Bk.Term, px: TD.TypedD<ds, Nil{}, x, A>, y: RF.AllFits<ds, q, D, B, q, A, C>) -> TD.TypedD<ds, Nil{}, x, D>:
  match y:
    case RF.AllFits{_, pA, _}:
      TO.typed_fits(ds, Nil{}, x, A, D, px, pA)

def dom_gen(+ds: List<&2, Bk.Def>, +q: Bk.Quan, -f: Bk.Term, -x: Bk.Term, +D: Bk.Term, +B: Bk.Term, -U: Bk.Term, l: SK.Least<ds, f, Bk.Term.All{q, D, B}>, y: RG.Typed<ds, Nil{}, Bk.Term.App{q, f, x}, U>) -> TD.TypedD<ds, Nil{}, x, D>:
  match y:
    case RG.Typed{+U0, RG.GenApp{+A, +C, pf, px, _}, _}:
      dom_fits(ds, x, q, D, B, A, C, px, RF.fits_all(ds, q, D, B, q, A, C, SK.least_fits(ds, f, Bk.Term.All{q, D, B}, l, Nil{}, Bk.Term.All{q, A, C}, pf)))

# the argument x of a typed call has the type that slow asks
def dom(+ds: List<&2, Bk.Def>, +q: Bk.Quan, -f: Bk.Term, -x: Bk.Term, +D: Bk.Term, +B: Bk.Term, l: SK.Least<ds, f, Bk.Term.All{q, D, B}>, y: Has<ds, Bk.Term.App{q, f, x}>) -> TD.TypedD<ds, Nil{}, x, D>:
  match y:
    case Has{+U, p}:
      dom_gen(ds, q, f, x, D, B, U, l, RG.gen(ds, Nil{}, Bk.Term.App{q, f, x}, U, p, U, {==}))

# the law, at the arguments of slow, is its equation
def law_at(+ds: List<&2, Bk.Def>, bs: List<&2, Sw.Bind>, xs: List<&2, Ev.Arg>, +f: Bk.Term, +R: Bk.Term, +E: Bk.Term, +e: List<&2, Bk.Term>, -a: Bk.Term, -c: Bk.Term, -A: Bk.Term, eE: {Ev.Term.subst(E, Sw.Args.env(xs, e), 0n) == Bk.Term.Eql{a, c, A} : Bk.Term}, +full: {Sw.Binds.take(bs, xs) == True{} : Bool}, +l: SK.Least<ds, f, Ev.Term.subst(Sw.Binds.fun(bs, R), e, 0n)>, +h: Has<ds, Ev.Term.spine(xs, f)>) -> Rw.Equation.At(ds, Law.args(bs, xs), Ev.Term.subst(Sw.Binds.law(bs, E), e, 0n), a, c, A):
  match bs xs:
    case Nil{} Nil{}:
      eE
    case Nil{} Con{+y, +more}:
      K.ff(Rw.Equation.At(ds, Law.args(Nil{}, Con{y, more}), Ev.Term.subst(Sw.Binds.law(Nil{}, E), e, 0n), a, c, A), full)
    case Con{Sw.Bind{+r, +q, +D}, +rest} Nil{}:
      K.ff(Rw.Equation.At(ds, Law.args(Con{Sw.Bind{r, q, D}, rest}, Nil{}), Ev.Term.subst(Sw.Binds.law(Con{Sw.Bind{r, q, D}, rest}, E), e, 0n), a, c, A), full)
    case Con{Sw.Bind{+r, +q, +D}, +rest} Con{Ev.Arg{+p, +x}, +more}:
      +hq = {K.and.l(Th.Quan.is_eq(q, p), Sw.Binds.take(rest, more), full) : {Th.Quan.is_eq(q, p) == True{} : Bool}}
      +hr = {K.and.r(Th.Quan.is_eq(q, p), Sw.Binds.take(rest, more), full) : {Sw.Binds.take(rest, more) == True{} : Bool}}
      +h2 = {(%Equal.sym(Bk.Quan, q, p, quan.eq(q, p, hq)) : Has<ds, Ev.Term.spine(more, Bk.Term.App{_, f, x})>; h) : Has<ds, Ev.Term.spine(more, Bk.Term.App{q, f, x})>}
      (Ev.Term.subst(D, e, 0n), (Ev.Term.subst(Sw.Binds.law(rest, E), e, 1n), ({==}, (dom(ds, q, f, x, Ev.Term.subst(D, e, 0n), Ev.Term.subst(Sw.Binds.fun(rest, R), e, 1n), l, front(ds, more, Bk.Term.App{q, f, x}, h2)),
        (%Equal.sym(Bk.Term, Ev.Term.inst(Ev.Term.subst(Sw.Binds.law(rest, E), e, 1n), x), Ev.Term.subst(Sw.Binds.law(rest, E), Con{x, e}, 0n), S.subst_inst(Sw.Binds.law(rest, E), e, x)) : Rw.Equation.At(ds, Law.args(rest, more), _, a, c, A);
         law_at(ds, rest, more, Bk.Term.App{q, f, x}, R, E, Con{x, e}, a, c, A, eE, hr, SK.Least.app{q, f, x, Ev.Term.subst(D, e, 0n), Ev.Term.subst(Sw.Binds.fun(rest, R), e, 1n), l, {==}, Equal.sym(Bk.Term, Ev.Term.inst(Ev.Term.subst(Sw.Binds.fun(rest, R), e, 1n), x), Ev.Term.subst(Sw.Binds.fun(rest, R), Con{x, e}, 0n), S.subst_inst(Sw.Binds.fun(rest, R), e, x))}, h2))))))

# Live arguments
# --------------

def args_spine(xs: List<&2, Ev.Arg>, -f: Bk.Term) -> {Ev.Term.args(Ev.Term.spine(xs, f), Nil{}) == Ev.Term.args(f, xs) : List<&2, Ev.Arg>}:
  match xs:
    case Nil{}:
      {==}
    case Con{Ev.Arg{q, x}, rest}:
      args_spine(rest, Bk.Term.App{q, f, x})

def args_good(+xs: List<&2, Ev.Arg>, +k: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +h: {RL.Term.good(Ev.Term.spine(xs, Bk.Term.Ref{k}), ds) == True{} : Bool}) -> {RL.Args.good(xs, ds) == True{} : Bool}:
  %args_spine(xs, Bk.Term.Ref{k}) : {RL.Args.good(_, ds) == True{} : Bool}
  RL.good.args(Ev.Term.spine(xs, Bk.Term.Ref{k}), Nil{}, ds, RL.good.c(Ev.Term.spine(xs, Bk.Term.Ref{k}), ds, h), RL.good.a(Ev.Term.spine(xs, Bk.Term.Ref{k}), ds, h), {==})

def fit_when(r: Bk.Quan, q: Bk.Quan, -b: Bool, h: {Bool.or(Bool.not(Ev.Quan.live(r)), Ev.Quan.live(q)) == True{} : Bool}, g: {A.Quan.when(q, b) == True{} : Bool}) -> {A.Quan.when(r, b) == True{} : Bool}:
  match r q:
    case Bk.Quan.Q0{} _:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      K.ff({b == True{} : Bool}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      K.ff({b == True{} : Bool}, h)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      g
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      g
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      g
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      g

def law_good(bs: List<&2, Sw.Bind>, xs: List<&2, Ev.Arg>, +ds: List<&2, Bk.Def>, +full: {Sw.Binds.take(bs, xs) == True{} : Bool}, +fit: {Sw.Binds.fit(bs) == True{} : Bool}, +g: {RL.Args.good(xs, ds) == True{} : Bool}) -> {RL.Args.good(Law.args(bs, xs), ds) == True{} : Bool}:
  match bs xs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+y, +more}:
      K.ff({RL.Args.good(Law.args(Nil{}, Con{y, more}), ds) == True{} : Bool}, full)
    case Con{Sw.Bind{+r, +q, +D}, +rest} Nil{}:
      K.ff({RL.Args.good(Law.args(Con{Sw.Bind{r, q, D}, rest}, Nil{}), ds) == True{} : Bool}, full)
    case Con{Sw.Bind{+r, +q, +D}, +rest} Con{Ev.Arg{+p, +x}, +more}:
      +hq = {K.and.l(Th.Quan.is_eq(q, p), Sw.Binds.take(rest, more), full) : {Th.Quan.is_eq(q, p) == True{} : Bool}}
      +hr = {K.and.r(Th.Quan.is_eq(q, p), Sw.Binds.take(rest, more), full) : {Sw.Binds.take(rest, more) == True{} : Bool}}
      +gx = {K.and.l(Bool.and(Th.Term.is_closed(x, 0n), A.Quan.when(p, A.Term.alive(x, ds, Nil{}))), RL.Args.good(more, ds), g) : {Bool.and(Th.Term.is_closed(x, 0n), A.Quan.when(p, A.Term.alive(x, ds, Nil{}))) == True{} : Bool}}
      +cx = {K.and.l(Th.Term.is_closed(x, 0n), A.Quan.when(p, A.Term.alive(x, ds, Nil{})), gx) : {Th.Term.is_closed(x, 0n) == True{} : Bool}}
      +ax = {(%Equal.sym(Bk.Quan, q, p, quan.eq(q, p, hq)) : {A.Quan.when(_, A.Term.alive(x, ds, Nil{})) == True{} : Bool}; K.and.r(Th.Term.is_closed(x, 0n), A.Quan.when(p, A.Term.alive(x, ds, Nil{})), gx)) : {A.Quan.when(q, A.Term.alive(x, ds, Nil{})) == True{} : Bool}}
      +gr = {K.and.r(Bool.and(Th.Term.is_closed(x, 0n), A.Quan.when(p, A.Term.alive(x, ds, Nil{}))), RL.Args.good(more, ds), g) : {RL.Args.good(more, ds) == True{} : Bool}}
      K.and.i(Bool.and(Th.Term.is_closed(x, 0n), A.Quan.when(r, A.Term.alive(x, ds, Nil{}))), RL.Args.good(Law.args(rest, more), ds), K.and.i(Th.Term.is_closed(x, 0n), A.Quan.when(r, A.Term.alive(x, ds, Nil{})), cx, fit_when(r, q, A.Term.alive(x, ds, Nil{}), K.and.l(Bool.or(Bool.not(Ev.Quan.live(r)), Ev.Quan.live(q)), Sw.Binds.fit(rest), fit), ax)),
        law_good(rest, more, ds, hr, K.and.r(Bool.or(Bool.not(Ev.Quan.live(r)), Ev.Quan.live(q)), Sw.Binds.fit(rest), fit), gr))

# b, at the arguments, is closed and live
def body_good(bs: List<&2, Sw.Bind>, xs: List<&2, Ev.Arg>, +b: Bk.Term, +ds: List<&2, Bk.Def>, +e: List<&2, Bk.Term>, +G: List<&2, Bool>, +full: {Sw.Binds.take(bs, xs) == True{} : Bool}, +g: {RL.Args.good(xs, ds) == True{} : Bool}, +ce: {Sb.Env.closed(e) == True{} : Bool}, +ae: {Sb.Env.alive(e, ds, G) == True{} : Bool}, +ct: {Th.Term.is_closed(Sw.Binds.lam(bs, b), List.length(&2, Bk.Term, e)) == True{} : Bool}, +at: {A.Term.alive(Sw.Binds.lam(bs, b), ds, G) == True{} : Bool}) -> {RL.Term.good(Ev.Term.subst(b, Sw.Args.env(xs, e), 0n), ds) == True{} : Bool}:
  match bs xs:
    case Nil{} Nil{}:
      RL.good.of(Ev.Term.subst(b, e, 0n), ds, Sb.closed_subst(b, e, 0n, ce, ct), Sb.alive_subst(b, e, ds, G, 0n, ce, ae, at))
    case Nil{} Con{+y, +more}:
      K.ff({RL.Term.good(Ev.Term.subst(b, Sw.Args.env(Con{y, more}, e), 0n), ds) == True{} : Bool}, full)
    case Con{Sw.Bind{+r, +q, +D}, +rest} Nil{}:
      K.ff({RL.Term.good(Ev.Term.subst(b, Sw.Args.env(Nil{}, e), 0n), ds) == True{} : Bool}, full)
    case Con{Sw.Bind{+r, +q, +D}, +rest} Con{Ev.Arg{+p, +x}, +more}:
      +hq = {K.and.l(Th.Quan.is_eq(q, p), Sw.Binds.take(rest, more), full) : {Th.Quan.is_eq(q, p) == True{} : Bool}}
      +hr = {K.and.r(Th.Quan.is_eq(q, p), Sw.Binds.take(rest, more), full) : {Sw.Binds.take(rest, more) == True{} : Bool}}
      +gx = {K.and.l(Bool.and(Th.Term.is_closed(x, 0n), A.Quan.when(p, A.Term.alive(x, ds, Nil{}))), RL.Args.good(more, ds), g) : {Bool.and(Th.Term.is_closed(x, 0n), A.Quan.when(p, A.Term.alive(x, ds, Nil{}))) == True{} : Bool}}
      +cx = {K.and.l(Th.Term.is_closed(x, 0n), A.Quan.when(p, A.Term.alive(x, ds, Nil{})), gx) : {Th.Term.is_closed(x, 0n) == True{} : Bool}}
      +ax = {(%Equal.sym(Bk.Quan, q, p, quan.eq(q, p, hq)) : {A.Quan.when(_, A.Term.alive(x, ds, Nil{})) == True{} : Bool}; K.and.r(Th.Term.is_closed(x, 0n), A.Quan.when(p, A.Term.alive(x, ds, Nil{})), gx)) : {A.Quan.when(q, A.Term.alive(x, ds, Nil{})) == True{} : Bool}}
      +gr = {K.and.r(Bool.and(Th.Term.is_closed(x, 0n), A.Quan.when(p, A.Term.alive(x, ds, Nil{}))), RL.Args.good(more, ds), g) : {RL.Args.good(more, ds) == True{} : Bool}}
      body_good(rest, more, b, ds, Con{x, e}, Con{Ev.Quan.live(q), G}, hr, gr, K.and.i(Th.Term.is_closed(x, 0n), Sb.Env.closed(e), cx, ce),
        K.and.i(Sb.Flag.when(Ev.Quan.live(q), A.Term.alive(x, ds, Nil{})), Sb.Env.alive(e, ds, G), RL.flag.when(q, A.Term.alive(x, ds, Nil{}), ax), ae),
        ct, RL.body.alive(q, Sw.Binds.lam(rest, b), ds, G, K.and.l(Lv.Quan.allows(q, Lv.Term.uses(Sw.Binds.lam(rest, b), 0n)), A.Term.alive(Sw.Binds.lam(rest, b), ds, Con{True{}, G}), at), K.and.r(Lv.Quan.allows(q, Lv.Term.uses(Sw.Binds.lam(rest, b), 0n)), A.Term.alive(Sw.Binds.lam(rest, b), ds, Con{True{}, G}), at)))

# The rules
# ---------

def Holds.or(+ds: List<&2, Bk.Def>, m: Maybe<&2, Sw.Rule>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{r}:
      Sw.Rule.Holds(ds, r)

def hold_at(+ds: List<&2, Bk.Def>, rs: List<&2, Sw.Rule>, i: Nat, h: Sw.Rules.Hold(ds, rs)) -> Holds.or(ds, Sw.Rules.at(rs, i)):
  match rs i:
    case Nil{} _:
      Unit{}
    case Con{_, _} 0n:
      (x, _) = h
      x
    case Con{_, rest} 1n+j:
      (_, r) = h
      hold_at(ds, rest, j, r)

# the call Ev.Term.spine(xs, Bk.Term.Ref{k}) goes to its other side
type Turn<-ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term> is Data:
  Turn{P: Bk.Term, w: SK.Flip<ds, t, u, P>, g: {RL.Term.good(u, ds) == True{} : Bool}}

type Both<-ds: List<&2, Bk.Def>, -s: Bk.Term, -b: Bk.Term, -A: Bk.Term> is Data:
  Both{c: TD.ConvD<ds, s, b>, pb: TD.TypedD<ds, Nil{}, b, A>}

def left(first: Bool, s: Bk.Term, b: Bk.Term) -> Bk.Term:
  match first:
    case True{}:
      s
    case False{}:
      b

def both(first: Bool, -ds: List<&2, Bk.Def>, -s: Bk.Term, -b: Bk.Term, -A: Bk.Term, c: TD.ConvD<ds, left(first, s, b), left(first, b, s)>, y: RW.Sides<ds, left(first, s, b), left(first, b, s), A>) -> Both<ds, s, b, A>:
  match first:
    case True{}:
      match y:
        case RW.Sides{_, pb}:
          Both{c, pb}
    case False{}:
      match y:
        case RW.Sides{pb, _}:
          Both{TD.ConvD.sym(ds, b, s, c), pb}

def equation_at(first: Bool, -s: Bk.Term, -b: Bk.Term, -A1: Bk.Term, -s2: Bk.Term, -e: List<&2, Bk.Term>, es: {Ev.Term.subst(s, e, 0n) == s2 : Bk.Term}) -> {Ev.Term.subst(Sw.Rule.equation(first, s, b, A1), e, 0n) == Bk.Term.Eql{left(first, s2, Ev.Term.subst(b, e, 0n)), left(first, Ev.Term.subst(b, e, 0n), s2), Ev.Term.subst(A1, e, 0n)} : Bk.Term}:
  match first:
    case True{}:
      %es : {Bk.Term.Eql{Ev.Term.subst(s, e, 0n), Ev.Term.subst(b, e, 0n), Ev.Term.subst(A1, e, 0n)} == Bk.Term.Eql{_, Ev.Term.subst(b, e, 0n), Ev.Term.subst(A1, e, 0n)} : Bk.Term}
      {==}
    case False{}:
      %es : {Bk.Term.Eql{Ev.Term.subst(b, e, 0n), Ev.Term.subst(s, e, 0n), Ev.Term.subst(A1, e, 0n)} == Bk.Term.Eql{Ev.Term.subst(b, e, 0n), _, Ev.Term.subst(A1, e, 0n)} : Bk.Term}
      {==}

# the law shows its equation
def sides(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +short: {En.Book.is_short(ds) == True{} : Bool}, +t: Bk.Term, +lt: {Cl.Term.is_live(ds, t) == True{} : Bool}, +first: Bool, +s: Bk.Term, +b: Bk.Term, +A: Bk.Term, x: RW.Shown<ds, t, left(first, s, b), left(first, b, s), A>) -> Both<ds, s, b, A>:
  match x:
    case RW.Shown{+p, y}:
      both(first, ds, s, b, A, RW.sides_conv(ds, book, live, left(first, s, b), left(first, b, s), A, t, RW.ended(ds, book, live, t, Bk.Term.Eql{left(first, s, b), left(first, b, s), A}, p, lt, RE.halts()(ds, live, short, t, lt))), y)

def turn.of(+ds: List<&2, Bk.Def>, +s: Bk.Term, +b: Bk.Term, +A: Bk.Term, +P: Bk.Term, +gs: {RL.Term.good(s, ds) == True{} : Bool}, +gb: {RL.Term.good(b, ds) == True{} : Bool}, cA: TD.ConvD<ds, A, P>, l: SK.Least<ds, s, P>, x: Both<ds, s, b, A>) -> Turn<ds, s, b>:
  match x:
    case Both{c, pb}:
      Turn{P, SK.Flip{RL.good.c(s, ds, gs), RL.good.c(b, ds, gb), c, l, TO.typed_fits(ds, Nil{}, b, A, P, pb, TD.FitsD.conv{cA})}, gb}

def turn(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +short: {En.Book.is_short(ds) == True{} : Bool}, +o: Bool, +k: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +bs: List<&2, Sw.Bind>, +b: Bk.Term, +A1: Bk.Term, +R: Bk.Term, +xs: List<&2, Ev.Arg>, +full: {Sw.Binds.take(bs, xs) == True{} : Bool}, h: Sw.Rule.Holds(ds, Sw.Rule{o, k, n, bs, b, A1, R}), +T: Bk.Term, +p: TD.TypedD<ds, Nil{}, Ev.Term.spine(xs, Bk.Term.Ref{k}), T>, +g: {RL.Term.good(Ev.Term.spine(xs, Bk.Term.Ref{k}), ds) == True{} : Bool}) -> Turn<ds, Ev.Term.spine(xs, Bk.Term.Ref{k}), Ev.Term.subst(b, Sw.Args.env(xs, Nil{}), 0n)>:
  (hk, h1) = h
  (+nk, hk1) = hk
  (+vk, hk2) = hk1
  (+ok, +ek) = hk2
  (hn, h2) = h1
  (+nn, hn1) = hn
  (+vn, hn2) = hn1
  (+on, +en) = hn2
  (cA, h3) = h2
  (+fit, +lb) = h3
  +ga = {args_good(xs, k, ds, g) : {RL.Args.good(xs, ds) == True{} : Bool}}
  +lam = {RL.live.good(ds, Sw.Binds.lam(bs, b), lb) : {RL.Term.good(Sw.Binds.lam(bs, b), ds) == True{} : Bool}}
  +gb = {body_good(bs, xs, b, ds, Nil{}, Nil{}, full, ga, {==}, {==}, RL.good.c(Sw.Binds.lam(bs, b), ds, lam), RL.good.a(Sw.Binds.lam(bs, b), ds, lam)) : {RL.Term.good(Ev.Term.subst(b, Sw.Args.env(xs, Nil{}), 0n), ds) == True{} : Bool}}
  +l0 = {SK.Least.ref{k, nk, Sw.Binds.fun(bs, R), vk, ok, ek, {==}, Equal.sym(Bk.Term, Sw.Binds.fun(bs, R), Ev.Term.subst(Sw.Binds.fun(bs, R), Nil{}, 0n), S.subst_nil(Sw.Binds.fun(bs, R), 0n))} : SK.Least<ds, Bk.Term.Ref{k}, Ev.Term.subst(Sw.Binds.fun(bs, R), Nil{}, 0n)>}
  +lt = {RL.good.live(ds, Ev.Term.spine(Law.args(bs, xs), Bk.Term.Ref{n}), RL.good.spine(Law.args(bs, xs), Bk.Term.Ref{n}, ds, RW.call_good(ds, n, Bk.Def{nn, Sw.Binds.law(bs, Sw.Rule.equation(o, Ev.Term.spine(Sw.Binds.args(bs), Bk.Term.Ref{k}), b, A1)), vn, on}, en), law_good(bs, xs, ds, full, fit, ga))) : {Cl.Term.is_live(ds, Ev.Term.spine(Law.args(bs, xs), Bk.Term.Ref{n})) == True{} : Bool}}
  turn.of(ds, Ev.Term.spine(xs, Bk.Term.Ref{k}), Ev.Term.subst(b, Sw.Args.env(xs, Nil{}), 0n), Ev.Term.subst(A1, Sw.Args.env(xs, Nil{}), 0n), Ev.Term.subst(R, Sw.Args.env(xs, Nil{}), 0n), g, gb, TD.ConvD.subst(ds, A1, R, cA, Sw.Args.env(xs, Nil{}), 0n), least_spine(ds, bs, xs, Bk.Term.Ref{k}, R, Nil{}, full, l0),
    sides(ds, book, live, short, Ev.Term.spine(Law.args(bs, xs), Bk.Term.Ref{n}), lt, o, Ev.Term.spine(xs, Bk.Term.Ref{k}), Ev.Term.subst(b, Sw.Args.env(xs, Nil{}), 0n), Ev.Term.subst(A1, Sw.Args.env(xs, Nil{}), 0n),
      RW.def_shown(ds, book, live, n, nn, Sw.Binds.law(bs, Sw.Rule.equation(o, Ev.Term.spine(Sw.Binds.args(bs), Bk.Term.Ref{k}), b, A1)), vn, on, en, Law.args(bs, xs), left(o, Ev.Term.spine(xs, Bk.Term.Ref{k}), Ev.Term.subst(b, Sw.Args.env(xs, Nil{}), 0n)), left(o, Ev.Term.subst(b, Sw.Args.env(xs, Nil{}), 0n), Ev.Term.spine(xs, Bk.Term.Ref{k})), Ev.Term.subst(A1, Sw.Args.env(xs, Nil{}), 0n),
        (%Equal.sym(Bk.Term, Sw.Binds.law(bs, Sw.Rule.equation(o, Ev.Term.spine(Sw.Binds.args(bs), Bk.Term.Ref{k}), b, A1)), Ev.Term.subst(Sw.Binds.law(bs, Sw.Rule.equation(o, Ev.Term.spine(Sw.Binds.args(bs), Bk.Term.Ref{k}), b, A1)), Nil{}, 0n), S.subst_nil(Sw.Binds.law(bs, Sw.Rule.equation(o, Ev.Term.spine(Sw.Binds.args(bs), Bk.Term.Ref{k}), b, A1)), 0n)) : Rw.Equation.At(ds, Law.args(bs, xs), _, left(o, Ev.Term.spine(xs, Bk.Term.Ref{k}), Ev.Term.subst(b, Sw.Args.env(xs, Nil{}), 0n)), left(o, Ev.Term.subst(b, Sw.Args.env(xs, Nil{}), 0n), Ev.Term.spine(xs, Bk.Term.Ref{k})), Ev.Term.subst(A1, Sw.Args.env(xs, Nil{}), 0n));
         law_at(ds, bs, xs, Bk.Term.Ref{k}, R, Sw.Rule.equation(o, Ev.Term.spine(Sw.Binds.args(bs), Bk.Term.Ref{k}), b, A1), Nil{}, left(o, Ev.Term.spine(xs, Bk.Term.Ref{k}), Ev.Term.subst(b, Sw.Args.env(xs, Nil{}), 0n)), left(o, Ev.Term.subst(b, Sw.Args.env(xs, Nil{}), 0n), Ev.Term.spine(xs, Bk.Term.Ref{k})), Ev.Term.subst(A1, Sw.Args.env(xs, Nil{}), 0n),
           equation_at(o, Ev.Term.spine(Sw.Binds.args(bs), Bk.Term.Ref{k}), b, A1, Ev.Term.spine(xs, Bk.Term.Ref{k}), Sw.Args.env(xs, Nil{}), args_back(bs, xs, Bk.Term.Ref{k}, Nil{}, full)), full, l0, Has{T, p})),
        RT.looked(ds, ds, book, n, Bk.Def{nn, Sw.Binds.law(bs, Sw.Rule.equation(o, Ev.Term.spine(Sw.Binds.args(bs), Bk.Term.Ref{k}), b, A1)), vn, on}, en))))

# each right side is closed under its arguments
def lam_closed(bs: List<&2, Sw.Bind>, -b: Bk.Term, +n: Nat, h: {Th.Term.is_closed(Sw.Binds.lam(bs, b), n) == True{} : Bool}) -> {Th.Term.is_closed(b, Nat.add(List.length(&2, Sw.Bind, bs), n)) == True{} : Bool}:
  match bs:
    case Nil{}:
      h
    case Con{Sw.Bind{_, _, _}, +rest}:
      %K.add.succ(List.length(&2, Sw.Bind, rest), n) : {Th.Term.is_closed(b, _) == True{} : Bool}
      lam_closed(rest, b, 1n+n, h)

def rule_closed(+ds: List<&2, Bk.Def>, +bs: List<&2, Sw.Bind>, +b: Bk.Term, h: {Cl.Term.is_live(ds, Sw.Binds.lam(bs, b)) == True{} : Bool}) -> {Th.Term.is_closed(b, List.length(&2, Sw.Bind, bs)) == True{} : Bool}:
  %K.add.zero(List.length(&2, Sw.Bind, bs)) : {Th.Term.is_closed(b, _) == True{} : Bool}
  lam_closed(bs, b, 0n, RL.good.c(Sw.Binds.lam(bs, b), ds, RL.live.good(ds, Sw.Binds.lam(bs, b), h)))

def rules_closed(+ds: List<&2, Bk.Def>, rs: List<&2, Sw.Rule>, h: Sw.Rules.Hold(ds, rs)) -> {SS.Rules.closed(rs) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{Sw.Rule{+o, +k, +n, +bs, +b, +A1, +R}, +rest}:
      (x, r) = h
      (_, x1) = x
      (_, x2) = x1
      (_, x3) = x2
      (_, lb) = x3
      K.and.i(Th.Term.is_closed(b, List.length(&2, Sw.Bind, bs)), SS.Rules.closed(rest), rule_closed(ds, bs, b, lb), rules_closed(ds, rest, r))
