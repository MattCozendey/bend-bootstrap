import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Shared/proofs/kit.bend as K
import ../impl.bend as Th
import ../live.bend as Lv
import ../claims.bend as Cl
import ../swaps.bend as Sw
import ./run_live_alive.bend as A
import ../../Program/impl.bend as Pg
import ../../Compiler/Prims/proofs/kit.bend as Np
import ./typed_data.bend as TD
import ./par.bend as P
import ./pars.bend as PS
import ./run_live_steps.bend as LS
import ./run_live.bend as RL
import ./run_reduces.bend as RR
import ./run_rewrite.bend as RW
import ./run_type_conv.bend as RC
import ./swap_session.bend as SE

# The test of main
# ================
#
# Claim.fits: what Main.fits says of main; and Claim.same, the claim that the compiler uses.

# The small book
# --------------

# each def of bk is the def of its name in ds
def Sub(bk: List<&2, Bk.Def>, +ds: List<&2, Bk.Def>) -> Data:
  match bk:
    case Nil{}:
      Unit
    case Con{Bk.Def{+n, +T, +v, +o}, tail}:
      Sigma<&2, &2, {Ev.Book.get(ds, n) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}, _ => Sub(tail, ds)>

def is_def(m: Maybe<Bk.Def>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

def no_def(-G: Type, -d: Bk.Def, h: {None{} == Some{d} : Maybe<Bk.Def>}) -> G:
  K.ft(G, (%h : {is_def(_) == False{} : Bool}; {==}))

def sub_get.if(b: Bool, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -d: Bk.Def, +n: List<&2, Word(8n)>, -T: Bk.Term, -v: Bk.Term, -o: Bool, -r: Maybe<Bk.Def>, eb: {Sd.Name.is_eq(n, k) == b : Bool}, eg: {Ev.Book.get(ds, n) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}, h: {Ev.Book.get.if(b, Bk.Def{n, T, v, o}, r) == Some{d} : Maybe<Bk.Def>}, rec: {r == Some{d} : Maybe<Bk.Def>} -> {Ev.Book.get(ds, k) == Some{d} : Maybe<Bk.Def>}) -> {Ev.Book.get(ds, k) == Some{d} : Maybe<Bk.Def>}:
  match b:
    case True{}:
      %h : {Ev.Book.get(ds, k) == _ : Maybe<Bk.Def>}
      %Np.name.eq(n, k, eb) : {Ev.Book.get(ds, _) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}
      eg
    case False{}:
      rec(h)

def sub_get(bk: List<&2, Bk.Def>, +ds: List<&2, Bk.Def>, s: Sub(bk, ds), +k: List<&2, Word(8n)>, -d: Bk.Def, h: {Ev.Book.get(bk, k) == Some{d} : Maybe<Bk.Def>}) -> {Ev.Book.get(ds, k) == Some{d} : Maybe<Bk.Def>}:
  match bk:
    case Nil{}:
      no_def({Ev.Book.get(ds, k) == Some{d} : Maybe<Bk.Def>}, d, h)
    case Con{Bk.Def{+n, +T, +v, +o}, +tail}:
      (eg, r) = s
      sub_get.if(Sd.Name.is_eq(n, k), ds, k, d, n, T, v, o, Ev.Book.get(tail, k), {==}, eg, h, (g => sub_get(tail, ds, r, k, d, g)))

def sub_app(new: List<&2, Bk.Def>, +bk: List<&2, Bk.Def>, +ds: List<&2, Bk.Def>, s: Sub(new, ds), r: Sub(bk, ds)) -> Sub(List.append(&2, Bk.Def, new, bk), ds):
  match new:
    case Nil{}:
      r
    case Con{Bk.Def{_, +T, _, _}, +tail}:
      (eg, s1) = s
      (eg, sub_app(tail, bk, ds, s1, r))

# a def that is found has the name that was asked for
def def_name(m: Maybe<Bk.Def>) -> List<&2, Word(8n)>:
  match m:
    case Some{Bk.Def{n, _, _, _}}:
      n
    case None{}:
      Nil{}

def named.if(b: Bool, +k: List<&2, Word(8n)>, +n1: List<&2, Word(8n)>, -T1: Bk.Term, -v1: Bk.Term, -o1: Bool, -r: Maybe<Bk.Def>, -n: List<&2, Word(8n)>, -T: Bk.Term, -v: Bk.Term, -o: Bool, eb: {Sd.Name.is_eq(n1, k) == b : Bool}, h: {Ev.Book.get.if(b, Bk.Def{n1, T1, v1, o1}, r) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}, rec: {r == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>} -> {n == k : List<&2, Word(8n)>}) -> {n == k : List<&2, Word(8n)>}:
  match b:
    case True{}:
      %Equal.cong(Maybe<Bk.Def>, List<&2, Word(8n)>, m => def_name(m), Some{Bk.Def{n1, T1, v1, o1}}, Some{Bk.Def{n, T, v, o}}, h) : {_ == k : List<&2, Word(8n)>}
      Np.name.eq(n1, k, eb)
    case False{}:
      rec(h)

def named(rest: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -n: List<&2, Word(8n)>, -T: Bk.Term, -v: Bk.Term, -o: Bool, h: {Ev.Book.get(rest, k) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}) -> {n == k : List<&2, Word(8n)>}:
  match rest:
    case Nil{}:
      no_def({n == k : List<&2, Word(8n)>}, Bk.Def{n, T, v, o}, h)
    case Con{Bk.Def{+n1, +T1, +v1, +o1}, +tail}:
      named.if(Sd.Name.is_eq(n1, k), k, n1, T1, v1, o1, Ev.Book.get(tail, k), n, T, v, o, {==}, h, (g => named(tail, k, n, T, v, o, g)))

def sub_found(m: Maybe<Bk.Def>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +e: {Ev.Book.get(ds, k) == m : Maybe<Bk.Def>}) -> Sub(Sw.Book.found(m), ds):
  match m:
    case None{}:
      Unit{}
    case Some{Bk.Def{+n, +T, +v, +o}}:
      ((%Equal.sym(List<&2, Word(8n)>, n, k, named(ds, k, n, T, v, o, e)) : {Ev.Book.get(ds, _) == m : Maybe<Bk.Def>}; e), Unit{})

def sub_look(m: Maybe<Bk.Def>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Sub(Sw.Book.look(m, ds, k), ds):
  match m:
    case Some{_}:
      Unit{}
    case None{}:
      sub_found(Ev.Book.get(ds, k), ds, k, {==})

def sub_reach(n: Nat, ks: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +bk: List<&2, Bk.Def>, s: Sub(bk, ds)) -> Sub(Sw.Book.reach(n, ks, ds, bk), ds):
  match n:
    case 0n:
      s
    case 1n+m:
      match ks:
        case Nil{}:
          s
        case Con{+k, +rest}:
          +new = {Sw.Book.look(Ev.Book.get(bk, k), ds, k) : List<&2, Bk.Def>}
          sub_reach(m, Sw.Book.refs(new, rest), ds, List.append(&2, Bk.Def, new, bk), sub_app(new, bk, ds, sub_look(Ev.Book.get(bk, k), ds, k), s))

# a step in the small book is a run in ds (step_pars of run_reduces.bend, for two books)
def sub_pars(+ds: List<&2, Bk.Def>, +book: {Cl.Book.is_live(ds) == True{} : Bool}, -t: Bk.Term, -u: Bk.Term, +bk: List<&2, Bk.Def>, +sub: Sub(bk, ds), s: LS.Step<bk, t, u>, +t1: Bk.Term, +e1: {t == t1 : Bk.Term}) -> Th.Pars<ds, t1, u>:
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
      PS.app_f(ds, q, x, f, g, sub_pars(ds, book, f, g, bk, sub, s, f, {==}), f, {==})
    case LS.Step.app_x{+q, +f, +x, +y, _, _, s, et, eu}:
      %e1 : Th.Pars<ds, _, u>
      %Equal.sym(Bk.Term, u, Bk.Term.App{q, f, y}, eu) : Th.Pars<ds, t, _>
      %Equal.sym(Bk.Term, t, Bk.Term.App{q, f, x}, et) : Th.Pars<ds, _, Bk.Term.App{q, f, y}>
      PS.app_x(ds, q, f, x, y, sub_pars(ds, book, x, y, bk, sub, s, x, {==}), x, {==})
    case LS.Step.let_v{+q, +v, +w, +f, _, s, et, eu}:
      %e1 : Th.Pars<ds, _, u>
      %Equal.sym(Bk.Term, u, Bk.Term.Let{q, w, f}, eu) : Th.Pars<ds, t, _>
      %Equal.sym(Bk.Term, t, Bk.Term.Let{q, v, f}, et) : Th.Pars<ds, _, Bk.Term.Let{q, w, f}>
      PS.let_v(ds, q, f, v, w, sub_pars(ds, book, v, w, bk, sub, s, v, {==}), v, {==})
    case LS.Step.tup_a{+q, +a, +c, +b, _, s, et, eu}:
      %e1 : Th.Pars<ds, _, u>
      %Equal.sym(Bk.Term, u, Bk.Term.Tup{q, c, b}, eu) : Th.Pars<ds, t, _>
      %Equal.sym(Bk.Term, t, Bk.Term.Tup{q, a, b}, et) : Th.Pars<ds, _, Bk.Term.Tup{q, c, b}>
      PS.tup_a(ds, q, b, a, c, sub_pars(ds, book, a, c, bk, sub, s, a, {==}), a, {==})
    case LS.Step.tup_b{+q, +a, +b, +c, _, s, et, eu}:
      %e1 : Th.Pars<ds, _, u>
      %Equal.sym(Bk.Term, u, Bk.Term.Tup{q, a, c}, eu) : Th.Pars<ds, t, _>
      %Equal.sym(Bk.Term, t, Bk.Term.Tup{q, a, b}, et) : Th.Pars<ds, _, Bk.Term.Tup{q, a, c}>
      PS.tup_b(ds, q, a, b, c, sub_pars(ds, book, b, c, bk, sub, s, b, {==}), b, {==})
    case LS.Step.rwt{+e, +c, +Q, +f, s, et, eu}:
      %e1 : Th.Pars<ds, _, u>
      %Equal.sym(Bk.Term, u, Bk.Term.Rwt{c, Q, f}, eu) : Th.Pars<ds, t, _>
      %Equal.sym(Bk.Term, t, Bk.Term.Rwt{e, Q, f}, et) : Th.Pars<ds, _, Bk.Term.Rwt{c, Q, f}>
      PS.rwt_e(ds, Q, f, e, c, sub_pars(ds, book, e, c, bk, sub, s, e, {==}), e, {==})
    case LS.Step.min_a{+a, +c, +b, s, et, eu}:
      %e1 : Th.Pars<ds, _, u>
      %Equal.sym(Bk.Term, u, Bk.Term.Min{c, b}, eu) : Th.Pars<ds, t, _>
      %Equal.sym(Bk.Term, t, Bk.Term.Min{a, b}, et) : Th.Pars<ds, _, Bk.Term.Min{c, b}>
      PS.min_a(ds, b, a, c, sub_pars(ds, book, a, c, bk, sub, s, a, {==}), a, {==})
    case LS.Step.min_b{+a, +b, +c, _, s, et, eu}:
      %e1 : Th.Pars<ds, _, u>
      %Equal.sym(Bk.Term, u, Bk.Term.Min{a, c}, eu) : Th.Pars<ds, t, _>
      %Equal.sym(Bk.Term, t, Bk.Term.Min{a, b}, et) : Th.Pars<ds, _, Bk.Term.Min{a, c}>
      PS.min_b(ds, a, b, c, sub_pars(ds, book, b, c, bk, sub, s, b, {==}), b, {==})
    case LS.Step.beta{+p, +f, +q, +x, _, _, et, eu}:
      %e1 : Th.Pars<ds, _, u>
      %Equal.sym(Bk.Term, u, Ev.Term.inst(f, x), eu) : Th.Pars<ds, t, _>
      %Equal.sym(Bk.Term, t, Bk.Term.App{q, Bk.Term.Lam{p, f}, x}, et) : Th.Pars<ds, _, Ev.Term.inst(f, x)>
      P.one(ds, Bk.Term.App{q, Bk.Term.Lam{p, f}, x}, Ev.Term.inst(f, x), Th.Par.beta{q, p, f, f, x, x, P.refl(ds, f), P.refl(ds, x), {==}, {==}})
    case LS.Step.split{+h, +q, +r, +a, +b, _, _, et, eu}:
      %e1 : Th.Pars<ds, _, u>
      %Equal.sym(Bk.Term, u, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h, a}, b}, eu) : Th.Pars<ds, t, _>
      P.one(ds, t, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h, a}, b}, Th.Par.split{q, r, h, h, a, a, b, b, P.refl(ds, h), P.refl(ds, a), P.refl(ds, b), et, {==}})
    case LS.Step.hit{+k, +h, +m, +q, _, et, eu}:
      %e1 : Th.Pars<ds, _, u>
      %Equal.sym(Bk.Term, u, h, eu) : Th.Pars<ds, t, _>
      P.one(ds, t, h, Th.Par.hit{q, k, h, m, P.refl(ds, h), et})
    case LS.Step.miss{+k, +h, +m, +q, +j, hj, _, et, eu}:
      %e1 : Th.Pars<ds, _, u>
      %Equal.sym(Bk.Term, u, Bk.Term.App{q, m, Bk.Term.Lab{j}}, eu) : Th.Pars<ds, t, _>
      P.one(ds, t, Bk.Term.App{q, m, Bk.Term.Lab{j}}, Th.Par.miss{q, j, k, h, m, m, P.refl(ds, m), hj, et, {==}})
    case LS.Step.call{+k, +n, +T, +v, +o, hh, +hd, _, w}:
      RR.call_pars(ds, book, t1, u, k, n, T, v, o, (%e1 : {Ev.Term.head(_) == Bk.Term.Ref{k} : Bk.Term}; hh), sub_get(bk, ds, sub, k, Bk.Def{n, T, v, o}, hd), (%e1 : LS.Walk<v, Nil{}, Ev.Term.args(_, Nil{}), u>; w))
    case LS.Step.unlet{+q, +v, +f, _, _, et, eu}:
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
      P.one(ds, t, Bk.Term.Lab{Ev.Quan.name(Ev.Quan.min(p, q))}, Th.Par.meet{Bk.Term.Lab{i}, Bk.Term.Lab{i}, Bk.Term.Lab{j}, Bk.Term.Lab{j}, P.refl(ds, Bk.Term.Lab{i}), P.refl(ds, Bk.Term.Lab{j}), et, (%Equal.sym(List<&2, Word(8n)>, i, Ev.Quan.name(p), RR.read_name(i, p, hi)) : {Bk.Term.Lab{Ev.Quan.name(Ev.Quan.min(p, q))} == Th.Term.qmin(Bk.Term.Lab{_}, Bk.Term.Lab{j}) : Bk.Term}; %Equal.sym(List<&2, Word(8n)>, j, Ev.Quan.name(q), RR.read_name(j, q, hj)) : {Bk.Term.Lab{Ev.Quan.name(Ev.Quan.min(p, q))} == Th.Term.qmin(Bk.Term.Lab{Ev.Quan.name(p)}, Bk.Term.Lab{_}) : Bk.Term}; Equal.sym(Bk.Term, Th.Term.qmin(Th.Term.quan(p), Th.Term.quan(q)), Th.Term.quan(Ev.Quan.min(p, q)), RR.meet_quan(p, q)))})

def next_conv(m: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: Sub(bk, ds), +T: Bk.Term, +n: Nat, e: {Ev.Eval.step(bk, T) == m : Maybe<Bk.Term>}, rec: @+U: Bk.Term -> TD.ConvD<ds, U, Sw.Type.run(n, bk, U)>) -> TD.ConvD<ds, T, Sw.Type.next(m, T, U => Sw.Type.run(n, bk, U))>:
  match m:
    case None{}:
      TD.ConvD.refl(ds, T)
    case Some{+U}:
      RC.conv(ds, T, U, Sw.Type.run(n, bk, U), TD.ConvD.of(ds, T, U, Th.Conv{U, sub_pars(ds, live, T, U, bk, sub, LS.step_rel(bk, T, U, e), T, {==}), Th.Pars.refl{{==}}}), rec(U))

def run_conv(n: Nat, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: Sub(bk, ds), +T: Bk.Term) -> TD.ConvD<ds, T, Sw.Type.run(n, bk, T)>:
  match n:
    case 0n:
      TD.ConvD.refl(ds, T)
    case 1n++m:
      next_conv(Ev.Eval.step(bk, T), ds, live, bk, sub, T, m, {==}, (U => run_conv(m, ds, live, bk, sub, U)))

# a type converts with its form
def form(+ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: Sub(bk, ds), +T: Bk.Term) -> TD.ConvD<ds, T, Sw.Type.form(bk, T)>:
  run_conv(64n, ds, live, bk, sub, T)

# Forms that the test reads
# -------------------------

def is_term(m: Maybe<Bk.Term>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

def no_term(-G: Type, -X: Bk.Term, h: {None{} == Some{X} : Maybe<Bk.Term>}) -> G:
  K.ft(G, (%h : {is_term(_) == False{} : Bool}; {==}))

def the_term(m: Maybe<Bk.Term>, -d: Bk.Term) -> Bk.Term:
  match m:
    case Some{X}:
      X
    case None{}:
      Bk.Term.Rfl{}

def no_two(-G: Type, -X: Sw.Two, h: {None{} == Some{X} : Maybe<&2, Sw.Two>}) -> G:
  K.ft(G, (%h : {K.Maybe.is(Sw.Two, _) == False{} : Bool}; {==}))

def two_f(m: Maybe<&2, Sw.Two>) -> Bk.Term:
  match m:
    case Some{Sw.Two{F, _}}:
      F
    case None{}:
      Bk.Term.Rfl{}

def two_g(m: Maybe<&2, Sw.Two>) -> Bk.Term:
  match m:
    case Some{Sw.Two{_, G}}:
      G
    case None{}:
      Bk.Term.Rfl{}

# E is a type of labels, with k
type Enum<-ds: List<&2, Bk.Def>, -E: Bk.Term, -k: List<&2, Word(8n)>> is Data:
  Enum{ks: List<&2, List<&2, Word(8n)>>, c: TD.ConvD<ds, E, Bk.Term.Enu{ks}>, h: {Th.Names.has(ks, k) == True{} : Bool}}

def enum.of(X: Bk.Term, -ds: List<&2, Bk.Def>, -E: Bk.Term, +k: List<&2, Word(8n)>, c: TD.ConvD<ds, E, X>, h: {Sw.Type.has(X, k) == True{} : Bool}) -> Enum<ds, E, k>:
  match X:
    case Bk.Term.Var{_}:
      K.ff(Enum<ds, E, k>, h)
    case Bk.Term.Ref{_}:
      K.ff(Enum<ds, E, k>, h)
    case Bk.Term.Ann{_, _}:
      K.ff(Enum<ds, E, k>, h)
    case Bk.Term.Let{_, _, _}:
      K.ff(Enum<ds, E, k>, h)
    case Bk.Term.Typ{_}:
      K.ff(Enum<ds, E, k>, h)
    case Bk.Term.Min{_, _}:
      K.ff(Enum<ds, E, k>, h)
    case Bk.Term.All{_, _, _}:
      K.ff(Enum<ds, E, k>, h)
    case Bk.Term.Lam{_, _}:
      K.ff(Enum<ds, E, k>, h)
    case Bk.Term.App{_, _, _}:
      K.ff(Enum<ds, E, k>, h)
    case Bk.Term.Sig{_, _, _}:
      K.ff(Enum<ds, E, k>, h)
    case Bk.Term.Tup{_, _, _}:
      K.ff(Enum<ds, E, k>, h)
    case Bk.Term.Prj{_}:
      K.ff(Enum<ds, E, k>, h)
    case Bk.Term.Enu{+z0}:
      Enum{z0, c, h}
    case Bk.Term.Lab{_}:
      K.ff(Enum<ds, E, k>, h)
    case Bk.Term.Mat{_, _, _}:
      K.ff(Enum<ds, E, k>, h)
    case Bk.Term.Efq{}:
      K.ff(Enum<ds, E, k>, h)
    case Bk.Term.Eql{_, _, _}:
      K.ff(Enum<ds, E, k>, h)
    case Bk.Term.Rfl{}:
      K.ff(Enum<ds, E, k>, h)
    case Bk.Term.Rwt{_, _, _}:
      K.ff(Enum<ds, E, k>, h)

def enum(+ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: Sub(bk, ds), +E: Bk.Term, +k: List<&2, Word(8n)>, h: {Sw.Type.has(Sw.Type.form(bk, E), k) == True{} : Bool}) -> Enum<ds, E, k>:
  enum.of(Sw.Type.form(bk, E), ds, E, k, form(ds, live, bk, sub, E), h)

# the label k at a type of labels
def lab_typed(-ds: List<&2, Bk.Def>, +E: Bk.Term, +k: List<&2, Word(8n)>, x: Enum<ds, E, k>) -> TD.TypedD<ds, Nil{}, Bk.Term.Lab{k}, E>:
  match x:
    case Enum{+ks, c, h}:
      RW.at_conv(ds, Bk.Term.Lab{k}, Bk.Term.Enu{ks}, E, TD.TypedD.lab{k, ks, h, {==}, {==}}, TD.ConvD.sym(ds, E, Bk.Term.Enu{ks}, c))

# T is a data type with the constructor k, whose fields have the type X
type Arm<-ds: List<&2, Bk.Def>, -T: Bk.Term, -k: List<&2, Word(8n)>, -X: Bk.Term> is Data:
  Arm{A: Bk.Term, B: Bk.Term, eT: {T == Bk.Term.Sig{Bk.Quan.Q1{}, A, B} : Bk.Term}, a: Enum<ds, A, k>, c: TD.ConvD<ds, Ev.Term.inst(B, Bk.Term.Lab{k}), X>}

def arm.if(b: Bool, -ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +A: Bk.Term, +B: Bk.Term, -Y: Bk.Term, -X: Bk.Term, a: {b == True{} : Bool} -> Enum<ds, A, k>, c: TD.ConvD<ds, Ev.Term.inst(B, Bk.Term.Lab{k}), Y>, h: {Sw.Type.arm.if(b, Y) == Some{X} : Maybe<Bk.Term>}) -> Arm<ds, Bk.Term.Sig{Bk.Quan.Q1{}, A, B}, k, X>:
  match b:
    case True{}:
      Arm{A, B, {==}, a({==}), (%Equal.cong(Maybe<Bk.Term>, Bk.Term, m => the_term(m, Y), Some{Y}, Some{X}, h) : TD.ConvD<ds, Ev.Term.inst(B, Bk.Term.Lab{k}), _>; c)}
    case False{}:
      no_term(Arm<ds, Bk.Term.Sig{Bk.Quan.Q1{}, A, B}, k, X>, X, h)

def arm(T: Bk.Term, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: Sub(bk, ds), +k: List<&2, Word(8n)>, -X: Bk.Term, h: {Sw.Type.arm(bk, T, k) == Some{X} : Maybe<Bk.Term>}) -> Arm<ds, T, k, X>:
  match T:
    case Bk.Term.Var{+z0}:
      no_term(Arm<ds, T, k, X>, X, h)
    case Bk.Term.Ref{+z0}:
      no_term(Arm<ds, T, k, X>, X, h)
    case Bk.Term.Ann{+z0, +z1}:
      no_term(Arm<ds, T, k, X>, X, h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      no_term(Arm<ds, T, k, X>, X, h)
    case Bk.Term.Typ{+z0}:
      no_term(Arm<ds, T, k, X>, X, h)
    case Bk.Term.Min{+z0, +z1}:
      no_term(Arm<ds, T, k, X>, X, h)
    case Bk.Term.All{+z0, +z1, +z2}:
      no_term(Arm<ds, T, k, X>, X, h)
    case Bk.Term.Lam{+z0, +z1}:
      no_term(Arm<ds, T, k, X>, X, h)
    case Bk.Term.App{+z0, +z1, +z2}:
      no_term(Arm<ds, T, k, X>, X, h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      match z0:
        case Bk.Quan.Q0{}:
          no_term(Arm<ds, T, k, X>, X, h)
        case Bk.Quan.Q1{}:
          arm.if(Sw.Type.has(Sw.Type.form(bk, z1), k), ds, k, z1, z2, Sw.Type.form(bk, Ev.Term.inst(z2, Bk.Term.Lab{k})), X, (g => enum(ds, live, bk, sub, z1, k, g)), form(ds, live, bk, sub, Ev.Term.inst(z2, Bk.Term.Lab{k})), h)
        case Bk.Quan.Q2{}:
          no_term(Arm<ds, T, k, X>, X, h)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      no_term(Arm<ds, T, k, X>, X, h)
    case Bk.Term.Prj{+z0}:
      no_term(Arm<ds, T, k, X>, X, h)
    case Bk.Term.Enu{+z0}:
      no_term(Arm<ds, T, k, X>, X, h)
    case Bk.Term.Lab{+z0}:
      no_term(Arm<ds, T, k, X>, X, h)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      no_term(Arm<ds, T, k, X>, X, h)
    case Bk.Term.Efq{}:
      no_term(Arm<ds, T, k, X>, X, h)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      no_term(Arm<ds, T, k, X>, X, h)
    case Bk.Term.Rfl{}:
      no_term(Arm<ds, T, k, X>, X, h)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      no_term(Arm<ds, T, k, X>, X, h)

# the constructor k with two fields, of the closed types F and G
type Pair2<-ds: List<&2, Bk.Def>, -T: Bk.Term, -k: List<&2, Word(8n)>, -F: Bk.Term, -G: Bk.Term> is Data:
  Pair2{A: Bk.Term, B: Bk.Term, C: Bk.Term, E: Bk.Term, eT: {T == Bk.Term.Sig{Bk.Quan.Q1{}, A, B} : Bk.Term}, a: Enum<ds, A, k>, cB: TD.ConvD<ds, Ev.Term.inst(B, Bk.Term.Lab{k}), Bk.Term.Sig{Bk.Quan.Q1{}, F, C}>, cC: TD.ConvD<ds, C, Bk.Term.Sig{Bk.Quan.Q1{}, G, E}>, kF: {Th.Term.is_closed(F, 0n) == True{} : Bool}, kG: {Th.Term.is_closed(G, 0n) == True{} : Bool}, e: Enum<ds, E, Pg.Program.name.unit()>}

type Snd<-ds: List<&2, Bk.Def>, -C: Bk.Term, -F0: Bk.Term, -F: Bk.Term, -G: Bk.Term> is Data:
  Snd{E: Bk.Term, eF: {F0 == F : Bk.Term}, cC: TD.ConvD<ds, C, Bk.Term.Sig{Bk.Quan.Q1{}, G, E}>, kF: {Th.Term.is_closed(F, 0n) == True{} : Bool}, kG: {Th.Term.is_closed(G, 0n) == True{} : Bool}, e: Enum<ds, E, Pg.Program.name.unit()>}

def snd.if(b: Bool, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: Sub(bk, ds), +C: Bk.Term, +F0: Bk.Term, +G0: Bk.Term, +E: Bk.Term, -F: Bk.Term, -G: Bk.Term, +eb: {Bool.and(Bool.and(Th.Term.is_closed(F0, 0n), Th.Term.is_closed(G0, 0n)), Sw.Type.has(Sw.Type.form(bk, E), Pg.Program.name.unit())) == b : Bool}, c: TD.ConvD<ds, C, Bk.Term.Sig{Bk.Quan.Q1{}, G0, E}>, +h: {Sw.Type.two.if(b, F0, G0) == Some{Sw.Two{F, G}} : Maybe<&2, Sw.Two>}) -> Snd<ds, C, F0, F, G>:
  match b:
    case False{}:
      no_two(Snd<ds, C, F0, F, G>, Sw.Two{F, G}, h)
    case True{}:
      +kFG = {K.and.l(Bool.and(Th.Term.is_closed(F0, 0n), Th.Term.is_closed(G0, 0n)), Sw.Type.has(Sw.Type.form(bk, E), Pg.Program.name.unit()), eb) : {Bool.and(Th.Term.is_closed(F0, 0n), Th.Term.is_closed(G0, 0n)) == b : Bool}}
      %Equal.cong(Maybe<&2, Sw.Two>, Bk.Term, m => two_g(m), Some{Sw.Two{F0, G0}}, Some{Sw.Two{F, G}}, h) : Snd<ds, C, F0, F, _>
      %Equal.cong(Maybe<&2, Sw.Two>, Bk.Term, m => two_f(m), Some{Sw.Two{F0, G0}}, Some{Sw.Two{F, G}}, h) : Snd<ds, C, F0, _, G0>
      Snd{E, {==}, c, K.and.l(Th.Term.is_closed(F0, 0n), Th.Term.is_closed(G0, 0n), kFG), K.and.r(Th.Term.is_closed(F0, 0n), Th.Term.is_closed(G0, 0n), kFG), enum(ds, live, bk, sub, E, Pg.Program.name.unit(), K.and.r(Bool.and(Th.Term.is_closed(F0, 0n), Th.Term.is_closed(G0, 0n)), Sw.Type.has(Sw.Type.form(bk, E), Pg.Program.name.unit()), eb))}

def snd(C1: Bk.Term, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: Sub(bk, ds), +C: Bk.Term, +F0: Bk.Term, -F: Bk.Term, -G: Bk.Term, c: TD.ConvD<ds, C, C1>, h: {Sw.Type.two.snd(bk, F0, C1) == Some{Sw.Two{F, G}} : Maybe<&2, Sw.Two>}) -> Snd<ds, C, F0, F, G>:
  match C1:
    case Bk.Term.Var{_}:
      no_two(Snd<ds, C, F0, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Ref{_}:
      no_two(Snd<ds, C, F0, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Ann{_, _}:
      no_two(Snd<ds, C, F0, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Let{_, _, _}:
      no_two(Snd<ds, C, F0, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Typ{_}:
      no_two(Snd<ds, C, F0, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Min{_, _}:
      no_two(Snd<ds, C, F0, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.All{_, _, _}:
      no_two(Snd<ds, C, F0, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Lam{_, _}:
      no_two(Snd<ds, C, F0, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.App{_, _, _}:
      no_two(Snd<ds, C, F0, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      match z0:
        case Bk.Quan.Q0{}:
          no_two(Snd<ds, C, F0, F, G>, Sw.Two{F, G}, h)
        case Bk.Quan.Q1{}:
          snd.if(Bool.and(Bool.and(Th.Term.is_closed(F0, 0n), Th.Term.is_closed(z1, 0n)), Sw.Type.has(Sw.Type.form(bk, z2), Pg.Program.name.unit())), ds, live, bk, sub, C, F0, z1, z2, F, G, {==}, c, h)
        case Bk.Quan.Q2{}:
          no_two(Snd<ds, C, F0, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Tup{_, _, _}:
      no_two(Snd<ds, C, F0, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Prj{_}:
      no_two(Snd<ds, C, F0, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Enu{_}:
      no_two(Snd<ds, C, F0, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Lab{_}:
      no_two(Snd<ds, C, F0, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Mat{_, _, _}:
      no_two(Snd<ds, C, F0, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Efq{}:
      no_two(Snd<ds, C, F0, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Eql{_, _, _}:
      no_two(Snd<ds, C, F0, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Rfl{}:
      no_two(Snd<ds, C, F0, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Rwt{_, _, _}:
      no_two(Snd<ds, C, F0, F, G>, Sw.Two{F, G}, h)

def pair2.of(-ds: List<&2, Bk.Def>, -T: Bk.Term, -k: List<&2, Word(8n)>, +F0: Bk.Term, +C: Bk.Term, -F: Bk.Term, -G: Bk.Term, x: Arm<ds, T, k, Bk.Term.Sig{Bk.Quan.Q1{}, F0, C}>, y: Snd<ds, C, F0, F, G>) -> Pair2<ds, T, k, F, G>:
  match x y:
    case Arm{+A, +B, eT, a, c} Snd{+E, eF, cC, kF, kG, e}:
      Pair2{A, B, C, E, eT, a, (%eF : TD.ConvD<ds, Ev.Term.inst(B, Bk.Term.Lab{k}), Bk.Term.Sig{Bk.Quan.Q1{}, _, C}>; c), cC, kF, kG, e}

def pair2.at(X: Bk.Term, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: Sub(bk, ds), +T: Bk.Term, +k: List<&2, Word(8n)>, -F: Bk.Term, -G: Bk.Term, e: {Sw.Type.arm(bk, T, k) == Some{X} : Maybe<Bk.Term>}, h: {Sw.Type.two(bk, Some{X}) == Some{Sw.Two{F, G}} : Maybe<&2, Sw.Two>}) -> Pair2<ds, T, k, F, G>:
  match X:
    case Bk.Term.Var{_}:
      no_two(Pair2<ds, T, k, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Ref{_}:
      no_two(Pair2<ds, T, k, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Ann{_, _}:
      no_two(Pair2<ds, T, k, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Let{_, _, _}:
      no_two(Pair2<ds, T, k, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Typ{_}:
      no_two(Pair2<ds, T, k, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Min{_, _}:
      no_two(Pair2<ds, T, k, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.All{_, _, _}:
      no_two(Pair2<ds, T, k, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Lam{_, _}:
      no_two(Pair2<ds, T, k, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.App{_, _, _}:
      no_two(Pair2<ds, T, k, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      match z0:
        case Bk.Quan.Q0{}:
          no_two(Pair2<ds, T, k, F, G>, Sw.Two{F, G}, h)
        case Bk.Quan.Q1{}:
          pair2.of(ds, T, k, z1, z2, F, G, arm(T, ds, live, bk, sub, k, X, e), snd(Sw.Type.form(bk, z2), ds, live, bk, sub, z2, z1, F, G, form(ds, live, bk, sub, z2), h))
        case Bk.Quan.Q2{}:
          no_two(Pair2<ds, T, k, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Tup{_, _, _}:
      no_two(Pair2<ds, T, k, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Prj{_}:
      no_two(Pair2<ds, T, k, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Enu{_}:
      no_two(Pair2<ds, T, k, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Lab{_}:
      no_two(Pair2<ds, T, k, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Mat{_, _, _}:
      no_two(Pair2<ds, T, k, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Efq{}:
      no_two(Pair2<ds, T, k, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Eql{_, _, _}:
      no_two(Pair2<ds, T, k, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Rfl{}:
      no_two(Pair2<ds, T, k, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Rwt{_, _, _}:
      no_two(Pair2<ds, T, k, F, G>, Sw.Two{F, G}, h)

def pair2.m(m: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: Sub(bk, ds), +T: Bk.Term, +k: List<&2, Word(8n)>, -F: Bk.Term, -G: Bk.Term, e: {Sw.Type.arm(bk, T, k) == m : Maybe<Bk.Term>}, h: {Sw.Type.two(bk, m) == Some{Sw.Two{F, G}} : Maybe<&2, Sw.Two>}) -> Pair2<ds, T, k, F, G>:
  match m:
    case None{}:
      no_two(Pair2<ds, T, k, F, G>, Sw.Two{F, G}, h)
    case Some{+X}:
      pair2.at(X, ds, live, bk, sub, T, k, F, G, e, h)

def pair2(+ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: Sub(bk, ds), +T: Bk.Term, +k: List<&2, Word(8n)>, -F: Bk.Term, -G: Bk.Term, h: {Sw.Type.two(bk, Sw.Type.arm(bk, T, k)) == Some{Sw.Two{F, G}} : Maybe<&2, Sw.Two>}) -> Pair2<ds, T, k, F, G>:
  pair2.m(Sw.Type.arm(bk, T, k), ds, live, bk, sub, T, k, F, G, {==}, h)

# Bytes
# -----

# Turns
# -----

# main
# ----

def got_has.if(b: Bool, -d0: Bk.Def, -r: Maybe<Bk.Def>, -d: Bk.Def, m: Maybe<&2, Nat>, h: {Ev.Book.get.if(b, d0, r) == Some{d} : Maybe<Bk.Def>}, rec: {r == Some{d} : Maybe<Bk.Def>} -> {K.Maybe.is(Nat, m) == True{} : Bool}) -> {K.Maybe.is(Nat, Lv.Book.index.if(b, m)) == True{} : Bool}:
  match b m:
    case True{} _:
      {==}
    case False{} None{}:
      rec(h)
    case False{} Some{_}:
      {==}

def got_has(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -d: Bk.Def, h: {Ev.Book.get(ds, k) == Some{d} : Maybe<Bk.Def>}) -> {A.Book.has(ds, k) == True{} : Bool}:
  match ds:
    case Nil{}:
      no_def({A.Book.has(ds, k) == True{} : Bool}, d, h)
    case Con{Bk.Def{+n, +T, +v, +o}, +tail}:
      got_has.if(Sd.Name.is_eq(n, k), Bk.Def{n, T, v, o}, Ev.Book.get(tail, k), d, Lv.Book.index(tail, k), h, (g => got_has(tail, k, d, g)))

# the start term is live where main is
def start_live(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, h: {A.Book.has(ds, Pg.Program.name.main()) == True{} : Bool}) -> {Cl.Term.is_live(ds, Pg.Program.start(i)) == True{} : Bool}:
  RL.good.live(ds, Pg.Program.start(i), RL.good.app(Bk.Quan.Q1{}, Bk.Term.Ref{Pg.Program.name.main()}, Pg.Program.bytes(i), ds, h, SE.bytes_closed(i), SE.bytes_alive(i, ds)))

# Claim.same
# ----------
