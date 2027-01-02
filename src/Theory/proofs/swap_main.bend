import Base
import ../../Book/Same/proof.bend as Smp
import ../../Book/Same/impl.bend as Smi
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Shared/proofs/kit.bend as K
import ../impl.bend as Th
import ../live.bend as Lv
import ../claims.bend as Cl
import ../swaps.bend as Sw
import ./meta_subst.bend as MS
import ./run_live_alive.bend as A
import ./run_live_subst.bend as Sb
import ./run_ends_size.bend as Z
import ../../Program/impl.bend as Pg
import ../../Session/impl.bend as Ss
import ../../Compiler/Prims/proofs/kit.bend as Np
import ./typed_data.bend as TD
import ./par.bend as P
import ./pars.bend as PS
import ./meta_conv.bend as MC
import ./meta_fits.bend as MF
import ./run_live_steps.bend as LS
import ./run_live.bend as RL
import ./run_reduces.bend as RR
import ./run_rewrite.bend as RW
import ./run_type.bend as RT
import ./run_type_conv.bend as RC
import ./swap_test.bend as ST
import ./swap_vals.bend as SV
import ./swap_program.bend as SG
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
    case Con{Bk.Def{+n, +T, +v, +o}, +tail}:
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
      ((%Equal.sym(List<&2, Word(8n)>, n, k, named(ds, k, n, T, v, o, e)) : {Ev.Book.get(ds, _) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}; e), Unit{})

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
    case LS.Step.app_x{+q, +f, +x, +y, vf, hq, s, et, eu}:
      %e1 : Th.Pars<ds, _, u>
      %Equal.sym(Bk.Term, u, Bk.Term.App{q, f, y}, eu) : Th.Pars<ds, t, _>
      %Equal.sym(Bk.Term, t, Bk.Term.App{q, f, x}, et) : Th.Pars<ds, _, Bk.Term.App{q, f, y}>
      PS.app_x(ds, q, f, x, y, sub_pars(ds, book, x, y, bk, sub, s, x, {==}), x, {==})
    case LS.Step.let_v{+q, +v, +w, +f, hq, s, et, eu}:
      %e1 : Th.Pars<ds, _, u>
      %Equal.sym(Bk.Term, u, Bk.Term.Let{q, w, f}, eu) : Th.Pars<ds, t, _>
      %Equal.sym(Bk.Term, t, Bk.Term.Let{q, v, f}, et) : Th.Pars<ds, _, Bk.Term.Let{q, w, f}>
      PS.let_v(ds, q, f, v, w, sub_pars(ds, book, v, w, bk, sub, s, v, {==}), v, {==})
    case LS.Step.tup_a{+q, +a, +c, +b, hq, s, et, eu}:
      %e1 : Th.Pars<ds, _, u>
      %Equal.sym(Bk.Term, u, Bk.Term.Tup{q, c, b}, eu) : Th.Pars<ds, t, _>
      %Equal.sym(Bk.Term, t, Bk.Term.Tup{q, a, b}, et) : Th.Pars<ds, _, Bk.Term.Tup{q, c, b}>
      PS.tup_a(ds, q, b, a, c, sub_pars(ds, book, a, c, bk, sub, s, a, {==}), a, {==})
    case LS.Step.tup_b{+q, +a, +b, +c, va, s, et, eu}:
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
    case LS.Step.min_b{+a, +b, +c, va, s, et, eu}:
      %e1 : Th.Pars<ds, _, u>
      %Equal.sym(Bk.Term, u, Bk.Term.Min{a, c}, eu) : Th.Pars<ds, t, _>
      %Equal.sym(Bk.Term, t, Bk.Term.Min{a, b}, et) : Th.Pars<ds, _, Bk.Term.Min{a, c}>
      PS.min_b(ds, a, b, c, sub_pars(ds, book, b, c, bk, sub, s, b, {==}), b, {==})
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
      RR.call_pars(ds, book, t1, u, k, n, T, v, o, (%e1 : {Ev.Term.head(_) == Bk.Term.Ref{k} : Bk.Term}; hh), sub_get(bk, ds, sub, k, Bk.Def{n, T, v, o}, hd), (%e1 : LS.Walk<v, Nil{}, Ev.Term.args(_, Nil{}), u>; w))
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
    case Bk.Term.Var{+z0}:
      K.ff(Enum<ds, E, k>, h)
    case Bk.Term.Ref{+z0}:
      K.ff(Enum<ds, E, k>, h)
    case Bk.Term.Ann{+z0, +z1}:
      K.ff(Enum<ds, E, k>, h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.ff(Enum<ds, E, k>, h)
    case Bk.Term.Typ{+z0}:
      K.ff(Enum<ds, E, k>, h)
    case Bk.Term.Min{+z0, +z1}:
      K.ff(Enum<ds, E, k>, h)
    case Bk.Term.All{+z0, +z1, +z2}:
      K.ff(Enum<ds, E, k>, h)
    case Bk.Term.Lam{+z0, +z1}:
      K.ff(Enum<ds, E, k>, h)
    case Bk.Term.App{+z0, +z1, +z2}:
      K.ff(Enum<ds, E, k>, h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      K.ff(Enum<ds, E, k>, h)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      K.ff(Enum<ds, E, k>, h)
    case Bk.Term.Prj{+z0}:
      K.ff(Enum<ds, E, k>, h)
    case Bk.Term.Enu{+z0}:
      Enum{z0, c, h}
    case Bk.Term.Lab{+z0}:
      K.ff(Enum<ds, E, k>, h)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      K.ff(Enum<ds, E, k>, h)
    case Bk.Term.Efq{}:
      K.ff(Enum<ds, E, k>, h)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      K.ff(Enum<ds, E, k>, h)
    case Bk.Term.Rfl{}:
      K.ff(Enum<ds, E, k>, h)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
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
      no_term(Arm<ds, Bk.Term.Var{z0}, k, X>, X, h)
    case Bk.Term.Ref{+z0}:
      no_term(Arm<ds, Bk.Term.Ref{z0}, k, X>, X, h)
    case Bk.Term.Ann{+z0, +z1}:
      no_term(Arm<ds, Bk.Term.Ann{z0, z1}, k, X>, X, h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      no_term(Arm<ds, Bk.Term.Let{z0, z1, z2}, k, X>, X, h)
    case Bk.Term.Typ{+z0}:
      no_term(Arm<ds, Bk.Term.Typ{z0}, k, X>, X, h)
    case Bk.Term.Min{+z0, +z1}:
      no_term(Arm<ds, Bk.Term.Min{z0, z1}, k, X>, X, h)
    case Bk.Term.All{+z0, +z1, +z2}:
      no_term(Arm<ds, Bk.Term.All{z0, z1, z2}, k, X>, X, h)
    case Bk.Term.Lam{+z0, +z1}:
      no_term(Arm<ds, Bk.Term.Lam{z0, z1}, k, X>, X, h)
    case Bk.Term.App{+z0, +z1, +z2}:
      no_term(Arm<ds, Bk.Term.App{z0, z1, z2}, k, X>, X, h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      match z0:
        case Bk.Quan.Q0{}:
          no_term(Arm<ds, Bk.Term.Sig{Bk.Quan.Q0{}, z1, z2}, k, X>, X, h)
        case Bk.Quan.Q1{}:
          arm.if(Sw.Type.has(Sw.Type.form(bk, z1), k), ds, k, z1, z2, Sw.Type.form(bk, Ev.Term.inst(z2, Bk.Term.Lab{k})), X, (g => enum(ds, live, bk, sub, z1, k, g)), form(ds, live, bk, sub, Ev.Term.inst(z2, Bk.Term.Lab{k})), h)
        case Bk.Quan.Q2{}:
          no_term(Arm<ds, Bk.Term.Sig{Bk.Quan.Q2{}, z1, z2}, k, X>, X, h)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      no_term(Arm<ds, Bk.Term.Tup{z0, z1, z2}, k, X>, X, h)
    case Bk.Term.Prj{+z0}:
      no_term(Arm<ds, Bk.Term.Prj{z0}, k, X>, X, h)
    case Bk.Term.Enu{+z0}:
      no_term(Arm<ds, Bk.Term.Enu{z0}, k, X>, X, h)
    case Bk.Term.Lab{+z0}:
      no_term(Arm<ds, Bk.Term.Lab{z0}, k, X>, X, h)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      no_term(Arm<ds, Bk.Term.Mat{z0, z1, z2}, k, X>, X, h)
    case Bk.Term.Efq{}:
      no_term(Arm<ds, Bk.Term.Efq{}, k, X>, X, h)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      no_term(Arm<ds, Bk.Term.Eql{z0, z1, z2}, k, X>, X, h)
    case Bk.Term.Rfl{}:
      no_term(Arm<ds, Bk.Term.Rfl{}, k, X>, X, h)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      no_term(Arm<ds, Bk.Term.Rwt{z0, z1, z2}, k, X>, X, h)

# the constructor k without fields
def none.arm(-ds: List<&2, Bk.Def>, +T: Bk.Term, +k: List<&2, Word(8n)>, +X: Bk.Term, x: Arm<ds, T, k, X>, u: Enum<ds, X, Pg.Program.name.unit()>) -> TD.TypedD<ds, Nil{}, Pg.Program.ctor(k, Nil{}), T>:
  match x:
    case Arm{+A, +B, eT, a, c}:
      TD.TypedD.tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Lab{Pg.Program.name.unit()}, A, B, lab_typed(ds, A, k, a), RW.at_conv(ds, Bk.Term.Lab{Pg.Program.name.unit()}, X, Ev.Term.inst(B, Bk.Term.Lab{k}), lab_typed(ds, X, Pg.Program.name.unit(), u), TD.ConvD.sym(ds, Ev.Term.inst(B, Bk.Term.Lab{k}), X, c)), {==}, eT}

def none.at(m: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: Sub(bk, ds), +T: Bk.Term, +k: List<&2, Word(8n)>, e: {Sw.Type.arm(bk, T, k) == m : Maybe<Bk.Term>}, h: {Sw.Type.none(m) == True{} : Bool}) -> TD.TypedD<ds, Nil{}, Pg.Program.ctor(k, Nil{}), T>:
  match m:
    case None{}:
      K.ff(TD.TypedD<ds, Nil{}, Pg.Program.ctor(k, Nil{}), T>, h)
    case Some{+X}:
      none.arm(ds, T, k, X, arm(T, ds, live, bk, sub, k, X, e), enum.of(X, ds, X, Pg.Program.name.unit(), TD.ConvD.refl(ds, X), h))

def none(+ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: Sub(bk, ds), +T: Bk.Term, +k: List<&2, Word(8n)>, h: {Sw.Type.none(Sw.Type.arm(bk, T, k)) == True{} : Bool}) -> TD.TypedD<ds, Nil{}, Pg.Program.ctor(k, Nil{}), T>:
  none.at(Sw.Type.arm(bk, T, k), ds, live, bk, sub, T, k, {==}, h)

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
      +kFG = {K.and.l(Bool.and(Th.Term.is_closed(F0, 0n), Th.Term.is_closed(G0, 0n)), Sw.Type.has(Sw.Type.form(bk, E), Pg.Program.name.unit()), eb) : {Bool.and(Th.Term.is_closed(F0, 0n), Th.Term.is_closed(G0, 0n)) == True{} : Bool}}
      %Equal.cong(Maybe<&2, Sw.Two>, Bk.Term, m => two_g(m), Some{Sw.Two{F0, G0}}, Some{Sw.Two{F, G}}, h) : Snd<ds, C, F0, F, _>
      %Equal.cong(Maybe<&2, Sw.Two>, Bk.Term, m => two_f(m), Some{Sw.Two{F0, G0}}, Some{Sw.Two{F, G}}, h) : Snd<ds, C, F0, _, G0>
      Snd{E, {==}, c, K.and.l(Th.Term.is_closed(F0, 0n), Th.Term.is_closed(G0, 0n), kFG), K.and.r(Th.Term.is_closed(F0, 0n), Th.Term.is_closed(G0, 0n), kFG), enum(ds, live, bk, sub, E, Pg.Program.name.unit(), K.and.r(Bool.and(Th.Term.is_closed(F0, 0n), Th.Term.is_closed(G0, 0n)), Sw.Type.has(Sw.Type.form(bk, E), Pg.Program.name.unit()), eb))}

def snd(C1: Bk.Term, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: Sub(bk, ds), +C: Bk.Term, +F0: Bk.Term, -F: Bk.Term, -G: Bk.Term, c: TD.ConvD<ds, C, C1>, h: {Sw.Type.two.snd(bk, F0, C1) == Some{Sw.Two{F, G}} : Maybe<&2, Sw.Two>}) -> Snd<ds, C, F0, F, G>:
  match C1:
    case Bk.Term.Var{+z0}:
      no_two(Snd<ds, C, F0, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Ref{+z0}:
      no_two(Snd<ds, C, F0, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Ann{+z0, +z1}:
      no_two(Snd<ds, C, F0, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      no_two(Snd<ds, C, F0, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Typ{+z0}:
      no_two(Snd<ds, C, F0, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Min{+z0, +z1}:
      no_two(Snd<ds, C, F0, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.All{+z0, +z1, +z2}:
      no_two(Snd<ds, C, F0, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Lam{+z0, +z1}:
      no_two(Snd<ds, C, F0, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.App{+z0, +z1, +z2}:
      no_two(Snd<ds, C, F0, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      match z0:
        case Bk.Quan.Q0{}:
          no_two(Snd<ds, C, F0, F, G>, Sw.Two{F, G}, h)
        case Bk.Quan.Q1{}:
          snd.if(Bool.and(Bool.and(Th.Term.is_closed(F0, 0n), Th.Term.is_closed(z1, 0n)), Sw.Type.has(Sw.Type.form(bk, z2), Pg.Program.name.unit())), ds, live, bk, sub, C, F0, z1, z2, F, G, {==}, c, h)
        case Bk.Quan.Q2{}:
          no_two(Snd<ds, C, F0, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      no_two(Snd<ds, C, F0, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Prj{+z0}:
      no_two(Snd<ds, C, F0, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Enu{+z0}:
      no_two(Snd<ds, C, F0, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Lab{+z0}:
      no_two(Snd<ds, C, F0, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      no_two(Snd<ds, C, F0, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Efq{}:
      no_two(Snd<ds, C, F0, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      no_two(Snd<ds, C, F0, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Rfl{}:
      no_two(Snd<ds, C, F0, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      no_two(Snd<ds, C, F0, F, G>, Sw.Two{F, G}, h)

def pair2.of(-ds: List<&2, Bk.Def>, -T: Bk.Term, -k: List<&2, Word(8n)>, +F0: Bk.Term, +C: Bk.Term, -F: Bk.Term, -G: Bk.Term, x: Arm<ds, T, k, Bk.Term.Sig{Bk.Quan.Q1{}, F0, C}>, y: Snd<ds, C, F0, F, G>) -> Pair2<ds, T, k, F, G>:
  match x y:
    case Arm{+A, +B, eT, a, c} Snd{+E, eF, cC, kF, kG, e}:
      Pair2{A, B, C, E, eT, a, (%eF : TD.ConvD<ds, Ev.Term.inst(B, Bk.Term.Lab{k}), Bk.Term.Sig{Bk.Quan.Q1{}, _, C}>; c), cC, kF, kG, e}

def pair2.at(X: Bk.Term, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: Sub(bk, ds), +T: Bk.Term, +k: List<&2, Word(8n)>, -F: Bk.Term, -G: Bk.Term, e: {Sw.Type.arm(bk, T, k) == Some{X} : Maybe<Bk.Term>}, h: {Sw.Type.two(bk, Some{X}) == Some{Sw.Two{F, G}} : Maybe<&2, Sw.Two>}) -> Pair2<ds, T, k, F, G>:
  match X:
    case Bk.Term.Var{+z0}:
      no_two(Pair2<ds, T, k, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Ref{+z0}:
      no_two(Pair2<ds, T, k, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Ann{+z0, +z1}:
      no_two(Pair2<ds, T, k, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      no_two(Pair2<ds, T, k, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Typ{+z0}:
      no_two(Pair2<ds, T, k, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Min{+z0, +z1}:
      no_two(Pair2<ds, T, k, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.All{+z0, +z1, +z2}:
      no_two(Pair2<ds, T, k, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Lam{+z0, +z1}:
      no_two(Pair2<ds, T, k, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.App{+z0, +z1, +z2}:
      no_two(Pair2<ds, T, k, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      match z0:
        case Bk.Quan.Q0{}:
          no_two(Pair2<ds, T, k, F, G>, Sw.Two{F, G}, h)
        case Bk.Quan.Q1{}:
          pair2.of(ds, T, k, z1, z2, F, G, arm(T, ds, live, bk, sub, k, Bk.Term.Sig{Bk.Quan.Q1{}, z1, z2}, e), snd(Sw.Type.form(bk, z2), ds, live, bk, sub, z2, z1, F, G, form(ds, live, bk, sub, z2), h))
        case Bk.Quan.Q2{}:
          no_two(Pair2<ds, T, k, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      no_two(Pair2<ds, T, k, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Prj{+z0}:
      no_two(Pair2<ds, T, k, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Enu{+z0}:
      no_two(Pair2<ds, T, k, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Lab{+z0}:
      no_two(Pair2<ds, T, k, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      no_two(Pair2<ds, T, k, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Efq{}:
      no_two(Pair2<ds, T, k, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      no_two(Pair2<ds, T, k, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Rfl{}:
      no_two(Pair2<ds, T, k, F, G>, Sw.Two{F, G}, h)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      no_two(Pair2<ds, T, k, F, G>, Sw.Two{F, G}, h)

def pair2.m(m: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: Sub(bk, ds), +T: Bk.Term, +k: List<&2, Word(8n)>, -F: Bk.Term, -G: Bk.Term, e: {Sw.Type.arm(bk, T, k) == m : Maybe<Bk.Term>}, h: {Sw.Type.two(bk, m) == Some{Sw.Two{F, G}} : Maybe<&2, Sw.Two>}) -> Pair2<ds, T, k, F, G>:
  match m:
    case None{}:
      no_two(Pair2<ds, T, k, F, G>, Sw.Two{F, G}, h)
    case Some{+X}:
      pair2.at(X, ds, live, bk, sub, T, k, F, G, e, h)

def pair2(+ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: Sub(bk, ds), +T: Bk.Term, +k: List<&2, Word(8n)>, -F: Bk.Term, -G: Bk.Term, h: {Sw.Type.two(bk, Sw.Type.arm(bk, T, k)) == Some{Sw.Two{F, G}} : Maybe<&2, Sw.Two>}) -> Pair2<ds, T, k, F, G>:
  pair2.m(Sw.Type.arm(bk, T, k), ds, live, bk, sub, T, k, F, G, {==}, h)

def unit_in(+ds: List<&2, Bk.Def>, +E: Bk.Term, +f: Bk.Term, +g: Bk.Term, x: Enum<ds, E, Pg.Program.name.unit()>) -> TD.TypedD<ds, Nil{}, Bk.Term.Lab{Pg.Program.name.unit()}, Ev.Term.inst(Ev.Term.subst(E, Con{f, Nil{}}, 1n), g)>:
  match x:
    case Enum{+ks, c, h}:
      lab_typed(ds, Ev.Term.inst(Ev.Term.subst(E, Con{f, Nil{}}, 1n), g), Pg.Program.name.unit(), Enum{ks, TD.ConvD.subst(ds, Ev.Term.subst(E, Con{f, Nil{}}, 1n), Bk.Term.Enu{ks}, TD.ConvD.subst(ds, E, Bk.Term.Enu{ks}, c, Con{f, Nil{}}, 1n), Con{g, Nil{}}, 0n), h})

# its value, of typed fields
def two_typed(+ds: List<&2, Bk.Def>, +T: Bk.Term, +k: List<&2, Word(8n)>, +F: Bk.Term, +G: Bk.Term, +f: Bk.Term, +g: Bk.Term, x: Pair2<ds, T, k, F, G>, pf: TD.TypedD<ds, Nil{}, f, F>, pg: TD.TypedD<ds, Nil{}, g, G>) -> TD.TypedD<ds, Nil{}, Pg.Program.ctor(k, Con{f, Con{g, Nil{}}}), T>:
  match x:
    case Pair2{+A, +B, +C, +E, eT, a, cB, cC, kF, +kG, e}:
      TD.TypedD.tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, f, Bk.Term.Tup{Bk.Quan.Q1{}, g, Bk.Term.Lab{Pg.Program.name.unit()}}}, A, B, lab_typed(ds, A, k, a),
        RW.at_conv(ds, Bk.Term.Tup{Bk.Quan.Q1{}, f, Bk.Term.Tup{Bk.Quan.Q1{}, g, Bk.Term.Lab{Pg.Program.name.unit()}}}, Bk.Term.Sig{Bk.Quan.Q1{}, F, C}, Ev.Term.inst(B, Bk.Term.Lab{k}),
          TD.TypedD.tup{Bk.Quan.Q1{}, f, Bk.Term.Tup{Bk.Quan.Q1{}, g, Bk.Term.Lab{Pg.Program.name.unit()}}, F, C, pf,
            RW.at_conv(ds, Bk.Term.Tup{Bk.Quan.Q1{}, g, Bk.Term.Lab{Pg.Program.name.unit()}}, Ev.Term.inst(Bk.Term.Sig{Bk.Quan.Q1{}, G, E}, f), Ev.Term.inst(C, f),
              TD.TypedD.tup{Bk.Quan.Q1{}, g, Bk.Term.Lab{Pg.Program.name.unit()}, Ev.Term.inst(G, f), Ev.Term.subst(E, Con{f, Nil{}}, 1n), (%MS.closed_any(G, Con{f, Nil{}}, 0n, kG) : TD.TypedD<ds, Nil{}, g, _>; pg), unit_in(ds, E, f, g, e), {==}, {==}},
              TD.ConvD.sym(ds, Ev.Term.inst(C, f), Ev.Term.inst(Bk.Term.Sig{Bk.Quan.Q1{}, G, E}, f), TD.ConvD.subst(ds, C, Bk.Term.Sig{Bk.Quan.Q1{}, G, E}, cC, Con{f, Nil{}}, 0n))),
            {==}, {==}},
          TD.ConvD.sym(ds, Ev.Term.inst(B, Bk.Term.Lab{k}), Bk.Term.Sig{Bk.Quan.Q1{}, F, C}, cB)),
        {==}, eT}

# Bytes
# -----

def back_to(+ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: Sub(bk, ds), +t: Bk.Term, +T: Bk.Term, p: TD.TypedD<ds, Nil{}, t, Sw.Type.form(bk, T)>) -> TD.TypedD<ds, Nil{}, t, T>:
  RW.at_conv(ds, t, Sw.Type.form(bk, T), T, p, TD.ConvD.sym(ds, T, Sw.Type.form(bk, T), form(ds, live, bk, sub, T)))

def bit_typed(b: Bool, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: Sub(bk, ds), +T: Bk.Term, h: {Sw.Bit.is_type(bk, T) == True{} : Bool}) -> TD.TypedD<ds, Nil{}, Pg.Program.bit(b), T>:
  match b:
    case True{}:
      none(ds, live, bk, sub, T, Pg.Program.name.true(), K.and.l(Sw.Type.none(Sw.Type.arm(bk, T, Pg.Program.name.true())), Sw.Type.none(Sw.Type.arm(bk, T, Pg.Program.name.false())), h))
    case False{}:
      none(ds, live, bk, sub, T, Pg.Program.name.false(), K.and.r(Sw.Type.none(Sw.Type.arm(bk, T, Pg.Program.name.true())), Sw.Type.none(Sw.Type.arm(bk, T, Pg.Program.name.false())), h))

def word_con(x: Maybe<&2, Sw.Two>, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: Sub(bk, ds), +T: Bk.Term, +b: Bool, +w: Bk.Term, e: {Sw.Type.two(bk, Sw.Type.arm(bk, T, Pg.Program.name.wcon())) == x : Maybe<&2, Sw.Two>}, h: {Sw.Word.bit(bk, x) == True{} : Bool}, p: TD.TypedD<ds, Nil{}, w, Sw.Word.rest(bk, x)>) -> TD.TypedD<ds, Nil{}, Pg.Program.ctor(Pg.Program.name.wcon(), Con{Pg.Program.bit(b), Con{w, Nil{}}}), T>:
  match x:
    case None{}:
      K.ff(TD.TypedD<ds, Nil{}, Pg.Program.ctor(Pg.Program.name.wcon(), Con{Pg.Program.bit(b), Con{w, Nil{}}}), T>, h)
    case Some{Sw.Two{+F, +G}}:
      two_typed(ds, T, Pg.Program.name.wcon(), F, G, Pg.Program.bit(b), w, pair2(ds, live, bk, sub, T, Pg.Program.name.wcon(), F, G, e), back_to(ds, live, bk, sub, Pg.Program.bit(b), F, bit_typed(b, ds, live, bk, sub, Sw.Type.form(bk, F), h)), back_to(ds, live, bk, sub, w, G, p))

def word_typed(n: Nat, w: Word(n), +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: Sub(bk, ds), +T: Bk.Term, +h: {Sw.Word.is_type(n, bk, T) == True{} : Bool}) -> TD.TypedD<ds, Nil{}, Pg.Program.word(n, w), T>:
  match n:
    case 0n:
      none(ds, live, bk, sub, T, Pg.Program.name.wnil(), h)
    case 1n++p:
      match w:
        case WCon{+b, +t}:
          +x = {Sw.Type.two(bk, Sw.Type.arm(bk, T, Pg.Program.name.wcon())) : Maybe<&2, Sw.Two>}
          word_con(x, ds, live, bk, sub, T, b, Pg.Program.word(p, t), {==}, K.and.l(Sw.Word.bit(bk, x), Sw.Word.is_type(p, bk, Sw.Word.rest(bk, x)), h),
            word_typed(p, t, ds, live, bk, sub, Sw.Word.rest(bk, x), K.and.r(Sw.Word.bit(bk, x), Sw.Word.is_type(p, bk, Sw.Word.rest(bk, x)), h)))

def bytes_con(x: Maybe<&2, Sw.Two>, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: Sub(bk, ds), +D: Bk.Term, +w: Word(8n), +t: Bk.Term, e: {Sw.Type.two(bk, Sw.Type.arm(bk, D, Pg.Program.name.con())) == x : Maybe<&2, Sw.Two>}, +h: {Sw.Bytes.con(bk, x, D) == True{} : Bool}, p: TD.TypedD<ds, Nil{}, t, D>) -> TD.TypedD<ds, Nil{}, Pg.Program.ctor(Pg.Program.name.con(), Con{Pg.Program.word(8n, w), Con{t, Nil{}}}), D>:
  match x:
    case None{}:
      K.ff(TD.TypedD<ds, Nil{}, Pg.Program.ctor(Pg.Program.name.con(), Con{Pg.Program.word(8n, w), Con{t, Nil{}}}), D>, h)
    case Some{Sw.Two{+F, +G}}:
      two_typed(ds, D, Pg.Program.name.con(), F, G, Pg.Program.word(8n, w), t, pair2(ds, live, bk, sub, D, Pg.Program.name.con(), F, G, e),
        back_to(ds, live, bk, sub, Pg.Program.word(8n, w), F, word_typed(8n, w, ds, live, bk, sub, Sw.Type.form(bk, F), K.and.l(Sw.Word.is_type(8n, bk, Sw.Type.form(bk, F)), Smi.Term.same(Sw.Type.form(bk, G), D), h))),
        back_to(ds, live, bk, sub, t, G, (%Equal.sym(Bk.Term, Sw.Type.form(bk, G), D, Smp.term.eq(Sw.Type.form(bk, G), D, K.and.r(Sw.Word.is_type(8n, bk, Sw.Type.form(bk, F)), Smi.Term.same(Sw.Type.form(bk, G), D), h))) : TD.TypedD<ds, Nil{}, t, _>; p)))

# the bytes i are typed at a type that passes the test
def bytes_typed(i: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: Sub(bk, ds), +D: Bk.Term, +h: {Sw.Bytes.is_type(bk, D) == True{} : Bool}) -> TD.TypedD<ds, Nil{}, Pg.Program.bytes(i), D>:
  match i:
    case Nil{}:
      none(ds, live, bk, sub, D, Pg.Program.name.nil(), K.and.l(Sw.Type.none(Sw.Type.arm(bk, D, Pg.Program.name.nil())), Sw.Bytes.con(bk, Sw.Type.two(bk, Sw.Type.arm(bk, D, Pg.Program.name.con())), D), h))
    case Con{+w, +rest}:
      bytes_con(Sw.Type.two(bk, Sw.Type.arm(bk, D, Pg.Program.name.con())), ds, live, bk, sub, D, w, Pg.Program.bytes(rest), {==}, K.and.r(Sw.Type.none(Sw.Type.arm(bk, D, Pg.Program.name.nil())), Sw.Bytes.con(bk, Sw.Type.two(bk, Sw.Type.arm(bk, D, Pg.Program.name.con())), D), h), bytes_typed(rest, ds, live, bk, sub, D, h))

# Turns
# -----

# the turn that takes r at T1, whose next type is again T
def Nexts(-ds: List<&2, Bk.Def>, -T1: Bk.Term, -r: List<&2, Word(8n)>, -T: Bk.Term) -> Data:
  Sigma<&2, &2, Bk.Term, U => Sigma<&2, &2, Sw.Turn<ds, T1, r, U>, _ => TD.ConvD<ds, U, T>>>

def turn.all(+ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: Sub(bk, ds), +D: Bk.Term, +T: Bk.Term, +T1: Bk.Term, +c: TD.ConvD<ds, T1, T>, +r: List<&2, Word(8n)>, +pr: TD.TypedD<ds, Nil{}, Pg.Program.bytes(r), D>, +F: Bk.Term, +G: Bk.Term, +p: Bk.Quan, +X: Bk.Term, +U: Bk.Term, cG: TD.ConvD<ds, G, Bk.Term.All{p, X, U}>, x: Pair2<ds, T, Ss.Session.name.do(), F, G>, +h: {Bool.and(Bool.and(Bool.and(Bool.and(Ev.Quan.live(p), Th.Term.is_closed(X, 0n)), Th.Term.is_closed(U, 0n)), Smi.Term.same(Sw.Type.form(bk, X), D)), Smi.Term.same(Sw.Type.form(bk, U), T)) == True{} : Bool}) -> Nexts(ds, T1, r, T):
  match x:
    case Pair2{+A, +B, +C, +E, +eT, a, cB, cC, kF, kG, e}:
      +h1 = {K.and.l(Bool.and(Bool.and(Bool.and(Ev.Quan.live(p), Th.Term.is_closed(X, 0n)), Th.Term.is_closed(U, 0n)), Smi.Term.same(Sw.Type.form(bk, X), D)), Smi.Term.same(Sw.Type.form(bk, U), T), h) : {Bool.and(Bool.and(Bool.and(Ev.Quan.live(p), Th.Term.is_closed(X, 0n)), Th.Term.is_closed(U, 0n)), Smi.Term.same(Sw.Type.form(bk, X), D)) == True{} : Bool}}
      +h2 = {K.and.l(Bool.and(Bool.and(Ev.Quan.live(p), Th.Term.is_closed(X, 0n)), Th.Term.is_closed(U, 0n)), Smi.Term.same(Sw.Type.form(bk, X), D), h1) : {Bool.and(Bool.and(Ev.Quan.live(p), Th.Term.is_closed(X, 0n)), Th.Term.is_closed(U, 0n)) == True{} : Bool}}
      +h3 = {K.and.l(Bool.and(Ev.Quan.live(p), Th.Term.is_closed(X, 0n)), Th.Term.is_closed(U, 0n), h2) : {Bool.and(Ev.Quan.live(p), Th.Term.is_closed(X, 0n)) == True{} : Bool}}
      +eD = {Smp.term.eq(Sw.Type.form(bk, X), D, K.and.r(Bool.and(Bool.and(Ev.Quan.live(p), Th.Term.is_closed(X, 0n)), Th.Term.is_closed(U, 0n)), Smi.Term.same(Sw.Type.form(bk, X), D), h1)) : {Sw.Type.form(bk, X) == D : Bk.Term}}
      +eU = {Smp.term.eq(Sw.Type.form(bk, U), T, K.and.r(Bool.and(Bool.and(Bool.and(Ev.Quan.live(p), Th.Term.is_closed(X, 0n)), Th.Term.is_closed(U, 0n)), Smi.Term.same(Sw.Type.form(bk, X), D)), Smi.Term.same(Sw.Type.form(bk, U), T), h)) : {Sw.Type.form(bk, U) == T : Bk.Term}}
      (U, (Sw.Turn.asks{A, B, F, C, p, X, E, (%eT : TD.ConvD<ds, T1, _>; c), cB, RC.conv(ds, C, Bk.Term.Sig{Bk.Quan.Q1{}, G, E}, Bk.Term.Sig{Bk.Quan.Q1{}, Bk.Term.All{p, X, U}, E}, cC, TD.ConvD.of(ds, Bk.Term.Sig{Bk.Quan.Q1{}, G, E}, Bk.Term.Sig{Bk.Quan.Q1{}, Bk.Term.All{p, X, U}, E}, MC.conv_sig(ds, Bk.Quan.Q1{}, G, E, Bk.Term.All{p, X, U}, E, TD.ConvD.th(ds, G, Bk.Term.All{p, X, U}, cG), P.conv_refl(ds, E)))),
        K.and.l(Ev.Quan.live(p), Th.Term.is_closed(X, 0n), h3), K.and.r(Ev.Quan.live(p), Th.Term.is_closed(X, 0n), h3), K.and.r(Bool.and(Ev.Quan.live(p), Th.Term.is_closed(X, 0n)), Th.Term.is_closed(U, 0n), h2),
        back_to(ds, live, bk, sub, Pg.Program.bytes(r), X, (%Equal.sym(Bk.Term, Sw.Type.form(bk, X), D, eD) : TD.TypedD<ds, Nil{}, Pg.Program.bytes(r), _>; pr))}, (%eU : TD.ConvD<ds, U, _>; form(ds, live, bk, sub, U))))

def turn.next(K1: Bk.Term, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: Sub(bk, ds), +D: Bk.Term, +T: Bk.Term, +T1: Bk.Term, +c: TD.ConvD<ds, T1, T>, +r: List<&2, Word(8n)>, +pr: TD.TypedD<ds, Nil{}, Pg.Program.bytes(r), D>, +F: Bk.Term, +G: Bk.Term, cG: TD.ConvD<ds, G, K1>, x: Pair2<ds, T, Ss.Session.name.do(), F, G>, h: {Sw.Turn.next(bk, D, T, K1) == True{} : Bool}) -> Nexts(ds, T1, r, T):
  match K1:
    case Bk.Term.Var{+z0}:
      K.ff(Nexts(ds, T1, r, T), h)
    case Bk.Term.Ref{+z0}:
      K.ff(Nexts(ds, T1, r, T), h)
    case Bk.Term.Ann{+z0, +z1}:
      K.ff(Nexts(ds, T1, r, T), h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.ff(Nexts(ds, T1, r, T), h)
    case Bk.Term.Typ{+z0}:
      K.ff(Nexts(ds, T1, r, T), h)
    case Bk.Term.Min{+z0, +z1}:
      K.ff(Nexts(ds, T1, r, T), h)
    case Bk.Term.All{+z0, +z1, +z2}:
      turn.all(ds, live, bk, sub, D, T, T1, c, r, pr, F, G, z0, z1, z2, cG, x, h)
    case Bk.Term.Lam{+z0, +z1}:
      K.ff(Nexts(ds, T1, r, T), h)
    case Bk.Term.App{+z0, +z1, +z2}:
      K.ff(Nexts(ds, T1, r, T), h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      K.ff(Nexts(ds, T1, r, T), h)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      K.ff(Nexts(ds, T1, r, T), h)
    case Bk.Term.Prj{+z0}:
      K.ff(Nexts(ds, T1, r, T), h)
    case Bk.Term.Enu{+z0}:
      K.ff(Nexts(ds, T1, r, T), h)
    case Bk.Term.Lab{+z0}:
      K.ff(Nexts(ds, T1, r, T), h)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      K.ff(Nexts(ds, T1, r, T), h)
    case Bk.Term.Efq{}:
      K.ff(Nexts(ds, T1, r, T), h)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      K.ff(Nexts(ds, T1, r, T), h)
    case Bk.Term.Rfl{}:
      K.ff(Nexts(ds, T1, r, T), h)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.ff(Nexts(ds, T1, r, T), h)

def turn.do(x: Maybe<&2, Sw.Two>, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: Sub(bk, ds), +D: Bk.Term, +T: Bk.Term, +T1: Bk.Term, +c: TD.ConvD<ds, T1, T>, +r: List<&2, Word(8n)>, +pr: TD.TypedD<ds, Nil{}, Pg.Program.bytes(r), D>, e: {Sw.Type.two(bk, Sw.Type.arm(bk, T, Ss.Session.name.do())) == x : Maybe<&2, Sw.Two>}, h: {Sw.Turn.do(bk, D, T, x) == True{} : Bool}) -> Nexts(ds, T1, r, T):
  match x:
    case None{}:
      K.ff(Nexts(ds, T1, r, T), h)
    case Some{Sw.Two{+F, +G}}:
      turn.next(Sw.Type.form(bk, G), ds, live, bk, sub, D, T, T1, c, r, pr, F, G, form(ds, live, bk, sub, G), pair2(ds, live, bk, sub, T, Ss.Session.name.do(), F, G, e), h)

def turn.if(b: Bool, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: Sub(bk, ds), +D: Bk.Term, +T: Bk.Term, +T1: Bk.Term, +c: TD.ConvD<ds, T1, T>, +r: List<&2, Word(8n)>, +pr: TD.TypedD<ds, Nil{}, Pg.Program.bytes(r), D>, +ks: List<&2, List<&2, Word(8n)>>, +A: Bk.Term, +B: Bk.Term, eT: {T == Bk.Term.Sig{Bk.Quan.Q1{}, A, B} : Bk.Term}, cA: TD.ConvD<ds, A, Bk.Term.Enu{ks}>, eb: {Th.Names.has(ks, Ss.Session.name.do()) == b : Bool}, h: {Sw.Turn.if(b, bk, D, T) == True{} : Bool}) -> Nexts(ds, T1, r, T):
  match b:
    case True{}:
      turn.do(Sw.Type.two(bk, Sw.Type.arm(bk, T, Ss.Session.name.do())), ds, live, bk, sub, D, T, T1, c, r, pr, {==}, h)
    case False{}:
      (T, (Sw.Turn.halts{ks, B, RC.conv(ds, T1, T, Bk.Term.Sig{Bk.Quan.Q1{}, Bk.Term.Enu{ks}, B}, c, (%Equal.sym(Bk.Term, T, Bk.Term.Sig{Bk.Quan.Q1{}, A, B}, eT) : TD.ConvD<ds, _, Bk.Term.Sig{Bk.Quan.Q1{}, Bk.Term.Enu{ks}, B}>; TD.ConvD.of(ds, Bk.Term.Sig{Bk.Quan.Q1{}, A, B}, Bk.Term.Sig{Bk.Quan.Q1{}, Bk.Term.Enu{ks}, B}, MC.conv_sig(ds, Bk.Quan.Q1{}, A, B, Bk.Term.Enu{ks}, B, TD.ConvD.th(ds, A, Bk.Term.Enu{ks}, cA), P.conv_refl(ds, B))))), eb}, TD.ConvD.refl(ds, T)))

def turn.of(E: Bk.Term, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: Sub(bk, ds), +D: Bk.Term, +T: Bk.Term, +T1: Bk.Term, +c: TD.ConvD<ds, T1, T>, +r: List<&2, Word(8n)>, +pr: TD.TypedD<ds, Nil{}, Pg.Program.bytes(r), D>, +A: Bk.Term, +B: Bk.Term, eT: {T == Bk.Term.Sig{Bk.Quan.Q1{}, A, B} : Bk.Term}, cA: TD.ConvD<ds, A, E>, h: {Sw.Turn.of(E, bk, D, T) == True{} : Bool}) -> Nexts(ds, T1, r, T):
  match E:
    case Bk.Term.Var{+z0}:
      K.ff(Nexts(ds, T1, r, T), h)
    case Bk.Term.Ref{+z0}:
      K.ff(Nexts(ds, T1, r, T), h)
    case Bk.Term.Ann{+z0, +z1}:
      K.ff(Nexts(ds, T1, r, T), h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.ff(Nexts(ds, T1, r, T), h)
    case Bk.Term.Typ{+z0}:
      K.ff(Nexts(ds, T1, r, T), h)
    case Bk.Term.Min{+z0, +z1}:
      K.ff(Nexts(ds, T1, r, T), h)
    case Bk.Term.All{+z0, +z1, +z2}:
      K.ff(Nexts(ds, T1, r, T), h)
    case Bk.Term.Lam{+z0, +z1}:
      K.ff(Nexts(ds, T1, r, T), h)
    case Bk.Term.App{+z0, +z1, +z2}:
      K.ff(Nexts(ds, T1, r, T), h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      K.ff(Nexts(ds, T1, r, T), h)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      K.ff(Nexts(ds, T1, r, T), h)
    case Bk.Term.Prj{+z0}:
      K.ff(Nexts(ds, T1, r, T), h)
    case Bk.Term.Enu{+z0}:
      turn.if(Th.Names.has(z0, Ss.Session.name.do()), ds, live, bk, sub, D, T, T1, c, r, pr, z0, A, B, eT, cA, {==}, h)
    case Bk.Term.Lab{+z0}:
      K.ff(Nexts(ds, T1, r, T), h)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      K.ff(Nexts(ds, T1, r, T), h)
    case Bk.Term.Efq{}:
      K.ff(Nexts(ds, T1, r, T), h)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      K.ff(Nexts(ds, T1, r, T), h)
    case Bk.Term.Rfl{}:
      K.ff(Nexts(ds, T1, r, T), h)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.ff(Nexts(ds, T1, r, T), h)

def turn(T: Bk.Term, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: Sub(bk, ds), +D: Bk.Term, +T1: Bk.Term, +c: TD.ConvD<ds, T1, T>, +r: List<&2, Word(8n)>, +pr: TD.TypedD<ds, Nil{}, Pg.Program.bytes(r), D>, h: {Sw.Turn.is_type(bk, D, T) == True{} : Bool}) -> Nexts(ds, T1, r, T):
  match T:
    case Bk.Term.Var{+z0}:
      K.ff(Nexts(ds, T1, r, Bk.Term.Var{z0}), h)
    case Bk.Term.Ref{+z0}:
      K.ff(Nexts(ds, T1, r, Bk.Term.Ref{z0}), h)
    case Bk.Term.Ann{+z0, +z1}:
      K.ff(Nexts(ds, T1, r, Bk.Term.Ann{z0, z1}), h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.ff(Nexts(ds, T1, r, Bk.Term.Let{z0, z1, z2}), h)
    case Bk.Term.Typ{+z0}:
      K.ff(Nexts(ds, T1, r, Bk.Term.Typ{z0}), h)
    case Bk.Term.Min{+z0, +z1}:
      K.ff(Nexts(ds, T1, r, Bk.Term.Min{z0, z1}), h)
    case Bk.Term.All{+z0, +z1, +z2}:
      K.ff(Nexts(ds, T1, r, Bk.Term.All{z0, z1, z2}), h)
    case Bk.Term.Lam{+z0, +z1}:
      K.ff(Nexts(ds, T1, r, Bk.Term.Lam{z0, z1}), h)
    case Bk.Term.App{+z0, +z1, +z2}:
      K.ff(Nexts(ds, T1, r, Bk.Term.App{z0, z1, z2}), h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      match z0:
        case Bk.Quan.Q0{}:
          K.ff(Nexts(ds, T1, r, Bk.Term.Sig{Bk.Quan.Q0{}, z1, z2}), h)
        case Bk.Quan.Q1{}:
          turn.of(Sw.Type.form(bk, z1), ds, live, bk, sub, D, Bk.Term.Sig{Bk.Quan.Q1{}, z1, z2}, T1, c, r, pr, z1, z2, {==}, form(ds, live, bk, sub, z1), h)
        case Bk.Quan.Q2{}:
          K.ff(Nexts(ds, T1, r, Bk.Term.Sig{Bk.Quan.Q2{}, z1, z2}), h)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      K.ff(Nexts(ds, T1, r, Bk.Term.Tup{z0, z1, z2}), h)
    case Bk.Term.Prj{+z0}:
      K.ff(Nexts(ds, T1, r, Bk.Term.Prj{z0}), h)
    case Bk.Term.Enu{+z0}:
      K.ff(Nexts(ds, T1, r, Bk.Term.Enu{z0}), h)
    case Bk.Term.Lab{+z0}:
      K.ff(Nexts(ds, T1, r, Bk.Term.Lab{z0}), h)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      K.ff(Nexts(ds, T1, r, Bk.Term.Mat{z0, z1, z2}), h)
    case Bk.Term.Efq{}:
      K.ff(Nexts(ds, T1, r, Bk.Term.Efq{}), h)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      K.ff(Nexts(ds, T1, r, Bk.Term.Eql{z0, z1, z2}), h)
    case Bk.Term.Rfl{}:
      K.ff(Nexts(ds, T1, r, Bk.Term.Rfl{}), h)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.ff(Nexts(ds, T1, r, Bk.Term.Rwt{z0, z1, z2}), h)

def turns.con(-ds: List<&2, Bk.Def>, -r: List<&2, Word(8n)>, -rest: List<&2, List<&2, Word(8n)>>, -T1: Bk.Term, -T: Bk.Term, x: Nexts(ds, T1, r, T), f: @+U: Bk.Term -> @+cU: TD.ConvD<ds, U, T> -> Sw.Turns.Typed(ds, rest, U)) -> Sw.Turns.Typed(ds, Con{r, rest}, T1):
  match x:
    case (+U, y):
      match y:
        case (t, +cU):
          (U, (t, f(U, cU)))

# the turns on each list of answers
def turns(as: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: Sub(bk, ds), +D: Bk.Term, +T: Bk.Term, +T1: Bk.Term, +c: TD.ConvD<ds, T1, T>, +hD: {Sw.Bytes.is_type(bk, D) == True{} : Bool}, +hT: {Sw.Turn.is_type(bk, D, T) == True{} : Bool}) -> Sw.Turns.Typed(ds, as, T1):
  match as:
    case Nil{}:
      Unit{}
    case Con{+r, +rest}:
      turns.con(ds, r, rest, T1, T, turn(T, ds, live, bk, sub, D, T1, c, r, bytes_typed(r, ds, live, bk, sub, D, hD), hT), (U => cU => turns(rest, ds, live, bk, sub, D, T, U, cU, hD, hT)))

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
      no_def({A.Book.has(Nil{}, k) == True{} : Bool}, d, h)
    case Con{Bk.Def{+n, +T, +v, +o}, +tail}:
      got_has.if(Sd.Name.is_eq(n, k), Bk.Def{n, T, v, o}, Ev.Book.get(tail, k), d, Lv.Book.index(tail, k), h, (g => got_has(tail, k, d, g)))

# the start term is live where main is
def start_live(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, h: {A.Book.has(ds, Pg.Program.name.main()) == True{} : Bool}) -> {Cl.Term.is_live(ds, Pg.Program.start(i)) == True{} : Bool}:
  RL.good.live(ds, Pg.Program.start(i), RL.good.app(Bk.Quan.Q1{}, Bk.Term.Ref{Pg.Program.name.main()}, Pg.Program.bytes(i), ds, h, SE.bytes_closed(i), SE.bytes_alive(i, ds)))

def Fits(-ds: List<&2, Bk.Def>) -> Type:
  Sigma<Bk.Quan, q => Sigma<Bk.Term, T => Sw.Fit<ds, q, T>>>

def fits.all(+ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: Sub(bk, ds), +n: List<&2, Word(8n)>, +M: Bk.Term, +v: Bk.Term, +o: Bool, +e: {Ev.Book.get(ds, Pg.Program.name.main()) == Some{Bk.Def{n, M, v, o}} : Maybe<Bk.Def>}, +kM: {Th.Term.is_closed(M, 0n) == True{} : Bool}, +q: Bk.Quan, +D: Bk.Term, +T: Bk.Term, +cM: TD.ConvD<ds, M, Bk.Term.All{q, D, T}>, +h: {Bool.and(Bool.and(Bool.and(Ev.Quan.live(q), Th.Term.is_closed(T, 0n)), Sw.Bytes.is_type(bk, Sw.Type.form(bk, D))), Sw.Turn.is_type(bk, Sw.Type.form(bk, D), Sw.Type.form(bk, T))) == True{} : Bool}) -> Fits(ds):
  +h1 = {K.and.l(Bool.and(Bool.and(Ev.Quan.live(q), Th.Term.is_closed(T, 0n)), Sw.Bytes.is_type(bk, Sw.Type.form(bk, D))), Sw.Turn.is_type(bk, Sw.Type.form(bk, D), Sw.Type.form(bk, T)), h) : {Bool.and(Bool.and(Ev.Quan.live(q), Th.Term.is_closed(T, 0n)), Sw.Bytes.is_type(bk, Sw.Type.form(bk, D))) == True{} : Bool}}
  +h2 = {K.and.l(Bool.and(Ev.Quan.live(q), Th.Term.is_closed(T, 0n)), Sw.Bytes.is_type(bk, Sw.Type.form(bk, D)), h1) : {Bool.and(Ev.Quan.live(q), Th.Term.is_closed(T, 0n)) == True{} : Bool}}
  +hD = {K.and.r(Bool.and(Ev.Quan.live(q), Th.Term.is_closed(T, 0n)), Sw.Bytes.is_type(bk, Sw.Type.form(bk, D)), h1) : {Sw.Bytes.is_type(bk, Sw.Type.form(bk, D)) == True{} : Bool}}
  +hT = {K.and.r(Bool.and(Bool.and(Ev.Quan.live(q), Th.Term.is_closed(T, 0n)), Sw.Bytes.is_type(bk, Sw.Type.form(bk, D))), Sw.Turn.is_type(bk, Sw.Type.form(bk, D), Sw.Type.form(bk, T)), h) : {Sw.Turn.is_type(bk, Sw.Type.form(bk, D), Sw.Type.form(bk, T)) == True{} : Bool}}
  +kT = {K.and.r(Ev.Quan.live(q), Th.Term.is_closed(T, 0n), h2) : {Th.Term.is_closed(T, 0n) == True{} : Bool}}
  (q, (T, Sw.Fit{K.and.l(Ev.Quan.live(q), Th.Term.is_closed(T, 0n), h2),
    (+i => TD.TypedD.app{q, Bk.Term.Ref{Pg.Program.name.main()}, Pg.Program.bytes(i), D, T, RW.at_conv(ds, Bk.Term.Ref{Pg.Program.name.main()}, M, Bk.Term.All{q, D, T}, TD.TypedD.ref{Pg.Program.name.main(), n, M, v, o, e, kM, {==}, {==}}, cM), back_to(ds, live, bk, sub, Pg.Program.bytes(i), D, bytes_typed(i, ds, live, bk, sub, Sw.Type.form(bk, D), hD)), {==}, MS.closed_any(T, Con{Pg.Program.bytes(i), Nil{}}, 0n, kT)}),
    (+as => turns(as, ds, live, bk, sub, Sw.Type.form(bk, D), Sw.Type.form(bk, T), T, form(ds, live, bk, sub, T), hD, hT)),
    (+i => start_live(ds, i, got_has(ds, Pg.Program.name.main(), Bk.Def{n, M, v, o}, e)))}))

def fits.type(M1: Bk.Term, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: Sub(bk, ds), +n: List<&2, Word(8n)>, +M: Bk.Term, +v: Bk.Term, +o: Bool, +e: {Ev.Book.get(ds, Pg.Program.name.main()) == Some{Bk.Def{n, M, v, o}} : Maybe<Bk.Def>}, +kM: {Th.Term.is_closed(M, 0n) == True{} : Bool}, +cM: TD.ConvD<ds, M, M1>, +h: {Sw.Main.fits.type(bk, M1) == True{} : Bool}) -> Fits(ds):
  match M1:
    case Bk.Term.Var{+z0}:
      K.ff(Fits(ds), h)
    case Bk.Term.Ref{+z0}:
      K.ff(Fits(ds), h)
    case Bk.Term.Ann{+z0, +z1}:
      K.ff(Fits(ds), h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.ff(Fits(ds), h)
    case Bk.Term.Typ{+z0}:
      K.ff(Fits(ds), h)
    case Bk.Term.Min{+z0, +z1}:
      K.ff(Fits(ds), h)
    case Bk.Term.All{+z0, +z1, +z2}:
      fits.all(ds, live, bk, sub, n, M, v, o, e, kM, z0, z1, z2, cM, h)
    case Bk.Term.Lam{+z0, +z1}:
      K.ff(Fits(ds), h)
    case Bk.Term.App{+z0, +z1, +z2}:
      K.ff(Fits(ds), h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      K.ff(Fits(ds), h)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      K.ff(Fits(ds), h)
    case Bk.Term.Prj{+z0}:
      K.ff(Fits(ds), h)
    case Bk.Term.Enu{+z0}:
      K.ff(Fits(ds), h)
    case Bk.Term.Lab{+z0}:
      K.ff(Fits(ds), h)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      K.ff(Fits(ds), h)
    case Bk.Term.Efq{}:
      K.ff(Fits(ds), h)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      K.ff(Fits(ds), h)
    case Bk.Term.Rfl{}:
      K.ff(Fits(ds), h)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.ff(Fits(ds), h)

def type_closed(-ds: List<&2, Bk.Def>, +M: Bk.Term, -v: Bk.Term, x: RT.Both<ds, M, v>) -> {Th.Term.is_closed(M, 0n) == True{} : Bool}:
  match x:
    case RT.Both{pT, _}:
      RW.shut(ds, Nil{}, M, Th.Term.T1(), pT, M, {==}, Nil{}, {==}, Th.Term.T1(), {==})

def fits.def(m: Maybe<Bk.Def>, +ds: List<&2, Bk.Def>, +typed: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +e: {Ev.Book.get(ds, Pg.Program.name.main()) == m : Maybe<Bk.Def>}, h: {Sw.Main.fits.def(ds, m) == True{} : Bool}) -> Fits(ds):
  match m:
    case None{}:
      K.ff(Fits(ds), h)
    case Some{Bk.Def{+n, +M, +v, +o}}:
      +bk = {Sw.Book.reach(256n, Sw.Term.refs(M, Nil{}), ds, Nil{}) : List<&2, Bk.Def>}
      +sub = {sub_reach(256n, Sw.Term.refs(M, Nil{}), ds, Nil{}, Unit{}) : Sub(bk, ds)}
      fits.type(Sw.Type.form(bk, M), ds, live, bk, sub, n, M, v, o, e, type_closed(ds, M, v, RT.looked(ds, ds, typed, Pg.Program.name.main(), Bk.Def{n, M, v, o}, e)), form(ds, live, bk, sub, M), h)

# Claim.fits
def fits() -> Sw.Claim.fits():
  +ds => +typed => +live => +h => fits.def(Ev.Book.get(ds, Pg.Program.name.main()), ds, typed, live, {==}, h)

# Claim.same
# ----------

# es has main where ds has
def there_has(-rs: List<&2, Sw.Rule>, +es: List<&2, Bk.Def>, -v: Bk.Term, x: SV.There<rs, es, Pg.Program.name.main(), v>) -> {A.Book.has(es, Pg.Program.name.main()) == True{} : Bool}:
  match x:
    case SV.There{+n, +T, +v2, +o, e, _}:
      got_has(es, Pg.Program.name.main(), Bk.Def{n, T, v2, o}, e)

def main_has(m: Maybe<Bk.Def>, +ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, +es: List<&2, Bk.Def>, defs: Sw.Defs.Swapped(rs, es, ds), e: {Ev.Book.get(ds, Pg.Program.name.main()) == m : Maybe<Bk.Def>}, h: {Sw.Main.fits.def(ds, m) == True{} : Bool}) -> {A.Book.has(es, Pg.Program.name.main()) == True{} : Bool}:
  match m:
    case None{}:
      K.ff({A.Book.has(es, Pg.Program.name.main()) == True{} : Bool}, h)
    case Some{Bk.Def{+n, +M, +v, +o}}:
      there_has(rs, es, v, SV.there(rs, es, ds, defs, Pg.Program.name.main(), n, M, v, o, e))

def same.of(+ds: List<&2, Bk.Def>, +rs: List<&2, Sw.Rule>, +es: List<&2, Bk.Def>, +book: Sw.Swapped<ds, rs, es>, +i: List<&2, Word(8n)>, +live2: {Cl.Term.is_live(es, Pg.Program.start(i)) == True{} : Bool}, x: Fits(ds)) -> Sigma<(@+o: List<&2, Word(8n)> -> Sw.Iff(Sw.Gives(ds, i, o), Sw.Gives(es, i, o))), _ => (@+as: List<&2, List<&2, Word(8n)>> -> @+tr: Ss.Session.Trace -> Sw.Iff(Sw.Traces(ds, i, as, tr), Sw.Traces(es, i, as, tr)))>:
  match x:
    case (+q, y):
      match y:
        case (+T, f):
          match f:
            case Sw.Fit{+lives, typed, turns1, live1}:
              +p = {typed(i) : TD.TypedD<ds, Nil{}, Sw.Main.at(q, i), T>}
              +l = {live1(i) : {Cl.Term.is_live(ds, Pg.Program.start(i)) == True{} : Bool}}
              ((+o => SG.same_program()(ds, rs, es, book, q, lives, i, T, p, l, live2, o)),
               (+as => +tr => SE.same_session()(ds, rs, es, book, q, lives, i, as, T, p, turns1(as), l, live2, tr)))

def same.book(+ds: List<&2, Bk.Def>, +rs: List<&2, Sw.Rule>, +es: List<&2, Bk.Def>, bk: Sw.Swapped<ds, rs, es>, +book: Sw.Swapped<ds, rs, es>, +i: List<&2, Word(8n)>, +h: {Sw.Main.fits(ds) == True{} : Bool}) -> Sigma<(@+o: List<&2, Word(8n)> -> Sw.Iff(Sw.Gives(ds, i, o), Sw.Gives(es, i, o))), _ => (@+as: List<&2, List<&2, Word(8n)>> -> @+tr: Ss.Session.Trace -> Sw.Iff(Sw.Traces(ds, i, as, tr), Sw.Traces(es, i, as, tr)))>:
  match bk:
    case Sw.Swapped{+typed, +live, _, _, defs, _, _}:
      same.of(ds, rs, es, book, i, start_live(es, i, main_has(Ev.Book.get(ds, Pg.Program.name.main()), ds, rs, es, defs, {==}, h)), fits()(ds, typed, live, h))

def same() -> Sw.Claim.same():
  +ds => +rs => +es => +book => +h => +i => same.book(ds, rs, es, book, book, i, h)
