import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Prims/proofs/kit.bend as Pk
import ../../../Compiler/shared/wasm/kit.bend as Kt
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/access.bend as Ac
import ../store.bend as S
import ../eval.bend as E
import ./meaning.bend as Mg
import ./known_terms.bend as K
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./subst_bits.bend as Bi
import ./subst_parts.bend as Pa
import ./spine.bend as Sp
import ./eval_runs.bend as Rn
import ./eval_num.bend as Nu
import ./eval_store.bend as Es
import ./eval_job.bend as J
import ./eval_at.bend as A
import ./eval_tree.bend as T

# A λ-match on its argument
# =========================

# Names
# -----

type Five<-N: Mg.Names> is Data:
  Five{
    e4: {Mg.Names.get(N, 4) == Nu.Un() : Mg.Name}, e5: {Mg.Names.get(N, 5) == Nu.Sn() : Mg.Name}, e6: {Mg.Names.get(N, 6) == Nu.Zn() : Mg.Name},
    h4: {Mg.Names.has(N, 4) == True{} : Bool}}

def five(-N: Mg.Names, no: St.NamesOk<N>) -> Five<N>:
  match no:
    case St.NamesOk{k0, more, eq, df, so}:
      %Equal.sym(Mg.Names, N, Con{k0, List.append(&2, Mg.Name, K.Kt.names(), more)}, eq) : Five<_>
      Five{{==}, {==}, {==}, {==}}

# n successors, with the names of the book
def suced(-c: St.Ctx, f: Five<St.Ctx.N(c)>, -n: U32, -X: Bk.Term) -> {Sl.Suced(c, n, X) == Nu.Sucs(U32.to_nat(n), X) : Bk.Term}:
  match f:
    case Five{e4, e5, e6, h4}:
      %Equal.sym(Mg.Name, Mg.Names.get(St.Ctx.N(c), 5), Nu.Sn(), e5) : {Mg.Sucs(U32.to_nat(n), _, Mg.Names.get(St.Ctx.N(c), 4), X) == Nu.Sucs(U32.to_nat(n), X) : Bk.Term}
      %Equal.sym(Mg.Name, Mg.Names.get(St.Ctx.N(c), 4), Nu.Un(), e4) : {Mg.Sucs(U32.to_nat(n), Nu.Sn(), _, X) == Nu.Sucs(U32.to_nat(n), X) : Bk.Term}
      {==}

def is_unit(-c: St.Ctx, -w: Mg.Rows, f: Five<St.Ctx.N(c)>) -> St.Is(c, w, S.Lab.unit(), Bk.Term.Lab{Nu.Un()}):
  match f:
    case Five{e4, e5, e6, h4}:
      %e4 : St.Is(c, w, S.Lab.unit(), Bk.Term.Lab{_})
      Sl.is_lab(c, w, 4, h4, {==})

# Units
# -----

def Units(n: Nat, +q: U32, YS: List<&2, Sp.Call>) -> List<&2, Sp.Call>:
  match n:
    case 0n:
      YS
    case 1n+p:
      J.Con1(q, Bk.Term.Lab{Nu.Un()}, Units(p, q, YS))

def units(n: Nat, -c: St.Ctx, -w: Mg.Rows, +f: Five<St.Ctx.N(c)>, +q: U32, +ys: E.Args, +YS: List<&2, Sp.Call>, +hq: {S.Mask.keep(q) == q : U32}, p: Sp.Args.Is(c, w, ys, YS)) -> Sp.Args.Is(c, w, E.Args.units(n, q, ys), Units(n, q, YS)):
  match n:
    case 0n:
      p
    case 1n++k:
      Sp.Args.arg{q, S.Lab.unit(), E.Args.units(k, q, ys), Bk.Term.Lab{Nu.Un()}, Units(k, q, YS), {==}, is_unit(c, w, f), {==}, hq, units(k, c, w, f, q, ys, YS, hq, p), {==}}

def units_out(n: Nat, +q: U32, +YS: List<&2, Sp.Call>, +F: Bk.Term) -> {Sp.Calls(Units(n, q, YS), Bk.Term.App{Mg.Quan.of(q), F, Bk.Term.Lab{Nu.Un()}}) == Sp.Calls(Units(1n+n, q, YS), F) : Bk.Term}:
  {==}

# One round
# ---------

# the λ-match on a pair, and in it one on .Succ, takes a successor
def round(-ds: Rn.Ds, +q: Bk.Quan, +G: Bk.Term, +M: Bk.Term, +Z: Bk.Term) -> Rn.Run(ds, Bk.Term.App{q, Bk.Term.Prj{Bk.Term.Mat{Nu.Sn(), Bk.Term.Prj{G}, M}}, Nu.Suc(Z)}, Bk.Term.App{q, Bk.Term.App{q, G, Z}, Bk.Term.Lab{Nu.Un()}}):
  +X = {Bk.Term.Mat{Nu.Sn(), Bk.Term.Prj{G}, M} : Bk.Term}
  +Y = {Bk.Term.Tup{Bk.Quan.Q1{}, Z, Bk.Term.Lab{Nu.Un()}} : Bk.Term}
  Rn.trans(ds, Bk.Term.App{q, Bk.Term.Prj{X}, Nu.Suc(Z)}, Bk.Term.App{q, Bk.Term.App{q, X, Bk.Term.Lab{Nu.Sn()}}, Y}, Bk.Term.App{q, Bk.Term.App{q, G, Z}, Bk.Term.Lab{Nu.Un()}},
    Rn.split(ds, q, Bk.Quan.Q1{}, X, Bk.Term.Lab{Nu.Sn()}, Y),
    Rn.trans(ds, Bk.Term.App{q, Bk.Term.App{q, X, Bk.Term.Lab{Nu.Sn()}}, Y}, Bk.Term.App{q, Bk.Term.Prj{G}, Y}, Bk.Term.App{q, Bk.Term.App{q, G, Z}, Bk.Term.Lab{Nu.Un()}},
      Rn.app_f(ds, q, Bk.Term.App{q, X, Bk.Term.Lab{Nu.Sn()}}, Bk.Term.Prj{G}, Y, Rn.hit(ds, q, Nu.Sn(), Bk.Term.Prj{G}, M)),
      Rn.split(ds, q, Bk.Quan.Q1{}, G, Z, Bk.Term.Lab{Nu.Un()})))

# Rounds
# ------
#
# After n rounds, with g successors of R still there, the tree is at u0: what is before them comes first, and
# then n units.

type Way<-c: St.Ctx, -w: Mg.Rows, -way: Nat, -u0: U32, -u: U32, -U0: Bk.Term, -g: Nat> is Data:
  Way.zero{g2: Nat, e: {way == 0n : Nat}, eu: {u == u0 : U32}, ek: {Mg.Knd(u0) == 10n : Nat}, eg: {g == 1n+g2 : Nat}}
  Way.one{g2: Nat, A: Bk.Term, e: {way == 1n : Nat}, eU: {U0 == Bk.Term.Prj{A} : Bk.Term}, pu: St.Is(c, w, u, A), ek: {Mg.Knd(u) == 11n : Nat}, eg: {g == 1n+g2 : Nat}}
  Way.two{
    g2: Nat, A: Bk.Term, M: Bk.Term, e: {way == 2n : Nat}, eU: {U0 == Bk.Term.Prj{Bk.Term.Mat{Nu.Sn(), A, M}} : Bk.Term}, pu: St.Is(c, w, u, A), ek: {Mg.Knd(u) == 10n : Nat}, eg: {g == 1n+g2 : Nat}}
  Way.over{e: {way == 3n : Nat}}

type Rounds<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -q: U32, -R: Bk.Term, -Z: Bk.Term, -ES: List<&2, Bk.Term>, -YS: List<&2, Sp.Call>, -mx: Nat, -r: E.Run> is Data:
  Rounds{
    way: Nat, u0: U32, u: U32, n: Nat, g: Nat, U0: Bk.Term, e: {r == E.Run{way, St.st(m), u0, u, U.U(n)} : E.Run},
    pu: St.Is(c, w, u0, U0), cv: Su.Covers(U0, ES), em: {Nat.add(n, g) == mx : Nat},
    run: J.Runs(c, Z, Sp.Calls(J.Con1(q, Nu.Sucs(g, R), Units(n, q, YS)), Ev.Term.subst(U0, ES, 0n))),
    wy: Way<c, w, way, u0, u, U0, g>}

def way_one(-c: St.Ctx, -w: Mg.Rows, b: Bool, -u0: U32, +a: U32, -U0: Bk.Term, -g: Nat, +g2: Nat, +A: Bk.Term, eU: {U0 == Bk.Term.Prj{A} : Bk.Term}, pu: St.Is(c, w, a, A), eg: {g == 1n+g2 : Nat}, eb: {S.Ref.is(a, S.K.MAT()) == b : Bool}) -> Way<c, w, Bool.pick(Nat, b, 1n, 3n), u0, a, U0, g>:
  match b:
    case True{}:
      Way.one{g2, A, {==}, eU, pu, T.kind_of(a, S.K.MAT(), eb), eg}
    case False{}:
      Way.over{{==}}

def way_two(
  -c: St.Ctx, -w: Mg.Rows, b: Bool, +k: U32, -u0: U32, +a: U32, -U0: Bk.Term, -g: Nat, +g2: Nat, +A: Bk.Term, +B: Bk.Term, f: Five<St.Ctx.N(c)>, eU: {U0 == Bk.Term.Prj{Bk.Term.Mat{Mg.Names.get(St.Ctx.N(c), k), A, B}} : Bk.Term}, pu: St.Is(c, w, a, A), eg: {g == 1n+g2 : Nat},
  +eb: {Bool.and(U32.is_eq(k, 5), S.Ref.is(a, S.K.PRJ())) == b : Bool}
) -> Way<c, w, Bool.pick(Nat, b, 2n, 3n), u0, a, U0, g>:
  match b f:
    case True{} Five{e4, e5, e6, h4}:
      Way.two{g2, A, B, {==},
        (%Equal.trans(Mg.Name, Mg.Names.get(St.Ctx.N(c), k), Mg.Names.get(St.Ctx.N(c), 5), Nu.Sn(), Equal.cong(U32, Mg.Name, x => Mg.Names.get(St.Ctx.N(c), x), k, 5, Q.eq.of(k, 5, Kt.and.l(U32.is_eq(k, 5), S.Ref.is(a, S.K.PRJ()), eb))), e5) : {U0 == Bk.Term.Prj{Bk.Term.Mat{_, A, B}} : Bk.Term}; eU),
        pu, T.kind_of(a, S.K.PRJ(), Kt.and.r(U32.is_eq(k, 5), S.Ref.is(a, S.K.PRJ()), eb)), eg}
    case False{} _:
      Way.over{{==}}

type More<-g: Nat> is Data:
  More{g2: Nat, e: {g == 1n+g2 : Nat}}

def add_zero(a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 0n), p, add_zero(p))

def more_left(g: Nat, +n: Nat, h: {Nat.is_lt(n, Nat.add(n, g)) == True{} : Bool}) -> More<g>:
  match g:
    case 0n:
      Es.lt_irrefl(n, More<0n>, (%add_zero(n) : {Nat.is_lt(n, _) == True{} : Bool}; h))
    case 1n+g2:
      More{g2, {==}}

def lt_u(+n: Nat, +mx: Nat, h: {U32.is_lt(U.U(n), U.U(mx)) == True{} : Bool}, hn: {N.fits(32n, n) == True{} : Bool}, hm: {N.fits(32n, mx) == True{} : Bool}) -> {Nat.is_lt(n, mx) == True{} : Bool}:
  %Kt.lt.cmp(n, mx) : {_ == True{} : Bool}
  %U.cmp(n, mx, hn, hm) : {Cmp.is_lt(_) == True{} : Bool}
  h

def way_zero_go(-c: St.Ctx, -w: Mg.Rows, -a: U32, -U0: Bk.Term, -g2: Nat, ek: {Mg.Knd(a) == 10n : Nat}, x: More<g2>) -> Way<c, w, 0n, a, a, U0, g2>:
  match x:
    case More{g3, e}:
      Way.zero{g3, {==}, {==}, ek, e}

def way_zero(
  -c: St.Ctx, -w: Mg.Rows, b: Bool, +a: U32, -U0: Bk.Term, +g2: Nat, +n: Nat, +mx: Nat, +max: U32, emax: {max == U.U(mx) : U32}, hm: {N.fits(32n, mx) == True{} : Bool}, hn: {N.fits(32n, 1n+n) == True{} : Bool},
  em: {Nat.add(1n+n, g2) == mx : Nat}, +eb: {Bool.and(U32.is_lt(U.U(1n+n), max), S.Ref.is(a, S.K.PRJ())) == b : Bool}
) -> Way<c, w, Bool.pick(Nat, b, 0n, 3n), a, a, U0, g2>:
  match b:
    case True{}:
      way_zero_go(c, w, a, U0, g2, T.kind_of(a, S.K.PRJ(), Kt.and.r(U32.is_lt(U.U(1n+n), max), S.Ref.is(a, S.K.PRJ()), eb)),
        more_left(g2, 1n+n, (%Equal.sym(Nat, Nat.add(1n+n, g2), mx, em) : {Nat.is_lt(1n+n, _) == True{} : Bool};
          lt_u(1n+n, mx, (%emax : {U32.is_lt(U.U(1n+n), _) == True{} : Bool}; Kt.and.l(U32.is_lt(U.U(1n+n), max), S.Ref.is(a, S.K.PRJ()), eb)), hn, hm))))
    case False{}:
      Way.over{{==}}

def step_zero(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +q: U32, +R: Bk.Term, +Z: Bk.Term, +ES: List<&2, Bk.Term>, +YS: List<&2, Sp.Call>, +mx: Nat, +max: U32, +u0: U32, +u: U32, +n: Nat, +g: Nat, +g2: Nat, +U0: Bk.Term, pu: St.Is(c, w, u0, U0), cv: Su.Covers(U0, ES), em: {Nat.add(n, g) == mx : Nat},
  run: J.Runs(c, Z, Sp.Calls(J.Con1(q, Nu.Sucs(g, R), Units(n, q, YS)), Ev.Term.subst(U0, ES, 0n))), +eg: {g == 1n+g2 : Nat},
  v: Mg.View1<St.Ctx.N(c), w, u0, 10n, U0>
) -> Rounds<c, w, m, q, R, Z, ES, YS, mx, E.Run.next(0n, S.Row.view(St.st(m), u0), u0, U.U(n), max)>:
  match v:
    case Mg.View1{+mm, +a, +b, +cc, +A, r, pa, eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), u0), S.View{St.st(m), mm, a, b, cc}, St.view_is(c, w, m, ok, u0, mm, a, b, cc, U0, r)) : Rounds<c, w, m, q, R, Z, ES, YS, mx, E.Run.next(0n, _, u0, U.U(n), max)>
      Rounds{Bool.pick(Nat, S.Ref.is(a, S.K.MAT()), 1n, 3n), u0, a, n, g, U0, {==}, pu, cv, em, run, way_one(c, w, S.Ref.is(a, S.K.MAT()), u0, a, U0, g, g2, A, eq, pa, eg, {==})}

def step_one(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +q: U32, +R: Bk.Term, +Z: Bk.Term, +ES: List<&2, Bk.Term>, +YS: List<&2, Sp.Call>, +mx: Nat, +max: U32, +u0: U32, +u: U32, +n: Nat, +g: Nat, +g2: Nat, +U0: Bk.Term, pu: St.Is(c, w, u0, U0), cv: Su.Covers(U0, ES), em: {Nat.add(n, g) == mx : Nat},
  run: J.Runs(c, Z, Sp.Calls(J.Con1(q, Nu.Sucs(g, R), Units(n, q, YS)), Ev.Term.subst(U0, ES, 0n))), +eg: {g == 1n+g2 : Nat},
  f: Five<St.Ctx.N(c)>, +A: Bk.Term, eU: {U0 == Bk.Term.Prj{A} : Bk.Term}, v: Mg.View2b<St.Ctx.N(c), w, u, 11n, A>
) -> Rounds<c, w, m, q, R, Z, ES, YS, mx, E.Run.next(1n, S.Row.view(St.st(m), u), u0, U.U(n), max)>:
  match v:
    case Mg.View2b{+mm, +k, +a, +cc, +G, +M, r, pa, pb, hk, eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), u), S.View{St.st(m), mm, k, a, cc}, St.view_is(c, w, m, ok, u, mm, k, a, cc, A, r)) : Rounds<c, w, m, q, R, Z, ES, YS, mx, E.Run.next(1n, _, u0, U.U(n), max)>
      Rounds{Bool.pick(Nat, Bool.and(U32.is_eq(k, 5), S.Ref.is(a, S.K.PRJ())), 2n, 3n), u0, a, n, g, U0, {==}, pu, cv, em, run,
        way_two(c, w, Bool.and(U32.is_eq(k, 5), S.Ref.is(a, S.K.PRJ())), k, u0, a, U0, g, g2, G, M, f, (%eq : {U0 == Bk.Term.Prj{_} : Bk.Term}; eU), pa, eg, {==})}

def cover_arm(+G: Bk.Term, +M: Bk.Term, -U0: Bk.Term, +ES: List<&2, Bk.Term>, e: {U0 == Bk.Term.Prj{Bk.Term.Mat{Nu.Sn(), Bk.Term.Prj{G}, M}} : Bk.Term}, cv: Su.Covers(U0, ES)) -> Su.Covers(G, ES):
  Rn.most_l(Mg.Term.loose(G), Mg.Term.loose(M), List.length(&2, Bk.Term, ES), (%e : Su.Covers(_, ES); cv))

def add_move(n: Nat, +g: Nat) -> {Nat.add(n, 1n+g) == Nat.add(1n+n, g) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 1n+g), Nat.add(1n+p, g), add_move(p, g))

def step_two(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +q: U32, +R: Bk.Term, +Z: Bk.Term, +ES: List<&2, Bk.Term>, +YS: List<&2, Sp.Call>, +mx: Nat, +max: U32, +u0: U32, +u: U32, +n: Nat, +g: Nat, +g2: Nat, +U0: Bk.Term, pu: St.Is(c, w, u0, U0), cv: Su.Covers(U0, ES), em: {Nat.add(n, g) == mx : Nat},
  run: J.Runs(c, Z, Sp.Calls(J.Con1(q, Nu.Sucs(g, R), Units(n, q, YS)), Ev.Term.subst(U0, ES, 0n))), +eg: {g == 1n+g2 : Nat},
  emax: {max == U.U(mx) : U32}, +hm: {N.fits(32n, mx) == True{} : Bool}, +A: Bk.Term, +M: Bk.Term, eU: {U0 == Bk.Term.Prj{Bk.Term.Mat{Nu.Sn(), A, M}} : Bk.Term}, v: Mg.View1<St.Ctx.N(c), w, u, 10n, A>
) -> Rounds<c, w, m, q, R, Z, ES, YS, mx, E.Run.next(2n, S.Row.view(St.st(m), u), u0, U.U(n), max)>:
  match v:
    case Mg.View1{+mm, +a, +b, +cc, +G, r, pa, eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), u), S.View{St.st(m), mm, a, b, cc}, St.view_is(c, w, m, ok, u, mm, a, b, cc, A, r)) : Rounds<c, w, m, q, R, Z, ES, YS, mx, E.Run.next(2n, _, u0, U.U(n), max)>
      +eU2: {U0 == Bk.Term.Prj{Bk.Term.Mat{Nu.Sn(), Bk.Term.Prj{G}, M}} : Bk.Term} = (%eq : {U0 == Bk.Term.Prj{Bk.Term.Mat{Nu.Sn(), _, M}} : Bk.Term}; eU)
      +em2: {Nat.add(1n+n, g2) == mx : Nat} = (%add_move(n, g2) : {_ == mx : Nat}; (%eg : {Nat.add(n, _) == mx : Nat}; em))
      +hn: {N.fits(32n, 1n+n) == True{} : Bool} = N.fits.add(32n, 1n+n, g2, (%Equal.sym(Nat, Nat.add(1n+n, g2), mx, em2) : {N.fits(32n, _) == True{} : Bool}; hm))
      +w2 = Bool.pick(Nat, Bool.and(U32.is_lt(U.U(1n+n), max), S.Ref.is(a, S.K.PRJ())), 0n, 3n)
      Rounds{w2, a, a, 1n+n, g2, G, {==}, pa, cover_arm(G, M, U0, ES, eU2, cv), em2,
        Rn.trans(St.Ctx.ds(c), Z, Sp.Calls(J.Con1(q, Nu.Sucs(g, R), Units(n, q, YS)), Ev.Term.subst(U0, ES, 0n)), Sp.Calls(J.Con1(q, Nu.Sucs(g2, R), Units(1n+n, q, YS)), Ev.Term.subst(G, ES, 0n)), run,
          (%Equal.sym(Nat, g, 1n+g2, eg) : J.Runs(c, Sp.Calls(J.Con1(q, Nu.Sucs(_, R), Units(n, q, YS)), Ev.Term.subst(U0, ES, 0n)), Sp.Calls(J.Con1(q, Nu.Sucs(g2, R), Units(1n+n, q, YS)), Ev.Term.subst(G, ES, 0n)));
           %Equal.sym(Bk.Term, U0, Bk.Term.Prj{Bk.Term.Mat{Nu.Sn(), Bk.Term.Prj{G}, M}}, eU2) : J.Runs(c, Sp.Calls(J.Con1(q, Nu.Sucs(1n+g2, R), Units(n, q, YS)), Ev.Term.subst(_, ES, 0n)), Sp.Calls(J.Con1(q, Nu.Sucs(g2, R), Units(1n+n, q, YS)), Ev.Term.subst(G, ES, 0n)));
           J.run_calls(St.Ctx.ds(c), Units(n, q, YS), Bk.Term.App{Mg.Quan.of(q), Bk.Term.Prj{Bk.Term.Mat{Nu.Sn(), Bk.Term.Prj{Ev.Term.subst(G, ES, 0n)}, Ev.Term.subst(M, ES, 0n)}}, Nu.Sucs(1n+g2, R)},
             Bk.Term.App{Mg.Quan.of(q), Bk.Term.App{Mg.Quan.of(q), Ev.Term.subst(G, ES, 0n), Nu.Sucs(g2, R)}, Bk.Term.Lab{Nu.Un()}}, round(St.Ctx.ds(c), Mg.Quan.of(q), Ev.Term.subst(G, ES, 0n), Ev.Term.subst(M, ES, 0n), Nu.Sucs(g2, R))))),
        way_zero(c, w, Bool.and(U32.is_lt(U.U(1n+n), max), S.Ref.is(a, S.K.PRJ())), a, G, g2, n, mx, max, emax, hm, hn, em2, {==})}

def run_go(
  k: Nat, -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +q: U32, +R: Bk.Term, +Z: Bk.Term, +ES: List<&2, Bk.Term>, +YS: List<&2, Sp.Call>, +mx: Nat, +max: U32, +emax: {max == U.U(mx) : U32}, +hm: {N.fits(32n, mx) == True{} : Bool}, +f: Five<St.Ctx.N(c)>, -r: E.Run, ro: Rounds<c, w, m, q, R, Z, ES, YS, mx, r>
) -> Rounds<c, w, m, q, R, Z, ES, YS, mx, E.Run.go(k, r, max)>:
  match k ro:
    case 0n ro:
      ro
    case 1n++p Rounds{+way, +u0, +u, +n, +g, +U0, e, +pu, +cv, +em, +run, Way.zero{+g2, ew, eu, ek, eg}}:
      %Equal.sym(E.Run, r, E.Run{way, St.st(m), u0, u, U.U(n)}, e) : Rounds<c, w, m, q, R, Z, ES, YS, mx, E.Run.go(1n+p, _, max)>
      %Equal.sym(Nat, way, 0n, ew) : Rounds<c, w, m, q, R, Z, ES, YS, mx, E.Run.go(1n+p, E.Run{_, St.st(m), u0, u, U.U(n)}, max)>
      %Equal.sym(U32, u, u0, eu) : Rounds<c, w, m, q, R, Z, ES, YS, mx, E.Run.go(1n+p, E.Run{0n, St.st(m), u0, _, U.U(n)}, max)>
      run_go(p, c, w, m, ok, q, R, Z, ES, YS, mx, max, emax, hm, f, E.Run.next(0n, S.Row.view(St.st(m), u0), u0, U.U(n), max),
        step_zero(c, w, m, ok, q, R, Z, ES, YS, mx, max, u0, u, n, g, g2, U0, pu, cv, em, run, eg, Mg.Is.view(St.Ctx.N(c), w, u0, U0, pu, 10n, ek)))
    case 1n++p Rounds{+way, +u0, +u, +n, +g, +U0, e, +pu, +cv, +em, +run, Way.one{+g2, +A, ew, eU, pa, ek, eg}}:
      %Equal.sym(E.Run, r, E.Run{way, St.st(m), u0, u, U.U(n)}, e) : Rounds<c, w, m, q, R, Z, ES, YS, mx, E.Run.go(1n+p, _, max)>
      %Equal.sym(Nat, way, 1n, ew) : Rounds<c, w, m, q, R, Z, ES, YS, mx, E.Run.go(1n+p, E.Run{_, St.st(m), u0, u, U.U(n)}, max)>
      run_go(p, c, w, m, ok, q, R, Z, ES, YS, mx, max, emax, hm, f, E.Run.next(1n, S.Row.view(St.st(m), u), u0, U.U(n), max),
        step_one(c, w, m, ok, q, R, Z, ES, YS, mx, max, u0, u, n, g, g2, U0, pu, cv, em, run, eg, f, A, eU, Mg.Is.view(St.Ctx.N(c), w, u, A, pa, 11n, ek)))
    case 1n++p Rounds{+way, +u0, +u, +n, +g, +U0, e, +pu, +cv, +em, +run, Way.two{+g2, +A, +M, ew, eU, pa, ek, eg}}:
      %Equal.sym(E.Run, r, E.Run{way, St.st(m), u0, u, U.U(n)}, e) : Rounds<c, w, m, q, R, Z, ES, YS, mx, E.Run.go(1n+p, _, max)>
      %Equal.sym(Nat, way, 2n, ew) : Rounds<c, w, m, q, R, Z, ES, YS, mx, E.Run.go(1n+p, E.Run{_, St.st(m), u0, u, U.U(n)}, max)>
      run_go(p, c, w, m, ok, q, R, Z, ES, YS, mx, max, emax, hm, f, E.Run.next(2n, S.Row.view(St.st(m), u), u0, U.U(n), max),
        step_two(c, w, m, ok, q, R, Z, ES, YS, mx, max, u0, u, n, g, g2, U0, pu, cv, em, run, eg, emax, hm, A, M, eU, Mg.Is.view(St.Ctx.N(c), w, u, A, pa, 10n, ek)))
    case 1n++p Rounds{+way, +u0, +u, +n, +g, +U0, e, +pu, +cv, +em, +run, Way.over{ew}}:
      %Equal.sym(E.Run, r, E.Run{way, St.st(m), u0, u, U.U(n)}, e) : Rounds<c, w, m, q, R, Z, ES, YS, mx, E.Run.go(1n+p, _, max)>
      %Equal.sym(Nat, way, 3n, ew) : Rounds<c, w, m, q, R, Z, ES, YS, mx, E.Run.go(1n+p, E.Run{_, St.st(m), u0, u, U.U(n)}, max)>
      Rounds{3n, u0, u, n, g, U0, {==}, pu, cv, em, run, Way.over{{==}}}
# A pair on arguments
# -------------------

# the parts of X, none of which needs an index
type Halves<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.Parts, -X: Bk.Term> is Data:
  Halves{
    -w2: Mg.Rows, m2: St.M, q2: U32, a: U32, b: U32, A: Bk.Term, B: Bk.Term, e: {r == S.Parts{St.st(m2), q2, a, b} : S.Parts}, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>,
    hq: {S.Quan.of(q2) == q2 : U32}, pa: St.Is(c, w2, a, A), pb: St.Is(c, w2, b, B), ta: Sl.Tight(A), tb: Sl.Tight(B), h: St.May<m2, {X == Bk.Term.Tup{Mg.Quan.of(q2), A, B} : Bk.Term}>}

def halves_tup(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +x: U32, -X: Bk.Term, tx: Sl.Tight(X), eb: {S.Ref.is(x, S.K.TUP()) == True{} : Bool}, v: Mg.View2<St.Ctx.N(c), w, x, 13n, X>) -> Halves<c, w, m, S.Parts.of(St.st(m), x), X>:
  match v:
    case Mg.View2{+mm, +a, +b, +cc, +A, +B, r, pa, pb, o1, +eq}:
      %Equal.sym(Bool, S.Ref.is(x, S.K.TUP()), True{}, eb) : Halves<c, w, m, S.Parts.go(Bool.pick(Nat, _, 0n, Bool.pick(Nat, S.Ref.is(x, S.K.SUC()), 1n, 2n)), St.st(m), x), X>
      %Equal.sym(S.View, S.Row.view(St.st(m), x), S.View{St.st(m), mm, a, b, cc}, St.view_is(c, w, m, ok, x, mm, a, b, cc, X, r)) : Halves<c, w, m, S.Parts.tup(_), X>
      +tt: Sl.Tight(Bk.Term.Tup{Mg.Quan.of(mm), A, B}) = (%eq : Sl.Tight(_); tx)
      Halves{w, m, S.Quan.of(mm), a, b, A, B, {==}, ok, Sl.later_refl(w, m), Bi.quan_quan(mm), pa, pb, A.tight_l(Mg.Term.loose(A), Mg.Term.loose(B), tt), A.tight_r(Mg.Term.loose(A), Mg.Term.loose(B), tt),
        St.May.yes{(%Equal.sym(Bk.Quan, Mg.Quan.of(S.Quan.of(mm)), Mg.Quan.of(mm), T.quan_row(mm)) : {X == Bk.Term.Tup{_, A, B} : Bk.Term}; eq)}}

def parts_q(r: S.Parts) -> U32:
  match r:
    case S.Parts{_, q, _, _}:
      q

def suc_q_b(r: S.St & U32) -> {parts_q(S.Parts.suc.b(r)) == 1 : U32}:
  (s, b) = r
  {==}

def suc_q_a(r: S.St & U32) -> {parts_q(S.Parts.suc.a(r)) == 1 : U32}:
  (s, x) = r
  suc_q_b(S.Mk.two(s, 13, 1, x, S.Lab.unit(), 0))

def suc_q(v: S.View) -> {parts_q(S.Parts.suc(v)) == 1 : U32}:
  match v:
    case S.View{s, m, n, x, c}:
      suc_q_a(S.Mk.suc(s, U32.sub(n, 1), x))

def suc_parts(-s: S.St, +x: U32, ek: {Mg.Knd(x) == 14n : Nat}) -> {S.Parts.of(s, x) == S.Parts.suc(S.Row.view(s, x)) : S.Parts}:
  +ek = ek
  %Equal.sym(Bool, S.Ref.is(x, S.K.TUP()), False{}, Bi.is_kind(x, 14n, S.K.TUP(), ek)) : {S.Parts.go(Bool.pick(Nat, _, 0n, Bool.pick(Nat, S.Ref.is(x, S.K.SUC()), 1n, 2n)), s, x) == S.Parts.suc(S.Row.view(s, x)) : S.Parts}
  %Equal.sym(Bool, S.Ref.is(x, S.K.SUC()), True{}, Bi.is_kind(x, 14n, S.K.SUC(), ek)) : {S.Parts.go(Bool.pick(Nat, False{}, 0n, Bool.pick(Nat, _, 1n, 2n)), s, x) == S.Parts.suc(S.Row.view(s, x)) : S.Parts}
  {==}

def three(n: Nat, hf: {N.fits(32n, n) == True{} : Bool}, h: {U32.is_lt(U.U(n), 3) == True{} : Bool}) -> {S.Quan.of(U.U(n)) == U.U(n) : U32}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n++p:
      Kt.lt.zero({S.Quan.of(U.U(3n+p)) == U.U(3n+p) : U32}, p, lt_u(3n+p, 3n, h, hf, {==}))

def quan_three(+q: U32, h: {U32.is_lt(q, 3) == True{} : Bool}) -> {S.Quan.of(q) == q : U32}:
  %Bi.u_of(q) : {S.Quan.of(_) == _ : U32}
  three(U32.to_nat(q), Ac.fits.u32(q), (%Equal.sym(U32, U.U(U32.to_nat(q)), q, Bi.u_of(q)) : {U32.is_lt(_, 3) == True{} : Bool}; h))

def le_tight(-a: Nat, -b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}, e: {b == 0n : Nat}) -> {Nat.is_le(a, 0n) == True{} : Bool}:
  %e : {Nat.is_le(a, _) == True{} : Bool}
  h

def halves_suc_go(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -X: Bk.Term, +tx: Sl.Tight(X), -r: S.Parts, eq: {parts_q(r) == 1 : U32}, p: Sl.Parted<c, w, m, r, X>) -> Halves<c, w, m, r, X>:
  match p:
    case Sl.Parted.no{q, a, b, e, h}:
      Kt.ft(Halves<c, w, m, r, X>, (%Equal.trans(U32, q, parts_q(r), 1, Equal.sym(U32, parts_q(r), q, Equal.cong(S.Parts, U32, x => parts_q(x), r, S.Parts{St.st(m), q, a, b}, e)), eq) : {U32.is_lt(_, 3) == False{} : Bool}; h))
    case Sl.Parted.yes{w2, m2, +q, a, b, +A, +B, e, ok, la, hq, pa, pb, ta, tb, h}:
      Halves{w2, m2, q, a, b, A, B, e, ok, la, quan_three(q, hq), pa, pb,
        Kt.le.zero(Mg.Term.loose(A), le_tight(Mg.Term.loose(A), Mg.Term.loose(X), ta, tx)), Kt.le.zero(Mg.Term.loose(B), le_tight(Mg.Term.loose(B), Mg.Term.loose(X), tb, tx)), h}

def halves_suc(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, hc: Su.Checks(c), +x: U32, +X: Bk.Term, px: St.Is(c, w, x, X), tx: Sl.Tight(X), ek: {Mg.Knd(x) == 14n : Nat}) -> Halves<c, w, m, S.Parts.of(St.st(m), x), X>:
  halves_suc_go(c, w, m, X, tx, S.Parts.of(St.st(m), x), (%Equal.sym(S.Parts, S.Parts.of(St.st(m), x), S.Parts.suc(S.Row.view(St.st(m), x)), suc_parts(St.st(m), x, ek)) : {parts_q(_) == 1 : U32}; suc_q(S.Row.view(St.st(m), x))),
    Sl.parts(c, w, m, ok, x, X, px, J.older(c, x, hc)))

# the quantity of the first field

def one_of(+x: U32, e: {U32.to_nat(x) == 1n : Nat}) -> {x == 1 : U32}:
  %Bi.u_of(x) : {_ == 1 : U32}
  Equal.cong(Nat, U32, n => U.U(n), U32.to_nat(x), 1n, e)

def fld_up(n: Nat, +r: U32, -q: Bk.Quan, +e: {U32.to_nat(S.Quan.of(r)) == n : Nat}, +hr: {S.Quan.of(r) == r : U32}, eb: {U32.is_eq(r, 1) == False{} : Bool}) -> {Mg.Quan.up(n) == Ev.Quan.fld(Mg.Quan.up(n), q) : Bk.Quan}:
  match n:
    case 0n:
      {==}
    case 1n:
      Kt.ft({Bk.Quan.Q1{} == q : Bk.Quan}, (%Equal.trans(U32, r, S.Quan.of(r), 1, Equal.sym(U32, S.Quan.of(r), r, hr), one_of(S.Quan.of(r), e)) : {U32.is_eq(_, 1) == False{} : Bool}; eb))
    case 2n+_:
      {==}

def fld_quan(b: Bool, +r: U32, +q: U32, eb: {U32.is_eq(r, 1) == b : Bool}, hr: {S.Quan.of(r) == r : U32}) -> {Mg.Quan.of(Bool.pick(U32, b, q, r)) == Ev.Quan.fld(Mg.Quan.of(r), Mg.Quan.of(q)) : Bk.Quan}:
  match b:
    case True{}:
      %Equal.sym(U32, r, 1, Q.eq.of(r, 1, eb)) : {Mg.Quan.of(q) == Ev.Quan.fld(Mg.Quan.of(_), Mg.Quan.of(q)) : Bk.Quan}
      {==}
    case False{}:
      fld_up(U32.to_nat(S.Quan.of(r)), r, Mg.Quan.of(q), {==}, hr, eb)

def fld_keep(b: Bool, +r: U32, +q: U32, hr: {S.Quan.of(r) == r : U32}, hq: {S.Mask.keep(q) == q : U32}) -> {S.Mask.keep(Bool.pick(U32, b, q, r)) == Bool.pick(U32, b, q, r) : U32}:
  match b:
    case True{}:
      hq
    case False{}:
      %hr : {S.Mask.keep(_) == _ : U32}
      Bi.keep_quan(r)

def pair_run(-c: St.Ctx, +r: U32, +q: U32, +A: Bk.Term, +B: Bk.Term, +G: Bk.Term, +YS: List<&2, Sp.Call>, hr: {S.Quan.of(r) == r : U32}) -> J.Runs(c, Sp.Calls(J.Con1(q, Bk.Term.Tup{Mg.Quan.of(r), A, B}, YS), Bk.Term.Prj{G}), Sp.Calls(J.Con1(S.Quan.fld(r, q), A, J.Con1(q, B, YS)), G)):
  %Equal.sym(Bk.Quan, Mg.Quan.of(S.Quan.fld(r, q)), Ev.Quan.fld(Mg.Quan.of(r), Mg.Quan.of(q)), fld_quan(U32.is_eq(r, 1), r, q, {==}, hr)) : J.Runs(c, Sp.Calls(J.Con1(q, Bk.Term.Tup{Mg.Quan.of(r), A, B}, YS), Bk.Term.Prj{G}), Sp.Calls(YS, Bk.Term.App{Mg.Quan.of(q), Bk.Term.App{_, G, A}, B}))
  J.run_calls(St.Ctx.ds(c), YS, Bk.Term.App{Mg.Quan.of(q), Bk.Term.Prj{G}, Bk.Term.Tup{Mg.Quan.of(r), A, B}}, Bk.Term.App{Mg.Quan.of(q), Bk.Term.App{Ev.Quan.fld(Mg.Quan.of(r), Mg.Quan.of(q)), G, A}, B},
    Rn.split(St.Ctx.ds(c), Mg.Quan.of(q), Mg.Quan.of(r), G, A, B))

# the λ-match T on a pair goes on with its parts
def need_pair(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, +T0: Bk.Term, +t0: U32, +h: U32, +xs: E.Args, +t: U32, +l: List<&2, U32>, +ys: E.Args, +H: Bk.Term, +XS: List<&2, Sp.Call>, +Tt: Bk.Term, +ES: List<&2, Bk.Term>, +YS: List<&2, Sp.Call>, +q: U32,
  he: J.Here<c, w, m, T0, t0, h, xs, H, XS>, +X: Bk.Term, wa: J.Walk<c, w, m, H, XS, t, l, Tt, ES, J.Con1(q, X, YS)>, +hq: {S.Mask.keep(q) == q : U32}, ps: Sp.Args.Is(c, w, ys, YS),
  +a: U32, +G: Bk.Term, pa: St.Is(c, w, a, G), +eT: {Tt == Bk.Term.Prj{G} : Bk.Term}, -r: S.Parts, hv: Halves<c, w, m, r, X>
) -> J.Stepped<c, w, m, T0, E.Need.pair(r, t0, h, xs, a, l, q, ys)>:
  match wa hv:
    case J.Walk{pt, pl, cv, qw} Halves{w2, +m2, +q2, +x1, +x2, +A, +B, e, ok, +la, +hr, p1, p2, t1, t2, hx}:
      %Equal.sym(S.Parts, r, S.Parts{St.st(m2), q2, x1, x2}, e) : J.Stepped<c, w, m, T0, E.Need.pair(_, t0, h, xs, a, l, q, ys)>
      +G2 = Ev.Term.subst(G, ES, 0n)
      J.Stepped{w2, m2, ok, la, J.Jobs.tree{t0, h, xs, a, l, E.Args.arg{S.Quan.fld(q2, q), x1, E.Args.arg{q, x2, ys}}, H, XS, G, ES, J.Con1(S.Quan.fld(q2, q), A, J.Con1(q, B, YS)), {==},
        J.here_later(c, w, m, w2, m2, T0, t0, h, xs, H, XS, la, he),
        J.Walk{Sl.is_later(c, w, m, w2, m2, la, a, G, pa), Su.env_later(c, w, m, w2, m2, la, l, ES, pl), (%eT : Su.Covers(_, ES); cv),
          J.may_both(m2, J.Runs(c, Sp.Calls(XS, H), Sp.Calls(J.Con1(q, X, YS), Ev.Term.subst(Tt, ES, 0n))), {X == Bk.Term.Tup{Mg.Quan.of(q2), A, B} : Bk.Term}, J.Runs(c, Sp.Calls(XS, H), Sp.Calls(J.Con1(S.Quan.fld(q2, q), A, J.Con1(q, B, YS)), G2)),
            Sl.may_later(w, m, w2, m2, J.Runs(c, Sp.Calls(XS, H), Sp.Calls(J.Con1(q, X, YS), Ev.Term.subst(Tt, ES, 0n))), la, qw), hx,
            u => v => Rn.trans(St.Ctx.ds(c), Sp.Calls(XS, H), Sp.Calls(J.Con1(q, Bk.Term.Tup{Mg.Quan.of(q2), A, B}, YS), Bk.Term.Prj{G2}), Sp.Calls(J.Con1(S.Quan.fld(q2, q), A, J.Con1(q, B, YS)), G2),
              (%v : J.Runs(c, Sp.Calls(XS, H), Sp.Calls(J.Con1(q, _, YS), Bk.Term.Prj{G2})); (%eT : J.Runs(c, Sp.Calls(XS, H), Sp.Calls(J.Con1(q, X, YS), Ev.Term.subst(_, ES, 0n))); u)),
              pair_run(c, q2, q, A, B, G2, YS, hr)))},
        Sp.Args.arg{S.Quan.fld(q2, q), x1, E.Args.arg{q, x2, ys}, A, J.Con1(q, B, YS), {==}, p1, t1, fld_keep(U32.is_eq(q2, 1), q2, q, hr, hq),
          Sp.Args.arg{q, x2, ys, B, YS, {==}, p2, t2, hq, Sp.args_later(c, w, m, w2, m2, la, True{}, ys, YS, ps), {==}}, {==}}}}
# Successors on arguments
# ------------------------

def sub_add(n: Nat, +g: Nat) -> {Nat.sub(Nat.add(n, g), n) == g : Nat}:
  match n:
    case 0n:
      match g:
        case 0n:
          {==}
        case 1n+_:
          {==}
    case 1n+p:
      sub_add(p, g)

# what is left of max after n
def left_u(+n: Nat, +g: Nat, +mx: Nat, +max: U32, em: {Nat.add(n, g) == mx : Nat}, emax: {max == U.U(mx) : U32}) -> {U32.sub(max, U.U(n)) == U.U(g) : U32}:
  %Equal.sym(U32, max, U.U(mx), emax) : {U32.sub(_, U.U(n)) == U.U(g) : U32}
  %em : {U32.sub(U.U(_), U.U(n)) == U.U(g) : U32}
  %Equal.sym(U32, U32.sub(U.U(Nat.add(n, g)), U.U(n)), U.U(Nat.sub(Nat.add(n, g), n)), U.sub(Nat.add(n, g), n, Kt.le.add(n, g))) : {_ == U.U(g) : U32}
  %Equal.sym(Nat, Nat.sub(Nat.add(n, g), n), g, sub_add(n, g)) : {U.U(_) == U.U(g) : U32}
  {==}

def lt_nat(+a: Nat, +K: U32, ha: {N.fits(32n, a) == True{} : Bool}) -> {U32.is_lt(U.U(a), K) == Nat.is_lt(a, U32.to_nat(K)) : Bool}:
  %Bi.u_of(K) : {U32.is_lt(U.U(a), _) == Nat.is_lt(a, U32.to_nat(K)) : Bool}
  %Kt.lt.cmp(a, U32.to_nat(K)) : {U32.is_lt(U.U(a), U.U(U32.to_nat(K))) == _ : Bool}
  Equal.cong(Cmp, Bool, x => Cmp.is_lt(x), U32.cmp(U.U(a), U.U(U32.to_nat(K))), Nat.cmp(a, U32.to_nat(K)), U.cmp(a, U32.to_nat(K), ha, Ac.fits.u32(K)))

def less_u(+a: Nat, +b: Nat, +K: U32, ha: {N.fits(32n, a) == True{} : Bool}, hb: {N.fits(32n, b) == True{} : Bool}, le: {Nat.is_le(a, b) == True{} : Bool}, h: {U32.is_lt(U.U(b), K) == True{} : Bool}) -> {U32.is_lt(U.U(a), K) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(U.U(a), K), Nat.is_lt(a, U32.to_nat(K)), lt_nat(a, K, ha)) : {_ == True{} : Bool}
  Kt.le.lt(a, U32.to_nat(K), Kt.le.trans(1n+a, 1n+b, U32.to_nat(K), le, Kt.lt.le(b, U32.to_nat(K), (%lt_nat(b, K, hb) : {_ == True{} : Bool}; h))))

def le_right(+n: Nat, +g: Nat) -> {Nat.is_le(g, Nat.add(n, g)) == True{} : Bool}:
  %Kt.add.comm(g, n) : {Nat.is_le(g, _) == True{} : Bool}
  Kt.le.add(g, n)

def made_tight(-T: Bk.Term, -X: Bk.Term, k: Sl.Made<T, X>, h: Sl.Tight(X)) -> Sl.Tight(T):
  match k:
    case Sl.Made.is{e}:
      %Equal.sym(Bk.Term, T, X, e) : Sl.Tight(_)
      h
    case Sl.Made.rfl{e}:
      %Equal.sym(Bk.Term, T, Bk.Term.Rfl{}, e) : Sl.Tight(_)
      {==}

def suced_tight(-c: St.Ctx, f: Five<St.Ctx.N(c)>, +n: U32, +X: Bk.Term, h: Sl.Tight(X)) -> Sl.Tight(Sl.Suced(c, n, X)):
  %Equal.sym(Bk.Term, Sl.Suced(c, n, X), Nu.Sucs(U32.to_nat(n), X), suced(c, f, n, X)) : Sl.Tight(_)
  %Equal.sym(Nat, Mg.Term.loose(Mg.Sucs(U32.to_nat(n), Nu.Sn(), Nu.Un(), X)), Mg.Term.loose(X), Pa.loose_sucs(U32.to_nat(n), Nu.Sn(), Nu.Un(), X)) : {_ == 0n : Nat}
  h

# n rounds took successors of the argument, and g are left
def rest_go(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, +T0: Bk.Term, +t0: U32, +h: U32, +xs: E.Args, +t: U32, +l: List<&2, U32>, +ys: E.Args, +H: Bk.Term, +XS: List<&2, Sp.Call>, +Tt: Bk.Term, +ES: List<&2, Bk.Term>, +YS: List<&2, Sp.Call>, +q: U32,
  he: J.Here<c, w, m, T0, t0, h, xs, H, XS>, +hq: {S.Mask.keep(q) == q : U32}, ps: Sp.Args.Is(c, w, ys, YS), +f: Five<St.Ctx.N(c)>, pl: Su.Env(c, w, l, ES),
  +n: Nat, +g: Nat, +left: U32, +eg: {U32.to_nat(left) == g : Nat}, +hn: {N.fits(32n, n) == True{} : Bool}, +R: Bk.Term, tr: Sl.Tight(R), +u0: U32, +U0: Bk.Term, pu: St.Is(c, w, u0, U0), cv: Su.Covers(U0, ES),
  qw: St.May<m, J.Runs(c, Sp.Calls(XS, H), Sp.Calls(J.Con1(q, Nu.Sucs(g, R), Units(n, q, YS)), Ev.Term.subst(U0, ES, 0n)))>,
  -r: S.St & U32, mk: Sl.made(c, w, m, r, Sl.Suced(c, left, R))
) -> J.Stepped<c, w, m, T0, E.Need.suc.rest(r, t0, h, xs, u0, l, q, ys, U.U(n))>:
  match mk:
    case St.Ran{w2, +m2, +x2, +X2, e, ok, +la, px, ol, kd, +qx}:
      %Equal.sym(S.St & U32, r, (St.st(m2), x2), e) : J.Stepped<c, w, m, T0, E.Need.suc.rest(_, t0, h, xs, u0, l, q, ys, U.U(n))>
      %Equal.sym(Nat, U32.to_nat(U.U(n)), n, Bi.nat_u(n, hn)) : J.Stepped<c, w, m, T0, E.Job.tree{St.st(m2), t0, h, xs, u0, l, E.Args.arg{q, x2, E.Args.units(_, q, ys)}}>
      +US = Units(n, q, YS)
      J.Stepped{w2, m2, ok, la, J.Jobs.tree{t0, h, xs, u0, l, E.Args.arg{q, x2, E.Args.units(n, q, ys)}, H, XS, U0, ES, J.Con1(q, X2, US), {==},
        J.here_later(c, w, m, w2, m2, T0, t0, h, xs, H, XS, la, he),
        J.Walk{Sl.is_later(c, w, m, w2, m2, la, u0, U0, pu), Su.env_later(c, w, m, w2, m2, la, l, ES, pl), cv,
          J.may_both(m2, J.Runs(c, Sp.Calls(XS, H), Sp.Calls(J.Con1(q, Nu.Sucs(g, R), US), Ev.Term.subst(U0, ES, 0n))), {X2 == Sl.Suced(c, left, R) : Bk.Term}, J.Runs(c, Sp.Calls(XS, H), Sp.Calls(J.Con1(q, X2, US), Ev.Term.subst(U0, ES, 0n))),
            Sl.may_later(w, m, w2, m2, J.Runs(c, Sp.Calls(XS, H), Sp.Calls(J.Con1(q, Nu.Sucs(g, R), US), Ev.Term.subst(U0, ES, 0n))), la, qw), qx,
            u => v =>
              %Equal.sym(Bk.Term, X2, Nu.Sucs(g, R), Equal.trans(Bk.Term, X2, Sl.Suced(c, left, R), Nu.Sucs(g, R), v, (%eg : {Sl.Suced(c, left, R) == Nu.Sucs(_, R) : Bk.Term}; suced(c, f, left, R)))) : J.Runs(c, Sp.Calls(XS, H), Sp.Calls(J.Con1(q, _, US), Ev.Term.subst(U0, ES, 0n)))
              u)},
        Sp.Args.arg{q, x2, E.Args.units(n, q, ys), X2, US, {==}, px, made_tight(X2, Sl.Suced(c, left, R), kd, suced_tight(c, f, left, R, tr)), hq,
          units(n, c, w2, f, q, ys, YS, hq, Sp.args_later(c, w, m, w2, m2, la, True{}, ys, YS, ps)), {==}}}}

def suc_if(
  -c: St.Ctx, -w: Mg.Rows, b: Bool, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +h: U32, +xs: E.Args, +t: U32, +l: List<&2, U32>, +ys: E.Args, +H: Bk.Term, +XS: List<&2, Sp.Call>, +Tt: Bk.Term, +ES: List<&2, Bk.Term>, +YS: List<&2, Sp.Call>, +q: U32,
  +he: J.Here<c, w, m, T0, t0, h, xs, H, XS>, +X: Bk.Term, +wa: J.Walk<c, w, m, H, XS, t, l, Tt, ES, J.Con1(q, X, YS)>, +hq: {S.Mask.keep(q) == q : U32}, ps: Sp.Args.Is(c, w, ys, YS), +f: Five<St.Ctx.N(c)>,
  +a: U32, +A: Bk.Term, pa: St.Is(c, w, a, A), +eT: {Tt == Bk.Term.Prj{A} : Bk.Term},
  +x: U32, px: St.Is(c, w, x, X), tx: Sl.Tight(X), ek: {Mg.Knd(x) == 14n : Nat},
  +mx: Nat, +max: U32, +emax: {max == U.U(mx) : U32}, +hm: {N.fits(32n, mx) == True{} : Bool}, lm: {U32.is_lt(max, 2147483648) == True{} : Bool}, +rr: U32, +R: Bk.Term, pr: St.Is(c, w, rr, R), tr: Sl.Tight(R), eX: {X == Nu.Sucs(mx, R) : Bk.Term},
  +n: Nat, +g: Nat, +u0: U32, +U0: Bk.Term, pu: St.Is(c, w, u0, U0), cv: Su.Covers(U0, ES), +em: {Nat.add(n, g) == mx : Nat},
  +run: J.Runs(c, Sp.Calls(J.Con1(q, Nu.Sucs(mx, R), YS), Ev.Term.subst(Tt, ES, 0n)), Sp.Calls(J.Con1(q, Nu.Sucs(g, R), Units(n, q, YS)), Ev.Term.subst(U0, ES, 0n)))
) -> J.Stepped<c, w, m, T0, E.Need.suc.if(b, St.st(m), u0, U.U(n), max, rr, x, t0, h, xs, a, l, q, ys)>:
  match b wa:
    case True{} wa:
      need_pair(c, w, m, T0, t0, h, xs, t, l, ys, H, XS, Tt, ES, YS, q, he, X, wa, hq, ps, a, A, pa, eT, S.Parts.of(St.st(m), x), halves_suc(c, w, m, ok, hc, x, X, px, tx, ek))
    case False{} J.Walk{pt, pl, cv0, +qw}:
      +hs: {N.fits(32n, Nat.add(n, g)) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(n, g), mx, em) : {N.fits(32n, _) == True{} : Bool}; hm)
      +hn = N.fits.add(32n, n, g, hs)
      +hg = N.fits.le(32n, g, Nat.add(n, g), le_right(n, g), hs)
      +el = left_u(n, g, mx, max, em, emax)
      +e2: {U32.to_nat(U32.sub(max, U.U(n))) == g : Nat} = (%Equal.sym(U32, U32.sub(max, U.U(n)), U.U(g), el) : {U32.to_nat(_) == g : Nat}; Bi.nat_u(g, hg))
      +hl: {U32.is_lt(U32.sub(max, U.U(n)), 2147483648) == True{} : Bool} = (%Equal.sym(U32, U32.sub(max, U.U(n)), U.U(g), el) : {U32.is_lt(_, 2147483648) == True{} : Bool};
        less_u(g, Nat.add(n, g), 2147483648, hg, hs, le_right(n, g), (%Equal.sym(Nat, Nat.add(n, g), mx, em) : {U32.is_lt(U.U(_), 2147483648) == True{} : Bool}; (%emax : {U32.is_lt(_, 2147483648) == True{} : Bool}; lm))))
      rest_go(c, w, m, T0, t0, h, xs, t, l, ys, H, XS, Tt, ES, YS, q, he, hq, ps, f, pl, n, g, U32.sub(max, U.U(n)), e2, hn, R, tr, u0, U0, pu, cv,
        J.may_run(c, m, Sp.Calls(XS, H), Sp.Calls(J.Con1(q, X, YS), Ev.Term.subst(Tt, ES, 0n)), Sp.Calls(J.Con1(q, Nu.Sucs(g, R), Units(n, q, YS)), Ev.Term.subst(U0, ES, 0n)), qw,
          St.May.yes{(%Equal.sym(Bk.Term, X, Nu.Sucs(mx, R), eX) : J.Runs(c, Sp.Calls(J.Con1(q, _, YS), Ev.Term.subst(Tt, ES, 0n)), Sp.Calls(J.Con1(q, Nu.Sucs(g, R), Units(n, q, YS)), Ev.Term.subst(U0, ES, 0n))); run)}),
        S.Mk.suc(St.st(m), U32.sub(max, U.U(n)), rr),
        Sl.mk_suc(c, w, m, ok, U32.sub(max, U.U(n)), rr, R, hl, pr, J.older(c, rr, hc)))

def suc_run(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +h: U32, +xs: E.Args, +t: U32, +l: List<&2, U32>, +ys: E.Args, +H: Bk.Term, +XS: List<&2, Sp.Call>, +Tt: Bk.Term, +ES: List<&2, Bk.Term>, +YS: List<&2, Sp.Call>, +q: U32,
  +he: J.Here<c, w, m, T0, t0, h, xs, H, XS>, +X: Bk.Term, +wa: J.Walk<c, w, m, H, XS, t, l, Tt, ES, J.Con1(q, X, YS)>, +hq: {S.Mask.keep(q) == q : U32}, ps: Sp.Args.Is(c, w, ys, YS), +f: Five<St.Ctx.N(c)>,
  +a: U32, +A: Bk.Term, pa: St.Is(c, w, a, A), +eT: {Tt == Bk.Term.Prj{A} : Bk.Term},
  +x: U32, px: St.Is(c, w, x, X), tx: Sl.Tight(X), ek: {Mg.Knd(x) == 14n : Nat},
  +mx: Nat, +max: U32, +emax: {max == U.U(mx) : U32}, +hm: {N.fits(32n, mx) == True{} : Bool}, lm: {U32.is_lt(max, 2147483648) == True{} : Bool}, +rr: U32, +R: Bk.Term, pr: St.Is(c, w, rr, R), tr: Sl.Tight(R), eX: {X == Nu.Sucs(mx, R) : Bk.Term},
  -run: E.Run, ro: Rounds<c, w, m, q, R, Sp.Calls(J.Con1(q, Nu.Sucs(mx, R), YS), Ev.Term.subst(Tt, ES, 0n)), ES, YS, mx, run>
) -> J.Stepped<c, w, m, T0, E.Need.suc.run(run, max, rr, x, t0, h, xs, a, l, q, ys)>:
  match ro:
    case Rounds{+way, +u0, +u, +n, +g, +U0, e, pu, cv, em, rn, wy}:
      %Equal.sym(E.Run, run, E.Run{way, St.st(m), u0, u, U.U(n)}, e) : J.Stepped<c, w, m, T0, E.Need.suc.run(_, max, rr, x, t0, h, xs, a, l, q, ys)>
      suc_if(c, w, U32.is_zero(U.U(n)), m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, Tt, ES, YS, q, he, X, wa, hq, ps, f, a, A, pa, eT, x, px, tx, ek, mx, max, emax, hm, lm, rr, R, pr, tr, eX, n, g, u0, U0, pu, cv, em, rn)

def not_zero_go(n: Nat, +a: U32, e: {U32.to_nat(a) == n : Nat}, h: {Bool.not(U32.is_zero(a)) == True{} : Bool}) -> More<n>:
  match n:
    case 0n:
      Kt.ff(More<0n>, (%Equal.trans(U32, a, U.U(U32.to_nat(a)), 0, Equal.sym(U32, U.U(U32.to_nat(a)), a, Bi.u_of(a)), Equal.cong(Nat, U32, x => U.U(x), U32.to_nat(a), 0n, e)) : {Bool.not(U32.is_zero(_)) == True{} : Bool}; h))
    case 1n+p:
      More{p, {==}}

def not_zero(+a: U32, h: {Bool.not(U32.is_zero(a)) == True{} : Bool}) -> More<U32.to_nat(a)>:
  not_zero_go(U32.to_nat(a), a, {==}, h)

def start(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +q: U32, +R: Bk.Term, +ES: List<&2, Bk.Term>, +YS: List<&2, Sp.Call>, +mx: Nat, +t: U32, +Tt: Bk.Term, pt: St.Is(c, w, t, Tt), cv: Su.Covers(Tt, ES), kt: {Mg.Knd(t) == 10n : Nat}, x: More<mx>
) -> Rounds<c, w, m, q, R, Sp.Calls(J.Con1(q, Nu.Sucs(mx, R), YS), Ev.Term.subst(Tt, ES, 0n)), ES, YS, mx, E.Run{0n, St.st(m), t, t, 0}>:
  match x:
    case More{g2, e}:
      Rounds{0n, t, t, 0n, mx, Tt, {==}, pt, cv, {==}, Rn.same(St.Ctx.ds(c), Sp.Calls(J.Con1(q, Nu.Sucs(mx, R), YS), Ev.Term.subst(Tt, ES, 0n))), Way.zero{g2, {==}, {==}, kt, e}}

def need_suc(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +h: U32, +xs: E.Args, +t: U32, +l: List<&2, U32>, +ys: E.Args, +H: Bk.Term, +XS: List<&2, Sp.Call>, +Tt: Bk.Term, +ES: List<&2, Bk.Term>, +YS: List<&2, Sp.Call>, +q: U32,
  +he: J.Here<c, w, m, T0, t0, h, xs, H, XS>, +X: Bk.Term, +wa: J.Walk<c, w, m, H, XS, t, l, Tt, ES, J.Con1(q, X, YS)>, +hq: {S.Mask.keep(q) == q : U32}, ps: Sp.Args.Is(c, w, ys, YS), +f: Five<St.Ctx.N(c)>,
  +a: U32, +A: Bk.Term, pa: St.Is(c, w, a, A), +eT: {Tt == Bk.Term.Prj{A} : Bk.Term}, +kt: {Mg.Knd(t) == 10n : Nat},
  +x: U32, px: St.Is(c, w, x, X), +tx: Sl.Tight(X), ek: {Mg.Knd(x) == 14n : Nat}, v: Mg.View1b<St.Ctx.N(c), w, x, 14n, X>
) -> J.Stepped<c, w, m, T0, E.Need.suc(S.Row.view(St.st(m), x), x, t0, h, xs, a, l, q, ys, t)>:
  match wa v:
    case J.Walk{+pt, +pl, +cv, +qw} Mg.View1b{+mm, +max, +rr, +cc, +R, r, pr, +o, +eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), x), S.View{St.st(m), mm, max, rr, cc}, St.view_is(c, w, m, ok, x, mm, max, rr, cc, X, r)) : J.Stepped<c, w, m, T0, E.Need.suc(_, x, t0, h, xs, a, l, q, ys, t)>
      +eX: {X == Nu.Sucs(U32.to_nat(max), R) : Bk.Term} = Equal.trans(Bk.Term, X, Sl.Suced(c, max, R), Nu.Sucs(U32.to_nat(max), R), eq, suced(c, f, max, R))
      +tr: Sl.Tight(R) = (%Pa.loose_sucs(U32.to_nat(max), Nu.Sn(), Nu.Un(), R) : {_ == 0n : Nat}; (%eX : Sl.Tight(_); tx))
      +mx = U32.to_nat(max)
      +emax: {max == U.U(mx) : U32} = Equal.sym(U32, U.U(mx), max, Bi.u_of(max))
      +hm = Ac.fits.u32(max)
      +Z = Sp.Calls(J.Con1(q, Nu.Sucs(mx, R), YS), Ev.Term.subst(Tt, ES, 0n))
      suc_run(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, Tt, ES, YS, q, he, X, J.Walk{pt, pl, cv, qw}, hq, ps, f, a, A, pa, eT, x, px, tx, ek, mx, max, emax, hm,
        Kt.and.r(Bool.not(U32.is_zero(max)), U32.is_lt(max, 2147483648), o), rr, R, pr, tr, eX, E.Run.go(S.Steps.of(t), E.Run{0n, St.st(m), t, t, 0}, max),
        run_go(S.Steps.of(t), c, w, m, ok, q, R, Z, ES, YS, mx, max, emax, hm, f, E.Run{0n, St.st(m), t, t, 0},
          start(c, w, m, q, R, ES, YS, mx, t, Tt, pt, cv, kt, not_zero(max, Kt.and.l(Bool.not(U32.is_zero(max)), U32.is_lt(max, 2147483648), o)))))
# A label on arguments
# --------------------

def hit_run(-c: St.Ctx, +q: U32, +k: Mg.Name, +A: Bk.Term, +B: Bk.Term, +YS: List<&2, Sp.Call>) -> J.Runs(c, Sp.Calls(J.Con1(q, Bk.Term.Lab{k}, YS), Bk.Term.Mat{k, A, B}), Sp.Calls(YS, A)):
  J.run_calls(St.Ctx.ds(c), YS, Bk.Term.App{Mg.Quan.of(q), Bk.Term.Mat{k, A, B}, Bk.Term.Lab{k}}, A, Rn.hit(St.Ctx.ds(c), Mg.Quan.of(q), k, A, B))

def miss_run(-c: St.Ctx, +q: U32, +j: Mg.Name, +k: Mg.Name, +A: Bk.Term, +B: Bk.Term, +YS: List<&2, Sp.Call>, ne: {Sd.Name.is_eq(j, k) == False{} : Bool}) -> J.Runs(c, Sp.Calls(J.Con1(q, Bk.Term.Lab{j}, YS), Bk.Term.Mat{k, A, B}), Sp.Calls(J.Con1(q, Bk.Term.Lab{j}, YS), B)):
  J.run_calls(St.Ctx.ds(c), YS, Bk.Term.App{Mg.Quan.of(q), Bk.Term.Mat{k, A, B}, Bk.Term.Lab{j}}, Bk.Term.App{Mg.Quan.of(q), B, Bk.Term.Lab{j}}, Rn.miss(St.Ctx.ds(c), Mg.Quan.of(q), j, k, A, B, ne))

# other numbers are other names
def differs(
  -c: St.Ctx, b: Bool, no: St.NamesOk<St.Ctx.N(c)>, +i: U32, +j: U32, hi: {Mg.Names.has(St.Ctx.N(c), i) == True{} : Bool}, hj: {Mg.Names.has(St.Ctx.N(c), j) == True{} : Bool}, ne: {U32.is_eq(i, j) == False{} : Bool},
  +X: Mg.Name, +Y: Mg.Name, eX: {X == Mg.Names.get(St.Ctx.N(c), i) : Mg.Name}, eY: {Y == Mg.Names.get(St.Ctx.N(c), j) : Mg.Name}, eb: {Sd.Name.is_eq(X, Y) == b : Bool}
) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +e: {i == j : U32} = Sl.name_ne(c, no, i, j, hi, hj, (%eX : {_ == Mg.Names.get(St.Ctx.N(c), j) : Mg.Name}; (%eY : {X == _ : Mg.Name}; Pk.name.eq(X, Y, eb))))
      Kt.ft({True{} == False{} : Bool}, (%Q.eq.same(j) : {_ == False{} : Bool}; (%e : {U32.is_eq(_, j) == False{} : Bool}; ne)))
# The weak head of the argument is there
# --------------------------------------

def lab_of(H: Bk.Term) -> Mg.Name:
  match H:
    case Bk.Term.Lab{k}:
      k
    case _:
      Nil{}

def mat_of(H: Bk.Term) -> Mg.Name:
  match H:
    case Bk.Term.Mat{k, _, _}:
      k
    case _:
      Nil{}

def need_lab(
  -c: St.Ctx, -w: Mg.Rows, b: Bool, +m: St.M, +ok: St.Ok<c, w, m>, +T0: Bk.Term, +t0: U32, +h: U32, +xs: E.Args, +t: U32, +l: List<&2, U32>, +ys: E.Args, +H: Bk.Term, +XS: List<&2, Sp.Call>, +Tt: Bk.Term, +ES: List<&2, Bk.Term>, +YS: List<&2, Sp.Call>, +q: U32,
  +he: J.Here<c, w, m, T0, t0, h, xs, H, XS>, +j: Mg.Name, +k: Mg.Name, wa: J.Walk<c, w, m, H, XS, t, l, Tt, ES, J.Con1(q, Bk.Term.Lab{j}, YS)>, +hq: {S.Mask.keep(q) == q : U32}, +ps: Sp.Args.Is(c, w, ys, YS),
  +lab: U32, +a: U32, +bb: U32, +A: Bk.Term, +B: Bk.Term, hl: {Mg.Names.has(St.Ctx.N(c), lab) == True{} : Bool}, pa: St.Is(c, w, a, A), pb: St.Is(c, w, bb, B), +ek: {k == Mg.Names.get(St.Ctx.N(c), lab) : Mg.Name}, +eT: {Tt == Bk.Term.Mat{k, A, B} : Bk.Term},
  +x: U32, +px: St.Is(c, w, x, Bk.Term.Lab{j}), hx: {Mg.Names.has(St.Ctx.N(c), S.Ref.at(x)) == True{} : Bool}, +ej: {j == Mg.Names.get(St.Ctx.N(c), S.Ref.at(x)) : Mg.Name}, +eb: {U32.is_eq(S.Ref.at(x), lab) == b : Bool}
) -> J.Stepped<c, w, m, T0, E.Need.lab(b, St.st(m), t0, h, xs, a, bb, l, q, x, ys)>:
  match b wa:
    case True{} J.Walk{pt, pl, cv, qw}:
      +e2: {j == k : Mg.Name} = (%Equal.sym(Mg.Name, k, Mg.Names.get(St.Ctx.N(c), lab), ek) : {j == _ : Mg.Name}; (%Q.eq.of(S.Ref.at(x), lab, eb) : {j == Mg.Names.get(St.Ctx.N(c), _) : Mg.Name}; ej))
      J.Stepped{w, m, ok, Sl.later_refl(w, m), J.Jobs.tree{t0, h, xs, a, l, ys, H, XS, A, ES, YS, {==}, he,
        J.Walk{pa, pl, Rn.most_l(Mg.Term.loose(A), Mg.Term.loose(B), List.length(&2, Bk.Term, ES), (%eT : Su.Covers(_, ES); cv)),
          J.may_run(c, m, Sp.Calls(XS, H), Sp.Calls(J.Con1(q, Bk.Term.Lab{j}, YS), Ev.Term.subst(Tt, ES, 0n)), Sp.Calls(YS, Ev.Term.subst(A, ES, 0n)), qw,
            St.May.yes{(%Equal.sym(Mg.Name, j, k, e2) : J.Runs(c, Sp.Calls(J.Con1(q, Bk.Term.Lab{_}, YS), Ev.Term.subst(Tt, ES, 0n)), Sp.Calls(YS, Ev.Term.subst(A, ES, 0n)));
              %Equal.sym(Bk.Term, Tt, Bk.Term.Mat{k, A, B}, eT) : J.Runs(c, Sp.Calls(J.Con1(q, Bk.Term.Lab{k}, YS), Ev.Term.subst(_, ES, 0n)), Sp.Calls(YS, Ev.Term.subst(A, ES, 0n)));
              hit_run(c, q, k, Ev.Term.subst(A, ES, 0n), Ev.Term.subst(B, ES, 0n), YS))})}, ps}}
    case False{} J.Walk{pt, pl, cv, qw}:
      +ne = differs(c, Sd.Name.is_eq(j, k), Es.ok_names(c, w, m, ok), S.Ref.at(x), lab, hx, hl, eb, j, k, ej, ek, {==})
      J.Stepped{w, m, ok, Sl.later_refl(w, m), J.Jobs.tree{t0, h, xs, bb, l, E.Args.arg{q, x, ys}, H, XS, B, ES, J.Con1(q, Bk.Term.Lab{j}, YS), {==}, he,
        J.Walk{pb, pl, Rn.most_r(Mg.Term.loose(A), Mg.Term.loose(B), List.length(&2, Bk.Term, ES), (%eT : Su.Covers(_, ES); cv)),
          J.may_run(c, m, Sp.Calls(XS, H), Sp.Calls(J.Con1(q, Bk.Term.Lab{j}, YS), Ev.Term.subst(Tt, ES, 0n)), Sp.Calls(J.Con1(q, Bk.Term.Lab{j}, YS), Ev.Term.subst(B, ES, 0n)), qw,
            St.May.yes{(%Equal.sym(Bk.Term, Tt, Bk.Term.Mat{k, A, B}, eT) : J.Runs(c, Sp.Calls(J.Con1(q, Bk.Term.Lab{j}, YS), Ev.Term.subst(_, ES, 0n)), Sp.Calls(J.Con1(q, Bk.Term.Lab{j}, YS), Ev.Term.subst(B, ES, 0n)));
              miss_run(c, q, j, k, Ev.Term.subst(A, ES, 0n), Ev.Term.subst(B, ES, 0n), YS, ne))})},
        Sp.Args.arg{q, x, ys, Bk.Term.Lab{j}, YS, {==}, px, {==}, hq, ps, {==}}}}

type Named<-c: St.Ctx, -x: U32, -X: Bk.Term> is Data:
  Named{j: Mg.Name, eX: {X == Bk.Term.Lab{j} : Bk.Term}, ej: {j == Mg.Names.get(St.Ctx.N(c), S.Ref.at(x)) : Mg.Name}, hx: {Mg.Names.has(St.Ctx.N(c), S.Ref.at(x)) == True{} : Bool}}

def named(-c: St.Ctx, +x: U32, +X: Bk.Term, v: Mg.View0<St.Ctx.N(c), x, 15n, X>) -> Named<c, x, X>:
  match v:
    case Mg.View0{o, +eq, cu0}:
      +ej: {lab_of(X) == Mg.Names.get(St.Ctx.N(c), S.Ref.at(x)) : Mg.Name} = Equal.cong(Bk.Term, Mg.Name, y => lab_of(y), X, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), S.Ref.at(x))}, eq)
      Named{lab_of(X), (%Equal.sym(Mg.Name, lab_of(X), Mg.Names.get(St.Ctx.N(c), S.Ref.at(x)), ej) : {X == Bk.Term.Lab{_} : Bk.Term}; eq), ej,
        Kt.and.r(S.Ref.is_closed(x), Mg.Names.has(St.Ctx.N(c), S.Ref.at(x)), Kt.and.r(Bool.not(Mg.Ref.is_new(x)), Bool.and(S.Ref.is_closed(x), Mg.Names.has(St.Ctx.N(c), S.Ref.at(x))), o))}

def need_named(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +T0: Bk.Term, +t0: U32, +h: U32, +xs: E.Args, +t: U32, +l: List<&2, U32>, +ys: E.Args, +H: Bk.Term, +XS: List<&2, Sp.Call>, +Tt: Bk.Term, +ES: List<&2, Bk.Term>, +YS: List<&2, Sp.Call>, +q: U32,
  +he: J.Here<c, w, m, T0, t0, h, xs, H, XS>, +X: Bk.Term, wa: J.Walk<c, w, m, H, XS, t, l, Tt, ES, J.Con1(q, X, YS)>, +hq: {S.Mask.keep(q) == q : U32}, +ps: Sp.Args.Is(c, w, ys, YS),
  +lab: U32, +a: U32, +bb: U32, +A: Bk.Term, +B: Bk.Term, hl: {Mg.Names.has(St.Ctx.N(c), lab) == True{} : Bool}, pa: St.Is(c, w, a, A), pb: St.Is(c, w, bb, B), +eT: {Tt == Bk.Term.Mat{Mg.Names.get(St.Ctx.N(c), lab), A, B} : Bk.Term},
  +x: U32, +px: St.Is(c, w, x, X), n: Named<c, x, X>
) -> J.Stepped<c, w, m, T0, E.Need.lab(U32.is_eq(S.Ref.at(x), lab), St.st(m), t0, h, xs, a, bb, l, q, x, ys)>:
  match n:
    case Named{+j, +eX, +ej, hx}:
      +ek: {mat_of(Tt) == Mg.Names.get(St.Ctx.N(c), lab) : Mg.Name} = Equal.cong(Bk.Term, Mg.Name, y => mat_of(y), Tt, Bk.Term.Mat{Mg.Names.get(St.Ctx.N(c), lab), A, B}, eT)
      need_lab(c, w, U32.is_eq(S.Ref.at(x), lab), m, ok, T0, t0, h, xs, t, l, ys, H, XS, Tt, ES, YS, q, he, j, mat_of(Tt), (%eX : J.Walk<c, w, m, H, XS, t, l, Tt, ES, J.Con1(q, _, YS)>; wa), hq, ps, lab, a, bb, A, B, hl, pa, pb, ek,
        (%Equal.sym(Mg.Name, mat_of(Tt), Mg.Names.get(St.Ctx.N(c), lab), ek) : {Tt == Bk.Term.Mat{_, A, B} : Bk.Term}; eT), x, (%eX : St.Is(c, w, x, _); px), hx, ej, {==})

# the λ-match T is stuck on y
def need_stuck(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +h: U32, +xs: E.Args, +t: U32, +l: List<&2, U32>, +ys: E.Args, +H: Bk.Term, +XS: List<&2, Sp.Call>, +Tt: Bk.Term, +ES: List<&2, Bk.Term>, +YS: List<&2, Sp.Call>, +q: U32,
  +he: J.Here<c, w, m, T0, t0, h, xs, H, XS>, +y: U32, +Y: Bk.Term, wa: J.Walk<c, w, m, H, XS, t, l, Tt, ES, J.Con1(q, Y, YS)>, +hq: {S.Mask.keep(q) == q : U32}, +ps: Sp.Args.Is(c, w, ys, YS), +py: St.Is(c, w, y, Y), ty: Sl.Tight(Y)
) -> J.Stepped<c, w, m, T0, E.Stuck.of(St.st(m), t0, h, xs, t, l, E.Args.arg{q, y, ys})>:
  A.stuck(c, w, m, ok, hc, T0, t0, h, xs, H, XS, he, t, l, E.Args.arg{q, y, ys}, Tt, ES, J.Con1(q, Y, YS), wa, Sp.Args.arg{q, y, ys, Y, YS, {==}, py, ty, hq, ps, {==}})

def pair_way(
  -c: St.Ctx, -w: Mg.Rows, b: Bool, b2: Bool, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +h: U32, +xs: E.Args, +t: U32, +l: List<&2, U32>, +ys: E.Args, +H: Bk.Term, +XS: List<&2, Sp.Call>, +Tt: Bk.Term, +ES: List<&2, Bk.Term>, +YS: List<&2, Sp.Call>, +q: U32,
  +he: J.Here<c, w, m, T0, t0, h, xs, H, XS>, +y: U32, +Y: Bk.Term, wy: J.Walk<c, w, m, H, XS, t, l, Tt, ES, J.Con1(q, Y, YS)>, +hq: {S.Mask.keep(q) == q : U32}, +ps: Sp.Args.Is(c, w, ys, YS), +py: St.Is(c, w, y, Y), ty: Sl.Tight(Y),
  +x: U32, +X: Bk.Term, wa: J.Walk<c, w, m, H, XS, t, l, Tt, ES, J.Con1(q, X, YS)>, +px: St.Is(c, w, x, X), +tx: Sl.Tight(X), +lab: U32, +a: U32, +bb: U32, +A: Bk.Term, pa: St.Is(c, w, a, A), +eT: {Tt == Bk.Term.Prj{A} : Bk.Term}, +kt: {Mg.Knd(t) == 10n : Nat},
  +eb: {S.Ref.is(x, S.K.TUP()) == b : Bool}, +eb2: {S.Ref.is(x, S.K.SUC()) == b2 : Bool}
) -> J.Stepped<c, w, m, T0, E.Need.way(Bool.pick(Nat, b, 0n, Bool.pick(Nat, b2, 1n, 3n)), St.st(m), x, t0, h, xs, lab, a, bb, l, q, y, ys, t)>:
  match b b2:
    case True{} _:
      need_pair(c, w, m, T0, t0, h, xs, t, l, ys, H, XS, Tt, ES, YS, q, he, X, wa, hq, ps, a, A, pa, eT, S.Parts.of(St.st(m), x), halves_tup(c, w, m, ok, x, X, tx, eb, Mg.Is.view(St.Ctx.N(c), w, x, X, px, 13n, T.kind_of(x, S.K.TUP(), eb))))
    case False{} True{}:
      +kx = T.kind_of(x, S.K.SUC(), eb2)
      need_suc(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, Tt, ES, YS, q, he, X, wa, hq, ps, five(St.Ctx.N(c), Es.ok_names(c, w, m, ok)), a, A, pa, eT, kt, x, px, tx, kx, Mg.Is.view(St.Ctx.N(c), w, x, X, px, 14n, kx))
    case False{} False{}:
      need_stuck(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, Tt, ES, YS, q, he, y, Y, wy, hq, ps, py, ty)

def lab_way(
  -c: St.Ctx, -w: Mg.Rows, b: Bool, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +h: U32, +xs: E.Args, +t: U32, +l: List<&2, U32>, +ys: E.Args, +H: Bk.Term, +XS: List<&2, Sp.Call>, +Tt: Bk.Term, +ES: List<&2, Bk.Term>, +YS: List<&2, Sp.Call>, +q: U32,
  +he: J.Here<c, w, m, T0, t0, h, xs, H, XS>, +y: U32, +Y: Bk.Term, wy: J.Walk<c, w, m, H, XS, t, l, Tt, ES, J.Con1(q, Y, YS)>, +hq: {S.Mask.keep(q) == q : U32}, +ps: Sp.Args.Is(c, w, ys, YS), +py: St.Is(c, w, y, Y), ty: Sl.Tight(Y),
  +x: U32, +X: Bk.Term, wa: J.Walk<c, w, m, H, XS, t, l, Tt, ES, J.Con1(q, X, YS)>, +px: St.Is(c, w, x, X), +tx: Sl.Tight(X), +lab: U32, +a: U32, +bb: U32, +A: Bk.Term, +B: Bk.Term, hl: {Mg.Names.has(St.Ctx.N(c), lab) == True{} : Bool}, pa: St.Is(c, w, a, A), pb: St.Is(c, w, bb, B), +eT: {Tt == Bk.Term.Mat{Mg.Names.get(St.Ctx.N(c), lab), A, B} : Bk.Term},
  +eb: {S.Ref.is(x, S.K.LAB()) == b : Bool}
) -> J.Stepped<c, w, m, T0, E.Need.way(Bool.pick(Nat, b, 2n, 3n), St.st(m), x, t0, h, xs, lab, a, bb, l, q, y, ys, t)>:
  match b:
    case True{}:
      need_named(c, w, m, ok, T0, t0, h, xs, t, l, ys, H, XS, Tt, ES, YS, q, he, X, wa, hq, ps, lab, a, bb, A, B, hl, pa, pb, eT, x, px, named(c, x, X, Mg.Is.view(St.Ctx.N(c), w, x, X, px, 15n, T.kind_of(x, S.K.LAB(), eb))))
    case False{}:
      need_stuck(c, w, m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, Tt, ES, YS, q, he, y, Y, wy, hq, ps, py, ty)

def has_some(-N: Mg.Names, +k: U32, h: {Mg.Names.has(N, k) == True{} : Bool}) -> {U32.is_zero(k) == False{} : Bool}:
  Kt.not.t(U32.is_zero(k), Kt.and.l(Bool.not(U32.is_zero(k)), Nat.is_lt(U32.to_nat(k), List.length(&2, Mg.Name, N)), h))

def need_way(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +h: U32, +xs: E.Args, +t: U32, +l: List<&2, U32>, +ys: E.Args, +H: Bk.Term, +XS: List<&2, Sp.Call>, +Tt: Bk.Term, +ES: List<&2, Bk.Term>, +YS: List<&2, Sp.Call>, +q: U32,
  +he: J.Here<c, w, m, T0, t0, h, xs, H, XS>, +y: U32, +Y: Bk.Term, wy: J.Walk<c, w, m, H, XS, t, l, Tt, ES, J.Con1(q, Y, YS)>, +hq: {S.Mask.keep(q) == q : U32}, +ps: Sp.Args.Is(c, w, ys, YS), +py: St.Is(c, w, y, Y), ty: Sl.Tight(Y),
  +x: U32, +X: Bk.Term, wa: J.Walk<c, w, m, H, XS, t, l, Tt, ES, J.Con1(q, X, YS)>, +px: St.Is(c, w, x, X), +tx: Sl.Tight(X), +lab: U32, +a: U32, +bb: U32, ar: J.Arm<c, w, t, lab, a, bb, Tt>
) -> J.Stepped<c, w, m, T0, E.Need.way(E.Need.kind(x, U32.is_zero(lab)), St.st(m), x, t0, h, xs, lab, a, bb, l, q, y, ys, t)>:
  match ar:
    case J.Arm.pair{+A, el, +ek, pa, +eT}:
      %Equal.sym(U32, lab, 0, el) : J.Stepped<c, w, m, T0, E.Need.way(E.Need.kind(x, U32.is_zero(_)), St.st(m), x, t0, h, xs, lab, a, bb, l, q, y, ys, t)>
      pair_way(c, w, S.Ref.is(x, S.K.TUP()), S.Ref.is(x, S.K.SUC()), m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, Tt, ES, YS, q, he, y, Y, wy, hq, ps, py, ty, x, X, wa, px, tx, lab, a, bb, A, pa, eT, ek, {==}, {==})
    case J.Arm.lab{+A, +B, +hl, pa, pb, +eT}:
      %Equal.sym(Bool, U32.is_zero(lab), False{}, has_some(St.Ctx.N(c), lab, hl)) : J.Stepped<c, w, m, T0, E.Need.way(E.Need.kind(x, _), St.st(m), x, t0, h, xs, lab, a, bb, l, q, y, ys, t)>
      lab_way(c, w, S.Ref.is(x, S.K.LAB()), m, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, Tt, ES, YS, q, he, y, Y, wy, hq, ps, py, ty, x, X, wa, px, tx, lab, a, bb, A, B, hl, pa, pb, eT, {==})

def arm_later(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +la: St.Later<w, m, w2, m2>, +t: U32, +lab: U32, +a: U32, +bb: U32, +Tt: Bk.Term, ar: J.Arm<c, w, t, lab, a, bb, Tt>) -> J.Arm<c, w2, t, lab, a, bb, Tt>:
  match ar:
    case J.Arm.pair{+A, el, ek, pa, eT}:
      J.Arm.pair{A, el, ek, Sl.is_later(c, w, m, w2, m2, la, a, A, pa), eT}
    case J.Arm.lab{+A, +B, hl, pa, pb, eT}:
      J.Arm.lab{A, B, hl, Sl.is_later(c, w, m, w2, m2, la, a, A, pa), Sl.is_later(c, w, m, w2, m2, la, bb, B, pb), eT}

# the argument Y of the walk runs to X
def walk_arg(-c: St.Ctx, -w: Mg.Rows, +m: St.M, -H: Bk.Term, -XS: List<&2, Sp.Call>, -t: U32, -l: List<&2, U32>, +Tt: Bk.Term, +ES: List<&2, Bk.Term>, +YS: List<&2, Sp.Call>, +q: U32, +Y: Bk.Term, +X: Bk.Term, wa: J.Walk<c, w, m, H, XS, t, l, Tt, ES, J.Con1(q, Y, YS)>, r: St.May<m, J.Runs(c, Y, X)>) -> J.Walk<c, w, m, H, XS, t, l, Tt, ES, J.Con1(q, X, YS)>:
  match wa:
    case J.Walk{pt, pl, cv, qw}:
      J.Walk{pt, pl, cv, J.may_run(c, m, Sp.Calls(XS, H), Sp.Calls(J.Con1(q, Y, YS), Ev.Term.subst(Tt, ES, 0n)), Sp.Calls(J.Con1(q, X, YS), Ev.Term.subst(Tt, ES, 0n)), qw,
        J.may_map(m, J.Runs(c, Y, X), J.Runs(c, Sp.Calls(J.Con1(q, Y, YS), Ev.Term.subst(Tt, ES, 0n)), Sp.Calls(J.Con1(q, X, YS), Ev.Term.subst(Tt, ES, 0n))), r,
          u => J.run_calls(St.Ctx.ds(c), YS, Bk.Term.App{Mg.Quan.of(q), Ev.Term.subst(Tt, ES, 0n), Y}, Bk.Term.App{Mg.Quan.of(q), Ev.Term.subst(Tt, ES, 0n), X}, Rn.app_x(St.Ctx.ds(c), Mg.Quan.of(q), Ev.Term.subst(Tt, ES, 0n), Y, X, u))))}

# the weak head of y is there
def after_need(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +h: U32, +xs: E.Args, +t: U32, +l: List<&2, U32>, +ys: E.Args, +H: Bk.Term, +XS: List<&2, Sp.Call>, +Tt: Bk.Term, +ES: List<&2, Bk.Term>, +YS: List<&2, Sp.Call>, +q: U32,
  +he: J.Here<c, w, m, T0, t0, h, xs, H, XS>, +y: U32, +Y: Bk.Term, +wy: J.Walk<c, w, m, H, XS, t, l, Tt, ES, J.Con1(q, Y, YS)>, +hq: {S.Mask.keep(q) == q : U32}, +ps: Sp.Args.Is(c, w, ys, YS), +py: St.Is(c, w, y, Y), ty: Sl.Tight(Y),
  +lab: U32, +a: U32, +bb: U32, ar: J.Arm<c, w, t, lab, a, bb, Tt>, -r: S.St & U32, g: J.Got(c, w, m, Y, r)
) -> J.Stepped<c, w, m, T0, E.After.need(r, t0, h, xs, lab, a, bb, l, q, y, ys, t)>:
  match g:
    case St.Ran{w2, +m2, +x, +X, e, +ok, +la, +px, ol, +tx, +qx}:
      %Equal.sym(S.St & U32, r, (St.st(m2), x), e) : J.Stepped<c, w, m, T0, E.After.need(_, t0, h, xs, lab, a, bb, l, q, y, ys, t)>
      +wy2 = J.walk_later(c, w, m, w2, m2, H, XS, t, l, Tt, ES, J.Con1(q, Y, YS), la, wy)
      J.stepped_later(c, w, m, w2, m2, T0, E.After.need((St.st(m2), x), t0, h, xs, lab, a, bb, l, q, y, ys, t), la,
        need_way(c, w2, m2, ok, hc, T0, t0, h, xs, t, l, ys, H, XS, Tt, ES, YS, q, J.here_later(c, w, m, w2, m2, T0, t0, h, xs, H, XS, la, he), y, Y, wy2, hq, Sp.args_later(c, w, m, w2, m2, la, True{}, ys, YS, ps), Sl.is_later(c, w, m, w2, m2, la, y, Y, py), ty,
          x, X, walk_arg(c, w2, m2, H, XS, t, l, Tt, ES, YS, q, Y, X, wy2, qx), px, tx, lab, a, bb, arm_later(c, w, m, w2, m2, la, t, lab, a, bb, Tt, ar)))
