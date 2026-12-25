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
