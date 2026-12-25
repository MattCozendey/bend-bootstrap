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

def more_left(g: Nat, +n: Nat, h: {Nat.is_lt(n, Nat.add(n, g)) == True{} : Bool}) -> Kt.Some1<g>:
  {==}
