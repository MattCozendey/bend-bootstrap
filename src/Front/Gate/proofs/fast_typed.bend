import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/meta_par.bend as MP
import ../../../Theory/proofs/meta_fits.bend as MF
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/Prims/proofs/kit.bend as Nr
import ../../../Solver/Core/proofs/heads_typed.bend as Hd

# Order-independent typing transport with heads
# =============================================
#
# Like Solver/Core/proofs/heads_typed.bend, except ds and ds2 need not share def order or extra defs:
# Covers(ds, ds2) only asks that every def in ds has a matching def in ds2 (same name & type, and either
# the same body or a head in ds).

# every def of ds is covered by a def of ds2 (same name & type, same body or head)
def Covers(ds: List<&2, Bk.Def>, +ds2: List<&2, Bk.Def>) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{Bk.Def{k, T, v, _}, rest}:
      Sigma<&2, &2, Hd.Got<ds2, k, k, T, v>, _ => Covers(rest, ds2)>

def got_here(-ds2: List<&2, Bk.Def>, +k: Hd.Name(), +k1: Hd.Name(), +T1: Bk.Term, +v1: Bk.Term, +o1: Bool, +n: Hd.Name(), +T: Bk.Term, -v: Bk.Term, -o: Bool,
  +eb: {Sd.Name.is_eq(k1, k) == True{} : Bool}, g: Hd.Got<ds2, k1, k1, T1, v1>, +ed: {Bk.Def{k1, T1, v1, o1} == Bk.Def{n, T, v, o} : Bk.Def}) -> Hd.Got<ds2, k, n, T, v>:
  match g:
    case Hd.Got{+v2, +o2, e, _, bo}:
      +ek = Equal.cong(Bk.Def, Hd.Name(), d => Hd.Def.name(d), Bk.Def{k1, T1, v1, o1}, Bk.Def{n, T, v, o}, ed)
      +eT = Equal.cong(Bk.Def, Bk.Term, d => Hd.Def.type(d), Bk.Def{k1, T1, v1, o1}, Bk.Def{n, T, v, o}, ed)
      +ev = Equal.cong(Bk.Def, Bk.Term, d => Hd.Def.body(d), Bk.Def{k1, T1, v1, o1}, Bk.Def{n, T, v, o}, ed)
      +eq = Nr.name.eq(k1, k, eb)
      Hd.Got{v2, o2,
        (%eq : {Ev.Book.get(ds2, _) == Some{Bk.Def{n, T, v2, o2}} : Maybe<Bk.Def>};
         %ek : {Ev.Book.get(ds2, k1) == Some{Bk.Def{_, T, v2, o2}} : Maybe<Bk.Def>};
         %eT : {Ev.Book.get(ds2, k1) == Some{Bk.Def{k1, _, v2, o2}} : Maybe<Bk.Def>};
         e),
        (%ek : {_ == k : Hd.Name()}; eq),
        (%ek : Hd.BodyOf<_, v, v2>; %ev : Hd.BodyOf<k1, _, v2>; bo)}

def got_at(b: Bool, -ds2: List<&2, Bk.Def>, +k: Hd.Name(), +k1: Hd.Name(), +T1: Bk.Term, +v1: Bk.Term, +o1: Bool, -m: Maybe<Bk.Def>, +n: Hd.Name(), +T: Bk.Term, -v: Bk.Term, -o: Bool,
  eb: {Sd.Name.is_eq(k1, k) == b : Bool}, g: Hd.Got<ds2, k1, k1, T1, v1>,
  eg: {Ev.Book.get.if(b, Bk.Def{k1, T1, v1, o1}, m) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>},
  later: @e: {m == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>} -> Hd.Got<ds2, k, n, T, v>) -> Hd.Got<ds2, k, n, T, v>:
  match b:
    case True{}:
      got_here(ds2, k, k1, T1, v1, o1, n, T, v, o, eb, g,
        Equal.cong(Maybe<Bk.Def>, Bk.Def, x => Hd.Def.or(x, Bk.Def{k1, T1, v1, o1}), Some{Bk.Def{k1, T1, v1, o1}}, Some{Bk.Def{n, T, v, o}}, eg))
    case False{}:
      later(eg)

def got(ds: List<&2, Bk.Def>, +ds2: List<&2, Bk.Def>, c: Covers(ds, ds2), +k: Hd.Name(), +n: Hd.Name(), +T: Bk.Term, -v: Bk.Term, -o: Bool, eg: {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}) -> Hd.Got<ds2, k, n, T, v>:
  match ds c:
    case Nil{} _:
      Hd.none_some(Hd.Got<ds2, k, n, T, v>, Bk.Def{n, T, v, o}, eg)
    case Con{Bk.Def{+k1, +T1, +v1, +o1}, +rest} Tuple{g, cr}:
      got_at(Sd.Name.is_eq(k1, k), ds2, k, k1, T1, v1, o1, Ev.Book.get(rest, k), n, T, v, o, {==}, g, eg, e => got(rest, ds2, cr, k, n, T, v, o, e))

# Reduction
# ---------

def step(+ds: List<&2, Bk.Def>, +ds2: List<&2, Bk.Def>, +c: Covers(ds, ds2), -t: Bk.Term, -u: Bk.Term, p: MP.Step<ds, t, u>) -> MP.Step<ds2, t, u>:
  match p:
    case MP.Step.var{+i, et, eu}:
      MP.Step.var{i, et, eu}
    case MP.Step.ref{+k, et, eu}:
      MP.Step.ref{k, et, eu}
    case MP.Step.ann{+x, +x2, +T, +T2, px, pT, et, eu}:
      MP.Step.ann{x, x2, T, T2, step(ds, ds2, c, x, x2, px), step(ds, ds2, c, T, T2, pT), et, eu}
    case MP.Step.lett{+q, +v, +v2, +f, +f2, pv, pf, et, eu}:
      MP.Step.lett{q, v, v2, f, f2, step(ds, ds2, c, v, v2, pv), step(ds, ds2, c, f, f2, pf), et, eu}
    case MP.Step.typ{+q, +q2, pq, et, eu}:
      MP.Step.typ{q, q2, step(ds, ds2, c, q, q2, pq), et, eu}
    case MP.Step.min{+a, +a2, +b, +b2, pa, pb, et, eu}:
      MP.Step.min{a, a2, b, b2, step(ds, ds2, c, a, a2, pa), step(ds, ds2, c, b, b2, pb), et, eu}
    case MP.Step.all{+q, +A, +A2, +B, +B2, pA, pB, et, eu}:
      MP.Step.all{q, A, A2, B, B2, step(ds, ds2, c, A, A2, pA), step(ds, ds2, c, B, B2, pB), et, eu}
    case MP.Step.lam{+q, +p, +f, +f2, pf, ep, et, eu}:
      MP.Step.lam{q, p, f, f2, step(ds, ds2, c, f, f2, pf), ep, et, eu}
    case MP.Step.app{+q, +f, +f2, +x, +x2, pf, px, et, eu}:
      MP.Step.app{q, f, f2, x, x2, step(ds, ds2, c, f, f2, pf), step(ds, ds2, c, x, x2, px), et, eu}
    case MP.Step.sig{+q, +A, +A2, +B, +B2, pA, pB, et, eu}:
      MP.Step.sig{q, A, A2, B, B2, step(ds, ds2, c, A, A2, pA), step(ds, ds2, c, B, B2, pB), et, eu}
    case MP.Step.tup{+q, +a, +a2, +b, +b2, pa, pb, et, eu}:
      MP.Step.tup{q, a, a2, b, b2, step(ds, ds2, c, a, a2, pa), step(ds, ds2, c, b, b2, pb), et, eu}
    case MP.Step.prj{+h, +h2, ph, et, eu}:
      MP.Step.prj{h, h2, step(ds, ds2, c, h, h2, ph), et, eu}
    case MP.Step.enu{+ks, et, eu}:
      MP.Step.enu{ks, et, eu}
    case MP.Step.lab{+k, et, eu}:
      MP.Step.lab{k, et, eu}
    case MP.Step.mat{+k, +h, +h2, +m, +m2, ph, pm, et, eu}:
      MP.Step.mat{k, h, h2, m, m2, step(ds, ds2, c, h, h2, ph), step(ds, ds2, c, m, m2, pm), et, eu}
    case MP.Step.efq{et, eu}:
      MP.Step.efq{et, eu}
    case MP.Step.eql{+a, +a2, +b, +b2, +T, +T2, pa, pb, pT, et, eu}:
      MP.Step.eql{a, a2, b, b2, T, T2, step(ds, ds2, c, a, a2, pa), step(ds, ds2, c, b, b2, pb), step(ds, ds2, c, T, T2, pT), et, eu}
    case MP.Step.rfl{et, eu}:
      MP.Step.rfl{et, eu}
    case MP.Step.rwt{+e, +e2, +P, +P2, +f, +f2, pe, pP, pf, et, eu}:
      MP.Step.rwt{e, e2, P, P2, f, f2, step(ds, ds2, c, e, e2, pe), step(ds, ds2, c, P, P2, pP), step(ds, ds2, c, f, f2, pf), et, eu}
    case MP.Step.delta{+k, +n, +T, +o, eg, ec, et}:
      Hd.step_delta(ds2, k, n, T, u, o, t, got(ds, ds2, c, k, n, T, u, o, eg), ec, et)
    case MP.Step.unann{+x, +T, px, et}:
      MP.Step.unann{x, T, step(ds, ds2, c, x, u, px), et}
    case MP.Step.unlet{+q, +v, +v2, +f, +f2, pv, pf, et, eu}:
      MP.Step.unlet{q, v, v2, f, f2, step(ds, ds2, c, v, v2, pv), step(ds, ds2, c, f, f2, pf), et, eu}
    case MP.Step.beta{+q, +p, +f, +f2, +x, +x2, pf, px, et, eu}:
      MP.Step.beta{q, p, f, f2, x, x2, step(ds, ds2, c, f, f2, pf), step(ds, ds2, c, x, x2, px), et, eu}
    case MP.Step.split{+q, +r, +h, +h2, +a, +a2, +b, +b2, ph, pa, pb, et, eu}:
      MP.Step.split{q, r, h, h2, a, a2, b, b2, step(ds, ds2, c, h, h2, ph), step(ds, ds2, c, a, a2, pa), step(ds, ds2, c, b, b2, pb), et, eu}
    case MP.Step.hit{+q, +k, +h, +m, ph, et}:
      MP.Step.hit{q, k, h, m, step(ds, ds2, c, h, u, ph), et}
    case MP.Step.miss{+q, +j, +k, +h, +m, +m2, pm, +ne, et, eu}:
      MP.Step.miss{q, j, k, h, m, m2, step(ds, ds2, c, m, m2, pm), ne, et, eu}
    case MP.Step.cast{+P, +f, pf, et}:
      MP.Step.cast{P, f, step(ds, ds2, c, f, u, pf), et}
    case MP.Step.meet{+a, +a2, +b, +b2, pa, pb, et, eu}:
      MP.Step.meet{a, a2, b, b2, step(ds, ds2, c, a, a2, pa), step(ds, ds2, c, b, b2, pb), et, eu}

def run(+ds: List<&2, Bk.Def>, +ds2: List<&2, Bk.Def>, +c: Covers(ds, ds2), -t: Bk.Term, -u: Bk.Term, r: MF.Run<ds, t, u>) -> MF.Run<ds2, t, u>:
  match r:
    case MF.Run.refl{e}:
      MF.Run.refl{e}
    case MF.Run.step{+m, p, rest}:
      MF.Run.step{m, step(ds, ds2, c, t, m, p), run(ds, ds2, c, m, u, rest)}

def convs(+ds: List<&2, Bk.Def>, +ds2: List<&2, Bk.Def>, +c: Covers(ds, ds2), -a: Bk.Term, -b: Bk.Term, cv: TD.ConvD<ds, a, b>) -> TD.ConvD<ds2, a, b>:
  match cv:
    case TD.ConvD{+m, pa, pb}:
      TD.ConvD{m, run(ds, ds2, c, a, m, pa), run(ds, ds2, c, b, m, pb)}

# Fitting
# -------

def above(+ds: List<&2, Bk.Def>, +ds2: List<&2, Bk.Def>, +c: Covers(ds, ds2), -x: Bk.Term, -y: Bk.Term, p: TD.AboveD<ds, x, y>) -> TD.AboveD<ds2, x, y>:
  match p:
    case TD.AboveD.conv{cv}:
      TD.AboveD.conv{convs(ds, ds2, c, x, y, cv)}
    case TD.AboveD.q2{eg}:
      TD.AboveD.q2{eg}
    case TD.AboveD.low{q, lo, eh}:
      TD.AboveD.low{q, lo, eh}
    case TD.AboveD.min{+a, +b, pa, pb, eg}:
      TD.AboveD.min{a, b, above(ds, ds2, c, a, y, pa), above(ds, ds2, c, b, y, pb), eg}
    case TD.AboveD.min_a{+a, +b, pa, eh}:
      TD.AboveD.min_a{a, b, above(ds, ds2, c, x, a, pa), eh}
    case TD.AboveD.min_b{+a, +b, pb, eh}:
      TD.AboveD.min_b{a, b, above(ds, ds2, c, x, b, pb), eh}
    case TD.AboveD.pre{+x2, +y2, rx, ry, q}:
      TD.AboveD.pre{x2, y2, run(ds, ds2, c, x, x2, rx), run(ds, ds2, c, y, y2, ry), above(ds, ds2, c, x2, y2, q)}

def fits(+ds: List<&2, Bk.Def>, +ds2: List<&2, Bk.Def>, +c: Covers(ds, ds2), -U: Bk.Term, -T: Bk.Term, p: TD.FitsD<ds, U, T>) -> TD.FitsD<ds2, U, T>:
  match p:
    case TD.FitsD.conv{cv}:
      TD.FitsD.conv{convs(ds, ds2, c, U, T, cv)}
    case TD.FitsD.typ{+x, +y, f, eU, eT}:
      TD.FitsD.typ{x, y, above(ds, ds2, c, x, y, f), eU, eT}
    case TD.FitsD.enu{ks, js, es, eU, eT}:
      TD.FitsD.enu{ks, js, es, eU, eT}
    case TD.FitsD.all{q, +A, +B, +C, +D, pA, pB, eU, eT}:
      TD.FitsD.all{q, A, B, C, D, fits(ds, ds2, c, C, A, pA), fits(ds, ds2, c, B, D, pB), eU, eT}
    case TD.FitsD.trans{+M, p1, p2}:
      TD.FitsD.trans{M, fits(ds, ds2, c, U, M, p1), fits(ds, ds2, c, M, T, p2)}

# Typing
# ------

def typed(+ds: List<&2, Bk.Def>, +ds2: List<&2, Bk.Def>, +c: Covers(ds, ds2), -G: List<&2, Bk.Term>, -t: Bk.Term, -T: Bk.Term, p: TD.TypedD<ds, G, t, T>) -> TD.TypedD<ds2, G, t, T>:
  match p:
    case TD.TypedD.var{+i, +A, +eg, +et, +eT}:
      TD.TypedD.var{i, A, eg, et, eT}
    case TD.TypedD.ref{+k, +n, +D, +v, +o, eg, ec, et, eT}:
      Hd.typed_ref(ds2, G, k, n, D, v, o, t, T, got(ds, ds2, c, k, n, D, v, o, eg), ec, et, eT)
    case TD.TypedD.ann{+x, +pT, +px, +et}:
      TD.TypedD.ann{x, typed(ds, ds2, c, G, T, Th.Term.T1(), pT), typed(ds, ds2, c, G, x, T, px), et}
    case TD.TypedD.lett{Bk.Quan.Q0{}, +v, +V, +f, +pv, +pd, +pf, +et}:
      TD.TypedD.lett{Bk.Quan.Q0{}, v, V, f, typed(ds, ds2, c, G, v, V, pv), Unit{}, typed(ds, ds2, c, G, Ev.Term.inst(f, v), T, pf), et}
    case TD.TypedD.lett{Bk.Quan.Q1{}, +v, +V, +f, +pv, +pd, +pf, +et}:
      TD.TypedD.lett{Bk.Quan.Q1{}, v, V, f, typed(ds, ds2, c, G, v, V, pv), Unit{}, typed(ds, ds2, c, G, Ev.Term.inst(f, v), T, pf), et}
    case TD.TypedD.lett{Bk.Quan.Q2{}, +v, +V, +f, +pv, +pd, +pf, +et}:
      TD.TypedD.lett{Bk.Quan.Q2{}, v, V, f, typed(ds, ds2, c, G, v, V, pv), typed(ds, ds2, c, G, V, Th.Term.T2(), pd), typed(ds, ds2, c, G, Ev.Term.inst(f, v), T, pf), et}
    case TD.TypedD.typ{+q, +pq, +et, +eT}:
      TD.TypedD.typ{q, typed(ds, ds2, c, G, q, Bk.Term.Enu{Th.Names.quans()}, pq), et, eT}
    case TD.TypedD.min{+a, +b, +pa, +pb, +et, +eT}:
      TD.TypedD.min{a, b, typed(ds, ds2, c, G, a, Bk.Term.Enu{Th.Names.quans()}, pa), typed(ds, ds2, c, G, b, Bk.Term.Enu{Th.Names.quans()}, pb), et, eT}
    case TD.TypedD.all{+q, +A, +B, +pA, +pB, +et, +eT}:
      TD.TypedD.all{q, A, B, typed(ds, ds2, c, G, A, Th.Term.kindof(q, Th.Term.T1()), pA), typed(ds, ds2, c, Con{A, G}, B, Th.Term.T1(), pB), et, eT}
    case TD.TypedD.lam{Bk.Quan.Q0{}, +p, +A, +B, +f, +el, +pd, +pf, +et, +eT}:
      TD.TypedD.lam{Bk.Quan.Q0{}, p, A, B, f, el, Unit{}, typed(ds, ds2, c, Con{A, G}, f, B, pf), et, eT}
    case TD.TypedD.lam{Bk.Quan.Q1{}, +p, +A, +B, +f, +el, +pd, +pf, +et, +eT}:
      TD.TypedD.lam{Bk.Quan.Q1{}, p, A, B, f, el, Unit{}, typed(ds, ds2, c, Con{A, G}, f, B, pf), et, eT}
    case TD.TypedD.lam{Bk.Quan.Q2{}, +p, +A, +B, +f, +el, +pd, +pf, +et, +eT}:
      TD.TypedD.lam{Bk.Quan.Q2{}, p, A, B, f, el, typed(ds, ds2, c, G, A, Th.Term.T2(), pd), typed(ds, ds2, c, Con{A, G}, f, B, pf), et, eT}
    case TD.TypedD.app{+q, +f, +x, +A, +B, +pf, +px, +et, +eT}:
      TD.TypedD.app{q, f, x, A, B, typed(ds, ds2, c, G, f, Bk.Term.All{q, A, B}, pf), typed(ds, ds2, c, G, x, A, px), et, eT}
    case TD.TypedD.sig{+q, +A, +B, +g, +pA, +pB, +et, +eT}:
      TD.TypedD.sig{q, A, B, g, typed(ds, ds2, c, G, A, Th.Term.kindof(q, Bk.Term.Typ{g}), pA), typed(ds, ds2, c, Con{A, G}, B, Bk.Term.Typ{Th.Term.up(g)}, pB), et, eT}
    case TD.TypedD.tup{+q, +a, +b, +A, +B, +pa, +pb, +et, +eT}:
      TD.TypedD.tup{q, a, b, A, B, typed(ds, ds2, c, G, a, A, pa), typed(ds, ds2, c, G, b, Ev.Term.inst(B, a), pb), et, eT}
    case TD.TypedD.prj{+q, +r, +h, +A, +B, +P, +el, +ph, +et, +eT}:
      TD.TypedD.prj{q, r, h, A, B, P, el, typed(ds, ds2, c, G, h, Bk.Term.All{Ev.Quan.fld(r, q), A, Bk.Term.All{q, B, Th.Term.at_pair(r, P)}}, ph), et, eT}
    case TD.TypedD.enu{+ks, +et, +eT}:
      TD.TypedD.enu{ks, et, eT}
    case TD.TypedD.lab{+k, +ks, +ek, +et, +eT}:
      TD.TypedD.lab{k, ks, ek, et, eT}
    case TD.TypedD.mat{+q, +k, +ks, +h, +m, +P, +el, +ek, +ph, +pm, +et, +eT}:
      TD.TypedD.mat{q, k, ks, h, m, P, el, ek, typed(ds, ds2, c, G, h, Ev.Term.inst(P, Bk.Term.Lab{k}), ph), typed(ds, ds2, c, G, m, Bk.Term.All{q, Bk.Term.Enu{Th.Names.erase(ks, k)}, P}, pm), et, eT}
    case TD.TypedD.efq{+q, +P, +el, +et, +eT}:
      TD.TypedD.efq{q, P, el, et, eT}
    case TD.TypedD.eql{+a, +b, +A, +pA, +pa, +pb, +et, +eT}:
      TD.TypedD.eql{a, b, A, typed(ds, ds2, c, G, A, Th.Term.T1(), pA), typed(ds, ds2, c, G, a, A, pa), typed(ds, ds2, c, G, b, A, pb), et, eT}
    case TD.TypedD.rfl{+a, +b, +A, +c0, +et, +eT}:
      TD.TypedD.rfl{a, b, A, convs(ds, ds2, c, a, b, c0), et, eT}
    case TD.TypedD.rwt{+e, +P, +f, +a, +b, +A, +pe, +pP, +pt, +pf, +et}:
      TD.TypedD.rwt{e, P, f, a, b, A, typed(ds, ds2, c, G, e, Bk.Term.Eql{a, b, A}, pe), typed(ds, ds2, c, Con{Bk.Term.Eql{Th.Term.up(a), Bk.Term.Var{0n}, Th.Term.up(A)}, Con{A, G}}, P, Th.Term.T1(), pP), fits(ds, ds2, c, Ev.Term.inst(Ev.Term.inst(P, Th.Term.up(e)), b), T, pt), typed(ds, ds2, c, G, f, Ev.Term.inst(Ev.Term.inst(P, Bk.Term.Rfl{}), a), pf), et}
    case TD.TypedD.conv{+U, +p, +cv}:
      TD.TypedD.conv{U, typed(ds, ds2, c, G, t, U, p), fits(ds, ds2, c, U, T, cv)}
