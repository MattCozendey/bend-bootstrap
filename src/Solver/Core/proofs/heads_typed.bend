import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/act.bend as At
import ../../../Theory/proofs/meta_par.bend as MP
import ../../../Theory/proofs/meta_fits.bend as MF
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Shared/proofs/kit.bend as K
import ../../../Compiler/Prims/proofs/kit.bend as Nr
import ../../../Shared/proofs/split.bend as By

# One book typed in another
# =========================
#
# When each def that a book gets is got from another book too, with the same name and type, and with the same body or a
# head for it (Got), then a step, a run, what converts, fits and is typed in the first is so in the second. R is why the
# defs are there; here it is that one book is the other with heads in it (Heads).
#
# A head is a def that has its type, and for its body its own name: δ takes it to itself, so nothing is
# known of its body. What is typed in a book with heads is typed in each book with bodies in their place.

def Name() -> Data:
  List<&2, Word(8n)>

# the body v of the def k in the book with heads, and u in the other
type BodyOf<-k: Name(), -v: Bk.Term, -u: Bk.Term> is Data:
  BodyOf.same{e: {v == u : Bk.Term}}
  BodyOf.head{e: {v == Bk.Term.Ref{k} : Bk.Term}}

# ds is ds2, but for some heads, and for the flags, of which the theory does not speak
def Heads(ds: List<&2, Bk.Def>, ds2: List<&2, Bk.Def>) -> Data:
  match ds ds2:
    case Nil{} Nil{}:
      Unit
    case Con{Bk.Def{k, T, v, _}, rest} Con{Bk.Def{k2, T2, v2, _}, rest2}:
      Sigma<&2, &2, {k == k2 : Name()}, _ => Sigma<&2, &2, {T == T2 : Bk.Term}, _ => Sigma<&2, &2, BodyOf<k, v, v2>, _ => Heads(rest, rest2)>>>
    case _ _:
      Empty

# The def of a name
# -----------------

type Got<-ds2: List<&2, Bk.Def>, -k: Name(), -n: Name(), -T: Bk.Term, -v: Bk.Term> is Data:
  Got{v2: Bk.Term, o2: Bool, e: {Ev.Book.get(ds2, k) == Some{Bk.Def{n, T, v2, o2}} : Maybe<Bk.Def>}, en: {n == k : Name()}, b: BodyOf<n, v, v2>}

def Def.name(d: Bk.Def) -> Name():
  match d:
    case Bk.Def{k, _, _, _}:
      k

def Def.type(d: Bk.Def) -> Bk.Term:
  match d:
    case Bk.Def{_, T, _, _}:
      T

def Def.body(d: Bk.Def) -> Bk.Term:
  match d:
    case Bk.Def{_, _, v, _}:
      v

def Def.or(m: Maybe<Bk.Def>, d: Bk.Def) -> Bk.Def:
  match m:
    case Some{x}:
      x
    case None{}:
      d

def none_some(-P: Type, -d: Bk.Def, e: {None{} == Some{d} : Maybe<Bk.Def>}) -> P:
  K.ff(P, Equal.cong(Maybe<Bk.Def>, Bool, m => {\{Some: _ => True{}; \{None: False{}; \{}}} : @m2: Maybe<Bk.Def> -> Bool}(m), None{}, Some{d}, e))

# two defs that are got as one are one
def same(-P: Bk.Def -> Data, +a: Bk.Def, -b: Bk.Def, e: {Some{a} == Some{b} : Maybe<Bk.Def>}, h: P(a)) -> P(b):
  %e : P(Def.or(_, a))
  h

def got(+ds: List<&2, Bk.Def>, +ds2: List<&2, Bk.Def>, h: Heads(ds, ds2), +k: Name(), +n: Name(), +T: Bk.Term, -v: Bk.Term, -o: Bool, +eg: {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}) -> Got<ds2, k, n, T, v>:
  match ds ds2 h:
    case Nil{} ds2 _:
      none_some(Got<ds2, k, n, T, v>, Bk.Def{n, T, v, o}, eg)
    case Con{Bk.Def{+k1, +T1, +v1, +o1}, +rest} Con{Bk.Def{_, +T2, +v2, +o2}, +rest2} Tuple{ek, Tuple{eT, Tuple{b, h}}}:
      -t1: Bk.Def = Bk.Def{k1, T1, v2, o2}
      %ek : Got<Con{Bk.Def{_, T2, v2, o2}, rest2}, k, n, T, v>
      %eT : Got<Con{Bk.Def{k1, _, v2, o2}, rest2}, k, n, T, v>
      By.bool.of(Sd.Name.is_eq(k1, k), c => @eg2: {Ev.Book.get.if(c, Bk.Def{k1, T1, v1, o1}, Ev.Book.get(rest, k)) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>} -> Got<Con{t1, rest2}, k, n, T, v>, +ec => eg2 => same(d => Got<Con{t1, rest2}, k, Def.name(d), Def.type(d), Def.body(d)>, Bk.Def{k1, T1, v1, o1}, Bk.Def{n, T, v, o}, eg2, Got{v2, o2, (%Equal.sym(Bool, Sd.Name.is_eq(k1, k), True{}, ec) : {Ev.Book.get.if(_, t1, Ev.Book.get(rest2, k)) == Some{t1} : Maybe<Bk.Def>}; {==}), Nr.name.eq(k1, k, ec), b}), ec => eg2 => {\{Got: +v3 => +o3 => e2 => en => b2 => Got{v3, o3, (%Equal.sym(Bool, Sd.Name.is_eq(k1, k), False{}, ec) : {Ev.Book.get.if(_, t1, Ev.Book.get(rest2, k)) == Some{Bk.Def{n, T, v3, o3}} : Maybe<Bk.Def>}; e2), en, b2}; \{}} : @g2: Got<rest2, k, n, T, v> -> Got<Con{t1, rest2}, k, n, T, v>}(got(rest, rest2, h, k, n, T, v, o, eg2)))(eg)
    case Con{_, _} Nil{} h:
      Empty.absurd(Got<ds2, k, n, T, v>, h)

def step_delta(-ds2: List<&2, Bk.Def>, +k: Name(), +n: Name(), +T: Bk.Term, -u: Bk.Term, -t: Bk.Term, g: Got<ds2, k, n, T, u>, ec: K.Yes(Th.Term.is_closed(u, 0n)), et: {t == Bk.Term.Ref{k} : Bk.Term}) -> MP.Step<ds2, t, u>:
  match g:
    case Got{+v2, +o2, e, _, BodyOf.same{+b}}:
      MP.Step.delta{k, n, T, o2, (%Equal.sym(Bk.Term, u, v2, b) : {Ev.Book.get(ds2, k) == Some{Bk.Def{n, T, _, o2}} : Maybe<Bk.Def>}; e), ec, et}
    case Got{_, _, _, en, BodyOf.head{b}}:
      MP.Step.leaf{At.Leaf.ref{k}, et, (%en : {u == Bk.Term.Ref{_} : Bk.Term}; b)}

def typed_ref(-ds2: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +k: Name(), +n: Name(), +D: Bk.Term, -v: Bk.Term, -t: Bk.Term, -T: Bk.Term, g: Got<ds2, k, n, D, v>, ec: K.Yes(Th.Term.is_closed(D, 0n)), et: {t == Bk.Term.Ref{k} : Bk.Term}, eT: {T == D : Bk.Term}) -> TD.TypedD<ds2, G, t, T>:
  match g:
    case Got{+v2, +o2, e, _, _}:
      TD.TypedD.ref{k, n, D, v2, o2, e, ec, et, eT}

# Reduction
# ---------

def step_in(~R: List<&2, Bk.Def> -> List<&2, Bk.Def> -> Data, ~got: @+ds: List<&2, Bk.Def> -> @+ds2: List<&2, Bk.Def> -> @x: R(ds, ds2) -> @+k: Name() -> @+n: Name() -> @+T: Bk.Term -> @-v: Bk.Term -> @-o: Bool -> @+eg: {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>} -> Got<ds2, k, n, T, v>, +ds: List<&2, Bk.Def>, +ds2: List<&2, Bk.Def>, +hd: R(ds, ds2), -t: Bk.Term, -u: Bk.Term, p: MP.Step<ds, t, u>) -> MP.Step<ds2, t, u>:
  match p:
    case MP.Step.leaf{w, et, eu}:
      MP.Step.leaf{w, et, eu}
    case MP.Step.form{f, et, eu}:
      MP.Step.form{f, et, eu}
    case MP.Step.delta{+k, +n, +T, +o, +eg, ec, et}:
      step_delta(ds2, k, n, T, u, t, got(ds, ds2, hd, k, n, T, u, o, eg), ec, et)
    case MP.Step.to{r, +a, pa, et}:
      MP.Step.to{r, a, step_in(~R, ~got, ds, ds2, hd, a, u, pa), et}
    case MP.Step.one{r, +a, +a2, pa, et, eu}:
      MP.Step.one{r, a, a2, step_in(~R, ~got, ds, ds2, hd, a, a2, pa), et, eu}
    case MP.Step.two{r, +a, +a2, +b, +b2, pa, pb, et, eu}:
      MP.Step.two{r, a, a2, b, b2, step_in(~R, ~got, ds, ds2, hd, a, a2, pa), step_in(~R, ~got, ds, ds2, hd, b, b2, pb), et, eu}
    case MP.Step.three{r, +a, +a2, +b, +b2, +c, +c2, pa, pb, pc, et, eu}:
      MP.Step.three{r, a, a2, b, b2, c, c2, step_in(~R, ~got, ds, ds2, hd, a, a2, pa), step_in(~R, ~got, ds, ds2, hd, b, b2, pb), step_in(~R, ~got, ds, ds2, hd, c, c2, pc), et, eu}

def run_in(~R: List<&2, Bk.Def> -> List<&2, Bk.Def> -> Data, ~got: @+ds: List<&2, Bk.Def> -> @+ds2: List<&2, Bk.Def> -> @x: R(ds, ds2) -> @+k: Name() -> @+n: Name() -> @+T: Bk.Term -> @-v: Bk.Term -> @-o: Bool -> @+eg: {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>} -> Got<ds2, k, n, T, v>, +ds: List<&2, Bk.Def>, +ds2: List<&2, Bk.Def>, +hd: R(ds, ds2), -t: Bk.Term, -u: Bk.Term, r: MF.Run<ds, t, u>) -> MF.Run<ds2, t, u>:
  match r:
    case MF.Run.refl{_}:
      r
    case MF.Run.step{+m, p, rest}:
      MF.Run.step{m, step_in(~R, ~got, ds, ds2, hd, t, m, p), run_in(~R, ~got, ds, ds2, hd, m, u, rest)}

def convs_in(~R: List<&2, Bk.Def> -> List<&2, Bk.Def> -> Data, ~got: @+ds: List<&2, Bk.Def> -> @+ds2: List<&2, Bk.Def> -> @x: R(ds, ds2) -> @+k: Name() -> @+n: Name() -> @+T: Bk.Term -> @-v: Bk.Term -> @-o: Bool -> @+eg: {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>} -> Got<ds2, k, n, T, v>, +ds: List<&2, Bk.Def>, +ds2: List<&2, Bk.Def>, +hd: R(ds, ds2), -a: Bk.Term, -b: Bk.Term, c: TD.ConvD<ds, a, b>) -> TD.ConvD<ds2, a, b>:
  match c:
    case TD.ConvD{+m, pa, pb}:
      TD.ConvD{m, run_in(~R, ~got, ds, ds2, hd, a, m, pa), run_in(~R, ~got, ds, ds2, hd, b, m, pb)}

# Fitting
# -------

def above_in(~R: List<&2, Bk.Def> -> List<&2, Bk.Def> -> Data, ~got: @+ds: List<&2, Bk.Def> -> @+ds2: List<&2, Bk.Def> -> @x: R(ds, ds2) -> @+k: Name() -> @+n: Name() -> @+T: Bk.Term -> @-v: Bk.Term -> @-o: Bool -> @+eg: {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>} -> Got<ds2, k, n, T, v>, +ds: List<&2, Bk.Def>, +ds2: List<&2, Bk.Def>, +hd: R(ds, ds2), -x: Bk.Term, -y: Bk.Term, p: TD.AboveD<ds, x, y>) -> TD.AboveD<ds2, x, y>:
  match p:
    case TD.AboveD.conv{c}:
      TD.AboveD.conv{convs_in(~R, ~got, ds, ds2, hd, x, y, c)}
    case TD.AboveD.q2{_}:
      p
    case TD.AboveD.low{_, _, _}:
      p
    case TD.AboveD.min{+a, +b, pa, pb, eg}:
      TD.AboveD.min{a, b, above_in(~R, ~got, ds, ds2, hd, a, y, pa), above_in(~R, ~got, ds, ds2, hd, b, y, pb), eg}
    case TD.AboveD.min_a{+a, +b, pa, eh}:
      TD.AboveD.min_a{a, b, above_in(~R, ~got, ds, ds2, hd, x, a, pa), eh}
    case TD.AboveD.min_b{+a, +b, pb, eh}:
      TD.AboveD.min_b{a, b, above_in(~R, ~got, ds, ds2, hd, x, b, pb), eh}
    case TD.AboveD.pre{+x2, +y2, rx, ry, q}:
      TD.AboveD.pre{x2, y2, run_in(~R, ~got, ds, ds2, hd, x, x2, rx), run_in(~R, ~got, ds, ds2, hd, y, y2, ry), above_in(~R, ~got, ds, ds2, hd, x2, y2, q)}

def fits_in(~R: List<&2, Bk.Def> -> List<&2, Bk.Def> -> Data, ~got: @+ds: List<&2, Bk.Def> -> @+ds2: List<&2, Bk.Def> -> @x: R(ds, ds2) -> @+k: Name() -> @+n: Name() -> @+T: Bk.Term -> @-v: Bk.Term -> @-o: Bool -> @+eg: {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>} -> Got<ds2, k, n, T, v>, +ds: List<&2, Bk.Def>, +ds2: List<&2, Bk.Def>, +hd: R(ds, ds2), -U: Bk.Term, -T: Bk.Term, p: TD.FitsD<ds, U, T>) -> TD.FitsD<ds2, U, T>:
  match p:
    case TD.FitsD.conv{c}:
      TD.FitsD.conv{convs_in(~R, ~got, ds, ds2, hd, U, T, c)}
    case TD.FitsD.typ{+x, +y, f, eU, eT}:
      TD.FitsD.typ{x, y, above_in(~R, ~got, ds, ds2, hd, x, y, f), eU, eT}
    case TD.FitsD.enu{_, _, _, _, _}:
      p
    case TD.FitsD.all{q, +A, +B, +C, +D, pA, pB, eU, eT}:
      TD.FitsD.all{q, A, B, C, D, fits_in(~R, ~got, ds, ds2, hd, C, A, pA), fits_in(~R, ~got, ds, ds2, hd, B, D, pB), eU, eT}
    case TD.FitsD.trans{+M, p1, p2}:
      TD.FitsD.trans{M, fits_in(~R, ~got, ds, ds2, hd, U, M, p1), fits_in(~R, ~got, ds, ds2, hd, M, T, p2)}

# Typing
# ------

def typed_in(~R: List<&2, Bk.Def> -> List<&2, Bk.Def> -> Data, ~got: @+ds: List<&2, Bk.Def> -> @+ds2: List<&2, Bk.Def> -> @x: R(ds, ds2) -> @+k: Name() -> @+n: Name() -> @+T: Bk.Term -> @-v: Bk.Term -> @-o: Bool -> @+eg: {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>} -> Got<ds2, k, n, T, v>, +ds: List<&2, Bk.Def>, +ds2: List<&2, Bk.Def>, +hd: R(ds, ds2), -G: List<&2, Bk.Term>, -t: Bk.Term, -T: Bk.Term, p: TD.TypedD<ds, G, t, T>) -> TD.TypedD<ds2, G, t, T>:
  match p:
    case TD.TypedD.var{+i, +A, +eg, +et, +eT}:
      p
    case TD.TypedD.ref{+k, +n, +D, +v, +o, eg, ec, et, eT}:
      typed_ref(ds2, G, k, n, D, v, t, T, got(ds, ds2, hd, k, n, D, v, o, eg), ec, et, eT)
    case TD.TypedD.ann{+x, +pT, +px, +et}:
      TD.TypedD.ann{x, typed_in(~R, ~got, ds, ds2, hd, G, T, Th.Term.T1(), pT), typed_in(~R, ~got, ds, ds2, hd, G, x, T, px), et}
    case TD.TypedD.lett{Bk.Quan.Q0{}, +v, +V, +f, +pv, _, +pf, +et}:
      TD.TypedD.lett{Bk.Quan.Q0{}, v, V, f, typed_in(~R, ~got, ds, ds2, hd, G, v, V, pv), Unit{}, typed_in(~R, ~got, ds, ds2, hd, G, Ev.Term.inst(f, v), T, pf), et}
    case TD.TypedD.lett{Bk.Quan.Q1{}, +v, +V, +f, +pv, _, +pf, +et}:
      TD.TypedD.lett{Bk.Quan.Q1{}, v, V, f, typed_in(~R, ~got, ds, ds2, hd, G, v, V, pv), Unit{}, typed_in(~R, ~got, ds, ds2, hd, G, Ev.Term.inst(f, v), T, pf), et}
    case TD.TypedD.lett{Bk.Quan.Q2{}, +v, +V, +f, +pv, +pd, +pf, +et}:
      TD.TypedD.lett{Bk.Quan.Q2{}, v, V, f, typed_in(~R, ~got, ds, ds2, hd, G, v, V, pv), typed_in(~R, ~got, ds, ds2, hd, G, V, Th.Term.T2(), pd), typed_in(~R, ~got, ds, ds2, hd, G, Ev.Term.inst(f, v), T, pf), et}
    case TD.TypedD.typ{+q, +pq, +et, +eT}:
      TD.TypedD.typ{q, typed_in(~R, ~got, ds, ds2, hd, G, q, Bk.Term.Enu{Th.Names.quans()}, pq), et, eT}
    case TD.TypedD.min{+a, +b, +pa, +pb, +et, +eT}:
      TD.TypedD.min{a, b, typed_in(~R, ~got, ds, ds2, hd, G, a, Bk.Term.Enu{Th.Names.quans()}, pa), typed_in(~R, ~got, ds, ds2, hd, G, b, Bk.Term.Enu{Th.Names.quans()}, pb), et, eT}
    case TD.TypedD.all{+q, +A, +B, +pA, +pB, +et, +eT}:
      TD.TypedD.all{q, A, B, typed_in(~R, ~got, ds, ds2, hd, G, A, Th.Term.kindof(q, Th.Term.T1()), pA), typed_in(~R, ~got, ds, ds2, hd, Con{A, G}, B, Th.Term.T1(), pB), et, eT}
    case TD.TypedD.lam{Bk.Quan.Q0{}, +p, +A, +B, +f, +el, _, +pf, +et, +eT}:
      TD.TypedD.lam{Bk.Quan.Q0{}, p, A, B, f, el, Unit{}, typed_in(~R, ~got, ds, ds2, hd, Con{A, G}, f, B, pf), et, eT}
    case TD.TypedD.lam{Bk.Quan.Q1{}, +p, +A, +B, +f, +el, _, +pf, +et, +eT}:
      TD.TypedD.lam{Bk.Quan.Q1{}, p, A, B, f, el, Unit{}, typed_in(~R, ~got, ds, ds2, hd, Con{A, G}, f, B, pf), et, eT}
    case TD.TypedD.lam{Bk.Quan.Q2{}, +p, +A, +B, +f, +el, +pd, +pf, +et, +eT}:
      TD.TypedD.lam{Bk.Quan.Q2{}, p, A, B, f, el, typed_in(~R, ~got, ds, ds2, hd, G, A, Th.Term.T2(), pd), typed_in(~R, ~got, ds, ds2, hd, Con{A, G}, f, B, pf), et, eT}
    case TD.TypedD.app{+q, +f, +x, +A, +B, +pf, +px, +et, +eT}:
      TD.TypedD.app{q, f, x, A, B, typed_in(~R, ~got, ds, ds2, hd, G, f, Bk.Term.All{q, A, B}, pf), typed_in(~R, ~got, ds, ds2, hd, G, x, A, px), et, eT}
    case TD.TypedD.sig{+q, +A, +B, +g, +pA, +pB, +et, +eT}:
      TD.TypedD.sig{q, A, B, g, typed_in(~R, ~got, ds, ds2, hd, G, A, Th.Term.kindof(q, Bk.Term.Typ{g}), pA), typed_in(~R, ~got, ds, ds2, hd, Con{A, G}, B, Bk.Term.Typ{Th.Term.up(g)}, pB), et, eT}
    case TD.TypedD.tup{+q, +a, +b, +A, +B, +pa, +pb, +et, +eT}:
      TD.TypedD.tup{q, a, b, A, B, typed_in(~R, ~got, ds, ds2, hd, G, a, A, pa), typed_in(~R, ~got, ds, ds2, hd, G, b, Ev.Term.inst(B, a), pb), et, eT}
    case TD.TypedD.prj{+q, +r, +h, +A, +B, +P, +el, +ph, +et, +eT}:
      TD.TypedD.prj{q, r, h, A, B, P, el, typed_in(~R, ~got, ds, ds2, hd, G, h, Bk.Term.All{Ev.Quan.fld(r, q), A, Bk.Term.All{q, B, Th.Term.at_pair(r, P)}}, ph), et, eT}
    case TD.TypedD.enu{+ks, +et, +eT}:
      p
    case TD.TypedD.lab{+k, +ks, +ek, +et, +eT}:
      p
    case TD.TypedD.mat{+q, +k, +ks, +h, +m, +P, +el, +ek, +ph, +pm, +et, +eT}:
      TD.TypedD.mat{q, k, ks, h, m, P, el, ek, typed_in(~R, ~got, ds, ds2, hd, G, h, Ev.Term.inst(P, Bk.Term.Lab{k}), ph), typed_in(~R, ~got, ds, ds2, hd, G, m, Bk.Term.All{q, Bk.Term.Enu{Th.Names.erase(ks, k)}, P}, pm), et, eT}
    case TD.TypedD.efq{+q, +P, +el, +et, +eT}:
      p
    case TD.TypedD.eql{+a, +b, +A, +pA, +pa, +pb, +et, +eT}:
      TD.TypedD.eql{a, b, A, typed_in(~R, ~got, ds, ds2, hd, G, A, Th.Term.T1(), pA), typed_in(~R, ~got, ds, ds2, hd, G, a, A, pa), typed_in(~R, ~got, ds, ds2, hd, G, b, A, pb), et, eT}
    case TD.TypedD.rfl{+a, +b, +A, +c, +et, +eT}:
      TD.TypedD.rfl{a, b, A, convs_in(~R, ~got, ds, ds2, hd, a, b, c), et, eT}
    case TD.TypedD.rwt{+e, +P, +f, +a, +b, +A, +pe, +pP, +pt, +pf, +et}:
      TD.TypedD.rwt{e, P, f, a, b, A, typed_in(~R, ~got, ds, ds2, hd, G, e, Bk.Term.Eql{a, b, A}, pe), typed_in(~R, ~got, ds, ds2, hd, Con{Bk.Term.Eql{Th.Term.up(a), Bk.Term.Var{0n}, Th.Term.up(A)}, Con{A, G}}, P, Th.Term.T1(), pP), fits_in(~R, ~got, ds, ds2, hd, Ev.Term.inst(Ev.Term.inst(P, Th.Term.up(e)), b), T, pt), typed_in(~R, ~got, ds, ds2, hd, G, f, Ev.Term.inst(Ev.Term.inst(P, Bk.Term.Rfl{}), a), pf), et}
    case TD.TypedD.conv{+U, +p, +c}:
      TD.TypedD.conv{U, typed_in(~R, ~got, ds, ds2, hd, G, t, U, p), fits_in(~R, ~got, ds, ds2, hd, U, T, c)}
# A book with heads
# -----------------

def typed(+ds: List<&2, Bk.Def>, +ds2: List<&2, Bk.Def>, +hd: Heads(ds, ds2), -G: List<&2, Bk.Term>, -t: Bk.Term, -T: Bk.Term, p: TD.TypedD<ds, G, t, T>) -> TD.TypedD<ds2, G, t, T>:
  typed_in(~Heads, ~got, ds, ds2, hd, G, t, T, p)
