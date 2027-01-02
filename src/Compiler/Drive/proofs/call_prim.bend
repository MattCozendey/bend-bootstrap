# Calls: the call of a primitive in K
# ===================================
#
# A def that Prims takes for the primitive p has the body of p. So all its arguments
# are live, and K gives for its call what Eval gives (one, two, three).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Naive/spec.bend as Sp
import ../../Naive/proofs/kit.bend as K
import ../../Naive/proofs/pick.bend as P
import ../../Naive/proofs/nodes.bend as N
import ../../Naive/proofs/ghost.bend as Gh
import ../../Naive/proofs/sigs.bend as Sg
import ../../Naive/proofs/state.bend as S
import ../../Naive/proofs/bytes.bend as By
import ../../Naive/proofs/turn.bend as Tn
import ../../Naive/proofs/calls.bend as Ca
import ../../Prims/impl.bend as Pm
import ../../Prims/spec.bend as Ps
import ../../Prims/proofs/call.bend as Pc
import ../../Prims/proofs/good.bend as G
import ../../Prims/proofs/sound.bend as So
import ../../Prims/proofs/laws.bend as Pl
import ../../Prims/proofs/rn_name.bend as Rn
import ../../Prims/proofs/rn_term.bend as Rt
import ../../Prims/proofs/rn_eval.bend as Re
import ../../Naive/proofs/arity.bend as Ar
import ../../Build/impl.bend as Bd
import ../../Build/proofs/prims.bend as Bp
import ../../Build/proofs/whole.bend as Bw
import ../../Code/proofs/whole.bend as W
import ../../Code/proofs/kinds.bend as Kc
import ../../Code/proofs/book.bend as Bo
import ../../Face/impl.bend as Fc
import ./den.bend as D
import ./call_on.bend as O
import ./call_num.bend as Nu
import ./whole_prim.bend as Wp
import ../../../Shared/proofs/split.bend as Sz
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/f32.bend as Zf32
import ../../Prims/proofs/terms.bend as Te
import ../../Naive/proofs/terms.bend as Te2
import ./terms.bend as Te3

# From Eval to K
# --------------

def q1.whole(t: Bk.Term, +h: Nu.Dat(t)) -> Wp.Whole(Sp.Val.of(t)):
  match t:
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Tup{Bk.Quan.Q1{}, +a, +b}:
      %Equal.sym(Cd.Val, W.Val.all(Sp.Val.of(a)), Sp.Val.of(a), q1.whole(a, K1.and.l(Nu.is_q1(a), Nu.is_q1(b), h))) : {Cd.Val.tup{Bk.Quan.Q1{}, _, W.Val.all(Sp.Val.of(b))} == Cd.Val.tup{Bk.Quan.Q1{}, Sp.Val.of(a), Sp.Val.of(b)} : Cd.Val}
      %Equal.sym(Cd.Val, W.Val.all(Sp.Val.of(b)), Sp.Val.of(b), q1.whole(b, K1.and.r(Nu.is_q1(a), Nu.is_q1(b), h))) : {Cd.Val.tup{Bk.Quan.Q1{}, Sp.Val.of(a), _} == Cd.Val.tup{Bk.Quan.Q1{}, Sp.Val.of(a), Sp.Val.of(b)} : Cd.Val}
      {==}
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, _}:
      K1.ff(Wp.Whole(Sp.Val.of(t)), h)
    case Bk.Term.Tup{Bk.Quan.Q2{}, _, _}:
      K1.ff(Wp.Whole(Sp.Val.of(t)), h)
    case Bk.Term.Var{_}:
      K1.ff(Wp.Whole(Sp.Val.of(t)), h)
    case Bk.Term.Ref{_}:
      K1.ff(Wp.Whole(Sp.Val.of(t)), h)
    case Bk.Term.Ann{_, _}:
      K1.ff(Wp.Whole(Sp.Val.of(t)), h)
    case Bk.Term.Let{_, _, _}:
      K1.ff(Wp.Whole(Sp.Val.of(t)), h)
    case Bk.Term.Typ{_}:
      K1.ff(Wp.Whole(Sp.Val.of(t)), h)
    case Bk.Term.Min{_, _}:
      K1.ff(Wp.Whole(Sp.Val.of(t)), h)
    case Bk.Term.All{_, _, _}:
      K1.ff(Wp.Whole(Sp.Val.of(t)), h)
    case Bk.Term.Lam{_, _}:
      K1.ff(Wp.Whole(Sp.Val.of(t)), h)
    case Bk.Term.App{_, _, _}:
      K1.ff(Wp.Whole(Sp.Val.of(t)), h)
    case Bk.Term.Sig{_, _, _}:
      K1.ff(Wp.Whole(Sp.Val.of(t)), h)
    case Bk.Term.Prj{_}:
      K1.ff(Wp.Whole(Sp.Val.of(t)), h)
    case Bk.Term.Enu{_}:
      K1.ff(Wp.Whole(Sp.Val.of(t)), h)
    case Bk.Term.Mat{_, _, _}:
      K1.ff(Wp.Whole(Sp.Val.of(t)), h)
    case Bk.Term.Efq{}:
      K1.ff(Wp.Whole(Sp.Val.of(t)), h)
    case Bk.Term.Eql{_, _, _}:
      K1.ff(Wp.Whole(Sp.Val.of(t)), h)
    case Bk.Term.Rwt{_, _, _}:
      K1.ff(Wp.Whole(Sp.Val.of(t)), h)

def is.q1(xs: List<&2, El.Arg>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{El.Arg{_, x}, rest}:
      Nu.is_q1(x) && is.q1(rest)

def args.isd(xs: List<&2, El.Arg>, +h: K1.Yes(is.q1(xs))) -> K1.Yes(Ca.is.data(xs)):
  match xs:
    case Nil{}:
      {==}
    case Con{El.Arg{_, +x}, +rest}:
      %Equal.sym(Bool, By.isd(x), True{}, Nu.dat.isd(x, K1.and.l(Nu.is_q1(x), is.q1(rest), h))) : K1.Yes(_ && Ca.is.data(rest))
      args.isd(rest, K1.and.r(Nu.is_q1(x), is.q1(rest), h))

def args.whole(xs: List<&2, El.Arg>, +h: K1.Yes(is.q1(xs))) -> Wp.Whole(Ca.dl(xs)):
  match xs:
    case Nil{}:
      {==}
    case Con{El.Arg{+q, +x}, +rest}:
      Wp.con.whole(Te3.lab.quan(q), Cd.Val.con{Sp.Val.of(x), Ca.dl(rest)}, {==},
        Wp.con.whole(Sp.Val.of(x), Ca.dl(rest), q1.whole(x, K1.and.l(Nu.is_q1(x), is.q1(rest), h)), args.whole(rest, K1.and.r(Nu.is_q1(x), is.q1(rest), h))))

def args.wf(xs: List<&2, El.Arg>, -kd: List<&2, Cd.Def>) -> Kc.Wf(Ca.dl(xs), kd, Kc.Shape.one{Kc.Sort.list{}}):
  match xs:
    case Nil{}:
      Unit{}
    case Con{El.Arg{_, +x}, +rest}:
      (Unit{}, (Bo.data.wf(x, kd), args.wf(rest, kd)))

def find.df(ds: List<&2, Cd.Def>, +kd: List<&2, Cd.Def>, +k: List<&2, Word(8n)>, +d: Bool, +c: Cd.Code, p: Kc.Dfs(ds, kd), h: {Cd.Def.find(ds, k) == Some{Cd.Def.fun{k, d, c}} : Maybe<&2, Cd.Def>}) -> Kc.Kd(c, kd, [Kc.Sort.list{}], Kc.Sort.term{}):
  match ds:
    case Nil{}:
      K1.ff(Kc.Kd(c, kd, [Kc.Sort.list{}], Kc.Sort.term{}), (%h : {Bw.Maybe.is(None{}) == Bw.Maybe.is(_) : Bool}; {==}))
    case Con{+d0, +rest}:
      (p0, pr) = p
      Sz.bool(Sd.Name.is_eq(Cd.Def.name(d0), k), b => @h2: {Cd.Def.find.if(b, d0, u => Cd.Def.find(rest, k)) == Some{Cd.Def.fun{k, d, c}} : Maybe<&2, Cd.Def>} -> Kc.Kd(c, kd, [Kc.Sort.list{}], Kc.Sort.term{}), h2 => (%h2 : Kc.Df(Bw.Maybe.get(_, d0), kd); p0), h2 => find.df(rest, kd, k, d, c, pr, h2))(h)

def end.on(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +xs: Cd.Val, +r: Cd.Val, +kf: List<&2, Cd.Frame>, +hb: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, +ht: K1.Yes(Nv.Term.is_fun(v)), +G: Nat,
  hx: Wp.Whole(xs), hr: Wp.Whole(r), wx: Kc.Wf(xs, Nv.Book.code(ds), Kc.Shape.one{Kc.Sort.list{}}),
  h: Tn.To(ds, Nil{}, Cd.Step.call(Te2.find.code(ds, k), xs, Nil{}), r, G)) -> O.Gets(Bw.Book.made(ds), Cd.Step.call(Bw.find.made2(ds, k), xs, kf), r, kf):
  (+w, (+j, ej), _) = h
  +t7 = Nv.Sigs.of(ds)
  -t6: Cd.Step = Cd.Step.done{r}
  +t4 = Nv.Term.is_dead_fun(v)
  +kd = Nv.Book.code(ds)
  +c = Gh.dcode(t7, k, v)
  +t5 = Cd.Code.whole(c)
  +t1: Cd.Step = Cd.Step.next{Cd.State{c, P.en1(xs), Nil{}}}
  +ff = {Sg.find.fun(ds, k, v, hb, ht) : {Cd.Def.find(kd, k) == Some{Cd.Def.fun{k, t4, c}} : Maybe<&2, Cd.Def>}}
  +e0 = {K.run.of(j, kd, t1, t6, w,
    (%ff : {K.path(j, kd, Cd.Step.call(_, xs, Nil{})) == K.At{t6, w} : K.At}; ej : {K.path(j, kd, t1) == K.At{t6, w} : K.At})) : {Cd.State.run(j, kd, t1) == t6 : Cd.Step}}
  Sz.bool(Bw.Book.found(ds), fd => O.Gets(Bw.code.of(ds, fd), Cd.Step.call(Cd.Def.find(Bw.code.of(ds, fd), k), xs, kf), r, kf), (+kd2 = Nv.Book.code(ds); +t2 = W.Defs.whole(kd2); -t3 = Cd.State.run(j, t2, Cd.Step.next{Cd.State{t5, Cd.Val.con{W.Val.all(xs), Cd.Val.nil{}}, Nil{}}}); %Equal.sym(List<&2, Cd.Def>, Bw.Defs.code(ds, True{}, t7), t2, Bw.code.whole(ds, t7)) : O.Gets(_, Cd.Step.call(Cd.Def.find(_, k), xs, kf), r, kf); +ff2 = {Equal.trans(Maybe<&2, Cd.Def>, Cd.Def.find(t2, k), Wp.Def.may(Cd.Def.find(kd2, k)), Some{Cd.Def.fun{k, t4, t5}}, Wp.find.whole(kd2, k), (%ff : {Wp.Def.may(Cd.Def.find(kd2, k)) == Wp.Def.may(_) : Maybe<&2, Cd.Def>}; {==})) : {Cd.Def.find(t2, k) == Some{Cd.Def.fun{k, t4, t5}} : Maybe<&2, Cd.Def>}}; %Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(t2, k), Some{Cd.Def.fun{k, t4, t5}}, ff2) : O.Gets(t2, Cd.Step.call(_, xs, kf), r, kf); +wp = {([Kc.Sort.list{}], Kc.Sort.term{}, (wx, Unit{}), find.df(kd2, kd2, k, t4, c, Bo.book.k(ds), ff), {==}) : Kc.Wp(t1, kd2)}; +ew = {Equal.trans(Cd.Step, Cd.State.run(j, t2, W.Step.whole(t1)), W.Step.whole(Cd.State.run(j, kd2, t1)), Cd.Step.done{W.Val.all(r)}, Wp.run.whole(j, kd2, t1, Bo.book.k(ds), wp), (%e0 : {W.Step.whole(Cd.State.run(j, kd2, t1)) == W.Step.whole(_) : Cd.Step}; {==})) : {t3 == Cd.Step.done{W.Val.all(r)} : Cd.Step}}; +ew2 = {(%hx : {Cd.State.run(j, t2, Cd.Step.next{Cd.State{t5, Cd.Val.con{_, Cd.Val.nil{}}, Nil{}}}) == t6 : Cd.Step}; (%hr : {t3 == Cd.Step.done{_} : Cd.Step}; ew)) : {Cd.State.run(j, t2, Cd.Step.next{Cd.State{t5, P.en1(xs), Nil{}}}) == t6 : Cd.Step}}; O.gets.on(j, t2, Cd.State{t5, P.en1(xs), Nil{}}, r, kf, ew2)), (+kd2 = Nv.Book.code(ds); %Equal.sym(List<&2, Cd.Def>, Bw.Defs.code(ds, False{}, t7), kd2, Bw.code.plain(ds, t7)) : O.Gets(_, Cd.Step.call(Cd.Def.find(_, k), xs, kf), r, kf); %Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(kd2, k), Some{Cd.Def.fun{k, t4, c}}, ff) : O.Gets(kd2, Cd.Step.call(_, xs, kf), r, kf); O.gets.on(j, kd2, Cd.State{c, P.en1(xs), Nil{}}, r, kf, e0)))

def gives.run(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +q: Bk.Quan, +a: Bk.Term, +xs: List<&2, El.Arg>, +u: Bk.Term, +kf: List<&2, Cd.Frame>, +hb: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, +ht: K1.Yes(Nv.Term.is_fun(v)),
  hc: S.Few(Ca.len(xs), v), +hx: K1.Yes(is.q1(Con{El.Arg{q, a}, xs})), +du: Nu.Dat(u), h: Ps.Gives(ds, k, Con{El.Arg{q, a}, xs}, u)) -> O.Gets(Bw.Book.made(ds), Cd.Step.call(Bw.find.made2(ds, k), Ca.dl(Con{El.Arg{q, a}, xs}), kf), Sp.Val.of(u), kf):
  (+m, r) = h
  +t2 = Ca.dl(Con{El.Arg{q, a}, xs})
  +t1 = El.Term.spine(Con{El.Arg{q, a}, xs}, Bk.Term.Ref{k})
  end.on(ds, k, v, t2, Sp.Val.of(u), kf, hb, ht, Pg.Program.largest.go(m, ds, t1),
    args.whole(Con{El.Arg{q, a}, xs}, hx), q1.whole(u, du), args.wf(Con{El.Arg{q, a}, xs}, Nv.Book.code(ds)),
    (+s = Cd.Step.call(Te2.find.code(ds, k), t2, Nil{}); Ca.def.data.of(ds, Nil{}, s, u, Nu.dat.isd(u, du), Pg.Program.largest.go(m, ds, t1), Tn.mid(ds, Nil{}, s, t1, Ca.def.at(ds, Nil{}, k, v, (hb, ht), t2, t1, Ca.len(xs), hc, {\{Tuple: v2 => \{Tuple: +ws => \{Tuple: e => \{Tuple: \{Tuple: +g => \{Tuple: hf => \{Tuple: gw => \{Tuple: gv => gt => hr => (+sg = Nv.Sigs.of(ds); +d = Cd.Quan.is_dead(q); Ca.ag(xs, ds, k, q, g, Gh.G.nil{}, ws, hr, (hf, gw, {==}), t2, (%Equal.sym(Cd.Val, t2, N.ar(d, v2, ws), e) : {N.ar(d, Gh.val(sg, g), ws) == _ : Cd.Val}; %gv : {N.ar(d, Gh.val(sg, g), ws) == N.ar(d, _, ws) : Cd.Val}; {==}), t1, Equal.cong(Bk.Term, Bk.Term, z => El.Term.spine(xs, Bk.Term.App{q, Bk.Term.Ref{k}, z}), Gh.tm(g), a, gt), Ca.len(xs), K1.add.zero(Ca.len(xs)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @+h2: Ca.Args(ds, Con{El.Arg{q, a}, xs}, t2) -> Ca.AG(ds, k, t2, t1, Ca.len(xs))}(Ca.data.args(Con{El.Arg{q, a}, xs}, ds, args.isd(Con{El.Arg{q, a}, xs}, hx)))), m, u, Tn.vl(ds, Sp.Val.of(u), u, Tn.data(ds, u, Nu.dat.isd(u, du))), r))))

# what Eval gives for the call of k on data, K gives to any frames
def gives.on(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +x: El.Arg, +xs: List<&2, El.Arg>, +u: Bk.Term, +kf: List<&2, Cd.Frame>, +hb: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, +ht: K1.Yes(Nv.Term.is_fun(v)),
  hc: S.Few(Ca.len(xs), v), +hx: K1.Yes(is.q1(Con{x, xs})), +du: Nu.Dat(u), h: Ps.Gives(ds, k, Con{x, xs}, u)) -> O.Gets(Bw.Book.made(ds), Cd.Step.call(Bw.find.made2(ds, k), Ca.dl(Con{x, xs}), kf), Sp.Val.of(u), kf):
  match x:
    case El.Arg{+q, +a}:
      gives.run(ds, k, v, q, a, xs, u, kf, hb, ht, hc, hx, du, h)

# Through a swap
# --------------
#
# Prims reads the def k through the swap So.R(k): the body of k is the swap of
# the body of its primitive. What the code of a def looks at is its shape, which
# a swap keeps.

def arity.ren(+r: Pm.Ren, t: Bk.Term) -> {Nv.Term.arity(Pm.Term.ren(r, t)) == Nv.Term.arity(t) : Maybe<&2, Nat>}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, +T}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, +A, +B}:
      {==}
    case Bk.Term.Lam{_, +f}:
      %Equal.sym(Maybe<&2, Nat>, Nv.Term.arity(Pm.Term.ren(r, f)), Nv.Term.arity(f), arity.ren(r, f)) : {Nv.Arity.lam(_) == Nv.Arity.lam(Nv.Term.arity(f)) : Maybe<&2, Nat>}
      {==}
    case Bk.Term.App{_, +f, +x}:
      match x:
        case Bk.Term.Var{_}:
          %Equal.sym(Maybe<&2, Nat>, Nv.Term.arity(Pm.Term.ren(r, f)), Nv.Term.arity(f), arity.ren(r, f)) : {Nv.Arity.app(_) == Nv.Arity.app(Nv.Term.arity(f)) : Maybe<&2, Nat>}
          {==}
        case Bk.Term.Ref{_}:
          {==}
        case Bk.Term.Ann{_, +T2}:
          {==}
        case Bk.Term.Let{_, _, _}:
          {==}
        case Bk.Term.Typ{_}:
          {==}
        case Bk.Term.Min{_, _}:
          {==}
        case Bk.Term.All{_, +A2, +B2}:
          {==}
        case Bk.Term.Lam{_, _}:
          {==}
        case Bk.Term.App{_, _, _}:
          {==}
        case Bk.Term.Sig{_, +A2, +B2}:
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
        case Bk.Term.Eql{_, _, +T2}:
          {==}
        case Bk.Term.Rfl{}:
          {==}
        case Bk.Term.Rwt{_, +P2, _}:
          {==}
    case Bk.Term.Sig{_, +A, +B}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{+h}:
      %Equal.sym(Maybe<&2, Nat>, Nv.Term.arity(Pm.Term.ren(r, h)), Nv.Term.arity(h), arity.ren(r, h)) : {Nv.Arity.prj(_) == Nv.Arity.prj(Nv.Term.arity(h)) : Maybe<&2, Nat>}
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, +h, +m}:
      -t1 = Nv.Arity.mat(Nv.Term.arity(h), Nv.Term.arity(m))
      %Equal.sym(Maybe<&2, Nat>, Nv.Term.arity(Pm.Term.ren(r, h)), Nv.Term.arity(h), arity.ren(r, h)) : {Nv.Arity.mat(_, Nv.Term.arity(Pm.Term.ren(r, m))) == t1 : Maybe<&2, Nat>}
      %Equal.sym(Maybe<&2, Nat>, Nv.Term.arity(Pm.Term.ren(r, m)), Nv.Term.arity(m), arity.ren(r, m)) : {Nv.Arity.mat(Nv.Term.arity(h), _) == t1 : Maybe<&2, Nat>}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, +T}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, +P, _}:
      {==}

def flags.ren(+r: Pm.Ren, t: Bk.Term) -> {Fc.Term.flags(Pm.Term.ren(r, t)) == Fc.Term.flags(t) : Maybe<&2, List<&2, Bool>>}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, +T}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, +A, +B}:
      {==}
    case Bk.Term.Lam{+q, +f}:
      %Equal.sym(Maybe<&2, List<&2, Bool>>, Fc.Term.flags(Pm.Term.ren(r, f)), Fc.Term.flags(f), flags.ren(r, f)) : {Fc.Flags.lam(Cd.Quan.is_dead(q), _) == Fc.Flags.lam(Cd.Quan.is_dead(q), Fc.Term.flags(f)) : Maybe<&2, List<&2, Bool>>}
      {==}
    case Bk.Term.App{_, +f, +x}:
      match x:
        case Bk.Term.Var{_}:
          %Equal.sym(Maybe<&2, List<&2, Bool>>, Fc.Term.flags(Pm.Term.ren(r, f)), Fc.Term.flags(f), flags.ren(r, f)) : {Fc.Flags.app(_) == Fc.Flags.app(Fc.Term.flags(f)) : Maybe<&2, List<&2, Bool>>}
          {==}
        case Bk.Term.Ref{_}:
          {==}
        case Bk.Term.Ann{_, +T2}:
          {==}
        case Bk.Term.Let{_, _, _}:
          {==}
        case Bk.Term.Typ{_}:
          {==}
        case Bk.Term.Min{_, _}:
          {==}
        case Bk.Term.All{_, +A2, +B2}:
          {==}
        case Bk.Term.Lam{_, _}:
          {==}
        case Bk.Term.App{_, _, _}:
          {==}
        case Bk.Term.Sig{_, +A2, +B2}:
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
        case Bk.Term.Eql{_, _, +T2}:
          {==}
        case Bk.Term.Rfl{}:
          {==}
        case Bk.Term.Rwt{_, +P2, _}:
          {==}
    case Bk.Term.Sig{_, +A, +B}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{+h}:
      %Equal.sym(Maybe<&2, List<&2, Bool>>, Fc.Term.flags(Pm.Term.ren(r, h)), Fc.Term.flags(h), flags.ren(r, h)) : {Fc.Flags.prj(_) == Fc.Flags.prj(Fc.Term.flags(h)) : Maybe<&2, List<&2, Bool>>}
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, +h, +m}:
      -t1 = Fc.Flags.mat(Fc.Term.flags(h), Fc.Term.flags(m))
      %Equal.sym(Maybe<&2, List<&2, Bool>>, Fc.Term.flags(Pm.Term.ren(r, h)), Fc.Term.flags(h), flags.ren(r, h)) : {Fc.Flags.mat(_, Fc.Term.flags(Pm.Term.ren(r, m))) == t1 : Maybe<&2, List<&2, Bool>>}
      %Equal.sym(Maybe<&2, List<&2, Bool>>, Fc.Term.flags(Pm.Term.ren(r, m)), Fc.Term.flags(m), flags.ren(r, m)) : {Fc.Flags.mat(Fc.Term.flags(h), _) == t1 : Maybe<&2, List<&2, Bool>>}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, +T}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, +P, _}:
      {==}

def dead.ren(+r: Pm.Ren, t: Bk.Term, n: Nat) -> {Nv.Term.dead_at(Pm.Term.ren(r, t), n) == Nv.Term.dead_at(t, n) : Bool}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, +T}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, +A, +B}:
      {==}
    case Bk.Term.Lam{_, +f}:
      match n:
        case 0n:
          {==}
        case 1n+m:
          dead.ren(r, f, m)
    case Bk.Term.App{_, +f, +x}:
      match x:
        case Bk.Term.Var{_}:
          dead.ren(r, f, 1n+n)
        case Bk.Term.Ref{_}:
          {==}
        case Bk.Term.Ann{_, +T2}:
          {==}
        case Bk.Term.Let{_, _, _}:
          {==}
        case Bk.Term.Typ{_}:
          {==}
        case Bk.Term.Min{_, _}:
          {==}
        case Bk.Term.All{_, +A2, +B2}:
          {==}
        case Bk.Term.Lam{_, _}:
          {==}
        case Bk.Term.App{_, _, _}:
          {==}
        case Bk.Term.Sig{_, +A2, +B2}:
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
        case Bk.Term.Eql{_, _, +T2}:
          {==}
        case Bk.Term.Rfl{}:
          {==}
        case Bk.Term.Rwt{_, +P2, _}:
          {==}
    case Bk.Term.Sig{_, +A, +B}:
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
    case Bk.Term.Eql{_, _, +T}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, +P, _}:
      {==}

def is_fun.ren(+r: Pm.Ren, +ok: Rn.Ok(r), t: Bk.Term) -> {Nv.Term.is_fun(Pm.Term.ren(r, t)) == Nv.Term.is_fun(t) : Bool}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, +T}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, +A, +B}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{+q, +f, +x}:
      match x:
        case Bk.Term.Var{+i2}:
          %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Pm.Term.ren(r, t), Rt.Env.ren(r, Nil{}), Rt.Args.ren(r, Nil{})), Rt.Mmt.ren(r, El.Eval.walk(t, Nil{}, Nil{})), Re.walk(r, ok, t, Nil{}, Nil{})) : {El.Eval.waits(_) == El.Eval.waits(El.Eval.walk(t, Nil{}, Nil{})) : Bool}
          Re.waits.ren(r, El.Eval.walk(t, Nil{}, Nil{}))
        case Bk.Term.Ref{_}:
          {==}
        case Bk.Term.Ann{_, +T2}:
          {==}
        case Bk.Term.Let{_, _, _}:
          {==}
        case Bk.Term.Typ{_}:
          {==}
        case Bk.Term.Min{_, _}:
          {==}
        case Bk.Term.All{_, +A2, +B2}:
          {==}
        case Bk.Term.Lam{_, _}:
          {==}
        case Bk.Term.App{_, _, _}:
          {==}
        case Bk.Term.Sig{_, +A2, +B2}:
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
        case Bk.Term.Eql{_, _, +T2}:
          {==}
        case Bk.Term.Rfl{}:
          {==}
        case Bk.Term.Rwt{_, +P2, _}:
          {==}
    case Bk.Term.Sig{_, +A, +B}:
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
    case Bk.Term.Eql{_, _, +T}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, +P, _}:
      {==}

# FACT: the arguments that a def takes are the same through a swap
def args.ren(+r: Pm.Ren, +ok: Rn.Ok(r), +v: Bk.Term) -> {Fc.Def.args(Nv.Term.is_fun(Pm.Term.ren(r, v)), Pm.Term.ren(r, v)) == Fc.Def.args(Nv.Term.is_fun(v), v) : List<&2, Bool>}:
  -t1 = Pm.Term.ren(r, v)
  %Equal.sym(Bool, Nv.Term.is_fun(t1), Nv.Term.is_fun(v), is_fun.ren(r, ok, v)) : {Fc.Def.args(_, t1) == Fc.Def.args(Nv.Term.is_fun(v), v) : List<&2, Bool>}
  Sz.bool(Nv.Term.is_fun(v), b => {Fc.Def.args(b, t1) == Fc.Def.args(b, v) : List<&2, Bool>}, (%Equal.sym(Bool, Nv.Term.dead_at(t1, 0n), Nv.Term.dead_at(v, 0n), dead.ren(r, v, 0n)) : {Fc.Flags.first(_, Fc.Term.flags(t1)) == Fc.Def.args(True{}, v) : List<&2, Bool>}; %Equal.sym(Maybe<&2, List<&2, Bool>>, Fc.Term.flags(t1), Fc.Term.flags(v), flags.ren(r, v)) : {Fc.Flags.first(Nv.Term.dead_at(v, 0n), _) == Fc.Def.args(True{}, v) : List<&2, Bool>}; {==}), {==})

def few.ren(+r: Pm.Ren, n: Nat, +v: Bk.Term, h: S.Few(n, v)) -> S.Few(n, Pm.Term.ren(r, v)):
  match n:
    case 0n:
      h
    case 1n+m:
      %Equal.sym(Maybe<&2, Nat>, Nv.Term.arity(Pm.Term.ren(r, v)), Nv.Term.arity(v), arity.ren(r, v)) : K1.Yes(Ar.few(_, 1n+m))
      h

# the def k has the swap of the body of p, through the swap of k
def Has(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -p: Pm.Prim) -> Data:
  K1.P2(Rn.Ok(So.R(k)), Sigma<&2, &2, List<&2, List<&2, Word(8n)>>, ns => {Gh.bod(El.Book.get(ds, k)) == Some{Pm.Term.ren(So.R(k), G.tm(p, Con{So.Vk(k), ns}))} : Maybe<Bk.Term>}>)

def has(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +p: Pm.Prim, h: Ps.Is(Bd.Defs.of(ds), k, p)) -> Has(ds, k, p):
  -t3 = Gh.bod(El.Book.get(ds, k))
  {\{Tuple: +ok => \{G.Good.mk: +ns => hb => _ => (-t2 = G.tm(p, Con{So.Vk(k), ns}); (ok, (ns, (+r = So.R(k); -t4 = Pc.bod(Rt.Mdef.ren(r, El.Book.get(ds, k))); -t1 = Rt.Mt.ren(r, Pc.bod(El.Book.get(ds, k))); +y = {Equal.trans(Maybe<Bk.Term>, t1, t4, Some{t2}, Equal.sym(Maybe<Bk.Term>, t4, t1, So.bod.ren(r, El.Book.get(ds, k))), (%Rt.get(r, ok, ds, k) : {Pc.bod(_) == Some{t2} : Maybe<Bk.Term>}; hb)) : {t1 == Some{t2} : Maybe<Bk.Term>}}; (%y : {t3 == Rt.Mt.ren(r, _) : Maybe<Bk.Term>}; %Equal.sym(Maybe<Bk.Term>, Rt.Mt.ren(r, t1), Pc.bod(El.Book.get(ds, k)), {\{None: {==}; \{Some: +t => (%Equal.sym(Bk.Term, Te.ren.ren(r, t), t, Rt.term.inv(r, ok, t)) : {Some{_} == Some{t} : Maybe<Bk.Term>}; {==}); \{}}} : @m3: Maybe<Bk.Term> -> {Rt.Mt.ren(r, Rt.Mt.ren(r, m3)) == m3 : Maybe<Bk.Term>}}(Pc.bod(El.Book.get(ds, k)))) : {t3 == _ : Maybe<Bk.Term>}; Equal.sym(Maybe<Bk.Term>, Pc.bod(El.Book.get(ds, k)), t3, {\{None: {==}; \{Some: \{Bk.Def: _ => _ => _ => _ => {==}; \{}}; \{}}} : @m2: Maybe<Bk.Def> -> {Pc.bod(m2) == Gh.bod(m2) : Maybe<Bk.Term>}}(El.Book.get(ds, k)))))))); \{}}; \{}} : @h2: K1.P2(Rn.Ok(So.R(k)), G.Good<So.V(k, ds), p, So.Vk(k)>) -> Has(ds, k, p)}(So.at.both(Bp.Defs.whole(ds), ds, Bp.whole.holds(ds), k, p, Bp.is.whole(ds, k, p, h)))

def prim.has(+p: Pm.Prim, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +x: El.Arg, +xs: List<&2, El.Arg>, +u: Bk.Term, +kf: List<&2, Cd.Frame>, h: Has(ds, k, p), hf: @+ns: List<&2, List<&2, Word(8n)>> -> K1.Yes(Nv.Term.is_fun(G.tm(p, ns))),
  hw: @+ns: List<&2, List<&2, Word(8n)>> -> S.Few(Ca.len(xs), G.tm(p, ns)), +hx: K1.Yes(is.q1(Con{x, xs})), +du: Nu.Dat(u), g: Ps.Gives(ds, k, Con{x, xs}, u)) -> O.Gets(Bw.Book.made(ds), Cd.Step.call(Bw.find.made2(ds, k), Ca.dl(Con{x, xs}), kf), Sp.Val.of(u), kf):
  (+ok, e) = h
  (+ns, hb) = e
  +t1 = G.tm(p, Con{So.Vk(k), ns})
  +r = So.R(k)
  gives.on(ds, k, Pm.Term.ren(r, t1), x, xs, u, kf, hb, (%hf(Con{So.Vk(k), ns}) : {Nv.Term.is_fun(Pm.Term.ren(r, t1)) == _ : Bool}; is_fun.ren(r, ok, t1)),
    few.ren(r, Ca.len(xs), t1, hw(Con{So.Vk(k), ns})), hx, du, g)

# K gives r for the call of k on the live arguments xs
def Calls(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +xs: Cd.Val, +r: Cd.Val) -> Data:
  O.Gets(Bw.Book.made(ds), Cd.Step.call(Bw.find.made2(ds, k), xs, kf), r, kf)

# a live argument
def li(x: Cd.Val, r: Cd.Val) -> Cd.Val:
  N.ar(False{}, x, r)

def nil() -> Cd.Val:
  Cd.Val.nil{}

def on(a: Bk.Term) -> El.Arg:
  El.Arg{Bk.Quan.Q1{}, a}

def dat.and(-a: Bk.Term, -r: List<&2, El.Arg>, h: Nu.Dat(a), g: K1.Yes(is.q1(r))) -> K1.Yes(is.q1(Con{on(a), r})):
  %Equal.sym(Bool, Nu.is_q1(a), True{}, h) : K1.Yes(_ && is.q1(r))
  g

def one(+p: Pm.Prim, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, h: Ps.Is(Bd.Defs.of(ds), k, p), hf: @+ns: List<&2, List<&2, Word(8n)>> -> K1.Yes(Nv.Term.is_fun(G.tm(p, ns))),
  +a: Bk.Term, +u: Bk.Term, +x: Cd.Val, +r: Cd.Val, ea: {Sp.Val.of(a) == x : Cd.Val}, er: {Sp.Val.of(u) == r : Cd.Val}, da: Nu.Dat(a), du: Nu.Dat(u), g: Ps.Gives(ds, k, [on(a)], u)) -> Calls(ds, k, kf, li(x, nil()), r):
  %ea : Calls(ds, k, kf, li(_, nil()), r)
  %er : Calls(ds, k, kf, li(Sp.Val.of(a), nil()), _)
  prim.has(p, ds, k, on(a), Nil{}, u, kf, has(ds, k, p, h), hf, ns => {==}, dat.and(a, Nil{}, da, {==}), du, g)

def two(+p: Pm.Prim, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, h: Ps.Is(Bd.Defs.of(ds), k, p), hf: @+ns: List<&2, List<&2, Word(8n)>> -> K1.Yes(Nv.Term.is_fun(G.tm(p, ns))), hw: @+ns: List<&2, List<&2, Word(8n)>> -> S.Few(1n, G.tm(p, ns)),
  +a: Bk.Term, +b: Bk.Term, +u: Bk.Term, +x: Cd.Val, +y: Cd.Val, +r: Cd.Val, ea: {Sp.Val.of(a) == x : Cd.Val}, eb: {Sp.Val.of(b) == y : Cd.Val}, er: {Sp.Val.of(u) == r : Cd.Val}, da: Nu.Dat(a), db: Nu.Dat(b), du: Nu.Dat(u), g: Ps.Gives(ds, k, [on(a), on(b)], u)) ->
  Calls(ds, k, kf, li(x, li(y, nil())), r):
  %ea : Calls(ds, k, kf, li(_, li(y, nil())), r)
  %eb : Calls(ds, k, kf, li(Sp.Val.of(a), li(_, nil())), r)
  %er : Calls(ds, k, kf, li(Sp.Val.of(a), li(Sp.Val.of(b), nil())), _)
  prim.has(p, ds, k, on(a), [on(b)], u, kf, has(ds, k, p, h), hf, hw, dat.and(a, [on(b)], da, dat.and(b, Nil{}, db, {==})), du, g)

def three(+p: Pm.Prim, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, h: Ps.Is(Bd.Defs.of(ds), k, p), hf: @+ns: List<&2, List<&2, Word(8n)>> -> K1.Yes(Nv.Term.is_fun(G.tm(p, ns))), hw: @+ns: List<&2, List<&2, Word(8n)>> -> S.Few(2n, G.tm(p, ns)),
  +a: Bk.Term, +b: Bk.Term, +c: Bk.Term, +u: Bk.Term, +x: Cd.Val, +y: Cd.Val, +z: Cd.Val, +r: Cd.Val, ea: {Sp.Val.of(a) == x : Cd.Val}, eb: {Sp.Val.of(b) == y : Cd.Val}, ec: {Sp.Val.of(c) == z : Cd.Val}, er: {Sp.Val.of(u) == r : Cd.Val},
  da: Nu.Dat(a), db: Nu.Dat(b), dc: Nu.Dat(c), du: Nu.Dat(u), g: Ps.Gives(ds, k, [on(a), on(b), on(c)], u)) -> Calls(ds, k, kf, li(x, li(y, li(z, nil()))), r):
  %ea : Calls(ds, k, kf, li(_, li(y, li(z, nil()))), r)
  %eb : Calls(ds, k, kf, li(Sp.Val.of(a), li(_, li(z, nil()))), r)
  %ec : Calls(ds, k, kf, li(Sp.Val.of(a), li(Sp.Val.of(b), li(_, nil()))), r)
  %er : Calls(ds, k, kf, li(Sp.Val.of(a), li(Sp.Val.of(b), li(Sp.Val.of(c), nil()))), _)
  prim.has(p, ds, k, on(a), [on(b), on(c)], u, kf, has(ds, k, p, h), hf, hw, dat.and(a, [on(b), on(c)], da, dat.and(b, [on(c)], db, dat.and(c, Nil{}, dc, {==}))), du, g)
# The primitives
# --------------


def k.word_adc(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.word_adc{}), +n: Nat, +v: Word(n), +w: Word(n), +f: Bool, +c: Bool) -> Calls(ds, k, kf, li(D.K.nat(n), li(D.K.word(n, v), li(D.K.word(n, w), li(D.K.bool(f), li(D.K.ctor(Pm.Name.adc(), Cd.Val.nil{}), li(D.K.bool(c), nil())))))), D.K.word(n, Word.adc(n, v, w, f, c))):
  -t11 = Sp.Val.of(Ps.T.adc())
  +t10 = Ps.T.word(n, v)
  +t9 = on(Ps.T.bool(f))
  -t8 = Sp.Val.of(Ps.T.bool(f))
  +t7 = on(Ps.T.adc())
  +t6 = on(Ps.T.bool(c))
  +t5 = Ps.T.word(n, w)
  -t4 = Sp.Val.of(t10)
  -t3 = Sp.Val.of(Ps.T.nat(n))
  -t2 = D.K.word(n, Word.adc(n, v, w, f, c))
  -t1 = li(D.K.ctor(Pm.Name.adc(), Cd.Val.nil{}), li(D.K.bool(c), nil()))
  %Nu.val.nat(n) : Calls(ds, k, kf, li(_, li(D.K.word(n, v), li(D.K.word(n, w), li(D.K.bool(f), t1)))), t2)
  %Nu.val.word(n, v) : Calls(ds, k, kf, li(t3, li(_, li(D.K.word(n, w), li(D.K.bool(f), t1)))), t2)
  %Nu.val.word(n, w) : Calls(ds, k, kf, li(t3, li(t4, li(_, li(D.K.bool(f), t1)))), t2)
  %Nu.val.bool(f) : Calls(ds, k, kf, li(t3, li(t4, li(Sp.Val.of(t5), li(_, t1)))), t2)
  %{{==} : {t11 == D.K.ctor(Pm.Name.adc(), Cd.Val.nil{}) : Cd.Val}} : Calls(ds, k, kf, li(t3, li(t4, li(Sp.Val.of(t5), li(t8, li(_, li(D.K.bool(c), nil())))))), t2)
  %Nu.val.bool(c) : Calls(ds, k, kf, li(t3, li(t4, li(Sp.Val.of(t5), li(t8, li(t11, li(_, nil())))))), t2)
  %Nu.val.word(n, Word.adc(n, v, w, f, c)) : Calls(ds, k, kf, li(t3, li(t4, li(Sp.Val.of(t5), li(t8, li(t11, li(Sp.Val.of(Ps.T.bool(c)), nil())))))), _)
  prim.has(Pm.Prim.word_adc{}, ds, k, on(Ps.T.nat(n)), [on(t10), on(t5), t9, t7, t6], Ps.T.word(n, Word.adc(n, v, w, f, c)), kf, has(ds, k, Pm.Prim.word_adc{}, h), ns => {==}, ns => {==}, dat.and(Ps.T.nat(n), [on(t10), on(t5), t9, t7, t6], Nu.dat.nat(n), dat.and(t10, [on(t5), t9, t7, t6], Nu.dat.word(n, v), dat.and(t5, [t9, t7, t6], Nu.dat.word(n, w), dat.and(Ps.T.bool(f), [t7, t6], Nu.dat.bool(f), dat.and(Ps.T.adc(), [t6], {==}, dat.and(Ps.T.bool(c), Nil{}, Nu.dat.bool(c), {==})))))), Nu.dat.word(n, Word.adc(n, v, w, f, c)), Ps.word_adc(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.word_adc{}, h), n, v, w, f, c))

def k.word_mul_go(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.word_mul_go{}), +n: Nat, +m: Nat, +v: Word(m), +w: Word(n), +c: Word(n)) -> Calls(ds, k, kf, li(D.K.nat(n), li(D.K.nat(m), li(D.K.word(m, v), li(D.K.word(n, w), li(D.K.word(n, c), nil()))))), D.K.word(n, Word.mul.go(n, m, v, w, c))):
  -t7 = Sp.Val.of(Ps.T.nat(m))
  +t6 = Ps.T.word(n, c)
  +t5 = Ps.T.word(n, w)
  +t4 = Ps.T.word(m, v)
  -t3 = Sp.Val.of(Ps.T.nat(n))
  -t2 = li(D.K.word(n, w), li(D.K.word(n, c), nil()))
  -t1 = D.K.word(n, Word.mul.go(n, m, v, w, c))
  %Nu.val.nat(n) : Calls(ds, k, kf, li(_, li(D.K.nat(m), li(D.K.word(m, v), t2))), t1)
  %Nu.val.nat(m) : Calls(ds, k, kf, li(t3, li(_, li(D.K.word(m, v), t2))), t1)
  %Nu.val.word(m, v) : Calls(ds, k, kf, li(t3, li(t7, li(_, t2))), t1)
  %Nu.val.word(n, w) : Calls(ds, k, kf, li(t3, li(t7, li(Sp.Val.of(t4), li(_, li(D.K.word(n, c), nil()))))), t1)
  %Nu.val.word(n, c) : Calls(ds, k, kf, li(t3, li(t7, li(Sp.Val.of(t4), li(Sp.Val.of(t5), li(_, nil()))))), t1)
  %Nu.val.word(n, Word.mul.go(n, m, v, w, c)) : Calls(ds, k, kf, li(t3, li(t7, li(Sp.Val.of(t4), li(Sp.Val.of(t5), li(Sp.Val.of(t6), nil()))))), _)
  prim.has(Pm.Prim.word_mul_go{}, ds, k, on(Ps.T.nat(n)), [on(Ps.T.nat(m)), on(t4), on(t5), on(t6)], Ps.T.word(n, Word.mul.go(n, m, v, w, c)), kf, has(ds, k, Pm.Prim.word_mul_go{}, h), ns => {==}, ns => {==}, dat.and(Ps.T.nat(n), [on(Ps.T.nat(m)), on(t4), on(t5), on(t6)], Nu.dat.nat(n), dat.and(Ps.T.nat(m), [on(t4), on(t5), on(t6)], Nu.dat.nat(m), dat.and(t4, [on(t5), on(t6)], Nu.dat.word(m, v), dat.and(t5, [on(t6)], Nu.dat.word(n, w), dat.and(t6, Nil{}, Nu.dat.word(n, c), {==}))))), Nu.dat.word(n, Word.mul.go(n, m, v, w, c)), Ps.word_mul_go(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.word_mul_go{}, h), n, m, v, w, c))

def k.nat_divmod_go(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_divmod_go{}), +a: Nat, +b: Nat) -> Calls(ds, k, kf, li(D.K.nat(a), li(D.K.nat(b), li(D.K.nat(0n), li(D.K.nat(0n), nil())))), Nu.of.nat(a, b)):
  -t6 = Nu.of.nat(a, b)
  -t5 = Sp.Val.of(Ps.T.nat(b))
  -t4 = li(D.K.nat(0n), nil())
  -t3 = Sp.Val.of(Ps.T.nat(0n))
  -t2 = Sp.Val.of(Ps.T.nat(a))
  +t1 = on(Ps.T.nat(0n))
  %Nu.val.nat(a) : Calls(ds, k, kf, li(_, li(D.K.nat(b), li(D.K.nat(0n), t4))), t6)
  %Nu.val.nat(b) : Calls(ds, k, kf, li(t2, li(_, li(D.K.nat(0n), t4))), t6)
  %Nu.val.nat(0n) : Calls(ds, k, kf, li(t2, li(t5, li(_, t4))), t6)
  %Nu.val.nat(0n) : Calls(ds, k, kf, li(t2, li(t5, li(t3, li(_, nil())))), t6)
  %Nu.val.both(Nat.div(a, 1n+b), Nat.mod(a, 1n+b)) : Calls(ds, k, kf, li(t2, li(t5, li(t3, li(t3, nil())))), _)
  prim.has(Pm.Prim.nat_divmod_go{}, ds, k, on(Ps.T.nat(a)), [on(Ps.T.nat(b)), t1, t1], Ps.T.both(Ps.T.nat(Nat.div(a, 1n+b)), Ps.T.nat(Nat.mod(a, 1n+b))), kf, has(ds, k, Pm.Prim.nat_divmod_go{}, h), ns => {==}, ns => {==}, dat.and(Ps.T.nat(a), [on(Ps.T.nat(b)), t1, t1], Nu.dat.nat(a), dat.and(Ps.T.nat(b), [t1, t1], Nu.dat.nat(b), dat.and(Ps.T.nat(0n), [t1], Nu.dat.nat(0n), dat.and(Ps.T.nat(0n), Nil{}, Nu.dat.nat(0n), {==})))), Nu.dat.both(Nat.div(a, 1n+b), Nat.mod(a, 1n+b)), Ps.nat_divmod_go(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.nat_divmod_go{}, h), a, b))

def k.byte_to_u32(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.byte_to_u32{}), +a: Word(8n)) -> Calls(ds, k, kf, li(D.K.word(8n, a), nil()), D.K.u32(Sd.Byte.to_u32(a))):
  one(Pm.Prim.byte_to_u32{}, ds, k, kf, h, ns => {==}, Ps.T.byte(a), Ps.T.u32(Sd.Byte.to_u32(a)), D.K.word(8n, a), D.K.u32(Sd.Byte.to_u32(a)), Nu.val.word(8n, a), Nu.val.u32(Sd.Byte.to_u32(a)), Nu.dat.word(8n, a), Nu.dat.u32(Sd.Byte.to_u32(a)), Ps.byte_to_u32(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.byte_to_u32{}, h), Bk.Quan.Q1{}, {==}, a))

def k.byte_from_u32(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.byte_from_u32{}), +a: U32) -> Calls(ds, k, kf, li(D.K.u32(a), nil()), D.K.word(8n, Sd.Byte.from_u32(a))):
  one(Pm.Prim.byte_from_u32{}, ds, k, kf, h, ns => {==}, Ps.T.u32(a), Ps.T.byte(Sd.Byte.from_u32(a)), D.K.u32(a), D.K.word(8n, Sd.Byte.from_u32(a)), Nu.val.u32(a), Nu.val.word(8n, Sd.Byte.from_u32(a)), Nu.dat.u32(a), Nu.dat.word(8n, Sd.Byte.from_u32(a)), Ps.byte_from_u32(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.byte_from_u32{}, h), Bk.Quan.Q1{}, {==}, a))

def k.u32_from_nat(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_from_nat{}), +a: Nat) -> Calls(ds, k, kf, li(D.K.nat(a), nil()), D.K.u32(U32.from_nat(a))):
  one(Pm.Prim.u32_from_nat{}, ds, k, kf, h, ns => {==}, Ps.T.nat(a), Ps.T.u32(U32.from_nat(a)), D.K.nat(a), D.K.u32(U32.from_nat(a)), Nu.val.nat(a), Nu.val.u32(U32.from_nat(a)), Nu.dat.nat(a), Nu.dat.u32(U32.from_nat(a)), Ps.u32_from_nat(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.u32_from_nat{}, h), Bk.Quan.Q1{}, {==}, a))

def k.u32_log2(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_log2{}), +a: U32) -> Calls(ds, k, kf, li(D.K.u32(a), nil()), D.K.nat(U32.log2(a))):
  one(Pm.Prim.u32_log2{}, ds, k, kf, h, ns => {==}, Ps.T.u32(a), Ps.T.nat(U32.log2(a)), D.K.u32(a), D.K.nat(U32.log2(a)), Nu.val.u32(a), Nu.val.nat(U32.log2(a)), Nu.dat.u32(a), Nu.dat.nat(U32.log2(a)), Ps.u32_log2(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.u32_log2{}, h), Bk.Quan.Q1{}, {==}, a))

def k.u32_ctz(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_ctz{}), +a: U32) -> Calls(ds, k, kf, li(D.K.u32(a), nil()), D.K.nat(U32.ctz(a))):
  one(Pm.Prim.u32_ctz{}, ds, k, kf, h, ns => {==}, Ps.T.u32(a), Ps.T.nat(U32.ctz(a)), D.K.u32(a), D.K.nat(U32.ctz(a)), Nu.val.u32(a), Nu.val.nat(U32.ctz(a)), Nu.dat.u32(a), Nu.dat.nat(U32.ctz(a)), Ps.u32_ctz(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.u32_ctz{}, h), Bk.Quan.Q1{}, {==}, a))

def k.u32_popcount(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_popcount{}), +a: U32) -> Calls(ds, k, kf, li(D.K.u32(a), nil()), D.K.nat(U32.popcount(a))):
  one(Pm.Prim.u32_popcount{}, ds, k, kf, h, ns => {==}, Ps.T.u32(a), Ps.T.nat(U32.popcount(a)), D.K.u32(a), D.K.nat(U32.popcount(a)), Nu.val.u32(a), Nu.val.nat(U32.popcount(a)), Nu.dat.u32(a), Nu.dat.nat(U32.popcount(a)), Ps.u32_popcount(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.u32_popcount{}, h), Bk.Quan.Q1{}, {==}, a))

def k.u32_to_nat(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_to_nat{}), +a: U32) -> Calls(ds, k, kf, li(D.K.u32(a), nil()), D.K.nat(U32.to_nat(a))):
  one(Pm.Prim.u32_to_nat{}, ds, k, kf, h, ns => {==}, Ps.T.u32(a), Ps.T.nat(U32.to_nat(a)), D.K.u32(a), D.K.nat(U32.to_nat(a)), Nu.val.u32(a), Nu.val.nat(U32.to_nat(a)), Nu.dat.u32(a), Nu.dat.nat(U32.to_nat(a)), Ps.u32_to_nat(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.u32_to_nat{}, h), Bk.Quan.Q1{}, {==}, a))

def k.u32_is_zero(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_is_zero{}), +a: U32) -> Calls(ds, k, kf, li(D.K.u32(a), nil()), D.K.bool(U32.is_zero(a))):
  one(Pm.Prim.u32_is_zero{}, ds, k, kf, h, ns => {==}, Ps.T.u32(a), Ps.T.bool(U32.is_zero(a)), D.K.u32(a), D.K.bool(U32.is_zero(a)), Nu.val.u32(a), Nu.val.bool(U32.is_zero(a)), Nu.dat.u32(a), Nu.dat.bool(U32.is_zero(a)), Ps.u32_is_zero(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.u32_is_zero{}, h), Bk.Quan.Q1{}, {==}, a))

def k.u32_shr(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_shr{}), +a: U32) -> Calls(ds, k, kf, li(D.K.u32(a), nil()), D.K.u32(U32.shr(a))):
  one(Pm.Prim.u32_shr{}, ds, k, kf, h, ns => {==}, Ps.T.u32(a), Ps.T.u32(U32.shr(a)), D.K.u32(a), D.K.u32(U32.shr(a)), Nu.val.u32(a), Nu.val.u32(U32.shr(a)), Nu.dat.u32(a), Nu.dat.u32(U32.shr(a)), Ps.u32_shr(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.u32_shr{}, h), Bk.Quan.Q1{}, {==}, a))

def k.u32_shl(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_shl{}), +a: U32) -> Calls(ds, k, kf, li(D.K.u32(a), nil()), D.K.u32(U32.shl(a))):
  one(Pm.Prim.u32_shl{}, ds, k, kf, h, ns => {==}, Ps.T.u32(a), Ps.T.u32(U32.shl(a)), D.K.u32(a), D.K.u32(U32.shl(a)), Nu.val.u32(a), Nu.val.u32(U32.shl(a)), Nu.dat.u32(a), Nu.dat.u32(U32.shl(a)), Ps.u32_shl(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.u32_shl{}, h), Bk.Quan.Q1{}, {==}, a))

def k.u32_inc(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_inc{}), +a: U32) -> Calls(ds, k, kf, li(D.K.u32(a), nil()), D.K.u32(U32.inc(a))):
  one(Pm.Prim.u32_inc{}, ds, k, kf, h, ns => {==}, Ps.T.u32(a), Ps.T.u32(U32.inc(a)), D.K.u32(a), D.K.u32(U32.inc(a)), Nu.val.u32(a), Nu.val.u32(U32.inc(a)), Nu.dat.u32(a), Nu.dat.u32(U32.inc(a)), Ps.u32_inc(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.u32_inc{}, h), Bk.Quan.Q1{}, {==}, a))

def k.u32_not(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_not{}), +a: U32) -> Calls(ds, k, kf, li(D.K.u32(a), nil()), D.K.u32(U32.not(a))):
  one(Pm.Prim.u32_not{}, ds, k, kf, h, ns => {==}, Ps.T.u32(a), Ps.T.u32(U32.not(a)), D.K.u32(a), D.K.u32(U32.not(a)), Nu.val.u32(a), Nu.val.u32(U32.not(a)), Nu.dat.u32(a), Nu.dat.u32(U32.not(a)), Ps.u32_not(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.u32_not{}, h), Bk.Quan.Q1{}, {==}, a))

def k.word_to_nat(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.word_to_nat{}), +n: Nat, +w: Word(n)) -> Calls(ds, k, kf, li(D.K.nat(n), li(D.K.word(n, w), nil())), D.K.nat(Word.to_nat(n, w))):
  two(Pm.Prim.word_to_nat{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(n), Ps.T.word(n, w), Ps.T.nat(Word.to_nat(n, w)), D.K.nat(n), D.K.word(n, w), D.K.nat(Word.to_nat(n, w)),
    Nu.val.nat(n), Nu.val.word(n, w), Nu.val.nat(Word.to_nat(n, w)), Nu.dat.nat(n), Nu.dat.word(n, w), Nu.dat.nat(Word.to_nat(n, w)),
    Ps.word_to_nat(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.word_to_nat{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, n, w))

def k.nat_double(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_double{}), +a: Nat) -> Calls(ds, k, kf, li(D.K.nat(a), nil()), D.K.nat(Nat.double(a))):
  one(Pm.Prim.nat_double{}, ds, k, kf, h, ns => {==}, Ps.T.nat(a), Ps.T.nat(Nat.double(a)), D.K.nat(a), D.K.nat(Nat.double(a)), Nu.val.nat(a), Nu.val.nat(Nat.double(a)), Nu.dat.nat(a), Nu.dat.nat(Nat.double(a)), Ps.nat_double(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.nat_double{}, h), Bk.Quan.Q1{}, {==}, a))
