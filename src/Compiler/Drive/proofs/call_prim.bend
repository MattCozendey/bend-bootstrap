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

# From Eval to K
# --------------

def q1.whole(t: Bk.Term, +h: Nu.Dat(t)) -> Wp.Whole(Sp.Val.of(t)):
  match t:
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Tup{Bk.Quan.Q1{}, +a, +b}:
      %Equal.sym(Cd.Val, W.Val.all(Sp.Val.of(a)), Sp.Val.of(a), q1.whole(a, K.and.l(Nu.is_q1(a), Nu.is_q1(b), h))) : {Cd.Val.tup{Bk.Quan.Q1{}, _, W.Val.all(Sp.Val.of(b))} == Cd.Val.tup{Bk.Quan.Q1{}, Sp.Val.of(a), Sp.Val.of(b)} : Cd.Val}
      %Equal.sym(Cd.Val, W.Val.all(Sp.Val.of(b)), Sp.Val.of(b), q1.whole(b, K.and.r(Nu.is_q1(a), Nu.is_q1(b), h))) : {Cd.Val.tup{Bk.Quan.Q1{}, Sp.Val.of(a), _} == Cd.Val.tup{Bk.Quan.Q1{}, Sp.Val.of(a), Sp.Val.of(b)} : Cd.Val}
      {==}
    case Bk.Term.Tup{Bk.Quan.Q0{}, +a, +b}:
      K.ff(Wp.Whole(Sp.Val.of(Bk.Term.Tup{Bk.Quan.Q0{}, a, b})), h)
    case Bk.Term.Tup{Bk.Quan.Q2{}, +a, +b}:
      K.ff(Wp.Whole(Sp.Val.of(Bk.Term.Tup{Bk.Quan.Q2{}, a, b})), h)
    case Bk.Term.Var{+t0}:
      K.ff(Wp.Whole(Sp.Val.of(Bk.Term.Var{t0})), h)
    case Bk.Term.Ref{+t0}:
      K.ff(Wp.Whole(Sp.Val.of(Bk.Term.Ref{t0})), h)
    case Bk.Term.Ann{+t0, +t1}:
      K.ff(Wp.Whole(Sp.Val.of(Bk.Term.Ann{t0, t1})), h)
    case Bk.Term.Let{+t0, +t1, +t2}:
      K.ff(Wp.Whole(Sp.Val.of(Bk.Term.Let{t0, t1, t2})), h)
    case Bk.Term.Typ{+t0}:
      K.ff(Wp.Whole(Sp.Val.of(Bk.Term.Typ{t0})), h)
    case Bk.Term.Min{+t0, +t1}:
      K.ff(Wp.Whole(Sp.Val.of(Bk.Term.Min{t0, t1})), h)
    case Bk.Term.All{+t0, +t1, +t2}:
      K.ff(Wp.Whole(Sp.Val.of(Bk.Term.All{t0, t1, t2})), h)
    case Bk.Term.Lam{+t0, +t1}:
      K.ff(Wp.Whole(Sp.Val.of(Bk.Term.Lam{t0, t1})), h)
    case Bk.Term.App{+t0, +t1, +t2}:
      K.ff(Wp.Whole(Sp.Val.of(Bk.Term.App{t0, t1, t2})), h)
    case Bk.Term.Sig{+t0, +t1, +t2}:
      K.ff(Wp.Whole(Sp.Val.of(Bk.Term.Sig{t0, t1, t2})), h)
    case Bk.Term.Prj{+t0}:
      K.ff(Wp.Whole(Sp.Val.of(Bk.Term.Prj{t0})), h)
    case Bk.Term.Enu{+t0}:
      K.ff(Wp.Whole(Sp.Val.of(Bk.Term.Enu{t0})), h)
    case Bk.Term.Mat{+t0, +t1, +t2}:
      K.ff(Wp.Whole(Sp.Val.of(Bk.Term.Mat{t0, t1, t2})), h)
    case Bk.Term.Efq{}:
      K.ff(Wp.Whole(Sp.Val.of(Bk.Term.Efq{})), h)
    case Bk.Term.Eql{+t0, +t1, +t2}:
      K.ff(Wp.Whole(Sp.Val.of(Bk.Term.Eql{t0, t1, t2})), h)
    case Bk.Term.Rwt{+t0, +t1, +t2}:
      K.ff(Wp.Whole(Sp.Val.of(Bk.Term.Rwt{t0, t1, t2})), h)

def is.q1(xs: List<&2, El.Arg>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{El.Arg{_, x}, rest}:
      Nu.is_q1(x) && is.q1(rest)

def args.isd(xs: List<&2, El.Arg>, +h: {is.q1(xs) == True{} : Bool}) -> {Ca.is.data(xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{El.Arg{_, +x}, +rest}:
      %Equal.sym(Bool, By.isd(x), True{}, Nu.dat.isd(x, K.and.l(Nu.is_q1(x), is.q1(rest), h))) : {_ && Ca.is.data(rest) == True{} : Bool}
      args.isd(rest, K.and.r(Nu.is_q1(x), is.q1(rest), h))

def args.whole(xs: List<&2, El.Arg>, +h: {is.q1(xs) == True{} : Bool}) -> Wp.Whole(Ca.dl(xs)):
  match xs:
    case Nil{}:
      {==}
    case Con{El.Arg{+q, +x}, +rest}:
      Wp.con.whole(Cd.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q))}, Cd.Val.con{Sp.Val.of(x), Ca.dl(rest)}, {==},
        Wp.con.whole(Sp.Val.of(x), Ca.dl(rest), q1.whole(x, K.and.l(Nu.is_q1(x), is.q1(rest), h)), args.whole(rest, K.and.r(Nu.is_q1(x), is.q1(rest), h))))

def args.wf(xs: List<&2, El.Arg>, -kd: List<&2, Cd.Def>) -> Kc.Wf(Ca.dl(xs), kd, Kc.Shape.one{Kc.Sort.list{}}):
  match xs:
    case Nil{}:
      Unit{}
    case Con{El.Arg{_, +x}, +rest}:
      (Unit{}, (Bo.data.wf(x, kd), args.wf(rest, kd)))

def find.df.if(b: Bool, +d0: Cd.Def, -r: Unit -> Maybe<&2, Cd.Def>, +kd: List<&2, Cd.Def>, +k: List<&2, Word(8n)>, +d: Bool, +c: Cd.Code, p0: Kc.Df(d0, kd),
  pr: {r(Unit{}) == Some{Cd.Def.fun{k, d, c}} : Maybe<&2, Cd.Def>} -> Kc.Kd(c, kd, [Kc.Sort.list{}], Kc.Sort.term{}),
  h: {Cd.Def.find.if(b, d0, r) == Some{Cd.Def.fun{k, d, c}} : Maybe<&2, Cd.Def>}) -> Kc.Kd(c, kd, [Kc.Sort.list{}], Kc.Sort.term{}):
  match b:
    case True{}:
      (%Equal.cong(Maybe<&2, Cd.Def>, Cd.Def, z => Bw.Maybe.get(z, d0), Some{d0}, Some{Cd.Def.fun{k, d, c}}, h) : Kc.Df(_, kd); p0)
    case False{}:
      pr(h)

def find.df(ds: List<&2, Cd.Def>, +kd: List<&2, Cd.Def>, +k: List<&2, Word(8n)>, +d: Bool, +c: Cd.Code, p: Kc.Dfs(ds, kd), h: {Cd.Def.find(ds, k) == Some{Cd.Def.fun{k, d, c}} : Maybe<&2, Cd.Def>}) -> Kc.Kd(c, kd, [Kc.Sort.list{}], Kc.Sort.term{}):
  match ds:
    case Nil{}:
      K.ff(Kc.Kd(c, kd, [Kc.Sort.list{}], Kc.Sort.term{}), Equal.cong(Maybe<&2, Cd.Def>, Bool, z => Bw.Maybe.is(z), None{}, Some{Cd.Def.fun{k, d, c}}, h))
    case Con{+d0, +rest}:
      (p0, pr) = p
      find.df.if(Sd.Name.is_eq(Cd.Def.name(d0), k), d0, u => Cd.Def.find(rest, k), kd, k, d, c, p0, h1 => find.df(rest, kd, k, d, c, pr, h1), h)

def end.on.by(fd: Bool, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +xs: Cd.Val, +r: Cd.Val, +kf: List<&2, Cd.Frame>, +j: Nat, +c: Cd.Code,
  +ff: {Cd.Def.find(Nv.Book.code(ds), k) == Some{Cd.Def.fun{k, Nv.Term.is_dead_fun(v), c}} : Maybe<&2, Cd.Def>},
  e0: {Cd.State.run(j, Nv.Book.code(ds), Cd.Step.next{Cd.State{c, P.en1(xs), Nil{}}}) == Cd.Step.done{r} : Cd.Step},
  hx: Wp.Whole(xs), hr: Wp.Whole(r), wx: Kc.Wf(xs, Nv.Book.code(ds), Kc.Shape.one{Kc.Sort.list{}})) ->
  O.Gets(Bw.Defs.code(ds, fd, Nv.Sigs.of(ds)), Cd.Step.call(Cd.Def.find(Bw.Defs.code(ds, fd, Nv.Sigs.of(ds)), k), xs, kf), r, kf):
  match fd:
    case False{}:
      +kd = Nv.Book.code(ds)
      %Equal.sym(List<&2, Cd.Def>, Bw.Defs.code(ds, False{}, Nv.Sigs.of(ds)), kd, Bw.code.plain(ds, Nv.Sigs.of(ds))) : O.Gets(_, Cd.Step.call(Cd.Def.find(_, k), xs, kf), r, kf)
      %Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(kd, k), Some{Cd.Def.fun{k, Nv.Term.is_dead_fun(v), c}}, ff) : O.Gets(kd, Cd.Step.call(_, xs, kf), r, kf)
      O.gets.on(j, kd, Cd.State{c, P.en1(xs), Nil{}}, r, kf, e0)
    case True{}:
      +kd = Nv.Book.code(ds)
      %Equal.sym(List<&2, Cd.Def>, Bw.Defs.code(ds, True{}, Nv.Sigs.of(ds)), W.Defs.whole(kd), Bw.code.whole(ds, Nv.Sigs.of(ds))) : O.Gets(_, Cd.Step.call(Cd.Def.find(_, k), xs, kf), r, kf)
      +ff2 = {Equal.trans(Maybe<&2, Cd.Def>, Cd.Def.find(W.Defs.whole(kd), k), Wp.Def.may(Cd.Def.find(kd, k)), Some{Cd.Def.fun{k, Nv.Term.is_dead_fun(v), Cd.Code.whole(c)}},
        Wp.find.whole(kd, k), Equal.cong(Maybe<&2, Cd.Def>, Maybe<&2, Cd.Def>, z => Wp.Def.may(z), Cd.Def.find(kd, k), Some{Cd.Def.fun{k, Nv.Term.is_dead_fun(v), c}}, ff)) : {Cd.Def.find(W.Defs.whole(kd), k) == Some{Cd.Def.fun{k, Nv.Term.is_dead_fun(v), Cd.Code.whole(c)}} : Maybe<&2, Cd.Def>}}
      %Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(W.Defs.whole(kd), k), Some{Cd.Def.fun{k, Nv.Term.is_dead_fun(v), Cd.Code.whole(c)}}, ff2) : O.Gets(W.Defs.whole(kd), Cd.Step.call(_, xs, kf), r, kf)
      +wp = {([Kc.Sort.list{}], Kc.Sort.term{}, (wx, Unit{}), find.df(kd, kd, k, Nv.Term.is_dead_fun(v), c, Bo.book.k(ds), ff), {==}) : Kc.Wp(Cd.Step.next{Cd.State{c, P.en1(xs), Nil{}}}, kd)}
      +ew = {Equal.trans(Cd.Step, Cd.State.run(j, W.Defs.whole(kd), W.Step.whole(Cd.Step.next{Cd.State{c, P.en1(xs), Nil{}}})), W.Step.whole(Cd.State.run(j, kd, Cd.Step.next{Cd.State{c, P.en1(xs), Nil{}}})), Cd.Step.done{W.Val.all(r)},
        Wp.run.whole(j, kd, Cd.Step.next{Cd.State{c, P.en1(xs), Nil{}}}, Bo.book.k(ds), wp),
        Equal.cong(Cd.Step, Cd.Step, z => W.Step.whole(z), Cd.State.run(j, kd, Cd.Step.next{Cd.State{c, P.en1(xs), Nil{}}}), Cd.Step.done{r}, e0)) :
        {Cd.State.run(j, W.Defs.whole(kd), Cd.Step.next{Cd.State{Cd.Code.whole(c), Cd.Val.con{W.Val.all(xs), Cd.Val.nil{}}, Nil{}}}) == Cd.Step.done{W.Val.all(r)} : Cd.Step}}
      +ew2 = {(%hx : {Cd.State.run(j, W.Defs.whole(kd), Cd.Step.next{Cd.State{Cd.Code.whole(c), Cd.Val.con{_, Cd.Val.nil{}}, Nil{}}}) == Cd.Step.done{r} : Cd.Step}; (%hr : {Cd.State.run(j, W.Defs.whole(kd), Cd.Step.next{Cd.State{Cd.Code.whole(c), Cd.Val.con{W.Val.all(xs), Cd.Val.nil{}}, Nil{}}}) == Cd.Step.done{_} : Cd.Step}; ew)) : {Cd.State.run(j, W.Defs.whole(kd), Cd.Step.next{Cd.State{Cd.Code.whole(c), P.en1(xs), Nil{}}}) == Cd.Step.done{r} : Cd.Step}}
      O.gets.on(j, W.Defs.whole(kd), Cd.State{Cd.Code.whole(c), P.en1(xs), Nil{}}, r, kf, ew2)

def end.on(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +xs: Cd.Val, +r: Cd.Val, +kf: List<&2, Cd.Frame>, +hb: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, +ht: {Nv.Term.is_fun(v) == True{} : Bool}, +G: Nat,
  hx: Wp.Whole(xs), hr: Wp.Whole(r), wx: Kc.Wf(xs, Nv.Book.code(ds), Kc.Shape.one{Kc.Sort.list{}}),
  h: Tn.To(ds, Nil{}, Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), xs, Nil{}), r, G)) -> O.Gets(Bw.Book.made(ds), Cd.Step.call(Cd.Def.find(Bw.Book.made(ds), k), xs, kf), r, kf):
  (+w, (+j, ej), _) = h
  +kd = Nv.Book.code(ds)
  +c = Gh.dcode(Nv.Sigs.of(ds), k, v)
  +ff = {Sg.find.fun(ds, k, v, hb, ht) : {Cd.Def.find(kd, k) == Some{Cd.Def.fun{k, Nv.Term.is_dead_fun(v), c}} : Maybe<&2, Cd.Def>}}
  +e0 = {K.run.of(j, kd, Cd.Step.next{Cd.State{c, P.en1(xs), Nil{}}}, Cd.Step.done{r}, w,
    (%ff : {K.path(j, kd, Cd.Step.call(_, xs, Nil{})) == K.At{Cd.Step.done{r}, w} : K.At}; ej : {K.path(j, kd, Cd.Step.next{Cd.State{c, P.en1(xs), Nil{}}}) == K.At{Cd.Step.done{r}, w} : K.At})) : {Cd.State.run(j, kd, Cd.Step.next{Cd.State{c, P.en1(xs), Nil{}}}) == Cd.Step.done{r} : Cd.Step}}
  end.on.by(Bw.Book.found(ds), ds, k, v, xs, r, kf, j, c, ff, e0, hx, hr, wx)

def gives.run(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +q: Bk.Quan, +a: Bk.Term, +xs: List<&2, El.Arg>, +u: Bk.Term, +kf: List<&2, Cd.Frame>, +hb: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, +ht: {Nv.Term.is_fun(v) == True{} : Bool},
  hc: S.Few(Ca.len(xs), v), +hx: {is.q1(Con{El.Arg{q, a}, xs}) == True{} : Bool}, +du: Nu.Dat(u), h: Ps.Gives(ds, k, Con{El.Arg{q, a}, xs}, u)) -> O.Gets(Bw.Book.made(ds), Cd.Step.call(Cd.Def.find(Bw.Book.made(ds), k), Ca.dl(Con{El.Arg{q, a}, xs}), kf), Sp.Val.of(u), kf):
  (+m, r) = h
  end.on(ds, k, v, Ca.dl(Con{El.Arg{q, a}, xs}), Sp.Val.of(u), kf, hb, ht, Pg.Program.largest.go(m, ds, El.Term.spine(Con{El.Arg{q, a}, xs}, Bk.Term.Ref{k})),
    args.whole(Con{El.Arg{q, a}, xs}, hx), q1.whole(u, du), args.wf(Con{El.Arg{q, a}, xs}, Nv.Book.code(ds)),
    Ca.def.data(ds, Nil{}, k, v, (hb, ht), q, a, xs, hc, args.isd(Con{El.Arg{q, a}, xs}, hx), u, Nu.dat.isd(u, du), m, r))

# what Eval gives for the call of k on data, K gives to any frames
def gives.on(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +x: El.Arg, +xs: List<&2, El.Arg>, +u: Bk.Term, +kf: List<&2, Cd.Frame>, +hb: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, +ht: {Nv.Term.is_fun(v) == True{} : Bool},
  hc: S.Few(Ca.len(xs), v), +hx: {is.q1(Con{x, xs}) == True{} : Bool}, +du: Nu.Dat(u), h: Ps.Gives(ds, k, Con{x, xs}, u)) -> O.Gets(Bw.Book.made(ds), Cd.Step.call(Cd.Def.find(Bw.Book.made(ds), k), Ca.dl(Con{x, xs}), kf), Sp.Val.of(u), kf):
  match x:
    case El.Arg{+q, +a}:
      gives.run(ds, k, v, q, a, xs, u, kf, hb, ht, hc, hx, du, h)

# The body of a primitive
# -----------------------

def bod.same(m: Maybe<Bk.Def>) -> {Pc.bod(m) == Gh.bod(m) : Maybe<Bk.Term>}:
  match m:
    case None{}:
      {==}
    case Some{Bk.Def{_, _, _, _}}:
      {==}

# Through a swap
# --------------
#
# Prims reads the def k through the swap So.R(k): the body of k is the swap of
# the body of its primitive. What the code of a def looks at is its shape, which
# a swap keeps.

def arity.ren(+r: Pm.Ren, t: Bk.Term) -> {Nv.Term.arity(Pm.Term.ren(r, t)) == Nv.Term.arity(t) : Maybe<&2, Nat>}:
  match t:
    case Bk.Term.Var{+i}:
      {==}
    case Bk.Term.Ref{+k}:
      {==}
    case Bk.Term.Ann{+x, +T}:
      {==}
    case Bk.Term.Let{+q, +v, +f}:
      {==}
    case Bk.Term.Typ{+q}:
      {==}
    case Bk.Term.Min{+a, +b}:
      {==}
    case Bk.Term.All{+q, +A, +B}:
      {==}
    case Bk.Term.Lam{+q, +f}:
      %Equal.sym(Maybe<&2, Nat>, Nv.Term.arity(Pm.Term.ren(r, f)), Nv.Term.arity(f), arity.ren(r, f)) : {Nv.Arity.lam(_) == Nv.Arity.lam(Nv.Term.arity(f)) : Maybe<&2, Nat>}
      {==}
    case Bk.Term.App{+q, +f, +x}:
      match x:
        case Bk.Term.Var{+i2}:
          %Equal.sym(Maybe<&2, Nat>, Nv.Term.arity(Pm.Term.ren(r, f)), Nv.Term.arity(f), arity.ren(r, f)) : {Nv.Arity.app(_) == Nv.Arity.app(Nv.Term.arity(f)) : Maybe<&2, Nat>}
          {==}
        case Bk.Term.Ref{+k2}:
          {==}
        case Bk.Term.Ann{+x2, +T2}:
          {==}
        case Bk.Term.Let{+q2, +v2, +f2}:
          {==}
        case Bk.Term.Typ{+q2}:
          {==}
        case Bk.Term.Min{+a2, +b2}:
          {==}
        case Bk.Term.All{+q2, +A2, +B2}:
          {==}
        case Bk.Term.Lam{+q2, +f2}:
          {==}
        case Bk.Term.App{+q2, +f2, +x2}:
          {==}
        case Bk.Term.Sig{+q2, +A2, +B2}:
          {==}
        case Bk.Term.Tup{+q2, +a2, +b2}:
          {==}
        case Bk.Term.Prj{+h2}:
          {==}
        case Bk.Term.Enu{+ks2}:
          {==}
        case Bk.Term.Lab{+k2}:
          {==}
        case Bk.Term.Mat{+k2, +h2, +m2}:
          {==}
        case Bk.Term.Efq{}:
          {==}
        case Bk.Term.Eql{+a2, +b2, +T2}:
          {==}
        case Bk.Term.Rfl{}:
          {==}
        case Bk.Term.Rwt{+w2, +P2, +f2}:
          {==}
    case Bk.Term.Sig{+q, +A, +B}:
      {==}
    case Bk.Term.Tup{+q, +a, +b}:
      {==}
    case Bk.Term.Prj{+h}:
      %Equal.sym(Maybe<&2, Nat>, Nv.Term.arity(Pm.Term.ren(r, h)), Nv.Term.arity(h), arity.ren(r, h)) : {Nv.Arity.prj(_) == Nv.Arity.prj(Nv.Term.arity(h)) : Maybe<&2, Nat>}
      {==}
    case Bk.Term.Enu{+ks}:
      {==}
    case Bk.Term.Lab{+k}:
      {==}
    case Bk.Term.Mat{+k, +h, +m}:
      %Equal.sym(Maybe<&2, Nat>, Nv.Term.arity(Pm.Term.ren(r, h)), Nv.Term.arity(h), arity.ren(r, h)) : {Nv.Arity.mat(_, Nv.Term.arity(Pm.Term.ren(r, m))) == Nv.Arity.mat(Nv.Term.arity(h), Nv.Term.arity(m)) : Maybe<&2, Nat>}
      %Equal.sym(Maybe<&2, Nat>, Nv.Term.arity(Pm.Term.ren(r, m)), Nv.Term.arity(m), arity.ren(r, m)) : {Nv.Arity.mat(Nv.Term.arity(h), _) == Nv.Arity.mat(Nv.Term.arity(h), Nv.Term.arity(m)) : Maybe<&2, Nat>}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+w, +P, +f}:
      {==}

def flags.ren(+r: Pm.Ren, t: Bk.Term) -> {Fc.Term.flags(Pm.Term.ren(r, t)) == Fc.Term.flags(t) : Maybe<&2, List<&2, Bool>>}:
  match t:
    case Bk.Term.Var{+i}:
      {==}
    case Bk.Term.Ref{+k}:
      {==}
    case Bk.Term.Ann{+x, +T}:
      {==}
    case Bk.Term.Let{+q, +v, +f}:
      {==}
    case Bk.Term.Typ{+q}:
      {==}
    case Bk.Term.Min{+a, +b}:
      {==}
    case Bk.Term.All{+q, +A, +B}:
      {==}
    case Bk.Term.Lam{+q, +f}:
      %Equal.sym(Maybe<&2, List<&2, Bool>>, Fc.Term.flags(Pm.Term.ren(r, f)), Fc.Term.flags(f), flags.ren(r, f)) : {Fc.Flags.lam(Cd.Quan.is_dead(q), _) == Fc.Flags.lam(Cd.Quan.is_dead(q), Fc.Term.flags(f)) : Maybe<&2, List<&2, Bool>>}
      {==}
    case Bk.Term.App{+q, +f, +x}:
      match x:
        case Bk.Term.Var{+i2}:
          %Equal.sym(Maybe<&2, List<&2, Bool>>, Fc.Term.flags(Pm.Term.ren(r, f)), Fc.Term.flags(f), flags.ren(r, f)) : {Fc.Flags.app(_) == Fc.Flags.app(Fc.Term.flags(f)) : Maybe<&2, List<&2, Bool>>}
          {==}
        case Bk.Term.Ref{+k2}:
          {==}
        case Bk.Term.Ann{+x2, +T2}:
          {==}
        case Bk.Term.Let{+q2, +v2, +f2}:
          {==}
        case Bk.Term.Typ{+q2}:
          {==}
        case Bk.Term.Min{+a2, +b2}:
          {==}
        case Bk.Term.All{+q2, +A2, +B2}:
          {==}
        case Bk.Term.Lam{+q2, +f2}:
          {==}
        case Bk.Term.App{+q2, +f2, +x2}:
          {==}
        case Bk.Term.Sig{+q2, +A2, +B2}:
          {==}
        case Bk.Term.Tup{+q2, +a2, +b2}:
          {==}
        case Bk.Term.Prj{+h2}:
          {==}
        case Bk.Term.Enu{+ks2}:
          {==}
        case Bk.Term.Lab{+k2}:
          {==}
        case Bk.Term.Mat{+k2, +h2, +m2}:
          {==}
        case Bk.Term.Efq{}:
          {==}
        case Bk.Term.Eql{+a2, +b2, +T2}:
          {==}
        case Bk.Term.Rfl{}:
          {==}
        case Bk.Term.Rwt{+w2, +P2, +f2}:
          {==}
    case Bk.Term.Sig{+q, +A, +B}:
      {==}
    case Bk.Term.Tup{+q, +a, +b}:
      {==}
    case Bk.Term.Prj{+h}:
      %Equal.sym(Maybe<&2, List<&2, Bool>>, Fc.Term.flags(Pm.Term.ren(r, h)), Fc.Term.flags(h), flags.ren(r, h)) : {Fc.Flags.prj(_) == Fc.Flags.prj(Fc.Term.flags(h)) : Maybe<&2, List<&2, Bool>>}
      {==}
    case Bk.Term.Enu{+ks}:
      {==}
    case Bk.Term.Lab{+k}:
      {==}
    case Bk.Term.Mat{+k, +h, +m}:
      %Equal.sym(Maybe<&2, List<&2, Bool>>, Fc.Term.flags(Pm.Term.ren(r, h)), Fc.Term.flags(h), flags.ren(r, h)) : {Fc.Flags.mat(_, Fc.Term.flags(Pm.Term.ren(r, m))) == Fc.Flags.mat(Fc.Term.flags(h), Fc.Term.flags(m)) : Maybe<&2, List<&2, Bool>>}
      %Equal.sym(Maybe<&2, List<&2, Bool>>, Fc.Term.flags(Pm.Term.ren(r, m)), Fc.Term.flags(m), flags.ren(r, m)) : {Fc.Flags.mat(Fc.Term.flags(h), _) == Fc.Flags.mat(Fc.Term.flags(h), Fc.Term.flags(m)) : Maybe<&2, List<&2, Bool>>}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+w, +P, +f}:
      {==}

def dead.ren(+r: Pm.Ren, t: Bk.Term, n: Nat) -> {Nv.Term.dead_at(Pm.Term.ren(r, t), n) == Nv.Term.dead_at(t, n) : Bool}:
  match t:
    case Bk.Term.Var{+i}:
      {==}
    case Bk.Term.Ref{+k}:
      {==}
    case Bk.Term.Ann{+x, +T}:
      {==}
    case Bk.Term.Let{+q, +v, +f}:
      {==}
    case Bk.Term.Typ{+q}:
      {==}
    case Bk.Term.Min{+a, +b}:
      {==}
    case Bk.Term.All{+q, +A, +B}:
      {==}
    case Bk.Term.Lam{+q, +f}:
      match n:
        case 0n:
          {==}
        case 1n+m:
          dead.ren(r, f, m)
    case Bk.Term.App{+q, +f, +x}:
      match x:
        case Bk.Term.Var{+i2}:
          dead.ren(r, f, 1n+n)
        case Bk.Term.Ref{+k2}:
          {==}
        case Bk.Term.Ann{+x2, +T2}:
          {==}
        case Bk.Term.Let{+q2, +v2, +f2}:
          {==}
        case Bk.Term.Typ{+q2}:
          {==}
        case Bk.Term.Min{+a2, +b2}:
          {==}
        case Bk.Term.All{+q2, +A2, +B2}:
          {==}
        case Bk.Term.Lam{+q2, +f2}:
          {==}
        case Bk.Term.App{+q2, +f2, +x2}:
          {==}
        case Bk.Term.Sig{+q2, +A2, +B2}:
          {==}
        case Bk.Term.Tup{+q2, +a2, +b2}:
          {==}
        case Bk.Term.Prj{+h2}:
          {==}
        case Bk.Term.Enu{+ks2}:
          {==}
        case Bk.Term.Lab{+k2}:
          {==}
        case Bk.Term.Mat{+k2, +h2, +m2}:
          {==}
        case Bk.Term.Efq{}:
          {==}
        case Bk.Term.Eql{+a2, +b2, +T2}:
          {==}
        case Bk.Term.Rfl{}:
          {==}
        case Bk.Term.Rwt{+w2, +P2, +f2}:
          {==}
    case Bk.Term.Sig{+q, +A, +B}:
      {==}
    case Bk.Term.Tup{+q, +a, +b}:
      {==}
    case Bk.Term.Prj{+h}:
      {==}
    case Bk.Term.Enu{+ks}:
      {==}
    case Bk.Term.Lab{+k}:
      {==}
    case Bk.Term.Mat{+k, +h, +m}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+w, +P, +f}:
      {==}

def is_fun.ren(+r: Pm.Ren, +ok: Rn.Ok(r), t: Bk.Term) -> {Nv.Term.is_fun(Pm.Term.ren(r, t)) == Nv.Term.is_fun(t) : Bool}:
  match t:
    case Bk.Term.Var{+i}:
      {==}
    case Bk.Term.Ref{+k}:
      {==}
    case Bk.Term.Ann{+x, +T}:
      {==}
    case Bk.Term.Let{+q, +v, +f}:
      {==}
    case Bk.Term.Typ{+q}:
      {==}
    case Bk.Term.Min{+a, +b}:
      {==}
    case Bk.Term.All{+q, +A, +B}:
      {==}
    case Bk.Term.Lam{+q, +f}:
      {==}
    case Bk.Term.App{+q, +f, +x}:
      match x:
        case Bk.Term.Var{+i2}:
          %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Pm.Term.ren(r, Bk.Term.App{q, f, Bk.Term.Var{i2}}), Rt.Env.ren(r, Nil{}), Rt.Args.ren(r, Nil{})), Rt.Mmt.ren(r, El.Eval.walk(Bk.Term.App{q, f, Bk.Term.Var{i2}}, Nil{}, Nil{})), Re.walk(r, ok, Bk.Term.App{q, f, Bk.Term.Var{i2}}, Nil{}, Nil{})) : {El.Eval.waits(_) == El.Eval.waits(El.Eval.walk(Bk.Term.App{q, f, Bk.Term.Var{i2}}, Nil{}, Nil{})) : Bool}
          Re.waits.ren(r, El.Eval.walk(Bk.Term.App{q, f, Bk.Term.Var{i2}}, Nil{}, Nil{}))
        case Bk.Term.Ref{+k2}:
          {==}
        case Bk.Term.Ann{+x2, +T2}:
          {==}
        case Bk.Term.Let{+q2, +v2, +f2}:
          {==}
        case Bk.Term.Typ{+q2}:
          {==}
        case Bk.Term.Min{+a2, +b2}:
          {==}
        case Bk.Term.All{+q2, +A2, +B2}:
          {==}
        case Bk.Term.Lam{+q2, +f2}:
          {==}
        case Bk.Term.App{+q2, +f2, +x2}:
          {==}
        case Bk.Term.Sig{+q2, +A2, +B2}:
          {==}
        case Bk.Term.Tup{+q2, +a2, +b2}:
          {==}
        case Bk.Term.Prj{+h2}:
          {==}
        case Bk.Term.Enu{+ks2}:
          {==}
        case Bk.Term.Lab{+k2}:
          {==}
        case Bk.Term.Mat{+k2, +h2, +m2}:
          {==}
        case Bk.Term.Efq{}:
          {==}
        case Bk.Term.Eql{+a2, +b2, +T2}:
          {==}
        case Bk.Term.Rfl{}:
          {==}
        case Bk.Term.Rwt{+w2, +P2, +f2}:
          {==}
    case Bk.Term.Sig{+q, +A, +B}:
      {==}
    case Bk.Term.Tup{+q, +a, +b}:
      {==}
    case Bk.Term.Prj{+h}:
      {==}
    case Bk.Term.Enu{+ks}:
      {==}
    case Bk.Term.Lab{+k}:
      {==}
    case Bk.Term.Mat{+k, +h, +m}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+w, +P, +f}:
      {==}

def args.of(b: Bool, +r: Pm.Ren, +v: Bk.Term) -> {Fc.Def.args(b, Pm.Term.ren(r, v)) == Fc.Def.args(b, v) : List<&2, Bool>}:
  match b:
    case True{}:
      %Equal.sym(Bool, Nv.Term.dead_at(Pm.Term.ren(r, v), 0n), Nv.Term.dead_at(v, 0n), dead.ren(r, v, 0n)) : {Fc.Flags.first(_, Fc.Term.flags(Pm.Term.ren(r, v))) == Fc.Def.args(True{}, v) : List<&2, Bool>}
      %Equal.sym(Maybe<&2, List<&2, Bool>>, Fc.Term.flags(Pm.Term.ren(r, v)), Fc.Term.flags(v), flags.ren(r, v)) : {Fc.Flags.first(Nv.Term.dead_at(v, 0n), _) == Fc.Def.args(True{}, v) : List<&2, Bool>}
      {==}
    case False{}:
      {==}

# FACT: the arguments that a def takes are the same through a swap
def args.ren(+r: Pm.Ren, +ok: Rn.Ok(r), +v: Bk.Term) -> {Fc.Def.args(Nv.Term.is_fun(Pm.Term.ren(r, v)), Pm.Term.ren(r, v)) == Fc.Def.args(Nv.Term.is_fun(v), v) : List<&2, Bool>}:
  %Equal.sym(Bool, Nv.Term.is_fun(Pm.Term.ren(r, v)), Nv.Term.is_fun(v), is_fun.ren(r, ok, v)) : {Fc.Def.args(_, Pm.Term.ren(r, v)) == Fc.Def.args(Nv.Term.is_fun(v), v) : List<&2, Bool>}
  args.of(Nv.Term.is_fun(v), r, v)

def few.ren(+r: Pm.Ren, n: Nat, +v: Bk.Term, h: S.Few(n, v)) -> S.Few(n, Pm.Term.ren(r, v)):
  match n:
    case 0n:
      h
    case 1n+m:
      %Equal.sym(Maybe<&2, Nat>, Nv.Term.arity(Pm.Term.ren(r, v)), Nv.Term.arity(v), arity.ren(r, v)) : {Ar.few(_, 1n+m) == True{} : Bool}
      h

def mt.inv(+r: Pm.Ren, +ok: Rn.Ok(r), m: Maybe<Bk.Term>) -> {Rt.Mt.ren(r, Rt.Mt.ren(r, m)) == m : Maybe<Bk.Term>}:
  match m:
    case None{}:
      {==}
    case Some{+t}:
      %Equal.sym(Bk.Term, Pm.Term.ren(r, Pm.Term.ren(r, t)), t, Rt.term.inv(r, ok, t)) : {Some{_} == Some{t} : Maybe<Bk.Term>}
      {==}

# the def k has the swap of the body of p, through the swap of k
def Has(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -p: Pm.Prim) -> Data:
  K.P2(Rn.Ok(So.R(k)), Sigma<&2, &2, List<&2, List<&2, Word(8n)>>, ns => {Gh.bod(El.Book.get(ds, k)) == Some{Pm.Term.ren(So.R(k), G.tm(p, Con{So.Vk(k), ns}))} : Maybe<Bk.Term>}>)

def has.body(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +b: Bk.Term, +ok: Rn.Ok(So.R(k)), hb: {Pc.bod(El.Book.get(So.V(k, ds), So.Vk(k))) == Some{b} : Maybe<Bk.Term>}) ->
  {Gh.bod(El.Book.get(ds, k)) == Some{Pm.Term.ren(So.R(k), b)} : Maybe<Bk.Term>}:
  +r = So.R(k)
  +y = {Equal.trans(Maybe<Bk.Term>, Rt.Mt.ren(r, Pc.bod(El.Book.get(ds, k))), Pc.bod(Rt.Mdef.ren(r, El.Book.get(ds, k))), Some{b}, Equal.sym(Maybe<Bk.Term>, Pc.bod(Rt.Mdef.ren(r, El.Book.get(ds, k))), Rt.Mt.ren(r, Pc.bod(El.Book.get(ds, k))), So.bod.ren(r, El.Book.get(ds, k))),
    (%Rt.get(r, ok, ds, k) : {Pc.bod(_) == Some{b} : Maybe<Bk.Term>}; hb)) : {Rt.Mt.ren(r, Pc.bod(El.Book.get(ds, k))) == Some{b} : Maybe<Bk.Term>}}
  Equal.trans(Maybe<Bk.Term>, Gh.bod(El.Book.get(ds, k)), Pc.bod(El.Book.get(ds, k)), Some{Pm.Term.ren(r, b)}, Equal.sym(Maybe<Bk.Term>, Pc.bod(El.Book.get(ds, k)), Gh.bod(El.Book.get(ds, k)), bod.same(El.Book.get(ds, k))),
    Equal.trans(Maybe<Bk.Term>, Pc.bod(El.Book.get(ds, k)), Rt.Mt.ren(r, Rt.Mt.ren(r, Pc.bod(El.Book.get(ds, k)))), Some{Pm.Term.ren(r, b)}, Equal.sym(Maybe<Bk.Term>, Rt.Mt.ren(r, Rt.Mt.ren(r, Pc.bod(El.Book.get(ds, k)))), Pc.bod(El.Book.get(ds, k)), mt.inv(r, ok, Pc.bod(El.Book.get(ds, k)))),
      Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, z => Rt.Mt.ren(r, z), Rt.Mt.ren(r, Pc.bod(El.Book.get(ds, k))), Some{b}, y)))

def has.of(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +p: Pm.Prim, +ok: Rn.Ok(So.R(k)), g: G.Good<So.V(k, ds), p, So.Vk(k)>) -> Has(ds, k, p):
  match g:
    case G.Good.mk{+ns, hb, _}:
      (ok, (ns, has.body(ds, k, G.tm(p, Con{So.Vk(k), ns}), ok, hb)))

def has.pair(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +p: Pm.Prim, h: K.P2(Rn.Ok(So.R(k)), G.Good<So.V(k, ds), p, So.Vk(k)>)) -> Has(ds, k, p):
  (+ok, g) = h
  has.of(ds, k, p, ok, g)

def has(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +p: Pm.Prim, h: Ps.Is(Bd.Defs.of(ds), k, p)) -> Has(ds, k, p):
  has.pair(ds, k, p, So.at.both(Bp.Defs.whole(ds), ds, Bp.whole.holds(ds), k, p, Bp.is.whole(ds, k, p, h)))

def prim.has(+p: Pm.Prim, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +x: El.Arg, +xs: List<&2, El.Arg>, +u: Bk.Term, +kf: List<&2, Cd.Frame>, h: Has(ds, k, p), hf: @+ns: List<&2, List<&2, Word(8n)>> -> {Nv.Term.is_fun(G.tm(p, ns)) == True{} : Bool},
  hw: @+ns: List<&2, List<&2, Word(8n)>> -> S.Few(Ca.len(xs), G.tm(p, ns)), +hx: {is.q1(Con{x, xs}) == True{} : Bool}, +du: Nu.Dat(u), g: Ps.Gives(ds, k, Con{x, xs}, u)) -> O.Gets(Bw.Book.made(ds), Cd.Step.call(Cd.Def.find(Bw.Book.made(ds), k), Ca.dl(Con{x, xs}), kf), Sp.Val.of(u), kf):
  (+ok, e) = h
  (+ns, hb) = e
  +r = So.R(k)
  gives.on(ds, k, Pm.Term.ren(r, G.tm(p, Con{So.Vk(k), ns})), x, xs, u, kf, hb, Equal.trans(Bool, Nv.Term.is_fun(Pm.Term.ren(r, G.tm(p, Con{So.Vk(k), ns}))), Nv.Term.is_fun(G.tm(p, Con{So.Vk(k), ns})), True{}, is_fun.ren(r, ok, G.tm(p, Con{So.Vk(k), ns})), hf(Con{So.Vk(k), ns})),
    few.ren(r, Ca.len(xs), G.tm(p, Con{So.Vk(k), ns}), hw(Con{So.Vk(k), ns})), hx, du, g)

# K gives r for the call of k on the live arguments xs
def Calls(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +xs: Cd.Val, +r: Cd.Val) -> Data:
  O.Gets(Bw.Book.made(ds), Cd.Step.call(Cd.Def.find(Bw.Book.made(ds), k), xs, kf), r, kf)

# a live argument
def li(x: Cd.Val, r: Cd.Val) -> Cd.Val:
  N.ar(False{}, x, r)

def nil() -> Cd.Val:
  Cd.Val.nil{}

def on(a: Bk.Term) -> El.Arg:
  El.Arg{Bk.Quan.Q1{}, a}

def dat.and(-a: Bk.Term, -r: List<&2, El.Arg>, h: Nu.Dat(a), g: {is.q1(r) == True{} : Bool}) -> {is.q1(Con{on(a), r}) == True{} : Bool}:
  %Equal.sym(Bool, Nu.is_q1(a), True{}, h) : {_ && is.q1(r) == True{} : Bool}
  g

def one(+p: Pm.Prim, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, h: Ps.Is(Bd.Defs.of(ds), k, p), hf: @+ns: List<&2, List<&2, Word(8n)>> -> {Nv.Term.is_fun(G.tm(p, ns)) == True{} : Bool},
  +a: Bk.Term, +u: Bk.Term, +x: Cd.Val, +r: Cd.Val, ea: {Sp.Val.of(a) == x : Cd.Val}, er: {Sp.Val.of(u) == r : Cd.Val}, da: Nu.Dat(a), du: Nu.Dat(u), g: Ps.Gives(ds, k, [on(a)], u)) -> Calls(ds, k, kf, li(x, nil()), r):
  %ea : Calls(ds, k, kf, li(_, nil()), r)
  %er : Calls(ds, k, kf, li(Sp.Val.of(a), nil()), _)
  prim.has(p, ds, k, on(a), Nil{}, u, kf, has(ds, k, p, h), hf, ns => {==}, dat.and(a, Nil{}, da, {==}), du, g)

def two(+p: Pm.Prim, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, h: Ps.Is(Bd.Defs.of(ds), k, p), hf: @+ns: List<&2, List<&2, Word(8n)>> -> {Nv.Term.is_fun(G.tm(p, ns)) == True{} : Bool}, hw: @+ns: List<&2, List<&2, Word(8n)>> -> S.Few(1n, G.tm(p, ns)),
  +a: Bk.Term, +b: Bk.Term, +u: Bk.Term, +x: Cd.Val, +y: Cd.Val, +r: Cd.Val, ea: {Sp.Val.of(a) == x : Cd.Val}, eb: {Sp.Val.of(b) == y : Cd.Val}, er: {Sp.Val.of(u) == r : Cd.Val}, da: Nu.Dat(a), db: Nu.Dat(b), du: Nu.Dat(u), g: Ps.Gives(ds, k, [on(a), on(b)], u)) ->
  Calls(ds, k, kf, li(x, li(y, nil())), r):
  %ea : Calls(ds, k, kf, li(_, li(y, nil())), r)
  %eb : Calls(ds, k, kf, li(Sp.Val.of(a), li(_, nil())), r)
  %er : Calls(ds, k, kf, li(Sp.Val.of(a), li(Sp.Val.of(b), nil())), _)
  prim.has(p, ds, k, on(a), [on(b)], u, kf, has(ds, k, p, h), hf, hw, dat.and(a, [on(b)], da, dat.and(b, Nil{}, db, {==})), du, g)

def three(+p: Pm.Prim, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, h: Ps.Is(Bd.Defs.of(ds), k, p), hf: @+ns: List<&2, List<&2, Word(8n)>> -> {Nv.Term.is_fun(G.tm(p, ns)) == True{} : Bool}, hw: @+ns: List<&2, List<&2, Word(8n)>> -> S.Few(2n, G.tm(p, ns)),
  +a: Bk.Term, +b: Bk.Term, +c: Bk.Term, +u: Bk.Term, +x: Cd.Val, +y: Cd.Val, +z: Cd.Val, +r: Cd.Val, ea: {Sp.Val.of(a) == x : Cd.Val}, eb: {Sp.Val.of(b) == y : Cd.Val}, ec: {Sp.Val.of(c) == z : Cd.Val}, er: {Sp.Val.of(u) == r : Cd.Val},
  da: Nu.Dat(a), db: Nu.Dat(b), dc: Nu.Dat(c), du: Nu.Dat(u), g: Ps.Gives(ds, k, [on(a), on(b), on(c)], u)) -> Calls(ds, k, kf, li(x, li(y, li(z, nil()))), r):
  %ea : Calls(ds, k, kf, li(_, li(y, li(z, nil()))), r)
  %eb : Calls(ds, k, kf, li(Sp.Val.of(a), li(_, li(z, nil()))), r)
  %ec : Calls(ds, k, kf, li(Sp.Val.of(a), li(Sp.Val.of(b), li(_, nil()))), r)
  %er : Calls(ds, k, kf, li(Sp.Val.of(a), li(Sp.Val.of(b), li(Sp.Val.of(c), nil()))), _)
  prim.has(p, ds, k, on(a), [on(b), on(c)], u, kf, has(ds, k, p, h), hf, hw, dat.and(a, [on(b), on(c)], da, dat.and(b, [on(c)], db, dat.and(c, Nil{}, dc, {==}))), du, g)

def four(+p: Pm.Prim, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, h: Ps.Is(Bd.Defs.of(ds), k, p), hf: @+ns: List<&2, List<&2, Word(8n)>> -> {Nv.Term.is_fun(G.tm(p, ns)) == True{} : Bool}, hw: @+ns: List<&2, List<&2, Word(8n)>> -> S.Few(3n, G.tm(p, ns)),
  +a0: Bk.Term, +a1: Bk.Term, +a2: Bk.Term, +a3: Bk.Term, +u: Bk.Term, +x0: Cd.Val, +x1: Cd.Val, +x2: Cd.Val, +x3: Cd.Val, +r: Cd.Val, e0: {Sp.Val.of(a0) == x0 : Cd.Val}, e1: {Sp.Val.of(a1) == x1 : Cd.Val}, e2: {Sp.Val.of(a2) == x2 : Cd.Val}, e3: {Sp.Val.of(a3) == x3 : Cd.Val}, er: {Sp.Val.of(u) == r : Cd.Val},
  d0: Nu.Dat(a0), d1: Nu.Dat(a1), d2: Nu.Dat(a2), d3: Nu.Dat(a3), du: Nu.Dat(u), g: Ps.Gives(ds, k, [on(a0), on(a1), on(a2), on(a3)], u)) -> Calls(ds, k, kf, li(x0, li(x1, li(x2, li(x3, nil())))), r):
  %e0 : Calls(ds, k, kf, li(_, li(x1, li(x2, li(x3, nil())))), r)
  %e1 : Calls(ds, k, kf, li(Sp.Val.of(a0), li(_, li(x2, li(x3, nil())))), r)
  %e2 : Calls(ds, k, kf, li(Sp.Val.of(a0), li(Sp.Val.of(a1), li(_, li(x3, nil())))), r)
  %e3 : Calls(ds, k, kf, li(Sp.Val.of(a0), li(Sp.Val.of(a1), li(Sp.Val.of(a2), li(_, nil())))), r)
  %er : Calls(ds, k, kf, li(Sp.Val.of(a0), li(Sp.Val.of(a1), li(Sp.Val.of(a2), li(Sp.Val.of(a3), nil())))), _)
  prim.has(p, ds, k, on(a0), [on(a1), on(a2), on(a3)], u, kf, has(ds, k, p, h), hf, hw, dat.and(a0, [on(a1), on(a2), on(a3)], d0, dat.and(a1, [on(a2), on(a3)], d1, dat.and(a2, [on(a3)], d2, dat.and(a3, Nil{}, d3, {==})))), du, g)

def five(+p: Pm.Prim, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, h: Ps.Is(Bd.Defs.of(ds), k, p), hf: @+ns: List<&2, List<&2, Word(8n)>> -> {Nv.Term.is_fun(G.tm(p, ns)) == True{} : Bool}, hw: @+ns: List<&2, List<&2, Word(8n)>> -> S.Few(4n, G.tm(p, ns)),
  +a0: Bk.Term, +a1: Bk.Term, +a2: Bk.Term, +a3: Bk.Term, +a4: Bk.Term, +u: Bk.Term, +x0: Cd.Val, +x1: Cd.Val, +x2: Cd.Val, +x3: Cd.Val, +x4: Cd.Val, +r: Cd.Val, e0: {Sp.Val.of(a0) == x0 : Cd.Val}, e1: {Sp.Val.of(a1) == x1 : Cd.Val}, e2: {Sp.Val.of(a2) == x2 : Cd.Val}, e3: {Sp.Val.of(a3) == x3 : Cd.Val}, e4: {Sp.Val.of(a4) == x4 : Cd.Val}, er: {Sp.Val.of(u) == r : Cd.Val},
  d0: Nu.Dat(a0), d1: Nu.Dat(a1), d2: Nu.Dat(a2), d3: Nu.Dat(a3), d4: Nu.Dat(a4), du: Nu.Dat(u), g: Ps.Gives(ds, k, [on(a0), on(a1), on(a2), on(a3), on(a4)], u)) -> Calls(ds, k, kf, li(x0, li(x1, li(x2, li(x3, li(x4, nil()))))), r):
  %e0 : Calls(ds, k, kf, li(_, li(x1, li(x2, li(x3, li(x4, nil()))))), r)
  %e1 : Calls(ds, k, kf, li(Sp.Val.of(a0), li(_, li(x2, li(x3, li(x4, nil()))))), r)
  %e2 : Calls(ds, k, kf, li(Sp.Val.of(a0), li(Sp.Val.of(a1), li(_, li(x3, li(x4, nil()))))), r)
  %e3 : Calls(ds, k, kf, li(Sp.Val.of(a0), li(Sp.Val.of(a1), li(Sp.Val.of(a2), li(_, li(x4, nil()))))), r)
  %e4 : Calls(ds, k, kf, li(Sp.Val.of(a0), li(Sp.Val.of(a1), li(Sp.Val.of(a2), li(Sp.Val.of(a3), li(_, nil()))))), r)
  %er : Calls(ds, k, kf, li(Sp.Val.of(a0), li(Sp.Val.of(a1), li(Sp.Val.of(a2), li(Sp.Val.of(a3), li(Sp.Val.of(a4), nil()))))), _)
  prim.has(p, ds, k, on(a0), [on(a1), on(a2), on(a3), on(a4)], u, kf, has(ds, k, p, h), hf, hw, dat.and(a0, [on(a1), on(a2), on(a3), on(a4)], d0, dat.and(a1, [on(a2), on(a3), on(a4)], d1, dat.and(a2, [on(a3), on(a4)], d2, dat.and(a3, [on(a4)], d3, dat.and(a4, Nil{}, d4, {==}))))), du, g)

def six(+p: Pm.Prim, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, h: Ps.Is(Bd.Defs.of(ds), k, p), hf: @+ns: List<&2, List<&2, Word(8n)>> -> {Nv.Term.is_fun(G.tm(p, ns)) == True{} : Bool}, hw: @+ns: List<&2, List<&2, Word(8n)>> -> S.Few(5n, G.tm(p, ns)),
  +a0: Bk.Term, +a1: Bk.Term, +a2: Bk.Term, +a3: Bk.Term, +a4: Bk.Term, +a5: Bk.Term, +u: Bk.Term, +x0: Cd.Val, +x1: Cd.Val, +x2: Cd.Val, +x3: Cd.Val, +x4: Cd.Val, +x5: Cd.Val, +r: Cd.Val, e0: {Sp.Val.of(a0) == x0 : Cd.Val}, e1: {Sp.Val.of(a1) == x1 : Cd.Val}, e2: {Sp.Val.of(a2) == x2 : Cd.Val}, e3: {Sp.Val.of(a3) == x3 : Cd.Val}, e4: {Sp.Val.of(a4) == x4 : Cd.Val}, e5: {Sp.Val.of(a5) == x5 : Cd.Val}, er: {Sp.Val.of(u) == r : Cd.Val},
  d0: Nu.Dat(a0), d1: Nu.Dat(a1), d2: Nu.Dat(a2), d3: Nu.Dat(a3), d4: Nu.Dat(a4), d5: Nu.Dat(a5), du: Nu.Dat(u), g: Ps.Gives(ds, k, [on(a0), on(a1), on(a2), on(a3), on(a4), on(a5)], u)) -> Calls(ds, k, kf, li(x0, li(x1, li(x2, li(x3, li(x4, li(x5, nil())))))), r):
  %e0 : Calls(ds, k, kf, li(_, li(x1, li(x2, li(x3, li(x4, li(x5, nil())))))), r)
  %e1 : Calls(ds, k, kf, li(Sp.Val.of(a0), li(_, li(x2, li(x3, li(x4, li(x5, nil())))))), r)
  %e2 : Calls(ds, k, kf, li(Sp.Val.of(a0), li(Sp.Val.of(a1), li(_, li(x3, li(x4, li(x5, nil())))))), r)
  %e3 : Calls(ds, k, kf, li(Sp.Val.of(a0), li(Sp.Val.of(a1), li(Sp.Val.of(a2), li(_, li(x4, li(x5, nil())))))), r)
  %e4 : Calls(ds, k, kf, li(Sp.Val.of(a0), li(Sp.Val.of(a1), li(Sp.Val.of(a2), li(Sp.Val.of(a3), li(_, li(x5, nil())))))), r)
  %e5 : Calls(ds, k, kf, li(Sp.Val.of(a0), li(Sp.Val.of(a1), li(Sp.Val.of(a2), li(Sp.Val.of(a3), li(Sp.Val.of(a4), li(_, nil())))))), r)
  %er : Calls(ds, k, kf, li(Sp.Val.of(a0), li(Sp.Val.of(a1), li(Sp.Val.of(a2), li(Sp.Val.of(a3), li(Sp.Val.of(a4), li(Sp.Val.of(a5), nil())))))), _)
  prim.has(p, ds, k, on(a0), [on(a1), on(a2), on(a3), on(a4), on(a5)], u, kf, has(ds, k, p, h), hf, hw, dat.and(a0, [on(a1), on(a2), on(a3), on(a4), on(a5)], d0, dat.and(a1, [on(a2), on(a3), on(a4), on(a5)], d1, dat.and(a2, [on(a3), on(a4), on(a5)], d2, dat.and(a3, [on(a4), on(a5)], d3, dat.and(a4, [on(a5)], d4, dat.and(a5, Nil{}, d5, {==})))))), du, g)

# The primitives
# --------------

def k.nat_add(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_add{}), +a: Nat, +b: Nat) -> Calls(ds, k, kf, li(D.K.nat(a), li(D.K.nat(b), nil())), D.K.nat(Nat.add(a, b))):
  two(Pm.Prim.nat_add{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(a), Ps.T.nat(b), Ps.T.nat(Nat.add(a, b)), D.K.nat(a), D.K.nat(b), D.K.nat(Nat.add(a, b)), Nu.val.nat(a), Nu.val.nat(b), Nu.val.nat(Nat.add(a, b)), Nu.dat.nat(a), Nu.dat.nat(b), Nu.dat.nat(Nat.add(a, b)), Ps.nat_add(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.nat_add{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))

def k.nat_sub(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_sub{}), +a: Nat, +b: Nat) -> Calls(ds, k, kf, li(D.K.nat(a), li(D.K.nat(b), nil())), D.K.nat(Nat.sub(a, b))):
  two(Pm.Prim.nat_sub{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(a), Ps.T.nat(b), Ps.T.nat(Nat.sub(a, b)), D.K.nat(a), D.K.nat(b), D.K.nat(Nat.sub(a, b)), Nu.val.nat(a), Nu.val.nat(b), Nu.val.nat(Nat.sub(a, b)), Nu.dat.nat(a), Nu.dat.nat(b), Nu.dat.nat(Nat.sub(a, b)), Ps.nat_sub(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.nat_sub{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))

def k.nat_mul(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_mul{}), +a: Nat, +b: Nat) -> Calls(ds, k, kf, li(D.K.nat(a), li(D.K.nat(b), nil())), D.K.nat(Nat.mul(a, b))):
  two(Pm.Prim.nat_mul{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(a), Ps.T.nat(b), Ps.T.nat(Nat.mul(a, b)), D.K.nat(a), D.K.nat(b), D.K.nat(Nat.mul(a, b)), Nu.val.nat(a), Nu.val.nat(b), Nu.val.nat(Nat.mul(a, b)), Nu.dat.nat(a), Nu.dat.nat(b), Nu.dat.nat(Nat.mul(a, b)), Ps.nat_mul(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.nat_mul{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))

def k.nat_divmod(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_divmod{}), +a: Nat, +b: Nat) -> Calls(ds, k, kf, li(D.K.nat(a), li(D.K.nat(b), nil())), Nu.Pair.of(D.K.nat(Nat.div(a, b)), D.K.nat(Nat.mod(a, b)))):
  two(Pm.Prim.nat_divmod{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(a), Ps.T.nat(b), Ps.T.both(Ps.T.nat(Nat.div(a, b)), Ps.T.nat(Nat.mod(a, b))), D.K.nat(a), D.K.nat(b), Nu.Pair.of(D.K.nat(Nat.div(a, b)), D.K.nat(Nat.mod(a, b))), Nu.val.nat(a), Nu.val.nat(b), Nu.val.both(Nat.div(a, b), Nat.mod(a, b)), Nu.dat.nat(a), Nu.dat.nat(b), Nu.dat.both(Nat.div(a, b), Nat.mod(a, b)), Ps.nat_divmod(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.nat_divmod{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))

def k.nat_min(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_min{}), +a: Nat, +b: Nat) -> Calls(ds, k, kf, li(D.K.nat(a), li(D.K.nat(b), nil())), D.K.nat(Nat.min(a, b))):
  two(Pm.Prim.nat_min{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(a), Ps.T.nat(b), Ps.T.nat(Nat.min(a, b)), D.K.nat(a), D.K.nat(b), D.K.nat(Nat.min(a, b)), Nu.val.nat(a), Nu.val.nat(b), Nu.val.nat(Nat.min(a, b)), Nu.dat.nat(a), Nu.dat.nat(b), Nu.dat.nat(Nat.min(a, b)), Ps.nat_min(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.nat_min{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))

def k.nat_max(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_max{}), +a: Nat, +b: Nat) -> Calls(ds, k, kf, li(D.K.nat(a), li(D.K.nat(b), nil())), D.K.nat(Nat.max(a, b))):
  two(Pm.Prim.nat_max{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(a), Ps.T.nat(b), Ps.T.nat(Nat.max(a, b)), D.K.nat(a), D.K.nat(b), D.K.nat(Nat.max(a, b)), Nu.val.nat(a), Nu.val.nat(b), Nu.val.nat(Nat.max(a, b)), Nu.dat.nat(a), Nu.dat.nat(b), Nu.dat.nat(Nat.max(a, b)), Ps.nat_max(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.nat_max{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))

def k.nat_double(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_double{}), +a: Nat) -> Calls(ds, k, kf, li(D.K.nat(a), nil()), D.K.nat(Nat.double(a))):
  one(Pm.Prim.nat_double{}, ds, k, kf, h, ns => {==}, Ps.T.nat(a), Ps.T.nat(Nat.double(a)), D.K.nat(a), D.K.nat(Nat.double(a)), Nu.val.nat(a), Nu.val.nat(Nat.double(a)), Nu.dat.nat(a), Nu.dat.nat(Nat.double(a)), Ps.nat_double(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.nat_double{}, h), Bk.Quan.Q1{}, {==}, a))

def k.nat_cmp(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_cmp{}), +a: Nat, +b: Nat) -> Calls(ds, k, kf, li(D.K.nat(a), li(D.K.nat(b), nil())), Nu.Cmp.val(Nat.cmp(a, b))):
  two(Pm.Prim.nat_cmp{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(a), Ps.T.nat(b), Ps.T.cmp(Nat.cmp(a, b)), D.K.nat(a), D.K.nat(b), Nu.Cmp.val(Nat.cmp(a, b)), Nu.val.nat(a), Nu.val.nat(b), Nu.val.cmp(Nat.cmp(a, b)), Nu.dat.nat(a), Nu.dat.nat(b), Nu.dat.cmp(Nat.cmp(a, b)), Ps.nat_cmp(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.nat_cmp{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))

def k.nat_is_eq(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_is_eq{}), +a: Nat, +b: Nat) -> Calls(ds, k, kf, li(D.K.nat(a), li(D.K.nat(b), nil())), D.K.bool(Nat.is_eq(a, b))):
  two(Pm.Prim.nat_is_eq{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(a), Ps.T.nat(b), Ps.T.bool(Nat.is_eq(a, b)), D.K.nat(a), D.K.nat(b), D.K.bool(Nat.is_eq(a, b)), Nu.val.nat(a), Nu.val.nat(b), Nu.val.bool(Nat.is_eq(a, b)), Nu.dat.nat(a), Nu.dat.nat(b), Nu.dat.bool(Nat.is_eq(a, b)), Ps.nat_is_eq(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.nat_is_eq{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))

def k.nat_is_ne(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_is_ne{}), +a: Nat, +b: Nat) -> Calls(ds, k, kf, li(D.K.nat(a), li(D.K.nat(b), nil())), D.K.bool(Nat.is_ne(a, b))):
  two(Pm.Prim.nat_is_ne{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(a), Ps.T.nat(b), Ps.T.bool(Nat.is_ne(a, b)), D.K.nat(a), D.K.nat(b), D.K.bool(Nat.is_ne(a, b)), Nu.val.nat(a), Nu.val.nat(b), Nu.val.bool(Nat.is_ne(a, b)), Nu.dat.nat(a), Nu.dat.nat(b), Nu.dat.bool(Nat.is_ne(a, b)), Ps.nat_is_ne(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.nat_is_ne{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))

def k.nat_is_lt(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_is_lt{}), +a: Nat, +b: Nat) -> Calls(ds, k, kf, li(D.K.nat(a), li(D.K.nat(b), nil())), D.K.bool(Nat.is_lt(a, b))):
  two(Pm.Prim.nat_is_lt{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(a), Ps.T.nat(b), Ps.T.bool(Nat.is_lt(a, b)), D.K.nat(a), D.K.nat(b), D.K.bool(Nat.is_lt(a, b)), Nu.val.nat(a), Nu.val.nat(b), Nu.val.bool(Nat.is_lt(a, b)), Nu.dat.nat(a), Nu.dat.nat(b), Nu.dat.bool(Nat.is_lt(a, b)), Ps.nat_is_lt(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.nat_is_lt{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))

def k.nat_is_le(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_is_le{}), +a: Nat, +b: Nat) -> Calls(ds, k, kf, li(D.K.nat(a), li(D.K.nat(b), nil())), D.K.bool(Nat.is_le(a, b))):
  two(Pm.Prim.nat_is_le{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(a), Ps.T.nat(b), Ps.T.bool(Nat.is_le(a, b)), D.K.nat(a), D.K.nat(b), D.K.bool(Nat.is_le(a, b)), Nu.val.nat(a), Nu.val.nat(b), Nu.val.bool(Nat.is_le(a, b)), Nu.dat.nat(a), Nu.dat.nat(b), Nu.dat.bool(Nat.is_le(a, b)), Ps.nat_is_le(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.nat_is_le{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))

def k.nat_is_gt(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_is_gt{}), +a: Nat, +b: Nat) -> Calls(ds, k, kf, li(D.K.nat(a), li(D.K.nat(b), nil())), D.K.bool(Nat.is_gt(a, b))):
  two(Pm.Prim.nat_is_gt{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(a), Ps.T.nat(b), Ps.T.bool(Nat.is_gt(a, b)), D.K.nat(a), D.K.nat(b), D.K.bool(Nat.is_gt(a, b)), Nu.val.nat(a), Nu.val.nat(b), Nu.val.bool(Nat.is_gt(a, b)), Nu.dat.nat(a), Nu.dat.nat(b), Nu.dat.bool(Nat.is_gt(a, b)), Ps.nat_is_gt(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.nat_is_gt{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))

def k.nat_is_ge(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_is_ge{}), +a: Nat, +b: Nat) -> Calls(ds, k, kf, li(D.K.nat(a), li(D.K.nat(b), nil())), D.K.bool(Nat.is_ge(a, b))):
  two(Pm.Prim.nat_is_ge{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(a), Ps.T.nat(b), Ps.T.bool(Nat.is_ge(a, b)), D.K.nat(a), D.K.nat(b), D.K.bool(Nat.is_ge(a, b)), Nu.val.nat(a), Nu.val.nat(b), Nu.val.bool(Nat.is_ge(a, b)), Nu.dat.nat(a), Nu.dat.nat(b), Nu.dat.bool(Nat.is_ge(a, b)), Ps.nat_is_ge(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.nat_is_ge{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))

def k.u32_add(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_add{}), +a: U32, +b: U32) -> Calls(ds, k, kf, li(D.K.u32(a), li(D.K.u32(b), nil())), D.K.u32(U32.add(a, b))):
  two(Pm.Prim.u32_add{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.u32(a), Ps.T.u32(b), Ps.T.u32(U32.add(a, b)), D.K.u32(a), D.K.u32(b), D.K.u32(U32.add(a, b)), Nu.val.u32(a), Nu.val.u32(b), Nu.val.u32(U32.add(a, b)), Nu.dat.u32(a), Nu.dat.u32(b), Nu.dat.u32(U32.add(a, b)), Ps.u32_add(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.u32_add{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))

def k.u32_sub(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_sub{}), +a: U32, +b: U32) -> Calls(ds, k, kf, li(D.K.u32(a), li(D.K.u32(b), nil())), D.K.u32(U32.sub(a, b))):
  two(Pm.Prim.u32_sub{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.u32(a), Ps.T.u32(b), Ps.T.u32(U32.sub(a, b)), D.K.u32(a), D.K.u32(b), D.K.u32(U32.sub(a, b)), Nu.val.u32(a), Nu.val.u32(b), Nu.val.u32(U32.sub(a, b)), Nu.dat.u32(a), Nu.dat.u32(b), Nu.dat.u32(U32.sub(a, b)), Ps.u32_sub(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.u32_sub{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))

def k.u32_mul(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_mul{}), +a: U32, +b: U32) -> Calls(ds, k, kf, li(D.K.u32(a), li(D.K.u32(b), nil())), D.K.u32(U32.mul(a, b))):
  two(Pm.Prim.u32_mul{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.u32(a), Ps.T.u32(b), Ps.T.u32(U32.mul(a, b)), D.K.u32(a), D.K.u32(b), D.K.u32(U32.mul(a, b)), Nu.val.u32(a), Nu.val.u32(b), Nu.val.u32(U32.mul(a, b)), Nu.dat.u32(a), Nu.dat.u32(b), Nu.dat.u32(U32.mul(a, b)), Ps.u32_mul(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.u32_mul{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))

def k.u32_div(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_div{}), +a: U32, +b: U32) -> Calls(ds, k, kf, li(D.K.u32(a), li(D.K.u32(b), nil())), D.K.u32(U32.div(a, b))):
  two(Pm.Prim.u32_div{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.u32(a), Ps.T.u32(b), Ps.T.u32(U32.div(a, b)), D.K.u32(a), D.K.u32(b), D.K.u32(U32.div(a, b)), Nu.val.u32(a), Nu.val.u32(b), Nu.val.u32(U32.div(a, b)), Nu.dat.u32(a), Nu.dat.u32(b), Nu.dat.u32(U32.div(a, b)), Ps.u32_div(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.u32_div{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))

def k.u32_mod(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_mod{}), +a: U32, +b: U32) -> Calls(ds, k, kf, li(D.K.u32(a), li(D.K.u32(b), nil())), D.K.u32(U32.mod(a, b))):
  two(Pm.Prim.u32_mod{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.u32(a), Ps.T.u32(b), Ps.T.u32(U32.mod(a, b)), D.K.u32(a), D.K.u32(b), D.K.u32(U32.mod(a, b)), Nu.val.u32(a), Nu.val.u32(b), Nu.val.u32(U32.mod(a, b)), Nu.dat.u32(a), Nu.dat.u32(b), Nu.dat.u32(U32.mod(a, b)), Ps.u32_mod(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.u32_mod{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))

def k.u32_and(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_and{}), +a: U32, +b: U32) -> Calls(ds, k, kf, li(D.K.u32(a), li(D.K.u32(b), nil())), D.K.u32(U32.and(a, b))):
  two(Pm.Prim.u32_and{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.u32(a), Ps.T.u32(b), Ps.T.u32(U32.and(a, b)), D.K.u32(a), D.K.u32(b), D.K.u32(U32.and(a, b)), Nu.val.u32(a), Nu.val.u32(b), Nu.val.u32(U32.and(a, b)), Nu.dat.u32(a), Nu.dat.u32(b), Nu.dat.u32(U32.and(a, b)), Ps.u32_and(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.u32_and{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))

def k.u32_or(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_or{}), +a: U32, +b: U32) -> Calls(ds, k, kf, li(D.K.u32(a), li(D.K.u32(b), nil())), D.K.u32(U32.or(a, b))):
  two(Pm.Prim.u32_or{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.u32(a), Ps.T.u32(b), Ps.T.u32(U32.or(a, b)), D.K.u32(a), D.K.u32(b), D.K.u32(U32.or(a, b)), Nu.val.u32(a), Nu.val.u32(b), Nu.val.u32(U32.or(a, b)), Nu.dat.u32(a), Nu.dat.u32(b), Nu.dat.u32(U32.or(a, b)), Ps.u32_or(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.u32_or{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))

def k.u32_xor(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_xor{}), +a: U32, +b: U32) -> Calls(ds, k, kf, li(D.K.u32(a), li(D.K.u32(b), nil())), D.K.u32(U32.xor(a, b))):
  two(Pm.Prim.u32_xor{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.u32(a), Ps.T.u32(b), Ps.T.u32(U32.xor(a, b)), D.K.u32(a), D.K.u32(b), D.K.u32(U32.xor(a, b)), Nu.val.u32(a), Nu.val.u32(b), Nu.val.u32(U32.xor(a, b)), Nu.dat.u32(a), Nu.dat.u32(b), Nu.dat.u32(U32.xor(a, b)), Ps.u32_xor(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.u32_xor{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))

def k.u32_min(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_min{}), +a: U32, +b: U32) -> Calls(ds, k, kf, li(D.K.u32(a), li(D.K.u32(b), nil())), D.K.u32(U32.min(a, b))):
  two(Pm.Prim.u32_min{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.u32(a), Ps.T.u32(b), Ps.T.u32(U32.min(a, b)), D.K.u32(a), D.K.u32(b), D.K.u32(U32.min(a, b)), Nu.val.u32(a), Nu.val.u32(b), Nu.val.u32(U32.min(a, b)), Nu.dat.u32(a), Nu.dat.u32(b), Nu.dat.u32(U32.min(a, b)), Ps.u32_min(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.u32_min{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))

def k.u32_max(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_max{}), +a: U32, +b: U32) -> Calls(ds, k, kf, li(D.K.u32(a), li(D.K.u32(b), nil())), D.K.u32(U32.max(a, b))):
  two(Pm.Prim.u32_max{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.u32(a), Ps.T.u32(b), Ps.T.u32(U32.max(a, b)), D.K.u32(a), D.K.u32(b), D.K.u32(U32.max(a, b)), Nu.val.u32(a), Nu.val.u32(b), Nu.val.u32(U32.max(a, b)), Nu.dat.u32(a), Nu.dat.u32(b), Nu.dat.u32(U32.max(a, b)), Ps.u32_max(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.u32_max{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))

def k.u32_not(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_not{}), +a: U32) -> Calls(ds, k, kf, li(D.K.u32(a), nil()), D.K.u32(U32.not(a))):
  one(Pm.Prim.u32_not{}, ds, k, kf, h, ns => {==}, Ps.T.u32(a), Ps.T.u32(U32.not(a)), D.K.u32(a), D.K.u32(U32.not(a)), Nu.val.u32(a), Nu.val.u32(U32.not(a)), Nu.dat.u32(a), Nu.dat.u32(U32.not(a)), Ps.u32_not(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.u32_not{}, h), Bk.Quan.Q1{}, {==}, a))

def k.u32_inc(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_inc{}), +a: U32) -> Calls(ds, k, kf, li(D.K.u32(a), nil()), D.K.u32(U32.inc(a))):
  one(Pm.Prim.u32_inc{}, ds, k, kf, h, ns => {==}, Ps.T.u32(a), Ps.T.u32(U32.inc(a)), D.K.u32(a), D.K.u32(U32.inc(a)), Nu.val.u32(a), Nu.val.u32(U32.inc(a)), Nu.dat.u32(a), Nu.dat.u32(U32.inc(a)), Ps.u32_inc(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.u32_inc{}, h), Bk.Quan.Q1{}, {==}, a))

def k.u32_shl(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_shl{}), +a: U32) -> Calls(ds, k, kf, li(D.K.u32(a), nil()), D.K.u32(U32.shl(a))):
  one(Pm.Prim.u32_shl{}, ds, k, kf, h, ns => {==}, Ps.T.u32(a), Ps.T.u32(U32.shl(a)), D.K.u32(a), D.K.u32(U32.shl(a)), Nu.val.u32(a), Nu.val.u32(U32.shl(a)), Nu.dat.u32(a), Nu.dat.u32(U32.shl(a)), Ps.u32_shl(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.u32_shl{}, h), Bk.Quan.Q1{}, {==}, a))

def k.u32_shr(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_shr{}), +a: U32) -> Calls(ds, k, kf, li(D.K.u32(a), nil()), D.K.u32(U32.shr(a))):
  one(Pm.Prim.u32_shr{}, ds, k, kf, h, ns => {==}, Ps.T.u32(a), Ps.T.u32(U32.shr(a)), D.K.u32(a), D.K.u32(U32.shr(a)), Nu.val.u32(a), Nu.val.u32(U32.shr(a)), Nu.dat.u32(a), Nu.dat.u32(U32.shr(a)), Ps.u32_shr(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.u32_shr{}, h), Bk.Quan.Q1{}, {==}, a))

def k.u32_shln(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_shln{}), +a: U32, +b: Nat) -> Calls(ds, k, kf, li(D.K.u32(a), li(D.K.nat(b), nil())), D.K.u32(U32.shln(a, b))):
  two(Pm.Prim.u32_shln{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.u32(a), Ps.T.nat(b), Ps.T.u32(U32.shln(a, b)), D.K.u32(a), D.K.nat(b), D.K.u32(U32.shln(a, b)), Nu.val.u32(a), Nu.val.nat(b), Nu.val.u32(U32.shln(a, b)), Nu.dat.u32(a), Nu.dat.nat(b), Nu.dat.u32(U32.shln(a, b)), Ps.u32_shln(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.u32_shln{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))

def k.u32_shrn(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_shrn{}), +a: U32, +b: Nat) -> Calls(ds, k, kf, li(D.K.u32(a), li(D.K.nat(b), nil())), D.K.u32(U32.shrn(a, b))):
  two(Pm.Prim.u32_shrn{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.u32(a), Ps.T.nat(b), Ps.T.u32(U32.shrn(a, b)), D.K.u32(a), D.K.nat(b), D.K.u32(U32.shrn(a, b)), Nu.val.u32(a), Nu.val.nat(b), Nu.val.u32(U32.shrn(a, b)), Nu.dat.u32(a), Nu.dat.nat(b), Nu.dat.u32(U32.shrn(a, b)), Ps.u32_shrn(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.u32_shrn{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))

def k.u32_cmp(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_cmp{}), +a: U32, +b: U32) -> Calls(ds, k, kf, li(D.K.u32(a), li(D.K.u32(b), nil())), Nu.Cmp.val(U32.cmp(a, b))):
  two(Pm.Prim.u32_cmp{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.u32(a), Ps.T.u32(b), Ps.T.cmp(U32.cmp(a, b)), D.K.u32(a), D.K.u32(b), Nu.Cmp.val(U32.cmp(a, b)), Nu.val.u32(a), Nu.val.u32(b), Nu.val.cmp(U32.cmp(a, b)), Nu.dat.u32(a), Nu.dat.u32(b), Nu.dat.cmp(U32.cmp(a, b)), Ps.u32_cmp(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.u32_cmp{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))

def k.u32_is_eq(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_is_eq{}), +a: U32, +b: U32) -> Calls(ds, k, kf, li(D.K.u32(a), li(D.K.u32(b), nil())), D.K.bool(U32.is_eq(a, b))):
  two(Pm.Prim.u32_is_eq{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.u32(a), Ps.T.u32(b), Ps.T.bool(U32.is_eq(a, b)), D.K.u32(a), D.K.u32(b), D.K.bool(U32.is_eq(a, b)), Nu.val.u32(a), Nu.val.u32(b), Nu.val.bool(U32.is_eq(a, b)), Nu.dat.u32(a), Nu.dat.u32(b), Nu.dat.bool(U32.is_eq(a, b)), Ps.u32_is_eq(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.u32_is_eq{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))

def k.u32_is_ne(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_is_ne{}), +a: U32, +b: U32) -> Calls(ds, k, kf, li(D.K.u32(a), li(D.K.u32(b), nil())), D.K.bool(U32.is_ne(a, b))):
  two(Pm.Prim.u32_is_ne{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.u32(a), Ps.T.u32(b), Ps.T.bool(U32.is_ne(a, b)), D.K.u32(a), D.K.u32(b), D.K.bool(U32.is_ne(a, b)), Nu.val.u32(a), Nu.val.u32(b), Nu.val.bool(U32.is_ne(a, b)), Nu.dat.u32(a), Nu.dat.u32(b), Nu.dat.bool(U32.is_ne(a, b)), Ps.u32_is_ne(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.u32_is_ne{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))

def k.u32_is_lt(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_is_lt{}), +a: U32, +b: U32) -> Calls(ds, k, kf, li(D.K.u32(a), li(D.K.u32(b), nil())), D.K.bool(U32.is_lt(a, b))):
  two(Pm.Prim.u32_is_lt{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.u32(a), Ps.T.u32(b), Ps.T.bool(U32.is_lt(a, b)), D.K.u32(a), D.K.u32(b), D.K.bool(U32.is_lt(a, b)), Nu.val.u32(a), Nu.val.u32(b), Nu.val.bool(U32.is_lt(a, b)), Nu.dat.u32(a), Nu.dat.u32(b), Nu.dat.bool(U32.is_lt(a, b)), Ps.u32_is_lt(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.u32_is_lt{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))

def k.u32_is_le(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_is_le{}), +a: U32, +b: U32) -> Calls(ds, k, kf, li(D.K.u32(a), li(D.K.u32(b), nil())), D.K.bool(U32.is_le(a, b))):
  two(Pm.Prim.u32_is_le{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.u32(a), Ps.T.u32(b), Ps.T.bool(U32.is_le(a, b)), D.K.u32(a), D.K.u32(b), D.K.bool(U32.is_le(a, b)), Nu.val.u32(a), Nu.val.u32(b), Nu.val.bool(U32.is_le(a, b)), Nu.dat.u32(a), Nu.dat.u32(b), Nu.dat.bool(U32.is_le(a, b)), Ps.u32_is_le(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.u32_is_le{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))

def k.u32_is_gt(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_is_gt{}), +a: U32, +b: U32) -> Calls(ds, k, kf, li(D.K.u32(a), li(D.K.u32(b), nil())), D.K.bool(U32.is_gt(a, b))):
  two(Pm.Prim.u32_is_gt{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.u32(a), Ps.T.u32(b), Ps.T.bool(U32.is_gt(a, b)), D.K.u32(a), D.K.u32(b), D.K.bool(U32.is_gt(a, b)), Nu.val.u32(a), Nu.val.u32(b), Nu.val.bool(U32.is_gt(a, b)), Nu.dat.u32(a), Nu.dat.u32(b), Nu.dat.bool(U32.is_gt(a, b)), Ps.u32_is_gt(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.u32_is_gt{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))

def k.u32_is_ge(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_is_ge{}), +a: U32, +b: U32) -> Calls(ds, k, kf, li(D.K.u32(a), li(D.K.u32(b), nil())), D.K.bool(U32.is_ge(a, b))):
  two(Pm.Prim.u32_is_ge{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.u32(a), Ps.T.u32(b), Ps.T.bool(U32.is_ge(a, b)), D.K.u32(a), D.K.u32(b), D.K.bool(U32.is_ge(a, b)), Nu.val.u32(a), Nu.val.u32(b), Nu.val.bool(U32.is_ge(a, b)), Nu.dat.u32(a), Nu.dat.u32(b), Nu.dat.bool(U32.is_ge(a, b)), Ps.u32_is_ge(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.u32_is_ge{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))

def k.u32_is_zero(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_is_zero{}), +a: U32) -> Calls(ds, k, kf, li(D.K.u32(a), nil()), D.K.bool(U32.is_zero(a))):
  one(Pm.Prim.u32_is_zero{}, ds, k, kf, h, ns => {==}, Ps.T.u32(a), Ps.T.bool(U32.is_zero(a)), D.K.u32(a), D.K.bool(U32.is_zero(a)), Nu.val.u32(a), Nu.val.bool(U32.is_zero(a)), Nu.dat.u32(a), Nu.dat.bool(U32.is_zero(a)), Ps.u32_is_zero(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.u32_is_zero{}, h), Bk.Quan.Q1{}, {==}, a))

def k.u32_to_nat(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_to_nat{}), +a: U32) -> Calls(ds, k, kf, li(D.K.u32(a), nil()), D.K.nat(U32.to_nat(a))):
  one(Pm.Prim.u32_to_nat{}, ds, k, kf, h, ns => {==}, Ps.T.u32(a), Ps.T.nat(U32.to_nat(a)), D.K.u32(a), D.K.nat(U32.to_nat(a)), Nu.val.u32(a), Nu.val.nat(U32.to_nat(a)), Nu.dat.u32(a), Nu.dat.nat(U32.to_nat(a)), Ps.u32_to_nat(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.u32_to_nat{}, h), Bk.Quan.Q1{}, {==}, a))

def k.u32_popcount(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_popcount{}), +a: U32) -> Calls(ds, k, kf, li(D.K.u32(a), nil()), D.K.nat(U32.popcount(a))):
  one(Pm.Prim.u32_popcount{}, ds, k, kf, h, ns => {==}, Ps.T.u32(a), Ps.T.nat(U32.popcount(a)), D.K.u32(a), D.K.nat(U32.popcount(a)), Nu.val.u32(a), Nu.val.nat(U32.popcount(a)), Nu.dat.u32(a), Nu.dat.nat(U32.popcount(a)), Ps.u32_popcount(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.u32_popcount{}, h), Bk.Quan.Q1{}, {==}, a))

def k.u32_ctz(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_ctz{}), +a: U32) -> Calls(ds, k, kf, li(D.K.u32(a), nil()), D.K.nat(U32.ctz(a))):
  one(Pm.Prim.u32_ctz{}, ds, k, kf, h, ns => {==}, Ps.T.u32(a), Ps.T.nat(U32.ctz(a)), D.K.u32(a), D.K.nat(U32.ctz(a)), Nu.val.u32(a), Nu.val.nat(U32.ctz(a)), Nu.dat.u32(a), Nu.dat.nat(U32.ctz(a)), Ps.u32_ctz(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.u32_ctz{}, h), Bk.Quan.Q1{}, {==}, a))

def k.u32_log2(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_log2{}), +a: U32) -> Calls(ds, k, kf, li(D.K.u32(a), nil()), D.K.nat(U32.log2(a))):
  one(Pm.Prim.u32_log2{}, ds, k, kf, h, ns => {==}, Ps.T.u32(a), Ps.T.nat(U32.log2(a)), D.K.u32(a), D.K.nat(U32.log2(a)), Nu.val.u32(a), Nu.val.nat(U32.log2(a)), Nu.dat.u32(a), Nu.dat.nat(U32.log2(a)), Ps.u32_log2(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.u32_log2{}, h), Bk.Quan.Q1{}, {==}, a))

def k.u32_from_nat(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_from_nat{}), +a: Nat) -> Calls(ds, k, kf, li(D.K.nat(a), nil()), D.K.u32(U32.from_nat(a))):
  one(Pm.Prim.u32_from_nat{}, ds, k, kf, h, ns => {==}, Ps.T.nat(a), Ps.T.u32(U32.from_nat(a)), D.K.nat(a), D.K.u32(U32.from_nat(a)), Nu.val.nat(a), Nu.val.u32(U32.from_nat(a)), Nu.dat.nat(a), Nu.dat.u32(U32.from_nat(a)), Ps.u32_from_nat(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.u32_from_nat{}, h), Bk.Quan.Q1{}, {==}, a))

def k.byte_is_eq(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.byte_is_eq{}), +a: Word(8n), +b: Word(8n)) -> Calls(ds, k, kf, li(D.K.word(8n, a), li(D.K.word(8n, b), nil())), D.K.bool(Sd.Byte.is_eq(a, b))):
  two(Pm.Prim.byte_is_eq{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.byte(a), Ps.T.byte(b), Ps.T.bool(Sd.Byte.is_eq(a, b)), D.K.word(8n, a), D.K.word(8n, b), D.K.bool(Sd.Byte.is_eq(a, b)), Nu.val.word(8n, a), Nu.val.word(8n, b), Nu.val.bool(Sd.Byte.is_eq(a, b)), Nu.dat.word(8n, a), Nu.dat.word(8n, b), Nu.dat.bool(Sd.Byte.is_eq(a, b)), Ps.byte_is_eq(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.byte_is_eq{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))

def k.byte_from_u32(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.byte_from_u32{}), +a: U32) -> Calls(ds, k, kf, li(D.K.u32(a), nil()), D.K.word(8n, Sd.Byte.from_u32(a))):
  one(Pm.Prim.byte_from_u32{}, ds, k, kf, h, ns => {==}, Ps.T.u32(a), Ps.T.byte(Sd.Byte.from_u32(a)), D.K.u32(a), D.K.word(8n, Sd.Byte.from_u32(a)), Nu.val.u32(a), Nu.val.word(8n, Sd.Byte.from_u32(a)), Nu.dat.u32(a), Nu.dat.word(8n, Sd.Byte.from_u32(a)), Ps.byte_from_u32(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.byte_from_u32{}, h), Bk.Quan.Q1{}, {==}, a))

def k.byte_to_u32(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.byte_to_u32{}), +a: Word(8n)) -> Calls(ds, k, kf, li(D.K.word(8n, a), nil()), D.K.u32(Sd.Byte.to_u32(a))):
  one(Pm.Prim.byte_to_u32{}, ds, k, kf, h, ns => {==}, Ps.T.byte(a), Ps.T.u32(Sd.Byte.to_u32(a)), D.K.word(8n, a), D.K.u32(Sd.Byte.to_u32(a)), Nu.val.word(8n, a), Nu.val.u32(Sd.Byte.to_u32(a)), Nu.dat.word(8n, a), Nu.dat.u32(Sd.Byte.to_u32(a)), Ps.byte_to_u32(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.byte_to_u32{}, h), Bk.Quan.Q1{}, {==}, a))

def k.word_cmp(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.word_cmp{}), +n: Nat, +v: Word(n), +w: Word(n)) -> Calls(ds, k, kf, li(D.K.nat(n), li(D.K.word(n, v), li(D.K.word(n, w), nil()))), Nu.Cmp.val(Word.cmp(n, v, w))):
  three(Pm.Prim.word_cmp{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(n), Ps.T.word(n, v), Ps.T.word(n, w), Ps.T.cmp(Word.cmp(n, v, w)), D.K.nat(n), D.K.word(n, v), D.K.word(n, w), Nu.Cmp.val(Word.cmp(n, v, w)),
    Nu.val.nat(n), Nu.val.word(n, v), Nu.val.word(n, w), Nu.val.cmp(Word.cmp(n, v, w)), Nu.dat.nat(n), Nu.dat.word(n, v), Nu.dat.word(n, w), Nu.dat.cmp(Word.cmp(n, v, w)),
    Ps.word_cmp(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.word_cmp{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, n, v, w))

def k.word_to_nat(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.word_to_nat{}), +n: Nat, +w: Word(n)) -> Calls(ds, k, kf, li(D.K.nat(n), li(D.K.word(n, w), nil())), D.K.nat(Word.to_nat(n, w))):
  two(Pm.Prim.word_to_nat{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(n), Ps.T.word(n, w), Ps.T.nat(Word.to_nat(n, w)), D.K.nat(n), D.K.word(n, w), D.K.nat(Word.to_nat(n, w)),
    Nu.val.nat(n), Nu.val.word(n, w), Nu.val.nat(Word.to_nat(n, w)), Nu.dat.nat(n), Nu.dat.word(n, w), Nu.dat.nat(Word.to_nat(n, w)),
    Ps.word_to_nat(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.word_to_nat{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, n, w))

def k.word_and(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.word_and{}), +n: Nat, +v: Word(n), +w: Word(n)) -> Calls(ds, k, kf, li(D.K.nat(n), li(D.K.word(n, v), li(D.K.word(n, w), nil()))), D.K.word(n, Word.and(n, v, w))):
  three(Pm.Prim.word_and{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(n), Ps.T.word(n, v), Ps.T.word(n, w), Ps.T.word(n, Word.and(n, v, w)), D.K.nat(n), D.K.word(n, v), D.K.word(n, w), D.K.word(n, Word.and(n, v, w)), Nu.val.nat(n), Nu.val.word(n, v), Nu.val.word(n, w), Nu.val.word(n, Word.and(n, v, w)), Nu.dat.nat(n), Nu.dat.word(n, v), Nu.dat.word(n, w), Nu.dat.word(n, Word.and(n, v, w)),
    Ps.word_and(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.word_and{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, n, v, w))

def k.word_or(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.word_or{}), +n: Nat, +v: Word(n), +w: Word(n)) -> Calls(ds, k, kf, li(D.K.nat(n), li(D.K.word(n, v), li(D.K.word(n, w), nil()))), D.K.word(n, Word.or(n, v, w))):
  three(Pm.Prim.word_or{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(n), Ps.T.word(n, v), Ps.T.word(n, w), Ps.T.word(n, Word.or(n, v, w)), D.K.nat(n), D.K.word(n, v), D.K.word(n, w), D.K.word(n, Word.or(n, v, w)), Nu.val.nat(n), Nu.val.word(n, v), Nu.val.word(n, w), Nu.val.word(n, Word.or(n, v, w)), Nu.dat.nat(n), Nu.dat.word(n, v), Nu.dat.word(n, w), Nu.dat.word(n, Word.or(n, v, w)),
    Ps.word_or(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.word_or{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, n, v, w))

def k.word_xor(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.word_xor{}), +n: Nat, +v: Word(n), +w: Word(n)) -> Calls(ds, k, kf, li(D.K.nat(n), li(D.K.word(n, v), li(D.K.word(n, w), nil()))), D.K.word(n, Word.xor(n, v, w))):
  three(Pm.Prim.word_xor{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(n), Ps.T.word(n, v), Ps.T.word(n, w), Ps.T.word(n, Word.xor(n, v, w)), D.K.nat(n), D.K.word(n, v), D.K.word(n, w), D.K.word(n, Word.xor(n, v, w)), Nu.val.nat(n), Nu.val.word(n, v), Nu.val.word(n, w), Nu.val.word(n, Word.xor(n, v, w)), Nu.dat.nat(n), Nu.dat.word(n, v), Nu.dat.word(n, w), Nu.dat.word(n, Word.xor(n, v, w)),
    Ps.word_xor(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.word_xor{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, n, v, w))

def k.word_add(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.word_add{}), +n: Nat, +v: Word(n), +w: Word(n)) -> Calls(ds, k, kf, li(D.K.nat(n), li(D.K.word(n, v), li(D.K.word(n, w), nil()))), D.K.word(n, Word.add(n, v, w))):
  three(Pm.Prim.word_add{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(n), Ps.T.word(n, v), Ps.T.word(n, w), Ps.T.word(n, Word.add(n, v, w)), D.K.nat(n), D.K.word(n, v), D.K.word(n, w), D.K.word(n, Word.add(n, v, w)), Nu.val.nat(n), Nu.val.word(n, v), Nu.val.word(n, w), Nu.val.word(n, Word.add(n, v, w)), Nu.dat.nat(n), Nu.dat.word(n, v), Nu.dat.word(n, w), Nu.dat.word(n, Word.add(n, v, w)),
    Ps.word_add(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.word_add{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, n, v, w))

def k.word_sub(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.word_sub{}), +n: Nat, +v: Word(n), +w: Word(n)) -> Calls(ds, k, kf, li(D.K.nat(n), li(D.K.word(n, v), li(D.K.word(n, w), nil()))), D.K.word(n, Word.sub(n, v, w))):
  three(Pm.Prim.word_sub{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(n), Ps.T.word(n, v), Ps.T.word(n, w), Ps.T.word(n, Word.sub(n, v, w)), D.K.nat(n), D.K.word(n, v), D.K.word(n, w), D.K.word(n, Word.sub(n, v, w)), Nu.val.nat(n), Nu.val.word(n, v), Nu.val.word(n, w), Nu.val.word(n, Word.sub(n, v, w)), Nu.dat.nat(n), Nu.dat.word(n, v), Nu.dat.word(n, w), Nu.dat.word(n, Word.sub(n, v, w)),
    Ps.word_sub(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.word_sub{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, n, v, w))

def k.word_mul(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.word_mul{}), +n: Nat, +v: Word(n), +w: Word(n)) -> Calls(ds, k, kf, li(D.K.nat(n), li(D.K.word(n, v), li(D.K.word(n, w), nil()))), D.K.word(n, Word.mul(n, v, w))):
  three(Pm.Prim.word_mul{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(n), Ps.T.word(n, v), Ps.T.word(n, w), Ps.T.word(n, Word.mul(n, v, w)), D.K.nat(n), D.K.word(n, v), D.K.word(n, w), D.K.word(n, Word.mul(n, v, w)), Nu.val.nat(n), Nu.val.word(n, v), Nu.val.word(n, w), Nu.val.word(n, Word.mul(n, v, w)), Nu.dat.nat(n), Nu.dat.word(n, v), Nu.dat.word(n, w), Nu.dat.word(n, Word.mul(n, v, w)),
    Ps.word_mul(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.word_mul{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, n, v, w))

def k.word_not(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.word_not{}), +n: Nat, +w: Word(n)) -> Calls(ds, k, kf, li(D.K.nat(n), li(D.K.word(n, w), nil())), D.K.word(n, Word.not(n, w))):
  two(Pm.Prim.word_not{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(n), Ps.T.word(n, w), Ps.T.word(n, Word.not(n, w)), D.K.nat(n), D.K.word(n, w), D.K.word(n, Word.not(n, w)), Nu.val.nat(n), Nu.val.word(n, w), Nu.val.word(n, Word.not(n, w)), Nu.dat.nat(n), Nu.dat.word(n, w), Nu.dat.word(n, Word.not(n, w)),
    Ps.word_not(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.word_not{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, n, w))

def k.word_inc(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.word_inc{}), +n: Nat, +w: Word(n)) -> Calls(ds, k, kf, li(D.K.nat(n), li(D.K.word(n, w), nil())), D.K.word(n, Word.inc(n, w))):
  two(Pm.Prim.word_inc{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(n), Ps.T.word(n, w), Ps.T.word(n, Word.inc(n, w)), D.K.nat(n), D.K.word(n, w), D.K.word(n, Word.inc(n, w)), Nu.val.nat(n), Nu.val.word(n, w), Nu.val.word(n, Word.inc(n, w)), Nu.dat.nat(n), Nu.dat.word(n, w), Nu.dat.word(n, Word.inc(n, w)),
    Ps.word_inc(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.word_inc{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, n, w))

def k.word_shl(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.word_shl{}), +n: Nat, +w: Word(n)) -> Calls(ds, k, kf, li(D.K.nat(n), li(D.K.word(n, w), nil())), D.K.word(n, Word.shl(n, w))):
  two(Pm.Prim.word_shl{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(n), Ps.T.word(n, w), Ps.T.word(n, Word.shl(n, w)), D.K.nat(n), D.K.word(n, w), D.K.word(n, Word.shl(n, w)), Nu.val.nat(n), Nu.val.word(n, w), Nu.val.word(n, Word.shl(n, w)), Nu.dat.nat(n), Nu.dat.word(n, w), Nu.dat.word(n, Word.shl(n, w)),
    Ps.word_shl(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.word_shl{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, n, w))

def k.word_shr(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.word_shr{}), +n: Nat, +w: Word(n)) -> Calls(ds, k, kf, li(D.K.nat(n), li(D.K.word(n, w), nil())), D.K.word(n, Word.shr(n, w))):
  two(Pm.Prim.word_shr{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(n), Ps.T.word(n, w), Ps.T.word(n, Word.shr(n, w)), D.K.nat(n), D.K.word(n, w), D.K.word(n, Word.shr(n, w)), Nu.val.nat(n), Nu.val.word(n, w), Nu.val.word(n, Word.shr(n, w)), Nu.dat.nat(n), Nu.dat.word(n, w), Nu.dat.word(n, Word.shr(n, w)),
    Ps.word_shr(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.word_shr{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, n, w))

def k.word_adc(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.word_adc{}), +n: Nat, +v: Word(n), +w: Word(n), +f: Bool, +c: Bool) -> Calls(ds, k, kf, li(D.K.nat(n), li(D.K.word(n, v), li(D.K.word(n, w), li(D.K.bool(f), li(D.K.ctor(Pm.Name.adc(), Cd.Val.nil{}), li(D.K.bool(c), nil())))))), D.K.word(n, Word.adc(n, v, w, f, c))):
  six(Pm.Prim.word_adc{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(n), Ps.T.word(n, v), Ps.T.word(n, w), Ps.T.bool(f), Ps.T.adc(), Ps.T.bool(c), Ps.T.word(n, Word.adc(n, v, w, f, c)), D.K.nat(n), D.K.word(n, v), D.K.word(n, w), D.K.bool(f), D.K.ctor(Pm.Name.adc(), Cd.Val.nil{}), D.K.bool(c), D.K.word(n, Word.adc(n, v, w, f, c)), Nu.val.nat(n), Nu.val.word(n, v), Nu.val.word(n, w), Nu.val.bool(f), {==}, Nu.val.bool(c), Nu.val.word(n, Word.adc(n, v, w, f, c)), Nu.dat.nat(n), Nu.dat.word(n, v), Nu.dat.word(n, w), Nu.dat.bool(f), {==}, Nu.dat.bool(c), Nu.dat.word(n, Word.adc(n, v, w, f, c)),
    Ps.word_adc(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.word_adc{}, h), n, v, w, f, c))

def k.word_mul_go(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.word_mul_go{}), +n: Nat, +m: Nat, +v: Word(m), +w: Word(n), +c: Word(n)) -> Calls(ds, k, kf, li(D.K.nat(n), li(D.K.nat(m), li(D.K.word(m, v), li(D.K.word(n, w), li(D.K.word(n, c), nil()))))), D.K.word(n, Word.mul.go(n, m, v, w, c))):
  five(Pm.Prim.word_mul_go{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(n), Ps.T.nat(m), Ps.T.word(m, v), Ps.T.word(n, w), Ps.T.word(n, c), Ps.T.word(n, Word.mul.go(n, m, v, w, c)), D.K.nat(n), D.K.nat(m), D.K.word(m, v), D.K.word(n, w), D.K.word(n, c), D.K.word(n, Word.mul.go(n, m, v, w, c)), Nu.val.nat(n), Nu.val.nat(m), Nu.val.word(m, v), Nu.val.word(n, w), Nu.val.word(n, c), Nu.val.word(n, Word.mul.go(n, m, v, w, c)), Nu.dat.nat(n), Nu.dat.nat(m), Nu.dat.word(m, v), Nu.dat.word(n, w), Nu.dat.word(n, c), Nu.dat.word(n, Word.mul.go(n, m, v, w, c)),
    Ps.word_mul_go(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.word_mul_go{}, h), n, m, v, w, c))

def k.word_pad(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.word_pad{}), +n: Nat, +m: Nat, +w: Word(n)) -> Calls(ds, k, kf, li(D.K.nat(n), li(D.K.nat(m), li(D.K.word(n, w), nil()))), D.K.word(Nat.add(n, m), Sd.Word.pad(n, m, w))):
  three(Pm.Prim.word_pad{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(n), Ps.T.nat(m), Ps.T.word(n, w), Ps.T.word(Nat.add(n, m), Sd.Word.pad(n, m, w)), D.K.nat(n), D.K.nat(m), D.K.word(n, w), D.K.word(Nat.add(n, m), Sd.Word.pad(n, m, w)), Nu.val.nat(n), Nu.val.nat(m), Nu.val.word(n, w), Nu.val.word(Nat.add(n, m), Sd.Word.pad(n, m, w)), Nu.dat.nat(n), Nu.dat.nat(m), Nu.dat.word(n, w), Nu.dat.word(Nat.add(n, m), Sd.Word.pad(n, m, w)),
    Ps.word_pad(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.word_pad{}, h), n, m, w))

def k.word_low(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.word_low{}), +n: Nat, +m: Nat, +w: Word(Nat.add(n, m))) -> Calls(ds, k, kf, li(D.K.nat(n), li(D.K.nat(m), li(D.K.word(Nat.add(n, m), w), nil()))), D.K.word(n, Sd.Word.low(n, m, w))):
  three(Pm.Prim.word_low{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(n), Ps.T.nat(m), Ps.T.word(Nat.add(n, m), w), Ps.T.word(n, Sd.Word.low(n, m, w)), D.K.nat(n), D.K.nat(m), D.K.word(Nat.add(n, m), w), D.K.word(n, Sd.Word.low(n, m, w)), Nu.val.nat(n), Nu.val.nat(m), Nu.val.word(Nat.add(n, m), w), Nu.val.word(n, Sd.Word.low(n, m, w)), Nu.dat.nat(n), Nu.dat.nat(m), Nu.dat.word(Nat.add(n, m), w), Nu.dat.word(n, Sd.Word.low(n, m, w)),
    Ps.word_low(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.word_low{}, h), n, m, w))

def k.nat_divmod_go(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_divmod_go{}), +a: Nat, +b: Nat) -> Calls(ds, k, kf, li(D.K.nat(a), li(D.K.nat(b), li(D.K.nat(0n), li(D.K.nat(0n), nil())))), Nu.Pair.of(D.K.nat(Nat.div(a, 1n+b)), D.K.nat(Nat.mod(a, 1n+b)))):
  four(Pm.Prim.nat_divmod_go{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(a), Ps.T.nat(b), Ps.T.nat(0n), Ps.T.nat(0n), Ps.T.both(Ps.T.nat(Nat.div(a, 1n+b)), Ps.T.nat(Nat.mod(a, 1n+b))), D.K.nat(a), D.K.nat(b), D.K.nat(0n), D.K.nat(0n), Nu.Pair.of(D.K.nat(Nat.div(a, 1n+b)), D.K.nat(Nat.mod(a, 1n+b))), Nu.val.nat(a), Nu.val.nat(b), Nu.val.nat(0n), Nu.val.nat(0n), Nu.val.both(Nat.div(a, 1n+b), Nat.mod(a, 1n+b)), Nu.dat.nat(a), Nu.dat.nat(b), Nu.dat.nat(0n), Nu.dat.nat(0n), Nu.dat.both(Nat.div(a, 1n+b), Nat.mod(a, 1n+b)),
    Ps.nat_divmod_go(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.nat_divmod_go{}, h), a, b))

def k.u32_divmod_go(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_divmod_go{}), +v: Word(32n), +b: U32, +h0: {U32.is_zero(b) == False{} : Bool}) -> Calls(ds, k, kf, li(D.K.nat(32n), li(D.K.word(32n, v), li(D.K.u32(b), nil()))), Nu.Pair.of(D.K.word(32n, Ps.Bits(U32.div(U32{v}, b))), D.K.u32(U32.mod(U32{v}, b)))):
  three(Pm.Prim.u32_divmod_go{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(32n), Ps.T.word(32n, v), Ps.T.u32(b), Ps.T.both(Ps.T.word(32n, Ps.Bits(U32.div(U32{v}, b))), Ps.T.u32(U32.mod(U32{v}, b))), D.K.nat(32n), D.K.word(32n, v), D.K.u32(b), Nu.Pair.of(D.K.word(32n, Ps.Bits(U32.div(U32{v}, b))), D.K.u32(U32.mod(U32{v}, b))), Nu.val.nat(32n), Nu.val.word(32n, v), Nu.val.u32(b), Nu.val.parts(Ps.Bits(U32.div(U32{v}, b)), U32.mod(U32{v}, b)), Nu.dat.nat(32n), Nu.dat.word(32n, v), Nu.dat.u32(b), Nu.dat.parts(Ps.Bits(U32.div(U32{v}, b)), U32.mod(U32{v}, b)),
    Ps.u32_divmod_go(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.u32_divmod_go{}, h), v, b, h0))
