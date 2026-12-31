# Calls: the call of a primitive in K
# ===================================
#
# A def that Prims takes for the primitive p has the body of p. So all its arguments
# are live, and K gives for its call what Eval gives (one, two, three).

import Base
import ../../../Shared/proofs/kit.bend as Kt
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Book/proofs/view_term.bend as Tv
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
import ../../../Shared/proofs/nums.bend as Nms

# From Eval to K
# --------------

def q1.whole(t: Bk.Term, +h: Nu.Dat(t)) -> Wp.Whole(Sp.Val.of(t)):
  match t:
    case Bk.Term.Lab{_}: {==}
    case Bk.Term.Rfl{}: {==}
    case Bk.Term.Tup{Bk.Quan.Q1{}, +a, +b}:
      %Equal.sym(Cd.Val, W.Val.all(Sp.Val.of(a)), Sp.Val.of(a), q1.whole(a, K.and.l(Nu.is_q1(a), Nu.is_q1(b), h))) : {Cd.Val.tup{Bk.Quan.Q1{}, _, W.Val.all(Sp.Val.of(b))} == Cd.Val.tup{Bk.Quan.Q1{}, Sp.Val.of(a), Sp.Val.of(b)} : Cd.Val}
      %Equal.sym(Cd.Val, W.Val.all(Sp.Val.of(b)), Sp.Val.of(b), q1.whole(b, K.and.r(Nu.is_q1(a), Nu.is_q1(b), h))) : {Cd.Val.tup{Bk.Quan.Q1{}, Sp.Val.of(a), _} == Cd.Val.tup{Bk.Quan.Q1{}, Sp.Val.of(a), Sp.Val.of(b)} : Cd.Val}
      {==}
    case Bk.Term.Tup{Bk.Quan.Q0{}, +a, +b}: K.ff(Wp.Whole(Sp.Val.of(Bk.Term.Tup{Bk.Quan.Q0{}, a, b})), h)
    case Bk.Term.Tup{Bk.Quan.Q2{}, +a, +b}: K.ff(Wp.Whole(Sp.Val.of(Bk.Term.Tup{Bk.Quan.Q2{}, a, b})), h)
    case Bk.Term.Var{+t0}: K.ff(Wp.Whole(Sp.Val.of(Bk.Term.Var{t0})), h)
    case Bk.Term.Ref{+t0}: K.ff(Wp.Whole(Sp.Val.of(Bk.Term.Ref{t0})), h)
    case Bk.Term.Ann{+t0, +t1}: K.ff(Wp.Whole(Sp.Val.of(Bk.Term.Ann{t0, t1})), h)
    case Bk.Term.Let{+t0, +t1, +t2}: K.ff(Wp.Whole(Sp.Val.of(Bk.Term.Let{t0, t1, t2})), h)
    case Bk.Term.Typ{+t0}: K.ff(Wp.Whole(Sp.Val.of(Bk.Term.Typ{t0})), h)
    case Bk.Term.Min{+t0, +t1}: K.ff(Wp.Whole(Sp.Val.of(Bk.Term.Min{t0, t1})), h)
    case Bk.Term.All{+t0, +t1, +t2}: K.ff(Wp.Whole(Sp.Val.of(Bk.Term.All{t0, t1, t2})), h)
    case Bk.Term.Lam{+t0, +t1}: K.ff(Wp.Whole(Sp.Val.of(Bk.Term.Lam{t0, t1})), h)
    case Bk.Term.App{+t0, +t1, +t2}: K.ff(Wp.Whole(Sp.Val.of(Bk.Term.App{t0, t1, t2})), h)
    case Bk.Term.Sig{+t0, +t1, +t2}: K.ff(Wp.Whole(Sp.Val.of(Bk.Term.Sig{t0, t1, t2})), h)
    case Bk.Term.Prj{+t0}: K.ff(Wp.Whole(Sp.Val.of(Bk.Term.Prj{t0})), h)
    case Bk.Term.Enu{+t0}: K.ff(Wp.Whole(Sp.Val.of(Bk.Term.Enu{t0})), h)
    case Bk.Term.Mat{+t0, +t1, +t2}: K.ff(Wp.Whole(Sp.Val.of(Bk.Term.Mat{t0, t1, t2})), h)
    case Bk.Term.Efq{}: K.ff(Wp.Whole(Sp.Val.of(Bk.Term.Efq{})), h)
    case Bk.Term.Eql{+t0, +t1, +t2}: K.ff(Wp.Whole(Sp.Val.of(Bk.Term.Eql{t0, t1, t2})), h)
    case Bk.Term.Rwt{+t0, +t1, +t2}: K.ff(Wp.Whole(Sp.Val.of(Bk.Term.Rwt{t0, t1, t2})), h)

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
      +ff2 = {Kt.sym_trans(Maybe<&2, Cd.Def>, W.Df.whole(Cd.Def.find(kd, k)), Cd.Def.find(W.Defs.whole(kd), k), Some{Cd.Def.fun{k, Nv.Term.is_dead_fun(v), Cd.Code.whole(c)}},
        W.find(kd, k), Equal.cong(Maybe<&2, Cd.Def>, Maybe<&2, Cd.Def>, z => W.Df.whole(z), Cd.Def.find(kd, k), Some{Cd.Def.fun{k, Nv.Term.is_dead_fun(v), c}}, ff)) : {Cd.Def.find(W.Defs.whole(kd), k) == Some{Cd.Def.fun{k, Nv.Term.is_dead_fun(v), Cd.Code.whole(c)}} : Maybe<&2, Cd.Def>}}
      %Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(W.Defs.whole(kd), k), Some{Cd.Def.fun{k, Nv.Term.is_dead_fun(v), Cd.Code.whole(c)}}, ff2) : O.Gets(W.Defs.whole(kd), Cd.Step.call(_, xs, kf), r, kf)
      +wp = {([Kc.Sort.list{}], Kc.Sort.term{}, (wx, Unit{}), find.df(kd, kd, k, Nv.Term.is_dead_fun(v), c, Bo.book.k(ds), ff), {==}) : Kc.Wp(Cd.Step.next{Cd.State{c, P.en1(xs), Nil{}}}, kd)}
      +ew = {Equal.trans(Cd.Step, Cd.State.run(j, W.Defs.whole(kd), W.Step.whole(Cd.Step.next{Cd.State{c, P.en1(xs), Nil{}}})), W.Step.whole(Cd.State.run(j, kd, Cd.Step.next{Cd.State{c, P.en1(xs), Nil{}}})), Cd.Step.done{W.Val.all(r)},
        Bw.run.go(j, kd, Cd.Step.next{Cd.State{c, P.en1(xs), Nil{}}}, Bo.book.k(ds), wp),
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
    case Bk.Term.Lam{+q, +f}:
      %Equal.sym(Maybe<&2, Nat>, Nv.Term.arity(Pm.Term.ren(r, f)), Nv.Term.arity(f), arity.ren(r, f)) : {Nv.Arity.lam(_) == Nv.Arity.lam(Nv.Term.arity(f)) : Maybe<&2, Nat>}
      {==}
    case Bk.Term.App{+q, +f, +x}:
      Tv.term.at.f(0n, Data, x, u => {Nv.Term.arity(Pm.Term.ren(r, Bk.Term.App{q, f, u})) == Nv.Term.arity(Bk.Term.App{q, f, u}) : Maybe<&2, Nat>}, u => {Nv.Term.arity(Bk.Term.App{q, f, u}) == Nv.Term.arity(Bk.Term.App{q, f, u}) : Maybe<&2, Nat>}, _ => R => R, _ => {==}, {==},
        i2 => (%Equal.sym(Maybe<&2, Nat>, Nv.Term.arity(Pm.Term.ren(r, f)), Nv.Term.arity(f), arity.ren(r, f)) : {Nv.Arity.app(_) == Nv.Arity.app(Nv.Term.arity(f)) : Maybe<&2, Nat>}; {==}))
    case Bk.Term.Prj{+h}:
      %Equal.sym(Maybe<&2, Nat>, Nv.Term.arity(Pm.Term.ren(r, h)), Nv.Term.arity(h), arity.ren(r, h)) : {Nv.Arity.prj(_) == Nv.Arity.prj(Nv.Term.arity(h)) : Maybe<&2, Nat>}
      {==}
    case Bk.Term.Mat{+k, +h, +m}:
      %Equal.sym(Maybe<&2, Nat>, Nv.Term.arity(Pm.Term.ren(r, h)), Nv.Term.arity(h), arity.ren(r, h)) : {Nv.Arity.mat(_, Nv.Term.arity(Pm.Term.ren(r, m))) == Nv.Arity.mat(Nv.Term.arity(h), Nv.Term.arity(m)) : Maybe<&2, Nat>}
      %Equal.sym(Maybe<&2, Nat>, Nv.Term.arity(Pm.Term.ren(r, m)), Nv.Term.arity(m), arity.ren(r, m)) : {Nv.Arity.mat(Nv.Term.arity(h), _) == Nv.Arity.mat(Nv.Term.arity(h), Nv.Term.arity(m)) : Maybe<&2, Nat>}
      {==}
    case Bk.Term.Var{_}: {==}
    case Bk.Term.Ref{_}: {==}
    case Bk.Term.Ann{_, _}: {==}
    case Bk.Term.Let{_, _, _}: {==}
    case Bk.Term.Typ{_}: {==}
    case Bk.Term.Min{_, _}: {==}
    case Bk.Term.All{_, _, _}: {==}
    case Bk.Term.Sig{_, _, _}: {==}
    case Bk.Term.Tup{_, _, _}: {==}
    case Bk.Term.Enu{_}: {==}
    case Bk.Term.Lab{_}: {==}
    case Bk.Term.Efq{}: {==}
    case Bk.Term.Eql{_, _, _}: {==}
    case Bk.Term.Rfl{}: {==}
    case Bk.Term.Rwt{_, _, _}: {==}

def flags.ren(+r: Pm.Ren, t: Bk.Term) -> {Fc.Term.flags(Pm.Term.ren(r, t)) == Fc.Term.flags(t) : Maybe<&2, List<&2, Bool>>}:
  match t:
    case Bk.Term.Lam{+q, +f}:
      %Equal.sym(Maybe<&2, List<&2, Bool>>, Fc.Term.flags(Pm.Term.ren(r, f)), Fc.Term.flags(f), flags.ren(r, f)) : {Fc.Flags.lam(Cd.Quan.is_dead(q), _) == Fc.Flags.lam(Cd.Quan.is_dead(q), Fc.Term.flags(f)) : Maybe<&2, List<&2, Bool>>}
      {==}
    case Bk.Term.App{+q, +f, +x}:
      Tv.term.at.f(0n, Data, x, u => {Fc.Term.flags(Pm.Term.ren(r, Bk.Term.App{q, f, u})) == Fc.Term.flags(Bk.Term.App{q, f, u}) : Maybe<&2, List<&2, Bool>>}, u => {Fc.Term.flags(Bk.Term.App{q, f, u}) == Fc.Term.flags(Bk.Term.App{q, f, u}) : Maybe<&2, List<&2, Bool>>}, _ => R => R, _ => {==}, {==},
        i2 => (%Equal.sym(Maybe<&2, List<&2, Bool>>, Fc.Term.flags(Pm.Term.ren(r, f)), Fc.Term.flags(f), flags.ren(r, f)) : {Fc.Flags.app(_) == Fc.Flags.app(Fc.Term.flags(f)) : Maybe<&2, List<&2, Bool>>}; {==}))
    case Bk.Term.Prj{+h}:
      %Equal.sym(Maybe<&2, List<&2, Bool>>, Fc.Term.flags(Pm.Term.ren(r, h)), Fc.Term.flags(h), flags.ren(r, h)) : {Fc.Flags.prj(_) == Fc.Flags.prj(Fc.Term.flags(h)) : Maybe<&2, List<&2, Bool>>}
      {==}
    case Bk.Term.Mat{+k, +h, +m}:
      %Equal.sym(Maybe<&2, List<&2, Bool>>, Fc.Term.flags(Pm.Term.ren(r, h)), Fc.Term.flags(h), flags.ren(r, h)) : {Fc.Flags.mat(_, Fc.Term.flags(Pm.Term.ren(r, m))) == Fc.Flags.mat(Fc.Term.flags(h), Fc.Term.flags(m)) : Maybe<&2, List<&2, Bool>>}
      %Equal.sym(Maybe<&2, List<&2, Bool>>, Fc.Term.flags(Pm.Term.ren(r, m)), Fc.Term.flags(m), flags.ren(r, m)) : {Fc.Flags.mat(Fc.Term.flags(h), _) == Fc.Flags.mat(Fc.Term.flags(h), Fc.Term.flags(m)) : Maybe<&2, List<&2, Bool>>}
      {==}
    case Bk.Term.Var{_}: {==}
    case Bk.Term.Ref{_}: {==}
    case Bk.Term.Ann{_, _}: {==}
    case Bk.Term.Let{_, _, _}: {==}
    case Bk.Term.Typ{_}: {==}
    case Bk.Term.Min{_, _}: {==}
    case Bk.Term.All{_, _, _}: {==}
    case Bk.Term.Sig{_, _, _}: {==}
    case Bk.Term.Tup{_, _, _}: {==}
    case Bk.Term.Enu{_}: {==}
    case Bk.Term.Lab{_}: {==}
    case Bk.Term.Efq{}: {==}
    case Bk.Term.Eql{_, _, _}: {==}
    case Bk.Term.Rfl{}: {==}
    case Bk.Term.Rwt{_, _, _}: {==}

def dead.ren(+r: Pm.Ren, t: Bk.Term, n: Nat) -> {Nv.Term.dead_at(Pm.Term.ren(r, t), n) == Nv.Term.dead_at(t, n) : Bool}:
  match t:
    case Bk.Term.Lam{+q, +f}:
      match n:
        case 0n: {==}
        case 1n+m: dead.ren(r, f, m)
    case Bk.Term.App{+q, +f, +x}:
      Tv.term.at.f(0n, Data, x, u => {Nv.Term.dead_at(Pm.Term.ren(r, Bk.Term.App{q, f, u}), n) == Nv.Term.dead_at(Bk.Term.App{q, f, u}, n) : Bool}, _ => {False{} == False{} : Bool}, _ => R => R, _ => {==}, {==},
        _ => dead.ren(r, f, 1n+n))
    case Bk.Term.Var{_}: {==}
    case Bk.Term.Ref{_}: {==}
    case Bk.Term.Ann{_, _}: {==}
    case Bk.Term.Let{_, _, _}: {==}
    case Bk.Term.Typ{_}: {==}
    case Bk.Term.Min{_, _}: {==}
    case Bk.Term.All{_, _, _}: {==}
    case Bk.Term.Sig{_, _, _}: {==}
    case Bk.Term.Tup{_, _, _}: {==}
    case Bk.Term.Prj{_}: {==}
    case Bk.Term.Enu{_}: {==}
    case Bk.Term.Lab{_}: {==}
    case Bk.Term.Mat{_, _, _}: {==}
    case Bk.Term.Efq{}: {==}
    case Bk.Term.Eql{_, _, _}: {==}
    case Bk.Term.Rfl{}: {==}
    case Bk.Term.Rwt{_, _, _}: {==}

def is_fun.ren(+r: Pm.Ren, +ok: Rn.Ok(r), t: Bk.Term) -> {Nv.Term.is_fun(Pm.Term.ren(r, t)) == Nv.Term.is_fun(t) : Bool}:
  Tv.term.at.f(8n, Data, t, u => {Nv.Term.is_fun(Pm.Term.ren(r, u)) == Nv.Term.is_fun(u) : Bool}, u => {Nv.Term.is_fun(u) == Nv.Term.is_fun(u) : Bool}, _ => R => R, _ => {==}, {==},
    q => f => x => Tv.term.at.f(0n, Data, x, u => {Nv.Term.is_fun(Pm.Term.ren(r, Bk.Term.App{q, f, u})) == Nv.Term.is_fun(Bk.Term.App{q, f, u}) : Bool}, _ => {False{} == False{} : Bool}, _ => R => R, _ => {==}, {==},
      i2 => (%Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Pm.Term.ren(r, Bk.Term.App{q, f, Bk.Term.Var{i2}}), Rt.Env.ren(r, Nil{}), Rt.Args.ren(r, Nil{})), Rt.Mmt.ren(r, El.Eval.walk(Bk.Term.App{q, f, Bk.Term.Var{i2}}, Nil{}, Nil{})), Re.walk(r, ok, Bk.Term.App{q, f, Bk.Term.Var{i2}}, Nil{}, Nil{})) : {El.Eval.waits(_) == El.Eval.waits(El.Eval.walk(Bk.Term.App{q, f, Bk.Term.Var{i2}}, Nil{}, Nil{})) : Bool};
        Re.waits.ren(r, El.Eval.walk(Bk.Term.App{q, f, Bk.Term.Var{i2}}, Nil{}, Nil{})))))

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

# Numeric arguments and results
# -----------------------------
#
# A primitive law computes on terms. Drive needs the same result on values,
# plus the evidence that each input and the result are data. Keep that bridge
# in one place per representation rather than repeating it at each operation.

type Scalar is Data:
  Scalar.nat{}
  Scalar.u32{}
  Scalar.word{n: Nat}
  Scalar.bool{}
  Scalar.cmp{}

def Scalar.type(k: Scalar) -> Data:
  match k:
    case Scalar.nat{}: Nat
    case Scalar.u32{}: U32
    case Scalar.word{n}: Word(n)
    case Scalar.bool{}: Bool
    case Scalar.cmp{}: Cmp

def Scalar.term(k: Scalar, x: Scalar.type(k)) -> Bk.Term:
  match k:
    case Scalar.nat{}: Ps.T.nat(x)
    case Scalar.u32{}: Ps.T.u32(x)
    case Scalar.word{n}: Ps.T.word(n, x)
    case Scalar.bool{}: Ps.T.bool(x)
    case Scalar.cmp{}: Ps.T.cmp(x)

def Scalar.val(k: Scalar, x: Scalar.type(k)) -> Cd.Val:
  match k:
    case Scalar.nat{}: D.K.nat(x)
    case Scalar.u32{}: D.K.u32(x)
    case Scalar.word{n}: D.K.word(n, x)
    case Scalar.bool{}: D.K.bool(x)
    case Scalar.cmp{}: Nu.Cmp.val(x)

def scalar.val(k: Scalar, x: Scalar.type(k)) -> {Sp.Val.of(Scalar.term(k, x)) == Scalar.val(k, x) : Cd.Val}:
  match k:
    case Scalar.nat{}: Nu.val.nat(x)
    case Scalar.u32{}: Nu.val.u32(x)
    case Scalar.word{n}: Nu.val.word(n, x)
    case Scalar.bool{}: Nu.val.bool(x)
    case Scalar.cmp{}: Nu.val.cmp(x)

def scalar.dat(k: Scalar, x: Scalar.type(k)) -> Nu.Dat(Scalar.term(k, x)):
  match k:
    case Scalar.nat{}: Nu.dat.nat(x)
    case Scalar.u32{}: Nu.dat.u32(x)
    case Scalar.word{n}: Nu.dat.word(n, x)
    case Scalar.bool{}: Nu.dat.bool(x)
    case Scalar.cmp{}: Nu.dat.cmp(x)

def Calls.Two(-p: Pm.Prim, -x: Scalar, -y: Scalar, -r: Scalar, -op: Scalar.type(x) -> Scalar.type(y) -> Scalar.type(r)) -> Type:
  @+ds: List<&2, Bk.Def> -> @+k: List<&2, Word(8n)> -> @+kf: List<&2, Cd.Frame> -> @+h: Ps.Is(Bd.Defs.of(ds), k, p) ->
    @+a: Scalar.type(x) -> @+b: Scalar.type(y) ->
      Calls(ds, k, kf, li(Scalar.val(x, a), li(Scalar.val(y, b), nil())), Scalar.val(r, op(a, b)))

def k.two(+p: Pm.Prim, +x: Scalar, +y: Scalar, +r: Scalar, op: Scalar.type(x) -> Scalar.type(y) -> Scalar.type(r),
    hf: @+ns: List<&2, List<&2, Word(8n)>> -> {Nv.Term.is_fun(G.tm(p, ns)) == True{} : Bool},
    hw: @+ns: List<&2, List<&2, Word(8n)>> -> S.Few(1n, G.tm(p, ns)),
    gives: Ps.Two(p, Scalar.type(x), Scalar.type(y), a => Scalar.term(x, a), b => Scalar.term(y, b), a => b => Scalar.term(r, op(a, b)))) ->
  Calls.Two(p, x, y, r, op):
  +ds => +k => +kf => +h => +a => +b =>
    +v = op(a, b)
    two(p, ds, k, kf, h, hf, hw,
      Scalar.term(x, a), Scalar.term(y, b), Scalar.term(r, v),
      Scalar.val(x, a), Scalar.val(y, b), Scalar.val(r, v),
      scalar.val(x, a), scalar.val(y, b), scalar.val(r, v),
      scalar.dat(x, a), scalar.dat(y, b), scalar.dat(r, v),
      gives(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, p, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))

def Calls.One(-p: Pm.Prim, -x: Scalar, -r: Scalar, -op: Scalar.type(x) -> Scalar.type(r)) -> Type:
  @+ds: List<&2, Bk.Def> -> @+k: List<&2, Word(8n)> -> @+kf: List<&2, Cd.Frame> -> @+h: Ps.Is(Bd.Defs.of(ds), k, p) ->
    @+a: Scalar.type(x) -> Calls(ds, k, kf, li(Scalar.val(x, a), nil()), Scalar.val(r, op(a)))

def k.one(+p: Pm.Prim, +x: Scalar, +r: Scalar, op: Scalar.type(x) -> Scalar.type(r),
    hf: @+ns: List<&2, List<&2, Word(8n)>> -> {Nv.Term.is_fun(G.tm(p, ns)) == True{} : Bool},
    gives: Ps.One(p, Scalar.type(x), a => Scalar.term(x, a), a => Scalar.term(r, op(a)))) ->
  Calls.One(p, x, r, op):
  +ds => +k => +kf => +h => +a =>
    +v = op(a)
    one(p, ds, k, kf, h, hf, Scalar.term(x, a), Scalar.term(r, v), Scalar.val(x, a), Scalar.val(r, v),
      scalar.val(x, a), scalar.val(r, v), scalar.dat(x, a), scalar.dat(r, v),
      gives(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, p, h), Bk.Quan.Q1{}, {==}, a))

# For words the width is itself a live argument. The same operation can
# return another word at that width, a natural, or a comparison.

def Calls.Word(-p: Pm.Prim, -r: Nat -> Scalar, -op: @n: Nat -> Word(n) -> Scalar.type(r(n))) -> Type:
  @+ds: List<&2, Bk.Def> -> @+k: List<&2, Word(8n)> -> @+kf: List<&2, Cd.Frame> -> @+h: Ps.Is(Bd.Defs.of(ds), k, p) ->
    @+n: Nat -> @+w: Word(n) ->
      Calls(ds, k, kf, li(D.K.nat(n), li(D.K.word(n, w), nil())), Scalar.val(r(n), op(n, w)))

def k.word(+p: Pm.Prim, r: Nat -> Scalar, op: @n: Nat -> Word(n) -> Scalar.type(r(n)),
    hf: @+ns: List<&2, List<&2, Word(8n)>> -> {Nv.Term.is_fun(G.tm(p, ns)) == True{} : Bool},
    hw: @+ns: List<&2, List<&2, Word(8n)>> -> S.Few(1n, G.tm(p, ns)),
    gives: Ps.OneWord(p, n => w => Scalar.term(r(n), op(n, w)))) ->
  Calls.Word(p, r, op):
  +ds => +k => +kf => +h => +n => +w =>
    +s = r(n)
    +v = op(n, w)
    two(p, ds, k, kf, h, hf, hw,
      Ps.T.nat(n), Ps.T.word(n, w), Scalar.term(s, v),
      D.K.nat(n), D.K.word(n, w), Scalar.val(s, v),
      Nu.val.nat(n), Nu.val.word(n, w), scalar.val(s, v),
      Nu.dat.nat(n), Nu.dat.word(n, w), scalar.dat(s, v),
      gives(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, p, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, n, w))

def Calls.Words(-p: Pm.Prim, -r: Nat -> Scalar, -op: @n: Nat -> Word(n) -> Word(n) -> Scalar.type(r(n))) -> Type:
  @+ds: List<&2, Bk.Def> -> @+k: List<&2, Word(8n)> -> @+kf: List<&2, Cd.Frame> -> @+h: Ps.Is(Bd.Defs.of(ds), k, p) ->
    @+n: Nat -> @+v: Word(n) -> @+w: Word(n) ->
      Calls(ds, k, kf, li(D.K.nat(n), li(D.K.word(n, v), li(D.K.word(n, w), nil()))), Scalar.val(r(n), op(n, v, w)))

def k.words(+p: Pm.Prim, r: Nat -> Scalar, op: @n: Nat -> Word(n) -> Word(n) -> Scalar.type(r(n)),
    hf: @+ns: List<&2, List<&2, Word(8n)>> -> {Nv.Term.is_fun(G.tm(p, ns)) == True{} : Bool},
    hw: @+ns: List<&2, List<&2, Word(8n)>> -> S.Few(2n, G.tm(p, ns)),
    gives: Ps.TwoWords(p, n => v => w => Scalar.term(r(n), op(n, v, w)))) ->
  Calls.Words(p, r, op):
  +ds => +k => +kf => +h => +n => +v => +w =>
    +s = r(n)
    +u = op(n, v, w)
    three(p, ds, k, kf, h, hf, hw,
      Ps.T.nat(n), Ps.T.word(n, v), Ps.T.word(n, w), Scalar.term(s, u),
      D.K.nat(n), D.K.word(n, v), D.K.word(n, w), Scalar.val(s, u),
      Nu.val.nat(n), Nu.val.word(n, v), Nu.val.word(n, w), scalar.val(s, u),
      Nu.dat.nat(n), Nu.dat.word(n, v), Nu.dat.word(n, w), scalar.dat(s, u),
      gives(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, p, h),
        Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, n, v, w))

# The primitives
# --------------

def k.nat_add() -> Calls.Two(Pm.Prim.nat_add{}, Scalar.nat{}, Scalar.nat{}, Scalar.nat{}, Nat.add):
  k.two(Pm.Prim.nat_add{}, Scalar.nat{}, Scalar.nat{}, Scalar.nat{}, Nat.add, ns => {==}, ns => {==}, Ps.nat_add)

def k.nat_sub() -> Calls.Two(Pm.Prim.nat_sub{}, Scalar.nat{}, Scalar.nat{}, Scalar.nat{}, Nat.sub):
  k.two(Pm.Prim.nat_sub{}, Scalar.nat{}, Scalar.nat{}, Scalar.nat{}, Nat.sub, ns => {==}, ns => {==}, Ps.nat_sub)

def k.nat_mul() -> Calls.Two(Pm.Prim.nat_mul{}, Scalar.nat{}, Scalar.nat{}, Scalar.nat{}, a => b => Nat.mul(a, b)):
  k.two(Pm.Prim.nat_mul{}, Scalar.nat{}, Scalar.nat{}, Scalar.nat{}, a => b => Nat.mul(a, b), ns => {==}, ns => {==}, Ps.nat_mul)

def k.nat_divmod(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.nat_divmod{}), +a: Nat, +b: Nat) -> Calls(ds, k, kf, li(D.K.nat(a), li(D.K.nat(b), nil())), Nu.Pair.of(D.K.nat(Nat.div(a, b)), D.K.nat(Nat.mod(a, b)))):
  two(Pm.Prim.nat_divmod{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(a), Ps.T.nat(b), Ps.T.both(Ps.T.nat(Nat.div(a, b)), Ps.T.nat(Nat.mod(a, b))), D.K.nat(a), D.K.nat(b), Nu.Pair.of(D.K.nat(Nat.div(a, b)), D.K.nat(Nat.mod(a, b))), Nu.val.nat(a), Nu.val.nat(b), Nu.val.both(Nat.div(a, b), Nat.mod(a, b)), Nu.dat.nat(a), Nu.dat.nat(b), Nu.dat.both(Nat.div(a, b), Nat.mod(a, b)), Ps.nat_divmod()(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.nat_divmod{}, h), Bk.Quan.Q1{}, {==}, Bk.Quan.Q1{}, {==}, a, b))

def k.nat_min() -> Calls.Two(Pm.Prim.nat_min{}, Scalar.nat{}, Scalar.nat{}, Scalar.nat{}, a => b => Nat.min(a, b)):
  k.two(Pm.Prim.nat_min{}, Scalar.nat{}, Scalar.nat{}, Scalar.nat{}, a => b => Nat.min(a, b), ns => {==}, ns => {==}, Ps.nat_min)

def k.nat_max() -> Calls.Two(Pm.Prim.nat_max{}, Scalar.nat{}, Scalar.nat{}, Scalar.nat{}, a => b => Nat.max(a, b)):
  k.two(Pm.Prim.nat_max{}, Scalar.nat{}, Scalar.nat{}, Scalar.nat{}, a => b => Nat.max(a, b), ns => {==}, ns => {==}, Ps.nat_max)

def k.nat_double() -> Calls.One(Pm.Prim.nat_double{}, Scalar.nat{}, Scalar.nat{}, Nat.double):
  k.one(Pm.Prim.nat_double{}, Scalar.nat{}, Scalar.nat{}, Nat.double, ns => {==}, Ps.nat_double)

def k.nat_cmp() -> Calls.Two(Pm.Prim.nat_cmp{}, Scalar.nat{}, Scalar.nat{}, Scalar.cmp{}, Nat.cmp):
  k.two(Pm.Prim.nat_cmp{}, Scalar.nat{}, Scalar.nat{}, Scalar.cmp{}, Nat.cmp, ns => {==}, ns => {==}, Ps.nat_cmp)

def k.nat_is_eq() -> Calls.Two(Pm.Prim.nat_is_eq{}, Scalar.nat{}, Scalar.nat{}, Scalar.bool{}, Nat.is_eq):
  k.two(Pm.Prim.nat_is_eq{}, Scalar.nat{}, Scalar.nat{}, Scalar.bool{}, Nat.is_eq, ns => {==}, ns => {==}, Ps.nat_is_eq)

def k.nat_is_ne() -> Calls.Two(Pm.Prim.nat_is_ne{}, Scalar.nat{}, Scalar.nat{}, Scalar.bool{}, Nat.is_ne):
  k.two(Pm.Prim.nat_is_ne{}, Scalar.nat{}, Scalar.nat{}, Scalar.bool{}, Nat.is_ne, ns => {==}, ns => {==}, Ps.nat_is_ne)

def k.nat_is_lt() -> Calls.Two(Pm.Prim.nat_is_lt{}, Scalar.nat{}, Scalar.nat{}, Scalar.bool{}, Nat.is_lt):
  k.two(Pm.Prim.nat_is_lt{}, Scalar.nat{}, Scalar.nat{}, Scalar.bool{}, Nat.is_lt, ns => {==}, ns => {==}, Ps.nat_is_lt)

def k.nat_is_le() -> Calls.Two(Pm.Prim.nat_is_le{}, Scalar.nat{}, Scalar.nat{}, Scalar.bool{}, Nat.is_le):
  k.two(Pm.Prim.nat_is_le{}, Scalar.nat{}, Scalar.nat{}, Scalar.bool{}, Nat.is_le, ns => {==}, ns => {==}, Ps.nat_is_le)

def k.nat_is_gt() -> Calls.Two(Pm.Prim.nat_is_gt{}, Scalar.nat{}, Scalar.nat{}, Scalar.bool{}, Nat.is_gt):
  k.two(Pm.Prim.nat_is_gt{}, Scalar.nat{}, Scalar.nat{}, Scalar.bool{}, Nat.is_gt, ns => {==}, ns => {==}, Ps.nat_is_gt)

def k.nat_is_ge() -> Calls.Two(Pm.Prim.nat_is_ge{}, Scalar.nat{}, Scalar.nat{}, Scalar.bool{}, Nat.is_ge):
  k.two(Pm.Prim.nat_is_ge{}, Scalar.nat{}, Scalar.nat{}, Scalar.bool{}, Nat.is_ge, ns => {==}, ns => {==}, Ps.nat_is_ge)

def k.u32_add() -> Calls.Two(Pm.Prim.u32_add{}, Scalar.u32{}, Scalar.u32{}, Scalar.u32{}, U32.add):
  k.two(Pm.Prim.u32_add{}, Scalar.u32{}, Scalar.u32{}, Scalar.u32{}, U32.add, ns => {==}, ns => {==}, Ps.u32_add)

def k.u32_sub() -> Calls.Two(Pm.Prim.u32_sub{}, Scalar.u32{}, Scalar.u32{}, Scalar.u32{}, U32.sub):
  k.two(Pm.Prim.u32_sub{}, Scalar.u32{}, Scalar.u32{}, Scalar.u32{}, U32.sub, ns => {==}, ns => {==}, Ps.u32_sub)

def k.u32_mul() -> Calls.Two(Pm.Prim.u32_mul{}, Scalar.u32{}, Scalar.u32{}, Scalar.u32{}, U32.mul):
  k.two(Pm.Prim.u32_mul{}, Scalar.u32{}, Scalar.u32{}, Scalar.u32{}, U32.mul, ns => {==}, ns => {==}, Ps.u32_mul)

def k.u32_div() -> Calls.Two(Pm.Prim.u32_div{}, Scalar.u32{}, Scalar.u32{}, Scalar.u32{}, U32.div):
  k.two(Pm.Prim.u32_div{}, Scalar.u32{}, Scalar.u32{}, Scalar.u32{}, U32.div, ns => {==}, ns => {==}, Ps.u32_div)

def k.u32_mod() -> Calls.Two(Pm.Prim.u32_mod{}, Scalar.u32{}, Scalar.u32{}, Scalar.u32{}, U32.mod):
  k.two(Pm.Prim.u32_mod{}, Scalar.u32{}, Scalar.u32{}, Scalar.u32{}, U32.mod, ns => {==}, ns => {==}, Ps.u32_mod)

def k.u32_and() -> Calls.Two(Pm.Prim.u32_and{}, Scalar.u32{}, Scalar.u32{}, Scalar.u32{}, U32.and):
  k.two(Pm.Prim.u32_and{}, Scalar.u32{}, Scalar.u32{}, Scalar.u32{}, U32.and, ns => {==}, ns => {==}, Ps.u32_and)

def k.u32_or() -> Calls.Two(Pm.Prim.u32_or{}, Scalar.u32{}, Scalar.u32{}, Scalar.u32{}, U32.or):
  k.two(Pm.Prim.u32_or{}, Scalar.u32{}, Scalar.u32{}, Scalar.u32{}, U32.or, ns => {==}, ns => {==}, Ps.u32_or)

def k.u32_xor() -> Calls.Two(Pm.Prim.u32_xor{}, Scalar.u32{}, Scalar.u32{}, Scalar.u32{}, U32.xor):
  k.two(Pm.Prim.u32_xor{}, Scalar.u32{}, Scalar.u32{}, Scalar.u32{}, U32.xor, ns => {==}, ns => {==}, Ps.u32_xor)

def k.u32_min() -> Calls.Two(Pm.Prim.u32_min{}, Scalar.u32{}, Scalar.u32{}, Scalar.u32{}, U32.min):
  k.two(Pm.Prim.u32_min{}, Scalar.u32{}, Scalar.u32{}, Scalar.u32{}, U32.min, ns => {==}, ns => {==}, Ps.u32_min)

def k.u32_max() -> Calls.Two(Pm.Prim.u32_max{}, Scalar.u32{}, Scalar.u32{}, Scalar.u32{}, U32.max):
  k.two(Pm.Prim.u32_max{}, Scalar.u32{}, Scalar.u32{}, Scalar.u32{}, U32.max, ns => {==}, ns => {==}, Ps.u32_max)

def k.u32_not() -> Calls.One(Pm.Prim.u32_not{}, Scalar.u32{}, Scalar.u32{}, U32.not):
  k.one(Pm.Prim.u32_not{}, Scalar.u32{}, Scalar.u32{}, U32.not, ns => {==}, Ps.u32_not)

def k.u32_inc() -> Calls.One(Pm.Prim.u32_inc{}, Scalar.u32{}, Scalar.u32{}, U32.inc):
  k.one(Pm.Prim.u32_inc{}, Scalar.u32{}, Scalar.u32{}, U32.inc, ns => {==}, Ps.u32_inc)

def k.u32_shl() -> Calls.One(Pm.Prim.u32_shl{}, Scalar.u32{}, Scalar.u32{}, U32.shl):
  k.one(Pm.Prim.u32_shl{}, Scalar.u32{}, Scalar.u32{}, U32.shl, ns => {==}, Ps.u32_shl)

def k.u32_shr() -> Calls.One(Pm.Prim.u32_shr{}, Scalar.u32{}, Scalar.u32{}, U32.shr):
  k.one(Pm.Prim.u32_shr{}, Scalar.u32{}, Scalar.u32{}, U32.shr, ns => {==}, Ps.u32_shr)

def k.u32_shln() -> Calls.Two(Pm.Prim.u32_shln{}, Scalar.u32{}, Scalar.nat{}, Scalar.u32{}, U32.shln):
  k.two(Pm.Prim.u32_shln{}, Scalar.u32{}, Scalar.nat{}, Scalar.u32{}, U32.shln, ns => {==}, ns => {==}, Ps.u32_shln)

def k.u32_shrn() -> Calls.Two(Pm.Prim.u32_shrn{}, Scalar.u32{}, Scalar.nat{}, Scalar.u32{}, U32.shrn):
  k.two(Pm.Prim.u32_shrn{}, Scalar.u32{}, Scalar.nat{}, Scalar.u32{}, U32.shrn, ns => {==}, ns => {==}, Ps.u32_shrn)

def k.u32_cmp() -> Calls.Two(Pm.Prim.u32_cmp{}, Scalar.u32{}, Scalar.u32{}, Scalar.cmp{}, U32.cmp):
  k.two(Pm.Prim.u32_cmp{}, Scalar.u32{}, Scalar.u32{}, Scalar.cmp{}, U32.cmp, ns => {==}, ns => {==}, Ps.u32_cmp)

def k.u32_is_eq() -> Calls.Two(Pm.Prim.u32_is_eq{}, Scalar.u32{}, Scalar.u32{}, Scalar.bool{}, U32.is_eq):
  k.two(Pm.Prim.u32_is_eq{}, Scalar.u32{}, Scalar.u32{}, Scalar.bool{}, U32.is_eq, ns => {==}, ns => {==}, Ps.u32_is_eq)

def k.u32_is_ne() -> Calls.Two(Pm.Prim.u32_is_ne{}, Scalar.u32{}, Scalar.u32{}, Scalar.bool{}, U32.is_ne):
  k.two(Pm.Prim.u32_is_ne{}, Scalar.u32{}, Scalar.u32{}, Scalar.bool{}, U32.is_ne, ns => {==}, ns => {==}, Ps.u32_is_ne)

def k.u32_is_lt() -> Calls.Two(Pm.Prim.u32_is_lt{}, Scalar.u32{}, Scalar.u32{}, Scalar.bool{}, U32.is_lt):
  k.two(Pm.Prim.u32_is_lt{}, Scalar.u32{}, Scalar.u32{}, Scalar.bool{}, U32.is_lt, ns => {==}, ns => {==}, Ps.u32_is_lt)

def k.u32_is_le() -> Calls.Two(Pm.Prim.u32_is_le{}, Scalar.u32{}, Scalar.u32{}, Scalar.bool{}, U32.is_le):
  k.two(Pm.Prim.u32_is_le{}, Scalar.u32{}, Scalar.u32{}, Scalar.bool{}, U32.is_le, ns => {==}, ns => {==}, Ps.u32_is_le)

def k.u32_is_gt() -> Calls.Two(Pm.Prim.u32_is_gt{}, Scalar.u32{}, Scalar.u32{}, Scalar.bool{}, U32.is_gt):
  k.two(Pm.Prim.u32_is_gt{}, Scalar.u32{}, Scalar.u32{}, Scalar.bool{}, U32.is_gt, ns => {==}, ns => {==}, Ps.u32_is_gt)

def k.u32_is_ge() -> Calls.Two(Pm.Prim.u32_is_ge{}, Scalar.u32{}, Scalar.u32{}, Scalar.bool{}, U32.is_ge):
  k.two(Pm.Prim.u32_is_ge{}, Scalar.u32{}, Scalar.u32{}, Scalar.bool{}, U32.is_ge, ns => {==}, ns => {==}, Ps.u32_is_ge)

def k.u32_is_zero() -> Calls.One(Pm.Prim.u32_is_zero{}, Scalar.u32{}, Scalar.bool{}, U32.is_zero):
  k.one(Pm.Prim.u32_is_zero{}, Scalar.u32{}, Scalar.bool{}, U32.is_zero, ns => {==}, Ps.u32_is_zero)

def k.u32_to_nat() -> Calls.One(Pm.Prim.u32_to_nat{}, Scalar.u32{}, Scalar.nat{}, U32.to_nat):
  k.one(Pm.Prim.u32_to_nat{}, Scalar.u32{}, Scalar.nat{}, U32.to_nat, ns => {==}, Ps.u32_to_nat)

def k.u32_popcount() -> Calls.One(Pm.Prim.u32_popcount{}, Scalar.u32{}, Scalar.nat{}, U32.popcount):
  k.one(Pm.Prim.u32_popcount{}, Scalar.u32{}, Scalar.nat{}, U32.popcount, ns => {==}, Ps.u32_popcount)

def k.u32_ctz() -> Calls.One(Pm.Prim.u32_ctz{}, Scalar.u32{}, Scalar.nat{}, U32.ctz):
  k.one(Pm.Prim.u32_ctz{}, Scalar.u32{}, Scalar.nat{}, U32.ctz, ns => {==}, Ps.u32_ctz)

def k.u32_log2() -> Calls.One(Pm.Prim.u32_log2{}, Scalar.u32{}, Scalar.nat{}, U32.log2):
  k.one(Pm.Prim.u32_log2{}, Scalar.u32{}, Scalar.nat{}, U32.log2, ns => {==}, Ps.u32_log2)

def k.u32_from_nat() -> Calls.One(Pm.Prim.u32_from_nat{}, Scalar.nat{}, Scalar.u32{}, U32.from_nat):
  k.one(Pm.Prim.u32_from_nat{}, Scalar.nat{}, Scalar.u32{}, U32.from_nat, ns => {==}, Ps.u32_from_nat)

def k.byte_is_eq() -> Calls.Two(Pm.Prim.byte_is_eq{}, Scalar.word{8n}, Scalar.word{8n}, Scalar.bool{}, Sd.Byte.is_eq):
  k.two(Pm.Prim.byte_is_eq{}, Scalar.word{8n}, Scalar.word{8n}, Scalar.bool{}, Sd.Byte.is_eq, ns => {==}, ns => {==}, Ps.byte_is_eq)

def k.byte_from_u32() -> Calls.One(Pm.Prim.byte_from_u32{}, Scalar.u32{}, Scalar.word{8n}, Sd.Byte.from_u32):
  k.one(Pm.Prim.byte_from_u32{}, Scalar.u32{}, Scalar.word{8n}, Sd.Byte.from_u32, ns => {==}, Ps.byte_from_u32)

def k.byte_to_u32() -> Calls.One(Pm.Prim.byte_to_u32{}, Scalar.word{8n}, Scalar.u32{}, Sd.Byte.to_u32):
  k.one(Pm.Prim.byte_to_u32{}, Scalar.word{8n}, Scalar.u32{}, Sd.Byte.to_u32, ns => {==}, Ps.byte_to_u32)

def k.word_cmp() -> Calls.Words(Pm.Prim.word_cmp{}, n => Scalar.cmp{}, Word.cmp):
  k.words(Pm.Prim.word_cmp{}, n => Scalar.cmp{}, Word.cmp, ns => {==}, ns => {==}, Ps.word_cmp)

def k.word_to_nat() -> Calls.Word(Pm.Prim.word_to_nat{}, n => Scalar.nat{}, Word.to_nat):
  k.word(Pm.Prim.word_to_nat{}, n => Scalar.nat{}, Word.to_nat, ns => {==}, ns => {==}, Ps.word_to_nat)

def k.word_and() -> Calls.Words(Pm.Prim.word_and{}, n => Scalar.word{n}, Word.and):
  k.words(Pm.Prim.word_and{}, n => Scalar.word{n}, Word.and, ns => {==}, ns => {==}, Ps.word_and)

def k.word_or() -> Calls.Words(Pm.Prim.word_or{}, n => Scalar.word{n}, Word.or):
  k.words(Pm.Prim.word_or{}, n => Scalar.word{n}, Word.or, ns => {==}, ns => {==}, Ps.word_or)

def k.word_xor() -> Calls.Words(Pm.Prim.word_xor{}, n => Scalar.word{n}, Word.xor):
  k.words(Pm.Prim.word_xor{}, n => Scalar.word{n}, Word.xor, ns => {==}, ns => {==}, Ps.word_xor)

def k.word_add() -> Calls.Words(Pm.Prim.word_add{}, n => Scalar.word{n}, Word.add):
  k.words(Pm.Prim.word_add{}, n => Scalar.word{n}, Word.add, ns => {==}, ns => {==}, Ps.word_add)

def k.word_sub() -> Calls.Words(Pm.Prim.word_sub{}, n => Scalar.word{n}, Word.sub):
  k.words(Pm.Prim.word_sub{}, n => Scalar.word{n}, Word.sub, ns => {==}, ns => {==}, Ps.word_sub)

def k.word_mul() -> Calls.Words(Pm.Prim.word_mul{}, n => Scalar.word{n}, n => v => w => Word.mul(n, v, w)):
  k.words(Pm.Prim.word_mul{}, n => Scalar.word{n}, n => v => w => Word.mul(n, v, w), ns => {==}, ns => {==}, Ps.word_mul)

def k.word_not() -> Calls.Word(Pm.Prim.word_not{}, n => Scalar.word{n}, Word.not):
  k.word(Pm.Prim.word_not{}, n => Scalar.word{n}, Word.not, ns => {==}, ns => {==}, Ps.word_not)

def k.word_inc() -> Calls.Word(Pm.Prim.word_inc{}, n => Scalar.word{n}, Word.inc):
  k.word(Pm.Prim.word_inc{}, n => Scalar.word{n}, Word.inc, ns => {==}, ns => {==}, Ps.word_inc)

def k.word_shl() -> Calls.Word(Pm.Prim.word_shl{}, n => Scalar.word{n}, Word.shl):
  k.word(Pm.Prim.word_shl{}, n => Scalar.word{n}, Word.shl, ns => {==}, ns => {==}, Ps.word_shl)

def k.word_shr() -> Calls.Word(Pm.Prim.word_shr{}, n => Scalar.word{n}, Word.shr):
  k.word(Pm.Prim.word_shr{}, n => Scalar.word{n}, Word.shr, ns => {==}, ns => {==}, Ps.word_shr)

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

def k.u32_divmod_go(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +h: Ps.Is(Bd.Defs.of(ds), k, Pm.Prim.u32_divmod_go{}), +v: Word(Nms.n32()), +b: U32, +h0: {U32.is_zero(b) == False{} : Bool}) -> Calls(ds, k, kf, li(D.K.nat(Nms.n32()), li(D.K.word(Nms.n32(), v), li(D.K.u32(b), nil()))), Nu.Pair.of(D.K.word(Nms.n32(), Ps.Bits(U32.div(U32{v}, b))), D.K.u32(U32.mod(U32{v}, b)))):
  three(Pm.Prim.u32_divmod_go{}, ds, k, kf, h, ns => {==}, ns => {==}, Ps.T.nat(Nms.n32()), Ps.T.word(Nms.n32(), v), Ps.T.u32(b), Ps.T.both(Ps.T.word(Nms.n32(), Ps.Bits(U32.div(U32{v}, b))), Ps.T.u32(U32.mod(U32{v}, b))), D.K.nat(Nms.n32()), D.K.word(Nms.n32(), v), D.K.u32(b), Nu.Pair.of(D.K.word(Nms.n32(), Ps.Bits(U32.div(U32{v}, b))), D.K.u32(U32.mod(U32{v}, b))), Nu.val.nat(Nms.n32()), Nu.val.word(Nms.n32(), v), Nu.val.u32(b), Nu.val.parts(Ps.Bits(U32.div(U32{v}, b)), U32.mod(U32{v}, b)), Nu.dat.nat(Nms.n32()), Nu.dat.word(Nms.n32(), v), Nu.dat.u32(b), Nu.dat.parts(Ps.Bits(U32.div(U32{v}, b)), U32.mod(U32{v}, b)),
    Ps.u32_divmod_go(ds, Bp.Defs.whole(ds), Bp.whole.holds(ds), k, Bp.is.whole(ds, k, Pm.Prim.u32_divmod_go{}, h), v, b, h0))
