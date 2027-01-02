# Naive: lemmas about states
# ==========================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../impl.bend as Nv
import ./ghost.bend as Gh
import ./ghost2.bend as G2
import ./walk.bend as W
import ./kind.bend as Kd
import ./arity.bend as Ar
import ./eval.bend as E
import ./ctx.bend as Cx
import ./evn.bend as Ev
import ./kwt.bend as Kt
import ./state.bend as S
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as Ki
import ../../Prims/proofs/terms.bend as Te
import ./terms.bend as Te2

# Counts
# ------

def lt.add(i: Nat, +j: Nat, x: Nat, h: Ki.Yes(Nat.is_lt(Nat.add(i, j), x))) -> Ki.Yes(Nat.is_lt(i, x)):
  match i x:
    case 0n 0n:
      Ki.lt.zero(Ki.Yes(Nat.is_lt(0n, 0n)), j, h)
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      h
    case 1n+a 1n+b:
      lt.add(a, j, b, h)

def few.add(n: Maybe<&2, Nat>, +i: Nat, +j: Nat, h: Ki.Yes(Ar.few(n, Nat.add(i, j)))) -> Ki.Yes(Ar.few(n, i)):
  match n:
    case Some{+x}:
      lt.add(i, j, x, h)
    case None{}:
      {==}

def cnt.few(i: Nat, +rest: List<&2, S.SI>, +v: Bk.Term, h: S.CntOk(i, rest, v)) -> S.Few(i, v):
  match i:
    case 0n:
      {==}
    case 1n+a:
      few.add(Nv.Term.arity(v), 1n+a, S.sln(rest), h)

def alen.rapp(xs: List<&2, El.Arg>, +ys: List<&2, El.Arg>) -> {Ar.alen(Gh.rapp(xs, ys)) == Nat.add(Ar.alen(xs), Ar.alen(ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %Ki.add.succ(Ar.alen(rest), Ar.alen(ys)) : {Ar.alen(Gh.rapp(rest, Con{x, ys})) == _ : Nat}
      alen.rapp(rest, Con{x, ys})

def alen.xa(R: Gh.G) -> {Ar.alen(Gh.xa(R)) == S.rln(R) : Nat}:
  match R:
    case Gh.G.arg{_, _, +b}:
      %alen.xa(b) : {1n+Ar.alen(Gh.xa(b)) == 1n+_ : Nat}
      {==}
    case Gh.G.lab{_}:
      {==}
    case Gh.G.rfl{}:
      {==}
    case Gh.G.opq{_}:
      {==}
    case Gh.G.tup{_, _, _}:
      {==}
    case Gh.G.bad{_}:
      {==}
    case Gh.G.ref{_, _}:
      {==}
    case Gh.G.fun{_, _}:
      {==}
    case Gh.G.par{_, _, _, _, _}:
      {==}
    case Gh.G.thk{_, _}:
      {==}
    case Gh.G.nil{}:
      {==}
    case Gh.G.con{_, _, _}:
      {==}

def rwp(v: Bk.Term, R: Gh.G) -> W.WR:
  W.WP(v, Nil{}, Gh.rapp(Gh.xa(R), Nil{}))

# the call is a value
def rt.val(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +R: Gh.G, hd: S.DefOk(ds, k, v), hr: Gh.wa(R, ds), h: Ki.Yes(S.isw(v, R))) -> E.Vl(ds, Gh.rt(Gh.xa(R), k)):
  {\{Tuple: hb => _ => \{Tuple: u => \{Tuple: e => hw => G2.rt.vl(Gh.xa(R), k, v, ds, u, e, hb, hw, G2.args.full(R, ds, hr)); \{}}; \{}}; \{}} : @hd2: S.DefOk(ds, k, v) -> @h2: Sigma<&2, &2, Bk.Term, u2 => Sigma<&2, &2, List<&2, Bk.Term>, e2 => {rwp(v, R) == W.WR.waits{u2, e2} : W.WR}>> -> E.Vl(ds, Gh.rt(Gh.xa(R), k))}(hd, Kd.wr.wait(rwp(v, R), h))

def wait.nl(w: W.WR, h: Ki.Yes(Ar.is_wait(w))) -> Ki.No(Ar.is_leaf(w)):
  match w:
    case W.WR.waits{_, _}:
      {==}
    case W.WR.none{}:
      {==}
    case W.WR.leaf{_, _, _}:
      Ki.ff(Ki.No(True{}), h)

def nl.WP(+v: Bk.Term, hv: Ki.Yes(Nv.Term.is_fun(v))) -> Ki.No(Ar.is_leaf(W.WP(v, Nil{}, Nil{}))):
  wait.nl(W.WP(v, Nil{}, Nil{}), Kd.fun.waits(v, hv))


# the walk of a function ends at no leaf after the arguments R
def nl(R: Gh.G, +v: Bk.Term, hv: Ki.Yes(Nv.Term.is_fun(v)), hf: S.Few(S.rln(R), v)) -> Ki.No(Ar.is_leaf(rwp(v, R))):
  match R:
    case Gh.G.arg{+q, +a, +b}:
      Ar.no_leaf(v, Nil{}, Gh.rapp(Gh.xa(R), Nil{}), (%Equal.sym(Nat, Ar.alen(Gh.rapp(Gh.xa(R), Nil{})), S.rln(R), (%alen.xa(R) : {Ar.alen(Gh.rapp(Gh.xa(R), Nil{})) == _ : Nat}; %Ki.add.zero(Ar.alen(Gh.xa(R))) : {Ar.alen(Gh.rapp(Gh.xa(R), Nil{})) == _ : Nat}; alen.rapp(Gh.xa(R), Nil{}))) : Ki.Yes(Ar.few(Nv.Term.arity(v), _)); hf))
    case Gh.G.lab{_}:
      nl.WP(v, hv)
    case Gh.G.rfl{}:
      nl.WP(v, hv)
    case Gh.G.opq{_}:
      nl.WP(v, hv)
    case Gh.G.tup{_, _, _}:
      nl.WP(v, hv)
    case Gh.G.bad{_}:
      nl.WP(v, hv)
    case Gh.G.ref{_, _}:
      nl.WP(v, hv)
    case Gh.G.fun{_, _}:
      nl.WP(v, hv)
    case Gh.G.par{_, _, _, _, _}:
      nl.WP(v, hv)
    case Gh.G.thk{_, _}:
      nl.WP(v, hv)
    case Gh.G.nil{}:
      nl.WP(v, hv)
    case Gh.G.con{_, _, _}:
      nl.WP(v, hv)

def rwp.none(+v: Bk.Term, +R: Gh.G, hv: Ki.Yes(Nv.Term.is_fun(v)), hf: S.Few(S.rln(R), v), h: Ki.No(S.isw(v, R))) -> {rwp(v, R) == W.WR.none{} : W.WR}:
  {\{W.WR.waits: w312 => w313 => h2 => g2 => Ki.ft({W.WR.waits{w312, w313} == W.WR.none{} : W.WR}, h2); \{W.WR.leaf: w314 => w315 => w316 => h2 => g2 => Ki.ft({W.WR.leaf{w314, w315, w316} == W.WR.none{} : W.WR}, g2); \{W.WR.none: h2 => g2 => {==}; \{}}}} : @w2: W.WR -> @h2: Ki.No(Ar.is_wait(w2)) -> @g2: Ki.No(Ar.is_leaf(w2)) -> {w2 == W.WR.none{} : W.WR}}(rwp(v, R), h, nl(R, v, hv, hf))

# App q f x of a value f has the step of its redex
def app.no(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +hf: E.Vl(ds, f), hx: Ki.Yes(Te.or.vals(q, ds, x)),
  er: {El.Eval.redex(ds, q, f, x) == None{} : Maybe<Bk.Term>}, hw: Ki.No(Te2.waits.callWalk(ds, q, f, x))) -> E.No(ds, Bk.Term.App{q, f, x}):
  (Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, Bk.Term.App{q, f, x}), El.Eval.redex(ds, q, f, x), None{},
      Ev.ap.step(q, ds, f, x, El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Eval.redex(ds, q, f, x), E.vl.none(ds, f, hf), hf, hx), er),
   (%Equal.sym(Bool, Te2.waits.callWalk(ds, q, f, x), False{}, hw) : Ki.No(Bool.and(Te.and.vals(ds, f, q, x), _));
     Ki.and.f(Te.and.vals(ds, f, q, x))
     : Ki.No(El.Eval.vals(ds, Bk.Term.App{q, f, x}, False{}))))

def vargs.of(+ds: List<&2, Bk.Def>, +R: Gh.G, +k: List<&2, Word(8n)>, hr: Gh.wa(R, ds)) -> Ki.Yes(El.Eval.vals(ds, Gh.rt(Gh.xa(R), k), True{})):
  %G2.rt.args(Gh.xa(R), k, ds) : Ki.Yes(_)
  G2.args.full(R, ds, hr)

# the call has no walk: the last argument
def rt.no.last(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +q: Bk.Quan, +a: Gh.G, +R: Gh.G, +hb: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, +hr: Gh.wa(Gh.G.arg{q, a, R}, ds),
  hv: E.Vl(ds, Gh.rt(Gh.xa(R), k)), hn: {rwp(v, Gh.G.arg{q, a, R}) == W.WR.none{} : W.WR}) -> E.No(ds, Gh.rt(Gh.xa(Gh.G.arg{q, a, R}), k)):
  (+hq, +ha, hR) = hr
  +f = Gh.rt(Gh.xa(R), k)
  +x = Gh.tm(a)
  +t2 = El.Eval.vals(ds, Bk.Term.App{q, f, x}, True{})
  -t1 = El.Eval.callWalk(ds, Bk.Term.App{q, f, x})
  +ew = {Equal.trans(Maybe<Maybe<Bk.Term>>, t1, W.ev(rwp(v, Gh.G.arg{q, a, R})), None{}, G2.rt.walk(Gh.xa(Gh.G.arg{q, a, R}), k, v, ds, hb),
    (%hn : {W.ev(rwp(v, Gh.G.arg{q, a, R})) == W.ev(_) : Maybe<Maybe<Bk.Term>>}; {==})) : {t1 == None{} : Maybe<Maybe<Bk.Term>>}}
  app.no(ds, q, f, x, hv, G2.lv.or(q, Gh.full(a), ds, Gh.tm(a), hq, Kt.vl.imp(a, ds, ha)),
    Equal.trans(Maybe<Bk.Term>, El.Eval.redex(ds, q, f, x), Te2.call.App(ds, q, f, x), None{}, E.redex.call(ds, q, f, x, vargs.of(ds, R, k, hR)),
      (%Equal.sym(Maybe<Maybe<Bk.Term>>, t1, None{}, ew) : {El.Eval.call.if(t2, _) == None{} : Maybe<Bk.Term>};
        By.bool(t2, ok => {El.Eval.call.if(ok, None{}) == None{} : Maybe<Bk.Term>}, {==}, {==}) : {Te2.call.App(ds, q, f, x) == None{} : Maybe<Bk.Term>})),
    (%Equal.sym(Maybe<Maybe<Bk.Term>>, t1, None{}, ew) : Ki.No(El.Eval.waits(_)); {==} : Ki.No(Te2.waits.callWalk(ds, q, f, x))))

# the parts of what a function's def is
def df.b(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -v: Bk.Term, h: S.DefOk(ds, k, v)) -> {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}:
  (b, _) = h
  b

def df.f(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -v: Bk.Term, h: S.DefOk(ds, k, v)) -> Ki.Yes(Nv.Term.is_fun(v)):
  (_, f) = h
  f

def isw.nil(+v: Bk.Term, -X: Data, ht: Ki.Yes(Nv.Term.is_fun(v)), h: Ki.No(Ar.is_wait(W.WP(v, Nil{}, Nil{})))) -> X:
  Ki.ft(X, (%Kd.fun.waits(v, ht) : {_ == False{} : Bool}; h))

# the call has no walk: Eval is stuck
def rt.no(R: Gh.G, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +hd: S.DefOk(ds, k, v), +hr: Gh.wa(R, ds), +hf: S.Few(S.rln(R), v), hn: Ki.No(S.isw(v, R))) -> E.No(ds, Gh.rt(Gh.xa(R), k)):
  match R:
    case Gh.G.arg{+q, +a, +b}:
      (_, _, hR) = hr
      {\{True: \{Tuple: w317 => \{Tuple: w318 => +hR2 => eb2 => rt.no.last(ds, k, v, q, a, b, df.b(ds, k, v, hd), (w317, (w318, hR2)), rt.val(ds, k, v, b, hd, hR2, eb2), rwp.none(v, Gh.G.arg{q, a, b}, df.f(ds, k, v, hd), hf, hn)); \{}}; \{}}; \{False: hr2 => eb2 => Cx.args.no([El.Arg{q, Gh.tm(a)}], ds, Gh.rt(Gh.xa(b), k), rt.no(b, ds, k, v, hd, hR, By.nat(S.rln(b), i => @h: S.Few(1n+i, v) -> S.Few(i, v), h => {==}, +a2 => h => few.add(Nv.Term.arity(v), 1n+a2, 1n, (%Equal.sym(Nat, Nat.add(1n+a2, 1n), 1n+(1n+a2), (%Ki.add.zero(1n+a2) : {Nat.add(1n+a2, 1n) == 1n+_ : Nat}; Ki.add.succ(1n+a2, 0n))) : Ki.Yes(Ar.few(Nv.Term.arity(v), _)); h : Ki.Yes(Ar.few(Nv.Term.arity(v), Nat.add(1n+a2, 1n))))))(hf), eb2)); \{}}} : @b2: Bool -> @+hr2: Gh.wa(Gh.G.arg{q, a, b}, ds) -> @eb2: {S.isw(v, b) == b2 : Bool} -> E.No(ds, Gh.rt(Gh.xa(Gh.G.arg{q, a, b}), k))}(S.isw(v, b), hr, {==})
    case Gh.G.lab{_}:
      isw.nil(v, E.No(ds, Bk.Term.Ref{k}), df.f(ds, k, v, hd), hn)
    case Gh.G.rfl{}:
      isw.nil(v, E.No(ds, Bk.Term.Ref{k}), df.f(ds, k, v, hd), hn)
    case Gh.G.opq{_}:
      isw.nil(v, E.No(ds, Bk.Term.Ref{k}), df.f(ds, k, v, hd), hn)
    case Gh.G.tup{_, _, _}:
      isw.nil(v, E.No(ds, Bk.Term.Ref{k}), df.f(ds, k, v, hd), hn)
    case Gh.G.bad{_}:
      isw.nil(v, E.No(ds, Bk.Term.Ref{k}), df.f(ds, k, v, hd), hn)
    case Gh.G.ref{_, _}:
      isw.nil(v, E.No(ds, Bk.Term.Ref{k}), df.f(ds, k, v, hd), hn)
    case Gh.G.fun{_, _}:
      isw.nil(v, E.No(ds, Bk.Term.Ref{k}), df.f(ds, k, v, hd), hn)
    case Gh.G.par{_, _, _, _, _}:
      isw.nil(v, E.No(ds, Bk.Term.Ref{k}), df.f(ds, k, v, hd), hn)
    case Gh.G.thk{_, _}:
      isw.nil(v, E.No(ds, Bk.Term.Ref{k}), df.f(ds, k, v, hd), hn)
    case Gh.G.nil{}:
      isw.nil(v, E.No(ds, Bk.Term.Ref{k}), df.f(ds, k, v, hd), hn)
    case Gh.G.con{_, _, _}:
      isw.nil(v, E.No(ds, Bk.Term.Ref{k}), df.f(ds, k, v, hd), hn)

