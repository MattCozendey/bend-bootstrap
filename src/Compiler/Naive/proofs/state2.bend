# Naive: lemmas about states
# ==========================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../impl.bend as Nv
import ./kit.bend as K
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

# Counts
# ------

def lt.add(i: Nat, +j: Nat, x: Nat, h: {Nat.is_lt(Nat.add(i, j), x) == True{} : Bool}) -> {Nat.is_lt(i, x) == True{} : Bool}:
  match i x:
    case 0n 0n:
      Ar.lt0({Nat.is_lt(0n, 0n) == True{} : Bool}, j, h)
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      h
    case 1n+a 1n+b:
      lt.add(a, j, b, h)

def few.add(n: Maybe<&2, Nat>, +i: Nat, +j: Nat, h: {Ar.few(n, Nat.add(i, j)) == True{} : Bool}) -> {Ar.few(n, i) == True{} : Bool}:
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
      Equal.trans(Nat, Ar.alen(Gh.rapp(rest, Con{x, ys})), Nat.add(Ar.alen(rest), 1n+Ar.alen(ys)), 1n+Nat.add(Ar.alen(rest), Ar.alen(ys)), alen.rapp(rest, Con{x, ys}), K.add_succ(Ar.alen(rest), Ar.alen(ys)))

def alen.xa(R: Gh.G) -> {Ar.alen(Gh.xa(R)) == S.rln(R) : Nat}:
  match R:
    case Gh.G.arg{_, _, +b}:
      Equal.cong(Nat, Nat, n => 1n+n, Ar.alen(Gh.xa(b)), S.rln(b), alen.xa(b))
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
def rt.val(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +R: Gh.G, hd: S.DefOk(ds, k, v), hr: Gh.wa(R, ds), h: {S.isw(v, R) == True{} : Bool}) -> E.Vl(ds, Gh.rt(Gh.xa(R), k)):
  {\{Tuple: hb => _ => \{Tuple: +u => \{Tuple: +e => hw => G2.rt.vl(Gh.xa(R), k, v, ds, u, e, hb, hw, G2.args.full(R, ds, hr)); \{}}; \{}}; \{}} : @hd2: S.DefOk(ds, k, v) -> @h2: Sigma<&2, &2, Bk.Term, u2 => Sigma<&2, &2, List<&2, Bk.Term>, e2 => {rwp(v, R) == W.WR.waits{u2, e2} : W.WR}>> -> E.Vl(ds, Gh.rt(Gh.xa(R), k))}(hd, Kd.wr.wait(rwp(v, R), h))

def wait.nl(w: W.WR, h: {Ar.is_wait(w) == True{} : Bool}) -> {Ar.is_leaf(w) == False{} : Bool}:
  match w:
    case W.WR.waits{_, _}:
      {==}
    case W.WR.none{}:
      {==}
    case W.WR.leaf{_, _, _}:
      K.ff({True{} == False{} : Bool}, h)

# the walk of a function ends at no leaf after the arguments R
def nl(R: Gh.G, +v: Bk.Term, hv: {Nv.Term.is_fun(v) == True{} : Bool}, hf: S.Few(S.rln(R), v)) -> {Ar.is_leaf(rwp(v, R)) == False{} : Bool}:
  match R:
    case Gh.G.arg{+q, +a, +b}:
      Ar.no_leaf(v, Nil{}, Gh.rapp(Gh.xa(R), Nil{}), (%Equal.sym(Nat, Ar.alen(Gh.rapp(Gh.xa(R), Nil{})), S.rln(R), Equal.trans(Nat, Ar.alen(Gh.rapp(Gh.xa(R), Nil{})), Nat.add(Ar.alen(Gh.xa(R)), 0n), S.rln(R), alen.rapp(Gh.xa(R), Nil{}), Equal.trans(Nat, Nat.add(Ar.alen(Gh.xa(R)), 0n), Ar.alen(Gh.xa(R)), S.rln(R), K.add_zero(Ar.alen(Gh.xa(R))), alen.xa(R)))) : {Ar.few(Nv.Term.arity(v), _) == True{} : Bool}; hf))
    case Gh.G.lab{_}:
      wait.nl(W.WP(v, Nil{}, Nil{}), Kd.fun.waits(v, hv))
    case Gh.G.rfl{}:
      wait.nl(W.WP(v, Nil{}, Nil{}), Kd.fun.waits(v, hv))
    case Gh.G.opq{_}:
      wait.nl(W.WP(v, Nil{}, Nil{}), Kd.fun.waits(v, hv))
    case Gh.G.tup{_, _, _}:
      wait.nl(W.WP(v, Nil{}, Nil{}), Kd.fun.waits(v, hv))
    case Gh.G.bad{_}:
      wait.nl(W.WP(v, Nil{}, Nil{}), Kd.fun.waits(v, hv))
    case Gh.G.ref{_, _}:
      wait.nl(W.WP(v, Nil{}, Nil{}), Kd.fun.waits(v, hv))
    case Gh.G.fun{_, _}:
      wait.nl(W.WP(v, Nil{}, Nil{}), Kd.fun.waits(v, hv))
    case Gh.G.par{_, _, _, _, _}:
      wait.nl(W.WP(v, Nil{}, Nil{}), Kd.fun.waits(v, hv))
    case Gh.G.thk{_, _}:
      wait.nl(W.WP(v, Nil{}, Nil{}), Kd.fun.waits(v, hv))
    case Gh.G.nil{}:
      wait.nl(W.WP(v, Nil{}, Nil{}), Kd.fun.waits(v, hv))
    case Gh.G.con{_, _, _}:
      wait.nl(W.WP(v, Nil{}, Nil{}), Kd.fun.waits(v, hv))

def rwp.none(+v: Bk.Term, +R: Gh.G, hv: {Nv.Term.is_fun(v) == True{} : Bool}, hf: S.Few(S.rln(R), v), h: {S.isw(v, R) == False{} : Bool}) -> {rwp(v, R) == W.WR.none{} : W.WR}:
  {\{W.WR.waits: +w312 => +w313 => h2 => g2 => K.ft({W.WR.waits{w312, w313} == W.WR.none{} : W.WR}, h2); \{W.WR.leaf: +w314 => +w315 => +w316 => h2 => g2 => K.ft({W.WR.leaf{w314, w315, w316} == W.WR.none{} : W.WR}, g2); \{W.WR.none: h2 => g2 => {==}; \{}}}} : @w2: W.WR -> @h2: {Ar.is_wait(w2) == False{} : Bool} -> @g2: {Ar.is_leaf(w2) == False{} : Bool} -> {w2 == W.WR.none{} : W.WR}}(rwp(v, R), h, nl(R, v, hv, hf))

# App q f x of a value f has the step of its redex
def app.no(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +hf: E.Vl(ds, f), hx: {Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, x, False{})) == True{} : Bool},
  er: {El.Eval.redex(ds, q, f, x) == None{} : Maybe<Bk.Term>}, hw: {El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, f, x})) == False{} : Bool}) -> E.No(ds, Bk.Term.App{q, f, x}):
  (Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, Bk.Term.App{q, f, x}), El.Eval.redex(ds, q, f, x), None{},
      Ev.ap.step(q, ds, f, x, El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Eval.redex(ds, q, f, x), E.vl.none(ds, f, hf), hf, hx), er),
   (%Equal.sym(Bool, El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, f, x})), False{}, hw) : {Bool.and(Bool.and(El.Eval.vals(ds, f, True{}), Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, x, False{}))), _) == False{} : Bool};
     E.and.f(Bool.and(El.Eval.vals(ds, f, True{}), Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, x, False{}))))
     : {El.Eval.vals(ds, Bk.Term.App{q, f, x}, False{}) == False{} : Bool}))

def vargs.of(+ds: List<&2, Bk.Def>, +R: Gh.G, +k: List<&2, Word(8n)>, hr: Gh.wa(R, ds)) -> {El.Eval.vals(ds, Gh.rt(Gh.xa(R), k), True{}) == True{} : Bool}:
  %G2.rt.args(Gh.xa(R), k, ds) : {_ == True{} : Bool}
  G2.args.full(R, ds, hr)

# the call has no walk: the last argument
def rt.no.last(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +q: Bk.Quan, +a: Gh.G, +R: Gh.G, +hb: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, +hr: Gh.wa(Gh.G.arg{q, a, R}, ds),
  hv: E.Vl(ds, Gh.rt(Gh.xa(R), k)), hn: {rwp(v, Gh.G.arg{q, a, R}) == W.WR.none{} : W.WR}) -> E.No(ds, Gh.rt(Gh.xa(Gh.G.arg{q, a, R}), k)):
  (+hq, +ha, +hR) = hr
  +f = Gh.rt(Gh.xa(R), k)
  +x = Gh.tm(a)
  +ew = {Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, Bk.Term.App{q, f, x}), W.ev(rwp(v, Gh.G.arg{q, a, R})), None{}, G2.rt.walk(Gh.xa(Gh.G.arg{q, a, R}), k, v, ds, hb),
    Equal.cong(W.WR, Maybe<Maybe<Bk.Term>>, w => W.ev(w), rwp(v, Gh.G.arg{q, a, R}), W.WR.none{}, hn)) : {El.Eval.callWalk(ds, Bk.Term.App{q, f, x}) == None{} : Maybe<Maybe<Bk.Term>>}}
  app.no(ds, q, f, x, hv, G2.lv.or(q, Gh.full(a), ds, Gh.tm(a), hq, Kt.vl.imp(a, ds, ha)),
    Equal.trans(Maybe<Bk.Term>, El.Eval.redex(ds, q, f, x), El.Eval.call(ds, Bk.Term.App{q, f, x}), None{}, E.redex.call(ds, q, f, x, vargs.of(ds, R, k, hR)),
      (%Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, Bk.Term.App{q, f, x}), None{}, ew) : {El.Eval.call.if(El.Eval.vals(ds, Bk.Term.App{q, f, x}, True{}), _) == None{} : Maybe<Bk.Term>};
        By.bool(El.Eval.vals(ds, Bk.Term.App{q, f, x}, True{}), ok => {El.Eval.call.if(ok, None{}) == None{} : Maybe<Bk.Term>}, {==}, {==}) : {El.Eval.call(ds, Bk.Term.App{q, f, x}) == None{} : Maybe<Bk.Term>})),
    (%Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, Bk.Term.App{q, f, x}), None{}, ew) : {El.Eval.waits(_) == False{} : Bool}; {==} : {El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, f, x})) == False{} : Bool}))

# the parts of what a function's def is
def df.b(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -v: Bk.Term, h: S.DefOk(ds, k, v)) -> {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}:
  (b, _) = h
  b

def df.f(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -v: Bk.Term, h: S.DefOk(ds, k, v)) -> {Nv.Term.is_fun(v) == True{} : Bool}:
  (_, f) = h
  f

def isw.nil(+v: Bk.Term, -X: Data, ht: {Nv.Term.is_fun(v) == True{} : Bool}, h: {Ar.is_wait(W.WP(v, Nil{}, Nil{})) == False{} : Bool}) -> X:
  K.ft(X, Equal.trans(Bool, True{}, Ar.is_wait(W.WP(v, Nil{}, Nil{})), False{}, Equal.sym(Bool, Ar.is_wait(W.WP(v, Nil{}, Nil{})), True{}, Kd.fun.waits(v, ht)), h))

# the call has no walk: Eval is stuck
def rt.no(R: Gh.G, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +hd: S.DefOk(ds, k, v), +hr: Gh.wa(R, ds), +hf: S.Few(S.rln(R), v), hn: {S.isw(v, R) == False{} : Bool}) -> E.No(ds, Gh.rt(Gh.xa(R), k)):
  match R:
    case Gh.G.arg{+q, +a, +b}:
      (_, _, hR) = hr
      {\{True: \{Tuple: +w317 => \{Tuple: +w318 => +hR2 => eb2 => rt.no.last(ds, k, v, q, a, b, df.b(ds, k, v, hd), (w317, (w318, hR2)), rt.val(ds, k, v, b, hd, hR2, eb2), rwp.none(v, Gh.G.arg{q, a, b}, df.f(ds, k, v, hd), hf, hn)); \{}}; \{}}; \{False: +hr2 => eb2 => Cx.args.no([El.Arg{q, Gh.tm(a)}], ds, Gh.rt(Gh.xa(b), k), rt.no(b, ds, k, v, hd, hR, By.nat(S.rln(b), i => @h: S.Few(1n+i, v) -> S.Few(i, v), h => {==}, +a2 => h => few.add(Nv.Term.arity(v), 1n+a2, 1n, (%Equal.sym(Nat, Nat.add(1n+a2, 1n), 1n+(1n+a2), Equal.trans(Nat, Nat.add(1n+a2, 1n), 1n+Nat.add(1n+a2, 0n), 1n+(1n+a2), K.add_succ(1n+a2, 0n), Equal.cong(Nat, Nat, n2 => 1n+n2, Nat.add(1n+a2, 0n), 1n+a2, K.add_zero(1n+a2)))) : {Ar.few(Nv.Term.arity(v), _) == True{} : Bool}; h : {Ar.few(Nv.Term.arity(v), Nat.add(1n+a2, 1n)) == True{} : Bool})))(hf), eb2)); \{}}} : @b2: Bool -> @+hr2: Gh.wa(Gh.G.arg{q, a, b}, ds) -> @eb2: {S.isw(v, b) == b2 : Bool} -> E.No(ds, Gh.rt(Gh.xa(Gh.G.arg{q, a, b}), k))}(S.isw(v, b), hr, {==})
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

