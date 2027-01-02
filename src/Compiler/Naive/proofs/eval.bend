# Naive: steps of Eval in a context
# =================================
#
# A value has no step. A step of a part is a step of the whole, and a part that
# is stuck makes the whole stuck, when the parts that ran before are values.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ./kit.bend as K
import ./walk.bend as W

# Values
# ------

def Vl(-ds: List<&2, Bk.Def>, -t: Bk.Term) -> Data:
  {El.Eval.vals(ds, t, False{}) == True{} : Bool}

# t has no step, and it is no value
def No(-ds: List<&2, Bk.Def>, -t: Bk.Term) -> Data:
  K.P2({El.Eval.step(ds, t) == None{} : Maybe<Bk.Term>}, {El.Eval.vals(ds, t, False{}) == False{} : Bool})

def and.f(a: Bool) -> {Bool.and(a, False{}) == False{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def args.app(t: Bk.Term, +xs: List<&2, El.Arg>, +ys: List<&2, El.Arg>) -> {El.Term.args(t, W.app(xs, ys)) == W.app(El.Term.args(t, xs), ys) : List<&2, El.Arg>}:
  match t:
    case Bk.Term.App{+q, f, +x}:
      args.app(f, Con{El.Arg{q, x}, xs}, ys)
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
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
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def waits.head(+ds: List<&2, Bk.Def>, t: Bk.Term, +xs: List<&2, El.Arg>, +ys: List<&2, El.Arg>, h: {El.Eval.waits(El.Eval.callWalk.head(ds, t, W.app(xs, ys))) == True{} : Bool}) ->
  {El.Eval.waits(El.Eval.callWalk.head(ds, t, xs)) == True{} : Bool}:
  match t:
    case Bk.Term.Ref{+k}:
      {\{None: h3 => h3; \{Some: \{Bk.Def: _ => _ => +v => _ => h3 => (%Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.walk(v, Nil{}, xs), W.ev(W.WP(v, Nil{}, xs)), W.wp.eval(v, Nil{}, xs)) : {El.Eval.waits(_) == True{} : Bool}; {\{W.WR.leaf: _ => _ => _ => h2 => h2; \{W.WR.waits: _ => _ => h2 => {==}; \{W.WR.none: h2 => h2; \{}}}} : @w2: W.WR -> @h2: {El.Eval.waits(W.ev(W.cont(w2, ys))) == True{} : Bool} -> {El.Eval.waits(W.ev(w2)) == True{} : Bool}}(W.WP(v, Nil{}, xs), (%W.wp.app(v, Nil{}, xs, ys) : {El.Eval.waits(W.ev(_)) == True{} : Bool}; (%W.wp.eval(v, Nil{}, W.app(xs, ys)) : {El.Eval.waits(_) == True{} : Bool}; h3 : {El.Eval.waits(W.ev(W.WP(v, Nil{}, W.app(xs, ys)))) == True{} : Bool}) : {El.Eval.waits(W.ev(W.cont(W.WP(v, Nil{}, xs), ys))) == True{} : Bool}))); \{}}; \{}}} : @m2: Maybe<Bk.Def> -> @h3: {El.Eval.waits(El.Eval.callWalk.def(m2, W.app(xs, ys))) == True{} : Bool} -> {El.Eval.waits(El.Eval.callWalk.def(m2, xs)) == True{} : Bool}}(El.Book.get(ds, k), h)
    case Bk.Term.Var{_}:
      h
    case Bk.Term.Ann{_, _}:
      h
    case Bk.Term.Let{_, _, _}:
      h
    case Bk.Term.Typ{_}:
      h
    case Bk.Term.Min{_, _}:
      h
    case Bk.Term.All{_, _, _}:
      h
    case Bk.Term.Lam{_, _}:
      h
    case Bk.Term.App{_, _, _}:
      h
    case Bk.Term.Sig{_, _, _}:
      h
    case Bk.Term.Tup{_, _, _}:
      h
    case Bk.Term.Prj{_}:
      h
    case Bk.Term.Enu{_}:
      h
    case Bk.Term.Lab{_}:
      h
    case Bk.Term.Mat{_, _, _}:
      h
    case Bk.Term.Efq{}:
      h
    case Bk.Term.Eql{_, _, _}:
      h
    case Bk.Term.Rfl{}:
      h
    case Bk.Term.Rwt{_, _, _}:
      h

# as arguments: f is a spine of a def on values
def as_args(+ds: List<&2, Bk.Def>, f: Bk.Term, h: {El.Eval.vals(ds, f, True{}) == True{} : Bool}, g: {El.Eval.waits(El.Eval.callWalk(ds, f)) == True{} : Bool}) -> Vl(ds, f):
  match f:
    case Bk.Term.App{q, a, x}:
      K.and.i(El.Eval.vals(ds, a, True{}) && (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{})), El.Eval.waits(El.Eval.callWalk(ds, f)), h, g)
    case Bk.Term.Ref{_}:
      g
    case Bk.Term.Tup{_, _, _}:
      K.ff(Vl(ds, f), h)
    case Bk.Term.Var{_}:
      K.ff(Vl(ds, f), h)
    case Bk.Term.Ann{_, _}:
      K.ff(Vl(ds, f), h)
    case Bk.Term.Let{_, _, _}:
      K.ff(Vl(ds, f), h)
    case Bk.Term.Typ{_}:
      K.ff(Vl(ds, f), h)
    case Bk.Term.Min{_, _}:
      K.ff(Vl(ds, f), h)
    case Bk.Term.All{_, _, _}:
      K.ff(Vl(ds, f), h)
    case Bk.Term.Lam{_, _}:
      K.ff(Vl(ds, f), h)
    case Bk.Term.Sig{_, _, _}:
      K.ff(Vl(ds, f), h)
    case Bk.Term.Prj{_}:
      K.ff(Vl(ds, f), h)
    case Bk.Term.Enu{_}:
      K.ff(Vl(ds, f), h)
    case Bk.Term.Lab{_}:
      K.ff(Vl(ds, f), h)
    case Bk.Term.Mat{_, _, _}:
      K.ff(Vl(ds, f), h)
    case Bk.Term.Efq{}:
      K.ff(Vl(ds, f), h)
    case Bk.Term.Eql{_, _, _}:
      K.ff(Vl(ds, f), h)
    case Bk.Term.Rfl{}:
      K.ff(Vl(ds, f), h)
    case Bk.Term.Rwt{_, _, _}:
      K.ff(Vl(ds, f), h)

# the function of an application that is a value is a value
def vals.fun(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +h: Vl(ds, Bk.Term.App{q, f, x})) -> Vl(ds, f):
  +ok = El.Eval.vals(ds, f, True{}) && (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{}))
  +ws = El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, f, x}))
  as_args(ds, f, K.and.l(El.Eval.vals(ds, f, True{}), Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{}), K.and.l(ok, ws, h)),
    waits.head(ds, El.Term.head(f), El.Term.args(f, Nil{}), [El.Arg{q, x}], (%args.app(f, Nil{}, [El.Arg{q, x}]) : {El.Eval.waits(El.Eval.callWalk.head(ds, El.Term.head(f), _)) == True{} : Bool}; K.and.r(ok, ws, h) : {El.Eval.waits(El.Eval.callWalk.head(ds, El.Term.head(f), W.app(El.Term.args(f, Nil{}), [El.Arg{q, x}]))) == True{} : Bool})))

def call.waits(ok: Bool, r: Maybe<Maybe<Bk.Term>>, h: {El.Eval.waits(r) == True{} : Bool}) -> {El.Eval.call.if(ok, r) == None{} : Maybe<Bk.Term>}:
  match ok r:
    case True{} None{}:
      {==}
    case True{} Some{None{}}:
      {==}
    case True{} Some{Some{t}}:
      K.ff({Some{t} == None{} : Maybe<Bk.Term>}, h)
    case False{} _:
      {==}

# the redex of a spine of a def is a call
def redex.call(+ds: List<&2, Bk.Def>, +q: Bk.Quan, f: Bk.Term, +x: Bk.Term, h: {El.Eval.vals(ds, f, True{}) == True{} : Bool}) ->
  {El.Eval.redex(ds, q, f, x) == El.Eval.call(ds, Bk.Term.App{q, f, x}) : Maybe<Bk.Term>}:
  match f:
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Var{_}:
      K.ff({El.Eval.redex(ds, q, f, x) == El.Eval.call(ds, Bk.Term.App{q, f, x}) : Maybe<Bk.Term>}, h)
    case Bk.Term.Ann{_, _}:
      K.ff({El.Eval.redex(ds, q, f, x) == El.Eval.call(ds, Bk.Term.App{q, f, x}) : Maybe<Bk.Term>}, h)
    case Bk.Term.Let{_, _, _}:
      K.ff({El.Eval.redex(ds, q, f, x) == El.Eval.call(ds, Bk.Term.App{q, f, x}) : Maybe<Bk.Term>}, h)
    case Bk.Term.Typ{_}:
      K.ff({El.Eval.redex(ds, q, f, x) == El.Eval.call(ds, Bk.Term.App{q, f, x}) : Maybe<Bk.Term>}, h)
    case Bk.Term.Min{_, _}:
      K.ff({El.Eval.redex(ds, q, f, x) == El.Eval.call(ds, Bk.Term.App{q, f, x}) : Maybe<Bk.Term>}, h)
    case Bk.Term.All{_, _, _}:
      K.ff({El.Eval.redex(ds, q, f, x) == El.Eval.call(ds, Bk.Term.App{q, f, x}) : Maybe<Bk.Term>}, h)
    case Bk.Term.Lam{_, _}:
      K.ff({El.Eval.redex(ds, q, f, x) == El.Eval.call(ds, Bk.Term.App{q, f, x}) : Maybe<Bk.Term>}, h)
    case Bk.Term.Sig{_, _, _}:
      K.ff({El.Eval.redex(ds, q, f, x) == El.Eval.call(ds, Bk.Term.App{q, f, x}) : Maybe<Bk.Term>}, h)
    case Bk.Term.Tup{_, _, _}:
      K.ff({El.Eval.redex(ds, q, f, x) == El.Eval.call(ds, Bk.Term.App{q, f, x}) : Maybe<Bk.Term>}, h)
    case Bk.Term.Prj{_}:
      K.ff({El.Eval.redex(ds, q, f, x) == El.Eval.call(ds, Bk.Term.App{q, f, x}) : Maybe<Bk.Term>}, h)
    case Bk.Term.Enu{_}:
      K.ff({El.Eval.redex(ds, q, f, x) == El.Eval.call(ds, Bk.Term.App{q, f, x}) : Maybe<Bk.Term>}, h)
    case Bk.Term.Lab{_}:
      K.ff({El.Eval.redex(ds, q, f, x) == El.Eval.call(ds, Bk.Term.App{q, f, x}) : Maybe<Bk.Term>}, h)
    case Bk.Term.Mat{_, _, _}:
      K.ff({El.Eval.redex(ds, q, f, x) == El.Eval.call(ds, Bk.Term.App{q, f, x}) : Maybe<Bk.Term>}, h)
    case Bk.Term.Efq{}:
      K.ff({El.Eval.redex(ds, q, f, x) == El.Eval.call(ds, Bk.Term.App{q, f, x}) : Maybe<Bk.Term>}, h)
    case Bk.Term.Eql{_, _, _}:
      K.ff({El.Eval.redex(ds, q, f, x) == El.Eval.call(ds, Bk.Term.App{q, f, x}) : Maybe<Bk.Term>}, h)
    case Bk.Term.Rfl{}:
      K.ff({El.Eval.redex(ds, q, f, x) == El.Eval.call(ds, Bk.Term.App{q, f, x}) : Maybe<Bk.Term>}, h)
    case Bk.Term.Rwt{_, _, _}:
      K.ff({El.Eval.redex(ds, q, f, x) == El.Eval.call(ds, Bk.Term.App{q, f, x}) : Maybe<Bk.Term>}, h)

# a value has no step
def OrNone(v: Bool, -s: Maybe<Bk.Term>) -> Data:
  match v:
    case True{}:
      {s == None{} : Maybe<Bk.Term>}
    case False{}:
      {True{} == True{} : Bool}

def app.none(q: Bk.Quan, -f: Bk.Term, -x: Bk.Term, sf: Maybe<Bk.Term>, vf: Bool, sx: Maybe<Bk.Term>, vx: Bool, -r: Maybe<Bk.Term>,
  ef: {sf == None{} : Maybe<Bk.Term>}, hf: {vf == True{} : Bool}, hx: {Bool.or(Bool.not(El.Quan.live(q)), vx) == True{} : Bool}, ex: OrNone(vx, sx), er: {r == None{} : Maybe<Bk.Term>}) ->
  {El.Eval.step.app(q, f, x, sf, vf, El.Quan.live(q), sx, vx, r) == None{} : Maybe<Bk.Term>}:
  %Equal.sym(Maybe<Bk.Term>, sf, None{}, ef) : {El.Eval.step.app(q, f, x, _, vf, El.Quan.live(q), sx, vx, r) == None{} : Maybe<Bk.Term>}
  %Equal.sym(Bool, vf, True{}, hf) : {El.Eval.step.app(q, f, x, None{}, _, El.Quan.live(q), sx, vx, r) == None{} : Maybe<Bk.Term>}
  {\{Bk.Quan.Q0: _ => hx2 => ex2 => er; \{Bk.Quan.Q1: \{True: hx2 => ex2 => (%Equal.sym(Maybe<Bk.Term>, sx, None{}, ex2) : {El.Eval.step.app(Bk.Quan.Q1{}, f, x, None{}, True{}, True{}, _, True{}, r) == None{} : Maybe<Bk.Term>}; er); \{False: hx2 => ex2 => K.ff({El.Eval.step.app(Bk.Quan.Q1{}, f, x, None{}, True{}, True{}, sx, False{}, r) == None{} : Maybe<Bk.Term>}, hx2); \{}}}; \{Bk.Quan.Q2: \{True: hx2 => ex2 => (%Equal.sym(Maybe<Bk.Term>, sx, None{}, ex2) : {El.Eval.step.app(Bk.Quan.Q2{}, f, x, None{}, True{}, True{}, _, True{}, r) == None{} : Maybe<Bk.Term>}; er); \{False: hx2 => ex2 => K.ff({El.Eval.step.app(Bk.Quan.Q2{}, f, x, None{}, True{}, True{}, sx, False{}, r) == None{} : Maybe<Bk.Term>}, hx2); \{}}}; \{}}}} : @q2: Bk.Quan -> @vx2: Bool -> @hx2: {Bool.or(Bool.not(El.Quan.live(q2)), vx2) == True{} : Bool} -> @ex2: OrNone(vx2, sx) -> {El.Eval.step.app(q2, f, x, None{}, True{}, El.Quan.live(q2), sx, vx2, r) == None{} : Maybe<Bk.Term>}}(q, vx, hx, ex)

def tup.none(q: Bk.Quan, -a: Bk.Term, -b: Bk.Term, -sa: Maybe<Bk.Term>, va: Bool, -sb: Maybe<Bk.Term>,
  ha: {Bool.or(Bool.not(El.Quan.live(q)), va) == True{} : Bool}, ea: OrNone(va, sa), eb: {sb == None{} : Maybe<Bk.Term>}) ->
  {El.Eval.step.tup(q, a, b, El.Quan.live(q), sa, va, sb) == None{} : Maybe<Bk.Term>}:
  match q va:
    case Bk.Quan.Q0{} _:
      %Equal.sym(Maybe<Bk.Term>, sb, None{}, eb) : {El.Eval.step.tup_b(q, a, _) == None{} : Maybe<Bk.Term>}
      {==}
    case Bk.Quan.Q1{} True{}:
      %Equal.sym(Maybe<Bk.Term>, sa, None{}, ea) : {El.Eval.step.tup(q, a, b, va, _, va, sb) == None{} : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, sb, None{}, eb) : {El.Eval.step.tup_b(q, a, _) == None{} : Maybe<Bk.Term>}
      {==}
    case Bk.Quan.Q2{} True{}:
      %Equal.sym(Maybe<Bk.Term>, sa, None{}, ea) : {El.Eval.step.tup(q, a, b, va, _, va, sb) == None{} : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, sb, None{}, eb) : {El.Eval.step.tup_b(q, a, _) == None{} : Maybe<Bk.Term>}
      {==}
    case Bk.Quan.Q1{} False{}:
      K.ff({El.Eval.step.tup(q, a, b, True{}, sa, va, sb) == None{} : Maybe<Bk.Term>}, ha)
    case Bk.Quan.Q2{} False{}:
      K.ff({El.Eval.step.tup(q, a, b, True{}, sa, va, sb) == None{} : Maybe<Bk.Term>}, ha)

def or.none(v: Bool, -s: Maybe<Bk.Term>, f: @h: {v == True{} : Bool} -> {s == None{} : Maybe<Bk.Term>}) -> OrNone(v, s):
  match v:
    case True{}:
      f({==})
    case False{}:
      {==}

def vl.none(+ds: List<&2, Bk.Def>, +t: Bk.Term, h: Vl(ds, t)) -> {El.Eval.step(ds, t) == None{} : Maybe<Bk.Term>}:
  match t:
    case Bk.Term.Tup{+q, +a, +b}:
      +g = {h : {Bool.and(Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, a, False{})), El.Eval.vals(ds, b, False{})) == True{} : Bool}}
      tup.none(q, a, b, El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}), El.Eval.step(ds, b),
        K.and.l(Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, a, False{})), El.Eval.vals(ds, b, False{}), g),
        or.none(El.Eval.vals(ds, a, False{}), El.Eval.step(ds, a), e => vl.none(ds, a, e)),
        vl.none(ds, b, K.and.r(Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, a, False{})), El.Eval.vals(ds, b, False{}), g)))
    case Bk.Term.App{+q, +f, +x}:
      +g = {h : Vl(ds, t)}
      +ok = El.Eval.vals(ds, f, True{}) && (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{}))
      +ws = El.Eval.waits(El.Eval.callWalk(ds, t))
      +o2 = K.and.l(ok, ws, g)
      +vf = vals.fun(ds, q, f, x, g)
      app.none(q, f, x, El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x),
        vl.none(ds, f, vf), vf, K.and.r(El.Eval.vals(ds, f, True{}), Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{}), o2),
        or.none(El.Eval.vals(ds, x, False{}), El.Eval.step(ds, x), e => vl.none(ds, x, e)),
        Equal.trans(Maybe<Bk.Term>, El.Eval.redex(ds, q, f, x), El.Eval.call(ds, t), None{},
          redex.call(ds, q, f, x, K.and.l(El.Eval.vals(ds, f, True{}), Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{}), o2)),
          call.waits(El.Eval.vals(ds, t, True{}), El.Eval.callWalk(ds, t), K.and.r(ok, ws, g))))
    case Bk.Term.Ref{+k}:
      call.waits(True{}, El.Eval.callWalk(ds, t), h)
    case Bk.Term.Var{_}:
      K.ff({None{} == None{} : Maybe<Bk.Term>}, h)
    case Bk.Term.Ann{x, T}:
      K.ff({Some{x} == None{} : Maybe<Bk.Term>}, h)
    case Bk.Term.Let{_, _, _}:
      K.ff({El.Eval.step(ds, t) == None{} : Maybe<Bk.Term>}, h)
    case Bk.Term.Min{_, _}:
      K.ff({El.Eval.step(ds, t) == None{} : Maybe<Bk.Term>}, h)
    case Bk.Term.Rwt{e, P, f}:
      K.ff({El.Eval.step(ds, Bk.Term.Rwt{e, P, f}) == None{} : Maybe<Bk.Term>}, h)
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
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
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
