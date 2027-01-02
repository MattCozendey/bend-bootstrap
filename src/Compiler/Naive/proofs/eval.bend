# Naive: steps of Eval in a context
# =================================
#
# A value has no step. A step of a part is a step of the whole, and a part that
# is stuck makes the whole stuck, when the parts that ran before are values.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ./walk.bend as W
import ../../../Shared/proofs/kit.bend as Ki
import ../../Prims/proofs/terms.bend as Te
import ./terms.bend as Te2

# Values
# ------

def Vl(-ds: List<&2, Bk.Def>, -t: Bk.Term) -> Data:
  Ki.Yes(El.Eval.vals(ds, t, False{}))

# t has no step, and it is no value
def No(-ds: List<&2, Bk.Def>, -t: Bk.Term) -> Data:
  Ki.P2({El.Eval.step(ds, t) == None{} : Maybe<Bk.Term>}, Ki.No(El.Eval.vals(ds, t, False{})))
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

def waits.head(+ds: List<&2, Bk.Def>, t: Bk.Term, +xs: List<&2, El.Arg>, +ys: List<&2, El.Arg>, h: Ki.Yes(El.Eval.waits(El.Eval.callWalk.head(ds, t, W.app(xs, ys))))) ->
  Ki.Yes(El.Eval.waits(El.Eval.callWalk.head(ds, t, xs))):
  match t:
    case Bk.Term.Ref{+k}:
      {\{None: h3 => h3; \{Some: \{Bk.Def: _ => _ => +v => _ => h3 => (%Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.walk(v, Nil{}, xs), W.ev(W.WP(v, Nil{}, xs)), W.wp.eval(v, Nil{}, xs)) : Ki.Yes(El.Eval.waits(_)); {\{W.WR.leaf: _ => _ => _ => h2 => h2; \{W.WR.waits: _ => _ => h2 => {==}; \{W.WR.none: h2 => h2; \{}}}} : @w2: W.WR -> @h2: Ki.Yes(El.Eval.waits(W.ev(W.cont(w2, ys)))) -> Ki.Yes(El.Eval.waits(W.ev(w2)))}(W.WP(v, Nil{}, xs), (%W.wp.app(v, Nil{}, xs, ys) : Ki.Yes(El.Eval.waits(W.ev(_))); (%W.wp.eval(v, Nil{}, W.app(xs, ys)) : Ki.Yes(El.Eval.waits(_)); h3 : Ki.Yes(El.Eval.waits(W.ev(W.WP(v, Nil{}, W.app(xs, ys)))))) : Ki.Yes(El.Eval.waits(W.ev(W.cont(W.WP(v, Nil{}, xs), ys))))))); \{}}; \{}}} : @m2: Maybe<Bk.Def> -> @h3: Ki.Yes(El.Eval.waits(El.Eval.callWalk.def(m2, W.app(xs, ys)))) -> Ki.Yes(El.Eval.waits(El.Eval.callWalk.def(m2, xs)))}(El.Book.get(ds, k), h)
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
def as_args(+ds: List<&2, Bk.Def>, f: Bk.Term, h: Ki.Yes(El.Eval.vals(ds, f, True{})), g: Ki.Yes(El.Eval.waits(El.Eval.callWalk(ds, f)))) -> Vl(ds, f):
  match f:
    case Bk.Term.App{q, a, x}:
      Ki.and.i(El.Eval.vals(ds, a, True{}) && (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{})), El.Eval.waits(El.Eval.callWalk(ds, f)), h, g)
    case Bk.Term.Ref{_}:
      g
    case Bk.Term.Tup{_, _, _}:
      Ki.ff(Vl(ds, f), h)
    case Bk.Term.Var{_}:
      Ki.ff(Vl(ds, f), h)
    case Bk.Term.Ann{_, _}:
      Ki.ff(Vl(ds, f), h)
    case Bk.Term.Let{_, _, _}:
      Ki.ff(Vl(ds, f), h)
    case Bk.Term.Typ{_}:
      Ki.ff(Vl(ds, f), h)
    case Bk.Term.Min{_, _}:
      Ki.ff(Vl(ds, f), h)
    case Bk.Term.All{_, _, _}:
      Ki.ff(Vl(ds, f), h)
    case Bk.Term.Lam{_, _}:
      Ki.ff(Vl(ds, f), h)
    case Bk.Term.Sig{_, _, _}:
      Ki.ff(Vl(ds, f), h)
    case Bk.Term.Prj{_}:
      Ki.ff(Vl(ds, f), h)
    case Bk.Term.Enu{_}:
      Ki.ff(Vl(ds, f), h)
    case Bk.Term.Lab{_}:
      Ki.ff(Vl(ds, f), h)
    case Bk.Term.Mat{_, _, _}:
      Ki.ff(Vl(ds, f), h)
    case Bk.Term.Efq{}:
      Ki.ff(Vl(ds, f), h)
    case Bk.Term.Eql{_, _, _}:
      Ki.ff(Vl(ds, f), h)
    case Bk.Term.Rfl{}:
      Ki.ff(Vl(ds, f), h)
    case Bk.Term.Rwt{_, _, _}:
      Ki.ff(Vl(ds, f), h)

# the function of an application that is a value is a value
def vals.fun(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +h: Vl(ds, Bk.Term.App{q, f, x})) -> Vl(ds, f):
  +ok = El.Eval.vals(ds, f, True{}) && (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{}))
  +ws = Te2.waits.callWalk(ds, q, f, x)
  as_args(ds, f, Ki.and.l(El.Eval.vals(ds, f, True{}), Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{}), Ki.and.l(ok, ws, h)),
    waits.head(ds, El.Term.head(f), El.Term.args(f, Nil{}), [El.Arg{q, x}], (%args.app(f, Nil{}, [El.Arg{q, x}]) : Ki.Yes(El.Eval.waits(El.Eval.callWalk.head(ds, El.Term.head(f), _))); Ki.and.r(ok, ws, h) : Ki.Yes(El.Eval.waits(El.Eval.callWalk.head(ds, El.Term.head(f), W.app(El.Term.args(f, Nil{}), [El.Arg{q, x}])))))))

def call.waits(ok: Bool, r: Maybe<Maybe<Bk.Term>>, h: Ki.Yes(El.Eval.waits(r))) -> {El.Eval.call.if(ok, r) == None{} : Maybe<Bk.Term>}:
  match ok r:
    case True{} None{}:
      {==}
    case True{} Some{None{}}:
      {==}
    case True{} Some{Some{t}}:
      Ki.ff({Some{t} == None{} : Maybe<Bk.Term>}, h)
    case False{} _:
      {==}

# the redex of a spine of a def is a call
def redex.call(+ds: List<&2, Bk.Def>, +q: Bk.Quan, f: Bk.Term, +x: Bk.Term, h: Ki.Yes(El.Eval.vals(ds, f, True{}))) ->
  {El.Eval.redex(ds, q, f, x) == Te2.call.App(ds, q, f, x) : Maybe<Bk.Term>}:
  match f:
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Var{_}:
      Ki.ff({El.Eval.redex(ds, q, f, x) == Te2.call.App(ds, q, f, x) : Maybe<Bk.Term>}, h)
    case Bk.Term.Ann{_, _}:
      Ki.ff({El.Eval.redex(ds, q, f, x) == Te2.call.App(ds, q, f, x) : Maybe<Bk.Term>}, h)
    case Bk.Term.Let{_, _, _}:
      Ki.ff({El.Eval.redex(ds, q, f, x) == Te2.call.App(ds, q, f, x) : Maybe<Bk.Term>}, h)
    case Bk.Term.Typ{_}:
      Ki.ff({El.Eval.redex(ds, q, f, x) == Te2.call.App(ds, q, f, x) : Maybe<Bk.Term>}, h)
    case Bk.Term.Min{_, _}:
      Ki.ff({El.Eval.redex(ds, q, f, x) == Te2.call.App(ds, q, f, x) : Maybe<Bk.Term>}, h)
    case Bk.Term.All{_, _, _}:
      Ki.ff({El.Eval.redex(ds, q, f, x) == Te2.call.App(ds, q, f, x) : Maybe<Bk.Term>}, h)
    case Bk.Term.Lam{_, _}:
      Ki.ff({El.Eval.redex(ds, q, f, x) == Te2.call.App(ds, q, f, x) : Maybe<Bk.Term>}, h)
    case Bk.Term.Sig{_, _, _}:
      Ki.ff({El.Eval.redex(ds, q, f, x) == Te2.call.App(ds, q, f, x) : Maybe<Bk.Term>}, h)
    case Bk.Term.Tup{_, _, _}:
      Ki.ff({El.Eval.redex(ds, q, f, x) == Te2.call.App(ds, q, f, x) : Maybe<Bk.Term>}, h)
    case Bk.Term.Prj{_}:
      Ki.ff({El.Eval.redex(ds, q, f, x) == Te2.call.App(ds, q, f, x) : Maybe<Bk.Term>}, h)
    case Bk.Term.Enu{_}:
      Ki.ff({El.Eval.redex(ds, q, f, x) == Te2.call.App(ds, q, f, x) : Maybe<Bk.Term>}, h)
    case Bk.Term.Lab{_}:
      Ki.ff({El.Eval.redex(ds, q, f, x) == Te2.call.App(ds, q, f, x) : Maybe<Bk.Term>}, h)
    case Bk.Term.Mat{_, _, _}:
      Ki.ff({El.Eval.redex(ds, q, f, x) == Te2.call.App(ds, q, f, x) : Maybe<Bk.Term>}, h)
    case Bk.Term.Efq{}:
      Ki.ff({El.Eval.redex(ds, q, f, x) == Te2.call.App(ds, q, f, x) : Maybe<Bk.Term>}, h)
    case Bk.Term.Eql{_, _, _}:
      Ki.ff({El.Eval.redex(ds, q, f, x) == Te2.call.App(ds, q, f, x) : Maybe<Bk.Term>}, h)
    case Bk.Term.Rfl{}:
      Ki.ff({El.Eval.redex(ds, q, f, x) == Te2.call.App(ds, q, f, x) : Maybe<Bk.Term>}, h)
    case Bk.Term.Rwt{_, _, _}:
      Ki.ff({El.Eval.redex(ds, q, f, x) == Te2.call.App(ds, q, f, x) : Maybe<Bk.Term>}, h)

# a value has no step
def OrNone(v: Bool, -s: Maybe<Bk.Term>) -> Data:
  match v:
    case True{}:
      {s == None{} : Maybe<Bk.Term>}
    case False{}:
      Ki.Yes(True{})

def app.none(q: Bk.Quan, -f: Bk.Term, -x: Bk.Term, sf: Maybe<Bk.Term>, vf: Bool, sx: Maybe<Bk.Term>, vx: Bool, -r: Maybe<Bk.Term>,
  ef: {sf == None{} : Maybe<Bk.Term>}, hf: Ki.Yes(vf), hx: Ki.Yes(Bool.or(Bool.not(El.Quan.live(q)), vx)), ex: OrNone(vx, sx), er: {r == None{} : Maybe<Bk.Term>}) ->
  {El.Eval.step.app(q, f, x, sf, vf, El.Quan.live(q), sx, vx, r) == None{} : Maybe<Bk.Term>}:
  %Equal.sym(Maybe<Bk.Term>, sf, None{}, ef) : {El.Eval.step.app(q, f, x, _, vf, El.Quan.live(q), sx, vx, r) == None{} : Maybe<Bk.Term>}
  %Equal.sym(Bool, vf, True{}, hf) : {El.Eval.step.app(q, f, x, None{}, _, El.Quan.live(q), sx, vx, r) == None{} : Maybe<Bk.Term>}
  {\{Bk.Quan.Q0: _ => hx2 => ex2 => er; \{Bk.Quan.Q1: \{True: hx2 => ex2 => (%Equal.sym(Maybe<Bk.Term>, sx, None{}, ex2) : {El.Eval.step.app(Bk.Quan.Q1{}, f, x, None{}, True{}, True{}, _, True{}, r) == None{} : Maybe<Bk.Term>}; er); \{False: hx2 => ex2 => Ki.ff({El.Eval.step.app(Bk.Quan.Q1{}, f, x, None{}, True{}, True{}, sx, False{}, r) == None{} : Maybe<Bk.Term>}, hx2); \{}}}; \{Bk.Quan.Q2: \{True: hx2 => ex2 => (%Equal.sym(Maybe<Bk.Term>, sx, None{}, ex2) : {El.Eval.step.app(Bk.Quan.Q2{}, f, x, None{}, True{}, True{}, _, True{}, r) == None{} : Maybe<Bk.Term>}; er); \{False: hx2 => ex2 => Ki.ff({El.Eval.step.app(Bk.Quan.Q2{}, f, x, None{}, True{}, True{}, sx, False{}, r) == None{} : Maybe<Bk.Term>}, hx2); \{}}}; \{}}}} : @q2: Bk.Quan -> @vx2: Bool -> @hx2: Ki.Yes(Bool.or(Bool.not(El.Quan.live(q2)), vx2)) -> @ex2: OrNone(vx2, sx) -> {El.Eval.step.app(q2, f, x, None{}, True{}, El.Quan.live(q2), sx, vx2, r) == None{} : Maybe<Bk.Term>}}(q, vx, hx, ex)

def tup.none(q: Bk.Quan, -a: Bk.Term, -b: Bk.Term, -sa: Maybe<Bk.Term>, va: Bool, -sb: Maybe<Bk.Term>,
  ha: Ki.Yes(Bool.or(Bool.not(El.Quan.live(q)), va)), ea: OrNone(va, sa), eb: {sb == None{} : Maybe<Bk.Term>}) ->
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
      Ki.ff({El.Eval.step.tup(q, a, b, True{}, sa, va, sb) == None{} : Maybe<Bk.Term>}, ha)
    case Bk.Quan.Q2{} False{}:
      Ki.ff({El.Eval.step.tup(q, a, b, True{}, sa, va, sb) == None{} : Maybe<Bk.Term>}, ha)

def or.none(v: Bool, -s: Maybe<Bk.Term>, f: @h: Ki.Yes(v) -> {s == None{} : Maybe<Bk.Term>}) -> OrNone(v, s):
  match v:
    case True{}:
      f({==})
    case False{}:
      {==}

def vl.none(+ds: List<&2, Bk.Def>, +t: Bk.Term, h: Vl(ds, t)) -> {El.Eval.step(ds, t) == None{} : Maybe<Bk.Term>}:
  match t:
    case Bk.Term.Tup{+q, +a, +b}:
      -t1 = El.Eval.vals(ds, b, False{})
      +g = {h : Ki.Yes(Bool.and(Te.or.vals(q, ds, a), t1))}
      tup.none(q, a, b, El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}), El.Eval.step(ds, b),
        Ki.and.l(Te.or.vals(q, ds, a), t1, g),
        or.none(El.Eval.vals(ds, a, False{}), El.Eval.step(ds, a), e => vl.none(ds, a, e)),
        vl.none(ds, b, Ki.and.r(Te.or.vals(q, ds, a), t1, g)))
    case Bk.Term.App{+q, +f, +x}:
      +t3 = El.Eval.vals(ds, f, True{})
      +t2 = El.Eval.vals(ds, x, False{})
      +g = {h : Vl(ds, t)}
      +ok = t3 && (Bool.not(El.Quan.live(q)) || t2)
      +ws = El.Eval.waits(El.Eval.callWalk(ds, t))
      +o2 = Ki.and.l(ok, ws, g)
      +vf = vals.fun(ds, q, f, x, g)
      app.none(q, f, x, El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Eval.step(ds, x), t2, El.Eval.redex(ds, q, f, x),
        vl.none(ds, f, vf), vf, Ki.and.r(t3, Bool.not(El.Quan.live(q)) || t2, o2),
        or.none(t2, El.Eval.step(ds, x), e => vl.none(ds, x, e)),
        (%call.waits(El.Eval.vals(ds, t, True{}), El.Eval.callWalk(ds, t), Ki.and.r(ok, ws, g)) : {El.Eval.redex(ds, q, f, x) == _ : Maybe<Bk.Term>}; redex.call(ds, q, f, x, Ki.and.l(t3, Bool.not(El.Quan.live(q)) || t2, o2))))
    case Bk.Term.Ref{+k}:
      call.waits(True{}, El.Eval.callWalk(ds, t), h)
    case Bk.Term.Var{_}:
      Ki.ff({None{} == None{} : Maybe<Bk.Term>}, h)
    case Bk.Term.Ann{x, T}:
      Ki.ff({Some{x} == None{} : Maybe<Bk.Term>}, h)
    case Bk.Term.Let{_, _, _}:
      Ki.ff({El.Eval.step(ds, t) == None{} : Maybe<Bk.Term>}, h)
    case Bk.Term.Min{_, _}:
      Ki.ff({El.Eval.step(ds, t) == None{} : Maybe<Bk.Term>}, h)
    case Bk.Term.Rwt{e, P, f}:
      Ki.ff({El.Eval.step(ds, Bk.Term.Rwt{e, P, f}) == None{} : Maybe<Bk.Term>}, h)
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
