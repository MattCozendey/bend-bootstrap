# Prims: the calls of a def
# =========================
#
# A call takes its arguments one by one: the def with some of them is a value as
# long as its case tree waits for more.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ./kit.bend as K
import ./ctx.bend as C
import ./walk.bend as W

def bod(m: Maybe<Bk.Def>) -> Maybe<Bk.Term>:
  match m:
    case None{}:
      m
    case Some{Bk.Def{_, _, v, _}}:
      Some{v}

# the first def k of ds has the body b
def Body(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -b: Bk.Term) -> Data:
  {bod(El.Book.get(ds, k)) == Some{b} : Maybe<Bk.Term>}

def app(xs: List<&2, El.Arg>, ys: List<&2, El.Arg>) -> List<&2, El.Arg>:
  List.append(&2, El.Arg, xs, ys)

def args.app(t: Bk.Term, +xs: List<&2, El.Arg>, +ys: List<&2, El.Arg>) -> {El.Term.args(t, app(xs, ys)) == app(El.Term.args(t, xs), ys) : List<&2, El.Arg>}:
  match t:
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
    case Bk.Term.App{+x0, +x1, +x2}:
      args.app(x1, Con{El.Arg{x0, x2}, xs}, ys)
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

# a def, or a call
def is_call(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Ref{_}:
      True{}
    case Bk.Term.App{_, _, _}:
      True{}
    case _:
      False{}

def redex.call(f: Bk.Term, +ds: List<&2, Bk.Def>, +q: Bk.Quan, +x: Bk.Term, h: {is_call(f) == True{} : Bool}) -> {El.Eval.redex(ds, q, f, x) == El.Eval.call(ds, Bk.Term.App{q, f, x}) : Maybe<Bk.Term>}:
  match f:
    case Bk.Term.Var{_}:
      K.ff({El.Eval.redex(ds, q, f, x) == El.Eval.call(ds, Bk.Term.App{q, f, x}) : Maybe<Bk.Term>}, h)
    case Bk.Term.Ref{_}:
      {==}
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
    case Bk.Term.App{_, _, _}:
      {==}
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

def vals.split(f: Bk.Term, +ds: List<&2, Bk.Def>, h: {is_call(f) == True{} : Bool}) ->
  {El.Eval.vals(ds, f, False{}) == Bool.and(El.Eval.vals(ds, f, True{}), El.Eval.waits(El.Eval.callWalk(ds, f))) : Bool}:
  match f:
    case Bk.Term.Var{_}:
      K.ff({El.Eval.vals(ds, f, False{}) == Bool.and(El.Eval.vals(ds, f, True{}), El.Eval.waits(El.Eval.callWalk(ds, f))) : Bool}, h)
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      K.ff({El.Eval.vals(ds, f, False{}) == Bool.and(El.Eval.vals(ds, f, True{}), El.Eval.waits(El.Eval.callWalk(ds, f))) : Bool}, h)
    case Bk.Term.Let{_, _, _}:
      K.ff({El.Eval.vals(ds, f, False{}) == Bool.and(El.Eval.vals(ds, f, True{}), El.Eval.waits(El.Eval.callWalk(ds, f))) : Bool}, h)
    case Bk.Term.Typ{_}:
      K.ff({El.Eval.vals(ds, f, False{}) == Bool.and(El.Eval.vals(ds, f, True{}), El.Eval.waits(El.Eval.callWalk(ds, f))) : Bool}, h)
    case Bk.Term.Min{_, _}:
      K.ff({El.Eval.vals(ds, f, False{}) == Bool.and(El.Eval.vals(ds, f, True{}), El.Eval.waits(El.Eval.callWalk(ds, f))) : Bool}, h)
    case Bk.Term.All{_, _, _}:
      K.ff({El.Eval.vals(ds, f, False{}) == Bool.and(El.Eval.vals(ds, f, True{}), El.Eval.waits(El.Eval.callWalk(ds, f))) : Bool}, h)
    case Bk.Term.Lam{_, _}:
      K.ff({El.Eval.vals(ds, f, False{}) == Bool.and(El.Eval.vals(ds, f, True{}), El.Eval.waits(El.Eval.callWalk(ds, f))) : Bool}, h)
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      K.ff({El.Eval.vals(ds, f, False{}) == Bool.and(El.Eval.vals(ds, f, True{}), El.Eval.waits(El.Eval.callWalk(ds, f))) : Bool}, h)
    case Bk.Term.Tup{_, _, _}:
      K.ff({El.Eval.vals(ds, f, False{}) == Bool.and(El.Eval.vals(ds, f, True{}), El.Eval.waits(El.Eval.callWalk(ds, f))) : Bool}, h)
    case Bk.Term.Prj{_}:
      K.ff({El.Eval.vals(ds, f, False{}) == Bool.and(El.Eval.vals(ds, f, True{}), El.Eval.waits(El.Eval.callWalk(ds, f))) : Bool}, h)
    case Bk.Term.Enu{_}:
      K.ff({El.Eval.vals(ds, f, False{}) == Bool.and(El.Eval.vals(ds, f, True{}), El.Eval.waits(El.Eval.callWalk(ds, f))) : Bool}, h)
    case Bk.Term.Lab{_}:
      K.ff({El.Eval.vals(ds, f, False{}) == Bool.and(El.Eval.vals(ds, f, True{}), El.Eval.waits(El.Eval.callWalk(ds, f))) : Bool}, h)
    case Bk.Term.Mat{_, _, _}:
      K.ff({El.Eval.vals(ds, f, False{}) == Bool.and(El.Eval.vals(ds, f, True{}), El.Eval.waits(El.Eval.callWalk(ds, f))) : Bool}, h)
    case Bk.Term.Efq{}:
      K.ff({El.Eval.vals(ds, f, False{}) == Bool.and(El.Eval.vals(ds, f, True{}), El.Eval.waits(El.Eval.callWalk(ds, f))) : Bool}, h)
    case Bk.Term.Eql{_, _, _}:
      K.ff({El.Eval.vals(ds, f, False{}) == Bool.and(El.Eval.vals(ds, f, True{}), El.Eval.waits(El.Eval.callWalk(ds, f))) : Bool}, h)
    case Bk.Term.Rfl{}:
      K.ff({El.Eval.vals(ds, f, False{}) == Bool.and(El.Eval.vals(ds, f, True{}), El.Eval.waits(El.Eval.callWalk(ds, f))) : Bool}, h)
    case Bk.Term.Rwt{_, _, _}:
      K.ff({El.Eval.vals(ds, f, False{}) == Bool.and(El.Eval.vals(ds, f, True{}), El.Eval.waits(El.Eval.callWalk(ds, f))) : Bool}, h)

# Arguments
# ---------

# a live argument is a value
def Rx(-ds: List<&2, Bk.Def>, q: Bk.Quan, -x: Bk.Term) -> Data:
  match q:
    case Bk.Quan.Q0{}:
      Unit
    case Bk.Quan.Q1{}:
      C.Vl(ds, x)
    case Bk.Quan.Q2{}:
      C.Vl(ds, x)

def rx.live(q: Bk.Quan, -ds: List<&2, Bk.Def>, -x: Bk.Term, h: C.Live(q), v: C.Vl(ds, x)) -> Rx(ds, q, x):
  match q:
    case Bk.Quan.Q0{}:
      K.ff(Unit, h)
    case Bk.Quan.Q1{}:
      v
    case Bk.Quan.Q2{}:
      v

def rx.vals(q: Bk.Quan, -ds: List<&2, Bk.Def>, -x: Bk.Term, r: Rx(ds, q, x)) -> {Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, x, False{})) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      (_, h) = r
      h
    case Bk.Quan.Q2{}:
      (_, h) = r
      h

def step.live(-ds: List<&2, Bk.Def>, +q: Bk.Quan, -f: Bk.Term, -x: Bk.Term, vf: C.Vl(ds, f), vx: C.Vl(ds, x), -r: Maybe<Bk.Term>) ->
  {El.Eval.step.app(q, f, x, El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), True{}, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), r) == r : Maybe<Bk.Term>}:
  (sf, wf) = vf
  (sx, wx) = vx
  %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, f), None{}, sf) :
    {El.Eval.step.app(q, f, x, _, El.Eval.vals(ds, f, False{}), True{}, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), r) == r : Maybe<Bk.Term>}
  %Equal.sym(Bool, El.Eval.vals(ds, f, False{}), True{}, wf) :
    {El.Eval.step.app(q, f, x, None{}, _, True{}, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), r) == r : Maybe<Bk.Term>}
  %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, x), None{}, sx) :
    {El.Eval.step.app(q, f, x, None{}, True{}, True{}, _, El.Eval.vals(ds, x, False{}), r) == r : Maybe<Bk.Term>}
  %Equal.sym(Bool, El.Eval.vals(ds, x, False{}), True{}, wx) :
    {El.Eval.step.app(q, f, x, None{}, True{}, True{}, None{}, _, r) == r : Maybe<Bk.Term>}
  {==}

# a value applied to a value takes the step of the redex
def step.redex(q: Bk.Quan, -ds: List<&2, Bk.Def>, -f: Bk.Term, -x: Bk.Term, vf: C.Vl(ds, f), rx: Rx(ds, q, x)) ->
  {El.Eval.step(ds, Bk.Term.App{q, f, x}) == El.Eval.redex(ds, q, f, x) : Maybe<Bk.Term>}:
  match q:
    case Bk.Quan.Q0{}:
      (sf, wf) = vf
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, f), None{}, sf) :
        {El.Eval.step.app(q, f, x, _, El.Eval.vals(ds, f, False{}), False{}, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == El.Eval.redex(ds, q, f, x) : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(ds, f, False{}), True{}, wf) :
        {El.Eval.step.app(q, f, x, None{}, _, False{}, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == El.Eval.redex(ds, q, f, x) : Maybe<Bk.Term>}
      {==}
    case Bk.Quan.Q1{}:
      step.live(ds, q, f, x, vf, rx, El.Eval.redex(ds, q, f, x))
    case Bk.Quan.Q2{}:
      step.live(ds, q, f, x, vf, rx, El.Eval.redex(ds, q, f, x))

# Calls
# -----

# f is the def k with the arguments ys, and what ran before is a value
type Sp<-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -f: Bk.Term, -ys: List<&2, El.Arg>> is Data:
  Sp.mk{
    hi: {is_call(f) == True{} : Bool},
    hv: {El.Eval.vals(ds, f, True{}) == True{} : Bool},
    hs: {El.Eval.step(ds, f) == El.Eval.call(ds, f) : Maybe<Bk.Term>},
    hh: {El.Term.head(f) == Bk.Term.Ref{k} : Bk.Term},
    ha: {El.Term.args(f, Nil{}) == ys : List<&2, El.Arg>}}

def sp.ref(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>) -> Sp<ds, k, Bk.Term.Ref{k}, Nil{}>:
  Sp.mk{{==}, {==}, {==}, {==}, {==}}

def def.walk(m: Maybe<Bk.Def>, +b: Bk.Term, +ys: List<&2, El.Arg>, h: {bod(m) == Some{b} : Maybe<Bk.Term>}) ->
  {El.Eval.callWalk.def(m, ys) == El.Eval.walk(b, Nil{}, ys) : Maybe<Maybe<Bk.Term>>}:
  match m:
    case None{}:
      K.ns(Bk.Term, b, {El.Eval.callWalk.def(m, ys) == El.Eval.walk(b, Nil{}, ys) : Maybe<Maybe<Bk.Term>>}, h)
    case Some{Bk.Def{_, _, +v, _}}:
      %K.inj(Bk.Term, v, b, h) : {El.Eval.walk(v, Nil{}, ys) == El.Eval.walk(_, Nil{}, ys) : Maybe<Maybe<Bk.Term>>}
      {==}

def sp.walk(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +b: Bk.Term, -f: Bk.Term, +ys: List<&2, El.Arg>, s: Sp<ds, k, f, ys>, hb: Body(ds, k, b)) ->
  {El.Eval.callWalk(ds, f) == El.Eval.walk(b, Nil{}, ys) : Maybe<Maybe<Bk.Term>>}:
  match s:
    case Sp.mk{_, _, _, hh, ha}:
      %Equal.sym(Bk.Term, El.Term.head(f), Bk.Term.Ref{k}, hh) : {El.Eval.callWalk.head(ds, _, El.Term.args(f, Nil{})) == El.Eval.walk(b, Nil{}, ys) : Maybe<Maybe<Bk.Term>>}
      %Equal.sym(List<&2, El.Arg>, El.Term.args(f, Nil{}), ys, ha) : {El.Eval.callWalk.head(ds, Bk.Term.Ref{k}, _) == El.Eval.walk(b, Nil{}, ys) : Maybe<Maybe<Bk.Term>>}
      def.walk(El.Book.get(ds, k), b, ys, hb)

# the case tree waits: f is a value
def sp.val(+ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, +f: Bk.Term, -ys: List<&2, El.Arg>, s: Sp<ds, k, f, ys>, +hw: {El.Eval.callWalk(ds, f) == Some{None{}} : Maybe<Maybe<Bk.Term>>}) -> C.Vl(ds, f):
  match s:
    case Sp.mk{hi, +hv, hs, _, _}:
      (Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, f), El.Eval.call(ds, f), None{}, hs,
          (%Equal.sym(Bool, El.Eval.vals(ds, f, True{}), True{}, hv) : {El.Eval.call.if(_, El.Eval.callWalk(ds, f)) == None{} : Maybe<Bk.Term>};
           %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, f), Some{None{}}, hw) : {El.Eval.call.if(True{}, _) == None{} : Maybe<Bk.Term>};
           {==})),
        (%Equal.sym(Bool, El.Eval.vals(ds, f, False{}), Bool.and(El.Eval.vals(ds, f, True{}), El.Eval.waits(El.Eval.callWalk(ds, f))), vals.split(f, ds, hi)) : {_ == True{} : Bool};
         %Equal.sym(Bool, El.Eval.vals(ds, f, True{}), True{}, hv) : {Bool.and(_, El.Eval.waits(El.Eval.callWalk(ds, f))) == True{} : Bool};
         %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, f), Some{None{}}, hw) : {El.Eval.waits(_) == True{} : Bool};
         {==}))

# it gets to the leaf u
def sp.step(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -f: Bk.Term, -ys: List<&2, El.Arg>, -u: Bk.Term, s: Sp<ds, k, f, ys>, hw: {El.Eval.callWalk(ds, f) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.step(ds, f) == Some{u} : Maybe<Bk.Term>}:
  match s:
    case Sp.mk{_, hv, hs, _, _}:
      Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, f), El.Eval.call(ds, f), Some{u}, hs,
        (%Equal.sym(Bool, El.Eval.vals(ds, f, True{}), True{}, hv) : {El.Eval.call.if(_, El.Eval.callWalk(ds, f)) == Some{u} : Maybe<Bk.Term>};
         %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, f), Some{Some{u}}, hw) : {El.Eval.call.if(True{}, _) == Some{u} : Maybe<Bk.Term>};
         {==}))

# one argument more
def sp.next(+ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, +f: Bk.Term, -ys: List<&2, El.Arg>, s: Sp<ds, k, f, ys>, vf: C.Vl(ds, f), +q: Bk.Quan, +x: Bk.Term, +rx: Rx(ds, q, x)) ->
  Sp<ds, k, Bk.Term.App{q, f, x}, app(ys, [El.Arg{q, x}])>:
  match s:
    case Sp.mk{+hi, hv, _, hh, ha}:
      Sp.mk{{==},
        (%Equal.sym(Bool, El.Eval.vals(ds, f, True{}), True{}, hv) : {Bool.and(_, Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, x, False{}))) == True{} : Bool}; rx.vals(q, ds, x, rx)),
        Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, Bk.Term.App{q, f, x}), El.Eval.redex(ds, q, f, x), El.Eval.call(ds, Bk.Term.App{q, f, x}), step.redex(q, ds, f, x, vf, rx), redex.call(f, ds, q, x, hi)),
        hh,
        (%ha : {El.Term.args(f, [El.Arg{q, x}]) == app(_, [El.Arg{q, x}]) : List<&2, El.Arg>}; args.app(f, Nil{}, [El.Arg{q, x}]))}
