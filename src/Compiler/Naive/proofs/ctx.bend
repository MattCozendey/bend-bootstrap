# Naive: Eval's contexts, and runs of Eval in them
# ================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ./kit.bend as K
import ./eval.bend as E

# Contexts
# --------

type C is Data:
  C.arg{q: Bk.Quan, x: Bk.Term}
  C.fun{q: Bk.Quan, f: Bk.Term}
  C.let{q: Bk.Quan, f: Bk.Term}
  C.tupb{q: Bk.Quan, b: Bk.Term}
  C.tupa{q: Bk.Quan, a: Bk.Term}
  C.rwt{P: Bk.Term, f: Bk.Term}
  C.minb{b: Bk.Term}
  C.mina{a: Bk.Term}
  # the arguments xs after the hole
  C.args{xs: List<&2, El.Arg>}

def plug(c: C, t: Bk.Term) -> Bk.Term:
  match c:
    case C.arg{q, x}:
      Bk.Term.App{q, t, x}
    case C.fun{q, f}:
      Bk.Term.App{q, f, t}
    case C.let{q, f}:
      Bk.Term.Let{q, t, f}
    case C.tupb{q, b}:
      Bk.Term.Tup{q, t, b}
    case C.tupa{q, a}:
      Bk.Term.Tup{q, a, t}
    case C.rwt{P, f}:
      Bk.Term.Rwt{t, P, f}
    case C.minb{b}:
      Bk.Term.Min{t, b}
    case C.mina{a}:
      Bk.Term.Min{a, t}
    case C.args{xs}:
      El.Term.spine(xs, t)

# the contexts cs around t, the innermost first
def plugs(cs: List<&2, C>, t: Bk.Term) -> Bk.Term:
  match cs:
    case Nil{}:
      t
    case Con{c, rest}:
      plugs(rest, plug(c, t))

def Tt() -> Data:
  {True{} == True{} : Bool}

# t is a value, when q is live
def Lv(q: Bk.Quan, -ds: List<&2, Bk.Def>, -t: Bk.Term) -> Data:
  match q:
    case Bk.Quan.Q0{}:
      Tt()
    case _:
      E.Vl(ds, t)

# the parts that run before the hole are values
def COk(c: C, -ds: List<&2, Bk.Def>) -> Data:
  match c:
    case C.arg{_, _}:
      Tt()
    case C.fun{q, f}:
      K.P2({El.Quan.live(q) == True{} : Bool}, E.Vl(ds, f))
    case C.let{q, _}:
      {El.Quan.live(q) == True{} : Bool}
    case C.tupb{q, _}:
      {El.Quan.live(q) == True{} : Bool}
    case C.tupa{q, a}:
      Lv(q, ds, a)
    case C.rwt{_, _}:
      Tt()
    case C.minb{_}:
      Tt()
    case C.mina{a}:
      E.Vl(ds, a)
    case C.args{_}:
      Tt()

def CsOk(cs: List<&2, C>, -ds: List<&2, Bk.Def>) -> Data:
  match cs:
    case Nil{}:
      Tt()
    case Con{c, rest}:
      K.P2(COk(c, ds), CsOk(rest, ds))

# Steps
# -----

def st.app(q: Bk.Quan, -f: Bk.Term, -x: Bk.Term, -x2: Bk.Term, -sf: Maybe<Bk.Term>, -vf: Bool, -sx: Maybe<Bk.Term>, -vx: Bool, -r: Maybe<Bk.Term>,
  hl: {El.Quan.live(q) == True{} : Bool}, ef: {sf == None{} : Maybe<Bk.Term>}, hf: {vf == True{} : Bool}, ex: {sx == Some{x2} : Maybe<Bk.Term>}) ->
  {El.Eval.step.app(q, f, x, sf, vf, El.Quan.live(q), sx, vx, r) == Some{Bk.Term.App{q, f, x2}} : Maybe<Bk.Term>}:
  %Equal.sym(Maybe<Bk.Term>, sf, None{}, ef) : {El.Eval.step.app(q, f, x, _, vf, El.Quan.live(q), sx, vx, r) == Some{Bk.Term.App{q, f, x2}} : Maybe<Bk.Term>}
  %Equal.sym(Bool, vf, True{}, hf) : {El.Eval.step.app(q, f, x, None{}, _, El.Quan.live(q), sx, vx, r) == Some{Bk.Term.App{q, f, x2}} : Maybe<Bk.Term>}
  %Equal.sym(Bool, El.Quan.live(q), True{}, hl) : {El.Eval.step.app(q, f, x, None{}, True{}, _, sx, vx, r) == Some{Bk.Term.App{q, f, x2}} : Maybe<Bk.Term>}
  %Equal.sym(Maybe<Bk.Term>, sx, Some{x2}, ex) : {El.Eval.step.app(q, f, x, None{}, True{}, True{}, _, vx, r) == Some{Bk.Term.App{q, f, x2}} : Maybe<Bk.Term>}
  {==}

def st.tupa(q: Bk.Quan, +ds: List<&2, Bk.Def>, +a: Bk.Term, -b: Bk.Term, -b2: Bk.Term, -sb: Maybe<Bk.Term>,
  +ha: Lv(q, ds, a), eb: {sb == Some{b2} : Maybe<Bk.Term>}) ->
  {El.Eval.step.tup(q, a, b, El.Quan.live(q), El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}), sb) == Some{Bk.Term.Tup{q, a, b2}} : Maybe<Bk.Term>}:
  match q:
    case Bk.Quan.Q0{}:
      %Equal.sym(Maybe<Bk.Term>, sb, Some{b2}, eb) : {El.Eval.step.tup_b(Bk.Quan.Q0{}, a, _) == Some{Bk.Term.Tup{Bk.Quan.Q0{}, a, b2}} : Maybe<Bk.Term>}
      {==}
    case Bk.Quan.Q1{}:
      %Equal.sym(Maybe<Bk.Term>, sb, Some{b2}, eb) : {El.Eval.step.tup(Bk.Quan.Q1{}, a, b, True{}, El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}), _) == Some{Bk.Term.Tup{Bk.Quan.Q1{}, a, b2}} : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, E.vl.none(ds, a, ha)) :
        {El.Eval.step.tup(Bk.Quan.Q1{}, a, b, True{}, _, El.Eval.vals(ds, a, False{}), Some{b2}) == Some{Bk.Term.Tup{Bk.Quan.Q1{}, a, b2}} : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(ds, a, False{}), True{}, ha) :
        {El.Eval.step.tup(Bk.Quan.Q1{}, a, b, True{}, None{}, _, Some{b2}) == Some{Bk.Term.Tup{Bk.Quan.Q1{}, a, b2}} : Maybe<Bk.Term>}
      {==}
    case Bk.Quan.Q2{}:
      %Equal.sym(Maybe<Bk.Term>, sb, Some{b2}, eb) : {El.Eval.step.tup(Bk.Quan.Q2{}, a, b, True{}, El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}), _) == Some{Bk.Term.Tup{Bk.Quan.Q2{}, a, b2}} : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, E.vl.none(ds, a, ha)) :
        {El.Eval.step.tup(Bk.Quan.Q2{}, a, b, True{}, _, El.Eval.vals(ds, a, False{}), Some{b2}) == Some{Bk.Term.Tup{Bk.Quan.Q2{}, a, b2}} : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(ds, a, False{}), True{}, ha) :
        {El.Eval.step.tup(Bk.Quan.Q2{}, a, b, True{}, None{}, _, Some{b2}) == Some{Bk.Term.Tup{Bk.Quan.Q2{}, a, b2}} : Maybe<Bk.Term>}
      {==}

def st.tupb(q: Bk.Quan, -a: Bk.Term, -b: Bk.Term, -a2: Bk.Term, -sa: Maybe<Bk.Term>, -va: Bool, -sb: Maybe<Bk.Term>,
  hl: {El.Quan.live(q) == True{} : Bool}, ea: {sa == Some{a2} : Maybe<Bk.Term>}) ->
  {El.Eval.step.tup(q, a, b, El.Quan.live(q), sa, va, sb) == Some{Bk.Term.Tup{q, a2, b}} : Maybe<Bk.Term>}:
  match q:
    case Bk.Quan.Q0{}:
      K.ff({El.Eval.step.tup(Bk.Quan.Q0{}, a, b, False{}, sa, va, sb) == Some{Bk.Term.Tup{Bk.Quan.Q0{}, a2, b}} : Maybe<Bk.Term>}, hl)
    case Bk.Quan.Q1{}:
      %Equal.sym(Maybe<Bk.Term>, sa, Some{a2}, ea) : {El.Eval.step.tup(Bk.Quan.Q1{}, a, b, True{}, _, va, sb) == Some{Bk.Term.Tup{Bk.Quan.Q1{}, a2, b}} : Maybe<Bk.Term>}
      {==}
    case Bk.Quan.Q2{}:
      %Equal.sym(Maybe<Bk.Term>, sa, Some{a2}, ea) : {El.Eval.step.tup(Bk.Quan.Q2{}, a, b, True{}, _, va, sb) == Some{Bk.Term.Tup{Bk.Quan.Q2{}, a2, b}} : Maybe<Bk.Term>}
      {==}

def st.let(q: Bk.Quan, -v: Bk.Term, -f: Bk.Term, -v2: Bk.Term, -sv: Maybe<Bk.Term>, -vv: Bool, -ft: Bool,
  hl: {El.Quan.live(q) == True{} : Bool}, ev: {sv == Some{v2} : Maybe<Bk.Term>}) ->
  {El.Eval.step.let(q, v, f, El.Quan.live(q), sv, vv, ft) == Some{Bk.Term.Let{q, v2, f}} : Maybe<Bk.Term>}:
  match q:
    case Bk.Quan.Q0{}:
      K.ff({El.Eval.step.let(Bk.Quan.Q0{}, v, f, False{}, sv, vv, ft) == Some{Bk.Term.Let{Bk.Quan.Q0{}, v2, f}} : Maybe<Bk.Term>}, hl)
    case Bk.Quan.Q1{}:
      %Equal.sym(Maybe<Bk.Term>, sv, Some{v2}, ev) : {El.Eval.step.let(Bk.Quan.Q1{}, v, f, True{}, _, vv, ft) == Some{Bk.Term.Let{Bk.Quan.Q1{}, v2, f}} : Maybe<Bk.Term>}
      {==}
    case Bk.Quan.Q2{}:
      %Equal.sym(Maybe<Bk.Term>, sv, Some{v2}, ev) : {El.Eval.step.let(Bk.Quan.Q2{}, v, f, True{}, _, vv, ft) == Some{Bk.Term.Let{Bk.Quan.Q2{}, v2, f}} : Maybe<Bk.Term>}
      {==}

def arg.step(q: Bk.Quan, -x: Bk.Term, -t: Bk.Term, -u: Bk.Term, -ds: List<&2, Bk.Def>, e: {El.Eval.step(ds, t) == Some{u} : Maybe<Bk.Term>}) ->
  {El.Eval.step(ds, Bk.Term.App{q, t, x}) == Some{Bk.Term.App{q, u, x}} : Maybe<Bk.Term>}:
  %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, e) :
    {El.Eval.step.app(q, t, x, _, El.Eval.vals(ds, t, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, t, x)) == Some{Bk.Term.App{q, u, x}} : Maybe<Bk.Term>}
  {==}

def args.step(xs: List<&2, El.Arg>, -ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, e: {El.Eval.step(ds, t) == Some{u} : Maybe<Bk.Term>}) ->
  {El.Eval.step(ds, El.Term.spine(xs, t)) == Some{El.Term.spine(xs, u)} : Maybe<Bk.Term>}:
  match xs:
    case Nil{}:
      e
    case Con{El.Arg{+q, x}, rest}:
      args.step(rest, ds, Bk.Term.App{q, t, x}, Bk.Term.App{q, u, x}, arg.step(q, x, t, u, ds, e))

# a step of the part in the hole
def plug.step(c: C, +ds: List<&2, Bk.Def>, +t: Bk.Term, -u: Bk.Term, +h: COk(c, ds), +e: {El.Eval.step(ds, t) == Some{u} : Maybe<Bk.Term>}) ->
  {El.Eval.step(ds, plug(c, t)) == Some{plug(c, u)} : Maybe<Bk.Term>}:
  match c:
    case C.arg{q, x}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, e) :
        {El.Eval.step.app(q, t, x, _, El.Eval.vals(ds, t, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, t, x)) == Some{Bk.Term.App{q, u, x}} : Maybe<Bk.Term>}
      {==}
    case C.fun{q, +f}:
      (hl, +hf) = h
      st.app(q, f, t, u, El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Eval.step(ds, t), El.Eval.vals(ds, t, False{}), El.Eval.redex(ds, q, f, t),
        hl, E.vl.none(ds, f, hf), hf, e)
    case C.let{q, f}:
      st.let(q, t, f, u, El.Eval.step(ds, t), El.Eval.vals(ds, t, False{}), El.Quan.fits(q, t), h, e)
    case C.tupb{q, b}:
      st.tupb(q, t, b, u, El.Eval.step(ds, t), El.Eval.vals(ds, t, False{}), El.Eval.step(ds, b), h, e)
    case C.tupa{q, +a}:
      st.tupa(q, ds, a, t, u, El.Eval.step(ds, t), h, e)
    case C.rwt{P, f}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, e) : {El.Eval.step.rwt(t, P, f, _, El.Eval.vals(ds, t, False{})) == Some{Bk.Term.Rwt{u, P, f}} : Maybe<Bk.Term>}
      {==}
    case C.minb{b}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, e) :
        {El.Eval.step.min(t, b, _, El.Eval.vals(ds, t, False{}), El.Eval.step(ds, b), El.Eval.vals(ds, b, False{}), El.Eval.meet(t, b)) == Some{Bk.Term.Min{u, b}} : Maybe<Bk.Term>}
      {==}
    case C.mina{+a}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, E.vl.none(ds, a, h)) :
        {El.Eval.step.min(a, t, _, El.Eval.vals(ds, a, False{}), El.Eval.step(ds, t), El.Eval.vals(ds, t, False{}), El.Eval.meet(a, t)) == Some{Bk.Term.Min{a, u}} : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(ds, a, False{}), True{}, h) :
        {El.Eval.step.min(a, t, None{}, _, El.Eval.step(ds, t), El.Eval.vals(ds, t, False{}), El.Eval.meet(a, t)) == Some{Bk.Term.Min{a, u}} : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, e) :
        {El.Eval.step.min(a, t, None{}, True{}, _, El.Eval.vals(ds, t, False{}), El.Eval.meet(a, t)) == Some{Bk.Term.Min{a, u}} : Maybe<Bk.Term>}
      {==}
    case C.args{xs}:
      args.step(xs, ds, t, u, e)

# Stuck parts
# -----------

def no.app(q: Bk.Quan, -f: Bk.Term, -x: Bk.Term, -sf: Maybe<Bk.Term>, -vf: Bool, -sx: Maybe<Bk.Term>, -vx: Bool, -r: Maybe<Bk.Term>,
  hl: {El.Quan.live(q) == True{} : Bool}, ef: {sf == None{} : Maybe<Bk.Term>}, hf: {vf == True{} : Bool}, ex: {sx == None{} : Maybe<Bk.Term>}, hx: {vx == False{} : Bool}) ->
  {El.Eval.step.app(q, f, x, sf, vf, El.Quan.live(q), sx, vx, r) == None{} : Maybe<Bk.Term>}:
  %Equal.sym(Maybe<Bk.Term>, sf, None{}, ef) : {El.Eval.step.app(q, f, x, _, vf, El.Quan.live(q), sx, vx, r) == None{} : Maybe<Bk.Term>}
  %Equal.sym(Bool, vf, True{}, hf) : {El.Eval.step.app(q, f, x, None{}, _, El.Quan.live(q), sx, vx, r) == None{} : Maybe<Bk.Term>}
  %Equal.sym(Bool, El.Quan.live(q), True{}, hl) : {El.Eval.step.app(q, f, x, None{}, True{}, _, sx, vx, r) == None{} : Maybe<Bk.Term>}
  %Equal.sym(Maybe<Bk.Term>, sx, None{}, ex) : {El.Eval.step.app(q, f, x, None{}, True{}, True{}, _, vx, r) == None{} : Maybe<Bk.Term>}
  %Equal.sym(Bool, vx, False{}, hx) : {El.Eval.step.app(q, f, x, None{}, True{}, True{}, None{}, _, r) == None{} : Maybe<Bk.Term>}
  {==}

def no.tupa(q: Bk.Quan, +ds: List<&2, Bk.Def>, +a: Bk.Term, -b: Bk.Term, +ha: Lv(q, ds, a), eb: {El.Eval.step(ds, b) == None{} : Maybe<Bk.Term>}) ->
  {El.Eval.step.tup(q, a, b, El.Quan.live(q), El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}), El.Eval.step(ds, b)) == None{} : Maybe<Bk.Term>}:
  match q:
    case Bk.Quan.Q0{}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, b), None{}, eb) : {El.Eval.step.tup_b(Bk.Quan.Q0{}, a, _) == None{} : Maybe<Bk.Term>}
      {==}
    case Bk.Quan.Q1{}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, E.vl.none(ds, a, ha)) :
        {El.Eval.step.tup(Bk.Quan.Q1{}, a, b, True{}, _, El.Eval.vals(ds, a, False{}), El.Eval.step(ds, b)) == None{} : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(ds, a, False{}), True{}, ha) :
        {El.Eval.step.tup(Bk.Quan.Q1{}, a, b, True{}, None{}, _, El.Eval.step(ds, b)) == None{} : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, b), None{}, eb) : {El.Eval.step.tup_b(Bk.Quan.Q1{}, a, _) == None{} : Maybe<Bk.Term>}
      {==}
    case Bk.Quan.Q2{}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, E.vl.none(ds, a, ha)) :
        {El.Eval.step.tup(Bk.Quan.Q2{}, a, b, True{}, _, El.Eval.vals(ds, a, False{}), El.Eval.step(ds, b)) == None{} : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(ds, a, False{}), True{}, ha) :
        {El.Eval.step.tup(Bk.Quan.Q2{}, a, b, True{}, None{}, _, El.Eval.step(ds, b)) == None{} : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, b), None{}, eb) : {El.Eval.step.tup_b(Bk.Quan.Q2{}, a, _) == None{} : Maybe<Bk.Term>}
      {==}

def no.tupb(q: Bk.Quan, -a: Bk.Term, -b: Bk.Term, -sa: Maybe<Bk.Term>, -va: Bool, -sb: Maybe<Bk.Term>, -vb: Bool,
  hl: {El.Quan.live(q) == True{} : Bool}, ea: {sa == None{} : Maybe<Bk.Term>}, +ha: {va == False{} : Bool}) ->
  K.P2({El.Eval.step.tup(q, a, b, El.Quan.live(q), sa, va, sb) == None{} : Maybe<Bk.Term>}, {Bool.and(Bool.or(Bool.not(El.Quan.live(q)), va), vb) == False{} : Bool}):
  match q:
    case Bk.Quan.Q0{}:
      K.ff(K.P2({El.Eval.step.tup(Bk.Quan.Q0{}, a, b, False{}, sa, va, sb) == None{} : Maybe<Bk.Term>}, {vb == False{} : Bool}), hl)
    case Bk.Quan.Q1{}:
      ((%Equal.sym(Maybe<Bk.Term>, sa, None{}, ea) : {El.Eval.step.tup(Bk.Quan.Q1{}, a, b, True{}, _, va, sb) == None{} : Maybe<Bk.Term>};
        (%Equal.sym(Bool, va, False{}, ha) : {El.Eval.step.tup(Bk.Quan.Q1{}, a, b, True{}, None{}, _, sb) == None{} : Maybe<Bk.Term>}; {==}
          : {El.Eval.step.tup(Bk.Quan.Q1{}, a, b, True{}, None{}, va, sb) == None{} : Maybe<Bk.Term>})
        : {El.Eval.step.tup(Bk.Quan.Q1{}, a, b, True{}, sa, va, sb) == None{} : Maybe<Bk.Term>}),
       (%Equal.sym(Bool, va, False{}, ha) : {Bool.and(_, vb) == False{} : Bool}; {==} : {Bool.and(va, vb) == False{} : Bool}))
    case Bk.Quan.Q2{}:
      ((%Equal.sym(Maybe<Bk.Term>, sa, None{}, ea) : {El.Eval.step.tup(Bk.Quan.Q2{}, a, b, True{}, _, va, sb) == None{} : Maybe<Bk.Term>};
        (%Equal.sym(Bool, va, False{}, ha) : {El.Eval.step.tup(Bk.Quan.Q2{}, a, b, True{}, None{}, _, sb) == None{} : Maybe<Bk.Term>}; {==}
          : {El.Eval.step.tup(Bk.Quan.Q2{}, a, b, True{}, None{}, va, sb) == None{} : Maybe<Bk.Term>})
        : {El.Eval.step.tup(Bk.Quan.Q2{}, a, b, True{}, sa, va, sb) == None{} : Maybe<Bk.Term>}),
       (%Equal.sym(Bool, va, False{}, ha) : {Bool.and(_, vb) == False{} : Bool}; {==} : {Bool.and(va, vb) == False{} : Bool}))

def no.let(q: Bk.Quan, -v: Bk.Term, -f: Bk.Term, -sv: Maybe<Bk.Term>, -vv: Bool, -ft: Bool,
  hl: {El.Quan.live(q) == True{} : Bool}, ev: {sv == None{} : Maybe<Bk.Term>}, hv: {vv == False{} : Bool}) ->
  {El.Eval.step.let(q, v, f, El.Quan.live(q), sv, vv, ft) == None{} : Maybe<Bk.Term>}:
  match q:
    case Bk.Quan.Q0{}:
      K.ff({El.Eval.step.let(Bk.Quan.Q0{}, v, f, False{}, sv, vv, ft) == None{} : Maybe<Bk.Term>}, hl)
    case Bk.Quan.Q1{}:
      %Equal.sym(Maybe<Bk.Term>, sv, None{}, ev) : {El.Eval.step.let(Bk.Quan.Q1{}, v, f, True{}, _, vv, ft) == None{} : Maybe<Bk.Term>}
      %Equal.sym(Bool, vv, False{}, hv) : {El.Eval.step.let(Bk.Quan.Q1{}, v, f, True{}, None{}, _, ft) == None{} : Maybe<Bk.Term>}
      {==}
    case Bk.Quan.Q2{}:
      %Equal.sym(Maybe<Bk.Term>, sv, None{}, ev) : {El.Eval.step.let(Bk.Quan.Q2{}, v, f, True{}, _, vv, ft) == None{} : Maybe<Bk.Term>}
      %Equal.sym(Bool, vv, False{}, hv) : {El.Eval.step.let(Bk.Quan.Q2{}, v, f, True{}, None{}, _, ft) == None{} : Maybe<Bk.Term>}
      {==}

def f.of(b: Bool, h: @e: {b == True{} : Bool} -> {False{} == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, h({==}))
    case False{}:
      {==}

def arg.no(+q: Bk.Quan, +x: Bk.Term, +ds: List<&2, Bk.Def>, +t: Bk.Term, +e: {El.Eval.step(ds, t) == None{} : Maybe<Bk.Term>}, +v: {El.Eval.vals(ds, t, False{}) == False{} : Bool}) -> E.No(ds, Bk.Term.App{q, t, x}):
  ((%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), None{}, e) :
      {El.Eval.step.app(q, t, x, _, El.Eval.vals(ds, t, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, t, x)) == None{} : Maybe<Bk.Term>};
    (%Equal.sym(Bool, El.Eval.vals(ds, t, False{}), False{}, v) :
      {El.Eval.step.app(q, t, x, None{}, _, El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, t, x)) == None{} : Maybe<Bk.Term>}; {==}
      : {El.Eval.step.app(q, t, x, None{}, El.Eval.vals(ds, t, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, t, x)) == None{} : Maybe<Bk.Term>})
      : {El.Eval.step(ds, Bk.Term.App{q, t, x}) == None{} : Maybe<Bk.Term>}),
   f.of(El.Eval.vals(ds, Bk.Term.App{q, t, x}, False{}), g => Equal.trans(Bool, False{}, El.Eval.vals(ds, t, False{}), True{}, Equal.sym(Bool, El.Eval.vals(ds, t, False{}), False{}, v), E.vals.fun(ds, q, t, x, g))))

def args.no(xs: List<&2, El.Arg>, +ds: List<&2, Bk.Def>, +t: Bk.Term, n: E.No(ds, t)) -> E.No(ds, El.Term.spine(xs, t)):
  match xs:
    case Nil{}:
      n
    case Con{El.Arg{+q, +x}, +rest}:
      (+e, +v) = n
      args.no(rest, ds, Bk.Term.App{q, t, x}, arg.no(q, x, ds, t, e, v))

def plug.no.go(c: C, +ds: List<&2, Bk.Def>, +t: Bk.Term, +h: COk(c, ds), +e: {El.Eval.step(ds, t) == None{} : Maybe<Bk.Term>}, +v: {El.Eval.vals(ds, t, False{}) == False{} : Bool}) -> E.No(ds, plug(c, t)):
  match c:
    case C.arg{q, x}:
      arg.no(q, x, ds, t, e, v)
    case C.fun{+q, +f}:
      (+hl, +hf) = h
      (no.app(q, f, t, El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Eval.step(ds, t), El.Eval.vals(ds, t, False{}), El.Eval.redex(ds, q, f, t),
        hl, E.vl.none(ds, f, hf), hf, e, v),
       (%Equal.sym(Bool, El.Eval.vals(ds, t, False{}), False{}, v) : {Bool.and(Bool.and(El.Eval.vals(ds, f, True{}), Bool.or(Bool.not(El.Quan.live(q)), _)), El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, f, t}))) == False{} : Bool};
        (%Equal.sym(Bool, El.Quan.live(q), True{}, hl) : {Bool.and(Bool.and(El.Eval.vals(ds, f, True{}), Bool.or(Bool.not(_), False{})), El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, f, t}))) == False{} : Bool};
         (%Equal.sym(Bool, Bool.and(El.Eval.vals(ds, f, True{}), False{}), False{}, E.and.f(El.Eval.vals(ds, f, True{}))) : {Bool.and(_, El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, f, t}))) == False{} : Bool}; {==}
          : {Bool.and(Bool.and(El.Eval.vals(ds, f, True{}), False{}), El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, f, t}))) == False{} : Bool})
         : {Bool.and(Bool.and(El.Eval.vals(ds, f, True{}), Bool.or(Bool.not(El.Quan.live(q)), False{})), El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, f, t}))) == False{} : Bool})
         : {El.Eval.vals(ds, Bk.Term.App{q, f, t}, False{}) == False{} : Bool}))
    case C.let{q, f}:
      (no.let(q, t, f, El.Eval.step(ds, t), El.Eval.vals(ds, t, False{}), El.Quan.fits(q, t), h, e, v), {==})
    case C.tupb{q, b}:
      no.tupb(q, t, b, El.Eval.step(ds, t), El.Eval.vals(ds, t, False{}), El.Eval.step(ds, b), El.Eval.vals(ds, b, False{}), h, e, v)
    case C.tupa{+q, +a}:
      (no.tupa(q, ds, a, t, h, e),
       (%Equal.sym(Bool, El.Eval.vals(ds, t, False{}), False{}, v) : {Bool.and(Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, a, False{})), _) == False{} : Bool};
        E.and.f(Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, a, False{}))) : {El.Eval.vals(ds, Bk.Term.Tup{q, a, t}, False{}) == False{} : Bool}))
    case C.rwt{P, f}:
      ((%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), None{}, e) : {El.Eval.step.rwt(t, P, f, _, El.Eval.vals(ds, t, False{})) == None{} : Maybe<Bk.Term>};
        (%Equal.sym(Bool, El.Eval.vals(ds, t, False{}), False{}, v) : {El.Eval.step.rwt(t, P, f, None{}, _) == None{} : Maybe<Bk.Term>}; {==}
          : {El.Eval.step.rwt(t, P, f, None{}, El.Eval.vals(ds, t, False{})) == None{} : Maybe<Bk.Term>})
        : {El.Eval.step(ds, Bk.Term.Rwt{t, P, f}) == None{} : Maybe<Bk.Term>}), {==})
    case C.minb{b}:
      ((%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), None{}, e) :
          {El.Eval.step.min(t, b, _, El.Eval.vals(ds, t, False{}), El.Eval.step(ds, b), El.Eval.vals(ds, b, False{}), El.Eval.meet(t, b)) == None{} : Maybe<Bk.Term>};
        (%Equal.sym(Bool, El.Eval.vals(ds, t, False{}), False{}, v) :
          {El.Eval.step.min(t, b, None{}, _, El.Eval.step(ds, b), El.Eval.vals(ds, b, False{}), El.Eval.meet(t, b)) == None{} : Maybe<Bk.Term>}; {==}
          : {El.Eval.step.min(t, b, None{}, El.Eval.vals(ds, t, False{}), El.Eval.step(ds, b), El.Eval.vals(ds, b, False{}), El.Eval.meet(t, b)) == None{} : Maybe<Bk.Term>})
        : {El.Eval.step(ds, Bk.Term.Min{t, b}) == None{} : Maybe<Bk.Term>}), {==})
    case C.mina{+a}:
      ((%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, E.vl.none(ds, a, h)) :
          {El.Eval.step.min(a, t, _, El.Eval.vals(ds, a, False{}), El.Eval.step(ds, t), El.Eval.vals(ds, t, False{}), El.Eval.meet(a, t)) == None{} : Maybe<Bk.Term>};
        (%Equal.sym(Bool, El.Eval.vals(ds, a, False{}), True{}, h) :
          {El.Eval.step.min(a, t, None{}, _, El.Eval.step(ds, t), El.Eval.vals(ds, t, False{}), El.Eval.meet(a, t)) == None{} : Maybe<Bk.Term>};
         (%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), None{}, e) :
           {El.Eval.step.min(a, t, None{}, True{}, _, El.Eval.vals(ds, t, False{}), El.Eval.meet(a, t)) == None{} : Maybe<Bk.Term>};
          (%Equal.sym(Bool, El.Eval.vals(ds, t, False{}), False{}, v) :
            {El.Eval.step.min(a, t, None{}, True{}, None{}, _, El.Eval.meet(a, t)) == None{} : Maybe<Bk.Term>}; {==}
            : {El.Eval.step.min(a, t, None{}, True{}, None{}, El.Eval.vals(ds, t, False{}), El.Eval.meet(a, t)) == None{} : Maybe<Bk.Term>})
           : {El.Eval.step.min(a, t, None{}, True{}, El.Eval.step(ds, t), El.Eval.vals(ds, t, False{}), El.Eval.meet(a, t)) == None{} : Maybe<Bk.Term>})
          : {El.Eval.step.min(a, t, None{}, El.Eval.vals(ds, a, False{}), El.Eval.step(ds, t), El.Eval.vals(ds, t, False{}), El.Eval.meet(a, t)) == None{} : Maybe<Bk.Term>})
        : {El.Eval.step(ds, Bk.Term.Min{a, t}) == None{} : Maybe<Bk.Term>}), {==})
    case C.args{xs}:
      args.no(xs, ds, t, (e, v))

# the part in the hole is stuck
def plug.no(c: C, +ds: List<&2, Bk.Def>, +t: Bk.Term, +h: COk(c, ds), +n: E.No(ds, t)) -> E.No(ds, plug(c, t)):
  (+e, +v) = n
  plug.no.go(c, ds, t, h, e, v)

def plugs.step(cs: List<&2, C>, +ds: List<&2, Bk.Def>, +t: Bk.Term, -u: Bk.Term, h: CsOk(cs, ds), +e: {El.Eval.step(ds, t) == Some{u} : Maybe<Bk.Term>}) ->
  {El.Eval.step(ds, plugs(cs, t)) == Some{plugs(cs, u)} : Maybe<Bk.Term>}:
  match cs:
    case Nil{}:
      e
    case Con{+c, +rest}:
      (+hc, hr) = h
      plugs.step(rest, ds, plug(c, t), plug(c, u), hr, plug.step(c, ds, t, u, hc, e))

def plugs.no(cs: List<&2, C>, +ds: List<&2, Bk.Def>, +t: Bk.Term, h: CsOk(cs, ds), n: E.No(ds, t)) -> E.No(ds, plugs(cs, t)):
  match cs:
    case Nil{}:
      n
    case Con{+c, +rest}:
      (+hc, hr) = h
      plugs.no(rest, ds, plug(c, t), hr, plug.no(c, ds, t, hc, n))

# Runs
# ----

def tm.is(m: Maybe<Bk.Term>) -> Type:
  match m:
    case Some{_}:
      Unit
    case None{}:
      Empty

def tm.no(-G: Type, -v: Bk.Term, e: {None{} == Some{v} : Maybe<Bk.Term>}) -> G:
  Empty.absurd(G, (%Equal.sym(Maybe<Bk.Term>, None{}, Some{v}, e) : tm.is(_); Unit{} : Empty))

def run.none(j: Nat, -ds: List<&2, Bk.Def>) -> {El.Eval.run(j, ds, None{}) == None{} : Maybe<Bk.Term>}:
  match j:
    case 0n:
      {==}
    case 1n+_:
      {==}

def run.add(a: Nat, +b: Nat, +ds: List<&2, Bk.Def>, r: Maybe<Bk.Term>) ->
  {El.Eval.run(Nat.add(a, b), ds, r) == El.Eval.run(b, ds, El.Eval.run(a, ds, r)) : Maybe<Bk.Term>}:
  match a r:
    case 0n r0:
      {==}
    case 1n+m None{}:
      Equal.sym(Maybe<Bk.Term>, El.Eval.run(b, ds, None{}), None{}, run.none(b, ds))
    case 1n+m Some{+t}:
      run.add(m, b, ds, El.Eval.step(ds, t))

def pm(cs: List<&2, C>, r: Maybe<Bk.Term>) -> Maybe<Bk.Term>:
  match r:
    case Some{t}:
      Some{plugs(cs, t)}
    case None{}:
      None{}

def pm.step(r: Maybe<Bk.Term>, +m: Nat, +cs: List<&2, C>, +ds: List<&2, Bk.Def>, +t: Bk.Term, -u: Bk.Term, h: CsOk(cs, ds),
  er: {El.Eval.step(ds, t) == r : Maybe<Bk.Term>}, e: {El.Eval.run(m, ds, r) == Some{u} : Maybe<Bk.Term>}) ->
  {El.Eval.step(ds, plugs(cs, t)) == pm(cs, r) : Maybe<Bk.Term>}:
  match r:
    case Some{+v}:
      plugs.step(cs, ds, t, v, h, er)
    case None{}:
      tm.no({El.Eval.step(ds, plugs(cs, t)) == None{} : Maybe<Bk.Term>}, u, (%run.none(m, ds) : {_ == Some{u} : Maybe<Bk.Term>}; e : {None{} == Some{u} : Maybe<Bk.Term>}))

def lift(j: Nat, +ds: List<&2, Bk.Def>, +cs: List<&2, C>, r: Maybe<Bk.Term>, -u: Bk.Term, +h: CsOk(cs, ds), +e: {El.Eval.run(j, ds, r) == Some{u} : Maybe<Bk.Term>}) ->
  {El.Eval.run(j, ds, pm(cs, r)) == Some{plugs(cs, u)} : Maybe<Bk.Term>}:
  match j r:
    case 0n r0:
      %Equal.sym(Maybe<Bk.Term>, r0, Some{u}, e) : {pm(cs, _) == Some{plugs(cs, u)} : Maybe<Bk.Term>}
      {==}
    case 1n+m None{}:
      tm.no({None{} == Some{plugs(cs, u)} : Maybe<Bk.Term>}, u, e)
    case 1n++m Some{+t}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, plugs(cs, t)), pm(cs, El.Eval.step(ds, t)), pm.step(El.Eval.step(ds, t), m, cs, ds, t, u, h, {==}, e)) :
        {El.Eval.run(m, ds, _) == Some{plugs(cs, u)} : Maybe<Bk.Term>}
      lift(m, ds, cs, El.Eval.step(ds, t), u, h, e)

# Progress
# --------
#
# From the term t of the measure w to the term u of the measure x: some steps,
# or the same term with a smaller measure.

type Pg<-ds: List<&2, Bk.Def>, -t: Bk.Term, -w: Nat, -u: Bk.Term, -x: Nat> is Data:
  Pg.steps{j: Nat, e: {El.Eval.run(1n+j, ds, Some{t}) == Some{u} : Maybe<Bk.Term>}}
  Pg.same{e: {t == u : Bk.Term}, d: Nat, g: {w == 1n+Nat.add(d, x) : Nat}}

def pg.lift(+ds: List<&2, Bk.Def>, +cs: List<&2, C>, +t: Bk.Term, -w: Nat, -u: Bk.Term, -x: Nat, h: CsOk(cs, ds), p: Pg<ds, t, w, u, x>) ->
  Pg<ds, plugs(cs, t), w, plugs(cs, u), x>:
  match p:
    case Pg.steps{+j, e}:
      Pg.steps{j, lift(1n+j, ds, cs, Some{t}, u, h, e)}
    case Pg.same{e, d, g}:
      Pg.same{Equal.cong(Bk.Term, Bk.Term, z => plugs(cs, z), t, u, e), d, g}

def add_assoc(a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), add_assoc(p, b, c))

def pg.eq(-ds: List<&2, Bk.Def>, -t: Bk.Term, -w: Nat, -u: Bk.Term, -x: Nat, -v: Bk.Term, e: {u == v : Bk.Term}, p: Pg<ds, t, w, u, x>) -> Pg<ds, t, w, v, x>:
  %e : Pg<ds, t, w, _, x>
  p

def pg.w(-ds: List<&2, Bk.Def>, -t: Bk.Term, -w: Nat, -u: Bk.Term, -x: Nat, -y: Nat, e: {x == y : Nat}, p: Pg<ds, t, w, u, x>) -> Pg<ds, t, w, u, y>:
  %e : Pg<ds, t, w, u, _>
  p

# the measure at the start may be any larger one
def pg.steps.w(-ds: List<&2, Bk.Def>, -t: Bk.Term, -w: Nat, -u: Bk.Term, -x: Nat, -z: Nat, j: Nat, e: {El.Eval.run(1n+j, ds, Some{t}) == Some{u} : Maybe<Bk.Term>}) -> Pg<ds, t, z, u, x>:
  Pg.steps{j, e}

def pg.trans.s(+ds: List<&2, Bk.Def>, +t: Bk.Term, -w: Nat, -u: Bk.Term, -x: Nat, -v: Bk.Term, -y: Nat, +j: Nat,
  +e: {El.Eval.run(1n+j, ds, Some{t}) == Some{u} : Maybe<Bk.Term>}, q: Pg<ds, u, x, v, y>) -> Pg<ds, t, w, v, y>:
  match q:
    case Pg.steps{+k, g}:
      Pg.steps{Nat.add(j, 1n+k), Equal.trans(Maybe<Bk.Term>, El.Eval.run(1n+Nat.add(j, 1n+k), ds, Some{t}), El.Eval.run(1n+k, ds, El.Eval.run(1n+j, ds, Some{t})), Some{v},
        run.add(1n+j, 1n+k, ds, Some{t}),
        (%Equal.sym(Maybe<Bk.Term>, El.Eval.run(1n+j, ds, Some{t}), Some{u}, e) : {El.Eval.run(1n+k, ds, _) == Some{v} : Maybe<Bk.Term>}; g :
          {El.Eval.run(1n+k, ds, El.Eval.run(1n+j, ds, Some{t})) == Some{v} : Maybe<Bk.Term>}))}
    case Pg.same{g, _, _}:
      Pg.steps{j, (%g : {El.Eval.run(1n+j, ds, Some{t}) == Some{_} : Maybe<Bk.Term>}; e : {El.Eval.run(1n+j, ds, Some{t}) == Some{v} : Maybe<Bk.Term>})}

def pg.arith(-w: Nat, -x: Nat, +y: Nat, +d: Nat, +d2: Nat, g: {w == 1n+Nat.add(d, x) : Nat}, g2: {x == 1n+Nat.add(d2, y) : Nat}) ->
  {w == 1n+Nat.add(Nat.add(d, 1n+d2), y) : Nat}:
  %Equal.sym(Nat, Nat.add(Nat.add(d, 1n+d2), y), Nat.add(d, 1n+Nat.add(d2, y)), add_assoc(d, 1n+d2, y)) : {w == 1n+_ : Nat}
  %g2 : {w == 1n+Nat.add(d, _) : Nat}
  g

def pg.trans.e(-ds: List<&2, Bk.Def>, -t: Bk.Term, -w: Nat, -x: Nat, -v: Bk.Term, +y: Nat, +d: Nat, g: {w == 1n+Nat.add(d, x) : Nat}, q: Pg<ds, t, x, v, y>) -> Pg<ds, t, w, v, y>:
  match q:
    case Pg.steps{k, e}:
      Pg.steps{k, e}
    case Pg.same{e, +d2, g2}:
      Pg.same{e, Nat.add(d, 1n+d2), pg.arith(w, x, y, d, d2, g, g2)}

def pg.trans(+ds: List<&2, Bk.Def>, +t: Bk.Term, -w: Nat, -u: Bk.Term, -x: Nat, -v: Bk.Term, +y: Nat, p: Pg<ds, t, w, u, x>, q: Pg<ds, u, x, v, y>) -> Pg<ds, t, w, v, y>:
  match p:
    case Pg.steps{+j, e}:
      pg.trans.s(ds, t, w, u, x, v, y, j, e, q)
    case Pg.same{e, +d, g}:
      pg.trans.e(ds, t, w, x, v, y, d, g, (%Equal.sym(Bk.Term, t, u, e) : Pg<ds, _, x, v, y>; q : Pg<ds, t, x, v, y>))
