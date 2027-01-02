# Naive: Eval's contexts, and runs of Eval in them
# ================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ./eval.bend as E
import ../../../Shared/proofs/split.bend as By
import ../../../Theory/proofs/run_live_steps.bend as Ru
import ../../../Shared/proofs/kit.bend as Ki
import ../../Prims/proofs/terms.bend as Te
import ./terms.bend as Te2
import ../../Facts/proofs/terms.bend as Te3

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
  Ki.Yes(True{})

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
      Ki.P2(Ki.Yes(El.Quan.live(q)), E.Vl(ds, f))
    case C.let{q, _}:
      Ki.Yes(El.Quan.live(q))
    case C.tupb{q, _}:
      Ki.Yes(El.Quan.live(q))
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
      Ki.P2(COk(c, ds), CsOk(rest, ds))

def st.let(q: Bk.Quan, -v: Bk.Term, -f: Bk.Term, -v2: Bk.Term, -sv: Maybe<Bk.Term>, -vv: Bool, -ft: Bool,
  hl: Ki.Yes(El.Quan.live(q)), ev: {sv == Some{v2} : Maybe<Bk.Term>}) ->
  {El.Eval.step.let(q, v, f, El.Quan.live(q), sv, vv, ft) == Some{Bk.Term.Let{q, v2, f}} : Maybe<Bk.Term>}:
  match q:
    case Bk.Quan.Q0{}:
      Ki.ff({El.Eval.step.let(q, v, f, False{}, sv, vv, ft) == Some{Bk.Term.Let{q, v2, f}} : Maybe<Bk.Term>}, hl)
    case Bk.Quan.Q1{}:
      %Equal.sym(Maybe<Bk.Term>, sv, Some{v2}, ev) : {El.Eval.step.let(q, v, f, True{}, _, vv, ft) == Some{Bk.Term.Let{q, v2, f}} : Maybe<Bk.Term>}
      {==}
    case Bk.Quan.Q2{}:
      %Equal.sym(Maybe<Bk.Term>, sv, Some{v2}, ev) : {El.Eval.step.let(q, v, f, True{}, _, vv, ft) == Some{Bk.Term.Let{q, v2, f}} : Maybe<Bk.Term>}
      {==}

def args.step(xs: List<&2, El.Arg>, -ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, e: {El.Eval.step(ds, t) == Some{u} : Maybe<Bk.Term>}) ->
  {El.Eval.step(ds, El.Term.spine(xs, t)) == Some{El.Term.spine(xs, u)} : Maybe<Bk.Term>}:
  match xs:
    case Nil{}:
      e
    case Con{El.Arg{+q, x}, rest}:
      args.step(rest, ds, Bk.Term.App{q, t, x}, Bk.Term.App{q, u, x}, (%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, e) : {El.Eval.step.app(q, t, x, _, El.Eval.vals(ds, t, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, t, x)) == Some{Bk.Term.App{q, u, x}} : Maybe<Bk.Term>}; {==}))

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
      -t4: Bk.Term = Bk.Term.App{q, f, u}
      -t3 = El.Eval.step(ds, t)
      -t2 = El.Eval.redex(ds, q, f, t)
      -t1 = El.Eval.vals(ds, t, False{})
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, f), None{}, E.vl.none(ds, f, hf)) : {El.Eval.step.app(q, f, t, _, El.Eval.vals(ds, f, False{}), El.Quan.live(q), t3, t1, t2) == Some{t4} : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(ds, f, False{}), True{}, hf) : {El.Eval.step.app(q, f, t, None{}, _, El.Quan.live(q), t3, t1, t2) == Some{t4} : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Quan.live(q), True{}, hl) : {El.Eval.step.app(q, f, t, None{}, True{}, _, t3, t1, t2) == Some{t4} : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, t3, Some{u}, e) : {El.Eval.step.app(q, f, t, None{}, True{}, True{}, _, t1, t2) == Some{t4} : Maybe<Bk.Term>}
      {==}
    case C.let{q, f}:
      st.let(q, t, f, u, El.Eval.step(ds, t), El.Eval.vals(ds, t, False{}), El.Quan.fits(q, t), h, e)
    case C.tupb{q, b}:
      match q:
        case Bk.Quan.Q0{}:
          Ki.ff({El.Eval.step.tup(q, t, b, False{}, El.Eval.step(ds, t), El.Eval.vals(ds, t, False{}), El.Eval.step(ds, b)) == Some{Bk.Term.Tup{q, u, b}} : Maybe<Bk.Term>}, h)
        case Bk.Quan.Q1{}:
          %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, e) : {El.Eval.step.tup(q, t, b, True{}, _, El.Eval.vals(ds, t, False{}), El.Eval.step(ds, b)) == Some{Bk.Term.Tup{q, u, b}} : Maybe<Bk.Term>}
          {==}
        case Bk.Quan.Q2{}:
          %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, e) : {El.Eval.step.tup(q, t, b, True{}, _, El.Eval.vals(ds, t, False{}), El.Eval.step(ds, b)) == Some{Bk.Term.Tup{q, u, b}} : Maybe<Bk.Term>}
          {==}
    case C.tupa{q, +a}:
      match q:
        case Bk.Quan.Q0{}:
          %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, e) : {El.Eval.step.tup_b(q, a, _) == Some{Bk.Term.Tup{q, a, u}} : Maybe<Bk.Term>}
          {==}
        case Bk.Quan.Q1{}:
          -t5 = El.Eval.vals(ds, a, False{})
          %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, e) : {El.Eval.step.tup(q, a, t, True{}, El.Eval.step(ds, a), t5, _) == Some{Bk.Term.Tup{q, a, u}} : Maybe<Bk.Term>}
          %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, E.vl.none(ds, a, h)) :
            {El.Eval.step.tup(q, a, t, True{}, _, t5, Some{u}) == Some{Bk.Term.Tup{q, a, u}} : Maybe<Bk.Term>}
          %Equal.sym(Bool, t5, True{}, h) :
            {El.Eval.step.tup(q, a, t, True{}, None{}, _, Some{u}) == Some{Bk.Term.Tup{q, a, u}} : Maybe<Bk.Term>}
          {==}
        case Bk.Quan.Q2{}:
          -t6 = El.Eval.vals(ds, a, False{})
          %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, e) : {El.Eval.step.tup(q, a, t, True{}, El.Eval.step(ds, a), t6, _) == Some{Bk.Term.Tup{q, a, u}} : Maybe<Bk.Term>}
          %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, E.vl.none(ds, a, h)) :
            {El.Eval.step.tup(q, a, t, True{}, _, t6, Some{u}) == Some{Bk.Term.Tup{q, a, u}} : Maybe<Bk.Term>}
          %Equal.sym(Bool, t6, True{}, h) :
            {El.Eval.step.tup(q, a, t, True{}, None{}, _, Some{u}) == Some{Bk.Term.Tup{q, a, u}} : Maybe<Bk.Term>}
          {==}
    case C.rwt{P, f}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, e) : {El.Eval.step.rwt(t, P, f, _, El.Eval.vals(ds, t, False{})) == Some{Bk.Term.Rwt{u, P, f}} : Maybe<Bk.Term>}
      {==}
    case C.minb{b}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, e) :
        {El.Eval.step.min(t, b, _, El.Eval.vals(ds, t, False{}), El.Eval.step(ds, b), El.Eval.vals(ds, b, False{}), El.Eval.meet(t, b)) == Some{Bk.Term.Min{u, b}} : Maybe<Bk.Term>}
      {==}
    case C.mina{+a}:
      -t7 = El.Eval.vals(ds, t, False{})
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, E.vl.none(ds, a, h)) :
        {El.Eval.step.min(a, t, _, El.Eval.vals(ds, a, False{}), El.Eval.step(ds, t), t7, El.Eval.meet(a, t)) == Some{Bk.Term.Min{a, u}} : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(ds, a, False{}), True{}, h) :
        {El.Eval.step.min(a, t, None{}, _, El.Eval.step(ds, t), t7, El.Eval.meet(a, t)) == Some{Bk.Term.Min{a, u}} : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, e) :
        {El.Eval.step.min(a, t, None{}, True{}, _, t7, El.Eval.meet(a, t)) == Some{Bk.Term.Min{a, u}} : Maybe<Bk.Term>}
      {==}
    case C.args{xs}:
      args.step(xs, ds, t, u, e)

def no.tupb(q: Bk.Quan, -a: Bk.Term, -b: Bk.Term, -sa: Maybe<Bk.Term>, -va: Bool, -sb: Maybe<Bk.Term>, -vb: Bool,
  hl: Ki.Yes(El.Quan.live(q)), ea: {sa == None{} : Maybe<Bk.Term>}, +ha: Ki.No(va)) ->
  Ki.P2({El.Eval.step.tup(q, a, b, El.Quan.live(q), sa, va, sb) == None{} : Maybe<Bk.Term>}, Ki.No(Bool.and(Bool.or(Bool.not(El.Quan.live(q)), va), vb))):
  match q:
    case Bk.Quan.Q0{}:
      Ki.ff(Ki.P2({El.Eval.step.tup(q, a, b, False{}, sa, va, sb) == None{} : Maybe<Bk.Term>}, Ki.No(vb)), hl)
    case Bk.Quan.Q1{}:
      ((%Equal.sym(Maybe<Bk.Term>, sa, None{}, ea) : {El.Eval.step.tup(q, a, b, True{}, _, va, sb) == None{} : Maybe<Bk.Term>};
        (%Equal.sym(Bool, va, False{}, ha) : {El.Eval.step.tup(q, a, b, True{}, None{}, _, sb) == None{} : Maybe<Bk.Term>}; {==}
          : {El.Eval.step.tup(q, a, b, True{}, None{}, va, sb) == None{} : Maybe<Bk.Term>})
        : {El.Eval.step.tup(q, a, b, True{}, sa, va, sb) == None{} : Maybe<Bk.Term>}),
       (%Equal.sym(Bool, va, False{}, ha) : Ki.No(Bool.and(_, vb)); {==} : Ki.No(Bool.and(va, vb))))
    case Bk.Quan.Q2{}:
      ((%Equal.sym(Maybe<Bk.Term>, sa, None{}, ea) : {El.Eval.step.tup(q, a, b, True{}, _, va, sb) == None{} : Maybe<Bk.Term>};
        (%Equal.sym(Bool, va, False{}, ha) : {El.Eval.step.tup(q, a, b, True{}, None{}, _, sb) == None{} : Maybe<Bk.Term>}; {==}
          : {El.Eval.step.tup(q, a, b, True{}, None{}, va, sb) == None{} : Maybe<Bk.Term>})
        : {El.Eval.step.tup(q, a, b, True{}, sa, va, sb) == None{} : Maybe<Bk.Term>}),
       (%Equal.sym(Bool, va, False{}, ha) : Ki.No(Bool.and(_, vb)); {==} : Ki.No(Bool.and(va, vb))))

def no.let(q: Bk.Quan, -v: Bk.Term, -f: Bk.Term, -sv: Maybe<Bk.Term>, -vv: Bool, -ft: Bool,
  hl: Ki.Yes(El.Quan.live(q)), ev: {sv == None{} : Maybe<Bk.Term>}, hv: Ki.No(vv)) ->
  {El.Eval.step.let(q, v, f, El.Quan.live(q), sv, vv, ft) == None{} : Maybe<Bk.Term>}:
  match q:
    case Bk.Quan.Q0{}:
      Ki.ff({El.Eval.step.let(q, v, f, False{}, sv, vv, ft) == None{} : Maybe<Bk.Term>}, hl)
    case Bk.Quan.Q1{}:
      %Equal.sym(Maybe<Bk.Term>, sv, None{}, ev) : {El.Eval.step.let(q, v, f, True{}, _, vv, ft) == None{} : Maybe<Bk.Term>}
      %Equal.sym(Bool, vv, False{}, hv) : {El.Eval.step.let(q, v, f, True{}, None{}, _, ft) == None{} : Maybe<Bk.Term>}
      {==}
    case Bk.Quan.Q2{}:
      %Equal.sym(Maybe<Bk.Term>, sv, None{}, ev) : {El.Eval.step.let(q, v, f, True{}, _, vv, ft) == None{} : Maybe<Bk.Term>}
      %Equal.sym(Bool, vv, False{}, hv) : {El.Eval.step.let(q, v, f, True{}, None{}, _, ft) == None{} : Maybe<Bk.Term>}
      {==}

def arg.no(+q: Bk.Quan, +x: Bk.Term, +ds: List<&2, Bk.Def>, +t: Bk.Term, +e: {El.Eval.step(ds, t) == None{} : Maybe<Bk.Term>}, +v: Ki.No(El.Eval.vals(ds, t, False{}))) -> E.No(ds, Bk.Term.App{q, t, x}):
  -t3 = El.Eval.redex(ds, q, t, x)
  -t2 = El.Eval.vals(ds, x, False{})
  -t1 = El.Eval.vals(ds, t, False{})
  ((%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), None{}, e) :
      {El.Eval.step.app(q, t, x, _, t1, El.Quan.live(q), El.Eval.step(ds, x), t2, t3) == None{} : Maybe<Bk.Term>};
    (%Equal.sym(Bool, t1, False{}, v) :
      {El.Eval.step.app(q, t, x, None{}, _, El.Quan.live(q), El.Eval.step(ds, x), t2, t3) == None{} : Maybe<Bk.Term>}; {==}
      : {El.Eval.step.app(q, t, x, None{}, t1, El.Quan.live(q), El.Eval.step(ds, x), t2, t3) == None{} : Maybe<Bk.Term>})
      : {El.Eval.step(ds, Bk.Term.App{q, t, x}) == None{} : Maybe<Bk.Term>}),
   By.bool(El.Eval.vals(ds, Bk.Term.App{q, t, x}, False{}), b => @h: (@e: Ki.Yes(b) -> Ki.Yes(False{})) -> Ki.No(b), h => Ki.ff(Ki.No(True{}), h({==})), h => {==})(g => (%v : {_ == True{} : Bool}; E.vals.fun(ds, q, t, x, g))))

def args.no(xs: List<&2, El.Arg>, +ds: List<&2, Bk.Def>, +t: Bk.Term, n: E.No(ds, t)) -> E.No(ds, El.Term.spine(xs, t)):
  match xs:
    case Nil{}:
      n
    case Con{El.Arg{+q, +x}, +rest}:
      (+e, v) = n
      args.no(rest, ds, Bk.Term.App{q, t, x}, arg.no(q, x, ds, t, e, v))

def plug.no.go(c: C, +ds: List<&2, Bk.Def>, +t: Bk.Term, +h: COk(c, ds), +e: {El.Eval.step(ds, t) == None{} : Maybe<Bk.Term>}, +v: Ki.No(El.Eval.vals(ds, t, False{}))) -> E.No(ds, plug(c, t)):
  match c:
    case C.arg{q, x}:
      arg.no(q, x, ds, t, e, v)
    case C.fun{+q, +f}:
      (+hl, +hf) = h
      -t6 = El.Eval.step(ds, t)
      -t5 = El.Quan.live(q)
      -t4 = El.Eval.redex(ds, q, f, t)
      -t3 = Te2.waits.callWalk(ds, q, f, t)
      +t2 = El.Eval.vals(ds, f, True{})
      -t1 = El.Eval.vals(ds, t, False{})
      ((%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, f), None{}, E.vl.none(ds, f, hf)) : {El.Eval.step.app(q, f, t, _, El.Eval.vals(ds, f, False{}), t5, t6, t1, t4) == None{} : Maybe<Bk.Term>}; %Equal.sym(Bool, El.Eval.vals(ds, f, False{}), True{}, hf) : {El.Eval.step.app(q, f, t, None{}, _, t5, t6, t1, t4) == None{} : Maybe<Bk.Term>}; %Equal.sym(Bool, t5, True{}, hl) : {El.Eval.step.app(q, f, t, None{}, True{}, _, t6, t1, t4) == None{} : Maybe<Bk.Term>}; %Equal.sym(Maybe<Bk.Term>, t6, None{}, e) : {El.Eval.step.app(q, f, t, None{}, True{}, True{}, _, t1, t4) == None{} : Maybe<Bk.Term>}; %Equal.sym(Bool, t1, False{}, v) : {El.Eval.step.app(q, f, t, None{}, True{}, True{}, None{}, _, t4) == None{} : Maybe<Bk.Term>}; {==}),
       (%Equal.sym(Bool, t1, False{}, v) : Ki.No(Bool.and(Bool.and(t2, Bool.or(Bool.not(t5), _)), t3));
        (%Equal.sym(Bool, t5, True{}, hl) : Ki.No(Bool.and(Bool.and(t2, Bool.or(Bool.not(_), False{})), t3));
         (%Equal.sym(Bool, Bool.and(t2, False{}), False{}, Ki.and.f(t2)) : Ki.No(Bool.and(_, t3)); {==}
          : Ki.No(Bool.and(Bool.and(t2, False{}), t3)))
         : Ki.No(Bool.and(Bool.and(t2, Bool.or(Bool.not(t5), False{})), t3)))
         : Ki.No(El.Eval.vals(ds, Bk.Term.App{q, f, t}, False{}))))
    case C.let{q, f}:
      (no.let(q, t, f, El.Eval.step(ds, t), El.Eval.vals(ds, t, False{}), El.Quan.fits(q, t), h, e, v), {==})
    case C.tupb{q, b}:
      no.tupb(q, t, b, El.Eval.step(ds, t), El.Eval.vals(ds, t, False{}), El.Eval.step(ds, b), El.Eval.vals(ds, b, False{}), h, e, v)
    case C.tupa{+q, +a}:
      -t8 = El.Eval.vals(ds, a, False{})
      -t7 = El.Eval.step(ds, t)
      ({\{Bk.Quan.Q0: ha2 => (%Equal.sym(Maybe<Bk.Term>, t7, None{}, e) : {El.Eval.step.tup_b(Bk.Quan.Q0{}, a, _) == None{} : Maybe<Bk.Term>}; {==}); \{Bk.Quan.Q1: +ha2 => (%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, E.vl.none(ds, a, ha2)) : {El.Eval.step.tup(Bk.Quan.Q1{}, a, t, True{}, _, t8, t7) == None{} : Maybe<Bk.Term>}; %Equal.sym(Bool, t8, True{}, ha2) : {El.Eval.step.tup(Bk.Quan.Q1{}, a, t, True{}, None{}, _, t7) == None{} : Maybe<Bk.Term>}; %Equal.sym(Maybe<Bk.Term>, t7, None{}, e) : {El.Eval.step.tup_b(Bk.Quan.Q1{}, a, _) == None{} : Maybe<Bk.Term>}; {==}); \{Bk.Quan.Q2: +ha2 => (%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, E.vl.none(ds, a, ha2)) : {El.Eval.step.tup(Bk.Quan.Q2{}, a, t, True{}, _, t8, t7) == None{} : Maybe<Bk.Term>}; %Equal.sym(Bool, t8, True{}, ha2) : {El.Eval.step.tup(Bk.Quan.Q2{}, a, t, True{}, None{}, _, t7) == None{} : Maybe<Bk.Term>}; %Equal.sym(Maybe<Bk.Term>, t7, None{}, e) : {El.Eval.step.tup_b(Bk.Quan.Q2{}, a, _) == None{} : Maybe<Bk.Term>}; {==}); \{}}}} : @q2: Bk.Quan -> @+ha2: Lv(q2, ds, a) -> {Te3.tup.live(q2, a, t, ds) == None{} : Maybe<Bk.Term>}}(q, h),
       (%Equal.sym(Bool, El.Eval.vals(ds, t, False{}), False{}, v) : Ki.No(Bool.and(Te.or.vals(q, ds, a), _));
        Ki.and.f(Te.or.vals(q, ds, a)) : Ki.No(El.Eval.vals(ds, Bk.Term.Tup{q, a, t}, False{}))))
    case C.rwt{P, f}:
      -t9 = El.Eval.vals(ds, t, False{})
      ((%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), None{}, e) : {El.Eval.step.rwt(t, P, f, _, t9) == None{} : Maybe<Bk.Term>};
        (%Equal.sym(Bool, t9, False{}, v) : {El.Eval.step.rwt(t, P, f, None{}, _) == None{} : Maybe<Bk.Term>}; {==}
          : {El.Eval.step.rwt(t, P, f, None{}, t9) == None{} : Maybe<Bk.Term>})
        : {El.Eval.step(ds, Bk.Term.Rwt{t, P, f}) == None{} : Maybe<Bk.Term>}), {==})
    case C.minb{b}:
      -t11 = El.Eval.vals(ds, b, False{})
      -t10 = El.Eval.vals(ds, t, False{})
      ((%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), None{}, e) :
          {El.Eval.step.min(t, b, _, t10, El.Eval.step(ds, b), t11, El.Eval.meet(t, b)) == None{} : Maybe<Bk.Term>};
        (%Equal.sym(Bool, t10, False{}, v) :
          {El.Eval.step.min(t, b, None{}, _, El.Eval.step(ds, b), t11, El.Eval.meet(t, b)) == None{} : Maybe<Bk.Term>}; {==}
          : {El.Eval.step.min(t, b, None{}, t10, El.Eval.step(ds, b), t11, El.Eval.meet(t, b)) == None{} : Maybe<Bk.Term>})
        : {El.Eval.step(ds, Bk.Term.Min{t, b}) == None{} : Maybe<Bk.Term>}), {==})
    case C.mina{+a}:
      -t15 = El.Eval.vals(ds, a, False{})
      -t14 = El.Eval.step(ds, t)
      -t13 = El.Eval.meet(a, t)
      -t12 = El.Eval.vals(ds, t, False{})
      ((%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, E.vl.none(ds, a, h)) :
          {El.Eval.step.min(a, t, _, t15, t14, t12, t13) == None{} : Maybe<Bk.Term>};
        (%Equal.sym(Bool, t15, True{}, h) :
          {El.Eval.step.min(a, t, None{}, _, t14, t12, t13) == None{} : Maybe<Bk.Term>};
         (%Equal.sym(Maybe<Bk.Term>, t14, None{}, e) :
           {El.Eval.step.min(a, t, None{}, True{}, _, t12, t13) == None{} : Maybe<Bk.Term>};
          (%Equal.sym(Bool, t12, False{}, v) :
            {El.Eval.step.min(a, t, None{}, True{}, None{}, _, t13) == None{} : Maybe<Bk.Term>}; {==}
            : {El.Eval.step.min(a, t, None{}, True{}, None{}, t12, t13) == None{} : Maybe<Bk.Term>})
           : {El.Eval.step.min(a, t, None{}, True{}, t14, t12, t13) == None{} : Maybe<Bk.Term>})
          : {El.Eval.step.min(a, t, None{}, t15, t14, t12, t13) == None{} : Maybe<Bk.Term>})
        : {El.Eval.step(ds, Bk.Term.Min{a, t}) == None{} : Maybe<Bk.Term>}), {==})
    case C.args{xs}:
      args.no(xs, ds, t, (e, v))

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
      plugs.no(rest, ds, plug(c, t), hr, {\{Tuple: e => v => plug.no.go(c, ds, t, hc, e, v); \{}} : @+n2: E.No(ds, t) -> E.No(ds, plug(c, t))}(n))

# Runs
# ----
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
      Equal.sym(Maybe<Bk.Term>, El.Eval.run(b, ds, r), r, run.none(b, ds))
    case 1n+m Some{+t}:
      run.add(m, b, ds, El.Eval.step(ds, t))

def pm(cs: List<&2, C>, r: Maybe<Bk.Term>) -> Maybe<Bk.Term>:
  match r:
    case Some{t}:
      Some{plugs(cs, t)}
    case None{}:
      r

def lift(j: Nat, +ds: List<&2, Bk.Def>, +cs: List<&2, C>, r: Maybe<Bk.Term>, -u: Bk.Term, +h: CsOk(cs, ds), +e: {El.Eval.run(j, ds, r) == Some{u} : Maybe<Bk.Term>}) ->
  {El.Eval.run(j, ds, pm(cs, r)) == Some{plugs(cs, u)} : Maybe<Bk.Term>}:
  match j r:
    case 0n r0:
      %Equal.sym(Maybe<Bk.Term>, r0, Some{u}, e) : {pm(cs, _) == Some{plugs(cs, u)} : Maybe<Bk.Term>}
      {==}
    case 1n+m None{}:
      Ru.no_step({r == Some{plugs(cs, u)} : Maybe<Bk.Term>}, u, e)
    case 1n++m Some{+t}:
      -t1 = El.Eval.step(ds, plugs(cs, t))
      %Equal.sym(Maybe<Bk.Term>, t1, pm(cs, El.Eval.step(ds, t)), {\{Some: v => er2 => e2 => plugs.step(cs, ds, t, v, h, er2); \{None: er2 => e2 => Ru.no_step({t1 == None{} : Maybe<Bk.Term>}, u, (%run.none(m, ds) : {_ == Some{u} : Maybe<Bk.Term>}; e2 : {None{} == Some{u} : Maybe<Bk.Term>})); \{}}} : @r2: Maybe<Bk.Term> -> @er2: {El.Eval.step(ds, t) == r2 : Maybe<Bk.Term>} -> @e2: {El.Eval.run(m, ds, r2) == Some{u} : Maybe<Bk.Term>} -> {t1 == pm(cs, r2) : Maybe<Bk.Term>}}(El.Eval.step(ds, t), {==}, e)) :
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

def pg.trans(+ds: List<&2, Bk.Def>, +t: Bk.Term, -w: Nat, -u: Bk.Term, -x: Nat, -v: Bk.Term, +y: Nat, p: Pg<ds, t, w, u, x>, q: Pg<ds, u, x, v, y>) -> Pg<ds, t, w, v, y>:
  match p:
    case Pg.steps{+j, +e}:
      match q:
        case Pg.steps{+k, g2}:
          -t1 = El.Eval.run(1n+j, ds, Some{t})
          Pg.steps{Nat.add(j, 1n+k), Equal.trans(Maybe<Bk.Term>, El.Eval.run(1n+Nat.add(j, 1n+k), ds, Some{t}), El.Eval.run(1n+k, ds, t1), Some{v},
            run.add(1n+j, 1n+k, ds, Some{t}),
            (%Equal.sym(Maybe<Bk.Term>, t1, Some{u}, e) : {El.Eval.run(1n+k, ds, _) == Some{v} : Maybe<Bk.Term>}; g2 :
              {El.Eval.run(1n+k, ds, t1) == Some{v} : Maybe<Bk.Term>}))}
        case Pg.same{g2, _, _}:
          Pg.steps{j, (%g2 : {El.Eval.run(1n+j, ds, Some{t}) == Some{_} : Maybe<Bk.Term>}; e : {El.Eval.run(1n+j, ds, Some{t}) == Some{v} : Maybe<Bk.Term>})}
    case Pg.same{e, +d, g}:
      {\{Pg.steps: w641 => w642 => Pg.steps{w641, w642}; \{Pg.same: e2 => +d2 => g22 => Pg.same{e2, Nat.add(d, 1n+d2), (%Equal.sym(Nat, Nat.add(Nat.add(d, 1n+d2), y), Nat.add(d, 1n+Nat.add(d2, y)), Ki.add.assoc(d, 1n+d2, y)) : {w == 1n+_ : Nat}; %g22 : {w == 1n+Nat.add(d, _) : Nat}; g)}; \{}}} : @q2: Pg<ds, t, x, v, y> -> Pg<ds, t, w, v, y>}((%Equal.sym(Bk.Term, t, u, e) : Pg<ds, _, x, v, y>; q : Pg<ds, t, x, v, y>))
