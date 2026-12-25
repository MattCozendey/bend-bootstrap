import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../store.bend as S
import ../eval.bend as E
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su

# Calls
# =====
#
# A call as a head and its arguments (E.Spine). The kernel's term of it: Calls(ys, H).

type Call is Data:
  Call{q: Bk.Quan, x: Bk.Term}

# the calls of T on ys, the first one inside
def Calls(ys: List<&2, Call>, T: Bk.Term) -> Bk.Term:
  match ys:
    case Nil{}:
      T
    case Con{Call{q, x}, rest}:
      Calls(rest, Bk.Term.App{q, T, x})

# T needs no index, when tight says so
def Tights(tight: Bool, -T: Bk.Term) -> Data:
  match tight:
    case True{}:
      Sl.Tight(T)
    case False{}:
      Unit

# the numbers xs stand for the arguments ys
type Args.Of<-c: St.Ctx, -w: Mg.Rows, -tight: Bool, -xs: E.Args, -ys: List<&2, Call>> is Data:
  Args.nil{e: {xs == E.Args.nil{} : E.Args}, h: {ys == Nil{} : List<&2, Call>}}
  Args.arg{
    q: U32, x: U32, rest: E.Args, X: Bk.Term, more: List<&2, Call>, e: {xs == E.Args.arg{q, x, rest} : E.Args},
    px: St.Is(c, w, x, X), tx: Tights(tight, X), hq: {S.Mask.keep(q) == q : U32}, p: Args.Of<c, w, tight, rest, more>,
    h: {ys == Con{Call{Mg.Quan.of(q), X}, more} : List<&2, Call>}}

# and none of them needs an index (Tights(True{}, X) is Sl.Tight(X))
def Args.Is(-c: St.Ctx, -w: Mg.Rows, -xs: E.Args, -ys: List<&2, Call>) -> Data:
  Args.Of<c, w, True{}, xs, ys>

def args_later(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +a: St.Later<w, m, w2, m2>, -tight: Bool, -xs: E.Args, -ys: List<&2, Call>, p: Args.Of<c, w, tight, xs, ys>) -> Args.Of<c, w2, tight, xs, ys>:
  {==}

# r is a head and its arguments, which stand for T; the state is the same. call: whether the head is a call yet,
# which it is only when the walk had no step left
type Opened<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -tight: Bool, -r: E.Spine, -T: Bk.Term> is Data:
  Opened{
    h: U32, xs: E.Args, call: Bool, H: Bk.Term, ys: List<&2, Call>, e: {r == E.Spine{St.st(m), h, xs, call} : E.Spine},
    ec: {E.Ref.is_call(h) == call : Bool}, ph: St.Is(c, w, h, H), th: Tights(tight, H), pa: Args.Of<c, w, tight, xs, ys>,
    eq: {Calls(ys, H) == T : Bk.Term}}

def spine_of(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, -tight: Bool, +h: U32, +xs: E.Args, +H: Bk.Term, +ys: List<&2, Call>,
  ph: St.Is(c, w, h, H), th: Tights(tight, H), pa: Args.Of<c, w, tight, xs, ys>
) -> Opened<c, w, m, tight, E.Spine.of(St.st(m), h, xs), Calls(ys, H)>:
  {==}

# one argument of the call h
def spine_next(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +tight: Bool, +h: U32, +xs: E.Args, +H: Bk.Term, +ys: List<&2, Call>,
  hc: {E.Ref.is_call(h) == True{} : Bool}, ph: St.Is(c, w, h, H), th: Tights(tight, H), pa: Args.Of<c, w, tight, xs, ys>
) -> Opened<c, w, m, tight, E.Spine.next(S.Row.view(St.st(m), h), xs), Calls(ys, H)>:
  {==}

# the head of the call h on xs, and all its arguments
def spine_open(
  n: Nat, -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +tight: Bool, +h: U32, +xs: E.Args, +H: Bk.Term, +ys: List<&2, Call>,
  ph: St.Is(c, w, h, H), th: Tights(tight, H), pa: Args.Of<c, w, tight, xs, ys>
) -> Opened<c, w, m, tight, E.Spine.open(n, E.Spine.of(St.st(m), h, xs)), Calls(ys, H)>:
  {==}

# h on the arguments xs
def spine_close(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +h: U32, +xs: E.Args, +H: Bk.Term, +ys: List<&2, Call>,
  ph: St.Is(c, w, h, H), th: Sl.Tight(H), pa: Args.Is(c, w, xs, ys)
) -> St.Ran<c, w, m, E.Spine.close(xs, (St.st(m), h)), R => Sl.Tight(R), R => {R == Calls(ys, H) : Bk.Term}>:
  {==}
