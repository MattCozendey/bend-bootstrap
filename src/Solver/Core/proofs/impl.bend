import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/access.bend as A
import ../store.bend as S
import ../check.bend as Ch
import ../live.bend as L
import ../read.bend as R
import ../known.bend as Kn
import ../impl.bend as C
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./check.bend as Cl
import ./live.bend as Ll
import ./top_nums.bend as T

# The check of a def, and the defs one after the other
# ====================================================

# A new stamp
# -----------
#
# What a table has under a stamp up to g is old under g2.

def lt_trans(+a: U32, +b: U32, +c: U32, h: {St.Lt(a, b) == True{} : Bool}, g: {St.Lt(b, c) == True{} : Bool}) -> {St.Lt(a, c) == True{} : Bool}:
  K.lt.le.lt(U32.to_nat(a), U32.to_nat(b), U32.to_nat(c), h, K.lt.weak(U32.to_nat(b), U32.to_nat(c), g))

def head_old(-k: Bool, -w: Mg.Rows, -w2: Mg.Rows, +g: U32, +g2: U32, l: {St.Lt(g, g2) == True{} : Bool}, -x: S.Head, p: St.HeadOk<k, w, g, x>) -> St.HeadOk<k, w2, g2, x>:
  match p:
    case St.HeadOk.old{+h, r, e, lt}:
      St.HeadOk.old{h, r, e, lt_trans(h, g, g2, lt, l)}
    case St.HeadOk.now{r, e, _}:
      St.HeadOk.old{g, r, e, l}

def heads_old(-k: Bool, -w: Mg.Rows, -w2: Mg.Rows, +g: U32, +g2: U32, +l: {St.Lt(g, g2) == True{} : Bool}, -a: Ar.Tree<S.Head>, p: Ar.All<S.Head, h => St.HeadOk<k, w, g, h>, a>) -> Ar.All<S.Head, h => St.HeadOk<k, w2, g2, h>, a>:
  match p:
    case Ar.All.leaf{+x, px, e}:
      Ar.All.leaf{x, head_old(k, w, w2, g, g2, l, x, px), e}
    case Ar.All.node{+xs, +ys, l1, l2, e}:
      Ar.All.node{xs, ys, heads_old(k, w, w2, g, g2, l, xs, l1), heads_old(k, w, w2, g, g2, l, ys, l2), e}

def weak_old(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -w2: Mg.Rows, -m: St.M, -m2: St.M, +g: U32, +g2: U32, l: {St.Lt(g, g2) == True{} : Bool}, -x: S.Weak, p: St.WeakOk<N, ds, w, g, m, x>) -> St.WeakOk<N, ds, w2, g2, m2, x>:
  match p:
    case St.WeakOk.old{+h, t, r, e, lt}:
      St.WeakOk.old{h, t, r, e, lt_trans(h, g, g2, lt, l)}
    case St.WeakOk.now{t, r, e, _, _, _, _, _}:
      St.WeakOk.old{g, t, r, e, l}

def weaks_old(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -w2: Mg.Rows, -m: St.M, -m2: St.M, +g: U32, +g2: U32, +l: {St.Lt(g, g2) == True{} : Bool}, -a: Ar.Tree<S.Weak>, p: Ar.All<S.Weak, h => St.WeakOk<N, ds, w, g, m, h>, a>) -> Ar.All<S.Weak, h => St.WeakOk<N, ds, w2, g2, m2, h>, a>:
  match p:
    case Ar.All.leaf{+x, px, e}:
      Ar.All.leaf{x, weak_old(N, ds, w, w2, m, m2, g, g2, l, x, px), e}
    case Ar.All.node{+xs, +ys, l1, l2, e}:
      Ar.All.node{xs, ys, weaks_old(N, ds, w, w2, m, m2, g, g2, l, xs, l1), weaks_old(N, ds, w, w2, m, m2, g, g2, l, ys, l2), e}

def same_old(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -w2: Mg.Rows, -m: St.M, -m2: St.M, +g: U32, +g2: U32, l: {St.Lt(g, g2) == True{} : Bool}, -x: S.Same, p: St.SameOk<N, ds, w, g, m, x>) -> St.SameOk<N, ds, w2, g2, m2, x>:
  match p:
    case St.SameOk.old{+h, a, b, r, e, lt}:
      St.SameOk.old{h, a, b, r, e, lt_trans(h, g, g2, lt, l)}
    case St.SameOk.no{h, a, b, e}:
      St.SameOk.no{h, a, b, e}
    case St.SameOk.now{a, b, r, e, _, _, _, _, _}:
      St.SameOk.old{g, a, b, r, e, l}

def sames_old(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -w2: Mg.Rows, -m: St.M, -m2: St.M, +g: U32, +g2: U32, +l: {St.Lt(g, g2) == True{} : Bool}, -a: Ar.Tree<S.Same>, p: Ar.All<S.Same, h => St.SameOk<N, ds, w, g, m, h>, a>) -> Ar.All<S.Same, h => St.SameOk<N, ds, w2, g2, m2, h>, a>:
  match p:
    case Ar.All.leaf{+x, px, e}:
      Ar.All.leaf{x, same_old(N, ds, w, w2, m, m2, g, g2, l, x, px), e}
    case Ar.All.node{+xs, +ys, l1, l2, e}:
      Ar.All.node{xs, ys, sames_old(N, ds, w, w2, m, m2, g, g2, l, xs, l1), sames_old(N, ds, w, w2, m, m2, g, g2, l, ys, l2), e}

# The beginning of a check
# ------------------------

type Begun<-c: St.Ctx, -r: S.St> is Data:
  Begun{w: Mg.Rows, m: St.M, e: {r == St.st(m) : S.St}, ok: St.Ok<c, w, m>}
