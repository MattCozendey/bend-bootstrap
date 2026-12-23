import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/par.bend as P
import ../../../Theory/proofs/meta_fits.bend as MF
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/Prims/proofs/kit.bend as Pk
import ../impl.bend as T
import ../show.bend as Sh
import ../meaning.bend as Mn
import ../machine.bend as M
import ../values.bend as V
import ../conv.bend as C
import ./subst.bend as Sp
import ./conv.bend as Cv
import ./sound.bend as So
import ./bind.bend as Bi

# Fitting: a yes is a fitting of the theory
# =========================================
#
# fits_sound: when C.Val.fits says yes for two well scoped values, the term of the first fits
# the term of the second in the theory (Th.Fits of ../../../Theory/impl.bend). suits_sound:
# the same for C.Val.suits, which reads no def. The loop is the conversion's (./conv.bend):
# what is left to do is well scoped (Fit.Scoped), and when it holds (Fit.Holds), so does what
# it came from. Two kinds fit by the order of their quantities, which is
# ../../../Theory/proofs/meta_fits.bend. The cases of the values are made by a script from a
# table of the values.

# Statements
# ----------

# each value of what is left is well scoped
def Fit.Scoped(+ns: Sh.Names, todo: @FITS@) -> Type:
  match todo:
    case Nil{}:
      Unit
    case Con{C.Fit.le{+l, a, b}, rest}:
      Sigma<V.Val.Scoped(ns, l, a), _ => Sigma<V.Val.Scoped(ns, l, b), _ => Fit.Scoped(ns, rest)>>
    case Con{C.Fit.eq{todo}, rest}:
      Sigma<Cv.Todo.Scoped(@SC@, todo), _ => Fit.Scoped(ns, rest)>
    case Con{C.Fit.qge{+l, g, h}, rest}:
      Sigma<V.Val.Scoped(ns, l, g), _ => Sigma<V.Val.Scoped(ns, l, h), _ => Fit.Scoped(ns, rest)>>
    case Con{C.Fit.fail{}, rest}:
      Unit
    case Con{C.Fit.stop{}, rest}:
      Unit

# each item that is left holds in the theory: a fitting of the two terms, a conversion of
# each pair, or the order of the two quantities. A list with a failure or a stop stands for
# no fact
def Fit.Holds(+ds: @DS@, +ns: Sh.Names, todo: @FITS@) -> Type:
  match todo:
    case Nil{}:
      Unit
    case Con{C.Fit.le{+l, a, b}, rest}:
      Sigma<Th.Fits<ds, V.Val.back(ns, l, a), V.Val.back(ns, l, b)>, _ => Fit.Holds(ds, ns, rest)>
    case Con{C.Fit.eq{todo}, rest}:
      Sigma<Cv.Todo.Conv(ds, ns, todo), _ => Fit.Holds(ds, ns, rest)>
    case Con{C.Fit.qge{+l, g, h}, rest}:
      Sigma<MF.Above(ds, V.Val.back(ns, l, g), V.Val.back(ns, l, h)), _ => Fit.Holds(ds, ns, rest)>
    case Con{C.Fit.fail{}, rest}:
      Empty
    case Con{C.Fit.stop{}, rest}:
      Empty

# the term of a fits the term of b under l binders, and each item of rest holds
def Fit.Done(+ds: @DS@, +ns: Sh.Names, l: Nat, a: M.Val, b: M.Val, rest: @FITS@) -> Type:
  Sigma<Th.Fits<ds, V.Val.back(ns, l, a), V.Val.back(ns, l, b)>, _ => Fit.Holds(ds, ns, rest)>

# todo is enough for a to fit b, in front of rest
def Fit.Step(+ds: @DS@, +ns: Sh.Names, l: Nat, a: M.Val, b: M.Val, rest: @FITS@, +todo: @FITS@) -> Type:
  Sigma<Fit.Scoped(ns, todo), _ => Fit.Holds(ds, ns, todo) -> Fit.Done(ds, ns, l, a, b, rest)>

# what forcing gives, kept: a run of steps as Data, since two parts of a meet use it
def Kept(stop: Bool, ds: @DS@, +ns: Sh.Names, +l: Nat, v: M.Val, +w: M.Val) -> Data:
  match stop:
    case True{}:
      Unit
    case False{}:
      Sigma<&2, &2, MF.Run<ds, V.Val.back(ns, l, v), V.Val.back(ns, l, w)>, _ => V.Val.Scoped(ns, l, w)>

def kept(-ds: @DS@, -ns: Sh.Names, -l: Nat, -v: M.Val, -w: M.Val, stop: Bool, f: Cv.Forced.if(@SC@, stop, ds, ns, l, v, w)) -> Kept(stop, ds, ns, l, v, w):
  match stop:
    case True{}:
      Unit{}
    case False{}:
      match f:
        case (p, s):
          (MF.Run.of(ds, V.Val.back(ns, l, v), V.Val.back(ns, l, w), p), s)

# Answers
# -------

def Got.log(g: C.Got) -> @LOG@:
  match g:
    case C.Got{_, log}:
      log

# a yes of C.Got.and is a yes of its first answer, and of its second after the first's log
def and_l(g: C.Got, -next: @LOG@ -> C.Got, e: {Cv.Got.yes(C.Got.and(g, next)) == True{} : Bool}) -> {Cv.Got.yes(g) == True{} : Bool}:
  match g:
    case C.Got{C.Ans.yes{}, log}:
      {==}
    case C.Got{C.Ans.no{}, log}:
      e
    case C.Got{C.Ans.stop{}, log}:
      e

def and_r(g: C.Got, -next: @LOG@ -> C.Got, e: {Cv.Got.yes(C.Got.and(g, next)) == True{} : Bool}) -> {Cv.Got.yes(next(Got.log(g))) == True{} : Bool}:
  match g:
    case C.Got{C.Ans.yes{}, log}:
      e
    case C.Got{C.Ans.no{}, log}:
      K.ff({Cv.Got.yes(next(log)) == True{} : Bool}, e)
    case C.Got{C.Ans.stop{}, log}:
      K.ff({Cv.Got.yes(next(log)) == True{} : Bool}, e)

# a yes of C.Got.or is a yes of its first answer or of its second
def or_case(-G: Type, g: C.Got, -next: @LOG@ -> C.Got, e: {Cv.Got.yes(C.Got.or(g, next)) == True{} : Bool}, l: {Cv.Got.yes(g) == True{} : Bool} -> G, r: {Cv.Got.yes(next(Got.log(g))) == True{} : Bool} -> G) -> G:
  match g:
    case C.Got{C.Ans.yes{}, log}:
      l({==})
    case C.Got{C.Ans.no{}, log}:
      r(e)
    case C.Got{C.Ans.stop{}, log}:
      r(e)

# Where the fuel ended
# --------------------

# a value that C.Val.is_stop passes is where the fuel ended
def is_stop_val(x: M.Val, h: {C.Val.is_stop(x) == True{} : Bool}) -> {x == M.Val.Stop{} : M.Val}:
  match x:
@STOP_CASES@

# forcing where the fuel ended gives it back
def force_stop(m: Nat, -tb: M.Table<T.Tm>, -log: @LOG@) -> {M.Val.Stop{} == M.Ran.val(M.Val.force(m, tb, M.Val.Stop{}, log)) : M.Val}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      {==}

# a comparison that has a stop is no yes
def all_halt(p: Nat, -m: Nat, -tb: M.Table<T.Tm>, -log: @LOG@) -> {Cv.Got.yes(C.Conv.all(p, m, tb, Con{C.Todo.stop{}, Nil{}}, log)) == False{} : Bool}:
  match p:
    case 0n:
      {==}
    case 1n+q:
      {==}

# a comparison with where the fuel ended on the left is no yes
def conv_stop_l(n: Nat, m: Nat, -tb: M.Table<T.Tm>, -l: Nat, -y: M.Val, -log: @LOG@) -> {Cv.Got.yes(C.Conv.all(n, m, tb, Con{C.Todo.pair{l, M.Val.Stop{}, y}, Nil{}}, log)) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      %force_stop(m, tb, log) : {Cv.Got.yes(C.Conv.all(p, m, tb, C.Conv.next(l, _, M.Ran.val(M.Val.force(m, tb, y, M.Ran.log(M.Val.force(m, tb, M.Val.Stop{}, log)))), Nil{}), M.Ran.log(M.Val.force(m, tb, y, M.Ran.log(M.Val.force(m, tb, M.Val.Stop{}, log)))))) == False{} : Bool}
      all_halt(p, m, tb, M.Ran.log(M.Val.force(m, tb, y, M.Ran.log(M.Val.force(m, tb, M.Val.Stop{}, log)))))

# and on the right
def conv_stop_r(n: Nat, +m: Nat, +tb: M.Table<T.Tm>, -l: Nat, x: M.Val, +log: @LOG@) -> {Cv.Got.yes(C.Conv.all(n, m, tb, Con{C.Todo.pair{l, x, M.Val.Stop{}}, Nil{}}, log)) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      %force_stop(m, tb, M.Ran.log(M.Val.force(m, tb, x, log))) : {Cv.Got.yes(C.Conv.all(p, m, tb, C.Conv.next(l, M.Ran.val(M.Val.force(m, tb, x, log)), _, Nil{}), M.Ran.log(M.Val.force(m, tb, M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, x, log)))))) == False{} : Bool}
      %Equal.sym(Bool, Bool.or(C.Val.is_stop(M.Ran.val(M.Val.force(m, tb, x, log))), True{}), True{}, K.or.t(C.Val.is_stop(M.Ran.val(M.Val.force(m, tb, x, log))))) : {Cv.Got.yes(C.Conv.all(p, m, tb, C.Conv.next.if(_, l, M.Ran.val(M.Val.force(m, tb, x, log)), M.Val.Stop{}, Nil{}), M.Ran.log(M.Val.force(m, tb, M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, x, log)))))) == False{} : Bool}
      all_halt(p, m, tb, M.Ran.log(M.Val.force(m, tb, M.Val.Stop{}, M.Ran.log(M.Val.force(m, tb, x, log)))))

# the head of where the fuel ended, as it stands, is it
def peel_stop(n: Nat) -> {M.Val.Stop{} == C.Val.peel(n, M.Val.Stop{}, Nil{}) : M.Val}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      {==}

def alike_halt(p: Nat) -> {C.Alike.all(p, Con{C.Todo.stop{}, Nil{}}) == False{} : Bool}:
  match p:
    case 0n:
      {==}
    case 1n+q:
      {==}

# the same for the comparison of two values as they stand
def alike_stop_l(n: Nat, -l: Nat, -y: M.Val) -> {C.Alike.all(n, Con{C.Todo.pair{l, M.Val.Stop{}, y}, Nil{}}) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      %peel_stop(1000n) : {C.Alike.all(p, C.Conv.next(l, _, C.Val.peel(1000n, y, Nil{}), Nil{})) == False{} : Bool}
      alike_halt(p)

def alike_stop_r(n: Nat, -l: Nat, +x: M.Val) -> {C.Alike.all(n, Con{C.Todo.pair{l, x, M.Val.Stop{}}, Nil{}}) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      %peel_stop(1000n) : {C.Alike.all(p, C.Conv.next(l, C.Val.peel(1000n, x, Nil{}), _, Nil{})) == False{} : Bool}
      %Equal.sym(Bool, Bool.or(C.Val.is_stop(C.Val.peel(1000n, x, Nil{})), True{}), True{}, K.or.t(C.Val.is_stop(C.Val.peel(1000n, x, Nil{})))) : {C.Alike.all(p, C.Conv.next.if(_, l, C.Val.peel(1000n, x, Nil{}), M.Val.Stop{}, Nil{})) == False{} : Bool}
      alike_halt(p)

# The order of two quantities
# ---------------------------

# the label of a quantity has the quantity's name, with any names
def quan_back(-ns: Sh.Names, q: Bk.Quan) -> {Mn.Label.back(ns, T.Label.quan(q)) == Ev.Quan.name(q) : List<&2, Word(8n)>}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

# a value that reduces to a weak head that is the label of q: its term reduces to that label
def quan_pars(-ds: @DS@, +ns: Sh.Names, -l: Nat, -g: M.Val, x: M.Val, +q: Bk.Quan, fx: Kept(C.Val.is_stop(x), ds, ns, l, g, x), h: {M.Val.is_quan(x, q) == True{} : Bool}) -> Th.Pars<ds, @BG@, Th.Term.quan(q)>:
  match x:
@QUAN_CASES@

# g is above each quantity when its weak head is the label of Q2
def above_top(~ds: @DS@, +ns: Sh.Names, +l: Nat, +g: M.Val, +h: M.Val, x: M.Val, fx: Kept(C.Val.is_stop(x), ds, ns, l, g, x), h1: {M.Val.is_quan(x, @Q2@) == True{} : Bool}) -> @ABOVE@:
  MF.above_pre(ds, @BG@, Th.Term.quan(@Q2@), @BH@, @BH@, quan_pars(ds, ns, l, g, x, @Q2@, fx, h1), Th.Pars.refl{{==}}, MF.above_q2(ds, @BH@))

# each quantity is above h when the weak head of h is the label of Q0 or Q1
def above_bot(~ds: @DS@, +ns: Sh.Names, +l: Nat, +g: M.Val, +h: M.Val, y: M.Val, +q: Bk.Quan, lo: {Th.Quan.is_eq(q, @Q2@) == False{} : Bool}, fy: Kept(C.Val.is_stop(y), ds, ns, l, h, y), h2: {M.Val.is_quan(y, q) == True{} : Bool}) -> @ABOVE@:
  MF.above_pre(ds, @BG@, @BG@, @BH@, Th.Term.quan(q), Th.Pars.refl{{==}}, quan_pars(ds, ns, l, h, y, q, fy, h2), MF.above_low(ds, @BG@, q, lo))

# two quantities whose weak heads convert
def above_same(~ds: @DS@, +ns: Sh.Names, +l: Nat, +g: M.Val, +h: M.Val, +x: M.Val, +y: M.Val, fx: Kept(False{}, ds, ns, l, g, x), fy: Kept(False{}, ds, ns, l, h, y), c: V.Val.Scoped(ns, l, x) -> V.Val.Scoped(ns, l, y) -> Th.Conv<ds, @BX@, @BY@>) -> @ABOVE@:
  match fx:
    case (rx, sx):
      match fy:
        case (ry, sy):
          MF.above_pre(ds, @BG@, @BX@, @BH@, @BY@, MF.Run.pars(ds, @BG@, @BX@, rx), MF.Run.pars(ds, @BH@, @BY@, ry), MF.above_conv(ds, @BX@, @BY@, c(sx, sy)))

# the leaf of C.Val.qge, when no side is a quantity that decides: the two convert
def conv_leaf(@TPL@, s1: Bool, s2: Bool, +m: Nat, +l: Nat, +g: M.Val, +h: M.Val, +x: M.Val, +y: M.Val, +log: @LOG@, es1: {C.Val.is_stop(x) == s1 : Bool}, es2: {C.Val.is_stop(y) == s2 : Bool}, fx: Kept(s1, ds, ns, l, g, x), fy: Kept(s2, ds, ns, l, h, y), e: {Cv.Got.yes(C.Conv.all(@FUEL@, m, tb, @PAIR@, log)) == True{} : Bool}) -> @ABOVE@:
  match s1 s2:
    case False{} False{}:
      above_same(ds, ns, l, g, h, x, y, fx, fy, sx => sy => Cv.Done.conv(ds, ns, l, x, y, Cv.all_conv(ds, @SC@, ns, tb, forces, parts, @FUEL@, m, @PAIR@, log, (sx, (sy, Unit{})), e)))
    case False{} True{}:
      K.ff(@ABOVE@, (%conv_stop_r(@FUEL@, m, tb, l, x, log) : {_ == True{} : Bool}; %is_stop_val(y, es2) : {Cv.Got.yes(C.Conv.all(@FUEL@, m, tb, Con{C.Todo.pair{l, x, _}, Nil{}}, log)) == True{} : Bool}; e))
    case True{} False{}:
      K.ff(@ABOVE@, (%conv_stop_l(@FUEL@, m, tb, l, y, log) : {_ == True{} : Bool}; %is_stop_val(x, es1) : {Cv.Got.yes(C.Conv.all(@FUEL@, m, tb, Con{C.Todo.pair{l, _, y}, Nil{}}, log)) == True{} : Bool}; e))
    case True{} True{}:
      K.ff(@ABOVE@, (%conv_stop_l(@FUEL@, m, tb, l, y, log) : {_ == True{} : Bool}; %is_stop_val(x, es1) : {Cv.Got.yes(C.Conv.all(@FUEL@, m, tb, Con{C.Todo.pair{l, _, y}, Nil{}}, log)) == True{} : Bool}; e))

def leaf_sound.if(@TPL@, b1: Bool, b2: Bool, b3: Bool, +m: Nat, +l: Nat, +g: M.Val, +h: M.Val, +x: M.Val, +y: M.Val, +log: @LOG@, h1: {M.Val.is_quan(x, @Q2@) == b1 : Bool}, h2: {M.Val.is_quan(y, @Q0@) == b2 : Bool}, h3: {M.Val.is_quan(y, @Q1@) == b3 : Bool}, fx: Kept(C.Val.is_stop(x), ds, ns, l, g, x), fy: Kept(C.Val.is_stop(y), ds, ns, l, h, y), e: {Cv.Got.yes(C.Val.qge.leaf(b1 || b2 || b3, log, lg => C.Conv.all(@FUEL@, m, tb, @PAIR@, lg))) == True{} : Bool}) -> @ABOVE@:
  match b1 b2 b3:
    case True{} False{} False{}:
      above_top(ds, ns, l, g, h, x, fx, h1)
    case True{} False{} True{}:
      above_top(ds, ns, l, g, h, x, fx, h1)
    case True{} True{} False{}:
      above_top(ds, ns, l, g, h, x, fx, h1)
    case True{} True{} True{}:
      above_top(ds, ns, l, g, h, x, fx, h1)
    case False{} True{} False{}:
      above_bot(ds, ns, l, g, h, y, @Q0@, {==}, fy, h2)
    case False{} True{} True{}:
      above_bot(ds, ns, l, g, h, y, @Q0@, {==}, fy, h2)
    case False{} False{} True{}:
      above_bot(ds, ns, l, g, h, y, @Q1@, {==}, fy, h3)
    case False{} False{} False{}:
      conv_leaf(@TPA@, C.Val.is_stop(x), C.Val.is_stop(y), m, l, g, h, x, y, log, {==}, {==}, fx, fy, e)

# the leaf of C.Val.qge is sound
def leaf_sound(@TPL@, +m: Nat, +l: Nat, +g: M.Val, +h: M.Val, +x: M.Val, +y: M.Val, +log: @LOG@, fx: Kept(C.Val.is_stop(x), ds, ns, l, g, x), fy: Kept(C.Val.is_stop(y), ds, ns, l, h, y), e: {Cv.Got.yes(C.Val.qge.leaf(@TOP@, log, lg => C.Conv.all(@FUEL@, m, tb, @PAIR@, lg))) == True{} : Bool}) -> @ABOVE@:
  leaf_sound.if(@TPA@, M.Val.is_quan(x, @Q2@), M.Val.is_quan(y, @Q0@), M.Val.is_quan(y, @Q1@), m, l, g, h, x, y, log, {==}, {==}, {==}, fx, fy, e)

# QGE: when C.Val.qge says yes for the weak heads x and y of the well scoped quantities g and
# h, the term of g is above the term of h. A side where the fuel ended has no weak head
def qge_sound(@TPL@, n: Nat, +m: Nat, +l: Nat, +g: M.Val, +h: M.Val, x: M.Val, y: M.Val, +log: @LOG@, +fx: Kept(C.Val.is_stop(x), ds, ns, l, g, x), +fy: Kept(C.Val.is_stop(y), ds, ns, l, h, y), +e: {Cv.Got.yes(C.Val.qge(n, m, tb, l, x, y, log)) == True{} : Bool}) -> @ABOVE@:
  match n x y:
    case 0n x y:
      K.ff(@ABOVE@, e)
@MIN_L@
@QGE_CASES@

# the same for C.Val.tops, which reads no def
def alike_leaf(~ds: @DS@, ~ns: Sh.Names, s1: Bool, s2: Bool, +l: Nat, +g: M.Val, +h: M.Val, +x: M.Val, +y: M.Val, es1: {C.Val.is_stop(x) == s1 : Bool}, es2: {C.Val.is_stop(y) == s2 : Bool}, fx: Kept(s1, ds, ns, l, g, x), fy: Kept(s2, ds, ns, l, h, y), e: {C.Val.alike(l, x, y) == True{} : Bool}) -> @ABOVE@:
  match s1 s2:
    case False{} False{}:
      above_same(ds, ns, l, g, h, x, y, fx, fy, sx => sy => Bi.alike_sound_all(ds, ns, l, x, y, sx, sy, e))
    case False{} True{}:
      K.ff(@ABOVE@, (%alike_stop_r(256n, l, x) : {_ == True{} : Bool}; %is_stop_val(y, es2) : {C.Alike.all(256n, Con{C.Todo.pair{l, x, _}, Nil{}}) == True{} : Bool}; e))
    case True{} False{}:
      K.ff(@ABOVE@, (%alike_stop_l(256n, l, y) : {_ == True{} : Bool}; %is_stop_val(x, es1) : {C.Alike.all(256n, Con{C.Todo.pair{l, _, y}, Nil{}}) == True{} : Bool}; e))
    case True{} True{}:
      K.ff(@ABOVE@, (%alike_stop_l(256n, l, y) : {_ == True{} : Bool}; %is_stop_val(x, es1) : {C.Alike.all(256n, Con{C.Todo.pair{l, _, y}, Nil{}}) == True{} : Bool}; e))

def tops_sound.if(~ds: @DS@, ~ns: Sh.Names, b1: Bool, b2: Bool, b3: Bool, +l: Nat, +g: M.Val, +h: M.Val, +x: M.Val, +y: M.Val, h1: {M.Val.is_quan(x, @Q2@) == b1 : Bool}, h2: {M.Val.is_quan(y, @Q0@) == b2 : Bool}, h3: {M.Val.is_quan(y, @Q1@) == b3 : Bool}, fx: Kept(C.Val.is_stop(x), ds, ns, l, g, x), fy: Kept(C.Val.is_stop(y), ds, ns, l, h, y), e: {C.Val.tops.if(b1 || b2 || b3, l, x, y) == True{} : Bool}) -> @ABOVE@:
  match b1 b2 b3:
    case True{} False{} False{}:
      above_top(ds, ns, l, g, h, x, fx, h1)
    case True{} False{} True{}:
      above_top(ds, ns, l, g, h, x, fx, h1)
    case True{} True{} False{}:
      above_top(ds, ns, l, g, h, x, fx, h1)
    case True{} True{} True{}:
      above_top(ds, ns, l, g, h, x, fx, h1)
    case False{} True{} False{}:
      above_bot(ds, ns, l, g, h, y, @Q0@, {==}, fy, h2)
    case False{} True{} True{}:
      above_bot(ds, ns, l, g, h, y, @Q0@, {==}, fy, h2)
    case False{} False{} True{}:
      above_bot(ds, ns, l, g, h, y, @Q1@, {==}, fy, h3)
    case False{} False{} False{}:
      alike_leaf(ds, ns, C.Val.is_stop(x), C.Val.is_stop(y), l, g, h, x, y, {==}, {==}, fx, fy, e)

# TOPS: when C.Val.tops says yes for the heads x and y of the well scoped quantities g and h,
# the term of g is above the term of h
def tops_sound(~ds: @DS@, ~ns: Sh.Names, +l: Nat, +g: M.Val, +h: M.Val, +x: M.Val, +y: M.Val, fx: Kept(C.Val.is_stop(x), ds, ns, l, g, x), fy: Kept(C.Val.is_stop(y), ds, ns, l, h, y), e: {C.Val.tops(l, x, y) == True{} : Bool}) -> @ABOVE@:
  tops_sound.if(ds, ns, M.Val.is_quan(x, @Q2@), M.Val.is_quan(y, @Q0@), M.Val.is_quan(y, @Q1@), l, g, h, x, y, {==}, {==}, {==}, fx, fy, e)

# The parts of two weak heads
# ---------------------------

def typ_done(-ds: @DS@, +ns: Sh.Names, +l: Nat, +g: M.Val, +h: M.Val, -rest: @FITS@, c: Fit.Holds(ds, ns, Con{C.Fit.qge{l, g, h}, rest})) -> Fit.Done(ds, ns, l, M.Val.Typ{g}, M.Val.Typ{h}, rest):
  match c:
    case (f, cr):
      (MF.fits_typ(ds, @BG@, @BH@, f), cr)

# two kinds: the order of their quantities
def typ_step(-ds: @DS@, +ns: Sh.Names, +l: Nat, +g: M.Val, +h: M.Val, -rest: @FITS@, sx: V.Val.Scoped(ns, l, M.Val.Typ{g}), sy: V.Val.Scoped(ns, l, M.Val.Typ{h}), sr: Fit.Scoped(ns, rest)) -> Fit.Step(ds, ns, l, M.Val.Typ{g}, M.Val.Typ{h}, rest, Con{C.Fit.qge{l, g, h}, rest}):
  match sx:
    case (sg, _):
      match sy:
        case (sh, _):
          ((sg, (sh, sr)), c => typ_done(ds, ns, l, g, h, rest, c))

def has_back.if(c: Bool, +ns: Sh.Names, +j: T.Label, +k: T.Label, -rest: List<&2, T.Label>, hc: {T.Label.is_eq(j, k) == c : Bool}, h: {Bool.or(c, C.Labels.has(rest, k)) == True{} : Bool}, rec: {C.Labels.has(rest, k) == True{} : Bool} -> {Th.Names.has(Mn.Labels.back(ns, rest), Mn.Label.back(ns, k)) == True{} : Bool}) -> {Bool.or(Sd.Name.is_eq(Mn.Label.back(ns, j), Mn.Label.back(ns, k)), Th.Names.has(Mn.Labels.back(ns, rest), Mn.Label.back(ns, k))) == True{} : Bool}:
  match c:
    case True{}:
      %Equal.sym(T.Label, j, k, Sp.label_same(j, k, hc)) : {Bool.or(Sd.Name.is_eq(Mn.Label.back(ns, _), Mn.Label.back(ns, k)), Th.Names.has(Mn.Labels.back(ns, rest), Mn.Label.back(ns, k))) == True{} : Bool}
      %Equal.sym(Bool, Sd.Name.is_eq(Mn.Label.back(ns, k), Mn.Label.back(ns, k)), True{}, Pk.name.refl(Mn.Label.back(ns, k))) : {Bool.or(_, Th.Names.has(Mn.Labels.back(ns, rest), Mn.Label.back(ns, k))) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Bool, Th.Names.has(Mn.Labels.back(ns, rest), Mn.Label.back(ns, k)), True{}, rec(h)) : {Bool.or(Sd.Name.is_eq(Mn.Label.back(ns, j), Mn.Label.back(ns, k)), _) == True{} : Bool}
      K.or.t(Sd.Name.is_eq(Mn.Label.back(ns, j), Mn.Label.back(ns, k)))

# a label that the labels js have: its name is a name of theirs
def has_back(+ns: Sh.Names, js: List<&2, T.Label>, +k: T.Label, h: {C.Labels.has(js, k) == True{} : Bool}) -> {Th.Names.has(Mn.Labels.back(ns, js), Mn.Label.back(ns, k)) == True{} : Bool}:
  match js:
    case Nil{}:
      K.ff({Th.Names.has(Mn.Labels.back(ns, Nil{}), Mn.Label.back(ns, k)) == True{} : Bool}, h)
    case Con{+j, rest}:
      has_back.if(T.Label.is_eq(j, k), ns, j, k, rest, {==}, h, h2 => has_back(ns, rest, k, h2))

# labels that are each among the labels js: their names are each among the names
def within_back(+ns: Sh.Names, ks: List<&2, T.Label>, +js: List<&2, T.Label>, +h: {C.Labels.within(ks, js) == True{} : Bool}) -> {Th.Names.within(Mn.Labels.back(ns, ks), Mn.Labels.back(ns, js)) == True{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, rest}:
      K.and.i(Th.Names.has(Mn.Labels.back(ns, js), Mn.Label.back(ns, k)), Th.Names.within(Mn.Labels.back(ns, rest), Mn.Labels.back(ns, js)), has_back(ns, js, k, K.and.l(C.Labels.has(js, k), C.Labels.within(rest, js), h)), within_back(ns, rest, js, K.and.r(C.Labels.has(js, k), C.Labels.within(rest, js), h)))

def enu_step.if(-ds: @DS@, +ns: Sh.Names, -l: Nat, c: Bool, +ks: List<&2, T.Label>, +js: List<&2, T.Label>, -rest: @FITS@, hc: {C.Labels.within(ks, js) == c : Bool}, sr: Fit.Scoped(ns, rest)) -> Fit.Step(ds, ns, l, M.Val.Enu{ks}, M.Val.Enu{js}, rest, C.Fit.if(c, rest, rest)):
  match c:
    case True{}:
      (sr, cr => (Th.Fits.enu{Mn.Labels.back(ns, ks), Mn.Labels.back(ns, js), within_back(ns, ks, js, hc), {==}, {==}}, cr))
    case False{}:
      (Unit{}, cr => Empty.absurd(Fit.Done(ds, ns, l, M.Val.Enu{ks}, M.Val.Enu{js}, rest), cr))

# two enums: the labels of the first among the labels of the second
def enu_step(-ds: @DS@, +ns: Sh.Names, -l: Nat, +ks: List<&2, T.Label>, +js: List<&2, T.Label>, -rest: @FITS@, sr: Fit.Scoped(ns, rest)) -> Fit.Step(ds, ns, l, M.Val.Enu{ks}, M.Val.Enu{js}, rest, C.Fit.if(C.Labels.within(ks, js), rest, rest)):
  enu_step.if(ds, ns, l, C.Labels.within(ks, js), ks, js, rest, {==}, sr)

def all_done(-ds: @DS@, +ns: Sh.Names, +l: Nat, +q: Bk.Quan, +A1: M.Val, +B1: T.Tm, +env: List<&2, M.Val>, +p: Bk.Quan, +A2: M.Val, +B2: T.Tm, +enw: List<&2, M.Val>, -rest: @FITS@, e: {Th.Quan.is_eq(q, p) == True{} : Bool}, ua: {V.Val.back(ns, 1n+l, @LB1@) == V.Tm.close(ns, l, B1, env, 1n) : Bk.Term}, ub: {V.Val.back(ns, 1n+l, @LB2@) == V.Tm.close(ns, l, B2, enw, 1n) : Bk.Term}, c: Fit.Holds(ds, ns, @ALLTODO@)) -> Fit.Done(ds, ns, l, @ALL1@, @ALL2@, rest):
  match c:
    case (c1, (c2, cr)):
      %Sp.quan_same(q, p, e) : Fit.Done(ds, ns, l, @ALL1@, M.Val.All{_, A2, B2, enw}, rest)
      (Th.Fits.all{q, V.Val.back(ns, l, A1), V.Tm.close(ns, l, B1, env, 1n), V.Val.back(ns, l, A2), V.Tm.close(ns, l, B2, enw, 1n), c1, (%ua : Th.Fits<ds, _, V.Tm.close(ns, l, B2, enw, 1n)>; %ub : Th.Fits<ds, V.Val.back(ns, 1n+l, @LB1@), _>; c2), {==}, {==}}, cr)

def all_step.if(-ds: @DS@, +ns: Sh.Names, +l: Nat, c: Bool, +q: Bk.Quan, +A1: M.Val, +B1: T.Tm, +env: List<&2, M.Val>, +p: Bk.Quan, +A2: M.Val, +B2: T.Tm, +enw: List<&2, M.Val>, -rest: @FITS@, hc: {Th.Quan.is_eq(q, p) == c : Bool}, sx: V.Val.Scoped(ns, l, @ALL1@), sy: V.Val.Scoped(ns, l, @ALL2@), sr: Fit.Scoped(ns, rest)) -> Fit.Step(ds, ns, l, @ALL1@, @ALL2@, rest, C.Fit.if(c, @ALLTODO@, rest)):
  match c:
    case True{}:
      match sx:
        case ((sA1, (+cB1, +senv)), _):
          match sy:
            case ((sA2, (+cB2, +senw)), _):
              ((sA2, (sA1, (((cB1, (So.lt_self(l), So.up_env(ns, l, env, senv))), Unit{}), (((cB2, (So.lt_self(l), So.up_env(ns, l, enw, senw))), Unit{}), sr)))), c2 => all_done(ds, ns, l, q, A1, B1, env, p, A2, B2, enw, rest, hc, Bi.bind1_eq(ns, l, B1, env, cB1, senv), Bi.bind1_eq(ns, l, B2, enw, cB2, senw), c2))
    case False{}:
      (Unit{}, cr => Empty.absurd(Fit.Done(ds, ns, l, @ALL1@, @ALL2@, rest), cr))

# two function types at one quantity: the domain of the second fits the domain of the first,
# and the codomain of the first fits the codomain of the second, on the new variable
def all_step(-ds: @DS@, +ns: Sh.Names, +l: Nat, +q: Bk.Quan, +A1: M.Val, +B1: T.Tm, +env: List<&2, M.Val>, +p: Bk.Quan, +A2: M.Val, +B2: T.Tm, +enw: List<&2, M.Val>, -rest: @FITS@, sx: V.Val.Scoped(ns, l, @ALL1@), sy: V.Val.Scoped(ns, l, @ALL2@), sr: Fit.Scoped(ns, rest)) -> Fit.Step(ds, ns, l, @ALL1@, @ALL2@, rest, C.Fit.if(Th.Quan.is_eq(q, p), @ALLTODO@, rest)):
  all_step.if(ds, ns, l, Th.Quan.is_eq(q, p), q, A1, B1, env, p, A2, B2, enw, rest, {==}, sx, sy, sr)

def eq_done(-ds: @DS@, -ns: Sh.Names, -l: Nat, -x: M.Val, -y: M.Val, -rest: @FITS@, -todo: List<&2, C.Todo>, k: Cv.Todo.Conv(ds, ns, todo) -> Cv.Done(ds, ns, l, x, y, Nil{}), c: Fit.Holds(ds, ns, Con{C.Fit.eq{todo}, rest})) -> Fit.Done(ds, ns, l, x, y, rest):
  match c:
    case (cp, cr):
      (Th.Fits.conv{Cv.Done.conv(ds, ns, l, x, y, k(cp))}, cr)

def eq_wrap(-ds: @DS@, -ns: Sh.Names, -l: Nat, -x: M.Val, -y: M.Val, -rest: @FITS@, -todo: List<&2, C.Todo>, st: Cv.Step(@SC@, ds, ns, l, x, y, Nil{}, todo), sr: Fit.Scoped(ns, rest)) -> Fit.Step(ds, ns, l, x, y, rest, Con{C.Fit.eq{todo}, rest}):
  match st:
    case (sn, k):
      ((sn, sr), c => eq_done(ds, ns, l, x, y, rest, todo, k, c))

# two weak heads of another form: they convert
def eq_step(~ds: @DS@, ~ns: Sh.Names, +l: Nat, +x: M.Val, +y: M.Val, -rest: @FITS@, sx: V.Val.Scoped(ns, l, x), sy: V.Val.Scoped(ns, l, y), sr: Fit.Scoped(ns, rest)) -> Fit.Step(ds, ns, l, x, y, rest, Con{C.Fit.eq{C.Todo.parts(l, x, y, Nil{})}, rest}):
  eq_wrap(ds, ns, l, x, y, rest, C.Todo.parts(l, x, y, Nil{}), So.parts_sound(ds, ns, Bi.bind1(ns), Bi.bind2(ns), l, x, y, Nil{}, sx, sy, Unit{}), sr)

def le_done(-ds: @DS@, +ns: Sh.Names, +l: Nat, -a: M.Val, -b: M.Val, +x: M.Val, +y: M.Val, -rest: @FITS@, px: Th.Pars<ds, V.Val.back(ns, l, a), @BX@>, py: Th.Pars<ds, V.Val.back(ns, l, b), @BY@>, d: Fit.Done(ds, ns, l, x, y, rest)) -> Fit.Done(ds, ns, l, a, b, rest):
  match d:
    case (f, cr):
      (Th.Fits.trans{@BX@, Th.Fits.conv{Th.Conv{@BX@, px, Th.Pars.refl{{==}}}}, Th.Fits.trans{@BY@, f, Th.Fits.conv{Th.Conv{@BY@, Th.Pars.refl{{==}}, py}}}}, cr)

def le_wrap(-ds: @DS@, +ns: Sh.Names, +l: Nat, -a: M.Val, -b: M.Val, +x: M.Val, +y: M.Val, -rest: @FITS@, -todo: @FITS@, px: Th.Pars<ds, V.Val.back(ns, l, a), @BX@>, py: Th.Pars<ds, V.Val.back(ns, l, b), @BY@>, st: Fit.Step(ds, ns, l, x, y, rest, todo)) -> Fit.Step(ds, ns, l, a, b, rest, todo):
  match st:
    case (sn, k):
      (sn, c => le_done(ds, ns, l, a, b, x, y, rest, px, py, k(c)))

# what is enough for the weak heads x and y is enough for the values a and b that reduce to them
def le_step(-ds: @DS@, +ns: Sh.Names, +l: Nat, -a: M.Val, -b: M.Val, +x: M.Val, +y: M.Val, -rest: @FITS@, -todo: @FITS@, fx: Sigma<Th.Pars<ds, V.Val.back(ns, l, a), @BX@>, _ => V.Val.Scoped(ns, l, x)>, fy: Sigma<Th.Pars<ds, V.Val.back(ns, l, b), @BY@>, _ => V.Val.Scoped(ns, l, y)>, sr: Fit.Scoped(ns, rest), k: V.Val.Scoped(ns, l, x) -> V.Val.Scoped(ns, l, y) -> Fit.Scoped(ns, rest) -> Fit.Step(ds, ns, l, x, y, rest, todo)) -> Fit.Step(ds, ns, l, a, b, rest, todo):
  match fx:
    case (px, sx):
      match fy:
        case (py, sy):
          le_wrap(ds, ns, l, a, b, x, y, rest, todo, px, py, k(sx, sy, sr))

# PARTS: what C.Fit.parts gives for the weak heads x and y of the well scoped values a and b
# is well scoped, and when it holds, a fits b
def fit_parts(~ds: @DS@, ~ns: Sh.Names, +l: Nat, -a: M.Val, -b: M.Val, x: M.Val, y: M.Val, -rest: @FITS@, fx: Cv.Forced.if(@SC@, C.Val.is_stop(x), ds, ns, l, a, x), fy: Cv.Forced.if(@SC@, C.Val.is_stop(y), ds, ns, l, b, y), sr: Fit.Scoped(ns, rest)) -> Fit.Step(ds, ns, l, a, b, rest, C.Fit.parts(l, x, y, rest)):
  match x y:
@FIT_PARTS@

# The loops
# ---------

def fit_finish(-ds: @DS@, -ns: Sh.Names, -l: Nat, -a: M.Val, -b: M.Val, -rest: @FITS@, -todo: @FITS@, st: Fit.Step(ds, ns, l, a, b, rest, todo), rec: Fit.Scoped(ns, todo) -> Fit.Holds(ds, ns, todo)) -> Fit.Done(ds, ns, l, a, b, rest):
  match st:
    case (sn, k):
      k(rec(sn))

# when C.Fits.all says yes, each item of todo holds
def all_fits(@TPL@, n: Nat, +m: Nat, todo: @FITS@, +log: @LOG@, s: Fit.Scoped(ns, todo), +e: {Cv.Got.yes(C.Fits.all(n, m, tb, todo, log)) == True{} : Bool}) -> Fit.Holds(ds, ns, todo):
  match n todo:
    case 0n Nil{}:
      Unit{}
    case 1n+p Nil{}:
      Unit{}
    case 0n Con{C.Fit.fail{}, rest}:
      K.ff(Empty, e)
    case 1n+p Con{C.Fit.fail{}, rest}:
      K.ff(Empty, e)
    case 0n Con{C.Fit.stop{}, rest}:
      K.ff(Empty, e)
    case 1n+p Con{C.Fit.stop{}, rest}:
      K.ff(Empty, e)
    case 0n Con{C.Fit.le{l, a, b}, rest}:
      K.ff(Fit.Done(ds, ns, l, a, b, rest), e)
    case 0n Con{C.Fit.eq{todo2}, rest}:
      K.ff(Sigma<Cv.Todo.Conv(ds, ns, todo2), _ => Fit.Holds(ds, ns, rest)>, e)
    case 0n Con{C.Fit.qge{l, g, h}, rest}:
      K.ff(Sigma<@ABOVE@, _ => Fit.Holds(ds, ns, rest)>, e)
    case 1n+p Con{C.Fit.le{+l, +a, +b}, +rest}:
      match s:
        case (sa, (sb, sr)):
          fit_finish(ds, ns, l, a, b, rest, C.Fit.parts(l, @XA@, @XB@, rest), fit_parts(ds, ns, l, a, b, @XA@, @XB@, rest, forces(m, l, a, log, sa), forces(m, l, b, @LA@, sb), sr), sn => all_fits(@TPA@, p, m, C.Fit.parts(l, @XA@, @XB@, rest), @LB@, sn, e))
    case 1n++p Con{C.Fit.eq{+todo2}, +rest}:
      match s:
        case (st, sr):
          (Cv.all_conv(ds, @SC@, ns, tb, forces, parts, @FUEL@, m, todo2, log, st, and_l(C.Conv.all(@FUEL@, m, tb, todo2, log), lg => C.Fits.all(p, m, tb, rest, lg), e)), all_fits(@TPA@, p, m, rest, Got.log(C.Conv.all(@FUEL@, m, tb, todo2, log)), sr, and_r(C.Conv.all(@FUEL@, m, tb, todo2, log), lg => C.Fits.all(p, m, tb, rest, lg), e)))
    case 1n++p Con{C.Fit.qge{+l, +g, +h}, +rest}:
      match s:
        case (sg, (sh, sr)):
          (qge_sound(@TPA@, @FUEL@, m, l, g, h, @XG@, @XH@, @LH@, kept(ds, ns, l, g, @XG@, C.Val.is_stop(@XG@), forces(m, l, g, log, sg)), kept(ds, ns, l, h, @XH@, C.Val.is_stop(@XH@), forces(m, l, h, @LG@, sh)), and_l(@QGH@, lg => C.Fits.all(p, m, tb, rest, lg), e)), all_fits(@TPA@, p, m, rest, Got.log(@QGH@), sr, and_r(@QGH@, lg => C.Fits.all(p, m, tb, rest, lg), e)))

def Done.fits(-ds: @DS@, -ns: Sh.Names, -l: Nat, -a: M.Val, -b: M.Val, d: Fit.Done(ds, ns, l, a, b, Nil{})) -> Th.Fits<ds, V.Val.back(ns, l, a), V.Val.back(ns, l, b)>:
  match d:
    case (f, _):
      f

# THE THEOREM. When C.Val.fits says yes for two values that are well scoped under l binders,
# the term of the first fits the term of the second in the theory of the book ds: for a table
# that agrees with the book and names that are apart
def fits_sound(~ds: @DS@, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~ag: V.Table.Agrees(ds, ns, tb), ~ap: V.Names.Apart(ns), +m: Nat, +l: Nat, +a: M.Val, +b: M.Val, +log: @LOG@, sa: V.Val.Scoped(ns, l, a), sb: V.Val.Scoped(ns, l, b), e: {Cv.Got.yes(C.Val.fits(m, tb, l, a, b, log)) == True{} : Bool}) -> Th.Fits<ds, V.Val.back(ns, l, a), V.Val.back(ns, l, b)>:
  Done.fits(ds, ns, l, a, b, all_fits(ds, ns, tb, So.forces(ds, ns, tb, ag, ap), So.parts(ds, ns, Bi.bind1(ns), Bi.bind2(ns)), @FUEL@, m, Con{C.Fit.le{l, a, b}, Nil{}}, log, (sa, (sb, Unit{})), e))

# As the values stand
# -------------------

# a failure does not hold as the values stand
def alike_fail(p: Nat, -rest: @FITS@) -> {C.Fits.alike(p, Con{C.Fit.fail{}, rest}) == False{} : Bool}:
  match p:
    case 0n:
      {==}
    case 1n+q:
      {==}

# the items of a C.Fit.if hold as the values stand only when its test passed
def if_true(c: Bool, p: Nat, -rest: @FITS@, e: {C.Fits.alike(p, C.Fit.if(c, rest, rest)) == True{} : Bool}) -> {c == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      %alike_fail(p, rest) : {_ == True{} : Bool}
      e

def if_rest(c: Bool, p: Nat, -rest: @FITS@, e: {C.Fits.alike(p, C.Fit.if(c, rest, rest)) == True{} : Bool}) -> {C.Fits.alike(p, rest) == True{} : Bool}:
  match c:
    case True{}:
      e
    case False{}:
      K.ff({C.Fits.alike(p, rest) == True{} : Bool}, (%alike_fail(p, rest) : {_ == True{} : Bool}; e))

# when C.Fits.alike says yes, each item of todo holds
def alike_fits(@TPLA@, n: Nat, todo: @FITS@, s: Fit.Scoped(ns, todo), +e: {C.Fits.alike(n, todo) == True{} : Bool}) -> Fit.Holds(ds, ns, todo):
  match n todo:
    case 0n Nil{}:
      Unit{}
    case 1n+p Nil{}:
      Unit{}
    case 0n Con{C.Fit.fail{}, rest}:
      K.ff(Empty, e)
    case 1n+p Con{C.Fit.fail{}, rest}:
      K.ff(Empty, e)
    case 0n Con{C.Fit.stop{}, rest}:
      K.ff(Empty, e)
    case 1n+p Con{C.Fit.stop{}, rest}:
      K.ff(Empty, e)
    case 0n Con{C.Fit.le{l, a, b}, rest}:
      K.ff(Fit.Done(ds, ns, l, a, b, rest), e)
    case 0n Con{C.Fit.eq{todo2}, rest}:
      K.ff(Sigma<Cv.Todo.Conv(ds, ns, todo2), _ => Fit.Holds(ds, ns, rest)>, e)
    case 0n Con{C.Fit.qge{l, g, h}, rest}:
      K.ff(Sigma<@ABOVE@, _ => Fit.Holds(ds, ns, rest)>, e)
    case 1n+p Con{C.Fit.le{+l, +a, +b}, +rest}:
      match s:
        case (sa, (sb, sr)):
          fit_finish(ds, ns, l, a, b, rest, C.Fit.parts(l, @PA@, @PB@, rest), fit_parts(ds, ns, l, a, b, @PA@, @PB@, rest, peels(l, a, sa), peels(l, b, sb), sr), sn => alike_fits(ds, ns, peels, parts, p, C.Fit.parts(l, @PA@, @PB@, rest), sn, e))
    case 1n++p Con{C.Fit.eq{+todo2}, +rest}:
      match s:
        case (st, sr):
          (Cv.alike_all(ds, @SC@, ns, peels, parts, 256n, todo2, st, if_true(C.Alike.all(256n, todo2), p, rest, e)), alike_fits(ds, ns, peels, parts, p, rest, sr, if_rest(C.Alike.all(256n, todo2), p, rest, e)))
    case 1n++p Con{C.Fit.qge{+l, +g, +h}, +rest}:
      match s:
        case (sg, (sh, sr)):
          (tops_sound(ds, ns, l, g, h, @PG@, @PH@, kept(ds, ns, l, g, @PG@, C.Val.is_stop(@PG@), peels(l, g, sg)), kept(ds, ns, l, h, @PH@, C.Val.is_stop(@PH@), peels(l, h, sh)), if_true(C.Val.tops(l, @PG@, @PH@), p, rest, e)), alike_fits(ds, ns, peels, parts, p, rest, sr, if_rest(C.Val.tops(l, @PG@, @PH@), p, rest, e)))

# when C.Val.suits says yes for two values that are well scoped under l binders, the term of
# the first fits the term of the second in the theory of the book ds, with no table of bodies
def suits_sound(~ds: @DS@, ~ns: Sh.Names, +l: Nat, +a: M.Val, +b: M.Val, sa: V.Val.Scoped(ns, l, a), sb: V.Val.Scoped(ns, l, b), e: {C.Val.suits(l, a, b) == True{} : Bool}) -> Th.Fits<ds, V.Val.back(ns, l, a), V.Val.back(ns, l, b)>:
  Done.fits(ds, ns, l, a, b, alike_fits(ds, ns, So.peels(ds, ns), So.parts(ds, ns, Bi.bind1(ns), Bi.bind2(ns)), 64n, Con{C.Fit.le{l, a, b}, Nil{}}, (sa, (sb, Unit{})), e))
