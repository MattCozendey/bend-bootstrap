import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Str

# Solver Core proof context, shared aliases, and bundled environment helpers
# ==========================================================================

# Canonical Solver Core type aliases (replaces 250+ local clones across proofs)
def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>

def Terms() -> Data:
  List<&2, Bk.Term>

def Marks() -> Data:
  Nm.Trie<Bool>

def Hints() -> Data:
  List<&2, Sl.Hint>

def Asks() -> Data:
  List<&2, List<&2, List<&2, Word(8n)>>>

def Qs() -> Data:
  List<&2, D.Question>

def Fs() -> Data:
  List<&2, V.Failed>

def Runs() -> Data:
  List<&2, V.Run>

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# Common Bool helpers
def not_true(b: Bool, h: No(b)) -> Is(Bool.not(b)):
  match b:
    case True{}: K.ft(Is(False{}), h)
    case False{}: {==}

def not_false(b: Bool, h: Is(Bool.not(b))) -> No(b):
  match b:
    case True{}: K.ff(No(True{}), h)
    case False{}: {==}

def or_left(a: Bool, -b: Bool, h: Is(a)) -> Is(Bool.or(a, b)):
  match a:
    case True{}: {==}
    case False{}: K.ff(Is(b), h)

def or_right(a: Bool, -b: Bool, h: Is(b)) -> Is(Bool.or(a, b)):
  match a:
    case True{}: {==}
    case False{}: h

def or_no(a: Bool, -b: Bool, ha: No(a), hb: No(b)) -> No(Bool.or(a, b)):
  match a:
    case True{}: ha
    case False{}: hb

def or_no_l(a: Bool, -b: Bool, h: No(Bool.or(a, b))) -> No(a):
  match a:
    case True{}: h
    case False{}: {==}

def or_no_r(a: Bool, -b: Bool, h: No(Bool.or(a, b))) -> No(b):
  match a:
    case True{}: K.ft(No(b), h)
    case False{}: h

# Bundled solver proof environment (c, w, m, ok) + May / Later combinators
type Env is Data:
  Env{c: St.Ctx, w: Mg.Rows, m: St.M, ok: St.Ok<c, w, m>}

def Env.c(e: Env) -> St.Ctx:
  match e:
    case Env{c, _, _, _}: c

def Env.w(e: Env) -> Mg.Rows:
  match e:
    case Env{_, w, _, _}: w

def Env.m(e: Env) -> St.M:
  match e:
    case Env{_, _, m, _}: m

def Env.ok(+e: Env) -> St.Ok<Env.c(e), Env.w(e), Env.m(e)>:
  match e:
    case Env{_, _, _, ok}: ok

def may_map(-m: St.M, -P: Data, -Q: Data, f: P -> Q, p: St.May<m, P>) -> St.May<m, Q>:
  match p:
    case St.May.dead{e}: St.May.dead{e}
    case St.May.yes{x}: St.May.yes{f(x)}

def may_pair(-m: St.M, -P: Data, -Q: Data, -R: Data, f: P -> Q -> R, p: St.May<m, P>, q: St.May<m, Q>) -> St.May<m, R>:
  match p q:
    case St.May.dead{e} _: St.May.dead{e}
    case St.May.yes{_} St.May.dead{e}: St.May.dead{e}
    case St.May.yes{x} St.May.yes{y}: St.May.yes{f(x, y)}

def later_trans(-w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, -w3: Mg.Rows, -m3: St.M, a: St.Later<w, m, w2, m2>, b: St.Later<w2, m2, w3, m3>) -> St.Later<w, m, w3, m3>:
  Str.later_trans(w, m, w2, m2, w3, m3, a, b)

def may_later(-w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, -P: Data, la: St.Later<w, m, w2, m2>, p: St.May<m, P>) -> St.May<m2, P>:
  Str.may_later(w, m, w2, m2, P, la, p)
