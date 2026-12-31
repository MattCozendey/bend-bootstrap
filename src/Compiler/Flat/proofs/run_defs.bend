# flat: the code of each def fits the plain code
# ==============================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Naive/proofs/walk.bend as Wa
import ../../Naive/proofs/arity.bend as Ar
import ../../Naive/proofs/kind.bend as Ki
import ../../Naive/proofs/mask.bend as Mk
import ../../Naive/proofs/nodes.bend as No
import ../../Drive/proofs/tab_kit.bend as B
import ./specs.bend as Ps
import ./run_kind.bend as K
import ./run_mask.bend as M
import ./run_codes.bend as C
import ./run_outs.bend as Ou
import ./run_terms.bend as Te
import ./run_term.bend as T
import ./run_known.bend as Kn
import ./run_walk.bend as W
import ./whole_kinds.bend as Fw
import ../../Build/impl.bend as Bd
import ../../Build/proofs/whole.bend as Bw
import ../../Code/proofs/whole.bend as Cw

# The body of a def
# -----------------
#
# It has no variable that comes from outside, so its environment list is empty.

def nil.le(s: List<&2, Bool>, h: {Mk.le(s, Nil{}) == True{} : Bool}) -> {s == Nil{} : List<&2, Bool>}:
  match s:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      B.ff({Con{b, rest} == Nil{} : List<&2, Bool>}, h)

def out.fits(o: Nv.Out, -kd: List<&2, Cd.Def>, -ps: List<&2, Nv.Pend>, -me: Maybe<&2, List<&2, Word(8n)>>, l: {Mk.le(No.ms(o), Nil{}) == True{} : Bool}, h: Ou.OutK(o, kd, ps, me)) -> Ou.Fits(Nv.Out.code(o), kd, C.Env(Nil{}, ps, me)):
  match o:
    case Nv.Out{+s, +c, _, _, _}:
      (_, (k, _)) = h
      %nil.le(s, l) : Ou.Fits(c, kd, C.Env(_, ps, me))
      k

def run.fits(o: Nv.Out, -kd: List<&2, Cd.Def>, l: {Mk.le(No.ms(o), Nil{}) == True{} : Bool}, h: W.RunK(o, kd, Nil{})) -> Ou.Fits(Nv.Out.code(o), kd, [K.Sh.nil{}, K.Sh.nil{}, K.Sh.nil{}]):
  match o:
    case Nv.Out{+s, +c, _, _, _}:
      %nil.le(s, l) : Ou.Fits(c, kd, [Kn.Fs(M.count(_)), K.Sh.nil{}, K.Sh.nil{}])
      h

# Functions
# ---------

def Fun.code(ds: List<&2, Bk.Def>, k: List<&2, Word(8n)>, v: Bk.Term) -> Cd.Code:
  Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.loc{0n}, Cd.Atom.loc{0n}], Nv.Out.code(Nv.Term.out(Nv.Sigs.of(ds), v, Nil{}, Some{k}, None{}, [Nv.Pend.arg{False{}}]))}

def fun.df(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, -c: Cd.Code, at: {Cd.Def.find(Nv.Book.code(ds), k) == Some{Cd.Def.fun{k, Nv.Term.is_dead_fun(v), c}} : Maybe<&2, Cd.Def>}) ->
  Ou.Fits(Nv.Out.code(Nv.Term.out(Nv.Sigs.of(ds), v, Nil{}, Some{k}, None{}, [Nv.Pend.arg{False{}}])), Nv.Book.code(ds), [K.Sh.nil{}, K.Sh.list{1n}, K.Sh.list{1n}]):
  +ps = {[Nv.Pend.arg{False{}}] : List<&2, Nv.Pend>}
  +f = {Equal.cong(Maybe<&2, Cd.Def>, Bool, d => K.Def.is_fun(d), Cd.Def.find(Nv.Book.code(ds), k), Some{Cd.Def.fun{k, Nv.Term.is_dead_fun(v), c}}, at) : K.True(K.Def.is_fun(Cd.Def.find(Nv.Book.code(ds), k)))}
  out.fits(Nv.Term.out(Nv.Sigs.of(ds), v, Nil{}, Some{k}, None{}, ps), Nv.Book.code(ds), ps, Some{k}, Mk.ms.le(v, Nv.Sigs.of(ds), Nil{}, Some{k}, None{}, ps), T.out.k(ds, v, Nil{}, Some{k}, None{}, ps, f, Unit{}))

# Other defs
# ----------

# the walk of a def that is no function does not wait
def walk.ends(+v: Bk.Term, h: {Nv.Term.is_fun(v) == False{} : Bool}) -> {El.Eval.waits(El.Eval.walk(v, Nil{}, Nil{})) == False{} : Bool}:
  +w = Wa.WP(v, Nil{}, Nil{})
  Equal.trans(Bool, El.Eval.waits(El.Eval.walk(v, Nil{}, Nil{})), El.Eval.waits(Wa.ev(w)), False{},
    Equal.cong(Maybe<Maybe<Bk.Term>>, Bool, m => El.Eval.waits(m), El.Eval.walk(v, Nil{}, Nil{}), Wa.ev(w), Wa.wp.eval(v, Nil{}, Nil{})),
    Equal.trans(Bool, El.Eval.waits(Wa.ev(w)), Ar.is_wait(w), False{}, Ki.waits.ev(w), Ki.run.waits(v, h)))

def run.df(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, h: {Nv.Term.is_fun(v) == False{} : Bool}) ->
  Ou.Fits(Nv.Out.code(Nv.Term.out(Nv.Sigs.of(ds), v, Nil{}, Some{k}, None{}, Nil{})), Nv.Book.code(ds), [K.Sh.nil{}, K.Sh.nil{}, K.Sh.nil{}]):
  run.fits(Nv.Term.out(Nv.Sigs.of(ds), v, Nil{}, Some{k}, None{}, Nil{}), Nv.Book.code(ds), Mk.ms.le(v, Nv.Sigs.of(ds), Nil{}, Some{k}, None{}, Nil{}), W.walk.k(ds, v, Nil{}, Nil{}, Nil{}, k, None{}, walk.ends(v, h), Unit{}, Unit{}))

def df.of(b: Bool, n: Maybe<&2, Nat>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, h: {Nv.Term.is_fun(v) == b : Bool},
  at: {Cd.Def.find(Nv.Book.code(ds), Cd.Def.name(Nv.Def.code.of(Nv.Sig.of(b, n), Nv.Sigs.of(ds), k, v))) == Some{Nv.Def.code.of(Nv.Sig.of(b, n), Nv.Sigs.of(ds), k, v)} : Maybe<&2, Cd.Def>}) ->
  K.Df(Nv.Def.code.of(Nv.Sig.of(b, n), Nv.Sigs.of(ds), k, v), Nv.Book.code(ds)):
  match b n:
    case True{} Some{1n+_}:
      fun.df(ds, k, v, Fun.code(ds, k, v), at)
    case True{} Some{0n}:
      fun.df(ds, k, v, Fun.code(ds, k, v), at)
    case True{} None{}:
      fun.df(ds, k, v, Fun.code(ds, k, v), at)
    case False{} _:
      run.df(ds, k, v, h)

# the name k of the book ds stands for a function, when b says that v is one
def Fn(b: Bool, -ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -v: Bk.Term) -> Data:
  match b:
    case True{}:
      Sigma<&2, &2, Cd.Code, c0 => {Cd.Def.find(Nv.Book.code(ds), k) == Some{Cd.Def.fun{k, Nv.Term.is_dead_fun(v), c0}} : Maybe<&2, Cd.Def>}>
    case False{}:
      Unit

# the same as df.of, from less: fun.df looks only at whether k stands for a function
def df.weak(b: Bool, n: Maybe<&2, Nat>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, h: {Nv.Term.is_fun(v) == b : Bool}, at: Fn(b, ds, k, v)) ->
  K.Df(Nv.Def.code.of(Nv.Sig.of(b, n), Nv.Sigs.of(ds), k, v), Nv.Book.code(ds)):
  match b n:
    case True{} Some{1n+_}:
      (+c0, e0) = at
      fun.df(ds, k, v, c0, e0)
    case True{} Some{0n}:
      (+c0, e0) = at
      fun.df(ds, k, v, c0, e0)
    case True{} None{}:
      (+c0, e0) = at
      fun.df(ds, k, v, c0, e0)
    case False{} _:
      run.df(ds, k, v, h)

def fn.pack(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +x: Cd.Def, e1: {Cd.Def.find(Nv.Book.code(ds), k) == Some{x} : Maybe<&2, Cd.Def>},
  q: Sigma<&2, &2, Cd.Code, c0 => {x == Cd.Def.fun{k, Nv.Term.is_dead_fun(v), c0} : Cd.Def}>) -> Fn(True{}, ds, k, v):
  (+c0, e3) = q
  (c0, (%e3 : {Cd.Def.find(Nv.Book.code(ds), k) == Some{_} : Maybe<&2, Cd.Def>}; e1))

def fun.of(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +c: Cd.Code,
  p: Sigma<&2, &2, Cd.Def, x => K.P2({Cd.Def.find(Nv.Book.code(ds), k) == Some{x} : Maybe<&2, Cd.Def>}, {Bw.Def.with(True{}, x) == Cd.Def.fun{k, Nv.Term.is_dead_fun(v), Cd.Code.whole(c)} : Cd.Def})>) ->
  Fn(True{}, ds, k, v):
  (+x, (e1, e2)) = p
  fn.pack(ds, k, v, x, e1, Bw.with.fun(True{}, x, k, Nv.Term.is_dead_fun(v), Cd.Code.whole(c), e2))

def fn.fun(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term,
  at: {Cd.Def.find(Bw.Defs.code(ds, True{}, Nv.Sigs.of(ds)), k) == Some{Cd.Def.fun{k, Nv.Term.is_dead_fun(v), Cd.Code.whole(Fun.code(ds, k, v))}} : Maybe<&2, Cd.Def>}) -> Fn(True{}, ds, k, v):
  +sg = Nv.Sigs.of(ds)
  +y = {Cd.Def.fun{k, Nv.Term.is_dead_fun(v), Cd.Code.whole(Fun.code(ds, k, v))} : Cd.Def}
  +e = {Equal.trans(Maybe<&2, Cd.Def>, Bw.Maybe.with(True{}, Cd.Def.find(Nv.Book.code(ds), k)), Cd.Def.find(Bw.Defs.code(ds, True{}, sg), k), Some{y},
    Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(Bw.Defs.code(ds, True{}, sg), k), Bw.Maybe.with(True{}, Cd.Def.find(Nv.Book.code(ds), k)), Bw.find.with(ds, True{}, sg, k)), at) : {Bw.Maybe.with(True{}, Cd.Def.find(Nv.Book.code(ds), k)) == Some{y} : Maybe<&2, Cd.Def>}}
  fun.of(ds, k, v, Fun.code(ds, k, v), Bw.with.some(True{}, Cd.Def.find(Nv.Book.code(ds), k), y, e))

# that, from the def of the whole program
def fn.of(b: Bool, n: Maybe<&2, Nat>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term,
  at: {Cd.Def.find(Bw.Defs.code(ds, True{}, Nv.Sigs.of(ds)), Cd.Def.name(Cd.Def.whole(Nv.Def.code.of(Nv.Sig.of(b, n), Nv.Sigs.of(ds), k, v)))) == Some{Cd.Def.whole(Nv.Def.code.of(Nv.Sig.of(b, n), Nv.Sigs.of(ds), k, v))} : Maybe<&2, Cd.Def>}) ->
  Fn(b, ds, k, v):
  match b n:
    case True{} Some{1n+_}:
      fn.fun(ds, k, v, at)
    case True{} Some{0n}:
      fn.fun(ds, k, v, at)
    case True{} None{}:
      fn.fun(ds, k, v, at)
    case False{} _:
      Unit{}

# the kinds of a def hold of its whole, in the whole program
def df.whole(+x: Cd.Def, +kd: List<&2, Cd.Def>, h: K.Df(x, kd)) -> K.Df(Cd.Def.whole(x), Cw.Defs.whole(kd)):
  match x:
    case Cd.Def.fun{_, _, +c}:
      (g, kk) = h
      (%Equal.sym(Bool, Ps.Code.gives(Cd.Code.whole(c)), Ps.Code.gives(c), Fw.gives.whole(c)) : K.False(_); g, Fw.kd.whole(c, kd, [K.Sh.list{1n}], False{}, kk))
    case Cd.Def.run{_, +c}:
      (g, kk) = h
      (%Equal.sym(Bool, Ps.Code.gives(Cd.Code.whole(c)), Ps.Code.gives(c), Fw.gives.whole(c)) : K.False(_); g, Fw.kd.whole(c, kd, [K.Sh.nil{}], False{}, kk))

def root.program(+c: Cd.Code, +kd: List<&2, Cd.Def>, +s: K.Sh, h: K.Root(c, kd, s)) -> K.Root(c, Cw.Defs.whole(kd), s):
  (g, kk) = h
  (g, Fw.kd.program(c, kd, [s], False{}, kk))

def naive.kinds(+ds: List<&2, Bk.Def>, +d: Bk.Def, at: {Cd.Def.find(Nv.Book.code(ds), Cd.Def.name(Nv.Def.code(Nv.Sigs.of(ds), d))) == Some{Nv.Def.code(Nv.Sigs.of(ds), d)} : Maybe<&2, Cd.Def>}) ->
  K.Df(Nv.Def.code(Nv.Sigs.of(ds), d), Nv.Book.code(ds)):
  match d:
    case Bk.Def{+k, _, +v, _}:
      df.of(Nv.Term.is_fun(v), Nv.Term.arity(v), ds, k, v, {==}, at)

def whole.kinds(+ds: List<&2, Bk.Def>, +d: Bk.Def,
  at: {Cd.Def.find(Bw.Defs.code(ds, True{}, Nv.Sigs.of(ds)), Cd.Def.name(Cd.Def.whole(Nv.Def.code(Nv.Sigs.of(ds), d)))) == Some{Cd.Def.whole(Nv.Def.code(Nv.Sigs.of(ds), d))} : Maybe<&2, Cd.Def>}) ->
  K.Df(Cd.Def.whole(Nv.Def.code(Nv.Sigs.of(ds), d)), Cw.Defs.whole(Nv.Book.code(ds))):
  match d:
    case Bk.Def{+k, _, +v, _}:
      +b = Nv.Term.is_fun(v)
      +n = Nv.Term.arity(v)
      df.whole(Nv.Def.code.of(Nv.Sig.of(b, n), Nv.Sigs.of(ds), k, v), Nv.Book.code(ds), df.weak(b, n, ds, k, v, {==}, fn.of(b, n, ds, k, v, at)))

def kinds.of(fd: Bool, +ds: List<&2, Bk.Def>, +d: Bk.Def,
  at: {Cd.Def.find(Bw.Defs.code(ds, fd, Nv.Sigs.of(ds)), Cd.Def.name(Bd.Def.code(fd, Nv.Sigs.of(ds), d))) == Some{Bd.Def.code(fd, Nv.Sigs.of(ds), d)} : Maybe<&2, Cd.Def>}) ->
  K.Df(Bd.Def.code(fd, Nv.Sigs.of(ds), d), Bw.Defs.code(ds, fd, Nv.Sigs.of(ds))):
  match fd:
    case False{}:
      %Equal.sym(List<&2, Cd.Def>, Bw.Defs.code(ds, False{}, Nv.Sigs.of(ds)), Nv.Book.code(ds), Bw.code.plain(ds, Nv.Sigs.of(ds))) : K.Df(Nv.Def.code(Nv.Sigs.of(ds), d), _)
      naive.kinds(ds, d, (%Bw.code.plain(ds, Nv.Sigs.of(ds)) : {Cd.Def.find(_, Cd.Def.name(Nv.Def.code(Nv.Sigs.of(ds), d))) == Some{Nv.Def.code(Nv.Sigs.of(ds), d)} : Maybe<&2, Cd.Def>}; at))
    case True{}:
      %Equal.sym(List<&2, Cd.Def>, Bw.Defs.code(ds, True{}, Nv.Sigs.of(ds)), Cw.Defs.whole(Nv.Book.code(ds)), Bw.code.whole(ds, Nv.Sigs.of(ds))) : K.Df(Cd.Def.whole(Nv.Def.code(Nv.Sigs.of(ds), d)), _)
      whole.kinds(ds, d, at)

def K.def.kinds(ds, d, at):
  kinds.of(Bw.Book.found(ds), ds, d, at)

# The start of a program
# ----------------------

def start.of(-kd: List<&2, Cd.Def>, +c: Cd.Code, h: Ou.Fits(c, kd, [K.Sh.nil{}])) -> K.Root(Cd.Code.push{Cd.Code.app{False{}, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, [Cd.Atom.loc{0n}], Cd.Code.cut{[Cd.Atom.nil{}], c}}, kd, K.Sh.term{}):
  (+gc, kc) = h
  +f = {Cd.Code.app{False{}, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}} : Cd.Code}
  ({==}, (Equal.sym(Bool, Ps.Code.gives(c), False{}, gc), (%Equal.sym(Bool, Ps.Code.gives(c), False{}, gc) : K.P3({False{} == False{} : Bool}, K.Kd(Cd.Code.cut{[Cd.Atom.nil{}], c}, kd, [K.Sh.term{}], _), K.Kd(f, kd, [K.Sh.term{}, K.Sh.first(_)], False{}));
    ({==}, (kc, ({==}, ({==}, {==})))))))

def start.naive(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> K.Root(Nv.Book.start(Nv.Sigs.of(ds), k), Nv.Book.code(ds), K.Sh.term{}):
  +o = Nv.Ref.out(k, Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)))
  start.of(Nv.Book.code(ds), Nv.Out.code(o), out.fits(o, Nv.Book.code(ds), Nil{}, None{}, Mk.le.ref(k, Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)), Nil{}), Te.ref.k(ds, k)))

def start.with(fd: Bool, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> K.Root(Nv.Book.start(Nv.Sigs.of(ds), k), Bw.Defs.code(ds, fd, Nv.Sigs.of(ds)), K.Sh.term{}):
  match fd:
    case False{}:
      %Equal.sym(List<&2, Cd.Def>, Bw.Defs.code(ds, False{}, Nv.Sigs.of(ds)), Nv.Book.code(ds), Bw.code.plain(ds, Nv.Sigs.of(ds))) : K.Root(Nv.Book.start(Nv.Sigs.of(ds), k), _, K.Sh.term{})
      start.naive(ds, k)
    case True{}:
      %Equal.sym(List<&2, Cd.Def>, Bw.Defs.code(ds, True{}, Nv.Sigs.of(ds)), Cw.Defs.whole(Nv.Book.code(ds)), Bw.code.whole(ds, Nv.Sigs.of(ds))) : K.Root(Nv.Book.start(Nv.Sigs.of(ds), k), _, K.Sh.term{})
      root.program(Nv.Book.start(Nv.Sigs.of(ds), k), Nv.Book.code(ds), K.Sh.term{}, start.naive(ds, k))

def K.start.kinds(ds, k):
  start.with(Bw.Book.found(ds), ds, k)
