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
import ../../../Shared/proofs/kit.bend as K1
import ../../Naive/proofs/terms.bend as Te2

# The body of a def
# -----------------
#
# It has no variable that comes from outside, so its environment list is empty.

def nil.le(s: List<&2, Bool>, h: K1.Yes(Mk.le(s, Nil{}))) -> {s == Nil{} : List<&2, Bool>}:
  match s:
    case Nil{}:
      {==}
    case Con{_, _}:
      K1.ff({s == Nil{} : List<&2, Bool>}, h)

def out.fits(o: Nv.Out, -kd: List<&2, Cd.Def>, -ps: List<&2, Nv.Pend>, -me: Maybe<&2, List<&2, Word(8n)>>, l: K1.Yes(Mk.le(No.ms(o), Nil{})), h: Ou.OutK(o, kd, ps, me)) -> Ou.Fits(Nv.Out.code(o), kd, C.Env(Nil{}, ps, me)):
  match o:
    case Nv.Out{+s, +c, _, _, _}:
      (_, (k, _)) = h
      %nil.le(s, l) : Ou.Fits(c, kd, C.Env(_, ps, me))
      k

# Functions
# ---------

def Fun.code(ds: List<&2, Bk.Def>, k: List<&2, Word(8n)>, v: Bk.Term) -> Cd.Code:
  Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.loc{0n}, Cd.Atom.loc{0n}], Nv.Out.code(Nv.Term.out(Nv.Sigs.of(ds), v, Nil{}, Some{k}, None{}, [Nv.Pend.arg{False{}}]))}

def fun.df(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, -c: Cd.Code, at: {Te2.find.code(ds, k) == Some{Cd.Def.fun{k, Nv.Term.is_dead_fun(v), c}} : Maybe<&2, Cd.Def>}) ->
  Ou.Fits(Nv.Out.code(Nv.Term.out(Nv.Sigs.of(ds), v, Nil{}, Some{k}, None{}, [Nv.Pend.arg{False{}}])), Nv.Book.code(ds), [K.Sh.nil{}, K.Sh.list{1n}, K.Sh.list{1n}]):
  +ps = {[Nv.Pend.arg{False{}}] : List<&2, Nv.Pend>}
  +f = {Equal.cong(Maybe<&2, Cd.Def>, Bool, d => K.Def.is_fun(d), Te2.find.code(ds, k), Some{Cd.Def.fun{k, Nv.Term.is_dead_fun(v), c}}, at) : K1.Yes(K.Def.is_fun(Te2.find.code(ds, k)))}
  out.fits(Nv.Term.out(Nv.Sigs.of(ds), v, Nil{}, Some{k}, None{}, ps), Nv.Book.code(ds), ps, Some{k}, Mk.ms.le(v, Nv.Sigs.of(ds), Nil{}, Some{k}, None{}, ps), T.out.k(ds, v, Nil{}, Some{k}, None{}, ps, f, Unit{}))

def run.df(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, h: K1.No(Nv.Term.is_fun(v))) ->
  Ou.Fits(Nv.Out.code(Nv.Term.out(Nv.Sigs.of(ds), v, Nil{}, Some{k}, None{}, Nil{})), Nv.Book.code(ds), [K.Sh.nil{}, K.Sh.nil{}, K.Sh.nil{}]):
  -t1 = El.Eval.waits(El.Eval.walk(v, Nil{}, Nil{}))
  {\{Nv.Out: s => c => _ => _ => _ => l2 => h2 => (%nil.le(s, l2) : Ou.Fits(c, Nv.Book.code(ds), [Kn.Fs(M.count(_)), K.Sh.nil{}, K.Sh.nil{}]); h2); \{}} : @o2: Nv.Out -> @l2: K1.Yes(Mk.le(No.ms(o2), Nil{})) -> @h2: W.RunK(o2, Nv.Book.code(ds), Nil{}) -> Ou.Fits(Nv.Out.code(o2), Nv.Book.code(ds), [K.Sh.nil{}, K.Sh.nil{}, K.Sh.nil{}])}(Nv.Term.out(Nv.Sigs.of(ds), v, Nil{}, Some{k}, None{}, Nil{}), Mk.ms.le(v, Nv.Sigs.of(ds), Nil{}, Some{k}, None{}, Nil{}), W.walk.k(ds, v, Nil{}, Nil{}, Nil{}, k, None{}, (+w = Wa.WP(v, Nil{}, Nil{}); (%Ki.run.waits(v, h) : {t1 == _ : Bool}; %Ki.waits.ev(w) : {t1 == _ : Bool}; %Wa.wp.eval(v, Nil{}, Nil{}) : {t1 == El.Eval.waits(_) : Bool}; {==})), Unit{}, Unit{}))

# the name k of the book ds stands for a function, when b says that v is one
def Fn(b: Bool, -ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -v: Bk.Term) -> Data:
  match b:
    case True{}:
      Sigma<&2, &2, Cd.Code, c0 => {Te2.find.code(ds, k) == Some{Cd.Def.fun{k, Nv.Term.is_dead_fun(v), c0}} : Maybe<&2, Cd.Def>}>
    case False{}:
      Unit

def fn.fun(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term,
  at: {Cd.Def.find(Bw.Defs.code(ds, True{}, Nv.Sigs.of(ds)), k) == Some{Cd.Def.fun{k, Nv.Term.is_dead_fun(v), Cd.Code.whole(Fun.code(ds, k, v))}} : Maybe<&2, Cd.Def>}) -> Fn(True{}, ds, k, v):
  +t3 = Nv.Term.is_dead_fun(v)
  +t2 = Cd.Code.whole(Fun.code(ds, k, v))
  +t1 = Te2.find.code(ds, k)
  -t4 = Bw.Maybe.with(True{}, t1)
  +sg = Nv.Sigs.of(ds)
  -t5 = Cd.Def.find(Bw.Defs.code(ds, True{}, sg), k)
  +y = {Cd.Def.fun{k, t3, t2} : Cd.Def}
  +e = {Equal.trans(Maybe<&2, Cd.Def>, t4, t5, Some{y},
    Equal.sym(Maybe<&2, Cd.Def>, t5, t4, Bw.find.with(ds, True{}, sg, k)), at) : {t4 == Some{y} : Maybe<&2, Cd.Def>}}
  {\{Tuple: +x => \{Tuple: e1 => e2 => {\{Tuple: c0 => e3 => (c0, (%e3 : {t1 == Some{_} : Maybe<&2, Cd.Def>}; e1)); \{}} : @q2: Sigma<&2, &2, Cd.Code, c02 => {x == Cd.Def.fun{k, t3, c02} : Cd.Def}> -> Fn(True{}, ds, k, v)}(Bw.with.fun(True{}, x, k, t3, t2, e2)); \{}}; \{}} : @p2: Sigma<&2, &2, Cd.Def, x2 => K1.P2({t1 == Some{x2} : Maybe<&2, Cd.Def>}, {Bw.Def.with(True{}, x2) == Cd.Def.fun{k, t3, t2} : Cd.Def})> -> Fn(True{}, ds, k, v)}(Bw.with.some(True{}, t1, y, e))

def root.program(+c: Cd.Code, +kd: List<&2, Cd.Def>, +s: K.Sh, h: K.Root(c, kd, s)) -> K.Root(c, Cw.Defs.whole(kd), s):
  (g, kk) = h
  (g, Fw.kd.program(c, kd, [s], False{}, kk))

def kinds.of(fd: Bool, +ds: List<&2, Bk.Def>, +d: Bk.Def,
  at: {Cd.Def.find(Bw.code.of(ds, fd), Cd.Def.name(Bd.Def.code(fd, Nv.Sigs.of(ds), d))) == Some{Bd.Def.code(fd, Nv.Sigs.of(ds), d)} : Maybe<&2, Cd.Def>}) ->
  K.Df(Bd.Def.code(fd, Nv.Sigs.of(ds), d), Bw.code.of(ds, fd)):
  match fd:
    case False{}:
      -t2 = Nv.Book.code(ds)
      +t1 = Nv.Sigs.of(ds)
      %Equal.sym(List<&2, Cd.Def>, Bw.code.of(ds, fd), t2, Bw.code.plain(ds, t1)) : K.Df(Nv.Def.code(t1, d), _)
      {\{Bk.Def: +k => _ => +v => _ => at3 => {\{True: \{Some: \{Succ: _ => h2 => at2 => fun.df(ds, k, v, Fun.code(ds, k, v), at2); \{Zero: h2 => at2 => fun.df(ds, k, v, Fun.code(ds, k, v), at2); \{}}}; \{None: h2 => at2 => fun.df(ds, k, v, Fun.code(ds, k, v), at2); \{}}}; \{False: _ => h2 => at2 => run.df(ds, k, v, h2); \{}}} : @b2: Bool -> @n2: Maybe<&2, Nat> -> @h2: {Nv.Term.is_fun(v) == b2 : Bool} -> @at2: {Cd.Def.find(t2, Cd.Def.name(Nv.Def.code.of(Nv.Sig.of(b2, n2), t1, k, v))) == Some{Nv.Def.code.of(Nv.Sig.of(b2, n2), t1, k, v)} : Maybe<&2, Cd.Def>} -> K.Df(Nv.Def.code.of(Nv.Sig.of(b2, n2), t1, k, v), t2)}(Nv.Term.is_fun(v), Nv.Term.arity(v), {==}, at3); \{}} : @+d2: Bk.Def -> @at3: {Cd.Def.find(t2, Cd.Def.name(Nv.Def.code(t1, d2))) == Some{Nv.Def.code(t1, d2)} : Maybe<&2, Cd.Def>} -> K.Df(Nv.Def.code(t1, d2), t2)}(d, (%Bw.code.plain(ds, t1) : {Cd.Def.find(_, Cd.Def.name(Nv.Def.code(t1, d))) == Some{Nv.Def.code(t1, d)} : Maybe<&2, Cd.Def>}; at))
    case True{}:
      +t4 = Nv.Book.code(ds)
      +t3 = Nv.Sigs.of(ds)
      %Equal.sym(List<&2, Cd.Def>, Bw.code.of(ds, fd), Cw.whole.code(ds), Bw.code.whole(ds, t3)) : K.Df(Cd.Def.whole(Nv.Def.code(t3, d)), _)
      {\{Bk.Def: +k2 => _ => +v2 => _ => at4 => (+b = Nv.Term.is_fun(v2); +n = Nv.Term.arity(v2); {\{Cd.Def.fun: _ => _ => +c => \{Tuple: g => kk => (%Equal.sym(Bool, Ps.gives.whole(c), Ps.Code.gives(c), Fw.gives.whole(c)) : K1.No(_); g, Fw.kd.whole(c, t4, [K.Sh.list{1n}], False{}, kk)); \{}}; \{Cd.Def.run: _ => +c => \{Tuple: g => kk => (%Equal.sym(Bool, Ps.gives.whole(c), Ps.Code.gives(c), Fw.gives.whole(c)) : K1.No(_); g, Fw.kd.whole(c, t4, [K.Sh.nil{}], False{}, kk)); \{}}; \{}}} : @+x2: Cd.Def -> @h3: K.Df(x2, t4) -> K.Df(Cd.Def.whole(x2), Cw.whole.code(ds))}(Nv.Def.code.of(Nv.Sig.of(b, n), t3, k2, v2), {\{True: \{Some: \{Succ: _ => h22 => \{Tuple: c0 => e0 => fun.df(ds, k2, v2, c0, e0); \{}}; \{Zero: h22 => \{Tuple: c0 => e0 => fun.df(ds, k2, v2, c0, e0); \{}}; \{}}}; \{None: h22 => \{Tuple: c0 => e0 => fun.df(ds, k2, v2, c0, e0); \{}}; \{}}}; \{False: _ => h22 => at22 => run.df(ds, k2, v2, h22); \{}}} : @b22: Bool -> @n22: Maybe<&2, Nat> -> @h22: {Nv.Term.is_fun(v2) == b22 : Bool} -> @at22: Fn(b22, ds, k2, v2) -> K.Df(Nv.Def.code.of(Nv.Sig.of(b22, n22), t3, k2, v2), t4)}(b, n, {==}, {\{True: \{Some: \{Succ: _ => at32 => fn.fun(ds, k2, v2, at32); \{Zero: at32 => fn.fun(ds, k2, v2, at32); \{}}}; \{None: at32 => fn.fun(ds, k2, v2, at32); \{}}}; \{False: _ => at32 => Unit{}; \{}}} : @b3: Bool -> @n3: Maybe<&2, Nat> -> @at32: {Cd.Def.find(Bw.Defs.code(ds, True{}, t3), Cd.Def.name(Cd.Def.whole(Nv.Def.code.of(Nv.Sig.of(b3, n3), t3, k2, v2)))) == Some{Cd.Def.whole(Nv.Def.code.of(Nv.Sig.of(b3, n3), t3, k2, v2))} : Maybe<&2, Cd.Def>} -> Fn(b3, ds, k2, v2)}(b, n, at4)))); \{}} : @+d3: Bk.Def -> @at4: {Cd.Def.find(Bw.Defs.code(ds, True{}, t3), Cd.Def.name(Cd.Def.whole(Nv.Def.code(t3, d3)))) == Some{Cd.Def.whole(Nv.Def.code(t3, d3))} : Maybe<&2, Cd.Def>} -> K.Df(Cd.Def.whole(Nv.Def.code(t3, d3)), Cw.whole.code(ds))}(d, at)

def K.def.kinds(ds, d, at):
  kinds.of(Bw.Book.found(ds), ds, d, at)

def start.naive(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> K.Root(Nv.Book.start(Nv.Sigs.of(ds), k), Nv.Book.code(ds), K.Sh.term{}):
  +t2: Cd.Code = Cd.Code.app{False{}, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}
  -t1 = Nv.Book.code(ds)
  +o = Nv.Ref.out(k, Te2.get.of(k, ds))
  {\{Tuple: gc => kc => (+f = {t2 : Cd.Code}; ({==}, (%Equal.sym(Bool, Ps.Code.gives(Nv.Out.code(o)), False{}, gc) : K1.P3(K1.No(False{}), K.Kd(Cd.Code.cut{[Cd.Atom.nil{}], Nv.Out.code(o)}, t1, [K.Sh.term{}], _), K.Kd(f, t1, [K.Sh.term{}, K.Sh.first(_)], False{})); ({==}, (kc, ({==}, ({==}, {==}))))))); \{}} : @h2: Ou.Fits(Nv.Out.code(o), t1, [K.Sh.nil{}]) -> K.Root(Cd.Code.push{t2, [Cd.Atom.loc{0n}], Cd.Code.cut{[Cd.Atom.nil{}], Nv.Out.code(o)}}, t1, K.Sh.term{})}(out.fits(o, t1, Nil{}, None{}, Mk.le.ref(k, Te2.get.of(k, ds), Nil{}), Te.ref.k(ds, k)))

def start.with(fd: Bool, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> K.Root(Nv.Book.start(Nv.Sigs.of(ds), k), Bw.code.of(ds, fd), K.Sh.term{}):
  match fd:
    case False{}:
      %Equal.sym(List<&2, Cd.Def>, Bw.code.of(ds, fd), Nv.Book.code(ds), Bw.code.plain(ds, Nv.Sigs.of(ds))) : K.Root(Nv.Book.start(Nv.Sigs.of(ds), k), _, K.Sh.term{})
      start.naive(ds, k)
    case True{}:
      %Equal.sym(List<&2, Cd.Def>, Bw.code.of(ds, fd), Cw.whole.code(ds), Bw.code.whole(ds, Nv.Sigs.of(ds))) : K.Root(Nv.Book.start(Nv.Sigs.of(ds), k), _, K.Sh.term{})
      root.program(Nv.Book.start(Nv.Sigs.of(ds), k), Nv.Book.code(ds), K.Sh.term{}, start.naive(ds, k))

def K.start.kinds(ds, k):
  start.with(Bw.Book.found(ds), ds, k)
