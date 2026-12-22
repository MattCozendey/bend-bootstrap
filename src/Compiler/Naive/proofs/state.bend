# Naive: the states of a run, with their meaning in Eval
# =======================================================
#
# A state Cf says what runs, on which frames. kst gives the state of the
# machine, tms the term of Eval, and mw the measure.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./pick.bend as P
import ./nodes.bend as N
import ./ghost.bend as Gh
import ./weight.bend as Wt
import ./walk.bend as W
import ./arity.bend as Ar
import ./ctx.bend as Cx
import ./evn.bend as Ev
import ./pend.bend as Pd

# an argument of a call that has not run yet
type SI is Data:
  SI{q: Bk.Quan, x: Bk.Term}

# a frame; es: the environment of its term
type Fr is Data:
  # the function runs; x is its argument
  Fr.arg{q: Bk.Quan, x: Bk.Term, es: Gh.G}
  # the argument of f runs
  Fr.fun{q: Bk.Quan, f: Gh.G}
  # the only argument of the def k, of the body v, runs
  Fr.fun0{q: Bk.Quan, k: List<&2, Word(8n)>, v: Bk.Term}
  # the values x and xs are the arguments; t: they are raw
  Fr.app{t: Bool, q: Bk.Quan, x: Gh.G, xs: List<&2, Pd.AI>}
  # one of the 1n+n arguments of a call of k runs: R are those before, the last
  # one first, and rest those after
  Fr.sl{k: List<&2, Word(8n)>, v: Bk.Term, R: Gh.G, q: Bk.Quan, rest: List<&2, SI>, es: Gh.G, n: Nat}
  Fr.let{q: Bk.Quan, f: Bk.Term, es: Gh.G}
  Fr.tupb{q: Bk.Quan, b: Bk.Term, es: Gh.G}
  Fr.tupa{q: Bk.Quan, a: Gh.G}
  # the second component is raw
  Fr.rawb{q: Bk.Quan, b: Gh.G}
  Fr.rwt{P: Bk.Term, f: Bk.Term, es: Gh.G}
  Fr.minb{b: Bk.Term, es: Gh.G}
  Fr.mina{a: Gh.G}
  # the program's function runs; x is the input
  Fr.start{x: Gh.G}

type Cf is Data:
  # the term u runs
  Cf.ev{u: Bk.Term, es: Gh.G, fs: List<&2, Fr>}
  # the arguments of the spine u run, then rest
  Cf.sa{u: Bk.Term, es: Gh.G, k: List<&2, Word(8n)>, v: Bk.Term, rest: List<&2, SI>, n: Nat, fs: List<&2, Fr>}
  # the arguments R and then a are values, and rest runs next
  Cf.sp{k: List<&2, Word(8n)>, v: Bk.Term, q: Bk.Quan, a: Gh.G, R: Gh.G, rest: List<&2, SI>, es: Gh.G, n: Nat, fs: List<&2, Fr>}
  # g is the value
  Cf.ret{g: Gh.G, fs: List<&2, Fr>}
  # a raw pair runs
  Cf.tp{q: Bk.Quan, a: Gh.G, b: Gh.G, fs: List<&2, Fr>}
  # a variable that has no binder runs
  Cf.bd{i: Nat, fs: List<&2, Fr>}
  # the call of f with x
  Cf.cal{f: Gh.G, q: Bk.Quan, x: Gh.G, fs: List<&2, Fr>}

# the state that runs the raw value g
def mkraw(g: Gh.G, fs: List<&2, Fr>) -> Cf:
  match g:
    case Gh.G.thk{u, es}:
      Cf.ev{u, es, fs}
    case Gh.G.tup{q, a, b}:
      Cf.tp{q, a, b, fs}
    case Gh.G.bad{i}:
      Cf.bd{i, fs}
    case g0:
      Cf.ret{g0, fs}

# The machine
# -----------

def ac(o: Nv.Out) -> Cd.Code:
  match o:
    case Nv.Out{_, _, _, a, _}:
      a

def spn(o: Nv.Out) -> Nv.Spine:
  match o:
    case Nv.Out{_, _, _, _, p}:
      p

# the code of the term x
def xo(+sg: Nm.Trie<Nv.Sig>, x: Bk.Term, es: Gh.G) -> Nv.Out:
  Pd.OU(sg, x, es, False{}, Nil{})

# the environment list of the code o
def xe(o: Nv.Out, +vs: Cd.Val) -> Cd.Val:
  P.en1(P.pick(N.ms(o), vs))

# the code of an argument: a dead one stays raw
def xc(dead: Bool, +o: Nv.Out) -> Cd.Code:
  Nv.Code.pick(dead, Nv.Out.code(o), N.rw(o))

# the list of the values R
def lst(+sg: Nm.Trie<Nv.Sig>, R: Gh.G) -> Cd.Val:
  match R:
    case Gh.G.arg{q, a, b}:
      N.ar(Cd.Quan.is_dead(q), Gh.val(sg, a), lst(sg, b))
    case _:
      Cd.Val.nil{}

# the frame that waits for the value of f, and then runs x
def kf.x(+sg: Nm.Trie<Nv.Sig>, f: Cd.Code, dead: Bool, x: Bk.Term, +es: Gh.G) -> Cd.Frame:
  +o = xo(sg, x, es)
  Cd.Frame{Nv.Code.then(f, xc(dead, o)), xe(o, Gh.val(sg, es))}

def kf.slot(R: Gh.G, d: Bool, +sg: Nm.Trie<Nv.Sig>) -> Cd.Frame:
  match R:
    case Gh.G.arg{q, a, b}:
      Cd.Frame{Nv.Spine.next(d), P.en1(N.ar(Cd.Quan.is_dead(q), Gh.val(sg, a), lst(sg, b)))}
    case _:
      Cd.Frame{Nv.Spine.first(d), Cd.Val.nil{}}

# the frames of the arguments that have not run, and of the call
def spf(+sg: Nm.Trie<Nv.Sig>, rest: List<&2, SI>, +es: Gh.G, +k: List<&2, Word(8n)>, +n: Nat, kf: List<&2, Cd.Frame>) -> List<&2, Cd.Frame>:
  match rest:
    case Nil{}:
      Con{Cd.Frame{Nv.Spine.call(1n+n, k), Cd.Val.nil{}}, kf}
    case Con{SI{+q, x}, r}:
      Con{kf.x(sg, Nv.Spine.next(Cd.Quan.is_dead(q)), Cd.Quan.is_dead(q), x, es), spf(sg, r, es, k, n, kf)}

def kfr(+sg: Nm.Trie<Nv.Sig>, f: Fr, kf: List<&2, Cd.Frame>) -> List<&2, Cd.Frame>:
  match f:
    case Fr.arg{+q, x, es}:
      Con{kf.x(sg, Cd.Code.app{Cd.Quan.is_dead(q), Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, Cd.Quan.is_dead(q), x, es), kf}
    case Fr.fun{q, f0}:
      Con{Cd.Frame{Cd.Code.app{Cd.Quan.is_dead(q), Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, P.en1(Gh.val(sg, f0))}, kf}
    case Fr.fun0{q, k, _}:
      Con{Cd.Frame{Cd.Code.app{Cd.Quan.is_dead(q), Cd.Atom.glo{k}, Cd.Atom.loc{0n}}, Cd.Val.nil{}}, kf}
    case Fr.app{t, q, x, xs}:
      Con{Cd.Frame{Cd.Code.apply{t, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, P.en1(N.ar(Cd.Quan.is_dead(q), Gh.val(sg, x), Pd.plx(sg, xs)))}, kf}
    case Fr.sl{k, _, R, q, rest, es, n}:
      Con{kf.slot(R, Cd.Quan.is_dead(q), sg), spf(sg, rest, es, k, n, kf)}
    case Fr.let{+q, f0, +es}:
      +o = Nv.Term.out(sg, f0, Con{Cd.Quan.is_dead(q), Gh.tns(es)}, False{}, None{}, Nil{})
      Con{Cd.Frame{Nv.Lam.bind(q, N.ms(o), Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), Nv.Out.code(o)), P.en1(P.pick(Nv.Mask.tail(N.ms(o)), Gh.val(sg, es)))}, kf}
    case Fr.tupb{q, b, es}:
      Con{kf.x(sg, Cd.Code.pair_b(q), False{}, b, es), kf}
    case Fr.tupa{q, a}:
      Con{Cd.Frame{Cd.Code.pair_b(q), P.en1(Gh.val(sg, a))}, kf}
    case Fr.rawb{q, b}:
      Con{Cd.Frame{Cd.Code.pair_a(q), P.en1(Gh.val(sg, b))}, kf}
    case Fr.rwt{_, f0, +es}:
      +o = xo(sg, f0, es)
      Con{Cd.Frame{Cd.Code.rfl{Cd.Atom.loc{1n}, Cd.Code.cut{[Nv.Atom.e()], Nv.Out.code(o)}}, xe(o, Gh.val(sg, es))}, kf}
    case Fr.minb{b, es}:
      Con{kf.x(sg, Cd.Code.min{Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, False{}, b, es), kf}
    case Fr.mina{a}:
      Con{Cd.Frame{Cd.Code.min{Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, P.en1(Gh.val(sg, a))}, kf}
    case Fr.start{x}:
      Con{Cd.Frame{Cd.Code.app{False{}, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, P.en1(Gh.val(sg, x))}, kf}

# the machine's frames; kf: those below
def kfs(+sg: Nm.Trie<Nv.Sig>, fs: List<&2, Fr>, kf: List<&2, Cd.Frame>) -> List<&2, Cd.Frame>:
  match fs:
    case Nil{}:
      kf
    case Con{f, rest}:
      kfr(sg, f, kfs(sg, rest, kf))

def kst(+sg: Nm.Trie<Nv.Sig>, s: Cf, kf: List<&2, Cd.Frame>) -> Cd.Step:
  match s:
    case Cf.ev{u, es, fs}:
      Pd.stE(sg, u, es, False{}, kfs(sg, fs, kf))
    case Cf.sa{u, +es, k, _, rest, n, fs}:
      +o = xo(sg, u, es)
      N.St(ac(o), xe(o, Gh.val(sg, es)), spf(sg, rest, es, k, n, kfs(sg, fs, kf)))
    case Cf.sp{k, _, q, a, R, rest, es, n, fs}:
      Cd.Step.ret(N.ar(Cd.Quan.is_dead(q), Gh.val(sg, a), lst(sg, R)), spf(sg, rest, es, k, n, kfs(sg, fs, kf)))
    case Cf.ret{g, fs}:
      Cd.Step.ret(Gh.val(sg, g), kfs(sg, fs, kf))
    case Cf.tp{q, a, b, fs}:
      Cd.Step.eval(Cd.Val.tup{q, Gh.val(sg, a), Gh.val(sg, b)}, kfs(sg, fs, kf))
    case Cf.bd{_, fs}:
      N.St(Cd.Code.stuck{}, Cd.Val.nil{}, kfs(sg, fs, kf))
    case Cf.cal{f, q, x, fs}:
      Cd.Step.app(Cd.Quan.is_dead(q), Gh.val(sg, f), Gh.val(sg, x), kfs(sg, fs, kf))

# Eval
# ----

def agS(rest: List<&2, SI>, +e: List<&2, Bk.Term>) -> List<&2, El.Arg>:
  match rest:
    case Nil{}:
      Nil{}
    case Con{SI{q, x}, r}:
      Con{El.Arg{q, El.Term.subst(x, e, 0n)}, agS(r, e)}

def cxf(f: Fr, cs: List<&2, Cx.C>) -> List<&2, Cx.C>:
  match f:
    case Fr.arg{q, x, es}:
      Con{Cx.C.arg{q, El.Term.subst(x, Gh.te(es), 0n)}, cs}
    case Fr.fun{q, f0}:
      Con{Cx.C.fun{q, Gh.tm(f0)}, cs}
    case Fr.fun0{q, k, _}:
      Con{Cx.C.fun{q, Bk.Term.Ref{k}}, cs}
    case Fr.app{_, q, x, xs}:
      Con{Cx.C.args{Con{El.Arg{q, Gh.tm(x)}, Pd.agx(xs)}}, cs}
    case Fr.sl{k, _, R, q, rest, es, _}:
      Con{Cx.C.fun{q, Gh.rt(Gh.xa(R), k)}, Con{Cx.C.args{agS(rest, Gh.te(es))}, cs}}
    case Fr.let{q, f0, es}:
      Con{Cx.C.let{q, El.Term.subst(f0, Gh.te(es), 1n)}, cs}
    case Fr.tupb{q, b, es}:
      Con{Cx.C.tupb{q, El.Term.subst(b, Gh.te(es), 0n)}, cs}
    case Fr.tupa{q, a}:
      Con{Cx.C.tupa{q, Gh.tm(a)}, cs}
    case Fr.rawb{q, b}:
      Con{Cx.C.tupb{q, Gh.tm(b)}, cs}
    case Fr.rwt{P0, f0, +es}:
      Con{Cx.C.rwt{El.Term.subst(P0, Gh.te(es), 2n), El.Term.subst(f0, Gh.te(es), 0n)}, cs}
    case Fr.minb{b, es}:
      Con{Cx.C.minb{El.Term.subst(b, Gh.te(es), 0n)}, cs}
    case Fr.mina{a}:
      Con{Cx.C.mina{Gh.tm(a)}, cs}
    case Fr.start{x}:
      Con{Cx.C.arg{Bk.Quan.Q1{}, Gh.tm(x)}, cs}

def cx(fs: List<&2, Fr>) -> List<&2, Cx.C>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{f, rest}:
      cxf(f, cx(rest))

def tms(s: Cf) -> Bk.Term:
  match s:
    case Cf.ev{u, es, fs}:
      Cx.plugs(cx(fs), El.Term.subst(u, Gh.te(es), 0n))
    case Cf.sa{u, +es, _, _, rest, _, fs}:
      Cx.plugs(cx(fs), El.Term.spine(agS(rest, Gh.te(es)), El.Term.subst(u, Gh.te(es), 0n)))
    case Cf.sp{k, _, q, a, R, rest, es, _, fs}:
      Cx.plugs(cx(fs), El.Term.spine(agS(rest, Gh.te(es)), Bk.Term.App{q, Gh.rt(Gh.xa(R), k), Gh.tm(a)}))
    case Cf.ret{g, fs}:
      Cx.plugs(cx(fs), Gh.tm(g))
    case Cf.tp{q, a, b, fs}:
      Cx.plugs(cx(fs), Bk.Term.Tup{q, Gh.tm(a), Gh.tm(b)})
    case Cf.bd{i, fs}:
      Cx.plugs(cx(fs), Bk.Term.Var{i})
    case Cf.cal{f, q, x, fs}:
      Cx.plugs(cx(fs), Bk.Term.App{q, Gh.tm(f), Gh.tm(x)})

# Calls that Eval does not get to
# -------------------------------
#
# The machine runs all arguments of a call, also when no walk exists for the
# first ones, where Eval is stuck. al: this is not so.

# the walk of v waits after the arguments R
def isw(v: Bk.Term, R: Gh.G) -> Bool:
  Ar.is_wait(W.WP(v, Nil{}, Gh.rapp(Gh.xa(R), Nil{})))

def alf(f: Fr, b: Bool) -> Bool:
  match f:
    case Fr.sl{_, v, R, _, _, _, _}:
      b && isw(v, R)
    case _:
      b

def al(fs: List<&2, Fr>) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{f, rest}:
      alf(f, al(rest))

def als(s: Cf) -> Bool:
  match s:
    case Cf.ev{_, _, fs}:
      al(fs)
    case Cf.sa{_, _, _, _, _, _, fs}:
      al(fs)
    case Cf.sp{_, _, _, _, _, _, _, _, fs}:
      al(fs)
    case Cf.ret{_, fs}:
      al(fs)
    case Cf.tp{_, _, _, fs}:
      al(fs)
    case Cf.bd{_, fs}:
      al(fs)
    case Cf.cal{_, _, _, fs}:
      al(fs)

# The measure
# -----------

def lw(R: Gh.G) -> Nat:
  match R:
    case Gh.G.arg{_, _, b}:
      3n+lw(b)
    case _:
      0n

def spw(rest: List<&2, SI>, +ws: List<&2, Nat>, a: Nat) -> Nat:
  match rest:
    case Nil{}:
      a
    case Con{SI{q, x}, r}:
      +b = spw(r, ws, a)
      Wt.ifw(Cd.Quan.is_dead(q), 4n+b, 2n+Wt.uw(x, ws, 3n+b))

# arguments that are not raw
def wN(xs: List<&2, Pd.AI>, a: Nat) -> Nat:
  match xs:
    case Nil{}:
      a
    case Con{_, rest}:
      3n+wN(rest, a)

def aw(t: Bool, xs: List<&2, Pd.AI>, a: Nat) -> Nat:
  match t:
    case True{}:
      Pd.wX(xs, a)
    case False{}:
      wN(xs, a)

def fwf(f: Fr, +a: Nat) -> Nat:
  match f:
    case Fr.arg{q, x, es}:
      Wt.ifw(Cd.Quan.is_dead(q), 2n+a, 1n+Wt.uw(x, Wt.gws(es), 2n+a))
    case Fr.fun{_, _}:
      2n+a
    case Fr.fun0{_, _, _}:
      2n+a
    case Fr.app{+t, q, x, xs}:
      aw(t, Con{Pd.AI{t, q, x}, xs}, a)
    case Fr.sl{_, _, R, _, rest, es, _}:
      1n+Nat.add(lw(R), 3n+spw(rest, Wt.gws(es), a))
    case Fr.let{_, _, _}:
      a
    case Fr.tupb{_, b, es}:
      1n+Wt.uw(b, Wt.gws(es), 1n+a)
    case Fr.tupa{_, _}:
      1n+a
    case Fr.rawb{_, b}:
      2n+Nat.add(Wt.gw(b), a)
    case Fr.rwt{_, _, _}:
      a
    case Fr.minb{b, es}:
      1n+Wt.uw(b, Wt.gws(es), a)
    case Fr.mina{_}:
      a
    case Fr.start{_}:
      2n+a

def fw(fs: List<&2, Fr>) -> Nat:
  match fs:
    case Nil{}:
      0n
    case Con{f, rest}:
      fwf(f, fw(rest))

def mw(s: Cf) -> Nat:
  match s:
    case Cf.ev{u, es, fs}:
      Wt.uw(u, Wt.gws(es), fw(fs))
    case Cf.sa{u, +es, _, _, rest, _, fs}:
      Wt.uw(u, Wt.gws(es), spw(rest, Wt.gws(es), fw(fs)))
    case Cf.sp{_, _, _, _, R, rest, es, _, fs}:
      3n+Nat.add(lw(R), spw(rest, Wt.gws(es), fw(fs)))
    case Cf.ret{_, fs}:
      fw(fs)
    case Cf.tp{_, a, b, fs}:
      Nat.add(3n+Nat.add(Wt.gw(a), Wt.gw(b)), fw(fs))
    case Cf.bd{_, fs}:
      fw(fs)
    case Cf.cal{_, _, _, fs}:
      1n+fw(fs)

# Invariants
# ----------

# v is the body of the def k, a function
def DefOk(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -v: Bk.Term) -> Data:
  K.P2({Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, {El.Term.takes(v) == True{} : Bool})

def rln(R: Gh.G) -> Nat:
  match R:
    case Gh.G.arg{_, _, b}:
      1n+rln(b)
    case _:
      0n

def sln(rest: List<&2, SI>) -> Nat:
  match rest:
    case Nil{}:
      0n
    case Con{_, r}:
      1n+sln(r)

# i arguments, one more, and rest are the 1n+n arguments of a call of a def of
# the body v, which takes more than n
def CntOk(-i: Nat, -rest: List<&2, SI>, -n: Nat, -v: Bk.Term) -> Data:
  K.P2({Nat.add(i, sln(rest)) == n : Nat}, {Ar.few(Nv.Term.arity(v), n) == True{} : Bool})

def AOk(xs: List<&2, Pd.AI>, +t: Bool, -ds: List<&2, Bk.Def>) -> Data:
  match xs:
    case Nil{}:
      Gh.Tt()
    case Con{Pd.AI{_, q, x}, rest}:
      K.P2(Pd.IOk(True{}, t, q, x, ds), AOk(rest, t, ds))

def FrOk(f: Fr, -ds: List<&2, Bk.Def>) -> Data:
  match f:
    case Fr.arg{_, _, es}:
      Gh.wf(es, ds)
    case Fr.fun{q, +f0}:
      K.P2({Cd.Quan.is_dead(q) == False{} : Bool}, K.P2({Gh.full(f0) == True{} : Bool}, Gh.wf(f0, ds)))
    case Fr.fun0{q, k, v}:
      K.P2({Cd.Quan.is_dead(q) == False{} : Bool}, DefOk(ds, k, v))
    case Fr.app{+t, q, x, xs}:
      AOk(Con{Pd.AI{t, q, x}, xs}, t, ds)
    case Fr.sl{k, +v, +R, q, rest, es, n}:
      K.P2({Cd.Quan.is_dead(q) == False{} : Bool}, K.P2(DefOk(ds, k, v), K.P2(Gh.wf(R, ds), K.P2(Gh.wf(es, ds), CntOk(rln(R), rest, n, v)))))
    case Fr.let{q, _, es}:
      K.P2({Cd.Quan.is_dead(q) == False{} : Bool}, Gh.wf(es, ds))
    case Fr.tupb{q, _, es}:
      K.P2({Cd.Quan.is_dead(q) == False{} : Bool}, Gh.wf(es, ds))
    case Fr.tupa{q, +a}:
      K.P2({Bool.or(Cd.Quan.is_dead(q), Gh.full(a)) == True{} : Bool}, Gh.wf(a, ds))
    case Fr.rawb{q, b}:
      K.P2({Cd.Quan.is_dead(q) == False{} : Bool}, Gh.wf(b, ds))
    case Fr.rwt{_, _, es}:
      Gh.wf(es, ds)
    case Fr.minb{_, es}:
      Gh.wf(es, ds)
    case Fr.mina{+a}:
      K.P2({Gh.full(a) == True{} : Bool}, Gh.wf(a, ds))
    case Fr.start{+x}:
      K.P2({Gh.full(x) == True{} : Bool}, Gh.wf(x, ds))

def FsOk(fs: List<&2, Fr>, -ds: List<&2, Bk.Def>) -> Data:
  match fs:
    case Nil{}:
      Gh.Tt()
    case Con{f, rest}:
      K.P2(FrOk(f, ds), FsOk(rest, ds))

# u is the call of k with 1n+i arguments, in code that runs them first
def SaOk(-sg: Nm.Trie<Nv.Sig>, -u: Bk.Term, -es: Gh.G, -k: List<&2, Word(8n)>, -i: Nat) -> Data:
  Sigma<&2, &2, Nat, r => {spn(xo(sg, u, es)) == Nv.Spine.of{k, 1n+i, r} : Nv.Spine}>

def Ok(s: Cf, -ds: List<&2, Bk.Def>) -> Data:
  match s:
    case Cf.ev{_, es, fs}:
      K.P2(Gh.wf(es, ds), FsOk(fs, ds))
    case Cf.sa{u, +es, +k, +v, rest, n, fs}:
      K.P2(DefOk(ds, k, v), K.P2(Gh.wf(es, ds), K.P2(FsOk(fs, ds), Sigma<&2, &2, Nat, i => K.P2(SaOk(Nv.Sigs.of(ds), u, es, k, i), CntOk(i, rest, n, v))>)))
    case Cf.sp{k, +v, q, +a, +R, rest, es, n, fs}:
      K.P2(DefOk(ds, k, v), K.P2(Gh.wf(Gh.G.arg{q, a, R}, ds), K.P2(Gh.wf(es, ds), K.P2(FsOk(fs, ds), CntOk(rln(R), rest, n, v)))))
    case Cf.ret{+g, fs}:
      K.P2({Gh.full(g) == True{} : Bool}, K.P2(Gh.wf(g, ds), FsOk(fs, ds)))
    case Cf.tp{_, a, b, fs}:
      K.P2(Gh.wf(a, ds), K.P2(Gh.wf(b, ds), FsOk(fs, ds)))
    case Cf.bd{_, fs}:
      FsOk(fs, ds)
    case Cf.cal{+f, q, +x, fs}:
      K.P2({Gh.full(f) == True{} : Bool}, K.P2(Gh.wf(f, ds), K.P2({Bool.or(Cd.Quan.is_dead(q), Gh.full(x)) == True{} : Bool}, K.P2(Gh.wf(x, ds), FsOk(fs, ds)))))

# Moves
# -----

# Eval, from the term t of the measure w to the term u of the measure x; a, b:
# it gets to t, and to u
def Rv(a: Bool, b: Bool, -ds: List<&2, Bk.Def>, -t: Bk.Term, -w: Nat, -u: Bk.Term, -x: Nat) -> Data:
  match a b:
    case True{} True{}:
      Cx.Pg<ds, t, w, u, x>
    case True{} False{}:
      Ev.Stk(ds, t)
    case False{} True{}:
      Ev.Stk(ds, u)
    case False{} False{}:
      Gh.Tt()

# s is a value, with no frame
def isfin(s: Cf) -> Bool:
  match s:
    case Cf.ret{_, Nil{}}:
      True{}
    case _:
      False{}

# what the state s does next
type Res<-ds: List<&2, Bk.Def>, -kf: List<&2, Cd.Frame>, -s: Cf> is Data:
  Res.go{s2: Cf, nf: {isfin(s) == False{} : Bool}, ok: Ok(s2, ds), k: K.KR1(Nv.Book.code(ds), kst(Nv.Sigs.of(ds), s, kf), kst(Nv.Sigs.of(ds), s2, kf)), r: Rv(als(s), als(s2), ds, tms(s), mw(s), tms(s2), mw(s2))}
  Res.stuck{k: K.KR(Nv.Book.code(ds), kst(Nv.Sigs.of(ds), s, kf), Cd.Step.stuck{}), r: Gh.Imp(als(s), Ev.Stk(ds, tms(s)))}
  # it is a value, with no frame
  Res.fin{g: Gh.G, hf: {Gh.full(g) == True{} : Bool}, hw: Gh.wf(g, ds), e: {s == Cf.ret{g, Nil{}} : Cf}}
