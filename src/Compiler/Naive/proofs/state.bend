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
import ../../Code/spec.bend as Ks
import ../impl.bend as Nv
import ../spec.bend as Sp
import ./kit.bend as K
import ./calm.bend as Ca
import ./size.bend as Sz
import ./peak.bend as Pk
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
  # one of the arguments of a call of k runs: R are those before, the last one
  # first, and rest those after
  Fr.sl{k: List<&2, Word(8n)>, v: Bk.Term, R: Gh.G, q: Bk.Quan, rest: List<&2, SI>, es: Gh.G}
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
  Cf.sa{u: Bk.Term, es: Gh.G, k: List<&2, Word(8n)>, v: Bk.Term, rest: List<&2, SI>, fs: List<&2, Fr>}
  # the arguments R and then a are values, and rest runs next
  Cf.sp{k: List<&2, Word(8n)>, v: Bk.Term, q: Bk.Quan, a: Gh.G, R: Gh.G, rest: List<&2, SI>, es: Gh.G, fs: List<&2, Fr>}
  # g is the value
  Cf.ret{g: Gh.G, fs: List<&2, Fr>}
  # a raw pair runs
  Cf.tp{q: Bk.Quan, a: Gh.G, b: Gh.G, fs: List<&2, Fr>}
  # a variable that has no binder runs
  Cf.bd{i: Nat, fs: List<&2, Fr>}
  # the call of f with x
  Cf.cal{f: Gh.G, q: Bk.Quan, x: Gh.G, fs: List<&2, Fr>}
  # the call of the def k, of the body v, with the arguments R and then a. A run
  # that starts in the middle can start here
  Cf.dc{k: List<&2, Word(8n)>, v: Bk.Term, q: Bk.Quan, a: Gh.G, R: Gh.G, fs: List<&2, Fr>}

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

# which arguments of the spine p are dead, the last one first
def spd(p: Nv.Spine) -> List<&2, Bool>:
  match p:
    case Nv.Spine.of{_, ds, _}:
      ds
    case Nv.Spine.none{}:
      Nil{}

# the code of the term x
def xo(+sg: Nm.Trie<Nv.Sig>, x: Bk.Term, es: Gh.G) -> Nv.Out:
  Pd.OU(sg, x, es, None{}, Nil{})

# the environment list of the code o
def xe(o: Nv.Out, +vs: Cd.Val) -> Cd.Val:
  P.en1(P.pick(N.ms(o), vs))

# the code of an argument: a dead one stays raw
def xc(dead: Bool, +o: Nv.Out) -> Cd.Code:
  Nv.Code.pick(dead, Nv.Out.code(o), N.rw(o))

# the values R, the last one first
def lst(+sg: Nm.Trie<Nv.Sig>, R: Gh.G) -> Cd.Val:
  match R:
    case Gh.G.arg{_, a, b}:
      Cd.Val.con{Gh.val(sg, a), lst(sg, b)}
    case _:
      Cd.Val.nil{}

# which of them are dead
def dl(R: Gh.G) -> List<&2, Bool>:
  match R:
    case Gh.G.arg{q, _, b}:
      Con{Cd.Quan.is_dead(q), dl(b)}
    case _:
      Nil{}

# the frame that waits for the value of f, and then runs x
def kf.x(+sg: Nm.Trie<Nv.Sig>, f: Cd.Code, dead: Bool, x: Bk.Term, +es: Gh.G) -> Cd.Frame:
  +o = xo(sg, x, es)
  Cd.Frame{Nv.Code.then(f, xc(dead, o)), xe(o, Gh.val(sg, es))}

# the frame that waits for the argument after R
def kf.slot(R: Gh.G, +sg: Nm.Trie<Nv.Sig>) -> Cd.Frame:
  match R:
    case Gh.G.arg{_, a, b}:
      Cd.Frame{Nv.Spine.next(), P.en1(Cd.Val.con{Gh.val(sg, a), lst(sg, b)})}
    case _:
      Cd.Frame{Nv.Spine.first(), Cd.Val.nil{}}

# the frames of the arguments that have not run, and of the call; ds: which of
# the arguments before are dead, the last one first
def spf(+sg: Nm.Trie<Nv.Sig>, rest: List<&2, SI>, +es: Gh.G, +k: List<&2, Word(8n)>, ds: List<&2, Bool>, kf: List<&2, Cd.Frame>) -> List<&2, Cd.Frame>:
  match rest:
    case Nil{}:
      Con{Cd.Frame{Nv.Spine.call(ds, Nv.Atom.e(), 1n, k, Nil{}), Cd.Val.nil{}}, kf}
    case Con{SI{+q, x}, r}:
      Con{kf.x(sg, Nv.Spine.next(), Cd.Quan.is_dead(q), x, es), spf(sg, r, es, k, Con{Cd.Quan.is_dead(q), ds}, kf)}

def kfr(+sg: Nm.Trie<Nv.Sig>, f: Fr, kf: List<&2, Cd.Frame>) -> List<&2, Cd.Frame>:
  match f:
    case Fr.arg{+q, x, es}:
      Con{kf.x(sg, Cd.Code.app{Cd.Quan.is_dead(q), Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, Cd.Quan.is_dead(q), x, es), kf}
    case Fr.fun{q, f0}:
      Con{Cd.Frame{Cd.Code.app{Cd.Quan.is_dead(q), Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, P.en1(Gh.val(sg, f0))}, kf}
    case Fr.fun0{q, k, _}:
      Con{Cd.Frame{Cd.Code.call{k, [Nv.Atom.flag(Cd.Quan.is_dead(q)), Cd.Atom.loc{0n}]}, Cd.Val.nil{}}, kf}
    case Fr.app{t, q, x, xs}:
      Con{Cd.Frame{Cd.Code.apply{t, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, P.en1(N.ar(Cd.Quan.is_dead(q), Gh.val(sg, x), Pd.plx(sg, xs)))}, kf}
    case Fr.sl{k, _, +R, q, rest, es}:
      Con{kf.slot(R, sg), spf(sg, rest, es, k, Con{Cd.Quan.is_dead(q), dl(R)}, kf)}
    case Fr.let{+q, f0, +es}:
      +o = Nv.Term.out(sg, f0, Con{Cd.Quan.is_dead(q), Gh.tns(es)}, None{}, None{}, Nil{})
      Con{Cd.Frame{Nv.Lam.bind(None{}, q, N.ms(o), Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), Nv.Out.code(o)), P.en1(P.pick(Nv.Mask.tail(N.ms(o)), Gh.val(sg, es)))}, kf}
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

def kst(+ds: List<&2, Bk.Def>, s: Cf, kf: List<&2, Cd.Frame>) -> Cd.Step:
  match s:
    case Cf.ev{u, es, fs}:
      Pd.stE(Nv.Sigs.of(ds), u, es, kfs(Nv.Sigs.of(ds), fs, kf))
    case Cf.sa{u, +es, k, _, rest, fs}:
      +o = xo(Nv.Sigs.of(ds), u, es)
      N.St(ac(o), xe(o, Gh.val(Nv.Sigs.of(ds), es)), spf(Nv.Sigs.of(ds), rest, es, k, spd(spn(o)), kfs(Nv.Sigs.of(ds), fs, kf)))
    case Cf.sp{k, _, +q, a, +R, rest, es, fs}:
      Cd.Step.ret(Cd.Val.con{Gh.val(Nv.Sigs.of(ds), a), lst(Nv.Sigs.of(ds), R)}, spf(Nv.Sigs.of(ds), rest, es, k, Con{Cd.Quan.is_dead(q), dl(R)}, kfs(Nv.Sigs.of(ds), fs, kf)))
    case Cf.ret{g, fs}:
      Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), kfs(Nv.Sigs.of(ds), fs, kf))
    case Cf.tp{q, a, b, fs}:
      Cd.Step.eval(Cd.Val.tup{q, Gh.val(Nv.Sigs.of(ds), a), Gh.val(Nv.Sigs.of(ds), b)}, kfs(Nv.Sigs.of(ds), fs, kf))
    case Cf.bd{_, fs}:
      N.St(Cd.Code.stuck{}, Cd.Val.nil{}, kfs(Nv.Sigs.of(ds), fs, kf))
    case Cf.cal{f, q, x, fs}:
      Cd.Step.app(Nv.Book.code(ds), Cd.Quan.is_dead(q), Gh.val(Nv.Sigs.of(ds), f), Gh.val(Nv.Sigs.of(ds), x), kfs(Nv.Sigs.of(ds), fs, kf))
    case Cf.dc{+k, _, q, a, R, fs}:
      Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), Gh.vl(Nv.Sigs.of(ds), Gh.G.arg{q, a, R}), kfs(Nv.Sigs.of(ds), fs, kf))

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
    case Fr.sl{k, _, R, q, rest, es}:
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
    case Cf.sa{u, +es, _, _, rest, fs}:
      Cx.plugs(cx(fs), El.Term.spine(agS(rest, Gh.te(es)), El.Term.subst(u, Gh.te(es), 0n)))
    case Cf.sp{k, _, q, a, R, rest, es, fs}:
      Cx.plugs(cx(fs), El.Term.spine(agS(rest, Gh.te(es)), Bk.Term.App{q, Gh.rt(Gh.xa(R), k), Gh.tm(a)}))
    case Cf.ret{g, fs}:
      Cx.plugs(cx(fs), Gh.tm(g))
    case Cf.tp{q, a, b, fs}:
      Cx.plugs(cx(fs), Bk.Term.Tup{q, Gh.tm(a), Gh.tm(b)})
    case Cf.bd{i, fs}:
      Cx.plugs(cx(fs), Bk.Term.Var{i})
    case Cf.cal{f, q, x, fs}:
      Cx.plugs(cx(fs), Bk.Term.App{q, Gh.tm(f), Gh.tm(x)})
    case Cf.dc{k, _, q, a, R, fs}:
      Cx.plugs(cx(fs), Gh.rt(Gh.xa(Gh.G.arg{q, a, R}), k))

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
    case Fr.sl{_, v, R, _, _, _}:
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
    case Cf.sa{_, _, _, _, _, fs}:
      al(fs)
    case Cf.sp{_, _, _, _, _, _, _, fs}:
      al(fs)
    case Cf.ret{_, fs}:
      al(fs)
    case Cf.tp{_, _, _, fs}:
      al(fs)
    case Cf.bd{_, fs}:
      al(fs)
    case Cf.cal{_, _, _, fs}:
      al(fs)
    case Cf.dc{_, _, _, _, _, fs}:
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
    case Fr.sl{_, _, R, _, rest, es}:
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
    case Cf.sa{u, +es, _, _, rest, fs}:
      Wt.uw(u, Wt.gws(es), spw(rest, Wt.gws(es), fw(fs)))
    case Cf.sp{_, _, _, _, R, rest, es, fs}:
      3n+Nat.add(lw(R), spw(rest, Wt.gws(es), fw(fs)))
    case Cf.ret{_, fs}:
      fw(fs)
    case Cf.tp{_, a, b, fs}:
      Nat.add(3n+Nat.add(Wt.gw(a), Wt.gw(b)), fw(fs))
    case Cf.bd{_, fs}:
      fw(fs)
    case Cf.cal{_, _, _, fs}:
      1n+fw(fs)
    case Cf.dc{_, _, _, _, _, fs}:
      1n+fw(fs)

# Invariants
# ----------

# v is the body of the def k, a function
def DefOk(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -v: Bk.Term) -> Data:
  K.P2({Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, {Nv.Term.is_fun(v) == True{} : Bool})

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

# the walk of v, the body of a function, ends at no leaf after n arguments
def Few(n: Nat, -v: Bk.Term) -> Data:
  match n:
    case 0n:
      Gh.Tt()
    case 1n+m:
      {Ar.few(Nv.Term.arity(v), 1n+m) == True{} : Bool}

# i arguments, one more, and rest are the arguments of a call of a def of the
# body v: its walk needs them all
def CntOk(+i: Nat, rest: List<&2, SI>, -v: Bk.Term) -> Data:
  Few(Nat.add(i, sln(rest)), v)

def AOk(xs: List<&2, Pd.AI>, +t: Bool, -ds: List<&2, Bk.Def>) -> Data:
  match xs:
    case Nil{}:
      Gh.Tt()
    case Con{Pd.AI{_, q, x}, rest}:
      K.P2(Pd.IOk(True{}, t, q, x, ds), AOk(rest, t, ds))

def FrOk(f: Fr, -ds: List<&2, Bk.Def>) -> Data:
  match f:
    case Fr.arg{_, _, es}:
      Gh.we(es, ds)
    case Fr.fun{q, +f0}:
      K.P2({Cd.Quan.is_dead(q) == False{} : Bool}, K.P2({Gh.full(f0) == True{} : Bool}, Gh.wf(f0, ds)))
    case Fr.fun0{q, k, v}:
      K.P2({Cd.Quan.is_dead(q) == False{} : Bool}, DefOk(ds, k, v))
    case Fr.app{+t, q, x, xs}:
      AOk(Con{Pd.AI{t, q, x}, xs}, t, ds)
    case Fr.sl{k, +v, +R, q, rest, es}:
      K.P2({Cd.Quan.is_dead(q) == False{} : Bool}, K.P2(DefOk(ds, k, v), K.P2(Gh.wa(R, ds), K.P2(Gh.we(es, ds), CntOk(rln(R), rest, v)))))
    case Fr.let{q, _, es}:
      K.P2({Cd.Quan.is_dead(q) == False{} : Bool}, Gh.we(es, ds))
    case Fr.tupb{q, _, es}:
      K.P2({Cd.Quan.is_dead(q) == False{} : Bool}, Gh.we(es, ds))
    case Fr.tupa{q, +a}:
      K.P2({Bool.or(Cd.Quan.is_dead(q), Gh.full(a)) == True{} : Bool}, Gh.wf(a, ds))
    case Fr.rawb{q, b}:
      K.P2({Cd.Quan.is_dead(q) == False{} : Bool}, Gh.wf(b, ds))
    case Fr.rwt{_, _, es}:
      Gh.we(es, ds)
    case Fr.minb{_, es}:
      Gh.we(es, ds)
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

def bln(ds: List<&2, Bool>) -> Nat:
  match ds:
    case Nil{}:
      0n
    case Con{_, rest}:
      1n+bln(rest)

# u is the call of k with the arguments before rest, in code that runs them first
def SaOk(-sg: Nm.Trie<Nv.Sig>, -u: Bk.Term, -es: Gh.G, -k: List<&2, Word(8n)>, -rest: List<&2, SI>, -v: Bk.Term) -> Data:
  Sigma<&2, &2, Bool, d => Sigma<&2, &2, List<&2, Bool>, b => Sigma<&2, &2, Nat, r =>
    K.P2({spn(xo(sg, u, es)) == Nv.Spine.of{k, Con{d, b}, r} : Nv.Spine}, CntOk(bln(b), rest, v))>>>

def Ok(s: Cf, -ds: List<&2, Bk.Def>) -> Data:
  match s:
    case Cf.ev{_, es, fs}:
      K.P2(Gh.we(es, ds), FsOk(fs, ds))
    case Cf.sa{u, +es, +k, +v, rest, fs}:
      K.P2(DefOk(ds, k, v), K.P2(Gh.we(es, ds), K.P2(FsOk(fs, ds), SaOk(Nv.Sigs.of(ds), u, es, k, rest, v))))
    case Cf.sp{k, +v, q, +a, +R, rest, es, fs}:
      K.P2(DefOk(ds, k, v), K.P2(Gh.wa(Gh.G.arg{q, a, R}, ds), K.P2(Gh.we(es, ds), K.P2(FsOk(fs, ds), CntOk(rln(R), rest, v)))))
    case Cf.ret{+g, fs}:
      K.P2({Gh.full(g) == True{} : Bool}, K.P2(Gh.wf(g, ds), FsOk(fs, ds)))
    case Cf.tp{_, a, b, fs}:
      K.P2(Gh.wf(a, ds), K.P2(Gh.wf(b, ds), FsOk(fs, ds)))
    case Cf.bd{_, fs}:
      FsOk(fs, ds)
    case Cf.cal{+f, q, +x, fs}:
      K.P2({Gh.full(f) == True{} : Bool}, K.P2(Gh.wf(f, ds), K.P2({Bool.or(Cd.Quan.is_dead(q), Gh.full(x)) == True{} : Bool}, K.P2(Gh.wf(x, ds), FsOk(fs, ds)))))
    case Cf.dc{+k, +v, q, +a, +R, fs}:
      K.P2(DefOk(ds, k, v), K.P2(Gh.wa(Gh.G.arg{q, a, R}, ds), K.P2(Few(rln(R), v), FsOk(fs, ds))))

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

# the words, twice, that Eval's term t has room for, on the frames kf of K
def Bo(t: Bk.Term, +kf: List<&2, Cd.Frame>) -> Nat:
  Nat.add(Nat.mul(5n, Sz.sz(t)), Nat.mul(2n, Sp.Frames.words(kf)))

# Eval gets from the term t to one that has room for w words
def Rm(-w: Nat, -ds: List<&2, Bk.Def>, -t: Bk.Term, +kf: List<&2, Cd.Frame>) -> Data:
  Sigma<&2, &2, Nat, i => Sigma<&2, &2, Bk.Term, u => K.P2({El.Eval.run(i, ds, Some{t}) == Some{u} : Maybe<Bk.Term>}, Pk.Hw(w, Bo(u, kf)))>>

# the frames when the machine goes on from s to u, by its last step
def Near(-kd: List<&2, Cd.Def>, -s: Cd.Step, -u: Cd.Step, -fs: List<&2, Cd.Frame>) -> Data:
  Sigma<&2, &2, Nat, m => K.P2({K.Step.after(kd, Cd.State.run(m, kd, s)) == Some{fs} : Maybe<&2, List<&2, Cd.Frame>>}, {Cd.State.run(1n+m, kd, s) == u : Cd.Step})>

def run.last(+i: Nat, +kd: List<&2, Cd.Def>, +s: Cd.Step, +t: Cd.State, e: {Cd.State.run(i, kd, s) == Cd.Step.next{t} : Cd.Step}) -> {Cd.State.run(1n+i, kd, s) == Cd.State.step(kd, t) : Cd.Step}:
  %K.add_zero(i) : {Cd.State.run(1n+_, kd, s) == Cd.State.step(kd, t) : Cd.Step}
  %K.add_succ(i, 0n) : {Cd.State.run(_, kd, s) == Cd.State.step(kd, t) : Cd.Step}
  %Equal.sym(Cd.Step, Cd.State.run(Nat.add(i, 1n), kd, s), Cd.State.run(1n, kd, Cd.State.run(i, kd, s)), K.run_add(i, 1n, kd, s)) : {_ == Cd.State.step(kd, t) : Cd.Step}
  %Equal.sym(Cd.Step, Cd.State.run(i, kd, s), Cd.Step.next{t}, e) : {Cd.State.run(1n, kd, _) == Cd.State.step(kd, t) : Cd.Step}
  {==}

def near.last(-kd: List<&2, Cd.Def>, -s: Cd.Step, -u: Cd.Step, -fs: List<&2, Cd.Frame>, h: Ca.Last(kd, s, u, fs)) -> Near(kd, s, u, fs):
  (j, (_, g)) = h
  (j, g)

def near.of(+kd: List<&2, Cd.Def>, +s: Cd.Step, +t: Cd.State, -w: Nat, p: K.KP(kd, s, Cd.Step.next{t}, w)) -> Near(kd, s, Cd.State.step(kd, t), K.State.after(kd, t)):
  (+i, e) = p
  +r = {K.run.of(i, kd, s, Cd.Step.next{t}, w, e) : {Cd.State.run(i, kd, s) == Cd.Step.next{t} : Cd.Step}}
  (i, ((%Equal.sym(Cd.Step, Cd.State.run(i, kd, s), Cd.Step.next{t}, r) : {K.Step.after(kd, _) == Some{K.State.after(kd, t)} : Maybe<&2, List<&2, Cd.Frame>>}; {==}), run.last(i, kd, s, t, r)))

# a call can be stuck at once. The frames before it are right too
def Lands(s2: Cf, -ds: List<&2, Bk.Def>, -kf: List<&2, Cd.Frame>, -s: Cd.Step) -> Data:
  match s2:
    case Cf.cal{+f, +q, +x, +fs}:
      Sigma<&2, &2, List<&2, Fr>, gs => K.P2(FsOk(gs, ds), Near(Nv.Book.code(ds), s, kst(ds, Cf.cal{f, q, x, fs}, kf), kfs(Nv.Sigs.of(ds), gs, kf)))>
    case _:
      Gh.Tt()

# the machine gets stuck from s: on frames that are right, or with no step
type Halts<-ds: List<&2, Bk.Def>, -kf: List<&2, Cd.Frame>, -s: Cd.Step> is Data:
  Halts.on{gs: List<&2, Fr>, ok: FsOk(gs, ds), k: K.KG(Nv.Book.code(ds), s, kfs(Nv.Sigs.of(ds), gs, kf))}
  Halts.now{e: {s == Cd.Step.stuck{} : Cd.Step}}

# Frames on the way
# -----------------

# the raw code of the term u starts
def raw(+ds: List<&2, Bk.Def>, u: Bk.Term, +es: Gh.G, fs: List<&2, Cd.Frame>) -> Cd.Step:
  +o = xo(Nv.Sigs.of(ds), u, es)
  N.St(N.rw(o), xe(o, Gh.val(Nv.Sigs.of(ds), es)), fs)

# L are the frames of a state that is right, or those of the arguments of a call
type Lf<-ds: List<&2, Bk.Def>, -kf: List<&2, Cd.Frame>, -L: List<&2, Cd.Frame>> is Data:
  Lf.fr{gs: List<&2, Fr>, ok: FsOk(gs, ds), e: {L == kfs(Nv.Sigs.of(ds), gs, kf) : List<&2, Cd.Frame>}}
  Lf.sp{k: List<&2, Word(8n)>, v: Bk.Term, d: Bool, fl: List<&2, Bool>, rs: List<&2, SI>, es: Gh.G, fs: List<&2, Fr>, hd: DefOk(ds, k, v), hs: Gh.we(es, ds), hf: FsOk(fs, ds), hc: CntOk(bln(fl), rs, v),
    e: {L == spf(Nv.Sigs.of(ds), rs, es, k, Con{d, fl}, kfs(Nv.Sigs.of(ds), fs, kf)) : List<&2, Cd.Frame>}}

def dl.bln(R: Gh.G) -> {bln(dl(R)) == rln(R) : Nat}:
  match R:
    case Gh.G.arg{_, _, +b}:
      Equal.cong(Nat, Nat, z => 1n+z, bln(dl(b)), rln(b), dl.bln(b))
    case Gh.G.opq{_}:
      {==}
    case Gh.G.fun{_, _}:
      {==}
    case Gh.G.par{_, _, _, _, _}:
      {==}
    case Gh.G.bad{_}:
      {==}
    case Gh.G.thk{_, _}:
      {==}
    case Gh.G.lab{_}:
      {==}
    case Gh.G.rfl{}:
      {==}
    case Gh.G.tup{_, _, _}:
      {==}
    case Gh.G.ref{_, _}:
      {==}
    case Gh.G.nil{}:
      {==}
    case Gh.G.con{_, _, _}:
      {==}

# the frame f waits for a dead value, which stays raw
def DdOk(f: Fr, -ds: List<&2, Bk.Def>) -> Data:
  match f:
    case Fr.fun{Bk.Quan.Q0{}, +f0}:
      K.P2({Gh.full(f0) == True{} : Bool}, Gh.wf(f0, ds))
    case Fr.fun0{Bk.Quan.Q0{}, k, v}:
      DefOk(ds, k, v)
    case Fr.sl{k, +v, +R, Bk.Quan.Q0{}, rest, es}:
      K.P2(DefOk(ds, k, v), K.P2(Gh.wa(R, ds), K.P2(Gh.we(es, ds), CntOk(rln(R), rest, v))))
    case Fr.let{Bk.Quan.Q0{}, _, es}:
      Gh.we(es, ds)
    case Fr.tupb{Bk.Quan.Q0{}, _, es}:
      Gh.we(es, ds)
    case _:
      Empty

# s comes to the raw code of a dead argument
type Raws<-ds: List<&2, Bk.Def>, -kf: List<&2, Cd.Frame>, -s: Cd.Step> is Data:
  Raws.of{u: Bk.Term, es: Gh.G, f: Fr, fs: List<&2, Fr>, hs: Gh.we(es, ds), ho: DdOk(f, ds), hf: FsOk(fs, ds), h: Ca.Stays(Nv.Book.code(ds), s, raw(ds, u, es, kfr(Nv.Sigs.of(ds), f, kfs(Nv.Sigs.of(ds), fs, kf))))}

# Which frames get a value on the way from s to t. Each one can go on with a type
type Mid<-ds: List<&2, Bk.Def>, -kf: List<&2, Cd.Frame>, -s: Cd.Step, -t: Cd.Step> is Data:
  # none
  Mid.goes{h: Ca.Goes(Nv.Book.code(ds), s, t)}
  # only by the last step
  Mid.last{L: List<&2, Cd.Frame>, ok: Lf<ds, kf, L>, h: Ca.Last(Nv.Book.code(ds), s, t, L)}
  Mid.raw{h: Raws<ds, kf, s>}
  # s is stuck
  Mid.now{e: {s == Cd.Step.stuck{} : Cd.Step}}
  # the constant that g is
  Mid.lit{g: Gh.G, X: Cd.Val, fs: List<&2, Fr>, hg: {Gh.full(g) == True{} : Bool}, hc: {Ks.Val.is_const(Gh.val(Nv.Sigs.of(ds), g)) == True{} : Bool}, hw: Gh.wf(g, ds), hf: FsOk(fs, ds), h: Ca.Stays(Nv.Book.code(ds), s, N.St(Cd.Code.lit{Gh.val(Nv.Sigs.of(ds), g)}, X, kfs(Nv.Sigs.of(ds), fs, kf)))}

# the way to a call
type Pre<-ds: List<&2, Bk.Def>, -kf: List<&2, Cd.Frame>, -s: Cd.Step, -t: Cd.Step> is Data:
  Pre.stays{h: Ca.Stays(Nv.Book.code(ds), s, t)}
  Pre.raw{h: Raws<ds, kf, s>}

def mid.fr(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, -s: Cd.Step, -t: Cd.Step, +fs: List<&2, Fr>, hf: FsOk(fs, ds), h: Ca.Last(Nv.Book.code(ds), s, t, kfs(Nv.Sigs.of(ds), fs, kf))) -> Mid<ds, kf, s, t>:
  Mid.last{kfs(Nv.Sigs.of(ds), fs, kf), Lf.fr{fs, hf, {==}}, h}

def mid.pre(+ds: List<&2, Bk.Def>, -kf: List<&2, Cd.Frame>, +s: Cd.Step, +c: Cd.Step, -t: Cd.Step, p: Pre<ds, kf, s, c>, h: Ca.Goes(Nv.Book.code(ds), c, t)) -> Mid<ds, kf, s, t>:
  match p:
    case Pre.stays{g}:
      Mid.goes{Ca.stays.goes(Nv.Book.code(ds), s, c, t, g, h)}
    case Pre.raw{g}:
      Mid.raw{g}

def mid.pre.last(+ds: List<&2, Bk.Def>, -kf: List<&2, Cd.Frame>, +s: Cd.Step, +c: Cd.Step, -t: Cd.Step, +L: List<&2, Cd.Frame>, ok: Lf<ds, kf, L>, p: Pre<ds, kf, s, c>, h: Ca.Last(Nv.Book.code(ds), c, t, L)) -> Mid<ds, kf, s, t>:
  match p:
    case Pre.stays{g}:
      Mid.last{L, ok, Ca.last.trans(Nv.Book.code(ds), s, c, t, L, g, h)}
    case Pre.raw{g}:
      Mid.raw{g}

# What the state s does next. w: the most words that the machine holds where a
# block ends, on the way to s2; b: a term that Eval gets to has room for them
type Res<-ds: List<&2, Bk.Def>, -kf: List<&2, Cd.Frame>, -s: Cf> is Data:
  Res.go{s2: Cf, nf: {isfin(s) == False{} : Bool}, ok: Ok(s2, ds), w: Nat, b: Gh.Imp(als(s) && als(s2), Rm(w, ds, tms(s), kf)), k: K.KE(Nv.Book.code(ds), kst(ds, s, kf), kst(ds, s2, kf), w), r: Rv(als(s), als(s2), ds, tms(s), mw(s), tms(s2), mw(s2)), l: Lands(s2, ds, kf, kst(ds, s, kf)), m: Mid<ds, kf, kst(ds, s, kf), kst(ds, s2, kf)>}
  Res.stuck{w: Nat, k: K.KP(Nv.Book.code(ds), kst(ds, s, kf), Cd.Step.stuck{}, w), r: Gh.Imp(als(s), Ev.Stk(ds, tms(s))), h: Halts<ds, kf, kst(ds, s, kf)>, m: Mid<ds, kf, kst(ds, s, kf), Cd.Step.stuck{}>}
  # it is a value, with no frame
  Res.fin{g: Gh.G, hf: {Gh.full(g) == True{} : Bool}, hw: Gh.wf(g, ds), e: {s == Cf.ret{g, Nil{}} : Cf}}

# s gets stuck in the middle of a block
def res.stuck(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: Cf, +fs: List<&2, Fr>, +hf: FsOk(fs, ds), +h: K.KH(Nv.Book.code(ds), kst(ds, s, kf), kfs(Nv.Sigs.of(ds), fs, kf)), r: Gh.Imp(als(s), Ev.Stk(ds, tms(s)))) -> Res<ds, kf, s>:
  Res.stuck{0n, K.kh.kr(Nv.Book.code(ds), kst(ds, s, kf), kfs(Nv.Sigs.of(ds), fs, kf), h), r, Halts.on{fs, hf, K.kh.kg(Nv.Book.code(ds), kst(ds, s, kf), kfs(Nv.Sigs.of(ds), fs, kf), h)},
    mid.fr(ds, kf, kst(ds, s, kf), Cd.Step.stuck{}, fs, hf, Ca.last.kh(Nv.Book.code(ds), kst(ds, s, kf), kfs(Nv.Sigs.of(ds), fs, kf), h))}

# s has no step
def res.now(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: Cf, +e: {kst(ds, s, kf) == Cd.Step.stuck{} : Cd.Step}, r: Gh.Imp(als(s), Ev.Stk(ds, tms(s)))) -> Res<ds, kf, s>:
  Res.stuck{0n, K.kr.at(Nv.Book.code(ds), kst(ds, s, kf), Cd.Step.stuck{}, e), r, Halts.now{e}, Mid.now{e}}
