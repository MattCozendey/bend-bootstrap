# Naive: the arguments that wait, with their ghosts
# =================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./pick.bend as P
import ./nodes.bend as N
import ./nodes3.bend as N3
import ./nodes4.bend as L
import ./ghost.bend as Gh
import ./weight.bend as Wt
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as Ki
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/bools.bend as Bo

# t: the code takes the value to be raw
type AI is Data:
  AI{t: Bool, q: Bk.Quan, x: Gh.G}

# a field, of the quantity r
type FI is Data:
  FI{r: Bk.Quan, a: Gh.G}

type Pn is Data:
  Pn.args{xs: List<&2, AI>}
  # the pair of a and b, as one argument of the quantity q
  Pn.two{t: Bool, q: Bk.Quan, r: Bk.Quan, a: Gh.G, b: Gh.G, xs: List<&2, AI>}
  # the fields fs and the label (), as one argument
  Pn.fds{t: Bool, q: Bk.Quan, fs: List<&2, FI>, xs: List<&2, AI>}
  # the pair of a field and of such fields, its components apart
  Pn.fld{t: Bool, q: Bk.Quan, r: Bk.Quan, a: Gh.G, fs: List<&2, FI>, xs: List<&2, AI>}

def args.AI(t: Bool, q: Bk.Quan, x: Gh.G, xs: List<&2, AI>) -> Pn:
  Pn.args{Con{AI{t, q, x}, xs}}


# The arguments that the code does not know of
# --------------------------------------------
#
# In the case tree of a def, the machine's list goes on after the arguments that
# the code knows of. These arguments Y are values.

def ay(Y: List<&2, FI>) -> List<&2, AI>:
  match Y:
    case Nil{}:
      Y
    case Con{FI{q, x}, rest}:
      Con{AI{False{}, q, x}, ay(rest)}

# xs, then Y
def cat(xs: List<&2, AI>, +Y: List<&2, FI>) -> List<&2, AI>:
  match xs:
    case Nil{}:
      ay(Y)
    case Con{x, rest}:
      Con{x, cat(rest, Y)}

# What the compiler knows of them
# -------------------------------

def sdx(xs: List<&2, AI>) -> List<&2, Nv.Pend>:
  match xs:
    case Nil{}:
      xs
    case Con{AI{t, _, _}, rest}:
      Con{Nv.Pend.arg{t}, sdx(rest)}


def flen(fs: List<&2, FI>) -> Nat:
  match fs:
    case Nil{}:
      0n
    case Con{_, rest}:
      1n+flen(rest)

def sd(p: Pn) -> List<&2, Nv.Pend>:
  match p:
    case Pn.args{xs}:
      sdx(xs)
    case Pn.two{t, _, _, _, _, xs}:
      Con{Nv.Pend.two{t}, sdx(xs)}
    case Pn.fds{t, _, fs, xs}:
      Con{Nv.Pend.fields{flen(fs), t}, sdx(xs)}
    case Pn.fld{+t, _, _, _, fs, xs}:
      Con{Nv.Pend.field{t}, Con{Nv.Pend.fields{flen(fs), t}, sdx(xs)}}

# The pending list
# ----------------

def plx(+sg: Nm.Trie<Nv.Sig>, xs: List<&2, AI>) -> Cd.Val:
  match xs:
    case Nil{}:
      Cd.Val.nil{}
    case Con{AI{_, q, x}, rest}:
      N.ar(Cd.Quan.is_dead(q), Gh.val(sg, x), plx(sg, rest))

def fvs(+sg: Nm.Trie<Nv.Sig>, fs: List<&2, FI>) -> List<&2, Cd.Val>:
  match fs:
    case Nil{}:
      fs
    case Con{FI{_, a}, rest}:
      Con{Gh.val(sg, a), fvs(sg, rest)}

def pl(+sg: Nm.Trie<Nv.Sig>, p: Pn, +Y: List<&2, FI>) -> Cd.Val:
  match p:
    case Pn.args{xs}:
      plx(sg, cat(xs, Y))
    case Pn.two{_, _, r, a, b, xs}:
      Cd.Val.con{Cd.Val.tup{r, Gh.val(sg, a), Gh.val(sg, b)}, plx(sg, cat(xs, Y))}
    case Pn.fds{_, _, fs, xs}:
      N3.fds(fvs(sg, fs), plx(sg, cat(xs, Y)))
    case Pn.fld{_, _, _, a, fs, xs}:
      Cd.Val.con{Gh.val(sg, a), N3.fds(fvs(sg, fs), plx(sg, cat(xs, Y)))}

# Eval's arguments
# ----------------

def agx(xs: List<&2, AI>) -> List<&2, El.Arg>:
  match xs:
    case Nil{}:
      xs
    case Con{AI{_, q, x}, rest}:
      Con{El.Arg{q, Gh.tm(x)}, agx(rest)}

# the term of the fields fs and the label ()
def bt(fs: List<&2, FI>) -> Bk.Term:
  match fs:
    case Nil{}:
      Bk.Term.Lab{Cd.Name.unit()}
    case Con{FI{r, a}, rest}:
      Bk.Term.Tup{r, Gh.tm(a), bt(rest)}

def ag(p: Pn, +Y: List<&2, FI>) -> List<&2, El.Arg>:
  match p:
    case Pn.args{xs}:
      agx(cat(xs, Y))
    case Pn.two{_, +q, r, a, b, xs}:
      Con{El.Arg{El.Quan.fld(r, q), Gh.tm(a)}, Con{El.Arg{q, Gh.tm(b)}, agx(cat(xs, Y))}}
    case Pn.fds{_, q, fs, xs}:
      Con{El.Arg{q, bt(fs)}, agx(cat(xs, Y))}
    case Pn.fld{_, +q, r, a, fs, xs}:
      Con{El.Arg{El.Quan.fld(r, q), Gh.tm(a)}, Con{El.Arg{q, bt(fs)}, agx(cat(xs, Y))}}

# the arguments with no pair as one argument
def flat(p: Pn) -> List<&2, AI>:
  match p:
    case Pn.args{xs}:
      xs
    case Pn.two{+t, +q, r, a, b, xs}:
      Con{AI{t, El.Quan.fld(r, q), a}, Con{AI{t, q, b}, xs}}
    case _:
      Nil{}

# Invariants
# ----------

# a live argument is a value of Eval, but a raw one in a def's tree
def IOk(tree: Bool, t: Bool, q: Bk.Quan, x: Gh.G, -ds: List<&2, Bk.Def>) -> Data:
  Ki.P2(Ki.Yes(Bool.or(tree && t, Gh.or.full(q, x))), Gh.wf(x, ds))

def XOk(xs: List<&2, AI>, +tree: Bool, -ds: List<&2, Bk.Def>) -> Data:
  match xs:
    case Nil{}:
      Gh.Tt()
    case Con{AI{t, q, x}, rest}:
      Ki.P2(IOk(tree, t, q, x, ds), XOk(rest, tree, ds))

def FOk(fs: List<&2, FI>, +tree: Bool, +t: Bool, -ds: List<&2, Bk.Def>) -> Data:
  match fs:
    case Nil{}:
      Gh.Tt()
    case Con{FI{r, a}, rest}:
      Ki.P2(Ki.No(Cd.Quan.is_dead(r)), Ki.P2(IOk(tree, t, Bk.Quan.Q1{}, a, ds), FOk(rest, tree, t, ds)))

def POk(p: Pn, +Y: List<&2, FI>, +tree: Bool, -ds: List<&2, Bk.Def>) -> Data:
  match p:
    case Pn.args{xs}:
      XOk(cat(xs, Y), tree, ds)
    case Pn.two{t, q, r, a, b, xs}:
      Ki.P2(Ki.No(Cd.Quan.is_dead(q)), Ki.P2(IOk(tree, t, Bk.Quan.Q1{}, Gh.G.tup{r, a, b}, ds), XOk(cat(xs, Y), tree, ds)))
    case Pn.fds{t, q, fs, xs}:
      Ki.P2(Ki.No(Cd.Quan.is_dead(q)), Ki.P2(FOk(fs, tree, t, ds), XOk(cat(xs, Y), tree, ds)))
    case Pn.fld{+t, q, r, a, fs, xs}:
      Ki.P2(Ki.No(Cd.Quan.is_dead(q)), Ki.P2(FOk(Con{FI{r, a}, fs}, tree, t, ds), XOk(cat(xs, Y), tree, ds)))

# the node takes the fields that wait
def Fit(p: Pn, u: Bk.Term) -> Data:
  match p:
    case Pn.fds{_, _, fs, _}:
      {Nv.Mat.fields(u) == Some{flen(fs)} : Maybe<&2, Nat>}
    case Pn.fld{_, _, _, _, fs, _}:
      {Nv.Mat.fields(Bk.Term.Prj{u}) == Some{1n+flen(fs)} : Maybe<&2, Nat>}
    case _:
      Gh.Tt()

# The measure
# -----------

def wX(xs: List<&2, AI>, +a: Nat) -> Nat:
  match xs:
    case Nil{}:
      a
    case Con{AI{_, q, x}, rest}:
      +b = wX(rest, a)
      3n+Sd.Nat.if(Cd.Quan.is_dead(q), b, Nat.add(Wt.gw(x), b))

# States of the machine
# ---------------------

# the code of u with the environment es
def OU(+sg: Nm.Trie<Nv.Sig>, u: Bk.Term, es: Gh.G, +me: Maybe<&2, List<&2, Word(8n)>>, +ds: List<&2, Nv.Pend>) -> Nv.Out:
  Nv.Term.out(sg, u, Gh.tns(es), me, None{}, ds)

def oU.of(ds: List<&2, Bk.Def>, u: Bk.Term, es: Gh.G) -> Nv.Out:
  OU(Nv.Sigs.of(ds), u, es, None{}, Nil{})


# u runs with the arguments p, then Y; Z: the arguments of the def
def stP(+sg: Nm.Trie<Nv.Sig>, +u: Bk.Term, +es: Gh.G, +me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +Y: List<&2, FI>, +p: Pn, kf: List<&2, Cd.Frame>) -> Cd.Step:
  +o = OU(sg, u, es, me, sd(p))
  N.St(Nv.Out.code(o), P.env2(sd(p), me, Z, P.pick(N.ms(o), Gh.val(sg, es)), pl(sg, p, Y)), kf)

# u runs with no argument
def stE(+sg: Nm.Trie<Nv.Sig>, +u: Bk.Term, +es: Gh.G, kf: List<&2, Cd.Frame>) -> Cd.Step:
  +o = OU(sg, u, es, None{}, Nil{})
  N.St(Nv.Out.code(o), P.en1(P.pick(N.ms(o), Gh.val(sg, es))), kf)

# the closure of the node u
def clo(+sg: Nm.Trie<Nv.Sig>, +u: Bk.Term, +es: Gh.G) -> Cd.Val:
  L.clov(Nv.Term.is_dead_fun(u), OU(sg, u, es, None{}, L.arg0()), Gh.val(sg, es))

# the value of the node u that finds no argument
def wv(+sg: Nm.Trie<Nv.Sig>, +u: Bk.Term, +es: Gh.G, me: Maybe<&2, List<&2, Word(8n)>>, Z: Cd.Val) -> Cd.Val:
  match me:
    case None{}:
      clo(sg, u, es)
    case Some{k}:
      Cd.Val.pap{k, Nv.Term.is_dead_fun(u), Z}

# the frame of the arguments xs, when there are some
def apf(+sg: Nm.Trie<Nv.Sig>, xs: List<&2, AI>, kf: List<&2, Cd.Frame>) -> List<&2, Cd.Frame>:
  match xs:
    case Nil{}:
      kf
    case Con{_, +rest}:
      +ys = {xs : List<&2, AI>}
      Con{Cd.Frame{Cd.Code.apply{Nv.Pend.is_raw(sdx(ys)), Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, P.en1(plx(sg, ys))}, kf}

# Lemmas
# ------

def dead.fld(r: Bk.Quan, q: Bk.Quan, h: Ki.No(Cd.Quan.is_dead(q))) -> {Cd.Quan.is_dead(r) == Cd.Quan.is_dead(El.Quan.fld(r, q)) : Bool}:
  match r:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      Equal.sym(Bool, Cd.Quan.is_dead(q), False{}, h)
    case Bk.Quan.Q2{}:
      {==}

def live.of(q: Bk.Quan, h: Ki.No(Cd.Quan.is_dead(q))) -> Ki.Yes(El.Quan.live(q)):
  match q:
    case Bk.Quan.Q0{}:
      Ki.ft(Ki.Yes(False{}), h)
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def two.fst(r: Bk.Quan, q: Bk.Quan, b1: Bool, fa: Bool, -fb: Bool, h: Ki.Yes(Bool.or(b1, Bool.or(False{}, Bool.or(Cd.Quan.is_dead(r), fa) && fb)))) ->
  Ki.Yes(Bool.or(b1, Bool.or(Cd.Quan.is_dead(El.Quan.fld(r, q)), fa))):
  match r q b1 fa:
    case _ _ True{} _:
      {==}
    case Bk.Quan.Q0{} _ False{} _:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q0{} False{} _:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q1{} False{} True{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{} False{} True{}:
      {==}
    case Bk.Quan.Q2{} _ False{} True{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q1{} False{} False{}:
      h
    case Bk.Quan.Q1{} Bk.Quan.Q2{} False{} False{}:
      h
    case Bk.Quan.Q2{} _ False{} False{}:
      h

# no fields wait
def not.fl(p: Pn) -> Bool:
  match p:
    case Pn.fds{_, _, _, _}:
      False{}
    case Pn.fld{_, _, _, _, _, _}:
      False{}
    case _:
      True{}

# the two components are arguments
def flat.ok(p: Pn, +Y: List<&2, FI>, +tree: Bool, -ds: List<&2, Bk.Def>, h: POk(p, Y, tree, ds), n: Ki.Yes(not.fl(p))) -> XOk(cat(flat(p), Y), tree, ds):
  match p:
    case Pn.args{_}:
      h
    case Pn.two{+t, +q, +r, +a, +b, _}:
      (_, (+hf, ha, hb), hx) = h
      ((two.fst(r, q, tree && t, Gh.full(a), Gh.full(b), hf), ha), (By.bool(tree && t, b1 => @h2: Ki.Yes(Bool.or(b1, Bool.or(False{}, Gh.or.full(r, a) && Gh.full(b)))) -> Ki.Yes(Bool.or(b1, Gh.or.full(q, b))), h2 => {==}, h2 => Bo.or.r(Cd.Quan.is_dead(q), Gh.full(b), Ki.and.r(Gh.or.full(r, a), Gh.full(b), h2)))(hf), hb), hx)
    case Pn.fds{_, _, _, _}:
      Ki.ff(XOk(cat(flat(p), Y), tree, ds), n)
    case Pn.fld{_, _, _, _, _, _}:
      Ki.ff(XOk(cat(flat(p), Y), tree, ds), n)

# the pending list of the flat arguments
def flat.pl(p: Pn, +Y: List<&2, FI>, +sg: Nm.Trie<Nv.Sig>, -tree: Bool, -ds: List<&2, Bk.Def>, h: POk(p, Y, tree, ds), n: Ki.Yes(not.fl(p))) -> L.ArgsOk(sd(p), pl(sg, p, Y), plx(sg, cat(flat(p), Y))):
  match p:
    case Pn.args{Nil{}}:
      {==}
    case Pn.args{Con{AI{_, _, _}, _}}:
      {==}
    case Pn.two{_, +q, +r, +a, +b, +xs}:
      (+hq, _, _) = h
      +t2 = plx(sg, cat(xs, Y))
      -t3 = N.ar(Cd.Quan.is_dead(q), Gh.val(sg, b), t2)
      -t1 = N.ar(Cd.Quan.is_dead(r), Gh.val(sg, a), N.ar(False{}, Gh.val(sg, b), t2))
      (r, Gh.val(sg, a), Gh.val(sg, b), t2, {==},
        (%dead.fld(r, q, hq) : {t1 == N.ar(_, Gh.val(sg, a), t3) : Cd.Val};
          (%Equal.sym(Bool, Cd.Quan.is_dead(q), False{}, hq) : {t1 == N.ar(Cd.Quan.is_dead(r), Gh.val(sg, a), N.ar(_, Gh.val(sg, b), t2)) : Cd.Val}; {==}
            : {t1 == N.ar(Cd.Quan.is_dead(r), Gh.val(sg, a), t3) : Cd.Val})
          : {t1 == plx(sg, cat(flat(p), Y)) : Cd.Val}))
    case Pn.fds{_, _, _, _}:
      Ki.ff(L.ArgsOk(sd(p), pl(sg, p, Y), plx(sg, ay(Y))), n)
    case Pn.fld{_, _, _, _, _, _}:
      Ki.ff(L.ArgsOk(sd(p), pl(sg, p, Y), plx(sg, ay(Y))), n)

def flat.sd(p: Pn, n: Ki.Yes(not.fl(p))) -> {Nv.Pend.args(sd(p)) == sdx(flat(p)) : List<&2, Nv.Pend>}:
  match p:
    case Pn.args{Nil{}}:
      {==}
    case Pn.args{Con{AI{_, _, _}, _}}:
      {==}
    case Pn.two{_, _, _, _, _, _}:
      {==}
    case Pn.fds{_, _, _, _}:
      Ki.ff({Nv.Pend.args(sd(p)) == Nil{} : List<&2, Nv.Pend>}, n)
    case Pn.fld{_, _, _, _, _, _}:
      Ki.ff({Nv.Pend.args(sd(p)) == Nil{} : List<&2, Nv.Pend>}, n)

def flat.ag(p: Pn, +Y: List<&2, FI>, n: Ki.Yes(not.fl(p))) -> {agx(cat(flat(p), Y)) == ag(p, Y) : List<&2, El.Arg>}:
  match p:
    case Pn.args{_}:
      {==}
    case Pn.two{_, _, _, _, _, _}:
      {==}
    case Pn.fds{_, _, _, _}:
      Ki.ff({agx(ay(Y)) == ag(p, Y) : List<&2, El.Arg>}, n)
    case Pn.fld{_, _, _, _, _, _}:
      Ki.ff({agx(ay(Y)) == ag(p, Y) : List<&2, El.Arg>}, n)

# no argument of Y is raw
def raw.ay(Y: List<&2, FI>) -> {False{} == Nv.Pend.is_raw(sdx(ay(Y))) : Bool}:
  match Y:
    case Nil{}:
      {==}
    case Con{FI{_, _}, +rest}:
      raw.ay(rest)

def raw.cat(xs: List<&2, AI>, +Y: List<&2, FI>) -> {Nv.Pend.is_raw(sdx(xs)) == Nv.Pend.is_raw(sdx(cat(xs, Y))) : Bool}:
  match xs:
    case Nil{}:
      raw.ay(Y)
    case Con{AI{+t, _, _}, +rest}:
      %raw.cat(rest, Y) : {Bool.or(t, Nv.Pend.is_raw(sdx(rest))) == Bool.or(t, _) : Bool}
      {==}

def mn.is(m: Maybe<&2, Nat>) -> Type:
  match m:
    case Some{_}:
      Unit
    case None{}:
      Empty

def mn.no(-X: Type, -n: Nat, e: {None{} == Some{n} : Maybe<&2, Nat>}) -> X:
  Empty.absurd(X, (%Equal.sym(Maybe<&2, Nat>, None{}, Some{n}, e) : mn.is(_); Unit{} : Empty))

# a term that takes no fields gets none
def fit.no(p: Pn, -u: Bk.Term, h: Fit(p, u), e1: {Nv.Mat.fields(u) == None{} : Maybe<&2, Nat>}, e2: {Nv.Mat.fields(Bk.Term.Prj{u}) == None{} : Maybe<&2, Nat>}) -> Ki.Yes(not.fl(p)):
  match p:
    case Pn.args{_}:
      {==}
    case Pn.two{_, _, _, _, _, _}:
      {==}
    case Pn.fds{_, _, +fs, _}:
      mn.no(Ki.Yes(False{}), flen(fs), (%e1 : {_ == Some{flen(fs)} : Maybe<&2, Nat>}; h : {None{} == Some{flen(fs)} : Maybe<&2, Nat>}))
    case Pn.fld{_, _, _, _, +fs, _}:
      mn.no(Ki.Yes(False{}), 1n+flen(fs), (%e2 : {_ == Some{1n+flen(fs)} : Maybe<&2, Nat>}; h : {None{} == Some{1n+flen(fs)} : Maybe<&2, Nat>}))
