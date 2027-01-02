# Calls: a def with fewer arguments than it takes at once
# =======================================================
#
# With at most Fc.Term.lams(v) arguments, K's walk of the def's body v passes only λs
# that take any value, and then waits for the next argument. So the call gives the def
# on these arguments, and it looked into none of them (few).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Naive/proofs/kit.bend as K
import ../../Naive/proofs/pick.bend as P
import ../../Naive/proofs/nodes.bend as N
import ../../Naive/proofs/mask.bend as Mk
import ../../Naive/proofs/arity.bend as Ar
import ../../../Shared/proofs/kit.bend as Kt
import ../../../Shared/proofs/lin.bend as L
import ../../Naive/proofs/ghost.bend as Gh
import ../../Naive/proofs/sigs.bend as Sg
import ../../Face/impl.bend as Fc
import ./den.bend as D
import ./call_on.bend as O
import ./call_defs.bend as Df
import ../../Build/proofs/whole.bend as Bw
import ../../../Shared/proofs/split.bend as By

# Runs
# ----

def Runs(-kd: List<&2, Cd.Def>, -s: Cd.Step, -t: Cd.Step) -> Data:
  Sigma<&2, &2, Nat, n => {Cd.State.run(n, kd, s) == t : Cd.Step}>

def runs.trans(+kd: List<&2, Cd.Def>, +s: Cd.Step, +t: Cd.Step, -u: Cd.Step, a: Runs(kd, s, t), b: Runs(kd, t, u)) -> Runs(kd, s, u):
  (+n, e) = a
  (+m, g) = b
  (Nat.add(n, m), Equal.trans(Cd.Step, Cd.State.run(Nat.add(n, m), kd, s), Cd.State.run(m, kd, Cd.State.run(n, kd, s)), u, K.run_add(n, m, kd, s),
    (%Equal.sym(Cd.Step, Cd.State.run(n, kd, s), t, e) : {Cd.State.run(m, kd, _) == u : Cd.Step}; g : {Cd.State.run(m, kd, Cd.State.run(n, kd, s)) == u : Cd.Step})))

def runs.kr1(+kd: List<&2, Cd.Def>, +s: Cd.Step, +t: Cd.Step, h: K.KR1(kd, s, t)) -> Runs(kd, s, t):
  (+j, e) = h
  (1n+j, K.run.of(1n+j, kd, s, t, 0n, e))

# Arguments
# ---------

# the list r has one argument for each flag of ds, dead or not
def Fits(ds: List<&2, Bool>, -r: Cd.Val) -> Data:
  match ds:
    case Nil{}:
      {r == Cd.Val.nil{} : Cd.Val}
    case Con{+d, rest}:
      Sigma<&2, &2, Cd.Val, x => Sigma<&2, &2, Cd.Val, s => K.P2({r == N.ar(d, x, s) : Cd.Val}, Fits(rest, s))>>

def app(ds: List<&2, Bool>, es: List<&2, Bool>) -> List<&2, Bool>:
  List.append(&2, Bool, ds, es)

def len(ds: List<&2, Bool>) -> Nat:
  List.length(&2, Bool, ds)

# Flags
# -----

def fget(m: Maybe<&2, List<&2, Bool>>) -> List<&2, Bool>:
  match m:
    case Some{ds}:
      ds
    case None{}:
      Nil{}

def flags.no(-X: Type, -ds: List<&2, Bool>, e: {None{} == Some{ds} : Maybe<&2, List<&2, Bool>>}) -> X:
  K.ff(X, Equal.cong(Maybe<&2, List<&2, Bool>>, Bool, m => By.maybe(List<&2, Bool>, m, m2 => Bool, False{}, _ => True{}), None{}, Some{ds}, e))

def hd(ds: List<&2, Bool>, d: Bool) -> Bool:
  match ds:
    case Con{x, _}:
      x
    case Nil{}:
      d

def is_con(ds: List<&2, Bool>) -> Bool:
  match ds:
    case Con{_, _}:
      True{}
    case Nil{}:
      False{}

def con.hd(+d: Bool, -e: Bool, -xs: List<&2, Bool>, -ys: List<&2, Bool>, h: {Con{d, xs} == Con{e, ys} : List<&2, Bool>}) -> {d == e : Bool}:
  Equal.cong(List<&2, Bool>, Bool, z => hd(z, d), Con{d, xs}, Con{e, ys}, h)

def con.tl(-d: Bool, -e: Bool, -xs: List<&2, Bool>, -ys: List<&2, Bool>, h: {Con{d, xs} == Con{e, ys} : List<&2, Bool>}) -> {xs == ys : List<&2, Bool>}:
  Equal.cong(List<&2, Bool>, List<&2, Bool>, z => {\{Con: _ => xs2 => xs2; \{Nil: Nil{}; \{}}} : @ds2: List<&2, Bool> -> List<&2, Bool>}(z), Con{d, xs}, Con{e, ys}, h)

# what the flags of a λ say
def lam.fl(m: Maybe<&2, List<&2, Bool>>, +d: Bool, -e: Bool, -es: List<&2, Bool>, h: {Fc.Flags.lam(d, m) == Some{Con{e, es}} : Maybe<&2, List<&2, Bool>>}) -> K.P2({d == e : Bool}, {m == Some{es} : Maybe<&2, List<&2, Bool>>}):
  match m:
    case Some{+xs}:
      +g = {Equal.cong(Maybe<&2, List<&2, Bool>>, List<&2, Bool>, z => fget(z), Some{Con{d, xs}}, Some{Con{e, es}}, h) : {Con{d, xs} == Con{e, es} : List<&2, Bool>}}
      (con.hd(d, e, xs, es, g), Equal.cong(List<&2, Bool>, Maybe<&2, List<&2, Bool>>, z => Some{z}, xs, es, con.tl(d, e, xs, es, g)))
    case None{}:
      flags.no(K.P2({d == e : Bool}, {m == Some{es} : Maybe<&2, List<&2, Bool>>}), Con{e, es}, h)

def live.of(-xs: List<&2, Bool>, -e: Bool, -es: List<&2, Bool>, h: {Some{Con{False{}, xs}} == Some{Con{e, es}} : Maybe<&2, List<&2, Bool>>}) -> {False{} == e : Bool}:
  Equal.cong(Maybe<&2, List<&2, Bool>>, Bool, z => hd(fget(z), False{}), Some{Con{False{}, xs}}, Some{Con{e, es}}, h)

def mat.fl(a: Maybe<&2, List<&2, Bool>>, b: Maybe<&2, List<&2, Bool>>, -e: Bool, -es: List<&2, Bool>, h: {Fc.Flags.mat(a, b) == Some{Con{e, es}} : Maybe<&2, List<&2, Bool>>}) -> {False{} == e : Bool}:
  match a b:
    case Some{+xs} Some{Con{_, +ys}}:
      live.of(Fc.Flags.min(xs, ys), e, es, h)
    case Some{_} Some{Nil{}}:
      live.of(Nil{}, e, es, h)
    case Some{+xs} None{}:
      live.of(xs, e, es, h)
    case None{} Some{Con{_, +ys}}:
      live.of(ys, e, es, h)
    case None{} Some{Nil{}}:
      live.of(Nil{}, e, es, h)
    case None{} None{}:
      flags.no({False{} == e : Bool}, Con{e, es}, h)

# The walk
# --------

# the term takes the next argument itself
def takes(u: Bk.Term) -> Bool:
  match u:
    case Bk.Term.Lam{_, _}:
      True{}
    case Bk.Term.Prj{_}:
      True{}
    case Bk.Term.Mat{_, _, _}:
      True{}
    case Bk.Term.Efq{}:
      True{}
    case _:
      False{}

def TO(+sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +tn: List<&2, Bool>, u: Bk.Term) -> Nv.Out:
  Nv.Term.out(sg, u, tn, Some{k}, None{}, Nil{})

def Code.with(fd: Bool, c: Cd.Code) -> Cd.Code:
  match fd:
    case True{}:
      Cd.Code.whole(c)
    case False{}:
      c

def Out.with(+fd: Bool, o: Nv.Out) -> Nv.Out:
  match o:
    case Nv.Out{s, c, c1, c2, p}:
      Nv.Out{s, Code.with(fd, c), c1, c2, p}

def lam.code.whole(fd: Bool, q: Bk.Quan, s: List<&2, Bool>, +k: List<&2, Word(8n)>, +c: Cd.Code) ->
  {Code.with(fd, Nv.Lam.code(Some{k}, q, [Nv.Pend.arg{False{}}], s, c)) == Nv.Lam.code(Some{k}, q, [Nv.Pend.arg{False{}}], s, Code.with(fd, c)) : Cd.Code}:
  match fd q s:
    case False{} _ _:
      {==}
    case True{} Bk.Quan.Q0{} Nil{}:
      {==}
    case True{} Bk.Quan.Q0{} Con{True{}, _}:
      {==}
    case True{} Bk.Quan.Q0{} Con{False{}, _}:
      {==}
    case True{} Bk.Quan.Q1{} Nil{}:
      {==}
    case True{} Bk.Quan.Q1{} Con{True{}, _}:
      {==}
    case True{} Bk.Quan.Q1{} Con{False{}, _}:
      {==}
    case True{} Bk.Quan.Q2{} Nil{}:
      {==}
    case True{} Bk.Quan.Q2{} Con{True{}, _}:
      {==}
    case True{} Bk.Quan.Q2{} Con{False{}, _}:
      {==}

# K's walk is at the node of the code o, with the list r of the arguments that are left;
# Z: all arguments
def At(+fd: Bool, +o: Nv.Out, Z: Cd.Val, vs: Cd.Val, r: Cd.Val, fs: List<&2, Cd.Frame>) -> Cd.Step:
  N.St(Code.with(fd, Nv.Out.code(o)), N.en2(Z, P.pick(N.ms(o), vs), r), fs)

def fun.wait(fd: Bool, +dead: Bool, +s: List<&2, Bool>, +c: Cd.Code, +k: List<&2, Word(8n)>, +kd: List<&2, Cd.Def>, +Z: Cd.Val, +vs: Cd.Val, +fs: List<&2, Cd.Frame>) -> Runs(kd, At(fd, Nv.Fun.out(Nil{}, Some{k}, dead, s, c), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, dead, Z}, fs)):
  match fd:
    case True{}:
      (3n, {==})
    case False{}:
      (3n, {==})

# with no argument left, the walk waits at a node; e: the next argument is dead
def wait(u: Bk.Term, +sg: Nm.Trie<Nv.Sig>, +tn: List<&2, Bool>, +k: List<&2, Word(8n)>, +e: Bool, +es: List<&2, Bool>, +fd: Bool, +kd: List<&2, Cd.Def>, +Z: Cd.Val, +vs: Cd.Val, +fs: List<&2, Cd.Frame>, hn: {takes(u) == True{} : Bool},
  hf: {Fc.Term.flags(u) == Some{Con{e, es}} : Maybe<&2, List<&2, Bool>>}) -> Runs(kd, At(fd, TO(sg, k, tn, u), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)):
  match u:
    case Bk.Term.Lam{+q, +b}:
      +ds1 = Nv.Pend.some(Nil{})
      %K.p2.fst({Cd.Quan.is_dead(q) == e : Bool}, {Fc.Term.flags(b) == Some{es} : Maybe<&2, List<&2, Bool>>}, lam.fl(Fc.Term.flags(b), Cd.Quan.is_dead(q), e, es, hf)) : Runs(kd, At(fd, TO(sg, k, tn, u), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, _, Z}, fs))
      {\{Nv.Out: +s => +c => _ => _ => _ => fun.wait(fd, Cd.Quan.is_dead(q), Nv.Mask.tail(s), Nv.Lam.code(Some{k}, q, Nv.Pend.some(Nil{}), s, c), k, kd, Z, vs, fs); \{}} : @o2: Nv.Out -> Runs(kd, At(fd, Nv.Lam.out(Some{k}, Nil{}, q, o2), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, Cd.Quan.is_dead(q), Z}, fs))}(TO(sg, k, Con{Nv.Lam.is_raw(Cd.Quan.is_dead(q), ds1), tn}, b))
    case Bk.Term.Prj{+h}:
      %{\{Some: \{Con: _ => \{Con: _ => +ds => h2 => live.of(ds, e, es, h2); \{Nil: h2 => live.of(Nil{}, e, es, h2); \{}}}; \{Nil: h2 => live.of(Nil{}, e, es, h2); \{}}}; \{None: h2 => flags.no({False{} == e : Bool}, Con{e, es}, h2); \{}}} : @m2: Maybe<&2, List<&2, Bool>> -> @h2: {Fc.Flags.prj(m2) == Some{Con{e, es}} : Maybe<&2, List<&2, Bool>>} -> {False{} == e : Bool}}(Fc.Term.flags(h), hf) : Runs(kd, At(fd, TO(sg, k, tn, u), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, _, Z}, fs))
      {\{Nv.Out: +s2 => +c2 => _ => _ => _ => fun.wait(fd, False{}, s2, Nv.Prj.code(Nv.Pend.some(Nil{}), c2), k, kd, Z, vs, fs); \{}} : @o3: Nv.Out -> Runs(kd, At(fd, Nv.Prj.out(Some{k}, Nil{}, o3), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, False{}, Z}, fs))}(Nv.Term.out(sg, h, tn, Some{k}, None{}, Nv.Prj.rest(Nv.Pend.some(Nil{}))))
    case Bk.Term.Mat{+j, +h, +m}:
      +ds1 = Nv.Pend.some(Nil{})
      +o = Nv.Mat.mode(ds1, Nv.Mat.fields(h))
      %mat.fl(Fc.Term.flags(h), Fc.Term.flags(m), e, es, hf) : Runs(kd, At(fd, TO(sg, k, tn, u), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, _, Z}, fs))
      {\{Nv.Out: +sh => +ch => _ => _ => _ => \{Nv.Out: +sm => +cm => _ => _ => _ => fun.wait(fd, False{}, Nv.Mat.needs(o, sh, sm), Nv.Mat.code(Some{k}, o, j, Nv.Pend.some(Nil{}), sh, ch, sm, cm), k, kd, Z, vs, fs); \{}}; \{}} : @h3: Nv.Out -> @m3: Nv.Out -> Runs(kd, At(fd, Nv.Mat.out(Some{k}, Nil{}, o, j, h3, m3), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, False{}, Z}, fs))}(Nv.Term.out(sg, h, tn, Some{k}, None{}, Nv.Mat.hit(o, ds1)), Nv.Term.out(sg, m, tn, Some{k}, None{}, Nv.Mat.miss(o, ds1)))
    case Bk.Term.Efq{}:
      flags.no(Runs(kd, At(fd, TO(sg, k, tn, u), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), Con{e, es}, hf)
    case Bk.Term.Var{_}:
      K.ff(Runs(kd, At(fd, TO(sg, k, tn, u), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), hn)
    case Bk.Term.Ref{_}:
      K.ff(Runs(kd, At(fd, TO(sg, k, tn, u), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), hn)
    case Bk.Term.Ann{_, _}:
      K.ff(Runs(kd, At(fd, TO(sg, k, tn, u), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), hn)
    case Bk.Term.Let{_, _, _}:
      K.ff(Runs(kd, At(fd, TO(sg, k, tn, u), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), hn)
    case Bk.Term.Typ{_}:
      K.ff(Runs(kd, At(fd, TO(sg, k, tn, u), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), hn)
    case Bk.Term.Min{_, _}:
      K.ff(Runs(kd, At(fd, TO(sg, k, tn, u), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), hn)
    case Bk.Term.All{_, _, _}:
      K.ff(Runs(kd, At(fd, TO(sg, k, tn, u), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), hn)
    case Bk.Term.App{_, _, _}:
      K.ff(Runs(kd, At(fd, TO(sg, k, tn, u), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), hn)
    case Bk.Term.Sig{_, _, _}:
      K.ff(Runs(kd, At(fd, TO(sg, k, tn, u), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), hn)
    case Bk.Term.Tup{_, _, _}:
      K.ff(Runs(kd, At(fd, TO(sg, k, tn, u), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), hn)
    case Bk.Term.Enu{_}:
      K.ff(Runs(kd, At(fd, TO(sg, k, tn, u), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), hn)
    case Bk.Term.Lab{_}:
      K.ff(Runs(kd, At(fd, TO(sg, k, tn, u), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), hn)
    case Bk.Term.Eql{_, _, _}:
      K.ff(Runs(kd, At(fd, TO(sg, k, tn, u), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), hn)
    case Bk.Term.Rfl{}:
      K.ff(Runs(kd, At(fd, TO(sg, k, tn, u), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), hn)
    case Bk.Term.Rwt{_, _, _}:
      K.ff(Runs(kd, At(fd, TO(sg, k, tn, u), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), hn)

def is_two(q: Bk.Quan) -> Bool:
  match q:
    case Bk.Quan.Q2{}:
      True{}
    case _:
      False{}

def fits.any(q: Bk.Quan, -x: Cd.Val, h: {is_two(q) == False{} : Bool}) -> {N.fits(q, x) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      K.ft({Cd.Val.is_data(x) == True{} : Bool}, h)

# n arguments fit after the λ of q and b
def More(-q: Bk.Quan, -b: Bk.Term, -n: Nat) -> Data:
  K.P2({is_two(q) == False{} : Bool}, K.P2({takes(b) == True{} : Bool}, {Nat.is_le(n, Fc.Term.lams(b)) == True{} : Bool}))

def more.q(-q: Bk.Quan, -b: Bk.Term, -n: Nat, +h: More(q, b, n)) -> {is_two(q) == False{} : Bool}:
  (+a, _) = h
  a

def more.b(-q: Bk.Quan, -b: Bk.Term, -n: Nat, +h: More(q, b, n)) -> {takes(b) == True{} : Bool}:
  (_, +a, _) = h
  a

def more.n(-q: Bk.Quan, -b: Bk.Term, -n: Nat, +h: More(q, b, n)) -> {Nat.is_le(n, Fc.Term.lams(b)) == True{} : Bool}:
  (_, _, +a) = h
  a

def le.zero(-X: Type, -n: Nat, h: {Nat.is_le(1n+n, 0n) == True{} : Bool}) -> X:
  K.ff(X, h)

def lams.s(q: Bk.Quan, b: Bk.Term, +n: Nat, h: {Nat.is_le(1n+n, Fc.Term.lams(Bk.Term.Lam{q, b})) == True{} : Bool}) -> More(q, b, n):
  match q b:
    case Bk.Quan.Q0{} Bk.Term.Var{+t0}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q0{} Bk.Term.Ref{+t0}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q0{} Bk.Term.Ann{+t0, +t1}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q0{} Bk.Term.Let{+t0, +t1, +t2}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q0{} Bk.Term.Typ{+t0}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q0{} Bk.Term.Min{+t0, +t1}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q0{} Bk.Term.All{+t0, +t1, +t2}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q0{} Bk.Term.Lam{_, _}:
      ({==}, {==}, h)
    case Bk.Quan.Q0{} Bk.Term.App{+t0, +t1, +t2}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q0{} Bk.Term.Sig{+t0, +t1, +t2}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q0{} Bk.Term.Tup{+t0, +t1, +t2}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q0{} Bk.Term.Prj{_}:
      ({==}, {==}, h)
    case Bk.Quan.Q0{} Bk.Term.Enu{+t0}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q0{} Bk.Term.Lab{+t0}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q0{} Bk.Term.Mat{_, _, _}:
      ({==}, {==}, h)
    case Bk.Quan.Q0{} Bk.Term.Efq{}:
      ({==}, {==}, h)
    case Bk.Quan.Q0{} Bk.Term.Eql{+t0, +t1, +t2}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q0{} Bk.Term.Rfl{}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q0{} Bk.Term.Rwt{+t0, +t1, +t2}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q1{} Bk.Term.Var{+t0}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q1{} Bk.Term.Ref{+t0}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q1{} Bk.Term.Ann{+t0, +t1}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q1{} Bk.Term.Let{+t0, +t1, +t2}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q1{} Bk.Term.Typ{+t0}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q1{} Bk.Term.Min{+t0, +t1}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q1{} Bk.Term.All{+t0, +t1, +t2}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q1{} Bk.Term.Lam{_, _}:
      ({==}, {==}, h)
    case Bk.Quan.Q1{} Bk.Term.App{+t0, +t1, +t2}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q1{} Bk.Term.Sig{+t0, +t1, +t2}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q1{} Bk.Term.Tup{+t0, +t1, +t2}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q1{} Bk.Term.Prj{_}:
      ({==}, {==}, h)
    case Bk.Quan.Q1{} Bk.Term.Enu{+t0}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q1{} Bk.Term.Lab{+t0}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q1{} Bk.Term.Mat{_, _, _}:
      ({==}, {==}, h)
    case Bk.Quan.Q1{} Bk.Term.Efq{}:
      ({==}, {==}, h)
    case Bk.Quan.Q1{} Bk.Term.Eql{+t0, +t1, +t2}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q1{} Bk.Term.Rfl{}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q1{} Bk.Term.Rwt{+t0, +t1, +t2}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q2{} Bk.Term.Var{+t0}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q2{} Bk.Term.Ref{+t0}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q2{} Bk.Term.Ann{+t0, +t1}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q2{} Bk.Term.Let{+t0, +t1, +t2}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q2{} Bk.Term.Typ{+t0}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q2{} Bk.Term.Min{+t0, +t1}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q2{} Bk.Term.All{+t0, +t1, +t2}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q2{} Bk.Term.Lam{+t0, +t1}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q2{} Bk.Term.App{+t0, +t1, +t2}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q2{} Bk.Term.Sig{+t0, +t1, +t2}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q2{} Bk.Term.Tup{+t0, +t1, +t2}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q2{} Bk.Term.Prj{+t0}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q2{} Bk.Term.Enu{+t0}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q2{} Bk.Term.Lab{+t0}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q2{} Bk.Term.Mat{+t0, +t1, +t2}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q2{} Bk.Term.Efq{}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q2{} Bk.Term.Eql{+t0, +t1, +t2}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q2{} Bk.Term.Rfl{}:
      le.zero(More(q, b, n), n, h)
    case Bk.Quan.Q2{} Bk.Term.Rwt{+t0, +t1, +t2}:
      le.zero(More(q, b, n), n, h)

# K's walk of the node u with the list r of arguments, which has the flags ds; e: the
# argument after them is dead
def walk(ds: List<&2, Bool>, u: Bk.Term, +e: Bool, +es: List<&2, Bool>, +sg: Nm.Trie<Nv.Sig>, +tn: List<&2, Bool>, +k: List<&2, Word(8n)>, +fd: Bool, +kd: List<&2, Cd.Def>, +Z: Cd.Val, +vs: Cd.Val, +r: Cd.Val, +fs: List<&2, Cd.Frame>,
  hn: {takes(u) == True{} : Bool}, hf: {Fc.Term.flags(u) == Some{app(ds, Con{e, es})} : Maybe<&2, List<&2, Bool>>}, hl: {Nat.is_le(len(ds), Fc.Term.lams(u)) == True{} : Bool}, +hr: Fits(ds, r)) -> Runs(kd, At(fd, TO(sg, k, tn, u), Z, vs, r, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)):
  match ds u:
    case Nil{} +u0:
      %Equal.sym(Cd.Val, r, Cd.Val.nil{}, hr) : Runs(kd, At(fd, TO(sg, k, tn, u0), Z, vs, _, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs))
      wait(u0, sg, tn, k, e, es, fd, kd, Z, vs, fs, hn, hf)
    case Con{+d, +rest} Bk.Term.Lam{+q, +b}:
      (+x, +s, +er, +hs) = hr
      +m = {lams.s(q, b, len(rest), hl) : More(q, b, len(rest))}
      +hh = {lam.fl(Fc.Term.flags(b), Cd.Quan.is_dead(q), d, app(rest, Con{e, es}), hf) : K.P2({Cd.Quan.is_dead(q) == d : Bool}, {Fc.Term.flags(b) == Some{app(rest, Con{e, es})} : Maybe<&2, List<&2, Bool>>})}
      +o = TO(sg, k, Con{Nv.Lam.is_raw(Cd.Quan.is_dead(q), Nv.Pend.some(Nil{})), tn}, b)
      %Equal.sym(Cd.Val, r, N.ar(d, x, s), er) : Runs(kd, At(fd, Nv.Lam.out(Some{k}, Nil{}, q, o), Z, vs, _, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs))
      %K.p2.fst({Cd.Quan.is_dead(q) == d : Bool}, {Fc.Term.flags(b) == Some{app(rest, Con{e, es})} : Maybe<&2, List<&2, Bool>>}, hh) : Runs(kd, At(fd, Nv.Lam.out(Some{k}, Nil{}, q, o), Z, vs, N.ar(_, x, s), fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs))
      runs.trans(kd, At(fd, Nv.Lam.out(Some{k}, Nil{}, q, o), Z, vs, N.ar(Cd.Quan.is_dead(q), x, s), fs), At(fd, o, Z, Cd.Val.con{x, vs}, s, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs),
        {\{Nv.Out: +s3 => +c => +c1 => +c2 => +p => (+o1 = {Nv.Out{s3, c, c1, c2, p} : Nv.Out}; +a = {[Nv.Pend.arg{False{}}] : List<&2, Nv.Pend>}; +s0 = At(fd, Nv.Lam.out(Some{k}, Nil{}, q, o1), Z, vs, N.ar(Cd.Quan.is_dead(q), x, s), fs); +s1 = At(fd, Nv.Lam.out(Some{k}, a, q, o1), Z, vs, N.ar(Cd.Quan.is_dead(q), x, s), fs); +s2 = At(fd, o1, Z, Cd.Val.con{x, vs}, s, fs); runs.trans(kd, s0, s1, s2, By.bool(fd, fd2 => Runs(kd, N.St(Code.with(fd2, Nv.Out.code(Nv.Fun.out(Nil{}, Some{k}, Cd.Quan.is_dead(q), Nv.Mask.tail(s3), Nv.Lam.code(Some{k}, q, a, s3, c)))), N.en2(Z, P.pick(Nv.Mask.tail(s3), vs), N.ar(Cd.Quan.is_dead(q), x, s)), fs), N.St(Code.with(fd2, Nv.Lam.code(Some{k}, q, a, s3, c)), N.en2(Z, P.pick(Nv.Mask.tail(s3), vs), N.ar(Cd.Quan.is_dead(q), x, s)), fs)), (1n, {==}), (1n, {==})), (%Equal.sym(Cd.Code, Code.with(fd, Nv.Lam.code(Some{k}, q, a, s3, c)), Nv.Lam.code(Some{k}, q, a, s3, Code.with(fd, c)), lam.code.whole(fd, q, s3, k, c)) : Runs(kd, N.St(_, N.en2(Z, P.pick(Nv.Mask.tail(s3), vs), N.ar(Cd.Quan.is_dead(q), x, s)), fs), s2); runs.kr1(kd, N.St(Nv.Out.code(Nv.Lam.out(Some{k}, a, q, Out.with(fd, o1))), N.en2(Z, P.pick(Nv.Mask.tail(s3), vs), N.ar(Cd.Quan.is_dead(q), x, s)), fs), s2, N.lam.arg(Some{k}, Z, q, False{}, Nil{}, Out.with(fd, o1), kd, x, s, vs, fs, fits.any(q, x, more.q(q, b, len(rest), m)))) : Runs(kd, s1, s2)))); \{}} : @o2: Nv.Out -> Runs(kd, At(fd, Nv.Lam.out(Some{k}, Nil{}, q, o2), Z, vs, N.ar(Cd.Quan.is_dead(q), x, s), fs), At(fd, o2, Z, Cd.Val.con{x, vs}, s, fs))}(o),
        walk(rest, b, e, es, sg, Con{Nv.Lam.is_raw(Cd.Quan.is_dead(q), Nv.Pend.some(Nil{})), tn}, k, fd, kd, Z, Cd.Val.con{x, vs}, s, fs, more.b(q, b, len(rest), m), K.p2.snd({Cd.Quan.is_dead(q) == d : Bool}, {Fc.Term.flags(b) == Some{app(rest, Con{e, es})} : Maybe<&2, List<&2, Bool>>}, hh), more.n(q, b, len(rest), m), hs))
    case Con{_, +rest} Bk.Term.Var{+t0}:
      le.zero(Runs(kd, At(fd, TO(sg, k, tn, u), Z, vs, r, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), len(rest), hl)
    case Con{_, +rest} Bk.Term.Ref{+t0}:
      le.zero(Runs(kd, At(fd, TO(sg, k, tn, u), Z, vs, r, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), len(rest), hl)
    case Con{_, +rest} Bk.Term.Ann{+t0, +t1}:
      le.zero(Runs(kd, At(fd, TO(sg, k, tn, u), Z, vs, r, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), len(rest), hl)
    case Con{_, +rest} Bk.Term.Let{+t0, +t1, +t2}:
      le.zero(Runs(kd, At(fd, TO(sg, k, tn, u), Z, vs, r, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), len(rest), hl)
    case Con{_, +rest} Bk.Term.Typ{+t0}:
      le.zero(Runs(kd, At(fd, TO(sg, k, tn, u), Z, vs, r, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), len(rest), hl)
    case Con{_, +rest} Bk.Term.Min{+t0, +t1}:
      le.zero(Runs(kd, At(fd, TO(sg, k, tn, u), Z, vs, r, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), len(rest), hl)
    case Con{_, +rest} Bk.Term.All{+t0, +t1, +t2}:
      le.zero(Runs(kd, At(fd, TO(sg, k, tn, u), Z, vs, r, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), len(rest), hl)
    case Con{_, +rest} Bk.Term.App{+t0, +t1, +t2}:
      le.zero(Runs(kd, At(fd, TO(sg, k, tn, u), Z, vs, r, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), len(rest), hl)
    case Con{_, +rest} Bk.Term.Sig{+t0, +t1, +t2}:
      le.zero(Runs(kd, At(fd, TO(sg, k, tn, u), Z, vs, r, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), len(rest), hl)
    case Con{_, +rest} Bk.Term.Tup{+t0, +t1, +t2}:
      le.zero(Runs(kd, At(fd, TO(sg, k, tn, u), Z, vs, r, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), len(rest), hl)
    case Con{_, +rest} Bk.Term.Prj{+t0}:
      le.zero(Runs(kd, At(fd, TO(sg, k, tn, u), Z, vs, r, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), len(rest), hl)
    case Con{_, +rest} Bk.Term.Enu{+t0}:
      le.zero(Runs(kd, At(fd, TO(sg, k, tn, u), Z, vs, r, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), len(rest), hl)
    case Con{_, +rest} Bk.Term.Lab{+t0}:
      le.zero(Runs(kd, At(fd, TO(sg, k, tn, u), Z, vs, r, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), len(rest), hl)
    case Con{_, +rest} Bk.Term.Mat{+t0, +t1, +t2}:
      le.zero(Runs(kd, At(fd, TO(sg, k, tn, u), Z, vs, r, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), len(rest), hl)
    case Con{_, +rest} Bk.Term.Efq{}:
      le.zero(Runs(kd, At(fd, TO(sg, k, tn, u), Z, vs, r, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), len(rest), hl)
    case Con{_, +rest} Bk.Term.Eql{+t0, +t1, +t2}:
      le.zero(Runs(kd, At(fd, TO(sg, k, tn, u), Z, vs, r, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), len(rest), hl)
    case Con{_, +rest} Bk.Term.Rfl{}:
      le.zero(Runs(kd, At(fd, TO(sg, k, tn, u), Z, vs, r, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), len(rest), hl)
    case Con{_, +rest} Bk.Term.Rwt{+t0, +t1, +t2}:
      le.zero(Runs(kd, At(fd, TO(sg, k, tn, u), Z, vs, r, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), len(rest), hl)

# a list goes on after its first n flags
def take.app(pr: List<&2, Bool>, n: Nat, xs: List<&2, Bool>, +e: Bool, +es: List<&2, Bool>, +h: {Fc.Flags.take(n, xs) == app(pr, Con{e, es}) : List<&2, Bool>}) -> Sigma<&2, &2, List<&2, Bool>, fs => {xs == app(pr, Con{e, fs}) : List<&2, Bool>}>:
  match pr n xs:
    case Nil{} 1n++p Con{+x, +ys}:
      (ys, Equal.cong(Bool, List<&2, Bool>, z => Con{z, ys}, x, e, con.hd(x, e, Fc.Flags.take(p, ys), es, h)))
    case Nil{} 0n +ys:
      K.ff(Sigma<&2, &2, List<&2, Bool>, fs => {ys == Con{e, fs} : List<&2, Bool>}>, Equal.cong(List<&2, Bool>, Bool, z => is_con(z), pr, Con{e, es}, h))
    case Nil{} 1n+_ Nil{}:
      K.ff(Sigma<&2, &2, List<&2, Bool>, fs => {pr == Con{e, fs} : List<&2, Bool>}>, Equal.cong(List<&2, Bool>, Bool, z => is_con(z), pr, Con{e, es}, h))
    case Con{+d, +pr2} 1n++p Con{+x, +ys}:
      {\{Tuple: +fs2 => g => (fs2, (%Equal.sym(Bool, x, d, con.hd(x, d, Fc.Flags.take(p, ys), app(pr2, Con{e, es}), h)) : {Con{_, ys} == Con{d, app(pr2, Con{e, fs2})} : List<&2, Bool>}; Equal.cong(List<&2, Bool>, List<&2, Bool>, z2 => Con{d, z2}, ys, app(pr2, Con{e, fs2}), g) : {Con{x, ys} == Con{d, app(pr2, Con{e, fs2})} : List<&2, Bool>})); \{}} : @h2: Sigma<&2, &2, List<&2, Bool>, fs3 => {ys == app(pr2, Con{e, fs3}) : List<&2, Bool>}> -> Sigma<&2, &2, List<&2, Bool>, fs3 => {Con{x, ys} == Con{d, app(pr2, Con{e, fs3})} : List<&2, Bool>}>}(take.app(pr2, p, ys, e, es, con.tl(x, d, Fc.Flags.take(p, ys), app(pr2, Con{e, es}), h)))
    case Con{+d, +pr2} 0n +ys:
      K.ff(Sigma<&2, &2, List<&2, Bool>, fs => {ys == Con{d, app(pr2, Con{e, fs})} : List<&2, Bool>}>, Equal.cong(List<&2, Bool>, Bool, z => is_con(z), Nil{}, Con{d, app(pr2, Con{e, es})}, h))
    case Con{+d, +pr2} 1n+_ Nil{}:
      K.ff(Sigma<&2, &2, List<&2, Bool>, fs => {xs == Con{d, app(pr2, Con{e, fs})} : List<&2, Bool>}>, Equal.cong(List<&2, Bool>, Bool, z => is_con(z), xs, Con{d, app(pr2, Con{e, es})}, h))

# the call starts the walk
def Called(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +xs: Cd.Val, +e: Bool) -> Data:
  Runs(Bw.Book.made(ds), N.St(Code.with(Bw.Book.found(ds), Gh.dcode(Nv.Sigs.of(ds), k, v)), P.en1(xs), Nil{}), Cd.Step.done{Cd.Val.pap{k, e, xs}})

def called(v: Bk.Term, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bool, +pr: List<&2, Bool>, +e: Bool, +es: List<&2, Bool>, +xs: Cd.Val, +hl: {Nat.is_le(1n+len(pr), Fc.Term.lams(v)) == True{} : Bool},
  +ha: {Fc.Flags.first(Nv.Term.is_dead_fun(v), Fc.Term.flags(v)) == Con{d, app(pr, Con{e, es})} : List<&2, Bool>}, +hx: Fits(Con{d, pr}, xs)) -> Called(ds, k, v, xs, e):
  match v:
    case Bk.Term.Lam{+q, +b}:
      (+x, +s, +ex, +hs) = hx
      +hh = {By.maybe(List<&2, Bool>, Fc.Term.flags(b), m => @+h: {Fc.Flags.first(Cd.Quan.is_dead(q), Fc.Flags.lam(Cd.Quan.is_dead(q), m)) == Con{d, app(pr, Con{e, es})} : List<&2, Bool>} -> K.P2({Cd.Quan.is_dead(q) == d : Bool}, Sigma<&2, &2, List<&2, Bool>, fs2 => {m == Some{app(pr, Con{e, fs2})} : Maybe<&2, List<&2, Bool>>}>), +h => K.ft(K.P2({Cd.Quan.is_dead(q) == d : Bool}, Sigma<&2, &2, List<&2, Bool>, fs2 => {None{} == Some{app(pr, Con{e, fs2})} : Maybe<&2, List<&2, Bool>>}>), Equal.trans(Bool, True{}, is_con(app(pr, Con{e, es})), False{}, Equal.sym(Bool, is_con(app(pr, Con{e, es})), True{}, {\{Nil: {==}; \{Con: _ => _ => {==}; \{}}} : @pr2: List<&2, Bool> -> {is_con(app(pr2, Con{e, es})) == True{} : Bool}}(pr)), Equal.cong(List<&2, Bool>, Bool, z => is_con(z), app(pr, Con{e, es}), Nil{}, Equal.sym(List<&2, Bool>, Nil{}, app(pr, Con{e, es}), con.tl(Cd.Quan.is_dead(q), d, Nil{}, app(pr, Con{e, es}), h))))), +xs2 => +h => {\{Tuple: +fs3 => g => (con.hd(Cd.Quan.is_dead(q), d, Fc.Flags.take(Nat.sub(Nv.Sig.limit(), 1n), xs2), app(pr, Con{e, es}), h), (fs3, Equal.cong(List<&2, Bool>, Maybe<&2, List<&2, Bool>>, z2 => Some{z2}, xs2, app(pr, Con{e, fs3}), g))); \{}} : @h2: Sigma<&2, &2, List<&2, Bool>, fs4 => {xs2 == app(pr, Con{e, fs4}) : List<&2, Bool>}> -> K.P2({Cd.Quan.is_dead(q) == d : Bool}, Sigma<&2, &2, List<&2, Bool>, fs4 => {Some{xs2} == Some{app(pr, Con{e, fs4})} : Maybe<&2, List<&2, Bool>>}>)}(take.app(pr, Nat.sub(Nv.Sig.limit(), 1n), xs2, e, es, con.tl(Cd.Quan.is_dead(q), d, Fc.Flags.take(Nat.sub(Nv.Sig.limit(), 1n), xs2), app(pr, Con{e, es}), h))))(ha) : K.P2({Cd.Quan.is_dead(q) == d : Bool}, Sigma<&2, &2, List<&2, Bool>, fs => {Fc.Term.flags(b) == Some{app(pr, Con{e, fs})} : Maybe<&2, List<&2, Bool>>}>)}
      %Equal.sym(Cd.Val, xs, N.ar(d, x, s), ex) : Called(ds, k, v, _, e)
      %K.p2.fst({Cd.Quan.is_dead(q) == d : Bool}, Sigma<&2, &2, List<&2, Bool>, fs => {Fc.Term.flags(b) == Some{app(pr, Con{e, fs})} : Maybe<&2, List<&2, Bool>>}>, hh) : Called(ds, k, v, N.ar(_, x, s), e)
      {\{Tuple: +fs5 => +hf => (+sg = Nv.Sigs.of(ds); +fd = Bw.Book.found(ds); +kd = Bw.Book.made(ds); +Z = N.ar(Cd.Quan.is_dead(q), x, s); +tn = {[Nv.Lam.is_raw(Cd.Quan.is_dead(q), Nv.Pend.some(Nil{}))] : List<&2, Bool>}; +o = TO(sg, k, tn, b); +a = {[Nv.Pend.arg{False{}}] : List<&2, Nv.Pend>}; +ol = Nv.Lam.out(Some{k}, a, q, o); +t02 = N.St(Code.with(fd, Gh.dcode(sg, k, Bk.Term.Lam{q, b})), P.en1(Z), Nil{}); +t22 = At(fd, o, Z, Cd.Val.con{x, Cd.Val.nil{}}, s, Nil{}); runs.trans(kd, t02, N.St(Code.with(fd, Nv.Out.code(ol)), N.en2(Z, Cd.Val.nil{}, Z), Nil{}), Cd.Step.done{Cd.Val.pap{k, e, Z}}, By.bool(fd, fd2 => Runs(kd, N.St(Code.with(fd2, Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.loc{0n}, Cd.Atom.loc{0n}], Nv.Out.code(ol)}), P.en1(Z), Nil{}), N.St(Code.with(fd2, Nv.Out.code(ol)), N.en2(Z, Cd.Val.nil{}, Z), Nil{})), (1n, {==}), (1n, {==})), runs.trans(kd, N.St(Code.with(fd, Nv.Out.code(ol)), N.en2(Z, Cd.Val.nil{}, Z), Nil{}), t22, Cd.Step.done{Cd.Val.pap{k, e, Z}}, (%Mk.le.pick(N.ms(ol), Mk.ms.le(Bk.Term.Lam{q, b}, sg, Nil{}, Some{k}, None{}, a)) : Runs(kd, N.St(Code.with(fd, Nv.Out.code(ol)), N.en2(Z, _, Z), Nil{}), t22); {\{Nv.Out: +ms => +c => +c1 => +c2 => +p => (+o1 = {Nv.Out{ms, c, c1, c2, p} : Nv.Out}; +a2 = {[Nv.Pend.arg{False{}}] : List<&2, Nv.Pend>}; +s2 = At(fd, o1, Z, Cd.Val.con{x, Cd.Val.nil{}}, s, Nil{}); %Equal.sym(Cd.Code, Code.with(fd, Nv.Lam.code(Some{k}, q, a2, ms, c)), Nv.Lam.code(Some{k}, q, a2, ms, Code.with(fd, c)), lam.code.whole(fd, q, ms, k, c)) : Runs(kd, N.St(_, N.en2(Z, P.pick(Nv.Mask.tail(ms), Cd.Val.nil{}), N.ar(Cd.Quan.is_dead(q), x, s)), Nil{}), s2); runs.kr1(kd, N.St(Nv.Out.code(Nv.Lam.out(Some{k}, a2, q, Out.with(fd, o1))), N.en2(Z, P.pick(Nv.Mask.tail(ms), Cd.Val.nil{}), N.ar(Cd.Quan.is_dead(q), x, s)), Nil{}), s2, N.lam.arg(Some{k}, Z, q, False{}, Nil{}, Out.with(fd, o1), kd, x, s, Cd.Val.nil{}, Nil{}, fits.any(q, x, more.q(q, b, len(pr), lams.s(q, b, len(pr), hl)))))); \{}} : @o2: Nv.Out -> Runs(kd, At(fd, Nv.Lam.out(Some{k}, [Nv.Pend.arg{False{}}], q, o2), Z, Cd.Val.nil{}, N.ar(Cd.Quan.is_dead(q), x, s), Nil{}), At(fd, o2, Z, Cd.Val.con{x, Cd.Val.nil{}}, s, Nil{}))}(o) : Runs(kd, N.St(Code.with(fd, Nv.Out.code(ol)), N.en2(Z, Cd.Val.nil{}, Z), Nil{}), t22)), walk(pr, b, e, fs5, sg, tn, k, fd, kd, Z, Cd.Val.con{x, Cd.Val.nil{}}, s, Nil{}, more.b(q, b, len(pr), lams.s(q, b, len(pr), hl)), hf, more.n(q, b, len(pr), lams.s(q, b, len(pr), hl)), hs)))); \{}} : @h3: Sigma<&2, &2, List<&2, Bool>, fs6 => {Fc.Term.flags(b) == Some{app(pr, Con{e, fs6})} : Maybe<&2, List<&2, Bool>>}> -> Called(ds, k, Bk.Term.Lam{q, b}, N.ar(Cd.Quan.is_dead(q), x, s), e)}(K.p2.snd({Cd.Quan.is_dead(q) == d : Bool}, Sigma<&2, &2, List<&2, Bool>, fs => {Fc.Term.flags(b) == Some{app(pr, Con{e, fs})} : Maybe<&2, List<&2, Bool>>}>, hh))
    case Bk.Term.Var{+t0}:
      le.zero(Called(ds, k, v, xs, e), len(pr), hl)
    case Bk.Term.Ref{+t0}:
      le.zero(Called(ds, k, v, xs, e), len(pr), hl)
    case Bk.Term.Ann{+t0, +t1}:
      le.zero(Called(ds, k, v, xs, e), len(pr), hl)
    case Bk.Term.Let{+t0, +t1, +t2}:
      le.zero(Called(ds, k, v, xs, e), len(pr), hl)
    case Bk.Term.Typ{+t0}:
      le.zero(Called(ds, k, v, xs, e), len(pr), hl)
    case Bk.Term.Min{+t0, +t1}:
      le.zero(Called(ds, k, v, xs, e), len(pr), hl)
    case Bk.Term.All{+t0, +t1, +t2}:
      le.zero(Called(ds, k, v, xs, e), len(pr), hl)
    case Bk.Term.App{+t0, +t1, +t2}:
      le.zero(Called(ds, k, v, xs, e), len(pr), hl)
    case Bk.Term.Sig{+t0, +t1, +t2}:
      le.zero(Called(ds, k, v, xs, e), len(pr), hl)
    case Bk.Term.Tup{+t0, +t1, +t2}:
      le.zero(Called(ds, k, v, xs, e), len(pr), hl)
    case Bk.Term.Prj{+t0}:
      le.zero(Called(ds, k, v, xs, e), len(pr), hl)
    case Bk.Term.Enu{+t0}:
      le.zero(Called(ds, k, v, xs, e), len(pr), hl)
    case Bk.Term.Lab{+t0}:
      le.zero(Called(ds, k, v, xs, e), len(pr), hl)
    case Bk.Term.Mat{+t0, +t1, +t2}:
      le.zero(Called(ds, k, v, xs, e), len(pr), hl)
    case Bk.Term.Efq{}:
      le.zero(Called(ds, k, v, xs, e), len(pr), hl)
    case Bk.Term.Eql{+t0, +t1, +t2}:
      le.zero(Called(ds, k, v, xs, e), len(pr), hl)
    case Bk.Term.Rfl{}:
      le.zero(Called(ds, k, v, xs, e), len(pr), hl)
    case Bk.Term.Rwt{+t0, +t1, +t2}:
      le.zero(Called(ds, k, v, xs, e), len(pr), hl)

# the arguments that a def takes before it looks into one
def Info.few(i: Fc.Info) -> Nat:
  match i:
    case Fc.Info{_, w, _, _, _}:
      w

def Info.flags(i: Fc.Info) -> List<&2, Bool>:
  Fc.Info.args(Some{i})

def lt.le(m: Nat, n: Nat, h: {Nat.is_lt(m, n) == True{} : Bool}) -> {Nat.is_le(1n+m, n) == True{} : Bool}:
  match m n:
    case +m0 0n:
      Ar.lt0({Nat.is_le(1n+m0, 0n) == True{} : Bool}, m0, h)
    case 0n 1n++q:
      Kt.le.of_zero(q)
    case 1n+p 1n+q:
      lt.le(p, q, h)

# FACT 1c: the call of the def k with the arguments xs, of the flags d and pr, gives k on
# them, when there are at most as many as Build says, and k takes more: e says whether the
# next one is dead
def few(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -i: Fc.Info, +h: {D.Info.of(ds, k) == Some{i} : Maybe<&2, Fc.Info>}, +d: Bool, +pr: List<&2, Bool>, +e: Bool, +es: List<&2, Bool>, +ha: {Info.flags(i) == Con{d, app(pr, Con{e, es})} : List<&2, Bool>},
  +hw: {Nat.is_lt(len(pr), Info.few(i)) == True{} : Bool}, +xs: Cd.Val, +hx: Fits(Con{d, pr}, xs), +kf: List<&2, Cd.Frame>) -> O.Gets(Bw.Book.made(ds), Cd.Step.call(Cd.Def.find(Bw.Book.made(ds), k), xs, kf), Cd.Val.pap{k, e, xs}, kf):
  {\{Df.Found.none: _ => g => Df.info.no(O.Gets(Bw.Book.made(ds), Cd.Step.call(Cd.Def.find(Bw.Book.made(ds), k), xs, kf), Cd.Val.pap{k, e, xs}, kf), i, Equal.trans(Maybe<&2, Fc.Info>, None{}, D.Info.of(ds, k), Some{i}, Equal.sym(Maybe<&2, Fc.Info>, D.Info.of(ds, k), None{}, g), h)); \{Df.Found.def: +v => +b => _ => g => (+j = Df.info(ds, k, v); +ij = {Df.info.inj(j, i, Equal.trans(Maybe<&2, Fc.Info>, Some{j}, D.Info.of(ds, k), Some{i}, Equal.sym(Maybe<&2, Fc.Info>, D.Info.of(ds, k), Some{j}, g), h)) : {j == i : Fc.Info}}; By.bool.of(Nv.Term.is_fun(v), t => @+ha2: {Fc.Def.args(t, v) == Con{d, app(pr, Con{e, es})} : List<&2, Bool>} -> @+hw2: {Nat.is_lt(len(pr), Nat.min(Fc.Term.lams(v), len(Fc.Def.args(t, v)))) == True{} : Bool} -> O.Gets(Bw.Book.made(ds), Cd.Step.call(Cd.Def.find(Bw.Book.made(ds), k), xs, kf), Cd.Val.pap{k, e, xs}, kf), +ht => +ha2 => +hw2 => {\{Tuple: +n => g2 => (+c = Code.with(Bw.Book.found(ds), Gh.dcode(Nv.Sigs.of(ds), k, v)); %Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(Bw.Book.made(ds), k), Some{Cd.Def.fun{k, Nv.Term.is_dead_fun(v), c}}, (+fd = Bw.Book.found(ds); +c2 = Gh.dcode(Nv.Sigs.of(ds), k, v); Equal.trans(Maybe<&2, Cd.Def>, Cd.Def.find(Bw.Book.made(ds), k), Bw.Maybe.with(fd, Cd.Def.find(Nv.Book.code(ds), k)), Some{Cd.Def.fun{k, Nv.Term.is_dead_fun(v), Code.with(fd, c2)}}, Bw.find.made(ds, k), Equal.trans(Maybe<&2, Cd.Def>, Bw.Maybe.with(fd, Cd.Def.find(Nv.Book.code(ds), k)), Some{Bw.Def.with(fd, Cd.Def.fun{k, Nv.Term.is_dead_fun(v), c2})}, Some{Cd.Def.fun{k, Nv.Term.is_dead_fun(v), Code.with(fd, c2)}}, Equal.cong(Maybe<&2, Cd.Def>, Maybe<&2, Cd.Def>, z2 => Bw.Maybe.with(fd, z2), Cd.Def.find(Nv.Book.code(ds), k), Some{Cd.Def.fun{k, Nv.Term.is_dead_fun(v), c2}}, Sg.find.fun(ds, k, v, b, ht)), Equal.cong(Cd.Def, Maybe<&2, Cd.Def>, z2 => Some{z2}, Bw.Def.with(fd, Cd.Def.fun{k, Nv.Term.is_dead_fun(v), c2}), Cd.Def.fun{k, Nv.Term.is_dead_fun(v), Code.with(fd, c2)}, By.bool(fd, fd2 => {Bw.Def.with(fd2, Cd.Def.fun{k, Nv.Term.is_dead_fun(v), c2}) == Cd.Def.fun{k, Nv.Term.is_dead_fun(v), Code.with(fd2, c2)} : Cd.Def}, {==}, {==})))))) : O.Gets(Bw.Book.made(ds), Cd.Step.call(_, xs, kf), Cd.Val.pap{k, e, xs}, kf); O.gets.on(n, Bw.Book.made(ds), Cd.State{c, P.en1(xs), Nil{}}, Cd.Val.pap{k, e, xs}, kf, g2)); \{}} : @h2: Called(ds, k, v, xs, e) -> O.Gets(Bw.Book.made(ds), Cd.Step.call(Cd.Def.find(Bw.Book.made(ds), k), xs, kf), Cd.Val.pap{k, e, xs}, kf)}(called(v, ds, k, d, pr, e, es, xs, lt.le(len(pr), Fc.Term.lams(v), K.p2.fst({Nat.is_lt(len(pr), Fc.Term.lams(v)) == True{} : Bool}, {Nat.is_lt(len(pr), len(Fc.Def.args(True{}, v))) == True{} : Bool}, Ar.lt.min(len(pr), Fc.Term.lams(v), len(Fc.Def.args(True{}, v)), hw2))), ha2, hx)), +ht => +ha2 => +hw2 => K.ff(O.Gets(Bw.Book.made(ds), Cd.Step.call(Cd.Def.find(Bw.Book.made(ds), k), xs, kf), Cd.Val.pap{k, e, xs}, kf), Equal.cong(List<&2, Bool>, Bool, z => is_con(z), Nil{}, Con{d, app(pr, Con{e, es})}, ha2)))((%Equal.sym(Fc.Info, j, i, ij) : {Info.flags(_) == Con{d, app(pr, Con{e, es})} : List<&2, Bool>}; ha : {Info.flags(j) == Con{d, app(pr, Con{e, es})} : List<&2, Bool>}))((%Equal.sym(Fc.Info, j, i, ij) : {Nat.is_lt(len(pr), Info.few(_)) == True{} : Bool}; hw : {Nat.is_lt(len(pr), Info.few(j)) == True{} : Bool}))); \{}}} : @f2: Df.Found<ds, k> -> O.Gets(Bw.Book.made(ds), Cd.Step.call(Cd.Def.find(Bw.Book.made(ds), k), xs, kf), Cd.Val.pap{k, e, xs}, kf)}(Df.found(ds, k))
