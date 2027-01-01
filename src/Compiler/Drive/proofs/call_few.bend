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

def fsome(m: Maybe<&2, List<&2, Bool>>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

def flags.no(-X: Type, -ds: List<&2, Bool>, e: {None{} == Some{ds} : Maybe<&2, List<&2, Bool>>}) -> X:
  K.ff(X, Equal.cong(Maybe<&2, List<&2, Bool>>, Bool, m => fsome(m), None{}, Some{ds}, e))

def hd(ds: List<&2, Bool>, d: Bool) -> Bool:
  match ds:
    case Con{x, _}:
      x
    case Nil{}:
      d

def tl(ds: List<&2, Bool>) -> List<&2, Bool>:
  match ds:
    case Con{_, xs}:
      xs
    case Nil{}:
      Nil{}

def is_con(ds: List<&2, Bool>) -> Bool:
  match ds:
    case Con{_, _}:
      True{}
    case Nil{}:
      False{}

def con.hd(+d: Bool, -e: Bool, -xs: List<&2, Bool>, -ys: List<&2, Bool>, h: {Con{d, xs} == Con{e, ys} : List<&2, Bool>}) -> {d == e : Bool}:
  Equal.cong(List<&2, Bool>, Bool, z => hd(z, d), Con{d, xs}, Con{e, ys}, h)

def con.tl(-d: Bool, -e: Bool, -xs: List<&2, Bool>, -ys: List<&2, Bool>, h: {Con{d, xs} == Con{e, ys} : List<&2, Bool>}) -> {xs == ys : List<&2, Bool>}:
  Equal.cong(List<&2, Bool>, List<&2, Bool>, z => tl(z), Con{d, xs}, Con{e, ys}, h)

# what the flags of a λ say
def lam.fl(m: Maybe<&2, List<&2, Bool>>, +d: Bool, -e: Bool, -es: List<&2, Bool>, h: {Fc.Flags.lam(d, m) == Some{Con{e, es}} : Maybe<&2, List<&2, Bool>>}) -> K.P2({d == e : Bool}, {m == Some{es} : Maybe<&2, List<&2, Bool>>}):
  match m:
    case Some{+xs}:
      +g = {Equal.cong(Maybe<&2, List<&2, Bool>>, List<&2, Bool>, z => fget(z), Some{Con{d, xs}}, Some{Con{e, es}}, h) : {Con{d, xs} == Con{e, es} : List<&2, Bool>}}
      (con.hd(d, e, xs, es, g), Equal.cong(List<&2, Bool>, Maybe<&2, List<&2, Bool>>, z => Some{z}, xs, es, con.tl(d, e, xs, es, g)))
    case None{}:
      flags.no(K.P2({d == e : Bool}, {None{} == Some{es} : Maybe<&2, List<&2, Bool>>}), Con{e, es}, h)

def live.of(-xs: List<&2, Bool>, -e: Bool, -es: List<&2, Bool>, h: {Some{Con{False{}, xs}} == Some{Con{e, es}} : Maybe<&2, List<&2, Bool>>}) -> {False{} == e : Bool}:
  Equal.cong(Maybe<&2, List<&2, Bool>>, Bool, z => hd(fget(z), False{}), Some{Con{False{}, xs}}, Some{Con{e, es}}, h)

# a pair, and a label, are live
def prj.fl(m: Maybe<&2, List<&2, Bool>>, -e: Bool, -es: List<&2, Bool>, h: {Fc.Flags.prj(m) == Some{Con{e, es}} : Maybe<&2, List<&2, Bool>>}) -> {False{} == e : Bool}:
  match m:
    case Some{Con{_, Con{_, +ds}}}:
      live.of(ds, e, es, h)
    case Some{Con{_, Nil{}}}:
      live.of(Nil{}, e, es, h)
    case Some{Nil{}}:
      live.of(Nil{}, e, es, h)
    case None{}:
      flags.no({False{} == e : Bool}, Con{e, es}, h)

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

def lam.wait(o: Nv.Out, +fd: Bool, +q: Bk.Quan, +k: List<&2, Word(8n)>, +kd: List<&2, Cd.Def>, +Z: Cd.Val, +vs: Cd.Val, +fs: List<&2, Cd.Frame>) -> Runs(kd, At(fd, Nv.Lam.out(Some{k}, Nil{}, q, o), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, Cd.Quan.is_dead(q), Z}, fs)):
  match o:
    case Nv.Out{+s, +c, _, _, _}:
      fun.wait(fd, Cd.Quan.is_dead(q), Nv.Mask.tail(s), Nv.Lam.code(Some{k}, q, Nv.Pend.some(Nil{}), s, c), k, kd, Z, vs, fs)

def prj.wait(o: Nv.Out, +fd: Bool, +k: List<&2, Word(8n)>, +kd: List<&2, Cd.Def>, +Z: Cd.Val, +vs: Cd.Val, +fs: List<&2, Cd.Frame>) -> Runs(kd, At(fd, Nv.Prj.out(Some{k}, Nil{}, o), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, False{}, Z}, fs)):
  match o:
    case Nv.Out{+s, +c, _, _, _}:
      fun.wait(fd, False{}, s, Nv.Prj.code(Nv.Pend.some(Nil{}), c), k, kd, Z, vs, fs)

def mat.wait(h: Nv.Out, m: Nv.Out, +fd: Bool, +o: Nv.Mode, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +kd: List<&2, Cd.Def>, +Z: Cd.Val, +vs: Cd.Val, +fs: List<&2, Cd.Frame>) -> Runs(kd, At(fd, Nv.Mat.out(Some{k}, Nil{}, o, j, h, m), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, False{}, Z}, fs)):
  match h m:
    case Nv.Out{+sh, +ch, _, _, _} Nv.Out{+sm, +cm, _, _, _}:
      fun.wait(fd, False{}, Nv.Mat.needs(o, sh, sm), Nv.Mat.code(Some{k}, o, j, Nv.Pend.some(Nil{}), sh, ch, sm, cm), k, kd, Z, vs, fs)

# with no argument left, the walk waits at a node; e: the next argument is dead
def wait(u: Bk.Term, +sg: Nm.Trie<Nv.Sig>, +tn: List<&2, Bool>, +k: List<&2, Word(8n)>, +e: Bool, +es: List<&2, Bool>, +fd: Bool, +kd: List<&2, Cd.Def>, +Z: Cd.Val, +vs: Cd.Val, +fs: List<&2, Cd.Frame>, hn: {takes(u) == True{} : Bool},
  hf: {Fc.Term.flags(u) == Some{Con{e, es}} : Maybe<&2, List<&2, Bool>>}) -> Runs(kd, At(fd, TO(sg, k, tn, u), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)):
  match u:
    case Bk.Term.Lam{+q, +b}:
      +ds1 = Nv.Pend.some(Nil{})
      %K.p2.fst({Cd.Quan.is_dead(q) == e : Bool}, {Fc.Term.flags(b) == Some{es} : Maybe<&2, List<&2, Bool>>}, lam.fl(Fc.Term.flags(b), Cd.Quan.is_dead(q), e, es, hf)) : Runs(kd, At(fd, TO(sg, k, tn, Bk.Term.Lam{q, b}), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, _, Z}, fs))
      lam.wait(TO(sg, k, Con{Nv.Lam.is_raw(Cd.Quan.is_dead(q), ds1), tn}, b), fd, q, k, kd, Z, vs, fs)
    case Bk.Term.Prj{+h}:
      %prj.fl(Fc.Term.flags(h), e, es, hf) : Runs(kd, At(fd, TO(sg, k, tn, Bk.Term.Prj{h}), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, _, Z}, fs))
      prj.wait(Nv.Term.out(sg, h, tn, Some{k}, None{}, Nv.Prj.rest(Nv.Pend.some(Nil{}))), fd, k, kd, Z, vs, fs)
    case Bk.Term.Mat{+j, +h, +m}:
      +ds1 = Nv.Pend.some(Nil{})
      +o = Nv.Mat.mode(ds1, Nv.Mat.fields(h))
      %mat.fl(Fc.Term.flags(h), Fc.Term.flags(m), e, es, hf) : Runs(kd, At(fd, TO(sg, k, tn, Bk.Term.Mat{j, h, m}), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, _, Z}, fs))
      mat.wait(Nv.Term.out(sg, h, tn, Some{k}, None{}, Nv.Mat.hit(o, ds1)), Nv.Term.out(sg, m, tn, Some{k}, None{}, Nv.Mat.miss(o, ds1)), fd, o, j, k, kd, Z, vs, fs)
    case Bk.Term.Efq{}:
      flags.no(Runs(kd, At(fd, TO(sg, k, tn, Bk.Term.Efq{}), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), Con{e, es}, hf)
    case Bk.Term.Var{+t0}:
      K.ff(Runs(kd, At(fd, TO(sg, k, tn, Bk.Term.Var{t0}), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), hn)
    case Bk.Term.Ref{+t0}:
      K.ff(Runs(kd, At(fd, TO(sg, k, tn, Bk.Term.Ref{t0}), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), hn)
    case Bk.Term.Ann{+t0, +t1}:
      K.ff(Runs(kd, At(fd, TO(sg, k, tn, Bk.Term.Ann{t0, t1}), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), hn)
    case Bk.Term.Let{+t0, +t1, +t2}:
      K.ff(Runs(kd, At(fd, TO(sg, k, tn, Bk.Term.Let{t0, t1, t2}), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), hn)
    case Bk.Term.Typ{+t0}:
      K.ff(Runs(kd, At(fd, TO(sg, k, tn, Bk.Term.Typ{t0}), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), hn)
    case Bk.Term.Min{+t0, +t1}:
      K.ff(Runs(kd, At(fd, TO(sg, k, tn, Bk.Term.Min{t0, t1}), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), hn)
    case Bk.Term.All{+t0, +t1, +t2}:
      K.ff(Runs(kd, At(fd, TO(sg, k, tn, Bk.Term.All{t0, t1, t2}), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), hn)
    case Bk.Term.App{+t0, +t1, +t2}:
      K.ff(Runs(kd, At(fd, TO(sg, k, tn, Bk.Term.App{t0, t1, t2}), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), hn)
    case Bk.Term.Sig{+t0, +t1, +t2}:
      K.ff(Runs(kd, At(fd, TO(sg, k, tn, Bk.Term.Sig{t0, t1, t2}), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), hn)
    case Bk.Term.Tup{+t0, +t1, +t2}:
      K.ff(Runs(kd, At(fd, TO(sg, k, tn, Bk.Term.Tup{t0, t1, t2}), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), hn)
    case Bk.Term.Enu{+t0}:
      K.ff(Runs(kd, At(fd, TO(sg, k, tn, Bk.Term.Enu{t0}), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), hn)
    case Bk.Term.Lab{+t0}:
      K.ff(Runs(kd, At(fd, TO(sg, k, tn, Bk.Term.Lab{t0}), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), hn)
    case Bk.Term.Eql{+t0, +t1, +t2}:
      K.ff(Runs(kd, At(fd, TO(sg, k, tn, Bk.Term.Eql{t0, t1, t2}), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), hn)
    case Bk.Term.Rfl{}:
      K.ff(Runs(kd, At(fd, TO(sg, k, tn, Bk.Term.Rfl{}), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), hn)
    case Bk.Term.Rwt{+t0, +t1, +t2}:
      K.ff(Runs(kd, At(fd, TO(sg, k, tn, Bk.Term.Rwt{t0, t1, t2}), Z, vs, Cd.Val.nil{}, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), hn)

def more.step(fd: Bool, +dead: Bool, +s: List<&2, Bool>, +c: Cd.Code, +k: List<&2, Word(8n)>, +kd: List<&2, Cd.Def>, +Z: Cd.Val, +vs: Cd.Val, +x: Cd.Val, +r: Cd.Val, +fs: List<&2, Cd.Frame>) ->
  Runs(kd, N.St(Code.with(fd, Nv.Out.code(Nv.Fun.out(Nil{}, Some{k}, dead, s, c))), N.en2(Z, P.pick(s, vs), N.ar(dead, x, r)), fs),
    N.St(Code.with(fd, c), N.en2(Z, P.pick(s, vs), N.ar(dead, x, r)), fs)):
  match fd:
    case True{}:
      (1n, {==})
    case False{}:
      (1n, {==})

# a λ takes the first argument x of those that are left
def lam.step(o: Nv.Out, +fd: Bool, +q: Bk.Quan, +k: List<&2, Word(8n)>, +kd: List<&2, Cd.Def>, +Z: Cd.Val, +vs: Cd.Val, +x: Cd.Val, +r: Cd.Val, +fs: List<&2, Cd.Frame>, hq: {N.fits(q, x) == True{} : Bool}) ->
  Runs(kd, At(fd, Nv.Lam.out(Some{k}, Nil{}, q, o), Z, vs, N.ar(Cd.Quan.is_dead(q), x, r), fs), At(fd, o, Z, Cd.Val.con{x, vs}, r, fs)):
  match o:
    case Nv.Out{+s, +c, +c1, +c2, +p}:
      +o1 = {Nv.Out{s, c, c1, c2, p} : Nv.Out}
      +a = {[Nv.Pend.arg{False{}}] : List<&2, Nv.Pend>}
      +s0 = At(fd, Nv.Lam.out(Some{k}, Nil{}, q, o1), Z, vs, N.ar(Cd.Quan.is_dead(q), x, r), fs)
      +s1 = At(fd, Nv.Lam.out(Some{k}, a, q, o1), Z, vs, N.ar(Cd.Quan.is_dead(q), x, r), fs)
      +s2 = At(fd, o1, Z, Cd.Val.con{x, vs}, r, fs)
      runs.trans(kd, s0, s1, s2,
        more.step(fd, Cd.Quan.is_dead(q), Nv.Mask.tail(s), Nv.Lam.code(Some{k}, q, a, s, c), k, kd, Z, vs, x, r, fs),
        (%Equal.sym(Cd.Code, Code.with(fd, Nv.Lam.code(Some{k}, q, a, s, c)), Nv.Lam.code(Some{k}, q, a, s, Code.with(fd, c)), lam.code.whole(fd, q, s, k, c)) :
          Runs(kd, N.St(_, N.en2(Z, P.pick(Nv.Mask.tail(s), vs), N.ar(Cd.Quan.is_dead(q), x, r)), fs), s2);
          runs.kr1(kd, N.St(Nv.Out.code(Nv.Lam.out(Some{k}, a, q, Out.with(fd, o1))), N.en2(Z, P.pick(Nv.Mask.tail(s), vs), N.ar(Cd.Quan.is_dead(q), x, r)), fs), s2,
            N.lam.arg(Some{k}, Z, q, False{}, Nil{}, Out.with(fd, o1), kd, x, r, vs, fs, hq)) : Runs(kd, s1, s2)))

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
      le.zero(More(Bk.Quan.Q0{}, Bk.Term.Var{t0}, n), n, h)
    case Bk.Quan.Q0{} Bk.Term.Ref{+t0}:
      le.zero(More(Bk.Quan.Q0{}, Bk.Term.Ref{t0}, n), n, h)
    case Bk.Quan.Q0{} Bk.Term.Ann{+t0, +t1}:
      le.zero(More(Bk.Quan.Q0{}, Bk.Term.Ann{t0, t1}, n), n, h)
    case Bk.Quan.Q0{} Bk.Term.Let{+t0, +t1, +t2}:
      le.zero(More(Bk.Quan.Q0{}, Bk.Term.Let{t0, t1, t2}, n), n, h)
    case Bk.Quan.Q0{} Bk.Term.Typ{+t0}:
      le.zero(More(Bk.Quan.Q0{}, Bk.Term.Typ{t0}, n), n, h)
    case Bk.Quan.Q0{} Bk.Term.Min{+t0, +t1}:
      le.zero(More(Bk.Quan.Q0{}, Bk.Term.Min{t0, t1}, n), n, h)
    case Bk.Quan.Q0{} Bk.Term.All{+t0, +t1, +t2}:
      le.zero(More(Bk.Quan.Q0{}, Bk.Term.All{t0, t1, t2}, n), n, h)
    case Bk.Quan.Q0{} Bk.Term.Lam{+t0, +t1}:
      ({==}, {==}, h)
    case Bk.Quan.Q0{} Bk.Term.App{+t0, +t1, +t2}:
      le.zero(More(Bk.Quan.Q0{}, Bk.Term.App{t0, t1, t2}, n), n, h)
    case Bk.Quan.Q0{} Bk.Term.Sig{+t0, +t1, +t2}:
      le.zero(More(Bk.Quan.Q0{}, Bk.Term.Sig{t0, t1, t2}, n), n, h)
    case Bk.Quan.Q0{} Bk.Term.Tup{+t0, +t1, +t2}:
      le.zero(More(Bk.Quan.Q0{}, Bk.Term.Tup{t0, t1, t2}, n), n, h)
    case Bk.Quan.Q0{} Bk.Term.Prj{+t0}:
      ({==}, {==}, h)
    case Bk.Quan.Q0{} Bk.Term.Enu{+t0}:
      le.zero(More(Bk.Quan.Q0{}, Bk.Term.Enu{t0}, n), n, h)
    case Bk.Quan.Q0{} Bk.Term.Lab{+t0}:
      le.zero(More(Bk.Quan.Q0{}, Bk.Term.Lab{t0}, n), n, h)
    case Bk.Quan.Q0{} Bk.Term.Mat{+t0, +t1, +t2}:
      ({==}, {==}, h)
    case Bk.Quan.Q0{} Bk.Term.Efq{}:
      ({==}, {==}, h)
    case Bk.Quan.Q0{} Bk.Term.Eql{+t0, +t1, +t2}:
      le.zero(More(Bk.Quan.Q0{}, Bk.Term.Eql{t0, t1, t2}, n), n, h)
    case Bk.Quan.Q0{} Bk.Term.Rfl{}:
      le.zero(More(Bk.Quan.Q0{}, Bk.Term.Rfl{}, n), n, h)
    case Bk.Quan.Q0{} Bk.Term.Rwt{+t0, +t1, +t2}:
      le.zero(More(Bk.Quan.Q0{}, Bk.Term.Rwt{t0, t1, t2}, n), n, h)
    case Bk.Quan.Q1{} Bk.Term.Var{+t0}:
      le.zero(More(Bk.Quan.Q1{}, Bk.Term.Var{t0}, n), n, h)
    case Bk.Quan.Q1{} Bk.Term.Ref{+t0}:
      le.zero(More(Bk.Quan.Q1{}, Bk.Term.Ref{t0}, n), n, h)
    case Bk.Quan.Q1{} Bk.Term.Ann{+t0, +t1}:
      le.zero(More(Bk.Quan.Q1{}, Bk.Term.Ann{t0, t1}, n), n, h)
    case Bk.Quan.Q1{} Bk.Term.Let{+t0, +t1, +t2}:
      le.zero(More(Bk.Quan.Q1{}, Bk.Term.Let{t0, t1, t2}, n), n, h)
    case Bk.Quan.Q1{} Bk.Term.Typ{+t0}:
      le.zero(More(Bk.Quan.Q1{}, Bk.Term.Typ{t0}, n), n, h)
    case Bk.Quan.Q1{} Bk.Term.Min{+t0, +t1}:
      le.zero(More(Bk.Quan.Q1{}, Bk.Term.Min{t0, t1}, n), n, h)
    case Bk.Quan.Q1{} Bk.Term.All{+t0, +t1, +t2}:
      le.zero(More(Bk.Quan.Q1{}, Bk.Term.All{t0, t1, t2}, n), n, h)
    case Bk.Quan.Q1{} Bk.Term.Lam{+t0, +t1}:
      ({==}, {==}, h)
    case Bk.Quan.Q1{} Bk.Term.App{+t0, +t1, +t2}:
      le.zero(More(Bk.Quan.Q1{}, Bk.Term.App{t0, t1, t2}, n), n, h)
    case Bk.Quan.Q1{} Bk.Term.Sig{+t0, +t1, +t2}:
      le.zero(More(Bk.Quan.Q1{}, Bk.Term.Sig{t0, t1, t2}, n), n, h)
    case Bk.Quan.Q1{} Bk.Term.Tup{+t0, +t1, +t2}:
      le.zero(More(Bk.Quan.Q1{}, Bk.Term.Tup{t0, t1, t2}, n), n, h)
    case Bk.Quan.Q1{} Bk.Term.Prj{+t0}:
      ({==}, {==}, h)
    case Bk.Quan.Q1{} Bk.Term.Enu{+t0}:
      le.zero(More(Bk.Quan.Q1{}, Bk.Term.Enu{t0}, n), n, h)
    case Bk.Quan.Q1{} Bk.Term.Lab{+t0}:
      le.zero(More(Bk.Quan.Q1{}, Bk.Term.Lab{t0}, n), n, h)
    case Bk.Quan.Q1{} Bk.Term.Mat{+t0, +t1, +t2}:
      ({==}, {==}, h)
    case Bk.Quan.Q1{} Bk.Term.Efq{}:
      ({==}, {==}, h)
    case Bk.Quan.Q1{} Bk.Term.Eql{+t0, +t1, +t2}:
      le.zero(More(Bk.Quan.Q1{}, Bk.Term.Eql{t0, t1, t2}, n), n, h)
    case Bk.Quan.Q1{} Bk.Term.Rfl{}:
      le.zero(More(Bk.Quan.Q1{}, Bk.Term.Rfl{}, n), n, h)
    case Bk.Quan.Q1{} Bk.Term.Rwt{+t0, +t1, +t2}:
      le.zero(More(Bk.Quan.Q1{}, Bk.Term.Rwt{t0, t1, t2}, n), n, h)
    case Bk.Quan.Q2{} Bk.Term.Var{+t0}:
      le.zero(More(Bk.Quan.Q2{}, Bk.Term.Var{t0}, n), n, h)
    case Bk.Quan.Q2{} Bk.Term.Ref{+t0}:
      le.zero(More(Bk.Quan.Q2{}, Bk.Term.Ref{t0}, n), n, h)
    case Bk.Quan.Q2{} Bk.Term.Ann{+t0, +t1}:
      le.zero(More(Bk.Quan.Q2{}, Bk.Term.Ann{t0, t1}, n), n, h)
    case Bk.Quan.Q2{} Bk.Term.Let{+t0, +t1, +t2}:
      le.zero(More(Bk.Quan.Q2{}, Bk.Term.Let{t0, t1, t2}, n), n, h)
    case Bk.Quan.Q2{} Bk.Term.Typ{+t0}:
      le.zero(More(Bk.Quan.Q2{}, Bk.Term.Typ{t0}, n), n, h)
    case Bk.Quan.Q2{} Bk.Term.Min{+t0, +t1}:
      le.zero(More(Bk.Quan.Q2{}, Bk.Term.Min{t0, t1}, n), n, h)
    case Bk.Quan.Q2{} Bk.Term.All{+t0, +t1, +t2}:
      le.zero(More(Bk.Quan.Q2{}, Bk.Term.All{t0, t1, t2}, n), n, h)
    case Bk.Quan.Q2{} Bk.Term.Lam{+t0, +t1}:
      le.zero(More(Bk.Quan.Q2{}, Bk.Term.Lam{t0, t1}, n), n, h)
    case Bk.Quan.Q2{} Bk.Term.App{+t0, +t1, +t2}:
      le.zero(More(Bk.Quan.Q2{}, Bk.Term.App{t0, t1, t2}, n), n, h)
    case Bk.Quan.Q2{} Bk.Term.Sig{+t0, +t1, +t2}:
      le.zero(More(Bk.Quan.Q2{}, Bk.Term.Sig{t0, t1, t2}, n), n, h)
    case Bk.Quan.Q2{} Bk.Term.Tup{+t0, +t1, +t2}:
      le.zero(More(Bk.Quan.Q2{}, Bk.Term.Tup{t0, t1, t2}, n), n, h)
    case Bk.Quan.Q2{} Bk.Term.Prj{+t0}:
      le.zero(More(Bk.Quan.Q2{}, Bk.Term.Prj{t0}, n), n, h)
    case Bk.Quan.Q2{} Bk.Term.Enu{+t0}:
      le.zero(More(Bk.Quan.Q2{}, Bk.Term.Enu{t0}, n), n, h)
    case Bk.Quan.Q2{} Bk.Term.Lab{+t0}:
      le.zero(More(Bk.Quan.Q2{}, Bk.Term.Lab{t0}, n), n, h)
    case Bk.Quan.Q2{} Bk.Term.Mat{+t0, +t1, +t2}:
      le.zero(More(Bk.Quan.Q2{}, Bk.Term.Mat{t0, t1, t2}, n), n, h)
    case Bk.Quan.Q2{} Bk.Term.Efq{}:
      le.zero(More(Bk.Quan.Q2{}, Bk.Term.Efq{}, n), n, h)
    case Bk.Quan.Q2{} Bk.Term.Eql{+t0, +t1, +t2}:
      le.zero(More(Bk.Quan.Q2{}, Bk.Term.Eql{t0, t1, t2}, n), n, h)
    case Bk.Quan.Q2{} Bk.Term.Rfl{}:
      le.zero(More(Bk.Quan.Q2{}, Bk.Term.Rfl{}, n), n, h)
    case Bk.Quan.Q2{} Bk.Term.Rwt{+t0, +t1, +t2}:
      le.zero(More(Bk.Quan.Q2{}, Bk.Term.Rwt{t0, t1, t2}, n), n, h)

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
        lam.step(o, fd, q, k, kd, Z, vs, x, s, fs, fits.any(q, x, more.q(q, b, len(rest), m))),
        walk(rest, b, e, es, sg, Con{Nv.Lam.is_raw(Cd.Quan.is_dead(q), Nv.Pend.some(Nil{})), tn}, k, fd, kd, Z, Cd.Val.con{x, vs}, s, fs, more.b(q, b, len(rest), m), K.p2.snd({Cd.Quan.is_dead(q) == d : Bool}, {Fc.Term.flags(b) == Some{app(rest, Con{e, es})} : Maybe<&2, List<&2, Bool>>}, hh), more.n(q, b, len(rest), m), hs))
    case Con{+d, +rest} Bk.Term.Var{+t0}:
      le.zero(Runs(kd, At(fd, TO(sg, k, tn, Bk.Term.Var{t0}), Z, vs, r, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), len(rest), hl)
    case Con{+d, +rest} Bk.Term.Ref{+t0}:
      le.zero(Runs(kd, At(fd, TO(sg, k, tn, Bk.Term.Ref{t0}), Z, vs, r, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), len(rest), hl)
    case Con{+d, +rest} Bk.Term.Ann{+t0, +t1}:
      le.zero(Runs(kd, At(fd, TO(sg, k, tn, Bk.Term.Ann{t0, t1}), Z, vs, r, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), len(rest), hl)
    case Con{+d, +rest} Bk.Term.Let{+t0, +t1, +t2}:
      le.zero(Runs(kd, At(fd, TO(sg, k, tn, Bk.Term.Let{t0, t1, t2}), Z, vs, r, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), len(rest), hl)
    case Con{+d, +rest} Bk.Term.Typ{+t0}:
      le.zero(Runs(kd, At(fd, TO(sg, k, tn, Bk.Term.Typ{t0}), Z, vs, r, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), len(rest), hl)
    case Con{+d, +rest} Bk.Term.Min{+t0, +t1}:
      le.zero(Runs(kd, At(fd, TO(sg, k, tn, Bk.Term.Min{t0, t1}), Z, vs, r, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), len(rest), hl)
    case Con{+d, +rest} Bk.Term.All{+t0, +t1, +t2}:
      le.zero(Runs(kd, At(fd, TO(sg, k, tn, Bk.Term.All{t0, t1, t2}), Z, vs, r, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), len(rest), hl)
    case Con{+d, +rest} Bk.Term.App{+t0, +t1, +t2}:
      le.zero(Runs(kd, At(fd, TO(sg, k, tn, Bk.Term.App{t0, t1, t2}), Z, vs, r, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), len(rest), hl)
    case Con{+d, +rest} Bk.Term.Sig{+t0, +t1, +t2}:
      le.zero(Runs(kd, At(fd, TO(sg, k, tn, Bk.Term.Sig{t0, t1, t2}), Z, vs, r, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), len(rest), hl)
    case Con{+d, +rest} Bk.Term.Tup{+t0, +t1, +t2}:
      le.zero(Runs(kd, At(fd, TO(sg, k, tn, Bk.Term.Tup{t0, t1, t2}), Z, vs, r, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), len(rest), hl)
    case Con{+d, +rest} Bk.Term.Prj{+t0}:
      le.zero(Runs(kd, At(fd, TO(sg, k, tn, Bk.Term.Prj{t0}), Z, vs, r, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), len(rest), hl)
    case Con{+d, +rest} Bk.Term.Enu{+t0}:
      le.zero(Runs(kd, At(fd, TO(sg, k, tn, Bk.Term.Enu{t0}), Z, vs, r, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), len(rest), hl)
    case Con{+d, +rest} Bk.Term.Lab{+t0}:
      le.zero(Runs(kd, At(fd, TO(sg, k, tn, Bk.Term.Lab{t0}), Z, vs, r, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), len(rest), hl)
    case Con{+d, +rest} Bk.Term.Mat{+t0, +t1, +t2}:
      le.zero(Runs(kd, At(fd, TO(sg, k, tn, Bk.Term.Mat{t0, t1, t2}), Z, vs, r, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), len(rest), hl)
    case Con{+d, +rest} Bk.Term.Efq{}:
      le.zero(Runs(kd, At(fd, TO(sg, k, tn, Bk.Term.Efq{}), Z, vs, r, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), len(rest), hl)
    case Con{+d, +rest} Bk.Term.Eql{+t0, +t1, +t2}:
      le.zero(Runs(kd, At(fd, TO(sg, k, tn, Bk.Term.Eql{t0, t1, t2}), Z, vs, r, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), len(rest), hl)
    case Con{+d, +rest} Bk.Term.Rfl{}:
      le.zero(Runs(kd, At(fd, TO(sg, k, tn, Bk.Term.Rfl{}), Z, vs, r, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), len(rest), hl)
    case Con{+d, +rest} Bk.Term.Rwt{+t0, +t1, +t2}:
      le.zero(Runs(kd, At(fd, TO(sg, k, tn, Bk.Term.Rwt{t0, t1, t2}), Z, vs, r, fs), Cd.Step.ret(Cd.Val.pap{k, e, Z}, fs)), len(rest), hl)

# The call of a def
# -----------------

def take.con(+d: Bool, +x: Bool, +pr: List<&2, Bool>, +ys: List<&2, Bool>, +e: Bool, hx: {x == d : Bool}, h: Sigma<&2, &2, List<&2, Bool>, fs => {ys == app(pr, Con{e, fs}) : List<&2, Bool>}>) -> Sigma<&2, &2, List<&2, Bool>, fs => {Con{x, ys} == Con{d, app(pr, Con{e, fs})} : List<&2, Bool>}>:
  (+fs, g) = h
  (fs, (%Equal.sym(Bool, x, d, hx) : {Con{_, ys} == Con{d, app(pr, Con{e, fs})} : List<&2, Bool>}; Equal.cong(List<&2, Bool>, List<&2, Bool>, z => Con{d, z}, ys, app(pr, Con{e, fs}), g)
    : {Con{x, ys} == Con{d, app(pr, Con{e, fs})} : List<&2, Bool>}))

# a list goes on after its first n flags
def take.app(pr: List<&2, Bool>, n: Nat, xs: List<&2, Bool>, +e: Bool, +es: List<&2, Bool>, +h: {Fc.Flags.take(n, xs) == app(pr, Con{e, es}) : List<&2, Bool>}) -> Sigma<&2, &2, List<&2, Bool>, fs => {xs == app(pr, Con{e, fs}) : List<&2, Bool>}>:
  match pr n xs:
    case Nil{} 1n++p Con{+x, +ys}:
      (ys, Equal.cong(Bool, List<&2, Bool>, z => Con{z, ys}, x, e, con.hd(x, e, Fc.Flags.take(p, ys), es, h)))
    case Nil{} 0n +ys:
      K.ff(Sigma<&2, &2, List<&2, Bool>, fs => {ys == Con{e, fs} : List<&2, Bool>}>, Equal.cong(List<&2, Bool>, Bool, z => is_con(z), Nil{}, Con{e, es}, h))
    case Nil{} 1n+_ Nil{}:
      K.ff(Sigma<&2, &2, List<&2, Bool>, fs => {Nil{} == Con{e, fs} : List<&2, Bool>}>, Equal.cong(List<&2, Bool>, Bool, z => is_con(z), Nil{}, Con{e, es}, h))
    case Con{+d, +pr2} 1n++p Con{+x, +ys}:
      take.con(d, x, pr2, ys, e, con.hd(x, d, Fc.Flags.take(p, ys), app(pr2, Con{e, es}), h), take.app(pr2, p, ys, e, es, con.tl(x, d, Fc.Flags.take(p, ys), app(pr2, Con{e, es}), h)))
    case Con{+d, +pr2} 0n +ys:
      K.ff(Sigma<&2, &2, List<&2, Bool>, fs => {ys == Con{d, app(pr2, Con{e, fs})} : List<&2, Bool>}>, Equal.cong(List<&2, Bool>, Bool, z => is_con(z), Nil{}, Con{d, app(pr2, Con{e, es})}, h))
    case Con{+d, +pr2} 1n+_ Nil{}:
      K.ff(Sigma<&2, &2, List<&2, Bool>, fs => {Nil{} == Con{d, app(pr2, Con{e, fs})} : List<&2, Bool>}>, Equal.cong(List<&2, Bool>, Bool, z => is_con(z), Nil{}, Con{d, app(pr2, Con{e, es})}, h))

def app.con(pr: List<&2, Bool>, -e: Bool, -es: List<&2, Bool>) -> {is_con(app(pr, Con{e, es})) == True{} : Bool}:
  match pr:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def first.some(+xs: List<&2, Bool>, +dq: Bool, -d: Bool, +pr: List<&2, Bool>, +e: Bool, hd: {dq == d : Bool}, h: Sigma<&2, &2, List<&2, Bool>, fs => {xs == app(pr, Con{e, fs}) : List<&2, Bool>}>) ->
  K.P2({dq == d : Bool}, Sigma<&2, &2, List<&2, Bool>, fs => {Some{xs} == Some{app(pr, Con{e, fs})} : Maybe<&2, List<&2, Bool>>}>):
  (+fs, g) = h
  (hd, (fs, Equal.cong(List<&2, Bool>, Maybe<&2, List<&2, Bool>>, z => Some{z}, xs, app(pr, Con{e, fs}), g)))

# the first flag of the body λ b, and those after it, of which m are the ones of b
def first.fl(m: Maybe<&2, List<&2, Bool>>, +dq: Bool, +d: Bool, +pr: List<&2, Bool>, +e: Bool, +es: List<&2, Bool>, +h: {Fc.Flags.first(dq, Fc.Flags.lam(dq, m)) == Con{d, app(pr, Con{e, es})} : List<&2, Bool>}) ->
  K.P2({dq == d : Bool}, Sigma<&2, &2, List<&2, Bool>, fs => {m == Some{app(pr, Con{e, fs})} : Maybe<&2, List<&2, Bool>>}>):
  match m:
    case None{}:
      K.ft(K.P2({dq == d : Bool}, Sigma<&2, &2, List<&2, Bool>, fs => {None{} == Some{app(pr, Con{e, fs})} : Maybe<&2, List<&2, Bool>>}>), Equal.trans(Bool, True{}, is_con(app(pr, Con{e, es})), False{}, Equal.sym(Bool, is_con(app(pr, Con{e, es})), True{}, app.con(pr, e, es)),
        Equal.cong(List<&2, Bool>, Bool, z => is_con(z), app(pr, Con{e, es}), Nil{}, Equal.sym(List<&2, Bool>, Nil{}, app(pr, Con{e, es}), con.tl(dq, d, Nil{}, app(pr, Con{e, es}), h)))))
    case Some{+xs}:
      first.some(xs, dq, d, pr, e, con.hd(dq, d, Fc.Flags.take(Nat.sub(Nv.Sig.limit(), 1n), xs), app(pr, Con{e, es}), h), take.app(pr, Nat.sub(Nv.Sig.limit(), 1n), xs, e, es, con.tl(dq, d, Fc.Flags.take(Nat.sub(Nv.Sig.limit(), 1n), xs), app(pr, Con{e, es}), h)))

# the call starts the walk
def Called(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +xs: Cd.Val, +e: Bool) -> Data:
  Runs(Bw.Book.made(ds), N.St(Code.with(Bw.Book.found(ds), Gh.dcode(Nv.Sigs.of(ds), k, v)), P.en1(xs), Nil{}), Cd.Step.done{Cd.Val.pap{k, e, xs}})

def cut.step(fd: Bool, +kd: List<&2, Cd.Def>, +c: Cd.Code, +Z: Cd.Val) ->
  Runs(kd, N.St(Code.with(fd, Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.loc{0n}, Cd.Atom.loc{0n}], c}), P.en1(Z), Nil{}),
    N.St(Code.with(fd, c), N.en2(Z, Cd.Val.nil{}, Z), Nil{})):
  match fd:
    case True{}:
      (1n, {==})
    case False{}:
      (1n, {==})

def lam.arg.with(o: Nv.Out, +fd: Bool, +q: Bk.Quan, +k: List<&2, Word(8n)>, +kd: List<&2, Cd.Def>, +Z: Cd.Val, +x: Cd.Val, +s: Cd.Val,
  hq: {N.fits(q, x) == True{} : Bool}) ->
  Runs(kd, At(fd, Nv.Lam.out(Some{k}, [Nv.Pend.arg{False{}}], q, o), Z, Cd.Val.nil{}, N.ar(Cd.Quan.is_dead(q), x, s), Nil{}),
    At(fd, o, Z, Cd.Val.con{x, Cd.Val.nil{}}, s, Nil{})):
  match o:
    case Nv.Out{+ms, +c, +c1, +c2, +p}:
      +o1 = {Nv.Out{ms, c, c1, c2, p} : Nv.Out}
      +a = {[Nv.Pend.arg{False{}}] : List<&2, Nv.Pend>}
      +s2 = At(fd, o1, Z, Cd.Val.con{x, Cd.Val.nil{}}, s, Nil{})
      %Equal.sym(Cd.Code, Code.with(fd, Nv.Lam.code(Some{k}, q, a, ms, c)), Nv.Lam.code(Some{k}, q, a, ms, Code.with(fd, c)), lam.code.whole(fd, q, ms, k, c)) :
        Runs(kd, N.St(_, N.en2(Z, P.pick(Nv.Mask.tail(ms), Cd.Val.nil{}), N.ar(Cd.Quan.is_dead(q), x, s)), Nil{}), s2)
      runs.kr1(kd, N.St(Nv.Out.code(Nv.Lam.out(Some{k}, a, q, Out.with(fd, o1))), N.en2(Z, P.pick(Nv.Mask.tail(ms), Cd.Val.nil{}), N.ar(Cd.Quan.is_dead(q), x, s)), Nil{}), s2,
        N.lam.arg(Some{k}, Z, q, False{}, Nil{}, Out.with(fd, o1), kd, x, s, Cd.Val.nil{}, Nil{}, hq))

def called.lam(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +q: Bk.Quan, +b: Bk.Term, +pr: List<&2, Bool>, +e: Bool, +x: Cd.Val, +s: Cd.Val, +m: More(q, b, len(pr)), +hs: Fits(pr, s),
  h: Sigma<&2, &2, List<&2, Bool>, fs => {Fc.Term.flags(b) == Some{app(pr, Con{e, fs})} : Maybe<&2, List<&2, Bool>>}>) -> Called(ds, k, Bk.Term.Lam{q, b}, N.ar(Cd.Quan.is_dead(q), x, s), e):
  (+fs, +hf) = h
  +sg = Nv.Sigs.of(ds)
  +fd = Bw.Book.found(ds)
  +kd = Bw.Book.made(ds)
  +Z = N.ar(Cd.Quan.is_dead(q), x, s)
  +tn = {[Nv.Lam.is_raw(Cd.Quan.is_dead(q), Nv.Pend.some(Nil{}))] : List<&2, Bool>}
  +o = TO(sg, k, tn, b)
  +a = {[Nv.Pend.arg{False{}}] : List<&2, Nv.Pend>}
  +ol = Nv.Lam.out(Some{k}, a, q, o)
  +t0 = N.St(Code.with(fd, Gh.dcode(sg, k, Bk.Term.Lam{q, b})), P.en1(Z), Nil{})
  +t2 = At(fd, o, Z, Cd.Val.con{x, Cd.Val.nil{}}, s, Nil{})
  runs.trans(kd, t0, N.St(Code.with(fd, Nv.Out.code(ol)), N.en2(Z, Cd.Val.nil{}, Z), Nil{}), Cd.Step.done{Cd.Val.pap{k, e, Z}}, cut.step(fd, kd, Nv.Out.code(ol), Z),
    runs.trans(kd, N.St(Code.with(fd, Nv.Out.code(ol)), N.en2(Z, Cd.Val.nil{}, Z), Nil{}), t2, Cd.Step.done{Cd.Val.pap{k, e, Z}},
      (%Mk.le.pick(N.ms(ol), Mk.ms.le(Bk.Term.Lam{q, b}, sg, Nil{}, Some{k}, None{}, a)) : Runs(kd, N.St(Code.with(fd, Nv.Out.code(ol)), N.en2(Z, _, Z), Nil{}), t2);
        lam.arg.with(o, fd, q, k, kd, Z, x, s, fits.any(q, x, more.q(q, b, len(pr), m)))
        : Runs(kd, N.St(Code.with(fd, Nv.Out.code(ol)), N.en2(Z, Cd.Val.nil{}, Z), Nil{}), t2)),
      walk(pr, b, e, fs, sg, tn, k, fd, kd, Z, Cd.Val.con{x, Cd.Val.nil{}}, s, Nil{}, more.b(q, b, len(pr), m), hf, more.n(q, b, len(pr), m), hs)))

def called(v: Bk.Term, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bool, +pr: List<&2, Bool>, +e: Bool, +es: List<&2, Bool>, +xs: Cd.Val, +hl: {Nat.is_le(1n+len(pr), Fc.Term.lams(v)) == True{} : Bool},
  +ha: {Fc.Flags.first(Nv.Term.is_dead_fun(v), Fc.Term.flags(v)) == Con{d, app(pr, Con{e, es})} : List<&2, Bool>}, +hx: Fits(Con{d, pr}, xs)) -> Called(ds, k, v, xs, e):
  match v:
    case Bk.Term.Lam{+q, +b}:
      (+x, +s, +ex, +hs) = hx
      +hh = {first.fl(Fc.Term.flags(b), Cd.Quan.is_dead(q), d, pr, e, es, ha) : K.P2({Cd.Quan.is_dead(q) == d : Bool}, Sigma<&2, &2, List<&2, Bool>, fs => {Fc.Term.flags(b) == Some{app(pr, Con{e, fs})} : Maybe<&2, List<&2, Bool>>}>)}
      %Equal.sym(Cd.Val, xs, N.ar(d, x, s), ex) : Called(ds, k, Bk.Term.Lam{q, b}, _, e)
      %K.p2.fst({Cd.Quan.is_dead(q) == d : Bool}, Sigma<&2, &2, List<&2, Bool>, fs => {Fc.Term.flags(b) == Some{app(pr, Con{e, fs})} : Maybe<&2, List<&2, Bool>>}>, hh) : Called(ds, k, Bk.Term.Lam{q, b}, N.ar(_, x, s), e)
      called.lam(ds, k, q, b, pr, e, x, s, lams.s(q, b, len(pr), hl), hs, K.p2.snd({Cd.Quan.is_dead(q) == d : Bool}, Sigma<&2, &2, List<&2, Bool>, fs => {Fc.Term.flags(b) == Some{app(pr, Con{e, fs})} : Maybe<&2, List<&2, Bool>>}>, hh))
    case Bk.Term.Var{+t0}:
      le.zero(Called(ds, k, Bk.Term.Var{t0}, xs, e), len(pr), hl)
    case Bk.Term.Ref{+t0}:
      le.zero(Called(ds, k, Bk.Term.Ref{t0}, xs, e), len(pr), hl)
    case Bk.Term.Ann{+t0, +t1}:
      le.zero(Called(ds, k, Bk.Term.Ann{t0, t1}, xs, e), len(pr), hl)
    case Bk.Term.Let{+t0, +t1, +t2}:
      le.zero(Called(ds, k, Bk.Term.Let{t0, t1, t2}, xs, e), len(pr), hl)
    case Bk.Term.Typ{+t0}:
      le.zero(Called(ds, k, Bk.Term.Typ{t0}, xs, e), len(pr), hl)
    case Bk.Term.Min{+t0, +t1}:
      le.zero(Called(ds, k, Bk.Term.Min{t0, t1}, xs, e), len(pr), hl)
    case Bk.Term.All{+t0, +t1, +t2}:
      le.zero(Called(ds, k, Bk.Term.All{t0, t1, t2}, xs, e), len(pr), hl)
    case Bk.Term.App{+t0, +t1, +t2}:
      le.zero(Called(ds, k, Bk.Term.App{t0, t1, t2}, xs, e), len(pr), hl)
    case Bk.Term.Sig{+t0, +t1, +t2}:
      le.zero(Called(ds, k, Bk.Term.Sig{t0, t1, t2}, xs, e), len(pr), hl)
    case Bk.Term.Tup{+t0, +t1, +t2}:
      le.zero(Called(ds, k, Bk.Term.Tup{t0, t1, t2}, xs, e), len(pr), hl)
    case Bk.Term.Prj{+t0}:
      le.zero(Called(ds, k, Bk.Term.Prj{t0}, xs, e), len(pr), hl)
    case Bk.Term.Enu{+t0}:
      le.zero(Called(ds, k, Bk.Term.Enu{t0}, xs, e), len(pr), hl)
    case Bk.Term.Lab{+t0}:
      le.zero(Called(ds, k, Bk.Term.Lab{t0}, xs, e), len(pr), hl)
    case Bk.Term.Mat{+t0, +t1, +t2}:
      le.zero(Called(ds, k, Bk.Term.Mat{t0, t1, t2}, xs, e), len(pr), hl)
    case Bk.Term.Efq{}:
      le.zero(Called(ds, k, Bk.Term.Efq{}, xs, e), len(pr), hl)
    case Bk.Term.Eql{+t0, +t1, +t2}:
      le.zero(Called(ds, k, Bk.Term.Eql{t0, t1, t2}, xs, e), len(pr), hl)
    case Bk.Term.Rfl{}:
      le.zero(Called(ds, k, Bk.Term.Rfl{}, xs, e), len(pr), hl)
    case Bk.Term.Rwt{+t0, +t1, +t2}:
      le.zero(Called(ds, k, Bk.Term.Rwt{t0, t1, t2}, xs, e), len(pr), hl)

def def.with.fun(fd: Bool, +k: List<&2, Word(8n)>, +d: Bool, +c: Cd.Code) ->
  {Bw.Def.with(fd, Cd.Def.fun{k, d, c}) == Cd.Def.fun{k, d, Code.with(fd, c)} : Cd.Def}:
  match fd:
    case True{}:
      {==}
    case False{}:
      {==}

def find.fun.made(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +b: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, +ht: {Nv.Term.is_fun(v) == True{} : Bool}) ->
  {Cd.Def.find(Bw.Book.made(ds), k) == Some{Cd.Def.fun{k, Nv.Term.is_dead_fun(v), Code.with(Bw.Book.found(ds), Gh.dcode(Nv.Sigs.of(ds), k, v))}} : Maybe<&2, Cd.Def>}:
  +fd = Bw.Book.found(ds)
  +c = Gh.dcode(Nv.Sigs.of(ds), k, v)
  Equal.trans(Maybe<&2, Cd.Def>, Cd.Def.find(Bw.Book.made(ds), k), Bw.Maybe.with(fd, Cd.Def.find(Nv.Book.code(ds), k)), Some{Cd.Def.fun{k, Nv.Term.is_dead_fun(v), Code.with(fd, c)}},
    Bw.find.made(ds, k),
    Equal.trans(Maybe<&2, Cd.Def>, Bw.Maybe.with(fd, Cd.Def.find(Nv.Book.code(ds), k)), Some{Bw.Def.with(fd, Cd.Def.fun{k, Nv.Term.is_dead_fun(v), c})}, Some{Cd.Def.fun{k, Nv.Term.is_dead_fun(v), Code.with(fd, c)}},
      Equal.cong(Maybe<&2, Cd.Def>, Maybe<&2, Cd.Def>, z => Bw.Maybe.with(fd, z), Cd.Def.find(Nv.Book.code(ds), k), Some{Cd.Def.fun{k, Nv.Term.is_dead_fun(v), c}}, Sg.find.fun(ds, k, v, b, ht)),
      Equal.cong(Cd.Def, Maybe<&2, Cd.Def>, z => Some{z}, Bw.Def.with(fd, Cd.Def.fun{k, Nv.Term.is_dead_fun(v), c}), Cd.Def.fun{k, Nv.Term.is_dead_fun(v), Code.with(fd, c)}, def.with.fun(fd, k, Nv.Term.is_dead_fun(v), c))))

def few.gets(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +xs: Cd.Val, +e: Bool, +kf: List<&2, Cd.Frame>, +b: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, +ht: {Nv.Term.is_fun(v) == True{} : Bool}, h: Called(ds, k, v, xs, e)) ->
  O.Gets(Bw.Book.made(ds), Cd.Step.call(Cd.Def.find(Bw.Book.made(ds), k), xs, kf), Cd.Val.pap{k, e, xs}, kf):
  (+n, g) = h
  +c = Code.with(Bw.Book.found(ds), Gh.dcode(Nv.Sigs.of(ds), k, v))
  %Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(Bw.Book.made(ds), k), Some{Cd.Def.fun{k, Nv.Term.is_dead_fun(v), c}}, find.fun.made(ds, k, v, b, ht)) : O.Gets(Bw.Book.made(ds), Cd.Step.call(_, xs, kf), Cd.Val.pap{k, e, xs}, kf)
  O.gets.on(n, Bw.Book.made(ds), Cd.State{c, P.en1(xs), Nil{}}, Cd.Val.pap{k, e, xs}, kf, g)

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

# what Build knows of the def k of the body v
def few.if(t: Bool, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +d: Bool, +pr: List<&2, Bool>, +e: Bool, +es: List<&2, Bool>, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, +b: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, +ht: {Nv.Term.is_fun(v) == t : Bool},
  +ha: {Fc.Def.args(t, v) == Con{d, app(pr, Con{e, es})} : List<&2, Bool>}, +hw: {Nat.is_lt(len(pr), Nat.min(Fc.Term.lams(v), len(Fc.Def.args(t, v)))) == True{} : Bool}, +hx: Fits(Con{d, pr}, xs)) ->
  O.Gets(Bw.Book.made(ds), Cd.Step.call(Cd.Def.find(Bw.Book.made(ds), k), xs, kf), Cd.Val.pap{k, e, xs}, kf):
  match t:
    case True{}:
      few.gets(ds, k, v, xs, e, kf, b, ht, called(v, ds, k, d, pr, e, es, xs, lt.le(len(pr), Fc.Term.lams(v), K.p2.fst({Nat.is_lt(len(pr), Fc.Term.lams(v)) == True{} : Bool}, {Nat.is_lt(len(pr), len(Fc.Def.args(True{}, v))) == True{} : Bool}, Ar.lt.min(len(pr), Fc.Term.lams(v), len(Fc.Def.args(True{}, v)), hw))), ha, hx))
    case False{}:
      K.ff(O.Gets(Bw.Book.made(ds), Cd.Step.call(Cd.Def.find(Bw.Book.made(ds), k), xs, kf), Cd.Val.pap{k, e, xs}, kf), Equal.cong(List<&2, Bool>, Bool, z => is_con(z), Nil{}, Con{d, app(pr, Con{e, es})}, ha))

def few.found(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -i: Fc.Info, +h: {D.Info.of(ds, k) == Some{i} : Maybe<&2, Fc.Info>}, +d: Bool, +pr: List<&2, Bool>, +e: Bool, +es: List<&2, Bool>, +ha: {Info.flags(i) == Con{d, app(pr, Con{e, es})} : List<&2, Bool>},
  +hw: {Nat.is_lt(len(pr), Info.few(i)) == True{} : Bool}, +xs: Cd.Val, +hx: Fits(Con{d, pr}, xs), +kf: List<&2, Cd.Frame>, f: Df.Found<ds, k>) -> O.Gets(Bw.Book.made(ds), Cd.Step.call(Cd.Def.find(Bw.Book.made(ds), k), xs, kf), Cd.Val.pap{k, e, xs}, kf):
  match f:
    case Df.Found.none{_, g}:
      Df.info.no(O.Gets(Bw.Book.made(ds), Cd.Step.call(Cd.Def.find(Bw.Book.made(ds), k), xs, kf), Cd.Val.pap{k, e, xs}, kf), i, Equal.trans(Maybe<&2, Fc.Info>, None{}, D.Info.of(ds, k), Some{i}, Equal.sym(Maybe<&2, Fc.Info>, D.Info.of(ds, k), None{}, g), h))
    case Df.Found.def{+v, +b, _, g}:
      +j = Df.info(ds, k, v)
      +ij = {Df.info.inj(j, i, Equal.trans(Maybe<&2, Fc.Info>, Some{j}, D.Info.of(ds, k), Some{i}, Equal.sym(Maybe<&2, Fc.Info>, D.Info.of(ds, k), Some{j}, g), h)) : {j == i : Fc.Info}}
      few.if(Nv.Term.is_fun(v), ds, k, v, d, pr, e, es, xs, kf, b, {==},
        (%Equal.sym(Fc.Info, j, i, ij) : {Info.flags(_) == Con{d, app(pr, Con{e, es})} : List<&2, Bool>}; ha : {Info.flags(j) == Con{d, app(pr, Con{e, es})} : List<&2, Bool>}),
        (%Equal.sym(Fc.Info, j, i, ij) : {Nat.is_lt(len(pr), Info.few(_)) == True{} : Bool}; hw : {Nat.is_lt(len(pr), Info.few(j)) == True{} : Bool}), hx)

# FACT 1c: the call of the def k with the arguments xs, of the flags d and pr, gives k on
# them, when there are at most as many as Build says, and k takes more: e says whether the
# next one is dead
def few(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -i: Fc.Info, +h: {D.Info.of(ds, k) == Some{i} : Maybe<&2, Fc.Info>}, +d: Bool, +pr: List<&2, Bool>, +e: Bool, +es: List<&2, Bool>, +ha: {Info.flags(i) == Con{d, app(pr, Con{e, es})} : List<&2, Bool>},
  +hw: {Nat.is_lt(len(pr), Info.few(i)) == True{} : Bool}, +xs: Cd.Val, +hx: Fits(Con{d, pr}, xs), +kf: List<&2, Cd.Frame>) -> O.Gets(Bw.Book.made(ds), Cd.Step.call(Cd.Def.find(Bw.Book.made(ds), k), xs, kf), Cd.Val.pap{k, e, xs}, kf):
  few.found(ds, k, i, h, d, pr, e, es, ha, hw, xs, hx, kf, Df.found(ds, k))
