# Naive: a run that comes to right states, and its frames
# =======================================================
#
# Kept: the run from s comes to a state of a Cf that is right (state.bend), or it gets stuck on right frames. Then it is never wrong, and each state of it is
# Kept too (kept.run). frame.at: a frame of a right state can go on with some value, over those below it, and that run is Kept.

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Code/proofs/fate.bend as F
import ../impl.bend as Nv
import ./kit.bend as K
import ./ghost.bend as Gh
import ./pend.bend as Pd
import ./state.bend as S
import ./state3.bend as S3
import ./step.bend as St
import ./good.bend as G
import ./sigs.bend as Sg
import ../../Names/impl.bend as Nm

def Fms() -> Data:
  List<&2, Cd.Frame>

def MF() -> Data:
  Maybe<&2, List<&2, Cd.Frame>>

def is_stuck(s: Cd.Step) -> Bool:
  match s:
    case Cd.Step.stuck{}:
      True{}
    case _:
      False{}

type Kept<-ds: List<&2, Bk.Def>, -s: Cd.Step> is Data:
  Kept.on{c: S.Cf, j: Nat, ok: S.Ok(c, ds), live: {is_stuck(S.kst(ds, c, Nil{})) == False{} : Bool}, e: {Cd.State.run(j, Nv.Book.code(ds), s) == S.kst(ds, c, Nil{}) : Cd.Step}}
  Kept.halts{gs: List<&2, S.Fr>, ok: S.FsOk(gs, ds), j: Nat, e: {K.halt(j, Nv.Book.code(ds), s) == Some{S.kfs(Nv.Sigs.of(ds), gs, Nil{})} : MF()}}
  Kept.stuck{e: {s == Cd.Step.stuck{} : Cd.Step}}

# Runs
# ----

def stuck.no(-X: Type, -s: Cd.Step, e: {s == Cd.Step.stuck{} : Cd.Step}, live: {is_stuck(s) == False{} : Bool}) -> X:
  K.ft(X, (%e : {is_stuck(_) == False{} : Bool}; live))

# n is at most j, or more than it
type Cut<-n: Nat, -j: Nat> is Data:
  Cut.le{i: Nat, e: {Nat.add(n, i) == j : Nat}}
  Cut.gt{i: Nat, e: {Nat.add(j, 1n+i) == n : Nat}}

def cut.up(-n: Nat, -j: Nat, c: Cut<n, j>) -> Cut<1n+n, 1n+j>:
  match c:
    case Cut.le{+i, e}:
      Cut.le{i, Equal.cong(Nat, Nat, z => 1n+z, Nat.add(n, i), j, e)}
    case Cut.gt{+i, e}:
      Cut.gt{i, Equal.cong(Nat, Nat, z => 1n+z, Nat.add(j, 1n+i), n, e)}

def cut(n: Nat, j: Nat) -> Cut<n, j>:
  match n j:
    case 0n +j0:
      Cut.le{j0, {==}}
    case 1n+(+m) 0n:
      Cut.gt{m, {==}}
    case 1n+m 1n+i:
      cut.up(m, i, cut(m, i))

# run j is run n and then i steps
def run.split(+n: Nat, +i: Nat, -j: Nat, +kd: List<&2, Cd.Def>, +s: Cd.Step, e: {Nat.add(n, i) == j : Nat}) -> {Cd.State.run(i, kd, Cd.State.run(n, kd, s)) == Cd.State.run(j, kd, s) : Cd.Step}:
  %e : {Cd.State.run(i, kd, Cd.State.run(n, kd, s)) == Cd.State.run(_, kd, s) : Cd.Step}
  Equal.sym(Cd.Step, Cd.State.run(Nat.add(n, i), kd, s), Cd.State.run(i, kd, Cd.State.run(n, kd, s)), K.run_add(n, i, kd, s))

def halt.done(-X: Type, n: Nat, -kd: List<&2, Cd.Def>, -v: Cd.Val, -fs: Fms(), g: {K.halt(n, kd, Cd.Step.done{v}) == Some{fs} : MF()}) -> X:
  K.halt.no(X, fs, K.halt.done(n, kd, v, Some{fs}, g))

def halt.wrong(-X: Type, n: Nat, -kd: List<&2, Cd.Def>, -fs: Fms(), g: {K.halt(n, kd, Cd.Step.wrong{}) == Some{fs} : MF()}) -> X:
  K.halt.no(X, fs, K.halt.wrong(n, kd, Some{fs}, g))

def halt.stuck(-X: Type, n: Nat, -kd: List<&2, Cd.Def>, -fs: Fms(), g: {K.halt(n, kd, Cd.Step.stuck{}) == Some{fs} : MF()}) -> X:
  K.halt.no(X, fs, K.halt.stuck(n, kd, Some{fs}, g))

# where s gets stuck in j steps, its state after n steps is stuck, or gets stuck on the same frames
type Hs<-kd: List<&2, Cd.Def>, -s: Cd.Step, -fs: Fms()> is Data:
  Hs.on{j: Nat, e: {K.halt(j, kd, s) == Some{fs} : MF()}}
  Hs.off{e: {s == Cd.Step.stuck{} : Cd.Step}}

def hs.next(u: Cd.Step, -f0: Fms(), n: Nat, +j: Nat, +kd: List<&2, Cd.Def>, -fs: Fms(), h: {K.halt.of(u, f0, K.halt(j, kd, u)) == Some{fs} : MF()}, ih: @+t: Cd.State -> {K.halt(j, kd, Cd.Step.next{t}) == Some{fs} : MF()} -> Hs<kd, Cd.State.run(n, kd, Cd.Step.next{t}), fs>) -> Hs<kd, Cd.State.run(n, kd, u), fs>:
  match u:
    case Cd.Step.next{+t}:
      ih(t, h)
    case Cd.Step.done{+v}:
      halt.done(Hs<kd, Cd.State.run(n, kd, Cd.Step.done{v}), fs>, j, kd, v, fs, h)
    case Cd.Step.stuck{}:
      Hs.off{F.run.stuck(n, kd)}
    case Cd.Step.wrong{}:
      halt.wrong(Hs<kd, Cd.State.run(n, kd, Cd.Step.wrong{}), fs>, j, kd, fs, h)

def hs.zero(-X: Type, -kd: List<&2, Cd.Def>, -t: Cd.State, -fs: Fms(), h: {K.halt(0n, kd, Cd.Step.next{t}) == Some{fs} : MF()}) -> X:
  K.halt.no(X, fs, h)

def hs.run(n: Nat, j: Nat, +kd: List<&2, Cd.Def>, +t: Cd.State, -fs: Fms(), h: {K.halt(j, kd, Cd.Step.next{t}) == Some{fs} : MF()}) -> Hs<kd, Cd.State.run(n, kd, Cd.Step.next{t}), fs>:
  match n j:
    case 0n +j0:
      Hs.on{j0, h}
    case 1n+(+m) 0n:
      hs.zero(Hs<kd, Cd.State.run(1n+m, kd, Cd.Step.next{t}), fs>, kd, t, fs, h)
    case 1n+(+m) 1n+(+i):
      hs.next(Cd.State.step(kd, t), K.State.after(kd, t), m, i, kd, fs, h, +t2 => h2 => hs.run(m, i, kd, t2, fs, h2))

def hs.at(+n: Nat, s: Cd.Step, +j: Nat, +kd: List<&2, Cd.Def>, -fs: Fms(), h: {K.halt(j, kd, s) == Some{fs} : MF()}) -> Hs<kd, Cd.State.run(n, kd, s), fs>:
  match s:
    case Cd.Step.next{+t}:
      hs.run(n, j, kd, t, fs, h)
    case Cd.Step.done{+v}:
      halt.done(Hs<kd, Cd.State.run(n, kd, Cd.Step.done{v}), fs>, j, kd, v, fs, h)
    case Cd.Step.stuck{}:
      Hs.off{F.run.stuck(n, kd)}
    case Cd.Step.wrong{}:
      halt.wrong(Hs<kd, Cd.State.run(n, kd, Cd.Step.wrong{}), fs>, j, kd, fs, h)

def halts.run(+n: Nat, +ds: List<&2, Bk.Def>, +s: Cd.Step, +gs: List<&2, S.Fr>, ok: S.FsOk(gs, ds), h: Hs<Nv.Book.code(ds), Cd.State.run(n, Nv.Book.code(ds), s), S.kfs(Nv.Sigs.of(ds), gs, Nil{})>) -> Kept<ds, Cd.State.run(n, Nv.Book.code(ds), s)>:
  match h:
    case Hs.on{+j, e}:
      Kept.halts{gs, ok, j, e}
    case Hs.off{e}:
      Kept.stuck{e}

# the frames before a last step that is stuck
def near.at(x: Cd.Step, +m: Nat, +kd: List<&2, Cd.Def>, +s: Cd.Step, +fs: Fms(), +ex: {Cd.State.run(m, kd, s) == x : Cd.Step}, ef: {K.Step.after(kd, x) == Some{fs} : MF()}, es: {Cd.State.run(1n+m, kd, s) == Cd.Step.stuck{} : Cd.Step}) -> K.KG(kd, s, fs):
  match x:
    case Cd.Step.next{+t}:
      +e1 = {Equal.trans(Cd.Step, Cd.State.step(kd, t), Cd.State.run(1n+m, kd, s), Cd.Step.stuck{}, Equal.sym(Cd.Step, Cd.State.run(1n+m, kd, s), Cd.State.step(kd, t), S.run.last(m, kd, s, t, ex)), es) : {Cd.State.step(kd, t) == Cd.Step.stuck{} : Cd.Step}}
      (Nat.add(m, 1n), K.halt.run(m, 1n, kd, s, Cd.Step.next{t}, fs, ex,
        (%Equal.sym(Cd.Step, Cd.State.step(kd, t), Cd.Step.stuck{}, e1) : {K.halt.of(_, K.State.after(kd, t), None{}) == Some{fs} : MF()}; ef)))
    case Cd.Step.done{+v}:
      K.halt.no(K.KG(kd, s, fs), fs, ef)
    case Cd.Step.stuck{}:
      K.halt.no(K.KG(kd, s, fs), fs, ef)
    case Cd.Step.wrong{}:
      K.halt.no(K.KG(kd, s, fs), fs, ef)

def near.kg(+kd: List<&2, Cd.Def>, +s: Cd.Step, -u: Cd.Step, +fs: Fms(), h: S.Near(kd, s, u, fs), e: {u == Cd.Step.stuck{} : Cd.Step}) -> K.KG(kd, s, fs):
  (+m, (ef, es)) = h
  near.at(Cd.State.run(m, kd, s), m, kd, s, fs, {==}, ef, Equal.trans(Cd.Step, Cd.State.run(1n+m, kd, s), u, Cd.Step.stuck{}, es, e))

# States of a Cf
# --------------

def stuck.of(s: Cd.Step, e: {is_stuck(s) == True{} : Bool}) -> {s == Cd.Step.stuck{} : Cd.Step}:
  match s:
    case Cd.Step.stuck{}:
      {==}
    case Cd.Step.next{+t}:
      K.ff({Cd.Step.next{t} == Cd.Step.stuck{} : Cd.Step}, e)
    case Cd.Step.done{+v}:
      K.ff({Cd.Step.done{v} == Cd.Step.stuck{} : Cd.Step}, e)
    case Cd.Step.wrong{}:
      K.ff({Cd.Step.wrong{} == Cd.Step.stuck{} : Cd.Step}, e)

def ns.ret(-v: Cd.Val, f: Cd.Frame, -kf: Fms()) -> {is_stuck(Cd.Step.ret(v, Con{f, kf})) == False{} : Bool}:
  match f:
    case Cd.Frame{_, _}:
      {==}

def ns.tup(d: Bool, -q: Bk.Quan, -a: Cd.Val, -b: Cd.Val, -kf: Fms()) -> {is_stuck(Cd.Step.eval.tup(d, q, a, b, kf)) == False{} : Bool}:
  match d:
    case True{}:
      {==}
    case False{}:
      {==}

def ns.call(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, -vs: Cd.Val, -kf: Fms(), h: S.DefOk(ds, k, v)) -> {is_stuck(Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), vs, kf)) == False{} : Bool}:
  (hb, ht) = h
  %Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(Nv.Book.code(ds), k), Some{Cd.Def.fun{k, Nv.Term.is_dead_fun(v), Gh.dcode(Nv.Sigs.of(ds), k, v)}}, Sg.find.fun(ds, k, v, hb, ht)) : {is_stuck(Cd.Step.call(_, vs, kf)) == False{} : Bool}
  {==}

def ns.fr(f: S.Fr, +sg: Nm.Trie<Nv.Sig>, -v: Cd.Val, +kf: Fms()) -> {is_stuck(Cd.Step.ret(v, S.kfr(sg, f, kf))) == False{} : Bool}:
  match f:
    case S.Fr.sl{+k, _, +R, +q, +rest, +es}:
      ns.ret(v, S.kf.slot(R, sg), S.spf(sg, rest, es, k, Con{Cd.Quan.is_dead(q), S.dl(R)}, kf))
    case S.Fr.arg{_, _, _}:
      {==}
    case S.Fr.fun{_, _}:
      {==}
    case S.Fr.fun0{_, _, _}:
      {==}
    case S.Fr.app{_, _, _, _}:
      {==}
    case S.Fr.let{_, _, _}:
      {==}
    case S.Fr.tupb{_, _, _}:
      {==}
    case S.Fr.tupa{_, _}:
      {==}
    case S.Fr.rawb{_, _}:
      {==}
    case S.Fr.rwt{_, _, _}:
      {==}
    case S.Fr.minb{_, _}:
      {==}
    case S.Fr.mina{_}:
      {==}
    case S.Fr.start{_}:
      {==}

def no.no(-X: Type, -b: Bool, e: {b == True{} : Bool}, f: {b == False{} : Bool}) -> X:
  K.ff(X, (%f : {_ == True{} : Bool}; e))

def Hp(-ds: List<&2, Bk.Def>, -s: Cd.Step) -> Data:
  Sigma<&2, &2, List<&2, S.Fr>, gs => K.P2(S.FsOk(gs, ds), K.KG(Nv.Book.code(ds), s, S.kfs(Nv.Sigs.of(ds), gs, Nil{})))>

# s goes to the state d, which is stuck at once: so it is a call
def lands(d: S.Cf, +ds: List<&2, Bk.Def>, +s: Cd.Step, ok: S.Ok(d, ds), est: {is_stuck(S.kst(ds, d, Nil{})) == True{} : Bool}, l: S.Lands(d, ds, Nil{}, s)) -> Hp(ds, s):
  match d:
    case S.Cf.cal{+f, +q, +x, +fs}:
      (+gs, (hg, hn)) = l
      (gs, (hg, near.kg(Nv.Book.code(ds), s, S.kst(ds, S.Cf.cal{f, q, x, fs}, Nil{}), S.kfs(Nv.Sigs.of(ds), gs, Nil{}), hn, stuck.of(S.kst(ds, S.Cf.cal{f, q, x, fs}, Nil{}), est))))
    case S.Cf.ev{_, _, _}:
      K.ff(Hp(ds, s), est)
    case S.Cf.sa{_, _, _, _, _, _}:
      K.ff(Hp(ds, s), est)
    case S.Cf.sp{_, _, _, _, _, Nil{}, _, _}:
      K.ff(Hp(ds, s), est)
    case S.Cf.sp{_, _, _, _, _, Con{S.SI{_, _}, _}, _, _}:
      K.ff(Hp(ds, s), est)
    case S.Cf.ret{_, Nil{}}:
      K.ff(Hp(ds, s), est)
    case S.Cf.ret{+g, Con{+f, +fs}}:
      no.no(Hp(ds, s), is_stuck(S.kst(ds, S.Cf.ret{g, Con{f, fs}}, Nil{})), est, ns.fr(f, Nv.Sigs.of(ds), Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, Nil{})))
    case S.Cf.tp{+q, +a, +b, +fs}:
      no.no(Hp(ds, s), is_stuck(S.kst(ds, S.Cf.tp{q, a, b, fs}, Nil{})), est, ns.tup(Cd.Quan.is_dead(q), q, Gh.val(Nv.Sigs.of(ds), a), Gh.val(Nv.Sigs.of(ds), b), S.kfs(Nv.Sigs.of(ds), fs, Nil{})))
    case S.Cf.bd{_, _}:
      K.ff(Hp(ds, s), est)
    case S.Cf.dc{+k, +v, +q, +a, +R, +fs}:
      (hd, _, _, _) = ok
      no.no(Hp(ds, s), is_stuck(S.kst(ds, S.Cf.dc{k, v, q, a, R, fs}, Nil{})), est, ns.call(ds, k, v, Gh.vl(Nv.Sigs.of(ds), Gh.G.arg{q, a, R}), S.kfs(Nv.Sigs.of(ds), fs, Nil{}), hd))

# the state of a Cf that is right
def kept.of(b: Bool, +ds: List<&2, Bk.Def>, +c: S.Cf, +ok: S.Ok(c, ds), +e: {is_stuck(S.kst(ds, c, Nil{})) == b : Bool}) -> Kept<ds, S.kst(ds, c, Nil{})>:
  match b:
    case True{}:
      Kept.stuck{stuck.of(S.kst(ds, c, Nil{}), e)}
    case False{}:
      Kept.on{c, 0n, ok, e, {==}}

# FACT
def kept.good(+ds: List<&2, Bk.Def>, +s: Cd.Step, g: G.Good(ds, s)) -> Kept<ds, s>:
  (+c, (ok, e)) = g
  %e : Kept<ds, _>
  kept.of(is_stuck(S.kst(ds, c, Nil{})), ds, c, ok, {==})

def hp.run(+n: Nat, +ds: List<&2, Bk.Def>, +s: Cd.Step, h: Hp(ds, s)) -> Kept<ds, Cd.State.run(n, Nv.Book.code(ds), s)>:
  (+gs, (ok, (+j, e))) = h
  halts.run(n, ds, s, gs, ok, hs.at(n, s, j, Nv.Book.code(ds), S.kfs(Nv.Sigs.of(ds), gs, Nil{}), e))

# Many steps
# ----------

def le.down(a: Nat, f: Nat, h: {Nat.is_le(1n+a, f) == True{} : Bool}) -> {Nat.is_le(a, f) == True{} : Bool}:
  match a f:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+b 0n:
      K.ff({Nat.is_le(1n+b, 0n) == True{} : Bool}, h)
    case 1n+b 1n+g:
      le.down(b, g, h)

def le.rest(j: Nat, +b: Nat, +f: Nat, h: {Nat.is_le(Nat.add(j, b), f) == True{} : Bool}) -> {Nat.is_le(b, f) == True{} : Bool}:
  match j:
    case 0n:
      h
    case 1n+(+i):
      le.rest(i, b, f, le.down(Nat.add(i, b), f, h))

def le.zero(-X: Type, -n: Nat, h: {Nat.is_le(1n+n, 0n) == True{} : Bool}) -> X:
  K.ff(X, h)

def Walk(-f: Nat, -ds: List<&2, Bk.Def>) -> Type:
  @+m: Nat -> @+c: S.Cf -> @ok: S.Ok(c, ds) -> @live: {is_stuck(S.kst(ds, c, Nil{})) == False{} : Bool} -> @le: {Nat.is_le(m, f) == True{} : Bool} -> Kept<ds, Cd.State.run(m, Nv.Book.code(ds), S.kst(ds, c, Nil{}))>

# s comes to d in j steps
def past(+n: Nat, +j: Nat, c: Cut<n, j>, -f: Nat, +ds: List<&2, Bk.Def>, +s: Cd.Step, +d: S.Cf, ok: S.Ok(d, ds), live: {is_stuck(S.kst(ds, d, Nil{})) == False{} : Bool}, +e: {Cd.State.run(j, Nv.Book.code(ds), s) == S.kst(ds, d, Nil{}) : Cd.Step},
  le: @+i: Nat -> {Nat.add(j, 1n+i) == n : Nat} -> {Nat.is_le(1n+i, f) == True{} : Bool}, ih: Walk(f, ds)) -> Kept<ds, Cd.State.run(n, Nv.Book.code(ds), s)>:
  match c:
    case Cut.le{+i, e1}:
      Kept.on{d, i, ok, live, Equal.trans(Cd.Step, Cd.State.run(i, Nv.Book.code(ds), Cd.State.run(n, Nv.Book.code(ds), s)), Cd.State.run(j, Nv.Book.code(ds), s), S.kst(ds, d, Nil{}), run.split(n, i, j, Nv.Book.code(ds), s, e1), e)}
    case Cut.gt{+i, +e1}:
      %run.split(j, 1n+i, n, Nv.Book.code(ds), s, e1) : Kept<ds, _>
      %Equal.sym(Cd.Step, Cd.State.run(j, Nv.Book.code(ds), s), S.kst(ds, d, Nil{}), e) : Kept<ds, Cd.State.run(1n+i, Nv.Book.code(ds), _)>
      ih(1n+i, d, ok, live, le(i, e1))

def walk.go(b: Bool, +n: Nat, +ds: List<&2, Bk.Def>, +s: Cd.Step, +d: S.Cf, +ok: S.Ok(d, ds), l: S.Lands(d, ds, Nil{}, s), +eb: {is_stuck(S.kst(ds, d, Nil{})) == b : Bool},
  h: @live: {is_stuck(S.kst(ds, d, Nil{})) == False{} : Bool} -> Kept<ds, Cd.State.run(n, Nv.Book.code(ds), s)>) -> Kept<ds, Cd.State.run(n, Nv.Book.code(ds), s)>:
  match b:
    case True{}:
      hp.run(n, ds, s, lands(d, ds, s, ok, eb, l))
    case False{}:
      h(eb)

def le.step(+j: Nat, +i: Nat, -n: Nat, +f: Nat, le: {Nat.is_le(n, 1n+f) == True{} : Bool}, e: {Nat.add(1n+j, 1n+i) == n : Nat}) -> {Nat.is_le(1n+i, f) == True{} : Bool}:
  le.rest(j, 1n+i, f, (%Equal.sym(Nat, Nat.add(1n+j, 1n+i), n, e) : {Nat.is_le(_, 1n+f) == True{} : Bool}; le))

def walk.halts(+n: Nat, +ds: List<&2, Bk.Def>, +s: Cd.Step, live: {is_stuck(s) == False{} : Bool}, h: S.Halts<ds, Nil{}, s>) -> Kept<ds, Cd.State.run(n, Nv.Book.code(ds), s)>:
  match h:
    case S.Halts.on{+gs, ok, k}:
      hp.run(n, ds, s, (gs, (ok, k)))
    case S.Halts.now{e}:
      stuck.no(Kept<ds, Cd.State.run(n, Nv.Book.code(ds), s)>, s, e, live)

def walk.res(+n: Nat, +f: Nat, +ds: List<&2, Bk.Def>, +c: S.Cf, live: {is_stuck(S.kst(ds, c, Nil{})) == False{} : Bool}, le: {Nat.is_le(n, 1n+f) == True{} : Bool}, r: S.Res<ds, Nil{}, c>, ih: Walk(f, ds)) -> Kept<ds, Cd.State.run(n, Nv.Book.code(ds), S.kst(ds, c, Nil{}))>:
  match r:
    case S.Res.go{+d, _, +ok, +w, _, k, _, l, _}:
      (+j, ej) = k
      walk.go(is_stuck(S.kst(ds, d, Nil{})), n, ds, S.kst(ds, c, Nil{}), d, ok, l, {==},
        lv => past(n, 1n+j, cut(n, 1n+j), f, ds, S.kst(ds, c, Nil{}), d, ok, lv, K.run.of(1n+j, Nv.Book.code(ds), S.kst(ds, c, Nil{}), S.kst(ds, d, Nil{}), w, ej), +i => e => le.step(j, i, n, f, le, e), ih))
    case S.Res.stuck{_, _, _, h, _}:
      walk.halts(n, ds, S.kst(ds, c, Nil{}), live, h)
    case S.Res.fin{+g, hf, hw, e}:
      %Equal.sym(S.Cf, c, S.Cf.ret{g, Nil{}}, e) : Kept<ds, Cd.State.run(n, Nv.Book.code(ds), S.kst(ds, _, Nil{}))>
      Kept.on{S.Cf.ret{g, Nil{}}, 0n, (hf, (hw, {==})), {==}, K.run_done(n, Nv.Book.code(ds), Gh.val(Nv.Sigs.of(ds), g))}

def walk.zero(n: Nat, +ds: List<&2, Bk.Def>, +c: S.Cf, ok: S.Ok(c, ds), live: {is_stuck(S.kst(ds, c, Nil{})) == False{} : Bool}, le: {Nat.is_le(n, 0n) == True{} : Bool}) -> Kept<ds, Cd.State.run(n, Nv.Book.code(ds), S.kst(ds, c, Nil{}))>:
  match n:
    case 0n:
      Kept.on{c, 0n, ok, live, {==}}
    case 1n+(+m):
      le.zero(Kept<ds, Cd.State.run(1n+m, Nv.Book.code(ds), S.kst(ds, c, Nil{}))>, m, le)

def walk(f: Nat, +n: Nat, +ds: List<&2, Bk.Def>, +c: S.Cf, +ok: S.Ok(c, ds), live: {is_stuck(S.kst(ds, c, Nil{})) == False{} : Bool}, le: {Nat.is_le(n, f) == True{} : Bool}) -> Kept<ds, Cd.State.run(n, Nv.Book.code(ds), S.kst(ds, c, Nil{}))>:
  match f:
    case 0n:
      walk.zero(n, ds, c, ok, live, le)
    case 1n+(+g):
      walk.res(n, g, ds, c, live, le, St.step(c, ds, Nil{}, ok), +m => +d => o => v => l => walk(g, m, ds, d, o, v, l))

def le.refl(n: Nat) -> {Nat.is_le(n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+m:
      le.refl(m)

# FACT: each state of the run is Kept
def kept.run(+n: Nat, +ds: List<&2, Bk.Def>, +s: Cd.Step, k: Kept<ds, s>) -> Kept<ds, Cd.State.run(n, Nv.Book.code(ds), s)>:
  match k:
    case Kept.on{+c, +j, ok, live, +e}:
      past(n, j, cut(n, j), n, ds, s, c, ok, live, e, +i => e1 => le.rest(j, 1n+i, n, (%e1 : {Nat.is_le(Nat.add(j, 1n+i), _) == True{} : Bool}; le.refl(Nat.add(j, 1n+i)))), +m => +d => o => v => l => walk(n, m, ds, d, o, v, l))
    case Kept.halts{+gs, ok, +j, e}:
      hp.run(n, ds, s, (gs, (ok, (j, e))))
    case Kept.stuck{e}:
      %Equal.sym(Cd.Step, s, Cd.Step.stuck{}, e) : Kept<ds, Cd.State.run(n, Nv.Book.code(ds), _)>
      Kept.stuck{F.run.stuck(n, Nv.Book.code(ds))}

def kept.wrong(+ds: List<&2, Bk.Def>, k: Kept<ds, Cd.Step.wrong{}>) -> Empty:
  match k:
    case Kept.on{+c, +j, ok, _, e}:
      G.good.never(ds, S.kst(ds, c, Nil{}), (c, (ok, {==})), 0n,
        Equal.sym(Cd.Step, Cd.Step.wrong{}, S.kst(ds, c, Nil{}), (%F.run.wrong(j, Nv.Book.code(ds)) : {_ == S.kst(ds, c, Nil{}) : Cd.Step}; e)))
    case Kept.halts{+gs, _, +j, e}:
      halt.wrong(Empty, j, Nv.Book.code(ds), S.kfs(Nv.Sigs.of(ds), gs, Nil{}), e)
    case Kept.stuck{e}:
      K.ff(Empty, Equal.cong(Cd.Step, Bool, z => is_stuck(z), Cd.Step.wrong{}, Cd.Step.stuck{}, e))

# FACT: it is never wrong
def kept.never(+n: Nat, +ds: List<&2, Bk.Def>, +s: Cd.Step, k: Kept<ds, s>, w: {Cd.State.run(n, Nv.Book.code(ds), s) == Cd.Step.wrong{} : Cd.Step}) -> Empty:
  kept.wrong(ds, (%w : Kept<ds, _>; kept.run(n, ds, s, k)))
