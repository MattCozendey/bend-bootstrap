# Naive: each frame that waits in a state with a meaning can get any value
# =========================================================================
#
# The frames of the machine at a state Cf are S.kfs of frames Fr with a meaning. Here the frames are cut above any one of them: what is left are again frames with a meaning, or
# the frames of a call that waits for the list of its first arguments. So a value of the right sort may go to it, whatever the call above it does (anywhere.bend).

import Base
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./ghost.bend as Gh
import ./state.bend as S

def KF() -> Data:
  List<&2, Cd.Frame>

def On(js: KF(), fs: KF()) -> KF():
  List.append(&2, Cd.Frame, js, fs)

# What the frames gs wait for.
# term: the value of a term. list: the arguments of a call of k that are before rest; the last of them is dead or not as d says, and fl says it of those before it
type Waits<-ds: List<&2, Bk.Def>, -gs: KF()> is Data:
  Waits.term{fs: List<&2, S.Fr>, ok: S.FsOk(fs, ds), e: {gs == S.kfs(Nv.Sigs.of(ds), fs, Nil{}) : KF()}}
  Waits.list{k: List<&2, Word(8n)>, v: Bk.Term, rest: List<&2, S.SI>, es: Gh.G, d: Bool, fl: List<&2, Bool>, fs: List<&2, S.Fr>, def_ok: S.DefOk(ds, k, v), env: Gh.we(es, ds), ok: S.FsOk(fs, ds), few: S.CntOk(S.bln(fl), rest, v),
    e: {gs == S.spf(Nv.Sigs.of(ds), rest, es, k, Con{d, fl}, S.kfs(Nv.Sigs.of(ds), fs, Nil{})) : KF()}}

def rest(fs: KF()) -> KF():
  match fs:
    case Nil{}:
      Nil{}
    case Con{_, more}:
      more

def tail.eq(+x: Cd.Frame, +xs: KF(), +f: Cd.Frame, +gs: KF(), +ks: KF(), e: {Con{x, On(xs, Con{f, gs})} == ks : KF()}) -> {On(xs, Con{f, gs}) == rest(ks) : KF()}:
  Equal.cong(KF(), KF(), z => rest(z), Con{x, On(xs, Con{f, gs})}, ks, e)

def is_nil(fs: KF()) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def nil.not(-X: Type, xs: KF(), +f: Cd.Frame, +gs: KF(), e: {On(xs, Con{f, gs}) == Nil{} : KF()}) -> X:
  match xs:
    case Nil{}:
      K.ft(X, Equal.cong(KF(), Bool, z => is_nil(z), Nil{}, Con{f, gs}, Equal.sym(KF(), Con{f, gs}, Nil{}, e)))
    case Con{+x, +more}:
      K.ft(X, Equal.cong(KF(), Bool, z => is_nil(z), Nil{}, Con{x, On(more, Con{f, gs})}, Equal.sym(KF(), Con{x, On(more, Con{f, gs})}, Nil{}, e)))

def flags.len(R: Gh.G) -> {S.rln(R) == S.bln(S.dl(R)) : Nat}:
  match R:
    case Gh.G.arg{_, _, +b}:
      Equal.cong(Nat, Nat, n => 1n+n, S.rln(b), S.bln(S.dl(b)), flags.len(b))
    case Gh.G.lab{+x}:
      {==}
    case Gh.G.rfl{}:
      {==}
    case Gh.G.opq{+x}:
      {==}
    case Gh.G.tup{+x, +y, +z}:
      {==}
    case Gh.G.bad{+x}:
      {==}
    case Gh.G.ref{+x, +y}:
      {==}
    case Gh.G.fun{+x, +y}:
      {==}
    case Gh.G.par{+x, +y, +z, +u, +w}:
      {==}
    case Gh.G.thk{+x, +y}:
      {==}
    case Gh.G.nil{}:
      {==}
    case Gh.G.con{+x, +y, +z}:
      {==}

# below the frame f, which is among the frames of a call or below them; ih: the same for the frames under the call
def cut.call(+rs: List<&2, S.SI>, xs: KF(), +ds: List<&2, Bk.Def>, +f: Cd.Frame, +gs: KF(), +k: List<&2, Word(8n)>, +v: Bk.Term, +es: Gh.G, +d: Bool, +fl: List<&2, Bool>, +fs: List<&2, S.Fr>, +dk: S.DefOk(ds, k, v), +we: Gh.we(es, ds), +ok: S.FsOk(fs, ds), +few: S.CntOk(S.bln(fl), rs, v),
  e: {On(xs, Con{f, gs}) == S.spf(Nv.Sigs.of(ds), rs, es, k, Con{d, fl}, S.kfs(Nv.Sigs.of(ds), fs, Nil{})) : KF()}, ih: @+ys: KF() -> {On(ys, Con{f, gs}) == S.kfs(Nv.Sigs.of(ds), fs, Nil{}) : KF()} -> Waits<ds, Con{f, gs}>) -> Waits<ds, Con{f, gs}>:
  match rs xs:
    case +rs0 Nil{}:
      Waits.list{k, v, rs0, es, d, fl, fs, dk, we, ok, few, e}
    case Nil{} Con{+x, +more}:
      ih(more, tail.eq(x, more, f, gs, S.spf(Nv.Sigs.of(ds), Nil{}, es, k, Con{d, fl}, S.kfs(Nv.Sigs.of(ds), fs, Nil{})), e))
    case Con{S.SI{+q, +u}, +r} Con{+x, +more}:
      cut.call(r, more, ds, f, gs, k, v, es, Cd.Quan.is_dead(q), Con{d, fl}, fs, dk, we, ok, (%K.add_succ(S.bln(fl), S.sln(r)) : S.Few(_, v); few),
        tail.eq(x, more, f, gs, S.spf(Nv.Sigs.of(ds), Con{S.SI{q, u}, r}, es, k, Con{d, fl}, S.kfs(Nv.Sigs.of(ds), fs, Nil{})), e), ih)

# below the frame f, which is not the first one of the frame r with a meaning
def cut.in(r: S.Fr, +ds: List<&2, Bk.Def>, +x: Cd.Frame, +xs: KF(), +f: Cd.Frame, +gs: KF(), +fs: List<&2, S.Fr>, rk: S.FrOk(r, ds), +ok: S.FsOk(fs, ds), e: {Con{x, On(xs, Con{f, gs})} == S.kfr(Nv.Sigs.of(ds), r, S.kfs(Nv.Sigs.of(ds), fs, Nil{})) : KF()},
  ih: @+ys: KF() -> {On(ys, Con{f, gs}) == S.kfs(Nv.Sigs.of(ds), fs, Nil{}) : KF()} -> Waits<ds, Con{f, gs}>) -> Waits<ds, Con{f, gs}>:
  match r:
    case S.Fr.sl{+k, +v, +R, +q, +more, +es}:
      (_, (dk, (_, (we, few)))) = rk
      cut.call(more, xs, ds, f, gs, k, v, es, Cd.Quan.is_dead(q), S.dl(R), fs, dk, we, ok, (%flags.len(R) : S.CntOk(_, more, v); few), tail.eq(x, xs, f, gs, S.kfr(Nv.Sigs.of(ds), S.Fr.sl{k, v, R, q, more, es}, S.kfs(Nv.Sigs.of(ds), fs, Nil{})), e), ih)
    case S.Fr.arg{+a, +b, +c}:
      ih(xs, tail.eq(x, xs, f, gs, S.kfr(Nv.Sigs.of(ds), S.Fr.arg{a, b, c}, S.kfs(Nv.Sigs.of(ds), fs, Nil{})), e))
    case S.Fr.fun{+a, +b}:
      ih(xs, tail.eq(x, xs, f, gs, S.kfr(Nv.Sigs.of(ds), S.Fr.fun{a, b}, S.kfs(Nv.Sigs.of(ds), fs, Nil{})), e))
    case S.Fr.fun0{+a, +b, +c}:
      ih(xs, tail.eq(x, xs, f, gs, S.kfr(Nv.Sigs.of(ds), S.Fr.fun0{a, b, c}, S.kfs(Nv.Sigs.of(ds), fs, Nil{})), e))
    case S.Fr.app{+a, +b, +c, +d}:
      ih(xs, tail.eq(x, xs, f, gs, S.kfr(Nv.Sigs.of(ds), S.Fr.app{a, b, c, d}, S.kfs(Nv.Sigs.of(ds), fs, Nil{})), e))
    case S.Fr.let{+a, +b, +c}:
      ih(xs, tail.eq(x, xs, f, gs, S.kfr(Nv.Sigs.of(ds), S.Fr.let{a, b, c}, S.kfs(Nv.Sigs.of(ds), fs, Nil{})), e))
    case S.Fr.tupb{+a, +b, +c}:
      ih(xs, tail.eq(x, xs, f, gs, S.kfr(Nv.Sigs.of(ds), S.Fr.tupb{a, b, c}, S.kfs(Nv.Sigs.of(ds), fs, Nil{})), e))
    case S.Fr.tupa{+a, +b}:
      ih(xs, tail.eq(x, xs, f, gs, S.kfr(Nv.Sigs.of(ds), S.Fr.tupa{a, b}, S.kfs(Nv.Sigs.of(ds), fs, Nil{})), e))
    case S.Fr.rawb{+a, +b}:
      ih(xs, tail.eq(x, xs, f, gs, S.kfr(Nv.Sigs.of(ds), S.Fr.rawb{a, b}, S.kfs(Nv.Sigs.of(ds), fs, Nil{})), e))
    case S.Fr.rwt{+a, +b, +c}:
      ih(xs, tail.eq(x, xs, f, gs, S.kfr(Nv.Sigs.of(ds), S.Fr.rwt{a, b, c}, S.kfs(Nv.Sigs.of(ds), fs, Nil{})), e))
    case S.Fr.minb{+a, +b}:
      ih(xs, tail.eq(x, xs, f, gs, S.kfr(Nv.Sigs.of(ds), S.Fr.minb{a, b}, S.kfs(Nv.Sigs.of(ds), fs, Nil{})), e))
    case S.Fr.mina{+a}:
      ih(xs, tail.eq(x, xs, f, gs, S.kfr(Nv.Sigs.of(ds), S.Fr.mina{a}, S.kfs(Nv.Sigs.of(ds), fs, Nil{})), e))
    case S.Fr.start{+a}:
      ih(xs, tail.eq(x, xs, f, gs, S.kfr(Nv.Sigs.of(ds), S.Fr.start{a}, S.kfs(Nv.Sigs.of(ds), fs, Nil{})), e))

# LEMMA: any frame f of a state with a meaning waits for a value, or for a list of arguments, on frames that have a meaning
def cut(fs: List<&2, S.Fr>, xs: KF(), +ds: List<&2, Bk.Def>, +f: Cd.Frame, +gs: KF(), +ok: S.FsOk(fs, ds), +e: {On(xs, Con{f, gs}) == S.kfs(Nv.Sigs.of(ds), fs, Nil{}) : KF()}) -> Waits<ds, Con{f, gs}>:
  match fs xs:
    case Nil{} +xs0:
      nil.not(Waits<ds, Con{f, gs}>, xs0, f, gs, e)
    case Con{+r, +more} Nil{}:
      Waits.term{Con{r, more}, ok, e}
    case Con{+r, +more} Con{+x, +xs0}:
      (+rk, +ok2) = ok
      cut.in(r, ds, x, xs0, f, gs, more, rk, ok2, e, +ys => +q => cut(more, ys, ds, f, gs, ok2, q))
