# Naive: a state that stands for one of Eval is never wrong
# =========================================================
#
# A state Cf (state.bend) goes on to another one, is stuck, or is a value (step.bend). So the run of the code machine from it is never wrong. Here no run
# from the start of a turn is needed, and the frames can be any that are right (S.FsOk).

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./ghost.bend as Gh
import ./state.bend as S
import ./state3.bend as S3
import ./step.bend as St
import ./fwd.bend as Fw

def is_wrong(s: Cd.Step) -> Bool:
  match s:
    case Cd.Step.wrong{}:
      True{}
    case _:
      False{}

# s is the state of a Cf that is right
def Good(+ds: List<&2, Bk.Def>, -s: Cd.Step) -> Data:
  Sigma<&2, &2, S.Cf, c => K.P2(S.Ok(c, ds), {S.kst(ds, c, Nil{}) == s : Cd.Step})>

def Wrong(+ds: List<&2, Bk.Def>, +s: Cd.Step, +n: Nat) -> Data:
  {Cd.State.run(n, Nv.Book.code(ds), s) == Cd.Step.wrong{} : Cd.Step}

def next.no(-s: Cd.Step, a: {S3.nx(s) == True{} : Bool}, e: {s == Cd.Step.wrong{} : Cd.Step}) -> Empty:
  K.ff(Empty, (%e : {S3.nx(_) == True{} : Bool}; a))

def done.no(+ds: List<&2, Bk.Def>, +v: Cd.Val, +n: Nat, e: Wrong(ds, Cd.Step.done{v}, n)) -> Empty:
  K.ff(Empty, Equal.cong(Cd.Step, Bool, z => is_wrong(z), Cd.Step.done{v}, Cd.Step.wrong{}, (%K.run_done(n, Nv.Book.code(ds), v) : {_ == Cd.Step.wrong{} : Cd.Step}; e)))

def fin.no(+ds: List<&2, Bk.Def>, +c: S.Cf, +g: Gh.G, +n: Nat, e: {c == S.Cf.ret{g, Nil{}} : S.Cf}, w: Wrong(ds, S.kst(ds, c, Nil{}), n)) -> Empty:
  done.no(ds, Gh.val(Nv.Sigs.of(ds), g), n, (%e : Wrong(ds, S.kst(ds, _, Nil{}), n); w))

def res.zero(+ds: List<&2, Bk.Def>, +c: S.Cf, ok: S.Ok(c, ds), r: S.Res<ds, Nil{}, c>, +w: Wrong(ds, S.kst(ds, c, Nil{}), 0n)) -> Empty:
  match r:
    case S.Res.go{_, nf, _, _, _, _, _, _, _}:
      next.no(S.kst(ds, c, Nil{}), S3.kst.nx(c, ds, Nil{}, ok, nf), w)
    case S.Res.stuck{v, k, _, _, _}:
      Fw.end.stk(Empty, Nv.Book.code(ds), S.kst(ds, c, Nil{}), Cd.Step.wrong{}, 0n, {==}, v, k, w)
    case S.Res.fin{+g, _, _, e}:
      fin.no(ds, c, g, 0n, e, w)

def res.more(+m: Nat, +ds: List<&2, Bk.Def>, +c: S.Cf, r: S.Res<ds, Nil{}, c>, +w: Wrong(ds, S.kst(ds, c, Nil{}), 1n+m),
  ih: @+d: S.Cf -> @ok: S.Ok(d, ds) -> Wrong(ds, S.kst(ds, d, Nil{}), m) -> Empty) -> Empty:
  match r:
    case S.Res.go{+d, _, ok, v, _, k, _, _, _}:
      ih(d, ok, Fw.run.past(Nv.Book.code(ds), S.kst(ds, c, Nil{}), S.kst(ds, d, Nil{}), Cd.Step.wrong{}, m, {==}, v, k, w))
    case S.Res.stuck{v, k, _, _, _}:
      Fw.end.stk(Empty, Nv.Book.code(ds), S.kst(ds, c, Nil{}), Cd.Step.wrong{}, 1n+m, {==}, v, k, w)
    case S.Res.fin{+g, _, _, e}:
      fin.no(ds, c, g, 1n+m, e, w)

# LEMMA
def cf.never(n: Nat, +ds: List<&2, Bk.Def>, +c: S.Cf, +ok: S.Ok(c, ds), +w: Wrong(ds, S.kst(ds, c, Nil{}), n)) -> Empty:
  match n:
    case 0n:
      res.zero(ds, c, ok, St.step(c, ds, Nil{}, ok), w)
    case 1n+(+m):
      res.more(m, ds, c, St.step(c, ds, Nil{}, ok), w, d => o => h => cf.never(m, ds, d, o, h))

# FACT
def good.never(+ds: List<&2, Bk.Def>, +s: Cd.Step, g: Good(ds, s), +n: Nat, w: Wrong(ds, s, n)) -> Empty:
  (+c, (ok, e)) = g
  cf.never(n, ds, c, ok, (%Equal.sym(Cd.Step, S.kst(ds, c, Nil{}), s, e) : Wrong(ds, _, n); w))

# A frame and a type
# ------------------

# FACT: the frames that are right take each full value
def ret.good(+ds: List<&2, Bk.Def>, +g: Gh.G, +fs: List<&2, S.Fr>, a: {Gh.full(g) == True{} : Bool}, b: Gh.wf(g, ds), h: S.FsOk(fs, ds)) -> Good(ds, Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, Nil{}))):
  (S.Cf.ret{g, fs}, ((a, (b, h)), {==}))

# the type of a type
def Type.g() -> Gh.G:
  Gh.G.opq{Bk.Term.Typ{Bk.Term.Lab{Nil{}}}}

# FACT: so they take opq
def opq.good(+ds: List<&2, Bk.Def>, +fs: List<&2, S.Fr>, h: S.FsOk(fs, ds)) -> Good(ds, Cd.Step.ret(Cd.Val.opq{}, S.kfs(Nv.Sigs.of(ds), fs, Nil{}))):
  ret.good(ds, Type.g(), fs, {==}, {==}, h)
