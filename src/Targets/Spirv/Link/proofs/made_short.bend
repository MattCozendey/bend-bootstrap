# Compiled functions have few pieces
# ==================================
#
# The code of a function starts with a number, that is no call. So it has at most two pieces for each word.

import Base
import ../../../../Compiler/Build/impl.bend as Bd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/backend.bend as Be
import ../../../shared/proofs/turns.bend as Tu
import ../../Build/impl.bend as C
import ../../Code/impl.bend as Cd
import ../../tuning.bend as Tune
import ../edit.bend as Ed
import ../relocate.bend as Rl
import ./border.bend as Bo
import ./fit_sizes.bend as Z
import ./made_real.bend as Mr
import ./order.bend as Od
import ./pack_all.bend as Pk

def Few(+b: Cd.Body) -> Data:
  Z.Le(Rl.Body.pieces(b), Nat.double(Z.Body.len(b)))

def Short(bs: Od.Fns()) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{+b, rest}:
      K.P2(Few(b), Short(rest))

def out.few(o: Cd.Out, +f: Nt.Fn, +k: Nat) -> Few(Cd.Out.body(o, f, k)):
  match o:
    case Cd.Out{+n, +top, +xs}:
      +rest = Cd.Instrs.words(xs, U32.shln(n, 2n), Nil{})
      K.le.succ(Rl.Pieces.count(rest, 1n), 1n+Nat.double(Z.Len(rest)), Z.count.words(rest))

def funs.short(fs: List<&2, Nt.Fun>, +r: Od.Fns(), h: Short(r)) -> Short(C.Funs.bodies(fs, r)):
  match fs:
    case Nil{}:
      h
    case Con{Nt.Fun{+g, +n, +c}, +rest}:
      (out.few(Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}}), g, n), funs.short(rest, r, h))

def app.short(xs: Od.Fns(), +ys: Od.Fns(), a: Short(xs), b: Short(ys)) -> Short(Od.Cat(xs, ys)):
  match xs a:
    case Nil{} _:
      b
    case Con{+x, +rest} Tuple{e, more}:
      (e, app.short(rest, ys, more, b))

def made.short(+o: Od.Fns(), +h: Nt.Home, +u: Nat, m: Tu.Made(~Od.Fns(), ~C.Obj.of, o, h, u)) -> Short(o):
  match m:
    case Tuple{+fs, Tuple{e, _}}:
      %Equal.sym(Od.Fns(), o, C.Obj.of(fs), e) : Short(_)
      funs.short(fs, Nil{}, Unit{})

def may.short(p: Maybe<&2, Od.Fns()>, +h: Nt.Home, m: Tu.Made.if(~Od.Fns(), ~C.Obj.of, p, h)) -> Short(Pk.Of(p)):
  match p:
    case None{}:
      Unit{}
    case Some{+o}:
      made.short(o, h, 0n, m)

def may.real(p: Maybe<&2, Od.Fns()>, +h: Nt.Home, m: Tu.Made.if(~Od.Fns(), ~C.Obj.of, p, h)) -> Mr.Real(Pk.Of(p)):
  match p:
    case None{}:
      Unit{}
    case Some{+o}:
      Mr.made.real(o, h, 0n, m)

# the runtime and the start of a turn
def Owned(+r: Ed.Runtime, +o: Bd.Own) -> Data:
  Sigma<&2, &2, List<&2, Nt.Fun>, fs => {r == Ed.Runtime.with(Bo.Own(o), fs) : Ed.Runtime}>

def start.short(+o: Bd.Own, +r: Ed.Runtime, h: Owned(r, o)) -> Short(Ed.Runtime.start(r)):
  match h:
    case Tuple{+fs, e}:
      %Equal.sym(Ed.Runtime, r, Ed.Runtime.with(Bo.Own(o), fs), e) : Short(Ed.Runtime.start(_))
      funs.short(fs, Nil{}, Unit{})

def start.real(+o: Bd.Own, +r: Ed.Runtime, h: Owned(r, o)) -> Mr.Real(Ed.Runtime.start(r)):
  match h:
    case Tuple{+fs, e}:
      %Equal.sym(Ed.Runtime, r, Ed.Runtime.with(Bo.Own(o), fs), e) : Mr.Real(Ed.Runtime.start(_))
      Mr.funs.real(fs, Nil{}, Unit{})

def rt.of(+o: Bd.Own, +r: Ed.Runtime, h: Owned(r, o)) -> {Ed.Runtime.rt(r) == C.Obj.of(Bd.Own.funs(~Tune.layout(), o)) : Od.Fns()}:
  match h:
    case Tuple{+fs, e}:
      %Equal.sym(Ed.Runtime, r, Ed.Runtime.with(Bo.Own(o), fs), e) : {Ed.Runtime.rt(_) == C.Obj.of(Bd.Own.funs(~Tune.layout(), o)) : Od.Fns()}
      {==}

def rt.short(+o: Bd.Own) -> Short(C.Obj.of(Bd.Own.funs(~Tune.layout(), o))):
  funs.short(Bd.Own.funs(~Tune.layout(), o), Nil{}, Unit{})
