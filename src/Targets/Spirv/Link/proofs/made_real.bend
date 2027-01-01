# The functions that the compiler makes are real
# ==============================================
#
# Each one has the words that it says, and at least the word for its frame.

import Base
import ../../../../Compiler/Build/impl.bend as Bd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/backend.bend as Be
import ../../../shared/proofs/turns.bend as Tu
import ../../tuning.bend as Tune
import ../../Build/impl.bend as C
import ../../Code/impl.bend as Cd
import ../edit.bend as Ed
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ./border.bend as Bo
import ./first_fits.bend as Ff
import ./first_moved.bend as M
import ./fit_sizes.bend as Z
import ./order.bend as Od

def Real(bs: Od.Fns()) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{+b, rest}:
      K.P2(K.P2(M.Sized([b]), Z.Le(1n, Z.Body.len(b))), Real(rest))

def sized.cons(b: Cd.Body, +rest: Od.Fns(), h: M.Sized([b]), g: M.Sized(rest)) -> M.Sized(Con{b, rest}):
  match b h:
    case Cd.Body{_, _, _, _} Tuple{e, _}:
      (e, g)

def real.sized(bs: Od.Fns(), h: Real(bs)) -> M.Sized(bs):
  match bs h:
    case Nil{} _:
      Unit{}
    case Con{+b, +rest} Tuple{Tuple{a, _}, more}:
      sized.cons(b, rest, a, real.sized(rest, more))

def real.full(bs: Od.Fns(), h: Real(bs)) -> Z.Full(bs):
  match bs h:
    case Nil{} _:
      Unit{}
    case Con{+b, +rest} Tuple{Tuple{_, a}, more}:
      (a, real.full(rest, more))

def out.real(+o: Cd.Out, +f: Nt.Fn, +k: Nat) -> K.P2(M.Sized([Cd.Out.body(o, f, k)]), Z.Le(1n, Z.Body.len(Cd.Out.body(o, f, k)))):
  (Ff.out.sized(o, f, k), Ff.out.full(o, f, k))

def funs.real(fs: List<&2, Nt.Fun>, +r: Od.Fns(), h: Real(r)) -> Real(C.Funs.bodies(fs, r)):
  match fs:
    case Nil{}:
      h
    case Con{Nt.Fun{+g, +n, +c}, +rest}:
      (out.real(Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}}), g, n), funs.real(rest, r, h))

def app.real(xs: Od.Fns(), +ys: Od.Fns(), a: Real(xs), b: Real(ys)) -> Real(Od.Cat(xs, ys)):
  match xs a:
    case Nil{} _:
      b
    case Con{+x, +rest} Tuple{e, more}:
      (e, app.real(rest, ys, more, b))

def made.real(+o: Od.Fns(), +h: Nt.Home, +u: Nat, m: Tu.Made(~Od.Fns(), ~C.Obj.of, o, h, u)) -> Real(o):
  match m:
    case Tuple{+fs, Tuple{e, _}}:
      %Equal.sym(Od.Fns(), o, C.Obj.of(fs), e) : Real(_)
      funs.real(fs, Nil{}, Unit{})

def makes.real(es: List<&2, Be.Edit<Od.Fns()>>, +r: Od.Fns(), m: Tu.Makes(~Od.Fns(), ~C.Obj.of, es), h: Real(r)) -> Real(Rl.Objects.first(es, r)):
  match es m:
    case Nil{} _:
      h
    case Con{Be.Edit{+i, _, None{}}, +rest} Tuple{_, more}:
      makes.real(rest, r, more, h)
    case Con{Be.Edit{+i, _, Some{+o}}, +rest} Tuple{a, more}:
      makes.real(rest, Od.Cat(o, r), more, app.real(o, r, made.real(o, i, 0n, a), h))

# the functions that are there before any home
def Ground(+r: Ed.Runtime) -> Od.Fns():
  Od.Cat(Ed.Runtime.rt(r), Ed.Runtime.start(r))

def own.real(+o: Bd.Own, +r: Ed.Runtime, h: Sigma<&2, &2, List<&2, Nt.Fun>, fs => {r == Ed.Runtime.with(Bo.Own(o), fs) : Ed.Runtime}>) -> Real(Ground(r)):
  match h:
    case Tuple{+fs, e}:
      %Equal.sym(Ed.Runtime, r, Ed.Runtime.with(Bo.Own(o), fs), e) : Real(Ground(_))
      app.real(C.Obj.of(Bd.Own.funs(~Tune.layout(), o)), C.Obj.of(fs), funs.real(Bd.Own.funs(~Tune.layout(), o), Nil{}, Unit{}), funs.real(fs, Nil{}, Unit{}))
