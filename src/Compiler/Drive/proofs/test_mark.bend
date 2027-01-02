# Drive, tests: a test, and the marks of the frames
# =================================================
#
# Two paths come to a frame after a test. Its mark says so, and nothing else.

import Base
import ../../Code/impl.bend as Cd
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R

def Below(-fs: List<&2, Dr.Fr>, -x: R.Cx, -r: D.Rho(), -gs: List<&2, Cd.Frame>) -> Data:
  {R.den.frames(x, r, fs) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>}

def frs.mark(fs: List<&2, Dr.Fr>, +kd: List<&2, Cd.Def>, +r: D.Rho(), +kf: List<&2, Cd.Frame>) -> {D.Frs.den(kd, r, Dr.Frs.mark(fs), kf) == D.Frs.den(kd, r, fs, kf) : Maybe<&2, List<&2, Cd.Frame>>}:
  match fs:
    case Nil{}:
      {==}
    case Con{Dr.Fr{+f, +vs, _}, +rest}:
      %frs.mark(rest, kd, r, kf) : {D.Frame.cons(f, D.Syms.den(kd, r, vs), D.Frs.den(kd, r, Dr.Frs.mark(rest), kf)) == D.Frame.cons(f, D.Syms.den(kd, r, vs), _) : Maybe<&2, List<&2, Cd.Frame>>}
      {==}

def below.mark(+fs: List<&2, Dr.Fr>, +x: R.Cx, +r: D.Rho(), -gs: List<&2, Cd.Frame>, h: Below(fs, x, r, gs)) -> Below(Dr.Frs.mark(fs), x, r, gs):
  %h : {D.Frs.den(R.Cx.defs(x), r, Dr.Frs.mark(fs), R.Cx.frames(x)) == _ : Maybe<&2, List<&2, Cd.Frame>>}
  frs.mark(fs, R.Cx.defs(x), r, R.Cx.frames(x))

def room.mark(u: Dr.Run, +fs: List<&2, Dr.Fr>, ev: Maybe<&2, List<&2, Dr.Sym>>, +x: R.Cx, +r: D.Rho(), -n: Nat, h: R.Room(u, fs, ev, x, r, n)) -> R.Room(u, Dr.Frs.mark(fs), ev, x, r, n):
  match u ev:
    case Dr.Run.code{_, _} Some{_}:
      (xs, (+gs, (a, (b, c)))) = h
      (xs, (gs, (a, (below.mark(fs, x, r, gs, b), c))))
    case Dr.Run.code{_, _} None{}:
      h
    case Dr.Run.val{_} _:
      (+gs, (b, c)) = h
      (gs, (below.mark(fs, x, r, gs, b), c))
    case Dr.Run.app{_, _, _} _:
      (+gs, (b, c)) = h
      (gs, (below.mark(fs, x, r, gs, b), c))
    case Dr.Run.args{_, _} _:
      (+gs, (b, c)) = h
      (gs, (below.mark(fs, x, r, gs, b), c))

def st.mark(s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, h: R.StOk(s, x, env, r, n)) -> R.StOk(Dr.St.mark.if(False{}, s), x, env, r, n):
  match s:
    case Dr.St{+u, +fs, _, Dr.Mode{_, _, _, _, _, _, +ev}}:
      (a, (b, (c, (d, e)))) = h
      (a, ((%Equal.sym(Maybe<&2, List<&2, Cd.Frame>>, D.Frs.den(R.Cx.defs(x), r, Dr.Frs.mark(fs), R.Cx.frames(x)), R.den.frames(x, r, fs), frs.mark(fs, R.Cx.defs(x), r, R.Cx.frames(x))) :
          {D.Frames.then(_, gs => D.Run.pos(u, R.Cx.defs(x), r, gs)) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>}; b), (c, (room.mark(u, fs, ev, x, r, n, d), e))))

# the state after a test, with its marks
def mark.ok(one: Bool, +s: Dr.St, +x: R.Cx, +env: Fl.Val, h: R.Right(s, x, env)) -> R.Right(Dr.St.mark.if(one, s), x, env):
  match one:
    case True{}:
      h
    case False{}:
      (+r, (+n, k)) = h
      (r, (n, st.mark(s, x, env, r, n, k)))

def mark.at(one: Bool, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, h: R.StOk(s, x, env, r, n)) -> R.StOk(Dr.St.mark.if(one, s), x, env, r, n):
  match one:
    case True{}:
      h
    case False{}:
      st.mark(s, x, env, r, n, h)
