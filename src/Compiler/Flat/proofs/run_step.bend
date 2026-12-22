# flat: the plain code does what K does
# =====================================
#
# LAW code.right (run_code.bend), by induction on the code of K: one lemma for each
# instruction (run_step_*.bend) gets the run of the code after it.

import Base
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Face/impl.bend as Fc
import ../../Drive/proofs/den.bend as D
import ../../Drive/proofs/rel.bend as R
import ../../Drive/proofs/run.bend as N
import ../../Drive/proofs/run_spec.bend as S
import ../../Drive/proofs/prog_homes.bend as H
import ../../Drive/proofs/tab_kit.bend as Tk
import ../../Drive/proofs/val_spec.bend as V
import ../impl.bend as Fa
import ./specs.bend as Ps
import ./run_kind.bend as K
import ./run_env.bend as Re
import ./run_code.bend as C
import ./run_spec.bend as Pr
import ./run_shapes.bend as F
import ./run_flat.bend as Ff
import ./special_pap.bend as Pa
import ./run_step_env.bend as Se
import ./run_step_ends.bend as En
import ./run_step_call.bend as Ca
import ./run_step_bind.bend as Bi
import ./run_step_apart.bend as Ap
import ./run_step_tests.bend as Te
import ./run_step_ways.bend as Wy
import ./run_step_lists.bend as Ls
import ./run_step_lit.bend as Lt
import ./run_step_sites.bend as Si
import ./run_step_parts.bend as Sp

# The levels
# ----------

# what the levels say of their values, as run_shapes.bend wants it
def nil.size(n: Nat, h: R.True(D.Val.is_long(n, Cd.Val.nil{}))) -> {n == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+m):
      Tk.ff({1n+m == 0n : Nat}, h)

def list.good(+v: Fl.Val, +n: Nat, +y: Cd.Val, -E: D.Env, h: R.True(Re.Imm.is_plain(v)), lg: R.True(D.Val.is_long(n, y)), c: Ls.Lst(v, E, y)) -> F.Good(Ps.Lv.list{Fl.Atom.imm{v}, n}):
  match c:
    case Tuple{False{}, Tuple{ev, ey}}:
      (ev, nil.size(n, (%ey : R.True(D.Val.is_long(n, _)); lg)))
    case Tuple{True{}, Tuple{+a1, Tuple{+b1, Tuple{_, Tuple{_, Tuple{+eu, _}}}}}}:
      Tk.ff(F.Good(Ps.Lv.list{Fl.Atom.imm{v}, n}), (%eu : R.True(Re.Imm.is_plain(_)); h))

def list.pick(+v: Fl.Val, +n: Nat, +y: Cd.Val, +E: D.Env, d: R.Is(D.Imm.den(D.Env.defs(E), v), y), h: R.True(Re.Imm.is_plain(v)), +lg: R.True(D.Val.is_long(n, y))) -> F.Good(Ps.Lv.list{Fl.Atom.imm{v}, n}):
  list.good(v, n, y, E, h, lg, Ls.lists(v, E, y, V.val.imm(E, v, y, d), Se.long.terms(n, y, lg)))

def lv.good(l: Ps.Lv, +E: D.Env, +env: Fl.Val, +y: Cd.Val, i: Re.Lv.is(l, E, env, y)) -> F.Good(l):
  match l i:
    case Ps.Lv.term{Fl.Atom.loc{_}} _:
      Unit{}
    case Ps.Lv.term{Fl.Atom.imm{+v}} Tuple{Tuple{d, pv}, t}:
      (pv, Bi.fine.val(E, v, y, V.val.imm(E, v, y, d), t))
    case Ps.Lv.list{Fl.Atom.loc{_}, _} _:
      Unit{}
    case Ps.Lv.list{Fl.Atom.imm{+v}, +n} Tuple{Tuple{d, pv}, lg}:
      list.pick(v, n, y, E, d, pv, lg)
    case Ps.Lv.con{_, +a, +b} Tuple{_, Tuple{_, Tuple{+z, Tuple{+zs, Tuple{_, Tuple{ia, ib}}}}}}:
      (lv.good(a, E, env, z, ia), lv.good(b, E, env, zs, ib))

def lvs.sized(ls: List<&2, Ps.Lv>, +xs: Cd.Val, +E: D.Env, +env: Fl.Val, i: Re.Lvs.are(ls, E, env, xs)) -> F.Sized(ls):
  match ls:
    case Nil{}:
      Unit{}
    case Con{+l, +rest}:
      Se.con.use(xs, l, rest, E, env, z => F.Sized(Con{l, rest}), i, y => ys => a => r => (lv.good(l, E, env, y, a), lvs.sized(rest, ys, E, env, r)))

def here.sized(-c: Cd.Code, +ls: List<&2, Ps.Lv>, -n: Nat, -g: Bool, +x: R.Cx, -n0: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, h: C.Here(c, ls, n, g, x, n0, env, fs)) -> F.Sized(ls):
  En.here.use(c, ls, n, g, x, n0, env, fs, F.Sized(ls), h, m => xs => kf => l => e => i => s => b => lvs.sized(ls, xs, R.Cx.env(x), env, i))

# The shapes of the atoms
# -----------------------

def apart.term(m: Maybe<&2, K.Sh>, -A: Data, h: K.Apart(m, A)) -> R.True(K.Sh.is_term(m)):
  match m:
    case None{}:
      Empty.absurd(R.True(K.Sh.is_term(None{})), h)
    case Some{value}:
      match value:
        case K.Sh.term{}:
          {==}
        case K.Sh.lab{k}:
          {==}
        case K.Sh.bad{}:
          {==}
        case K.Sh.nil{}:
          Empty.absurd(R.True(K.Sh.is_term(Some{K.Sh.nil{}})), h)
        case K.Sh.list{n}:
          Empty.absurd(R.True(K.Sh.is_term(Some{K.Sh.list{n}})), h)
        case K.Sh.con{a, b}:
          Empty.absurd(R.True(K.Sh.is_term(Some{K.Sh.con{a, b}})), h)

def mat.term(m: Maybe<&2, K.Sh>, -k: List<&2, Word(8n)>, -A: Data, -B: Data, h: K.Mat(m, k, A, B)) -> R.True(K.Sh.is_term(m)):
  match m:
    case None{}:
      Empty.absurd(R.True(K.Sh.is_term(None{})), h)
    case Some{value}:
      match value:
        case K.Sh.term{}:
          {==}
        case K.Sh.lab{k1}:
          {==}
        case K.Sh.bad{}:
          {==}
        case K.Sh.nil{}:
          Empty.absurd(R.True(K.Sh.is_term(Some{K.Sh.nil{}})), h)
        case K.Sh.list{n}:
          Empty.absurd(R.True(K.Sh.is_term(Some{K.Sh.list{n}})), h)
        case K.Sh.con{a, b}:
          Empty.absurd(R.True(K.Sh.is_term(Some{K.Sh.con{a, b}})), h)

# a list that is known
def Known(-m: Maybe<&2, K.Sh>) -> Data:
  Sigma<&2, &2, K.Sh, s => R.P2({m == Some{s} : Maybe<&2, K.Sh>}, R.True(K.Sh.is_list(Some{s})))>

def open.known(m: Maybe<&2, K.Sh>, -F: List<&2, K.Sh> -> Data, h: K.Open(m, F)) -> Known(m):
  ?TODO

def more.known(m: Maybe<&2, K.Sh>, -A: Data, -B: Data, h: K.More(m, A, B)) -> Known(m):
  ?TODO

def Parts(-m: Maybe<&2, K.Sh>, -n: Maybe<&2, K.Sh>) -> Data:
  Sigma<&2, &2, K.Sh, s => Sigma<&2, &2, K.Sh, t => R.P4({m == Some{s} : Maybe<&2, K.Sh>}, {n == Some{t} : Maybe<&2, K.Sh>}, R.True(K.Sh.is_term(Some{s})), R.True(K.Sh.is_list(Some{t})))>>

def made.known(m: Maybe<&2, K.Sh>, n: Maybe<&2, K.Sh>, -F: K.Sh -> Data, h: K.Made(m, n, F)) -> Parts(m, n):
  ?TODO

# a def that K calls with some arguments
def Found(-m: Maybe<&2, Cd.Def>) -> Data:
  Sigma<&2, &2, List<&2, Word(8n)>, j => Sigma<&2, &2, Bool, dead => Sigma<&2, &2, Cd.Code, c => {m == Some{Cd.Def.fun{j, dead, c}} : Maybe<&2, Cd.Def>}>>>

def fun.found(m: Maybe<&2, Cd.Def>, h: R.True(K.Def.is_fun(m))) -> Found(m):
  ?TODO
