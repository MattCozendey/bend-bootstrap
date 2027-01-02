import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Shared/proofs/kit.bend as K
import ../impl.bend as Th
import ../live.bend as Lv
import ./meta_subst.bend as MS
import ./act.bend as At
import ./run_live_alive.bend as A
import ../../Shared/proofs/split.bend as By
import ../../Shared/proofs/arith.bend as A1
import ./terms.bend as Te

# Closed terms put into a term
# ============================
#
# With closed terms put in, a term stays closed, uses its bound variables as often as before,
# and stays alive (src/Theory/proofs/run_live_alive.bend), when each live variable gets an alive
# term.

# Environments
# ------------

def Env.closed(e: List<&2, Bk.Term>) -> Bool:
  match e:
    case Nil{}:
      True{}
    case Con{x, rest}:
      Bool.and(Th.Term.is_closed(x, 0n), Env.closed(rest))

def Flag.when(b: Bool, c: Bool) -> Bool:
  match b:
    case True{}:
      c
    case False{}:
      True{}

# each term of e whose flag is on is alive
def Env.alive(e: List<&2, Bk.Term>, +ds: List<&2, Bk.Def>, G: List<&2, Bool>) -> Bool:
  match e G:
    case Nil{} _:
      True{}
    case Con{x, rest} Nil{}:
      Bool.and(A.Term.alive(x, ds, G), Env.alive(rest, ds, G))
    case Con{x, rest} Con{b, more}:
      Bool.and(Flag.when(b, A.Term.alive(x, ds, Nil{})), Env.alive(rest, ds, more))

# G under d binders
def Flags.under(d: Nat, G: List<&2, Bool>) -> List<&2, Bool>:
  match d:
    case 0n:
      G
    case 1n+p:
      Con{True{}, Flags.under(p, G)}

def alive.subst(t: Bk.Term, e: List<&2, Bk.Term>, +d: Nat, ds: List<&2, Bk.Def>) -> Bool:
  A.Term.alive(Ev.Term.subst(t, e, d), ds, Flags.under(d, Nil{}))


def under.all(d: Nat) -> K.Yes(A.Flags.all(Flags.under(d, Nil{}))):
  match d:
    case 0n:
      {==}
    case 1n+p:
      under.all(p)

# an entry of the environment is closed when it is in range, and alive when its flag is on
def closed.at(e: List<&2, Bk.Term>, i: Nat, h: K.Yes(Env.closed(e)), r: K.Yes(Nat.is_lt(i, List.length(&2, Bk.Term, e)))) -> K.Yes(Th.Term.is_closed(Ev.Env.sub(e, i), 0n)):
  match e i:
    case Nil{} +j:
      K.lt.zero(K.Yes(Th.Term.is_closed(Bk.Term.Var{j}, 0n)), j, r)
    case Con{+x, +rest} 0n:
      K.and.l(Th.Term.is_closed(x, 0n), Env.closed(rest), h)
    case Con{+x, +rest} 1n+j:
      closed.at(rest, j, K.and.r(Th.Term.is_closed(x, 0n), Env.closed(rest), h), r)

# the entry, moved up by d, under k binders
def shift.alive(e: List<&2, Bk.Term>, +ds: List<&2, Bk.Def>, G: List<&2, Bool>, i: Nat, +d: Nat, +k: Nat, c: K.Yes(Env.closed(e)), a: K.Yes(Env.alive(e, ds, G)), h: K.Yes(A.Flags.at(G, i))) -> K.Yes(A.Term.alive(Ev.Term.shift(Ev.Env.sub(e, i), d, 0n), ds, Flags.under(k, Nil{}))):
  match e G i:
    case Nil{} _ +j:
      A.all.at(Flags.under(k, e), Ev.Term.shift.at(Nat.is_lt(j, 0n), j, d), under.all(k))
    case Con{+x, +rest} Nil{} 0n:
      %MS.closed_shift(x, 0n, d, 0n, K.and.l(Th.Term.is_closed(x, 0n), Env.closed(rest), c)) : K.Yes(A.Term.alive(_, ds, Flags.under(k, G)))
      A.alive_all(x, ds, G, Flags.under(k, G), under.all(k), K.and.l(A.Term.alive(x, ds, G), Env.alive(rest, ds, G), a))
    case Con{+x, +rest} Nil{} 1n+j:
      shift.alive(rest, ds, G, j, d, k, K.and.r(Th.Term.is_closed(x, 0n), Env.closed(rest), c), K.and.r(A.Term.alive(x, ds, G), Env.alive(rest, ds, G), a), {==})
    case Con{+x, _} Con{False{}, _} 0n:
      K.ff(K.Yes(A.Term.alive(Ev.Term.shift(x, d, 0n), ds, Flags.under(k, Nil{}))), h)
    case Con{+x, +rest} Con{True{}, +more} 0n:
      %MS.closed_shift(x, 0n, d, 0n, K.and.l(Th.Term.is_closed(x, 0n), Env.closed(rest), c)) : K.Yes(A.Term.alive(_, ds, Flags.under(k, Nil{})))
      A.alive_all(x, ds, Nil{}, Flags.under(k, Nil{}), under.all(k), K.and.l(A.Term.alive(x, ds, Nil{}), Env.alive(rest, ds, more), a))
    case Con{+x, +rest} Con{+b, +more} 1n+j:
      shift.alive(rest, ds, more, j, d, k, K.and.r(Th.Term.is_closed(x, 0n), Env.closed(rest), c), K.and.r(Flag.when(b, A.Term.alive(x, ds, Nil{})), Env.alive(rest, ds, more), a), h)

# Numbers
# -------

# i is below d, or i is d and a number more
def under.at(d: Nat, i: Nat, -G: List<&2, Bool>, r: K.No(Nat.is_lt(i, d)), h: K.Yes(A.Flags.at(Flags.under(d, G), i))) -> K.Yes(A.Flags.at(G, Nat.sub(i, d))):
  match d i:
    case 0n +j:
      %Equal.sym(Nat, Nat.sub(j, 0n), j, K.sub.zero(j)) : K.Yes(A.Flags.at(G, _))
      h
    case 1n+p 0n:
      K.ft(K.Yes(A.Flags.at(G, Nat.sub(0n, 1n+p))), r)
    case 1n+p 1n+j:
      under.at(p, j, G, r, h)

def lt.less(d: Nat, i: Nat, -n: Nat, r: K.No(Nat.is_lt(i, d)), h: K.Yes(Nat.is_lt(i, Nat.add(d, n)))) -> K.Yes(Nat.is_lt(Nat.sub(i, d), n)):
  match d i:
    case 0n +j:
      %Equal.sym(Nat, Nat.sub(j, 0n), j, K.sub.zero(j)) : K.Yes(Nat.is_lt(_, n))
      h
    case 1n+p 0n:
      K.ft(K.Yes(Nat.is_lt(Nat.sub(0n, 1n+p), n)), r)
    case 1n+p 1n+j:
      lt.less(p, j, n, r, h)

# k is no number that is at least d, when k is below d
def ne.far(k: Nat, +j: Nat, +d: Nat, h: K.Yes(Nat.is_lt(k, d))) -> K.No(Nat.is_eq(k, Nat.add(j, d))):
  match k d:
    case +a 0n:
      K.lt.zero(K.No(Nat.is_eq(a, Nat.add(j, 0n))), a, h)
    case 0n 1n+p:
      %Equal.sym(Nat, Nat.add(j, 1n+p), 1n+Nat.add(j, p), K.add.succ(j, p)) : K.No(Nat.is_eq(0n, _))
      {==}
    case 1n+a 1n+p:
      %Equal.sym(Nat, Nat.add(j, 1n+p), 1n+Nat.add(j, p), K.add.succ(j, p)) : K.No(Nat.is_eq(1n+a, _))
      ne.far(a, j, p, h)

def ne.ge(k: Nat, i: Nat, d: Nat, r: K.No(Nat.is_lt(i, d)), h: K.Yes(Nat.is_lt(k, d))) -> K.No(Nat.is_eq(k, i)):
  match k i d:
    case +a +b 0n:
      K.lt.zero(K.No(Nat.is_eq(a, b)), a, h)
    case 0n 0n 1n+p:
      Equal.sym(Bool, False{}, True{}, Equal.sym(Bool, True{}, False{}, r))
    case 0n 1n+b 1n+p:
      {==}
    case 1n+a 0n 1n+p:
      {==}
    case 1n+a 1n+b 1n+p:
      ne.ge(a, b, p, r, h)

# a number past a bound is no number below it
def ne.past(j: Nat, n: Nat, +k: Nat, h: K.Yes(Nat.is_lt(j, n))) -> K.No(Nat.is_eq(Nat.add(n, k), j)):
  match j n:
    case +a 0n:
      K.lt.zero(K.No(Nat.is_eq(Nat.add(0n, k), a)), a, h)
    case 0n 1n+m:
      {==}
    case 1n+a 1n+m:
      ne.past(a, m, k, h)

# Uses
# ----

def Cg.when(-b: Bool, -a: Nat, -c: Nat, e: {a == c : Nat}) -> {Lv.Nat.when(b, u => a) == Lv.Nat.when(b, u => c) : Nat}:
  %e : {Lv.Nat.when(b, u => a) == Lv.Nat.when(b, u => _) : Nat}
  {==}

def Cg.none(b: Bool) -> {Lv.Nat.when(b, u => 0n) == 0n : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# a closed term has no use of a free variable
def uses_closed(+t: Bk.Term, +n: Nat, +k: Nat, +h: K.Yes(Th.Term.is_closed(t, n))) -> {Lv.Term.uses(t, Nat.add(n, k)) == 0n : Nat}:
  match t:
    case Bk.Term.Var{+z0}:
      %Equal.sym(Bool, Nat.is_eq(Nat.add(n, k), z0), False{}, ne.past(z0, n, k, h)) : {Lv.Term.uses.var(_) == 0n : Nat}
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{+z0, +z1}:
      uses_closed(z0, n, k, K.and.l(Th.Term.is_closed(z0, n), Th.Term.is_closed(z1, n), h))
    case Bk.Term.Let{+z0, +z1, +z2}:
      +t1 = Ev.Quan.live(z0)
      A1.add.both(Lv.Nat.when(t1, u => Lv.Term.uses(z1, Nat.add(n, k))), Lv.Term.uses(z2, 1n+Nat.add(n, k)), 0n, 0n, (%Cg.none(t1) : {Lv.Nat.when(t1, u => Lv.Term.uses(z1, Nat.add(n, k))) == _ : Nat}; Cg.when(t1, Lv.Term.uses(z1, Nat.add(n, k)), 0n, uses_closed(z1, n, k, K.and.l(Th.Term.is_closed(z1, n), Th.Term.is_closed(z2, 1n+n), h)))), uses_closed(z2, 1n+n, k, K.and.r(Th.Term.is_closed(z1, n), Th.Term.is_closed(z2, 1n+n), h)))
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{+z0, +z1}:
      A1.add.both(Lv.Term.uses(z0, Nat.add(n, k)), Lv.Term.uses(z1, Nat.add(n, k)), 0n, 0n, uses_closed(z0, n, k, K.and.l(Th.Term.is_closed(z0, n), Th.Term.is_closed(z1, n), h)), uses_closed(z1, n, k, K.and.r(Th.Term.is_closed(z0, n), Th.Term.is_closed(z1, n), h)))
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, +z1}:
      uses_closed(z1, 1n+n, k, h)
    case Bk.Term.App{+z0, +z1, +z2}:
      +t2 = Ev.Quan.live(z0)
      A1.add.both(Lv.Term.uses(z1, Nat.add(n, k)), Lv.Nat.when(t2, u => Lv.Term.uses(z2, Nat.add(n, k))), 0n, 0n, uses_closed(z1, n, k, K.and.l(Th.Term.is_closed(z1, n), Th.Term.is_closed(z2, n), h)), (%Cg.none(t2) : {Lv.Nat.when(t2, u => Lv.Term.uses(z2, Nat.add(n, k))) == _ : Nat}; Cg.when(t2, Lv.Term.uses(z2, Nat.add(n, k)), 0n, uses_closed(z2, n, k, K.and.r(Th.Term.is_closed(z1, n), Th.Term.is_closed(z2, n), h)))))
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      +t3 = Ev.Quan.live(z0)
      A1.add.both(Lv.Nat.when(t3, u => Lv.Term.uses(z1, Nat.add(n, k))), Lv.Term.uses(z2, Nat.add(n, k)), 0n, 0n, (%Cg.none(t3) : {Lv.Nat.when(t3, u => Lv.Term.uses(z1, Nat.add(n, k))) == _ : Nat}; Cg.when(t3, Lv.Term.uses(z1, Nat.add(n, k)), 0n, uses_closed(z1, n, k, K.and.l(Th.Term.is_closed(z1, n), Th.Term.is_closed(z2, n), h)))), uses_closed(z2, n, k, K.and.r(Th.Term.is_closed(z1, n), Th.Term.is_closed(z2, n), h)))
    case Bk.Term.Prj{+z0}:
      uses_closed(z0, n, k, h)
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, +z1, +z2}:
      A1.add.both(Lv.Term.uses(z1, Nat.add(n, k)), Lv.Term.uses(z2, Nat.add(n, k)), 0n, 0n, uses_closed(z1, n, k, K.and.l(Th.Term.is_closed(z1, n), Th.Term.is_closed(z2, n), h)), uses_closed(z2, n, k, K.and.r(Th.Term.is_closed(z1, n), Th.Term.is_closed(z2, n), h)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      +t5 = Th.Term.is_closed(z0, n)
      +t4 = Th.Term.is_closed(z1, 2n+n)
      A1.add.both(Lv.Term.uses(z0, Nat.add(n, k)), Lv.Term.uses(z2, Nat.add(n, k)), 0n, 0n, uses_closed(z0, n, k, K.and.l(t5, t4, K.and.l(Bool.and(t5, t4), Th.Term.is_closed(z2, n), h))), uses_closed(z2, n, k, K.and.r(Bool.and(t5, t4), Th.Term.is_closed(z2, n), h)))

# a term of the environment, moved up by d, has no use of a variable below d
def shift.uses(e: List<&2, Bk.Term>, i: Nat, +d: Nat, +k: Nat, c: K.Yes(Env.closed(e)), h: K.Yes(Nat.is_lt(k, d))) -> {Lv.Term.uses(Ev.Term.shift(Ev.Env.sub(e, i), d, 0n), k) == 0n : Nat}:
  match e i:
    case Nil{} +j:
      %Equal.sym(Bool, Cmp.is_lt(Nat.cmp(j, 0n)), False{}, A1.lt.none(j)) : {Lv.Term.uses.var(Nat.is_eq(k, Ev.Term.shift.at(_, j, d))) == 0n : Nat}
      %Equal.sym(Bool, Nat.is_eq(k, Nat.add(j, d)), False{}, ne.far(k, j, d, h)) : {Lv.Term.uses.var(_) == 0n : Nat}
      {==}
    case Con{+x, +rest} 0n:
      +cx = {K.and.l(Th.Term.is_closed(x, 0n), Env.closed(rest), c) : K.Yes(Th.Term.is_closed(x, 0n))}
      %MS.closed_shift(x, 0n, d, 0n, cx) : {Lv.Term.uses(_, k) == 0n : Nat}
      uses_closed(x, 0n, k, cx)
    case Con{+x, +rest} 1n+j:
      shift.uses(rest, j, d, k, K.and.r(Th.Term.is_closed(x, 0n), Env.closed(rest), c), h)

# a bound variable has as many uses as before
def uses_subst(+t: Bk.Term, +e: List<&2, Bk.Term>, +d: Nat, +k: Nat, +c: K.Yes(Env.closed(e)), +h: K.Yes(Nat.is_lt(k, d))) -> {Lv.Term.uses(Ev.Term.subst(t, e, d), k) == Lv.Term.uses(t, k) : Nat}:
  match t:
    case Bk.Term.Var{+z0}:
      -t2 = Nat.is_eq(k, z0)
      -t1 = Ev.Term.shift(Ev.Env.sub(e, Nat.sub(z0, d)), d, 0n)
      %MS.lift_eq(e, d, z0) : {Lv.Term.uses(_, k) == Lv.Term.uses.var(t2) : Nat}
      By.bool.of(Nat.is_lt(z0, d), b => {Lv.Term.uses(Ev.Term.lift.at(b, z0, t1), k) == Lv.Term.uses.var(t2) : Nat}, eb => {==}, eb => (%Equal.sym(Nat, Lv.Term.uses(t1, k), 0n, shift.uses(e, Nat.sub(z0, d), d, k, c, h)) : {_ == Lv.Term.uses.var(t2) : Nat}; %Equal.sym(Bool, t2, False{}, ne.ge(k, z0, d, eb, h)) : {0n == Lv.Term.uses.var(_) : Nat}; {==}))
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{+z0, _}:
      uses_subst(z0, e, d, k, c, h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      A1.add.both(Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(Ev.Term.subst(z1, e, d), k)), Lv.Term.uses(Ev.Term.subst(z2, e, 1n+d), 1n+k), Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(z1, k)), Lv.Term.uses(z2, 1n+k), Cg.when(Ev.Quan.live(z0), Lv.Term.uses(Ev.Term.subst(z1, e, d), k), Lv.Term.uses(z1, k), uses_subst(z1, e, d, k, c, h)), uses_subst(z2, e, 1n+d, 1n+k, c, h))
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{+z0, +z1}:
      A1.add.both(Lv.Term.uses(Ev.Term.subst(z0, e, d), k), Lv.Term.uses(Ev.Term.subst(z1, e, d), k), Lv.Term.uses(z0, k), Lv.Term.uses(z1, k), uses_subst(z0, e, d, k, c, h), uses_subst(z1, e, d, k, c, h))
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, +z1}:
      uses_subst(z1, e, 1n+d, 1n+k, c, h)
    case Bk.Term.App{+z0, +z1, +z2}:
      A1.add.both(Lv.Term.uses(Ev.Term.subst(z1, e, d), k), Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(Ev.Term.subst(z2, e, d), k)), Lv.Term.uses(z1, k), Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(z2, k)), uses_subst(z1, e, d, k, c, h), Cg.when(Ev.Quan.live(z0), Lv.Term.uses(Ev.Term.subst(z2, e, d), k), Lv.Term.uses(z2, k), uses_subst(z2, e, d, k, c, h)))
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      A1.add.both(Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(Ev.Term.subst(z1, e, d), k)), Lv.Term.uses(Ev.Term.subst(z2, e, d), k), Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(z1, k)), Lv.Term.uses(z2, k), Cg.when(Ev.Quan.live(z0), Lv.Term.uses(Ev.Term.subst(z1, e, d), k), Lv.Term.uses(z1, k), uses_subst(z1, e, d, k, c, h)), uses_subst(z2, e, d, k, c, h))
    case Bk.Term.Prj{+z0}:
      uses_subst(z0, e, d, k, c, h)
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, +z1, +z2}:
      A1.add.both(Lv.Term.uses(Ev.Term.subst(z1, e, d), k), Lv.Term.uses(Ev.Term.subst(z2, e, d), k), Lv.Term.uses(z1, k), Lv.Term.uses(z2, k), uses_subst(z1, e, d, k, c, h), uses_subst(z2, e, d, k, c, h))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, _, +z2}:
      A1.add.both(Lv.Term.uses(Ev.Term.subst(z0, e, d), k), Lv.Term.uses(Ev.Term.subst(z2, e, d), k), Lv.Term.uses(z0, k), Lv.Term.uses(z2, k), uses_subst(z0, e, d, k, c, h), uses_subst(z2, e, d, k, c, h))

# closed terms
type Shut is Data:
  Shut{e: List<&2, Bk.Term>, c: K.Yes(Env.closed(e))}

def Shuts() -> Data:
  Shut

def closed_subst.law(g: Shuts()) -> At.Imp:
  match g:
    case Shut{+e, _}:
      At.Imp{Con{At.Act.subst{e, Nil{}}, Nil{}}, Con{At.Cond.closed{Con{At.Off.add{List.length(&2, Bk.Term, e)}, Nil{}}}, Nil{}}, At.Cond.closed{Nil{}}}

def closed_subst.leaf(+g: Shuts(), +d: Nat, +l: At.Leaf, +h: At.Given(closed_subst.law(g), d, At.Leaf.tm(l))) -> At.Has(closed_subst.law(g), d, At.Leaf.tm(l)):
  match g l:
    case Shut{+e, +c} At.Leaf.var{+i}:
      +t1 = Ev.Env.sub(e, Nat.sub(i, d))
      %MS.lift_eq(e, d, i) : K.Yes(Th.Term.is_closed(_, d))
      By.bool.of(Nat.is_lt(i, d), b => K.Yes(Th.Term.is_closed(Ev.Term.lift.at(b, i, Ev.Term.shift(t1, d, 0n)), d)), +eb => eb, eb => (+cx = {closed.at(e, Nat.sub(i, d), c, lt.less(d, i, List.length(&2, Bk.Term, e), eb, K.and.l(Nat.is_lt(i, Nat.add(d, List.length(&2, Bk.Term, e))), True{}, h))) : K.Yes(Th.Term.is_closed(t1, 0n))}; %MS.closed_shift(t1, 0n, d, 0n, cx) : K.Yes(Th.Term.is_closed(_, d)); MS.closed_more(t1, d, cx)))
    case Shut{_, _} At.Leaf.ref{_}:
      {==}

# a term with no free variable but those of e is closed when closed terms are put in for them
def closed_subst(+t: Bk.Term, +e: List<&2, Bk.Term>, +d: Nat, +c: K.Yes(Env.closed(e)), +h: K.Yes(Th.Term.is_closed(t, Nat.add(d, List.length(&2, Bk.Term, e))))) -> K.Yes(Th.Term.is_closed(Ev.Term.subst(t, e, d), d)):
  At.hold(~Shuts, ~closed_subst.law, ~closed_subst.leaf, t, Shut{e, c}, d, K.and.i(Th.Term.is_closed(t, Nat.add(d, List.length(&2, Bk.Term, e))), True{}, h, {==}))

def allows_same(-q: Bk.Quan, -a: Nat, -b: Nat, e: {b == a : Nat}, h: K.Yes(Lv.Quan.allows(q, a))) -> K.Yes(Lv.Quan.allows(q, b)):
  %Equal.sym(Nat, b, a, e) : K.Yes(Lv.Quan.allows(q, _))
  h

# an alive term stays alive when closed terms are put in, that are alive where they are used
def alive_subst(+t: Bk.Term, +e: List<&2, Bk.Term>, +ds: List<&2, Bk.Def>, +G: List<&2, Bool>, +d: Nat, +c: K.Yes(Env.closed(e)), +a: K.Yes(Env.alive(e, ds, G)), +h: K.Yes(A.Term.alive(t, ds, Flags.under(d, G)))) -> K.Yes(alive.subst(t, e, d, ds)):
  match t:
    case Bk.Term.Var{+z0}:
      %MS.lift_eq(e, d, z0) : K.Yes(A.Term.alive(_, ds, Flags.under(d, Nil{})))
      By.bool.of(Nat.is_lt(z0, d), b => K.Yes(A.Term.alive(Ev.Term.lift.at(b, z0, Ev.Term.shift(Ev.Env.sub(e, Nat.sub(z0, d)), d, 0n)), ds, Flags.under(d, Nil{}))), eb => A.all.at(Flags.under(d, Nil{}), z0, under.all(d)), eb => shift.alive(e, ds, G, Nat.sub(z0, d), d, d, c, a, under.at(d, z0, G, eb, h)))
    case Bk.Term.Ref{_}:
      h
    case Bk.Term.Ann{+z0, _}:
      alive_subst(z0, e, ds, G, d, c, a, h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      -t6 = alive.subst(z1, e, d, ds)
      -t5 = Ev.Term.subst(z2, e, 1n+d)
      -t4 = A.Term.alive(t5, ds, Con{True{}, Flags.under(d, Nil{})})
      -t3 = A.Term.alive(z2, ds, Con{True{}, Flags.under(d, G)})
      +t2 = A.Term.alive(z1, ds, Flags.under(d, G))
      -t1 = Bool.and(A.Quan.when(z0, t2), t3)
      K.and.i(Lv.Quan.allows(z0, Lv.Term.uses(t5, 0n)), Bool.and(A.Quan.when(z0, t6), t4), allows_same(z0, Lv.Term.uses(z2, 0n), Lv.Term.uses(t5, 0n), uses_subst(z2, e, 1n+d, 0n, c, {==}), K.and.l(Te.allows.uses(z0, z2), t1, h)), K.and.i(A.Quan.when(z0, t6), t4, A.when.map(z0, t2, t6, K.and.l(A.Quan.when(z0, t2), t3, K.and.r(Te.allows.uses(z0, z2), t1, h)), y => alive_subst(z1, e, ds, G, d, c, a, y)), alive_subst(z2, e, ds, G, 1n+d, c, a, K.and.r(A.Quan.when(z0, t2), t3, K.and.r(Te.allows.uses(z0, z2), t1, h)))))
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{+z0, +z1}:
      +t7 = Flags.under(d, G)
      K.and.i(alive.subst(z0, e, d, ds), alive.subst(z1, e, d, ds), alive_subst(z0, e, ds, G, d, c, a, K.and.l(A.Term.alive(z0, ds, t7), A.Term.alive(z1, ds, t7), h)), alive_subst(z1, e, ds, G, d, c, a, K.and.r(A.Term.alive(z0, ds, t7), A.Term.alive(z1, ds, t7), h)))
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      -t9 = Ev.Term.subst(z1, e, 1n+d)
      -t8 = A.Term.alive(z1, ds, Con{True{}, Flags.under(d, G)})
      K.and.i(Lv.Quan.allows(z0, Lv.Term.uses(t9, 0n)), A.Term.alive(t9, ds, Con{True{}, Flags.under(d, Nil{})}), allows_same(z0, Lv.Term.uses(z1, 0n), Lv.Term.uses(t9, 0n), uses_subst(z1, e, 1n+d, 0n, c, {==}), K.and.l(Te.allows.uses(z0, z1), t8, h)), alive_subst(z1, e, ds, G, 1n+d, c, a, K.and.r(Te.allows.uses(z0, z1), t8, h)))
    case Bk.Term.App{+z0, +z1, +z2}:
      -t10 = A.Term.alive(z2, ds, Flags.under(d, G))
      K.and.i(alive.subst(z1, e, d, ds), A.Quan.when(z0, alive.subst(z2, e, d, ds)), alive_subst(z1, e, ds, G, d, c, a, K.and.l(A.Term.alive(z1, ds, Flags.under(d, G)), A.Quan.when(z0, t10), h)), A.when.map(z0, t10, alive.subst(z2, e, d, ds), K.and.r(A.Term.alive(z1, ds, Flags.under(d, G)), A.Quan.when(z0, t10), h), y => alive_subst(z2, e, ds, G, d, c, a, y)))
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      +t11 = A.Term.alive(z1, ds, Flags.under(d, G))
      K.and.i(A.Quan.when(z0, alive.subst(z1, e, d, ds)), alive.subst(z2, e, d, ds), A.when.map(z0, t11, alive.subst(z1, e, d, ds), K.and.l(A.Quan.when(z0, t11), A.Term.alive(z2, ds, Flags.under(d, G)), h), y => alive_subst(z1, e, ds, G, d, c, a, y)), alive_subst(z2, e, ds, G, d, c, a, K.and.r(A.Quan.when(z0, t11), A.Term.alive(z2, ds, Flags.under(d, G)), h)))
    case Bk.Term.Prj{+z0}:
      alive_subst(z0, e, ds, G, d, c, a, h)
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, +z1, +z2}:
      +t12 = Flags.under(d, G)
      K.and.i(alive.subst(z1, e, d, ds), alive.subst(z2, e, d, ds), alive_subst(z1, e, ds, G, d, c, a, K.and.l(A.Term.alive(z1, ds, t12), A.Term.alive(z2, ds, t12), h)), alive_subst(z2, e, ds, G, d, c, a, K.and.r(A.Term.alive(z1, ds, t12), A.Term.alive(z2, ds, t12), h)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, _, +z2}:
      +t13 = Flags.under(d, G)
      K.and.i(alive.subst(z0, e, d, ds), alive.subst(z2, e, d, ds), alive_subst(z0, e, ds, G, d, c, a, K.and.l(A.Term.alive(z0, ds, t13), A.Term.alive(z2, ds, t13), h)), alive_subst(z2, e, ds, G, d, c, a, K.and.r(A.Term.alive(z0, ds, t13), A.Term.alive(z2, ds, t13), h)))
