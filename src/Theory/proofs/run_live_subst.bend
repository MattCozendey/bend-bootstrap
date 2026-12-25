import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as Th
import ../live.bend as Lv
import ./subst.bend as S
import ./meta_subst.bend as MS
import ./free.bend as Fr
import ./run_live_alive.bend as A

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
      Bool.and(A.Term.alive(x, ds, Nil{}), Env.alive(rest, ds, Nil{}))
    case Con{x, rest} Con{b, more}:
      Bool.and(Flag.when(b, A.Term.alive(x, ds, Nil{})), Env.alive(rest, ds, more))

# G under d binders
def Flags.under(d: Nat, G: List<&2, Bool>) -> List<&2, Bool>:
  match d:
    case 0n:
      G
    case 1n+p:
      Con{True{}, Flags.under(p, G)}

def under.all(d: Nat) -> {A.Flags.all(Flags.under(d, Nil{})) == True{} : Bool}:
  match d:
    case 0n:
      {==}
    case 1n+p:
      under.all(p)

# an entry of the environment is closed when it is in range, and alive when its flag is on
def closed.at(e: List<&2, Bk.Term>, i: Nat, h: {Env.closed(e) == True{} : Bool}, r: {Nat.is_lt(i, List.length(&2, Bk.Term, e)) == True{} : Bool}) -> {Th.Term.is_closed(Ev.Env.sub(e, i), 0n) == True{} : Bool}:
  match e i:
    case Nil{} +j:
      K.lt.zero({Th.Term.is_closed(Bk.Term.Var{j}, 0n) == True{} : Bool}, j, r)
    case Con{+x, +rest} 0n:
      K.and.l(Th.Term.is_closed(x, 0n), Env.closed(rest), h)
    case Con{+x, +rest} 1n+j:
      closed.at(rest, j, K.and.r(Th.Term.is_closed(x, 0n), Env.closed(rest), h), r)

# the entry, moved up by d, under k binders
def shift.alive(e: List<&2, Bk.Term>, +ds: List<&2, Bk.Def>, G: List<&2, Bool>, i: Nat, +d: Nat, +k: Nat, c: {Env.closed(e) == True{} : Bool}, a: {Env.alive(e, ds, G) == True{} : Bool}, h: {A.Flags.at(G, i) == True{} : Bool}) -> {A.Term.alive(Ev.Term.shift(Ev.Env.sub(e, i), d, 0n), ds, Flags.under(k, Nil{})) == True{} : Bool}:
  match e G i:
    case Nil{} _ +j:
      A.all.at(Flags.under(k, Nil{}), Ev.Term.shift.at(Nat.is_lt(j, 0n), j, d), under.all(k))
    case Con{+x, +rest} Nil{} 0n:
      %MS.closed_shift(x, 0n, d, 0n, K.and.l(Th.Term.is_closed(x, 0n), Env.closed(rest), c)) : {A.Term.alive(_, ds, Flags.under(k, Nil{})) == True{} : Bool}
      A.alive_all(x, ds, Nil{}, Flags.under(k, Nil{}), under.all(k), K.and.l(A.Term.alive(x, ds, Nil{}), Env.alive(rest, ds, Nil{}), a))
    case Con{+x, +rest} Nil{} 1n+j:
      shift.alive(rest, ds, Nil{}, j, d, k, K.and.r(Th.Term.is_closed(x, 0n), Env.closed(rest), c), K.and.r(A.Term.alive(x, ds, Nil{}), Env.alive(rest, ds, Nil{}), a), {==})
    case Con{+x, +rest} Con{False{}, +more} 0n:
      K.ff({A.Term.alive(Ev.Term.shift(x, d, 0n), ds, Flags.under(k, Nil{})) == True{} : Bool}, h)
    case Con{+x, +rest} Con{True{}, +more} 0n:
      %MS.closed_shift(x, 0n, d, 0n, K.and.l(Th.Term.is_closed(x, 0n), Env.closed(rest), c)) : {A.Term.alive(_, ds, Flags.under(k, Nil{})) == True{} : Bool}
      A.alive_all(x, ds, Nil{}, Flags.under(k, Nil{}), under.all(k), K.and.l(A.Term.alive(x, ds, Nil{}), Env.alive(rest, ds, more), a))
    case Con{+x, +rest} Con{+b, +more} 1n+j:
      shift.alive(rest, ds, more, j, d, k, K.and.r(Th.Term.is_closed(x, 0n), Env.closed(rest), c), K.and.r(Flag.when(b, A.Term.alive(x, ds, Nil{})), Env.alive(rest, ds, more), a), h)

# Numbers
# -------

# i is below d, or i is d and a number more
def under.at(d: Nat, i: Nat, -G: List<&2, Bool>, r: {Nat.is_lt(i, d) == False{} : Bool}, h: {A.Flags.at(Flags.under(d, G), i) == True{} : Bool}) -> {A.Flags.at(G, Nat.sub(i, d)) == True{} : Bool}:
  match d i:
    case 0n +j:
      %Equal.sym(Nat, Nat.sub(j, 0n), j, K.sub.zero(j)) : {A.Flags.at(G, _) == True{} : Bool}
      h
    case 1n+p 0n:
      K.ft({A.Flags.at(G, Nat.sub(0n, 1n+p)) == True{} : Bool}, r)
    case 1n+p 1n+j:
      under.at(p, j, G, r, h)

def lt.less(d: Nat, i: Nat, -n: Nat, r: {Nat.is_lt(i, d) == False{} : Bool}, h: {Nat.is_lt(i, Nat.add(d, n)) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(i, d), n) == True{} : Bool}:
  match d i:
    case 0n +j:
      %Equal.sym(Nat, Nat.sub(j, 0n), j, K.sub.zero(j)) : {Nat.is_lt(_, n) == True{} : Bool}
      h
    case 1n+p 0n:
      K.ft({Nat.is_lt(Nat.sub(0n, 1n+p), n) == True{} : Bool}, r)
    case 1n+p 1n+j:
      lt.less(p, j, n, r, h)

# k is no number that is at least d, when k is below d
def ne.far(k: Nat, +j: Nat, +d: Nat, h: {Nat.is_lt(k, d) == True{} : Bool}) -> {Nat.is_eq(k, Nat.add(j, d)) == False{} : Bool}:
  match k d:
    case +a 0n:
      K.lt.zero({Nat.is_eq(a, Nat.add(j, 0n)) == False{} : Bool}, a, h)
    case 0n 1n+p:
      %Equal.sym(Nat, Nat.add(j, 1n+p), 1n+Nat.add(j, p), K.add.succ(j, p)) : {Nat.is_eq(0n, _) == False{} : Bool}
      {==}
    case 1n+a 1n+p:
      %Equal.sym(Nat, Nat.add(j, 1n+p), 1n+Nat.add(j, p), K.add.succ(j, p)) : {Nat.is_eq(1n+a, _) == False{} : Bool}
      ne.far(a, j, p, h)

def ne.ge(k: Nat, i: Nat, d: Nat, r: {Nat.is_lt(i, d) == False{} : Bool}, h: {Nat.is_lt(k, d) == True{} : Bool}) -> {Nat.is_eq(k, i) == False{} : Bool}:
  match k i d:
    case +a +b 0n:
      K.lt.zero({Nat.is_eq(a, b) == False{} : Bool}, a, h)
    case 0n 0n 1n+p:
      Equal.sym(Bool, False{}, True{}, Equal.sym(Bool, True{}, False{}, r))
    case 0n 1n+b 1n+p:
      {==}
    case 1n+a 0n 1n+p:
      {==}
    case 1n+a 1n+b 1n+p:
      ne.ge(a, b, p, r, h)

# a number past a bound is no number below it
def ne.past(j: Nat, n: Nat, +k: Nat, h: {Nat.is_lt(j, n) == True{} : Bool}) -> {Nat.is_eq(Nat.add(n, k), j) == False{} : Bool}:
  match j n:
    case +a 0n:
      K.lt.zero({Nat.is_eq(Nat.add(0n, k), a) == False{} : Bool}, a, h)
    case 0n 1n+m:
      {==}
    case 1n+a 1n+m:
      ne.past(a, m, k, h)

# Uses
# ----

def Cg.add(-a: Nat, -b: Nat, -c: Nat, -d: Nat, e0: {a == c : Nat}, e1: {b == d : Nat}) -> {Nat.add(a, b) == Nat.add(c, d) : Nat}:
  %e0 : {Nat.add(a, b) == Nat.add(_, d) : Nat}
  %e1 : {Nat.add(a, b) == Nat.add(a, _) : Nat}
  {==}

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
def uses_closed(+t: Bk.Term, +n: Nat, +k: Nat, +h: {Th.Term.is_closed(t, n) == True{} : Bool}) -> {Lv.Term.uses(t, Nat.add(n, k)) == 0n : Nat}:
  match t:
    case Bk.Term.Var{+z0}:
      %Equal.sym(Bool, Nat.is_eq(Nat.add(n, k), z0), False{}, ne.past(z0, n, k, h)) : {Lv.Term.uses.var(_) == 0n : Nat}
      {==}
    case Bk.Term.Ref{+z0}:
      {==}
    case Bk.Term.Ann{+z0, +z1}:
      uses_closed(z0, n, k, K.and.l(Th.Term.is_closed(z0, n), Th.Term.is_closed(z1, n), h))
    case Bk.Term.Let{+z0, +z1, +z2}:
      Cg.add(Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(z1, Nat.add(n, k))), Lv.Term.uses(z2, 1n+Nat.add(n, k)), 0n, 0n, Equal.trans(Nat, Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(z1, Nat.add(n, k))), Lv.Nat.when(Ev.Quan.live(z0), u => 0n), 0n, Cg.when(Ev.Quan.live(z0), Lv.Term.uses(z1, Nat.add(n, k)), 0n, uses_closed(z1, n, k, K.and.l(Th.Term.is_closed(z1, n), Th.Term.is_closed(z2, 1n+n), h))), Cg.none(Ev.Quan.live(z0))), uses_closed(z2, 1n+n, k, K.and.r(Th.Term.is_closed(z1, n), Th.Term.is_closed(z2, 1n+n), h)))
    case Bk.Term.Typ{+z0}:
      {==}
    case Bk.Term.Min{+z0, +z1}:
      Cg.add(Lv.Term.uses(z0, Nat.add(n, k)), Lv.Term.uses(z1, Nat.add(n, k)), 0n, 0n, uses_closed(z0, n, k, K.and.l(Th.Term.is_closed(z0, n), Th.Term.is_closed(z1, n), h)), uses_closed(z1, n, k, K.and.r(Th.Term.is_closed(z0, n), Th.Term.is_closed(z1, n), h)))
    case Bk.Term.All{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      uses_closed(z1, 1n+n, k, h)
    case Bk.Term.App{+z0, +z1, +z2}:
      Cg.add(Lv.Term.uses(z1, Nat.add(n, k)), Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(z2, Nat.add(n, k))), 0n, 0n, uses_closed(z1, n, k, K.and.l(Th.Term.is_closed(z1, n), Th.Term.is_closed(z2, n), h)), Equal.trans(Nat, Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(z2, Nat.add(n, k))), Lv.Nat.when(Ev.Quan.live(z0), u => 0n), 0n, Cg.when(Ev.Quan.live(z0), Lv.Term.uses(z2, Nat.add(n, k)), 0n, uses_closed(z2, n, k, K.and.r(Th.Term.is_closed(z1, n), Th.Term.is_closed(z2, n), h))), Cg.none(Ev.Quan.live(z0))))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      Cg.add(Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(z1, Nat.add(n, k))), Lv.Term.uses(z2, Nat.add(n, k)), 0n, 0n, Equal.trans(Nat, Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(z1, Nat.add(n, k))), Lv.Nat.when(Ev.Quan.live(z0), u => 0n), 0n, Cg.when(Ev.Quan.live(z0), Lv.Term.uses(z1, Nat.add(n, k)), 0n, uses_closed(z1, n, k, K.and.l(Th.Term.is_closed(z1, n), Th.Term.is_closed(z2, n), h))), Cg.none(Ev.Quan.live(z0))), uses_closed(z2, n, k, K.and.r(Th.Term.is_closed(z1, n), Th.Term.is_closed(z2, n), h)))
    case Bk.Term.Prj{+z0}:
      uses_closed(z0, n, k, h)
    case Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+z0}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      Cg.add(Lv.Term.uses(z1, Nat.add(n, k)), Lv.Term.uses(z2, Nat.add(n, k)), 0n, 0n, uses_closed(z1, n, k, K.and.l(Th.Term.is_closed(z1, n), Th.Term.is_closed(z2, n), h)), uses_closed(z2, n, k, K.and.r(Th.Term.is_closed(z1, n), Th.Term.is_closed(z2, n), h)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      Cg.add(Lv.Term.uses(z0, Nat.add(n, k)), Lv.Term.uses(z2, Nat.add(n, k)), 0n, 0n, uses_closed(z0, n, k, K.and.l(Th.Term.is_closed(z0, n), Th.Term.is_closed(z1, 2n+n), K.and.l(Bool.and(Th.Term.is_closed(z0, n), Th.Term.is_closed(z1, 2n+n)), Th.Term.is_closed(z2, n), h))), uses_closed(z2, n, k, K.and.r(Bool.and(Th.Term.is_closed(z0, n), Th.Term.is_closed(z1, 2n+n)), Th.Term.is_closed(z2, n), h)))

# a term of the environment, moved up by d, has no use of a variable below d
def shift.uses(e: List<&2, Bk.Term>, i: Nat, +d: Nat, +k: Nat, c: {Env.closed(e) == True{} : Bool}, h: {Nat.is_lt(k, d) == True{} : Bool}) -> {Lv.Term.uses(Ev.Term.shift(Ev.Env.sub(e, i), d, 0n), k) == 0n : Nat}:
  match e i:
    case Nil{} +j:
      %S.not_lt_zero(j) : {Lv.Term.uses.var(Nat.is_eq(k, Ev.Term.shift.at(_, j, d))) == 0n : Nat}
      %Equal.sym(Bool, Nat.is_eq(k, Nat.add(j, d)), False{}, ne.far(k, j, d, h)) : {Lv.Term.uses.var(_) == 0n : Nat}
      {==}
    case Con{+x, +rest} 0n:
      +cx = {K.and.l(Th.Term.is_closed(x, 0n), Env.closed(rest), c) : {Th.Term.is_closed(x, 0n) == True{} : Bool}}
      %MS.closed_shift(x, 0n, d, 0n, cx) : {Lv.Term.uses(_, k) == 0n : Nat}
      uses_closed(x, 0n, k, cx)
    case Con{+x, +rest} 1n+j:
      shift.uses(rest, j, d, k, K.and.r(Th.Term.is_closed(x, 0n), Env.closed(rest), c), h)

def uses_subst.var(b: Bool, +e: List<&2, Bk.Term>, +d: Nat, +i: Nat, +k: Nat, eb: {Nat.is_lt(i, d) == b : Bool}, c: {Env.closed(e) == True{} : Bool}, +h: {Nat.is_lt(k, d) == True{} : Bool}) -> {Lv.Term.uses(Ev.Term.lift.at(b, i, Ev.Term.shift(Ev.Env.sub(e, Nat.sub(i, d)), d, 0n)), k) == Lv.Term.uses.var(Nat.is_eq(k, i)) : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Nat, Lv.Term.uses(Ev.Term.shift(Ev.Env.sub(e, Nat.sub(i, d)), d, 0n), k), 0n, shift.uses(e, Nat.sub(i, d), d, k, c, h)) : {_ == Lv.Term.uses.var(Nat.is_eq(k, i)) : Nat}
      %Equal.sym(Bool, Nat.is_eq(k, i), False{}, ne.ge(k, i, d, eb, h)) : {0n == Lv.Term.uses.var(_) : Nat}
      {==}

# a bound variable has as many uses as before
def uses_subst(+t: Bk.Term, +e: List<&2, Bk.Term>, +d: Nat, +k: Nat, +c: {Env.closed(e) == True{} : Bool}, +h: {Nat.is_lt(k, d) == True{} : Bool}) -> {Lv.Term.uses(Ev.Term.subst(t, e, d), k) == Lv.Term.uses(t, k) : Nat}:
  match t:
    case Bk.Term.Var{+z0}:
      %MS.lift_eq(e, d, z0) : {Lv.Term.uses(_, k) == Lv.Term.uses.var(Nat.is_eq(k, z0)) : Nat}
      uses_subst.var(Nat.is_lt(z0, d), e, d, z0, k, {==}, c, h)
    case Bk.Term.Ref{+z0}:
      {==}
    case Bk.Term.Ann{+z0, +z1}:
      uses_subst(z0, e, d, k, c, h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      Cg.add(Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(Ev.Term.subst(z1, e, d), k)), Lv.Term.uses(Ev.Term.subst(z2, e, 1n+d), 1n+k), Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(z1, k)), Lv.Term.uses(z2, 1n+k), Cg.when(Ev.Quan.live(z0), Lv.Term.uses(Ev.Term.subst(z1, e, d), k), Lv.Term.uses(z1, k), uses_subst(z1, e, d, k, c, h)), uses_subst(z2, e, 1n+d, 1n+k, c, h))
    case Bk.Term.Typ{+z0}:
      {==}
    case Bk.Term.Min{+z0, +z1}:
      Cg.add(Lv.Term.uses(Ev.Term.subst(z0, e, d), k), Lv.Term.uses(Ev.Term.subst(z1, e, d), k), Lv.Term.uses(z0, k), Lv.Term.uses(z1, k), uses_subst(z0, e, d, k, c, h), uses_subst(z1, e, d, k, c, h))
    case Bk.Term.All{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      uses_subst(z1, e, 1n+d, 1n+k, c, h)
    case Bk.Term.App{+z0, +z1, +z2}:
      Cg.add(Lv.Term.uses(Ev.Term.subst(z1, e, d), k), Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(Ev.Term.subst(z2, e, d), k)), Lv.Term.uses(z1, k), Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(z2, k)), uses_subst(z1, e, d, k, c, h), Cg.when(Ev.Quan.live(z0), Lv.Term.uses(Ev.Term.subst(z2, e, d), k), Lv.Term.uses(z2, k), uses_subst(z2, e, d, k, c, h)))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      Cg.add(Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(Ev.Term.subst(z1, e, d), k)), Lv.Term.uses(Ev.Term.subst(z2, e, d), k), Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(z1, k)), Lv.Term.uses(z2, k), Cg.when(Ev.Quan.live(z0), Lv.Term.uses(Ev.Term.subst(z1, e, d), k), Lv.Term.uses(z1, k), uses_subst(z1, e, d, k, c, h)), uses_subst(z2, e, d, k, c, h))
    case Bk.Term.Prj{+z0}:
      uses_subst(z0, e, d, k, c, h)
    case Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+z0}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      Cg.add(Lv.Term.uses(Ev.Term.subst(z1, e, d), k), Lv.Term.uses(Ev.Term.subst(z2, e, d), k), Lv.Term.uses(z1, k), Lv.Term.uses(z2, k), uses_subst(z1, e, d, k, c, h), uses_subst(z2, e, d, k, c, h))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      Cg.add(Lv.Term.uses(Ev.Term.subst(z0, e, d), k), Lv.Term.uses(Ev.Term.subst(z2, e, d), k), Lv.Term.uses(z0, k), Lv.Term.uses(z2, k), uses_subst(z0, e, d, k, c, h), uses_subst(z2, e, d, k, c, h))

# Closed
# ------

def closed_subst.var(b: Bool, +e: List<&2, Bk.Term>, +d: Nat, +i: Nat, +eb: {Nat.is_lt(i, d) == b : Bool}, c: {Env.closed(e) == True{} : Bool}, h: {Nat.is_lt(i, Nat.add(d, List.length(&2, Bk.Term, e))) == True{} : Bool}) -> {Th.Term.is_closed(Ev.Term.lift.at(b, i, Ev.Term.shift(Ev.Env.sub(e, Nat.sub(i, d)), d, 0n)), d) == True{} : Bool}:
  match b:
    case True{}:
      eb
    case False{}:
      +cx = {closed.at(e, Nat.sub(i, d), c, lt.less(d, i, List.length(&2, Bk.Term, e), eb, h)) : {Th.Term.is_closed(Ev.Env.sub(e, Nat.sub(i, d)), 0n) == True{} : Bool}}
      %MS.closed_shift(Ev.Env.sub(e, Nat.sub(i, d)), 0n, d, 0n, cx) : {Th.Term.is_closed(_, d) == True{} : Bool}
      Fr.closed_more(Ev.Env.sub(e, Nat.sub(i, d)), d, cx)

# a term with no free variable but those of e is closed when closed terms are put in for them
def closed_subst(+t: Bk.Term, +e: List<&2, Bk.Term>, +d: Nat, +c: {Env.closed(e) == True{} : Bool}, +h: {Th.Term.is_closed(t, Nat.add(d, List.length(&2, Bk.Term, e))) == True{} : Bool}) -> {Th.Term.is_closed(Ev.Term.subst(t, e, d), d) == True{} : Bool}:
  match t:
    case Bk.Term.Var{+z0}:
      %MS.lift_eq(e, d, z0) : {Th.Term.is_closed(_, d) == True{} : Bool}
      closed_subst.var(Nat.is_lt(z0, d), e, d, z0, {==}, c, h)
    case Bk.Term.Ref{+z0}:
      {==}
    case Bk.Term.Ann{+z0, +z1}:
      K.and.i(Th.Term.is_closed(Ev.Term.subst(z0, e, d), d), Th.Term.is_closed(Ev.Term.subst(z1, e, d), d), closed_subst(z0, e, d, c, K.and.l(Th.Term.is_closed(z0, Nat.add(d, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z1, Nat.add(d, List.length(&2, Bk.Term, e))), h)), closed_subst(z1, e, d, c, K.and.r(Th.Term.is_closed(z0, Nat.add(d, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z1, Nat.add(d, List.length(&2, Bk.Term, e))), h)))
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.and.i(Th.Term.is_closed(Ev.Term.subst(z1, e, d), d), Th.Term.is_closed(Ev.Term.subst(z2, e, 1n+d), 1n+d), closed_subst(z1, e, d, c, K.and.l(Th.Term.is_closed(z1, Nat.add(d, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z2, 1n+Nat.add(d, List.length(&2, Bk.Term, e))), h)), closed_subst(z2, e, 1n+d, c, K.and.r(Th.Term.is_closed(z1, Nat.add(d, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z2, 1n+Nat.add(d, List.length(&2, Bk.Term, e))), h)))
    case Bk.Term.Typ{+z0}:
      closed_subst(z0, e, d, c, h)
    case Bk.Term.Min{+z0, +z1}:
      K.and.i(Th.Term.is_closed(Ev.Term.subst(z0, e, d), d), Th.Term.is_closed(Ev.Term.subst(z1, e, d), d), closed_subst(z0, e, d, c, K.and.l(Th.Term.is_closed(z0, Nat.add(d, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z1, Nat.add(d, List.length(&2, Bk.Term, e))), h)), closed_subst(z1, e, d, c, K.and.r(Th.Term.is_closed(z0, Nat.add(d, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z1, Nat.add(d, List.length(&2, Bk.Term, e))), h)))
    case Bk.Term.All{+z0, +z1, +z2}:
      K.and.i(Th.Term.is_closed(Ev.Term.subst(z1, e, d), d), Th.Term.is_closed(Ev.Term.subst(z2, e, 1n+d), 1n+d), closed_subst(z1, e, d, c, K.and.l(Th.Term.is_closed(z1, Nat.add(d, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z2, 1n+Nat.add(d, List.length(&2, Bk.Term, e))), h)), closed_subst(z2, e, 1n+d, c, K.and.r(Th.Term.is_closed(z1, Nat.add(d, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z2, 1n+Nat.add(d, List.length(&2, Bk.Term, e))), h)))
    case Bk.Term.Lam{+z0, +z1}:
      closed_subst(z1, e, 1n+d, c, h)
    case Bk.Term.App{+z0, +z1, +z2}:
      K.and.i(Th.Term.is_closed(Ev.Term.subst(z1, e, d), d), Th.Term.is_closed(Ev.Term.subst(z2, e, d), d), closed_subst(z1, e, d, c, K.and.l(Th.Term.is_closed(z1, Nat.add(d, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z2, Nat.add(d, List.length(&2, Bk.Term, e))), h)), closed_subst(z2, e, d, c, K.and.r(Th.Term.is_closed(z1, Nat.add(d, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z2, Nat.add(d, List.length(&2, Bk.Term, e))), h)))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      K.and.i(Th.Term.is_closed(Ev.Term.subst(z1, e, d), d), Th.Term.is_closed(Ev.Term.subst(z2, e, 1n+d), 1n+d), closed_subst(z1, e, d, c, K.and.l(Th.Term.is_closed(z1, Nat.add(d, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z2, 1n+Nat.add(d, List.length(&2, Bk.Term, e))), h)), closed_subst(z2, e, 1n+d, c, K.and.r(Th.Term.is_closed(z1, Nat.add(d, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z2, 1n+Nat.add(d, List.length(&2, Bk.Term, e))), h)))
    case Bk.Term.Tup{+z0, +z1, +z2}:
      K.and.i(Th.Term.is_closed(Ev.Term.subst(z1, e, d), d), Th.Term.is_closed(Ev.Term.subst(z2, e, d), d), closed_subst(z1, e, d, c, K.and.l(Th.Term.is_closed(z1, Nat.add(d, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z2, Nat.add(d, List.length(&2, Bk.Term, e))), h)), closed_subst(z2, e, d, c, K.and.r(Th.Term.is_closed(z1, Nat.add(d, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z2, Nat.add(d, List.length(&2, Bk.Term, e))), h)))
    case Bk.Term.Prj{+z0}:
      closed_subst(z0, e, d, c, h)
    case Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+z0}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      K.and.i(Th.Term.is_closed(Ev.Term.subst(z1, e, d), d), Th.Term.is_closed(Ev.Term.subst(z2, e, d), d), closed_subst(z1, e, d, c, K.and.l(Th.Term.is_closed(z1, Nat.add(d, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z2, Nat.add(d, List.length(&2, Bk.Term, e))), h)), closed_subst(z2, e, d, c, K.and.r(Th.Term.is_closed(z1, Nat.add(d, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z2, Nat.add(d, List.length(&2, Bk.Term, e))), h)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      K.and.i(Bool.and(Th.Term.is_closed(Ev.Term.subst(z0, e, d), d), Th.Term.is_closed(Ev.Term.subst(z1, e, d), d)), Th.Term.is_closed(Ev.Term.subst(z2, e, d), d), K.and.i(Th.Term.is_closed(Ev.Term.subst(z0, e, d), d), Th.Term.is_closed(Ev.Term.subst(z1, e, d), d), closed_subst(z0, e, d, c, K.and.l(Th.Term.is_closed(z0, Nat.add(d, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z1, Nat.add(d, List.length(&2, Bk.Term, e))), K.and.l(Bool.and(Th.Term.is_closed(z0, Nat.add(d, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z1, Nat.add(d, List.length(&2, Bk.Term, e)))), Th.Term.is_closed(z2, Nat.add(d, List.length(&2, Bk.Term, e))), h))), closed_subst(z1, e, d, c, K.and.r(Th.Term.is_closed(z0, Nat.add(d, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z1, Nat.add(d, List.length(&2, Bk.Term, e))), K.and.l(Bool.and(Th.Term.is_closed(z0, Nat.add(d, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z1, Nat.add(d, List.length(&2, Bk.Term, e)))), Th.Term.is_closed(z2, Nat.add(d, List.length(&2, Bk.Term, e))), h)))), closed_subst(z2, e, d, c, K.and.r(Bool.and(Th.Term.is_closed(z0, Nat.add(d, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z1, Nat.add(d, List.length(&2, Bk.Term, e)))), Th.Term.is_closed(z2, Nat.add(d, List.length(&2, Bk.Term, e))), h)))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.and.i(Bool.and(Th.Term.is_closed(Ev.Term.subst(z0, e, d), d), Th.Term.is_closed(Ev.Term.subst(z1, e, 2n+d), 2n+d)), Th.Term.is_closed(Ev.Term.subst(z2, e, d), d), K.and.i(Th.Term.is_closed(Ev.Term.subst(z0, e, d), d), Th.Term.is_closed(Ev.Term.subst(z1, e, 2n+d), 2n+d), closed_subst(z0, e, d, c, K.and.l(Th.Term.is_closed(z0, Nat.add(d, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z1, 2n+Nat.add(d, List.length(&2, Bk.Term, e))), K.and.l(Bool.and(Th.Term.is_closed(z0, Nat.add(d, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z1, 2n+Nat.add(d, List.length(&2, Bk.Term, e)))), Th.Term.is_closed(z2, Nat.add(d, List.length(&2, Bk.Term, e))), h))), closed_subst(z1, e, 2n+d, c, K.and.r(Th.Term.is_closed(z0, Nat.add(d, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z1, 2n+Nat.add(d, List.length(&2, Bk.Term, e))), K.and.l(Bool.and(Th.Term.is_closed(z0, Nat.add(d, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z1, 2n+Nat.add(d, List.length(&2, Bk.Term, e)))), Th.Term.is_closed(z2, Nat.add(d, List.length(&2, Bk.Term, e))), h)))), closed_subst(z2, e, d, c, K.and.r(Bool.and(Th.Term.is_closed(z0, Nat.add(d, List.length(&2, Bk.Term, e))), Th.Term.is_closed(z1, 2n+Nat.add(d, List.length(&2, Bk.Term, e)))), Th.Term.is_closed(z2, Nat.add(d, List.length(&2, Bk.Term, e))), h)))

# Alive
# -----

def alive_subst.var(b: Bool, +e: List<&2, Bk.Term>, +ds: List<&2, Bk.Def>, +G: List<&2, Bool>, +d: Nat, +i: Nat, eb: {Nat.is_lt(i, d) == b : Bool}, c: {Env.closed(e) == True{} : Bool}, a: {Env.alive(e, ds, G) == True{} : Bool}, h: {A.Flags.at(Flags.under(d, G), i) == True{} : Bool}) -> {A.Term.alive(Ev.Term.lift.at(b, i, Ev.Term.shift(Ev.Env.sub(e, Nat.sub(i, d)), d, 0n)), ds, Flags.under(d, Nil{})) == True{} : Bool}:
  match b:
    case True{}:
      A.all.at(Flags.under(d, Nil{}), i, under.all(d))
    case False{}:
      shift.alive(e, ds, G, Nat.sub(i, d), d, d, c, a, under.at(d, i, G, eb, h))

def allows_same(-q: Bk.Quan, -a: Nat, -b: Nat, e: {b == a : Nat}, h: {Lv.Quan.allows(q, a) == True{} : Bool}) -> {Lv.Quan.allows(q, b) == True{} : Bool}:
  %Equal.sym(Nat, b, a, e) : {Lv.Quan.allows(q, _) == True{} : Bool}
  h

# an alive term stays alive when closed terms are put in, that are alive where they are used
def alive_subst(+t: Bk.Term, +e: List<&2, Bk.Term>, +ds: List<&2, Bk.Def>, +G: List<&2, Bool>, +d: Nat, +c: {Env.closed(e) == True{} : Bool}, +a: {Env.alive(e, ds, G) == True{} : Bool}, +h: {A.Term.alive(t, ds, Flags.under(d, G)) == True{} : Bool}) -> {A.Term.alive(Ev.Term.subst(t, e, d), ds, Flags.under(d, Nil{})) == True{} : Bool}:
  match t:
    case Bk.Term.Var{+z0}:
      %MS.lift_eq(e, d, z0) : {A.Term.alive(_, ds, Flags.under(d, Nil{})) == True{} : Bool}
      alive_subst.var(Nat.is_lt(z0, d), e, ds, G, d, z0, {==}, c, a, h)
    case Bk.Term.Ref{+z0}:
      h
    case Bk.Term.Ann{+z0, +z1}:
      alive_subst(z0, e, ds, G, d, c, a, h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.and.i(Lv.Quan.allows(z0, Lv.Term.uses(Ev.Term.subst(z2, e, 1n+d), 0n)), Bool.and(A.Quan.when(z0, A.Term.alive(Ev.Term.subst(z1, e, d), ds, Flags.under(d, Nil{}))), A.Term.alive(Ev.Term.subst(z2, e, 1n+d), ds, Con{True{}, Flags.under(d, Nil{})})), allows_same(z0, Lv.Term.uses(z2, 0n), Lv.Term.uses(Ev.Term.subst(z2, e, 1n+d), 0n), uses_subst(z2, e, 1n+d, 0n, c, {==}), K.and.l(Lv.Quan.allows(z0, Lv.Term.uses(z2, 0n)), Bool.and(A.Quan.when(z0, A.Term.alive(z1, ds, Flags.under(d, G))), A.Term.alive(z2, ds, Con{True{}, Flags.under(d, G)})), h)), K.and.i(A.Quan.when(z0, A.Term.alive(Ev.Term.subst(z1, e, d), ds, Flags.under(d, Nil{}))), A.Term.alive(Ev.Term.subst(z2, e, 1n+d), ds, Con{True{}, Flags.under(d, Nil{})}), A.when.map(z0, A.Term.alive(z1, ds, Flags.under(d, G)), A.Term.alive(Ev.Term.subst(z1, e, d), ds, Flags.under(d, Nil{})), K.and.l(A.Quan.when(z0, A.Term.alive(z1, ds, Flags.under(d, G))), A.Term.alive(z2, ds, Con{True{}, Flags.under(d, G)}), K.and.r(Lv.Quan.allows(z0, Lv.Term.uses(z2, 0n)), Bool.and(A.Quan.when(z0, A.Term.alive(z1, ds, Flags.under(d, G))), A.Term.alive(z2, ds, Con{True{}, Flags.under(d, G)})), h)), y => alive_subst(z1, e, ds, G, d, c, a, y)), alive_subst(z2, e, ds, G, 1n+d, c, a, K.and.r(A.Quan.when(z0, A.Term.alive(z1, ds, Flags.under(d, G))), A.Term.alive(z2, ds, Con{True{}, Flags.under(d, G)}), K.and.r(Lv.Quan.allows(z0, Lv.Term.uses(z2, 0n)), Bool.and(A.Quan.when(z0, A.Term.alive(z1, ds, Flags.under(d, G))), A.Term.alive(z2, ds, Con{True{}, Flags.under(d, G)})), h)))))
    case Bk.Term.Typ{+z0}:
      {==}
    case Bk.Term.Min{+z0, +z1}:
      K.and.i(A.Term.alive(Ev.Term.subst(z0, e, d), ds, Flags.under(d, Nil{})), A.Term.alive(Ev.Term.subst(z1, e, d), ds, Flags.under(d, Nil{})), alive_subst(z0, e, ds, G, d, c, a, K.and.l(A.Term.alive(z0, ds, Flags.under(d, G)), A.Term.alive(z1, ds, Flags.under(d, G)), h)), alive_subst(z1, e, ds, G, d, c, a, K.and.r(A.Term.alive(z0, ds, Flags.under(d, G)), A.Term.alive(z1, ds, Flags.under(d, G)), h)))
    case Bk.Term.All{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      K.and.i(Lv.Quan.allows(z0, Lv.Term.uses(Ev.Term.subst(z1, e, 1n+d), 0n)), A.Term.alive(Ev.Term.subst(z1, e, 1n+d), ds, Con{True{}, Flags.under(d, Nil{})}), allows_same(z0, Lv.Term.uses(z1, 0n), Lv.Term.uses(Ev.Term.subst(z1, e, 1n+d), 0n), uses_subst(z1, e, 1n+d, 0n, c, {==}), K.and.l(Lv.Quan.allows(z0, Lv.Term.uses(z1, 0n)), A.Term.alive(z1, ds, Con{True{}, Flags.under(d, G)}), h)), alive_subst(z1, e, ds, G, 1n+d, c, a, K.and.r(Lv.Quan.allows(z0, Lv.Term.uses(z1, 0n)), A.Term.alive(z1, ds, Con{True{}, Flags.under(d, G)}), h)))
    case Bk.Term.App{+z0, +z1, +z2}:
      K.and.i(A.Term.alive(Ev.Term.subst(z1, e, d), ds, Flags.under(d, Nil{})), A.Quan.when(z0, A.Term.alive(Ev.Term.subst(z2, e, d), ds, Flags.under(d, Nil{}))), alive_subst(z1, e, ds, G, d, c, a, K.and.l(A.Term.alive(z1, ds, Flags.under(d, G)), A.Quan.when(z0, A.Term.alive(z2, ds, Flags.under(d, G))), h)), A.when.map(z0, A.Term.alive(z2, ds, Flags.under(d, G)), A.Term.alive(Ev.Term.subst(z2, e, d), ds, Flags.under(d, Nil{})), K.and.r(A.Term.alive(z1, ds, Flags.under(d, G)), A.Quan.when(z0, A.Term.alive(z2, ds, Flags.under(d, G))), h), y => alive_subst(z2, e, ds, G, d, c, a, y)))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      K.and.i(A.Quan.when(z0, A.Term.alive(Ev.Term.subst(z1, e, d), ds, Flags.under(d, Nil{}))), A.Term.alive(Ev.Term.subst(z2, e, d), ds, Flags.under(d, Nil{})), A.when.map(z0, A.Term.alive(z1, ds, Flags.under(d, G)), A.Term.alive(Ev.Term.subst(z1, e, d), ds, Flags.under(d, Nil{})), K.and.l(A.Quan.when(z0, A.Term.alive(z1, ds, Flags.under(d, G))), A.Term.alive(z2, ds, Flags.under(d, G)), h), y => alive_subst(z1, e, ds, G, d, c, a, y)), alive_subst(z2, e, ds, G, d, c, a, K.and.r(A.Quan.when(z0, A.Term.alive(z1, ds, Flags.under(d, G))), A.Term.alive(z2, ds, Flags.under(d, G)), h)))
    case Bk.Term.Prj{+z0}:
      alive_subst(z0, e, ds, G, d, c, a, h)
    case Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+z0}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      K.and.i(A.Term.alive(Ev.Term.subst(z1, e, d), ds, Flags.under(d, Nil{})), A.Term.alive(Ev.Term.subst(z2, e, d), ds, Flags.under(d, Nil{})), alive_subst(z1, e, ds, G, d, c, a, K.and.l(A.Term.alive(z1, ds, Flags.under(d, G)), A.Term.alive(z2, ds, Flags.under(d, G)), h)), alive_subst(z2, e, ds, G, d, c, a, K.and.r(A.Term.alive(z1, ds, Flags.under(d, G)), A.Term.alive(z2, ds, Flags.under(d, G)), h)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.and.i(A.Term.alive(Ev.Term.subst(z0, e, d), ds, Flags.under(d, Nil{})), A.Term.alive(Ev.Term.subst(z2, e, d), ds, Flags.under(d, Nil{})), alive_subst(z0, e, ds, G, d, c, a, K.and.l(A.Term.alive(z0, ds, Flags.under(d, G)), A.Term.alive(z2, ds, Flags.under(d, G)), h)), alive_subst(z2, e, ds, G, d, c, a, K.and.r(A.Term.alive(z0, ds, Flags.under(d, G)), A.Term.alive(z2, ds, Flags.under(d, G)), h)))
