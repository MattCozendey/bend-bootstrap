# compiler: layer B8, the assembly of the machine's proofs
# ========================================================
#
# mach.safe, mach.sound, mach.complete and mach.memory of runs_as_eval.bend,
# with exactly their types (mach.*.proof, at the end), proven from the laws of
# the layers below: input.spec (routines/spec.bend) starts the run in a state
# that MInv finds for the start term; round.sim (moves/spec.bend) moves each
# round as AM.move does; am.ok (am/spec.bend) says that each move is an admin
# move (the same term, a smaller measure AS.w), a canonical step (CStep), or a
# halt as the term asks; canon.steps and canon.result (canon/spec.bend) turn
# canonical steps from the start term into Eval's; code.fits, round.mem and
# the bounds of memory/spec.bend give the output's room and the memory.
#
# The loop (Asm.loop, Mach.code's while): asm.post, by induction on the fuel,
# halts only as Eval says (HE); asm.done, by induction on Eval's steps and,
# between two steps, on the measure, finds a fuel that gives Eval's result or
# runs out of memory; asm.mem does so with no out of memory, from the memory
# F: it carries the run's position (j steps done), the limit, the cache's
# cells (at most C) and next - first (at most Peak). Each round's facts are
# Asm.J: MInv and AS.ok0 (what am.ok asks, with inv.vb).
#
# Only laws are used.

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Wasm/i32/impl.bend as Wa
import ../../Program/impl.bend as Pg
import ../Cir/impl.bend as Cr
import ./impl.bend as Mc
import ../need_big.bend as N
import ../Cir/simulation_memory_bytes.bend as SB
import ./shared.bend as K
import ./logic/spec.bend as Lg
import ./canon/spec.bend as C
import ./am/spec.bend as A
import ./heap/spec.bend as Hp
import ./image/spec.bend as I
import ./routines/spec.bend as R
import ./memory/spec.bend as Me
import ./moves/spec.bend as Mv
import ./logic/impl.bend as LgP
import ./header/impl.bend as HsP
import ./canon/impl.bend as CP
import ./am/impl.bend as AP
import ./heap/view.bend as HpV
import ./heap/count.bend as HpC
import ./image/impl.bend as IP
import ./routines/prims.bend as RP
import ./routines/nth.bend as RN
import ./routines/dec.bend as RD
import ./routines/copy.bend as RC
import ./routines/walk.bend as RW
import ./routines/out.bend as RO
import ./routines/input.bend as RI
import ./memory/impl.bend as MeP
import ./prims/impl.bend as PrP
import ./moves/round.bend as MvP

# Kit
# ---

def Asm.mb.T(x: Maybe<&2, List<&2, Word(8n)>>) -> Type:
  match x:
    case None{}:
      Unit
    case Some{_}:
      Empty

# None is not Some (bytes)
def asm.mb.ne(-o: List<&2, Word(8n)>, e: {None{} == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) -> Empty:
  %e : Asm.mb.T(_)
  Unit{}

def asm.mb.get(x: Maybe<&2, List<&2, Word(8n)>>, d: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match x:
    case None{}:
      d
    case Some{y}:
      y

# Some is one to one (bytes)
def asm.mb.inj(+a: List<&2, Word(8n)>, -b: List<&2, Word(8n)>, e: {Some{a} == Some{b} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {a == b : List<&2, Word(8n)>}:
  Equal.cong(Maybe<&2, List<&2, Word(8n)>>, List<&2, Word(8n)>, x => asm.mb.get(x, a), Some{a}, Some{b}, e)

def Asm.tm.T(x: Maybe<Bk.Term>) -> Type:
  match x:
    case None{}:
      Unit
    case Some{_}:
      Empty

# None is not Some (terms)
def asm.tm.ne(-u: Bk.Term, e: {None{} == Some{u} : Maybe<Bk.Term>}) -> Empty:
  %e : Asm.tm.T(_)
  Unit{}

def asm.tm.get(x: Maybe<Bk.Term>, d: Bk.Term) -> Bk.Term:
  match x:
    case None{}:
      d
    case Some{y}:
      y

# Some is one to one (terms)
def asm.tm.inj(+a: Bk.Term, -b: Bk.Term, e: {Some{a} == Some{b} : Maybe<Bk.Term>}) -> {a == b : Bk.Term}:
  Equal.cong(Maybe<Bk.Term>, Bk.Term, x => asm.tm.get(x, a), Some{a}, Some{b}, e)

# Tm.is says the term
def asm.tm.is(r: Maybe<Bk.Term>, +t: Bk.Term, +h: {C.Tm.is(r, t) == True{} : Bool}) -> {r == Some{t} : Maybe<Bk.Term>}:
  match r:
    case Some{+u}:
      Equal.cong(Bk.Term, Maybe<Bk.Term>, z => Some{z}, u, t, C.term.is_eq_ok(u, t, h))
    case None{}:
      K.bool.ff({None{} == Some{t} : Maybe<Bk.Term>}, h)

# Tm.none says none
def asm.tm.none(r: Maybe<Bk.Term>, +h: {C.Tm.none(r) == True{} : Bool}) -> {r == None{} : Maybe<Bk.Term>}:
  match r:
    case Some{_}:
      K.bool.ff({r == None{} : Maybe<Bk.Term>}, h)
    case None{}:
      {==}

# Name.is_eq says True only of equal names
def asm.name.ok(a: List<&2, Word(8n)>, +b: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(a, b) == True{} : Bool}) ->
  {a == b : List<&2, Word(8n)>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Con{+x, +xs} Con{+y, +ys}:
      +ex = SB.W.eq(8n, x, y, K.bool.and_l(Sd.Byte.is_eq(x, y), Sd.Name.is_eq(xs, ys), e))
      +er = asm.name.ok(xs, ys, K.bool.and_r(Sd.Byte.is_eq(x, y), Sd.Name.is_eq(xs, ys), e))
      %ex : {Con{x, xs} == Con{_, ys} : List<&2, Word(8n)>}
      %er : {Con{x, xs} == Con{x, _} : List<&2, Word(8n)>}
      {==}
    case Nil{} Con{_, _}:
      K.bool.ff({a == b : List<&2, Word(8n)>}, e)
    case Con{_, _} Nil{}:
      K.bool.ff({a == b : List<&2, Word(8n)>}, e)

# a || b gives one of them
def asm.or(a: Bool, -b: Bool, +h: {Bool.or(a, b) == True{} : Bool}) -> Or({a == True{} : Bool}, {b == True{} : Bool}):
  match a:
    case True{}:
      Inl{{==}}
    case False{}:
      Inr{h}

# a Bool that is true, from its truth as a type
def asm.fromT(b: Bool, t: N.T(b)) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, t)

def asm.le.trans(+a: Nat, +b: Nat, +c: Nat, +h1: {Nat.is_le(a, b) == True{} : Bool}, +h2: {Nat.is_le(b, c) == True{} : Bool}) ->
  {Nat.is_le(a, c) == True{} : Bool}:
  asm.fromT(Nat.is_le(a, c), N.le_trans(a, b, c, N.toLe(a, b, h1), N.toLe(b, c, h2)))

def asm.le.refl(+a: Nat) -> {Nat.is_le(a, a) == True{} : Bool}:
  LgP.lg.le_refl(a)

def asm.add.assoc(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), asm.add.assoc(p, b, c))

def asm.sub.add(a: Nat, b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.add(a, Nat.sub(b, a)) == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+p 0n:
      K.bool.ff({1n+Nat.add(p, 0n) == 0n : Nat}, h)
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, Nat.sub(q, p)), q, asm.sub.add(p, q, h))

def asm.le.succ(a: Nat) -> {Nat.is_le(a, 1n+a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      asm.le.succ(p)

def asm.sub.le(+m: Nat, +kk: Nat, +lim: Nat, +hm: {Nat.is_le(1n+m, kk) == True{} : Bool}, +hk: {Nat.is_le(kk, 1n+lim) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(kk, 1n+m), lim) == True{} : Bool}:
  match m kk lim:
    case _ 0n _:
      K.bool.ff({Nat.is_le(0n, lim) == True{} : Bool}, hm)
    case 0n 1n+0n _:
      hk
    case 0n 1n+(1n+q) _:
      hk
    case 1n+(+p) 1n+(+q) 0n:
      K.bool.ff({Nat.is_le(Nat.sub(q, 1n+p), 0n) == True{} : Bool}, asm.le.trans(1n+p, q, 0n, hm, hk))
    case 1n+(+p) 1n+(+q) 1n+(+r):
      asm.le.trans(Nat.sub(q, 1n+p), r, 1n+r, asm.sub.le(p, q, r, hm, hk), asm.le.succ(r))

def asm.nat.cmp3(a: Nat, b: Nat, -G: Type,
  on_lt: @+d: Nat -> @+e: {Nat.add(a, 1n+d) == b : Nat} -> G,
  on_eq: @+e: {a == b : Nat} -> G,
  on_gt: @+d: Nat -> @+e: {Nat.add(b, 1n+d) == a : Nat} -> G) -> G:
  match a b:
    case 0n 0n:
      on_eq({==})
    case 0n 1n+(+q):
      on_lt(q, {==})
    case 1n+(+p) 0n:
      on_gt(p, {==})
    case 1n+(+p) 1n+(+q):
      asm.nat.cmp3(p, q, G,
        d => e => on_lt(d, Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, 1n+d), q, e)),
        e => on_eq(Equal.cong(Nat, Nat, z => 1n+z, p, q, e)),
        d => e => on_gt(d, Equal.cong(Nat, Nat, z => 1n+z, Nat.add(q, 1n+d), p, e)))

def asm.le.of_add(+a: Nat, +b: Nat) -> {Nat.is_le(a, Nat.add(a, b)) == True{} : Bool}:
  asm.fromT(Nat.is_le(a, Nat.add(a, b)), N.le_add_r(a, b))

def asm.mb.is(r: Maybe<&2, U32>, +v: U32, +h: {I.Mb.is(r, v) == True{} : Bool}) -> {r == Some{v} : Maybe<&2, U32>}:
  match r:
    case Some{+u}:
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, u, v, SB.U32.eq(u, v, h))
    case None{}:
      K.bool.ff({None{} == Some{v} : Maybe<&2, U32>}, h)

# Data promotion helpers (from linear Sigma witnesses)
# ----------------------------------------------------

def asm.nat.bang(-P: Nat -> Type, n: Nat, f: @+x: Nat -> P(x)) -> P(n):
  match n:
    case 0n:
      f(0n)
    case 1n+p:
      asm.nat.bang(x => (@+y: Nat -> P(y)) -> P(1n+x), p, x => f1 => f1(1n+x))(f)

def asm.bool.bang(-P: Bool -> Type, b: Bool, f: @+x: Bool -> P(x)) -> P(b):
  match b:
    case False{}:
      f(False{})
    case True{}:
      f(True{})

def asm.word.bang(+k: Nat, -P: Word(k) -> Type, w: Word(k), f: @+x: Word(k) -> P(x)) -> P(w):
  match k:
    case 0n:
      match w:
        case WNil{}:
          f(WNil{})
    case 1n+p:
      match w:
        case WCon{b, r}:
          asm.bool.bang(b1 => (@+x: Word(1n+p) -> P(x)) -> P(WCon{b1, r}), b, b1 => f1 =>
            asm.word.bang(p, r1 => (@+x: Word(1n+p) -> P(x)) -> P(WCon{b1, r1}), r, r1 => f2 => f2(WCon{b1, r1}))(f1))(f)

def asm.name.bang(-P: List<&2, Word(8n)> -> Type, xs: List<&2, Word(8n)>, f: @+y: List<&2, Word(8n)> -> P(y)) -> P(xs):
  match xs:
    case Nil{}:
      f(Nil{})
    case Con{x, r}:
      asm.word.bang(8n, x1 => (@+y: List<&2, Word(8n)> -> P(y)) -> P(Con{x1, r}), x, x1 => f1 =>
        asm.name.bang(r1 => (@+y: List<&2, Word(8n)> -> P(y)) -> P(Con{x1, r1}), r, r1 => f2 => f2(Con{x1, r1}))(f1))(f)

def asm.names.bang(-P: List<&2, List<&2, Word(8n)>> -> Type, xs: List<&2, List<&2, Word(8n)>>,
  f: @+y: List<&2, List<&2, Word(8n)>> -> P(y)) -> P(xs):
  match xs:
    case Nil{}:
      f(Nil{})
    case Con{x, r}:
      asm.name.bang(x1 => (@+y: List<&2, List<&2, Word(8n)>> -> P(y)) -> P(Con{x1, r}), x, x1 => f1 =>
        asm.names.bang(r1 => (@+y: List<&2, List<&2, Word(8n)>> -> P(y)) -> P(Con{x1, r1}), r, r1 => f2 => f2(Con{x1, r1}))(f1))(f)

def asm.quan.bang(-P: Bk.Quan -> Type, q: Bk.Quan, f: @+y: Bk.Quan -> P(y)) -> P(q):
  match q:
    case Bk.Quan.Q0{}:
      f(Bk.Quan.Q0{})
    case Bk.Quan.Q1{}:
      f(Bk.Quan.Q1{})
    case Bk.Quan.Q2{}:
      f(Bk.Quan.Q2{})

def asm.term.bang(-P: Bk.Term -> Type, t: Bk.Term, f: @+y: Bk.Term -> P(y)) -> P(t):
  match t:
    case Bk.Term.Var{i}:
      asm.nat.bang(i1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Var{i1}), i, i1 => f1 => f1(Bk.Term.Var{i1}))(f)
    case Bk.Term.Ref{k}:
      asm.name.bang(k1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Ref{k1}), k, k1 => f1 => f1(Bk.Term.Ref{k1}))(f)
    case Bk.Term.Ann{a, b}:
      asm.term.bang(a1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Ann{a1, b}), a, a1 => f1 =>
        asm.term.bang(b1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Ann{a1, b1}), b, b1 => f2 => f2(Bk.Term.Ann{a1, b1}))(f1))(f)
    case Bk.Term.Let{q, a, b}:
      asm.quan.bang(q1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Let{q1, a, b}), q, q1 => f1 =>
        asm.term.bang(a1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Let{q1, a1, b}), a, a1 => f2 =>
          asm.term.bang(b1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Let{q1, a1, b1}), b, b1 => f3 => f3(Bk.Term.Let{q1, a1, b1}))(f2))(f1))(f)
    case Bk.Term.Typ{a}:
      asm.term.bang(a1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Typ{a1}), a, a1 => f1 => f1(Bk.Term.Typ{a1}))(f)
    case Bk.Term.Min{a, b}:
      asm.term.bang(a1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Min{a1, b}), a, a1 => f1 =>
        asm.term.bang(b1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Min{a1, b1}), b, b1 => f2 => f2(Bk.Term.Min{a1, b1}))(f1))(f)
    case Bk.Term.All{q, a, b}:
      asm.quan.bang(q1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.All{q1, a, b}), q, q1 => f1 =>
        asm.term.bang(a1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.All{q1, a1, b}), a, a1 => f2 =>
          asm.term.bang(b1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.All{q1, a1, b1}), b, b1 => f3 => f3(Bk.Term.All{q1, a1, b1}))(f2))(f1))(f)
    case Bk.Term.Lam{q, a}:
      asm.quan.bang(q1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Lam{q1, a}), q, q1 => f1 =>
        asm.term.bang(a1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Lam{q1, a1}), a, a1 => f2 => f2(Bk.Term.Lam{q1, a1}))(f1))(f)
    case Bk.Term.App{q, a, b}:
      asm.quan.bang(q1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.App{q1, a, b}), q, q1 => f1 =>
        asm.term.bang(a1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.App{q1, a1, b}), a, a1 => f2 =>
          asm.term.bang(b1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.App{q1, a1, b1}), b, b1 => f3 => f3(Bk.Term.App{q1, a1, b1}))(f2))(f1))(f)
    case Bk.Term.Sig{q, a, b}:
      asm.quan.bang(q1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Sig{q1, a, b}), q, q1 => f1 =>
        asm.term.bang(a1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Sig{q1, a1, b}), a, a1 => f2 =>
          asm.term.bang(b1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Sig{q1, a1, b1}), b, b1 => f3 => f3(Bk.Term.Sig{q1, a1, b1}))(f2))(f1))(f)
    case Bk.Term.Tup{q, a, b}:
      asm.quan.bang(q1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Tup{q1, a, b}), q, q1 => f1 =>
        asm.term.bang(a1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Tup{q1, a1, b}), a, a1 => f2 =>
          asm.term.bang(b1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Tup{q1, a1, b1}), b, b1 => f3 => f3(Bk.Term.Tup{q1, a1, b1}))(f2))(f1))(f)
    case Bk.Term.Prj{a}:
      asm.term.bang(a1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Prj{a1}), a, a1 => f1 => f1(Bk.Term.Prj{a1}))(f)
    case Bk.Term.Enu{ks}:
      asm.names.bang(ks1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Enu{ks1}), ks, ks1 => f1 => f1(Bk.Term.Enu{ks1}))(f)
    case Bk.Term.Lab{k}:
      asm.name.bang(k1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Lab{k1}), k, k1 => f1 => f1(Bk.Term.Lab{k1}))(f)
    case Bk.Term.Mat{k, a, b}:
      asm.name.bang(k1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Mat{k1, a, b}), k, k1 => f1 =>
        asm.term.bang(a1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Mat{k1, a1, b}), a, a1 => f2 =>
          asm.term.bang(b1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Mat{k1, a1, b1}), b, b1 => f3 => f3(Bk.Term.Mat{k1, a1, b1}))(f2))(f1))(f)
    case Bk.Term.Efq{}:
      f(Bk.Term.Efq{})
    case Bk.Term.Eql{a, b, c}:
      asm.term.bang(a1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Eql{a1, b, c}), a, a1 => f1 =>
        asm.term.bang(b1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Eql{a1, b1, c}), b, b1 => f2 =>
          asm.term.bang(c1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Eql{a1, b1, c1}), c, c1 => f3 => f3(Bk.Term.Eql{a1, b1, c1}))(f2))(f1))(f)
    case Bk.Term.Rfl{}:
      f(Bk.Term.Rfl{})
    case Bk.Term.Rwt{a, b, c}:
      asm.term.bang(a1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Rwt{a1, b, c}), a, a1 => f1 =>
        asm.term.bang(b1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Rwt{a1, b1, c}), b, b1 => f2 =>
          asm.term.bang(c1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Rwt{a1, b1, c1}), c, c1 => f3 => f3(Bk.Term.Rwt{a1, b1, c1}))(f2))(f1))(f)

def asm.fk.bang(-P: A.FK -> Type, k: A.FK, f: @+y: A.FK -> P(y)) -> P(k):
  match k:
    case A.FK.arg{}:
      f(A.FK.arg{})
    case A.FK.val{}:
      f(A.FK.val{})
    case A.FK.fun{}:
      f(A.FK.fun{})
    case A.FK.let{}:
      f(A.FK.let{})
    case A.FK.tupb{}:
      f(A.FK.tupb{})
    case A.FK.tupa{}:
      f(A.FK.tupa{})
    case A.FK.rwt{}:
      f(A.FK.rwt{})
    case A.FK.minb{}:
      f(A.FK.minb{})
    case A.FK.mina{}:
      f(A.FK.mina{})

def asm.af.bang(-P: A.AF -> Type, fr: A.AF, f: @+y: A.AF -> P(y)) -> P(fr):
  match fr:
    case A.AF{k, q, kn, a, b}:
      asm.fk.bang(k1 => (@+y: A.AF -> P(y)) -> P(A.AF{k1, q, kn, a, b}), k, k1 => f1 =>
        asm.quan.bang(q1 => (@+y: A.AF -> P(y)) -> P(A.AF{k1, q1, kn, a, b}), q, q1 => f2 =>
          asm.bool.bang(kn1 => (@+y: A.AF -> P(y)) -> P(A.AF{k1, q1, kn1, a, b}), kn, kn1 => f3 =>
            asm.term.bang(a1 => (@+y: A.AF -> P(y)) -> P(A.AF{k1, q1, kn1, a1, b}), a, a1 => f4 =>
              asm.term.bang(b1 => (@+y: A.AF -> P(y)) -> P(A.AF{k1, q1, kn1, a1, b1}), b, b1 => f5 => f5(A.AF{k1, q1, kn1, a1, b1}))(f4))(f3))(f2))(f1))(f)

def asm.afs.bang(-P: List<&2, A.AF> -> Type, fs: List<&2, A.AF>, f: @+y: List<&2, A.AF> -> P(y)) -> P(fs):
  match fs:
    case Nil{}:
      f(Nil{})
    case Con{fr, r}:
      asm.af.bang(fr1 => (@+y: List<&2, A.AF> -> P(y)) -> P(Con{fr1, r}), fr, fr1 => f1 =>
        asm.afs.bang(r1 => (@+y: List<&2, A.AF> -> P(y)) -> P(Con{fr1, r1}), r, r1 => f2 => f2(Con{fr1, r1}))(f1))(f)

def asm.as.bang(-P: A.AS -> Type, s: A.AS, f: @+y: A.AS -> P(y)) -> P(s):
  match s:
    case A.AS{ret, t, fs}:
      asm.bool.bang(r1 => (@+y: A.AS -> P(y)) -> P(A.AS{r1, t, fs}), ret, r1 => f1 =>
        asm.term.bang(t1 => (@+y: A.AS -> P(y)) -> P(A.AS{r1, t1, fs}), t, t1 => f2 =>
          asm.afs.bang(fs1 => (@+y: A.AS -> P(y)) -> P(A.AS{r1, t1, fs1}), fs, fs1 => f3 => f3(A.AS{r1, t1, fs1}))(f2))(f1))(f)

def asm.eq.bang(-A: Type, -a: A, -b: A, -G: Type, h: {a == b : A}) -> (@+e: {a == b : A} -> G) -> G:
  %h : (@+e: {a == _ : A} -> G) -> G
  f => f({==})

# a < b and b <= a: none
def asm.lt.abs(a: Nat, b: Nat, +h1: {Nat.is_lt(a, b) == True{} : Bool}, +h2: {Nat.is_le(b, a) == True{} : Bool}) -> Empty:
  match a b:
    case 0n 0n:
      K.bool.ff(Empty, h1)
    case 0n 1n+q:
      K.bool.ff(Empty, h2)
    case 1n+p 0n:
      K.bool.ff(Empty, h1)
    case 1n+p 1n+q:
      asm.lt.abs(p, q, h1, h2)

# the measure is below 0: none
def asm.lt0(a: Nat, +h: {Nat.is_lt(a, 0n) == True{} : Bool}) -> Empty:
  match a:
    case 0n:
      K.bool.ff(Empty, h)
    case 1n+p:
      K.bool.ff(Empty, h)

# a < b and b < 1 + c give a < c
def asm.lt.step(a: Nat, b: Nat, c: Nat, +h1: {Nat.is_lt(a, b) == True{} : Bool}, +h2: {Nat.is_lt(b, 1n+c) == True{} : Bool}) ->
  {Nat.is_lt(a, c) == True{} : Bool}:
  match a b c:
    case 0n 0n _:
      K.bool.ff({Nat.is_lt(0n, c) == True{} : Bool}, h1)
    case 1n+p 0n _:
      K.bool.ff({Nat.is_lt(1n+p, c) == True{} : Bool}, h1)
    case 0n 1n+q 0n:
      Empty.absurd({Nat.is_lt(0n, 0n) == True{} : Bool}, asm.lt0(q, h2))
    case 0n 1n+q 1n+r:
      {==}
    case 1n+p 1n+q 0n:
      Empty.absurd({Nat.is_lt(1n+p, 0n) == True{} : Bool}, asm.lt0(q, h2))
    case 1n+p 1n+q 1n+r:
      asm.lt.step(p, q, r, h1, h2)

# n < 1 + n
def asm.lt.succ(n: Nat) -> {Nat.is_lt(n, 1n+n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      asm.lt.succ(p)

# a <= a + b
def asm.le.add(+a: Nat, +b: Nat) -> {Nat.is_le(a, Nat.add(a, b)) == True{} : Bool}:
  asm.fromT(Nat.is_le(a, Nat.add(a, b)), N.le_add_r(a, b))

# the larger of a and b is at most c when both are
def asm.max.le(a: Nat, b: Nat, c: Nat, +ha: {Nat.is_le(a, c) == True{} : Bool}, +hb: {Nat.is_le(b, c) == True{} : Bool}) ->
  {Nat.is_le(Nat.max(a, b), c) == True{} : Bool}:
  match a b c:
    case 0n _ _:
      hb
    case 1n+p 0n _:
      ha
    case 1n+p 1n+q 0n:
      K.bool.ff({Nat.is_le(Nat.max(1n+p, 1n+q), 0n) == True{} : Bool}, ha)
    case 1n+p 1n+q 1n+r:
      asm.max.le(p, q, r, ha, hb)

# no canonical steps from no term
def asm.cs.none(n: Nat, +ds: List<&2, Bk.Def>) -> {C.CSteps(n, ds, None{}) == None{} : Maybe<Bk.Term>}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      {==}

# a + b canonical steps = a steps then b steps
def asm.cs.add(a: Nat, +b: Nat, +ds: List<&2, Bk.Def>, r: Maybe<Bk.Term>) ->
  {C.CSteps(Nat.add(a, b), ds, r) == C.CSteps(b, ds, C.CSteps(a, ds, r)) : Maybe<Bk.Term>}:
  match a r:
    case 0n _:
      {==}
    case 1n+p None{}:
      Equal.sym(Maybe<Bk.Term>, C.CSteps(b, ds, None{}), None{}, asm.cs.none(b, ds))
    case 1n+p Some{+w}:
      asm.cs.add(p, b, ds, C.CStep(ds, w))

# a stuck term has no further canonical steps
def asm.cs.none_ge(+k: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +cn: {C.CStep(ds, t) == None{} : Maybe<Bk.Term>}) ->
  {C.CSteps(1n+k, ds, Some{t}) == None{} : Maybe<Bk.Term>}:
  %Equal.sym(Maybe<Bk.Term>, C.CStep(ds, t), None{}, cn) : {C.CSteps(k, ds, _) == None{} : Maybe<Bk.Term>}
  asm.cs.none(k, ds)

# one more canonical step, at the end
def asm.cs.snoc(j: Nat, +ds: List<&2, Bk.Def>, r: Maybe<Bk.Term>, +t: Bk.Term, +u: Bk.Term,
  +h: {C.CSteps(j, ds, r) == Some{t} : Maybe<Bk.Term>}, +es: {C.CStep(ds, t) == Some{u} : Maybe<Bk.Term>}) ->
  {C.CSteps(1n+j, ds, r) == Some{u} : Maybe<Bk.Term>}:
  match j r:
    case 0n None{}:
      Empty.absurd({C.CSteps(1n, ds, None{}) == Some{u} : Maybe<Bk.Term>}, asm.tm.ne(t, h))
    case 0n Some{+w}:
      %Equal.sym(Bk.Term, w, t, asm.tm.inj(w, t, h)) : {C.CSteps(0n, ds, C.CStep(ds, _)) == Some{u} : Maybe<Bk.Term>}
      es
    case 1n+p None{}:
      Empty.absurd({C.CSteps(2n+p, ds, None{}) == Some{u} : Maybe<Bk.Term>}, asm.tm.ne(t, h))
    case 1n+p Some{+w}:
      asm.cs.snoc(p, ds, C.CStep(ds, w), t, u, h, es)

# the canonical steps from the start term give Eval's result
def asm.cs.eval(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +n: Nat) ->
  {Pg.Program.result(ds, C.CSteps(n, ds, Some{Pg.Program.start(i)})) == Pg.Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i))) :
    Maybe<&2, List<&2, Word(8n)>>}:
  +t = Pg.Program.start(i)
  +ec = C.term.is_eq_ok(C.Canon.term(t, 0n), t, C.canon.start(i))
  %ec : {Pg.Program.result(ds, C.CSteps(n, ds, Some{_})) == Pg.Program.result(ds, El.Eval.steps(n, ds, t)) : Maybe<&2, List<&2, Word(8n)>>}
  %Equal.sym(Maybe<Bk.Term>, C.CSteps(n, ds, Some{C.Canon.term(t, 0n)}), C.Canon.opt(El.Eval.steps(n, ds, t)), C.canon.steps(n, ds, t)) :
    {Pg.Program.result(ds, _) == Pg.Program.result(ds, El.Eval.steps(n, ds, t)) : Maybe<&2, List<&2, Word(8n)>>}
  C.canon.result(ds, El.Eval.steps(n, ds, t))

# a value has no canonical step
def asm.vals(b: Bool, +ds: List<&2, Bk.Def>, +t: Bk.Term, -o: List<&2, Word(8n)>, +eb: {El.Eval.vals(ds, t, False{}) == b : Bool},
  e: {Pg.Program.result.if(b, t) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) -> {C.CStep(ds, t) == None{} : Maybe<Bk.Term>}:
  match b:
    case True{}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), None{}, Me.eval.stops(ds, t, eb)) : {C.Canon.opt(_) == None{} : Maybe<Bk.Term>}
      {==}
    case False{}:
      Empty.absurd({C.CStep(ds, t) == None{} : Maybe<Bk.Term>}, asm.mb.ne(o, e))

def asm.cs.res_stuck(+ds: List<&2, Bk.Def>, r: Maybe<Bk.Term>, -o: List<&2, Word(8n)>,
  +e: {Pg.Program.result(ds, r) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, -G: Type,
  k: @+v: Bk.Term -> @+ek: {r == Some{v} : Maybe<Bk.Term>} -> @+cn: {C.CStep(ds, v) == None{} : Maybe<Bk.Term>} -> G) -> G:
  match r:
    case None{}:
      Empty.absurd(G, asm.mb.ne(o, e))
    case Some{+v}:
      k(v, {==}, asm.vals(El.Eval.vals(ds, v, False{}), ds, v, o, {==}, e))

# if 1+m canonical steps from t reach t2, and kk steps reach result o, then 1+m <= kk
def asm.cs.le_of_step(+m: Nat, +kk: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +t2: Bk.Term, -o: List<&2, Word(8n)>,
  +es: {C.CSteps(1n+m, ds, Some{t}) == Some{t2} : Maybe<Bk.Term>},
  +e: {Pg.Program.result(ds, C.CSteps(kk, ds, Some{t})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {Nat.is_le(1n+m, kk) == True{} : Bool}:
  asm.nat.cmp3(1n+m, kk, {Nat.is_le(1n+m, kk) == True{} : Bool},
    d => ed => (%ed : {Nat.is_le(1n+m, _) == True{} : Bool}; asm.le.of_add(1n+m, 1n+d)),
    eq => (%eq : {Nat.is_le(1n+m, _) == True{} : Bool}; asm.le.refl(1n+m)),
    d => ed => asm.cs.res_stuck(ds, C.CSteps(kk, ds, Some{t}), o, e, {Nat.is_le(1n+m, kk) == True{} : Bool},
      v => ek => cn => (
        +h1 = Equal.trans(Maybe<Bk.Term>, C.CSteps(1n+m, ds, Some{t}), C.CSteps(Nat.add(kk, 1n+d), ds, Some{t}), None{},
          Equal.cong(Nat, Maybe<Bk.Term>, z => C.CSteps(z, ds, Some{t}), 1n+m, Nat.add(kk, 1n+d), Equal.sym(Nat, Nat.add(kk, 1n+d), 1n+m, ed)),
          Equal.trans(Maybe<Bk.Term>, C.CSteps(Nat.add(kk, 1n+d), ds, Some{t}), C.CSteps(1n+d, ds, C.CSteps(kk, ds, Some{t})), None{},
            asm.cs.add(kk, 1n+d, ds, Some{t}),
            (%Equal.sym(Maybe<Bk.Term>, C.CSteps(kk, ds, Some{t}), Some{v}, ek) : {C.CSteps(1n+d, ds, _) == None{} : Maybe<Bk.Term>};
              asm.cs.none_ge(d, ds, v, cn))))
        Empty.absurd({Nat.is_le(1n+m, kk) == True{} : Bool},
          asm.tm.ne(t2, Equal.trans(Maybe<Bk.Term>, None{}, C.CSteps(1n+m, ds, Some{t}), Some{t2},
            Equal.sym(Maybe<Bk.Term>, C.CSteps(1n+m, ds, Some{t}), None{}, h1), es))))))

# if m canonical steps reach stuck u, and kk steps reach result o, then result(u) == Some{o}
def asm.cs.halt_eq(+m: Nat, +kk: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, +o: List<&2, Word(8n)>,
  +em: {C.CSteps(m, ds, Some{t}) == Some{u} : Maybe<Bk.Term>},
  +cn: {C.CStep(ds, u) == None{} : Maybe<Bk.Term>},
  +e: {Pg.Program.result(ds, C.CSteps(kk, ds, Some{t})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {Pg.Program.result(ds, Some{u}) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  asm.nat.cmp3(m, kk, {Pg.Program.result(ds, Some{u}) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
    d => ed => (
      +h1 = Equal.trans(Maybe<Bk.Term>, C.CSteps(kk, ds, Some{t}), C.CSteps(Nat.add(m, 1n+d), ds, Some{t}), None{},
        Equal.cong(Nat, Maybe<Bk.Term>, z => C.CSteps(z, ds, Some{t}), kk, Nat.add(m, 1n+d), Equal.sym(Nat, Nat.add(m, 1n+d), kk, ed)),
        Equal.trans(Maybe<Bk.Term>, C.CSteps(Nat.add(m, 1n+d), ds, Some{t}), C.CSteps(1n+d, ds, C.CSteps(m, ds, Some{t})), None{},
          asm.cs.add(m, 1n+d, ds, Some{t}),
          (%Equal.sym(Maybe<Bk.Term>, C.CSteps(m, ds, Some{t}), Some{u}, em) : {C.CSteps(1n+d, ds, _) == None{} : Maybe<Bk.Term>};
            asm.cs.none_ge(d, ds, u, cn))))
      +hn = Equal.trans(Maybe<&2, List<&2, Word(8n)>>, None{}, Pg.Program.result(ds, C.CSteps(kk, ds, Some{t})), Some{o},
        Equal.cong(Maybe<Bk.Term>, Maybe<&2, List<&2, Word(8n)>>, z => Pg.Program.result(ds, z), None{}, C.CSteps(kk, ds, Some{t}),
          Equal.sym(Maybe<Bk.Term>, C.CSteps(kk, ds, Some{t}), None{}, h1)), e)
      Empty.absurd({Pg.Program.result(ds, Some{u}) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}, asm.mb.ne(o, hn))),
    eq => (
      +h1 = Equal.trans(Maybe<Bk.Term>, Some{u}, C.CSteps(m, ds, Some{t}), C.CSteps(kk, ds, Some{t}),
        Equal.sym(Maybe<Bk.Term>, C.CSteps(m, ds, Some{t}), Some{u}, em),
        Equal.cong(Nat, Maybe<Bk.Term>, z => C.CSteps(z, ds, Some{t}), m, kk, eq))
      Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.result(ds, Some{u}), Pg.Program.result(ds, C.CSteps(kk, ds, Some{t})), Some{o},
        Equal.cong(Maybe<Bk.Term>, Maybe<&2, List<&2, Word(8n)>>, z => Pg.Program.result(ds, z), Some{u}, C.CSteps(kk, ds, Some{t}), h1), e)),
    d => ed => asm.cs.res_stuck(ds, C.CSteps(kk, ds, Some{t}), o, e, {Pg.Program.result(ds, Some{u}) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
      v => ek => cnv => (
        +h1 = Equal.trans(Maybe<Bk.Term>, C.CSteps(m, ds, Some{t}), C.CSteps(Nat.add(kk, 1n+d), ds, Some{t}), None{},
          Equal.cong(Nat, Maybe<Bk.Term>, z => C.CSteps(z, ds, Some{t}), m, Nat.add(kk, 1n+d), Equal.sym(Nat, Nat.add(kk, 1n+d), m, ed)),
          Equal.trans(Maybe<Bk.Term>, C.CSteps(Nat.add(kk, 1n+d), ds, Some{t}), C.CSteps(1n+d, ds, C.CSteps(kk, ds, Some{t})), None{},
            asm.cs.add(kk, 1n+d, ds, Some{t}),
            (%Equal.sym(Maybe<Bk.Term>, C.CSteps(kk, ds, Some{t}), Some{v}, ek) : {C.CSteps(1n+d, ds, _) == None{} : Maybe<Bk.Term>};
              asm.cs.none_ge(d, ds, v, cnv))))
        Empty.absurd({Pg.Program.result(ds, Some{u}) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
          asm.tm.ne(u, Equal.trans(Maybe<Bk.Term>, None{}, C.CSteps(m, ds, Some{t}), Some{u},
            Equal.sym(Maybe<Bk.Term>, C.CSteps(m, ds, Some{t}), None{}, h1), em))))))

# The outcomes of a round and of the loop
# ---------------------------------------

# the loop: Mach.code's while
def Asm.loop() -> Cr.Cir.Stmt:
  Mc.M.while(Mc.M.c(1), Mc.Mach.round())

# what a round needs of its state: MInv and what am.ok asks but the focus' flag
def Asm.J(+x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS) -> Bool:
  R.MInv(x, st, s) && A.AS.ok0(Hp.Cx.ds(x), s)

# a pair of facts, as Data (Base's & is a Type)
def Asm.P2(-A: Data, -B: Data) -> Data:
  Sigma<&2, &2, A, _ => B>

# a round went on to u by an admin move from st, s
def Asm.Adm(+x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS, +u: Cr.Cir.State) -> Type:
  Sigma<&2, &2, A.AS, s2 => Asm.P2({Asm.J(x, u, s2) == True{} : Bool},
    Asm.P2({Mv.Next.mem(x, st, s, u) == True{} : Bool},
      Asm.P2({A.AS.term(s2) == A.AS.term(s) : Bk.Term}, {Nat.is_lt(A.AS.w(s2), A.AS.w(s)) == True{} : Bool})))>

def Asm.StpB(+ds: List<&2, Bk.Def>, +t: Bk.Term, +t2: Bk.Term, -m: Nat) -> Data:
  {C.CSteps(1n+m, ds, Some{t}) == Some{t2} : Maybe<Bk.Term>}

# or by (1 + m) canonical steps of AS.term(s)
def Asm.Stp(+x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS, +u: Cr.Cir.State) -> Type:
  Sigma<&2, &2, A.AS, s2 => Asm.P2({Asm.J(x, u, s2) == True{} : Bool},
    Asm.P2({Mv.Next.mem(x, st, s, u) == True{} : Bool},
      Sigma<&2, &2, Nat, Asm.StpB(Hp.Cx.ds(x), A.AS.term(s), A.AS.term(s2))>))>

def Asm.Rnd(+x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS, +u: Cr.Cir.State) -> Type:
  Or(Asm.Adm(x, st, s, u), Asm.Stp(x, st, s, u))

# a halt at a stuck term u: with 0, its result is the output's bytes; with 2, no result
def Asm.HR0(+ds: List<&2, Bk.Def>, +u: Bk.Term, +k: U32, +st2: Cr.Cir.State) -> Type:
  Or(Asm.P2({k == 0 : U32}, Asm.P2({C.CStep(ds, u) == None{} : Maybe<Bk.Term>},
      {Pg.Program.result(ds, Some{u}) == Some{List.reverse(&2, Word(8n), Lg.St.out(st2))} : Maybe<&2, List<&2, Word(8n)>>})),
    Asm.P2({k == 2 : U32}, Asm.P2({C.CStep(ds, u) == None{} : Maybe<Bk.Term>},
      {Pg.Program.result(ds, Some{u}) == None{} : Maybe<&2, List<&2, Word(8n)>>})))

# a round from the term t halted with k after m canonical steps reaching stuck u
def Asm.HR(+ds: List<&2, Bk.Def>, +t: Bk.Term, +k: U32, +st2: Cr.Cir.State) -> Type:
  &m:Nat -> &u:Bk.Term -> {C.CSteps(m, ds, Some{t}) == Some{u} : Maybe<Bk.Term>} & Asm.HR0(ds, u, k, st2)

# the loop from the term t halted with k: with 0, some canonical steps from t
# reach the output's bytes; else k is 2
def Asm.HE(+ds: List<&2, Bk.Def>, +t: Bk.Term, +k: U32, +st2: Cr.Cir.State) -> Type:
  Or(Asm.P2({k == 0 : U32}, Sigma<&2, &2, Nat, n => {Pg.Program.result(ds, C.CSteps(n, ds, Some{t})) ==
    Some{List.reverse(&2, Word(8n), Lg.St.out(st2))} : Maybe<&2, List<&2, Word(8n)>>}>), {k == 2 : U32})

# what a run of the loop gives at any fuel: never next or br, a halt with H,
# out of memory or of fuel; never a trap
def Asm.Ps(o: Cr.Cir.Out, H: U32 -> Cr.Cir.State -> Type) -> Type:
  match o:
    case Cr.Cir.Out.next{_}:
      Empty
    case Cr.Cir.Out.br{_, _}:
      Empty
    case Cr.Cir.Out.halt{s, st}:
      H(s, st)
    case Cr.Cir.Out.out_of_memory{}:
      Unit
    case Cr.Cir.Out.trap{}:
      Empty
    case Cr.Cir.Out.not_done{}:
      Unit

def Asm.Oom(m: Bool) -> Data:
  match m:
    case True{}:
      Empty
    case False{}:
      Unit

# the end of a run that gives the bytes o, or (when m is False) runs out of
# memory
def Asm.Good(+m: Bool, +o: List<&2, Word(8n)>, r: Cr.Cir.Out) -> Data:
  match r:
    case Cr.Cir.Out.next{_}:
      Empty
    case Cr.Cir.Out.br{_, _}:
      Empty
    case Cr.Cir.Out.halt{s, st}:
      Asm.P2({s == 0 : U32}, {List.reverse(&2, Word(8n), Lg.St.out(st)) == o : List<&2, Word(8n)>})
    case Cr.Cir.Out.out_of_memory{}:
      Asm.Oom(m)
    case Cr.Cir.Out.trap{}:
      Empty
    case Cr.Cir.Out.not_done{}:
      Empty

def Asm.Nd(o: Cr.Cir.Out) -> Type:
  match o:
    case Cr.Cir.Out.not_done{}:
      Empty
    case _:
      Unit

# an outcome that ended is not out of fuel
def asm.nd(-o: Cr.Cir.Out, e: {o == Cr.Cir.Out.not_done{} : Cr.Cir.Out}, u: Asm.Nd(o)) -> Empty:
  %e : Asm.Nd(_)
  u

def asm.ps.wk(o: Cr.Cir.Out, -H1: U32 -> Cr.Cir.State -> Type, -H2: U32 -> Cr.Cir.State -> Type, h: Asm.Ps(o, H1),
  hh: @s: U32 -> @st: Cr.Cir.State -> H1(s, st) -> H2(s, st)) -> Asm.Ps(o, H2):
  match o:
    case Cr.Cir.Out.next{_}:
      h
    case Cr.Cir.Out.br{_, _}:
      h
    case Cr.Cir.Out.halt{s, st}:
      hh(s, st, h)
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      h
    case Cr.Cir.Out.not_done{}:
      Unit{}

# what the loop gives, then more: the same, as the loop never goes on
def asm.ps.then(o: Cr.Cir.Out, -k: Cr.Cir.State -> Cr.Cir.Out, -H: U32 -> Cr.Cir.State -> Type, h: Asm.Ps(o, H)) ->
  Asm.Ps(Cr.Cir.exec.then(o, k), H):
  match o:
    case Cr.Cir.Out.next{st}:
      Empty.absurd(Asm.Ps(k(st), H), h)
    case Cr.Cir.Out.br{_, _}:
      h
    case Cr.Cir.Out.halt{s, st}:
      h
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      h
    case Cr.Cir.Out.not_done{}:
      Unit{}

def asm.good.then(+m: Bool, -o: List<&2, Word(8n)>, r: Cr.Cir.Out, -k: Cr.Cir.State -> Cr.Cir.Out, g: Asm.Good(m, o, r)) ->
  Asm.Good(m, o, Cr.Cir.exec.then(r, k)):
  match r:
    case Cr.Cir.Out.next{st}:
      Empty.absurd(Asm.Good(m, o, k(st)), g)
    case Cr.Cir.Out.br{_, _}:
      g
    case Cr.Cir.Out.halt{s, st}:
      g
    case Cr.Cir.Out.out_of_memory{}:
      g
    case Cr.Cir.Out.trap{}:
      g
    case Cr.Cir.Out.not_done{}:
      g

# a good end ended
def asm.good.done(+m: Bool, -o: List<&2, Word(8n)>, r: Cr.Cir.Out, g: Asm.Good(m, o, r)) -> {Lg.Out.done(r) == True{} : Bool}:
  match r:
    case Cr.Cir.Out.next{_}:
      {==}
    case Cr.Cir.Out.br{_, _}:
      {==}
    case Cr.Cir.Out.halt{_, _}:
      {==}
    case Cr.Cir.Out.out_of_memory{}:
      {==}
    case Cr.Cir.Out.trap{}:
      {==}
    case Cr.Cir.Out.not_done{}:
      Empty.absurd({Lg.Out.done(Cr.Cir.Out.not_done{}) == True{} : Bool}, g)

# The round
# ---------

# a round's halt at stuck term u, by its result r: HR0
def asm.hr0.res(r: Maybe<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +u: Bk.Term, +k: U32, +j: U32, +out: List<&2, Word(8n)>,
  +st2: Cr.Cir.State, +er: {Pg.Program.result(ds, Some{u}) == r : Maybe<&2, List<&2, Word(8n)>>}, +ek: {k == j : U32},
  +cn: {C.CStep(ds, u) == None{} : Maybe<Bk.Term>}, +ar: {A.AO.res(j, r, out) == True{} : Bool},
  +hr: {Bool.or(Bool.not(U32.is_eq(j, 0)), Sd.Name.is_eq(List.reverse(&2, Word(8n), Lg.St.out(st2)), out)) == True{} : Bool}) ->
  Asm.HR0(ds, u, k, st2):
  match r:
    case Some{+bs}:
      +e0 = SB.U32.eq(j, 0, K.bool.and_l(U32.is_eq(j, 0), Sd.Name.is_eq(bs, out), ar))
      +eb = asm.name.ok(bs, out, K.bool.and_r(U32.is_eq(j, 0), Sd.Name.is_eq(bs, out), ar))
      +hn = {(%e0 : {Bool.or(Bool.not(U32.is_eq(_, 0)), Sd.Name.is_eq(List.reverse(&2, Word(8n), Lg.St.out(st2)), out)) == True{} : Bool}; hr) :
        {Sd.Name.is_eq(List.reverse(&2, Word(8n), Lg.St.out(st2)), out) == True{} : Bool}}
      +eo = asm.name.ok(List.reverse(&2, Word(8n), Lg.St.out(st2)), out, hn)
      +ex = Equal.trans(List<&2, Word(8n)>, bs, out, List.reverse(&2, Word(8n), Lg.St.out(st2)), eb,
        Equal.sym(List<&2, Word(8n)>, List.reverse(&2, Word(8n), Lg.St.out(st2)), out, eo))
      Inl{(Equal.trans(U32, k, j, 0, ek, e0), (cn, Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.result(ds, Some{u}), Some{bs},
        Some{List.reverse(&2, Word(8n), Lg.St.out(st2))}, er,
        Equal.cong(List<&2, Word(8n)>, Maybe<&2, List<&2, Word(8n)>>, z => Some{z}, bs, List.reverse(&2, Word(8n), Lg.St.out(st2)), ex))))}
    case None{}:
      Inr{(Equal.trans(U32, k, j, 2, ek, SB.U32.eq(j, 2, ar)), (cn, er))}

# an admin move or a (1+m)-step move, by AO.ok_at's choice
def asm.rnd.pick(+x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS, +s2: A.AS, +u: Cr.Cir.State, +m: Nat,
  +j2: {Asm.J(x, u, s2) == True{} : Bool}, +rm: {Mv.Next.mem(x, st, s, u) == True{} : Bool},
  c: Or({A.AO.adm(s, s2) == True{} : Bool}, {C.Tm.is(C.CSteps(1n+m, Hp.Cx.ds(x), Some{A.AS.term(s)}), A.AS.term(s2)) == True{} : Bool})) ->
  Asm.Rnd(x, st, s, u):
  match c:
    case Inl{+ha}:
      +eq = C.term.is_eq_ok(A.AS.term(s2), A.AS.term(s),
        K.bool.and_l(C.Term.is_eq(A.AS.term(s2), A.AS.term(s)), Nat.is_lt(A.AS.w(s2), A.AS.w(s)), ha))
      Inl{(s2, (j2, (rm, (eq, K.bool.and_r(C.Term.is_eq(A.AS.term(s2), A.AS.term(s)), Nat.is_lt(A.AS.w(s2), A.AS.w(s)), ha)))))}
    case Inr{+hb}:
      Inr{(s2, (j2, (rm, (m, asm.tm.is(C.CSteps(1n+m, Hp.Cx.ds(x), Some{A.AS.term(s)}), A.AS.term(s2), hb)))))}

def asm.rnd.next.go(+x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS, +u: Cr.Cir.State, +s2: A.AS, +m: Nat,
  +ok: {A.AO.ok_at(m, Hp.Cx.ds(x), s, A.AO.next{s2}) == True{} : Bool},
  +hm: {R.MInv(x, u, s2) && Mv.Next.mem(x, st, s, u) == True{} : Bool}) -> Asm.Rnd(x, st, s, u):
  +ds = Hp.Cx.ds(x)
  +rel = Bool.or(A.AO.adm(s, s2), C.Tm.is(C.CSteps(1n+m, ds, Some{A.AS.term(s)}), A.AS.term(s2)))
  +iv2 = K.bool.and_l(R.MInv(x, u, s2), Mv.Next.mem(x, st, s, u), hm)
  +rm = K.bool.and_r(R.MInv(x, u, s2), Mv.Next.mem(x, st, s, u), hm)
  +j2 = K.bool.and_i(R.MInv(x, u, s2), A.AS.ok0(ds, s2), iv2, K.bool.and_l(A.AS.ok0(ds, s2), rel, ok))
  +hr = K.bool.and_r(A.AS.ok0(ds, s2), rel, ok)
  asm.rnd.pick(x, st, s, s2, u, m, j2, rm, asm.or(A.AO.adm(s, s2), C.Tm.is(C.CSteps(1n+m, ds, Some{A.AS.term(s)}), A.AS.term(s2)), hr))

def asm.rnd.next.p2(+x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS, +u: Cr.Cir.State, +s2: A.AS,
  p2: A.AO.ok_multi(Hp.Cx.ds(x), s, A.AO.next{s2}) & {R.MInv(x, u, s2) && Mv.Next.mem(x, st, s, u) == True{} : Bool}) -> Asm.Rnd(x, st, s, u):
  match p2:
    case Tuple{Tuple{m0, ok0}, hm}:
      asm.nat.bang(m => {A.AO.ok_at(m, Hp.Cx.ds(x), s, A.AO.next{s2}) == True{} : Bool} ->
        {R.MInv(x, u, s2) && Mv.Next.mem(x, st, s, u) == True{} : Bool} -> Asm.Rnd(x, st, s, u),
        m0, m => ok1 => hm1 => asm.eq.bang(Bool, A.AO.ok_at(m, Hp.Cx.ds(x), s, A.AO.next{s2}), True{}, Asm.Rnd(x, st, s, u), ok1)(ok2 =>
          asm.eq.bang(Bool, R.MInv(x, u, s2) && Mv.Next.mem(x, st, s, u), True{}, Asm.Rnd(x, st, s, u), hm1)(hm2 =>
            asm.rnd.next.go(x, st, s, u, s2, m, ok2, hm2))))(ok0, hm)

# a round that goes on: from NextM, an admin move or a (1+m)-step move
def asm.rnd.next(+x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS, +u: Cr.Cir.State, h: Mv.NextM(x, st, s, u)) -> Asm.Rnd(x, st, s, u):
  match h:
    case Tuple{s2_0, p1}:
      asm.as.bang(s2 => (A.AO.ok_multi(Hp.Cx.ds(x), s, A.AO.next{s2}) & {R.MInv(x, u, s2) && Mv.Next.mem(x, st, s, u) == True{} : Bool}) ->
        Asm.Rnd(x, st, s, u), s2_0, s2 => p2 => asm.rnd.next.p2(x, st, s, u, s2, p2))(p1)

def asm.rnd.halt.at(r: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, +t: Bk.Term, +m: Nat, +k: U32, +out: List<&2, Word(8n)>, +st2: Cr.Cir.State,
  +er: {C.CSteps(m, ds, Some{t}) == r : Maybe<Bk.Term>},
  +ok: {A.AO.halt_at(ds, k, out, r) == True{} : Bool},
  +hh: {Mv.Halt.is(A.AO.halt{k, out}, k, st2) == True{} : Bool}) -> Asm.HR(ds, t, k, st2):
  match r:
    case None{}:
      K.bool.ff(Asm.HR(ds, t, k, st2), ok)
    case Some{+u}:
      +ho = Bool.or(Bool.not(U32.is_eq(k, 0)), Sd.Name.is_eq(List.reverse(&2, Word(8n), Lg.St.out(st2)), out))
      +rs = A.AO.res(k, Pg.Program.result(ds, Some{u}), out)
      (m, (u, (er, asm.hr0.res(Pg.Program.result(ds, Some{u}), ds, u, k, k, out, st2, {==}, {==},
        asm.tm.none(C.CStep(ds, u), K.bool.and_l(C.Tm.none(C.CStep(ds, u)), rs, ok)),
        K.bool.and_r(C.Tm.none(C.CStep(ds, u)), rs, ok),
        K.bool.and_r(U32.is_eq(k, k), ho, hh)))))

def asm.rnd.halt.p2(+ds: List<&2, Bk.Def>, +s: A.AS, +k: U32, +st2: Cr.Cir.State, +out: List<&2, Word(8n)>,
  p2: A.AO.ok_multi(ds, s, A.AO.halt{k, out}) & {Mv.Halt.is(A.AO.halt{k, out}, k, st2) == True{} : Bool}) ->
  Asm.HR(ds, A.AS.term(s), k, st2):
  match p2:
    case Tuple{Tuple{m0, ok0}, hh}:
      asm.nat.bang(m => {A.AO.ok_at(m, ds, s, A.AO.halt{k, out}) == True{} : Bool} ->
        {Mv.Halt.is(A.AO.halt{k, out}, k, st2) == True{} : Bool} -> Asm.HR(ds, A.AS.term(s), k, st2),
        m0, m => ok1 => hh1 => asm.eq.bang(Bool, A.AO.ok_at(m, ds, s, A.AO.halt{k, out}), True{}, Asm.HR(ds, A.AS.term(s), k, st2), ok1)(ok2 =>
          asm.eq.bang(Bool, Mv.Halt.is(A.AO.halt{k, out}, k, st2), True{}, Asm.HR(ds, A.AS.term(s), k, st2), hh1)(hh2 =>
            asm.rnd.halt.at(C.CSteps(m, ds, Some{A.AS.term(s)}), ds, A.AS.term(s), m, k, out, st2, {==}, ok2, hh2))))(ok0, hh)

# a round that halts: from HaltM, m steps to stuck u
def asm.rnd.halt(+x: Hp.Cx, +s: A.AS, +k: U32, +st2: Cr.Cir.State, h: Mv.HaltM(x, s, k, st2)) ->
  Asm.HR(Hp.Cx.ds(x), A.AS.term(s), k, st2):
  match h:
    case Tuple{out0, p1}:
      asm.name.bang(out => (A.AO.ok_multi(Hp.Cx.ds(x), s, A.AO.halt{k, out}) & {Mv.Halt.is(A.AO.halt{k, out}, k, st2) == True{} : Bool}) ->
        Asm.HR(Hp.Cx.ds(x), A.AS.term(s), k, st2), out0, out => p2 => asm.rnd.halt.p2(Hp.Cx.ds(x), s, k, st2, out, p2))(p1)

# a round from a state of J: an admin move, a (1+m)-step move, or a halt as HR
# says; out of memory only below its Budget
def asm.rnd(+x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS, +j: {Asm.J(x, st, s) == True{} : Bool}) ->
  Lg.Tot.with(Mc.Mach.funcs(), Mc.Mach.round(), st, Me.Budget(x, st, s), u => Asm.Rnd(x, st, s, u),
    k => st2 => Asm.HR(Hp.Cx.ds(x), A.AS.term(s), k, st2)):
  +ds = Hp.Cx.ds(x)
  +iv = K.bool.and_l(R.MInv(x, st, s), A.AS.ok0(ds, s), j)
  +ok0 = K.bool.and_r(R.MInv(x, st, s), A.AS.ok0(ds, s), j)
  Lg.tot.wk.go(Mc.Mach.funcs(), False{}, Mc.Mach.round(), st, Me.Budget(x, st, s), Me.Budget(x, st, s),
    Mv.NextM(x, st, s), u => Asm.Rnd(x, st, s, u),
    Mv.HaltM(x, s), k => st2 => Asm.HR(ds, A.AS.term(s), k, st2), LgP.lg.le_refl(Me.Budget(x, st, s)),
    +u => h => asm.rnd.next(x, st, s, u, h),
    +k => +st2 => h => asm.rnd.halt(x, s, k, st2, h),
    Mv.round.sim([Mc.Fn.cg_dispatch.empty()], x, st, s, iv, ok0))

# The loop gives what Eval gives
# ------------------------------

def asm.he.of.h0(+ds: List<&2, Bk.Def>, +t: Bk.Term, -k: U32, -st2: Cr.Cir.State, +m: Nat, +u: Bk.Term,
  +em2: {C.CSteps(m, ds, Some{t}) == Some{u} : Maybe<Bk.Term>}, h0: Asm.HR0(ds, u, k, st2)) -> Asm.HE(ds, t, k, st2):
  match h0:
    case Inl{y}:
      (e0, r) = y
      (_, er) = r
      Inl{(e0, (m, (%Equal.sym(Maybe<Bk.Term>, C.CSteps(m, ds, Some{t}), Some{u}, em2) :
        {Pg.Program.result(ds, _) == Some{List.reverse(&2, Word(8n), Lg.St.out(st2))} : Maybe<&2, List<&2, Word(8n)>>}; er)))}
    case Inr{y}:
      (e2, _) = y
      Inr{e2}

def asm.he.of.u(+ds: List<&2, Bk.Def>, +t: Bk.Term, -k: U32, -st2: Cr.Cir.State, +m: Nat, +u: Bk.Term,
  p4: {C.CSteps(m, ds, Some{t}) == Some{u} : Maybe<Bk.Term>} & Asm.HR0(ds, u, k, st2)) -> Asm.HE(ds, t, k, st2):
  match p4:
    case Tuple{em, h0}:
      asm.eq.bang(Maybe<Bk.Term>, C.CSteps(m, ds, Some{t}), Some{u}, Asm.HE(ds, t, k, st2), em)(em2 =>
        asm.he.of.h0(ds, t, k, st2, m, u, em2, h0))

def asm.he.of.m(+ds: List<&2, Bk.Def>, +t: Bk.Term, -k: U32, -st2: Cr.Cir.State, +m: Nat,
  p2: &u:Bk.Term -> {C.CSteps(m, ds, Some{t}) == Some{u} : Maybe<Bk.Term>} & Asm.HR0(ds, u, k, st2)) -> Asm.HE(ds, t, k, st2):
  match p2:
    case Tuple{u0, p3}:
      asm.term.bang(u => ({C.CSteps(m, ds, Some{t}) == Some{u} : Maybe<Bk.Term>} & Asm.HR0(ds, u, k, st2)) -> Asm.HE(ds, t, k, st2),
        u0, u => p4 => asm.he.of.u(ds, t, k, st2, m, u, p4))(p3)

# HR gives HE
def asm.he.of(+ds: List<&2, Bk.Def>, +t: Bk.Term, -k: U32, -st2: Cr.Cir.State, h: Asm.HR(ds, t, k, st2)) -> Asm.HE(ds, t, k, st2):
  match h:
    case Tuple{m0, p1}:
      asm.nat.bang(m => (&u:Bk.Term -> {C.CSteps(m, ds, Some{t}) == Some{u} : Maybe<Bk.Term>} & Asm.HR0(ds, u, k, st2)) -> Asm.HE(ds, t, k, st2),
        m0, m => p2 => asm.he.of.m(ds, t, k, st2, m, p2))(p1)

# HE after (1+m) canonical steps gives HE before them
def asm.he.step(+ds: List<&2, Bk.Def>, +t: Bk.Term, +t2: Bk.Term, +m: Nat,
  +es: {C.CSteps(1n+m, ds, Some{t}) == Some{t2} : Maybe<Bk.Term>}, -k: U32, -st2: Cr.Cir.State,
  h: Asm.HE(ds, t2, k, st2)) -> Asm.HE(ds, t, k, st2):
  match h:
    case Inl{y}:
      (e0, r) = y
      (+n, en) = r
      +ea = Equal.trans(Maybe<Bk.Term>, C.CSteps(Nat.add(1n+m, n), ds, Some{t}), C.CSteps(n, ds, C.CSteps(1n+m, ds, Some{t})),
        C.CSteps(n, ds, Some{t2}), asm.cs.add(1n+m, n, ds, Some{t}),
        Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, z => C.CSteps(n, ds, z), C.CSteps(1n+m, ds, Some{t}), Some{t2}, es))
      Inl{(e0, (Nat.add(1n+m, n), (%Equal.sym(Maybe<Bk.Term>, C.CSteps(Nat.add(1n+m, n), ds, Some{t}), C.CSteps(n, ds, Some{t2}), ea) :
        {Pg.Program.result(ds, _) == Some{List.reverse(&2, Word(8n), Lg.St.out(st2))} : Maybe<&2, List<&2, Word(8n)>>}; en)))}
    case Inr{e2}:
      Inr{e2}

# after a round that goes on, the loop from there, by ih
def asm.post.next(+p: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS, +u: Cr.Cir.State, rn: Asm.Rnd(x, st, s, u),
  ih: @s2: A.AS -> {Asm.J(x, u, s2) == True{} : Bool} ->
    Asm.Ps(Cr.Cir.exec.with(p, Mc.Mach.funcs(), Asm.loop(), u), k => st2 => Asm.HE(Hp.Cx.ds(x), A.AS.term(s2), k, st2))) ->
  Asm.Ps(Cr.Cir.exec.with(p, Mc.Mach.funcs(), Asm.loop(), u), k => st2 => Asm.HE(Hp.Cx.ds(x), A.AS.term(s), k, st2)):
  match rn:
    case Inl{ad}:
      (+s2, r1) = ad
      (+j2, r2) = r1
      (_, r3) = r2
      (+eq, _) = r3
      %eq : Asm.Ps(Cr.Cir.exec.with(p, Mc.Mach.funcs(), Asm.loop(), u), k => st2 => Asm.HE(Hp.Cx.ds(x), _, k, st2))
      ih(s2, j2)
    case Inr{sp}:
      (+s2, r1) = sp
      (+j2, r2) = r1
      (_, r3) = r2
      (+m, +es) = r3
      asm.ps.wk(Cr.Cir.exec.with(p, Mc.Mach.funcs(), Asm.loop(), u), k => st2 => Asm.HE(Hp.Cx.ds(x), A.AS.term(s2), k, st2),
        k => st2 => Asm.HE(Hp.Cx.ds(x), A.AS.term(s), k, st2), ih(s2, j2),
        k => st2 => h => asm.he.step(Hp.Cx.ds(x), A.AS.term(s), A.AS.term(s2), m, es, k, st2, h))

# the loop after a round with the outcome r
def asm.post.go(r: Cr.Cir.Out, +p: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS,
  a: Or({r == Cr.Cir.Out.not_done{} : Cr.Cir.Out}, Lg.Ok(r, Lg.Lim(st), Me.Budget(x, st, s), u => Asm.Rnd(x, st, s, u),
    k => st2 => Asm.HR(Hp.Cx.ds(x), A.AS.term(s), k, st2))),
  ih: @u: Cr.Cir.State -> @s2: A.AS -> {Asm.J(x, u, s2) == True{} : Bool} ->
    Asm.Ps(Cr.Cir.exec.with(p, Mc.Mach.funcs(), Asm.loop(), u), k => st2 => Asm.HE(Hp.Cx.ds(x), A.AS.term(s2), k, st2))) ->
  Asm.Ps(Cr.Cir.exec.then(Cr.Cir.exec.no_br(r), t => Cr.Cir.exec.with(p, Mc.Mach.funcs(), Asm.loop(), t)), k => st2 => Asm.HE(Hp.Cx.ds(x), A.AS.term(s), k, st2)):
  match r:
    case Cr.Cir.Out.next{+u}:
      match a:
        case Inl{e}:
          Empty.absurd(Asm.Ps(Cr.Cir.exec.with(p, Mc.Mach.funcs(), Asm.loop(), u), k => st2 => Asm.HE(Hp.Cx.ds(x), A.AS.term(s), k, st2)),
            asm.nd(Cr.Cir.Out.next{u}, e, Unit{}))
        case Inr{rn}:
          asm.post.next(p, x, st, s, u, rn, s2 => j2 => ih(u, s2, j2))
    case Cr.Cir.Out.br{+d, +u}:
      match a:
        case Inl{e}:
          asm.nd(Cr.Cir.Out.br{d, u}, e, Unit{})
        case Inr{z}:
          z
    case Cr.Cir.Out.halt{+k, +st2}:
      match a:
        case Inl{e}:
          Empty.absurd(Asm.HE(Hp.Cx.ds(x), A.AS.term(s), k, st2), asm.nd(Cr.Cir.Out.halt{k, st2}, e, Unit{}))
        case Inr{hr}:
          asm.he.of(Hp.Cx.ds(x), A.AS.term(s), k, st2, hr)
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      match a:
        case Inl{e}:
          asm.nd(Cr.Cir.Out.trap{}, e, Unit{})
        case Inr{z}:
          z
    case Cr.Cir.Out.not_done{}:
      Unit{}

# the loop, from a state of J, halts only as HE says, at any fuel: by
# induction on the fuel
def asm.post(+f: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS, +j: {Asm.J(x, st, s) == True{} : Bool}) ->
  Asm.Ps(Cr.Cir.exec.with(f, Mc.Mach.funcs(), Asm.loop(), st), k => st2 => Asm.HE(Hp.Cx.ds(x), A.AS.term(s), k, st2)):
  match f:
    case 0n:
      Unit{}
    case 1n+p:
      asm.post.go(Cr.Cir.exec.with(p, Mc.Mach.funcs(), Mc.Mach.round(), st), p, x, st, s,
        Lg.tot.any.go(Mc.Mach.funcs(), False{}, Mc.Mach.round(), st, Me.Budget(x, st, s), u => Asm.Rnd(x, st, s, u),
          k => st2 => Asm.HR(Hp.Cx.ds(x), A.AS.term(s), k, st2), asm.rnd(x, st, s, j), p),
        u => s2 => j2 => asm.post(p, x, u, s2, j2))

# The loop reaches what Eval reaches
# ----------------------------------

# a round that goes on with the fuel f0, then the loop with n1, are the loop
# with 1 + f0 + n1
def asm.next.fin(+m: Bool, +o: List<&2, Word(8n)>, +f0: Nat, +n1: Nat, +st: Cr.Cir.State, +u: Cr.Cir.State,
  +er: {Cr.Cir.exec.with(f0, Mc.Mach.funcs(), Mc.Mach.round(), st) == Cr.Cir.Out.next{u} : Cr.Cir.Out},
  +g1: Asm.Good(m, o, Cr.Cir.exec.with(n1, Mc.Mach.funcs(), Asm.loop(), u))) ->
  Asm.Good(m, o, Cr.Cir.exec.with(1n+Nat.add(f0, n1), Mc.Mach.funcs(), Asm.loop(), st)):
  +n = Nat.add(f0, n1)
  +d0 = Equal.cong(Cr.Cir.Out, Bool, x => Lg.Out.done(x), Cr.Cir.exec.with(f0, Mc.Mach.funcs(), Mc.Mach.round(), st), Cr.Cir.Out.next{u}, er)
  +e1 = Equal.trans(Cr.Cir.Out, Cr.Cir.exec.with(n, Mc.Mach.funcs(), Mc.Mach.round(), st), Cr.Cir.exec.with(f0, Mc.Mach.funcs(), Mc.Mach.round(), st), Cr.Cir.Out.next{u},
    Lg.exec.more.go(f0, n1, Mc.Mach.funcs(), False{}, Mc.Mach.round(), st, d0), er)
  +e2 = Equal.trans(Cr.Cir.Out, Cr.Cir.exec.with(n, Mc.Mach.funcs(), Asm.loop(), u), Cr.Cir.exec.with(Nat.add(n1, f0), Mc.Mach.funcs(), Asm.loop(), u), Cr.Cir.exec.with(n1, Mc.Mach.funcs(), Asm.loop(), u),
    Equal.cong(Nat, Cr.Cir.Out, g => Cr.Cir.exec.with(g, Mc.Mach.funcs(), Asm.loop(), u), n, Nat.add(n1, f0), LgP.lg.add_comm(f0, n1)),
    Lg.exec.more.go(n1, f0, Mc.Mach.funcs(), False{}, Asm.loop(), u, asm.good.done(m, o, Cr.Cir.exec.with(n1, Mc.Mach.funcs(), Asm.loop(), u), g1)))
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.with(n, Mc.Mach.funcs(), Mc.Mach.round(), st), Cr.Cir.Out.next{u}, e1) :
    Asm.Good(m, o, Cr.Cir.exec.then(Cr.Cir.exec.no_br(_), t => Cr.Cir.exec.with(n, Mc.Mach.funcs(), Asm.loop(), t)))
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.with(n, Mc.Mach.funcs(), Asm.loop(), u), Cr.Cir.exec.with(n1, Mc.Mach.funcs(), Asm.loop(), u), e2) : Asm.Good(m, o, _)
  g1

def asm.good.then_no_br(+m: Bool, -o: List<&2, Word(8n)>, r: Cr.Cir.Out, f: Cr.Cir.State -> Cr.Cir.Out, g: Asm.Good(m, o, r)) ->
  Asm.Good(m, o, Cr.Cir.exec.then(Cr.Cir.exec.no_br(r), f)):
  match r:
    case Cr.Cir.Out.next{st}:
      Empty.absurd(Asm.Good(m, o, f(st)), g)
    case Cr.Cir.Out.br{_, _}:
      g
    case Cr.Cir.Out.halt{_, _}:
      g
    case Cr.Cir.Out.out_of_memory{}:
      g
    case Cr.Cir.Out.trap{}:
      g
    case Cr.Cir.Out.not_done{}:
      g

# a round that halts or runs out of memory with the fuel f0 ends the loop the
# same with 1 + f0
def asm.out.fin(+m: Bool, -o: List<&2, Word(8n)>, +f0: Nat, -st: Cr.Cir.State, r: Cr.Cir.Out,
  er: {Cr.Cir.exec.with(f0, Mc.Mach.funcs(), Mc.Mach.round(), st) == r : Cr.Cir.Out}, g: Asm.Good(m, o, r)) ->
  Asm.Good(m, o, Cr.Cir.exec.with(1n+f0, Mc.Mach.funcs(), Asm.loop(), st)):
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.with(f0, Mc.Mach.funcs(), Mc.Mach.round(), st), r, er) :
    Asm.Good(m, o, Cr.Cir.exec.then(Cr.Cir.exec.no_br(_), t => Cr.Cir.exec.with(f0, Mc.Mach.funcs(), Asm.loop(), t)))
  asm.good.then_no_br(m, o, r, t => Cr.Cir.exec.with(f0, Mc.Mach.funcs(), Asm.loop(), t), g)

def asm.halt.good.h0(+kk: Nat, +m: Bool, +ds: List<&2, Bk.Def>, +t: Bk.Term, -k: U32, +st2: Cr.Cir.State, +o: List<&2, Word(8n)>,
  +sm: Nat, +u: Bk.Term,
  +e: {Pg.Program.result(ds, C.CSteps(kk, ds, Some{t})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  +em2: {C.CSteps(sm, ds, Some{t}) == Some{u} : Maybe<Bk.Term>},
  h0: Asm.HR0(ds, u, k, st2)) -> Asm.Good(m, o, Cr.Cir.Out.halt{k, st2}):
  match h0:
    case Inl{y}:
      (e0, r) = y
      (+cn, er) = r
      +eu = asm.cs.halt_eq(sm, kk, ds, t, u, o, em2, cn, e)
      (e0, asm.mb.inj(List.reverse(&2, Word(8n), Lg.St.out(st2)), o,
        Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Some{List.reverse(&2, Word(8n), Lg.St.out(st2))}, Pg.Program.result(ds, Some{u}), Some{o},
          Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.result(ds, Some{u}), Some{List.reverse(&2, Word(8n), Lg.St.out(st2))}, er), eu)))
    case Inr{y}:
      (_, r) = y
      (+cn, er) = r
      +eu = asm.cs.halt_eq(sm, kk, ds, t, u, o, em2, cn, e)
      Empty.absurd(Asm.Good(m, o, Cr.Cir.Out.halt{k, st2}), asm.mb.ne(o,
        Equal.trans(Maybe<&2, List<&2, Word(8n)>>, None{}, Pg.Program.result(ds, Some{u}), Some{o},
          Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.result(ds, Some{u}), None{}, er), eu)))

def asm.halt.good.u(+kk: Nat, +m: Bool, +ds: List<&2, Bk.Def>, +t: Bk.Term, -k: U32, +st2: Cr.Cir.State, +o: List<&2, Word(8n)>,
  +sm: Nat, +u: Bk.Term,
  +e: {Pg.Program.result(ds, C.CSteps(kk, ds, Some{t})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  p4: {C.CSteps(sm, ds, Some{t}) == Some{u} : Maybe<Bk.Term>} & Asm.HR0(ds, u, k, st2)) -> Asm.Good(m, o, Cr.Cir.Out.halt{k, st2}):
  match p4:
    case Tuple{em, h0}:
      asm.eq.bang(Maybe<Bk.Term>, C.CSteps(sm, ds, Some{t}), Some{u}, Asm.Good(m, o, Cr.Cir.Out.halt{k, st2}), em)(em2 =>
        asm.halt.good.h0(kk, m, ds, t, k, st2, o, sm, u, e, em2, h0))

def asm.halt.good.sm(+kk: Nat, +m: Bool, +ds: List<&2, Bk.Def>, +t: Bk.Term, -k: U32, +st2: Cr.Cir.State, +o: List<&2, Word(8n)>,
  +sm: Nat,
  +e: {Pg.Program.result(ds, C.CSteps(kk, ds, Some{t})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  p2: &u:Bk.Term -> {C.CSteps(sm, ds, Some{t}) == Some{u} : Maybe<Bk.Term>} & Asm.HR0(ds, u, k, st2)) -> Asm.Good(m, o, Cr.Cir.Out.halt{k, st2}):
  match p2:
    case Tuple{u0, p3}:
      asm.term.bang(u => ({C.CSteps(sm, ds, Some{t}) == Some{u} : Maybe<Bk.Term>} & Asm.HR0(ds, u, k, st2)) ->
        Asm.Good(m, o, Cr.Cir.Out.halt{k, st2}), u0, u => p4 => asm.halt.good.u(kk, m, ds, t, k, st2, o, sm, u, e, p4))(p3)

# a round that halts, from a term from which canonical steps reach the bytes
# o: the loop gives them
def asm.halt.good(+kk: Nat, +m: Bool, +ds: List<&2, Bk.Def>, +t: Bk.Term, -k: U32, +st2: Cr.Cir.State, +o: List<&2, Word(8n)>,
  +e: {Pg.Program.result(ds, C.CSteps(kk, ds, Some{t})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  h: Asm.HR(ds, t, k, st2)) -> Asm.Good(m, o, Cr.Cir.Out.halt{k, st2}):
  match h:
    case Tuple{sm0, p1}:
      asm.nat.bang(sm => (&u:Bk.Term -> {C.CSteps(sm, ds, Some{t}) == Some{u} : Maybe<Bk.Term>} & Asm.HR0(ds, u, k, st2)) ->
        Asm.Good(m, o, Cr.Cir.Out.halt{k, st2}), sm0, sm => p2 => asm.halt.good.sm(kk, m, ds, t, k, st2, o, sm, e, p2))(p1)

# a fuel for the loop after a round that goes on gives one before it
def asm.fin.ex(+m: Bool, +o: List<&2, Word(8n)>, +f0: Nat, +st: Cr.Cir.State, +u: Cr.Cir.State,
  +er: {Cr.Cir.exec.with(f0, Mc.Mach.funcs(), Mc.Mach.round(), st) == Cr.Cir.Out.next{u} : Cr.Cir.Out},
  g: &n:Nat -> Asm.Good(m, o, Cr.Cir.exec.with(n, Mc.Mach.funcs(), Asm.loop(), u))) ->
  &n:Nat -> Asm.Good(m, o, Cr.Cir.exec.with(n, Mc.Mach.funcs(), Asm.loop(), st)):
  match g:
    case Tuple{+n1, g1}:
      (1n+Nat.add(f0, n1), asm.next.fin(m, o, f0, n1, st, u, er, g1))

# the fuel of a Tot.with, and its outcome
def asm.tot.f(-funcs: List<&2, Cr.Cir.Func>, -s: Cr.Cir.Stmt, -st: Cr.Cir.State, -b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  t: Lg.Tot.with(funcs, s, st, b, Q, H)) -> Nat:
  match t:
    case Tuple{f, _}:
      f

def asm.tot.ok(-funcs: List<&2, Cr.Cir.Func>, -s: Cr.Cir.Stmt, -st: Cr.Cir.State, -b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  t: Lg.Tot.with(funcs, s, st, b, Q, H)) -> Lg.Ok(Cr.Cir.exec.with(asm.tot.f(funcs, s, st, b, Q, H, t), funcs, s, st), Lg.Lim(st), b, Q, H):
  match t:
    case Tuple{_, ok}:
      ok

# the loop after a round with the fuel f0 and the outcome r: ia after an
# admin move, ist after a (1+m)-step move
def asm.done.r(r: Cr.Cir.Out, +m: Bool, +f0: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS, +kk: Nat, +o: List<&2, Word(8n)>,
  +er: {Cr.Cir.exec.with(f0, Mc.Mach.funcs(), Mc.Mach.round(), st) == r : Cr.Cir.Out},
  ok: Lg.Ok(r, Lg.Lim(st), Me.Budget(x, st, s), u => Asm.Rnd(x, st, s, u),
    k => st2 => Asm.HR(Hp.Cx.ds(x), A.AS.term(s), k, st2)),
  +e: {Pg.Program.result(Hp.Cx.ds(x), C.CSteps(kk, Hp.Cx.ds(x), Some{A.AS.term(s)})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  oom: {Nat.is_lt(Lg.Lim(st), Me.Budget(x, st, s)) == True{} : Bool} -> Asm.Oom(m),
  ia: @u: Cr.Cir.State -> @s2: A.AS -> {Cr.Cir.exec.with(f0, Mc.Mach.funcs(), Mc.Mach.round(), st) == Cr.Cir.Out.next{u} : Cr.Cir.Out} ->
    {Asm.J(x, u, s2) == True{} : Bool} -> {Mv.Next.mem(x, st, s, u) == True{} : Bool} ->
    {A.AS.term(s2) == A.AS.term(s) : Bk.Term} -> {Nat.is_lt(A.AS.w(s2), A.AS.w(s)) == True{} : Bool} ->
    &n:Nat -> Asm.Good(m, o, Cr.Cir.exec.with(n, Mc.Mach.funcs(), Asm.loop(), u)),
  ist: @u: Cr.Cir.State -> @s2: A.AS -> @sm: Nat -> {Cr.Cir.exec.with(f0, Mc.Mach.funcs(), Mc.Mach.round(), st) == Cr.Cir.Out.next{u} : Cr.Cir.Out} ->
    {Asm.J(x, u, s2) == True{} : Bool} -> {Mv.Next.mem(x, st, s, u) == True{} : Bool} ->
    {C.CSteps(1n+sm, Hp.Cx.ds(x), Some{A.AS.term(s)}) == Some{A.AS.term(s2)} : Maybe<Bk.Term>} ->
    &n:Nat -> Asm.Good(m, o, Cr.Cir.exec.with(n, Mc.Mach.funcs(), Asm.loop(), u))) ->
  &n:Nat -> Asm.Good(m, o, Cr.Cir.exec.with(n, Mc.Mach.funcs(), Asm.loop(), st)):
  match r:
    case Cr.Cir.Out.next{+u}:
      match ok:
        case Inl{ad}:
          (+s2, r1) = ad
          (+j2, r2) = r1
          (+rm, r3) = r2
          (+eq, lt) = r3
          asm.fin.ex(m, o, f0, st, u, er, ia(u, s2, er, j2, rm, eq, lt))
        case Inr{sp}:
          (+s2, r1) = sp
          (+j2, r2) = r1
          (+rm, r3) = r2
          (+sm, es) = r3
          asm.fin.ex(m, o, f0, st, u, er, ist(u, s2, sm, er, j2, rm, es))
    case Cr.Cir.Out.br{_, _}:
      Empty.absurd(&n:Nat -> Asm.Good(m, o, Cr.Cir.exec.with(n, Mc.Mach.funcs(), Asm.loop(), st)), ok)
    case Cr.Cir.Out.halt{+k, +st2}:
      (1n+f0, asm.out.fin(m, o, f0, st, Cr.Cir.Out.halt{k, st2}, er,
        asm.halt.good(kk, m, Hp.Cx.ds(x), A.AS.term(s), k, st2, o, e, ok)))
    case Cr.Cir.Out.out_of_memory{}:
      (1n+f0, asm.out.fin(m, o, f0, st, Cr.Cir.Out.out_of_memory{}, er, oom(ok)))
    case Cr.Cir.Out.trap{}:
      Empty.absurd(&n:Nat -> Asm.Good(m, o, Cr.Cir.exec.with(n, Mc.Mach.funcs(), Asm.loop(), st)), ok)
    case Cr.Cir.Out.not_done{}:
      Empty.absurd(&n:Nat -> Asm.Good(m, o, Cr.Cir.exec.with(n, Mc.Mach.funcs(), Asm.loop(), st)), ok)

def asm.step.rem(+ds: List<&2, Bk.Def>, +t: Bk.Term, +t2: Bk.Term, +sm: Nat, +kk: Nat, +o: List<&2, Word(8n)>,
  +es: {C.CSteps(1n+sm, ds, Some{t}) == Some{t2} : Maybe<Bk.Term>},
  +hle: {Nat.is_le(1n+sm, kk) == True{} : Bool},
  +e: {Pg.Program.result(ds, C.CSteps(kk, ds, Some{t})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {Pg.Program.result(ds, C.CSteps(Nat.sub(kk, 1n+sm), ds, Some{t2})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  +kr = Nat.sub(kk, 1n+sm)
  +h1 = Equal.trans(Maybe<Bk.Term>, C.CSteps(kr, ds, Some{t2}), C.CSteps(kr, ds, C.CSteps(1n+sm, ds, Some{t})),
    C.CSteps(kk, ds, Some{t}),
    Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, z => C.CSteps(kr, ds, z), Some{t2}, C.CSteps(1n+sm, ds, Some{t}),
      Equal.sym(Maybe<Bk.Term>, C.CSteps(1n+sm, ds, Some{t}), Some{t2}, es)),
    Equal.trans(Maybe<Bk.Term>, C.CSteps(kr, ds, C.CSteps(1n+sm, ds, Some{t})), C.CSteps(Nat.add(1n+sm, kr), ds, Some{t}),
      C.CSteps(kk, ds, Some{t}),
      Equal.sym(Maybe<Bk.Term>, C.CSteps(Nat.add(1n+sm, kr), ds, Some{t}), C.CSteps(kr, ds, C.CSteps(1n+sm, ds, Some{t})),
        asm.cs.add(1n+sm, kr, ds, Some{t})),
      Equal.cong(Nat, Maybe<Bk.Term>, z => C.CSteps(z, ds, Some{t}), Nat.add(1n+sm, kr), kk, asm.sub.add(1n+sm, kk, hle))))
  Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.result(ds, C.CSteps(kr, ds, Some{t2})),
    Pg.Program.result(ds, C.CSteps(kk, ds, Some{t})), Some{o},
    Equal.cong(Maybe<Bk.Term>, Maybe<&2, List<&2, Word(8n)>>, z => Pg.Program.result(ds, z), C.CSteps(kr, ds, Some{t2}), C.CSteps(kk, ds, Some{t}), h1), e)

# when canonical steps reach the bytes o from the term of s within kk <= lim
# steps, the loop gives them or runs out of memory, with some fuel: by
# induction on lim, and on b, above the measure of the admin moves
def asm.done(lim: Nat, b: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS, +kk: Nat, +o: List<&2, Word(8n)>,
  +hk: {Nat.is_le(kk, lim) == True{} : Bool},
  +hw: {Nat.is_lt(A.AS.w(s), b) == True{} : Bool},
  +e: {Pg.Program.result(Hp.Cx.ds(x), C.CSteps(kk, Hp.Cx.ds(x), Some{A.AS.term(s)})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  +j: {Asm.J(x, st, s) == True{} : Bool}) -> &n:Nat -> Asm.Good(False{}, o, Cr.Cir.exec.with(n, Mc.Mach.funcs(), Asm.loop(), st)):
  match lim:
    case 0n:
      match b:
        case 0n:
          Empty.absurd(&n:Nat -> Asm.Good(False{}, o, Cr.Cir.exec.with(n, Mc.Mach.funcs(), Asm.loop(), st)), asm.lt0(A.AS.w(s), hw))
        case 1n+(+c):
          +ds = Hp.Cx.ds(x)
          +B = Me.Budget(x, st, s)
          +f0 = asm.tot.f(Mc.Mach.funcs(), Mc.Mach.round(), st, B, u => Asm.Rnd(x, st, s, u), k => st2 => Asm.HR(ds, A.AS.term(s), k, st2), asm.rnd(x, st, s, j))
          ok0 = asm.tot.ok(Mc.Mach.funcs(), Mc.Mach.round(), st, B, u => Asm.Rnd(x, st, s, u), k => st2 => Asm.HR(ds, A.AS.term(s), k, st2), asm.rnd(x, st, s, j))
          asm.done.r(Cr.Cir.exec.with(f0, Mc.Mach.funcs(), Mc.Mach.round(), st), False{}, f0, x, st, s, kk, o, {==}, ok0, e, z => Unit{},
            +u => +s2 => er => +j2 => rm => +eq => lt => asm.done(0n, c, x, u, s2, kk, o, hk, asm.lt.step(A.AS.w(s2), A.AS.w(s), c, lt, hw),
              (%Equal.sym(Bk.Term, A.AS.term(s2), A.AS.term(s), eq) :
                {Pg.Program.result(ds, C.CSteps(kk, ds, Some{_})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}; e), j2),
            +u => +s2 => +sm => er => +j2 => rm => +es =>
              K.bool.ff(&n:Nat -> Asm.Good(False{}, o, Cr.Cir.exec.with(n, Mc.Mach.funcs(), Asm.loop(), u)),
                asm.le.trans(1n+sm, kk, 0n, asm.cs.le_of_step(sm, kk, ds, A.AS.term(s), A.AS.term(s2), o, es, e), hk)))
    case 1n+(+q):
      match b:
        case 0n:
          Empty.absurd(&n:Nat -> Asm.Good(False{}, o, Cr.Cir.exec.with(n, Mc.Mach.funcs(), Asm.loop(), st)), asm.lt0(A.AS.w(s), hw))
        case 1n+(+c):
          +ds = Hp.Cx.ds(x)
          +B = Me.Budget(x, st, s)
          +f0 = asm.tot.f(Mc.Mach.funcs(), Mc.Mach.round(), st, B, u => Asm.Rnd(x, st, s, u), k => st2 => Asm.HR(ds, A.AS.term(s), k, st2), asm.rnd(x, st, s, j))
          ok0 = asm.tot.ok(Mc.Mach.funcs(), Mc.Mach.round(), st, B, u => Asm.Rnd(x, st, s, u), k => st2 => Asm.HR(ds, A.AS.term(s), k, st2), asm.rnd(x, st, s, j))
          asm.done.r(Cr.Cir.exec.with(f0, Mc.Mach.funcs(), Mc.Mach.round(), st), False{}, f0, x, st, s, kk, o, {==}, ok0, e, z => Unit{},
            +u => +s2 => er => +j2 => rm => +eq => lt => asm.done(1n+q, c, x, u, s2, kk, o, hk, asm.lt.step(A.AS.w(s2), A.AS.w(s), c, lt, hw),
              (%Equal.sym(Bk.Term, A.AS.term(s2), A.AS.term(s), eq) :
                {Pg.Program.result(ds, C.CSteps(kk, ds, Some{_})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}; e), j2),
            +u => +s2 => +sm => er => +j2 => rm => +es => (
              +hle = asm.cs.le_of_step(sm, kk, ds, A.AS.term(s), A.AS.term(s2), o, es, e)
              asm.done(q, 1n+A.AS.w(s2), x, u, s2, Nat.sub(kk, 1n+sm), o, asm.sub.le(sm, kk, q, hle, hk), asm.lt.succ(A.AS.w(s2)),
                asm.step.rem(ds, A.AS.term(s), A.AS.term(s2), sm, kk, o, es, hle, e), j2)))

# The loop within the memory F
# ----------------------------

# the run's context: Cir.result's start of a book that Book.read reads
def Asm.x0(+ds: List<&2, Bk.Def>, +k: U32, +first: U32) -> Hp.Cx:
  I.Cx.of(ds, k, first)

def Asm.St0(+ds: List<&2, Bk.Def>, +first: U32, +k: U32, +pg: U32, +lim: U32, +i: List<&2, Word(8n)>) -> Cr.Cir.State:
  I.St0(Mc.Mach.regs(), Mc.Img.cells(ds), first, k, pg, lim, i)

# the facts of the run that the memory loop carries: Start, at most 6144
# cache cells (c), and the start's limit has F bytes
def Asm.Mf(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32,
  +first: U32, +n: Nat, +c: Nat) -> Bool:
  I.Start(Mc.Img.cells(ds), i, m, k, len, pg, lim, first) && Nat.is_le(c, 6144n) &&
    Nat.is_le(Pg.Program.need(p, i, n), Lg.Lim(Asm.St0(ds, first, k, pg, lim, i)))

# what the memory loop knows of the state st of s after jj of the run's n
# steps: its term is the jj-th; its limit is the start's; at most c cache
# cells; next - first at most Peak
def Asm.Ms(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +k: U32, +pg: U32, +lim: U32, +first: U32,
  +n: Nat, +c: Nat, +jj: Nat, +st: Cr.Cir.State, +s: A.AS) -> Bool:
  C.Tm.is(C.CSteps(jj, ds, Some{Pg.Program.start(i)}), A.AS.term(s)) && Nat.is_eq(Lg.Lim(st), Lg.Lim(Asm.St0(ds, first, k, pg, lim, i))) &&
    Nat.is_le(Me.Stat(st), c) && Nat.is_le(Me.Mem.cells(st), Me.Peak(ds, c, Pg.Program.largest(p, i, n)))

# a round of the memory loop does not run out of memory: its Budget is at most
# F, which the limit has
def asm.mem.oom(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +k: U32, +len: U32, +pg: U32,
  +lim: U32, +first: U32, +n: Nat, +o: List<&2, Word(8n)>, +c: Nat, +jj: Nat, +kk: Nat, +st: Cr.Cir.State, +s: A.AS,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +he: {Pg.Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  +hf: {Asm.Mf(p, ds, i, m, k, len, pg, lim, first, n, c) == True{} : Bool},
  +hjk: {Nat.add(jj, kk) == n : Nat},
  +hs: {Asm.Ms(p, ds, i, k, pg, lim, first, n, c, jj, st, s) == True{} : Bool},
  +iv: {R.MInv(Asm.x0(ds, k, first), st, s) == True{} : Bool},
  +z: {Nat.is_lt(Lg.Lim(st), Me.Budget(Asm.x0(ds, k, first), st, s)) == True{} : Bool}) -> Empty:
  +S = Pg.Program.largest(p, i, n)
  +L0 = Lg.Lim(Asm.St0(ds, first, k, pg, lim, i))
  +sa = I.Start(Mc.Img.cells(ds), i, m, k, len, pg, lim, first)
  +nd = Pg.Program.need(p, i, n)
  +ht = C.Tm.is(C.CSteps(jj, ds, Some{Pg.Program.start(i)}), A.AS.term(s))
  +hf1 = K.bool.and_l(Bool.and(sa, Nat.is_le(c, 6144n)), Nat.is_le(nd, L0), hf)
  +hs1 = K.bool.and_l(Bool.and(Bool.and(ht, Nat.is_eq(Lg.Lim(st), L0)), Nat.is_le(Me.Stat(st), c)),
    Nat.is_le(Me.Mem.cells(st), Me.Peak(ds, c, S)), hs)
  +hs2 = K.bool.and_l(Bool.and(ht, Nat.is_eq(Lg.Lim(st), L0)), Nat.is_le(Me.Stat(st), c), hs1)
  +hj = {(%hjk : {Nat.is_le(jj, _) == True{} : Bool}; asm.le.add(jj, kk)) : {Nat.is_le(jj, n) == True{} : Bool}}
  +hb = Me.budget.need(p, ds, i, m, k, len, pg, lim, first, n, jj, o, c, st, s, rd, K.bool.and_l(sa, Nat.is_le(c, 6144n), hf1), he, hj,
    K.bool.and_l(ht, Nat.is_eq(Lg.Lim(st), L0), hs2), iv, K.bool.and_r(sa, Nat.is_le(c, 6144n), hf1),
    K.bool.and_r(Bool.and(ht, Nat.is_eq(Lg.Lim(st), L0)), Nat.is_le(Me.Stat(st), c), hs1),
    K.bool.and_r(Bool.and(Bool.and(ht, Nat.is_eq(Lg.Lim(st), L0)), Nat.is_le(Me.Stat(st), c)),
      Nat.is_le(Me.Mem.cells(st), Me.Peak(ds, c, S)), hs))
  +el = K.nat.is_eq_ok(Lg.Lim(st), L0, K.bool.and_r(ht, Nat.is_eq(Lg.Lim(st), L0), hs2))
  +hl = {(%Equal.sym(Nat, Lg.Lim(st), L0, el) : {Nat.is_le(nd, _) == True{} : Bool};
    K.bool.and_r(Bool.and(sa, Nat.is_le(c, 6144n)), Nat.is_le(nd, L0), hf)) : {Nat.is_le(nd, Lg.Lim(st)) == True{} : Bool}}
  asm.lt.abs(Lg.Lim(st), Me.Budget(Asm.x0(ds, k, first), st, s), z,
    asm.le.trans(Me.Budget(Asm.x0(ds, k, first), st, s), nd, Lg.Lim(st), hb, hl))

# the memory facts after a round that goes on from st to u: the limit is the
# same (frame.fixed), no new cache cell and next - first within Peak
# (round.sim's Next.mem, need.peak)
def asm.mem.next(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +k: U32, +pg: U32, +lim: U32, +first: U32,
  +n: Nat, +o: List<&2, Word(8n)>, +c: Nat, +jj: Nat, +kk: Nat, +f0: Nat, +st: Cr.Cir.State, +s: A.AS, +u: Cr.Cir.State,
  +jn: Nat, +s2: A.AS,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +he: {Pg.Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  +hjk: {Nat.add(jj, kk) == n : Nat},
  +hs: {Asm.Ms(p, ds, i, k, pg, lim, first, n, c, jj, st, s) == True{} : Bool},
  +rm: {Mv.Next.mem(Asm.x0(ds, k, first), st, s, u) == True{} : Bool},
  +er: {Cr.Cir.exec.with(f0, Mc.Mach.funcs(), Mc.Mach.round(), st) == Cr.Cir.Out.next{u} : Cr.Cir.Out},
  +ht2: {C.Tm.is(C.CSteps(jn, ds, Some{Pg.Program.start(i)}), A.AS.term(s2)) == True{} : Bool}) ->
  {Asm.Ms(p, ds, i, k, pg, lim, first, n, c, jn, u, s2) == True{} : Bool}:
  +S = Pg.Program.largest(p, i, n)
  +L0 = Lg.Lim(Asm.St0(ds, first, k, pg, lim, i))
  +ht = C.Tm.is(C.CSteps(jj, ds, Some{Pg.Program.start(i)}), A.AS.term(s))
  +hs1 = K.bool.and_l(Bool.and(Bool.and(ht, Nat.is_eq(Lg.Lim(st), L0)), Nat.is_le(Me.Stat(st), c)),
    Nat.is_le(Me.Mem.cells(st), Me.Peak(ds, c, S)), hs)
  +hs2 = K.bool.and_l(Bool.and(ht, Nat.is_eq(Lg.Lim(st), L0)), Nat.is_le(Me.Stat(st), c), hs1)
  +hst = K.bool.and_r(Bool.and(ht, Nat.is_eq(Lg.Lim(st), L0)), Nat.is_le(Me.Stat(st), c), hs1)
  +hm = K.bool.and_r(Bool.and(Bool.and(ht, Nat.is_eq(Lg.Lim(st), L0)), Nat.is_le(Me.Stat(st), c)),
    Nat.is_le(Me.Mem.cells(st), Me.Peak(ds, c, S)), hs)
  +hj = {(%hjk : {Nat.is_le(jj, _) == True{} : Bool}; asm.le.add(jj, kk)) : {Nat.is_le(jj, n) == True{} : Bool}}
  +nm = Nat.max(Me.Mem.cells(st), Me.Need(ds, st, s))
  +np = Me.need.peak(p, ds, i, n, jj, o, c, st, s, rd, he, hj, K.bool.and_l(ht, Nat.is_eq(Lg.Lim(st), L0), hs2), hst)
  +el = K.nat.is_eq_ok(Lg.Lim(st), L0, K.bool.and_r(ht, Nat.is_eq(Lg.Lim(st), L0), hs2))
  +el2 = Equal.trans(Nat, Lg.Lim(u), Lg.Lim(st), L0, LgP.lg.lim.eq(u, st, Lg.frame.fixed.go(f0, Mc.Mach.funcs(), False{}, Mc.Mach.round(), st, u, er)), el)
  K.bool.and_i(Bool.and(Bool.and(C.Tm.is(C.CSteps(jn, ds, Some{Pg.Program.start(i)}), A.AS.term(s2)), Nat.is_eq(Lg.Lim(u), L0)),
    Nat.is_le(Me.Stat(u), c)), Nat.is_le(Me.Mem.cells(u), Me.Peak(ds, c, S)),
    K.bool.and_i(Bool.and(C.Tm.is(C.CSteps(jn, ds, Some{Pg.Program.start(i)}), A.AS.term(s2)), Nat.is_eq(Lg.Lim(u), L0)),
      Nat.is_le(Me.Stat(u), c),
      K.bool.and_i(C.Tm.is(C.CSteps(jn, ds, Some{Pg.Program.start(i)}), A.AS.term(s2)), Nat.is_eq(Lg.Lim(u), L0), ht2,
        (%el2 : {Nat.is_eq(Lg.Lim(u), _) == True{} : Bool}; K.nat.is_eq_refl(Lg.Lim(u)))),
      asm.le.trans(Me.Stat(u), Me.Stat(st), c, K.bool.and_l(Nat.is_le(Me.Stat(u), Me.Stat(st)), Nat.is_le(Me.Mem.cells(u), nm), rm), hst)),
    asm.le.trans(Me.Mem.cells(u), nm, Me.Peak(ds, c, S), K.bool.and_r(Nat.is_le(Me.Stat(u), Me.Stat(st)), Nat.is_le(Me.Mem.cells(u), nm), rm),
      asm.max.le(Me.Mem.cells(st), Me.Need(ds, st, s), Me.Peak(ds, c, S), hm, np)))

# the term of the memory loop's state: the jj-th
def asm.ms.ht(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +k: U32, +pg: U32, +lim: U32, +first: U32,
  +n: Nat, +c: Nat, +jj: Nat, +st: Cr.Cir.State, +s: A.AS,
  +hs: {Asm.Ms(p, ds, i, k, pg, lim, first, n, c, jj, st, s) == True{} : Bool}) ->
  {C.Tm.is(C.CSteps(jj, ds, Some{Pg.Program.start(i)}), A.AS.term(s)) == True{} : Bool}:
  +S = Pg.Program.largest(p, i, n)
  +L0 = Lg.Lim(Asm.St0(ds, first, k, pg, lim, i))
  +ht = C.Tm.is(C.CSteps(jj, ds, Some{Pg.Program.start(i)}), A.AS.term(s))
  +hs1 = K.bool.and_l(Bool.and(Bool.and(ht, Nat.is_eq(Lg.Lim(st), L0)), Nat.is_le(Me.Stat(st), c)),
    Nat.is_le(Me.Mem.cells(st), Me.Peak(ds, c, S)), hs)
  +hs2 = K.bool.and_l(Bool.and(ht, Nat.is_eq(Lg.Lim(st), L0)), Nat.is_le(Me.Stat(st), c), hs1)
  K.bool.and_l(ht, Nat.is_eq(Lg.Lim(st), L0), hs2)

# after an admin move, the same term
def asm.mem.adm(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +jj: Nat, +s: A.AS, +s2: A.AS,
  +eq: {A.AS.term(s2) == A.AS.term(s) : Bk.Term},
  +ht: {C.Tm.is(C.CSteps(jj, ds, Some{Pg.Program.start(i)}), A.AS.term(s)) == True{} : Bool}) ->
  {C.Tm.is(C.CSteps(jj, ds, Some{Pg.Program.start(i)}), A.AS.term(s2)) == True{} : Bool}:
  (%Equal.sym(Bk.Term, A.AS.term(s2), A.AS.term(s), eq) : {C.Tm.is(C.CSteps(jj, ds, Some{Pg.Program.start(i)}), _) == True{} : Bool}; ht)

# after 1+sm steps, the (jj + 1 + sm)-th term of the run
def asm.mem.stp(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +jj: Nat, +sm: Nat, +s: A.AS, +s2: A.AS,
  +es: {C.CSteps(1n+sm, ds, Some{A.AS.term(s)}) == Some{A.AS.term(s2)} : Maybe<Bk.Term>},
  +ht: {C.Tm.is(C.CSteps(jj, ds, Some{Pg.Program.start(i)}), A.AS.term(s)) == True{} : Bool}) ->
  {C.Tm.is(C.CSteps(Nat.add(jj, 1n+sm), ds, Some{Pg.Program.start(i)}), A.AS.term(s2)) == True{} : Bool}:
  +e0 = asm.tm.is(C.CSteps(jj, ds, Some{Pg.Program.start(i)}), A.AS.term(s), ht)
  +en = Equal.trans(Maybe<Bk.Term>, C.CSteps(Nat.add(jj, 1n+sm), ds, Some{Pg.Program.start(i)}),
    C.CSteps(1n+sm, ds, C.CSteps(jj, ds, Some{Pg.Program.start(i)})), Some{A.AS.term(s2)},
    asm.cs.add(jj, 1n+sm, ds, Some{Pg.Program.start(i)}),
    Equal.trans(Maybe<Bk.Term>, C.CSteps(1n+sm, ds, C.CSteps(jj, ds, Some{Pg.Program.start(i)})),
      C.CSteps(1n+sm, ds, Some{A.AS.term(s)}), Some{A.AS.term(s2)},
      Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, z => C.CSteps(1n+sm, ds, z),
        C.CSteps(jj, ds, Some{Pg.Program.start(i)}), Some{A.AS.term(s)}, e0), es))
  (%Equal.sym(Maybe<Bk.Term>, C.CSteps(Nat.add(jj, 1n+sm), ds, Some{Pg.Program.start(i)}), Some{A.AS.term(s2)}, en) :
    {C.Tm.is(_, A.AS.term(s2)) == True{} : Bool}; C.term.is_eq_refl(A.AS.term(s2)))

# the loop within the memory F gives the bytes o: as asm.done, with no out of
# memory
def asm.mem(lim_k: Nat, b: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +k: U32, +len: U32,
  +pg: U32, +lim: U32, +first: U32, +n: Nat, +o: List<&2, Word(8n)>, +c: Nat, +jj: Nat, +kk: Nat, +st: Cr.Cir.State, +s: A.AS,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +he: {Pg.Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  +hf: {Asm.Mf(p, ds, i, m, k, len, pg, lim, first, n, c) == True{} : Bool},
  +hk: {Nat.is_le(kk, lim_k) == True{} : Bool},
  +hw: {Nat.is_lt(A.AS.w(s), b) == True{} : Bool},
  +e: {Pg.Program.result(ds, C.CSteps(kk, ds, Some{A.AS.term(s)})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  +hjk: {Nat.add(jj, kk) == n : Nat},
  +hs: {Asm.Ms(p, ds, i, k, pg, lim, first, n, c, jj, st, s) == True{} : Bool},
  +j: {Asm.J(Asm.x0(ds, k, first), st, s) == True{} : Bool}) -> &r:Nat -> Asm.Good(True{}, o, Cr.Cir.exec.with(r, Mc.Mach.funcs(), Asm.loop(), st)):
  match lim_k:
    case 0n:
      match b:
        case 0n:
          Empty.absurd(&r:Nat -> Asm.Good(True{}, o, Cr.Cir.exec.with(r, Mc.Mach.funcs(), Asm.loop(), st)), asm.lt0(A.AS.w(s), hw))
        case 1n+(+c2):
          +x = Asm.x0(ds, k, first)
          +B = Me.Budget(x, st, s)
          +iv = K.bool.and_l(R.MInv(x, st, s), A.AS.ok0(ds, s), j)
          +ht = asm.ms.ht(p, ds, i, k, pg, lim, first, n, c, jj, st, s, hs)
          +f0 = asm.tot.f(Mc.Mach.funcs(), Mc.Mach.round(), st, B, u => Asm.Rnd(x, st, s, u),
            q => st2 => Asm.HR(ds, A.AS.term(s), q, st2), asm.rnd(x, st, s, j))
          ok0 = asm.tot.ok(Mc.Mach.funcs(), Mc.Mach.round(), st, B, u => Asm.Rnd(x, st, s, u),
            q => st2 => Asm.HR(ds, A.AS.term(s), q, st2), asm.rnd(x, st, s, j))
          asm.done.r(Cr.Cir.exec.with(f0, Mc.Mach.funcs(), Mc.Mach.round(), st), True{}, f0, x, st, s, kk, o, {==}, ok0, e,
            z => asm.mem.oom(p, ds, i, m, k, len, pg, lim, first, n, o, c, jj, kk, st, s, rd, he, hf, hjk, hs, iv, z),
            +u => +s2 => +er => +j2 => +rm => +eq => lt =>
              asm.mem(0n, c2, p, ds, i, m, k, len, pg, lim, first, n, o, c, jj, kk, u, s2, rd, he, hf, hk,
                asm.lt.step(A.AS.w(s2), A.AS.w(s), c2, lt, hw),
                (%Equal.sym(Bk.Term, A.AS.term(s2), A.AS.term(s), eq) :
                  {Pg.Program.result(ds, C.CSteps(kk, ds, Some{_})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}; e), hjk,
                asm.mem.next(p, ds, i, k, pg, lim, first, n, o, c, jj, kk, f0, st, s, u, jj, s2, rd, he, hjk, hs, rm, er,
                  asm.mem.adm(ds, i, jj, s, s2, eq, ht)), j2),
            +u => +s2 => +sm => er => +j2 => rm => +es =>
              K.bool.ff(&r:Nat -> Asm.Good(True{}, o, Cr.Cir.exec.with(r, Mc.Mach.funcs(), Asm.loop(), u)),
                asm.le.trans(1n+sm, kk, 0n, asm.cs.le_of_step(sm, kk, ds, A.AS.term(s), A.AS.term(s2), o, es, e), hk)))
    case 1n+(+q):
      match b:
        case 0n:
          Empty.absurd(&r:Nat -> Asm.Good(True{}, o, Cr.Cir.exec.with(r, Mc.Mach.funcs(), Asm.loop(), st)), asm.lt0(A.AS.w(s), hw))
        case 1n+(+c2):
          +x = Asm.x0(ds, k, first)
          +B = Me.Budget(x, st, s)
          +iv = K.bool.and_l(R.MInv(x, st, s), A.AS.ok0(ds, s), j)
          +ht = asm.ms.ht(p, ds, i, k, pg, lim, first, n, c, jj, st, s, hs)
          +f0 = asm.tot.f(Mc.Mach.funcs(), Mc.Mach.round(), st, B, u => Asm.Rnd(x, st, s, u),
            q2 => st2 => Asm.HR(ds, A.AS.term(s), q2, st2), asm.rnd(x, st, s, j))
          ok0 = asm.tot.ok(Mc.Mach.funcs(), Mc.Mach.round(), st, B, u => Asm.Rnd(x, st, s, u),
            q2 => st2 => Asm.HR(ds, A.AS.term(s), q2, st2), asm.rnd(x, st, s, j))
          asm.done.r(Cr.Cir.exec.with(f0, Mc.Mach.funcs(), Mc.Mach.round(), st), True{}, f0, x, st, s, kk, o, {==}, ok0, e,
            z => asm.mem.oom(p, ds, i, m, k, len, pg, lim, first, n, o, c, jj, kk, st, s, rd, he, hf, hjk, hs, iv, z),
            +u => +s2 => +er => +j2 => +rm => +eq => lt =>
              asm.mem(1n+q, c2, p, ds, i, m, k, len, pg, lim, first, n, o, c, jj, kk, u, s2, rd, he, hf, hk,
                asm.lt.step(A.AS.w(s2), A.AS.w(s), c2, lt, hw),
                (%Equal.sym(Bk.Term, A.AS.term(s2), A.AS.term(s), eq) :
                  {Pg.Program.result(ds, C.CSteps(kk, ds, Some{_})) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}; e), hjk,
                asm.mem.next(p, ds, i, k, pg, lim, first, n, o, c, jj, kk, f0, st, s, u, jj, s2, rd, he, hjk, hs, rm, er,
                  asm.mem.adm(ds, i, jj, s, s2, eq, ht)), j2),
            +u => +s2 => +sm => +er => +j2 => +rm => +es => (
              +hle = asm.cs.le_of_step(sm, kk, ds, A.AS.term(s), A.AS.term(s2), o, es, e)
              +hjk2 = Equal.trans(Nat, Nat.add(Nat.add(jj, 1n+sm), Nat.sub(kk, 1n+sm)),
                Nat.add(jj, Nat.add(1n+sm, Nat.sub(kk, 1n+sm))), n,
                asm.add.assoc(jj, 1n+sm, Nat.sub(kk, 1n+sm)),
                Equal.trans(Nat, Nat.add(jj, Nat.add(1n+sm, Nat.sub(kk, 1n+sm))), Nat.add(jj, kk), n,
                  Equal.cong(Nat, Nat, z => Nat.add(jj, z), Nat.add(1n+sm, Nat.sub(kk, 1n+sm)), kk, asm.sub.add(1n+sm, kk, hle)), hjk))
              asm.mem(q, 1n+A.AS.w(s2), p, ds, i, m, k, len, pg, lim, first, n, o, c, Nat.add(jj, 1n+sm), Nat.sub(kk, 1n+sm),
                u, s2, rd, he, hf, asm.sub.le(sm, kk, q, hle, hk), asm.lt.succ(A.AS.w(s2)),
                asm.step.rem(ds, A.AS.term(s), A.AS.term(s2), sm, kk, o, es, hle, e), hjk2,
                asm.mem.next(p, ds, i, k, pg, lim, first, n, o, c, jj, kk, f0, st, s, u, Nat.add(jj, 1n+sm), s2, rd, he, hjk, hs, rm, er,
                  asm.mem.stp(ds, i, jj, sm, s, s2, es, ht)), j2)))

# Cir.result's start
# ------------------

# Cir.result's values make Start hold
def asm.start(+cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32, +k: U32, +len: U32, +p: U32, +lim: U32,
  +ek: {k == Cr.Wasm.encode.len(Cr.Cir.Cell, cells) : U32},
  +em: {U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) == True{} : Bool},
  +elim: {lim == Wa.Wasm.min(m, 65536) : U32},
  +el: {Wa.Wasm.length32(i) == Some{len} : Maybe<&2, U32>},
  +er: {Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim) == Some{p} : Maybe<&2, U32>}) ->
  {I.Start(cells, i, m, k, len, p, lim, Cr.Cir.first(k, U32.add(Cr.Cir.input.at(k), len))) == True{} : Bool}:
  +c1 = U32.is_eq(k, Cr.Wasm.encode.len(Cr.Cir.Cell, cells))
  +c2 = U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m)
  +c3 = U32.is_eq(lim, Wa.Wasm.min(m, 65536))
  +c4 = I.Mb.is(Wa.Wasm.length32(i), len)
  +c5 = I.Mb.is(Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim), p)
  +h1 = {(%ek : {U32.is_eq(k, _) == True{} : Bool}; SB.U32.is_eq.refl(k)) : {c1 == True{} : Bool}}
  +h3 = {(%elim : {U32.is_eq(lim, _) == True{} : Bool}; SB.U32.is_eq.refl(lim)) : {c3 == True{} : Bool}}
  +h4 = {(%Equal.sym(Maybe<&2, U32>, Wa.Wasm.length32(i), Some{len}, el) : {I.Mb.is(_, len) == True{} : Bool}; SB.U32.is_eq.refl(len)) : {c4 == True{} : Bool}}
  +h5 = {(%Equal.sym(Maybe<&2, U32>, Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim), Some{p}, er) :
    {I.Mb.is(_, p) == True{} : Bool}; SB.U32.is_eq.refl(p)) : {c5 == True{} : Bool}}
  K.bool.and_i(Bool.and(Bool.and(Bool.and(Bool.and(c1, c2), c3), c4), c5),
    U32.is_eq(Cr.Cir.first(k, U32.add(Cr.Cir.input.at(k), len)), Cr.Cir.first(k, U32.add(Cr.Cir.input.at(k), len))),
    K.bool.and_i(Bool.and(Bool.and(Bool.and(c1, c2), c3), c4), c5,
      K.bool.and_i(Bool.and(Bool.and(c1, c2), c3), c4, K.bool.and_i(Bool.and(c1, c2), c3, K.bool.and_i(c1, c2, h1, em), h3), h4), h5),
    SB.U32.is_eq.refl(Cr.Cir.first(k, U32.add(Cr.Cir.input.at(k), len))))

def asm.res.alloced(r: Maybe<&2, U32>, fuel: Nat, prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>, +k: U32,
  +len: U32, +lim: U32, +i: List<&2, Word(8n)>, +m: U32, -P: Wa.Wasm.Outcome -> Type, po: P(Wa.Wasm.Outcome.out_of_memory{}),
  ek: {k == Cr.Wasm.encode.len(Cr.Cir.Cell, cells) : U32},
  em: {U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) == True{} : Bool},
  elim: {lim == Wa.Wasm.min(m, 65536) : U32},
  el: {Wa.Wasm.length32(i) == Some{len} : Maybe<&2, U32>},
  er: {Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim) == r : Maybe<&2, U32>},
  g: @k2: U32 -> @len2: U32 -> @p2: U32 -> @lim2: U32 -> @first2: U32 -> {I.Start(cells, i, m, k2, len2, p2, lim2, first2) == True{} : Bool} ->
    P(Cr.Cir.ended(Cr.Cir.exec.with(fuel, funcs, prog, I.St0(regs, cells, first2, k2, p2, lim2, i))))) ->
  P(Cr.Cir.result.alloced(r, fuel, prog, regs, funcs, cells, k, U32.add(Cr.Cir.input.at(k), len), lim, i)):
  match r:
    case None{}:
      po
    case Some{+p}:
      g(k, len, p, lim, Cr.Cir.first(k, U32.add(Cr.Cir.input.at(k), len)), asm.start(cells, i, m, k, len, p, lim, ek, em, elim, el, er))

def asm.res.sized(nl: Maybe<&2, U32>, fuel: Nat, prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>, +k: U32,
  +lim: U32, +i: List<&2, Word(8n)>, +m: U32, -P: Wa.Wasm.Outcome -> Type, po: P(Wa.Wasm.Outcome.out_of_memory{}),
  ek: {k == Cr.Wasm.encode.len(Cr.Cir.Cell, cells) : U32},
  em: {U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) == True{} : Bool},
  elim: {lim == Wa.Wasm.min(m, 65536) : U32},
  el: {Wa.Wasm.length32(i) == nl : Maybe<&2, U32>},
  g: @k2: U32 -> @len2: U32 -> @p2: U32 -> @lim2: U32 -> @first2: U32 -> {I.Start(cells, i, m, k2, len2, p2, lim2, first2) == True{} : Bool} ->
    P(Cr.Cir.ended(Cr.Cir.exec.with(fuel, funcs, prog, I.St0(regs, cells, first2, k2, p2, lim2, i))))) ->
  P(Cr.Cir.result.sized(nl, fuel, prog, regs, funcs, cells, k, Cr.Cir.pages(Cr.Cir.input.at(k)), lim, i)):
  match nl:
    case None{}:
      po
    case Some{+len}:
      asm.res.alloced(Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim), fuel, prog, regs, funcs, cells, k, len, lim, i, m,
        P, po, ek, em, elim, el, {==}, g)

def asm.res.memory(ok: Bool, fuel: Nat, prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>, +k: U32,
  +lim: U32, +i: List<&2, Word(8n)>, +m: U32, -P: Wa.Wasm.Outcome -> Type, po: P(Wa.Wasm.Outcome.out_of_memory{}),
  ek: {k == Cr.Wasm.encode.len(Cr.Cir.Cell, cells) : U32},
  em: {U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) == ok : Bool},
  elim: {lim == Wa.Wasm.min(m, 65536) : U32},
  g: @k2: U32 -> @len2: U32 -> @p2: U32 -> @lim2: U32 -> @first2: U32 -> {I.Start(cells, i, m, k2, len2, p2, lim2, first2) == True{} : Bool} ->
    P(Cr.Cir.ended(Cr.Cir.exec.with(fuel, funcs, prog, I.St0(regs, cells, first2, k2, p2, lim2, i))))) ->
  P(Cr.Cir.result.memory(ok, fuel, prog, regs, funcs, cells, k, Cr.Cir.pages(Cr.Cir.input.at(k)), lim, i)):
  match ok:
    case False{}:
      po
    case True{}:
      asm.res.sized(Wa.Wasm.length32(i), fuel, prog, regs, funcs, cells, k, lim, i, m, P, po, ek, em, elim, {==}, g)

# what holds of every run from the start, and of out of memory, holds of
# Cir.result.with
def asm.res.on(fuel: Nat, prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32,
  -P: Wa.Wasm.Outcome -> Type, po: P(Wa.Wasm.Outcome.out_of_memory{}),
  g: @k2: U32 -> @len2: U32 -> @p2: U32 -> @lim2: U32 -> @first2: U32 -> {I.Start(cells, i, m, k2, len2, p2, lim2, first2) == True{} : Bool} ->
    P(Cr.Cir.ended(Cr.Cir.exec.with(fuel, funcs, prog, I.St0(regs, cells, first2, k2, p2, lim2, i))))) ->
  P(Cr.Cir.result.with(fuel, prog, regs, funcs, cells, i, m)):
  asm.res.memory(U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), m), fuel, prog, regs, funcs, cells,
    Cr.Wasm.encode.len(Cr.Cir.Cell, cells), Wa.Wasm.min(m, 65536), i, m, P, po, {==}, {==}, {==}, g)

def asm.rex.alloced(r: Maybe<&2, U32>, prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>, +k: U32,
  +len: U32, +lim: U32, +i: List<&2, Word(8n)>, +m: U32, -P: Wa.Wasm.Outcome -> Type, po: P(Wa.Wasm.Outcome.out_of_memory{}),
  ek: {k == Cr.Wasm.encode.len(Cr.Cir.Cell, cells) : U32},
  em: {U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) == True{} : Bool},
  elim: {lim == Wa.Wasm.min(m, 65536) : U32},
  el: {Wa.Wasm.length32(i) == Some{len} : Maybe<&2, U32>},
  er: {Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim) == r : Maybe<&2, U32>},
  g: @k2: U32 -> @len2: U32 -> @p2: U32 -> @lim2: U32 -> @first2: U32 -> {I.Start(cells, i, m, k2, len2, p2, lim2, first2) == True{} : Bool} ->
    &n: Nat -> P(Cr.Cir.ended(Cr.Cir.exec.with(n, funcs, prog, I.St0(regs, cells, first2, k2, p2, lim2, i))))) ->
  &n: Nat -> P(Cr.Cir.result.alloced(r, n, prog, regs, funcs, cells, k, U32.add(Cr.Cir.input.at(k), len), lim, i)):
  match r:
    case None{}:
      (0n, po)
    case Some{+p}:
      g(k, len, p, lim, Cr.Cir.first(k, U32.add(Cr.Cir.input.at(k), len)), asm.start(cells, i, m, k, len, p, lim, ek, em, elim, el, er))

def asm.rex.sized(nl: Maybe<&2, U32>, prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>, +k: U32,
  +lim: U32, +i: List<&2, Word(8n)>, +m: U32, -P: Wa.Wasm.Outcome -> Type, po: P(Wa.Wasm.Outcome.out_of_memory{}),
  ek: {k == Cr.Wasm.encode.len(Cr.Cir.Cell, cells) : U32},
  em: {U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) == True{} : Bool},
  elim: {lim == Wa.Wasm.min(m, 65536) : U32},
  el: {Wa.Wasm.length32(i) == nl : Maybe<&2, U32>},
  g: @k2: U32 -> @len2: U32 -> @p2: U32 -> @lim2: U32 -> @first2: U32 -> {I.Start(cells, i, m, k2, len2, p2, lim2, first2) == True{} : Bool} ->
    &n: Nat -> P(Cr.Cir.ended(Cr.Cir.exec.with(n, funcs, prog, I.St0(regs, cells, first2, k2, p2, lim2, i))))) ->
  &n: Nat -> P(Cr.Cir.result.sized(nl, n, prog, regs, funcs, cells, k, Cr.Cir.pages(Cr.Cir.input.at(k)), lim, i)):
  match nl:
    case None{}:
      (0n, po)
    case Some{+len}:
      asm.rex.alloced(Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim), prog, regs, funcs, cells, k, len, lim, i, m,
        P, po, ek, em, elim, el, {==}, g)

def asm.rex.memory(ok: Bool, prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>, +k: U32,
  +lim: U32, +i: List<&2, Word(8n)>, +m: U32, -P: Wa.Wasm.Outcome -> Type, po: P(Wa.Wasm.Outcome.out_of_memory{}),
  ek: {k == Cr.Wasm.encode.len(Cr.Cir.Cell, cells) : U32},
  em: {U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) == ok : Bool},
  elim: {lim == Wa.Wasm.min(m, 65536) : U32},
  g: @k2: U32 -> @len2: U32 -> @p2: U32 -> @lim2: U32 -> @first2: U32 -> {I.Start(cells, i, m, k2, len2, p2, lim2, first2) == True{} : Bool} ->
    &n: Nat -> P(Cr.Cir.ended(Cr.Cir.exec.with(n, funcs, prog, I.St0(regs, cells, first2, k2, p2, lim2, i))))) ->
  &n: Nat -> P(Cr.Cir.result.memory(ok, n, prog, regs, funcs, cells, k, Cr.Cir.pages(Cr.Cir.input.at(k)), lim, i)):
  match ok:
    case False{}:
      (0n, po)
    case True{}:
      asm.rex.sized(Wa.Wasm.length32(i), prog, regs, funcs, cells, k, lim, i, m, P, po, ek, em, elim, {==}, g)

# a fuel for each run from the start gives one for Cir.result.with, which runs
# out of memory or runs from the same start with any fuel
def asm.res.ex(prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32,
  -P: Wa.Wasm.Outcome -> Type, po: P(Wa.Wasm.Outcome.out_of_memory{}),
  g: @k2: U32 -> @len2: U32 -> @p2: U32 -> @lim2: U32 -> @first2: U32 -> {I.Start(cells, i, m, k2, len2, p2, lim2, first2) == True{} : Bool} ->
    &n: Nat -> P(Cr.Cir.ended(Cr.Cir.exec.with(n, funcs, prog, I.St0(regs, cells, first2, k2, p2, lim2, i))))) ->
  &n: Nat -> P(Cr.Cir.result.with(n, prog, regs, funcs, cells, i, m)):
  asm.rex.memory(U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), m), prog, regs, funcs, cells,
    Cr.Wasm.encode.len(Cr.Cir.Cell, cells), Wa.Wasm.min(m, 65536), i, m, P, po, {==}, {==}, {==}, g)


# what Cir.result.with does when it finds room for the image and the input
# (memory F): it runs the program from the start
def asm.rok.alloced(r: Maybe<&2, U32>, prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>, +k: U32,
  +len: U32, +lim: U32, +i: List<&2, Word(8n)>, +m: U32, -P: Wa.Wasm.Outcome -> Type,
  +ek: {k == Cr.Wasm.encode.len(Cr.Cir.Cell, cells) : U32},
  +em: {U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) == True{} : Bool},
  +elim: {lim == Wa.Wasm.min(m, 65536) : U32},
  +el: {Wa.Wasm.length32(i) == Some{len} : Maybe<&2, U32>},
  +er: {Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim) == r : Maybe<&2, U32>},
  +hr: {Me.Start.pg(r) == True{} : Bool},
  g: @k2: U32 -> @len2: U32 -> @p2: U32 -> @lim2: U32 -> @first2: U32 -> {I.Start(cells, i, m, k2, len2, p2, lim2, first2) == True{} : Bool} ->
    &n: Nat -> P(Cr.Cir.ended(Cr.Cir.exec.with(n, funcs, prog, I.St0(regs, cells, first2, k2, p2, lim2, i))))) ->
  &n: Nat -> P(Cr.Cir.result.alloced(r, n, prog, regs, funcs, cells, k, U32.add(Cr.Cir.input.at(k), len), lim, i)):
  match r:
    case None{}:
      K.bool.ff(&n: Nat -> P(Cr.Cir.result.alloced(None{}, n, prog, regs, funcs, cells, k, U32.add(Cr.Cir.input.at(k), len), lim, i)), hr)
    case Some{+p}:
      g(k, len, p, lim, Cr.Cir.first(k, U32.add(Cr.Cir.input.at(k), len)), asm.start(cells, i, m, k, len, p, lim, ek, em, elim, el, er))

def asm.rok.sized(nl: Maybe<&2, U32>, prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>, +k: U32,
  +lim: U32, +i: List<&2, Word(8n)>, +m: U32, -P: Wa.Wasm.Outcome -> Type,
  +ek: {k == Cr.Wasm.encode.len(Cr.Cir.Cell, cells) : U32},
  +em: {U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) == True{} : Bool},
  +elim: {lim == Wa.Wasm.min(m, 65536) : U32},
  +el: {Wa.Wasm.length32(i) == nl : Maybe<&2, U32>},
  +hl: {Me.Start.len(nl, k, Cr.Cir.pages(Cr.Cir.input.at(k)), lim) == True{} : Bool},
  g: @k2: U32 -> @len2: U32 -> @p2: U32 -> @lim2: U32 -> @first2: U32 -> {I.Start(cells, i, m, k2, len2, p2, lim2, first2) == True{} : Bool} ->
    &n: Nat -> P(Cr.Cir.ended(Cr.Cir.exec.with(n, funcs, prog, I.St0(regs, cells, first2, k2, p2, lim2, i))))) ->
  &n: Nat -> P(Cr.Cir.result.sized(nl, n, prog, regs, funcs, cells, k, Cr.Cir.pages(Cr.Cir.input.at(k)), lim, i)):
  match nl:
    case None{}:
      K.bool.ff(&n: Nat -> P(Cr.Cir.result.sized(None{}, n, prog, regs, funcs, cells, k, Cr.Cir.pages(Cr.Cir.input.at(k)), lim, i)), hl)
    case Some{+len}:
      asm.rok.alloced(Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim), prog, regs, funcs, cells, k, len, lim, i, m,
        P, ek, em, elim, el, {==}, hl, g)

def asm.rok.memory(ok: Bool, prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>, +k: U32,
  +lim: U32, +i: List<&2, Word(8n)>, +m: U32, -P: Wa.Wasm.Outcome -> Type,
  +ek: {k == Cr.Wasm.encode.len(Cr.Cir.Cell, cells) : U32},
  +em: {U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) == ok : Bool},
  +elim: {lim == Wa.Wasm.min(m, 65536) : U32},
  +hs: {Bool.and(ok, Me.Start.len(Wa.Wasm.length32(i), k, Cr.Cir.pages(Cr.Cir.input.at(k)), lim)) == True{} : Bool},
  g: @k2: U32 -> @len2: U32 -> @p2: U32 -> @lim2: U32 -> @first2: U32 -> {I.Start(cells, i, m, k2, len2, p2, lim2, first2) == True{} : Bool} ->
    &n: Nat -> P(Cr.Cir.ended(Cr.Cir.exec.with(n, funcs, prog, I.St0(regs, cells, first2, k2, p2, lim2, i))))) ->
  &n: Nat -> P(Cr.Cir.result.memory(ok, n, prog, regs, funcs, cells, k, Cr.Cir.pages(Cr.Cir.input.at(k)), lim, i)):
  match ok:
    case False{}:
      K.bool.ff(&n: Nat -> P(Cr.Cir.result.memory(False{}, n, prog, regs, funcs, cells, k, Cr.Cir.pages(Cr.Cir.input.at(k)), lim, i)), hs)
    case True{}:
      asm.rok.sized(Wa.Wasm.length32(i), prog, regs, funcs, cells, k, lim, i, m, P, ek, em, elim, {==}, hs, g)

def asm.rok.ex(prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32,
  -P: Wa.Wasm.Outcome -> Type, +hs: {Me.Start.ok(cells, i, m) == True{} : Bool},
  g: @k2: U32 -> @len2: U32 -> @p2: U32 -> @lim2: U32 -> @first2: U32 -> {I.Start(cells, i, m, k2, len2, p2, lim2, first2) == True{} : Bool} ->
    &n: Nat -> P(Cr.Cir.ended(Cr.Cir.exec.with(n, funcs, prog, I.St0(regs, cells, first2, k2, p2, lim2, i))))) ->
  &n: Nat -> P(Cr.Cir.result.with(n, prog, regs, funcs, cells, i, m)):
  asm.rok.memory(U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), m), prog, regs, funcs, cells,
    Cr.Wasm.encode.len(Cr.Cir.Cell, cells), Wa.Wasm.min(m, 65536), i, m, P, {==}, {==}, {==}, hs, g)

# The run
# -------

# Mach.code after M.input: the mode's set, then the loop
def Asm.rest() -> Cr.Cir.Stmt:
  Mc.M.do([Mc.M.set(Mc.R.mode(), Mc.M.c(0)), Asm.loop()])

def Asm.tail() -> Cr.Cir.Stmt:
  Mc.M.do([Asm.loop()])

# the start's abstract state
def Asm.s0(+i: List<&2, Word(8n)>) -> A.AS:
  A.AS{False{}, Pg.Program.start(i), []}

# M.input's post: MInv of the start term once the mode is 0, no static own cell, free == 0
def Asm.In(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +k: U32, +first: U32, +st: Cr.Cir.State) -> Bool:
  R.MInv(Asm.x0(ds, k, first), R.Mode0(st), Asm.s0(i)) &&
    Nat.is_eq(R.Stat(R.Mode0(st)), 0n) && U32.is_zero(Lg.St.free(st))

def asm.in.iv(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +k: U32, +first: U32, +st: Cr.Cir.State,
  +h: {Asm.In(ds, i, k, first, st) == True{} : Bool}) -> {R.MInv(Asm.x0(ds, k, first), R.Mode0(st), Asm.s0(i)) == True{} : Bool}:
  K.bool.and_l(R.MInv(Asm.x0(ds, k, first), R.Mode0(st), Asm.s0(i)), Nat.is_eq(R.Stat(R.Mode0(st)), 0n),
    K.bool.and_l(Bool.and(R.MInv(Asm.x0(ds, k, first), R.Mode0(st), Asm.s0(i)), Nat.is_eq(R.Stat(R.Mode0(st)), 0n)),
      U32.is_zero(Lg.St.free(st)), h))

# J at the loop's start: MInv, and the start term is canonical
def asm.j0(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +k: U32, +first: U32, +st: Cr.Cir.State,
  +iv: {Asm.In(ds, i, k, first, st) == True{} : Bool}) -> {Asm.J(Asm.x0(ds, k, first), R.Mode0(st), Asm.s0(i)) == True{} : Bool}:
  K.bool.and_i(R.MInv(Asm.x0(ds, k, first), R.Mode0(st), Asm.s0(i)), A.AS.ok0(ds, Asm.s0(i)),
    asm.in.iv(ds, i, k, first, st, iv), C.canon.start(i))

# the mode is a register of the state after M.input
def asm.hr0(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +k: U32, +first: U32, +st: Cr.Cir.State,
  +iv: {Asm.In(ds, i, k, first, st) == True{} : Bool}) -> {Nat.is_lt(Mc.R.mode(), Lg.St.nregs(st)) == True{} : Bool}:
  +x = Asm.x0(ds, k, first)
  +st1 = R.Mode0(st)
  +em = asm.mb.is(Lg.Reg(st1, Mc.R.mode()), 0, K.bool.and_l(R.MInv.mode(st1, False{}),
    Hp.H(x, st1, Hp.V.Live(st1), [Hp.Rt{Lg.St.reg(st1, Mc.R.focus()), 0n, Pg.Program.start(i)}], [], []),
    asm.in.iv(ds, i, k, first, st, iv)))
  (%Lg.nregs.set(st, Mc.R.mode(), 0) : {Nat.is_lt(Mc.R.mode(), _) == True{} : Bool}; Lg.reg.lt(st1, Mc.R.mode(), 0, em))

# a set with any helper functions (exec.go on Stmt.set ignores funcs once fuel is matched)
def asm.exec.set.with(n: Nat, +funcs: List<&2, Cr.Cir.Func>, +r: Nat, +e: Cr.Cir.Expr, +st: Cr.Cir.State, +v: U32,
  +he: {Cr.Cir.eval(e, st) == Some{v} : Maybe<&2, U32>}, +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}) ->
  {Cr.Cir.exec.with(n, funcs, Cr.Cir.Stmt.set{r, e}, st) == Cr.Cir.Out.next{Lg.St.set(st, r, v)} : Cr.Cir.Out}:
  match n:
    case 0n:
      Lg.exec.set(0n, r, e, st, v, he, hr)
    case 1n+p:
      Lg.exec.set(1n+p, r, e, st, v, he, hr)

# the rest of Mach.code after M.input, at any fuel: the loop's HE
def asm.run.rest(+n: Nat, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +k: U32, +first: U32, +st: Cr.Cir.State,
  +iv: {Asm.In(ds, i, k, first, st) == True{} : Bool}) ->
  Asm.Ps(Cr.Cir.exec.with(n, Mc.Mach.funcs(), Asm.rest(), st), q => st2 => Asm.HE(ds, Pg.Program.start(i), q, st2)):
  +set = Mc.M.set(Mc.R.mode(), Mc.M.c(0))
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.with(n, Mc.Mach.funcs(), Asm.rest(), st),
    Cr.Cir.exec.then(Cr.Cir.exec.with(n, Mc.Mach.funcs(), set, st), t => Cr.Cir.exec.with(n, Mc.Mach.funcs(), Asm.tail(), t)),
    LgP.lg.exec.seq.go(n, Mc.Mach.funcs(), False{}, set, Asm.tail(), st)) : Asm.Ps(_, q => st2 => Asm.HE(ds, Pg.Program.start(i), q, st2))
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.with(n, Mc.Mach.funcs(), set, st), Cr.Cir.Out.next{Lg.St.set(st, Mc.R.mode(), 0)},
    asm.exec.set.with(n, Mc.Mach.funcs(), Mc.R.mode(), Mc.M.c(0), st, 0, {==}, asm.hr0(ds, i, k, first, st, iv))) :
    Asm.Ps(Cr.Cir.exec.then(_, t => Cr.Cir.exec.with(n, Mc.Mach.funcs(), Asm.tail(), t)), q => st2 => Asm.HE(ds, Pg.Program.start(i), q, st2))
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.with(n, Mc.Mach.funcs(), Asm.tail(), R.Mode0(st)),
    Cr.Cir.exec.then(Cr.Cir.exec.with(n, Mc.Mach.funcs(), Asm.loop(), R.Mode0(st)), t => Cr.Cir.exec.with(n, Mc.Mach.funcs(), Cr.Cir.Stmt.nop{}, t)),
    LgP.lg.exec.seq.go(n, Mc.Mach.funcs(), False{}, Asm.loop(), Cr.Cir.Stmt.nop{}, R.Mode0(st))) : Asm.Ps(_, q => st2 => Asm.HE(ds, Pg.Program.start(i), q, st2))
  asm.ps.then(Cr.Cir.exec.with(n, Mc.Mach.funcs(), Asm.loop(), R.Mode0(st)), t => Cr.Cir.exec.with(n, Mc.Mach.funcs(), Cr.Cir.Stmt.nop{}, t),
    q => st2 => Asm.HE(ds, Pg.Program.start(i), q, st2),
    asm.post(n, Asm.x0(ds, k, first), R.Mode0(st), Asm.s0(i), asm.j0(ds, i, k, first, st, iv)))

# Mach.code after M.input's outcome r, at any fuel
def asm.run.go(r: Cr.Cir.Out, +n: Nat, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +k: U32, +pg: U32, +lim: U32,
  +first: U32,
  a: Or({r == Cr.Cir.Out.not_done{} : Cr.Cir.Out}, Lg.Ok(r, Lg.Lim(Asm.St0(ds, first, k, pg, lim, i)), R.Input.budget(first, i),
    st => {Asm.In(ds, i, k, first, st) == True{} : Bool}, Lg.No))) ->
  Asm.Ps(Cr.Cir.exec.then(r, t => Cr.Cir.exec.with(n, Mc.Mach.funcs(), Asm.rest(), t)), q => st2 => Asm.HE(ds, Pg.Program.start(i), q, st2)):
  match r:
    case Cr.Cir.Out.next{+st}:
      match a:
        case Inl{e}:
          Empty.absurd(Asm.Ps(Cr.Cir.exec.with(n, Mc.Mach.funcs(), Asm.rest(), st), q => st2 => Asm.HE(ds, Pg.Program.start(i), q, st2)),
            asm.nd(Cr.Cir.Out.next{st}, e, Unit{}))
        case Inr{iv}:
          asm.run.rest(n, ds, i, k, first, st, iv)
    case Cr.Cir.Out.br{+d, +st}:
      match a:
        case Inl{e}:
          asm.nd(Cr.Cir.Out.br{d, st}, e, Unit{})
        case Inr{z}:
          z
    case Cr.Cir.Out.halt{+q, +st2}:
      match a:
        case Inl{e}:
          Empty.absurd(Asm.HE(ds, Pg.Program.start(i), q, st2), asm.nd(Cr.Cir.Out.halt{q, st2}, e, Unit{}))
        case Inr{z}:
          Empty.absurd(Asm.HE(ds, Pg.Program.start(i), q, st2), z)
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      match a:
        case Inl{e}:
          asm.nd(Cr.Cir.Out.trap{}, e, Unit{})
        case Inr{z}:
          z
    case Cr.Cir.Out.not_done{}:
      Unit{}

# a run of Mach.code from the start halts only as HE says, from the start
# term, at any fuel
def asm.run.post(+n: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +k: U32, +len: U32,
  +pg: U32, +lim: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +s: {I.Start(Mc.Img.cells(ds), i, m, k, len, pg, lim, first) == True{} : Bool}) ->
  Asm.Ps(Cr.Cir.exec.with(n, Mc.Mach.funcs(), Mc.Mach.code(), Asm.St0(ds, first, k, pg, lim, i)), q => st2 => Asm.HE(ds, Pg.Program.start(i), q, st2)):
  +St0 = Asm.St0(ds, first, k, pg, lim, i)
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.with(n, Mc.Mach.funcs(), Mc.Mach.code(), St0),
    Cr.Cir.exec.then(Cr.Cir.exec.with(n, Mc.Mach.funcs(), Mc.M.input(), St0), t => Cr.Cir.exec.with(n, Mc.Mach.funcs(), Asm.rest(), t)),
    LgP.lg.exec.seq.go(n, Mc.Mach.funcs(), False{}, Mc.M.input(), Asm.rest(), St0)) : Asm.Ps(_, q => st2 => Asm.HE(ds, Pg.Program.start(i), q, st2))
  asm.run.go(Cr.Cir.exec.with(n, Mc.Mach.funcs(), Mc.M.input(), St0), n, ds, i, k, pg, lim, first,
    Lg.tot.any.go(Mc.Mach.funcs(), False{}, Mc.M.input(), St0, R.Input.budget(first, i), st => {Asm.In(ds, i, k, first, st) == True{} : Bool}, Lg.No,
      R.input.spec(Mc.Mach.funcs(), p, ds, i, m, k, len, pg, lim, first, rd, small, s), n))

# M.input with the fuel f1, then the loop with n2, are Mach.code with f1 + n2
def asm.run.fin(+mm: Bool, +o: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +k: U32, +pg: U32, +lim: U32,
  +first: U32, +f1: Nat, +n2: Nat, +st: Cr.Cir.State,
  +er1: {Cr.Cir.exec.with(f1, Mc.Mach.funcs(), Mc.M.input(), Asm.St0(ds, first, k, pg, lim, i)) == Cr.Cir.Out.next{st} : Cr.Cir.Out},
  +hr: {Nat.is_lt(Mc.R.mode(), Lg.St.nregs(st)) == True{} : Bool},
  +g2: Asm.Good(mm, o, Cr.Cir.exec.with(n2, Mc.Mach.funcs(), Asm.loop(), R.Mode0(st)))) ->
  Asm.Good(mm, o, Cr.Cir.exec.with(Nat.add(f1, n2), Mc.Mach.funcs(), Mc.Mach.code(), Asm.St0(ds, first, k, pg, lim, i))):
  +St0 = Asm.St0(ds, first, k, pg, lim, i)
  +n = Nat.add(f1, n2)
  +set = Mc.M.set(Mc.R.mode(), Mc.M.c(0))
  +d1 = Equal.cong(Cr.Cir.Out, Bool, x => Lg.Out.done(x), Cr.Cir.exec.with(f1, Mc.Mach.funcs(), Mc.M.input(), St0), Cr.Cir.Out.next{st}, er1)
  +e1 = Equal.trans(Cr.Cir.Out, Cr.Cir.exec.with(n, Mc.Mach.funcs(), Mc.M.input(), St0), Cr.Cir.exec.with(f1, Mc.Mach.funcs(), Mc.M.input(), St0), Cr.Cir.Out.next{st},
    Lg.exec.more.go(f1, n2, Mc.Mach.funcs(), False{}, Mc.M.input(), St0, d1), er1)
  +e5 = Equal.trans(Cr.Cir.Out, Cr.Cir.exec.with(n, Mc.Mach.funcs(), Asm.loop(), R.Mode0(st)), Cr.Cir.exec.with(Nat.add(n2, f1), Mc.Mach.funcs(), Asm.loop(), R.Mode0(st)),
    Cr.Cir.exec.with(n2, Mc.Mach.funcs(), Asm.loop(), R.Mode0(st)),
    Equal.cong(Nat, Cr.Cir.Out, g => Cr.Cir.exec.with(g, Mc.Mach.funcs(), Asm.loop(), R.Mode0(st)), n, Nat.add(n2, f1), LgP.lg.add_comm(f1, n2)),
    Lg.exec.more.go(n2, f1, Mc.Mach.funcs(), False{}, Asm.loop(), R.Mode0(st), asm.good.done(mm, o, Cr.Cir.exec.with(n2, Mc.Mach.funcs(), Asm.loop(), R.Mode0(st)), g2)))
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.with(n, Mc.Mach.funcs(), Mc.Mach.code(), St0),
    Cr.Cir.exec.then(Cr.Cir.exec.with(n, Mc.Mach.funcs(), Mc.M.input(), St0), t => Cr.Cir.exec.with(n, Mc.Mach.funcs(), Asm.rest(), t)),
    LgP.lg.exec.seq.go(n, Mc.Mach.funcs(), False{}, Mc.M.input(), Asm.rest(), St0)) : Asm.Good(mm, o, _)
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.with(n, Mc.Mach.funcs(), Mc.M.input(), St0), Cr.Cir.Out.next{st}, e1) :
    Asm.Good(mm, o, Cr.Cir.exec.then(_, t => Cr.Cir.exec.with(n, Mc.Mach.funcs(), Asm.rest(), t)))
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.with(n, Mc.Mach.funcs(), Asm.rest(), st),
    Cr.Cir.exec.then(Cr.Cir.exec.with(n, Mc.Mach.funcs(), set, st), t => Cr.Cir.exec.with(n, Mc.Mach.funcs(), Asm.tail(), t)),
    LgP.lg.exec.seq.go(n, Mc.Mach.funcs(), False{}, set, Asm.tail(), st)) : Asm.Good(mm, o, _)
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.with(n, Mc.Mach.funcs(), set, st), Cr.Cir.Out.next{Lg.St.set(st, Mc.R.mode(), 0)},
    asm.exec.set.with(n, Mc.Mach.funcs(), Mc.R.mode(), Mc.M.c(0), st, 0, {==}, hr)) : Asm.Good(mm, o, Cr.Cir.exec.then(_, t => Cr.Cir.exec.with(n, Mc.Mach.funcs(), Asm.tail(), t)))
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.with(n, Mc.Mach.funcs(), Asm.tail(), R.Mode0(st)),
    Cr.Cir.exec.then(Cr.Cir.exec.with(n, Mc.Mach.funcs(), Asm.loop(), R.Mode0(st)), t => Cr.Cir.exec.with(n, Mc.Mach.funcs(), Cr.Cir.Stmt.nop{}, t)),
    LgP.lg.exec.seq.go(n, Mc.Mach.funcs(), False{}, Asm.loop(), Cr.Cir.Stmt.nop{}, R.Mode0(st))) : Asm.Good(mm, o, _)
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.with(n, Mc.Mach.funcs(), Asm.loop(), R.Mode0(st)), Cr.Cir.exec.with(n2, Mc.Mach.funcs(), Asm.loop(), R.Mode0(st)), e5) :
    Asm.Good(mm, o, Cr.Cir.exec.then(_, t => Cr.Cir.exec.with(n, Mc.Mach.funcs(), Cr.Cir.Stmt.nop{}, t)))
  asm.good.then(mm, o, Cr.Cir.exec.with(n2, Mc.Mach.funcs(), Asm.loop(), R.Mode0(st)), t => Cr.Cir.exec.with(n, Mc.Mach.funcs(), Cr.Cir.Stmt.nop{}, t), g2)

# a fuel for the loop after M.input gives one for Mach.code
def asm.run.ex(+mm: Bool, +o: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +k: U32, +pg: U32, +lim: U32,
  +first: U32, +f1: Nat, +st: Cr.Cir.State,
  +er1: {Cr.Cir.exec.with(f1, Mc.Mach.funcs(), Mc.M.input(), Asm.St0(ds, first, k, pg, lim, i)) == Cr.Cir.Out.next{st} : Cr.Cir.Out},
  +hr: {Nat.is_lt(Mc.R.mode(), Lg.St.nregs(st)) == True{} : Bool},
  g: &r:Nat -> Asm.Good(mm, o, Cr.Cir.exec.with(r, Mc.Mach.funcs(), Asm.loop(), R.Mode0(st)))) ->
  &r:Nat -> Asm.Good(mm, o, Cr.Cir.exec.with(r, Mc.Mach.funcs(), Mc.Mach.code(), Asm.St0(ds, first, k, pg, lim, i))):
  match g:
    case Tuple{+n2, g2}:
      (Nat.add(f1, n2), asm.run.fin(mm, o, ds, i, k, pg, lim, first, f1, n2, st, er1, hr, g2))

# M.input that runs out of memory with the fuel f1 ends Mach.code so
def asm.run.oom(+o: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +k: U32, +pg: U32, +lim: U32, +first: U32,
  +f1: Nat, +er1: {Cr.Cir.exec.with(f1, Mc.Mach.funcs(), Mc.M.input(), Asm.St0(ds, first, k, pg, lim, i)) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out}) ->
  Asm.Good(False{}, o, Cr.Cir.exec.with(f1, Mc.Mach.funcs(), Mc.Mach.code(), Asm.St0(ds, first, k, pg, lim, i))):
  +St0 = Asm.St0(ds, first, k, pg, lim, i)
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.with(f1, Mc.Mach.funcs(), Mc.Mach.code(), St0),
    Cr.Cir.exec.then(Cr.Cir.exec.with(f1, Mc.Mach.funcs(), Mc.M.input(), St0), t => Cr.Cir.exec.with(f1, Mc.Mach.funcs(), Asm.rest(), t)),
    LgP.lg.exec.seq.go(f1, Mc.Mach.funcs(), False{}, Mc.M.input(), Asm.rest(), St0)) : Asm.Good(False{}, o, _)
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.with(f1, Mc.Mach.funcs(), Mc.M.input(), St0), Cr.Cir.Out.out_of_memory{}, er1) :
    Asm.Good(False{}, o, Cr.Cir.exec.then(_, t => Cr.Cir.exec.with(f1, Mc.Mach.funcs(), Asm.rest(), t)))
  Unit{}

# when Eval reaches the bytes o, Mach.code gives them or runs out of memory,
# by M.input's outcome r with the fuel f1
def asm.run.done.r(r: Cr.Cir.Out, +kk: Nat, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +k: U32, +pg: U32, +lim: U32,
  +first: U32, +o: List<&2, Word(8n)>, +f1: Nat,
  +er1: {Cr.Cir.exec.with(f1, Mc.Mach.funcs(), Mc.M.input(), Asm.St0(ds, first, k, pg, lim, i)) == r : Cr.Cir.Out},
  ok1: Lg.Ok(r, Lg.Lim(Asm.St0(ds, first, k, pg, lim, i)), R.Input.budget(first, i),
    st => {Asm.In(ds, i, k, first, st) == True{} : Bool}, Lg.No),
  +e: {Pg.Program.result(ds, El.Eval.steps(kk, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) ->
  &r:Nat -> Asm.Good(False{}, o, Cr.Cir.exec.with(r, Mc.Mach.funcs(), Mc.Mach.code(), Asm.St0(ds, first, k, pg, lim, i))):
  match r:
    case Cr.Cir.Out.next{+st}:
      +iv = {ok1 : {Asm.In(ds, i, k, first, st) == True{} : Bool}}
      asm.run.ex(False{}, o, ds, i, k, pg, lim, first, f1, st, er1, asm.hr0(ds, i, k, first, st, iv),
        asm.done(kk, 1n+A.AS.w(Asm.s0(i)), Asm.x0(ds, k, first), R.Mode0(st), Asm.s0(i), kk, o, asm.le.refl(kk), asm.lt.succ(A.AS.w(Asm.s0(i))),
          Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.result(ds, C.CSteps(kk, ds, Some{Pg.Program.start(i)})),
            Pg.Program.result(ds, El.Eval.steps(kk, ds, Pg.Program.start(i))), Some{o}, asm.cs.eval(ds, i, kk), e),
          asm.j0(ds, i, k, first, st, iv)))
    case Cr.Cir.Out.br{_, _}:
      Empty.absurd(&r:Nat -> Asm.Good(False{}, o, Cr.Cir.exec.with(r, Mc.Mach.funcs(), Mc.Mach.code(), Asm.St0(ds, first, k, pg, lim, i))), ok1)
    case Cr.Cir.Out.halt{_, _}:
      Empty.absurd(&r:Nat -> Asm.Good(False{}, o, Cr.Cir.exec.with(r, Mc.Mach.funcs(), Mc.Mach.code(), Asm.St0(ds, first, k, pg, lim, i))), ok1)
    case Cr.Cir.Out.out_of_memory{}:
      (f1, asm.run.oom(o, ds, i, k, pg, lim, first, f1, er1))
    case Cr.Cir.Out.trap{}:
      Empty.absurd(&r:Nat -> Asm.Good(False{}, o, Cr.Cir.exec.with(r, Mc.Mach.funcs(), Mc.Mach.code(), Asm.St0(ds, first, k, pg, lim, i))), ok1)
    case Cr.Cir.Out.not_done{}:
      Empty.absurd(&r:Nat -> Asm.Good(False{}, o, Cr.Cir.exec.with(r, Mc.Mach.funcs(), Mc.Mach.code(), Asm.St0(ds, first, k, pg, lim, i))), ok1)

def asm.run.done(+kk: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +o: List<&2, Word(8n)>,
  +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +s: {I.Start(Mc.Img.cells(ds), i, m, k, len, pg, lim, first) == True{} : Bool},
  +e: {Pg.Program.result(ds, El.Eval.steps(kk, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) ->
  &r:Nat -> Asm.Good(False{}, o, Cr.Cir.exec.with(r, Mc.Mach.funcs(), Mc.Mach.code(), Asm.St0(ds, first, k, pg, lim, i))):
  +St0 = Asm.St0(ds, first, k, pg, lim, i)
  +f1 = asm.tot.f(Mc.Mach.funcs(), Mc.M.input(), St0, R.Input.budget(first, i), st => {Asm.In(ds, i, k, first, st) == True{} : Bool}, Lg.No,
    R.input.spec(Mc.Mach.funcs(), p, ds, i, m, k, len, pg, lim, first, rd, small, s))
  ok1 = asm.tot.ok(Mc.Mach.funcs(), Mc.M.input(), St0, R.Input.budget(first, i), st => {Asm.In(ds, i, k, first, st) == True{} : Bool}, Lg.No,
    R.input.spec(Mc.Mach.funcs(), p, ds, i, m, k, len, pg, lim, first, rd, small, s))
  asm.run.done.r(Cr.Cir.exec.with(f1, Mc.Mach.funcs(), Mc.M.input(), St0), kk, ds, i, k, pg, lim, first, o, f1, {==}, ok1, e)

# within the memory F, Mach.code gives the bytes o, by M.input's outcome r
def asm.run.mem.r(r: Cr.Cir.Out, +kk: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32,
  +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32, +o: List<&2, Word(8n)>, +f1: Nat,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +s: {I.Start(Mc.Img.cells(ds), i, m, k, len, pg, lim, first) == True{} : Bool},
  +e: {Pg.Program.result(ds, El.Eval.steps(kk, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  +big: {Nat.is_le(Pg.Program.need(p, i, kk), Pg.Program.memory32(m)) == True{} : Bool},
  +er1: {Cr.Cir.exec.with(f1, Mc.Mach.funcs(), Mc.M.input(), Asm.St0(ds, first, k, pg, lim, i)) == r : Cr.Cir.Out},
  ok1: Lg.Ok(r, Lg.Lim(Asm.St0(ds, first, k, pg, lim, i)), R.Input.budget(first, i),
    st => {Asm.In(ds, i, k, first, st) == True{} : Bool}, Lg.No)) ->
  &r:Nat -> Asm.Good(True{}, o, Cr.Cir.exec.with(r, Mc.Mach.funcs(), Mc.Mach.code(), Asm.St0(ds, first, k, pg, lim, i))):
  match r:
    case Cr.Cir.Out.next{+st}:
      +iv = {ok1 : {Asm.In(ds, i, k, first, st) == True{} : Bool}}
      +St0 = Asm.St0(ds, first, k, pg, lim, i)
      +L0 = Lg.Lim(St0)
      +S = Pg.Program.largest(p, i, kk)
      +st1 = R.Mode0(st)
      +c = Me.Stat(st1)
      +im = Me.input.mem.with(Mc.Mach.funcs(), p, ds, i, m, k, len, pg, lim, first, kk, rd, small, s, f1, st, er1)
      +hc = K.bool.and_l(Nat.is_le(c, 6144n), Nat.is_le(Me.Mem.cells(st1), Me.Peak(ds, c, S)), im)
      +hm = K.bool.and_r(Nat.is_le(c, 6144n), Nat.is_le(Me.Mem.cells(st1), Me.Peak(ds, c, S)), im)
      +hf = K.bool.and_i(Bool.and(I.Start(Mc.Img.cells(ds), i, m, k, len, pg, lim, first), Nat.is_le(c, 6144n)),
        Nat.is_le(Pg.Program.need(p, i, kk), L0),
        K.bool.and_i(I.Start(Mc.Img.cells(ds), i, m, k, len, pg, lim, first), Nat.is_le(c, 6144n), s, hc),
        Me.need.lim(p, ds, i, m, k, len, pg, lim, first, kk, s, big))
      +el = Equal.trans(Nat, Lg.Lim(st1), Lg.Lim(st), L0, Lg.lim.set(st, Mc.R.mode(), 0),
        LgP.lg.lim.eq(st, St0, Lg.frame.fixed.go(f1, Mc.Mach.funcs(), False{}, Mc.M.input(), St0, st, er1)))
      +ht0 = C.Tm.is(C.CSteps(0n, ds, Some{Pg.Program.start(i)}), A.AS.term(Asm.s0(i)))
      +hs = K.bool.and_i(Bool.and(Bool.and(ht0, Nat.is_eq(Lg.Lim(st1), L0)), Nat.is_le(c, c)), Nat.is_le(Me.Mem.cells(st1), Me.Peak(ds, c, S)),
        K.bool.and_i(Bool.and(ht0, Nat.is_eq(Lg.Lim(st1), L0)), Nat.is_le(c, c),
          K.bool.and_i(ht0, Nat.is_eq(Lg.Lim(st1), L0), C.term.is_eq_refl(Pg.Program.start(i)),
            (%el : {Nat.is_eq(Lg.Lim(st1), _) == True{} : Bool}; K.nat.is_eq_refl(Lg.Lim(st1)))),
          LgP.lg.le_refl(c)), hm)
      asm.run.ex(True{}, o, ds, i, k, pg, lim, first, f1, st, er1, asm.hr0(ds, i, k, first, st, iv),
        asm.mem(kk, 1n+A.AS.w(Asm.s0(i)), p, ds, i, m, k, len, pg, lim, first, kk, o, c, 0n, kk, st1, Asm.s0(i), rd, e, hf,
          asm.le.refl(kk), asm.lt.succ(A.AS.w(Asm.s0(i))),
          Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.result(ds, C.CSteps(kk, ds, Some{Pg.Program.start(i)})),
            Pg.Program.result(ds, El.Eval.steps(kk, ds, Pg.Program.start(i))), Some{o}, asm.cs.eval(ds, i, kk), e),
          {==}, hs, asm.j0(ds, i, k, first, st, iv)))
    case Cr.Cir.Out.br{_, _}:
      Empty.absurd(&r:Nat -> Asm.Good(True{}, o, Cr.Cir.exec.with(r, Mc.Mach.funcs(), Mc.Mach.code(), Asm.St0(ds, first, k, pg, lim, i))), ok1)
    case Cr.Cir.Out.halt{_, _}:
      Empty.absurd(&r:Nat -> Asm.Good(True{}, o, Cr.Cir.exec.with(r, Mc.Mach.funcs(), Mc.Mach.code(), Asm.St0(ds, first, k, pg, lim, i))), ok1)
    case Cr.Cir.Out.out_of_memory{}:
      +St0 = Asm.St0(ds, first, k, pg, lim, i)
      +nd = Pg.Program.need(p, i, kk)
      Empty.absurd(&r:Nat -> Asm.Good(True{}, o, Cr.Cir.exec.with(r, Mc.Mach.funcs(), Mc.Mach.code(), St0)),
        asm.lt.abs(Lg.Lim(St0), R.Input.budget(first, i), ok1,
          asm.le.trans(R.Input.budget(first, i), nd, Lg.Lim(St0), Me.input.need(p, ds, i, m, k, len, pg, lim, first, kk, rd, s),
            Me.need.lim(p, ds, i, m, k, len, pg, lim, first, kk, s, big))))
    case Cr.Cir.Out.trap{}:
      Empty.absurd(&r:Nat -> Asm.Good(True{}, o, Cr.Cir.exec.with(r, Mc.Mach.funcs(), Mc.Mach.code(), Asm.St0(ds, first, k, pg, lim, i))), ok1)
    case Cr.Cir.Out.not_done{}:
      Empty.absurd(&r:Nat -> Asm.Good(True{}, o, Cr.Cir.exec.with(r, Mc.Mach.funcs(), Mc.Mach.code(), Asm.St0(ds, first, k, pg, lim, i))), ok1)

def asm.run.mem(+kk: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +o: List<&2, Word(8n)>,
  +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +s: {I.Start(Mc.Img.cells(ds), i, m, k, len, pg, lim, first) == True{} : Bool},
  +e: {Pg.Program.result(ds, El.Eval.steps(kk, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  +big: {Nat.is_le(Pg.Program.need(p, i, kk), Pg.Program.memory32(m)) == True{} : Bool}) ->
  &r:Nat -> Asm.Good(True{}, o, Cr.Cir.exec.with(r, Mc.Mach.funcs(), Mc.Mach.code(), Asm.St0(ds, first, k, pg, lim, i))):
  +St0 = Asm.St0(ds, first, k, pg, lim, i)
  +f1 = asm.tot.f(Mc.Mach.funcs(), Mc.M.input(), St0, R.Input.budget(first, i), st => {Asm.In(ds, i, k, first, st) == True{} : Bool}, Lg.No,
    R.input.spec(Mc.Mach.funcs(), p, ds, i, m, k, len, pg, lim, first, rd, small, s))
  ok1 = asm.tot.ok(Mc.Mach.funcs(), Mc.M.input(), St0, R.Input.budget(first, i), st => {Asm.In(ds, i, k, first, st) == True{} : Bool}, Lg.No,
    R.input.spec(Mc.Mach.funcs(), p, ds, i, m, k, len, pg, lim, first, rd, small, s))
  asm.run.mem.r(Cr.Cir.exec.with(f1, Mc.Mach.funcs(), Mc.M.input(), St0), kk, p, ds, i, m, k, len, pg, lim, first, o, f1, rd, small, s, e, big, {==}, ok1)

# How a run ends
# --------------

# the outcomes that are no trap
def Asm.nt(x: Wa.Wasm.Outcome) -> Type:
  match x:
    case Wa.Wasm.Outcome.result{_}:
      Unit
    case Wa.Wasm.Outcome.out_of_memory{}:
      Unit
    case Wa.Wasm.Outcome.no_result{}:
      Unit
    case Wa.Wasm.Outcome.unsupported{}:
      Unit
    case Wa.Wasm.Outcome.trap{}:
      Empty
    case Wa.Wasm.Outcome.not_done{}:
      Unit

# the outcomes that are no result
def Asm.nr(x: Wa.Wasm.Outcome) -> Type:
  match x:
    case Wa.Wasm.Outcome.result{_}:
      Empty
    case Wa.Wasm.Outcome.out_of_memory{}:
      Unit
    case Wa.Wasm.Outcome.no_result{}:
      Unit
    case Wa.Wasm.Outcome.unsupported{}:
      Unit
    case Wa.Wasm.Outcome.trap{}:
      Unit
    case Wa.Wasm.Outcome.not_done{}:
      Unit

def asm.oc.get(x: Wa.Wasm.Outcome, d: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match x:
    case Wa.Wasm.Outcome.result{y}:
      y
    case _:
      d

# result is one to one
def asm.oc.inj(+a: List<&2, Word(8n)>, -b: List<&2, Word(8n)>, e: {Wa.Wasm.Outcome.result{a} == Wa.Wasm.Outcome.result{b} : Wa.Wasm.Outcome}) ->
  {a == b : List<&2, Word(8n)>}:
  Equal.cong(Wa.Wasm.Outcome, List<&2, Word(8n)>, x => asm.oc.get(x, a), Wa.Wasm.Outcome.result{a}, Wa.Wasm.Outcome.result{b}, e)

# a run that halts with 0 gives its output as the host reads it
def asm.ended0(-s: U32, -fits: Bool, +out: List<&2, Word(8n)>, e0: {s == 0 : U32}) ->
  {Cr.Cir.ended.halt(U32.is_eq(s, 0), U32.is_eq(s, 1), U32.is_eq(s, 2), fits, out) == Cr.Cir.ended.output(fits, out) : Wa.Wasm.Outcome}:
  %Equal.sym(U32, s, 0, e0) : {Cr.Cir.ended.halt(U32.is_eq(_, 0), U32.is_eq(_, 1), U32.is_eq(_, 2), fits, out) == Cr.Cir.ended.output(fits, out) : Wa.Wasm.Outcome}
  {==}

# a run that halts with 2 gives no result
def asm.ended2(-s: U32, -fits: Bool, +out: List<&2, Word(8n)>, e2: {s == 2 : U32}) ->
  {Cr.Cir.ended.halt(U32.is_eq(s, 0), U32.is_eq(s, 1), U32.is_eq(s, 2), fits, out) == Wa.Wasm.Outcome.no_result{} : Wa.Wasm.Outcome}:
  %Equal.sym(U32, s, 2, e2) : {Cr.Cir.ended.halt(U32.is_eq(_, 0), U32.is_eq(_, 1), U32.is_eq(_, 2), fits, out) == Wa.Wasm.Outcome.no_result{} : Wa.Wasm.Outcome}
  {==}

# an output that the host reads as the result x is its bytes
def asm.output.inj(fits: Bool, +out: List<&2, Word(8n)>, -x: List<&2, Word(8n)>,
  e: {Cr.Cir.ended.output(fits, out) == Wa.Wasm.Outcome.result{x} : Wa.Wasm.Outcome}) ->
  {List.reverse(&2, Word(8n), out) == x : List<&2, Word(8n)>}:
  match fits:
    case True{}:
      asm.oc.inj(List.reverse(&2, Word(8n), out), x, e)
    case False{}:
      Empty.absurd({List.reverse(&2, Word(8n), out) == x : List<&2, Word(8n)>}, (%e : Asm.nr(_); Unit{}))

# at a halt 0, Fits.halt says the host's check
def asm.fits0(-s: U32, +F: Bool, e0: {s == 0 : U32}, hf: {Bool.or(Bool.not(U32.is_eq(s, 0)), F) == True{} : Bool}) -> {F == True{} : Bool}:
  (%e0 : {Bool.or(Bool.not(U32.is_eq(_, 0)), F) == True{} : Bool}; hf)

# a run that halts only as HE says, with its output in the memory at halt 0,
# never traps
def asm.safe.end(o: Cr.Cir.Out, -ds: List<&2, Bk.Def>, -t: Bk.Term,
  h: Asm.Ps(o, q => st2 => Asm.HE(ds, t, q, st2)), hf: {Me.Fits.halt(o) == True{} : Bool}) ->
  {Cr.Cir.ended(o) != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome}:
  match o:
    case Cr.Cir.Out.next{st}:
      e => (%e : Asm.nt(_); Unit{})
    case Cr.Cir.Out.br{_, _}:
      Empty.absurd({Wa.Wasm.Outcome.trap{} != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome}, h)
    case Cr.Cir.Out.halt{+s, Cr.Cir.State{regs, m, fr, +nx, fi, im, +pg, lim, inp, +out, +outn}}:
      match h:
        case Inl{y}:
          (+e0, _) = y
          +fits = Wa.Wasm.fits(pg, Cr.Cir.at(nx), outn)
          %Equal.sym(Wa.Wasm.Outcome, Cr.Cir.ended.halt(U32.is_eq(s, 0), U32.is_eq(s, 1), U32.is_eq(s, 2), fits, out),
            Cr.Cir.ended.output(fits, out), asm.ended0(s, fits, out, e0)) : {_ != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome}
          %Equal.sym(Bool, fits, True{}, asm.fits0(s, fits, e0, hf)) : {Cr.Cir.ended.output(_, out) != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome}
          e => (%e : Asm.nt(_); Unit{})
        case Inr{e2}:
          +fits = Wa.Wasm.fits(pg, Cr.Cir.at(nx), outn)
          %Equal.sym(Wa.Wasm.Outcome, Cr.Cir.ended.halt(U32.is_eq(s, 0), U32.is_eq(s, 1), U32.is_eq(s, 2), fits, out),
            Wa.Wasm.Outcome.no_result{}, asm.ended2(s, fits, out, e2)) : {_ != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome}
          e => (%e : Asm.nt(_); Unit{})
    case Cr.Cir.Out.out_of_memory{}:
      e => (%e : Asm.nt(_); Unit{})
    case Cr.Cir.Out.trap{}:
      Empty.absurd({Wa.Wasm.Outcome.trap{} != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome}, h)
    case Cr.Cir.Out.not_done{}:
      e => (%e : Asm.nt(_); Unit{})

# a halt 0 of the start term whose canonical steps reach its output gives
# Eval's result
def asm.sound.go(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, -s: U32, +out: List<&2, Word(8n)>,
  r: Sigma<&2, &2, Nat, n => {Pg.Program.result(ds, C.CSteps(n, ds, Some{Pg.Program.start(i)})) ==
  Some{List.reverse(&2, Word(8n), out)} : Maybe<&2, List<&2, Word(8n)>>}>, +fits: Bool, e0: {s == 0 : U32},
  e: {Cr.Cir.ended.halt(U32.is_eq(s, 0), U32.is_eq(s, 1), U32.is_eq(s, 2), fits, out) == Wa.Wasm.Outcome.result{x} : Wa.Wasm.Outcome}) ->
  &k: Nat -> {Pg.Program.result(ds, El.Eval.steps(k, ds, Pg.Program.start(i))) == Some{x} : Maybe<&2, List<&2, Word(8n)>>}:
  match r:
    case Tuple{+n, en}:
      +rx = asm.output.inj(fits, out, x, Equal.trans(Wa.Wasm.Outcome, Cr.Cir.ended.output(fits, out),
        Cr.Cir.ended.halt(U32.is_eq(s, 0), U32.is_eq(s, 1), U32.is_eq(s, 2), fits, out), Wa.Wasm.Outcome.result{x},
        Equal.sym(Wa.Wasm.Outcome, Cr.Cir.ended.halt(U32.is_eq(s, 0), U32.is_eq(s, 1), U32.is_eq(s, 2), fits, out),
          Cr.Cir.ended.output(fits, out), asm.ended0(s, fits, out, e0)), e))
      (n, Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i))),
        Pg.Program.result(ds, C.CSteps(n, ds, Some{Pg.Program.start(i)})), Some{x},
        Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.result(ds, C.CSteps(n, ds, Some{Pg.Program.start(i)})),
          Pg.Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i))), asm.cs.eval(ds, i, n)),
        (%rx : {Pg.Program.result(ds, C.CSteps(n, ds, Some{Pg.Program.start(i)})) == Some{_} : Maybe<&2, List<&2, Word(8n)>>}; en)))

# a result of a run of the start term that halts only as HE says is one that
# Eval reaches
def asm.sound.end(o: Cr.Cir.Out, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +x: List<&2, Word(8n)>,
  h: Asm.Ps(o, q => st2 => Asm.HE(ds, Pg.Program.start(i), q, st2)),
  e: {Cr.Cir.ended(o) == Wa.Wasm.Outcome.result{x} : Wa.Wasm.Outcome}) ->
  &k: Nat -> {Pg.Program.result(ds, El.Eval.steps(k, ds, Pg.Program.start(i))) == Some{x} : Maybe<&2, List<&2, Word(8n)>>}:
  match o:
    case Cr.Cir.Out.next{st}:
      Empty.absurd(&k: Nat -> {Pg.Program.result(ds, El.Eval.steps(k, ds, Pg.Program.start(i))) == Some{x} : Maybe<&2, List<&2, Word(8n)>>},
        (%e : Asm.nr(_); Unit{}))
    case Cr.Cir.Out.br{_, _}:
      Empty.absurd(&k: Nat -> {Pg.Program.result(ds, El.Eval.steps(k, ds, Pg.Program.start(i))) == Some{x} : Maybe<&2, List<&2, Word(8n)>>}, h)
    case Cr.Cir.Out.halt{+s, Cr.Cir.State{regs, m, fr, +nx, fi, im, +pg, lim, inp, +out, +outn}}:
      match h:
        case Inl{y}:
          (+e0, r) = y
          asm.sound.go(ds, i, x, s, out, r, Wa.Wasm.fits(pg, Cr.Cir.at(nx), outn), e0, e)
        case Inr{e2}:
          +fits = Wa.Wasm.fits(pg, Cr.Cir.at(nx), outn)
          Empty.absurd(&k: Nat -> {Pg.Program.result(ds, El.Eval.steps(k, ds, Pg.Program.start(i))) == Some{x} : Maybe<&2, List<&2, Word(8n)>>},
            (%Equal.trans(Wa.Wasm.Outcome, Wa.Wasm.Outcome.no_result{},
              Cr.Cir.ended.halt(U32.is_eq(s, 0), U32.is_eq(s, 1), U32.is_eq(s, 2), fits, out), Wa.Wasm.Outcome.result{x},
              Equal.sym(Wa.Wasm.Outcome, Cr.Cir.ended.halt(U32.is_eq(s, 0), U32.is_eq(s, 1), U32.is_eq(s, 2), fits, out),
                Wa.Wasm.Outcome.no_result{}, asm.ended2(s, fits, out, e2)), e) : Asm.nr(_); Unit{}))
    case Cr.Cir.Out.out_of_memory{}:
      Empty.absurd(&k: Nat -> {Pg.Program.result(ds, El.Eval.steps(k, ds, Pg.Program.start(i))) == Some{x} : Maybe<&2, List<&2, Word(8n)>>},
        (%e : Asm.nr(_); Unit{}))
    case Cr.Cir.Out.trap{}:
      Empty.absurd(&k: Nat -> {Pg.Program.result(ds, El.Eval.steps(k, ds, Pg.Program.start(i))) == Some{x} : Maybe<&2, List<&2, Word(8n)>>}, h)
    case Cr.Cir.Out.not_done{}:
      Empty.absurd(&k: Nat -> {Pg.Program.result(ds, El.Eval.steps(k, ds, Pg.Program.start(i))) == Some{x} : Maybe<&2, List<&2, Word(8n)>>},
        (%e : Asm.nr(_); Unit{}))

# a halt 0 with the output o in the memory gives the result o
def asm.halt.res(+s: U32, +nx: U32, +pg: U32, +outn: U32, +out: List<&2, Word(8n)>, +o: List<&2, Word(8n)>, +e0: {s == 0 : U32},
  eo: {List.reverse(&2, Word(8n), out) == o : List<&2, Word(8n)>},
  hf: {Bool.or(Bool.not(U32.is_eq(s, 0)), Wa.Wasm.fits(pg, Cr.Cir.at(nx), outn)) == True{} : Bool}) ->
  {Cr.Cir.ended.halt(U32.is_eq(s, 0), U32.is_eq(s, 1), U32.is_eq(s, 2), Wa.Wasm.fits(pg, Cr.Cir.at(nx), outn), out) ==
    Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  +fits = Wa.Wasm.fits(pg, Cr.Cir.at(nx), outn)
  Equal.trans(Wa.Wasm.Outcome, Cr.Cir.ended.halt(U32.is_eq(s, 0), U32.is_eq(s, 1), U32.is_eq(s, 2), fits, out),
    Cr.Cir.ended.output(fits, out), Wa.Wasm.Outcome.result{o}, asm.ended0(s, fits, out, e0),
    (%Equal.sym(Bool, fits, True{}, asm.fits0(s, fits, e0, hf)) : {Cr.Cir.ended.output(_, out) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome};
      Equal.cong(List<&2, Word(8n)>, Wa.Wasm.Outcome, y => Wa.Wasm.Outcome.result{y}, List.reverse(&2, Word(8n), out), o, eo)))

# a run that gives the bytes o, or runs out of memory, ends so, when its
# output is in the memory at halt 0
def asm.good.end(+o: List<&2, Word(8n)>, r: Cr.Cir.Out, g: Asm.Good(False{}, o, r), hf: {Me.Fits.halt(r) == True{} : Bool}) ->
  Or({Cr.Cir.ended(r) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}, {Cr.Cir.ended(r) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}):
  match r:
    case Cr.Cir.Out.next{st}:
      Empty.absurd(Or({Wa.Wasm.Outcome.no_result{} == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
        {Wa.Wasm.Outcome.no_result{} == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}), g)
    case Cr.Cir.Out.br{_, _}:
      Empty.absurd(Or({Wa.Wasm.Outcome.trap{} == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
        {Wa.Wasm.Outcome.trap{} == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}), g)
    case Cr.Cir.Out.halt{+s, Cr.Cir.State{regs, m, fr, +nx, fi, im, +pg, lim, inp, +out, +outn}}:
      match g:
        case Tuple{+e0, eo}:
          Inl{asm.halt.res(s, nx, pg, outn, out, o, e0, eo, hf)}
    case Cr.Cir.Out.out_of_memory{}:
      Inr{{==}}
    case Cr.Cir.Out.trap{}:
      Empty.absurd(Or({Wa.Wasm.Outcome.trap{} == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
        {Wa.Wasm.Outcome.trap{} == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}), g)
    case Cr.Cir.Out.not_done{}:
      Empty.absurd(Or({Wa.Wasm.Outcome.not_done{} == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
        {Wa.Wasm.Outcome.not_done{} == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}), g)

# a run that gives the bytes o ends so, when its output is in the memory
def asm.good.res(+o: List<&2, Word(8n)>, r: Cr.Cir.Out, g: Asm.Good(True{}, o, r), hf: {Me.Fits.halt(r) == True{} : Bool}) ->
  {Cr.Cir.ended(r) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  match r:
    case Cr.Cir.Out.next{st}:
      Empty.absurd({Wa.Wasm.Outcome.no_result{} == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}, g)
    case Cr.Cir.Out.br{_, _}:
      Empty.absurd({Wa.Wasm.Outcome.trap{} == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}, g)
    case Cr.Cir.Out.halt{+s, Cr.Cir.State{regs, m, fr, +nx, fi, im, +pg, lim, inp, +out, +outn}}:
      match g:
        case Tuple{+e0, eo}:
          asm.halt.res(s, nx, pg, outn, out, o, e0, eo, hf)
    case Cr.Cir.Out.out_of_memory{}:
      Empty.absurd({Wa.Wasm.Outcome.out_of_memory{} == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}, g)
    case Cr.Cir.Out.trap{}:
      Empty.absurd({Wa.Wasm.Outcome.trap{} == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}, g)
    case Cr.Cir.Out.not_done{}:
      Empty.absurd({Wa.Wasm.Outcome.not_done{} == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}, g)

# a fuel that gives o (or out of memory) for the run from the start ends it so
def asm.comp.go(+o: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +k: U32, +pg: U32, +lim: U32, +first: U32,
  g: &r:Nat -> Asm.Good(False{}, o, Cr.Cir.exec.with(r, Mc.Mach.funcs(), Mc.Mach.code(), Asm.St0(ds, first, k, pg, lim, i)))) ->
  &n:Nat -> Or({Cr.Cir.ended(Cr.Cir.exec.with(n, Mc.Mach.funcs(), Mc.Mach.code(), I.St0(Mc.Mach.regs(), Mc.Img.cells(ds), first, k, pg, lim, i))) ==
    Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
    {Cr.Cir.ended(Cr.Cir.exec.with(n, Mc.Mach.funcs(), Mc.Mach.code(), I.St0(Mc.Mach.regs(), Mc.Img.cells(ds), first, k, pg, lim, i))) ==
      Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}):
  match g:
    case Tuple{+n, g1}:
      (n, asm.good.end(o, Cr.Cir.exec.with(n, Mc.Mach.funcs(), Mc.Mach.code(), Asm.St0(ds, first, k, pg, lim, i)), g1,
        Me.code.fits.with(n, Mc.Mach.funcs(), Mc.Img.cells(ds), first, k, pg, lim, i)))

def asm.memo.go(+o: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +k: U32, +pg: U32, +lim: U32, +first: U32,
  g: &r:Nat -> Asm.Good(True{}, o, Cr.Cir.exec.with(r, Mc.Mach.funcs(), Mc.Mach.code(), Asm.St0(ds, first, k, pg, lim, i)))) ->
  &n:Nat -> {Cr.Cir.ended(Cr.Cir.exec.with(n, Mc.Mach.funcs(), Mc.Mach.code(), I.St0(Mc.Mach.regs(), Mc.Img.cells(ds), first, k, pg, lim, i))) ==
    Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  match g:
    case Tuple{+n, g1}:
      (n, asm.good.res(o, Cr.Cir.exec.with(n, Mc.Mach.funcs(), Mc.Mach.code(), Asm.St0(ds, first, k, pg, lim, i)), g1,
        Me.code.fits.with(n, Mc.Mach.funcs(), Mc.Img.cells(ds), first, k, pg, lim, i)))

# Layer B
# -------
#
# The lemmas of runs_as_eval.bend, with exactly their types.

def asm.safe(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +n: Nat,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool}) ->
  {Cr.Cir.result.with(n, Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), Mc.Img.cells(ds), i, m) != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome}:
  asm.res.on(n, Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), Mc.Img.cells(ds), i, m, x => {x != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome},
    e => (%e : Asm.nt(_); Unit{}),
    +k => +len => +pg => +lim => +first => +s =>
      asm.safe.end(Cr.Cir.exec.with(n, Mc.Mach.funcs(), Mc.Mach.code(), Asm.St0(ds, first, k, pg, lim, i)), ds, Pg.Program.start(i),
        asm.run.post(n, p, ds, i, m, k, len, pg, lim, first, rd, small, s), Me.code.fits.with(n, Mc.Mach.funcs(), Mc.Img.cells(ds), first, k, pg, lim, i)))

def asm.sound(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +n: Nat, +o: List<&2, Word(8n)>,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  e: {Cr.Cir.result.with(n, Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), Mc.Img.cells(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}) ->
  &k:Nat -> {Pg.Program.result(ds, El.Eval.steps(k, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  asm.res.on(n, Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), Mc.Img.cells(ds), i, m,
    x => {x == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome} ->
      &k:Nat -> {Pg.Program.result(ds, El.Eval.steps(k, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
    e2 => Empty.absurd(&k:Nat -> {Pg.Program.result(ds, El.Eval.steps(k, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
      (%e2 : Asm.nr(_); Unit{})),
    +k => +len => +pg => +lim => +first => +s => e2 =>
      asm.sound.end(Cr.Cir.exec.with(n, Mc.Mach.funcs(), Mc.Mach.code(), Asm.St0(ds, first, k, pg, lim, i)), ds, i, o,
        asm.run.post(n, p, ds, i, m, k, len, pg, lim, first, rd, small, s), e2), e)

def asm.complete(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +kk: Nat, +o: List<&2, Word(8n)>,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +e: {Pg.Program.result(ds, El.Eval.steps(kk, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) ->
  &n:Nat -> Or({Cr.Cir.result.with(n, Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), Mc.Img.cells(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
    {Cr.Cir.result.with(n, Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), Mc.Img.cells(ds), i, m) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}):
  asm.res.ex(Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), Mc.Img.cells(ds), i, m,
    x => Or({x == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}, {x == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}),
    Inr{{==}},
    +k => +len => +pg => +lim => +first => +s =>
      asm.comp.go(o, ds, i, k, pg, lim, first, asm.run.done(kk, p, ds, i, m, o, k, len, pg, lim, first, rd, small, s, e)))

def asm.memory(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +kk: Nat, +o: List<&2, Word(8n)>,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +e: {Pg.Program.result(ds, El.Eval.steps(kk, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  +big: {Nat.is_le(Pg.Program.need(p, i, kk), Pg.Program.memory32(m)) == True{} : Bool}) ->
  &n:Nat -> {Cr.Cir.result.with(n, Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), Mc.Img.cells(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  asm.rok.ex(Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), Mc.Img.cells(ds), i, m, x => {x == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
    Me.start.ok(p, ds, i, m, kk, rd, big),
    +k => +len => +pg => +lim => +first => +s =>
      asm.memo.go(o, ds, i, k, pg, lim, first, asm.run.mem(kk, p, ds, i, m, o, k, len, pg, lim, first, rd, small, s, e, big)))

# B: the machine never makes an access that its module could not make the
# same way
def mach.safe.proof(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +n: Nat,
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  small: {Mc.Img.small(p, 0) == True{} : Bool}
) -> {Cr.Cir.result.with(n, Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), Mc.Img.cells(ds), i, m) != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome}:
  asm.safe(p, ds, i, m, n, rd, small)

# B: a result of the machine is the list of bytes of a value that Eval reaches
def mach.sound.proof(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +n: Nat, +o: List<&2, Word(8n)>,
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  small: {Mc.Img.small(p, 0) == True{} : Bool},
  e: {Cr.Cir.result.with(n, Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), Mc.Img.cells(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}
) -> &k:Nat -> {Pg.Program.result(ds, El.Eval.steps(k, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  asm.sound(p, ds, i, m, n, o, rd, small, e)

# B: when Eval reaches a list of bytes, the machine gives it, or runs out of
# memory
def mach.complete.proof(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +k: Nat, +o: List<&2, Word(8n)>,
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  small: {Mc.Img.small(p, 0) == True{} : Bool},
  e: {Pg.Program.result(ds, El.Eval.steps(k, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
) -> &n:Nat -> Or({Cr.Cir.result.with(n, Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), Mc.Img.cells(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
  {Cr.Cir.result.with(n, Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), Mc.Img.cells(ds), i, m) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}):
  asm.complete(p, ds, i, m, k, o, rd, small, e)

# B: with the memory of README 3.1, the machine gives the list of bytes
def mach.memory.proof(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +k: Nat, +o: List<&2, Word(8n)>,
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  small: {Mc.Img.small(p, 0) == True{} : Bool},
  e: {Pg.Program.result(ds, El.Eval.steps(k, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  big: {Nat.is_le(Pg.Program.need(p, i, k), Pg.Program.memory32(m)) == True{} : Bool}
) -> &n:Nat -> {Cr.Cir.result.with(n, Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), Mc.Img.cells(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  asm.memory(p, ds, i, m, k, o, rd, small, e, big)
