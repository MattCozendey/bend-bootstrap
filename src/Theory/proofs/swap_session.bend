import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Shared/proofs/kit.bend as K
import ../impl.bend as Th
import ../claims.bend as Cl
import ./run_live_alive.bend as A
import ../../Program/impl.bend as Pg
import ../../Session/impl.bend as Ss
import ../../Compiler/Prims/proofs/kit.bend as Np
import ./run_live.bend as RL
import ./at_head.bend as Hd
import ../../Compiler/Prims/proofs/terms.bend as Te
import ../../Compiler/Select/proofs/terms.bend as Te2
import ../../Compiler/Build/proofs/terms.bend as Te3

# What a session gives, with swapped calls
# ========================================

# Pairs that convert
# ------------------

# Requests that convert
# ---------------------


def step_kind(s: Maybe<&2, Ss.Session.Step>) -> Nat:
  match s:
    case None{}:
      0n
    case Some{Ss.Session.Step.halt{_}}:
      1n
    case Some{Ss.Session.Step.do{_, _}}:
      2n

def steps_apart(-J: Type, -a: Maybe<&2, Ss.Session.Step>, -b: Maybe<&2, Ss.Session.Step>, h: {a == b : Maybe<&2, Ss.Session.Step>}, r: K.No(Nat.is_eq(step_kind(a), step_kind(b))), s: K.Yes(Nat.is_eq(step_kind(b), step_kind(b)))) -> J:
  K.ft(J, (%s : {_ == False{} : Bool}; (%h : K.No(Nat.is_eq(step_kind(_), step_kind(b))); r)))

# v asks for req and hands on k
type IsDo<-v: Bk.Term, -req: List<&2, Word(8n)>, -k: Bk.Term> is Data:
  IsDo{rq: Bk.Term, e: {v == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Ss.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, b: {Pg.Program.unbytes(rq) == Some{req} : Maybe<&2, List<&2, Word(8n)>>}}

# as_do reads a pair of a name, and so on: what does not have the form is no Do
def Do(-req: List<&2, Word(8n)>, -k: Bk.Term, +t: Bk.Term) -> Type:
  {Ss.Session.unstep.from_do(Ss.Session.unstep.as_do(t)) == Some{Ss.Session.Step.do{req, k}} : Maybe<&2, Ss.Session.Step>} -> IsDo<t, req, k>

def no_do(-t: Bk.Term, -req: List<&2, Word(8n)>, -k: Bk.Term, e: {Ss.Session.unstep.as_do(t) == None{} : Maybe<&2, Ss.Session.DoPayload>}) -> Do(req, k, t):
  h => steps_apart(IsDo<t, req, k>, None{}, Some{Ss.Session.Step.do{req, k}}, (%e : {Ss.Session.unstep.from_do(_) == Some{Ss.Session.Step.do{req, k}} : Maybe<&2, Ss.Session.Step>}; h), {==}, {==})

def no_at(-C: Bk.Term -> Bk.Term, -hd: Bk.Term -> Bool, u: Bk.Term, -req: List<&2, Word(8n)>, -k: Bk.Term, n: K.No(hd(u)),
  s: Hd.Same<Maybe<&2, Ss.Session.DoPayload>, v => Ss.Session.unstep.as_do(C(v)), v => Hd.pick(Maybe<&2, Ss.Session.DoPayload>, hd(v), Ss.Session.unstep.as_do(C(v)), None{})>) -> Do(req, k, C(u)):
  no_do(C(u), req, k, Hd.off(Maybe<&2, Ss.Session.DoPayload>, hd, v => Ss.Session.unstep.as_do(C(v)), v => None{}, u, n, s))

def do_3(q: Bk.Quan, +x: List<&2, Word(8n)>, +r: Bk.Term, +a: Bk.Term, +b: Bk.Term, -req: List<&2, Word(8n)>, -k: Bk.Term) -> Do(req, k, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{x}, Bk.Term.Tup{Bk.Quan.Q1{}, r, Bk.Term.Tup{q, a, b}}}):
  match q:
    case Bk.Quan.Q0{}:
      no_do(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{x}, Bk.Term.Tup{Bk.Quan.Q1{}, r, Bk.Term.Tup{Bk.Quan.Q0{}, a, b}}}, req, k, {==})
    case Bk.Quan.Q1{}:
      -t2: Ss.Session.Step = Ss.Session.Step.do{req, k}
      Hd.lab(b, v => Do(req, k, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{x}, Bk.Term.Tup{Bk.Quan.Q1{}, r, Te2.Tup.Q12(a, v)}}), y => h => (-t1 = Te3.Tup.Lab(x, r, a, y); {\{True: \{Some: +bs => eo2 => em2 => h2 => (+o1 = eo2; +h1 = h2; %Equal.cong(Maybe<&2, Ss.Session.Step>, Bk.Term, s => {\{Some: \{Ss.Session.Step.do: _ => k2 => k2; \{Ss.Session.Step.halt: _ => Bk.Term.Rfl{}; \{}}}; \{None: Bk.Term.Rfl{}; \{}}} : @s3: Maybe<&2, Ss.Session.Step> -> Bk.Term}(s), Some{Ss.Session.Step.do{bs, a}}, Some{t2}, h1) : IsDo<t1, req, _>; IsDo{r, (%Np.name.eq(x, Ss.Session.name.do(), K.and.l(Te2.is_eq.do(x), Te3.is_eq.unit(y), o1)) : {t1 == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Te.Tup.Tup(r, a)} : Bk.Term}; %Np.name.eq(y, Pg.Program.name.unit(), K.and.r(Te2.is_eq.do(x), Te3.is_eq.unit(y), o1)) : {t1 == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{x}, Bk.Term.Tup{Bk.Quan.Q1{}, r, Bk.Term.Tup{Bk.Quan.Q1{}, a, Bk.Term.Lab{_}}}} : Bk.Term}; {==}), (%Equal.cong(Maybe<&2, Ss.Session.Step>, List<&2, Word(8n)>, s => {\{Some: \{Ss.Session.Step.halt: x2 => x2; \{Ss.Session.Step.do: x2 => _ => x2; \{}}}; \{None: Nil{}; \{}}} : @s2: Maybe<&2, Ss.Session.Step> -> List<&2, Word(8n)>}(s), Some{Ss.Session.Step.do{bs, a}}, Some{t2}, h1) : {Pg.Program.unbytes(r) == Some{_} : Maybe<&2, List<&2, Word(8n)>>}; em2)}); \{None: eo2 => em2 => h2 => steps_apart(IsDo<t1, req, k>, None{}, Some{t2}, h2, {==}, {==}); \{}}}; \{False: _ => eo2 => em2 => h2 => steps_apart(IsDo<t1, req, k>, None{}, Some{t2}, h2, {==}, {==}); \{}}} : @ok2: Bool -> @m2: Maybe<&2, List<&2, Word(8n)>> -> @eo2: {Bool.and(Te2.is_eq.do(x), Te3.is_eq.unit(y)) == ok2 : Bool} -> @em2: {Pg.Program.unbytes(r) == m2 : Maybe<&2, List<&2, Word(8n)>>} -> @h2: {Ss.Session.unstep.from_do(Ss.Session.unstep.do(ok2, m2, a)) == Some{t2} : Maybe<&2, Ss.Session.Step>} -> IsDo<t1, req, k>}(Te2.is_eq.do(x) && Te3.is_eq.unit(y), Pg.Program.unbytes(r), {==}, {==}, h)), u => n => no_at(v => Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{x}, Bk.Term.Tup{Bk.Quan.Q1{}, r, Te2.Tup.Q12(a, v)}}, Hd.is_lab, u, req, k, n, Hd.Same{{==}}))
    case Bk.Quan.Q2{}:
      no_do(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{x}, Bk.Term.Tup{Bk.Quan.Q1{}, r, Bk.Term.Tup{Bk.Quan.Q2{}, a, b}}}, req, k, {==})

def do_2(q: Bk.Quan, +x: List<&2, Word(8n)>, +r: Bk.Term, +b: Bk.Term, -req: List<&2, Word(8n)>, -k: Bk.Term) -> Do(req, k, Te3.Tup.Q13(x, q, r, b)):
  match q:
    case Bk.Quan.Q0{}:
      no_do(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{x}, Bk.Term.Tup{Bk.Quan.Q0{}, r, b}}, req, k, {==})
    case Bk.Quan.Q1{}:
      Hd.tup(b, v => Do(req, k, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{x}, Te2.Tup.Q12(r, v)}), q => a => b => do_3(q, x, r, a, b, req, k), u => n => no_at(v => Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{x}, Te2.Tup.Q12(r, v)}, Hd.is_tup, u, req, k, n, Hd.Same{{==}}))
    case Bk.Quan.Q2{}:
      no_do(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{x}, Bk.Term.Tup{Bk.Quan.Q2{}, r, b}}, req, k, {==})

def do_1(q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, -req: List<&2, Word(8n)>, -k: Bk.Term) -> Do(req, k, Bk.Term.Tup{q, a, b}):
  match q:
    case Bk.Quan.Q0{}:
      no_do(Bk.Term.Tup{Bk.Quan.Q0{}, a, b}, req, k, {==})
    case Bk.Quan.Q1{}:
      Hd.lab(a, v => Do(req, k, Te2.Tup.Q12(v, b)), x => Hd.tup(b, v => Do(req, k, Te2.Tup.Q1(x, v)), q => r => b => do_2(q, x, r, b, req, k), u => n => no_at(v => Te2.Tup.Q1(x, v), Hd.is_tup, u, req, k, n, Hd.Same{{==}})), u => n => no_at(v => Te2.Tup.Q12(v, b), Hd.is_lab, u, req, k, n, Hd.Same{{==}}))
    case Bk.Quan.Q2{}:
      no_do(Bk.Term.Tup{Bk.Quan.Q2{}, a, b}, req, k, {==})

def is_do(t: Bk.Term, -req: List<&2, Word(8n)>, -k: Bk.Term) -> Do(req, k, t):
  Hd.tup(t, v => Do(req, k, v), q => a => b => do_1(q, a, b, req, k), u => n => no_at(v => v, Hd.is_tup, u, req, k, n, Hd.Same{{==}}))

# Session.unstep, read back
def do.of(m: Maybe<&2, List<&2, Word(8n)>>, +v: Bk.Term, -req: List<&2, Word(8n)>, -k: Bk.Term, h: {Ss.Session.unstep.or_do(m, v) == Some{Ss.Session.Step.do{req, k}} : Maybe<&2, Ss.Session.Step>}) -> IsDo<v, req, k>:
  match m:
    case Some{+x}:
      steps_apart(IsDo<v, req, k>, Some{Ss.Session.Step.halt{x}}, Some{Ss.Session.Step.do{req, k}}, h, {==}, {==})
    case None{}:
      is_do(v, req, k, h)

# Both turns
# ----------

def good_b(+q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +ds: List<&2, Bk.Def>, +g: K.Yes(RL.Term.good(Bk.Term.Tup{q, a, b}, ds))) -> K.Yes(RL.Term.good(b, ds)):
  RL.good.of(b, ds, K.and.r(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n), RL.good.c(Bk.Term.Tup{q, a, b}, ds, g)), K.and.r(A.when.alive(q, a, ds), A.Term.alive(b, ds, Nil{}), RL.good.a(Bk.Term.Tup{q, a, b}, ds, g)))

def good_a(+a: Bk.Term, +b: Bk.Term, +ds: List<&2, Bk.Def>, +g: K.Yes(RL.Term.good(Te2.Tup.Q12(a, b), ds))) -> K.Yes(RL.Term.good(a, ds)):
  RL.good.of(a, ds, K.and.l(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n), RL.good.c(Te2.Tup.Q12(a, b), ds, g)), K.and.l(A.Term.alive(a, ds, Nil{}), A.Term.alive(b, ds, Nil{}), RL.good.a(Te2.Tup.Q12(a, b), ds, g)))

# The bytes of an answer
# ----------------------

def word_closed(n: Nat, w: Word(n)) -> K.Yes(Th.Term.is_closed(Pg.Program.word(n, w), 0n)):
  match n:
    case 0n:
      {==}
    case 1n++p:
      match w:
        case WCon{True{}, +t}:
          K.and.i(Th.Term.is_closed(Pg.Program.word(p, t), 0n), True{}, word_closed(p, t), {==})
        case WCon{False{}, +t}:
          K.and.i(Th.Term.is_closed(Pg.Program.word(p, t), 0n), True{}, word_closed(p, t), {==})

def bytes_closed(i: List<&2, Word(8n)>) -> K.Yes(Th.Term.is_closed(Pg.Program.bytes(i), 0n)):
  match i:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      -t1 = Th.Term.is_closed(Pg.Program.bytes(rest), 0n)
      K.and.i(Th.Term.is_closed(Pg.Program.word(8n, x), 0n), Bool.and(t1, True{}), word_closed(8n, x), K.and.i(t1, True{}, bytes_closed(rest), {==}))

def word_alive(n: Nat, w: Word(n), +ds: List<&2, Bk.Def>) -> K.Yes(A.Term.alive(Pg.Program.word(n, w), ds, Nil{})):
  match n:
    case 0n:
      {==}
    case 1n++p:
      match w:
        case WCon{True{}, +t}:
          K.and.i(A.Term.alive(Pg.Program.word(p, t), ds, Nil{}), True{}, word_alive(p, t, ds), {==})
        case WCon{False{}, +t}:
          K.and.i(A.Term.alive(Pg.Program.word(p, t), ds, Nil{}), True{}, word_alive(p, t, ds), {==})

def bytes_alive(i: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>) -> K.Yes(A.Term.alive(Pg.Program.bytes(i), ds, Nil{})):
  match i:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      -t1 = A.Term.alive(Pg.Program.bytes(rest), ds, Nil{})
      K.and.i(A.Term.alive(Pg.Program.word(8n, x), ds, Nil{}), Bool.and(t1, True{}), word_alive(8n, x, ds), K.and.i(t1, True{}, bytes_alive(rest, ds), {==}))

# The next turn
# -------------

# Traces
# ------

# One turn after another
# ----------------------

# Claim.same_session
# ------------------
