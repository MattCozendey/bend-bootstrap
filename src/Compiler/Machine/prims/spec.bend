# compiler: layer B2b, Eval soundness of Img.prims and the 36 native primitives
# =============================================================================
#
# Proves that:
# 1. Img.term_eq, Img.has_body, and Img.trie.find/add are sound.
# 2. Any primitive ID p != 0 returned by Img.trie.find(Img.prims(ds, refs), k)
#    is in 1..36 and guarantees El.Book.get(ds, ...) matches the exact Pt.*
#    AST for k and every def in p's transitive runtime dependency closure.
# 3. For every primitive ID 1..11 (unary), 12..36 (binary), and 12..36 (1st-arg
#    partial application), Eval.steps / Eval.callWalk on canonical values agrees
#    with Base/Shared's exact semantics.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../impl.bend as Mc

# Canonical BendTT value encodings
# --------------------------------

def T.bool(b: Bool) -> Bk.Term:
  Pg.Program.bit(b)

def T.cmp(c: Cmp) -> Bk.Term:
  match c:
    case LT{}:
      Mc.Pt.c0(Mc.Img.name.lt())
    case EQ{}:
      Mc.Pt.c0(Mc.Img.name.eq())
    case GT{}:
      Mc.Pt.c0(Mc.Img.name.gt())

def T.nat(n: Nat) -> Bk.Term:
  Mc.Pt.nat(n)

def T.word(n: Nat, w: Word(n)) -> Bk.Term:
  Pg.Program.word(n, w)

def T.u32(u: U32) -> Bk.Term:
  match u:
    case U32{w}:
      Mc.Pt.c1(Mc.Img.name.u32(), Pg.Program.word(32n, w))

def T.byte(b: Word(8n)) -> Bk.Term:
  Pg.Program.word(8n, b)

def T.name(bs: List<&2, Word(8n)>) -> Bk.Term:
  Pg.Program.bytes(bs)

def T.con(h: Bk.Term, t: Bk.Term) -> Bk.Term:
  Mc.Pt.c2(Pg.Program.name.con(), h, t)

def T.nil() -> Bk.Term:
  Mc.Pt.c0(Pg.Program.name.nil())

# Core Eval & Book predicates
# ---------------------------

# The first def named k in ds (El.Book.get) has body b
def HasDef(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +b: Bk.Term) -> Type:
  &n:List<&2, Word(8n)> -> &T:Bk.Term -> &o:Bool ->
    {El.Book.get(ds, k) == Some{Bk.Def{n, T, b, o}} : Maybe<Bk.Def>}

# t evaluates to v in 1 or more steps of Eval.steps
def Steps(+ds: List<&2, Bk.Def>, +t: Bk.Term, +v: Bk.Term) -> Type:
  &k:Nat -> {El.Eval.steps(1n+k, ds, t) == Some{v} : Maybe<Bk.Term>}

# t evaluates to v in 0 or more steps of Eval.steps
def Steps0(+ds: List<&2, Bk.Def>, +t: Bk.Term, +v: Bk.Term) -> Type:
  &k:Nat -> {El.Eval.steps(k, ds, t) == Some{v} : Maybe<Bk.Term>}

# t is a value that cannot step further
def IsVal(+ds: List<&2, Bk.Def>, +t: Bk.Term) -> Type:
  {El.Eval.step(ds, t) == None{} : Maybe<Bk.Term>} & {El.Eval.vals(ds, t, False{}) == True{} : Bool}

# Exact input pairs accepted by the 5-state Name.is_eq fast path:
# common prefix of canonical bytes, ending in Nil/Nil (True) or Nil/Con or Con/Nil (False)
# where arbitrary value fields in an unmatched Con are never inspected by Eval.
type NamePair.T<-ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, -eq: Bool> is Type:
  NamePair.NilNil{
    +ea: {a == T.nil() : Bk.Term},
    +eb: {b == T.nil() : Bk.Term},
    +ee: {eq == True{} : Bool}}
  NamePair.NilCon{
    +h: Bk.Term, +t: Bk.Term,
    +ea: {a == T.nil() : Bk.Term},
    +eb: {b == T.con(h, t) : Bk.Term},
    hh: IsVal(ds, h), ht: IsVal(ds, t),
    +ee: {eq == False{} : Bool}}
  NamePair.ConNil{
    +h: Bk.Term, +t: Bk.Term,
    +ea: {a == T.con(h, t) : Bk.Term},
    +eb: {b == T.nil() : Bk.Term},
    hh: IsVal(ds, h), ht: IsVal(ds, t),
    +ee: {eq == False{} : Bool}}
  NamePair.ConCon{
    +xa: Word(8n), +xb: Word(8n), +ta: Bk.Term, +tb: Bk.Term, +r: Bool,
    +ea: {a == T.con(T.byte(xa), ta) : Bk.Term},
    +eb: {b == T.con(T.byte(xb), tb) : Bk.Term},
    rest: NamePair.T<ds, ta, tb, r>,
    +ee: {eq == (Sd.Byte.is_eq(xa, xb) && r) : Bool}}

def NamePair(+ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, +eq: Bool) -> Type:
  NamePair.T<ds, a, b, eq>

# Canonical names for all Base defs in the primitive closures
# -----------------------------------------------------------

def K.bnot() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.bool(), [110, 111, 116])

def K.band() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.bool(), [97, 110, 100])

def K.bor() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.bool(), [111, 114])

def K.bxor() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.bool(), [120, 111, 114])

def K.bcmp() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.bool(), [99, 109, 112])

def K.bfa() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.bool(), [102, 117, 108, 108, 95, 95, 97, 100, 100])

def K.bpick() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.bool(), [112, 105, 99, 107])

def K.ceq() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.cmp(), [101, 113])

def K.clt() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.cmp(), [108, 116])

def K.cle() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.cmp(), [108, 101])

def K.cgt() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.cmp(), [103, 116])

def K.cge() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.cmp(), [103, 101])

def K.ndbl() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.nat(), [100, 111, 117, 98, 108, 101])

def K.nadd() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.nat(), [97, 100, 100])

def K.nsub() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.nat(), [115, 117, 98])

def K.ncmp() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.nat(), [99, 109, 112])

def K.neq() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.nat(), [105, 115, 95, 95, 101, 113])

def K.nlt() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.nat(), [105, 115, 95, 95, 108, 116])

def K.nge() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.nat(), [105, 115, 95, 95, 103, 101])

def K.nmax() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.nat(), [109, 97, 120])

def K.wzero() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.word(), [122, 101, 114, 111])

def K.wnot() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.word(), [110, 111, 116])

def K.wand() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.word(), [97, 110, 100])

def K.wor() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.word(), [111, 114])

def K.wshlp() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.word(), [115, 104, 108, 46, 112, 117, 116])

def K.wshl() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.word(), [115, 104, 108])

def K.wshrp() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.word(), [115, 104, 114, 46, 112, 97, 100])

def K.wshr() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.word(), [115, 104, 114])

def K.wcmpf() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.word(), [99, 109, 112, 46, 102, 105, 110])

def K.wcmp() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.word(), [99, 109, 112])

def K.winc() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.word(), [105, 110, 99])

def K.wadcg() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.word(), [97, 100, 99, 46, 103, 114, 111, 117, 112])

def K.wadd() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.word(), [97, 100, 100])

def K.wsub() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.word(), [115, 117, 98])

def K.wtnat() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.word(), [116, 111, 95, 95, 110, 97, 116])

def K.word() -> List<&2, Word(8n)>:
  Mc.Img.str([87, 111, 114, 100])

def K.wadc() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.word(), [97, 100, 99])

def K.wadcc() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.word(), [97, 100, 99, 46, 99, 111, 110])

def K.tuple() -> List<&2, Word(8n)>:
  Mc.Img.str([84, 117, 112, 108, 101])

def K.ulit0() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.u32(), [108, 105, 116, 48])

def K.uinc() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.u32(), [105, 110, 99])

def K.ushl() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.u32(), [115, 104, 108])

def K.ushr() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.u32(), [115, 104, 114])

def K.unot() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.u32(), [110, 111, 116])

def K.uzero() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.u32(), [105, 115, 95, 95, 122, 101, 114, 111])

def K.ufnat() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.u32(), [102, 114, 111, 109, 95, 95, 110, 97, 116])

def K.utnat() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.u32(), [116, 111, 95, 95, 110, 97, 116])

def K.uadd() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.u32(), [97, 100, 100])

def K.usub() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.u32(), [115, 117, 98])

def K.uand() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.u32(), [97, 110, 100])

def K.uor() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.u32(), [111, 114])

def K.umax() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.u32(), [109, 97, 120])

def K.ushln() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.u32(), [115, 104, 108, 110])

def K.ushrn() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.u32(), [115, 104, 114, 110])

def K.ucmp() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.u32(), [99, 109, 112])

def K.ueq() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.u32(), [105, 115, 95, 95, 101, 113])

def K.une() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.u32(), [105, 115, 95, 95, 110, 101])

def K.ult() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.u32(), [105, 115, 95, 95, 108, 116])

def K.ule() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.u32(), [105, 115, 95, 95, 108, 101])

def K.ugt() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.u32(), [105, 115, 95, 95, 103, 116])

def K.uge() -> List<&2, Word(8n)>:
  Mc.Img.pref(Mc.Img.pre.u32(), [105, 115, 95, 95, 103, 101])

# Expected ASTs (matching Machine/impl.bend's Img.prims)
# ------------------------------------------------------

def B.bnot() -> Bk.Term:
  Mc.Pt.m_bool(Mc.Pt.c0(Pg.Program.name.true()), Mc.Pt.c0(Pg.Program.name.false()))

def B.band() -> Bk.Term:
  Mc.Pt.m_bool(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.false())), Mc.Pt.lam(Mc.Pt.v(0n)))

def B.bor() -> Bk.Term:
  Mc.Pt.m_bool(Mc.Pt.lam(Mc.Pt.v(0n)), Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.true())))

def B.bxor() -> Bk.Term:
  Mc.Pt.m_bool(Mc.Pt.lam(Mc.Pt.v(0n)), Mc.Pt.lam(Mc.Pt.app(Mc.Pt.r(K.bnot()), Mc.Pt.v(0n))))

def B.bcmp() -> Bk.Term:
  Mc.Pt.m_bool(
    Mc.Pt.m_bool(Mc.Pt.c0(Mc.Img.name.eq()), Mc.Pt.c0(Mc.Img.name.lt())),
    Mc.Pt.m_bool(Mc.Pt.c0(Mc.Img.name.gt()), Mc.Pt.c0(Mc.Img.name.eq())))

def B.bfa() -> Bk.Term:
  Mc.Pt.m_bool(
    Mc.Pt.lam2(Mc.Pt.lam2(Mc.Pt.c2(K.tuple(), Mc.Pt.app_2(Mc.Pt.r(K.bxor()), Mc.Pt.v(1n), Mc.Pt.v(0n)),
      Mc.Pt.app_2(Mc.Pt.r(K.band()), Mc.Pt.v(1n), Mc.Pt.v(0n))))),
    Mc.Pt.lam2(Mc.Pt.lam2(Mc.Pt.c2(K.tuple(), Mc.Pt.app(Mc.Pt.r(K.bnot()), Mc.Pt.app_2(Mc.Pt.r(K.bxor()), Mc.Pt.v(1n), Mc.Pt.v(0n))),
      Mc.Pt.app_2(Mc.Pt.r(K.bor()), Mc.Pt.v(1n), Mc.Pt.v(0n))))))

def B.bpick() -> Bk.Term:
  Mc.Pt.lam0(Mc.Pt.m_bool(Mc.Pt.lam(Mc.Pt.lam(Mc.Pt.v(0n))), Mc.Pt.lam(Mc.Pt.lam(Mc.Pt.v(1n)))))

def B.ceq() -> Bk.Term:
  Mc.Pt.cmp_is(Mc.Img.name.eq(), Pg.Program.name.true(), Pg.Program.name.false())

def B.clt() -> Bk.Term:
  Mc.Pt.cmp_is(Mc.Img.name.lt(), Pg.Program.name.true(), Pg.Program.name.false())

def B.cle() -> Bk.Term:
  Mc.Pt.cmp_is(Mc.Img.name.gt(), Pg.Program.name.false(), Pg.Program.name.true())

def B.cgt() -> Bk.Term:
  Mc.Pt.cmp_is(Mc.Img.name.gt(), Pg.Program.name.true(), Pg.Program.name.false())

def B.cge() -> Bk.Term:
  Mc.Pt.cmp_is(Mc.Img.name.lt(), Pg.Program.name.false(), Pg.Program.name.true())

def B.ndbl() -> Bk.Term:
  Mc.Pt.m_nat(Mc.Pt.c0(Mc.Img.name.zero()), Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.app(Mc.Pt.r(K.ndbl()), Mc.Pt.v(0n)))))

def B.nadd() -> Bk.Term:
  Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.v(0n)), Mc.Pt.lam(Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.app_2(Mc.Pt.r(K.nadd()), Mc.Pt.v(1n), Mc.Pt.v(0n)))))

def B.nsub() -> Bk.Term:
  Mc.Pt.m_nat2(Mc.Pt.lam(Mc.Pt.c0(Mc.Img.name.zero())),
    Mc.Pt.m_nat(Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.v(0n)), Mc.Pt.app_2(Mc.Pt.r(K.nsub()), Mc.Pt.v(1n), Mc.Pt.v(0n))))

def B.ncmp() -> Bk.Term:
  Mc.Pt.m_nat(
    Mc.Pt.m_nat(Mc.Pt.c0(Mc.Img.name.eq()), Mc.Pt.c0(Mc.Img.name.lt())),
    Mc.Pt.m_nat(Mc.Pt.c0(Mc.Img.name.gt()), Mc.Pt.app_2(Mc.Pt.r(K.ncmp()), Mc.Pt.v(1n), Mc.Pt.v(0n))))

def B.nmax() -> Bk.Term:
  Mc.Pt.m_nat2(Mc.Pt.lam2(Mc.Pt.v(0n)),
    Mc.Pt.m_nat2(Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.v(0n)), Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.app2(Mc.Pt.app2(Mc.Pt.r(K.nmax()), Mc.Pt.v(1n)), Mc.Pt.v(0n)))))

def B.wzero() -> Bk.Term:
  Mc.Pt.m_nat(Mc.Pt.c0(Pg.Program.name.wnil()), Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.c0(Pg.Program.name.false()), Mc.Pt.app(Mc.Pt.r(K.wzero()), Mc.Pt.v(0n))))

def B.wnot() -> Bk.Term:
  Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.wnil())),
    Mc.Pt.m_wcon(Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.app(Mc.Pt.r(K.bnot()), Mc.Pt.v(1n)), Mc.Pt.app_2(Mc.Pt.r(K.wnot()), Mc.Pt.v(2n), Mc.Pt.v(0n)))))

def B.wshlp() -> Bk.Term:
  Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.wnil()))),
    Mc.Pt.lam(Mc.Pt.m_wcon(Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.v(2n), Mc.Pt.app_3(Mc.Pt.r(K.wshlp()), Mc.Pt.v(3n), Mc.Pt.v(1n), Mc.Pt.v(0n))))))

def B.wshl() -> Bk.Term:
  Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.wnil())),
    Mc.Pt.m_wcon(Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.c0(Pg.Program.name.false()), Mc.Pt.app_3(Mc.Pt.r(K.wshlp()), Mc.Pt.v(2n), Mc.Pt.v(1n), Mc.Pt.v(0n)))))

def B.wshrp() -> Bk.Term:
  Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.c0(Pg.Program.name.false()), Mc.Pt.v(0n))),
    Mc.Pt.m_wcon(Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.v(1n), Mc.Pt.app_2(Mc.Pt.r(K.wshrp()), Mc.Pt.v(2n), Mc.Pt.v(0n)))))

def B.wshr() -> Bk.Term:
  Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.wnil())),
    Mc.Pt.m_wcon(Mc.Pt.app_2(Mc.Pt.r(K.wshrp()), Mc.Pt.v(2n), Mc.Pt.v(0n))))

def B.wcmpf() -> Bk.Term:
  Mc.Pt.lam(Mc.Pt.lam(Bk.Term.Prj{Bk.Term.Mat{Mc.Img.name.lt(), Mc.Pt.mu(Mc.Pt.c0(Mc.Img.name.lt())),
    Bk.Term.Mat{Mc.Img.name.eq(), Mc.Pt.mu(Mc.Pt.app_2(Mc.Pt.r(K.bcmp()), Mc.Pt.v(1n), Mc.Pt.v(0n))),
      Bk.Term.Mat{Mc.Img.name.gt(), Mc.Pt.mu(Mc.Pt.c0(Mc.Img.name.gt())), Bk.Term.Efq{}}}}}))

def B.wcmp() -> Bk.Term:
  Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.lam(Mc.Pt.c0(Mc.Img.name.eq()))),
    Mc.Pt.m_wcon(Mc.Pt.m_wcon(Mc.Pt.app_3(Mc.Pt.r(K.wcmpf()), Mc.Pt.v(3n), Mc.Pt.v(1n), Mc.Pt.app_3(Mc.Pt.r(K.wcmp()), Mc.Pt.v(4n), Mc.Pt.v(2n), Mc.Pt.v(0n))))))

def B.winc() -> Bk.Term:
  Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.wnil())),
    Mc.Pt.m1(Pg.Program.name.wcon(), Bk.Term.Prj{Mc.Pt.m_bool(
      Bk.Term.Prj{Mc.Pt.lam(Mc.Pt.mu(Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.c0(Pg.Program.name.true()), Mc.Pt.v(0n))))},
      Bk.Term.Prj{Mc.Pt.lam(Mc.Pt.mu(Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.c0(Pg.Program.name.false()), Mc.Pt.app_2(Mc.Pt.r(K.winc()), Mc.Pt.v(1n), Mc.Pt.v(0n)))))})}))

def B.wadcg() -> Bk.Term:
  Mc.Pt.word_adc_group(K.wadcg(), K.wadc(), K.wadcc(), K.bfa(), K.bnot(), K.word(), K.tuple())

def B.wadd() -> Bk.Term:
  Mc.Pt.word_addsub(Pg.Program.name.false(), Pg.Program.name.false(), K.wadcg(), K.wadc(), K.word())

def B.wsub() -> Bk.Term:
  Mc.Pt.word_addsub(Pg.Program.name.true(), Pg.Program.name.true(), K.wadcg(), K.wadc(), K.word())

def B.wtnat() -> Bk.Term:
  Mc.Pt.m_nat2(Mc.Pt.lam(Mc.Pt.c0(Mc.Img.name.zero())),
    Mc.Pt.m1(Pg.Program.name.wcon(), Bk.Term.Prj{Mc.Pt.m_bool(
      Bk.Term.Prj{Mc.Pt.lam(Mc.Pt.mu(Mc.Pt.app(Mc.Pt.r(K.ndbl()), Mc.Pt.app_2(Mc.Pt.r(K.wtnat()), Mc.Pt.v(1n), Mc.Pt.v(0n)))))},
      Bk.Term.Prj{Mc.Pt.lam(Mc.Pt.mu(Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.app(Mc.Pt.r(K.ndbl()), Mc.Pt.app_2(Mc.Pt.r(K.wtnat()), Mc.Pt.v(1n), Mc.Pt.v(0n))))))})}))

def B.ulit0() -> Bk.Term:
  Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.wzero(32n))

def B.ufnat() -> Bk.Term:
  Mc.Pt.m_nat(Mc.Pt.r(K.ulit0()), Mc.Pt.app(Mc.Pt.r(K.uinc()), Mc.Pt.app(Mc.Pt.r(K.ufnat()), Mc.Pt.v(0n))))

def B.utnat() -> Bk.Term:
  Mc.Pt.m_u32(Mc.Pt.app_2(Mc.Pt.r(K.wtnat()), Mc.Pt.nat(32n), Mc.Pt.v(0n)))

def B.ucmp() -> Bk.Term:
  Mc.Pt.m_u32(Mc.Pt.m_u32(Mc.Pt.app_3(Mc.Pt.r(K.wcmp()), Mc.Pt.nat(32n), Mc.Pt.v(1n), Mc.Pt.v(0n))))

def B.une() -> Bk.Term:
  Mc.Pt.lam(Mc.Pt.lam(Mc.Pt.app(Mc.Pt.r(K.bnot()), Mc.Pt.app(Mc.Pt.r(K.ceq()), Mc.Pt.app_2(Mc.Pt.r(K.ucmp()), Mc.Pt.v(1n), Mc.Pt.v(0n))))))

def B.uzero() -> Bk.Term:
  Mc.Pt.lam(Mc.Pt.app_2(Mc.Pt.r(K.ueq()), Mc.Pt.v(0n), Mc.Pt.r(K.ulit0())))

def B.umax() -> Bk.Term:
  Mc.Pt.m_u32_2(Mc.Pt.m_u32_2(Mc.Pt.app_3(Mc.Pt.app0(Mc.Pt.r(K.bpick()), Mc.Pt.r(Mc.Img.name.u32())),
    Mc.Pt.app_2(Mc.Pt.r(K.ult()), Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.v(1n)), Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.v(0n))),
    Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.v(0n)), Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.v(1n)))))

# Transitive closure predicates for all 36 primitives
# ---------------------------------------------------

def Ok.wcmp(+ds: List<&2, Bk.Def>) -> Type:
  HasDef(ds, K.bcmp(), B.bcmp()) & HasDef(ds, K.wcmpf(), B.wcmpf()) & HasDef(ds, K.wcmp(), B.wcmp())

def Ok.wadc(+ds: List<&2, Bk.Def>) -> Type:
  HasDef(ds, K.bnot(), B.bnot()) & HasDef(ds, K.band(), B.band()) & HasDef(ds, K.bor(), B.bor()) &
  HasDef(ds, K.bxor(), B.bxor()) & HasDef(ds, K.bfa(), B.bfa()) & HasDef(ds, K.wadcg(), B.wadcg())

def Ok.ucmp(+ds: List<&2, Bk.Def>) -> Type:
  Ok.wcmp(ds) & HasDef(ds, K.ucmp(), B.ucmp())

def Ok.u32_inc(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Type:
  {k == K.uinc() : List<&2, Word(8n)>} & HasDef(ds, K.winc(), B.winc()) & HasDef(ds, K.uinc(), Mc.Pt.u32_un(K.winc()))

def Ok.u32_shl(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Type:
  {k == K.ushl() : List<&2, Word(8n)>} & HasDef(ds, K.wshlp(), B.wshlp()) &
  HasDef(ds, K.wshl(), B.wshl()) & HasDef(ds, K.ushl(), Mc.Pt.u32_un(K.wshl()))

def Ok.u32_shr(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Type:
  {k == K.ushr() : List<&2, Word(8n)>} & HasDef(ds, K.wshrp(), B.wshrp()) &
  HasDef(ds, K.wshr(), B.wshr()) & HasDef(ds, K.ushr(), Mc.Pt.u32_un(K.wshr()))

def Ok.u32_not(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Type:
  {k == K.unot() : List<&2, Word(8n)>} & HasDef(ds, K.bnot(), B.bnot()) &
  HasDef(ds, K.wnot(), B.wnot()) & HasDef(ds, K.unot(), Mc.Pt.u32_un(K.wnot()))

def Ok.u32_is_zero(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Type:
  {k == K.uzero() : List<&2, Word(8n)>} & Ok.ucmp(ds) & HasDef(ds, K.ceq(), B.ceq()) &
  HasDef(ds, K.ueq(), Mc.Pt.rel(K.ucmp(), K.ceq())) & HasDef(ds, K.ulit0(), B.ulit0()) & HasDef(ds, K.uzero(), B.uzero())

def Ok.u32_from_nat(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Type:
  {k == K.ufnat() : List<&2, Word(8n)>} & HasDef(ds, K.winc(), B.winc()) & HasDef(ds, K.uinc(), Mc.Pt.u32_un(K.winc())) &
  HasDef(ds, K.ulit0(), B.ulit0()) & HasDef(ds, K.ufnat(), B.ufnat())

def Ok.u32_to_nat(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Type:
  {k == K.utnat() : List<&2, Word(8n)>} & HasDef(ds, K.ndbl(), B.ndbl()) &
  HasDef(ds, K.wtnat(), B.wtnat()) & HasDef(ds, K.utnat(), B.utnat())

def Ok.byte_from_u32(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Type:
  &kwlow:List<&2, Word(8n)> -> HasDef(ds, kwlow, Mc.Pt.word_low(kwlow)) & HasDef(ds, k, Mc.Pt.byte_from_u32(kwlow))

def Ok.byte_to_u32(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Type:
  &kwpad:List<&2, Word(8n)> -> HasDef(ds, K.wzero(), B.wzero()) &
    HasDef(ds, kwpad, Mc.Pt.word_pad(kwpad, K.wzero())) & HasDef(ds, k, Mc.Pt.byte_to_u32(kwpad))

def Ok.nat_double(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Type:
  {k == K.ndbl() : List<&2, Word(8n)>} & HasDef(ds, K.ndbl(), B.ndbl())

def Ok.bool_not(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Type:
  {k == K.bnot() : List<&2, Word(8n)>} & HasDef(ds, K.bnot(), B.bnot())

def Ok.u32_add(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Type:
  {k == K.uadd() : List<&2, Word(8n)>} & Ok.wadc(ds) & HasDef(ds, K.wadd(), B.wadd()) & HasDef(ds, K.uadd(), Mc.Pt.u32_bin(K.wadd()))

def Ok.u32_sub(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Type:
  {k == K.usub() : List<&2, Word(8n)>} & Ok.wadc(ds) & HasDef(ds, K.wsub(), B.wsub()) & HasDef(ds, K.usub(), Mc.Pt.u32_bin(K.wsub()))

def Ok.u32_and(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Type:
  {k == K.uand() : List<&2, Word(8n)>} & HasDef(ds, K.band(), B.band()) &
  HasDef(ds, K.wand(), Mc.Pt.word_bin(K.wand(), K.band())) & HasDef(ds, K.uand(), Mc.Pt.u32_bin(K.wand()))

def Ok.u32_or(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Type:
  {k == K.uor() : List<&2, Word(8n)>} & HasDef(ds, K.bor(), B.bor()) &
  HasDef(ds, K.wor(), Mc.Pt.word_bin(K.wor(), K.bor())) & HasDef(ds, K.uor(), Mc.Pt.u32_bin(K.wor()))

def Ok.u32_max(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Type:
  {k == K.umax() : List<&2, Word(8n)>} & Ok.ucmp(ds) & HasDef(ds, K.clt(), B.clt()) &
  HasDef(ds, K.ult(), Mc.Pt.rel(K.ucmp(), K.clt())) & HasDef(ds, K.bpick(), B.bpick()) & HasDef(ds, K.umax(), B.umax())

def Ok.u32_shln(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Type:
  {k == K.ushln() : List<&2, Word(8n)>} & Ok.u32_shl(ds, K.ushl()) & HasDef(ds, K.ushln(), Mc.Pt.u32_shn(K.ushl(), K.ushln()))

def Ok.u32_shrn(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Type:
  {k == K.ushrn() : List<&2, Word(8n)>} & Ok.u32_shr(ds, K.ushr()) & HasDef(ds, K.ushrn(), Mc.Pt.u32_shn(K.ushr(), K.ushrn()))

def Ok.u32_cmp(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Type:
  {k == K.ucmp() : List<&2, Word(8n)>} & Ok.ucmp(ds)

def Ok.u32_is_eq(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Type:
  {k == K.ueq() : List<&2, Word(8n)>} & Ok.ucmp(ds) & HasDef(ds, K.ceq(), B.ceq()) & HasDef(ds, K.ueq(), Mc.Pt.rel(K.ucmp(), K.ceq()))

def Ok.u32_is_ne(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Type:
  {k == K.une() : List<&2, Word(8n)>} & Ok.ucmp(ds) & HasDef(ds, K.ceq(), B.ceq()) & HasDef(ds, K.bnot(), B.bnot()) & HasDef(ds, K.une(), B.une())

def Ok.u32_is_lt(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Type:
  {k == K.ult() : List<&2, Word(8n)>} & Ok.ucmp(ds) & HasDef(ds, K.clt(), B.clt()) & HasDef(ds, K.ult(), Mc.Pt.rel(K.ucmp(), K.clt()))

def Ok.u32_is_le(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Type:
  {k == K.ule() : List<&2, Word(8n)>} & Ok.ucmp(ds) & HasDef(ds, K.cle(), B.cle()) & HasDef(ds, K.ule(), Mc.Pt.rel(K.ucmp(), K.cle()))

def Ok.u32_is_gt(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Type:
  {k == K.ugt() : List<&2, Word(8n)>} & Ok.ucmp(ds) & HasDef(ds, K.cgt(), B.cgt()) & HasDef(ds, K.ugt(), Mc.Pt.rel(K.ucmp(), K.cgt()))

def Ok.u32_is_ge(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Type:
  {k == K.uge() : List<&2, Word(8n)>} & Ok.ucmp(ds) & HasDef(ds, K.cge(), B.cge()) & HasDef(ds, K.uge(), Mc.Pt.rel(K.ucmp(), K.cge()))

def Ok.byte_is_eq(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Type:
  Ok.wcmp(ds) & HasDef(ds, K.ceq(), B.ceq()) & HasDef(ds, k, Mc.Pt.byte_is_eq(K.ceq(), K.wcmp()))

def Ok.nat_add(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Type:
  {k == K.nadd() : List<&2, Word(8n)>} & HasDef(ds, K.nadd(), B.nadd())

def Ok.nat_sub(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Type:
  {k == K.nsub() : List<&2, Word(8n)>} & HasDef(ds, K.nsub(), B.nsub())

def Ok.nat_is_eq(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Type:
  {k == K.neq() : List<&2, Word(8n)>} & HasDef(ds, K.ncmp(), B.ncmp()) & HasDef(ds, K.ceq(), B.ceq()) & HasDef(ds, K.neq(), Mc.Pt.rel(K.ncmp(), K.ceq()))

def Ok.nat_is_lt(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Type:
  {k == K.nlt() : List<&2, Word(8n)>} & HasDef(ds, K.ncmp(), B.ncmp()) & HasDef(ds, K.clt(), B.clt()) & HasDef(ds, K.nlt(), Mc.Pt.rel(K.ncmp(), K.clt()))

def Ok.nat_is_ge(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Type:
  {k == K.nge() : List<&2, Word(8n)>} & HasDef(ds, K.ncmp(), B.ncmp()) & HasDef(ds, K.cge(), B.cge()) & HasDef(ds, K.nge(), Mc.Pt.rel(K.ncmp(), K.cge()))

def Ok.nat_max(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Type:
  {k == K.nmax() : List<&2, Word(8n)>} & HasDef(ds, K.nmax(), B.nmax())

def Ok.word_to_nat(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Type:
  {k == K.wtnat() : List<&2, Word(8n)>} & HasDef(ds, K.ndbl(), B.ndbl()) & HasDef(ds, K.wtnat(), B.wtnat())

def Ok.name_is_eq(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Type:
  &kbeq:List<&2, Word(8n)> -> HasDef(ds, K.band(), B.band()) & Ok.byte_is_eq(ds, kbeq) &
    HasDef(ds, k, Mc.Pt.name_is_eq(K.band(), kbeq, k))

def Ok.bool_and(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Type:
  {k == K.band() : List<&2, Word(8n)>} & HasDef(ds, K.band(), B.band())

def Ok.bool_or(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Type:
  {k == K.bor() : List<&2, Word(8n)>} & HasDef(ds, K.bor(), B.bor())

# Dispatch predicate for any primitive ID p (Empty outside 1..36)
def PrimOk.hi(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, n: Nat) -> Type:
  match n:
    case 0n:
      Ok.u32_is_eq(ds, k)
    case 1n:
      Ok.u32_is_ne(ds, k)
    case 2n:
      Ok.u32_is_lt(ds, k)
    case 3n:
      Ok.u32_is_le(ds, k)
    case 4n:
      Ok.u32_is_gt(ds, k)
    case 5n:
      Ok.u32_is_ge(ds, k)
    case 6n:
      Ok.byte_is_eq(ds, k)
    case 7n:
      Ok.nat_add(ds, k)
    case 8n:
      Ok.nat_sub(ds, k)
    case 9n:
      Ok.nat_is_eq(ds, k)
    case 10n:
      Ok.nat_is_lt(ds, k)
    case 11n:
      Ok.nat_is_ge(ds, k)
    case 12n:
      Ok.nat_max(ds, k)
    case 13n:
      Ok.word_to_nat(ds, k)
    case 14n:
      Ok.name_is_eq(ds, k)
    case 15n:
      Ok.bool_and(ds, k)
    case 16n:
      Ok.bool_or(ds, k)
    case _:
      Empty

def PrimOk.nat(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, n: Nat) -> Type:
  match n:
    case 0n:
      Empty
    case 1n:
      Ok.u32_inc(ds, k)
    case 2n:
      Ok.u32_shl(ds, k)
    case 3n:
      Ok.u32_shr(ds, k)
    case 4n:
      Ok.u32_not(ds, k)
    case 5n:
      Ok.u32_is_zero(ds, k)
    case 6n:
      Ok.u32_from_nat(ds, k)
    case 7n:
      Ok.u32_to_nat(ds, k)
    case 8n:
      Ok.byte_from_u32(ds, k)
    case 9n:
      Ok.byte_to_u32(ds, k)
    case 10n:
      Ok.nat_double(ds, k)
    case 11n:
      Ok.bool_not(ds, k)
    case 12n:
      Ok.u32_add(ds, k)
    case 13n:
      Ok.u32_sub(ds, k)
    case 14n:
      Ok.u32_and(ds, k)
    case 15n:
      Ok.u32_or(ds, k)
    case 16n:
      Ok.u32_max(ds, k)
    case 17n:
      Ok.u32_shln(ds, k)
    case 18n:
      Ok.u32_shrn(ds, k)
    case 19n:
      Ok.u32_cmp(ds, k)
    case 20n+r:
      PrimOk.hi(ds, k, r)

def PrimOk(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +p: U32) -> Type:
  PrimOk.nat(ds, k, U32.to_nat(p))

# Accepted 1st-argument shape for partial application of binary prim p (12..36)
def PartialArg.hi(+ds: List<&2, Bk.Def>, n: Nat, +x: Bk.Term) -> Type:
  match n:
    case 0n:
      &a:U32 -> {x == T.u32(a) : Bk.Term}
    case 1n:
      &a:U32 -> {x == T.u32(a) : Bk.Term}
    case 2n:
      &a:U32 -> {x == T.u32(a) : Bk.Term}
    case 3n:
      &a:U32 -> {x == T.u32(a) : Bk.Term}
    case 4n:
      &a:U32 -> {x == T.u32(a) : Bk.Term}
    case 5n:
      &a:U32 -> {x == T.u32(a) : Bk.Term}
    case 6n:
      &b:Word(8n) -> {x == T.byte(b) : Bk.Term}
    case 7n:
      &n:Nat -> {x == T.nat(n) : Bk.Term}
    case 8n:
      &n:Nat -> {x == T.nat(n) : Bk.Term}
    case 9n:
      &n:Nat -> {x == T.nat(n) : Bk.Term}
    case 10n:
      &n:Nat -> {x == T.nat(n) : Bk.Term}
    case 11n:
      &n:Nat -> {x == T.nat(n) : Bk.Term}
    case 12n:
      &n:Nat -> {x == T.nat(n) : Bk.Term}
    case 13n:
      &n:Nat -> {x == T.nat(n) : Bk.Term}
    case 14n:
      Or({x == T.nil() : Bk.Term}, &h:Bk.Term -> &t:Bk.Term -> IsVal(ds, h) & IsVal(ds, t) & {x == T.con(h, t) : Bk.Term})
    case 15n:
      &b:Bool -> {x == T.bool(b) : Bk.Term}
    case 16n:
      &b:Bool -> {x == T.bool(b) : Bk.Term}
    case _:
      Empty

def PartialArg.nat(+ds: List<&2, Bk.Def>, n: Nat, +x: Bk.Term) -> Type:
  match n:
    case 12n:
      &a:U32 -> {x == T.u32(a) : Bk.Term}
    case 13n:
      &a:U32 -> {x == T.u32(a) : Bk.Term}
    case 14n:
      &a:U32 -> {x == T.u32(a) : Bk.Term}
    case 15n:
      &a:U32 -> {x == T.u32(a) : Bk.Term}
    case 16n:
      &a:U32 -> {x == T.u32(a) : Bk.Term}
    case 17n:
      &a:U32 -> {x == T.u32(a) : Bk.Term}
    case 18n:
      &a:U32 -> {x == T.u32(a) : Bk.Term}
    case 19n:
      &a:U32 -> {x == T.u32(a) : Bk.Term}
    case 20n+r:
      PartialArg.hi(ds, r, x)
    case _:
      Empty

def PartialArg(+ds: List<&2, Bk.Def>, +p: U32, +x: Bk.Term) -> Type:
  PartialArg.nat(ds, U32.to_nat(p), x)

# Laws: 1. Img.term_eq, Img.has_body, Img.trie, Img.prims
# -------------------------------------------------------

law term_eq.ok:
  for +a: Bk.Term
  for +b: Bk.Term
  for +h: {Mc.Img.term_eq(a, b) == True{} : Bool}
  {a == b : Bk.Term}

law has_body.ok:
  for +ds: List<&2, Bk.Def>
  for +refs: Mc.Img.Trie
  for +k: List<&2, Word(8n)>
  for exp: Unit -> Bk.Term
  for +h: {Mc.Img.has_body(ds, refs, k, exp) == True{} : Bool}
  HasDef(ds, k, exp(Unit{}))

law trie.find_add:
  for +t: Mc.Img.Trie
  for +k0: List<&2, Word(8n)>
  for +v0: U32
  for +k: List<&2, Word(8n)>
  for +p: U32
  for +h: {Mc.Img.trie.find(Mc.Img.trie.add(t, k0, v0), k) == p : U32}
  Or({Mc.Img.trie.find(t, k) == p : U32}, {k == k0 : List<&2, Word(8n)>} & {p == v0 : U32})

law trie.find_add_if:
  for +ok: Bool
  for +t: Mc.Img.Trie
  for +k0: List<&2, Word(8n)>
  for +v0: U32
  for +k: List<&2, Word(8n)>
  for +p: U32
  for +h: {Mc.Img.trie.find(Mc.Img.prim.add_if(ok, t, k0, v0), k) == p : U32}
  Or({Mc.Img.trie.find(t, k) == p : U32}, {ok == True{} : Bool} & {k == k0 : List<&2, Word(8n)>} & {p == v0 : U32})

law prims.body_ok:
  for +ds: List<&2, Bk.Def>
  for +refs: Mc.Img.Trie
  for +k: List<&2, Word(8n)>
  for +p: U32
  for +hp: {Mc.Img.trie.find(Mc.Img.prims(ds, refs), k) == p : U32}
  for +hz: {U32.is_zero(p) == False{} : Bool}
  PrimOk(ds, k, p)

# Laws: 2. Unary primitives (IDs 1..11)
# -------------------------------------

law eval.u32_inc:
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  for +q: Bk.Quan
  for +a: U32
  for +hq: {El.Quan.live(q) == True{} : Bool}
  for ok: Ok.u32_inc(ds, k)
  Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, T.u32(a)}, T.u32(U32.inc(a)))

law eval.u32_shl:
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  for +q: Bk.Quan
  for +a: U32
  for +hq: {El.Quan.live(q) == True{} : Bool}
  for ok: Ok.u32_shl(ds, k)
  Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, T.u32(a)}, T.u32(U32.shl(a)))

law eval.u32_shr:
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  for +q: Bk.Quan
  for +a: U32
  for +hq: {El.Quan.live(q) == True{} : Bool}
  for ok: Ok.u32_shr(ds, k)
  Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, T.u32(a)}, T.u32(U32.shr(a)))

law eval.u32_not:
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  for +q: Bk.Quan
  for +a: U32
  for +hq: {El.Quan.live(q) == True{} : Bool}
  for ok: Ok.u32_not(ds, k)
  Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, T.u32(a)}, T.u32(U32.not(a)))

law eval.u32_is_zero:
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  for +q: Bk.Quan
  for +a: U32
  for +hq: {El.Quan.live(q) == True{} : Bool}
  for ok: Ok.u32_is_zero(ds, k)
  Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, T.u32(a)}, T.bool(U32.is_zero(a)))

law eval.u32_from_nat:
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  for +q: Bk.Quan
  for +n: Nat
  for +hq: {El.Quan.live(q) == True{} : Bool}
  for ok: Ok.u32_from_nat(ds, k)
  Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, T.nat(n)}, T.u32(U32.from_nat(n)))

law eval.u32_to_nat:
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  for +q: Bk.Quan
  for +a: U32
  for +hq: {El.Quan.live(q) == True{} : Bool}
  for ok: Ok.u32_to_nat(ds, k)
  Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, T.u32(a)}, T.nat(U32.to_nat(a)))

law eval.byte_from_u32:
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  for +q: Bk.Quan
  for +a: U32
  for +hq: {El.Quan.live(q) == True{} : Bool}
  for ok: Ok.byte_from_u32(ds, k)
  Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, T.u32(a)}, T.byte(Sd.Byte.from_u32(a)))

law eval.byte_to_u32:
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  for +q: Bk.Quan
  for +b: Word(8n)
  for +hq: {El.Quan.live(q) == True{} : Bool}
  for ok: Ok.byte_to_u32(ds, k)
  Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, T.byte(b)}, T.u32(Sd.Byte.to_u32(b)))

law eval.nat_double:
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  for +q: Bk.Quan
  for +n: Nat
  for +hq: {El.Quan.live(q) == True{} : Bool}
  for ok: Ok.nat_double(ds, k)
  Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, T.nat(n)}, T.nat(Nat.double(n)))

law eval.bool_not:
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  for +q: Bk.Quan
  for +b: Bool
  for +hq: {El.Quan.live(q) == True{} : Bool}
  for ok: Ok.bool_not(ds, k)
  Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, T.bool(b)}, T.bool(Bool.not(b)))

# Laws: 3. Binary primitives (IDs 12..36)
# ---------------------------------------

law eval.u32_add:
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  for +q1: Bk.Quan
  for +q2: Bk.Quan
  for +a: U32
  for +b: U32
  for +hq1: {El.Quan.live(q1) == True{} : Bool}
  for +hq2: {El.Quan.live(q2) == True{} : Bool}
  for ok: Ok.u32_add(ds, k)
  Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, T.u32(a)}, T.u32(b)}, T.u32(U32.add(a, b)))

law eval.u32_sub:
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  for +q1: Bk.Quan
  for +q2: Bk.Quan
  for +a: U32
  for +b: U32
  for +hq1: {El.Quan.live(q1) == True{} : Bool}
  for +hq2: {El.Quan.live(q2) == True{} : Bool}
  for ok: Ok.u32_sub(ds, k)
  Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, T.u32(a)}, T.u32(b)}, T.u32(U32.sub(a, b)))

law eval.u32_and:
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  for +q1: Bk.Quan
  for +q2: Bk.Quan
  for +a: U32
  for +b: U32
  for +hq1: {El.Quan.live(q1) == True{} : Bool}
  for +hq2: {El.Quan.live(q2) == True{} : Bool}
  for ok: Ok.u32_and(ds, k)
  Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, T.u32(a)}, T.u32(b)}, T.u32(U32.and(a, b)))

law eval.u32_or:
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  for +q1: Bk.Quan
  for +q2: Bk.Quan
  for +a: U32
  for +b: U32
  for +hq1: {El.Quan.live(q1) == True{} : Bool}
  for +hq2: {El.Quan.live(q2) == True{} : Bool}
  for ok: Ok.u32_or(ds, k)
  Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, T.u32(a)}, T.u32(b)}, T.u32(U32.or(a, b)))

law eval.u32_max:
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  for +q1: Bk.Quan
  for +q2: Bk.Quan
  for +a: U32
  for +b: U32
  for +hq1: {El.Quan.live(q1) == True{} : Bool}
  for +hq2: {El.Quan.live(q2) == True{} : Bool}
  for ok: Ok.u32_max(ds, k)
  Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, T.u32(a)}, T.u32(b)}, T.u32(U32.max(a, b)))

law eval.u32_shln:
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  for +q1: Bk.Quan
  for +q2: Bk.Quan
  for +a: U32
  for +n: Nat
  for +hq1: {El.Quan.live(q1) == True{} : Bool}
  for +hq2: {El.Quan.live(q2) == True{} : Bool}
  for ok: Ok.u32_shln(ds, k)
  Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, T.u32(a)}, T.nat(n)}, T.u32(U32.shln(a, n)))

law eval.u32_shrn:
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  for +q1: Bk.Quan
  for +q2: Bk.Quan
  for +a: U32
  for +n: Nat
  for +hq1: {El.Quan.live(q1) == True{} : Bool}
  for +hq2: {El.Quan.live(q2) == True{} : Bool}
  for ok: Ok.u32_shrn(ds, k)
  Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, T.u32(a)}, T.nat(n)}, T.u32(U32.shrn(a, n)))

law eval.u32_cmp:
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  for +q1: Bk.Quan
  for +q2: Bk.Quan
  for +a: U32
  for +b: U32
  for +hq1: {El.Quan.live(q1) == True{} : Bool}
  for +hq2: {El.Quan.live(q2) == True{} : Bool}
  for ok: Ok.u32_cmp(ds, k)
  Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, T.u32(a)}, T.u32(b)}, T.cmp(U32.cmp(a, b)))

law eval.u32_is_eq:
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  for +q1: Bk.Quan
  for +q2: Bk.Quan
  for +a: U32
  for +b: U32
  for +hq1: {El.Quan.live(q1) == True{} : Bool}
  for +hq2: {El.Quan.live(q2) == True{} : Bool}
  for ok: Ok.u32_is_eq(ds, k)
  Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, T.u32(a)}, T.u32(b)}, T.bool(U32.is_eq(a, b)))

law eval.u32_is_ne:
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  for +q1: Bk.Quan
  for +q2: Bk.Quan
  for +a: U32
  for +b: U32
  for +hq1: {El.Quan.live(q1) == True{} : Bool}
  for +hq2: {El.Quan.live(q2) == True{} : Bool}
  for ok: Ok.u32_is_ne(ds, k)
  Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, T.u32(a)}, T.u32(b)}, T.bool(U32.is_ne(a, b)))

law eval.u32_is_lt:
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  for +q1: Bk.Quan
  for +q2: Bk.Quan
  for +a: U32
  for +b: U32
  for +hq1: {El.Quan.live(q1) == True{} : Bool}
  for +hq2: {El.Quan.live(q2) == True{} : Bool}
  for ok: Ok.u32_is_lt(ds, k)
  Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, T.u32(a)}, T.u32(b)}, T.bool(U32.is_lt(a, b)))

law eval.u32_is_le:
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  for +q1: Bk.Quan
  for +q2: Bk.Quan
  for +a: U32
  for +b: U32
  for +hq1: {El.Quan.live(q1) == True{} : Bool}
  for +hq2: {El.Quan.live(q2) == True{} : Bool}
  for ok: Ok.u32_is_le(ds, k)
  Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, T.u32(a)}, T.u32(b)}, T.bool(U32.is_le(a, b)))

law eval.u32_is_gt:
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  for +q1: Bk.Quan
  for +q2: Bk.Quan
  for +a: U32
  for +b: U32
  for +hq1: {El.Quan.live(q1) == True{} : Bool}
  for +hq2: {El.Quan.live(q2) == True{} : Bool}
  for ok: Ok.u32_is_gt(ds, k)
  Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, T.u32(a)}, T.u32(b)}, T.bool(U32.is_gt(a, b)))

law eval.u32_is_ge:
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  for +q1: Bk.Quan
  for +q2: Bk.Quan
  for +a: U32
  for +b: U32
  for +hq1: {El.Quan.live(q1) == True{} : Bool}
  for +hq2: {El.Quan.live(q2) == True{} : Bool}
  for ok: Ok.u32_is_ge(ds, k)
  Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, T.u32(a)}, T.u32(b)}, T.bool(U32.is_ge(a, b)))

law eval.byte_is_eq:
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  for +q1: Bk.Quan
  for +q2: Bk.Quan
  for +a: Word(8n)
  for +b: Word(8n)
  for +hq1: {El.Quan.live(q1) == True{} : Bool}
  for +hq2: {El.Quan.live(q2) == True{} : Bool}
  for ok: Ok.byte_is_eq(ds, k)
  Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, T.byte(a)}, T.byte(b)}, T.bool(Sd.Byte.is_eq(a, b)))

law eval.nat_add:
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  for +q1: Bk.Quan
  for +q2: Bk.Quan
  for +a: Nat
  for +b: Nat
  for +hq1: {El.Quan.live(q1) == True{} : Bool}
  for +hq2: {El.Quan.live(q2) == True{} : Bool}
  for ok: Ok.nat_add(ds, k)
  Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, T.nat(a)}, T.nat(b)}, T.nat(Nat.add(a, b)))

law eval.nat_sub:
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  for +q1: Bk.Quan
  for +q2: Bk.Quan
  for +a: Nat
  for +b: Nat
  for +hq1: {El.Quan.live(q1) == True{} : Bool}
  for +hq2: {El.Quan.live(q2) == True{} : Bool}
  for ok: Ok.nat_sub(ds, k)
  Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, T.nat(a)}, T.nat(b)}, T.nat(Nat.sub(a, b)))

law eval.nat_is_eq:
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  for +q1: Bk.Quan
  for +q2: Bk.Quan
  for +a: Nat
  for +b: Nat
  for +hq1: {El.Quan.live(q1) == True{} : Bool}
  for +hq2: {El.Quan.live(q2) == True{} : Bool}
  for ok: Ok.nat_is_eq(ds, k)
  Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, T.nat(a)}, T.nat(b)}, T.bool(Nat.is_eq(a, b)))

law eval.nat_is_lt:
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  for +q1: Bk.Quan
  for +q2: Bk.Quan
  for +a: Nat
  for +b: Nat
  for +hq1: {El.Quan.live(q1) == True{} : Bool}
  for +hq2: {El.Quan.live(q2) == True{} : Bool}
  for ok: Ok.nat_is_lt(ds, k)
  Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, T.nat(a)}, T.nat(b)}, T.bool(Nat.is_lt(a, b)))

law eval.nat_is_ge:
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  for +q1: Bk.Quan
  for +q2: Bk.Quan
  for +a: Nat
  for +b: Nat
  for +hq1: {El.Quan.live(q1) == True{} : Bool}
  for +hq2: {El.Quan.live(q2) == True{} : Bool}
  for ok: Ok.nat_is_ge(ds, k)
  Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, T.nat(a)}, T.nat(b)}, T.bool(Nat.is_ge(a, b)))

law eval.nat_max:
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  for +q1: Bk.Quan
  for +q2: Bk.Quan
  for +a: Nat
  for +b: Nat
  for +hq1: {El.Quan.live(q1) == True{} : Bool}
  for +hq2: {El.Quan.live(q2) == True{} : Bool}
  for ok: Ok.nat_max(ds, k)
  Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, T.nat(a)}, T.nat(b)}, T.nat(Nat.max(a, b)))

law eval.word_to_nat:
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  for +q1: Bk.Quan
  for +q2: Bk.Quan
  for +n: Nat
  for +w: Word(n)
  for +hq1: {El.Quan.live(q1) == True{} : Bool}
  for +hq2: {El.Quan.live(q2) == True{} : Bool}
  for ok: Ok.word_to_nat(ds, k)
  Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, T.nat(n)}, T.word(n, w)}, T.nat(Word.to_nat(n, w)))

law name_pair.of_names:
  for +ds: List<&2, Bk.Def>
  for +xs: List<&2, Word(8n)>
  for +ys: List<&2, Word(8n)>
  NamePair(ds, T.name(xs), T.name(ys), Sd.Name.is_eq(xs, ys))

law eval.name_is_eq:
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  for +q1: Bk.Quan
  for +q2: Bk.Quan
  for +a: Bk.Term
  for +b: Bk.Term
  for +eq: Bool
  for +hq1: {El.Quan.live(q1) == True{} : Bool}
  for +hq2: {El.Quan.live(q2) == True{} : Bool}
  for ok: Ok.name_is_eq(ds, k)
  for np: NamePair(ds, a, b, eq)
  Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, a}, b}, T.bool(eq))

law eval.bool_and:
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  for +q1: Bk.Quan
  for +q2: Bk.Quan
  for +a: Bool
  for +b: Bool
  for +hq1: {El.Quan.live(q1) == True{} : Bool}
  for +hq2: {El.Quan.live(q2) == True{} : Bool}
  for ok: Ok.bool_and(ds, k)
  Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, T.bool(a)}, T.bool(b)}, T.bool(Bool.and(a, b)))

law eval.bool_or:
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  for +q1: Bk.Quan
  for +q2: Bk.Quan
  for +a: Bool
  for +b: Bool
  for +hq1: {El.Quan.live(q1) == True{} : Bool}
  for +hq2: {El.Quan.live(q2) == True{} : Bool}
  for ok: Ok.bool_or(ds, k)
  Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, T.bool(a)}, T.bool(b)}, T.bool(Bool.or(a, b)))

# Laws: 4. Partial application (IDs 12..36 on 1st arg)
# ----------------------------------------------------

law eval_partial:
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  for +p: U32
  for +q: Bk.Quan
  for +x: Bk.Term
  for +hq: {El.Quan.live(q) == True{} : Bool}
  for ok: PrimOk(ds, k, p)
  for ax: PartialArg(ds, p, x)
  {El.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.Ref{k}, x}) == Some{None{}} : Maybe<Maybe<Bk.Term>>} &
    IsVal(ds, Bk.Term.App{q, Bk.Term.Ref{k}, x})
