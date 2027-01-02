import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/f32.bend as F32
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../../Shared/proofs/limits.bend as Lm
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/counts.bend as Ct
import ../../../Names/impl.bend as Nm
import ../../../Native/impl.bend as Nt
import ../../Shader/proofs/meaning.bend as Me
import ../../shared/word.bend as Wo
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/words.bend as Mw
import ../../Machine/proofs/values.bend as V
import ../../Machine/proofs/results.bend as R
import ../../Machine/proofs/floats/law.bend as Lw
import ../../Machine/proofs/floats/proof.bend as Fp
import ../../Code/impl.bend as Cd
import ./rel.bend as Re
import ./ops_base.bend as Ob
import ./ops_count.bend as Oc
import ../../../../Shared/proofs/split.bend as By

# Pure word-level soundness for all 29 Nt.Prim operations
# =======================================================

# Generic Maybe / Nt.Wd.number decomposition
# ------------------------------------------

# Reconstruct the Wd from Nt.Wd.number(w) == Some{a}
# Clean destructuring of Re.Is for numeric words when n = Re.Nums{ps, ls}
def fits.to(+k: Nat, +w: Word(k)) -> {N.fits(k, Word.to_nat(k, w)) == True{} : Bool}:
  N.eq.fits(k, Word.to_nat(k, w), Equal.cong(Word(k), Nat, v => Word.to_nat(k, v), N.from(k, Word.to_nat(k, w)), w, Q.inc.to(k, w)))

def whole.lo(+n: Re.Nums, +w: Nt.Wd, +lo: U32, +hi: U32, r: Re.Whole(n, w, lo, hi)) -> {lo == Re.Lo(n, Cd.Wd.ref(w)) : U32}:
  (_, (el, _)) = r
  el

def whole.hi(+n: Re.Nums, +w: Nt.Wd, +lo: U32, +hi: U32, r: Re.Whole(n, w, lo, hi)) -> {hi == Re.Hi(n, Cd.Wd.ref(w)) : U32}:
  (_, (_, eh)) = r
  eh

# Helper for u32 Number -> Wd
def u32.wd.eq(u: U32) -> {Nt.Number.wd(Nt.Number.u32{u}) == Nt.Wd.u32{H.bits(u)} : Nt.Wd}:
  match u:
    case U32{_}:
      {==}

def u32.bits.eq(u: U32) -> {U32{H.bits(u)} == u : U32}:
  match u:
    case U32{_}:
      {==}

# Arithmetic helpers for Nat and Word operations
# ----------------------------------------------

def fits.iff(+m: Nat) -> {Nt.Nat.fits(m) == N.fits(32n, m) : Bool}:
  Dv.bool.same(Nt.Nat.fits(m), N.fits(32n, m), h => Lm.fits(m, h), h => Lm.fits.back(m, h))

def nat_add.ok(+a: Nat, +b: Nat, +ha: {N.fits(32n, a) == True{} : Bool}, +hb: {N.fits(32n, b) == True{} : Bool}) ->
  {U32.is_ge(U32.add(U.U(a), U.U(b)), U.U(a)) == Nt.Nat.fits(Nat.add(a, b)) : Bool}:
  %U32.add_comm(U.U(b), U.U(a)) : {U32.is_ge(_, U.U(a)) == Nt.Nat.fits(Nat.add(a, b)) : Bool}
  %Equal.sym(Bool, U32.is_ge(U32.add(U.U(b), U.U(a)), U.U(a)), Bool.not(H.carry(U.U(b), U.U(a))), U.over(U.U(b), U.U(a))) : {_ == Nt.Nat.fits(Nat.add(a, b)) : Bool}
  %Equal.sym(Bool, H.carry(U.U(b), U.U(a)), Bool.not(N.fits(32n, Nat.add(b, a))), U.carry(b, a, hb, ha)) : {Bool.not(_) == Nt.Nat.fits(Nat.add(a, b)) : Bool}
  %K.add.comm(a, b) : {Bool.not(Bool.not(N.fits(32n, _))) == Nt.Nat.fits(Nat.add(a, b)) : Bool}
  Equal.trans(Bool, Bool.not(Bool.not(N.fits(32n, Nat.add(a, b)))), N.fits(32n, Nat.add(a, b)), Nt.Nat.fits(Nat.add(a, b)),
    By.bool(N.fits(32n, Nat.add(a, b)), b2 => {Bool.not(Bool.not(b2)) == b2 : Bool}, {==}, {==}),
    Equal.sym(Bool, Nt.Nat.fits(Nat.add(a, b)), N.fits(32n, Nat.add(a, b)), fits.iff(Nat.add(a, b))))

def nat.if.is(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, b: Bool, +m: Nat, +eb: {Nt.Nat.fits(m) == b : Bool}) ->
  Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat.if(b, m), Me.Pick(Me.Bit(b), U.U(m), 4294967295), Me.Pick(Me.Bit(b), Wo.High(Wo.Kind.nat(), 16), 4294967295)):
  match b:
    case True{}:
      ((Ob.ok.nat(m, eb), Unit{}), ({==}, {==}))
    case False{}:
      (({==}, Unit{}), ({==}, {==}))

def nat_sub.none(a: Nat, b: Nat, h: {Nat.is_le(b, a) == False{} : Bool}) -> {Nat.sub(a, b) == 0n : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n++_:
      {==}
    case 1n++p 0n:
      K.ft({1n+p == 0n : Nat}, h)
    case 1n++p 1n++q:
      nat_sub.none(p, q, h)

# Nat multiplication commutativity and overflow test
def mul.zero(b: Nat) -> {Nat.mul(b, 0n) == 0n : Nat}:
  match b:
    case 0n:
      {==}
    case 1n++q:
      mul.zero(q)

def mul.succ(b: Nat, +p: Nat) -> {Nat.mul(b, 1n+p) == Nat.add(b, Nat.mul(b, p)) : Nat}:
  match b:
    case 0n:
      {==}
    case 1n++q:
      Equal.cong(Nat, Nat, m => 1n+m, Nat.add(p, Nat.mul(q, 1n+p)), Nat.add(q, Nat.add(p, Nat.mul(q, p))),
        (%Equal.sym(Nat, Nat.mul(q, 1n+p), Nat.add(q, Nat.mul(q, p)), mul.succ(q, p)) : {Nat.add(p, _) == Nat.add(q, Nat.add(p, Nat.mul(q, p))) : Nat};
         %Equal.sym(Nat, Nat.add(p, Nat.add(q, Nat.mul(q, p))), Nat.add(Nat.add(p, q), Nat.mul(q, p)), Equal.sym(Nat, Nat.add(Nat.add(p, q), Nat.mul(q, p)), Nat.add(p, Nat.add(q, Nat.mul(q, p))), K.add.assoc(p, q, Nat.mul(q, p)))) : {_ == Nat.add(q, Nat.add(p, Nat.mul(q, p))) : Nat};
         %K.add.comm(q, p) : {Nat.add(_, Nat.mul(q, p)) == Nat.add(q, Nat.add(p, Nat.mul(q, p))) : Nat};
         K.add.assoc(q, p, Nat.mul(q, p))))

def mul.comm(a: Nat, +b: Nat) -> {Nat.mul(a, b) == Nat.mul(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.mul(b, 0n), 0n, mul.zero(b))
    case 1n++p:
      Equal.trans(Nat, Nat.add(b, Nat.mul(p, b)), Nat.add(b, Nat.mul(b, p)), Nat.mul(b, 1n+p),
        Equal.cong(Nat, Nat, m => Nat.add(b, m), Nat.mul(p, b), Nat.mul(b, p), mul.comm(p, b)),
        Equal.sym(Nat, Nat.mul(b, 1n+p), Nat.add(b, Nat.mul(b, p)), mul.succ(b, p)))

def u32.mul.nat(+a: Nat, +b: Nat, +ha: {N.fits(32n, a) == True{} : Bool}) -> {U32.mul(U.U(a), U.U(b)) == U.U(Nat.mul(a, b)) : U32}:
  %Equal.sym(U32, U.U(a), U32{N.from(32n, a)}, N.u32.from(a)) : {U32.mul(_, U.U(b)) == U.U(Nat.mul(a, b)) : U32}
  %Equal.sym(U32, U.U(b), U32{N.from(32n, b)}, N.u32.from(b)) : {U32.mul(U32{N.from(32n, a)}, _) == U.U(Nat.mul(a, b)) : U32}
  %Equal.sym(U32, U.U(Nat.mul(a, b)), U32{N.from(32n, Nat.mul(a, b))}, N.u32.from(Nat.mul(a, b))) : {U32.mul(U32{N.from(32n, a)}, U32{N.from(32n, b)}) == _ : U32}
  Equal.cong(Word(32n), U32, v => U32{v}, Word.mul(32n, N.from(32n, a), N.from(32n, b)), N.from(32n, Nat.mul(a, b)), U.mul(32n, a, b, ha))

def word.cmp.refl(n: Nat, w: Word(n)) -> {Word.cmp(n, w, w) == EQ{} : Cmp}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      %Equal.sym(Cmp, Word.cmp(p, t, t), EQ{}, word.cmp.refl(p, t)) : {Word.cmp.fin(False{}, False{}, _) == EQ{} : Cmp}
      {==}
    case 1n++p WCon{True{}, +t}:
      %Equal.sym(Cmp, Word.cmp(p, t, t), EQ{}, word.cmp.refl(p, t)) : {Word.cmp.fin(True{}, True{}, _) == EQ{} : Cmp}
      {==}

# Word helpers
def fill.ones(n: Nat) -> {Sd.Word.fill(n, True{}) == W.ones(n) : Word(n)}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      W.con.eq(p, True{}, Sd.Word.fill(p, True{}), W.ones(p), fill.ones(p))

def nat.eq.is(a: Nat, b: Nat, h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n++q:
      K.ff({0n == 1n+q : Nat}, h)
    case 1n++p 0n:
      K.ff({1n+p == 0n : Nat}, h)
    case 1n++p 1n++q:
      Equal.cong(Nat, Nat, m => 1n+m, p, q, nat.eq.is(p, q, h))

# Float helpers
def flo.turn(+o: F32.Flo, +xl: U32, +xh: U32, +yl: U32, +yh: U32) -> Ob.OpTurn(Ma.Op.flo{o}, xl, xh, yl, yh, Lw.Bits(o, xl, yl), xh):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +m => +m2 => ins => hw =>
    Fp.flo(o)(two)(pc)(fp)(alt)(sp)(acc)(e)(d)(xl)(xh)(yl)(yh)(m)(m2)(ins)(hw)

def flo.unary.ign(o: F32.Flo, +a: Word(32n), +b: Word(32n), h: {F32.Flo.is_two(o) == False{} : Bool}) ->
  {F32.Flo.run(o, a, b) == F32.Flo.run(o, a, a) : Word(32n)}:
  match o:
    case F32.Flo.add{}:
      K.ft({F32.Float32.add(a, b) == F32.Float32.add(a, a) : Word(32n)}, h)
    case F32.Flo.sub{}:
      K.ft({F32.Float32.sub(a, b) == F32.Float32.sub(a, a) : Word(32n)}, h)
    case F32.Flo.mul{}:
      K.ft({F32.Float32.mul(a, b) == F32.Float32.mul(a, a) : Word(32n)}, h)
    case F32.Flo.div{}:
      K.ft({F32.Float32.div(a, b) == F32.Float32.div(a, a) : Word(32n)}, h)
    case F32.Flo.sqrt{}:
      {==}
    case F32.Flo.floor{}:
      {==}
    case F32.Flo.ceil{}:
      {==}
    case F32.Flo.trunc{}:
      {==}
    case F32.Flo.convert{}:
      {==}

def p.nat_mul(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, +b: Nat,
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat{a}, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat{b}, yl, yh)) ->
  Ob.CalcOk(Cd.Prim.calc(Nt.Prim.nat_mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Wd.nat.if(Nt.Nat.fits(Nat.mul(a, b)), Nat.mul(a, b))):
  +ha = Ob.nat.fits.of(Re.Nums{ps, ls}, a, xl, xh, irx)
  +hb = Ob.nat.fits.of(Re.Nums{ps, ls}, b, yl, yh, iry)
  +exl = whole.lo(Re.Nums{ps, ls}, Nt.Wd.nat{a}, xl, xh, irx)
  +exh = whole.hi(Re.Nums{ps, ls}, Nt.Wd.nat{a}, xl, xh, irx)
  +eyl = whole.lo(Re.Nums{ps, ls}, Nt.Wd.nat{b}, yl, yh, iry)
  +ok = Nt.Nat.fits(Nat.mul(a, b))
  +rl = Me.Pick(Me.Bit(ok), U.U(Nat.mul(a, b)), 4294967295)
  +rh = Me.Pick(Me.Bit(ok), Wo.High(Wo.Kind.nat(), 16), 4294967295)
  turn : Ob.OpTurn(Ma.Op.nat_mul{}, xl, xh, yl, yh, rl, rh) =
    (%Equal.sym(U32, xl, U.U(a), exl) : Ob.OpTurn(Ma.Op.nat_mul{}, _, xh, yl, yh, rl, rh);
     %Equal.sym(U32, xh, Wo.High(Wo.Kind.nat(), 16), exh) : Ob.OpTurn(Ma.Op.nat_mul{}, U.U(a), _, yl, yh, rl, rh);
     %Equal.sym(U32, yl, U.U(b), eyl) : Ob.OpTurn(Ma.Op.nat_mul{}, U.U(a), Wo.High(Wo.Kind.nat(), 16), _, yh, rl, rh);
     %By.nat(a, a2 => @+ha2: {N.fits(32n, a2) == True{} : Bool} -> {U32.or(Me.Bit(U32.is_eq(U.U(a2), 0)), Me.Bit(U32.is_eq(U32.div(U32.mul(U.U(a2), U.U(b)), Mw.One(U.U(a2))), U.U(b)))) == Me.Bit(Nt.Nat.fits(Nat.mul(a2, b))) : U32}, +ha2 => By.bool(U32.is_eq(U32.div(U32.mul(0, U.U(b)), Mw.One(0)), U.U(b)), c2 => {U32.or(1, Me.Bit(c2)) == 1 : U32}, {==}, {==}), +p => +ha2 => (+hnz = U321.succ.zero(p, ha2); %Equal.sym(Bool, U32.is_eq(U.U(1n+p), 0), False{}, hnz) : {U32.or(Me.Bit(_), Me.Bit(U32.is_eq(U32.div(U32.mul(U.U(1n+p), U.U(b)), Mw.One(U.U(1n+p))), U.U(b)))) == Me.Bit(Nt.Nat.fits(Nat.mul(1n+p, b))) : U32}; %Equal.sym(U32, Mw.One(U.U(1n+p)), U.U(1n+p), (%Equal.sym(Bool, U32.is_eq(U.U(1n+p), 0), False{}, hnz) : {Bool.pick(U32, Bool.not(_), U.U(1n+p), 1) == U.U(1n+p) : U32}; {==})) : {U32.or(0, Me.Bit(U32.is_eq(U32.div(U32.mul(U.U(1n+p), U.U(b)), _), U.U(b)))) == Me.Bit(Nt.Nat.fits(Nat.mul(1n+p, b))) : U32}; %Equal.sym(U32, U32.or(0, Me.Bit(U32.is_eq(U32.div(U32.mul(U.U(1n+p), U.U(b)), U.U(1n+p)), U.U(b)))), Me.Bit(U32.is_eq(U32.div(U32.mul(U.U(1n+p), U.U(b)), U.U(1n+p)), U.U(b))), By.bool(U32.is_eq(U32.div(U32.mul(U.U(1n+p), U.U(b)), U.U(1n+p)), U.U(b)), c3 => {U32.or(0, Me.Bit(c3)) == Me.Bit(c3) : U32}, {==}, {==})) : {_ == Me.Bit(Nt.Nat.fits(Nat.mul(1n+p, b))) : U32}; Equal.cong(Bool, U32, c => Me.Bit(c), U32.is_eq(U32.div(U32.mul(U.U(1n+p), U.U(b)), U.U(1n+p)), U.U(b)), Nt.Nat.fits(Nat.mul(1n+p, b)), Equal.trans(Bool, U32.is_eq(U32.div(U32.mul(U.U(1n+p), U.U(b)), U.U(1n+p)), U.U(b)), N.fits(32n, Nat.mul(1n+p, b)), Nt.Nat.fits(Nat.mul(1n+p, b)), By.bool.of(N.fits(32n, Nat.mul(1n+p, b)), f => {U32.is_eq(U32.div(U32.mul(U.U(1n+p), U.U(b)), U.U(1n+p)), U.U(b)) == f : Bool}, ef => (%Equal.sym(U32, U32.mul(U.U(1n+p), U.U(b)), U.U(Nat.mul(1n+p, b)), u32.mul.nat(1n+p, b, ha2)) : {U32.is_eq(U32.div(_, U.U(1n+p)), U.U(b)) == True{} : Bool}; %Equal.sym(U32, U32.div(U.U(Nat.mul(1n+p, b)), U.U(1n+p)), U.U(Nat.div(Nat.mul(1n+p, b), 1n+p)), Dv.u32.div(Nat.mul(1n+p, b), 1n+p, ef, ha2)) : {U32.is_eq(_, U.U(b)) == True{} : Bool}; %Equal.sym(Nat, Nat.div(Nat.mul(1n+p, b), 1n+p), b, (%Equal.sym(Nat, Nat.mul(1n+p, b), Nat.mul(b, 1n+p), mul.comm(1n+p, b)) : {Nat.div(_, 1n+p) == b : Nat}; K.p2.fst({Nat.div(Nat.mul(b, 1n+p), 1n+p) == b : Nat}, {Nat.mod(Nat.mul(b, 1n+p), 1n+p) == 0n : Nat}, Dv.divmod.of(Nat.mul(b, 1n+p), b, p, 0n, (Equal.sym(Nat, Nat.add(Nat.mul(b, 1n+p), 0n), Nat.mul(b, 1n+p), K.add.zero(Nat.mul(b, 1n+p))), K.le.of_zero(p)))))) : {U32.is_eq(U.U(_), U.U(b)) == True{} : Bool}; {\{U32: +w2 => Equal.cong(Cmp, Bool, c4 => Cmp.is_eq(c4), Word.cmp(32n, w2, w2), EQ{}, word.cmp.refl(32n, w2)); \{}} : @u4: U32 -> {U32.is_eq(u4, u4) == True{} : Bool}}(U.U(b))), ef => (+u = U32.mul(U.U(1n+p), U.U(b)); +m2 = U32.to_nat(u); +hm = {\{U32: +w => fits.to(32n, w); \{}} : @u3: U32 -> {N.fits(32n, U32.to_nat(u3)) == True{} : Bool}}(u); %U321.back(u) : {U32.is_eq(U32.div(_, U.U(1n+p)), U.U(b)) == False{} : Bool}; %Equal.sym(U32, U32.div(U.U(m2), U.U(1n+p)), U.U(Nat.div(m2, 1n+p)), Dv.u32.div(m2, 1n+p, hm, ha2)) : {U32.is_eq(_, U.U(b)) == False{} : Bool}; By.bool.of(U32.is_eq(U.U(Nat.div(m2, 1n+p)), U.U(b)), d => {d == False{} : Bool}, ed => (+eq_u = U321.u32.eq(U.U(Nat.div(m2, 1n+p)), U.U(b), ed); +hq = Equal.trans(Nat, Nat.div(m2, 1n+p), U32.to_nat(U.U(Nat.div(m2, 1n+p))), b, Equal.sym(Nat, U32.to_nat(U.U(Nat.div(m2, 1n+p))), Nat.div(m2, 1n+p), U321.to.from(Nat.div(m2, 1n+p), Dv.div.fits(32n, m2, 1n+p, hm))), Equal.trans(Nat, U32.to_nat(U.U(Nat.div(m2, 1n+p))), U32.to_nat(U.U(b)), b, Equal.cong(U32, Nat, u2 => U32.to_nat(u2), U.U(Nat.div(m2, 1n+p)), U.U(b), eq_u), U321.to.from(b, hb))); +em = K.p2.fst({m2 == Nat.add(Nat.mul(Nat.div(m2, 1n+p), 1n+p), Nat.mod(m2, 1n+p)) : Nat}, {Nat.is_le(Nat.mod(m2, 1n+p), p) == True{} : Bool}, Dv.divmod.is(m2, p)); +hle : {Nat.is_le(Nat.mul(1n+p, b), m2) == True{} : Bool} = (%Equal.sym(Nat, Nat.mul(1n+p, b), Nat.mul(b, 1n+p), mul.comm(1n+p, b)) : {Nat.is_le(_, m2) == True{} : Bool}; %Equal.sym(Nat, m2, Nat.add(Nat.mul(Nat.div(m2, 1n+p), 1n+p), Nat.mod(m2, 1n+p)), em) : {Nat.is_le(Nat.mul(b, 1n+p), _) == True{} : Bool}; %Equal.sym(Nat, Nat.div(m2, 1n+p), b, hq) : {Nat.is_le(Nat.mul(b, 1n+p), Nat.add(Nat.mul(_, 1n+p), Nat.mod(m2, 1n+p))) == True{} : Bool}; K.le.add(Nat.mul(b, 1n+p), Nat.mod(m2, 1n+p))); K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, N.fits(32n, Nat.mul(1n+p, b)), False{}, Equal.sym(Bool, N.fits(32n, Nat.mul(1n+p, b)), True{}, N.fits.le(32n, Nat.mul(1n+p, b), m2, hle, hm)), ef))), ed => {==}))), Equal.sym(Bool, Nt.Nat.fits(Nat.mul(1n+p, b)), N.fits(32n, Nat.mul(1n+p, b)), fits.iff(Nat.mul(1n+p, b)))))))(ha) : Ob.OpTurn(Ma.Op.nat_mul{}, U.U(a), Wo.High(Wo.Kind.nat(), 16), U.U(b), yh, Me.Pick(_, U.U(Nat.mul(a, b)), 4294967295), Me.Pick(_, Wo.High(Wo.Kind.nat(), 16), 4294967295));
     %u32.mul.nat(a, b, ha) : Ob.OpTurn(Ma.Op.nat_mul{}, U.U(a), Wo.High(Wo.Kind.nat(), 16), U.U(b), yh, Me.Pick(U32.or(Me.Bit(U32.is_eq(U.U(a), 0)), Me.Bit(U32.is_eq(U32.div(U32.mul(U.U(a), U.U(b)), Mw.One(U.U(a))), U.U(b)))), _, 4294967295), Me.Pick(U32.or(Me.Bit(U32.is_eq(U.U(a), 0)), Me.Bit(U32.is_eq(U32.div(U32.mul(U.U(a), U.U(b)), Mw.One(U.U(a))), U.U(b)))), Wo.High(Wo.Kind.nat(), 16), 4294967295));
     Ob.plain.turn(Ma.Op.nat_mul{}, U.U(a), Wo.High(Wo.Kind.nat(), 16), U.U(b), yh,
       Me.Pick(U32.or(Me.Bit(U32.is_eq(U.U(a), 0)), Me.Bit(U32.is_eq(U32.div(U32.mul(U.U(a), U.U(b)), Mw.One(U.U(a))), U.U(b)))), U32.mul(U.U(a), U.U(b)), 4294967295),
       Me.Pick(U32.or(Me.Bit(U32.is_eq(U.U(a), 0)), Me.Bit(U32.is_eq(U32.div(U32.mul(U.U(a), U.U(b)), Mw.One(U.U(a))), U.U(b)))), Wo.High(Wo.Kind.nat(), 16), 4294967295),
       ({==}, {==}), +m => R.nat_mul(U.U(a), Wo.High(Wo.Kind.nat(), 16), U.U(b), yh, m)))
  (Ob.Src.x{}, (Ob.Src.y{}, (rl, (rh, (({==}, ({==}, nat.if.is(ps, ls, ok, Nat.mul(a, b), {==}))), turn)))))

def u32.bin(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +op: Ma.Op, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: U32, +b: U32, +res: U32,
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.u32{H.bits(a)}, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls}, Nt.Wd.u32{H.bits(b)}, yl, yh),
  turn: Ob.OpTurn(op, a, Wo.High(Wo.Kind.u32(), 16), b, yh, res, Wo.High(Wo.Kind.u32(), 16))) ->
  Ob.CalcOk(Cd.Calc{op, rx, ry}, Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Number.wd(Nt.Number.u32{res})):
  +exl = whole.lo(Re.Nums{ps, ls}, Nt.Wd.u32{H.bits(a)}, xl, xh, irx)
  +exh = whole.hi(Re.Nums{ps, ls}, Nt.Wd.u32{H.bits(a)}, xl, xh, irx)
  +eyl = whole.lo(Re.Nums{ps, ls}, Nt.Wd.u32{H.bits(b)}, yl, yh, iry)
  +rh = Wo.High(Wo.Kind.u32(), 16)
  +ris : Re.Is(Re.Nums{ps, ls}, Nt.Number.wd(Nt.Number.u32{res}), res, rh) =
    (%Equal.sym(Nt.Wd, Nt.Number.wd(Nt.Number.u32{res}), Nt.Wd.u32{H.bits(res)}, u32.wd.eq(res)) : Re.Is(Re.Nums{ps, ls}, _, res, rh);
     (({==}, Unit{}), (Equal.sym(U32, U32{H.bits(res)}, res, u32.bits.eq(res)), {==})))
  turn2 : Ob.OpTurn(op, xl, xh, yl, yh, res, rh) =
    (%Equal.sym(U32, xl, U32{H.bits(a)}, exl) : Ob.OpTurn(op, _, xh, yl, yh, res, rh);
     %Equal.sym(U32, U32{H.bits(a)}, a, u32.bits.eq(a)) : Ob.OpTurn(op, _, xh, yl, yh, res, rh);
     %Equal.sym(U32, xh, rh, exh) : Ob.OpTurn(op, a, _, yl, yh, res, rh);
     %Equal.sym(U32, yl, U32{H.bits(b)}, eyl) : Ob.OpTurn(op, a, rh, _, yh, res, rh);
     %Equal.sym(U32, U32{H.bits(b)}, b, u32.bits.eq(b)) : Ob.OpTurn(op, a, rh, _, yh, res, rh);
     turn)
  (Ob.Src.x{}, (Ob.Src.y{}, (res, (rh, (({==}, ({==}, ris)), turn2)))))

def u32.un_k(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +op: Ma.Op, +kl: U32, +kh: U32, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: U32, +res: U32,
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.u32{H.bits(a)}, xl, xh),
  turn: Ob.OpTurn(op, a, Wo.High(Wo.Kind.u32(), 16), kl, kh, res, Wo.High(Wo.Kind.u32(), 16))) ->
  Ob.CalcOk(Cd.Calc{op, rx, Cd.Const(kl, kh)}, Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Number.wd(Nt.Number.u32{res})):
  +exl = whole.lo(Re.Nums{ps, ls}, Nt.Wd.u32{H.bits(a)}, xl, xh, irx)
  +exh = whole.hi(Re.Nums{ps, ls}, Nt.Wd.u32{H.bits(a)}, xl, xh, irx)
  +rh = Wo.High(Wo.Kind.u32(), 16)
  +ris : Re.Is(Re.Nums{ps, ls}, Nt.Number.wd(Nt.Number.u32{res}), res, rh) =
    (%Equal.sym(Nt.Wd, Nt.Number.wd(Nt.Number.u32{res}), Nt.Wd.u32{H.bits(res)}, u32.wd.eq(res)) : Re.Is(Re.Nums{ps, ls}, _, res, rh);
     (({==}, Unit{}), (Equal.sym(U32, U32{H.bits(res)}, res, u32.bits.eq(res)), {==})))
  turn2 : Ob.OpTurn(op, xl, xh, kl, kh, res, rh) =
    (%Equal.sym(U32, xl, U32{H.bits(a)}, exl) : Ob.OpTurn(op, _, xh, kl, kh, res, rh);
     %Equal.sym(U32, U32{H.bits(a)}, a, u32.bits.eq(a)) : Ob.OpTurn(op, _, xh, kl, kh, res, rh);
     %Equal.sym(U32, xh, rh, exh) : Ob.OpTurn(op, a, _, kl, kh, res, rh);
     turn)
  (Ob.Src.x{}, (Ob.Src.k{kl, kh}, (res, (rh, (({==}, ({==}, ris)), turn2)))))

def p.u32_shln(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: U32, +k: Nat,
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.u32{H.bits(a)}, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat{k}, yl, yh)) ->
  Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_shln{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Number.wd(Nt.Number.u32{U32.shln(a, k)})):
  +exl = whole.lo(Re.Nums{ps, ls}, Nt.Wd.u32{H.bits(a)}, xl, xh, irx)
  +exh = whole.hi(Re.Nums{ps, ls}, Nt.Wd.u32{H.bits(a)}, xl, xh, irx)
  +eyl = whole.lo(Re.Nums{ps, ls}, Nt.Wd.nat{k}, yl, yh, iry)
  +hk = Ob.nat.fits.of(Re.Nums{ps, ls}, k, yl, yh, iry)
  +rl = U32.shln(a, k)
  +rh = Wo.High(Wo.Kind.u32(), 16)
  +ris : Re.Is(Re.Nums{ps, ls}, Nt.Number.wd(Nt.Number.u32{rl}), rl, rh) =
    (%Equal.sym(Nt.Wd, Nt.Number.wd(Nt.Number.u32{rl}), Nt.Wd.u32{H.bits(rl)}, u32.wd.eq(rl)) : Re.Is(Re.Nums{ps, ls}, _, rl, rh);
     (({==}, Unit{}), (Equal.sym(U32, U32{H.bits(rl)}, rl, u32.bits.eq(rl)), {==})))
  turn : Ob.OpTurn(Ma.Op.shl{}, xl, xh, yl, yh, rl, rh) =
    (%Equal.sym(U32, xl, U32{H.bits(a)}, exl) : Ob.OpTurn(Ma.Op.shl{}, _, xh, yl, yh, rl, rh);
     %Equal.sym(U32, U32{H.bits(a)}, a, u32.bits.eq(a)) : Ob.OpTurn(Ma.Op.shl{}, _, xh, yl, yh, rl, rh);
     %Equal.sym(U32, xh, rh, exh) : Ob.OpTurn(Ma.Op.shl{}, a, _, yl, yh, rl, rh);
     %Equal.sym(U32, yl, U.U(k), eyl) : Ob.OpTurn(Ma.Op.shl{}, a, rh, _, yh, rl, rh);
     %By.bool.of(Nat.is_lt(k, 32n), c => {Me.Pick(Me.Bit(U32.is_lt(U.U(k), 32)), O.Left(a, Mw.Bits(U.U(k))), 0) == U32.shln(a, k) : U32}, +ec => (%Equal.sym(Bool, U32.is_lt(U.U(k), 32), Nat.is_lt(k, 32n), U321.lt.nat(k, 32n, hk, {==})) : {Me.Pick(Me.Bit(_), O.Left(a, Mw.Bits(U.U(k))), 0) == U32.shln(a, k) : U32}; %Equal.sym(Bool, Nat.is_lt(k, 32n), True{}, ec) : {Me.Pick(Me.Bit(_), O.Left(a, Mw.Bits(U.U(k))), 0) == U32.shln(a, k) : U32}; %Equal.sym(Nat, Mw.Bits(U.U(k)), k, Ob.bits.lt32(k, ec)) : {O.Left(a, _) == U32.shln(a, k) : U32}; Ob.left.shln(k, a)), +ec => (%Equal.sym(Bool, U32.is_lt(U.U(k), 32), Nat.is_lt(k, 32n), U321.lt.nat(k, 32n, hk, {==})) : {Me.Pick(Me.Bit(_), O.Left(a, Mw.Bits(U.U(k))), 0) == U32.shln(a, k) : U32}; %Equal.sym(Bool, Nat.is_lt(k, 32n), False{}, ec) : {Me.Pick(Me.Bit(_), O.Left(a, Mw.Bits(U.U(k))), 0) == U32.shln(a, k) : U32}; Equal.sym(U32, U32.shln(a, k), 0, Ob.shl.zero(k, a, ec)))) : Ob.OpTurn(Ma.Op.shl{}, a, rh, U.U(k), yh, _, rh);
     Ob.plain.turn(Ma.Op.shl{}, a, rh, U.U(k), yh, Me.Pick(Me.Bit(U32.is_lt(U.U(k), 32)), O.Left(a, Mw.Bits(U.U(k))), 0), rh,
       ({==}, {==}), +m => R.shl(a, rh, U.U(k), yh, m)))
  (Ob.Src.x{}, (Ob.Src.y{}, (rl, (rh, (({==}, ({==}, ris)), turn)))))

def p.u32_shrn(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: U32, +k: Nat,
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.u32{H.bits(a)}, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat{k}, yl, yh)) ->
  Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_shrn{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Number.wd(Nt.Number.u32{U32.shrn(a, k)})):
  +exl = whole.lo(Re.Nums{ps, ls}, Nt.Wd.u32{H.bits(a)}, xl, xh, irx)
  +exh = whole.hi(Re.Nums{ps, ls}, Nt.Wd.u32{H.bits(a)}, xl, xh, irx)
  +eyl = whole.lo(Re.Nums{ps, ls}, Nt.Wd.nat{k}, yl, yh, iry)
  +hk = Ob.nat.fits.of(Re.Nums{ps, ls}, k, yl, yh, iry)
  +rl = U32.shrn(a, k)
  +rh = Wo.High(Wo.Kind.u32(), 16)
  +ris : Re.Is(Re.Nums{ps, ls}, Nt.Number.wd(Nt.Number.u32{rl}), rl, rh) =
    (%Equal.sym(Nt.Wd, Nt.Number.wd(Nt.Number.u32{rl}), Nt.Wd.u32{H.bits(rl)}, u32.wd.eq(rl)) : Re.Is(Re.Nums{ps, ls}, _, rl, rh);
     (({==}, Unit{}), (Equal.sym(U32, U32{H.bits(rl)}, rl, u32.bits.eq(rl)), {==})))
  turn : Ob.OpTurn(Ma.Op.shr{}, xl, xh, yl, yh, rl, rh) =
    (%Equal.sym(U32, xl, U32{H.bits(a)}, exl) : Ob.OpTurn(Ma.Op.shr{}, _, xh, yl, yh, rl, rh);
     %Equal.sym(U32, U32{H.bits(a)}, a, u32.bits.eq(a)) : Ob.OpTurn(Ma.Op.shr{}, _, xh, yl, yh, rl, rh);
     %Equal.sym(U32, xh, rh, exh) : Ob.OpTurn(Ma.Op.shr{}, a, _, yl, yh, rl, rh);
     %Equal.sym(U32, yl, U.U(k), eyl) : Ob.OpTurn(Ma.Op.shr{}, a, rh, _, yh, rl, rh);
     %By.bool.of(Nat.is_lt(k, 32n), c => {Me.Pick(Me.Bit(U32.is_lt(U.U(k), 32)), O.Right(a, Mw.Bits(U.U(k))), 0) == U32.shrn(a, k) : U32}, +ec => (%Equal.sym(Bool, U32.is_lt(U.U(k), 32), Nat.is_lt(k, 32n), U321.lt.nat(k, 32n, hk, {==})) : {Me.Pick(Me.Bit(_), O.Right(a, Mw.Bits(U.U(k))), 0) == U32.shrn(a, k) : U32}; %Equal.sym(Bool, Nat.is_lt(k, 32n), True{}, ec) : {Me.Pick(Me.Bit(_), O.Right(a, Mw.Bits(U.U(k))), 0) == U32.shrn(a, k) : U32}; %Equal.sym(Nat, Mw.Bits(U.U(k)), k, Ob.bits.lt32(k, ec)) : {O.Right(a, _) == U32.shrn(a, k) : U32}; Ob.right.shrn(k, a)), +ec => (%Equal.sym(Bool, U32.is_lt(U.U(k), 32), Nat.is_lt(k, 32n), U321.lt.nat(k, 32n, hk, {==})) : {Me.Pick(Me.Bit(_), O.Right(a, Mw.Bits(U.U(k))), 0) == U32.shrn(a, k) : U32}; %Equal.sym(Bool, Nat.is_lt(k, 32n), False{}, ec) : {Me.Pick(Me.Bit(_), O.Right(a, Mw.Bits(U.U(k))), 0) == U32.shrn(a, k) : U32}; Equal.sym(U32, U32.shrn(a, k), 0, Ob.shr.zero(k, a, ec)))) : Ob.OpTurn(Ma.Op.shr{}, a, rh, U.U(k), yh, _, rh);
     Ob.plain.turn(Ma.Op.shr{}, a, rh, U.U(k), yh, Me.Pick(Me.Bit(U32.is_lt(U.U(k), 32)), O.Right(a, Mw.Bits(U.U(k))), 0), rh,
       ({==}, {==}), +m => R.shr(a, rh, U.U(k), yh, m)))
  (Ob.Src.x{}, (Ob.Src.y{}, (rl, (rh, (({==}, ({==}, ris)), turn)))))

def p.u32_count(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +c: Nt.Count, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: U32, irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.u32{H.bits(a)}, xl, xh)) ->
  Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_count{c}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Wd.nat.if(Nt.Nat.fits(Nt.Count.get(c, a)), Nt.Count.get(c, a))):
  ((_, _), (+exl, _)) = irx
  +hf = Ct.fits(c, a)
  +rl = U.U(Nt.Count.get(c, a))
  +rh = Wo.High(Wo.Kind.nat(), 16)
  +ris : Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat.if(Nt.Nat.fits(Nt.Count.get(c, a)), Nt.Count.get(c, a)), rl, rh) =
    (%Equal.sym(Bool, Nt.Nat.fits(Nt.Count.get(c, a)), True{}, hf) : Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat.if(_, Nt.Count.get(c, a)), rl, rh);
     ((Ob.ok.nat(Nt.Count.get(c, a), hf), Unit{}), ({==}, {==})))
  turn : Ob.OpTurn(Cd.Counts.op(c), xl, xh, 0, rh, rl, rh) =
    (%Equal.sym(U32, xl, U32{H.bits(a)}, exl) : Ob.OpTurn(Cd.Counts.op(c), _, xh, 0, rh, rl, rh);
     %Equal.sym(U32, U32{H.bits(a)}, a, u32.bits.eq(a)) : Ob.OpTurn(Cd.Counts.op(c), _, xh, 0, rh, rl, rh);
     {\{Nt.Count.ones: (%Oc.ones.eq(a) : Ob.OpTurn(Ma.Op.ones{}, a, xh, 0, Wo.High(Wo.Kind.nat(), 16), _, Wo.High(Wo.Kind.nat(), 16)); Ob.plain.turn(Ma.Op.ones{}, a, xh, 0, Wo.High(Wo.Kind.nat(), 16), Me.Ones(a), Wo.High(Wo.Kind.nat(), 16), ({==}, {==}), +m => R.ones(a, xh, 0, Wo.High(Wo.Kind.nat(), 16), m))); \{Nt.Count.zeros: (%Oc.zeros.eq(a) : Ob.OpTurn(Ma.Op.zeros{}, a, xh, 0, Wo.High(Wo.Kind.nat(), 16), _, Wo.High(Wo.Kind.nat(), 16)); Ob.plain.turn(Ma.Op.zeros{}, a, xh, 0, Wo.High(Wo.Kind.nat(), 16), Me.Ones(U32.sub(U32.and(a, U32.sub(0, a)), 1)), Wo.High(Wo.Kind.nat(), 16), ({==}, {==}), +m => R.zeros(a, xh, 0, Wo.High(Wo.Kind.nat(), 16), m))); \{Nt.Count.log: (%Oc.log.eq(a) : Ob.OpTurn(Ma.Op.log{}, a, xh, 0, Wo.High(Wo.Kind.nat(), 16), _, Wo.High(Wo.Kind.nat(), 16)); Ob.plain.turn(Ma.Op.log{}, a, xh, 0, Wo.High(Wo.Kind.nat(), 16), Me.Ones(O.Right(Oc.Smear(a), 1n)), Wo.High(Wo.Kind.nat(), 16), ({==}, {==}), +m => R.log(a, xh, 0, Wo.High(Wo.Kind.nat(), 16), m))); \{}}}} : @c2: Nt.Count -> Ob.OpTurn(Cd.Counts.op(c2), a, xh, 0, Wo.High(Wo.Kind.nat(), 16), U.U(Nt.Count.get(c2, a)), Wo.High(Wo.Kind.nat(), 16))}(c))
  (Ob.Src.x{}, (Ob.Src.k{0, rh}, (rl, (rh, (({==}, ({==}, ris)), turn)))))

def p.u32_fit(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +m: Nat, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +w: Word(32n), +hm: {Nat.is_le(m, 32n) == True{} : Bool},
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.u32{w}, xl, xh)) ->
  Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_fit{m}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Wd.word{m, Sd.Word.resize(32n, m, w)}):
  +exl = whole.lo(Re.Nums{ps, ls}, Nt.Wd.u32{w}, xl, xh, irx)
  +mask : U32 = U32{Sd.Word.resize(m, 32n, Sd.Word.fill(m, True{}))}
  +tl : U32 = U32{Sd.Word.resize(m, 32n, Sd.Word.resize(32n, m, w))}
  +rh = Wo.High(Wo.Kind.word(m), 16)
  +ris : Re.Is(Re.Nums{ps, ls}, Nt.Wd.word{m, Sd.Word.resize(32n, m, w)}, tl, rh) =
    ((Ob.ok.word(m, Sd.Word.resize(32n, m, w), hm), Unit{}), ({==}, {==}))
  +emask : {U32.and(U32{w}, mask) == tl : U32} =
    (%Equal.sym(Word(m), Sd.Word.fill(m, True{}), W.ones(m), fill.ones(m)) : {U32.and(U32{w}, U32{Sd.Word.resize(m, 32n, _)}) == tl : U32};
     Equal.cong(Word(32n), U32, v => U32{v}, Word.and(32n, w, Sd.Word.resize(m, 32n, W.ones(m))), Sd.Word.resize(m, 32n, Sd.Word.resize(32n, m, w)), Ob.resize.mask(m, w, hm)))
  turn1 : Ob.OpTurn(Ma.Op.and{}, xl, xh, mask, 0, tl, xh) =
    (%Equal.sym(U32, xl, U32{w}, exl) : Ob.OpTurn(Ma.Op.and{}, _, xh, mask, 0, tl, xh);
     %emask : Ob.OpTurn(Ma.Op.and{}, U32{w}, xh, mask, 0, _, xh);
     Ob.plain.turn(Ma.Op.and{}, U32{w}, xh, mask, 0, U32.and(U32{w}, mask), xh, ({==}, {==}), +mb => V.and(U32{w}, xh, mask, 0, mb)))
  turn2 : Ob.OpTurn(Ma.Op.tag{}, tl, xh, 0, rh, tl, rh) =
    (%Ob.tag.const(xh, rh) : Ob.OpTurn(Ma.Op.tag{}, tl, xh, 0, rh, tl, _);
     Ob.plain.turn(Ma.Op.tag{}, tl, xh, 0, rh, tl, U32.add(U32.and(xh, 0), rh), ({==}, {==}), +mb => V.tag(tl, xh, 0, rh, mb)))
  (Ob.Src.x{}, (Ob.Src.k{mask, 0}, (Ob.Src.k{0, rh}, (tl, (xh, (tl, (rh, (({==}, ({==}, ({==}, ris))), (turn1, turn2)))))))))

# Of a word that there may be
# ---------------------------

# the code c leaves the word that Native gives, if it gives one
def Calc(+c: Cd.Calc, +n: Re.Nums, +x: Cd.Ref, +y: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32, m: Maybe<&2, Nt.Wd>) -> Type:
  match m:
    case Some{+w}: Ob.CalcOk(c, n, x, y, xl, xh, yl, yh, w)
    case None{}: Unit

def when(b: Bool, +x: Nt.Number, -c: Cd.Calc, +ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32, k: @+e: {b == True{} : Bool} -> Ob.CalcOk(c, Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Number.wd(x))) ->
  Calc(c, Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Number.some(Nt.Number.if(b, x))):
  match b:
    case True{}: k({==})
    case False{}: Unit{}

def f32.no(x: Maybe<&2, Word(32n)>, -o: F32.Flo, -c: Cd.Calc, +ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32) -> Calc(c, Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Number.some(Nt.Flo.number(True{}, o, x, None{}))):
  match x:
    case Some{_}: Unit{}
    case None{}: Unit{}

def p.f32(two: Bool, +o: F32.Flo, +ho: {F32.Flo.is_two(o) == two : Bool}, a: Nt.Number, b: Nt.Arg.Of(Bool.pick(Nt.Arg, two, Nt.Arg.number{}, Nt.Arg.none{})), +ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +y: Nt.Wd,
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Number.raw(a), xl, xh), +iry: Re.Is(Re.Nums{ps, ls}, Nt.Arg.wd(Bool.pick(Nt.Arg, two, Nt.Arg.number{}, Nt.Arg.none{}), b, y), yl, yh)) ->
  Calc(Cd.Prim.calc(Nt.Prim.f32{o}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Number.some(Nt.Flo.value(two, o, a, b))):
  match two a b:
    case True{} Nt.Number.word{+n, +v} Nt.Number.word{+m, +w}: By.bool.of(Nat.is_eq(n, 32n), a2 => Calc(Cd.Prim.calc(Nt.Prim.f32{o}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Number.some(Nt.Flo.number(True{}, o, Nt.Float.if(a2, Sd.Word.resize(n, 32n, v)), Nt.Float.if(Nat.is_eq(m, 32n), Sd.Word.resize(m, 32n, w))))), +en => By.bool.of(Nat.is_eq(m, 32n), b2 => Calc(Cd.Prim.calc(Nt.Prim.f32{o}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Number.some(Nt.Flo.number(True{}, o, Nt.Float.if(True{}, Sd.Word.resize(n, 32n, v)), Nt.Float.if(b2, Sd.Word.resize(m, 32n, w))))), +em => (+rl : U32 = U32{F32.Flo.run(o, Sd.Word.resize(n, 32n, v), Sd.Word.resize(m, 32n, w))}; +rh = Wo.High(Wo.Kind.word(32n), 16); +exh : {xh == rh : U32} = (%nat.eq.is(n, 32n, en) : {xh == Wo.High(Wo.Kind.word(_), 16) : U32}; whole.hi(Re.Nums{ps, ls}, Nt.Wd.word{n, v}, xl, xh, irx)); turn : Ob.OpTurn(Ma.Op.flo{o}, xl, xh, yl, yh, rl, rh) = (%Equal.sym(U32, xl, U32{Sd.Word.resize(n, 32n, v)}, whole.lo(Re.Nums{ps, ls}, Nt.Wd.word{n, v}, xl, xh, irx)) : Ob.OpTurn(Ma.Op.flo{o}, _, xh, yl, yh, rl, rh); %Equal.sym(U32, xh, rh, exh) : Ob.OpTurn(Ma.Op.flo{o}, U32{Sd.Word.resize(n, 32n, v)}, _, yl, yh, rl, rh); %Equal.sym(U32, yl, U32{Sd.Word.resize(m, 32n, w)}, whole.lo(Re.Nums{ps, ls}, Nt.Wd.word{m, w}, yl, yh, iry)) : Ob.OpTurn(Ma.Op.flo{o}, U32{Sd.Word.resize(n, 32n, v)}, rh, _, yh, rl, rh); flo.turn(o, U32{Sd.Word.resize(n, 32n, v)}, rh, U32{Sd.Word.resize(m, 32n, w)}, yh)); (Ob.Src.x{}, (Ob.Src.y{}, (rl, (rh, (({==}, ({==}, (({==}, Unit{}), (Equal.cong(Word(32n), U32, u => U32{u}, F32.Flo.run(o, Sd.Word.resize(n, 32n, v), Sd.Word.resize(m, 32n, w)), Sd.Word.resize(32n, 32n, F32.Flo.run(o, Sd.Word.resize(n, 32n, v), Sd.Word.resize(m, 32n, w))), Equal.sym(Word(32n), Sd.Word.resize(32n, 32n, F32.Flo.run(o, Sd.Word.resize(n, 32n, v), Sd.Word.resize(m, 32n, w))), F32.Flo.run(o, Sd.Word.resize(n, 32n, v), Sd.Word.resize(m, 32n, w)), Ob.resize.same(32n, F32.Flo.run(o, Sd.Word.resize(n, 32n, v), Sd.Word.resize(m, 32n, w))))), {==})))), turn)))))), +em => Unit{}), +en => By.bool.of(Nat.is_eq(m, 32n), b2 => Calc(Cd.Prim.calc(Nt.Prim.f32{o}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Number.some(Nt.Flo.number(True{}, o, Nt.Float.if(False{}, Sd.Word.resize(n, 32n, v)), Nt.Float.if(b2, Sd.Word.resize(m, 32n, w))))), +em => Unit{}, +em => Unit{}))
    case True{} Nt.Number.word{+n, +v} Nt.Number.nat{_}: f32.no(Nt.Float.if(Nat.is_eq(n, 32n), Sd.Word.resize(n, 32n, v)), o, Cd.Prim.calc(Nt.Prim.f32{o}, rx, ry), ps, ls, rx, ry, xl, xh, yl, yh)
    case True{} Nt.Number.word{+n, +v} Nt.Number.u32{_}: f32.no(Nt.Float.if(Nat.is_eq(n, 32n), Sd.Word.resize(n, 32n, v)), o, Cd.Prim.calc(Nt.Prim.f32{o}, rx, ry), ps, ls, rx, ry, xl, xh, yl, yh)
    case True{} Nt.Number.nat{_} Nt.Number.word{+m, +w}: Unit{}
    case True{} Nt.Number.nat{_} Nt.Number.nat{_}: Unit{}
    case True{} Nt.Number.nat{_} Nt.Number.u32{_}: Unit{}
    case True{} Nt.Number.u32{_} Nt.Number.word{+m, +w}: Unit{}
    case True{} Nt.Number.u32{_} Nt.Number.nat{_}: Unit{}
    case True{} Nt.Number.u32{_} Nt.Number.u32{_}: Unit{}
    case False{} Nt.Number.word{+n, +v} _: By.bool.of(Nat.is_eq(n, 32n), a3 => Calc(Cd.Prim.calc(Nt.Prim.f32{o}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Number.some(Nt.Flo.number(False{}, o, Nt.Float.if(a3, Sd.Word.resize(n, 32n, v)), None{}))), +en2 => (+rl2 : U32 = U32{F32.Flo.run(o, Sd.Word.resize(n, 32n, v), Sd.Word.resize(n, 32n, v))}; +rh2 = Wo.High(Wo.Kind.word(32n), 16); +exh2 : {xh == rh2 : U32} = (%nat.eq.is(n, 32n, en2) : {xh == Wo.High(Wo.Kind.word(_), 16) : U32}; whole.hi(Re.Nums{ps, ls}, Nt.Wd.word{n, v}, xl, xh, irx)); turn : Ob.OpTurn(Ma.Op.flo{o}, xl, xh, yl, yh, rl2, rh2) = (%Equal.sym(U32, xl, U32{Sd.Word.resize(n, 32n, v)}, whole.lo(Re.Nums{ps, ls}, Nt.Wd.word{n, v}, xl, xh, irx)) : Ob.OpTurn(Ma.Op.flo{o}, _, xh, yl, yh, rl2, rh2); %Equal.sym(U32, xh, rh2, exh2) : Ob.OpTurn(Ma.Op.flo{o}, U32{Sd.Word.resize(n, 32n, v)}, _, yl, yh, rl2, rh2); %flo.unary.ign(o, Sd.Word.resize(n, 32n, v), Me.Word.of(yl), ho) : Ob.OpTurn(Ma.Op.flo{o}, U32{Sd.Word.resize(n, 32n, v)}, rh2, yl, yh, U32{_}, rh2); flo.turn(o, U32{Sd.Word.resize(n, 32n, v)}, rh2, yl, yh)); (Ob.Src.x{}, (Ob.Src.y{}, (rl2, (rh2, (({==}, ({==}, (({==}, Unit{}), (Equal.cong(Word(32n), U32, u2 => U32{u2}, F32.Flo.run(o, Sd.Word.resize(n, 32n, v), Sd.Word.resize(n, 32n, v)), Sd.Word.resize(32n, 32n, F32.Flo.run(o, Sd.Word.resize(n, 32n, v), Sd.Word.resize(n, 32n, v))), Equal.sym(Word(32n), Sd.Word.resize(32n, 32n, F32.Flo.run(o, Sd.Word.resize(n, 32n, v), Sd.Word.resize(n, 32n, v))), F32.Flo.run(o, Sd.Word.resize(n, 32n, v), Sd.Word.resize(n, 32n, v)), Ob.resize.same(32n, F32.Flo.run(o, Sd.Word.resize(n, 32n, v), Sd.Word.resize(n, 32n, v))))), {==})))), turn)))))), +en2 => Unit{})
    case False{} Nt.Number.nat{_} _: Unit{}
    case False{} Nt.Number.u32{_} _: Unit{}

# Each operation
# --------------

def prim(p: Nt.Prim, a: Nt.Arg.Of(Nt.Prim.first(p)), b: Nt.Arg.Of(Nt.Prim.second(p)), +ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +x: Nt.Wd, +y: Nt.Wd,
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Arg.wd(Nt.Prim.first(p), a, x), xl, xh), +iry: Re.Is(Re.Nums{ps, ls}, Nt.Arg.wd(Nt.Prim.second(p), b, y), yl, yh)) ->
  Calc(Cd.Prim.calc(p, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Number.some(Nt.Prim.value(p, a, b))):
  match p a b:
    case Nt.Prim.nat_add{} +k1 +k2:
      +ha = Ob.nat.fits.of(Re.Nums{ps, ls}, k1, xl, xh, irx)
      +hb = Ob.nat.fits.of(Re.Nums{ps, ls}, k2, yl, yh, iry)
      +exl2 = whole.lo(Re.Nums{ps, ls}, Nt.Wd.nat{k1}, xl, xh, irx)
      +exh = whole.hi(Re.Nums{ps, ls}, Nt.Wd.nat{k1}, xl, xh, irx)
      +eyl = whole.lo(Re.Nums{ps, ls}, Nt.Wd.nat{k2}, yl, yh, iry)
      +ok = Nt.Nat.fits(Nat.add(k1, k2))
      +rl2 = Me.Pick(Me.Bit(ok), U.U(Nat.add(k1, k2)), 4294967295)
      +rh2 = Me.Pick(Me.Bit(ok), Wo.High(Wo.Kind.nat(), 16), 4294967295)
      turn : Ob.OpTurn(Ma.Op.nat_add{}, xl, xh, yl, yh, rl2, rh2) = (%Equal.sym(U32, xl, U.U(k1), exl2) : Ob.OpTurn(Ma.Op.nat_add{}, _, xh, yl, yh, rl2, rh2); %Equal.sym(U32, xh, Wo.High(Wo.Kind.nat(), 16), exh) : Ob.OpTurn(Ma.Op.nat_add{}, U.U(k1), _, yl, yh, rl2, rh2); %Equal.sym(U32, yl, U.U(k2), eyl) : Ob.OpTurn(Ma.Op.nat_add{}, U.U(k1), Wo.High(Wo.Kind.nat(), 16), _, yh, rl2, rh2); %nat_add.ok(k1, k2, ha, hb) : Ob.OpTurn(Ma.Op.nat_add{}, U.U(k1), Wo.High(Wo.Kind.nat(), 16), U.U(k2), yh, Me.Pick(Me.Bit(_), U.U(Nat.add(k1, k2)), 4294967295), Me.Pick(Me.Bit(_), Wo.High(Wo.Kind.nat(), 16), 4294967295)); %U.add(k1, k2) : Ob.OpTurn(Ma.Op.nat_add{}, U.U(k1), Wo.High(Wo.Kind.nat(), 16), U.U(k2), yh, Me.Pick(Me.Bit(U32.is_ge(U32.add(U.U(k1), U.U(k2)), U.U(k1))), _, 4294967295), Me.Pick(Me.Bit(U32.is_ge(U32.add(U.U(k1), U.U(k2)), U.U(k1))), Wo.High(Wo.Kind.nat(), 16), 4294967295)); Ob.plain.turn(Ma.Op.nat_add{}, U.U(k1), Wo.High(Wo.Kind.nat(), 16), U.U(k2), yh, Me.Pick(Me.Bit(U32.is_ge(U32.add(U.U(k1), U.U(k2)), U.U(k1))), U32.add(U.U(k1), U.U(k2)), 4294967295), Me.Pick(Me.Bit(U32.is_ge(U32.add(U.U(k1), U.U(k2)), U.U(k1))), Wo.High(Wo.Kind.nat(), 16), 4294967295), ({==}, {==}), +m2 => R.nat_add(U.U(k1), Wo.High(Wo.Kind.nat(), 16), U.U(k2), yh, m2)))
      (Ob.Src.x{}, (Ob.Src.y{}, (rl2, (rh2, (({==}, ({==}, nat.if.is(ps, ls, ok, Nat.add(k1, k2), {==}))), turn)))))
    case Nt.Prim.nat_sub{} +k1 +k2:
      +ha2 = Ob.nat.fits.of(Re.Nums{ps, ls}, k1, xl, xh, irx)
      +hb2 = Ob.nat.fits.of(Re.Nums{ps, ls}, k2, yl, yh, iry)
      +exl3 = whole.lo(Re.Nums{ps, ls}, Nt.Wd.nat{k1}, xl, xh, irx)
      +exh2 = whole.hi(Re.Nums{ps, ls}, Nt.Wd.nat{k1}, xl, xh, irx)
      +eyl2 = whole.lo(Re.Nums{ps, ls}, Nt.Wd.nat{k2}, yl, yh, iry)
      +hf2 = Lm.fits.back(Nat.sub(k1, k2), By.bool.of(Nat.is_le(k2, k1), c3 => {N.fits(32n, Nat.sub(k1, k2)) == True{} : Bool}, ec2 => N.fits.part(k2, 32n, Nat.sub(k1, k2), (%Equal.sym(Nat, Nat.add(k2, Nat.sub(k1, k2)), k1, K.le.sub(k2, k1, ec2)) : {N.fits(32n, _) == True{} : Bool}; ha2)), ec2 => (%Equal.sym(Nat, Nat.sub(k1, k2), 0n, nat_sub.none(k1, k2, ec2)) : {N.fits(32n, _) == True{} : Bool}; {==})))
      +rl3 = U.U(Nat.sub(k1, k2))
      +rh3 = Wo.High(Wo.Kind.nat(), 16)
      +ris2 : Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat.if(Nt.Nat.fits(Nat.sub(k1, k2)), Nat.sub(k1, k2)), rl3, rh3) = (%Equal.sym(Bool, Nt.Nat.fits(Nat.sub(k1, k2)), True{}, hf2) : Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat.if(_, Nat.sub(k1, k2)), rl3, rh3); ((Ob.ok.nat(Nat.sub(k1, k2), hf2), Unit{}), ({==}, {==})))
      turn : Ob.OpTurn(Ma.Op.nat_sub{}, xl, xh, yl, yh, rl3, rh3) = (%Equal.sym(U32, xl, U.U(k1), exl3) : Ob.OpTurn(Ma.Op.nat_sub{}, _, xh, yl, yh, rl3, rh3); %Equal.sym(U32, xh, rh3, exh2) : Ob.OpTurn(Ma.Op.nat_sub{}, U.U(k1), _, yl, yh, rl3, rh3); %Equal.sym(U32, yl, U.U(k2), eyl2) : Ob.OpTurn(Ma.Op.nat_sub{}, U.U(k1), rh3, _, yh, rl3, rh3); %By.bool.of(Nat.is_le(k2, k1), c4 => {Me.Pick(Me.Bit(c4), U32.sub(U.U(k1), U.U(k2)), 0) == U.U(Nat.sub(k1, k2)) : U32}, ec => U.sub(k1, k2, ec), ec => Equal.sym(U32, U.U(Nat.sub(k1, k2)), 0, Equal.cong(Nat, U32, k3 => U.U(k3), Nat.sub(k1, k2), 0n, nat_sub.none(k1, k2, ec)))) : Ob.OpTurn(Ma.Op.nat_sub{}, U.U(k1), rh3, U.U(k2), yh, _, rh3); %Equal.trans(Bool, U32.is_ge(U.U(k1), U.U(k2)), Cmp.is_ge(Nat.cmp(k1, k2)), Nat.is_le(k2, k1), Equal.cong(Cmp, Bool, c2 => Cmp.is_ge(c2), U32.cmp(U.U(k1), U.U(k2)), Nat.cmp(k1, k2), U.cmp(k1, k2, ha2, hb2)), Dv.ge.le(k1, k2)) : Ob.OpTurn(Ma.Op.nat_sub{}, U.U(k1), rh3, U.U(k2), yh, Me.Pick(Me.Bit(_), U32.sub(U.U(k1), U.U(k2)), 0), rh3); Ob.plain.turn(Ma.Op.nat_sub{}, U.U(k1), rh3, U.U(k2), yh, Me.Pick(Me.Bit(U32.is_ge(U.U(k1), U.U(k2))), U32.sub(U.U(k1), U.U(k2)), 0), rh3, ({==}, {==}), +m3 => R.nat_sub(U.U(k1), rh3, U.U(k2), yh, m3)))
      (Ob.Src.x{}, (Ob.Src.y{}, (rl3, (rh3, (({==}, ({==}, ris2)), turn)))))
    case Nt.Prim.nat_mul{} +k1 +k2:
      p.nat_mul(ps, ls, rx, ry, xl, xh, yl, yh, k1, k2, irx, iry)
    case Nt.Prim.nat_double{} +k1 _:
      +ha3 = Ob.nat.fits.of(Re.Nums{ps, ls}, k1, xl, xh, irx)
      +exl4 = whole.lo(Re.Nums{ps, ls}, Nt.Wd.nat{k1}, xl, xh, irx)
      +exh3 = whole.hi(Re.Nums{ps, ls}, Nt.Wd.nat{k1}, xl, xh, irx)
      %Equal.sym(Nat, Nat.double(k1), Nat.add(k1, k1), Q.twice(k1)) : Ob.CalcOk(Cd.Prim.calc(Nt.Prim.nat_double{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Wd.nat.if(Nt.Nat.fits(_), _))
      +ok2 = Nt.Nat.fits(Nat.add(k1, k1))
      +rl4 = Me.Pick(Me.Bit(ok2), U.U(Nat.add(k1, k1)), 4294967295)
      +rh4 = Me.Pick(Me.Bit(ok2), Wo.High(Wo.Kind.nat(), 16), 4294967295)
      turn : Ob.OpTurn(Ma.Op.nat_add{}, xl, xh, xl, xh, rl4, rh4) = (%Equal.sym(U32, xl, U.U(k1), exl4) : Ob.OpTurn(Ma.Op.nat_add{}, _, xh, _, xh, rl4, rh4); %Equal.sym(U32, xh, Wo.High(Wo.Kind.nat(), 16), exh3) : Ob.OpTurn(Ma.Op.nat_add{}, U.U(k1), _, U.U(k1), _, rl4, rh4); %nat_add.ok(k1, k1, ha3, ha3) : Ob.OpTurn(Ma.Op.nat_add{}, U.U(k1), Wo.High(Wo.Kind.nat(), 16), U.U(k1), Wo.High(Wo.Kind.nat(), 16), Me.Pick(Me.Bit(_), U.U(Nat.add(k1, k1)), 4294967295), Me.Pick(Me.Bit(_), Wo.High(Wo.Kind.nat(), 16), 4294967295)); %U.add(k1, k1) : Ob.OpTurn(Ma.Op.nat_add{}, U.U(k1), Wo.High(Wo.Kind.nat(), 16), U.U(k1), Wo.High(Wo.Kind.nat(), 16), Me.Pick(Me.Bit(U32.is_ge(U32.add(U.U(k1), U.U(k1)), U.U(k1))), _, 4294967295), Me.Pick(Me.Bit(U32.is_ge(U32.add(U.U(k1), U.U(k1)), U.U(k1))), Wo.High(Wo.Kind.nat(), 16), 4294967295)); Ob.plain.turn(Ma.Op.nat_add{}, U.U(k1), Wo.High(Wo.Kind.nat(), 16), U.U(k1), Wo.High(Wo.Kind.nat(), 16), Me.Pick(Me.Bit(U32.is_ge(U32.add(U.U(k1), U.U(k1)), U.U(k1))), U32.add(U.U(k1), U.U(k1)), 4294967295), Me.Pick(Me.Bit(U32.is_ge(U32.add(U.U(k1), U.U(k1)), U.U(k1))), Wo.High(Wo.Kind.nat(), 16), 4294967295), ({==}, {==}), +m4 => R.nat_add(U.U(k1), Wo.High(Wo.Kind.nat(), 16), U.U(k1), Wo.High(Wo.Kind.nat(), 16), m4)))
      (Ob.Src.x{}, (Ob.Src.x{}, (rl4, (rh4, (({==}, ({==}, nat.if.is(ps, ls, ok2, Nat.add(k1, k1), {==}))), turn)))))
    case Nt.Prim.nat_pred{} 1n+(+k1) _:
      +ha4 = Ob.nat.fits.of(Re.Nums{ps, ls}, 1n+k1, xl, xh, irx)
      +exl5 = whole.lo(Re.Nums{ps, ls}, Nt.Wd.nat{1n+k1}, xl, xh, irx)
      +exh4 = whole.hi(Re.Nums{ps, ls}, Nt.Wd.nat{1n+k1}, xl, xh, irx)
      +hf3 = Lm.fits.back(k1, N.fits.le(32n, k1, 1n+k1, K.le.succ(k1, k1, K.le.refl(k1)), ha4))
      +rl5 = U.U(k1)
      +rh5 = Wo.High(Wo.Kind.nat(), 16)
      +ris3 : Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat.if(Nt.Nat.fits(k1), k1), rl5, rh5) = (%Equal.sym(Bool, Nt.Nat.fits(k1), True{}, hf3) : Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat.if(_, k1), rl5, rh5); ((Ob.ok.nat(k1, hf3), Unit{}), ({==}, {==})))
      turn : Ob.OpTurn(Ma.Op.sub{}, xl, xh, 1, 0, rl5, rh5) = (%Equal.sym(U32, xl, U.U(1n+k1), exl5) : Ob.OpTurn(Ma.Op.sub{}, _, xh, 1, 0, rl5, rh5); %Equal.sym(U32, xh, rh5, exh4) : Ob.OpTurn(Ma.Op.sub{}, U.U(1n+k1), _, 1, 0, rl5, rh5); %U321.succ.pred(k1) : Ob.OpTurn(Ma.Op.sub{}, U.U(1n+k1), rh5, 1, 0, _, rh5); Ob.plain.turn(Ma.Op.sub{}, U.U(1n+k1), rh5, 1, 0, U32.sub(U.U(1n+k1), 1), rh5, ({==}, {==}), +m5 => V.sub(U.U(1n+k1), rh5, 1, 0, m5)))
      (Ob.Src.x{}, (Ob.Src.k{1, 0}, (rl5, (rh5, (({==}, ({==}, ris3)), turn)))))
    case Nt.Prim.nat_pred{} 0n _: Unit{}
    case Nt.Prim.nat_div{} +k1 +k2:
      +ha5 = Ob.nat.fits.of(Re.Nums{ps, ls}, k1, xl, xh, irx)
      +hb3 = Ob.nat.fits.of(Re.Nums{ps, ls}, k2, yl, yh, iry)
      +exl6 = whole.lo(Re.Nums{ps, ls}, Nt.Wd.nat{k1}, xl, xh, irx)
      +exh5 = whole.hi(Re.Nums{ps, ls}, Nt.Wd.nat{k1}, xl, xh, irx)
      +eyl3 = whole.lo(Re.Nums{ps, ls}, Nt.Wd.nat{k2}, yl, yh, iry)
      +hf4 = Lm.fits.back(Nat.div(k1, k2), Dv.div.fits(32n, k1, k2, ha5))
      +rl6 = U.U(Nat.div(k1, k2))
      +rh6 = Wo.High(Wo.Kind.nat(), 16)
      +ris4 : Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat.if(Nt.Nat.fits(Nat.div(k1, k2)), Nat.div(k1, k2)), rl6, rh6) = (%Equal.sym(Bool, Nt.Nat.fits(Nat.div(k1, k2)), True{}, hf4) : Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat.if(_, Nat.div(k1, k2)), rl6, rh6); ((Ob.ok.nat(Nat.div(k1, k2), hf4), Unit{}), ({==}, {==})))
      turn : Ob.OpTurn(Ma.Op.div{}, xl, xh, yl, yh, rl6, rh6) = (%Equal.sym(U32, xl, U.U(k1), exl6) : Ob.OpTurn(Ma.Op.div{}, _, xh, yl, yh, rl6, rh6); %Equal.sym(U32, xh, rh6, exh5) : Ob.OpTurn(Ma.Op.div{}, U.U(k1), _, yl, yh, rl6, rh6); %Equal.sym(U32, yl, U.U(k2), eyl3) : Ob.OpTurn(Ma.Op.div{}, U.U(k1), rh6, _, yh, rl6, rh6); %Dv.u32.div(k1, k2, ha5, hb3) : Ob.OpTurn(Ma.Op.div{}, U.U(k1), rh6, U.U(k2), yh, _, rh6); Ob.plain.turn(Ma.Op.div{}, U.U(k1), rh6, U.U(k2), yh, U32.div(U.U(k1), U.U(k2)), rh6, ({==}, {==}), +m6 => R.div(U.U(k1), rh6, U.U(k2), yh, m6)))
      (Ob.Src.x{}, (Ob.Src.y{}, (rl6, (rh6, (({==}, ({==}, ris4)), turn)))))
    case Nt.Prim.nat_mod{} +k1 +k2:
      +ha6 = Ob.nat.fits.of(Re.Nums{ps, ls}, k1, xl, xh, irx)
      +hb4 = Ob.nat.fits.of(Re.Nums{ps, ls}, k2, yl, yh, iry)
      +exl7 = whole.lo(Re.Nums{ps, ls}, Nt.Wd.nat{k1}, xl, xh, irx)
      +exh6 = whole.hi(Re.Nums{ps, ls}, Nt.Wd.nat{k1}, xl, xh, irx)
      +eyl4 = whole.lo(Re.Nums{ps, ls}, Nt.Wd.nat{k2}, yl, yh, iry)
      +hf5 = Lm.fits.back(Nat.mod(k1, k2), Dv.mod.fits(32n, k1, k2, ha6))
      +rl7 = U.U(Nat.mod(k1, k2))
      +rh7 = Wo.High(Wo.Kind.nat(), 16)
      +ris5 : Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat.if(Nt.Nat.fits(Nat.mod(k1, k2)), Nat.mod(k1, k2)), rl7, rh7) = (%Equal.sym(Bool, Nt.Nat.fits(Nat.mod(k1, k2)), True{}, hf5) : Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat.if(_, Nat.mod(k1, k2)), rl7, rh7); ((Ob.ok.nat(Nat.mod(k1, k2), hf5), Unit{}), ({==}, {==})))
      turn : Ob.OpTurn(Ma.Op.mod{}, xl, xh, yl, yh, rl7, rh7) = (%Equal.sym(U32, xl, U.U(k1), exl7) : Ob.OpTurn(Ma.Op.mod{}, _, xh, yl, yh, rl7, rh7); %Equal.sym(U32, xh, rh7, exh6) : Ob.OpTurn(Ma.Op.mod{}, U.U(k1), _, yl, yh, rl7, rh7); %Equal.sym(U32, yl, U.U(k2), eyl4) : Ob.OpTurn(Ma.Op.mod{}, U.U(k1), rh7, _, yh, rl7, rh7); %Dv.u32.mod(k1, k2, ha6, hb4) : Ob.OpTurn(Ma.Op.mod{}, U.U(k1), rh7, U.U(k2), yh, _, rh7); Ob.plain.turn(Ma.Op.mod{}, U.U(k1), rh7, U.U(k2), yh, U32.mod(U.U(k1), U.U(k2)), rh7, ({==}, {==}), +m7 => R.mod(U.U(k1), rh7, U.U(k2), yh, m7)))
      (Ob.Src.x{}, (Ob.Src.y{}, (rl7, (rh7, (({==}, ({==}, ris5)), turn)))))
    case Nt.Prim.u32_add{} U32{+w1} U32{+w2}:
      u32.bin(ps, ls, Ma.Op.add{}, rx, ry, xl, xh, yl, yh, a, b, U32.add(a, b),
        irx,
        iry,
        Ob.plain.turn(Ma.Op.add{}, a, Wo.High(Wo.Kind.u32(), 16), b, yh, U32.add(a, b), Wo.High(Wo.Kind.u32(), 16), ({==}, {==}), +m => V.add(a, Wo.High(Wo.Kind.u32(), 16), b, yh, m)))
    case Nt.Prim.u32_sub{} U32{+w1} U32{+w2}:
      u32.bin(ps, ls, Ma.Op.sub{}, rx, ry, xl, xh, yl, yh, a, b, U32.sub(a, b),
        irx,
        iry,
        Ob.plain.turn(Ma.Op.sub{}, a, Wo.High(Wo.Kind.u32(), 16), b, yh, U32.sub(a, b), Wo.High(Wo.Kind.u32(), 16), ({==}, {==}), +m => V.sub(a, Wo.High(Wo.Kind.u32(), 16), b, yh, m)))
    case Nt.Prim.u32_mul{} U32{+w1} U32{+w2}:
      u32.bin(ps, ls, Ma.Op.mul{}, rx, ry, xl, xh, yl, yh, a, b, U32.mul(a, b),
        irx,
        iry,
        Ob.plain.turn(Ma.Op.mul{}, a, Wo.High(Wo.Kind.u32(), 16), b, yh, U32.mul(a, b), Wo.High(Wo.Kind.u32(), 16), ({==}, {==}), +m => V.mul(a, Wo.High(Wo.Kind.u32(), 16), b, yh, m)))
    case Nt.Prim.u32_div{} U32{+w1} U32{+w2}:
      u32.bin(ps, ls, Ma.Op.div{}, rx, ry, xl, xh, yl, yh, a, b, U32.div(a, b),
        irx,
        iry,
        Ob.plain.turn(Ma.Op.div{}, a, Wo.High(Wo.Kind.u32(), 16), b, yh, U32.div(a, b), Wo.High(Wo.Kind.u32(), 16), ({==}, {==}), +m => R.div(a, Wo.High(Wo.Kind.u32(), 16), b, yh, m)))
    case Nt.Prim.u32_mod{} U32{+w1} U32{+w2}:
      u32.bin(ps, ls, Ma.Op.mod{}, rx, ry, xl, xh, yl, yh, a, b, U32.mod(a, b),
        irx,
        iry,
        Ob.plain.turn(Ma.Op.mod{}, a, Wo.High(Wo.Kind.u32(), 16), b, yh, U32.mod(a, b), Wo.High(Wo.Kind.u32(), 16), ({==}, {==}), +m => R.mod(a, Wo.High(Wo.Kind.u32(), 16), b, yh, m)))
    case Nt.Prim.u32_and{} U32{+w1} U32{+w2}:
      u32.bin(ps, ls, Ma.Op.and{}, rx, ry, xl, xh, yl, yh, a, b, U32.and(a, b),
        irx,
        iry,
        Ob.plain.turn(Ma.Op.and{}, a, Wo.High(Wo.Kind.u32(), 16), b, yh, U32.and(a, b), Wo.High(Wo.Kind.u32(), 16), ({==}, {==}), +m => V.and(a, Wo.High(Wo.Kind.u32(), 16), b, yh, m)))
    case Nt.Prim.u32_or{} U32{+w1} U32{+w2}:
      u32.bin(ps, ls, Ma.Op.or{}, rx, ry, xl, xh, yl, yh, a, b, U32.or(a, b),
        irx,
        iry,
        Ob.plain.turn(Ma.Op.or{}, a, Wo.High(Wo.Kind.u32(), 16), b, yh, U32.or(a, b), Wo.High(Wo.Kind.u32(), 16), ({==}, {==}), +m => V.or(a, Wo.High(Wo.Kind.u32(), 16), b, yh, m)))
    case Nt.Prim.u32_xor{} U32{+w1} U32{+w2}:
      u32.bin(ps, ls, Ma.Op.xor{}, rx, ry, xl, xh, yl, yh, a, b, U32.xor(a, b),
        irx,
        iry,
        Ob.plain.turn(Ma.Op.xor{}, a, Wo.High(Wo.Kind.u32(), 16), b, yh, U32.xor(a, b), Wo.High(Wo.Kind.u32(), 16), ({==}, {==}), +m => V.xor(a, Wo.High(Wo.Kind.u32(), 16), b, yh, m)))
    case Nt.Prim.u32_not{} U32{+w1} _:
      u32.un_k(ps, ls, Ma.Op.xor{}, 4294967295, 0, rx, ry, xl, xh, yl, yh, a, U32.not(a),
        irx,
        (%Ob.xor.ones(a) : Ob.OpTurn(Ma.Op.xor{}, a, Wo.High(Wo.Kind.u32(), 16), 4294967295, 0, _, Wo.High(Wo.Kind.u32(), 16));
         Ob.plain.turn(Ma.Op.xor{}, a, Wo.High(Wo.Kind.u32(), 16), 4294967295, 0, U32.xor(a, 4294967295), Wo.High(Wo.Kind.u32(), 16), ({==}, {==}), +m => V.xor(a, Wo.High(Wo.Kind.u32(), 16), 4294967295, 0, m))))
    case Nt.Prim.u32_inc{} U32{+w1} _:
      u32.un_k(ps, ls, Ma.Op.add{}, 1, 0, rx, ry, xl, xh, yl, yh, a, U32.inc(a),
        irx,
        (%Ob.add.one(a) : Ob.OpTurn(Ma.Op.add{}, a, Wo.High(Wo.Kind.u32(), 16), 1, 0, _, Wo.High(Wo.Kind.u32(), 16));
         Ob.plain.turn(Ma.Op.add{}, a, Wo.High(Wo.Kind.u32(), 16), 1, 0, U32.add(a, 1), Wo.High(Wo.Kind.u32(), 16), ({==}, {==}), +m => V.add(a, Wo.High(Wo.Kind.u32(), 16), 1, 0, m))))
    case Nt.Prim.u32_shl{} U32{+w1} _:
      u32.un_k(ps, ls, Ma.Op.shl{}, 1, 0, rx, ry, xl, xh, yl, yh, a, U32.shl(a),
        irx,
        Ob.plain.turn(Ma.Op.shl{}, a, Wo.High(Wo.Kind.u32(), 16), 1, 0, U32.shl(a), Wo.High(Wo.Kind.u32(), 16), ({==}, {==}), +m => R.shl(a, Wo.High(Wo.Kind.u32(), 16), 1, 0, m)))
    case Nt.Prim.u32_shr{} U32{+w1} _:
      u32.un_k(ps, ls, Ma.Op.shr{}, 1, 0, rx, ry, xl, xh, yl, yh, a, U32.shr(a),
        irx,
        Ob.plain.turn(Ma.Op.shr{}, a, Wo.High(Wo.Kind.u32(), 16), 1, 0, U32.shr(a), Wo.High(Wo.Kind.u32(), 16), ({==}, {==}), +m => R.shr(a, Wo.High(Wo.Kind.u32(), 16), 1, 0, m)))
    case Nt.Prim.u32_shln{} U32{+w1} +k:
      p.u32_shln(ps, ls, rx, ry, xl, xh, yl, yh, a, k,
        irx,
        iry)
    case Nt.Prim.u32_shrn{} U32{+w1} +k:
      p.u32_shrn(ps, ls, rx, ry, xl, xh, yl, yh, a, k,
        irx,
        iry)
    case Nt.Prim.u32_to_nat{} U32{+w1} _:
      +irx1 = irx
      +exl = whole.lo(Re.Nums{ps, ls}, Nt.Wd.u32{w1}, xl, xh, irx1)
      +hf = Lm.fits.back(U32.to_nat(a), fits.to(32n, w1))
      +rh = Wo.High(Wo.Kind.nat(), 16)
      +ris : Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat.if(Nt.Nat.fits(U32.to_nat(a)), U32.to_nat(a)), xl, rh) =
        (%Equal.sym(Bool, Nt.Nat.fits(U32.to_nat(a)), True{}, hf) : Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat.if(_, U32.to_nat(a)), xl, rh);
         ((Ob.ok.nat(U32.to_nat(a), hf), Unit{}), (Equal.trans(U32, xl, a, U.U(U32.to_nat(a)), exl, Equal.sym(U32, U.U(U32.to_nat(a)), a, U321.back(a))), {==})))
      turn : Ob.OpTurn(Ma.Op.tag{}, xl, xh, 0, rh, xl, rh) =
        (%Ob.tag.const(xh, rh) : Ob.OpTurn(Ma.Op.tag{}, xl, xh, 0, rh, xl, _);
         Ob.plain.turn(Ma.Op.tag{}, xl, xh, 0, rh, xl, U32.add(U32.and(xh, 0), rh), ({==}, {==}), +m => V.tag(xl, xh, 0, rh, m)))
      (Ob.Src.x{}, (Ob.Src.k{0, rh}, (xl, (rh, (({==}, ({==}, ris)), turn)))))
    case Nt.Prim.u32_count{+c} U32{+w1} _:
      p.u32_count(ps, ls, c, rx, ry, xl, xh, yl, yh, a, irx)
    case Nt.Prim.u32_from_nat{} +k _:
      +irx1 = irx
      +exl = whole.lo(Re.Nums{ps, ls}, Nt.Wd.nat{k}, xl, xh, irx1)
      +rh = Wo.High(Wo.Kind.u32(), 16)
      +ris : Re.Is(Re.Nums{ps, ls}, Nt.Number.wd(Nt.Number.u32{U.U(k)}), xl, rh) =
        (%Equal.sym(Nt.Wd, Nt.Number.wd(Nt.Number.u32{U.U(k)}), Nt.Wd.u32{H.bits(U.U(k))}, u32.wd.eq(U.U(k))) : Re.Is(Re.Nums{ps, ls}, _, xl, rh);
         (({==}, Unit{}), (Equal.trans(U32, xl, U.U(k), U32{H.bits(U.U(k))}, exl, Equal.sym(U32, U32{H.bits(U.U(k))}, U.U(k), u32.bits.eq(U.U(k)))), {==})))
      turn : Ob.OpTurn(Ma.Op.tag{}, xl, xh, 0, rh, xl, rh) =
        (%Ob.tag.const(xh, rh) : Ob.OpTurn(Ma.Op.tag{}, xl, xh, 0, rh, xl, _);
         Ob.plain.turn(Ma.Op.tag{}, xl, xh, 0, rh, xl, U32.add(U32.and(xh, 0), rh), ({==}, {==}), +m => V.tag(xl, xh, 0, rh, m)))
      (Ob.Src.x{}, (Ob.Src.k{0, rh}, (xl, (rh, (({==}, ({==}, ris)), turn)))))
    case Nt.Prim.u32_fit{+m} U32{+w1} _:
      when(Nat.is_le(m, 32n), Nt.Number.word{m, Sd.Word.resize(32n, m, w1)}, Cd.Prim.calc(Nt.Prim.u32_fit{m}, rx, ry), ps, ls, rx, ry, xl, xh, yl, yh, +e =>
        +hm = e
        p.u32_fit(ps, ls, m, rx, ry, xl, xh, yl, yh, w1, hm, irx))
    case Nt.Prim.word_u32{+m} Nt.Bits{+k, +w1} _:
      when(Nat.is_eq(m, k), Nt.Number.u32{U32{Sd.Word.resize(k, 32n, w1)}}, Cd.Prim.calc(Nt.Prim.word_u32{m}, rx, ry), ps, ls, rx, ry, xl, xh, yl, yh, +e =>
        +irx1 = irx
        +exl = whole.lo(Re.Nums{ps, ls}, Nt.Wd.word{k, w1}, xl, xh, irx1)
        +rh = Wo.High(Wo.Kind.u32(), 16)
        +ris : Re.Is(Re.Nums{ps, ls}, Nt.Wd.u32{Sd.Word.resize(k, 32n, w1)}, xl, rh) =
          (({==}, Unit{}), (exl, {==}))
        turn : Ob.OpTurn(Ma.Op.tag{}, xl, xh, 0, rh, xl, rh) =
          (%Ob.tag.const(xh, rh) : Ob.OpTurn(Ma.Op.tag{}, xl, xh, 0, rh, xl, _);
           Ob.plain.turn(Ma.Op.tag{}, xl, xh, 0, rh, xl, U32.add(U32.and(xh, 0), rh), ({==}, {==}), +mb => V.tag(xl, xh, 0, rh, mb)))
        (Ob.Src.x{}, (Ob.Src.k{0, rh}, (xl, (rh, (({==}, ({==}, ris)), turn))))))
    case Nt.Prim.word_nat{+m} Nt.Bits{+k, +w1} _:
      when(Nat.is_eq(m, k), Nt.Number.nat{Word.to_nat(k, w1)}, Cd.Prim.calc(Nt.Prim.word_nat{m}, rx, ry), ps, ls, rx, ry, xl, xh, yl, yh, +e =>
        +irx1 = irx
        +hk = Ob.word.le.of(Re.Nums{ps, ls}, k, w1, xl, xh, irx1)
        +exl = whole.lo(Re.Nums{ps, ls}, Nt.Wd.word{k, w1}, xl, xh, irx1)
        +hf = Lm.fits.back(Word.to_nat(k, w1), (%K.le.sub(k, 32n, hk) : {N.fits(_, Word.to_nat(k, w1)) == True{} : Bool}; N.fits.more(k, Nat.sub(32n, k), Word.to_nat(k, w1), fits.to(k, w1))))
        +rh = Wo.High(Wo.Kind.nat(), 16)
        +ris : Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat.if(Nt.Nat.fits(Word.to_nat(k, w1)), Word.to_nat(k, w1)), xl, rh) =
          (%Equal.sym(Bool, Nt.Nat.fits(Word.to_nat(k, w1)), True{}, hf) : Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat.if(_, Word.to_nat(k, w1)), xl, rh);
           ((Ob.ok.nat(Word.to_nat(k, w1), hf), Unit{}), (Equal.trans(U32, xl, U32{Sd.Word.resize(k, 32n, w1)}, U.U(Word.to_nat(k, w1)), exl, (%Equal.sym(U32, U.U(Word.to_nat(k, w1)), U32{N.from(32n, Word.to_nat(k, w1))}, N.u32.from(Word.to_nat(k, w1))) : {U32{Sd.Word.resize(k, 32n, w1)} == _ : U32}; Equal.cong(Word(32n), U32, v2 => U32{v2}, Sd.Word.resize(k, 32n, w1), N.from(32n, Word.to_nat(k, w1)), (%K.le.sub(k, 32n, hk) : {Sd.Word.resize(k, _, w1) == N.from(_, Word.to_nat(k, w1)) : Word(_)}; Equal.trans(Word(Nat.add(k, Nat.sub(32n, k))), Sd.Word.resize(k, Nat.add(k, Nat.sub(32n, k)), w1), Sd.Word.pad(k, Nat.sub(32n, k), w1), N.from(Nat.add(k, Nat.sub(32n, k)), Word.to_nat(k, w1)), W.resize.pad(k, Nat.sub(32n, k), w1), (%Q.inc.to(k, w1) : {Sd.Word.pad(k, Nat.sub(32n, k), _) == N.from(Nat.add(k, Nat.sub(32n, k)), Word.to_nat(k, w1)) : Word(Nat.add(k, Nat.sub(32n, k)))}; N.pad(Word.to_nat(k, w1), k, Nat.sub(32n, k), fits.to(k, w1)))))))), {==})))
        turn : Ob.OpTurn(Ma.Op.tag{}, xl, xh, 0, rh, xl, rh) =
          (%Ob.tag.const(xh, rh) : Ob.OpTurn(Ma.Op.tag{}, xl, xh, 0, rh, xl, _);
           Ob.plain.turn(Ma.Op.tag{}, xl, xh, 0, rh, xl, U32.add(U32.and(xh, 0), rh), ({==}, {==}), +mb => V.tag(xl, xh, 0, rh, mb)))
        (Ob.Src.x{}, (Ob.Src.k{0, rh}, (xl, (rh, (({==}, ({==}, ris)), turn))))))
    case Nt.Prim.u32_word{} U32{+w1} _:
      +irx1 = irx
      +exl = whole.lo(Re.Nums{ps, ls}, Nt.Wd.u32{w1}, xl, xh, irx1)
      +rh = Wo.High(Wo.Kind.word(32n), 16)
      +ris : Re.Is(Re.Nums{ps, ls}, Nt.Wd.word{32n, w1}, xl, rh) =
        (({==}, Unit{}), (Equal.trans(U32, xl, a, U32{Sd.Word.resize(32n, 32n, w1)}, exl, Equal.cong(Word(32n), U32, v => U32{v}, w1, Sd.Word.resize(32n, 32n, w1), Equal.sym(Word(32n), Sd.Word.resize(32n, 32n, w1), w1, Ob.resize.same(32n, w1)))), {==}))
      turn : Ob.OpTurn(Ma.Op.tag{}, xl, xh, 0, rh, xl, rh) =
        (%Ob.tag.const(xh, rh) : Ob.OpTurn(Ma.Op.tag{}, xl, xh, 0, rh, xl, _);
         Ob.plain.turn(Ma.Op.tag{}, xl, xh, 0, rh, xl, U32.add(U32.and(xh, 0), rh), ({==}, {==}), +mb => V.tag(xl, xh, 0, rh, mb)))
      (Ob.Src.x{}, (Ob.Src.k{0, rh}, (xl, (rh, (({==}, ({==}, ris)), turn)))))
    case Nt.Prim.word_tail{+m} Nt.Bits{1n+(+k), WCon{+bt, +w1}} _:
      when(Nat.is_eq(m, k), Nt.Number.word{k, w1}, Cd.Prim.calc(Nt.Prim.word_tail{m}, rx, ry), ps, ls, rx, ry, xl, xh, yl, yh, +e =>
        +emk = nat.eq.is(m, k, e)
        +irx1 = irx
        +hk1 = Ob.word.le.of(Re.Nums{ps, ls}, 1n+k, WCon{bt, w1}, xl, xh, irx1)
        +hk = K.le.trans(k, 1n+k, 32n, K.le.succ(k, k, K.le.refl(k)), hk1)
        +exl = whole.lo(Re.Nums{ps, ls}, Nt.Wd.word{1n+k, WCon{bt, w1}}, xl, xh, irx1)
        +rl : U32 = U32{Sd.Word.resize(k, 32n, w1)}
        +rh = Wo.High(Wo.Kind.word(m), 16)
        +ris : Re.Is(Re.Nums{ps, ls}, Nt.Wd.word{k, w1}, rl, rh) =
          (%Equal.sym(Nat, m, k, emk) : Re.Is(Re.Nums{ps, ls}, Nt.Wd.word{k, w1}, rl, Wo.High(Wo.Kind.word(_), 16));
           ((Ob.ok.word(k, w1, hk), Unit{}), ({==}, {==})))
        turn : Ob.OpTurn(Ma.Op.half{}, xl, xh, 0, rh, rl, rh) =
          (%Equal.sym(U32, xl, U32{Sd.Word.resize(1n+k, 32n, WCon{bt, w1})}, exl) : Ob.OpTurn(Ma.Op.half{}, _, xh, 0, rh, rl, rh);
           %Equal.cong(Word(32n), U32, v => U32{v}, Word.shr(32n, Sd.Word.resize(1n+k, 32n, WCon{bt, w1})), Sd.Word.resize(k, 32n, w1), Ob.resize.shr1(k, bt, w1, hk1)) : Ob.OpTurn(Ma.Op.half{}, U32{Sd.Word.resize(1n+k, 32n, WCon{bt, w1})}, xh, 0, rh, _, rh);
           %Ob.tag.const(xh, rh) : Ob.OpTurn(Ma.Op.half{}, U32{Sd.Word.resize(1n+k, 32n, WCon{bt, w1})}, xh, 0, rh, O.Right(U32{Sd.Word.resize(1n+k, 32n, WCon{bt, w1})}, 1n), _);
           Ob.plain.turn(Ma.Op.half{}, U32{Sd.Word.resize(1n+k, 32n, WCon{bt, w1})}, xh, 0, rh, O.Right(U32{Sd.Word.resize(1n+k, 32n, WCon{bt, w1})}, 1n), U32.add(U32.and(xh, 0), rh), ({==}, {==}), +mb => V.half(U32{Sd.Word.resize(1n+k, 32n, WCon{bt, w1})}, xh, 0, rh, mb)))
        (Ob.Src.x{}, (Ob.Src.k{0, rh}, (rl, (rh, (({==}, ({==}, ris)), turn))))))
    case Nt.Prim.word_tail{_} Nt.Bits{0n, _} _: Unit{}
    case Nt.Prim.f32{+o} a0 b0: p.f32(F32.Flo.is_two(o), o, {==}, a0, b0, ps, ls, rx, ry, xl, xh, yl, yh, y, irx, iry)

def calc.get(-m: Maybe<&2, Nt.Wd>, -w: Nt.Wd, -c: Cd.Calc, +n: Re.Nums, +x: Cd.Ref, +y: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32, e: {m == Some{w} : Maybe<&2, Nt.Wd>}, d: Calc(c, n, x, y, xl, xh, yl, yh, m)) -> Ob.CalcOk(c, n, x, y, xl, xh, yl, yh, w):
  %e : Calc(c, n, x, y, xl, xh, yl, yh, _)
  d
