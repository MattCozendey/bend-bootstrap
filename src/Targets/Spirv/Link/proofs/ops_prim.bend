import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/f32.bend as F32
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../../Shared/proofs/limits.bend as Lm
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/counts.bend as Ct
import ../../Model/shared/memory.bend as Mm
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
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

# Pure word-level soundness for all 29 Nt.Prim operations
# =======================================================

# Generic Maybe / Nt.Wd.number decomposition
# ------------------------------------------

def bind.some(-A: Data, -B: Data, m: Maybe<&2, A>, f: A -> Maybe<&2, B>, +r: B,
  e: {Maybe.bind(&2, A, B, m, f) == Some{r} : Maybe<&2, B>}) ->
  Sigma<&2, &2, A, a => K.P2({m == Some{a} : Maybe<&2, A>}, {f(a) == Some{r} : Maybe<&2, B>})>:
  match m:
    case None{}:
      K.none.some(B, Sigma<&2, &2, A, a => K.P2({None{} == Some{a} : Maybe<&2, A>}, {f(a) == Some{r} : Maybe<&2, B>})>, r, e)
    case Some{+a}:
      (a, ({==}, e))

def map.some(-A: Data, -B: Data, f: A -> B, m: Maybe<&2, A>, +r: B,
  e: {Maybe.map(&2, A, B, f, m) == Some{r} : Maybe<&2, B>}) ->
  Sigma<&2, &2, A, a => K.P2({m == Some{a} : Maybe<&2, A>}, {f(a) == r : B})>:
  match m:
    case None{}:
      K.none.some(B, Sigma<&2, &2, A, a => K.P2({None{} == Some{a} : Maybe<&2, A>}, {f(a) == r : B})>, r, e)
    case Some{+a}:
      (a, ({==}, K.some.inj(B, f(a), r, e)))

def num.if.ok(ok: Bool, +x: Nt.Number, +r: Nt.Number, e: {Nt.Number.if(ok, x) == Some{r} : Maybe<&2, Nt.Number>}) ->
  K.P2({ok == True{} : Bool}, {x == r : Nt.Number}):
  match ok:
    case True{}:
      ({==}, K.some.inj(Nt.Number, x, r, e))
    case False{}:
      K.none.some(Nt.Number, K.P2({False{} == True{} : Bool}, {x == r : Nt.Number}), r, e)

def float.if.ok(ok: Bool, +w: Word(32n), +v: Word(32n), e: {Nt.Float.if(ok, w) == Some{v} : Maybe<&2, Word(32n)>}) ->
  K.P2({ok == True{} : Bool}, {w == v : Word(32n)}):
  match ok:
    case True{}:
      ({==}, K.some.inj(Word(32n), w, v, e))
    case False{}:
      K.none.some(Word(32n), K.P2({False{} == True{} : Bool}, {w == v : Word(32n)}), v, e)

# Reconstruct the Wd from Nt.Wd.number(w) == Some{a}
def NumWd(a: Nt.Number) -> Nt.Wd:
  match a:
    case Nt.Number.nat{k}:
      Nt.Wd.nat{k}
    case Nt.Number.u32{U32{w}}:
      Nt.Wd.u32{w}
    case Nt.Number.word{c, w}:
      Nt.Wd.word{c, w}

def wd.number.is(w: Nt.Wd, +a: Nt.Number, e: {Nt.Wd.number(w) == Some{a} : Maybe<&2, Nt.Number>}) -> {w == NumWd(a) : Nt.Wd}:
  match w:
    case Nt.Wd.nat{+k}:
      %K.some.inj(Nt.Number, Nt.Number.nat{k}, a, e) : {Nt.Wd.nat{k} == NumWd(_) : Nt.Wd}
      {==}
    case Nt.Wd.u32{+x}:
      %K.some.inj(Nt.Number, Nt.Number.u32{U32{x}}, a, e) : {Nt.Wd.u32{x} == NumWd(_) : Nt.Wd}
      {==}
    case Nt.Wd.word{+c, +x}:
      %K.some.inj(Nt.Number, Nt.Number.word{c, x}, a, e) : {Nt.Wd.word{c, x} == NumWd(_) : Nt.Wd}
      {==}
    case Nt.Wd.ptr{+t, +d, +p, +u}:
      K.none.some(Nt.Number, {Nt.Wd.ptr{t, d, p, u} == NumWd(a) : Nt.Wd}, a, e)
    case Nt.Wd.ctor{+k}:
      K.none.some(Nt.Number, {Nt.Wd.ctor{k} == NumWd(a) : Nt.Wd}, a, e)
    case Nt.Wd.odd{+k}:
      K.none.some(Nt.Number, {Nt.Wd.odd{k} == NumWd(a) : Nt.Wd}, a, e)
    case Nt.Wd.lab{+k}:
      K.none.some(Nt.Number, {Nt.Wd.lab{k} == NumWd(a) : Nt.Wd}, a, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Number, {Nt.Wd.rfl{} == NumWd(a) : Nt.Wd}, a, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Number, {Nt.Wd.opq{} == NumWd(a) : Nt.Wd}, a, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Number, {Nt.Wd.nil{} == NumWd(a) : Nt.Wd}, a, e)
    case Nt.Wd.fun{+f}:
      K.none.some(Nt.Number, {Nt.Wd.fun{f} == NumWd(a) : Nt.Wd}, a, e)
    case Nt.Wd.exp{+f}:
      K.none.some(Nt.Number, {Nt.Wd.exp{f} == NumWd(a) : Nt.Wd}, a, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Number, {Nt.Wd.none{} == NumWd(a) : Nt.Wd}, a, e)
    case Nt.Wd.hdr{+c, +f}:
      K.none.some(Nt.Number, {Nt.Wd.hdr{c, f} == NumWd(a) : Nt.Wd}, a, e)
    case Nt.Wd.fwd{+p}:
      K.none.some(Nt.Number, {Nt.Wd.fwd{p} == NumWd(a) : Nt.Wd}, a, e)
    case Nt.Wd.adr{+p}:
      K.none.some(Nt.Number, {Nt.Wd.adr{p} == NumWd(a) : Nt.Wd}, a, e)
    case Nt.Wd.num{+p}:
      K.none.some(Nt.Number, {Nt.Wd.num{p} == NumWd(a) : Nt.Wd}, a, e)
    case Nt.Wd.slot{+p, +c}:
      K.none.some(Nt.Number, {Nt.Wd.slot{p, c} == NumWd(a) : Nt.Wd}, a, e)
    case Nt.Wd.raw{+bs}:
      K.none.some(Nt.Number, {Nt.Wd.raw{bs} == NumWd(a) : Nt.Wd}, a, e)
    case Nt.Wd.flat{+ws, +p}:
      K.none.some(Nt.Number, {Nt.Wd.flat{ws, p} == NumWd(a) : Nt.Wd}, a, e)
    case Nt.Wd.arr{+p, +s, +k, +u}:
      K.none.some(Nt.Number, {Nt.Wd.arr{p, s, k, u} == NumWd(a) : Nt.Wd}, a, e)

# Clean destructuring of Re.Is for numeric words when n = Re.Nums{ps, ls}
def re.num(+n: Re.Nums, +w: Nt.Wd, +a: Nt.Number, +lo: U32, +hi: U32,
  +e: {Nt.Wd.number(w) == Some{a} : Maybe<&2, Nt.Number>}, r: Re.Is(n, w, lo, hi)) -> Re.Is(n, NumWd(a), lo, hi):
  %wd.number.is(w, a, e) : Re.Is(n, _, lo, hi)
  r

def fits.to(+k: Nat, +w: Word(k)) -> {N.fits(k, Word.to_nat(k, w)) == True{} : Bool}:
  N.eq.fits(k, Word.to_nat(k, w), Equal.cong(Word(k), Nat, v => Word.to_nat(k, v), N.from(k, Word.to_nat(k, w)), w, Q.inc.to(k, w)))

def u32.fits.to(u: U32) -> {N.fits(32n, U32.to_nat(u)) == True{} : Bool}:
  match u:
    case U32{+w}:
      fits.to(32n, w)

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

def not.not(b: Bool) -> {Bool.not(Bool.not(b)) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def nat_add.ok(+a: Nat, +b: Nat, +ha: {N.fits(32n, a) == True{} : Bool}, +hb: {N.fits(32n, b) == True{} : Bool}) ->
  {U32.is_ge(U32.add(U.U(a), U.U(b)), U.U(a)) == Nt.Nat.fits(Nat.add(a, b)) : Bool}:
  %U32.add_comm(U.U(b), U.U(a)) : {U32.is_ge(_, U.U(a)) == Nt.Nat.fits(Nat.add(a, b)) : Bool}
  %Equal.sym(Bool, U32.is_ge(U32.add(U.U(b), U.U(a)), U.U(a)), Bool.not(H.carry(U.U(b), U.U(a))), U.over(U.U(b), U.U(a))) : {_ == Nt.Nat.fits(Nat.add(a, b)) : Bool}
  %Equal.sym(Bool, H.carry(U.U(b), U.U(a)), Bool.not(N.fits(32n, Nat.add(b, a))), U.carry(b, a, hb, ha)) : {Bool.not(_) == Nt.Nat.fits(Nat.add(a, b)) : Bool}
  %K.add.comm(a, b) : {Bool.not(Bool.not(N.fits(32n, _))) == Nt.Nat.fits(Nat.add(a, b)) : Bool}
  Equal.trans(Bool, Bool.not(Bool.not(N.fits(32n, Nat.add(a, b)))), N.fits(32n, Nat.add(a, b)), Nt.Nat.fits(Nat.add(a, b)),
    not.not(N.fits(32n, Nat.add(a, b))),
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

def nat_sub.ge(+a: Nat, +b: Nat, +ha: {N.fits(32n, a) == True{} : Bool}, +hb: {N.fits(32n, b) == True{} : Bool}) ->
  {U32.is_ge(U.U(a), U.U(b)) == Nat.is_le(b, a) : Bool}:
  Equal.trans(Bool, U32.is_ge(U.U(a), U.U(b)), Cmp.is_ge(Nat.cmp(a, b)), Nat.is_le(b, a),
    Equal.cong(Cmp, Bool, c => Cmp.is_ge(c), U32.cmp(U.U(a), U.U(b)), Nat.cmp(a, b), U.cmp(a, b, ha, hb)),
    Dv.ge.le(a, b))

def nat_sub.val(c: Bool, +a: Nat, +b: Nat, ec: {Nat.is_le(b, a) == c : Bool}) ->
  {Me.Pick(Me.Bit(c), U32.sub(U.U(a), U.U(b)), 0) == U.U(Nat.sub(a, b)) : U32}:
  match c:
    case True{}:
      U.sub(a, b, ec)
    case False{}:
      Equal.sym(U32, U.U(Nat.sub(a, b)), 0, Equal.cong(Nat, U32, k => U.U(k), Nat.sub(a, b), 0n, nat_sub.none(a, b, ec)))

def nat_sub.fits.if(c: Bool, +a: Nat, +b: Nat, ec: {Nat.is_le(b, a) == c : Bool}, ha: {N.fits(32n, a) == True{} : Bool}) ->
  {N.fits(32n, Nat.sub(a, b)) == True{} : Bool}:
  match c:
    case True{}:
      N.fits.part(b, 32n, Nat.sub(a, b), (%Equal.sym(Nat, Nat.add(b, Nat.sub(a, b)), a, K.le.sub(b, a, ec)) : {N.fits(32n, _) == True{} : Bool}; ha))
    case False{}:
      %Equal.sym(Nat, Nat.sub(a, b), 0n, nat_sub.none(a, b, ec)) : {N.fits(32n, _) == True{} : Bool}
      {==}

def nat_sub.fits(+a: Nat, +b: Nat, ha: {N.fits(32n, a) == True{} : Bool}) -> {Nt.Nat.fits(Nat.sub(a, b)) == True{} : Bool}:
  Lm.fits.back(Nat.sub(a, b), nat_sub.fits.if(Nat.is_le(b, a), a, b, {==}, ha))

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

def or.one.bit(c: Bool) -> {U32.or(1, Me.Bit(c)) == 1 : U32}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def or.zero.bit(c: Bool) -> {U32.or(0, Me.Bit(c)) == Me.Bit(c) : U32}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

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

def u32.eq.refl(u: U32) -> {U32.is_eq(u, u) == True{} : Bool}:
  match u:
    case U32{+w}:
      Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(32n, w, w), EQ{}, word.cmp.refl(32n, w))

def one.nz(+u: U32, h: {U32.is_zero(u) == False{} : Bool}) -> {Mw.One(u) == u : U32}:
  %Equal.sym(Bool, U32.is_eq(u, 0), False{}, h) : {Bool.pick(U32, Bool.not(_), u, 1) == u : U32}
  {==}

def div.mul.cancel(+p: Nat, +b: Nat) -> {Nat.div(Nat.mul(1n+p, b), 1n+p) == b : Nat}:
  %Equal.sym(Nat, Nat.mul(1n+p, b), Nat.mul(b, 1n+p), mul.comm(1n+p, b)) : {Nat.div(_, 1n+p) == b : Nat}
  K.p2.fst({Nat.div(Nat.mul(b, 1n+p), 1n+p) == b : Nat}, {Nat.mod(Nat.mul(b, 1n+p), 1n+p) == 0n : Nat},
    Dv.divmod.of(Nat.mul(b, 1n+p), b, p, 0n, (Equal.sym(Nat, Nat.add(Nat.mul(b, 1n+p), 0n), Nat.mul(b, 1n+p), K.add.zero(Nat.mul(b, 1n+p))), K.le.of_zero(p))))

def mul.overflow.no(+p: Nat, +b: Nat, +m: Nat,
  +hb: {N.fits(32n, b) == True{} : Bool},
  +hm: {N.fits(32n, m) == True{} : Bool},
  +hnf: {N.fits(32n, Nat.mul(1n+p, b)) == False{} : Bool},
  d: Bool,
  ed: {U32.is_eq(U.U(Nat.div(m, 1n+p)), U.U(b)) == d : Bool}) -> {d == False{} : Bool}:
  match d:
    case False{}:
      {==}
    case True{}:
      +eq_u = U321.u32.eq(U.U(Nat.div(m, 1n+p)), U.U(b), ed)
      +hq = Equal.trans(Nat, Nat.div(m, 1n+p), U32.to_nat(U.U(Nat.div(m, 1n+p))), b,
        Equal.sym(Nat, U32.to_nat(U.U(Nat.div(m, 1n+p))), Nat.div(m, 1n+p), U321.to.from(Nat.div(m, 1n+p), Dv.div.fits(32n, m, 1n+p, hm))),
        Equal.trans(Nat, U32.to_nat(U.U(Nat.div(m, 1n+p))), U32.to_nat(U.U(b)), b,
          Equal.cong(U32, Nat, u => U32.to_nat(u), U.U(Nat.div(m, 1n+p)), U.U(b), eq_u),
          U321.to.from(b, hb)))
      +em = K.p2.fst({m == Nat.add(Nat.mul(Nat.div(m, 1n+p), 1n+p), Nat.mod(m, 1n+p)) : Nat}, {Nat.is_le(Nat.mod(m, 1n+p), p) == True{} : Bool}, Dv.divmod.is(m, p))
      +hle : {Nat.is_le(Nat.mul(1n+p, b), m) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.mul(1n+p, b), Nat.mul(b, 1n+p), mul.comm(1n+p, b)) : {Nat.is_le(_, m) == True{} : Bool};
         %Equal.sym(Nat, m, Nat.add(Nat.mul(Nat.div(m, 1n+p), 1n+p), Nat.mod(m, 1n+p)), em) : {Nat.is_le(Nat.mul(b, 1n+p), _) == True{} : Bool};
         %Equal.sym(Nat, Nat.div(m, 1n+p), b, hq) : {Nat.is_le(Nat.mul(b, 1n+p), Nat.add(Nat.mul(_, 1n+p), Nat.mod(m, 1n+p))) == True{} : Bool};
         K.le.add(Nat.mul(b, 1n+p), Nat.mod(m, 1n+p)))
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, N.fits(32n, Nat.mul(1n+p, b)), False{},
        Equal.sym(Bool, N.fits(32n, Nat.mul(1n+p, b)), True{}, N.fits.le(32n, Nat.mul(1n+p, b), m, hle, hm)), hnf))

def nat_mul.ok.pos(+p: Nat, +b: Nat,
  +ha: {N.fits(32n, 1n+p) == True{} : Bool},
  +hb: {N.fits(32n, b) == True{} : Bool},
  f: Bool,
  ef: {N.fits(32n, Nat.mul(1n+p, b)) == f : Bool}) ->
  {U32.is_eq(U32.div(U32.mul(U.U(1n+p), U.U(b)), U.U(1n+p)), U.U(b)) == f : Bool}:
  match f:
    case True{}:
      %Equal.sym(U32, U32.mul(U.U(1n+p), U.U(b)), U.U(Nat.mul(1n+p, b)), u32.mul.nat(1n+p, b, ha)) :
        {U32.is_eq(U32.div(_, U.U(1n+p)), U.U(b)) == True{} : Bool}
      %Equal.sym(U32, U32.div(U.U(Nat.mul(1n+p, b)), U.U(1n+p)), U.U(Nat.div(Nat.mul(1n+p, b), 1n+p)), Dv.u32.div(Nat.mul(1n+p, b), 1n+p, ef, ha)) :
        {U32.is_eq(_, U.U(b)) == True{} : Bool}
      %Equal.sym(Nat, Nat.div(Nat.mul(1n+p, b), 1n+p), b, div.mul.cancel(p, b)) : {U32.is_eq(U.U(_), U.U(b)) == True{} : Bool}
      u32.eq.refl(U.U(b))
    case False{}:
      +u = U32.mul(U.U(1n+p), U.U(b))
      +m = U32.to_nat(u)
      +hm = u32.fits.to(u)
      %U321.back(u) : {U32.is_eq(U32.div(_, U.U(1n+p)), U.U(b)) == False{} : Bool}
      %Equal.sym(U32, U32.div(U.U(m), U.U(1n+p)), U.U(Nat.div(m, 1n+p)), Dv.u32.div(m, 1n+p, hm, ha)) :
        {U32.is_eq(_, U.U(b)) == False{} : Bool}
      mul.overflow.no(p, b, m, hb, hm, ef, U32.is_eq(U.U(Nat.div(m, 1n+p)), U.U(b)), {==})

def nat_mul.ok(a: Nat, +b: Nat, +ha: {N.fits(32n, a) == True{} : Bool}, +hb: {N.fits(32n, b) == True{} : Bool}) ->
  {U32.or(Me.Bit(U32.is_eq(U.U(a), 0)), Me.Bit(U32.is_eq(U32.div(U32.mul(U.U(a), U.U(b)), Mw.One(U.U(a))), U.U(b)))) == Me.Bit(Nt.Nat.fits(Nat.mul(a, b))) : U32}:
  match a:
    case 0n:
      or.one.bit(U32.is_eq(U32.div(U32.mul(0, U.U(b)), Mw.One(0)), U.U(b)))
    case 1n++p:
      +hnz = U321.succ.zero(p, ha)
      %Equal.sym(Bool, U32.is_eq(U.U(1n+p), 0), False{}, hnz) :
        {U32.or(Me.Bit(_), Me.Bit(U32.is_eq(U32.div(U32.mul(U.U(1n+p), U.U(b)), Mw.One(U.U(1n+p))), U.U(b)))) == Me.Bit(Nt.Nat.fits(Nat.mul(1n+p, b))) : U32}
      %Equal.sym(U32, Mw.One(U.U(1n+p)), U.U(1n+p), one.nz(U.U(1n+p), hnz)) :
        {U32.or(0, Me.Bit(U32.is_eq(U32.div(U32.mul(U.U(1n+p), U.U(b)), _), U.U(b)))) == Me.Bit(Nt.Nat.fits(Nat.mul(1n+p, b))) : U32}
      %Equal.sym(U32, U32.or(0, Me.Bit(U32.is_eq(U32.div(U32.mul(U.U(1n+p), U.U(b)), U.U(1n+p)), U.U(b)))), Me.Bit(U32.is_eq(U32.div(U32.mul(U.U(1n+p), U.U(b)), U.U(1n+p)), U.U(b))),
        or.zero.bit(U32.is_eq(U32.div(U32.mul(U.U(1n+p), U.U(b)), U.U(1n+p)), U.U(b)))) : {_ == Me.Bit(Nt.Nat.fits(Nat.mul(1n+p, b))) : U32}
      Equal.cong(Bool, U32, c => Me.Bit(c), U32.is_eq(U32.div(U32.mul(U.U(1n+p), U.U(b)), U.U(1n+p)), U.U(b)), Nt.Nat.fits(Nat.mul(1n+p, b)),
        Equal.trans(Bool, U32.is_eq(U32.div(U32.mul(U.U(1n+p), U.U(b)), U.U(1n+p)), U.U(b)), N.fits(32n, Nat.mul(1n+p, b)), Nt.Nat.fits(Nat.mul(1n+p, b)),
          nat_mul.ok.pos(p, b, ha, hb, N.fits(32n, Nat.mul(1n+p, b)), {==}),
          Equal.sym(Bool, Nt.Nat.fits(Nat.mul(1n+p, b)), N.fits(32n, Nat.mul(1n+p, b)), fits.iff(Nat.mul(1n+p, b)))))

# Shift helpers
def shln.val(c: Bool, +a: U32, +k: Nat, +hk: {N.fits(32n, k) == True{} : Bool}, +ec: {Nat.is_lt(k, 32n) == c : Bool}) ->
  {Me.Pick(Me.Bit(U32.is_lt(U.U(k), 32)), O.Left(a, Mw.Bits(U.U(k))), 0) == U32.shln(a, k) : U32}:
  match c:
    case True{}:
      %Equal.sym(Bool, U32.is_lt(U.U(k), 32), Nat.is_lt(k, 32n), U321.lt.nat(k, 32n, hk, {==})) :
        {Me.Pick(Me.Bit(_), O.Left(a, Mw.Bits(U.U(k))), 0) == U32.shln(a, k) : U32}
      %Equal.sym(Bool, Nat.is_lt(k, 32n), True{}, ec) : {Me.Pick(Me.Bit(_), O.Left(a, Mw.Bits(U.U(k))), 0) == U32.shln(a, k) : U32}
      %Equal.sym(Nat, Mw.Bits(U.U(k)), k, Ob.bits.lt32(k, ec)) : {O.Left(a, _) == U32.shln(a, k) : U32}
      Ob.left.shln(k, a)
    case False{}:
      %Equal.sym(Bool, U32.is_lt(U.U(k), 32), Nat.is_lt(k, 32n), U321.lt.nat(k, 32n, hk, {==})) :
        {Me.Pick(Me.Bit(_), O.Left(a, Mw.Bits(U.U(k))), 0) == U32.shln(a, k) : U32}
      %Equal.sym(Bool, Nat.is_lt(k, 32n), False{}, ec) : {Me.Pick(Me.Bit(_), O.Left(a, Mw.Bits(U.U(k))), 0) == U32.shln(a, k) : U32}
      Equal.sym(U32, U32.shln(a, k), 0, Ob.shl.zero(k, a, ec))

def shrn.val(c: Bool, +a: U32, +k: Nat, +hk: {N.fits(32n, k) == True{} : Bool}, +ec: {Nat.is_lt(k, 32n) == c : Bool}) ->
  {Me.Pick(Me.Bit(U32.is_lt(U.U(k), 32)), O.Right(a, Mw.Bits(U.U(k))), 0) == U32.shrn(a, k) : U32}:
  match c:
    case True{}:
      %Equal.sym(Bool, U32.is_lt(U.U(k), 32), Nat.is_lt(k, 32n), U321.lt.nat(k, 32n, hk, {==})) :
        {Me.Pick(Me.Bit(_), O.Right(a, Mw.Bits(U.U(k))), 0) == U32.shrn(a, k) : U32}
      %Equal.sym(Bool, Nat.is_lt(k, 32n), True{}, ec) : {Me.Pick(Me.Bit(_), O.Right(a, Mw.Bits(U.U(k))), 0) == U32.shrn(a, k) : U32}
      %Equal.sym(Nat, Mw.Bits(U.U(k)), k, Ob.bits.lt32(k, ec)) : {O.Right(a, _) == U32.shrn(a, k) : U32}
      Ob.right.shrn(k, a)
    case False{}:
      %Equal.sym(Bool, U32.is_lt(U.U(k), 32), Nat.is_lt(k, 32n), U321.lt.nat(k, 32n, hk, {==})) :
        {Me.Pick(Me.Bit(_), O.Right(a, Mw.Bits(U.U(k))), 0) == U32.shrn(a, k) : U32}
      %Equal.sym(Bool, Nat.is_lt(k, 32n), False{}, ec) : {Me.Pick(Me.Bit(_), O.Right(a, Mw.Bits(U.U(k))), 0) == U32.shrn(a, k) : U32}
      Equal.sym(U32, U32.shrn(a, k), 0, Ob.shr.zero(k, a, ec))

# Word helpers
def fill.ones(n: Nat) -> {Sd.Word.fill(n, True{}) == W.ones(n) : Word(n)}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      W.con.eq(p, True{}, Sd.Word.fill(p, True{}), W.ones(p), fill.ones(p))

def word.nat.fits(+k: Nat, +w: Word(k), hk: {Nat.is_le(k, 32n) == True{} : Bool}) -> {N.fits(32n, Word.to_nat(k, w)) == True{} : Bool}:
  %K.le.sub(k, 32n, hk) : {N.fits(_, Word.to_nat(k, w)) == True{} : Bool}
  N.fits.more(k, Nat.sub(32n, k), Word.to_nat(k, w), fits.to(k, w))

def word.nat.resize.of(+k: Nat, +q: Nat, +w: Word(k)) ->
  {Sd.Word.resize(k, Nat.add(k, q), w) == N.from(Nat.add(k, q), Word.to_nat(k, w)) : Word(Nat.add(k, q))}:
  Equal.trans(Word(Nat.add(k, q)), Sd.Word.resize(k, Nat.add(k, q), w), Sd.Word.pad(k, q, w), N.from(Nat.add(k, q), Word.to_nat(k, w)),
    W.resize.pad(k, q, w),
    (%Q.inc.to(k, w) : {Sd.Word.pad(k, q, _) == N.from(Nat.add(k, q), Word.to_nat(k, w)) : Word(Nat.add(k, q))};
     N.pad(Word.to_nat(k, w), k, q, fits.to(k, w))))

def word.nat.resize(+k: Nat, +w: Word(k), hk: {Nat.is_le(k, 32n) == True{} : Bool}) ->
  {U32{Sd.Word.resize(k, 32n, w)} == U.U(Word.to_nat(k, w)) : U32}:
  %Equal.sym(U32, U.U(Word.to_nat(k, w)), U32{N.from(32n, Word.to_nat(k, w))}, N.u32.from(Word.to_nat(k, w))) : {U32{Sd.Word.resize(k, 32n, w)} == _ : U32}
  Equal.cong(Word(32n), U32, v => U32{v}, Sd.Word.resize(k, 32n, w), N.from(32n, Word.to_nat(k, w)),
    (%K.le.sub(k, 32n, hk) : {Sd.Word.resize(k, _, w) == N.from(_, Word.to_nat(k, w)) : Word(_)};
     word.nat.resize.of(k, Nat.sub(32n, k), w)))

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

def num.float.aux(+c: Nat, +w: Word(32n), ec: {c == 32n : Nat}) ->
  @+v0: Word(c) -> {Sd.Word.resize(c, 32n, v0) == w : Word(32n)} -> {Nt.Number.word{c, v0} == Nt.Number.word{32n, w} : Nt.Number}:
  %Equal.sym(Nat, c, 32n, ec) : @+v0: Word(_) -> {Sd.Word.resize(_, 32n, v0) == w : Word(32n)} -> {Nt.Number.word{_, v0} == Nt.Number.word{32n, w} : Nt.Number}
  +v0 => +ev0 =>
    Equal.cong(Word(32n), Nt.Number, u => Nt.Number.word{32n, u}, v0, w,
      Equal.trans(Word(32n), v0, Sd.Word.resize(32n, 32n, v0), w, Equal.sym(Word(32n), Sd.Word.resize(32n, 32n, v0), v0, Ob.resize.same(32n, v0)), ev0))

def num.float.is(a: Nt.Number, +w: Word(32n), e: {Nt.Number.float(a) == Some{w} : Maybe<&2, Word(32n)>}) ->
  {a == Nt.Number.word{32n, w} : Nt.Number}:
  match a:
    case Nt.Number.nat{+k}:
      K.none.some(Word(32n), {Nt.Number.nat{k} == Nt.Number.word{32n, w} : Nt.Number}, w, e)
    case Nt.Number.u32{+u}:
      K.none.some(Word(32n), {Nt.Number.u32{u} == Nt.Number.word{32n, w} : Nt.Number}, w, e)
    case Nt.Number.word{+c, +v}:
      +p = float.if.ok(Nat.is_eq(c, 32n), Sd.Word.resize(c, 32n, v), w, e)
      +ec = nat.eq.is(c, 32n, K.p2.fst({Nat.is_eq(c, 32n) == True{} : Bool}, {Sd.Word.resize(c, 32n, v) == w : Word(32n)}, p))
      +ev = K.p2.snd({Nat.is_eq(c, 32n) == True{} : Bool}, {Sd.Word.resize(c, 32n, v) == w : Word(32n)}, p)
      num.float.aux(c, w, ec)(v)(ev)

# Per-primitive soundness proofs
# ------------------------------

def p.nat_add(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, +b: Nat,
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat{a}, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat{b}, yl, yh)) ->
  Ob.CalcOk(Cd.Prim.calc(Nt.Prim.nat_add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Wd.nat.if(Nt.Nat.fits(Nat.add(a, b)), Nat.add(a, b))):
  +ha = Ob.nat.fits.of(Re.Nums{ps, ls}, a, xl, xh, irx)
  +hb = Ob.nat.fits.of(Re.Nums{ps, ls}, b, yl, yh, iry)
  +exl = whole.lo(Re.Nums{ps, ls}, Nt.Wd.nat{a}, xl, xh, irx)
  +exh = whole.hi(Re.Nums{ps, ls}, Nt.Wd.nat{a}, xl, xh, irx)
  +eyl = whole.lo(Re.Nums{ps, ls}, Nt.Wd.nat{b}, yl, yh, iry)
  +ok = Nt.Nat.fits(Nat.add(a, b))
  +rl = Me.Pick(Me.Bit(ok), U.U(Nat.add(a, b)), 4294967295)
  +rh = Me.Pick(Me.Bit(ok), Wo.High(Wo.Kind.nat(), 16), 4294967295)
  turn : Ob.OpTurn(Ma.Op.nat_add{}, xl, xh, yl, yh, rl, rh) =
    (%Equal.sym(U32, xl, U.U(a), exl) : Ob.OpTurn(Ma.Op.nat_add{}, _, xh, yl, yh, rl, rh);
     %Equal.sym(U32, xh, Wo.High(Wo.Kind.nat(), 16), exh) : Ob.OpTurn(Ma.Op.nat_add{}, U.U(a), _, yl, yh, rl, rh);
     %Equal.sym(U32, yl, U.U(b), eyl) : Ob.OpTurn(Ma.Op.nat_add{}, U.U(a), Wo.High(Wo.Kind.nat(), 16), _, yh, rl, rh);
     %nat_add.ok(a, b, ha, hb) : Ob.OpTurn(Ma.Op.nat_add{}, U.U(a), Wo.High(Wo.Kind.nat(), 16), U.U(b), yh, Me.Pick(Me.Bit(_), U.U(Nat.add(a, b)), 4294967295), Me.Pick(Me.Bit(_), Wo.High(Wo.Kind.nat(), 16), 4294967295));
     %U.add(a, b) : Ob.OpTurn(Ma.Op.nat_add{}, U.U(a), Wo.High(Wo.Kind.nat(), 16), U.U(b), yh, Me.Pick(Me.Bit(U32.is_ge(U32.add(U.U(a), U.U(b)), U.U(a))), _, 4294967295), Me.Pick(Me.Bit(U32.is_ge(U32.add(U.U(a), U.U(b)), U.U(a))), Wo.High(Wo.Kind.nat(), 16), 4294967295));
     Ob.plain.turn(Ma.Op.nat_add{}, U.U(a), Wo.High(Wo.Kind.nat(), 16), U.U(b), yh,
       Me.Pick(Me.Bit(U32.is_ge(U32.add(U.U(a), U.U(b)), U.U(a))), U32.add(U.U(a), U.U(b)), 4294967295),
       Me.Pick(Me.Bit(U32.is_ge(U32.add(U.U(a), U.U(b)), U.U(a))), Wo.High(Wo.Kind.nat(), 16), 4294967295),
       ({==}, {==}), +m => R.nat_add(U.U(a), Wo.High(Wo.Kind.nat(), 16), U.U(b), yh, m)))
  (Ob.Src.x{}, (Ob.Src.y{}, (rl, (rh, (({==}, ({==}, nat.if.is(ps, ls, ok, Nat.add(a, b), {==}))), turn)))))

def p.nat_sub(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, +b: Nat,
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat{a}, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat{b}, yl, yh)) ->
  Ob.CalcOk(Cd.Prim.calc(Nt.Prim.nat_sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Wd.nat.if(Nt.Nat.fits(Nat.sub(a, b)), Nat.sub(a, b))):
  +ha = Ob.nat.fits.of(Re.Nums{ps, ls}, a, xl, xh, irx)
  +hb = Ob.nat.fits.of(Re.Nums{ps, ls}, b, yl, yh, iry)
  +exl = whole.lo(Re.Nums{ps, ls}, Nt.Wd.nat{a}, xl, xh, irx)
  +exh = whole.hi(Re.Nums{ps, ls}, Nt.Wd.nat{a}, xl, xh, irx)
  +eyl = whole.lo(Re.Nums{ps, ls}, Nt.Wd.nat{b}, yl, yh, iry)
  +hf = nat_sub.fits(a, b, ha)
  +rl = U.U(Nat.sub(a, b))
  +rh = Wo.High(Wo.Kind.nat(), 16)
  +ris : Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat.if(Nt.Nat.fits(Nat.sub(a, b)), Nat.sub(a, b)), rl, rh) =
    (%Equal.sym(Bool, Nt.Nat.fits(Nat.sub(a, b)), True{}, hf) : Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat.if(_, Nat.sub(a, b)), rl, rh);
     ((Ob.ok.nat(Nat.sub(a, b), hf), Unit{}), ({==}, {==})))
  turn : Ob.OpTurn(Ma.Op.nat_sub{}, xl, xh, yl, yh, rl, rh) =
    (%Equal.sym(U32, xl, U.U(a), exl) : Ob.OpTurn(Ma.Op.nat_sub{}, _, xh, yl, yh, rl, rh);
     %Equal.sym(U32, xh, rh, exh) : Ob.OpTurn(Ma.Op.nat_sub{}, U.U(a), _, yl, yh, rl, rh);
     %Equal.sym(U32, yl, U.U(b), eyl) : Ob.OpTurn(Ma.Op.nat_sub{}, U.U(a), rh, _, yh, rl, rh);
     %nat_sub.val(Nat.is_le(b, a), a, b, {==}) : Ob.OpTurn(Ma.Op.nat_sub{}, U.U(a), rh, U.U(b), yh, _, rh);
     %nat_sub.ge(a, b, ha, hb) : Ob.OpTurn(Ma.Op.nat_sub{}, U.U(a), rh, U.U(b), yh, Me.Pick(Me.Bit(_), U32.sub(U.U(a), U.U(b)), 0), rh);
     Ob.plain.turn(Ma.Op.nat_sub{}, U.U(a), rh, U.U(b), yh, Me.Pick(Me.Bit(U32.is_ge(U.U(a), U.U(b))), U32.sub(U.U(a), U.U(b)), 0), rh,
       ({==}, {==}), +m => R.nat_sub(U.U(a), rh, U.U(b), yh, m)))
  (Ob.Src.x{}, (Ob.Src.y{}, (rl, (rh, (({==}, ({==}, ris)), turn)))))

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
     %nat_mul.ok(a, b, ha, hb) : Ob.OpTurn(Ma.Op.nat_mul{}, U.U(a), Wo.High(Wo.Kind.nat(), 16), U.U(b), yh, Me.Pick(_, U.U(Nat.mul(a, b)), 4294967295), Me.Pick(_, Wo.High(Wo.Kind.nat(), 16), 4294967295));
     %u32.mul.nat(a, b, ha) : Ob.OpTurn(Ma.Op.nat_mul{}, U.U(a), Wo.High(Wo.Kind.nat(), 16), U.U(b), yh, Me.Pick(U32.or(Me.Bit(U32.is_eq(U.U(a), 0)), Me.Bit(U32.is_eq(U32.div(U32.mul(U.U(a), U.U(b)), Mw.One(U.U(a))), U.U(b)))), _, 4294967295), Me.Pick(U32.or(Me.Bit(U32.is_eq(U.U(a), 0)), Me.Bit(U32.is_eq(U32.div(U32.mul(U.U(a), U.U(b)), Mw.One(U.U(a))), U.U(b)))), Wo.High(Wo.Kind.nat(), 16), 4294967295));
     Ob.plain.turn(Ma.Op.nat_mul{}, U.U(a), Wo.High(Wo.Kind.nat(), 16), U.U(b), yh,
       Me.Pick(U32.or(Me.Bit(U32.is_eq(U.U(a), 0)), Me.Bit(U32.is_eq(U32.div(U32.mul(U.U(a), U.U(b)), Mw.One(U.U(a))), U.U(b)))), U32.mul(U.U(a), U.U(b)), 4294967295),
       Me.Pick(U32.or(Me.Bit(U32.is_eq(U.U(a), 0)), Me.Bit(U32.is_eq(U32.div(U32.mul(U.U(a), U.U(b)), Mw.One(U.U(a))), U.U(b)))), Wo.High(Wo.Kind.nat(), 16), 4294967295),
       ({==}, {==}), +m => R.nat_mul(U.U(a), Wo.High(Wo.Kind.nat(), 16), U.U(b), yh, m)))
  (Ob.Src.x{}, (Ob.Src.y{}, (rl, (rh, (({==}, ({==}, nat.if.is(ps, ls, ok, Nat.mul(a, b), {==}))), turn)))))

def p.nat_double(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat{a}, xl, xh)) ->
  Ob.CalcOk(Cd.Prim.calc(Nt.Prim.nat_double{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Wd.nat.if(Nt.Nat.fits(Nat.double(a)), Nat.double(a))):
  +ha = Ob.nat.fits.of(Re.Nums{ps, ls}, a, xl, xh, irx)
  +exl = whole.lo(Re.Nums{ps, ls}, Nt.Wd.nat{a}, xl, xh, irx)
  +exh = whole.hi(Re.Nums{ps, ls}, Nt.Wd.nat{a}, xl, xh, irx)
  %Equal.sym(Nat, Nat.double(a), Nat.add(a, a), Q.twice(a)) :
    Ob.CalcOk(Cd.Prim.calc(Nt.Prim.nat_double{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Wd.nat.if(Nt.Nat.fits(_), _))
  +ok = Nt.Nat.fits(Nat.add(a, a))
  +rl = Me.Pick(Me.Bit(ok), U.U(Nat.add(a, a)), 4294967295)
  +rh = Me.Pick(Me.Bit(ok), Wo.High(Wo.Kind.nat(), 16), 4294967295)
  turn : Ob.OpTurn(Ma.Op.nat_add{}, xl, xh, xl, xh, rl, rh) =
    (%Equal.sym(U32, xl, U.U(a), exl) : Ob.OpTurn(Ma.Op.nat_add{}, _, xh, _, xh, rl, rh);
     %Equal.sym(U32, xh, Wo.High(Wo.Kind.nat(), 16), exh) : Ob.OpTurn(Ma.Op.nat_add{}, U.U(a), _, U.U(a), _, rl, rh);
     %nat_add.ok(a, a, ha, ha) : Ob.OpTurn(Ma.Op.nat_add{}, U.U(a), Wo.High(Wo.Kind.nat(), 16), U.U(a), Wo.High(Wo.Kind.nat(), 16), Me.Pick(Me.Bit(_), U.U(Nat.add(a, a)), 4294967295), Me.Pick(Me.Bit(_), Wo.High(Wo.Kind.nat(), 16), 4294967295));
     %U.add(a, a) : Ob.OpTurn(Ma.Op.nat_add{}, U.U(a), Wo.High(Wo.Kind.nat(), 16), U.U(a), Wo.High(Wo.Kind.nat(), 16), Me.Pick(Me.Bit(U32.is_ge(U32.add(U.U(a), U.U(a)), U.U(a))), _, 4294967295), Me.Pick(Me.Bit(U32.is_ge(U32.add(U.U(a), U.U(a)), U.U(a))), Wo.High(Wo.Kind.nat(), 16), 4294967295));
     Ob.plain.turn(Ma.Op.nat_add{}, U.U(a), Wo.High(Wo.Kind.nat(), 16), U.U(a), Wo.High(Wo.Kind.nat(), 16),
       Me.Pick(Me.Bit(U32.is_ge(U32.add(U.U(a), U.U(a)), U.U(a))), U32.add(U.U(a), U.U(a)), 4294967295),
       Me.Pick(Me.Bit(U32.is_ge(U32.add(U.U(a), U.U(a)), U.U(a))), Wo.High(Wo.Kind.nat(), 16), 4294967295),
       ({==}, {==}), +m => R.nat_add(U.U(a), Wo.High(Wo.Kind.nat(), 16), U.U(a), Wo.High(Wo.Kind.nat(), 16), m)))
  (Ob.Src.x{}, (Ob.Src.x{}, (rl, (rh, (({==}, ({==}, nat.if.is(ps, ls, ok, Nat.add(a, a), {==}))), turn)))))

def p.nat_pred(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat{1n+a}, xl, xh)) ->
  Ob.CalcOk(Cd.Prim.calc(Nt.Prim.nat_pred{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Wd.nat.if(Nt.Nat.fits(a), a)):
  +ha = Ob.nat.fits.of(Re.Nums{ps, ls}, 1n+a, xl, xh, irx)
  +exl = whole.lo(Re.Nums{ps, ls}, Nt.Wd.nat{1n+a}, xl, xh, irx)
  +exh = whole.hi(Re.Nums{ps, ls}, Nt.Wd.nat{1n+a}, xl, xh, irx)
  +hf = Lm.fits.back(a, N.fits.le(32n, a, 1n+a, K.le.succ(a, a, K.le.refl(a)), ha))
  +rl = U.U(a)
  +rh = Wo.High(Wo.Kind.nat(), 16)
  +ris : Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat.if(Nt.Nat.fits(a), a), rl, rh) =
    (%Equal.sym(Bool, Nt.Nat.fits(a), True{}, hf) : Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat.if(_, a), rl, rh);
     ((Ob.ok.nat(a, hf), Unit{}), ({==}, {==})))
  turn : Ob.OpTurn(Ma.Op.sub{}, xl, xh, 1, 0, rl, rh) =
    (%Equal.sym(U32, xl, U.U(1n+a), exl) : Ob.OpTurn(Ma.Op.sub{}, _, xh, 1, 0, rl, rh);
     %Equal.sym(U32, xh, rh, exh) : Ob.OpTurn(Ma.Op.sub{}, U.U(1n+a), _, 1, 0, rl, rh);
     %U321.succ.pred(a) : Ob.OpTurn(Ma.Op.sub{}, U.U(1n+a), rh, 1, 0, _, rh);
     Ob.plain.turn(Ma.Op.sub{}, U.U(1n+a), rh, 1, 0, U32.sub(U.U(1n+a), 1), rh, ({==}, {==}), +m => V.sub(U.U(1n+a), rh, 1, 0, m)))
  (Ob.Src.x{}, (Ob.Src.k{1, 0}, (rl, (rh, (({==}, ({==}, ris)), turn)))))

def p.nat_div(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, +b: Nat,
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat{a}, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat{b}, yl, yh)) ->
  Ob.CalcOk(Cd.Prim.calc(Nt.Prim.nat_div{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Wd.nat.if(Nt.Nat.fits(Nat.div(a, b)), Nat.div(a, b))):
  +ha = Ob.nat.fits.of(Re.Nums{ps, ls}, a, xl, xh, irx)
  +hb = Ob.nat.fits.of(Re.Nums{ps, ls}, b, yl, yh, iry)
  +exl = whole.lo(Re.Nums{ps, ls}, Nt.Wd.nat{a}, xl, xh, irx)
  +exh = whole.hi(Re.Nums{ps, ls}, Nt.Wd.nat{a}, xl, xh, irx)
  +eyl = whole.lo(Re.Nums{ps, ls}, Nt.Wd.nat{b}, yl, yh, iry)
  +hf = Lm.fits.back(Nat.div(a, b), Dv.div.fits(32n, a, b, ha))
  +rl = U.U(Nat.div(a, b))
  +rh = Wo.High(Wo.Kind.nat(), 16)
  +ris : Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat.if(Nt.Nat.fits(Nat.div(a, b)), Nat.div(a, b)), rl, rh) =
    (%Equal.sym(Bool, Nt.Nat.fits(Nat.div(a, b)), True{}, hf) : Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat.if(_, Nat.div(a, b)), rl, rh);
     ((Ob.ok.nat(Nat.div(a, b), hf), Unit{}), ({==}, {==})))
  turn : Ob.OpTurn(Ma.Op.div{}, xl, xh, yl, yh, rl, rh) =
    (%Equal.sym(U32, xl, U.U(a), exl) : Ob.OpTurn(Ma.Op.div{}, _, xh, yl, yh, rl, rh);
     %Equal.sym(U32, xh, rh, exh) : Ob.OpTurn(Ma.Op.div{}, U.U(a), _, yl, yh, rl, rh);
     %Equal.sym(U32, yl, U.U(b), eyl) : Ob.OpTurn(Ma.Op.div{}, U.U(a), rh, _, yh, rl, rh);
     %Dv.u32.div(a, b, ha, hb) : Ob.OpTurn(Ma.Op.div{}, U.U(a), rh, U.U(b), yh, _, rh);
     Ob.plain.turn(Ma.Op.div{}, U.U(a), rh, U.U(b), yh, U32.div(U.U(a), U.U(b)), rh, ({==}, {==}), +m => R.div(U.U(a), rh, U.U(b), yh, m)))
  (Ob.Src.x{}, (Ob.Src.y{}, (rl, (rh, (({==}, ({==}, ris)), turn)))))

def p.nat_mod(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, +b: Nat,
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat{a}, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat{b}, yl, yh)) ->
  Ob.CalcOk(Cd.Prim.calc(Nt.Prim.nat_mod{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Wd.nat.if(Nt.Nat.fits(Nat.mod(a, b)), Nat.mod(a, b))):
  +ha = Ob.nat.fits.of(Re.Nums{ps, ls}, a, xl, xh, irx)
  +hb = Ob.nat.fits.of(Re.Nums{ps, ls}, b, yl, yh, iry)
  +exl = whole.lo(Re.Nums{ps, ls}, Nt.Wd.nat{a}, xl, xh, irx)
  +exh = whole.hi(Re.Nums{ps, ls}, Nt.Wd.nat{a}, xl, xh, irx)
  +eyl = whole.lo(Re.Nums{ps, ls}, Nt.Wd.nat{b}, yl, yh, iry)
  +hf = Lm.fits.back(Nat.mod(a, b), Dv.mod.fits(32n, a, b, ha))
  +rl = U.U(Nat.mod(a, b))
  +rh = Wo.High(Wo.Kind.nat(), 16)
  +ris : Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat.if(Nt.Nat.fits(Nat.mod(a, b)), Nat.mod(a, b)), rl, rh) =
    (%Equal.sym(Bool, Nt.Nat.fits(Nat.mod(a, b)), True{}, hf) : Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat.if(_, Nat.mod(a, b)), rl, rh);
     ((Ob.ok.nat(Nat.mod(a, b), hf), Unit{}), ({==}, {==})))
  turn : Ob.OpTurn(Ma.Op.mod{}, xl, xh, yl, yh, rl, rh) =
    (%Equal.sym(U32, xl, U.U(a), exl) : Ob.OpTurn(Ma.Op.mod{}, _, xh, yl, yh, rl, rh);
     %Equal.sym(U32, xh, rh, exh) : Ob.OpTurn(Ma.Op.mod{}, U.U(a), _, yl, yh, rl, rh);
     %Equal.sym(U32, yl, U.U(b), eyl) : Ob.OpTurn(Ma.Op.mod{}, U.U(a), rh, _, yh, rl, rh);
     %Dv.u32.mod(a, b, ha, hb) : Ob.OpTurn(Ma.Op.mod{}, U.U(a), rh, U.U(b), yh, _, rh);
     Ob.plain.turn(Ma.Op.mod{}, U.U(a), rh, U.U(b), yh, U32.mod(U.U(a), U.U(b)), rh, ({==}, {==}), +m => R.mod(U.U(a), rh, U.U(b), yh, m)))
  (Ob.Src.x{}, (Ob.Src.y{}, (rl, (rh, (({==}, ({==}, ris)), turn)))))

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
     %shln.val(Nat.is_lt(k, 32n), a, k, hk, {==}) : Ob.OpTurn(Ma.Op.shl{}, a, rh, U.U(k), yh, _, rh);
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
     %shrn.val(Nat.is_lt(k, 32n), a, k, hk, {==}) : Ob.OpTurn(Ma.Op.shr{}, a, rh, U.U(k), yh, _, rh);
     Ob.plain.turn(Ma.Op.shr{}, a, rh, U.U(k), yh, Me.Pick(Me.Bit(U32.is_lt(U.U(k), 32)), O.Right(a, Mw.Bits(U.U(k))), 0), rh,
       ({==}, {==}), +m => R.shr(a, rh, U.U(k), yh, m)))
  (Ob.Src.x{}, (Ob.Src.y{}, (rl, (rh, (({==}, ({==}, ris)), turn)))))

def p.count.turn(c: Nt.Count, +a: U32, +xh: U32) ->
  Ob.OpTurn(Cd.Counts.op(c), a, xh, 0, Wo.High(Wo.Kind.nat(), 16), U.U(Nt.Count.get(c, a)), Wo.High(Wo.Kind.nat(), 16)):
  match c:
    case Nt.Count.ones{}:
      %Oc.ones.eq(a) : Ob.OpTurn(Ma.Op.ones{}, a, xh, 0, Wo.High(Wo.Kind.nat(), 16), _, Wo.High(Wo.Kind.nat(), 16))
      Ob.plain.turn(Ma.Op.ones{}, a, xh, 0, Wo.High(Wo.Kind.nat(), 16), Me.Ones(a), Wo.High(Wo.Kind.nat(), 16), ({==}, {==}), +m => R.ones(a, xh, 0, Wo.High(Wo.Kind.nat(), 16), m))
    case Nt.Count.zeros{}:
      %Oc.zeros.eq(a) : Ob.OpTurn(Ma.Op.zeros{}, a, xh, 0, Wo.High(Wo.Kind.nat(), 16), _, Wo.High(Wo.Kind.nat(), 16))
      Ob.plain.turn(Ma.Op.zeros{}, a, xh, 0, Wo.High(Wo.Kind.nat(), 16), Me.Ones(U32.sub(U32.and(a, U32.sub(0, a)), 1)), Wo.High(Wo.Kind.nat(), 16), ({==}, {==}), +m => R.zeros(a, xh, 0, Wo.High(Wo.Kind.nat(), 16), m))
    case Nt.Count.log{}:
      %Oc.log.eq(a) : Ob.OpTurn(Ma.Op.log{}, a, xh, 0, Wo.High(Wo.Kind.nat(), 16), _, Wo.High(Wo.Kind.nat(), 16))
      Ob.plain.turn(Ma.Op.log{}, a, xh, 0, Wo.High(Wo.Kind.nat(), 16), Me.Ones(O.Right(Oc.Smear(a), 1n)), Wo.High(Wo.Kind.nat(), 16), ({==}, {==}), +m => R.log(a, xh, 0, Wo.High(Wo.Kind.nat(), 16), m))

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
     p.count.turn(c, a, xh))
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

def p.f32.bin(+a: Nt.Number, +b: Nt.Number, fa: Maybe<&2, Word(32n)>, fb: Maybe<&2, Word(32n)>,
  +efa: {Nt.Number.float(a) == fa : Maybe<&2, Word(32n)>},
  +efb: {Nt.Number.float(b) == fb : Maybe<&2, Word(32n)>},
  +ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +o: F32.Flo, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, x, xl, xh),
  iry: Re.Is(Re.Nums{ps, ls}, y, yl, yh),
  +ex: {Nt.Wd.number(x) == Some{a} : Maybe<&2, Nt.Number>},
  +ey: {Nt.Wd.number(y) == Some{b} : Maybe<&2, Nt.Number>},
  +res: Nt.Number,
  +erun: {Nt.Flo.number(True{}, o, fa, fb) == Some{res} : Maybe<&2, Nt.Number>},
  +ewd: {Nt.Number.wd(res) == r : Nt.Wd}) ->
  Ob.CalcOk(Cd.Prim.calc(Nt.Prim.f32{o}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match fa fb:
    case Some{+wa} Some{+wb}:
      +irx1 = re.num(Re.Nums{ps, ls}, x, a, xl, xh, ex, irx)
      +iry1 = re.num(Re.Nums{ps, ls}, y, b, yl, yh, ey, iry)
      +irx2 : Re.Is(Re.Nums{ps, ls}, Nt.Wd.word{32n, wa}, xl, xh) =
        (%num.float.is(a, wa, efa) : Re.Is(Re.Nums{ps, ls}, NumWd(_), xl, xh); irx1)
      +iry2 : Re.Is(Re.Nums{ps, ls}, Nt.Wd.word{32n, wb}, yl, yh) =
        (%num.float.is(b, wb, efb) : Re.Is(Re.Nums{ps, ls}, NumWd(_), yl, yh); iry1)
      +exl = whole.lo(Re.Nums{ps, ls}, Nt.Wd.word{32n, wa}, xl, xh, irx2)
      +exh = whole.hi(Re.Nums{ps, ls}, Nt.Wd.word{32n, wa}, xl, xh, irx2)
      +eyl = whole.lo(Re.Nums{ps, ls}, Nt.Wd.word{32n, wb}, yl, yh, iry2)
      +exl2 = Equal.trans(U32, xl, U32{Sd.Word.resize(32n, 32n, wa)}, U32{wa}, exl, Equal.cong(Word(32n), U32, v => U32{v}, Sd.Word.resize(32n, 32n, wa), wa, Ob.resize.same(32n, wa)))
      +eyl2 = Equal.trans(U32, yl, U32{Sd.Word.resize(32n, 32n, wb)}, U32{wb}, eyl, Equal.cong(Word(32n), U32, v => U32{v}, Sd.Word.resize(32n, 32n, wb), wb, Ob.resize.same(32n, wb)))
      +rw = F32.Flo.run(o, wa, wb)
      +er : {r == Nt.Wd.word{32n, rw} : Nt.Wd} =
        Equal.trans(Nt.Wd, r, Nt.Number.wd(res), Nt.Wd.word{32n, rw}, Equal.sym(Nt.Wd, Nt.Number.wd(res), r, ewd),
          Equal.cong(Nt.Number, Nt.Wd, z => Nt.Number.wd(z), res, Nt.Number.word{32n, rw},
            Equal.sym(Nt.Number, Nt.Number.word{32n, rw}, res, K.some.inj(Nt.Number, Nt.Number.word{32n, rw}, res, erun))))
      +rl : U32 = U32{rw}
      +rh = Wo.High(Wo.Kind.word(32n), 16)
      +ris : Re.Is(Re.Nums{ps, ls}, r, rl, rh) =
        (%Equal.sym(Nt.Wd, r, Nt.Wd.word{32n, rw}, er) : Re.Is(Re.Nums{ps, ls}, _, rl, rh);
         (({==}, Unit{}), (Equal.cong(Word(32n), U32, v => U32{v}, rw, Sd.Word.resize(32n, 32n, rw), Equal.sym(Word(32n), Sd.Word.resize(32n, 32n, rw), rw, Ob.resize.same(32n, rw))), {==})))
      turn : Ob.OpTurn(Ma.Op.flo{o}, xl, xh, yl, yh, rl, rh) =
        (%Equal.sym(U32, xl, U32{wa}, exl2) : Ob.OpTurn(Ma.Op.flo{o}, _, xh, yl, yh, rl, rh);
         %Equal.sym(U32, xh, rh, exh) : Ob.OpTurn(Ma.Op.flo{o}, U32{wa}, _, yl, yh, rl, rh);
         %Equal.sym(U32, yl, U32{wb}, eyl2) : Ob.OpTurn(Ma.Op.flo{o}, U32{wa}, rh, _, yh, rl, rh);
         flo.turn(o, U32{wa}, rh, U32{wb}, yh))
      (Ob.Src.x{}, (Ob.Src.y{}, (rl, (rh, (({==}, ({==}, ris)), turn)))))
    case None{} _:
      K.none.some(Nt.Number, Ob.CalcOk(Cd.Prim.calc(Nt.Prim.f32{o}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), res, erun)
    case Some{_} None{}:
      K.none.some(Nt.Number, Ob.CalcOk(Cd.Prim.calc(Nt.Prim.f32{o}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), res, erun)

def p.f32.un(+o: F32.Flo, +a: Nt.Number, +b: Nt.Number, fa: Maybe<&2, Word(32n)>,
  +efa: {Nt.Number.float(a) == fa : Maybe<&2, Word(32n)>},
  +hun: {F32.Flo.is_two(o) == False{} : Bool},
  +ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +x: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, x, xl, xh),
  +ex: {Nt.Wd.number(x) == Some{a} : Maybe<&2, Nt.Number>},
  +res: Nt.Number,
  +erun: {Nt.Flo.number(False{}, o, fa, Nt.Number.float(b)) == Some{res} : Maybe<&2, Nt.Number>},
  +ewd: {Nt.Number.wd(res) == r : Nt.Wd}) ->
  Ob.CalcOk(Cd.Prim.calc(Nt.Prim.f32{o}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match fa:
    case None{}:
      K.none.some(Nt.Number, Ob.CalcOk(Cd.Prim.calc(Nt.Prim.f32{o}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), res, erun)
    case Some{+wa}:
      +irx1 = re.num(Re.Nums{ps, ls}, x, a, xl, xh, ex, irx)
      +irx2 : Re.Is(Re.Nums{ps, ls}, Nt.Wd.word{32n, wa}, xl, xh) =
        (%num.float.is(a, wa, efa) : Re.Is(Re.Nums{ps, ls}, NumWd(_), xl, xh); irx1)
      +exl = whole.lo(Re.Nums{ps, ls}, Nt.Wd.word{32n, wa}, xl, xh, irx2)
      +exh = whole.hi(Re.Nums{ps, ls}, Nt.Wd.word{32n, wa}, xl, xh, irx2)
      +exl2 = Equal.trans(U32, xl, U32{Sd.Word.resize(32n, 32n, wa)}, U32{wa}, exl, Equal.cong(Word(32n), U32, v => U32{v}, Sd.Word.resize(32n, 32n, wa), wa, Ob.resize.same(32n, wa)))
      +rw = F32.Flo.run(o, wa, wa)
      +er : {r == Nt.Wd.word{32n, rw} : Nt.Wd} =
        Equal.trans(Nt.Wd, r, Nt.Number.wd(res), Nt.Wd.word{32n, rw}, Equal.sym(Nt.Wd, Nt.Number.wd(res), r, ewd),
          Equal.cong(Nt.Number, Nt.Wd, z => Nt.Number.wd(z), res, Nt.Number.word{32n, rw},
            Equal.sym(Nt.Number, Nt.Number.word{32n, rw}, res, K.some.inj(Nt.Number, Nt.Number.word{32n, rw}, res, erun))))
      +rl : U32 = U32{rw}
      +rh = Wo.High(Wo.Kind.word(32n), 16)
      +ris : Re.Is(Re.Nums{ps, ls}, r, rl, rh) =
        (%Equal.sym(Nt.Wd, r, Nt.Wd.word{32n, rw}, er) : Re.Is(Re.Nums{ps, ls}, _, rl, rh);
         (({==}, Unit{}), (Equal.cong(Word(32n), U32, v => U32{v}, rw, Sd.Word.resize(32n, 32n, rw), Equal.sym(Word(32n), Sd.Word.resize(32n, 32n, rw), rw, Ob.resize.same(32n, rw))), {==})))
      turn : Ob.OpTurn(Ma.Op.flo{o}, xl, xh, yl, yh, rl, rh) =
        (%Equal.sym(U32, xl, U32{wa}, exl2) : Ob.OpTurn(Ma.Op.flo{o}, _, xh, yl, yh, rl, rh);
         %Equal.sym(U32, xh, rh, exh) : Ob.OpTurn(Ma.Op.flo{o}, U32{wa}, _, yl, yh, rl, rh);
         %flo.unary.ign(o, wa, Me.Word.of(yl), hun) : Ob.OpTurn(Ma.Op.flo{o}, U32{wa}, rh, yl, yh, U32{_}, rh);
         flo.turn(o, U32{wa}, rh, yl, yh))
      (Ob.Src.x{}, (Ob.Src.y{}, (rl, (rh, (({==}, ({==}, ris)), turn)))))

def p.f32.two(+o: F32.Flo, two: Bool, +etwo: {F32.Flo.is_two(o) == two : Bool},
  +ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, x, xl, xh),
  iry: Re.Is(Re.Nums{ps, ls}, y, yl, yh),
  +a: Nt.Number, +b: Nt.Number,
  +ex: {Nt.Wd.number(x) == Some{a} : Maybe<&2, Nt.Number>},
  +esec: {Nt.Number.second(F32.Flo.is_two(o), a, Nt.Wd.number(y)) == Some{b} : Maybe<&2, Nt.Number>},
  +res: Nt.Number,
  +erun: {Nt.Flo.number(F32.Flo.is_two(o), o, Nt.Number.float(a), Nt.Number.float(b)) == Some{res} : Maybe<&2, Nt.Number>},
  +ewd: {Nt.Number.wd(res) == r : Nt.Wd}) ->
  Ob.CalcOk(Cd.Prim.calc(Nt.Prim.f32{o}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match two:
    case True{}:
      p.f32.bin(a, b, Nt.Number.float(a), Nt.Number.float(b), {==}, {==}, ps, ls, o, rx, ry, xl, xh, yl, yh, x, y, r, irx, iry, ex,
        (%etwo : {Nt.Number.second(_, a, Nt.Wd.number(y)) == Some{b} : Maybe<&2, Nt.Number>}; esec),
        res,
        (%etwo : {Nt.Flo.number(_, o, Nt.Number.float(a), Nt.Number.float(b)) == Some{res} : Maybe<&2, Nt.Number>}; erun),
        ewd)
    case False{}:
      p.f32.un(o, a, b, Nt.Number.float(a), {==}, etwo, ps, ls, rx, ry, xl, xh, yl, yh, x, r, irx, ex, res,
        (%etwo : {Nt.Flo.number(_, o, Nt.Number.float(a), Nt.Number.float(b)) == Some{res} : Maybe<&2, Nt.Number>}; erun),
        ewd)

def p.f32(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +o: F32.Flo, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, x, xl, xh),
  iry: Re.Is(Re.Nums{ps, ls}, y, yl, yh),
  +a: Nt.Number, +b: Nt.Number,
  +ex: {Nt.Wd.number(x) == Some{a} : Maybe<&2, Nt.Number>},
  +esec: {Nt.Number.second(F32.Flo.is_two(o), a, Nt.Wd.number(y)) == Some{b} : Maybe<&2, Nt.Number>},
  +res: Nt.Number,
  +erun: {Nt.Flo.number(F32.Flo.is_two(o), o, Nt.Number.float(a), Nt.Number.float(b)) == Some{res} : Maybe<&2, Nt.Number>},
  +ewd: {Nt.Number.wd(res) == r : Nt.Wd}) ->
  Ob.CalcOk(Cd.Prim.calc(Nt.Prim.f32{o}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  p.f32.two(o, F32.Flo.is_two(o), {==}, ps, ls, rx, ry, xl, xh, yl, yh, x, y, r, irx, iry, a, b, ex, esec, res, erun, ewd)

# Master dispatcher over all 29 Nt.Prim constructors
# --------------------------------------------------

def prim.run(p: Nt.Prim, a: Nt.Number, b: Nt.Number,
  +ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd, +res: Nt.Number,
  irx: Re.Is(Re.Nums{ps, ls}, x, xl, xh),
  iry: Re.Is(Re.Nums{ps, ls}, y, yl, yh),
  +ex: {Nt.Wd.number(x) == Some{a} : Maybe<&2, Nt.Number>},
  +esec: {Nt.Number.second(Nt.Prim.is_two(p), a, Nt.Wd.number(y)) == Some{b} : Maybe<&2, Nt.Number>},
  +erun: {Nt.Prim.run(p, a, b) == Some{res} : Maybe<&2, Nt.Number>},
  +ewd: {Nt.Number.wd(res) == r : Nt.Wd}) ->
  Ob.CalcOk(Cd.Prim.calc(p, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  match p a b:
    case Nt.Prim.nat_add{} Nt.Number.nat{+k1} Nt.Number.nat{+k2}:
      +er = Equal.trans(Nt.Wd, Nt.Wd.nat.if(Nt.Nat.fits(Nat.add(k1, k2)), Nat.add(k1, k2)), Nt.Number.wd(res), r,
        Equal.cong(Nt.Number, Nt.Wd, z => Nt.Number.wd(z), Nt.Number.nat{Nat.add(k1, k2)}, res, K.some.inj(Nt.Number, Nt.Number.nat{Nat.add(k1, k2)}, res, erun)), ewd)
      %er : Ob.CalcOk(Cd.Prim.calc(Nt.Prim.nat_add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      p.nat_add(ps, ls, rx, ry, xl, xh, yl, yh, k1, k2, re.num(Re.Nums{ps, ls}, x, Nt.Number.nat{k1}, xl, xh, ex, irx), re.num(Re.Nums{ps, ls}, y, Nt.Number.nat{k2}, yl, yh, esec, iry))
    case Nt.Prim.nat_sub{} Nt.Number.nat{+k1} Nt.Number.nat{+k2}:
      +er = Equal.trans(Nt.Wd, Nt.Wd.nat.if(Nt.Nat.fits(Nat.sub(k1, k2)), Nat.sub(k1, k2)), Nt.Number.wd(res), r,
        Equal.cong(Nt.Number, Nt.Wd, z => Nt.Number.wd(z), Nt.Number.nat{Nat.sub(k1, k2)}, res, K.some.inj(Nt.Number, Nt.Number.nat{Nat.sub(k1, k2)}, res, erun)), ewd)
      %er : Ob.CalcOk(Cd.Prim.calc(Nt.Prim.nat_sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      p.nat_sub(ps, ls, rx, ry, xl, xh, yl, yh, k1, k2, re.num(Re.Nums{ps, ls}, x, Nt.Number.nat{k1}, xl, xh, ex, irx), re.num(Re.Nums{ps, ls}, y, Nt.Number.nat{k2}, yl, yh, esec, iry))
    case Nt.Prim.nat_mul{} Nt.Number.nat{+k1} Nt.Number.nat{+k2}:
      +er = Equal.trans(Nt.Wd, Nt.Wd.nat.if(Nt.Nat.fits(Nat.mul(k1, k2)), Nat.mul(k1, k2)), Nt.Number.wd(res), r,
        Equal.cong(Nt.Number, Nt.Wd, z => Nt.Number.wd(z), Nt.Number.nat{Nat.mul(k1, k2)}, res, K.some.inj(Nt.Number, Nt.Number.nat{Nat.mul(k1, k2)}, res, erun)), ewd)
      %er : Ob.CalcOk(Cd.Prim.calc(Nt.Prim.nat_mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      p.nat_mul(ps, ls, rx, ry, xl, xh, yl, yh, k1, k2, re.num(Re.Nums{ps, ls}, x, Nt.Number.nat{k1}, xl, xh, ex, irx), re.num(Re.Nums{ps, ls}, y, Nt.Number.nat{k2}, yl, yh, esec, iry))
    case Nt.Prim.nat_double{} Nt.Number.nat{+k1} _:
      +er = Equal.trans(Nt.Wd, Nt.Wd.nat.if(Nt.Nat.fits(Nat.double(k1)), Nat.double(k1)), Nt.Number.wd(res), r,
        Equal.cong(Nt.Number, Nt.Wd, z => Nt.Number.wd(z), Nt.Number.nat{Nat.double(k1)}, res, K.some.inj(Nt.Number, Nt.Number.nat{Nat.double(k1)}, res, erun)), ewd)
      %er : Ob.CalcOk(Cd.Prim.calc(Nt.Prim.nat_double{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      p.nat_double(ps, ls, rx, ry, xl, xh, yl, yh, k1, re.num(Re.Nums{ps, ls}, x, Nt.Number.nat{k1}, xl, xh, ex, irx))
    case Nt.Prim.nat_pred{} Nt.Number.nat{1n++k1} _:
      +er = Equal.trans(Nt.Wd, Nt.Wd.nat.if(Nt.Nat.fits(k1), k1), Nt.Number.wd(res), r,
        Equal.cong(Nt.Number, Nt.Wd, z => Nt.Number.wd(z), Nt.Number.nat{k1}, res, K.some.inj(Nt.Number, Nt.Number.nat{k1}, res, erun)), ewd)
      %er : Ob.CalcOk(Cd.Prim.calc(Nt.Prim.nat_pred{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      p.nat_pred(ps, ls, rx, ry, xl, xh, yl, yh, k1, re.num(Re.Nums{ps, ls}, x, Nt.Number.nat{1n+k1}, xl, xh, ex, irx))
    case Nt.Prim.nat_div{} Nt.Number.nat{+k1} Nt.Number.nat{+k2}:
      +er = Equal.trans(Nt.Wd, Nt.Wd.nat.if(Nt.Nat.fits(Nat.div(k1, k2)), Nat.div(k1, k2)), Nt.Number.wd(res), r,
        Equal.cong(Nt.Number, Nt.Wd, z => Nt.Number.wd(z), Nt.Number.nat{Nat.div(k1, k2)}, res, K.some.inj(Nt.Number, Nt.Number.nat{Nat.div(k1, k2)}, res, erun)), ewd)
      %er : Ob.CalcOk(Cd.Prim.calc(Nt.Prim.nat_div{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      p.nat_div(ps, ls, rx, ry, xl, xh, yl, yh, k1, k2, re.num(Re.Nums{ps, ls}, x, Nt.Number.nat{k1}, xl, xh, ex, irx), re.num(Re.Nums{ps, ls}, y, Nt.Number.nat{k2}, yl, yh, esec, iry))
    case Nt.Prim.nat_mod{} Nt.Number.nat{+k1} Nt.Number.nat{+k2}:
      +er = Equal.trans(Nt.Wd, Nt.Wd.nat.if(Nt.Nat.fits(Nat.mod(k1, k2)), Nat.mod(k1, k2)), Nt.Number.wd(res), r,
        Equal.cong(Nt.Number, Nt.Wd, z => Nt.Number.wd(z), Nt.Number.nat{Nat.mod(k1, k2)}, res, K.some.inj(Nt.Number, Nt.Number.nat{Nat.mod(k1, k2)}, res, erun)), ewd)
      %er : Ob.CalcOk(Cd.Prim.calc(Nt.Prim.nat_mod{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      p.nat_mod(ps, ls, rx, ry, xl, xh, yl, yh, k1, k2, re.num(Re.Nums{ps, ls}, x, Nt.Number.nat{k1}, xl, xh, ex, irx), re.num(Re.Nums{ps, ls}, y, Nt.Number.nat{k2}, yl, yh, esec, iry))
    case Nt.Prim.u32_add{} Nt.Number.u32{U32{+w1}} Nt.Number.u32{U32{+w2}}:
      +er = Equal.trans(Nt.Wd, Nt.Number.wd(Nt.Number.u32{U32.add(U32{w1}, U32{w2})}), Nt.Number.wd(res), r,
        Equal.cong(Nt.Number, Nt.Wd, z => Nt.Number.wd(z), Nt.Number.u32{U32.add(U32{w1}, U32{w2})}, res, K.some.inj(Nt.Number, Nt.Number.u32{U32.add(U32{w1}, U32{w2})}, res, erun)), ewd)
      %er : Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      u32.bin(ps, ls, Ma.Op.add{}, rx, ry, xl, xh, yl, yh, U32{w1}, U32{w2}, U32.add(U32{w1}, U32{w2}),
        re.num(Re.Nums{ps, ls}, x, Nt.Number.u32{U32{w1}}, xl, xh, ex, irx),
        re.num(Re.Nums{ps, ls}, y, Nt.Number.u32{U32{w2}}, yl, yh, esec, iry),
        Ob.plain.turn(Ma.Op.add{}, U32{w1}, Wo.High(Wo.Kind.u32(), 16), U32{w2}, yh, U32.add(U32{w1}, U32{w2}), Wo.High(Wo.Kind.u32(), 16), ({==}, {==}), +m => V.add(U32{w1}, Wo.High(Wo.Kind.u32(), 16), U32{w2}, yh, m)))
    case Nt.Prim.u32_sub{} Nt.Number.u32{U32{+w1}} Nt.Number.u32{U32{+w2}}:
      +er = Equal.trans(Nt.Wd, Nt.Number.wd(Nt.Number.u32{U32.sub(U32{w1}, U32{w2})}), Nt.Number.wd(res), r,
        Equal.cong(Nt.Number, Nt.Wd, z => Nt.Number.wd(z), Nt.Number.u32{U32.sub(U32{w1}, U32{w2})}, res, K.some.inj(Nt.Number, Nt.Number.u32{U32.sub(U32{w1}, U32{w2})}, res, erun)), ewd)
      %er : Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      u32.bin(ps, ls, Ma.Op.sub{}, rx, ry, xl, xh, yl, yh, U32{w1}, U32{w2}, U32.sub(U32{w1}, U32{w2}),
        re.num(Re.Nums{ps, ls}, x, Nt.Number.u32{U32{w1}}, xl, xh, ex, irx),
        re.num(Re.Nums{ps, ls}, y, Nt.Number.u32{U32{w2}}, yl, yh, esec, iry),
        Ob.plain.turn(Ma.Op.sub{}, U32{w1}, Wo.High(Wo.Kind.u32(), 16), U32{w2}, yh, U32.sub(U32{w1}, U32{w2}), Wo.High(Wo.Kind.u32(), 16), ({==}, {==}), +m => V.sub(U32{w1}, Wo.High(Wo.Kind.u32(), 16), U32{w2}, yh, m)))
    case Nt.Prim.u32_mul{} Nt.Number.u32{U32{+w1}} Nt.Number.u32{U32{+w2}}:
      +er = Equal.trans(Nt.Wd, Nt.Number.wd(Nt.Number.u32{U32.mul(U32{w1}, U32{w2})}), Nt.Number.wd(res), r,
        Equal.cong(Nt.Number, Nt.Wd, z => Nt.Number.wd(z), Nt.Number.u32{U32.mul(U32{w1}, U32{w2})}, res, K.some.inj(Nt.Number, Nt.Number.u32{U32.mul(U32{w1}, U32{w2})}, res, erun)), ewd)
      %er : Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      u32.bin(ps, ls, Ma.Op.mul{}, rx, ry, xl, xh, yl, yh, U32{w1}, U32{w2}, U32.mul(U32{w1}, U32{w2}),
        re.num(Re.Nums{ps, ls}, x, Nt.Number.u32{U32{w1}}, xl, xh, ex, irx),
        re.num(Re.Nums{ps, ls}, y, Nt.Number.u32{U32{w2}}, yl, yh, esec, iry),
        Ob.plain.turn(Ma.Op.mul{}, U32{w1}, Wo.High(Wo.Kind.u32(), 16), U32{w2}, yh, U32.mul(U32{w1}, U32{w2}), Wo.High(Wo.Kind.u32(), 16), ({==}, {==}), +m => V.mul(U32{w1}, Wo.High(Wo.Kind.u32(), 16), U32{w2}, yh, m)))
    case Nt.Prim.u32_div{} Nt.Number.u32{U32{+w1}} Nt.Number.u32{U32{+w2}}:
      +er = Equal.trans(Nt.Wd, Nt.Number.wd(Nt.Number.u32{U32.div(U32{w1}, U32{w2})}), Nt.Number.wd(res), r,
        Equal.cong(Nt.Number, Nt.Wd, z => Nt.Number.wd(z), Nt.Number.u32{U32.div(U32{w1}, U32{w2})}, res, K.some.inj(Nt.Number, Nt.Number.u32{U32.div(U32{w1}, U32{w2})}, res, erun)), ewd)
      %er : Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_div{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      u32.bin(ps, ls, Ma.Op.div{}, rx, ry, xl, xh, yl, yh, U32{w1}, U32{w2}, U32.div(U32{w1}, U32{w2}),
        re.num(Re.Nums{ps, ls}, x, Nt.Number.u32{U32{w1}}, xl, xh, ex, irx),
        re.num(Re.Nums{ps, ls}, y, Nt.Number.u32{U32{w2}}, yl, yh, esec, iry),
        Ob.plain.turn(Ma.Op.div{}, U32{w1}, Wo.High(Wo.Kind.u32(), 16), U32{w2}, yh, U32.div(U32{w1}, U32{w2}), Wo.High(Wo.Kind.u32(), 16), ({==}, {==}), +m => R.div(U32{w1}, Wo.High(Wo.Kind.u32(), 16), U32{w2}, yh, m)))
    case Nt.Prim.u32_mod{} Nt.Number.u32{U32{+w1}} Nt.Number.u32{U32{+w2}}:
      +er = Equal.trans(Nt.Wd, Nt.Number.wd(Nt.Number.u32{U32.mod(U32{w1}, U32{w2})}), Nt.Number.wd(res), r,
        Equal.cong(Nt.Number, Nt.Wd, z => Nt.Number.wd(z), Nt.Number.u32{U32.mod(U32{w1}, U32{w2})}, res, K.some.inj(Nt.Number, Nt.Number.u32{U32.mod(U32{w1}, U32{w2})}, res, erun)), ewd)
      %er : Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_mod{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      u32.bin(ps, ls, Ma.Op.mod{}, rx, ry, xl, xh, yl, yh, U32{w1}, U32{w2}, U32.mod(U32{w1}, U32{w2}),
        re.num(Re.Nums{ps, ls}, x, Nt.Number.u32{U32{w1}}, xl, xh, ex, irx),
        re.num(Re.Nums{ps, ls}, y, Nt.Number.u32{U32{w2}}, yl, yh, esec, iry),
        Ob.plain.turn(Ma.Op.mod{}, U32{w1}, Wo.High(Wo.Kind.u32(), 16), U32{w2}, yh, U32.mod(U32{w1}, U32{w2}), Wo.High(Wo.Kind.u32(), 16), ({==}, {==}), +m => R.mod(U32{w1}, Wo.High(Wo.Kind.u32(), 16), U32{w2}, yh, m)))
    case Nt.Prim.u32_and{} Nt.Number.u32{U32{+w1}} Nt.Number.u32{U32{+w2}}:
      +er = Equal.trans(Nt.Wd, Nt.Number.wd(Nt.Number.u32{U32.and(U32{w1}, U32{w2})}), Nt.Number.wd(res), r,
        Equal.cong(Nt.Number, Nt.Wd, z => Nt.Number.wd(z), Nt.Number.u32{U32.and(U32{w1}, U32{w2})}, res, K.some.inj(Nt.Number, Nt.Number.u32{U32.and(U32{w1}, U32{w2})}, res, erun)), ewd)
      %er : Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_and{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      u32.bin(ps, ls, Ma.Op.and{}, rx, ry, xl, xh, yl, yh, U32{w1}, U32{w2}, U32.and(U32{w1}, U32{w2}),
        re.num(Re.Nums{ps, ls}, x, Nt.Number.u32{U32{w1}}, xl, xh, ex, irx),
        re.num(Re.Nums{ps, ls}, y, Nt.Number.u32{U32{w2}}, yl, yh, esec, iry),
        Ob.plain.turn(Ma.Op.and{}, U32{w1}, Wo.High(Wo.Kind.u32(), 16), U32{w2}, yh, U32.and(U32{w1}, U32{w2}), Wo.High(Wo.Kind.u32(), 16), ({==}, {==}), +m => V.and(U32{w1}, Wo.High(Wo.Kind.u32(), 16), U32{w2}, yh, m)))
    case Nt.Prim.u32_or{} Nt.Number.u32{U32{+w1}} Nt.Number.u32{U32{+w2}}:
      +er = Equal.trans(Nt.Wd, Nt.Number.wd(Nt.Number.u32{U32.or(U32{w1}, U32{w2})}), Nt.Number.wd(res), r,
        Equal.cong(Nt.Number, Nt.Wd, z => Nt.Number.wd(z), Nt.Number.u32{U32.or(U32{w1}, U32{w2})}, res, K.some.inj(Nt.Number, Nt.Number.u32{U32.or(U32{w1}, U32{w2})}, res, erun)), ewd)
      %er : Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_or{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      u32.bin(ps, ls, Ma.Op.or{}, rx, ry, xl, xh, yl, yh, U32{w1}, U32{w2}, U32.or(U32{w1}, U32{w2}),
        re.num(Re.Nums{ps, ls}, x, Nt.Number.u32{U32{w1}}, xl, xh, ex, irx),
        re.num(Re.Nums{ps, ls}, y, Nt.Number.u32{U32{w2}}, yl, yh, esec, iry),
        Ob.plain.turn(Ma.Op.or{}, U32{w1}, Wo.High(Wo.Kind.u32(), 16), U32{w2}, yh, U32.or(U32{w1}, U32{w2}), Wo.High(Wo.Kind.u32(), 16), ({==}, {==}), +m => V.or(U32{w1}, Wo.High(Wo.Kind.u32(), 16), U32{w2}, yh, m)))
    case Nt.Prim.u32_xor{} Nt.Number.u32{U32{+w1}} Nt.Number.u32{U32{+w2}}:
      +er = Equal.trans(Nt.Wd, Nt.Number.wd(Nt.Number.u32{U32.xor(U32{w1}, U32{w2})}), Nt.Number.wd(res), r,
        Equal.cong(Nt.Number, Nt.Wd, z => Nt.Number.wd(z), Nt.Number.u32{U32.xor(U32{w1}, U32{w2})}, res, K.some.inj(Nt.Number, Nt.Number.u32{U32.xor(U32{w1}, U32{w2})}, res, erun)), ewd)
      %er : Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_xor{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      u32.bin(ps, ls, Ma.Op.xor{}, rx, ry, xl, xh, yl, yh, U32{w1}, U32{w2}, U32.xor(U32{w1}, U32{w2}),
        re.num(Re.Nums{ps, ls}, x, Nt.Number.u32{U32{w1}}, xl, xh, ex, irx),
        re.num(Re.Nums{ps, ls}, y, Nt.Number.u32{U32{w2}}, yl, yh, esec, iry),
        Ob.plain.turn(Ma.Op.xor{}, U32{w1}, Wo.High(Wo.Kind.u32(), 16), U32{w2}, yh, U32.xor(U32{w1}, U32{w2}), Wo.High(Wo.Kind.u32(), 16), ({==}, {==}), +m => V.xor(U32{w1}, Wo.High(Wo.Kind.u32(), 16), U32{w2}, yh, m)))
    case Nt.Prim.u32_not{} Nt.Number.u32{U32{+w1}} _:
      +er = Equal.trans(Nt.Wd, Nt.Number.wd(Nt.Number.u32{U32.not(U32{w1})}), Nt.Number.wd(res), r,
        Equal.cong(Nt.Number, Nt.Wd, z => Nt.Number.wd(z), Nt.Number.u32{U32.not(U32{w1})}, res, K.some.inj(Nt.Number, Nt.Number.u32{U32.not(U32{w1})}, res, erun)), ewd)
      %er : Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_not{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      u32.un_k(ps, ls, Ma.Op.xor{}, 4294967295, 0, rx, ry, xl, xh, yl, yh, U32{w1}, U32.not(U32{w1}),
        re.num(Re.Nums{ps, ls}, x, Nt.Number.u32{U32{w1}}, xl, xh, ex, irx),
        (%Ob.xor.ones(U32{w1}) : Ob.OpTurn(Ma.Op.xor{}, U32{w1}, Wo.High(Wo.Kind.u32(), 16), 4294967295, 0, _, Wo.High(Wo.Kind.u32(), 16));
         Ob.plain.turn(Ma.Op.xor{}, U32{w1}, Wo.High(Wo.Kind.u32(), 16), 4294967295, 0, U32.xor(U32{w1}, 4294967295), Wo.High(Wo.Kind.u32(), 16), ({==}, {==}), +m => V.xor(U32{w1}, Wo.High(Wo.Kind.u32(), 16), 4294967295, 0, m))))
    case Nt.Prim.u32_inc{} Nt.Number.u32{U32{+w1}} _:
      +er = Equal.trans(Nt.Wd, Nt.Number.wd(Nt.Number.u32{U32.inc(U32{w1})}), Nt.Number.wd(res), r,
        Equal.cong(Nt.Number, Nt.Wd, z => Nt.Number.wd(z), Nt.Number.u32{U32.inc(U32{w1})}, res, K.some.inj(Nt.Number, Nt.Number.u32{U32.inc(U32{w1})}, res, erun)), ewd)
      %er : Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_inc{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      u32.un_k(ps, ls, Ma.Op.add{}, 1, 0, rx, ry, xl, xh, yl, yh, U32{w1}, U32.inc(U32{w1}),
        re.num(Re.Nums{ps, ls}, x, Nt.Number.u32{U32{w1}}, xl, xh, ex, irx),
        (%Ob.add.one(U32{w1}) : Ob.OpTurn(Ma.Op.add{}, U32{w1}, Wo.High(Wo.Kind.u32(), 16), 1, 0, _, Wo.High(Wo.Kind.u32(), 16));
         Ob.plain.turn(Ma.Op.add{}, U32{w1}, Wo.High(Wo.Kind.u32(), 16), 1, 0, U32.add(U32{w1}, 1), Wo.High(Wo.Kind.u32(), 16), ({==}, {==}), +m => V.add(U32{w1}, Wo.High(Wo.Kind.u32(), 16), 1, 0, m))))
    case Nt.Prim.u32_shl{} Nt.Number.u32{U32{+w1}} _:
      +er = Equal.trans(Nt.Wd, Nt.Number.wd(Nt.Number.u32{U32.shl(U32{w1})}), Nt.Number.wd(res), r,
        Equal.cong(Nt.Number, Nt.Wd, z => Nt.Number.wd(z), Nt.Number.u32{U32.shl(U32{w1})}, res, K.some.inj(Nt.Number, Nt.Number.u32{U32.shl(U32{w1})}, res, erun)), ewd)
      %er : Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_shl{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      u32.un_k(ps, ls, Ma.Op.shl{}, 1, 0, rx, ry, xl, xh, yl, yh, U32{w1}, U32.shl(U32{w1}),
        re.num(Re.Nums{ps, ls}, x, Nt.Number.u32{U32{w1}}, xl, xh, ex, irx),
        Ob.plain.turn(Ma.Op.shl{}, U32{w1}, Wo.High(Wo.Kind.u32(), 16), 1, 0, U32.shl(U32{w1}), Wo.High(Wo.Kind.u32(), 16), ({==}, {==}), +m => R.shl(U32{w1}, Wo.High(Wo.Kind.u32(), 16), 1, 0, m)))
    case Nt.Prim.u32_shr{} Nt.Number.u32{U32{+w1}} _:
      +er = Equal.trans(Nt.Wd, Nt.Number.wd(Nt.Number.u32{U32.shr(U32{w1})}), Nt.Number.wd(res), r,
        Equal.cong(Nt.Number, Nt.Wd, z => Nt.Number.wd(z), Nt.Number.u32{U32.shr(U32{w1})}, res, K.some.inj(Nt.Number, Nt.Number.u32{U32.shr(U32{w1})}, res, erun)), ewd)
      %er : Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_shr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      u32.un_k(ps, ls, Ma.Op.shr{}, 1, 0, rx, ry, xl, xh, yl, yh, U32{w1}, U32.shr(U32{w1}),
        re.num(Re.Nums{ps, ls}, x, Nt.Number.u32{U32{w1}}, xl, xh, ex, irx),
        Ob.plain.turn(Ma.Op.shr{}, U32{w1}, Wo.High(Wo.Kind.u32(), 16), 1, 0, U32.shr(U32{w1}), Wo.High(Wo.Kind.u32(), 16), ({==}, {==}), +m => R.shr(U32{w1}, Wo.High(Wo.Kind.u32(), 16), 1, 0, m)))
    case Nt.Prim.u32_shln{} Nt.Number.u32{U32{+w1}} Nt.Number.nat{+k}:
      +er = Equal.trans(Nt.Wd, Nt.Number.wd(Nt.Number.u32{U32.shln(U32{w1}, k)}), Nt.Number.wd(res), r,
        Equal.cong(Nt.Number, Nt.Wd, z => Nt.Number.wd(z), Nt.Number.u32{U32.shln(U32{w1}, k)}, res, K.some.inj(Nt.Number, Nt.Number.u32{U32.shln(U32{w1}, k)}, res, erun)), ewd)
      %er : Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_shln{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      p.u32_shln(ps, ls, rx, ry, xl, xh, yl, yh, U32{w1}, k,
        re.num(Re.Nums{ps, ls}, x, Nt.Number.u32{U32{w1}}, xl, xh, ex, irx),
        re.num(Re.Nums{ps, ls}, y, Nt.Number.nat{k}, yl, yh, esec, iry))
    case Nt.Prim.u32_shrn{} Nt.Number.u32{U32{+w1}} Nt.Number.nat{+k}:
      +er = Equal.trans(Nt.Wd, Nt.Number.wd(Nt.Number.u32{U32.shrn(U32{w1}, k)}), Nt.Number.wd(res), r,
        Equal.cong(Nt.Number, Nt.Wd, z => Nt.Number.wd(z), Nt.Number.u32{U32.shrn(U32{w1}, k)}, res, K.some.inj(Nt.Number, Nt.Number.u32{U32.shrn(U32{w1}, k)}, res, erun)), ewd)
      %er : Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_shrn{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      p.u32_shrn(ps, ls, rx, ry, xl, xh, yl, yh, U32{w1}, k,
        re.num(Re.Nums{ps, ls}, x, Nt.Number.u32{U32{w1}}, xl, xh, ex, irx),
        re.num(Re.Nums{ps, ls}, y, Nt.Number.nat{k}, yl, yh, esec, iry))
    case Nt.Prim.u32_to_nat{} Nt.Number.u32{U32{+w1}} _:
      +er = Equal.trans(Nt.Wd, Nt.Wd.nat.if(Nt.Nat.fits(U32.to_nat(U32{w1})), U32.to_nat(U32{w1})), Nt.Number.wd(res), r,
        Equal.cong(Nt.Number, Nt.Wd, z => Nt.Number.wd(z), Nt.Number.nat{U32.to_nat(U32{w1})}, res, K.some.inj(Nt.Number, Nt.Number.nat{U32.to_nat(U32{w1})}, res, erun)), ewd)
      %er : Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_to_nat{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      +irx1 = re.num(Re.Nums{ps, ls}, x, Nt.Number.u32{U32{w1}}, xl, xh, ex, irx)
      +exl = whole.lo(Re.Nums{ps, ls}, Nt.Wd.u32{w1}, xl, xh, irx1)
      +hf = Lm.fits.back(U32.to_nat(U32{w1}), fits.to(32n, w1))
      +rh = Wo.High(Wo.Kind.nat(), 16)
      +ris : Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat.if(Nt.Nat.fits(U32.to_nat(U32{w1})), U32.to_nat(U32{w1})), xl, rh) =
        (%Equal.sym(Bool, Nt.Nat.fits(U32.to_nat(U32{w1})), True{}, hf) : Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat.if(_, U32.to_nat(U32{w1})), xl, rh);
         ((Ob.ok.nat(U32.to_nat(U32{w1}), hf), Unit{}), (Equal.trans(U32, xl, U32{w1}, U.U(U32.to_nat(U32{w1})), exl, Equal.sym(U32, U.U(U32.to_nat(U32{w1})), U32{w1}, U321.back(U32{w1}))), {==})))
      turn : Ob.OpTurn(Ma.Op.tag{}, xl, xh, 0, rh, xl, rh) =
        (%Ob.tag.const(xh, rh) : Ob.OpTurn(Ma.Op.tag{}, xl, xh, 0, rh, xl, _);
         Ob.plain.turn(Ma.Op.tag{}, xl, xh, 0, rh, xl, U32.add(U32.and(xh, 0), rh), ({==}, {==}), +m => V.tag(xl, xh, 0, rh, m)))
      (Ob.Src.x{}, (Ob.Src.k{0, rh}, (xl, (rh, (({==}, ({==}, ris)), turn)))))
    case Nt.Prim.u32_count{+c} Nt.Number.u32{U32{+w1}} _:
      +er = Equal.trans(Nt.Wd, Nt.Wd.nat.if(Nt.Nat.fits(Nt.Count.get(c, U32{w1})), Nt.Count.get(c, U32{w1})), Nt.Number.wd(res), r,
        Equal.cong(Nt.Number, Nt.Wd, z => Nt.Number.wd(z), Nt.Number.nat{Nt.Count.get(c, U32{w1})}, res, K.some.inj(Nt.Number, Nt.Number.nat{Nt.Count.get(c, U32{w1})}, res, erun)), ewd)
      %er : Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_count{c}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      p.u32_count(ps, ls, c, rx, ry, xl, xh, yl, yh, U32{w1}, re.num(Re.Nums{ps, ls}, x, Nt.Number.u32{U32{w1}}, xl, xh, ex, irx))
    case Nt.Prim.u32_from_nat{} Nt.Number.nat{+k} _:
      +er = Equal.trans(Nt.Wd, Nt.Number.wd(Nt.Number.u32{U.U(k)}), Nt.Number.wd(res), r,
        Equal.cong(Nt.Number, Nt.Wd, z => Nt.Number.wd(z), Nt.Number.u32{U.U(k)}, res, K.some.inj(Nt.Number, Nt.Number.u32{U.U(k)}, res, erun)), ewd)
      %er : Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_from_nat{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      +irx1 = re.num(Re.Nums{ps, ls}, x, Nt.Number.nat{k}, xl, xh, ex, irx)
      +exl = whole.lo(Re.Nums{ps, ls}, Nt.Wd.nat{k}, xl, xh, irx1)
      +rh = Wo.High(Wo.Kind.u32(), 16)
      +ris : Re.Is(Re.Nums{ps, ls}, Nt.Number.wd(Nt.Number.u32{U.U(k)}), xl, rh) =
        (%Equal.sym(Nt.Wd, Nt.Number.wd(Nt.Number.u32{U.U(k)}), Nt.Wd.u32{H.bits(U.U(k))}, u32.wd.eq(U.U(k))) : Re.Is(Re.Nums{ps, ls}, _, xl, rh);
         (({==}, Unit{}), (Equal.trans(U32, xl, U.U(k), U32{H.bits(U.U(k))}, exl, Equal.sym(U32, U32{H.bits(U.U(k))}, U.U(k), u32.bits.eq(U.U(k)))), {==})))
      turn : Ob.OpTurn(Ma.Op.tag{}, xl, xh, 0, rh, xl, rh) =
        (%Ob.tag.const(xh, rh) : Ob.OpTurn(Ma.Op.tag{}, xl, xh, 0, rh, xl, _);
         Ob.plain.turn(Ma.Op.tag{}, xl, xh, 0, rh, xl, U32.add(U32.and(xh, 0), rh), ({==}, {==}), +m => V.tag(xl, xh, 0, rh, m)))
      (Ob.Src.x{}, (Ob.Src.k{0, rh}, (xl, (rh, (({==}, ({==}, ris)), turn)))))
    case Nt.Prim.u32_fit{+m} Nt.Number.u32{U32{+w1}} _:
      +p = num.if.ok(Nat.is_le(m, 32n), Nt.Number.word{m, Sd.Word.resize(32n, m, w1)}, res, erun)
      +hm = K.p2.fst({Nat.is_le(m, 32n) == True{} : Bool}, {Nt.Number.word{m, Sd.Word.resize(32n, m, w1)} == res : Nt.Number}, p)
      +er = Equal.trans(Nt.Wd, Nt.Wd.word{m, Sd.Word.resize(32n, m, w1)}, Nt.Number.wd(res), r,
        Equal.cong(Nt.Number, Nt.Wd, z => Nt.Number.wd(z), Nt.Number.word{m, Sd.Word.resize(32n, m, w1)}, res,
          K.p2.snd({Nat.is_le(m, 32n) == True{} : Bool}, {Nt.Number.word{m, Sd.Word.resize(32n, m, w1)} == res : Nt.Number}, p)), ewd)
      %er : Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_fit{m}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      p.u32_fit(ps, ls, m, rx, ry, xl, xh, yl, yh, w1, hm, re.num(Re.Nums{ps, ls}, x, Nt.Number.u32{U32{w1}}, xl, xh, ex, irx))
    case Nt.Prim.word_u32{+m} Nt.Number.word{+k, +w1} _:
      +p = num.if.ok(Nat.is_eq(m, k), Nt.Number.u32{U32{Sd.Word.resize(k, 32n, w1)}}, res, erun)
      +er = Equal.trans(Nt.Wd, Nt.Wd.u32{Sd.Word.resize(k, 32n, w1)}, Nt.Number.wd(res), r,
        Equal.cong(Nt.Number, Nt.Wd, z => Nt.Number.wd(z), Nt.Number.u32{U32{Sd.Word.resize(k, 32n, w1)}}, res,
          K.p2.snd({Nat.is_eq(m, k) == True{} : Bool}, {Nt.Number.u32{U32{Sd.Word.resize(k, 32n, w1)}} == res : Nt.Number}, p)), ewd)
      %er : Ob.CalcOk(Cd.Prim.calc(Nt.Prim.word_u32{m}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      +irx1 = re.num(Re.Nums{ps, ls}, x, Nt.Number.word{k, w1}, xl, xh, ex, irx)
      +exl = whole.lo(Re.Nums{ps, ls}, Nt.Wd.word{k, w1}, xl, xh, irx1)
      +rh = Wo.High(Wo.Kind.u32(), 16)
      +ris : Re.Is(Re.Nums{ps, ls}, Nt.Wd.u32{Sd.Word.resize(k, 32n, w1)}, xl, rh) =
        (({==}, Unit{}), (exl, {==}))
      turn : Ob.OpTurn(Ma.Op.tag{}, xl, xh, 0, rh, xl, rh) =
        (%Ob.tag.const(xh, rh) : Ob.OpTurn(Ma.Op.tag{}, xl, xh, 0, rh, xl, _);
         Ob.plain.turn(Ma.Op.tag{}, xl, xh, 0, rh, xl, U32.add(U32.and(xh, 0), rh), ({==}, {==}), +mb => V.tag(xl, xh, 0, rh, mb)))
      (Ob.Src.x{}, (Ob.Src.k{0, rh}, (xl, (rh, (({==}, ({==}, ris)), turn)))))
    case Nt.Prim.word_nat{+m} Nt.Number.word{+k, +w1} _:
      +p = num.if.ok(Nat.is_eq(m, k), Nt.Number.nat{Word.to_nat(k, w1)}, res, erun)
      +er = Equal.trans(Nt.Wd, Nt.Wd.nat.if(Nt.Nat.fits(Word.to_nat(k, w1)), Word.to_nat(k, w1)), Nt.Number.wd(res), r,
        Equal.cong(Nt.Number, Nt.Wd, z => Nt.Number.wd(z), Nt.Number.nat{Word.to_nat(k, w1)}, res,
          K.p2.snd({Nat.is_eq(m, k) == True{} : Bool}, {Nt.Number.nat{Word.to_nat(k, w1)} == res : Nt.Number}, p)), ewd)
      %er : Ob.CalcOk(Cd.Prim.calc(Nt.Prim.word_nat{m}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      +irx1 = re.num(Re.Nums{ps, ls}, x, Nt.Number.word{k, w1}, xl, xh, ex, irx)
      +hk = Ob.word.le.of(Re.Nums{ps, ls}, k, w1, xl, xh, irx1)
      +exl = whole.lo(Re.Nums{ps, ls}, Nt.Wd.word{k, w1}, xl, xh, irx1)
      +hf = Lm.fits.back(Word.to_nat(k, w1), word.nat.fits(k, w1, hk))
      +rh = Wo.High(Wo.Kind.nat(), 16)
      +ris : Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat.if(Nt.Nat.fits(Word.to_nat(k, w1)), Word.to_nat(k, w1)), xl, rh) =
        (%Equal.sym(Bool, Nt.Nat.fits(Word.to_nat(k, w1)), True{}, hf) : Re.Is(Re.Nums{ps, ls}, Nt.Wd.nat.if(_, Word.to_nat(k, w1)), xl, rh);
         ((Ob.ok.nat(Word.to_nat(k, w1), hf), Unit{}), (Equal.trans(U32, xl, U32{Sd.Word.resize(k, 32n, w1)}, U.U(Word.to_nat(k, w1)), exl, word.nat.resize(k, w1, hk)), {==})))
      turn : Ob.OpTurn(Ma.Op.tag{}, xl, xh, 0, rh, xl, rh) =
        (%Ob.tag.const(xh, rh) : Ob.OpTurn(Ma.Op.tag{}, xl, xh, 0, rh, xl, _);
         Ob.plain.turn(Ma.Op.tag{}, xl, xh, 0, rh, xl, U32.add(U32.and(xh, 0), rh), ({==}, {==}), +mb => V.tag(xl, xh, 0, rh, mb)))
      (Ob.Src.x{}, (Ob.Src.k{0, rh}, (xl, (rh, (({==}, ({==}, ris)), turn)))))
    case Nt.Prim.u32_word{} Nt.Number.u32{U32{+w1}} _:
      +er = Equal.trans(Nt.Wd, Nt.Wd.word{32n, w1}, Nt.Number.wd(res), r,
        Equal.cong(Nt.Number, Nt.Wd, z => Nt.Number.wd(z), Nt.Number.word{32n, w1}, res, K.some.inj(Nt.Number, Nt.Number.word{32n, w1}, res, erun)), ewd)
      %er : Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_word{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      +irx1 = re.num(Re.Nums{ps, ls}, x, Nt.Number.u32{U32{w1}}, xl, xh, ex, irx)
      +exl = whole.lo(Re.Nums{ps, ls}, Nt.Wd.u32{w1}, xl, xh, irx1)
      +rh = Wo.High(Wo.Kind.word(32n), 16)
      +ris : Re.Is(Re.Nums{ps, ls}, Nt.Wd.word{32n, w1}, xl, rh) =
        (({==}, Unit{}), (Equal.trans(U32, xl, U32{w1}, U32{Sd.Word.resize(32n, 32n, w1)}, exl, Equal.cong(Word(32n), U32, v => U32{v}, w1, Sd.Word.resize(32n, 32n, w1), Equal.sym(Word(32n), Sd.Word.resize(32n, 32n, w1), w1, Ob.resize.same(32n, w1)))), {==}))
      turn : Ob.OpTurn(Ma.Op.tag{}, xl, xh, 0, rh, xl, rh) =
        (%Ob.tag.const(xh, rh) : Ob.OpTurn(Ma.Op.tag{}, xl, xh, 0, rh, xl, _);
         Ob.plain.turn(Ma.Op.tag{}, xl, xh, 0, rh, xl, U32.add(U32.and(xh, 0), rh), ({==}, {==}), +mb => V.tag(xl, xh, 0, rh, mb)))
      (Ob.Src.x{}, (Ob.Src.k{0, rh}, (xl, (rh, (({==}, ({==}, ris)), turn)))))
    case Nt.Prim.word_tail{+m} Nt.Number.word{1n++k, WCon{+bt, +w1}} _:
      +p = num.if.ok(Nat.is_eq(m, k), Nt.Number.word{k, w1}, res, erun)
      +emk = nat.eq.is(m, k, K.p2.fst({Nat.is_eq(m, k) == True{} : Bool}, {Nt.Number.word{k, w1} == res : Nt.Number}, p))
      +er = Equal.trans(Nt.Wd, Nt.Wd.word{k, w1}, Nt.Number.wd(res), r,
        Equal.cong(Nt.Number, Nt.Wd, z => Nt.Number.wd(z), Nt.Number.word{k, w1}, res,
          K.p2.snd({Nat.is_eq(m, k) == True{} : Bool}, {Nt.Number.word{k, w1} == res : Nt.Number}, p)), ewd)
      %er : Ob.CalcOk(Cd.Prim.calc(Nt.Prim.word_tail{m}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, _)
      +irx1 = re.num(Re.Nums{ps, ls}, x, Nt.Number.word{1n+k, WCon{bt, w1}}, xl, xh, ex, irx)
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
      (Ob.Src.x{}, (Ob.Src.k{0, rh}, (rl, (rh, (({==}, ({==}, ris)), turn)))))
    case Nt.Prim.f32{+o} _ _:
      p.f32(ps, ls, o, rx, ry, xl, xh, yl, yh, x, y, r, irx, iry, a, b, ex, esec, res, erun, ewd)
    case Nt.Prim.nat_add{} Nt.Number.nat{_} Nt.Number.u32{_}:
      K.none.some(Nt.Number, Ob.CalcOk(Cd.Prim.calc(Nt.Prim.nat_add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), res, erun)
    case Nt.Prim.nat_add{} Nt.Number.nat{_} Nt.Number.word{_, _}:
      K.none.some(Nt.Number, Ob.CalcOk(Cd.Prim.calc(Nt.Prim.nat_add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), res, erun)
    case Nt.Prim.nat_sub{} Nt.Number.nat{_} Nt.Number.u32{_}:
      K.none.some(Nt.Number, Ob.CalcOk(Cd.Prim.calc(Nt.Prim.nat_sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), res, erun)
    case Nt.Prim.nat_sub{} Nt.Number.nat{_} Nt.Number.word{_, _}:
      K.none.some(Nt.Number, Ob.CalcOk(Cd.Prim.calc(Nt.Prim.nat_sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), res, erun)
    case Nt.Prim.nat_mul{} Nt.Number.nat{_} Nt.Number.u32{_}:
      K.none.some(Nt.Number, Ob.CalcOk(Cd.Prim.calc(Nt.Prim.nat_mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), res, erun)
    case Nt.Prim.nat_mul{} Nt.Number.nat{_} Nt.Number.word{_, _}:
      K.none.some(Nt.Number, Ob.CalcOk(Cd.Prim.calc(Nt.Prim.nat_mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), res, erun)
    case Nt.Prim.nat_pred{} Nt.Number.nat{0n} _:
      K.none.some(Nt.Number, Ob.CalcOk(Cd.Prim.calc(Nt.Prim.nat_pred{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), res, erun)
    case Nt.Prim.nat_div{} Nt.Number.nat{_} Nt.Number.u32{_}:
      K.none.some(Nt.Number, Ob.CalcOk(Cd.Prim.calc(Nt.Prim.nat_div{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), res, erun)
    case Nt.Prim.nat_div{} Nt.Number.nat{_} Nt.Number.word{_, _}:
      K.none.some(Nt.Number, Ob.CalcOk(Cd.Prim.calc(Nt.Prim.nat_div{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), res, erun)
    case Nt.Prim.nat_mod{} Nt.Number.nat{_} Nt.Number.u32{_}:
      K.none.some(Nt.Number, Ob.CalcOk(Cd.Prim.calc(Nt.Prim.nat_mod{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), res, erun)
    case Nt.Prim.nat_mod{} Nt.Number.nat{_} Nt.Number.word{_, _}:
      K.none.some(Nt.Number, Ob.CalcOk(Cd.Prim.calc(Nt.Prim.nat_mod{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), res, erun)
    case Nt.Prim.u32_add{} Nt.Number.u32{_} Nt.Number.nat{_}:
      K.none.some(Nt.Number, Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), res, erun)
    case Nt.Prim.u32_add{} Nt.Number.u32{_} Nt.Number.word{_, _}:
      K.none.some(Nt.Number, Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_add{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), res, erun)
    case Nt.Prim.u32_sub{} Nt.Number.u32{_} Nt.Number.nat{_}:
      K.none.some(Nt.Number, Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), res, erun)
    case Nt.Prim.u32_sub{} Nt.Number.u32{_} Nt.Number.word{_, _}:
      K.none.some(Nt.Number, Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_sub{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), res, erun)
    case Nt.Prim.u32_mul{} Nt.Number.u32{_} Nt.Number.nat{_}:
      K.none.some(Nt.Number, Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), res, erun)
    case Nt.Prim.u32_mul{} Nt.Number.u32{_} Nt.Number.word{_, _}:
      K.none.some(Nt.Number, Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_mul{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), res, erun)
    case Nt.Prim.u32_div{} Nt.Number.u32{_} Nt.Number.nat{_}:
      K.none.some(Nt.Number, Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_div{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), res, erun)
    case Nt.Prim.u32_div{} Nt.Number.u32{_} Nt.Number.word{_, _}:
      K.none.some(Nt.Number, Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_div{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), res, erun)
    case Nt.Prim.u32_mod{} Nt.Number.u32{_} Nt.Number.nat{_}:
      K.none.some(Nt.Number, Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_mod{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), res, erun)
    case Nt.Prim.u32_mod{} Nt.Number.u32{_} Nt.Number.word{_, _}:
      K.none.some(Nt.Number, Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_mod{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), res, erun)
    case Nt.Prim.u32_and{} Nt.Number.u32{_} Nt.Number.nat{_}:
      K.none.some(Nt.Number, Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_and{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), res, erun)
    case Nt.Prim.u32_and{} Nt.Number.u32{_} Nt.Number.word{_, _}:
      K.none.some(Nt.Number, Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_and{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), res, erun)
    case Nt.Prim.u32_or{} Nt.Number.u32{_} Nt.Number.nat{_}:
      K.none.some(Nt.Number, Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_or{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), res, erun)
    case Nt.Prim.u32_or{} Nt.Number.u32{_} Nt.Number.word{_, _}:
      K.none.some(Nt.Number, Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_or{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), res, erun)
    case Nt.Prim.u32_xor{} Nt.Number.u32{_} Nt.Number.nat{_}:
      K.none.some(Nt.Number, Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_xor{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), res, erun)
    case Nt.Prim.u32_xor{} Nt.Number.u32{_} Nt.Number.word{_, _}:
      K.none.some(Nt.Number, Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_xor{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), res, erun)
    case Nt.Prim.u32_shln{} Nt.Number.u32{_} Nt.Number.u32{_}:
      K.none.some(Nt.Number, Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_shln{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), res, erun)
    case Nt.Prim.u32_shln{} Nt.Number.u32{_} Nt.Number.word{_, _}:
      K.none.some(Nt.Number, Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_shln{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), res, erun)
    case Nt.Prim.u32_shrn{} Nt.Number.u32{_} Nt.Number.u32{_}:
      K.none.some(Nt.Number, Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_shrn{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), res, erun)
    case Nt.Prim.u32_shrn{} Nt.Number.u32{_} Nt.Number.word{_, _}:
      K.none.some(Nt.Number, Ob.CalcOk(Cd.Prim.calc(Nt.Prim.u32_shrn{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), res, erun)
    case Nt.Prim.word_tail{+m} Nt.Number.word{0n, WNil{}} _:
      K.none.some(Nt.Number, Ob.CalcOk(Cd.Prim.calc(Nt.Prim.word_tail{m}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), res, erun)
    case +p0 Nt.Number.nat{_} _:
      K.none.some(Nt.Number, Ob.CalcOk(Cd.Prim.calc(p0, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), res, erun)
    case +p0 Nt.Number.u32{_} _:
      K.none.some(Nt.Number, Ob.CalcOk(Cd.Prim.calc(p0, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), res, erun)
    case +p0 Nt.Number.word{_, _} _:
      K.none.some(Nt.Number, Ob.CalcOk(Cd.Prim.calc(p0, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r), res, erun)

def prim.maybe.step3(+p: Nt.Prim, +ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd, +a: Nt.Number, +b: Nt.Number,
  irx: Re.Is(Re.Nums{ps, ls}, x, xl, xh),
  iry: Re.Is(Re.Nums{ps, ls}, y, yl, yh),
  +ex: {Nt.Wd.number(x) == Some{a} : Maybe<&2, Nt.Number>},
  +esec: {Nt.Number.second(Nt.Prim.is_two(p), a, Nt.Wd.number(y)) == Some{b} : Maybe<&2, Nt.Number>},
  s: Sigma<&2, &2, Nt.Number, res => K.P2({Nt.Prim.run(p, a, b) == Some{res} : Maybe<&2, Nt.Number>}, {Nt.Number.wd(res) == r : Nt.Wd})>) ->
  Ob.CalcOk(Cd.Prim.calc(p, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  (+res, (erun, ewd)) = s
  prim.run(p, a, b, ps, ls, rx, ry, xl, xh, yl, yh, x, y, r, res, irx, iry, ex, esec, erun, ewd)

def prim.maybe.step2(+p: Nt.Prim, +ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd, +a: Nt.Number,
  irx: Re.Is(Re.Nums{ps, ls}, x, xl, xh),
  iry: Re.Is(Re.Nums{ps, ls}, y, yl, yh),
  +ex: {Nt.Wd.number(x) == Some{a} : Maybe<&2, Nt.Number>},
  s: Sigma<&2, &2, Nt.Number, b => K.P2({Nt.Number.second(Nt.Prim.is_two(p), a, Nt.Wd.number(y)) == Some{b} : Maybe<&2, Nt.Number>}, {Maybe.map(&2, Nt.Number, Nt.Wd, z => Nt.Number.wd(z), Nt.Prim.run(p, a, b)) == Some{r} : Maybe<&2, Nt.Wd>})>) ->
  Ob.CalcOk(Cd.Prim.calc(p, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  (+b, (esec, emap)) = s
  prim.maybe.step3(p, ps, ls, rx, ry, xl, xh, yl, yh, x, y, r, a, b, irx, iry, ex, esec,
    map.some(Nt.Number, Nt.Wd, z => Nt.Number.wd(z), Nt.Prim.run(p, a, b), r, emap))

def prim.maybe.step1(+p: Nt.Prim, +ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(Re.Nums{ps, ls}, x, xl, xh),
  iry: Re.Is(Re.Nums{ps, ls}, y, yl, yh),
  s: Sigma<&2, &2, Nt.Number, a => K.P2({Nt.Wd.number(x) == Some{a} : Maybe<&2, Nt.Number>}, {Maybe.bind(&2, Nt.Number, Nt.Wd, Nt.Number.second(Nt.Prim.is_two(p), a, Nt.Wd.number(y)), b => Maybe.map(&2, Nt.Number, Nt.Wd, z => Nt.Number.wd(z), Nt.Prim.run(p, a, b))) == Some{r} : Maybe<&2, Nt.Wd>})>) ->
  Ob.CalcOk(Cd.Prim.calc(p, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  (+a, (ex, eb2)) = s
  prim.maybe.step2(p, ps, ls, rx, ry, xl, xh, yl, yh, x, y, r, a, irx, iry, ex,
    bind.some(Nt.Number, Nt.Wd, Nt.Number.second(Nt.Prim.is_two(p), a, Nt.Wd.number(y)), b => Maybe.map(&2, Nt.Number, Nt.Wd, z => Nt.Number.wd(z), Nt.Prim.run(p, a, b)), r, eb2))

# LAW: pure word-level soundness for Nt.Prim.maybe
def prim.maybe(+p: Nt.Prim, n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(n, x, xl, xh),
  iry: Re.Is(n, y, yl, yh),
  e: {Nt.Prim.maybe(p, Nt.Wd.number(x), Nt.Wd.number(y)) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Prim.calc(p, rx, ry), n, rx, ry, xl, xh, yl, yh, r):
  match n:
    case Re.Nums{+ps, +ls}:
      prim.maybe.step1(p, ps, ls, rx, ry, xl, xh, yl, yh, x, y, r, irx, iry,
        bind.some(Nt.Number, Nt.Wd, Nt.Wd.number(x), +a => Maybe.bind(&2, Nt.Number, Nt.Wd, Nt.Number.second(Nt.Prim.is_two(p), a, Nt.Wd.number(y)), b => Maybe.map(&2, Nt.Number, Nt.Wd, z => Nt.Number.wd(z), Nt.Prim.run(p, a, b))), r, e))

# LAW: pure word-level soundness for Nt.Op.run(Nt.Op.prim{p}, x, y)
def prim(+p: Nt.Prim, n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +x: Nt.Wd, +y: Nt.Wd, +r: Nt.Wd,
  irx: Re.Is(n, x, xl, xh),
  iry: Re.Is(n, y, yl, yh),
  e: {Nt.Op.run(Nt.Op.prim{p}, x, y) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Prim.calc(p, rx, ry), n, rx, ry, xl, xh, yl, yh, r):
  +ec = K.p2.fst({Nt.Op.calc(Nt.Op.prim{p}, x, y) == Some{r} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}, Ob.run.of(Nt.Op.prim{p}, x, y, r, e))
  prim.maybe(p, n, rx, ry, xl, xh, yl, yh, x, y, r, irx, iry, ec)
