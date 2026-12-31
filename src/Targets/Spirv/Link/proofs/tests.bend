import Base
import ../../../shared/proofs/fit.bend as Fit
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/eight.bend as Ei
import ../../../../Program/impl.bend as Pg
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Names/proof.bend as Nmp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../shared/word.bend as Wo
import ../../../shared/proofs/word.bend as Wp
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Code/impl.bend as Cd
import ../../../shared/place.bend as Pl
import ../../../shared/label.bend as Lb
import ../impl.bend as Lk
import ./rel.bend as Re
import ../../../../Shared/proofs/nums.bend as Nms

# Pure soundness of Code.Test.steps against Native.Test.run
# =========================================================

def TestVal(o: Ma.Op, +x1: U32, +x2: U32, +y1: U32, +y2: U32) -> Bool:
  match o:
    case Ma.Op.eq{}: U32.is_eq(x1, y1) && U32.is_eq(x2, y2)
    case Ma.Op.lt{}: U32.is_lt(x2, y2) || (U32.is_eq(x2, y2) && U32.is_lt(x1, y1))
    case Ma.Op.kind{}: U32.is_lt(U32.sub(O.Right(x2, 7n), y1), y2)
    case Ma.Op.high{}: U32.is_eq(U32.and(x2, y1), y2)
    case Ma.Op.low{}: U32.is_eq(U32.and(x1, y1), y2)
    case Ma.Op.near{}: U32.is_eq(U32.sub(U32.sub(x2, y2), Me.Bit(U32.is_lt(x1, y1))), 0) && U32.is_ne(U32.sub(x1, y1), 4294967295)
    case Ma.Op.no{p}: Bool.not(TestVal(p, x1, x2, y1, y2))
    case _: False{}

def Ref.is_eq(a: Cd.Ref, b: Cd.Ref) -> Bool:
  match a b:
    case Cd.Ref.local{i} Cd.Ref.local{j}: Nat.is_eq(i, j)
    case Cd.Ref.cell{j1, i1} Cd.Ref.cell{j2, i2}: Nat.is_eq(j1, j2) && Nat.is_eq(i1, i2)
    case Cd.Ref.reg{i} Cd.Ref.reg{j}: U32.is_eq(i, j)
    case Cd.Ref.any{} Cd.Ref.any{}: True{}
    case _ _: False{}

def Ref.lo(+n: Re.Nums, +rx: Cd.Ref, +x1: U32, +y1: U32, r: Cd.Ref) -> U32:
  match r:
    case Cd.Ref.const{l, _}: Re.Number(n, l)
    case r0: Bool.pick(U32, Ref.is_eq(r0, rx), x1, y1)

def Ref.hi(+n: Re.Nums, +rx: Cd.Ref, +x2: U32, +y2: U32, r: Cd.Ref) -> U32:
  match r:
    case Cd.Ref.const{_, h}: Re.Number(n, h)
    case r0: Bool.pick(U32, Ref.is_eq(r0, rx), x2, y2)

def StepsResult(+n: Re.Nums, +rx: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32, ss: List<&2, Cd.Step>) -> Bool:
  match ss:
    case Nil{}: True{}
    case Con{Cd.Step.need{o, +x, +y}, rest}:
      TestVal(o, Ref.lo(n, rx, x1, y1, x), Ref.hi(n, rx, x2, y2, x), Ref.lo(n, rx, x1, y1, y), Ref.hi(n, rx, x2, y2, y)) &&
        StepsResult(n, rx, x1, x2, y1, y2, rest)
    case Con{Cd.Step.hit{o, +x, +y}, rest}:
      TestVal(o, Ref.lo(n, rx, x1, y1, x), Ref.hi(n, rx, x2, y2, x), Ref.lo(n, rx, x1, y1, y), Ref.hi(n, rx, x2, y2, y)) ||
        StepsResult(n, rx, x1, x2, y1, y2, rest)

def RefOk(+n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32) -> Data:
  K.P2({Ref.lo(n, rx, x1, y1, rx) == x1 : U32},
    K.P2({Ref.hi(n, rx, x2, y2, rx) == x2 : U32},
      K.P2({Ref.lo(n, rx, x1, y1, ry) == y1 : U32},
           {Ref.hi(n, rx, x2, y2, ry) == y2 : U32})))

def Ref.is_non_const(r: Cd.Ref) -> Bool:
  match r:
    case Cd.Ref.const{_, _}: False{}
    case _: True{}

def ref.eq.refl(r: Cd.Ref, h: {Ref.is_non_const(r) == True{} : Bool}) -> {Ref.is_eq(r, r) == True{} : Bool}:
  match r h:
    case Cd.Ref.local{+i} _: K.eq.refl(i)
    case Cd.Ref.const{_, _} h0: K.ff({False{} == True{} : Bool}, h0)
    case Cd.Ref.cell{+j, +i} _: K.and.i(Nat.is_eq(j, j), Nat.is_eq(i, i), K.eq.refl(j), K.eq.refl(i))
    case Cd.Ref.reg{+i} _: Q.eq.same(i)
    case Cd.Ref.any{} _: {==}

def ref.eq.of(a: Cd.Ref, b: Cd.Ref, h: {Ref.is_eq(a, b) == True{} : Bool}) -> {a == b : Cd.Ref}:
  match a b h:
    case Cd.Ref.local{+i} Cd.Ref.local{+j} h0: Equal.cong(Nat, Cd.Ref, v => Cd.Ref.local{v}, i, j, K.eq.nat(i, j, h0))
    case Cd.Ref.cell{+j1, +i1} Cd.Ref.cell{+j2, +i2} +h0:
      +ej = K.eq.nat(j1, j2, K.and.l(Nat.is_eq(j1, j2), Nat.is_eq(i1, i2), h0))
      +ei = K.eq.nat(i1, i2, K.and.r(Nat.is_eq(j1, j2), Nat.is_eq(i1, i2), h0))
      (%ej : {Cd.Ref.cell{j1, i1} == Cd.Ref.cell{_, i2} : Cd.Ref}; %ei : {Cd.Ref.cell{j1, i1} == Cd.Ref.cell{j1, _} : Cd.Ref}; {==})
    case Cd.Ref.reg{+i} Cd.Ref.reg{+j} h0: Equal.cong(U32, Cd.Ref, v => Cd.Ref.reg{v}, i, j, Q.eq.of(i, j, h0))
    case Cd.Ref.any{} Cd.Ref.any{} _: {==}
    case Cd.Ref.local{i} Cd.Ref.const{l, h1} h0: K.ff({Cd.Ref.local{i} == Cd.Ref.const{l, h1} : Cd.Ref}, h0)
    case Cd.Ref.local{i} Cd.Ref.cell{j, k} h0: K.ff({Cd.Ref.local{i} == Cd.Ref.cell{j, k} : Cd.Ref}, h0)
    case Cd.Ref.local{i} Cd.Ref.reg{j} h0: K.ff({Cd.Ref.local{i} == Cd.Ref.reg{j} : Cd.Ref}, h0)
    case Cd.Ref.local{i} Cd.Ref.any{} h0: K.ff({Cd.Ref.local{i} == Cd.Ref.any{} : Cd.Ref}, h0)
    case Cd.Ref.const{l, h1} b0 h0: K.ff({Cd.Ref.const{l, h1} == b0 : Cd.Ref}, h0)
    case Cd.Ref.cell{j, k} Cd.Ref.local{i} h0: K.ff({Cd.Ref.cell{j, k} == Cd.Ref.local{i} : Cd.Ref}, h0)
    case Cd.Ref.cell{j, k} Cd.Ref.const{l, h1} h0: K.ff({Cd.Ref.cell{j, k} == Cd.Ref.const{l, h1} : Cd.Ref}, h0)
    case Cd.Ref.cell{j, k} Cd.Ref.reg{i} h0: K.ff({Cd.Ref.cell{j, k} == Cd.Ref.reg{i} : Cd.Ref}, h0)
    case Cd.Ref.cell{j, k} Cd.Ref.any{} h0: K.ff({Cd.Ref.cell{j, k} == Cd.Ref.any{} : Cd.Ref}, h0)
    case Cd.Ref.reg{i} Cd.Ref.local{j} h0: K.ff({Cd.Ref.reg{i} == Cd.Ref.local{j} : Cd.Ref}, h0)
    case Cd.Ref.reg{i} Cd.Ref.const{l, h1} h0: K.ff({Cd.Ref.reg{i} == Cd.Ref.const{l, h1} : Cd.Ref}, h0)
    case Cd.Ref.reg{i} Cd.Ref.cell{j, k} h0: K.ff({Cd.Ref.reg{i} == Cd.Ref.cell{j, k} : Cd.Ref}, h0)
    case Cd.Ref.reg{i} Cd.Ref.any{} h0: K.ff({Cd.Ref.reg{i} == Cd.Ref.any{} : Cd.Ref}, h0)
    case Cd.Ref.any{} Cd.Ref.local{j} h0: K.ff({Cd.Ref.any{} == Cd.Ref.local{j} : Cd.Ref}, h0)
    case Cd.Ref.any{} Cd.Ref.const{l, h1} h0: K.ff({Cd.Ref.any{} == Cd.Ref.const{l, h1} : Cd.Ref}, h0)
    case Cd.Ref.any{} Cd.Ref.cell{j, k} h0: K.ff({Cd.Ref.any{} == Cd.Ref.cell{j, k} : Cd.Ref}, h0)
    case Cd.Ref.any{} Cd.Ref.reg{j} h0: K.ff({Cd.Ref.any{} == Cd.Ref.reg{j} : Cd.Ref}, h0)

# Program-level label hypotheses
# ------------------------------

def LabelsInj(n: Re.Nums) -> Type:
  match n:
    case Re.Nums{_, ls, +ms}:
      @+j: Re.Bs() -> @+k: Re.Bs() -> @+x: U32 ->
        {Lk.Label.of(j, ls) == x : U32} ->
        {Lk.Label.of(k, ls) == x : U32} ->
        {U32.is_lt(63, x) == True{} : Bool} ->
        {j == k : Re.Bs()}

def BoolsOk(n: Re.Nums) -> Data:
  match n:
    case Re.Nums{_, ls, +ms}:
      K.P2({Lk.Label.of(Nt.Name.bool(False{}), ls) == 64 : U32},
           {Lk.Label.of(Nt.Name.bool(True{}), ls) == 65 : U32})

def TestOk(+n: Re.Nums, o: Nt.Test) -> Data:
  match o:
    case Nt.Test.ctor{k}: Re.Label(n, k)
    case Nt.Test.exact{k, _}: Re.Label(n, k)
    case Nt.Test.lab{k}: Re.Label(n, k)
    case Nt.Test.num{Nt.Num.word{m}}: {Nat.is_le(m, Nms.n32()) == True{} : Bool}
    case _: Unit

# Bridge O.Right(_, 7n) <-> Wp.Right7(_) and Ma.Op.near simplifications
# ---------------------------------------------------------------------

def right7.eq(x: U32) -> {O.Right(x, 7n) == Wp.Right7(x) : U32}:
  match x:
    case U32{_}: {==}

def high.kind(+k: U32, +f: U32, +hk: {N.fits(Nms.n25(), U32.to_nat(k)) == True{} : Bool}, +hf: {N.fits(7n, U32.to_nat(f)) == True{} : Bool}) ->
  {O.Right(Wo.High(k, f), 7n) == k : U32}:
  Equal.trans(U32, O.Right(Wo.High(k, f), 7n), Wp.Right7(Wo.High(k, f)), k, right7.eq(Wo.High(k, f)), Wp.high.kind(k, f, hk, hf))

def shape.kind(+hi: U32, +k: U32, +f: U32, hs: Wp.HiShape(hi, k, f)) -> {O.Right(hi, 7n) == k : U32}:
  Equal.trans(U32, O.Right(hi, 7n), Wp.Right7(hi), k, right7.eq(hi), Wp.shape.kind(hi, k, f, hs))

def near.zero(+x1: U32, +x2: U32, +c: U32) ->
  {TestVal(Ma.Op.near{}, x1, x2, 0, c) == (U32.is_eq(x2, c) && U32.is_lt(x1, 4294967295)) : Bool}:
  %Equal.sym(Bool, U32.is_lt(x1, 0), False{}, Wp.u32.lt.zero(x1)) :
    {(U32.is_eq(U32.sub(U32.sub(x2, c), Me.Bit(_)), 0) && U32.is_ne(U32.sub(x1, 0), 4294967295)) == (U32.is_eq(x2, c) && U32.is_lt(x1, 4294967295)) : Bool}
  %Equal.sym(U32, U32.sub(U32.sub(x2, c), 0), U32.sub(x2, c), H.u32.sub.zero(U32.sub(x2, c))) :
    {(U32.is_eq(_, 0) && U32.is_ne(U32.sub(x1, 0), 4294967295)) == (U32.is_eq(x2, c) && U32.is_lt(x1, 4294967295)) : Bool}
  %Equal.sym(U32, U32.sub(x1, 0), x1, H.u32.sub.zero(x1)) :
    {(U32.is_eq(U32.sub(x2, c), 0) && U32.is_ne(_, 4294967295)) == (U32.is_eq(x2, c) && U32.is_lt(x1, 4294967295)) : Bool}
  %Equal.sym(Bool, U32.is_eq(U32.sub(x2, c), 0), U32.is_eq(x2, c), Wp.sub.eq.zero(x2, c)) :
    {(_ && U32.is_ne(x1, 4294967295)) == (U32.is_eq(x2, c) && U32.is_lt(x1, 4294967295)) : Bool}
  %Equal.sym(Bool, U32.is_ne(x1, 4294967295), U32.is_lt(x1, 4294967295), Wp.u32.ne.max.lt(x1)) :
    {(U32.is_eq(x2, c) && _) == (U32.is_eq(x2, c) && U32.is_lt(x1, 4294967295)) : Bool}
  {==}

def near.one.if(b: Bool, +x1: U32, +x2: U32, +c: U32, +e: {U32.is_eq(x1, 0) == b : Bool}) ->
  {TestVal(Ma.Op.near{}, x1, x2, 1, c) == (U32.is_eq(x2, c) && Bool.not(b)) : Bool}:
  match b e:
    case True{} e0:
      %Equal.sym(U32, x1, 0, Q.eq.of(x1, 0, e0)) :
        {(U32.is_eq(U32.sub(U32.sub(x2, c), Me.Bit(U32.is_lt(_, 1))), 0) && U32.is_ne(U32.sub(_, 1), 4294967295)) == (U32.is_eq(x2, c) && False{}) : Bool}
      Equal.trans(Bool, U32.is_eq(U32.sub(U32.sub(x2, c), 1), 0) && False{}, False{}, U32.is_eq(x2, c) && False{},
        K.and.f(U32.is_eq(U32.sub(U32.sub(x2, c), 1), 0)), Equal.sym(Bool, U32.is_eq(x2, c) && False{}, False{}, K.and.f(U32.is_eq(x2, c))))
    case False{} +e0:
      %Equal.sym(Bool, U32.is_lt(x1, 1), False{}, Equal.trans(Bool, U32.is_lt(x1, 1), U32.is_eq(x1, 0), False{}, Wp.u32.lt.one.eq(x1), e0)) :
        {(U32.is_eq(U32.sub(U32.sub(x2, c), Me.Bit(_)), 0) && U32.is_ne(U32.sub(x1, 1), 4294967295)) == (U32.is_eq(x2, c) && True{}) : Bool}
      %Equal.sym(U32, U32.sub(U32.sub(x2, c), 0), U32.sub(x2, c), H.u32.sub.zero(U32.sub(x2, c))) :
        {(U32.is_eq(_, 0) && U32.is_ne(U32.sub(x1, 1), 4294967295)) == (U32.is_eq(x2, c) && True{}) : Bool}
      %Equal.sym(Bool, U32.is_eq(U32.sub(x2, c), 0), U32.is_eq(x2, c), Wp.sub.eq.zero(x2, c)) :
        {(_ && U32.is_ne(U32.sub(x1, 1), 4294967295)) == (U32.is_eq(x2, c) && True{}) : Bool}
      %Equal.sym(Bool, U32.is_ne(U32.sub(x1, 1), 4294967295), True{}, Wp.sub1.ne.max(x1, e0)) :
        {(U32.is_eq(x2, c) && _) == (U32.is_eq(x2, c) && True{}) : Bool}
      {==}

def near.one(+x1: U32, +x2: U32, +c: U32) -> {TestVal(Ma.Op.near{}, x1, x2, 1, c) == (U32.is_eq(x2, c) && U32.is_ne(x1, 0)) : Bool}:
  near.one.if(U32.is_eq(x1, 0), x1, x2, c, {==})

# Label equality under LabelsInj & RefOk rewrite helpers
# ------------------------------------------------------

def label.eq.ne(c: Bool, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +j: Re.Bs(), +k: Re.Bs(), +xj: U32, +xk: U32,
  hinj: LabelsInj(Re.Nums{ps, ls, ms}), gj: {Lk.Label.of(j, ls) == xj : U32}, gk: {Lk.Label.of(k, ls) == xk : U32},
  h63k: {U32.is_lt(63, xk) == True{} : Bool}, eb: {Sd.Name.is_eq(j, k) == False{} : Bool}, ec: {U32.is_eq(xj, xk) == c : Bool}) ->
  {c == False{} : Bool}:
  match c ec:
    case False{} _: {==}
    case True{} ec0:
      +ejk = hinj(j)(k)(xk)((%Q.eq.of(xj, xk, ec0) : {Lk.Label.of(j, ls) == _ : U32}; gj))(gk)(h63k)
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, Sd.Name.is_eq(k, k), False{},
        Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Nmp.name.refl(k)), (%ejk : {Sd.Name.is_eq(_, k) == False{} : Bool}; eb)))

def label.eq.if(b: Bool, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +j: Re.Bs(), +k: Re.Bs(), +xj: U32, +xk: U32,
  hinj: LabelsInj(Re.Nums{ps, ls, ms}), gj: {Lk.Label.of(j, ls) == xj : U32}, gk: {Lk.Label.of(k, ls) == xk : U32},
  h63k: {U32.is_lt(63, xk) == True{} : Bool}, eb: {Sd.Name.is_eq(j, k) == b : Bool}) -> {U32.is_eq(xj, xk) == b : Bool}:
  match b eb:
    case True{} eb0:
      +ex = Equal.trans(U32, xj, Lk.Label.of(k, ls), xk, Equal.sym(U32, Lk.Label.of(k, ls), xj, (%Nmp.name.eq(j, k, eb0) : {Lk.Label.of(_, ls) == xj : U32}; gj)), gk)
      %Equal.sym(U32, xj, xk, ex) : {U32.is_eq(_, xk) == True{} : Bool}
      Q.eq.same(xk)
    case False{} eb0: label.eq.ne(U32.is_eq(xj, xk), ps, ls, ms, j, k, xj, xk, hinj, gj, gk, h63k, eb0, {==})

def label.eq(n: Re.Nums, +j: Re.Bs(), +k: Re.Bs(), +xj: U32, +xk: U32,
  hinj: LabelsInj(n), hj: Re.Label.at(n, j, xj), hk: Re.Label.at(n, k, xk)) -> {U32.is_eq(xj, xk) == Sd.Name.is_eq(j, k) : Bool}:
  match n hinj hj hk:
    case Re.Nums{+ps, +ls, +ms} hinj0 Tuple{+gj, _} Tuple{+gk, Tuple{+h63k, _}}:
      label.eq.if(Sd.Name.is_eq(j, k), ps, ls, ms, j, k, xj, xk, hinj0, gj, gk, h63k, {==})

def num.label(n: Re.Nums, +k: Re.Bs(), +xk: U32, hl: Re.Label.at(n, k, xk)) -> {Re.Number(n, Cd.Word32.label{k}) == xk : U32}:
  match n hl:
    case Re.Nums{_, _, _} Tuple{eg, _}: eg

def num.k(n: Re.Nums, +v: U32) -> {Re.Number(n, Cd.Word32.k{v}) == v : U32}:
  match n:
    case Re.Nums{_, _, _}: {==}

def num.high(n: Re.Nums, +k: Re.Bs(), +xk: U32, +fl: U32, hl: Re.Label.at(n, k, xk)) ->
  {Re.Number(n, Cd.Word32.high{k, fl}) == Wo.High(xk, fl) : U32}:
  match n hl:
    case Re.Nums{_, +ls, +ms} Tuple{eg, _}: Equal.cong(U32, U32, m => U32.or(U32.shln(m, 7n), fl), Lk.Label.of(k, ls), xk, eg)

def val.xy(+o: Ma.Op, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32, hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {TestVal(o, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Ref.lo(n, rx, x1, y1, ry), Ref.hi(n, rx, x2, y2, ry)) == TestVal(o, x1, x2, y1, y2) : Bool}:
  (elx, hr1) = hr
  (ehx, hr2) = hr1
  (ely, ehy) = hr2
  %Equal.sym(U32, Ref.lo(n, rx, x1, y1, rx), x1, elx) : {TestVal(o, _, Ref.hi(n, rx, x2, y2, rx), Ref.lo(n, rx, x1, y1, ry), Ref.hi(n, rx, x2, y2, ry)) == TestVal(o, x1, x2, y1, y2) : Bool}
  %Equal.sym(U32, Ref.hi(n, rx, x2, y2, rx), x2, ehx) : {TestVal(o, x1, _, Ref.lo(n, rx, x1, y1, ry), Ref.hi(n, rx, x2, y2, ry)) == TestVal(o, x1, x2, y1, y2) : Bool}
  %Equal.sym(U32, Ref.lo(n, rx, x1, y1, ry), y1, ely) : {TestVal(o, x1, x2, _, Ref.hi(n, rx, x2, y2, ry)) == TestVal(o, x1, x2, y1, y2) : Bool}
  %Equal.sym(U32, Ref.hi(n, rx, x2, y2, ry), y2, ehy) : {TestVal(o, x1, x2, y1, _) == TestVal(o, x1, x2, y1, y2) : Bool}
  {==}

def val.xk(+o: Ma.Op, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +l: Cd.Word32, +h: Cd.Word32, hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {TestVal(o, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Re.Number(n, l), Re.Number(n, h)) == TestVal(o, x1, x2, Re.Number(n, l), Re.Number(n, h)) : Bool}:
  (elx, hr1) = hr
  (ehx, _) = hr1
  %Equal.sym(U32, Ref.lo(n, rx, x1, y1, rx), x1, elx) : {TestVal(o, _, Ref.hi(n, rx, x2, y2, rx), Re.Number(n, l), Re.Number(n, h)) == TestVal(o, x1, x2, Re.Number(n, l), Re.Number(n, h)) : Bool}
  %Equal.sym(U32, Ref.hi(n, rx, x2, y2, rx), x2, ehx) : {TestVal(o, x1, _, Re.Number(n, l), Re.Number(n, h)) == TestVal(o, x1, x2, Re.Number(n, l), Re.Number(n, h)) : Bool}
  {==}

def val.xkk(+o: Ma.Op, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +k1: U32, +k2: U32, hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {TestVal(o, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Re.Number(n, Cd.Word32.k{k1}), Re.Number(n, Cd.Word32.k{k2})) == TestVal(o, x1, x2, k1, k2) : Bool}:
  (elx, hr1) = hr
  (ehx, _) = hr1
  %Equal.sym(U32, Re.Number(n, Cd.Word32.k{k1}), k1, num.k(n, k1)) : {TestVal(o, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), _, Re.Number(n, Cd.Word32.k{k2})) == TestVal(o, x1, x2, k1, k2) : Bool}
  %Equal.sym(U32, Re.Number(n, Cd.Word32.k{k2}), k2, num.k(n, k2)) : {TestVal(o, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), k1, _) == TestVal(o, x1, x2, k1, k2) : Bool}
  %Equal.sym(U32, Ref.lo(n, rx, x1, y1, rx), x1, elx) : {TestVal(o, _, Ref.hi(n, rx, x2, y2, rx), k1, k2) == TestVal(o, x1, x2, k1, k2) : Bool}
  %Equal.sym(U32, Ref.hi(n, rx, x2, y2, rx), x2, ehx) : {TestVal(o, x1, _, k1, k2) == TestVal(o, x1, x2, k1, k2) : Bool}
  {==}

def val.ykk(+o: Ma.Op, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +k1: U32, +k2: U32, hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {TestVal(o, Ref.lo(n, rx, x1, y1, ry), Ref.hi(n, rx, x2, y2, ry), Re.Number(n, Cd.Word32.k{k1}), Re.Number(n, Cd.Word32.k{k2})) == TestVal(o, y1, y2, k1, k2) : Bool}:
  (_, hr1) = hr
  (_, hr2) = hr1
  (ely, ehy) = hr2
  %Equal.sym(U32, Re.Number(n, Cd.Word32.k{k1}), k1, num.k(n, k1)) : {TestVal(o, Ref.lo(n, rx, x1, y1, ry), Ref.hi(n, rx, x2, y2, ry), _, Re.Number(n, Cd.Word32.k{k2})) == TestVal(o, y1, y2, k1, k2) : Bool}
  %Equal.sym(U32, Re.Number(n, Cd.Word32.k{k2}), k2, num.k(n, k2)) : {TestVal(o, Ref.lo(n, rx, x1, y1, ry), Ref.hi(n, rx, x2, y2, ry), k1, _) == TestVal(o, y1, y2, k1, k2) : Bool}
  %Equal.sym(U32, Ref.lo(n, rx, x1, y1, ry), y1, ely) : {TestVal(o, _, Ref.hi(n, rx, x2, y2, ry), k1, k2) == TestVal(o, y1, y2, k1, k2) : Bool}
  %Equal.sym(U32, Ref.hi(n, rx, x2, y2, ry), y2, ehy) : {TestVal(o, y1, _, k1, k2) == TestVal(o, y1, y2, k1, k2) : Bool}
  {==}

def step1.xy(+o: Ma.Op, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32, hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{o, rx, ry}]) == TestVal(o, x1, x2, y1, y2) : Bool}:
  Equal.trans(Bool,
    TestVal(o, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Ref.lo(n, rx, x1, y1, ry), Ref.hi(n, rx, x2, y2, ry)) && True{},
    TestVal(o, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Ref.lo(n, rx, x1, y1, ry), Ref.hi(n, rx, x2, y2, ry)),
    TestVal(o, x1, x2, y1, y2),
    K.and.t(TestVal(o, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Ref.lo(n, rx, x1, y1, ry), Ref.hi(n, rx, x2, y2, ry))),
    val.xy(o, n, rx, ry, x1, x2, y1, y2, hr))

def step1.xk(+o: Ma.Op, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +l: Cd.Word32, +h: Cd.Word32, hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{o, rx, Cd.Ref.const{l, h}}]) == TestVal(o, x1, x2, Re.Number(n, l), Re.Number(n, h)) : Bool}:
  Equal.trans(Bool,
    TestVal(o, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Re.Number(n, l), Re.Number(n, h)) && True{},
    TestVal(o, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Re.Number(n, l), Re.Number(n, h)),
    TestVal(o, x1, x2, Re.Number(n, l), Re.Number(n, h)),
    K.and.t(TestVal(o, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Re.Number(n, l), Re.Number(n, h))),
    val.xk(o, n, rx, ry, x1, x2, y1, y2, l, h, hr))

def step1.xkk(+o: Ma.Op, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +k1: U32, +k2: U32, hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{o, rx, Cd.Ref.const{Cd.Word32.k{k1}, Cd.Word32.k{k2}}}]) == TestVal(o, x1, x2, k1, k2) : Bool}:
  Equal.trans(Bool,
    TestVal(o, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Re.Number(n, Cd.Word32.k{k1}), Re.Number(n, Cd.Word32.k{k2})) && True{},
    TestVal(o, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Re.Number(n, Cd.Word32.k{k1}), Re.Number(n, Cd.Word32.k{k2})),
    TestVal(o, x1, x2, k1, k2),
    K.and.t(TestVal(o, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Re.Number(n, Cd.Word32.k{k1}), Re.Number(n, Cd.Word32.k{k2}))),
    val.xkk(o, n, rx, ry, x1, x2, y1, y2, k1, k2, hr))

def step1.xkw(+o: Ma.Op, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +k1: U32, +w2: Cd.Word32, hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{o, rx, Cd.Ref.const{Cd.Word32.k{k1}, w2}}]) == TestVal(o, x1, x2, k1, Re.Number(n, w2)) : Bool}:
  %num.k(n, k1) : {StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{o, rx, Cd.Ref.const{Cd.Word32.k{k1}, w2}}]) == TestVal(o, x1, x2, _, Re.Number(n, w2)) : Bool}
  step1.xk(o, n, rx, ry, x1, x2, y1, y2, Cd.Word32.k{k1}, w2, hr)

def step1.xwk(+o: Ma.Op, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +w1: Cd.Word32, +k2: U32, hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{o, rx, Cd.Ref.const{w1, Cd.Word32.k{k2}}}]) == TestVal(o, x1, x2, Re.Number(n, w1), k2) : Bool}:
  %num.k(n, k2) : {StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{o, rx, Cd.Ref.const{w1, Cd.Word32.k{k2}}}]) == TestVal(o, x1, x2, Re.Number(n, w1), _) : Bool}
  step1.xk(o, n, rx, ry, x1, x2, y1, y2, w1, Cd.Word32.k{k2}, hr)

# Ptr.flags and Low8 bridges to Targets/shared/proofs/word.bend
# -------------------------------------------------------------

def ptr.flags.eq(+d: Bool, +u: Bool, +m: Nat, +hm: {Nat.is_lt(m, Nms.n16()) == True{} : Bool}) ->
  {Cd.Ptr.flags(d, u, m) == U32{Wp.Pad7(Wp.Flags7(N.from(4n, m), d, u))} : U32}:
  %Equal.sym(U32, U32.from_nat(m), U32{Wp.Pad4(N.from(4n, m))}, Wp.u32.pad4(m, Wp.nat.lt16.fits(m, hm))) :
    {U32.or(32, U32.or(Bool.pick(U32, d, 16, 0), U32.or(Bool.pick(U32, u, 64, 0), _))) == U32{Wp.Pad7(Wp.Flags7(N.from(4n, m), d, u))} : U32}
  Wp.ptr.flags.cat(d, u, N.from(4n, m))

def ptr.flags.fits(+d: Bool, +u: Bool, +m: Nat, +hm: {Nat.is_lt(m, Nms.n16()) == True{} : Bool}) ->
  {N.fits(7n, U32.to_nat(Cd.Ptr.flags(d, u, m))) == True{} : Bool}:
  %Equal.sym(U32, Cd.Ptr.flags(d, u, m), U32{Wp.Pad7(Wp.Flags7(N.from(4n, m), d, u))}, ptr.flags.eq(d, u, m, hm)) : {N.fits(7n, U32.to_nat(_)) == True{} : Bool}
  Wp.pad7.fits(Wp.Flags7(N.from(4n, m), d, u))

def ptr.flags.and32(+d: Bool, +u: Bool, +m: Nat, +hm: {Nat.is_lt(m, Nms.n16()) == True{} : Bool}) ->
  {U32.and(Cd.Ptr.flags(d, u, m), 32) == 32 : U32}:
  %Equal.sym(U32, Cd.Ptr.flags(d, u, m), U32{Wp.Pad7(Wp.Flags7(N.from(4n, m), d, u))}, ptr.flags.eq(d, u, m, hm)) : {U32.and(_, 32) == 32 : U32}
  Wp.flags7.and32(d, u, N.from(4n, m))

def ptr.flags.and16(+d: Bool, +u: Bool, +m: Nat, +hm: {Nat.is_lt(m, Nms.n16()) == True{} : Bool}) ->
  {U32.is_eq(U32.and(Cd.Ptr.flags(d, u, m), 16), 16) == d : Bool}:
  %Equal.sym(U32, Cd.Ptr.flags(d, u, m), U32{Wp.Pad7(Wp.Flags7(N.from(4n, m), d, u))}, ptr.flags.eq(d, u, m, hm)) : {U32.is_eq(U32.and(_, 16), 16) == d : Bool}
  Wp.flags7.and16(d, u, N.from(4n, m))

def ptr.flags.and64(+d: Bool, +u: Bool, +m: Nat, +hm: {Nat.is_lt(m, Nms.n16()) == True{} : Bool}) ->
  {U32.is_eq(U32.and(Cd.Ptr.flags(d, u, m), 64), 64) == u : Bool}:
  %Equal.sym(U32, Cd.Ptr.flags(d, u, m), U32{Wp.Pad7(Wp.Flags7(N.from(4n, m), d, u))}, ptr.flags.eq(d, u, m, hm)) : {U32.is_eq(U32.and(_, 64), 64) == u : Bool}
  Wp.flags7.and64(d, u, N.from(4n, m))

def ptr.flags.and47(+d: Bool, +u: Bool, +m: Nat, +hm: {Nat.is_lt(m, Nms.n16()) == True{} : Bool}) ->
  {U32.and(Cd.Ptr.flags(d, u, m), 47) == U32.or(32, U32.from_nat(m)) : U32}:
  %Equal.sym(U32, Cd.Ptr.flags(d, u, m), U32{Wp.Pad7(Wp.Flags7(N.from(4n, m), d, u))}, ptr.flags.eq(d, u, m, hm)) :
    {U32.and(_, 47) == U32.or(32, U32.from_nat(m)) : U32}
  %Equal.sym(U32, U32.from_nat(m), U32{Wp.Pad4(N.from(4n, m))}, Wp.u32.pad4(m, Wp.nat.lt16.fits(m, hm))) :
    {U32.and(U32{Wp.Pad7(Wp.Flags7(N.from(4n, m), d, u))}, 47) == U32.or(32, _) : U32}
  %Equal.sym(U32, U32.or(32, U32{Wp.Pad4(N.from(4n, m))}), U32{Wp.Pad7(Wp.Flags7(N.from(4n, m), False{}, False{}))}, Wp.or32.pad4(N.from(4n, m))) :
    {U32.and(U32{Wp.Pad7(Wp.Flags7(N.from(4n, m), d, u))}, 47) == _ : U32}
  Wp.flags7.and47(d, u, N.from(4n, m))

def ptr.flags.ne16(+d: Bool, +u: Bool, +m: Nat, +hm: {Nat.is_lt(m, Nms.n16()) == True{} : Bool}) ->
  {U32.is_eq(Cd.Ptr.flags(d, u, m), 16) == False{} : Bool}:
  %Equal.sym(U32, Cd.Ptr.flags(d, u, m), U32{Wp.Pad7(Wp.Flags7(N.from(4n, m), d, u))}, ptr.flags.eq(d, u, m, hm)) : {U32.is_eq(_, 16) == False{} : Bool}
  Wp.flags7.ne16(d, u, N.from(4n, m))

def ptr.flags.and63.ne16(+d: Bool, +u: Bool, +m: Nat, +hm: {Nat.is_lt(m, Nms.n16()) == True{} : Bool}) ->
  {U32.is_eq(U32.and(Cd.Ptr.flags(d, u, m), 63), 16) == False{} : Bool}:
  %Equal.sym(U32, Cd.Ptr.flags(d, u, m), U32{Wp.Pad7(Wp.Flags7(N.from(4n, m), d, u))}, ptr.flags.eq(d, u, m, hm)) : {U32.is_eq(U32.and(_, 63), 16) == False{} : Bool}
  Wp.flags7.and63.ne16(d, u, N.from(4n, m))

def low8.ne.max(+a: Nat) -> {U32.is_eq(Cd.Low8(a), 4294967295) == False{} : Bool}:
  Wp.shl.ne.max(U32.shl(U32.shl(U32.from_nat(a))))

# Re.Whole unpackers & universal word-shape classifier WdClass
# ------------------------------------------------------------

def label.at.gt63(n: Re.Nums, +k: Re.Bs(), +x: U32, h: Re.Label.at(n, k, x)) -> {U32.is_lt(63, x) == True{} : Bool}:
  match n h:
    case Re.Nums{_, _, _} Tuple{_, Tuple{h63, _}}: h63

def label.at.lt24(n: Re.Nums, +k: Re.Bs(), +x: U32, h: Re.Label.at(n, k, x)) -> {U32.is_lt(x, 16777216) == True{} : Bool}:
  match n h:
    case Re.Nums{_, _, _} Tuple{_, Tuple{_, h24}}: h24

def whole.fit(+n: Re.Nums, +w: Nt.Wd, +lo: U32, +hi: U32, hw: Re.Whole(n, w, lo, hi)) -> {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}:
  (hw1, _) = hw
  (hf, _) = hw1
  hf

def whole.lo.eq(+n: Re.Nums, +w: Nt.Wd, +lo: U32, +hi: U32, +v: U32,
  hw: Re.Whole(n, w, lo, hi), ev: {Re.Lo(n, Cd.Wd.ref(w)) == Re.Number(n, Cd.Word32.k{v}) : U32}) -> {lo == v : U32}:
  (_, hw2) = hw
  (elo, _) = hw2
  Equal.trans(U32, lo, Re.Number(n, Cd.Word32.k{v}), v, Equal.trans(U32, lo, Re.Lo(n, Cd.Wd.ref(w)), Re.Number(n, Cd.Word32.k{v}), elo, ev), num.k(n, v))

def whole.hi.eq(+n: Re.Nums, +w: Nt.Wd, +lo: U32, +hi: U32, +v: U32,
  hw: Re.Whole(n, w, lo, hi), ev: {Re.Hi(n, Cd.Wd.ref(w)) == Re.Number(n, Cd.Word32.k{v}) : U32}) -> {hi == v : U32}:
  (_, hw2) = hw
  (_, ehi) = hw2
  Equal.trans(U32, hi, Re.Number(n, Cd.Word32.k{v}), v, Equal.trans(U32, hi, Re.Hi(n, Cd.Wd.ref(w)), Re.Number(n, Cd.Word32.k{v}), ehi, ev), num.k(n, v))

def whole.const.shape(+n: Re.Nums, +w: Nt.Wd, +lo: U32, +hi: U32, +k: U32, +f: U32,
  hw: Re.Whole(n, w, lo, hi), ev: {Re.Hi(n, Cd.Wd.ref(w)) == Re.Number(n, Cd.Word32.k{Wo.High(k, f)}) : U32},
  hk: {N.fits(Nms.n25(), U32.to_nat(k)) == True{} : Bool}, hf: {N.fits(7n, U32.to_nat(f)) == True{} : Bool}) -> Wp.HiShape(hi, k, f):
  (whole.hi.eq(n, w, lo, hi, Wo.High(k, f), hw, ev), (hk, hf))

def whole.label.at.of(+n: Re.Nums, +k: Re.Bs(), +fl: U32, +hi: U32,
  hl0: Re.Label(n, k), +hfl: {N.fits(7n, U32.to_nat(fl)) == True{} : Bool},
  +ehi: {hi == Re.Number(n, Cd.Word32.high{k, fl}) : U32}) -> Re.Label.at(n, k, O.Right(hi, 7n)):
  (+xk, +hl) = hl0
  +ehi2 = Equal.trans(U32, hi, Re.Number(n, Cd.Word32.high{k, fl}), Wo.High(xk, fl), ehi, num.high(n, k, xk, fl, hl))
  +hs : Wp.HiShape(hi, xk, fl) = (ehi2, (Wp.lt24.fits25(xk, label.at.lt24(n, k, xk, hl)), hfl))
  (%Equal.sym(U32, O.Right(hi, 7n), xk, shape.kind(hi, xk, fl, hs)) : Re.Label.at(n, k, _); hl)

def whole.label.shape.of(+n: Re.Nums, +k: Re.Bs(), +fl: U32, +hi: U32,
  hl0: Re.Label(n, k), +hfl: {N.fits(7n, U32.to_nat(fl)) == True{} : Bool},
  +ehi: {hi == Re.Number(n, Cd.Word32.high{k, fl}) : U32}) -> Wp.HiShape(hi, O.Right(hi, 7n), fl):
  (+xk, +hl) = hl0
  +ehi2 = Equal.trans(U32, hi, Re.Number(n, Cd.Word32.high{k, fl}), Wo.High(xk, fl), ehi, num.high(n, k, xk, fl, hl))
  +hs : Wp.HiShape(hi, xk, fl) = (ehi2, (Wp.lt24.fits25(xk, label.at.lt24(n, k, xk, hl)), hfl))
  (%Equal.sym(U32, O.Right(hi, 7n), xk, shape.kind(hi, xk, fl, hs)) : Wp.HiShape(hi, _, fl); hs)

def whole.ptr.ctor.gt0(+n: Re.Nums, +k: Re.Bs(), +m: Nat, +d: Bool, +a: Nat, +u: Bool, +lo: U32, +hi: U32,
  hw: Re.Whole(n, Nt.Wd.ptr{Nt.Cell.ctor{k, m}, d, a, u}, lo, hi)) -> {Nat.is_lt(0n, m) == True{} : Bool}:
  (hw1, _) = hw
  (_, hd) = hw1
  (_, hm) = hd
  (h0, _) = hm
  h0

def whole.ptr.ctor.lt16(+n: Re.Nums, +k: Re.Bs(), +m: Nat, +d: Bool, +a: Nat, +u: Bool, +lo: U32, +hi: U32,
  hw: Re.Whole(n, Nt.Wd.ptr{Nt.Cell.ctor{k, m}, d, a, u}, lo, hi)) -> {Nat.is_lt(m, Nms.n16()) == True{} : Bool}:
  (hw1, _) = hw
  (_, hd) = hw1
  (_, hm) = hd
  (_, h16) = hm
  h16

def whole.ptr.ctor.label(+n: Re.Nums, +k: Re.Bs(), +m: Nat, +d: Bool, +a: Nat, +u: Bool, +lo: U32, +hi: U32,
  hw: Re.Whole(n, Nt.Wd.ptr{Nt.Cell.ctor{k, m}, d, a, u}, lo, hi)) -> Re.Label.at(n, k, O.Right(hi, 7n)):
  (hw1, hw2) = hw
  (_, hd) = hw1
  (hl0, hm) = hd
  (_, h16) = hm
  (_, ehi) = hw2
  whole.label.at.of(n, k, Cd.Ptr.flags(d, u, m), hi, hl0, ptr.flags.fits(d, u, m, h16), ehi)

def whole.ptr.ctor.shape(+n: Re.Nums, +k: Re.Bs(), +m: Nat, +d: Bool, +a: Nat, +u: Bool, +lo: U32, +hi: U32,
  hw: Re.Whole(n, Nt.Wd.ptr{Nt.Cell.ctor{k, m}, d, a, u}, lo, hi)) -> Wp.HiShape(hi, O.Right(hi, 7n), Cd.Ptr.flags(d, u, m)):
  (hw1, hw2) = hw
  (_, hd) = hw1
  (hl0, hm) = hd
  (_, h16) = hm
  (_, ehi) = hw2
  whole.label.shape.of(n, k, Cd.Ptr.flags(d, u, m), hi, hl0, ptr.flags.fits(d, u, m, h16), ehi)

def whole.ctor.label(+n: Re.Nums, +k: Re.Bs(), +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.ctor{k}, lo, hi)) -> Re.Label.at(n, k, O.Right(hi, 7n)):
  (hw1, hw2) = hw
  (_, hl0) = hw1
  (_, ehi) = hw2
  whole.label.at.of(n, k, 16, hi, hl0, {==}, ehi)

def whole.ctor.shape(+n: Re.Nums, +k: Re.Bs(), +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.ctor{k}, lo, hi)) -> Wp.HiShape(hi, O.Right(hi, 7n), 16):
  (hw1, hw2) = hw
  (_, hl0) = hw1
  (_, ehi) = hw2
  whole.label.shape.of(n, k, 16, hi, hl0, {==}, ehi)

def whole.odd.label(+n: Re.Nums, +k: Re.Bs(), +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.odd{k}, lo, hi)) -> Re.Label.at(n, k, O.Right(hi, 7n)):
  (hw1, hw2) = hw
  (_, hl0) = hw1
  (_, ehi) = hw2
  whole.label.at.of(n, k, 0, hi, hl0, {==}, ehi)

def whole.odd.shape(+n: Re.Nums, +k: Re.Bs(), +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.odd{k}, lo, hi)) -> Wp.HiShape(hi, O.Right(hi, 7n), 0):
  (hw1, hw2) = hw
  (_, hl0) = hw1
  (_, ehi) = hw2
  whole.label.shape.of(n, k, 0, hi, hl0, {==}, ehi)

def whole.lab.label.go(+n: Re.Nums, +k: Re.Bs(), +lo: U32, +xk: U32, +hl: Re.Label.at(n, k, xk),
  elo: {lo == Re.Number(n, Cd.Word32.label{k}) : U32}) -> Re.Label.at(n, k, lo):
  %Equal.sym(U32, lo, xk, Equal.trans(U32, lo, Re.Number(n, Cd.Word32.label{k}), xk, elo, num.label(n, k, xk, hl))) : Re.Label.at(n, k, _)
  hl

def whole.lab.label(+n: Re.Nums, +k: Re.Bs(), +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.lab{k}, lo, hi)) -> Re.Label.at(n, k, lo):
  (hw1, hw2) = hw
  (_, hl0) = hw1
  (xk, hl) = hl0
  (elo, _) = hw2
  whole.lab.label.go(n, k, lo, xk, hl, elo)

def whole.word.le(+n: Re.Nums, +m: Nat, +w0: Word(m), +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.word{m, w0}, lo, hi)) ->
  {Nat.is_le(m, Nms.n32()) == True{} : Bool}:
  Wp.fit.ok(Nat.is_le(m, Nms.n32()), Nt.Wd.word{m, w0}, whole.fit(n, Nt.Wd.word{m, w0}, lo, hi, hw))

def whole.word.shape(+n: Re.Nums, +m: Nat, +w0: Word(m), +lo: U32, +hi: U32, +hw: Re.Whole(n, Nt.Wd.word{m, w0}, lo, hi)) ->
  Wp.HiShape(hi, Wo.Kind.word(m), 16):
  whole.const.shape(n, Nt.Wd.word{m, w0}, lo, hi, Wo.Kind.word(m), 16, hw, {==}, Wp.word.kind.fits25(m, whole.word.le(n, m, w0, lo, hi, hw)), {==})

def whole.arr.lt24(+n: Re.Nums, +a: Nat, +s: Nat, +k0: Nat, +u: Bool, +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.arr{a, s, k0, u}, lo, hi)) ->
  {U32.is_lt(U32.from_nat(Nt.Flat.code(s, k0)), 16777216) == True{} : Bool}:
  Wp.flat.code.lt24(s, k0, K.and.r(Nt.Nat.fits8(a), Nt.Flat.fits(s, k0), Wp.fit.ok(Nt.Nat.fits8(a) && Nt.Flat.fits(s, k0), Nt.Wd.arr{a, s, k0, u}, whole.fit(n, Nt.Wd.arr{a, s, k0, u}, lo, hi, hw))))

def whole.arr.shape(+n: Re.Nums, +a: Nat, +s: Nat, +k0: Nat, +u: Bool, +lo: U32, +hi: U32, +hw: Re.Whole(n, Nt.Wd.arr{a, s, k0, u}, lo, hi)) ->
  Wp.HiShape(hi, U32.or(16777216, U32.from_nat(Nt.Flat.code(s, k0))), Bool.pick(U32, u, 80, 16)):
  whole.const.shape(n, Nt.Wd.arr{a, s, k0, u}, lo, hi, U32.or(16777216, U32.from_nat(Nt.Flat.code(s, k0))), Bool.pick(U32, u, 80, 16), hw, {==},
    Wp.arr.kind.fits25(U32.from_nat(Nt.Flat.code(s, k0)), whole.arr.lt24(n, a, s, k0, u, lo, hi, hw)), Wp.arr.flags.fits(u))

def whole.hdr.fits(+n: Re.Nums, +m: Nat, +f: Nt.Fn, +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.hdr{m, f}, lo, hi)) -> {N.fits(Nms.n18(), m) == True{} : Bool}:
  (hw1, _) = hw
  (_, hm) = hw1
  hm

def whole.hdr.shape(+n: Re.Nums, +m: Nat, +f: Nt.Fn, +lo: U32, +hi: U32, +hw: Re.Whole(n, Nt.Wd.hdr{m, f}, lo, hi)) ->
  Wp.HiShape(hi, U32.or(15, U32.shln(U32.from_nat(m), 6n)), 0):
  whole.const.shape(n, Nt.Wd.hdr{m, f}, lo, hi, U32.or(15, U32.shln(U32.from_nat(m), 6n)), 0, hw, {==},
    Wp.lt24.fits25(U32.or(15, U32.shln(U32.from_nat(m), 6n)), Wp.hdr.kind.lt24(m, whole.hdr.fits(n, m, f, lo, hi, hw))), {==})

# Predicates for WdClass & Nv.wd.at.f reduction lemmas
# ----------------------------------------------------

def Wd.is_ptr(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.ptr{_, _, _, _}: True{}
    case _: False{}

def Wd.is_arr(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.arr{_, _, _, _}: True{}
    case _: False{}

def Wd.is_odd(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.odd{_}: True{}
    case _: False{}

def Wd.is_none(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.none{}: True{}
    case _: False{}

def Wd.small_k(w: Nt.Wd) -> Maybe<&2, U32>:
  match w:
    case Nt.Wd.ptr{Nt.Cell.pair{q}, _, _, _}: Some{Wo.Kind.pair(q)}
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _}: Some{9}
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _}: Some{10}
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _}: Some{11}
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _}: Some{12}
    case Nt.Wd.lab{_}: Some{5}
    case Nt.Wd.rfl{}: Some{2}
    case Nt.Wd.opq{}: Some{3}
    case Nt.Wd.nil{}: Some{4}
    case Nt.Wd.nat{_}: Some{16}
    case Nt.Wd.u32{_}: Some{17}
    case Nt.Wd.fun{_}: Some{10}
    case Nt.Wd.exp{_}: Some{11}
    case Nt.Wd.fwd{_}: Some{13}
    case _: None{}

def Wd.hi_ge18(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, _}: True{}
    case Nt.Wd.ctor{_}: True{}
    case Nt.Wd.odd{_}: True{}
    case Nt.Wd.word{_, _}: True{}
    case Nt.Wd.arr{_, _, _, _}: True{}
    case Nt.Wd.none{}: True{}
    case _: False{}

def Below18.go(sk: Maybe<&2, U32>, w: Nt.Wd, +a: U32, +c: U32, +hi: U32) -> Bool:
  match sk:
    case Some{k}: U32.is_lt(U32.sub(k, a), c)
    case None{}: Bool.pick(Bool, Wd.hi_ge18(w), False{}, U32.is_lt(U32.sub(O.Right(hi, 7n), a), c))

def Below18(+w: Nt.Wd, +a: U32, +c: U32, +hi: U32) -> Bool:
  Below18.go(Wd.small_k(w), w, a, c, hi)

def calc.is_ctor.not_arr(w: Nt.Wd, +y: Nt.Wd, h: {Wd.is_arr(w) == False{} : Bool}) ->
  {Nt.Test.calc(Nt.Test.is_ctor{}, w, y) == Some{Maybe.is_some(&2, Re.Bs(), Nt.Wd.label(w))} : Maybe<&2, Bool>}:
  Nv.wd.at.f(Nms.n17(), Maybe<&2, Bool>, w, w0 => Nt.Test.calc(Nt.Test.is_ctor{}, w0, y), w0 => Some{Maybe.is_some(&2, Re.Bs(), Nt.Wd.label(w0))},
    w0 => r => {Wd.is_arr(w0) == False{} : Bool} -> {r == Some{Maybe.is_some(&2, Re.Bs(), Nt.Wd.label(w0))} : Maybe<&2, Bool>},
    _ => _ => {==}, {==}, +a => +s => +k => +u => h0 => K.ft({Some{True{}} == Some{False{}} : Maybe<&2, Bool>}, h0))(h)

def calc.arr.not_arr(w: Nt.Wd, +y: Nt.Wd, h: {Wd.is_arr(w) == False{} : Bool}) ->
  {Nt.Test.calc(Nt.Test.arr{}, w, y) == Some{False{}} : Maybe<&2, Bool>}:
  Nv.wd.at.f(Nms.n17(), Maybe<&2, Bool>, w, w0 => Nt.Test.calc(Nt.Test.arr{}, w0, y), _ => Some{False{}},
    w0 => r => {Wd.is_arr(w0) == False{} : Bool} -> {r == Some{False{}} : Maybe<&2, Bool>},
    _ => _ => {==}, {==}, +a => +s => +k => +u => h0 => K.ft({Some{True{}} == Some{False{}} : Maybe<&2, Bool>}, h0))(h)

def calc.none.not_none(w: Nt.Wd, +y: Nt.Wd, h: {Wd.is_none(w) == False{} : Bool}) ->
  {Nt.Test.calc(Nt.Test.none{}, w, y) == Some{False{}} : Maybe<&2, Bool>}:
  Nv.wd.at.f(12n, Maybe<&2, Bool>, w, w0 => Nt.Test.calc(Nt.Test.none{}, w0, y), _ => Some{False{}},
    w0 => r => {Wd.is_none(w0) == False{} : Bool} -> {r == Some{False{}} : Maybe<&2, Bool>},
    _ => _ => {==}, {==}, h0 => K.ft({Some{True{}} == Some{False{}} : Maybe<&2, Bool>}, h0))(h)

def calc.exact.not_odd(+k: Re.Bs(), +m: Nat, w: Nt.Wd, +y: Nt.Wd, h: {Wd.is_odd(w) == False{} : Bool}) ->
  {Nt.Test.calc(Nt.Test.exact{k, m}, w, y) == Some{Nt.Label.is(Nt.Wd.label(w), k) && Nat.is_eq(m, Nt.Wd.count(w))} : Maybe<&2, Bool>}:
  Nv.wd.at.f(2n, Maybe<&2, Bool>, w, w0 => Nt.Test.calc(Nt.Test.exact{k, m}, w0, y),
    w0 => Some{Nt.Label.is(Nt.Wd.label(w0), k) && Nat.is_eq(m, Nt.Wd.count(w0))},
    w0 => r => {Wd.is_odd(w0) == False{} : Bool} -> {r == Some{Nt.Label.is(Nt.Wd.label(w0), k) && Nat.is_eq(m, Nt.Wd.count(w0))} : Maybe<&2, Bool>},
    _ => _ => {==}, {==}, +j => h0 => K.ft({Some{False{}} == Some{Nt.Label.is(Some{j}, k) && Nat.is_eq(m, 0n)} : Maybe<&2, Bool>}, h0))(h)

def calc.count.not_odd(+k: Re.Bs(), +m: Nat, w: Nt.Wd, +y: Nt.Wd, h: {Wd.is_odd(w) == False{} : Bool}) ->
  {Nt.Test.calc(Nt.Test.count{k, m}, w, y) == Nt.Test.count.if(Nt.Label.is(Nt.Wd.label(w), k), m, Nt.Wd.count(w)) : Maybe<&2, Bool>}:
  Nv.wd.at.f(2n, Maybe<&2, Bool>, w, w0 => Nt.Test.calc(Nt.Test.count{k, m}, w0, y),
    w0 => Nt.Test.count.if(Nt.Label.is(Nt.Wd.label(w0), k), m, Nt.Wd.count(w0)),
    w0 => r => {Wd.is_odd(w0) == False{} : Bool} -> {r == Nt.Test.count.if(Nt.Label.is(Nt.Wd.label(w0), k), m, Nt.Wd.count(w0)) : Maybe<&2, Bool>},
    _ => _ => {==}, {==}, +j => h0 => K.ft({Some{False{}} == Nt.Test.count.if(Nt.Label.is(Some{j}, k), m, 0n) : Maybe<&2, Bool>}, h0))(h)

def calc.ptr.eq(w: Nt.Wd, +y: Nt.Wd) -> {Nt.Test.calc(Nt.Test.ptr{}, w, y) == Some{Wd.is_ptr(w)} : Maybe<&2, Bool>}:
  Nv.wd.at.f(0n, Maybe<&2, Bool>, w, w0 => Nt.Test.calc(Nt.Test.ptr{}, w0, y), w0 => Some{Wd.is_ptr(w0)},
    w0 => r => {r == Some{Wd.is_ptr(w0)} : Maybe<&2, Bool>},
    _ => {==}, {==}, _ => _ => _ => _ => {==})

def eq.hi.false(+x1: U32, +x2: U32, +y1: U32, +y2: U32, h: {U32.is_eq(x2, y2) == False{} : Bool}) ->
  {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(x2, y2), False{}, h) : {(U32.is_eq(x1, y1) && _) == False{} : Bool}
  K.and.f(U32.is_eq(x1, y1))

def eq.lo.false(+x1: U32, +x2: U32, +y1: U32, +y2: U32, h: {U32.is_eq(x1, y1) == False{} : Bool}) ->
  {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(x1, y1), False{}, h) : {(_ && U32.is_eq(x2, y2)) == False{} : Bool}
  {==}

type WdClass<-n: Re.Nums, -w: Nt.Wd, -lo: U32, -hi: U32> is Data:
  WdClass.small{
    k: U32, f: U32, sh: Wp.HiShape(hi, k, f),
    h16: {U32.is_lt(k, 16) == True{} : Bool},
    hsort: {Nt.Wd.sort(w) == Nt.Sort.value{} : Nt.Sort},
    hlab: {Nt.Wd.label(w) == None{} : Maybe<&2, Re.Bs()>},
    hnum: {Nt.Wd.number(w) == None{} : Maybe<&2, Nt.Number>},
    hbit: {Nt.Wd.bit(w) == None{} : Maybe<&2, Bool>},
    hsk: {Wd.small_k(w) == Some{k} : Maybe<&2, U32>},
    hptr: {U32.is_eq(U32.and(f, 32), 32) == Wd.is_ptr(w) : Bool},
    hdat: {U32.is_eq(U32.and(f, 16), 16) == Nt.Wd.is_data(w) : Bool},
    huni: {U32.is_eq(U32.and(f, 64), 64) == Nt.Wd.u(w) : Bool},
    hna: {Wd.is_arr(w) == False{} : Bool},
    hno: {Wd.is_odd(w) == False{} : Bool},
    hnn: {Wd.is_none(w) == False{} : Bool}}
  WdClass.ptr_ctor{j: Re.Bs(), m: Nat, d: Bool, a: Nat, u: Bool, ew: {w == Nt.Wd.ptr{Nt.Cell.ctor{j, m}, d, a, u} : Nt.Wd}, hw: Re.Whole(n, Nt.Wd.ptr{Nt.Cell.ctor{j, m}, d, a, u}, lo, hi)}
  WdClass.ctor{j: Re.Bs(), ew: {w == Nt.Wd.ctor{j} : Nt.Wd}, hw: Re.Whole(n, Nt.Wd.ctor{j}, lo, hi)}
  WdClass.odd{j: Re.Bs(), ew: {w == Nt.Wd.odd{j} : Nt.Wd}, hw: Re.Whole(n, Nt.Wd.odd{j}, lo, hi)}
  WdClass.nat{m: Nat, ew: {w == Nt.Wd.nat{m} : Nt.Wd}, hw: Re.Whole(n, Nt.Wd.nat{m}, lo, hi)}
  WdClass.word{m: Nat, w0: Word(m), ew: {w == Nt.Wd.word{m, w0} : Nt.Wd}, hw: Re.Whole(n, Nt.Wd.word{m, w0}, lo, hi)}
  WdClass.u32{w0: Word(32n), ew: {w == Nt.Wd.u32{w0} : Nt.Wd}, hw: Re.Whole(n, Nt.Wd.u32{w0}, lo, hi)}
  WdClass.arr{a: Nat, s: Nat, k0: Nat, u: Bool, ew: {w == Nt.Wd.arr{a, s, k0, u} : Nt.Wd}, hw: Re.Whole(n, Nt.Wd.arr{a, s, k0, u}, lo, hi)}
  WdClass.none{ew: {w == Nt.Wd.none{} : Nt.Wd}, hw: Re.Whole(n, Nt.Wd.none{}, lo, hi)}
  WdClass.hdr{m: Nat, f: Nt.Fn, ew: {w == Nt.Wd.hdr{m, f} : Nt.Wd}, hw: Re.Whole(n, Nt.Wd.hdr{m, f}, lo, hi)}
  WdClass.fwd{a: Nat, ew: {w == Nt.Wd.fwd{a} : Nt.Wd}, hw: Re.Whole(n, Nt.Wd.fwd{a}, lo, hi)}
  WdClass.other{
    hsort: {Nt.Wd.sort(w) == Nt.Sort.other{} : Nt.Sort},
    hsk: {Wd.small_k(w) == None{} : Maybe<&2, U32>},
    hge: {Wd.hi_ge18(w) == False{} : Bool},
    hnn: {Wd.is_none(w) == False{} : Bool},
    hne: {TestVal(Ma.Op.eq{}, lo, hi, 4294967295, 4294967295) == False{} : Bool}}
  WdClass.raw{
    hsort: {Nt.Wd.sort(w) == Nt.Sort.raw{} : Nt.Sort},
    hsk: {Wd.small_k(w) == None{} : Maybe<&2, U32>},
    hge: {Wd.hi_ge18(w) == False{} : Bool}}

def small.ptr(+n: Re.Nums, +c: Nt.Cell, +d: Bool, +a: Nat, +u: Bool, +lo: U32, +hi: U32, +k: U32, +m: Nat,
  hw: Re.Whole(n, Nt.Wd.ptr{c, d, a, u}, lo, hi),
  ev: {Re.Hi(n, Cd.Wd.ref(Nt.Wd.ptr{c, d, a, u})) == Re.Number(n, Cd.Word32.k{Wo.High(k, Cd.Ptr.flags(d, u, m))}) : U32},
  +hk: {N.fits(Nms.n25(), U32.to_nat(k)) == True{} : Bool}, +h16: {U32.is_lt(k, 16) == True{} : Bool},
  +hm: {Nat.is_lt(m, Nms.n16()) == True{} : Bool},
  hlab: {Nt.Wd.label(Nt.Wd.ptr{c, d, a, u}) == None{} : Maybe<&2, Re.Bs()>},
  hsk: {Wd.small_k(Nt.Wd.ptr{c, d, a, u}) == Some{k} : Maybe<&2, U32>}) ->
  WdClass<n, Nt.Wd.ptr{c, d, a, u}, lo, hi>:
  WdClass.small{k, Cd.Ptr.flags(d, u, m), whole.const.shape(n, Nt.Wd.ptr{c, d, a, u}, lo, hi, k, Cd.Ptr.flags(d, u, m), hw, ev, hk, ptr.flags.fits(d, u, m, hm)),
    h16, {==}, hlab, {==}, {==}, hsk,
    Equal.cong(U32, Bool, v => U32.is_eq(v, 32), U32.and(Cd.Ptr.flags(d, u, m), 32), 32, ptr.flags.and32(d, u, m, hm)),
    ptr.flags.and16(d, u, m, hm), ptr.flags.and64(d, u, m, hm), {==}, {==}, {==}}

def whole.classify(+n: Re.Nums, w: Nt.Wd, +lo: U32, +hi: U32, hw: Re.Whole(n, w, lo, hi)) -> WdClass<n, w, lo, hi>:
  match w hw:
    case Nt.Wd.ptr{Nt.Cell.ctor{+j, +m}, +d, +a, +u} hw0: WdClass.ptr_ctor{j, m, d, a, u, {==}, hw0}
    case Nt.Wd.ptr{Nt.Cell.pair{+q}, +d, +a, +u} hw0: small.ptr(n, Nt.Cell.pair{q}, d, a, u, lo, hi, Wo.Kind.pair(q), 2n, hw0, {==}, Wp.kind.pair.fits(q), Wp.kind.pair.lt16(q), {==}, {==}, {==})
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +u} hw0: small.ptr(n, Nt.Cell.con{}, d, a, u, lo, hi, 9, 2n, hw0, {==}, {==}, {==}, {==}, {==}, {==})
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +u} hw0: small.ptr(n, Nt.Cell.fun{}, d, a, u, lo, hi, 10, 0n, hw0, {==}, {==}, {==}, {==}, {==}, {==})
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +u} hw0: small.ptr(n, Nt.Cell.exp{}, d, a, u, lo, hi, 11, 0n, hw0, {==}, {==}, {==}, {==}, {==}, {==})
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +u} hw0: small.ptr(n, Nt.Cell.frame{}, d, a, u, lo, hi, 12, 0n, hw0, {==}, {==}, {==}, {==}, {==}, {==})
    case Nt.Wd.lab{+j} hw0: WdClass.small{5, 16, whole.const.shape(n, Nt.Wd.lab{j}, lo, hi, 5, 16, hw0, {==}, {==}, {==}), {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}}
    case Nt.Wd.rfl{} hw0: WdClass.small{2, 16, whole.const.shape(n, Nt.Wd.rfl{}, lo, hi, 2, 16, hw0, {==}, {==}, {==}), {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}}
    case Nt.Wd.opq{} hw0: WdClass.small{3, 0, whole.const.shape(n, Nt.Wd.opq{}, lo, hi, 3, 0, hw0, {==}, {==}, {==}), {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}}
    case Nt.Wd.nil{} hw0: WdClass.small{4, 0, whole.const.shape(n, Nt.Wd.nil{}, lo, hi, 4, 0, hw0, {==}, {==}, {==}), {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}}
    case Nt.Wd.fun{+f} hw0: WdClass.small{10, 0, whole.const.shape(n, Nt.Wd.fun{f}, lo, hi, 10, 0, hw0, {==}, {==}, {==}), {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}}
    case Nt.Wd.exp{+f} hw0: WdClass.small{11, 0, whole.const.shape(n, Nt.Wd.exp{f}, lo, hi, 11, 0, hw0, {==}, {==}, {==}), {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}}
    case Nt.Wd.ctor{+j} hw0: WdClass.ctor{j, {==}, hw0}
    case Nt.Wd.odd{+j} hw0: WdClass.odd{j, {==}, hw0}
    case Nt.Wd.nat{+m} hw0: WdClass.nat{m, {==}, hw0}
    case Nt.Wd.word{+m, +w0} hw0: WdClass.word{m, w0, {==}, hw0}
    case Nt.Wd.u32{+w0} hw0: WdClass.u32{w0, {==}, hw0}
    case Nt.Wd.arr{+a, +s, +k0, +u} hw0: WdClass.arr{a, s, k0, u, {==}, hw0}
    case Nt.Wd.none{} hw0: WdClass.none{{==}, hw0}
    case Nt.Wd.hdr{+m, +f} hw0: WdClass.hdr{m, f, {==}, hw0}
    case Nt.Wd.fwd{+a} hw0: WdClass.fwd{a, {==}, hw0}
    case Nt.Wd.adr{+a} hw0: WdClass.other{{==}, {==}, {==}, {==}, eq.lo.false(lo, hi, 4294967295, 4294967295, (%Equal.sym(U32, lo, Cd.Low8(a), whole.lo.eq(n, Nt.Wd.adr{a}, lo, hi, Cd.Low8(a), hw0, {==})) : {U32.is_eq(_, 4294967295) == False{} : Bool}; low8.ne.max(a)))}
    case Nt.Wd.num{+m} hw0: WdClass.other{{==}, {==}, {==}, {==}, eq.hi.false(lo, hi, 4294967295, 4294967295, (%Equal.sym(U32, hi, 0, whole.hi.eq(n, Nt.Wd.num{m}, lo, hi, 0, hw0, {==})) : {U32.is_eq(_, 4294967295) == False{} : Bool}; {==}))}
    case Nt.Wd.slot{+a, +m} hw0: WdClass.other{{==}, {==}, {==}, {==}, eq.lo.false(lo, hi, 4294967295, 4294967295, (%Equal.sym(U32, lo, Cd.Low8(a), whole.lo.eq(n, Nt.Wd.slot{a, m}, lo, hi, Cd.Low8(a), hw0, {==})) : {U32.is_eq(_, 4294967295) == False{} : Bool}; low8.ne.max(a)))}
    case Nt.Wd.raw{_} _: WdClass.raw{{==}, {==}, {==}}
    case Nt.Wd.flat{_, _} _: WdClass.raw{{==}, {==}, {==}}

# Re.Is -> Re.Whole bridges (via Nv.wd.at.f2 on flat=18, raw=20)
# --------------------------------------------------------------

def is.to.whole(+n: Re.Nums, w: Nt.Wd, +lo: U32, +hi: U32, +o: Nt.Test, +y: Nt.Wd, +b: Bool,
  hw: Re.Is(n, w, lo, hi), hr: {Nt.Test.run(o, w, y) == Some{b} : Maybe<&2, Bool>}) -> Re.Whole(n, w, lo, hi):
  Nv.wd.at.f2(Nms.n18(), Nms.n20(), Data, w, w0 => Re.Is(n, w0, lo, hi), w0 => Re.Whole(n, w0, lo, hi),
    w0 => T => T -> {Nt.Test.run(o, w0, y) == Some{b} : Maybe<&2, Bool>} -> Re.Whole(n, w0, lo, hi),
    _ => hw0 => _ => hw0, {==},
    +ws => +ps => _ => hr0 => K.none.some(Bool, Re.Whole(n, Nt.Wd.flat{ws, ps}, lo, hi), b, (%Fit.raw.no(o) : {Nt.Test.run.if(_, Nt.Test.calc(o, Nt.Wd.flat{ws, ps}, y)) == Some{b} : Maybe<&2, Bool>}; hr0)),
    +bs => _ => hr0 => K.none.some(Bool, Re.Whole(n, Nt.Wd.raw{bs}, lo, hi), b, (%Fit.raw.no(o) : {Nt.Test.run.if(_, Nt.Test.calc(o, Nt.Wd.raw{bs}, y)) == Some{b} : Maybe<&2, Bool>}; hr0)))(hw)(hr)

def value.to.whole(+n: Re.Nums, w: Nt.Wd, +lo: U32, +hi: U32,
  hw: Re.Is(n, w, lo, hi), hs: {Nt.Wd.sort(w) == Nt.Sort.value{} : Nt.Sort}) -> Re.Whole(n, w, lo, hi):
  Nv.wd.at.f2(Nms.n18(), Nms.n20(), Data, w, w0 => Re.Is(n, w0, lo, hi), w0 => Re.Whole(n, w0, lo, hi),
    w0 => T => T -> {Nt.Wd.sort(w0) == Nt.Sort.value{} : Nt.Sort} -> Re.Whole(n, w0, lo, hi),
    _ => hw0 => _ => hw0, {==},
    +ws => +ps => _ => hs0 => K.ff(Re.Whole(n, Nt.Wd.flat{ws, ps}, lo, hi), Equal.cong(Nt.Sort, Bool, s => Nt.Sort.is_value(s), Nt.Sort.raw{}, Nt.Sort.value{}, hs0)),
    +bs => _ => hs0 => K.ff(Re.Whole(n, Nt.Wd.raw{bs}, lo, hi), Equal.cong(Nt.Sort, Bool, s => Nt.Sort.is_value(s), Nt.Sort.raw{}, Nt.Sort.value{}, hs0)))(hw)(hs)

# Soundness for Test.eq and Test.lt (Sort.other)
# ----------------------------------------------

def times2_3.cmp(+a: Nat, +b: Nat) -> {Nat.cmp(Q.times2(3n, a), Q.times2(3n, b)) == Nat.cmp(a, b) : Cmp}:
  Equal.trans(Cmp, Nat.cmp(Nat.double(Nat.double(Nat.double(a))), Nat.double(Nat.double(Nat.double(b)))),
    Nat.cmp(Nat.double(Nat.double(a)), Nat.double(Nat.double(b))), Nat.cmp(a, b),
    Q.cmp.even(Nat.double(Nat.double(a)), Nat.double(Nat.double(b))),
    Equal.trans(Cmp, Nat.cmp(Nat.double(Nat.double(a)), Nat.double(Nat.double(b))), Nat.cmp(Nat.double(a), Nat.double(b)), Nat.cmp(a, b),
      Q.cmp.even(Nat.double(a), Nat.double(b)), Q.cmp.even(a, b)))

def adr.eq(+a: Nat, +b: Nat, +fa: {N.fits(Nms.n32(), a) == True{} : Bool}, +fb: {N.fits(Nms.n32(), b) == True{} : Bool}) ->
  {(U32.is_eq(U32.shln(U32.from_nat(a), 3n), U32.shln(U32.from_nat(b), 3n)) && U32.is_eq(U32.shrn(U32.from_nat(a), Nms.n29()), U32.shrn(U32.from_nat(b), Nms.n29()))) == Nat.is_eq(a, b) : Bool}:
  Equal.trans(Bool, U32.is_eq(U32.shln(U32.from_nat(a), 3n), U32.shln(U32.from_nat(b), 3n)) && U32.is_eq(U32.shrn(U32.from_nat(a), Nms.n29()), U32.shrn(U32.from_nat(b), Nms.n29())),
    Nat.is_eq(Q.times2(3n, a), Q.times2(3n, b)), Nat.is_eq(a, b),
    Equal.trans(Bool, U32.is_eq(U32.shln(U32.from_nat(a), 3n), U32.shln(U32.from_nat(b), 3n)) && U32.is_eq(U32.shrn(U32.from_nat(a), Nms.n29()), U32.shrn(U32.from_nat(b), Nms.n29())),
      U32.is_eq(U32.shrn(U32.from_nat(a), Nms.n29()), U32.shrn(U32.from_nat(b), Nms.n29())) && U32.is_eq(U32.shln(U32.from_nat(a), 3n), U32.shln(U32.from_nat(b), 3n)),
      Nat.is_eq(Q.times2(3n, a), Q.times2(3n, b)),
      Wp.bool.and.comm(U32.is_eq(U32.shln(U32.from_nat(a), 3n), U32.shln(U32.from_nat(b), 3n)), U32.is_eq(U32.shrn(U32.from_nat(a), Nms.n29()), U32.shrn(U32.from_nat(b), Nms.n29()))),
      Ei.eq(U32.shrn(U32.from_nat(a), Nms.n29()), U32.shln(U32.from_nat(a), 3n), Q.times2(3n, a), U32.shrn(U32.from_nat(b), Nms.n29()), U32.shln(U32.from_nat(b), 3n), Q.times2(3n, b), Ei.eight(a, fa), Ei.eight(b, fb))),
    Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Nat.cmp(Q.times2(3n, a), Q.times2(3n, b)), Nat.cmp(a, b), times2_3.cmp(a, b)))

def adr.lt(+a: Nat, +b: Nat, +fa: {N.fits(Nms.n32(), a) == True{} : Bool}, +fb: {N.fits(Nms.n32(), b) == True{} : Bool}) ->
  {U321.Lt(U32.shrn(U32.from_nat(a), Nms.n29()), U32.shln(U32.from_nat(a), 3n), U32.shrn(U32.from_nat(b), Nms.n29()), U32.shln(U32.from_nat(b), 3n)) == Nat.is_lt(a, b) : Bool}:
  Equal.trans(Bool, U321.Lt(U32.shrn(U32.from_nat(a), Nms.n29()), U32.shln(U32.from_nat(a), 3n), U32.shrn(U32.from_nat(b), Nms.n29()), U32.shln(U32.from_nat(b), 3n)),
    Nat.is_lt(Q.times2(3n, a), Q.times2(3n, b)), Nat.is_lt(a, b),
    Ei.lt(U32.shrn(U32.from_nat(a), Nms.n29()), U32.shln(U32.from_nat(a), 3n), Q.times2(3n, a), U32.shrn(U32.from_nat(b), Nms.n29()), U32.shln(U32.from_nat(b), 3n), Q.times2(3n, b), Ei.eight(a, fa), Ei.eight(b, fb)),
    Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(Q.times2(3n, a), Q.times2(3n, b)), Nat.cmp(a, b), times2_3.cmp(a, b)))

def num.eq(+a: Nat, +b: Nat, +fa: {N.fits(Nms.n32(), a) == True{} : Bool}, +fb: {N.fits(Nms.n32(), b) == True{} : Bool}) ->
  {U32.is_eq(U32.from_nat(a), U32.from_nat(b)) == Nat.is_eq(a, b) : Bool}:
  %Equal.sym(U32, U32.from_nat(a), U32{N.from(Nms.n32(), a)}, N.u32.from(a)) : {U32.is_eq(_, U32.from_nat(b)) == Nat.is_eq(a, b) : Bool}
  %Equal.sym(U32, U32.from_nat(b), U32{N.from(Nms.n32(), b)}, N.u32.from(b)) : {U32.is_eq(U32{N.from(Nms.n32(), a)}, _) == Nat.is_eq(a, b) : Bool}
  Nu.eq(a, b, fa, fb)

def num.lt(+a: Nat, +b: Nat, +fa: {N.fits(Nms.n32(), a) == True{} : Bool}, +fb: {N.fits(Nms.n32(), b) == True{} : Bool}) ->
  {U32.is_lt(U32.from_nat(a), U32.from_nat(b)) == Nat.is_lt(a, b) : Bool}:
  %Equal.sym(U32, U32.from_nat(a), U32{N.from(Nms.n32(), a)}, N.u32.from(a)) : {U32.is_lt(_, U32.from_nat(b)) == Nat.is_lt(a, b) : Bool}
  %Equal.sym(U32, U32.from_nat(b), U32{N.from(Nms.n32(), b)}, N.u32.from(b)) : {U32.is_lt(U32{N.from(Nms.n32(), a)}, _) == Nat.is_lt(a, b) : Bool}
  Nu.lt(a, b, fa, fb)

def test.ok.cond(ok: Bool, +r: Maybe<&2, Bool>, +b: Bool, h: {Nt.Test.run.if(ok, r) == Some{b} : Maybe<&2, Bool>}) -> {ok == True{} : Bool}:
  K.p2.fst({ok == True{} : Bool}, {r == Some{b} : Maybe<&2, Bool>}, Wp.test.run.ok_out(ok, r, b, h))

def test.ok.calc(ok: Bool, +r: Maybe<&2, Bool>, +b: Bool, h: {Nt.Test.run.if(ok, r) == Some{b} : Maybe<&2, Bool>}) -> {r == Some{b} : Maybe<&2, Bool>}:
  K.p2.snd({ok == True{} : Bool}, {r == Some{b} : Maybe<&2, Bool>}, Wp.test.run.ok_out(ok, r, b, h))

def CmpOp.test(is_lt: Bool) -> Nt.Test:
  Bool.pick(Nt.Test, is_lt, Nt.Test.lt{}, Nt.Test.eq{})

def CmpOp.op(is_lt: Bool) -> Ma.Op:
  Bool.pick(Ma.Op, is_lt, Ma.Op.lt{}, Ma.Op.eq{})

def cmp.adr.run(is_lt: Bool, +a: Nat, +c: Nat, +b: Bool,
  +fa: {N.fits(Nms.n32(), a) == True{} : Bool}, +fc: {N.fits(Nms.n32(), c) == True{} : Bool},
  hr: {Nt.Test.run(CmpOp.test(is_lt), Nt.Wd.adr{a}, Nt.Wd.adr{c}) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(CmpOp.op(is_lt), U32.shln(U32.from_nat(a), 3n), U32.shrn(U32.from_nat(a), Nms.n29()), U32.shln(U32.from_nat(c), 3n), U32.shrn(U32.from_nat(c), Nms.n29())) == b : Bool}:
  match is_lt hr:
    case False{} hr0: Equal.trans(Bool, U32.is_eq(U32.shln(U32.from_nat(a), 3n), U32.shln(U32.from_nat(c), 3n)) && U32.is_eq(U32.shrn(U32.from_nat(a), Nms.n29()), U32.shrn(U32.from_nat(c), Nms.n29())), Nat.is_eq(a, c), b, adr.eq(a, c, fa, fc), K.some.inj(Bool, Nat.is_eq(a, c), b, hr0))
    case True{} hr0: Equal.trans(Bool, U321.Lt(U32.shrn(U32.from_nat(a), Nms.n29()), U32.shln(U32.from_nat(a), 3n), U32.shrn(U32.from_nat(c), Nms.n29()), U32.shln(U32.from_nat(c), 3n)), Nat.is_lt(a, c), b, adr.lt(a, c, fa, fc), K.some.inj(Bool, Nat.is_lt(a, c), b, hr0))

def cmp.num.run(is_lt: Bool, +a: Nat, +c: Nat, +b: Bool,
  +fa: {N.fits(Nms.n32(), a) == True{} : Bool}, +fc: {N.fits(Nms.n32(), c) == True{} : Bool},
  hr: {Nt.Test.run(CmpOp.test(is_lt), Nt.Wd.num{a}, Nt.Wd.num{c}) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(CmpOp.op(is_lt), U32.from_nat(a), 0, U32.from_nat(c), 0) == b : Bool}:
  match is_lt hr:
    case False{} hr0: Equal.trans(Bool, U32.is_eq(U32.from_nat(a), U32.from_nat(c)) && True{}, Nat.is_eq(a, c), b,
      Equal.trans(Bool, U32.is_eq(U32.from_nat(a), U32.from_nat(c)) && True{}, U32.is_eq(U32.from_nat(a), U32.from_nat(c)), Nat.is_eq(a, c),
        K.and.t(U32.is_eq(U32.from_nat(a), U32.from_nat(c))), num.eq(a, c, fa, fc)), K.some.inj(Bool, Nat.is_eq(a, c), b, hr0))
    case True{} hr0: Equal.trans(Bool, U32.is_lt(U32.from_nat(a), U32.from_nat(c)), Nat.is_lt(a, c), b, num.lt(a, c, fa, fc), K.some.inj(Bool, Nat.is_lt(a, c), b, hr0))

def cmp.adr.mask(is_lt: Bool, +a: Nat) -> {Nv.wd.sees(Maybe<&2, Bool>, Nv.wd.mask_f(15n, Maybe<&2, Bool>, y0 => Nt.Test.run(CmpOp.test(is_lt), Nt.Wd.adr{a}, y0), _ => None{})) == Nv.wd.sees(Maybe<&2, Bool>, Nv.wd.def_f(Maybe<&2, Bool>, _ => None{})) : Nt.Wd -> Maybe<&2, Bool> -> Type}:
  match is_lt:
    case False{}: {==}
    case True{}: {==}

def cmp.adr.ok(+is_lt: Bool, +n: Re.Nums, +a: Nat, +c: Nat, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  +hx0: Re.Whole(n, Nt.Wd.adr{a}, x1, x2), +hy0: Re.Whole(n, Nt.Wd.adr{c}, y1, y2),
  hr: {Nt.Test.run(CmpOp.test(is_lt), Nt.Wd.adr{a}, Nt.Wd.adr{c}) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(CmpOp.op(is_lt), x1, x2, y1, y2) == b : Bool}:
  +fa = Equal.trans(Bool, N.fits(Nms.n32(), a), Nt.Nat.fits(a), True{}, Equal.sym(Bool, Nt.Nat.fits(a), N.fits(Nms.n32(), a), Wp.nat.fits.eq(a)), Wp.fit.ok(Nt.Nat.fits(a), Nt.Wd.adr{a}, whole.fit(n, Nt.Wd.adr{a}, x1, x2, hx0)))
  +fc = Equal.trans(Bool, N.fits(Nms.n32(), c), Nt.Nat.fits(c), True{}, Equal.sym(Bool, Nt.Nat.fits(c), N.fits(Nms.n32(), c), Wp.nat.fits.eq(c)), Wp.fit.ok(Nt.Nat.fits(c), Nt.Wd.adr{c}, whole.fit(n, Nt.Wd.adr{c}, y1, y2, hy0)))
  %Equal.sym(U32, x1, U32.shln(U32.from_nat(a), 3n), whole.lo.eq(n, Nt.Wd.adr{a}, x1, x2, U32.shln(U32.from_nat(a), 3n), hx0, {==})) : {TestVal(CmpOp.op(is_lt), _, x2, y1, y2) == b : Bool}
  %Equal.sym(U32, x2, U32.shrn(U32.from_nat(a), Nms.n29()), whole.hi.eq(n, Nt.Wd.adr{a}, x1, x2, U32.shrn(U32.from_nat(a), Nms.n29()), hx0, {==})) : {TestVal(CmpOp.op(is_lt), U32.shln(U32.from_nat(a), 3n), _, y1, y2) == b : Bool}
  %Equal.sym(U32, y1, U32.shln(U32.from_nat(c), 3n), whole.lo.eq(n, Nt.Wd.adr{c}, y1, y2, U32.shln(U32.from_nat(c), 3n), hy0, {==})) : {TestVal(CmpOp.op(is_lt), U32.shln(U32.from_nat(a), 3n), U32.shrn(U32.from_nat(a), Nms.n29()), _, y2) == b : Bool}
  %Equal.sym(U32, y2, U32.shrn(U32.from_nat(c), Nms.n29()), whole.hi.eq(n, Nt.Wd.adr{c}, y1, y2, U32.shrn(U32.from_nat(c), Nms.n29()), hy0, {==})) : {TestVal(CmpOp.op(is_lt), U32.shln(U32.from_nat(a), 3n), U32.shrn(U32.from_nat(a), Nms.n29()), U32.shln(U32.from_nat(c), 3n), _) == b : Bool}
  cmp.adr.run(is_lt, a, c, b, fa, fc, hr)

def sound.cmp.adr(+is_lt: Bool, +n: Re.Nums, +a: Nat, y: Nt.Wd, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  +hx0: Re.Whole(n, Nt.Wd.adr{a}, x1, x2), hy: Re.Is(n, y, y1, y2),
  hrun: {Nt.Test.run(CmpOp.test(is_lt), Nt.Wd.adr{a}, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(CmpOp.op(is_lt), x1, x2, y1, y2) == b : Bool}:
  Nv.wd.at.f(15n, Maybe<&2, Bool>, y, y0 => Nt.Test.run(CmpOp.test(is_lt), Nt.Wd.adr{a}, y0), _ => None{},
    y0 => r => Re.Is(n, y0, y1, y2) -> {r == Some{b} : Maybe<&2, Bool>} -> {TestVal(CmpOp.op(is_lt), x1, x2, y1, y2) == b : Bool},
    _ => _ => hr => K.none.some(Bool, {TestVal(CmpOp.op(is_lt), x1, x2, y1, y2) == b : Bool}, b, hr),
    cmp.adr.mask(is_lt, a),
    +c => +hy0 => hr => cmp.adr.ok(is_lt, n, a, c, x1, x2, y1, y2, b, hx0, hy0, hr))(hy)(hrun)

def cmp.num.mask(is_lt: Bool, +a: Nat) -> {Nv.wd.sees(Maybe<&2, Bool>, Nv.wd.mask_f(Nms.n16(), Maybe<&2, Bool>, y0 => Nt.Test.run(CmpOp.test(is_lt), Nt.Wd.num{a}, y0), _ => None{})) == Nv.wd.sees(Maybe<&2, Bool>, Nv.wd.def_f(Maybe<&2, Bool>, _ => None{})) : Nt.Wd -> Maybe<&2, Bool> -> Type}:
  match is_lt:
    case False{}: {==}
    case True{}: {==}

def cmp.num.ok(+is_lt: Bool, +n: Re.Nums, +a: Nat, +c: Nat, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  +hx0: Re.Whole(n, Nt.Wd.num{a}, x1, x2), +hy0: Re.Whole(n, Nt.Wd.num{c}, y1, y2),
  hr: {Nt.Test.run(CmpOp.test(is_lt), Nt.Wd.num{a}, Nt.Wd.num{c}) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(CmpOp.op(is_lt), x1, x2, y1, y2) == b : Bool}:
  +fa = Equal.trans(Bool, N.fits(Nms.n32(), a), Nt.Nat.fits(a), True{}, Equal.sym(Bool, Nt.Nat.fits(a), N.fits(Nms.n32(), a), Wp.nat.fits.eq(a)), Wp.fit.ok(Nt.Nat.fits(a), Nt.Wd.num{a}, whole.fit(n, Nt.Wd.num{a}, x1, x2, hx0)))
  +fc = Equal.trans(Bool, N.fits(Nms.n32(), c), Nt.Nat.fits(c), True{}, Equal.sym(Bool, Nt.Nat.fits(c), N.fits(Nms.n32(), c), Wp.nat.fits.eq(c)), Wp.fit.ok(Nt.Nat.fits(c), Nt.Wd.num{c}, whole.fit(n, Nt.Wd.num{c}, y1, y2, hy0)))
  %Equal.sym(U32, x1, U32.from_nat(a), whole.lo.eq(n, Nt.Wd.num{a}, x1, x2, U32.from_nat(a), hx0, {==})) : {TestVal(CmpOp.op(is_lt), _, x2, y1, y2) == b : Bool}
  %Equal.sym(U32, x2, 0, whole.hi.eq(n, Nt.Wd.num{a}, x1, x2, 0, hx0, {==})) : {TestVal(CmpOp.op(is_lt), U32.from_nat(a), _, y1, y2) == b : Bool}
  %Equal.sym(U32, y1, U32.from_nat(c), whole.lo.eq(n, Nt.Wd.num{c}, y1, y2, U32.from_nat(c), hy0, {==})) : {TestVal(CmpOp.op(is_lt), U32.from_nat(a), 0, _, y2) == b : Bool}
  %Equal.sym(U32, y2, 0, whole.hi.eq(n, Nt.Wd.num{c}, y1, y2, 0, hy0, {==})) : {TestVal(CmpOp.op(is_lt), U32.from_nat(a), 0, U32.from_nat(c), _) == b : Bool}
  cmp.num.run(is_lt, a, c, b, fa, fc, hr)

def sound.cmp.num(+is_lt: Bool, +n: Re.Nums, +a: Nat, y: Nt.Wd, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  +hx0: Re.Whole(n, Nt.Wd.num{a}, x1, x2), hy: Re.Is(n, y, y1, y2),
  hrun: {Nt.Test.run(CmpOp.test(is_lt), Nt.Wd.num{a}, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(CmpOp.op(is_lt), x1, x2, y1, y2) == b : Bool}:
  Nv.wd.at.f(Nms.n16(), Maybe<&2, Bool>, y, y0 => Nt.Test.run(CmpOp.test(is_lt), Nt.Wd.num{a}, y0), _ => None{},
    y0 => r => Re.Is(n, y0, y1, y2) -> {r == Some{b} : Maybe<&2, Bool>} -> {TestVal(CmpOp.op(is_lt), x1, x2, y1, y2) == b : Bool},
    _ => _ => hr => K.none.some(Bool, {TestVal(CmpOp.op(is_lt), x1, x2, y1, y2) == b : Bool}, b, hr),
    cmp.num.mask(is_lt, a),
    +c => +hy0 => hr => cmp.num.ok(is_lt, n, a, c, x1, x2, y1, y2, b, hx0, hy0, hr))(hy)(hrun)

def cmp.mask(is_lt: Bool, +y: Nt.Wd) -> {Nv.wd.sees(Maybe<&2, Bool>, Nv.wd.mask_f2(15n, Nms.n16(), Maybe<&2, Bool>, x0 => Nt.Test.run(CmpOp.test(is_lt), x0, y), _ => None{})) == Nv.wd.sees(Maybe<&2, Bool>, Nv.wd.def_f(Maybe<&2, Bool>, _ => None{})) : Nt.Wd -> Maybe<&2, Bool> -> Type}:
  match is_lt:
    case False{}: {==}
    case True{}: {==}

def sound.cmp(+is_lt: Bool, +n: Re.Nums, x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  hx: Re.Is(n, x, x1, x2), +hy: Re.Is(n, y, y1, y2), hrun: {Nt.Test.run(CmpOp.test(is_lt), x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(CmpOp.op(is_lt), x1, x2, y1, y2) == b : Bool}:
  Nv.wd.at.f2(15n, Nms.n16(), Maybe<&2, Bool>, x, x0 => Nt.Test.run(CmpOp.test(is_lt), x0, y), _ => None{},
    x0 => r => Re.Is(n, x0, x1, x2) -> {r == Some{b} : Maybe<&2, Bool>} -> {TestVal(CmpOp.op(is_lt), x1, x2, y1, y2) == b : Bool},
    _ => _ => hr => K.none.some(Bool, {TestVal(CmpOp.op(is_lt), x1, x2, y1, y2) == b : Bool}, b, hr),
    cmp.mask(is_lt, y),
    +a => hx0 => hr => sound.cmp.adr(is_lt, n, a, y, x1, x2, y1, y2, b, hx0, hy, hr),
    +a => hx0 => hr => sound.cmp.num(is_lt, n, a, y, x1, x2, y1, y2, b, hx0, hy, hr))(hx)(hrun)

# Range helpers & range.below18 (via WdClass)
# -------------------------------------------

def kind.eq.lt(+k: U32, +c: U32, h: {U32.is_lt(k, c) == True{} : Bool}) -> {U32.is_lt(U32.sub(k, c), 1) == False{} : Bool}:
  Equal.trans(Bool, U32.is_lt(U32.sub(k, c), 1), U32.is_eq(k, c), False{}, Wp.sub.lt.one(k, c), Q.lt.ne(k, c, h))

def kind.eq.gt(+k: U32, +c: U32, h: {U32.is_lt(c, k) == True{} : Bool}) -> {U32.is_lt(U32.sub(k, c), 1) == False{} : Bool}:
  Equal.trans(Bool, U32.is_lt(U32.sub(k, c), 1), U32.is_eq(k, c), False{}, Wp.sub.lt.one(k, c), Q.eq.sym(c, k, False{}, Q.lt.ne(c, k, h)))

def label.ge16(+xk: U32, h63: {U32.is_lt(63, xk) == True{} : Bool}) -> {U32.is_le(16, xk) == True{} : Bool}:
  Wp.u32.lt.le(16, xk, Q.lt.trans(16, 63, xk, {==}, h63))

def label.ge64(+xk: U32, h63: {U32.is_lt(63, xk) == True{} : Bool}) -> {U32.is_le(64, xk) == True{} : Bool}:
  Wp.nat.le.u32(64, xk, K.lt.le(Nms.n63(), U32.to_nat(xk), Q.lt.nat(63, xk, h63)))

def label.lt25(+xk: U32, h24: {U32.is_lt(xk, 16777216) == True{} : Bool}) -> {U32.is_lt(xk, 33554432) == True{} : Bool}:
  Q.lt.trans(xk, 16777216, 33554432, h24, {==})

def kind.ge51.range(+k: U32, +a: U32, +c: U32, +d: U32,
  +had: {U32.is_le(a, d) == True{} : Bool}, +edc: {U32.sub(d, a) == c : U32},
  +hd51: {U32.is_le(d, 51) == True{} : Bool}, +hk64: {U32.is_le(64, k) == True{} : Bool}) ->
  {U32.is_lt(U32.sub(k, a), c) == False{} : Bool}:
  Wp.range.hi(k, a, c, d, had, edc, Wp.u32.le.trans(d, 51, k, hd51, Wp.u32.le.trans(51, 64, k, {==}, hk64)))

def range.below18.go(+n: Re.Nums, +w: Nt.Wd, +lo: U32, +hi: U32, +a: U32, +c: U32, +d: U32,
  +had: {U32.is_le(a, d) == True{} : Bool}, +edc: {U32.sub(d, a) == c : U32}, +hd18: {U32.is_le(d, 18) == True{} : Bool},
  cl: WdClass<n, w, lo, hi>) -> {U32.is_lt(U32.sub(O.Right(hi, 7n), a), c) == Below18(w, a, c, hi) : Bool}:
  match cl:
    case WdClass.small{+k, +f, sh, _, _, _, _, _, +hsk, _, _, _, _, _, _}:
      %Equal.sym(Maybe<&2, U32>, Wd.small_k(w), Some{k}, hsk) : {U32.is_lt(U32.sub(O.Right(hi, 7n), a), c) == Below18.go(_, w, a, c, hi) : Bool}
      Equal.cong(U32, Bool, v => U32.is_lt(U32.sub(v, a), c), O.Right(hi, 7n), k, shape.kind(hi, k, f, sh))
    case WdClass.ptr_ctor{+k, +m, +d0, +a0, +u, +ew, hw0}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{Nt.Cell.ctor{k, m}, d0, a0, u}, ew) : {U32.is_lt(U32.sub(O.Right(hi, 7n), a), c) == Below18(_, a, c, hi) : Bool}
      kind.ge51.range(O.Right(hi, 7n), a, c, d, had, edc, Wp.u32.le.trans(d, 18, 51, hd18, {==}), label.ge64(O.Right(hi, 7n), label.at.gt63(n, k, O.Right(hi, 7n), whole.ptr.ctor.label(n, k, m, d0, a0, u, lo, hi, hw0))))
    case WdClass.ctor{+k, +ew, hw0}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ctor{k}, ew) : {U32.is_lt(U32.sub(O.Right(hi, 7n), a), c) == Below18(_, a, c, hi) : Bool}
      kind.ge51.range(O.Right(hi, 7n), a, c, d, had, edc, Wp.u32.le.trans(d, 18, 51, hd18, {==}), label.ge64(O.Right(hi, 7n), label.at.gt63(n, k, O.Right(hi, 7n), whole.ctor.label(n, k, lo, hi, hw0))))
    case WdClass.odd{+k, +ew, hw0}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.odd{k}, ew) : {U32.is_lt(U32.sub(O.Right(hi, 7n), a), c) == Below18(_, a, c, hi) : Bool}
      kind.ge51.range(O.Right(hi, 7n), a, c, d, had, edc, Wp.u32.le.trans(d, 18, 51, hd18, {==}), label.ge64(O.Right(hi, 7n), label.at.gt63(n, k, O.Right(hi, 7n), whole.odd.label(n, k, lo, hi, hw0))))
    case WdClass.nat{+m, +ew, hw0}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.nat{m}, ew) : {U32.is_lt(U32.sub(O.Right(hi, 7n), a), c) == Below18(_, a, c, hi) : Bool}
      Equal.cong(U32, Bool, v => U32.is_lt(U32.sub(v, a), c), O.Right(hi, 7n), 16, shape.kind(hi, 16, 16, whole.const.shape(n, Nt.Wd.nat{m}, lo, hi, 16, 16, hw0, {==}, {==}, {==})))
    case WdClass.word{+m, +w0, +ew, +hw0}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.word{m, w0}, ew) : {U32.is_lt(U32.sub(O.Right(hi, 7n), a), c) == Below18(_, a, c, hi) : Bool}
      %Equal.sym(U32, O.Right(hi, 7n), Wo.Kind.word(m), shape.kind(hi, Wo.Kind.word(m), 16, whole.word.shape(n, m, w0, lo, hi, hw0))) : {U32.is_lt(U32.sub(_, a), c) == False{} : Bool}
      Wp.range.hi(Wo.Kind.word(m), a, c, d, had, edc, Wp.u32.le.trans(d, 18, Wo.Kind.word(m), hd18, Wp.word.kind.ge18(m, whole.word.le(n, m, w0, lo, hi, hw0))))
    case WdClass.u32{+w0, +ew, hw0}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.u32{w0}, ew) : {U32.is_lt(U32.sub(O.Right(hi, 7n), a), c) == Below18(_, a, c, hi) : Bool}
      Equal.cong(U32, Bool, v => U32.is_lt(U32.sub(v, a), c), O.Right(hi, 7n), 17, shape.kind(hi, 17, 16, whole.const.shape(n, Nt.Wd.u32{w0}, lo, hi, 17, 16, hw0, {==}, {==}, {==})))
    case WdClass.arr{+a0, +s, +k0, +u, +ew, +hw0}:
      +ak = U32.or(16777216, U32.from_nat(Nt.Flat.code(s, k0)))
      %Equal.sym(Nt.Wd, w, Nt.Wd.arr{a0, s, k0, u}, ew) : {U32.is_lt(U32.sub(O.Right(hi, 7n), a), c) == Below18(_, a, c, hi) : Bool}
      %Equal.sym(U32, O.Right(hi, 7n), ak, shape.kind(hi, ak, Bool.pick(U32, u, 80, 16), whole.arr.shape(n, a0, s, k0, u, lo, hi, hw0))) : {U32.is_lt(U32.sub(_, a), c) == False{} : Bool}
      kind.ge51.range(ak, a, c, d, had, edc, Wp.u32.le.trans(d, 18, 51, hd18, {==}), Wp.u32.le.trans(64, 16777216, ak, {==}, Wp.arr.kind.ge24(U32.from_nat(Nt.Flat.code(s, k0)), whole.arr.lt24(n, a0, s, k0, u, lo, hi, hw0))))
    case WdClass.none{+ew, hw0}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.none{}, ew) : {U32.is_lt(U32.sub(O.Right(hi, 7n), a), c) == Below18(_, a, c, hi) : Bool}
      %Equal.sym(U32, O.Right(hi, 7n), 33554431, shape.kind(hi, 33554431, 127, whole.const.shape(n, Nt.Wd.none{}, lo, hi, 33554431, 127, hw0, {==}, Wp.fits25.max(), {==}))) : {U32.is_lt(U32.sub(_, a), c) == False{} : Bool}
      kind.ge51.range(33554431, a, c, d, had, edc, Wp.u32.le.trans(d, 18, 51, hd18, {==}), {==})
    case WdClass.hdr{+m, +f, +ew, _}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.hdr{m, f}, ew) : {U32.is_lt(U32.sub(O.Right(hi, 7n), a), c) == Below18(_, a, c, hi) : Bool}
      {==}
    case WdClass.fwd{+a0, +ew, hw0}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.fwd{a0}, ew) : {U32.is_lt(U32.sub(O.Right(hi, 7n), a), c) == Below18(_, a, c, hi) : Bool}
      Equal.cong(U32, Bool, v => U32.is_lt(U32.sub(v, a), c), O.Right(hi, 7n), 13, shape.kind(hi, 13, 0, whole.const.shape(n, Nt.Wd.fwd{a0}, lo, hi, 13, 0, hw0, {==}, {==}, {==})))
    case WdClass.other{_, +hsk, +hge, _, _}:
      %Equal.sym(Maybe<&2, U32>, Wd.small_k(w), None{}, hsk) : {U32.is_lt(U32.sub(O.Right(hi, 7n), a), c) == Below18.go(_, w, a, c, hi) : Bool}
      %Equal.sym(Bool, Wd.hi_ge18(w), False{}, hge) : {U32.is_lt(U32.sub(O.Right(hi, 7n), a), c) == Bool.pick(Bool, _, False{}, U32.is_lt(U32.sub(O.Right(hi, 7n), a), c)) : Bool}
      {==}
    case WdClass.raw{_, +hsk, +hge}:
      %Equal.sym(Maybe<&2, U32>, Wd.small_k(w), None{}, hsk) : {U32.is_lt(U32.sub(O.Right(hi, 7n), a), c) == Below18.go(_, w, a, c, hi) : Bool}
      %Equal.sym(Bool, Wd.hi_ge18(w), False{}, hge) : {U32.is_lt(U32.sub(O.Right(hi, 7n), a), c) == Bool.pick(Bool, _, False{}, U32.is_lt(U32.sub(O.Right(hi, 7n), a), c)) : Bool}
      {==}

def range.below18(+n: Re.Nums, +w: Nt.Wd, +lo: U32, +hi: U32, +a: U32, +c: U32, +d: U32,
  +had: {U32.is_le(a, d) == True{} : Bool}, +edc: {U32.sub(d, a) == c : U32}, +hd18: {U32.is_le(d, 18) == True{} : Bool},
  hw: Re.Whole(n, w, lo, hi)) -> {U32.is_lt(U32.sub(O.Right(hi, 7n), a), c) == Below18(w, a, c, hi) : Bool}:
  range.below18.go(n, w, lo, hi, a, c, d, had, edc, hd18, whole.classify(n, w, lo, hi, hw))

# Universal Below18 soundness (replaces ALL 10 62-line below18.* defs!)
# ---------------------------------------------------------------------

def below18.of_if(ok: Bool, +b18: Bool, +b: Bool, h: {Nt.Test.run.if(ok, Some{b18}) == Some{b} : Maybe<&2, Bool>}) -> {b18 == b : Bool}:
  match ok h:
    case True{} h0: K.some.inj(Bool, b18, b, h0)
    case False{} h0: K.none.some(Bool, {b18 == b : Bool}, b, h0)

def sound.below18.ptr(+o: Nt.Test, +a: U32, +c: U32, +d: U32,
  +n: Re.Nums, +x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  +had: {U32.is_le(a, d) == True{} : Bool}, +edc: {U32.sub(d, a) == c : U32}, +hd18: {U32.is_le(d, 18) == True{} : Bool},
  hx: Re.Is(n, x, x1, x2), +hrun: {Nt.Test.run(o, x, y) == Some{b} : Maybe<&2, Bool>},
  ew: {Nv.wd.sees(Maybe<&2, Bool>, Nv.wd.mask_f(0n, Maybe<&2, Bool>, w0 => Nt.Test.run(o, w0, y), w0 => Nt.Test.run.if(Nt.Test.is_ok(o, Nt.Wd.sort(w0)), Some{Below18(w0, a, c, x2)}))) == Nv.wd.sees(Maybe<&2, Bool>, Nv.wd.def_f(Maybe<&2, Bool>, w0 => Nt.Test.run.if(Nt.Test.is_ok(o, Nt.Wd.sort(w0)), Some{Below18(w0, a, c, x2)}))) : Nt.Wd -> Maybe<&2, Bool> -> Type},
  ec: @+d0: Bool -> @+a0: Nat -> @+u0: Bool ->
      {Nv.cell.sees(Maybe<&2, Bool>, Nv.cell.mask_f(1n, Maybe<&2, Bool>, t => Nt.Test.run(o, Nt.Wd.ptr{t, d0, a0, u0}, y), t => Nt.Test.run.if(Nt.Test.is_ok(o, Nt.Sort.value{}), Some{Below18(Nt.Wd.ptr{t, d0, a0, u0}, a, c, x2)}))) == Nv.cell.sees(Maybe<&2, Bool>, Nv.cell.def_f(Maybe<&2, Bool>, t => Nt.Test.run.if(Nt.Test.is_ok(o, Nt.Sort.value{}), Some{Below18(Nt.Wd.ptr{t, d0, a0, u0}, a, c, x2)}))) : Nt.Cell -> Maybe<&2, Bool> -> Type},
  hp: @+q: Bk.Quan -> @+d0: Bool -> @+a0: Nat -> @+u0: Bool -> {Nt.Test.run(o, Nt.Wd.ptr{Nt.Cell.pair{q}, d0, a0, u0}, y) == Some{b} : Maybe<&2, Bool>} -> {Below18(Nt.Wd.ptr{Nt.Cell.pair{q}, d0, a0, u0}, a, c, x2) == b : Bool}) ->
  {TestVal(Ma.Op.kind{}, x1, x2, a, c) == b : Bool}:
  Equal.trans(Bool, U32.is_lt(U32.sub(O.Right(x2, 7n), a), c), Below18(x, a, c, x2), b,
    range.below18(n, x, x1, x2, a, c, d, had, edc, hd18, is.to.whole(n, x, x1, x2, o, y, b, hx, hrun)),
    Nv.wd.at.f(0n, Maybe<&2, Bool>, x, w0 => Nt.Test.run(o, w0, y), w0 => Nt.Test.run.if(Nt.Test.is_ok(o, Nt.Wd.sort(w0)), Some{Below18(w0, a, c, x2)}),
      w0 => r => {r == Some{b} : Maybe<&2, Bool>} -> {Below18(w0, a, c, x2) == b : Bool},
      +w0 => hr0 => below18.of_if(Nt.Test.is_ok(o, Nt.Wd.sort(w0)), Below18(w0, a, c, x2), b, hr0),
      ew,
      +t => +d0 => +a0 => +u0 => hr0 =>
        Nv.cell.at.f(1n, Maybe<&2, Bool>, t, t0 => Nt.Test.run(o, Nt.Wd.ptr{t0, d0, a0, u0}, y),
          t0 => Nt.Test.run.if(Nt.Test.is_ok(o, Nt.Sort.value{}), Some{Below18(Nt.Wd.ptr{t0, d0, a0, u0}, a, c, x2)}),
          t0 => r => {r == Some{b} : Maybe<&2, Bool>} -> {Below18(Nt.Wd.ptr{t0, d0, a0, u0}, a, c, x2) == b : Bool},
          +t0 => hr1 => below18.of_if(Nt.Test.is_ok(o, Nt.Sort.value{}), Below18(Nt.Wd.ptr{t0, d0, a0, u0}, a, c, x2), b, hr1),
          ec(d0, a0, u0), +q => hr1 => hp(q, d0, a0, u0, hr1))(hr0))(hrun))

def quan.pair.eq(q: Bk.Quan, p: Bk.Quan, +d: Bool, +a: Nat, +u: Bool, +y: Nt.Wd, +b: Bool,
  hr: {Nt.Test.run(Nt.Test.pair{q}, Nt.Wd.ptr{Nt.Cell.pair{p}, d, a, u}, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_lt(U32.sub(Wo.Kind.pair(p), Wo.Kind.pair(q)), 1) == b : Bool}:
  match q p hr:
    case Bk.Quan.Q0{} Bk.Quan.Q0{} h0: K.some.inj(Bool, True{}, b, h0)
    case Bk.Quan.Q0{} Bk.Quan.Q1{} h0: K.some.inj(Bool, False{}, b, h0)
    case Bk.Quan.Q0{} Bk.Quan.Q2{} h0: K.some.inj(Bool, False{}, b, h0)
    case Bk.Quan.Q1{} Bk.Quan.Q0{} h0: K.some.inj(Bool, False{}, b, h0)
    case Bk.Quan.Q1{} Bk.Quan.Q1{} h0: K.some.inj(Bool, True{}, b, h0)
    case Bk.Quan.Q1{} Bk.Quan.Q2{} h0: K.some.inj(Bool, False{}, b, h0)
    case Bk.Quan.Q2{} Bk.Quan.Q0{} h0: K.some.inj(Bool, False{}, b, h0)
    case Bk.Quan.Q2{} Bk.Quan.Q1{} h0: K.some.inj(Bool, False{}, b, h0)
    case Bk.Quan.Q2{} Bk.Quan.Q2{} h0: K.some.inj(Bool, True{}, b, h0)

def sound.pair.q(q: Bk.Quan, +n: Re.Nums, +x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  hx: Re.Is(n, x, x1, x2), hrun: {Nt.Test.run(Nt.Test.pair{q}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.kind{}, x1, x2, Wo.Kind.pair(q), 1) == b : Bool}:
  match q hrun:
    case Bk.Quan.Q0{} hr: sound.below18.ptr(Nt.Test.pair{Bk.Quan.Q0{}}, 6, 1, 7, n, x, y, x1, x2, b, {==}, {==}, {==}, hx, hr, {==}, _ => _ => _ => {==}, +p => +d => +a => +u => hr0 => quan.pair.eq(Bk.Quan.Q0{}, p, d, a, u, y, b, hr0))
    case Bk.Quan.Q1{} hr: sound.below18.ptr(Nt.Test.pair{Bk.Quan.Q1{}}, 7, 1, 8, n, x, y, x1, x2, b, {==}, {==}, {==}, hx, hr, {==}, _ => _ => _ => {==}, +p => +d => +a => +u => hr0 => quan.pair.eq(Bk.Quan.Q1{}, p, d, a, u, y, b, hr0))
    case Bk.Quan.Q2{} hr: sound.below18.ptr(Nt.Test.pair{Bk.Quan.Q2{}}, 8, 1, 9, n, x, y, x1, x2, b, {==}, {==}, {==}, hx, hr, {==}, _ => _ => _ => {==}, +p => +d => +a => +u => hr0 => quan.pair.eq(Bk.Quan.Q2{}, p, d, a, u, y, b, hr0))

def quan.eq.f(q: Bk.Quan, +a: U32, +c: U32, +b: Bool,
  h0: {U32.is_lt(U32.sub(6, a), c) == False{} : Bool},
  h1: {U32.is_lt(U32.sub(7, a), c) == False{} : Bool},
  h2: {U32.is_lt(U32.sub(8, a), c) == False{} : Bool},
  hr: {Some{False{}} == Some{b} : Maybe<&2, Bool>}) -> {U32.is_lt(U32.sub(Wo.Kind.pair(q), a), c) == b : Bool}:
  match q:
    case Bk.Quan.Q0{}: Equal.trans(Bool, U32.is_lt(U32.sub(6, a), c), False{}, b, h0, K.some.inj(Bool, False{}, b, hr))
    case Bk.Quan.Q1{}: Equal.trans(Bool, U32.is_lt(U32.sub(7, a), c), False{}, b, h1, K.some.inj(Bool, False{}, b, hr))
    case Bk.Quan.Q2{}: Equal.trans(Bool, U32.is_lt(U32.sub(8, a), c), False{}, b, h2, K.some.inj(Bool, False{}, b, hr))

def fwd.hdr.ok(+n: Re.Nums, +m: Nat, +f: Nt.Fn, +x1: U32, +x2: U32, +b: Bool,
  +hw0: Re.Whole(n, Nt.Wd.hdr{m, f}, x1, x2), hr0: {Some{False{}} == Some{b} : Maybe<&2, Bool>}) ->
  {U32.is_lt(U32.sub(O.Right(x2, 7n), 13), 1) == b : Bool}:
  +hk = U32.or(15, U32.shln(U32.from_nat(m), 6n))
  %Equal.sym(U32, O.Right(x2, 7n), hk, shape.kind(x2, hk, 0, whole.hdr.shape(n, m, f, x1, x2, hw0))) : {U32.is_lt(U32.sub(_, 13), 1) == b : Bool}
  Equal.trans(Bool, U32.is_lt(U32.sub(hk, 13), 1), False{}, b,
    Equal.trans(Bool, U32.is_lt(U32.sub(hk, 13), 1), U32.is_eq(hk, 13), False{}, Wp.sub.lt.one(hk, 13), Wp.hdr.kind.ne13(m, whole.hdr.fits(n, m, f, x1, x2, hw0))),
    K.some.inj(Bool, False{}, b, hr0))

def sound.fwd(+n: Re.Nums, +x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  hx: Re.Is(n, x, x1, x2), +hrun: {Nt.Test.run(Nt.Test.fwd{}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.kind{}, x1, x2, 13, 1) == b : Bool}:
  +hw = is.to.whole(n, x, x1, x2, Nt.Test.fwd{}, y, b, hx, hrun)
  Equal.trans(Bool, U32.is_lt(U32.sub(O.Right(x2, 7n), 13), 1), Below18(x, 13, 1, x2), b,
    range.below18(n, x, x1, x2, 13, 1, 14, {==}, {==}, {==}, hw),
    Nv.wd.at.f2(0n, 13n, Maybe<&2, Bool>, x, w0 => Nt.Test.run(Nt.Test.fwd{}, w0, y), w0 => Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.fwd{}, Nt.Wd.sort(w0)), Some{Below18(w0, 13, 1, x2)}),
      w0 => r => Re.Whole(n, w0, x1, x2) -> {r == Some{b} : Maybe<&2, Bool>} -> {Below18(w0, 13, 1, x2) == b : Bool},
      +w0 => _ => hr0 => below18.of_if(Nt.Test.is_ok(Nt.Test.fwd{}, Nt.Wd.sort(w0)), Below18(w0, 13, 1, x2), b, hr0),
      {==},
      +t => +d0 => +a0 => +u0 => _ => hr0 =>
        Nv.cell.at.f(1n, Maybe<&2, Bool>, t, t0 => Nt.Test.run(Nt.Test.fwd{}, Nt.Wd.ptr{t0, d0, a0, u0}, y),
          t0 => Some{Below18(Nt.Wd.ptr{t0, d0, a0, u0}, 13, 1, x2)},
          t0 => r => {r == Some{b} : Maybe<&2, Bool>} -> {Below18(Nt.Wd.ptr{t0, d0, a0, u0}, 13, 1, x2) == b : Bool},
          +t0 => hr1 => K.some.inj(Bool, Below18(Nt.Wd.ptr{t0, d0, a0, u0}, 13, 1, x2), b, hr1),
          {==}, +q => hr1 => quan.eq.f(q, 13, 1, b, {==}, {==}, {==}, hr1))(hr0),
      +m => +f => +hw0 => hr0 => fwd.hdr.ok(n, m, f, x1, x2, b, hw0, hr0))(hw)(hrun))

# Soundness for is_ctor, num(word), flag (ptr/data/unique), arr, none (via WdClass)
# ---------------------------------------------------------------------------------

def is_ctor.lab(+n: Re.Nums, +k: Re.Bs(), +x2: U32, +b: Bool, +hl: Re.Label.at(n, k, O.Right(x2, 7n)),
  hr: {Some{True{}} == Some{b} : Maybe<&2, Bool>}) -> {U32.is_lt(U32.sub(O.Right(x2, 7n), 16), 33554416) == b : Bool}:
  Equal.trans(Bool, U32.is_lt(U32.sub(O.Right(x2, 7n), 16), 33554416), True{}, b,
    Wp.range.in(O.Right(x2, 7n), 16, 33554416, 33554432, {==}, {==}, label.ge16(O.Right(x2, 7n), label.at.gt63(n, k, O.Right(x2, 7n), hl)), label.lt25(O.Right(x2, 7n), label.at.lt24(n, k, O.Right(x2, 7n), hl))),
    K.some.inj(Bool, True{}, b, hr))

def is_ctor.lt16(+x2: U32, +k: U32, +fl: U32, +b: Bool, hs: Wp.HiShape(x2, k, fl),
  hk: {U32.is_lt(k, 16) == True{} : Bool}, hr: {Some{False{}} == Some{b} : Maybe<&2, Bool>}) ->
  {U32.is_lt(U32.sub(O.Right(x2, 7n), 16), 33554416) == b : Bool}:
  %Equal.sym(U32, O.Right(x2, 7n), k, shape.kind(x2, k, fl, hs)) : {U32.is_lt(U32.sub(_, 16), 33554416) == b : Bool}
  Equal.trans(Bool, U32.is_lt(U32.sub(k, 16), 33554416), False{}, b, Wp.range.lo(k, 16, 33554416, {==}, {==}, hk), K.some.inj(Bool, False{}, b, hr))

def is_ctor.nat.true(m: Nat, +y: Nt.Wd, +b: Bool, hr: {Nt.Test.run(Nt.Test.is_ctor{}, Nt.Wd.nat{m}, y) == Some{b} : Maybe<&2, Bool>}) -> {True{} == b : Bool}:
  match m hr:
    case 0n hr0: K.some.inj(Bool, True{}, b, hr0)
    case 1n+_ hr0: K.some.inj(Bool, True{}, b, hr0)

def is_ctor.word.true(j: Nat, +w0: Word(j), +y: Nt.Wd, +b: Bool, hr: {Nt.Test.run(Nt.Test.is_ctor{}, Nt.Wd.word{j, w0}, y) == Some{b} : Maybe<&2, Bool>}) -> {True{} == b : Bool}:
  match j w0 hr:
    case 0n _ hr0: K.some.inj(Bool, True{}, b, hr0)
    case 1n+_ _ hr0: K.some.inj(Bool, True{}, b, hr0)

def sound.is_ctor.go(+n: Re.Nums, +x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  cl: WdClass<n, x, x1, x2>, hrun: {Nt.Test.run(Nt.Test.is_ctor{}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.kind{}, x1, x2, 16, 33554416) == b : Bool}:
  match cl:
    case WdClass.small{+k, +f, sh, h16, +hsort, +hlab, _, _, _, _, _, _, +hna, _, _}:
      +hr1 : {Nt.Test.calc(Nt.Test.is_ctor{}, x, y) == Some{b} : Maybe<&2, Bool>} = (%hsort : {Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.is_ctor{}, _), Nt.Test.calc(Nt.Test.is_ctor{}, x, y)) == Some{b} : Maybe<&2, Bool>}; hrun)
      +hr2 : {Some{Maybe.is_some(&2, Re.Bs(), Nt.Wd.label(x))} == Some{b} : Maybe<&2, Bool>} = (%calc.is_ctor.not_arr(x, y, hna) : {_ == Some{b} : Maybe<&2, Bool>}; hr1)
      is_ctor.lt16(x2, k, f, b, sh, h16, (%hlab : {Some{Maybe.is_some(&2, Re.Bs(), _)} == Some{b} : Maybe<&2, Bool>}; hr2))
    case WdClass.ptr_ctor{+k, +m, +d, +a, +u, +ew, hw0}:
      is_ctor.lab(n, k, x2, b, whole.ptr.ctor.label(n, k, m, d, a, u, x1, x2, hw0), (%ew : {Nt.Test.run(Nt.Test.is_ctor{}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.ctor{+k, +ew, hw0}:
      is_ctor.lab(n, k, x2, b, whole.ctor.label(n, k, x1, x2, hw0), (%ew : {Nt.Test.run(Nt.Test.is_ctor{}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.odd{+k, +ew, hw0}:
      is_ctor.lab(n, k, x2, b, whole.odd.label(n, k, x1, x2, hw0), (%ew : {Nt.Test.run(Nt.Test.is_ctor{}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.nat{+m, +ew, hw0}:
      +hr : {Nt.Test.run(Nt.Test.is_ctor{}, Nt.Wd.nat{m}, y) == Some{b} : Maybe<&2, Bool>} = (%ew : {Nt.Test.run(Nt.Test.is_ctor{}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun)
      %Equal.sym(U32, O.Right(x2, 7n), 16, shape.kind(x2, 16, 16, whole.const.shape(n, Nt.Wd.nat{m}, x1, x2, 16, 16, hw0, {==}, {==}, {==}))) : {U32.is_lt(U32.sub(_, 16), 33554416) == b : Bool}
      is_ctor.nat.true(m, y, b, hr)
    case WdClass.word{+j, +w0, +ew, +hw0}:
      +hr : {Nt.Test.run(Nt.Test.is_ctor{}, Nt.Wd.word{j, w0}, y) == Some{b} : Maybe<&2, Bool>} = (%ew : {Nt.Test.run(Nt.Test.is_ctor{}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun)
      +hm = whole.word.le(n, j, w0, x1, x2, hw0)
      %Equal.sym(U32, O.Right(x2, 7n), Wo.Kind.word(j), shape.kind(x2, Wo.Kind.word(j), 16, whole.word.shape(n, j, w0, x1, x2, hw0))) : {U32.is_lt(U32.sub(_, 16), 33554416) == b : Bool}
      Equal.trans(Bool, U32.is_lt(U32.sub(Wo.Kind.word(j), 16), 33554416), True{}, b,
        Wp.range.in(Wo.Kind.word(j), 16, 33554416, 33554432, {==}, {==}, Wp.u32.le.trans(16, 18, Wo.Kind.word(j), {==}, Wp.word.kind.ge18(j, hm)), Q.lt.trans(Wo.Kind.word(j), 16777216, 33554432, Wp.word.kind.lt24(j, hm), {==})),
        is_ctor.word.true(j, w0, y, b, hr))
    case WdClass.u32{+w0, +ew, hw0}:
      %Equal.sym(U32, O.Right(x2, 7n), 17, shape.kind(x2, 17, 16, whole.const.shape(n, Nt.Wd.u32{w0}, x1, x2, 17, 16, hw0, {==}, {==}, {==}))) : {U32.is_lt(U32.sub(_, 16), 33554416) == b : Bool}
      K.some.inj(Bool, True{}, b, (%ew : {Nt.Test.run(Nt.Test.is_ctor{}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.arr{+a, +s, +k, +u, +ew, +hw0}:
      +ak = U32.or(16777216, U32.from_nat(Nt.Flat.code(s, k)))
      %Equal.sym(U32, O.Right(x2, 7n), ak, shape.kind(x2, ak, Bool.pick(U32, u, 80, 16), whole.arr.shape(n, a, s, k, u, x1, x2, hw0))) : {U32.is_lt(U32.sub(_, 16), 33554416) == b : Bool}
      Equal.trans(Bool, U32.is_lt(U32.sub(ak, 16), 33554416), True{}, b,
        Wp.range.in(ak, 16, 33554416, 33554432, {==}, {==}, Wp.u32.le.trans(16, 16777216, ak, {==}, Wp.arr.kind.ge24(U32.from_nat(Nt.Flat.code(s, k)), whole.arr.lt24(n, a, s, k, u, x1, x2, hw0))), Wp.arr.kind.lt25(U32.from_nat(Nt.Flat.code(s, k)), whole.arr.lt24(n, a, s, k, u, x1, x2, hw0))),
        K.some.inj(Bool, True{}, b, (%ew : {Nt.Test.run(Nt.Test.is_ctor{}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun)))
    case WdClass.none{+ew, _}: K.none.some(Bool, {TestVal(Ma.Op.kind{}, x1, x2, 16, 33554416) == b : Bool}, b, (%ew : {Nt.Test.run(Nt.Test.is_ctor{}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.hdr{+m, +f, +ew, _}: K.none.some(Bool, {TestVal(Ma.Op.kind{}, x1, x2, 16, 33554416) == b : Bool}, b, (%ew : {Nt.Test.run(Nt.Test.is_ctor{}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.fwd{+a, +ew, _}: K.none.some(Bool, {TestVal(Ma.Op.kind{}, x1, x2, 16, 33554416) == b : Bool}, b, (%ew : {Nt.Test.run(Nt.Test.is_ctor{}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.other{+hsort, _, _, _, _}: K.none.some(Bool, {TestVal(Ma.Op.kind{}, x1, x2, 16, 33554416) == b : Bool}, b, (%hsort : {Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.is_ctor{}, _), Nt.Test.calc(Nt.Test.is_ctor{}, x, y)) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.raw{+hsort, _, _}: K.none.some(Bool, {TestVal(Ma.Op.kind{}, x1, x2, 16, 33554416) == b : Bool}, b, (%hsort : {Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.is_ctor{}, _), Nt.Test.calc(Nt.Test.is_ctor{}, x, y)) == Some{b} : Maybe<&2, Bool>}; hrun))

def num.word.gt63(+n: Re.Nums, +m: Nat, +k: Re.Bs(), +x2: U32, +b: Bool,
  +hm: {Nat.is_le(m, Nms.n32()) == True{} : Bool}, hl: Re.Label.at(n, k, O.Right(x2, 7n)),
  hr: {Some{False{}} == Some{b} : Maybe<&2, Bool>}) -> {U32.is_lt(U32.sub(O.Right(x2, 7n), Wo.Kind.word(m)), 1) == b : Bool}:
  Equal.trans(Bool, U32.is_lt(U32.sub(O.Right(x2, 7n), Wo.Kind.word(m)), 1), False{}, b,
    kind.eq.gt(O.Right(x2, 7n), Wo.Kind.word(m), Q.lt.trans(Wo.Kind.word(m), 63, O.Right(x2, 7n), Q.le.lt.trans(Wo.Kind.word(m), 50, 63, Wp.word.kind.le50(m, hm), {==}), label.at.gt63(n, k, O.Right(x2, 7n), hl))),
    K.some.inj(Bool, False{}, b, hr))

def num.word.lt18(+m: Nat, +x2: U32, +k: U32, +fl: U32, +b: Bool,
  +hm: {Nat.is_le(m, Nms.n32()) == True{} : Bool}, hs: Wp.HiShape(x2, k, fl),
  hk: {U32.is_lt(k, 18) == True{} : Bool}, hr: {Some{False{}} == Some{b} : Maybe<&2, Bool>}) ->
  {U32.is_lt(U32.sub(O.Right(x2, 7n), Wo.Kind.word(m)), 1) == b : Bool}:
  %Equal.sym(U32, O.Right(x2, 7n), k, shape.kind(x2, k, fl, hs)) : {U32.is_lt(U32.sub(_, Wo.Kind.word(m)), 1) == b : Bool}
  Equal.trans(Bool, U32.is_lt(U32.sub(k, Wo.Kind.word(m)), 1), False{}, b,
    kind.eq.lt(k, Wo.Kind.word(m), Q.lt.le.trans(k, 18, Wo.Kind.word(m), hk, Wp.word.kind.ge18(m, hm))), K.some.inj(Bool, False{}, b, hr))

def sound.num.word.go(+n: Re.Nums, +m: Nat, +x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  +hm: {Nat.is_le(m, Nms.n32()) == True{} : Bool}, cl: WdClass<n, x, x1, x2>,
  hrun: {Nt.Test.run(Nt.Test.num{Nt.Num.word{m}}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.kind{}, x1, x2, Wo.Kind.word(m), 1) == b : Bool}:
  match cl:
    case WdClass.small{+k, +f, sh, h16, +hsort, _, +hnum, _, _, _, _, _, _, _, _}:
      +hr1 : {Some{Nt.Number.has(Nt.Wd.number(x), Nt.Num.word{m})} == Some{b} : Maybe<&2, Bool>} = (%hsort : {Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.num{Nt.Num.word{m}}, _), Nt.Test.calc(Nt.Test.num{Nt.Num.word{m}}, x, y)) == Some{b} : Maybe<&2, Bool>}; hrun)
      num.word.lt18(m, x2, k, f, b, hm, sh, Q.lt.trans(k, 16, 18, h16, {==}), (%hnum : {Some{Nt.Number.has(_, Nt.Num.word{m})} == Some{b} : Maybe<&2, Bool>}; hr1))
    case WdClass.ptr_ctor{+k, +j, +d, +a, +u, +ew, hw0}:
      num.word.gt63(n, m, k, x2, b, hm, whole.ptr.ctor.label(n, k, j, d, a, u, x1, x2, hw0), (%ew : {Nt.Test.run(Nt.Test.num{Nt.Num.word{m}}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.ctor{+k, +ew, hw0}:
      num.word.gt63(n, m, k, x2, b, hm, whole.ctor.label(n, k, x1, x2, hw0), (%ew : {Nt.Test.run(Nt.Test.num{Nt.Num.word{m}}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.odd{+k, +ew, hw0}:
      num.word.gt63(n, m, k, x2, b, hm, whole.odd.label(n, k, x1, x2, hw0), (%ew : {Nt.Test.run(Nt.Test.num{Nt.Num.word{m}}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.nat{+j, +ew, hw0}:
      num.word.lt18(m, x2, 16, 16, b, hm, whole.const.shape(n, Nt.Wd.nat{j}, x1, x2, 16, 16, hw0, {==}, {==}, {==}), {==}, (%ew : {Nt.Test.run(Nt.Test.num{Nt.Num.word{m}}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.word{+j, +w0, +ew, +hw0}:
      %Equal.sym(U32, O.Right(x2, 7n), Wo.Kind.word(j), shape.kind(x2, Wo.Kind.word(j), 16, whole.word.shape(n, j, w0, x1, x2, hw0))) : {U32.is_lt(U32.sub(_, Wo.Kind.word(m)), 1) == b : Bool}
      Equal.trans(Bool, U32.is_lt(U32.sub(Wo.Kind.word(j), Wo.Kind.word(m)), 1), Nat.is_eq(j, m), b,
        Equal.trans(Bool, U32.is_lt(U32.sub(Wo.Kind.word(j), Wo.Kind.word(m)), 1), U32.is_eq(Wo.Kind.word(j), Wo.Kind.word(m)), Nat.is_eq(j, m),
          Wp.sub.lt.one(Wo.Kind.word(j), Wo.Kind.word(m)), Wp.word.kind.eq(j, m, whole.word.le(n, j, w0, x1, x2, hw0), hm)),
        K.some.inj(Bool, Nat.is_eq(j, m), b, (%ew : {Nt.Test.run(Nt.Test.num{Nt.Num.word{m}}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun)))
    case WdClass.u32{+w0, +ew, hw0}:
      num.word.lt18(m, x2, 17, 16, b, hm, whole.const.shape(n, Nt.Wd.u32{w0}, x1, x2, 17, 16, hw0, {==}, {==}, {==}), {==}, (%ew : {Nt.Test.run(Nt.Test.num{Nt.Num.word{m}}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.arr{+a, +s, +k0, +u, +ew, +hw0}:
      +ak = U32.or(16777216, U32.from_nat(Nt.Flat.code(s, k0)))
      %Equal.sym(U32, O.Right(x2, 7n), ak, shape.kind(x2, ak, Bool.pick(U32, u, 80, 16), whole.arr.shape(n, a, s, k0, u, x1, x2, hw0))) : {U32.is_lt(U32.sub(_, Wo.Kind.word(m)), 1) == b : Bool}
      Equal.trans(Bool, U32.is_lt(U32.sub(ak, Wo.Kind.word(m)), 1), False{}, b,
        kind.eq.gt(ak, Wo.Kind.word(m), Q.lt.le.trans(Wo.Kind.word(m), 16777216, ak, Q.le.lt.trans(Wo.Kind.word(m), 50, 16777216, Wp.word.kind.le50(m, hm), {==}), Wp.arr.kind.ge24(U32.from_nat(Nt.Flat.code(s, k0)), whole.arr.lt24(n, a, s, k0, u, x1, x2, hw0)))),
        K.some.inj(Bool, False{}, b, (%ew : {Nt.Test.run(Nt.Test.num{Nt.Num.word{m}}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun)))
    case WdClass.none{+ew, _}: K.none.some(Bool, {TestVal(Ma.Op.kind{}, x1, x2, Wo.Kind.word(m), 1) == b : Bool}, b, (%ew : {Nt.Test.run(Nt.Test.num{Nt.Num.word{m}}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.hdr{+j, +f, +ew, _}: K.none.some(Bool, {TestVal(Ma.Op.kind{}, x1, x2, Wo.Kind.word(m), 1) == b : Bool}, b, (%ew : {Nt.Test.run(Nt.Test.num{Nt.Num.word{m}}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.fwd{+a, +ew, _}: K.none.some(Bool, {TestVal(Ma.Op.kind{}, x1, x2, Wo.Kind.word(m), 1) == b : Bool}, b, (%ew : {Nt.Test.run(Nt.Test.num{Nt.Num.word{m}}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.other{+hsort, _, _, _, _}: K.none.some(Bool, {TestVal(Ma.Op.kind{}, x1, x2, Wo.Kind.word(m), 1) == b : Bool}, b, (%hsort : {Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.num{Nt.Num.word{m}}, _), Nt.Test.calc(Nt.Test.num{Nt.Num.word{m}}, x, y)) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.raw{+hsort, _, _}: K.none.some(Bool, {TestVal(Ma.Op.kind{}, x1, x2, Wo.Kind.word(m), 1) == b : Bool}, b, (%hsort : {Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.num{Nt.Num.word{m}}, _), Nt.Test.calc(Nt.Test.num{Nt.Num.word{m}}, x, y)) == Some{b} : Maybe<&2, Bool>}; hrun))

def sound.num(+n: Re.Nums, t: Nt.Num, +x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  ht: TestOk(n, Nt.Test.num{t}), hx: Re.Is(n, x, x1, x2), +hrun: {Nt.Test.run(Nt.Test.num{t}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.kind{}, x1, x2, Wo.Num.kind(t), 1) == b : Bool}:
  match t ht hrun:
    case Nt.Num.nat{} _ hr: sound.below18.ptr(Nt.Test.num{Nt.Num.nat{}}, 16, 1, 17, n, x, y, x1, x2, b, {==}, {==}, {==}, hx, hr, {==}, _ => _ => _ => {==},
      +q => _ => _ => _ => hr0 => quan.eq.f(q, 16, 1, b, {==}, {==}, {==}, hr0))
    case Nt.Num.u32{} _ hr: sound.below18.ptr(Nt.Test.num{Nt.Num.u32{}}, 17, 1, 18, n, x, y, x1, x2, b, {==}, {==}, {==}, hx, hr, {==}, _ => _ => _ => {==},
      +q => _ => _ => _ => hr0 => quan.eq.f(q, 17, 1, b, {==}, {==}, {==}, hr0))
    case Nt.Num.word{+m} hm hr: sound.num.word.go(n, m, x, y, x1, x2, b, hm, whole.classify(n, x, x1, x2, is.to.whole(n, x, x1, x2, Nt.Test.num{Nt.Num.word{m}}, y, b, hx, hr)), hr)

# Flag tests: ptr (32), data (16), unique (64)
# --------------------------------------------

type FlagOp is Data:
  FlagOp.ptr{}
  FlagOp.data{}
  FlagOp.unique{}

def FlagOp.test(fl: FlagOp) -> Nt.Test:
  match fl:
    case FlagOp.ptr{}: Nt.Test.ptr{}
    case FlagOp.data{}: Nt.Test.data{}
    case FlagOp.unique{}: Nt.Test.unique{}

def FlagOp.mask(fl: FlagOp) -> U32:
  match fl:
    case FlagOp.ptr{}: 32
    case FlagOp.data{}: 16
    case FlagOp.unique{}: 64

def flag.mask.fits(fl: FlagOp) -> {N.fits(7n, U32.to_nat(FlagOp.mask(fl))) == True{} : Bool}:
  match fl:
    case FlagOp.ptr{}: {==}
    case FlagOp.data{}: {==}
    case FlagOp.unique{}: {==}

def flag.from_shape.go(fl: FlagOp, +f: U32, +w: Nt.Wd, +y: Nt.Wd, +b: Bool,
  +hsort: {Nt.Wd.sort(w) == Nt.Sort.value{} : Nt.Sort},
  hp: {U32.is_eq(U32.and(f, 32), 32) == Wd.is_ptr(w) : Bool},
  hd: {U32.is_eq(U32.and(f, 16), 16) == Nt.Wd.is_data(w) : Bool},
  hu: {U32.is_eq(U32.and(f, 64), 64) == Nt.Wd.u(w) : Bool},
  hr: {Nt.Test.run(FlagOp.test(fl), w, y) == Some{b} : Maybe<&2, Bool>}) ->
  {U32.is_eq(U32.and(f, FlagOp.mask(fl)), FlagOp.mask(fl)) == b : Bool}:
  match fl hr:
    case FlagOp.ptr{} hr0:
      +hr1 : {Nt.Test.calc(Nt.Test.ptr{}, w, y) == Some{b} : Maybe<&2, Bool>} = (%hsort : {Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.ptr{}, _), Nt.Test.calc(Nt.Test.ptr{}, w, y)) == Some{b} : Maybe<&2, Bool>}; hr0)
      Equal.trans(Bool, U32.is_eq(U32.and(f, 32), 32), Wd.is_ptr(w), b, hp, K.some.inj(Bool, Wd.is_ptr(w), b, (%calc.ptr.eq(w, y) : {_ == Some{b} : Maybe<&2, Bool>}; hr1)))
    case FlagOp.data{} hr0:
      Equal.trans(Bool, U32.is_eq(U32.and(f, 16), 16), Nt.Wd.is_data(w), b, hd, K.some.inj(Bool, Nt.Wd.is_data(w), b, (%hsort : {Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.data{}, _), Some{Nt.Wd.is_data(w)}) == Some{b} : Maybe<&2, Bool>}; hr0)))
    case FlagOp.unique{} hr0:
      Equal.trans(Bool, U32.is_eq(U32.and(f, 64), 64), Nt.Wd.u(w), b, hu, K.some.inj(Bool, Nt.Wd.u(w), b, (%hsort : {Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.unique{}, _), Some{Nt.Wd.u(w)}) == Some{b} : Maybe<&2, Bool>}; hr0)))

def flag.from_shape(+fl: FlagOp, +x2: U32, +k: U32, +f: U32, +w: Nt.Wd, +y: Nt.Wd, +b: Bool,
  sh: Wp.HiShape(x2, k, f),
  +hsort: {Nt.Wd.sort(w) == Nt.Sort.value{} : Nt.Sort},
  hp: {U32.is_eq(U32.and(f, 32), 32) == Wd.is_ptr(w) : Bool},
  hd: {U32.is_eq(U32.and(f, 16), 16) == Nt.Wd.is_data(w) : Bool},
  hu: {U32.is_eq(U32.and(f, 64), 64) == Nt.Wd.u(w) : Bool},
  hr: {Nt.Test.run(FlagOp.test(fl), w, y) == Some{b} : Maybe<&2, Bool>}) ->
  {U32.is_eq(U32.and(x2, FlagOp.mask(fl)), FlagOp.mask(fl)) == b : Bool}:
  %Equal.sym(U32, U32.and(x2, FlagOp.mask(fl)), U32.and(f, FlagOp.mask(fl)), Wp.shape.and.flags(x2, k, f, FlagOp.mask(fl), sh, flag.mask.fits(fl))) : {U32.is_eq(_, FlagOp.mask(fl)) == b : Bool}
  flag.from_shape.go(fl, f, w, y, b, hsort, hp, hd, hu, hr)

def arr.flag.ptr(u: Bool) -> {U32.is_eq(U32.and(Bool.pick(U32, u, 80, 16), 32), 32) == False{} : Bool}:
  match u:
    case True{}: {==}
    case False{}: {==}

def arr.flag.data(u: Bool) -> {U32.is_eq(U32.and(Bool.pick(U32, u, 80, 16), 16), 16) == True{} : Bool}:
  match u:
    case True{}: {==}
    case False{}: {==}

def arr.flag.uni(u: Bool) -> {U32.is_eq(U32.and(Bool.pick(U32, u, 80, 16), 64), 64) == u : Bool}:
  match u:
    case True{}: {==}
    case False{}: {==}

def flag.head(fl: FlagOp, +x2: U32, +k: U32, +w: Nt.Wd, +y: Nt.Wd, +b: Bool,
  sh: Wp.HiShape(x2, k, 0), +hsort: {Nt.Wd.sort(w) == Nt.Sort.head{} : Nt.Sort},
  hnp: {Wd.is_ptr(w) == False{} : Bool},
  hr: {Nt.Test.run(FlagOp.test(fl), w, y) == Some{b} : Maybe<&2, Bool>}) ->
  {U32.is_eq(U32.and(x2, FlagOp.mask(fl)), FlagOp.mask(fl)) == b : Bool}:
  match fl hr:
    case FlagOp.ptr{} hr0:
      %Equal.sym(U32, U32.and(x2, 32), 0, Wp.shape.and.flags(x2, k, 0, 32, sh, {==})) : {U32.is_eq(_, 32) == b : Bool}
      +hr1 : {Some{Wd.is_ptr(w)} == Some{b} : Maybe<&2, Bool>} = (%calc.ptr.eq(w, y) : {_ == Some{b} : Maybe<&2, Bool>}; (%hsort : {Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.ptr{}, _), Nt.Test.calc(Nt.Test.ptr{}, w, y)) == Some{b} : Maybe<&2, Bool>}; hr0))
      K.some.inj(Bool, False{}, b, (%hnp : {Some{_} == Some{b} : Maybe<&2, Bool>}; hr1))
    case FlagOp.data{} hr0: K.none.some(Bool, {U32.is_eq(U32.and(x2, 16), 16) == b : Bool}, b, (%hsort : {Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.data{}, _), Nt.Test.calc(Nt.Test.data{}, w, y)) == Some{b} : Maybe<&2, Bool>}; hr0))
    case FlagOp.unique{} hr0: K.none.some(Bool, {U32.is_eq(U32.and(x2, 64), 64) == b : Bool}, b, (%hsort : {Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.unique{}, _), Nt.Test.calc(Nt.Test.unique{}, w, y)) == Some{b} : Maybe<&2, Bool>}; hr0))

def flag.bad_sort(fl: FlagOp, +x2: U32, +w: Nt.Wd, +y: Nt.Wd, +b: Bool,
  h0: {Nt.Test.is_ok(Nt.Test.ptr{}, Nt.Wd.sort(w)) == False{} : Bool},
  h1: {Nt.Test.is_ok(Nt.Test.data{}, Nt.Wd.sort(w)) == False{} : Bool},
  h2: {Nt.Test.is_ok(Nt.Test.unique{}, Nt.Wd.sort(w)) == False{} : Bool},
  hr: {Nt.Test.run(FlagOp.test(fl), w, y) == Some{b} : Maybe<&2, Bool>}) ->
  {U32.is_eq(U32.and(x2, FlagOp.mask(fl)), FlagOp.mask(fl)) == b : Bool}:
  match fl hr:
    case FlagOp.ptr{} hr0: K.none.some(Bool, {U32.is_eq(U32.and(x2, 32), 32) == b : Bool}, b, (%h0 : {Nt.Test.run.if(_, Nt.Test.calc(Nt.Test.ptr{}, w, y)) == Some{b} : Maybe<&2, Bool>}; hr0))
    case FlagOp.data{} hr0: K.none.some(Bool, {U32.is_eq(U32.and(x2, 16), 16) == b : Bool}, b, (%h1 : {Nt.Test.run.if(_, Nt.Test.calc(Nt.Test.data{}, w, y)) == Some{b} : Maybe<&2, Bool>}; hr0))
    case FlagOp.unique{} hr0: K.none.some(Bool, {U32.is_eq(U32.and(x2, 64), 64) == b : Bool}, b, (%h2 : {Nt.Test.run.if(_, Nt.Test.calc(Nt.Test.unique{}, w, y)) == Some{b} : Maybe<&2, Bool>}; hr0))

def sound.flag.go(+fl: FlagOp, +n: Re.Nums, +x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  cl: WdClass<n, x, x1, x2>, hrun: {Nt.Test.run(FlagOp.test(fl), x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.high{}, x1, x2, FlagOp.mask(fl), FlagOp.mask(fl)) == b : Bool}:
  match cl:
    case WdClass.small{+k, +f, sh, _, hsort, _, _, _, _, hptr, hdat, huni, _, _, _}:
      flag.from_shape(fl, x2, k, f, x, y, b, sh, hsort, hptr, hdat, huni, hrun)
    case WdClass.ptr_ctor{+k, +j, +d, +a, +u, +ew, +hw0}:
      +h16 = whole.ptr.ctor.lt16(n, k, j, d, a, u, x1, x2, hw0)
      flag.from_shape(fl, x2, O.Right(x2, 7n), Cd.Ptr.flags(d, u, j), Nt.Wd.ptr{Nt.Cell.ctor{k, j}, d, a, u}, y, b, whole.ptr.ctor.shape(n, k, j, d, a, u, x1, x2, hw0), {==},
        Equal.cong(U32, Bool, v => U32.is_eq(v, 32), U32.and(Cd.Ptr.flags(d, u, j), 32), 32, ptr.flags.and32(d, u, j, h16)),
        ptr.flags.and16(d, u, j, h16), ptr.flags.and64(d, u, j, h16), (%ew : {Nt.Test.run(FlagOp.test(fl), _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.ctor{+k, +ew, hw0}:
      flag.from_shape(fl, x2, O.Right(x2, 7n), 16, Nt.Wd.ctor{k}, y, b, whole.ctor.shape(n, k, x1, x2, hw0), {==}, {==}, {==}, {==}, (%ew : {Nt.Test.run(FlagOp.test(fl), _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.odd{+k, +ew, hw0}:
      flag.from_shape(fl, x2, O.Right(x2, 7n), 0, Nt.Wd.odd{k}, y, b, whole.odd.shape(n, k, x1, x2, hw0), {==}, {==}, {==}, {==}, (%ew : {Nt.Test.run(FlagOp.test(fl), _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.nat{+j, +ew, hw0}:
      flag.from_shape(fl, x2, 16, 16, Nt.Wd.nat{j}, y, b, whole.const.shape(n, Nt.Wd.nat{j}, x1, x2, 16, 16, hw0, {==}, {==}, {==}), {==}, {==}, {==}, {==}, (%ew : {Nt.Test.run(FlagOp.test(fl), _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.word{+j, +w0, +ew, hw0}:
      flag.from_shape(fl, x2, Wo.Kind.word(j), 16, Nt.Wd.word{j, w0}, y, b, whole.word.shape(n, j, w0, x1, x2, hw0), {==}, {==}, {==}, {==}, (%ew : {Nt.Test.run(FlagOp.test(fl), _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.u32{+w0, +ew, hw0}:
      flag.from_shape(fl, x2, 17, 16, Nt.Wd.u32{w0}, y, b, whole.const.shape(n, Nt.Wd.u32{w0}, x1, x2, 17, 16, hw0, {==}, {==}, {==}), {==}, {==}, {==}, {==}, (%ew : {Nt.Test.run(FlagOp.test(fl), _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.arr{+a, +s, +k0, +u, +ew, hw0}:
      flag.from_shape(fl, x2, U32.or(16777216, U32.from_nat(Nt.Flat.code(s, k0))), Bool.pick(U32, u, 80, 16), Nt.Wd.arr{a, s, k0, u}, y, b, whole.arr.shape(n, a, s, k0, u, x1, x2, hw0), {==},
        arr.flag.ptr(u), arr.flag.data(u), arr.flag.uni(u),
        (%ew : {Nt.Test.run(FlagOp.test(fl), _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.hdr{+j, +f, +ew, hw0}:
      flag.head(fl, x2, U32.or(15, U32.shln(U32.from_nat(j), 6n)), Nt.Wd.hdr{j, f}, y, b, whole.hdr.shape(n, j, f, x1, x2, hw0), {==}, {==}, (%ew : {Nt.Test.run(FlagOp.test(fl), _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.fwd{+a, +ew, hw0}:
      flag.head(fl, x2, 13, Nt.Wd.fwd{a}, y, b, whole.const.shape(n, Nt.Wd.fwd{a}, x1, x2, 13, 0, hw0, {==}, {==}, {==}), {==}, {==}, (%ew : {Nt.Test.run(FlagOp.test(fl), _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.none{+ew, _}: flag.bad_sort(fl, x2, Nt.Wd.none{}, y, b, {==}, {==}, {==}, (%ew : {Nt.Test.run(FlagOp.test(fl), _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.other{+hsort, _, _, _, _}:
      flag.bad_sort(fl, x2, x, y, b,
        (%Equal.sym(Nt.Sort, Nt.Wd.sort(x), Nt.Sort.other{}, hsort) : {Nt.Test.is_ok(Nt.Test.ptr{}, _) == False{} : Bool}; {==}),
        (%Equal.sym(Nt.Sort, Nt.Wd.sort(x), Nt.Sort.other{}, hsort) : {Nt.Test.is_ok(Nt.Test.data{}, _) == False{} : Bool}; {==}),
        (%Equal.sym(Nt.Sort, Nt.Wd.sort(x), Nt.Sort.other{}, hsort) : {Nt.Test.is_ok(Nt.Test.unique{}, _) == False{} : Bool}; {==}), hrun)
    case WdClass.raw{+hsort, _, _}:
      flag.bad_sort(fl, x2, x, y, b,
        (%Equal.sym(Nt.Sort, Nt.Wd.sort(x), Nt.Sort.raw{}, hsort) : {Nt.Test.is_ok(Nt.Test.ptr{}, _) == False{} : Bool}; {==}),
        (%Equal.sym(Nt.Sort, Nt.Wd.sort(x), Nt.Sort.raw{}, hsort) : {Nt.Test.is_ok(Nt.Test.data{}, _) == False{} : Bool}; {==}),
        (%Equal.sym(Nt.Sort, Nt.Wd.sort(x), Nt.Sort.raw{}, hsort) : {Nt.Test.is_ok(Nt.Test.unique{}, _) == False{} : Bool}; {==}), hrun)

def sound.flag(+fl: FlagOp, +n: Re.Nums, +x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  hx: Re.Is(n, x, x1, x2), +hrun: {Nt.Test.run(FlagOp.test(fl), x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.high{}, x1, x2, FlagOp.mask(fl), FlagOp.mask(fl)) == b : Bool}:
  sound.flag.go(fl, n, x, y, x1, x2, b, whole.classify(n, x, x1, x2, is.to.whole(n, x, x1, x2, FlagOp.test(fl), y, b, hx, hrun)), hrun)

# Soundness for Test.arr (bit 31) and Test.none
# ---------------------------------------------

def arr.f(+x2: U32, +k: U32, +f: U32, +b: Bool, hs: Wp.HiShape(x2, k, f), h24: {U32.is_lt(k, 16777216) == True{} : Bool},
  hr: {Some{False{}} == Some{b} : Maybe<&2, Bool>}) -> {U32.is_eq(U32.and(x2, 2147483648), 2147483648) == b : Bool}:
  %Equal.sym(U32, U32.and(x2, Wo.High(16777216, 0)), Wo.High(U32.and(k, 16777216), U32.and(f, 0)), Wp.shape.and.mask(x2, k, f, 16777216, 0, hs, Wp.fits25.bit24(), {==})) : {U32.is_eq(_, 2147483648) == b : Bool}
  %Equal.sym(U32, U32.and(k, 16777216), 0, Wp.lt24.and.bit24(k, h24)) : {U32.is_eq(Wo.High(_, U32.and(f, 0)), 2147483648) == b : Bool}
  %Equal.sym(U32, U32.and(f, 0), 0, H.u32.and.zero(f)) : {U32.is_eq(Wo.High(0, _), 2147483648) == b : Bool}
  K.some.inj(Bool, False{}, b, hr)

def sound.arr.go(+n: Re.Nums, +x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  cl: WdClass<n, x, x1, x2>, hrun: {Nt.Test.run(Nt.Test.arr{}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.high{}, x1, x2, 2147483648, 2147483648) == b : Bool}:
  match cl:
    case WdClass.small{+k, +f, sh, h16, +hsort, _, _, _, _, _, _, _, +hna, _, _}:
      +hr1 : {Nt.Test.calc(Nt.Test.arr{}, x, y) == Some{b} : Maybe<&2, Bool>} = (%hsort : {Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.arr{}, _), Nt.Test.calc(Nt.Test.arr{}, x, y)) == Some{b} : Maybe<&2, Bool>}; hrun)
      arr.f(x2, k, f, b, sh, Q.lt.trans(k, 16, 16777216, h16, {==}), (%calc.arr.not_arr(x, y, hna) : {_ == Some{b} : Maybe<&2, Bool>}; hr1))
    case WdClass.ptr_ctor{+k, +j, +d, +a, +u, +ew, +hw0}:
      arr.f(x2, O.Right(x2, 7n), Cd.Ptr.flags(d, u, j), b, whole.ptr.ctor.shape(n, k, j, d, a, u, x1, x2, hw0), label.at.lt24(n, k, O.Right(x2, 7n), whole.ptr.ctor.label(n, k, j, d, a, u, x1, x2, hw0)), (%ew : {Nt.Test.run(Nt.Test.arr{}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.ctor{+k, +ew, +hw0}:
      arr.f(x2, O.Right(x2, 7n), 16, b, whole.ctor.shape(n, k, x1, x2, hw0), label.at.lt24(n, k, O.Right(x2, 7n), whole.ctor.label(n, k, x1, x2, hw0)), (%ew : {Nt.Test.run(Nt.Test.arr{}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.odd{+k, +ew, +hw0}:
      arr.f(x2, O.Right(x2, 7n), 0, b, whole.odd.shape(n, k, x1, x2, hw0), label.at.lt24(n, k, O.Right(x2, 7n), whole.odd.label(n, k, x1, x2, hw0)), (%ew : {Nt.Test.run(Nt.Test.arr{}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.nat{+j, +ew, hw0}: arr.f(x2, 16, 16, b, whole.const.shape(n, Nt.Wd.nat{j}, x1, x2, 16, 16, hw0, {==}, {==}, {==}), {==}, (%ew : {Nt.Test.run(Nt.Test.arr{}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.word{+j, +w0, +ew, +hw0}: arr.f(x2, Wo.Kind.word(j), 16, b, whole.word.shape(n, j, w0, x1, x2, hw0), Wp.word.kind.lt24(j, whole.word.le(n, j, w0, x1, x2, hw0)), (%ew : {Nt.Test.run(Nt.Test.arr{}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.u32{+w0, +ew, hw0}: arr.f(x2, 17, 16, b, whole.const.shape(n, Nt.Wd.u32{w0}, x1, x2, 17, 16, hw0, {==}, {==}, {==}), {==}, (%ew : {Nt.Test.run(Nt.Test.arr{}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.arr{+a, +s, +k0, +u, +ew, +hw0}:
      +ak = U32.or(16777216, U32.from_nat(Nt.Flat.code(s, k0)))
      +af = Bool.pick(U32, u, 80, 16)
      %Equal.sym(U32, U32.and(x2, Wo.High(16777216, 0)), Wo.High(U32.and(ak, 16777216), U32.and(af, 0)), Wp.shape.and.mask(x2, ak, af, 16777216, 0, whole.arr.shape(n, a, s, k0, u, x1, x2, hw0), Wp.fits25.bit24(), {==})) : {U32.is_eq(_, 2147483648) == b : Bool}
      %Equal.sym(U32, U32.and(ak, 16777216), 16777216, Wp.arr.kind.and.bit24(U32.from_nat(Nt.Flat.code(s, k0)), whole.arr.lt24(n, a, s, k0, u, x1, x2, hw0))) : {U32.is_eq(Wo.High(_, U32.and(af, 0)), 2147483648) == b : Bool}
      %Equal.sym(U32, U32.and(af, 0), 0, H.u32.and.zero(af)) : {U32.is_eq(Wo.High(16777216, _), 2147483648) == b : Bool}
      K.some.inj(Bool, True{}, b, (%ew : {Nt.Test.run(Nt.Test.arr{}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.hdr{+j, +f, +ew, +hw0}: arr.f(x2, U32.or(15, U32.shln(U32.from_nat(j), 6n)), 0, b, whole.hdr.shape(n, j, f, x1, x2, hw0), Wp.hdr.kind.lt24(j, whole.hdr.fits(n, j, f, x1, x2, hw0)), (%ew : {Nt.Test.run(Nt.Test.arr{}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.fwd{+a, +ew, hw0}: arr.f(x2, 13, 0, b, whole.const.shape(n, Nt.Wd.fwd{a}, x1, x2, 13, 0, hw0, {==}, {==}, {==}), {==}, (%ew : {Nt.Test.run(Nt.Test.arr{}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.none{+ew, _}: K.none.some(Bool, {TestVal(Ma.Op.high{}, x1, x2, 2147483648, 2147483648) == b : Bool}, b, (%ew : {Nt.Test.run(Nt.Test.arr{}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.other{+hsort, _, _, _, _}: K.none.some(Bool, {TestVal(Ma.Op.high{}, x1, x2, 2147483648, 2147483648) == b : Bool}, b, (%hsort : {Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.arr{}, _), Nt.Test.calc(Nt.Test.arr{}, x, y)) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.raw{+hsort, _, _}: K.none.some(Bool, {TestVal(Ma.Op.high{}, x1, x2, 2147483648, 2147483648) == b : Bool}, b, (%hsort : {Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.arr{}, _), Nt.Test.calc(Nt.Test.arr{}, x, y)) == Some{b} : Maybe<&2, Bool>}; hrun))

def none.f(+x1: U32, +x2: U32, +k: U32, +f: U32, +b: Bool, hs: Wp.HiShape(x2, k, f), h24: {U32.is_lt(k, 16777216) == True{} : Bool},
  hr: {Some{False{}} == Some{b} : Maybe<&2, Bool>}) -> {TestVal(Ma.Op.eq{}, x1, x2, 4294967295, 4294967295) == b : Bool}:
  Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 4294967295, 4294967295), False{}, b,
    eq.hi.false(x1, x2, 4294967295, 4294967295, Wp.shape.eq.ne_kind(x2, k, f, 33554431, 127, hs, Wp.fits25.max(), {==}, Q.lt.ne(k, 33554431, Q.lt.trans(k, 16777216, 33554431, h24, {==})))),
    K.some.inj(Bool, False{}, b, hr))

def sound.none.go(+n: Re.Nums, +x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  cl: WdClass<n, x, x1, x2>, hrun: {Nt.Test.run(Nt.Test.none{}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.eq{}, x1, x2, 4294967295, 4294967295) == b : Bool}:
  match cl:
    case WdClass.small{+k, +f, sh, h16, +hsort, _, _, _, _, _, _, _, _, _, +hnn}:
      +hr1 : {Nt.Test.calc(Nt.Test.none{}, x, y) == Some{b} : Maybe<&2, Bool>} = (%hsort : {Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.none{}, _), Nt.Test.calc(Nt.Test.none{}, x, y)) == Some{b} : Maybe<&2, Bool>}; hrun)
      none.f(x1, x2, k, f, b, sh, Q.lt.trans(k, 16, 16777216, h16, {==}), (%calc.none.not_none(x, y, hnn) : {_ == Some{b} : Maybe<&2, Bool>}; hr1))
    case WdClass.ptr_ctor{+k, +j, +d, +a, +u, +ew, +hw0}:
      none.f(x1, x2, O.Right(x2, 7n), Cd.Ptr.flags(d, u, j), b, whole.ptr.ctor.shape(n, k, j, d, a, u, x1, x2, hw0), label.at.lt24(n, k, O.Right(x2, 7n), whole.ptr.ctor.label(n, k, j, d, a, u, x1, x2, hw0)), (%ew : {Nt.Test.run(Nt.Test.none{}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.ctor{+k, +ew, +hw0}:
      none.f(x1, x2, O.Right(x2, 7n), 16, b, whole.ctor.shape(n, k, x1, x2, hw0), label.at.lt24(n, k, O.Right(x2, 7n), whole.ctor.label(n, k, x1, x2, hw0)), (%ew : {Nt.Test.run(Nt.Test.none{}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.odd{+k, +ew, +hw0}:
      none.f(x1, x2, O.Right(x2, 7n), 0, b, whole.odd.shape(n, k, x1, x2, hw0), label.at.lt24(n, k, O.Right(x2, 7n), whole.odd.label(n, k, x1, x2, hw0)), (%ew : {Nt.Test.run(Nt.Test.none{}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.nat{+j, +ew, hw0}: none.f(x1, x2, 16, 16, b, whole.const.shape(n, Nt.Wd.nat{j}, x1, x2, 16, 16, hw0, {==}, {==}, {==}), {==}, (%ew : {Nt.Test.run(Nt.Test.none{}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.word{+j, +w0, +ew, +hw0}: none.f(x1, x2, Wo.Kind.word(j), 16, b, whole.word.shape(n, j, w0, x1, x2, hw0), Wp.word.kind.lt24(j, whole.word.le(n, j, w0, x1, x2, hw0)), (%ew : {Nt.Test.run(Nt.Test.none{}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.u32{+w0, +ew, hw0}: none.f(x1, x2, 17, 16, b, whole.const.shape(n, Nt.Wd.u32{w0}, x1, x2, 17, 16, hw0, {==}, {==}, {==}), {==}, (%ew : {Nt.Test.run(Nt.Test.none{}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.arr{+a, +s, +k0, +u, +ew, hw0}:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 4294967295, 4294967295), False{}, b,
        eq.lo.false(x1, x2, 4294967295, 4294967295, (%Equal.sym(U32, x1, Cd.Low8(a), whole.lo.eq(n, Nt.Wd.arr{a, s, k0, u}, x1, x2, Cd.Low8(a), hw0, {==})) : {U32.is_eq(_, 4294967295) == False{} : Bool}; low8.ne.max(a))),
        K.some.inj(Bool, False{}, b, (%ew : {Nt.Test.run(Nt.Test.none{}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun)))
    case WdClass.none{+ew, +hw0}:
      %Equal.sym(U32, x1, 4294967295, whole.lo.eq(n, Nt.Wd.none{}, x1, x2, 4294967295, hw0, {==})) : {(U32.is_eq(_, 4294967295) && U32.is_eq(x2, 4294967295)) == b : Bool}
      %Equal.sym(U32, x2, 4294967295, whole.hi.eq(n, Nt.Wd.none{}, x1, x2, 4294967295, hw0, {==})) : {(True{} && U32.is_eq(_, 4294967295)) == b : Bool}
      K.some.inj(Bool, True{}, b, (%ew : {Nt.Test.run(Nt.Test.none{}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.hdr{+m, +f, +ew, _}: K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, 4294967295, 4294967295) == b : Bool}, b, (%ew : {Nt.Test.run(Nt.Test.none{}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.fwd{+a, +ew, _}: K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, 4294967295, 4294967295) == b : Bool}, b, (%ew : {Nt.Test.run(Nt.Test.none{}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.other{+hsort, _, _, +hnn, hne}:
      +hr1 : {Nt.Test.calc(Nt.Test.none{}, x, y) == Some{b} : Maybe<&2, Bool>} = (%hsort : {Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.none{}, _), Nt.Test.calc(Nt.Test.none{}, x, y)) == Some{b} : Maybe<&2, Bool>}; hrun)
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 4294967295, 4294967295), False{}, b, hne, K.some.inj(Bool, False{}, b, (%calc.none.not_none(x, y, hnn) : {_ == Some{b} : Maybe<&2, Bool>}; hr1)))
    case WdClass.raw{+hsort, _, _}: K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, 4294967295, 4294967295) == b : Bool}, b, (%hsort : {Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.none{}, _), Nt.Test.calc(Nt.Test.none{}, x, y)) == Some{b} : Maybe<&2, Bool>}; hrun))

# Exact-word tests: lab, same, rfl, nil, small (via Nv.wd.at.f2 + below18.hi.ne)
# -----------------------------------------------------------------------------

def hi.ne.of.kind.if(c: Bool, +hi: U32, +k2: U32, +f2: U32,
  +hk2: {N.fits(Nms.n25(), U32.to_nat(k2)) == True{} : Bool}, +hf2: {N.fits(7n, U32.to_nat(f2)) == True{} : Bool},
  hne: {U32.is_eq(O.Right(hi, 7n), k2) == False{} : Bool}, ec: {U32.is_eq(hi, Wo.High(k2, f2)) == c : Bool}) -> {c == False{} : Bool}:
  match c ec:
    case False{} _: {==}
    case True{} ec0:
      +ek = Equal.trans(U32, O.Right(hi, 7n), O.Right(Wo.High(k2, f2), 7n), k2, Equal.cong(U32, U32, v => O.Right(v, 7n), hi, Wo.High(k2, f2), Q.eq.of(hi, Wo.High(k2, f2), ec0)), high.kind(k2, f2, hk2, hf2))
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, U32.is_eq(k2, k2), False{}, Equal.sym(Bool, U32.is_eq(k2, k2), True{}, Q.eq.same(k2)), (%ek : {U32.is_eq(_, k2) == False{} : Bool}; hne)))

def below18.hi.ne(+n: Re.Nums, +w: Nt.Wd, +lo: U32, +hi: U32, +k2: U32, +f2: U32, +d: U32,
  +hk2: {N.fits(Nms.n25(), U32.to_nat(k2)) == True{} : Bool}, +hf2: {N.fits(7n, U32.to_nat(f2)) == True{} : Bool},
  +had: {U32.is_le(k2, d) == True{} : Bool}, +edc: {U32.sub(d, k2) == 1 : U32}, +hd18: {U32.is_le(d, 18) == True{} : Bool},
  hw: Re.Whole(n, w, lo, hi), hb: {Below18(w, k2, 1, hi) == False{} : Bool}) -> {U32.is_eq(hi, Wo.High(k2, f2)) == False{} : Bool}:
  hi.ne.of.kind.if(U32.is_eq(hi, Wo.High(k2, f2)), hi, k2, f2, hk2, hf2,
    Equal.trans(Bool, U32.is_eq(O.Right(hi, 7n), k2), U32.is_lt(U32.sub(O.Right(hi, 7n), k2), 1), False{},
      Equal.sym(Bool, U32.is_lt(U32.sub(O.Right(hi, 7n), k2), 1), U32.is_eq(O.Right(hi, 7n), k2), Wp.sub.lt.one(O.Right(hi, 7n), k2)),
      Equal.trans(Bool, U32.is_lt(U32.sub(O.Right(hi, 7n), k2), 1), Below18(w, k2, 1, hi), False{}, range.below18(n, w, lo, hi, k2, 1, d, had, edc, hd18, hw), hb)), {==})

def b18.false.hb(ok: Bool, +b18: Bool, +b: Bool,
  h1: {Nt.Test.run.if(ok, Some{b18}) == Some{b} : Maybe<&2, Bool>},
  h2: {Nt.Test.run.if(ok, Some{False{}}) == Some{b} : Maybe<&2, Bool>}) -> {b18 == False{} : Bool}:
  match ok h1 h2:
    case True{} a c: Equal.trans(Bool, b18, b, False{}, K.some.inj(Bool, b18, b, a), Equal.sym(Bool, False{}, b, K.some.inj(Bool, False{}, b, c)))
    case False{} _ c: K.none.some(Bool, {b18 == False{} : Bool}, b, c)

def b18.false.eb(ok: Bool, +b: Bool, h2: {Nt.Test.run.if(ok, Some{False{}}) == Some{b} : Maybe<&2, Bool>}) -> {False{} == b : Bool}:
  match ok h2:
    case True{} c: K.some.inj(Bool, False{}, b, c)
    case False{} c: K.none.some(Bool, {False{} == b : Bool}, b, c)

def b18.at.def(+o: Nt.Test, +k2: U32, +f2: U32, +d: U32,
  +n: Re.Nums, +w0: Nt.Wd, +x1: U32, +x2: U32, +b: Bool, -R: Bool -> Bool,
  +hk2: {N.fits(Nms.n25(), U32.to_nat(k2)) == True{} : Bool}, +hf2: {N.fits(7n, U32.to_nat(f2)) == True{} : Bool},
  +had: {U32.is_le(k2, d) == True{} : Bool}, +edc: {U32.sub(d, k2) == 1 : U32}, +hd18: {U32.is_le(d, 18) == True{} : Bool},
  hrf: {R(False{}) == False{} : Bool}, hw0: Re.Whole(n, w0, x1, x2),
  +h1: {Nt.Test.run.if(Nt.Test.is_ok(o, Nt.Wd.sort(w0)), Some{False{}}) == Some{b} : Maybe<&2, Bool>},
  h2: {Nt.Test.run.if(Nt.Test.is_ok(o, Nt.Wd.sort(w0)), Some{False{}}) == Nt.Test.run.if(Nt.Test.is_ok(o, Nt.Wd.sort(w0)), Some{Below18(w0, k2, 1, x2)}) : Maybe<&2, Bool>}) ->
  {R(U32.is_eq(x2, Wo.High(k2, f2))) == b : Bool}:
  +hb = b18.false.hb(Nt.Test.is_ok(o, Nt.Wd.sort(w0)), Below18(w0, k2, 1, x2), b,
    Equal.trans(Maybe<&2, Bool>, Nt.Test.run.if(Nt.Test.is_ok(o, Nt.Wd.sort(w0)), Some{Below18(w0, k2, 1, x2)}), Nt.Test.run.if(Nt.Test.is_ok(o, Nt.Wd.sort(w0)), Some{False{}}), Some{b},
      Equal.sym(Maybe<&2, Bool>, Nt.Test.run.if(Nt.Test.is_ok(o, Nt.Wd.sort(w0)), Some{False{}}), Nt.Test.run.if(Nt.Test.is_ok(o, Nt.Wd.sort(w0)), Some{Below18(w0, k2, 1, x2)}), h2), h1), h1)
  %Equal.sym(Bool, U32.is_eq(x2, Wo.High(k2, f2)), False{}, below18.hi.ne(n, w0, x1, x2, k2, f2, d, hk2, hf2, had, edc, hd18, hw0, hb)) : {R(_) == b : Bool}
  Equal.trans(Bool, R(False{}), False{}, b, hrf, b18.false.eb(Nt.Test.is_ok(o, Nt.Wd.sort(w0)), b, h1))

def b18.at.ptr.def(+k2: U32, +f2: U32, +d: U32, +n: Re.Nums, +t0: Nt.Cell, +d0: Bool, +a0: Nat, +u0: Bool,
  +x1: U32, +x2: U32, +b: Bool, -R: Bool -> Bool,
  +hk2: {N.fits(Nms.n25(), U32.to_nat(k2)) == True{} : Bool}, +hf2: {N.fits(7n, U32.to_nat(f2)) == True{} : Bool},
  +had: {U32.is_le(k2, d) == True{} : Bool}, +edc: {U32.sub(d, k2) == 1 : U32}, +hd18: {U32.is_le(d, 18) == True{} : Bool},
  hrf: {R(False{}) == False{} : Bool}, hw1: Re.Whole(n, Nt.Wd.ptr{t0, d0, a0, u0}, x1, x2),
  h10: {Some{False{}} == Some{b} : Maybe<&2, Bool>},
  h20: {Some{False{}} == Some{Below18(Nt.Wd.ptr{t0, d0, a0, u0}, k2, 1, x2)} : Maybe<&2, Bool>}) ->
  {R(U32.is_eq(x2, Wo.High(k2, f2))) == b : Bool}:
  %Equal.sym(Bool, U32.is_eq(x2, Wo.High(k2, f2)), False{}, below18.hi.ne(n, Nt.Wd.ptr{t0, d0, a0, u0}, x1, x2, k2, f2, d, hk2, hf2, had, edc, hd18, hw1, Equal.sym(Bool, False{}, Below18(Nt.Wd.ptr{t0, d0, a0, u0}, k2, 1, x2), K.some.inj(Bool, False{}, Below18(Nt.Wd.ptr{t0, d0, a0, u0}, k2, 1, x2), h20)))) : {R(_) == b : Bool}
  Equal.trans(Bool, R(False{}), False{}, b, hrf, K.some.inj(Bool, False{}, b, h10))

def b18.at.ptr.pair(+k2: U32, +f2: U32, +d: U32, +n: Re.Nums, +q: Bk.Quan, +d0: Bool, +a0: Nat, +u0: Bool,
  +x1: U32, +x2: U32, +b: Bool, -R: Bool -> Bool,
  +hk2: {N.fits(Nms.n25(), U32.to_nat(k2)) == True{} : Bool}, +hf2: {N.fits(7n, U32.to_nat(f2)) == True{} : Bool},
  +had: {U32.is_le(k2, d) == True{} : Bool}, +edc: {U32.sub(d, k2) == 1 : U32}, +hd18: {U32.is_le(d, 18) == True{} : Bool},
  hrf: {R(False{}) == False{} : Bool}, hw1: Re.Whole(n, Nt.Wd.ptr{Nt.Cell.pair{q}, d0, a0, u0}, x1, x2),
  hpq0: {U32.is_lt(U32.sub(Wo.Kind.pair(q), k2), 1) == False{} : Bool}, hb0: {False{} == b : Bool}) ->
  {R(U32.is_eq(x2, Wo.High(k2, f2))) == b : Bool}:
  %Equal.sym(Bool, U32.is_eq(x2, Wo.High(k2, f2)), False{}, below18.hi.ne(n, Nt.Wd.ptr{Nt.Cell.pair{q}, d0, a0, u0}, x1, x2, k2, f2, d, hk2, hf2, had, edc, hd18, hw1, hpq0)) : {R(_) == b : Bool}
  Equal.trans(Bool, R(False{}), False{}, b, hrf, hb0)

def quan.not_eq1(q: Bk.Quan, +k2: U32,
  h0: {U32.is_lt(U32.sub(6, k2), 1) == False{} : Bool},
  h1: {U32.is_lt(U32.sub(7, k2), 1) == False{} : Bool},
  h2: {U32.is_lt(U32.sub(8, k2), 1) == False{} : Bool}) -> {U32.is_lt(U32.sub(Wo.Kind.pair(q), k2), 1) == False{} : Bool}:
  match q:
    case Bk.Quan.Q0{}: h0
    case Bk.Quan.Q1{}: h1
    case Bk.Quan.Q2{}: h2

# Direct hi.ne.at for single-ctor targets (lab=3, rfl=4, nil=6, nat=7):
def b18.at.f(+idx: Nat, +o: Nt.Test, +k2: U32, +f2: U32, +d: U32,
  +n: Re.Nums, +x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool, -R: Bool -> Bool,
  +hk2: {N.fits(Nms.n25(), U32.to_nat(k2)) == True{} : Bool}, +hf2: {N.fits(7n, U32.to_nat(f2)) == True{} : Bool},
  +had: {U32.is_le(k2, d) == True{} : Bool}, +edc: {U32.sub(d, k2) == 1 : U32}, +hd18: {U32.is_le(d, 18) == True{} : Bool},
  +hrf: {R(False{}) == False{} : Bool},
  hx: Re.Is(n, x, x1, x2), +hrun: {Nt.Test.run(o, x, y) == Some{b} : Maybe<&2, Bool>},
  ew: {Nv.wd.sees(K.P2(Maybe<&2, Bool>, Maybe<&2, Bool>), Nv.wd.mask_f2(0n, idx, K.P2(Maybe<&2, Bool>, Maybe<&2, Bool>),
         w0 => (Nt.Test.run(o, w0, y), Nt.Test.run.if(Nt.Test.is_ok(o, Nt.Wd.sort(w0)), Some{Below18(w0, k2, 1, x2)})),
         w0 => (Nt.Test.run.if(Nt.Test.is_ok(o, Nt.Wd.sort(w0)), Some{False{}}), Nt.Test.run.if(Nt.Test.is_ok(o, Nt.Wd.sort(w0)), Some{False{}})))) == Nv.wd.sees(K.P2(Maybe<&2, Bool>, Maybe<&2, Bool>), Nv.wd.def_f(K.P2(Maybe<&2, Bool>, Maybe<&2, Bool>),
         w0 => (Nt.Test.run.if(Nt.Test.is_ok(o, Nt.Wd.sort(w0)), Some{False{}}), Nt.Test.run.if(Nt.Test.is_ok(o, Nt.Wd.sort(w0)), Some{False{}})))) : Nt.Wd -> K.P2(Maybe<&2, Bool>, Maybe<&2, Bool>) -> Type},
  ep: @+d0: Bool -> @+a0: Nat -> @+u0: Bool ->
      {Nv.cell.sees(K.P2(Maybe<&2, Bool>, Maybe<&2, Bool>), Nv.cell.mask_f(1n, K.P2(Maybe<&2, Bool>, Maybe<&2, Bool>),
         t => (Nt.Test.run(o, Nt.Wd.ptr{t, d0, a0, u0}, y), Some{Below18(Nt.Wd.ptr{t, d0, a0, u0}, k2, 1, x2)}),
         _ => (Some{False{}}, Some{False{}}))) == Nv.cell.sees(K.P2(Maybe<&2, Bool>, Maybe<&2, Bool>), Nv.cell.def_f(K.P2(Maybe<&2, Bool>, Maybe<&2, Bool>), _ => (Some{False{}}, Some{False{}}))) : Nt.Cell -> K.P2(Maybe<&2, Bool>, Maybe<&2, Bool>) -> Type},
  hp: @+q: Bk.Quan -> {U32.is_lt(U32.sub(Wo.Kind.pair(q), k2), 1) == False{} : Bool},
  hpq: @+q: Bk.Quan -> @+d0: Bool -> @+a0: Nat -> @+u0: Bool -> {Nt.Test.run(o, Nt.Wd.ptr{Nt.Cell.pair{q}, d0, a0, u0}, y) == Some{b} : Maybe<&2, Bool>} -> {False{} == b : Bool},
  hit: Nv.Wd.HitF(idx, K.P2(Maybe<&2, Bool>, Maybe<&2, Bool>),
    w0 => (Nt.Test.run(o, w0, y), Nt.Test.run.if(Nt.Test.is_ok(o, Nt.Wd.sort(w0)), Some{Below18(w0, k2, 1, x2)})),
    w0 => pr => Re.Whole(n, w0, x1, x2) -> {K.p2.fst(Maybe<&2, Bool>, Maybe<&2, Bool>, pr) == Some{b} : Maybe<&2, Bool>} -> {K.p2.snd(Maybe<&2, Bool>, Maybe<&2, Bool>, pr) == Nt.Test.run.if(Nt.Test.is_ok(o, Nt.Wd.sort(w0)), Some{Below18(w0, k2, 1, x2)}) : Maybe<&2, Bool>} -> {R(U32.is_eq(x2, Wo.High(k2, f2))) == b : Bool})) ->
  {R(U32.is_eq(x2, Wo.High(k2, f2))) == b : Bool}:
  +hw = is.to.whole(n, x, x1, x2, o, y, b, hx, hrun)
  Nv.wd.at.f2(0n, idx, K.P2(Maybe<&2, Bool>, Maybe<&2, Bool>), x,
    w0 => (Nt.Test.run(o, w0, y), Nt.Test.run.if(Nt.Test.is_ok(o, Nt.Wd.sort(w0)), Some{Below18(w0, k2, 1, x2)})),
    w0 => (Nt.Test.run.if(Nt.Test.is_ok(o, Nt.Wd.sort(w0)), Some{False{}}), Nt.Test.run.if(Nt.Test.is_ok(o, Nt.Wd.sort(w0)), Some{False{}})),
    w0 => pr => Re.Whole(n, w0, x1, x2) -> {K.p2.fst(Maybe<&2, Bool>, Maybe<&2, Bool>, pr) == Some{b} : Maybe<&2, Bool>} -> {K.p2.snd(Maybe<&2, Bool>, Maybe<&2, Bool>, pr) == Nt.Test.run.if(Nt.Test.is_ok(o, Nt.Wd.sort(w0)), Some{Below18(w0, k2, 1, x2)}) : Maybe<&2, Bool>} -> {R(U32.is_eq(x2, Wo.High(k2, f2))) == b : Bool},
    +w0 => hw0 => h1 => h2 => b18.at.def(o, k2, f2, d, n, w0, x1, x2, b, R, hk2, hf2, had, edc, hd18, hrf, hw0, h1, h2),
    ew,
    +t => +d0 => +a0 => +u0 => hw0 => h1 => _ =>
      Nv.cell.at.f(1n, K.P2(Maybe<&2, Bool>, Maybe<&2, Bool>), t,
        t0 => (Nt.Test.run(o, Nt.Wd.ptr{t0, d0, a0, u0}, y), Some{Below18(Nt.Wd.ptr{t0, d0, a0, u0}, k2, 1, x2)}),
        _ => (Some{False{}}, Some{False{}}),
        t0 => pr => Re.Whole(n, Nt.Wd.ptr{t0, d0, a0, u0}, x1, x2) -> {K.p2.fst(Maybe<&2, Bool>, Maybe<&2, Bool>, pr) == Some{b} : Maybe<&2, Bool>} -> {K.p2.snd(Maybe<&2, Bool>, Maybe<&2, Bool>, pr) == Some{Below18(Nt.Wd.ptr{t0, d0, a0, u0}, k2, 1, x2)} : Maybe<&2, Bool>} -> {R(U32.is_eq(x2, Wo.High(k2, f2))) == b : Bool},
        +t0 => hw1 => h10 => h20 => b18.at.ptr.def(k2, f2, d, n, t0, d0, a0, u0, x1, x2, b, R, hk2, hf2, had, edc, hd18, hrf, hw1, h10, h20),
        ep(d0, a0, u0),
        +q => hw1 => h10 => _ => b18.at.ptr.pair(k2, f2, d, n, q, d0, a0, u0, x1, x2, b, R, hk2, hf2, had, edc, hd18, hrf, hw1, hp(q), hpq(q, d0, a0, u0, h10)))(hw0)(h1)({==}),
    hit)(hw)(hrun)({==})

def sound.lab.hit(+n: Re.Nums, +j: Re.Bs(), +k: Re.Bs(), +xk: U32, +x1: U32, +x2: U32, +b: Bool,
  hinj: LabelsInj(n), +hkl: Re.Label.at(n, k, xk), +hw0: Re.Whole(n, Nt.Wd.lab{j}, x1, x2),
  hr: {Some{Sd.Name.is_eq(j, k)} == Some{b} : Maybe<&2, Bool>}) -> {(U32.is_eq(x1, xk) && U32.is_eq(x2, Wo.High(5, 16))) == b : Bool}:
  %Equal.sym(U32, x2, Wo.High(5, 16), whole.hi.eq(n, Nt.Wd.lab{j}, x1, x2, Wo.High(5, 16), hw0, {==})) : {(U32.is_eq(x1, xk) && U32.is_eq(_, Wo.High(5, 16))) == b : Bool}
  Equal.trans(Bool, U32.is_eq(x1, xk) && True{}, Sd.Name.is_eq(j, k), b,
    Equal.trans(Bool, U32.is_eq(x1, xk) && True{}, U32.is_eq(x1, xk), Sd.Name.is_eq(j, k), K.and.t(U32.is_eq(x1, xk)), label.eq(n, j, k, x1, xk, hinj, whole.lab.label(n, j, x1, x2, hw0), hkl)),
    K.some.inj(Bool, Sd.Name.is_eq(j, k), b, hr))

def sound.lab(+n: Re.Nums, +k: Re.Bs(), +x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  hinj: LabelsInj(n), +hlk: Re.Label(n, k), hx: Re.Is(n, x, x1, x2),
  hrun: {Nt.Test.run(Nt.Test.lab{k}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.eq{}, x1, x2, Re.Number(n, Cd.Word32.label{k}), Wo.High(5, 16)) == b : Bool}:
  (+xk, +hkl) = hlk
  %Equal.sym(U32, Re.Number(n, Cd.Word32.label{k}), xk, num.label(n, k, xk, hkl)) : {TestVal(Ma.Op.eq{}, x1, x2, _, Wo.High(5, 16)) == b : Bool}
  b18.at.f(3n, Nt.Test.lab{k}, 5, 16, 6, n, x, y, x1, x2, b, c => U32.is_eq(x1, xk) && c, {==}, {==}, {==}, {==}, {==}, K.and.f(U32.is_eq(x1, xk)), hx, hrun,
    {==}, _ => _ => _ => {==}, +q => quan.not_eq1(q, 5, {==}, {==}, {==}),
    _ => _ => _ => _ => hr0 => K.some.inj(Bool, False{}, b, hr0),
    +j => +hw0 => hr => _ => sound.lab.hit(n, j, k, xk, x1, x2, b, hinj, hkl, hw0, hr))

def sound.same.hit(+n: Re.Nums, +j: Re.Bs(), +k: Re.Bs(), +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  hinj: LabelsInj(n), +hx0: Re.Whole(n, Nt.Wd.lab{j}, x1, x2), +hy0: Re.Whole(n, Nt.Wd.lab{k}, y1, y2),
  hr0: {Some{Sd.Name.is_eq(j, k)} == Some{b} : Maybe<&2, Bool>}) -> {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}:
  %Equal.sym(U32, x2, Wo.High(5, 16), whole.hi.eq(n, Nt.Wd.lab{j}, x1, x2, Wo.High(5, 16), hx0, {==})) : {(U32.is_eq(x1, y1) && U32.is_eq(_, y2)) == b : Bool}
  %Equal.sym(U32, y2, Wo.High(5, 16), whole.hi.eq(n, Nt.Wd.lab{k}, y1, y2, Wo.High(5, 16), hy0, {==})) : {(U32.is_eq(x1, y1) && U32.is_eq(Wo.High(5, 16), _)) == b : Bool}
  Equal.trans(Bool, U32.is_eq(x1, y1) && True{}, Sd.Name.is_eq(j, k), b,
    Equal.trans(Bool, U32.is_eq(x1, y1) && True{}, U32.is_eq(x1, y1), Sd.Name.is_eq(j, k), K.and.t(U32.is_eq(x1, y1)), label.eq(n, j, k, x1, y1, hinj, whole.lab.label(n, j, x1, x2, hx0), whole.lab.label(n, k, y1, y2, hy0))),
    K.some.inj(Bool, Sd.Name.is_eq(j, k), b, hr0))

def sound.same(+n: Re.Nums, x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  hinj: LabelsInj(n), hx: Re.Is(n, x, x1, x2), hy: Re.Is(n, y, y1, y2),
  hrun: {Nt.Test.run(Nt.Test.same{}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}:
  Nv.wd.at.f(3n, Maybe<&2, Bool>, x, x0 => Nt.Test.run(Nt.Test.same{}, x0, y), _ => None{},
    x0 => r => Re.Is(n, x0, x1, x2) -> {r == Some{b} : Maybe<&2, Bool>} -> {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool},
    _ => _ => hr => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr), {==},
    +j => +hx0 => hr =>
      Nv.wd.at.f(3n, Maybe<&2, Bool>, y, y0 => Nt.Test.run(Nt.Test.same{}, Nt.Wd.lab{j}, y0), _ => None{},
        y0 => r => Re.Is(n, y0, y1, y2) -> {r == Some{b} : Maybe<&2, Bool>} -> {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool},
        _ => _ => hr0 => K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr0), {==},
        +k => +hy0 => hr0 => sound.same.hit(n, j, k, x1, x2, y1, y2, b, hinj, hx0, hy0, hr0))(hy)(hr))(hx)(hrun)

def sound.rfl.hit(+n: Re.Nums, +x1: U32, +x2: U32, +b: Bool, +hw0: Re.Whole(n, Nt.Wd.rfl{}, x1, x2),
  hr: {Some{True{}} == Some{b} : Maybe<&2, Bool>}) -> {(U32.is_eq(x1, 0) && U32.is_eq(x2, Wo.High(2, 16))) == b : Bool}:
  %Equal.sym(U32, x1, 0, whole.lo.eq(n, Nt.Wd.rfl{}, x1, x2, 0, hw0, {==})) : {(U32.is_eq(_, 0) && U32.is_eq(x2, Wo.High(2, 16))) == b : Bool}
  %Equal.sym(U32, x2, Wo.High(2, 16), whole.hi.eq(n, Nt.Wd.rfl{}, x1, x2, Wo.High(2, 16), hw0, {==})) : {(True{} && U32.is_eq(_, Wo.High(2, 16))) == b : Bool}
  K.some.inj(Bool, True{}, b, hr)

def sound.rfl(+n: Re.Nums, +x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  hx: Re.Is(n, x, x1, x2), hrun: {Nt.Test.run(Nt.Test.rfl{}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(2, 16)) == b : Bool}:
  b18.at.f(4n, Nt.Test.rfl{}, 2, 16, 3, n, x, y, x1, x2, b, c => U32.is_eq(x1, 0) && c, {==}, {==}, {==}, {==}, {==}, K.and.f(U32.is_eq(x1, 0)), hx, hrun,
    {==}, _ => _ => _ => {==}, +q => quan.not_eq1(q, 2, {==}, {==}, {==}),
    _ => _ => _ => _ => hr0 => K.some.inj(Bool, False{}, b, hr0),
    +hw0 => hr => _ => sound.rfl.hit(n, x1, x2, b, hw0, hr))

def sound.nil.hit(+n: Re.Nums, +x1: U32, +x2: U32, +b: Bool, +hw0: Re.Whole(n, Nt.Wd.nil{}, x1, x2),
  hr: {Some{True{}} == Some{b} : Maybe<&2, Bool>}) -> {(U32.is_eq(x1, 0) && U32.is_eq(x2, Wo.High(4, 0))) == b : Bool}:
  %Equal.sym(U32, x1, 0, whole.lo.eq(n, Nt.Wd.nil{}, x1, x2, 0, hw0, {==})) : {(U32.is_eq(_, 0) && U32.is_eq(x2, Wo.High(4, 0))) == b : Bool}
  %Equal.sym(U32, x2, Wo.High(4, 0), whole.hi.eq(n, Nt.Wd.nil{}, x1, x2, Wo.High(4, 0), hw0, {==})) : {(True{} && U32.is_eq(_, Wo.High(4, 0))) == b : Bool}
  K.some.inj(Bool, True{}, b, hr)

def sound.nil(+n: Re.Nums, +x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  hx: Re.Is(n, x, x1, x2), hrun: {Nt.Test.run(Nt.Test.nil{}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(4, 0)) == b : Bool}:
  b18.at.f(6n, Nt.Test.nil{}, 4, 0, 5, n, x, y, x1, x2, b, c => U32.is_eq(x1, 0) && c, {==}, {==}, {==}, {==}, {==}, K.and.f(U32.is_eq(x1, 0)), hx, hrun,
    {==}, _ => _ => _ => {==}, +q => quan.not_eq1(q, 4, {==}, {==}, {==}),
    _ => _ => _ => _ => hr0 => K.some.inj(Bool, False{}, b, hr0),
    +hw0 => hr => _ => sound.nil.hit(n, x1, x2, b, hw0, hr))

def sound.small.hit(+n: Re.Nums, +m: Nat, +x1: U32, +x2: U32, +b: Bool, +hw0: Re.Whole(n, Nt.Wd.nat{m}, x1, x2),
  hr: {Some{Bool.not(Nt.Nat.is_top(m))} == Some{b} : Maybe<&2, Bool>}) -> {(U32.is_eq(x2, Wo.High(16, 16)) && U32.is_lt(x1, 4294967295)) == b : Bool}:
  +hfit = Wp.fit.ok(Nt.Nat.fits(m), Nt.Wd.nat{m}, whole.fit(n, Nt.Wd.nat{m}, x1, x2, hw0))
  +h32 = Equal.trans(Bool, N.fits(Nms.n32(), m), Nt.Nat.fits(m), True{}, Equal.sym(Bool, Nt.Nat.fits(m), N.fits(Nms.n32(), m), Wp.nat.fits.eq(m)), hfit)
  %Equal.sym(U32, x1, U32.from_nat(m), whole.lo.eq(n, Nt.Wd.nat{m}, x1, x2, U32.from_nat(m), hw0, {==})) : {(U32.is_eq(x2, Wo.High(16, 16)) && U32.is_lt(_, 4294967295)) == b : Bool}
  %Equal.sym(U32, x2, Wo.High(16, 16), whole.hi.eq(n, Nt.Wd.nat{m}, x1, x2, Wo.High(16, 16), hw0, {==})) : {(U32.is_eq(_, Wo.High(16, 16)) && U32.is_lt(U32.from_nat(m), 4294967295)) == b : Bool}
  Equal.trans(Bool, U32.is_lt(U32.from_nat(m), 4294967295), Bool.not(Nt.Nat.is_top(m)), b,
    Equal.trans(Bool, U32.is_lt(U32.from_nat(m), 4294967295), N.fits(Nms.n32(), 1n+m), Bool.not(Nt.Nat.is_top(m)),
      Q.below.top(m, h32),
      Equal.trans(Bool, N.fits(Nms.n32(), 1n+m), Nt.Nat.fits(1n+m), Bool.not(Nt.Nat.fits(m) && Bool.not(Nt.Nat.fits(1n+m))),
        Equal.sym(Bool, Nt.Nat.fits(1n+m), N.fits(Nms.n32(), 1n+m), Wp.nat.fits.eq(1n+m)),
        (%Equal.sym(Bool, Nt.Nat.fits(m), True{}, hfit) : {Nt.Nat.fits(1n+m) == Bool.not(_ && Bool.not(Nt.Nat.fits(1n+m))) : Bool};
         Equal.sym(Bool, Bool.not(Bool.not(Nt.Nat.fits(1n+m))), Nt.Nat.fits(1n+m), Wp.bool.not.not(Nt.Nat.fits(1n+m)))))),
    K.some.inj(Bool, Bool.not(Nt.Nat.is_top(m)), b, hr))

def sound.small(+n: Re.Nums, +x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  hx: Re.Is(n, x, x1, x2), hrun: {Nt.Test.run(Nt.Test.small{}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.near{}, x1, x2, 0, Wo.High(16, 16)) == b : Bool}:
  Equal.trans(Bool, TestVal(Ma.Op.near{}, x1, x2, 0, Wo.High(16, 16)), U32.is_eq(x2, Wo.High(16, 16)) && U32.is_lt(x1, 4294967295), b,
    near.zero(x1, x2, Wo.High(16, 16)),
    b18.at.f(7n, Nt.Test.small{}, 16, 16, 17, n, x, y, x1, x2, b, c => c && U32.is_lt(x1, 4294967295), {==}, {==}, {==}, {==}, {==}, {==}, hx, hrun,
      {==}, _ => _ => _ => {==}, +q => quan.not_eq1(q, 16, {==}, {==}, {==}),
      _ => _ => _ => _ => hr0 => K.some.inj(Bool, False{}, b, hr0),
      +m => +hw0 => hr => _ => sound.small.hit(n, m, x1, x2, b, hw0, hr)))

# Soundness for Test.bits
# -----------------------

def shape.bits.eq(+hi: U32, +k: U32, +f: U32, +hs: Wp.HiShape(hi, k, f)) ->
  {U32.is_eq(U32.and(hi, 4294967167), Wo.Word.false()) == ((U32.is_eq(k, 64) || U32.is_eq(k, 65)) && U32.is_eq(f, 16)) : Bool}:
  (_, hs2) = hs
  (+hk, +hf) = hs2
  %Equal.sym(U32, U32.and(hi, Wo.High(33554430, 127)), Wo.High(U32.and(k, 33554430), U32.and(f, 127)), Wp.shape.and.mask(hi, k, f, 33554430, 127, hs, Wp.fits25.max_even(), {==})) :
    {U32.is_eq(_, Wo.High(64, 16)) == ((U32.is_eq(k, 64) || U32.is_eq(k, 65)) && U32.is_eq(f, 16)) : Bool}
  +wf = N.from(7n, U32.to_nat(f))
  +ef127 : {U32.and(f, 127) == f : U32} =
    (%Equal.sym(U32, f, U32{Wp.Pad7(wf)}, Wp.u32.pad7(f, hf)) : {U32.and(_, 127) == _ : U32};
     Equal.trans(U32, U32.and(U32{Wp.Pad7(wf)}, U32{Wp.Pad7(W.ones(7n))}), U32{Wp.Pad7(Word.and(7n, wf, W.ones(7n)))}, U32{Wp.Pad7(wf)},
       Wp.and.pad7(wf, W.ones(7n)), Equal.cong(Word(7n), U32, v => U32{Wp.Pad7(v)}, Word.and(7n, wf, W.ones(7n)), wf, W.and.ones(7n, wf))))
  +wk = N.from(Nms.n25(), U32.to_nat(k))
  +hk_and : {N.fits(Nms.n25(), U32.to_nat(U32.and(k, 33554430))) == True{} : Bool} =
    (%Equal.sym(U32, k, U32{Wp.Pad25(wk)}, Wp.u32.pad25(k, hk)) : {N.fits(Nms.n25(), U32.to_nat(U32.and(_, 33554430))) == True{} : Bool};
     %Equal.sym(U32, U32.and(U32{Wp.Pad25(wk)}, U32{Wp.Pad25(WCon{False{}, W.ones(Nms.n24())})}), U32{Wp.Pad25(Word.and(Nms.n25(), wk, WCon{False{}, W.ones(Nms.n24())}))},
       Wp.and.pad25(wk, WCon{False{}, W.ones(Nms.n24())})) : {N.fits(Nms.n25(), U32.to_nat(_)) == True{} : Bool};
     Wp.pad25.fits(Word.and(Nms.n25(), wk, WCon{False{}, W.ones(Nms.n24())})))
  %Equal.sym(U32, U32.and(f, 127), f, ef127) : {U32.is_eq(Wo.High(U32.and(k, 33554430), _), Wo.High(64, 16)) == ((U32.is_eq(k, 64) || U32.is_eq(k, 65)) && U32.is_eq(f, 16)) : Bool}
  Equal.trans(Bool, U32.is_eq(Wo.High(U32.and(k, 33554430), f), Wo.High(64, 16)), U32.is_eq(U32.and(k, 33554430), 64) && U32.is_eq(f, 16), (U32.is_eq(k, 64) || U32.is_eq(k, 65)) && U32.is_eq(f, 16),
    Wp.high.eq(U32.and(k, 33554430), f, 64, 16, hk_and, hf, {==}, {==}),
    Equal.cong(Bool, Bool, c => c && U32.is_eq(f, 16), U32.is_eq(U32.and(k, 33554430), 64), U32.is_eq(k, 64) || U32.is_eq(k, 65), Wp.kind.bool.mask(k, hk)))

def shape.bits.false.f(+hi: U32, +k: U32, +f: U32, hs: Wp.HiShape(hi, k, f), hf: {U32.is_eq(f, 16) == False{} : Bool}) ->
  {U32.is_eq(U32.and(hi, 4294967167), Wo.Word.false()) == False{} : Bool}:
  Equal.trans(Bool, U32.is_eq(U32.and(hi, 4294967167), Wo.Word.false()), (U32.is_eq(k, 64) || U32.is_eq(k, 65)) && U32.is_eq(f, 16), False{},
    shape.bits.eq(hi, k, f, hs), (%Equal.sym(Bool, U32.is_eq(f, 16), False{}, hf) : {((U32.is_eq(k, 64) || U32.is_eq(k, 65)) && _) == False{} : Bool}; K.and.f(U32.is_eq(k, 64) || U32.is_eq(k, 65))))

def shape.bits.false.k(+hi: U32, +k: U32, +f: U32, hs: Wp.HiShape(hi, k, f),
  h64: {U32.is_eq(k, 64) == False{} : Bool}, h65: {U32.is_eq(k, 65) == False{} : Bool}) ->
  {U32.is_eq(U32.and(hi, 4294967167), Wo.Word.false()) == False{} : Bool}:
  Equal.trans(Bool, U32.is_eq(U32.and(hi, 4294967167), Wo.Word.false()), (U32.is_eq(k, 64) || U32.is_eq(k, 65)) && U32.is_eq(f, 16), False{},
    shape.bits.eq(hi, k, f, hs), (%Equal.sym(Bool, U32.is_eq(k, 64), False{}, h64) : {((_ || U32.is_eq(k, 65)) && U32.is_eq(f, 16)) == False{} : Bool}; %Equal.sym(Bool, U32.is_eq(k, 65), False{}, h65) : {(_ && U32.is_eq(f, 16)) == False{} : Bool}; {==}))

def ctor.unbit.ne(+ls: Lb.Labels, +k: Re.Bs(), +t: Re.Bs(), +xk: U32, +xt: U32,
  gk: {Lk.Label.of(k, ls) == xk : U32}, gt: {Lk.Label.of(t, ls) == xt : U32}, hne: {U32.is_eq(xk, xt) == False{} : Bool}) ->
  {Sd.Name.is_eq(k, t) == False{} : Bool}:
  Nmp.name.ne(k, t, ek => K.ft(Empty, Equal.trans(Bool, True{}, U32.is_eq(xt, xt), False{}, Equal.sym(Bool, U32.is_eq(xt, xt), True{}, Q.eq.same(xt)),
    (%Equal.trans(U32, xk, Lk.Label.of(t, ls), xt, Equal.sym(U32, Lk.Label.of(t, ls), xk, (%ek : {Lk.Label.of(_, ls) == xk : U32}; gk)), gt) : {U32.is_eq(_, xt) == False{} : Bool}; hne))))

def ctor.bits.step2(c2: Bool, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +k: Re.Bs(), +xk: U32,
  hinj: LabelsInj(Re.Nums{ps, ls, ms}), +gk: {Lk.Label.of(k, ls) == xk : U32}, +gf: {Lk.Label.of(Nt.Name.bool(False{}), ls) == 64 : U32}, +gt: {Lk.Label.of(Nt.Name.bool(True{}), ls) == 65 : U32},
  e1: {U32.is_eq(xk, 64) == False{} : Bool}, e2: {U32.is_eq(xk, 65) == c2 : Bool}) -> {c2 == Maybe.is_some(&2, Bool, Pg.Program.unbit(k)) : Bool}:
  match c2 e2:
    case True{} e20:
      +ek = hinj(k)(Nt.Name.bool(True{}))(65)((%Q.eq.of(xk, 65, e20) : {Lk.Label.of(k, ls) == _ : U32}; gk))(gt)({==})
      %Equal.sym(Re.Bs(), k, Nt.Name.bool(True{}), ek) : {True{} == Maybe.is_some(&2, Bool, Pg.Program.unbit(_)) : Bool}
      {==}
    case False{} e20:
      %Equal.sym(Bool, Sd.Name.is_eq(k, Pg.Program.name.true()), False{}, ctor.unbit.ne(ls, k, Nt.Name.bool(True{}), xk, 65, gk, gt, e20)) :
        {False{} == Maybe.is_some(&2, Bool, Pg.Program.unbit.if(_, Sd.Name.is_eq(k, Pg.Program.name.false()))) : Bool}
      %Equal.sym(Bool, Sd.Name.is_eq(k, Pg.Program.name.false()), False{}, ctor.unbit.ne(ls, k, Nt.Name.bool(False{}), xk, 64, gk, gf, e1)) :
        {False{} == Maybe.is_some(&2, Bool, Pg.Program.unbit.if(False{}, _)) : Bool}
      {==}

def ctor.bits.step1(c1: Bool, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +k: Re.Bs(), +xk: U32,
  hinj: LabelsInj(Re.Nums{ps, ls, ms}), +gk: {Lk.Label.of(k, ls) == xk : U32}, +gf: {Lk.Label.of(Nt.Name.bool(False{}), ls) == 64 : U32}, +gt: {Lk.Label.of(Nt.Name.bool(True{}), ls) == 65 : U32},
  e1: {U32.is_eq(xk, 64) == c1 : Bool}) -> {(c1 || U32.is_eq(xk, 65)) == Maybe.is_some(&2, Bool, Pg.Program.unbit(k)) : Bool}:
  match c1 e1:
    case True{} e10:
      +ek = hinj(k)(Nt.Name.bool(False{}))(64)((%Q.eq.of(xk, 64, e10) : {Lk.Label.of(k, ls) == _ : U32}; gk))(gf)({==})
      %Equal.sym(Re.Bs(), k, Nt.Name.bool(False{}), ek) : {True{} == Maybe.is_some(&2, Bool, Pg.Program.unbit(_)) : Bool}
      {==}
    case False{} e10: ctor.bits.step2(U32.is_eq(xk, 65), ps, ls, ms, k, xk, hinj, gk, gf, gt, e10, {==})

def ctor.bits.eq(n: Re.Nums, +k: Re.Bs(), +xk: U32, hinj: LabelsInj(n), hbool: BoolsOk(n), hk: Re.Label.at(n, k, xk)) ->
  {(U32.is_eq(xk, 64) || U32.is_eq(xk, 65)) == Maybe.is_some(&2, Bool, Pg.Program.unbit(k)) : Bool}:
  match n hinj hbool hk:
    case Re.Nums{+ps, +ls, +ms} hinj0 Tuple{+gf, +gt} Tuple{+gk, _}: ctor.bits.step1(U32.is_eq(xk, 64), ps, ls, ms, k, xk, hinj0, gk, gf, gt, {==})

def sort.not_val(-A: Data, +s: Nt.Sort, h: {s == Nt.Sort.value{} : Nt.Sort}, hnf: {Nt.Sort.is_value(s) == False{} : Bool}) -> A:
  K.ff(A, Equal.trans(Bool, False{}, Nt.Sort.is_value(s), True{}, Equal.sym(Bool, Nt.Sort.is_value(s), False{}, hnf), Equal.cong(Nt.Sort, Bool, v => Nt.Sort.is_value(v), s, Nt.Sort.value{}, h)))

def bits.step1.go(+n: Re.Nums, +x: Nt.Wd, +x1: U32, +x2: U32,
  hinj: LabelsInj(n), +hbool: BoolsOk(n), cl: WdClass<n, x, x1, x2>, hsx: {Nt.Wd.sort(x) == Nt.Sort.value{} : Nt.Sort}) ->
  {TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false()) == Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) : Bool}:
  match cl:
    case WdClass.small{+k, +f, sh, +h16, _, _, _, +hbit, _, _, _, _, _, _, _}:
      %Equal.sym(Maybe<&2, Bool>, Nt.Wd.bit(x), None{}, hbit) : {TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false()) == Maybe.is_some(&2, Bool, _) : Bool}
      shape.bits.false.k(x2, k, f, sh, Q.lt.ne(k, 64, Q.lt.trans(k, 16, 64, h16, {==})), Q.lt.ne(k, 65, Q.lt.trans(k, 16, 65, h16, {==})))
    case WdClass.ctor{+k, +ew, +hw0}:
      +xk = O.Right(x2, 7n)
      %Equal.sym(Nt.Wd, x, Nt.Wd.ctor{k}, ew) : {TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false()) == Maybe.is_some(&2, Bool, Nt.Wd.bit(_)) : Bool}
      Equal.trans(Bool, U32.is_eq(U32.and(x2, 4294967167), Wo.Word.false()), (U32.is_eq(xk, 64) || U32.is_eq(xk, 65)) && True{}, Maybe.is_some(&2, Bool, Pg.Program.unbit(k)),
        shape.bits.eq(x2, xk, 16, whole.ctor.shape(n, k, x1, x2, hw0)),
        Equal.trans(Bool, (U32.is_eq(xk, 64) || U32.is_eq(xk, 65)) && True{}, U32.is_eq(xk, 64) || U32.is_eq(xk, 65), Maybe.is_some(&2, Bool, Pg.Program.unbit(k)),
          K.and.t(U32.is_eq(xk, 64) || U32.is_eq(xk, 65)), ctor.bits.eq(n, k, xk, hinj, hbool, whole.ctor.label(n, k, x1, x2, hw0))))
    case WdClass.ptr_ctor{+k, +j, +d, +a, +u, +ew, +hw0}:
      %Equal.sym(Nt.Wd, x, Nt.Wd.ptr{Nt.Cell.ctor{k, j}, d, a, u}, ew) : {TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false()) == Maybe.is_some(&2, Bool, Nt.Wd.bit(_)) : Bool}
      shape.bits.false.f(x2, O.Right(x2, 7n), Cd.Ptr.flags(d, u, j), whole.ptr.ctor.shape(n, k, j, d, a, u, x1, x2, hw0), ptr.flags.ne16(d, u, j, whole.ptr.ctor.lt16(n, k, j, d, a, u, x1, x2, hw0)))
    case WdClass.odd{+k, +ew, hw0}:
      %Equal.sym(Nt.Wd, x, Nt.Wd.odd{k}, ew) : {TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false()) == Maybe.is_some(&2, Bool, Nt.Wd.bit(_)) : Bool}
      shape.bits.false.f(x2, O.Right(x2, 7n), 0, whole.odd.shape(n, k, x1, x2, hw0), {==})
    case WdClass.nat{+j, +ew, hw0}:
      %Equal.sym(Nt.Wd, x, Nt.Wd.nat{j}, ew) : {TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false()) == Maybe.is_some(&2, Bool, Nt.Wd.bit(_)) : Bool}
      shape.bits.false.k(x2, 16, 16, whole.const.shape(n, Nt.Wd.nat{j}, x1, x2, 16, 16, hw0, {==}, {==}, {==}), {==}, {==})
    case WdClass.word{+j, +w0, +ew, +hw0}:
      +hj = whole.word.le(n, j, w0, x1, x2, hw0)
      %Equal.sym(Nt.Wd, x, Nt.Wd.word{j, w0}, ew) : {TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false()) == Maybe.is_some(&2, Bool, Nt.Wd.bit(_)) : Bool}
      shape.bits.false.k(x2, Wo.Kind.word(j), 16, whole.word.shape(n, j, w0, x1, x2, hw0), Q.lt.ne(Wo.Kind.word(j), 64, Wp.word.kind.lt64(j, hj)), Q.lt.ne(Wo.Kind.word(j), 65, Q.lt.trans(Wo.Kind.word(j), 64, 65, Wp.word.kind.lt64(j, hj), {==})))
    case WdClass.u32{+w0, +ew, hw0}:
      %Equal.sym(Nt.Wd, x, Nt.Wd.u32{w0}, ew) : {TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false()) == Maybe.is_some(&2, Bool, Nt.Wd.bit(_)) : Bool}
      shape.bits.false.k(x2, 17, 16, whole.const.shape(n, Nt.Wd.u32{w0}, x1, x2, 17, 16, hw0, {==}, {==}, {==}), {==}, {==})
    case WdClass.arr{+a, +s, +k0, +u, +ew, +hw0}:
      +ak = U32.or(16777216, U32.from_nat(Nt.Flat.code(s, k0)))
      +hge = Wp.arr.kind.ge24(U32.from_nat(Nt.Flat.code(s, k0)), whole.arr.lt24(n, a, s, k0, u, x1, x2, hw0))
      %Equal.sym(Nt.Wd, x, Nt.Wd.arr{a, s, k0, u}, ew) : {TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false()) == Maybe.is_some(&2, Bool, Nt.Wd.bit(_)) : Bool}
      shape.bits.false.k(x2, ak, Bool.pick(U32, u, 80, 16), whole.arr.shape(n, a, s, k0, u, x1, x2, hw0),
        Q.eq.sym(64, ak, False{}, Q.lt.ne(64, ak, Q.lt.le.trans(64, 16777216, ak, {==}, hge))),
        Q.eq.sym(65, ak, False{}, Q.lt.ne(65, ak, Q.lt.le.trans(65, 16777216, ak, {==}, hge))))
    case WdClass.none{+ew, _}: sort.not_val({TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false()) == Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) : Bool}, Nt.Sort.none{}, (%ew : {Nt.Wd.sort(_) == Nt.Sort.value{} : Nt.Sort}; hsx), {==})
    case WdClass.hdr{+m, +f, +ew, _}: sort.not_val({TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false()) == Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) : Bool}, Nt.Sort.head{}, (%ew : {Nt.Wd.sort(_) == Nt.Sort.value{} : Nt.Sort}; hsx), {==})
    case WdClass.fwd{+a, +ew, _}: sort.not_val({TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false()) == Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) : Bool}, Nt.Sort.head{}, (%ew : {Nt.Wd.sort(_) == Nt.Sort.value{} : Nt.Sort}; hsx), {==})
    case WdClass.other{+hsort, _, _, _, _}: sort.not_val({TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false()) == Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) : Bool}, Nt.Sort.other{}, Equal.trans(Nt.Sort, Nt.Sort.other{}, Nt.Wd.sort(x), Nt.Sort.value{}, Equal.sym(Nt.Sort, Nt.Wd.sort(x), Nt.Sort.other{}, hsort), hsx), {==})
    case WdClass.raw{+hsort, _, _}: sort.not_val({TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false()) == Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) : Bool}, Nt.Sort.raw{}, Equal.trans(Nt.Sort, Nt.Sort.raw{}, Nt.Wd.sort(x), Nt.Sort.value{}, Equal.sym(Nt.Sort, Nt.Wd.sort(x), Nt.Sort.raw{}, hsort), hsx), {==})

def BitsY.num(num: Maybe<&2, Nt.Number>) -> Bool:
  match num:
    case Some{Nt.Number.word{m, _}}: Nat.is_lt(m, Nms.n32())
    case _: False{}

def BitsY(y: Nt.Wd) -> Bool:
  BitsY.num(Nt.Wd.number(y))

def bits.step2.go(+n: Re.Nums, +y: Nt.Wd, +y1: U32, +y2: U32, cl: WdClass<n, y, y1, y2>, hsy: {Nt.Wd.sort(y) == Nt.Sort.value{} : Nt.Sort}) ->
  {TestVal(Ma.Op.kind{}, y1, y2, 18, 32) == BitsY(y) : Bool}:
  match cl:
    case WdClass.small{+k, +f, sh, h16, _, _, +hnum, _, _, _, _, _, _, _, _}:
      %Equal.sym(Maybe<&2, Nt.Number>, Nt.Wd.number(y), None{}, hnum) : {TestVal(Ma.Op.kind{}, y1, y2, 18, 32) == BitsY.num(_) : Bool}
      %Equal.sym(U32, O.Right(y2, 7n), k, shape.kind(y2, k, f, sh)) : {U32.is_lt(U32.sub(_, 18), 32) == False{} : Bool}
      Wp.range.lo(k, 18, 32, {==}, {==}, Q.lt.trans(k, 16, 18, h16, {==}))
    case WdClass.word{+m, +w0, +ew, +hw0}:
      %Equal.sym(Nt.Wd, y, Nt.Wd.word{m, w0}, ew) : {TestVal(Ma.Op.kind{}, y1, y2, 18, 32) == BitsY(_) : Bool}
      %Equal.sym(U32, O.Right(y2, 7n), Wo.Kind.word(m), shape.kind(y2, Wo.Kind.word(m), 16, whole.word.shape(n, m, w0, y1, y2, hw0))) : {U32.is_lt(U32.sub(_, 18), 32) == Nat.is_lt(m, Nms.n32()) : Bool}
      %Equal.sym(U32, U32.sub(Wo.Kind.word(m), 18), U32.from_nat(m), Wp.word.kind.sub18(m)) : {U32.is_lt(_, 32) == Nat.is_lt(m, Nms.n32()) : Bool}
      num.lt(m, Nms.n32(), N.fits.le(Nms.n32(), m, Nms.n32(), whole.word.le(n, m, w0, y1, y2, hw0), {==}), {==})
    case WdClass.ptr_ctor{+k, +m, +d, +a, +u, +ew, hw0}:
      %Equal.sym(Nt.Wd, y, Nt.Wd.ptr{Nt.Cell.ctor{k, m}, d, a, u}, ew) : {TestVal(Ma.Op.kind{}, y1, y2, 18, 32) == BitsY(_) : Bool}
      kind.ge51.range(O.Right(y2, 7n), 18, 32, 50, {==}, {==}, {==}, label.ge64(O.Right(y2, 7n), label.at.gt63(n, k, O.Right(y2, 7n), whole.ptr.ctor.label(n, k, m, d, a, u, y1, y2, hw0))))
    case WdClass.ctor{+k, +ew, hw0}:
      %Equal.sym(Nt.Wd, y, Nt.Wd.ctor{k}, ew) : {TestVal(Ma.Op.kind{}, y1, y2, 18, 32) == BitsY(_) : Bool}
      kind.ge51.range(O.Right(y2, 7n), 18, 32, 50, {==}, {==}, {==}, label.ge64(O.Right(y2, 7n), label.at.gt63(n, k, O.Right(y2, 7n), whole.ctor.label(n, k, y1, y2, hw0))))
    case WdClass.odd{+k, +ew, hw0}:
      %Equal.sym(Nt.Wd, y, Nt.Wd.odd{k}, ew) : {TestVal(Ma.Op.kind{}, y1, y2, 18, 32) == BitsY(_) : Bool}
      kind.ge51.range(O.Right(y2, 7n), 18, 32, 50, {==}, {==}, {==}, label.ge64(O.Right(y2, 7n), label.at.gt63(n, k, O.Right(y2, 7n), whole.odd.label(n, k, y1, y2, hw0))))
    case WdClass.nat{+j, +ew, hw0}:
      %Equal.sym(Nt.Wd, y, Nt.Wd.nat{j}, ew) : {TestVal(Ma.Op.kind{}, y1, y2, 18, 32) == BitsY(_) : Bool}
      %Equal.sym(U32, O.Right(y2, 7n), 16, shape.kind(y2, 16, 16, whole.const.shape(n, Nt.Wd.nat{j}, y1, y2, 16, 16, hw0, {==}, {==}, {==}))) : {U32.is_lt(U32.sub(_, 18), 32) == False{} : Bool}
      {==}
    case WdClass.u32{+w0, +ew, hw0}:
      %Equal.sym(Nt.Wd, y, Nt.Wd.u32{w0}, ew) : {TestVal(Ma.Op.kind{}, y1, y2, 18, 32) == BitsY(_) : Bool}
      %Equal.sym(U32, O.Right(y2, 7n), 17, shape.kind(y2, 17, 16, whole.const.shape(n, Nt.Wd.u32{w0}, y1, y2, 17, 16, hw0, {==}, {==}, {==}))) : {U32.is_lt(U32.sub(_, 18), 32) == False{} : Bool}
      {==}
    case WdClass.arr{+a, +s, +k0, +u, +ew, +hw0}:
      +ak = U32.or(16777216, U32.from_nat(Nt.Flat.code(s, k0)))
      %Equal.sym(Nt.Wd, y, Nt.Wd.arr{a, s, k0, u}, ew) : {TestVal(Ma.Op.kind{}, y1, y2, 18, 32) == BitsY(_) : Bool}
      %Equal.sym(U32, O.Right(y2, 7n), ak, shape.kind(y2, ak, Bool.pick(U32, u, 80, 16), whole.arr.shape(n, a, s, k0, u, y1, y2, hw0))) : {U32.is_lt(U32.sub(_, 18), 32) == False{} : Bool}
      kind.ge51.range(ak, 18, 32, 50, {==}, {==}, {==}, Wp.u32.le.trans(64, 16777216, ak, {==}, Wp.arr.kind.ge24(U32.from_nat(Nt.Flat.code(s, k0)), whole.arr.lt24(n, a, s, k0, u, y1, y2, hw0))))
    case WdClass.none{+ew, _}: sort.not_val({TestVal(Ma.Op.kind{}, y1, y2, 18, 32) == BitsY(y) : Bool}, Nt.Sort.none{}, (%ew : {Nt.Wd.sort(_) == Nt.Sort.value{} : Nt.Sort}; hsy), {==})
    case WdClass.hdr{+m, +f, +ew, _}: sort.not_val({TestVal(Ma.Op.kind{}, y1, y2, 18, 32) == BitsY(y) : Bool}, Nt.Sort.head{}, (%ew : {Nt.Wd.sort(_) == Nt.Sort.value{} : Nt.Sort}; hsy), {==})
    case WdClass.fwd{+a, +ew, _}: sort.not_val({TestVal(Ma.Op.kind{}, y1, y2, 18, 32) == BitsY(y) : Bool}, Nt.Sort.head{}, (%ew : {Nt.Wd.sort(_) == Nt.Sort.value{} : Nt.Sort}; hsy), {==})
    case WdClass.other{+hsort, _, _, _, _}: sort.not_val({TestVal(Ma.Op.kind{}, y1, y2, 18, 32) == BitsY(y) : Bool}, Nt.Sort.other{}, Equal.trans(Nt.Sort, Nt.Sort.other{}, Nt.Wd.sort(y), Nt.Sort.value{}, Equal.sym(Nt.Sort, Nt.Wd.sort(y), Nt.Sort.other{}, hsort), hsy), {==})
    case WdClass.raw{+hsort, _, _}: sort.not_val({TestVal(Ma.Op.kind{}, y1, y2, 18, 32) == BitsY(y) : Bool}, Nt.Sort.raw{}, Equal.trans(Nt.Sort, Nt.Sort.raw{}, Nt.Wd.sort(y), Nt.Sort.value{}, Equal.sym(Nt.Sort, Nt.Wd.sort(y), Nt.Sort.raw{}, hsort), hsy), {==})

def bits.sort.x(s: Nt.Sort, +r: Maybe<&2, Bool>, +b: Bool,
  h: {Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.bits{}, s), r) == Some{b} : Maybe<&2, Bool>}) -> {s == Nt.Sort.value{} : Nt.Sort}:
  match s h:
    case Nt.Sort.value{} _: {==}
    case Nt.Sort.none{} h0: K.none.some(Bool, {Nt.Sort.none{} == Nt.Sort.value{} : Nt.Sort}, b, h0)
    case Nt.Sort.head{} h0: K.none.some(Bool, {Nt.Sort.head{} == Nt.Sort.value{} : Nt.Sort}, b, h0)
    case Nt.Sort.other{} h0: K.none.some(Bool, {Nt.Sort.other{} == Nt.Sort.value{} : Nt.Sort}, b, h0)
    case Nt.Sort.raw{} h0: K.none.some(Bool, {Nt.Sort.raw{} == Nt.Sort.value{} : Nt.Sort}, b, h0)

def bits.sort.y.sort(s: Nt.Sort, +b: Bool, h: {Nt.Sort.bits(s) == Some{b} : Maybe<&2, Bool>}) -> {s == Nt.Sort.value{} : Nt.Sort}:
  match s h:
    case Nt.Sort.value{} _: {==}
    case Nt.Sort.none{} h0: K.none.some(Bool, {Nt.Sort.none{} == Nt.Sort.value{} : Nt.Sort}, b, h0)
    case Nt.Sort.head{} h0: K.none.some(Bool, {Nt.Sort.head{} == Nt.Sort.value{} : Nt.Sort}, b, h0)
    case Nt.Sort.other{} h0: K.none.some(Bool, {Nt.Sort.other{} == Nt.Sort.value{} : Nt.Sort}, b, h0)
    case Nt.Sort.raw{} h0: K.none.some(Bool, {Nt.Sort.raw{} == Nt.Sort.value{} : Nt.Sort}, b, h0)

def bits.sort.y.eq(s: Nt.Sort, +b: Bool, h: {Nt.Sort.bits(s) == Some{b} : Maybe<&2, Bool>}) -> {False{} == b : Bool}:
  match s h:
    case Nt.Sort.value{} h0: K.some.inj(Bool, False{}, b, h0)
    case Nt.Sort.none{} h0: K.none.some(Bool, {False{} == b : Bool}, b, h0)
    case Nt.Sort.head{} h0: K.none.some(Bool, {False{} == b : Bool}, b, h0)
    case Nt.Sort.other{} h0: K.none.some(Bool, {False{} == b : Bool}, b, h0)
    case Nt.Sort.raw{} h0: K.none.some(Bool, {False{} == b : Bool}, b, h0)

def bits.run.y.sort(+x: Nt.Wd, y: Nt.Wd, +b: Bool, h: {Nt.Test.calc(Nt.Test.bits{}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {Nt.Wd.sort(y) == Nt.Sort.value{} : Nt.Sort}:
  Nv.wd.at.f(8n, Maybe<&2, Bool>, y, y0 => Nt.Test.calc(Nt.Test.bits{}, x, y0), y0 => Nt.Sort.bits(Nt.Wd.sort(y0)),
    y0 => r => {r == Some{b} : Maybe<&2, Bool>} -> {Nt.Wd.sort(y0) == Nt.Sort.value{} : Nt.Sort},
    +y0 => h0 => bits.sort.y.sort(Nt.Wd.sort(y0), b, h0),
    {==}, _ => _ => _ => {==})(h)

def bits.run.y.eq(+x: Nt.Wd, y: Nt.Wd, +b: Bool, h: {Nt.Test.calc(Nt.Test.bits{}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && BitsY(y)) == b : Bool}:
  Nv.wd.at.f(8n, K.P2(Maybe<&2, Bool>, Bool), y, y0 => (Nt.Test.calc(Nt.Test.bits{}, x, y0), BitsY(y0)), y0 => (Nt.Sort.bits(Nt.Wd.sort(y0)), False{}),
    y0 => pr => {K.p2.fst(Maybe<&2, Bool>, Bool, pr) == Some{b} : Maybe<&2, Bool>} -> {(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && K.p2.snd(Maybe<&2, Bool>, Bool, pr)) == b : Bool},
    +y0 => h0 => Equal.trans(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && False{}, False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), bits.sort.y.eq(Nt.Wd.sort(y0), b, h0)),
    {==},
    +m => _ => h0 => K.some.inj(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && Nat.is_lt(m, Nms.n32()), b, h0))(h)

def sound.bits(+n: Re.Nums, +x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  hinj: LabelsInj(n), +hbool: BoolsOk(n), hx: Re.Is(n, x, x1, x2), hy: Re.Is(n, y, y1, y2),
  +hrun: {Nt.Test.run(Nt.Test.bits{}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {(TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false()) && TestVal(Ma.Op.kind{}, y1, y2, 18, 32)) == b : Bool}:
  +hsx = bits.sort.x(Nt.Wd.sort(x), Nt.Test.calc(Nt.Test.bits{}, x, y), b, hrun)
  +hcalc : {Nt.Test.calc(Nt.Test.bits{}, x, y) == Some{b} : Maybe<&2, Bool>} = (%hsx : {Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.bits{}, _), Nt.Test.calc(Nt.Test.bits{}, x, y)) == Some{b} : Maybe<&2, Bool>}; hrun)
  +hsy = bits.run.y.sort(x, y, b, hcalc)
  +e1 = bits.step1.go(n, x, x1, x2, hinj, hbool, whole.classify(n, x, x1, x2, value.to.whole(n, x, x1, x2, hx, hsx)), hsx)
  +e2 = bits.step2.go(n, y, y1, y2, whole.classify(n, y, y1, y2, value.to.whole(n, y, y1, y2, hy, hsy)), hsy)
  %Equal.sym(Bool, TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false()), Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), e1) : {(_ && TestVal(Ma.Op.kind{}, y1, y2, 18, 32)) == b : Bool}
  %Equal.sym(Bool, TestVal(Ma.Op.kind{}, y1, y2, 18, 32), BitsY(y), e2) : {(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && _) == b : Bool}
  bits.run.y.eq(x, y, b, hcalc)

# Soundness for Test.rel (eq, lt, bit)
# ------------------------------------

def bool.to_u32.eq1(c: Bool) -> {U32.is_eq(Bool.to_u32(c), 1) == c : Bool}:
  match c:
    case True{}: {==}
    case False{}: {==}

def u32.lt.refl(a: U32) -> {U32.is_lt(a, a) == False{} : Bool}:
  match a:
    case U32{+w}: (%Equal.sym(Cmp, Word.cmp(Nms.n32(), w, w), EQ{}, W.cmp.same(Nms.n32(), w)) : {Cmp.is_lt(_) == False{} : Bool}; {==})

def word.resize.cmp(+m1: Nat, +m2: Nat, +w1: Word(m1), +w2: Word(m2),
  hm1: {Nat.is_le(m1, Nms.n32()) == True{} : Bool}, hm2: {Nat.is_le(m2, Nms.n32()) == True{} : Bool}) ->
  {Word.cmp(Nms.n32(), Sd.Word.resize(m1, Nms.n32(), w1), Sd.Word.resize(m2, Nms.n32(), w2)) == Nat.cmp(N.to(m1, w1), N.to(m2, w2)) : Cmp}:
  Equal.trans(Cmp, Word.cmp(Nms.n32(), Sd.Word.resize(m1, Nms.n32(), w1), Sd.Word.resize(m2, Nms.n32(), w2)),
    Nat.cmp(N.to(Nms.n32(), Sd.Word.resize(m1, Nms.n32(), w1)), N.to(Nms.n32(), Sd.Word.resize(m2, Nms.n32(), w2))), Nat.cmp(N.to(m1, w1), N.to(m2, w2)),
    Q.cmp.to(Nms.n32(), Sd.Word.resize(m1, Nms.n32(), w1), Sd.Word.resize(m2, Nms.n32(), w2)),
    (%Equal.sym(Nat, N.to(Nms.n32(), Sd.Word.resize(m1, Nms.n32(), w1)), N.to(m1, w1), Q.resize(m1, Nms.n32(), w1, hm1)) : {Nat.cmp(_, N.to(Nms.n32(), Sd.Word.resize(m2, Nms.n32(), w2))) == Nat.cmp(N.to(m1, w1), N.to(m2, w2)) : Cmp};
     Equal.cong(Nat, Cmp, v => Nat.cmp(N.to(m1, w1), v), N.to(Nms.n32(), Sd.Word.resize(m2, Nms.n32(), w2)), N.to(m2, w2), Q.resize(m2, Nms.n32(), w2, hm2))))

def rel.word.same.eq(same: Bool, +r: Nt.Rel, +a: Nat, +c: Nat, +b: Bool,
  h: {Nt.Rel.word(same, r, a, c) == Some{b} : Maybe<&2, Bool>}) -> {same == True{} : Bool}:
  match same h:
    case True{} _: {==}
    case False{} h0: K.none.some(Bool, {False{} == True{} : Bool}, b, h0)

def rel.word.same.run(same: Bool, +r: Nt.Rel, +a: Nat, +c: Nat, +b: Bool,
  h: {Nt.Rel.word(same, r, a, c) == Some{b} : Maybe<&2, Bool>}) -> {Nt.Rel.nat(r, a, c) == Some{b} : Maybe<&2, Bool>}:
  match same h:
    case True{} h0: h0
    case False{} h0: K.none.some(Bool, {Nt.Rel.nat(r, a, c) == Some{b} : Maybe<&2, Bool>}, b, h0)

def maybe.bind.some(mx: Maybe<&2, Nt.Number>, -f: Nt.Number -> Maybe<&2, Bool>, +b: Bool, -R: Type,
  h: {Maybe.bind(&2, Nt.Number, Bool, mx, f) == Some{b} : Maybe<&2, Bool>},
  k: @+a: Nt.Number -> {mx == Some{a} : Maybe<&2, Nt.Number>} -> {f(a) == Some{b} : Maybe<&2, Bool>} -> R) -> R:
  match mx h k:
    case Some{+a} h0 k0: k0(a, {==}, h0)
    case None{} h0 _: K.none.some(Bool, R, b, h0)

def NumRepr(+n: Re.Nums, num: Nt.Number, +lo: U32, +hi: U32) -> Data:
  match num:
    case Nt.Number.nat{a}: Re.Whole(n, Nt.Wd.nat{a}, lo, hi)
    case Nt.Number.u32{U32{w}}: Re.Whole(n, Nt.Wd.u32{w}, lo, hi)
    case Nt.Number.word{m, w}: Re.Whole(n, Nt.Wd.word{m, w}, lo, hi)

def wd.number.of(+n: Re.Nums, w: Nt.Wd, +lo: U32, +hi: U32, +num: Nt.Number,
  hw: Re.Is(n, w, lo, hi), hnum: {Nt.Wd.number(w) == Some{num} : Maybe<&2, Nt.Number>}) -> NumRepr(n, num, lo, hi):
  match w hw hnum:
    case Nt.Wd.nat{+a} hw0 h0: (%K.some.inj(Nt.Number, Nt.Number.nat{a}, num, h0) : NumRepr(n, _, lo, hi); hw0)
    case Nt.Wd.u32{+w0} hw0 h0: (%K.some.inj(Nt.Number, Nt.Number.u32{U32{w0}}, num, h0) : NumRepr(n, _, lo, hi); hw0)
    case Nt.Wd.word{+m, +w0} hw0 h0: (%K.some.inj(Nt.Number, Nt.Number.word{m, w0}, num, h0) : NumRepr(n, _, lo, hi); hw0)
    case Nt.Wd.ptr{_, _, _, _} _ h0: K.none.some(Nt.Number, NumRepr(n, num, lo, hi), num, h0)
    case Nt.Wd.ctor{_} _ h0: K.none.some(Nt.Number, NumRepr(n, num, lo, hi), num, h0)
    case Nt.Wd.odd{_} _ h0: K.none.some(Nt.Number, NumRepr(n, num, lo, hi), num, h0)
    case Nt.Wd.lab{_} _ h0: K.none.some(Nt.Number, NumRepr(n, num, lo, hi), num, h0)
    case Nt.Wd.rfl{} _ h0: K.none.some(Nt.Number, NumRepr(n, num, lo, hi), num, h0)
    case Nt.Wd.opq{} _ h0: K.none.some(Nt.Number, NumRepr(n, num, lo, hi), num, h0)
    case Nt.Wd.nil{} _ h0: K.none.some(Nt.Number, NumRepr(n, num, lo, hi), num, h0)
    case Nt.Wd.fun{_} _ h0: K.none.some(Nt.Number, NumRepr(n, num, lo, hi), num, h0)
    case Nt.Wd.exp{_} _ h0: K.none.some(Nt.Number, NumRepr(n, num, lo, hi), num, h0)
    case Nt.Wd.arr{_, _, _, _} _ h0: K.none.some(Nt.Number, NumRepr(n, num, lo, hi), num, h0)
    case Nt.Wd.none{} _ h0: K.none.some(Nt.Number, NumRepr(n, num, lo, hi), num, h0)
    case Nt.Wd.hdr{_, _} _ h0: K.none.some(Nt.Number, NumRepr(n, num, lo, hi), num, h0)
    case Nt.Wd.fwd{_} _ h0: K.none.some(Nt.Number, NumRepr(n, num, lo, hi), num, h0)
    case Nt.Wd.adr{_} _ h0: K.none.some(Nt.Number, NumRepr(n, num, lo, hi), num, h0)
    case Nt.Wd.num{_} _ h0: K.none.some(Nt.Number, NumRepr(n, num, lo, hi), num, h0)
    case Nt.Wd.slot{_, _} _ h0: K.none.some(Nt.Number, NumRepr(n, num, lo, hi), num, h0)
    case Nt.Wd.raw{_} _ h0: K.none.some(Nt.Number, NumRepr(n, num, lo, hi), num, h0)
    case Nt.Wd.flat{_, _} _ h0: K.none.some(Nt.Number, NumRepr(n, num, lo, hi), num, h0)

def rel.bit.num(+n: Re.Nums, nx: Nt.Number, +x1: U32, +x2: U32, +b: Bool,
  hrx: NumRepr(n, nx, x1, x2), hr: {Nt.Rel.run(Nt.Rel.bit{}, nx, nx) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.low{}, x1, x2, 1, 1) == b : Bool}:
  match nx hrx hr:
    case Nt.Number.word{1n++p, WCon{+c, +t}} hx0 hr0:
      +w = Sd.Word.resize(p, Nms.n31(), t)
      %Equal.sym(U32, x1, U32{WCon{c, w}}, whole.lo.eq(n, Nt.Wd.word{1n+p, WCon{c, t}}, x1, x2, U32{WCon{c, w}}, hx0, {==})) : {U32.is_eq(U32.and(_, 1), 1) == b : Bool}
      %Equal.sym(U32, U32.and(U32{WCon{c, w}}, 1), Bool.to_u32(c), U321.and.one(U32{WCon{c, w}})) : {U32.is_eq(_, 1) == b : Bool}
      Equal.trans(Bool, U32.is_eq(Bool.to_u32(c), 1), c, b, bool.to_u32.eq1(c), K.some.inj(Bool, c, b, hr0))
    case Nt.Number.word{0n, _} _ hr0: K.none.some(Bool, {TestVal(Ma.Op.low{}, x1, x2, 1, 1) == b : Bool}, b, hr0)
    case Nt.Number.nat{_} _ hr0: K.none.some(Bool, {TestVal(Ma.Op.low{}, x1, x2, 1, 1) == b : Bool}, b, hr0)
    case Nt.Number.u32{_} _ hr0: K.none.some(Bool, {TestVal(Ma.Op.low{}, x1, x2, 1, 1) == b : Bool}, b, hr0)

def sound.rel.bit(+n: Re.Nums, +x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  hx: Re.Is(n, x, x1, x2), hrun: {Nt.Test.run(Nt.Test.rel{Nt.Rel.bit{}}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.low{}, x1, x2, 1, 1) == b : Bool}:
  maybe.bind.some(Nt.Wd.number(x), +a => Maybe.bind(&2, Nt.Number, Bool, Some{a}, c => Nt.Rel.run(Nt.Rel.bit{}, a, c)), b,
    {TestVal(Ma.Op.low{}, x1, x2, 1, 1) == b : Bool},
    test.ok.calc(Nt.Test.is_ok(Nt.Test.rel{Nt.Rel.bit{}}, Nt.Wd.sort(x)), Nt.Test.calc(Nt.Test.rel{Nt.Rel.bit{}}, x, y), b, hrun),
    +nx => hnx => hr => rel.bit.num(n, nx, x1, x2, b, wd.number.of(n, x, x1, x2, nx, hx, hnx), hr))

def RelCmp.rel(is_lt: Bool) -> Nt.Rel:
  Bool.pick(Nt.Rel, is_lt, Nt.Rel.lt{}, Nt.Rel.eq{})

def rel.cmp.none(is_lt: Bool, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool, +nx: Nt.Number, +ny: Nt.Number,
  h0: {Nt.Rel.run(Nt.Rel.eq{}, nx, ny) == None{} : Maybe<&2, Bool>},
  h1: {Nt.Rel.run(Nt.Rel.lt{}, nx, ny) == None{} : Maybe<&2, Bool>},
  hr: {Nt.Rel.run(RelCmp.rel(is_lt), nx, ny) == Some{b} : Maybe<&2, Bool>}) -> {TestVal(CmpOp.op(is_lt), x1, x2, y1, y2) == b : Bool}:
  match is_lt hr:
    case False{} hr0: K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, Equal.trans(Maybe<&2, Bool>, None{}, Nt.Rel.run(Nt.Rel.eq{}, nx, ny), Some{b}, Equal.sym(Maybe<&2, Bool>, Nt.Rel.run(Nt.Rel.eq{}, nx, ny), None{}, h0), hr0))
    case True{} hr0: K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, Equal.trans(Maybe<&2, Bool>, None{}, Nt.Rel.run(Nt.Rel.lt{}, nx, ny), Some{b}, Equal.sym(Maybe<&2, Bool>, Nt.Rel.run(Nt.Rel.lt{}, nx, ny), None{}, h1), hr0))

def rel.cmp.nat.go(is_lt: Bool, +a: Nat, +c: Nat, +b: Bool,
  +fa: {N.fits(Nms.n32(), a) == True{} : Bool}, +fc: {N.fits(Nms.n32(), c) == True{} : Bool},
  hr: {Nt.Rel.run(RelCmp.rel(is_lt), Nt.Number.nat{a}, Nt.Number.nat{c}) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(CmpOp.op(is_lt), U32.from_nat(a), Wo.High(16, 16), U32.from_nat(c), Wo.High(16, 16)) == b : Bool}:
  match is_lt hr:
    case False{} hr0: Equal.trans(Bool, U32.is_eq(U32.from_nat(a), U32.from_nat(c)) && True{}, Nat.is_eq(a, c), b, Equal.trans(Bool, U32.is_eq(U32.from_nat(a), U32.from_nat(c)) && True{}, U32.is_eq(U32.from_nat(a), U32.from_nat(c)), Nat.is_eq(a, c), K.and.t(U32.is_eq(U32.from_nat(a), U32.from_nat(c))), num.eq(a, c, fa, fc)), K.some.inj(Bool, Nat.is_eq(a, c), b, hr0))
    case True{} hr0: Equal.trans(Bool, U32.is_lt(U32.from_nat(a), U32.from_nat(c)), Nat.is_lt(a, c), b, num.lt(a, c, fa, fc), K.some.inj(Bool, Nat.is_lt(a, c), b, hr0))

def rel.cmp.nat(+is_lt: Bool, +n: Re.Nums, +a: Nat, +c: Nat, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  +hx0: Re.Whole(n, Nt.Wd.nat{a}, x1, x2), +hy0: Re.Whole(n, Nt.Wd.nat{c}, y1, y2),
  hr: {Nt.Rel.run(RelCmp.rel(is_lt), Nt.Number.nat{a}, Nt.Number.nat{c}) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(CmpOp.op(is_lt), x1, x2, y1, y2) == b : Bool}:
  +fa = Equal.trans(Bool, N.fits(Nms.n32(), a), Nt.Nat.fits(a), True{}, Equal.sym(Bool, Nt.Nat.fits(a), N.fits(Nms.n32(), a), Wp.nat.fits.eq(a)), Wp.fit.ok(Nt.Nat.fits(a), Nt.Wd.nat{a}, whole.fit(n, Nt.Wd.nat{a}, x1, x2, hx0)))
  +fc = Equal.trans(Bool, N.fits(Nms.n32(), c), Nt.Nat.fits(c), True{}, Equal.sym(Bool, Nt.Nat.fits(c), N.fits(Nms.n32(), c), Wp.nat.fits.eq(c)), Wp.fit.ok(Nt.Nat.fits(c), Nt.Wd.nat{c}, whole.fit(n, Nt.Wd.nat{c}, y1, y2, hy0)))
  %Equal.sym(U32, x1, U32.from_nat(a), whole.lo.eq(n, Nt.Wd.nat{a}, x1, x2, U32.from_nat(a), hx0, {==})) : {TestVal(CmpOp.op(is_lt), _, x2, y1, y2) == b : Bool}
  %Equal.sym(U32, x2, Wo.High(16, 16), whole.hi.eq(n, Nt.Wd.nat{a}, x1, x2, Wo.High(16, 16), hx0, {==})) : {TestVal(CmpOp.op(is_lt), U32.from_nat(a), _, y1, y2) == b : Bool}
  %Equal.sym(U32, y1, U32.from_nat(c), whole.lo.eq(n, Nt.Wd.nat{c}, y1, y2, U32.from_nat(c), hy0, {==})) : {TestVal(CmpOp.op(is_lt), U32.from_nat(a), Wo.High(16, 16), _, y2) == b : Bool}
  %Equal.sym(U32, y2, Wo.High(16, 16), whole.hi.eq(n, Nt.Wd.nat{c}, y1, y2, Wo.High(16, 16), hy0, {==})) : {TestVal(CmpOp.op(is_lt), U32.from_nat(a), Wo.High(16, 16), U32.from_nat(c), _) == b : Bool}
  rel.cmp.nat.go(is_lt, a, c, b, fa, fc, hr)

def rel.cmp.u32.go(is_lt: Bool, +w1: Word(Nms.n32()), +w2: Word(Nms.n32()), +b: Bool,
  hr: {Nt.Rel.run(RelCmp.rel(is_lt), Nt.Number.u32{U32{w1}}, Nt.Number.u32{U32{w2}}) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(CmpOp.op(is_lt), U32{w1}, Wo.High(17, 16), U32{w2}, Wo.High(17, 16)) == b : Bool}:
  match is_lt hr:
    case False{} hr0: Equal.trans(Bool, U32.is_eq(U32{w1}, U32{w2}) && True{}, U32.is_eq(U32{w1}, U32{w2}), b, K.and.t(U32.is_eq(U32{w1}, U32{w2})), K.some.inj(Bool, U32.is_eq(U32{w1}, U32{w2}), b, hr0))
    case True{} hr0: K.some.inj(Bool, U32.is_lt(U32{w1}, U32{w2}), b, hr0)

def rel.cmp.u32(+is_lt: Bool, +n: Re.Nums, +w1: Word(Nms.n32()), +w2: Word(Nms.n32()), +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  +hx0: Re.Whole(n, Nt.Wd.u32{w1}, x1, x2), +hy0: Re.Whole(n, Nt.Wd.u32{w2}, y1, y2),
  hr: {Nt.Rel.run(RelCmp.rel(is_lt), Nt.Number.u32{U32{w1}}, Nt.Number.u32{U32{w2}}) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(CmpOp.op(is_lt), x1, x2, y1, y2) == b : Bool}:
  %Equal.sym(U32, x1, U32{w1}, whole.lo.eq(n, Nt.Wd.u32{w1}, x1, x2, U32{w1}, hx0, {==})) : {TestVal(CmpOp.op(is_lt), _, x2, y1, y2) == b : Bool}
  %Equal.sym(U32, x2, Wo.High(17, 16), whole.hi.eq(n, Nt.Wd.u32{w1}, x1, x2, Wo.High(17, 16), hx0, {==})) : {TestVal(CmpOp.op(is_lt), U32{w1}, _, y1, y2) == b : Bool}
  %Equal.sym(U32, y1, U32{w2}, whole.lo.eq(n, Nt.Wd.u32{w2}, y1, y2, U32{w2}, hy0, {==})) : {TestVal(CmpOp.op(is_lt), U32{w1}, Wo.High(17, 16), _, y2) == b : Bool}
  %Equal.sym(U32, y2, Wo.High(17, 16), whole.hi.eq(n, Nt.Wd.u32{w2}, y1, y2, Wo.High(17, 16), hy0, {==})) : {TestVal(CmpOp.op(is_lt), U32{w1}, Wo.High(17, 16), U32{w2}, _) == b : Bool}
  rel.cmp.u32.go(is_lt, w1, w2, b, hr)

def rel.cmp.word.go(is_lt: Bool, +m1: Nat, +w1: Word(m1), +m2: Nat, +w2: Word(m2), +b: Bool,
  +hcmp: {Word.cmp(Nms.n32(), Sd.Word.resize(m1, Nms.n32(), w1), Sd.Word.resize(m2, Nms.n32(), w2)) == Nat.cmp(N.to(m1, w1), N.to(m2, w2)) : Cmp},
  hr: {Nt.Rel.run(RelCmp.rel(is_lt), Nt.Number.word{m1, w1}, Nt.Number.word{m2, w2}) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(CmpOp.op(is_lt), U32{Sd.Word.resize(m1, Nms.n32(), w1)}, Wo.High(Wo.Kind.word(m1), 16), U32{Sd.Word.resize(m2, Nms.n32(), w2)}, Wo.High(Wo.Kind.word(m2), 16)) == b : Bool}:
  match is_lt hr:
    case False{} +hr0:
      +em = K.eq.nat(m1, m2, rel.word.same.eq(Nat.is_eq(m1, m2), Nt.Rel.eq{}, N.to(m1, w1), N.to(m2, w2), b, hr0))
      %Equal.sym(Bool, U32.is_eq(Wo.High(Wo.Kind.word(m1), 16), Wo.High(Wo.Kind.word(m2), 16)), True{}, (%em : {U32.is_eq(Wo.High(Wo.Kind.word(m1), 16), Wo.High(Wo.Kind.word(_), 16)) == True{} : Bool}; Q.eq.same(Wo.High(Wo.Kind.word(m1), 16)))) :
        {(U32.is_eq(U32{Sd.Word.resize(m1, Nms.n32(), w1)}, U32{Sd.Word.resize(m2, Nms.n32(), w2)}) && _) == b : Bool}
      Equal.trans(Bool, U32.is_eq(U32{Sd.Word.resize(m1, Nms.n32(), w1)}, U32{Sd.Word.resize(m2, Nms.n32(), w2)}) && True{}, Nat.is_eq(N.to(m1, w1), N.to(m2, w2)), b,
        Equal.trans(Bool, U32.is_eq(U32{Sd.Word.resize(m1, Nms.n32(), w1)}, U32{Sd.Word.resize(m2, Nms.n32(), w2)}) && True{}, U32.is_eq(U32{Sd.Word.resize(m1, Nms.n32(), w1)}, U32{Sd.Word.resize(m2, Nms.n32(), w2)}), Nat.is_eq(N.to(m1, w1), N.to(m2, w2)),
          K.and.t(U32.is_eq(U32{Sd.Word.resize(m1, Nms.n32(), w1)}, U32{Sd.Word.resize(m2, Nms.n32(), w2)})),
          Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(Nms.n32(), Sd.Word.resize(m1, Nms.n32(), w1), Sd.Word.resize(m2, Nms.n32(), w2)), Nat.cmp(N.to(m1, w1), N.to(m2, w2)), hcmp)),
        K.some.inj(Bool, Nat.is_eq(N.to(m1, w1), N.to(m2, w2)), b, rel.word.same.run(Nat.is_eq(m1, m2), Nt.Rel.eq{}, N.to(m1, w1), N.to(m2, w2), b, hr0)))
    case True{} +hr0:
      +em = K.eq.nat(m1, m2, rel.word.same.eq(Nat.is_eq(m1, m2), Nt.Rel.lt{}, N.to(m1, w1), N.to(m2, w2), b, hr0))
      %Equal.sym(Bool, U32.is_lt(Wo.High(Wo.Kind.word(m1), 16), Wo.High(Wo.Kind.word(m2), 16)), False{}, (%em : {U32.is_lt(Wo.High(Wo.Kind.word(m1), 16), Wo.High(Wo.Kind.word(_), 16)) == False{} : Bool}; u32.lt.refl(Wo.High(Wo.Kind.word(m1), 16)))) :
        {(_ || (U32.is_eq(Wo.High(Wo.Kind.word(m1), 16), Wo.High(Wo.Kind.word(m2), 16)) && U32.is_lt(U32{Sd.Word.resize(m1, Nms.n32(), w1)}, U32{Sd.Word.resize(m2, Nms.n32(), w2)}))) == b : Bool}
      %Equal.sym(Bool, U32.is_eq(Wo.High(Wo.Kind.word(m1), 16), Wo.High(Wo.Kind.word(m2), 16)), True{}, (%em : {U32.is_eq(Wo.High(Wo.Kind.word(m1), 16), Wo.High(Wo.Kind.word(_), 16)) == True{} : Bool}; Q.eq.same(Wo.High(Wo.Kind.word(m1), 16)))) :
        {(_ && U32.is_lt(U32{Sd.Word.resize(m1, Nms.n32(), w1)}, U32{Sd.Word.resize(m2, Nms.n32(), w2)})) == b : Bool}
      Equal.trans(Bool, U32.is_lt(U32{Sd.Word.resize(m1, Nms.n32(), w1)}, U32{Sd.Word.resize(m2, Nms.n32(), w2)}), Nat.is_lt(N.to(m1, w1), N.to(m2, w2)), b,
        Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Word.cmp(Nms.n32(), Sd.Word.resize(m1, Nms.n32(), w1), Sd.Word.resize(m2, Nms.n32(), w2)), Nat.cmp(N.to(m1, w1), N.to(m2, w2)), hcmp),
        K.some.inj(Bool, Nat.is_lt(N.to(m1, w1), N.to(m2, w2)), b, rel.word.same.run(Nat.is_eq(m1, m2), Nt.Rel.lt{}, N.to(m1, w1), N.to(m2, w2), b, hr0)))

def rel.cmp.word(+is_lt: Bool, +n: Re.Nums, +m1: Nat, +w1: Word(m1), +m2: Nat, +w2: Word(m2), +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  +hx0: Re.Whole(n, Nt.Wd.word{m1, w1}, x1, x2), +hy0: Re.Whole(n, Nt.Wd.word{m2, w2}, y1, y2),
  hr: {Nt.Rel.run(RelCmp.rel(is_lt), Nt.Number.word{m1, w1}, Nt.Number.word{m2, w2}) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(CmpOp.op(is_lt), x1, x2, y1, y2) == b : Bool}:
  +hcmp = word.resize.cmp(m1, m2, w1, w2, whole.word.le(n, m1, w1, x1, x2, hx0), whole.word.le(n, m2, w2, y1, y2, hy0))
  %Equal.sym(U32, x1, U32{Sd.Word.resize(m1, Nms.n32(), w1)}, whole.lo.eq(n, Nt.Wd.word{m1, w1}, x1, x2, U32{Sd.Word.resize(m1, Nms.n32(), w1)}, hx0, {==})) : {TestVal(CmpOp.op(is_lt), _, x2, y1, y2) == b : Bool}
  %Equal.sym(U32, x2, Wo.High(Wo.Kind.word(m1), 16), whole.hi.eq(n, Nt.Wd.word{m1, w1}, x1, x2, Wo.High(Wo.Kind.word(m1), 16), hx0, {==})) : {TestVal(CmpOp.op(is_lt), U32{Sd.Word.resize(m1, Nms.n32(), w1)}, _, y1, y2) == b : Bool}
  %Equal.sym(U32, y1, U32{Sd.Word.resize(m2, Nms.n32(), w2)}, whole.lo.eq(n, Nt.Wd.word{m2, w2}, y1, y2, U32{Sd.Word.resize(m2, Nms.n32(), w2)}, hy0, {==})) : {TestVal(CmpOp.op(is_lt), U32{Sd.Word.resize(m1, Nms.n32(), w1)}, Wo.High(Wo.Kind.word(m1), 16), _, y2) == b : Bool}
  %Equal.sym(U32, y2, Wo.High(Wo.Kind.word(m2), 16), whole.hi.eq(n, Nt.Wd.word{m2, w2}, y1, y2, Wo.High(Wo.Kind.word(m2), 16), hy0, {==})) : {TestVal(CmpOp.op(is_lt), U32{Sd.Word.resize(m1, Nms.n32(), w1)}, Wo.High(Wo.Kind.word(m1), 16), U32{Sd.Word.resize(m2, Nms.n32(), w2)}, _) == b : Bool}
  rel.cmp.word.go(is_lt, m1, w1, m2, w2, b, hcmp, hr)

def rel.cmp.num(+is_lt: Bool, +n: Re.Nums, nx: Nt.Number, ny: Nt.Number, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  hrx: NumRepr(n, nx, x1, x2), hry: NumRepr(n, ny, y1, y2), hr: {Nt.Rel.run(RelCmp.rel(is_lt), nx, ny) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(CmpOp.op(is_lt), x1, x2, y1, y2) == b : Bool}:
  match nx ny hrx hry hr:
    case Nt.Number.nat{+a} Nt.Number.nat{+c} hx0 hy0 hr0: rel.cmp.nat(is_lt, n, a, c, x1, x2, y1, y2, b, hx0, hy0, hr0)
    case Nt.Number.u32{U32{+w1}} Nt.Number.u32{U32{+w2}} hx0 hy0 hr0: rel.cmp.u32(is_lt, n, w1, w2, x1, x2, y1, y2, b, hx0, hy0, hr0)
    case Nt.Number.word{+m1, +w1} Nt.Number.word{+m2, +w2} hx0 hy0 hr0: rel.cmp.word(is_lt, n, m1, w1, m2, w2, x1, x2, y1, y2, b, hx0, hy0, hr0)
    case Nt.Number.nat{+a} Nt.Number.u32{+u} _ _ hr0: rel.cmp.none(is_lt, x1, x2, y1, y2, b, Nt.Number.nat{a}, Nt.Number.u32{u}, {==}, {==}, hr0)
    case Nt.Number.nat{+a} Nt.Number.word{+m, +w} _ _ hr0: rel.cmp.none(is_lt, x1, x2, y1, y2, b, Nt.Number.nat{a}, Nt.Number.word{m, w}, {==}, {==}, hr0)
    case Nt.Number.u32{+u} Nt.Number.nat{+a} _ _ hr0: rel.cmp.none(is_lt, x1, x2, y1, y2, b, Nt.Number.u32{u}, Nt.Number.nat{a}, {==}, {==}, hr0)
    case Nt.Number.u32{+u} Nt.Number.word{+m, +w} _ _ hr0: rel.cmp.none(is_lt, x1, x2, y1, y2, b, Nt.Number.u32{u}, Nt.Number.word{m, w}, {==}, {==}, hr0)
    case Nt.Number.word{+m, +w} Nt.Number.nat{+a} _ _ hr0: rel.cmp.none(is_lt, x1, x2, y1, y2, b, Nt.Number.word{m, w}, Nt.Number.nat{a}, {==}, {==}, hr0)
    case Nt.Number.word{+m, +w} Nt.Number.u32{+u} _ _ hr0: rel.cmp.none(is_lt, x1, x2, y1, y2, b, Nt.Number.word{m, w}, Nt.Number.u32{u}, {==}, {==}, hr0)

def rel.cmp.calc(is_lt: Bool, +x: Nt.Wd, +y: Nt.Wd, +b: Bool,
  h: {Nt.Test.calc(Nt.Test.rel{RelCmp.rel(is_lt)}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {Maybe.bind(&2, Nt.Number, Bool, Nt.Wd.number(x), +a => Maybe.bind(&2, Nt.Number, Bool, Nt.Wd.number(y), c => Nt.Rel.run(RelCmp.rel(is_lt), a, c))) == Some{b} : Maybe<&2, Bool>}:
  match is_lt h:
    case False{} h0: h0
    case True{} h0: h0

def sound.rel.cmp(+is_lt: Bool, +n: Re.Nums, +x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  hx: Re.Is(n, x, x1, x2), hy: Re.Is(n, y, y1, y2), hrun: {Nt.Test.run(Nt.Test.rel{RelCmp.rel(is_lt)}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(CmpOp.op(is_lt), x1, x2, y1, y2) == b : Bool}:
  maybe.bind.some(Nt.Wd.number(x), +a => Maybe.bind(&2, Nt.Number, Bool, Nt.Wd.number(y), c => Nt.Rel.run(RelCmp.rel(is_lt), a, c)), b,
    {TestVal(CmpOp.op(is_lt), x1, x2, y1, y2) == b : Bool},
    rel.cmp.calc(is_lt, x, y, b, test.ok.calc(Nt.Test.is_ok(Nt.Test.rel{RelCmp.rel(is_lt)}, Nt.Wd.sort(x)), Nt.Test.calc(Nt.Test.rel{RelCmp.rel(is_lt)}, x, y), b, hrun)),
    +nx => hnx => hmy => maybe.bind.some(Nt.Wd.number(y), c => Nt.Rel.run(RelCmp.rel(is_lt), nx, c), b,
      {TestVal(CmpOp.op(is_lt), x1, x2, y1, y2) == b : Bool}, hmy,
      +ny => hny => hr => rel.cmp.num(is_lt, n, nx, ny, x1, x2, y1, y2, b, wd.number.of(n, x, x1, x2, nx, hx, hnx), wd.number.of(n, y, y1, y2, ny, hy, hny), hr)))

# Special constructor predicates & Test.ctor (via WdClass)
# --------------------------------------------------------

def SpecialVal(s: Nt.Special, +x1: U32, +x2: U32) -> Bool:
  match s:
    case Nt.Special.zero{}: TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(16, 16))
    case Nt.Special.succ{}: TestVal(Ma.Op.near{}, x1, x2, 1, Wo.High(16, 16))
    case Nt.Special.wnil{}: TestVal(Ma.Op.kind{}, x1, x2, 18, 1)
    case Nt.Special.wcon{}: TestVal(Ma.Op.kind{}, x1, x2, 19, 32)
    case Nt.Special.u32{}: TestVal(Ma.Op.kind{}, x1, x2, 17, 1)
    case Nt.Special.none{}: False{}

def steps.special(s: Nt.Special, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +rest: List<&2, Cd.Step>, +hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {StepsResult(n, rx, x1, x2, y1, y2, Cd.Steps.join(Cd.Special.is(s, rx), rest)) == (SpecialVal(s, x1, x2) || StepsResult(n, rx, x1, x2, y1, y2, rest)) : Bool}:
  match s:
    case Nt.Special.zero{}: Equal.cong(Bool, Bool, c => c || StepsResult(n, rx, x1, x2, y1, y2, rest), TestVal(Ma.Op.eq{}, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Re.Number(n, Cd.Word32.k{0}), Re.Number(n, Cd.Word32.k{Wo.High(16, 16)})), TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(16, 16)), val.xkk(Ma.Op.eq{}, n, rx, ry, x1, x2, y1, y2, 0, Wo.High(16, 16), hr))
    case Nt.Special.succ{}: Equal.cong(Bool, Bool, c => c || StepsResult(n, rx, x1, x2, y1, y2, rest), TestVal(Ma.Op.near{}, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Re.Number(n, Cd.Word32.k{1}), Re.Number(n, Cd.Word32.k{Wo.High(16, 16)})), TestVal(Ma.Op.near{}, x1, x2, 1, Wo.High(16, 16)), val.xkk(Ma.Op.near{}, n, rx, ry, x1, x2, y1, y2, 1, Wo.High(16, 16), hr))
    case Nt.Special.wnil{}: Equal.cong(Bool, Bool, c => c || StepsResult(n, rx, x1, x2, y1, y2, rest), TestVal(Ma.Op.kind{}, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Re.Number(n, Cd.Word32.k{18}), Re.Number(n, Cd.Word32.k{1})), TestVal(Ma.Op.kind{}, x1, x2, 18, 1), val.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, 18, 1, hr))
    case Nt.Special.wcon{}: Equal.cong(Bool, Bool, c => c || StepsResult(n, rx, x1, x2, y1, y2, rest), TestVal(Ma.Op.kind{}, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Re.Number(n, Cd.Word32.k{19}), Re.Number(n, Cd.Word32.k{32})), TestVal(Ma.Op.kind{}, x1, x2, 19, 32), val.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, 19, 32, hr))
    case Nt.Special.u32{}: Equal.cong(Bool, Bool, c => c || StepsResult(n, rx, x1, x2, y1, y2, rest), TestVal(Ma.Op.kind{}, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Re.Number(n, Cd.Word32.k{17}), Re.Number(n, Cd.Word32.k{1})), TestVal(Ma.Op.kind{}, x1, x2, 17, 1), val.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, 17, 1, hr))
    case Nt.Special.none{}: {==}

def SpecialMatch.num(num: Maybe<&2, Nt.Number>, +k: Re.Bs()) -> Bool:
  match num:
    case Some{Nt.Number.nat{0n}}: Sd.Name.is_eq(Nt.Name.zero(), k)
    case Some{Nt.Number.nat{1n+_}}: Sd.Name.is_eq(Nt.Name.succ(), k)
    case Some{Nt.Number.word{0n, _}}: Sd.Name.is_eq(Pg.Program.name.wnil(), k)
    case Some{Nt.Number.word{1n+_, _}}: Sd.Name.is_eq(Pg.Program.name.wcon(), k)
    case Some{Nt.Number.u32{_}}: Sd.Name.is_eq(Nt.Name.u32(), k)
    case None{}: False{}

def SpecialMatch(w: Nt.Wd, +k: Re.Bs()) -> Bool:
  SpecialMatch.num(Nt.Wd.number(w), k)

def name.eq.sym(+a: Re.Bs(), +b: Re.Bs(), e: {Sd.Name.is_eq(b, a) == False{} : Bool}) -> {Sd.Name.is_eq(a, b) == False{} : Bool}:
  Nmp.name.ne(a, b, eq => K.ft(Empty, Equal.trans(Bool, True{}, Sd.Name.is_eq(b, b), False{}, Equal.sym(Bool, Sd.Name.is_eq(b, b), True{}, Nmp.name.refl(b)), (%eq : {Sd.Name.is_eq(b, _) == False{} : Bool}; e))))

def special.false.kind(s: Nt.Special, +x1: U32, +x2: U32, +ck: U32, +cf: U32, +hsh: Wp.HiShape(x2, ck, cf),
  +h16: {U32.is_eq(ck, 16) == False{} : Bool},
  +h17: {U32.is_lt(U32.sub(ck, 17), 1) == False{} : Bool},
  +h18: {U32.is_lt(U32.sub(ck, 18), 1) == False{} : Bool},
  +h19: {U32.is_lt(U32.sub(ck, 19), 32) == False{} : Bool}) -> {SpecialVal(s, x1, x2) == False{} : Bool}:
  match s:
    case Nt.Special.zero{}: eq.hi.false(x1, x2, 0, Wo.High(16, 16), Wp.shape.eq.ne_kind(x2, ck, cf, 16, 16, hsh, {==}, {==}, h16))
    case Nt.Special.succ{}: Equal.trans(Bool, TestVal(Ma.Op.near{}, x1, x2, 1, Wo.High(16, 16)), U32.is_eq(x2, Wo.High(16, 16)) && U32.is_ne(x1, 0), False{}, near.one(x1, x2, Wo.High(16, 16)), (%Equal.sym(Bool, U32.is_eq(x2, Wo.High(16, 16)), False{}, Wp.shape.eq.ne_kind(x2, ck, cf, 16, 16, hsh, {==}, {==}, h16)) : {(_ && U32.is_ne(x1, 0)) == False{} : Bool}; {==}))
    case Nt.Special.wnil{}: (%Equal.sym(U32, O.Right(x2, 7n), ck, shape.kind(x2, ck, cf, hsh)) : {U32.is_lt(U32.sub(_, 18), 1) == False{} : Bool}; h18)
    case Nt.Special.wcon{}: (%Equal.sym(U32, O.Right(x2, 7n), ck, shape.kind(x2, ck, cf, hsh)) : {U32.is_lt(U32.sub(_, 19), 32) == False{} : Bool}; h19)
    case Nt.Special.u32{}: (%Equal.sym(U32, O.Right(x2, 7n), ck, shape.kind(x2, ck, cf, hsh)) : {U32.is_lt(U32.sub(_, 17), 1) == False{} : Bool}; h17)
    case Nt.Special.none{}: {==}

def special.false.lt16(s: Nt.Special, +x1: U32, +x2: U32, +ck: U32, +cf: U32, +hsh: Wp.HiShape(x2, ck, cf), +hlt: {U32.is_lt(ck, 16) == True{} : Bool}) ->
  {SpecialVal(s, x1, x2) == False{} : Bool}:
  special.false.kind(s, x1, x2, ck, cf, hsh, Q.lt.ne(ck, 16, hlt), Wp.range.lo(ck, 17, 1, {==}, {==}, Q.lt.trans(ck, 16, 17, hlt, {==})), Wp.range.lo(ck, 18, 1, {==}, {==}, Q.lt.trans(ck, 16, 18, hlt, {==})), Wp.range.lo(ck, 19, 32, {==}, {==}, Q.lt.trans(ck, 16, 19, hlt, {==})))

def special.false.ge64(s: Nt.Special, +x1: U32, +x2: U32, +ck: U32, +cf: U32, +hsh: Wp.HiShape(x2, ck, cf), +hge: {U32.is_le(64, ck) == True{} : Bool}) ->
  {SpecialVal(s, x1, x2) == False{} : Bool}:
  special.false.kind(s, x1, x2, ck, cf, hsh, Q.eq.sym(16, ck, False{}, Q.lt.ne(16, ck, Q.lt.le.trans(16, 64, ck, {==}, hge))), kind.ge51.range(ck, 17, 1, 18, {==}, {==}, {==}, hge), kind.ge51.range(ck, 18, 1, 19, {==}, {==}, {==}, hge), kind.ge51.range(ck, 19, 32, 51, {==}, {==}, {==}, hge))

def special.nat.zero.go(s: Nt.Special, +k: Re.Bs(), hs: Wp.SpecialIs(s, k)) -> {SpecialVal(s, 0, Wo.High(16, 16)) == Sd.Name.is_eq(Nt.Name.zero(), k) : Bool}:
  match s hs:
    case Nt.Special.zero{} ek: (%Equal.sym(Re.Bs(), k, Nt.Name.zero(), ek) : {True{} == Sd.Name.is_eq(Nt.Name.zero(), _) : Bool}; {==})
    case Nt.Special.succ{} ek: (%Equal.sym(Re.Bs(), k, Nt.Name.succ(), ek) : {TestVal(Ma.Op.near{}, 0, Wo.High(16, 16), 1, Wo.High(16, 16)) == Sd.Name.is_eq(Nt.Name.zero(), _) : Bool}; {==})
    case Nt.Special.wnil{} ek: (%Equal.sym(Re.Bs(), k, Pg.Program.name.wnil(), ek) : {False{} == Sd.Name.is_eq(Nt.Name.zero(), _) : Bool}; {==})
    case Nt.Special.wcon{} ek: (%Equal.sym(Re.Bs(), k, Pg.Program.name.wcon(), ek) : {False{} == Sd.Name.is_eq(Nt.Name.zero(), _) : Bool}; {==})
    case Nt.Special.u32{} ek: (%Equal.sym(Re.Bs(), k, Nt.Name.u32(), ek) : {False{} == Sd.Name.is_eq(Nt.Name.zero(), _) : Bool}; {==})
    case Nt.Special.none{} p0:
      (f0, _) = p0
      Equal.sym(Bool, Sd.Name.is_eq(Nt.Name.zero(), k), False{}, name.eq.sym(Nt.Name.zero(), k, f0))

def special.nat.zero(+s: Nt.Special, +k: Re.Bs(), hs: Wp.SpecialIs(s, k), +x1: U32, +x2: U32, +ex1: {x1 == 0 : U32}, +ex2: {x2 == Wo.High(16, 16) : U32}) ->
  {SpecialVal(s, x1, x2) == Sd.Name.is_eq(Nt.Name.zero(), k) : Bool}:
  %Equal.sym(U32, x1, 0, ex1) : {SpecialVal(s, _, x2) == Sd.Name.is_eq(Nt.Name.zero(), k) : Bool}
  %Equal.sym(U32, x2, Wo.High(16, 16), ex2) : {SpecialVal(s, 0, _) == Sd.Name.is_eq(Nt.Name.zero(), k) : Bool}
  special.nat.zero.go(s, k, hs)

def special.nat.succ.go(s: Nt.Special, +k: Re.Bs(), hs: Wp.SpecialIs(s, k), +m: Nat, +hm: {N.fits(Nms.n32(), 1n+m) == True{} : Bool}) ->
  {SpecialVal(s, U32.from_nat(1n+m), Wo.High(16, 16)) == Sd.Name.is_eq(Nt.Name.succ(), k) : Bool}:
  match s hs:
    case Nt.Special.zero{} ek:
      %Equal.sym(Re.Bs(), k, Nt.Name.zero(), ek) : {(U32.is_eq(U32.from_nat(1n+m), 0) && True{}) == Sd.Name.is_eq(Nt.Name.succ(), _) : Bool}
      (%Equal.sym(Bool, U32.is_eq(U32.from_nat(1n+m), 0), False{}, U321.succ.zero(m, hm)) : {(_ && True{}) == False{} : Bool}; {==})
    case Nt.Special.succ{} ek:
      %Equal.sym(Re.Bs(), k, Nt.Name.succ(), ek) : {TestVal(Ma.Op.near{}, U32.from_nat(1n+m), Wo.High(16, 16), 1, Wo.High(16, 16)) == Sd.Name.is_eq(Nt.Name.succ(), _) : Bool}
      Equal.trans(Bool, TestVal(Ma.Op.near{}, U32.from_nat(1n+m), Wo.High(16, 16), 1, Wo.High(16, 16)), True{} && U32.is_ne(U32.from_nat(1n+m), 0), True{},
        near.one(U32.from_nat(1n+m), Wo.High(16, 16), Wo.High(16, 16)), (%Equal.sym(Bool, U32.is_eq(U32.from_nat(1n+m), 0), False{}, U321.succ.zero(m, hm)) : {Bool.not(_) == True{} : Bool}; {==}))
    case Nt.Special.wnil{} ek: (%Equal.sym(Re.Bs(), k, Pg.Program.name.wnil(), ek) : {False{} == Sd.Name.is_eq(Nt.Name.succ(), _) : Bool}; {==})
    case Nt.Special.wcon{} ek: (%Equal.sym(Re.Bs(), k, Pg.Program.name.wcon(), ek) : {False{} == Sd.Name.is_eq(Nt.Name.succ(), _) : Bool}; {==})
    case Nt.Special.u32{} ek: (%Equal.sym(Re.Bs(), k, Nt.Name.u32(), ek) : {False{} == Sd.Name.is_eq(Nt.Name.succ(), _) : Bool}; {==})
    case Nt.Special.none{} p0:
      (_, p1) = p0
      (f1, _) = p1
      Equal.sym(Bool, Sd.Name.is_eq(Nt.Name.succ(), k), False{}, name.eq.sym(Nt.Name.succ(), k, f1))

def special.nat.succ(+s: Nt.Special, +k: Re.Bs(), hs: Wp.SpecialIs(s, k), +m: Nat, +hm: {N.fits(Nms.n32(), 1n+m) == True{} : Bool},
  +x1: U32, +x2: U32, +ex1: {x1 == U32.from_nat(1n+m) : U32}, +ex2: {x2 == Wo.High(16, 16) : U32}) ->
  {SpecialVal(s, x1, x2) == Sd.Name.is_eq(Nt.Name.succ(), k) : Bool}:
  %Equal.sym(U32, x1, U32.from_nat(1n+m), ex1) : {SpecialVal(s, _, x2) == Sd.Name.is_eq(Nt.Name.succ(), k) : Bool}
  %Equal.sym(U32, x2, Wo.High(16, 16), ex2) : {SpecialVal(s, U32.from_nat(1n+m), _) == Sd.Name.is_eq(Nt.Name.succ(), k) : Bool}
  special.nat.succ.go(s, k, hs, m, hm)

def special.word.wnil.go(s: Nt.Special, +k: Re.Bs(), hs: Wp.SpecialIs(s, k), +x1: U32) ->
  {SpecialVal(s, x1, Wo.High(18, 16)) == Sd.Name.is_eq(Pg.Program.name.wnil(), k) : Bool}:
  match s hs:
    case Nt.Special.zero{} ek: (%Equal.sym(Re.Bs(), k, Nt.Name.zero(), ek) : {(U32.is_eq(x1, 0) && False{}) == Sd.Name.is_eq(Pg.Program.name.wnil(), _) : Bool}; K.and.f(U32.is_eq(x1, 0)))
    case Nt.Special.succ{} ek: (%Equal.sym(Re.Bs(), k, Nt.Name.succ(), ek) : {TestVal(Ma.Op.near{}, x1, Wo.High(18, 16), 1, Wo.High(16, 16)) == Sd.Name.is_eq(Pg.Program.name.wnil(), _) : Bool}; near.one(x1, Wo.High(18, 16), Wo.High(16, 16)))
    case Nt.Special.wnil{} ek: (%Equal.sym(Re.Bs(), k, Pg.Program.name.wnil(), ek) : {True{} == Sd.Name.is_eq(Pg.Program.name.wnil(), _) : Bool}; {==})
    case Nt.Special.wcon{} ek: (%Equal.sym(Re.Bs(), k, Pg.Program.name.wcon(), ek) : {False{} == Sd.Name.is_eq(Pg.Program.name.wnil(), _) : Bool}; {==})
    case Nt.Special.u32{} ek: (%Equal.sym(Re.Bs(), k, Nt.Name.u32(), ek) : {False{} == Sd.Name.is_eq(Pg.Program.name.wnil(), _) : Bool}; {==})
    case Nt.Special.none{} p0:
      (_, p1) = p0
      (_, p2) = p1
      (f2, _) = p2
      Equal.sym(Bool, Sd.Name.is_eq(Pg.Program.name.wnil(), k), False{}, name.eq.sym(Pg.Program.name.wnil(), k, f2))

def special.word.wnil(+s: Nt.Special, +k: Re.Bs(), hs: Wp.SpecialIs(s, k), +x1: U32, +x2: U32, +ex2: {x2 == Wo.High(18, 16) : U32}) ->
  {SpecialVal(s, x1, x2) == Sd.Name.is_eq(Pg.Program.name.wnil(), k) : Bool}:
  %Equal.sym(U32, x2, Wo.High(18, 16), ex2) : {SpecialVal(s, x1, _) == Sd.Name.is_eq(Pg.Program.name.wnil(), k) : Bool}
  special.word.wnil.go(s, k, hs, x1)

def special.word.wcon(s: Nt.Special, +k: Re.Bs(), hs: Wp.SpecialIs(s, k), +p: Nat, +hp: {Nat.is_le(1n+p, Nms.n32()) == True{} : Bool},
  +x1: U32, +x2: U32, +hsh: Wp.HiShape(x2, Wo.Kind.word(1n+p), 16)) -> {SpecialVal(s, x1, x2) == Sd.Name.is_eq(Pg.Program.name.wcon(), k) : Bool}:
  match s hs:
    case Nt.Special.zero{} ek:
      +wk = Wo.Kind.word(1n+p)
      +h16_ne = Q.eq.sym(16, wk, False{}, Q.lt.ne(16, wk, Q.lt.le.trans(16, 19, wk, {==}, Wp.word.kind.ge19(p, hp))))
      (%Equal.sym(Re.Bs(), k, Nt.Name.zero(), ek) : {TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(16, 16)) == Sd.Name.is_eq(Pg.Program.name.wcon(), _) : Bool}; eq.hi.false(x1, x2, 0, Wo.High(16, 16), Wp.shape.eq.ne_kind(x2, wk, 16, 16, 16, hsh, {==}, {==}, h16_ne)))
    case Nt.Special.succ{} ek:
      +wk = Wo.Kind.word(1n+p)
      +h16_ne = Q.eq.sym(16, wk, False{}, Q.lt.ne(16, wk, Q.lt.le.trans(16, 19, wk, {==}, Wp.word.kind.ge19(p, hp))))
      %Equal.sym(Re.Bs(), k, Nt.Name.succ(), ek) : {TestVal(Ma.Op.near{}, x1, x2, 1, Wo.High(16, 16)) == Sd.Name.is_eq(Pg.Program.name.wcon(), _) : Bool}
      Equal.trans(Bool, TestVal(Ma.Op.near{}, x1, x2, 1, Wo.High(16, 16)), U32.is_eq(x2, Wo.High(16, 16)) && U32.is_ne(x1, 0), False{}, near.one(x1, x2, Wo.High(16, 16)), (%Equal.sym(Bool, U32.is_eq(x2, Wo.High(16, 16)), False{}, Wp.shape.eq.ne_kind(x2, wk, 16, 16, 16, hsh, {==}, {==}, h16_ne)) : {(_ && U32.is_ne(x1, 0)) == False{} : Bool}; {==}))
    case Nt.Special.wnil{} ek:
      +wk = Wo.Kind.word(1n+p)
      (%Equal.sym(Re.Bs(), k, Pg.Program.name.wnil(), ek) : {TestVal(Ma.Op.kind{}, x1, x2, 18, 1) == Sd.Name.is_eq(Pg.Program.name.wcon(), _) : Bool}; %Equal.sym(U32, O.Right(x2, 7n), wk, shape.kind(x2, wk, 16, hsh)) : {U32.is_lt(U32.sub(_, 18), 1) == False{} : Bool}; Wp.range.hi(wk, 18, 1, 19, {==}, {==}, Wp.word.kind.ge19(p, hp)))
    case Nt.Special.wcon{} ek:
      +wk = Wo.Kind.word(1n+p)
      (%Equal.sym(Re.Bs(), k, Pg.Program.name.wcon(), ek) : {TestVal(Ma.Op.kind{}, x1, x2, 19, 32) == Sd.Name.is_eq(Pg.Program.name.wcon(), _) : Bool}; %Equal.sym(U32, O.Right(x2, 7n), wk, shape.kind(x2, wk, 16, hsh)) : {U32.is_lt(U32.sub(_, 19), 32) == True{} : Bool}; Wp.range.in(wk, 19, 32, 51, {==}, {==}, Wp.word.kind.ge19(p, hp), Q.le.lt.trans(wk, 50, 51, Wp.word.kind.le50(1n+p, hp), {==})))
    case Nt.Special.u32{} ek:
      +wk = Wo.Kind.word(1n+p)
      (%Equal.sym(Re.Bs(), k, Nt.Name.u32(), ek) : {TestVal(Ma.Op.kind{}, x1, x2, 17, 1) == Sd.Name.is_eq(Pg.Program.name.wcon(), _) : Bool}; %Equal.sym(U32, O.Right(x2, 7n), wk, shape.kind(x2, wk, 16, hsh)) : {U32.is_lt(U32.sub(_, 17), 1) == False{} : Bool}; Wp.range.hi(wk, 17, 1, 18, {==}, {==}, Wp.u32.le.trans(18, 19, wk, {==}, Wp.word.kind.ge19(p, hp))))
    case Nt.Special.none{} p0:
      (_, p1) = p0
      (_, p2) = p1
      (_, p3) = p2
      (f3, _) = p3
      Equal.sym(Bool, Sd.Name.is_eq(Pg.Program.name.wcon(), k), False{}, name.eq.sym(Pg.Program.name.wcon(), k, f3))

def special.u32.go(s: Nt.Special, +k: Re.Bs(), hs: Wp.SpecialIs(s, k), +x1: U32) ->
  {SpecialVal(s, x1, Wo.High(17, 16)) == Sd.Name.is_eq(Nt.Name.u32(), k) : Bool}:
  match s hs:
    case Nt.Special.zero{} ek: (%Equal.sym(Re.Bs(), k, Nt.Name.zero(), ek) : {(U32.is_eq(x1, 0) && False{}) == Sd.Name.is_eq(Nt.Name.u32(), _) : Bool}; K.and.f(U32.is_eq(x1, 0)))
    case Nt.Special.succ{} ek: (%Equal.sym(Re.Bs(), k, Nt.Name.succ(), ek) : {TestVal(Ma.Op.near{}, x1, Wo.High(17, 16), 1, Wo.High(16, 16)) == Sd.Name.is_eq(Nt.Name.u32(), _) : Bool}; near.one(x1, Wo.High(17, 16), Wo.High(16, 16)))
    case Nt.Special.wnil{} ek: (%Equal.sym(Re.Bs(), k, Pg.Program.name.wnil(), ek) : {False{} == Sd.Name.is_eq(Nt.Name.u32(), _) : Bool}; {==})
    case Nt.Special.wcon{} ek: (%Equal.sym(Re.Bs(), k, Pg.Program.name.wcon(), ek) : {False{} == Sd.Name.is_eq(Nt.Name.u32(), _) : Bool}; {==})
    case Nt.Special.u32{} ek: (%Equal.sym(Re.Bs(), k, Nt.Name.u32(), ek) : {True{} == Sd.Name.is_eq(Nt.Name.u32(), _) : Bool}; {==})
    case Nt.Special.none{} p0:
      (_, p1) = p0
      (_, p2) = p1
      (_, p3) = p2
      (_, f4) = p3
      Equal.sym(Bool, Sd.Name.is_eq(Nt.Name.u32(), k), False{}, name.eq.sym(Nt.Name.u32(), k, f4))

def special.u32(+s: Nt.Special, +k: Re.Bs(), hs: Wp.SpecialIs(s, k), +x1: U32, +x2: U32, +ex2: {x2 == Wo.High(17, 16) : U32}) ->
  {SpecialVal(s, x1, x2) == Sd.Name.is_eq(Nt.Name.u32(), k) : Bool}:
  %Equal.sym(U32, x2, Wo.High(17, 16), ex2) : {SpecialVal(s, x1, _) == Sd.Name.is_eq(Nt.Name.u32(), k) : Bool}
  special.u32.go(s, k, hs, x1)

def special.val.sound.go(+s: Nt.Special, +k: Re.Bs(), hs: Wp.SpecialIs(s, k), +n: Re.Nums, +x: Nt.Wd, +x1: U32, +x2: U32,
  cl: WdClass<n, x, x1, x2>, hok: {Nt.Test.is_ok(Nt.Test.ctor{k}, Nt.Wd.sort(x)) == True{} : Bool}) ->
  {SpecialVal(s, x1, x2) == SpecialMatch(x, k) : Bool}:
  match cl:
    case WdClass.small{+ck, +cf, sh, h16, _, _, +hnum, _, _, _, _, _, _, _, _}:
      %Equal.sym(Maybe<&2, Nt.Number>, Nt.Wd.number(x), None{}, hnum) : {SpecialVal(s, x1, x2) == SpecialMatch.num(_, k) : Bool}
      special.false.lt16(s, x1, x2, ck, cf, sh, h16)
    case WdClass.nat{0n, +ew, +hw0}:
      %Equal.sym(Nt.Wd, x, Nt.Wd.nat{0n}, ew) : {SpecialVal(s, x1, x2) == SpecialMatch(_, k) : Bool}
      special.nat.zero(s, k, hs, x1, x2, whole.lo.eq(n, Nt.Wd.nat{0n}, x1, x2, 0, hw0, {==}), whole.hi.eq(n, Nt.Wd.nat{0n}, x1, x2, Wo.High(16, 16), hw0, {==}))
    case WdClass.nat{1n++m, +ew, +hw0}:
      %Equal.sym(Nt.Wd, x, Nt.Wd.nat{1n+m}, ew) : {SpecialVal(s, x1, x2) == SpecialMatch(_, k) : Bool}
      +hm = Equal.trans(Bool, N.fits(Nms.n32(), 1n+m), Nt.Nat.fits(1n+m), True{}, Equal.sym(Bool, Nt.Nat.fits(1n+m), N.fits(Nms.n32(), 1n+m), Wp.nat.fits.eq(1n+m)), Wp.fit.ok(Nt.Nat.fits(1n+m), Nt.Wd.nat{1n+m}, whole.fit(n, Nt.Wd.nat{1n+m}, x1, x2, hw0)))
      special.nat.succ(s, k, hs, m, hm, x1, x2, whole.lo.eq(n, Nt.Wd.nat{1n+m}, x1, x2, U32.from_nat(1n+m), hw0, {==}), whole.hi.eq(n, Nt.Wd.nat{1n+m}, x1, x2, Wo.High(16, 16), hw0, {==}))
    case WdClass.word{0n, +w0, +ew, hw0}:
      %Equal.sym(Nt.Wd, x, Nt.Wd.word{0n, w0}, ew) : {SpecialVal(s, x1, x2) == SpecialMatch(_, k) : Bool}
      special.word.wnil(s, k, hs, x1, x2, whole.hi.eq(n, Nt.Wd.word{0n, w0}, x1, x2, Wo.High(18, 16), hw0, {==}))
    case WdClass.word{1n++p, +w0, +ew, +hw0}:
      %Equal.sym(Nt.Wd, x, Nt.Wd.word{1n+p, w0}, ew) : {SpecialVal(s, x1, x2) == SpecialMatch(_, k) : Bool}
      special.word.wcon(s, k, hs, p, whole.word.le(n, 1n+p, w0, x1, x2, hw0), x1, x2, whole.word.shape(n, 1n+p, w0, x1, x2, hw0))
    case WdClass.u32{+w0, +ew, hw0}:
      %Equal.sym(Nt.Wd, x, Nt.Wd.u32{w0}, ew) : {SpecialVal(s, x1, x2) == SpecialMatch(_, k) : Bool}
      special.u32(s, k, hs, x1, x2, whole.hi.eq(n, Nt.Wd.u32{w0}, x1, x2, Wo.High(17, 16), hw0, {==}))
    case WdClass.ptr_ctor{+j, +m, +d, +a, +u, +ew, +hw0}:
      %Equal.sym(Nt.Wd, x, Nt.Wd.ptr{Nt.Cell.ctor{j, m}, d, a, u}, ew) : {SpecialVal(s, x1, x2) == SpecialMatch(_, k) : Bool}
      special.false.ge64(s, x1, x2, O.Right(x2, 7n), Cd.Ptr.flags(d, u, m), whole.ptr.ctor.shape(n, j, m, d, a, u, x1, x2, hw0), label.ge64(O.Right(x2, 7n), label.at.gt63(n, j, O.Right(x2, 7n), whole.ptr.ctor.label(n, j, m, d, a, u, x1, x2, hw0))))
    case WdClass.ctor{+j, +ew, +hw0}:
      %Equal.sym(Nt.Wd, x, Nt.Wd.ctor{j}, ew) : {SpecialVal(s, x1, x2) == SpecialMatch(_, k) : Bool}
      special.false.ge64(s, x1, x2, O.Right(x2, 7n), 16, whole.ctor.shape(n, j, x1, x2, hw0), label.ge64(O.Right(x2, 7n), label.at.gt63(n, j, O.Right(x2, 7n), whole.ctor.label(n, j, x1, x2, hw0))))
    case WdClass.odd{+j, +ew, +hw0}:
      %Equal.sym(Nt.Wd, x, Nt.Wd.odd{j}, ew) : {SpecialVal(s, x1, x2) == SpecialMatch(_, k) : Bool}
      special.false.ge64(s, x1, x2, O.Right(x2, 7n), 0, whole.odd.shape(n, j, x1, x2, hw0), label.ge64(O.Right(x2, 7n), label.at.gt63(n, j, O.Right(x2, 7n), whole.odd.label(n, j, x1, x2, hw0))))
    case WdClass.arr{+a, +s0, +k0, +u, +ew, +hw0}:
      +ak = U32.or(16777216, U32.from_nat(Nt.Flat.code(s0, k0)))
      %Equal.sym(Nt.Wd, x, Nt.Wd.arr{a, s0, k0, u}, ew) : {SpecialVal(s, x1, x2) == SpecialMatch(_, k) : Bool}
      special.false.ge64(s, x1, x2, ak, Bool.pick(U32, u, 80, 16), whole.arr.shape(n, a, s0, k0, u, x1, x2, hw0), Wp.u32.le.trans(64, 16777216, ak, {==}, Wp.arr.kind.ge24(U32.from_nat(Nt.Flat.code(s0, k0)), whole.arr.lt24(n, a, s0, k0, u, x1, x2, hw0))))
    case WdClass.none{+ew, hw0}:
      %Equal.sym(Nt.Wd, x, Nt.Wd.none{}, ew) : {SpecialVal(s, x1, x2) == SpecialMatch(_, k) : Bool}
      special.false.ge64(s, x1, x2, 33554431, 127, whole.const.shape(n, Nt.Wd.none{}, x1, x2, 33554431, 127, hw0, {==}, Wp.fits25.max(), {==}), {==})
    case WdClass.hdr{+m, +f, +ew, _}: K.ff({SpecialVal(s, x1, x2) == SpecialMatch(x, k) : Bool}, (%ew : {Nt.Test.is_ok(Nt.Test.ctor{k}, Nt.Wd.sort(_)) == True{} : Bool}; hok))
    case WdClass.fwd{+a, +ew, _}: K.ff({SpecialVal(s, x1, x2) == SpecialMatch(x, k) : Bool}, (%ew : {Nt.Test.is_ok(Nt.Test.ctor{k}, Nt.Wd.sort(_)) == True{} : Bool}; hok))
    case WdClass.other{+hsort, _, _, _, _}: K.ff({SpecialVal(s, x1, x2) == SpecialMatch(x, k) : Bool}, (%hsort : {Nt.Test.is_ok(Nt.Test.ctor{k}, _) == True{} : Bool}; hok))
    case WdClass.raw{+hsort, _, _}: K.ff({SpecialVal(s, x1, x2) == SpecialMatch(x, k) : Bool}, (%hsort : {Nt.Test.is_ok(Nt.Test.ctor{k}, _) == True{} : Bool}; hok))

def ctor.kind.lab(+n: Re.Nums, +j: Re.Bs(), +k: Re.Bs(), +xk: U32, +x2: U32,
  hinj: LabelsInj(n), +hlj: Re.Label.at(n, j, O.Right(x2, 7n)), +hlk: Re.Label.at(n, k, xk)) ->
  {U32.is_lt(U32.sub(O.Right(x2, 7n), xk), 1) == Sd.Name.is_eq(j, k) : Bool}:
  Equal.trans(Bool, U32.is_lt(U32.sub(O.Right(x2, 7n), xk), 1), U32.is_eq(O.Right(x2, 7n), xk), Sd.Name.is_eq(j, k),
    Wp.sub.lt.one(O.Right(x2, 7n), xk), label.eq(n, j, k, O.Right(x2, 7n), xk, hinj, hlj, hlk))

def ctor.kind.sp(+xk: U32, +x2: U32, +wk: U32, +eq: Bool, +ek: {O.Right(x2, 7n) == wk : U32}, +hlt: {U32.is_lt(wk, xk) == True{} : Bool}) ->
  {(eq || U32.is_lt(U32.sub(O.Right(x2, 7n), xk), 1)) == eq : Bool}:
  %Equal.sym(U32, O.Right(x2, 7n), wk, ek) : {(eq || U32.is_lt(U32.sub(_, xk), 1)) == eq : Bool}
  %Equal.sym(Bool, U32.is_lt(U32.sub(wk, xk), 1), False{}, kind.eq.lt(wk, xk, hlt)) : {(eq || _) == eq : Bool}
  K.or.f(eq)

def ctor.kind.sound.go(+n: Re.Nums, +k: Re.Bs(), +xk: U32, +x: Nt.Wd, +x1: U32, +x2: U32,
  hinj: LabelsInj(n), +hlk: Re.Label.at(n, k, xk), cl: WdClass<n, x, x1, x2>,
  hok: {Nt.Test.is_ok(Nt.Test.ctor{k}, Nt.Wd.sort(x)) == True{} : Bool}) ->
  {(SpecialMatch(x, k) || TestVal(Ma.Op.kind{}, x1, x2, xk, 1)) == Nt.Label.is(Nt.Wd.label(x), k) : Bool}:
  match cl:
    case WdClass.small{+wk, +wf, sh, h16, _, +hlab, +hnum, _, _, _, _, _, _, _, _}:
      %Equal.sym(Maybe<&2, Nt.Number>, Nt.Wd.number(x), None{}, hnum) : {(SpecialMatch.num(_, k) || TestVal(Ma.Op.kind{}, x1, x2, xk, 1)) == Nt.Label.is(Nt.Wd.label(x), k) : Bool}
      %Equal.sym(Maybe<&2, Re.Bs()>, Nt.Wd.label(x), None{}, hlab) : {TestVal(Ma.Op.kind{}, x1, x2, xk, 1) == Nt.Label.is(_, k) : Bool}
      %Equal.sym(U32, O.Right(x2, 7n), wk, shape.kind(x2, wk, wf, sh)) : {U32.is_lt(U32.sub(_, xk), 1) == False{} : Bool}
      kind.eq.lt(wk, xk, Q.lt.trans(wk, 63, xk, Q.lt.trans(wk, 16, 63, h16, {==}), label.at.gt63(n, k, xk, hlk)))
    case WdClass.ptr_ctor{+j, +m, +d, +a, +u, +ew, hw0}:
      %Equal.sym(Nt.Wd, x, Nt.Wd.ptr{Nt.Cell.ctor{j, m}, d, a, u}, ew) : {(SpecialMatch(_, k) || TestVal(Ma.Op.kind{}, x1, x2, xk, 1)) == Nt.Label.is(Nt.Wd.label(_), k) : Bool}
      ctor.kind.lab(n, j, k, xk, x2, hinj, whole.ptr.ctor.label(n, j, m, d, a, u, x1, x2, hw0), hlk)
    case WdClass.ctor{+j, +ew, hw0}:
      %Equal.sym(Nt.Wd, x, Nt.Wd.ctor{j}, ew) : {(SpecialMatch(_, k) || TestVal(Ma.Op.kind{}, x1, x2, xk, 1)) == Nt.Label.is(Nt.Wd.label(_), k) : Bool}
      ctor.kind.lab(n, j, k, xk, x2, hinj, whole.ctor.label(n, j, x1, x2, hw0), hlk)
    case WdClass.odd{+j, +ew, hw0}:
      %Equal.sym(Nt.Wd, x, Nt.Wd.odd{j}, ew) : {(SpecialMatch(_, k) || TestVal(Ma.Op.kind{}, x1, x2, xk, 1)) == Nt.Label.is(Nt.Wd.label(_), k) : Bool}
      ctor.kind.lab(n, j, k, xk, x2, hinj, whole.odd.label(n, j, x1, x2, hw0), hlk)
    case WdClass.nat{0n, +ew, hw0}:
      %Equal.sym(Nt.Wd, x, Nt.Wd.nat{0n}, ew) : {(SpecialMatch(_, k) || TestVal(Ma.Op.kind{}, x1, x2, xk, 1)) == Nt.Label.is(Nt.Wd.label(_), k) : Bool}
      ctor.kind.sp(xk, x2, 16, Sd.Name.is_eq(Nt.Name.zero(), k), shape.kind(x2, 16, 16, whole.const.shape(n, Nt.Wd.nat{0n}, x1, x2, 16, 16, hw0, {==}, {==}, {==})), Q.lt.trans(16, 63, xk, {==}, label.at.gt63(n, k, xk, hlk)))
    case WdClass.nat{1n++m, +ew, hw0}:
      %Equal.sym(Nt.Wd, x, Nt.Wd.nat{1n+m}, ew) : {(SpecialMatch(_, k) || TestVal(Ma.Op.kind{}, x1, x2, xk, 1)) == Nt.Label.is(Nt.Wd.label(_), k) : Bool}
      ctor.kind.sp(xk, x2, 16, Sd.Name.is_eq(Nt.Name.succ(), k), shape.kind(x2, 16, 16, whole.const.shape(n, Nt.Wd.nat{1n+m}, x1, x2, 16, 16, hw0, {==}, {==}, {==})), Q.lt.trans(16, 63, xk, {==}, label.at.gt63(n, k, xk, hlk)))
    case WdClass.word{0n, +w0, +ew, hw0}:
      %Equal.sym(Nt.Wd, x, Nt.Wd.word{0n, w0}, ew) : {(SpecialMatch(_, k) || TestVal(Ma.Op.kind{}, x1, x2, xk, 1)) == Nt.Label.is(Nt.Wd.label(_), k) : Bool}
      ctor.kind.sp(xk, x2, 18, Sd.Name.is_eq(Pg.Program.name.wnil(), k), shape.kind(x2, 18, 16, whole.word.shape(n, 0n, w0, x1, x2, hw0)), Q.lt.trans(18, 63, xk, {==}, label.at.gt63(n, k, xk, hlk)))
    case WdClass.word{1n++p, +w0, +ew, +hw0}:
      +wk = Wo.Kind.word(1n+p)
      %Equal.sym(Nt.Wd, x, Nt.Wd.word{1n+p, w0}, ew) : {(SpecialMatch(_, k) || TestVal(Ma.Op.kind{}, x1, x2, xk, 1)) == Nt.Label.is(Nt.Wd.label(_), k) : Bool}
      ctor.kind.sp(xk, x2, wk, Sd.Name.is_eq(Pg.Program.name.wcon(), k), shape.kind(x2, wk, 16, whole.word.shape(n, 1n+p, w0, x1, x2, hw0)), Q.lt.le.trans(wk, 64, xk, Wp.word.kind.lt64(1n+p, whole.word.le(n, 1n+p, w0, x1, x2, hw0)), label.ge64(xk, label.at.gt63(n, k, xk, hlk))))
    case WdClass.u32{+w0, +ew, hw0}:
      %Equal.sym(Nt.Wd, x, Nt.Wd.u32{w0}, ew) : {(SpecialMatch(_, k) || TestVal(Ma.Op.kind{}, x1, x2, xk, 1)) == Nt.Label.is(Nt.Wd.label(_), k) : Bool}
      ctor.kind.sp(xk, x2, 17, Sd.Name.is_eq(Nt.Name.u32(), k), shape.kind(x2, 17, 16, whole.const.shape(n, Nt.Wd.u32{w0}, x1, x2, 17, 16, hw0, {==}, {==}, {==})), Q.lt.trans(17, 63, xk, {==}, label.at.gt63(n, k, xk, hlk)))
    case WdClass.arr{+a, +s0, +k0, +u, +ew, +hw0}:
      +ak = U32.or(16777216, U32.from_nat(Nt.Flat.code(s0, k0)))
      %Equal.sym(Nt.Wd, x, Nt.Wd.arr{a, s0, k0, u}, ew) : {(SpecialMatch(_, k) || TestVal(Ma.Op.kind{}, x1, x2, xk, 1)) == Nt.Label.is(Nt.Wd.label(_), k) : Bool}
      %Equal.sym(U32, O.Right(x2, 7n), ak, shape.kind(x2, ak, Bool.pick(U32, u, 80, 16), whole.arr.shape(n, a, s0, k0, u, x1, x2, hw0))) : {U32.is_lt(U32.sub(_, xk), 1) == False{} : Bool}
      kind.eq.gt(ak, xk, Q.lt.le.trans(xk, 16777216, ak, label.at.lt24(n, k, xk, hlk), Wp.arr.kind.ge24(U32.from_nat(Nt.Flat.code(s0, k0)), whole.arr.lt24(n, a, s0, k0, u, x1, x2, hw0))))
    case WdClass.none{+ew, hw0}:
      %Equal.sym(Nt.Wd, x, Nt.Wd.none{}, ew) : {(SpecialMatch(_, k) || TestVal(Ma.Op.kind{}, x1, x2, xk, 1)) == Nt.Label.is(Nt.Wd.label(_), k) : Bool}
      %Equal.sym(U32, O.Right(x2, 7n), 33554431, shape.kind(x2, 33554431, 127, whole.const.shape(n, Nt.Wd.none{}, x1, x2, 33554431, 127, hw0, {==}, Wp.fits25.max(), {==}))) : {U32.is_lt(U32.sub(_, xk), 1) == False{} : Bool}
      kind.eq.gt(33554431, xk, Q.lt.trans(xk, 16777216, 33554431, label.at.lt24(n, k, xk, hlk), {==}))
    case WdClass.hdr{+m, +f, +ew, _}: K.ff({(SpecialMatch(x, k) || TestVal(Ma.Op.kind{}, x1, x2, xk, 1)) == Nt.Label.is(Nt.Wd.label(x), k) : Bool}, (%ew : {Nt.Test.is_ok(Nt.Test.ctor{k}, Nt.Wd.sort(_)) == True{} : Bool}; hok))
    case WdClass.fwd{+a, +ew, _}: K.ff({(SpecialMatch(x, k) || TestVal(Ma.Op.kind{}, x1, x2, xk, 1)) == Nt.Label.is(Nt.Wd.label(x), k) : Bool}, (%ew : {Nt.Test.is_ok(Nt.Test.ctor{k}, Nt.Wd.sort(_)) == True{} : Bool}; hok))
    case WdClass.other{+hsort, _, _, _, _}: K.ff({(SpecialMatch(x, k) || TestVal(Ma.Op.kind{}, x1, x2, xk, 1)) == Nt.Label.is(Nt.Wd.label(x), k) : Bool}, (%hsort : {Nt.Test.is_ok(Nt.Test.ctor{k}, _) == True{} : Bool}; hok))
    case WdClass.raw{+hsort, _, _}: K.ff({(SpecialMatch(x, k) || TestVal(Ma.Op.kind{}, x1, x2, xk, 1)) == Nt.Label.is(Nt.Wd.label(x), k) : Bool}, (%hsort : {Nt.Test.is_ok(Nt.Test.ctor{k}, _) == True{} : Bool}; hok))

def sound.ctor(+k: Re.Bs(), +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x: Nt.Wd, +y: Nt.Wd,
  +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  hinj: LabelsInj(n), +hl: Re.Label(n, k), +hr: RefOk(n, rx, ry, x1, x2, y1, y2),
  hx: Re.Is(n, x, x1, x2), +hrun: {Nt.Test.run(Nt.Test.ctor{k}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {StepsResult(n, rx, x1, x2, y1, y2, Cd.Test.steps(Nt.Test.ctor{k}, rx, ry)) == b : Bool}:
  (+xk, +hlk) = hl
  +hok = test.ok.cond(Nt.Test.is_ok(Nt.Test.ctor{k}, Nt.Wd.sort(x)), Nt.Test.calc(Nt.Test.ctor{k}, x, y), b, hrun)
  +hcalc = test.ok.calc(Nt.Test.is_ok(Nt.Test.ctor{k}, Nt.Wd.sort(x)), Nt.Test.calc(Nt.Test.ctor{k}, x, y), b, hrun)
  +cl = whole.classify(n, x, x1, x2, is.to.whole(n, x, x1, x2, Nt.Test.ctor{k}, y, b, hx, hrun))
  %Equal.sym(Bool, StepsResult(n, rx, x1, x2, y1, y2, Cd.Test.steps(Nt.Test.ctor{k}, rx, ry)),
    SpecialVal(Nt.Special.of(k), x1, x2) || StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.kind{}, rx, Cd.Label(k)}]),
    steps.special(Nt.Special.of(k), n, rx, ry, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.kind{}, rx, Cd.Label(k)}], hr)) : {_ == b : Bool}
  %Equal.sym(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.kind{}, rx, Cd.Label(k)}]), TestVal(Ma.Op.kind{}, x1, x2, xk, 1),
    Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.kind{}, rx, Cd.Label(k)}]), TestVal(Ma.Op.kind{}, x1, x2, Re.Number(n, Cd.Word32.label{k}), 1), TestVal(Ma.Op.kind{}, x1, x2, xk, 1),
      step1.xwk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, Cd.Word32.label{k}, 1, hr),
      Equal.cong(U32, Bool, v => TestVal(Ma.Op.kind{}, x1, x2, v, 1), Re.Number(n, Cd.Word32.label{k}), xk, num.label(n, k, xk, hlk)))) : {(SpecialVal(Nt.Special.of(k), x1, x2) || _) == b : Bool}
  %Equal.sym(Bool, SpecialVal(Nt.Special.of(k), x1, x2), SpecialMatch(x, k), special.val.sound.go(Nt.Special.of(k), k, Wp.special.of.is(k), n, x, x1, x2, cl, hok)) : {(_ || TestVal(Ma.Op.kind{}, x1, x2, xk, 1)) == b : Bool}
  Equal.trans(Bool, SpecialMatch(x, k) || TestVal(Ma.Op.kind{}, x1, x2, xk, 1), Nt.Label.is(Nt.Wd.label(x), k), b,
    ctor.kind.sound.go(n, k, xk, x, x1, x2, hinj, hlk, cl, hok), K.some.inj(Bool, Nt.Label.is(Nt.Wd.label(x), k), b, hcalc))

# Helpers for Count.is & Cell.is (Test.count and Test.exact)
# ----------------------------------------------------------

def never.false(+x1: U32, +x2: U32) -> {TestVal(Ma.Op.lt{}, x1, x2, 0, 0) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(x2, 0), False{}, Wp.u32.lt.zero(x2)) : {(_ || (U32.is_eq(x2, 0) && U32.is_lt(x1, 0))) == False{} : Bool}
  %Equal.sym(Bool, U32.is_lt(x1, 0), False{}, Wp.u32.lt.zero(x1)) : {(U32.is_eq(x2, 0) && _) == False{} : Bool}
  K.and.f(U32.is_eq(x2, 0))

def nat.ge16.ne(+p: Nat, +c: Nat, hp: {Nat.is_lt(p, 15n) == False{} : Bool}, hc: {Nat.is_lt(c, Nms.n16()) == True{} : Bool}) ->
  {Nat.is_eq(1n+p, c) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_eq(1n+p, c), Nat.is_eq(c, 1n+p), False{}, Q.neq.sym(1n+p, c), K.lt.ne(c, 1n+p, K.lt.le.lt(c, Nms.n16(), 1n+p, hc, K.lt.not(p, 15n, hp))))

def or32.fits7(+p: Nat, +hp: {Nat.is_lt(p, Nms.n16()) == True{} : Bool}) -> {N.fits(7n, U32.to_nat(U32.or(32, U32.from_nat(p)))) == True{} : Bool}:
  +wp = N.from(4n, p)
  %Equal.sym(U32, U32.from_nat(p), U32{Wp.Pad4(wp)}, Wp.u32.pad4(p, Wp.nat.lt16.fits(p, hp))) : {N.fits(7n, U32.to_nat(U32.or(32, _))) == True{} : Bool}
  %Equal.sym(U32, U32.or(32, U32{Wp.Pad4(wp)}), U32{Wp.Pad7(Wp.Flags7(wp, False{}, False{}))}, Wp.or32.pad4(wp)) : {N.fits(7n, U32.to_nat(_)) == True{} : Bool}
  Wp.pad7.fits(Wp.Flags7(wp, False{}, False{}))

def and.mask25(+k: U32, +hk: {N.fits(Nms.n25(), U32.to_nat(k)) == True{} : Bool}) -> {U32.and(k, 33554431) == k : U32}:
  +wk = N.from(Nms.n25(), U32.to_nat(k))
  %Equal.sym(U32, k, U32{Wp.Pad25(wk)}, Wp.u32.pad25(k, hk)) : {U32.and(_, 33554431) == _ : U32}
  Equal.trans(U32, U32.and(U32{Wp.Pad25(wk)}, U32{Wp.Pad25(W.ones(Nms.n25()))}), U32{Wp.Pad25(Word.and(Nms.n25(), wk, W.ones(Nms.n25())))}, U32{Wp.Pad25(wk)},
    Wp.and.pad25(wk, W.ones(Nms.n25())), Equal.cong(Word(Nms.n25()), U32, v => U32{Wp.Pad25(v)}, Word.and(Nms.n25(), wk, W.ones(Nms.n25())), wk, W.and.ones(Nms.n25(), wk)))

def and.mask47.fits(+f: U32, +hf: {N.fits(7n, U32.to_nat(f)) == True{} : Bool}) -> {N.fits(7n, U32.to_nat(U32.and(f, 47))) == True{} : Bool}:
  +wf = N.from(7n, U32.to_nat(f))
  +m47 : Word(7n) = WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}
  %Equal.sym(U32, f, U32{Wp.Pad7(wf)}, Wp.u32.pad7(f, hf)) : {N.fits(7n, U32.to_nat(U32.and(_, 47))) == True{} : Bool}
  %Equal.sym(U32, U32.and(U32{Wp.Pad7(wf)}, U32{Wp.Pad7(m47)}), U32{Wp.Pad7(Word.and(7n, wf, m47))}, Wp.and.pad7(wf, m47)) : {N.fits(7n, U32.to_nat(_)) == True{} : Bool}
  Wp.pad7.fits(Word.and(7n, wf, m47))

# Soundness for Test.count
# ------------------------

def CountVal(m: Nat, +x1: U32, +x2: U32) -> Bool:
  match m:
    case 0n: TestVal(Ma.Op.high{}, x1, x2, 63, 16)
    case 1n++p: Bool.pick(Bool, Nat.is_lt(p, 15n), TestVal(Ma.Op.high{}, x1, x2, 47, U32.or(32, U32.from_nat(1n+p))), TestVal(Ma.Op.lt{}, x1, x2, 0, 0))

def steps.count.succ(lt: Bool, +p: Nat, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {StepsResult(n, rx, x1, x2, y1, y2, Bool.pick(List<&2, Cd.Step>, lt, [Cd.Step.need{Ma.Op.high{}, rx, Cd.Const(47, U32.or(32, U32.from_nat(1n+p)))}], Cd.Never(rx))) ==
   Bool.pick(Bool, lt, TestVal(Ma.Op.high{}, x1, x2, 47, U32.or(32, U32.from_nat(1n+p))), TestVal(Ma.Op.lt{}, x1, x2, 0, 0)) : Bool}:
  match lt:
    case True{}: step1.xkk(Ma.Op.high{}, n, rx, ry, x1, x2, y1, y2, 47, U32.or(32, U32.from_nat(1n+p)), hr)
    case False{}: step1.xkk(Ma.Op.lt{}, n, rx, ry, x1, x2, y1, y2, 0, 0, hr)

def steps.count(m: Nat, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {StepsResult(n, rx, x1, x2, y1, y2, Cd.Count.is(m, rx)) == CountVal(m, x1, x2) : Bool}:
  match m:
    case 0n: step1.xkk(Ma.Op.high{}, n, rx, ry, x1, x2, y1, y2, 63, 16, hr)
    case 1n++p: steps.count.succ(Nat.is_lt(p, 15n), p, n, rx, ry, x1, x2, y1, y2, hr)

def FieldsVal(s: Nt.Special, +m: Nat, +x1: U32, +x2: U32) -> Bool:
  match s:
    case Nt.Special.none{}: CountVal(m, x1, x2)
    case +s0: Bool.pick(Bool, Nat.is_eq(Cd.Special.count(s0), m), TestVal(Ma.Op.kind{}, x1, x2, 0, 64) || CountVal(m, x1, x2), Bool.not(TestVal(Ma.Op.kind{}, x1, x2, 0, 64)) && CountVal(m, x1, x2))

def steps.fields.special(eq: Bool, +m: Nat, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {StepsResult(n, rx, x1, x2, y1, y2, Con{Bool.pick(Cd.Step, eq, Cd.Step.hit{Ma.Op.kind{}, rx, Cd.Packed()}, Cd.Step.need{Ma.Op.no{Ma.Op.kind{}}, rx, Cd.Packed()}), Cd.Count.is(m, rx)}) ==
   Bool.pick(Bool, eq, TestVal(Ma.Op.kind{}, x1, x2, 0, 64) || CountVal(m, x1, x2), Bool.not(TestVal(Ma.Op.kind{}, x1, x2, 0, 64)) && CountVal(m, x1, x2)) : Bool}:
  match eq:
    case True{}:
      %Equal.sym(Bool, TestVal(Ma.Op.kind{}, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Re.Number(n, Cd.Word32.k{0}), Re.Number(n, Cd.Word32.k{64})), TestVal(Ma.Op.kind{}, x1, x2, 0, 64), val.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, 0, 64, hr)) :
        {(_ || StepsResult(n, rx, x1, x2, y1, y2, Cd.Count.is(m, rx))) == (TestVal(Ma.Op.kind{}, x1, x2, 0, 64) || CountVal(m, x1, x2)) : Bool}
      Equal.cong(Bool, Bool, c => TestVal(Ma.Op.kind{}, x1, x2, 0, 64) || c, StepsResult(n, rx, x1, x2, y1, y2, Cd.Count.is(m, rx)), CountVal(m, x1, x2), steps.count(m, n, rx, ry, x1, x2, y1, y2, hr))
    case False{}:
      %Equal.sym(Bool, TestVal(Ma.Op.kind{}, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Re.Number(n, Cd.Word32.k{0}), Re.Number(n, Cd.Word32.k{64})), TestVal(Ma.Op.kind{}, x1, x2, 0, 64), val.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, 0, 64, hr)) :
        {(Bool.not(_) && StepsResult(n, rx, x1, x2, y1, y2, Cd.Count.is(m, rx))) == (Bool.not(TestVal(Ma.Op.kind{}, x1, x2, 0, 64)) && CountVal(m, x1, x2)) : Bool}
      Equal.cong(Bool, Bool, c => Bool.not(TestVal(Ma.Op.kind{}, x1, x2, 0, 64)) && c, StepsResult(n, rx, x1, x2, y1, y2, Cd.Count.is(m, rx)), CountVal(m, x1, x2), steps.count(m, n, rx, ry, x1, x2, y1, y2, hr))

def steps.fields(s: Nt.Special, +m: Nat, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {StepsResult(n, rx, x1, x2, y1, y2, Cd.Fields.is(s, m, rx)) == FieldsVal(s, m, x1, x2) : Bool}:
  match s:
    case Nt.Special.none{}: steps.count(m, n, rx, ry, x1, x2, y1, y2, hr)
    case Nt.Special.zero{}: steps.fields.special(Nat.is_eq(0n, m), m, n, rx, ry, x1, x2, y1, y2, hr)
    case Nt.Special.succ{}: steps.fields.special(Nat.is_eq(1n, m), m, n, rx, ry, x1, x2, y1, y2, hr)
    case Nt.Special.wnil{}: steps.fields.special(Nat.is_eq(0n, m), m, n, rx, ry, x1, x2, y1, y2, hr)
    case Nt.Special.wcon{}: steps.fields.special(Nat.is_eq(2n, m), m, n, rx, ry, x1, x2, y1, y2, hr)
    case Nt.Special.u32{}: steps.fields.special(Nat.is_eq(1n, m), m, n, rx, ry, x1, x2, y1, y2, hr)

def pick.same(c: Bool, +v: Bool) -> {Bool.pick(Bool, c, v, v) == v : Bool}:
  match c:
    case True{}: {==}
    case False{}: {==}

def pick.id(c: Bool) -> {Bool.pick(Bool, c, True{}, False{}) == c : Bool}:
  match c:
    case True{}: {==}
    case False{}: {==}

def fields.ge64.of(+c: Nat, +m: Nat, +x1: U32, +x2: U32, +hk: {U32.is_le(64, O.Right(x2, 7n)) == True{} : Bool}) ->
  {Bool.pick(Bool, Nat.is_eq(c, m), TestVal(Ma.Op.kind{}, x1, x2, 0, 64) || CountVal(m, x1, x2), Bool.not(TestVal(Ma.Op.kind{}, x1, x2, 0, 64)) && CountVal(m, x1, x2)) == CountVal(m, x1, x2) : Bool}:
  +hp : {TestVal(Ma.Op.kind{}, x1, x2, 0, 64) == False{} : Bool} = (%Equal.sym(U32, U32.sub(O.Right(x2, 7n), 0), O.Right(x2, 7n), H.u32.sub.zero(O.Right(x2, 7n))) : {U32.is_lt(_, 64) == False{} : Bool}; Q.le.not(64, O.Right(x2, 7n), hk))
  %Equal.sym(Bool, TestVal(Ma.Op.kind{}, x1, x2, 0, 64), False{}, hp) : {Bool.pick(Bool, Nat.is_eq(c, m), _ || CountVal(m, x1, x2), Bool.not(_) && CountVal(m, x1, x2)) == CountVal(m, x1, x2) : Bool}
  pick.same(Nat.is_eq(c, m), CountVal(m, x1, x2))

def fields.ge64(s: Nt.Special, +m: Nat, +x1: U32, +x2: U32, +hk: {U32.is_le(64, O.Right(x2, 7n)) == True{} : Bool}) -> {FieldsVal(s, m, x1, x2) == CountVal(m, x1, x2) : Bool}:
  match s:
    case Nt.Special.none{}: {==}
    case Nt.Special.zero{}: fields.ge64.of(0n, m, x1, x2, hk)
    case Nt.Special.succ{}: fields.ge64.of(1n, m, x1, x2, hk)
    case Nt.Special.wnil{}: fields.ge64.of(0n, m, x1, x2, hk)
    case Nt.Special.wcon{}: fields.ge64.of(2n, m, x1, x2, hk)
    case Nt.Special.u32{}: fields.ge64.of(1n, m, x1, x2, hk)

def count.ptr.succ(lt: Bool, +p: Nat, +c: Nat, +d: Bool, +u: Bool, +xj: U32, +x1: U32, +x2: U32,
  +hc16: {Nat.is_lt(c, Nms.n16()) == True{} : Bool}, +hs: Wp.HiShape(x2, xj, Cd.Ptr.flags(d, u, c)), +elt: {Nat.is_lt(p, 15n) == lt : Bool}) ->
  {Bool.pick(Bool, lt, TestVal(Ma.Op.high{}, x1, x2, 47, U32.or(32, U32.from_nat(1n+p))), TestVal(Ma.Op.lt{}, x1, x2, 0, 0)) == Nat.is_eq(1n+p, c) : Bool}:
  match lt elt:
    case True{} elt0:
      %Equal.sym(U32, U32.and(x2, 47), U32.and(Cd.Ptr.flags(d, u, c), 47), Wp.shape.and.flags(x2, xj, Cd.Ptr.flags(d, u, c), 47, hs, {==})) : {U32.is_eq(_, U32.or(32, U32.from_nat(1n+p))) == Nat.is_eq(1n+p, c) : Bool}
      %Equal.sym(U32, U32.and(Cd.Ptr.flags(d, u, c), 47), U32.or(32, U32.from_nat(c)), ptr.flags.and47(d, u, c, hc16)) : {U32.is_eq(_, U32.or(32, U32.from_nat(1n+p))) == Nat.is_eq(1n+p, c) : Bool}
      Equal.trans(Bool, U32.is_eq(U32.or(32, U32.from_nat(c)), U32.or(32, U32.from_nat(1n+p))), Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), Wp.or32.eq(c, 1n+p, hc16, elt0), Q.neq.sym(c, 1n+p))
    case False{} elt0: Equal.trans(Bool, TestVal(Ma.Op.lt{}, x1, x2, 0, 0), False{}, Nat.is_eq(1n+p, c), never.false(x1, x2), Equal.sym(Bool, Nat.is_eq(1n+p, c), False{}, nat.ge16.ne(p, c, elt0, hc16)))

def count.ptr(m: Nat, +c: Nat, +d: Bool, +u: Bool, +xj: U32, +x1: U32, +x2: U32,
  +hc0: {Nat.is_lt(0n, c) == True{} : Bool}, +hc16: {Nat.is_lt(c, Nms.n16()) == True{} : Bool}, +hs: Wp.HiShape(x2, xj, Cd.Ptr.flags(d, u, c))) ->
  {CountVal(m, x1, x2) == Nat.is_eq(m, c) : Bool}:
  match m:
    case 0n:
      %Equal.sym(U32, U32.and(x2, 63), U32.and(Cd.Ptr.flags(d, u, c), 63), Wp.shape.and.flags(x2, xj, Cd.Ptr.flags(d, u, c), 63, hs, {==})) : {U32.is_eq(_, 16) == Nat.is_eq(0n, c) : Bool}
      Equal.trans(Bool, U32.is_eq(U32.and(Cd.Ptr.flags(d, u, c), 63), 16), False{}, Nat.is_eq(0n, c), ptr.flags.and63.ne16(d, u, c, hc16), Equal.sym(Bool, Nat.is_eq(0n, c), False{}, K.lt.ne(0n, c, hc0)))
    case 1n++p: count.ptr.succ(Nat.is_lt(p, 15n), p, c, d, u, xj, x1, x2, hc16, hs, {==})

def count.no_fields.succ(lt: Bool, +p: Nat, +xj: U32, +f: U32, +x1: U32, +x2: U32,
  +hs: Wp.HiShape(x2, xj, f), +hf: {U32.and(f, 47) == 0 : U32}, +elt: {Nat.is_lt(p, 15n) == lt : Bool}) ->
  {Bool.pick(Bool, lt, TestVal(Ma.Op.high{}, x1, x2, 47, U32.or(32, U32.from_nat(1n+p))), TestVal(Ma.Op.lt{}, x1, x2, 0, 0)) == False{} : Bool}:
  match lt elt:
    case True{} elt0:
      %Equal.sym(U32, U32.and(x2, 47), 0, Equal.trans(U32, U32.and(x2, 47), U32.and(f, 47), 0, Wp.shape.and.flags(x2, xj, f, 47, hs, {==}), hf)) : {U32.is_eq(_, U32.or(32, U32.from_nat(1n+p))) == False{} : Bool}
      Wp.or32.ne0(1n+p, elt0)
    case False{} _: never.false(x1, x2)

def count.ctor(m: Nat, +xj: U32, +x1: U32, +x2: U32, +hs: Wp.HiShape(x2, xj, 16)) -> {CountVal(m, x1, x2) == Nat.is_eq(m, 0n) : Bool}:
  match m:
    case 0n: (%Equal.sym(U32, U32.and(x2, 63), 16, Wp.shape.and.flags(x2, xj, 16, 63, hs, {==})) : {U32.is_eq(_, 16) == True{} : Bool}; {==})
    case 1n++p: count.no_fields.succ(Nat.is_lt(p, 15n), p, xj, 16, x1, x2, hs, {==}, {==})

def count.odd(m: Nat, +xj: U32, +x1: U32, +x2: U32, +hs: Wp.HiShape(x2, xj, 0)) -> {CountVal(m, x1, x2) == False{} : Bool}:
  match m:
    case 0n: (%Equal.sym(U32, U32.and(x2, 63), 0, Wp.shape.and.flags(x2, xj, 0, 63, hs, {==})) : {U32.is_eq(_, 16) == False{} : Bool}; {==})
    case 1n++p: count.no_fields.succ(Nat.is_lt(p, 15n), p, xj, 0, x1, x2, hs, {==}, {==})

def count.if.cond(ok: Bool, +m: Nat, +c: Nat, +b: Bool, h: {Nt.Test.count.if(ok, m, c) == Some{b} : Maybe<&2, Bool>}) -> {ok == True{} : Bool}:
  match ok h:
    case True{} _: {==}
    case False{} h0: K.none.some(Bool, {False{} == True{} : Bool}, b, h0)

def count.special.arm(+target: Re.Bs(), +c: Nat, +k: Re.Bs(), +m: Nat, +x1: U32, +x2: U32, +b: Bool,
  +hk: {U32.is_lt(O.Right(x2, 7n), 64) == True{} : Bool},
  +es: {FieldsVal(Nt.Special.of(target), m, x1, x2) == Bool.pick(Bool, Nat.is_eq(c, m), TestVal(Ma.Op.kind{}, x1, x2, 0, 64) || CountVal(m, x1, x2), Bool.not(TestVal(Ma.Op.kind{}, x1, x2, 0, 64)) && CountVal(m, x1, x2)) : Bool},
  +hr: {Nt.Test.count.if(Sd.Name.is_eq(target, k), m, c) == Some{b} : Maybe<&2, Bool>}) -> {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}:
  +ek0 = count.if.cond(Sd.Name.is_eq(target, k), m, c, b, hr)
  +eb = Fit.count.eq(Sd.Name.is_eq(target, k), m, c, b, hr)
  %Nmp.name.eq(target, k, ek0) : {FieldsVal(Nt.Special.of(_), m, x1, x2) == b : Bool}
  +hp : {TestVal(Ma.Op.kind{}, x1, x2, 0, 64) == True{} : Bool} = (%Equal.sym(U32, U32.sub(O.Right(x2, 7n), 0), O.Right(x2, 7n), H.u32.sub.zero(O.Right(x2, 7n))) : {U32.is_lt(_, 64) == True{} : Bool}; hk)
  Equal.trans(Bool, FieldsVal(Nt.Special.of(target), m, x1, x2),
    Bool.pick(Bool, Nat.is_eq(c, m), TestVal(Ma.Op.kind{}, x1, x2, 0, 64) || CountVal(m, x1, x2), Bool.not(TestVal(Ma.Op.kind{}, x1, x2, 0, 64)) && CountVal(m, x1, x2)), b, es,
    (%Equal.sym(Bool, TestVal(Ma.Op.kind{}, x1, x2, 0, 64), True{}, hp) : {Bool.pick(Bool, Nat.is_eq(c, m), _ || CountVal(m, x1, x2), Bool.not(_) && CountVal(m, x1, x2)) == b : Bool};
     Equal.trans(Bool, Bool.pick(Bool, Nat.is_eq(c, m), True{} || CountVal(m, x1, x2), False{} && CountVal(m, x1, x2)), Nat.is_eq(c, m), b,
       pick.id(Nat.is_eq(c, m)), Equal.trans(Bool, Nat.is_eq(c, m), Nat.is_eq(m, c), b, Q.neq.sym(c, m), eb))))

def sound.count.go(+k: Re.Bs(), +m: Nat, +n: Re.Nums, +x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  cl: WdClass<n, x, x1, x2>, hrun: {Nt.Test.run(Nt.Test.count{k, m}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}:
  match cl:
    case WdClass.small{_, _, _, _, +hsort, +hlab, _, _, _, _, _, _, _, +hno, _}:
      +hr1 : {Nt.Test.calc(Nt.Test.count{k, m}, x, y) == Some{b} : Maybe<&2, Bool>} = (%hsort : {Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.count{k, m}, _), Nt.Test.calc(Nt.Test.count{k, m}, x, y)) == Some{b} : Maybe<&2, Bool>}; hrun)
      +hr2 : {Nt.Test.count.if(Nt.Label.is(Nt.Wd.label(x), k), m, Nt.Wd.count(x)) == Some{b} : Maybe<&2, Bool>} = (%calc.count.not_odd(k, m, x, y, hno) : {_ == Some{b} : Maybe<&2, Bool>}; hr1)
      K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, (%hlab : {Nt.Test.count.if(Nt.Label.is(_, k), m, Nt.Wd.count(x)) == Some{b} : Maybe<&2, Bool>}; hr2))
    case WdClass.odd{+j, +ew, +hw0}:
      Equal.trans(Bool, FieldsVal(Nt.Special.of(k), m, x1, x2), CountVal(m, x1, x2), b,
        fields.ge64(Nt.Special.of(k), m, x1, x2, label.ge64(O.Right(x2, 7n), label.at.gt63(n, j, O.Right(x2, 7n), whole.odd.label(n, j, x1, x2, hw0)))),
        Equal.trans(Bool, CountVal(m, x1, x2), False{}, b, count.odd(m, O.Right(x2, 7n), x1, x2, whole.odd.shape(n, j, x1, x2, hw0)), K.some.inj(Bool, False{}, b, (%ew : {Nt.Test.run(Nt.Test.count{k, m}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))))
    case WdClass.ptr_ctor{+j, +c, +d, +a, +u, +ew, +hw0}:
      +eb = Fit.count.eq(Sd.Name.is_eq(j, k), m, c, b, (%ew : {Nt.Test.run(Nt.Test.count{k, m}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
      Equal.trans(Bool, FieldsVal(Nt.Special.of(k), m, x1, x2), CountVal(m, x1, x2), b,
        fields.ge64(Nt.Special.of(k), m, x1, x2, label.ge64(O.Right(x2, 7n), label.at.gt63(n, j, O.Right(x2, 7n), whole.ptr.ctor.label(n, j, c, d, a, u, x1, x2, hw0)))),
        Equal.trans(Bool, CountVal(m, x1, x2), Nat.is_eq(m, c), b, count.ptr(m, c, d, u, O.Right(x2, 7n), x1, x2, whole.ptr.ctor.gt0(n, j, c, d, a, u, x1, x2, hw0), whole.ptr.ctor.lt16(n, j, c, d, a, u, x1, x2, hw0), whole.ptr.ctor.shape(n, j, c, d, a, u, x1, x2, hw0)), eb))
    case WdClass.ctor{+j, +ew, +hw0}:
      +eb = Fit.count.eq(Sd.Name.is_eq(j, k), m, 0n, b, (%ew : {Nt.Test.run(Nt.Test.count{k, m}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
      Equal.trans(Bool, FieldsVal(Nt.Special.of(k), m, x1, x2), CountVal(m, x1, x2), b,
        fields.ge64(Nt.Special.of(k), m, x1, x2, label.ge64(O.Right(x2, 7n), label.at.gt63(n, j, O.Right(x2, 7n), whole.ctor.label(n, j, x1, x2, hw0)))),
        Equal.trans(Bool, CountVal(m, x1, x2), Nat.is_eq(m, 0n), b, count.ctor(m, O.Right(x2, 7n), x1, x2, whole.ctor.shape(n, j, x1, x2, hw0)), eb))
    case WdClass.nat{0n, +ew, hw0}: count.special.arm(Nt.Name.zero(), 0n, k, m, x1, x2, b, (%Equal.sym(U32, O.Right(x2, 7n), 16, shape.kind(x2, 16, 16, whole.const.shape(n, Nt.Wd.nat{0n}, x1, x2, 16, 16, hw0, {==}, {==}, {==}))) : {U32.is_lt(_, 64) == True{} : Bool}; {==}), {==}, (%ew : {Nt.Test.run(Nt.Test.count{k, m}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.nat{1n++q, +ew, hw0}: count.special.arm(Nt.Name.succ(), 1n, k, m, x1, x2, b, (%Equal.sym(U32, O.Right(x2, 7n), 16, shape.kind(x2, 16, 16, whole.const.shape(n, Nt.Wd.nat{1n+q}, x1, x2, 16, 16, hw0, {==}, {==}, {==}))) : {U32.is_lt(_, 64) == True{} : Bool}; {==}), {==}, (%ew : {Nt.Test.run(Nt.Test.count{k, m}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.word{0n, +w0, +ew, hw0}: count.special.arm(Pg.Program.name.wnil(), 0n, k, m, x1, x2, b, (%Equal.sym(U32, O.Right(x2, 7n), 18, shape.kind(x2, 18, 16, whole.word.shape(n, 0n, w0, x1, x2, hw0))) : {U32.is_lt(_, 64) == True{} : Bool}; {==}), {==}, (%ew : {Nt.Test.run(Nt.Test.count{k, m}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.word{1n++q, +w0, +ew, +hw0}: count.special.arm(Pg.Program.name.wcon(), 2n, k, m, x1, x2, b, (%Equal.sym(U32, O.Right(x2, 7n), Wo.Kind.word(1n+q), shape.kind(x2, Wo.Kind.word(1n+q), 16, whole.word.shape(n, 1n+q, w0, x1, x2, hw0))) : {U32.is_lt(_, 64) == True{} : Bool}; Wp.word.kind.lt64(1n+q, whole.word.le(n, 1n+q, w0, x1, x2, hw0))), {==}, (%ew : {Nt.Test.run(Nt.Test.count{k, m}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.u32{+w0, +ew, hw0}: count.special.arm(Nt.Name.u32(), 1n, k, m, x1, x2, b, (%Equal.sym(U32, O.Right(x2, 7n), 17, shape.kind(x2, 17, 16, whole.const.shape(n, Nt.Wd.u32{w0}, x1, x2, 17, 16, hw0, {==}, {==}, {==}))) : {U32.is_lt(_, 64) == True{} : Bool}; {==}), {==}, (%ew : {Nt.Test.run(Nt.Test.count{k, m}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.arr{+a, +s0, +k0, +u, +ew, _}: K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, (%ew : {Nt.Test.run(Nt.Test.count{k, m}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.none{+ew, _}: K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, (%ew : {Nt.Test.run(Nt.Test.count{k, m}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.hdr{+j, +f, +ew, _}: K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, (%ew : {Nt.Test.run(Nt.Test.count{k, m}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.fwd{+a, +ew, _}: K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, (%ew : {Nt.Test.run(Nt.Test.count{k, m}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.other{+hsort, _, _, _, _}: K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, (%hsort : {Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.count{k, m}, _), Nt.Test.calc(Nt.Test.count{k, m}, x, y)) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.raw{+hsort, _, _}: K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, (%hsort : {Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.count{k, m}, _), Nt.Test.calc(Nt.Test.count{k, m}, x, y)) == Some{b} : Maybe<&2, Bool>}; hrun))

def sound.count(+k: Re.Bs(), +m: Nat, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x: Nt.Wd, +y: Nt.Wd,
  +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  +hr: RefOk(n, rx, ry, x1, x2, y1, y2), hx: Re.Is(n, x, x1, x2), +hrun: {Nt.Test.run(Nt.Test.count{k, m}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {StepsResult(n, rx, x1, x2, y1, y2, Cd.Test.steps(Nt.Test.count{k, m}, rx, ry)) == b : Bool}:
  Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, Cd.Fields.is(Nt.Special.of(k), m, rx)), FieldsVal(Nt.Special.of(k), m, x1, x2), b,
    steps.fields(Nt.Special.of(k), m, n, rx, ry, x1, x2, y1, y2, hr),
    sound.count.go(k, m, n, x, y, x1, x2, b, whole.classify(n, x, x1, x2, is.to.whole(n, x, x1, x2, Nt.Test.count{k, m}, y, b, hx, hrun)), hrun))

# Soundness for Test.exact (via WdClass)
# --------------------------------------

def CellVal(m: Nat, +xk: U32, +x1: U32, +x2: U32) -> Bool:
  match m:
    case 0n: TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(xk, 16))
    case 1n++p: Bool.pick(Bool, Nat.is_lt(p, 15n), TestVal(Ma.Op.high{}, x1, x2, 4294967215, Wo.High(xk, U32.or(32, U32.from_nat(1n+p)))), TestVal(Ma.Op.lt{}, x1, x2, 0, 0))

def steps.cell.succ(lt: Bool, +p: Nat, +k: Re.Bs(), +xk: U32, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref,
  +x1: U32, +x2: U32, +y1: U32, +y2: U32, +hlk: Re.Label.at(n, k, xk), +hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {StepsResult(n, rx, x1, x2, y1, y2, Bool.pick(List<&2, Cd.Step>, lt, [Cd.Step.need{Ma.Op.high{}, rx, Cd.Ref.const{Cd.Word32.k{4294967215}, Cd.Word32.high{k, U32.or(32, U32.from_nat(1n+p))}}}], Cd.Never(rx))) ==
   Bool.pick(Bool, lt, TestVal(Ma.Op.high{}, x1, x2, 4294967215, Wo.High(xk, U32.or(32, U32.from_nat(1n+p)))), TestVal(Ma.Op.lt{}, x1, x2, 0, 0)) : Bool}:
  match lt:
    case True{}: Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.high{}, rx, Cd.Ref.const{Cd.Word32.k{4294967215}, Cd.Word32.high{k, U32.or(32, U32.from_nat(1n+p))}}}]),
      TestVal(Ma.Op.high{}, x1, x2, 4294967215, Re.Number(n, Cd.Word32.high{k, U32.or(32, U32.from_nat(1n+p))})), TestVal(Ma.Op.high{}, x1, x2, 4294967215, Wo.High(xk, U32.or(32, U32.from_nat(1n+p)))),
      step1.xkw(Ma.Op.high{}, n, rx, ry, x1, x2, y1, y2, 4294967215, Cd.Word32.high{k, U32.or(32, U32.from_nat(1n+p))}, hr),
      Equal.cong(U32, Bool, v => TestVal(Ma.Op.high{}, x1, x2, 4294967215, v), Re.Number(n, Cd.Word32.high{k, U32.or(32, U32.from_nat(1n+p))}), Wo.High(xk, U32.or(32, U32.from_nat(1n+p))), num.high(n, k, xk, U32.or(32, U32.from_nat(1n+p)), hlk)))
    case False{}: step1.xkk(Ma.Op.lt{}, n, rx, ry, x1, x2, y1, y2, 0, 0, hr)

def steps.cell(m: Nat, +k: Re.Bs(), +xk: U32, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref,
  +x1: U32, +x2: U32, +y1: U32, +y2: U32, +hlk: Re.Label.at(n, k, xk), +hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {StepsResult(n, rx, x1, x2, y1, y2, Cd.Cell.is(m, k, rx)) == CellVal(m, xk, x1, x2) : Bool}:
  match m:
    case 0n: Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.eq{}, rx, Cd.Ref.const{Cd.Word32.k{0}, Cd.Word32.high{k, 16}}}]),
      TestVal(Ma.Op.eq{}, x1, x2, 0, Re.Number(n, Cd.Word32.high{k, 16})), TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(xk, 16)),
      step1.xkw(Ma.Op.eq{}, n, rx, ry, x1, x2, y1, y2, 0, Cd.Word32.high{k, 16}, hr),
      Equal.cong(U32, Bool, v => TestVal(Ma.Op.eq{}, x1, x2, 0, v), Re.Number(n, Cd.Word32.high{k, 16}), Wo.High(xk, 16), num.high(n, k, xk, 16, hlk)))
    case 1n++p: steps.cell.succ(Nat.is_lt(p, 15n), p, k, xk, n, rx, ry, x1, x2, y1, y2, hlk, hr)

def steps.exact.pick(eq: Bool, +s: Nt.Special, +m: Nat, +k: Re.Bs(), +xk: U32, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref,
  +x1: U32, +x2: U32, +y1: U32, +y2: U32, +hlk: Re.Label.at(n, k, xk), +hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {StepsResult(n, rx, x1, x2, y1, y2, Cd.Steps.join(Bool.pick(List<&2, Cd.Step>, eq, Cd.Special.is(s, rx), Nil{}), Cd.Cell.is(m, k, rx))) ==
   ((eq && SpecialVal(s, x1, x2)) || CellVal(m, xk, x1, x2)) : Bool}:
  match eq:
    case True{}: Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, Cd.Steps.join(Cd.Special.is(s, rx), Cd.Cell.is(m, k, rx))),
      SpecialVal(s, x1, x2) || StepsResult(n, rx, x1, x2, y1, y2, Cd.Cell.is(m, k, rx)), SpecialVal(s, x1, x2) || CellVal(m, xk, x1, x2),
      steps.special(s, n, rx, ry, x1, x2, y1, y2, Cd.Cell.is(m, k, rx), hr),
      Equal.cong(Bool, Bool, c => SpecialVal(s, x1, x2) || c, StepsResult(n, rx, x1, x2, y1, y2, Cd.Cell.is(m, k, rx)), CellVal(m, xk, x1, x2), steps.cell(m, k, xk, n, rx, ry, x1, x2, y1, y2, hlk, hr)))
    case False{}: steps.cell(m, k, xk, n, rx, ry, x1, x2, y1, y2, hlk, hr)

def shape.cell.high(+hi: U32, +k0: U32, +f0: U32, +xk: U32, +p: Nat,
  +hs: Wp.HiShape(hi, k0, f0), +hxk: {N.fits(Nms.n25(), U32.to_nat(xk)) == True{} : Bool}, +hp: {Nat.is_lt(p, Nms.n16()) == True{} : Bool}) ->
  {U32.is_eq(U32.and(hi, 4294967215), Wo.High(xk, U32.or(32, U32.from_nat(p)))) == (U32.is_eq(k0, xk) && U32.is_eq(U32.and(f0, 47), U32.or(32, U32.from_nat(p)))) : Bool}:
  (_, hs2) = hs
  (+hk0, +hf0) = hs2
  %Equal.sym(U32, U32.and(hi, Wo.High(33554431, 47)), Wo.High(U32.and(k0, 33554431), U32.and(f0, 47)), Wp.shape.and.mask(hi, k0, f0, 33554431, 47, hs, Wp.fits25.max(), {==})) :
    {U32.is_eq(_, Wo.High(xk, U32.or(32, U32.from_nat(p)))) == (U32.is_eq(k0, xk) && U32.is_eq(U32.and(f0, 47), U32.or(32, U32.from_nat(p)))) : Bool}
  %Equal.sym(U32, U32.and(k0, 33554431), k0, and.mask25(k0, hk0)) :
    {U32.is_eq(Wo.High(_, U32.and(f0, 47)), Wo.High(xk, U32.or(32, U32.from_nat(p)))) == (U32.is_eq(k0, xk) && U32.is_eq(U32.and(f0, 47), U32.or(32, U32.from_nat(p)))) : Bool}
  Wp.high.eq(k0, U32.and(f0, 47), xk, U32.or(32, U32.from_nat(p)), hk0, and.mask47.fits(f0, hf0), hxk, or32.fits7(p, hp))

def cell.false.ne_kind.succ(lt: Bool, +p: Nat, +xk: U32, +x1: U32, +x2: U32, +k0: U32, +f0: U32,
  +hs: Wp.HiShape(x2, k0, f0), +hxk: {N.fits(Nms.n25(), U32.to_nat(xk)) == True{} : Bool}, +hne: {U32.is_eq(k0, xk) == False{} : Bool}, +elt: {Nat.is_lt(p, 15n) == lt : Bool}) ->
  {Bool.pick(Bool, lt, TestVal(Ma.Op.high{}, x1, x2, 4294967215, Wo.High(xk, U32.or(32, U32.from_nat(1n+p)))), TestVal(Ma.Op.lt{}, x1, x2, 0, 0)) == False{} : Bool}:
  match lt elt:
    case True{} elt0: Equal.trans(Bool, TestVal(Ma.Op.high{}, x1, x2, 4294967215, Wo.High(xk, U32.or(32, U32.from_nat(1n+p)))),
      U32.is_eq(k0, xk) && U32.is_eq(U32.and(f0, 47), U32.or(32, U32.from_nat(1n+p))), False{}, shape.cell.high(x2, k0, f0, xk, 1n+p, hs, hxk, elt0),
      (%Equal.sym(Bool, U32.is_eq(k0, xk), False{}, hne) : {(_ && U32.is_eq(U32.and(f0, 47), U32.or(32, U32.from_nat(1n+p)))) == False{} : Bool}; {==}))
    case False{} _: never.false(x1, x2)

def cell.false.ne_kind(m: Nat, +xk: U32, +x1: U32, +x2: U32, +k0: U32, +f0: U32,
  +hs: Wp.HiShape(x2, k0, f0), +hxk: {N.fits(Nms.n25(), U32.to_nat(xk)) == True{} : Bool}, +hne: {U32.is_eq(k0, xk) == False{} : Bool}) ->
  {CellVal(m, xk, x1, x2) == False{} : Bool}:
  match m:
    case 0n: eq.hi.false(x1, x2, 0, Wo.High(xk, 16), Wp.shape.eq.ne_kind(x2, k0, f0, xk, 16, hs, hxk, {==}, hne))
    case 1n++p: cell.false.ne_kind.succ(Nat.is_lt(p, 15n), p, xk, x1, x2, k0, f0, hs, hxk, hne, {==})

def cell.ptr.succ(lt: Bool, +p: Nat, +n: Re.Nums, +j: Re.Bs(), +k: Re.Bs(), +c: Nat, +d: Bool, +u: Bool,
  +xj: U32, +xk: U32, +x1: U32, +x2: U32, hinj: LabelsInj(n), +hlj: Re.Label.at(n, j, xj), +hlk: Re.Label.at(n, k, xk),
  +hc16: {Nat.is_lt(c, Nms.n16()) == True{} : Bool}, +hs: Wp.HiShape(x2, xj, Cd.Ptr.flags(d, u, c)), +elt: {Nat.is_lt(p, 15n) == lt : Bool}) ->
  {Bool.pick(Bool, lt, TestVal(Ma.Op.high{}, x1, x2, 4294967215, Wo.High(xk, U32.or(32, U32.from_nat(1n+p)))), TestVal(Ma.Op.lt{}, x1, x2, 0, 0)) == (Sd.Name.is_eq(j, k) && Nat.is_eq(1n+p, c)) : Bool}:
  match lt elt:
    case True{} elt0:
      Equal.trans(Bool, TestVal(Ma.Op.high{}, x1, x2, 4294967215, Wo.High(xk, U32.or(32, U32.from_nat(1n+p)))),
        U32.is_eq(xj, xk) && U32.is_eq(U32.and(Cd.Ptr.flags(d, u, c), 47), U32.or(32, U32.from_nat(1n+p))), Sd.Name.is_eq(j, k) && Nat.is_eq(1n+p, c),
        shape.cell.high(x2, xj, Cd.Ptr.flags(d, u, c), xk, 1n+p, hs, Wp.lt24.fits25(xk, label.at.lt24(n, k, xk, hlk)), elt0),
        (%Equal.sym(Bool, U32.is_eq(xj, xk), Sd.Name.is_eq(j, k), label.eq(n, j, k, xj, xk, hinj, hlj, hlk)) : {(_ && U32.is_eq(U32.and(Cd.Ptr.flags(d, u, c), 47), U32.or(32, U32.from_nat(1n+p)))) == (Sd.Name.is_eq(j, k) && Nat.is_eq(1n+p, c)) : Bool};
         %Equal.sym(U32, U32.and(Cd.Ptr.flags(d, u, c), 47), U32.or(32, U32.from_nat(c)), ptr.flags.and47(d, u, c, hc16)) : {(Sd.Name.is_eq(j, k) && U32.is_eq(_, U32.or(32, U32.from_nat(1n+p)))) == (Sd.Name.is_eq(j, k) && Nat.is_eq(1n+p, c)) : Bool};
         Equal.cong(Bool, Bool, v => Sd.Name.is_eq(j, k) && v, U32.is_eq(U32.or(32, U32.from_nat(c)), U32.or(32, U32.from_nat(1n+p))), Nat.is_eq(1n+p, c), Equal.trans(Bool, U32.is_eq(U32.or(32, U32.from_nat(c)), U32.or(32, U32.from_nat(1n+p))), Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), Wp.or32.eq(c, 1n+p, hc16, elt0), Q.neq.sym(c, 1n+p)))))
    case False{} elt0:
      %Equal.sym(Bool, Nat.is_eq(1n+p, c), False{}, nat.ge16.ne(p, c, elt0, hc16)) : {TestVal(Ma.Op.lt{}, x1, x2, 0, 0) == (Sd.Name.is_eq(j, k) && _) : Bool}
      Equal.trans(Bool, TestVal(Ma.Op.lt{}, x1, x2, 0, 0), False{}, Sd.Name.is_eq(j, k) && False{}, never.false(x1, x2), Equal.sym(Bool, Sd.Name.is_eq(j, k) && False{}, False{}, K.and.f(Sd.Name.is_eq(j, k))))

def cell.ptr(m: Nat, +n: Re.Nums, +j: Re.Bs(), +k: Re.Bs(), +c: Nat, +d: Bool, +u: Bool,
  +xj: U32, +xk: U32, +x1: U32, +x2: U32, hinj: LabelsInj(n), +hlj: Re.Label.at(n, j, xj), +hlk: Re.Label.at(n, k, xk),
  +hc0: {Nat.is_lt(0n, c) == True{} : Bool}, +hc16: {Nat.is_lt(c, Nms.n16()) == True{} : Bool}, +hs: Wp.HiShape(x2, xj, Cd.Ptr.flags(d, u, c))) ->
  {CellVal(m, xk, x1, x2) == (Sd.Name.is_eq(j, k) && Nat.is_eq(m, c)) : Bool}:
  match m:
    case 0n:
      +ehi : {U32.is_eq(x2, Wo.High(xk, 16)) == False{} : Bool} =
        Equal.trans(Bool, U32.is_eq(x2, Wo.High(xk, 16)), U32.is_eq(xj, xk) && U32.is_eq(Cd.Ptr.flags(d, u, c), 16), False{},
          Wp.shape.eq(x2, xj, Cd.Ptr.flags(d, u, c), xk, 16, hs, Wp.lt24.fits25(xk, label.at.lt24(n, k, xk, hlk)), {==}),
          (%Equal.sym(Bool, U32.is_eq(Cd.Ptr.flags(d, u, c), 16), False{}, ptr.flags.ne16(d, u, c, hc16)) : {(U32.is_eq(xj, xk) && _) == False{} : Bool}; K.and.f(U32.is_eq(xj, xk))))
      %Equal.sym(Bool, Nat.is_eq(0n, c), False{}, K.lt.ne(0n, c, hc0)) : {TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(xk, 16)) == (Sd.Name.is_eq(j, k) && _) : Bool}
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(xk, 16)), False{}, Sd.Name.is_eq(j, k) && False{}, eq.hi.false(x1, x2, 0, Wo.High(xk, 16), ehi), Equal.sym(Bool, Sd.Name.is_eq(j, k) && False{}, False{}, K.and.f(Sd.Name.is_eq(j, k))))
    case 1n++p: cell.ptr.succ(Nat.is_lt(p, 15n), p, n, j, k, c, d, u, xj, xk, x1, x2, hinj, hlj, hlk, hc16, hs, {==})

def cell.no_fields.succ(lt: Bool, +p: Nat, +xj: U32, +f: U32, +xk: U32, +x1: U32, +x2: U32,
  +hs: Wp.HiShape(x2, xj, f), +hf: {U32.and(f, 47) == 0 : U32}, +hxk: {N.fits(Nms.n25(), U32.to_nat(xk)) == True{} : Bool}, +elt: {Nat.is_lt(p, 15n) == lt : Bool}) ->
  {Bool.pick(Bool, lt, TestVal(Ma.Op.high{}, x1, x2, 4294967215, Wo.High(xk, U32.or(32, U32.from_nat(1n+p)))), TestVal(Ma.Op.lt{}, x1, x2, 0, 0)) == False{} : Bool}:
  match lt elt:
    case True{} elt0:
      Equal.trans(Bool, TestVal(Ma.Op.high{}, x1, x2, 4294967215, Wo.High(xk, U32.or(32, U32.from_nat(1n+p)))),
        U32.is_eq(xj, xk) && U32.is_eq(U32.and(f, 47), U32.or(32, U32.from_nat(1n+p))), False{},
        shape.cell.high(x2, xj, f, xk, 1n+p, hs, hxk, elt0),
        (%Equal.sym(U32, U32.and(f, 47), 0, hf) : {(U32.is_eq(xj, xk) && U32.is_eq(_, U32.or(32, U32.from_nat(1n+p)))) == False{} : Bool};
         %Equal.sym(Bool, U32.is_eq(0, U32.or(32, U32.from_nat(1n+p))), False{}, Wp.or32.ne0(1n+p, elt0)) : {(U32.is_eq(xj, xk) && _) == False{} : Bool}; K.and.f(U32.is_eq(xj, xk))))
    case False{} _: never.false(x1, x2)

def cell.ctor(m: Nat, +n: Re.Nums, +j: Re.Bs(), +k: Re.Bs(), +xj: U32, +xk: U32, +x1: U32, +x2: U32,
  hinj: LabelsInj(n), +hlj: Re.Label.at(n, j, xj), +hlk: Re.Label.at(n, k, xk), +ex1: {x1 == 0 : U32}, +hs: Wp.HiShape(x2, xj, 16)) ->
  {CellVal(m, xk, x1, x2) == (Sd.Name.is_eq(j, k) && Nat.is_eq(m, 0n)) : Bool}:
  match m:
    case 0n:
      %Equal.sym(U32, x1, 0, ex1) : {(U32.is_eq(_, 0) && U32.is_eq(x2, Wo.High(xk, 16))) == (Sd.Name.is_eq(j, k) && True{}) : Bool}
      Equal.trans(Bool, U32.is_eq(x2, Wo.High(xk, 16)), Sd.Name.is_eq(j, k), Sd.Name.is_eq(j, k) && True{},
        Equal.trans(Bool, U32.is_eq(x2, Wo.High(xk, 16)), U32.is_eq(xj, xk) && True{}, Sd.Name.is_eq(j, k),
          Wp.shape.eq(x2, xj, 16, xk, 16, hs, Wp.lt24.fits25(xk, label.at.lt24(n, k, xk, hlk)), {==}),
          Equal.trans(Bool, U32.is_eq(xj, xk) && True{}, U32.is_eq(xj, xk), Sd.Name.is_eq(j, k), K.and.t(U32.is_eq(xj, xk)), label.eq(n, j, k, xj, xk, hinj, hlj, hlk))),
        Equal.sym(Bool, Sd.Name.is_eq(j, k) && True{}, Sd.Name.is_eq(j, k), K.and.t(Sd.Name.is_eq(j, k))))
    case 1n++p: Equal.trans(Bool, CellVal(1n+p, xk, x1, x2), False{}, Sd.Name.is_eq(j, k) && False{},
      cell.no_fields.succ(Nat.is_lt(p, 15n), p, xj, 16, xk, x1, x2, hs, {==}, Wp.lt24.fits25(xk, label.at.lt24(n, k, xk, hlk)), {==}),
      Equal.sym(Bool, Sd.Name.is_eq(j, k) && False{}, False{}, K.and.f(Sd.Name.is_eq(j, k))))

def cell.odd(m: Nat, +xj: U32, +xk: U32, +x1: U32, +x2: U32, +hs: Wp.HiShape(x2, xj, 0), +hxk: {N.fits(Nms.n25(), U32.to_nat(xk)) == True{} : Bool}) ->
  {CellVal(m, xk, x1, x2) == False{} : Bool}:
  match m:
    case 0n: eq.hi.false(x1, x2, 0, Wo.High(xk, 16), Equal.trans(Bool, U32.is_eq(x2, Wo.High(xk, 16)), U32.is_eq(xj, xk) && False{}, False{}, Wp.shape.eq(x2, xj, 0, xk, 16, hs, hxk, {==}), K.and.f(U32.is_eq(xj, xk))))
    case 1n++p: cell.no_fields.succ(Nat.is_lt(p, 15n), p, xj, 0, xk, x1, x2, hs, {==}, hxk, {==})

def exact.special.eq(c: Bool, +target: Re.Bs(), +k: Re.Bs(), +cnt: Nat, +m: Nat,
  +ecnt: {Cd.Special.count(Nt.Special.of(target)) == cnt : Nat}, +e: {Sd.Name.is_eq(target, k) == c : Bool}) ->
  {(Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && c) == (c && Nat.is_eq(m, cnt)) : Bool}:
  match c e:
    case False{} _: K.and.f(Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m))
    case True{} e0:
      %Nmp.name.eq(target, k, e0) : {(Nat.is_eq(Cd.Special.count(Nt.Special.of(_)), m) && True{}) == Nat.is_eq(m, cnt) : Bool}
      %Equal.sym(Nat, Cd.Special.count(Nt.Special.of(target)), cnt, ecnt) : {(Nat.is_eq(_, m) && True{}) == Nat.is_eq(m, cnt) : Bool}
      Equal.trans(Bool, Nat.is_eq(cnt, m) && True{}, Nat.is_eq(cnt, m), Nat.is_eq(m, cnt), K.and.t(Nat.is_eq(cnt, m)), Q.neq.sym(cnt, m))

def exact.combine.other(+c: Bool, +sp: Bool, +cell: Bool, +esp: {sp == False{} : Bool}) -> {((c && sp) || cell) == cell : Bool}:
  %Equal.sym(Bool, sp, False{}, esp) : {((c && _) || cell) == cell : Bool}
  %Equal.sym(Bool, c && False{}, False{}, K.and.f(c)) : {(_ || cell) == cell : Bool}
  {==}

def exact.special.arm(+target: Re.Bs(), +cnt: Nat, +k: Re.Bs(), +m: Nat, +xk: U32, +n: Re.Nums, +x1: U32, +x2: U32, +b: Bool,
  +wk: U32, +hlk: Re.Label.at(n, k, xk), +ecnt: {Cd.Special.count(Nt.Special.of(target)) == cnt : Nat},
  +hs: Wp.HiShape(x2, wk, 16), +hneq: {U32.is_eq(wk, xk) == False{} : Bool},
  +esp: {SpecialVal(Nt.Special.of(k), x1, x2) == Sd.Name.is_eq(target, k) : Bool},
  hr: {Some{Sd.Name.is_eq(target, k) && Nat.is_eq(m, cnt)} == Some{b} : Maybe<&2, Bool>}) ->
  {((Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2)) == b : Bool}:
  %Equal.sym(Bool, SpecialVal(Nt.Special.of(k), x1, x2), Sd.Name.is_eq(target, k), esp) : {((Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && _) || CellVal(m, xk, x1, x2)) == b : Bool}
  %Equal.sym(Bool, CellVal(m, xk, x1, x2), False{}, cell.false.ne_kind(m, xk, x1, x2, wk, 16, hs, Wp.lt24.fits25(xk, label.at.lt24(n, k, xk, hlk)), hneq)) : {((Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && Sd.Name.is_eq(target, k)) || _) == b : Bool}
  Equal.trans(Bool, (Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && Sd.Name.is_eq(target, k)) || False{}, Sd.Name.is_eq(target, k) && Nat.is_eq(m, cnt), b,
    Equal.trans(Bool, (Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && Sd.Name.is_eq(target, k)) || False{}, Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && Sd.Name.is_eq(target, k), Sd.Name.is_eq(target, k) && Nat.is_eq(m, cnt),
      K.or.f(Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && Sd.Name.is_eq(target, k)), exact.special.eq(Sd.Name.is_eq(target, k), target, k, cnt, m, ecnt, {==})),
    K.some.inj(Bool, Sd.Name.is_eq(target, k) && Nat.is_eq(m, cnt), b, hr))

def exact.other.arm(+k: Re.Bs(), +m: Nat, +xk: U32, +n: Re.Nums, +x1: U32, +x2: U32, +b: Bool,
  +wk: U32, +wf: U32, +hlk: Re.Label.at(n, k, xk), +hs: Wp.HiShape(x2, wk, wf),
  +hneq: {U32.is_eq(wk, xk) == False{} : Bool}, +esp: {SpecialVal(Nt.Special.of(k), x1, x2) == False{} : Bool},
  hr: {Some{False{}} == Some{b} : Maybe<&2, Bool>}) ->
  {((Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2)) == b : Bool}:
  Equal.trans(Bool, (Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2), CellVal(m, xk, x1, x2), b,
    exact.combine.other(Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m), SpecialVal(Nt.Special.of(k), x1, x2), CellVal(m, xk, x1, x2), esp),
    Equal.trans(Bool, CellVal(m, xk, x1, x2), False{}, b, cell.false.ne_kind(m, xk, x1, x2, wk, wf, hs, Wp.lt24.fits25(xk, label.at.lt24(n, k, xk, hlk)), hneq), K.some.inj(Bool, False{}, b, hr)))

def sound.exact.go(+k: Re.Bs(), +m: Nat, +xk: U32, +n: Re.Nums, +x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  hinj: LabelsInj(n), +hlk: Re.Label.at(n, k, xk), +cl: WdClass<n, x, x1, x2>,
  hrun: {Nt.Test.run(Nt.Test.exact{k, m}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {((Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2)) == b : Bool}:
  match cl:
    case WdClass.small{+wk, +wf, +sh, +h16, +hsort, +hlab, _, _, _, _, _, _, _, +hno, _}:
      +hr1 : {Nt.Test.calc(Nt.Test.exact{k, m}, x, y) == Some{b} : Maybe<&2, Bool>} = (%hsort : {Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.exact{k, m}, _), Nt.Test.calc(Nt.Test.exact{k, m}, x, y)) == Some{b} : Maybe<&2, Bool>}; hrun)
      +hr2 : {Some{Nt.Label.is(Nt.Wd.label(x), k) && Nat.is_eq(m, Nt.Wd.count(x))} == Some{b} : Maybe<&2, Bool>} = (%calc.exact.not_odd(k, m, x, y, hno) : {_ == Some{b} : Maybe<&2, Bool>}; hr1)
      exact.other.arm(k, m, xk, n, x1, x2, b, wk, wf, hlk, sh, Q.lt.ne(wk, xk, Q.lt.trans(wk, 63, xk, Q.lt.trans(wk, 16, 63, h16, {==}), label.at.gt63(n, k, xk, hlk))),
        special.false.lt16(Nt.Special.of(k), x1, x2, wk, wf, sh, h16), (%hlab : {Some{Nt.Label.is(_, k) && Nat.is_eq(m, Nt.Wd.count(x))} == Some{b} : Maybe<&2, Bool>}; hr2))
    case WdClass.odd{+j, +ew, +hw0}:
      +sh = whole.odd.shape(n, j, x1, x2, hw0)
      +esp = special.false.ge64(Nt.Special.of(k), x1, x2, O.Right(x2, 7n), 0, sh, label.ge64(O.Right(x2, 7n), label.at.gt63(n, j, O.Right(x2, 7n), whole.odd.label(n, j, x1, x2, hw0))))
      Equal.trans(Bool, (Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2), CellVal(m, xk, x1, x2), b,
        exact.combine.other(Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m), SpecialVal(Nt.Special.of(k), x1, x2), CellVal(m, xk, x1, x2), esp),
        Equal.trans(Bool, CellVal(m, xk, x1, x2), False{}, b, cell.odd(m, O.Right(x2, 7n), xk, x1, x2, sh, Wp.lt24.fits25(xk, label.at.lt24(n, k, xk, hlk))), K.some.inj(Bool, False{}, b, (%ew : {Nt.Test.run(Nt.Test.exact{k, m}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))))
    case WdClass.ptr_ctor{+j, +c, +d, +a, +u, +ew, +hw0}:
      +hl = whole.ptr.ctor.label(n, j, c, d, a, u, x1, x2, hw0)
      +sh = whole.ptr.ctor.shape(n, j, c, d, a, u, x1, x2, hw0)
      +esp = special.false.ge64(Nt.Special.of(k), x1, x2, O.Right(x2, 7n), Cd.Ptr.flags(d, u, c), sh, label.ge64(O.Right(x2, 7n), label.at.gt63(n, j, O.Right(x2, 7n), hl)))
      Equal.trans(Bool, (Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2), CellVal(m, xk, x1, x2), b,
        exact.combine.other(Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m), SpecialVal(Nt.Special.of(k), x1, x2), CellVal(m, xk, x1, x2), esp),
        Equal.trans(Bool, CellVal(m, xk, x1, x2), Sd.Name.is_eq(j, k) && Nat.is_eq(m, c), b, cell.ptr(m, n, j, k, c, d, u, O.Right(x2, 7n), xk, x1, x2, hinj, hl, hlk, whole.ptr.ctor.gt0(n, j, c, d, a, u, x1, x2, hw0), whole.ptr.ctor.lt16(n, j, c, d, a, u, x1, x2, hw0), sh), K.some.inj(Bool, Sd.Name.is_eq(j, k) && Nat.is_eq(m, c), b, (%ew : {Nt.Test.run(Nt.Test.exact{k, m}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))))
    case WdClass.ctor{+j, +ew, +hw0}:
      +hl = whole.ctor.label(n, j, x1, x2, hw0)
      +sh = whole.ctor.shape(n, j, x1, x2, hw0)
      +esp = special.false.ge64(Nt.Special.of(k), x1, x2, O.Right(x2, 7n), 16, sh, label.ge64(O.Right(x2, 7n), label.at.gt63(n, j, O.Right(x2, 7n), hl)))
      Equal.trans(Bool, (Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2), CellVal(m, xk, x1, x2), b,
        exact.combine.other(Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m), SpecialVal(Nt.Special.of(k), x1, x2), CellVal(m, xk, x1, x2), esp),
        Equal.trans(Bool, CellVal(m, xk, x1, x2), Sd.Name.is_eq(j, k) && Nat.is_eq(m, 0n), b, cell.ctor(m, n, j, k, O.Right(x2, 7n), xk, x1, x2, hinj, hl, hlk, whole.lo.eq(n, Nt.Wd.ctor{j}, x1, x2, 0, hw0, {==}), sh), K.some.inj(Bool, Sd.Name.is_eq(j, k) && Nat.is_eq(m, 0n), b, (%ew : {Nt.Test.run(Nt.Test.exact{k, m}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))))
    case WdClass.nat{0n, +ew, +hw0}:
      exact.special.arm(Nt.Name.zero(), 0n, k, m, xk, n, x1, x2, b, 16, hlk, {==}, whole.const.shape(n, Nt.Wd.nat{0n}, x1, x2, 16, 16, hw0, {==}, {==}, {==}), Q.lt.ne(16, xk, Q.lt.trans(16, 63, xk, {==}, label.at.gt63(n, k, xk, hlk))),
        special.nat.zero(Nt.Special.of(k), k, Wp.special.of.is(k), x1, x2, whole.lo.eq(n, Nt.Wd.nat{0n}, x1, x2, 0, hw0, {==}), whole.hi.eq(n, Nt.Wd.nat{0n}, x1, x2, Wo.High(16, 16), hw0, {==})), (%ew : {Nt.Test.run(Nt.Test.exact{k, m}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.nat{1n++q, +ew, +hw0}:
      +hm = Equal.trans(Bool, N.fits(Nms.n32(), 1n+q), Nt.Nat.fits(1n+q), True{}, Equal.sym(Bool, Nt.Nat.fits(1n+q), N.fits(Nms.n32(), 1n+q), Wp.nat.fits.eq(1n+q)), Wp.fit.ok(Nt.Nat.fits(1n+q), Nt.Wd.nat{1n+q}, whole.fit(n, Nt.Wd.nat{1n+q}, x1, x2, hw0)))
      exact.special.arm(Nt.Name.succ(), 1n, k, m, xk, n, x1, x2, b, 16, hlk, {==}, whole.const.shape(n, Nt.Wd.nat{1n+q}, x1, x2, 16, 16, hw0, {==}, {==}, {==}), Q.lt.ne(16, xk, Q.lt.trans(16, 63, xk, {==}, label.at.gt63(n, k, xk, hlk))),
        special.nat.succ(Nt.Special.of(k), k, Wp.special.of.is(k), q, hm, x1, x2, whole.lo.eq(n, Nt.Wd.nat{1n+q}, x1, x2, U32.from_nat(1n+q), hw0, {==}), whole.hi.eq(n, Nt.Wd.nat{1n+q}, x1, x2, Wo.High(16, 16), hw0, {==})), (%ew : {Nt.Test.run(Nt.Test.exact{k, m}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.word{0n, +w0, +ew, +hw0}:
      exact.special.arm(Pg.Program.name.wnil(), 0n, k, m, xk, n, x1, x2, b, 18, hlk, {==}, whole.word.shape(n, 0n, w0, x1, x2, hw0), Q.lt.ne(18, xk, Q.lt.trans(18, 63, xk, {==}, label.at.gt63(n, k, xk, hlk))),
        special.word.wnil(Nt.Special.of(k), k, Wp.special.of.is(k), x1, x2, whole.hi.eq(n, Nt.Wd.word{0n, w0}, x1, x2, Wo.High(18, 16), hw0, {==})), (%ew : {Nt.Test.run(Nt.Test.exact{k, m}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.word{1n++q, +w0, +ew, +hw0}:
      +wk = Wo.Kind.word(1n+q)
      +sh = whole.word.shape(n, 1n+q, w0, x1, x2, hw0)
      +hp = whole.word.le(n, 1n+q, w0, x1, x2, hw0)
      exact.special.arm(Pg.Program.name.wcon(), 2n, k, m, xk, n, x1, x2, b, wk, hlk, {==}, sh, Q.lt.ne(wk, xk, Q.lt.le.trans(wk, 64, xk, Wp.word.kind.lt64(1n+q, hp), label.ge64(xk, label.at.gt63(n, k, xk, hlk)))),
        special.word.wcon(Nt.Special.of(k), k, Wp.special.of.is(k), q, hp, x1, x2, sh), (%ew : {Nt.Test.run(Nt.Test.exact{k, m}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.u32{+w0, +ew, +hw0}:
      exact.special.arm(Nt.Name.u32(), 1n, k, m, xk, n, x1, x2, b, 17, hlk, {==}, whole.const.shape(n, Nt.Wd.u32{w0}, x1, x2, 17, 16, hw0, {==}, {==}, {==}), Q.lt.ne(17, xk, Q.lt.trans(17, 63, xk, {==}, label.at.gt63(n, k, xk, hlk))),
        special.u32(Nt.Special.of(k), k, Wp.special.of.is(k), x1, x2, whole.hi.eq(n, Nt.Wd.u32{w0}, x1, x2, Wo.High(17, 16), hw0, {==})), (%ew : {Nt.Test.run(Nt.Test.exact{k, m}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.arr{+a, +s0, +k0, +u, +ew, +hw0}:
      +ak = U32.or(16777216, U32.from_nat(Nt.Flat.code(s0, k0)))
      +sh = whole.arr.shape(n, a, s0, k0, u, x1, x2, hw0)
      +hge = Wp.arr.kind.ge24(U32.from_nat(Nt.Flat.code(s0, k0)), whole.arr.lt24(n, a, s0, k0, u, x1, x2, hw0))
      exact.other.arm(k, m, xk, n, x1, x2, b, ak, Bool.pick(U32, u, 80, 16), hlk, sh,
        Q.eq.sym(xk, ak, False{}, Q.lt.ne(xk, ak, Q.lt.le.trans(xk, 16777216, ak, label.at.lt24(n, k, xk, hlk), hge))),
        special.false.ge64(Nt.Special.of(k), x1, x2, ak, Bool.pick(U32, u, 80, 16), sh, Wp.u32.le.trans(64, 16777216, ak, {==}, hge)),
        (%ew : {Nt.Test.run(Nt.Test.exact{k, m}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.none{+ew, _}: K.none.some(Bool, {((Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2)) == b : Bool}, b, (%ew : {Nt.Test.run(Nt.Test.exact{k, m}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.hdr{+j, +f, +ew, _}: K.none.some(Bool, {((Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2)) == b : Bool}, b, (%ew : {Nt.Test.run(Nt.Test.exact{k, m}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.fwd{+a, +ew, _}: K.none.some(Bool, {((Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2)) == b : Bool}, b, (%ew : {Nt.Test.run(Nt.Test.exact{k, m}, _, y) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.other{+hsort, _, _, _, _}: K.none.some(Bool, {((Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2)) == b : Bool}, b, (%hsort : {Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.exact{k, m}, _), Nt.Test.calc(Nt.Test.exact{k, m}, x, y)) == Some{b} : Maybe<&2, Bool>}; hrun))
    case WdClass.raw{+hsort, _, _}: K.none.some(Bool, {((Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2)) == b : Bool}, b, (%hsort : {Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.exact{k, m}, _), Nt.Test.calc(Nt.Test.exact{k, m}, x, y)) == Some{b} : Maybe<&2, Bool>}; hrun))

def sound.exact(+k: Re.Bs(), +m: Nat, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x: Nt.Wd, +y: Nt.Wd,
  +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  hinj: LabelsInj(n), +hl: Re.Label(n, k), +hr: RefOk(n, rx, ry, x1, x2, y1, y2),
  hx: Re.Is(n, x, x1, x2), +hrun: {Nt.Test.run(Nt.Test.exact{k, m}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {StepsResult(n, rx, x1, x2, y1, y2, Cd.Test.steps(Nt.Test.exact{k, m}, rx, ry)) == b : Bool}:
  (+xk, +hlk) = hl
  Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, Cd.Exact.is(Nt.Special.of(k), m, k, rx)),
    (Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2), b,
    steps.exact.pick(Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m), Nt.Special.of(k), m, k, xk, n, rx, ry, x1, x2, y1, y2, hlk, hr),
    sound.exact.go(k, m, xk, n, x, y, x1, x2, b, hinj, hlk, whole.classify(n, x, x1, x2, is.to.whole(n, x, x1, x2, Nt.Test.exact{k, m}, y, b, hx, hrun)), hrun))

# Master theorem: Code.Test.steps is sound wrt Native.Test.run for all 27 Nt.Test constructors
# --------------------------------------------------------------------------------------------

def quan.is_pair(q: Bk.Quan, +b: Bool, hr: {Some{True{}} == Some{b} : Maybe<&2, Bool>}) -> {U32.is_lt(U32.sub(Wo.Kind.pair(q), 6), 3) == b : Bool}:
  match q:
    case Bk.Quan.Q0{}: K.some.inj(Bool, True{}, b, hr)
    case Bk.Quan.Q1{}: K.some.inj(Bool, True{}, b, hr)
    case Bk.Quan.Q2{}: K.some.inj(Bool, True{}, b, hr)

def quan.live(q: Bk.Quan, +d: Bool, +a: Nat, +u: Bool, +y: Nt.Wd, +b: Bool,
  hr: {Nt.Test.run(Nt.Test.live{}, Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, u}, y) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_lt(U32.sub(Wo.Kind.pair(q), 7), 2) == b : Bool}:
  match q hr:
    case Bk.Quan.Q0{} h0: K.some.inj(Bool, False{}, b, h0)
    case Bk.Quan.Q1{} h0: K.some.inj(Bool, True{}, b, h0)
    case Bk.Quan.Q2{} h0: K.some.inj(Bool, True{}, b, h0)

def test.sound.rel(r: Nt.Rel, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x: Nt.Wd, +y: Nt.Wd,
  +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  +hr: RefOk(n, rx, ry, x1, x2, y1, y2), hx: Re.Is(n, x, x1, x2), hy: Re.Is(n, y, y1, y2),
  hrun: {Nt.Test.run(Nt.Test.rel{r}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {StepsResult(n, rx, x1, x2, y1, y2, Cd.Rel.steps(r, rx, ry)) == b : Bool}:
  match r hrun:
    case Nt.Rel.eq{} hrun0: Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.eq{}, rx, ry}]), TestVal(Ma.Op.eq{}, x1, x2, y1, y2), b, step1.xy(Ma.Op.eq{}, n, rx, ry, x1, x2, y1, y2, hr), sound.rel.cmp(False{}, n, x, y, x1, x2, y1, y2, b, hx, hy, hrun0))
    case Nt.Rel.lt{} hrun0: Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.lt{}, rx, ry}]), TestVal(Ma.Op.lt{}, x1, x2, y1, y2), b, step1.xy(Ma.Op.lt{}, n, rx, ry, x1, x2, y1, y2, hr), sound.rel.cmp(True{}, n, x, y, x1, x2, y1, y2, b, hx, hy, hrun0))
    case Nt.Rel.bit{} hrun0: Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.low{}, rx, Cd.Const(1, 1)}]), TestVal(Ma.Op.low{}, x1, x2, 1, 1), b, step1.xkk(Ma.Op.low{}, n, rx, ry, x1, x2, y1, y2, 1, 1, hr), sound.rel.bit(n, x, y, x1, x2, b, hx, hrun0))

def test.sound(o: Nt.Test, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x: Nt.Wd, +y: Nt.Wd,
  +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  hinj: LabelsInj(n), +hbool: BoolsOk(n), ht: TestOk(n, o), +hr: RefOk(n, rx, ry, x1, x2, y1, y2),
  hx: Re.Is(n, x, x1, x2), hy: Re.Is(n, y, y1, y2),
  hrun: {Nt.Test.run(o, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {StepsResult(n, rx, x1, x2, y1, y2, Cd.Test.steps(o, rx, ry)) == b : Bool}:
  match o ht hrun:
    case Nt.Test.eq{} _ hrun0: Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.eq{}, rx, ry}]), TestVal(Ma.Op.eq{}, x1, x2, y1, y2), b, step1.xy(Ma.Op.eq{}, n, rx, ry, x1, x2, y1, y2, hr), sound.cmp(False{}, n, x, y, x1, x2, y1, y2, b, hx, hy, hrun0))
    case Nt.Test.lt{} _ hrun0: Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.lt{}, rx, ry}]), TestVal(Ma.Op.lt{}, x1, x2, y1, y2), b, step1.xy(Ma.Op.lt{}, n, rx, ry, x1, x2, y1, y2, hr), sound.cmp(True{}, n, x, y, x1, x2, y1, y2, b, hx, hy, hrun0))
    case Nt.Test.is_ctor{} _ +hrun0: Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.kind{}, rx, Cd.Kinds(16, 33554416)}]), TestVal(Ma.Op.kind{}, x1, x2, 16, 33554416), b, step1.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, 16, 33554416, hr), sound.is_ctor.go(n, x, y, x1, x2, b, whole.classify(n, x, x1, x2, is.to.whole(n, x, x1, x2, Nt.Test.is_ctor{}, y, b, hx, hrun0)), hrun0))
    case Nt.Test.ctor{+k} hl0 hrun0: sound.ctor(k, n, rx, ry, x, y, x1, x2, y1, y2, b, hinj, hl0, hr, hx, hrun0)
    case Nt.Test.count{+k, +m} _ hrun0: sound.count(k, m, n, rx, ry, x, y, x1, x2, y1, y2, b, hr, hx, hrun0)
    case Nt.Test.exact{+k, +m} hl0 hrun0: sound.exact(k, m, n, rx, ry, x, y, x1, x2, y1, y2, b, hinj, hl0, hr, hx, hrun0)
    case Nt.Test.is_pair{} _ hrun0: Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.kind{}, rx, Cd.Kinds(6, 3)}]), TestVal(Ma.Op.kind{}, x1, x2, 6, 3), b, step1.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, 6, 3, hr),
      sound.below18.ptr(Nt.Test.is_pair{}, 6, 3, 9, n, x, y, x1, x2, b, {==}, {==}, {==}, hx, hrun0, {==}, _ => _ => _ => {==}, +q => _ => _ => _ => hr0 => quan.is_pair(q, b, hr0)))
    case Nt.Test.pair{+q} _ hrun0: Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, Cd.Kind.is(Wo.Kind.pair(q), rx)), TestVal(Ma.Op.kind{}, x1, x2, Wo.Kind.pair(q), 1), b, step1.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, Wo.Kind.pair(q), 1, hr), sound.pair.q(q, n, x, y, x1, x2, b, hx, hrun0))
    case Nt.Test.live{} _ hrun0: Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.kind{}, rx, Cd.Kinds(7, 2)}]), TestVal(Ma.Op.kind{}, x1, x2, 7, 2), b, step1.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, 7, 2, hr),
      sound.below18.ptr(Nt.Test.live{}, 7, 2, 9, n, x, y, x1, x2, b, {==}, {==}, {==}, hx, hrun0, {==}, _ => _ => _ => {==}, +q => +d => +a => +u => hr0 => quan.live(q, d, a, u, y, b, hr0)))
    case Nt.Test.fun{} _ hrun0: Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, Cd.Kind.is(10, rx)), TestVal(Ma.Op.kind{}, x1, x2, 10, 1), b, step1.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, 10, 1, hr),
      sound.below18.ptr(Nt.Test.fun{}, 10, 1, 11, n, x, y, x1, x2, b, {==}, {==}, {==}, hx, hrun0, {==}, _ => _ => _ => {==}, +q => _ => _ => _ => hr0 => quan.eq.f(q, 10, 1, b, {==}, {==}, {==}, hr0)))
    case Nt.Test.exp{} _ hrun0: Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, Cd.Kind.is(11, rx)), TestVal(Ma.Op.kind{}, x1, x2, 11, 1), b, step1.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, 11, 1, hr),
      sound.below18.ptr(Nt.Test.exp{}, 11, 1, 12, n, x, y, x1, x2, b, {==}, {==}, {==}, hx, hrun0, {==}, _ => _ => _ => {==}, +q => _ => _ => _ => hr0 => quan.eq.f(q, 11, 1, b, {==}, {==}, {==}, hr0)))
    case Nt.Test.is_lab{} _ hrun0: Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, Cd.Kind.is(5, rx)), TestVal(Ma.Op.kind{}, x1, x2, 5, 1), b, step1.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, 5, 1, hr),
      sound.below18.ptr(Nt.Test.is_lab{}, 5, 1, 6, n, x, y, x1, x2, b, {==}, {==}, {==}, hx, hrun0, {==}, _ => _ => _ => {==}, +q => _ => _ => _ => hr0 => quan.eq.f(q, 5, 1, b, {==}, {==}, {==}, hr0)))
    case Nt.Test.lab{+k} hl0 hrun0: Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.eq{}, rx, Cd.Wd.ref(Nt.Wd.lab{k})}]), TestVal(Ma.Op.eq{}, x1, x2, Re.Number(n, Cd.Word32.label{k}), Wo.High(5, 16)), b, step1.xwk(Ma.Op.eq{}, n, rx, ry, x1, x2, y1, y2, Cd.Word32.label{k}, Wo.High(5, 16), hr), sound.lab(n, k, x, y, x1, x2, b, hinj, hl0, hx, hrun0))
    case Nt.Test.same{} _ hrun0: Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.eq{}, rx, ry}]), TestVal(Ma.Op.eq{}, x1, x2, y1, y2), b, step1.xy(Ma.Op.eq{}, n, rx, ry, x1, x2, y1, y2, hr), sound.same(n, x, y, x1, x2, y1, y2, b, hinj, hx, hy, hrun0))
    case Nt.Test.rfl{} _ hrun0: Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.eq{}, rx, Cd.Wd.ref(Nt.Wd.rfl{})}]), TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(2, 16)), b, step1.xkk(Ma.Op.eq{}, n, rx, ry, x1, x2, y1, y2, 0, Wo.High(2, 16), hr), sound.rfl(n, x, y, x1, x2, b, hx, hrun0))
    case Nt.Test.nil{} _ hrun0: Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.eq{}, rx, Cd.Wd.ref(Nt.Wd.nil{})}]), TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(4, 0)), b, step1.xkk(Ma.Op.eq{}, n, rx, ry, x1, x2, y1, y2, 0, Wo.High(4, 0), hr), sound.nil(n, x, y, x1, x2, b, hx, hrun0))
    case Nt.Test.con{} _ hrun0: Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, Cd.Kind.is(9, rx)), TestVal(Ma.Op.kind{}, x1, x2, 9, 1), b, step1.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, 9, 1, hr),
      sound.below18.ptr(Nt.Test.con{}, 9, 1, 10, n, x, y, x1, x2, b, {==}, {==}, {==}, hx, hrun0, {==}, _ => _ => _ => {==}, +q => _ => _ => _ => hr0 => quan.eq.f(q, 9, 1, b, {==}, {==}, {==}, hr0)))
    case Nt.Test.none{} _ +hrun0: Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.eq{}, rx, Cd.None64()}]), TestVal(Ma.Op.eq{}, x1, x2, 4294967295, 4294967295), b, step1.xkk(Ma.Op.eq{}, n, rx, ry, x1, x2, y1, y2, 4294967295, 4294967295, hr), sound.none.go(n, x, y, x1, x2, b, whole.classify(n, x, x1, x2, is.to.whole(n, x, x1, x2, Nt.Test.none{}, y, b, hx, hrun0)), hrun0))
    case Nt.Test.small{} _ hrun0: Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.near{}, rx, Cd.Const(0, Wo.High(16, 16))}]), TestVal(Ma.Op.near{}, x1, x2, 0, Wo.High(16, 16)), b, step1.xkk(Ma.Op.near{}, n, rx, ry, x1, x2, y1, y2, 0, Wo.High(16, 16), hr), sound.small(n, x, y, x1, x2, b, hx, hrun0))
    case Nt.Test.bits{} _ hrun0:
      +e1 = val.xkk(Ma.Op.high{}, n, rx, ry, x1, x2, y1, y2, 4294967167, Wo.Word.false(), hr)
      +e2 = Equal.trans(Bool, TestVal(Ma.Op.kind{}, Ref.lo(n, rx, x1, y1, ry), Ref.hi(n, rx, x2, y2, ry), Re.Number(n, Cd.Word32.k{18}), Re.Number(n, Cd.Word32.k{32})) && True{},
        TestVal(Ma.Op.kind{}, Ref.lo(n, rx, x1, y1, ry), Ref.hi(n, rx, x2, y2, ry), Re.Number(n, Cd.Word32.k{18}), Re.Number(n, Cd.Word32.k{32})), TestVal(Ma.Op.kind{}, y1, y2, 18, 32),
        K.and.t(TestVal(Ma.Op.kind{}, Ref.lo(n, rx, x1, y1, ry), Ref.hi(n, rx, x2, y2, ry), Re.Number(n, Cd.Word32.k{18}), Re.Number(n, Cd.Word32.k{32}))), val.ykk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, 18, 32, hr))
      %Equal.sym(Bool, TestVal(Ma.Op.high{}, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Re.Number(n, Cd.Word32.k{4294967167}), Re.Number(n, Cd.Word32.k{Wo.Word.false()})), TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false()), e1) :
        {(_ && (TestVal(Ma.Op.kind{}, Ref.lo(n, rx, x1, y1, ry), Ref.hi(n, rx, x2, y2, ry), Re.Number(n, Cd.Word32.k{18}), Re.Number(n, Cd.Word32.k{32})) && True{})) == b : Bool}
      %Equal.sym(Bool, TestVal(Ma.Op.kind{}, Ref.lo(n, rx, x1, y1, ry), Ref.hi(n, rx, x2, y2, ry), Re.Number(n, Cd.Word32.k{18}), Re.Number(n, Cd.Word32.k{32})) && True{}, TestVal(Ma.Op.kind{}, y1, y2, 18, 32), e2) :
        {(TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false()) && _) == b : Bool}
      sound.bits(n, x, y, x1, x2, y1, y2, b, hinj, hbool, hx, hy, hrun0)
    case Nt.Test.num{+t} ht0 hrun0: Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, Cd.Kind.is(Wo.Num.kind(t), rx)), TestVal(Ma.Op.kind{}, x1, x2, Wo.Num.kind(t), 1), b, step1.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, Wo.Num.kind(t), 1, hr), sound.num(n, t, x, y, x1, x2, b, ht0, hx, hrun0))
    case Nt.Test.rel{r} _ hrun0: test.sound.rel(r, n, rx, ry, x, y, x1, x2, y1, y2, b, hr, hx, hy, hrun0)
    case Nt.Test.ptr{} _ hrun0: Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.high{}, rx, Cd.Const(32, 32)}]), TestVal(Ma.Op.high{}, x1, x2, 32, 32), b, step1.xkk(Ma.Op.high{}, n, rx, ry, x1, x2, y1, y2, 32, 32, hr), sound.flag(FlagOp.ptr{}, n, x, y, x1, x2, b, hx, hrun0))
    case Nt.Test.data{} _ hrun0: Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.high{}, rx, Cd.Const(16, 16)}]), TestVal(Ma.Op.high{}, x1, x2, 16, 16), b, step1.xkk(Ma.Op.high{}, n, rx, ry, x1, x2, y1, y2, 16, 16, hr), sound.flag(FlagOp.data{}, n, x, y, x1, x2, b, hx, hrun0))
    case Nt.Test.fwd{} _ hrun0: Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, Cd.Kind.is(13, rx)), TestVal(Ma.Op.kind{}, x1, x2, 13, 1), b, step1.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, 13, 1, hr), sound.fwd(n, x, y, x1, x2, b, hx, hrun0))
    case Nt.Test.arr{} _ +hrun0: Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.high{}, rx, Cd.Const(2147483648, 2147483648)}]), TestVal(Ma.Op.high{}, x1, x2, 2147483648, 2147483648), b, step1.xkk(Ma.Op.high{}, n, rx, ry, x1, x2, y1, y2, 2147483648, 2147483648, hr), sound.arr.go(n, x, y, x1, x2, b, whole.classify(n, x, x1, x2, is.to.whole(n, x, x1, x2, Nt.Test.arr{}, y, b, hx, hrun0)), hrun0))
    case Nt.Test.unique{} _ hrun0: Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.high{}, rx, Cd.Const(64, 64)}]), TestVal(Ma.Op.high{}, x1, x2, 64, 64), b, step1.xkk(Ma.Op.high{}, n, rx, ry, x1, x2, y1, y2, 64, 64, hr), sound.flag(FlagOp.unique{}, n, x, y, x1, x2, b, hx, hrun0))
