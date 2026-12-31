# Select: the same code
# =====================
#
# code, block: the tests that Select does on the code of an array function say yes for the same
# code only.

import Base
import ../../../Shared/shared.bend as Sd
import ../../Names/proof.bend as Np
import ../../Native/impl.bend as Nt
import ../../Native/proofs/view.bend as Nv
import ../../Flow/impl.bend as Fl
import ../../../Shared/proofs/kit.bend as K
import ../../Flow/proofs/view.bend as Vf
import ../impl.bend as Sl
import ../../../Shared/proofs/u32.bend as U32
import ../../Native/proofs/same.bend as Sam
import ../../../Shared/proofs/nums.bend as Nu

def nat(a: Nat, b: Nat, h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  K.eq.nat(a, b, h)

def Name() -> Data:
  List<&2, Word(8n)>

def val.same.nat(+n1: Nat, v2: Fl.Val, h1: {Sl.Atom.same(Fl.Atom.imm{Fl.Val.nat{n1}}, Fl.Atom.imm{v2}) == True{} : Bool}) -> {Fl.Atom.imm{Fl.Val.nat{n1}} == Fl.Atom.imm{v2} : Fl.Atom}:
  Vf.val.at(5n, v2, w => Sl.Atom.same(Fl.Atom.imm{Fl.Val.nat{n1}}, Fl.Atom.imm{w}), w => {Fl.Atom.imm{Fl.Val.nat{n1}} == Fl.Atom.imm{w} : Fl.Atom}, h1, {==},
    n2 => h0 => (%K.eq.nat(n1, n2, h0) : {Fl.Atom.imm{Fl.Val.nat{n1}} == Fl.Atom.imm{Fl.Val.nat{_}} : Fl.Atom}; {==}))

def val.same.u32(+x1: U32, v2: Fl.Val, h1: {Sl.Atom.same(Fl.Atom.imm{Fl.Val.u32{x1}}, Fl.Atom.imm{v2}) == True{} : Bool}) -> {Fl.Atom.imm{Fl.Val.u32{x1}} == Fl.Atom.imm{v2} : Fl.Atom}:
  Vf.val.at(6n, v2, w => Sl.Atom.same(Fl.Atom.imm{Fl.Val.u32{x1}}, Fl.Atom.imm{w}), w => {Fl.Atom.imm{Fl.Val.u32{x1}} == Fl.Atom.imm{w} : Fl.Atom}, h1, {==},
    x2 => h0 => (%U32.u32.eq(x1, x2, h0) : {Fl.Atom.imm{Fl.Val.u32{x1}} == Fl.Atom.imm{Fl.Val.u32{_}} : Fl.Atom}; {==}))

def val.same.ctor(+k1: Name(), vs1: Fl.Val, +v2: Fl.Val, h1: {Sl.Atom.same(Fl.Atom.imm{Fl.Val.ctor{k1, vs1}}, Fl.Atom.imm{v2}) == True{} : Bool}) -> {Fl.Atom.imm{Fl.Val.ctor{k1, vs1}} == Fl.Atom.imm{v2} : Fl.Atom}:
  Vf.val.at(11n, vs1, u => Sl.Atom.same(Fl.Atom.imm{Fl.Val.ctor{k1, u}}, Fl.Atom.imm{v2}), u => {Fl.Atom.imm{Fl.Val.ctor{k1, u}} == Fl.Atom.imm{v2} : Fl.Atom}, h1, {==},
    h0 => Vf.val.at(4n, v2, w => Sl.Atom.same(Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.nil{}}}, Fl.Atom.imm{w}), w => {Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.nil{}}} == Fl.Atom.imm{w} : Fl.Atom}, h0, {==},
      k2 => vs2 => h2 => Vf.val.at(11n, vs2, u2 => Sl.Atom.same(Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.nil{}}}, Fl.Atom.imm{Fl.Val.ctor{k2, u2}}), u2 => {Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.nil{}}} == Fl.Atom.imm{Fl.Val.ctor{k2, u2}} : Fl.Atom}, h2, {==},
        h3 => (%Np.same.eq(k1, k2, h3) : {Fl.Atom.imm{Fl.Val.ctor{k1, Fl.Val.nil{}}} == Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.nil{}}} : Fl.Atom}; {==}))))

def val.same(v1: Fl.Val, +v2: Fl.Val, +h: {Sl.Atom.same(Fl.Atom.imm{v1}, Fl.Atom.imm{v2}) == True{} : Bool}) -> {Fl.Atom.imm{v1} == Fl.Atom.imm{v2} : Fl.Atom}:
  Vf.val.at.f(6n, Bool, v1,
    u => Sl.Atom.same(Fl.Atom.imm{u}, Fl.Atom.imm{v2}),
    Vf.val.mask_f(6n, Bool, u => Sl.Atom.same(Fl.Atom.imm{u}, Fl.Atom.imm{v2}), _ => False{}),
    u => b => @+hb: {b == True{} : Bool} -> {Fl.Atom.imm{u} == Fl.Atom.imm{v2} : Fl.Atom},
    +u => +hb => Vf.val.at2(4n, 5n, u, Vf.val.mask_f(6n, Bool, x => Sl.Atom.same(Fl.Atom.imm{x}, Fl.Atom.imm{v2}), _ => False{}),
      x => {Fl.Atom.imm{x} == Fl.Atom.imm{v2} : Fl.Atom}, hb, {==},
      +k1 => +vs1 => +h1 => val.same.ctor(k1, vs1, v2, h1),
      +n1 => +h1 => val.same.nat(n1, v2, h1)),
    {==},
    +x1 => +h1 => val.same.u32(x1, v2, h1))(h)

def atom(a: Fl.Atom, b: Fl.Atom, +h: {Sl.Atom.same(a, b) == True{} : Bool}) -> {a == b : Fl.Atom}:
  match a b:
    case Fl.Atom.loc{+i1} Fl.Atom.loc{+i2}:
      %K.eq.nat(i1, i2, h) : {Fl.Atom.loc{i1} == Fl.Atom.loc{_} : Fl.Atom}
      {==}
    case Fl.Atom.loc{+i1} Fl.Atom.imm{+v2}:
      K.ff({Fl.Atom.loc{i1} == Fl.Atom.imm{v2} : Fl.Atom}, h)
    case Fl.Atom.imm{+v1} Fl.Atom.loc{+i2}:
      Vf.val.at(4n, v1, u => Sl.Atom.same(Fl.Atom.imm{u}, Fl.Atom.loc{i2}), u => {Fl.Atom.imm{u} == Fl.Atom.loc{i2} : Fl.Atom}, h, {==},
        k1 => vs1 => h0 => Vf.val.at(13n, vs1, u => Sl.Atom.same(Fl.Atom.imm{Fl.Val.ctor{k1, u}}, Fl.Atom.loc{i2}), u => {Fl.Atom.imm{Fl.Val.ctor{k1, u}} == Fl.Atom.loc{i2} : Fl.Atom}, h0, {==}, Unit{}))
    case Fl.Atom.imm{+v1} Fl.Atom.imm{+v2}:
      val.same(v1, v2, h)

def atoms(a: List<&2, Fl.Atom>, b: List<&2, Fl.Atom>, +h: {Sl.Atoms.same(a, b) == True{} : Bool}) -> {a == b : List<&2, Fl.Atom>}:
  match a b:
    case Nil{} Nil{}: {==}
    case Nil{} Con{+y, +s}: K.ff({Nil{} == Con{y, s} : List<&2, Fl.Atom>}, h)
    case Con{+x, +r} Nil{}: K.ff({Con{x, r} == Nil{} : List<&2, Fl.Atom>}, h)
    case Con{+x, +r} Con{+y, +s}:
      %atom(x, y, K.and.l(Sl.Atom.same(x, y), Sl.Atoms.same(r, s), h)) : {Con{x, r} == Con{_, s} : List<&2, Fl.Atom>}
      %atoms(r, s, K.and.r(Sl.Atom.same(x, y), Sl.Atoms.same(r, s), h)) : {Con{x, r} == Con{x, _} : List<&2, Fl.Atom>}
      {==}

def prim.peel(+idx: Nat, a: Nt.Prim, -pr: Nt.Prim -> Bool, -G: Nt.Prim -> Type,
  +h: {pr(a) == True{} : Bool},
  e: {Nv.prim.sees(Bool, Nv.prim.mask_f(idx, Bool, pr, Nv.prim.mask_f(idx, Bool, pr, _ => False{}))) == Nv.prim.sees(Bool, Nv.prim.def_f(Bool, Nv.prim.mask_f(idx, Bool, pr, _ => False{}))) : Nt.Prim -> Bool -> Type},
  hit: Nv.Prim.HitF(idx, Bool, pr, u => b => @+hb: {b == True{} : Bool} -> G(u)),
  rest: @+u: Nt.Prim -> @+hb: {Nv.prim.mask_f(idx, Bool, pr, _ => False{})(u) == True{} : Bool} -> G(u)) -> G(a):
  Nv.prim.at.f(idx, Bool, a, pr, Nv.prim.mask_f(idx, Bool, pr, _ => False{}),
    u => b => @+hb: {b == True{} : Bool} -> G(u), rest, e, hit)(h)

def prim(a: Nt.Prim, +b: Nt.Prim, +h: {Sl.Prim.same(a, b) == True{} : Bool}) -> {a == b : Nt.Prim}:
  prim.peel(4n, a, u => Sl.Prim.same(u, b), u => {u == b : Nt.Prim}, h, {==},
    +h0 => Nv.prim.at(4n, b, q => Sl.Prim.same(Nt.Prim.nat_pred{}, q), q => {Nt.Prim.nat_pred{} == q : Nt.Prim}, h0, {==}, +_ => {==}),
    +u1 => +h1 => prim.peel(8n, u1, Nv.prim.mask_f(4n, Bool, u => Sl.Prim.same(u, b), _ => False{}), u => {u == b : Nt.Prim}, h1, {==},
      +h0 => Nv.prim.at(8n, b, q => Sl.Prim.same(Nt.Prim.u32_sub{}, q), q => {Nt.Prim.u32_sub{} == q : Nt.Prim}, h0, {==}, +_ => {==}),
      +u2 => +h2 => prim.peel(Nu.n17(), u2, Nv.prim.mask_f(8n, Bool, Nv.prim.mask_f(4n, Bool, u => Sl.Prim.same(u, b), _ => False{}), _ => False{}), u => {u == b : Nt.Prim}, h2, {==},
        +h0 => Nv.prim.at(Nu.n17(), b, q => Sl.Prim.same(Nt.Prim.u32_shl{}, q), q => {Nt.Prim.u32_shl{} == q : Nt.Prim}, h0, {==}, +_ => {==}),
        +u3 => +h3 => Nv.prim.at(Nu.n18(), u3, Nv.prim.mask_f(Nu.n17(), Bool, Nv.prim.mask_f(8n, Bool, Nv.prim.mask_f(4n, Bool, u => Sl.Prim.same(u, b), _ => False{}), _ => False{}), _ => False{}), u => {u == b : Nt.Prim}, h3, {==},
          +h0 => Nv.prim.at(Nu.n18(), b, q => Sl.Prim.same(Nt.Prim.u32_shr{}, q), q => {Nt.Prim.u32_shr{} == q : Nt.Prim}, h0, {==}, +_ => {==})))))

def op.pick.lt(+a1: Fl.Atom, +b1: Fl.Atom, +x1: Fl.Atom, +y1: Fl.Atom, r2: Nt.Rel, +a2: Fl.Atom, +b2: Fl.Atom, +x2: Fl.Atom, +y2: Fl.Atom, +h: {Sl.Op.same(Fl.Op.pick{Nt.Rel.lt{}, a1, b1, x1, y1}, Fl.Op.pick{r2, a2, b2, x2, y2}) == True{} : Bool}) -> {Fl.Op.pick{Nt.Rel.lt{}, a1, b1, x1, y1} == Fl.Op.pick{r2, a2, b2, x2, y2} : Fl.Op}:
  match r2:
    case Nt.Rel.lt{}:
      %atom(a1, a2, K.and.l(Sl.Atom.same(a1, a2), Sl.Atom.same(b1, b2) && (Sl.Atom.same(x1, x2) && Sl.Atom.same(y1, y2)), h)) : {Fl.Op.pick{Nt.Rel.lt{}, a1, b1, x1, y1} == Fl.Op.pick{Nt.Rel.lt{}, _, b2, x2, y2} : Fl.Op}
      %atom(b1, b2, K.and.l(Sl.Atom.same(b1, b2), Sl.Atom.same(x1, x2) && Sl.Atom.same(y1, y2), K.and.r(Sl.Atom.same(a1, a2), Sl.Atom.same(b1, b2) && (Sl.Atom.same(x1, x2) && Sl.Atom.same(y1, y2)), h))) : {Fl.Op.pick{Nt.Rel.lt{}, a1, b1, x1, y1} == Fl.Op.pick{Nt.Rel.lt{}, a1, _, x2, y2} : Fl.Op}
      %atom(x1, x2, K.and.l(Sl.Atom.same(x1, x2), Sl.Atom.same(y1, y2), K.and.r(Sl.Atom.same(b1, b2), Sl.Atom.same(x1, x2) && Sl.Atom.same(y1, y2), K.and.r(Sl.Atom.same(a1, a2), Sl.Atom.same(b1, b2) && (Sl.Atom.same(x1, x2) && Sl.Atom.same(y1, y2)), h)))) : {Fl.Op.pick{Nt.Rel.lt{}, a1, b1, x1, y1} == Fl.Op.pick{Nt.Rel.lt{}, a1, b1, _, y2} : Fl.Op}
      %atom(y1, y2, K.and.r(Sl.Atom.same(x1, x2), Sl.Atom.same(y1, y2), K.and.r(Sl.Atom.same(b1, b2), Sl.Atom.same(x1, x2) && Sl.Atom.same(y1, y2), K.and.r(Sl.Atom.same(a1, a2), Sl.Atom.same(b1, b2) && (Sl.Atom.same(x1, x2) && Sl.Atom.same(y1, y2)), h)))) : {Fl.Op.pick{Nt.Rel.lt{}, a1, b1, x1, y1} == Fl.Op.pick{Nt.Rel.lt{}, a1, b1, x1, _} : Fl.Op}
      {==}
    case Nt.Rel.eq{}: K.ff({Fl.Op.pick{Nt.Rel.lt{}, a1, b1, x1, y1} == Fl.Op.pick{Nt.Rel.eq{}, a2, b2, x2, y2} : Fl.Op}, h)
    case Nt.Rel.bit{}: K.ff({Fl.Op.pick{Nt.Rel.lt{}, a1, b1, x1, y1} == Fl.Op.pick{Nt.Rel.bit{}, a2, b2, x2, y2} : Fl.Op}, h)

def op.pick(r1: Nt.Rel, +a1: Fl.Atom, +b1: Fl.Atom, +x1: Fl.Atom, +y1: Fl.Atom, +b: Fl.Op, +h: {Sl.Op.same(Fl.Op.pick{r1, a1, b1, x1, y1}, b) == True{} : Bool}) -> {Fl.Op.pick{r1, a1, b1, x1, y1} == b : Fl.Op}:
  match r1:
    case Nt.Rel.lt{}:
      Vf.op.at(6n, b, q => Sl.Op.same(Fl.Op.pick{Nt.Rel.lt{}, a1, b1, x1, y1}, q), q => {Fl.Op.pick{Nt.Rel.lt{}, a1, b1, x1, y1} == q : Fl.Op}, h, {==},
        r2 => a2 => b2 => x2 => y2 => h0 => op.pick.lt(a1, b1, x1, y1, r2, a2, b2, x2, y2, h0))
    case Nt.Rel.eq{}: K.ff({Fl.Op.pick{Nt.Rel.eq{}, a1, b1, x1, y1} == b : Fl.Op}, h)
    case Nt.Rel.bit{}: K.ff({Fl.Op.pick{Nt.Rel.bit{}, a1, b1, x1, y1} == b : Fl.Op}, h)

def op.peel(+idx: Nat, a: Fl.Op, -pr: Fl.Op -> Bool, -G: Fl.Op -> Type,
  +h: {pr(a) == True{} : Bool},
  e: {Vf.op.sees(Bool, Vf.op.mask_f(idx, Bool, pr, Vf.op.mask_f(idx, Bool, pr, _ => False{}))) == Vf.op.sees(Bool, Vf.op.def_f(Bool, Vf.op.mask_f(idx, Bool, pr, _ => False{}))) : Fl.Op -> Bool -> Type},
  hit: Vf.Op.HitF(idx, Bool, pr, u => b => @+hb: {b == True{} : Bool} -> G(u)),
  rest: @+u: Fl.Op -> @+hb: {Vf.op.mask_f(idx, Bool, pr, _ => False{})(u) == True{} : Bool} -> G(u)) -> G(a):
  Vf.op.at.f(idx, Bool, a, pr, Vf.op.mask_f(idx, Bool, pr, _ => False{}),
    u => b => @+hb: {b == True{} : Bool} -> G(u), rest, e, hit)(h)

def op(a: Fl.Op, +b: Fl.Op, +h: {Sl.Op.same(a, b) == True{} : Bool}) -> {a == b : Fl.Op}:
  op.peel(2n, a, u => Sl.Op.same(u, b), u => {u == b : Fl.Op}, h, {==},
    +k1 => +as1 => +h1 => Vf.op.at(2n, b, q => Sl.Op.same(Fl.Op.ctor{k1, as1}, q), q => {Fl.Op.ctor{k1, as1} == q : Fl.Op}, h1, {==},
      +k2 => +as2 => +h0 =>
        (%Np.same.eq(k1, k2, K.and.l(Sd.Name.same(k1, k2), Sl.Atoms.same(as1, as2), h0)) : {Fl.Op.ctor{k1, as1} == Fl.Op.ctor{_, as2} : Fl.Op};
        %atoms(as1, as2, K.and.r(Sd.Name.same(k1, k2), Sl.Atoms.same(as1, as2), h0)) : {Fl.Op.ctor{k1, as1} == Fl.Op.ctor{k1, _} : Fl.Op}; {==})),
    +u1 => +h1 => op.peel(5n, u1, Vf.op.mask_f(2n, Bool, u => Sl.Op.same(u, b), _ => False{}), u => {u == b : Fl.Op}, h1, {==},
      +p1 => +a1 => +b1 => +h2 => Vf.op.at(5n, b, q => Sl.Op.same(Fl.Op.prim{p1, a1, b1}, q), q => {Fl.Op.prim{p1, a1, b1} == q : Fl.Op}, h2, {==},
        +p2 => +a2 => +b2 => +h0 =>
          (%prim(p1, p2, K.and.l(Sl.Prim.same(p1, p2), Sl.Atom.same(a1, a2) && Sl.Atom.same(b1, b2), h0)) : {Fl.Op.prim{p1, a1, b1} == Fl.Op.prim{_, a2, b2} : Fl.Op};
          %atom(a1, a2, K.and.l(Sl.Atom.same(a1, a2), Sl.Atom.same(b1, b2), K.and.r(Sl.Prim.same(p1, p2), Sl.Atom.same(a1, a2) && Sl.Atom.same(b1, b2), h0))) : {Fl.Op.prim{p1, a1, b1} == Fl.Op.prim{p1, _, b2} : Fl.Op};
          %atom(b1, b2, K.and.r(Sl.Atom.same(a1, a2), Sl.Atom.same(b1, b2), K.and.r(Sl.Prim.same(p1, p2), Sl.Atom.same(a1, a2) && Sl.Atom.same(b1, b2), h0))) : {Fl.Op.prim{p1, a1, b1} == Fl.Op.prim{p1, a1, _} : Fl.Op}; {==})),
      +u2 => +h2 => Vf.op.at(6n, u2, Vf.op.mask_f(5n, Bool, Vf.op.mask_f(2n, Bool, u => Sl.Op.same(u, b), _ => False{}), _ => False{}), u => {u == b : Fl.Op}, h2, {==},
        +r1 => +a1 => +b1 => +x1 => +y1 => +h0 => op.pick(r1, a1, b1, x1, y1, b, h0))))

def code.num.u32(+a1: Fl.Atom, +h1: Fl.Code, +m1: Fl.Code, t2: Nt.Num, +a2: Fl.Atom, +h2: Fl.Code, +m2: Fl.Code,
  +h: {Sl.Code.same(Fl.Code.num{Nt.Num.u32{}, a1, h1, m1}, Fl.Code.num{t2, a2, h2, m2}) == True{} : Bool},
  rec_h: {Sl.Code.same(h1, h2) == True{} : Bool} -> {h1 == h2 : Fl.Code},
  rec_m: {Sl.Code.same(m1, m2) == True{} : Bool} -> {m1 == m2 : Fl.Code}) -> {Fl.Code.num{Nt.Num.u32{}, a1, h1, m1} == Fl.Code.num{t2, a2, h2, m2} : Fl.Code}:
  match t2:
    case Nt.Num.u32{}:
      %atom(a1, a2, K.and.l(Sl.Atom.same(a1, a2), Sl.Code.same(h1, h2) && Sl.Code.same(m1, m2), h)) : {Fl.Code.num{Nt.Num.u32{}, a1, h1, m1} == Fl.Code.num{Nt.Num.u32{}, _, h2, m2} : Fl.Code}
      %rec_h(K.and.l(Sl.Code.same(h1, h2), Sl.Code.same(m1, m2), K.and.r(Sl.Atom.same(a1, a2), Sl.Code.same(h1, h2) && Sl.Code.same(m1, m2), h))) : {Fl.Code.num{Nt.Num.u32{}, a1, h1, m1} == Fl.Code.num{Nt.Num.u32{}, a1, _, m2} : Fl.Code}
      %rec_m(K.and.r(Sl.Code.same(h1, h2), Sl.Code.same(m1, m2), K.and.r(Sl.Atom.same(a1, a2), Sl.Code.same(h1, h2) && Sl.Code.same(m1, m2), h))) : {Fl.Code.num{Nt.Num.u32{}, a1, h1, m1} == Fl.Code.num{Nt.Num.u32{}, a1, h1, _} : Fl.Code}
      {==}
    case Nt.Num.nat{}: K.ff({Fl.Code.num{Nt.Num.u32{}, a1, h1, m1} == Fl.Code.num{Nt.Num.nat{}, a2, h2, m2} : Fl.Code}, h)
    case Nt.Num.word{+n2}: K.ff({Fl.Code.num{Nt.Num.u32{}, a1, h1, m1} == Fl.Code.num{Nt.Num.word{n2}, a2, h2, m2} : Fl.Code}, h)

def code.test.eq(+a1: Fl.Atom, +b1: Fl.Atom, +h1: Fl.Code, +m1: Fl.Code, r2: Nt.Rel, +a2: Fl.Atom, +b2: Fl.Atom, +h2: Fl.Code, +m2: Fl.Code,
  +h: {Sl.Code.same(Fl.Code.test{Nt.Rel.eq{}, a1, b1, h1, m1}, Fl.Code.test{r2, a2, b2, h2, m2}) == True{} : Bool},
  rec_h: {Sl.Code.same(h1, h2) == True{} : Bool} -> {h1 == h2 : Fl.Code},
  rec_m: {Sl.Code.same(m1, m2) == True{} : Bool} -> {m1 == m2 : Fl.Code}) -> {Fl.Code.test{Nt.Rel.eq{}, a1, b1, h1, m1} == Fl.Code.test{r2, a2, b2, h2, m2} : Fl.Code}:
  match r2:
    case Nt.Rel.eq{}:
      %atom(a1, a2, K.and.l(Sl.Atom.same(a1, a2), Sl.Atom.same(b1, b2) && (Sl.Code.same(h1, h2) && Sl.Code.same(m1, m2)), h)) : {Fl.Code.test{Nt.Rel.eq{}, a1, b1, h1, m1} == Fl.Code.test{Nt.Rel.eq{}, _, b2, h2, m2} : Fl.Code}
      %atom(b1, b2, K.and.l(Sl.Atom.same(b1, b2), Sl.Code.same(h1, h2) && Sl.Code.same(m1, m2), K.and.r(Sl.Atom.same(a1, a2), Sl.Atom.same(b1, b2) && (Sl.Code.same(h1, h2) && Sl.Code.same(m1, m2)), h))) : {Fl.Code.test{Nt.Rel.eq{}, a1, b1, h1, m1} == Fl.Code.test{Nt.Rel.eq{}, a1, _, h2, m2} : Fl.Code}
      %rec_h(K.and.l(Sl.Code.same(h1, h2), Sl.Code.same(m1, m2), K.and.r(Sl.Atom.same(b1, b2), Sl.Code.same(h1, h2) && Sl.Code.same(m1, m2), K.and.r(Sl.Atom.same(a1, a2), Sl.Atom.same(b1, b2) && (Sl.Code.same(h1, h2) && Sl.Code.same(m1, m2)), h)))) : {Fl.Code.test{Nt.Rel.eq{}, a1, b1, h1, m1} == Fl.Code.test{Nt.Rel.eq{}, a1, b1, _, m2} : Fl.Code}
      %rec_m(K.and.r(Sl.Code.same(h1, h2), Sl.Code.same(m1, m2), K.and.r(Sl.Atom.same(b1, b2), Sl.Code.same(h1, h2) && Sl.Code.same(m1, m2), K.and.r(Sl.Atom.same(a1, a2), Sl.Atom.same(b1, b2) && (Sl.Code.same(h1, h2) && Sl.Code.same(m1, m2)), h)))) : {Fl.Code.test{Nt.Rel.eq{}, a1, b1, h1, m1} == Fl.Code.test{Nt.Rel.eq{}, a1, b1, h1, _} : Fl.Code}
      {==}
    case Nt.Rel.lt{}: K.ff({Fl.Code.test{Nt.Rel.eq{}, a1, b1, h1, m1} == Fl.Code.test{Nt.Rel.lt{}, a2, b2, h2, m2} : Fl.Code}, h)
    case Nt.Rel.bit{}: K.ff({Fl.Code.test{Nt.Rel.eq{}, a1, b1, h1, m1} == Fl.Code.test{Nt.Rel.bit{}, a2, b2, h2, m2} : Fl.Code}, h)

def code(a: Fl.Code, b: Fl.Code, +h: {Sl.Code.same(a, b) == True{} : Bool}) -> {a == b : Fl.Code}:
  match a:
    case Fl.Code.op{+o1, +c1}:
      Vf.code.at(0n, b, q => Sl.Code.same(Fl.Code.op{o1, c1}, q), q => {Fl.Code.op{o1, c1} == q : Fl.Code}, h, {==},
        o2 => c2 => h0 =>
          (%op(o1, o2, K.and.l(Sl.Op.same(o1, o2), Sl.Code.same(c1, c2), h0)) : {Fl.Code.op{o1, c1} == Fl.Code.op{_, c2} : Fl.Code};
          %code(c1, c2, K.and.r(Sl.Op.same(o1, o2), Sl.Code.same(c1, c2), h0)) : {Fl.Code.op{o1, c1} == Fl.Code.op{o1, _} : Fl.Code}; {==}))
    case Fl.Code.push{+f1, +as1, +c1}:
      Vf.code.at(1n, b, q => Sl.Code.same(Fl.Code.push{f1, as1, c1}, q), q => {Fl.Code.push{f1, as1, c1} == q : Fl.Code}, h, {==},
        f2 => as2 => c2 => h0 =>
          (%Sam.fn.eq(f1, f2, K.and.l(Nt.Fn.is_eq(f1, f2), Sl.Atoms.same(as1, as2) && Sl.Code.same(c1, c2), h0)) : {Fl.Code.push{f1, as1, c1} == Fl.Code.push{_, as2, c2} : Fl.Code};
          %atoms(as1, as2, K.and.l(Sl.Atoms.same(as1, as2), Sl.Code.same(c1, c2), K.and.r(Nt.Fn.is_eq(f1, f2), Sl.Atoms.same(as1, as2) && Sl.Code.same(c1, c2), h0))) : {Fl.Code.push{f1, as1, c1} == Fl.Code.push{f1, _, c2} : Fl.Code};
          %code(c1, c2, K.and.r(Sl.Atoms.same(as1, as2), Sl.Code.same(c1, c2), K.and.r(Nt.Fn.is_eq(f1, f2), Sl.Atoms.same(as1, as2) && Sl.Code.same(c1, c2), h0))) : {Fl.Code.push{f1, as1, c1} == Fl.Code.push{f1, as1, _} : Fl.Code}; {==}))
    case Fl.Code.data{+a1, +c1}:
      Vf.code.at(6n, b, q => Sl.Code.same(Fl.Code.data{a1, c1}, q), q => {Fl.Code.data{a1, c1} == q : Fl.Code}, h, {==},
        a2 => c2 => h0 =>
          (%atom(a1, a2, K.and.l(Sl.Atom.same(a1, a2), Sl.Code.same(c1, c2), h0)) : {Fl.Code.data{a1, c1} == Fl.Code.data{_, c2} : Fl.Code};
          %code(c1, c2, K.and.r(Sl.Atom.same(a1, a2), Sl.Code.same(c1, c2), h0)) : {Fl.Code.data{a1, c1} == Fl.Code.data{a1, _} : Fl.Code}; {==}))
    case Fl.Code.norm{+a1, +c1}:
      Vf.code.at(9n, b, q => Sl.Code.same(Fl.Code.norm{a1, c1}, q), q => {Fl.Code.norm{a1, c1} == q : Fl.Code}, h, {==},
        a2 => c2 => h0 =>
          (%atom(a1, a2, K.and.l(Sl.Atom.same(a1, a2), Sl.Code.same(c1, c2), h0)) : {Fl.Code.norm{a1, c1} == Fl.Code.norm{_, c2} : Fl.Code};
          %code(c1, c2, K.and.r(Sl.Atom.same(a1, a2), Sl.Code.same(c1, c2), h0)) : {Fl.Code.norm{a1, c1} == Fl.Code.norm{a1, _} : Fl.Code}; {==}))
    case Fl.Code.arm{+a1, +k1, +n1, +h1, +o1, +m1}:
      Vf.code.at(10n, b, q => Sl.Code.same(Fl.Code.arm{a1, k1, n1, h1, o1, m1}, q), q => {Fl.Code.arm{a1, k1, n1, h1, o1, m1} == q : Fl.Code}, h, {==},
        a2 => k2 => n2 => h2 => o2 => m2 => h0 =>
          (%atom(a1, a2, K.and.l(Sl.Atom.same(a1, a2), Sd.Name.same(k1, k2) && (Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2)))), h0)) : {Fl.Code.arm{a1, k1, n1, h1, o1, m1} == Fl.Code.arm{_, k2, n2, h2, o2, m2} : Fl.Code};
          %Np.same.eq(k1, k2, K.and.l(Sd.Name.same(k1, k2), Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2))), K.and.r(Sl.Atom.same(a1, a2), Sd.Name.same(k1, k2) && (Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2)))), h0))) : {Fl.Code.arm{a1, k1, n1, h1, o1, m1} == Fl.Code.arm{a1, _, n2, h2, o2, m2} : Fl.Code};
          %K.eq.nat(n1, n2, K.and.l(Nat.is_eq(n1, n2), Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2)), K.and.r(Sd.Name.same(k1, k2), Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2))), K.and.r(Sl.Atom.same(a1, a2), Sd.Name.same(k1, k2) && (Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2)))), h0)))) : {Fl.Code.arm{a1, k1, n1, h1, o1, m1} == Fl.Code.arm{a1, k1, _, h2, o2, m2} : Fl.Code};
          %code(h1, h2, K.and.l(Sl.Code.same(h1, h2), Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2), K.and.r(Nat.is_eq(n1, n2), Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2)), K.and.r(Sd.Name.same(k1, k2), Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2))), K.and.r(Sl.Atom.same(a1, a2), Sd.Name.same(k1, k2) && (Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2)))), h0))))) : {Fl.Code.arm{a1, k1, n1, h1, o1, m1} == Fl.Code.arm{a1, k1, n1, _, o2, m2} : Fl.Code};
          %code(o1, o2, K.and.l(Sl.Code.same(o1, o2), Sl.Code.same(m1, m2), K.and.r(Sl.Code.same(h1, h2), Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2), K.and.r(Nat.is_eq(n1, n2), Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2)), K.and.r(Sd.Name.same(k1, k2), Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2))), K.and.r(Sl.Atom.same(a1, a2), Sd.Name.same(k1, k2) && (Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2)))), h0)))))) : {Fl.Code.arm{a1, k1, n1, h1, o1, m1} == Fl.Code.arm{a1, k1, n1, h1, _, m2} : Fl.Code};
          %code(m1, m2, K.and.r(Sl.Code.same(o1, o2), Sl.Code.same(m1, m2), K.and.r(Sl.Code.same(h1, h2), Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2), K.and.r(Nat.is_eq(n1, n2), Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2)), K.and.r(Sd.Name.same(k1, k2), Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2))), K.and.r(Sl.Atom.same(a1, a2), Sd.Name.same(k1, k2) && (Nat.is_eq(n1, n2) && (Sl.Code.same(h1, h2) && (Sl.Code.same(o1, o2) && Sl.Code.same(m1, m2)))), h0)))))) : {Fl.Code.arm{a1, k1, n1, h1, o1, m1} == Fl.Code.arm{a1, k1, n1, h1, o1, _} : Fl.Code}; {==}))
    case Fl.Code.num{Nt.Num.u32{}, +a1, +h1, +m1}:
      Vf.code.at(12n, b, q => Sl.Code.same(Fl.Code.num{Nt.Num.u32{}, a1, h1, m1}, q), q => {Fl.Code.num{Nt.Num.u32{}, a1, h1, m1} == q : Fl.Code}, h, {==},
        t2 => a2 => h2 => m2 => h0 => code.num.u32(a1, h1, m1, t2, a2, h2, m2, h0, e => code(h1, h2, e), e => code(m1, m2, e)))
    case Fl.Code.num{Nt.Num.nat{}, +a1, +h1, +m1}: K.ff({Fl.Code.num{Nt.Num.nat{}, a1, h1, m1} == b : Fl.Code}, h)
    case Fl.Code.num{Nt.Num.word{+n1}, +a1, +h1, +m1}: K.ff({Fl.Code.num{Nt.Num.word{n1}, a1, h1, m1} == b : Fl.Code}, h)
    case Fl.Code.test{Nt.Rel.eq{}, +a1, +b1, +h1, +m1}:
      Vf.code.at(13n, b, q => Sl.Code.same(Fl.Code.test{Nt.Rel.eq{}, a1, b1, h1, m1}, q), q => {Fl.Code.test{Nt.Rel.eq{}, a1, b1, h1, m1} == q : Fl.Code}, h, {==},
        r2 => a2 => b2 => h2 => m2 => h0 => code.test.eq(a1, b1, h1, m1, r2, a2, b2, h2, m2, h0, e => code(h1, h2, e), e => code(m1, m2, e)))
    case Fl.Code.test{Nt.Rel.lt{}, +a1, +b1, +h1, +m1}: K.ff({Fl.Code.test{Nt.Rel.lt{}, a1, b1, h1, m1} == b : Fl.Code}, h)
    case Fl.Code.test{Nt.Rel.bit{}, +a1, +b1, +h1, +m1}: K.ff({Fl.Code.test{Nt.Rel.bit{}, a1, b1, h1, m1} == b : Fl.Code}, h)
    case Fl.Code.ret{+a1}:
      Vf.code.at(Nu.n17(), b, q => Sl.Code.same(Fl.Code.ret{a1}, q), q => {Fl.Code.ret{a1} == q : Fl.Code}, h, {==},
        a2 => h0 => (%atom(a1, a2, h0) : {Fl.Code.ret{a1} == Fl.Code.ret{_} : Fl.Code}; {==}))
    case Fl.Code.jump{+f1, +as1}:
      Vf.code.at(Nu.n21(), b, q => Sl.Code.same(Fl.Code.jump{f1, as1}, q), q => {Fl.Code.jump{f1, as1} == q : Fl.Code}, h, {==},
        f2 => as2 => h0 =>
          (%Sam.fn.eq(f1, f2, K.and.l(Nt.Fn.is_eq(f1, f2), Sl.Atoms.same(as1, as2), h0)) : {Fl.Code.jump{f1, as1} == Fl.Code.jump{_, as2} : Fl.Code};
          %atoms(as1, as2, K.and.r(Nt.Fn.is_eq(f1, f2), Sl.Atoms.same(as1, as2), h0)) : {Fl.Code.jump{f1, as1} == Fl.Code.jump{f1, _} : Fl.Code}; {==}))
    case Fl.Code.stuck{}:
      Vf.code.at(Nu.n23(), b, q => Sl.Code.same(Fl.Code.stuck{}, q), q => {Fl.Code.stuck{} == q : Fl.Code}, h, {==}, _ => {==})
    case Fl.Code.open{+a1, +c1}: K.ff({Fl.Code.open{a1, c1} == b : Fl.Code}, h)
    case Fl.Code.split{+d1, +a1, +c1}: K.ff({Fl.Code.split{d1, a1, c1} == b : Fl.Code}, h)
    case Fl.Code.unpair{+a1, +c1}: K.ff({Fl.Code.unpair{a1, c1} == b : Fl.Code}, h)
    case Fl.Code.pair{+d1, +a1, +c1}: K.ff({Fl.Code.pair{d1, a1, c1} == b : Fl.Code}, h)
    case Fl.Code.rfl{+a1, +c1}: K.ff({Fl.Code.rfl{a1, c1} == b : Fl.Code}, h)
    case Fl.Code.mat{+a1, +k1, +h1, +m1}: K.ff({Fl.Code.mat{a1, k1, h1, m1} == b : Fl.Code}, h)
    case Fl.Code.more{+a1, +h1, +m1}: K.ff({Fl.Code.more{a1, h1, m1} == b : Fl.Code}, h)
    case Fl.Code.len{+a1, +h1, +m1}: K.ff({Fl.Code.len{a1, h1, m1} == b : Fl.Code}, h)
    case Fl.Code.at{+a1, +n1, +i1, +h1, +m1}: K.ff({Fl.Code.at{a1, n1, i1, h1, m1} == b : Fl.Code}, h)
    case Fl.Code.put{+a1, +n1, +i1, +x1, +h1, +m1}: K.ff({Fl.Code.put{a1, n1, i1, x1, h1, m1} == b : Fl.Code}, h)
    case Fl.Code.eval{+a1}: K.ff({Fl.Code.eval{a1} == b : Fl.Code}, h)
    case Fl.Code.app{+d1, +f1, +x1}: K.ff({Fl.Code.app{d1, f1, x1} == b : Fl.Code}, h)
    case Fl.Code.apply{+t1, +f1, +p1}: K.ff({Fl.Code.apply{t1, f1, p1} == b : Fl.Code}, h)
    case Fl.Code.min{+a1, +b1}: K.ff({Fl.Code.min{a1, b1} == b : Fl.Code}, h)
