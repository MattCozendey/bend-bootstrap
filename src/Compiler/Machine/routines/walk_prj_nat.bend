import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../../Wasm/impl.bend as Wa
import ../../need_big.bend as N
import ../../Cir/impl.bend as Cr
import ../../Cir/simulation_numbers.bend as Z
import ../impl.bend as Mc
import ../shared.bend as K
import ../logic/spec.bend as Lg
import ../header/spec.bend as Hs
import ../canon/spec.bend as C
import ../am/spec.bend as A
import ../heap/spec.bend as Hp
import ../image/spec.bend as I
import ./spec.bend as R
import ../logic/impl.bend as LgP
import ../header/impl.bend as HsP
import ../canon/impl.bend as CP
import ../am/impl.bend as AP
import ../heap/view.bend as HpV
import ../heap/count.bend as HpC
import ../image/impl.bend as IP
import ./prims.bend as RP
import ./nth.bend as RN
import ./walk.bend as Wk
import ./walk_prj.bend as WP

# The fused T.nat match (Fn.walk.prj.nat)
# ======================================

# j unit arguments (the field ends that the fused match leaves) before xs
def wfn.U(j: Nat, +q: Bk.Quan, +k: Bool, +xs: List<&2, A.Ag>) -> List<&2, A.Ag>:
  match j:
    case 0n:
      xs
    case 1n+p:
      Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, wfn.U(p, q, k, xs)}

def wfn.absurd_u32(-G: Type, +a: U32, +b: U32, +e: {a == b : U32}, +hne: {U32.is_eq(a, b) == False{} : Bool}) -> G:
  K.bool.tf(G, Equal.trans(Bool, True{}, U32.is_eq(a, b), False{},
    (%e : {True{} == U32.is_eq(a, _) : Bool}; Equal.sym(Bool, U32.is_eq(a, a), True{}, Wk.wk.u32_eq_refl(a))), hne))

# the walk of a Prj on a Succ
def wfn.w_prj_succ(+ds: List<&2, Bk.Def>, +hh: Bk.Term, +e: List<&2, A.Ag>, q: Bk.Quan, k: Bool, +p: Nat,
  +X: List<&2, A.Ag>, +hq: {El.Quan.live(q) == True{} : Bool}) ->
  {A.AM.walk(ds, Bk.Term.Prj{hh}, e, Con{A.Ag{q, k, Hp.V.nat(1n+p)}, X}) ==
   A.AM.walk(ds, hh, e, Con{A.Ag{q, k, Bk.Term.Lab{Mc.Img.name.succ()}},
     Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.nat(p), Bk.Term.Lab{Pg.Program.name.unit()}}}, X}}) : A.AW}:
  match q k:
    case Bk.Quan.Q0{} True{}:
      K.bool.ff({A.AM.walk(ds, Bk.Term.Prj{hh}, e, Con{A.Ag{Bk.Quan.Q0{}, True{}, Hp.V.nat(1n+p)}, X}) ==
        A.AM.walk(ds, hh, e, Con{A.Ag{Bk.Quan.Q0{}, True{}, Bk.Term.Lab{Mc.Img.name.succ()}},
        Con{A.Ag{Bk.Quan.Q0{}, True{}, Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.nat(p), Bk.Term.Lab{Pg.Program.name.unit()}}}, X}}) : A.AW}, hq)
    case Bk.Quan.Q0{} False{}:
      K.bool.ff({A.AM.walk(ds, Bk.Term.Prj{hh}, e, Con{A.Ag{Bk.Quan.Q0{}, False{}, Hp.V.nat(1n+p)}, X}) ==
        A.AM.walk(ds, hh, e, Con{A.Ag{Bk.Quan.Q0{}, False{}, Bk.Term.Lab{Mc.Img.name.succ()}},
        Con{A.Ag{Bk.Quan.Q0{}, False{}, Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.nat(p), Bk.Term.Lab{Pg.Program.name.unit()}}}, X}}) : A.AW}, hq)
    case Bk.Quan.Q1{} True{}:
      {==}
    case Bk.Quan.Q1{} False{}:
      {==}
    case Bk.Quan.Q2{} True{}:
      {==}
    case Bk.Quan.Q2{} False{}:
      {==}

# the walk of a Prj on a Zero
def wfn.w_prj_zero(+ds: List<&2, Bk.Def>, +hh: Bk.Term, +e: List<&2, A.Ag>, q: Bk.Quan, k: Bool,
  +X: List<&2, A.Ag>, +hq: {El.Quan.live(q) == True{} : Bool}) ->
  {A.AM.walk(ds, Bk.Term.Prj{hh}, e, Con{A.Ag{q, k, Hp.V.nat(0n)}, X}) ==
   A.AM.walk(ds, hh, e, Con{A.Ag{q, k, Bk.Term.Lab{Mc.Img.name.zero()}}, wfn.U(1n, q, k, X)}) : A.AW}:
  match q k:
    case Bk.Quan.Q0{} True{}:
      K.bool.ff({A.AM.walk(ds, Bk.Term.Prj{hh}, e, Con{A.Ag{Bk.Quan.Q0{}, True{}, Hp.V.nat(0n)}, X}) ==
        A.AM.walk(ds, hh, e, Con{A.Ag{Bk.Quan.Q0{}, True{}, Bk.Term.Lab{Mc.Img.name.zero()}}, wfn.U(1n, Bk.Quan.Q0{}, True{}, X)}) : A.AW}, hq)
    case Bk.Quan.Q0{} False{}:
      K.bool.ff({A.AM.walk(ds, Bk.Term.Prj{hh}, e, Con{A.Ag{Bk.Quan.Q0{}, False{}, Hp.V.nat(0n)}, X}) ==
        A.AM.walk(ds, hh, e, Con{A.Ag{Bk.Quan.Q0{}, False{}, Bk.Term.Lab{Mc.Img.name.zero()}}, wfn.U(1n, Bk.Quan.Q0{}, False{}, X)}) : A.AW}, hq)
    case Bk.Quan.Q1{} True{}:
      {==}
    case Bk.Quan.Q1{} False{}:
      {==}
    case Bk.Quan.Q2{} True{}:
      {==}
    case Bk.Quan.Q2{} False{}:
      {==}

# the walk of a Prj on the fields of a Succ
def wfn.w_prj_pair(+ds: List<&2, Bk.Def>, +h2: Bk.Term, +e: List<&2, A.Ag>, q: Bk.Quan, k: Bool, +a: Bk.Term, +b: Bk.Term,
  +X: List<&2, A.Ag>, +hq: {El.Quan.live(q) == True{} : Bool}) ->
  {A.AM.walk(ds, Bk.Term.Prj{h2}, e, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}}, X}) ==
   A.AM.walk(ds, h2, e, Con{A.Ag{q, k, a}, Con{A.Ag{q, k, b}, X}}) : A.AW}:
  match q k:
    case Bk.Quan.Q0{} True{}:
      K.bool.ff({A.AM.walk(ds, Bk.Term.Prj{h2}, e, Con{A.Ag{Bk.Quan.Q0{}, True{}, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}}, X}) ==
        A.AM.walk(ds, h2, e, Con{A.Ag{Bk.Quan.Q0{}, True{}, a}, Con{A.Ag{Bk.Quan.Q0{}, True{}, b}, X}}) : A.AW}, hq)
    case Bk.Quan.Q0{} False{}:
      K.bool.ff({A.AM.walk(ds, Bk.Term.Prj{h2}, e, Con{A.Ag{Bk.Quan.Q0{}, False{}, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}}, X}) ==
        A.AM.walk(ds, h2, e, Con{A.Ag{Bk.Quan.Q0{}, False{}, a}, Con{A.Ag{Bk.Quan.Q0{}, False{}, b}, X}}) : A.AW}, hq)
    case Bk.Quan.Q1{} True{}:
      {==}
    case Bk.Quan.Q1{} False{}:
      {==}
    case Bk.Quan.Q2{} True{}:
      {==}
    case Bk.Quan.Q2{} False{}:
      {==}

# a Mat on a label: the hit and the miss
def wfn.w_mat_hit(+ds: List<&2, Bk.Def>, +kk: List<&2, Word(8n)>, +a: Bk.Term, +b: Bk.Term, +e: List<&2, A.Ag>,
  q: Bk.Quan, +kn: Bool, j: List<&2, Word(8n)>, +X: List<&2, A.Ag>,
  +hq: {El.Quan.live(q) == True{} : Bool}, +hj: {Sd.Name.is_eq(j, kk) == True{} : Bool}) ->
  {A.AM.walk(ds, Bk.Term.Mat{kk, a, b}, e, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, X}) == A.AM.walk(ds, a, e, X) : A.AW}:
  match q:
    case Bk.Quan.Q0{}:
      K.bool.ff({A.AM.walk(ds, Bk.Term.Mat{kk, a, b}, e, Con{A.Ag{Bk.Quan.Q0{}, kn, Bk.Term.Lab{j}}, X}) == A.AM.walk(ds, a, e, X) : A.AW}, hq)
    case Bk.Quan.Q1{}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, kk), True{}, hj) :
        {A.AM.walk.pick(_, A.AM.walk(ds, a, e, X), A.AM.walk(ds, b, e, Con{A.Ag{Bk.Quan.Q1{}, kn, Bk.Term.Lab{j}}, X})) == A.AM.walk(ds, a, e, X) : A.AW}
      {==}
    case Bk.Quan.Q2{}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, kk), True{}, hj) :
        {A.AM.walk.pick(_, A.AM.walk(ds, a, e, X), A.AM.walk(ds, b, e, Con{A.Ag{Bk.Quan.Q2{}, kn, Bk.Term.Lab{j}}, X})) == A.AM.walk(ds, a, e, X) : A.AW}
      {==}

def wfn.w_mat_miss(+ds: List<&2, Bk.Def>, +kk: List<&2, Word(8n)>, +a: Bk.Term, +b: Bk.Term, +e: List<&2, A.Ag>,
  q: Bk.Quan, +kn: Bool, j: List<&2, Word(8n)>, +X: List<&2, A.Ag>,
  +hq: {El.Quan.live(q) == True{} : Bool}, +hj: {Sd.Name.is_eq(j, kk) == False{} : Bool}) ->
  {A.AM.walk(ds, Bk.Term.Mat{kk, a, b}, e, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, X}) ==
   A.AM.walk(ds, b, e, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, X}) : A.AW}:
  match q:
    case Bk.Quan.Q0{}:
      K.bool.ff({A.AM.walk(ds, Bk.Term.Mat{kk, a, b}, e, Con{A.Ag{Bk.Quan.Q0{}, kn, Bk.Term.Lab{j}}, X}) ==
        A.AM.walk(ds, b, e, Con{A.Ag{Bk.Quan.Q0{}, kn, Bk.Term.Lab{j}}, X}) : A.AW}, hq)
    case Bk.Quan.Q1{}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, kk), False{}, hj) :
        {A.AM.walk.pick(_, A.AM.walk(ds, a, e, X), A.AM.walk(ds, b, e, Con{A.Ag{Bk.Quan.Q1{}, kn, Bk.Term.Lab{j}}, X})) ==
          A.AM.walk(ds, b, e, Con{A.Ag{Bk.Quan.Q1{}, kn, Bk.Term.Lab{j}}, X}) : A.AW}
      {==}
    case Bk.Quan.Q2{}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, kk), False{}, hj) :
        {A.AM.walk.pick(_, A.AM.walk(ds, a, e, X), A.AM.walk(ds, b, e, Con{A.Ag{Bk.Quan.Q2{}, kn, Bk.Term.Lab{j}}, X})) ==
          A.AM.walk(ds, b, e, Con{A.Ag{Bk.Quan.Q2{}, kn, Bk.Term.Lab{j}}, X}) : A.AW}
      {==}

# a live λ binds a nat
def wfn.w_lam(+ds: List<&2, Bk.Def>, p: Bk.Quan, +f: Bk.Term, +e: List<&2, A.Ag>, q: Bk.Quan, +k: Bool, +n: Nat,
  +X: List<&2, A.Ag>, +hq: {El.Quan.live(q) == True{} : Bool}, +hp: {U32.is_zero(Mc.Img.quan(p)) == False{} : Bool}) ->
  {A.AM.walk(ds, Bk.Term.Lam{p, f}, e, Con{A.Ag{q, k, Hp.V.nat(n)}, X}) ==
   A.AM.walk(ds, f, Con{A.Ag{q, k, Hp.V.nat(n)}, e}, X) : A.AW}:
  match p q:
    case Bk.Quan.Q0{} _:
      K.bool.tf({A.AM.walk(ds, Bk.Term.Lam{Bk.Quan.Q0{}, f}, e, Con{A.Ag{q, k, Hp.V.nat(n)}, X}) ==
        A.AM.walk(ds, f, Con{A.Ag{q, k, Hp.V.nat(n)}, e}, X) : A.AW}, hp)
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      K.bool.ff({A.AM.walk(ds, Bk.Term.Lam{Bk.Quan.Q1{}, f}, e, Con{A.Ag{Bk.Quan.Q0{}, k, Hp.V.nat(n)}, X}) ==
        A.AM.walk(ds, f, Con{A.Ag{Bk.Quan.Q0{}, k, Hp.V.nat(n)}, e}, X) : A.AW}, hq)
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      K.bool.ff({A.AM.walk(ds, Bk.Term.Lam{Bk.Quan.Q2{}, f}, e, Con{A.Ag{Bk.Quan.Q0{}, k, Hp.V.nat(n)}, X}) ==
        A.AM.walk(ds, f, Con{A.Ag{Bk.Quan.Q0{}, k, Hp.V.nat(n)}, e}, X) : A.AW}, hq)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      %Equal.sym(Bool, El.Term.is_data(Hp.V.nat(n)), True{}, Wk.wk.nat_is_data(n)) :
        {A.AM.walk.if(_, A.AM.walk(ds, f, Con{A.Ag{Bk.Quan.Q1{}, k, Hp.V.nat(n)}, e}, X)) ==
          A.AM.walk(ds, f, Con{A.Ag{Bk.Quan.Q1{}, k, Hp.V.nat(n)}, e}, X) : A.AW}
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      %Equal.sym(Bool, El.Term.is_data(Hp.V.nat(n)), True{}, Wk.wk.nat_is_data(n)) :
        {A.AM.walk.if(_, A.AM.walk(ds, f, Con{A.Ag{Bk.Quan.Q2{}, k, Hp.V.nat(n)}, e}, X)) ==
          A.AM.walk(ds, f, Con{A.Ag{Bk.Quan.Q2{}, k, Hp.V.nat(n)}, e}, X) : A.AW}
      {==}

# Name.is_eq is symmetric
def wfn.name_sym(+a: List<&2, Word(8n)>, +b: List<&2, Word(8n)>) -> {Sd.Name.is_eq(a, b) == Sd.Name.is_eq(b, a) : Bool}:
  K.bool.case(Sd.Name.is_eq(a, b), {Sd.Name.is_eq(a, b) == Sd.Name.is_eq(b, a) : Bool},
    ht => (
      +eab = Wk.wk.name_eq_ok(a, b, ht)
      %eab : {Sd.Name.is_eq(a, _) == Sd.Name.is_eq(_, a) : Bool}
      {==}),
    hf => K.bool.case(Sd.Name.is_eq(b, a), {Sd.Name.is_eq(a, b) == Sd.Name.is_eq(b, a) : Bool},
      ht2 => (
        +eba = Wk.wk.name_eq_ok(b, a, ht2)
        +hf2 = {(%eba : {Sd.Name.is_eq(a, _) == False{} : Bool}; hf) : {Sd.Name.is_eq(a, a) == False{} : Bool}}
        K.bool.tf2({Sd.Name.is_eq(a, b) == Sd.Name.is_eq(b, a) : Bool}, Sd.Name.is_eq(a, a), Wk.wk.name_eq_refl(a), hf2)),
      hf2 => Equal.trans(Bool, Sd.Name.is_eq(a, b), False{}, Sd.Name.is_eq(b, a), hf, Equal.sym(Bool, Sd.Name.is_eq(b, a), False{}, hf2))))


# Reads of the image's cells
# --------------------------

# a term whose former's tag is 11 is a Prj
def wfn.tinv_prj(t: Bk.Term, +hv: {Hp.V.tag(t) == 11 : U32}, -G: Type,
  k: @+a: Bk.Term -> @+et: {t == Bk.Term.Prj{a} : Bk.Term} -> G) -> G:
  match t:
    case Bk.Term.Var{+z0}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Var{z0}), 11, hv, {==})
    case Bk.Term.Ref{+z0}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Ref{z0}), 11, hv, {==})
    case Bk.Term.Ann{+z0, +z1}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Ann{z0, z1}), 11, hv, {==})
    case Bk.Term.Let{+z0, +z1, +z2}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Let{z0, z1, z2}), 11, hv, {==})
    case Bk.Term.Typ{+z0}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Typ{z0}), 11, hv, {==})
    case Bk.Term.Min{+z0, +z1}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Min{z0, z1}), 11, hv, {==})
    case Bk.Term.All{+z0, +z1, +z2}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.All{z0, z1, z2}), 11, hv, {==})
    case Bk.Term.Lam{+z0, +z1}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Lam{z0, z1}), 11, hv, {==})
    case Bk.Term.App{+z0, +z1, +z2}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.App{z0, z1, z2}), 11, hv, {==})
    case Bk.Term.Sig{+z0, +z1, +z2}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Sig{z0, z1, z2}), 11, hv, {==})
    case Bk.Term.Tup{+z0, +z1, +z2}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Tup{z0, z1, z2}), 11, hv, {==})
    case Bk.Term.Prj{+a}:
      k(a, {==})
    case Bk.Term.Enu{+z0}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Enu{z0}), 11, hv, {==})
    case Bk.Term.Lab{+z0}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Lab{z0}), 11, hv, {==})
    case Bk.Term.Mat{+z0, +z1, +z2}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Mat{z0, z1, z2}), 11, hv, {==})
    case Bk.Term.Efq{}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Efq{}), 11, hv, {==})
    case Bk.Term.Eql{+z0, +z1, +z2}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Eql{z0, z1, z2}), 11, hv, {==})
    case Bk.Term.Rfl{}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Rfl{}), 11, hv, {==})
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Rwt{z0, z1, z2}), 11, hv, {==})

# a term whose former's tag is 14 is a Mat
def wfn.tinv_mat(t: Bk.Term, +hv: {Hp.V.tag(t) == 14 : U32}, -G: Type,
  k: @+kk: List<&2, Word(8n)> -> @+h: Bk.Term -> @+ml: Bk.Term -> @+et: {t == Bk.Term.Mat{kk, h, ml} : Bk.Term} -> G) -> G:
  match t:
    case Bk.Term.Var{+z0}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Var{z0}), 14, hv, {==})
    case Bk.Term.Ref{+z0}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Ref{z0}), 14, hv, {==})
    case Bk.Term.Ann{+z0, +z1}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Ann{z0, z1}), 14, hv, {==})
    case Bk.Term.Let{+z0, +z1, +z2}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Let{z0, z1, z2}), 14, hv, {==})
    case Bk.Term.Typ{+z0}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Typ{z0}), 14, hv, {==})
    case Bk.Term.Min{+z0, +z1}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Min{z0, z1}), 14, hv, {==})
    case Bk.Term.All{+z0, +z1, +z2}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.All{z0, z1, z2}), 14, hv, {==})
    case Bk.Term.Lam{+z0, +z1}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Lam{z0, z1}), 14, hv, {==})
    case Bk.Term.App{+z0, +z1, +z2}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.App{z0, z1, z2}), 14, hv, {==})
    case Bk.Term.Sig{+z0, +z1, +z2}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Sig{z0, z1, z2}), 14, hv, {==})
    case Bk.Term.Tup{+z0, +z1, +z2}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Tup{z0, z1, z2}), 14, hv, {==})
    case Bk.Term.Prj{+z0}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Prj{z0}), 14, hv, {==})
    case Bk.Term.Enu{+z0}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Enu{z0}), 14, hv, {==})
    case Bk.Term.Lab{+z0}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Lab{z0}), 14, hv, {==})
    case Bk.Term.Mat{+kk, +h, +ml}:
      k(kk, h, ml, {==})
    case Bk.Term.Efq{}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Efq{}), 14, hv, {==})
    case Bk.Term.Eql{+z0, +z1, +z2}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Eql{z0, z1, z2}), 14, hv, {==})
    case Bk.Term.Rfl{}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Rfl{}), 14, hv, {==})
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Rwt{z0, z1, z2}), 14, hv, {==})

# a term whose former's tag is 7 is a Lam
def wfn.tinv_lam(t: Bk.Term, +hv: {Hp.V.tag(t) == 7 : U32}, -G: Type,
  k: @+p: Bk.Quan -> @+f: Bk.Term -> @+et: {t == Bk.Term.Lam{p, f} : Bk.Term} -> G) -> G:
  match t:
    case Bk.Term.Var{+z0}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Var{z0}), 7, hv, {==})
    case Bk.Term.Ref{+z0}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Ref{z0}), 7, hv, {==})
    case Bk.Term.Ann{+z0, +z1}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Ann{z0, z1}), 7, hv, {==})
    case Bk.Term.Let{+z0, +z1, +z2}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Let{z0, z1, z2}), 7, hv, {==})
    case Bk.Term.Typ{+z0}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Typ{z0}), 7, hv, {==})
    case Bk.Term.Min{+z0, +z1}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Min{z0, z1}), 7, hv, {==})
    case Bk.Term.All{+z0, +z1, +z2}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.All{z0, z1, z2}), 7, hv, {==})
    case Bk.Term.Lam{+p, +f}:
      k(p, f, {==})
    case Bk.Term.App{+z0, +z1, +z2}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.App{z0, z1, z2}), 7, hv, {==})
    case Bk.Term.Sig{+z0, +z1, +z2}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Sig{z0, z1, z2}), 7, hv, {==})
    case Bk.Term.Tup{+z0, +z1, +z2}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Tup{z0, z1, z2}), 7, hv, {==})
    case Bk.Term.Prj{+z0}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Prj{z0}), 7, hv, {==})
    case Bk.Term.Enu{+z0}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Enu{z0}), 7, hv, {==})
    case Bk.Term.Lab{+z0}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Lab{z0}), 7, hv, {==})
    case Bk.Term.Mat{+z0, +z1, +z2}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Mat{z0, z1, z2}), 7, hv, {==})
    case Bk.Term.Efq{}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Efq{}), 7, hv, {==})
    case Bk.Term.Eql{+z0, +z1, +z2}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Eql{z0, z1, z2}), 7, hv, {==})
    case Bk.Term.Rfl{}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Rfl{}), 7, hv, {==})
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      wfn.absurd_u32(G, Hp.V.tag(Bk.Term.Rwt{z0, z1, z2}), 7, hv, {==})


# the cell c reads as t with g levels, and its tag is 11: a Prj, read one level less deep in field 2
def wfn.rd_prj.go(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +a: Bk.Term,
  +er: {Hp.V.tm(g, x, m, c, 0n) == Some{Bk.Term.Prj{a}} : Maybe<&2, Bk.Term>},
  +htg: {Hp.Tg(m, c) == 11 : U32}, -G: Type,
  k: @+g2: Nat -> @+eg: {g == 1n+g2 : Nat} ->
    @+er2: {Hp.V.tm(g2, x, m, Hp.Fd(2n, m, c), 0n) == Some{a} : Maybe<&2, Bk.Term>} -> G) -> G:
  match g:
    case 0n:
      Wk.wk.none_ne_some(Bk.Term, G, Bk.Term.Prj{a}, er)
    case 1n+(+g2):
      +hk = {(%Equal.sym(U32, Hp.Tg(m, c), 11, htg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), Hp.V.bit(2n))) == False{} : Bool}; {==}) :
        {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), Hp.V.bit(2n))) == False{} : Bool}}
      +hd = {(%Equal.sym(U32, Hp.Tg(m, c), 11, htg) : {Bool.not(U32.is_eq(_, Mc.T.con())) && Bool.not(Nat.is_eq(2n, 3n) && Hp.V.has_aux(_)) == True{} : Bool}; {==}) :
        {Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) && Bool.not(Nat.is_eq(2n, 3n) && Hp.V.has_aux(Hp.Tg(m, c))) == True{} : Bool}}
      +ek = Hp.view.kid(g2, x, m, c, 0n, 2n, Bk.Term.Prj{a}, er, hk, hd)
      +ek2 = {(%htg : {Hp.V.tm(g2, x, m, Hp.Fd(2n, m, c), Nat.add(0n, Hs.Tbl.bind(_, 2n))) == Some{a} : Maybe<&2, Bk.Term>}; ek) :
        {Hp.V.tm(g2, x, m, Hp.Fd(2n, m, c), 0n) == Some{a} : Maybe<&2, Bk.Term>}}
      k(g2, {==}, ek2)

def wfn.rd_prj(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +t: Bk.Term,
  +er: {Hp.V.tm(g, x, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
  +htg: {Hp.Tg(m, c) == 11 : U32}, -G: Type,
  k: @+a: Bk.Term -> @+g2: Nat -> @+et: {t == Bk.Term.Prj{a} : Bk.Term} -> @+eg: {g == 1n+g2 : Nat} ->
    @+er2: {Hp.V.tm(g2, x, m, Hp.Fd(2n, m, c), 0n) == Some{a} : Maybe<&2, Bk.Term>} -> G) -> G:
  +ev = Hp.view.tag(g, x, m, c, 0n, t, er)
  +ev2 = {(%htg : {Hp.V.tag.of(_) == Hp.V.tag(t) : U32}; ev) : {Hp.V.tag.of(11) == Hp.V.tag(t) : U32}}
  wfn.tinv_prj(t, Equal.sym(U32, Hp.V.tag.of(11), Hp.V.tag(t), ev2), G,
    a => et => (
      +er1 = {(%et : {Hp.V.tm(g, x, m, c, 0n) == Some{_} : Maybe<&2, Bk.Term>}; er) : {Hp.V.tm(g, x, m, c, 0n) == Some{Bk.Term.Prj{a}} : Maybe<&2, Bk.Term>}}
      wfn.rd_prj.go(g, x, m, c, a, er1, htg, G, g2 => eg => er2 => k(a, g2, et, eg, er2))))

# the cell c reads as t with g levels, and its tag is 7: a λ, whose body reads one level less deep in field 2
def wfn.rd_lam.go(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +p: Bk.Quan, +f: Bk.Term,
  +er: {Hp.V.tm(g, x, m, c, 0n) == Some{Bk.Term.Lam{p, f}} : Maybe<&2, Bk.Term>},
  +htg: {Hp.Tg(m, c) == 7 : U32},
  +hst: {Hp.Fl(m, Hp.Fd(2n, m, c), Mc.F.static()) == True{} : Bool}, -G: Type,
  k: @+g2: Nat -> @+eg: {g == 1n+g2 : Nat} ->
    @+er2: {Hp.V.tm(g2, x, m, Hp.Fd(2n, m, c), 0n) == Some{f} : Maybe<&2, Bk.Term>} -> G) -> G:
  match g:
    case 0n:
      Wk.wk.none_ne_some(Bk.Term, G, Bk.Term.Lam{p, f}, er)
    case 1n+(+g2):
      +hk = {(%Equal.sym(U32, Hp.Tg(m, c), 7, htg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), Hp.V.bit(2n))) == False{} : Bool}; {==}) :
        {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), Hp.V.bit(2n))) == False{} : Bool}}
      +hd = {(%Equal.sym(U32, Hp.Tg(m, c), 7, htg) : {Bool.not(U32.is_eq(_, Mc.T.con())) && Bool.not(Nat.is_eq(2n, 3n) && Hp.V.has_aux(_)) == True{} : Bool}; {==}) :
        {Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) && Bool.not(Nat.is_eq(2n, 3n) && Hp.V.has_aux(Hp.Tg(m, c))) == True{} : Bool}}
      +ek = Hp.view.kid(g2, x, m, c, 0n, 2n, Bk.Term.Lam{p, f}, er, hk, hd)
      +ek2 = {(%htg : {Hp.V.tm(g2, x, m, Hp.Fd(2n, m, c), Nat.add(0n, Hs.Tbl.bind(_, 2n))) == Some{f} : Maybe<&2, Bk.Term>}; ek) :
        {Hp.V.tm(g2, x, m, Hp.Fd(2n, m, c), 1n) == Some{f} : Maybe<&2, Bk.Term>}}
      k(g2, {==}, Hp.view.static(g2, x, m, Hp.Fd(2n, m, c), 1n, 0n, f, hst, ek2))

def wfn.rd_lam(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +t: Bk.Term,
  +er: {Hp.V.tm(g, x, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
  +htg: {Hp.Tg(m, c) == 7 : U32},
  +hst: {Hp.Fl(m, Hp.Fd(2n, m, c), Mc.F.static()) == True{} : Bool}, -G: Type,
  k: @+p: Bk.Quan -> @+f: Bk.Term -> @+g2: Nat -> @+et: {t == Bk.Term.Lam{p, f} : Bk.Term} -> @+eg: {g == 1n+g2 : Nat} ->
    @+er2: {Hp.V.tm(g2, x, m, Hp.Fd(2n, m, c), 0n) == Some{f} : Maybe<&2, Bk.Term>} -> G) -> G:
  +ev = Hp.view.tag(g, x, m, c, 0n, t, er)
  +ev2 = {(%htg : {Hp.V.tag.of(_) == Hp.V.tag(t) : U32}; ev) : {Hp.V.tag.of(7) == Hp.V.tag(t) : U32}}
  wfn.tinv_lam(t, Equal.sym(U32, Hp.V.tag.of(7), Hp.V.tag(t), ev2), G,
    p => f => et => (
      +er1 = {(%et : {Hp.V.tm(g, x, m, c, 0n) == Some{_} : Maybe<&2, Bk.Term>}; er) : {Hp.V.tm(g, x, m, c, 0n) == Some{Bk.Term.Lam{p, f}} : Maybe<&2, Bk.Term>}}
      wfn.rd_lam.go(g, x, m, c, p, f, er1, htg, hst, G, g2 => eg => er2 => k(p, f, g2, et, eg, er2))))

# the cell c reads as t with g levels, and its tag is 14: a Mat, whose parts read two levels less deep in its aux cell
def wfn.rd_mat.go(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +kk: List<&2, Word(8n)>, +h: Bk.Term, +ml: Bk.Term,
  +er: {Hp.V.tm(g, x, m, c, 0n) == Some{Bk.Term.Mat{kk, h, ml}} : Maybe<&2, Bk.Term>},
  +htg: {Hp.Tg(m, c) == 14 : U32}, -G: Type,
  k: @+g2: Nat -> @+eg: {g == 2n+g2 : Nat} ->
    @+erh: {Hp.V.tm(g2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), 0n) == Some{h} : Maybe<&2, Bk.Term>} ->
    @+erm: {Hp.V.tm(g2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), 0n) == Some{ml} : Maybe<&2, Bk.Term>} -> G) -> G:
  match g:
    case 0n:
      Wk.wk.none_ne_some(Bk.Term, G, Bk.Term.Mat{kk, h, ml}, er)
    case 1n:
      +haux = {(%Equal.sym(U32, Hp.Tg(m, c), 14, htg) : {Hp.V.has_aux(_) == True{} : Bool}; {==}) : {Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool}}
      Empty.absurd(G, Hp.view.aux_deep(x, m, c, 0n, Bk.Term.Mat{kk, h, ml}, er, haux))
    case 2n+(+g2):
      +haux = {(%Equal.sym(U32, Hp.Tg(m, c), 14, htg) : {Hp.V.has_aux(_) == True{} : Bool}; {==}) : {Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool}}
      p = Hp.view.aux(g2, x, m, c, 0n, Bk.Term.Mat{kk, h, ml}, er, haux)
      RP.pr.p_eq_elim(Bool, Hp.V.aux.chk(m, Hp.Fd(3n, m, c), Mc.T.pair()), True{},
        Pair({Hp.V.tm(g2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(0n, Hs.Tbl.bind(Mc.T.pair(), 2n))) == Some{h} : Maybe<&2, Bk.Term>},
          {Hp.V.tm(g2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), 0n) == Some{ml} : Maybe<&2, Bk.Term>}), G, p,
        _ => p2 =>
          RP.pr.p_eq_elim(Maybe<&2, Bk.Term>, Hp.V.tm(g2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(0n, Hs.Tbl.bind(Mc.T.pair(), 2n))), Some{h},
            {Hp.V.tm(g2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), 0n) == Some{ml} : Maybe<&2, Bk.Term>}, G, p2,
            eh => em => k(g2, {==}, eh, em)))

def wfn.rd_mat(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +t: Bk.Term,
  +er: {Hp.V.tm(g, x, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
  +htg: {Hp.Tg(m, c) == 14 : U32}, -G: Type,
  k: @+kk: List<&2, Word(8n)> -> @+h: Bk.Term -> @+ml: Bk.Term -> @+g2: Nat ->
    @+et: {t == Bk.Term.Mat{kk, h, ml} : Bk.Term} -> @+eg: {g == 2n+g2 : Nat} ->
    @+erh: {Hp.V.tm(g2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), 0n) == Some{h} : Maybe<&2, Bk.Term>} ->
    @+erm: {Hp.V.tm(g2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), 0n) == Some{ml} : Maybe<&2, Bk.Term>} -> G) -> G:
  +ev = Hp.view.tag(g, x, m, c, 0n, t, er)
  +ev2 = {(%htg : {Hp.V.tag.of(_) == Hp.V.tag(t) : U32}; ev) : {Hp.V.tag.of(14) == Hp.V.tag(t) : U32}}
  wfn.tinv_mat(t, Equal.sym(U32, Hp.V.tag.of(14), Hp.V.tag(t), ev2), G,
    kk => h => ml => et => (
      +er1 = {(%et : {Hp.V.tm(g, x, m, c, 0n) == Some{_} : Maybe<&2, Bk.Term>}; er) : {Hp.V.tm(g, x, m, c, 0n) == Some{Bk.Term.Mat{kk, h, ml}} : Maybe<&2, Bk.Term>}}
      wfn.rd_mat.go(g, x, m, c, kk, h, ml, er1, htg, G, g2 => eg => erh => erm => k(kk, h, ml, g2, et, eg, erh, erm))))


# Machine helpers
# ---------------

def wfn.and_b(a: Bool, b: Bool) -> {U32.and(Bool.to_u32(a), Bool.to_u32(b)) == Bool.to_u32(a && b) : U32}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def wfn.ef(s: Cr.Cir.State, +RS: List<&2, U32>, +k: Nat, +ec: Cr.Cir.Expr, +c: U32,
  +he: {Cr.Cir.eval.in(True{}, ec, Wk.wk.with_regs(s, RS)) == Some{c} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(s, c) == True{} : Bool}) ->
  {Cr.Cir.eval.in(True{}, Cr.Cir.Expr.field{k, ec}, Wk.wk.with_regs(s, RS)) == Some{Hp.Fd(k, Lg.St.cells(s), c)} : Maybe<&2, U32>}:
  match s:
    case Cr.Cir.State{_, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      Wk.wk.eval_field(True{}, k, ec, Cr.Cir.State{RS, cells, free, next, first, image, pages, limit, input, out, outn}, c, he, hi)

def wfn.etg(s: Cr.Cir.State, +RS: List<&2, U32>, +ec: Cr.Cir.Expr, +c: U32,
  +he: {Cr.Cir.eval.in(True{}, ec, Wk.wk.with_regs(s, RS)) == Some{c} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(s, c) == True{} : Bool}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.tag(ec), Wk.wk.with_regs(s, RS)) == Some{Hp.Tg(Lg.St.cells(s), c)} : Maybe<&2, U32>}:
  match s:
    case Cr.Cir.State{_, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      Wk.wk.eval_tag(True{}, ec, Cr.Cir.State{RS, cells, free, next, first, image, pages, limit, input, out, outn}, c, he, hi)

def wfn.eqn(s: Cr.Cir.State, +RS: List<&2, U32>, +ec: Cr.Cir.Expr, +c: U32,
  +he: {Cr.Cir.eval.in(True{}, ec, Wk.wk.with_regs(s, RS)) == Some{c} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(s, c) == True{} : Bool}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.q(ec), Wk.wk.with_regs(s, RS)) == Some{Hp.Qn(Lg.St.cells(s), c)} : Maybe<&2, U32>}:
  match s:
    case Cr.Cir.State{_, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      Wk.wk.eval_q(True{}, ec, Cr.Cir.State{RS, cells, free, next, first, image, pages, limit, input, out, outn}, c, he, hi)

# a lone set
def wfn.set1(+funcs: List<&2, Cr.Cir.Func>, +r: Nat, +e: Cr.Cir.Expr, s: Cr.Cir.State, +RS: List<&2, U32>, +b: Nat,
  -Q: Cr.Cir.State -> Type, +v: U32,
  +he: {Cr.Cir.eval.in(True{}, e, Wk.wk.with_regs(s, RS)) == Some{v} : Maybe<&2, U32>},
  +hr: {Nat.is_lt(r, List.length(&2, U32, RS)) == True{} : Bool},
  q: Q(Wk.wk.with_regs(s, List.set(&2, U32, RS, r, v)))) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.set{r, e}, Wk.wk.with_regs(s, RS), b, Q, Lg.No):
  match s:
    case Cr.Cir.State{_, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      Wk.wk.tot_set(funcs, True{}, r, e, Cr.Cir.State{RS, cells, free, next, first, image, pages, limit, input, out, outn}, b, Q, Lg.No,
        v, he, hr, q)

# a cell of the image is a cell
def wfn.icell(+x: Hp.Cx, s: Cr.Cir.State, +cregs: List<&2, U32>, +c: U32,
  +hf: {Hp.Fix(x, Wk.wk.with_regs(s, cregs)) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(s), c) == True{} : Bool}) -> {Lg.St.is_cell(s, c) == True{} : Bool}:
  match s:
    case Cr.Cir.State{_, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      Wk.wk.fix_is_cell_img(x, Cr.Cir.State{cregs, cells, free, next, first, image, pages, limit, input, out, outn}, c, hf, himg)

# the parts of a Prj, λ and Mat cell of the image
def wfn.ch_prj(+x: Hp.Cx, +s: Cr.Cir.State, +c: U32, +a: Bk.Term,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(s), c) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, s, c, 0n), Bk.Term.Prj{a}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c), x) == True{} : Bool}, -G: Type,
  k: @+himg2: {Hp.V.img(x, Lg.St.cells(s), Hp.Fd(2n, Lg.St.cells(s), c)) == True{} : Bool} ->
    @+hat2: {Hp.V.is(Hp.V.at(x, s, Hp.Fd(2n, Lg.St.cells(s), c), 0n), a) == True{} : Bool} ->
    @+hwin2: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), Hp.Fd(2n, Lg.St.cells(s), c)), x) == True{} : Bool} -> G) -> G:
  +etg = Wk.wk.tag_of(x, s, c, Bk.Term.Prj{a}, 11, {==}, hat, {==})
  +hbit = {(%Equal.sym(U32, Hp.Tg(Lg.St.cells(s), c), 11, etg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}) :
    {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(Lg.St.cells(s), c)), 1)) == False{} : Bool}}
  +hncon = {(%Equal.sym(U32, Hp.Tg(Lg.St.cells(s), c), 11, etg) : {U32.is_eq(_, Mc.T.con()) == False{} : Bool}; {==}) :
    {U32.is_eq(Hp.Tg(Lg.St.cells(s), c), Mc.T.con()) == False{} : Bool}}
  -IM = {Hp.V.img(x, Lg.St.cells(s), Hp.Fd(2n, Lg.St.cells(s), c)) == True{} : Bool}
  -AT = {Hp.V.is(Hp.V.at(x, s, Hp.Fd(2n, Lg.St.cells(s), c), 0n), a) == True{} : Bool}
  -WN = {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), Hp.Fd(2n, Lg.St.cells(s), c)), x) == True{} : Bool}
  Wk.wk.pair_t_elim(IM, AT & WN, G, Wk.wk.img_child_2(x, s, c, Bk.Term.Prj{a}, a, h307, himg, hat, hwin, hbit, hncon, {==}),
    i1 => r => Wk.wk.pair_elim(AT, WN, G, r, i2 => i3 => k(i1, i2, i3)))

def wfn.ch_lam(+x: Hp.Cx, +s: Cr.Cir.State, +c: U32, +p: Bk.Quan, +f: Bk.Term,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(s), c) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, s, c, 0n), Bk.Term.Lam{p, f}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c), x) == True{} : Bool}, -G: Type,
  k: @+himg2: {Hp.V.img(x, Lg.St.cells(s), Hp.Fd(2n, Lg.St.cells(s), c)) == True{} : Bool} ->
    @+hat2: {Hp.V.is(Hp.V.at(x, s, Hp.Fd(2n, Lg.St.cells(s), c), 0n), f) == True{} : Bool} ->
    @+hwin2: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), Hp.Fd(2n, Lg.St.cells(s), c)), x) == True{} : Bool} -> G) -> G:
  +etg = Wk.wk.tag_of(x, s, c, Bk.Term.Lam{p, f}, 7, {==}, hat, {==})
  +hbit = {(%Equal.sym(U32, Hp.Tg(Lg.St.cells(s), c), 7, etg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}) :
    {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(Lg.St.cells(s), c)), 1)) == False{} : Bool}}
  +hncon = {(%Equal.sym(U32, Hp.Tg(Lg.St.cells(s), c), 7, etg) : {U32.is_eq(_, Mc.T.con()) == False{} : Bool}; {==}) :
    {U32.is_eq(Hp.Tg(Lg.St.cells(s), c), Mc.T.con()) == False{} : Bool}}
  -IM = {Hp.V.img(x, Lg.St.cells(s), Hp.Fd(2n, Lg.St.cells(s), c)) == True{} : Bool}
  -AT = {Hp.V.is(Hp.V.at(x, s, Hp.Fd(2n, Lg.St.cells(s), c), 0n), f) == True{} : Bool}
  -WN = {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), Hp.Fd(2n, Lg.St.cells(s), c)), x) == True{} : Bool}
  Wk.wk.pair_t_elim(IM, AT & WN, G, Wk.wk.img_child_2(x, s, c, Bk.Term.Lam{p, f}, f, h307, himg, hat, hwin, hbit, hncon, {==}),
    i1 => r => Wk.wk.pair_elim(AT, WN, G, r, i2 => i3 => k(i1, i2, i3)))

def wfn.ch_mat(+x: Hp.Cx, +s: Cr.Cir.State, +c: U32, +kk: List<&2, Word(8n)>, +h: Bk.Term, +ml: Bk.Term,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(s), c) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, s, c, 0n), Bk.Term.Mat{kk, h, ml}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c), x) == True{} : Bool}, -G: Type,
  k: @+himgp: {Hp.V.img(x, Lg.St.cells(s), Hp.Fd(3n, Lg.St.cells(s), c)) == True{} : Bool} ->
    @+himgh: {Hp.V.img(x, Lg.St.cells(s), Hp.Fd(2n, Lg.St.cells(s), Hp.Fd(3n, Lg.St.cells(s), c))) == True{} : Bool} ->
    @+hath: {Hp.V.is(Hp.V.at(x, s, Hp.Fd(2n, Lg.St.cells(s), Hp.Fd(3n, Lg.St.cells(s), c)), 0n), h) == True{} : Bool} ->
    @+hwinh: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), Hp.Fd(2n, Lg.St.cells(s), Hp.Fd(3n, Lg.St.cells(s), c))), x) == True{} : Bool} ->
    @+himgm: {Hp.V.img(x, Lg.St.cells(s), Hp.Fd(3n, Lg.St.cells(s), Hp.Fd(3n, Lg.St.cells(s), c))) == True{} : Bool} ->
    @+hatm: {Hp.V.is(Hp.V.at(x, s, Hp.Fd(3n, Lg.St.cells(s), Hp.Fd(3n, Lg.St.cells(s), c)), 0n), ml) == True{} : Bool} ->
    @+hwinm: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), Hp.Fd(3n, Lg.St.cells(s), Hp.Fd(3n, Lg.St.cells(s), c))), x) == True{} : Bool} -> G) -> G:
  +etg = Wk.wk.tag_of(x, s, c, Bk.Term.Mat{kk, h, ml}, 14, {==}, hat, {==})
  +cs = Lg.St.cells(s)
  -IP = {Hp.V.img(x, cs, Hp.Fd(3n, cs, c)) == True{} : Bool}
  -IH = {Hp.V.img(x, cs, Hp.Fd(2n, cs, Hp.Fd(3n, cs, c))) == True{} : Bool}
  -AH = {Hp.V.is(Hp.V.at(x, s, Hp.Fd(2n, cs, Hp.Fd(3n, cs, c)), 0n), h) == True{} : Bool}
  -WH = {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), cs, Hp.Fd(2n, cs, Hp.Fd(3n, cs, c))), x) == True{} : Bool}
  -IM = {Hp.V.img(x, cs, Hp.Fd(3n, cs, Hp.Fd(3n, cs, c))) == True{} : Bool}
  -AM = {Hp.V.is(Hp.V.at(x, s, Hp.Fd(3n, cs, Hp.Fd(3n, cs, c)), 0n), ml) == True{} : Bool}
  -WM = {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), cs, Hp.Fd(3n, cs, Hp.Fd(3n, cs, c))), x) == True{} : Bool}
  Wk.wk.pair_t_elim(IP, (IH & (AH & WH)) & (IM & (AM & WM)), G, Wk.wk.img_mat_aux(x, s, c, kk, h, ml, h307, himg, hat, hwin, etg),
    i0 => r => Wk.wk.pair_tt_elim(IH & (AH & WH), IM & (AM & WM), G, r,
      rh => rm => Wk.wk.pair_t_elim(IH, AH & WH, G, rh, i1 => r2 => Wk.wk.pair_elim(AH, WH, G, r2, i2 => i3 =>
        Wk.wk.pair_t_elim(IM, AM & WM, G, rm, i4 => r3 => Wk.wk.pair_elim(AM, WM, G, r3, i5 => i6 =>
          k(i0, i1, i2, i3, i4, i5, i6)))))))


# The scans of a Mat chain (register 12)
# --------------------------------------

def wfn.cond_s(lid: U32) -> Cr.Cir.Expr:
  Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(12n)), Mc.M.c(Mc.T.mat())), Mc.M.ne(Mc.M.f(2n, Mc.M.g(12n)), Mc.M.c(lid)))

def wfn.body_s() -> Cr.Cir.Stmt:
  Mc.M.set(12n, Mc.M.f(3n, Mc.M.f(3n, Mc.M.g(12n))))

def wfn.and0l(b: Bool) -> {U32.and(0, Bool.to_u32(b)) == 0 : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# a cell whose term's former has no tag K has no tag K (K below 19)
def wfn.tg_ne(+m: U32, +v: U32, +K: U32, +htg: {Hp.V.tag.of(m) == v : U32},
  +hne: {U32.is_eq(v, K) == False{} : Bool}, hK: N.Le(1n+U32.to_nat(K), 19n)) ->
  {U32.is_eq(m, K) == False{} : Bool}:
  K.bool.case(U32.is_le(19, m) && U32.is_le(m, 22),
    {U32.is_eq(m, K) == False{} : Bool},
    ht => (
      +h19 = K.bool.and_l(U32.is_le(19, m), U32.is_le(m, 22), ht)
      K.bool.case(U32.is_eq(m, K), {U32.is_eq(m, K) == False{} : Bool},
        hm => (
          +em = Wk.wk.u32_eq_ok(m, K, hm)
          +enm = Equal.cong(U32, Nat, z => U32.to_nat(z), m, K, em)
          +hle = Z.le.of(19, m, h19)
          +hleK = N.le_rw_r(19n, U32.to_nat(m), U32.to_nat(K), enm, hle)
          +hbad = N.le_trans(1n+U32.to_nat(K), 19n, U32.to_nat(K), hK, hleK)
          Empty.absurd({U32.is_eq(m, K) == False{} : Bool}, N.not_succ_le(U32.to_nat(K), hbad))),
        hf => hf)),
    hf => (
      +etm = Equal.cong(Bool, U32, z => Bool.pick(U32, z, 10, m),
        U32.is_le(19, m) && U32.is_le(m, 22), False{}, hf)
      +emv = Equal.trans(U32, m, Hp.V.tag.of(m), v, Equal.sym(U32, Hp.V.tag.of(m), m, etm), htg)
      Equal.trans(Bool, U32.is_eq(m, K), U32.is_eq(v, K), False{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, K), m, v, emv), hne)))

def wfn.tag_ne(+x: Hp.Cx, +s: Cr.Cir.State, +c: U32, +t: Bk.Term, +K: U32,
  +hat: {Hp.V.is(Hp.V.at(x, s, c, 0n), t) == True{} : Bool},
  +hne: {U32.is_eq(Hp.V.tag(t), K) == False{} : Bool}, hK: N.Le(1n+U32.to_nat(K), 19n)) ->
  {U32.is_eq(Hp.Tg(Lg.St.cells(s), c), K) == False{} : Bool}:
  +et = Wk.wk.v_is_some(Hp.V.at(x, s, c, 0n), t, hat)
  +ht = Hp.view.tag(U32.to_nat(Lg.St.next(s)), x, Lg.St.cells(s), c, 0n, t, et)
  wfn.tg_ne(Hp.Tg(Lg.St.cells(s), c), Hp.V.tag(t), K, ht, hne, hK)

# the name test of a Mat's label, as Eval writes it (the argument's label first)
def wfn.mat_lab(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +tc: U32, +k: List<&2, Word(8n)>, +h: Bk.Term, +ml: Bk.Term,
  +id: U32, +k0: List<&2, Word(8n)>,
  +etm: {Hp.V.tm(g, x, m, tc, 0n) == Some{Bk.Term.Mat{k, h, ml}} : Maybe<&2, Bk.Term>},
  +hlab: {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, m, id, k0) == True{} : Bool}) ->
  {U32.is_eq(Hp.Fd(2n, m, tc), id) == Sd.Name.is_eq(k0, k) : Bool}:
  Equal.trans(Bool, U32.is_eq(Hp.Fd(2n, m, tc), id), Sd.Name.is_eq(k, k0), Sd.Name.is_eq(k0, k),
    Wk.wk.mat_name_eq_const(g, x, m, tc, k, h, ml, id, k0, etm, hlab), wfn.name_sym(k, k0))

def wfn.sz_mat_m(+kn: List<&2, Word(8n)>, +hh: Bk.Term, +mm: Bk.Term) ->
  N.Le(Pg.Term.size(mm), Pg.Term.size(Bk.Term.Mat{kn, hh, mm})):
  N.le_succ(Pg.Term.size(mm), Nat.add(Pg.Term.size(hh), Pg.Term.size(mm)), N.le_add_l(Pg.Term.size(hh), Pg.Term.size(mm)))

def wfn.sz_mat_h(+kn: List<&2, Word(8n)>, +hh: Bk.Term, +mm: Bk.Term) ->
  N.Le(1n+Pg.Term.size(hh), Pg.Term.size(Bk.Term.Mat{kn, hh, mm})):
  N.le_add_r(Pg.Term.size(hh), Pg.Term.size(mm))

def wfn.le_2(+g: Nat) -> N.Le(g, 2n+g):
  N.le_succ(g, 1n+g, N.le_succ(g, g, N.le_refl(g)))

# the scan ends at a term that is no Mat
def wfn.scan_exit(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +s: Cr.Cir.State, +b: Nat, -Kw: Cr.Cir.State -> Type,
  +tc: U32, +ca: U32, +ce: U32, +nn: U32, +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32,
  +r11: U32, +r13: U32, +r14: U32, +r15: U32, +lid: U32, +ln: List<&2, Word(8n)>,
  +ds: List<&2, Bk.Def>, +e: List<&2, A.Ag>, +q: Bk.Quan, +kk: Bool, +ys: List<&2, A.Ag>,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hfix: {Hp.Fix(x, s) == True{} : Bool},
  +hlab: {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(s), lid, ln) == True{} : Bool},
  +h0: Bk.Term, +c0: U32, +g0: Nat,
  +hne: {U32.is_eq(Hp.V.tag(h0), 14) == False{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(s), c0) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, s, c0, 0n), h0) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c0), x) == True{} : Bool},
  +er0: {Hp.V.tm(g0, x, Lg.St.cells(s), c0, 0n) == Some{h0} : Maybe<&2, Bk.Term>},
  kno: @+c1: U32 -> @+h1: Bk.Term -> @+g1: Nat -> @+himg1: {Hp.V.img(x, Lg.St.cells(s), c1) == True{} : Bool} -> @+hat1: {Hp.V.is(Hp.V.at(x, s, c1, 0n), h1) == True{} : Bool} -> @+hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c1), x) == True{} : Bool} -> @+er1: {Hp.V.tm(g1, x, Lg.St.cells(s), c1, 0n) == Some{h1} : Maybe<&2, Bk.Term>} ->
    @+hg: N.Le(g1, g0) -> @+ew: {A.AM.walk(ds, h0, e, Con{A.Ag{q, kk, Bk.Term.Lab{ln}}, ys}) == A.AM.walk(ds, h1, e, Con{A.Ag{q, kk, Bk.Term.Lab{ln}}, ys}) : A.AW} -> @+hsz: N.Le(Pg.Term.size(h1), Pg.Term.size(h0)) ->
    @+hne: {U32.is_eq(Hp.V.tag(h1), 14) == False{} : Bool} ->
    Kw(Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, r11, c1, r13, r14, r15, 0]))) ->
  Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.cond_s(lid), wfn.body_s()),
    Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, r11, c0, r13, r14, r15, 0]), b, Kw, Lg.No):
  match s:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +RS = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, r11, c0, r13, r14, r15, 0] : List<&2, U32>}
      +st = Wk.wk.with_regs(s0, RS)
      +hic = Wk.wk.fix_is_cell_img(x, s0, c0, hfix, himg)
      +hic2 = WP.wp.cell_wr(s0, RS, c0, hic)
      +eg12 = Wk.wk.wr_g(True{}, s0, RS, 12n)
      +et = Wk.wk.eval_tag(True{}, Mc.M.g(12n), st, c0, eg12, hic2)
      +ef2 = Wk.wk.eval_field(True{}, 2n, Mc.M.g(12n), st, c0, eg12, hic2)
      +tg0 = Hp.Tg(cells, c0)
      +f20 = Hp.Fd(2n, cells, c0)
      +ha = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(12n)), Mc.M.c(Mc.T.mat()), st, tg0, 14, et, {==})
      +hb = Wk.wk.eval_op(True{}, Cr.Cir.Op.ne{}, Mc.M.f(2n, Mc.M.g(12n)), Mc.M.c(lid), st, f20, lid, ef2, {==})
      +he = Wk.wk.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.eq(Mc.M.tag(Mc.M.g(12n)), Mc.M.c(Mc.T.mat())),
        Mc.M.ne(Mc.M.f(2n, Mc.M.g(12n)), Mc.M.c(lid)), st,
        Cr.Cir.op.eval(Cr.Cir.Op.eq{}, tg0, 14), Cr.Cir.op.eval(Cr.Cir.Op.ne{}, f20, lid), ha, hb)
      +etg = wfn.tag_ne(x, s0, c0, h0, 14, hat, hne, N.toLe(1n+U32.to_nat(14), 19n, {==}))
      +hz = {(%Equal.sym(Bool, U32.is_eq(tg0, 14), False{}, etg) :
          {U32.is_zero(U32.and(Bool.to_u32(_), Bool.to_u32(U32.is_ne(f20, lid)))) == True{} : Bool};
          (%Equal.sym(U32, U32.and(0, Bool.to_u32(U32.is_ne(f20, lid))), 0, wfn.and0l(U32.is_ne(f20, lid))) :
            {U32.is_zero(_) == True{} : Bool}; {==})) :
        {U32.is_zero(U32.and(Bool.to_u32(U32.is_eq(tg0, 14)), Bool.to_u32(U32.is_ne(f20, lid)))) == True{} : Bool}}
      Lg.tot.while.done.go(funcs, True{}, wfn.cond_s(lid), wfn.body_s(), st, b, Kw, Lg.No,
        U32.and(Bool.to_u32(U32.is_eq(tg0, 14)), Bool.to_u32(U32.is_ne(f20, lid))), he, hz,
        kno(c0, h0, g0, himg, hat, hwin, er0, N.le_refl(g0), {==}, N.le_refl(Pg.Term.size(h0)), hne))

# the scan at a Mat: a hit of ln ends it; else it goes on to the other case
def wfn.scan_mat(hit: Bool, +funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +s: Cr.Cir.State, +b: Nat, -Kw: Cr.Cir.State -> Type,
  +tc: U32, +ca: U32, +ce: U32, +nn: U32, +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32,
  +r11: U32, +r13: U32, +r14: U32, +r15: U32, +lid: U32, +ln: List<&2, Word(8n)>,
  +ds: List<&2, Bk.Def>, +e: List<&2, A.Ag>, +q: Bk.Quan, +kk: Bool, +ys: List<&2, A.Ag>,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hfix: {Hp.Fix(x, s) == True{} : Bool},
  +hlab: {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(s), lid, ln) == True{} : Bool},
  +kn: List<&2, Word(8n)>, +hh: Bk.Term, +mm: Bk.Term, +c0: U32, +g0: Nat,
  +ehit: {Sd.Name.is_eq(ln, kn) == hit : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(s), c0) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, s, c0, 0n), Bk.Term.Mat{kn, hh, mm}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c0), x) == True{} : Bool},
  +er0: {Hp.V.tm(g0, x, Lg.St.cells(s), c0, 0n) == Some{Bk.Term.Mat{kn, hh, mm}} : Maybe<&2, Bk.Term>},
  kno: @+c1: U32 -> @+h1: Bk.Term -> @+g1: Nat -> @+himg1: {Hp.V.img(x, Lg.St.cells(s), c1) == True{} : Bool} -> @+hat1: {Hp.V.is(Hp.V.at(x, s, c1, 0n), h1) == True{} : Bool} -> @+hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c1), x) == True{} : Bool} -> @+er1: {Hp.V.tm(g1, x, Lg.St.cells(s), c1, 0n) == Some{h1} : Maybe<&2, Bk.Term>} ->
    @+hg: N.Le(g1, g0) -> @+ew: {A.AM.walk(ds, Bk.Term.Mat{kn, hh, mm}, e, Con{A.Ag{q, kk, Bk.Term.Lab{ln}}, ys}) == A.AM.walk(ds, h1, e, Con{A.Ag{q, kk, Bk.Term.Lab{ln}}, ys}) : A.AW} -> @+hsz: N.Le(Pg.Term.size(h1), Pg.Term.size(Bk.Term.Mat{kn, hh, mm})) ->
    @+hne: {U32.is_eq(Hp.V.tag(h1), 14) == False{} : Bool} ->
    Kw(Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, r11, c1, r13, r14, r15, 0])),
  khit: @+c1: U32 -> @+kx: List<&2, Word(8n)> -> @+hx: Bk.Term -> @+mx: Bk.Term -> @+g1: Nat -> @+himg1: {Hp.V.img(x, Lg.St.cells(s), c1) == True{} : Bool} -> @+hat1: {Hp.V.is(Hp.V.at(x, s, c1, 0n), Bk.Term.Mat{kx, hx, mx}) == True{} : Bool} -> @+hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c1), x) == True{} : Bool} -> @+er1: {Hp.V.tm(g1, x, Lg.St.cells(s), c1, 0n) == Some{Bk.Term.Mat{kx, hx, mx}} : Maybe<&2, Bk.Term>} ->
    @+hg: N.Le(g1, g0) -> @+ew: {A.AM.walk(ds, Bk.Term.Mat{kn, hh, mm}, e, Con{A.Ag{q, kk, Bk.Term.Lab{ln}}, ys}) == A.AM.walk(ds, Bk.Term.Mat{kx, hx, mx}, e, Con{A.Ag{q, kk, Bk.Term.Lab{ln}}, ys}) : A.AW} -> @+hsz: N.Le(Pg.Term.size(Bk.Term.Mat{kx, hx, mx}), Pg.Term.size(Bk.Term.Mat{kn, hh, mm})) ->
    @+ehit: {Sd.Name.is_eq(ln, kx) == True{} : Bool} -> @+etg: {Hp.Tg(Lg.St.cells(s), c1) == 14 : U32} ->
    @+ef2: {U32.is_eq(Hp.Fd(2n, Lg.St.cells(s), c1), lid) == True{} : Bool} ->
    Kw(Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, r11, c1, r13, r14, r15, 0])),
  krec: @+cm: U32 -> @+gm: Nat -> @+himgm: {Hp.V.img(x, Lg.St.cells(s), cm) == True{} : Bool} -> @+hatm: {Hp.V.is(Hp.V.at(x, s, cm, 0n), mm) == True{} : Bool} -> @+hwinm: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), cm), x) == True{} : Bool} -> @+erm: {Hp.V.tm(gm, x, Lg.St.cells(s), cm, 0n) == Some{mm} : Maybe<&2, Bk.Term>} ->
    @+hgm: N.Le(gm, g0) ->
    (@+c1: U32 -> @+h1: Bk.Term -> @+g1: Nat -> @+himg1: {Hp.V.img(x, Lg.St.cells(s), c1) == True{} : Bool} -> @+hat1: {Hp.V.is(Hp.V.at(x, s, c1, 0n), h1) == True{} : Bool} -> @+hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c1), x) == True{} : Bool} -> @+er1: {Hp.V.tm(g1, x, Lg.St.cells(s), c1, 0n) == Some{h1} : Maybe<&2, Bk.Term>} ->
    @+hg: N.Le(g1, gm) -> @+ew: {A.AM.walk(ds, mm, e, Con{A.Ag{q, kk, Bk.Term.Lab{ln}}, ys}) == A.AM.walk(ds, h1, e, Con{A.Ag{q, kk, Bk.Term.Lab{ln}}, ys}) : A.AW} -> @+hsz: N.Le(Pg.Term.size(h1), Pg.Term.size(mm)) ->
    @+hne: {U32.is_eq(Hp.V.tag(h1), 14) == False{} : Bool} ->
    Kw(Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, r11, c1, r13, r14, r15, 0]))) ->
    (@+c1: U32 -> @+kx: List<&2, Word(8n)> -> @+hx: Bk.Term -> @+mx: Bk.Term -> @+g1: Nat -> @+himg1: {Hp.V.img(x, Lg.St.cells(s), c1) == True{} : Bool} -> @+hat1: {Hp.V.is(Hp.V.at(x, s, c1, 0n), Bk.Term.Mat{kx, hx, mx}) == True{} : Bool} -> @+hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c1), x) == True{} : Bool} -> @+er1: {Hp.V.tm(g1, x, Lg.St.cells(s), c1, 0n) == Some{Bk.Term.Mat{kx, hx, mx}} : Maybe<&2, Bk.Term>} ->
    @+hg: N.Le(g1, gm) -> @+ew: {A.AM.walk(ds, mm, e, Con{A.Ag{q, kk, Bk.Term.Lab{ln}}, ys}) == A.AM.walk(ds, Bk.Term.Mat{kx, hx, mx}, e, Con{A.Ag{q, kk, Bk.Term.Lab{ln}}, ys}) : A.AW} -> @+hsz: N.Le(Pg.Term.size(Bk.Term.Mat{kx, hx, mx}), Pg.Term.size(mm)) ->
    @+ehit: {Sd.Name.is_eq(ln, kx) == True{} : Bool} -> @+etg: {Hp.Tg(Lg.St.cells(s), c1) == 14 : U32} ->
    @+ef2: {U32.is_eq(Hp.Fd(2n, Lg.St.cells(s), c1), lid) == True{} : Bool} ->
    Kw(Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, r11, c1, r13, r14, r15, 0]))) ->
    Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.cond_s(lid), wfn.body_s()),
    Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, r11, cm, r13, r14, r15, 0]), b, Kw, Lg.No)) ->
  Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.cond_s(lid), wfn.body_s()),
    Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, r11, c0, r13, r14, r15, 0]), b, Kw, Lg.No):
  match hit:
    case True{}:
      match s:
        case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
          +s0 = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
          +RS = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, r11, c0, r13, r14, r15, 0] : List<&2, U32>}
          +st = Wk.wk.with_regs(s0, RS)
          +tm = {Bk.Term.Mat{kn, hh, mm} : Bk.Term}
          +hic = Wk.wk.fix_is_cell_img(x, s0, c0, hfix, himg)
          +hic2 = WP.wp.cell_wr(s0, RS, c0, hic)
          +eg12 = Wk.wk.wr_g(True{}, s0, RS, 12n)
          +et = Wk.wk.eval_tag(True{}, Mc.M.g(12n), st, c0, eg12, hic2)
          +ef2 = Wk.wk.eval_field(True{}, 2n, Mc.M.g(12n), st, c0, eg12, hic2)
          +tg0 = Hp.Tg(cells, c0)
          +f20 = Hp.Fd(2n, cells, c0)
          +ha = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(12n)), Mc.M.c(Mc.T.mat()), st, tg0, 14, et, {==})
          +hb = Wk.wk.eval_op(True{}, Cr.Cir.Op.ne{}, Mc.M.f(2n, Mc.M.g(12n)), Mc.M.c(lid), st, f20, lid, ef2, {==})
          +he = Wk.wk.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.eq(Mc.M.tag(Mc.M.g(12n)), Mc.M.c(Mc.T.mat())),
            Mc.M.ne(Mc.M.f(2n, Mc.M.g(12n)), Mc.M.c(lid)), st,
            Cr.Cir.op.eval(Cr.Cir.Op.eq{}, tg0, 14), Cr.Cir.op.eval(Cr.Cir.Op.ne{}, f20, lid), ha, hb)
          +etg14 = Wk.wk.tag_of(x, s0, c0, tm, 14, {==}, hat, {==})
          +etgb = {(%Equal.sym(U32, tg0, 14, etg14) : {U32.is_eq(_, 14) == True{} : Bool}; {==}) : {U32.is_eq(tg0, 14) == True{} : Bool}}
          +enm = wfn.mat_lab(g0, x, cells, c0, kn, hh, mm, lid, ln, er0, hlab)
          +enm2 = Equal.trans(Bool, U32.is_eq(f20, lid), Sd.Name.is_eq(ln, kn), hit, enm, ehit)
          +hz = {(%Equal.sym(Bool, U32.is_eq(tg0, 14), True{}, etgb) :
              {U32.is_zero(U32.and(Bool.to_u32(_), Bool.to_u32(Bool.not(U32.is_eq(f20, lid))))) == True{} : Bool};
              (%Equal.sym(Bool, U32.is_eq(f20, lid), True{}, enm2) :
                {U32.is_zero(U32.and(1, Bool.to_u32(Bool.not(_)))) == True{} : Bool}; {==})) :
            {U32.is_zero(U32.and(Bool.to_u32(U32.is_eq(tg0, 14)), Bool.to_u32(Bool.not(U32.is_eq(f20, lid))))) == True{} : Bool}}
          Lg.tot.while.done.go(funcs, True{}, wfn.cond_s(lid), wfn.body_s(), st, b, Kw, Lg.No,
            U32.and(Bool.to_u32(U32.is_eq(tg0, 14)), Bool.to_u32(U32.is_ne(f20, lid))), he, hz,
            khit(c0, kn, hh, mm, g0, himg, hat, hwin, er0, N.le_refl(g0), {==}, N.le_refl(Pg.Term.size(tm)), ehit, etg14, enm2))
    case False{}:
      match s:
        case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
          +s0 = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
          +RS = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, r11, c0, r13, r14, r15, 0] : List<&2, U32>}
          +st = Wk.wk.with_regs(s0, RS)
          +tm = {Bk.Term.Mat{kn, hh, mm} : Bk.Term}
          +hic = Wk.wk.fix_is_cell_img(x, s0, c0, hfix, himg)
          +hic2 = WP.wp.cell_wr(s0, RS, c0, hic)
          +eg12 = Wk.wk.wr_g(True{}, s0, RS, 12n)
          +et = Wk.wk.eval_tag(True{}, Mc.M.g(12n), st, c0, eg12, hic2)
          +ef2 = Wk.wk.eval_field(True{}, 2n, Mc.M.g(12n), st, c0, eg12, hic2)
          +tg0 = Hp.Tg(cells, c0)
          +f20 = Hp.Fd(2n, cells, c0)
          +ha = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(12n)), Mc.M.c(Mc.T.mat()), st, tg0, 14, et, {==})
          +hb = Wk.wk.eval_op(True{}, Cr.Cir.Op.ne{}, Mc.M.f(2n, Mc.M.g(12n)), Mc.M.c(lid), st, f20, lid, ef2, {==})
          +he = Wk.wk.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.eq(Mc.M.tag(Mc.M.g(12n)), Mc.M.c(Mc.T.mat())),
            Mc.M.ne(Mc.M.f(2n, Mc.M.g(12n)), Mc.M.c(lid)), st,
            Cr.Cir.op.eval(Cr.Cir.Op.eq{}, tg0, 14), Cr.Cir.op.eval(Cr.Cir.Op.ne{}, f20, lid), ha, hb)
          +etg14 = Wk.wk.tag_of(x, s0, c0, tm, 14, {==}, hat, {==})
          +etgb = {(%Equal.sym(U32, tg0, 14, etg14) : {U32.is_eq(_, 14) == True{} : Bool}; {==}) : {U32.is_eq(tg0, 14) == True{} : Bool}}
          +enm = wfn.mat_lab(g0, x, cells, c0, kn, hh, mm, lid, ln, er0, hlab)
          +enm2 = Equal.trans(Bool, U32.is_eq(f20, lid), Sd.Name.is_eq(ln, kn), hit, enm, ehit)
          +hnz = {(%Equal.sym(Bool, U32.is_eq(tg0, 14), True{}, etgb) :
              {U32.is_zero(U32.and(Bool.to_u32(_), Bool.to_u32(Bool.not(U32.is_eq(f20, lid))))) == False{} : Bool};
              (%Equal.sym(Bool, U32.is_eq(f20, lid), False{}, enm2) :
                {U32.is_zero(U32.and(1, Bool.to_u32(Bool.not(_)))) == False{} : Bool}; {==})) :
            {U32.is_zero(U32.and(Bool.to_u32(U32.is_eq(tg0, 14)), Bool.to_u32(Bool.not(U32.is_eq(f20, lid))))) == False{} : Bool}}
          -IP = {Hp.V.img(x, cells, Hp.Fd(3n, cells, c0)) == True{} : Bool}
          -IH2 = {Hp.V.img(x, cells, Hp.Fd(2n, cells, Hp.Fd(3n, cells, c0))) == True{} : Bool} &
            ({Hp.V.is(Hp.V.at(x, s0, Hp.Fd(2n, cells, Hp.Fd(3n, cells, c0)), 0n), hh) == True{} : Bool} &
             {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(next), cells, Hp.Fd(2n, cells, Hp.Fd(3n, cells, c0))), x) == True{} : Bool})
          +p = Hp.Fd(3n, cells, c0)
          +cm = Hp.Fd(3n, cells, p)
          -IM = {Hp.V.img(x, cells, cm) == True{} : Bool}
          -AM = {Hp.V.is(Hp.V.at(x, s0, cm, 0n), mm) == True{} : Bool}
          -WM = {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(next), cells, cm), x) == True{} : Bool}
          -G = {Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.cond_s(lid), wfn.body_s()), st, b, Kw, Lg.No) : Type}
          Wk.wk.pair_t_elim(IP, IH2 & (IM & (AM & WM)), G, Wk.wk.img_mat_aux(x, s0, c0, kn, hh, mm, h307, himg, hat, hwin, etg14), himgp => hrest =>
            Wk.wk.pair_tt_elim(IH2, IM & (AM & WM), G, hrest, hh2 => hmw =>
              Wk.wk.pair_t_elim(IM, AM & WM, G, hmw, himgm => haw =>
                Wk.wk.pair_t_elim(AM, WM, G, haw, hatm => hwinm =>
                  wfn.rd_mat.go(g0, x, cells, c0, kn, hh, mm, er0, etg14, G, g2 => eg => erh => erm => (
                +hicp = WP.wp.cell_wr(s0, RS, p, Wk.wk.fix_is_cell_img(x, s0, p, hfix, himgp))
                +ef3 = Wk.wk.eval_field(True{}, 3n, Mc.M.g(12n), st, c0, eg12, hic2)
                +ef33 = Wk.wk.eval_field(True{}, 3n, Mc.M.f(3n, Mc.M.g(12n)), st, p, ef3, hicp)
                +estep = wfn.w_mat_miss(ds, kn, hh, mm, e, q, kk, ln, ys, hq, ehit)
                +hszm = wfn.sz_mat_m(kn, hh, mm)
                +hg2 = {(%Equal.sym(Nat, g0, 2n+g2, eg) : N.Le(g2, _); wfn.le_2(g2)) : N.Le(g2, g0)}
                -QW = {z => Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.cond_s(lid), wfn.body_s()), z, b, Kw, Lg.No) : Cr.Cir.State -> Type}
                tnext = krec(cm, g2, himgm, hatm, hwinm, erm, hg2,
                  c1 => h1 => g1 => hi1 => ha1 => hw1 => er1 => hg1 => ew1 => hs1 => hne1 =>
                    kno(c1, h1, g1, hi1, ha1, hw1, er1, N.le_trans(g1, g2, g0, hg1, hg2),
                      Equal.trans(A.AW, A.AM.walk(ds, tm, e, Con{A.Ag{q, kk, Bk.Term.Lab{ln}}, ys}), A.AM.walk(ds, mm, e, Con{A.Ag{q, kk, Bk.Term.Lab{ln}}, ys}), A.AM.walk(ds, h1, e, Con{A.Ag{q, kk, Bk.Term.Lab{ln}}, ys}), estep, ew1),
                      N.le_trans(Pg.Term.size(h1), Pg.Term.size(mm), Pg.Term.size(tm), hs1, hszm), hne1),
                  c1 => kn1 => hh1 => mm1 => g1 => hi1 => ha1 => hw1 => er1 => hg1 => ew1 => hs1 => eh1 => et1 => ef1 =>
                    khit(c1, kn1, hh1, mm1, g1, hi1, ha1, hw1, er1, N.le_trans(g1, g2, g0, hg1, hg2),
                      Equal.trans(A.AW, A.AM.walk(ds, tm, e, Con{A.Ag{q, kk, Bk.Term.Lab{ln}}, ys}), A.AM.walk(ds, mm, e, Con{A.Ag{q, kk, Bk.Term.Lab{ln}}, ys}), A.AM.walk(ds, Bk.Term.Mat{kn1, hh1, mm1}, e, Con{A.Ag{q, kk, Bk.Term.Lab{ln}}, ys}), estep, ew1),
                      N.le_trans(Pg.Term.size(Bk.Term.Mat{kn1, hh1, mm1}), Pg.Term.size(mm), Pg.Term.size(tm), hs1, hszm), eh1, et1, ef1))
                Lg.tot.while.step.go(funcs, True{}, wfn.cond_s(lid), wfn.body_s(), st, b, Kw, Lg.No,
                  U32.and(Bool.to_u32(U32.is_eq(tg0, 14)), Bool.to_u32(U32.is_ne(f20, lid))), he, hnz,
                  Wk.wk.set_wr1(funcs, True{}, 12n, Mc.M.f(3n, Mc.M.f(3n, Mc.M.g(12n))), s0, RS, b, QW, cm, ef33, {==}, tnext))))))))

# the scan of register 12 along the misses of a Mat chain, to the first term that is no Mat or a Mat of ln
def wfn.scan(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +s: Cr.Cir.State, +b: Nat, -Kw: Cr.Cir.State -> Type,
  +tc: U32, +ca: U32, +ce: U32, +nn: U32, +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32,
  +r11: U32, +r13: U32, +r14: U32, +r15: U32, +lid: U32, +ln: List<&2, Word(8n)>,
  +ds: List<&2, Bk.Def>, +e: List<&2, A.Ag>, +q: Bk.Quan, +kk: Bool, +ys: List<&2, A.Ag>,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hfix: {Hp.Fix(x, s) == True{} : Bool},
  +hlab: {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(s), lid, ln) == True{} : Bool},
  h0: Bk.Term, +c0: U32, +g0: Nat,
  +himg: {Hp.V.img(x, Lg.St.cells(s), c0) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, s, c0, 0n), h0) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c0), x) == True{} : Bool},
  +er0: {Hp.V.tm(g0, x, Lg.St.cells(s), c0, 0n) == Some{h0} : Maybe<&2, Bk.Term>},
  kno: @+c1: U32 -> @+h1: Bk.Term -> @+g1: Nat -> @+himg1: {Hp.V.img(x, Lg.St.cells(s), c1) == True{} : Bool} -> @+hat1: {Hp.V.is(Hp.V.at(x, s, c1, 0n), h1) == True{} : Bool} -> @+hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c1), x) == True{} : Bool} -> @+er1: {Hp.V.tm(g1, x, Lg.St.cells(s), c1, 0n) == Some{h1} : Maybe<&2, Bk.Term>} ->
    @+hg: N.Le(g1, g0) -> @+ew: {A.AM.walk(ds, h0, e, Con{A.Ag{q, kk, Bk.Term.Lab{ln}}, ys}) == A.AM.walk(ds, h1, e, Con{A.Ag{q, kk, Bk.Term.Lab{ln}}, ys}) : A.AW} -> @+hsz: N.Le(Pg.Term.size(h1), Pg.Term.size(h0)) ->
    @+hne: {U32.is_eq(Hp.V.tag(h1), 14) == False{} : Bool} ->
    Kw(Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, r11, c1, r13, r14, r15, 0])),
  khit: @+c1: U32 -> @+kx: List<&2, Word(8n)> -> @+hx: Bk.Term -> @+mx: Bk.Term -> @+g1: Nat -> @+himg1: {Hp.V.img(x, Lg.St.cells(s), c1) == True{} : Bool} -> @+hat1: {Hp.V.is(Hp.V.at(x, s, c1, 0n), Bk.Term.Mat{kx, hx, mx}) == True{} : Bool} -> @+hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c1), x) == True{} : Bool} -> @+er1: {Hp.V.tm(g1, x, Lg.St.cells(s), c1, 0n) == Some{Bk.Term.Mat{kx, hx, mx}} : Maybe<&2, Bk.Term>} ->
    @+hg: N.Le(g1, g0) -> @+ew: {A.AM.walk(ds, h0, e, Con{A.Ag{q, kk, Bk.Term.Lab{ln}}, ys}) == A.AM.walk(ds, Bk.Term.Mat{kx, hx, mx}, e, Con{A.Ag{q, kk, Bk.Term.Lab{ln}}, ys}) : A.AW} -> @+hsz: N.Le(Pg.Term.size(Bk.Term.Mat{kx, hx, mx}), Pg.Term.size(h0)) ->
    @+ehit: {Sd.Name.is_eq(ln, kx) == True{} : Bool} -> @+etg: {Hp.Tg(Lg.St.cells(s), c1) == 14 : U32} ->
    @+ef2: {U32.is_eq(Hp.Fd(2n, Lg.St.cells(s), c1), lid) == True{} : Bool} ->
    Kw(Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, r11, c1, r13, r14, r15, 0]))) ->
  Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.cond_s(lid), wfn.body_s()),
    Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, r11, c0, r13, r14, r15, 0]), b, Kw, Lg.No):
  match h0:
    case Bk.Term.Var{+a0}:
      wfn.scan_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, r11, r13, r14, r15, lid, ln, ds, e, q, kk, ys, hq, h307, hfix, hlab, Bk.Term.Var{a0}, c0, g0, {==}, himg, hat, hwin, er0, kno)
    case Bk.Term.Ref{+a0}:
      wfn.scan_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, r11, r13, r14, r15, lid, ln, ds, e, q, kk, ys, hq, h307, hfix, hlab, Bk.Term.Ref{a0}, c0, g0, {==}, himg, hat, hwin, er0, kno)
    case Bk.Term.Ann{+a0, +a1}:
      wfn.scan_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, r11, r13, r14, r15, lid, ln, ds, e, q, kk, ys, hq, h307, hfix, hlab, Bk.Term.Ann{a0, a1}, c0, g0, {==}, himg, hat, hwin, er0, kno)
    case Bk.Term.Let{+a0, +a1, +a2}:
      wfn.scan_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, r11, r13, r14, r15, lid, ln, ds, e, q, kk, ys, hq, h307, hfix, hlab, Bk.Term.Let{a0, a1, a2}, c0, g0, {==}, himg, hat, hwin, er0, kno)
    case Bk.Term.Typ{+a0}:
      wfn.scan_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, r11, r13, r14, r15, lid, ln, ds, e, q, kk, ys, hq, h307, hfix, hlab, Bk.Term.Typ{a0}, c0, g0, {==}, himg, hat, hwin, er0, kno)
    case Bk.Term.Min{+a0, +a1}:
      wfn.scan_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, r11, r13, r14, r15, lid, ln, ds, e, q, kk, ys, hq, h307, hfix, hlab, Bk.Term.Min{a0, a1}, c0, g0, {==}, himg, hat, hwin, er0, kno)
    case Bk.Term.All{+a0, +a1, +a2}:
      wfn.scan_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, r11, r13, r14, r15, lid, ln, ds, e, q, kk, ys, hq, h307, hfix, hlab, Bk.Term.All{a0, a1, a2}, c0, g0, {==}, himg, hat, hwin, er0, kno)
    case Bk.Term.Lam{+a0, +a1}:
      wfn.scan_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, r11, r13, r14, r15, lid, ln, ds, e, q, kk, ys, hq, h307, hfix, hlab, Bk.Term.Lam{a0, a1}, c0, g0, {==}, himg, hat, hwin, er0, kno)
    case Bk.Term.App{+a0, +a1, +a2}:
      wfn.scan_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, r11, r13, r14, r15, lid, ln, ds, e, q, kk, ys, hq, h307, hfix, hlab, Bk.Term.App{a0, a1, a2}, c0, g0, {==}, himg, hat, hwin, er0, kno)
    case Bk.Term.Sig{+a0, +a1, +a2}:
      wfn.scan_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, r11, r13, r14, r15, lid, ln, ds, e, q, kk, ys, hq, h307, hfix, hlab, Bk.Term.Sig{a0, a1, a2}, c0, g0, {==}, himg, hat, hwin, er0, kno)
    case Bk.Term.Tup{+a0, +a1, +a2}:
      wfn.scan_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, r11, r13, r14, r15, lid, ln, ds, e, q, kk, ys, hq, h307, hfix, hlab, Bk.Term.Tup{a0, a1, a2}, c0, g0, {==}, himg, hat, hwin, er0, kno)
    case Bk.Term.Prj{+a0}:
      wfn.scan_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, r11, r13, r14, r15, lid, ln, ds, e, q, kk, ys, hq, h307, hfix, hlab, Bk.Term.Prj{a0}, c0, g0, {==}, himg, hat, hwin, er0, kno)
    case Bk.Term.Enu{+a0}:
      wfn.scan_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, r11, r13, r14, r15, lid, ln, ds, e, q, kk, ys, hq, h307, hfix, hlab, Bk.Term.Enu{a0}, c0, g0, {==}, himg, hat, hwin, er0, kno)
    case Bk.Term.Lab{+a0}:
      wfn.scan_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, r11, r13, r14, r15, lid, ln, ds, e, q, kk, ys, hq, h307, hfix, hlab, Bk.Term.Lab{a0}, c0, g0, {==}, himg, hat, hwin, er0, kno)
    case Bk.Term.Mat{+kn, +hh, +mm}:
      wfn.scan_mat(Sd.Name.is_eq(ln, kn), funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, r11, r13, r14, r15, lid, ln, ds, e, q, kk, ys, hq, h307, hfix, hlab,
        kn, hh, mm, c0, g0, {==}, himg, hat, hwin, er0, kno, khit,
        cm => gm => hi => ha => hw => erm => hgm => kno2 => khit2 => wfn.scan(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, r11, r13, r14, r15, lid, ln, ds, e, q, kk, ys, hq, h307, hfix, hlab, mm, cm, gm, hi, ha, hw, erm, kno2, khit2))
    case Bk.Term.Efq{}:
      wfn.scan_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, r11, r13, r14, r15, lid, ln, ds, e, q, kk, ys, hq, h307, hfix, hlab, Bk.Term.Efq{}, c0, g0, {==}, himg, hat, hwin, er0, kno)
    case Bk.Term.Eql{+a0, +a1, +a2}:
      wfn.scan_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, r11, r13, r14, r15, lid, ln, ds, e, q, kk, ys, hq, h307, hfix, hlab, Bk.Term.Eql{a0, a1, a2}, c0, g0, {==}, himg, hat, hwin, er0, kno)
    case Bk.Term.Rfl{}:
      wfn.scan_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, r11, r13, r14, r15, lid, ln, ds, e, q, kk, ys, hq, h307, hfix, hlab, Bk.Term.Rfl{}, c0, g0, {==}, himg, hat, hwin, er0, kno)
    case Bk.Term.Rwt{+a0, +a1, +a2}:
      wfn.scan_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, r11, r13, r14, r15, lid, ln, ds, e, q, kk, ys, hq, h307, hfix, hlab, Bk.Term.Rwt{a0, a1, a2}, c0, g0, {==}, himg, hat, hwin, er0, kno)


# the fast path of a T.nat value (Fn.walk.prj.nat): a step, or register 16 stays 0
def wfn.fast_nat(unpack_fn: WP.wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +b8: U32, +b9: U32, +b10: U32, +b11: U32, +b12: U32, +b13: U32, +b14: U32,
  +hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(M), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M, tc, 0n), Bk.Term.Prj{h}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), tc), x) == True{} : Bool},
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Prj{h})), Wk.wk.pot(Con{A.Ag{q, k, ax}, rest}))), 2n+N) == True{} : Bool},
  +hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32},
  +hzF: {U32.is_zero(Hp.Qn(Lg.St.cells(M), ca)) == False{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)) == 21 : U32}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Mc.Fn.walk.prj.nat(),
    Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, b11, b12, b13, b14, Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0]),
    I.Cells.bytes(Hp.Cx.fi(x), N),
    s4 => Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, I.Cells.bytes(Hp.Cx.fi(x), N),
    s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
        s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
          A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), s3), Lg.No), Lg.No),
    Lg.No):
  ?TODO

