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

