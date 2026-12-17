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
import ./walk_cases.bend as WC
import ./walk_bind.bend as Wbd
import ./unpack.bend as Up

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


# The parts of Fn.walk.prj.nat
# ----------------------------

def wfn.c1() -> Cr.Cir.Expr:
  Mc.M.eq(Mc.M.g(15n), Mc.M.c(1))

def wfn.zif() -> Cr.Cir.Stmt:
  Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(12n)), Mc.M.c(Mc.T.mat())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(12n)), Mc.M.c(Mc.N.zero()))),
    Mc.M.do([Mc.M.set(11n, Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(12n)))), Mc.M.set(14n, Mc.M.add(Mc.M.g(14n), Mc.M.c(1))), Mc.M.set(15n, Mc.M.c(2))]),
    Mc.M.set(15n, Mc.M.c(3)))

def wfn.zb() -> Cr.Cir.Stmt:
  Mc.M.do([Mc.M.set(12n, Mc.M.f(2n, Mc.M.g(11n))), Mc.M.while(wfn.cond_s(Mc.N.zero()), wfn.body_s()), wfn.zif()])

def wfn.pif() -> Cr.Cir.Stmt:
  Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(12n)), Mc.M.c(Mc.T.prj())),
    Mc.M.do([Mc.M.set(11n, Mc.M.f(2n, Mc.M.g(12n))), Mc.M.set(13n, Mc.M.sub(Mc.M.g(13n), Mc.M.c(1))), Mc.M.set(14n, Mc.M.add(Mc.M.g(14n), Mc.M.c(1)))]),
    Mc.M.set(15n, Mc.M.c(3)))

def wfn.sif() -> Cr.Cir.Stmt:
  Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(12n)), Mc.M.c(Mc.T.mat())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(12n)), Mc.M.c(Mc.N.succ()))),
    Mc.M.do([Mc.M.set(12n, Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(12n)))), wfn.pif()]),
    Mc.M.set(15n, Mc.M.c(3)))

def wfn.sb() -> Cr.Cir.Stmt:
  Mc.M.do([Mc.M.set(12n, Mc.M.f(2n, Mc.M.g(11n))), Mc.M.while(wfn.cond_s(Mc.N.succ()), wfn.body_s()), wfn.sif()])

def wfn.b1() -> Cr.Cir.Stmt:
  Mc.M.if(Mc.M.ne(Mc.M.tag(Mc.M.g(11n)), Mc.M.c(Mc.T.prj())), Mc.M.set(15n, Mc.M.c(0)),
    Mc.M.if(Mc.M.eq(Mc.M.g(13n), Mc.M.c(0)), wfn.zb(), wfn.sb()))

def wfn.cw(+r: Nat) -> Cr.Cir.Expr:
  Mc.M.and(Mc.M.ne(Mc.M.g(14n), Mc.M.c(0)), Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r)), Mc.M.c(Mc.T.mat())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(Mc.N.unit()))))

def wfn.bw(+r: Nat) -> Cr.Cir.Stmt:
  Mc.M.do([Mc.M.set(r, Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(r)))), Mc.M.set(14n, Mc.M.sub(Mc.M.g(14n), Mc.M.c(1)))])

def wfn.cz() -> Cr.Cir.Stmt:
  Mc.M.do([Mc.M.set(1n, Mc.M.f(1n, Mc.M.g(5n))), Mc.M.dec(6n), Mc.M.release(5n), Mc.M.set(0n, Mc.M.g(11n)), Mc.M.set(16n, Mc.M.c(1))])

def wfn.p2() -> Cr.Cir.Stmt:
  Mc.M.do([Mc.M.while(wfn.cw(11n), wfn.bw(11n)), Mc.M.when(Mc.M.eq(Mc.M.g(14n), Mc.M.c(0)), wfn.cz())])

def wfn.c3() -> Cr.Cir.Expr:
  Mc.M.and(Mc.M.eq(Mc.M.g(15n), Mc.M.c(0)), Mc.M.and(Mc.M.ne(Mc.M.g(14n), Mc.M.c(0)),
    Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(11n)), Mc.M.c(Mc.T.lam())), Mc.M.ne(Mc.M.q(Mc.M.g(11n)), Mc.M.c(0)))))

def wfn.cl() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.if(Mc.M.eq(Mc.M.g(13n), Mc.M.c(0)), Mc.M.set(11n, Mc.M.c(Mc.I.zero())),
      Mc.M.make(11n, Mc.M.c(Mc.M.h.nat()), Mc.M.g(13n), Mc.M.c(0))),
    Mc.M.set(1n, Mc.M.f(1n, Mc.M.g(5n))),
    Mc.M.st(1n, Mc.M.g(5n), Mc.M.g(2n)),
    Mc.M.st(2n, Mc.M.g(5n), Mc.M.g(11n)),
    Mc.M.set(2n, Mc.M.g(5n)),
    Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(1))),
    Mc.M.set(0n, Mc.M.g(12n)),
    Mc.M.dec(6n),
    Mc.M.set(16n, Mc.M.c(1))])

def wfn.p3() -> Cr.Cir.Stmt:
  Mc.M.when(wfn.c3(), Mc.M.do([Mc.M.set(12n, Mc.M.f(2n, Mc.M.g(11n))), Mc.M.while(wfn.cw(12n), wfn.bw(12n)),
    Mc.M.when(Mc.M.eq(Mc.M.g(14n), Mc.M.c(0)), wfn.cl())]))

def wfn.prog() -> Cr.Cir.Stmt:
  Mc.M.do([Mc.M.set(13n, Mc.M.f(2n, Mc.M.g(6n))), Mc.M.set(11n, Mc.M.g(0n)), Mc.M.set(14n, Mc.M.c(0)), Mc.M.set(15n, Mc.M.c(1)),
    Mc.M.while(wfn.c1(), wfn.b1()), Mc.M.if(Mc.M.eq(Mc.M.g(15n), Mc.M.c(2)), wfn.p2(), wfn.p3())])

def wfn.prog_eq() -> {Mc.Fn.walk.prj.nat() == wfn.prog() : Cr.Cir.Stmt}:
  {==}


# The ends of the loops, as data
# ------------------------------

# the end of a scan: a term that is no Mat, or a Mat of ln
type wfn.SP<-x: Hp.Cx, -s: Cr.Cir.State, -tc: U32, -ca: U32, -ce: U32, -nn: U32, -wx: U32, -wq: U32, -b8: U32, -b9: U32, -b10: U32, -lid: U32, -ln: List<&2, Word(8n)>, -ds: List<&2, Bk.Def>, -e: List<&2, A.Ag>, -q: Bk.Quan, -kk: Bool, -ys: List<&2, A.Ag>, -r11: U32, -r13: U32, -r14: U32, -r15: U32, -h0: Bk.Term, -g0: Nat, -z: Cr.Cir.State> is Data:
  wfn.SP.no{c1: U32, h1: Bk.Term, g1: Nat, ez: {z == Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, r11, c1, r13, r14, r15, 0]) : Cr.Cir.State},
    himg1: {Hp.V.img(x, Lg.St.cells(s), c1) == True{} : Bool}, hat1: {Hp.V.is(Hp.V.at(x, s, c1, 0n), h1) == True{} : Bool}, hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c1), x) == True{} : Bool}, er1: {Hp.V.tm(g1, x, Lg.St.cells(s), c1, 0n) == Some{h1} : Maybe<&2, Bk.Term>},
    hg: N.Le(g1, g0), ew: {A.AM.walk(ds, h0, e, Con{A.Ag{q, kk, Bk.Term.Lab{ln}}, ys}) == A.AM.walk(ds, h1, e, Con{A.Ag{q, kk, Bk.Term.Lab{ln}}, ys}) : A.AW}, hsz: N.Le(Pg.Term.size(h1), Pg.Term.size(h0)),
    hne: {U32.is_eq(Hp.V.tag(h1), 14) == False{} : Bool}}
  wfn.SP.hit{c1: U32, kx: List<&2, Word(8n)>, hx: Bk.Term, mx: Bk.Term, g1: Nat, ez: {z == Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, r11, c1, r13, r14, r15, 0]) : Cr.Cir.State},
    himg1: {Hp.V.img(x, Lg.St.cells(s), c1) == True{} : Bool}, hat1: {Hp.V.is(Hp.V.at(x, s, c1, 0n), Bk.Term.Mat{kx, hx, mx}) == True{} : Bool}, hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c1), x) == True{} : Bool}, er1: {Hp.V.tm(g1, x, Lg.St.cells(s), c1, 0n) == Some{Bk.Term.Mat{kx, hx, mx}} : Maybe<&2, Bk.Term>},
    hg: N.Le(g1, g0), ew: {A.AM.walk(ds, h0, e, Con{A.Ag{q, kk, Bk.Term.Lab{ln}}, ys}) == A.AM.walk(ds, Bk.Term.Mat{kx, hx, mx}, e, Con{A.Ag{q, kk, Bk.Term.Lab{ln}}, ys}) : A.AW}, hsz: N.Le(Pg.Term.size(Bk.Term.Mat{kx, hx, mx}), Pg.Term.size(h0)),
    ehit: {Sd.Name.is_eq(ln, kx) == True{} : Bool}, etg: {Hp.Tg(Lg.St.cells(s), c1) == 14 : U32},
    ef2: {U32.is_eq(Hp.Fd(2n, Lg.St.cells(s), c1), lid) == True{} : Bool}}

# the end of the outer loop: no Prj (0), a Zero matched (2), or no fast path (3)
type wfn.P1<-x: Hp.Cx, -s: Cr.Cir.State, -tc: U32, -ca: U32, -ce: U32, -nn: U32, -wx: U32, -wq: U32, -b8: U32, -b9: U32, -b10: U32, -ds: List<&2, Bk.Def>, -e: List<&2, A.Ag>, -q: Bk.Quan, -k: Bool, -rest: List<&2, A.Ag>, -W0: A.AW, -S0: Nat, -z: Cr.Cir.State> is Data:
  wfn.P1.a{c1: U32, t1: Bk.Term, z12: U32, mU: U32, jU: U32, ez: {z == Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c1, z12, mU, jU, 0, 0]) : Cr.Cir.State},
    himg1: {Hp.V.img(x, Lg.St.cells(s), c1) == True{} : Bool}, hat1: {Hp.V.is(Hp.V.at(x, s, c1, 0n), t1) == True{} : Bool}, hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c1), x) == True{} : Bool}, hsz1: N.Le(Pg.Term.size(t1), S0), hw1: {W0 == A.AM.walk(ds, t1, e, Con{A.Ag{q, k, Hp.V.nat(U32.to_nat(mU))}, wfn.U(U32.to_nat(jU), q, k, rest)}) : A.AW},
    hne1: {U32.is_eq(Hp.V.tag(t1), 11) == False{} : Bool}}
  wfn.P1.b{c1: U32, t1: Bk.Term, z12: U32, mU: U32, jU: U32, ez: {z == Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c1, z12, mU, jU, 2, 0]) : Cr.Cir.State},
    himg1: {Hp.V.img(x, Lg.St.cells(s), c1) == True{} : Bool}, hat1: {Hp.V.is(Hp.V.at(x, s, c1, 0n), t1) == True{} : Bool}, hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c1), x) == True{} : Bool}, hsz1: N.Le(1n+Pg.Term.size(t1), S0), hw1: {W0 == A.AM.walk(ds, t1, e, wfn.U(U32.to_nat(jU), q, k, rest)) : A.AW}}
  wfn.P1.c{c1: U32, z12: U32, mU: U32, jU: U32, ez: {z == Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c1, z12, mU, jU, 3, 0]) : Cr.Cir.State}, himg1: {Hp.V.img(x, Lg.St.cells(s), c1) == True{} : Bool}}

# the scan, with its end as data
def wfn.scanp(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +s: Cr.Cir.State, +b: Nat,
  +tc: U32, +ca: U32, +ce: U32, +nn: U32, +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32,
  +r11: U32, +r13: U32, +r14: U32, +r15: U32, +lid: U32, +ln: List<&2, Word(8n)>,
  +ds: List<&2, Bk.Def>, +e: List<&2, A.Ag>, +q: Bk.Quan, +kk: Bool, +ys: List<&2, A.Ag>,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hfix: {Hp.Fix(x, s) == True{} : Bool},
  +hlab: {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(s), lid, ln) == True{} : Bool},
  +h0: Bk.Term, +c0: U32, +g0: Nat,
  +himg: {Hp.V.img(x, Lg.St.cells(s), c0) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, s, c0, 0n), h0) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c0), x) == True{} : Bool},
  +er0: {Hp.V.tm(g0, x, Lg.St.cells(s), c0, 0n) == Some{h0} : Maybe<&2, Bk.Term>}) ->
  Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.cond_s(lid), wfn.body_s()), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, r11, c0, r13, r14, r15, 0]), b,
    z => wfn.SP<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, lid, ln, ds, e, q, kk, ys, r11, r13, r14, r15, h0, g0, z>, Lg.No):
  wfn.scan(funcs, x, s, b, z => wfn.SP<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, lid, ln, ds, e, q, kk, ys, r11, r13, r14, r15, h0, g0, z>, tc, ca, ce, nn, wx, wq, b8, b9, b10, r11, r13, r14, r15, lid, ln, ds, e, q, kk, ys, hq, h307, hfix, hlab,
    h0, c0, g0, himg, hat, hwin, er0,
    c1 => h1 => g1 => hi => ha => hw => er => hg => ew => hsz => hne => wfn.SP.no{c1, h1, g1, {==}, hi, ha, hw, er, hg, ew, hsz, hne},
    c1 => kx => hx => mx => g1 => hi => ha => hw => er => hg => ew => hsz => eh => et => ef => wfn.SP.hit{c1, kx, hx, mx, g1, {==}, hi, ha, hw, er, hg, ew, hsz, eh, et, ef})

# Bool helpers
def wfn.eand(+st: Cr.Cir.State, +ea: Cr.Cir.Expr, +eb: Cr.Cir.Expr, +a: Bool, +b2: Bool,
  +ha: {Cr.Cir.eval.in(True{}, ea, st) == Some{Bool.to_u32(a)} : Maybe<&2, U32>},
  +hb: {Cr.Cir.eval.in(True{}, eb, st) == Some{Bool.to_u32(b2)} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.and(ea, eb), st) == Some{Bool.to_u32(a && b2)} : Maybe<&2, U32>}:
  +h = Wk.wk.eval_op(True{}, Cr.Cir.Op.and{}, ea, eb, st, Bool.to_u32(a), Bool.to_u32(b2), ha, hb)
  Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.and(ea, eb), st), Some{U32.and(Bool.to_u32(a), Bool.to_u32(b2))},
    Some{Bool.to_u32(a && b2)}, h,
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.and(Bool.to_u32(a), Bool.to_u32(b2)), Bool.to_u32(a && b2), wfn.and_b(a, b2)))

def wfn.f0(-G: Type, +gc: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +t: Bk.Term, hF: N.Le(gc, 0n),
  +er: {Hp.V.tm(gc, x, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>}) -> G:
  match gc:
    case 0n:
      Wk.wk.none_ne_some(Bk.Term, G, t, er)
    case 1n+g:
      Empty.absurd(G, hF)


# The outer loop (register 11 holds the term, 13 the nat, 14 the units)
# ---------------------------------------------------------------------

# a term that is no Prj ends the loop with 0
def wfn.w1_np(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +s: Cr.Cir.State, +b: Nat,
  +tc: U32, +ca: U32, +ce: U32, +nn: U32, +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32,
  +ds: List<&2, Bk.Def>, +e: List<&2, A.Ag>, +q: Bk.Quan, +k: Bool, +rest: List<&2, A.Ag>,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hfix: {Hp.Fix(x, s) == True{} : Bool}, -W0: A.AW, +S0: Nat,
  +z12: U32, +mU: U32, +jU: U32, +t: Bk.Term, +c: U32,
  +himg: {Hp.V.img(x, Lg.St.cells(s), c) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, s, c, 0n), t) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c), x) == True{} : Bool},
  +hsz: N.Le(Pg.Term.size(t), S0), +hw: {W0 == A.AM.walk(ds, t, e, Con{A.Ag{q, k, Hp.V.nat(U32.to_nat(mU))}, wfn.U(U32.to_nat(jU), q, k, rest)}) : A.AW},
  +hne: {U32.is_eq(Hp.V.tag(t), 11) == False{} : Bool}) ->
  Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.c1(), wfn.b1()), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, z12, mU, jU, 1, 0]), b, z => wfn.P1<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, W0, S0, z>, Lg.No):
  +RS = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, z12, mU, jU, 1, 0] : List<&2, U32>}
  +st = Wk.wk.with_regs(s, RS)
  +hic2 = Wk.wk.fix_is_cell_img(x, s, c, hfix, himg)
  +eg11 = Wk.wk.wr_g(True{}, s, RS, 11n)
  +et = wfn.etg(s, RS, Mc.M.g(11n), c, eg11, hic2)
  +tg = Hp.Tg(Lg.St.cells(s), c)
  +hne1 = Wk.wk.eval_op(True{}, Cr.Cir.Op.ne{}, Mc.M.tag(Mc.M.g(11n)), Mc.M.c(Mc.T.prj()), st, tg, 11, et, {==})
  +etg = wfn.tag_ne(x, s, c, t, 11, hat, hne, N.toLe(1n+U32.to_nat(11), 19n, {==}))
  +hnz = {(%Equal.sym(Bool, U32.is_eq(tg, 11), False{}, etg) : {U32.is_zero(Bool.to_u32(Bool.not(_))) == False{} : Bool}; {==}) :
    {U32.is_zero(Bool.to_u32(Bool.not(U32.is_eq(tg, 11)))) == False{} : Bool}}
  +RS2 = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, z12, mU, jU, 0, 0] : List<&2, U32>}
  +he15 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(15n), Mc.M.c(1), st, 1, 1, Wk.wk.wr_g(True{}, s, RS, 15n), {==})
  +he15b = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(15n), Mc.M.c(1), Wk.wk.with_regs(s, RS2), 0, 1, Wk.wk.wr_g(True{}, s, RS2, 15n), {==})
  -QW = {z => Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.c1(), wfn.b1()), z, b, z => wfn.P1<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, W0, S0, z>, Lg.No) : Cr.Cir.State -> Type}
  tdone = Lg.tot.while.done.go(funcs, True{}, wfn.c1(), wfn.b1(), Wk.wk.with_regs(s, RS2), b, z => wfn.P1<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, W0, S0, z>, Lg.No,
    Cr.Cir.op.eval(Cr.Cir.Op.eq{}, 0, 1), he15b, {==}, wfn.P1.a{c, t, z12, mU, jU, {==}, himg, hat, hwin, hsz, hw, hne})
  tset = Wk.wk.set_wr1(funcs, True{}, 15n, Mc.M.c(0), s, RS, b, QW, 0, {==}, {==}, tdone)
  tif = Wk.wk.tot_if_t(funcs, True{}, Mc.M.ne(Mc.M.tag(Mc.M.g(11n)), Mc.M.c(Mc.T.prj())), Mc.M.set(15n, Mc.M.c(0)),
    Mc.M.if(Mc.M.eq(Mc.M.g(13n), Mc.M.c(0)), wfn.zb(), wfn.sb()), st, b, QW, Lg.No,
    Cr.Cir.op.eval(Cr.Cir.Op.ne{}, tg, 11), hne1, hnz, tset)
  Lg.tot.while.step.go(funcs, True{}, wfn.c1(), wfn.b1(), st, b, z => wfn.P1<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, W0, S0, z>, Lg.No, Cr.Cir.op.eval(Cr.Cir.Op.eq{}, 1, 1), he15, {==}, tif)


# after the scan for a Zero
def wfn.w1_zpost(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +s: Cr.Cir.State, +b: Nat,
  +tc: U32, +ca: U32, +ce: U32, +nn: U32, +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32,
  +ds: List<&2, Bk.Def>, +e: List<&2, A.Ag>, +q: Bk.Quan, +k: Bool, +rest: List<&2, A.Ag>,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hfix: {Hp.Fix(x, s) == True{} : Bool}, -W0: A.AW, +S0: Nat,
  +z12: U32, +mU: U32, +jU: U32, +h0: Bk.Term, +c: U32, +g2: Nat,
  +himg: {Hp.V.img(x, Lg.St.cells(s), c) == True{} : Bool},
  +hbd: N.Le(Nat.add(1n+g2, U32.to_nat(jU)), U32.to_nat(Lg.St.next(s))), +hsz: N.Le(1n+Pg.Term.size(h0), S0),
  +hw: {W0 == A.AM.walk(ds, Bk.Term.Prj{h0}, e, Con{A.Ag{q, k, Hp.V.nat(U32.to_nat(mU))}, wfn.U(U32.to_nat(jU), q, k, rest)}) : A.AW}, +hm: {U32.is_eq(mU, 0) == True{} : Bool},
  +y: Cr.Cir.State, p: wfn.SP<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, Mc.N.zero(), Mc.Img.name.zero(), ds, e, q, k, wfn.U(1n, q, k, wfn.U(U32.to_nat(jU), q, k, rest)), c, mU, jU, 1, h0, g2, y>) ->
  Lg.Tot.go(funcs, True{}, Mc.M.do([wfn.zif()]), y, b, z => Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.c1(), wfn.b1()), z, b, z => wfn.P1<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, W0, S0, z>, Lg.No), Lg.No):
  match p:
    case wfn.SP.no{+c1, +h1, +g1, +ez, +himg1, +hat1, +hwin1, +er1, +hg, +ew, +hsz1, +hne}:
      -QW = {z => Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.c1(), wfn.b1()), z, b, z => wfn.P1<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, W0, S0, z>, Lg.No) : Cr.Cir.State -> Type}
      +RSy = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, c1, mU, jU, 1, 0] : List<&2, U32>}
      +sty = Wk.wk.with_regs(s, RSy)
      +hic1 = Wk.wk.fix_is_cell_img(x, s, c1, hfix, himg1)
      +eg12 = Wk.wk.wr_g(True{}, s, RSy, 12n)
      +et1 = wfn.etg(s, RSy, Mc.M.g(12n), c1, eg12, hic1)
      +ef1 = wfn.ef(s, RSy, 2n, Mc.M.g(12n), c1, eg12, hic1)
      +tg1 = Hp.Tg(Lg.St.cells(s), c1)
      +fd1 = Hp.Fd(2n, Lg.St.cells(s), c1)
      +ha = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(12n)), Mc.M.c(Mc.T.mat()), sty, tg1, 14, et1, {==})
      +hb = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.f(2n, Mc.M.g(12n)), Mc.M.c(Mc.N.zero()), sty, fd1, Mc.N.zero(), ef1, {==})
      +he = wfn.eand(sty, Mc.M.eq(Mc.M.tag(Mc.M.g(12n)), Mc.M.c(Mc.T.mat())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(12n)), Mc.M.c(Mc.N.zero())),
        U32.is_eq(tg1, 14), U32.is_eq(fd1, Mc.N.zero()), ha, hb)
      +etg = wfn.tag_ne(x, s, c1, h1, 14, hat1, hne, N.toLe(1n+U32.to_nat(14), 19n, {==}))
      +hz = {(%Equal.sym(Bool, U32.is_eq(tg1, 14), False{}, etg) : {U32.is_zero(Bool.to_u32(_ && U32.is_eq(fd1, Mc.N.zero()))) == True{} : Bool}; {==}) :
        {U32.is_zero(Bool.to_u32(U32.is_eq(tg1, 14) && U32.is_eq(fd1, Mc.N.zero()))) == True{} : Bool}}
      +RS3 = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, c1, mU, jU, 3, 0] : List<&2, U32>}
      +he15 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(15n), Mc.M.c(1), Wk.wk.with_regs(s, RS3), 3, 1, Wk.wk.wr_g(True{}, s, RS3, 15n), {==})
      tdone = Lg.tot.while.done.go(funcs, True{}, wfn.c1(), wfn.b1(), Wk.wk.with_regs(s, RS3), b, z => wfn.P1<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, W0, S0, z>, Lg.No,
        Cr.Cir.op.eval(Cr.Cir.Op.eq{}, 3, 1), he15, {==}, wfn.P1.c{c, c1, mU, jU, {==}, himg})
      tset = Wk.wk.set_wr1(funcs, True{}, 15n, Mc.M.c(3), s, RSy, b, QW, 3, {==}, {==}, tdone)
      tif = Wk.wk.tot_if_f(funcs, True{}, Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(12n)), Mc.M.c(Mc.T.mat())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(12n)), Mc.M.c(Mc.N.zero()))),
        Mc.M.do([Mc.M.set(11n, Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(12n)))), Mc.M.set(14n, Mc.M.add(Mc.M.g(14n), Mc.M.c(1))), Mc.M.set(15n, Mc.M.c(2))]), Mc.M.set(15n, Mc.M.c(3)), sty, b, QW, Lg.No,
        Bool.to_u32(U32.is_eq(tg1, 14) && U32.is_eq(fd1, Mc.N.zero())), he, hz, tset)
      tco = WP.wp.tot_then_nop(funcs, True{}, wfn.zif(), sty, b, QW, tif)
      WP.wp.tot_coerce(funcs, True{}, Mc.M.do([wfn.zif()]), y, sty, b, QW, Lg.No, ez, tco)

    case wfn.SP.hit{+c1, +kx, +hx, +mx, +g1, +ez, +himg1, +hat1, +hwin1, +er1, +hg, +ew, +hsz1, +ehit, +etg, +ef2}:
      -QW = {z => Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.c1(), wfn.b1()), z, b, z => wfn.P1<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, W0, S0, z>, Lg.No) : Cr.Cir.State -> Type}
      +RSy = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, c1, mU, jU, 1, 0] : List<&2, U32>}
      +sty = Wk.wk.with_regs(s, RSy)
      +hic1 = Wk.wk.fix_is_cell_img(x, s, c1, hfix, himg1)
      +eg12 = Wk.wk.wr_g(True{}, s, RSy, 12n)
      +et1 = wfn.etg(s, RSy, Mc.M.g(12n), c1, eg12, hic1)
      +ef1 = wfn.ef(s, RSy, 2n, Mc.M.g(12n), c1, eg12, hic1)
      +tg1 = Hp.Tg(Lg.St.cells(s), c1)
      +fd1 = Hp.Fd(2n, Lg.St.cells(s), c1)
      +ha = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(12n)), Mc.M.c(Mc.T.mat()), sty, tg1, 14, et1, {==})
      +hb = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.f(2n, Mc.M.g(12n)), Mc.M.c(Mc.N.zero()), sty, fd1, Mc.N.zero(), ef1, {==})
      +he = wfn.eand(sty, Mc.M.eq(Mc.M.tag(Mc.M.g(12n)), Mc.M.c(Mc.T.mat())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(12n)), Mc.M.c(Mc.N.zero())),
        U32.is_eq(tg1, 14), U32.is_eq(fd1, Mc.N.zero()), ha, hb)
      +hnz = {(%Equal.sym(U32, tg1, 14, etg) : {U32.is_zero(Bool.to_u32(U32.is_eq(_, 14) && U32.is_eq(fd1, Mc.N.zero()))) == False{} : Bool};
          (%Equal.sym(Bool, U32.is_eq(fd1, Mc.N.zero()), True{}, ef2) : {U32.is_zero(Bool.to_u32(U32.is_eq(14, 14) && _)) == False{} : Bool}; {==})) :
        {U32.is_zero(Bool.to_u32(U32.is_eq(tg1, 14) && U32.is_eq(fd1, Mc.N.zero()))) == False{} : Bool}}
      +p3 = Hp.Fd(3n, Lg.St.cells(s), c1)
      +hit = Hp.Fd(2n, Lg.St.cells(s), p3)
      +ef3 = wfn.ef(s, RSy, 3n, Mc.M.g(12n), c1, eg12, hic1)

      -GG = {Lg.Tot.go(funcs, True{}, Mc.M.do([wfn.zif()]), y, b, QW, Lg.No) : Type}
      wfn.ch_mat(x, s, c1, kx, hx, mx, h307, himg1, hat1, hwin1, GG,
        himgp => himgh => hath => hwinh => himgm => hatm => hwinm => (
          +hicp = Wk.wk.fix_is_cell_img(x, s, p3, hfix, himgp)
          +ef23 = wfn.ef(s, RSy, 2n, Mc.M.f(3n, Mc.M.g(12n)), p3, ef3, hicp)
          +J = U32.to_nat(jU)
          +hlt = N.le_trans(1n+J, 1n+Nat.add(g2, J), U32.to_nat(Lg.St.next(s)), N.le_add_l(g2, J), hbd)
          +ejn = Equal.trans(Nat, U32.to_nat(U32.add(jU, 1)), U32.to_nat(U32.inc(jU)), 1n+J,
            Equal.cong(U32, Nat, z => U32.to_nat(z), U32.add(jU, 1), U32.inc(jU), Wk.wk.u32_add_one(jU)),
            Wk.wk.u32_inc_nat_lt(jU, Lg.St.next(s), hlt))
          +em = Wk.wk.u32_eq_ok(mU, 0, hm)
          +X = wfn.U(U32.to_nat(jU), q, k, rest)
          +hw0 = {(%em : {W0 == A.AM.walk(ds, Bk.Term.Prj{h0}, e, Con{A.Ag{q, k, Hp.V.nat(U32.to_nat(_))}, X}) : A.AW}; hw) :
            {W0 == A.AM.walk(ds, Bk.Term.Prj{h0}, e, Con{A.Ag{q, k, Hp.V.nat(0n)}, X}) : A.AW}}
          +ys = wfn.U(1n, q, k, X)
          +ag = {A.Ag{q, k, Bk.Term.Lab{Mc.Img.name.zero()}} : A.Ag}
          +e2 = wfn.w_prj_zero(ds, h0, e, q, k, X, hq)
          +e4 = wfn.w_mat_hit(ds, kx, hx, mx, e, q, k, Mc.Img.name.zero(), ys, hq, ehit)
          +ew2 = Equal.trans(A.AW, W0, A.AM.walk(ds, Bk.Term.Prj{h0}, e, Con{A.Ag{q, k, Hp.V.nat(0n)}, X}),
            A.AM.walk(ds, hx, e, ys), hw0,
            Equal.trans(A.AW, A.AM.walk(ds, Bk.Term.Prj{h0}, e, Con{A.Ag{q, k, Hp.V.nat(0n)}, X}), A.AM.walk(ds, h0, e, Con{ag, ys}),
              A.AM.walk(ds, hx, e, ys), e2,
              Equal.trans(A.AW, A.AM.walk(ds, h0, e, Con{ag, ys}), A.AM.walk(ds, Bk.Term.Mat{kx, hx, mx}, e, Con{ag, ys}), A.AM.walk(ds, hx, e, ys), ew, e4)))
          +hwB = {(%Equal.sym(Nat, U32.to_nat(U32.add(jU, 1)), 1n+J, ejn) : {W0 == A.AM.walk(ds, hx, e, wfn.U(_, q, k, rest)) : A.AW}; ew2) :
            {W0 == A.AM.walk(ds, hx, e, wfn.U(U32.to_nat(U32.add(jU, 1)), q, k, rest)) : A.AW}}
          +hszB = N.le_trans(1n+Pg.Term.size(hx), Pg.Term.size(Bk.Term.Mat{kx, hx, mx}), S0, wfn.sz_mat_h(kx, hx, mx),
            N.le_trans(Pg.Term.size(Bk.Term.Mat{kx, hx, mx}), Pg.Term.size(h0), S0, hsz1, N.weaken(Pg.Term.size(h0), S0, hsz)))
          +RS3 = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, hit, c1, mU, jU, 1, 0] : List<&2, U32>}
          +RS4 = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, hit, c1, mU, U32.add(jU, 1), 1, 0] : List<&2, U32>}
          +RS5 = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, hit, c1, mU, U32.add(jU, 1), 2, 0] : List<&2, U32>}
          +he15 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(15n), Mc.M.c(1), Wk.wk.with_regs(s, RS5), 2, 1, Wk.wk.wr_g(True{}, s, RS5, 15n), {==})
          tdone = Lg.tot.while.done.go(funcs, True{}, wfn.c1(), wfn.b1(), Wk.wk.with_regs(s, RS5), b, z => wfn.P1<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, W0, S0, z>, Lg.No,
            Cr.Cir.op.eval(Cr.Cir.Op.eq{}, 2, 1), he15, {==}, wfn.P1.b{hit, hx, c1, mU, U32.add(jU, 1), {==}, himgh, hath, hwinh, hszB, hwB})
          t3 = WP.wp.set_seq_wr(funcs, True{}, 15n, Mc.M.c(2), Cr.Cir.Stmt.nop{}, s, RS4, b, QW, 2, {==}, {==},
            Wk.wk.tot_nop(funcs, True{}, Wk.wk.with_regs(s, RS5), b, QW, Lg.No, tdone))
          t2 = WP.wp.set_seq_wr(funcs, True{}, 14n, Mc.M.add(Mc.M.g(14n), Mc.M.c(1)), Mc.M.do([Mc.M.set(15n, Mc.M.c(2))]), s, RS3, b, QW,
            U32.add(jU, 1), Wk.wk.eval_op(True{}, Cr.Cir.Op.add{}, Mc.M.g(14n), Mc.M.c(1), Wk.wk.with_regs(s, RS3), jU, 1, Wk.wk.wr_g(True{}, s, RS3, 14n), {==}), {==}, t3)
          t1 = WP.wp.set_seq_wr(funcs, True{}, 11n, Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(12n))),
            Mc.M.do([Mc.M.set(14n, Mc.M.add(Mc.M.g(14n), Mc.M.c(1))), Mc.M.set(15n, Mc.M.c(2))]), s, RSy, b, QW, hit, ef23, {==}, t2)
          tif = Wk.wk.tot_if_t(funcs, True{}, Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(12n)), Mc.M.c(Mc.T.mat())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(12n)), Mc.M.c(Mc.N.zero()))), Mc.M.do([Mc.M.set(11n, Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(12n)))), Mc.M.set(14n, Mc.M.add(Mc.M.g(14n), Mc.M.c(1))), Mc.M.set(15n, Mc.M.c(2))]), Mc.M.set(15n, Mc.M.c(3)), sty, b, QW, Lg.No,
            Bool.to_u32(U32.is_eq(tg1, 14) && U32.is_eq(fd1, Mc.N.zero())), he, hnz, t1)
          tco = WP.wp.tot_then_nop(funcs, True{}, wfn.zif(), sty, b, QW, tif)
          WP.wp.tot_coerce(funcs, True{}, Mc.M.do([wfn.zif()]), y, sty, b, QW, Lg.No, ez, tco)))


# after the scan for a Succ, at a hit that is no Prj: 15 := 3
def wfn.w1_snp(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +s: Cr.Cir.State, +b: Nat,
  +tc: U32, +ca: U32, +ce: U32, +nn: U32, +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32,
  +ds: List<&2, Bk.Def>, +e: List<&2, A.Ag>, +q: Bk.Quan, +k: Bool, +rest: List<&2, A.Ag>,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hfix: {Hp.Fix(x, s) == True{} : Bool}, -W0: A.AW, +S0: Nat,
  +mU: U32, +jU: U32, +hx: Bk.Term, +c: U32, +ch: U32,
  +himg: {Hp.V.img(x, Lg.St.cells(s), c) == True{} : Bool},
  +himgh: {Hp.V.img(x, Lg.St.cells(s), ch) == True{} : Bool}, +hath: {Hp.V.is(Hp.V.at(x, s, ch, 0n), hx) == True{} : Bool},
  +hne: {U32.is_eq(Hp.V.tag(hx), 11) == False{} : Bool}) ->
  Lg.Tot.go(funcs, True{}, wfn.pif(), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, ch, mU, jU, 1, 0]), b, z => Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.c1(), wfn.b1()), z, b, z => wfn.P1<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, W0, S0, z>, Lg.No), Lg.No):
  -QW = {z => Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.c1(), wfn.b1()), z, b, z => wfn.P1<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, W0, S0, z>, Lg.No) : Cr.Cir.State -> Type}
  +RS = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, ch, mU, jU, 1, 0] : List<&2, U32>}
  +st = Wk.wk.with_regs(s, RS)
  +hic = Wk.wk.fix_is_cell_img(x, s, ch, hfix, himgh)
  +eg12 = Wk.wk.wr_g(True{}, s, RS, 12n)
  +et = wfn.etg(s, RS, Mc.M.g(12n), ch, eg12, hic)
  +tg = Hp.Tg(Lg.St.cells(s), ch)
  +he = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(12n)), Mc.M.c(Mc.T.prj()), st, tg, 11, et, {==})
  +etg = wfn.tag_ne(x, s, ch, hx, 11, hath, hne, N.toLe(1n+U32.to_nat(11), 19n, {==}))
  +hz = {(%Equal.sym(Bool, U32.is_eq(tg, 11), False{}, etg) : {U32.is_zero(Bool.to_u32(_)) == True{} : Bool}; {==}) :
    {U32.is_zero(Bool.to_u32(U32.is_eq(tg, 11))) == True{} : Bool}}
  +RS3 = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, ch, mU, jU, 3, 0] : List<&2, U32>}
  +he15 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(15n), Mc.M.c(1), Wk.wk.with_regs(s, RS3), 3, 1, Wk.wk.wr_g(True{}, s, RS3, 15n), {==})
  tdone = Lg.tot.while.done.go(funcs, True{}, wfn.c1(), wfn.b1(), Wk.wk.with_regs(s, RS3), b, z => wfn.P1<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, W0, S0, z>, Lg.No,
    Cr.Cir.op.eval(Cr.Cir.Op.eq{}, 3, 1), he15, {==}, wfn.P1.c{c, ch, mU, jU, {==}, himg})
  Wk.wk.tot_if_f(funcs, True{}, Mc.M.eq(Mc.M.tag(Mc.M.g(12n)), Mc.M.c(Mc.T.prj())), Mc.M.do([Mc.M.set(11n, Mc.M.f(2n, Mc.M.g(12n))), Mc.M.set(13n, Mc.M.sub(Mc.M.g(13n), Mc.M.c(1))), Mc.M.set(14n, Mc.M.add(Mc.M.g(14n), Mc.M.c(1)))]), Mc.M.set(15n, Mc.M.c(3)), st, b, QW, Lg.No,
    Cr.Cir.op.eval(Cr.Cir.Op.eq{}, tg, 11), he, hz, Wk.wk.set_wr1(funcs, True{}, 15n, Mc.M.c(3), s, RS, b, QW, 3, {==}, {==}, tdone))

# after the scan for a Succ, at a hit that is a Prj: the loop goes on in its body
def wfn.w1_sprj(+F2: Nat, +funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +s: Cr.Cir.State, +b: Nat,
  +tc: U32, +ca: U32, +ce: U32, +nn: U32, +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32,
  +ds: List<&2, Bk.Def>, +e: List<&2, A.Ag>, +q: Bk.Quan, +k: Bool, +rest: List<&2, A.Ag>,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hfix: {Hp.Fix(x, s) == True{} : Bool}, -W0: A.AW, +S0: Nat,
  +mU: U32, +jU: U32, +h1: Bk.Term, +c: U32, +ch: U32, +g2m: Nat,
  +himg: {Hp.V.img(x, Lg.St.cells(s), c) == True{} : Bool},
  +himgh: {Hp.V.img(x, Lg.St.cells(s), ch) == True{} : Bool},
  +hath: {Hp.V.is(Hp.V.at(x, s, ch, 0n), Bk.Term.Prj{h1}) == True{} : Bool},
  +hwinh: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), ch), x) == True{} : Bool},
  +erh: {Hp.V.tm(g2m, x, Lg.St.cells(s), ch, 0n) == Some{Bk.Term.Prj{h1}} : Maybe<&2, Bk.Term>},
  +hgF: N.Le(g2m, F2), +hb2: N.Le(Nat.add(g2m, U32.to_nat(jU)), U32.to_nat(Lg.St.next(s))), +hszx: N.Le(1n+Pg.Term.size(Bk.Term.Prj{h1}), S0),
  +hw2: {W0 == A.AM.walk(ds, Bk.Term.Prj{h1}, e, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.nat(U32.to_nat(U32.sub(mU, 1))), Bk.Term.Lab{Pg.Program.name.unit()}}}, wfn.U(U32.to_nat(jU), q, k, rest)}) : A.AW},
  krec: @+c2: U32 -> @+t2: Bk.Term -> @+g3: Nat -> @+z2: U32 -> @+m2: U32 -> @+j2: U32 -> @+himg2: {Hp.V.img(x, Lg.St.cells(s), c2) == True{} : Bool} -> @+hat2: {Hp.V.is(Hp.V.at(x, s, c2, 0n), t2) == True{} : Bool} -> @+hwin2: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c2), x) == True{} : Bool} -> @+er2: {Hp.V.tm(g3, x, Lg.St.cells(s), c2, 0n) == Some{t2} : Maybe<&2, Bk.Term>} ->
    @+hF2: N.Le(g3, F2) -> @+hbd2: N.Le(Nat.add(g3, U32.to_nat(j2)), U32.to_nat(Lg.St.next(s))) -> @+hsz2: N.Le(Pg.Term.size(t2), S0) ->
    @+hw2: {W0 == A.AM.walk(ds, t2, e, Con{A.Ag{q, k, Hp.V.nat(U32.to_nat(m2))}, wfn.U(U32.to_nat(j2), q, k, rest)}) : A.AW} -> Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.c1(), wfn.b1()), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c2, z2, m2, j2, 1, 0]), b, z => wfn.P1<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, W0, S0, z>, Lg.No)) ->
  Lg.Tot.go(funcs, True{}, wfn.pif(), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, ch, mU, jU, 1, 0]), b, z => Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.c1(), wfn.b1()), z, b, z => wfn.P1<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, W0, S0, z>, Lg.No), Lg.No):
  -QW = {z => Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.c1(), wfn.b1()), z, b, z => wfn.P1<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, W0, S0, z>, Lg.No) : Cr.Cir.State -> Type}
  -GG = {Lg.Tot.go(funcs, True{}, wfn.pif(), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, ch, mU, jU, 1, 0]), b, z => Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.c1(), wfn.b1()), z, b, z => wfn.P1<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, W0, S0, z>, Lg.No), Lg.No) : Type}
  +RS = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, ch, mU, jU, 1, 0] : List<&2, U32>}
  +st = Wk.wk.with_regs(s, RS)
  +hic = Wk.wk.fix_is_cell_img(x, s, ch, hfix, himgh)
  +eg12 = Wk.wk.wr_g(True{}, s, RS, 12n)
  +et = wfn.etg(s, RS, Mc.M.g(12n), ch, eg12, hic)
  +tg = Hp.Tg(Lg.St.cells(s), ch)
  +he = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(12n)), Mc.M.c(Mc.T.prj()), st, tg, 11, et, {==})
  +etp = Wk.wk.tag_of(x, s, ch, Bk.Term.Prj{h1}, 11, {==}, hath, {==})
  +hnz = {(%Equal.sym(U32, tg, 11, etp) : {U32.is_zero(Bool.to_u32(U32.is_eq(_, 11))) == False{} : Bool}; {==}) :
    {U32.is_zero(Bool.to_u32(U32.is_eq(tg, 11))) == False{} : Bool}}
  +cp = Hp.Fd(2n, Lg.St.cells(s), ch)
  +ef = wfn.ef(s, RS, 2n, Mc.M.g(12n), ch, eg12, hic)
  +m2 = U32.sub(mU, 1)
  +j2 = U32.add(jU, 1)
  +RSa = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, cp, ch, mU, jU, 1, 0] : List<&2, U32>}
  +RSb = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, cp, ch, m2, jU, 1, 0] : List<&2, U32>}
  +RSc = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, cp, ch, m2, j2, 1, 0] : List<&2, U32>}
  +em = Wk.wk.eval_op(True{}, Cr.Cir.Op.sub{}, Mc.M.g(13n), Mc.M.c(1), Wk.wk.with_regs(s, RSa), mU, 1, Wk.wk.wr_g(True{}, s, RSa, 13n), {==})
  +ej = Wk.wk.eval_op(True{}, Cr.Cir.Op.add{}, Mc.M.g(14n), Mc.M.c(1), Wk.wk.with_regs(s, RSb), jU, 1, Wk.wk.wr_g(True{}, s, RSb, 14n), {==})
  +J = U32.to_nat(jU)
  +ewp = Equal.trans(A.AW, W0, A.AM.walk(ds, Bk.Term.Prj{h1}, e, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.nat(U32.to_nat(U32.sub(mU, 1))), Bk.Term.Lab{Pg.Program.name.unit()}}}, wfn.U(U32.to_nat(jU), q, k, rest)}),
    A.AM.walk(ds, h1, e, Con{A.Ag{q, k, Hp.V.nat(U32.to_nat(U32.sub(mU, 1)))}, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, wfn.U(U32.to_nat(jU), q, k, rest)}}), hw2,
    wfn.w_prj_pair(ds, h1, e, q, k, Hp.V.nat(U32.to_nat(U32.sub(mU, 1))), Bk.Term.Lab{Pg.Program.name.unit()}, wfn.U(U32.to_nat(jU), q, k, rest), hq))
  wfn.ch_prj(x, s, ch, h1, h307, himgh, hath, hwinh, GG, hi2 => ha2 => hwn2 =>
    wfn.rd_prj.go(g2m, x, Lg.St.cells(s), ch, h1, erh, etp, GG, g3 => eg3 => er3 => (
      +hb3 = {(%eg3 : N.Le(Nat.add(_, J), U32.to_nat(Lg.St.next(s))); hb2) : N.Le(Nat.add(1n+g3, J), U32.to_nat(Lg.St.next(s)))}
      +hlt = N.le_trans(1n+J, 1n+Nat.add(g3, J), U32.to_nat(Lg.St.next(s)), N.le_add_l(g3, J), hb3)
      +ejn = Equal.trans(Nat, U32.to_nat(U32.add(jU, 1)), U32.to_nat(U32.inc(jU)), 1n+J,
        Equal.cong(U32, Nat, z => U32.to_nat(z), U32.add(jU, 1), U32.inc(jU), Wk.wk.u32_add_one(jU)),
        Wk.wk.u32_inc_nat_lt(jU, Lg.St.next(s), hlt))
      +hbdA = {(%Equal.sym(Nat, Nat.add(g3, 1n+J), 1n+Nat.add(g3, J), N.add_succ_r(g3, J)) : N.Le(_, U32.to_nat(Lg.St.next(s))); hb3) : N.Le(Nat.add(g3, 1n+J), U32.to_nat(Lg.St.next(s)))}
      +hbd2 = {(%Equal.sym(Nat, U32.to_nat(j2), 1n+J, ejn) : N.Le(Nat.add(g3, _), U32.to_nat(Lg.St.next(s))); hbdA) : N.Le(Nat.add(g3, U32.to_nat(j2)), U32.to_nat(Lg.St.next(s)))}
      +hg3 = {(%Equal.sym(Nat, g2m, 1n+g3, eg3) : N.Le(g3, _); N.le_succ(g3, g3, N.le_refl(g3))) : N.Le(g3, g2m)}
      +hF3 = N.le_trans(g3, g2m, F2, hg3, hgF)
      +hsz3 = N.weaken(Pg.Term.size(h1), S0, N.weaken(1n+Pg.Term.size(h1), S0, hszx))
      +hw3 = {(%Equal.sym(Nat, U32.to_nat(j2), 1n+J, ejn) :
          {W0 == A.AM.walk(ds, h1, e, Con{A.Ag{q, k, Hp.V.nat(U32.to_nat(U32.sub(mU, 1)))}, wfn.U(_, q, k, rest)}) : A.AW}; ewp) :
        {W0 == A.AM.walk(ds, h1, e, Con{A.Ag{q, k, Hp.V.nat(U32.to_nat(m2))}, wfn.U(U32.to_nat(j2), q, k, rest)}) : A.AW}}
      trec = krec(cp, h1, g3, ch, m2, j2, hi2, ha2, hwn2, er3, hF3, hbd2, hsz3, hw3)
      t3 = WP.wp.set_seq_wr(funcs, True{}, 14n, Mc.M.add(Mc.M.g(14n), Mc.M.c(1)), Cr.Cir.Stmt.nop{}, s, RSb, b, QW, j2, ej, {==},
        Wk.wk.tot_nop(funcs, True{}, Wk.wk.with_regs(s, RSc), b, QW, Lg.No, trec))
      t2 = WP.wp.set_seq_wr(funcs, True{}, 13n, Mc.M.sub(Mc.M.g(13n), Mc.M.c(1)), Mc.M.do([Mc.M.set(14n, Mc.M.add(Mc.M.g(14n), Mc.M.c(1)))]),
        s, RSa, b, QW, m2, em, {==}, t3)
      t1 = WP.wp.set_seq_wr(funcs, True{}, 11n, Mc.M.f(2n, Mc.M.g(12n)),
        Mc.M.do([Mc.M.set(13n, Mc.M.sub(Mc.M.g(13n), Mc.M.c(1))), Mc.M.set(14n, Mc.M.add(Mc.M.g(14n), Mc.M.c(1)))]), s, RS, b, QW, cp, ef, {==}, t2)
      Wk.wk.tot_if_t(funcs, True{}, Mc.M.eq(Mc.M.tag(Mc.M.g(12n)), Mc.M.c(Mc.T.prj())), Mc.M.do([Mc.M.set(11n, Mc.M.f(2n, Mc.M.g(12n))), Mc.M.set(13n, Mc.M.sub(Mc.M.g(13n), Mc.M.c(1))), Mc.M.set(14n, Mc.M.add(Mc.M.g(14n), Mc.M.c(1)))]), Mc.M.set(15n, Mc.M.c(3)), st, b, QW, Lg.No,
        Cr.Cir.op.eval(Cr.Cir.Op.eq{}, tg, 11), he, hnz, t1))))


def wfn.w1_spif(+F2: Nat, +funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +s: Cr.Cir.State, +b: Nat,
  +tc: U32, +ca: U32, +ce: U32, +nn: U32, +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32,
  +ds: List<&2, Bk.Def>, +e: List<&2, A.Ag>, +q: Bk.Quan, +k: Bool, +rest: List<&2, A.Ag>,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hfix: {Hp.Fix(x, s) == True{} : Bool}, -W0: A.AW, +S0: Nat,
  +mU: U32, +jU: U32, hx: Bk.Term, +c: U32, +ch: U32, +g2m: Nat,
  +himg: {Hp.V.img(x, Lg.St.cells(s), c) == True{} : Bool},
  +himgh: {Hp.V.img(x, Lg.St.cells(s), ch) == True{} : Bool},
  +hath: {Hp.V.is(Hp.V.at(x, s, ch, 0n), hx) == True{} : Bool},
  +hwinh: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), ch), x) == True{} : Bool},
  +erh: {Hp.V.tm(g2m, x, Lg.St.cells(s), ch, 0n) == Some{hx} : Maybe<&2, Bk.Term>},
  +hgF: N.Le(g2m, F2), +hb2: N.Le(Nat.add(g2m, U32.to_nat(jU)), U32.to_nat(Lg.St.next(s))), +hszx: N.Le(1n+Pg.Term.size(hx), S0),
  +hw2: {W0 == A.AM.walk(ds, hx, e, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.nat(U32.to_nat(U32.sub(mU, 1))), Bk.Term.Lab{Pg.Program.name.unit()}}}, wfn.U(U32.to_nat(jU), q, k, rest)}) : A.AW},
  krec: @+c2: U32 -> @+t2: Bk.Term -> @+g3: Nat -> @+z2: U32 -> @+m2: U32 -> @+j2: U32 -> @+himg2: {Hp.V.img(x, Lg.St.cells(s), c2) == True{} : Bool} -> @+hat2: {Hp.V.is(Hp.V.at(x, s, c2, 0n), t2) == True{} : Bool} -> @+hwin2: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c2), x) == True{} : Bool} -> @+er2: {Hp.V.tm(g3, x, Lg.St.cells(s), c2, 0n) == Some{t2} : Maybe<&2, Bk.Term>} ->
    @+hF2: N.Le(g3, F2) -> @+hbd2: N.Le(Nat.add(g3, U32.to_nat(j2)), U32.to_nat(Lg.St.next(s))) -> @+hsz2: N.Le(Pg.Term.size(t2), S0) ->
    @+hw2: {W0 == A.AM.walk(ds, t2, e, Con{A.Ag{q, k, Hp.V.nat(U32.to_nat(m2))}, wfn.U(U32.to_nat(j2), q, k, rest)}) : A.AW} -> Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.c1(), wfn.b1()), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c2, z2, m2, j2, 1, 0]), b, z => wfn.P1<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, W0, S0, z>, Lg.No)) ->
  Lg.Tot.go(funcs, True{}, wfn.pif(), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, ch, mU, jU, 1, 0]), b, z => Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.c1(), wfn.b1()), z, b, z => wfn.P1<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, W0, S0, z>, Lg.No), Lg.No):
  match hx:
    case Bk.Term.Var{+a0}:
      wfn.w1_snp(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, mU, jU, Bk.Term.Var{a0}, c, ch, himg, himgh, hath, {==})
    case Bk.Term.Ref{+a0}:
      wfn.w1_snp(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, mU, jU, Bk.Term.Ref{a0}, c, ch, himg, himgh, hath, {==})
    case Bk.Term.Ann{+a0, +a1}:
      wfn.w1_snp(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, mU, jU, Bk.Term.Ann{a0, a1}, c, ch, himg, himgh, hath, {==})
    case Bk.Term.Let{+a0, +a1, +a2}:
      wfn.w1_snp(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, mU, jU, Bk.Term.Let{a0, a1, a2}, c, ch, himg, himgh, hath, {==})
    case Bk.Term.Typ{+a0}:
      wfn.w1_snp(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, mU, jU, Bk.Term.Typ{a0}, c, ch, himg, himgh, hath, {==})
    case Bk.Term.Min{+a0, +a1}:
      wfn.w1_snp(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, mU, jU, Bk.Term.Min{a0, a1}, c, ch, himg, himgh, hath, {==})
    case Bk.Term.All{+a0, +a1, +a2}:
      wfn.w1_snp(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, mU, jU, Bk.Term.All{a0, a1, a2}, c, ch, himg, himgh, hath, {==})
    case Bk.Term.Lam{+a0, +a1}:
      wfn.w1_snp(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, mU, jU, Bk.Term.Lam{a0, a1}, c, ch, himg, himgh, hath, {==})
    case Bk.Term.App{+a0, +a1, +a2}:
      wfn.w1_snp(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, mU, jU, Bk.Term.App{a0, a1, a2}, c, ch, himg, himgh, hath, {==})
    case Bk.Term.Sig{+a0, +a1, +a2}:
      wfn.w1_snp(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, mU, jU, Bk.Term.Sig{a0, a1, a2}, c, ch, himg, himgh, hath, {==})
    case Bk.Term.Tup{+a0, +a1, +a2}:
      wfn.w1_snp(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, mU, jU, Bk.Term.Tup{a0, a1, a2}, c, ch, himg, himgh, hath, {==})
    case Bk.Term.Prj{+h1}:
      wfn.w1_sprj(F2, funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, mU, jU, h1, c, ch, g2m, himg, himgh, hath, hwinh, erh, hgF, hb2, hszx, hw2, krec)
    case Bk.Term.Enu{+a0}:
      wfn.w1_snp(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, mU, jU, Bk.Term.Enu{a0}, c, ch, himg, himgh, hath, {==})
    case Bk.Term.Lab{+a0}:
      wfn.w1_snp(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, mU, jU, Bk.Term.Lab{a0}, c, ch, himg, himgh, hath, {==})
    case Bk.Term.Mat{+a0, +a1, +a2}:
      wfn.w1_snp(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, mU, jU, Bk.Term.Mat{a0, a1, a2}, c, ch, himg, himgh, hath, {==})
    case Bk.Term.Efq{}:
      wfn.w1_snp(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, mU, jU, Bk.Term.Efq{}, c, ch, himg, himgh, hath, {==})
    case Bk.Term.Eql{+a0, +a1, +a2}:
      wfn.w1_snp(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, mU, jU, Bk.Term.Eql{a0, a1, a2}, c, ch, himg, himgh, hath, {==})
    case Bk.Term.Rfl{}:
      wfn.w1_snp(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, mU, jU, Bk.Term.Rfl{}, c, ch, himg, himgh, hath, {==})
    case Bk.Term.Rwt{+a0, +a1, +a2}:
      wfn.w1_snp(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, mU, jU, Bk.Term.Rwt{a0, a1, a2}, c, ch, himg, himgh, hath, {==})


# after the scan for a Succ
def wfn.w1_spost(+F2: Nat, +funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +s: Cr.Cir.State, +b: Nat,
  +tc: U32, +ca: U32, +ce: U32, +nn: U32, +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32,
  +ds: List<&2, Bk.Def>, +e: List<&2, A.Ag>, +q: Bk.Quan, +k: Bool, +rest: List<&2, A.Ag>,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hfix: {Hp.Fix(x, s) == True{} : Bool}, -W0: A.AW, +S0: Nat,
  +z12: U32, +mU: U32, +jU: U32, +h0: Bk.Term, +c: U32, +g2: Nat,
  +himg: {Hp.V.img(x, Lg.St.cells(s), c) == True{} : Bool},
  +hF: N.Le(g2, F2), +hbd: N.Le(Nat.add(1n+g2, U32.to_nat(jU)), U32.to_nat(Lg.St.next(s))), +hsz: N.Le(1n+Pg.Term.size(h0), S0),
  +hw: {W0 == A.AM.walk(ds, Bk.Term.Prj{h0}, e, Con{A.Ag{q, k, Hp.V.nat(1n+U32.to_nat(U32.sub(mU, 1)))}, wfn.U(U32.to_nat(jU), q, k, rest)}) : A.AW},
  +y: Cr.Cir.State, p: wfn.SP<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, Mc.N.succ(), Mc.Img.name.succ(), ds, e, q, k, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.nat(U32.to_nat(U32.sub(mU, 1))), Bk.Term.Lab{Pg.Program.name.unit()}}}, wfn.U(U32.to_nat(jU), q, k, rest)}, c, mU, jU, 1, h0, g2, y>,
  krec: @+c2: U32 -> @+t2: Bk.Term -> @+g3: Nat -> @+z2: U32 -> @+m2: U32 -> @+j2: U32 -> @+himg2: {Hp.V.img(x, Lg.St.cells(s), c2) == True{} : Bool} -> @+hat2: {Hp.V.is(Hp.V.at(x, s, c2, 0n), t2) == True{} : Bool} -> @+hwin2: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c2), x) == True{} : Bool} -> @+er2: {Hp.V.tm(g3, x, Lg.St.cells(s), c2, 0n) == Some{t2} : Maybe<&2, Bk.Term>} ->
    @+hF2: N.Le(g3, F2) -> @+hbd2: N.Le(Nat.add(g3, U32.to_nat(j2)), U32.to_nat(Lg.St.next(s))) -> @+hsz2: N.Le(Pg.Term.size(t2), S0) ->
    @+hw2: {W0 == A.AM.walk(ds, t2, e, Con{A.Ag{q, k, Hp.V.nat(U32.to_nat(m2))}, wfn.U(U32.to_nat(j2), q, k, rest)}) : A.AW} -> Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.c1(), wfn.b1()), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c2, z2, m2, j2, 1, 0]), b, z => wfn.P1<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, W0, S0, z>, Lg.No)) ->
  Lg.Tot.go(funcs, True{}, Mc.M.do([wfn.sif()]), y, b, z => Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.c1(), wfn.b1()), z, b, z => wfn.P1<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, W0, S0, z>, Lg.No), Lg.No):
  match p:
    case wfn.SP.no{+c1, +h1, +g1, +ez, +himg1, +hat1, +hwin1, +er1, +hg, +ew, +hsz1, +hne}:
      -QW = {z => Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.c1(), wfn.b1()), z, b, z => wfn.P1<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, W0, S0, z>, Lg.No) : Cr.Cir.State -> Type}
      +RSy = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, c1, mU, jU, 1, 0] : List<&2, U32>}
      +sty = Wk.wk.with_regs(s, RSy)
      +hic1 = Wk.wk.fix_is_cell_img(x, s, c1, hfix, himg1)
      +eg12 = Wk.wk.wr_g(True{}, s, RSy, 12n)
      +et1 = wfn.etg(s, RSy, Mc.M.g(12n), c1, eg12, hic1)
      +ef1 = wfn.ef(s, RSy, 2n, Mc.M.g(12n), c1, eg12, hic1)
      +tg1 = Hp.Tg(Lg.St.cells(s), c1)
      +fd1 = Hp.Fd(2n, Lg.St.cells(s), c1)
      +ha = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(12n)), Mc.M.c(Mc.T.mat()), sty, tg1, 14, et1, {==})
      +hb = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.f(2n, Mc.M.g(12n)), Mc.M.c(Mc.N.succ()), sty, fd1, Mc.N.succ(), ef1, {==})
      +he = wfn.eand(sty, Mc.M.eq(Mc.M.tag(Mc.M.g(12n)), Mc.M.c(Mc.T.mat())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(12n)), Mc.M.c(Mc.N.succ())),
        U32.is_eq(tg1, 14), U32.is_eq(fd1, Mc.N.succ()), ha, hb)
      +etg = wfn.tag_ne(x, s, c1, h1, 14, hat1, hne, N.toLe(1n+U32.to_nat(14), 19n, {==}))
      +hz = {(%Equal.sym(Bool, U32.is_eq(tg1, 14), False{}, etg) : {U32.is_zero(Bool.to_u32(_ && U32.is_eq(fd1, Mc.N.succ()))) == True{} : Bool}; {==}) :
        {U32.is_zero(Bool.to_u32(U32.is_eq(tg1, 14) && U32.is_eq(fd1, Mc.N.succ()))) == True{} : Bool}}
      +RS3 = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, c1, mU, jU, 3, 0] : List<&2, U32>}
      +he15 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(15n), Mc.M.c(1), Wk.wk.with_regs(s, RS3), 3, 1, Wk.wk.wr_g(True{}, s, RS3, 15n), {==})
      tdone = Lg.tot.while.done.go(funcs, True{}, wfn.c1(), wfn.b1(), Wk.wk.with_regs(s, RS3), b, z => wfn.P1<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, W0, S0, z>, Lg.No,
        Cr.Cir.op.eval(Cr.Cir.Op.eq{}, 3, 1), he15, {==}, wfn.P1.c{c, c1, mU, jU, {==}, himg})
      tset = Wk.wk.set_wr1(funcs, True{}, 15n, Mc.M.c(3), s, RSy, b, QW, 3, {==}, {==}, tdone)
      tif = Wk.wk.tot_if_f(funcs, True{}, Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(12n)), Mc.M.c(Mc.T.mat())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(12n)), Mc.M.c(Mc.N.succ()))),
        Mc.M.do([Mc.M.set(12n, Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(12n)))), wfn.pif()]), Mc.M.set(15n, Mc.M.c(3)), sty, b, QW, Lg.No,
        Bool.to_u32(U32.is_eq(tg1, 14) && U32.is_eq(fd1, Mc.N.succ())), he, hz, tset)
      tco = WP.wp.tot_then_nop(funcs, True{}, wfn.sif(), sty, b, QW, tif)
      WP.wp.tot_coerce(funcs, True{}, Mc.M.do([wfn.sif()]), y, sty, b, QW, Lg.No, ez, tco)

    case wfn.SP.hit{+c1, +kx, +hx, +mx, +g1, +ez, +himg1, +hat1, +hwin1, +er1, +hg, +ew, +hsz1, +ehit, +etg, +ef2}:
      -QW = {z => Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.c1(), wfn.b1()), z, b, z => wfn.P1<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, W0, S0, z>, Lg.No) : Cr.Cir.State -> Type}
      +RSy = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, c1, mU, jU, 1, 0] : List<&2, U32>}
      +sty = Wk.wk.with_regs(s, RSy)
      +hic1 = Wk.wk.fix_is_cell_img(x, s, c1, hfix, himg1)
      +eg12 = Wk.wk.wr_g(True{}, s, RSy, 12n)
      +et1 = wfn.etg(s, RSy, Mc.M.g(12n), c1, eg12, hic1)
      +ef1 = wfn.ef(s, RSy, 2n, Mc.M.g(12n), c1, eg12, hic1)
      +tg1 = Hp.Tg(Lg.St.cells(s), c1)
      +fd1 = Hp.Fd(2n, Lg.St.cells(s), c1)
      +ha = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(12n)), Mc.M.c(Mc.T.mat()), sty, tg1, 14, et1, {==})
      +hb = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.f(2n, Mc.M.g(12n)), Mc.M.c(Mc.N.succ()), sty, fd1, Mc.N.succ(), ef1, {==})
      +he = wfn.eand(sty, Mc.M.eq(Mc.M.tag(Mc.M.g(12n)), Mc.M.c(Mc.T.mat())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(12n)), Mc.M.c(Mc.N.succ())),
        U32.is_eq(tg1, 14), U32.is_eq(fd1, Mc.N.succ()), ha, hb)
      +hnz = {(%Equal.sym(U32, tg1, 14, etg) : {U32.is_zero(Bool.to_u32(U32.is_eq(_, 14) && U32.is_eq(fd1, Mc.N.succ()))) == False{} : Bool};
          (%Equal.sym(Bool, U32.is_eq(fd1, Mc.N.succ()), True{}, ef2) : {U32.is_zero(Bool.to_u32(U32.is_eq(14, 14) && _)) == False{} : Bool}; {==})) :
        {U32.is_zero(Bool.to_u32(U32.is_eq(tg1, 14) && U32.is_eq(fd1, Mc.N.succ()))) == False{} : Bool}}
      +p3 = Hp.Fd(3n, Lg.St.cells(s), c1)
      +hit = Hp.Fd(2n, Lg.St.cells(s), p3)
      +ef3 = wfn.ef(s, RSy, 3n, Mc.M.g(12n), c1, eg12, hic1)

      -GG = {Lg.Tot.go(funcs, True{}, Mc.M.do([wfn.sif()]), y, b, QW, Lg.No) : Type}
      wfn.ch_mat(x, s, c1, kx, hx, mx, h307, himg1, hat1, hwin1, GG,
        himgp => himgh => hath => hwinh => himgm => hatm => hwinm =>
        wfn.rd_mat.go(g1, x, Lg.St.cells(s), c1, kx, hx, mx, er1, etg, GG, g2m => eg1 => erh => erm => (
          +hicp = Wk.wk.fix_is_cell_img(x, s, p3, hfix, himgp)
          +ef23 = wfn.ef(s, RSy, 2n, Mc.M.f(3n, Mc.M.g(12n)), p3, ef3, hicp)
          +J = U32.to_nat(jU)
          +ag = {A.Ag{q, k, Bk.Term.Lab{Mc.Img.name.succ()}} : A.Ag}
          +e2 = wfn.w_prj_succ(ds, h0, e, q, k, U32.to_nat(U32.sub(mU, 1)), wfn.U(U32.to_nat(jU), q, k, rest), hq)
          +e4 = wfn.w_mat_hit(ds, kx, hx, mx, e, q, k, Mc.Img.name.succ(), Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.nat(U32.to_nat(U32.sub(mU, 1))), Bk.Term.Lab{Pg.Program.name.unit()}}}, wfn.U(U32.to_nat(jU), q, k, rest)}, hq, ehit)
          +hw2 = Equal.trans(A.AW, W0, A.AM.walk(ds, Bk.Term.Prj{h0}, e, Con{A.Ag{q, k, Hp.V.nat(1n+U32.to_nat(U32.sub(mU, 1)))}, wfn.U(U32.to_nat(jU), q, k, rest)}),
            A.AM.walk(ds, hx, e, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.nat(U32.to_nat(U32.sub(mU, 1))), Bk.Term.Lab{Pg.Program.name.unit()}}}, wfn.U(U32.to_nat(jU), q, k, rest)}), hw,
            Equal.trans(A.AW, A.AM.walk(ds, Bk.Term.Prj{h0}, e, Con{A.Ag{q, k, Hp.V.nat(1n+U32.to_nat(U32.sub(mU, 1)))}, wfn.U(U32.to_nat(jU), q, k, rest)}), A.AM.walk(ds, h0, e, Con{ag, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.nat(U32.to_nat(U32.sub(mU, 1))), Bk.Term.Lab{Pg.Program.name.unit()}}}, wfn.U(U32.to_nat(jU), q, k, rest)}}),
              A.AM.walk(ds, hx, e, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.nat(U32.to_nat(U32.sub(mU, 1))), Bk.Term.Lab{Pg.Program.name.unit()}}}, wfn.U(U32.to_nat(jU), q, k, rest)}), e2,
              Equal.trans(A.AW, A.AM.walk(ds, h0, e, Con{ag, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.nat(U32.to_nat(U32.sub(mU, 1))), Bk.Term.Lab{Pg.Program.name.unit()}}}, wfn.U(U32.to_nat(jU), q, k, rest)}}), A.AM.walk(ds, Bk.Term.Mat{kx, hx, mx}, e, Con{ag, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.nat(U32.to_nat(U32.sub(mU, 1))), Bk.Term.Lab{Pg.Program.name.unit()}}}, wfn.U(U32.to_nat(jU), q, k, rest)}}), A.AM.walk(ds, hx, e, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.nat(U32.to_nat(U32.sub(mU, 1))), Bk.Term.Lab{Pg.Program.name.unit()}}}, wfn.U(U32.to_nat(jU), q, k, rest)}), ew, e4)))
          +hgm = {(%Equal.sym(Nat, g1, 2n+g2m, eg1) : N.Le(g2m, _); wfn.le_2(g2m)) : N.Le(g2m, g1)}
          +hle = N.le_trans(g2m, g1, g2, hgm, hg)
          +hgF = N.le_trans(g2m, g2, F2, hle, hF)
          +hb2 = N.le_trans(Nat.add(g2m, J), Nat.add(1n+g2, J), U32.to_nat(Lg.St.next(s)),
            N.add_mono(g2m, 1n+g2, J, J, N.le_succ(g2m, g2, hle), N.le_refl(J)), hbd)
          +hszx = N.le_trans(1n+Pg.Term.size(hx), Pg.Term.size(Bk.Term.Mat{kx, hx, mx}), S0, wfn.sz_mat_h(kx, hx, mx),
            N.le_trans(Pg.Term.size(Bk.Term.Mat{kx, hx, mx}), Pg.Term.size(h0), S0, hsz1, N.weaken(Pg.Term.size(h0), S0, hsz)))
          +RSh = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, hit, mU, jU, 1, 0] : List<&2, U32>}
          tp = wfn.w1_spif(F2, funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, mU, jU, hx, c, hit, g2m, himg, himgh, hath, hwinh, erh, hgF, hb2, hszx, hw2, krec)
          t1 = WP.wp.set_seq_wr(funcs, True{}, 12n, Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(12n))), Mc.M.do([wfn.pif()]), s, RSy, b, QW, hit, ef23, {==},
            WP.wp.tot_then_nop(funcs, True{}, wfn.pif(), Wk.wk.with_regs(s, RSh), b, QW, tp))
          tif = Wk.wk.tot_if_t(funcs, True{}, Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(12n)), Mc.M.c(Mc.T.mat())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(12n)), Mc.M.c(Mc.N.succ()))), Mc.M.do([Mc.M.set(12n, Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(12n)))), wfn.pif()]), Mc.M.set(15n, Mc.M.c(3)), sty, b, QW, Lg.No,
            Bool.to_u32(U32.is_eq(tg1, 14) && U32.is_eq(fd1, Mc.N.succ())), he, hnz, t1)
          tco = WP.wp.tot_then_nop(funcs, True{}, wfn.sif(), sty, b, QW, tif)
          WP.wp.tot_coerce(funcs, True{}, Mc.M.do([wfn.sif()]), y, sty, b, QW, Lg.No, ez, tco))))


def wfn.w1_z(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +s: Cr.Cir.State, +b: Nat,
  +tc: U32, +ca: U32, +ce: U32, +nn: U32, +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32,
  +ds: List<&2, Bk.Def>, +e: List<&2, A.Ag>, +q: Bk.Quan, +k: Bool, +rest: List<&2, A.Ag>,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hfix: {Hp.Fix(x, s) == True{} : Bool}, -W0: A.AW, +S0: Nat,
  +z12: U32, +mU: U32, +jU: U32, +h0: Bk.Term, +c: U32, +g2: Nat,
  +himg: {Hp.V.img(x, Lg.St.cells(s), c) == True{} : Bool},
  +himg2: {Hp.V.img(x, Lg.St.cells(s), Hp.Fd(2n, Lg.St.cells(s), c)) == True{} : Bool},
  +hat2: {Hp.V.is(Hp.V.at(x, s, Hp.Fd(2n, Lg.St.cells(s), c), 0n), h0) == True{} : Bool},
  +hwin2: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), Hp.Fd(2n, Lg.St.cells(s), c)), x) == True{} : Bool},
  +er2: {Hp.V.tm(g2, x, Lg.St.cells(s), Hp.Fd(2n, Lg.St.cells(s), c), 0n) == Some{h0} : Maybe<&2, Bk.Term>},
  +hbd: N.Le(Nat.add(1n+g2, U32.to_nat(jU)), U32.to_nat(Lg.St.next(s))), +hsz: N.Le(1n+Pg.Term.size(h0), S0),
  +hw: {W0 == A.AM.walk(ds, Bk.Term.Prj{h0}, e, Con{A.Ag{q, k, Hp.V.nat(U32.to_nat(mU))}, wfn.U(U32.to_nat(jU), q, k, rest)}) : A.AW}, +hm: {U32.is_eq(mU, 0) == True{} : Bool}) ->
  Lg.Tot.go(funcs, True{}, wfn.zb(), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, z12, mU, jU, 1, 0]), b, z => Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.c1(), wfn.b1()), z, b, z => wfn.P1<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, W0, S0, z>, Lg.No), Lg.No):
  -QW = {z => Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.c1(), wfn.b1()), z, b, z => wfn.P1<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, W0, S0, z>, Lg.No) : Cr.Cir.State -> Type}
  +RS = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, z12, mU, jU, 1, 0] : List<&2, U32>}
  +hic = Wk.wk.fix_is_cell_img(x, s, c, hfix, himg)
  +eg11 = Wk.wk.wr_g(True{}, s, RS, 11n)
  +ch0 = Hp.Fd(2n, Lg.St.cells(s), c)
  +he_f2 = wfn.ef(s, RS, 2n, Mc.M.g(11n), c, eg11, hic)
  +RS2 = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, ch0, mU, jU, 1, 0] : List<&2, U32>}
  +hlab = Wk.wk.fix_lab_zero(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(s), Wk.wk.imgok_fixed(x, Lg.St.cells(s), Wk.wk.fix_imgok(x, s, hfix)))
  
  tsc = wfn.scanp(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, c, mU, jU, 1, Mc.N.zero(), Mc.Img.name.zero(), ds, e, q, k, wfn.U(1n, q, k, wfn.U(U32.to_nat(jU), q, k, rest)), hq, h307, hfix, hlab,
    h0, ch0, g2, himg2, hat2, hwin2, er2)
  tw = Lg.tot.wk.go(funcs, True{}, Mc.M.while(wfn.cond_s(Mc.N.zero()), wfn.body_s()), Wk.wk.with_regs(s, RS2), b, b,
    y => wfn.SP<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, Mc.N.zero(), Mc.Img.name.zero(), ds, e, q, k, wfn.U(1n, q, k, wfn.U(U32.to_nat(jU), q, k, rest)), c, mU, jU, 1, h0, g2, y>, y => Lg.Tot.go(funcs, True{}, Mc.M.do([wfn.zif()]), y, b, QW, Lg.No), Lg.No, Lg.No, Wk.wk.nat_le_refl(b),
    y => p => wfn.w1_zpost(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, z12, mU, jU, h0, c, g2, himg, hbd, hsz, hw, hm, y, p), k0 => y => hh => hh, tsc)
  tseq = Lg.tot.seq.go(funcs, True{}, Mc.M.while(wfn.cond_s(Mc.N.zero()), wfn.body_s()), Mc.M.do([wfn.zif()]), Wk.wk.with_regs(s, RS2), b, QW, Lg.No, tw)
  WP.wp.set_seq_wr(funcs, True{}, 12n, Mc.M.f(2n, Mc.M.g(11n)),
    Cr.Cir.Stmt.seq{Mc.M.while(wfn.cond_s(Mc.N.zero()), wfn.body_s()), Mc.M.do([wfn.zif()])}, s, RS, b, QW, ch0, he_f2, {==}, tseq)


def wfn.w1_s(+F2: Nat, +funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +s: Cr.Cir.State, +b: Nat,
  +tc: U32, +ca: U32, +ce: U32, +nn: U32, +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32,
  +ds: List<&2, Bk.Def>, +e: List<&2, A.Ag>, +q: Bk.Quan, +k: Bool, +rest: List<&2, A.Ag>,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hfix: {Hp.Fix(x, s) == True{} : Bool}, -W0: A.AW, +S0: Nat,
  +z12: U32, +mU: U32, +jU: U32, +h0: Bk.Term, +c: U32, +g2: Nat,
  +himg: {Hp.V.img(x, Lg.St.cells(s), c) == True{} : Bool},
  +himg2: {Hp.V.img(x, Lg.St.cells(s), Hp.Fd(2n, Lg.St.cells(s), c)) == True{} : Bool},
  +hat2: {Hp.V.is(Hp.V.at(x, s, Hp.Fd(2n, Lg.St.cells(s), c), 0n), h0) == True{} : Bool},
  +hwin2: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), Hp.Fd(2n, Lg.St.cells(s), c)), x) == True{} : Bool},
  +er2: {Hp.V.tm(g2, x, Lg.St.cells(s), Hp.Fd(2n, Lg.St.cells(s), c), 0n) == Some{h0} : Maybe<&2, Bk.Term>},
  +hF: N.Le(g2, F2), +hbd: N.Le(Nat.add(1n+g2, U32.to_nat(jU)), U32.to_nat(Lg.St.next(s))), +hsz: N.Le(1n+Pg.Term.size(h0), S0),
  +hw: {W0 == A.AM.walk(ds, Bk.Term.Prj{h0}, e, Con{A.Ag{q, k, Hp.V.nat(U32.to_nat(mU))}, wfn.U(U32.to_nat(jU), q, k, rest)}) : A.AW}, +hm: {U32.is_eq(mU, 0) == False{} : Bool},
  krec: @+c2: U32 -> @+t2: Bk.Term -> @+g3: Nat -> @+z2: U32 -> @+m2: U32 -> @+j2: U32 -> @+himg2: {Hp.V.img(x, Lg.St.cells(s), c2) == True{} : Bool} -> @+hat2: {Hp.V.is(Hp.V.at(x, s, c2, 0n), t2) == True{} : Bool} -> @+hwin2: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c2), x) == True{} : Bool} -> @+er2: {Hp.V.tm(g3, x, Lg.St.cells(s), c2, 0n) == Some{t2} : Maybe<&2, Bk.Term>} ->
    @+hF2: N.Le(g3, F2) -> @+hbd2: N.Le(Nat.add(g3, U32.to_nat(j2)), U32.to_nat(Lg.St.next(s))) -> @+hsz2: N.Le(Pg.Term.size(t2), S0) ->
    @+hw2: {W0 == A.AM.walk(ds, t2, e, Con{A.Ag{q, k, Hp.V.nat(U32.to_nat(m2))}, wfn.U(U32.to_nat(j2), q, k, rest)}) : A.AW} -> Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.c1(), wfn.b1()), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c2, z2, m2, j2, 1, 0]), b, z => wfn.P1<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, W0, S0, z>, Lg.No)) ->
  Lg.Tot.go(funcs, True{}, wfn.sb(), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, z12, mU, jU, 1, 0]), b, z => Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.c1(), wfn.b1()), z, b, z => wfn.P1<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, W0, S0, z>, Lg.No), Lg.No):
  -QW = {z => Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.c1(), wfn.b1()), z, b, z => wfn.P1<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, W0, S0, z>, Lg.No) : Cr.Cir.State -> Type}
  +RS = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, z12, mU, jU, 1, 0] : List<&2, U32>}
  +hic = Wk.wk.fix_is_cell_img(x, s, c, hfix, himg)
  +eg11 = Wk.wk.wr_g(True{}, s, RS, 11n)
  +ch0 = Hp.Fd(2n, Lg.St.cells(s), c)
  +he_f2 = wfn.ef(s, RS, 2n, Mc.M.g(11n), c, eg11, hic)
  +RS2 = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, ch0, mU, jU, 1, 0] : List<&2, U32>}
  +hlab = Wk.wk.fix_lab_succ(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(s), Wk.wk.imgok_fixed(x, Lg.St.cells(s), Wk.wk.fix_imgok(x, s, hfix)))
  +enp = Wk.wk.u32_sub1_nat(mU, hm)
  +hwS = {(%Equal.sym(Nat, 1n+U32.to_nat(U32.sub(mU, 1)), U32.to_nat(mU), enp) : {W0 == A.AM.walk(ds, Bk.Term.Prj{h0}, e, Con{A.Ag{q, k, Hp.V.nat(_)}, wfn.U(U32.to_nat(jU), q, k, rest)}) : A.AW}; hw) :
    {W0 == A.AM.walk(ds, Bk.Term.Prj{h0}, e, Con{A.Ag{q, k, Hp.V.nat(1n+U32.to_nat(U32.sub(mU, 1)))}, wfn.U(U32.to_nat(jU), q, k, rest)}) : A.AW}}
  tsc = wfn.scanp(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, c, mU, jU, 1, Mc.N.succ(), Mc.Img.name.succ(), ds, e, q, k, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.nat(U32.to_nat(U32.sub(mU, 1))), Bk.Term.Lab{Pg.Program.name.unit()}}}, wfn.U(U32.to_nat(jU), q, k, rest)}, hq, h307, hfix, hlab,
    h0, ch0, g2, himg2, hat2, hwin2, er2)
  tw = Lg.tot.wk.go(funcs, True{}, Mc.M.while(wfn.cond_s(Mc.N.succ()), wfn.body_s()), Wk.wk.with_regs(s, RS2), b, b,
    y => wfn.SP<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, Mc.N.succ(), Mc.Img.name.succ(), ds, e, q, k, Con{A.Ag{q, k, Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.nat(U32.to_nat(U32.sub(mU, 1))), Bk.Term.Lab{Pg.Program.name.unit()}}}, wfn.U(U32.to_nat(jU), q, k, rest)}, c, mU, jU, 1, h0, g2, y>, y => Lg.Tot.go(funcs, True{}, Mc.M.do([wfn.sif()]), y, b, QW, Lg.No), Lg.No, Lg.No, Wk.wk.nat_le_refl(b),
    y => p => wfn.w1_spost(F2, funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, z12, mU, jU, h0, c, g2, himg, hF, hbd, hsz, hwS, y, p, krec), k0 => y => hh => hh, tsc)
  tseq = Lg.tot.seq.go(funcs, True{}, Mc.M.while(wfn.cond_s(Mc.N.succ()), wfn.body_s()), Mc.M.do([wfn.sif()]), Wk.wk.with_regs(s, RS2), b, QW, Lg.No, tw)
  WP.wp.set_seq_wr(funcs, True{}, 12n, Mc.M.f(2n, Mc.M.g(11n)),
    Cr.Cir.Stmt.seq{Mc.M.while(wfn.cond_s(Mc.N.succ()), wfn.body_s()), Mc.M.do([wfn.sif()])}, s, RS, b, QW, ch0, he_f2, {==}, tseq)


# the branch on the count of projections left
def wfn.w1_pz(+F2: Nat, +funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +s: Cr.Cir.State, +b: Nat,
  +tc: U32, +ca: U32, +ce: U32, +nn: U32, +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32,
  +ds: List<&2, Bk.Def>, +e: List<&2, A.Ag>, +q: Bk.Quan, +k: Bool, +rest: List<&2, A.Ag>,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hfix: {Hp.Fix(x, s) == True{} : Bool}, -W0: A.AW, +S0: Nat,
  +z12: U32, +mU: U32, +jU: U32, +h0: Bk.Term, +c: U32, +g2: Nat,
  +himg: {Hp.V.img(x, Lg.St.cells(s), c) == True{} : Bool},
  +himg2: {Hp.V.img(x, Lg.St.cells(s), Hp.Fd(2n, Lg.St.cells(s), c)) == True{} : Bool},
  +hat2: {Hp.V.is(Hp.V.at(x, s, Hp.Fd(2n, Lg.St.cells(s), c), 0n), h0) == True{} : Bool},
  +hwin2: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), Hp.Fd(2n, Lg.St.cells(s), c)), x) == True{} : Bool},
  +er2: {Hp.V.tm(g2, x, Lg.St.cells(s), Hp.Fd(2n, Lg.St.cells(s), c), 0n) == Some{h0} : Maybe<&2, Bk.Term>},
  +hF2: N.Le(g2, F2), +hbd: N.Le(Nat.add(1n+g2, U32.to_nat(jU)), U32.to_nat(Lg.St.next(s))), +hsz: N.Le(1n+Pg.Term.size(h0), S0),
  +hw: {W0 == A.AM.walk(ds, Bk.Term.Prj{h0}, e, Con{A.Ag{q, k, Hp.V.nat(U32.to_nat(mU))}, wfn.U(U32.to_nat(jU), q, k, rest)}) : A.AW},
  +bm: Bool, +hm: {U32.is_eq(mU, 0) == bm : Bool},
  krec: @+c2: U32 -> @+t2: Bk.Term -> @+g3: Nat -> @+z2: U32 -> @+m2: U32 -> @+j2: U32 -> @+himg2: {Hp.V.img(x, Lg.St.cells(s), c2) == True{} : Bool} -> @+hat2: {Hp.V.is(Hp.V.at(x, s, c2, 0n), t2) == True{} : Bool} -> @+hwin2: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c2), x) == True{} : Bool} -> @+er2: {Hp.V.tm(g3, x, Lg.St.cells(s), c2, 0n) == Some{t2} : Maybe<&2, Bk.Term>} ->
    @+hF2: N.Le(g3, F2) -> @+hbd2: N.Le(Nat.add(g3, U32.to_nat(j2)), U32.to_nat(Lg.St.next(s))) -> @+hsz2: N.Le(Pg.Term.size(t2), S0) ->
    @+hw2: {W0 == A.AM.walk(ds, t2, e, Con{A.Ag{q, k, Hp.V.nat(U32.to_nat(m2))}, wfn.U(U32.to_nat(j2), q, k, rest)}) : A.AW} -> Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.c1(), wfn.b1()), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c2, z2, m2, j2, 1, 0]), b, z => wfn.P1<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, W0, S0, z>, Lg.No)) ->
  Lg.Tot.go(funcs, True{}, Mc.M.if(Mc.M.eq(Mc.M.g(13n), Mc.M.c(0)), wfn.zb(), wfn.sb()), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, z12, mU, jU, 1, 0]), b, z => Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.c1(), wfn.b1()), z, b, z => wfn.P1<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, W0, S0, z>, Lg.No), Lg.No):
  match bm:
    case True{}:
      +RS = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, z12, mU, jU, 1, 0] : List<&2, U32>}
      +st = Wk.wk.with_regs(s, RS)
      +he = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(13n), Mc.M.c(0), st, mU, 0, Wk.wk.wr_g(True{}, s, RS, 13n), {==})
      +hnz = {(%Equal.sym(Bool, U32.is_eq(mU, 0), True{}, hm) : {U32.is_zero(Bool.to_u32(_)) == False{} : Bool}; {==}) :
        {U32.is_zero(Bool.to_u32(U32.is_eq(mU, 0))) == False{} : Bool}}
      Wk.wk.tot_if_t(funcs, True{}, Mc.M.eq(Mc.M.g(13n), Mc.M.c(0)), wfn.zb(), wfn.sb(), st, b, z => Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.c1(), wfn.b1()), z, b, z => wfn.P1<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, W0, S0, z>, Lg.No), Lg.No,
        Cr.Cir.op.eval(Cr.Cir.Op.eq{}, mU, 0), he, hnz,
        wfn.w1_z(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, z12, mU, jU, h0, c, g2, himg, himg2, hat2, hwin2, er2, hbd, hsz, hw, hm))
    case False{}:
      +RS = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, z12, mU, jU, 1, 0] : List<&2, U32>}
      +st = Wk.wk.with_regs(s, RS)
      +he = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(13n), Mc.M.c(0), st, mU, 0, Wk.wk.wr_g(True{}, s, RS, 13n), {==})
      +hz = {(%Equal.sym(Bool, U32.is_eq(mU, 0), False{}, hm) : {U32.is_zero(Bool.to_u32(_)) == True{} : Bool}; {==}) :
        {U32.is_zero(Bool.to_u32(U32.is_eq(mU, 0))) == True{} : Bool}}
      Wk.wk.tot_if_f(funcs, True{}, Mc.M.eq(Mc.M.g(13n), Mc.M.c(0)), wfn.zb(), wfn.sb(), st, b, z => Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.c1(), wfn.b1()), z, b, z => wfn.P1<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, W0, S0, z>, Lg.No), Lg.No,
        Cr.Cir.op.eval(Cr.Cir.Op.eq{}, mU, 0), he, hz,
        wfn.w1_s(F2, funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, z12, mU, jU, h0, c, g2, himg, himg2, hat2, hwin2, er2, hF2, hbd, hsz, hw, hm, krec))

# one round of the outer loop at a Prj
def wfn.w1_prj(+F2: Nat, +funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +s: Cr.Cir.State, +b: Nat,
  +tc: U32, +ca: U32, +ce: U32, +nn: U32, +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32,
  +ds: List<&2, Bk.Def>, +e: List<&2, A.Ag>, +q: Bk.Quan, +k: Bool, +rest: List<&2, A.Ag>,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hfix: {Hp.Fix(x, s) == True{} : Bool}, -W0: A.AW, +S0: Nat,
  +z12: U32, +mU: U32, +jU: U32, +h0: Bk.Term, +c: U32, +gc: Nat,
  +himg: {Hp.V.img(x, Lg.St.cells(s), c) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, s, c, 0n), Bk.Term.Prj{h0}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c), x) == True{} : Bool},
  +er: {Hp.V.tm(gc, x, Lg.St.cells(s), c, 0n) == Some{Bk.Term.Prj{h0}} : Maybe<&2, Bk.Term>},
  +hF: N.Le(gc, 1n+F2), +hbd: N.Le(Nat.add(gc, U32.to_nat(jU)), U32.to_nat(Lg.St.next(s))), +hsz: N.Le(1n+Pg.Term.size(h0), S0),
  +hw: {W0 == A.AM.walk(ds, Bk.Term.Prj{h0}, e, Con{A.Ag{q, k, Hp.V.nat(U32.to_nat(mU))}, wfn.U(U32.to_nat(jU), q, k, rest)}) : A.AW},
  krec: @+c2: U32 -> @+t2: Bk.Term -> @+g3: Nat -> @+z2: U32 -> @+m2: U32 -> @+j2: U32 -> @+himg2: {Hp.V.img(x, Lg.St.cells(s), c2) == True{} : Bool} -> @+hat2: {Hp.V.is(Hp.V.at(x, s, c2, 0n), t2) == True{} : Bool} -> @+hwin2: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c2), x) == True{} : Bool} -> @+er2: {Hp.V.tm(g3, x, Lg.St.cells(s), c2, 0n) == Some{t2} : Maybe<&2, Bk.Term>} ->
    @+hF2: N.Le(g3, F2) -> @+hbd2: N.Le(Nat.add(g3, U32.to_nat(j2)), U32.to_nat(Lg.St.next(s))) -> @+hsz2: N.Le(Pg.Term.size(t2), S0) ->
    @+hw2: {W0 == A.AM.walk(ds, t2, e, Con{A.Ag{q, k, Hp.V.nat(U32.to_nat(m2))}, wfn.U(U32.to_nat(j2), q, k, rest)}) : A.AW} -> Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.c1(), wfn.b1()), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c2, z2, m2, j2, 1, 0]), b, z => wfn.P1<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, W0, S0, z>, Lg.No)) ->
  Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.c1(), wfn.b1()), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, z12, mU, jU, 1, 0]), b, z => wfn.P1<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, W0, S0, z>, Lg.No):
  -QW = {z => Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.c1(), wfn.b1()), z, b, z => wfn.P1<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, W0, S0, z>, Lg.No) : Cr.Cir.State -> Type}
  -GG = {Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.c1(), wfn.b1()), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, z12, mU, jU, 1, 0]), b, z => wfn.P1<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, W0, S0, z>, Lg.No) : Type}
  +RS = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, z12, mU, jU, 1, 0] : List<&2, U32>}
  +st = Wk.wk.with_regs(s, RS)
  +hic = Wk.wk.fix_is_cell_img(x, s, c, hfix, himg)
  +eg11 = Wk.wk.wr_g(True{}, s, RS, 11n)
  +et = wfn.etg(s, RS, Mc.M.g(11n), c, eg11, hic)
  +tg = Hp.Tg(Lg.St.cells(s), c)
  +he1 = Wk.wk.eval_op(True{}, Cr.Cir.Op.ne{}, Mc.M.tag(Mc.M.g(11n)), Mc.M.c(Mc.T.prj()), st, tg, 11, et, {==})
  +etp = Wk.wk.tag_of(x, s, c, Bk.Term.Prj{h0}, 11, {==}, hat, {==})
  +hz = {(%Equal.sym(U32, tg, 11, etp) : {U32.is_zero(Bool.to_u32(Bool.not(U32.is_eq(_, 11)))) == True{} : Bool}; {==}) :
    {U32.is_zero(Bool.to_u32(Bool.not(U32.is_eq(tg, 11)))) == True{} : Bool}}
  +he15 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(15n), Mc.M.c(1), st, 1, 1, Wk.wk.wr_g(True{}, s, RS, 15n), {==})
  wfn.ch_prj(x, s, c, h0, h307, himg, hat, hwin, GG, himg2 => hat2 => hwin2 =>
    wfn.rd_prj.go(gc, x, Lg.St.cells(s), c, h0, er, etp, GG, g2 => eg => er2 => (
      +J = U32.to_nat(jU)
      +hbd2 = {(%eg : N.Le(Nat.add(_, J), U32.to_nat(Lg.St.next(s))); hbd) : N.Le(Nat.add(1n+g2, J), U32.to_nat(Lg.St.next(s)))}
      +hF2 = {(%eg : N.Le(_, 1n+F2); hF) : N.Le(g2, F2)}
      telse = wfn.w1_pz(F2, funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, z12, mU, jU, h0, c, g2, himg, himg2, hat2, hwin2, er2, hF2, hbd2, hsz, hw,
        U32.is_eq(mU, 0), {==}, krec)
      tif = Wk.wk.tot_if_f(funcs, True{}, Mc.M.ne(Mc.M.tag(Mc.M.g(11n)), Mc.M.c(Mc.T.prj())), Mc.M.set(15n, Mc.M.c(0)),
        Mc.M.if(Mc.M.eq(Mc.M.g(13n), Mc.M.c(0)), wfn.zb(), wfn.sb()), st, b, QW, Lg.No,
        Cr.Cir.op.eval(Cr.Cir.Op.ne{}, tg, 11), he1, hz, telse)
      Lg.tot.while.step.go(funcs, True{}, wfn.c1(), wfn.b1(), st, b, z => wfn.P1<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, W0, S0, z>, Lg.No, Cr.Cir.op.eval(Cr.Cir.Op.eq{}, 1, 1), he15, {==}, tif))))


# the outer loop, by fuel
def wfn.w1(+F: Nat, +funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +s: Cr.Cir.State, +b: Nat,
  +tc: U32, +ca: U32, +ce: U32, +nn: U32, +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32,
  +ds: List<&2, Bk.Def>, +e: List<&2, A.Ag>, +q: Bk.Quan, +k: Bool, +rest: List<&2, A.Ag>,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hfix: {Hp.Fix(x, s) == True{} : Bool}, -W0: A.AW, +S0: Nat,
  +z12: U32, +mU: U32, +jU: U32, +t: Bk.Term, +c: U32, +gc: Nat,
  +himg: {Hp.V.img(x, Lg.St.cells(s), c) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, s, c, 0n), t) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c), x) == True{} : Bool},
  +er: {Hp.V.tm(gc, x, Lg.St.cells(s), c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
  +hF: N.Le(gc, F), +hbd: N.Le(Nat.add(gc, U32.to_nat(jU)), U32.to_nat(Lg.St.next(s))), +hsz: N.Le(Pg.Term.size(t), S0),
  +hw: {W0 == A.AM.walk(ds, t, e, Con{A.Ag{q, k, Hp.V.nat(U32.to_nat(mU))}, wfn.U(U32.to_nat(jU), q, k, rest)}) : A.AW}) ->
  Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.c1(), wfn.b1()), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, z12, mU, jU, 1, 0]), b, z => wfn.P1<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, W0, S0, z>, Lg.No):
  match F:
    case 0n:
      wfn.f0(Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.c1(), wfn.b1()), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, z12, mU, jU, 1, 0]), b, z => wfn.P1<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, W0, S0, z>, Lg.No), gc, x, Lg.St.cells(s), c, t, hF, er)
    case 1n+F2:
      match t:
        case Bk.Term.Var{+a0}:
          wfn.w1_np(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, z12, mU, jU, Bk.Term.Var{a0}, c, himg, hat, hwin, hsz, hw, {==})
        case Bk.Term.Ref{+a0}:
          wfn.w1_np(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, z12, mU, jU, Bk.Term.Ref{a0}, c, himg, hat, hwin, hsz, hw, {==})
        case Bk.Term.Ann{+a0, +a1}:
          wfn.w1_np(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, z12, mU, jU, Bk.Term.Ann{a0, a1}, c, himg, hat, hwin, hsz, hw, {==})
        case Bk.Term.Let{+a0, +a1, +a2}:
          wfn.w1_np(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, z12, mU, jU, Bk.Term.Let{a0, a1, a2}, c, himg, hat, hwin, hsz, hw, {==})
        case Bk.Term.Typ{+a0}:
          wfn.w1_np(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, z12, mU, jU, Bk.Term.Typ{a0}, c, himg, hat, hwin, hsz, hw, {==})
        case Bk.Term.Min{+a0, +a1}:
          wfn.w1_np(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, z12, mU, jU, Bk.Term.Min{a0, a1}, c, himg, hat, hwin, hsz, hw, {==})
        case Bk.Term.All{+a0, +a1, +a2}:
          wfn.w1_np(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, z12, mU, jU, Bk.Term.All{a0, a1, a2}, c, himg, hat, hwin, hsz, hw, {==})
        case Bk.Term.Lam{+a0, +a1}:
          wfn.w1_np(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, z12, mU, jU, Bk.Term.Lam{a0, a1}, c, himg, hat, hwin, hsz, hw, {==})
        case Bk.Term.App{+a0, +a1, +a2}:
          wfn.w1_np(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, z12, mU, jU, Bk.Term.App{a0, a1, a2}, c, himg, hat, hwin, hsz, hw, {==})
        case Bk.Term.Sig{+a0, +a1, +a2}:
          wfn.w1_np(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, z12, mU, jU, Bk.Term.Sig{a0, a1, a2}, c, himg, hat, hwin, hsz, hw, {==})
        case Bk.Term.Tup{+a0, +a1, +a2}:
          wfn.w1_np(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, z12, mU, jU, Bk.Term.Tup{a0, a1, a2}, c, himg, hat, hwin, hsz, hw, {==})
        case Bk.Term.Prj{+h0}:
          wfn.w1_prj(F2, funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, z12, mU, jU, h0, c, gc, himg, hat, hwin, er, hF, hbd, hsz, hw,
          c2 => t2 => g3 => z2 => m2 => j2 => himg2 => hat2 => hwin2 => er2 => hF2 => hbd2 => hsz2 => hw2 =>
          wfn.w1(F2, funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, z2, m2, j2, t2, c2, g3, himg2, hat2, hwin2, er2, hF2, hbd2, hsz2, hw2))
        case Bk.Term.Enu{+a0}:
          wfn.w1_np(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, z12, mU, jU, Bk.Term.Enu{a0}, c, himg, hat, hwin, hsz, hw, {==})
        case Bk.Term.Lab{+a0}:
          wfn.w1_np(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, z12, mU, jU, Bk.Term.Lab{a0}, c, himg, hat, hwin, hsz, hw, {==})
        case Bk.Term.Mat{+a0, +a1, +a2}:
          wfn.w1_np(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, z12, mU, jU, Bk.Term.Mat{a0, a1, a2}, c, himg, hat, hwin, hsz, hw, {==})
        case Bk.Term.Efq{}:
          wfn.w1_np(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, z12, mU, jU, Bk.Term.Efq{}, c, himg, hat, hwin, hsz, hw, {==})
        case Bk.Term.Eql{+a0, +a1, +a2}:
          wfn.w1_np(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, z12, mU, jU, Bk.Term.Eql{a0, a1, a2}, c, himg, hat, hwin, hsz, hw, {==})
        case Bk.Term.Rfl{}:
          wfn.w1_np(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, z12, mU, jU, Bk.Term.Rfl{}, c, himg, hat, hwin, hsz, hw, {==})
        case Bk.Term.Rwt{+a0, +a1, +a2}:
          wfn.w1_np(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, e, q, k, rest, hq, h307, hfix, W0, S0, z12, mU, jU, Bk.Term.Rwt{a0, a1, a2}, c, himg, hat, hwin, hsz, hw, {==})


# b && False is False
def wfn.andf(b: Bool) -> {(b && False{}) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}


# the exits of the loop on register 11
type wfn.wl11.P<-x: Hp.Cx, -s: Cr.Cir.State, -tc: U32, -ca: U32, -ce: U32, -nn: U32, -wx: U32, -wq: U32, -b8: U32, -b9: U32, -b10: U32, -ds: List<&2, Bk.Def>, -E: List<&2, A.Ag>, -q: Bk.Quan, -k: Bool, -rest: List<&2, A.Ag>, -W0: A.AW, -S0: Nat, -o: U32, -mU: U32, -z: Cr.Cir.State> is Data:
  wfn.wl11.P.z{c2: U32, t2: Bk.Term, jv: U32, ez: {z == Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c2, o, mU, jv, 2, 0]) : Cr.Cir.State},
    hj: {U32.is_eq(jv, 0) == True{} : Bool}, himg2: {Hp.V.img(x, Lg.St.cells(s), c2) == True{} : Bool}, hat2: {Hp.V.is(Hp.V.at(x, s, c2, 0n), t2) == True{} : Bool}, hwin2: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c2), x) == True{} : Bool},
    hsz2: N.Le(1n+Pg.Term.size(t2), S0), hw2: {W0 == A.AM.walk(ds, t2, E, wfn.U(U32.to_nat(jv), q, k, rest)) : A.AW}}
  wfn.wl11.P.n{c2: U32, jv: U32, ez: {z == Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c2, o, mU, jv, 2, 0]) : Cr.Cir.State}, hj: {U32.is_eq(jv, 0) == False{} : Bool}}


# the loop on register 11 stops
def wfn.wl11.x(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +s: Cr.Cir.State, +b: Nat,
  +tc: U32, +ca: U32, +ce: U32, +nn: U32, +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32,
  +ds: List<&2, Bk.Def>, +E: List<&2, A.Ag>, +q: Bk.Quan, +k: Bool, +rest: List<&2, A.Ag>,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hfix: {Hp.Fix(x, s) == True{} : Bool}, -W0: A.AW, +S0: Nat, +o: U32, +mU: U32,
  +c: U32, +t: Bk.Term, +jv: U32,
  +himg: {Hp.V.img(x, Lg.St.cells(s), c) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, s, c, 0n), t) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c), x) == True{} : Bool},
  +hsz: N.Le(1n+Pg.Term.size(t), S0), +hw: {W0 == A.AM.walk(ds, t, E, wfn.U(U32.to_nat(jv), q, k, rest)) : A.AW},
  +v: U32, +he: {Cr.Cir.eval.in(True{}, wfn.cw(11n), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, o, mU, jv, 2, 0])) == Some{v} : Maybe<&2, U32>},
  +hz: {U32.is_zero(v) == True{} : Bool},
  +bj: Bool, +hj: {U32.is_eq(jv, 0) == bj : Bool}) ->
  Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.cw(11n), wfn.bw(11n)), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, o, mU, jv, 2, 0]), b, z => wfn.wl11.P<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, W0, S0, o, mU, z>, Lg.No):
  match bj:
    case True{}:
      Lg.tot.while.done.go(funcs, True{}, wfn.cw(11n), wfn.bw(11n), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, o, mU, jv, 2, 0]), b, z => wfn.wl11.P<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, W0, S0, o, mU, z>, Lg.No, v, he, hz,
        wfn.wl11.P.z{c, t, jv, {==}, hj, himg, hat, hwin, hsz, hw})
    case False{}:
      Lg.tot.while.done.go(funcs, True{}, wfn.cw(11n), wfn.bw(11n), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, o, mU, jv, 2, 0]), b, z => wfn.wl11.P<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, W0, S0, o, mU, z>, Lg.No, v, he, hz,
        wfn.wl11.P.n{c, jv, {==}, hj})


# at a term that is no Mat, the loop on register 11 stops
def wfn.wl11.nm(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +s: Cr.Cir.State, +b: Nat,
  +tc: U32, +ca: U32, +ce: U32, +nn: U32, +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32,
  +ds: List<&2, Bk.Def>, +E: List<&2, A.Ag>, +q: Bk.Quan, +k: Bool, +rest: List<&2, A.Ag>,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hfix: {Hp.Fix(x, s) == True{} : Bool}, -W0: A.AW, +S0: Nat, +o: U32, +mU: U32,
  +c: U32, +t: Bk.Term, +jv: U32,
  +himg: {Hp.V.img(x, Lg.St.cells(s), c) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, s, c, 0n), t) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c), x) == True{} : Bool},
  +hsz: N.Le(1n+Pg.Term.size(t), S0), +hw: {W0 == A.AM.walk(ds, t, E, wfn.U(U32.to_nat(jv), q, k, rest)) : A.AW},
  +hne: {U32.is_eq(Hp.V.tag(t), 14) == False{} : Bool}) ->
  Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.cw(11n), wfn.bw(11n)), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, o, mU, jv, 2, 0]), b, z => wfn.wl11.P<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, W0, S0, o, mU, z>, Lg.No):
  +RS = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, o, mU, jv, 2, 0] : List<&2, U32>}
  +st = Wk.wk.with_regs(s, RS)
  +hic = Wk.wk.fix_is_cell_img(x, s, c, hfix, himg)
  +egr = Wk.wk.wr_g(True{}, s, RS, 11n)
  +et = wfn.etg(s, RS, Mc.M.g(11n), c, egr, hic)
  +ef = wfn.ef(s, RS, 2n, Mc.M.g(11n), c, egr, hic)
  +tg = Hp.Tg(Lg.St.cells(s), c)
  +fd = Hp.Fd(2n, Lg.St.cells(s), c)
  +ha = Wk.wk.eval_op(True{}, Cr.Cir.Op.ne{}, Mc.M.g(14n), Mc.M.c(0), st, jv, 0, Wk.wk.wr_g(True{}, s, RS, 14n), {==})
  +hb = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(11n)), Mc.M.c(Mc.T.mat()), st, tg, 14, et, {==})
  +hc = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.f(2n, Mc.M.g(11n)), Mc.M.c(Mc.N.unit()), st, fd, Mc.N.unit(), ef, {==})
  +hbc = wfn.eand(st, Mc.M.eq(Mc.M.tag(Mc.M.g(11n)), Mc.M.c(Mc.T.mat())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(11n)), Mc.M.c(Mc.N.unit())),
    U32.is_eq(tg, 14), U32.is_eq(fd, Mc.N.unit()), hb, hc)
  +he = wfn.eand(st, Mc.M.ne(Mc.M.g(14n), Mc.M.c(0)), Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(11n)), Mc.M.c(Mc.T.mat())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(11n)), Mc.M.c(Mc.N.unit()))),
    Bool.not(U32.is_eq(jv, 0)), U32.is_eq(tg, 14) && U32.is_eq(fd, Mc.N.unit()), ha, hbc)
  +V = Bool.to_u32(Bool.not(U32.is_eq(jv, 0)) && (U32.is_eq(tg, 14) && U32.is_eq(fd, Mc.N.unit())))
  +etg = wfn.tag_ne(x, s, c, t, 14, hat, hne, N.toLe(1n+U32.to_nat(14), 19n, {==}))
  +nb = Bool.not(U32.is_eq(jv, 0))
  +hz = {(%Equal.sym(Bool, U32.is_eq(tg, 14), False{}, etg) : {U32.is_zero(Bool.to_u32(nb && (_ && U32.is_eq(fd, Mc.N.unit())))) == True{} : Bool};
      (%Equal.sym(Bool, nb && False{}, False{}, wfn.andf(nb)) : {U32.is_zero(Bool.to_u32(_)) == True{} : Bool}; {==})) :
    {U32.is_zero(V) == True{} : Bool}}
  wfn.wl11.x(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, t, jv, himg, hat, hwin, hsz, hw, V, he, hz, U32.is_eq(jv, 0), {==})


# at a Mat on the unit label, with a unit left: a step
def wfn.wl11.st(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +s: Cr.Cir.State, +b: Nat,
  +tc: U32, +ca: U32, +ce: U32, +nn: U32, +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32,
  +ds: List<&2, Bk.Def>, +E: List<&2, A.Ag>, +q: Bk.Quan, +k: Bool, +rest: List<&2, A.Ag>,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hfix: {Hp.Fix(x, s) == True{} : Bool}, -W0: A.AW, +S0: Nat, +o: U32, +mU: U32,
  +c: U32, +kx: List<&2, Word(8n)>, +hx: Bk.Term, +mx: Bk.Term, +jv: U32, +g: Nat,
  +himg: {Hp.V.img(x, Lg.St.cells(s), c) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, s, c, 0n), Bk.Term.Mat{kx, hx, mx}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c), x) == True{} : Bool},
  +er: {Hp.V.tm(g, x, Lg.St.cells(s), c, 0n) == Some{Bk.Term.Mat{kx, hx, mx}} : Maybe<&2, Bk.Term>},
  +hsz: N.Le(1n+Pg.Term.size(Bk.Term.Mat{kx, hx, mx}), S0), +hw: {W0 == A.AM.walk(ds, Bk.Term.Mat{kx, hx, mx}, E, wfn.U(U32.to_nat(jv), q, k, rest)) : A.AW},
  +hj: {U32.is_eq(jv, 0) == False{} : Bool}, +hl: {Sd.Name.is_eq(Pg.Program.name.unit(), kx) == True{} : Bool},
  krec: @+c2: U32 -> @+j2: U32 -> @+g2: Nat -> @+himg2: {Hp.V.img(x, Lg.St.cells(s), c2) == True{} : Bool} -> @+hat2: {Hp.V.is(Hp.V.at(x, s, c2, 0n), hx) == True{} : Bool} -> @+hwin2: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c2), x) == True{} : Bool} -> @+er2: {Hp.V.tm(g2, x, Lg.St.cells(s), c2, 0n) == Some{hx} : Maybe<&2, Bk.Term>} ->
    @+hsz2: N.Le(1n+Pg.Term.size(hx), S0) -> @+hw2: {W0 == A.AM.walk(ds, hx, E, wfn.U(U32.to_nat(j2), q, k, rest)) : A.AW} -> Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.cw(11n), wfn.bw(11n)), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c2, o, mU, j2, 2, 0]), b, z => wfn.wl11.P<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, W0, S0, o, mU, z>, Lg.No)) ->
  Lg.Tot.go(funcs, True{}, wfn.bw(11n), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, o, mU, jv, 2, 0]), b, z => Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.cw(11n), wfn.bw(11n)), z, b, z => wfn.wl11.P<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, W0, S0, o, mU, z>, Lg.No), Lg.No):
  -QW = {z => Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.cw(11n), wfn.bw(11n)), z, b, z => wfn.wl11.P<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, W0, S0, o, mU, z>, Lg.No) : Cr.Cir.State -> Type}
  -GG = {Lg.Tot.go(funcs, True{}, wfn.bw(11n), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, o, mU, jv, 2, 0]), b, QW, Lg.No) : Type}
  +RS = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, o, mU, jv, 2, 0] : List<&2, U32>}
  +hic = Wk.wk.fix_is_cell_img(x, s, c, hfix, himg)
  +egr = Wk.wk.wr_g(True{}, s, RS, 11n)
  +p3 = Hp.Fd(3n, Lg.St.cells(s), c)
  +ef3 = wfn.ef(s, RS, 3n, Mc.M.g(11n), c, egr, hic)
  +etg = Wk.wk.tag_of(x, s, c, Bk.Term.Mat{kx, hx, mx}, 14, {==}, hat, {==})
  +j2 = U32.sub(jv, 1)
  +en = Wk.wk.u32_sub1_nat(jv, hj)
  +ys2 = wfn.U(U32.to_nat(j2), q, k, rest)
  +hw1 = {(%Equal.sym(Nat, 1n+U32.to_nat(j2), U32.to_nat(jv), en) : {W0 == A.AM.walk(ds, Bk.Term.Mat{kx, hx, mx}, E, wfn.U(_, q, k, rest)) : A.AW}; hw) :
    {W0 == A.AM.walk(ds, Bk.Term.Mat{kx, hx, mx}, E, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, ys2}) : A.AW}}
  +hw2 = Equal.trans(A.AW, W0, A.AM.walk(ds, Bk.Term.Mat{kx, hx, mx}, E, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, ys2}), A.AM.walk(ds, hx, E, ys2), hw1,
    wfn.w_mat_hit(ds, kx, hx, mx, E, q, k, Pg.Program.name.unit(), ys2, hq, hl))
  +hsz2 = N.le_trans(1n+Pg.Term.size(hx), Pg.Term.size(Bk.Term.Mat{kx, hx, mx}), S0, wfn.sz_mat_h(kx, hx, mx), N.weaken(Pg.Term.size(Bk.Term.Mat{kx, hx, mx}), S0, hsz))
  wfn.ch_mat(x, s, c, kx, hx, mx, h307, himg, hat, hwin, GG,
    himgp => himgh => hath => hwinh => himgm => hatm => hwinm =>
    wfn.rd_mat.go(g, x, Lg.St.cells(s), c, kx, hx, mx, er, etg, GG, g2 => eg => erh => erm => (
      +hicp = Wk.wk.fix_is_cell_img(x, s, p3, hfix, himgp)
      +ch = Hp.Fd(2n, Lg.St.cells(s), p3)
      +ef23 = wfn.ef(s, RS, 2n, Mc.M.f(3n, Mc.M.g(11n)), p3, ef3, hicp)
      +RSb = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, ch, o, mU, jv, 2, 0] : List<&2, U32>}
      +RSc = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, ch, o, mU, j2, 2, 0] : List<&2, U32>}
      +ej = Wk.wk.eval_op(True{}, Cr.Cir.Op.sub{}, Mc.M.g(14n), Mc.M.c(1), Wk.wk.with_regs(s, RSb), jv, 1, Wk.wk.wr_g(True{}, s, RSb, 14n), {==})
      trec = krec(ch, j2, g2, himgh, hath, hwinh, erh, hsz2, hw2)
      t2 = WP.wp.set_seq_wr(funcs, True{}, 14n, Mc.M.sub(Mc.M.g(14n), Mc.M.c(1)), Cr.Cir.Stmt.nop{}, s, RSb, b, QW, j2, ej, {==},
        Wk.wk.tot_nop(funcs, True{}, Wk.wk.with_regs(s, RSc), b, QW, Lg.No, trec))
      WP.wp.set_seq_wr(funcs, True{}, 11n, Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(11n))), Mc.M.do([Mc.M.set(14n, Mc.M.sub(Mc.M.g(14n), Mc.M.c(1)))]),
        s, RS, b, QW, ch, ef23, {==}, t2))))

# at a Mat: the label and the count decide
def wfn.wl11.mb(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +s: Cr.Cir.State, +b: Nat,
  +tc: U32, +ca: U32, +ce: U32, +nn: U32, +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32,
  +ds: List<&2, Bk.Def>, +E: List<&2, A.Ag>, +q: Bk.Quan, +k: Bool, +rest: List<&2, A.Ag>,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hfix: {Hp.Fix(x, s) == True{} : Bool}, -W0: A.AW, +S0: Nat, +o: U32, +mU: U32,
  +c: U32, +kx: List<&2, Word(8n)>, +hx: Bk.Term, +mx: Bk.Term, +jv: U32, +g: Nat,
  +himg: {Hp.V.img(x, Lg.St.cells(s), c) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, s, c, 0n), Bk.Term.Mat{kx, hx, mx}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c), x) == True{} : Bool},
  +er: {Hp.V.tm(g, x, Lg.St.cells(s), c, 0n) == Some{Bk.Term.Mat{kx, hx, mx}} : Maybe<&2, Bk.Term>},
  +hsz: N.Le(1n+Pg.Term.size(Bk.Term.Mat{kx, hx, mx}), S0), +hw: {W0 == A.AM.walk(ds, Bk.Term.Mat{kx, hx, mx}, E, wfn.U(U32.to_nat(jv), q, k, rest)) : A.AW},
  +v: U32, +he: {Cr.Cir.eval.in(True{}, wfn.cw(11n), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, o, mU, jv, 2, 0])) == Some{v} : Maybe<&2, U32>},
  +ev: {v == Bool.to_u32(Bool.not(U32.is_eq(jv, 0)) && Sd.Name.is_eq(Pg.Program.name.unit(), kx)) : U32},
  +bj: Bool, +hj: {U32.is_eq(jv, 0) == bj : Bool}, +bl: Bool, +hl: {Sd.Name.is_eq(Pg.Program.name.unit(), kx) == bl : Bool},
  krec: @+c2: U32 -> @+j2: U32 -> @+g2: Nat -> @+himg2: {Hp.V.img(x, Lg.St.cells(s), c2) == True{} : Bool} -> @+hat2: {Hp.V.is(Hp.V.at(x, s, c2, 0n), hx) == True{} : Bool} -> @+hwin2: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c2), x) == True{} : Bool} -> @+er2: {Hp.V.tm(g2, x, Lg.St.cells(s), c2, 0n) == Some{hx} : Maybe<&2, Bk.Term>} ->
    @+hsz2: N.Le(1n+Pg.Term.size(hx), S0) -> @+hw2: {W0 == A.AM.walk(ds, hx, E, wfn.U(U32.to_nat(j2), q, k, rest)) : A.AW} -> Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.cw(11n), wfn.bw(11n)), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c2, o, mU, j2, 2, 0]), b, z => wfn.wl11.P<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, W0, S0, o, mU, z>, Lg.No)) ->
  Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.cw(11n), wfn.bw(11n)), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, o, mU, jv, 2, 0]), b, z => wfn.wl11.P<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, W0, S0, o, mU, z>, Lg.No):
  match bj bl:
    case True{} _:
      +hz = {(%Equal.sym(U32, v, Bool.to_u32(Bool.not(U32.is_eq(jv, 0)) && Sd.Name.is_eq(Pg.Program.name.unit(), kx)), ev) : {U32.is_zero(_) == True{} : Bool};
          (%Equal.sym(Bool, U32.is_eq(jv, 0), True{}, hj) : {U32.is_zero(Bool.to_u32(Bool.not(_) && Sd.Name.is_eq(Pg.Program.name.unit(), kx))) == True{} : Bool}; {==})) :
        {U32.is_zero(v) == True{} : Bool}}
      wfn.wl11.x(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, Bk.Term.Mat{kx, hx, mx}, jv, himg, hat, hwin, hsz, hw, v, he, hz, True{}, hj)
    case False{} False{}:
      +hz = {(%Equal.sym(U32, v, Bool.to_u32(Bool.not(U32.is_eq(jv, 0)) && Sd.Name.is_eq(Pg.Program.name.unit(), kx)), ev) : {U32.is_zero(_) == True{} : Bool};
          (%Equal.sym(Bool, U32.is_eq(jv, 0), False{}, hj) : {U32.is_zero(Bool.to_u32(Bool.not(_) && Sd.Name.is_eq(Pg.Program.name.unit(), kx))) == True{} : Bool};
          (%Equal.sym(Bool, Sd.Name.is_eq(Pg.Program.name.unit(), kx), False{}, hl) : {U32.is_zero(Bool.to_u32(True{} && _)) == True{} : Bool}; {==}))) :
        {U32.is_zero(v) == True{} : Bool}}
      wfn.wl11.x(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, Bk.Term.Mat{kx, hx, mx}, jv, himg, hat, hwin, hsz, hw, v, he, hz, False{}, hj)
    case False{} True{}:
      +hnz = {(%Equal.sym(U32, v, Bool.to_u32(Bool.not(U32.is_eq(jv, 0)) && Sd.Name.is_eq(Pg.Program.name.unit(), kx)), ev) : {U32.is_zero(_) == False{} : Bool};
          (%Equal.sym(Bool, U32.is_eq(jv, 0), False{}, hj) : {U32.is_zero(Bool.to_u32(Bool.not(_) && Sd.Name.is_eq(Pg.Program.name.unit(), kx))) == False{} : Bool};
          (%Equal.sym(Bool, Sd.Name.is_eq(Pg.Program.name.unit(), kx), True{}, hl) : {U32.is_zero(Bool.to_u32(True{} && _)) == False{} : Bool}; {==}))) :
        {U32.is_zero(v) == False{} : Bool}}
      Lg.tot.while.step.go(funcs, True{}, wfn.cw(11n), wfn.bw(11n), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, o, mU, jv, 2, 0]), b, z => wfn.wl11.P<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, W0, S0, o, mU, z>, Lg.No, v, he, hnz,
        wfn.wl11.st(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, kx, hx, mx, jv, g, himg, hat, hwin, er, hsz, hw, hj, hl, krec))

# at a Mat
def wfn.wl11.mat(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +s: Cr.Cir.State, +b: Nat,
  +tc: U32, +ca: U32, +ce: U32, +nn: U32, +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32,
  +ds: List<&2, Bk.Def>, +E: List<&2, A.Ag>, +q: Bk.Quan, +k: Bool, +rest: List<&2, A.Ag>,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hfix: {Hp.Fix(x, s) == True{} : Bool}, -W0: A.AW, +S0: Nat, +o: U32, +mU: U32,
  +c: U32, +kx: List<&2, Word(8n)>, +hx: Bk.Term, +mx: Bk.Term, +jv: U32, +g: Nat,
  +himg: {Hp.V.img(x, Lg.St.cells(s), c) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, s, c, 0n), Bk.Term.Mat{kx, hx, mx}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c), x) == True{} : Bool},
  +er: {Hp.V.tm(g, x, Lg.St.cells(s), c, 0n) == Some{Bk.Term.Mat{kx, hx, mx}} : Maybe<&2, Bk.Term>},
  +hsz: N.Le(1n+Pg.Term.size(Bk.Term.Mat{kx, hx, mx}), S0), +hw: {W0 == A.AM.walk(ds, Bk.Term.Mat{kx, hx, mx}, E, wfn.U(U32.to_nat(jv), q, k, rest)) : A.AW},
  krec: @+c2: U32 -> @+j2: U32 -> @+g2: Nat -> @+himg2: {Hp.V.img(x, Lg.St.cells(s), c2) == True{} : Bool} -> @+hat2: {Hp.V.is(Hp.V.at(x, s, c2, 0n), hx) == True{} : Bool} -> @+hwin2: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c2), x) == True{} : Bool} -> @+er2: {Hp.V.tm(g2, x, Lg.St.cells(s), c2, 0n) == Some{hx} : Maybe<&2, Bk.Term>} ->
    @+hsz2: N.Le(1n+Pg.Term.size(hx), S0) -> @+hw2: {W0 == A.AM.walk(ds, hx, E, wfn.U(U32.to_nat(j2), q, k, rest)) : A.AW} -> Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.cw(11n), wfn.bw(11n)), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c2, o, mU, j2, 2, 0]), b, z => wfn.wl11.P<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, W0, S0, o, mU, z>, Lg.No)) ->
  Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.cw(11n), wfn.bw(11n)), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, o, mU, jv, 2, 0]), b, z => wfn.wl11.P<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, W0, S0, o, mU, z>, Lg.No):
  +RS = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, o, mU, jv, 2, 0] : List<&2, U32>}
  +st = Wk.wk.with_regs(s, RS)
  +hic = Wk.wk.fix_is_cell_img(x, s, c, hfix, himg)
  +egr = Wk.wk.wr_g(True{}, s, RS, 11n)
  +et = wfn.etg(s, RS, Mc.M.g(11n), c, egr, hic)
  +ef = wfn.ef(s, RS, 2n, Mc.M.g(11n), c, egr, hic)
  +tg = Hp.Tg(Lg.St.cells(s), c)
  +fd = Hp.Fd(2n, Lg.St.cells(s), c)
  +ha = Wk.wk.eval_op(True{}, Cr.Cir.Op.ne{}, Mc.M.g(14n), Mc.M.c(0), st, jv, 0, Wk.wk.wr_g(True{}, s, RS, 14n), {==})
  +hb = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(11n)), Mc.M.c(Mc.T.mat()), st, tg, 14, et, {==})
  +hc = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.f(2n, Mc.M.g(11n)), Mc.M.c(Mc.N.unit()), st, fd, Mc.N.unit(), ef, {==})
  +hbc = wfn.eand(st, Mc.M.eq(Mc.M.tag(Mc.M.g(11n)), Mc.M.c(Mc.T.mat())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(11n)), Mc.M.c(Mc.N.unit())),
    U32.is_eq(tg, 14), U32.is_eq(fd, Mc.N.unit()), hb, hc)
  +he = wfn.eand(st, Mc.M.ne(Mc.M.g(14n), Mc.M.c(0)), Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(11n)), Mc.M.c(Mc.T.mat())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(11n)), Mc.M.c(Mc.N.unit()))),
    Bool.not(U32.is_eq(jv, 0)), U32.is_eq(tg, 14) && U32.is_eq(fd, Mc.N.unit()), ha, hbc)
  +V = Bool.to_u32(Bool.not(U32.is_eq(jv, 0)) && (U32.is_eq(tg, 14) && U32.is_eq(fd, Mc.N.unit())))
  +etg = Wk.wk.tag_of(x, s, c, Bk.Term.Mat{kx, hx, mx}, 14, {==}, hat, {==})
  +hlab = Wk.wk.fix_lab_unit(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(s), Wk.wk.imgok_fixed(x, Lg.St.cells(s), Wk.wk.fix_imgok(x, s, hfix)))
  +enm = wfn.mat_lab(g, x, Lg.St.cells(s), c, kx, hx, mx, Mc.N.unit(), Pg.Program.name.unit(), er, hlab)
  +nb = Bool.not(U32.is_eq(jv, 0))
  +ev = {(%Equal.sym(U32, tg, 14, etg) : {Bool.to_u32(nb && (U32.is_eq(_, 14) && U32.is_eq(fd, Mc.N.unit()))) == Bool.to_u32(nb && Sd.Name.is_eq(Pg.Program.name.unit(), kx)) : U32};
      (%Equal.sym(Bool, U32.is_eq(fd, Mc.N.unit()), Sd.Name.is_eq(Pg.Program.name.unit(), kx), enm) : {Bool.to_u32(nb && (True{} && _)) == Bool.to_u32(nb && Sd.Name.is_eq(Pg.Program.name.unit(), kx)) : U32}; {==})) :
    {V == Bool.to_u32(nb && Sd.Name.is_eq(Pg.Program.name.unit(), kx)) : U32}}
  wfn.wl11.mb(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, kx, hx, mx, jv, g, himg, hat, hwin, er, hsz, hw, V, he, ev, U32.is_eq(jv, 0), {==}, Sd.Name.is_eq(Pg.Program.name.unit(), kx), {==}, krec)


# the loop on register 11: Mat cells on unit labels eat the units
def wfn.wl11(t: Bk.Term, +funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +s: Cr.Cir.State, +b: Nat,
  +tc: U32, +ca: U32, +ce: U32, +nn: U32, +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32,
  +ds: List<&2, Bk.Def>, +E: List<&2, A.Ag>, +q: Bk.Quan, +k: Bool, +rest: List<&2, A.Ag>,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hfix: {Hp.Fix(x, s) == True{} : Bool}, -W0: A.AW, +S0: Nat, +o: U32, +mU: U32,
  +c: U32, +jv: U32, +g: Nat,
  +himg: {Hp.V.img(x, Lg.St.cells(s), c) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, s, c, 0n), t) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c), x) == True{} : Bool},
  +er: {Hp.V.tm(g, x, Lg.St.cells(s), c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
  +hsz: N.Le(1n+Pg.Term.size(t), S0), +hw: {W0 == A.AM.walk(ds, t, E, wfn.U(U32.to_nat(jv), q, k, rest)) : A.AW}) ->
  Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.cw(11n), wfn.bw(11n)), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c, o, mU, jv, 2, 0]), b, z => wfn.wl11.P<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, W0, S0, o, mU, z>, Lg.No):
  match t:
    case Bk.Term.Var{+a0}:
      wfn.wl11.nm(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, Bk.Term.Var{a0}, jv, himg, hat, hwin, hsz, hw, {==})
    case Bk.Term.Ref{+a0}:
      wfn.wl11.nm(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, Bk.Term.Ref{a0}, jv, himg, hat, hwin, hsz, hw, {==})
    case Bk.Term.Ann{+a0, +a1}:
      wfn.wl11.nm(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, Bk.Term.Ann{a0, a1}, jv, himg, hat, hwin, hsz, hw, {==})
    case Bk.Term.Let{+a0, +a1, +a2}:
      wfn.wl11.nm(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, Bk.Term.Let{a0, a1, a2}, jv, himg, hat, hwin, hsz, hw, {==})
    case Bk.Term.Typ{+a0}:
      wfn.wl11.nm(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, Bk.Term.Typ{a0}, jv, himg, hat, hwin, hsz, hw, {==})
    case Bk.Term.Min{+a0, +a1}:
      wfn.wl11.nm(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, Bk.Term.Min{a0, a1}, jv, himg, hat, hwin, hsz, hw, {==})
    case Bk.Term.All{+a0, +a1, +a2}:
      wfn.wl11.nm(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, Bk.Term.All{a0, a1, a2}, jv, himg, hat, hwin, hsz, hw, {==})
    case Bk.Term.Lam{+a0, +a1}:
      wfn.wl11.nm(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, Bk.Term.Lam{a0, a1}, jv, himg, hat, hwin, hsz, hw, {==})
    case Bk.Term.App{+a0, +a1, +a2}:
      wfn.wl11.nm(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, Bk.Term.App{a0, a1, a2}, jv, himg, hat, hwin, hsz, hw, {==})
    case Bk.Term.Sig{+a0, +a1, +a2}:
      wfn.wl11.nm(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, Bk.Term.Sig{a0, a1, a2}, jv, himg, hat, hwin, hsz, hw, {==})
    case Bk.Term.Tup{+a0, +a1, +a2}:
      wfn.wl11.nm(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, Bk.Term.Tup{a0, a1, a2}, jv, himg, hat, hwin, hsz, hw, {==})
    case Bk.Term.Prj{+a0}:
      wfn.wl11.nm(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, Bk.Term.Prj{a0}, jv, himg, hat, hwin, hsz, hw, {==})
    case Bk.Term.Enu{+a0}:
      wfn.wl11.nm(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, Bk.Term.Enu{a0}, jv, himg, hat, hwin, hsz, hw, {==})
    case Bk.Term.Lab{+a0}:
      wfn.wl11.nm(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, Bk.Term.Lab{a0}, jv, himg, hat, hwin, hsz, hw, {==})
    case Bk.Term.Mat{+kx, +hx, +mx}:
      wfn.wl11.mat(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, kx, hx, mx, jv, g, himg, hat, hwin, er, hsz, hw,
        c2 => j2 => g2 => himg2 => hat2 => hwin2 => er2 => hsz2 => hw2 => wfn.wl11(hx, funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c2, j2, g2, himg2, hat2, hwin2, er2, hsz2, hw2))
    case Bk.Term.Efq{}:
      wfn.wl11.nm(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, Bk.Term.Efq{}, jv, himg, hat, hwin, hsz, hw, {==})
    case Bk.Term.Eql{+a0, +a1, +a2}:
      wfn.wl11.nm(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, Bk.Term.Eql{a0, a1, a2}, jv, himg, hat, hwin, hsz, hw, {==})
    case Bk.Term.Rfl{}:
      wfn.wl11.nm(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, Bk.Term.Rfl{}, jv, himg, hat, hwin, hsz, hw, {==})
    case Bk.Term.Rwt{+a0, +a1, +a2}:
      wfn.wl11.nm(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, Bk.Term.Rwt{a0, a1, a2}, jv, himg, hat, hwin, hsz, hw, {==})


# the exits of the loop on register 12
type wfn.wl12.P<-x: Hp.Cx, -s: Cr.Cir.State, -tc: U32, -ca: U32, -ce: U32, -nn: U32, -wx: U32, -wq: U32, -b8: U32, -b9: U32, -b10: U32, -ds: List<&2, Bk.Def>, -E: List<&2, A.Ag>, -q: Bk.Quan, -k: Bool, -rest: List<&2, A.Ag>, -W0: A.AW, -S0: Nat, -o: U32, -mU: U32, -z: Cr.Cir.State> is Data:
  wfn.wl12.P.z{c2: U32, t2: Bk.Term, jv: U32, ez: {z == Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, o, c2, mU, jv, 0, 0]) : Cr.Cir.State},
    hj: {U32.is_eq(jv, 0) == True{} : Bool}, himg2: {Hp.V.img(x, Lg.St.cells(s), c2) == True{} : Bool}, hat2: {Hp.V.is(Hp.V.at(x, s, c2, 0n), t2) == True{} : Bool}, hwin2: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c2), x) == True{} : Bool},
    hsz2: N.Le(1n+Pg.Term.size(t2), S0), hw2: {W0 == A.AM.walk(ds, t2, E, wfn.U(U32.to_nat(jv), q, k, rest)) : A.AW}}
  wfn.wl12.P.n{c2: U32, jv: U32, ez: {z == Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, o, c2, mU, jv, 0, 0]) : Cr.Cir.State}, hj: {U32.is_eq(jv, 0) == False{} : Bool}}


# the loop on register 12 stops
def wfn.wl12.x(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +s: Cr.Cir.State, +b: Nat,
  +tc: U32, +ca: U32, +ce: U32, +nn: U32, +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32,
  +ds: List<&2, Bk.Def>, +E: List<&2, A.Ag>, +q: Bk.Quan, +k: Bool, +rest: List<&2, A.Ag>,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hfix: {Hp.Fix(x, s) == True{} : Bool}, -W0: A.AW, +S0: Nat, +o: U32, +mU: U32,
  +c: U32, +t: Bk.Term, +jv: U32,
  +himg: {Hp.V.img(x, Lg.St.cells(s), c) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, s, c, 0n), t) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c), x) == True{} : Bool},
  +hsz: N.Le(1n+Pg.Term.size(t), S0), +hw: {W0 == A.AM.walk(ds, t, E, wfn.U(U32.to_nat(jv), q, k, rest)) : A.AW},
  +v: U32, +he: {Cr.Cir.eval.in(True{}, wfn.cw(12n), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, o, c, mU, jv, 0, 0])) == Some{v} : Maybe<&2, U32>},
  +hz: {U32.is_zero(v) == True{} : Bool},
  +bj: Bool, +hj: {U32.is_eq(jv, 0) == bj : Bool}) ->
  Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.cw(12n), wfn.bw(12n)), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, o, c, mU, jv, 0, 0]), b, z => wfn.wl12.P<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, W0, S0, o, mU, z>, Lg.No):
  match bj:
    case True{}:
      Lg.tot.while.done.go(funcs, True{}, wfn.cw(12n), wfn.bw(12n), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, o, c, mU, jv, 0, 0]), b, z => wfn.wl12.P<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, W0, S0, o, mU, z>, Lg.No, v, he, hz,
        wfn.wl12.P.z{c, t, jv, {==}, hj, himg, hat, hwin, hsz, hw})
    case False{}:
      Lg.tot.while.done.go(funcs, True{}, wfn.cw(12n), wfn.bw(12n), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, o, c, mU, jv, 0, 0]), b, z => wfn.wl12.P<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, W0, S0, o, mU, z>, Lg.No, v, he, hz,
        wfn.wl12.P.n{c, jv, {==}, hj})


# at a term that is no Mat, the loop on register 12 stops
def wfn.wl12.nm(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +s: Cr.Cir.State, +b: Nat,
  +tc: U32, +ca: U32, +ce: U32, +nn: U32, +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32,
  +ds: List<&2, Bk.Def>, +E: List<&2, A.Ag>, +q: Bk.Quan, +k: Bool, +rest: List<&2, A.Ag>,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hfix: {Hp.Fix(x, s) == True{} : Bool}, -W0: A.AW, +S0: Nat, +o: U32, +mU: U32,
  +c: U32, +t: Bk.Term, +jv: U32,
  +himg: {Hp.V.img(x, Lg.St.cells(s), c) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, s, c, 0n), t) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c), x) == True{} : Bool},
  +hsz: N.Le(1n+Pg.Term.size(t), S0), +hw: {W0 == A.AM.walk(ds, t, E, wfn.U(U32.to_nat(jv), q, k, rest)) : A.AW},
  +hne: {U32.is_eq(Hp.V.tag(t), 14) == False{} : Bool}) ->
  Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.cw(12n), wfn.bw(12n)), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, o, c, mU, jv, 0, 0]), b, z => wfn.wl12.P<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, W0, S0, o, mU, z>, Lg.No):
  +RS = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, o, c, mU, jv, 0, 0] : List<&2, U32>}
  +st = Wk.wk.with_regs(s, RS)
  +hic = Wk.wk.fix_is_cell_img(x, s, c, hfix, himg)
  +egr = Wk.wk.wr_g(True{}, s, RS, 12n)
  +et = wfn.etg(s, RS, Mc.M.g(12n), c, egr, hic)
  +ef = wfn.ef(s, RS, 2n, Mc.M.g(12n), c, egr, hic)
  +tg = Hp.Tg(Lg.St.cells(s), c)
  +fd = Hp.Fd(2n, Lg.St.cells(s), c)
  +ha = Wk.wk.eval_op(True{}, Cr.Cir.Op.ne{}, Mc.M.g(14n), Mc.M.c(0), st, jv, 0, Wk.wk.wr_g(True{}, s, RS, 14n), {==})
  +hb = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(12n)), Mc.M.c(Mc.T.mat()), st, tg, 14, et, {==})
  +hc = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.f(2n, Mc.M.g(12n)), Mc.M.c(Mc.N.unit()), st, fd, Mc.N.unit(), ef, {==})
  +hbc = wfn.eand(st, Mc.M.eq(Mc.M.tag(Mc.M.g(12n)), Mc.M.c(Mc.T.mat())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(12n)), Mc.M.c(Mc.N.unit())),
    U32.is_eq(tg, 14), U32.is_eq(fd, Mc.N.unit()), hb, hc)
  +he = wfn.eand(st, Mc.M.ne(Mc.M.g(14n), Mc.M.c(0)), Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(12n)), Mc.M.c(Mc.T.mat())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(12n)), Mc.M.c(Mc.N.unit()))),
    Bool.not(U32.is_eq(jv, 0)), U32.is_eq(tg, 14) && U32.is_eq(fd, Mc.N.unit()), ha, hbc)
  +V = Bool.to_u32(Bool.not(U32.is_eq(jv, 0)) && (U32.is_eq(tg, 14) && U32.is_eq(fd, Mc.N.unit())))
  +etg = wfn.tag_ne(x, s, c, t, 14, hat, hne, N.toLe(1n+U32.to_nat(14), 19n, {==}))
  +nb = Bool.not(U32.is_eq(jv, 0))
  +hz = {(%Equal.sym(Bool, U32.is_eq(tg, 14), False{}, etg) : {U32.is_zero(Bool.to_u32(nb && (_ && U32.is_eq(fd, Mc.N.unit())))) == True{} : Bool};
      (%Equal.sym(Bool, nb && False{}, False{}, wfn.andf(nb)) : {U32.is_zero(Bool.to_u32(_)) == True{} : Bool}; {==})) :
    {U32.is_zero(V) == True{} : Bool}}
  wfn.wl12.x(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, t, jv, himg, hat, hwin, hsz, hw, V, he, hz, U32.is_eq(jv, 0), {==})


# at a Mat on the unit label, with a unit left: a step
def wfn.wl12.st(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +s: Cr.Cir.State, +b: Nat,
  +tc: U32, +ca: U32, +ce: U32, +nn: U32, +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32,
  +ds: List<&2, Bk.Def>, +E: List<&2, A.Ag>, +q: Bk.Quan, +k: Bool, +rest: List<&2, A.Ag>,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hfix: {Hp.Fix(x, s) == True{} : Bool}, -W0: A.AW, +S0: Nat, +o: U32, +mU: U32,
  +c: U32, +kx: List<&2, Word(8n)>, +hx: Bk.Term, +mx: Bk.Term, +jv: U32, +g: Nat,
  +himg: {Hp.V.img(x, Lg.St.cells(s), c) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, s, c, 0n), Bk.Term.Mat{kx, hx, mx}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c), x) == True{} : Bool},
  +er: {Hp.V.tm(g, x, Lg.St.cells(s), c, 0n) == Some{Bk.Term.Mat{kx, hx, mx}} : Maybe<&2, Bk.Term>},
  +hsz: N.Le(1n+Pg.Term.size(Bk.Term.Mat{kx, hx, mx}), S0), +hw: {W0 == A.AM.walk(ds, Bk.Term.Mat{kx, hx, mx}, E, wfn.U(U32.to_nat(jv), q, k, rest)) : A.AW},
  +hj: {U32.is_eq(jv, 0) == False{} : Bool}, +hl: {Sd.Name.is_eq(Pg.Program.name.unit(), kx) == True{} : Bool},
  krec: @+c2: U32 -> @+j2: U32 -> @+g2: Nat -> @+himg2: {Hp.V.img(x, Lg.St.cells(s), c2) == True{} : Bool} -> @+hat2: {Hp.V.is(Hp.V.at(x, s, c2, 0n), hx) == True{} : Bool} -> @+hwin2: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c2), x) == True{} : Bool} -> @+er2: {Hp.V.tm(g2, x, Lg.St.cells(s), c2, 0n) == Some{hx} : Maybe<&2, Bk.Term>} ->
    @+hsz2: N.Le(1n+Pg.Term.size(hx), S0) -> @+hw2: {W0 == A.AM.walk(ds, hx, E, wfn.U(U32.to_nat(j2), q, k, rest)) : A.AW} -> Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.cw(12n), wfn.bw(12n)), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, o, c2, mU, j2, 0, 0]), b, z => wfn.wl12.P<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, W0, S0, o, mU, z>, Lg.No)) ->
  Lg.Tot.go(funcs, True{}, wfn.bw(12n), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, o, c, mU, jv, 0, 0]), b, z => Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.cw(12n), wfn.bw(12n)), z, b, z => wfn.wl12.P<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, W0, S0, o, mU, z>, Lg.No), Lg.No):
  -QW = {z => Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.cw(12n), wfn.bw(12n)), z, b, z => wfn.wl12.P<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, W0, S0, o, mU, z>, Lg.No) : Cr.Cir.State -> Type}
  -GG = {Lg.Tot.go(funcs, True{}, wfn.bw(12n), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, o, c, mU, jv, 0, 0]), b, QW, Lg.No) : Type}
  +RS = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, o, c, mU, jv, 0, 0] : List<&2, U32>}
  +hic = Wk.wk.fix_is_cell_img(x, s, c, hfix, himg)
  +egr = Wk.wk.wr_g(True{}, s, RS, 12n)
  +p3 = Hp.Fd(3n, Lg.St.cells(s), c)
  +ef3 = wfn.ef(s, RS, 3n, Mc.M.g(12n), c, egr, hic)
  +etg = Wk.wk.tag_of(x, s, c, Bk.Term.Mat{kx, hx, mx}, 14, {==}, hat, {==})
  +j2 = U32.sub(jv, 1)
  +en = Wk.wk.u32_sub1_nat(jv, hj)
  +ys2 = wfn.U(U32.to_nat(j2), q, k, rest)
  +hw1 = {(%Equal.sym(Nat, 1n+U32.to_nat(j2), U32.to_nat(jv), en) : {W0 == A.AM.walk(ds, Bk.Term.Mat{kx, hx, mx}, E, wfn.U(_, q, k, rest)) : A.AW}; hw) :
    {W0 == A.AM.walk(ds, Bk.Term.Mat{kx, hx, mx}, E, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, ys2}) : A.AW}}
  +hw2 = Equal.trans(A.AW, W0, A.AM.walk(ds, Bk.Term.Mat{kx, hx, mx}, E, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, ys2}), A.AM.walk(ds, hx, E, ys2), hw1,
    wfn.w_mat_hit(ds, kx, hx, mx, E, q, k, Pg.Program.name.unit(), ys2, hq, hl))
  +hsz2 = N.le_trans(1n+Pg.Term.size(hx), Pg.Term.size(Bk.Term.Mat{kx, hx, mx}), S0, wfn.sz_mat_h(kx, hx, mx), N.weaken(Pg.Term.size(Bk.Term.Mat{kx, hx, mx}), S0, hsz))
  wfn.ch_mat(x, s, c, kx, hx, mx, h307, himg, hat, hwin, GG,
    himgp => himgh => hath => hwinh => himgm => hatm => hwinm =>
    wfn.rd_mat.go(g, x, Lg.St.cells(s), c, kx, hx, mx, er, etg, GG, g2 => eg => erh => erm => (
      +hicp = Wk.wk.fix_is_cell_img(x, s, p3, hfix, himgp)
      +ch = Hp.Fd(2n, Lg.St.cells(s), p3)
      +ef23 = wfn.ef(s, RS, 2n, Mc.M.f(3n, Mc.M.g(12n)), p3, ef3, hicp)
      +RSb = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, o, ch, mU, jv, 0, 0] : List<&2, U32>}
      +RSc = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, o, ch, mU, j2, 0, 0] : List<&2, U32>}
      +ej = Wk.wk.eval_op(True{}, Cr.Cir.Op.sub{}, Mc.M.g(14n), Mc.M.c(1), Wk.wk.with_regs(s, RSb), jv, 1, Wk.wk.wr_g(True{}, s, RSb, 14n), {==})
      trec = krec(ch, j2, g2, himgh, hath, hwinh, erh, hsz2, hw2)
      t2 = WP.wp.set_seq_wr(funcs, True{}, 14n, Mc.M.sub(Mc.M.g(14n), Mc.M.c(1)), Cr.Cir.Stmt.nop{}, s, RSb, b, QW, j2, ej, {==},
        Wk.wk.tot_nop(funcs, True{}, Wk.wk.with_regs(s, RSc), b, QW, Lg.No, trec))
      WP.wp.set_seq_wr(funcs, True{}, 12n, Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(12n))), Mc.M.do([Mc.M.set(14n, Mc.M.sub(Mc.M.g(14n), Mc.M.c(1)))]),
        s, RS, b, QW, ch, ef23, {==}, t2))))

# at a Mat: the label and the count decide
def wfn.wl12.mb(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +s: Cr.Cir.State, +b: Nat,
  +tc: U32, +ca: U32, +ce: U32, +nn: U32, +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32,
  +ds: List<&2, Bk.Def>, +E: List<&2, A.Ag>, +q: Bk.Quan, +k: Bool, +rest: List<&2, A.Ag>,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hfix: {Hp.Fix(x, s) == True{} : Bool}, -W0: A.AW, +S0: Nat, +o: U32, +mU: U32,
  +c: U32, +kx: List<&2, Word(8n)>, +hx: Bk.Term, +mx: Bk.Term, +jv: U32, +g: Nat,
  +himg: {Hp.V.img(x, Lg.St.cells(s), c) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, s, c, 0n), Bk.Term.Mat{kx, hx, mx}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c), x) == True{} : Bool},
  +er: {Hp.V.tm(g, x, Lg.St.cells(s), c, 0n) == Some{Bk.Term.Mat{kx, hx, mx}} : Maybe<&2, Bk.Term>},
  +hsz: N.Le(1n+Pg.Term.size(Bk.Term.Mat{kx, hx, mx}), S0), +hw: {W0 == A.AM.walk(ds, Bk.Term.Mat{kx, hx, mx}, E, wfn.U(U32.to_nat(jv), q, k, rest)) : A.AW},
  +v: U32, +he: {Cr.Cir.eval.in(True{}, wfn.cw(12n), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, o, c, mU, jv, 0, 0])) == Some{v} : Maybe<&2, U32>},
  +ev: {v == Bool.to_u32(Bool.not(U32.is_eq(jv, 0)) && Sd.Name.is_eq(Pg.Program.name.unit(), kx)) : U32},
  +bj: Bool, +hj: {U32.is_eq(jv, 0) == bj : Bool}, +bl: Bool, +hl: {Sd.Name.is_eq(Pg.Program.name.unit(), kx) == bl : Bool},
  krec: @+c2: U32 -> @+j2: U32 -> @+g2: Nat -> @+himg2: {Hp.V.img(x, Lg.St.cells(s), c2) == True{} : Bool} -> @+hat2: {Hp.V.is(Hp.V.at(x, s, c2, 0n), hx) == True{} : Bool} -> @+hwin2: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c2), x) == True{} : Bool} -> @+er2: {Hp.V.tm(g2, x, Lg.St.cells(s), c2, 0n) == Some{hx} : Maybe<&2, Bk.Term>} ->
    @+hsz2: N.Le(1n+Pg.Term.size(hx), S0) -> @+hw2: {W0 == A.AM.walk(ds, hx, E, wfn.U(U32.to_nat(j2), q, k, rest)) : A.AW} -> Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.cw(12n), wfn.bw(12n)), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, o, c2, mU, j2, 0, 0]), b, z => wfn.wl12.P<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, W0, S0, o, mU, z>, Lg.No)) ->
  Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.cw(12n), wfn.bw(12n)), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, o, c, mU, jv, 0, 0]), b, z => wfn.wl12.P<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, W0, S0, o, mU, z>, Lg.No):
  match bj bl:
    case True{} _:
      +hz = {(%Equal.sym(U32, v, Bool.to_u32(Bool.not(U32.is_eq(jv, 0)) && Sd.Name.is_eq(Pg.Program.name.unit(), kx)), ev) : {U32.is_zero(_) == True{} : Bool};
          (%Equal.sym(Bool, U32.is_eq(jv, 0), True{}, hj) : {U32.is_zero(Bool.to_u32(Bool.not(_) && Sd.Name.is_eq(Pg.Program.name.unit(), kx))) == True{} : Bool}; {==})) :
        {U32.is_zero(v) == True{} : Bool}}
      wfn.wl12.x(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, Bk.Term.Mat{kx, hx, mx}, jv, himg, hat, hwin, hsz, hw, v, he, hz, True{}, hj)
    case False{} False{}:
      +hz = {(%Equal.sym(U32, v, Bool.to_u32(Bool.not(U32.is_eq(jv, 0)) && Sd.Name.is_eq(Pg.Program.name.unit(), kx)), ev) : {U32.is_zero(_) == True{} : Bool};
          (%Equal.sym(Bool, U32.is_eq(jv, 0), False{}, hj) : {U32.is_zero(Bool.to_u32(Bool.not(_) && Sd.Name.is_eq(Pg.Program.name.unit(), kx))) == True{} : Bool};
          (%Equal.sym(Bool, Sd.Name.is_eq(Pg.Program.name.unit(), kx), False{}, hl) : {U32.is_zero(Bool.to_u32(True{} && _)) == True{} : Bool}; {==}))) :
        {U32.is_zero(v) == True{} : Bool}}
      wfn.wl12.x(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, Bk.Term.Mat{kx, hx, mx}, jv, himg, hat, hwin, hsz, hw, v, he, hz, False{}, hj)
    case False{} True{}:
      +hnz = {(%Equal.sym(U32, v, Bool.to_u32(Bool.not(U32.is_eq(jv, 0)) && Sd.Name.is_eq(Pg.Program.name.unit(), kx)), ev) : {U32.is_zero(_) == False{} : Bool};
          (%Equal.sym(Bool, U32.is_eq(jv, 0), False{}, hj) : {U32.is_zero(Bool.to_u32(Bool.not(_) && Sd.Name.is_eq(Pg.Program.name.unit(), kx))) == False{} : Bool};
          (%Equal.sym(Bool, Sd.Name.is_eq(Pg.Program.name.unit(), kx), True{}, hl) : {U32.is_zero(Bool.to_u32(True{} && _)) == False{} : Bool}; {==}))) :
        {U32.is_zero(v) == False{} : Bool}}
      Lg.tot.while.step.go(funcs, True{}, wfn.cw(12n), wfn.bw(12n), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, o, c, mU, jv, 0, 0]), b, z => wfn.wl12.P<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, W0, S0, o, mU, z>, Lg.No, v, he, hnz,
        wfn.wl12.st(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, kx, hx, mx, jv, g, himg, hat, hwin, er, hsz, hw, hj, hl, krec))

# at a Mat
def wfn.wl12.mat(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +s: Cr.Cir.State, +b: Nat,
  +tc: U32, +ca: U32, +ce: U32, +nn: U32, +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32,
  +ds: List<&2, Bk.Def>, +E: List<&2, A.Ag>, +q: Bk.Quan, +k: Bool, +rest: List<&2, A.Ag>,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hfix: {Hp.Fix(x, s) == True{} : Bool}, -W0: A.AW, +S0: Nat, +o: U32, +mU: U32,
  +c: U32, +kx: List<&2, Word(8n)>, +hx: Bk.Term, +mx: Bk.Term, +jv: U32, +g: Nat,
  +himg: {Hp.V.img(x, Lg.St.cells(s), c) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, s, c, 0n), Bk.Term.Mat{kx, hx, mx}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c), x) == True{} : Bool},
  +er: {Hp.V.tm(g, x, Lg.St.cells(s), c, 0n) == Some{Bk.Term.Mat{kx, hx, mx}} : Maybe<&2, Bk.Term>},
  +hsz: N.Le(1n+Pg.Term.size(Bk.Term.Mat{kx, hx, mx}), S0), +hw: {W0 == A.AM.walk(ds, Bk.Term.Mat{kx, hx, mx}, E, wfn.U(U32.to_nat(jv), q, k, rest)) : A.AW},
  krec: @+c2: U32 -> @+j2: U32 -> @+g2: Nat -> @+himg2: {Hp.V.img(x, Lg.St.cells(s), c2) == True{} : Bool} -> @+hat2: {Hp.V.is(Hp.V.at(x, s, c2, 0n), hx) == True{} : Bool} -> @+hwin2: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c2), x) == True{} : Bool} -> @+er2: {Hp.V.tm(g2, x, Lg.St.cells(s), c2, 0n) == Some{hx} : Maybe<&2, Bk.Term>} ->
    @+hsz2: N.Le(1n+Pg.Term.size(hx), S0) -> @+hw2: {W0 == A.AM.walk(ds, hx, E, wfn.U(U32.to_nat(j2), q, k, rest)) : A.AW} -> Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.cw(12n), wfn.bw(12n)), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, o, c2, mU, j2, 0, 0]), b, z => wfn.wl12.P<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, W0, S0, o, mU, z>, Lg.No)) ->
  Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.cw(12n), wfn.bw(12n)), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, o, c, mU, jv, 0, 0]), b, z => wfn.wl12.P<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, W0, S0, o, mU, z>, Lg.No):
  +RS = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, o, c, mU, jv, 0, 0] : List<&2, U32>}
  +st = Wk.wk.with_regs(s, RS)
  +hic = Wk.wk.fix_is_cell_img(x, s, c, hfix, himg)
  +egr = Wk.wk.wr_g(True{}, s, RS, 12n)
  +et = wfn.etg(s, RS, Mc.M.g(12n), c, egr, hic)
  +ef = wfn.ef(s, RS, 2n, Mc.M.g(12n), c, egr, hic)
  +tg = Hp.Tg(Lg.St.cells(s), c)
  +fd = Hp.Fd(2n, Lg.St.cells(s), c)
  +ha = Wk.wk.eval_op(True{}, Cr.Cir.Op.ne{}, Mc.M.g(14n), Mc.M.c(0), st, jv, 0, Wk.wk.wr_g(True{}, s, RS, 14n), {==})
  +hb = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(12n)), Mc.M.c(Mc.T.mat()), st, tg, 14, et, {==})
  +hc = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.f(2n, Mc.M.g(12n)), Mc.M.c(Mc.N.unit()), st, fd, Mc.N.unit(), ef, {==})
  +hbc = wfn.eand(st, Mc.M.eq(Mc.M.tag(Mc.M.g(12n)), Mc.M.c(Mc.T.mat())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(12n)), Mc.M.c(Mc.N.unit())),
    U32.is_eq(tg, 14), U32.is_eq(fd, Mc.N.unit()), hb, hc)
  +he = wfn.eand(st, Mc.M.ne(Mc.M.g(14n), Mc.M.c(0)), Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(12n)), Mc.M.c(Mc.T.mat())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(12n)), Mc.M.c(Mc.N.unit()))),
    Bool.not(U32.is_eq(jv, 0)), U32.is_eq(tg, 14) && U32.is_eq(fd, Mc.N.unit()), ha, hbc)
  +V = Bool.to_u32(Bool.not(U32.is_eq(jv, 0)) && (U32.is_eq(tg, 14) && U32.is_eq(fd, Mc.N.unit())))
  +etg = Wk.wk.tag_of(x, s, c, Bk.Term.Mat{kx, hx, mx}, 14, {==}, hat, {==})
  +hlab = Wk.wk.fix_lab_unit(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(s), Wk.wk.imgok_fixed(x, Lg.St.cells(s), Wk.wk.fix_imgok(x, s, hfix)))
  +enm = wfn.mat_lab(g, x, Lg.St.cells(s), c, kx, hx, mx, Mc.N.unit(), Pg.Program.name.unit(), er, hlab)
  +nb = Bool.not(U32.is_eq(jv, 0))
  +ev = {(%Equal.sym(U32, tg, 14, etg) : {Bool.to_u32(nb && (U32.is_eq(_, 14) && U32.is_eq(fd, Mc.N.unit()))) == Bool.to_u32(nb && Sd.Name.is_eq(Pg.Program.name.unit(), kx)) : U32};
      (%Equal.sym(Bool, U32.is_eq(fd, Mc.N.unit()), Sd.Name.is_eq(Pg.Program.name.unit(), kx), enm) : {Bool.to_u32(nb && (True{} && _)) == Bool.to_u32(nb && Sd.Name.is_eq(Pg.Program.name.unit(), kx)) : U32}; {==})) :
    {V == Bool.to_u32(nb && Sd.Name.is_eq(Pg.Program.name.unit(), kx)) : U32}}
  wfn.wl12.mb(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, kx, hx, mx, jv, g, himg, hat, hwin, er, hsz, hw, V, he, ev, U32.is_eq(jv, 0), {==}, Sd.Name.is_eq(Pg.Program.name.unit(), kx), {==}, krec)


# the loop on register 12: Mat cells on unit labels eat the units
def wfn.wl12(t: Bk.Term, +funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +s: Cr.Cir.State, +b: Nat,
  +tc: U32, +ca: U32, +ce: U32, +nn: U32, +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32,
  +ds: List<&2, Bk.Def>, +E: List<&2, A.Ag>, +q: Bk.Quan, +k: Bool, +rest: List<&2, A.Ag>,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hfix: {Hp.Fix(x, s) == True{} : Bool}, -W0: A.AW, +S0: Nat, +o: U32, +mU: U32,
  +c: U32, +jv: U32, +g: Nat,
  +himg: {Hp.V.img(x, Lg.St.cells(s), c) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, s, c, 0n), t) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c), x) == True{} : Bool},
  +er: {Hp.V.tm(g, x, Lg.St.cells(s), c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
  +hsz: N.Le(1n+Pg.Term.size(t), S0), +hw: {W0 == A.AM.walk(ds, t, E, wfn.U(U32.to_nat(jv), q, k, rest)) : A.AW}) ->
  Lg.Tot.go(funcs, True{}, Mc.M.while(wfn.cw(12n), wfn.bw(12n)), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, o, c, mU, jv, 0, 0]), b, z => wfn.wl12.P<x, s, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, W0, S0, o, mU, z>, Lg.No):
  match t:
    case Bk.Term.Var{+a0}:
      wfn.wl12.nm(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, Bk.Term.Var{a0}, jv, himg, hat, hwin, hsz, hw, {==})
    case Bk.Term.Ref{+a0}:
      wfn.wl12.nm(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, Bk.Term.Ref{a0}, jv, himg, hat, hwin, hsz, hw, {==})
    case Bk.Term.Ann{+a0, +a1}:
      wfn.wl12.nm(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, Bk.Term.Ann{a0, a1}, jv, himg, hat, hwin, hsz, hw, {==})
    case Bk.Term.Let{+a0, +a1, +a2}:
      wfn.wl12.nm(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, Bk.Term.Let{a0, a1, a2}, jv, himg, hat, hwin, hsz, hw, {==})
    case Bk.Term.Typ{+a0}:
      wfn.wl12.nm(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, Bk.Term.Typ{a0}, jv, himg, hat, hwin, hsz, hw, {==})
    case Bk.Term.Min{+a0, +a1}:
      wfn.wl12.nm(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, Bk.Term.Min{a0, a1}, jv, himg, hat, hwin, hsz, hw, {==})
    case Bk.Term.All{+a0, +a1, +a2}:
      wfn.wl12.nm(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, Bk.Term.All{a0, a1, a2}, jv, himg, hat, hwin, hsz, hw, {==})
    case Bk.Term.Lam{+a0, +a1}:
      wfn.wl12.nm(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, Bk.Term.Lam{a0, a1}, jv, himg, hat, hwin, hsz, hw, {==})
    case Bk.Term.App{+a0, +a1, +a2}:
      wfn.wl12.nm(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, Bk.Term.App{a0, a1, a2}, jv, himg, hat, hwin, hsz, hw, {==})
    case Bk.Term.Sig{+a0, +a1, +a2}:
      wfn.wl12.nm(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, Bk.Term.Sig{a0, a1, a2}, jv, himg, hat, hwin, hsz, hw, {==})
    case Bk.Term.Tup{+a0, +a1, +a2}:
      wfn.wl12.nm(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, Bk.Term.Tup{a0, a1, a2}, jv, himg, hat, hwin, hsz, hw, {==})
    case Bk.Term.Prj{+a0}:
      wfn.wl12.nm(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, Bk.Term.Prj{a0}, jv, himg, hat, hwin, hsz, hw, {==})
    case Bk.Term.Enu{+a0}:
      wfn.wl12.nm(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, Bk.Term.Enu{a0}, jv, himg, hat, hwin, hsz, hw, {==})
    case Bk.Term.Lab{+a0}:
      wfn.wl12.nm(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, Bk.Term.Lab{a0}, jv, himg, hat, hwin, hsz, hw, {==})
    case Bk.Term.Mat{+kx, +hx, +mx}:
      wfn.wl12.mat(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, kx, hx, mx, jv, g, himg, hat, hwin, er, hsz, hw,
        c2 => j2 => g2 => himg2 => hat2 => hwin2 => er2 => hsz2 => hw2 => wfn.wl12(hx, funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c2, j2, g2, himg2, hat2, hwin2, er2, hsz2, hw2))
    case Bk.Term.Efq{}:
      wfn.wl12.nm(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, Bk.Term.Efq{}, jv, himg, hat, hwin, hsz, hw, {==})
    case Bk.Term.Eql{+a0, +a1, +a2}:
      wfn.wl12.nm(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, Bk.Term.Eql{a0, a1, a2}, jv, himg, hat, hwin, hsz, hw, {==})
    case Bk.Term.Rfl{}:
      wfn.wl12.nm(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, Bk.Term.Rfl{}, jv, himg, hat, hwin, hsz, hw, {==})
    case Bk.Term.Rwt{+a0, +a1, +a2}:
      wfn.wl12.nm(funcs, x, s, b, tc, ca, ce, nn, wx, wq, b8, b9, b10, ds, E, q, k, rest, hq, h307, hfix, W0, S0, o, mU, c, Bk.Term.Rwt{a0, a1, a2}, jv, himg, hat, hwin, hsz, hw, {==})


# The end of the fast path
# ------------------------

# a Nat value has the potential of a labelled tuple
def wfn.pot_nat(n: Nat) -> {Wk.wk.pot_tm(Hp.V.nat(n)) == 2n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      {==}

def wfn.F(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term, +e: List<&2, A.Ag>, +q: Bk.Quan, +k: Bool,
  +ax: Bk.Term, +rest: List<&2, A.Ag>) -> Cr.Cir.State -> Type:
  s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
    s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), s3), Lg.No)

def wfn.K4(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term, +e: List<&2, A.Ag>, +q: Bk.Quan, +k: Bool,
  +ax: Bk.Term, +rest: List<&2, A.Ag>) -> Cr.Cir.State -> Type:
  s4 => Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, I.Cells.bytes(Hp.Cx.fi(x), N),
    wfn.F(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No)

def wfn.ifz() -> Cr.Cir.Stmt:
  Mc.M.if(Mc.M.eq(Mc.M.g(15n), Mc.M.c(2)), wfn.p2(), wfn.p3())

def wfn.b3() -> Cr.Cir.Stmt:
  Mc.M.do([Mc.M.set(12n, Mc.M.f(2n, Mc.M.g(11n))), Mc.M.while(wfn.cw(12n), wfn.bw(12n)),
    Mc.M.when(Mc.M.eq(Mc.M.g(14n), Mc.M.c(0)), wfn.cl())])

def wfn.not_t(b: Bool, +h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.bool.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def wfn.tag_is(+x: Hp.Cx, +S: Cr.Cir.State, +c: U32, +t: Bk.Term, +kk: U32,
  +hat: {Hp.V.is(Hp.V.at(x, S, c, 0n), t) == True{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(S), c) == kk : U32},
  +hk: {Hp.V.tag.of(kk) == kk : U32}) -> {Hp.V.tag(t) == kk : U32}:
  +et = Wk.wk.v_is_some(Hp.V.at(x, S, c, 0n), t, hat)
  +ht = Hp.view.tag(U32.to_nat(Lg.St.next(S)), x, Lg.St.cells(S), c, 0n, t, et)
  Equal.trans(U32, Hp.V.tag(t), Hp.V.tag.of(Hp.Tg(Lg.St.cells(S), c)), kk, Equal.sym(U32, Hp.V.tag.of(Hp.Tg(Lg.St.cells(S), c)), Hp.V.tag(t), ht),
    Equal.trans(U32, Hp.V.tag.of(Hp.Tg(Lg.St.cells(S), c)), Hp.V.tag.of(kk), kk,
      Equal.cong(U32, U32, z => Hp.V.tag.of(z), Hp.Tg(Lg.St.cells(S), c), kk, htg), hk))

def wfn.lam_qn(+x: Hp.Cx, +S: Cr.Cir.State, +c: U32, +p: Bk.Quan, +f: Bk.Term,
  +hat: {Hp.V.is(Hp.V.at(x, S, c, 0n), Bk.Term.Lam{p, f}) == True{} : Bool}) ->
  {Hp.Qn(Lg.St.cells(S), c) == Mc.Img.quan(p) : U32}:
  Wk.wk.u32_eq_ok(Hp.Qn(Lg.St.cells(S), c), Mc.Img.quan(p),
    Wk.wk.chk_q(x, Lg.St.cells(S), c, 0n, Bk.Term.Lam{p, f},
      Hp.view.chk(U32.to_nat(Lg.St.next(S)), x, Lg.St.cells(S), c, 0n, Bk.Term.Lam{p, f},
        Wk.wk.v_is_some(Hp.V.at(x, S, c, 0n), Bk.Term.Lam{p, f}, hat))))

def wfn.coerce(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +stmt: Cr.Cir.Stmt,
  +stA: Cr.Cir.State, +stB: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type,
  +e: {stA == stB : Cr.Cir.State}, t: Lg.Tot.go(funcs, in_func, stmt, stB, b, Q, Lg.No)) ->
  Lg.Tot.go(funcs, in_func, stmt, stA, b, Q, Lg.No):
  %Equal.sym(Cr.Cir.State, stA, stB, e) : Lg.Tot.go(funcs, in_func, stmt, _, b, Q, Lg.No)
  t

# the general path, at any registers 11 to 15
def wfn.fb(unpack_fn: WP.wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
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
  +r11: U32, +r12: U32, +r13: U32, +r14: U32, +r15: U32) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([WP.wp.prj_when_u()]), Wk.wk.with_regs(Wk.wk.with_regs(M, cregs), [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, r11, r12, r13, r14, r15, 0]), I.Cells.bytes(Hp.Cx.fi(x), N), wfn.F(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No):
  +RS = {[tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, r11, r12, r13, r14, r15, 0] : List<&2, U32>}
  wfn.coerce(R.Funcs(extra), True{}, Mc.M.do([WP.wp.prj_when_u()]), Wk.wk.with_regs(Wk.wk.with_regs(M, cregs), RS), Wk.wk.with_regs(M, RS),
    I.Cells.bytes(Hp.Cx.fi(x), N), wfn.F(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Wk.wk.with_regs_idem(M, cregs, RS),
    WP.wp.prj_general(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e,
      b8, b9, b10, r11, r12, r13, r14, r15, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF))

# K4 at any registers 11 to 15
def wfn.fbk(unpack_fn: WP.wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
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
  +r11: U32, +r12: U32, +r13: U32, +r14: U32, +r15: U32) ->
  wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest)(Wk.wk.with_regs(Wk.wk.with_regs(M, cregs), [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, r11, r12, r13, r14, r15, 0])):
  wfn.fb(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, b11, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, r11, r12, r13, r14, r15)

# a when whose test fails, then K4
def wfn.skip(unpack_fn: WP.wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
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
  +r11: U32, +r12: U32, +r13: U32, +r14: U32, +r15: U32, +c: Cr.Cir.Expr, +y: Cr.Cir.Stmt,
  +v: U32, +he: {Cr.Cir.eval.in(True{}, c, Wk.wk.with_regs(Wk.wk.with_regs(M, cregs), [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, r11, r12, r13, r14, r15, 0])) == Some{v} : Maybe<&2, U32>}, +hz: {U32.is_zero(v) == True{} : Bool}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.when(c, y), Wk.wk.with_regs(Wk.wk.with_regs(M, cregs), [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, r11, r12, r13, r14, r15, 0]), I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No):
  Wk.wk.tot_if_f(R.Funcs(extra), True{}, c, y, Cr.Cir.Stmt.nop{}, Wk.wk.with_regs(Wk.wk.with_regs(M, cregs), [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, r11, r12, r13, r14, r15, 0]), I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No, v, he, hz,
    Wk.wk.tot_nop(R.Funcs(extra), True{}, Wk.wk.with_regs(Wk.wk.with_regs(M, cregs), [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, r11, r12, r13, r14, r15, 0]), I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No, wfn.fbk(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, b11, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, r11, r12, r13, r14, r15)))

# the same, as the last statement
def wfn.skip2(unpack_fn: WP.wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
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
  +r11: U32, +r12: U32, +r13: U32, +r14: U32, +r15: U32, +c: Cr.Cir.Expr, +y: Cr.Cir.Stmt,
  +v: U32, +he: {Cr.Cir.eval.in(True{}, c, Wk.wk.with_regs(Wk.wk.with_regs(M, cregs), [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, r11, r12, r13, r14, r15, 0])) == Some{v} : Maybe<&2, U32>}, +hz: {U32.is_zero(v) == True{} : Bool}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.when(c, y), Cr.Cir.Stmt.nop{}}, Wk.wk.with_regs(Wk.wk.with_regs(M, cregs), [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, r11, r12, r13, r14, r15, 0]), I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No):
  Lg.tot.seq.go(R.Funcs(extra), True{}, Mc.M.when(c, y), Cr.Cir.Stmt.nop{}, Wk.wk.with_regs(Wk.wk.with_regs(M, cregs), [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, r11, r12, r13, r14, r15, 0]), I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No,
    Wk.wk.tot_if_f(R.Funcs(extra), True{}, c, y, Cr.Cir.Stmt.nop{}, Wk.wk.with_regs(Wk.wk.with_regs(M, cregs), [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, r11, r12, r13, r14, r15, 0]), I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No,
      v, he, hz,
      Wk.wk.tot_nop(R.Funcs(extra), True{}, Wk.wk.with_regs(Wk.wk.with_regs(M, cregs), [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, r11, r12, r13, r14, r15, 0]), I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No,
        Wk.wk.tot_nop(R.Funcs(extra), True{}, Wk.wk.with_regs(Wk.wk.with_regs(M, cregs), [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, r11, r12, r13, r14, r15, 0]), I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No, wfn.fbk(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, b11, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, r11, r12, r13, r14, r15)))))



def wfn.tri_elim(-A: Data, -B: Data, -C: Data, -G: Type, p: A & (B & C), k: @+a: A -> @+b: B -> @+c: C -> G) -> G:
  match p:
    case Tuple{+a, q}:
      Wk.wk.pair_elim(B, C, G, q, b => c => k(a, b, c))

# The commit after the units of a Zero
# ------------------------------------

# the walk's measure at t2 on rest: |L2| <= |L|, 1 + size t2 <= S, pot <= 2
def wfn.hn_cz(+a: Nat, +a2: Nat, +s2: Nat, +S: Nat, +p: Nat, +P: Nat, +n: Nat,
  +hn: {Nat.is_le(Nat.add(a, Nat.add(Nat.mul(2n, S), P)), 2n+n) == True{} : Bool},
  +ha: N.Le(a2, a), +hs: N.Le(1n+s2, S), +hp: {Nat.is_le(p, 2n) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(a2, Nat.add(Nat.mul(2n, s2), p)), 2n+n) == True{} : Bool}:
  +ms = Nat.mul(2n, s2)
  +hA = Wk.wk.nat_add_le_r(ms, p, 2n, N.toT(Nat.is_le(p, 2n), hp))
  +eB = Equal.trans(Nat, Nat.add(ms, 2n), 2n+ms, Nat.mul(2n, 1n+s2), Wk.wk.nat_add_comm(ms, 2n),
    Equal.sym(Nat, Nat.mul(2n, 1n+s2), 2n+ms, Wk.wk.nat_mul2_add(1n, s2)))
  +hB = N.le_rw_r(Nat.add(ms, p), Nat.add(ms, 2n), Nat.mul(2n, 1n+s2), eB, hA)
  +hC = N.le_trans(Nat.add(ms, p), Nat.mul(2n, 1n+s2), Nat.mul(2n, S), hB, Wk.wk.nat_mul_le_r(2n, 1n+s2, S, hs))
  +hD = N.le_trans(Nat.add(ms, p), Nat.mul(2n, S), Nat.add(Nat.mul(2n, S), P), hC, N.le_add_r(Nat.mul(2n, S), P))
  +hE = N.add_mono(a2, a, Nat.add(ms, p), Nat.add(Nat.mul(2n, S), P), ha, hD)
  +hF = N.le_trans(Nat.add(a2, Nat.add(ms, p)), Nat.add(a, Nat.add(Nat.mul(2n, S), P)), 2n+n, hE,
    N.toLe(Nat.add(a, Nat.add(Nat.mul(2n, S), P)), 2n+n, hn))
  Wk.wk.fromT(Nat.is_le(Nat.add(a2, Nat.add(ms, p)), 2n+n), hF)

# after the release: wt goes to t2, register 16 to 1, and the walk goes on in t2
def wfn.cz_go2(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>,
  +M0: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>, +ca: U32, +ca1: U32,
  +wxv: U32, +wqv: U32, +b8: U32, +b9: U32, +b10: U32, +c2: U32, +z12: U32, +mU: U32, +jv: U32, +t2: Bk.Term,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +himg2: {Hp.V.img(x, Lg.St.cells(M0), c2) == True{} : Bool},
  +hat2: {Hp.V.is(Hp.V.at(x, M0, c2, 0n), t2) == True{} : Bool},
  +hwin2: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M0)), Lg.St.cells(M0), c2), x) == True{} : Bool},
  +hsz2: N.Le(1n+Pg.Term.size(t2), Pg.Term.size(Bk.Term.Prj{h})),
  +hw3: {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(Hp.Cx.ds(x), t2, e, rest) : A.AW},
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Prj{h})), Wk.wk.pot(Con{A.Ag{q, k, ax}, rest}))), 2n+N) == True{} : Bool},
  +hhw: {R.Hw(st0, M0, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M0), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M0) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M0) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M0) == Lg.St.outn(st0) : U32},
  +rX: List<&2, U32>, +cX: Cr.Cir.Cells, +fX: U32, +nX: U32, +fiX: U32, +imX: U32, +pgX: U32,
  +liX: U32, +inX: List<&2, Word(8n)>, +oX: List<&2, Word(8n)>, +onX: U32,
  +L2: List<&2, U32>,
  +hregs: {rX == Wk.wk.RS(tc, ca1, ce, List.length(&2, A.Ag, e), 0, [ca, wxv, wqv, b8, b9, b10, c2, z12, mU, jv, 2, 0]) : List<&2, U32>},
  +hpost: {Hp.H(x, Wk.wk.with_regs(Cr.Cir.State{rX, cX, fX, nX, fiX, imX, pgX, liX, inX, oX, onX}, cregs), L2, rs, fs,
       Con{Hp.Ch{ca1, rest}, Con{Hp.Ch{ce, e}, chs}}) &&
       Hp.Agree(L2, Lg.St.cells(M0), cX) && R.Shrunk(L2, L) &&
       U32.is_eq(nX, Lg.St.next(M0)) && Nat.is_le(R.Stat(Cr.Cir.State{rX, cX, fX, nX, fiX, imX, pgX, liX, inX, oX, onX}), R.Stat(M0)) &&
       I.ImgOK.agree(x, Lg.St.cells(M0), cX) == True{} : Bool},
  +hfx2: {Lg.St.fixed(Cr.Cir.State{rX, cX, fX, nX, fiX, imX, pgX, liX, inX, oX, onX}) == Lg.St.fixed(M0) : Lg.St.Fixed},
  +hout2: {oX == Lg.St.out(M0) : List<&2, Word(8n)>},
  +houtn2: {onX == Lg.St.outn(M0) : U32}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([Mc.M.set(0n, Mc.M.g(11n)), Mc.M.set(16n, Mc.M.c(1))]), Cr.Cir.State{rX, cX, fX, nX, fiX, imX, pgX, liX, inX, oX, onX}, I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No):
  +Xs = {Cr.Cir.State{rX, cX, fX, nX, fiX, imX, pgX, liX, inX, oX, onX} : Cr.Cir.State}
  +funcs = R.Funcs(extra)
  +b = I.Cells.bytes(Hp.Cx.fi(x), N)
  +n = List.length(&2, A.Ag, e)
  +RSx = Wk.wk.RS(tc, ca1, ce, List.length(&2, A.Ag, e), 0, [ca, wxv, wqv, b8, b9, b10, c2, z12, mU, jv, 2, 0])
  +W = Wk.wk.with_regs(Xs, cregs)
  +chsX = {Con{Hp.Ch{ca1, rest}, Con{Hp.Ch{ce, e}, chs}} : List<&2, Hp.Ch>}
  +B1 = Hp.H(x, W, L2, rs, fs, chsX)
  +B2 = Hp.Agree(L2, Lg.St.cells(M0), cX)
  +B3 = R.Shrunk(L2, L)
  +B4 = U32.is_eq(nX, Lg.St.next(M0))
  +B5 = Nat.is_le(R.Stat(Xs), R.Stat(M0))
  +B6 = I.ImgOK.agree(x, Lg.St.cells(M0), cX)
  +q5 = K.bool.and_l(B1 && B2 && B3 && B4 && B5, B6, hpost)
  +hag = K.bool.and_r(B1 && B2 && B3 && B4 && B5, B6, hpost)
  +q4 = K.bool.and_l(B1 && B2 && B3 && B4, B5, q5)
  +hstX0 = K.bool.and_r(B1 && B2 && B3 && B4, B5, q5)
  +q3 = K.bool.and_l(B1 && B2 && B3, B4, q4)
  +hnx = K.bool.and_r(B1 && B2 && B3, B4, q4)
  +q2 = K.bool.and_l(B1 && B2, B3, q3)
  +hshr = K.bool.and_r(B1 && B2, B3, q3)
  +hH = K.bool.and_l(B1, B2, q2)
  +enx = Wk.wk.u32_eq_ok(nX, Lg.St.next(M0), hnx)
  +hnle = {(%Equal.sym(U32, nX, Lg.St.next(M0), enx) : {U32.is_le(Lg.St.next(M0), _) == True{} : Bool};
    Wk.wk.u32_le_refl(Lg.St.next(M0))) : {U32.is_le(Lg.St.next(M0), nX) == True{} : Bool}}
  +hHs = Hp.h.chs_swap(x, W, L2, rs, fs, [], Hp.Ch{ca1, rest}, Hp.Ch{ce, e}, chs, hH)
  +hle = K.bool.and_r(R.Live.sub(L2, L), Nat.is_le(List.length(&2, U32, L2), List.length(&2, U32, L)), hshr)
  +hnX = wfn.hn_cz(List.length(&2, U32, L), List.length(&2, U32, L2), Pg.Term.size(t2), Pg.Term.size(Bk.Term.Prj{h}),
    Wk.wk.pot(rest), Wk.wk.pot(Con{A.Ag{q, k, ax}, rest}), N, hn, N.toLe(List.length(&2, U32, L2), List.length(&2, U32, L), hle), hsz2,
    Wk.wk.pot_le2(rest))
  +hhwX = {(%Equal.sym(U32, nX, Lg.St.next(M0), enx) :
      {Nat.is_le(U32.to_nat(_), Nat.max(U32.to_nat(Lg.St.next(st0)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), N))) == True{} : Bool};
    hhw) : {R.Hw(st0, Xs, Hp.Cx.fi(x), N) == True{} : Bool}}
  +hstX = Wk.wk.fromT(Nat.is_le(R.Stat(Xs), R.Stat(st0)),
    N.le_trans(R.Stat(Xs), R.Stat(M0), R.Stat(st0),
      N.toLe(R.Stat(Xs), R.Stat(M0), hstX0), N.toLe(R.Stat(M0), R.Stat(st0), hst)))
  +hfxX = Equal.trans(Lg.St.Fixed, Lg.St.fixed(Xs), Lg.St.fixed(M0), Lg.St.fixed(st0), hfx2, hfx)
  +houtX = Equal.trans(List<&2, Word(8n)>, Lg.St.out(Xs), Lg.St.out(M0), Lg.St.out(st0), hout2, hout)
  +houtnX = Equal.trans(U32, Lg.St.outn(Xs), Lg.St.outn(M0), Lg.St.outn(st0), houtn2, houtn)
  +hlt = Wk.wk.nat_lt_of_le_succ(Pg.Term.size(t2), Pg.Term.size(Bk.Term.Prj{h}), hsz2)
  -FQ = {wfn.F(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest) : Cr.Cir.State -> Type}
  -GG = {Lg.Tot.go(funcs, True{}, Mc.M.do([Mc.M.set(0n, Mc.M.g(11n)), Mc.M.set(16n, Mc.M.c(1))]), Wk.wk.with_regs(Xs, RSx), b, z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No) : Type}
  kt = Wk.wk.img_keep(x, M0, Xs, c2, t2, h307, himg2, hat2, hwin2, hag, hnle)
  tset = wfn.tri_elim({Hp.V.img(x, cX, c2) == True{} : Bool},
    {Hp.V.is(Hp.V.at(x, Xs, c2, 0n), t2) == True{} : Bool},
    {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(nX), cX, c2), x) == True{} : Bool},
    GG, kt, himgX => hatX => hwinX => (
      +RSz = Wk.wk.RS(c2, ca1, ce, n, 0, [ca, wxv, wqv, b8, b9, b10, c2, z12, mU, jv, 2, 1])
      +Z = Wk.wk.with_regs(Xs, RSz)
      qi = ih(t2, hlt, Xs, L2, c2, ce, e, ca1, rest, [ca, wxv, wqv, b8, b9, b10, c2, z12, mU, jv, 2, 1], hHs, {==}, himgX, hatX, hwinX, hnX, hhwX, hstX, hfxX, houtX, houtnX)
      qw = {(%Equal.sym(A.AW, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), A.AM.walk(Hp.Cx.ds(x), t2, e, rest), hw3) :
          Lg.Tot.go(funcs, True{}, Wk.wk.floop(), Z, b, s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, _, s3), Lg.No); qi) :
        Lg.Tot.go(funcs, True{}, Wk.wk.floop(), Z, b, s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), s3), Lg.No)}
      +he16 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(16n), Mc.M.c(0), Z, 1, 0, Wk.wk.wr_g(True{}, Xs, RSz, 16n), {==})
      tu = Lg.tot.seq.go(funcs, True{}, WP.wp.prj_when_u(), Cr.Cir.Stmt.nop{}, Z, b, FQ, Lg.No,
        Wk.wk.tot_if_f(funcs, True{}, Mc.M.eq(Mc.M.g(16n), Mc.M.c(0)), WP.wp.prj_do_u(), Cr.Cir.Stmt.nop{}, Z, b,
          z => Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.nop{}, z, b, FQ, Lg.No), Lg.No, Cr.Cir.op.eval(Cr.Cir.Op.eq{}, 1, 0), he16, {==},
          Wk.wk.tot_nop(funcs, True{}, Z, b, z => Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.nop{}, z, b, FQ, Lg.No), Lg.No,
            Wk.wk.tot_nop(funcs, True{}, Z, b, FQ, Lg.No, qw))))
      t16n = Wk.wk.tot_nop(funcs, True{}, Z, b, z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No, Wk.wk.tot_nop(funcs, True{}, Z, b, wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No, tu))
      +RSy = Wk.wk.RS(c2, ca1, ce, n, 0, [ca, wxv, wqv, b8, b9, b10, c2, z12, mU, jv, 2, 0])
      t16 = Wk.wk.set_wr(funcs, True{}, 16n, Mc.M.c(1), Cr.Cir.Stmt.nop{}, Xs, RSy, b, z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), 1, {==}, {==}, t16n)
      Wk.wk.set_wr(funcs, True{}, 0n, Mc.M.g(11n), Mc.M.do([Mc.M.set(16n, Mc.M.c(1))]), Xs, RSx, b, z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), c2,
        Wk.wk.wr_g(True{}, Xs, RSx, 11n), {==}, t16)))
  %Equal.sym(List<&2, U32>, rX, RSx, hregs) :
    Lg.Tot.go(funcs, True{}, Mc.M.do([Mc.M.set(0n, Mc.M.g(11n)), Mc.M.set(16n, Mc.M.c(1))]), Cr.Cir.State{_, cX, fX, nX, fiX, imX, pgX, liX, inX, oX, onX}, b, z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No)
  tset

# after the release, from its postcondition
def wfn.cz_after(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>,
  +M0: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>, +ca: U32, +ca1: U32,
  +wxv: U32, +wqv: U32, +b8: U32, +b9: U32, +b10: U32, +c2: U32, +z12: U32, +mU: U32, +jv: U32, +t2: Bk.Term,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +himg2: {Hp.V.img(x, Lg.St.cells(M0), c2) == True{} : Bool},
  +hat2: {Hp.V.is(Hp.V.at(x, M0, c2, 0n), t2) == True{} : Bool},
  +hwin2: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M0)), Lg.St.cells(M0), c2), x) == True{} : Bool},
  +hsz2: N.Le(1n+Pg.Term.size(t2), Pg.Term.size(Bk.Term.Prj{h})),
  +hw3: {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(Hp.Cx.ds(x), t2, e, rest) : A.AW},
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Prj{h})), Wk.wk.pot(Con{A.Ag{q, k, ax}, rest}))), 2n+N) == True{} : Bool},
  +hhw: {R.Hw(st0, M0, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M0), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M0) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M0) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M0) == Lg.St.outn(st0) : U32},
  X: Cr.Cir.State,
  p: &L2:List<&2, U32> -> {Lg.St.regs(X) == Wk.wk.RS(tc, ca1, ce, List.length(&2, A.Ag, e), 0, [ca, wxv, wqv, b8, b9, b10, c2, z12, mU, jv, 2, 0]) : List<&2, U32>} &
      ({Hp.H(x, Wk.wk.with_regs(X, cregs), L2, rs, fs, Con{Hp.Ch{ca1, rest}, Con{Hp.Ch{ce, e}, chs}}) &&
       Hp.Agree(L2, Lg.St.cells(M0), Lg.St.cells(X)) && R.Shrunk(L2, L) &&
       U32.is_eq(Lg.St.next(X), Lg.St.next(M0)) && Nat.is_le(R.Stat(X), R.Stat(M0)) &&
       I.ImgOK.agree(x, Lg.St.cells(M0), Lg.St.cells(X)) == True{} : Bool} &
      ({Lg.St.fixed(X) == Lg.St.fixed(M0) : Lg.St.Fixed} &
       ({Lg.St.out(X) == Lg.St.out(M0) : List<&2, Word(8n)>} & {Lg.St.outn(X) == Lg.St.outn(M0) : U32})))) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([Mc.M.set(0n, Mc.M.g(11n)), Mc.M.set(16n, Mc.M.c(1))]), X, I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No):
  match X:
    case Cr.Cir.State{+rX, +cX, +fX, +nX, +fiX, +imX, +pgX, +liX, +inX, +oX, +onX}:
      match p:
        case Tuple{+L2, p1}:
          match p1:
            case Tuple{+hregs, p2}:
              match p2:
                case Tuple{+hpost, p3}:
                  match p3:
                    case Tuple{+hfx2, p4}:
                      Wk.wk.pair_elim({oX == Lg.St.out(M0) : List<&2, Word(8n)>}, {onX == Lg.St.outn(M0) : U32},
                        Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([Mc.M.set(0n, Mc.M.g(11n)), Mc.M.set(16n, Mc.M.c(1))]), Cr.Cir.State{rX, cX, fX, nX, fiX, imX, pgX, liX, inX, oX, onX}, I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No),
                        p4, hout2 => houtn2 => wfn.cz_go2(extra, x, cregs, rs, fs, chs, st0, N, h, ih, q, k, ax, rest, M0, L, tc, ce, e, ca, ca1, wxv, wqv, b8, b9, b10, c2, z12, mU, jv, t2, h307, himg2, hat2, hwin2, hsz2, hw3, hn, hhw, hst, hfx, hout, houtn,
                          rX, cX, fX, nX, fiX, imX, pgX, liX, inX, oX, onX, L2, hregs, hpost, hfx2, hout2, houtn2))


# The λ commit: the bind of the nat into the env
# ----------------------------------------------

def wfn.ih_down(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +big: Bk.Term, +sm: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, big),
  +hle: N.Le(Pg.Term.size(sm), Pg.Term.size(big))) -> Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, sm):
  s1 => hl => ih(s1, Wk.wk.nat_lt_of_le_succ(Pg.Term.size(s1), Pg.Term.size(big),
    N.le_trans(1n+Pg.Term.size(s1), Pg.Term.size(sm), Pg.Term.size(big), Wk.wk.nat_le_succ_of_lt(Pg.Term.size(s1), Pg.Term.size(sm), hl), hle)))

# the measure after the bind: one new cell at most, t2 smaller than Prj h, the head a nat (pot 2)
def wfn.hn_cl(+a: Nat, +s2: Nat, +S: Nat, +P: Nat, +p: Nat, +n: Nat,
  +hn: {Nat.is_le(Nat.add(a, Nat.add(Nat.mul(2n, S), P)), 2n+n) == True{} : Bool},
  +hP: {P == 2n : Nat}, +hs: N.Le(1n+s2, S), +hp: {Nat.is_le(p, 2n) == True{} : Bool},
  +l4: Nat, +hl4: {Nat.is_le(l4, 1n+a) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(l4, Nat.add(Nat.mul(2n, s2), p)), 2n+n) == True{} : Bool}:
  +ms = Nat.mul(2n, s2)
  +S2 = Nat.mul(2n, S)
  +X = Nat.add(a, S2)
  +hA = Wk.wk.nat_add_le_r(ms, p, 2n, N.toLe(p, 2n, hp))
  +eB = Equal.trans(Nat, Nat.add(ms, 2n), 2n+ms, Nat.mul(2n, 1n+s2), Wk.wk.nat_add_comm(ms, 2n),
    Equal.sym(Nat, Nat.mul(2n, 1n+s2), 2n+ms, Wk.wk.nat_mul2_add(1n, s2)))
  +hB = N.le_rw_r(Nat.add(ms, p), Nat.add(ms, 2n), Nat.mul(2n, 1n+s2), eB, hA)
  +hC = N.le_trans(Nat.add(ms, p), Nat.mul(2n, 1n+s2), S2, hB, Wk.wk.nat_mul_le_r(2n, 1n+s2, S, hs))
  +hD = N.add_mono(l4, 1n+a, Nat.add(ms, p), S2, N.toLe(l4, 1n+a, hl4), hC)
  +hE = N.le_succ(1n+X, 1n+X, N.le_refl(1n+X))
  +e1 = Equal.trans(Nat, Nat.add(a, 2n+S2), 1n+Nat.add(a, 1n+S2), 2n+X, N.add_succ_r(a, 1n+S2),
    Equal.cong(Nat, Nat, w => 1n+w, Nat.add(a, 1n+S2), 1n+X, N.add_succ_r(a, S2)))
  +eR = Equal.trans(Nat, Nat.add(a, Nat.add(S2, 2n)), Nat.add(a, 2n+S2), 2n+X,
    Equal.cong(Nat, Nat, w => Nat.add(a, w), Nat.add(S2, 2n), 2n+S2, Wk.wk.nat_add_2(S2)), e1)
  +hF = N.le_rw_r(1n+X, 2n+X, Nat.add(a, Nat.add(S2, 2n)), Equal.sym(Nat, Nat.add(a, Nat.add(S2, 2n)), 2n+X, eR), hE)
  +hn2 = {(%hP : {Nat.is_le(Nat.add(a, Nat.add(S2, _)), 2n+n) == True{} : Bool}; hn) :
    {Nat.is_le(Nat.add(a, Nat.add(S2, 2n)), 2n+n) == True{} : Bool}}
  +hG = N.le_trans(Nat.add(l4, Nat.add(ms, p)), 1n+X, 2n+n, hD,
    N.le_trans(1n+X, Nat.add(a, Nat.add(S2, 2n)), 2n+n, hF, N.toLe(Nat.add(a, Nat.add(S2, 2n)), 2n+n, hn2)))
  Wk.wk.fromT(Nat.is_le(Nat.add(l4, Nat.add(ms, p)), 2n+n), hG)

# room for one new cell
def wfn.hb_cl(+a: Nat, +s1: Nat, +P: Nat, +n: Nat,
  +hn: {Nat.is_le(Nat.add(a, Nat.add(Nat.mul(2n, 1n+s1), P)), 2n+n) == True{} : Bool},
  +hP: {P == 2n : Nat}) ->
  {Nat.is_le(1n+a, n) == True{} : Bool}:
  +hn2 = {(%hP : {Nat.is_le(Nat.add(a, Nat.add(Nat.mul(2n, 1n+s1), _)), 2n+n) == True{} : Bool}; hn) :
    {Nat.is_le(Nat.add(a, Nat.add(Nat.mul(2n, 1n+s1), 2n)), 2n+n) == True{} : Bool}}
  +M2 = Nat.mul(2n, 1n+s1)
  +h2m = Wk.wk.nat_mul_le_r(2n, 1n, 1n+s1, {N.le_zero(s1) : N.Le(1n, 1n+s1)})
  +h4 = Wk.wk.nat_add_le_l(2n, M2, 2n, h2m)
  +hA = N.le_trans(Nat.add(a, 4n), Nat.add(a, Nat.add(M2, 2n)), 2n+n,
    Wk.wk.nat_add_le_r(a, 4n, Nat.add(M2, 2n), h4),
    N.toLe(Nat.add(a, Nat.add(M2, 2n)), 2n+n, hn2))
  +hB = N.le_rw_l(Nat.add(a, 4n), 4n+a, 2n+n, Wk.wk.nat_add_comm(a, 4n), hA)
  +hC = {N.weaken(1n+a, n, hB) : N.Le(1n+a, n)}
  Wk.wk.fromT(Nat.is_le(1n+a, n), hC)

# after the dec: the walk goes on in t2, in the env with the nat
def wfn.cl_post(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32, +c2: U32, +mU: U32, +jv: U32, +t2: Bk.Term,
  +hsz2: N.Le(1n+Pg.Term.size(t2), Pg.Term.size(Bk.Term.Prj{h})),
  +hw3: {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(Hp.Cx.ds(x), t2, Con{A.Ag{q, k, Hp.V.nat(U32.to_nat(mU))}, e}, rest) : A.AW},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +Y0: Cr.Cir.State, +L: List<&2, U32>, +z: U32,
  +himgf: {Hp.V.img(x, Lg.St.cells(Y0), c2) == True{} : Bool},
  +hatf: {Hp.V.is(Hp.V.at(x, Y0, c2, 0n), t2) == True{} : Bool},
  +hwinf: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Y0)), Lg.St.cells(Y0), c2), x) == True{} : Bool},
  hn4: @+l4: Nat -> @+hl4: {Nat.is_le(l4, List.length(&2, U32, L)) == True{} : Bool} ->
    {Nat.is_le(Nat.add(l4, Nat.add(Nat.mul(2n, Pg.Term.size(t2)), Wk.wk.pot(rest))), 2n+N) == True{} : Bool},
  +hhwY: {R.Hw(st0, Y0, Hp.Cx.fi(x), N) == True{} : Bool},
  +hstY: {Nat.is_le(R.Stat(Y0), R.Stat(st0)) == True{} : Bool},
  +hfxY: {Lg.St.fixed(Y0) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +houtY: {Lg.St.out(Y0) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtnY: {Lg.St.outn(Y0) == Lg.St.outn(st0) : U32},
  +Z: Cr.Cir.State, pz: (&L4:List<&2, U32> -> {Lg.St.regs(Z) == [c2, Hp.Fd(1n, Lg.St.cells(Y0), ca), ca, U32.from_nat(1n+List.length(&2, A.Ag, e)), 0, ca, wx, wq, b8, b9, b10, z, c2, mU, jv, 0, 0] : List<&2, U32>} &
    ({Hp.H(x, Wk.wk.with_regs(Z, cregs), L4, rs, fs, Con{Hp.Ch{ca, Con{A.Ag{q, k, Hp.V.nat(U32.to_nat(mU))}, e}}, Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(Y0), ca), rest}, chs}}) &&
      Hp.Agree(L4, Lg.St.cells(Wbd.wbd.Y2(Y0, ca, ce, z)), Lg.St.cells(Z)) && R.Shrunk(L4, L) && U32.is_eq(Lg.St.next(Z), Lg.St.next(Y0)) &&
      Nat.is_le(R.Stat(Z), R.Stat(Wbd.wbd.Y2(Y0, ca, ce, z))) && I.ImgOK.agree(x, Lg.St.cells(Wbd.wbd.Y2(Y0, ca, ce, z)), Lg.St.cells(Z)) == True{} : Bool} &
     ({Lg.St.fixed(Z) == Lg.St.fixed(Wbd.wbd.Y2(Y0, ca, ce, z)) : Lg.St.Fixed} &
      ({Lg.St.out(Z) == Lg.St.out(Wbd.wbd.Y2(Y0, ca, ce, z)) : List<&2, Word(8n)>} & {Lg.St.outn(Z) == Lg.St.outn(Wbd.wbd.Y2(Y0, ca, ce, z)) : U32})))),
  +hag: {I.ImgOK.agree(x, Lg.St.cells(Y0), Lg.St.cells(Wbd.wbd.Y2(Y0, ca, ce, z))) == True{} : Bool},
  +est: {R.Stat(Wbd.wbd.Y2(Y0, ca, ce, z)) == R.Stat(Y0) : Nat},
  +efx: {Lg.St.fixed(Wbd.wbd.Y2(Y0, ca, ce, z)) == Lg.St.fixed(Y0) : Lg.St.Fixed}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.set(16n, Mc.M.c(1)), Cr.Cir.Stmt.nop{}}, Z, I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No):
  match Y0:
    case Cr.Cir.State{+ry, +cy, +fy, +ny, +fiy, +imy, +py, +ly, +iny, +oy, +ony}:
      +Y0l = {Cr.Cir.State{ry, cy, fy, ny, fiy, imy, py, ly, iny, oy, ony} : Cr.Cir.State}
      +Y2 = Wbd.wbd.Y2(Y0l, ca, ce, z)
      +funcs = R.Funcs(extra)
      +b = I.Cells.bytes(Hp.Cx.fi(x), N)
      +can = Hp.Fd(1n, cy, ca)
      ihd = wfn.ih_down(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}, Bk.Term.Prj{t2}, ih, hsz2)
      -IMF = {Hp.V.img(x, Lg.St.cells(Y2), c2) == True{} : Bool}
      -ATF = {Hp.V.is(Hp.V.at(x, Y2, c2, 0n), t2) == True{} : Bool}
      -WNF = {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Y2)), Lg.St.cells(Y2), c2), x) == True{} : Bool}
      +himg3 = WP.wp.p1(IMF, ATF & WNF, Wk.wk.img_keep(x, Y0l, Y2, c2, t2, h307, himgf, hatf, hwinf, hag, Wk.wk.u32_le_refl(ny)))
      +hat3 = WP.wp.p1(ATF, WNF, WP.wp.p2(IMF, ATF & WNF, Wk.wk.img_keep(x, Y0l, Y2, c2, t2, h307, himgf, hatf, hwinf, hag, Wk.wk.u32_le_refl(ny))))
      +hwin3 = WP.wp.p2(ATF, WNF, WP.wp.p2(IMF, ATF & WNF, Wk.wk.img_keep(x, Y0l, Y2, c2, t2, h307, himgf, hatf, hwinf, hag, Wk.wk.u32_le_refl(ny))))
      +hhw2 = Wk.wk.hw_trans(st0, Y0l, Y2, Hp.Cx.fi(x), N, N, N, hhwY, Wk.wk.hw_same_next(Y0l, Y2, Hp.Cx.fi(x), N, {==}),
        N.le_refl(N), N.le_refl(N))
      +hst2 = {(%Equal.sym(Nat, R.Stat(Y2), R.Stat(Y0l), est) : {Nat.is_le(_, R.Stat(st0)) == True{} : Bool}; hstY) :
        {Nat.is_le(R.Stat(Y2), R.Stat(st0)) == True{} : Bool}}
      +hfx2 = Equal.trans(Lg.St.Fixed, Lg.St.fixed(Y2), Lg.St.fixed(Y0l), Lg.St.fixed(st0), efx, hfxY)
      Wbd.wbd.post(extra, x, cregs, rs, fs, chs, st0, N, t2, ihd, Con{A.Ag{q, k, Hp.V.nat(U32.to_nat(mU))}, e}, ca, can, rest,
        ca, wx, wq, b8, b9, b10, z, c2, mU, jv, 0, 0, c2, Y2, L, h307, himg3, hat3, hwin3, hn4, hhw2, hst2, hfx2, houtY, houtnY,
        z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No),
        s4 => hg => pp => Wk.wk.tot_nop(funcs, True{}, s4, b, wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No,
          (%Equal.sym(A.AW, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), A.AM.walk(Hp.Cx.ds(x), t2, Con{A.Ag{q, k, Hp.V.nat(U32.to_nat(mU))}, e}, rest), hw3) :
            Lg.Tot.go(funcs, True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, b, s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, b,
              s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, _, s3), Lg.No), Lg.No); pp)),
        Z, pz)

# the bind of the nat cell z (register 11) into the env, then the walk in t2
def wfn.cl_bind(dec_fn: Wk.wk.DecSpec(), +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32, +c2: U32, +mU: U32, +jv: U32, +t2: Bk.Term,
  +hsz2: N.Le(1n+Pg.Term.size(t2), Pg.Term.size(Bk.Term.Prj{h})),
  +hw3: {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(Hp.Cx.ds(x), t2, Con{A.Ag{q, k, Hp.V.nat(U32.to_nat(mU))}, e}, rest) : A.AW},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +Y0: Cr.Cir.State, +L: List<&2, U32>, +z: U32,
  +himgf: {Hp.V.img(x, Lg.St.cells(Y0), c2) == True{} : Bool},
  +hatf: {Hp.V.is(Hp.V.at(x, Y0, c2, 0n), t2) == True{} : Bool},
  +hwinf: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Y0)), Lg.St.cells(Y0), c2), x) == True{} : Bool},
  hn4: @+l4: Nat -> @+hl4: {Nat.is_le(l4, List.length(&2, U32, L)) == True{} : Bool} ->
    {Nat.is_le(Nat.add(l4, Nat.add(Nat.mul(2n, Pg.Term.size(t2)), Wk.wk.pot(rest))), 2n+N) == True{} : Bool},
  +hhwY: {R.Hw(st0, Y0, Hp.Cx.fi(x), N) == True{} : Bool},
  +hstY: {Nat.is_le(R.Stat(Y0), R.Stat(st0)) == True{} : Bool},
  +hfxY: {Lg.St.fixed(Y0) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +houtY: {Lg.St.out(Y0) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtnY: {Lg.St.outn(Y0) == Lg.St.outn(st0) : U32},
  +hY: {Hp.H(x, Wk.wk.with_regs(Y0, cregs), L, Con{Hp.Rt{z, 0n, Hp.V.nat(U32.to_nat(mU))}, rs}, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool},
  +hwx: {Hp.Fd(2n, Lg.St.cells(Y0), ca) == wx : U32}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Wbd.wbd.s_bind1(Mc.M.g(12n)), Wk.wk.with_regs(Y0, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, wq, b8, b9, b10, z, c2, mU, jv, 0, 0]), I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No):
  Wbd.wbd.bind1(dec_fn, extra, x, cregs, rs, fs, chs, q, k, ax, rest, ca, tc, ce, e, wx, wq, b8, b9, b10, c2, mU, jv, 0, 0,
    z, Hp.V.nat(U32.to_nat(mU)), Y0, L, I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), hY, hwx, Mc.M.g(12n), c2,
    Wk.wk.wr_g(True{}, Wbd.wbd.Y2(Y0, ca, ce, z), [tc, Hp.Fd(1n, Lg.St.cells(Y0), ca), ca, U32.from_nat(1n+List.length(&2, A.Ag, e)), 0,
      ca, wx, wq, b8, b9, b10, z, c2, mU, jv, 0, 0], 12n),
    Z => pz => hag => est => efx => wfn.cl_post(extra, x, cregs, rs, fs, chs, st0, N, h, ih, q, k, ax, rest, ca, tc, ce, e, wx, wq, b8, b9, b10, c2, mU, jv, t2, hsz2, hw3, h307, Y0, L, z, himgf, hatf, hwinf, hn4, hhwY, hstY, hfxY, houtY, houtnY, Z, pz, hag, est, efx))


def wfn.rw_eq(s: Cr.Cir.State, +r: List<&2, U32>) -> {R.Regs.with(s, r) == Wk.wk.with_regs(s, r) : Cr.Cir.State}:
  match s:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def wfn.le_up(+a: Nat, +b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(a, 1n+b) == True{} : Bool}:
  Wk.wk.fromT(Nat.is_le(a, 1n+b), N.le_succ(a, b, N.toLe(a, b, h)))

# the zero: the image cell I.zero is the value
def wfn.cl_zero(dec_fn: Wk.wk.DecSpec(), +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32, +c2: U32, +mU: U32, +jv: U32, +t2: Bk.Term,
  +hsz2: N.Le(1n+Pg.Term.size(t2), Pg.Term.size(Bk.Term.Prj{h})),
  +hw3: {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(Hp.Cx.ds(x), t2, Con{A.Ag{q, k, Hp.V.nat(U32.to_nat(mU))}, e}, rest) : A.AW},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool}, +M0: Cr.Cir.State, +c1: U32, +L: List<&2, U32>,
  +hs: {Hp.H(x, Wk.wk.with_regs(M0, cregs), L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool},
  +himg2: {Hp.V.img(x, Lg.St.cells(M0), c2) == True{} : Bool},
  +hat2: {Hp.V.is(Hp.V.at(x, M0, c2, 0n), t2) == True{} : Bool},
  +hwin2: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M0)), Lg.St.cells(M0), c2), x) == True{} : Bool},
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Prj{h})), Wk.wk.pot(Con{A.Ag{q, k, ax}, rest}))), 2n+N) == True{} : Bool},
  +hpx: {Wk.wk.pot_tm(ax) == 2n : Nat},
  +hhw: {R.Hw(st0, M0, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M0), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M0) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M0) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M0) == Lg.St.outn(st0) : U32},
  +hwx0: {Hp.Fd(2n, Lg.St.cells(M0), ca) == wx : U32},
  +hzm: {mU == 0 : U32}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.set(11n, Mc.M.c(Mc.I.zero())), Wk.wk.with_regs(M0, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, wq, b8, b9, b10, c1, c2, mU, jv, 0, 0]), I.Cells.bytes(Hp.Cx.fi(x), N), y => Lg.Tot.go(R.Funcs(extra), True{}, Wbd.wbd.s_bind1(Mc.M.g(12n)), y, I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No), Lg.No):
  match M0:
    case Cr.Cir.State{+ry, +cy, +fy, +ny, +fiy, +imy, +py, +ly, +iny, +oy, +ony}:
      +M0l = {Cr.Cir.State{ry, cy, fy, ny, fiy, imy, py, ly, iny, oy, ony} : Cr.Cir.State}
      +sw = Wk.wk.with_regs(M0l, cregs)
      +hfix = Wk.wk.h_fix(x, sw, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}, hs)
      +hat0 = Wk.wk.fix_at_zero(U32.to_nat(Hp.Cx.im(x)), x, cy, Wk.wk.imgok_fixed(x, cy, Wk.wk.fix_imgok(x, sw, hfix)))
      +h0 = Wk.wk.img_at_root_nv(x, sw, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}, Mc.I.zero(), Hp.V.nat(0n), hs, hat0, {==})
      +hY = {(%Equal.sym(U32, mU, 0, hzm) : {Hp.H(x, sw, L, Con{Hp.Rt{Mc.I.zero(), 0n, Hp.V.nat(U32.to_nat(_))}, rs}, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool}; h0) :
        {Hp.H(x, sw, L, Con{Hp.Rt{Mc.I.zero(), 0n, Hp.V.nat(U32.to_nat(mU))}, rs}, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool}}
      t = wfn.cl_bind(dec_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, q, k, ax, rest, ca, tc, ce, e, wx, wq, b8, b9, b10, c2, mU, jv, t2, hsz2, hw3, h307, M0l, L, Mc.I.zero(), himg2, hat2, hwin2,
        l4 => hl4 => wfn.hn_cl(List.length(&2, U32, L), Pg.Term.size(t2), Pg.Term.size(Bk.Term.Prj{h}), Wk.wk.pot(Con{A.Ag{q, k, ax}, rest}), Wk.wk.pot(rest), N, hn, hpx, hsz2, Wk.wk.pot_le2(rest), l4, wfn.le_up(l4, List.length(&2, U32, L), hl4)), hhw, hst, hfx, hout, houtn, hY, hwx0)
      Wk.wk.set_wr1(R.Funcs(extra), True{}, 11n, Mc.M.c(Mc.I.zero()), M0l, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, wq, b8, b9, b10, c1, c2, mU, jv, 0, 0], I.Cells.bytes(Hp.Cx.fi(x), N), y => Lg.Tot.go(R.Funcs(extra), True{}, Wbd.wbd.s_bind1(Mc.M.g(12n)), y, I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No), Mc.I.zero(), {==}, {==}, t)

# after the make of the nat cell
def wfn.cl_mk2(dec_fn: Wk.wk.DecSpec(), +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32, +c2: U32, +mU: U32, +jv: U32, +t2: Bk.Term,
  +hsz2: N.Le(1n+Pg.Term.size(t2), Pg.Term.size(Bk.Term.Prj{h})),
  +hw3: {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(Hp.Cx.ds(x), t2, Con{A.Ag{q, k, Hp.V.nat(U32.to_nat(mU))}, e}, rest) : A.AW},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool}, +M0: Cr.Cir.State, +c1: U32, +L: List<&2, U32>,
  +hs: {Hp.H(x, Wk.wk.with_regs(M0, cregs), L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool},
  +himg2: {Hp.V.img(x, Lg.St.cells(M0), c2) == True{} : Bool},
  +hat2: {Hp.V.is(Hp.V.at(x, M0, c2, 0n), t2) == True{} : Bool},
  +hwin2: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M0)), Lg.St.cells(M0), c2), x) == True{} : Bool},
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Prj{h})), Wk.wk.pot(Con{A.Ag{q, k, ax}, rest}))), 2n+N) == True{} : Bool},
  +hpx: {Wk.wk.pot_tm(ax) == 2n : Nat},
  +hhw: {R.Hw(st0, M0, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M0), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M0) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M0) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M0) == Lg.St.outn(st0) : U32},
  +hwx0: {Hp.Fd(2n, Lg.St.cells(M0), ca) == wx : U32},
  +hB: {Nat.is_le(1n+List.length(&2, U32, L), N) == True{} : Bool},
  +hmem: {K.Mem(L, ca) == True{} : Bool},
  +st2: Cr.Cir.State,
  +hs2: {Hp.H(x, R.Regs.with(st2, cregs), Con{R.Alloc.cell(Wk.wk.with_regs(M0, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, wq, b8, b9, b10, c1, c2, mU, jv, 0, 0])), L}, Con{Hp.Rt{R.Alloc.cell(Wk.wk.with_regs(M0, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, wq, b8, b9, b10, c1, c2, mU, jv, 0, 0])), 0n, Hp.V.nat(U32.to_nat(mU))}, rs}, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool},
  +hag: {Hp.Agree(L, Lg.St.cells(Wk.wk.with_regs(M0, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, wq, b8, b9, b10, c1, c2, mU, jv, 0, 0])), Lg.St.cells(st2)) == True{} : Bool},
  +himg: {I.ImgOK.agree(x, Lg.St.cells(Wk.wk.with_regs(M0, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, wq, b8, b9, b10, c1, c2, mU, jv, 0, 0])), Lg.St.cells(st2)) == True{} : Bool},
  +hstat: {Nat.is_le(R.Stat(st2), R.Stat(Wk.wk.with_regs(M0, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, wq, b8, b9, b10, c1, c2, mU, jv, 0, 0]))) == True{} : Bool},
  +hhwm: {R.Hw(Wk.wk.with_regs(M0, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, wq, b8, b9, b10, c1, c2, mU, jv, 0, 0]), st2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool},
  +hfxm: {Lg.St.fixed(st2) == Lg.St.fixed(Wk.wk.with_regs(M0, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, wq, b8, b9, b10, c1, c2, mU, jv, 0, 0])) : Lg.St.Fixed},
  +houtm: {Lg.St.out(st2) == Lg.St.out(Wk.wk.with_regs(M0, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, wq, b8, b9, b10, c1, c2, mU, jv, 0, 0])) : List<&2, Word(8n)>},
  +houtnm: {Lg.St.outn(st2) == Lg.St.outn(Wk.wk.with_regs(M0, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, wq, b8, b9, b10, c1, c2, mU, jv, 0, 0])) : U32},
  +est: {st2 == R.Make.st(Wk.wk.with_regs(M0, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, wq, b8, b9, b10, c1, c2, mU, jv, 0, 0]), 11n, Cr.Cir.Cell{Mc.M.h.nat(), 1, mU, 0}) : Cr.Cir.State}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Wbd.wbd.s_bind1(Mc.M.g(12n)), st2, I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No):
  match M0:
    case Cr.Cir.State{+ry, +cy, +fy, +ny, +fiy, +imy, +py, +ly, +iny, +oy, +ony}:
      +M0l = {Cr.Cir.State{ry, cy, fy, ny, fiy, imy, py, ly, iny, oy, ony} : Cr.Cir.State}
      +Sl = Wk.wk.with_regs(M0l, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, wq, b8, b9, b10, c1, c2, mU, jv, 0, 0])
      +sw = Wk.wk.with_regs(M0l, cregs)
      +cell = {Cr.Cir.Cell{Mc.M.h.nat(), 1, mU, 0} : Cr.Cir.Cell}
      +z = R.Alloc.cell(Sl)
      +RGz = {[tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, wq, b8, b9, b10, z, c2, mU, jv, 0, 0] : List<&2, U32>}
      +hfix = Wk.wk.h_fix(x, sw, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}, hs)
      +eregs = Equal.trans(List<&2, U32>, Lg.St.regs(st2), Lg.St.regs(R.Make.st(Sl, 11n, cell)), RGz,
        Equal.cong(Cr.Cir.State, List<&2, U32>, s => Lg.St.regs(s), st2, R.Make.st(Sl, 11n, cell), est),
        WP.wp.regs_make(Sl, 11n, cell))
      +hY = {(%wfn.rw_eq(st2, cregs) : {Hp.H(x, _, Con{z, L}, Con{Hp.Rt{z, 0n, Hp.V.nat(U32.to_nat(mU))}, rs}, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool}; hs2) :
        {Hp.H(x, Wk.wk.with_regs(st2, cregs), Con{z, L}, Con{Hp.Rt{z, 0n, Hp.V.nat(U32.to_nat(mU))}, rs}, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool}}
      +same = Wk.wk.agree_mem(L, cy, Lg.St.cells(st2), ca, hag, hmem)
      +A0 = U32.is_eq(Hp.Fd(0n, Lg.St.cells(st2), ca), Hp.Fd(0n, cy, ca))
      +A2 = U32.is_eq(Hp.Fd(2n, Lg.St.cells(st2), ca), Hp.Fd(2n, cy, ca))
      +A3 = U32.is_eq(Hp.Fd(3n, Lg.St.cells(st2), ca), Hp.Fd(3n, cy, ca))
      +h2 = K.bool.and_r(A0, A2, K.bool.and_l(A0 && A2, A3, same))
      +hwx = Equal.trans(U32, Hp.Fd(2n, Lg.St.cells(st2), ca), Hp.Fd(2n, cy, ca), wx, Wk.wk.u32_eq_ok(Hp.Fd(2n, Lg.St.cells(st2), ca), Hp.Fd(2n, cy, ca), h2), hwx0)
      +hnx0 = Wk.wk.make_st_next_le(x, Sl, cregs, 11n, cell, hfix)
      +hnx = {(%Equal.sym(Cr.Cir.State, st2, R.Make.st(Sl, 11n, cell), est) :
        {U32.is_le(ny, Lg.St.next(_)) == True{} : Bool}; hnx0) : {U32.is_le(ny, Lg.St.next(st2)) == True{} : Bool}}
      -IMF = {Hp.V.img(x, Lg.St.cells(st2), c2) == True{} : Bool}
      -ATF = {Hp.V.is(Hp.V.at(x, st2, c2, 0n), t2) == True{} : Bool}
      -WNF = {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), c2), x) == True{} : Bool}
      +himgf = WP.wp.p1(IMF, ATF & WNF, Wk.wk.img_keep(x, M0l, st2, c2, t2, h307, himg2, hat2, hwin2, himg, hnx))
      +hatf = WP.wp.p1(ATF, WNF, WP.wp.p2(IMF, ATF & WNF, Wk.wk.img_keep(x, M0l, st2, c2, t2, h307, himg2, hat2, hwin2, himg, hnx)))
      +hwinf = WP.wp.p2(ATF, WNF, WP.wp.p2(IMF, ATF & WNF, Wk.wk.img_keep(x, M0l, st2, c2, t2, h307, himg2, hat2, hwin2, himg, hnx)))
      +hhwY = Wk.wk.hw_trans(st0, M0l, st2, Hp.Cx.fi(x), N, 1n+List.length(&2, U32, L), N, hhw, hhwm, N.le_refl(N),
        N.toLe(1n+List.length(&2, U32, L), N, hB))
      +hstY = Wk.wk.nat_le_trans(R.Stat(st2), R.Stat(M0l), R.Stat(st0), hstat, hst)
      +hfxY = Equal.trans(Lg.St.Fixed, Lg.St.fixed(st2), Lg.St.fixed(M0l), Lg.St.fixed(st0), hfxm, hfx)
      +houtY = Equal.trans(List<&2, Word(8n)>, Lg.St.out(st2), Lg.St.out(M0l), Lg.St.out(st0), houtm, hout)
      +houtnY = Equal.trans(U32, Lg.St.outn(st2), Lg.St.outn(M0l), Lg.St.outn(st0), houtnm, houtn)
      tb = wfn.cl_bind(dec_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, q, k, ax, rest, ca, tc, ce, e, wx, wq, b8, b9, b10, c2, mU, jv, t2, hsz2, hw3, h307, st2, Con{z, L}, z, himgf, hatf, hwinf,
        l4 => hl4 => wfn.hn_cl(List.length(&2, U32, L), Pg.Term.size(t2), Pg.Term.size(Bk.Term.Prj{h}), Wk.wk.pot(Con{A.Ag{q, k, ax}, rest}), Wk.wk.pot(rest), N, hn, hpx, hsz2, Wk.wk.pot_le2(rest), l4, hl4), hhwY, hstY, hfxY, houtY, houtnY, hY, hwx)
      WP.wp.tot_coerce(R.Funcs(extra), True{}, Wbd.wbd.s_bind1(Mc.M.g(12n)), st2, Wk.wk.with_regs(st2, RGz), I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No,
        Equal.sym(Cr.Cir.State, Wk.wk.with_regs(st2, RGz), st2, WP.wp.state_of_regs(st2, RGz, eregs)), tb)

# the make of the nat cell
def wfn.cl_mk(dec_fn: Wk.wk.DecSpec(), +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32, +c2: U32, +mU: U32, +jv: U32, +t2: Bk.Term,
  +hsz2: N.Le(1n+Pg.Term.size(t2), Pg.Term.size(Bk.Term.Prj{h})),
  +hw3: {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(Hp.Cx.ds(x), t2, Con{A.Ag{q, k, Hp.V.nat(U32.to_nat(mU))}, e}, rest) : A.AW},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool}, +M0: Cr.Cir.State, +c1: U32, +L: List<&2, U32>,
  +hs: {Hp.H(x, Wk.wk.with_regs(M0, cregs), L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool},
  +himg2: {Hp.V.img(x, Lg.St.cells(M0), c2) == True{} : Bool},
  +hat2: {Hp.V.is(Hp.V.at(x, M0, c2, 0n), t2) == True{} : Bool},
  +hwin2: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M0)), Lg.St.cells(M0), c2), x) == True{} : Bool},
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Prj{h})), Wk.wk.pot(Con{A.Ag{q, k, ax}, rest}))), 2n+N) == True{} : Bool},
  +hpx: {Wk.wk.pot_tm(ax) == 2n : Nat},
  +hhw: {R.Hw(st0, M0, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M0), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M0) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M0) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M0) == Lg.St.outn(st0) : U32},
  +hwx0: {Hp.Fd(2n, Lg.St.cells(M0), ca) == wx : U32}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.make(11n, Mc.M.c(Mc.M.h.nat()), Mc.M.g(13n), Mc.M.c(0)), Wk.wk.with_regs(M0, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, wq, b8, b9, b10, c1, c2, mU, jv, 0, 0]), I.Cells.bytes(Hp.Cx.fi(x), N), y => Lg.Tot.go(R.Funcs(extra), True{}, Wbd.wbd.s_bind1(Mc.M.g(12n)), y, I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No), Lg.No):
  match M0:
    case Cr.Cir.State{+ry, +cy, +fy, +ny, +fiy, +imy, +py, +ly, +iny, +oy, +ony}:
      +M0l = {Cr.Cir.State{ry, cy, fy, ny, fiy, imy, py, ly, iny, oy, ony} : Cr.Cir.State}
      +sw = Wk.wk.with_regs(M0l, cregs)
      +hfix = Wk.wk.h_fix(x, sw, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}, hs)
      +hnr = Wk.wk.fix_nregs(x, sw, hfix)
      +hdx = {Equal.trans(Bool, Nat.is_lt(Mc.R.dx(), Lg.St.nregs(sw)), Nat.is_lt(Mc.R.dx(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.dx(), z), Lg.St.nregs(sw), Mc.Mach.regs(), hnr), {==}) :
        {Nat.is_lt(Mc.R.dx(), List.length(&2, U32, cregs)) == True{} : Bool}}
      +hB = wfn.hb_cl(List.length(&2, U32, L), Pg.Term.size(h), Wk.wk.pot(Con{A.Ag{q, k, ax}, rest}), N, hn, hpx)
      -HA = {Hp.V.held.at(x, sw, Hp.Fd(2n, cy, ca), 0n, ax) == True{} : Bool}
      -IN1 = {Hp.V.all.in(Hp.V.cells(U32.to_nat(ny), cy, Hp.Fd(2n, cy, ca)), x, sw, L) == True{} : Bool}
      -IN2 = {Hp.V.in(x, sw, L, Hp.Fd(2n, cy, ca)) == True{} : Bool}
      -IN3 = {Lg.St.is_cell(sw, Hp.Fd(2n, cy, ca)) == True{} : Bool}
      +hmem = WP.wp.p1({K.Mem(L, ca) == True{} : Bool}, HA & (IN1 & (IN2 & IN3)),
        Wk.wk.chs_con_wx_info(x, sw, L, rs, fs, chs, ce, e, ca, q, k, ax, rest, hs))
      Up.up.tot_make_nat_in(R.Funcs(extra), x, Wk.wk.with_regs(M0l, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, wq, b8, b9, b10, c1, c2, mU, jv, 0, 0]), cregs, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}, 11n, Mc.M.g(13n), mU, hs, {==}, hdx,
        Wk.wk.wr_g(True{}, M0l, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, wq, b8, b9, b10, c1, c2, mU, jv, 0, 0], 13n), I.Cells.bytes(Hp.Cx.fi(x), N), WP.wp.bytes_le(Hp.Cx.fi(x), 1n+List.length(&2, U32, L), N, hB), y => Lg.Tot.go(R.Funcs(extra), True{}, Wbd.wbd.s_bind1(Mc.M.g(12n)), y, I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No),
        st2 => hs2 => hag => himg => hstat => hhwm => hfxm => houtm => houtnm => hnr2 => est =>
          wfn.cl_mk2(dec_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, q, k, ax, rest, ca, tc, ce, e, wx, wq, b8, b9, b10, c2, mU, jv, t2, hsz2, hw3, h307, M0l, c1, L, hs, himg2, hat2, hwin2, hn, hpx, hhw, hst, hfx, hout, houtn, hwx0,
            hB, hmem, st2, hs2, hag, himg, hstat, hhwm, hfxm, houtm, houtnm, est))

# the test of the nat: zero or a new cell
def wfn.cl_if(isz: Bool, dec_fn: Wk.wk.DecSpec(), +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32, +c2: U32, +mU: U32, +jv: U32, +t2: Bk.Term,
  +hsz2: N.Le(1n+Pg.Term.size(t2), Pg.Term.size(Bk.Term.Prj{h})),
  +hw3: {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(Hp.Cx.ds(x), t2, Con{A.Ag{q, k, Hp.V.nat(U32.to_nat(mU))}, e}, rest) : A.AW},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool}, +M0: Cr.Cir.State, +c1: U32, +L: List<&2, U32>,
  +hs: {Hp.H(x, Wk.wk.with_regs(M0, cregs), L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool},
  +himg2: {Hp.V.img(x, Lg.St.cells(M0), c2) == True{} : Bool},
  +hat2: {Hp.V.is(Hp.V.at(x, M0, c2, 0n), t2) == True{} : Bool},
  +hwin2: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M0)), Lg.St.cells(M0), c2), x) == True{} : Bool},
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Prj{h})), Wk.wk.pot(Con{A.Ag{q, k, ax}, rest}))), 2n+N) == True{} : Bool},
  +hpx: {Wk.wk.pot_tm(ax) == 2n : Nat},
  +hhw: {R.Hw(st0, M0, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M0), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M0) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M0) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M0) == Lg.St.outn(st0) : U32},
  +hwx0: {Hp.Fd(2n, Lg.St.cells(M0), ca) == wx : U32},
  +hz: {U32.is_eq(mU, 0) == isz : Bool}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.if(Mc.M.eq(Mc.M.g(13n), Mc.M.c(0)), Mc.M.set(11n, Mc.M.c(Mc.I.zero())), Mc.M.make(11n, Mc.M.c(Mc.M.h.nat()), Mc.M.g(13n), Mc.M.c(0))), Wk.wk.with_regs(M0, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, wq, b8, b9, b10, c1, c2, mU, jv, 0, 0]), I.Cells.bytes(Hp.Cx.fi(x), N), y => Lg.Tot.go(R.Funcs(extra), True{}, Wbd.wbd.s_bind1(Mc.M.g(12n)), y, I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No), Lg.No):
  match isz:
    case True{}:
      +he = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(13n), Mc.M.c(0), Wk.wk.with_regs(M0, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, wq, b8, b9, b10, c1, c2, mU, jv, 0, 0]), mU, 0, Wk.wk.wr_g(True{}, M0, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, wq, b8, b9, b10, c1, c2, mU, jv, 0, 0], 13n), {==})
      +hnz = {(%Equal.sym(Bool, U32.is_eq(mU, 0), True{}, hz) : {U32.is_zero(Bool.to_u32(_)) == False{} : Bool}; {==}) :
        {U32.is_zero(Bool.to_u32(U32.is_eq(mU, 0))) == False{} : Bool}}
      Wk.wk.tot_if_t(R.Funcs(extra), True{}, Mc.M.eq(Mc.M.g(13n), Mc.M.c(0)), Mc.M.set(11n, Mc.M.c(Mc.I.zero())), Mc.M.make(11n, Mc.M.c(Mc.M.h.nat()), Mc.M.g(13n), Mc.M.c(0)), Wk.wk.with_regs(M0, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, wq, b8, b9, b10, c1, c2, mU, jv, 0, 0]), I.Cells.bytes(Hp.Cx.fi(x), N), y => Lg.Tot.go(R.Funcs(extra), True{}, Wbd.wbd.s_bind1(Mc.M.g(12n)), y, I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No), Lg.No, Cr.Cir.op.eval(Cr.Cir.Op.eq{}, mU, 0), he, hnz,
        wfn.cl_zero(dec_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, q, k, ax, rest, ca, tc, ce, e, wx, wq, b8, b9, b10, c2, mU, jv, t2, hsz2, hw3, h307, M0, c1, L, hs, himg2, hat2, hwin2, hn, hpx, hhw, hst, hfx, hout, houtn, hwx0, Wk.wk.u32_eq_ok(mU, 0, hz)))
    case False{}:
      +he = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(13n), Mc.M.c(0), Wk.wk.with_regs(M0, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, wq, b8, b9, b10, c1, c2, mU, jv, 0, 0]), mU, 0, Wk.wk.wr_g(True{}, M0, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, wq, b8, b9, b10, c1, c2, mU, jv, 0, 0], 13n), {==})
      +hzz = {(%Equal.sym(Bool, U32.is_eq(mU, 0), False{}, hz) : {U32.is_zero(Bool.to_u32(_)) == True{} : Bool}; {==}) :
        {U32.is_zero(Bool.to_u32(U32.is_eq(mU, 0))) == True{} : Bool}}
      Wk.wk.tot_if_f(R.Funcs(extra), True{}, Mc.M.eq(Mc.M.g(13n), Mc.M.c(0)), Mc.M.set(11n, Mc.M.c(Mc.I.zero())), Mc.M.make(11n, Mc.M.c(Mc.M.h.nat()), Mc.M.g(13n), Mc.M.c(0)), Wk.wk.with_regs(M0, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, wq, b8, b9, b10, c1, c2, mU, jv, 0, 0]), I.Cells.bytes(Hp.Cx.fi(x), N), y => Lg.Tot.go(R.Funcs(extra), True{}, Wbd.wbd.s_bind1(Mc.M.g(12n)), y, I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No), Lg.No, Cr.Cir.op.eval(Cr.Cir.Op.eq{}, mU, 0), he, hzz,
        wfn.cl_mk(dec_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, q, k, ax, rest, ca, tc, ce, e, wx, wq, b8, b9, b10, c2, mU, jv, t2, hsz2, hw3, h307, M0, c1, L, hs, himg2, hat2, hwin2, hn, hpx, hhw, hst, hfx, hout, houtn, hwx0))


# the test of the λ step (c3)
def wfn.ev3(+s: Cr.Cir.State, +tc: U32, +ca: U32, +ce: U32, +nn: U32, +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32,
  +c1: U32, +z12: U32, +mU: U32, +jU: U32, +r15: U32, +hic: {Lg.St.is_cell(s, c1) == True{} : Bool}) ->
  {Cr.Cir.eval.in(True{}, wfn.c3(), Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c1, z12, mU, jU, r15, 0])) ==
    Some{Bool.to_u32(U32.is_eq(r15, 0) && (Bool.not(U32.is_eq(jU, 0)) && (U32.is_eq(Hp.Tg(Lg.St.cells(s), c1), 7) &&
      Bool.not(U32.is_eq(Hp.Qn(Lg.St.cells(s), c1), 0)))))} : Maybe<&2, U32>}:
  +RS = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c1, z12, mU, jU, r15, 0] : List<&2, U32>}
  +st = Wk.wk.with_regs(s, RS)
  +eg = Wk.wk.wr_g(True{}, s, RS, 11n)
  +tg = Hp.Tg(Lg.St.cells(s), c1)
  +qn = Hp.Qn(Lg.St.cells(s), c1)
  +h1 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(15n), Mc.M.c(0), st, r15, 0, Wk.wk.wr_g(True{}, s, RS, 15n), {==})
  +h2 = Wk.wk.eval_op(True{}, Cr.Cir.Op.ne{}, Mc.M.g(14n), Mc.M.c(0), st, jU, 0, Wk.wk.wr_g(True{}, s, RS, 14n), {==})
  +h3 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(11n)), Mc.M.c(Mc.T.lam()), st, tg, 7, wfn.etg(s, RS, Mc.M.g(11n), c1, eg, hic), {==})
  +h4 = Wk.wk.eval_op(True{}, Cr.Cir.Op.ne{}, Mc.M.q(Mc.M.g(11n)), Mc.M.c(0), st, qn, 0, wfn.eqn(s, RS, Mc.M.g(11n), c1, eg, hic), {==})
  +A3 = Mc.M.eq(Mc.M.tag(Mc.M.g(11n)), Mc.M.c(Mc.T.lam()))
  +A4 = Mc.M.ne(Mc.M.q(Mc.M.g(11n)), Mc.M.c(0))
  +A2 = Mc.M.ne(Mc.M.g(14n), Mc.M.c(0))
  +h34 = wfn.eand(st, A3, A4, U32.is_eq(tg, 7), Bool.not(U32.is_eq(qn, 0)), h3, h4)
  +h234 = wfn.eand(st, A2, Mc.M.and(A3, A4), Bool.not(U32.is_eq(jU, 0)), U32.is_eq(tg, 7) && Bool.not(U32.is_eq(qn, 0)), h2, h34)
  wfn.eand(st, Mc.M.eq(Mc.M.g(15n), Mc.M.c(0)), Mc.M.and(A2, Mc.M.and(A3, A4)), U32.is_eq(r15, 0),
    Bool.not(U32.is_eq(jU, 0)) && (U32.is_eq(tg, 7) && Bool.not(U32.is_eq(qn, 0))), h1, h234)


# the commit after the units of a Zero: the argument goes, the walk goes on in t2
def wfn.cz_go(unpack_fn: WP.wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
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
  +hfix: {Hp.Fix(x, Wk.wk.with_regs(M, cregs)) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hq: {El.Quan.live(q) == True{} : Bool},
  +hpx: {Wk.wk.pot_tm(ax) == 2n : Nat},
  +c2: U32, +t2: Bk.Term, +z12: U32, +mU: U32, +jv: U32, +hj: {U32.is_eq(jv, 0) == True{} : Bool},
  +himg2: {Hp.V.img(x, Lg.St.cells(Wk.wk.with_regs(M, cregs)), c2) == True{} : Bool},
  +hat2: {Hp.V.is(Hp.V.at(x, Wk.wk.with_regs(M, cregs), c2, 0n), t2) == True{} : Bool},
  +hwin2: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Wk.wk.with_regs(M, cregs))), Lg.St.cells(Wk.wk.with_regs(M, cregs)), c2), x) == True{} : Bool},
  +hsz2: N.Le(1n+Pg.Term.size(t2), Pg.Term.size(Bk.Term.Prj{h})),
  +hw2: {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(Hp.Cx.ds(x), t2, e, wfn.U(U32.to_nat(jv), q, k, rest)) : A.AW}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, wfn.cz(), Wk.wk.with_regs(Wk.wk.with_regs(M, cregs), [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c2, z12, mU, jv, 2, 0]), I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No):
  match M:
    case Cr.Cir.State{+regsM, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regsM, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +ag = {A.Ag{q, k, ax} : A.Ag}
      +n = List.length(&2, A.Ag, e)
      +funcs = R.Funcs(extra)
      +b = I.Cells.bytes(Hp.Cx.fi(x), N)
      +wxv = Hp.Fd(2n, cells, ca)
      +wqv = Hp.Qn(cells, ca)
      +ca1 = Hp.Fd(1n, cells, ca)
      +scL = {[ca, wxv, wqv, b8, b9, b10, c2, z12, mU, jv, 2, 0] : List<&2, U32>}
      +RS3 = Wk.wk.RS(tc, ca, ce, n, 0, scL)
      +RS4 = Wk.wk.RS(tc, ca1, ce, n, 0, scL)
      +S3 = Wk.wk.with_regs(s, RS3)
      +S4 = Wk.wk.with_regs(s, RS4)
      -CONT = {z => Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.nop{}, z, b, wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No) : Cr.Cir.State -> Type}
      +chs_f = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, rest}}, chs}} : List<&2, Hp.Ch>}
      +stH = Wk.wk.with_regs(s, cregs)
      +hgo = WP.wp.hgo_ca(x, stH, L, rs, fs, chs, ce, e, ca, ag, rest, hs)
      +hca_cell = Wk.wk.chs_con_cell(x, stH, ag, rest, ca, hgo)
      +hf1 = Wk.wk.eval_field(True{}, 1n, Mc.M.g(5n), S3, ca, Wk.wk.wr_g(True{}, s, RS3, 5n), hca_cell)
      +hs4 = Hp.h.chs_swap(x, stH, L, rs, fs, [], Hp.Ch{ce, e}, Hp.Ch{ca, Con{ag, rest}}, chs, hs)
      +ewj = Wk.wk.u32_eq_ok(jv, 0, hj)
      +hw3 = {(%ewj : {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(Hp.Cx.ds(x), t2, e, wfn.U(U32.to_nat(_), q, k, rest)) : A.AW}; hw2) :
        {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(Hp.Cx.ds(x), t2, e, rest) : A.AW}}
      +tail = {Mc.M.do([Mc.M.set(0n, Mc.M.g(11n)), Mc.M.set(16n, Mc.M.c(1))]) : Cr.Cir.Stmt}
      trel = Wk.wk.release_arg_in(rel_fn, extra, x, S4, cregs, L, rs, fs, Con{Hp.Ch{ce, e}, chs}, 5n, 6n, ca, ag, rest, b,
        hs4, Wk.wk.wr_reg(s, RS4, 5n), Wk.wk.wr_reg(s, RS4, 6n))
      twk = Lg.tot.wk.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.dec(6n), Mc.M.release(5n)}, S4, b, b,
        x2 => &L2:List<&2, U32> -> {Lg.St.regs(x2) == Lg.St.regs(S4) : List<&2, U32>} &
          ({Hp.H(x, Wk.wk.with_regs(x2, cregs), L2, rs, fs, Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(S4), ca), rest}, Con{Hp.Ch{ce, e}, chs}}) &&
           Hp.Agree(L2, Lg.St.cells(S4), Lg.St.cells(x2)) && R.Shrunk(L2, L) &&
           U32.is_eq(Lg.St.next(x2), Lg.St.next(S4)) && Nat.is_le(R.Stat(x2), R.Stat(S4)) &&
           I.ImgOK.agree(x, Lg.St.cells(S4), Lg.St.cells(x2)) == True{} : Bool} &
          ({Lg.St.fixed(x2) == Lg.St.fixed(S4) : Lg.St.Fixed} &
           ({Lg.St.out(x2) == Lg.St.out(S4) : List<&2, Word(8n)>} & {Lg.St.outn(x2) == Lg.St.outn(S4) : U32}))),
        x2 => Lg.Tot.go(funcs, True{}, tail, x2, b, CONT, Lg.No), Lg.No, Lg.No,
        Wk.wk.nat_le_refl(b),
        x2 => pp => wfn.cz_after(extra, x, cregs, rs, fs, chs, st0, N, h, ih, q, k, ax, rest, s, L, tc, ce, e, ca, ca1, wxv, wqv, b8, b9, b10,
          c2, z12, mU, jv, t2, h307, himg2, hat2, hwin2, hsz2, hw3, hn, hhw, hst, hfx, hout, houtn, x2, pp),
        k0 => x2 => hh => hh, trel)
      tseq = Lg.tot.seq.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.dec(6n), Mc.M.release(5n)}, tail, S4, b, CONT, Lg.No, twk)
      tre = WC.wc.tot_reassoc(funcs, True{}, Mc.M.dec(6n), Mc.M.release(5n), tail, S4, b, CONT, tseq)
      Wk.wk.set_wr(funcs, True{}, 1n, Mc.M.f(1n, Mc.M.g(5n)), Cr.Cir.Stmt.seq{Mc.M.dec(6n), Cr.Cir.Stmt.seq{Mc.M.release(5n), tail}},
        s, RS3, b, CONT, ca1, hf1, {==}, tre)

# the commit of the λ step: the new nat is bound, the walk goes on in t2
def wfn.cl_go(unpack_fn: WP.wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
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
  +hfix: {Hp.Fix(x, Wk.wk.with_regs(M, cregs)) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hq: {El.Quan.live(q) == True{} : Bool},
  +hpx: {Wk.wk.pot_tm(ax) == 2n : Nat},
  +c1: U32, +c2: U32, +t2: Bk.Term, +mU: U32, +jv: U32, +hj: {U32.is_eq(jv, 0) == True{} : Bool},
  +himg2: {Hp.V.img(x, Lg.St.cells(Wk.wk.with_regs(M, cregs)), c2) == True{} : Bool},
  +hat2: {Hp.V.is(Hp.V.at(x, Wk.wk.with_regs(M, cregs), c2, 0n), t2) == True{} : Bool},
  +hwin2: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Wk.wk.with_regs(M, cregs))), Lg.St.cells(Wk.wk.with_regs(M, cregs)), c2), x) == True{} : Bool},
  +hsz2: N.Le(1n+Pg.Term.size(t2), Pg.Term.size(Bk.Term.Prj{h})),
  +hw2: {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(Hp.Cx.ds(x), t2, Con{A.Ag{q, k, Hp.V.nat(U32.to_nat(mU))}, e}, wfn.U(U32.to_nat(jv), q, k, rest)) : A.AW}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, wfn.cl(), Wk.wk.with_regs(Wk.wk.with_regs(M, cregs), [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c1, c2, mU, jv, 0, 0]), I.Cells.bytes(Hp.Cx.fi(x), N), z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No):
  match M:
    case Cr.Cir.State{+regsM, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +M0 = {Cr.Cir.State{regsM, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +ewj = Wk.wk.u32_eq_ok(jv, 0, hj)
      +E2 = {Con{A.Ag{q, k, Hp.V.nat(U32.to_nat(mU))}, e} : List<&2, A.Ag>}
      +hw3 = {(%ewj : {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(Hp.Cx.ds(x), t2, E2, wfn.U(U32.to_nat(_), q, k, rest)) : A.AW}; hw2) :
        {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(Hp.Cx.ds(x), t2, E2, rest) : A.AW}}
      +wxv = Hp.Fd(2n, cells, ca)
      +wqv = Hp.Qn(cells, ca)
      t = wfn.cl_if(U32.is_eq(mU, 0), dec_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, q, k, ax, rest, ca, tc, ce, e, wxv, wqv,
        b8, b9, b10, c2, mU, jv, t2, hsz2, hw3, h307, M0, c1, L, hs, himg2, hat2, hwin2, hn, hpx, hhw, hst, hfx, hout, houtn, {==}, {==})
      Lg.tot.seq.go(R.Funcs(extra), True{}, Mc.M.if(Mc.M.eq(Mc.M.g(13n), Mc.M.c(0)), Mc.M.set(11n, Mc.M.c(Mc.I.zero())),
        Mc.M.make(11n, Mc.M.c(Mc.M.h.nat()), Mc.M.g(13n), Mc.M.c(0))), Wbd.wbd.s_bind1(Mc.M.g(12n)),
        Wk.wk.with_regs(M0, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wxv, wqv, b8, b9, b10, c1, c2, mU, jv, 0, 0]), I.Cells.bytes(Hp.Cx.fi(x), N),
        z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No, t)


def wfn.end2(unpack_fn: WP.wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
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
  +hfix: {Hp.Fix(x, Wk.wk.with_regs(M, cregs)) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hq: {El.Quan.live(q) == True{} : Bool},
  +hpx: {Wk.wk.pot_tm(ax) == 2n : Nat},
  +o: U32, +mU: U32,
  +y: Cr.Cir.State, p: wfn.wl11.P<x, Wk.wk.with_regs(M, cregs), tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, Hp.Cx.ds(x), e, q, k, rest, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), Pg.Term.size(Bk.Term.Prj{h}), o, mU, y>) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.when(Mc.M.eq(Mc.M.g(14n), Mc.M.c(0)), wfn.cz()), Cr.Cir.Stmt.nop{}}, y, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No):
  match p:
    case wfn.wl11.P.z{+c2, +t2, +jv, +ez, +hj, +himg2, +hat2, +hwin2, +hsz2, +hw2}:
      +RS = {[tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c2, o, mU, jv, 2, 0] : List<&2, U32>}
      +st = Wk.wk.with_regs(Wk.wk.with_regs(M, cregs), [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c2, o, mU, jv, 2, 0])
      +he = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(14n), Mc.M.c(0), st, jv, 0, Wk.wk.wr_g(True{}, Wk.wk.with_regs(M, cregs), RS, 14n), {==})
      +hnz = {(%Equal.sym(Bool, U32.is_eq(jv, 0), True{}, hj) : {U32.is_zero(Bool.to_u32(_)) == False{} : Bool}; {==}) :
        {U32.is_zero(Bool.to_u32(U32.is_eq(jv, 0))) == False{} : Bool}}
      tc0 = wfn.cz_go(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, b11, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hfix, h307, hq, hpx, c2, t2, o, mU, jv, hj, himg2, hat2, hwin2, hsz2, hw2)
      wfn.coerce(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.when(Mc.M.eq(Mc.M.g(14n), Mc.M.c(0)), wfn.cz()), Cr.Cir.Stmt.nop{}}, y, st, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), ez,
        Lg.tot.seq.go(R.Funcs(extra), True{}, Mc.M.when(Mc.M.eq(Mc.M.g(14n), Mc.M.c(0)), wfn.cz()), Cr.Cir.Stmt.nop{}, st, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No,
          Wk.wk.tot_if_t(R.Funcs(extra), True{}, Mc.M.eq(Mc.M.g(14n), Mc.M.c(0)), wfn.cz(), Cr.Cir.Stmt.nop{}, st, I.Cells.bytes(Hp.Cx.fi(x), N),
            z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No,
            Cr.Cir.op.eval(Cr.Cir.Op.eq{}, jv, 0), he, hnz, tc0)))
    case wfn.wl11.P.n{+c2, +jv, +ez, +hj}:
      +RS = {[tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c2, o, mU, jv, 2, 0] : List<&2, U32>}
      +st = Wk.wk.with_regs(Wk.wk.with_regs(M, cregs), [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c2, o, mU, jv, 2, 0])
      +he = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(14n), Mc.M.c(0), st, jv, 0, Wk.wk.wr_g(True{}, Wk.wk.with_regs(M, cregs), RS, 14n), {==})
      +hz = {(%Equal.sym(Bool, U32.is_eq(jv, 0), False{}, hj) : {U32.is_zero(Bool.to_u32(_)) == True{} : Bool}; {==}) :
        {U32.is_zero(Bool.to_u32(U32.is_eq(jv, 0))) == True{} : Bool}}
      wfn.coerce(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.when(Mc.M.eq(Mc.M.g(14n), Mc.M.c(0)), wfn.cz()), Cr.Cir.Stmt.nop{}}, y, st, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), ez,
        wfn.skip2(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, b11, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, c2, o, mU, jv, 2, Mc.M.eq(Mc.M.g(14n), Mc.M.c(0)), wfn.cz(), Cr.Cir.op.eval(Cr.Cir.Op.eq{}, jv, 0), he, hz))


def wfn.end3(unpack_fn: WP.wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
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
  +hfix: {Hp.Fix(x, Wk.wk.with_regs(M, cregs)) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hq: {El.Quan.live(q) == True{} : Bool},
  +hpx: {Wk.wk.pot_tm(ax) == 2n : Nat},
  +o: U32, +mU: U32,
  +y: Cr.Cir.State, p: wfn.wl12.P<x, Wk.wk.with_regs(M, cregs), tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, Hp.Cx.ds(x), Con{A.Ag{q, k, Hp.V.nat(U32.to_nat(mU))}, e}, q, k, rest, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), Pg.Term.size(Bk.Term.Prj{h}), o, mU, y>) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.when(Mc.M.eq(Mc.M.g(14n), Mc.M.c(0)), wfn.cl()), Cr.Cir.Stmt.nop{}}, y, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No):
  match p:
    case wfn.wl12.P.z{+c2, +t2, +jv, +ez, +hj, +himg2, +hat2, +hwin2, +hsz2, +hw2}:
      +RS = {[tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, o, c2, mU, jv, 0, 0] : List<&2, U32>}
      +st = Wk.wk.with_regs(Wk.wk.with_regs(M, cregs), [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, o, c2, mU, jv, 0, 0])
      +he = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(14n), Mc.M.c(0), st, jv, 0, Wk.wk.wr_g(True{}, Wk.wk.with_regs(M, cregs), RS, 14n), {==})
      +hnz = {(%Equal.sym(Bool, U32.is_eq(jv, 0), True{}, hj) : {U32.is_zero(Bool.to_u32(_)) == False{} : Bool}; {==}) :
        {U32.is_zero(Bool.to_u32(U32.is_eq(jv, 0))) == False{} : Bool}}
      tc0 = wfn.cl_go(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, b11, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hfix, h307, hq, hpx, o, c2, t2, mU, jv, hj, himg2, hat2, hwin2, hsz2, hw2)
      wfn.coerce(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.when(Mc.M.eq(Mc.M.g(14n), Mc.M.c(0)), wfn.cl()), Cr.Cir.Stmt.nop{}}, y, st, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), ez,
        Lg.tot.seq.go(R.Funcs(extra), True{}, Mc.M.when(Mc.M.eq(Mc.M.g(14n), Mc.M.c(0)), wfn.cl()), Cr.Cir.Stmt.nop{}, st, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No,
          Wk.wk.tot_if_t(R.Funcs(extra), True{}, Mc.M.eq(Mc.M.g(14n), Mc.M.c(0)), wfn.cl(), Cr.Cir.Stmt.nop{}, st, I.Cells.bytes(Hp.Cx.fi(x), N),
            z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.nop{}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No,
            Cr.Cir.op.eval(Cr.Cir.Op.eq{}, jv, 0), he, hnz, tc0)))
    case wfn.wl12.P.n{+c2, +jv, +ez, +hj}:
      +RS = {[tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, o, c2, mU, jv, 0, 0] : List<&2, U32>}
      +st = Wk.wk.with_regs(Wk.wk.with_regs(M, cregs), [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, o, c2, mU, jv, 0, 0])
      +he = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(14n), Mc.M.c(0), st, jv, 0, Wk.wk.wr_g(True{}, Wk.wk.with_regs(M, cregs), RS, 14n), {==})
      +hz = {(%Equal.sym(Bool, U32.is_eq(jv, 0), False{}, hj) : {U32.is_zero(Bool.to_u32(_)) == True{} : Bool}; {==}) :
        {U32.is_zero(Bool.to_u32(U32.is_eq(jv, 0))) == True{} : Bool}}
      wfn.coerce(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.when(Mc.M.eq(Mc.M.g(14n), Mc.M.c(0)), wfn.cl()), Cr.Cir.Stmt.nop{}}, y, st, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), ez,
        wfn.skip2(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, b11, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, o, c2, mU, jv, 0, Mc.M.eq(Mc.M.g(14n), Mc.M.c(0)), wfn.cl(), Cr.Cir.op.eval(Cr.Cir.Op.eq{}, jv, 0), he, hz))


# a Zero hit: the units go, then the commit or the general path
def wfn.af_b(unpack_fn: WP.wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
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
  +hfix: {Hp.Fix(x, Wk.wk.with_regs(M, cregs)) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hq: {El.Quan.live(q) == True{} : Bool},
  +hpx: {Wk.wk.pot_tm(ax) == 2n : Nat},
  +c1: U32, +t1: Bk.Term, +z12: U32, +mU: U32, +jU: U32,
  +himg1: {Hp.V.img(x, Lg.St.cells(Wk.wk.with_regs(M, cregs)), c1) == True{} : Bool},
  +hat1: {Hp.V.is(Hp.V.at(x, Wk.wk.with_regs(M, cregs), c1, 0n), t1) == True{} : Bool},
  +hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Wk.wk.with_regs(M, cregs))), Lg.St.cells(Wk.wk.with_regs(M, cregs)), c1), x) == True{} : Bool},
  +hsz1: N.Le(1n+Pg.Term.size(t1), Pg.Term.size(Bk.Term.Prj{h})),
  +hw1: {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(Hp.Cx.ds(x), t1, e, wfn.U(U32.to_nat(jU), q, k, rest)) : A.AW}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, wfn.p2(), Wk.wk.with_regs(Wk.wk.with_regs(M, cregs), [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c1, z12, mU, jU, 2, 0]), I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No):
  +st = Wk.wk.with_regs(Wk.wk.with_regs(M, cregs), [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c1, z12, mU, jU, 2, 0])
  +er = {Wk.wk.v_is_some(Hp.V.at(x, Wk.wk.with_regs(M, cregs), c1, 0n), t1, hat1) : {Hp.V.tm(U32.to_nat(Lg.St.next(Wk.wk.with_regs(M, cregs))), x, Lg.St.cells(Wk.wk.with_regs(M, cregs)), c1, 0n) == Some{t1} : Maybe<&2, Bk.Term>}}
  tw = Lg.tot.wk.go(R.Funcs(extra), True{}, Mc.M.while(wfn.cw(11n), wfn.bw(11n)), st, I.Cells.bytes(Hp.Cx.fi(x), N), I.Cells.bytes(Hp.Cx.fi(x), N), z => wfn.wl11.P<x, Wk.wk.with_regs(M, cregs), tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, Hp.Cx.ds(x), e, q, k, rest, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), Pg.Term.size(Bk.Term.Prj{h}), z12, mU, z>,
    z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.when(Mc.M.eq(Mc.M.g(14n), Mc.M.c(0)), wfn.cz()), Cr.Cir.Stmt.nop{}}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No, Lg.No, Wk.wk.nat_le_refl(I.Cells.bytes(Hp.Cx.fi(x), N)),
    y => pp => wfn.end2(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, b11, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hfix, h307, hq, hpx, z12, mU, y, pp), k0 => y => hh => hh,
    wfn.wl11(t1, R.Funcs(extra), x, Wk.wk.with_regs(M, cregs), I.Cells.bytes(Hp.Cx.fi(x), N), tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, Hp.Cx.ds(x), e, q, k, rest, hq, h307, hfix, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), Pg.Term.size(Bk.Term.Prj{h}), z12, mU, c1, jU, U32.to_nat(Lg.St.next(Wk.wk.with_regs(M, cregs))), himg1, hat1, hwin1, er, hsz1, hw1))
  Lg.tot.seq.go(R.Funcs(extra), True{}, Mc.M.while(wfn.cw(11n), wfn.bw(11n)), Cr.Cir.Stmt.seq{Mc.M.when(Mc.M.eq(Mc.M.g(14n), Mc.M.c(0)), wfn.cz()), Cr.Cir.Stmt.nop{}}, st, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No, tw)

# the λ step, at the λ
def wfn.lam_go2(unpack_fn: WP.wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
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
  +hfix: {Hp.Fix(x, Wk.wk.with_regs(M, cregs)) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hq: {El.Quan.live(q) == True{} : Bool},
  +hpx: {Wk.wk.pot_tm(ax) == 2n : Nat},
  +c1: U32, +p: Bk.Quan, +f: Bk.Term, +z12: U32, +mU: U32, +jU: U32,
  +himg1: {Hp.V.img(x, Lg.St.cells(Wk.wk.with_regs(M, cregs)), c1) == True{} : Bool},
  +hat1: {Hp.V.is(Hp.V.at(x, Wk.wk.with_regs(M, cregs), c1, 0n), Bk.Term.Lam{p, f}) == True{} : Bool},
  +hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Wk.wk.with_regs(M, cregs))), Lg.St.cells(Wk.wk.with_regs(M, cregs)), c1), x) == True{} : Bool},
  +hsz1: N.Le(Pg.Term.size(Bk.Term.Lam{p, f}), Pg.Term.size(Bk.Term.Prj{h})),
  +hw1: {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(Hp.Cx.ds(x), Bk.Term.Lam{p, f}, e, Con{A.Ag{q, k, Hp.V.nat(U32.to_nat(mU))}, wfn.U(U32.to_nat(jU), q, k, rest)}) : A.AW},
  +hp: {U32.is_zero(Mc.Img.quan(p)) == False{} : Bool}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, wfn.b3(), Wk.wk.with_regs(Wk.wk.with_regs(M, cregs), [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c1, z12, mU, jU, 0, 0]), I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No):
  +RS = {[tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c1, z12, mU, jU, 0, 0] : List<&2, U32>}
  +hic = Wk.wk.fix_is_cell_img(x, Wk.wk.with_regs(M, cregs), c1, hfix, himg1)
  +eg11 = Wk.wk.wr_g(True{}, Wk.wk.with_regs(M, cregs), RS, 11n)
  +ef = wfn.ef(Wk.wk.with_regs(M, cregs), RS, 2n, Mc.M.g(11n), c1, eg11, hic)
  +c2 = Hp.Fd(2n, Lg.St.cells(Wk.wk.with_regs(M, cregs)), c1)
  -GG = {Lg.Tot.go(R.Funcs(extra), True{}, wfn.b3(), Wk.wk.with_regs(Wk.wk.with_regs(M, cregs), [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c1, z12, mU, jU, 0, 0]), I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No) : Type}
  wfn.ch_lam(x, Wk.wk.with_regs(M, cregs), c1, p, f, h307, himg1, hat1, hwin1, GG, himg2 => hat2 => hwin2 => (
    +er2 = {Wk.wk.v_is_some(Hp.V.at(x, Wk.wk.with_regs(M, cregs), c2, 0n), f, hat2) : {Hp.V.tm(U32.to_nat(Lg.St.next(Wk.wk.with_regs(M, cregs))), x, Lg.St.cells(Wk.wk.with_regs(M, cregs)), c2, 0n) == Some{f} : Maybe<&2, Bk.Term>}}
    +hw2 = Equal.trans(A.AW, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), A.AM.walk(Hp.Cx.ds(x), Bk.Term.Lam{p, f}, e, Con{A.Ag{q, k, Hp.V.nat(U32.to_nat(mU))}, wfn.U(U32.to_nat(jU), q, k, rest)}),
      A.AM.walk(Hp.Cx.ds(x), f, Con{A.Ag{q, k, Hp.V.nat(U32.to_nat(mU))}, e}, wfn.U(U32.to_nat(jU), q, k, rest)), hw1,
      wfn.w_lam(Hp.Cx.ds(x), p, f, e, q, k, U32.to_nat(mU), wfn.U(U32.to_nat(jU), q, k, rest), hq, hp))
    tw = Lg.tot.wk.go(R.Funcs(extra), True{}, Mc.M.while(wfn.cw(12n), wfn.bw(12n)), Wk.wk.with_regs(Wk.wk.with_regs(M, cregs), [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c1, c2, mU, jU, 0, 0]), I.Cells.bytes(Hp.Cx.fi(x), N), I.Cells.bytes(Hp.Cx.fi(x), N), z => wfn.wl12.P<x, Wk.wk.with_regs(M, cregs), tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, Hp.Cx.ds(x), Con{A.Ag{q, k, Hp.V.nat(U32.to_nat(mU))}, e}, q, k, rest, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), Pg.Term.size(Bk.Term.Prj{h}), c1, mU, z>,
      z => Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.when(Mc.M.eq(Mc.M.g(14n), Mc.M.c(0)), wfn.cl()), Cr.Cir.Stmt.nop{}}, z, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), Lg.No, Lg.No, Wk.wk.nat_le_refl(I.Cells.bytes(Hp.Cx.fi(x), N)),
      y => pp => wfn.end3(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, b11, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hfix, h307, hq, hpx, c1, mU, y, pp), k0 => y => hh => hh,
      wfn.wl12(f, R.Funcs(extra), x, Wk.wk.with_regs(M, cregs), I.Cells.bytes(Hp.Cx.fi(x), N), tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, Hp.Cx.ds(x), Con{A.Ag{q, k, Hp.V.nat(U32.to_nat(mU))}, e}, q, k, rest, hq, h307, hfix, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), Pg.Term.size(Bk.Term.Prj{h}), c1, mU, c2, jU, U32.to_nat(Lg.St.next(Wk.wk.with_regs(M, cregs))), himg2, hat2, hwin2, er2, hsz1, hw2))
    tseq = Lg.tot.seq.go(R.Funcs(extra), True{}, Mc.M.while(wfn.cw(12n), wfn.bw(12n)), Cr.Cir.Stmt.seq{Mc.M.when(Mc.M.eq(Mc.M.g(14n), Mc.M.c(0)), wfn.cl()), Cr.Cir.Stmt.nop{}}, Wk.wk.with_regs(Wk.wk.with_regs(M, cregs), [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c1, c2, mU, jU, 0, 0]), I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No, tw)
    WP.wp.set_seq_wr(R.Funcs(extra), True{}, 12n, Mc.M.f(2n, Mc.M.g(11n)), Cr.Cir.Stmt.seq{Mc.M.while(wfn.cw(12n), wfn.bw(12n)), Cr.Cir.Stmt.seq{Mc.M.when(Mc.M.eq(Mc.M.g(14n), Mc.M.c(0)), wfn.cl()), Cr.Cir.Stmt.nop{}}},
      Wk.wk.with_regs(M, cregs), RS, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), c2, ef, {==}, tseq)))

# the λ step: the test holds
def wfn.lam_go(unpack_fn: WP.wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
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
  +hfix: {Hp.Fix(x, Wk.wk.with_regs(M, cregs)) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hq: {El.Quan.live(q) == True{} : Bool},
  +hpx: {Wk.wk.pot_tm(ax) == 2n : Nat},
  +c1: U32, +t1: Bk.Term, +z12: U32, +mU: U32, +jU: U32,
  +himg1: {Hp.V.img(x, Lg.St.cells(Wk.wk.with_regs(M, cregs)), c1) == True{} : Bool},
  +hat1: {Hp.V.is(Hp.V.at(x, Wk.wk.with_regs(M, cregs), c1, 0n), t1) == True{} : Bool},
  +hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Wk.wk.with_regs(M, cregs))), Lg.St.cells(Wk.wk.with_regs(M, cregs)), c1), x) == True{} : Bool},
  +hsz1: N.Le(Pg.Term.size(t1), Pg.Term.size(Bk.Term.Prj{h})),
  +hw1: {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(Hp.Cx.ds(x), t1, e, Con{A.Ag{q, k, Hp.V.nat(U32.to_nat(mU))}, wfn.U(U32.to_nat(jU), q, k, rest)}) : A.AW},
  +hB: {(Bool.not(U32.is_eq(jU, 0)) && (U32.is_eq(Hp.Tg(Lg.St.cells(Wk.wk.with_regs(M, cregs)), c1), 7) && Bool.not(U32.is_eq(Hp.Qn(Lg.St.cells(Wk.wk.with_regs(M, cregs)), c1), 0)))) == True{} : Bool}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, wfn.b3(), Wk.wk.with_regs(Wk.wk.with_regs(M, cregs), [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c1, z12, mU, jU, 0, 0]), I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No):
  +tg = Hp.Tg(Lg.St.cells(Wk.wk.with_regs(M, cregs)), c1)
  +qn = Hp.Qn(Lg.St.cells(Wk.wk.with_regs(M, cregs)), c1)
  +h23 = K.bool.and_r(Bool.not(U32.is_eq(jU, 0)), U32.is_eq(tg, 7) && Bool.not(U32.is_eq(qn, 0)), hB)
  +h2 = K.bool.and_l(U32.is_eq(tg, 7), Bool.not(U32.is_eq(qn, 0)), h23)
  +h3 = wfn.not_t(U32.is_eq(qn, 0), K.bool.and_r(U32.is_eq(tg, 7), Bool.not(U32.is_eq(qn, 0)), h23))
  +hv = wfn.tag_is(x, Wk.wk.with_regs(M, cregs), c1, t1, 7, hat1, Wk.wk.u32_eq_ok(tg, 7, h2), {==})
  wfn.tinv_lam(t1, hv, Lg.Tot.go(R.Funcs(extra), True{}, wfn.b3(), Wk.wk.with_regs(Wk.wk.with_regs(M, cregs), [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c1, z12, mU, jU, 0, 0]), I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No), p => f => et => (
    +hatL = {(%et : {Hp.V.is(Hp.V.at(x, Wk.wk.with_regs(M, cregs), c1, 0n), _) == True{} : Bool}; hat1) : {Hp.V.is(Hp.V.at(x, Wk.wk.with_regs(M, cregs), c1, 0n), Bk.Term.Lam{p, f}) == True{} : Bool}}
    +hszL = {(%et : N.Le(Pg.Term.size(_), Pg.Term.size(Bk.Term.Prj{h})); hsz1) : N.Le(Pg.Term.size(Bk.Term.Lam{p, f}), Pg.Term.size(Bk.Term.Prj{h}))}
    +hwL = {(%et : {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(Hp.Cx.ds(x), _, e, Con{A.Ag{q, k, Hp.V.nat(U32.to_nat(mU))}, wfn.U(U32.to_nat(jU), q, k, rest)}) : A.AW}; hw1) :
      {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(Hp.Cx.ds(x), Bk.Term.Lam{p, f}, e, Con{A.Ag{q, k, Hp.V.nat(U32.to_nat(mU))}, wfn.U(U32.to_nat(jU), q, k, rest)}) : A.AW}}
    +elq = wfn.lam_qn(x, Wk.wk.with_regs(M, cregs), c1, p, f, hatL)
    +hp = {(%elq : {U32.is_zero(_) == False{} : Bool}; h3) : {U32.is_zero(Mc.Img.quan(p)) == False{} : Bool}}
    wfn.lam_go2(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, b11, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hfix, h307, hq, hpx, c1, p, f, z12, mU, jU, himg1, hatL, hwin1, hszL, hwL, hp)))

# the λ test (c3) at r15 = 0
def wfn.af_a(unpack_fn: WP.wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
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
  +hfix: {Hp.Fix(x, Wk.wk.with_regs(M, cregs)) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hq: {El.Quan.live(q) == True{} : Bool},
  +hpx: {Wk.wk.pot_tm(ax) == 2n : Nat},
  +c1: U32, +t1: Bk.Term, +z12: U32, +mU: U32, +jU: U32,
  +himg1: {Hp.V.img(x, Lg.St.cells(Wk.wk.with_regs(M, cregs)), c1) == True{} : Bool},
  +hat1: {Hp.V.is(Hp.V.at(x, Wk.wk.with_regs(M, cregs), c1, 0n), t1) == True{} : Bool},
  +hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Wk.wk.with_regs(M, cregs))), Lg.St.cells(Wk.wk.with_regs(M, cregs)), c1), x) == True{} : Bool},
  +hsz1: N.Le(Pg.Term.size(t1), Pg.Term.size(Bk.Term.Prj{h})),
  +hw1: {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AM.walk(Hp.Cx.ds(x), t1, e, Con{A.Ag{q, k, Hp.V.nat(U32.to_nat(mU))}, wfn.U(U32.to_nat(jU), q, k, rest)}) : A.AW},
  +bB: Bool, +hB: {(Bool.not(U32.is_eq(jU, 0)) && (U32.is_eq(Hp.Tg(Lg.St.cells(Wk.wk.with_regs(M, cregs)), c1), 7) && Bool.not(U32.is_eq(Hp.Qn(Lg.St.cells(Wk.wk.with_regs(M, cregs)), c1), 0)))) == bB : Bool}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, wfn.p3(), Wk.wk.with_regs(Wk.wk.with_regs(M, cregs), [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c1, z12, mU, jU, 0, 0]), I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No):
  match bB:
    case True{}:
      +hic = Wk.wk.fix_is_cell_img(x, Wk.wk.with_regs(M, cregs), c1, hfix, himg1)
      +he3 = wfn.ev3(Wk.wk.with_regs(M, cregs), tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c1, z12, mU, jU, 0, hic)
      +hnz = {(%Equal.sym(Bool, Bool.not(U32.is_eq(jU, 0)) && (U32.is_eq(Hp.Tg(Lg.St.cells(Wk.wk.with_regs(M, cregs)), c1), 7) && Bool.not(U32.is_eq(Hp.Qn(Lg.St.cells(Wk.wk.with_regs(M, cregs)), c1), 0))), True{}, hB) : {U32.is_zero(Bool.to_u32(_)) == False{} : Bool}; {==}) :
        {U32.is_zero(Bool.to_u32(Bool.not(U32.is_eq(jU, 0)) && (U32.is_eq(Hp.Tg(Lg.St.cells(Wk.wk.with_regs(M, cregs)), c1), 7) && Bool.not(U32.is_eq(Hp.Qn(Lg.St.cells(Wk.wk.with_regs(M, cregs)), c1), 0))))) == False{} : Bool}}
      Wk.wk.tot_if_t(R.Funcs(extra), True{}, wfn.c3(), wfn.b3(), Cr.Cir.Stmt.nop{}, Wk.wk.with_regs(Wk.wk.with_regs(M, cregs), [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c1, z12, mU, jU, 0, 0]), I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No, Bool.to_u32(Bool.not(U32.is_eq(jU, 0)) && (U32.is_eq(Hp.Tg(Lg.St.cells(Wk.wk.with_regs(M, cregs)), c1), 7) && Bool.not(U32.is_eq(Hp.Qn(Lg.St.cells(Wk.wk.with_regs(M, cregs)), c1), 0)))), he3, hnz,
        wfn.lam_go(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, b11, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hfix, h307, hq, hpx, c1, t1, z12, mU, jU, himg1, hat1, hwin1, hsz1, hw1, hB))
    case False{}:
      +hic = Wk.wk.fix_is_cell_img(x, Wk.wk.with_regs(M, cregs), c1, hfix, himg1)
      +he3 = wfn.ev3(Wk.wk.with_regs(M, cregs), tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c1, z12, mU, jU, 0, hic)
      +hz = {(%Equal.sym(Bool, Bool.not(U32.is_eq(jU, 0)) && (U32.is_eq(Hp.Tg(Lg.St.cells(Wk.wk.with_regs(M, cregs)), c1), 7) && Bool.not(U32.is_eq(Hp.Qn(Lg.St.cells(Wk.wk.with_regs(M, cregs)), c1), 0))), False{}, hB) : {U32.is_zero(Bool.to_u32(_)) == True{} : Bool}; {==}) :
        {U32.is_zero(Bool.to_u32(Bool.not(U32.is_eq(jU, 0)) && (U32.is_eq(Hp.Tg(Lg.St.cells(Wk.wk.with_regs(M, cregs)), c1), 7) && Bool.not(U32.is_eq(Hp.Qn(Lg.St.cells(Wk.wk.with_regs(M, cregs)), c1), 0))))) == True{} : Bool}}
      wfn.skip(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, b11, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, c1, z12, mU, jU, 0, wfn.c3(), wfn.b3(), Bool.to_u32(Bool.not(U32.is_eq(jU, 0)) && (U32.is_eq(Hp.Tg(Lg.St.cells(Wk.wk.with_regs(M, cregs)), c1), 7) && Bool.not(U32.is_eq(Hp.Qn(Lg.St.cells(Wk.wk.with_regs(M, cregs)), c1), 0)))), he3, hz)

# after the loop of Prj steps
def wfn.af(unpack_fn: WP.wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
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
  +hfix: {Hp.Fix(x, Wk.wk.with_regs(M, cregs)) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hq: {El.Quan.live(q) == True{} : Bool},
  +hpx: {Wk.wk.pot_tm(ax) == 2n : Nat},
  +y: Cr.Cir.State, p: wfn.P1<x, Wk.wk.with_regs(M, cregs), tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, Hp.Cx.ds(x), e, q, k, rest, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), Pg.Term.size(Bk.Term.Prj{h}), y>) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([wfn.ifz()]), y, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No):
  match p:
    case wfn.P1.a{+c1, +t1, +z12, +mU, +jU, +ez, +himg1, +hat1, +hwin1, +hsz1, +hw1, +hne1}:
      +RS = {[tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c1, z12, mU, jU, 0, 0] : List<&2, U32>}
      +st = Wk.wk.with_regs(Wk.wk.with_regs(M, cregs), [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c1, z12, mU, jU, 0, 0])
      +he15 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(15n), Mc.M.c(2), st, 0, 2, Wk.wk.wr_g(True{}, Wk.wk.with_regs(M, cregs), RS, 15n), {==})
      tif = Wk.wk.tot_if_f(R.Funcs(extra), True{}, Mc.M.eq(Mc.M.g(15n), Mc.M.c(2)), wfn.p2(), wfn.p3(), st, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No,
        Cr.Cir.op.eval(Cr.Cir.Op.eq{}, 0, 2), he15, {==},
        wfn.af_a(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, b11, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hfix, h307, hq, hpx, c1, t1, z12, mU, jU, himg1, hat1, hwin1, hsz1, hw1, Bool.not(U32.is_eq(jU, 0)) && (U32.is_eq(Hp.Tg(Lg.St.cells(Wk.wk.with_regs(M, cregs)), c1), 7) && Bool.not(U32.is_eq(Hp.Qn(Lg.St.cells(Wk.wk.with_regs(M, cregs)), c1), 0))), {==}))
      wfn.coerce(R.Funcs(extra), True{}, Mc.M.do([wfn.ifz()]), y, st, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), ez, WP.wp.tot_then_nop(R.Funcs(extra), True{}, wfn.ifz(), st, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), tif))
    case wfn.P1.b{+c1, +t1, +z12, +mU, +jU, +ez, +himg1, +hat1, +hwin1, +hsz1, +hw1}:
      +RS = {[tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c1, z12, mU, jU, 2, 0] : List<&2, U32>}
      +st = Wk.wk.with_regs(Wk.wk.with_regs(M, cregs), [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c1, z12, mU, jU, 2, 0])
      +he15 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(15n), Mc.M.c(2), st, 2, 2, Wk.wk.wr_g(True{}, Wk.wk.with_regs(M, cregs), RS, 15n), {==})
      tif = Wk.wk.tot_if_t(R.Funcs(extra), True{}, Mc.M.eq(Mc.M.g(15n), Mc.M.c(2)), wfn.p2(), wfn.p3(), st, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No,
        Cr.Cir.op.eval(Cr.Cir.Op.eq{}, 2, 2), he15, {==},
        wfn.af_b(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, b11, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hfix, h307, hq, hpx, c1, t1, z12, mU, jU, himg1, hat1, hwin1, hsz1, hw1))
      wfn.coerce(R.Funcs(extra), True{}, Mc.M.do([wfn.ifz()]), y, st, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), ez, WP.wp.tot_then_nop(R.Funcs(extra), True{}, wfn.ifz(), st, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), tif))
    case wfn.P1.c{+c1, +z12, +mU, +jU, +ez, +himg1}:
      +RS = {[tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c1, z12, mU, jU, 3, 0] : List<&2, U32>}
      +st = Wk.wk.with_regs(Wk.wk.with_regs(M, cregs), [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c1, z12, mU, jU, 3, 0])
      +he15 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(15n), Mc.M.c(2), st, 3, 2, Wk.wk.wr_g(True{}, Wk.wk.with_regs(M, cregs), RS, 15n), {==})
      +hic = Wk.wk.fix_is_cell_img(x, Wk.wk.with_regs(M, cregs), c1, hfix, himg1)
      +he3 = wfn.ev3(Wk.wk.with_regs(M, cregs), tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c1, z12, mU, jU, 3, hic)
      tif = Wk.wk.tot_if_f(R.Funcs(extra), True{}, Mc.M.eq(Mc.M.g(15n), Mc.M.c(2)), wfn.p2(), wfn.p3(), st, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No,
        Cr.Cir.op.eval(Cr.Cir.Op.eq{}, 3, 2), he15, {==},
        wfn.skip(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, b11, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, c1, z12, mU, jU, 3, wfn.c3(), wfn.b3(), 0, he3, {==}))
      wfn.coerce(R.Funcs(extra), True{}, Mc.M.do([wfn.ifz()]), y, st, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), ez, WP.wp.tot_then_nop(R.Funcs(extra), True{}, wfn.ifz(), st, I.Cells.bytes(Hp.Cx.fi(x), N), wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), tif))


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
  match M:
    case Cr.Cir.State{+regsM, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +M0 = {Cr.Cir.State{regsM, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +funcs = R.Funcs(extra)
      +sw = Wk.wk.with_regs(M0, cregs)
      +wx = Hp.Fd(2n, cells, ca)
      +RS0 = {[tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M0), ca), Hp.Qn(Lg.St.cells(M0), ca), b8, b9, b10, b11, b12, b13, b14, Hp.Tg(Lg.St.cells(M0), Hp.Fd(2n, Lg.St.cells(M0), ca)), 0] : List<&2, U32>}
      +chs1 = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}} : List<&2, Hp.Ch>}
      +hfix = Wk.wk.h_fix(x, sw, L, rs, fs, chs1, hs)
      +h307 = Wk.wk.imgok_im_ge(x, cells, Wk.wk.fix_imgok(x, sw, hfix))
      +hgo = WP.wp.hgo_ca(x, sw, L, rs, fs, chs, ce, e, ca, A.Ag{q, k, ax}, rest, hs)
      +eqn0 = {Wk.wk.chs_con_qn(x, sw, A.Ag{q, k, ax}, rest, ca, hgo) : {Hp.Qn(cells, ca) == Mc.Img.quan(q) : U32}}
      +hzq = {(%eqn0 : {U32.is_zero(_) == False{} : Bool}; hzF) : {U32.is_zero(Mc.Img.quan(q)) == False{} : Bool}}
      +hq = WP.wp.live_of(q, hzq)
      -HA = {Hp.V.held.at(x, sw, wx, 0n, ax) == True{} : Bool}
      -IN1 = {Hp.V.all.in(Hp.V.cells(U32.to_nat(next), cells, wx), x, sw, L) == True{} : Bool}
      -IN2 = {Hp.V.in(x, sw, L, wx) == True{} : Bool}
      -IN3 = {Lg.St.is_cell(sw, wx) == True{} : Bool}
      +hheld = WP.wp.p1(HA, IN1 & (IN2 & IN3), WP.wp.p2({K.Mem(L, ca) == True{} : Bool}, HA & (IN1 & (IN2 & IN3)),
        Wk.wk.chs_con_wx_info(x, sw, L, rs, fs, chs, ce, e, ca, q, k, ax, rest, hs)))
      +hicw = {WP.wp.p2(IN2, IN3, WP.wp.p2(IN1, IN2 & IN3, WP.wp.p2(HA, IN1 & (IN2 & IN3), WP.wp.p2({K.Mem(L, ca) == True{} : Bool}, HA & (IN1 & (IN2 & IN3)),
        Wk.wk.chs_con_wx_info(x, sw, L, rs, fs, chs, ce, e, ca, q, k, ax, rest, hs))))) : {Lg.St.is_cell(M0, wx) == True{} : Bool}}
      +hvis = K.bool.and_l(Hp.V.is(Hp.V.at(x, sw, wx, 0n), ax), Hp.V.rc(U32.to_nat(next), cells, wx, 0n), hheld)
      +eat = {Wk.wk.v_is_some(Hp.V.at(x, sw, wx, 0n), ax, hvis) : {Hp.V.tm(U32.to_nat(next), x, cells, wx, 0n) == Some{ax} : Maybe<&2, Bk.Term>}}
      +eax = Hp.view.nat(U32.to_nat(next), x, cells, wx, 0n, ax, eat, htg)
      +mU0 = Hp.Fd(2n, cells, wx)
      +hpx = {(%Equal.sym(Bk.Term, ax, Hp.V.nat(U32.to_nat(mU0)), eax) : {Wk.wk.pot_tm(_) == 2n : Nat}; wfn.pot_nat(U32.to_nat(mU0))) : {Wk.wk.pot_tm(ax) == 2n : Nat}}
      +gc = U32.to_nat(next)
      +er = {Wk.wk.v_is_some(Hp.V.at(x, M0, tc, 0n), Bk.Term.Prj{h}, hat) : {Hp.V.tm(gc, x, cells, tc, 0n) == Some{Bk.Term.Prj{h}} : Maybe<&2, Bk.Term>}}
      +hbd = {(%Equal.sym(Nat, Nat.add(gc, 0n), gc, N.add_zero(gc)) : N.Le(_, gc); N.le_refl(gc)) : N.Le(Nat.add(gc, 0n), gc)}
      +hw = Equal.cong(Bk.Term, A.AW, z => A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, z}, rest}), ax, Hp.V.nat(U32.to_nat(mU0)), eax)
      +RS1 = {[tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M0), ca), Hp.Qn(Lg.St.cells(M0), ca), b8, b9, b10, b11, b12, Hp.Fd(2n, cells, wx), b14, Hp.Tg(Lg.St.cells(M0), Hp.Fd(2n, Lg.St.cells(M0), ca)), 0] : List<&2, U32>}
      +RS2 = {[tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M0), ca), Hp.Qn(Lg.St.cells(M0), ca), b8, b9, b10, tc, b12, Hp.Fd(2n, cells, wx), b14, Hp.Tg(Lg.St.cells(M0), Hp.Fd(2n, Lg.St.cells(M0), ca)), 0] : List<&2, U32>}
      +RS3 = {[tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M0), ca), Hp.Qn(Lg.St.cells(M0), ca), b8, b9, b10, tc, b12, Hp.Fd(2n, cells, wx), 0, Hp.Tg(Lg.St.cells(M0), Hp.Fd(2n, Lg.St.cells(M0), ca)), 0] : List<&2, U32>}
      +RS4 = {[tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M0), ca), Hp.Qn(Lg.St.cells(M0), ca), b8, b9, b10, tc, b12, Hp.Fd(2n, cells, wx), 0, 1, 0] : List<&2, U32>}
      +ef6 = wfn.ef(M0, RS0, 2n, Mc.M.g(6n), wx, Wk.wk.wr_g(True{}, M0, RS0, 6n), hicw)
      +B = I.Cells.bytes(Hp.Cx.fi(x), N)
      -KI = {z => Lg.Tot.go(funcs, True{}, Mc.M.do([wfn.ifz()]), z, B, wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No) : Cr.Cir.State -> Type}
      t1 = wfn.w1(gc, R.Funcs(extra), x, Wk.wk.with_regs(M0, cregs), I.Cells.bytes(Hp.Cx.fi(x), N), tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), Hp.Fd(2n, Lg.St.cells(M0), ca), Hp.Qn(Lg.St.cells(M0), ca), b8, b9, b10, Hp.Cx.ds(x), e, q, k, rest, hq, h307, hfix, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), Pg.Term.size(Bk.Term.Prj{h}), b12, mU0, 0, Bk.Term.Prj{h}, tc, gc, himg, hat, hwin, er, N.le_refl(gc), hbd, N.le_refl(Pg.Term.size(Bk.Term.Prj{h})), hw)
      tw = Lg.tot.wk.go(funcs, True{}, Mc.M.while(wfn.c1(), wfn.b1()), Wk.wk.with_regs(M0, RS4), B, B, z => wfn.P1<x, Wk.wk.with_regs(M0, cregs), tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), Hp.Fd(2n, Lg.St.cells(M0), ca), Hp.Qn(Lg.St.cells(M0), ca), b8, b9, b10, Hp.Cx.ds(x), e, q, k, rest, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), Pg.Term.size(Bk.Term.Prj{h}), z>, KI, Lg.No, Lg.No,
        Wk.wk.nat_le_refl(B), y => pp => wfn.af(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M0, L, tc, ce, e, b8, b9, b10, b11, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, hfix, h307, hq, hpx, y, pp), k0 => y => hh => hh, t1)
      ts = Lg.tot.seq.go(funcs, True{}, Mc.M.while(wfn.c1(), wfn.b1()), Mc.M.do([wfn.ifz()]), Wk.wk.with_regs(M0, RS4), B, wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No, tw)
      t15 = WP.wp.set_seq_wr(funcs, True{}, 15n, Mc.M.c(1), Mc.M.do([Mc.M.while(wfn.c1(), wfn.b1()), wfn.ifz()]), M0, RS3, B, wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), 1, {==}, {==}, ts)
      t14 = WP.wp.set_seq_wr(funcs, True{}, 14n, Mc.M.c(0), Mc.M.do([Mc.M.set(15n, Mc.M.c(1)), Mc.M.while(wfn.c1(), wfn.b1()), wfn.ifz()]), M0, RS2, B, wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), 0, {==}, {==}, t15)
      t11 = WP.wp.set_seq_wr(funcs, True{}, 11n, Mc.M.g(0n), Mc.M.do([Mc.M.set(14n, Mc.M.c(0)), Mc.M.set(15n, Mc.M.c(1)), Mc.M.while(wfn.c1(), wfn.b1()), wfn.ifz()]),
        M0, RS1, B, wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), tc, Wk.wk.wr_g(True{}, M0, RS1, 0n), {==}, t14)
      t13 = WP.wp.set_seq_wr(funcs, True{}, 13n, Mc.M.f(2n, Mc.M.g(6n)), Mc.M.do([Mc.M.set(11n, Mc.M.g(0n)), Mc.M.set(14n, Mc.M.c(0)), Mc.M.set(15n, Mc.M.c(1)), Mc.M.while(wfn.c1(), wfn.b1()), wfn.ifz()]),
        M0, RS0, B, wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), mU0, ef6, {==}, t11)
      %wfn.prog_eq() : Lg.Tot.go(funcs, True{}, _, Wk.wk.with_regs(M0, RS0), B, wfn.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No)
      t13

