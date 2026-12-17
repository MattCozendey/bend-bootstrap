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

