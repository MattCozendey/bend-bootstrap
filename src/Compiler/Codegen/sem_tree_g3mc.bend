# compiler: the tree theorem, Mat branch on a cell: the Con and Word arms (helpers of sem_tree_g3m)
# =======================================================================================

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../need_big.bend as N
import ../Cir/impl.bend as Cr
import ../Machine/impl.bend as Mc
import ../Machine/shared.bend as K
import ../Machine/logic/spec.bend as Lg
import ../Machine/logic/impl.bend as LgP
import ../Machine/header/spec.bend as Hs
import ../Machine/canon/spec.bend as C
import ../Machine/canon/impl.bend as CP
import ../Machine/am/spec.bend as A
import ../Machine/heap/spec.bend as Hp
import ../Machine/image/spec.bend as I
import ../Machine/image/impl.bend as IP
import ../Machine/prims/spec.bend as Pr
import ../Machine/routines/spec.bend as R
import ./impl.bend as Cg
import ./spec.bend as CgS
import ./proof.bend as Prf
import ./sem_spec.bend as SS
import ./sem_tree.bend as ST
import ./sem_expr.bend as SE
import ./sem_expr_main.bend as SX
import ./sem_tree_main.bend as STM
import ./sem_bit_root.bend as SBR
import ./sem_tree_g2.bend as G2
import ./sem_tree_g3.bend as G3
import ./sem_tree_g5s.bend as SG
import ./sem_prims.bend as SP
import ../Machine/routines/copy.bend as CPY
import ../Machine/routines/out.bend as RO
import ../Machine/routines/unpack.bend as UP
import ../Machine/moves/ret.bend as Ret
import ./sem_vm.bend as VM
import ./sem_tree_g3p.bend as TG3P
import ./sem_tree_g3n.bend as G3N
import ./sem_unit_root.bend as UR
import ./sem_img_root.bend as SIR
import ../Cir/simulation_numbers.bend as Z

# =============================================================================
# 1. Small facts
# =============================================================================

def tg3mc.unsome(m: Maybe<&2, U32>) -> U32:
  match m:
    case Some{a}:
      a
    case None{}:
      0

def tg3mc.some_inj(+a: U32, +b: U32, +e: {Some{a} == Some{b} : Maybe<&2, U32>}) -> {a == b : U32}:
  Equal.cong(Maybe<&2, U32>, U32, z => tg3mc.unsome(z), Some{a}, Some{b}, e)

# a ghost quantity that is live: dead becomes Q1
def tg3mc.gq(q: Bk.Quan) -> Bk.Quan:
  match q:
    case Bk.Quan.Q0{}:
      Bk.Quan.Q1{}
    case Bk.Quan.Q1{}:
      Bk.Quan.Q1{}
    case Bk.Quan.Q2{}:
      Bk.Quan.Q2{}

def tg3mc.gq_live(q: Bk.Quan) -> {El.Quan.live(tg3mc.gq(q)) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

# a || b, with b implying c, gives a || c
def tg3mc.or_imp(a: Bool, b: Bool, +c: Bool, +hi: {Bool.or(Bool.not(b), c) == True{} : Bool}, +h: {a || b == True{} : Bool}) -> {a || c == True{} : Bool}:
  match a b:
    case True{} _:
      {==}
    case False{} True{}:
      hi
    case False{} False{}:
      K.bool.ff({False{} || c == True{} : Bool}, h)

# the tag test of a cell gave nonzero: the tag is tg
def tg3mc.tag_eq(+a: U32, +b: U32, +h: {U32.is_zero(Bool.to_u32(U32.is_eq(a, b))) == False{} : Bool}) -> {a == b : U32}:
  K.bool.case(U32.is_eq(a, b), {a == b : U32},
    +ht => UP.up.u32_eq_ok(a, b, ht),
    +hf => K.bool.tf({a == b : U32}, (%hf : {U32.is_zero(Bool.to_u32(_)) == False{} : Bool}; h)))

# =============================================================================
# 2. Fixed labels: names and ids
# =============================================================================

# a fixed label of the image: its id names it, and is its first index
def tg3mc.lab_nm(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +id: U32, +k0: List<&2, Word(8n)>,
  +hlab: {Hp.ImgOK.lab(g, x, m, id, k0) == True{} : Bool}, -G: Type,
  k: @+en: {Hp.V.name(Hp.Cx.ks(x), id) == Some{k0} : Maybe<&2, List<&2, Word(8n)>>} ->
    @+ei: {id == Mc.Img.id(Hp.Cx.ks(x), k0, 0) : U32} -> G) -> G:
  +c = Mc.I.lab(id)
  +ef2 = UP.up.u32_eq_ok(Hp.Fd(2n, m, c), id,
    K.bool.and_l(U32.is_eq(Hp.Fd(2n, m, c), id), Hp.ImgOK.at(g, x, m, c, Bk.Term.Lab{k0}), hlab))
  +hat = K.bool.and_r(U32.is_eq(Hp.Fd(2n, m, c), id), Hp.ImgOK.at(g, x, m, c, Bk.Term.Lab{k0}), hlab)
  +hvis = K.bool.and_r(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(Hp.V.tm(g, x, m, c, 0n), Bk.Term.Lab{k0}),
    K.bool.and_l(Hp.Fl(m, c, Mc.F.static()) && Hp.V.is(Hp.V.tm(g, x, m, c, 0n), Bk.Term.Lab{k0}),
      Hp.ImgOK.within(Hp.V.cells(g, m, c), x), hat))
  UP.up.pair_elim({Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)) == Some{k0} : Maybe<&2, List<&2, Word(8n)>>},
    {Hp.Fd(2n, m, c) == Mc.Img.id(Hp.Cx.ks(x), k0, 0) : U32}, G,
    UP.up.v_lab_name(g, x, m, c, k0, UP.up.v_is_some(Hp.V.tm(g, x, m, c, 0n), Bk.Term.Lab{k0}, hvis)),
    eln1 => eln2 =>
      k((%ef2 : {Hp.V.name(Hp.Cx.ks(x), _) == Some{k0} : Maybe<&2, List<&2, Word(8n)>>}; eln1),
        Equal.trans(U32, id, Hp.Fd(2n, m, c), Mc.Img.id(Hp.Cx.ks(x), k0, 0), Equal.sym(U32, Hp.Fd(2n, m, c), id, ef2), eln2)))

# the fixed labels of the image, on the stripped cells
def tg3mc.hfixed(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +mp: VM.MetaPrimOk(x, meta),
  +h: {SS.Fix(x, meta, nregs, st) == True{} : Bool}) ->
  {Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, VM.StripCells(Lg.St.cells(st))) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +f1 = SS.ImgOK(x, meta, m)
  +f2 = U32.is_eq(Hp.Cx.im(x), Lg.St.image(st))
  +f3 = U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st))
  +f4 = U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x))
  +f5 = U32.is_le(Hp.Cx.fi(x), Lg.St.next(st))
  +f6 = U32.is_le(Lg.St.next(st), 268435456)
  +f7 = Nat.is_le(nregs, Lg.St.nregs(st))
  +f8 = U32.is_zero(Lg.St.outn(st))
  +f9 = Hp.V.no_out(Lg.St.out(st))
  +f10 = U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
  +g9 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7 && f8 && f9, f10, h)
  +g8 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7 && f8, f9, g9)
  +g7 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7, f8, g8)
  +g6 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6, f7, g7)
  +g5 = K.bool.and_l(f1 && f2 && f3 && f4 && f5, f6, g6)
  +g4 = K.bool.and_l(f1 && f2 && f3 && f4, f5, g5)
  +g3 = K.bool.and_l(f1 && f2 && f3, f4, g4)
  +g2 = K.bool.and_l(f1 && f2, f3, g3)
  +g1 = K.bool.and_l(f1, f2, g2)
  +nim = U32.to_nat(Hp.Cx.im(x))
  +i1 = U32.is_le(307, Hp.Cx.im(x))
  +i2 = SS.ImgOK.fixed(nim, x, meta, m)
  +i3 = Hp.ImgOK.bytes(256n, 0, m)
  +i4 = Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table())
  +i5 = SS.ImgOK.bodies(Hp.Cx.ds(x), nim, x, meta, m, Mc.I.book())
  +j4 = K.bool.and_l(i1 && i2 && i3 && i4, i5, g1)
  +j3 = K.bool.and_l(i1 && i2 && i3, i4, j4)
  +j2 = K.bool.and_l(i1 && i2, i3, j3)
  VM.vm.img_fixed.to_strip(nim, x, meta, m, mp, K.bool.and_r(i1, i2, j2))

# =============================================================================
# 3. The arm of a label id is the arm of its name
# =============================================================================

def tg3mc.arms(m: Cg.Cg.Mats) -> List<&2, Cg.Cg.MatArm>:
  match m:
    case Cg.Cg.Mats{a, _}:
      a

def tg3mc.arms_cons(+i: U32, +h: Bk.Term, r: Cg.Cg.Mats) ->
  {tg3mc.arms(Cg.Cg.mats.cons(i, h, r)) == Con{Cg.Cg.MatArm{i, h}, tg3mc.arms(r)} : List<&2, Cg.Cg.MatArm>}:
  match r:
    case Cg.Cg.Mats{_, _}:
      {==}

def tg3mc.find(t: Bk.Term, +x: Hp.Cx, +ids: Mc.Img.Trie,
  +hids: {ids == Mc.Img.ids(Hp.Cx.ks(x), 0, Mc.Img.Trie.none{}) : Mc.Img.Trie},
  +i: U32, +name: List<&2, Word(8n)>,
  +en: {Hp.V.name(Hp.Cx.ks(x), i) == Some{name} : Maybe<&2, List<&2, Word(8n)>>},
  +ei: {i == Mc.Img.id(Hp.Cx.ks(x), name, 0) : U32},
  +hn: {STM.stm.NamesOk(Hp.Cx.ks(x), t) == True{} : Bool}, +b: Bk.Term,
  +hf: {Cg.Cg.find_arm(tg3mc.arms(Cg.Cg.collect_mats(t, ids)), i) == Some{b} : Maybe<&2, Bk.Term>}) ->
  {Cg.Cg.nat_find_mat(t, name) == Some{b} : Maybe<&2, Bk.Term>}:
  match t:
    case Bk.Term.Mat{+k, +h0, +m}:
      +ks = Hp.Cx.ks(x)
      +A = SE.LabOk(ks, k)
      +B = STM.stm.NamesOk(ks, h0)
      +Cn = STM.stm.NamesOk(ks, m)
      +hk = K.bool.and_l(A, B, K.bool.and_l(A && B, Cn, hn))
      +hm = K.bool.and_r(A && B, Cn, hn)
      +fk = Mc.Img.trie.find(ids, k)
      +eiff : {U32.is_eq(fk, i) == Sd.Name.is_eq(k, name) : Bool} =
        G2.tg2.name_eq_iff(ks, fk, i, k, name, G2.tg2.lab_name(x, ids, k, hk, hids), G2.tg2.lab_id(x, ids, k, hk, hids), en, ei)
      +rest = Cg.Cg.find_arm(tg3mc.arms(Cg.Cg.collect_mats(m, ids)), i)
      +hf1 : {Mc.Img.maybe_if(Bk.Term, U32.is_eq(fk, i), u => Some{h0}, u => rest) == Some{b} : Maybe<&2, Bk.Term>} =
        (%tg3mc.arms_cons(fk, h0, Cg.Cg.collect_mats(m, ids)) : {Cg.Cg.find_arm(_, i) == Some{b} : Maybe<&2, Bk.Term>}; hf)
      +hf2 : {Mc.Img.maybe_if(Bk.Term, Sd.Name.is_eq(k, name), u => Some{h0}, u => rest) == Some{b} : Maybe<&2, Bk.Term>} =
        (%eiff : {Mc.Img.maybe_if(Bk.Term, _, u => Some{h0}, u => rest) == Some{b} : Maybe<&2, Bk.Term>}; hf1)
      K.bool.case(Sd.Name.is_eq(k, name), {Cg.Cg.nat_find_mat(Bk.Term.Mat{k, h0, m}, name) == Some{b} : Maybe<&2, Bk.Term>},
        +ht =>
          +e1 : {Some{h0} == Some{b} : Maybe<&2, Bk.Term>} =
            (%ht : {Mc.Img.maybe_if(Bk.Term, _, u => Some{h0}, u => rest) == Some{b} : Maybe<&2, Bk.Term>}; hf2)
          (%Equal.sym(Bool, Sd.Name.is_eq(k, name), True{}, ht) :
            {Mc.Img.maybe_if(Bk.Term, _, u => Some{h0}, u => Cg.Cg.nat_find_mat(m, name)) == Some{b} : Maybe<&2, Bk.Term>}; e1),
        +hf3 =>
          +e1 : {rest == Some{b} : Maybe<&2, Bk.Term>} =
            (%hf3 : {Mc.Img.maybe_if(Bk.Term, _, u => Some{h0}, u => rest) == Some{b} : Maybe<&2, Bk.Term>}; hf2)
          (%Equal.sym(Bool, Sd.Name.is_eq(k, name), False{}, hf3) :
            {Mc.Img.maybe_if(Bk.Term, _, u => Some{h0}, u => Cg.Cg.nat_find_mat(m, name)) == Some{b} : Maybe<&2, Bk.Term>};
            tg3mc.find(m, x, ids, hids, i, name, en, ei, hm, b, e1)))
    case Bk.Term.Var{+z0}:
      G3N.tg3n.ns({Cg.Cg.nat_find_mat(Bk.Term.Var{z0}, name) == Some{b} : Maybe<&2, Bk.Term>}, b, hf)
    case Bk.Term.Ref{+z0}:
      G3N.tg3n.ns({Cg.Cg.nat_find_mat(Bk.Term.Ref{z0}, name) == Some{b} : Maybe<&2, Bk.Term>}, b, hf)
    case Bk.Term.Ann{+z0, +z1}:
      G3N.tg3n.ns({Cg.Cg.nat_find_mat(Bk.Term.Ann{z0, z1}, name) == Some{b} : Maybe<&2, Bk.Term>}, b, hf)
    case Bk.Term.Let{+z0, +z1, +z2}:
      G3N.tg3n.ns({Cg.Cg.nat_find_mat(Bk.Term.Let{z0, z1, z2}, name) == Some{b} : Maybe<&2, Bk.Term>}, b, hf)
    case Bk.Term.Typ{+z0}:
      G3N.tg3n.ns({Cg.Cg.nat_find_mat(Bk.Term.Typ{z0}, name) == Some{b} : Maybe<&2, Bk.Term>}, b, hf)
    case Bk.Term.Min{+z0, +z1}:
      G3N.tg3n.ns({Cg.Cg.nat_find_mat(Bk.Term.Min{z0, z1}, name) == Some{b} : Maybe<&2, Bk.Term>}, b, hf)
    case Bk.Term.All{+z0, +z1, +z2}:
      G3N.tg3n.ns({Cg.Cg.nat_find_mat(Bk.Term.All{z0, z1, z2}, name) == Some{b} : Maybe<&2, Bk.Term>}, b, hf)
    case Bk.Term.Lam{+z0, +z1}:
      G3N.tg3n.ns({Cg.Cg.nat_find_mat(Bk.Term.Lam{z0, z1}, name) == Some{b} : Maybe<&2, Bk.Term>}, b, hf)
    case Bk.Term.App{+z0, +z1, +z2}:
      G3N.tg3n.ns({Cg.Cg.nat_find_mat(Bk.Term.App{z0, z1, z2}, name) == Some{b} : Maybe<&2, Bk.Term>}, b, hf)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      G3N.tg3n.ns({Cg.Cg.nat_find_mat(Bk.Term.Sig{z0, z1, z2}, name) == Some{b} : Maybe<&2, Bk.Term>}, b, hf)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      G3N.tg3n.ns({Cg.Cg.nat_find_mat(Bk.Term.Tup{z0, z1, z2}, name) == Some{b} : Maybe<&2, Bk.Term>}, b, hf)
    case Bk.Term.Prj{+z0}:
      G3N.tg3n.ns({Cg.Cg.nat_find_mat(Bk.Term.Prj{z0}, name) == Some{b} : Maybe<&2, Bk.Term>}, b, hf)
    case Bk.Term.Enu{+z0}:
      G3N.tg3n.ns({Cg.Cg.nat_find_mat(Bk.Term.Enu{z0}, name) == Some{b} : Maybe<&2, Bk.Term>}, b, hf)
    case Bk.Term.Lab{+z0}:
      G3N.tg3n.ns({Cg.Cg.nat_find_mat(Bk.Term.Lab{z0}, name) == Some{b} : Maybe<&2, Bk.Term>}, b, hf)
    case Bk.Term.Efq{}:
      G3N.tg3n.ns({Cg.Cg.nat_find_mat(Bk.Term.Efq{}, name) == Some{b} : Maybe<&2, Bk.Term>}, b, hf)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      G3N.tg3n.ns({Cg.Cg.nat_find_mat(Bk.Term.Eql{z0, z1, z2}, name) == Some{b} : Maybe<&2, Bk.Term>}, b, hf)
    case Bk.Term.Rfl{}:
      G3N.tg3n.ns({Cg.Cg.nat_find_mat(Bk.Term.Rfl{}, name) == Some{b} : Maybe<&2, Bk.Term>}, b, hf)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      G3N.tg3n.ns({Cg.Cg.nat_find_mat(Bk.Term.Rwt{z0, z1, z2}, name) == Some{b} : Maybe<&2, Bk.Term>}, b, hf)

# =============================================================================
# 4. The kids of a held Con cell
# =============================================================================

# a held cell with a given tag has that tag's field mask
def tg3mc.tg_mask(+x: Hp.Cx, +meta: Mc.Img.Trie, st: Cr.Cir.State, +c: U32, +v: Bk.Term, +tg: U32,
  +mp: VM.MetaPrimOk(x, meta),
  +hh: {SS.V.held.at(x, meta, st, c, 0n, v) == True{} : Bool},
  +etg: {Hp.Tg(Lg.St.cells(st), c) == tg : U32}) -> {Hp.V.mask(Lg.St.cells(st), c) == Hs.Tbl.mask(tg) : U32}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +Sm = VM.StripCells(cells)
      +g = U32.to_nat(next)
      +h1 = K.bool.and_l(Hp.V.is(SS.V.tm(g, x, meta, cells, c, 0n), v), Hp.V.rc(g, cells, c, 0n), hh)
      +is0 = VM.vm.v_tm.to_strip_is(g, x, meta, cells, c, 0n, v, mp, h1)
      +e0 = UP.up.v_is_some(Hp.V.tm(g, x, Sm, c, 0n), v, is0)
      +etg0 : {Hp.Tg(Sm, c) == tg : U32} = Equal.trans(U32, Hp.Tg(Sm, c), Hp.Tg(cells, c), tg, VM.vm.strip_tg(cells, c), etg)
      +hck = Hp.view.chk(g, x, Sm, c, 0n, v, e0)
      +c1 = Bool.not(Hp.Fl(Sm, c, Mc.F.build()))
      +c2 = Hp.V.beq(Hp.Fl(Sm, c, Mc.F.data()), El.Term.is_data(v))
      +c3 = Bool.not(Hp.Fl(Sm, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), v, False{})
      +c4 = Bool.not(U32.is_eq(Hp.Tg(Sm, c), Mc.T.con())) || Hp.Fl(Sm, c, Mc.F.value())
      +c5 = Hp.V.q.ok(Hp.Qn(Sm, c), v)
      +c6 = Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(Sm, c)), Hp.Fd(2n, Sm, c), Hp.Fd(3n, Sm, c), 0n, v)
      +c7 = Hp.V.fv.ok(Sm, c)
      +c8 = Hp.V.st.ok(Sm, c)
      +hc1 = TG3P.tg3p.fst5(c1, c2, c3, c4, c5, TG3P.tg3p.fst4(c1 && c2 && c3 && c4 && c5, c6, c7, c8, hck))
      Equal.trans(U32, Hp.V.mask(cells, c), Hp.V.mask(Sm, c), Hs.Tbl.mask(tg),
        Equal.sym(U32, Hp.V.mask(Sm, c), Hp.V.mask(cells, c), VM.vm.strip_mask(cells, c)),
        Equal.trans(U32, Hp.V.mask(Sm, c), Hs.Tbl.mask(Hp.Tg(Sm, c)), Hs.Tbl.mask(tg), TG3P.tg3p.mask_nb(Sm, c, hc1),
          Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(Sm, c), tg, etg0)))

# a field k of a Con cell, read one level less deep, is held (on any state)
def tg3mc.ck(+f: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +k: Nat, +u: Bk.Term,
  +eg: {U32.to_nat(Lg.St.next(st)) == 1n+f : Nat},
  +ekid_f: {Hp.V.tm(f, x, Lg.St.cells(st), Hp.Fd(k, Lg.St.cells(st), c), 0n) == Some{u} : Maybe<&2, Bk.Term>},
  +hrc: {Hp.V.rc(1n+f, Lg.St.cells(st), c, 0n) == True{} : Bool},
  +hall: {Hp.V.all.in(Hp.V.cells(1n+f, Lg.St.cells(st), c), x, st, L) == True{} : Bool},
  +htgnz: {U32.is_zero(Hp.Tg(Lg.St.cells(st), c)) == False{} : Bool},
  +hbit_mk: {U32.is_zero(U32.and(Hp.V.mask(Lg.St.cells(st), c), Hp.V.bit(k))) == False{} : Bool},
  +ebind: {Hs.Tbl.bind(Hp.Tg(Lg.St.cells(st), c), k) == 0n : Nat}) ->
  {Hp.V.Held(x, st, L, Hp.Fd(k, Lg.St.cells(st), c), 0n, u) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(k, Lg.St.cells(st), c), 0n) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(k, Lg.St.cells(st), c)), x, st, L) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +kid = Hp.Fd(k, m, c)
  +ef1 = UP.up.cl_add_comm(f, 1n)
  +ekid_1 = {(%ef1 : {Hp.V.tm(_, x, m, kid, 0n) == Some{u} : Maybe<&2, Bk.Term>};
    Hp.view.more(f, 1n, x, m, kid, 0n, u, ekid_f)) : {Hp.V.tm(1n+f, x, m, kid, 0n) == Some{u} : Maybe<&2, Bk.Term>}}
  +hrc_f = {(%ebind : {Hp.V.rc(f, m, kid, _) == True{} : Bool}; UP.up.cl_kid_vrc.go(f, m, c, 0n, k, htgnz, hbit_mk, hrc)) :
    {Hp.V.rc(f, m, kid, 0n) == True{} : Bool}}
  +hrc_1 = {(%ef1 : {Hp.V.rc(_, m, kid, 0n) == True{} : Bool};
    Hp.view.rc_more(f, 1n, m, kid, 0n, hrc_f)) : {Hp.V.rc(1n+f, m, kid, 0n) == True{} : Bool}}
  +hcells_f = UP.up.cl_kid_vcells_in.go(f, x, st, L, c, k, hbit_mk, hall)
  +ecells_1 = {(%ef1 : {Hp.V.cells(_, m, kid) == Hp.V.cells(f, m, kid) : List<&2, U32>};
    UP.up.cl_vcells_more(f, 1n, x, m, kid, 0n, u, ekid_f)) : {Hp.V.cells(1n+f, m, kid) == Hp.V.cells(f, m, kid) : List<&2, U32>}}
  +hcells_1 = {(%Equal.sym(List<&2, U32>, Hp.V.cells(1n+f, m, kid), Hp.V.cells(f, m, kid), ecells_1) :
    {Hp.V.all.in(_, x, st, L) == True{} : Bool}; hcells_f) :
    {Hp.V.all.in(Hp.V.cells(1n+f, m, kid), x, st, L) == True{} : Bool}}
  +hkin = UP.up.cl_vcells_head_in(1n+f, x, st, L, kid, {==}, hcells_1)
  +his = UP.up.cl_v_is_of_some(Hp.V.tm(1n+f, x, m, kid, 0n), u, ekid_1)
  %Equal.sym(Nat, U32.to_nat(Lg.St.next(st)), 1n+f, eg) :
    {Hp.V.in(x, st, L, kid) && Hp.V.is(Hp.V.tm(_, x, m, kid, 0n), u) && Hp.V.rc(_, m, kid, 0n) &&
      Hp.V.all.in(Hp.V.cells(_, m, kid), x, st, L) == True{} : Bool}
  K.bool.and_i(Hp.V.in(x, st, L, kid) && Hp.V.is(Hp.V.tm(1n+f, x, m, kid, 0n), u) && Hp.V.rc(1n+f, m, kid, 0n),
    Hp.V.all.in(Hp.V.cells(1n+f, m, kid), x, st, L),
    K.bool.and_i(Hp.V.in(x, st, L, kid) && Hp.V.is(Hp.V.tm(1n+f, x, m, kid, 0n), u), Hp.V.rc(1n+f, m, kid, 0n),
      K.bool.and_i(Hp.V.in(x, st, L, kid), Hp.V.is(Hp.V.tm(1n+f, x, m, kid, 0n), u), hkin, his), hrc_1), hcells_1)

def tg3mc.con_kids.go(g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +regs: List<&2, U32>, +cells: Cr.Cir.Cells, +free: U32, +next: U32, +first: U32,
  +image: U32, +pages: U32, +limit: U32, +input: List<&2, Word(8n)>, +out: List<&2, Word(8n)>, +outn: U32,
  +L: List<&2, U32>, +c: U32, +v: Bk.Term,
  +rm: VM.RefMetaOk(x, meta, cells),
  +eg: {U32.to_nat(next) == g : Nat},
  +e0: {Hp.V.tm(g, x, VM.StripCells(cells), c, 0n) == Some{v} : Maybe<&2, Bk.Term>},
  +hrc0: {Hp.V.rc(g, VM.StripCells(cells), c, 0n) == True{} : Bool},
  +hall0: {Hp.V.all.in(Hp.V.cells(g, VM.StripCells(cells), c), x,
    Cr.Cir.State{regs, VM.StripCells(cells), free, next, first, image, pages, limit, input, out, outn}, L) == True{} : Bool},
  +etg: {Hp.Tg(cells, c) == Mc.T.con() : U32},
  +hmk: {Hp.V.mask(cells, c) == Hs.Tbl.mask(Mc.T.con()) : U32},
  -G: Type,
  k: @+h: Bk.Term -> @+tl: Bk.Term -> @+ev: {v == Hp.V.con(h, tl) : Bk.Term} ->
    @+vh: {El.Eval.vals(Hp.Cx.ds(x), h, False{}) == True{} : Bool} ->
    @+vt: {El.Eval.vals(Hp.Cx.ds(x), tl, False{}) == True{} : Bool} ->
    @+h2: {Hp.V.in(x, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, L, Hp.Fd(2n, cells, c)) &&
      SS.V.held.at(x, meta, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, Hp.Fd(2n, cells, c), 0n, h) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(next), cells, Hp.Fd(2n, cells, c)), x, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, L) == True{} : Bool} ->
    @+h3: {Hp.V.in(x, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, L, Hp.Fd(3n, cells, c)) &&
      SS.V.held.at(x, meta, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, Hp.Fd(3n, cells, c), 0n, tl) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(next), cells, Hp.Fd(3n, cells, c)), x, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, L) == True{} : Bool} -> G
) -> G:
  match g:
    case 0n:
      Empty.absurd(G, (%e0 : K.maybe.T(Bk.Term, _); Unit{}))
    case 1n++f:
      +S0 : Cr.Cir.State = Cr.Cir.State{regs, VM.StripCells(cells), free, next, first, image, pages, limit, input, out, outn}
      +Sm = VM.StripCells(cells)
      +etg0 : {Hp.Tg(Sm, c) == Mc.T.con() : U32} = Equal.trans(U32, Hp.Tg(Sm, c), Hp.Tg(cells, c), Mc.T.con(), VM.vm.strip_tg(cells, c), etg)
      +hmk0 : {Hp.V.mask(Sm, c) == Hs.Tbl.mask(Mc.T.con()) : U32} =
        Equal.trans(U32, Hp.V.mask(Sm, c), Hp.V.mask(cells, c), Hs.Tbl.mask(Mc.T.con()), VM.vm.strip_mask(cells, c), hmk)
      +hb2 : {U32.is_zero(U32.and(Hp.V.mask(Sm, c), Hp.V.bit(2n))) == False{} : Bool} =
        (%Equal.sym(U32, Hp.V.mask(Sm, c), Hs.Tbl.mask(Mc.T.con()), hmk0) : {U32.is_zero(U32.and(_, Hp.V.bit(2n))) == False{} : Bool}; {==})
      +hb3 : {U32.is_zero(U32.and(Hp.V.mask(Sm, c), Hp.V.bit(3n))) == False{} : Bool} =
        (%Equal.sym(U32, Hp.V.mask(Sm, c), Hs.Tbl.mask(Mc.T.con()), hmk0) : {U32.is_zero(U32.and(_, Hp.V.bit(3n))) == False{} : Bool}; {==})
      +htgnz : {U32.is_zero(Hp.Tg(Sm, c)) == False{} : Bool} =
        (%Equal.sym(U32, Hp.Tg(Sm, c), Mc.T.con(), etg0) : {U32.is_zero(_) == False{} : Bool}; {==})
      +eb2 : {Hs.Tbl.bind(Hp.Tg(Sm, c), 2n) == 0n : Nat} =
        (%Equal.sym(U32, Hp.Tg(Sm, c), Mc.T.con(), etg0) : {Hs.Tbl.bind(_, 2n) == 0n : Nat}; {==})
      +eb3 : {Hs.Tbl.bind(Hp.Tg(Sm, c), 3n) == 0n : Nat} =
        (%Equal.sym(U32, Hp.Tg(Sm, c), Mc.T.con(), etg0) : {Hs.Tbl.bind(_, 3n) == 0n : Nat}; {==})
      +hck = Hp.view.chk(1n+f, x, Sm, c, 0n, v, e0)
      +hval = UP.up.chk_con_val(x, Sm, c, 0n, v, hck, etg0)
      +hvv = UP.up.chk_val(x, Sm, c, 0n, v, hck, hval)
      +hnr : {U32.is_eq(Hp.Tg(cells, c), Mc.T.ref()) == False{} : Bool} =
        (%Equal.sym(U32, Hp.Tg(cells, c), Mc.T.con(), etg) : {U32.is_eq(_, Mc.T.ref()) == False{} : Bool}; {==})
      +hnf : {U32.is_eq(Hp.Tg(cells, c), Mc.K.free()) == False{} : Bool} =
        (%Equal.sym(U32, Hp.Tg(cells, c), Mc.T.con(), etg) : {U32.is_eq(_, Mc.K.free()) == False{} : Bool}; {==})
      +g = U32.to_nat(next)
      UP.up.cl_view_con_elim(f, x, Sm, c, 0n, v, Hp.view.con(f, x, Sm, c, 0n, v, e0, etg0), G,
        +h => +tl => +et => +eh => +etl =>
          +r2 = tg3mc.ck(f, x, S0, L, c, 2n, h, eg, eh, hrc0, hall0, htgnz, hb2, eb2)
          +r3 = tg3mc.ck(f, x, S0, L, c, 3n, tl, eg, etl, hrc0, hall0, htgnz, hb3, eb3)
          +r2b : {Hp.V.Held(x, S0, L, Hp.Fd(2n, cells, c), 0n, h) && Hp.V.rc(g, Sm, Hp.Fd(2n, cells, c), 0n) &&
            Hp.V.all.in(Hp.V.cells(g, Sm, Hp.Fd(2n, cells, c)), x, S0, L) == True{} : Bool} = (%VM.vm.strip_fd2(cells, c) : {Hp.V.Held(x, S0, L, _, 0n, h) && Hp.V.rc(g, Sm, _, 0n) &&
            Hp.V.all.in(Hp.V.cells(g, Sm, _), x, S0, L) == True{} : Bool}; r2)
          +r3b : {Hp.V.Held(x, S0, L, Hp.Fd(3n, cells, c), 0n, tl) && Hp.V.rc(g, Sm, Hp.Fd(3n, cells, c), 0n) &&
            Hp.V.all.in(Hp.V.cells(g, Sm, Hp.Fd(3n, cells, c)), x, S0, L) == True{} : Bool} = (%VM.vm.strip_fd3_non_ref(cells, c, hnr, hnf) : {Hp.V.Held(x, S0, L, _, 0n, tl) && Hp.V.rc(g, Sm, _, 0n) &&
            Hp.V.all.in(Hp.V.cells(g, Sm, _), x, S0, L) == True{} : Bool}; r3)
          +hvc : {El.Eval.vals(Hp.Cx.ds(x), Hp.V.con(h, tl), False{}) == True{} : Bool} =
            (%et : {El.Eval.vals(Hp.Cx.ds(x), _, False{}) == True{} : Bool}; hvv)
          UP.up.pair_elim({El.Eval.vals(Hp.Cx.ds(x), h, False{}) == True{} : Bool}, {El.Eval.vals(Hp.Cx.ds(x), tl, False{}) == True{} : Bool}, G,
            UP.up.con_vals_inv(Hp.Cx.ds(x), h, tl, hvc),
            vh => vt => k(h, tl, et, vh, vt,
              TG3P.tg3p.kid_back(x, meta, regs, cells, free, next, first, image, pages, limit, input, out, outn, L, Hp.Fd(2n, cells, c), h, rm, r2b),
              TG3P.tg3p.kid_back(x, meta, regs, cells, free, next, first, image, pages, limit, input, out, outn, L, Hp.Fd(3n, cells, c), tl, rm, r3b))))

def tg3mc.con_kids(+x: Hp.Cx, +meta: Mc.Img.Trie, st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +v: Bk.Term,
  +mp: VM.MetaPrimOk(x, meta), +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hh: {SS.V.held.at(x, meta, st, c, 0n, v) == True{} : Bool},
  +hall: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool},
  +etg: {Hp.Tg(Lg.St.cells(st), c) == Mc.T.con() : U32},
  +hmk: {Hp.V.mask(Lg.St.cells(st), c) == Hs.Tbl.mask(Mc.T.con()) : U32},
  -G: Type,
  k: @+h: Bk.Term -> @+tl: Bk.Term -> @+ev: {v == Hp.V.con(h, tl) : Bk.Term} ->
    @+vh: {El.Eval.vals(Hp.Cx.ds(x), h, False{}) == True{} : Bool} ->
    @+vt: {El.Eval.vals(Hp.Cx.ds(x), tl, False{}) == True{} : Bool} ->
    @+h2: {Hp.V.in(x, st, L, Hp.Fd(2n, Lg.St.cells(st), c)) &&
      SS.V.held.at(x, meta, st, Hp.Fd(2n, Lg.St.cells(st), c), 0n, h) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c)), x, st, L) == True{} : Bool} ->
    @+h3: {Hp.V.in(x, st, L, Hp.Fd(3n, Lg.St.cells(st), c)) &&
      SS.V.held.at(x, meta, st, Hp.Fd(3n, Lg.St.cells(st), c), 0n, tl) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)), x, st, L) == True{} : Bool} -> G
) -> G:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +S : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
      +S0 : Cr.Cir.State = Cr.Cir.State{regs, VM.StripCells(cells), free, next, first, image, pages, limit, input, out, outn}
      +Sm = VM.StripCells(cells)
      +g = U32.to_nat(next)
      +h1 = K.bool.and_l(Hp.V.is(SS.V.tm(g, x, meta, cells, c, 0n), v), Hp.V.rc(g, cells, c, 0n), hh)
      +h1r = K.bool.and_r(Hp.V.is(SS.V.tm(g, x, meta, cells, c, 0n), v), Hp.V.rc(g, cells, c, 0n), hh)
      +is0 = VM.vm.v_tm.to_strip_is(g, x, meta, cells, c, 0n, v, mp, h1)
      +e0 = UP.up.v_is_some(Hp.V.tm(g, x, Sm, c, 0n), v, is0)
      +hrc0 : {Hp.V.rc(g, Sm, c, 0n) == True{} : Bool} =
        Equal.trans(Bool, Hp.V.rc(g, Sm, c, 0n), Hp.V.rc(g, cells, c, 0n), True{}, VM.vm.strip_v_rc(g, cells, c, 0n), h1r)
      +hall1 : {Hp.V.all.in(Hp.V.cells(g, cells, c), x, S0, L) == True{} : Bool} =
        Equal.trans(Bool, Hp.V.all.in(Hp.V.cells(g, cells, c), x, S0, L), Hp.V.all.in(Hp.V.cells(g, cells, c), x, S, L), True{},
          VM.vm.strip_v_all_in(Hp.V.cells(g, cells, c), x, regs, S, L), hall)
      +hall0 : {Hp.V.all.in(Hp.V.cells(g, Sm, c), x, S0, L) == True{} : Bool} =
        (%Equal.sym(List<&2, U32>, Hp.V.cells(g, Sm, c), Hp.V.cells(g, cells, c), VM.vm.strip_v_cells(g, cells, c)) :
          {Hp.V.all.in(_, x, S0, L) == True{} : Bool}; hall1)
      tg3mc.con_kids.go(g, x, meta, regs, cells, free, next, first, image, pages, limit, input, out, outn, L, c, v, rm, {==}, e0, hrc0, hall0, etg, hmk, G, k)

# =============================================================================
# 5. The child's walk and head facts: Prj{Mat} on a Con cell goes to the Con arm
# =============================================================================

def tg3mc.F(+h: Bk.Term, +tl: Bk.Term) -> Bk.Term:
  Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}

def tg3mc.con_hw.q0(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +es: List<&2, SS.EnvItem>, +ss2: List<&2, STM.STM.Sc>, +next_p: Nat, +p_args: List<&2, El.Arg>,
  +mk: List<&2, Word(8n)>, +mh: Bk.Term, +mm: Bk.Term, +bcon: Bk.Term, +r: Nat, +a1: Nat, +a2: Nat,
  +v: Bk.Term, +h: Bk.Term, +tl: Bk.Term,
  +ev: {v == Hp.V.con(h, tl) : Bk.Term},
  +hf: {Cg.Cg.nat_find_mat(Bk.Term.Mat{mk, mh, mm}, Pg.Program.name.con()) == Some{bcon} : Maybe<&2, Bk.Term>},
  +sb: G3N.tg3n.Sub<bcon, Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}>,
  +hpo: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) == True{} : Bool},
  +hhd: {(El.Quan.live(Bk.Quan.Q0{}) && STM.stm.AllLive(ss2)) || SG.tg5.Ef(Bk.Term.Mat{mk, mh, mm}, 2n+List.length(&2, STM.STM.Sc, ss2)) == True{} : Bool},
  hw1: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, Bk.Quan.Q0{}, v}, ss2}, next_p, p_args, sbody,
    SE.se.ctx.self_k(ctx)),
  -G: Type,
  k: @+hhdC: {(El.Quan.live(tg3mc.gq(Bk.Quan.Q0{})) && STM.stm.AllLive(ss2)) || SG.tg5.Ef(bcon, 1n+List.length(&2, STM.STM.Sc, ss2)) == True{} : Bool} ->
    STM.stm.W2(Hp.Cx.ds(x), bcon, es, Con{STM.STM.Sc{Cg.Cg.Scrut.con_pair{a1, a2}, tg3mc.gq(Bk.Quan.Q0{}), tg3mc.F(h, tl)}, ss2}, next_p, p_args, sbody,
      SE.se.ctx.self_k(ctx)) -> G) -> G:
  match fx:
    case STM.STM.Fx{+fn, +fT, +fo, +hdef, _, _, _}:
      match hw1:
        case Inl{pr}:
          (h1, _) = pr
          match h1:
            case Inl{w}:
                  +ds = Hp.Cx.ds(x)
                  +sk = SE.se.ctx.self_k(ctx)
                  +C = SS.CallTerm(sk, p_args)
                  +E = SS.EnvItems.terms(es)
                  +R = List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))
                  +M : Bk.Term = Bk.Term.Mat{mk, mh, mm}
                  +hb = El.Term.subst(M, E, 0n)
                  +n = List.length(&2, STM.STM.Sc, ss2)
                  +ps = SS.ArgsDrop(next_p, p_args)
                  +Fh = tg3mc.F(h, tl)
                  +LC : Bk.Term = Bk.Term.Lab{Pg.Program.name.con()}
                  +hE : {Bool.or(Bool.not(SG.tg5.Ef(M, 2n+n)), SG.tg5.Ef(bcon, 1n+n)) == True{} : Bool} =
                    G3N.tg3n.find_p(M, Pg.Program.name.con(), bcon, hf, True{}, 1n+n, ps)
                  +hlvs : {Bool.or(Bool.not(SS.LiveVarsOk(es, Bk.Term.Prj{M}, 0n)), SS.LiveVarsOk(es, bcon, 0n)) == True{} : Bool} =
                    G3N.tg3n.lv_sub(es, bcon, Bk.Term.Prj{M}, 0n, sb)
                  +hefc = G3N.tg3n.mp(SG.tg5.Ef(M, 2n+n), SG.tg5.Ef(bcon, 1n+n), hE, hhd)
                  +hhdC = K.bool.or_r(STM.stm.AllLive(ss2), SG.tg5.Ef(bcon, 1n+n), hefc)
                  wa : STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), None{}) =
                    (%ev : STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), El.Eval.walk(Bk.Term.Prj{M}, E, Con{El.Arg{Bk.Quan.Q0{}, _}, R})); w)
                  k(hhdC, Inr{(TG3P.tg3p.stk_none(ds, sk, fn, fT, sbody, fo, Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args, hdef, hpo, wa), hefc)})
            case Inr{fw}:
              (+kk, e) = fw
              +ds = Hp.Cx.ds(x)
              +sk = SE.se.ctx.self_k(ctx)
              +C = SS.CallTerm(sk, p_args)
              +E = SS.EnvItems.terms(es)
              +R = List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))
              +M : Bk.Term = Bk.Term.Mat{mk, mh, mm}
              +hb = El.Term.subst(M, E, 0n)
              +n = List.length(&2, STM.STM.Sc, ss2)
              +ps = SS.ArgsDrop(next_p, p_args)
              +Fh = tg3mc.F(h, tl)
              +LC : Bk.Term = Bk.Term.Lab{Pg.Program.name.con()}
              +hE : {Bool.or(Bool.not(SG.tg5.Ef(M, 2n+n)), SG.tg5.Ef(bcon, 1n+n)) == True{} : Bool} =
                G3N.tg3n.find_p(M, Pg.Program.name.con(), bcon, hf, True{}, 1n+n, ps)
              +hlvs : {Bool.or(Bool.not(SS.LiveVarsOk(es, Bk.Term.Prj{M}, 0n)), SS.LiveVarsOk(es, bcon, 0n)) == True{} : Bool} =
                G3N.tg3n.lv_sub(es, bcon, Bk.Term.Prj{M}, 0n, sb)
              +hefc = G3N.tg3n.mp(SG.tg5.Ef(M, 2n+n), SG.tg5.Ef(bcon, 1n+n), hE, hhd)
              +hhdC = K.bool.or_r(STM.stm.AllLive(ss2), SG.tg5.Ef(bcon, 1n+n), hefc)
              +e1 : {El.Eval.steps(1n+kk, ds, C) == Some{El.Term.spine(R, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Prj{hb}, Bk.Term.Tup{Bk.Quan.Q1{}, LC, Fh}})} : Maybe<Bk.Term>} =
                (%ev : {El.Eval.steps(1n+kk, ds, C) == Some{El.Term.spine(R, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Prj{hb}, _})} : Maybe<Bk.Term>}; e)
              k(hhdC, Inr{(SE.se.eval_stuck.of_steps0(ds, C, El.Term.spine(R, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Prj{hb}, Bk.Term.Tup{Bk.Quan.Q1{}, LC, Fh}}),
                (1n+kk, e1), TG3P.tg3p.q0_stuck(ds, R, hb, Bk.Quan.Q1{}, LC, Fh)), hefc)})
        case Inr{p}:
          (stk, ef) = p
          +ds = Hp.Cx.ds(x)
          +sk = SE.se.ctx.self_k(ctx)
          +C = SS.CallTerm(sk, p_args)
          +E = SS.EnvItems.terms(es)
          +R = List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))
          +M : Bk.Term = Bk.Term.Mat{mk, mh, mm}
          +hb = El.Term.subst(M, E, 0n)
          +n = List.length(&2, STM.STM.Sc, ss2)
          +ps = SS.ArgsDrop(next_p, p_args)
          +Fh = tg3mc.F(h, tl)
          +LC : Bk.Term = Bk.Term.Lab{Pg.Program.name.con()}
          +hE : {Bool.or(Bool.not(SG.tg5.Ef(M, 2n+n)), SG.tg5.Ef(bcon, 1n+n)) == True{} : Bool} =
            G3N.tg3n.find_p(M, Pg.Program.name.con(), bcon, hf, True{}, 1n+n, ps)
          +hlvs : {Bool.or(Bool.not(SS.LiveVarsOk(es, Bk.Term.Prj{M}, 0n)), SS.LiveVarsOk(es, bcon, 0n)) == True{} : Bool} =
            G3N.tg3n.lv_sub(es, bcon, Bk.Term.Prj{M}, 0n, sb)
          +hefc = G3N.tg3n.mp(SG.tg5.Ef(M, 2n+n), SG.tg5.Ef(bcon, 1n+n), hE, hhd)
          +hhdC = K.bool.or_r(STM.stm.AllLive(ss2), SG.tg5.Ef(bcon, 1n+n), hefc)
          k(hhdC, Inr{(stk, G3N.tg3n.mp(SG.tg5.Ef(M, 2n+n), SG.tg5.Ef(bcon, 1n+n), hE, ef))})

def tg3mc.con_hw.q1(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +es: List<&2, SS.EnvItem>, +ss2: List<&2, STM.STM.Sc>, +next_p: Nat, +p_args: List<&2, El.Arg>,
  +mk: List<&2, Word(8n)>, +mh: Bk.Term, +mm: Bk.Term, +bcon: Bk.Term, +r: Nat, +a1: Nat, +a2: Nat,
  +v: Bk.Term, +h: Bk.Term, +tl: Bk.Term,
  +ev: {v == Hp.V.con(h, tl) : Bk.Term},
  +hf: {Cg.Cg.nat_find_mat(Bk.Term.Mat{mk, mh, mm}, Pg.Program.name.con()) == Some{bcon} : Maybe<&2, Bk.Term>},
  +sb: G3N.tg3n.Sub<bcon, Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}>,
  +hpo: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) == True{} : Bool},
  +hhd: {(El.Quan.live(Bk.Quan.Q1{}) && STM.stm.AllLive(ss2)) || SG.tg5.Ef(Bk.Term.Mat{mk, mh, mm}, 2n+List.length(&2, STM.STM.Sc, ss2)) == True{} : Bool},
  hw1: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, Bk.Quan.Q1{}, v}, ss2}, next_p, p_args, sbody,
    SE.se.ctx.self_k(ctx)),
  -G: Type,
  k: @+hhdC: {(El.Quan.live(tg3mc.gq(Bk.Quan.Q1{})) && STM.stm.AllLive(ss2)) || SG.tg5.Ef(bcon, 1n+List.length(&2, STM.STM.Sc, ss2)) == True{} : Bool} ->
    STM.stm.W2(Hp.Cx.ds(x), bcon, es, Con{STM.STM.Sc{Cg.Cg.Scrut.con_pair{a1, a2}, tg3mc.gq(Bk.Quan.Q1{}), tg3mc.F(h, tl)}, ss2}, next_p, p_args, sbody,
      SE.se.ctx.self_k(ctx)) -> G) -> G:
  match hw1:
    case Inl{pr}:
      (h1, hl0) = pr
      match h1:
        case Inl{w}:
          +ds = Hp.Cx.ds(x)
          +sk = SE.se.ctx.self_k(ctx)
          +C = SS.CallTerm(sk, p_args)
          +E = SS.EnvItems.terms(es)
          +R = List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))
          +M : Bk.Term = Bk.Term.Mat{mk, mh, mm}
          +hb = El.Term.subst(M, E, 0n)
          +n = List.length(&2, STM.STM.Sc, ss2)
          +ps = SS.ArgsDrop(next_p, p_args)
          +Fh = tg3mc.F(h, tl)
          +LC : Bk.Term = Bk.Term.Lab{Pg.Program.name.con()}
          +hE : {Bool.or(Bool.not(SG.tg5.Ef(M, 2n+n)), SG.tg5.Ef(bcon, 1n+n)) == True{} : Bool} =
            G3N.tg3n.find_p(M, Pg.Program.name.con(), bcon, hf, True{}, 1n+n, ps)
          +hlvs : {Bool.or(Bool.not(SS.LiveVarsOk(es, Bk.Term.Prj{M}, 0n)), SS.LiveVarsOk(es, bcon, 0n)) == True{} : Bool} =
            G3N.tg3n.lv_sub(es, bcon, Bk.Term.Prj{M}, 0n, sb)
          +hhdC = tg3mc.or_imp(STM.stm.AllLive(ss2), SG.tg5.Ef(M, 2n+n), SG.tg5.Ef(bcon, 1n+n), hE, hhd)
          +LP = SS.LiveVarsOk(es, Bk.Term.Prj{M}, 0n)
          +V0 = El.Eval.vals(ds, v, False{})
          +V2 = STM.stm.ScVals(ds, ss2)
          +hl1 : {LP && (V0 && V2) == True{} : Bool} = hl0
          +lvC : {SS.LiveVarsOk(es, bcon, 0n) && V2 == True{} : Bool} =
            K.bool.and_i(SS.LiveVarsOk(es, bcon, 0n), V2, G3N.tg3n.mp(LP, SS.LiveVarsOk(es, bcon, 0n), hlvs, K.bool.and_l(LP, V0 && V2, hl1)),
              K.bool.and_r(V0, V2, K.bool.and_r(LP, V0 && V2, hl1)))
          +ys : List<&2, El.Arg> = Con{El.Arg{Bk.Quan.Q1{}, Fh}, R}
          wv : STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), El.Eval.walk(M, E, Con{El.Arg{Bk.Quan.Q1{}, LC}, ys})) =
            (%ev : STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), El.Eval.walk(Bk.Term.Prj{M}, E, Con{El.Arg{Bk.Quan.Q1{}, _}, R})); w)
          +ew = G3N.tg3n.find_walk(M, Pg.Program.name.con(), bcon, E, Bk.Quan.Q1{}, ys, {==}, hf)
          k(hhdC, Inl{(Inl{(%ew : STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), _); wv)}, lvC)})
        case Inr{fw}:
          +ds = Hp.Cx.ds(x)
          +sk = SE.se.ctx.self_k(ctx)
          +C = SS.CallTerm(sk, p_args)
          +E = SS.EnvItems.terms(es)
          +R = List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))
          +M : Bk.Term = Bk.Term.Mat{mk, mh, mm}
          +hb = El.Term.subst(M, E, 0n)
          +n = List.length(&2, STM.STM.Sc, ss2)
          +ps = SS.ArgsDrop(next_p, p_args)
          +Fh = tg3mc.F(h, tl)
          +LC : Bk.Term = Bk.Term.Lab{Pg.Program.name.con()}
          +hE : {Bool.or(Bool.not(SG.tg5.Ef(M, 2n+n)), SG.tg5.Ef(bcon, 1n+n)) == True{} : Bool} =
            G3N.tg3n.find_p(M, Pg.Program.name.con(), bcon, hf, True{}, 1n+n, ps)
          +hlvs : {Bool.or(Bool.not(SS.LiveVarsOk(es, Bk.Term.Prj{M}, 0n)), SS.LiveVarsOk(es, bcon, 0n)) == True{} : Bool} =
            G3N.tg3n.lv_sub(es, bcon, Bk.Term.Prj{M}, 0n, sb)
          +hhdC = tg3mc.or_imp(STM.stm.AllLive(ss2), SG.tg5.Ef(M, 2n+n), SG.tg5.Ef(bcon, 1n+n), hE, hhd)
          +LP = SS.LiveVarsOk(es, Bk.Term.Prj{M}, 0n)
          +V0 = El.Eval.vals(ds, v, False{})
          +V2 = STM.stm.ScVals(ds, ss2)
          +hl1 : {LP && (V0 && V2) == True{} : Bool} = hl0
          +lvC : {SS.LiveVarsOk(es, bcon, 0n) && V2 == True{} : Bool} =
            K.bool.and_i(SS.LiveVarsOk(es, bcon, 0n), V2, G3N.tg3n.mp(LP, SS.LiveVarsOk(es, bcon, 0n), hlvs, K.bool.and_l(LP, V0 && V2, hl1)),
              K.bool.and_r(V0, V2, K.bool.and_r(LP, V0 && V2, hl1)))
          +hvv : {El.Eval.vals(ds, Bk.Term.Tup{Bk.Quan.Q1{}, LC, Fh}, False{}) == True{} : Bool} =
            (%ev : {El.Eval.vals(ds, _, False{}) == True{} : Bool}; K.bool.and_l(V0, V2, K.bool.and_r(LP, V0 && V2, hl1)))
          fwv : Pr.Steps(ds, C, El.Term.spine(Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, LC, Fh}}, R}, Bk.Term.Prj{hb})) =
            (%ev : Pr.Steps(ds, C, El.Term.spine(Con{El.Arg{Bk.Quan.Q1{}, _}, R}, Bk.Term.Prj{hb})); fw)
          f2 = G3N.tg3n.prj_s(ds, C, hb, Bk.Quan.Q1{}, LC, Fh, R, {==}, hvv, fwv)
          k(hhdC, Inl{(Inr{G3N.tg3n.find_s(M, Pg.Program.name.con(), bcon, E, Bk.Quan.Q1{}, Con{El.Arg{Bk.Quan.Q1{}, Fh}, R}, {==}, hf, ds, C, f2)}, lvC)})
    case Inr{p}:
      (stk, ef) = p
      +ds = Hp.Cx.ds(x)
      +sk = SE.se.ctx.self_k(ctx)
      +C = SS.CallTerm(sk, p_args)
      +E = SS.EnvItems.terms(es)
      +R = List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))
      +M : Bk.Term = Bk.Term.Mat{mk, mh, mm}
      +hb = El.Term.subst(M, E, 0n)
      +n = List.length(&2, STM.STM.Sc, ss2)
      +ps = SS.ArgsDrop(next_p, p_args)
      +Fh = tg3mc.F(h, tl)
      +LC : Bk.Term = Bk.Term.Lab{Pg.Program.name.con()}
      +hE : {Bool.or(Bool.not(SG.tg5.Ef(M, 2n+n)), SG.tg5.Ef(bcon, 1n+n)) == True{} : Bool} =
        G3N.tg3n.find_p(M, Pg.Program.name.con(), bcon, hf, True{}, 1n+n, ps)
      +hlvs : {Bool.or(Bool.not(SS.LiveVarsOk(es, Bk.Term.Prj{M}, 0n)), SS.LiveVarsOk(es, bcon, 0n)) == True{} : Bool} =
        G3N.tg3n.lv_sub(es, bcon, Bk.Term.Prj{M}, 0n, sb)
      +hhdC = tg3mc.or_imp(STM.stm.AllLive(ss2), SG.tg5.Ef(M, 2n+n), SG.tg5.Ef(bcon, 1n+n), hE, hhd)
      k(hhdC, Inr{(stk, G3N.tg3n.mp(SG.tg5.Ef(M, 2n+n), SG.tg5.Ef(bcon, 1n+n), hE, ef))})

def tg3mc.con_hw.q2(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +es: List<&2, SS.EnvItem>, +ss2: List<&2, STM.STM.Sc>, +next_p: Nat, +p_args: List<&2, El.Arg>,
  +mk: List<&2, Word(8n)>, +mh: Bk.Term, +mm: Bk.Term, +bcon: Bk.Term, +r: Nat, +a1: Nat, +a2: Nat,
  +v: Bk.Term, +h: Bk.Term, +tl: Bk.Term,
  +ev: {v == Hp.V.con(h, tl) : Bk.Term},
  +hf: {Cg.Cg.nat_find_mat(Bk.Term.Mat{mk, mh, mm}, Pg.Program.name.con()) == Some{bcon} : Maybe<&2, Bk.Term>},
  +sb: G3N.tg3n.Sub<bcon, Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}>,
  +hpo: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) == True{} : Bool},
  +hhd: {(El.Quan.live(Bk.Quan.Q2{}) && STM.stm.AllLive(ss2)) || SG.tg5.Ef(Bk.Term.Mat{mk, mh, mm}, 2n+List.length(&2, STM.STM.Sc, ss2)) == True{} : Bool},
  hw1: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, Bk.Quan.Q2{}, v}, ss2}, next_p, p_args, sbody,
    SE.se.ctx.self_k(ctx)),
  -G: Type,
  k: @+hhdC: {(El.Quan.live(tg3mc.gq(Bk.Quan.Q2{})) && STM.stm.AllLive(ss2)) || SG.tg5.Ef(bcon, 1n+List.length(&2, STM.STM.Sc, ss2)) == True{} : Bool} ->
    STM.stm.W2(Hp.Cx.ds(x), bcon, es, Con{STM.STM.Sc{Cg.Cg.Scrut.con_pair{a1, a2}, tg3mc.gq(Bk.Quan.Q2{}), tg3mc.F(h, tl)}, ss2}, next_p, p_args, sbody,
      SE.se.ctx.self_k(ctx)) -> G) -> G:
  match hw1:
    case Inl{pr}:
      (h1, hl0) = pr
      match h1:
        case Inl{w}:
          +ds = Hp.Cx.ds(x)
          +sk = SE.se.ctx.self_k(ctx)
          +C = SS.CallTerm(sk, p_args)
          +E = SS.EnvItems.terms(es)
          +R = List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))
          +M : Bk.Term = Bk.Term.Mat{mk, mh, mm}
          +hb = El.Term.subst(M, E, 0n)
          +n = List.length(&2, STM.STM.Sc, ss2)
          +ps = SS.ArgsDrop(next_p, p_args)
          +Fh = tg3mc.F(h, tl)
          +LC : Bk.Term = Bk.Term.Lab{Pg.Program.name.con()}
          +hE : {Bool.or(Bool.not(SG.tg5.Ef(M, 2n+n)), SG.tg5.Ef(bcon, 1n+n)) == True{} : Bool} =
            G3N.tg3n.find_p(M, Pg.Program.name.con(), bcon, hf, True{}, 1n+n, ps)
          +hlvs : {Bool.or(Bool.not(SS.LiveVarsOk(es, Bk.Term.Prj{M}, 0n)), SS.LiveVarsOk(es, bcon, 0n)) == True{} : Bool} =
            G3N.tg3n.lv_sub(es, bcon, Bk.Term.Prj{M}, 0n, sb)
          +hhdC = tg3mc.or_imp(STM.stm.AllLive(ss2), SG.tg5.Ef(M, 2n+n), SG.tg5.Ef(bcon, 1n+n), hE, hhd)
          +LP = SS.LiveVarsOk(es, Bk.Term.Prj{M}, 0n)
          +V0 = El.Eval.vals(ds, v, False{})
          +V2 = STM.stm.ScVals(ds, ss2)
          +hl1 : {LP && (V0 && V2) == True{} : Bool} = hl0
          +lvC : {SS.LiveVarsOk(es, bcon, 0n) && V2 == True{} : Bool} =
            K.bool.and_i(SS.LiveVarsOk(es, bcon, 0n), V2, G3N.tg3n.mp(LP, SS.LiveVarsOk(es, bcon, 0n), hlvs, K.bool.and_l(LP, V0 && V2, hl1)),
              K.bool.and_r(V0, V2, K.bool.and_r(LP, V0 && V2, hl1)))
          +ys : List<&2, El.Arg> = Con{El.Arg{Bk.Quan.Q2{}, Fh}, R}
          wv : STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), El.Eval.walk(M, E, Con{El.Arg{Bk.Quan.Q2{}, LC}, ys})) =
            (%ev : STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), El.Eval.walk(Bk.Term.Prj{M}, E, Con{El.Arg{Bk.Quan.Q2{}, _}, R})); w)
          +ew = G3N.tg3n.find_walk(M, Pg.Program.name.con(), bcon, E, Bk.Quan.Q2{}, ys, {==}, hf)
          k(hhdC, Inl{(Inl{(%ew : STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), _); wv)}, lvC)})
        case Inr{fw}:
          +ds = Hp.Cx.ds(x)
          +sk = SE.se.ctx.self_k(ctx)
          +C = SS.CallTerm(sk, p_args)
          +E = SS.EnvItems.terms(es)
          +R = List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))
          +M : Bk.Term = Bk.Term.Mat{mk, mh, mm}
          +hb = El.Term.subst(M, E, 0n)
          +n = List.length(&2, STM.STM.Sc, ss2)
          +ps = SS.ArgsDrop(next_p, p_args)
          +Fh = tg3mc.F(h, tl)
          +LC : Bk.Term = Bk.Term.Lab{Pg.Program.name.con()}
          +hE : {Bool.or(Bool.not(SG.tg5.Ef(M, 2n+n)), SG.tg5.Ef(bcon, 1n+n)) == True{} : Bool} =
            G3N.tg3n.find_p(M, Pg.Program.name.con(), bcon, hf, True{}, 1n+n, ps)
          +hlvs : {Bool.or(Bool.not(SS.LiveVarsOk(es, Bk.Term.Prj{M}, 0n)), SS.LiveVarsOk(es, bcon, 0n)) == True{} : Bool} =
            G3N.tg3n.lv_sub(es, bcon, Bk.Term.Prj{M}, 0n, sb)
          +hhdC = tg3mc.or_imp(STM.stm.AllLive(ss2), SG.tg5.Ef(M, 2n+n), SG.tg5.Ef(bcon, 1n+n), hE, hhd)
          +LP = SS.LiveVarsOk(es, Bk.Term.Prj{M}, 0n)
          +V0 = El.Eval.vals(ds, v, False{})
          +V2 = STM.stm.ScVals(ds, ss2)
          +hl1 : {LP && (V0 && V2) == True{} : Bool} = hl0
          +lvC : {SS.LiveVarsOk(es, bcon, 0n) && V2 == True{} : Bool} =
            K.bool.and_i(SS.LiveVarsOk(es, bcon, 0n), V2, G3N.tg3n.mp(LP, SS.LiveVarsOk(es, bcon, 0n), hlvs, K.bool.and_l(LP, V0 && V2, hl1)),
              K.bool.and_r(V0, V2, K.bool.and_r(LP, V0 && V2, hl1)))
          +hvv : {El.Eval.vals(ds, Bk.Term.Tup{Bk.Quan.Q1{}, LC, Fh}, False{}) == True{} : Bool} =
            (%ev : {El.Eval.vals(ds, _, False{}) == True{} : Bool}; K.bool.and_l(V0, V2, K.bool.and_r(LP, V0 && V2, hl1)))
          fwv : Pr.Steps(ds, C, El.Term.spine(Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Tup{Bk.Quan.Q1{}, LC, Fh}}, R}, Bk.Term.Prj{hb})) =
            (%ev : Pr.Steps(ds, C, El.Term.spine(Con{El.Arg{Bk.Quan.Q2{}, _}, R}, Bk.Term.Prj{hb})); fw)
          f2 = G3N.tg3n.prj_s(ds, C, hb, Bk.Quan.Q2{}, LC, Fh, R, {==}, hvv, fwv)
          k(hhdC, Inl{(Inr{G3N.tg3n.find_s(M, Pg.Program.name.con(), bcon, E, Bk.Quan.Q2{}, Con{El.Arg{Bk.Quan.Q2{}, Fh}, R}, {==}, hf, ds, C, f2)}, lvC)})
    case Inr{p}:
      (stk, ef) = p
      +ds = Hp.Cx.ds(x)
      +sk = SE.se.ctx.self_k(ctx)
      +C = SS.CallTerm(sk, p_args)
      +E = SS.EnvItems.terms(es)
      +R = List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))
      +M : Bk.Term = Bk.Term.Mat{mk, mh, mm}
      +hb = El.Term.subst(M, E, 0n)
      +n = List.length(&2, STM.STM.Sc, ss2)
      +ps = SS.ArgsDrop(next_p, p_args)
      +Fh = tg3mc.F(h, tl)
      +LC : Bk.Term = Bk.Term.Lab{Pg.Program.name.con()}
      +hE : {Bool.or(Bool.not(SG.tg5.Ef(M, 2n+n)), SG.tg5.Ef(bcon, 1n+n)) == True{} : Bool} =
        G3N.tg3n.find_p(M, Pg.Program.name.con(), bcon, hf, True{}, 1n+n, ps)
      +hlvs : {Bool.or(Bool.not(SS.LiveVarsOk(es, Bk.Term.Prj{M}, 0n)), SS.LiveVarsOk(es, bcon, 0n)) == True{} : Bool} =
        G3N.tg3n.lv_sub(es, bcon, Bk.Term.Prj{M}, 0n, sb)
      +hhdC = tg3mc.or_imp(STM.stm.AllLive(ss2), SG.tg5.Ef(M, 2n+n), SG.tg5.Ef(bcon, 1n+n), hE, hhd)
      k(hhdC, Inr{(stk, G3N.tg3n.mp(SG.tg5.Ef(M, 2n+n), SG.tg5.Ef(bcon, 1n+n), hE, ef))})

def tg3mc.con_hw(q2: Bk.Quan, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +es: List<&2, SS.EnvItem>, +ss2: List<&2, STM.STM.Sc>, +next_p: Nat, +p_args: List<&2, El.Arg>,
  +mk: List<&2, Word(8n)>, +mh: Bk.Term, +mm: Bk.Term, +bcon: Bk.Term, +r: Nat, +a1: Nat, +a2: Nat,
  +v: Bk.Term, +h: Bk.Term, +tl: Bk.Term,
  +ev: {v == Hp.V.con(h, tl) : Bk.Term},
  +hf: {Cg.Cg.nat_find_mat(Bk.Term.Mat{mk, mh, mm}, Pg.Program.name.con()) == Some{bcon} : Maybe<&2, Bk.Term>},
  +sb: G3N.tg3n.Sub<bcon, Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}>,
  +hpo: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) == True{} : Bool},
  +hhd: {(El.Quan.live(q2) && STM.stm.AllLive(ss2)) || SG.tg5.Ef(Bk.Term.Mat{mk, mh, mm}, 2n+List.length(&2, STM.STM.Sc, ss2)) == True{} : Bool},
  hw1: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}, next_p, p_args, sbody,
    SE.se.ctx.self_k(ctx)),
  -G: Type,
  k: @+hhdC: {(El.Quan.live(tg3mc.gq(q2)) && STM.stm.AllLive(ss2)) || SG.tg5.Ef(bcon, 1n+List.length(&2, STM.STM.Sc, ss2)) == True{} : Bool} ->
    STM.stm.W2(Hp.Cx.ds(x), bcon, es, Con{STM.STM.Sc{Cg.Cg.Scrut.con_pair{a1, a2}, tg3mc.gq(q2), tg3mc.F(h, tl)}, ss2}, next_p, p_args, sbody,
      SE.se.ctx.self_k(ctx)) -> G) -> G:
  match q2:
    case Bk.Quan.Q0{}:
      tg3mc.con_hw.q0(x, meta, extra, ctx, sbody, fx, es, ss2, next_p, p_args, mk, mh, mm, bcon, r, a1, a2, v, h, tl, ev, hf, sb, hpo, hhd, hw1, G, k)
    case Bk.Quan.Q1{}:
      tg3mc.con_hw.q1(x, meta, extra, ctx, sbody, fx, es, ss2, next_p, p_args, mk, mh, mm, bcon, r, a1, a2, v, h, tl, ev, hf, sb, hpo, hhd, hw1, G, k)
    case Bk.Quan.Q2{}:
      tg3mc.con_hw.q2(x, meta, extra, ctx, sbody, fx, es, ss2, next_p, p_args, mk, mh, mm, bcon, r, a1, a2, v, h, tl, ev, hf, sb, hpo, hhd, hw1, G, k)

# =============================================================================
# 6. The con path
# =============================================================================

def tg3mc.tag_c(+r: Nat, +tg: U32) -> Cr.Cir.Expr:
  Mc.M.eq(Mc.M.tag(Mc.M.g(r)), Mc.M.c(tg))

def tg3mc.con_s(+r: Nat, +nr: Nat, +sc: Cr.Cir.Stmt) -> Cr.Cir.Stmt:
  Mc.M.do([Mc.M.set(nr, Mc.M.f(2n, Mc.M.g(r))), Mc.M.set(1n+nr, Mc.M.f(3n, Mc.M.g(r))), sc])

# tg3m.CSOk, restated here (sem_tree_g3m imports this file)
def tg3mc.CSOk(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +t: Bk.Term, +c: Cr.Cir.Expr, +b: Bool, +s: Cr.Cir.Stmt, +mr: Nat, +ul: Bool
) -> Type:
  @+st:Cr.Cir.State -> @+L:List<&2, U32> -> @+es:List<&2, SS.EnvItem> -> @+ss:List<&2, STM.STM.Sc> ->
  @+os:List<&2, SS.OwnItem> -> @+p_args:List<&2, El.Arg> -> @+rs_caller:List<&2, Hp.Rt> -> @+sp:U32 ->
  @+fs:List<&2, A.AF> -> @+bd:SS.Bound -> @+loop_in:Bool ->
  {SS.EnvItems.regs(es) == env : List<&2, Nat>} ->
  {STM.stm.scs(ss) == scruts : List<&2, Cg.Cg.Scrut>} ->
  {SS.OwnItems.regs(os) == owned : List<&2, Nat>} ->
  {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, t) == True{} : Bool} ->
  {Bool.pick(Bool, False{}, STM.stm.BindOk(t, ss), STM.stm.HeadOk(t, ss)) || SG.tg5.Ef(t, List.length(&2, STM.STM.Sc, ss)) == True{} : Bool} ->
  STM.stm.W2(Hp.Cx.ds(x), t, es, ss, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)) ->
  SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta) ->
  SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd) ->
  SS.FRoom(x, rs_caller, fs, bd) ->
  SS.ERoom(L, t, bd) ->
  @+v:U32 -> {Cr.Cir.eval.in(True{}, c, st) == Some{v} : Maybe<&2, U32>} -> {U32.is_zero(v) == b : Bool} ->
  SS.Exec(x, bd, R.Funcs(extra), s, st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2))

# the scrutinee and root conjuncts of Pre
def tg3mc.pre_ss(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat, +next_p: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +t: Bk.Term,
  +hp: {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, t) == True{} : Bool}) ->
  {STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss) == True{} : Bool}:
  +ar = Cg.Cg.ctx.arity(ctx)
  +p1 = SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd)
  +p2 = STM.stm.ScsOk(x, meta, ar, nr, st, L, ss)
  +p3 = Nat.is_le(next_p, ar)
  +p4 = (SS.LiveVarsOk(es, t, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss)) || SG.tg5.Ef(t, List.length(&2, STM.STM.Sc, ss))
  +p5 = STM.stm.NamesOk(Hp.Cx.ks(x), t)
  +p6 = SG.tg5.Sg(t, List.length(&2, STM.STM.Sc, ss), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(ar, next_p)
  +p7 = STM.stm.ScRt(ss, st, SX.sx.Roots(st, os, p_args, rs_caller))
  +g6 = K.bool.and_l(p1 && p2 && p3 && p4 && p5 && p6, p7, hp)
  +g5 = K.bool.and_l(p1 && p2 && p3 && p4 && p5, p6, g6)
  +g4 = K.bool.and_l(p1 && p2 && p3 && p4, p5, g5)
  +g3 = K.bool.and_l(p1 && p2 && p3, p4, g4)
  +g2 = K.bool.and_l(p1 && p2, p3, g3)
  K.bool.and_r(p1, p2, g2)

def tg3mc.pre_rt(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat, +next_p: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +t: Bk.Term,
  +hp: {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, t) == True{} : Bool}) ->
  {STM.stm.ScRt(ss, st, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool}:
  +ar = Cg.Cg.ctx.arity(ctx)
  +p1 = SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd)
  +p2 = STM.stm.ScsOk(x, meta, ar, nr, st, L, ss)
  +p3 = Nat.is_le(next_p, ar)
  +p4 = (SS.LiveVarsOk(es, t, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss)) || SG.tg5.Ef(t, List.length(&2, STM.STM.Sc, ss))
  +p5 = STM.stm.NamesOk(Hp.Cx.ks(x), t)
  +p6 = SG.tg5.Sg(t, List.length(&2, STM.STM.Sc, ss), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(ar, next_p)
  +p7 = STM.stm.ScRt(ss, st, SX.sx.Roots(st, os, p_args, rs_caller))
  K.bool.and_r(p1 && p2 && p3 && p4 && p5 && p6, p7, hp)

# the (head, tail) scrutinee from its two held kids
def tg3mc.pair_ok(+x: Hp.Cx, +meta: Mc.Img.Trie, +k: Nat, +nr: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +n1: Nat, +n2: Nat, +q1: Bk.Quan, +q2: Bk.Quan, +h: Bk.Term, +tl: Bk.Term, +Q: Bk.Quan,
  +hQ: {El.Quan.live(Q) == True{} : Bool},
  +s1: {STM.stm.ScOk(x, meta, k, nr, st, L, Cg.Cg.Scrut.cell{n1}, q1, h) == True{} : Bool},
  +s2: {STM.stm.ScOk(x, meta, k, nr, st, L, Cg.Cg.Scrut.cell{n2}, q2, tl) == True{} : Bool},
  +vh: {El.Eval.vals(Hp.Cx.ds(x), h, False{}) == True{} : Bool},
  +vt: {El.Eval.vals(Hp.Cx.ds(x), tl, False{}) == True{} : Bool}) ->
  {STM.stm.ScOk(x, meta, k, nr, st, L, Cg.Cg.Scrut.con_pair{n1, n2}, Q, tg3mc.F(h, tl)) == True{} : Bool}:
  +ds = Hp.Cx.ds(x)
  +g = U32.to_nat(Lg.St.next(st))
  +m = Lg.St.cells(st)
  +c1 = Lg.St.reg(st, n1)
  +c2 = Lg.St.reg(st, n2)
  +A1 = SS.EnvRegValid(k, nr, n1)
  +B1 = Hp.V.in(x, st, L, c1)
  +C1 = SS.V.held.at(x, meta, st, c1, 0n, h)
  +D1 = Hp.V.all.in(Hp.V.cells(g, m, c1), x, st, L)
  +A2 = SS.EnvRegValid(k, nr, n2)
  +B2 = Hp.V.in(x, st, L, c2)
  +C2 = SS.V.held.at(x, meta, st, c2, 0n, tl)
  +D2 = Hp.V.all.in(Hp.V.cells(g, m, c2), x, st, L)
  +t1 = K.bool.and_l(A1 && B1 && C1, D1, s1)
  +d1 = K.bool.and_r(A1 && B1 && C1, D1, s1)
  +u1 = K.bool.and_l(A1 && B1, C1, t1)
  +hc1 = K.bool.and_r(A1 && B1, C1, t1)
  +a1 = K.bool.and_l(A1, B1, u1)
  +b1 = K.bool.and_r(A1, B1, u1)
  +t2 = K.bool.and_l(A2 && B2 && C2, D2, s2)
  +d2 = K.bool.and_r(A2 && B2 && C2, D2, s2)
  +u2 = K.bool.and_l(A2 && B2, C2, t2)
  +hc2 = K.bool.and_r(A2 && B2, C2, t2)
  +a2 = K.bool.and_l(A2, B2, u2)
  +b2 = K.bool.and_r(A2, B2, u2)
  +eh = UP.up.v_is_some(SS.V.at(x, meta, st, c1, 0n), h, K.bool.and_l(Hp.V.is(SS.V.at(x, meta, st, c1, 0n), h), Hp.V.rc(g, m, c1, 0n), hc1))
  +r1 = K.bool.and_r(Hp.V.is(SS.V.at(x, meta, st, c1, 0n), h), Hp.V.rc(g, m, c1, 0n), hc1)
  +et = UP.up.v_is_some(SS.V.at(x, meta, st, c2, 0n), tl, K.bool.and_l(Hp.V.is(SS.V.at(x, meta, st, c2, 0n), tl), Hp.V.rc(g, m, c2, 0n), hc2))
  +r2 = K.bool.and_r(Hp.V.is(SS.V.at(x, meta, st, c2, 0n), tl), Hp.V.rc(g, m, c2, 0n), hc2)
  +FT = tg3mc.F(h, tl)
  +cp0 : {SS.ScrutValOk.con_pair(Some{h}, Some{tl}, ds, st, c1, c2, FT) == True{} : Bool} =
    K.bool.and_i(Hp.V.rc(g, m, c1, 0n) && Hp.V.rc(g, m, c2, 0n) && El.Eval.vals(ds, h, False{}) && El.Eval.vals(ds, tl, False{}),
      C.Term.is_eq(FT, FT),
      K.bool.and_i(Hp.V.rc(g, m, c1, 0n) && Hp.V.rc(g, m, c2, 0n) && El.Eval.vals(ds, h, False{}), El.Eval.vals(ds, tl, False{}),
        K.bool.and_i(Hp.V.rc(g, m, c1, 0n) && Hp.V.rc(g, m, c2, 0n), El.Eval.vals(ds, h, False{}),
          K.bool.and_i(Hp.V.rc(g, m, c1, 0n), Hp.V.rc(g, m, c2, 0n), r1, r2), vh), vt),
      C.term.is_eq_refl(FT))
  +cp1 : {SS.ScrutValOk.con_pair(SS.V.at(x, meta, st, c1, 0n), Some{tl}, ds, st, c1, c2, FT) == True{} : Bool} =
    (%Equal.sym(Maybe<&2, Bk.Term>, SS.V.at(x, meta, st, c1, 0n), Some{h}, eh) : {SS.ScrutValOk.con_pair(_, Some{tl}, ds, st, c1, c2, FT) == True{} : Bool}; cp0)
  +cp2 : {SS.ScrutValOk.con_pair(SS.V.at(x, meta, st, c1, 0n), SS.V.at(x, meta, st, c2, 0n), ds, st, c1, c2, FT) == True{} : Bool} =
    (%Equal.sym(Maybe<&2, Bk.Term>, SS.V.at(x, meta, st, c2, 0n), Some{tl}, et) : {SS.ScrutValOk.con_pair(SS.V.at(x, meta, st, c1, 0n), _, ds, st, c1, c2, FT) == True{} : Bool}; cp1)
  +CP2 = SS.ScrutValOk.con_pair(SS.V.at(x, meta, st, c1, 0n), SS.V.at(x, meta, st, c2, 0n), ds, st, c1, c2, FT)
  K.bool.and_i(SS.ScrutValOk(x, meta, k, nr, st, L, Cg.Cg.Scrut.con_pair{n1, n2}, FT), El.Quan.live(Q),
    K.bool.and_i(A1 && A2 && B1 && B2 && D1 && D2, CP2,
      K.bool.and_i(A1 && A2 && B1 && B2 && D1, D2,
        K.bool.and_i(A1 && A2 && B1 && B2, D1,
          K.bool.and_i(A1 && A2 && B1, B2,
            K.bool.and_i(A1 && A2, B1, K.bool.and_i(A1, A2, a1, a2), b1), b2), d1), d2), cp2),
    hQ)

# the two kid registers set, the Con arm runs on (head, tail)
def tg3mc.con.kids2(st: Cr.Cir.State,
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat, +mk: List<&2, Word(8n)>, +mh: Bk.Term, +mm: Bk.Term, +bcon: Bk.Term,
  +sb: G3N.tg3n.Sub<bcon, Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}>,
  +hfind: {Cg.Cg.nat_find_mat(Bk.Term.Mat{mk, mh, mm}, Pg.Program.name.con()) == Some{bcon} : Maybe<&2, Bk.Term>},
  +sc: Cr.Cir.Stmt, +mrc: Nat, +ulc: Bool,
  hc: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.con_pair{nr, 1n+nr}, scruts}, owned, next_p, 2n+nr,
    bcon, sc, mrc, ulc, False{}),
  +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +q2: Bk.Quan, +v: Bk.Term, +ss2: List<&2, STM.STM.Sc>,
  +escr2: {STM.stm.scs(ss2) == scruts : List<&2, Cg.Cg.Scrut>},
  +hpre1: {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrc, 2n+nr), next_p, loop_in, st, L, es,
    Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}) == True{} : Bool},
  +h: Bk.Term, +tl: Bk.Term,
  +hhdC: {(El.Quan.live(tg3mc.gq(q2)) && STM.stm.AllLive(ss2)) || SG.tg5.Ef(bcon, 1n+List.length(&2, STM.STM.Sc, ss2)) == True{} : Bool},
  hwC: STM.stm.W2(Hp.Cx.ds(x), bcon, es, Con{STM.STM.Sc{Cg.Cg.Scrut.con_pair{nr, 1n+nr}, tg3mc.gq(q2), tg3mc.F(h, tl)}, ss2}, next_p, p_args, sbody,
    SE.se.ctx.self_k(ctx)),
  hER: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, bd),
  +c: U32,
  +hreg: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>},
  +hic: {Lg.St.is_cell(st, c) == True{} : Bool},
  +hrlt: {Nat.is_lt(r, nr) == True{} : Bool},
  +hn: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +hmr: {Nat.is_le(Cg.Cg.nat_max(mrc, 2n+nr), nregs) == True{} : Bool},
  +har: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) == True{} : Bool},
  +hpo: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) == True{} : Bool},
  +hos: {SS.OwnedOk(Cg.Cg.ctx.arity(ctx), nr, os) == True{} : Bool},
  +hR: {STM.stm.RtInB(SX.sx.Roots(st, os, p_args, rs_caller), st, c) == True{} : Bool},
  +hrc: {Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, 0n) == True{} : Bool},
  +hmk: {Hp.V.mask(Lg.St.cells(st), c) == Hs.Tbl.mask(Mc.T.con()) : U32},
  +vh: {El.Eval.vals(Hp.Cx.ds(x), h, False{}) == True{} : Bool},
  +vt: {El.Eval.vals(Hp.Cx.ds(x), tl, False{}) == True{} : Bool},
  +h2: {Hp.V.in(x, st, L, Hp.Fd(2n, Lg.St.cells(st), c)) &&
      SS.V.held.at(x, meta, st, Hp.Fd(2n, Lg.St.cells(st), c), 0n, h) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c)), x, st, L) == True{} : Bool},
  +h3: {Hp.V.in(x, st, L, Hp.Fd(3n, Lg.St.cells(st), c)) &&
      SS.V.held.at(x, meta, st, Hp.Fd(3n, Lg.St.cells(st), c), 0n, tl) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)), x, st, L) == True{} : Bool},
  +hlv: {(SS.LiveVarsOk(es, Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2})) ||
    SG.tg5.Ef(Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2})) == True{} : Bool},
  +hnm: {STM.stm.NamesOk(Hp.Cx.ks(x), Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}) == True{} : Bool},
  +hsg: {SG.tg5.Sg(Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}), SS.ArgsDrop(next_p, p_args)) ||
    Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p) == True{} : Bool}
) -> SS.Exec(x, bd, R.Funcs(extra),
    Mc.M.do([Mc.M.set(nr, Mc.M.f(2n, Mc.M.g(r))), Mc.M.set(1n+nr, Mc.M.f(3n, Mc.M.g(r))), sc]), st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulc, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      match sb:
        case G3N.tg3n.Sub{_, hsn, +hz}:
          +S : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
          +ar = Cg.Cg.ctx.arity(ctx)
          +sk = SE.se.ctx.self_k(ctx)
          +qm = SE.se.ctx.qmask(ctx)
          +ds = Hp.Cx.ds(x)
          +ks = Hp.Cx.ks(x)
          +funcs = R.Funcs(extra)
          +M : Bk.Term = Bk.Term.Mat{mk, mh, mm}
          +t : Bk.Term = Bk.Term.Prj{M}
          Q : Cr.Cir.State -> Type = st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, ulc, loop_in, S, p_args, rs_caller, sp, fs, bd, st2)
          +mr = Cg.Cg.nat_max(mrc, 2n+nr)
          +c2 = Hp.Fd(2n, cells, c)
          +c3 = Hp.Fd(3n, cells, c)
          +S1 = Lg.St.set(S, nr, c2)
          +S2 = Lg.St.set(S1, 1n+nr, c3)
          +sc0 : STM.STM.Sc = STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}
          +ss0 : List<&2, STM.STM.Sc> = Con{sc0, ss2}
          +qC = tg3mc.gq(q2)
          +FT = tg3mc.F(h, tl)
          +ssC : List<&2, STM.STM.Sc> = Con{STM.STM.Sc{Cg.Cg.Scrut.con_pair{nr, 1n+nr}, qC, FT}, ss2}
          +hnr2 = SE.se.nat_max_le_r(mrc, 2n+nr, nregs, hmr)
          +hmrc = SE.se.nat_max_le_l(mrc, 2n+nr, nregs, hmr)
          +h01 : {Nat.is_le(1n+nr, 2n+nr) == True{} : Bool} = SE.se.nat_le_succ_r(1n+nr, 1n+nr, SE.se.nat_le_refl(1n+nr))
          +hk1lt : {Nat.is_lt(nr, nregs) == True{} : Bool} = SE.se.nat_lt_of_succ_le(nr, nregs, SE.se.nat_le_trans(1n+nr, 2n+nr, nregs, h01, hnr2))
          +hk2lt : {Nat.is_lt(1n+nr, nregs) == True{} : Bool} = SE.se.nat_lt_of_succ_le(1n+nr, nregs, hnr2)
          +hltS : {Nat.is_lt(nr, Lg.St.nregs(S)) == True{} : Bool} = SE.se.nat_lt_via(nr, nregs, Lg.St.nregs(S), hk1lt, hn)
          +eN1 = SE.se.tr.st_set_nregs(S, nr, c2)
          +hltS1 : {Nat.is_lt(1n+nr, Lg.St.nregs(S1)) == True{} : Bool} =
            (%Equal.sym(Nat, Lg.St.nregs(S1), Lg.St.nregs(S), eN1) : {Nat.is_lt(1n+nr, _) == True{} : Bool};
              SE.se.nat_lt_via(1n+nr, nregs, Lg.St.nregs(S), hk2lt, hn))
          +ev2 = UP.up.eval_field(True{}, 2n, Mc.M.g(r), S, c, hreg, hic)
          +hne_r : {Nat.is_eq(nr, r) == False{} : Bool} = SE.se.nat_ne_gt(nr, r, hrlt)
          +hreg1 : {Lg.Reg(S1, r) == Some{c} : Maybe<&2, U32>} =
            Equal.trans(Maybe<&2, U32>, Lg.Reg(S1, r), Lg.Reg(S, r), Some{c}, UP.up.reg_set_ne(S, nr, c2, r, hltS, hne_r), hreg)
          +hic1 : {Lg.St.is_cell(S1, c) == True{} : Bool} = hic
          +ev3 = UP.up.eval_field(True{}, 3n, Mc.M.g(r), S1, c, hreg1, hic1)
          +hne_s : {Nat.is_eq(1n+nr, nr) == False{} : Bool} = SE.se.nat_ne_gt(1n+nr, nr, SX.sx.nat.lt_succ(nr))
          +hcA : {Lg.St.reg(S2, nr) == c2 : U32} = Equal.trans(U32, Lg.St.reg(S2, nr), Lg.St.reg(S1, nr), c2,
            SE.se.tr.st_set_reg_miss(S1, 1n+nr, nr, c3, hne_s), SE.se.tr.st_set_reg_hit(S, nr, c2, hltS))
          +hcB : {Lg.St.reg(S2, 1n+nr) == c3 : U32} = SE.se.tr.st_set_reg_hit(S1, 1n+nr, c3, hltS1)
          +F0 = Cg.Cg.r.first(ar)
          +ltA : {Nat.is_lt(nr, 2n+nr) == True{} : Bool} = SE.se.nat_lt_of_succ_le(nr, 2n+nr, h01)
          +herv1 : {SS.EnvRegValid(ar, 2n+nr, nr) == True{} : Bool} =
            K.bool.or_r(Nat.is_lt(nr, ar), Nat.is_le(F0, nr) && Nat.is_lt(nr, 2n+nr), K.bool.and_i(Nat.is_le(F0, nr), Nat.is_lt(nr, 2n+nr), har, ltA))
          +herv2 : {SS.EnvRegValid(ar, 2n+nr, 1n+nr) == True{} : Bool} =
            K.bool.or_r(Nat.is_lt(1n+nr, ar), Nat.is_le(F0, 1n+nr) && Nat.is_lt(1n+nr, 2n+nr),
              K.bool.and_i(Nat.is_le(F0, 1n+nr), Nat.is_lt(1n+nr, 2n+nr), SE.se.nat_le_succ_r(F0, nr, har), SX.sx.nat.lt_succ(1n+nr)))
          +sc1 = TG3P.tg3p.kid_sc(S, x, meta, ar, 2n+nr, L, nr, c2, 1n+nr, c3, nr, c2, Bk.Quan.Q1{}, h, herv1, hcA, h2)
          +sc2 = TG3P.tg3p.kid_sc(S, x, meta, ar, 2n+nr, L, nr, c2, 1n+nr, c3, 1n+nr, c3, Bk.Quan.Q1{}, tl, herv2, hcB, h3)
          +hpair = tg3mc.pair_ok(x, meta, ar, 2n+nr, S2, L, nr, 1n+nr, Bk.Quan.Q1{}, Bk.Quan.Q1{}, h, tl, qC, tg3mc.gq_live(q2), sc1, sc2, vh, vt)
          +P1 = TG3P.tg3p.pre_set(x, meta, nregs, ctx, nr, mr, mr, next_p, loop_in, S, L, es, ss0, os, p_args, rs_caller, sp, fs, bd,
            t, nr, c2, SE.se.nat_le_refl(nr), hk1lt, hmr, hpre1)
          +P2 = TG3P.tg3p.pre_set(x, meta, nregs, ctx, 1n+nr, mr, mr, next_p, loop_in, S1, L, es, ss0, os, p_args, rs_caller, sp, fs, bd,
            t, 1n+nr, c3, SE.se.nat_le_refl(1n+nr), hk2lt, hmr, P1)
          +hss2 = K.bool.and_r(STM.stm.ScOk(x, meta, ar, 2n+nr, S2, L, Cg.Cg.Scrut.cell{r}, q2, v), STM.stm.ScsOk(x, meta, ar, 2n+nr, S2, L, ss2),
            tg3mc.pre_ss(x, meta, nregs, ctx, 2n+nr, mr, next_p, loop_in, S2, L, es, ss0, os, p_args, rs_caller, sp, fs, bd, t, P2))
          +hssC = K.bool.and_i(STM.stm.ScOk(x, meta, ar, 2n+nr, S2, L, Cg.Cg.Scrut.con_pair{nr, 1n+nr}, qC, FT), STM.stm.ScsOk(x, meta, ar, 2n+nr, S2, L, ss2),
            hpair, hss2)
          +len = List.length(&2, El.Arg, p_args)
          +hpl = K.bool.and_l(Nat.is_eq(len, ar), SS.ArgsMatchMask(ds, p_args, qm, 0n), hpo)
          +R0 = SX.sx.Roots(S, os, p_args, rs_caller)
          +R2 = SX.sx.Roots(S2, os, p_args, rs_caller)
          +eR : {R2 == R0 : List<&2, Hp.Rt>} = Equal.trans(List<&2, Hp.Rt>, R2, SX.sx.Roots(S1, os, p_args, rs_caller), R0,
            TG3P.tg3p.roots_set(S1, 1n+nr, c3, ar, nr, os, p_args, rs_caller, har, SE.se.nat_le_succ_r(nr, nr, SE.se.nat_le_refl(nr)), hos, hpl),
            TG3P.tg3p.roots_set(S, nr, c2, ar, nr, os, p_args, rs_caller, har, SE.se.nat_le_refl(nr), hos, hpl))
          +hb2 : {U32.is_zero(U32.and(Hp.V.mask(cells, c), Hp.V.bit(2n))) == False{} : Bool} =
            (%Equal.sym(U32, Hp.V.mask(cells, c), Hs.Tbl.mask(Mc.T.con()), hmk) : {U32.is_zero(U32.and(_, Hp.V.bit(2n))) == False{} : Bool}; {==})
          +hb3 : {U32.is_zero(U32.and(Hp.V.mask(cells, c), Hp.V.bit(3n))) == False{} : Bool} =
            (%Equal.sym(U32, Hp.V.mask(cells, c), Hs.Tbl.mask(Mc.T.con()), hmk) : {U32.is_zero(U32.and(_, Hp.V.bit(3n))) == False{} : Bool}; {==})
          +bA = TG3P.tg3p.rtinb_set(S1, R0, c2, 1n+nr, c3, TG3P.tg3p.rtinb_set(S, R0, c2, nr, c2,
            TG3P.tg3p.b_of_rtin(R0, S, c2, SE.se.rtin.field(R0, S, c, 0n, 2n, hrc, hb2, STM.stm.rtin_of_b(R0, S, c, hR)))))
          +bB = TG3P.tg3p.rtinb_set(S1, R0, c3, 1n+nr, c3, TG3P.tg3p.rtinb_set(S, R0, c3, nr, c2,
            TG3P.tg3p.b_of_rtin(R0, S, c3, SE.se.rtin.field(R0, S, c, 0n, 3n, hrc, hb3, STM.stm.rtin_of_b(R0, S, c, hR)))))
          +hRA : {STM.stm.RtInB(R2, S2, Lg.St.reg(S2, nr)) == True{} : Bool} =
            (%Equal.sym(U32, Lg.St.reg(S2, nr), c2, hcA) : {STM.stm.RtInB(R2, S2, _) == True{} : Bool};
              (%Equal.sym(List<&2, Hp.Rt>, R2, R0, eR) : {STM.stm.RtInB(_, S2, c2) == True{} : Bool}; bA))
          +hRB : {STM.stm.RtInB(R2, S2, Lg.St.reg(S2, 1n+nr)) == True{} : Bool} =
            (%Equal.sym(U32, Lg.St.reg(S2, 1n+nr), c3, hcB) : {STM.stm.RtInB(R2, S2, _) == True{} : Bool};
              (%Equal.sym(List<&2, Hp.Rt>, R2, R0, eR) : {STM.stm.RtInB(_, S2, c3) == True{} : Bool}; bB))
          +hrt2 = K.bool.and_r(STM.stm.ScRt1(Cg.Cg.Scrut.cell{r}, S2, R2), STM.stm.ScRt(ss2, S2, R2),
            tg3mc.pre_rt(x, meta, nregs, ctx, 2n+nr, mr, next_p, loop_in, S2, L, es, ss0, os, p_args, rs_caller, sp, fs, bd, t, P2))
          +hsrC : {STM.stm.ScRt(ssC, S2, R2) == True{} : Bool} =
            K.bool.and_i(STM.stm.RtInB(R2, S2, Lg.St.reg(S2, nr)) && STM.stm.RtInB(R2, S2, Lg.St.reg(S2, 1n+nr)), STM.stm.ScRt(ss2, S2, R2),
              K.bool.and_i(STM.stm.RtInB(R2, S2, Lg.St.reg(S2, nr)), STM.stm.RtInB(R2, S2, Lg.St.reg(S2, 1n+nr)), hRA, hRB), hrt2)
          +n = List.length(&2, STM.STM.Sc, ss2)
          +ps = SS.ArgsDrop(next_p, p_args)
          +LVP = SS.LiveVarsOk(es, t, 0n) && (STM.stm.ScVal1(ds, Cg.Cg.Scrut.cell{r}, q2, v) && STM.stm.ScVals(ds, ss2))
          +LVC = SS.LiveVarsOk(es, bcon, 0n) && STM.stm.ScVals(ds, ss2)
          +hlvi = G3N.tg3n.b_lv(SS.LiveVarsOk(es, t, 0n), SS.LiveVarsOk(es, bcon, 0n), STM.stm.ScVal1(ds, Cg.Cg.Scrut.cell{r}, q2, v),
            STM.stm.ScVals(ds, ss2), G3N.tg3n.lv_sub(es, bcon, t, 0n, sb))
          +EP = SG.tg5.Ef(t, 1n+n)
          +EC = SG.tg5.Ef(bcon, 1n+n)
          +hie = G3N.tg3n.imp_trans(EP, SG.tg5.Ef(M, 2n+n), EC, G3N.tg3n.pp_prj(True{}, M, n, ps),
            G3N.tg3n.find_p(M, Pg.Program.name.con(), bcon, hfind, True{}, 1n+n, ps))
          +hlv2 = G3N.tg3n.mp(LVP || EP, LVC || EC, G3N.tg3n.b_lvef(LVP, LVC, EP, EC, hlvi, hie), hlv)
          +hnm2 = G3N.tg3n.mp(STM.stm.NamesOk(ks, t), STM.stm.NamesOk(ks, bcon), hsn(ks), hnm)
          +SP0 = SG.tg5.Sg(t, 1n+n, ps)
          +SC0 = SG.tg5.Sg(bcon, 1n+n, ps)
          +hsi = G3N.tg3n.imp_trans(SP0, SG.tg5.Sg(M, 2n+n, ps), SC0, G3N.tg3n.pp_prj(False{}, M, n, ps),
            G3N.tg3n.find_p(M, Pg.Program.name.con(), bcon, hfind, False{}, 1n+n, ps))
          +hsg2 = G3N.tg3n.mp(SP0 || Nat.is_le(ar, next_p), SC0 || Nat.is_le(ar, next_p), G3N.tg3n.b_orx(SP0, SC0, Nat.is_le(ar, next_p), hsi), hsg)
          +hpreC = G3N.tg3n.pre_swap(x, meta, nregs, ctx, 2n+nr, mr, mrc, next_p, loop_in, S2, L, es, ss0, ssC, os, p_args, rs_caller, sp, fs, bd,
            t, bcon, P2, hmrc, hssC, hlv2, hnm2, hsg2, hsrC)
          hER1 = TG3P.tg3p.er_pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, S, L, es, ss0, os, p_args, rs_caller, sp, fs, bd,
            t, nr, c2, SE.se.nat_le_refl(nr), hpre1, hER)
          hER2 = TG3P.tg3p.er_pre(x, meta, nregs, ctx, 1n+nr, mr, next_p, loop_in, S1, L, es, ss0, os, p_args, rs_caller, sp, fs, bd,
            t, 1n+nr, c3, SE.se.nat_le_refl(1n+nr), P1, hER1)
          herC = G2.tg2.eroom_le(L, t, bcon, bd, hz, her)
          +escrC : {STM.stm.scs(ssC) == Con{Cg.Cg.Scrut.con_pair{nr, 1n+nr}, scruts} : List<&2, Cg.Cg.Scrut>} =
            Equal.cong(List<&2, Cg.Cg.Scrut>, List<&2, Cg.Cg.Scrut>, z => Con{Cg.Cg.Scrut.con_pair{nr, 1n+nr}, z}, STM.stm.scs(ss2), scruts, escr2)
          E2 = hc(S2, L, es, ssC, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, escrC, eown, hpreC, hhdC, hwC, hER2, tb, hfr, herC)
          +el = K.nat.is_eq_ok(len, ar, hpl)
          +hlen0 : {Nat.is_le(len, nr) == True{} : Bool} =
            (%Equal.sym(Nat, len, ar, el) : {Nat.is_le(_, nr) == True{} : Bool};
              SE.se.nat_le_trans(ar, F0, nr, SE.se.nat_le_add_l(7n, ar), har))
          +hlen1 : {Nat.is_le(len, 1n+nr) == True{} : Bool} = SE.se.nat_le_succ_r(len, nr, hlen0)
          Q2 : Cr.Cir.State -> Type = st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, ulc, loop_in, S2, p_args, rs_caller, sp, fs, bd, st2)
          +nop : Cr.Cir.Stmt = Cr.Cir.Stmt.nop{}
          E3 : SS.Exec(x, bd, funcs, Cr.Cir.Stmt.seq{sc, nop}, S2, Q) =
            ST.st.exec.seq(x, bd, funcs, sc, nop, S2, Q,
              ST.st.exec.wk(x, bd, funcs, sc, S2, Q2, s4 => SS.Exec(x, bd, funcs, nop, s4, Q),
                +s4 => hp => ST.st.exec.nop(x, bd, funcs, s4, Q,
                  TG3P.tg3p.post_set(x, meta, nregs, sk, ar, qm, ulc, loop_in, S, nr, c2, p_args, rs_caller, sp, fs, bd, s4, hlen0,
                    TG3P.tg3p.post_set(x, meta, nregs, sk, ar, qm, ulc, loop_in, S1, 1n+nr, c3, p_args, rs_caller, sp, fs, bd, s4, hlen1, hp))),
                E2))
          +set2 : Cr.Cir.Stmt = Mc.M.set(1n+nr, Mc.M.f(3n, Mc.M.g(r)))
          +rest2 : Cr.Cir.Stmt = Cr.Cir.Stmt.seq{sc, nop}
          E1 : SS.Exec(x, bd, funcs, Cr.Cir.Stmt.seq{set2, rest2}, S1, Q) =
            ST.st.exec.seq(x, bd, funcs, set2, rest2, S1, Q,
              ST.st.exec.set(x, bd, funcs, 1n+nr, Mc.M.f(3n, Mc.M.g(r)), S1, c3, s => SS.Exec(x, bd, funcs, rest2, s, Q),
                ev3, hltS1, E3))
          ST.st.exec.seq(x, bd, funcs, Mc.M.set(nr, Mc.M.f(2n, Mc.M.g(r))), Cr.Cir.Stmt.seq{set2, rest2}, S, Q,
            ST.st.exec.set(x, bd, funcs, nr, Mc.M.f(2n, Mc.M.g(r)), S, c2,
              s => SS.Exec(x, bd, funcs, Cr.Cir.Stmt.seq{set2, rest2}, s, Q), ev2, hltS, E1))

# the con path at a cell scrutinee whose tag test passed
def tg3mc.con.fin(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat, +mk: List<&2, Word(8n)>, +mh: Bk.Term, +mm: Bk.Term,
  +arms: List<&2, Cg.Cg.MatArm>, +miss: Bk.Term,
  +hcm: {Cg.Cg.collect_mats(Bk.Term.Mat{mk, mh, mm}, Cg.Cg.ctx.ids(ctx)) == Cg.Cg.Mats{arms, miss} : Cg.Cg.Mats},
  +bcon: Bk.Term,
  +hfc: {Cg.Cg.find_arm(arms, Mc.N.con()) == Some{bcon} : Maybe<&2, Bk.Term>},
  +sc: Cr.Cir.Stmt, +mrc: Nat, +ulc: Bool,
  hc: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.con_pair{nr, 1n+nr}, scruts}, owned, next_p, 2n+nr,
    bcon, sc, mrc, ulc, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +q2: Bk.Quan, +v: Bk.Term, +ss2: List<&2, STM.STM.Sc>,
  +escr2: {STM.stm.scs(ss2) == scruts : List<&2, Cg.Cg.Scrut>},
  +hpre1: {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrc, 2n+nr), next_p, loop_in, st, L, es,
    Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}) == True{} : Bool},
  +hhd1: {(El.Quan.live(q2) && STM.stm.AllLive(ss2)) || SG.tg5.Ef(Bk.Term.Mat{mk, mh, mm}, 2n+List.length(&2, STM.STM.Sc, ss2)) == True{} : Bool},
  hw1: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}, next_p, p_args, sbody,
    SE.se.ctx.self_k(ctx)),
  hER: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, bd),
  +v0: U32,
  +hv: {Cr.Cir.eval.in(True{}, tg3mc.tag_c(r, Mc.T.con()), st) == Some{v0} : Maybe<&2, U32>},
  +hz: {U32.is_zero(v0) == False{} : Bool},
  +np: STM.STM.NP<x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrc, 2n+nr), next_p, loop_in, st, L, es,
    Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}>
) -> SS.Exec(x, bd, R.Funcs(extra), tg3mc.con_s(r, nr, sc), st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulc, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  match np:
    case STM.STM.NP{pp, +hss, +hnp, +hlv, +hnm, +hsg, +hsr}:
      match pp:
        case STM.STM.PP{ep, +hmr, +hag, +him, +hrm, +hmem, +hvm}:
          match ep:
            case STM.STM.EP{+g1, +g2, +g3, +g4, +g5, +g6, +g7, +g8, +g9}:
              +ar = Cg.Cg.ctx.arity(ctx)
              +funcs = R.Funcs(extra)
              +M : Bk.Term = Bk.Term.Mat{mk, mh, mm}
              +rs0 : List<&2, Hp.Rt> =
                List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
              +c = Lg.St.reg(st, r)
              +sok = STM.stm.ScOk(x, meta, ar, nr, st, L, Cg.Cg.Scrut.cell{r}, q2, v)
              +hsc = K.bool.and_l(sok, STM.stm.ScsOk(x, meta, ar, nr, st, L, ss2), hss)
              +a1 = SS.EnvRegValid(ar, nr, r)
              +a2 = Hp.V.in(x, st, L, c)
              +a3 = SS.V.held.at(x, meta, st, c, 0n, v)
              +a4 = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L)
              +s3 = K.bool.and_l(a1 && a2 && a3, a4, hsc)
              +hall = K.bool.and_r(a1 && a2 && a3, a4, hsc)
              +s2 = K.bool.and_l(a1 && a2, a3, s3)
              +hheld = K.bool.and_r(a1 && a2, a3, s3)
              +hin = K.bool.and_r(a1, a2, s2)
              +herv = K.bool.and_l(a1, a2, s2)
              +hn = SE.se.op.cgh_nregs(x, meta, nregs, st, L, rs0, sp, fs, g9)
              +hrlt = SE.se.env_reg_lt(ar, nr, r, herv, g1)
              +hlt : {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool} =
                SE.se.nat_lt_via(r, nr, Lg.St.nregs(st), hrlt, SE.se.nat_le_trans(nr, nregs, Lg.St.nregs(st), g2, hn))
              +hreg = ST.st.reg_some(st, r, hlt)
              +hic = TG3P.tg3p.in_is_cell(x, meta, nregs, st, L, rs0, sp, fs, c, g9, hin)
              +R0 = SX.sx.Roots(st, os, p_args, rs_caller)
              +hR1 = K.bool.and_l(STM.stm.ScRt1(Cg.Cg.Scrut.cell{r}, st, R0), STM.stm.ScRt(ss2, st, R0), hsr)
              +hrc = K.bool.and_r(Hp.V.is(SS.V.at(x, meta, st, c, 0n), v), Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, 0n), hheld)
              +mp = SX.sx.vm.mp(x, meta, st, hvm)
              +rm = SX.sx.vm.rm(x, meta, st, hvm)
              +cells = Lg.St.cells(st)
              +Tg = Hp.Tg(cells, c)
              +gr = Mc.M.g(r)
              +et = UP.up.eval_tag(True{}, gr, st, c, hreg, hic)
              +ee = UP.up.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.tag(gr), Mc.M.c(Mc.T.con()), st, Tg, Mc.T.con(), et, {==})
              +VE = Cr.Cir.op.eval(Cr.Cir.Op.eq{}, Tg, Mc.T.con())
              +EV = Cr.Cir.eval.in(True{}, tg3mc.tag_c(r, Mc.T.con()), st)
              +ev0 : {v0 == VE : U32} = tg3mc.some_inj(v0, VE,
                Equal.trans(Maybe<&2, U32>, Some{v0}, EV, Some{VE}, Equal.sym(Maybe<&2, U32>, EV, Some{v0}, hv), ee))
              +hz1 : {U32.is_zero(VE) == False{} : Bool} = (%ev0 : {U32.is_zero(_) == False{} : Bool}; hz)
              +etg = tg3mc.tag_eq(Tg, Mc.T.con(), hz1)
              +hmk = tg3mc.tg_mask(x, meta, st, c, v, Mc.T.con(), mp, hheld, etg)
              +hfix = SE.se.mk.room(x, meta, nregs, st, L, rs0, sp, fs, g9)
              +hfx = tg3mc.hfixed(x, meta, nregs, st, mp, hfix)
              +nim = U32.to_nat(Hp.Cx.im(x))
              +Sm = VM.StripCells(cells)
              +hids = G2.tg2.hids(x, meta, extra, ctx, sbody, fx, st, nregs, L, rs0, sp, fs, g9, hvm)
              +hf1 : {Cg.Cg.find_arm(tg3mc.arms(Cg.Cg.collect_mats(M, Cg.Cg.ctx.ids(ctx))), Mc.N.con()) == Some{bcon} : Maybe<&2, Bk.Term>} =
                (%Equal.sym(Cg.Cg.Mats, Cg.Cg.collect_mats(M, Cg.Cg.ctx.ids(ctx)), Cg.Cg.Mats{arms, miss}, hcm) :
                  {Cg.Cg.find_arm(tg3mc.arms(_), Mc.N.con()) == Some{bcon} : Maybe<&2, Bk.Term>}; hfc)
              Gx : Type = SS.Exec(x, bd, funcs, tg3mc.con_s(r, nr, sc), st,
                st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), ar, SE.se.ctx.qmask(ctx), ulc, loop_in,
                  st, p_args, rs_caller, sp, fs, bd, st2))
              tg3mc.lab_nm(nim, x, Sm, Mc.N.con(), Pg.Program.name.con(), UP.up.fix_lab_con(nim, x, Sm, hfx), Gx,
                +en => +ei =>
                  +hfind = tg3mc.find(M, x, Cg.Cg.ctx.ids(ctx), hids, Mc.N.con(), Pg.Program.name.con(), en, ei, hnm, bcon, hf1)
                  +sb = G3N.tg3n.sub_trans(bcon, M, Bk.Term.Prj{M}, G3N.tg3n.find_sub(M, Pg.Program.name.con(), bcon, hfind), G3N.tg3n.sub_prj(M))
                  tg3mc.con_kids(x, meta, st, L, c, v, mp, rm, hheld, hall, etg, hmk, Gx,
                    +h => +tl => +ev => +vh => +vt => +h2 => +h3 =>
                      +htup : {STM.stm.is_tup(v) == True{} : Bool} =
                        (%Equal.sym(Bk.Term, v, Hp.V.con(h, tl), ev) : {STM.stm.is_tup(_) == True{} : Bool}; {==})
                      +hR = STM.stm.rtinb_tup(STM.stm.RtInB(R0, st, c), R0, st, c, v, x, meta, nregs, L, rs0, sp, fs, g9, hheld, htup, mp,
                        (%Equal.sym(Bk.Term, v, Hp.V.con(h, tl), ev) : {SBR.sbr.BS(_) == False{} : Bool}; SBR.sbr.bs_con(h, tl)), {==}, hR1)
                      tg3mc.con_hw(q2, x, meta, extra, ctx, sbody, fx, es, ss2, next_p, p_args, mk, mh, mm, bcon, r, nr, 1n+nr, v, h, tl, ev,
                        hfind, sb, g6, hhd1, hw1, Gx,
                        +hhdC => hwC =>
                          tg3mc.con.kids2(st, x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, r, mk, mh, mm, bcon, sb, hfind,
                            sc, mrc, ulc, hc, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, eown, q2, v, ss2, escr2, hpre1, h, tl,
                            hhdC, hwC, hER, tb, hfr, her, c, hreg, hic, hrlt, hn, hmr, g1, g6, g7, hR, hrc, hmk, vh, vt, h2, h3, hlv, hnm, hsg))))

# the con path: split the scrutinee list, then con.fin
def tg3mc.con.go(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat, +mk: List<&2, Word(8n)>, +mh: Bk.Term, +mm: Bk.Term,
  +arms: List<&2, Cg.Cg.MatArm>, +miss: Bk.Term,
  +hcm: {Cg.Cg.collect_mats(Bk.Term.Mat{mk, mh, mm}, Cg.Cg.ctx.ids(ctx)) == Cg.Cg.Mats{arms, miss} : Cg.Cg.Mats},
  +bcon: Bk.Term,
  +hfc: {Cg.Cg.find_arm(arms, Mc.N.con()) == Some{bcon} : Maybe<&2, Bk.Term>},
  +sc: Cr.Cir.Stmt, +mrc: Nat, +ulc: Bool,
  hc: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.con_pair{nr, 1n+nr}, scruts}, owned, next_p, 2n+nr,
    bcon, sc, mrc, ulc, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +ss: List<&2, STM.STM.Sc>,
  +hpre: {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrc, 2n+nr), next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd,
    Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}) == True{} : Bool},
  +hhd: {Bool.pick(Bool, False{}, STM.stm.BindOk(Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, ss), STM.stm.HeadOk(Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, ss)) ||
    SG.tg5.Ef(Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, List.length(&2, STM.STM.Sc, ss)) == True{} : Bool},
  hw: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, es, ss, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  hER: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, bd),
  +v0: U32,
  +hv: {Cr.Cir.eval.in(True{}, tg3mc.tag_c(r, Mc.T.con()), st) == Some{v0} : Maybe<&2, U32>},
  +hz: {U32.is_zero(v0) == False{} : Bool},
  shp: TG3P.tg3p.Sh(ss, Cg.Cg.Scrut.cell{r}, scruts)
) -> SS.Exec(x, bd, R.Funcs(extra), tg3mc.con_s(r, nr, sc), st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulc, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  (+q2, r1) = shp
  (+v, r2) = r1
  (+ss2, r3) = r2
  (+ess, +escr2) = r3
  +mr = Cg.Cg.nat_max(mrc, 2n+nr)
  +sc0 : STM.STM.Sc = STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}
  +t : Bk.Term = Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}
  +hpre1 : {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{sc0, ss2}, os, p_args, rs_caller, sp, fs, bd, t) == True{} : Bool} =
    (%ess : {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, _, os, p_args, rs_caller, sp, fs, bd, t) == True{} : Bool}; hpre)
  +hhd1 : {(El.Quan.live(q2) && STM.stm.AllLive(ss2)) || SG.tg5.Ef(Bk.Term.Mat{mk, mh, mm}, 2n+List.length(&2, STM.STM.Sc, ss2)) == True{} : Bool} =
    (%ess : {Bool.pick(Bool, False{}, STM.stm.BindOk(t, _), STM.stm.HeadOk(t, _)) || SG.tg5.Ef(t, List.length(&2, STM.STM.Sc, _)) == True{} : Bool}; hhd)
  hw1 : STM.stm.W2(Hp.Cx.ds(x), t, es, Con{sc0, ss2}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)) =
    (%ess : STM.stm.W2(Hp.Cx.ds(x), t, es, _, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)); hw)
  tg3mc.con.fin(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm, bcon, hfc, sc, mrc, ulc,
    hc, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, eown, q2, v, ss2, escr2, hpre1, hhd1, hw1, hER, tb, hfr, her, v0, hv, hz,
    STM.stm.np(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{sc0, ss2}, os, p_args, rs_caller, sp, fs, bd, t, hpre1))

# the con path: a Con cell, its arm on (head, tail)  (the statement of tg3m.con)
def tg3mc.con(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat, +mk: List<&2, Word(8n)>, +mh: Bk.Term, +mm: Bk.Term,
  +arms: List<&2, Cg.Cg.MatArm>, +miss: Bk.Term,
  +hcm: {Cg.Cg.collect_mats(Bk.Term.Mat{mk, mh, mm}, Cg.Cg.ctx.ids(ctx)) == Cg.Cg.Mats{arms, miss} : Cg.Cg.Mats},
  +bcon: Bk.Term,
  +hfc: {Cg.Cg.find_arm(arms, Mc.N.con()) == Some{bcon} : Maybe<&2, Bk.Term>},
  +sc: Cr.Cir.Stmt, +mrc: Nat, +ulc: Bool,
  hc: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.con_pair{nr, 1n+nr}, scruts}, owned, next_p, 2n+nr,
    bcon, sc, mrc, ulc, False{})
) -> tg3mc.CSOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr,
    Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, tg3mc.tag_c(r, Mc.T.con()), False{}, tg3mc.con_s(r, nr, sc), Cg.Cg.nat_max(mrc, 2n+nr), ulc):
  +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in =>
  +eenv => +escr => +eown => +hpre => +hhd => hw => hER => tb => hfr => her => +v0 => +hv => +hz =>
    tg3mc.con.go(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm, bcon, hfc, sc, mrc, ulc,
      hc, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, eown, ss, hpre, hhd, hw, hER, tb, hfr, her, v0, hv, hz,
      TG3P.tg3p.sh(ss, Cg.Cg.Scrut.cell{r}, scruts, escr))

# =============================================================================
# 7. The word path
# =============================================================================

def tg3mc.lab_hw.q0(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +es: List<&2, SS.EnvItem>, +ss2: List<&2, STM.STM.Sc>, +next_p: Nat, +p_args: List<&2, El.Arg>,
  +mk: List<&2, Word(8n)>, +mh: Bk.Term, +mm: Bk.Term, +bcon: Bk.Term, +r: Nat, +s: Cg.Cg.Scrut, +nm: List<&2, Word(8n)>, +P: Bk.Term,
  +v: Bk.Term,
  +ev: {v == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{nm}, P} : Bk.Term},
  +hsv: {STM.stm.ScVal1(Hp.Cx.ds(x), s, tg3mc.gq(Bk.Quan.Q0{}), P) == True{} : Bool},
  +hf: {Cg.Cg.nat_find_mat(Bk.Term.Mat{mk, mh, mm}, nm) == Some{bcon} : Maybe<&2, Bk.Term>},
  +sb: G3N.tg3n.Sub<bcon, Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}>,
  +hpo: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) == True{} : Bool},
  +hhd: {(El.Quan.live(Bk.Quan.Q0{}) && STM.stm.AllLive(ss2)) || SG.tg5.Ef(Bk.Term.Mat{mk, mh, mm}, 2n+List.length(&2, STM.STM.Sc, ss2)) == True{} : Bool},
  hw1: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, Bk.Quan.Q0{}, v}, ss2}, next_p, p_args, sbody,
    SE.se.ctx.self_k(ctx)),
  -G: Type,
  k: @+hhdC: {(El.Quan.live(tg3mc.gq(Bk.Quan.Q0{})) && STM.stm.AllLive(ss2)) || SG.tg5.Ef(bcon, 1n+List.length(&2, STM.STM.Sc, ss2)) == True{} : Bool} ->
    STM.stm.W2(Hp.Cx.ds(x), bcon, es, Con{STM.STM.Sc{s, tg3mc.gq(Bk.Quan.Q0{}), P}, ss2}, next_p, p_args, sbody,
      SE.se.ctx.self_k(ctx)) -> G) -> G:
  match fx:
    case STM.STM.Fx{+fn, +fT, +fo, +hdef, _, _, _}:
      match hw1:
        case Inl{pr}:
          (h1, _) = pr
          match h1:
            case Inl{w}:
                  +ds = Hp.Cx.ds(x)
                  +sk = SE.se.ctx.self_k(ctx)
                  +C = SS.CallTerm(sk, p_args)
                  +E = SS.EnvItems.terms(es)
                  +R = List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))
                  +M : Bk.Term = Bk.Term.Mat{mk, mh, mm}
                  +hb = El.Term.subst(M, E, 0n)
                  +n = List.length(&2, STM.STM.Sc, ss2)
                  +ps = SS.ArgsDrop(next_p, p_args)
                  +Fh = P
                  +LC : Bk.Term = Bk.Term.Lab{nm}
                  +hE : {Bool.or(Bool.not(SG.tg5.Ef(M, 2n+n)), SG.tg5.Ef(bcon, 1n+n)) == True{} : Bool} =
                    G3N.tg3n.find_p(M, nm, bcon, hf, True{}, 1n+n, ps)
                  +hlvs : {Bool.or(Bool.not(SS.LiveVarsOk(es, Bk.Term.Prj{M}, 0n)), SS.LiveVarsOk(es, bcon, 0n)) == True{} : Bool} =
                    G3N.tg3n.lv_sub(es, bcon, Bk.Term.Prj{M}, 0n, sb)
                  +hefc = G3N.tg3n.mp(SG.tg5.Ef(M, 2n+n), SG.tg5.Ef(bcon, 1n+n), hE, hhd)
                  +hhdC = K.bool.or_r(STM.stm.AllLive(ss2), SG.tg5.Ef(bcon, 1n+n), hefc)
                  wa : STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), None{}) =
                    (%ev : STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), El.Eval.walk(Bk.Term.Prj{M}, E, Con{El.Arg{Bk.Quan.Q0{}, _}, R})); w)
                  k(hhdC, Inr{(TG3P.tg3p.stk_none(ds, sk, fn, fT, sbody, fo, Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args, hdef, hpo, wa), hefc)})
            case Inr{fw}:
              (+kk, e) = fw
              +ds = Hp.Cx.ds(x)
              +sk = SE.se.ctx.self_k(ctx)
              +C = SS.CallTerm(sk, p_args)
              +E = SS.EnvItems.terms(es)
              +R = List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))
              +M : Bk.Term = Bk.Term.Mat{mk, mh, mm}
              +hb = El.Term.subst(M, E, 0n)
              +n = List.length(&2, STM.STM.Sc, ss2)
              +ps = SS.ArgsDrop(next_p, p_args)
              +Fh = P
              +LC : Bk.Term = Bk.Term.Lab{nm}
              +hE : {Bool.or(Bool.not(SG.tg5.Ef(M, 2n+n)), SG.tg5.Ef(bcon, 1n+n)) == True{} : Bool} =
                G3N.tg3n.find_p(M, nm, bcon, hf, True{}, 1n+n, ps)
              +hlvs : {Bool.or(Bool.not(SS.LiveVarsOk(es, Bk.Term.Prj{M}, 0n)), SS.LiveVarsOk(es, bcon, 0n)) == True{} : Bool} =
                G3N.tg3n.lv_sub(es, bcon, Bk.Term.Prj{M}, 0n, sb)
              +hefc = G3N.tg3n.mp(SG.tg5.Ef(M, 2n+n), SG.tg5.Ef(bcon, 1n+n), hE, hhd)
              +hhdC = K.bool.or_r(STM.stm.AllLive(ss2), SG.tg5.Ef(bcon, 1n+n), hefc)
              +e1 : {El.Eval.steps(1n+kk, ds, C) == Some{El.Term.spine(R, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Prj{hb}, Bk.Term.Tup{Bk.Quan.Q1{}, LC, Fh}})} : Maybe<Bk.Term>} =
                (%ev : {El.Eval.steps(1n+kk, ds, C) == Some{El.Term.spine(R, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Prj{hb}, _})} : Maybe<Bk.Term>}; e)
              k(hhdC, Inr{(SE.se.eval_stuck.of_steps0(ds, C, El.Term.spine(R, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Prj{hb}, Bk.Term.Tup{Bk.Quan.Q1{}, LC, Fh}}),
                (1n+kk, e1), TG3P.tg3p.q0_stuck(ds, R, hb, Bk.Quan.Q1{}, LC, Fh)), hefc)})
        case Inr{p}:
          (stk, ef) = p
          +ds = Hp.Cx.ds(x)
          +sk = SE.se.ctx.self_k(ctx)
          +C = SS.CallTerm(sk, p_args)
          +E = SS.EnvItems.terms(es)
          +R = List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))
          +M : Bk.Term = Bk.Term.Mat{mk, mh, mm}
          +hb = El.Term.subst(M, E, 0n)
          +n = List.length(&2, STM.STM.Sc, ss2)
          +ps = SS.ArgsDrop(next_p, p_args)
          +Fh = P
          +LC : Bk.Term = Bk.Term.Lab{nm}
          +hE : {Bool.or(Bool.not(SG.tg5.Ef(M, 2n+n)), SG.tg5.Ef(bcon, 1n+n)) == True{} : Bool} =
            G3N.tg3n.find_p(M, nm, bcon, hf, True{}, 1n+n, ps)
          +hlvs : {Bool.or(Bool.not(SS.LiveVarsOk(es, Bk.Term.Prj{M}, 0n)), SS.LiveVarsOk(es, bcon, 0n)) == True{} : Bool} =
            G3N.tg3n.lv_sub(es, bcon, Bk.Term.Prj{M}, 0n, sb)
          +hefc = G3N.tg3n.mp(SG.tg5.Ef(M, 2n+n), SG.tg5.Ef(bcon, 1n+n), hE, hhd)
          +hhdC = K.bool.or_r(STM.stm.AllLive(ss2), SG.tg5.Ef(bcon, 1n+n), hefc)
          k(hhdC, Inr{(stk, G3N.tg3n.mp(SG.tg5.Ef(M, 2n+n), SG.tg5.Ef(bcon, 1n+n), hE, ef))})

def tg3mc.lab_hw.q1(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +es: List<&2, SS.EnvItem>, +ss2: List<&2, STM.STM.Sc>, +next_p: Nat, +p_args: List<&2, El.Arg>,
  +mk: List<&2, Word(8n)>, +mh: Bk.Term, +mm: Bk.Term, +bcon: Bk.Term, +r: Nat, +s: Cg.Cg.Scrut, +nm: List<&2, Word(8n)>, +P: Bk.Term,
  +v: Bk.Term,
  +ev: {v == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{nm}, P} : Bk.Term},
  +hsv: {STM.stm.ScVal1(Hp.Cx.ds(x), s, tg3mc.gq(Bk.Quan.Q1{}), P) == True{} : Bool},
  +hf: {Cg.Cg.nat_find_mat(Bk.Term.Mat{mk, mh, mm}, nm) == Some{bcon} : Maybe<&2, Bk.Term>},
  +sb: G3N.tg3n.Sub<bcon, Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}>,
  +hpo: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) == True{} : Bool},
  +hhd: {(El.Quan.live(Bk.Quan.Q1{}) && STM.stm.AllLive(ss2)) || SG.tg5.Ef(Bk.Term.Mat{mk, mh, mm}, 2n+List.length(&2, STM.STM.Sc, ss2)) == True{} : Bool},
  hw1: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, Bk.Quan.Q1{}, v}, ss2}, next_p, p_args, sbody,
    SE.se.ctx.self_k(ctx)),
  -G: Type,
  k: @+hhdC: {(El.Quan.live(tg3mc.gq(Bk.Quan.Q1{})) && STM.stm.AllLive(ss2)) || SG.tg5.Ef(bcon, 1n+List.length(&2, STM.STM.Sc, ss2)) == True{} : Bool} ->
    STM.stm.W2(Hp.Cx.ds(x), bcon, es, Con{STM.STM.Sc{s, tg3mc.gq(Bk.Quan.Q1{}), P}, ss2}, next_p, p_args, sbody,
      SE.se.ctx.self_k(ctx)) -> G) -> G:
  match hw1:
    case Inl{pr}:
      (h1, hl0) = pr
      match h1:
        case Inl{w}:
          +ds = Hp.Cx.ds(x)
          +sk = SE.se.ctx.self_k(ctx)
          +C = SS.CallTerm(sk, p_args)
          +E = SS.EnvItems.terms(es)
          +R = List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))
          +M : Bk.Term = Bk.Term.Mat{mk, mh, mm}
          +hb = El.Term.subst(M, E, 0n)
          +n = List.length(&2, STM.STM.Sc, ss2)
          +ps = SS.ArgsDrop(next_p, p_args)
          +Fh = P
          +LC : Bk.Term = Bk.Term.Lab{nm}
          +hE : {Bool.or(Bool.not(SG.tg5.Ef(M, 2n+n)), SG.tg5.Ef(bcon, 1n+n)) == True{} : Bool} =
            G3N.tg3n.find_p(M, nm, bcon, hf, True{}, 1n+n, ps)
          +hlvs : {Bool.or(Bool.not(SS.LiveVarsOk(es, Bk.Term.Prj{M}, 0n)), SS.LiveVarsOk(es, bcon, 0n)) == True{} : Bool} =
            G3N.tg3n.lv_sub(es, bcon, Bk.Term.Prj{M}, 0n, sb)
          +hhdC = tg3mc.or_imp(STM.stm.AllLive(ss2), SG.tg5.Ef(M, 2n+n), SG.tg5.Ef(bcon, 1n+n), hE, hhd)
          +LP = SS.LiveVarsOk(es, Bk.Term.Prj{M}, 0n)
          +V0 = El.Eval.vals(ds, v, False{})
          +V2 = STM.stm.ScVals(ds, ss2)
          +hl1 : {LP && (V0 && V2) == True{} : Bool} = hl0
          +lvC : {SS.LiveVarsOk(es, bcon, 0n) && V2 == True{} : Bool} =
            K.bool.and_i(SS.LiveVarsOk(es, bcon, 0n), V2, G3N.tg3n.mp(LP, SS.LiveVarsOk(es, bcon, 0n), hlvs, K.bool.and_l(LP, V0 && V2, hl1)),
              K.bool.and_r(V0, V2, K.bool.and_r(LP, V0 && V2, hl1)))
          +lvC2 : {SS.LiveVarsOk(es, bcon, 0n) && STM.stm.ScVals(ds, Con{STM.STM.Sc{s, tg3mc.gq(Bk.Quan.Q1{}), P}, ss2}) == True{} : Bool} =
            K.bool.and_i(SS.LiveVarsOk(es, bcon, 0n), STM.stm.ScVal1(ds, s, tg3mc.gq(Bk.Quan.Q1{}), P) && V2, K.bool.and_l(SS.LiveVarsOk(es, bcon, 0n), V2, lvC),
              K.bool.and_i(STM.stm.ScVal1(ds, s, tg3mc.gq(Bk.Quan.Q1{}), P), V2, hsv, K.bool.and_r(SS.LiveVarsOk(es, bcon, 0n), V2, lvC)))
          +ys : List<&2, El.Arg> = Con{El.Arg{Bk.Quan.Q1{}, Fh}, R}
          wv : STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), El.Eval.walk(M, E, Con{El.Arg{Bk.Quan.Q1{}, LC}, ys})) =
            (%ev : STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), El.Eval.walk(Bk.Term.Prj{M}, E, Con{El.Arg{Bk.Quan.Q1{}, _}, R})); w)
          +ew = G3N.tg3n.find_walk(M, nm, bcon, E, Bk.Quan.Q1{}, ys, {==}, hf)
          k(hhdC, Inl{(Inl{(%ew : STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), _); wv)}, lvC2)})
        case Inr{fw}:
          +ds = Hp.Cx.ds(x)
          +sk = SE.se.ctx.self_k(ctx)
          +C = SS.CallTerm(sk, p_args)
          +E = SS.EnvItems.terms(es)
          +R = List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))
          +M : Bk.Term = Bk.Term.Mat{mk, mh, mm}
          +hb = El.Term.subst(M, E, 0n)
          +n = List.length(&2, STM.STM.Sc, ss2)
          +ps = SS.ArgsDrop(next_p, p_args)
          +Fh = P
          +LC : Bk.Term = Bk.Term.Lab{nm}
          +hE : {Bool.or(Bool.not(SG.tg5.Ef(M, 2n+n)), SG.tg5.Ef(bcon, 1n+n)) == True{} : Bool} =
            G3N.tg3n.find_p(M, nm, bcon, hf, True{}, 1n+n, ps)
          +hlvs : {Bool.or(Bool.not(SS.LiveVarsOk(es, Bk.Term.Prj{M}, 0n)), SS.LiveVarsOk(es, bcon, 0n)) == True{} : Bool} =
            G3N.tg3n.lv_sub(es, bcon, Bk.Term.Prj{M}, 0n, sb)
          +hhdC = tg3mc.or_imp(STM.stm.AllLive(ss2), SG.tg5.Ef(M, 2n+n), SG.tg5.Ef(bcon, 1n+n), hE, hhd)
          +LP = SS.LiveVarsOk(es, Bk.Term.Prj{M}, 0n)
          +V0 = El.Eval.vals(ds, v, False{})
          +V2 = STM.stm.ScVals(ds, ss2)
          +hl1 : {LP && (V0 && V2) == True{} : Bool} = hl0
          +lvC : {SS.LiveVarsOk(es, bcon, 0n) && V2 == True{} : Bool} =
            K.bool.and_i(SS.LiveVarsOk(es, bcon, 0n), V2, G3N.tg3n.mp(LP, SS.LiveVarsOk(es, bcon, 0n), hlvs, K.bool.and_l(LP, V0 && V2, hl1)),
              K.bool.and_r(V0, V2, K.bool.and_r(LP, V0 && V2, hl1)))
          +lvC2 : {SS.LiveVarsOk(es, bcon, 0n) && STM.stm.ScVals(ds, Con{STM.STM.Sc{s, tg3mc.gq(Bk.Quan.Q1{}), P}, ss2}) == True{} : Bool} =
            K.bool.and_i(SS.LiveVarsOk(es, bcon, 0n), STM.stm.ScVal1(ds, s, tg3mc.gq(Bk.Quan.Q1{}), P) && V2, K.bool.and_l(SS.LiveVarsOk(es, bcon, 0n), V2, lvC),
              K.bool.and_i(STM.stm.ScVal1(ds, s, tg3mc.gq(Bk.Quan.Q1{}), P), V2, hsv, K.bool.and_r(SS.LiveVarsOk(es, bcon, 0n), V2, lvC)))
          +hvv : {El.Eval.vals(ds, Bk.Term.Tup{Bk.Quan.Q1{}, LC, Fh}, False{}) == True{} : Bool} =
            (%ev : {El.Eval.vals(ds, _, False{}) == True{} : Bool}; K.bool.and_l(V0, V2, K.bool.and_r(LP, V0 && V2, hl1)))
          fwv : Pr.Steps(ds, C, El.Term.spine(Con{El.Arg{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, LC, Fh}}, R}, Bk.Term.Prj{hb})) =
            (%ev : Pr.Steps(ds, C, El.Term.spine(Con{El.Arg{Bk.Quan.Q1{}, _}, R}, Bk.Term.Prj{hb})); fw)
          f2 = G3N.tg3n.prj_s(ds, C, hb, Bk.Quan.Q1{}, LC, Fh, R, {==}, hvv, fwv)
          k(hhdC, Inl{(Inr{G3N.tg3n.find_s(M, nm, bcon, E, Bk.Quan.Q1{}, Con{El.Arg{Bk.Quan.Q1{}, Fh}, R}, {==}, hf, ds, C, f2)}, lvC2)})
    case Inr{p}:
      (stk, ef) = p
      +ds = Hp.Cx.ds(x)
      +sk = SE.se.ctx.self_k(ctx)
      +C = SS.CallTerm(sk, p_args)
      +E = SS.EnvItems.terms(es)
      +R = List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))
      +M : Bk.Term = Bk.Term.Mat{mk, mh, mm}
      +hb = El.Term.subst(M, E, 0n)
      +n = List.length(&2, STM.STM.Sc, ss2)
      +ps = SS.ArgsDrop(next_p, p_args)
      +Fh = P
      +LC : Bk.Term = Bk.Term.Lab{nm}
      +hE : {Bool.or(Bool.not(SG.tg5.Ef(M, 2n+n)), SG.tg5.Ef(bcon, 1n+n)) == True{} : Bool} =
        G3N.tg3n.find_p(M, nm, bcon, hf, True{}, 1n+n, ps)
      +hlvs : {Bool.or(Bool.not(SS.LiveVarsOk(es, Bk.Term.Prj{M}, 0n)), SS.LiveVarsOk(es, bcon, 0n)) == True{} : Bool} =
        G3N.tg3n.lv_sub(es, bcon, Bk.Term.Prj{M}, 0n, sb)
      +hhdC = tg3mc.or_imp(STM.stm.AllLive(ss2), SG.tg5.Ef(M, 2n+n), SG.tg5.Ef(bcon, 1n+n), hE, hhd)
      k(hhdC, Inr{(stk, G3N.tg3n.mp(SG.tg5.Ef(M, 2n+n), SG.tg5.Ef(bcon, 1n+n), hE, ef))})

def tg3mc.lab_hw.q2(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +es: List<&2, SS.EnvItem>, +ss2: List<&2, STM.STM.Sc>, +next_p: Nat, +p_args: List<&2, El.Arg>,
  +mk: List<&2, Word(8n)>, +mh: Bk.Term, +mm: Bk.Term, +bcon: Bk.Term, +r: Nat, +s: Cg.Cg.Scrut, +nm: List<&2, Word(8n)>, +P: Bk.Term,
  +v: Bk.Term,
  +ev: {v == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{nm}, P} : Bk.Term},
  +hsv: {STM.stm.ScVal1(Hp.Cx.ds(x), s, tg3mc.gq(Bk.Quan.Q2{}), P) == True{} : Bool},
  +hf: {Cg.Cg.nat_find_mat(Bk.Term.Mat{mk, mh, mm}, nm) == Some{bcon} : Maybe<&2, Bk.Term>},
  +sb: G3N.tg3n.Sub<bcon, Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}>,
  +hpo: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) == True{} : Bool},
  +hhd: {(El.Quan.live(Bk.Quan.Q2{}) && STM.stm.AllLive(ss2)) || SG.tg5.Ef(Bk.Term.Mat{mk, mh, mm}, 2n+List.length(&2, STM.STM.Sc, ss2)) == True{} : Bool},
  hw1: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, Bk.Quan.Q2{}, v}, ss2}, next_p, p_args, sbody,
    SE.se.ctx.self_k(ctx)),
  -G: Type,
  k: @+hhdC: {(El.Quan.live(tg3mc.gq(Bk.Quan.Q2{})) && STM.stm.AllLive(ss2)) || SG.tg5.Ef(bcon, 1n+List.length(&2, STM.STM.Sc, ss2)) == True{} : Bool} ->
    STM.stm.W2(Hp.Cx.ds(x), bcon, es, Con{STM.STM.Sc{s, tg3mc.gq(Bk.Quan.Q2{}), P}, ss2}, next_p, p_args, sbody,
      SE.se.ctx.self_k(ctx)) -> G) -> G:
  match hw1:
    case Inl{pr}:
      (h1, hl0) = pr
      match h1:
        case Inl{w}:
          +ds = Hp.Cx.ds(x)
          +sk = SE.se.ctx.self_k(ctx)
          +C = SS.CallTerm(sk, p_args)
          +E = SS.EnvItems.terms(es)
          +R = List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))
          +M : Bk.Term = Bk.Term.Mat{mk, mh, mm}
          +hb = El.Term.subst(M, E, 0n)
          +n = List.length(&2, STM.STM.Sc, ss2)
          +ps = SS.ArgsDrop(next_p, p_args)
          +Fh = P
          +LC : Bk.Term = Bk.Term.Lab{nm}
          +hE : {Bool.or(Bool.not(SG.tg5.Ef(M, 2n+n)), SG.tg5.Ef(bcon, 1n+n)) == True{} : Bool} =
            G3N.tg3n.find_p(M, nm, bcon, hf, True{}, 1n+n, ps)
          +hlvs : {Bool.or(Bool.not(SS.LiveVarsOk(es, Bk.Term.Prj{M}, 0n)), SS.LiveVarsOk(es, bcon, 0n)) == True{} : Bool} =
            G3N.tg3n.lv_sub(es, bcon, Bk.Term.Prj{M}, 0n, sb)
          +hhdC = tg3mc.or_imp(STM.stm.AllLive(ss2), SG.tg5.Ef(M, 2n+n), SG.tg5.Ef(bcon, 1n+n), hE, hhd)
          +LP = SS.LiveVarsOk(es, Bk.Term.Prj{M}, 0n)
          +V0 = El.Eval.vals(ds, v, False{})
          +V2 = STM.stm.ScVals(ds, ss2)
          +hl1 : {LP && (V0 && V2) == True{} : Bool} = hl0
          +lvC : {SS.LiveVarsOk(es, bcon, 0n) && V2 == True{} : Bool} =
            K.bool.and_i(SS.LiveVarsOk(es, bcon, 0n), V2, G3N.tg3n.mp(LP, SS.LiveVarsOk(es, bcon, 0n), hlvs, K.bool.and_l(LP, V0 && V2, hl1)),
              K.bool.and_r(V0, V2, K.bool.and_r(LP, V0 && V2, hl1)))
          +lvC2 : {SS.LiveVarsOk(es, bcon, 0n) && STM.stm.ScVals(ds, Con{STM.STM.Sc{s, tg3mc.gq(Bk.Quan.Q2{}), P}, ss2}) == True{} : Bool} =
            K.bool.and_i(SS.LiveVarsOk(es, bcon, 0n), STM.stm.ScVal1(ds, s, tg3mc.gq(Bk.Quan.Q2{}), P) && V2, K.bool.and_l(SS.LiveVarsOk(es, bcon, 0n), V2, lvC),
              K.bool.and_i(STM.stm.ScVal1(ds, s, tg3mc.gq(Bk.Quan.Q2{}), P), V2, hsv, K.bool.and_r(SS.LiveVarsOk(es, bcon, 0n), V2, lvC)))
          +ys : List<&2, El.Arg> = Con{El.Arg{Bk.Quan.Q2{}, Fh}, R}
          wv : STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), El.Eval.walk(M, E, Con{El.Arg{Bk.Quan.Q2{}, LC}, ys})) =
            (%ev : STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), El.Eval.walk(Bk.Term.Prj{M}, E, Con{El.Arg{Bk.Quan.Q2{}, _}, R})); w)
          +ew = G3N.tg3n.find_walk(M, nm, bcon, E, Bk.Quan.Q2{}, ys, {==}, hf)
          k(hhdC, Inl{(Inl{(%ew : STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), _); wv)}, lvC2)})
        case Inr{fw}:
          +ds = Hp.Cx.ds(x)
          +sk = SE.se.ctx.self_k(ctx)
          +C = SS.CallTerm(sk, p_args)
          +E = SS.EnvItems.terms(es)
          +R = List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))
          +M : Bk.Term = Bk.Term.Mat{mk, mh, mm}
          +hb = El.Term.subst(M, E, 0n)
          +n = List.length(&2, STM.STM.Sc, ss2)
          +ps = SS.ArgsDrop(next_p, p_args)
          +Fh = P
          +LC : Bk.Term = Bk.Term.Lab{nm}
          +hE : {Bool.or(Bool.not(SG.tg5.Ef(M, 2n+n)), SG.tg5.Ef(bcon, 1n+n)) == True{} : Bool} =
            G3N.tg3n.find_p(M, nm, bcon, hf, True{}, 1n+n, ps)
          +hlvs : {Bool.or(Bool.not(SS.LiveVarsOk(es, Bk.Term.Prj{M}, 0n)), SS.LiveVarsOk(es, bcon, 0n)) == True{} : Bool} =
            G3N.tg3n.lv_sub(es, bcon, Bk.Term.Prj{M}, 0n, sb)
          +hhdC = tg3mc.or_imp(STM.stm.AllLive(ss2), SG.tg5.Ef(M, 2n+n), SG.tg5.Ef(bcon, 1n+n), hE, hhd)
          +LP = SS.LiveVarsOk(es, Bk.Term.Prj{M}, 0n)
          +V0 = El.Eval.vals(ds, v, False{})
          +V2 = STM.stm.ScVals(ds, ss2)
          +hl1 : {LP && (V0 && V2) == True{} : Bool} = hl0
          +lvC : {SS.LiveVarsOk(es, bcon, 0n) && V2 == True{} : Bool} =
            K.bool.and_i(SS.LiveVarsOk(es, bcon, 0n), V2, G3N.tg3n.mp(LP, SS.LiveVarsOk(es, bcon, 0n), hlvs, K.bool.and_l(LP, V0 && V2, hl1)),
              K.bool.and_r(V0, V2, K.bool.and_r(LP, V0 && V2, hl1)))
          +lvC2 : {SS.LiveVarsOk(es, bcon, 0n) && STM.stm.ScVals(ds, Con{STM.STM.Sc{s, tg3mc.gq(Bk.Quan.Q2{}), P}, ss2}) == True{} : Bool} =
            K.bool.and_i(SS.LiveVarsOk(es, bcon, 0n), STM.stm.ScVal1(ds, s, tg3mc.gq(Bk.Quan.Q2{}), P) && V2, K.bool.and_l(SS.LiveVarsOk(es, bcon, 0n), V2, lvC),
              K.bool.and_i(STM.stm.ScVal1(ds, s, tg3mc.gq(Bk.Quan.Q2{}), P), V2, hsv, K.bool.and_r(SS.LiveVarsOk(es, bcon, 0n), V2, lvC)))
          +hvv : {El.Eval.vals(ds, Bk.Term.Tup{Bk.Quan.Q1{}, LC, Fh}, False{}) == True{} : Bool} =
            (%ev : {El.Eval.vals(ds, _, False{}) == True{} : Bool}; K.bool.and_l(V0, V2, K.bool.and_r(LP, V0 && V2, hl1)))
          fwv : Pr.Steps(ds, C, El.Term.spine(Con{El.Arg{Bk.Quan.Q2{}, Bk.Term.Tup{Bk.Quan.Q1{}, LC, Fh}}, R}, Bk.Term.Prj{hb})) =
            (%ev : Pr.Steps(ds, C, El.Term.spine(Con{El.Arg{Bk.Quan.Q2{}, _}, R}, Bk.Term.Prj{hb})); fw)
          f2 = G3N.tg3n.prj_s(ds, C, hb, Bk.Quan.Q2{}, LC, Fh, R, {==}, hvv, fwv)
          k(hhdC, Inl{(Inr{G3N.tg3n.find_s(M, nm, bcon, E, Bk.Quan.Q2{}, Con{El.Arg{Bk.Quan.Q2{}, Fh}, R}, {==}, hf, ds, C, f2)}, lvC2)})
    case Inr{p}:
      (stk, ef) = p
      +ds = Hp.Cx.ds(x)
      +sk = SE.se.ctx.self_k(ctx)
      +C = SS.CallTerm(sk, p_args)
      +E = SS.EnvItems.terms(es)
      +R = List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))
      +M : Bk.Term = Bk.Term.Mat{mk, mh, mm}
      +hb = El.Term.subst(M, E, 0n)
      +n = List.length(&2, STM.STM.Sc, ss2)
      +ps = SS.ArgsDrop(next_p, p_args)
      +Fh = P
      +LC : Bk.Term = Bk.Term.Lab{nm}
      +hE : {Bool.or(Bool.not(SG.tg5.Ef(M, 2n+n)), SG.tg5.Ef(bcon, 1n+n)) == True{} : Bool} =
        G3N.tg3n.find_p(M, nm, bcon, hf, True{}, 1n+n, ps)
      +hlvs : {Bool.or(Bool.not(SS.LiveVarsOk(es, Bk.Term.Prj{M}, 0n)), SS.LiveVarsOk(es, bcon, 0n)) == True{} : Bool} =
        G3N.tg3n.lv_sub(es, bcon, Bk.Term.Prj{M}, 0n, sb)
      +hhdC = tg3mc.or_imp(STM.stm.AllLive(ss2), SG.tg5.Ef(M, 2n+n), SG.tg5.Ef(bcon, 1n+n), hE, hhd)
      k(hhdC, Inr{(stk, G3N.tg3n.mp(SG.tg5.Ef(M, 2n+n), SG.tg5.Ef(bcon, 1n+n), hE, ef))})

def tg3mc.lab_hw(q2: Bk.Quan, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +es: List<&2, SS.EnvItem>, +ss2: List<&2, STM.STM.Sc>, +next_p: Nat, +p_args: List<&2, El.Arg>,
  +mk: List<&2, Word(8n)>, +mh: Bk.Term, +mm: Bk.Term, +bcon: Bk.Term, +r: Nat, +s: Cg.Cg.Scrut, +nm: List<&2, Word(8n)>, +P: Bk.Term,
  +v: Bk.Term,
  +ev: {v == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{nm}, P} : Bk.Term},
  +hsv: {STM.stm.ScVal1(Hp.Cx.ds(x), s, tg3mc.gq(q2), P) == True{} : Bool},
  +hf: {Cg.Cg.nat_find_mat(Bk.Term.Mat{mk, mh, mm}, nm) == Some{bcon} : Maybe<&2, Bk.Term>},
  +sb: G3N.tg3n.Sub<bcon, Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}>,
  +hpo: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) == True{} : Bool},
  +hhd: {(El.Quan.live(q2) && STM.stm.AllLive(ss2)) || SG.tg5.Ef(Bk.Term.Mat{mk, mh, mm}, 2n+List.length(&2, STM.STM.Sc, ss2)) == True{} : Bool},
  hw1: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}, next_p, p_args, sbody,
    SE.se.ctx.self_k(ctx)),
  -G: Type,
  k: @+hhdC: {(El.Quan.live(tg3mc.gq(q2)) && STM.stm.AllLive(ss2)) || SG.tg5.Ef(bcon, 1n+List.length(&2, STM.STM.Sc, ss2)) == True{} : Bool} ->
    STM.stm.W2(Hp.Cx.ds(x), bcon, es, Con{STM.STM.Sc{s, tg3mc.gq(q2), P}, ss2}, next_p, p_args, sbody,
      SE.se.ctx.self_k(ctx)) -> G) -> G:
  match q2:
    case Bk.Quan.Q0{}:
      tg3mc.lab_hw.q0(x, meta, extra, ctx, sbody, fx, es, ss2, next_p, p_args, mk, mh, mm, bcon, r, s, nm, P, v, ev, hsv, hf, sb, hpo, hhd, hw1, G, k)
    case Bk.Quan.Q1{}:
      tg3mc.lab_hw.q1(x, meta, extra, ctx, sbody, fx, es, ss2, next_p, p_args, mk, mh, mm, bcon, r, s, nm, P, v, ev, hsv, hf, sb, hpo, hhd, hw1, G, k)
    case Bk.Quan.Q2{}:
      tg3mc.lab_hw.q2(x, meta, extra, ctx, sbody, fx, es, ss2, next_p, p_args, mk, mh, mm, bcon, r, s, nm, P, v, ev, hsv, hf, sb, hpo, hhd, hw1, G, k)

def tg3mc.true_at(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +h: {SS.ImgOK.fixed(g, x, meta, m) == True{} : Bool}) -> {SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})) == True{} : Bool}:
  +h25 = K.bool.and_l(SS.ImgOK.lab(g, x, meta, m, Mc.N.unit(), Pg.Program.name.unit()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.con(), Pg.Program.name.con()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()) && SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])) && SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)) && SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])) && SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])) && SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), SS.ImgOK.at(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), h)
  +h24 = K.bool.and_l(SS.ImgOK.lab(g, x, meta, m, Mc.N.unit(), Pg.Program.name.unit()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.con(), Pg.Program.name.con()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()) && SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])) && SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)) && SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])) && SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), h25)
  +h23 = K.bool.and_l(SS.ImgOK.lab(g, x, meta, m, Mc.N.unit(), Pg.Program.name.unit()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.con(), Pg.Program.name.con()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()) && SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])) && SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)) && SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), h24)
  +h22 = K.bool.and_l(SS.ImgOK.lab(g, x, meta, m, Mc.N.unit(), Pg.Program.name.unit()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.con(), Pg.Program.name.con()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()) && SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])) && SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)), SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), h23)
  +h21 = K.bool.and_l(SS.ImgOK.lab(g, x, meta, m, Mc.N.unit(), Pg.Program.name.unit()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.con(), Pg.Program.name.con()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()) && SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])) && SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)), h22)
  +h20 = K.bool.and_l(SS.ImgOK.lab(g, x, meta, m, Mc.N.unit(), Pg.Program.name.unit()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.con(), Pg.Program.name.con()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()) && SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])) && SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})), SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), h21)
  +h19 = K.bool.and_l(SS.ImgOK.lab(g, x, meta, m, Mc.N.unit(), Pg.Program.name.unit()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.con(), Pg.Program.name.con()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()) && SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])) && SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})), SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})), h20)
  K.bool.and_r(SS.ImgOK.lab(g, x, meta, m, Mc.N.unit(), Pg.Program.name.unit()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.con(), Pg.Program.name.con()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()) && SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])), SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})), h19)

def tg3mc.false_at(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +h: {SS.ImgOK.fixed(g, x, meta, m) == True{} : Bool}) -> {SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})) == True{} : Bool}:
  +h25 = K.bool.and_l(SS.ImgOK.lab(g, x, meta, m, Mc.N.unit(), Pg.Program.name.unit()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.con(), Pg.Program.name.con()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()) && SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])) && SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)) && SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])) && SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])) && SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), SS.ImgOK.at(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), h)
  +h24 = K.bool.and_l(SS.ImgOK.lab(g, x, meta, m, Mc.N.unit(), Pg.Program.name.unit()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.con(), Pg.Program.name.con()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()) && SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])) && SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)) && SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])) && SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), h25)
  +h23 = K.bool.and_l(SS.ImgOK.lab(g, x, meta, m, Mc.N.unit(), Pg.Program.name.unit()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.con(), Pg.Program.name.con()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()) && SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])) && SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)) && SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), h24)
  +h22 = K.bool.and_l(SS.ImgOK.lab(g, x, meta, m, Mc.N.unit(), Pg.Program.name.unit()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.con(), Pg.Program.name.con()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()) && SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])) && SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)), SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), h23)
  +h21 = K.bool.and_l(SS.ImgOK.lab(g, x, meta, m, Mc.N.unit(), Pg.Program.name.unit()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.con(), Pg.Program.name.con()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()) && SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])) && SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)), h22)
  +h20 = K.bool.and_l(SS.ImgOK.lab(g, x, meta, m, Mc.N.unit(), Pg.Program.name.unit()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.con(), Pg.Program.name.con()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()) && SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])) && SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})), SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), h21)
  K.bool.and_r(SS.ImgOK.lab(g, x, meta, m, Mc.N.unit(), Pg.Program.name.unit()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.con(), Pg.Program.name.con()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()) && SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])) && SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})), SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})), h20)

# a held word cell: its width and bits are valid, and its term is their V.word
def tg3mc.held_word(+x: Hp.Cx, +meta: Mc.Img.Trie, st: Cr.Cir.State, +c: U32, +v: Bk.Term, +mp: VM.MetaPrimOk(x, meta),
  +hh: {SS.V.held.at(x, meta, st, c, 0n, v) == True{} : Bool},
  +etg: {Hp.Tg(Lg.St.cells(st), c) == Mc.T.word() : U32}) ->
  {Hp.V.word.ok(Hp.Fd(2n, Lg.St.cells(st), c), Hp.Fd(3n, Lg.St.cells(st), c)) == True{} : Bool} &
  {v == Hp.V.word(U32.to_nat(Hp.Fd(2n, Lg.St.cells(st), c)), Hp.Fd(3n, Lg.St.cells(st), c)) : Bk.Term}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +Sm = VM.StripCells(cells)
      +g = U32.to_nat(next)
      +h1 = K.bool.and_l(Hp.V.is(SS.V.tm(g, x, meta, cells, c, 0n), v), Hp.V.rc(g, cells, c, 0n), hh)
      +is0 = VM.vm.v_tm.to_strip_is(g, x, meta, cells, c, 0n, v, mp, h1)
      +e0 = SP.sp.v_is_some(Hp.V.tm(g, x, Sm, c, 0n), v, is0)
      +etg0 : {Hp.Tg(Sm, c) == Mc.T.word() : U32} = Equal.trans(U32, Hp.Tg(Sm, c), Hp.Tg(cells, c), Mc.T.word(), VM.vm.strip_tg(cells, c), etg)
      +hnr : {U32.is_eq(Hp.Tg(cells, c), Mc.T.ref()) == False{} : Bool} =
        (%Equal.sym(U32, Hp.Tg(cells, c), Mc.T.word(), etg) : {U32.is_eq(_, Mc.T.ref()) == False{} : Bool}; {==})
      +hnf : {U32.is_eq(Hp.Tg(cells, c), Mc.K.free()) == False{} : Bool} =
        (%Equal.sym(U32, Hp.Tg(cells, c), Mc.T.word(), etg) : {U32.is_eq(_, Mc.K.free()) == False{} : Bool}; {==})
      +ef2 = VM.vm.strip_fd2(cells, c)
      +ef3 = VM.vm.strip_fd3_non_ref(cells, c, hnr, hnf)
      +W2 = Hp.Fd(2n, cells, c)
      +W3 = Hp.Fd(3n, cells, c)
      UP.up.pair_elim({Hp.V.word.ok(Hp.Fd(2n, Sm, c), Hp.Fd(3n, Sm, c)) == True{} : Bool},
        {v == Hp.V.word(U32.to_nat(Hp.Fd(2n, Sm, c)), Hp.Fd(3n, Sm, c)) : Bk.Term},
        {Hp.V.word.ok(W2, W3) == True{} : Bool} & {v == Hp.V.word(U32.to_nat(W2), W3) : Bk.Term},
        Hp.view.word(g, x, Sm, c, 0n, v, e0, etg0),
        +a => +b =>
          +a1 : {Hp.V.word.ok(W2, Hp.Fd(3n, Sm, c)) == True{} : Bool} = (%ef2 : {Hp.V.word.ok(_, Hp.Fd(3n, Sm, c)) == True{} : Bool}; a)
          +b1 : {v == Hp.V.word(U32.to_nat(W2), Hp.Fd(3n, Sm, c)) : Bk.Term} = (%ef2 : {v == Hp.V.word(U32.to_nat(_), Hp.Fd(3n, Sm, c)) : Bk.Term}; b)
          +a2 : {Hp.V.word.ok(W2, W3) == True{} : Bool} = (%ef3 : {Hp.V.word.ok(W2, _) == True{} : Bool}; a1)
          +b2 : {v == Hp.V.word(U32.to_nat(W2), W3) : Bk.Term} = (%ef3 : {v == Hp.V.word(U32.to_nat(W2), _) : Bk.Term}; b1)
          (a2, b2))

# the static cell of a bit: an image cell that holds the bit, with all its cells in
def tg3mc.bit_img(bb: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +hh: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool}) ->
  {Hp.V.img(x, Lg.St.cells(st), Bool.pick(U32, bb, Mc.I.true(), Mc.I.false())) &&
    SS.V.held.at(x, meta, st, Bool.pick(U32, bb, Mc.I.true(), Mc.I.false()), 0n, Pg.Program.bit(bb)) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Bool.pick(U32, bb, Mc.I.true(), Mc.I.false())), x, st, L) == True{} : Bool}:
  match bb:
    case True{}:
      SIR.sir.img.root(x, meta, nregs, st, L, rs, sp, fs, Mc.I.true(), Pg.Program.bit(True{}), hh,
        tg3mc.true_at(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(st),
          UR.ur.fixed(x, meta, Lg.St.cells(st), UR.ur.imgok(x, meta, nregs, st, UR.ur.fix(x, meta, nregs, st, L, rs, sp, fs, hh)))), {==})
    case False{}:
      SIR.sir.img.root(x, meta, nregs, st, L, rs, sp, fs, Mc.I.false(), Pg.Program.bit(False{}), hh,
        tg3mc.false_at(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(st),
          UR.ur.fixed(x, meta, Lg.St.cells(st), UR.ur.imgok(x, meta, nregs, st, UR.ur.fix(x, meta, nregs, st, L, rs, sp, fs, hh)))), {==})

def tg3mc.bit_vals(+ds: List<&2, Bk.Def>, b: Bool) -> {El.Eval.vals(ds, Pg.Program.bit(b), False{}) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def tg3mc.lv_drop(+lv: Bool, +va: Bool, +vb: Bool, +v2: Bool, +h: {lv && (va && (vb && v2)) == True{} : Bool}) ->
  {lv && (va && v2) == True{} : Bool}:
  +r1 = K.bool.and_r(lv, va && (vb && v2), h)
  K.bool.and_i(lv, va && v2, K.bool.and_l(lv, va && (vb && v2), h),
    K.bool.and_i(va, v2, K.bool.and_l(va, vb && v2, r1), K.bool.and_r(vb, v2, K.bool.and_r(va, vb && v2, r1))))

# a walk premise with a second cell scrutinee holds with a word_tail there (same args, fewer value facts)
def tg3mc.w2_wt(+ds: List<&2, Bk.Def>, +t: Bk.Term, +es: List<&2, SS.EnvItem>, +qa: Bk.Quan, +a: Bk.Term, +qb: Bk.Quan, +b: Bk.Term,
  +ss2: List<&2, STM.STM.Sc>, +next_p: Nat, +p_args: List<&2, El.Arg>, +sbody: Bk.Term, +sk: List<&2, Word(8n)>,
  +n1: Nat, +n2: Nat, +r: Nat, +sh: U32,
  hw: STM.stm.W2(ds, t, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{n1}, qa, a}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{n2}, qb, b}, ss2}}, next_p, p_args, sbody, sk)) ->
  STM.stm.W2(ds, t, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{n1}, qa, a}, Con{STM.STM.Sc{Cg.Cg.Scrut.word_tail{r, sh}, qb, b}, ss2}}, next_p, p_args, sbody, sk):
  match hw:
    case Inl{pr}:
      (h1, hl) = pr
      +S2 : List<&2, STM.STM.Sc> = Con{STM.STM.Sc{Cg.Cg.Scrut.cell{n1}, qa, a}, Con{STM.STM.Sc{Cg.Cg.Scrut.word_tail{r, sh}, qb, b}, ss2}}
      +hl2 : {SS.LiveVarsOk(es, t, 0n) && STM.stm.ScVals(ds, S2) == True{} : Bool} =
        tg3mc.lv_drop(SS.LiveVarsOk(es, t, 0n), STM.stm.ScVal1(ds, Cg.Cg.Scrut.cell{n1}, qa, a),
          STM.stm.ScVal1(ds, Cg.Cg.Scrut.cell{n2}, qb, b), STM.stm.ScVals(ds, ss2), hl)
      pr2 : Or(STM.stm.W(ds, t, es, S2, next_p, p_args, sbody), STM.stm.Fwd(ds, t, es, S2, next_p, p_args, sk)) &
        {SS.LiveVarsOk(es, t, 0n) && STM.stm.ScVals(ds, S2) == True{} : Bool} = (h1, hl2)
      Inl{pr2}
    case Inr{p}:
      Inr{p}

def tg3mc.word_s(+r: Nat, +nr: Nat, +sn: Cr.Cir.Stmt, +sc: Cr.Cir.Stmt) -> Cr.Cir.Stmt:
  Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(0)), sn,
    Mc.M.do([
      Mc.M.set(nr, Mc.M.pick(Mc.M.and(Mc.M.f(3n, Mc.M.g(r)), Mc.M.c(1)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))),
      sc]))

# a bit image cell lies in the bit roots
def tg3mc.bit_rt.b(bb: Bool, +st: Cr.Cir.State) ->
  {STM.stm.RtInB(SBR.sbr.Rts(), st, Bool.pick(U32, bb, Mc.I.true(), Mc.I.false())) == True{} : Bool}:
  match bb:
    case True{}:
      +g = U32.to_nat(Lg.St.next(st))
      +m = Lg.St.cells(st)
      +ST = SE.se.Sub(Hp.V.cells(g, m, Mc.I.true()), Hp.V.cells(g, m, Mc.I.true()))
      K.bool.or_l(ST, STM.stm.RtInB([Hp.Rt{Mc.I.false(), 0n, Pg.Program.bit(False{})}], st, Mc.I.true()),
        SE.se.sub.refl(Hp.V.cells(g, m, Mc.I.true())))
    case False{}:
      +g = U32.to_nat(Lg.St.next(st))
      +m = Lg.St.cells(st)
      +SF = SE.se.Sub(Hp.V.cells(g, m, Mc.I.false()), Hp.V.cells(g, m, Mc.I.false()))
      K.bool.or_r(SE.se.Sub(Hp.V.cells(g, m, Mc.I.false()), Hp.V.cells(g, m, Mc.I.true())),
        STM.stm.RtInB([Hp.Rt{Mc.I.false(), 0n, Pg.Program.bit(False{})}], st, Mc.I.false()),
        K.bool.or_l(SF, False{}, SE.se.sub.refl(Hp.V.cells(g, m, Mc.I.false()))))

# the bit cell of a WCon is a static image cell (I.true or I.false): its scrutinee root fact.
# Open: with the V7e ScRt1 (RtInB, or the unit cell) this is false; V7f (ScRt1 also takes I.true and
# I.false) makes it K.bool.or_r of an is_eq.
def tg3mc.bit_rt(+rs: List<&2, Hp.Rt>, +st: Cr.Cir.State, +n: Nat, +bb: Bool,
  +hc: {Lg.St.reg(st, n) == Bool.pick(U32, bb, Mc.I.true(), Mc.I.false()) : U32}) ->
  {STM.stm.ScRt1(Cg.Cg.Scrut.cell{n}, st, rs) == True{} : Bool}:
  (%Equal.sym(U32, Lg.St.reg(st, n), Bool.pick(U32, bb, Mc.I.true(), Mc.I.false()), hc) :
    {STM.stm.RtInB(rs, st, _) || STM.stm.StB(st, _) == True{} : Bool};
    K.bool.or_r(STM.stm.RtInB(rs, st, Bool.pick(U32, bb, Mc.I.true(), Mc.I.false())), STM.stm.StB(st, Bool.pick(U32, bb, Mc.I.true(), Mc.I.false())),
      K.bool.or_r(U32.is_eq(Bool.pick(U32, bb, Mc.I.true(), Mc.I.false()), Mc.I.lab(Mc.N.unit())),
        STM.stm.RtInB(SBR.sbr.Rts(), st, Bool.pick(U32, bb, Mc.I.true(), Mc.I.false())), tg3mc.bit_rt.b(bb, st))))

# a Bool selection, each side with its branch fact
def tg3mc.sel2(b: Bool, -P: Cr.Cir.Stmt -> Type, +e: Cr.Cir.Stmt, +t: Cr.Cir.Stmt,
  -T1: Type, -T2: Type, -T3: Type, -T4: Type, -T5: Type, a1: T1, a2: T2, a3: T3, a4: T4, a5: T5,
  ht: T1 -> T2 -> T3 -> T4 -> T5 -> {b == True{} : Bool} -> P(t), he: T1 -> T2 -> T3 -> T4 -> T5 -> {b == False{} : Bool} -> P(e)) ->
  P(Bool.pick(Cr.Cir.Stmt, U32.is_zero(Bool.to_u32(b)), e, t)):
  match b:
    case True{}:
      ht(a1, a2, a3, a4, a5, {==})
    case False{}:
      he(a1, a2, a3, a4, a5, {==})

# tg3n.b_lv, with a new true scrutinee value fact in front
def tg3mc.b_lv2(+lt: Bool, +la: Bool, +v1: Bool, +v2: Bool, +vs: Bool,
  +h: {Bool.or(Bool.not(lt), la) == True{} : Bool}, +h2: {v2 == True{} : Bool}) ->
  {Bool.or(Bool.not(lt && (v1 && vs)), la && (v2 && vs)) == True{} : Bool}:
  (%Equal.sym(Bool, v2, True{}, h2) : {Bool.or(Bool.not(lt && (v1 && vs)), la && (_ && vs)) == True{} : Bool};
    G3N.tg3n.b_lv(lt, la, v1, vs, h))

def tg3mc.sub_n(+a: Bk.Term, +t: Bk.Term, +sb: G3N.tg3n.Sub<a, t>, +ks: List<&2, List<&2, Word(8n)>>) ->
  {Bool.or(Bool.not(STM.stm.NamesOk(ks, t)), STM.stm.NamesOk(ks, a)) == True{} : Bool}:
  match sb:
    case G3N.tg3n.Sub{_, hn, _}:
      hn(ks)

def tg3mc.sub_z(+a: Bk.Term, +t: Bk.Term, +sb: G3N.tg3n.Sub<a, t>) ->
  {Nat.is_le(Pg.Term.size(a), Pg.Term.size(t)) == True{} : Bool}:
  match sb:
    case G3N.tg3n.Sub{_, _, hz}:
      hz

# a new cell scrutinee after one set: a held image cell
def tg3mc.kid_sc1(st: Cr.Cir.State, +x: Hp.Cx, +meta: Mc.Img.Trie, +ar: Nat, +nr2: Nat, +L: List<&2, U32>,
  +n1: Nat, +w1: U32, +qk: Bk.Quan, +a: Bk.Term,
  +herv: {SS.EnvRegValid(ar, nr2, n1) == True{} : Bool},
  +hlt: {Nat.is_lt(n1, Lg.St.nregs(st)) == True{} : Bool},
  +h3: {Hp.V.img(x, Lg.St.cells(st), w1) && SS.V.held.at(x, meta, st, w1, 0n, a) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), w1), x, st, L) == True{} : Bool}) ->
  {STM.stm.ScOk(x, meta, ar, nr2, Lg.St.set(st, n1, w1), L, Cg.Cg.Scrut.cell{n1}, qk, a) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +S : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
      +S1 = Lg.St.set(S, n1, w1)
      +g = U32.to_nat(next)
      +ps = Hp.V.cells(g, cells, w1)
      +P1 = Hp.V.img(x, cells, w1)
      +P2 = SS.V.held.at(x, meta, S, w1, 0n, a)
      +P3 = Hp.V.all.in(ps, x, S, L)
      +hp12 = K.bool.and_l(P1 && P2, P3, h3)
      +t1 : {Hp.V.in(x, S1, L, w1) == True{} : Bool} = K.bool.or_r(K.Mem(L, w1), Hp.V.img(x, cells, w1), K.bool.and_l(P1, P2, hp12))
      +t2 : {SS.V.held.at(x, meta, S1, w1, 0n, a) == True{} : Bool} = K.bool.and_r(P1, P2, hp12)
      +t3 : {Hp.V.all.in(ps, x, S1, L) == True{} : Bool} = TG3P.tg3p.allin_set(S, ps, x, n1, w1, L, K.bool.and_r(P1 && P2, P3, h3))
      +A = SS.EnvRegValid(ar, nr2, n1)
      +body : {A && Hp.V.in(x, S1, L, w1) && SS.V.held.at(x, meta, S1, w1, 0n, a) && Hp.V.all.in(Hp.V.cells(g, cells, w1), x, S1, L) == True{} : Bool} =
        K.bool.and_i(A && Hp.V.in(x, S1, L, w1) && SS.V.held.at(x, meta, S1, w1, 0n, a), Hp.V.all.in(ps, x, S1, L),
          K.bool.and_i(A && Hp.V.in(x, S1, L, w1), SS.V.held.at(x, meta, S1, w1, 0n, a),
            K.bool.and_i(A, Hp.V.in(x, S1, L, w1), herv, t1), t2), t3)
      +hc : {Lg.St.reg(S1, n1) == w1 : U32} = SE.se.tr.st_set_reg_hit(S, n1, w1, hlt)
      %Equal.sym(U32, Lg.St.reg(S1, n1), w1, hc) :
        {A && Hp.V.in(x, S1, L, _) && SS.V.held.at(x, meta, S1, _, 0n, a) && Hp.V.all.in(Hp.V.cells(g, cells, _), x, S1, L) == True{} : Bool}
      body

# the WNil arm: the word is empty, the arm runs on ()
def tg3mc.word.nil(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat, +mk: List<&2, Word(8n)>, +mh: Bk.Term, +mm: Bk.Term, +bnil: Bk.Term,
  +hfind: {Cg.Cg.nat_find_mat(Bk.Term.Mat{mk, mh, mm}, Pg.Program.name.wnil()) == Some{bnil} : Maybe<&2, Bk.Term>},
  +sn: Cr.Cir.Stmt, +mrn: Nat, +uln: Bool, +mrc: Nat,
  hn: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.unit{}, scruts}, owned, next_p, nr,
    bnil, sn, mrn, uln, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +q2: Bk.Quan, +v: Bk.Term, +ss2: List<&2, STM.STM.Sc>,
  +escr2: {STM.stm.scs(ss2) == scruts : List<&2, Cg.Cg.Scrut>},
  +hpre1: {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrn, Cg.Cg.nat_max(mrc, 1n+nr)), next_p, loop_in, st, L, es,
    Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}) == True{} : Bool},
  +hhd1: {(El.Quan.live(q2) && STM.stm.AllLive(ss2)) || SG.tg5.Ef(Bk.Term.Mat{mk, mh, mm}, 2n+List.length(&2, STM.STM.Sc, ss2)) == True{} : Bool},
  hw1: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}, next_p, p_args, sbody,
    SE.se.ctx.self_k(ctx)),
  hER: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, bd),
  +ev0: {v == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wnil()}, Bk.Term.Lab{Pg.Program.name.unit()}} : Bk.Term},
  +hpo: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) == True{} : Bool},
  +hmr: {Nat.is_le(Cg.Cg.nat_max(mrn, Cg.Cg.nat_max(mrc, 1n+nr)), nregs) == True{} : Bool},
  +hss: {STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}) == True{} : Bool},
  +hsr: {STM.stm.ScRt(Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}, st, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hlv: {(SS.LiveVarsOk(es, Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2})) ||
    SG.tg5.Ef(Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2})) == True{} : Bool},
  +hnm: {STM.stm.NamesOk(Hp.Cx.ks(x), Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}) == True{} : Bool},
  +hsg: {SG.tg5.Sg(Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}), SS.ArgsDrop(next_p, p_args)) ||
    Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p) == True{} : Bool}
) -> SS.Exec(x, bd, R.Funcs(extra), sn, st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), uln, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  +ar = Cg.Cg.ctx.arity(ctx)
  +ds = Hp.Cx.ds(x)
  +ks = Hp.Cx.ks(x)
  +funcs = R.Funcs(extra)
  +M : Bk.Term = Bk.Term.Mat{mk, mh, mm}
  +t : Bk.Term = Bk.Term.Prj{M}
  +n = List.length(&2, STM.STM.Sc, ss2)
  +ps = SS.ArgsDrop(next_p, p_args)
  +mr = Cg.Cg.nat_max(mrn, Cg.Cg.nat_max(mrc, 1n+nr))
  +qC = tg3mc.gq(q2)
  +UL : Bk.Term = Bk.Term.Lab{Pg.Program.name.unit()}
  +ssN : List<&2, STM.STM.Sc> = Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, qC, UL}, ss2}
  +ss0 : List<&2, STM.STM.Sc> = Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}
  +sbN = G3N.tg3n.sub_trans(bnil, M, t, G3N.tg3n.find_sub(M, Pg.Program.name.wnil(), bnil, hfind), G3N.tg3n.sub_prj(M))
  Gx : Type = SS.Exec(x, bd, funcs, sn, st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), ar, SE.se.ctx.qmask(ctx), uln, loop_in, st, p_args, rs_caller, sp, fs, bd, st2))
  tg3mc.lab_hw(q2, x, meta, extra, ctx, sbody, fx, es, ss2, next_p, p_args, mk, mh, mm, bnil, r, Cg.Cg.Scrut.unit{}, Pg.Program.name.wnil(), UL, v,
    ev0, {==}, hfind, sbN, hpo, hhd1, hw1, Gx,
    +hhdC => hwN =>
      +hmrn = SE.se.nat_max_le_l(mrn, Cg.Cg.nat_max(mrc, 1n+nr), nregs, hmr)
      +hss2 = K.bool.and_r(STM.stm.ScOk(x, meta, ar, nr, st, L, Cg.Cg.Scrut.cell{r}, q2, v), STM.stm.ScsOk(x, meta, ar, nr, st, L, ss2), hss)
      +hssN : {STM.stm.ScsOk(x, meta, ar, nr, st, L, ssN) == True{} : Bool} =
        K.bool.and_i(STM.stm.ScOk(x, meta, ar, nr, st, L, Cg.Cg.Scrut.unit{}, qC, UL), STM.stm.ScsOk(x, meta, ar, nr, st, L, ss2),
          K.bool.and_i(C.Term.is_eq(UL, UL), El.Quan.live(qC), C.term.is_eq_refl(UL), tg3mc.gq_live(q2)), hss2)
      +R0 = SX.sx.Roots(st, os, p_args, rs_caller)
      +hsrN : {STM.stm.ScRt(ssN, st, R0) == True{} : Bool} =
        K.bool.and_r(STM.stm.ScRt1(Cg.Cg.Scrut.cell{r}, st, R0), STM.stm.ScRt(ss2, st, R0), hsr)
      +LV0 = SS.LiveVarsOk(es, t, 0n)
      +LVN0 = SS.LiveVarsOk(es, bnil, 0n)
      +V1 = STM.stm.ScVal1(ds, Cg.Cg.Scrut.cell{r}, q2, v)
      +VS = STM.stm.ScVals(ds, ss2)
      +LVP = LV0 && (V1 && VS)
      +LVN = LVN0 && VS
      +hlvi = G3N.tg3n.b_lv(LV0, LVN0, V1, VS, G3N.tg3n.lv_sub(es, bnil, t, 0n, sbN))
      +EP = SG.tg5.Ef(t, 1n+n)
      +EN = SG.tg5.Ef(bnil, 1n+n)
      +hie = G3N.tg3n.imp_trans(EP, SG.tg5.Ef(M, 2n+n), EN, G3N.tg3n.pp_prj(True{}, M, n, ps),
        G3N.tg3n.find_p(M, Pg.Program.name.wnil(), bnil, hfind, True{}, 1n+n, ps))
      +hlvN = G3N.tg3n.mp(LVP || EP, LVN || EN, G3N.tg3n.b_lvef(LVP, LVN, EP, EN, hlvi, hie), hlv)
      +hnmN = G3N.tg3n.mp(STM.stm.NamesOk(ks, t), STM.stm.NamesOk(ks, bnil), tg3mc.sub_n(bnil, t, sbN, ks), hnm)
      +SP0 = SG.tg5.Sg(t, 1n+n, ps)
      +SN0 = SG.tg5.Sg(bnil, 1n+n, ps)
      +hsi = G3N.tg3n.imp_trans(SP0, SG.tg5.Sg(M, 2n+n, ps), SN0, G3N.tg3n.pp_prj(False{}, M, n, ps),
        G3N.tg3n.find_p(M, Pg.Program.name.wnil(), bnil, hfind, False{}, 1n+n, ps))
      +hsgN = G3N.tg3n.mp(SP0 || Nat.is_le(ar, next_p), SN0 || Nat.is_le(ar, next_p), G3N.tg3n.b_orx(SP0, SN0, Nat.is_le(ar, next_p), hsi), hsg)
      +hpreN = G3N.tg3n.pre_swap(x, meta, nregs, ctx, nr, mr, mrn, next_p, loop_in, st, L, es, ss0, ssN, os, p_args, rs_caller, sp, fs, bd,
        t, bnil, hpre1, hmrn, hssN, hlvN, hnmN, hsgN, hsrN)
      herN = G2.tg2.eroom_le(L, t, bnil, bd, tg3mc.sub_z(bnil, t, sbN), her)
      +escrN : {STM.stm.scs(ssN) == Con{Cg.Cg.Scrut.unit{}, scruts} : List<&2, Cg.Cg.Scrut>} =
        Equal.cong(List<&2, Cg.Cg.Scrut>, List<&2, Cg.Cg.Scrut>, z => Con{Cg.Cg.Scrut.unit{}, z}, STM.stm.scs(ss2), scruts, escr2)
      hn(st, L, es, ssN, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, escrN, eown, hpreN, hhdC, hwN, hER, tb, hfr, herN))

# the WCon arm: the bit register set to its image cell, the arm runs on (bit, tail)
def tg3mc.word.cons(st: Cr.Cir.State,
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat, +mk: List<&2, Word(8n)>, +mh: Bk.Term, +mm: Bk.Term, +bcon2: Bk.Term,
  +hfind: {Cg.Cg.nat_find_mat(Bk.Term.Mat{mk, mh, mm}, Pg.Program.name.wcon()) == Some{Bk.Term.Prj{bcon2}} : Maybe<&2, Bk.Term>},
  +mrn: Nat, +sc: Cr.Cir.Stmt, +mrc: Nat, +ulc: Bool,
  hc: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{nr}, Con{Cg.Cg.Scrut.word_tail{r, 1}, scruts}},
    owned, next_p, 1n+nr, bcon2, sc, mrc, ulc, False{}),
  +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +q2: Bk.Quan, +v: Bk.Term, +ss2: List<&2, STM.STM.Sc>,
  +escr2: {STM.stm.scs(ss2) == scruts : List<&2, Cg.Cg.Scrut>},
  +hpre1: {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrn, Cg.Cg.nat_max(mrc, 1n+nr)), next_p, loop_in, st, L, es,
    Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}) == True{} : Bool},
  +hhd1: {(El.Quan.live(q2) && STM.stm.AllLive(ss2)) || SG.tg5.Ef(Bk.Term.Mat{mk, mh, mm}, 2n+List.length(&2, STM.STM.Sc, ss2)) == True{} : Bool},
  hw1: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}, next_p, p_args, sbody,
    SE.se.ctx.self_k(ctx)),
  hER: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, bd),
  +rsH: List<&2, Hp.Rt>,
  +hh: {SS.CgH(x, meta, nregs, st, L, rsH, sp, fs, []) == True{} : Bool},
  +hheld: {SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, v) == True{} : Bool},
  +hreg: {Lg.Reg(st, r) == Some{Lg.St.reg(st, r)} : Maybe<&2, U32>},
  +hic: {Lg.St.is_cell(st, Lg.St.reg(st, r)) == True{} : Bool},
  +hrlt: {Nat.is_lt(r, nr) == True{} : Bool},
  +hn: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +hmr: {Nat.is_le(Cg.Cg.nat_max(mrn, Cg.Cg.nat_max(mrc, 1n+nr)), nregs) == True{} : Bool},
  +har: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) == True{} : Bool},
  +hpo: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) == True{} : Bool},
  +hos: {SS.OwnedOk(Cg.Cg.ctx.arity(ctx), nr, os) == True{} : Bool},
  +hR1: {STM.stm.RtInB(SX.sx.Roots(st, os, p_args, rs_caller), st, Lg.St.reg(st, r)) ||
    U32.is_eq(Lg.St.reg(st, r), Mc.I.lab(Mc.N.unit())) == True{} : Bool},
  +herv: {SS.EnvRegValid(Cg.Cg.ctx.arity(ctx), nr, r) == True{} : Bool},
  +hin: {Hp.V.in(x, st, L, Lg.St.reg(st, r)) == True{} : Bool},
  +etg: {Hp.Tg(Lg.St.cells(st), Lg.St.reg(st, r)) == Mc.T.word() : U32},
  +hwo: {Hp.V.word.ok(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), Hp.Fd(3n, Lg.St.cells(st), Lg.St.reg(st, r))) == True{} : Bool},
  +hnz: {U32.is_zero(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r))) == False{} : Bool},
  +ev1: {v == Hp.V.word(1n+U32.to_nat(U32.sub(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)), 1)), Hp.Fd(3n, Lg.St.cells(st), Lg.St.reg(st, r))) : Bk.Term},
  +hss: {STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}) == True{} : Bool},
  +hlv: {(SS.LiveVarsOk(es, Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2})) ||
    SG.tg5.Ef(Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2})) == True{} : Bool},
  +hnm: {STM.stm.NamesOk(Hp.Cx.ks(x), Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}) == True{} : Bool},
  +hsg: {SG.tg5.Sg(Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}), SS.ArgsDrop(next_p, p_args)) ||
    Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p) == True{} : Bool}
) -> SS.Exec(x, bd, R.Funcs(extra),
    Mc.M.do([Mc.M.set(nr, Mc.M.pick(Mc.M.and(Mc.M.f(3n, Mc.M.g(r)), Mc.M.c(1)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))), sc]), st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulc, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +S : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
      +ar = Cg.Cg.ctx.arity(ctx)
      +sk = SE.se.ctx.self_k(ctx)
      +qm = SE.se.ctx.qmask(ctx)
      +ds = Hp.Cx.ds(x)
      +ks = Hp.Cx.ks(x)
      +funcs = R.Funcs(extra)
      +M : Bk.Term = Bk.Term.Mat{mk, mh, mm}
      +t : Bk.Term = Bk.Term.Prj{M}
      Q : Cr.Cir.State -> Type = st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, ulc, loop_in, S, p_args, rs_caller, sp, fs, bd, st2)
      +mr = Cg.Cg.nat_max(mrn, Cg.Cg.nat_max(mrc, 1n+nr))
      +c = Lg.St.reg(S, r)
      +W2 = Hp.Fd(2n, cells, c)
      +W3 = Hp.Fd(3n, cells, c)
      +p = U32.to_nat(U32.sub(W2, 1))
      +bb = U32.is_ne(U32.and(W3, 1), 0)
      +cb = Bool.pick(U32, bb, Mc.I.true(), Mc.I.false())
      +B : Bk.Term = Pg.Program.bit(bb)
      +T : Bk.Term = Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.word(p, U32.shrn(W3, 1n)), Bk.Term.Lab{Pg.Program.name.unit()}}
      +P : Bk.Term = Bk.Term.Tup{Bk.Quan.Q1{}, B, T}
      +S1 = Lg.St.set(S, nr, cb)
      +qC = tg3mc.gq(q2)
      +qa = TG3P.tg3p.fq(Bk.Quan.Q1{}, qC)
      +ssW : List<&2, STM.STM.Sc> = Con{STM.STM.Sc{Cg.Cg.Scrut.cell{nr}, qa, B}, Con{STM.STM.Sc{Cg.Cg.Scrut.word_tail{r, 1}, qC, T}, ss2}}
      +ss0 : List<&2, STM.STM.Sc> = Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}
      +n = List.length(&2, STM.STM.Sc, ss2)
      +ps = SS.ArgsDrop(next_p, p_args)
      +F0 = Cg.Cg.r.first(ar)
      +hmr2 = SE.se.nat_max_le_r(mrn, Cg.Cg.nat_max(mrc, 1n+nr), nregs, hmr)
      +hmrc = SE.se.nat_max_le_l(mrc, 1n+nr, nregs, hmr2)
      +hnr1 = SE.se.nat_max_le_r(mrc, 1n+nr, nregs, hmr2)
      +hk1lt : {Nat.is_lt(nr, nregs) == True{} : Bool} = SE.se.nat_lt_of_succ_le(nr, nregs, hnr1)
      +hltS : {Nat.is_lt(nr, Lg.St.nregs(S)) == True{} : Bool} = SE.se.nat_lt_via(nr, nregs, Lg.St.nregs(S), hk1lt, hn)
      +hne_r : {Nat.is_eq(nr, r) == False{} : Bool} = SE.se.nat_ne_gt(nr, r, hrlt)
      +hle1 : {Nat.is_le(nr, 1n+nr) == True{} : Bool} = SE.se.nat_le_succ_r(nr, nr, SE.se.nat_le_refl(nr))
      +ev2 : {v == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, P} : Bk.Term} = ev1
      +htup : {STM.stm.is_tup(v) == True{} : Bool} =
        (%Equal.sym(Bk.Term, v, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, P}, ev2) : {STM.stm.is_tup(_) == True{} : Bool}; {==})
      +R0 = SX.sx.Roots(S, os, p_args, rs_caller)
      +hR = STM.stm.rtinb_tup(STM.stm.RtInB(R0, S, c), R0, S, c, v, x, meta, nregs, L, rsH, sp, fs, hh, hheld, htup,
        SX.sx.vm.mp(x, meta, S, STM.stm.pre_vm(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrn, Cg.Cg.nat_max(mrc, 1n+nr)), next_p, loop_in, S, L, es,
          Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, hpre1)),
        (%Equal.sym(Bk.Term, v, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()}, P}, ev2) : {SBR.sbr.BS(_) == False{} : Bool}; {==}), {==}, hR1)
      +sbP = G3N.tg3n.sub_trans(Bk.Term.Prj{bcon2}, M, t, G3N.tg3n.find_sub(M, Pg.Program.name.wcon(), Bk.Term.Prj{bcon2}, hfind), G3N.tg3n.sub_prj(M))
      +sbW = G3N.tg3n.sub_trans(bcon2, Bk.Term.Prj{bcon2}, t, G3N.tg3n.sub_prj(bcon2), sbP)
      +hvP : {El.Eval.vals(ds, P, False{}) == True{} : Bool} = UP.up.word_vals(ds, 1n+p, W3)
      +hsv : {STM.stm.ScVal1(ds, Cg.Cg.Scrut.cell{r}, qC, P) == True{} : Bool} = K.bool.or_r(Bool.not(El.Quan.live(qC)), El.Eval.vals(ds, P, False{}), hvP)
      Gx : Type = SS.Exec(x, bd, funcs,
        Mc.M.do([Mc.M.set(nr, Mc.M.pick(Mc.M.and(Mc.M.f(3n, Mc.M.g(r)), Mc.M.c(1)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))), sc]), S, Q)
      tg3mc.lab_hw(q2, x, meta, extra, ctx, sbody, fx, es, ss2, next_p, p_args, mk, mh, mm, Bk.Term.Prj{bcon2}, r, Cg.Cg.Scrut.cell{r},
        Pg.Program.name.wcon(), P, v, ev2, hsv, hfind, sbP, hpo, hhd1, hw1, Gx,
        +hhdC => hwC =>
          +EW = SG.tg5.Ef(bcon2, 2n+n)
          +hhdW0 : {(El.Quan.live(qC) && STM.stm.AllLive(ss2)) || EW == True{} : Bool} =
            tg3mc.or_imp(El.Quan.live(qC) && STM.stm.AllLive(ss2), SG.tg5.Ef(Bk.Term.Prj{bcon2}, 1n+n), EW, G3N.tg3n.pp_prj(True{}, bcon2, n, ps), hhdC)
          hwP = TG3P.tg3p.hw2(qC, x, meta, extra, ctx, sbody, es, ss2, next_p, p_args, bcon2, r, nr, P, Bk.Quan.Q1{}, B, T, hwC, fx,
            {==}, {==}, hpo, hhdW0)
          hwW = tg3mc.w2_wt(ds, bcon2, es, qa, B, qC, T, ss2, next_p, p_args, sbody, sk, nr, 1n+nr, r, 1, hwP)
          +hhdW = TG3P.tg3p.hd2(qC, Bk.Quan.Q1{}, STM.stm.AllLive(ss2), EW, {==}, hhdW0)
          +P1 = TG3P.tg3p.pre_set(x, meta, nregs, ctx, nr, mr, mr, next_p, loop_in, S, L, es, ss0, os, p_args, rs_caller, sp, fs, bd,
            t, nr, cb, SE.se.nat_le_refl(nr), hk1lt, hmr, hpre1)
          +hss2 = K.bool.and_r(STM.stm.ScOk(x, meta, ar, 1n+nr, S1, L, Cg.Cg.Scrut.cell{r}, q2, v), STM.stm.ScsOk(x, meta, ar, 1n+nr, S1, L, ss2),
            tg3mc.pre_ss(x, meta, nregs, ctx, 1n+nr, mr, next_p, loop_in, S1, L, es, ss0, os, p_args, rs_caller, sp, fs, bd, t, P1))
          +herv1 : {SS.EnvRegValid(ar, 1n+nr, nr) == True{} : Bool} =
            K.bool.or_r(Nat.is_lt(nr, ar), Nat.is_le(F0, nr) && Nat.is_lt(nr, 1n+nr), K.bool.and_i(Nat.is_le(F0, nr), Nat.is_lt(nr, 1n+nr), har, SX.sx.nat.lt_succ(nr)))
          +scB = tg3mc.kid_sc1(S, x, meta, ar, 1n+nr, L, nr, cb, qa, B, herv1, hltS, tg3mc.bit_img(bb, x, meta, nregs, S, L, rsH, sp, fs, hh))
          +hteq : {U32.is_eq(Hp.Tg(cells, c), Mc.T.word()) == True{} : Bool} =
            (%Equal.sym(U32, Hp.Tg(cells, c), Mc.T.word(), etg) : {U32.is_eq(_, Mc.T.word()) == True{} : Bool}; {==})
          +hge1 = VM.vm.u32_nz_to_ge1(W2, (%Equal.sym(Bool, U32.is_zero(W2), False{}, hnz) : {Bool.not(_) == True{} : Bool}; {==}))
          +a1 = SS.EnvRegValid(ar, nr, r)
          +a2 = Hp.V.in(x, S, L, c)
          +a3 = U32.is_eq(Hp.Tg(cells, c), Mc.T.word())
          +a4 = Hp.V.word.ok(W2, W3)
          +a5 = U32.is_le(1, W2)
          +a6 = C.Term.is_eq(T, Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.word(U32.to_nat(U32.sub(W2, 1)), U32.shrn(W3, U32.to_nat(1))), Bk.Term.Lab{Pg.Program.name.unit()}})
          +h6 : {a6 == True{} : Bool} = C.term.is_eq_refl(T)
          +svo : {SS.ScrutValOk(x, meta, ar, nr, S, L, Cg.Cg.Scrut.word_tail{r, 1}, T) == True{} : Bool} =
            K.bool.and_i(a1 && a2 && a3 && a4 && a5, a6, K.bool.and_i(a1 && a2 && a3 && a4, a5, K.bool.and_i(a1 && a2 && a3, a4,
              K.bool.and_i(a1 && a2, a3, K.bool.and_i(a1, a2, herv, hin), hteq), hwo), hge1), h6)
          +swt = K.bool.and_i(SS.ScrutValOk(x, meta, ar, nr, S, L, Cg.Cg.Scrut.word_tail{r, 1}, T), El.Quan.live(qC), svo, tg3mc.gq_live(q2))
          +swt1 = TG3P.tg3p.sc_set(Cg.Cg.Scrut.word_tail{r, 1}, qC, T, x, meta, ar, nr, 1n+nr, S, L, nr, cb, har, SE.se.nat_le_refl(nr), hle1, swt)
          +OW = STM.stm.ScOk(x, meta, ar, 1n+nr, S1, L, Cg.Cg.Scrut.word_tail{r, 1}, qC, T)
          +OS = STM.stm.ScsOk(x, meta, ar, 1n+nr, S1, L, ss2)
          +hssW : {STM.stm.ScsOk(x, meta, ar, 1n+nr, S1, L, ssW) == True{} : Bool} =
            K.bool.and_i(STM.stm.ScOk(x, meta, ar, 1n+nr, S1, L, Cg.Cg.Scrut.cell{nr}, qa, B), OW && OS, scB, K.bool.and_i(OW, OS, swt1, hss2))
          +len = List.length(&2, El.Arg, p_args)
          +hpl = K.bool.and_l(Nat.is_eq(len, ar), SS.ArgsMatchMask(ds, p_args, qm, 0n), hpo)
          +R1 = SX.sx.Roots(S1, os, p_args, rs_caller)
          +eR : {R1 == R0 : List<&2, Hp.Rt>} = TG3P.tg3p.roots_set(S, nr, cb, ar, nr, os, p_args, rs_caller, har, SE.se.nat_le_refl(nr), hos, hpl)
          +hcB : {Lg.St.reg(S1, nr) == cb : U32} = SE.se.tr.st_set_reg_hit(S, nr, cb, hltS)
          +hrB = tg3mc.bit_rt(R1, S1, nr, bb, hcB)
          +ecr : {Lg.St.reg(S1, r) == c : U32} = SE.se.tr.st_set_reg_miss(S, nr, r, cb, hne_r)
          +bW = TG3P.tg3p.rtinb_set(S, R0, c, nr, cb, hR)
          +hrW : {STM.stm.RtInB(R1, S1, Lg.St.reg(S1, r)) == True{} : Bool} =
            (%Equal.sym(U32, Lg.St.reg(S1, r), c, ecr) : {STM.stm.RtInB(R1, S1, _) == True{} : Bool};
              (%Equal.sym(List<&2, Hp.Rt>, R1, R0, eR) : {STM.stm.RtInB(_, S1, c) == True{} : Bool}; bW))
          +hrt2 = K.bool.and_r(STM.stm.ScRt1(Cg.Cg.Scrut.cell{r}, S1, R1), STM.stm.ScRt(ss2, S1, R1),
            tg3mc.pre_rt(x, meta, nregs, ctx, 1n+nr, mr, next_p, loop_in, S1, L, es, ss0, os, p_args, rs_caller, sp, fs, bd, t, P1))
          +hsrW : {STM.stm.ScRt(ssW, S1, R1) == True{} : Bool} =
            K.bool.and_i(STM.stm.ScRt1(Cg.Cg.Scrut.cell{nr}, S1, R1), STM.stm.RtInB(R1, S1, Lg.St.reg(S1, r)) && STM.stm.ScRt(ss2, S1, R1), hrB,
              K.bool.and_i(STM.stm.RtInB(R1, S1, Lg.St.reg(S1, r)), STM.stm.ScRt(ss2, S1, R1), hrW, hrt2))
          +LV0 = SS.LiveVarsOk(es, t, 0n)
          +LVW0 = SS.LiveVarsOk(es, bcon2, 0n)
          +V1 = STM.stm.ScVal1(ds, Cg.Cg.Scrut.cell{r}, q2, v)
          +VB = STM.stm.ScVal1(ds, Cg.Cg.Scrut.cell{nr}, qa, B)
          +VS = STM.stm.ScVals(ds, ss2)
          +hVB : {VB == True{} : Bool} = K.bool.or_r(Bool.not(El.Quan.live(qa)), El.Eval.vals(ds, B, False{}), tg3mc.bit_vals(ds, bb))
          +hlvi = tg3mc.b_lv2(LV0, LVW0, V1, VB, VS, G3N.tg3n.lv_sub(es, bcon2, t, 0n, sbW), hVB)
          +LVP = LV0 && (V1 && VS)
          +LVW = LVW0 && (VB && VS)
          +EP = SG.tg5.Ef(t, 1n+n)
          +hie = G3N.tg3n.imp_trans(EP, SG.tg5.Ef(M, 2n+n), EW, G3N.tg3n.pp_prj(True{}, M, n, ps),
            G3N.tg3n.imp_trans(SG.tg5.Ef(M, 2n+n), SG.tg5.Ef(Bk.Term.Prj{bcon2}, 1n+n), EW,
              G3N.tg3n.find_p(M, Pg.Program.name.wcon(), Bk.Term.Prj{bcon2}, hfind, True{}, 1n+n, ps),
              G3N.tg3n.pp_prj(True{}, bcon2, n, ps)))
          +hlvW = G3N.tg3n.mp(LVP || EP, LVW || EW, G3N.tg3n.b_lvef(LVP, LVW, EP, EW, hlvi, hie), hlv)
          +hnmW = G3N.tg3n.mp(STM.stm.NamesOk(ks, t), STM.stm.NamesOk(ks, bcon2), tg3mc.sub_n(bcon2, t, sbW, ks), hnm)
          +SP0 = SG.tg5.Sg(t, 1n+n, ps)
          +SW0 = SG.tg5.Sg(bcon2, 2n+n, ps)
          +hsi = G3N.tg3n.imp_trans(SP0, SG.tg5.Sg(M, 2n+n, ps), SW0, G3N.tg3n.pp_prj(False{}, M, n, ps),
            G3N.tg3n.imp_trans(SG.tg5.Sg(M, 2n+n, ps), SG.tg5.Sg(Bk.Term.Prj{bcon2}, 1n+n, ps), SW0,
              G3N.tg3n.find_p(M, Pg.Program.name.wcon(), Bk.Term.Prj{bcon2}, hfind, False{}, 1n+n, ps),
              G3N.tg3n.pp_prj(False{}, bcon2, n, ps)))
          +hsgW = G3N.tg3n.mp(SP0 || Nat.is_le(ar, next_p), SW0 || Nat.is_le(ar, next_p), G3N.tg3n.b_orx(SP0, SW0, Nat.is_le(ar, next_p), hsi), hsg)
          +hpreW = G3N.tg3n.pre_swap(x, meta, nregs, ctx, 1n+nr, mr, mrc, next_p, loop_in, S1, L, es, ss0, ssW, os, p_args, rs_caller, sp, fs, bd,
            t, bcon2, P1, hmrc, hssW, hlvW, hnmW, hsgW, hsrW)
          hER1 = TG3P.tg3p.er_pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, S, L, es, ss0, os, p_args, rs_caller, sp, fs, bd,
            t, nr, cb, SE.se.nat_le_refl(nr), hpre1, hER)
          herW = G2.tg2.eroom_le(L, t, bcon2, bd, tg3mc.sub_z(bcon2, t, sbW), her)
          +escrW : {STM.stm.scs(ssW) == Con{Cg.Cg.Scrut.cell{nr}, Con{Cg.Cg.Scrut.word_tail{r, 1}, scruts}} : List<&2, Cg.Cg.Scrut>} =
            Equal.cong(List<&2, Cg.Cg.Scrut>, List<&2, Cg.Cg.Scrut>, z => Con{Cg.Cg.Scrut.cell{nr}, Con{Cg.Cg.Scrut.word_tail{r, 1}, z}},
              STM.stm.scs(ss2), scruts, escr2)
          E2 = hc(S1, L, es, ssW, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, escrW, eown, hpreW, hhdW, hwW, hER1, tb, hfr, herW)
          +el = K.nat.is_eq_ok(len, ar, hpl)
          +hlen0 : {Nat.is_le(len, nr) == True{} : Bool} =
            (%Equal.sym(Nat, len, ar, el) : {Nat.is_le(_, nr) == True{} : Bool};
              SE.se.nat_le_trans(ar, F0, nr, SE.se.nat_le_add_l(7n, ar), har))
          Q1 : Cr.Cir.State -> Type = st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, ulc, loop_in, S1, p_args, rs_caller, sp, fs, bd, st2)
          +nop : Cr.Cir.Stmt = Cr.Cir.Stmt.nop{}
          E3 : SS.Exec(x, bd, funcs, Cr.Cir.Stmt.seq{sc, nop}, S1, Q) =
            ST.st.exec.seq(x, bd, funcs, sc, nop, S1, Q,
              ST.st.exec.wk(x, bd, funcs, sc, S1, Q1, s4 => SS.Exec(x, bd, funcs, nop, s4, Q),
                +s4 => hp => ST.st.exec.nop(x, bd, funcs, s4, Q,
                  TG3P.tg3p.post_set(x, meta, nregs, sk, ar, qm, ulc, loop_in, S, nr, cb, p_args, rs_caller, sp, fs, bd, s4, hlen0, hp)),
                E2))
          +gr = Mc.M.g(r)
          +eA = UP.up.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.f(3n, gr), Mc.M.c(1), S, W3, 1, UP.up.eval_field(True{}, 3n, gr, S, c, hreg, hic), {==})
          +eB : {Cr.Cir.eval.in(True{}, Mc.M.and(Mc.M.f(3n, gr), Mc.M.c(1)), S) == Some{Bool.to_u32(bb)} : Maybe<&2, U32>} =
            Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.and(Mc.M.f(3n, gr), Mc.M.c(1)), S), Some{U32.and(W3, 1)}, Some{Bool.to_u32(bb)}, eA,
              Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.and(W3, 1), Bool.to_u32(bb), UP.up.u32_and1_bit(W3)))
          +pkE = Mc.M.pick(Mc.M.and(Mc.M.f(3n, gr), Mc.M.c(1)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))
          +ePk = SP.sp.eval_pick(Mc.M.and(Mc.M.f(3n, gr), Mc.M.c(1)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()), S, bb, Mc.I.true(), Mc.I.false(),
            eB, {==}, {==})
          ST.st.exec.seq(x, bd, funcs, Mc.M.set(nr, pkE), Cr.Cir.Stmt.seq{sc, nop}, S, Q,
            ST.st.exec.set(x, bd, funcs, nr, pkE, S, cb, s => SS.Exec(x, bd, funcs, Cr.Cir.Stmt.seq{sc, nop}, s, Q), ePk, hltS, E3)))

# the word path at a cell scrutinee whose tag test passed
def tg3mc.word.fin(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat, +mk: List<&2, Word(8n)>, +mh: Bk.Term, +mm: Bk.Term,
  +arms: List<&2, Cg.Cg.MatArm>, +miss: Bk.Term,
  +hcm: {Cg.Cg.collect_mats(Bk.Term.Mat{mk, mh, mm}, Cg.Cg.ctx.ids(ctx)) == Cg.Cg.Mats{arms, miss} : Cg.Cg.Mats},
  +bnil: Bk.Term, +bcon2: Bk.Term,
  +hfn: {Cg.Cg.find_arm(arms, Mc.N.wnil()) == Some{bnil} : Maybe<&2, Bk.Term>},
  +hfw: {Cg.Cg.find_arm(arms, Mc.N.wcon()) == Some{Bk.Term.Prj{bcon2}} : Maybe<&2, Bk.Term>},
  +sn: Cr.Cir.Stmt, +mrn: Nat, +uln: Bool, +sc: Cr.Cir.Stmt, +mrc: Nat, +ulc: Bool,
  hn: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.unit{}, scruts}, owned, next_p, nr,
    bnil, sn, mrn, uln, False{}),
  hc: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{nr}, Con{Cg.Cg.Scrut.word_tail{r, 1}, scruts}},
    owned, next_p, 1n+nr, bcon2, sc, mrc, ulc, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +q2: Bk.Quan, +v: Bk.Term, +ss2: List<&2, STM.STM.Sc>,
  +escr2: {STM.stm.scs(ss2) == scruts : List<&2, Cg.Cg.Scrut>},
  +hpre1: {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrn, Cg.Cg.nat_max(mrc, 1n+nr)), next_p, loop_in, st, L, es,
    Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}) == True{} : Bool},
  +hhd1: {(El.Quan.live(q2) && STM.stm.AllLive(ss2)) || SG.tg5.Ef(Bk.Term.Mat{mk, mh, mm}, 2n+List.length(&2, STM.STM.Sc, ss2)) == True{} : Bool},
  hw1: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}, next_p, p_args, sbody,
    SE.se.ctx.self_k(ctx)),
  hER: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, bd),
  +v0: U32,
  +hv: {Cr.Cir.eval.in(True{}, tg3mc.tag_c(r, Mc.T.word()), st) == Some{v0} : Maybe<&2, U32>},
  +hz: {U32.is_zero(v0) == False{} : Bool},
  +np: STM.STM.NP<x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrn, Cg.Cg.nat_max(mrc, 1n+nr)), next_p, loop_in, st, L, es,
    Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}>
) -> SS.Exec(x, bd, R.Funcs(extra), tg3mc.word_s(r, nr, sn, sc), st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), uln || ulc, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  match np:
    case STM.STM.NP{pp, +hss, +hnp, +hlv, +hnm, +hsg, +hsr}:
      match pp:
        case STM.STM.PP{ep, +hmr, +hag, +him, +hrm, +hmem, +hvm}:
          match ep:
            case STM.STM.EP{+g1, +g2, +g3, +g4, +g5, +g6, +g7, +g8, +g9}:
              +ar = Cg.Cg.ctx.arity(ctx)
              +sk = SE.se.ctx.self_k(ctx)
              +qm = SE.se.ctx.qmask(ctx)
              +funcs = R.Funcs(extra)
              +M : Bk.Term = Bk.Term.Mat{mk, mh, mm}
              +rs0 : List<&2, Hp.Rt> =
                List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
              +c = Lg.St.reg(st, r)
              +sok = STM.stm.ScOk(x, meta, ar, nr, st, L, Cg.Cg.Scrut.cell{r}, q2, v)
              +hsc = K.bool.and_l(sok, STM.stm.ScsOk(x, meta, ar, nr, st, L, ss2), hss)
              +a1 = SS.EnvRegValid(ar, nr, r)
              +a2 = Hp.V.in(x, st, L, c)
              +a3 = SS.V.held.at(x, meta, st, c, 0n, v)
              +a4 = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L)
              +s3 = K.bool.and_l(a1 && a2 && a3, a4, hsc)
              +s2 = K.bool.and_l(a1 && a2, a3, s3)
              +hheld = K.bool.and_r(a1 && a2, a3, s3)
              +hin = K.bool.and_r(a1, a2, s2)
              +herv = K.bool.and_l(a1, a2, s2)
              +hn0 = SE.se.op.cgh_nregs(x, meta, nregs, st, L, rs0, sp, fs, g9)
              +hrlt = SE.se.env_reg_lt(ar, nr, r, herv, g1)
              +hlt : {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool} =
                SE.se.nat_lt_via(r, nr, Lg.St.nregs(st), hrlt, SE.se.nat_le_trans(nr, nregs, Lg.St.nregs(st), g2, hn0))
              +hreg = ST.st.reg_some(st, r, hlt)
              +hic = TG3P.tg3p.in_is_cell(x, meta, nregs, st, L, rs0, sp, fs, c, g9, hin)
              +R0 = SX.sx.Roots(st, os, p_args, rs_caller)
              +hR1 = K.bool.and_l(STM.stm.ScRt1(Cg.Cg.Scrut.cell{r}, st, R0), STM.stm.ScRt(ss2, st, R0), hsr)
              +mp = SX.sx.vm.mp(x, meta, st, hvm)
              +cells = Lg.St.cells(st)
              +Tg = Hp.Tg(cells, c)
              +gr = Mc.M.g(r)
              +et = UP.up.eval_tag(True{}, gr, st, c, hreg, hic)
              +ee = UP.up.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.tag(gr), Mc.M.c(Mc.T.word()), st, Tg, Mc.T.word(), et, {==})
              +VE = Cr.Cir.op.eval(Cr.Cir.Op.eq{}, Tg, Mc.T.word())
              +EV = Cr.Cir.eval.in(True{}, tg3mc.tag_c(r, Mc.T.word()), st)
              +ev0 : {v0 == VE : U32} = tg3mc.some_inj(v0, VE,
                Equal.trans(Maybe<&2, U32>, Some{v0}, EV, Some{VE}, Equal.sym(Maybe<&2, U32>, EV, Some{v0}, hv), ee))
              +hz1 : {U32.is_zero(VE) == False{} : Bool} = (%ev0 : {U32.is_zero(_) == False{} : Bool}; hz)
              +etg = tg3mc.tag_eq(Tg, Mc.T.word(), hz1)
              +hfix = SE.se.mk.room(x, meta, nregs, st, L, rs0, sp, fs, g9)
              +hfx = tg3mc.hfixed(x, meta, nregs, st, mp, hfix)
              +nim = U32.to_nat(Hp.Cx.im(x))
              +Sm = VM.StripCells(cells)
              +hids = G2.tg2.hids(x, meta, extra, ctx, sbody, fx, st, nregs, L, rs0, sp, fs, g9, hvm)
              +hf1n : {Cg.Cg.find_arm(tg3mc.arms(Cg.Cg.collect_mats(M, Cg.Cg.ctx.ids(ctx))), Mc.N.wnil()) == Some{bnil} : Maybe<&2, Bk.Term>} =
                (%Equal.sym(Cg.Cg.Mats, Cg.Cg.collect_mats(M, Cg.Cg.ctx.ids(ctx)), Cg.Cg.Mats{arms, miss}, hcm) :
                  {Cg.Cg.find_arm(tg3mc.arms(_), Mc.N.wnil()) == Some{bnil} : Maybe<&2, Bk.Term>}; hfn)
              +hf1w : {Cg.Cg.find_arm(tg3mc.arms(Cg.Cg.collect_mats(M, Cg.Cg.ctx.ids(ctx))), Mc.N.wcon()) == Some{Bk.Term.Prj{bcon2}} : Maybe<&2, Bk.Term>} =
                (%Equal.sym(Cg.Cg.Mats, Cg.Cg.collect_mats(M, Cg.Cg.ctx.ids(ctx)), Cg.Cg.Mats{arms, miss}, hcm) :
                  {Cg.Cg.find_arm(tg3mc.arms(_), Mc.N.wcon()) == Some{Bk.Term.Prj{bcon2}} : Maybe<&2, Bk.Term>}; hfw)
              +W2 = Hp.Fd(2n, cells, c)
              +W3 = Hp.Fd(3n, cells, c)
              +U = uln || ulc
              QU : Cr.Cir.State -> Type = st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, U, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)
              Qn : Cr.Cir.State -> Type = st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, uln, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)
              Qc : Cr.Cir.State -> Type = st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, ulc, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)
              +DO = Mc.M.do([Mc.M.set(nr, Mc.M.pick(Mc.M.and(Mc.M.f(3n, gr), Mc.M.c(1)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))), sc])
              Gx : Type = SS.Exec(x, bd, funcs, tg3mc.word_s(r, nr, sn, sc), st, QU)
              +hev2 = UP.up.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.f(2n, gr), Mc.M.c(0), st, W2, 0, UP.up.eval_field(True{}, 2n, gr, st, c, hreg, hic), {==})
              UP.up.pair_elim({Hp.V.word.ok(W2, W3) == True{} : Bool}, {v == Hp.V.word(U32.to_nat(W2), W3) : Bk.Term}, Gx,
                tg3mc.held_word(x, meta, st, c, v, mp, hheld, etg),
                +hwo => +hvw =>
                  tg3mc.lab_nm(nim, x, Sm, Mc.N.wnil(), Pg.Program.name.wnil(), UP.up.fix_lab_wnil(nim, x, Sm, hfx), Gx,
                    +en0 => +ei0 =>
                      +hfindN = tg3mc.find(M, x, Cg.Cg.ctx.ids(ctx), hids, Mc.N.wnil(), Pg.Program.name.wnil(), en0, ei0, hnm, bnil, hf1n)
                      tg3mc.lab_nm(nim, x, Sm, Mc.N.wcon(), Pg.Program.name.wcon(), UP.up.fix_lab_wcon(nim, x, Sm, hfx), Gx,
                        +en1 => +ei1 =>
                          +hfindW = tg3mc.find(M, x, Cg.Cg.ctx.ids(ctx), hids, Mc.N.wcon(), Pg.Program.name.wcon(), en1, ei1, hnm, Bk.Term.Prj{bcon2}, hf1w)
                          SE.se.exec.if(x, bd, funcs, Mc.M.eq(Mc.M.f(2n, gr), Mc.M.c(0)), sn, DO, st, Cr.Cir.op.eval(Cr.Cir.Op.eq{}, W2, 0), QU, hev2,
                            tg3mc.sel2(U32.is_eq(W2, 0), s => SS.Exec(x, bd, funcs, s, st, QU), DO, sn,
                              STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{M}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}, next_p, p_args, sbody, sk),
                              SX.sx.ER(es, st, R0, x, meta), SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(sk, p_args), bd), SS.FRoom(x, rs_caller, fs, bd),
                              SS.ERoom(L, Bk.Term.Prj{M}, bd), hw1, hER, tb, hfr, her,
                              hw1 => hER => tb => hfr => her => +hb =>
                                +ew = VM.vm.u32_eq_ok(W2, 0, hb)
                                +evn : {v == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wnil()}, Bk.Term.Lab{Pg.Program.name.unit()}} : Bk.Term} =
                                  (%ew : {v == Hp.V.word(U32.to_nat(_), W3) : Bk.Term}; hvw)
                                ST.st.exec.wk(x, bd, funcs, sn, st, Qn, QU,
                                  st2 => q => G2.tg2.post_ul(x, meta, nregs, sk, ar, qm, uln, U, loop_in, st, p_args, rs_caller, sp, fs, bd, st2,
                                    G2.tg2.imp_or_l(uln, ulc), q),
                                  tg3mc.word.nil(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, bnil, hfindN,
                                    sn, mrn, uln, mrc, hn, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, eown, q2, v, ss2, escr2,
                                    hpre1, hhd1, hw1, hER, tb, hfr, her, evn, g6, hmr, hss, hsr, hlv, hnm, hsg)),
                              hw1 => hER => tb => hfr => her => +hb =>
                                +ev1 : {v == Hp.V.word(1n+U32.to_nat(U32.sub(W2, 1)), W3) : Bk.Term} =
                                  (%Equal.sym(Nat, 1n+U32.to_nat(U32.sub(W2, 1)), U32.to_nat(W2), Z.dec.nat(W2, Z.nz.of(W2, hb))) :
                                    {v == Hp.V.word(_, W3) : Bk.Term}; hvw)
                                ST.st.exec.wk(x, bd, funcs, DO, st, Qc, QU,
                                  st2 => q => G2.tg2.post_ul(x, meta, nregs, sk, ar, qm, ulc, U, loop_in, st, p_args, rs_caller, sp, fs, bd, st2,
                                    G2.tg2.imp_or_r(uln, ulc), q),
                                  tg3mc.word.cons(st, x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, bcon2, hfindW,
                                    mrn, sc, mrc, ulc, hc, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, eown, q2, v, ss2, escr2,
                                    hpre1, hhd1, hw1, hER, tb, hfr, her, rs0, g9, hheld, hreg, hic, hrlt, hn0, hmr, g1, g6, g7, hR1,
                                    herv, hin, etg, hwo, hb, ev1, hss, hlv, hnm, hsg)))))))

# the word path: split the scrutinee list, then word.fin
def tg3mc.word.go(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat, +mk: List<&2, Word(8n)>, +mh: Bk.Term, +mm: Bk.Term,
  +arms: List<&2, Cg.Cg.MatArm>, +miss: Bk.Term,
  +hcm: {Cg.Cg.collect_mats(Bk.Term.Mat{mk, mh, mm}, Cg.Cg.ctx.ids(ctx)) == Cg.Cg.Mats{arms, miss} : Cg.Cg.Mats},
  +bnil: Bk.Term, +bcon2: Bk.Term,
  +hfn: {Cg.Cg.find_arm(arms, Mc.N.wnil()) == Some{bnil} : Maybe<&2, Bk.Term>},
  +hfw: {Cg.Cg.find_arm(arms, Mc.N.wcon()) == Some{Bk.Term.Prj{bcon2}} : Maybe<&2, Bk.Term>},
  +sn: Cr.Cir.Stmt, +mrn: Nat, +uln: Bool, +sc: Cr.Cir.Stmt, +mrc: Nat, +ulc: Bool,
  hn: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.unit{}, scruts}, owned, next_p, nr,
    bnil, sn, mrn, uln, False{}),
  hc: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{nr}, Con{Cg.Cg.Scrut.word_tail{r, 1}, scruts}},
    owned, next_p, 1n+nr, bcon2, sc, mrc, ulc, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +ss: List<&2, STM.STM.Sc>,
  +hpre: {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrn, Cg.Cg.nat_max(mrc, 1n+nr)), next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd,
    Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}) == True{} : Bool},
  +hhd: {Bool.pick(Bool, False{}, STM.stm.BindOk(Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, ss), STM.stm.HeadOk(Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, ss)) ||
    SG.tg5.Ef(Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, List.length(&2, STM.STM.Sc, ss)) == True{} : Bool},
  hw: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, es, ss, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  hER: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, bd),
  +v0: U32,
  +hv: {Cr.Cir.eval.in(True{}, tg3mc.tag_c(r, Mc.T.word()), st) == Some{v0} : Maybe<&2, U32>},
  +hz: {U32.is_zero(v0) == False{} : Bool},
  shp: TG3P.tg3p.Sh(ss, Cg.Cg.Scrut.cell{r}, scruts)
) -> SS.Exec(x, bd, R.Funcs(extra), tg3mc.word_s(r, nr, sn, sc), st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), uln || ulc, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  (+q2, r1) = shp
  (+v, r2) = r1
  (+ss2, r3) = r2
  (+ess, +escr2) = r3
  +mr = Cg.Cg.nat_max(mrn, Cg.Cg.nat_max(mrc, 1n+nr))
  +sc0 : STM.STM.Sc = STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}
  +t : Bk.Term = Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}
  +hpre1 : {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{sc0, ss2}, os, p_args, rs_caller, sp, fs, bd, t) == True{} : Bool} =
    (%ess : {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, _, os, p_args, rs_caller, sp, fs, bd, t) == True{} : Bool}; hpre)
  +hhd1 : {(El.Quan.live(q2) && STM.stm.AllLive(ss2)) || SG.tg5.Ef(Bk.Term.Mat{mk, mh, mm}, 2n+List.length(&2, STM.STM.Sc, ss2)) == True{} : Bool} =
    (%ess : {Bool.pick(Bool, False{}, STM.stm.BindOk(t, _), STM.stm.HeadOk(t, _)) || SG.tg5.Ef(t, List.length(&2, STM.STM.Sc, _)) == True{} : Bool}; hhd)
  hw1 : STM.stm.W2(Hp.Cx.ds(x), t, es, Con{sc0, ss2}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)) =
    (%ess : STM.stm.W2(Hp.Cx.ds(x), t, es, _, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)); hw)
  tg3mc.word.fin(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm, bnil, bcon2, hfn, hfw,
    sn, mrn, uln, sc, mrc, ulc, hn, hc, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, eown, q2, v, ss2, escr2, hpre1, hhd1, hw1,
    hER, tb, hfr, her, v0, hv, hz,
    STM.stm.np(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{sc0, ss2}, os, p_args, rs_caller, sp, fs, bd, t, hpre1))

# the word path: a Word cell, the WNil arm on (), the WCon arm on (bit, tail)  (the statement of tg3m.word)
def tg3mc.word(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat, +mk: List<&2, Word(8n)>, +mh: Bk.Term, +mm: Bk.Term,
  +arms: List<&2, Cg.Cg.MatArm>, +miss: Bk.Term,
  +hcm: {Cg.Cg.collect_mats(Bk.Term.Mat{mk, mh, mm}, Cg.Cg.ctx.ids(ctx)) == Cg.Cg.Mats{arms, miss} : Cg.Cg.Mats},
  +bnil: Bk.Term, +bcon2: Bk.Term,
  +hfn: {Cg.Cg.find_arm(arms, Mc.N.wnil()) == Some{bnil} : Maybe<&2, Bk.Term>},
  +hfw: {Cg.Cg.find_arm(arms, Mc.N.wcon()) == Some{Bk.Term.Prj{bcon2}} : Maybe<&2, Bk.Term>},
  +sn: Cr.Cir.Stmt, +mrn: Nat, +uln: Bool, +sc: Cr.Cir.Stmt, +mrc: Nat, +ulc: Bool,
  hn: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.unit{}, scruts}, owned, next_p, nr,
    bnil, sn, mrn, uln, False{}),
  hc: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{nr}, Con{Cg.Cg.Scrut.word_tail{r, 1}, scruts}},
    owned, next_p, 1n+nr, bcon2, sc, mrc, ulc, False{})
) -> tg3mc.CSOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr,
    Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, tg3mc.tag_c(r, Mc.T.word()), False{}, tg3mc.word_s(r, nr, sn, sc),
    Cg.Cg.nat_max(mrn, Cg.Cg.nat_max(mrc, 1n+nr)), uln || ulc):
  +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in =>
  +eenv => +escr => +eown => +hpre => +hhd => hw => hER => tb => hfr => her => +v0 => +hv => +hz =>
    tg3mc.word.go(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm, bnil, bcon2, hfn, hfw,
      sn, mrn, uln, sc, mrc, ulc, hn, hc, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, eown, ss, hpre, hhd, hw, hER, tb, hfr, her,
      v0, hv, hz, TG3P.tg3p.sh(ss, Cg.Cg.Scrut.cell{r}, scruts, escr))
