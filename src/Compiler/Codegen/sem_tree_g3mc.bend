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
