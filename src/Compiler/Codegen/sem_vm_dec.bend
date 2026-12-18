# compiler: CgDecOk (sem_vm 4.8) from the VM dec law, on the real state
# =============================================================================
#
# The dec routine runs on the real codegen state (sem_prims tot.dec.fn); the
# heap invariant moves between the codegen views (SS, with meta) and the VM
# views (Hp) on the SAME cells: forward with MetaPrimOk, backward with
# RefMetaOk.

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
import ../Machine/am/spec.bend as A
import ../Machine/heap/spec.bend as Hp
import ../Machine/image/spec.bend as I
import ../Machine/prims/spec.bend as Pr
import ../Machine/routines/spec.bend as R
import ../Machine/memory/spec.bend as Me
import ../Machine/moves/spec.bend as Mv
import ./impl.bend as Cg
import ./sem_spec.bend as SS
import ./sem_vm.bend as VM
import ./sem_prims.bend as SP
import ./sem_bridge.bend as SB

# =============================================================================
# 1. V.tm: SS (meta) <-> Hp on the same cells
# =============================================================================

def vmd.chkP(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +t: Bk.Term) -> Bool:
  Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t)

def vmd.chk_swap(+P: Bool, +LS: Bool, +LH: Bool, +FV: Bool, +ST: Bool,
  f: {LS == True{} : Bool} -> {LH == True{} : Bool},
  +hc: {P && LS && FV && ST == True{} : Bool}) ->
  {P && LH && FV && ST == True{} : Bool}:
  +a6 = VM.vm.and_l(P && LS && FV, ST, hc)
  +hst = VM.vm.and_r(P && LS && FV, ST, hc)
  +a5 = VM.vm.and_l(P && LS, FV, a6)
  +hfv = VM.vm.and_r(P && LS, FV, a6)
  +a4 = VM.vm.and_l(P, LS, a5)
  +hl = VM.vm.and_r(P, LS, a5)
  VM.vm.and_i(P && LH && FV, ST, VM.vm.and_i(P && LH, FV, VM.vm.and_i(P, LH, a4, f(hl)), hfv), hst)

# V.ref.meta -> Hp.V.ref.prim, on the same n3
def vmd.prim_of_meta(+x: Hp.Cx, +meta: Mc.Img.Trie, +c: U32, +n3: U32, +k: List<&2, Word(8n)>,
  +mp: VM.MetaPrimOk(x, meta),
  +hat: {Hp.V.img.at(Hp.Cx.img(x), c) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>},
  +hm: {SS.V.ref.meta(meta, n3, k) == True{} : Bool}) ->
  {Hp.V.ref.prim(x, n3, k) == True{} : Bool}:
  +pr = Mc.Img.trie.find(Mc.Img.prims(Hp.Cx.ds(x), Mc.Img.refs(Mc.Img.defs(Hp.Cx.ds(x), Mc.I.book()), Mc.Img.Trie.none{})), k)
  K.bool.case(U32.is_zero(n3),
    {U32.is_zero(U32.and(n3, 255)) || U32.is_eq(U32.and(n3, 255), pr) == True{} : Bool},
    +hz =>
      +ez = K.u32.is_zero_t(n3, hz)
      %Equal.sym(U32, n3, 0, ez) : {U32.is_zero(U32.and(_, 255)) || U32.is_eq(U32.and(_, 255), pr) == True{} : Bool}
      {==},
    +hnz =>
      +heq = {(%hnz : {Bool.or(_, U32.is_eq(n3, Mc.Img.trie.find(meta, k))) == True{} : Bool}; hm) :
        {U32.is_eq(n3, Mc.Img.trie.find(meta, k)) == True{} : Bool}}
      +en = VM.vm.u32_eq_ok(n3, Mc.Img.trie.find(meta, k), heq)
      %Equal.sym(U32, n3, Mc.Img.trie.find(meta, k), en) :
        {U32.is_zero(U32.and(_, 255)) || U32.is_eq(U32.and(_, 255), pr) == True{} : Bool}
      VM.vm.meta_prim_at(x, meta, c, k, mp, hat))

def vmd.chk_ref_fwd(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +k: List<&2, Word(8n)>,
  +mp: VM.MetaPrimOk(x, meta),
  +hat: {Hp.V.img.at(Hp.Cx.img(x), c) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>},
  +hc: {SS.V.chk(x, meta, m, c, d, Bk.Term.Ref{k}) == True{} : Bool}) ->
  {Hp.V.chk(x, m, c, d, Bk.Term.Ref{k}) == True{} : Bool}:
  +rf = Mc.Img.ref(Mc.Img.defs(Hp.Cx.ds(x), Mc.I.book()), k)
  +n = Hp.Fd(2n, m, c)
  +n3 = Hp.Fd(3n, m, c)
  vmd.chk_swap(vmd.chkP(x, m, c, Bk.Term.Ref{k}),
    U32.is_eq(n, rf) && SS.V.ref.meta(meta, n3, k),
    U32.is_eq(n, rf) && Hp.V.ref.prim(x, n3, k),
    Hp.V.fv.ok(m, c), Hp.V.st.ok(m, c),
    +hl => VM.vm.and_i(U32.is_eq(n, rf), Hp.V.ref.prim(x, n3, k),
      VM.vm.and_l(U32.is_eq(n, rf), SS.V.ref.meta(meta, n3, k), hl),
      vmd.prim_of_meta(x, meta, c, n3, k, mp, hat, VM.vm.and_r(U32.is_eq(n, rf), SS.V.ref.meta(meta, n3, k), hl))),
    hc)

def vmd.chk_ref_bwd(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +k: List<&2, Word(8n)>,
  +hm: {SS.V.ref.meta(meta, Hp.Fd(3n, m, c), k) == True{} : Bool},
  +hc: {Hp.V.chk(x, m, c, d, Bk.Term.Ref{k}) == True{} : Bool}) ->
  {SS.V.chk(x, meta, m, c, d, Bk.Term.Ref{k}) == True{} : Bool}:
  +rf = Mc.Img.ref(Mc.Img.defs(Hp.Cx.ds(x), Mc.I.book()), k)
  +n = Hp.Fd(2n, m, c)
  +n3 = Hp.Fd(3n, m, c)
  vmd.chk_swap(vmd.chkP(x, m, c, Bk.Term.Ref{k}),
    U32.is_eq(n, rf) && Hp.V.ref.prim(x, n3, k),
    U32.is_eq(n, rf) && SS.V.ref.meta(meta, n3, k),
    Hp.V.fv.ok(m, c), Hp.V.st.ok(m, c),
    +hl => VM.vm.and_i(U32.is_eq(n, rf), SS.V.ref.meta(meta, n3, k),
      VM.vm.and_l(U32.is_eq(n, rf), Hp.V.ref.prim(x, n3, k), hl), hm),
    hc)

def vmd.chk_nr_fwd(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hnr: {VM.vm.is_ref_mb(Some{t}) == False{} : Bool},
  +hc: {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool}) ->
  {Hp.V.chk(x, m, c, d, t) == True{} : Bool}:
  +LH = Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t)
  +LS = SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t)
  +el = VM.vm.leaf_ok_non_ref(x, meta, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), Hp.Fd(3n, m, c), d, t, hnr)
  vmd.chk_swap(vmd.chkP(x, m, c, t), LS, LH, Hp.V.fv.ok(m, c), Hp.V.st.ok(m, c),
    +hl => (%Equal.sym(Bool, LH, LS, el) : {_ == True{} : Bool}; hl), hc)

def vmd.chk_nr_bwd(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hnr: {VM.vm.is_ref_mb(Some{t}) == False{} : Bool},
  +hc: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) ->
  {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool}:
  +LH = Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t)
  +LS = SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t)
  +el = VM.vm.leaf_ok_non_ref(x, meta, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), Hp.Fd(3n, m, c), d, t, hnr)
  vmd.chk_swap(vmd.chkP(x, m, c, t), LH, LS, Hp.V.fv.ok(m, c), Hp.V.st.ok(m, c),
    +hl => (%el : {_ == True{} : Bool}; hl), hc)

# chk of the cell c, read as the term t that V.build gave for it
def vmd.chk_fwd_b(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  r2: Nat -> Maybe<&2, Bk.Term>, r3: Nat -> Maybe<&2, Bk.Term>,
  r3p: U32 -> Nat -> Nat -> (Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>,
  hk3: @+tg:U32 -> @+d1:Nat -> @+d2:Nat -> @k:(Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) ->
    (@a:Bk.Term -> @b:Bk.Term -> {VM.vm.is_ref_mb(k(a, b)) == False{} : Bool}) ->
    {VM.vm.is_ref_mb(r3p(tg, d1, d2, k)) == False{} : Bool},
  +mp: VM.MetaPrimOk(x, meta),
  +hb: {Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)), r2, r3, r3p) == Some{t} : Maybe<&2, Bk.Term>},
  +hc: {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool}) ->
  {Hp.V.chk(x, m, c, d, t) == True{} : Bool}:
  K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.ref()), {Hp.V.chk(x, m, c, d, t) == True{} : Bool},
    +hr =>
      +et1 = VM.vm.u32_eq_ok(Hp.Tg(m, c), Mc.T.ref(), hr)
      +hb1 : {Hp.V.ref(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c)) == Some{t} : Maybe<&2, Bk.Term>} =
        (%et1 : {Hp.V.build(U32.to_nat(_), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)), r2, r3, r3p) == Some{t} : Maybe<&2, Bk.Term>}; hb)
      VM.vm.v_ref_elim({Hp.V.chk(x, m, c, d, t) == True{} : Bool},
        U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c), t, hb1,
        +k => _ => +hat => +etk =>
          +hck : {SS.V.chk(x, meta, m, c, d, Bk.Term.Ref{k}) == True{} : Bool} =
            (%etk : {SS.V.chk(x, meta, m, c, d, _) == True{} : Bool}; hc)
          %Equal.sym(Bk.Term, t, Bk.Term.Ref{k}, etk) : {Hp.V.chk(x, m, c, d, _) == True{} : Bool}
          vmd.chk_ref_fwd(x, meta, m, c, d, k, mp, hat, hck)),
    +hn =>
      +hnr : {VM.vm.is_ref_mb(Some{t}) == False{} : Bool} =
        (%hb : {VM.vm.is_ref_mb(_) == False{} : Bool}
         VM.vm.v_build_not_ref(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)), r2, r3, r3p, hk3,
           VM.vm.u32_to_nat_ne1(Hp.Tg(m, c), hn)))
      vmd.chk_nr_fwd(x, meta, m, c, d, t, hnr, hc))

def vmd.chk_bwd_b(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  r2: Nat -> Maybe<&2, Bk.Term>, r3: Nat -> Maybe<&2, Bk.Term>,
  r3p: U32 -> Nat -> Nat -> (Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>,
  hk3: @+tg:U32 -> @+d1:Nat -> @+d2:Nat -> @k:(Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) ->
    (@a:Bk.Term -> @b:Bk.Term -> {VM.vm.is_ref_mb(k(a, b)) == False{} : Bool}) ->
    {VM.vm.is_ref_mb(r3p(tg, d1, d2, k)) == False{} : Bool},
  +rm: VM.RefMetaOk(x, meta, m),
  +hz: {U32.is_zero(c) == False{} : Bool},
  +hb: {Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)), r2, r3, r3p) == Some{t} : Maybe<&2, Bk.Term>},
  +hc: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) ->
  {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool}:
  K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.ref()), {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool},
    +hr =>
      +et1 = VM.vm.u32_eq_ok(Hp.Tg(m, c), Mc.T.ref(), hr)
      +hb1 : {Hp.V.ref(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c)) == Some{t} : Maybe<&2, Bk.Term>} =
        (%et1 : {Hp.V.build(U32.to_nat(_), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)), r2, r3, r3p) == Some{t} : Maybe<&2, Bk.Term>}; hb)
      VM.vm.v_ref_elim({SS.V.chk(x, meta, m, c, d, t) == True{} : Bool},
        U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c), t, hb1,
        +k => +hin => +hat => +etk =>
          +hck : {Hp.V.chk(x, m, c, d, Bk.Term.Ref{k}) == True{} : Bool} =
            (%etk : {Hp.V.chk(x, m, c, d, _) == True{} : Bool}; hc)
          +hnz : {Bool.not(U32.is_zero(c)) == True{} : Bool} =
            (%Equal.sym(Bool, U32.is_zero(c), False{}, hz) : {Bool.not(_) == True{} : Bool}; {==})
          +hm = VM.vm.ref_meta_at(x, meta, m, c, k, rm, hnz, hin, hr, hat)
          %Equal.sym(Bk.Term, t, Bk.Term.Ref{k}, etk) : {SS.V.chk(x, meta, m, c, d, _) == True{} : Bool}
          vmd.chk_ref_bwd(x, meta, m, c, d, k, hm, hck)),
    +hn =>
      +hnr : {VM.vm.is_ref_mb(Some{t}) == False{} : Bool} =
        (%hb : {VM.vm.is_ref_mb(_) == False{} : Bool}
         VM.vm.v_build_not_ref(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)), r2, r3, r3p, hk3,
           VM.vm.u32_to_nat_ne1(Hp.Tg(m, c), hn)))
      vmd.chk_nr_bwd(x, meta, m, c, d, t, hnr, hc))

# V.build on the same cells, with kids that give at least as much
def vmd.build_same(tag: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, q: Bk.Quan,
  r2a: Nat -> Maybe<&2, Bk.Term>, r2b: Nat -> Maybe<&2, Bk.Term>,
  r3a: Nat -> Maybe<&2, Bk.Term>, r3b: Nat -> Maybe<&2, Bk.Term>,
  r3pa: U32 -> Nat -> Nat -> (Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>,
  r3pb: U32 -> Nat -> Nat -> (Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>,
  +t: Bk.Term,
  hr2: @+e:Nat -> @+u:Bk.Term -> {r2a(e) == Some{u} : Maybe<&2, Bk.Term>} -> {r2b(e) == Some{u} : Maybe<&2, Bk.Term>},
  hr3: @+e:Nat -> @+u:Bk.Term -> {r3a(e) == Some{u} : Maybe<&2, Bk.Term>} -> {r3b(e) == Some{u} : Maybe<&2, Bk.Term>},
  hr3p: @+tg:U32 -> @+d1:Nat -> @+d2:Nat -> @k:(Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> @+u:Bk.Term ->
    {r3pa(tg, d1, d2, k) == Some{u} : Maybe<&2, Bk.Term>} -> {r3pb(tg, d1, d2, k) == Some{u} : Maybe<&2, Bk.Term>},
  +h: {Hp.V.build(tag, x, m, c, d, q, r2a, r3a, r3pa) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.build(tag, x, m, c, d, q, r2b, r3b, r3pb) == Some{t} : Maybe<&2, Bk.Term>}:
  match tag:
    case 0n:
      h
    case 1n:
      h
    case 2n:
      VM.vm.mk2_mono(a => b => Bk.Term.Ann{a, b}, r2a(d), r2b(d), r3a(d), r3b(d), t, hr2(d), hr3(d), h)
    case 3n:
      VM.vm.mk2_mono(a => b => Bk.Term.Let{q, a, b}, r2a(d), r2b(d), r3a(1n+d), r3b(1n+d), t, hr2(d), hr3(1n+d), h)
    case 4n:
      VM.vm.mk1_mono(a => Bk.Term.Typ{a}, r2a(d), r2b(d), t, hr2(d), h)
    case 5n:
      VM.vm.mk2_mono(a => b => Bk.Term.Min{a, b}, r2a(d), r2b(d), r3a(d), r3b(d), t, hr2(d), hr3(d), h)
    case 6n:
      VM.vm.mk2_mono(a => b => Bk.Term.All{q, a, b}, r2a(d), r2b(d), r3a(1n+d), r3b(1n+d), t, hr2(d), hr3(1n+d), h)
    case 7n:
      VM.vm.mk1_mono(a => Bk.Term.Lam{q, a}, r2a(1n+d), r2b(1n+d), t, hr2(1n+d), h)
    case 8n:
      VM.vm.mk2_mono(a => b => Bk.Term.App{q, a, b}, r2a(d), r2b(d), r3a(d), r3b(d), t, hr2(d), hr3(d), h)
    case 9n:
      VM.vm.mk2_mono(a => b => Bk.Term.Sig{q, a, b}, r2a(d), r2b(d), r3a(1n+d), r3b(1n+d), t, hr2(d), hr3(1n+d), h)
    case 10n:
      VM.vm.mk2_mono(a => b => Bk.Term.Tup{q, a, b}, r2a(d), r2b(d), r3a(d), r3b(d), t, hr2(d), hr3(d), h)
    case 11n:
      VM.vm.mk1_mono(a => Bk.Term.Prj{a}, r2a(d), r2b(d), t, hr2(d), h)
    case 12n:
      h
    case 13n:
      h
    case 14n:
      hr3p(Mc.T.pair(), d, d, h0 => ml => Hp.V.mat(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), Some{h0}, Some{ml}), t, h)
    case 15n:
      h
    case 16n:
      VM.vm.bind_mono(r2a(d), r2b(d),
        a => r3pa(Mc.T.pair(), d, d, b => u => Some{Bk.Term.Eql{a, b, u}}),
        a => r3pb(Mc.T.pair(), d, d, b => u => Some{Bk.Term.Eql{a, b, u}}),
        t, hr2(d), a => ha => hr3p(Mc.T.pair(), d, d, b => u => Some{Bk.Term.Eql{a, b, u}}, t, ha), h)
    case 17n:
      h
    case 18n:
      VM.vm.bind_mono(r2a(d), r2b(d),
        e => r3pa(Mc.T.rwt_pf(), 2n+d, d, P => f => Some{Bk.Term.Rwt{e, P, f}}),
        e => r3pb(Mc.T.rwt_pf(), 2n+d, d, P => f => Some{Bk.Term.Rwt{e, P, f}}),
        t, hr2(d), e => he => hr3p(Mc.T.rwt_pf(), 2n+d, d, P => f => Some{Bk.Term.Rwt{e, P, f}}, t, he), h)
    case 19n:
      h
    case 20n:
      h
    case 21n:
      h
    case 22n:
      VM.vm.mk2_mono(a => b => Hp.V.con(a, b), r2a(d), r2b(d), r3a(d), r3b(d), t, hr2(d), hr3(d), h)
    case 23n+_:
      h

def vmd.keep_hp(+z: Bool, +rb: Maybe<&2, Bk.Term>, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hz: {z == False{} : Bool}, +hb: {rb == Some{t} : Maybe<&2, Bk.Term>},
  +hc: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) ->
  {Hp.V.keep(z, rb, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}:
  %Equal.sym(Bool, z, False{}, hz) : {Hp.V.keep(_, rb, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
  %Equal.sym(Maybe<&2, Bk.Term>, rb, Some{t}, hb) : {Hp.V.keep(False{}, _, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
  %Equal.sym(Bool, Hp.V.chk(x, m, c, d, t), True{}, hc) :
    {Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
  {==}

def vmd.keep_ss(+z: Bool, +rb: Maybe<&2, Bk.Term>, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat,
  +t: Bk.Term,
  +hz: {z == False{} : Bool}, +hb: {rb == Some{t} : Maybe<&2, Bk.Term>},
  +hc: {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool}) ->
  {SS.V.keep(z, rb, x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}:
  %Equal.sym(Bool, z, False{}, hz) : {SS.V.keep(_, rb, x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
  %Equal.sym(Maybe<&2, Bk.Term>, rb, Some{t}, hb) : {SS.V.keep(False{}, _, x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
  %Equal.sym(Bool, SS.V.chk(x, meta, m, c, d, t), True{}, hc) :
    {Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
  {==}

# Forward: SS.V.tm(g, x, meta, m, c, d) == Some{t} -> Hp.V.tm(g, x, m, c, d) == Some{t}
def vmd.v_tm.fwd(g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +mp: VM.MetaPrimOk(x, meta),
  +h: {SS.V.tm(g, x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}:
  match g:
    case 0n:
      h
    case 1n:
      VM.vm.v_keep_elim({Hp.V.tm(1n, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
        U32.is_zero(c),
        Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
          e => None{}, e => None{}, tg => d1 => d2 => k => None{}),
        x, meta, m, c, d, t, h,
        +hz => +hb => +hc =>
          vmd.keep_hp(U32.is_zero(c),
            Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
              e => None{}, e => None{}, tg => d1 => d2 => k => None{}),
            x, m, c, d, t, hz, hb,
            vmd.chk_fwd_b(x, meta, m, c, d, t, e => None{}, e => None{}, tg => d1 => d2 => k => None{},
              tg => d1 => d2 => k => hk => {==}, mp, hb, hc)))
    case 2n++f2:
      +p = Hp.Fd(3n, m, c)
      VM.vm.v_keep_elim({Hp.V.tm(2n+f2, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
        U32.is_zero(c),
        Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
          e => SS.V.tm(1n+f2, x, meta, m, Hp.Fd(2n, m, c), e),
          e => SS.V.tm(1n+f2, x, meta, m, p, e),
          tg => d1 => d2 => k => Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1),
            SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), k)),
        x, meta, m, c, d, t, h,
        +hz => +hb => +hc =>
          vmd.keep_hp(U32.is_zero(c),
            Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
              e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e),
              e => Hp.V.tm(1n+f2, x, m, p, e),
              tg => d1 => d2 => k => Hp.V.aux(m, p, tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d1),
                Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2), k)),
            x, m, c, d, t, hz,
            vmd.build_same(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
              e => SS.V.tm(1n+f2, x, meta, m, Hp.Fd(2n, m, c), e),
              e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e),
              e => SS.V.tm(1n+f2, x, meta, m, p, e),
              e => Hp.V.tm(1n+f2, x, m, p, e),
              tg => d1 => d2 => k => Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1),
                SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), k),
              tg => d1 => d2 => k => Hp.V.aux(m, p, tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d1),
                Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2), k),
              t,
              +e => +u => +he => vmd.v_tm.fwd(1n+f2, x, meta, m, Hp.Fd(2n, m, c), e, u, mp, he),
              +e => +u => +he => vmd.v_tm.fwd(1n+f2, x, meta, m, p, e, u, mp, he),
              +tg => +d1 => +d2 => k => +u => +he =>
                VM.vm.v_aux_mono(m, m, p, tg,
                  SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d1),
                  SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2),
                  k, u, {==},
                  +a => +ha => vmd.v_tm.fwd(f2, x, meta, m, Hp.Fd(2n, m, p), d1, a, mp, ha),
                  +b => +hb2 => vmd.v_tm.fwd(f2, x, meta, m, Hp.Fd(3n, m, p), d2, b, mp, hb2),
                  he),
              hb),
            vmd.chk_fwd_b(x, meta, m, c, d, t,
              e => SS.V.tm(1n+f2, x, meta, m, Hp.Fd(2n, m, c), e),
              e => SS.V.tm(1n+f2, x, meta, m, p, e),
              tg => d1 => d2 => k => Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1),
                SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), k),
              tg => d1 => d2 => k => hk =>
                VM.vm.aux_not_ref(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1),
                  SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), k, hk),
              mp, hb, hc)))

# Backward: Hp.V.tm(g, x, m, c, d) == Some{t} -> SS.V.tm(g, x, meta, m, c, d) == Some{t}
def vmd.v_tm.bwd(g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +rm: VM.RefMetaOk(x, meta, m),
  +h: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {SS.V.tm(g, x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}:
  match g:
    case 0n:
      h
    case 1n:
      VM.vm.hp_keep_elim({SS.V.tm(1n, x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
        U32.is_zero(c),
        Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
          e => None{}, e => None{}, tg => d1 => d2 => k => None{}),
        x, m, c, d, t, h,
        +hz => +hb => +hc =>
          vmd.keep_ss(U32.is_zero(c),
            Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
              e => None{}, e => None{}, tg => d1 => d2 => k => None{}),
            x, meta, m, c, d, t, hz, hb,
            vmd.chk_bwd_b(x, meta, m, c, d, t, e => None{}, e => None{}, tg => d1 => d2 => k => None{},
              tg => d1 => d2 => k => hk => {==}, rm, hz, hb, hc)))
    case 2n++f2:
      +p = Hp.Fd(3n, m, c)
      VM.vm.hp_keep_elim({SS.V.tm(2n+f2, x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
        U32.is_zero(c),
        Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
          e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e),
          e => Hp.V.tm(1n+f2, x, m, p, e),
          tg => d1 => d2 => k => Hp.V.aux(m, p, tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d1),
            Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2), k)),
        x, m, c, d, t, h,
        +hz => +hb => +hc =>
          vmd.keep_ss(U32.is_zero(c),
            Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
              e => SS.V.tm(1n+f2, x, meta, m, Hp.Fd(2n, m, c), e),
              e => SS.V.tm(1n+f2, x, meta, m, p, e),
              tg => d1 => d2 => k => Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1),
                SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), k)),
            x, meta, m, c, d, t, hz,
            vmd.build_same(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
              e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e),
              e => SS.V.tm(1n+f2, x, meta, m, Hp.Fd(2n, m, c), e),
              e => Hp.V.tm(1n+f2, x, m, p, e),
              e => SS.V.tm(1n+f2, x, meta, m, p, e),
              tg => d1 => d2 => k => Hp.V.aux(m, p, tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d1),
                Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2), k),
              tg => d1 => d2 => k => Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1),
                SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), k),
              t,
              +e => +u => +he => vmd.v_tm.bwd(1n+f2, x, meta, m, Hp.Fd(2n, m, c), e, u, rm, he),
              +e => +u => +he => vmd.v_tm.bwd(1n+f2, x, meta, m, p, e, u, rm, he),
              +tg => +d1 => +d2 => k => +u => +he =>
                VM.vm.v_aux_mono(m, m, p, tg,
                  Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d1), SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1),
                  Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2), SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2),
                  k, u, {==},
                  +a => +ha => vmd.v_tm.bwd(f2, x, meta, m, Hp.Fd(2n, m, p), d1, a, rm, ha),
                  +b => +hb2 => vmd.v_tm.bwd(f2, x, meta, m, Hp.Fd(3n, m, p), d2, b, rm, hb2),
                  he),
              hb),
            vmd.chk_bwd_b(x, meta, m, c, d, t,
              e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e),
              e => Hp.V.tm(1n+f2, x, m, p, e),
              tg => d1 => d2 => k => Hp.V.aux(m, p, tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d1),
                Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2), k),
              tg => d1 => d2 => k => hk =>
                VM.vm.aux_not_ref(m, p, tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d1),
                  Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2), k, hk),
              rm, hz, hb, hc)))

def vmd.v_tm.fwd_is(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +mp: VM.MetaPrimOk(x, meta),
  +h: {Hp.V.is(SS.V.tm(g, x, meta, m, c, d), t) == True{} : Bool}) ->
  {Hp.V.is(Hp.V.tm(g, x, m, c, d), t) == True{} : Bool}:
  VM.vm.v_is_lift(Unit, SS.V.tm(g, x, meta, m, c, d), Hp.V.tm(g, x, m, c, d), t, h,
    +u => +hu => vmd.v_tm.fwd(g, x, meta, m, c, d, u, mp, hu))

def vmd.v_tm.bwd_is(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +rm: VM.RefMetaOk(x, meta, m),
  +h: {Hp.V.is(Hp.V.tm(g, x, m, c, d), t) == True{} : Bool}) ->
  {Hp.V.is(SS.V.tm(g, x, meta, m, c, d), t) == True{} : Bool}:
  VM.vm.v_is_lift(Unit, Hp.V.tm(g, x, m, c, d), SS.V.tm(g, x, meta, m, c, d), t, h,
    +u => +hu => vmd.v_tm.bwd(g, x, meta, m, c, d, u, rm, hu))

# =============================================================================
# 2. Cell and state lemmas between HSt(crg, st) and st
# =============================================================================

def vmd.strip_st_cells(+crg: List<&2, U32>, st: Cr.Cir.State) ->
  {Lg.St.cells(SP.HSt(crg, st)) == Lg.St.cells(st) : Cr.Cir.Cells}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vmd.strip_st_next(+crg: List<&2, U32>, st: Cr.Cir.State) ->
  {Lg.St.next(SP.HSt(crg, st)) == Lg.St.next(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vmd.strip_fd0(+m: Cr.Cir.Cells, +c: U32) -> {Hp.Fd(0n, m, c) == Hp.Fd(0n, m, c) : U32}:
  {==}

def vmd.strip_fd1(+m: Cr.Cir.Cells, +c: U32) -> {Hp.Fd(1n, m, c) == Hp.Fd(1n, m, c) : U32}:
  {==}

def vmd.strip_fd2(+m: Cr.Cir.Cells, +c: U32) -> {Hp.Fd(2n, m, c) == Hp.Fd(2n, m, c) : U32}:
  {==}

def vmd.strip_fd3_non_ref(+m: Cr.Cir.Cells, +c: U32,
  +hnr: {U32.is_eq(Hp.Tg(m, c), Mc.T.ref()) == False{} : Bool},
  +hnf: {U32.is_eq(Hp.Tg(m, c), Mc.K.free()) == False{} : Bool}) ->
  {Hp.Fd(3n, m, c) == Hp.Fd(3n, m, c) : U32}:
  {==}

def vmd.strip_tg(+m: Cr.Cir.Cells, +c: U32) -> {Hp.Tg(m, c) == Hp.Tg(m, c) : U32}:
  {==}

def vmd.strip_qn(+m: Cr.Cir.Cells, +c: U32) -> {Hp.Qn(m, c) == Hp.Qn(m, c) : U32}:
  {==}

def vmd.strip_fl(+m: Cr.Cir.Cells, +c: U32, +bit: U32) -> {Hp.Fl(m, c, bit) == Hp.Fl(m, c, bit) : Bool}:
  {==}

def vmd.strip_fv(+m: Cr.Cir.Cells, +c: U32) -> {Hp.Fv(m, c) == Hp.Fv(m, c) : U32}:
  {==}

def vmd.strip_mask(+m: Cr.Cir.Cells, +c: U32) -> {Hp.V.mask(m, c) == Hp.V.mask(m, c) : U32}:
  {==}

def vmd.strip_ptrs(+m: Cr.Cir.Cells, +c: U32) -> {Hp.Ptrs(m, c) == Hp.Ptrs(m, c) : List<&2, U32>}:
  {==}

def vmd.strip_fv_kid2(+m: Cr.Cir.Cells, +c: U32) ->
  {Hp.V.fv.kid(m, c, 2n, 1) == Hp.V.fv.kid(m, c, 2n, 1) : U32}:
  {==}

def vmd.strip_fv_kid3(+m: Cr.Cir.Cells, +c: U32) ->
  {Hp.V.fv.kid(m, c, 3n, 2) == Hp.V.fv.kid(m, c, 3n, 2) : U32}:
  {==}

def vmd.strip_v_fv_kids(+m: Cr.Cir.Cells, +c: U32) -> {Hp.V.fv.kids(m, c) == Hp.V.fv.kids(m, c) : U32}:
  {==}

def vmd.strip_v_fv_ok(+m: Cr.Cir.Cells, +c: U32) -> {Hp.V.fv.ok(m, c) == Hp.V.fv.ok(m, c) : Bool}:
  {==}

def vmd.strip_all_static(cs: List<&2, U32>, +m: Cr.Cir.Cells) ->
  {Hp.V.all.static(cs, m) == Hp.V.all.static(cs, m) : Bool}:
  {==}

def vmd.strip_v_st_ok(+m: Cr.Cir.Cells, +c: U32) -> {Hp.V.st.ok(m, c) == Hp.V.st.ok(m, c) : Bool}:
  {==}

def vmd.strip_v_aux_chk(+m: Cr.Cir.Cells, +p: U32, +tg: U32) ->
  {Hp.V.aux.chk(m, p, tg) == Hp.V.aux.chk(m, p, tg) : Bool}:
  {==}

def vmd.strip_v_cells(g: Nat, +m: Cr.Cir.Cells, +c: U32) ->
  {Hp.V.cells(g, m, c) == Hp.V.cells(g, m, c) : List<&2, U32>}:
  {==}

def vmd.strip_img_bytes(n: Nat, +i: U32, +m: Cr.Cir.Cells) ->
  {Hp.ImgOK.bytes(n, i, m) == Hp.ImgOK.bytes(n, i, m) : Bool}:
  {==}

def vmd.strip_img_table.fwd(+m: Cr.Cir.Cells,
  +h: {Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()) == True{} : Bool}) ->
  {Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()) == True{} : Bool}:
  h

def vmd.strip_img_table.bwd(+m: Cr.Cir.Cells,
  +ht: {VM.TblF3Low(25n, Mc.I.table(), m) == True{} : Bool},
  +h: {Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()) == True{} : Bool}) ->
  {Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()) == True{} : Bool}:
  h

def vmd.strip_v_rc(g: Nat, +m: Cr.Cir.Cells, +c: U32, +d: Nat) ->
  {Hp.V.rc(g, m, c, d) == Hp.V.rc(g, m, c, d) : Bool}:
  {==}

def vmd.strip_free_list(n: Nat, +m: Cr.Cir.Cells, +c: U32) ->
  {Hp.Free.list(n, m, c) == Hp.Free.list(n, m, c) : Maybe<&2, List<&2, U32>>}:
  {==}

def vmd.strip_v_all_own(cs: List<&2, U32>, +x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State) ->
  {Hp.V.all.own(cs, x, SP.HSt(crg, st)) == Hp.V.all.own(cs, x, st) : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +eo : {Hp.V.own(x, SP.HSt(crg, st), c) == Hp.V.own(x, st, c) : Bool} =
        Equal.cong(U32, Bool, nx => U32.is_le(Hp.Cx.fi(x), c) && U32.is_lt(c, nx),
          Lg.St.next(SP.HSt(crg, st)), Lg.St.next(st), vmd.strip_st_next(crg, st))
      +er = vmd.strip_v_all_own(rest, x, crg, st)
      %Equal.sym(Bool, Hp.V.own(x, SP.HSt(crg, st), c), Hp.V.own(x, st, c), eo) :
        {Bool.and(_, Hp.V.all.own(rest, x, SP.HSt(crg, st))) == Hp.V.all.own(Con{c, rest}, x, st) : Bool}
      Equal.cong(Bool, Bool, z => Bool.and(Hp.V.own(x, st, c), z),
        Hp.V.all.own(rest, x, SP.HSt(crg, st)), Hp.V.all.own(rest, x, st), er)

def vmd.strip_part_of(r: Maybe<&2, List<&2, U32>>, +x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +L: List<&2, U32>) ->
  {Hp.Part.of(r, x, SP.HSt(crg, st), L) == Hp.Part.of(r, x, st, L) : Bool}:
  match r:
    case None{}:
      {==}
    case Some{+F}:
      +all = List.append(&2, U32, L, F)
      +eo = vmd.strip_v_all_own(all, x, crg, st)
      +en = vmd.strip_st_next(crg, st)
      %Equal.sym(Bool, Hp.V.all.own(all, x, SP.HSt(crg, st)), Hp.V.all.own(all, x, st), eo) :
        {Hp.V.nodup(all) && _ &&
          Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(SP.HSt(crg, st))), U32.to_nat(Hp.Cx.fi(x)))) ==
          Hp.Part.of(Some{F}, x, st, L) : Bool}
      %Equal.sym(U32, Lg.St.next(SP.HSt(crg, st)), Lg.St.next(st), en) :
        {Hp.V.nodup(all) && Hp.V.all.own(all, x, st) &&
          Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(_), U32.to_nat(Hp.Cx.fi(x)))) ==
          Hp.Part.of(Some{F}, x, st, L) : Bool}
      {==}

def vmd.strip_part(+x: Hp.Cx, +crg: List<&2, U32>, st: Cr.Cir.State, +L: List<&2, U32>) ->
  {Hp.Part(x, SP.HSt(crg, st), L) == Hp.Part(x, st, L) : Bool}:
  match st:
    case Cr.Cir.State{+rg, +m, +fr, +nx, +fi, +im, +pg, +lm, +inp, +ou, +on}:
      +s0 = {Cr.Cir.State{rg, m, fr, nx, fi, im, pg, lm, inp, ou, on} : Cr.Cir.State}
      Equal.trans(Bool,
        Hp.Part.of(Hp.Free.list(U32.to_nat(nx), m, fr), x, SP.HSt(crg, s0), L),
        Hp.Part.of(Hp.Free.list(U32.to_nat(nx), m, fr), x, SP.HSt(crg, s0), L),
        Hp.Part.of(Hp.Free.list(U32.to_nat(nx), m, fr), x, s0, L),
        Equal.cong(Maybe<&2, List<&2, U32>>, Bool, r => Hp.Part.of(r, x, SP.HSt(crg, s0), L),
          Hp.Free.list(U32.to_nat(nx), m, fr), Hp.Free.list(U32.to_nat(nx), m, fr),
          vmd.strip_free_list(U32.to_nat(nx), m, fr)),
        vmd.strip_part_of(Hp.Free.list(U32.to_nat(nx), m, fr), x, crg, s0, L))

def vmd.strip_v_refs(L: List<&2, U32>, +m: Cr.Cir.Cells, +c: U32) ->
  {Hp.V.refs(L, m, c) == Hp.V.refs(L, m, c) : Nat}:
  {==}

def vmd.strip_v_counted(+m: Cr.Cir.Cells, +c: U32) ->
  {Hp.V.counted(m, c) == Hp.V.counted(m, c) : Bool}:
  {==}

def vmd.strip_cnt_go(cs: List<&2, U32>, +m: Cr.Cir.Cells, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>) ->
  {Hp.Cnt.go(cs, m, L, rs) == Hp.Cnt.go(cs, m, L, rs) : Bool}:
  {==}

def vmd.strip_cnt(+m: Cr.Cir.Cells, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>) ->
  {Hp.Cnt(m, L, rs) == Hp.Cnt(m, L, rs) : Bool}:
  {==}

def vmd.strip_v_img(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32) ->
  {Hp.V.img(x, m, c) == Hp.V.img(x, m, c) : Bool}:
  {==}

def vmd.strip_v_in(+x: Hp.Cx, +crg: List<&2, U32>, st: Cr.Cir.State, +L: List<&2, U32>, +c: U32) ->
  {Hp.V.in(x, SP.HSt(crg, st), L, c) == Hp.V.in(x, st, L, c) : Bool}:
  match st:
    case Cr.Cir.State{_, +m, _, _, _, _, _, _, _, _, _}:
      Equal.cong(Bool, Bool, z => K.Mem(L, c) || z,
        Hp.V.img(x, m, c), Hp.V.img(x, m, c), vmd.strip_v_img(x, m, c))

def vmd.strip_v_all_in(ps: List<&2, U32>, +x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +L: List<&2, U32>) ->
  {Hp.V.all.in(ps, x, SP.HSt(crg, st), L) == Hp.V.all.in(ps, x, st, L) : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      +ep = vmd.strip_v_in(x, crg, st, L, p)
      +er = vmd.strip_v_all_in(rest, x, crg, st, L)
      %Equal.sym(Bool, Hp.V.in(x, SP.HSt(crg, st), L, p), Hp.V.in(x, st, L, p), ep) :
        {Bool.and(_, Hp.V.all.in(rest, x, SP.HSt(crg, st), L)) == Hp.V.all.in(Con{p, rest}, x, st, L) : Bool}
      Equal.cong(Bool, Bool, z => Bool.and(Hp.V.in(x, st, L, p), z),
        Hp.V.all.in(rest, x, SP.HSt(crg, st), L), Hp.V.all.in(rest, x, st, L), er)

def vmd.strip_clo_go(cs: List<&2, U32>, +x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +L: List<&2, U32>) ->
  {Hp.Clo.go(cs, x, SP.HSt(crg, st), L) == Hp.Clo.go(cs, x, st, L) : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +ep = Equal.trans(List<&2, U32>,
        Hp.Ptrs(Lg.St.cells(SP.HSt(crg, st)), c),
        Hp.Ptrs(Lg.St.cells(st), c),
        Hp.Ptrs(Lg.St.cells(st), c),
        Equal.cong(Cr.Cir.Cells, List<&2, U32>, m => Hp.Ptrs(m, c),
          Lg.St.cells(SP.HSt(crg, st)), Lg.St.cells(st), vmd.strip_st_cells(crg, st)),
        vmd.strip_ptrs(Lg.St.cells(st), c))
      +ea = Equal.trans(Bool,
        Hp.V.all.in(Hp.Ptrs(Lg.St.cells(SP.HSt(crg, st)), c), x, SP.HSt(crg, st), L),
        Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), c), x, SP.HSt(crg, st), L),
        Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), c), x, st, L),
        Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, SP.HSt(crg, st), L),
          Hp.Ptrs(Lg.St.cells(SP.HSt(crg, st)), c), Hp.Ptrs(Lg.St.cells(st), c), ep),
        vmd.strip_v_all_in(Hp.Ptrs(Lg.St.cells(st), c), x, crg, st, L))
      +er = vmd.strip_clo_go(rest, x, crg, st, L)
      %Equal.sym(Bool, Hp.V.all.in(Hp.Ptrs(Lg.St.cells(SP.HSt(crg, st)), c), x, SP.HSt(crg, st), L),
        Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), c), x, st, L), ea) :
        {Bool.and(_, Hp.Clo.go(rest, x, SP.HSt(crg, st), L)) == Hp.Clo.go(Con{c, rest}, x, st, L) : Bool}
      Equal.cong(Bool, Bool, z => Bool.and(Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), c), x, st, L), z),
        Hp.Clo.go(rest, x, SP.HSt(crg, st), L), Hp.Clo.go(rest, x, st, L), er)

def vmd.strip_clo(+x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +L: List<&2, U32>) ->
  {Hp.Clo(x, SP.HSt(crg, st), L) == Hp.Clo(x, st, L) : Bool}:
  vmd.strip_clo_go(L, x, crg, st, L)

def vmd.strip_frs_nodes(fs: List<&2, A.AF>, +m: Cr.Cir.Cells, +c: U32) ->
  {Hp.Frs.nodes(fs, m, c) == Hp.Frs.nodes(fs, m, c) : List<&2, U32>}:
  {==}

def vmd.strip_chs_nodes_go(as: List<&2, A.Ag>, +m: Cr.Cir.Cells, +c: U32) ->
  {Hp.Chs.nodes.go(as, m, c) == Hp.Chs.nodes.go(as, m, c) : List<&2, U32>}:
  {==}

def vmd.strip_chs_nodes(chs: List<&2, Hp.Ch>, +m: Cr.Cir.Cells) ->
  {Hp.Chs.nodes(chs, m) == Hp.Chs.nodes(chs, m) : List<&2, U32>}:
  {==}

def vmd.strip_v_cells_ptrs(ps: List<&2, U32>, +crg: List<&2, U32>, +st: Cr.Cir.State) ->
  {Hp.V.cells.ptrs(ps, SP.HSt(crg, st)) == Hp.V.cells.ptrs(ps, st) : List<&2, U32>}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      +eh = Equal.trans(List<&2, U32>,
        Hp.V.cells(U32.to_nat(Lg.St.next(SP.HSt(crg, st))), Lg.St.cells(SP.HSt(crg, st)), p),
        Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), p),
        Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), p),
        (%Equal.sym(U32, Lg.St.next(SP.HSt(crg, st)), Lg.St.next(st), vmd.strip_st_next(crg, st)) :
          {Hp.V.cells(U32.to_nat(_), Lg.St.cells(SP.HSt(crg, st)), p) ==
            Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), p) : List<&2, U32>}
         Equal.cong(Cr.Cir.Cells, List<&2, U32>, m => Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, p),
           Lg.St.cells(SP.HSt(crg, st)), Lg.St.cells(st), vmd.strip_st_cells(crg, st))),
        vmd.strip_v_cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), p))
      +er = vmd.strip_v_cells_ptrs(rest, crg, st)
      %Equal.sym(List<&2, U32>,
        Hp.V.cells(U32.to_nat(Lg.St.next(SP.HSt(crg, st))), Lg.St.cells(SP.HSt(crg, st)), p),
        Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), p), eh) :
        {List.append(&2, U32, _, Hp.V.cells.ptrs(rest, SP.HSt(crg, st))) == Hp.V.cells.ptrs(Con{p, rest}, st) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), p), z),
        Hp.V.cells.ptrs(rest, SP.HSt(crg, st)), Hp.V.cells.ptrs(rest, st), er)

def vmd.strip_rts_cells(rs: List<&2, Hp.Rt>, +crg: List<&2, U32>, +st: Cr.Cir.State) ->
  {Hp.Rts.cells(rs, SP.HSt(crg, st)) == Hp.Rts.cells(rs, st) : List<&2, U32>}:
  match rs:
    case Nil{}:
      {==}
    case Con{Hp.Rt{+c, +d, +t}, +rest}:
      +eh = Equal.trans(List<&2, U32>,
        Hp.V.cells(U32.to_nat(Lg.St.next(SP.HSt(crg, st))), Lg.St.cells(SP.HSt(crg, st)), c),
        Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c),
        Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c),
        (%Equal.sym(U32, Lg.St.next(SP.HSt(crg, st)), Lg.St.next(st), vmd.strip_st_next(crg, st)) :
          {Hp.V.cells(U32.to_nat(_), Lg.St.cells(SP.HSt(crg, st)), c) ==
            Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c) : List<&2, U32>}
         Equal.cong(Cr.Cir.Cells, List<&2, U32>, m => Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c),
           Lg.St.cells(SP.HSt(crg, st)), Lg.St.cells(st), vmd.strip_st_cells(crg, st))),
        vmd.strip_v_cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c))
      +er = vmd.strip_rts_cells(rest, crg, st)
      %Equal.sym(List<&2, U32>,
        Hp.V.cells(U32.to_nat(Lg.St.next(SP.HSt(crg, st))), Lg.St.cells(SP.HSt(crg, st)), c),
        Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), eh) :
        {List.append(&2, U32, _, Hp.Rts.cells(rest, SP.HSt(crg, st))) == Hp.Rts.cells(Con{Hp.Rt{c, d, t}, rest}, st) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), z),
        Hp.Rts.cells(rest, SP.HSt(crg, st)), Hp.Rts.cells(rest, st), er)

def vmd.strip_frs_cells(fs: List<&2, A.AF>, +crg: List<&2, U32>, +st: Cr.Cir.State, +c: U32) ->
  {Hp.Frs.cells(fs, SP.HSt(crg, st), c) == Hp.Frs.cells(fs, st, c) : List<&2, U32>}:
  match fs:
    case Nil{}:
      {==}
    case Con{+fr, +rest}:
      +sts = SP.HSt(crg, st)
      +ep = Equal.trans(List<&2, U32>,
        Hp.Ptrs(Lg.St.cells(sts), c), Hp.Ptrs(Lg.St.cells(st), c), Hp.Ptrs(Lg.St.cells(st), c),
        Equal.cong(Cr.Cir.Cells, List<&2, U32>, m => Hp.Ptrs(m, c), Lg.St.cells(sts), Lg.St.cells(st), vmd.strip_st_cells(crg, st)),
        vmd.strip_ptrs(Lg.St.cells(st), c))
      +ec = Equal.trans(List<&2, U32>,
        Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(sts), c), sts),
        Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), sts),
        Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, sts),
          Hp.Ptrs(Lg.St.cells(sts), c), Hp.Ptrs(Lg.St.cells(st), c), ep),
        vmd.strip_v_cells_ptrs(Hp.Ptrs(Lg.St.cells(st), c), crg, st))
      +e1 = Equal.trans(U32,
        Hp.Fd(1n, Lg.St.cells(sts), c), Hp.Fd(1n, Lg.St.cells(st), c), Hp.Fd(1n, Lg.St.cells(st), c),
        Equal.cong(Cr.Cir.Cells, U32, m => Hp.Fd(1n, m, c), Lg.St.cells(sts), Lg.St.cells(st), vmd.strip_st_cells(crg, st)),
        vmd.strip_fd1(Lg.St.cells(st), c))
      +er = Equal.trans(List<&2, U32>,
        Hp.Frs.cells(rest, sts, Hp.Fd(1n, Lg.St.cells(sts), c)),
        Hp.Frs.cells(rest, sts, Hp.Fd(1n, Lg.St.cells(st), c)),
        Hp.Frs.cells(rest, st, Hp.Fd(1n, Lg.St.cells(st), c)),
        Equal.cong(U32, List<&2, U32>, z => Hp.Frs.cells(rest, sts, z), Hp.Fd(1n, Lg.St.cells(sts), c), Hp.Fd(1n, Lg.St.cells(st), c), e1),
        vmd.strip_frs_cells(rest, crg, st, Hp.Fd(1n, Lg.St.cells(st), c)))
      %Equal.sym(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(sts), c), sts),
        Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), ec) :
        {Con{c, List.append(&2, U32, _, Hp.Frs.cells(rest, sts, Hp.Fd(1n, Lg.St.cells(sts), c)))} ==
          Hp.Frs.cells(Con{fr, rest}, st, c) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), z)},
        Hp.Frs.cells(rest, sts, Hp.Fd(1n, Lg.St.cells(sts), c)),
        Hp.Frs.cells(rest, st, Hp.Fd(1n, Lg.St.cells(st), c)), er)

def vmd.strip_chs_cells_go(as: List<&2, A.Ag>, +crg: List<&2, U32>, +st: Cr.Cir.State, +c: U32) ->
  {Hp.Chs.cells.go(as, SP.HSt(crg, st), c) == Hp.Chs.cells.go(as, st, c) : List<&2, U32>}:
  match as:
    case Nil{}:
      {==}
    case Con{+ag, +rest}:
      +sts = SP.HSt(crg, st)
      +ep = Equal.trans(List<&2, U32>,
        Hp.Ptrs(Lg.St.cells(sts), c), Hp.Ptrs(Lg.St.cells(st), c), Hp.Ptrs(Lg.St.cells(st), c),
        Equal.cong(Cr.Cir.Cells, List<&2, U32>, m => Hp.Ptrs(m, c), Lg.St.cells(sts), Lg.St.cells(st), vmd.strip_st_cells(crg, st)),
        vmd.strip_ptrs(Lg.St.cells(st), c))
      +ec = Equal.trans(List<&2, U32>,
        Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(sts), c), sts),
        Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), sts),
        Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, sts),
          Hp.Ptrs(Lg.St.cells(sts), c), Hp.Ptrs(Lg.St.cells(st), c), ep),
        vmd.strip_v_cells_ptrs(Hp.Ptrs(Lg.St.cells(st), c), crg, st))
      +e1 = Equal.trans(U32,
        Hp.Fd(1n, Lg.St.cells(sts), c), Hp.Fd(1n, Lg.St.cells(st), c), Hp.Fd(1n, Lg.St.cells(st), c),
        Equal.cong(Cr.Cir.Cells, U32, m => Hp.Fd(1n, m, c), Lg.St.cells(sts), Lg.St.cells(st), vmd.strip_st_cells(crg, st)),
        vmd.strip_fd1(Lg.St.cells(st), c))
      +er = Equal.trans(List<&2, U32>,
        Hp.Chs.cells.go(rest, sts, Hp.Fd(1n, Lg.St.cells(sts), c)),
        Hp.Chs.cells.go(rest, sts, Hp.Fd(1n, Lg.St.cells(st), c)),
        Hp.Chs.cells.go(rest, st, Hp.Fd(1n, Lg.St.cells(st), c)),
        Equal.cong(U32, List<&2, U32>, z => Hp.Chs.cells.go(rest, sts, z), Hp.Fd(1n, Lg.St.cells(sts), c), Hp.Fd(1n, Lg.St.cells(st), c), e1),
        vmd.strip_chs_cells_go(rest, crg, st, Hp.Fd(1n, Lg.St.cells(st), c)))
      %Equal.sym(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(sts), c), sts),
        Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), ec) :
        {Con{c, List.append(&2, U32, _, Hp.Chs.cells.go(rest, sts, Hp.Fd(1n, Lg.St.cells(sts), c)))} ==
          Hp.Chs.cells.go(Con{ag, rest}, st, c) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), z)},
        Hp.Chs.cells.go(rest, sts, Hp.Fd(1n, Lg.St.cells(sts), c)),
        Hp.Chs.cells.go(rest, st, Hp.Fd(1n, Lg.St.cells(st), c)), er)

def vmd.strip_chs_cells(chs: List<&2, Hp.Ch>, +crg: List<&2, U32>, +st: Cr.Cir.State) ->
  {Hp.Chs.cells(chs, SP.HSt(crg, st)) == Hp.Chs.cells(chs, st) : List<&2, U32>}:
  match chs:
    case Nil{}:
      {==}
    case Con{Hp.Ch{+c, +as}, +rest}:
      +eh = vmd.strip_chs_cells_go(as, crg, st, c)
      +er = vmd.strip_chs_cells(rest, crg, st)
      %Equal.sym(List<&2, U32>, Hp.Chs.cells.go(as, SP.HSt(crg, st), c), Hp.Chs.cells.go(as, st, c), eh) :
        {List.append(&2, U32, _, Hp.Chs.cells(rest, SP.HSt(crg, st))) == Hp.Chs.cells(Con{Hp.Ch{c, as}, rest}, st) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.Chs.cells.go(as, st, c), z),
        Hp.Chs.cells(rest, SP.HSt(crg, st)), Hp.Chs.cells(rest, st), er)

def vmd.strip_v_held(+crg: List<&2, U32>, +sp: U32, +st: Cr.Cir.State, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hsp: {Lg.St.reg(SP.HSt(crg, st), Mc.R.sp()) == sp : U32}) ->
  {Hp.V.held(SP.HSt(crg, st), rs, fs, chs) == SS.V.held(st, rs, sp, fs, chs) : List<&2, U32>}:
  +st0 = SP.HSt(crg, st)
  +er = vmd.strip_rts_cells(rs, crg, st)
  +ef = Equal.trans(List<&2, U32>,
    Hp.Frs.cells(fs, st0, Lg.St.reg(st0, Mc.R.sp())),
    Hp.Frs.cells(fs, st0, sp),
    Hp.Frs.cells(fs, st, sp),
    Equal.cong(U32, List<&2, U32>, z => Hp.Frs.cells(fs, st0, z), Lg.St.reg(st0, Mc.R.sp()), sp, hsp),
    vmd.strip_frs_cells(fs, crg, st, sp))
  +ec = vmd.strip_chs_cells(chs, crg, st)
  %Equal.sym(List<&2, U32>, Hp.Rts.cells(rs, st0), Hp.Rts.cells(rs, st), er) :
    {List.append(&2, U32, _, List.append(&2, U32, Hp.Frs.cells(fs, st0, Lg.St.reg(st0, Mc.R.sp())), Hp.Chs.cells(chs, st0))) ==
      SS.V.held(st, rs, sp, fs, chs) : List<&2, U32>}
  %Equal.sym(List<&2, U32>, Hp.Frs.cells(fs, st0, Lg.St.reg(st0, Mc.R.sp())), Hp.Frs.cells(fs, st, sp), ef) :
    {List.append(&2, U32, Hp.Rts.cells(rs, st), List.append(&2, U32, _, Hp.Chs.cells(chs, st0))) ==
      SS.V.held(st, rs, sp, fs, chs) : List<&2, U32>}
  Equal.cong(List<&2, U32>, List<&2, U32>,
    z => List.append(&2, U32, Hp.Rts.cells(rs, st), List.append(&2, U32, Hp.Frs.cells(fs, st, sp), z)),
    Hp.Chs.cells(chs, st0), Hp.Chs.cells(chs, st), ec)

def vmd.strip_cov_go(cs: List<&2, U32>, +m: Cr.Cir.Cells, +hs: List<&2, U32>) ->
  {Hp.Cov.go(cs, m, hs) == Hp.Cov.go(cs, m, hs) : Bool}:
  {==}

def vmd.strip_v_stat(L: List<&2, U32>, +m: Cr.Cir.Cells) ->
  {Hp.V.stat(L, m) == Hp.V.stat(L, m) : Nat}:
  {==}

def vmd.strip_cov(+x: Hp.Cx, +crg: List<&2, U32>, +sp: U32, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hsp: {Lg.St.reg(SP.HSt(crg, st), Mc.R.sp()) == sp : U32}) ->
  {Hp.Cov(x, SP.HSt(crg, st), L, rs, fs, chs) == SS.Cov(x, st, L, rs, sp, fs, chs) : Bool}:
  +st0 = SP.HSt(crg, st)
  +m = Lg.St.cells(st)
  +eh = vmd.strip_v_held(crg, sp, st, rs, fs, chs, hsp)
  +hs0 = Hp.V.held(st0, rs, fs, chs)
  +hs = SS.V.held(st, rs, sp, fs, chs)
  +ec0 = Equal.cong(Cr.Cir.Cells, Bool, m0 => Hp.Cov.go(L, m0, hs0), Lg.St.cells(st0), m, vmd.strip_st_cells(crg, st))
  +ec = Equal.trans(Bool, Hp.Cov.go(L, Lg.St.cells(st0), hs0), Hp.Cov.go(L, m, hs0), Hp.Cov.go(L, m, hs), ec0,
    Equal.trans(Bool, Hp.Cov.go(L, m, hs0), Hp.Cov.go(L, m, hs), Hp.Cov.go(L, m, hs),
      Equal.cong(List<&2, U32>, Bool, z => Hp.Cov.go(L, m, z), hs0, hs, eh),
      vmd.strip_cov_go(L, m, hs)))
  +ea = Equal.trans(Bool, Hp.V.all.in(hs0, x, st0, L), Hp.V.all.in(hs, x, st0, L), Hp.V.all.in(hs, x, st, L),
    Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, st0, L), hs0, hs, eh),
    vmd.strip_v_all_in(hs, x, crg, st, L))
  +es0 = Equal.cong(Cr.Cir.Cells, Nat, m0 => Hp.V.stat(L, m0), Lg.St.cells(st0), m, vmd.strip_st_cells(crg, st))
  +es = Equal.cong(Nat, Bool, z => Nat.is_le(z, 6144n), Hp.V.stat(L, Lg.St.cells(st0)), Hp.V.stat(L, m),
    Equal.trans(Nat, Hp.V.stat(L, Lg.St.cells(st0)), Hp.V.stat(L, m), Hp.V.stat(L, m), es0, vmd.strip_v_stat(L, m)))
  %Equal.sym(Bool, Hp.Cov.go(L, Lg.St.cells(st0), hs0), Hp.Cov.go(L, m, hs), ec) :
    {_ && Hp.V.all.in(hs0, x, st0, L) && Nat.is_le(Hp.V.stat(L, Lg.St.cells(st0)), 6144n) == SS.Cov(x, st, L, rs, sp, fs, chs) : Bool}
  %Equal.sym(Bool, Hp.V.all.in(hs0, x, st0, L), Hp.V.all.in(hs, x, st, L), ea) :
    {Hp.Cov.go(L, m, hs) && _ && Nat.is_le(Hp.V.stat(L, Lg.St.cells(st0)), 6144n) == SS.Cov(x, st, L, rs, sp, fs, chs) : Bool}
  %Equal.sym(Bool, Nat.is_le(Hp.V.stat(L, Lg.St.cells(st0)), 6144n), Nat.is_le(Hp.V.stat(L, m), 6144n), es) :
    {Hp.Cov.go(L, m, hs) && Hp.V.all.in(hs, x, st, L) && _ == SS.Cov(x, st, L, rs, sp, fs, chs) : Bool}
  {==}

def vmd.strip_stat_go(n: Nat, +m: Cr.Cir.Cells, +c: U32) ->
  {R.Stat.go(n, m, c) == R.Stat.go(n, m, c) : Nat}:
  {==}

def vmd.strip_stat(+crg: List<&2, U32>, st: Cr.Cir.State) ->
  {R.Stat(SP.HSt(crg, st)) == R.Stat(st) : Nat}:
  match st:
    case Cr.Cir.State{_, +m, _, +nx, +fi, _, _, _, _, _, _}:
      vmd.strip_stat_go(Nat.sub(U32.to_nat(nx), U32.to_nat(fi)), m, fi)

def vmd.strip_live(+crg: List<&2, U32>, st: Cr.Cir.State) ->
  {Hp.V.Live(SP.HSt(crg, st)) == Hp.V.Live(st) : List<&2, U32>}:
  match st:
    case Cr.Cir.State{_, +m, +fr, +nx, +fi, _, _, _, _, _, _}:
      Equal.cong(Maybe<&2, List<&2, U32>>, List<&2, U32>,
        r => Hp.V.live.go(Nat.sub(U32.to_nat(nx), U32.to_nat(fi)), fi, Hp.V.free.or(r)),
        Hp.Free.list(U32.to_nat(nx), m, fr), Hp.Free.list(U32.to_nat(nx), m, fr),
        vmd.strip_free_list(U32.to_nat(nx), m, fr))


# =============================================================================
# 3. ImgOK / Fix / Rts / Frs / Chs / CgH <-> Hp.H(HSt(crg, st))
# =============================================================================

def vmd.img_at.fwd(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +t: Bk.Term,
  +mp: VM.MetaPrimOk(x, meta),
  +h: {SS.ImgOK.at(g, x, meta, m, c, t) == True{} : Bool}) ->
  {Hp.ImgOK.at(g, x, m, c, t) == True{} : Bool}:
  +h12 = VM.vm.and_l(Hp.Fl(m, c, Mc.F.static()) && Hp.V.is(SS.V.tm(g, x, meta, m, c, 0n), t), Hp.ImgOK.within(Hp.V.cells(g, m, c), x), h)
  +h3 = VM.vm.and_r(Hp.Fl(m, c, Mc.F.static()) && Hp.V.is(SS.V.tm(g, x, meta, m, c, 0n), t), Hp.ImgOK.within(Hp.V.cells(g, m, c), x), h)
  +h1 = VM.vm.and_l(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(SS.V.tm(g, x, meta, m, c, 0n), t), h12)
  +h2 = VM.vm.and_r(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(SS.V.tm(g, x, meta, m, c, 0n), t), h12)
  +g1 : {Hp.Fl(m, c, Mc.F.static()) == True{} : Bool} =
    (%Equal.sym(Bool, Hp.Fl(m, c, Mc.F.static()), Hp.Fl(m, c, Mc.F.static()), vmd.strip_fl(m, c, Mc.F.static())) : {_ == True{} : Bool}; h1)
  +g2 = vmd.v_tm.fwd_is(g, x, meta, m, c, 0n, t, mp, h2)
  +g3 : {Hp.ImgOK.within(Hp.V.cells(g, m, c), x) == True{} : Bool} =
    (%Equal.sym(List<&2, U32>, Hp.V.cells(g, m, c), Hp.V.cells(g, m, c), vmd.strip_v_cells(g, m, c)) : {Hp.ImgOK.within(_, x) == True{} : Bool}; h3)
  VM.vm.and_i(Hp.Fl(m, c, Mc.F.static()) && Hp.V.is(Hp.V.tm(g, x, m, c, 0n), t),
    Hp.ImgOK.within(Hp.V.cells(g, m, c), x),
    VM.vm.and_i(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(Hp.V.tm(g, x, m, c, 0n), t), g1, g2), g3)

def vmd.img_at.bwd(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +t: Bk.Term,
  +rm: VM.RefMetaOk(x, meta, m),
  +h: {Hp.ImgOK.at(g, x, m, c, t) == True{} : Bool}) ->
  {SS.ImgOK.at(g, x, meta, m, c, t) == True{} : Bool}:
  +ms = m
  +h12 = VM.vm.and_l(Hp.Fl(ms, c, Mc.F.static()) && Hp.V.is(Hp.V.tm(g, x, ms, c, 0n), t), Hp.ImgOK.within(Hp.V.cells(g, ms, c), x), h)
  +h3 = VM.vm.and_r(Hp.Fl(ms, c, Mc.F.static()) && Hp.V.is(Hp.V.tm(g, x, ms, c, 0n), t), Hp.ImgOK.within(Hp.V.cells(g, ms, c), x), h)
  +h1 = VM.vm.and_l(Hp.Fl(ms, c, Mc.F.static()), Hp.V.is(Hp.V.tm(g, x, ms, c, 0n), t), h12)
  +h2 = VM.vm.and_r(Hp.Fl(ms, c, Mc.F.static()), Hp.V.is(Hp.V.tm(g, x, ms, c, 0n), t), h12)
  +g1 : {Hp.Fl(m, c, Mc.F.static()) == True{} : Bool} = (%vmd.strip_fl(m, c, Mc.F.static()) : {_ == True{} : Bool}; h1)
  +g2 = vmd.v_tm.bwd_is(g, x, meta, m, c, 0n, t, rm, h2)
  +g3 : {Hp.ImgOK.within(Hp.V.cells(g, m, c), x) == True{} : Bool} = (%vmd.strip_v_cells(g, m, c) : {Hp.ImgOK.within(_, x) == True{} : Bool}; h3)
  VM.vm.and_i(Hp.Fl(m, c, Mc.F.static()) && Hp.V.is(SS.V.tm(g, x, meta, m, c, 0n), t),
    Hp.ImgOK.within(Hp.V.cells(g, m, c), x),
    VM.vm.and_i(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(SS.V.tm(g, x, meta, m, c, 0n), t), g1, g2), g3)

def vmd.img_lab.fwd(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +i: U32, +k: List<&2, Word(8n)>,
  +mp: VM.MetaPrimOk(x, meta),
  +h: {SS.ImgOK.lab(g, x, meta, m, i, k) == True{} : Bool}) ->
  {Hp.ImgOK.lab(g, x, m, i, k) == True{} : Bool}:
  +h1 = VM.vm.and_l(U32.is_eq(Hp.Fd(2n, m, Mc.I.lab(i)), i), SS.ImgOK.at(g, x, meta, m, Mc.I.lab(i), Bk.Term.Lab{k}), h)
  +h2 = VM.vm.and_r(U32.is_eq(Hp.Fd(2n, m, Mc.I.lab(i)), i), SS.ImgOK.at(g, x, meta, m, Mc.I.lab(i), Bk.Term.Lab{k}), h)
  +g1 : {U32.is_eq(Hp.Fd(2n, m, Mc.I.lab(i)), i) == True{} : Bool} =
    (%Equal.sym(U32, Hp.Fd(2n, m, Mc.I.lab(i)), Hp.Fd(2n, m, Mc.I.lab(i)), vmd.strip_fd2(m, Mc.I.lab(i))) : {U32.is_eq(_, i) == True{} : Bool}; h1)
  VM.vm.and_i(U32.is_eq(Hp.Fd(2n, m, Mc.I.lab(i)), i), Hp.ImgOK.at(g, x, m, Mc.I.lab(i), Bk.Term.Lab{k}),
    g1, vmd.img_at.fwd(g, x, meta, m, Mc.I.lab(i), Bk.Term.Lab{k}, mp, h2))

def vmd.img_lab.bwd(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +i: U32, +k: List<&2, Word(8n)>,
  +rm: VM.RefMetaOk(x, meta, m),
  +h: {Hp.ImgOK.lab(g, x, m, i, k) == True{} : Bool}) ->
  {SS.ImgOK.lab(g, x, meta, m, i, k) == True{} : Bool}:
  +ms = m
  +h1 = VM.vm.and_l(U32.is_eq(Hp.Fd(2n, ms, Mc.I.lab(i)), i), Hp.ImgOK.at(g, x, ms, Mc.I.lab(i), Bk.Term.Lab{k}), h)
  +h2 = VM.vm.and_r(U32.is_eq(Hp.Fd(2n, ms, Mc.I.lab(i)), i), Hp.ImgOK.at(g, x, ms, Mc.I.lab(i), Bk.Term.Lab{k}), h)
  +g1 : {U32.is_eq(Hp.Fd(2n, m, Mc.I.lab(i)), i) == True{} : Bool} =
    (%vmd.strip_fd2(m, Mc.I.lab(i)) : {U32.is_eq(_, i) == True{} : Bool}; h1)
  VM.vm.and_i(U32.is_eq(Hp.Fd(2n, m, Mc.I.lab(i)), i), SS.ImgOK.at(g, x, meta, m, Mc.I.lab(i), Bk.Term.Lab{k}),
    g1, vmd.img_at.bwd(g, x, meta, m, Mc.I.lab(i), Bk.Term.Lab{k}, rm, h2))

# Generic 2-way combinator for && chains (used for 26-conjunct ImgOK.fixed)
def vmd.img_fixed.fwd(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +mp: VM.MetaPrimOk(x, meta),
  +h: {SS.ImgOK.fixed(g, x, meta, m) == True{} : Bool}) ->
  {Hp.ImgOK.fixed(g, x, m) == True{} : Bool}:
  +ms = m
  +a1 = SS.ImgOK.lab(g, x, meta, m, Mc.N.unit(), Pg.Program.name.unit())
  +a2 = a1 && SS.ImgOK.lab(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil())
  +a3 = a2 && SS.ImgOK.lab(g, x, meta, m, Mc.N.con(), Pg.Program.name.con())
  +a4 = a3 && SS.ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil())
  +a5 = a4 && SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon())
  +a6 = a5 && SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true())
  +a7 = a6 && SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false())
  +a8 = a7 && SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{}))
  +a9 = a8 && SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{}))
  +a10 = a9 && SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{}))
  +a11 = a10 && SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main())
  +a12 = a11 && SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32())
  +a13 = a12 && SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero())
  +a14 = a13 && SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ())
  +a15 = a14 && SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt())
  +a16 = a15 && SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq())
  +a17 = a16 && SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt())
  +a18 = a17 && SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([]))
  +a19 = a18 && SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{}))
  +a20 = a19 && SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{}))
  +a21 = a20 && SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{}))
  +a22 = a21 && SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n))
  +a23 = a22 && SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), []))
  +a24 = a23 && SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), []))
  +a25 = a24 && SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), []))
  +b1 = Hp.ImgOK.lab(g, x, ms, Mc.N.unit(), Pg.Program.name.unit())
  +b2 = b1 && Hp.ImgOK.lab(g, x, ms, Mc.N.nil(), Pg.Program.name.nil())
  +b3 = b2 && Hp.ImgOK.lab(g, x, ms, Mc.N.con(), Pg.Program.name.con())
  +b4 = b3 && Hp.ImgOK.lab(g, x, ms, Mc.N.wnil(), Pg.Program.name.wnil())
  +b5 = b4 && Hp.ImgOK.lab(g, x, ms, Mc.N.wcon(), Pg.Program.name.wcon())
  +b6 = b5 && Hp.ImgOK.lab(g, x, ms, Mc.N.true(), Pg.Program.name.true())
  +b7 = b6 && Hp.ImgOK.lab(g, x, ms, Mc.N.false(), Pg.Program.name.false())
  +b8 = b7 && Hp.ImgOK.lab(g, x, ms, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{}))
  +b9 = b8 && Hp.ImgOK.lab(g, x, ms, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{}))
  +b10 = b9 && Hp.ImgOK.lab(g, x, ms, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{}))
  +b11 = b10 && Hp.ImgOK.lab(g, x, ms, Mc.N.main(), Pg.Program.name.main())
  +b12 = b11 && Hp.ImgOK.lab(g, x, ms, Mc.N.u32(), Mc.Img.name.u32())
  +b13 = b12 && Hp.ImgOK.lab(g, x, ms, Mc.N.zero(), Mc.Img.name.zero())
  +b14 = b13 && Hp.ImgOK.lab(g, x, ms, Mc.N.succ(), Mc.Img.name.succ())
  +b15 = b14 && Hp.ImgOK.lab(g, x, ms, Mc.N.lt(), Mc.Img.name.lt())
  +b16 = b15 && Hp.ImgOK.lab(g, x, ms, Mc.N.eq(), Mc.Img.name.eq())
  +b17 = b16 && Hp.ImgOK.lab(g, x, ms, Mc.N.gt(), Mc.Img.name.gt())
  +b18 = b17 && Hp.ImgOK.at(g, x, ms, Mc.I.nil(), Pg.Program.bytes([]))
  +b19 = b18 && Hp.ImgOK.at(g, x, ms, Mc.I.true(), Pg.Program.bit(True{}))
  +b20 = b19 && Hp.ImgOK.at(g, x, ms, Mc.I.false(), Pg.Program.bit(False{}))
  +b21 = b20 && Hp.ImgOK.at(g, x, ms, Mc.I.wnil(), Pg.Program.word(0n, WNil{}))
  +b22 = b21 && Hp.ImgOK.at(g, x, ms, Mc.I.zero(), Hp.V.nat(0n))
  +b23 = b22 && Hp.ImgOK.at(g, x, ms, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), []))
  +b24 = b23 && Hp.ImgOK.at(g, x, ms, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), []))
  +b25 = b24 && Hp.ImgOK.at(g, x, ms, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), []))
  +h25 = VM.vm.and_l(a25, SS.ImgOK.at(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), h)
  +h24 = VM.vm.and_l(a24, SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), h25)
  +h23 = VM.vm.and_l(a23, SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), h24)
  +h22 = VM.vm.and_l(a22, SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), h23)
  +h21 = VM.vm.and_l(a21, SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)), h22)
  +h20 = VM.vm.and_l(a20, SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), h21)
  +h19 = VM.vm.and_l(a19, SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})), h20)
  +h18 = VM.vm.and_l(a18, SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})), h19)
  +h17 = VM.vm.and_l(a17, SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])), h18)
  +h16 = VM.vm.and_l(a16, SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()), h17)
  +h15 = VM.vm.and_l(a15, SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()), h16)
  +h14 = VM.vm.and_l(a14, SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()), h15)
  +h13 = VM.vm.and_l(a13, SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()), h14)
  +h12 = VM.vm.and_l(a12, SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()), h13)
  +h11 = VM.vm.and_l(a11, SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()), h12)
  +h10 = VM.vm.and_l(a10, SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()), h11)
  +h9 = VM.vm.and_l(a9, SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})), h10)
  +h8 = VM.vm.and_l(a8, SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})), h9)
  +h7 = VM.vm.and_l(a7, SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})), h8)
  +h6 = VM.vm.and_l(a6, SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false()), h7)
  +h5 = VM.vm.and_l(a5, SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true()), h6)
  +h4 = VM.vm.and_l(a4, SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon()), h5)
  +h3 = VM.vm.and_l(a3, SS.ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil()), h4)
  +h2 = VM.vm.and_l(a2, SS.ImgOK.lab(g, x, meta, m, Mc.N.con(), Pg.Program.name.con()), h3)
  +h1 = VM.vm.and_l(a1, SS.ImgOK.lab(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil()), h2)
  +g1 = vmd.img_lab.fwd(g, x, meta, m, Mc.N.unit(), Pg.Program.name.unit(), mp, h1)
  +g2 = VM.vm.and_i(b1, Hp.ImgOK.lab(g, x, ms, Mc.N.nil(), Pg.Program.name.nil()), g1, vmd.img_lab.fwd(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil(), mp, VM.vm.and_r(a1, SS.ImgOK.lab(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil()), h2)))
  +g3 = VM.vm.and_i(b2, Hp.ImgOK.lab(g, x, ms, Mc.N.con(), Pg.Program.name.con()), g2, vmd.img_lab.fwd(g, x, meta, m, Mc.N.con(), Pg.Program.name.con(), mp, VM.vm.and_r(a2, SS.ImgOK.lab(g, x, meta, m, Mc.N.con(), Pg.Program.name.con()), h3)))
  +g4 = VM.vm.and_i(b3, Hp.ImgOK.lab(g, x, ms, Mc.N.wnil(), Pg.Program.name.wnil()), g3, vmd.img_lab.fwd(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil(), mp, VM.vm.and_r(a3, SS.ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil()), h4)))
  +g5 = VM.vm.and_i(b4, Hp.ImgOK.lab(g, x, ms, Mc.N.wcon(), Pg.Program.name.wcon()), g4, vmd.img_lab.fwd(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon(), mp, VM.vm.and_r(a4, SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon()), h5)))
  +g6 = VM.vm.and_i(b5, Hp.ImgOK.lab(g, x, ms, Mc.N.true(), Pg.Program.name.true()), g5, vmd.img_lab.fwd(g, x, meta, m, Mc.N.true(), Pg.Program.name.true(), mp, VM.vm.and_r(a5, SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true()), h6)))
  +g7 = VM.vm.and_i(b6, Hp.ImgOK.lab(g, x, ms, Mc.N.false(), Pg.Program.name.false()), g6, vmd.img_lab.fwd(g, x, meta, m, Mc.N.false(), Pg.Program.name.false(), mp, VM.vm.and_r(a6, SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false()), h7)))
  +g8 = VM.vm.and_i(b7, Hp.ImgOK.lab(g, x, ms, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})), g7, vmd.img_lab.fwd(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{}), mp, VM.vm.and_r(a7, SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})), h8)))
  +g9 = VM.vm.and_i(b8, Hp.ImgOK.lab(g, x, ms, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})), g8, vmd.img_lab.fwd(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{}), mp, VM.vm.and_r(a8, SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})), h9)))
  +g10 = VM.vm.and_i(b9, Hp.ImgOK.lab(g, x, ms, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})), g9, vmd.img_lab.fwd(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{}), mp, VM.vm.and_r(a9, SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})), h10)))
  +g11 = VM.vm.and_i(b10, Hp.ImgOK.lab(g, x, ms, Mc.N.main(), Pg.Program.name.main()), g10, vmd.img_lab.fwd(g, x, meta, m, Mc.N.main(), Pg.Program.name.main(), mp, VM.vm.and_r(a10, SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()), h11)))
  +g12 = VM.vm.and_i(b11, Hp.ImgOK.lab(g, x, ms, Mc.N.u32(), Mc.Img.name.u32()), g11, vmd.img_lab.fwd(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32(), mp, VM.vm.and_r(a11, SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()), h12)))
  +g13 = VM.vm.and_i(b12, Hp.ImgOK.lab(g, x, ms, Mc.N.zero(), Mc.Img.name.zero()), g12, vmd.img_lab.fwd(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero(), mp, VM.vm.and_r(a12, SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()), h13)))
  +g14 = VM.vm.and_i(b13, Hp.ImgOK.lab(g, x, ms, Mc.N.succ(), Mc.Img.name.succ()), g13, vmd.img_lab.fwd(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ(), mp, VM.vm.and_r(a13, SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()), h14)))
  +g15 = VM.vm.and_i(b14, Hp.ImgOK.lab(g, x, ms, Mc.N.lt(), Mc.Img.name.lt()), g14, vmd.img_lab.fwd(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt(), mp, VM.vm.and_r(a14, SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()), h15)))
  +g16 = VM.vm.and_i(b15, Hp.ImgOK.lab(g, x, ms, Mc.N.eq(), Mc.Img.name.eq()), g15, vmd.img_lab.fwd(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq(), mp, VM.vm.and_r(a15, SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()), h16)))
  +g17 = VM.vm.and_i(b16, Hp.ImgOK.lab(g, x, ms, Mc.N.gt(), Mc.Img.name.gt()), g16, vmd.img_lab.fwd(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt(), mp, VM.vm.and_r(a16, SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()), h17)))
  +g18 = VM.vm.and_i(b17, Hp.ImgOK.at(g, x, ms, Mc.I.nil(), Pg.Program.bytes([])), g17, vmd.img_at.fwd(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([]), mp, VM.vm.and_r(a17, SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])), h18)))
  +g19 = VM.vm.and_i(b18, Hp.ImgOK.at(g, x, ms, Mc.I.true(), Pg.Program.bit(True{})), g18, vmd.img_at.fwd(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{}), mp, VM.vm.and_r(a18, SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})), h19)))
  +g20 = VM.vm.and_i(b19, Hp.ImgOK.at(g, x, ms, Mc.I.false(), Pg.Program.bit(False{})), g19, vmd.img_at.fwd(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{}), mp, VM.vm.and_r(a19, SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})), h20)))
  +g21 = VM.vm.and_i(b20, Hp.ImgOK.at(g, x, ms, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), g20, vmd.img_at.fwd(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{}), mp, VM.vm.and_r(a20, SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), h21)))
  +g22 = VM.vm.and_i(b21, Hp.ImgOK.at(g, x, ms, Mc.I.zero(), Hp.V.nat(0n)), g21, vmd.img_at.fwd(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n), mp, VM.vm.and_r(a21, SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)), h22)))
  +g23 = VM.vm.and_i(b22, Hp.ImgOK.at(g, x, ms, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), g22, vmd.img_at.fwd(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), []), mp, VM.vm.and_r(a22, SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), h23)))
  +g24 = VM.vm.and_i(b23, Hp.ImgOK.at(g, x, ms, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), g23, vmd.img_at.fwd(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), []), mp, VM.vm.and_r(a23, SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), h24)))
  +g25 = VM.vm.and_i(b24, Hp.ImgOK.at(g, x, ms, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), g24, vmd.img_at.fwd(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), []), mp, VM.vm.and_r(a24, SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), h25)))
  VM.vm.and_i(b25, Hp.ImgOK.at(g, x, ms, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), g25,
    vmd.img_at.fwd(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}, mp, VM.vm.and_r(a25, SS.ImgOK.at(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), h)))

def vmd.img_fixed.bwd(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +rm: VM.RefMetaOk(x, meta, m),
  +h: {Hp.ImgOK.fixed(g, x, m) == True{} : Bool}) ->
  {SS.ImgOK.fixed(g, x, meta, m) == True{} : Bool}:
  +ms = m
  +a1 = Hp.ImgOK.lab(g, x, ms, Mc.N.unit(), Pg.Program.name.unit())
  +a2 = a1 && Hp.ImgOK.lab(g, x, ms, Mc.N.nil(), Pg.Program.name.nil())
  +a3 = a2 && Hp.ImgOK.lab(g, x, ms, Mc.N.con(), Pg.Program.name.con())
  +a4 = a3 && Hp.ImgOK.lab(g, x, ms, Mc.N.wnil(), Pg.Program.name.wnil())
  +a5 = a4 && Hp.ImgOK.lab(g, x, ms, Mc.N.wcon(), Pg.Program.name.wcon())
  +a6 = a5 && Hp.ImgOK.lab(g, x, ms, Mc.N.true(), Pg.Program.name.true())
  +a7 = a6 && Hp.ImgOK.lab(g, x, ms, Mc.N.false(), Pg.Program.name.false())
  +a8 = a7 && Hp.ImgOK.lab(g, x, ms, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{}))
  +a9 = a8 && Hp.ImgOK.lab(g, x, ms, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{}))
  +a10 = a9 && Hp.ImgOK.lab(g, x, ms, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{}))
  +a11 = a10 && Hp.ImgOK.lab(g, x, ms, Mc.N.main(), Pg.Program.name.main())
  +a12 = a11 && Hp.ImgOK.lab(g, x, ms, Mc.N.u32(), Mc.Img.name.u32())
  +a13 = a12 && Hp.ImgOK.lab(g, x, ms, Mc.N.zero(), Mc.Img.name.zero())
  +a14 = a13 && Hp.ImgOK.lab(g, x, ms, Mc.N.succ(), Mc.Img.name.succ())
  +a15 = a14 && Hp.ImgOK.lab(g, x, ms, Mc.N.lt(), Mc.Img.name.lt())
  +a16 = a15 && Hp.ImgOK.lab(g, x, ms, Mc.N.eq(), Mc.Img.name.eq())
  +a17 = a16 && Hp.ImgOK.lab(g, x, ms, Mc.N.gt(), Mc.Img.name.gt())
  +a18 = a17 && Hp.ImgOK.at(g, x, ms, Mc.I.nil(), Pg.Program.bytes([]))
  +a19 = a18 && Hp.ImgOK.at(g, x, ms, Mc.I.true(), Pg.Program.bit(True{}))
  +a20 = a19 && Hp.ImgOK.at(g, x, ms, Mc.I.false(), Pg.Program.bit(False{}))
  +a21 = a20 && Hp.ImgOK.at(g, x, ms, Mc.I.wnil(), Pg.Program.word(0n, WNil{}))
  +a22 = a21 && Hp.ImgOK.at(g, x, ms, Mc.I.zero(), Hp.V.nat(0n))
  +a23 = a22 && Hp.ImgOK.at(g, x, ms, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), []))
  +a24 = a23 && Hp.ImgOK.at(g, x, ms, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), []))
  +a25 = a24 && Hp.ImgOK.at(g, x, ms, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), []))
  +b1 = SS.ImgOK.lab(g, x, meta, m, Mc.N.unit(), Pg.Program.name.unit())
  +b2 = b1 && SS.ImgOK.lab(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil())
  +b3 = b2 && SS.ImgOK.lab(g, x, meta, m, Mc.N.con(), Pg.Program.name.con())
  +b4 = b3 && SS.ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil())
  +b5 = b4 && SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon())
  +b6 = b5 && SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true())
  +b7 = b6 && SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false())
  +b8 = b7 && SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{}))
  +b9 = b8 && SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{}))
  +b10 = b9 && SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{}))
  +b11 = b10 && SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main())
  +b12 = b11 && SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32())
  +b13 = b12 && SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero())
  +b14 = b13 && SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ())
  +b15 = b14 && SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt())
  +b16 = b15 && SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq())
  +b17 = b16 && SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt())
  +b18 = b17 && SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([]))
  +b19 = b18 && SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{}))
  +b20 = b19 && SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{}))
  +b21 = b20 && SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{}))
  +b22 = b21 && SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n))
  +b23 = b22 && SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), []))
  +b24 = b23 && SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), []))
  +b25 = b24 && SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), []))
  +h25 = VM.vm.and_l(a25, Hp.ImgOK.at(g, x, ms, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), h)
  +h24 = VM.vm.and_l(a24, Hp.ImgOK.at(g, x, ms, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), h25)
  +h23 = VM.vm.and_l(a23, Hp.ImgOK.at(g, x, ms, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), h24)
  +h22 = VM.vm.and_l(a22, Hp.ImgOK.at(g, x, ms, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), h23)
  +h21 = VM.vm.and_l(a21, Hp.ImgOK.at(g, x, ms, Mc.I.zero(), Hp.V.nat(0n)), h22)
  +h20 = VM.vm.and_l(a20, Hp.ImgOK.at(g, x, ms, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), h21)
  +h19 = VM.vm.and_l(a19, Hp.ImgOK.at(g, x, ms, Mc.I.false(), Pg.Program.bit(False{})), h20)
  +h18 = VM.vm.and_l(a18, Hp.ImgOK.at(g, x, ms, Mc.I.true(), Pg.Program.bit(True{})), h19)
  +h17 = VM.vm.and_l(a17, Hp.ImgOK.at(g, x, ms, Mc.I.nil(), Pg.Program.bytes([])), h18)
  +h16 = VM.vm.and_l(a16, Hp.ImgOK.lab(g, x, ms, Mc.N.gt(), Mc.Img.name.gt()), h17)
  +h15 = VM.vm.and_l(a15, Hp.ImgOK.lab(g, x, ms, Mc.N.eq(), Mc.Img.name.eq()), h16)
  +h14 = VM.vm.and_l(a14, Hp.ImgOK.lab(g, x, ms, Mc.N.lt(), Mc.Img.name.lt()), h15)
  +h13 = VM.vm.and_l(a13, Hp.ImgOK.lab(g, x, ms, Mc.N.succ(), Mc.Img.name.succ()), h14)
  +h12 = VM.vm.and_l(a12, Hp.ImgOK.lab(g, x, ms, Mc.N.zero(), Mc.Img.name.zero()), h13)
  +h11 = VM.vm.and_l(a11, Hp.ImgOK.lab(g, x, ms, Mc.N.u32(), Mc.Img.name.u32()), h12)
  +h10 = VM.vm.and_l(a10, Hp.ImgOK.lab(g, x, ms, Mc.N.main(), Pg.Program.name.main()), h11)
  +h9 = VM.vm.and_l(a9, Hp.ImgOK.lab(g, x, ms, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})), h10)
  +h8 = VM.vm.and_l(a8, Hp.ImgOK.lab(g, x, ms, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})), h9)
  +h7 = VM.vm.and_l(a7, Hp.ImgOK.lab(g, x, ms, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})), h8)
  +h6 = VM.vm.and_l(a6, Hp.ImgOK.lab(g, x, ms, Mc.N.false(), Pg.Program.name.false()), h7)
  +h5 = VM.vm.and_l(a5, Hp.ImgOK.lab(g, x, ms, Mc.N.true(), Pg.Program.name.true()), h6)
  +h4 = VM.vm.and_l(a4, Hp.ImgOK.lab(g, x, ms, Mc.N.wcon(), Pg.Program.name.wcon()), h5)
  +h3 = VM.vm.and_l(a3, Hp.ImgOK.lab(g, x, ms, Mc.N.wnil(), Pg.Program.name.wnil()), h4)
  +h2 = VM.vm.and_l(a2, Hp.ImgOK.lab(g, x, ms, Mc.N.con(), Pg.Program.name.con()), h3)
  +h1 = VM.vm.and_l(a1, Hp.ImgOK.lab(g, x, ms, Mc.N.nil(), Pg.Program.name.nil()), h2)
  +g1 = vmd.img_lab.bwd(g, x, meta, m, Mc.N.unit(), Pg.Program.name.unit(), rm, h1)
  +g2 = VM.vm.and_i(b1, SS.ImgOK.lab(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil()), g1, vmd.img_lab.bwd(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil(), rm, VM.vm.and_r(a1, Hp.ImgOK.lab(g, x, ms, Mc.N.nil(), Pg.Program.name.nil()), h2)))
  +g3 = VM.vm.and_i(b2, SS.ImgOK.lab(g, x, meta, m, Mc.N.con(), Pg.Program.name.con()), g2, vmd.img_lab.bwd(g, x, meta, m, Mc.N.con(), Pg.Program.name.con(), rm, VM.vm.and_r(a2, Hp.ImgOK.lab(g, x, ms, Mc.N.con(), Pg.Program.name.con()), h3)))
  +g4 = VM.vm.and_i(b3, SS.ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil()), g3, vmd.img_lab.bwd(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil(), rm, VM.vm.and_r(a3, Hp.ImgOK.lab(g, x, ms, Mc.N.wnil(), Pg.Program.name.wnil()), h4)))
  +g5 = VM.vm.and_i(b4, SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon()), g4, vmd.img_lab.bwd(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon(), rm, VM.vm.and_r(a4, Hp.ImgOK.lab(g, x, ms, Mc.N.wcon(), Pg.Program.name.wcon()), h5)))
  +g6 = VM.vm.and_i(b5, SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true()), g5, vmd.img_lab.bwd(g, x, meta, m, Mc.N.true(), Pg.Program.name.true(), rm, VM.vm.and_r(a5, Hp.ImgOK.lab(g, x, ms, Mc.N.true(), Pg.Program.name.true()), h6)))
  +g7 = VM.vm.and_i(b6, SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false()), g6, vmd.img_lab.bwd(g, x, meta, m, Mc.N.false(), Pg.Program.name.false(), rm, VM.vm.and_r(a6, Hp.ImgOK.lab(g, x, ms, Mc.N.false(), Pg.Program.name.false()), h7)))
  +g8 = VM.vm.and_i(b7, SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})), g7, vmd.img_lab.bwd(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{}), rm, VM.vm.and_r(a7, Hp.ImgOK.lab(g, x, ms, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})), h8)))
  +g9 = VM.vm.and_i(b8, SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})), g8, vmd.img_lab.bwd(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{}), rm, VM.vm.and_r(a8, Hp.ImgOK.lab(g, x, ms, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})), h9)))
  +g10 = VM.vm.and_i(b9, SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})), g9, vmd.img_lab.bwd(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{}), rm, VM.vm.and_r(a9, Hp.ImgOK.lab(g, x, ms, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})), h10)))
  +g11 = VM.vm.and_i(b10, SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()), g10, vmd.img_lab.bwd(g, x, meta, m, Mc.N.main(), Pg.Program.name.main(), rm, VM.vm.and_r(a10, Hp.ImgOK.lab(g, x, ms, Mc.N.main(), Pg.Program.name.main()), h11)))
  +g12 = VM.vm.and_i(b11, SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()), g11, vmd.img_lab.bwd(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32(), rm, VM.vm.and_r(a11, Hp.ImgOK.lab(g, x, ms, Mc.N.u32(), Mc.Img.name.u32()), h12)))
  +g13 = VM.vm.and_i(b12, SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()), g12, vmd.img_lab.bwd(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero(), rm, VM.vm.and_r(a12, Hp.ImgOK.lab(g, x, ms, Mc.N.zero(), Mc.Img.name.zero()), h13)))
  +g14 = VM.vm.and_i(b13, SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()), g13, vmd.img_lab.bwd(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ(), rm, VM.vm.and_r(a13, Hp.ImgOK.lab(g, x, ms, Mc.N.succ(), Mc.Img.name.succ()), h14)))
  +g15 = VM.vm.and_i(b14, SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()), g14, vmd.img_lab.bwd(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt(), rm, VM.vm.and_r(a14, Hp.ImgOK.lab(g, x, ms, Mc.N.lt(), Mc.Img.name.lt()), h15)))
  +g16 = VM.vm.and_i(b15, SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()), g15, vmd.img_lab.bwd(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq(), rm, VM.vm.and_r(a15, Hp.ImgOK.lab(g, x, ms, Mc.N.eq(), Mc.Img.name.eq()), h16)))
  +g17 = VM.vm.and_i(b16, SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()), g16, vmd.img_lab.bwd(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt(), rm, VM.vm.and_r(a16, Hp.ImgOK.lab(g, x, ms, Mc.N.gt(), Mc.Img.name.gt()), h17)))
  +g18 = VM.vm.and_i(b17, SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])), g17, vmd.img_at.bwd(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([]), rm, VM.vm.and_r(a17, Hp.ImgOK.at(g, x, ms, Mc.I.nil(), Pg.Program.bytes([])), h18)))
  +g19 = VM.vm.and_i(b18, SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})), g18, vmd.img_at.bwd(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{}), rm, VM.vm.and_r(a18, Hp.ImgOK.at(g, x, ms, Mc.I.true(), Pg.Program.bit(True{})), h19)))
  +g20 = VM.vm.and_i(b19, SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})), g19, vmd.img_at.bwd(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{}), rm, VM.vm.and_r(a19, Hp.ImgOK.at(g, x, ms, Mc.I.false(), Pg.Program.bit(False{})), h20)))
  +g21 = VM.vm.and_i(b20, SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), g20, vmd.img_at.bwd(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{}), rm, VM.vm.and_r(a20, Hp.ImgOK.at(g, x, ms, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), h21)))
  +g22 = VM.vm.and_i(b21, SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)), g21, vmd.img_at.bwd(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n), rm, VM.vm.and_r(a21, Hp.ImgOK.at(g, x, ms, Mc.I.zero(), Hp.V.nat(0n)), h22)))
  +g23 = VM.vm.and_i(b22, SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), g22, vmd.img_at.bwd(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), []), rm, VM.vm.and_r(a22, Hp.ImgOK.at(g, x, ms, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), h23)))
  +g24 = VM.vm.and_i(b23, SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), g23, vmd.img_at.bwd(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), []), rm, VM.vm.and_r(a23, Hp.ImgOK.at(g, x, ms, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), h24)))
  +g25 = VM.vm.and_i(b24, SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), g24, vmd.img_at.bwd(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), []), rm, VM.vm.and_r(a24, Hp.ImgOK.at(g, x, ms, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), h25)))
  VM.vm.and_i(b25, SS.ImgOK.at(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), g25,
    vmd.img_at.bwd(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}, rm, VM.vm.and_r(a25, Hp.ImgOK.at(g, x, ms, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), h)))

def vmd.img_bodies.fwd(dl: List<&2, Bk.Def>, +g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +at: U32,
  +mp: VM.MetaPrimOk(x, meta), +hic: {Hp.ImgOK.cg(x, m) == True{} : Bool},
  +h: {SS.ImgOK.bodies(dl, g, x, meta, m, at) == True{} : Bool}) ->
  {Hp.ImgOK.bodies(dl, g, x, m, at) == True{} : Bool}:
  match dl:
    case Nil{}:
      %Equal.sym(Bool, Hp.ImgOK.bodies([], g, x, m, at), Hp.ImgOK.cg(x, m), VM.vm.bodies_nil.hp(g, x, m, at)) :
        {_ == True{} : Bool}
      hic
    case Con{Bk.Def{_, _, +v, _}, +rest}:
      +p1 = Bool.not(U32.is_zero(at))
      +p2 = U32.is_le(at, Hp.Cx.im(x))
      +p3 = SS.ImgOK.at(g, x, meta, m, at, v)
      +p4 = SS.ImgOK.bodies(rest, g, x, meta, m, U32.add(at, Mc.Img.size(v)))
      +h123 = VM.vm.and_l(p1 && p2 && p3, p4, h)
      +h4 = VM.vm.and_r(p1 && p2 && p3, p4, h)
      +h12 = VM.vm.and_l(p1 && p2, p3, h123)
      +h3 = VM.vm.and_r(p1 && p2, p3, h123)
      VM.vm.and_i(p1 && p2 && Hp.ImgOK.at(g, x, m, at, v),
        Hp.ImgOK.bodies(rest, g, x, m, U32.add(at, Mc.Img.size(v))),
        VM.vm.and_i(p1 && p2, Hp.ImgOK.at(g, x, m, at, v), h12, vmd.img_at.fwd(g, x, meta, m, at, v, mp, h3)),
        vmd.img_bodies.fwd(rest, g, x, meta, m, U32.add(at, Mc.Img.size(v)), mp, hic, h4))

def vmd.img_bodies.bwd(dl: List<&2, Bk.Def>, +g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +at: U32,
  +rm: VM.RefMetaOk(x, meta, m),
  +h: {Hp.ImgOK.bodies(dl, g, x, m, at) == True{} : Bool}) ->
  {SS.ImgOK.bodies(dl, g, x, meta, m, at) == True{} : Bool}:
  match dl:
    case Nil{}:
      %Equal.sym(Bool, SS.ImgOK.bodies([], g, x, meta, m, at), Hp.ImgOK.low(x, m), VM.vm.bodies_nil.ss(g, x, meta, m, at)) :
        {_ == True{} : Bool}
      VM.vm.img_low.of_cg(x, m, {(%VM.vm.bodies_nil.hp(g, x, m, at) : {_ == True{} : Bool}; h) : {Hp.ImgOK.cg(x, m) == True{} : Bool}})
    case Con{Bk.Def{_, _, +v, _}, +rest}:
      +ms = m
      +p1 = Bool.not(U32.is_zero(at))
      +p2 = U32.is_le(at, Hp.Cx.im(x))
      +p3 = Hp.ImgOK.at(g, x, ms, at, v)
      +p4 = Hp.ImgOK.bodies(rest, g, x, ms, U32.add(at, Mc.Img.size(v)))
      +h123 = VM.vm.and_l(p1 && p2 && p3, p4, h)
      +h4 = VM.vm.and_r(p1 && p2 && p3, p4, h)
      +h12 = VM.vm.and_l(p1 && p2, p3, h123)
      +h3 = VM.vm.and_r(p1 && p2, p3, h123)
      VM.vm.and_i(p1 && p2 && SS.ImgOK.at(g, x, meta, m, at, v),
        SS.ImgOK.bodies(rest, g, x, meta, m, U32.add(at, Mc.Img.size(v))),
        VM.vm.and_i(p1 && p2, SS.ImgOK.at(g, x, meta, m, at, v), h12, vmd.img_at.bwd(g, x, meta, m, at, v, rm, h3)),
        vmd.img_bodies.bwd(rest, g, x, meta, m, U32.add(at, Mc.Img.size(v)), rm, h4))

def vmd.img_ok.fwd(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +mp: VM.MetaPrimOk(x, meta), +hic: {Hp.ImgOK.cg(x, m) == True{} : Bool},
  +h: {SS.ImgOK(x, meta, m) == True{} : Bool}) ->
  {Hp.ImgOK(x, m) == True{} : Bool}:
  +ms = m
  +g = U32.to_nat(Hp.Cx.im(x))
  +p1 = U32.is_le(307, Hp.Cx.im(x))
  +p2 = SS.ImgOK.fixed(g, x, meta, m)
  +p3 = Hp.ImgOK.bytes(256n, 0, m)
  +p4 = Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table())
  +p5 = SS.ImgOK.bodies(Hp.Cx.ds(x), g, x, meta, m, Mc.I.book())
  +h1234 = VM.vm.and_l(p1 && p2 && p3 && p4, p5, h)
  +h5 = VM.vm.and_r(p1 && p2 && p3 && p4, p5, h)
  +h123 = VM.vm.and_l(p1 && p2 && p3, p4, h1234)
  +h4 = VM.vm.and_r(p1 && p2 && p3, p4, h1234)
  +h12 = VM.vm.and_l(p1 && p2, p3, h123)
  +h3 = VM.vm.and_r(p1 && p2, p3, h123)
  +h1 = VM.vm.and_l(p1, p2, h12)
  +h2 = VM.vm.and_r(p1, p2, h12)
  +g2 = vmd.img_fixed.fwd(g, x, meta, m, mp, h2)
  +g3 : {Hp.ImgOK.bytes(256n, 0, ms) == True{} : Bool} =
    (%Equal.sym(Bool, Hp.ImgOK.bytes(256n, 0, ms), p3, vmd.strip_img_bytes(256n, 0, m)) : {_ == True{} : Bool}; h3)
  +g4 = vmd.strip_img_table.fwd(m, h4)
  +g5 = vmd.img_bodies.fwd(Hp.Cx.ds(x), g, x, meta, m, Mc.I.book(), mp, hic, h5)
  +q2 = Hp.ImgOK.fixed(g, x, ms)
  +q3 = Hp.ImgOK.bytes(256n, 0, ms)
  +q4 = Hp.ImgOK.table(Mc.Img.table([]), ms, Mc.I.table())
  +q5 = Hp.ImgOK.bodies(Hp.Cx.ds(x), g, x, ms, Mc.I.book())
  Hp.ImgOK.fold(x, m, VM.vm.and_i(p1 && q2 && q3 && q4, q5,
    VM.vm.and_i(p1 && q2 && q3, q4,
      VM.vm.and_i(p1 && q2, q3, VM.vm.and_i(p1, q2, h1, g2), g3), g4), g5))

def vmd.img_ok.bwd(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +rm: VM.RefMetaOk(x, meta, m),
  +h: {Hp.ImgOK(x, m) == True{} : Bool}) ->
  {SS.ImgOK(x, meta, m) == True{} : Bool}:
  +ms = m
  +g = U32.to_nat(Hp.Cx.im(x))
  +p1 = U32.is_le(307, Hp.Cx.im(x))
  +p2 = Hp.ImgOK.fixed(g, x, ms)
  +p3 = Hp.ImgOK.bytes(256n, 0, ms)
  +p4 = Hp.ImgOK.table(Mc.Img.table([]), ms, Mc.I.table())
  +p5 = Hp.ImgOK.bodies(Hp.Cx.ds(x), g, x, ms, Mc.I.book())
  +hu = Hp.ImgOK.unf(x, m, h)
  +h1234 = VM.vm.and_l(p1 && p2 && p3 && p4, p5, hu)
  +h5 = VM.vm.and_r(p1 && p2 && p3 && p4, p5, hu)
  +h123 = VM.vm.and_l(p1 && p2 && p3, p4, h1234)
  +h4 = VM.vm.and_r(p1 && p2 && p3, p4, h1234)
  +h12 = VM.vm.and_l(p1 && p2, p3, h123)
  +h3 = VM.vm.and_r(p1 && p2, p3, h123)
  +h1 = VM.vm.and_l(p1, p2, h12)
  +h2 = VM.vm.and_r(p1, p2, h12)
  +g2 = vmd.img_fixed.bwd(g, x, meta, m, rm, h2)
  +g3 : {Hp.ImgOK.bytes(256n, 0, m) == True{} : Bool} =
    (%vmd.strip_img_bytes(256n, 0, m) : {_ == True{} : Bool}; h3)
  +htbl = VM.vm.and_r(U32.is_le(307, Hp.Cx.im(x)), VM.TblF3Low(25n, Mc.I.table(), m),
    VM.vm.and_l(U32.is_le(307, Hp.Cx.im(x)) && VM.TblF3Low(25n, Mc.I.table(), m), VM.RefMetaOk.go(Hp.Cx.img(x), x, meta, m, 0n), rm))
  +g4 = vmd.strip_img_table.bwd(m, htbl, h4)
  +g5 = vmd.img_bodies.bwd(Hp.Cx.ds(x), g, x, meta, m, Mc.I.book(), rm, h5)
  +q2 = SS.ImgOK.fixed(g, x, meta, m)
  +q3 = Hp.ImgOK.bytes(256n, 0, m)
  +q4 = Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table())
  +q5 = SS.ImgOK.bodies(Hp.Cx.ds(x), g, x, meta, m, Mc.I.book())
  VM.vm.and_i(p1 && q2 && q3 && q4, q5,
    VM.vm.and_i(p1 && q2 && q3, q4,
      VM.vm.and_i(p1 && q2, q3, VM.vm.and_i(p1, q2, h1, g2), g3), g4), g5)

# Fix / Room / V.held.at / Rts / Frs / Chs / CgH <-> Hp.H
def vmd.fix.fwd(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +crg: List<&2, U32>, st: Cr.Cir.State,
  +mp: VM.MetaPrimOk(x, meta), +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +hlen: {List.length(&2, U32, crg) == Mc.Mach.regs() : Nat},
  +h: {SS.Fix(x, meta, nregs, st) == True{} : Bool}) ->
  {Hp.Fix(x, SP.HSt(crg, st)) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+rg, +m, +fr, +nx, +fi, +im, +pg, +lm, +inp, +ou, +on}:
      +p1 = SS.ImgOK(x, meta, m)
      +p2 = U32.is_eq(Hp.Cx.im(x), im)
      +p3 = U32.is_eq(Hp.Cx.fi(x), fi)
      +p4 = U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x))
      +p5 = U32.is_le(Hp.Cx.fi(x), nx)
      +p6 = U32.is_le(nx, 268435456)
      +p7 = Nat.is_le(nregs, List.length(&2, U32, rg))
      +p8 = U32.is_zero(on)
      +p9 = Hp.V.no_out(ou)
      +p10 = U32.is_zero(fr) || Cr.Cir.is_cell(fr, im, fi, nx)
      +h9 = VM.vm.and_l(p1 && p2 && p3 && p4 && p5 && p6 && p7 && p8 && p9, p10, h)
      +g10 = VM.vm.and_r(p1 && p2 && p3 && p4 && p5 && p6 && p7 && p8 && p9, p10, h)
      +h8 = VM.vm.and_l(p1 && p2 && p3 && p4 && p5 && p6 && p7 && p8, p9, h9)
      +g9 = VM.vm.and_r(p1 && p2 && p3 && p4 && p5 && p6 && p7 && p8, p9, h9)
      +h7 = VM.vm.and_l(p1 && p2 && p3 && p4 && p5 && p6 && p7, p8, h8)
      +g8 = VM.vm.and_r(p1 && p2 && p3 && p4 && p5 && p6 && p7, p8, h8)
      +h6 = VM.vm.and_l(p1 && p2 && p3 && p4 && p5 && p6, p7, h7)
      +h5 = VM.vm.and_l(p1 && p2 && p3 && p4 && p5, p6, h6)
      +g6 = VM.vm.and_r(p1 && p2 && p3 && p4 && p5, p6, h6)
      +h4 = VM.vm.and_l(p1 && p2 && p3 && p4, p5, h5)
      +g5 = VM.vm.and_r(p1 && p2 && p3 && p4, p5, h5)
      +h3 = VM.vm.and_l(p1 && p2 && p3, p4, h4)
      +g4 = VM.vm.and_r(p1 && p2 && p3, p4, h4)
      +h2 = VM.vm.and_l(p1 && p2, p3, h3)
      +g3 = VM.vm.and_r(p1 && p2, p3, h3)
      +h1 = VM.vm.and_l(p1, p2, h2)
      +g2 = VM.vm.and_r(p1, p2, h2)
      +q1 = Hp.ImgOK(x, m)
      +g1 = vmd.img_ok.fwd(x, meta, m, mp, hic, h1)
      +q7 = Nat.is_eq(List.length(&2, U32, crg), Mc.Mach.regs())
      +g7 : {q7 == True{} : Bool} = (%Equal.sym(Nat, List.length(&2, U32, crg), Mc.Mach.regs(), hlen) : {Nat.is_eq(_, Mc.Mach.regs()) == True{} : Bool}; {==})
      +r2 = VM.vm.and_i(q1, p2, g1, g2)
      +r3 = VM.vm.and_i(q1 && p2, p3, r2, g3)
      +r4 = VM.vm.and_i(q1 && p2 && p3, p4, r3, g4)
      +r5 = VM.vm.and_i(q1 && p2 && p3 && p4, p5, r4, g5)
      +r6 = VM.vm.and_i(q1 && p2 && p3 && p4 && p5, p6, r5, g6)
      +r7 = VM.vm.and_i(q1 && p2 && p3 && p4 && p5 && p6, q7, r6, g7)
      +r8 = VM.vm.and_i(q1 && p2 && p3 && p4 && p5 && p6 && q7, p8, r7, g8)
      +r9 = VM.vm.and_i(q1 && p2 && p3 && p4 && p5 && p6 && q7 && p8, p9, r8, g9)
      VM.vm.and_i(q1 && p2 && p3 && p4 && p5 && p6 && q7 && p8 && p9, p10, r9, g10)

def vmd.fix.bwd(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +crg: List<&2, U32>, st: Cr.Cir.State,
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hnr: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +h: {Hp.Fix(x, SP.HSt(crg, st)) == True{} : Bool}) ->
  {SS.Fix(x, meta, nregs, st) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+rg, +m, +fr, +nx, +fi, +im, +pg, +lm, +inp, +ou, +on}:
      +p1 = Hp.ImgOK(x, m)
      +p2 = U32.is_eq(Hp.Cx.im(x), im)
      +p3 = U32.is_eq(Hp.Cx.fi(x), fi)
      +p4 = U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x))
      +p5 = U32.is_le(Hp.Cx.fi(x), nx)
      +p6 = U32.is_le(nx, 268435456)
      +p7 = Nat.is_eq(List.length(&2, U32, crg), Mc.Mach.regs())
      +p8 = U32.is_zero(on)
      +p9 = Hp.V.no_out(ou)
      +p10 = U32.is_zero(fr) || Cr.Cir.is_cell(fr, im, fi, nx)
      +h9 = VM.vm.and_l(p1 && p2 && p3 && p4 && p5 && p6 && p7 && p8 && p9, p10, h)
      +g10 = VM.vm.and_r(p1 && p2 && p3 && p4 && p5 && p6 && p7 && p8 && p9, p10, h)
      +h8 = VM.vm.and_l(p1 && p2 && p3 && p4 && p5 && p6 && p7 && p8, p9, h9)
      +g9 = VM.vm.and_r(p1 && p2 && p3 && p4 && p5 && p6 && p7 && p8, p9, h9)
      +h7 = VM.vm.and_l(p1 && p2 && p3 && p4 && p5 && p6 && p7, p8, h8)
      +g8 = VM.vm.and_r(p1 && p2 && p3 && p4 && p5 && p6 && p7, p8, h8)
      +h6 = VM.vm.and_l(p1 && p2 && p3 && p4 && p5 && p6, p7, h7)
      +h5 = VM.vm.and_l(p1 && p2 && p3 && p4 && p5, p6, h6)
      +g6 = VM.vm.and_r(p1 && p2 && p3 && p4 && p5, p6, h6)
      +h4 = VM.vm.and_l(p1 && p2 && p3 && p4, p5, h5)
      +g5 = VM.vm.and_r(p1 && p2 && p3 && p4, p5, h5)
      +h3 = VM.vm.and_l(p1 && p2 && p3, p4, h4)
      +g4 = VM.vm.and_r(p1 && p2 && p3, p4, h4)
      +h2 = VM.vm.and_l(p1 && p2, p3, h3)
      +g3 = VM.vm.and_r(p1 && p2, p3, h3)
      +h1 = VM.vm.and_l(p1, p2, h2)
      +g2 = VM.vm.and_r(p1, p2, h2)
      +q1 = SS.ImgOK(x, meta, m)
      +g1 = vmd.img_ok.bwd(x, meta, m, rm, h1)
      +q7 = Nat.is_le(nregs, List.length(&2, U32, rg))
      +r2 = VM.vm.and_i(q1, p2, g1, g2)
      +r3 = VM.vm.and_i(q1 && p2, p3, r2, g3)
      +r4 = VM.vm.and_i(q1 && p2 && p3, p4, r3, g4)
      +r5 = VM.vm.and_i(q1 && p2 && p3 && p4, p5, r4, g5)
      +r6 = VM.vm.and_i(q1 && p2 && p3 && p4 && p5, p6, r5, g6)
      +r7 = VM.vm.and_i(q1 && p2 && p3 && p4 && p5 && p6, q7, r6, hnr)
      +r8 = VM.vm.and_i(q1 && p2 && p3 && p4 && p5 && p6 && q7, p8, r7, g8)
      +r9 = VM.vm.and_i(q1 && p2 && p3 && p4 && p5 && p6 && q7 && p8, p9, r8, g9)
      VM.vm.and_i(q1 && p2 && p3 && p4 && p5 && p6 && q7 && p8 && p9, p10, r9, g10)

def vmd.v_held_at.fwd(+x: Hp.Cx, +meta: Mc.Img.Trie, +crg: List<&2, U32>, +st: Cr.Cir.State, +c: U32, +d: Nat, +t: Bk.Term,
  +mp: VM.MetaPrimOk(x, meta),
  +h: {SS.V.held.at(x, meta, st, c, d, t) == True{} : Bool}) ->
  {Hp.V.held.at(x, SP.HSt(crg, st), c, d, t) == True{} : Bool}:
  +st0 = SP.HSt(crg, st)
  +nx = Lg.St.next(st)
  +m = Lg.St.cells(st)
  +h1 = VM.vm.and_l(Hp.V.is(SS.V.at(x, meta, st, c, d), t), Hp.V.rc(U32.to_nat(nx), m, c, d), h)
  +h2 = VM.vm.and_r(Hp.V.is(SS.V.at(x, meta, st, c, d), t), Hp.V.rc(U32.to_nat(nx), m, c, d), h)
  +g1 : {Hp.V.is(Hp.V.at(x, st0, c, d), t) == True{} : Bool} =
    %Equal.sym(U32, Lg.St.next(st0), nx, vmd.strip_st_next(crg, st)) : {Hp.V.is(Hp.V.tm(U32.to_nat(_), x, Lg.St.cells(st0), c, d), t) == True{} : Bool}
    %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st0), m, vmd.strip_st_cells(crg, st)) : {Hp.V.is(Hp.V.tm(U32.to_nat(nx), x, _, c, d), t) == True{} : Bool}
    vmd.v_tm.fwd_is(U32.to_nat(nx), x, meta, m, c, d, t, mp, h1)
  +g2 : {Hp.V.rc(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st0), c, d) == True{} : Bool} =
    %Equal.sym(U32, Lg.St.next(st0), nx, vmd.strip_st_next(crg, st)) : {Hp.V.rc(U32.to_nat(_), Lg.St.cells(st0), c, d) == True{} : Bool}
    %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st0), m, vmd.strip_st_cells(crg, st)) : {Hp.V.rc(U32.to_nat(nx), _, c, d) == True{} : Bool}
    %Equal.sym(Bool, Hp.V.rc(U32.to_nat(nx), m, c, d), Hp.V.rc(U32.to_nat(nx), m, c, d), vmd.strip_v_rc(U32.to_nat(nx), m, c, d)) : {_ == True{} : Bool}
    h2
  VM.vm.and_i(Hp.V.is(Hp.V.at(x, st0, c, d), t), Hp.V.rc(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st0), c, d), g1, g2)

def vmd.v_held_at.bwd(+x: Hp.Cx, +meta: Mc.Img.Trie, +crg: List<&2, U32>, +st: Cr.Cir.State, +c: U32, +d: Nat, +t: Bk.Term,
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +h: {Hp.V.held.at(x, SP.HSt(crg, st), c, d, t) == True{} : Bool}) ->
  {SS.V.held.at(x, meta, st, c, d, t) == True{} : Bool}:
  +st0 = SP.HSt(crg, st)
  +nx = Lg.St.next(st)
  +m = Lg.St.cells(st)
  +h1 = VM.vm.and_l(Hp.V.is(Hp.V.at(x, st0, c, d), t), Hp.V.rc(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st0), c, d), h)
  +h2 = VM.vm.and_r(Hp.V.is(Hp.V.at(x, st0, c, d), t), Hp.V.rc(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st0), c, d), h)
  +h1a : {Hp.V.is(Hp.V.tm(U32.to_nat(nx), x, m, c, d), t) == True{} : Bool} =
    %vmd.strip_st_next(crg, st) : {Hp.V.is(Hp.V.tm(U32.to_nat(_), x, m, c, d), t) == True{} : Bool}
    %vmd.strip_st_cells(crg, st) : {Hp.V.is(Hp.V.tm(U32.to_nat(Lg.St.next(st0)), x, _, c, d), t) == True{} : Bool}
    h1
  +h2a : {Hp.V.rc(U32.to_nat(nx), m, c, d) == True{} : Bool} =
    %vmd.strip_st_next(crg, st) : {Hp.V.rc(U32.to_nat(_), m, c, d) == True{} : Bool}
    %vmd.strip_st_cells(crg, st) : {Hp.V.rc(U32.to_nat(Lg.St.next(st0)), _, c, d) == True{} : Bool}
    h2
  +g1 = vmd.v_tm.bwd_is(U32.to_nat(nx), x, meta, m, c, d, t, rm, h1a)
  +g2 : {Hp.V.rc(U32.to_nat(nx), m, c, d) == True{} : Bool} =
    (%vmd.strip_v_rc(U32.to_nat(nx), m, c, d) : {_ == True{} : Bool}; h2a)
  VM.vm.and_i(Hp.V.is(SS.V.at(x, meta, st, c, d), t), Hp.V.rc(U32.to_nat(nx), m, c, d), g1, g2)

def vmd.strip_st_is_cell(+crg: List<&2, U32>, st: Cr.Cir.State, +c: U32) ->
  {Cr.Cir.is_cell(c, Lg.St.image(SP.HSt(crg, st)), Lg.St.first(SP.HSt(crg, st)), Lg.St.next(SP.HSt(crg, st))) ==
    Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vmd.strip_v_own(+x: Hp.Cx, +crg: List<&2, U32>, st: Cr.Cir.State, +c: U32) ->
  {Hp.V.own(x, SP.HSt(crg, st), c) == Hp.V.own(x, st, c) : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vmd.rts.fwd(rs: List<&2, Hp.Rt>, +x: Hp.Cx, +meta: Mc.Img.Trie, +crg: List<&2, U32>, +st: Cr.Cir.State,
  +mp: VM.MetaPrimOk(x, meta),
  +h: {SS.Rts(rs, x, meta, st) == True{} : Bool}) ->
  {Hp.Rts(rs, x, SP.HSt(crg, st)) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{Hp.Rt{+c, +d, +t}, +rest}:
      +st0 = SP.HSt(crg, st)
      +p1 = Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)
      +p2 = Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
      +p3 = SS.V.held.at(x, meta, st, c, d, t)
      +p4 = SS.Rts(rest, x, meta, st)
      +h123 = VM.vm.and_l(p1 && p2 && p3, p4, h)
      +h4 = VM.vm.and_r(p1 && p2 && p3, p4, h)
      +h12 = VM.vm.and_l(p1 && p2, p3, h123)
      +h3 = VM.vm.and_r(p1 && p2, p3, h123)
      +h1 = VM.vm.and_l(p1, p2, h12)
      +h2 = VM.vm.and_r(p1, p2, h12)
      +q1 = Hp.V.own(x, st0, c) || Hp.V.img(x, Lg.St.cells(st0), c)
      +q2 = Cr.Cir.is_cell(c, Lg.St.image(st0), Lg.St.first(st0), Lg.St.next(st0))
      +q3 = Hp.V.held.at(x, st0, c, d, t)
      +g1 : {q1 == True{} : Bool} =
        %Equal.sym(Bool, Hp.V.own(x, st0, c), Hp.V.own(x, st, c), vmd.strip_v_own(x, crg, st, c)) : {_ || Hp.V.img(x, Lg.St.cells(st0), c) == True{} : Bool}
        %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st0), Lg.St.cells(st), vmd.strip_st_cells(crg, st)) : {Hp.V.own(x, st, c) || Hp.V.img(x, _, c) == True{} : Bool}
        %Equal.sym(Bool, Hp.V.img(x, Lg.St.cells(st), c), Hp.V.img(x, Lg.St.cells(st), c), vmd.strip_v_img(x, Lg.St.cells(st), c)) : {Hp.V.own(x, st, c) || _ == True{} : Bool}
        h1
      +g2 : {q2 == True{} : Bool} = (%Equal.sym(Bool, q2, p2, vmd.strip_st_is_cell(crg, st, c)) : {_ == True{} : Bool}; h2)
      +g3 = vmd.v_held_at.fwd(x, meta, crg, st, c, d, t, mp, h3)
      +g4 = vmd.rts.fwd(rest, x, meta, crg, st, mp, h4)
      VM.vm.and_i(q1 && q2 && q3, Hp.Rts(rest, x, st0), VM.vm.and_i(q1 && q2, q3, VM.vm.and_i(q1, q2, g1, g2), g3), g4)

def vmd.rts.bwd(rs: List<&2, Hp.Rt>, +x: Hp.Cx, +meta: Mc.Img.Trie, +crg: List<&2, U32>, +st: Cr.Cir.State,
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +h: {Hp.Rts(rs, x, SP.HSt(crg, st)) == True{} : Bool}) ->
  {SS.Rts(rs, x, meta, st) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{Hp.Rt{+c, +d, +t}, +rest}:
      +st0 = SP.HSt(crg, st)
      +p1 = Hp.V.own(x, st0, c) || Hp.V.img(x, Lg.St.cells(st0), c)
      +p2 = Cr.Cir.is_cell(c, Lg.St.image(st0), Lg.St.first(st0), Lg.St.next(st0))
      +p3 = Hp.V.held.at(x, st0, c, d, t)
      +p4 = Hp.Rts(rest, x, st0)
      +h123 = VM.vm.and_l(p1 && p2 && p3, p4, h)
      +h4 = VM.vm.and_r(p1 && p2 && p3, p4, h)
      +h12 = VM.vm.and_l(p1 && p2, p3, h123)
      +h3 = VM.vm.and_r(p1 && p2, p3, h123)
      +h1 = VM.vm.and_l(p1, p2, h12)
      +h2 = VM.vm.and_r(p1, p2, h12)
      +q1 = Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)
      +q2 = Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
      +q3 = SS.V.held.at(x, meta, st, c, d, t)
      +g1 : {q1 == True{} : Bool} =
        %vmd.strip_v_own(x, crg, st, c) : {_ || Hp.V.img(x, Lg.St.cells(st), c) == True{} : Bool}
        %vmd.strip_v_img(x, Lg.St.cells(st), c) : {Hp.V.own(x, st0, c) || _ == True{} : Bool}
        %vmd.strip_st_cells(crg, st) : {Hp.V.own(x, st0, c) || Hp.V.img(x, _, c) == True{} : Bool}
        h1
      +g2 : {q2 == True{} : Bool} = (%vmd.strip_st_is_cell(crg, st, c) : {_ == True{} : Bool}; h2)
      +g3 = vmd.v_held_at.bwd(x, meta, crg, st, c, d, t, rm, h3)
      +g4 = vmd.rts.bwd(rest, x, meta, crg, st, rm, h4)
      VM.vm.and_i(q1 && q2 && q3, SS.Rts(rest, x, meta, st), VM.vm.and_i(q1 && q2, q3, VM.vm.and_i(q1, q2, g1, g2), g3), g4)

def vmd.v_frame_b.fwd(k: A.FK, +x: Hp.Cx, +meta: Mc.Img.Trie, +crg: List<&2, U32>, +st: Cr.Cir.State, +c: U32, +b: Bk.Term,
  +mp: VM.MetaPrimOk(x, meta),
  +h: {SS.V.frame.b(k, x, meta, st, c, b) == True{} : Bool}) ->
  {Hp.V.frame.b(k, x, SP.HSt(crg, st), c, b) == True{} : Bool}:
  match k:
    case A.FK.rwt{}:
      vmd.v_held_at.fwd(x, meta, crg, st, c, 0n, b, mp, h)
    case A.FK.arg{}: {==}
    case A.FK.val{}: {==}
    case A.FK.fun{}: {==}
    case A.FK.let{}: {==}
    case A.FK.tupb{}: {==}
    case A.FK.tupa{}: {==}
    case A.FK.minb{}: {==}
    case A.FK.mina{}: {==}

def vmd.v_frame_b.bwd(k: A.FK, +x: Hp.Cx, +meta: Mc.Img.Trie, +crg: List<&2, U32>, +st: Cr.Cir.State, +c: U32, +b: Bk.Term,
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +h: {Hp.V.frame.b(k, x, SP.HSt(crg, st), c, b) == True{} : Bool}) ->
  {SS.V.frame.b(k, x, meta, st, c, b) == True{} : Bool}:
  match k:
    case A.FK.rwt{}:
      vmd.v_held_at.bwd(x, meta, crg, st, c, 0n, b, rm, h)
    case A.FK.arg{}: {==}
    case A.FK.val{}: {==}
    case A.FK.fun{}: {==}
    case A.FK.let{}: {==}
    case A.FK.tupb{}: {==}
    case A.FK.tupa{}: {==}
    case A.FK.minb{}: {==}
    case A.FK.mina{}: {==}

def vmd.v_frame.fwd(+x: Hp.Cx, +meta: Mc.Img.Trie, +crg: List<&2, U32>, +st: Cr.Cir.State, +c: U32, fr: A.AF,
  +mp: VM.MetaPrimOk(x, meta),
  +h: {SS.V.frame(x, meta, st, c, fr) == True{} : Bool}) ->
  {Hp.V.frame(x, SP.HSt(crg, st), c, fr) == True{} : Bool}:
  match fr:
    case A.AF{+kind, +q, +k, +a, +b}:
      +st0 = SP.HSt(crg, st)
      +m = Lg.St.cells(st)
      +m0 = Lg.St.cells(st0)
      +em = vmd.strip_st_cells(crg, st)
      +p1 = Bool.not(Hp.Fl(m, c, Mc.F.static()))
      +p2 = U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind))
      +p3 = U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q))
      +p4 = Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k)
      +p5 = SS.V.held.at(x, meta, st, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a)
      +p6 = SS.V.frame.b(kind, x, meta, st, Hp.Fd(3n, m, c), b)
      +h12345 = VM.vm.and_l(p1 && p2 && p3 && p4 && p5, p6, h)
      +h6 = VM.vm.and_r(p1 && p2 && p3 && p4 && p5, p6, h)
      +h1234 = VM.vm.and_l(p1 && p2 && p3 && p4, p5, h12345)
      +h5 = VM.vm.and_r(p1 && p2 && p3 && p4, p5, h12345)
      +h123 = VM.vm.and_l(p1 && p2 && p3, p4, h1234)
      +h4 = VM.vm.and_r(p1 && p2 && p3, p4, h1234)
      +h12 = VM.vm.and_l(p1 && p2, p3, h123)
      +h3 = VM.vm.and_r(p1 && p2, p3, h123)
      +h1 = VM.vm.and_l(p1, p2, h12)
      +h2 = VM.vm.and_r(p1, p2, h12)
      +etk = VM.vm.u32_eq_ok(Hp.Tg(m, c), A.FK.tag(kind), h2)
      +hnr : {U32.is_eq(Hp.Tg(m, c), Mc.T.ref()) == False{} : Bool} =
        (%Equal.sym(U32, Hp.Tg(m, c), A.FK.tag(kind), etk) : {U32.is_eq(_, Mc.T.ref()) == False{} : Bool}; VM.vm.fk_tag_ne_ref(kind))
      +hnf : {U32.is_eq(Hp.Tg(m, c), Mc.K.free()) == False{} : Bool} =
        (%Equal.sym(U32, Hp.Tg(m, c), A.FK.tag(kind), etk) : {U32.is_eq(_, Mc.K.free()) == False{} : Bool}; VM.vm.fk_tag_ne_free(kind))
      +ef2 = Equal.trans(U32, Hp.Fd(2n, m0, c), Hp.Fd(2n, m, c), Hp.Fd(2n, m, c),
        Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, c), m0, m, em), vmd.strip_fd2(m, c))
      +ef3 = Equal.trans(U32, Hp.Fd(3n, m0, c), Hp.Fd(3n, m, c), Hp.Fd(3n, m, c),
        Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(3n, z, c), m0, m, em), vmd.strip_fd3_non_ref(m, c, hnr, hnf))
      +q1 = Bool.not(Hp.Fl(m0, c, Mc.F.static()))
      +q2 = U32.is_eq(Hp.Tg(m0, c), A.FK.tag(kind))
      +q3 = U32.is_eq(Hp.Qn(m0, c), Mc.Img.quan(q))
      +q4 = Hp.V.beq(Hp.Fl(m0, c, Mc.F.known()), k)
      +q5 = Hp.V.held.at(x, st0, Hp.Fd(2n, m0, c), Hp.V.FK.depth(kind), a)
      +q6 = Hp.V.frame.b(kind, x, st0, Hp.Fd(3n, m0, c), b)
      +g1 : {q1 == True{} : Bool} =
        %Equal.sym(Cr.Cir.Cells, m0, m, em) : {Bool.not(Hp.Fl(_, c, Mc.F.static())) == True{} : Bool}
        %Equal.sym(Bool, Hp.Fl(m, c, Mc.F.static()), Hp.Fl(m, c, Mc.F.static()), vmd.strip_fl(m, c, Mc.F.static())) : {Bool.not(_) == True{} : Bool}
        h1
      +g2 : {q2 == True{} : Bool} =
        %Equal.sym(Cr.Cir.Cells, m0, m, em) : {U32.is_eq(Hp.Tg(_, c), A.FK.tag(kind)) == True{} : Bool}
        %Equal.sym(U32, Hp.Tg(m, c), Hp.Tg(m, c), vmd.strip_tg(m, c)) : {U32.is_eq(_, A.FK.tag(kind)) == True{} : Bool}
        h2
      +g3 : {q3 == True{} : Bool} =
        %Equal.sym(Cr.Cir.Cells, m0, m, em) : {U32.is_eq(Hp.Qn(_, c), Mc.Img.quan(q)) == True{} : Bool}
        %Equal.sym(U32, Hp.Qn(m, c), Hp.Qn(m, c), vmd.strip_qn(m, c)) : {U32.is_eq(_, Mc.Img.quan(q)) == True{} : Bool}
        h3
      +g4 : {q4 == True{} : Bool} =
        %Equal.sym(Cr.Cir.Cells, m0, m, em) : {Hp.V.beq(Hp.Fl(_, c, Mc.F.known()), k) == True{} : Bool}
        %Equal.sym(Bool, Hp.Fl(m, c, Mc.F.known()), Hp.Fl(m, c, Mc.F.known()), vmd.strip_fl(m, c, Mc.F.known())) : {Hp.V.beq(_, k) == True{} : Bool}
        h4
      +g5 : {q5 == True{} : Bool} =
        %Equal.sym(U32, Hp.Fd(2n, m0, c), Hp.Fd(2n, m, c), ef2) : {Hp.V.held.at(x, st0, _, Hp.V.FK.depth(kind), a) == True{} : Bool}
        vmd.v_held_at.fwd(x, meta, crg, st, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a, mp, h5)
      +g6 : {q6 == True{} : Bool} =
        %Equal.sym(U32, Hp.Fd(3n, m0, c), Hp.Fd(3n, m, c), ef3) : {Hp.V.frame.b(kind, x, st0, _, b) == True{} : Bool}
        vmd.v_frame_b.fwd(kind, x, meta, crg, st, Hp.Fd(3n, m, c), b, mp, h6)
      VM.vm.and_i(q1 && q2 && q3 && q4 && q5, q6,
        VM.vm.and_i(q1 && q2 && q3 && q4, q5,
          VM.vm.and_i(q1 && q2 && q3, q4, VM.vm.and_i(q1 && q2, q3, VM.vm.and_i(q1, q2, g1, g2), g3), g4), g5), g6)

def vmd.v_frame.bwd(+x: Hp.Cx, +meta: Mc.Img.Trie, +crg: List<&2, U32>, +st: Cr.Cir.State, +c: U32, fr: A.AF,
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +h: {Hp.V.frame(x, SP.HSt(crg, st), c, fr) == True{} : Bool}) ->
  {SS.V.frame(x, meta, st, c, fr) == True{} : Bool}:
  match fr:
    case A.AF{+kind, +q, +k, +a, +b}:
      +st0 = SP.HSt(crg, st)
      +m = Lg.St.cells(st)
      +m0 = Lg.St.cells(st0)
      +em = vmd.strip_st_cells(crg, st)
      +p1 = Bool.not(Hp.Fl(m0, c, Mc.F.static()))
      +p2 = U32.is_eq(Hp.Tg(m0, c), A.FK.tag(kind))
      +p3 = U32.is_eq(Hp.Qn(m0, c), Mc.Img.quan(q))
      +p4 = Hp.V.beq(Hp.Fl(m0, c, Mc.F.known()), k)
      +p5 = Hp.V.held.at(x, st0, Hp.Fd(2n, m0, c), Hp.V.FK.depth(kind), a)
      +p6 = Hp.V.frame.b(kind, x, st0, Hp.Fd(3n, m0, c), b)
      +h12345 = VM.vm.and_l(p1 && p2 && p3 && p4 && p5, p6, h)
      +h6 = VM.vm.and_r(p1 && p2 && p3 && p4 && p5, p6, h)
      +h1234 = VM.vm.and_l(p1 && p2 && p3 && p4, p5, h12345)
      +h5 = VM.vm.and_r(p1 && p2 && p3 && p4, p5, h12345)
      +h123 = VM.vm.and_l(p1 && p2 && p3, p4, h1234)
      +h4 = VM.vm.and_r(p1 && p2 && p3, p4, h1234)
      +h12 = VM.vm.and_l(p1 && p2, p3, h123)
      +h3 = VM.vm.and_r(p1 && p2, p3, h123)
      +h1 = VM.vm.and_l(p1, p2, h12)
      +h2 = VM.vm.and_r(p1, p2, h12)
      +q1 = Bool.not(Hp.Fl(m, c, Mc.F.static()))
      +q2 = U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind))
      +q3 = U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q))
      +q4 = Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k)
      +q5 = SS.V.held.at(x, meta, st, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a)
      +q6 = SS.V.frame.b(kind, x, meta, st, Hp.Fd(3n, m, c), b)
      +g1 : {q1 == True{} : Bool} =
        %vmd.strip_fl(m, c, Mc.F.static()) : {Bool.not(_) == True{} : Bool}
        %em : {Bool.not(Hp.Fl(_, c, Mc.F.static())) == True{} : Bool}
        h1
      +g2 : {q2 == True{} : Bool} =
        %vmd.strip_tg(m, c) : {U32.is_eq(_, A.FK.tag(kind)) == True{} : Bool}
        %em : {U32.is_eq(Hp.Tg(_, c), A.FK.tag(kind)) == True{} : Bool}
        h2
      +g3 : {q3 == True{} : Bool} =
        %vmd.strip_qn(m, c) : {U32.is_eq(_, Mc.Img.quan(q)) == True{} : Bool}
        %em : {U32.is_eq(Hp.Qn(_, c), Mc.Img.quan(q)) == True{} : Bool}
        h3
      +g4 : {q4 == True{} : Bool} =
        %vmd.strip_fl(m, c, Mc.F.known()) : {Hp.V.beq(_, k) == True{} : Bool}
        %em : {Hp.V.beq(Hp.Fl(_, c, Mc.F.known()), k) == True{} : Bool}
        h4
      +etk = VM.vm.u32_eq_ok(Hp.Tg(m, c), A.FK.tag(kind), g2)
      +hnr : {U32.is_eq(Hp.Tg(m, c), Mc.T.ref()) == False{} : Bool} =
        (%Equal.sym(U32, Hp.Tg(m, c), A.FK.tag(kind), etk) : {U32.is_eq(_, Mc.T.ref()) == False{} : Bool}; VM.vm.fk_tag_ne_ref(kind))
      +hnf : {U32.is_eq(Hp.Tg(m, c), Mc.K.free()) == False{} : Bool} =
        (%Equal.sym(U32, Hp.Tg(m, c), A.FK.tag(kind), etk) : {U32.is_eq(_, Mc.K.free()) == False{} : Bool}; VM.vm.fk_tag_ne_free(kind))
      +ef2 = Equal.trans(U32, Hp.Fd(2n, m0, c), Hp.Fd(2n, m, c), Hp.Fd(2n, m, c),
        Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, c), m0, m, em), vmd.strip_fd2(m, c))
      +ef3 = Equal.trans(U32, Hp.Fd(3n, m0, c), Hp.Fd(3n, m, c), Hp.Fd(3n, m, c),
        Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(3n, z, c), m0, m, em), vmd.strip_fd3_non_ref(m, c, hnr, hnf))
      +g5 = vmd.v_held_at.bwd(x, meta, crg, st, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a, rm,
        (%ef2 : {Hp.V.held.at(x, st0, _, Hp.V.FK.depth(kind), a) == True{} : Bool}; h5))
      +g6 = vmd.v_frame_b.bwd(kind, x, meta, crg, st, Hp.Fd(3n, m, c), b, rm,
        (%ef3 : {Hp.V.frame.b(kind, x, st0, _, b) == True{} : Bool}; h6))
      VM.vm.and_i(q1 && q2 && q3 && q4 && q5, q6,
        VM.vm.and_i(q1 && q2 && q3 && q4, q5,
          VM.vm.and_i(q1 && q2 && q3, q4, VM.vm.and_i(q1 && q2, q3, VM.vm.and_i(q1, q2, g1, g2), g3), g4), g5), g6)

def vmd.frs_go.fwd(fs: List<&2, A.AF>, +x: Hp.Cx, +meta: Mc.Img.Trie, +crg: List<&2, U32>, +st: Cr.Cir.State, +c: U32,
  +mp: VM.MetaPrimOk(x, meta),
  +h: {SS.Frs.go(fs, x, meta, st, c) == True{} : Bool}) ->
  {Hp.Frs.go(fs, x, SP.HSt(crg, st), c) == True{} : Bool}:
  match fs:
    case Nil{}:
      h
    case Con{+fr, +rest}:
      +st0 = SP.HSt(crg, st)
      +m = Lg.St.cells(st)
      +m0 = Lg.St.cells(st0)
      +p1 = Hp.V.own(x, st, c)
      +p2 = Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
      +p3 = SS.V.frame(x, meta, st, c, fr)
      +p4 = SS.Frs.go(rest, x, meta, st, Hp.Fd(1n, m, c))
      +h123 = VM.vm.and_l(p1 && p2 && p3, p4, h)
      +h4 = VM.vm.and_r(p1 && p2 && p3, p4, h)
      +h12 = VM.vm.and_l(p1 && p2, p3, h123)
      +h3 = VM.vm.and_r(p1 && p2, p3, h123)
      +h1 = VM.vm.and_l(p1, p2, h12)
      +h2 = VM.vm.and_r(p1, p2, h12)
      +ef1 = Equal.trans(U32, Hp.Fd(1n, m0, c), Hp.Fd(1n, m, c), Hp.Fd(1n, m, c),
        Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(1n, z, c), m0, m, vmd.strip_st_cells(crg, st)), vmd.strip_fd1(m, c))
      +q1 = Hp.V.own(x, st0, c)
      +q2 = Cr.Cir.is_cell(c, Lg.St.image(st0), Lg.St.first(st0), Lg.St.next(st0))
      +q3 = Hp.V.frame(x, st0, c, fr)
      +q4 = Hp.Frs.go(rest, x, st0, Hp.Fd(1n, m0, c))
      +g1 : {q1 == True{} : Bool} = (%Equal.sym(Bool, q1, p1, vmd.strip_v_own(x, crg, st, c)) : {_ == True{} : Bool}; h1)
      +g2 : {q2 == True{} : Bool} = (%Equal.sym(Bool, q2, p2, vmd.strip_st_is_cell(crg, st, c)) : {_ == True{} : Bool}; h2)
      +g3 = vmd.v_frame.fwd(x, meta, crg, st, c, fr, mp, h3)
      +g4 : {q4 == True{} : Bool} =
        %Equal.sym(U32, Hp.Fd(1n, m0, c), Hp.Fd(1n, m, c), ef1) : {Hp.Frs.go(rest, x, st0, _) == True{} : Bool}
        vmd.frs_go.fwd(rest, x, meta, crg, st, Hp.Fd(1n, m, c), mp, h4)
      VM.vm.and_i(q1 && q2 && q3, q4, VM.vm.and_i(q1 && q2, q3, VM.vm.and_i(q1, q2, g1, g2), g3), g4)

def vmd.frs_go.bwd(fs: List<&2, A.AF>, +x: Hp.Cx, +meta: Mc.Img.Trie, +crg: List<&2, U32>, +st: Cr.Cir.State, +c: U32,
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +h: {Hp.Frs.go(fs, x, SP.HSt(crg, st), c) == True{} : Bool}) ->
  {SS.Frs.go(fs, x, meta, st, c) == True{} : Bool}:
  match fs:
    case Nil{}:
      h
    case Con{+fr, +rest}:
      +st0 = SP.HSt(crg, st)
      +m = Lg.St.cells(st)
      +m0 = Lg.St.cells(st0)
      +p1 = Hp.V.own(x, st0, c)
      +p2 = Cr.Cir.is_cell(c, Lg.St.image(st0), Lg.St.first(st0), Lg.St.next(st0))
      +p3 = Hp.V.frame(x, st0, c, fr)
      +p4 = Hp.Frs.go(rest, x, st0, Hp.Fd(1n, m0, c))
      +h123 = VM.vm.and_l(p1 && p2 && p3, p4, h)
      +h4 = VM.vm.and_r(p1 && p2 && p3, p4, h)
      +h12 = VM.vm.and_l(p1 && p2, p3, h123)
      +h3 = VM.vm.and_r(p1 && p2, p3, h123)
      +h1 = VM.vm.and_l(p1, p2, h12)
      +h2 = VM.vm.and_r(p1, p2, h12)
      +ef1 = Equal.trans(U32, Hp.Fd(1n, m0, c), Hp.Fd(1n, m, c), Hp.Fd(1n, m, c),
        Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(1n, z, c), m0, m, vmd.strip_st_cells(crg, st)), vmd.strip_fd1(m, c))
      +q1 = Hp.V.own(x, st, c)
      +q2 = Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
      +q3 = SS.V.frame(x, meta, st, c, fr)
      +q4 = SS.Frs.go(rest, x, meta, st, Hp.Fd(1n, m, c))
      +g1 : {q1 == True{} : Bool} = (%vmd.strip_v_own(x, crg, st, c) : {_ == True{} : Bool}; h1)
      +g2 : {q2 == True{} : Bool} = (%vmd.strip_st_is_cell(crg, st, c) : {_ == True{} : Bool}; h2)
      +g3 = vmd.v_frame.bwd(x, meta, crg, st, c, fr, rm, h3)
      +g4 = vmd.frs_go.bwd(rest, x, meta, crg, st, Hp.Fd(1n, m, c), rm,
        (%ef1 : {Hp.Frs.go(rest, x, st0, _) == True{} : Bool}; h4))
      VM.vm.and_i(q1 && q2 && q3, q4, VM.vm.and_i(q1 && q2, q3, VM.vm.and_i(q1, q2, g1, g2), g3), g4)

def vmd.frs.fwd(+fs: List<&2, A.AF>, +x: Hp.Cx, +meta: Mc.Img.Trie, +crg: List<&2, U32>, +sp: U32, +st: Cr.Cir.State,
  +mp: VM.MetaPrimOk(x, meta),
  +hsp: {Lg.St.reg(SP.HSt(crg, st), Mc.R.sp()) == sp : U32},
  +h: {SS.Frs(fs, x, meta, st, sp) == True{} : Bool}) ->
  {Hp.Frs(fs, x, SP.HSt(crg, st)) == True{} : Bool}:
  +st0 = SP.HSt(crg, st)
  +h1 = VM.vm.and_l(SS.Frs.go(fs, x, meta, st, sp), Hp.V.nodup(Hp.Frs.nodes(fs, Lg.St.cells(st), sp)), h)
  +h2 = VM.vm.and_r(SS.Frs.go(fs, x, meta, st, sp), Hp.V.nodup(Hp.Frs.nodes(fs, Lg.St.cells(st), sp)), h)
  +g1 : {Hp.Frs.go(fs, x, st0, Lg.St.reg(st0, Mc.R.sp())) == True{} : Bool} =
    %Equal.sym(U32, Lg.St.reg(st0, Mc.R.sp()), sp, hsp) : {Hp.Frs.go(fs, x, st0, _) == True{} : Bool}
    vmd.frs_go.fwd(fs, x, meta, crg, st, sp, mp, h1)
  +g2 : {Hp.V.nodup(Hp.Frs.nodes(fs, Lg.St.cells(st0), Lg.St.reg(st0, Mc.R.sp()))) == True{} : Bool} =
    %Equal.sym(U32, Lg.St.reg(st0, Mc.R.sp()), sp, hsp) : {Hp.V.nodup(Hp.Frs.nodes(fs, Lg.St.cells(st0), _)) == True{} : Bool}
    %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st0), Lg.St.cells(st), vmd.strip_st_cells(crg, st)) : {Hp.V.nodup(Hp.Frs.nodes(fs, _, sp)) == True{} : Bool}
    %Equal.sym(List<&2, U32>, Hp.Frs.nodes(fs, Lg.St.cells(st), sp), Hp.Frs.nodes(fs, Lg.St.cells(st), sp), vmd.strip_frs_nodes(fs, Lg.St.cells(st), sp)) : {Hp.V.nodup(_) == True{} : Bool}
    h2
  VM.vm.and_i(Hp.Frs.go(fs, x, st0, Lg.St.reg(st0, Mc.R.sp())), Hp.V.nodup(Hp.Frs.nodes(fs, Lg.St.cells(st0), Lg.St.reg(st0, Mc.R.sp()))), g1, g2)

def vmd.frs.bwd(+fs: List<&2, A.AF>, +x: Hp.Cx, +meta: Mc.Img.Trie, +crg: List<&2, U32>, +sp: U32, +st: Cr.Cir.State,
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hsp: {Lg.St.reg(SP.HSt(crg, st), Mc.R.sp()) == sp : U32},
  +h: {Hp.Frs(fs, x, SP.HSt(crg, st)) == True{} : Bool}) ->
  {SS.Frs(fs, x, meta, st, sp) == True{} : Bool}:
  +st0 = SP.HSt(crg, st)
  +h1 = VM.vm.and_l(Hp.Frs.go(fs, x, st0, Lg.St.reg(st0, Mc.R.sp())), Hp.V.nodup(Hp.Frs.nodes(fs, Lg.St.cells(st0), Lg.St.reg(st0, Mc.R.sp()))), h)
  +h2 = VM.vm.and_r(Hp.Frs.go(fs, x, st0, Lg.St.reg(st0, Mc.R.sp())), Hp.V.nodup(Hp.Frs.nodes(fs, Lg.St.cells(st0), Lg.St.reg(st0, Mc.R.sp()))), h)
  +g1 = vmd.frs_go.bwd(fs, x, meta, crg, st, sp, rm,
    (%hsp : {Hp.Frs.go(fs, x, st0, _) == True{} : Bool}; h1))
  +g2 : {Hp.V.nodup(Hp.Frs.nodes(fs, Lg.St.cells(st), sp)) == True{} : Bool} =
    %vmd.strip_frs_nodes(fs, Lg.St.cells(st), sp) : {Hp.V.nodup(_) == True{} : Bool}
    %vmd.strip_st_cells(crg, st) : {Hp.V.nodup(Hp.Frs.nodes(fs, _, sp)) == True{} : Bool}
    %hsp : {Hp.V.nodup(Hp.Frs.nodes(fs, Lg.St.cells(st0), _)) == True{} : Bool}
    h2
  VM.vm.and_i(SS.Frs.go(fs, x, meta, st, sp), Hp.V.nodup(Hp.Frs.nodes(fs, Lg.St.cells(st), sp)), g1, g2)

def vmd.chs_go.fwd(as: List<&2, A.Ag>, +x: Hp.Cx, +meta: Mc.Img.Trie, +crg: List<&2, U32>, +st: Cr.Cir.State, +c: U32,
  +mp: VM.MetaPrimOk(x, meta),
  +h: {SS.Chs.go(as, x, meta, st, c) == True{} : Bool}) ->
  {Hp.Chs.go(as, x, SP.HSt(crg, st), c) == True{} : Bool}:
  match as:
    case Nil{}:
      h
    case Con{+ag, +rest}:
      +st0 = SP.HSt(crg, st)
      +m = Lg.St.cells(st)
      +m0 = Lg.St.cells(st0)
      +em = vmd.strip_st_cells(crg, st)
      +p1 = Hp.V.own(x, st, c)
      +p2 = Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
      +p3 = Bool.not(Hp.Fl(m, c, Mc.F.static()))
      +p4 = U32.is_eq(Hp.Tg(m, c), Mc.K.arg())
      +p5 = U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag)))
      +p6 = Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag))
      +p7 = SS.V.held.at(x, meta, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag))
      +p8 = SS.Chs.go(rest, x, meta, st, Hp.Fd(1n, m, c))
      +h7 = VM.vm.and_l(p1 && p2 && p3 && p4 && p5 && p6 && p7, p8, h)
      +h8 = VM.vm.and_r(p1 && p2 && p3 && p4 && p5 && p6 && p7, p8, h)
      +h6 = VM.vm.and_l(p1 && p2 && p3 && p4 && p5 && p6, p7, h7)
      +h7b = VM.vm.and_r(p1 && p2 && p3 && p4 && p5 && p6, p7, h7)
      +h5 = VM.vm.and_l(p1 && p2 && p3 && p4 && p5, p6, h6)
      +h6b = VM.vm.and_r(p1 && p2 && p3 && p4 && p5, p6, h6)
      +h4 = VM.vm.and_l(p1 && p2 && p3 && p4, p5, h5)
      +h5b = VM.vm.and_r(p1 && p2 && p3 && p4, p5, h5)
      +h3 = VM.vm.and_l(p1 && p2 && p3, p4, h4)
      +h4b = VM.vm.and_r(p1 && p2 && p3, p4, h4)
      +h2 = VM.vm.and_l(p1 && p2, p3, h3)
      +h3b = VM.vm.and_r(p1 && p2, p3, h3)
      +h1b = VM.vm.and_l(p1, p2, h2)
      +h2b = VM.vm.and_r(p1, p2, h2)
      +ef1 = Equal.trans(U32, Hp.Fd(1n, m0, c), Hp.Fd(1n, m, c), Hp.Fd(1n, m, c),
        Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(1n, z, c), m0, m, em), vmd.strip_fd1(m, c))
      +ef2 = Equal.trans(U32, Hp.Fd(2n, m0, c), Hp.Fd(2n, m, c), Hp.Fd(2n, m, c),
        Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, c), m0, m, em), vmd.strip_fd2(m, c))
      +q1 = Hp.V.own(x, st0, c)
      +q2 = Cr.Cir.is_cell(c, Lg.St.image(st0), Lg.St.first(st0), Lg.St.next(st0))
      +q3 = Bool.not(Hp.Fl(m0, c, Mc.F.static()))
      +q4 = U32.is_eq(Hp.Tg(m0, c), Mc.K.arg())
      +q5 = U32.is_eq(Hp.Qn(m0, c), Mc.Img.quan(Hp.V.ag.q(ag)))
      +q6 = Hp.V.beq(Hp.Fl(m0, c, Mc.F.known()), Hp.V.ag.k(ag))
      +q7 = Hp.V.held.at(x, st0, Hp.Fd(2n, m0, c), 0n, Hp.V.ag.t(ag))
      +q8 = Hp.Chs.go(rest, x, st0, Hp.Fd(1n, m0, c))
      +g1 : {q1 == True{} : Bool} = (%Equal.sym(Bool, q1, p1, vmd.strip_v_own(x, crg, st, c)) : {_ == True{} : Bool}; h1b)
      +g2 : {q2 == True{} : Bool} = (%Equal.sym(Bool, q2, p2, vmd.strip_st_is_cell(crg, st, c)) : {_ == True{} : Bool}; h2b)
      +g3 : {q3 == True{} : Bool} = (%Equal.sym(Cr.Cir.Cells, m0, m, em) : {Bool.not(Hp.Fl(_, c, Mc.F.static())) == True{} : Bool}
        %Equal.sym(Bool, Hp.Fl(m, c, Mc.F.static()), Hp.Fl(m, c, Mc.F.static()), vmd.strip_fl(m, c, Mc.F.static())) : {Bool.not(_) == True{} : Bool}; h3b)
      +g4 : {q4 == True{} : Bool} = (%Equal.sym(Cr.Cir.Cells, m0, m, em) : {U32.is_eq(Hp.Tg(_, c), Mc.K.arg()) == True{} : Bool}
        %Equal.sym(U32, Hp.Tg(m, c), Hp.Tg(m, c), vmd.strip_tg(m, c)) : {U32.is_eq(_, Mc.K.arg()) == True{} : Bool}; h4b)
      +g5 : {q5 == True{} : Bool} = (%Equal.sym(Cr.Cir.Cells, m0, m, em) : {U32.is_eq(Hp.Qn(_, c), Mc.Img.quan(Hp.V.ag.q(ag))) == True{} : Bool}
        %Equal.sym(U32, Hp.Qn(m, c), Hp.Qn(m, c), vmd.strip_qn(m, c)) : {U32.is_eq(_, Mc.Img.quan(Hp.V.ag.q(ag))) == True{} : Bool}; h5b)
      +g6 : {q6 == True{} : Bool} = (%Equal.sym(Cr.Cir.Cells, m0, m, em) : {Hp.V.beq(Hp.Fl(_, c, Mc.F.known()), Hp.V.ag.k(ag)) == True{} : Bool}
        %Equal.sym(Bool, Hp.Fl(m, c, Mc.F.known()), Hp.Fl(m, c, Mc.F.known()), vmd.strip_fl(m, c, Mc.F.known())) : {Hp.V.beq(_, Hp.V.ag.k(ag)) == True{} : Bool}; h6b)
      +g7 : {q7 == True{} : Bool} = (%Equal.sym(U32, Hp.Fd(2n, m0, c), Hp.Fd(2n, m, c), ef2) : {Hp.V.held.at(x, st0, _, 0n, Hp.V.ag.t(ag)) == True{} : Bool}
        vmd.v_held_at.fwd(x, meta, crg, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag), mp, h7b))
      +g8 : {q8 == True{} : Bool} = (%Equal.sym(U32, Hp.Fd(1n, m0, c), Hp.Fd(1n, m, c), ef1) : {Hp.Chs.go(rest, x, st0, _) == True{} : Bool}
        vmd.chs_go.fwd(rest, x, meta, crg, st, Hp.Fd(1n, m, c), mp, h8))
      +r2 = VM.vm.and_i(q1, q2, g1, g2)
      +r3 = VM.vm.and_i(q1 && q2, q3, r2, g3)
      +r4 = VM.vm.and_i(q1 && q2 && q3, q4, r3, g4)
      +r5 = VM.vm.and_i(q1 && q2 && q3 && q4, q5, r4, g5)
      +r6 = VM.vm.and_i(q1 && q2 && q3 && q4 && q5, q6, r5, g6)
      +r7 = VM.vm.and_i(q1 && q2 && q3 && q4 && q5 && q6, q7, r6, g7)
      VM.vm.and_i(q1 && q2 && q3 && q4 && q5 && q6 && q7, q8, r7, g8)

def vmd.chs_go.bwd(as: List<&2, A.Ag>, +x: Hp.Cx, +meta: Mc.Img.Trie, +crg: List<&2, U32>, +st: Cr.Cir.State, +c: U32,
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +h: {Hp.Chs.go(as, x, SP.HSt(crg, st), c) == True{} : Bool}) ->
  {SS.Chs.go(as, x, meta, st, c) == True{} : Bool}:
  match as:
    case Nil{}:
      h
    case Con{+ag, +rest}:
      +st0 = SP.HSt(crg, st)
      +m = Lg.St.cells(st)
      +m0 = Lg.St.cells(st0)
      +em = vmd.strip_st_cells(crg, st)
      +p1 = Hp.V.own(x, st0, c)
      +p2 = Cr.Cir.is_cell(c, Lg.St.image(st0), Lg.St.first(st0), Lg.St.next(st0))
      +p3 = Bool.not(Hp.Fl(m0, c, Mc.F.static()))
      +p4 = U32.is_eq(Hp.Tg(m0, c), Mc.K.arg())
      +p5 = U32.is_eq(Hp.Qn(m0, c), Mc.Img.quan(Hp.V.ag.q(ag)))
      +p6 = Hp.V.beq(Hp.Fl(m0, c, Mc.F.known()), Hp.V.ag.k(ag))
      +p7 = Hp.V.held.at(x, st0, Hp.Fd(2n, m0, c), 0n, Hp.V.ag.t(ag))
      +p8 = Hp.Chs.go(rest, x, st0, Hp.Fd(1n, m0, c))
      +h7 = VM.vm.and_l(p1 && p2 && p3 && p4 && p5 && p6 && p7, p8, h)
      +h8 = VM.vm.and_r(p1 && p2 && p3 && p4 && p5 && p6 && p7, p8, h)
      +h6 = VM.vm.and_l(p1 && p2 && p3 && p4 && p5 && p6, p7, h7)
      +h7b = VM.vm.and_r(p1 && p2 && p3 && p4 && p5 && p6, p7, h7)
      +h5 = VM.vm.and_l(p1 && p2 && p3 && p4 && p5, p6, h6)
      +h6b = VM.vm.and_r(p1 && p2 && p3 && p4 && p5, p6, h6)
      +h4 = VM.vm.and_l(p1 && p2 && p3 && p4, p5, h5)
      +h5b = VM.vm.and_r(p1 && p2 && p3 && p4, p5, h5)
      +h3 = VM.vm.and_l(p1 && p2 && p3, p4, h4)
      +h4b = VM.vm.and_r(p1 && p2 && p3, p4, h4)
      +h2 = VM.vm.and_l(p1 && p2, p3, h3)
      +h3b = VM.vm.and_r(p1 && p2, p3, h3)
      +h1b = VM.vm.and_l(p1, p2, h2)
      +h2b = VM.vm.and_r(p1, p2, h2)
      +ef1 = Equal.trans(U32, Hp.Fd(1n, m0, c), Hp.Fd(1n, m, c), Hp.Fd(1n, m, c),
        Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(1n, z, c), m0, m, em), vmd.strip_fd1(m, c))
      +ef2 = Equal.trans(U32, Hp.Fd(2n, m0, c), Hp.Fd(2n, m, c), Hp.Fd(2n, m, c),
        Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, c), m0, m, em), vmd.strip_fd2(m, c))
      +q1 = Hp.V.own(x, st, c)
      +q2 = Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
      +q3 = Bool.not(Hp.Fl(m, c, Mc.F.static()))
      +q4 = U32.is_eq(Hp.Tg(m, c), Mc.K.arg())
      +q5 = U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag)))
      +q6 = Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag))
      +q7 = SS.V.held.at(x, meta, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag))
      +q8 = SS.Chs.go(rest, x, meta, st, Hp.Fd(1n, m, c))
      +g1 : {q1 == True{} : Bool} = (%vmd.strip_v_own(x, crg, st, c) : {_ == True{} : Bool}; h1b)
      +g2 : {q2 == True{} : Bool} = (%vmd.strip_st_is_cell(crg, st, c) : {_ == True{} : Bool}; h2b)
      +g3 : {q3 == True{} : Bool} = (%vmd.strip_fl(m, c, Mc.F.static()) : {Bool.not(_) == True{} : Bool}
        %em : {Bool.not(Hp.Fl(_, c, Mc.F.static())) == True{} : Bool}; h3b)
      +g4 : {q4 == True{} : Bool} = (%vmd.strip_tg(m, c) : {U32.is_eq(_, Mc.K.arg()) == True{} : Bool}
        %em : {U32.is_eq(Hp.Tg(_, c), Mc.K.arg()) == True{} : Bool}; h4b)
      +g5 : {q5 == True{} : Bool} = (%vmd.strip_qn(m, c) : {U32.is_eq(_, Mc.Img.quan(Hp.V.ag.q(ag))) == True{} : Bool}
        %em : {U32.is_eq(Hp.Qn(_, c), Mc.Img.quan(Hp.V.ag.q(ag))) == True{} : Bool}; h5b)
      +g6 : {q6 == True{} : Bool} = (%vmd.strip_fl(m, c, Mc.F.known()) : {Hp.V.beq(_, Hp.V.ag.k(ag)) == True{} : Bool}
        %em : {Hp.V.beq(Hp.Fl(_, c, Mc.F.known()), Hp.V.ag.k(ag)) == True{} : Bool}; h6b)
      +g7 = vmd.v_held_at.bwd(x, meta, crg, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag), rm,
        (%ef2 : {Hp.V.held.at(x, st0, _, 0n, Hp.V.ag.t(ag)) == True{} : Bool}; h7b))
      +g8 = vmd.chs_go.bwd(rest, x, meta, crg, st, Hp.Fd(1n, m, c), rm,
        (%ef1 : {Hp.Chs.go(rest, x, st0, _) == True{} : Bool}; h8))
      +r2 = VM.vm.and_i(q1, q2, g1, g2)
      +r3 = VM.vm.and_i(q1 && q2, q3, r2, g3)
      +r4 = VM.vm.and_i(q1 && q2 && q3, q4, r3, g4)
      +r5 = VM.vm.and_i(q1 && q2 && q3 && q4, q5, r4, g5)
      +r6 = VM.vm.and_i(q1 && q2 && q3 && q4 && q5, q6, r5, g6)
      +r7 = VM.vm.and_i(q1 && q2 && q3 && q4 && q5 && q6, q7, r6, g7)
      VM.vm.and_i(q1 && q2 && q3 && q4 && q5 && q6 && q7, q8, r7, g8)

def vmd.chs_all.fwd(chs: List<&2, Hp.Ch>, +x: Hp.Cx, +meta: Mc.Img.Trie, +crg: List<&2, U32>, +st: Cr.Cir.State,
  +mp: VM.MetaPrimOk(x, meta),
  +h: {SS.Chs.all(chs, x, meta, st) == True{} : Bool}) ->
  {Hp.Chs.all(chs, x, SP.HSt(crg, st)) == True{} : Bool}:
  match chs:
    case Nil{}:
      {==}
    case Con{Hp.Ch{+c, +as}, +rest}:
      VM.vm.and_i(Hp.Chs.go(as, x, SP.HSt(crg, st), c), Hp.Chs.all(rest, x, SP.HSt(crg, st)),
        vmd.chs_go.fwd(as, x, meta, crg, st, c, mp, VM.vm.and_l(SS.Chs.go(as, x, meta, st, c), SS.Chs.all(rest, x, meta, st), h)),
        vmd.chs_all.fwd(rest, x, meta, crg, st, mp, VM.vm.and_r(SS.Chs.go(as, x, meta, st, c), SS.Chs.all(rest, x, meta, st), h)))

def vmd.chs_all.bwd(chs: List<&2, Hp.Ch>, +x: Hp.Cx, +meta: Mc.Img.Trie, +crg: List<&2, U32>, +st: Cr.Cir.State,
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +h: {Hp.Chs.all(chs, x, SP.HSt(crg, st)) == True{} : Bool}) ->
  {SS.Chs.all(chs, x, meta, st) == True{} : Bool}:
  match chs:
    case Nil{}:
      {==}
    case Con{Hp.Ch{+c, +as}, +rest}:
      VM.vm.and_i(SS.Chs.go(as, x, meta, st, c), SS.Chs.all(rest, x, meta, st),
        vmd.chs_go.bwd(as, x, meta, crg, st, c, rm, VM.vm.and_l(Hp.Chs.go(as, x, SP.HSt(crg, st), c), Hp.Chs.all(rest, x, SP.HSt(crg, st)), h)),
        vmd.chs_all.bwd(rest, x, meta, crg, st, rm, VM.vm.and_r(Hp.Chs.go(as, x, SP.HSt(crg, st), c), Hp.Chs.all(rest, x, SP.HSt(crg, st)), h)))

def vmd.chs.fwd(+chs: List<&2, Hp.Ch>, +x: Hp.Cx, +meta: Mc.Img.Trie, +crg: List<&2, U32>, +st: Cr.Cir.State,
  +mp: VM.MetaPrimOk(x, meta),
  +h: {SS.Chs(chs, x, meta, st) == True{} : Bool}) ->
  {Hp.Chs(chs, x, SP.HSt(crg, st)) == True{} : Bool}:
  +st0 = SP.HSt(crg, st)
  +h1 = VM.vm.and_l(SS.Chs.all(chs, x, meta, st), Hp.V.nodup(Hp.Chs.nodes(chs, Lg.St.cells(st))), h)
  +h2 = VM.vm.and_r(SS.Chs.all(chs, x, meta, st), Hp.V.nodup(Hp.Chs.nodes(chs, Lg.St.cells(st))), h)
  +g2 : {Hp.V.nodup(Hp.Chs.nodes(chs, Lg.St.cells(st0))) == True{} : Bool} =
    %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st0), Lg.St.cells(st), vmd.strip_st_cells(crg, st)) : {Hp.V.nodup(Hp.Chs.nodes(chs, _)) == True{} : Bool}
    %Equal.sym(List<&2, U32>, Hp.Chs.nodes(chs, Lg.St.cells(st)), Hp.Chs.nodes(chs, Lg.St.cells(st)), vmd.strip_chs_nodes(chs, Lg.St.cells(st))) : {Hp.V.nodup(_) == True{} : Bool}
    h2
  VM.vm.and_i(Hp.Chs.all(chs, x, st0), Hp.V.nodup(Hp.Chs.nodes(chs, Lg.St.cells(st0))), vmd.chs_all.fwd(chs, x, meta, crg, st, mp, h1), g2)

def vmd.chs.bwd(+chs: List<&2, Hp.Ch>, +x: Hp.Cx, +meta: Mc.Img.Trie, +crg: List<&2, U32>, +st: Cr.Cir.State,
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +h: {Hp.Chs(chs, x, SP.HSt(crg, st)) == True{} : Bool}) ->
  {SS.Chs(chs, x, meta, st) == True{} : Bool}:
  +st0 = SP.HSt(crg, st)
  +h1 = VM.vm.and_l(Hp.Chs.all(chs, x, st0), Hp.V.nodup(Hp.Chs.nodes(chs, Lg.St.cells(st0))), h)
  +h2 = VM.vm.and_r(Hp.Chs.all(chs, x, st0), Hp.V.nodup(Hp.Chs.nodes(chs, Lg.St.cells(st0))), h)
  +g2 : {Hp.V.nodup(Hp.Chs.nodes(chs, Lg.St.cells(st))) == True{} : Bool} =
    %vmd.strip_chs_nodes(chs, Lg.St.cells(st)) : {Hp.V.nodup(_) == True{} : Bool}
    %vmd.strip_st_cells(crg, st) : {Hp.V.nodup(Hp.Chs.nodes(chs, _)) == True{} : Bool}
    h2
  VM.vm.and_i(SS.Chs.all(chs, x, meta, st), Hp.V.nodup(Hp.Chs.nodes(chs, Lg.St.cells(st))), vmd.chs_all.bwd(chs, x, meta, crg, st, rm, h1), g2)

# Main CgH <-> Hp.H bidirectional bridge (general regs + sp, and VM-regs specialization)
def vmd.cgh.fwd(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +crg: List<&2, U32>, +st: Cr.Cir.State,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +mp: VM.MetaPrimOk(x, meta), +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +hlen: {List.length(&2, U32, crg) == Mc.Mach.regs() : Nat},
  +hsp: {Lg.St.reg(SP.HSt(crg, st), Mc.R.sp()) == sp : U32},
  +h: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, chs) == True{} : Bool}) ->
  {Hp.H(x, SP.HSt(crg, st), L, rs, fs, chs) == True{} : Bool}:
  +st0 = SP.HSt(crg, st)
  +p1 = SS.Room(x, meta, nregs, st, L)
  +p2 = Hp.Cnt(Lg.St.cells(st), L, rs)
  +p3 = Hp.Clo(x, st, L)
  +p4 = SS.Rts(rs, x, meta, st)
  +p5 = SS.Frs(fs, x, meta, st, sp)
  +p6 = SS.Chs(chs, x, meta, st)
  +p7 = SS.Cov(x, st, L, rs, sp, fs, chs)
  +h6 = VM.vm.and_l(p1 && p2 && p3 && p4 && p5 && p6, p7, h)
  +h7b = VM.vm.and_r(p1 && p2 && p3 && p4 && p5 && p6, p7, h)
  +h5 = VM.vm.and_l(p1 && p2 && p3 && p4 && p5, p6, h6)
  +h6b = VM.vm.and_r(p1 && p2 && p3 && p4 && p5, p6, h6)
  +h4 = VM.vm.and_l(p1 && p2 && p3 && p4, p5, h5)
  +h5b = VM.vm.and_r(p1 && p2 && p3 && p4, p5, h5)
  +h3 = VM.vm.and_l(p1 && p2 && p3, p4, h4)
  +h4b = VM.vm.and_r(p1 && p2 && p3, p4, h4)
  +h2 = VM.vm.and_l(p1 && p2, p3, h3)
  +h3b = VM.vm.and_r(p1 && p2, p3, h3)
  +h1b = VM.vm.and_l(p1, p2, h2)
  +h2b = VM.vm.and_r(p1, p2, h2)
  +hp_part = VM.vm.and_l(Hp.Part(x, st, L), SS.Fix(x, meta, nregs, st), h1b)
  +hp_fix = VM.vm.and_r(Hp.Part(x, st, L), SS.Fix(x, meta, nregs, st), h1b)
  +q1 = Hp.Room(x, st0, L)
  +q2 = Hp.Cnt(Lg.St.cells(st0), L, rs)
  +q3 = Hp.Clo(x, st0, L)
  +q4 = Hp.Rts(rs, x, st0)
  +q5 = Hp.Frs(fs, x, st0)
  +q6 = Hp.Chs(chs, x, st0)
  +q7 = Hp.Cov(x, st0, L, rs, fs, chs)
  +g1 = VM.vm.and_i(Hp.Part(x, st0, L), Hp.Fix(x, st0),
    (%Equal.sym(Bool, Hp.Part(x, st0, L), Hp.Part(x, st, L), vmd.strip_part(x, crg, st, L)) : {_ == True{} : Bool}; hp_part),
    vmd.fix.fwd(x, meta, nregs, crg, st, mp, hic, hlen, hp_fix))
  +g2 : {q2 == True{} : Bool} =
    %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st0), Lg.St.cells(st), vmd.strip_st_cells(crg, st)) : {Hp.Cnt(_, L, rs) == True{} : Bool}
    %Equal.sym(Bool, Hp.Cnt(Lg.St.cells(st), L, rs), p2, vmd.strip_cnt(Lg.St.cells(st), L, rs)) : {_ == True{} : Bool}
    h2b
  +g3 : {q3 == True{} : Bool} = (%Equal.sym(Bool, q3, p3, vmd.strip_clo(x, crg, st, L)) : {_ == True{} : Bool}; h3b)
  +g4 = vmd.rts.fwd(rs, x, meta, crg, st, mp, h4b)
  +g5 = vmd.frs.fwd(fs, x, meta, crg, sp, st, mp, hsp, h5b)
  +g6 = vmd.chs.fwd(chs, x, meta, crg, st, mp, h6b)
  +g7 : {q7 == True{} : Bool} = (%Equal.sym(Bool, q7, p7, vmd.strip_cov(x, crg, sp, st, L, rs, fs, chs, hsp)) : {_ == True{} : Bool}; h7b)
  +r2 = VM.vm.and_i(q1, q2, g1, g2)
  +r3 = VM.vm.and_i(q1 && q2, q3, r2, g3)
  +r4 = VM.vm.and_i(q1 && q2 && q3, q4, r3, g4)
  +r5 = VM.vm.and_i(q1 && q2 && q3 && q4, q5, r4, g5)
  +r6 = VM.vm.and_i(q1 && q2 && q3 && q4 && q5, q6, r5, g6)
  VM.vm.and_i(q1 && q2 && q3 && q4 && q5 && q6, q7, r6, g7)

def vmd.cgh.bwd(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +crg: List<&2, U32>, +st: Cr.Cir.State,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hnr: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +hsp: {Lg.St.reg(SP.HSt(crg, st), Mc.R.sp()) == sp : U32},
  +h: {Hp.H(x, SP.HSt(crg, st), L, rs, fs, chs) == True{} : Bool}) ->
  {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, chs) == True{} : Bool}:
  +st0 = SP.HSt(crg, st)
  +p1 = Hp.Room(x, st0, L)
  +p2 = Hp.Cnt(Lg.St.cells(st0), L, rs)
  +p3 = Hp.Clo(x, st0, L)
  +p4 = Hp.Rts(rs, x, st0)
  +p5 = Hp.Frs(fs, x, st0)
  +p6 = Hp.Chs(chs, x, st0)
  +p7 = Hp.Cov(x, st0, L, rs, fs, chs)
  +h6 = VM.vm.and_l(p1 && p2 && p3 && p4 && p5 && p6, p7, h)
  +h7b = VM.vm.and_r(p1 && p2 && p3 && p4 && p5 && p6, p7, h)
  +h5 = VM.vm.and_l(p1 && p2 && p3 && p4 && p5, p6, h6)
  +h6b = VM.vm.and_r(p1 && p2 && p3 && p4 && p5, p6, h6)
  +h4 = VM.vm.and_l(p1 && p2 && p3 && p4, p5, h5)
  +h5b = VM.vm.and_r(p1 && p2 && p3 && p4, p5, h5)
  +h3 = VM.vm.and_l(p1 && p2 && p3, p4, h4)
  +h4b = VM.vm.and_r(p1 && p2 && p3, p4, h4)
  +h2 = VM.vm.and_l(p1 && p2, p3, h3)
  +h3b = VM.vm.and_r(p1 && p2, p3, h3)
  +h1b = VM.vm.and_l(p1, p2, h2)
  +h2b = VM.vm.and_r(p1, p2, h2)
  +hp_part = VM.vm.and_l(Hp.Part(x, st0, L), Hp.Fix(x, st0), h1b)
  +hp_fix = VM.vm.and_r(Hp.Part(x, st0, L), Hp.Fix(x, st0), h1b)
  +q1 = SS.Room(x, meta, nregs, st, L)
  +q2 = Hp.Cnt(Lg.St.cells(st), L, rs)
  +q3 = Hp.Clo(x, st, L)
  +q4 = SS.Rts(rs, x, meta, st)
  +q5 = SS.Frs(fs, x, meta, st, sp)
  +q6 = SS.Chs(chs, x, meta, st)
  +q7 = SS.Cov(x, st, L, rs, sp, fs, chs)
  +g1 = VM.vm.and_i(Hp.Part(x, st, L), SS.Fix(x, meta, nregs, st),
    (%vmd.strip_part(x, crg, st, L) : {_ == True{} : Bool}; hp_part),
    vmd.fix.bwd(x, meta, nregs, crg, st, rm, hnr, hp_fix))
  +g2 : {q2 == True{} : Bool} =
    %vmd.strip_cnt(Lg.St.cells(st), L, rs) : {_ == True{} : Bool}
    %vmd.strip_st_cells(crg, st) : {Hp.Cnt(_, L, rs) == True{} : Bool}
    h2b
  +g3 : {q3 == True{} : Bool} = (%vmd.strip_clo(x, crg, st, L) : {_ == True{} : Bool}; h3b)
  +g4 = vmd.rts.bwd(rs, x, meta, crg, st, rm, h4b)
  +g5 = vmd.frs.bwd(fs, x, meta, crg, sp, st, rm, hsp, h5b)
  +g6 = vmd.chs.bwd(chs, x, meta, crg, st, rm, h6b)
  +g7 : {q7 == True{} : Bool} = (%vmd.strip_cov(x, crg, sp, st, L, rs, fs, chs, hsp) : {_ == True{} : Bool}; h7b)
  +r2 = VM.vm.and_i(q1, q2, g1, g2)
  +r3 = VM.vm.and_i(q1 && q2, q3, r2, g3)
  +r4 = VM.vm.and_i(q1 && q2 && q3, q4, r3, g4)
  +r5 = VM.vm.and_i(q1 && q2 && q3 && q4, q5, r4, g5)
  +r6 = VM.vm.and_i(q1 && q2 && q3 && q4 && q5, q6, r5, g6)
  VM.vm.and_i(q1 && q2 && q3 && q4 && q5 && q6, q7, r6, g7)

# =============================================================================
# 4. CgDecOk, from the dec law, on the real state
# =============================================================================

def vmd.sp_hst(+crg: List<&2, U32>, st: Cr.Cir.State, +sp: U32,
  +h: {List.get(&2, U32, crg, Mc.R.sp()) == Some{sp} : Maybe<&2, U32>}) ->
  {Lg.St.reg(SP.HSt(crg, st), Mc.R.sp()) == sp : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      Equal.cong(Maybe<&2, U32>, U32, mb => Maybe.default(&2, U32, mb, 0), List.get(&2, U32, crg, Mc.R.sp()), Some{sp}, h)

def vmd.same_fixed(st: Cr.Cir.State, s1: Cr.Cir.State, +ws: List<&2, Nat>,
  +h: {R.Same(st, s1, ws) == True{} : Bool}) ->
  {SS.SameFixed(st, s1) == True{} : Bool}:
  match st s1:
    case Cr.Cir.State{+rg, _, _, _, +fi, +im, _, +lm, +in0, +ou, +on} Cr.Cir.State{+rg2, _, _, _, +fi2, +im2, _, +lm2, +in2, +ou2, +on2}:
      +k0 = Lg.Regs.kept(rg, rg2, ws, 0n)
      +a = U32.is_eq(lm2, lm)
      +b = Sd.Name.is_eq(in2, in0)
      +c = U32.is_eq(fi2, fi)
      +d = U32.is_eq(im2, im)
      +e = U32.is_eq(on2, on)
      +f = Sd.Name.is_eq(ou2, ou)
      +h5 = VM.vm.and_l(k0 && a && b && c && d && e, f, h)
      +h4 = VM.vm.and_l(k0 && a && b && c && d, e, h5)
      +h3 = VM.vm.and_l(k0 && a && b && c, d, h4)
      +h2 = VM.vm.and_l(k0 && a && b, c, h3)
      +h1 = VM.vm.and_l(k0 && a, b, h2)
      VM.vm.and_i(a && b && c && d && e, f,
        VM.vm.and_i(a && b && c && d, e,
          VM.vm.and_i(a && b && c, d,
            VM.vm.and_i(a && b, c,
              VM.vm.and_i(a, b, VM.vm.and_r(k0, a, h1), VM.vm.and_r(k0 && a, b, h2)),
              VM.vm.and_r(k0 && a && b, c, h3)),
            VM.vm.and_r(k0 && a && b && c, d, h4)),
          VM.vm.and_r(k0 && a && b && c && d, e, h5)),
        VM.vm.and_r(k0 && a && b && c && d && e, f, h))

def vmd.same_regs(st: Cr.Cir.State, s1: Cr.Cir.State,
  +h: {R.Same(st, s1, []) == True{} : Bool}) ->
  {Lg.St.regs(s1) == Lg.St.regs(st) : List<&2, U32>}:
  match st s1:
    case Cr.Cir.State{+rg, _, _, _, +fi, +im, _, +lm, +in0, +ou, +on} Cr.Cir.State{+rg2, _, _, _, +fi2, +im2, _, +lm2, +in2, +ou2, +on2}:
      +k0 = Lg.Regs.kept(rg, rg2, [], 0n)
      +a = U32.is_eq(lm2, lm)
      +b = Sd.Name.is_eq(in2, in0)
      +c = U32.is_eq(fi2, fi)
      +d = U32.is_eq(im2, im)
      +e = U32.is_eq(on2, on)
      +f = Sd.Name.is_eq(ou2, ou)
      +h5 = VM.vm.and_l(k0 && a && b && c && d && e, f, h)
      +h4 = VM.vm.and_l(k0 && a && b && c && d, e, h5)
      +h3 = VM.vm.and_l(k0 && a && b && c, d, h4)
      +h2 = VM.vm.and_l(k0 && a && b, c, h3)
      +h1 = VM.vm.and_l(k0 && a, b, h2)
      +hk = VM.vm.and_l(k0, a, h1)
      Equal.sym(List<&2, U32>, rg, rg2, VM.vm.regs_kept_nil_eq(rg, rg2, 0n, hk))

# the CgH bridge with the registers replaced on one side (for dispatch)
def vmd.cgh.to_ss(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, st: Cr.Cir.State, +regs: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hn: {Nat.is_le(nregs, List.length(&2, U32, regs)) == True{} : Bool},
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) ->
  {SS.CgH(x, meta, nregs, SP.HSt(regs, st), L, rs, Lg.St.reg(st, Mc.R.sp()), fs, chs) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +inp, +ou, +on}:
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cl, fr, nx, fi, im, pg, lm, inp, ou, on}
      +s1 : Cr.Cir.State = Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on}
      vmd.cgh.bwd(x, meta, nregs, rg, s0, L, rs, Lg.St.reg(s1, Mc.R.sp()), fs, chs, rm, hn, {==}, h)

def vmd.cgh.of_ss(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +regs: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +mp: VM.MetaPrimOk(x, meta), +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +hlen: {List.length(&2, U32, regs) == Mc.Mach.regs() : Nat},
  +hsp: {List.get(&2, U32, regs, Mc.R.sp()) == Some{sp} : Maybe<&2, U32>},
  +h: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, chs) == True{} : Bool}) ->
  {Hp.H(x, SP.HSt(regs, st), L, rs, fs, chs) == True{} : Bool}:
  vmd.cgh.fwd(x, meta, nregs, regs, st, L, rs, sp, fs, chs, mp, hic, hlen, vmd.sp_hst(regs, st, sp, hsp), h)

# the post of tot.dec.fn
def vmd.DecQ(+x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, s1: Cr.Cir.State) -> Type:
  &L2:List<&2, U32> -> {SP.FHeap(x, crg, s1, L2, rs, fs, chs) && R.Kept(st, s1, L2, []) && R.Shrunk(L2, L) &&
      U32.is_eq(Lg.St.next(s1), Lg.St.next(st)) && Nat.is_le(R.Stat(s1), R.Stat(st)) &&
      VM.DecIm(x, Lg.St.cells(st), Lg.St.cells(s1)) == True{} : Bool}

# SP.DecOk, with VM.DecIm for the image
def vmd.DecOkIm(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx) -> Type:
  @+st:Cr.Cir.State -> @+L:List<&2, U32> -> @+rs:List<&2, Hp.Rt> -> @+fs:List<&2, A.AF> -> @+chs:List<&2, Hp.Ch> ->
  @+r:Nat -> @+c:U32 -> @+d:Nat -> @+t:Bk.Term ->
  {Hp.H(x, st, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) == True{} : Bool} ->
  {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>} ->
  Lg.Tot.go(R.Funcs(extra), False{}, Mc.M.dec(r), st, 0n,
    st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, []) && R.Shrunk(L2, L) &&
      U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
      VM.DecIm(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}, Lg.No)

def vmd.dec_ok(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, hlaw: VM.VmDecLaw(extra)) -> vmd.DecOkIm(extra, x):
  +st => +L => +rs => +fs => +chs => +r => +c => +d => +t => +hs => +hr =>
    hlaw(x, st, L, rs, fs, chs, r, c, d, t, hs, hr)

# SP.dec_done_transfer, with VM.DecIm for the image
def vmd.im.done_transfer(o: Cr.Cir.Out, +x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +sv1: Cr.Cir.State,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +ecrg: {List.set(&2, U32, Lg.St.regs(sv1), Mc.R.n(), Maybe.default(&2, U32, List.get(&2, U32, crg, Mc.R.n()), 0)) == crg : List<&2, U32>},
  +el: {Lg.Lim(sv1) == Lg.Lim(st) : Nat},
  +ec: {Lg.St.cells(sv1) == Lg.St.cells(st) : Cr.Cir.Cells},
  +en: {Lg.St.next(sv1) == Lg.St.next(st) : U32},
  +es: {R.Stat(sv1) == R.Stat(st) : Nat},
  +ef: {Lg.St.first(sv1) == Lg.St.first(st) : U32},
  +eim: {Lg.St.image(sv1) == Lg.St.image(st) : U32},
  +elm: {Lg.St.limit(sv1) == Lg.St.limit(st) : U32},
  +ein: {Lg.St.input(sv1) == Lg.St.input(st) : List<&2, Word(8n)>},
  +eon: {Lg.St.outn(sv1) == Lg.St.outn(st) : U32},
  +eou: {Lg.St.out(sv1) == Lg.St.out(st) : List<&2, Word(8n)>},
  ok: Lg.Ok(Cr.Cir.exec.call.done(o, [], [], Lg.St.regs(sv1), [], False{}), Lg.Lim(sv1), 0n,
    st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, chs) && R.Kept(sv1, st2, L2, []) && R.Shrunk(L2, L) &&
      U32.is_eq(Lg.St.next(st2), Lg.St.next(sv1)) && Nat.is_le(R.Stat(st2), R.Stat(sv1)) &&
      VM.DecIm(x, Lg.St.cells(sv1), Lg.St.cells(st2)) == True{} : Bool}, Lg.No)) ->
  Lg.Ok(Cr.Cir.exec.call.done(o, [], [], Lg.St.regs(st), [], False{}), Lg.Lim(st), 0n,
    st2 => &L2:List<&2, U32> -> {SP.FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, []) && R.Shrunk(L2, L) &&
      U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
      VM.DecIm(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}, Lg.No):
  match o:
    case Cr.Cir.Out.next{st_c}:
      match st_c:
        case Cr.Cir.State{_, +cl2, +fr2, +nx2, +fi2, +im2, +pg2, +lm2, +in2, +ou2, +on2}:
          +sv2 : Cr.Cir.State = Cr.Cir.State{Lg.St.regs(sv1), cl2, fr2, nx2, fi2, im2, pg2, lm2, in2, ou2, on2}
          +st2 : Cr.Cir.State = Cr.Cir.State{Lg.St.regs(st), cl2, fr2, nx2, fi2, im2, pg2, lm2, in2, ou2, on2}
          SP.sp.elim(List<&2, U32>,
            L2 => {Hp.H(x, sv2, L2, rs, fs, chs) && R.Kept(sv1, sv2, L2, []) && R.Shrunk(L2, L) &&
              U32.is_eq(nx2, Lg.St.next(sv1)) && Nat.is_le(R.Stat(sv2), R.Stat(sv1)) &&
              VM.DecIm(x, Lg.St.cells(sv1), cl2) == True{} : Bool},
            &L2:List<&2, U32> -> {SP.FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, []) && R.Shrunk(L2, L) &&
              U32.is_eq(nx2, Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
              VM.DecIm(x, Lg.St.cells(st), cl2) == True{} : Bool},
            ok, +L2 => +hp =>
              +h5 = SP.sp.and_l(Hp.H(x, sv2, L2, rs, fs, chs) && R.Kept(sv1, sv2, L2, []) && R.Shrunk(L2, L) &&
                U32.is_eq(nx2, Lg.St.next(sv1)) && Nat.is_le(R.Stat(sv2), R.Stat(sv1)), VM.DecIm(x, Lg.St.cells(sv1), cl2), hp)
              +himg = SP.sp.and_r(Hp.H(x, sv2, L2, rs, fs, chs) && R.Kept(sv1, sv2, L2, []) && R.Shrunk(L2, L) &&
                U32.is_eq(nx2, Lg.St.next(sv1)) && Nat.is_le(R.Stat(sv2), R.Stat(sv1)), VM.DecIm(x, Lg.St.cells(sv1), cl2), hp)
              +h4 = SP.sp.and_l(Hp.H(x, sv2, L2, rs, fs, chs) && R.Kept(sv1, sv2, L2, []) && R.Shrunk(L2, L) &&
                U32.is_eq(nx2, Lg.St.next(sv1)), Nat.is_le(R.Stat(sv2), R.Stat(sv1)), h5)
              +hstat = SP.sp.and_r(Hp.H(x, sv2, L2, rs, fs, chs) && R.Kept(sv1, sv2, L2, []) && R.Shrunk(L2, L) &&
                U32.is_eq(nx2, Lg.St.next(sv1)), Nat.is_le(R.Stat(sv2), R.Stat(sv1)), h5)
              +h3 = SP.sp.and_l(Hp.H(x, sv2, L2, rs, fs, chs) && R.Kept(sv1, sv2, L2, []) && R.Shrunk(L2, L), U32.is_eq(nx2, Lg.St.next(sv1)), h4)
              +hnx = SP.sp.and_r(Hp.H(x, sv2, L2, rs, fs, chs) && R.Kept(sv1, sv2, L2, []) && R.Shrunk(L2, L), U32.is_eq(nx2, Lg.St.next(sv1)), h4)
              +h2 = SP.sp.and_l(Hp.H(x, sv2, L2, rs, fs, chs) && R.Kept(sv1, sv2, L2, []), R.Shrunk(L2, L), h3)
              +hsh = SP.sp.and_r(Hp.H(x, sv2, L2, rs, fs, chs) && R.Kept(sv1, sv2, L2, []), R.Shrunk(L2, L), h3)
              +hhv = SP.sp.and_l(Hp.H(x, sv2, L2, rs, fs, chs), R.Kept(sv1, sv2, L2, []), h2)
              +hkv = SP.sp.and_r(Hp.H(x, sv2, L2, rs, fs, chs), R.Kept(sv1, sv2, L2, []), h2)
              +hag = SP.sp.and_l(Hp.Agree(L2, Lg.St.cells(sv1), cl2), R.Same(sv1, sv2, []), hkv)
              +hsm = SP.sp.and_r(Hp.Agree(L2, Lg.St.cells(sv1), cl2), R.Same(sv1, sv2, []), hkv)
              +hh2 = Hp.h.set(x, sv2, L2, rs, fs, chs, Mc.R.n(), Maybe.default(&2, U32, List.get(&2, U32, crg, Mc.R.n()), 0), hhv, {==})
              +hh_st2 : {SP.FHeap(x, crg, st2, L2, rs, fs, chs) == True{} : Bool} =
                (%Equal.cong(List<&2, U32>, Cr.Cir.State,
                  rs0 => Cr.Cir.State{rs0, cl2, fr2, nx2, fi2, im2, pg2, lm2, in2, ou2, on2},
                  List.set(&2, U32, Lg.St.regs(sv1), Mc.R.n(), Maybe.default(&2, U32, List.get(&2, U32, crg, Mc.R.n()), 0)),
                  crg, ecrg) : {Hp.H(x, _, L2, rs, fs, chs) == True{} : Bool}; hh2)
              +hsm_st2 : {R.Same(st, st2, []) == True{} : Bool} =
                SP.sp.same_mk(st, st2, [], SP.sp.regs_kept_refl(Lg.St.regs(st), [], 0n),
                  Equal.trans(U32, lm2, Lg.St.limit(sv1), Lg.St.limit(st), SP.sp.same_limit(sv1, sv2, [], hsm), elm),
                  Equal.trans(List<&2, Word(8n)>, in2, Lg.St.input(sv1), Lg.St.input(st), SP.sp.same_input(sv1, sv2, [], hsm), ein),
                  Equal.trans(U32, fi2, Lg.St.first(sv1), Lg.St.first(st), SP.sp.same_first(sv1, sv2, [], hsm), ef),
                  Equal.trans(U32, im2, Lg.St.image(sv1), Lg.St.image(st), SP.sp.same_image(sv1, sv2, [], hsm), eim),
                  Equal.trans(U32, on2, Lg.St.outn(sv1), Lg.St.outn(st), SP.sp.same_outn(sv1, sv2, [], hsm), eon),
                  Equal.trans(List<&2, Word(8n)>, ou2, Lg.St.out(sv1), Lg.St.out(st), SP.sp.same_out(sv1, sv2, [], hsm), eou))
              +hag_st2 : {Hp.Agree(L2, Lg.St.cells(st), cl2) == True{} : Bool} = (%ec : {Hp.Agree(L2, _, cl2) == True{} : Bool}; hag)
              +hnx_st2 : {U32.is_eq(nx2, Lg.St.next(st)) == True{} : Bool} = (%en : {U32.is_eq(nx2, _) == True{} : Bool}; hnx)
              +hstat_st2 : {Nat.is_le(R.Stat(st2), R.Stat(st)) == True{} : Bool} = (%es : {Nat.is_le(R.Stat(st2), _) == True{} : Bool}; hstat)
              +himg_st2 : {VM.DecIm(x, Lg.St.cells(st), cl2) == True{} : Bool} = (%ec : {VM.DecIm(x, _, cl2) == True{} : Bool}; himg)
              (L2,
                SP.sp.and_i(SP.FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, []) && R.Shrunk(L2, L) &&
                  U32.is_eq(nx2, Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)), VM.DecIm(x, Lg.St.cells(st), cl2),
                SP.sp.and_i(SP.FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, []) && R.Shrunk(L2, L) &&
                  U32.is_eq(nx2, Lg.St.next(st)), Nat.is_le(R.Stat(st2), R.Stat(st)),
                SP.sp.and_i(SP.FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, []) && R.Shrunk(L2, L), U32.is_eq(nx2, Lg.St.next(st)),
                SP.sp.and_i(SP.FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, []), R.Shrunk(L2, L),
                SP.sp.and_i(SP.FHeap(x, crg, st2, L2, rs, fs, chs), R.Kept(st, st2, L2, []), hh_st2,
                  SP.sp.and_i(Hp.Agree(L2, Lg.St.cells(st), cl2), R.Same(st, st2, []), hag_st2, hsm_st2)),
                  hsh), hnx_st2), hstat_st2), himg_st2)))
    case Cr.Cir.Out.out_of_memory{}:
      Empty.absurd(Empty, ok)
    case Cr.Cir.Out.not_done{}:
      Empty.absurd(Empty, ok)
    case Cr.Cir.Out.halt{_, _}:
      Empty.absurd(Empty, ok)
    case Cr.Cir.Out.br{_, _}:
      Empty.absurd(Empty, ok)
    case Cr.Cir.Out.trap{}:
      Empty.absurd(Empty, ok)

def vmd.im.fuel_go(+f: Nat, +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +sv1: Cr.Cir.State,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +r: Nat, +c: U32,
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>},
  +hreg1: {Lg.Reg(sv1, Mc.R.n()) == Some{c} : Maybe<&2, U32>},
  +ecrg: {List.set(&2, U32, Lg.St.regs(sv1), Mc.R.n(), Maybe.default(&2, U32, List.get(&2, U32, crg, Mc.R.n()), 0)) == crg : List<&2, U32>},
  +eh: {SP.HSt(Lg.St.regs(sv1), st) == sv1 : Cr.Cir.State},
  ok: Lg.Ok(Cr.Cir.exec.go(f, R.Funcs(extra), False{}, Mc.M.dec(Mc.R.n()), sv1), Lg.Lim(sv1), 0n,
    st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, chs) && R.Kept(sv1, st2, L2, []) && R.Shrunk(L2, L) &&
      U32.is_eq(Lg.St.next(st2), Lg.St.next(sv1)) && Nat.is_le(R.Stat(st2), R.Stat(sv1)) &&
      VM.DecIm(x, Lg.St.cells(sv1), Lg.St.cells(st2)) == True{} : Bool}, Lg.No)) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.dec(r), st, 0n,
    st2 => &L2:List<&2, U32> -> {SP.FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, []) && R.Shrunk(L2, L) &&
      U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
      VM.DecIm(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}, Lg.No):
  match f:
    case 0n:
      Empty.absurd(Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.dec(r), st, 0n,
        st2 => &L2:List<&2, U32> -> {SP.FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, []) && R.Shrunk(L2, L) &&
          U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
          VM.DecIm(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}, Lg.No), ok)
    case 1n+fp:
      match st:
        case Cr.Cir.State{+regs, +cells, +free, +next, +fi, +im, +pg, +lim, +inp, +ou, +on}:
          +s0 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, fi, im, pg, lim, inp, ou, on}
          +sv1c : Cr.Cir.State = Cr.Cir.State{Lg.St.regs(sv1), cells, free, next, fi, im, pg, lim, inp, ou, on}
          ok_c : Lg.Ok(Cr.Cir.exec.go(1n+fp, R.Funcs(extra), False{}, Mc.M.dec(Mc.R.n()), sv1c), Lg.Lim(sv1c), 0n,
              st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, chs) && R.Kept(sv1c, st2, L2, []) && R.Shrunk(L2, L) &&
                U32.is_eq(Lg.St.next(st2), Lg.St.next(sv1c)) && Nat.is_le(R.Stat(st2), R.Stat(sv1c)) &&
                VM.DecIm(x, Lg.St.cells(sv1c), Lg.St.cells(st2)) == True{} : Bool}, Lg.No) =
            (%Equal.sym(Cr.Cir.State, sv1c, sv1, eh) :
              Lg.Ok(Cr.Cir.exec.go(1n+fp, R.Funcs(extra), False{}, Mc.M.dec(Mc.R.n()), _), Lg.Lim(_), 0n,
                st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, chs) && R.Kept(_, st2, L2, []) && R.Shrunk(L2, L) &&
                  U32.is_eq(Lg.St.next(st2), Lg.St.next(_)) && Nat.is_le(R.Stat(st2), R.Stat(_)) &&
                  VM.DecIm(x, Lg.St.cells(_), Lg.St.cells(st2)) == True{} : Bool}, Lg.No); ok)
          +hreg1c : {Lg.Reg(sv1c, Mc.R.n()) == Some{c} : Maybe<&2, U32>} =
            (%Equal.sym(Cr.Cir.State, sv1c, sv1, eh) : {Lg.Reg(_, Mc.R.n()) == Some{c} : Maybe<&2, U32>}; hreg1)
          +cst : Cr.Cir.State = Cr.Cir.State{List.append(&2, U32, [c], List.replicate(U32, 1n, 0)), cells, free, next, fi, im, pg, lim, inp, ou, on}
          +body = SP.sp.fn_body(Mc.Fn.dec())
          +o = Cr.Cir.exec.go(fp, R.Funcs(extra), True{}, body, cst)
          ok_o : Lg.Ok(Cr.Cir.exec.call.done(o, [], [], Lg.St.regs(sv1c), [], False{}), Lg.Lim(sv1c), 0n,
              st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, chs) && R.Kept(sv1c, st2, L2, []) && R.Shrunk(L2, L) &&
                U32.is_eq(Lg.St.next(st2), Lg.St.next(sv1c)) && Nat.is_le(R.Stat(st2), R.Stat(sv1c)) &&
                VM.DecIm(x, Lg.St.cells(sv1c), Lg.St.cells(st2)) == True{} : Bool}, Lg.No) =
            (%hreg1c : Lg.Ok(Cr.Cir.exec.call.of(Some{Mc.Fn.dec()}, Cr.Cir.eval.many.cons(_, Some{[]}), [], False{}, sv1c,
                b => cs => Cr.Cir.exec.go(fp, R.Funcs(extra), True{}, b, cs)), Lg.Lim(sv1c), 0n,
              st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, chs) && R.Kept(sv1c, st2, L2, []) && R.Shrunk(L2, L) &&
                U32.is_eq(Lg.St.next(st2), Lg.St.next(sv1c)) && Nat.is_le(R.Stat(st2), R.Stat(sv1c)) &&
                VM.DecIm(x, Lg.St.cells(sv1c), Lg.St.cells(st2)) == True{} : Bool}, Lg.No); ok_c)
          (1n+fp,
            %Equal.sym(Maybe<&2, U32>, Lg.Reg(s0, r), Some{c}, hr) :
              Lg.Ok(Cr.Cir.exec.call.of(Some{Mc.Fn.dec()}, Cr.Cir.eval.many.cons(_, Some{[]}), [], False{}, s0,
                b => cs => Cr.Cir.exec.go(fp, R.Funcs(extra), True{}, b, cs)), Lg.Lim(s0), 0n,
                st2 => &L2:List<&2, U32> -> {SP.FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(s0, st2, L2, []) && R.Shrunk(L2, L) &&
                  U32.is_eq(Lg.St.next(st2), Lg.St.next(s0)) && Nat.is_le(R.Stat(st2), R.Stat(s0)) &&
                  VM.DecIm(x, Lg.St.cells(s0), Lg.St.cells(st2)) == True{} : Bool}, Lg.No)
            vmd.im.done_transfer(o, x, crg, s0, sv1c, L, rs, fs, chs, ecrg, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, ok_o))

# SP.tot.dec.fn, with VM.DecIm for the image
def vmd.im.tot_dec(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, hdec: vmd.DecOkIm(extra, x), +crg: List<&2, U32>, st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +r: Nat, +c: U32, +d: Nat, +t: Bk.Term,
  +hs: {SP.FHeap(x, crg, st, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) == True{} : Bool},
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.dec(r), st, 0n,
    st2 => &L2:List<&2, U32> -> {SP.FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, []) && R.Shrunk(L2, L) &&
      U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
      VM.DecIm(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}, Lg.No):
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +fi, +im, +pg, +lim, +inp, +ou, +on}:
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, fi, im, pg, lim, inp, ou, on}
      +sv : Cr.Cir.State = Cr.Cir.State{crg, cells, free, next, fi, im, pg, lim, inp, ou, on}
      +hlen = SP.sp.fix_nregs(x, sv, SP.sp.room_fix(x, sv, L, SP.sp.h_room(x, sv, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs, hs)))
      +hrn : {Nat.is_lt(Mc.R.n(), Lg.St.nregs(sv)) == True{} : Bool} =
        (%Equal.sym(Nat, List.length(&2, U32, crg), Mc.Mach.regs(), hlen) : {Nat.is_lt(Mc.R.n(), _) == True{} : Bool}; {==})
      +sv1 = Lg.St.set(sv, Mc.R.n(), c)
      +hs1 = Hp.h.set(x, sv, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs, Mc.R.n(), c, hs, {==})
      +hreg1 : {Lg.Reg(sv1, Mc.R.n()) == Some{c} : Maybe<&2, U32>} = Lg.reg.set(sv, Mc.R.n(), c, Mc.R.n(), hrn)
      +hlr : {Nat.is_lt(Mc.R.n(), List.length(&2, U32, crg)) == True{} : Bool} =
        (%Equal.sym(Nat, List.length(&2, U32, crg), Mc.Mach.regs(), hlen) : {Nat.is_lt(Mc.R.n(), _) == True{} : Bool}; {==})
      +ecrg = SP.sp.list_set_set_get(crg, Mc.R.n(), c, hlr)
      td = hdec(sv1, L, rs, fs, chs, Mc.R.n(), c, d, t, hs1, hreg1)
      SP.sp.elim(Nat,
        fd => Lg.Ok(Cr.Cir.exec.go(fd, R.Funcs(extra), False{}, Mc.M.dec(Mc.R.n()), sv1), Lg.Lim(sv1), 0n,
          st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, chs) && R.Kept(sv1, st2, L2, []) && R.Shrunk(L2, L) &&
            U32.is_eq(Lg.St.next(st2), Lg.St.next(sv1)) && Nat.is_le(R.Stat(st2), R.Stat(sv1)) &&
            VM.DecIm(x, Lg.St.cells(sv1), Lg.St.cells(st2)) == True{} : Bool}, Lg.No),
        Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.dec(r), s0, 0n,
          st2 => &L2:List<&2, U32> -> {SP.FHeap(x, crg, st2, L2, rs, fs, chs) && R.Kept(s0, st2, L2, []) && R.Shrunk(L2, L) &&
            U32.is_eq(Lg.St.next(st2), Lg.St.next(s0)) && Nat.is_le(R.Stat(st2), R.Stat(s0)) &&
            VM.DecIm(x, Lg.St.cells(s0), Lg.St.cells(st2)) == True{} : Bool}, Lg.No),
        td, fd => okd => vmd.im.fuel_go(fd, extra, x, crg, s0, sv1, L, rs, fs, chs, r, c, hr, hreg1, ecrg, {==}, okd))

# the roots keep their cells across M.dec: proven in sem_wire_vm (wr.dec_kept)
# from Machine/routines/dec.bend, which this file does not import
def vmd.DecKeptOk() -> Type:
  @+x:Hp.Cx -> @+crg:List<&2, U32> -> @+st:Cr.Cir.State -> @+s1:Cr.Cir.State -> @+L2:List<&2, U32> ->
  @+rs:List<&2, Hp.Rt> -> @+fs:List<&2, A.AF> -> @+chs:List<&2, Hp.Ch> ->
  @+hh:{SP.FHeap(x, crg, s1, L2, rs, fs, chs) == True{} : Bool} ->
  @+hag:{Hp.Agree(L2, Lg.St.cells(st), Lg.St.cells(s1)) == True{} : Bool} ->
  @+him:{R.ImSame(Hp.Cx.im(x), Lg.St.cells(st), Lg.St.cells(s1)) == True{} : Bool} ->
  @+enx:{Lg.St.next(s1) == Lg.St.next(st) : U32} ->
  {SS.Kept(st, s1, rs) == True{} : Bool}

# the post of vmd.im.tot_dec, read as CgDecPost
def vmd.dec.post(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +crg: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hnr: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +hsp: {List.get(&2, U32, crg, Mc.R.sp()) == Some{sp} : Maybe<&2, U32>},
  hk: vmd.DecKeptOk(), +s1: Cr.Cir.State,
  p: vmd.DecQ(x, crg, st, L, rs, fs, chs, s1)) ->
  VM.CgDecPost(x, meta, nregs, st, L, rs, sp, fs, chs, s1):
  SP.sp.elim(List<&2, U32>,
    L2 => {SP.FHeap(x, crg, s1, L2, rs, fs, chs) && R.Kept(st, s1, L2, []) && R.Shrunk(L2, L) &&
      U32.is_eq(Lg.St.next(s1), Lg.St.next(st)) && Nat.is_le(R.Stat(s1), R.Stat(st)) &&
      VM.DecIm(x, Lg.St.cells(st), Lg.St.cells(s1)) == True{} : Bool},
    VM.CgDecPost(x, meta, nregs, st, L, rs, sp, fs, chs, s1), p, +L2 => +h =>
      +q1 = SP.FHeap(x, crg, s1, L2, rs, fs, chs)
      +q2 = R.Kept(st, s1, L2, [])
      +q3 = R.Shrunk(L2, L)
      +q4 = U32.is_eq(Lg.St.next(s1), Lg.St.next(st))
      +q5 = Nat.is_le(R.Stat(s1), R.Stat(st))
      +q6 = VM.DecIm(x, Lg.St.cells(st), Lg.St.cells(s1))
      +h5 = VM.vm.and_l(q1 && q2 && q3 && q4 && q5, q6, h)
      +g6 = VM.vm.and_r(q1 && q2 && q3 && q4 && q5, q6, h)
      +h4 = VM.vm.and_l(q1 && q2 && q3 && q4, q5, h5)
      +g5 = VM.vm.and_r(q1 && q2 && q3 && q4, q5, h5)
      +h3 = VM.vm.and_l(q1 && q2 && q3, q4, h4)
      +g4 = VM.vm.and_r(q1 && q2 && q3, q4, h4)
      +h2 = VM.vm.and_l(q1 && q2, q3, h3)
      +g3 = VM.vm.and_r(q1 && q2, q3, h3)
      +g1 = VM.vm.and_l(q1, q2, h2)
      +g2 = VM.vm.and_r(q1, q2, h2)
      +qa = I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1))
      +qi = R.ImSame(Hp.Cx.im(x), Lg.St.cells(st), Lg.St.cells(s1))
      +g6a = VM.vm.and_l(qa, qi, g6)
      +g6b = VM.vm.and_r(qa, qi, g6)
      +hsame = VM.vm.and_r(Hp.Agree(L2, Lg.St.cells(st), Lg.St.cells(s1)), R.Same(st, s1, []), g2)
      +hag = VM.vm.and_l(Hp.Agree(L2, Lg.St.cells(st), Lg.St.cells(s1)), R.Same(st, s1, []), g2)
      +hkp = hk(x, crg, st, s1, L2, rs, fs, chs, g1, hag, g6b,
        VM.vm.u32_eq_ok(Lg.St.next(s1), Lg.St.next(st), g4))
      +eregs = vmd.same_regs(st, s1, hsame)
      +hnr1 : {Nat.is_le(nregs, Lg.St.nregs(s1)) == True{} : Bool} =
        %Equal.sym(List<&2, U32>, Lg.St.regs(s1), Lg.St.regs(st), eregs) : {Nat.is_le(nregs, List.length(&2, U32, _)) == True{} : Bool}
        hnr
      +rm1 = VM.vm.ref_meta.agree(x, meta, Lg.St.cells(st), Lg.St.cells(s1), rm, g6a)
      +hcg = vmd.cgh.bwd(x, meta, nregs, crg, s1, L2, rs, sp, fs, chs, rm1, hnr1, vmd.sp_hst(crg, s1, sp, hsp), g1)
      +hsf = vmd.same_fixed(st, s1, [], hsame)
      +b1 = SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, chs)
      +b2 = SS.SameFixed(st, s1)
      +r2 = VM.vm.and_i(b1, b2, hcg, hsf)
      +r3 = VM.vm.and_i(b1 && b2, qa, r2, g6a)
      +r4 = VM.vm.and_i(b1 && b2 && qa, q3, r3, g3)
      +r5 = VM.vm.and_i(b1 && b2 && qa && q3, q4, r4, g4)
      +r6 = VM.vm.and_i(b1 && b2 && qa && q3 && q4, q5, r5, g5)
      +r7 = VM.vm.and_i(b1 && b2 && qa && q3 && q4 && q5, SS.Kept(st, s1, rs), r6, hkp)
      (L2, ((r7, rm1), eregs)))

def vmd.dec.cg_ok(+extra: List<&2, Cr.Cir.Func>, hlaw: VM.VmDecLaw(extra), hk: vmd.DecKeptOk()) -> VM.CgDecOk(extra):
  +x => +meta => +nregs => +st => +crg => +L => +rs => +sp => +fs => +chs => +dst => +c => +d => +t =>
  +mp => +rm => +hic => +hnr => +hcg => +hlen => +hsp => +hc0 => +hr =>
    +hs = vmd.cgh.fwd(x, meta, nregs, crg, st, L, Con{Hp.Rt{c, d, t}, rs}, sp, fs, chs, mp, hic, hlen,
      vmd.sp_hst(crg, st, sp, hsp), hcg)
    t1 = vmd.im.tot_dec(extra, x, vmd.dec_ok(extra, x, hlaw), crg, st, L, rs, fs, chs, dst, c, d, t, hs, hr)
    VM.vm.tot_mono(R.Funcs(extra), True{}, Mc.M.dec(dst), st, 0n,
      s1 => vmd.DecQ(x, crg, st, L, rs, fs, chs, s1),
      s1 => VM.CgDecPost(x, meta, nregs, st, L, rs, sp, fs, chs, s1), Lg.No, t1,
      +s1 => p => vmd.dec.post(x, meta, nregs, st, crg, L, rs, sp, fs, chs, rm, hnr, hsp, hk, s1, p))

# =============================================================================
# 5b. M.inc keeps fields 0, 2 and 3 of every cell (it stores only field 1)
# =============================================================================

def vmd.ia.store_if(ok: Bool, +cs: List<&2, U32>, +c: U32, +v: U32, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32,
  +fi: U32, +im: U32, +pg: U32, +lm: U32, +in0: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32) ->
  VM.OutInv(Cr.Cir.exec.store.if(ok, 1n, c, v, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}),
    z => {Hp.Agree(cs, cl, Lg.St.cells(z)) == True{} : Bool}):
  match ok:
    case True{}:
      Hp.agree.store1(cs, cl, c, v)
    case False{}:
      Unit{}

def vmd.ia.store_v(mv: Maybe<&2, U32>, +cs: List<&2, U32>, +c: U32, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32,
  +fi: U32, +im: U32, +pg: U32, +lm: U32, +in0: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32) ->
  VM.OutInv(Cr.Cir.exec.store(1n, Some{c}, mv, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}),
    z => {Hp.Agree(cs, cl, Lg.St.cells(z)) == True{} : Bool}):
  match mv:
    case Some{+v}:
      vmd.ia.store_if(Cr.Cir.is_cell(c, im, fi, nx), cs, c, v, rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on)
    case None{}:
      Unit{}

def vmd.ia.store_g(g: Maybe<&2, U32>, +cs: List<&2, U32>, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32,
  +fi: U32, +im: U32, +pg: U32, +lm: U32, +in0: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32) ->
  VM.OutInv(Cr.Cir.exec.store(1n, g, Cr.Cir.eval.op(Cr.Cir.Op.add{},
      Cr.Cir.eval.field(1n, g, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}), Some{1}),
      Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}),
    z => {Hp.Agree(cs, cl, Lg.St.cells(z)) == True{} : Bool}):
  match g:
    case Some{+c2}:
      vmd.ia.store_v(Cr.Cir.eval.op(Cr.Cir.Op.add{}, Cr.Cir.eval.field(1n, Some{c2}, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}), Some{1}),
        cs, c2, rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on)
    case None{}:
      Unit{}

def vmd.ia.store(+fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +cs: List<&2, U32>, +r: Nat,
  +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32,
  +fi: U32, +im: U32, +pg: U32, +lm: U32, +in0: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32) ->
  VM.OutInv(Cr.Cir.exec.go(fuel, funcs, True{}, Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))),
      Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}),
    z => {Hp.Agree(cs, cl, Lg.St.cells(z)) == True{} : Bool}):
  match fuel:
    case 0n:
      vmd.ia.store_g(List.get(&2, U32, rg, r), cs, rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on)
    case 1n+_:
      vmd.ia.store_g(List.get(&2, U32, rg, r), cs, rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on)

def vmd.ia.flag(fb: Bool, +cs: List<&2, U32>, +fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +r: Nat,
  +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32,
  +fi: U32, +im: U32, +pg: U32, +lm: U32, +in0: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32) ->
  VM.OutInv(Cr.Cir.exec.no_br(Cr.Cir.exec.if(Some{Bool.to_u32(U32.is_zero(Bool.to_u32(fb)))},
      u => Cr.Cir.exec.go(fuel, funcs, True{}, Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))),
        Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}),
      u => Cr.Cir.Out.next{Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}})),
    z => {Hp.Agree(cs, cl, Lg.St.cells(z)) == True{} : Bool}):
  match fb:
    case True{}:
      Hp.agree.refl(cs, cl)
    case False{}:
      +S : Cr.Cir.State = Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}
      VM.vm.out_inv_no_br(Cr.Cir.exec.go(fuel, funcs, True{}, Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))), S),
        z => {Hp.Agree(cs, cl, Lg.St.cells(z)) == True{} : Bool},
        vmd.ia.store(fuel, funcs, cs, r, rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on))

def vmd.ia.mid_b(b: Bool, +cs: List<&2, U32>, +c3: U32, +fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +r: Nat,
  +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32,
  +fi: U32, +im: U32, +pg: U32, +lm: U32, +in0: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32) ->
  VM.OutInv(Cr.Cir.exec.no_br(Cr.Cir.exec.if(
      Cr.Cir.eval.eqz(Cr.Cir.eval.op(Cr.Cir.Op.ne{}, Cr.Cir.eval.op(Cr.Cir.Op.and{}, Cr.Cir.eval.field.if(b, 0n, cl, c3), Some{Mc.F.static()}), Some{0})),
      u => Cr.Cir.exec.go(fuel, funcs, True{}, Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))),
        Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}),
      u => Cr.Cir.Out.next{Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}})),
    z => {Hp.Agree(cs, cl, Lg.St.cells(z)) == True{} : Bool}):
  match b:
    case True{}:
      vmd.ia.flag(Hp.Fl(cl, c3, Mc.F.static()), cs, fuel, funcs, r, rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on)
    case False{}:
      Unit{}

def vmd.ia.mid_g(g: Maybe<&2, U32>, +cs: List<&2, U32>, +fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +r: Nat,
  +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32,
  +fi: U32, +im: U32, +pg: U32, +lm: U32, +in0: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32) ->
  VM.OutInv(Cr.Cir.exec.no_br(Cr.Cir.exec.if(
      Cr.Cir.eval.eqz(Cr.Cir.eval.op(Cr.Cir.Op.ne{}, Cr.Cir.eval.op(Cr.Cir.Op.and{},
        Cr.Cir.eval.field(0n, g, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}), Some{Mc.F.static()}), Some{0})),
      u => Cr.Cir.exec.go(fuel, funcs, True{}, Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))),
        Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}),
      u => Cr.Cir.Out.next{Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}})),
    z => {Hp.Agree(cs, cl, Lg.St.cells(z)) == True{} : Bool}):
  match g:
    case Some{+c3}:
      vmd.ia.mid_b(Cr.Cir.is_cell(c3, im, fi, nx), cs, c3, fuel, funcs, r, rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on)
    case None{}:
      Unit{}

def vmd.ia.mid_f(+fuel: Nat, +cs: List<&2, U32>, +funcs: List<&2, Cr.Cir.Func>, +r: Nat,
  +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32,
  +fi: U32, +im: U32, +pg: U32, +lm: U32, +in0: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32) ->
  VM.OutInv(Cr.Cir.exec.go(fuel, funcs, True{}, Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
      Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))),
      Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}),
    z => {Hp.Agree(cs, cl, Lg.St.cells(z)) == True{} : Bool}):
  match fuel:
    case 0n:
      vmd.ia.mid_g(List.get(&2, U32, rg, r), cs, 0n, funcs, r, rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on)
    case 1n+k:
      vmd.ia.mid_g(List.get(&2, U32, rg, r), cs, 1n+k, funcs, r, rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on)

def vmd.ia.outer_g(g: Maybe<&2, U32>, +cs: List<&2, U32>, +fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +r: Nat,
  +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32,
  +fi: U32, +im: U32, +pg: U32, +lm: U32, +in0: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32) ->
  VM.OutInv(Cr.Cir.exec.no_br(Cr.Cir.exec.if(Cr.Cir.eval.op(Cr.Cir.Op.ne{}, g, Some{0}),
      u => Cr.Cir.exec.go(fuel, funcs, True{}, Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
          Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))),
        Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}),
      u => Cr.Cir.Out.next{Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}})),
    z => {Hp.Agree(cs, cl, Lg.St.cells(z)) == True{} : Bool}):
  match g:
    case Some{+c2}:
      +S : Cr.Cir.State = Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}
      VM.vm.out_inv_no_br(Cr.Cir.exec.if(Cr.Cir.eval.op(Cr.Cir.Op.ne{}, Some{c2}, Some{0}),
          u => Cr.Cir.exec.go(fuel, funcs, True{}, Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
            Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))), S),
          u => Cr.Cir.Out.next{S}), z => {Hp.Agree(cs, cl, Lg.St.cells(z)) == True{} : Bool},
        VM.vm.out_inv_if(Cr.Cir.eval.op(Cr.Cir.Op.ne{}, Some{c2}, Some{0}), z => {Hp.Agree(cs, cl, Lg.St.cells(z)) == True{} : Bool},
          u => Cr.Cir.exec.go(fuel, funcs, True{}, Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
            Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))), S),
          u => Cr.Cir.Out.next{S},
          v => _ => _ => vmd.ia.mid_f(fuel, cs, funcs, r, rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on),
          v => _ => _ => Hp.agree.refl(cs, cl)))
    case None{}:
      Unit{}

# M.inc, run in a function, keeps fields 0, 2 and 3 of the cells cs
def vmd.ia.inc(+f: Nat, +funcs: List<&2, Cr.Cir.Func>, +cs: List<&2, U32>, st: Cr.Cir.State, +r: Nat) ->
  VM.OutInv(Cr.Cir.exec.go(f, funcs, True{}, Mc.M.inc(r), st), z => {Hp.Agree(cs, Lg.St.cells(st), Lg.St.cells(z)) == True{} : Bool}):
  match f st:
    case 0n Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      vmd.ia.outer_g(List.get(&2, U32, rg, r), cs, 0n, funcs, r, rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on)
    case 1n+g Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      vmd.ia.outer_g(List.get(&2, U32, rg, r), cs, 1n+g, funcs, r, rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on)

# raw agreement gives agreement of the stripped cells (KCells)
def vmd.kcells_eq(m: Cr.Cir.Cells) -> {SS.KCells(m) == VM.StripCells(m) : Cr.Cir.Cells}:
  match m:
    case Cr.Cir.Cells.none{}:
      {==}
    case Cr.Cir.Cells.one{c}:
      match c:
        case Cr.Cir.Cell{_, _, _, _}:
          {==}
    case Cr.Cir.Cells.node{lo, hi}:
      %Equal.sym(Cr.Cir.Cells, SS.KCells(lo), VM.StripCells(lo), vmd.kcells_eq(lo)) :
        {Cr.Cir.Cells.node{_, SS.KCells(hi)} == Cr.Cir.Cells.node{VM.StripCells(lo), VM.StripCells(hi)} : Cr.Cir.Cells}
      %Equal.sym(Cr.Cir.Cells, SS.KCells(hi), VM.StripCells(hi), vmd.kcells_eq(hi)) :
        {Cr.Cir.Cells.node{VM.StripCells(lo), _} == Cr.Cir.Cells.node{VM.StripCells(lo), VM.StripCells(hi)} : Cr.Cir.Cells}
      {==}

def vmd.k.cell(+a: Cr.Cir.Cell, +b: Cr.Cir.Cell,
  +h: {U32.is_eq(Cr.Cir.Cell.get(0n, b), Cr.Cir.Cell.get(0n, a)) && U32.is_eq(Cr.Cir.Cell.get(2n, b), Cr.Cir.Cell.get(2n, a)) &&
    U32.is_eq(Cr.Cir.Cell.get(3n, b), Cr.Cir.Cell.get(3n, a)) == True{} : Bool}) ->
  {U32.is_eq(Cr.Cir.Cell.get(0n, VM.StripCell(b)), Cr.Cir.Cell.get(0n, VM.StripCell(a))) &&
    U32.is_eq(Cr.Cir.Cell.get(2n, VM.StripCell(b)), Cr.Cir.Cell.get(2n, VM.StripCell(a))) &&
    U32.is_eq(Cr.Cir.Cell.get(3n, VM.StripCell(b)), Cr.Cir.Cell.get(3n, VM.StripCell(a))) == True{} : Bool}:
  +a0 = Cr.Cir.Cell.get(0n, a)
  +b0 = Cr.Cir.Cell.get(0n, b)
  +a2 = Cr.Cir.Cell.get(2n, a)
  +b2 = Cr.Cir.Cell.get(2n, b)
  +a3 = Cr.Cir.Cell.get(3n, a)
  +b3 = Cr.Cir.Cell.get(3n, b)
  +sa = VM.StripCell(a)
  +sb = VM.StripCell(b)
  +h01 = VM.vm.and_l(U32.is_eq(b0, a0) && U32.is_eq(b2, a2), U32.is_eq(b3, a3), h)
  +e3 = VM.vm.u32_eq_ok(b3, a3, VM.vm.and_r(U32.is_eq(b0, a0) && U32.is_eq(b2, a2), U32.is_eq(b3, a3), h))
  +e0 = VM.vm.u32_eq_ok(b0, a0, VM.vm.and_l(U32.is_eq(b0, a0), U32.is_eq(b2, a2), h01))
  +e2 = VM.vm.u32_eq_ok(b2, a2, VM.vm.and_r(U32.is_eq(b0, a0), U32.is_eq(b2, a2), h01))
  +f0 : {Cr.Cir.Cell.get(0n, sb) == Cr.Cir.Cell.get(0n, sa) : U32} =
    Equal.trans(U32, Cr.Cir.Cell.get(0n, sb), b0, Cr.Cir.Cell.get(0n, sa), VM.vm.strip_cell_get0(b),
      Equal.trans(U32, b0, a0, Cr.Cir.Cell.get(0n, sa), e0, Equal.sym(U32, Cr.Cir.Cell.get(0n, sa), a0, VM.vm.strip_cell_get0(a))))
  +f2 : {Cr.Cir.Cell.get(2n, sb) == Cr.Cir.Cell.get(2n, sa) : U32} =
    Equal.trans(U32, Cr.Cir.Cell.get(2n, sb), b2, Cr.Cir.Cell.get(2n, sa), VM.vm.strip_cell_get2(b),
      Equal.trans(U32, b2, a2, Cr.Cir.Cell.get(2n, sa), e2, Equal.sym(U32, Cr.Cir.Cell.get(2n, sa), a2, VM.vm.strip_cell_get2(a))))
  +f3 : {Cr.Cir.Cell.get(3n, sb) == Cr.Cir.Cell.get(3n, sa) : U32} =
    K.bool.case(U32.is_eq(U32.and(a0, 63), Mc.T.ref()), {Cr.Cir.Cell.get(3n, sb) == Cr.Cir.Cell.get(3n, sa) : U32},
      +hra => (
        +hrb : {U32.is_eq(U32.and(b0, 63), Mc.T.ref()) == True{} : Bool} =
          (%Equal.sym(U32, b0, a0, e0) : {U32.is_eq(U32.and(_, 63), Mc.T.ref()) == True{} : Bool}; hra)
        Equal.trans(U32, Cr.Cir.Cell.get(3n, sb), U32.and(b3, 255), Cr.Cir.Cell.get(3n, sa), VM.vm.strip_cell_get3_ref(b, hrb),
          Equal.trans(U32, U32.and(b3, 255), U32.and(a3, 255), Cr.Cir.Cell.get(3n, sa),
            Equal.cong(U32, U32, z => U32.and(z, 255), b3, a3, e3),
            Equal.sym(U32, Cr.Cir.Cell.get(3n, sa), U32.and(a3, 255), VM.vm.strip_cell_get3_ref(a, hra))))),
      +hna => K.bool.case(U32.is_eq(U32.and(a0, 63), Mc.K.free()), {Cr.Cir.Cell.get(3n, sb) == Cr.Cir.Cell.get(3n, sa) : U32},
        +hfa => (
          +hfb : {U32.is_eq(U32.and(b0, 63), Mc.K.free()) == True{} : Bool} =
            (%Equal.sym(U32, b0, a0, e0) : {U32.is_eq(U32.and(_, 63), Mc.K.free()) == True{} : Bool}; hfa)
          Equal.trans(U32, Cr.Cir.Cell.get(3n, sb), U32.and(b3, 255), Cr.Cir.Cell.get(3n, sa), VM.vm.strip_cell_get3_free(b, hfb),
            Equal.trans(U32, U32.and(b3, 255), U32.and(a3, 255), Cr.Cir.Cell.get(3n, sa),
              Equal.cong(U32, U32, z => U32.and(z, 255), b3, a3, e3),
              Equal.sym(U32, Cr.Cir.Cell.get(3n, sa), U32.and(a3, 255), VM.vm.strip_cell_get3_free(a, hfa))))),
        +hnfa => (
          +hnb : {U32.is_eq(U32.and(b0, 63), Mc.T.ref()) == False{} : Bool} =
            (%Equal.sym(U32, b0, a0, e0) : {U32.is_eq(U32.and(_, 63), Mc.T.ref()) == False{} : Bool}; hna)
          +hnfb : {U32.is_eq(U32.and(b0, 63), Mc.K.free()) == False{} : Bool} =
            (%Equal.sym(U32, b0, a0, e0) : {U32.is_eq(U32.and(_, 63), Mc.K.free()) == False{} : Bool}; hnfa)
          Equal.trans(U32, Cr.Cir.Cell.get(3n, sb), b3, Cr.Cir.Cell.get(3n, sa), VM.vm.strip_cell_get3_non_ref(b, hnb, hnfb),
            Equal.trans(U32, b3, a3, Cr.Cir.Cell.get(3n, sa), e3,
              Equal.sym(U32, Cr.Cir.Cell.get(3n, sa), a3, VM.vm.strip_cell_get3_non_ref(a, hna, hnfa)))))))
  VM.vm.and_i(U32.is_eq(Cr.Cir.Cell.get(0n, sb), Cr.Cir.Cell.get(0n, sa)) && U32.is_eq(Cr.Cir.Cell.get(2n, sb), Cr.Cir.Cell.get(2n, sa)),
    U32.is_eq(Cr.Cir.Cell.get(3n, sb), Cr.Cir.Cell.get(3n, sa)),
    VM.vm.and_i(U32.is_eq(Cr.Cir.Cell.get(0n, sb), Cr.Cir.Cell.get(0n, sa)), U32.is_eq(Cr.Cir.Cell.get(2n, sb), Cr.Cir.Cell.get(2n, sa)),
      VM.vm.u32_eq_of(Cr.Cir.Cell.get(0n, sb), Cr.Cir.Cell.get(0n, sa), f0),
      VM.vm.u32_eq_of(Cr.Cir.Cell.get(2n, sb), Cr.Cir.Cell.get(2n, sa), f2)),
    VM.vm.u32_eq_of(Cr.Cir.Cell.get(3n, sb), Cr.Cir.Cell.get(3n, sa), f3))

def vmd.k.same(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +h: {Hp.V.same(m, m2, c) == True{} : Bool}) -> {Hp.V.same(SS.KCells(m), SS.KCells(m2), c) == True{} : Bool}:
  %Equal.sym(Cr.Cir.Cells, SS.KCells(m), VM.StripCells(m), vmd.kcells_eq(m)) :
    {Hp.V.same(_, SS.KCells(m2), c) == True{} : Bool}
  %Equal.sym(Cr.Cir.Cells, SS.KCells(m2), VM.StripCells(m2), vmd.kcells_eq(m2)) :
    {Hp.V.same(VM.StripCells(m), _, c) == True{} : Bool}
  %Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(VM.StripCells(m), c), VM.StripCell(Cr.Cir.Cells.get(m, c)), VM.vm.strip_cells_get(m, c)) :
    {U32.is_eq(Cr.Cir.Cell.get(0n, Cr.Cir.Cells.get(VM.StripCells(m2), c)), Cr.Cir.Cell.get(0n, _)) &&
      U32.is_eq(Cr.Cir.Cell.get(2n, Cr.Cir.Cells.get(VM.StripCells(m2), c)), Cr.Cir.Cell.get(2n, _)) &&
      U32.is_eq(Cr.Cir.Cell.get(3n, Cr.Cir.Cells.get(VM.StripCells(m2), c)), Cr.Cir.Cell.get(3n, _)) == True{} : Bool}
  %Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(VM.StripCells(m2), c), VM.StripCell(Cr.Cir.Cells.get(m2, c)), VM.vm.strip_cells_get(m2, c)) :
    {U32.is_eq(Cr.Cir.Cell.get(0n, _), Cr.Cir.Cell.get(0n, VM.StripCell(Cr.Cir.Cells.get(m, c)))) &&
      U32.is_eq(Cr.Cir.Cell.get(2n, _), Cr.Cir.Cell.get(2n, VM.StripCell(Cr.Cir.Cells.get(m, c)))) &&
      U32.is_eq(Cr.Cir.Cell.get(3n, _), Cr.Cir.Cell.get(3n, VM.StripCell(Cr.Cir.Cells.get(m, c)))) == True{} : Bool}
  vmd.k.cell(Cr.Cir.Cells.get(m, c), Cr.Cir.Cells.get(m2, c), h)

def vmd.k.agree(cs: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h: {Hp.Agree(cs, m, m2) == True{} : Bool}) -> {Hp.Agree(cs, SS.KCells(m), SS.KCells(m2)) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      VM.vm.and_i(Hp.V.same(SS.KCells(m), SS.KCells(m2), c), Hp.Agree(rest, SS.KCells(m), SS.KCells(m2)),
        vmd.k.same(m, m2, c, VM.vm.and_l(Hp.V.same(m, m2, c), Hp.Agree(rest, m, m2), h)),
        vmd.k.agree(rest, m, m2, VM.vm.and_r(Hp.V.same(m, m2, c), Hp.Agree(rest, m, m2), h)))

# =============================================================================
# 5. M.inc on the real state: sem_bridge's IncSSB
# =============================================================================

# V.all.in reads only the cells
def vmd.all_in_cells(ps: List<&2, U32>, +x: Hp.Cx, +L: List<&2, U32>, +s0: Cr.Cir.State, +s1: Cr.Cir.State,
  +e: {Lg.St.cells(s0) == Lg.St.cells(s1) : Cr.Cir.Cells},
  +h: {Hp.V.all.in(ps, x, s0, L) == True{} : Bool}) ->
  {Hp.V.all.in(ps, x, s1, L) == True{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      +hp = VM.vm.and_l(Hp.V.in(x, s0, L, p), Hp.V.all.in(rest, x, s0, L), h)
      +hr = VM.vm.and_r(Hp.V.in(x, s0, L, p), Hp.V.all.in(rest, x, s0, L), h)
      +hp1 : {Hp.V.in(x, s1, L, p) == True{} : Bool} =
        %e : {Bool.or(K.Mem(L, p), Hp.V.img(x, _, p)) == True{} : Bool}
        hp
      VM.vm.and_i(Hp.V.in(x, s1, L, p), Hp.V.all.in(rest, x, s1, L), hp1,
        vmd.all_in_cells(rest, x, L, s0, s1, e, hr))

# the held premise of IncSSB as tot.inc.fn's hn
def vmd.inc_hn(+x: Hp.Cx, +meta: Mc.Img.Trie, +crg: List<&2, U32>, st: Cr.Cir.State, +L: List<&2, U32>,
  +c: U32, +d: Nat, +t: Bk.Term,
  +mp: VM.MetaPrimOk(x, meta),
  +hv: {SS.V.held.at(x, meta, st, c, d, t) && Hp.V.in(x, st, L, c) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool}) ->
  {Hp.V.Held(x, SP.HSt(crg, st), L, c, d, t) && Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, d) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, SP.HSt(crg, st), L) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +inp, +ou, +on}:
      +s0 : Cr.Cir.State = Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on}
      +s1 : Cr.Cir.State = Cr.Cir.State{crg, cl, fr, nx, fi, im, pg, lm, inp, ou, on}
      +a = SS.V.held.at(x, meta, s0, c, d, t)
      +b = Hp.V.in(x, s0, L, c)
      +e = Hp.V.all.in(Hp.V.cells(U32.to_nat(nx), cl, c), x, s0, L)
      +hab = VM.vm.and_l(a && b, e, hv)
      +he = vmd.all_in_cells(Hp.V.cells(U32.to_nat(nx), cl, c), x, L, s0, s1, {==}, VM.vm.and_r(a && b, e, hv))
      +ha = VM.vm.and_l(a, b, hab)
      +hb : {Hp.V.in(x, s1, L, c) == True{} : Bool} = VM.vm.and_r(a, b, hab)
      +hh = vmd.v_held_at.fwd(x, meta, crg, s0, c, d, t, mp, ha)
      +pis = Hp.V.is(Hp.V.at(x, s1, c, d), t)
      +prc = Hp.V.rc(U32.to_nat(nx), cl, c, d)
      +his = VM.vm.and_l(pis, prc, hh)
      +hrc = VM.vm.and_r(pis, prc, hh)
      +hHeld = VM.vm.and_i(Hp.V.in(x, s1, L, c), pis, hb, his)
      VM.vm.and_i(Hp.V.Held(x, s1, L, c, d, t) && prc, Hp.V.all.in(Hp.V.cells(U32.to_nat(nx), cl, c), x, s1, L),
        VM.vm.and_i(Hp.V.Held(x, s1, L, c, d, t), prc, hHeld, hrc), he)

# the post of tot.inc.fn, read as IncPostSS
def vmd.inc.post(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +crg: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +c: U32, +d: Nat, +t: Bk.Term,
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hnr: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +hsp: {List.get(&2, U32, crg, Mc.R.sp()) == Some{sp} : Maybe<&2, U32>},
  +s1: Cr.Cir.State,
  +h: {SP.FHeap(x, crg, s1, L, Con{Hp.Rt{c, d, t}, rs}, fs, []) && R.Kept(st, s1, L, []) &&
    U32.is_eq(Lg.St.next(s1), Lg.St.next(st)) && Nat.is_le(R.Stat(s1), R.Stat(st)) &&
    I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)) == True{} : Bool},
  +hag: {Hp.Agree(Hp.Rts.cells(rs, st), Lg.St.cells(st), Lg.St.cells(s1)) == True{} : Bool}) ->
  SB.IncPostSS(x, meta, nregs, st, L, rs, sp, fs, c, d, t, s1):
  +q1 = SP.FHeap(x, crg, s1, L, Con{Hp.Rt{c, d, t}, rs}, fs, [])
  +q2 = R.Kept(st, s1, L, [])
  +q3 = U32.is_eq(Lg.St.next(s1), Lg.St.next(st))
  +q4 = Nat.is_le(R.Stat(s1), R.Stat(st))
  +q5 = I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1))
  +h4 = VM.vm.and_l(q1 && q2 && q3 && q4, q5, h)
  +g5 = VM.vm.and_r(q1 && q2 && q3 && q4, q5, h)
  +h3 = VM.vm.and_l(q1 && q2 && q3, q4, h4)
  +g4 = VM.vm.and_r(q1 && q2 && q3, q4, h4)
  +h2 = VM.vm.and_l(q1 && q2, q3, h3)
  +g3 = VM.vm.and_r(q1 && q2, q3, h3)
  +g1 = VM.vm.and_l(q1, q2, h2)
  +g2 = VM.vm.and_r(q1, q2, h2)
  +hsame = VM.vm.and_r(Hp.Agree(L, Lg.St.cells(st), Lg.St.cells(s1)), R.Same(st, s1, []), g2)
  +eregs = vmd.same_regs(st, s1, hsame)
  +hnr1 : {Nat.is_le(nregs, Lg.St.nregs(s1)) == True{} : Bool} =
    %Equal.sym(List<&2, U32>, Lg.St.regs(s1), Lg.St.regs(st), eregs) : {Nat.is_le(nregs, List.length(&2, U32, _)) == True{} : Bool}
    hnr
  +rm1 = VM.vm.ref_meta.agree(x, meta, Lg.St.cells(st), Lg.St.cells(s1), rm, g5)
  +hcg = vmd.cgh.bwd(x, meta, nregs, crg, s1, L, Con{Hp.Rt{c, d, t}, rs}, sp, fs, [], rm1, hnr1,
    vmd.sp_hst(crg, s1, sp, hsp), g1)
  +hsf = vmd.same_fixed(st, s1, [], hsame)
  +b1 = SS.CgH(x, meta, nregs, s1, L, Con{Hp.Rt{c, d, t}, rs}, sp, fs, [])
  +b2 = SS.SameFixed(st, s1)
  +r2 = VM.vm.and_i(b1, b2, hcg, hsf)
  +r3 = VM.vm.and_i(b1 && b2, q5, r2, g5)
  +r4 = VM.vm.and_i(b1 && b2 && q5, q3, r3, g3)
  +r5 = VM.vm.and_i(b1 && b2 && q5 && q3, q4, r4, g4)
  +enx : {Lg.St.next(st) == Lg.St.next(s1) : U32} = Equal.sym(U32, Lg.St.next(s1), Lg.St.next(st), VM.vm.u32_eq_ok(Lg.St.next(s1), Lg.St.next(st), g3))
  +hle : {U32.is_le(Lg.St.next(st), Lg.St.next(s1)) == True{} : Bool} =
    (%enx : {U32.is_le(Lg.St.next(st), _) == True{} : Bool}; LgP.lg.u32.le_refl(Lg.St.next(st)))
  +hk = VM.vm.and_i(Hp.Agree(Hp.Rts.cells(rs, st), SS.KCells(Lg.St.cells(st)), SS.KCells(Lg.St.cells(s1))),
    U32.is_le(Lg.St.next(st), Lg.St.next(s1)), vmd.k.agree(Hp.Rts.cells(rs, st), Lg.St.cells(st), Lg.St.cells(s1), hag), hle)
  (VM.vm.and_i(b1 && b2 && q5 && q3 && q4, SS.Kept(st, s1, rs), r5, hk), eregs)

# the post of tot.inc.fn and the Agree of M.inc on the roots' cells, read as IncPostSS
def vmd.inc.post_k(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +crg: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +c: U32, +d: Nat, +t: Bk.Term,
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hnr: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +hsp: {List.get(&2, U32, crg, Mc.R.sp()) == Some{sp} : Maybe<&2, U32>},
  +s1: Cr.Cir.State,
  hz: {SP.FHeap(x, crg, s1, L, Con{Hp.Rt{c, d, t}, rs}, fs, []) && R.Kept(st, s1, L, []) &&
    U32.is_eq(Lg.St.next(s1), Lg.St.next(st)) && Nat.is_le(R.Stat(s1), R.Stat(st)) &&
    I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)) == True{} : Bool} &
    {Hp.Agree(Hp.Rts.cells(rs, st), Lg.St.cells(st), Lg.St.cells(s1)) == True{} : Bool}) ->
  SB.IncPostSS(x, meta, nregs, st, L, rs, sp, fs, c, d, t, s1):
  (+h, +hag) = hz
  vmd.inc.post(x, meta, nregs, st, crg, L, rs, sp, fs, c, d, t, rm, hnr, hsp, s1, h, hag)

def vmd.inc.ssh(+extra: List<&2, Cr.Cir.Func>) -> SB.IncSSB(extra):
  +x => +meta => +nregs => +st => +L => +rs => +sp => +fs => +r => +c => +d => +t =>
  +mp => +rm => +hic => +hcg0 => +hr0 => +hv0 => +hb0 =>
    +crg = SB.sb.inc_regs(sp, c)
    +hsp = SB.sb.inc_regs_sp(sp, c)
    +hs = vmd.cgh.fwd(x, meta, nregs, crg, st, L, rs, sp, fs, [], mp, hic, SB.sb.inc_regs_len(sp, c),
      vmd.sp_hst(crg, st, sp, hsp), hcg0)
    +hn = vmd.inc_hn(x, meta, crg, st, L, c, d, t, mp, hv0)
    +hnr = SB.sb.inc_hnr(x, meta, nregs, st, L, rs, sp, fs, hcg0)
    t0 = SP.tot.inc.fn(R.Funcs(extra), x, crg, st, L, rs, fs, [], r, c, d, t, hs, hr0, hn, hb0)
    Qi : Cr.Cir.State -> Type = s1 => {SP.FHeap(x, crg, s1, L, Con{Hp.Rt{c, d, t}, rs}, fs, []) && R.Kept(st, s1, L, []) &&
        U32.is_eq(Lg.St.next(s1), Lg.St.next(st)) && Nat.is_le(R.Stat(s1), R.Stat(st)) &&
        I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)) == True{} : Bool}
    Pi : Cr.Cir.State -> Type = s1 => {Hp.Agree(Hp.Rts.cells(rs, st), Lg.St.cells(st), Lg.St.cells(s1)) == True{} : Bool}
    t1 = VM.vm.tot_and_inv(R.Funcs(extra), True{}, Mc.M.inc(r), st, 0n, Qi, Pi, Lg.No, t0,
      f => vmd.ia.inc(f, R.Funcs(extra), Hp.Rts.cells(rs, st), st, r))
    VM.vm.tot_mono(R.Funcs(extra), True{}, Mc.M.inc(r), st, 0n,
      s1 => Qi(s1) & Pi(s1),
      s1 => SB.IncPostSS(x, meta, nregs, st, L, rs, sp, fs, c, d, t, s1), Lg.No, t1,
      +s1 => h => vmd.inc.post_k(x, meta, nregs, st, crg, L, rs, sp, fs, c, d, t, rm, hnr, hsp, s1, h))

# sem_bridge's DecSSB from R.dec.spec
def vmd.dec_ssb(+extra: List<&2, Cr.Cir.Func>, hlaw: VM.VmDecLaw(extra), hk: vmd.DecKeptOk()) -> SB.DecSSB(extra):
  SB.sb.dec_ss_of_cg(extra, vmd.dec.cg_ok(extra, hlaw, hk))

# =============================================================================
# 6. A cell that reads as Ref{k} has the codegen meta of k in its field 3
# =============================================================================

def vmd.ref_f3_b(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +k: List<&2, Word(8n)>,
  r2: Nat -> Maybe<&2, Bk.Term>, r3: Nat -> Maybe<&2, Bk.Term>,
  r3p: U32 -> Nat -> Nat -> (Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>,
  hk3: @+tg:U32 -> @+d1:Nat -> @+d2:Nat -> @k:(Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) ->
    (@a:Bk.Term -> @b:Bk.Term -> {VM.vm.is_ref_mb(k(a, b)) == False{} : Bool}) ->
    {VM.vm.is_ref_mb(r3p(tg, d1, d2, k)) == False{} : Bool},
  +rm: VM.RefMetaOk(x, meta, m),
  +hz: {U32.is_zero(c) == False{} : Bool},
  +hb: {Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)), r2, r3, r3p) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>}) ->
  {SS.V.ref.meta(meta, Hp.Fd(3n, m, c), k) == True{} : Bool}:
  K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.ref()), {SS.V.ref.meta(meta, Hp.Fd(3n, m, c), k) == True{} : Bool},
    +hr =>
      +et1 = VM.vm.u32_eq_ok(Hp.Tg(m, c), Mc.T.ref(), hr)
      +hb1 : {Hp.V.ref(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c)) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>} =
        (%et1 : {Hp.V.build(U32.to_nat(_), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)), r2, r3, r3p) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>}; hb)
      VM.vm.v_ref_elim({SS.V.ref.meta(meta, Hp.Fd(3n, m, c), k) == True{} : Bool},
        U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c), Bk.Term.Ref{k}, hb1,
        +k2 => +hin => +hat => +etk =>
          +hat2 : {Hp.V.img.at(Hp.Cx.img(x), c) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>} =
            (%Equal.sym(Bk.Term, Bk.Term.Ref{k}, Bk.Term.Ref{k2}, etk) : {Hp.V.img.at(Hp.Cx.img(x), c) == Some{_} : Maybe<&2, Bk.Term>}; hat)
          +hnz : {Bool.not(U32.is_zero(c)) == True{} : Bool} =
            (%Equal.sym(Bool, U32.is_zero(c), False{}, hz) : {Bool.not(_) == True{} : Bool}; {==})
          VM.vm.ref_meta_at(x, meta, m, c, k, rm, hnz, hin, hr, hat2)),
    +hn =>
      +hnr : {VM.vm.is_ref_mb(Some{Bk.Term.Ref{k}}) == False{} : Bool} =
        (%hb : {VM.vm.is_ref_mb(_) == False{} : Bool}
         VM.vm.v_build_not_ref(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)), r2, r3, r3p, hk3,
           VM.vm.u32_to_nat_ne1(Hp.Tg(m, c), hn)))
      K.bool.tf({SS.V.ref.meta(meta, Hp.Fd(3n, m, c), k) == True{} : Bool}, hnr))

def vmd.ref_f3_tm(g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +k: List<&2, Word(8n)>,
  +rm: VM.RefMetaOk(x, meta, m),
  +h: {Hp.V.tm(g, x, m, c, d) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>}) ->
  {SS.V.ref.meta(meta, Hp.Fd(3n, m, c), k) == True{} : Bool}:
  match g:
    case 0n:
      Empty.absurd({SS.V.ref.meta(meta, Hp.Fd(3n, m, c), k) == True{} : Bool}, VM.vm.none_ne_some(Bk.Term, Bk.Term.Ref{k}, h))
    case 1n:
      VM.vm.hp_keep_elim({SS.V.ref.meta(meta, Hp.Fd(3n, m, c), k) == True{} : Bool},
        U32.is_zero(c),
        Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
          e => None{}, e => None{}, tg => d1 => d2 => k => None{}),
        x, m, c, d, Bk.Term.Ref{k}, h,
        +hz => +hb => +hc =>
          vmd.ref_f3_b(x, meta, m, c, d, k, e => None{}, e => None{}, tg => d1 => d2 => k => None{},
            tg => d1 => d2 => k => hk => {==}, rm, hz, hb))
    case 2n++f2:
      +p = Hp.Fd(3n, m, c)
      VM.vm.hp_keep_elim({SS.V.ref.meta(meta, Hp.Fd(3n, m, c), k) == True{} : Bool},
        U32.is_zero(c),
        Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
          e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e),
          e => Hp.V.tm(1n+f2, x, m, p, e),
          tg => d1 => d2 => k => Hp.V.aux(m, p, tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d1),
            Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2), k)),
        x, m, c, d, Bk.Term.Ref{k}, h,
        +hz => +hb => +hc =>
          vmd.ref_f3_b(x, meta, m, c, d, k,
            e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e),
            e => Hp.V.tm(1n+f2, x, m, p, e),
            tg => d1 => d2 => k => Hp.V.aux(m, p, tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d1),
              Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2), k),
            tg => d1 => d2 => k => hk =>
              VM.vm.aux_not_ref(m, p, tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d1),
                Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2), k, hk),
            rm, hz, hb))

# for dispatch (disp): the read of cr is Ref{k}
def vmd.ref_f3(+x: Hp.Cx, +meta: Mc.Img.Trie, +sd: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +cr: U32, +k: List<&2, Word(8n)>,
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(sd)),
  +hh: {Hp.H(x, sd, L, rs, fs, chs) == True{} : Bool},
  +hr: {Hp.V.at(x, sd, cr, 0n) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>}) ->
  {SS.V.ref.meta(meta, Hp.Fd(3n, Lg.St.cells(sd), cr), k) == True{} : Bool}:
  vmd.ref_f3_tm(U32.to_nat(Lg.St.next(sd)), x, meta, Lg.St.cells(sd), cr, 0n, k, rm, hr)
