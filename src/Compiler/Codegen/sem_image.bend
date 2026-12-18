# compiler: initial-image, compile-time table, and memory soundness for Codegen
# =============================================================================
#
# Proves the static-image, compile-time trie, and memory-bound invariants for
# Cg.compile(ds) required by sem_tree.bend and Codegen/runs_as_eval.bend:
#   0. Compile projections, cell-length / encode.len / Start / Img.small bridges
#   1. CellRel (VM image <-> Codegen image), ImgOK(x, meta, m), ImgOK.frame,
#      ImgOK.ref, StripMeta (CgH <-> H), and Fix
#   2. RefCellsOk(x, meta, m, rc) and RefCellsOk.frame
#   3. ConstsOk(x, meta, m, consts)
#   4. PrimsMetaOk(ds, meta) (initial, per-def step, and final compiled meta)
#   5. Memory / live-cell bridge (Start.ok, Input.need, Need.lim, Peak <= F,
#      CgH live-cell bound, M.input -> initial CgH + Peak, code.fits)

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../../Wasm/impl.bend as Wa
import ../need_big.bend as N
import ../img_small.bend as PG
import ../Cir/impl.bend as Cr
import ../Cir/simulation_memory_bytes.bend as SB
import ../Machine/impl.bend as Mc
import ../Machine/shared.bend as K
import ../Machine/logic/spec.bend as Lg
import ../Machine/logic/impl.bend as LgP
import ../Machine/header/spec.bend as Hs
import ../Machine/header/impl.bend as HsP
import ../Machine/canon/spec.bend as C
import ../Machine/canon/impl.bend as CP
import ../Machine/am/spec.bend as A
import ../Machine/heap/spec.bend as Hp
import ../Machine/heap/view.bend as HpV
import ../Machine/image/spec.bend as I
import ../Machine/image/impl.bend as IP
import ../Machine/prims/spec.bend as Pr
import ../Machine/prims/impl.bend as PrP
import ../Machine/routines/spec.bend as R
import ../Machine/routines/input.bend as RI
import ../Machine/memory/spec.bend as Me
import ../Machine/memory/impl.bend as MeP
import ./impl.bend as Cg
import ./spec.bend as CS
import ./proof.bend as CPf
import ./sem_spec.bend as SS
import ./sem_vm.bend as VM

# =============================================================================
# Section 0: Compile projections, cell-length, encode.len, and Start bridges
# =============================================================================

def SI.es(+ds: List<&2, Bk.Def>) -> List<&2, Mc.Img.Def>:
  Hp.CgMeta.es(ds)

def SI.ids(+ds: List<&2, Bk.Def>) -> Mc.Img.Trie:
  Hp.CgMeta.ids(ds)

def SI.refs(+ds: List<&2, Bk.Def>) -> Mc.Img.Trie:
  Hp.CgMeta.refs(ds)

def SI.rc(+ds: List<&2, Bk.Def>) -> Mc.Img.Trie:
  Hp.CgMeta.rc(ds)

def SI.prims(+ds: List<&2, Bk.Def>) -> Mc.Img.Trie:
  Hp.CgMeta.prims(ds)

def SI.consts(+ds: List<&2, Bk.Def>) -> Mc.Img.Trie:
  Hp.CgMeta.consts(ds)

def SI.acc(+ds: List<&2, Bk.Def>) -> Cg.Cg.LoopAcc:
  Hp.CgMeta.accum(ds)

def SI.acc.cg(a: Cg.Cg.LoopAcc) -> Mc.Img.Trie:
  match a:
    case Cg.Cg.LoopAcc{_, _, _, cg, _, _}:
      cg

def SI.acc.meta(a: Cg.Cg.LoopAcc) -> Mc.Img.Trie:
  Hp.CgMeta.acc(a)

def SI.acc.funcs(a: Cg.Cg.LoopAcc) -> List<&2, Cg.Cg.Compiled>:
  match a:
    case Cg.Cg.LoopAcc{_, _, _, _, _, fs}:
      fs

def SI.cg(+ds: List<&2, Bk.Def>) -> Mc.Img.Trie:
  SI.acc.cg(SI.acc(ds))

def SI.meta(+ds: List<&2, Bk.Def>) -> Mc.Img.Trie:
  Hp.CgMeta(ds)

def SI.fs(+ds: List<&2, Bk.Def>) -> List<&2, Cg.Cg.Compiled>:
  List.reverse(&2, Cg.Cg.Compiled, SI.acc.funcs(SI.acc(ds)))

def SI.extra(+ds: List<&2, Bk.Def>) -> List<&2, Cr.Cir.Func>:
  Con{Cg.Cg.make_dispatch(SI.fs(ds)), Cg.Cg.extract_funcs(SI.fs(ds))}

def SI.cells_of(+ds: List<&2, Bk.Def>, +meta: Mc.Img.Trie) -> List<&2, Cr.Cir.Cell>:
  +es = SI.es(ds)
  +ids = SI.ids(ds)
  +refs = SI.refs(ds)
  Mc.Img.prefix(Mc.Img.trie.find(refs, Pg.Program.name.main()), Mc.Img.bodies(ds, es, ids, refs, meta))

def SI.compile.done.cells(
  +ds: List<&2, Bk.Def>, +es: List<&2, Mc.Img.Def>, +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, res: Cg.Cg.LoopAcc
) -> {CS.Result.cells(Cg.Cg.compile.done(ds, es, ids, refs, res)) ==
      Mc.Img.prefix(Mc.Img.trie.find(refs, Pg.Program.name.main()), Mc.Img.bodies(ds, es, ids, refs, SI.acc.meta(res))) :
      List<&2, Cr.Cir.Cell>}:
  match res:
    case Cg.Cg.LoopAcc{_, _, _, _, _, _}:
      {==}

def SI.compile.cells_eq(+ds: List<&2, Bk.Def>) ->
  {CS.Result.cells(Cg.Cg.compile(ds)) == SI.cells_of(ds, SI.meta(ds)) : List<&2, Cr.Cir.Cell>}:
  %Equal.sym(Mc.Img.Trie, Hp.CgMeta(ds), Hp.CgMeta.acc(Hp.CgMeta.accum(ds)), Hp.CgMeta.eq(ds)) :
    {CS.Result.cells(Cg.Cg.compile(ds)) == SI.cells_of(ds, _) : List<&2, Cr.Cir.Cell>}
  %Equal.sym(Cg.Cg.Result, Cg.Cg.compile(ds),
    Cg.Cg.compile.done(ds, Hp.CgMeta.es(ds), Hp.CgMeta.ids(ds), Hp.CgMeta.refs(ds), Hp.CgMeta.accum(ds)), Hp.CgMeta.compile.eq(ds)) :
    {CS.Result.cells(_) == SI.cells_of(ds, Hp.CgMeta.acc(Hp.CgMeta.accum(ds))) : List<&2, Cr.Cir.Cell>}
  SI.compile.done.cells(ds, SI.es(ds), SI.ids(ds), SI.refs(ds), SI.acc(ds))

def SI.compile.done.funcs(
  +ds: List<&2, Bk.Def>, +es: List<&2, Mc.Img.Def>, +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, res: Cg.Cg.LoopAcc
) -> {CS.Result.funcs(Cg.Cg.compile.done(ds, es, ids, refs, res)) ==
      R.Funcs(Con{Cg.Cg.make_dispatch(List.reverse(&2, Cg.Cg.Compiled, SI.acc.funcs(res))),
        Cg.Cg.extract_funcs(List.reverse(&2, Cg.Cg.Compiled, SI.acc.funcs(res)))}) : List<&2, Cr.Cir.Func>}:
  match res:
    case Cg.Cg.LoopAcc{_, _, _, _, _, _}:
      {==}

def SI.compile.funcs_eq(+ds: List<&2, Bk.Def>) ->
  {CS.Result.funcs(Cg.Cg.compile(ds)) == R.Funcs(SI.extra(ds)) : List<&2, Cr.Cir.Func>}:
  %Equal.sym(Cg.Cg.Result, Cg.Cg.compile(ds),
    Cg.Cg.compile.done(ds, Hp.CgMeta.es(ds), Hp.CgMeta.ids(ds), Hp.CgMeta.refs(ds), Hp.CgMeta.accum(ds)), Hp.CgMeta.compile.eq(ds)) :
    {CS.Result.funcs(_) == R.Funcs(SI.extra(ds)) : List<&2, Cr.Cir.Func>}
  SI.compile.done.funcs(ds, SI.es(ds), SI.ids(ds), SI.refs(ds), SI.acc(ds))

# Wasm.encode.len depends only on List.length
def si.u32.add_inc(+a: U32, +b: U32) -> {U32.add(a, U32.inc(b)) == U32.inc(U32.add(a, b)) : U32}:
  IP.st.add.inc(a, b)

def si.u32.add_0(+a: U32) -> {U32.add(a, 0) == a : U32}:
  IP.img.u32.add0_r(a)

def si.u32.add8(+n: U32) -> {U32.add(n, 8) == IP.img.up(8n, n) : U32}:
  +e0 = si.u32.add_0(n)
  +e1 = Equal.trans(U32, U32.add(n, 1), U32.inc(U32.add(n, 0)), U32.inc(n), si.u32.add_inc(n, 0), Equal.cong(U32, U32, U32.inc, U32.add(n, 0), n, e0))
  +e2 = Equal.trans(U32, U32.add(n, 2), U32.inc(U32.add(n, 1)), IP.img.up(2n, n), si.u32.add_inc(n, 1), Equal.cong(U32, U32, U32.inc, U32.add(n, 1), IP.img.up(1n, n), e1))
  +e3 = Equal.trans(U32, U32.add(n, 3), U32.inc(U32.add(n, 2)), IP.img.up(3n, n), si.u32.add_inc(n, 2), Equal.cong(U32, U32, U32.inc, U32.add(n, 2), IP.img.up(2n, n), e2))
  +e4 = Equal.trans(U32, U32.add(n, 4), U32.inc(U32.add(n, 3)), IP.img.up(4n, n), si.u32.add_inc(n, 3), Equal.cong(U32, U32, U32.inc, U32.add(n, 3), IP.img.up(3n, n), e3))
  +e5 = Equal.trans(U32, U32.add(n, 5), U32.inc(U32.add(n, 4)), IP.img.up(5n, n), si.u32.add_inc(n, 4), Equal.cong(U32, U32, U32.inc, U32.add(n, 4), IP.img.up(4n, n), e4))
  +e6 = Equal.trans(U32, U32.add(n, 6), U32.inc(U32.add(n, 5)), IP.img.up(6n, n), si.u32.add_inc(n, 5), Equal.cong(U32, U32, U32.inc, U32.add(n, 5), IP.img.up(5n, n), e5))
  +e7 = Equal.trans(U32, U32.add(n, 7), U32.inc(U32.add(n, 6)), IP.img.up(7n, n), si.u32.add_inc(n, 6), Equal.cong(U32, U32, U32.inc, U32.add(n, 6), IP.img.up(6n, n), e6))
  Equal.trans(U32, U32.add(n, 8), U32.inc(U32.add(n, 7)), IP.img.up(8n, n), si.u32.add_inc(n, 7), Equal.cong(U32, U32, U32.inc, U32.add(n, 7), IP.img.up(7n, n), e7))

def si.up.inc(k: Nat, +n: U32) -> {IP.img.up(k, U32.inc(n)) == U32.inc(IP.img.up(k, n)) : U32}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      si.up.inc(p, U32.inc(n))

def si.encode_len.go(-A: Data, xs: List<&2, A>, +n: U32) ->
  {Cr.Wasm.encode.len.go(A, xs, n) == IP.img.up(List.length(&2, A, xs), n) : U32}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, Nil{}}:
      {==}
    case Con{_, Con{_, Nil{}}}:
      {==}
    case Con{_, Con{_, Con{_, Nil{}}}}:
      {==}
    case Con{_, Con{_, Con{_, Con{_, Nil{}}}}}:
      {==}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}:
      {==}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}:
      {==}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}:
      {==}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, +rest}}}}}}}}:
      Equal.trans(U32, Cr.Wasm.encode.len.go(A, rest, U32.add(n, 8)),
        IP.img.up(List.length(&2, A, rest), U32.add(n, 8)),
        IP.img.up(List.length(&2, A, rest), IP.img.up(8n, n)),
        si.encode_len.go(A, rest, U32.add(n, 8)),
        Equal.cong(U32, U32, z => IP.img.up(List.length(&2, A, rest), z), U32.add(n, 8), IP.img.up(8n, n), si.u32.add8(n)))

def SI.encode_len.of_len(-A: Data, +xs: List<&2, A>, +ys: List<&2, A>,
  +hl: {List.length(&2, A, xs) == List.length(&2, A, ys) : Nat}) ->
  {Cr.Wasm.encode.len(A, xs) == Cr.Wasm.encode.len(A, ys) : U32}:
  Equal.trans(U32, Cr.Wasm.encode.len(A, xs), IP.img.up(List.length(&2, A, xs), 0), Cr.Wasm.encode.len(A, ys),
    si.encode_len.go(A, xs, 0),
    Equal.trans(U32, IP.img.up(List.length(&2, A, xs), 0), IP.img.up(List.length(&2, A, ys), 0), Cr.Wasm.encode.len(A, ys),
      Equal.cong(Nat, U32, z => IP.img.up(z, 0), List.length(&2, A, xs), List.length(&2, A, ys), hl),
      Equal.sym(U32, Cr.Wasm.encode.len(A, ys), IP.img.up(List.length(&2, A, ys), 0), si.encode_len.go(A, ys, 0))))

def SI.cells_of.len(+ds: List<&2, Bk.Def>, +meta: Mc.Img.Trie) ->
  {List.length(&2, Cr.Cir.Cell, SI.cells_of(ds, meta)) == List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)) : Nat}:
  %Equal.sym(List<&2, Cr.Cir.Cell>, Mc.Img.cells(ds),
    Mc.Img.prefix(Mc.Img.trie.find(Hp.CgMeta.refs(ds), Pg.Program.name.main()),
      Mc.Img.bodies(ds, Hp.CgMeta.es(ds), Hp.CgMeta.ids(ds), Hp.CgMeta.refs(ds), Hp.CgMeta.prims(ds))),
    Hp.CgMeta.cells.eq(ds)) :
    {List.length(&2, Cr.Cir.Cell, SI.cells_of(ds, meta)) == List.length(&2, Cr.Cir.Cell, _) : Nat}
  +es = SI.es(ds)
  +ids = SI.ids(ds)
  +refs = SI.refs(ds)
  +prims = SI.prims(ds)
  +hb = CPf.img.bodies.go.len_eq(List.reverse(&2, Bk.Def, ds), List.reverse(&2, Mc.Img.Def, es),
    ids, refs, meta, prims, Nil{}, Nil{}, {==})
  CPf.img.prefix.len_eq(Mc.Img.trie.find(refs, Pg.Program.name.main()),
    Mc.Img.bodies(ds, es, ids, refs, meta), Mc.Img.bodies(ds, es, ids, refs, prims), hb)

def SI.cells_of.encode_len(+ds: List<&2, Bk.Def>, +meta: Mc.Img.Trie) ->
  {Cr.Wasm.encode.len(Cr.Cir.Cell, SI.cells_of(ds, meta)) == Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)) : U32}:
  SI.encode_len.of_len(Cr.Cir.Cell, SI.cells_of(ds, meta), Mc.Img.cells(ds), SI.cells_of.len(ds, meta))

def SI.start.equiv(
  +ds: List<&2, Bk.Def>, +meta: Mc.Img.Trie, +i: List<&2, Word(8n)>, +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32
) -> {I.Start(SI.cells_of(ds, meta), i, m, k, len, pg, lim, first) ==
      I.Start(Mc.Img.cells(ds), i, m, k, len, pg, lim, first) : Bool}:
  +el = SI.cells_of.encode_len(ds, meta)
  %Equal.sym(U32, Cr.Wasm.encode.len(Cr.Cir.Cell, SI.cells_of(ds, meta)), Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)), el) :
    {U32.is_eq(k, _) && U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) &&
      U32.is_eq(lim, Wa.Wasm.min(m, 65536)) && I.Mb.is(Wa.Wasm.length32(i), len) &&
      I.Mb.is(Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim), pg) &&
      U32.is_eq(first, Cr.Cir.first(k, U32.add(Cr.Cir.input.at(k), len))) ==
     I.Start(Mc.Img.cells(ds), i, m, k, len, pg, lim, first) : Bool}
  {==}

def SI.img.small(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +meta: Mc.Img.Trie,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool}
) -> {Nat.is_lt(List.length(&2, Cr.Cir.Cell, SI.cells_of(ds, meta)), U32.to_nat(67108864)) == True{} : Bool}:
  %Equal.sym(Nat, List.length(&2, Cr.Cir.Cell, SI.cells_of(ds, meta)), List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), SI.cells_of.len(ds, meta)) :
    {Nat.is_lt(_, U32.to_nat(67108864)) == True{} : Bool}
  PG.img.small.nat(p, ds, rd, small)

def si.pack_meta.lo_zero(+id: U32, +ar: Nat, +qm: U32) ->
  {U32.and(Cg.Cg.pack_meta(id, ar, qm), 255) == 0 : U32}:
  CPf.u32.and_or_zero_both(U32.shln(id, 8n), U32.or(U32.shln(U32.from_nat(ar), 21n), U32.shln(qm, 24n)), 255,
    CPf.u32.and_shl_zero(id, 8n, 255, {==}),
    CPf.u32.and_or_zero_both(U32.shln(U32.from_nat(ar), 21n), U32.shln(qm, 24n), 255,
      CPf.u32.and_shl_zero(U32.from_nat(ar), 21n, 255, {==}),
      CPf.u32.and_shl_zero(qm, 24n, 255, {==})))

# --- Meta low-byte invariant: low 8 bits of meta = Img.prims(ds, refs) ---

type SI.MLW<+prims: Mc.Img.Trie> is Data:
  SI.MLW.base{ds: List<&2, Bk.Def>, refs: Mc.Img.Trie, ep: {prims == Mc.Img.prims(ds, refs) : Mc.Img.Trie}}
  SI.MLW.add{w: SI.MLW<prims>, k0: List<&2, Word(8n)>, v0: U32,
    hp0: {Mc.Img.trie.find(prims, k0) == 0 : U32}, hv0: {U32.and(v0, 255) == 0 : U32}}

def SI.mlw.meta(+prims: Mc.Img.Trie, w: SI.MLW<prims>) -> Mc.Img.Trie:
  match w:
    case SI.MLW.base{+ds, +refs, _}:
      Mc.Img.prims(ds, refs)
    case SI.MLW.add{w0, +k0, +v0, _, _}:
      Mc.Img.trie.add(SI.mlw.meta(prims, w0), k0, v0)

type SI.MetaLowT<+prims: Mc.Img.Trie, +meta: Mc.Img.Trie> is Data:
  SI.MetaLowT{w: SI.MLW<prims>, em: {meta == SI.mlw.meta(prims, w) : Mc.Img.Trie}}

def SI.MetaLow(+prims: Mc.Img.Trie, +meta: Mc.Img.Trie) -> Data:
  SI.MetaLowT<prims, meta>

def si.metalow.add_at(+prims: Mc.Img.Trie, +meta: Mc.Img.Trie, +k0: List<&2, Word(8n)>, +v0: U32,
  +k: List<&2, Word(8n)>, +p: U32,
  +ihk: {U32.and(Mc.Img.trie.find(meta, k), 255) == Mc.Img.trie.find(prims, k) : U32},
  +hp0: {Mc.Img.trie.find(prims, k0) == 0 : U32},
  +hv0: {U32.and(v0, 255) == 0 : U32},
  hc: Or({Mc.Img.trie.find(meta, k) == p : U32}, {k == k0 : List<&2, Word(8n)>} & {p == v0 : U32})
) -> {U32.and(p, 255) == Mc.Img.trie.find(prims, k) : U32}:
  match hc:
    case Inl{+e_old}:
      Equal.trans(U32, U32.and(p, 255), U32.and(Mc.Img.trie.find(meta, k), 255), Mc.Img.trie.find(prims, k),
        Equal.cong(U32, U32, z => U32.and(z, 255), p, Mc.Img.trie.find(meta, k), Equal.sym(U32, Mc.Img.trie.find(meta, k), p, e_old)),
        ihk)
    case Inr{(ek, ep)}:
      +epv : {U32.and(p, 255) == 0 : U32} =
        Equal.trans(U32, U32.and(p, 255), U32.and(v0, 255), 0,
          Equal.cong(U32, U32, z => U32.and(z, 255), p, v0, ep), hv0)
      +hpk : {Mc.Img.trie.find(prims, k) == 0 : U32} =
        Equal.trans(U32, Mc.Img.trie.find(prims, k), Mc.Img.trie.find(prims, k0), 0,
          Equal.cong(List<&2, Word(8n)>, U32, z => Mc.Img.trie.find(prims, z), k, k0, ek), hp0)
      Equal.trans(U32, U32.and(p, 255), 0, Mc.Img.trie.find(prims, k),
        epv, Equal.sym(U32, Mc.Img.trie.find(prims, k), 0, hpk))

def si.mlw.at(+prims: Mc.Img.Trie, +w: SI.MLW<prims>, +k: List<&2, Word(8n)>) ->
  {U32.and(Mc.Img.trie.find(SI.mlw.meta(prims, w), k), 255) == Mc.Img.trie.find(prims, k) : U32}:
  match w:
    case SI.MLW.base{+ds, +refs, +ep}:
      Equal.trans(U32, U32.and(Mc.Img.trie.find(Mc.Img.prims(ds, refs), k), 255), Mc.Img.trie.find(Mc.Img.prims(ds, refs), k),
        Mc.Img.trie.find(prims, k),
        IP.st.prims.byte(ds, refs, k),
        Equal.cong(Mc.Img.Trie, U32, z => Mc.Img.trie.find(z, k), Mc.Img.prims(ds, refs), prims,
          Equal.sym(Mc.Img.Trie, prims, Mc.Img.prims(ds, refs), ep)))
    case SI.MLW.add{+w0, +k0, +v0, +hp0, +hv0}:
      +m0 = SI.mlw.meta(prims, w0)
      +p = Mc.Img.trie.find(Mc.Img.trie.add(m0, k0, v0), k)
      si.metalow.add_at(prims, m0, k0, v0, k, p, si.mlw.at(prims, w0, k), hp0, hv0, Pr.trie.find_add(m0, k0, v0, k, p, {==}))

def si.metalow.at(+prims: Mc.Img.Trie, +meta: Mc.Img.Trie, +h: SI.MetaLow(prims, meta), +k: List<&2, Word(8n)>) ->
  {U32.and(Mc.Img.trie.find(meta, k), 255) == Mc.Img.trie.find(prims, k) : U32}:
  match h:
    case SI.MetaLowT{+w, +em}:
      Equal.trans(U32, U32.and(Mc.Img.trie.find(meta, k), 255), U32.and(Mc.Img.trie.find(SI.mlw.meta(prims, w), k), 255),
        Mc.Img.trie.find(prims, k),
        Equal.cong(Mc.Img.Trie, U32, z => U32.and(Mc.Img.trie.find(z, k), 255), meta, SI.mlw.meta(prims, w), em),
        si.mlw.at(prims, w, k))

def SI.meta_low.init(+ds: List<&2, Bk.Def>, +refs: Mc.Img.Trie) ->
  SI.MetaLow(Mc.Img.prims(ds, refs), Mc.Img.prims(ds, refs)):
  SI.MetaLowT{SI.MLW.base{ds, refs, {==}}, {==}}

def SI.meta_low.add_meta.go(+prims: Mc.Img.Trie, +meta: Mc.Img.Trie, +k0: List<&2, Word(8n)>, +v0: U32,
  +k: List<&2, Word(8n)>, +p: U32,
  +hm: SI.MetaLow(prims, meta),
  +hprim: {U32.and(Mc.Img.trie.find(meta, k0), 255) == 0 : U32},
  +hv0: {U32.and(v0, 255) == 0 : U32},
  hc: Or({Mc.Img.trie.find(meta, k) == p : U32}, {k == k0 : List<&2, Word(8n)>} & {p == v0 : U32})
) -> {U32.and(p, 255) == Mc.Img.trie.find(prims, k) : U32}:
  match hc:
    case Inl{+e_old}:
      Equal.trans(U32, U32.and(p, 255), U32.and(Mc.Img.trie.find(meta, k), 255), Mc.Img.trie.find(prims, k),
        Equal.cong(U32, U32, z => U32.and(z, 255), p, Mc.Img.trie.find(meta, k), Equal.sym(U32, Mc.Img.trie.find(meta, k), p, e_old)),
        si.metalow.at(prims, meta, hm, k))
    case Inr{(ek, ep)}:
      +epv : {U32.and(p, 255) == 0 : U32} =
        Equal.trans(U32, U32.and(p, 255), U32.and(v0, 255), 0,
          Equal.cong(U32, U32, z => U32.and(z, 255), p, v0, ep), hv0)
      +hp0 : {Mc.Img.trie.find(prims, k0) == 0 : U32} =
        Equal.trans(U32, Mc.Img.trie.find(prims, k0), U32.and(Mc.Img.trie.find(meta, k0), 255), 0,
          Equal.sym(U32, U32.and(Mc.Img.trie.find(meta, k0), 255), Mc.Img.trie.find(prims, k0), si.metalow.at(prims, meta, hm, k0)), hprim)
      +hpk : {Mc.Img.trie.find(prims, k) == 0 : U32} =
        Equal.trans(U32, Mc.Img.trie.find(prims, k), Mc.Img.trie.find(prims, k0), 0,
          Equal.cong(List<&2, Word(8n)>, U32, z => Mc.Img.trie.find(prims, z), k, k0, ek), hp0)
      Equal.trans(U32, U32.and(p, 255), 0, Mc.Img.trie.find(prims, k),
        epv, Equal.sym(U32, Mc.Img.trie.find(prims, k), 0, hpk))

def SI.meta_low.add_meta(+prims: Mc.Img.Trie, +meta: Mc.Img.Trie, +k0: List<&2, Word(8n)>, +v0: U32,
  +hm: SI.MetaLow(prims, meta),
  +hprim: {U32.and(Mc.Img.trie.find(meta, k0), 255) == 0 : U32},
  +hv0: {U32.and(v0, 255) == 0 : U32}
) -> SI.MetaLow(prims, Mc.Img.trie.add(meta, k0, v0)):
  match hm:
    case SI.MetaLowT{+w, +em}:
      +hp0 : {Mc.Img.trie.find(prims, k0) == 0 : U32} =
        Equal.trans(U32, Mc.Img.trie.find(prims, k0), U32.and(Mc.Img.trie.find(meta, k0), 255), 0,
          Equal.sym(U32, U32.and(Mc.Img.trie.find(meta, k0), 255), Mc.Img.trie.find(prims, k0),
            si.metalow.at(prims, meta, SI.MetaLowT{w, em}, k0)), hprim)
      SI.MetaLowT{SI.MLW.add{w, k0, v0, hp0, hv0},
        Equal.cong(Mc.Img.Trie, Mc.Img.Trie, z => Mc.Img.trie.add(z, k0, v0), meta, SI.mlw.meta(prims, w), em)}

def si.not_ne_zero(+v: U32, +h: {U32.is_ne(v, 0) == False{} : Bool}) -> {v == 0 : U32}:
  K.bool.case(U32.is_zero(v), {v == 0 : U32},
    +ht => K.u32.is_zero_t(v, ht),
    +hf => K.bool.tf({v == 0 : U32},
      (%hf : {Bool.not(_) == False{} : Bool}; h)))

def SI.meta_low.commit(
  ok: Bool, +prims: Mc.Img.Trie, +ds: List<&2, Bk.Def>, +cid: U32, +bud0: U32, +bud1: U32, +seen: Mc.Img.Trie,
  +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>,
  +k: List<&2, Word(8n)>, +info: U32, +ar: Nat, +qm: U32, +fn: Cr.Cir.Func,
  +hm: SI.MetaLow(prims, meta),
  +hprim: {U32.and(Mc.Img.trie.find(meta, k), 255) == 0 : U32},
  +hv0: {U32.and(Cg.Cg.pack_meta(cid, ar, qm), 255) == 0 : U32}
) -> SI.MetaLow(prims, SI.acc.meta(Cg.Cg.compile_def.commit(ok, cid, bud0, bud1, seen, cg, meta, funcs, k, info, Cg.Cg.pack_meta(cid, ar, qm), fn, ar))):
  match ok:
    case False{}:
      hm
    case True{}:
      SI.meta_low.add_meta(prims, meta, k, Cg.Cg.pack_meta(cid, ar, qm), hm, hprim, hv0)

def SI.meta_low.built(
  res: Maybe<&2, Cg.Cg.Out>, +prims: Mc.Img.Trie, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>,
  +hm: SI.MetaLow(prims, meta),
  +hprim: {U32.and(Mc.Img.trie.find(meta, k), 255) == 0 : U32}
) -> SI.MetaLow(prims, SI.acc.meta(Cg.Cg.compile_def.built(res, k, ar, qm, Cg.Cg.pack_meta(cid, ar, qm), cid, bud, seen, cg, meta, funcs))):
  match res:
    case None{}:
      hm
    case Some{Cg.Cg.Out{+body, +mr, +dp, _, +ue, +ul, +hnt}}:
      +wrapped = Cg.Cg.wrap_body(ar, ul, body)
      +bud1 = Cg.Cg.spend.stmt(wrapped, Cg.Cg.spend.nat(15n, bud))
      +fn : Cr.Cir.Func = Cr.Cir.Func{ar, Cg.Cg.nat_max(mr, Cg.Cg.r.first(ar)),
        wrapped, [Mc.M.g(Cg.Cg.r.st(ar)), Mc.M.g(Cg.Cg.r.res(ar))], [0, 0]}
      +info = Cg.Cg.pack_info(cid, ar, qm, dp, Bool.not(ue), hnt)
      SI.meta_low.commit(U32.is_ne(bud1, 0) && Nat.is_le(Cg.Cg.nat_max(mr, Cg.Cg.r.first(ar)), 64n), prims, ds, cid, bud, bud1, seen, cg, meta, funcs, k, info, ar, qm, fn, hm, hprim,
        si.pack_meta.lo_zero(cid, ar, qm))

def SI.meta_low.sig(
  sr: Cg.Cg.SigRes, +prims: Mc.Img.Trie, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>,
  +hm: SI.MetaLow(prims, meta),
  +hprim: {U32.and(Mc.Img.trie.find(meta, k), 255) == 0 : U32}
) -> SI.MetaLow(prims, SI.acc.meta(Cg.Cg.compile_def.sig(sr, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs))):
  match sr:
    case Cg.Cg.SigRes.ok{+ar, +qm}:
      +smeta = Cg.Cg.pack_meta(cid, ar, qm)
      +ctx : Cg.Cg.Ctx = Cg.Cg.Ctx{k, at, smeta, ar, qm, ids, refs, rc, meta, consts, cg}
      SI.meta_low.built(
        Cg.Cg.tres.out(Cg.Cg.tree(128n, ctx, Nil{}, Nil{}, Nil{}, 0n, Cg.Cg.r.first(ar), Cg.Cg.TTask.tree{v})),
        prims, ds, k, ar, qm, cid, bud, seen, cg, meta, funcs, hm, hprim)
    case Cg.Cg.SigRes.bad{}:
      hm
    case Cg.Cg.SigRes.any{}:
      hm

def SI.meta_low.if(
  ok: Bool, +prims: Mc.Img.Trie, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>,
  +hm: SI.MetaLow(prims, meta),
  hprim: @+hok:{ok == True{} : Bool} -> {U32.and(Mc.Img.trie.find(meta, k), 255) == 0 : U32}
) -> SI.MetaLow(prims, SI.acc.meta(Cg.Cg.compile_def.if(ok, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs))):
  match ok:
    case False{}:
      hm
    case True{}:
      SI.meta_low.sig(Cg.Cg.sig.go(v, 0n, 0n, 0), prims, ds, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs,
        hm, hprim({==}))

def SI.meta_low.step(
  +ds: List<&2, Bk.Def>, +prims: Mc.Img.Trie, +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32, +sz: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie, acc: Cg.Cg.LoopAcc,
  +hm: SI.MetaLow(prims, SI.acc.meta(acc))
) -> SI.MetaLow(prims, SI.acc.meta(Cg.Cg.compile_def(k, v, at, sz, ids, refs, rc, consts, acc))):
  match acc:
    case Cg.Cg.LoopAcc{+cid, +bud, +seen, +cg, +meta, +funcs}:
      +is_dup = U32.is_ne(Mc.Img.trie.find(seen, k), 0)
      +seen1 = Mc.Img.trie.add(seen, k, 1)
      +is_prim = U32.is_ne(U32.and(Mc.Img.trie.find(meta, k), 255), 0)
      +ok_size = U32.is_le(sz, 640) && U32.is_lt(cid, 8000)
      +takes = Cg.Cg.takes_term(v)
      +ok = Bool.not(is_dup) && Bool.not(is_prim) && ok_size && takes
      SI.meta_low.if(ok, prims, ds, k, v, at, ids, refs, rc, consts, cid, bud, seen1, cg, meta, funcs, hm,
        +hok => (
          +ht = K.bool.and_r((Bool.not(is_dup) && Bool.not(is_prim)) && ok_size, takes, hok)
          +hl = K.bool.and_l((Bool.not(is_dup) && Bool.not(is_prim)) && ok_size, takes, hok)
          +hpair = K.bool.and_l(Bool.not(is_dup) && Bool.not(is_prim), ok_size, hl)
          +hnp = K.bool.and_r(Bool.not(is_dup), Bool.not(is_prim), hpair)
          +hne = K.bool.not_t(is_prim, hnp)
          si.not_ne_zero(U32.and(Mc.Img.trie.find(meta, k), 255), hne)))

def SI.meta_low.defs(
  dl: List<&2, Bk.Def>, el: List<&2, Mc.Img.Def>, +ds: List<&2, Bk.Def>, +prims: Mc.Img.Trie,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie, +acc: Cg.Cg.LoopAcc,
  +hm: SI.MetaLow(prims, SI.acc.meta(acc))
) -> SI.MetaLow(prims, SI.acc.meta(Cg.Cg.compile_defs(dl, el, ids, refs, rc, consts, acc))):
  match dl el:
    case Con{Bk.Def{+k, _, +v, _}, rds} Con{Mc.Img.Def{_, +at, +upto}, res}:
      +acc1 = Cg.Cg.compile_def(k, v, at, U32.sub(upto, at), ids, refs, rc, consts, acc)
      SI.meta_low.defs(rds, res, ds, prims, ids, refs, rc, consts, acc1,
        SI.meta_low.step(ds, prims, k, v, at, U32.sub(upto, at), ids, refs, rc, consts, acc, hm))
    case Nil{} _:
      hm
    case Con{_, _} Nil{}:
      hm

def SI.meta_low.ok(+ds: List<&2, Bk.Def>) -> SI.MetaLow(SI.prims(ds), SI.meta(ds)):
  %Equal.sym(Mc.Img.Trie, Hp.CgMeta(ds), Hp.CgMeta.acc(Hp.CgMeta.accum(ds)), Hp.CgMeta.eq(ds)) : SI.MetaLow(SI.prims(ds), _)
  SI.meta_low.defs(ds, SI.es(ds), ds, SI.prims(ds), SI.ids(ds), SI.refs(ds), SI.rc(ds), SI.consts(ds),
    Cg.Cg.LoopAcc{1, 524288, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, SI.prims(ds), Nil{}},
    (%Equal.sym(Mc.Img.Trie, Hp.CgMeta.prims(ds), Mc.Img.prims(ds, Hp.CgMeta.refs(ds)), Hp.CgMeta.prims.eq(ds)) :
      SI.MetaLow(_, _); SI.meta_low.init(ds, Hp.CgMeta.refs(ds))))

# =============================================================================
# Section 1: SameNonRef, CellRel, ImgOK(x, meta, m), ImgOK.frame, ImgOK.ref
# =============================================================================

def si.le_succ_self(a: Nat, h: N.Le(1n+a, a)) -> Empty:
  match a:
    case 0n:
      h
    case 1n+p:
      si.le_succ_self(p, h)

def SI.strip.cell(c: Cr.Cir.Cell) -> Cr.Cir.Cell:
  match c:
    case Cr.Cir.Cell{+f0, +f1, +f2, +f3}:
      Cr.Cir.Cell{f0, f1, f2, Bool.pick(U32, U32.is_eq(U32.and(f0, 63), Mc.T.ref()), 0, f3)}

def si.strip.raw(m: Cr.Cir.Cells) -> Cr.Cir.Cells:
  match m:
    case Cr.Cir.Cells.none{}:
      Cr.Cir.Cells.none{}
    case Cr.Cir.Cells.one{c}:
      Cr.Cir.Cells.one{SI.strip.cell(c)}
    case Cr.Cir.Cells.node{lo, hi}:
      Cr.Cir.Cells.node{si.strip.raw(lo), si.strip.raw(hi)}

def si.restore_tbl(n: Nat, +c: U32, +src: Cr.Cir.Cells, +dst: Cr.Cir.Cells) -> Cr.Cir.Cells:
  match n:
    case 0n:
      dst
    case 1n+p:
      si.restore_tbl(p, U32.inc(c), src, Cr.Cir.Cells.set(dst, c, Cr.Cir.Cells.get(src, c)))

def SI.strip.cells(+m: Cr.Cir.Cells) -> Cr.Cir.Cells:
  si.restore_tbl(25n, Mc.I.table(), m, si.strip.raw(m))

def SI.strip.st(st: Cr.Cir.State) -> Cr.Cir.State:
  match st:
    case Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on}:
      Cr.Cir.State{rg, SI.strip.cells(cl), fr, nx, fi, im, pg, lm, inp, ou, on}

def si.strip.raw.get.at(n: Nat, w: Word(n), m: Cr.Cir.Cells) ->
  {Cr.Cir.Cells.get.at(n, w, si.strip.raw(m)) == SI.strip.cell(Cr.Cir.Cells.get.at(n, w, m)) : Cr.Cir.Cell}:
  match n:
    case 0n:
      match m:
        case Cr.Cir.Cells.none{}: {==}
        case Cr.Cir.Cells.one{_}: {==}
        case Cr.Cir.Cells.node{_, _}: {==}
    case 1n+p:
      match w:
        case WCon{bit, t}:
          match bit m:
            case False{} Cr.Cir.Cells.node{lo, _}:
              si.strip.raw.get.at(p, t, lo)
            case True{} Cr.Cir.Cells.node{_, hi}:
              si.strip.raw.get.at(p, t, hi)
            case False{} Cr.Cir.Cells.none{}: {==}
            case False{} Cr.Cir.Cells.one{_}: {==}
            case True{} Cr.Cir.Cells.none{}: {==}
            case True{} Cr.Cir.Cells.one{_}: {==}

def si.strip.raw.get(+m: Cr.Cir.Cells, i: U32) ->
  {Cr.Cir.Cells.get(si.strip.raw(m), i) == SI.strip.cell(Cr.Cir.Cells.get(m, i)) : Cr.Cir.Cell}:
  match i:
    case U32{w}:
      si.strip.raw.get.at(32n, w, m)

def si.restore_tbl.get_out(n: Nat, +c: U32, +src: Cr.Cir.Cells, +dst: Cr.Cir.Cells, +q: U32,
  hout: Or(N.Le(1n+U32.to_nat(q), U32.to_nat(c)), N.Le(Nat.add(U32.to_nat(c), n), U32.to_nat(q))),
  +hM: N.Le(Nat.add(U32.to_nat(c), n), U32.to_nat(67108864))) ->
  {Cr.Cir.Cells.get(si.restore_tbl(n, c, src, dst), q) == Cr.Cir.Cells.get(dst, q) : Cr.Cir.Cell}:
  match n hout:
    case 0n _:
      {==}
    case 1n+(+p) Inl{+hq_lt}:
      +a = U32.to_nat(c)
      +hM1 = N.le_rw_l(Nat.add(a, 1n+p), 1n+Nat.add(a, p), U32.to_nat(67108864), N.add_succ_r(a, p), hM)
      +haM = N.le_trans(1n+a, 1n+Nat.add(a, p), U32.to_nat(67108864), N.le_add_r(a, p), hM1)
      +ei = IP.img.u32.inc_nat(c, 67108864, haM)
      +ia = U32.to_nat(U32.inc(c))
      +hMp = N.le_rw_l(1n+Nat.add(a, p), Nat.add(ia, p), U32.to_nat(67108864),
        Equal.cong(Nat, Nat, z => Nat.add(z, p), 1n+a, ia, Equal.sym(Nat, ia, 1n+a, ei)), hM1)
      +dst1 = Cr.Cir.Cells.set(dst, c, Cr.Cir.Cells.get(src, c))
      +hne = IP.img.u32.ne_gt(c, q, hq_lt)
      +hq_lt2 : N.Le(1n+U32.to_nat(q), ia) =
        %Equal.sym(Nat, ia, 1n+a, ei) : N.Le(1n+U32.to_nat(q), _)
        N.le_succ(1n+U32.to_nat(q), a, hq_lt)
      Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(si.restore_tbl(p, U32.inc(c), src, dst1), q),
        Cr.Cir.Cells.get(dst1, q), Cr.Cir.Cells.get(dst, q),
        si.restore_tbl.get_out(p, U32.inc(c), src, dst1, q, Inl{hq_lt2}, hMp),
        Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(dst1, q),
          Bool.pick(Cr.Cir.Cell, U32.is_eq(c, q), Cr.Cir.Cells.get(src, c), Cr.Cir.Cells.get(dst, q)),
          Cr.Cir.Cells.get(dst, q),
          Lg.cells.get_set(dst, c, Cr.Cir.Cells.get(src, c), q),
          %Equal.sym(Bool, U32.is_eq(c, q), False{}, hne) :
            {Bool.pick(Cr.Cir.Cell, _, Cr.Cir.Cells.get(src, c), Cr.Cir.Cells.get(dst, q)) == Cr.Cir.Cells.get(dst, q) : Cr.Cir.Cell}
          {==}))
    case 1n+(+p) Inr{+hc_le}:
      +a = U32.to_nat(c)
      +hM1 = N.le_rw_l(Nat.add(a, 1n+p), 1n+Nat.add(a, p), U32.to_nat(67108864), N.add_succ_r(a, p), hM)
      +haM = N.le_trans(1n+a, 1n+Nat.add(a, p), U32.to_nat(67108864), N.le_add_r(a, p), hM1)
      +ei = IP.img.u32.inc_nat(c, 67108864, haM)
      +ia = U32.to_nat(U32.inc(c))
      +hMp = N.le_rw_l(1n+Nat.add(a, p), Nat.add(ia, p), U32.to_nat(67108864),
        Equal.cong(Nat, Nat, z => Nat.add(z, p), 1n+a, ia, Equal.sym(Nat, ia, 1n+a, ei)), hM1)
      +dst1 = Cr.Cir.Cells.set(dst, c, Cr.Cir.Cells.get(src, c))
      +hc_le1 = N.le_rw_l(Nat.add(a, 1n+p), 1n+Nat.add(a, p), U32.to_nat(q), N.add_succ_r(a, p), hc_le)
      +h1 = N.le_trans(1n+a, 1n+Nat.add(a, p), U32.to_nat(q), N.le_add_r(a, p), hc_le1)
      +hne = IP.img.u32.ne_lt(c, q, h1)
      +hc_le2 = N.le_rw_l(1n+Nat.add(a, p), Nat.add(ia, p), U32.to_nat(q),
        Equal.cong(Nat, Nat, z => Nat.add(z, p), 1n+a, ia, Equal.sym(Nat, ia, 1n+a, ei)), hc_le1)
      Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(si.restore_tbl(p, U32.inc(c), src, dst1), q),
        Cr.Cir.Cells.get(dst1, q), Cr.Cir.Cells.get(dst, q),
        si.restore_tbl.get_out(p, U32.inc(c), src, dst1, q, Inr{hc_le2}, hMp),
        Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(dst1, q),
          Bool.pick(Cr.Cir.Cell, U32.is_eq(c, q), Cr.Cir.Cells.get(src, c), Cr.Cir.Cells.get(dst, q)),
          Cr.Cir.Cells.get(dst, q),
          Lg.cells.get_set(dst, c, Cr.Cir.Cells.get(src, c), q),
          %Equal.sym(Bool, U32.is_eq(c, q), False{}, hne) :
            {Bool.pick(Cr.Cir.Cell, _, Cr.Cir.Cells.get(src, c), Cr.Cir.Cells.get(dst, q)) == Cr.Cir.Cells.get(dst, q) : Cr.Cir.Cell}
          {==}))

def si.restore_tbl.get_in(n: Nat, +c: U32, +src: Cr.Cir.Cells, +dst: Cr.Cir.Cells, +q: U32,
  +hlo: N.Le(U32.to_nat(c), U32.to_nat(q)),
  +hhi: N.Le(1n+U32.to_nat(q), Nat.add(U32.to_nat(c), n)),
  +hM: N.Le(Nat.add(U32.to_nat(c), n), U32.to_nat(67108864))) ->
  {Cr.Cir.Cells.get(si.restore_tbl(n, c, src, dst), q) == Cr.Cir.Cells.get(src, q) : Cr.Cir.Cell}:
  match n:
    case 0n:
      +h1 = N.le_rw_r(1n+U32.to_nat(q), Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), N.add_zero(U32.to_nat(c)), hhi)
      Empty.absurd({Cr.Cir.Cells.get(dst, q) == Cr.Cir.Cells.get(src, q) : Cr.Cir.Cell},
        si.le_succ_self(U32.to_nat(q), N.le_trans(1n+U32.to_nat(q), U32.to_nat(c), U32.to_nat(q), h1, hlo)))
    case 1n+(+p):
      +a = U32.to_nat(c)
      +hM1 = N.le_rw_l(Nat.add(a, 1n+p), 1n+Nat.add(a, p), U32.to_nat(67108864), N.add_succ_r(a, p), hM)
      +haM = N.le_trans(1n+a, 1n+Nat.add(a, p), U32.to_nat(67108864), N.le_add_r(a, p), hM1)
      +ei = IP.img.u32.inc_nat(c, 67108864, haM)
      +ia = U32.to_nat(U32.inc(c))
      +hMp = N.le_rw_l(1n+Nat.add(a, p), Nat.add(ia, p), U32.to_nat(67108864),
        Equal.cong(Nat, Nat, z => Nat.add(z, p), 1n+a, ia, Equal.sym(Nat, ia, 1n+a, ei)), hM1)
      +dst1 = Cr.Cir.Cells.set(dst, c, Cr.Cir.Cells.get(src, c))
      K.bool.case(U32.is_eq(c, q), {Cr.Cir.Cells.get(si.restore_tbl(p, U32.inc(c), src, dst1), q) == Cr.Cir.Cells.get(src, q) : Cr.Cir.Cell},
        +heq =>
          +ecq = SB.U32.eq(c, q, heq)
          +hq_lt : N.Le(1n+U32.to_nat(q), ia) =
            %Equal.sym(Nat, ia, 1n+a, ei) : N.Le(1n+U32.to_nat(q), _)
            %Equal.sym(U32, c, q, ecq) : N.Le(1n+U32.to_nat(q), 1n+U32.to_nat(_))
            N.le_refl(1n+U32.to_nat(q))
          +efr = si.restore_tbl.get_out(p, U32.inc(c), src, dst1, q, Inl{hq_lt}, hMp)
          +egs = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(dst1, q),
            Bool.pick(Cr.Cir.Cell, U32.is_eq(c, q), Cr.Cir.Cells.get(src, c), Cr.Cir.Cells.get(dst, q)),
            Cr.Cir.Cells.get(src, q),
            Lg.cells.get_set(dst, c, Cr.Cir.Cells.get(src, c), q),
            %Equal.sym(Bool, U32.is_eq(c, q), True{}, heq) :
              {Bool.pick(Cr.Cir.Cell, _, Cr.Cir.Cells.get(src, c), Cr.Cir.Cells.get(dst, q)) == Cr.Cir.Cells.get(src, q) : Cr.Cir.Cell}
            Equal.cong(U32, Cr.Cir.Cell, z => Cr.Cir.Cells.get(src, z), c, q, ecq))
          Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(si.restore_tbl(p, U32.inc(c), src, dst1), q),
            Cr.Cir.Cells.get(dst1, q), Cr.Cir.Cells.get(src, q), efr, egs),
        +hne =>
          +hlt = IP.img.u32.le_ne_lt(c, q, hlo, hne)
          +hlo2 : N.Le(ia, U32.to_nat(q)) = (%Equal.sym(Nat, ia, 1n+a, ei) : N.Le(_, U32.to_nat(q)); hlt)
          +hhi2 = N.le_rw_r(1n+U32.to_nat(q), 1n+Nat.add(a, p), Nat.add(ia, p),
            Equal.cong(Nat, Nat, z => Nat.add(z, p), 1n+a, ia, Equal.sym(Nat, ia, 1n+a, ei)),
            N.le_rw_r(1n+U32.to_nat(q), Nat.add(a, 1n+p), 1n+Nat.add(a, p), N.add_succ_r(a, p), hhi))
          si.restore_tbl.get_in(p, U32.inc(c), src, dst1, q, hlo2, hhi2, hMp))

def si.strip.cell.f0(c: Cr.Cir.Cell) -> {Cr.Cir.Cell.get(0n, SI.strip.cell(c)) == Cr.Cir.Cell.get(0n, c) : U32}:
  match c:
    case Cr.Cir.Cell{_, _, _, _}: {==}

def si.strip.cell.f1(c: Cr.Cir.Cell) -> {Cr.Cir.Cell.get(1n, SI.strip.cell(c)) == Cr.Cir.Cell.get(1n, c) : U32}:
  match c:
    case Cr.Cir.Cell{_, _, _, _}: {==}

def si.strip.cell.f2(c: Cr.Cir.Cell) -> {Cr.Cir.Cell.get(2n, SI.strip.cell(c)) == Cr.Cir.Cell.get(2n, c) : U32}:
  match c:
    case Cr.Cir.Cell{_, _, _, _}: {==}

def si.strip.cell.f3_nr(c: Cr.Cir.Cell, +hnt: {U32.is_eq(U32.and(Cr.Cir.Cell.get(0n, c), 63), Mc.T.ref()) == False{} : Bool}) ->
  {Cr.Cir.Cell.get(3n, SI.strip.cell(c)) == Cr.Cir.Cell.get(3n, c) : U32}:
  match c:
    case Cr.Cir.Cell{+f0, _, _, +f3}:
      %Equal.sym(Bool, U32.is_eq(U32.and(f0, 63), Mc.T.ref()), False{}, hnt) : {Bool.pick(U32, _, 0, f3) == f3 : U32}
      {==}

def si.strip.cell.f3_ref(c: Cr.Cir.Cell, +ht: {U32.is_eq(U32.and(Cr.Cir.Cell.get(0n, c), 63), Mc.T.ref()) == True{} : Bool}) ->
  {Cr.Cir.Cell.get(3n, SI.strip.cell(c)) == 0 : U32}:
  match c:
    case Cr.Cir.Cell{+f0, _, _, +f3}:
      %Equal.sym(Bool, U32.is_eq(U32.and(f0, 63), Mc.T.ref()), True{}, ht) : {Bool.pick(U32, _, 0, f3) == 0 : U32}
      {==}

def si.u32.in_283_307.hi(+q: U32, -G: Type, b: Bool, +e: {U32.is_lt(307, q) == b : Bool},
  +hge: N.Le(283n, U32.to_nat(q)),
  kin: N.Le(283n, U32.to_nat(q)) -> N.Le(U32.to_nat(q), 307n) -> G,
  kout: Or(N.Le(1n+U32.to_nat(q), 283n), N.Le(308n, U32.to_nat(q))) -> G) -> G:
  match b:
    case True{}:
      kout(Inr{IP.img.u32.lt_le(307, q, e)})
    case False{}:
      kin(hge, HpV.view.u32.not_lt_le(307, q, e))

def si.u32.in_283_307.lo(+q: U32, -G: Type, b: Bool, +e: {U32.is_lt(q, 283) == b : Bool},
  kin: N.Le(283n, U32.to_nat(q)) -> N.Le(U32.to_nat(q), 307n) -> G,
  kout: Or(N.Le(1n+U32.to_nat(q), 283n), N.Le(308n, U32.to_nat(q))) -> G) -> G:
  match b:
    case True{}:
      kout(Inl{IP.img.u32.lt_le(q, 283, e)})
    case False{}:
      si.u32.in_283_307.hi(q, G, U32.is_lt(307, q), {==}, HpV.view.u32.not_lt_le(q, 283, e), kin, kout)

def si.u32.in_283_307(+q: U32, -G: Type,
  kin: N.Le(283n, U32.to_nat(q)) -> N.Le(U32.to_nat(q), 307n) -> G,
  kout: Or(N.Le(1n+U32.to_nat(q), 283n), N.Le(308n, U32.to_nat(q))) -> G) -> G:
  si.u32.in_283_307.lo(q, G, U32.is_lt(q, 283), {==}, kin, kout)

# Cell-level view: a VM cell c0 and a Codegen cell c1 agree on fields 0, 1, 2, and on field 3 unless
# c0 is a Ref cell; a Ref cell's field 3 in c1 carries the def's meta
def SI.cell.isref(c: Cr.Cir.Cell) -> Bool:
  U32.is_eq(U32.and(Cr.Cir.Cell.get(0n, c), 63), Mc.T.ref())

def SI.term.refmeta(+meta: Mc.Img.Trie, +v: U32, t: Bk.Term) -> Bool:
  Hp.ImgOK.term.refmeta(meta, v, t)

def SI.mb.refmeta(+meta: Mc.Img.Trie, +v: U32, mt: Maybe<&2, Bk.Term>) -> Bool:
  Hp.ImgOK.mb.refmeta(meta, v, mt)

def SI.cell.refok(+meta: Mc.Img.Trie, c0: Cr.Cir.Cell, c1: Cr.Cir.Cell, mt: Maybe<&2, Bk.Term>) -> Bool:
  Bool.or(Bool.not(SI.cell.isref(c0)), SI.mb.refmeta(meta, Cr.Cir.Cell.get(3n, c1), mt))

# Pairwise cell relation for loading VM cells vs Codegen cells
type SI.CellPair<+c0: Cr.Cir.Cell, +c1: Cr.Cir.Cell, +ts: List<&2, Bk.Term>, +meta: Mc.Img.Trie> is Data:
  SI.CellPair{
    f0: {Cr.Cir.Cell.get(0n, c1) == Cr.Cir.Cell.get(0n, c0) : U32},
    f1: {Cr.Cir.Cell.get(1n, c1) == Cr.Cir.Cell.get(1n, c0) : U32},
    f2: {Cr.Cir.Cell.get(2n, c1) == Cr.Cir.Cell.get(2n, c0) : U32},
    f3: {Bool.pick(U32, SI.cell.isref(c0), Cr.Cir.Cell.get(3n, c0), Cr.Cir.Cell.get(3n, c1)) == Cr.Cir.Cell.get(3n, c0) : U32},
    strip: {VM.StripCell(c1) == c0 : Cr.Cir.Cell},
    ref: {SI.cell.refok(meta, c0, c1, List.head(&2, Bk.Term, ts)) == True{} : Bool}
  }

# Product of two Data relations
type SI.And<A: Data, B: Data> is Data:
  SI.And{fst: A, snd: B}

def SI.ListRel(cs0: List<&2, Cr.Cir.Cell>, cs1: List<&2, Cr.Cir.Cell>, +ts: List<&2, Bk.Term>, +meta: Mc.Img.Trie) -> Data:
  match cs0 cs1:
    case Nil{} Nil{}:
      Unit
    case Con{c0, r0} Con{c1, r1}:
      SI.And<SI.CellPair<c0, c1, ts, meta>, SI.ListRel(r0, r1, List.tail(&2, Bk.Term, ts), meta)>
    case _ _:
      Empty

# The relation at one cell q, where a0 / a1 are the cells q of the VM / Codegen heap
type SI.AtC<+x: Hp.Cx, +meta: Mc.Img.Trie, +q: U32, +a0: Cr.Cir.Cell, +a1: Cr.Cir.Cell> is Data:
  SI.AtC{
    f0: {Cr.Cir.Cell.get(0n, a1) == Cr.Cir.Cell.get(0n, a0) : U32},
    f1: {Cr.Cir.Cell.get(1n, a1) == Cr.Cir.Cell.get(1n, a0) : U32},
    f2: {Cr.Cir.Cell.get(2n, a1) == Cr.Cir.Cell.get(2n, a0) : U32},
    f3: {Bool.pick(U32, SI.cell.isref(a0), Cr.Cir.Cell.get(3n, a0), Cr.Cir.Cell.get(3n, a1)) == Cr.Cir.Cell.get(3n, a0) : U32},
    ref: {Bool.or(Bool.not(U32.is_le(q, Hp.Cx.im(x))), SI.cell.refok(meta, a0, a1, Hp.V.img.at(Hp.Cx.img(x), q))) == True{} : Bool},
    own: {Bool.pick(Cr.Cir.Cell, U32.is_lt(Hp.Cx.im(x), q), a1, a0) == a0 : Cr.Cir.Cell}
  }

def SI.At(+x: Hp.Cx, +meta: Mc.Img.Trie, m0: Cr.Cir.Cells, m1: Cr.Cir.Cells, +q: U32) -> Data:
  SI.AtC<x, meta, q, Cr.Cir.Cells.get(m0, q), Cr.Cir.Cells.get(m1, q)>

# Full relation between the loaded VM image heap m0 and the loaded Codegen image heap m1
type SI.CellRel<+x: Hp.Cx, +meta: Mc.Img.Trie, +m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells> is Data:
  SI.CellRel{
    cs0: List<&2, Cr.Cir.Cell>,
    cs1: List<&2, Cr.Cir.Cell>,
    ts: List<&2, Bk.Term>,
    M: U32,
    e0: {m0 == Cr.Cir.load(cs0, 1, Cr.Cir.Cells.none{}) : Cr.Cir.Cells},
    e1: {m1 == Cr.Cir.load(cs1, 1, Cr.Cir.Cells.none{}) : Cr.Cir.Cells},
    hlr: SI.ListRel(cs0, cs1, ts, meta),
    hd: {List.drop(&2, Bk.Term, Hp.Cx.img(x), 0n) == ts : List<&2, Bk.Term>},
    hb: N.Le(Nat.add(U32.to_nat(1), List.length(&2, Cr.Cir.Cell, cs0)), 1n+U32.to_nat(Hp.Cx.im(x))),
    hM: N.Le(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(M))
  }

# Two heaps agree on fields 0, 1, 2 everywhere, and on field 3 at every non-Ref cell: the loaded
# images, or a heap and its strip
type SI.SameNonRef<+m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells> is Data:
  SI.SameNonRef.img{x: Hp.Cx, meta: Mc.Img.Trie, hr: SI.CellRel<x, meta, m0, m1>}
  SI.SameNonRef.strip{e: {m1 == SI.strip.cells(m0) : Cr.Cir.Cells}}

def si.atc.f0(+x: Hp.Cx, +meta: Mc.Img.Trie, +q: U32, +a0: Cr.Cir.Cell, +a1: Cr.Cir.Cell, a: SI.AtC<x, meta, q, a0, a1>) ->
  {Cr.Cir.Cell.get(0n, a1) == Cr.Cir.Cell.get(0n, a0) : U32}:
  match a:
    case SI.AtC{+e, _, _, _, _, _}:
      e

def si.atc.f1(+x: Hp.Cx, +meta: Mc.Img.Trie, +q: U32, +a0: Cr.Cir.Cell, +a1: Cr.Cir.Cell, a: SI.AtC<x, meta, q, a0, a1>) ->
  {Cr.Cir.Cell.get(1n, a1) == Cr.Cir.Cell.get(1n, a0) : U32}:
  match a:
    case SI.AtC{_, +e, _, _, _, _}:
      e

def si.atc.f2(+x: Hp.Cx, +meta: Mc.Img.Trie, +q: U32, +a0: Cr.Cir.Cell, +a1: Cr.Cir.Cell, a: SI.AtC<x, meta, q, a0, a1>) ->
  {Cr.Cir.Cell.get(2n, a1) == Cr.Cir.Cell.get(2n, a0) : U32}:
  match a:
    case SI.AtC{_, _, +e, _, _, _}:
      e

def si.atc.f3(+x: Hp.Cx, +meta: Mc.Img.Trie, +q: U32, +a0: Cr.Cir.Cell, +a1: Cr.Cir.Cell, a: SI.AtC<x, meta, q, a0, a1>,
  +hnt: {SI.cell.isref(a0) == False{} : Bool}) ->
  {Cr.Cir.Cell.get(3n, a1) == Cr.Cir.Cell.get(3n, a0) : U32}:
  match a:
    case SI.AtC{_, _, _, +e, _, _}:
      %hnt : {Bool.pick(U32, _, Cr.Cir.Cell.get(3n, a0), Cr.Cir.Cell.get(3n, a1)) == Cr.Cir.Cell.get(3n, a0) : U32}
      e

def si.atc.ref(+x: Hp.Cx, +meta: Mc.Img.Trie, +q: U32, +a0: Cr.Cir.Cell, +a1: Cr.Cir.Cell, a: SI.AtC<x, meta, q, a0, a1>) ->
  {Bool.or(Bool.not(U32.is_le(q, Hp.Cx.im(x))), SI.cell.refok(meta, a0, a1, Hp.V.img.at(Hp.Cx.img(x), q))) == True{} : Bool}:
  match a:
    case SI.AtC{_, _, _, _, +e, _}:
      e

def si.atc.own(+x: Hp.Cx, +meta: Mc.Img.Trie, +q: U32, +a0: Cr.Cir.Cell, +a1: Cr.Cir.Cell, a: SI.AtC<x, meta, q, a0, a1>) ->
  {Bool.pick(Cr.Cir.Cell, U32.is_lt(Hp.Cx.im(x), q), a1, a0) == a0 : Cr.Cir.Cell}:
  match a:
    case SI.AtC{_, _, _, _, _, +e}:
      e

def si.pick_same(-A: Data, b: Bool, +a: A) -> {Bool.pick(A, b, a, a) == a : A}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def si.get_at_none(n: Nat, w: Word(n)) -> {Cr.Cir.Cells.get.at(n, w, Cr.Cir.Cells.none{}) == Cr.Cir.Cell.zero() : Cr.Cir.Cell}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match w:
        case WCon{bit, _}:
          match bit:
            case False{}:
              {==}
            case True{}:
              {==}

def si.get_none(q: U32) -> {Cr.Cir.Cells.get(Cr.Cir.Cells.none{}, q) == Cr.Cir.Cell.zero() : Cr.Cir.Cell}:
  match q:
    case U32{w}:
      si.get_at_none(32n, w)

def si.at.none(+x: Hp.Cx, +meta: Mc.Img.Trie, +q: U32) -> SI.At(x, meta, Cr.Cir.Cells.none{}, Cr.Cir.Cells.none{}, q):
  +z = Cr.Cir.Cells.get(Cr.Cir.Cells.none{}, q)
  +mt = Hp.V.img.at(Hp.Cx.img(x), q)
  +rf : {SI.cell.refok(meta, z, z, mt) == True{} : Bool} =
    (%Equal.sym(Cr.Cir.Cell, z, Cr.Cir.Cell.zero(), si.get_none(q)) : {SI.cell.refok(meta, _, z, mt) == True{} : Bool}; {==})
  SI.AtC{{==}, {==}, {==}, si.pick_same(U32, SI.cell.isref(z), Cr.Cir.Cell.get(3n, z)),
    K.bool.or_r(Bool.not(U32.is_le(q, Hp.Cx.im(x))), SI.cell.refok(meta, z, z, mt), rf),
    si.pick_same(Cr.Cir.Cell, U32.is_lt(Hp.Cx.im(x), q), z)}

def si.at.of_pair(+x: Hp.Cx, +meta: Mc.Img.Trie, +at: U32, +q: U32, +c0: Cr.Cir.Cell, +c1: Cr.Cir.Cell,
  +ts: List<&2, Bk.Term>, hp: SI.CellPair<c0, c1, ts, meta>, +eaq: {at == q : U32},
  +hle_im: N.Le(U32.to_nat(at), U32.to_nat(Hp.Cx.im(x))),
  +himg_hd: {Hp.V.img.at(Hp.Cx.img(x), at) == List.head(&2, Bk.Term, ts) : Maybe<&2, Bk.Term>}) ->
  SI.AtC<x, meta, q, c0, c1>:
  match hp:
    case SI.CellPair{+p0, +p1, +p2, +p3, +_, +pref}:
      +hle_q : N.Le(U32.to_nat(q), U32.to_nat(Hp.Cx.im(x))) =
        (%eaq : N.Le(U32.to_nat(_), U32.to_nat(Hp.Cx.im(x))); hle_im)
      +hnlt = IP.img.u32.nlt_of_le(Hp.Cx.im(x), q, hle_q)
      +hhd_q : {Hp.V.img.at(Hp.Cx.img(x), q) == List.head(&2, Bk.Term, ts) : Maybe<&2, Bk.Term>} =
        (%eaq : {Hp.V.img.at(Hp.Cx.img(x), _) == List.head(&2, Bk.Term, ts) : Maybe<&2, Bk.Term>}; himg_hd)
      +own : {Bool.pick(Cr.Cir.Cell, U32.is_lt(Hp.Cx.im(x), q), c1, c0) == c0 : Cr.Cir.Cell} =
        (%Equal.sym(Bool, U32.is_lt(Hp.Cx.im(x), q), False{}, hnlt) : {Bool.pick(Cr.Cir.Cell, _, c1, c0) == c0 : Cr.Cir.Cell}; {==})
      +rf : {SI.cell.refok(meta, c0, c1, Hp.V.img.at(Hp.Cx.img(x), q)) == True{} : Bool} =
        (%Equal.sym(Maybe<&2, Bk.Term>, Hp.V.img.at(Hp.Cx.img(x), q), List.head(&2, Bk.Term, ts), hhd_q) :
          {SI.cell.refok(meta, c0, c1, _) == True{} : Bool}; pref)
      SI.AtC{p0, p1, p2, p3,
        K.bool.or_r(Bool.not(U32.is_le(q, Hp.Cx.im(x))), SI.cell.refok(meta, c0, c1, Hp.V.img.at(Hp.Cx.img(x), q)), rf),
        own}

def si.at.set(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +at: U32,
  +c0: Cr.Cir.Cell, +c1: Cr.Cir.Cell, +ts: List<&2, Bk.Term>, +q: U32,
  +hq: SI.At(x, meta, m0, m1, q),
  +hp: SI.CellPair<c0, c1, ts, meta>,
  +hle_im: N.Le(U32.to_nat(at), U32.to_nat(Hp.Cx.im(x))),
  +himg_hd: {Hp.V.img.at(Hp.Cx.img(x), at) == List.head(&2, Bk.Term, ts) : Maybe<&2, Bk.Term>}
) -> SI.At(x, meta, Cr.Cir.Cells.set(m0, at, c0), Cr.Cir.Cells.set(m1, at, c1), q):
  +g0 = Cr.Cir.Cells.get(m0, q)
  +g1 = Cr.Cir.Cells.get(m1, q)
  +p0 = Bool.pick(Cr.Cir.Cell, U32.is_eq(at, q), c0, g0)
  +p1 = Bool.pick(Cr.Cir.Cell, U32.is_eq(at, q), c1, g1)
  %Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m0, at, c0), q), p0, Lg.cells.get_set(m0, at, c0, q)) :
    SI.AtC<x, meta, q, _, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m1, at, c1), q)>
  %Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m1, at, c1), q), p1, Lg.cells.get_set(m1, at, c1, q)) :
    SI.AtC<x, meta, q, p0, _>
  K.bool.case(U32.is_eq(at, q), SI.AtC<x, meta, q, p0, p1>,
    +heq =>
      %Equal.sym(Bool, U32.is_eq(at, q), True{}, heq) :
        SI.AtC<x, meta, q, Bool.pick(Cr.Cir.Cell, _, c0, g0), Bool.pick(Cr.Cir.Cell, _, c1, g1)>
      si.at.of_pair(x, meta, at, q, c0, c1, ts, hp, SB.U32.eq(at, q, heq), hle_im, himg_hd),
    +hne =>
      %Equal.sym(Bool, U32.is_eq(at, q), False{}, hne) :
        SI.AtC<x, meta, q, Bool.pick(Cr.Cir.Cell, _, c0, g0), Bool.pick(Cr.Cir.Cell, _, c1, g1)>
      hq)

def si.img_at.of_drop(+img: List<&2, Bk.Term>, +ts: List<&2, Bk.Term>, +at: U32, +j: Nat,
  +hd: {List.drop(&2, Bk.Term, img, j) == ts : List<&2, Bk.Term>},
  +hj: {U32.to_nat(at) == 1n+j : Nat}) ->
  {Hp.V.img.at(img, at) == List.head(&2, Bk.Term, ts) : Maybe<&2, Bk.Term>}:
  +h1 : N.Le(1n, U32.to_nat(at)) = (%Equal.sym(Nat, U32.to_nat(at), 1n+j, hj) : N.Le(1n, _); N.le_zero(j))
  +ej = IP.st.succ.inj(U32.to_nat(U32.sub(at, 1)), j,
    Equal.trans(Nat, 1n+U32.to_nat(U32.sub(at, 1)), U32.to_nat(at), 1n+j, IP.st.dec.nat(at, h1), hj))
  %Equal.sym(Nat, U32.to_nat(U32.sub(at, 1)), j, ej) :
    {List.get(&2, Bk.Term, img, _) == List.head(&2, Bk.Term, ts) : Maybe<&2, Bk.Term>}
  Equal.trans(Maybe<&2, Bk.Term>, List.get(&2, Bk.Term, img, j), List.head(&2, Bk.Term, List.drop(&2, Bk.Term, img, j)),
    List.head(&2, Bk.Term, ts), IP.st.get.hd(img, j),
    Equal.cong(List<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => List.head(&2, Bk.Term, z), List.drop(&2, Bk.Term, img, j), ts, hd))

def si.load.at(
  cs0: List<&2, Cr.Cir.Cell>, cs1: List<&2, Cr.Cir.Cell>, +ts: List<&2, Bk.Term>,
  +x: Hp.Cx, +meta: Mc.Img.Trie, +at: U32, +m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +M: U32, +j: Nat, +q: U32,
  +hq: SI.At(x, meta, m0, m1, q),
  +hlr: SI.ListRel(cs0, cs1, ts, meta),
  +hd: {List.drop(&2, Bk.Term, Hp.Cx.img(x), j) == ts : List<&2, Bk.Term>},
  +hj: {U32.to_nat(at) == 1n+j : Nat},
  +hb: N.Le(Nat.add(U32.to_nat(at), List.length(&2, Cr.Cir.Cell, cs0)), 1n+U32.to_nat(Hp.Cx.im(x))),
  +hM: N.Le(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(M))
) -> SI.At(x, meta, Cr.Cir.load(cs0, at, m0), Cr.Cir.load(cs1, at, m1), q):
  match cs0 cs1:
    case Nil{} Nil{}:
      hq
    case Con{+c0, +r0} Con{+c1, +r1}:
      match hlr:
        case SI.And{+hp, +hlr_r}:
          +a = U32.to_nat(at)
          +l = List.length(&2, Cr.Cir.Cell, r0)
          +hb1 = N.le_rw_l(Nat.add(a, 1n+l), 1n+Nat.add(a, l), 1n+U32.to_nat(Hp.Cx.im(x)), N.add_succ_r(a, l), hb)
          +hai = N.le_trans(a, Nat.add(a, l), U32.to_nat(Hp.Cx.im(x)), N.le_add_r(a, l), hb1)
          +haM = N.le_trans(1n+a, 1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(M), hai, hM)
          +ei = IP.img.u32.inc_nat(at, M, haM)
          +ia = U32.to_nat(U32.inc(at))
          +hb2 = N.le_rw_l(1n+Nat.add(a, l), Nat.add(ia, l), 1n+U32.to_nat(Hp.Cx.im(x)),
            Equal.cong(Nat, Nat, z => Nat.add(z, l), 1n+a, ia, Equal.sym(Nat, ia, 1n+a, ei)), hb1)
          +hd2 = Equal.trans(List<&2, Bk.Term>, List.drop(&2, Bk.Term, Hp.Cx.img(x), 1n+j),
            List.tail(&2, Bk.Term, List.drop(&2, Bk.Term, Hp.Cx.img(x), j)), List.tail(&2, Bk.Term, ts),
            IP.st.drop.tl(Hp.Cx.img(x), j),
            Equal.cong(List<&2, Bk.Term>, List<&2, Bk.Term>, z => List.tail(&2, Bk.Term, z),
              List.drop(&2, Bk.Term, Hp.Cx.img(x), j), ts, hd))
          +hj2 = Equal.trans(Nat, ia, 1n+a, 2n+j, ei, Equal.cong(Nat, Nat, z => 1n+z, a, 1n+j, hj))
          +hq1 = si.at.set(x, meta, m0, m1, at, c0, c1, ts, q, hq, hp, hai, si.img_at.of_drop(Hp.Cx.img(x), ts, at, j, hd, hj))
          si.load.at(r0, r1, List.tail(&2, Bk.Term, ts), x, meta, U32.inc(at),
            Cr.Cir.Cells.set(m0, at, c0), Cr.Cir.Cells.set(m1, at, c1), M, 1n+j, q, hq1, hlr_r, hd2, hj2, hb2, hM)
    case Nil{} Con{_, _}:
      Empty.absurd(SI.At(x, meta, Cr.Cir.load(cs0, at, m0), Cr.Cir.load(cs1, at, m1), q), hlr)
    case Con{_, _} Nil{}:
      Empty.absurd(SI.At(x, meta, Cr.Cir.load(cs0, at, m0), Cr.Cir.load(cs1, at, m1), q), hlr)

def si.crel.at(+x: Hp.Cx, +meta: Mc.Img.Trie, +m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +q: U32,
  +hr: SI.CellRel<x, meta, m0, m1>) -> SI.At(x, meta, m0, m1, q):
  match hr:
    case SI.CellRel{+cs0, +cs1, +ts, +M, +e0, +e1, +hlr, +hd, +hb, +hM}:
      +l0 = Cr.Cir.load(cs0, 1, Cr.Cir.Cells.none{})
      +l1 = Cr.Cir.load(cs1, 1, Cr.Cir.Cells.none{})
      %Equal.sym(Cr.Cir.Cells, m0, l0, e0) : SI.At(x, meta, _, m1, q)
      %Equal.sym(Cr.Cir.Cells, m1, l1, e1) : SI.At(x, meta, l0, _, q)
      si.load.at(cs0, cs1, ts, x, meta, 1, Cr.Cir.Cells.none{}, Cr.Cir.Cells.none{}, M, 0n, q,
        si.at.none(x, meta, q), hlr, hd, {==}, hb, hM)

# Per-cell facts of a heap m and its strip
def si.strip.snr.f0(+m: Cr.Cir.Cells, +c: U32) ->
  {Hp.Fd(0n, SI.strip.cells(m), c) == Hp.Fd(0n, m, c) : U32}:
  +m1 = SI.strip.cells(m)
  si.u32.in_283_307(c, {Hp.Fd(0n, m1, c) == Hp.Fd(0n, m, c) : U32},
    hlo => hhi => Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m1, c), Cr.Cir.Cells.get(m, c),
      si.restore_tbl.get_in(25n, Mc.I.table(), m, si.strip.raw(m), c, hlo, hhi, Unit{})),
    hout => Equal.trans(U32, Hp.Fd(0n, m1, c), Cr.Cir.Cell.get(0n, SI.strip.cell(Cr.Cir.Cells.get(m, c))), Hp.Fd(0n, m, c),
      Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m1, c), SI.strip.cell(Cr.Cir.Cells.get(m, c)),
        Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m1, c), Cr.Cir.Cells.get(si.strip.raw(m), c), SI.strip.cell(Cr.Cir.Cells.get(m, c)),
          si.restore_tbl.get_out(25n, Mc.I.table(), m, si.strip.raw(m), c, hout, Unit{}), si.strip.raw.get(m, c))),
      si.strip.cell.f0(Cr.Cir.Cells.get(m, c))))

def si.strip.snr.f1(+m: Cr.Cir.Cells, +c: U32) ->
  {Hp.Fd(1n, SI.strip.cells(m), c) == Hp.Fd(1n, m, c) : U32}:
  +m1 = SI.strip.cells(m)
  si.u32.in_283_307(c, {Hp.Fd(1n, m1, c) == Hp.Fd(1n, m, c) : U32},
    hlo => hhi => Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m1, c), Cr.Cir.Cells.get(m, c),
      si.restore_tbl.get_in(25n, Mc.I.table(), m, si.strip.raw(m), c, hlo, hhi, Unit{})),
    hout => Equal.trans(U32, Hp.Fd(1n, m1, c), Cr.Cir.Cell.get(1n, SI.strip.cell(Cr.Cir.Cells.get(m, c))), Hp.Fd(1n, m, c),
      Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m1, c), SI.strip.cell(Cr.Cir.Cells.get(m, c)),
        Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m1, c), Cr.Cir.Cells.get(si.strip.raw(m), c), SI.strip.cell(Cr.Cir.Cells.get(m, c)),
          si.restore_tbl.get_out(25n, Mc.I.table(), m, si.strip.raw(m), c, hout, Unit{}), si.strip.raw.get(m, c))),
      si.strip.cell.f1(Cr.Cir.Cells.get(m, c))))

def si.strip.snr.f2(+m: Cr.Cir.Cells, +c: U32) ->
  {Hp.Fd(2n, SI.strip.cells(m), c) == Hp.Fd(2n, m, c) : U32}:
  +m1 = SI.strip.cells(m)
  si.u32.in_283_307(c, {Hp.Fd(2n, m1, c) == Hp.Fd(2n, m, c) : U32},
    hlo => hhi => Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(2n, z), Cr.Cir.Cells.get(m1, c), Cr.Cir.Cells.get(m, c),
      si.restore_tbl.get_in(25n, Mc.I.table(), m, si.strip.raw(m), c, hlo, hhi, Unit{})),
    hout => Equal.trans(U32, Hp.Fd(2n, m1, c), Cr.Cir.Cell.get(2n, SI.strip.cell(Cr.Cir.Cells.get(m, c))), Hp.Fd(2n, m, c),
      Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(2n, z), Cr.Cir.Cells.get(m1, c), SI.strip.cell(Cr.Cir.Cells.get(m, c)),
        Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m1, c), Cr.Cir.Cells.get(si.strip.raw(m), c), SI.strip.cell(Cr.Cir.Cells.get(m, c)),
          si.restore_tbl.get_out(25n, Mc.I.table(), m, si.strip.raw(m), c, hout, Unit{}), si.strip.raw.get(m, c))),
      si.strip.cell.f2(Cr.Cir.Cells.get(m, c))))

def si.strip.snr.f3(+m: Cr.Cir.Cells, +c: U32, +hnt: {U32.is_eq(Hp.Tg(m, c), Mc.T.ref()) == False{} : Bool}) ->
  {Hp.Fd(3n, SI.strip.cells(m), c) == Hp.Fd(3n, m, c) : U32}:
  +m1 = SI.strip.cells(m)
  si.u32.in_283_307(c, {Hp.Fd(3n, m1, c) == Hp.Fd(3n, m, c) : U32},
    hlo => hhi => Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(3n, z), Cr.Cir.Cells.get(m1, c), Cr.Cir.Cells.get(m, c),
      si.restore_tbl.get_in(25n, Mc.I.table(), m, si.strip.raw(m), c, hlo, hhi, Unit{})),
    hout => Equal.trans(U32, Hp.Fd(3n, m1, c), Cr.Cir.Cell.get(3n, SI.strip.cell(Cr.Cir.Cells.get(m, c))), Hp.Fd(3n, m, c),
      Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(3n, z), Cr.Cir.Cells.get(m1, c), SI.strip.cell(Cr.Cir.Cells.get(m, c)),
        Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m1, c), Cr.Cir.Cells.get(si.strip.raw(m), c), SI.strip.cell(Cr.Cir.Cells.get(m, c)),
          si.restore_tbl.get_out(25n, Mc.I.table(), m, si.strip.raw(m), c, hout, Unit{}), si.strip.raw.get(m, c))),
      si.strip.cell.f3_nr(Cr.Cir.Cells.get(m, c), hnt)))

def si.snr.f0(+m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +c: U32, +h: SI.SameNonRef<m0, m1>) ->
  {Hp.Fd(0n, m1, c) == Hp.Fd(0n, m0, c) : U32}:
  match h:
    case SI.SameNonRef.img{+x, +meta, +hr}:
      si.atc.f0(x, meta, c, Cr.Cir.Cells.get(m0, c), Cr.Cir.Cells.get(m1, c), si.crel.at(x, meta, m0, m1, c, hr))
    case SI.SameNonRef.strip{+e}:
      %Equal.sym(Cr.Cir.Cells, m1, SI.strip.cells(m0), e) : {Hp.Fd(0n, _, c) == Hp.Fd(0n, m0, c) : U32}
      si.strip.snr.f0(m0, c)

def si.snr.f1(+m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +c: U32, +h: SI.SameNonRef<m0, m1>) ->
  {Hp.Fd(1n, m1, c) == Hp.Fd(1n, m0, c) : U32}:
  match h:
    case SI.SameNonRef.img{+x, +meta, +hr}:
      si.atc.f1(x, meta, c, Cr.Cir.Cells.get(m0, c), Cr.Cir.Cells.get(m1, c), si.crel.at(x, meta, m0, m1, c, hr))
    case SI.SameNonRef.strip{+e}:
      %Equal.sym(Cr.Cir.Cells, m1, SI.strip.cells(m0), e) : {Hp.Fd(1n, _, c) == Hp.Fd(1n, m0, c) : U32}
      si.strip.snr.f1(m0, c)

def si.snr.f2(+m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +c: U32, +h: SI.SameNonRef<m0, m1>) ->
  {Hp.Fd(2n, m1, c) == Hp.Fd(2n, m0, c) : U32}:
  match h:
    case SI.SameNonRef.img{+x, +meta, +hr}:
      si.atc.f2(x, meta, c, Cr.Cir.Cells.get(m0, c), Cr.Cir.Cells.get(m1, c), si.crel.at(x, meta, m0, m1, c, hr))
    case SI.SameNonRef.strip{+e}:
      %Equal.sym(Cr.Cir.Cells, m1, SI.strip.cells(m0), e) : {Hp.Fd(2n, _, c) == Hp.Fd(2n, m0, c) : U32}
      si.strip.snr.f2(m0, c)

def si.snr.f3(+m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +c: U32, +h: SI.SameNonRef<m0, m1>,
  +hnt: {U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()) == False{} : Bool}) ->
  {Hp.Fd(3n, m1, c) == Hp.Fd(3n, m0, c) : U32}:
  match h:
    case SI.SameNonRef.img{+x, +meta, +hr}:
      si.atc.f3(x, meta, c, Cr.Cir.Cells.get(m0, c), Cr.Cir.Cells.get(m1, c), si.crel.at(x, meta, m0, m1, c, hr), hnt)
    case SI.SameNonRef.strip{+e}:
      %Equal.sym(Cr.Cir.Cells, m1, SI.strip.cells(m0), e) : {Hp.Fd(3n, _, c) == Hp.Fd(3n, m0, c) : U32}
      si.strip.snr.f3(m0, c, hnt)

def si.snr.tg(+m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +c: U32, +h: SI.SameNonRef<m0, m1>) ->
  {Hp.Tg(m1, c) == Hp.Tg(m0, c) : U32}:
  Equal.cong(U32, U32, z => U32.and(z, 63), Hp.Fd(0n, m1, c), Hp.Fd(0n, m0, c), si.snr.f0(m0, m1, c, h))

def si.snr.qn(+m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +c: U32, +h: SI.SameNonRef<m0, m1>) ->
  {Hp.Qn(m1, c) == Hp.Qn(m0, c) : U32}:
  Equal.cong(U32, U32, z => U32.and(U32.shrn(z, 6n), 3), Hp.Fd(0n, m1, c), Hp.Fd(0n, m0, c), si.snr.f0(m0, m1, c, h))

def si.snr.fl(+m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +c: U32, +bit: U32, +h: SI.SameNonRef<m0, m1>) ->
  {Hp.Fl(m1, c, bit) == Hp.Fl(m0, c, bit) : Bool}:
  Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, bit), 0), Hp.Fd(0n, m1, c), Hp.Fd(0n, m0, c), si.snr.f0(m0, m1, c, h))

def si.snr.fv(+m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +c: U32, +h: SI.SameNonRef<m0, m1>) ->
  {Hp.Fv(m1, c) == Hp.Fv(m0, c) : U32}:
  Equal.cong(U32, U32, z => U32.shrn(z, 13n), Hp.Fd(0n, m1, c), Hp.Fd(0n, m0, c), si.snr.f0(m0, m1, c, h))

def si.snr.mask(+m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +c: U32, +h: SI.SameNonRef<m0, m1>) ->
  {Hp.V.mask(m1, c) == Hp.V.mask(m0, c) : U32}:
  IP.img.frame.mask(m0, m1, c, si.snr.f0(m0, m1, c, h))

def si.snr.mask_ref(+m: Cr.Cir.Cells, +c: U32, +ht: {U32.is_eq(Hp.Tg(m, c), Mc.T.ref()) == True{} : Bool}) ->
  {Hp.V.mask(m, c) == 0 : U32}:
  +et = SB.U32.eq(Hp.Tg(m, c), Mc.T.ref(), ht)
  +eb = K.bool.case(Hp.Fl(m, c, Mc.F.build()), {Hp.V.mask(m, c) == 0 : U32},
    +h1 =>
      %Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), True{}, h1) :
        {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))), Hs.Tbl.mask(Hp.Tg(m, c))) == 0 : U32}
      %Equal.sym(U32, Hp.Tg(m, c), Mc.T.ref(), et) :
        {U32.and(Hs.Tbl.mask(_), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))) == 0 : U32}
      Hs.mask.zero_and(U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))),
    +h0 =>
      %Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), False{}, h0) :
        {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))), Hs.Tbl.mask(Hp.Tg(m, c))) == 0 : U32}
      %Equal.sym(U32, Hp.Tg(m, c), Mc.T.ref(), et) : {Hs.Tbl.mask(_) == 0 : U32}
      {==})
  eb

def si.snr.ptrs(+m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +c: U32, +h: SI.SameNonRef<m0, m1>) ->
  {Hp.Ptrs(m1, c) == Hp.Ptrs(m0, c) : List<&2, U32>}:
  +em = si.snr.mask(m0, m1, c, h)
  +e2 = si.snr.f2(m0, m1, c, h)
  K.bool.case(U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()), {Hp.Ptrs(m1, c) == Hp.Ptrs(m0, c) : List<&2, U32>},
    +ht =>
      +em0 = si.snr.mask_ref(m0, c, ht)
      +em1 = Equal.trans(U32, Hp.V.mask(m1, c), Hp.V.mask(m0, c), 0, em, em0)
      %Equal.sym(U32, Hp.V.mask(m1, c), 0, em1) :
        {Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m1, c), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m1, c), [])) == Hp.Ptrs(m0, c) : List<&2, U32>}
      %Equal.sym(U32, Hp.V.mask(m0, c), 0, em0) :
        {[] == Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m0, c), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m0, c), [])) : List<&2, U32>}
      {==},
    +hnt =>
      +e3 = si.snr.f3(m0, m1, c, h, hnt)
      %Equal.sym(U32, Hp.V.mask(m1, c), Hp.V.mask(m0, c), em) :
        {Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m1, c), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m1, c), [])) == Hp.Ptrs(m0, c) : List<&2, U32>}
      %Equal.sym(U32, Hp.Fd(2n, m1, c), Hp.Fd(2n, m0, c), e2) :
        {Hp.V.opt(U32.and(Hp.V.mask(m0, c), 1), _, Hp.V.opt(U32.and(Hp.V.mask(m0, c), 2), Hp.Fd(3n, m1, c), [])) == Hp.Ptrs(m0, c) : List<&2, U32>}
      %Equal.sym(U32, Hp.Fd(3n, m1, c), Hp.Fd(3n, m0, c), e3) :
        {Hp.V.opt(U32.and(Hp.V.mask(m0, c), 1), Hp.Fd(2n, m0, c), Hp.V.opt(U32.and(Hp.V.mask(m0, c), 2), _, [])) == Hp.Ptrs(m0, c) : List<&2, U32>}
      {==})

def si.snr.fv_kid2(+m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +c: U32, +h: SI.SameNonRef<m0, m1>) ->
  {Hp.V.fv.kid(m1, c, 2n, 1) == Hp.V.fv.kid(m0, c, 2n, 1) : U32}:
  +et = si.snr.tg(m0, m1, c, h)
  +e2 = si.snr.f2(m0, m1, c, h)
  +efv = Equal.trans(U32, Hp.Fv(m1, Hp.Fd(2n, m1, c)), Hp.Fv(m1, Hp.Fd(2n, m0, c)), Hp.Fv(m0, Hp.Fd(2n, m0, c)),
    Equal.cong(U32, U32, z => Hp.Fv(m1, z), Hp.Fd(2n, m1, c), Hp.Fd(2n, m0, c), e2),
    si.snr.fv(m0, m1, Hp.Fd(2n, m0, c), h))
  %Equal.sym(U32, Hp.Tg(m1, c), Hp.Tg(m0, c), et) :
    {Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)), 0,
      Mc.Img.down(Hp.Fv(m1, Hp.Fd(2n, m1, c)), U32.from_nat(Hs.Tbl.bind(_, 2n)))) == Hp.V.fv.kid(m0, c, 2n, 1) : U32}
  %Equal.sym(U32, Hp.Fv(m1, Hp.Fd(2n, m1, c)), Hp.Fv(m0, Hp.Fd(2n, m0, c)), efv) :
    {Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m0, c)), 1)), 0,
      Mc.Img.down(_, U32.from_nat(Hs.Tbl.bind(Hp.Tg(m0, c), 2n)))) == Hp.V.fv.kid(m0, c, 2n, 1) : U32}
  {==}

def si.snr.fv_kid3(+m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +c: U32, +h: SI.SameNonRef<m0, m1>) ->
  {Hp.V.fv.kid(m1, c, 3n, 2) == Hp.V.fv.kid(m0, c, 3n, 2) : U32}:
  +et = si.snr.tg(m0, m1, c, h)
  K.bool.case(U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()), {Hp.V.fv.kid(m1, c, 3n, 2) == Hp.V.fv.kid(m0, c, 3n, 2) : U32},
    +ht =>
      +et0 = SB.U32.eq(Hp.Tg(m0, c), Mc.T.ref(), ht)
      +et1 = Equal.trans(U32, Hp.Tg(m1, c), Hp.Tg(m0, c), Mc.T.ref(), et, et0)
      %Equal.sym(U32, Hp.Tg(m1, c), Mc.T.ref(), et1) :
        {Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)), 0,
          Mc.Img.down(Hp.Fv(m1, Hp.Fd(3n, m1, c)), U32.from_nat(Hs.Tbl.bind(_, 3n)))) == Hp.V.fv.kid(m0, c, 3n, 2) : U32}
      %Equal.sym(U32, Hp.Tg(m0, c), Mc.T.ref(), et0) :
        {0 == Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)), 0,
          Mc.Img.down(Hp.Fv(m0, Hp.Fd(3n, m0, c)), U32.from_nat(Hs.Tbl.bind(_, 3n)))) : U32}
      {==},
    +hnt =>
      +e3 = si.snr.f3(m0, m1, c, h, hnt)
      +efv = Equal.trans(U32, Hp.Fv(m1, Hp.Fd(3n, m1, c)), Hp.Fv(m1, Hp.Fd(3n, m0, c)), Hp.Fv(m0, Hp.Fd(3n, m0, c)),
        Equal.cong(U32, U32, z => Hp.Fv(m1, z), Hp.Fd(3n, m1, c), Hp.Fd(3n, m0, c), e3),
        si.snr.fv(m0, m1, Hp.Fd(3n, m0, c), h))
      %Equal.sym(U32, Hp.Tg(m1, c), Hp.Tg(m0, c), et) :
        {Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)), 0,
          Mc.Img.down(Hp.Fv(m1, Hp.Fd(3n, m1, c)), U32.from_nat(Hs.Tbl.bind(_, 3n)))) == Hp.V.fv.kid(m0, c, 3n, 2) : U32}
      %Equal.sym(U32, Hp.Fv(m1, Hp.Fd(3n, m1, c)), Hp.Fv(m0, Hp.Fd(3n, m0, c)), efv) :
        {Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m0, c)), 2)), 0,
          Mc.Img.down(_, U32.from_nat(Hs.Tbl.bind(Hp.Tg(m0, c), 3n)))) == Hp.V.fv.kid(m0, c, 3n, 2) : U32}
      {==})

def si.snr.fv_ok(+m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +c: U32, +h: SI.SameNonRef<m0, m1>) ->
  {Hp.V.fv.ok(m1, c) == Hp.V.fv.ok(m0, c) : Bool}:
  +et = si.snr.tg(m0, m1, c, h)
  +efv = si.snr.fv(m0, m1, c, h)
  +e2 = si.snr.f2(m0, m1, c, h)
  +ek2 = si.snr.fv_kid2(m0, m1, c, h)
  +ek3 = si.snr.fv_kid3(m0, m1, c, h)
  %Equal.sym(U32, Hp.Tg(m1, c), Hp.Tg(m0, c), et) :
    {Bool.pick(Bool, U32.is_zero(_),
      U32.is_zero(Hp.Fv(m1, c)) || U32.is_eq(Hp.Fv(m1, c), Hp.V.fv.var(Hp.Fd(2n, m1, c))),
      U32.is_eq(Hp.Fv(m1, c), U32.max(Hp.V.fv.kid(m1, c, 2n, 1), Hp.V.fv.kid(m1, c, 3n, 2)))) == Hp.V.fv.ok(m0, c) : Bool}
  %Equal.sym(U32, Hp.Fv(m1, c), Hp.Fv(m0, c), efv) :
    {Bool.pick(Bool, U32.is_zero(Hp.Tg(m0, c)),
      U32.is_zero(_) || U32.is_eq(_, Hp.V.fv.var(Hp.Fd(2n, m1, c))),
      U32.is_eq(_, U32.max(Hp.V.fv.kid(m1, c, 2n, 1), Hp.V.fv.kid(m1, c, 3n, 2)))) == Hp.V.fv.ok(m0, c) : Bool}
  %Equal.sym(U32, Hp.Fd(2n, m1, c), Hp.Fd(2n, m0, c), e2) :
    {Bool.pick(Bool, U32.is_zero(Hp.Tg(m0, c)),
      U32.is_zero(Hp.Fv(m0, c)) || U32.is_eq(Hp.Fv(m0, c), Hp.V.fv.var(_)),
      U32.is_eq(Hp.Fv(m0, c), U32.max(Hp.V.fv.kid(m1, c, 2n, 1), Hp.V.fv.kid(m1, c, 3n, 2)))) == Hp.V.fv.ok(m0, c) : Bool}
  %Equal.sym(U32, Hp.V.fv.kid(m1, c, 2n, 1), Hp.V.fv.kid(m0, c, 2n, 1), ek2) :
    {Bool.pick(Bool, U32.is_zero(Hp.Tg(m0, c)),
      U32.is_zero(Hp.Fv(m0, c)) || U32.is_eq(Hp.Fv(m0, c), Hp.V.fv.var(Hp.Fd(2n, m0, c))),
      U32.is_eq(Hp.Fv(m0, c), U32.max(_, Hp.V.fv.kid(m1, c, 3n, 2)))) == Hp.V.fv.ok(m0, c) : Bool}
  %Equal.sym(U32, Hp.V.fv.kid(m1, c, 3n, 2), Hp.V.fv.kid(m0, c, 3n, 2), ek3) :
    {Bool.pick(Bool, U32.is_zero(Hp.Tg(m0, c)),
      U32.is_zero(Hp.Fv(m0, c)) || U32.is_eq(Hp.Fv(m0, c), Hp.V.fv.var(Hp.Fd(2n, m0, c))),
      U32.is_eq(Hp.Fv(m0, c), U32.max(Hp.V.fv.kid(m0, c, 2n, 1), _))) == Hp.V.fv.ok(m0, c) : Bool}
  {==}

def si.snr.all_static(cs: List<&2, U32>, +m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +h: SI.SameNonRef<m0, m1>) ->
  {Hp.V.all.static(cs, m1) == Hp.V.all.static(cs, m0) : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, rest}:
      %Equal.sym(Bool, Hp.Fl(m1, c, Mc.F.static()), Hp.Fl(m0, c, Mc.F.static()), si.snr.fl(m0, m1, c, Mc.F.static(), h)) :
        {_ && Hp.V.all.static(rest, m1) == Hp.Fl(m0, c, Mc.F.static()) && Hp.V.all.static(rest, m0) : Bool}
      Equal.cong(Bool, Bool, z => Hp.Fl(m0, c, Mc.F.static()) && z,
        Hp.V.all.static(rest, m1), Hp.V.all.static(rest, m0), si.snr.all_static(rest, m0, m1, h))

def si.snr.st_ok(+m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +c: U32, +h: SI.SameNonRef<m0, m1>) ->
  {Hp.V.st.ok(m1, c) == Hp.V.st.ok(m0, c) : Bool}:
  +efl = si.snr.fl(m0, m1, c, Mc.F.static(), h)
  +ep = si.snr.ptrs(m0, m1, c, h)
  +es = Equal.trans(Bool, Hp.V.all.static(Hp.Ptrs(m1, c), m1), Hp.V.all.static(Hp.Ptrs(m0, c), m1), Hp.V.all.static(Hp.Ptrs(m0, c), m0),
    Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.static(z, m1), Hp.Ptrs(m1, c), Hp.Ptrs(m0, c), ep),
    si.snr.all_static(Hp.Ptrs(m0, c), m0, m1, h))
  +et = si.snr.tg(m0, m1, c, h)
  +efv = si.snr.fv(m0, m1, c, h)
  %Equal.sym(Bool, Hp.Fl(m1, c, Mc.F.static()), Hp.Fl(m0, c, Mc.F.static()), efl) :
    {Bool.not(_) || (Hp.V.all.static(Hp.Ptrs(m1, c), m1) && (Bool.not(U32.is_zero(Hp.Tg(m1, c))) || Bool.not(U32.is_zero(Hp.Fv(m1, c))))) == Hp.V.st.ok(m0, c) : Bool}
  %Equal.sym(Bool, Hp.V.all.static(Hp.Ptrs(m1, c), m1), Hp.V.all.static(Hp.Ptrs(m0, c), m0), es) :
    {Bool.not(Hp.Fl(m0, c, Mc.F.static())) || (_ && (Bool.not(U32.is_zero(Hp.Tg(m1, c))) || Bool.not(U32.is_zero(Hp.Fv(m1, c))))) == Hp.V.st.ok(m0, c) : Bool}
  %Equal.sym(U32, Hp.Tg(m1, c), Hp.Tg(m0, c), et) :
    {Bool.not(Hp.Fl(m0, c, Mc.F.static())) || (Hp.V.all.static(Hp.Ptrs(m0, c), m0) && (Bool.not(U32.is_zero(_)) || Bool.not(U32.is_zero(Hp.Fv(m1, c))))) == Hp.V.st.ok(m0, c) : Bool}
  %Equal.sym(U32, Hp.Fv(m1, c), Hp.Fv(m0, c), efv) :
    {Bool.not(Hp.Fl(m0, c, Mc.F.static())) || (Hp.V.all.static(Hp.Ptrs(m0, c), m0) && (Bool.not(U32.is_zero(Hp.Tg(m0, c))) || Bool.not(U32.is_zero(_)))) == Hp.V.st.ok(m0, c) : Bool}
  {==}

def si.snr.aux_chk(+m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +p: U32, +tg: U32, +h: SI.SameNonRef<m0, m1>) ->
  {Hp.V.aux.chk(m1, p, tg) == Hp.V.aux.chk(m0, p, tg) : Bool}:
  %Equal.sym(U32, Hp.Tg(m1, p), Hp.Tg(m0, p), si.snr.tg(m0, m1, p, h)) :
    {Bool.not(U32.is_zero(p)) && U32.is_eq(_, tg) && Bool.not(Hp.Fl(m1, p, Mc.F.build())) && Hp.V.fv.ok(m1, p) && Hp.V.st.ok(m1, p) == Hp.V.aux.chk(m0, p, tg) : Bool}
  %Equal.sym(Bool, Hp.Fl(m1, p, Mc.F.build()), Hp.Fl(m0, p, Mc.F.build()), si.snr.fl(m0, m1, p, Mc.F.build(), h)) :
    {Bool.not(U32.is_zero(p)) && U32.is_eq(Hp.Tg(m0, p), tg) && Bool.not(_) && Hp.V.fv.ok(m1, p) && Hp.V.st.ok(m1, p) == Hp.V.aux.chk(m0, p, tg) : Bool}
  %Equal.sym(Bool, Hp.V.fv.ok(m1, p), Hp.V.fv.ok(m0, p), si.snr.fv_ok(m0, m1, p, h)) :
    {Bool.not(U32.is_zero(p)) && U32.is_eq(Hp.Tg(m0, p), tg) && Bool.not(Hp.Fl(m0, p, Mc.F.build())) && _ && Hp.V.st.ok(m1, p) == Hp.V.aux.chk(m0, p, tg) : Bool}
  %Equal.sym(Bool, Hp.V.st.ok(m1, p), Hp.V.st.ok(m0, p), si.snr.st_ok(m0, m1, p, h)) :
    {Bool.not(U32.is_zero(p)) && U32.is_eq(Hp.Tg(m0, p), tg) && Bool.not(Hp.Fl(m0, p, Mc.F.build())) && Hp.V.fv.ok(m0, p) && _ == Hp.V.aux.chk(m0, p, tg) : Bool}
  {==}

def si.snr.vcells(g: Nat, +m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +c: U32, +h: SI.SameNonRef<m0, m1>) ->
  {Hp.V.cells(g, m1, c) == Hp.V.cells(g, m0, c) : List<&2, U32>}:
  match g:
    case 0n:
      {==}
    case 1n+(+f):
      +em = si.snr.mask(m0, m1, c, h)
      +e2 = si.snr.f2(m0, m1, c, h)
      K.bool.case(U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()),
        {Hp.V.cells(1n+f, m1, c) == Hp.V.cells(1n+f, m0, c) : List<&2, U32>},
        +ht =>
          +em0 = si.snr.mask_ref(m0, c, ht)
          +em1 = Equal.trans(U32, Hp.V.mask(m1, c), Hp.V.mask(m0, c), 0, em, em0)
          %Equal.sym(U32, Hp.V.mask(m1, c), 0, em1) :
            {Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(f, m1, Hp.Fd(2n, m1, c)),
              Hp.V.app(U32.and(_, 2), Hp.V.cells(f, m1, Hp.Fd(3n, m1, c)), []))} == Hp.V.cells(1n+f, m0, c) : List<&2, U32>}
          %Equal.sym(U32, Hp.V.mask(m0, c), 0, em0) :
            {[c] == Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(f, m0, Hp.Fd(2n, m0, c)),
              Hp.V.app(U32.and(_, 2), Hp.V.cells(f, m0, Hp.Fd(3n, m0, c)), []))} : List<&2, U32>}
          {==},
        +hnt =>
          +e3 = si.snr.f3(m0, m1, c, h, hnt)
          +ec2 = Equal.trans(List<&2, U32>, Hp.V.cells(f, m1, Hp.Fd(2n, m1, c)), Hp.V.cells(f, m1, Hp.Fd(2n, m0, c)), Hp.V.cells(f, m0, Hp.Fd(2n, m0, c)),
            Equal.cong(U32, List<&2, U32>, z => Hp.V.cells(f, m1, z), Hp.Fd(2n, m1, c), Hp.Fd(2n, m0, c), e2),
            si.snr.vcells(f, m0, m1, Hp.Fd(2n, m0, c), h))
          +ec3 = Equal.trans(List<&2, U32>, Hp.V.cells(f, m1, Hp.Fd(3n, m1, c)), Hp.V.cells(f, m1, Hp.Fd(3n, m0, c)), Hp.V.cells(f, m0, Hp.Fd(3n, m0, c)),
            Equal.cong(U32, List<&2, U32>, z => Hp.V.cells(f, m1, z), Hp.Fd(3n, m1, c), Hp.Fd(3n, m0, c), e3),
            si.snr.vcells(f, m0, m1, Hp.Fd(3n, m0, c), h))
          %Equal.sym(U32, Hp.V.mask(m1, c), Hp.V.mask(m0, c), em) :
            {Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(f, m1, Hp.Fd(2n, m1, c)),
              Hp.V.app(U32.and(_, 2), Hp.V.cells(f, m1, Hp.Fd(3n, m1, c)), []))} == Hp.V.cells(1n+f, m0, c) : List<&2, U32>}
          %Equal.sym(List<&2, U32>, Hp.V.cells(f, m1, Hp.Fd(2n, m1, c)), Hp.V.cells(f, m0, Hp.Fd(2n, m0, c)), ec2) :
            {Con{c, Hp.V.app(U32.and(Hp.V.mask(m0, c), 1), _,
              Hp.V.app(U32.and(Hp.V.mask(m0, c), 2), Hp.V.cells(f, m1, Hp.Fd(3n, m1, c)), []))} == Hp.V.cells(1n+f, m0, c) : List<&2, U32>}
          %Equal.sym(List<&2, U32>, Hp.V.cells(f, m1, Hp.Fd(3n, m1, c)), Hp.V.cells(f, m0, Hp.Fd(3n, m0, c)), ec3) :
            {Con{c, Hp.V.app(U32.and(Hp.V.mask(m0, c), 1), Hp.V.cells(f, m0, Hp.Fd(2n, m0, c)),
              Hp.V.app(U32.and(Hp.V.mask(m0, c), 2), _, []))} == Hp.V.cells(1n+f, m0, c) : List<&2, U32>}
          {==})

def si.snr.bytes.go(n: Nat, +i: U32, +m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +h: SI.SameNonRef<m0, m1>,
  +hb: {Hp.ImgOK.bytes.go(n, i, m0) == True{} : Bool}) ->
  {Hp.ImgOK.bytes.go(n, i, m1) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      +c = U32.add(Mc.I.cache(), i)
      +h1 = IP.img.bool.and4_1(U32.is_eq(Hp.Fd(0n, m0, c), 1875), U32.is_eq(Hp.Fd(2n, m0, c), 8),
        U32.is_eq(Hp.Fd(3n, m0, c), i), Hp.ImgOK.bytes.go(p, U32.inc(i), m0), hb)
      +h2 = IP.img.bool.and4_2(U32.is_eq(Hp.Fd(0n, m0, c), 1875), U32.is_eq(Hp.Fd(2n, m0, c), 8),
        U32.is_eq(Hp.Fd(3n, m0, c), i), Hp.ImgOK.bytes.go(p, U32.inc(i), m0), hb)
      +h3 = IP.img.bool.and4_3(U32.is_eq(Hp.Fd(0n, m0, c), 1875), U32.is_eq(Hp.Fd(2n, m0, c), 8),
        U32.is_eq(Hp.Fd(3n, m0, c), i), Hp.ImgOK.bytes.go(p, U32.inc(i), m0), hb)
      +hr = IP.img.bool.and4_4(U32.is_eq(Hp.Fd(0n, m0, c), 1875), U32.is_eq(Hp.Fd(2n, m0, c), 8),
        U32.is_eq(Hp.Fd(3n, m0, c), i), Hp.ImgOK.bytes.go(p, U32.inc(i), m0), hb)
      +ef0 = SB.U32.eq(Hp.Fd(0n, m0, c), 1875, h1)
      +hnt : {U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()) == False{} : Bool} =
        (%Equal.sym(U32, Hp.Fd(0n, m0, c), 1875, ef0) : {U32.is_eq(U32.and(_, 63), Mc.T.ref()) == False{} : Bool}; {==})
      +g1 : {U32.is_eq(Hp.Fd(0n, m1, c), 1875) == True{} : Bool} =
        (%Equal.sym(U32, Hp.Fd(0n, m1, c), Hp.Fd(0n, m0, c), si.snr.f0(m0, m1, c, h)) : {U32.is_eq(_, 1875) == True{} : Bool}; h1)
      +g2 : {U32.is_eq(Hp.Fd(2n, m1, c), 8) == True{} : Bool} =
        (%Equal.sym(U32, Hp.Fd(2n, m1, c), Hp.Fd(2n, m0, c), si.snr.f2(m0, m1, c, h)) : {U32.is_eq(_, 8) == True{} : Bool}; h2)
      +g3 : {U32.is_eq(Hp.Fd(3n, m1, c), i) == True{} : Bool} =
        (%Equal.sym(U32, Hp.Fd(3n, m1, c), Hp.Fd(3n, m0, c), si.snr.f3(m0, m1, c, h, hnt)) : {U32.is_eq(_, i) == True{} : Bool}; h3)
      IP.img.bool.and4_i(U32.is_eq(Hp.Fd(0n, m1, c), 1875), U32.is_eq(Hp.Fd(2n, m1, c), 8),
        U32.is_eq(Hp.Fd(3n, m1, c), i), Hp.ImgOK.bytes.go(p, U32.inc(i), m1),
        g1, g2, g3, si.snr.bytes.go(p, U32.inc(i), m0, m1, h, hr))

def si.snr.bytes(n: Nat, +i: U32, +m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +h: SI.SameNonRef<m0, m1>,
  +hb: {Hp.ImgOK.bytes(n, i, m0) == True{} : Bool}) ->
  {Hp.ImgOK.bytes(n, i, m1) == True{} : Bool}:
  %Equal.sym(Bool, Hp.ImgOK.bytes(n, i, m1), Hp.ImgOK.bytes.go(n, i, m1), Hp.ImgOK.bytes.eq(n, i, m1)) : {_ == True{} : Bool}
  si.snr.bytes.go(n, i, m0, m1, h, (%Hp.ImgOK.bytes.eq(n, i, m0) : {_ == True{} : Bool}; hb))

# Direct table equality when m0 and m1 agree on all 4 fields at every table cell 283..307
def si.table.agree(xs: List<&2, Cr.Cir.Cell>, +m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +at: U32,
  +hag: {I.ImgOK.agree.tbl(List.length(&2, Cr.Cir.Cell, xs), at, m0, m1) == True{} : Bool},
  +ht: {Hp.ImgOK.table(xs, m0, at) == True{} : Bool}) ->
  {Hp.ImgOK.table(xs, m1, at) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{Cr.Cir.Cell{_, +a, +b, +d}, +rest}:
      +a1 = IP.img.bool.and4_1(U32.is_eq(Hp.Fd(1n, m1, at), Hp.Fd(1n, m0, at)),
        U32.is_eq(Hp.Fd(2n, m1, at), Hp.Fd(2n, m0, at)), U32.is_eq(Hp.Fd(3n, m1, at), Hp.Fd(3n, m0, at)),
        I.ImgOK.agree.tbl(List.length(&2, Cr.Cir.Cell, rest), U32.inc(at), m0, m1), hag)
      +a2 = IP.img.bool.and4_2(U32.is_eq(Hp.Fd(1n, m1, at), Hp.Fd(1n, m0, at)),
        U32.is_eq(Hp.Fd(2n, m1, at), Hp.Fd(2n, m0, at)), U32.is_eq(Hp.Fd(3n, m1, at), Hp.Fd(3n, m0, at)),
        I.ImgOK.agree.tbl(List.length(&2, Cr.Cir.Cell, rest), U32.inc(at), m0, m1), hag)
      +a3 = IP.img.bool.and4_3(U32.is_eq(Hp.Fd(1n, m1, at), Hp.Fd(1n, m0, at)),
        U32.is_eq(Hp.Fd(2n, m1, at), Hp.Fd(2n, m0, at)), U32.is_eq(Hp.Fd(3n, m1, at), Hp.Fd(3n, m0, at)),
        I.ImgOK.agree.tbl(List.length(&2, Cr.Cir.Cell, rest), U32.inc(at), m0, m1), hag)
      +ar = IP.img.bool.and4_4(U32.is_eq(Hp.Fd(1n, m1, at), Hp.Fd(1n, m0, at)),
        U32.is_eq(Hp.Fd(2n, m1, at), Hp.Fd(2n, m0, at)), U32.is_eq(Hp.Fd(3n, m1, at), Hp.Fd(3n, m0, at)),
        I.ImgOK.agree.tbl(List.length(&2, Cr.Cir.Cell, rest), U32.inc(at), m0, m1), hag)
      +h1 = IP.img.bool.and4_1(U32.is_eq(Hp.Fd(1n, m0, at), a), U32.is_eq(Hp.Fd(2n, m0, at), b),
        U32.is_eq(Hp.Fd(3n, m0, at), d), Hp.ImgOK.table(rest, m0, U32.inc(at)), ht)
      +h2 = IP.img.bool.and4_2(U32.is_eq(Hp.Fd(1n, m0, at), a), U32.is_eq(Hp.Fd(2n, m0, at), b),
        U32.is_eq(Hp.Fd(3n, m0, at), d), Hp.ImgOK.table(rest, m0, U32.inc(at)), ht)
      +h3 = IP.img.bool.and4_3(U32.is_eq(Hp.Fd(1n, m0, at), a), U32.is_eq(Hp.Fd(2n, m0, at), b),
        U32.is_eq(Hp.Fd(3n, m0, at), d), Hp.ImgOK.table(rest, m0, U32.inc(at)), ht)
      +hr = IP.img.bool.and4_4(U32.is_eq(Hp.Fd(1n, m0, at), a), U32.is_eq(Hp.Fd(2n, m0, at), b),
        U32.is_eq(Hp.Fd(3n, m0, at), d), Hp.ImgOK.table(rest, m0, U32.inc(at)), ht)
      +g1 : {U32.is_eq(Hp.Fd(1n, m1, at), a) == True{} : Bool} =
        (%Equal.sym(U32, Hp.Fd(1n, m1, at), Hp.Fd(1n, m0, at), SB.U32.eq(Hp.Fd(1n, m1, at), Hp.Fd(1n, m0, at), a1)) :
          {U32.is_eq(_, a) == True{} : Bool}; h1)
      +g2 : {U32.is_eq(Hp.Fd(2n, m1, at), b) == True{} : Bool} =
        (%Equal.sym(U32, Hp.Fd(2n, m1, at), Hp.Fd(2n, m0, at), SB.U32.eq(Hp.Fd(2n, m1, at), Hp.Fd(2n, m0, at), a2)) :
          {U32.is_eq(_, b) == True{} : Bool}; h2)
      +g3 : {U32.is_eq(Hp.Fd(3n, m1, at), d) == True{} : Bool} =
        (%Equal.sym(U32, Hp.Fd(3n, m1, at), Hp.Fd(3n, m0, at), SB.U32.eq(Hp.Fd(3n, m1, at), Hp.Fd(3n, m0, at), a3)) :
          {U32.is_eq(_, d) == True{} : Bool}; h3)
      IP.img.bool.and4_i(U32.is_eq(Hp.Fd(1n, m1, at), a), U32.is_eq(Hp.Fd(2n, m1, at), b),
        U32.is_eq(Hp.Fd(3n, m1, at), d), Hp.ImgOK.table(rest, m1, U32.inc(at)),
        g1, g2, g3, si.table.agree(rest, m0, m1, U32.inc(at), ar, hr))

def si.crel.snr(+x: Hp.Cx, +meta: Mc.Img.Trie, +m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +hr: SI.CellRel<x, meta, m0, m1>) ->
  SI.SameNonRef<m0, m1>:
  SI.SameNonRef.img{x, meta, hr}

def si.crel.ref(+x: Hp.Cx, +meta: Mc.Img.Trie, +m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +c: U32,
  +hr: SI.CellRel<x, meta, m0, m1>,
  +ht: {U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()) == True{} : Bool},
  +hle: {U32.is_le(c, Hp.Cx.im(x)) == True{} : Bool},
  +k: List<&2, Word(8n)>,
  +hat: {Hp.V.img.at(Hp.Cx.img(x), c) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>}) ->
  {SS.V.ref.meta(meta, Hp.Fd(3n, m1, c), k) == True{} : Bool}:
  +g0 = Cr.Cir.Cells.get(m0, c)
  +g1 = Cr.Cir.Cells.get(m1, c)
  +mt = Hp.V.img.at(Hp.Cx.img(x), c)
  +rf = si.atc.ref(x, meta, c, g0, g1, si.crel.at(x, meta, m0, m1, c, hr))
  +r1 : {SI.cell.refok(meta, g0, g1, mt) == True{} : Bool} =
    (%hle : {Bool.or(Bool.not(_), SI.cell.refok(meta, g0, g1, mt)) == True{} : Bool}; rf)
  +r2 : {SI.mb.refmeta(meta, Hp.Fd(3n, m1, c), mt) == True{} : Bool} =
    (%ht : {Bool.or(Bool.not(_), SI.mb.refmeta(meta, Hp.Fd(3n, m1, c), mt)) == True{} : Bool}; r1)
  %hat : {SI.mb.refmeta(meta, Hp.Fd(3n, m1, c), _) == True{} : Bool}
  r2

def si.crel.own(+x: Hp.Cx, +meta: Mc.Img.Trie, +m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +c: U32,
  +hr: SI.CellRel<x, meta, m0, m1>,
  +hgt: {U32.is_lt(Hp.Cx.im(x), c) == True{} : Bool}) ->
  {Cr.Cir.Cells.get(m1, c) == Cr.Cir.Cells.get(m0, c) : Cr.Cir.Cell}:
  +g0 = Cr.Cir.Cells.get(m0, c)
  +g1 = Cr.Cir.Cells.get(m1, c)
  %hgt : {Bool.pick(Cr.Cir.Cell, _, g1, g0) == g0 : Cr.Cir.Cell}
  si.atc.own(x, meta, c, g0, g1, si.crel.at(x, meta, m0, m1, c, hr))

# Helper: extract t == u from Some{t} == Some{u} and Ref{k1} == Ref{k2}
def si.some.inj(-A: Data, -a: A, -b: A, +e: {Some{a} == Some{b} : Maybe<&2, A>}) -> {a == b : A}:
  %e : {a == Maybe.default(&2, A, _, a) : A}
  {==}

def si.some.ne(-A: Data, +a: A, +e: {None{} == Some{a} : Maybe<&2, A>}) -> Empty:
  K.bool.ff(Empty, Equal.cong(Maybe<&2, A>, Bool, m => Maybe.is_some(&2, A, m), None{}, Some{a}, e))

def si.ref.name(t: Bk.Term, d: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match t:
    case Bk.Term.Ref{k}:
      k
    case _:
      d

def si.is_ref(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Ref{_}:
      True{}
    case _:
      False{}

def si.ref.inj(+k1: List<&2, Word(8n)>, +k2: List<&2, Word(8n)>, +e: {Bk.Term.Ref{k1} == Bk.Term.Ref{k2} : Bk.Term}) ->
  {k1 == k2 : List<&2, Word(8n)>}:
  Equal.cong(Bk.Term, List<&2, Word(8n)>, t => si.ref.name(t, k1), Bk.Term.Ref{k1}, Bk.Term.Ref{k2}, e)

# V.keep unpacking: if V.keep(z, r, ...) == Some{t}, then z == False, r == Some{t}, and chk == True
def si.vkeep_vm.inv(z: Bool, r: Maybe<&2, Bk.Term>, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.keep(z, r, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}, -G: Type,
  k: @+hz:{z == False{} : Bool} -> @+hr:{r == Some{t} : Maybe<&2, Bk.Term>} -> @+hc:{Hp.V.chk(x, m, c, d, t) == True{} : Bool} -> G) -> G:
  match z r:
    case False{} Some{+u}:
      K.bool.case(Hp.V.chk(x, m, c, d, u), G,
        +hc =>
          +es = {(%hc : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{u}, None{}) == Some{t} : Maybe<&2, Bk.Term>}; h) : {Some{u} == Some{t} : Maybe<&2, Bk.Term>}}
          +eu = si.some.inj(Bk.Term, u, t, es)
          k({==}, Equal.cong(Bk.Term, Maybe<&2, Bk.Term>, w => Some{w}, u, t, eu),
            (%eu : {Hp.V.chk(x, m, c, d, _) == True{} : Bool}; hc)),
        +hnc =>
          Empty.absurd(G, si.some.ne(Bk.Term, t,
            (%hnc : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{u}, None{}) == Some{t} : Maybe<&2, Bk.Term>}; h))))
    case True{} _:
      Empty.absurd(G, si.some.ne(Bk.Term, t, h))
    case False{} None{}:
      Empty.absurd(G, si.some.ne(Bk.Term, t, h))

def si.vkeep_cg.intro(+z: Bool, -r: Maybe<&2, Bk.Term>, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hz: {z == False{} : Bool}, +hr: {r == Some{t} : Maybe<&2, Bk.Term>}, +hc: {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool}) ->
  {SS.V.keep(z, r, x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}:
  %Equal.sym(Bool, z, False{}, hz) : {SS.V.keep(_, r, x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
  %Equal.sym(Maybe<&2, Bk.Term>, r, Some{t}, hr) : {SS.V.keep(False{}, _, x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
  %Equal.sym(Bool, SS.V.chk(x, meta, m, c, d, t), True{}, hc) :
    {Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
  {==}

def si.vchk.lift_nonref(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: SI.SameNonRef<m0, m1>,
  +hlf: {SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m1, c)), Hp.Fd(2n, m1, c), Hp.Fd(3n, m1, c), d, t) == True{} : Bool},
  +hc0: {Hp.V.chk(x, m0, c, d, t) == True{} : Bool}
) -> {SS.V.chk(x, meta, m1, c, d, t) == True{} : Bool}:
  +p1 = Bool.not(Hp.Fl(m0, c, Mc.F.build()))
  +p2 = Hp.V.beq(Hp.Fl(m0, c, Mc.F.data()), El.Term.is_data(t))
  +p3 = Bool.not(Hp.Fl(m0, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})
  +p4 = Bool.not(U32.is_eq(Hp.Tg(m0, c), Mc.T.con())) || Hp.Fl(m0, c, Mc.F.value())
  +p5 = Hp.V.q.ok(Hp.Qn(m0, c), t)
  +p6 = Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m0, c)), Hp.Fd(2n, m0, c), Hp.Fd(3n, m0, c), d, t)
  +p7 = Hp.V.fv.ok(m0, c)
  +p8 = Hp.V.st.ok(m0, c)
  +c7 = K.bool.and_l(p1 && p2 && p3 && p4 && p5 && p6 && p7, p8, hc0)
  +h8 = K.bool.and_r(p1 && p2 && p3 && p4 && p5 && p6 && p7, p8, hc0)
  +c6 = K.bool.and_l(p1 && p2 && p3 && p4 && p5 && p6, p7, c7)
  +h7 = K.bool.and_r(p1 && p2 && p3 && p4 && p5 && p6, p7, c7)
  +c5 = K.bool.and_l(p1 && p2 && p3 && p4 && p5, p6, c6)
  +c4 = K.bool.and_l(p1 && p2 && p3 && p4, p5, c5)
  +h5 = K.bool.and_r(p1 && p2 && p3 && p4, p5, c5)
  +c3 = K.bool.and_l(p1 && p2 && p3, p4, c4)
  +h4 = K.bool.and_r(p1 && p2 && p3, p4, c4)
  +c2 = K.bool.and_l(p1 && p2, p3, c3)
  +h3 = K.bool.and_r(p1 && p2, p3, c3)
  +h1 = K.bool.and_l(p1, p2, c2)
  +h2 = K.bool.and_r(p1, p2, c2)
  +g1 : {Bool.not(Hp.Fl(m1, c, Mc.F.build())) == True{} : Bool} =
    (%Equal.sym(Bool, Hp.Fl(m1, c, Mc.F.build()), Hp.Fl(m0, c, Mc.F.build()), si.snr.fl(m0, m1, c, Mc.F.build(), h)) : {Bool.not(_) == True{} : Bool}; h1)
  +g2 : {Hp.V.beq(Hp.Fl(m1, c, Mc.F.data()), El.Term.is_data(t)) == True{} : Bool} =
    (%Equal.sym(Bool, Hp.Fl(m1, c, Mc.F.data()), Hp.Fl(m0, c, Mc.F.data()), si.snr.fl(m0, m1, c, Mc.F.data(), h)) : {Hp.V.beq(_, El.Term.is_data(t)) == True{} : Bool}; h2)
  +g3 : {Bool.not(Hp.Fl(m1, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{}) == True{} : Bool} =
    (%Equal.sym(Bool, Hp.Fl(m1, c, Mc.F.value()), Hp.Fl(m0, c, Mc.F.value()), si.snr.fl(m0, m1, c, Mc.F.value(), h)) : {Bool.not(_) || El.Eval.vals(Hp.Cx.ds(x), t, False{}) == True{} : Bool}; h3)
  +g4 : {Bool.not(U32.is_eq(Hp.Tg(m1, c), Mc.T.con())) || Hp.Fl(m1, c, Mc.F.value()) == True{} : Bool} =
    (%Equal.sym(U32, Hp.Tg(m1, c), Hp.Tg(m0, c), si.snr.tg(m0, m1, c, h)) : {Bool.not(U32.is_eq(_, Mc.T.con())) || Hp.Fl(m1, c, Mc.F.value()) == True{} : Bool}
     %Equal.sym(Bool, Hp.Fl(m1, c, Mc.F.value()), Hp.Fl(m0, c, Mc.F.value()), si.snr.fl(m0, m1, c, Mc.F.value(), h)) : {Bool.not(U32.is_eq(Hp.Tg(m0, c), Mc.T.con())) || _ == True{} : Bool}; h4)
  +g5 : {Hp.V.q.ok(Hp.Qn(m1, c), t) == True{} : Bool} =
    (%Equal.sym(U32, Hp.Qn(m1, c), Hp.Qn(m0, c), si.snr.qn(m0, m1, c, h)) : {Hp.V.q.ok(_, t) == True{} : Bool}; h5)
  +g7 : {Hp.V.fv.ok(m1, c) == True{} : Bool} =
    (%Equal.sym(Bool, Hp.V.fv.ok(m1, c), Hp.V.fv.ok(m0, c), si.snr.fv_ok(m0, m1, c, h)) : {_ == True{} : Bool}; h7)
  +g8 : {Hp.V.st.ok(m1, c) == True{} : Bool} =
    (%Equal.sym(Bool, Hp.V.st.ok(m1, c), Hp.V.st.ok(m0, c), si.snr.st_ok(m0, m1, c, h)) : {_ == True{} : Bool}; h8)
  +q12 = K.bool.and_i(Bool.not(Hp.Fl(m1, c, Mc.F.build())), Hp.V.beq(Hp.Fl(m1, c, Mc.F.data()), El.Term.is_data(t)), g1, g2)
  +q123 = K.bool.and_i(Bool.not(Hp.Fl(m1, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m1, c, Mc.F.data()), El.Term.is_data(t)),
    Bool.not(Hp.Fl(m1, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{}), q12, g3)
  +q1234 = K.bool.and_i(Bool.not(Hp.Fl(m1, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m1, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m1, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})),
    Bool.not(U32.is_eq(Hp.Tg(m1, c), Mc.T.con())) || Hp.Fl(m1, c, Mc.F.value()), q123, g4)
  +q12345 = K.bool.and_i(Bool.not(Hp.Fl(m1, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m1, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m1, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m1, c), Mc.T.con())) || Hp.Fl(m1, c, Mc.F.value())),
    Hp.V.q.ok(Hp.Qn(m1, c), t), q1234, g5)
  +q123456 = K.bool.and_i(Bool.not(Hp.Fl(m1, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m1, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m1, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m1, c), Mc.T.con())) || Hp.Fl(m1, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m1, c), t),
    SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m1, c)), Hp.Fd(2n, m1, c), Hp.Fd(3n, m1, c), d, t), q12345, hlf)
  +q1234567 = K.bool.and_i(Bool.not(Hp.Fl(m1, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m1, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m1, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m1, c), Mc.T.con())) || Hp.Fl(m1, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m1, c), t) &&
    SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m1, c)), Hp.Fd(2n, m1, c), Hp.Fd(3n, m1, c), d, t),
    Hp.V.fv.ok(m1, c), q123456, g7)
  K.bool.and_i(Bool.not(Hp.Fl(m1, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m1, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m1, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m1, c), Mc.T.con())) || Hp.Fl(m1, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m1, c), t) &&
    SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m1, c)), Hp.Fd(2n, m1, c), Hp.Fd(3n, m1, c), d, t) && Hp.V.fv.ok(m1, c),
    Hp.V.st.ok(m1, c), q1234567, g8)

def si.vchk.leaf_of_chk(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hc: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) ->
  {Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t) == True{} : Bool}:
  +p1 = Bool.not(Hp.Fl(m, c, Mc.F.build()))
  +p2 = Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t))
  +p3 = Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})
  +p4 = Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())
  +p5 = Hp.V.q.ok(Hp.Qn(m, c), t)
  +p6 = Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t)
  +p7 = Hp.V.fv.ok(m, c)
  +p8 = Hp.V.st.ok(m, c)
  +c7 = K.bool.and_l(p1 && p2 && p3 && p4 && p5 && p6 && p7, p8, hc)
  +c6 = K.bool.and_l(p1 && p2 && p3 && p4 && p5 && p6, p7, c7)
  K.bool.and_r(p1 && p2 && p3 && p4 && p5, p6, c6)

def si.vleaf.lift_nonref(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +c: U32, +d: Nat, t: Bk.Term,
  +h: SI.SameNonRef<m0, m1>,
  hnr: @+k:List<&2, Word(8n)> -> {t == Bk.Term.Ref{k} : Bk.Term} -> Empty,
  +hl0: {Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m0, c)), Hp.Fd(2n, m0, c), Hp.Fd(3n, m0, c), d, t) == True{} : Bool}
) -> {SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m1, c)), Hp.Fd(2n, m1, c), Hp.Fd(3n, m1, c), d, t) == True{} : Bool}:
  match t:
    case Bk.Term.Var{+i}:
      %Equal.sym(U32, Hp.Fv(m1, c), Hp.Fv(m0, c), si.snr.fv(m0, m1, c, h)) :
        {Bool.pick(Bool, U32.is_zero(_), Nat.is_eq(i, d), Nat.is_eq(i, U32.to_nat(Hp.Fd(2n, m1, c)))) == True{} : Bool}
      %Equal.sym(U32, Hp.Fd(2n, m1, c), Hp.Fd(2n, m0, c), si.snr.f2(m0, m1, c, h)) :
        {Bool.pick(Bool, U32.is_zero(Hp.Fv(m0, c)), Nat.is_eq(i, d), Nat.is_eq(i, U32.to_nat(_))) == True{} : Bool}
      hl0
    case Bk.Term.Ref{+k}:
      Empty.absurd({SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m1, c)), Hp.Fd(2n, m1, c), Hp.Fd(3n, m1, c), d, Bk.Term.Ref{k}) == True{} : Bool},
        hnr(k, {==}))
    case Bk.Term.Lab{+k}:
      %Equal.sym(U32, Hp.Fd(2n, m1, c), Hp.Fd(2n, m0, c), si.snr.f2(m0, m1, c, h)) :
        {U32.is_eq(_, Mc.Img.id(Hp.Cx.ks(x), k, 0)) == True{} : Bool}
      hl0
    case Bk.Term.Mat{+k, _, _}:
      %Equal.sym(U32, Hp.Fd(2n, m1, c), Hp.Fd(2n, m0, c), si.snr.f2(m0, m1, c, h)) :
        {U32.is_eq(_, Mc.Img.id(Hp.Cx.ks(x), k, 0)) == True{} : Bool}
      hl0
    case Bk.Term.Ann{_, _}: {==}
    case Bk.Term.Let{_, _, _}: {==}
    case Bk.Term.Typ{_}: {==}
    case Bk.Term.Min{_, _}: {==}
    case Bk.Term.All{_, _, _}: {==}
    case Bk.Term.Lam{_, _}: {==}
    case Bk.Term.App{_, _, _}: {==}
    case Bk.Term.Sig{_, _, _}: {==}
    case Bk.Term.Tup{_, _, _}: {==}
    case Bk.Term.Prj{_}: {==}
    case Bk.Term.Enu{_}: {==}
    case Bk.Term.Efq{}: {==}
    case Bk.Term.Eql{_, _, _}: {==}
    case Bk.Term.Rfl{}: {==}
    case Bk.Term.Rwt{_, _, _}: {==}

# Helpers for tag == 1 / tag != 1
def si.tg_ne1(+tg: U32, +hne: {Nat.is_eq(U32.to_nat(tg), 1n) == False{} : Bool}) ->
  {U32.is_eq(tg, 1) == False{} : Bool}:
  K.bool.case(U32.is_eq(tg, 1), {U32.is_eq(tg, 1) == False{} : Bool},
    +ht =>
      +e1 = Equal.cong(U32, Nat, U32.to_nat, tg, 1, SB.U32.eq(tg, 1, ht))
      K.bool.tf({U32.is_eq(tg, 1) == False{} : Bool}, (%e1 : {Nat.is_eq(_, 1n) == False{} : Bool}; hne)),
    +hf => hf)

def si.tg_eq1(+tg: U32, +he: {U32.to_nat(tg) == 1n : Nat}) -> {U32.is_eq(tg, 1) == True{} : Bool}:
  IP.img.u32.eq_of(tg, 1, IP.img.u32.to_nat_inj(tg, 1, he))

def si.not_ref_of_vtm(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hv: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hnt: {U32.is_eq(Hp.Tg(m, c), 1) == False{} : Bool},
  +k: List<&2, Word(8n)>, +er: {t == Bk.Term.Ref{k} : Bk.Term}) -> Empty:
  +tg = Hp.Tg(m, c)
  +etg = Hp.view.tag(g, x, m, c, d, t, hv)
  +e1 = Equal.trans(U32, Bool.pick(U32, U32.is_le(19, tg) && U32.is_le(tg, 22), 10, tg), Hp.V.tag(t), 1,
    etg, Equal.cong(Bk.Term, U32, Hp.V.tag, t, Bk.Term.Ref{k}, er))
  K.bool.case(U32.is_le(19, tg) && U32.is_le(tg, 22), Empty,
    +hc =>
      +e10 : {10 == 1 : U32} = (%hc : {Bool.pick(U32, _, 10, tg) == 1 : U32}; e1)
      K.bool.ff(Empty, Equal.cong(U32, Bool, z => U32.is_eq(z, 1), 10, 1, e10)),
    +hnc =>
      +et : {tg == 1 : U32} = (%hnc : {Bool.pick(U32, _, 10, tg) == 1 : U32}; e1)
      K.bool.tf(Empty, (%et : {U32.is_eq(_, 1) == False{} : Bool}; hnt)))

# Lift helpers for Hp.V.mk1, Hp.V.mk2, Hp.V.bind, Hp.V.aux
def si.vmk1.lift(-f: Bk.Term -> Bk.Term, r0: Maybe<&2, Bk.Term>, +r1: Maybe<&2, Bk.Term>, +t: Bk.Term,
  +h0: {Hp.V.mk1(f, r0) == Some{t} : Maybe<&2, Bk.Term>},
  l: @+a:Bk.Term -> {r0 == Some{a} : Maybe<&2, Bk.Term>} -> {r1 == Some{a} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.mk1(f, r1) == Some{t} : Maybe<&2, Bk.Term>}:
  match r0:
    case None{}:
      Empty.absurd({Hp.V.mk1(f, r1) == Some{t} : Maybe<&2, Bk.Term>}, si.some.ne(Bk.Term, t, h0))
    case Some{+a}:
      %Equal.sym(Maybe<&2, Bk.Term>, r1, Some{a}, l(a, {==})) : {Hp.V.mk1(f, _) == Some{t} : Maybe<&2, Bk.Term>}
      h0

def si.vmk2.lift(-f: Bk.Term -> Bk.Term -> Bk.Term, a0: Maybe<&2, Bk.Term>, b0: Maybe<&2, Bk.Term>,
  +a1: Maybe<&2, Bk.Term>, +b1: Maybe<&2, Bk.Term>, +t: Bk.Term,
  +h0: {Hp.V.mk2(f, a0, b0) == Some{t} : Maybe<&2, Bk.Term>},
  la: @+x:Bk.Term -> {a0 == Some{x} : Maybe<&2, Bk.Term>} -> {a1 == Some{x} : Maybe<&2, Bk.Term>},
  lb: @+y:Bk.Term -> {b0 == Some{y} : Maybe<&2, Bk.Term>} -> {b1 == Some{y} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.mk2(f, a1, b1) == Some{t} : Maybe<&2, Bk.Term>}:
  match a0 b0:
    case Some{+x} Some{+y}:
      %Equal.sym(Maybe<&2, Bk.Term>, a1, Some{x}, la(x, {==})) : {Hp.V.mk2(f, _, b1) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(Maybe<&2, Bk.Term>, b1, Some{y}, lb(y, {==})) : {Hp.V.mk2(f, Some{x}, _) == Some{t} : Maybe<&2, Bk.Term>}
      h0
    case None{} _:
      Empty.absurd({Hp.V.mk2(f, a1, b1) == Some{t} : Maybe<&2, Bk.Term>}, si.some.ne(Bk.Term, t, h0))
    case Some{_} None{}:
      Empty.absurd({Hp.V.mk2(f, a1, b1) == Some{t} : Maybe<&2, Bk.Term>}, si.some.ne(Bk.Term, t, h0))

def si.vbind.lift(a0: Maybe<&2, Bk.Term>, +a1: Maybe<&2, Bk.Term>,
  -f0: Bk.Term -> Maybe<&2, Bk.Term>, -f1: Bk.Term -> Maybe<&2, Bk.Term>, +t: Bk.Term,
  +h0: {Hp.V.bind(a0, f0) == Some{t} : Maybe<&2, Bk.Term>},
  la: @+x:Bk.Term -> {a0 == Some{x} : Maybe<&2, Bk.Term>} -> {a1 == Some{x} : Maybe<&2, Bk.Term>},
  lf: @+x:Bk.Term -> {f0(x) == Some{t} : Maybe<&2, Bk.Term>} -> {f1(x) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.bind(a1, f1) == Some{t} : Maybe<&2, Bk.Term>}:
  match a0:
    case None{}:
      Empty.absurd({Hp.V.bind(a1, f1) == Some{t} : Maybe<&2, Bk.Term>}, si.some.ne(Bk.Term, t, h0))
    case Some{+x}:
      %Equal.sym(Maybe<&2, Bk.Term>, a1, Some{x}, la(x, {==})) : {Hp.V.bind(_, f1) == Some{t} : Maybe<&2, Bk.Term>}
      lf(x, h0)

def si.vaux.lift(
  +m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +p: U32, +tg: U32,
  r10: Maybe<&2, Bk.Term>, r20: Maybe<&2, Bk.Term>,
  +r11: Maybe<&2, Bk.Term>, +r21: Maybe<&2, Bk.Term>,
  -k: Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>, +t: Bk.Term,
  +hsnr: SI.SameNonRef<m0, m1>,
  +htg_nr: {U32.is_eq(tg, Mc.T.ref()) == False{} : Bool},
  +h0: {Hp.V.aux(m0, p, tg, r10, r20, k) == Some{t} : Maybe<&2, Bk.Term>},
  l1: @+a:Bk.Term -> {r10 == Some{a} : Maybe<&2, Bk.Term>} -> {r11 == Some{a} : Maybe<&2, Bk.Term>},
  l2: @+hp_nr:{U32.is_eq(Hp.Tg(m0, p), Mc.T.ref()) == False{} : Bool} ->
    @+b:Bk.Term -> {r20 == Some{b} : Maybe<&2, Bk.Term>} -> {r21 == Some{b} : Maybe<&2, Bk.Term>}
) -> {Hp.V.aux(m1, p, tg, r11, r21, k) == Some{t} : Maybe<&2, Bk.Term>}:
  match r10 r20:
    case Some{+a} Some{+b}:
      K.bool.case(Hp.V.aux.chk(m0, p, tg),
        {Hp.V.aux(m1, p, tg, r11, r21, k) == Some{t} : Maybe<&2, Bk.Term>},
        +hc =>
          +htg_eq = IP.img.bool.and5_2(Bool.not(U32.is_zero(p)), U32.is_eq(Hp.Tg(m0, p), tg),
            Bool.not(Hp.Fl(m0, p, Mc.F.build())), Hp.V.fv.ok(m0, p), Hp.V.st.ok(m0, p), hc)
          +ep_tg = SB.U32.eq(Hp.Tg(m0, p), tg, htg_eq)
          +hp_nr : {U32.is_eq(Hp.Tg(m0, p), Mc.T.ref()) == False{} : Bool} =
            (%Equal.sym(U32, Hp.Tg(m0, p), tg, ep_tg) : {U32.is_eq(_, Mc.T.ref()) == False{} : Bool}; htg_nr)
          %Equal.sym(Maybe<&2, Bk.Term>, r11, Some{a}, l1(a, {==})) :
            {Hp.V.aux(m1, p, tg, _, r21, k) == Some{t} : Maybe<&2, Bk.Term>}
          %Equal.sym(Maybe<&2, Bk.Term>, r21, Some{b}, l2(hp_nr, b, {==})) :
            {Hp.V.aux(m1, p, tg, Some{a}, _, k) == Some{t} : Maybe<&2, Bk.Term>}
          %Equal.sym(Bool, Hp.V.aux.chk(m1, p, tg), Hp.V.aux.chk(m0, p, tg), si.snr.aux_chk(m0, m1, p, tg, hsnr)) :
            {Bool.pick(Maybe<&2, Bk.Term>, _, k(a, b), None{}) == Some{t} : Maybe<&2, Bk.Term>}
          %Equal.sym(Bool, Hp.V.aux.chk(m0, p, tg), True{}, hc) :
            {Bool.pick(Maybe<&2, Bk.Term>, _, k(a, b), None{}) == Some{t} : Maybe<&2, Bk.Term>}
          (%hc : {Bool.pick(Maybe<&2, Bk.Term>, _, k(a, b), None{}) == Some{t} : Maybe<&2, Bk.Term>}; h0),
        +hnc =>
          Empty.absurd({Hp.V.aux(m1, p, tg, r11, r21, k) == Some{t} : Maybe<&2, Bk.Term>},
            si.some.ne(Bk.Term, t, (%hnc : {Bool.pick(Maybe<&2, Bk.Term>, _, k(a, b), None{}) == Some{t} : Maybe<&2, Bk.Term>}; h0))))
    case None{} _:
      Empty.absurd({Hp.V.aux(m1, p, tg, r11, r21, k) == Some{t} : Maybe<&2, Bk.Term>}, si.some.ne(Bk.Term, t, h0))
    case Some{_} None{}:
      Empty.absurd({Hp.V.aux(m1, p, tg, r11, r21, k) == Some{t} : Maybe<&2, Bk.Term>}, si.some.ne(Bk.Term, t, h0))

# Lift Hp.V.build when tag != 1n (produces the exact same term in m1 as in m0)
def si.vbuild.lift_nonref(
  tag: Nat, +x: Hp.Cx, +m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +c: U32, +d: Nat, +q: Bk.Quan,
  r20: Nat -> Maybe<&2, Bk.Term>, r30: Nat -> Maybe<&2, Bk.Term>,
  r3p0: U32 -> Nat -> Nat -> (Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>,
  r21: Nat -> Maybe<&2, Bk.Term>, r31: Nat -> Maybe<&2, Bk.Term>,
  r3p1: U32 -> Nat -> Nat -> (Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>,
  +t: Bk.Term, +hsnr: SI.SameNonRef<m0, m1>,
  +hnt: {U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()) == False{} : Bool},
  +hne1: {Nat.is_eq(tag, 1n) == False{} : Bool},
  +hb0: {Hp.V.build(tag, x, m0, c, d, q, r20, r30, r3p0) == Some{t} : Maybe<&2, Bk.Term>},
  l2: @+e:Nat -> @+u:Bk.Term -> {r20(e) == Some{u} : Maybe<&2, Bk.Term>} -> {r21(e) == Some{u} : Maybe<&2, Bk.Term>},
  l3: @+hnt0:{U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()) == False{} : Bool} ->
    @+e:Nat -> @+u:Bk.Term -> {r30(e) == Some{u} : Maybe<&2, Bk.Term>} -> {r31(e) == Some{u} : Maybe<&2, Bk.Term>},
  l3p: @+hnt0:{U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()) == False{} : Bool} ->
    @+tg:U32 -> @+htg:{U32.is_eq(tg, Mc.T.ref()) == False{} : Bool} ->
    @+d1:Nat -> @+d2:Nat -> @-k:(Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> @+u:Bk.Term ->
    {r3p0(tg, d1, d2, k) == Some{u} : Maybe<&2, Bk.Term>} -> {r3p1(tg, d1, d2, k) == Some{u} : Maybe<&2, Bk.Term>}
) -> {Hp.V.build(tag, x, m1, c, d, q, r21, r31, r3p1) == Some{t} : Maybe<&2, Bk.Term>}:
  match tag:
    case 0n:
      %Equal.sym(U32, Hp.Fv(m1, c), Hp.Fv(m0, c), si.snr.fv(m0, m1, c, hsnr)) :
        {Some{Bk.Term.Var{Bool.pick(Nat, U32.is_zero(_), d, U32.to_nat(Hp.Fd(2n, m1, c)))}} == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(2n, m1, c), Hp.Fd(2n, m0, c), si.snr.f2(m0, m1, c, hsnr)) :
        {Some{Bk.Term.Var{Bool.pick(Nat, U32.is_zero(Hp.Fv(m0, c)), d, U32.to_nat(_))}} == Some{t} : Maybe<&2, Bk.Term>}
      hb0
    case 1n:
      K.bool.tf({Hp.V.build(1n, x, m1, c, d, q, r21, r31, r3p1) == Some{t} : Maybe<&2, Bk.Term>}, hne1)
    case 2n:
      si.vmk2.lift(a => b => Bk.Term.Ann{a, b}, r20(d), r30(d), r21(d), r31(d), t, hb0, l2(d), l3(hnt, d))
    case 3n:
      si.vmk2.lift(a => b => Bk.Term.Let{q, a, b}, r20(d), r30(1n+d), r21(d), r31(1n+d), t, hb0, l2(d), l3(hnt, 1n+d))
    case 4n:
      si.vmk1.lift(a => Bk.Term.Typ{a}, r20(d), r21(d), t, hb0, l2(d))
    case 5n:
      si.vmk2.lift(a => b => Bk.Term.Min{a, b}, r20(d), r30(d), r21(d), r31(d), t, hb0, l2(d), l3(hnt, d))
    case 6n:
      si.vmk2.lift(a => b => Bk.Term.All{q, a, b}, r20(d), r30(1n+d), r21(d), r31(1n+d), t, hb0, l2(d), l3(hnt, 1n+d))
    case 7n:
      si.vmk1.lift(a => Bk.Term.Lam{q, a}, r20(1n+d), r21(1n+d), t, hb0, l2(1n+d))
    case 8n:
      si.vmk2.lift(a => b => Bk.Term.App{q, a, b}, r20(d), r30(d), r21(d), r31(d), t, hb0, l2(d), l3(hnt, d))
    case 9n:
      si.vmk2.lift(a => b => Bk.Term.Sig{q, a, b}, r20(d), r30(1n+d), r21(d), r31(1n+d), t, hb0, l2(d), l3(hnt, 1n+d))
    case 10n:
      si.vmk2.lift(a => b => Bk.Term.Tup{q, a, b}, r20(d), r30(d), r21(d), r31(d), t, hb0, l2(d), l3(hnt, d))
    case 11n:
      si.vmk1.lift(a => Bk.Term.Prj{a}, r20(d), r21(d), t, hb0, l2(d))
    case 12n:
      hb0
    case 13n:
      %Equal.sym(U32, Hp.Fd(2n, m1, c), Hp.Fd(2n, m0, c), si.snr.f2(m0, m1, c, hsnr)) :
        {Hp.V.lab(Hp.V.name(Hp.Cx.ks(x), _)) == Some{t} : Maybe<&2, Bk.Term>}
      hb0
    case 14n:
      %Equal.sym(U32, Hp.Fd(2n, m1, c), Hp.Fd(2n, m0, c), si.snr.f2(m0, m1, c, hsnr)) :
        {r3p1(Mc.T.pair(), d, d, h => ml => Hp.V.mat(Hp.V.name(Hp.Cx.ks(x), _), Some{h}, Some{ml})) == Some{t} : Maybe<&2, Bk.Term>}
      l3p(hnt, Mc.T.pair(), {==}, d, d, h => ml => Hp.V.mat(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m0, c)), Some{h}, Some{ml}), t, hb0)
    case 15n:
      hb0
    case 16n:
      si.vbind.lift(r20(d), r21(d),
        a => r3p0(Mc.T.pair(), d, d, b => u => Some{Bk.Term.Eql{a, b, u}}),
        a => r3p1(Mc.T.pair(), d, d, b => u => Some{Bk.Term.Eql{a, b, u}}),
        t, hb0, l2(d), a => ha => l3p(hnt, Mc.T.pair(), {==}, d, d, b => u => Some{Bk.Term.Eql{a, b, u}}, t, ha))
    case 17n:
      hb0
    case 18n:
      si.vbind.lift(r20(d), r21(d),
        e => r3p0(Mc.T.rwt_pf(), 2n+d, d, P => f => Some{Bk.Term.Rwt{e, P, f}}),
        e => r3p1(Mc.T.rwt_pf(), 2n+d, d, P => f => Some{Bk.Term.Rwt{e, P, f}}),
        t, hb0, l2(d), e => he => l3p(hnt, Mc.T.rwt_pf(), {==}, 2n+d, d, P => f => Some{Bk.Term.Rwt{e, P, f}}, t, he))
    case 19n:
      %Equal.sym(U32, Hp.Fd(2n, m1, c), Hp.Fd(2n, m0, c), si.snr.f2(m0, m1, c, hsnr)) :
        {Bool.pick(Maybe<&2, Bk.Term>, Hp.V.word.ok(_, Hp.Fd(3n, m1, c)),
          Some{Hp.V.word(U32.to_nat(_), Hp.Fd(3n, m1, c))}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(3n, m1, c), Hp.Fd(3n, m0, c), si.snr.f3(m0, m1, c, hsnr, hnt)) :
        {Bool.pick(Maybe<&2, Bk.Term>, Hp.V.word.ok(Hp.Fd(2n, m0, c), _),
          Some{Hp.V.word(U32.to_nat(Hp.Fd(2n, m0, c)), _)}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
      hb0
    case 20n:
      %Equal.sym(U32, Hp.Fd(2n, m1, c), Hp.Fd(2n, m0, c), si.snr.f2(m0, m1, c, hsnr)) :
        {Some{Hp.V.u32(_)} == Some{t} : Maybe<&2, Bk.Term>}
      hb0
    case 21n:
      %Equal.sym(U32, Hp.Fd(2n, m1, c), Hp.Fd(2n, m0, c), si.snr.f2(m0, m1, c, hsnr)) :
        {Some{Hp.V.nat(U32.to_nat(_))} == Some{t} : Maybe<&2, Bk.Term>}
      hb0
    case 22n:
      si.vmk2.lift(h => tl => Hp.V.con(h, tl), r20(d), r30(d), r21(d), r31(d), t, hb0, l2(d), l3(hnt, d))
    case 23n+(+p):
      Empty.absurd({Hp.V.build(23n+p, x, m1, c, d, q, r21, r31, r3p1) == Some{t} : Maybe<&2, Bk.Term>},
        si.some.ne(Bk.Term, t, hb0))

def si.vref.inv(ins: Bool, r: Maybe<&2, Bk.Term>, +t: Bk.Term,
  +h: {Hp.V.ref(ins, r) == Some{t} : Maybe<&2, Bk.Term>}, -G: Type,
  k: @+hi:{ins == True{} : Bool} -> @+nm:List<&2, Word(8n)> ->
    @+er:{r == Some{Bk.Term.Ref{nm}} : Maybe<&2, Bk.Term>} -> @+et:{t == Bk.Term.Ref{nm} : Bk.Term} -> G) -> G:
  match ins r:
    case True{} Some{Bk.Term.Ref{+nm}}:
      k({==}, nm, {==}, Equal.sym(Bk.Term, Bk.Term.Ref{nm}, t, si.some.inj(Bk.Term, Bk.Term.Ref{nm}, t, h)))
    case True{} Some{Bk.Term.Var{_}}: Empty.absurd(G, si.some.ne(Bk.Term, t, h))
    case True{} Some{Bk.Term.Ann{_, _}}: Empty.absurd(G, si.some.ne(Bk.Term, t, h))
    case True{} Some{Bk.Term.Let{_, _, _}}: Empty.absurd(G, si.some.ne(Bk.Term, t, h))
    case True{} Some{Bk.Term.Typ{_}}: Empty.absurd(G, si.some.ne(Bk.Term, t, h))
    case True{} Some{Bk.Term.Min{_, _}}: Empty.absurd(G, si.some.ne(Bk.Term, t, h))
    case True{} Some{Bk.Term.All{_, _, _}}: Empty.absurd(G, si.some.ne(Bk.Term, t, h))
    case True{} Some{Bk.Term.Lam{_, _}}: Empty.absurd(G, si.some.ne(Bk.Term, t, h))
    case True{} Some{Bk.Term.App{_, _, _}}: Empty.absurd(G, si.some.ne(Bk.Term, t, h))
    case True{} Some{Bk.Term.Sig{_, _, _}}: Empty.absurd(G, si.some.ne(Bk.Term, t, h))
    case True{} Some{Bk.Term.Tup{_, _, _}}: Empty.absurd(G, si.some.ne(Bk.Term, t, h))
    case True{} Some{Bk.Term.Prj{_}}: Empty.absurd(G, si.some.ne(Bk.Term, t, h))
    case True{} Some{Bk.Term.Enu{_}}: Empty.absurd(G, si.some.ne(Bk.Term, t, h))
    case True{} Some{Bk.Term.Lab{_}}: Empty.absurd(G, si.some.ne(Bk.Term, t, h))
    case True{} Some{Bk.Term.Mat{_, _, _}}: Empty.absurd(G, si.some.ne(Bk.Term, t, h))
    case True{} Some{Bk.Term.Efq{}}: Empty.absurd(G, si.some.ne(Bk.Term, t, h))
    case True{} Some{Bk.Term.Eql{_, _, _}}: Empty.absurd(G, si.some.ne(Bk.Term, t, h))
    case True{} Some{Bk.Term.Rfl{}}: Empty.absurd(G, si.some.ne(Bk.Term, t, h))
    case True{} Some{Bk.Term.Rwt{_, _, _}}: Empty.absurd(G, si.some.ne(Bk.Term, t, h))
    case True{} None{}: Empty.absurd(G, si.some.ne(Bk.Term, t, h))
    case False{} _: Empty.absurd(G, si.some.ne(Bk.Term, t, h))

def si.nat.eq1(n: Nat, +h: {Nat.is_eq(n, 1n) == True{} : Bool}) -> {n == 1n : Nat}:
  match n:
    case 0n:
      K.bool.ff({0n == 1n : Nat}, h)
    case 1n+p:
      match p:
        case 0n:
          {==}
        case 1n+r:
          K.bool.ff({2n+r == 1n : Nat}, h)

# Core V.tm lift from Hp.V.tm (VM heap m0) to SS.V.tm (Codegen heap m1) via SI.CellRel
def si.vtm.lift.step(
  +g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  r20: Nat -> Maybe<&2, Bk.Term>, r30: Nat -> Maybe<&2, Bk.Term>,
  r3p0: U32 -> Nat -> Nat -> (Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>,
  r21: Nat -> Maybe<&2, Bk.Term>, r31: Nat -> Maybe<&2, Bk.Term>,
  r3p1: U32 -> Nat -> Nat -> (Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>,
  +hr: SI.CellRel<x, meta, m0, m1>,
  +hv0: {Hp.V.tm(g, x, m0, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +built: Maybe<&2, Bk.Term>, +eb: {Hp.V.build(U32.to_nat(Hp.Tg(m0, c)), x, m0, c, d, Hp.V.quan(Hp.Qn(m0, c)), r20, r30, r3p0) == built : Maybe<&2, Bk.Term>},
  +hk0: {Hp.V.keep(U32.is_zero(c), built, x, m0, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  l2: @+e:Nat -> @+u:Bk.Term -> {r20(e) == Some{u} : Maybe<&2, Bk.Term>} -> {r21(e) == Some{u} : Maybe<&2, Bk.Term>},
  l3: @+hnt0:{U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()) == False{} : Bool} ->
    @+e:Nat -> @+u:Bk.Term -> {r30(e) == Some{u} : Maybe<&2, Bk.Term>} -> {r31(e) == Some{u} : Maybe<&2, Bk.Term>},
  l3p: @+hnt0:{U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()) == False{} : Bool} ->
    @+tg:U32 -> @+htg:{U32.is_eq(tg, Mc.T.ref()) == False{} : Bool} ->
    @+d1:Nat -> @+d2:Nat -> @-k:(Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> @+u:Bk.Term ->
    {r3p0(tg, d1, d2, k) == Some{u} : Maybe<&2, Bk.Term>} -> {r3p1(tg, d1, d2, k) == Some{u} : Maybe<&2, Bk.Term>}
) -> {SS.V.keep(U32.is_zero(c), Hp.V.build(U32.to_nat(Hp.Tg(m1, c)), x, m1, c, d, Hp.V.quan(Hp.Qn(m1, c)), r21, r31, r3p1), x, meta, m1, c, d) == Some{t} : Maybe<&2, Bk.Term>}:
  +hsnr = si.crel.snr(x, meta, m0, m1, hr)
  +etg = si.snr.tg(m0, m1, c, hsnr)
  +eqn = si.snr.qn(m0, m1, c, hsnr)
  %Equal.sym(U32, Hp.Tg(m1, c), Hp.Tg(m0, c), etg) :
    {SS.V.keep(U32.is_zero(c), Hp.V.build(U32.to_nat(_), x, m1, c, d, Hp.V.quan(Hp.Qn(m1, c)), r21, r31, r3p1), x, meta, m1, c, d) == Some{t} : Maybe<&2, Bk.Term>}
  %Equal.sym(U32, Hp.Qn(m1, c), Hp.Qn(m0, c), eqn) :
    {SS.V.keep(U32.is_zero(c), Hp.V.build(U32.to_nat(Hp.Tg(m0, c)), x, m1, c, d, Hp.V.quan(_), r21, r31, r3p1), x, meta, m1, c, d) == Some{t} : Maybe<&2, Bk.Term>}
  si.vkeep_vm.inv(U32.is_zero(c), built,
    x, m0, c, d, t, hk0,
    {SS.V.keep(U32.is_zero(c), Hp.V.build(U32.to_nat(Hp.Tg(m0, c)), x, m1, c, d, Hp.V.quan(Hp.Qn(m0, c)), r21, r31, r3p1), x, meta, m1, c, d) == Some{t} : Maybe<&2, Bk.Term>},
    +hz => +hbuilt => +hc0 =>
      +hb0 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.build(U32.to_nat(Hp.Tg(m0, c)), x, m0, c, d, Hp.V.quan(Hp.Qn(m0, c)), r20, r30, r3p0), built, Some{t}, eb, hbuilt)
      K.bool.case(Nat.is_eq(U32.to_nat(Hp.Tg(m0, c)), 1n),
        {SS.V.keep(U32.is_zero(c), Hp.V.build(U32.to_nat(Hp.Tg(m0, c)), x, m1, c, d, Hp.V.quan(Hp.Qn(m0, c)), r21, r31, r3p1), x, meta, m1, c, d) == Some{t} : Maybe<&2, Bk.Term>},
        +heq1 =>
          +e1n = si.nat.eq1(U32.to_nat(Hp.Tg(m0, c)), heq1)
          +ht1 = si.tg_eq1(Hp.Tg(m0, c), e1n)
          +hb0_1 : {Hp.V.ref(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c)) == Some{t} : Maybe<&2, Bk.Term>} =
            (%e1n : {Hp.V.build(_, x, m0, c, d, Hp.V.quan(Hp.Qn(m0, c)), r20, r30, r3p0) == Some{t} : Maybe<&2, Bk.Term>}; hb0)
          si.vref.inv(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c), t, hb0_1,
            {SS.V.keep(U32.is_zero(c), Hp.V.build(U32.to_nat(Hp.Tg(m0, c)), x, m1, c, d, Hp.V.quan(Hp.Qn(m0, c)), r21, r31, r3p1), x, meta, m1, c, d) == Some{t} : Maybe<&2, Bk.Term>},
            +hle => +nm => +hat => +et =>
              +hl0 = si.vchk.leaf_of_chk(x, m0, c, d, t, hc0)
              +hl0_r : {U32.is_eq(Hp.Fd(2n, m0, c), Mc.Img.ref(Mc.Img.defs(Hp.Cx.ds(x), Mc.I.book()), nm)) && Hp.V.ref.prim(x, Hp.Fd(3n, m0, c), nm) == True{} : Bool} =
                (%et : {Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m0, c)), Hp.Fd(2n, m0, c), Hp.Fd(3n, m0, c), d, _) == True{} : Bool}; hl0)
              +hrf0 = K.bool.and_l(U32.is_eq(Hp.Fd(2n, m0, c), Mc.Img.ref(Mc.Img.defs(Hp.Cx.ds(x), Mc.I.book()), nm)),
                Hp.V.ref.prim(x, Hp.Fd(3n, m0, c), nm), hl0_r)
              +hrf1 : {U32.is_eq(Hp.Fd(2n, m1, c), Mc.Img.ref(Mc.Img.defs(Hp.Cx.ds(x), Mc.I.book()), nm)) == True{} : Bool} =
                (%Equal.sym(U32, Hp.Fd(2n, m1, c), Hp.Fd(2n, m0, c), si.snr.f2(m0, m1, c, hsnr)) :
                  {U32.is_eq(_, Mc.Img.ref(Mc.Img.defs(Hp.Cx.ds(x), Mc.I.book()), nm)) == True{} : Bool}; hrf0)
              +hmeta = si.crel.ref(x, meta, m0, m1, c, hr, ht1, hle, nm, hat)
              +hlf1 : {SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m1, c)), Hp.Fd(2n, m1, c), Hp.Fd(3n, m1, c), d, t) == True{} : Bool} =
                (%Equal.sym(Bk.Term, t, Bk.Term.Ref{nm}, et) :
                  {SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m1, c)), Hp.Fd(2n, m1, c), Hp.Fd(3n, m1, c), d, _) == True{} : Bool}
                 K.bool.and_i(U32.is_eq(Hp.Fd(2n, m1, c), Mc.Img.ref(Mc.Img.defs(Hp.Cx.ds(x), Mc.I.book()), nm)),
                   SS.V.ref.meta(meta, Hp.Fd(3n, m1, c), nm), hrf1, hmeta))
              +hb1 : {Hp.V.build(U32.to_nat(Hp.Tg(m0, c)), x, m1, c, d, Hp.V.quan(Hp.Qn(m0, c)), r21, r31, r3p1) == Some{t} : Maybe<&2, Bk.Term>} =
                (%Equal.sym(Nat, U32.to_nat(Hp.Tg(m0, c)), 1n, e1n) :
                  {Hp.V.build(_, x, m1, c, d, Hp.V.quan(Hp.Qn(m0, c)), r21, r31, r3p1) == Some{t} : Maybe<&2, Bk.Term>}; hb0_1)
              si.vkeep_cg.intro(U32.is_zero(c), Hp.V.build(U32.to_nat(Hp.Tg(m0, c)), x, m1, c, d, Hp.V.quan(Hp.Qn(m0, c)), r21, r31, r3p1),
                x, meta, m1, c, d, t, hz, hb1, si.vchk.lift_nonref(x, meta, m0, m1, c, d, t, hsnr, hlf1, hc0))),
        +hne1 =>
          +hnt = si.tg_ne1(Hp.Tg(m0, c), hne1)
          +hb1 = si.vbuild.lift_nonref(U32.to_nat(Hp.Tg(m0, c)), x, m0, m1, c, d, Hp.V.quan(Hp.Qn(m0, c)),
            r20, r30, r3p0, r21, r31, r3p1, t, hsnr, hnt, hne1, hb0, l2, l3, l3p)
          +hlf1 = si.vleaf.lift_nonref(x, meta, m0, m1, c, d, t, hsnr,
            +k => +er => si.not_ref_of_vtm(g, x, m0, c, d, t, hv0, hnt, k, er),
            si.vchk.leaf_of_chk(x, m0, c, d, t, hc0))
          si.vkeep_cg.intro(U32.is_zero(c), Hp.V.build(U32.to_nat(Hp.Tg(m0, c)), x, m1, c, d, Hp.V.quan(Hp.Qn(m0, c)), r21, r31, r3p1),
            x, meta, m1, c, d, t, hz, hb1, si.vchk.lift_nonref(x, meta, m0, m1, c, d, t, hsnr, hlf1, hc0))))

def SI.vtm.lift(g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hr: SI.CellRel<x, meta, m0, m1>,
  +hv: {Hp.V.tm(g, x, m0, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {SS.V.tm(g, x, meta, m1, c, d) == Some{t} : Maybe<&2, Bk.Term>}:
  match g:
    case 0n:
      Empty.absurd({None{} == Some{t} : Maybe<&2, Bk.Term>}, si.some.ne(Bk.Term, t, hv))
    case 1n+(+f1):
      match f1:
        case 0n:
          si.vtm.lift.step(1n, x, meta, m0, m1, c, d, t,
            e => None{}, e => None{}, tg => d1 => d2 => k => None{},
            e => None{}, e => None{}, tg => d1 => d2 => k => None{},
            hr, hv, Hp.V.build(U32.to_nat(Hp.Tg(m0, c)), x, m0, c, d, Hp.V.quan(Hp.Qn(m0, c)), e => None{}, e => None{}, tg => d1 => d2 => k => None{}), {==}, hv,
            +e => +u => h => h,
            +_ => +e => +u => h => h,
            +_ => +tg => +_ => +d1 => +d2 => k => +u => h => h)
        case 1n+(+f2):
          +hsnr = si.crel.snr(x, meta, m0, m1, hr)
          +p0 = Hp.Fd(3n, m0, c)
          +p1 = Hp.Fd(3n, m1, c)
          si.vtm.lift.step(2n+f2, x, meta, m0, m1, c, d, t,
            e => Hp.V.tm(1n+f2, x, m0, Hp.Fd(2n, m0, c), e),
            e => Hp.V.tm(1n+f2, x, m0, p0, e),
            tg => d1 => d2 => k => Hp.V.aux(m0, p0, tg, Hp.V.tm(f2, x, m0, Hp.Fd(2n, m0, p0), d1), Hp.V.tm(f2, x, m0, Hp.Fd(3n, m0, p0), d2), k),
            e => SS.V.tm(1n+f2, x, meta, m1, Hp.Fd(2n, m1, c), e),
            e => SS.V.tm(1n+f2, x, meta, m1, p1, e),
            tg => d1 => d2 => k => Hp.V.aux(m1, p1, tg, SS.V.tm(f2, x, meta, m1, Hp.Fd(2n, m1, p1), d1), SS.V.tm(f2, x, meta, m1, Hp.Fd(3n, m1, p1), d2), k),
            hr, hv, Hp.V.build(U32.to_nat(Hp.Tg(m0, c)), x, m0, c, d, Hp.V.quan(Hp.Qn(m0, c)), e => Hp.V.tm(1n+f2, x, m0, Hp.Fd(2n, m0, c), e),
            e => Hp.V.tm(1n+f2, x, m0, p0, e),
            tg => d1 => d2 => k => Hp.V.aux(m0, p0, tg, Hp.V.tm(f2, x, m0, Hp.Fd(2n, m0, p0), d1), Hp.V.tm(f2, x, m0, Hp.Fd(3n, m0, p0), d2), k)), {==}, hv,
            +e => +u => h2 =>
              %Equal.sym(U32, Hp.Fd(2n, m1, c), Hp.Fd(2n, m0, c), si.snr.f2(m0, m1, c, hsnr)) :
                {SS.V.tm(1n+f2, x, meta, m1, _, e) == Some{u} : Maybe<&2, Bk.Term>}
              SI.vtm.lift(1n+f2, x, meta, m0, m1, Hp.Fd(2n, m0, c), e, u, hr, h2),
            +hnt => +e => +u => h3 =>
              %Equal.sym(U32, p1, p0, si.snr.f3(m0, m1, c, hsnr, hnt)) :
                {SS.V.tm(1n+f2, x, meta, m1, _, e) == Some{u} : Maybe<&2, Bk.Term>}
              SI.vtm.lift(1n+f2, x, meta, m0, m1, p0, e, u, hr, h3),
            +hnt => +tg => +htg => +d1 => +d2 => k => +u => h3p =>
              %Equal.sym(U32, p1, p0, si.snr.f3(m0, m1, c, hsnr, hnt)) :
                {Hp.V.aux(m1, _, tg, SS.V.tm(f2, x, meta, m1, Hp.Fd(2n, m1, _), d1), SS.V.tm(f2, x, meta, m1, Hp.Fd(3n, m1, _), d2), k) == Some{u} : Maybe<&2, Bk.Term>}
              si.vaux.lift(m0, m1, p0, tg,
                Hp.V.tm(f2, x, m0, Hp.Fd(2n, m0, p0), d1), Hp.V.tm(f2, x, m0, Hp.Fd(3n, m0, p0), d2),
                SS.V.tm(f2, x, meta, m1, Hp.Fd(2n, m1, p0), d1), SS.V.tm(f2, x, meta, m1, Hp.Fd(3n, m1, p0), d2),
                k, u, hsnr, htg, h3p,
                +a => ha =>
                  %Equal.sym(U32, Hp.Fd(2n, m1, p0), Hp.Fd(2n, m0, p0), si.snr.f2(m0, m1, p0, hsnr)) :
                    {SS.V.tm(f2, x, meta, m1, _, d1) == Some{a} : Maybe<&2, Bk.Term>}
                  SI.vtm.lift(f2, x, meta, m0, m1, Hp.Fd(2n, m0, p0), d1, a, hr, ha),
                +hp_nr => +b => hb =>
                  %Equal.sym(U32, Hp.Fd(3n, m1, p0), Hp.Fd(3n, m0, p0), si.snr.f3(m0, m1, p0, hsnr, hp_nr)) :
                    {SS.V.tm(f2, x, meta, m1, _, d2) == Some{b} : Maybe<&2, Bk.Term>}
                  SI.vtm.lift(f2, x, meta, m0, m1, Hp.Fd(3n, m0, p0), d2, b, hr, hb)))

# Lift Hp.V.is, Hp.ImgOK.at, Hp.ImgOK.fixed, Hp.ImgOK.bodies, and Hp.ImgOK to SS.ImgOK
def si.vis.lift(r0: Maybe<&2, Bk.Term>, +r1: Maybe<&2, Bk.Term>, +t: Bk.Term,
  +h0: {Hp.V.is(r0, t) == True{} : Bool},
  lift: @+u:Bk.Term -> {r0 == Some{u} : Maybe<&2, Bk.Term>} -> {r1 == Some{u} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.is(r1, t) == True{} : Bool}:
  match r0:
    case None{}:
      K.bool.ff({Hp.V.is(r1, t) == True{} : Bool}, h0)
    case Some{+u}:
      %Equal.sym(Maybe<&2, Bk.Term>, r1, Some{u}, lift(u, {==})) : {Hp.V.is(_, t) == True{} : Bool}
      h0

def SI.img_ok.at.lift(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +c: U32, +t: Bk.Term,
  +hr: SI.CellRel<x, meta, m0, m1>,
  +hat: {Hp.ImgOK.at(g, x, m0, c, t) == True{} : Bool}) ->
  {SS.ImgOK.at(g, x, meta, m1, c, t) == True{} : Bool}:
  +hsnr = si.crel.snr(x, meta, m0, m1, hr)
  +h1 = IP.img.bool.and3_1(Hp.Fl(m0, c, Mc.F.static()), Hp.V.is(Hp.V.tm(g, x, m0, c, 0n), t),
    Hp.ImgOK.within(Hp.V.cells(g, m0, c), x), hat)
  +h2 = IP.img.bool.and3_2(Hp.Fl(m0, c, Mc.F.static()), Hp.V.is(Hp.V.tm(g, x, m0, c, 0n), t),
    Hp.ImgOK.within(Hp.V.cells(g, m0, c), x), hat)
  +h3 = IP.img.bool.and3_3(Hp.Fl(m0, c, Mc.F.static()), Hp.V.is(Hp.V.tm(g, x, m0, c, 0n), t),
    Hp.ImgOK.within(Hp.V.cells(g, m0, c), x), hat)
  +g1 : {Hp.Fl(m1, c, Mc.F.static()) == True{} : Bool} =
    (%Equal.sym(Bool, Hp.Fl(m1, c, Mc.F.static()), Hp.Fl(m0, c, Mc.F.static()), si.snr.fl(m0, m1, c, Mc.F.static(), hsnr)) :
      {_ == True{} : Bool}; h1)
  +g2 = si.vis.lift(Hp.V.tm(g, x, m0, c, 0n), SS.V.tm(g, x, meta, m1, c, 0n), t, h2,
    +u => hu => SI.vtm.lift(g, x, meta, m0, m1, c, 0n, u, hr, hu))
  +g3 : {Hp.ImgOK.within(Hp.V.cells(g, m1, c), x) == True{} : Bool} =
    (%Equal.sym(List<&2, U32>, Hp.V.cells(g, m1, c), Hp.V.cells(g, m0, c), si.snr.vcells(g, m0, m1, c, hsnr)) :
      {Hp.ImgOK.within(_, x) == True{} : Bool}; h3)
  IP.img.bool.and3_i(Hp.Fl(m1, c, Mc.F.static()), Hp.V.is(SS.V.tm(g, x, meta, m1, c, 0n), t),
    Hp.ImgOK.within(Hp.V.cells(g, m1, c), x), g1, g2, g3)

def si.img_ok.lab.lift(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells,
  +i: U32, +k: List<&2, Word(8n)>, +hr: SI.CellRel<x, meta, m0, m1>,
  +hl: {Hp.ImgOK.lab(g, x, m0, i, k) == True{} : Bool}) ->
  {SS.ImgOK.lab(g, x, meta, m1, i, k) == True{} : Bool}:
  +hsnr = si.crel.snr(x, meta, m0, m1, hr)
  +h1 = K.bool.and_l(U32.is_eq(Hp.Fd(2n, m0, Mc.I.lab(i)), i), Hp.ImgOK.at(g, x, m0, Mc.I.lab(i), Bk.Term.Lab{k}), hl)
  +h2 = K.bool.and_r(U32.is_eq(Hp.Fd(2n, m0, Mc.I.lab(i)), i), Hp.ImgOK.at(g, x, m0, Mc.I.lab(i), Bk.Term.Lab{k}), hl)
  +g1 : {U32.is_eq(Hp.Fd(2n, m1, Mc.I.lab(i)), i) == True{} : Bool} =
    (%Equal.sym(U32, Hp.Fd(2n, m1, Mc.I.lab(i)), Hp.Fd(2n, m0, Mc.I.lab(i)), si.snr.f2(m0, m1, Mc.I.lab(i), hsnr)) :
      {U32.is_eq(_, i) == True{} : Bool}; h1)
  K.bool.and_i(U32.is_eq(Hp.Fd(2n, m1, Mc.I.lab(i)), i), SS.ImgOK.at(g, x, meta, m1, Mc.I.lab(i), Bk.Term.Lab{k}),
    g1, SI.img_ok.at.lift(g, x, meta, m0, m1, Mc.I.lab(i), Bk.Term.Lab{k}, hr, h2))

def si.and_map(+a0: Bool, +b0: Bool, +a1: Bool, +b1: Bool,
  +h: {a0 && b0 == True{} : Bool},
  fa: {a0 == True{} : Bool} -> {a1 == True{} : Bool},
  fb: {b0 == True{} : Bool} -> {b1 == True{} : Bool}) ->
  {a1 && b1 == True{} : Bool}:
  K.bool.and_i(a1, b1, fa(K.bool.and_l(a0, b0, h)), fb(K.bool.and_r(a0, b0, h)))

def si.img_ok.fixed.lift(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells,
  +hr: SI.CellRel<x, meta, m0, m1>,
  +hf: {Hp.ImgOK.fixed(g, x, m0) == True{} : Bool}) ->
  {SS.ImgOK.fixed(g, x, meta, m1) == True{} : Bool}:
  +p1 = Hp.ImgOK.lab(g, x, m0, Mc.N.unit(), Pg.Program.name.unit())
  +q1 = SS.ImgOK.lab(g, x, meta, m1, Mc.N.unit(), Pg.Program.name.unit())
  +p2 = p1 && Hp.ImgOK.lab(g, x, m0, Mc.N.nil(), Pg.Program.name.nil())
  +q2 = q1 && SS.ImgOK.lab(g, x, meta, m1, Mc.N.nil(), Pg.Program.name.nil())
  +p3 = p2 && Hp.ImgOK.lab(g, x, m0, Mc.N.con(), Pg.Program.name.con())
  +q3 = q2 && SS.ImgOK.lab(g, x, meta, m1, Mc.N.con(), Pg.Program.name.con())
  +p4 = p3 && Hp.ImgOK.lab(g, x, m0, Mc.N.wnil(), Pg.Program.name.wnil())
  +q4 = q3 && SS.ImgOK.lab(g, x, meta, m1, Mc.N.wnil(), Pg.Program.name.wnil())
  +p5 = p4 && Hp.ImgOK.lab(g, x, m0, Mc.N.wcon(), Pg.Program.name.wcon())
  +q5 = q4 && SS.ImgOK.lab(g, x, meta, m1, Mc.N.wcon(), Pg.Program.name.wcon())
  +p6 = p5 && Hp.ImgOK.lab(g, x, m0, Mc.N.true(), Pg.Program.name.true())
  +q6 = q5 && SS.ImgOK.lab(g, x, meta, m1, Mc.N.true(), Pg.Program.name.true())
  +p7 = p6 && Hp.ImgOK.lab(g, x, m0, Mc.N.false(), Pg.Program.name.false())
  +q7 = q6 && SS.ImgOK.lab(g, x, meta, m1, Mc.N.false(), Pg.Program.name.false())
  +p8 = p7 && Hp.ImgOK.lab(g, x, m0, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{}))
  +q8 = q7 && SS.ImgOK.lab(g, x, meta, m1, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{}))
  +p9 = p8 && Hp.ImgOK.lab(g, x, m0, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{}))
  +q9 = q8 && SS.ImgOK.lab(g, x, meta, m1, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{}))
  +p10 = p9 && Hp.ImgOK.lab(g, x, m0, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{}))
  +q10 = q9 && SS.ImgOK.lab(g, x, meta, m1, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{}))
  +p11 = p10 && Hp.ImgOK.lab(g, x, m0, Mc.N.main(), Pg.Program.name.main())
  +q11 = q10 && SS.ImgOK.lab(g, x, meta, m1, Mc.N.main(), Pg.Program.name.main())
  +p12 = p11 && Hp.ImgOK.lab(g, x, m0, Mc.N.u32(), Mc.Img.name.u32())
  +q12 = q11 && SS.ImgOK.lab(g, x, meta, m1, Mc.N.u32(), Mc.Img.name.u32())
  +p13 = p12 && Hp.ImgOK.lab(g, x, m0, Mc.N.zero(), Mc.Img.name.zero())
  +q13 = q12 && SS.ImgOK.lab(g, x, meta, m1, Mc.N.zero(), Mc.Img.name.zero())
  +p14 = p13 && Hp.ImgOK.lab(g, x, m0, Mc.N.succ(), Mc.Img.name.succ())
  +q14 = q13 && SS.ImgOK.lab(g, x, meta, m1, Mc.N.succ(), Mc.Img.name.succ())
  +p15 = p14 && Hp.ImgOK.lab(g, x, m0, Mc.N.lt(), Mc.Img.name.lt())
  +q15 = q14 && SS.ImgOK.lab(g, x, meta, m1, Mc.N.lt(), Mc.Img.name.lt())
  +p16 = p15 && Hp.ImgOK.lab(g, x, m0, Mc.N.eq(), Mc.Img.name.eq())
  +q16 = q15 && SS.ImgOK.lab(g, x, meta, m1, Mc.N.eq(), Mc.Img.name.eq())
  +p17 = p16 && Hp.ImgOK.lab(g, x, m0, Mc.N.gt(), Mc.Img.name.gt())
  +q17 = q16 && SS.ImgOK.lab(g, x, meta, m1, Mc.N.gt(), Mc.Img.name.gt())
  +p18 = p17 && Hp.ImgOK.at(g, x, m0, Mc.I.nil(), Pg.Program.bytes([]))
  +q18 = q17 && SS.ImgOK.at(g, x, meta, m1, Mc.I.nil(), Pg.Program.bytes([]))
  +p19 = p18 && Hp.ImgOK.at(g, x, m0, Mc.I.true(), Pg.Program.bit(True{}))
  +q19 = q18 && SS.ImgOK.at(g, x, meta, m1, Mc.I.true(), Pg.Program.bit(True{}))
  +p20 = p19 && Hp.ImgOK.at(g, x, m0, Mc.I.false(), Pg.Program.bit(False{}))
  +q20 = q19 && SS.ImgOK.at(g, x, meta, m1, Mc.I.false(), Pg.Program.bit(False{}))
  +p21 = p20 && Hp.ImgOK.at(g, x, m0, Mc.I.wnil(), Pg.Program.word(0n, WNil{}))
  +q21 = q20 && SS.ImgOK.at(g, x, meta, m1, Mc.I.wnil(), Pg.Program.word(0n, WNil{}))
  +p22 = p21 && Hp.ImgOK.at(g, x, m0, Mc.I.zero(), Hp.V.nat(0n))
  +q22 = q21 && SS.ImgOK.at(g, x, meta, m1, Mc.I.zero(), Hp.V.nat(0n))
  +p23 = p22 && Hp.ImgOK.at(g, x, m0, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), []))
  +q23 = q22 && SS.ImgOK.at(g, x, meta, m1, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), []))
  +p24 = p23 && Hp.ImgOK.at(g, x, m0, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), []))
  +q24 = q23 && SS.ImgOK.at(g, x, meta, m1, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), []))
  +p25 = p24 && Hp.ImgOK.at(g, x, m0, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), []))
  +q25 = q24 && SS.ImgOK.at(g, x, meta, m1, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), []))
  si.and_map(p25, Hp.ImgOK.at(g, x, m0, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}),
    q25, SS.ImgOK.at(g, x, meta, m1, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), hf,
    h25 => si.and_map(p24, Hp.ImgOK.at(g, x, m0, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])),
      q24, SS.ImgOK.at(g, x, meta, m1, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), h25,
    h24 => si.and_map(p23, Hp.ImgOK.at(g, x, m0, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])),
      q23, SS.ImgOK.at(g, x, meta, m1, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), h24,
    h23 => si.and_map(p22, Hp.ImgOK.at(g, x, m0, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])),
      q22, SS.ImgOK.at(g, x, meta, m1, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), h23,
    h22 => si.and_map(p21, Hp.ImgOK.at(g, x, m0, Mc.I.zero(), Hp.V.nat(0n)),
      q21, SS.ImgOK.at(g, x, meta, m1, Mc.I.zero(), Hp.V.nat(0n)), h22,
    h21 => si.and_map(p20, Hp.ImgOK.at(g, x, m0, Mc.I.wnil(), Pg.Program.word(0n, WNil{})),
      q20, SS.ImgOK.at(g, x, meta, m1, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), h21,
    h20 => si.and_map(p19, Hp.ImgOK.at(g, x, m0, Mc.I.false(), Pg.Program.bit(False{})),
      q19, SS.ImgOK.at(g, x, meta, m1, Mc.I.false(), Pg.Program.bit(False{})), h20,
    h19 => si.and_map(p18, Hp.ImgOK.at(g, x, m0, Mc.I.true(), Pg.Program.bit(True{})),
      q18, SS.ImgOK.at(g, x, meta, m1, Mc.I.true(), Pg.Program.bit(True{})), h19,
    h18 => si.and_map(p17, Hp.ImgOK.at(g, x, m0, Mc.I.nil(), Pg.Program.bytes([])),
      q17, SS.ImgOK.at(g, x, meta, m1, Mc.I.nil(), Pg.Program.bytes([])), h18,
    h17 => si.and_map(p16, Hp.ImgOK.lab(g, x, m0, Mc.N.gt(), Mc.Img.name.gt()), q16, SS.ImgOK.lab(g, x, meta, m1, Mc.N.gt(), Mc.Img.name.gt()), h17,
    h16 => si.and_map(p15, Hp.ImgOK.lab(g, x, m0, Mc.N.eq(), Mc.Img.name.eq()), q15, SS.ImgOK.lab(g, x, meta, m1, Mc.N.eq(), Mc.Img.name.eq()), h16,
    h15 => si.and_map(p14, Hp.ImgOK.lab(g, x, m0, Mc.N.lt(), Mc.Img.name.lt()), q14, SS.ImgOK.lab(g, x, meta, m1, Mc.N.lt(), Mc.Img.name.lt()), h15,
    h14 => si.and_map(p13, Hp.ImgOK.lab(g, x, m0, Mc.N.succ(), Mc.Img.name.succ()), q13, SS.ImgOK.lab(g, x, meta, m1, Mc.N.succ(), Mc.Img.name.succ()), h14,
    h13 => si.and_map(p12, Hp.ImgOK.lab(g, x, m0, Mc.N.zero(), Mc.Img.name.zero()), q12, SS.ImgOK.lab(g, x, meta, m1, Mc.N.zero(), Mc.Img.name.zero()), h13,
    h12 => si.and_map(p11, Hp.ImgOK.lab(g, x, m0, Mc.N.u32(), Mc.Img.name.u32()), q11, SS.ImgOK.lab(g, x, meta, m1, Mc.N.u32(), Mc.Img.name.u32()), h12,
    h11 => si.and_map(p10, Hp.ImgOK.lab(g, x, m0, Mc.N.main(), Pg.Program.name.main()), q10, SS.ImgOK.lab(g, x, meta, m1, Mc.N.main(), Pg.Program.name.main()), h11,
    h10 => si.and_map(p9, Hp.ImgOK.lab(g, x, m0, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})), q9, SS.ImgOK.lab(g, x, meta, m1, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})), h10,
    h9 => si.and_map(p8, Hp.ImgOK.lab(g, x, m0, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})), q8, SS.ImgOK.lab(g, x, meta, m1, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})), h9,
    h8 => si.and_map(p7, Hp.ImgOK.lab(g, x, m0, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})), q7, SS.ImgOK.lab(g, x, meta, m1, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})), h8,
    h7 => si.and_map(p6, Hp.ImgOK.lab(g, x, m0, Mc.N.false(), Pg.Program.name.false()), q6, SS.ImgOK.lab(g, x, meta, m1, Mc.N.false(), Pg.Program.name.false()), h7,
    h6 => si.and_map(p5, Hp.ImgOK.lab(g, x, m0, Mc.N.true(), Pg.Program.name.true()), q5, SS.ImgOK.lab(g, x, meta, m1, Mc.N.true(), Pg.Program.name.true()), h6,
    h5 => si.and_map(p4, Hp.ImgOK.lab(g, x, m0, Mc.N.wcon(), Pg.Program.name.wcon()), q4, SS.ImgOK.lab(g, x, meta, m1, Mc.N.wcon(), Pg.Program.name.wcon()), h5,
    h4 => si.and_map(p3, Hp.ImgOK.lab(g, x, m0, Mc.N.wnil(), Pg.Program.name.wnil()), q3, SS.ImgOK.lab(g, x, meta, m1, Mc.N.wnil(), Pg.Program.name.wnil()), h4,
    h3 => si.and_map(p2, Hp.ImgOK.lab(g, x, m0, Mc.N.con(), Pg.Program.name.con()), q2, SS.ImgOK.lab(g, x, meta, m1, Mc.N.con(), Pg.Program.name.con()), h3,
    h2 => si.and_map(p1, Hp.ImgOK.lab(g, x, m0, Mc.N.nil(), Pg.Program.name.nil()), q1, SS.ImgOK.lab(g, x, meta, m1, Mc.N.nil(), Pg.Program.name.nil()), h2,
      (hl => si.img_ok.lab.lift(g, x, meta, m0, m1, Mc.N.unit(), Pg.Program.name.unit(), hr, hl)), (hl => si.img_ok.lab.lift(g, x, meta, m0, m1, Mc.N.nil(), Pg.Program.name.nil(), hr, hl))),
      (hl => si.img_ok.lab.lift(g, x, meta, m0, m1, Mc.N.con(), Pg.Program.name.con(), hr, hl))), (hl => si.img_ok.lab.lift(g, x, meta, m0, m1, Mc.N.wnil(), Pg.Program.name.wnil(), hr, hl))),
      (hl => si.img_ok.lab.lift(g, x, meta, m0, m1, Mc.N.wcon(), Pg.Program.name.wcon(), hr, hl))), (hl => si.img_ok.lab.lift(g, x, meta, m0, m1, Mc.N.true(), Pg.Program.name.true(), hr, hl))),
      (hl => si.img_ok.lab.lift(g, x, meta, m0, m1, Mc.N.false(), Pg.Program.name.false(), hr, hl))), (hl => si.img_ok.lab.lift(g, x, meta, m0, m1, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{}), hr, hl))),
      (hl => si.img_ok.lab.lift(g, x, meta, m0, m1, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{}), hr, hl))), (hl => si.img_ok.lab.lift(g, x, meta, m0, m1, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{}), hr, hl))),
      (hl => si.img_ok.lab.lift(g, x, meta, m0, m1, Mc.N.main(), Pg.Program.name.main(), hr, hl))), (hl => si.img_ok.lab.lift(g, x, meta, m0, m1, Mc.N.u32(), Mc.Img.name.u32(), hr, hl))),
      (hl => si.img_ok.lab.lift(g, x, meta, m0, m1, Mc.N.zero(), Mc.Img.name.zero(), hr, hl))), (hl => si.img_ok.lab.lift(g, x, meta, m0, m1, Mc.N.succ(), Mc.Img.name.succ(), hr, hl))),
      (hl => si.img_ok.lab.lift(g, x, meta, m0, m1, Mc.N.lt(), Mc.Img.name.lt(), hr, hl))), (hl => si.img_ok.lab.lift(g, x, meta, m0, m1, Mc.N.eq(), Mc.Img.name.eq(), hr, hl))), (hl => si.img_ok.lab.lift(g, x, meta, m0, m1, Mc.N.gt(), Mc.Img.name.gt(), hr, hl))),
      (ha => SI.img_ok.at.lift(g, x, meta, m0, m1, Mc.I.nil(), Pg.Program.bytes([]), hr, ha))), (ha => SI.img_ok.at.lift(g, x, meta, m0, m1, Mc.I.true(), Pg.Program.bit(True{}), hr, ha))),
      (ha => SI.img_ok.at.lift(g, x, meta, m0, m1, Mc.I.false(), Pg.Program.bit(False{}), hr, ha))), (ha => SI.img_ok.at.lift(g, x, meta, m0, m1, Mc.I.wnil(), Pg.Program.word(0n, WNil{}), hr, ha))),
      (ha => SI.img_ok.at.lift(g, x, meta, m0, m1, Mc.I.zero(), Hp.V.nat(0n), hr, ha))), (ha => SI.img_ok.at.lift(g, x, meta, m0, m1, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), []), hr, ha))),
      (ha => SI.img_ok.at.lift(g, x, meta, m0, m1, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), []), hr, ha))), (ha => SI.img_ok.at.lift(g, x, meta, m0, m1, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), []), hr, ha))),
      (ha => SI.img_ok.at.lift(g, x, meta, m0, m1, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}, hr, ha)))

def si.img_ok.bodies.lift(dl: List<&2, Bk.Def>, +g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie,
  +m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +at: U32,
  +hr: SI.CellRel<x, meta, m0, m1>,
  +hlw: {Hp.ImgOK.low(x, m1) == True{} : Bool},
  +hb: {Hp.ImgOK.bodies(dl, g, x, m0, at) == True{} : Bool}) ->
  {SS.ImgOK.bodies(dl, g, x, meta, m1, at) == True{} : Bool}:
  match dl:
    case Nil{}:
      hlw
    case Con{Bk.Def{_, _, +v, _}, rest}:
      +nxt = U32.add(at, Mc.Img.size(v))
      +h1 = IP.img.bool.and4_1(Bool.not(U32.is_zero(at)), U32.is_le(at, Hp.Cx.im(x)),
        Hp.ImgOK.at(g, x, m0, at, v), Hp.ImgOK.bodies(rest, g, x, m0, nxt), hb)
      +h2 = IP.img.bool.and4_2(Bool.not(U32.is_zero(at)), U32.is_le(at, Hp.Cx.im(x)),
        Hp.ImgOK.at(g, x, m0, at, v), Hp.ImgOK.bodies(rest, g, x, m0, nxt), hb)
      +h3 = IP.img.bool.and4_3(Bool.not(U32.is_zero(at)), U32.is_le(at, Hp.Cx.im(x)),
        Hp.ImgOK.at(g, x, m0, at, v), Hp.ImgOK.bodies(rest, g, x, m0, nxt), hb)
      +h4 = IP.img.bool.and4_4(Bool.not(U32.is_zero(at)), U32.is_le(at, Hp.Cx.im(x)),
        Hp.ImgOK.at(g, x, m0, at, v), Hp.ImgOK.bodies(rest, g, x, m0, nxt), hb)
      IP.img.bool.and4_i(Bool.not(U32.is_zero(at)), U32.is_le(at, Hp.Cx.im(x)),
        SS.ImgOK.at(g, x, meta, m1, at, v), SS.ImgOK.bodies(rest, g, x, meta, m1, nxt),
        h1, h2, SI.img_ok.at.lift(g, x, meta, m0, m1, at, v, hr, h3),
        si.img_ok.bodies.lift(rest, g, x, meta, m0, m1, nxt, hr, hlw, h4))

def SI.img_ok.lift(+x: Hp.Cx, +meta: Mc.Img.Trie, +m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells,
  +hr: SI.CellRel<x, meta, m0, m1>,
  +htbl: {Hp.ImgOK.table(Mc.Img.table([]), m1, Mc.I.table()) == True{} : Bool},
  +hlw: {Hp.ImgOK.low(x, m1) == True{} : Bool},
  +him0: {Hp.ImgOK(x, m0) == True{} : Bool}) ->
  {SS.ImgOK(x, meta, m1) == True{} : Bool}:
  +hsnr = si.crel.snr(x, meta, m0, m1, hr)
  +g = U32.to_nat(Hp.Cx.im(x))
  +h1 = IP.img.bool.and5_1(U32.is_le(307, Hp.Cx.im(x)), Hp.ImgOK.fixed(g, x, m0),
    Hp.ImgOK.bytes(256n, 0, m0), Hp.ImgOK.table(Mc.Img.table([]), m0, Mc.I.table()),
    Hp.ImgOK.bodies(Hp.Cx.ds(x), g, x, m0, Mc.I.book()), Hp.ImgOK.unf(x, m0, him0))
  +h2 = IP.img.bool.and5_2(U32.is_le(307, Hp.Cx.im(x)), Hp.ImgOK.fixed(g, x, m0),
    Hp.ImgOK.bytes(256n, 0, m0), Hp.ImgOK.table(Mc.Img.table([]), m0, Mc.I.table()),
    Hp.ImgOK.bodies(Hp.Cx.ds(x), g, x, m0, Mc.I.book()), Hp.ImgOK.unf(x, m0, him0))
  +h3 = IP.img.bool.and5_3(U32.is_le(307, Hp.Cx.im(x)), Hp.ImgOK.fixed(g, x, m0),
    Hp.ImgOK.bytes(256n, 0, m0), Hp.ImgOK.table(Mc.Img.table([]), m0, Mc.I.table()),
    Hp.ImgOK.bodies(Hp.Cx.ds(x), g, x, m0, Mc.I.book()), Hp.ImgOK.unf(x, m0, him0))
  +h5 = IP.img.bool.and5_5(U32.is_le(307, Hp.Cx.im(x)), Hp.ImgOK.fixed(g, x, m0),
    Hp.ImgOK.bytes(256n, 0, m0), Hp.ImgOK.table(Mc.Img.table([]), m0, Mc.I.table()),
    Hp.ImgOK.bodies(Hp.Cx.ds(x), g, x, m0, Mc.I.book()), Hp.ImgOK.unf(x, m0, him0))
  IP.img.bool.and5_i(U32.is_le(307, Hp.Cx.im(x)), SS.ImgOK.fixed(g, x, meta, m1),
    Hp.ImgOK.bytes(256n, 0, m1), Hp.ImgOK.table(Mc.Img.table([]), m1, Mc.I.table()),
    SS.ImgOK.bodies(Hp.Cx.ds(x), g, x, meta, m1, Mc.I.book()),
    h1, si.img_ok.fixed.lift(g, x, meta, m0, m1, hr, h2),
    si.snr.bytes(256n, 0, m0, m1, hsnr, h3), htbl,
    si.img_ok.bodies.lift(Hp.Cx.ds(x), g, x, meta, m0, m1, Mc.I.book(), hr, hlw, h5))

def si.term.refmeta.zero(+meta: Mc.Img.Trie, +v: U32, t: Bk.Term, +hz: {U32.is_zero(v) == True{} : Bool}) ->
  {SI.term.refmeta(meta, v, t) == True{} : Bool}:
  match t:
    case Bk.Term.Ref{+k}:
      K.bool.or_l(U32.is_zero(v), U32.is_eq(v, Mc.Img.trie.find(meta, k)), hz)
    case Bk.Term.Var{_}: {==}
    case Bk.Term.Ann{_, _}: {==}
    case Bk.Term.Let{_, _, _}: {==}
    case Bk.Term.Typ{_}: {==}
    case Bk.Term.Min{_, _}: {==}
    case Bk.Term.All{_, _, _}: {==}
    case Bk.Term.Lam{_, _}: {==}
    case Bk.Term.App{_, _, _}: {==}
    case Bk.Term.Sig{_, _, _}: {==}
    case Bk.Term.Tup{_, _, _}: {==}
    case Bk.Term.Prj{_}: {==}
    case Bk.Term.Enu{_}: {==}
    case Bk.Term.Lab{_}: {==}
    case Bk.Term.Mat{_, _, _}: {==}
    case Bk.Term.Efq{}: {==}
    case Bk.Term.Eql{_, _, _}: {==}
    case Bk.Term.Rfl{}: {==}
    case Bk.Term.Rwt{_, _, _}: {==}

def si.mb.refmeta.zero(+meta: Mc.Img.Trie, +v: U32, mt: Maybe<&2, Bk.Term>, +hz: {U32.is_zero(v) == True{} : Bool}) ->
  {SI.mb.refmeta(meta, v, mt) == True{} : Bool}:
  match mt:
    case None{}:
      {==}
    case Some{t}:
      si.term.refmeta.zero(meta, v, t, hz)

def si.cell.refok.same(+meta: Mc.Img.Trie, +c: Cr.Cir.Cell, mt: Maybe<&2, Bk.Term>,
  +h: {Bool.not(SI.cell.isref(c)) || U32.is_zero(Cr.Cir.Cell.get(3n, c)) == True{} : Bool}) ->
  {SI.cell.refok(meta, c, c, mt) == True{} : Bool}:
  K.bool.case(SI.cell.isref(c), {SI.cell.refok(meta, c, c, mt) == True{} : Bool},
    +ht =>
      +hz : {U32.is_zero(Cr.Cir.Cell.get(3n, c)) == True{} : Bool} =
        (%ht : {Bool.not(_) || U32.is_zero(Cr.Cir.Cell.get(3n, c)) == True{} : Bool}; h)
      %Equal.sym(Bool, SI.cell.isref(c), True{}, ht) :
        {Bool.or(Bool.not(_), SI.mb.refmeta(meta, Cr.Cir.Cell.get(3n, c), mt)) == True{} : Bool}
      si.mb.refmeta.zero(meta, Cr.Cir.Cell.get(3n, c), mt, hz),
    +hn =>
      %Equal.sym(Bool, SI.cell.isref(c), False{}, hn) :
        {Bool.or(Bool.not(_), SI.mb.refmeta(meta, Cr.Cir.Cell.get(3n, c), mt)) == True{} : Bool}
      {==})

def si.cell_pair.same.strip(+c: Cr.Cir.Cell,
  +hnf: {U32.is_eq(U32.and(Cr.Cir.Cell.get(0n, c), 63), Mc.K.free()) == False{} : Bool},
  +h: {Bool.not(U32.is_eq(U32.and(Cr.Cir.Cell.get(0n, c), 63), Mc.T.ref())) || U32.is_zero(Cr.Cir.Cell.get(3n, c)) == True{} : Bool}) ->
  {VM.StripCell(c) == c : Cr.Cir.Cell}:
  match c:
    case Cr.Cir.Cell{+f0, +f1, +f2, +f3}:
      +hc = h
      K.bool.case(U32.is_eq(U32.and(f0, 63), Mc.T.ref()),
        {VM.StripCell(Cr.Cir.Cell{f0, f1, f2, f3}) == Cr.Cir.Cell{f0, f1, f2, f3} : Cr.Cir.Cell},
        +ht => (
          +hn0 : {Bool.not(U32.is_eq(U32.and(f0, 63), Mc.T.ref())) == False{} : Bool} =
            Equal.cong(Bool, Bool, z => Bool.not(z), U32.is_eq(U32.and(f0, 63), Mc.T.ref()), True{}, ht)
          +hz : {U32.is_zero(f3) == True{} : Bool} =
            K.bool.case(U32.is_zero(f3), {U32.is_zero(f3) == True{} : Bool},
              +hzt => hzt,
              +hzf => K.bool.ff({U32.is_zero(f3) == True{} : Bool},
                Equal.trans(Bool, False{},
                  Bool.or(Bool.not(U32.is_eq(U32.and(f0, 63), Mc.T.ref())), U32.is_zero(f3)), True{},
                  Equal.sym(Bool, Bool.or(Bool.not(U32.is_eq(U32.and(f0, 63), Mc.T.ref())), U32.is_zero(f3)), False{},
                    K.bool.or_f(Bool.not(U32.is_eq(U32.and(f0, 63), Mc.T.ref())), U32.is_zero(f3), hn0, hzf)),
                  hc)))
          +ez = K.u32.is_zero_t(f3, hz)
          +eand : {U32.and(f3, 255) == f3 : U32} =
            Equal.trans(U32, U32.and(f3, 255), U32.and(0, 255), f3,
              Equal.cong(U32, U32, z => U32.and(z, 255), f3, 0, ez),
              Equal.trans(U32, U32.and(0, 255), 0, f3, {==}, Equal.sym(U32, f3, 0, ez)))
          %Equal.sym(Bool, U32.is_eq(U32.and(f0, 63), Mc.T.ref()), True{}, ht) :
            {Bool.pick(Cr.Cir.Cell, _ || U32.is_eq(U32.and(f0, 63), Mc.K.free()), Cr.Cir.Cell{f0, f1, f2, U32.and(f3, 255)}, Cr.Cir.Cell{f0, f1, f2, f3}) ==
              Cr.Cir.Cell{f0, f1, f2, f3} : Cr.Cir.Cell}
          Equal.cong(U32, Cr.Cir.Cell, z => Cr.Cir.Cell{f0, f1, f2, z}, U32.and(f3, 255), f3, eand)),
        +hf => (
          VM.vm.strip_cell_non_ref(Cr.Cir.Cell{f0, f1, f2, f3}, hf, hnf)))

def si.cell_pair.same(+c: Cr.Cir.Cell, +ts: List<&2, Bk.Term>, +meta: Mc.Img.Trie,
  +hnf: {U32.is_eq(U32.and(Cr.Cir.Cell.get(0n, c), 63), Mc.K.free()) == False{} : Bool},
  +h: {Bool.not(U32.is_eq(U32.and(Cr.Cir.Cell.get(0n, c), 63), Mc.T.ref())) || U32.is_zero(Cr.Cir.Cell.get(3n, c)) == True{} : Bool}) ->
  SI.CellPair<c, c, ts, meta>:
  SI.CellPair{{==}, {==}, {==}, si.pick_same(U32, SI.cell.isref(c), Cr.Cir.Cell.get(3n, c)),
    si.cell_pair.same.strip(c, hnf, h), si.cell.refok.same(meta, c, List.head(&2, Bk.Term, ts), h)}

def SI.plain_tag(+tg: U32) -> Bool:
  Bool.not(U32.is_eq(tg, Mc.T.ref())) && Bool.not(U32.is_eq(tg, Mc.K.free()))

def si.cell_pair.same_nr(+c: Cr.Cir.Cell, +ts: List<&2, Bk.Term>, +meta: Mc.Img.Trie,
  +hnt: {SI.plain_tag(U32.and(Cr.Cir.Cell.get(0n, c), 63)) == True{} : Bool}) ->
  SI.CellPair<c, c, ts, meta>:
  +tg = U32.and(Cr.Cir.Cell.get(0n, c), 63)
  +nr = Bool.not(U32.is_eq(tg, Mc.T.ref()))
  +nf = Bool.not(U32.is_eq(tg, Mc.K.free()))
  si.cell_pair.same(c, ts, meta,
    K.bool.not_t(U32.is_eq(tg, Mc.K.free()), K.bool.and_r(nr, nf, hnt)),
    K.bool.or_l(nr, U32.is_zero(Cr.Cir.Cell.get(3n, c)), K.bool.and_l(nr, nf, hnt)))

def si.cell_pair.ref(+f2: U32, +p0: U32, +k: List<&2, Word(8n)>, +tail: List<&2, Bk.Term>, +meta: Mc.Img.Trie,
  +hlow: {U32.and(Mc.Img.trie.find(meta, k), 255) == p0 : U32}) ->
  SI.CellPair<Cr.Cir.Cell{1025, 0, f2, p0}, Cr.Cir.Cell{1025, 0, f2, Mc.Img.trie.find(meta, k)}, Con{Bk.Term.Ref{k}, tail}, meta>:
  SI.CellPair{{==}, {==}, {==}, {==},
    Equal.cong(U32, Cr.Cir.Cell, z => Cr.Cir.Cell{1025, 0, f2, z}, U32.and(Mc.Img.trie.find(meta, k), 255), p0, hlow),
    K.bool.or_r(U32.is_zero(Mc.Img.trie.find(meta, k)), U32.is_eq(Mc.Img.trie.find(meta, k), Mc.Img.trie.find(meta, k)),
      IP.img.u32.eq_refl(Mc.Img.trie.find(meta, k)))}

# Prefix ListRel (all 307 prefix cells are identical and have Tg != 1 or f3 == 0)
def si.labels.list_rel(n: Nat, +i: U32, +r0: List<&2, Cr.Cir.Cell>, +r1: List<&2, Cr.Cir.Cell>,
  +ts: List<&2, Bk.Term>, +meta: Mc.Img.Trie,
  +hr: SI.ListRel(r0, r1, IP.st.Drop(Bk.Term, n, ts), meta)) ->
  SI.ListRel(Mc.Img.labels(n, i, r0), Mc.Img.labels(n, i, r1), ts, meta):
  match n:
    case 0n:
      hr
    case 1n+p:
      SI.And{si.cell_pair.same(Cr.Cir.Cell{1549, 0, i, 0}, ts, meta, {==}, {==}),
        si.labels.list_rel(p, U32.inc(i), r0, r1, List.tail(&2, Bk.Term, ts), meta, hr)}

def si.bytes.list_rel(n: Nat, +i: U32, +r0: List<&2, Cr.Cir.Cell>, +r1: List<&2, Cr.Cir.Cell>,
  +ts: List<&2, Bk.Term>, +meta: Mc.Img.Trie,
  +hr: SI.ListRel(r0, r1, IP.st.Drop(Bk.Term, n, ts), meta)) ->
  SI.ListRel(Mc.Img.bytes(n, i, r0), Mc.Img.bytes(n, i, r1), ts, meta):
  match n:
    case 0n:
      hr
    case 1n+p:
      SI.And{si.cell_pair.same(Cr.Cir.Cell{1875, 0, 8, i}, ts, meta, {==}, {==}),
        si.bytes.list_rel(p, U32.inc(i), r0, r1, List.tail(&2, Bk.Term, ts), meta, hr)}

def si.tentry.list_rel(+a: U32, +b: U32, +c: U32, +r0: List<&2, Cr.Cir.Cell>, +r1: List<&2, Cr.Cir.Cell>,
  +ts: List<&2, Bk.Term>, +meta: Mc.Img.Trie,
  +hr: SI.ListRel(r0, r1, List.tail(&2, Bk.Term, ts), meta)) ->
  SI.ListRel(Mc.Img.tentry(a, b, c, r0), Mc.Img.tentry(a, b, c, r1), ts, meta):
  SI.And{si.cell_pair.same(Cr.Cir.Cell{0, a, b, c}, ts, meta, {==}, {==}), hr}

def si.table.list_rel(+r0: List<&2, Cr.Cir.Cell>, +r1: List<&2, Cr.Cir.Cell>,
  +ts: List<&2, Bk.Term>, +meta: Mc.Img.Trie,
  +hr: SI.ListRel(r0, r1, IP.st.Drop(Bk.Term, 25n, ts), meta)) ->
  SI.ListRel(Mc.Img.table(r0), Mc.Img.table(r1), ts, meta):
  +t1 = List.tail(&2, Bk.Term, ts)
  +t2 = List.tail(&2, Bk.Term, t1)
  +t3 = List.tail(&2, Bk.Term, t2)
  +t4 = List.tail(&2, Bk.Term, t3)
  +t5 = List.tail(&2, Bk.Term, t4)
  +t6 = List.tail(&2, Bk.Term, t5)
  +t7 = List.tail(&2, Bk.Term, t6)
  +t8 = List.tail(&2, Bk.Term, t7)
  +t9 = List.tail(&2, Bk.Term, t8)
  +t10 = List.tail(&2, Bk.Term, t9)
  +t11 = List.tail(&2, Bk.Term, t10)
  +t12 = List.tail(&2, Bk.Term, t11)
  +t13 = List.tail(&2, Bk.Term, t12)
  +t14 = List.tail(&2, Bk.Term, t13)
  +t15 = List.tail(&2, Bk.Term, t14)
  +t16 = List.tail(&2, Bk.Term, t15)
  +t17 = List.tail(&2, Bk.Term, t16)
  +t18 = List.tail(&2, Bk.Term, t17)
  +t19 = List.tail(&2, Bk.Term, t18)
  +t20 = List.tail(&2, Bk.Term, t19)
  +t21 = List.tail(&2, Bk.Term, t20)
  +t22 = List.tail(&2, Bk.Term, t21)
  +t23 = List.tail(&2, Bk.Term, t22)
  +t24 = List.tail(&2, Bk.Term, t23)
  SI.And{si.cell_pair.same(Cr.Cir.Cell{0, 0, 0, 0}, ts, meta, {==}, {==}),
  SI.And{si.cell_pair.same(Cr.Cir.Cell{0, 0, 0, 0}, t1, meta, {==}, {==}),
  SI.And{si.cell_pair.same(Cr.Cir.Cell{0, 3, 0, 0}, t2, meta, {==}, {==}),
  SI.And{si.cell_pair.same(Cr.Cir.Cell{0, 3, 4, 0}, t3, meta, {==}, {==}),
  SI.And{si.cell_pair.same(Cr.Cir.Cell{0, 1, 0, 1}, t4, meta, {==}, {==}),
  SI.And{si.cell_pair.same(Cr.Cir.Cell{0, 3, 0, 0}, t5, meta, {==}, {==}),
  SI.And{si.cell_pair.same(Cr.Cir.Cell{0, 3, 4, 1}, t6, meta, {==}, {==}),
  SI.And{si.cell_pair.same(Cr.Cir.Cell{0, 1, 1, 1}, t7, meta, {==}, {==}),
  SI.And{si.cell_pair.same(Cr.Cir.Cell{0, 3, 0, 0}, t8, meta, {==}, {==}),
  SI.And{si.cell_pair.same(Cr.Cir.Cell{0, 3, 4, 1}, t9, meta, {==}, {==}),
  SI.And{si.cell_pair.same(Cr.Cir.Cell{0, 3, 0, 0}, t10, meta, {==}, {==}),
  SI.And{si.cell_pair.same(Cr.Cir.Cell{0, 1, 0, 1}, t11, meta, {==}, {==}),
  SI.And{si.cell_pair.same(Cr.Cir.Cell{0, 0, 0, 1}, t12, meta, {==}, {==}),
  SI.And{si.cell_pair.same(Cr.Cir.Cell{0, 0, 0, 1}, t13, meta, {==}, {==}),
  SI.And{si.cell_pair.same(Cr.Cir.Cell{0, 2, 0, 1}, t14, meta, {==}, {==}),
  SI.And{si.cell_pair.same(Cr.Cir.Cell{0, 0, 0, 1}, t15, meta, {==}, {==}),
  SI.And{si.cell_pair.same(Cr.Cir.Cell{0, 3, 0, 1}, t16, meta, {==}, {==}),
  SI.And{si.cell_pair.same(Cr.Cir.Cell{0, 0, 0, 1}, t17, meta, {==}, {==}),
  SI.And{si.cell_pair.same(Cr.Cir.Cell{0, 3, 0, 0}, t18, meta, {==}, {==}),
  SI.And{si.cell_pair.same(Cr.Cir.Cell{0, 0, 0, 1}, t19, meta, {==}, {==}),
  SI.And{si.cell_pair.same(Cr.Cir.Cell{0, 0, 0, 1}, t20, meta, {==}, {==}),
  SI.And{si.cell_pair.same(Cr.Cir.Cell{0, 0, 0, 1}, t21, meta, {==}, {==}),
  SI.And{si.cell_pair.same(Cr.Cir.Cell{0, 3, 0, 1}, t22, meta, {==}, {==}),
  SI.And{si.cell_pair.same(Cr.Cir.Cell{0, 3, 0, 0}, t23, meta, {==}, {==}),
  SI.And{si.cell_pair.same(Cr.Cir.Cell{0, 3, 2, 0}, t24, meta, {==}, {==}), hr}}}}}}}}}}}}}}}}}}}}}}}}}

def si.drop.add(a: Nat, +b: Nat, -A: Data, +xs: List<&2, A>) ->
  {IP.st.Drop(A, Nat.add(a, b), xs) == IP.st.Drop(A, b, IP.st.Drop(A, a, xs)) : List<&2, A>}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      si.drop.add(p, b, A, List.tail(&2, A, xs))

def si.prefix.list_rel(+main: U32, +r0: List<&2, Cr.Cir.Cell>, +r1: List<&2, Cr.Cir.Cell>,
  +ts: List<&2, Bk.Term>, +meta: Mc.Img.Trie,
  +hr: SI.ListRel(r0, r1, IP.st.Drop(Bk.Term, 307n, ts), meta)) ->
  SI.ListRel(Mc.Img.prefix(main, r0), Mc.Img.prefix(main, r1), ts, meta):
  +t17 = IP.st.Drop(Bk.Term, 17n, ts)
  +t18 = List.tail(&2, Bk.Term, t17)
  +t19 = List.tail(&2, Bk.Term, t18)
  +t20 = List.tail(&2, Bk.Term, t19)
  +t21 = List.tail(&2, Bk.Term, t20)
  +t22 = List.tail(&2, Bk.Term, t21)
  +t23 = List.tail(&2, Bk.Term, t22)
  +t24 = List.tail(&2, Bk.Term, t23)
  +t25 = List.tail(&2, Bk.Term, t24)
  +t26 = List.tail(&2, Bk.Term, t25)
  +t282 = IP.st.Drop(Bk.Term, 256n, t26)
  +e282 : {IP.st.Drop(Bk.Term, 307n, ts) == IP.st.Drop(Bk.Term, 25n, t282) : List<&2, Bk.Term>} =
    Equal.trans(List<&2, Bk.Term>, IP.st.Drop(Bk.Term, 307n, ts), IP.st.Drop(Bk.Term, 290n, t17), IP.st.Drop(Bk.Term, 25n, t282),
      si.drop.add(17n, 290n, Bk.Term, ts),
      si.drop.add(256n, 25n, Bk.Term, t26))
  +hr2 : SI.ListRel(r0, r1, IP.st.Drop(Bk.Term, 25n, t282), meta) =
    (%e282 : SI.ListRel(r0, r1, _, meta); hr)
  +tail0 = Mc.Img.pair(Mc.I.lab(Mc.N.nil()), Mc.I.lab(Mc.N.unit()),
    Mc.Img.pair(Mc.I.lab(Mc.N.true()), Mc.I.lab(Mc.N.unit()),
    Mc.Img.pair(Mc.I.lab(Mc.N.false()), Mc.I.lab(Mc.N.unit()),
    Mc.Img.cell(1875, 0, 0,
    Mc.Img.cell(1877, 0, 0,
    Mc.Img.pair(Mc.I.lab(Mc.N.lt()), Mc.I.lab(Mc.N.unit()),
    Mc.Img.pair(Mc.I.lab(Mc.N.eq()), Mc.I.lab(Mc.N.unit()),
    Mc.Img.pair(Mc.I.lab(Mc.N.gt()), Mc.I.lab(Mc.N.unit()),
    Mc.Img.cell(1025, main, 0, Mc.Img.bytes(256n, 0, Mc.Img.table(r0)))))))))))
  +tail1 = Mc.Img.pair(Mc.I.lab(Mc.N.nil()), Mc.I.lab(Mc.N.unit()),
    Mc.Img.pair(Mc.I.lab(Mc.N.true()), Mc.I.lab(Mc.N.unit()),
    Mc.Img.pair(Mc.I.lab(Mc.N.false()), Mc.I.lab(Mc.N.unit()),
    Mc.Img.cell(1875, 0, 0,
    Mc.Img.cell(1877, 0, 0,
    Mc.Img.pair(Mc.I.lab(Mc.N.lt()), Mc.I.lab(Mc.N.unit()),
    Mc.Img.pair(Mc.I.lab(Mc.N.eq()), Mc.I.lab(Mc.N.unit()),
    Mc.Img.pair(Mc.I.lab(Mc.N.gt()), Mc.I.lab(Mc.N.unit()),
    Mc.Img.cell(1025, main, 0, Mc.Img.bytes(256n, 0, Mc.Img.table(r1)))))))))))
  si.labels.list_rel(17n, 0, tail0, tail1, ts, meta,
    SI.And{si.cell_pair.same(Cr.Cir.Cell{1866, 0, Mc.I.lab(Mc.N.nil()), Mc.I.lab(Mc.N.unit())}, t17, meta, {==}, {==}),
    SI.And{si.cell_pair.same(Cr.Cir.Cell{1866, 0, Mc.I.lab(Mc.N.true()), Mc.I.lab(Mc.N.unit())}, t18, meta, {==}, {==}),
    SI.And{si.cell_pair.same(Cr.Cir.Cell{1866, 0, Mc.I.lab(Mc.N.false()), Mc.I.lab(Mc.N.unit())}, t19, meta, {==}, {==}),
    SI.And{si.cell_pair.same(Cr.Cir.Cell{1875, 0, 0, 0}, t20, meta, {==}, {==}),
    SI.And{si.cell_pair.same(Cr.Cir.Cell{1877, 0, 0, 0}, t21, meta, {==}, {==}),
    SI.And{si.cell_pair.same(Cr.Cir.Cell{1866, 0, Mc.I.lab(Mc.N.lt()), Mc.I.lab(Mc.N.unit())}, t22, meta, {==}, {==}),
    SI.And{si.cell_pair.same(Cr.Cir.Cell{1866, 0, Mc.I.lab(Mc.N.eq()), Mc.I.lab(Mc.N.unit())}, t23, meta, {==}, {==}),
    SI.And{si.cell_pair.same(Cr.Cir.Cell{1866, 0, Mc.I.lab(Mc.N.gt()), Mc.I.lab(Mc.N.unit())}, t24, meta, {==}, {==}),
    SI.And{si.cell_pair.same(Cr.Cir.Cell{1025, 0, main, 0}, t25, meta, {==}, {==}),
    si.bytes.list_rel(256n, 0, Mc.Img.table(r0), Mc.Img.table(r1), t26, meta,
    si.table.list_rel(r0, r1, t282, meta, hr2))}}}}}}}}})

# Header / fold non-Ref helpers for Mc.Img.go
def si.flags.lo0(v: Bool, d: Bool) -> {U32.and(Mc.Img.flags(v, d), 63) == 0 : U32}:
  match v d:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def si.header.tg(+tg: U32, +q: U32, +fl: U32, +fv: U32,
  +hfl: {U32.and(fl, 63) == 0 : U32}) ->
  {U32.and(Mc.Img.header(tg, q, fl, fv), 63) == U32.and(tg, 63) : U32}:
  Equal.trans(U32, U32.and(Mc.Img.header(tg, q, fl, fv), 63),
    U32.and(U32.or(U32.or(tg, U32.shln(q, 6n)), fl), 63), U32.and(tg, 63),
    CPf.u32.and_or_zero_r(U32.or(U32.or(tg, U32.shln(q, 6n)), fl), U32.shln(fv, 13n), 63,
      CPf.u32.and_shl_zero(fv, 13n, 63, {==})),
    Equal.trans(U32, U32.and(U32.or(U32.or(tg, U32.shln(q, 6n)), fl), 63),
      U32.and(U32.or(tg, U32.shln(q, 6n)), 63), U32.and(tg, 63),
      CPf.u32.and_or_zero_r(U32.or(tg, U32.shln(q, 6n)), fl, 63, hfl),
      CPf.u32.and_or_zero_r(tg, U32.shln(q, 6n), 63,
        CPf.u32.and_shl_zero(q, 6n, 63, {==}))))

def si.header.not_ref(+tg: U32, +q: U32, +fl: U32, +fv: U32,
  +hfl: {U32.and(fl, 63) == 0 : U32},
  +htg: {SI.plain_tag(U32.and(tg, 63)) == True{} : Bool}) ->
  {SI.plain_tag(U32.and(Mc.Img.header(tg, q, fl, fv), 63)) == True{} : Bool}:
  %Equal.sym(U32, U32.and(Mc.Img.header(tg, q, fl, fv), 63), U32.and(tg, 63), si.header.tg(tg, q, fl, fv, hfl)) :
    {SI.plain_tag(_) == True{} : Bool}
  htg

def si.and.elim(-A: Data, -B: Data, -G: Type, p: SI.And<A, B>, k: @+a:A -> @+b:B -> G) -> G:
  match p:
    case SI.And{+a, +b}:
      k(a, b)

def si.fold.not_ref.go(+t: Bk.Term, +cell: Cr.Cir.Cell, r: IP.st.FoldRes<t, cell>) ->
  {SI.plain_tag(U32.and(Cr.Cir.Cell.get(0n, cell), 63)) == True{} : Bool}:
  match r:
    case IP.st.FoldRes.word{+w, +v, ec, _, _}:
      %Equal.sym(Cr.Cir.Cell, cell, Cr.Cir.Cell{1875, 0, w, v}, ec) :
        {SI.plain_tag(U32.and(Cr.Cir.Cell.get(0n, _), 63)) == True{} : Bool}
      {==}
    case IP.st.FoldRes.u32{+v, ec, _}:
      %Equal.sym(Cr.Cir.Cell, cell, Cr.Cir.Cell{1876, 0, v, 0}, ec) :
        {SI.plain_tag(U32.and(Cr.Cir.Cell.get(0n, _), 63)) == True{} : Bool}
      {==}
    case IP.st.FoldRes.nat{+n, ec, _}:
      %Equal.sym(Cr.Cir.Cell, cell, Cr.Cir.Cell{1877, 0, n, 0}, ec) :
        {SI.plain_tag(U32.and(Cr.Cir.Cell.get(0n, _), 63)) == True{} : Bool}
      {==}

def si.fold.not_ref(+t: Bk.Term, +cell: Cr.Cir.Cell, +hf: {Mc.Img.fold(t) == Some{cell} : Maybe<&2, Cr.Cir.Cell>}) ->
  {SI.plain_tag(U32.and(Cr.Cir.Cell.get(0n, cell), 63)) == True{} : Bool}:
  si.fold.not_ref.go(t, cell, IP.st.fold.ok(t, cell, hf))

# Structural relation between Mc.Img.go(..., prims, ...) and Mc.Img.go(..., meta, ...)
type SI.OutEq<+o0: Mc.Img.Out, +o1: Mc.Img.Out> is Data:
  SI.OutEq{
    +at: {Mc.Img.Out.at(o1) == Mc.Img.Out.at(o0) : U32},
    +fv: {Mc.Img.Out.fv(o1) == Mc.Img.Out.fv(o0) : U32},
    +vl: {Mc.Img.Out.value(o1) == Mc.Img.Out.value(o0) : Bool},
    +dt: {Mc.Img.Out.data(o1) == Mc.Img.Out.data(o0) : Bool}
  }

def si.out_eq.elim(+o0: Mc.Img.Out, +o1: Mc.Img.Out, -G: Type, p: SI.OutEq<o0, o1>,
  k: @+eat:{Mc.Img.Out.at(o1) == Mc.Img.Out.at(o0) : U32} ->
     @+efv:{Mc.Img.Out.fv(o1) == Mc.Img.Out.fv(o0) : U32} ->
     @+evl:{Mc.Img.Out.value(o1) == Mc.Img.Out.value(o0) : Bool} ->
     @+edt:{Mc.Img.Out.data(o1) == Mc.Img.Out.data(o0) : Bool} -> G) -> G:
  match p:
    case SI.OutEq{+eat, +efv, +evl, +edt}:
      k(eat, efv, evl, edt)

def si.go.rel.elim(+o0: Mc.Img.Out, +o1: Mc.Img.Out, +ts: List<&2, Bk.Term>, +meta: Mc.Img.Trie, -G: Type,
  p: SI.And<SI.OutEq<o0, o1>, SI.ListRel(Mc.Img.Out.cells(o0), Mc.Img.Out.cells(o1), ts, meta)>,
  k: @+eat:{Mc.Img.Out.at(o1) == Mc.Img.Out.at(o0) : U32} ->
     @+efv:{Mc.Img.Out.fv(o1) == Mc.Img.Out.fv(o0) : U32} ->
     @+evl:{Mc.Img.Out.value(o1) == Mc.Img.Out.value(o0) : Bool} ->
     @+edt:{Mc.Img.Out.data(o1) == Mc.Img.Out.data(o0) : Bool} ->
     @+hlr:SI.ListRel(Mc.Img.Out.cells(o0), Mc.Img.Out.cells(o1), ts, meta) -> G) -> G:
  match p:
    case SI.And{oe, +hlr}:
      si.out_eq.elim(o0, o1, G, oe, +eat => +efv => +evl => +edt => k(eat, efv, evl, edt, hlr))

def si.go.rel.mk_node(
  +at0: U32, +at1: U32, +tg: U32, +q: U32, +fl0: U32, +fl1: U32,
  +fv0: U32, +fv1: U32, +f20: U32, +f21: U32, +f30: U32, +f31: U32,
  +vl0: Bool, +vl1: Bool, +dt0: Bool, +dt1: Bool,
  +cs0: List<&2, Cr.Cir.Cell>, +cs1: List<&2, Cr.Cir.Cell>,
  +hd: Bk.Term, +tail: List<&2, Bk.Term>, +meta: Mc.Img.Trie,
  +eat: {at1 == at0 : U32}, +efl: {fl1 == fl0 : U32}, +efv: {fv1 == fv0 : U32},
  +ef2: {f21 == f20 : U32}, +ef3: {f31 == f30 : U32},
  +evl: {vl1 == vl0 : Bool}, +edt: {dt1 == dt0 : Bool},
  +hfl: {U32.and(fl0, 63) == 0 : U32},
  +htg: {SI.plain_tag(U32.and(tg, 63)) == True{} : Bool},
  +hcs: SI.ListRel(cs0, cs1, tail, meta)
) -> SI.And<SI.OutEq<Mc.Img.node(at0, tg, q, fl0, fv0, f20, f30, vl0, dt0, cs0),
                     Mc.Img.node(at1, tg, q, fl1, fv1, f21, f31, vl1, dt1, cs1)>,
            SI.ListRel(Mc.Img.Out.cells(Mc.Img.node(at0, tg, q, fl0, fv0, f20, f30, vl0, dt0, cs0)),
                       Mc.Img.Out.cells(Mc.Img.node(at1, tg, q, fl1, fv1, f21, f31, vl1, dt1, cs1)),
                       Con{hd, tail}, meta)>:
  %Equal.sym(U32, at1, at0, eat) :
    SI.And<SI.OutEq<Mc.Img.node(at0, tg, q, fl0, fv0, f20, f30, vl0, dt0, cs0), Mc.Img.node(_, tg, q, fl1, fv1, f21, f31, vl1, dt1, cs1)>,
      SI.ListRel(Mc.Img.cell(Mc.Img.header(tg, q, fl0, fv0), f20, f30, cs0), Mc.Img.cell(Mc.Img.header(tg, q, fl1, fv1), f21, f31, cs1), Con{hd, tail}, meta)>
  %Equal.sym(U32, fl1, fl0, efl) :
    SI.And<SI.OutEq<Mc.Img.node(at0, tg, q, fl0, fv0, f20, f30, vl0, dt0, cs0), Mc.Img.node(at0, tg, q, _, fv1, f21, f31, vl1, dt1, cs1)>,
      SI.ListRel(Mc.Img.cell(Mc.Img.header(tg, q, fl0, fv0), f20, f30, cs0), Mc.Img.cell(Mc.Img.header(tg, q, _, fv1), f21, f31, cs1), Con{hd, tail}, meta)>
  %Equal.sym(U32, fv1, fv0, efv) :
    SI.And<SI.OutEq<Mc.Img.node(at0, tg, q, fl0, fv0, f20, f30, vl0, dt0, cs0), Mc.Img.node(at0, tg, q, fl0, _, f21, f31, vl1, dt1, cs1)>,
      SI.ListRel(Mc.Img.cell(Mc.Img.header(tg, q, fl0, fv0), f20, f30, cs0), Mc.Img.cell(Mc.Img.header(tg, q, fl0, _), f21, f31, cs1), Con{hd, tail}, meta)>
  %Equal.sym(U32, f21, f20, ef2) :
    SI.And<SI.OutEq<Mc.Img.node(at0, tg, q, fl0, fv0, f20, f30, vl0, dt0, cs0), Mc.Img.node(at0, tg, q, fl0, fv0, _, f31, vl1, dt1, cs1)>,
      SI.ListRel(Mc.Img.cell(Mc.Img.header(tg, q, fl0, fv0), f20, f30, cs0), Mc.Img.cell(Mc.Img.header(tg, q, fl0, fv0), _, f31, cs1), Con{hd, tail}, meta)>
  %Equal.sym(U32, f31, f30, ef3) :
    SI.And<SI.OutEq<Mc.Img.node(at0, tg, q, fl0, fv0, f20, f30, vl0, dt0, cs0), Mc.Img.node(at0, tg, q, fl0, fv0, f20, _, vl1, dt1, cs1)>,
      SI.ListRel(Mc.Img.cell(Mc.Img.header(tg, q, fl0, fv0), f20, f30, cs0), Mc.Img.cell(Mc.Img.header(tg, q, fl0, fv0), f20, _, cs1), Con{hd, tail}, meta)>
  %Equal.sym(Bool, vl1, vl0, evl) :
    SI.And<SI.OutEq<Mc.Img.node(at0, tg, q, fl0, fv0, f20, f30, vl0, dt0, cs0), Mc.Img.node(at0, tg, q, fl0, fv0, f20, f30, _, dt1, cs1)>,
      SI.ListRel(Mc.Img.cell(Mc.Img.header(tg, q, fl0, fv0), f20, f30, cs0), Mc.Img.cell(Mc.Img.header(tg, q, fl0, fv0), f20, f30, cs1), Con{hd, tail}, meta)>
  %Equal.sym(Bool, dt1, dt0, edt) :
    SI.And<SI.OutEq<Mc.Img.node(at0, tg, q, fl0, fv0, f20, f30, vl0, dt0, cs0), Mc.Img.node(at0, tg, q, fl0, fv0, f20, f30, vl0, _, cs1)>,
      SI.ListRel(Mc.Img.cell(Mc.Img.header(tg, q, fl0, fv0), f20, f30, cs0), Mc.Img.cell(Mc.Img.header(tg, q, fl0, fv0), f20, f30, cs1), Con{hd, tail}, meta)>
  SI.And{SI.OutEq{{==}, {==}, {==}, {==}},
    SI.And{si.cell_pair.same_nr(Cr.Cir.Cell{Mc.Img.header(tg, q, fl0, fv0), 0, f20, f30},
      Con{hd, tail}, meta, si.header.not_ref(tg, q, fl0, fv0, hfl, htg)), hcs}}

def si.go.rel.mk_cell(
  +tg: U32, +fv0: U32, +fv1: U32, +f20: U32, +f21: U32, +f30: U32, +f31: U32,
  +cs0: List<&2, Cr.Cir.Cell>, +cs1: List<&2, Cr.Cir.Cell>,
  +hd: Bk.Term, +tail: List<&2, Bk.Term>, +meta: Mc.Img.Trie,
  +efv: {fv1 == fv0 : U32}, +ef2: {f21 == f20 : U32}, +ef3: {f31 == f30 : U32},
  +htg: {SI.plain_tag(U32.and(tg, 63)) == True{} : Bool},
  +hcs: SI.ListRel(cs0, cs1, tail, meta)
) -> SI.ListRel(Mc.Img.cell(Mc.Img.header(tg, 0, 1024, fv0), f20, f30, cs0),
                Mc.Img.cell(Mc.Img.header(tg, 0, 1024, fv1), f21, f31, cs1), Con{hd, tail}, meta):
  %Equal.sym(U32, fv1, fv0, efv) :
    SI.ListRel(Mc.Img.cell(Mc.Img.header(tg, 0, 1024, fv0), f20, f30, cs0), Mc.Img.cell(Mc.Img.header(tg, 0, 1024, _), f21, f31, cs1), Con{hd, tail}, meta)
  %Equal.sym(U32, f21, f20, ef2) :
    SI.ListRel(Mc.Img.cell(Mc.Img.header(tg, 0, 1024, fv0), f20, f30, cs0), Mc.Img.cell(Mc.Img.header(tg, 0, 1024, fv0), _, f31, cs1), Con{hd, tail}, meta)
  %Equal.sym(U32, f31, f30, ef3) :
    SI.ListRel(Mc.Img.cell(Mc.Img.header(tg, 0, 1024, fv0), f20, f30, cs0), Mc.Img.cell(Mc.Img.header(tg, 0, 1024, fv0), f20, _, cs1), Con{hd, tail}, meta)
  SI.And{si.cell_pair.same_nr(Cr.Cir.Cell{Mc.Img.header(tg, 0, 1024, fv0), 0, f20, f30},
    Con{hd, tail}, meta, si.header.not_ref(tg, 0, 1024, fv0, {==}, htg)), hcs}

def si.cong2(-A: Data, -B: Data, -C: Data, f: A -> B -> C, +a1: A, +a0: A, +b1: B, +b0: B,
  +ea: {a1 == a0 : A}, +eb: {b1 == b0 : B}) -> {f(a1, b1) == f(a0, b0) : C}:
  %Equal.sym(A, a1, a0, ea) : {f(_, b1) == f(a0, b0) : C}
  %Equal.sym(B, b1, b0, eb) : {f(a0, _) == f(a0, b0) : C}
  {==}

def si.go.rel.tup(
  m: Maybe<&2, Cr.Cir.Cell>, +t: Bk.Term, +a: Bk.Term, +b: Bk.Term, +upto0: U32, +upto1: U32, +eu: {upto1 == upto0 : U32},
  +acc0: List<&2, Cr.Cir.Cell>, +acc1: List<&2, Cr.Cir.Cell>, +tail: List<&2, Bk.Term>, +meta: Mc.Img.Trie,
  +em: {Mc.Img.fold(t) == m : Maybe<&2, Cr.Cir.Cell>},
  +hacc: SI.ListRel(acc0, acc1, tail, meta),
  -f0: List<&2, Cr.Cir.Cell> -> Mc.Img.Out,
  -f1: List<&2, Cr.Cir.Cell> -> Mc.Img.Out,
  +hnone: SI.And<SI.OutEq<f0(acc0), f1(acc1)>, SI.ListRel(Mc.Img.Out.cells(f0(acc0)), Mc.Img.Out.cells(f1(acc1)), Con{t, I.Cx.pre(a, I.Cx.pre(b, tail))}, meta)>
) -> SI.And<SI.OutEq<Mc.Img.go.tup(m, upto0, acc0, f0), Mc.Img.go.tup(m, upto1, acc1, f1)>,
            SI.ListRel(Mc.Img.Out.cells(Mc.Img.go.tup(m, upto0, acc0, f0)), Mc.Img.Out.cells(Mc.Img.go.tup(m, upto1, acc1, f1)),
              I.Cx.pre.tup(m, t, tail, ac => Con{t, I.Cx.pre(a, I.Cx.pre(b, ac))}), meta)>:
  match m:
    case Some{+cell}:
      SI.And{SI.OutEq{Equal.cong(U32, U32, z => U32.sub(z, 1), upto1, upto0, eu), {==}, {==}, {==}},
        SI.And{si.cell_pair.same_nr(cell, Con{t, tail}, meta, si.fold.not_ref(t, cell, em)), hacc}}
    case None{}:
      hnone

def SI.GoR(+ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +prims: Mc.Img.Trie, +meta: Mc.Img.Trie,
  +upto0: U32, +upto1: U32, +acc0: List<&2, Cr.Cir.Cell>, +acc1: List<&2, Cr.Cir.Cell>,
  +tail: List<&2, Bk.Term>, +t: Bk.Term) -> Data:
  SI.And<SI.OutEq<Mc.Img.go(t, ids, refs, prims, upto0, acc0), Mc.Img.go(t, ids, refs, meta, upto1, acc1)>,
    SI.ListRel(Mc.Img.Out.cells(Mc.Img.go(t, ids, refs, prims, upto0, acc0)),
      Mc.Img.Out.cells(Mc.Img.go(t, ids, refs, meta, upto1, acc1)), I.Cx.pre(t, tail), meta)>

def si.go.rel(
  t: Bk.Term, +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +prims: Mc.Img.Trie, +meta: Mc.Img.Trie,
  +hlow: SI.MetaLow(prims, meta),
  +upto0: U32, +upto1: U32, +eu: {upto1 == upto0 : U32},
  +acc0: List<&2, Cr.Cir.Cell>, +acc1: List<&2, Cr.Cir.Cell>, +tail: List<&2, Bk.Term>,
  +hacc: SI.ListRel(acc0, acc1, tail, meta)
) -> SI.And<SI.OutEq<Mc.Img.go(t, ids, refs, prims, upto0, acc0), Mc.Img.go(t, ids, refs, meta, upto1, acc1)>,
            SI.ListRel(Mc.Img.Out.cells(Mc.Img.go(t, ids, refs, prims, upto0, acc0)),
              Mc.Img.Out.cells(Mc.Img.go(t, ids, refs, meta, upto1, acc1)), I.Cx.pre(t, tail), meta)>:
  match t:
    case Bk.Term.Var{+i}:
      +u = U32.from_nat(i)
      +fv = Bool.pick(U32, U32.is_lt(u, 524286), U32.inc(u), 524287)
      SI.And{SI.OutEq{Equal.cong(U32, U32, z => U32.sub(z, 1), upto1, upto0, eu), {==}, {==}, {==}},
        SI.And{si.cell_pair.same_nr(Cr.Cir.Cell{Mc.Img.header(Mc.T.var(), 0, 1024, fv), 0, u, 0},
          Con{Bk.Term.Var{i}, tail}, meta, si.header.not_ref(Mc.T.var(), 0, 1024, fv, {==}, {==})), hacc}}
    case Bk.Term.Ref{+k}:
      SI.And{SI.OutEq{Equal.cong(U32, U32, z => U32.sub(z, 1), upto1, upto0, eu), {==}, {==}, {==}},
        SI.And{si.cell_pair.ref(Mc.Img.trie.find(refs, k), Mc.Img.trie.find(prims, k), k, tail, meta, si.metalow.at(prims, meta, hlow, k)), hacc}}
    case Bk.Term.Ann{+x, +y}:
      +oy0 = Mc.Img.go(y, ids, refs, prims, upto0, acc0)
      +oy1 = Mc.Img.go(y, ids, refs, meta, upto1, acc1)
      si.go.rel.elim(oy0, oy1, I.Cx.pre(y, tail), meta, SI.GoR(ids, refs, prims, meta, upto0, upto1, acc0, acc1, tail, Bk.Term.Ann{x, y}) , si.go.rel(y, ids, refs, prims, meta, hlow, upto0, upto1, eu, acc0, acc1, tail, hacc),
        +ey_at => +ey_fv => +_ => +_ => +hry =>
          +ox0 = Mc.Img.go(x, ids, refs, prims, Mc.Img.Out.at(oy0), Mc.Img.Out.cells(oy0))
          +ox1 = Mc.Img.go(x, ids, refs, meta, Mc.Img.Out.at(oy1), Mc.Img.Out.cells(oy1))
          si.go.rel.elim(ox0, ox1, I.Cx.pre(x, I.Cx.pre(y, tail)), meta, SI.GoR(ids, refs, prims, meta, upto0, upto1, acc0, acc1, tail, Bk.Term.Ann{x, y}) ,
            si.go.rel(x, ids, refs, prims, meta, hlow, Mc.Img.Out.at(oy0), Mc.Img.Out.at(oy1), ey_at, Mc.Img.Out.cells(oy0), Mc.Img.Out.cells(oy1), I.Cx.pre(y, tail), hry),
            +ex_at => +ex_fv => +_ => +_ => +hrx =>
              si.go.rel.mk_node(U32.sub(Mc.Img.Out.at(ox0), 1), U32.sub(Mc.Img.Out.at(ox1), 1), Mc.T.ann(), 0, 1024, 1024,
                U32.max(Mc.Img.Out.fv(ox0), Mc.Img.Out.fv(oy0)), U32.max(Mc.Img.Out.fv(ox1), Mc.Img.Out.fv(oy1)),
                Mc.Img.Out.at(ox0), Mc.Img.Out.at(ox1), Mc.Img.Out.at(oy0), Mc.Img.Out.at(oy1), False{}, False{}, False{}, False{},
                Mc.Img.Out.cells(ox0), Mc.Img.Out.cells(ox1), Bk.Term.Ann{x, y}, I.Cx.pre(x, I.Cx.pre(y, tail)), meta,
                Equal.cong(U32, U32, z => U32.sub(z, 1), Mc.Img.Out.at(ox1), Mc.Img.Out.at(ox0), ex_at), {==},
                si.cong2(U32, U32, U32, U32.max, Mc.Img.Out.fv(ox1), Mc.Img.Out.fv(ox0), Mc.Img.Out.fv(oy1), Mc.Img.Out.fv(oy0), ex_fv, ey_fv),
                ex_at, ey_at, {==}, {==}, {==}, {==}, hrx)))
    case Bk.Term.Let{+q, +v, +f}:
      +of0 = Mc.Img.go(f, ids, refs, prims, upto0, acc0)
      +of1 = Mc.Img.go(f, ids, refs, meta, upto1, acc1)
      si.go.rel.elim(of0, of1, I.Cx.pre(f, tail), meta, SI.GoR(ids, refs, prims, meta, upto0, upto1, acc0, acc1, tail, Bk.Term.Let{q, v, f}) , si.go.rel(f, ids, refs, prims, meta, hlow, upto0, upto1, eu, acc0, acc1, tail, hacc),
        +ef_at => +ef_fv => +_ => +_ => +hrf =>
          +ov0 = Mc.Img.go(v, ids, refs, prims, Mc.Img.Out.at(of0), Mc.Img.Out.cells(of0))
          +ov1 = Mc.Img.go(v, ids, refs, meta, Mc.Img.Out.at(of1), Mc.Img.Out.cells(of1))
          si.go.rel.elim(ov0, ov1, I.Cx.pre(v, I.Cx.pre(f, tail)), meta, SI.GoR(ids, refs, prims, meta, upto0, upto1, acc0, acc1, tail, Bk.Term.Let{q, v, f}) ,
            si.go.rel(v, ids, refs, prims, meta, hlow, Mc.Img.Out.at(of0), Mc.Img.Out.at(of1), ef_at, Mc.Img.Out.cells(of0), Mc.Img.Out.cells(of1), I.Cx.pre(f, tail), hrf),
            +ev_at => +ev_fv => +_ => +_ => +hrv =>
              si.go.rel.mk_node(U32.sub(Mc.Img.Out.at(ov0), 1), U32.sub(Mc.Img.Out.at(ov1), 1), Mc.T.let(), Mc.Img.quan(q), 1024, 1024,
                U32.max(Mc.Img.Out.fv(ov0), Mc.Img.down(Mc.Img.Out.fv(of0), 1)), U32.max(Mc.Img.Out.fv(ov1), Mc.Img.down(Mc.Img.Out.fv(of1), 1)),
                Mc.Img.Out.at(ov0), Mc.Img.Out.at(ov1), Mc.Img.Out.at(of0), Mc.Img.Out.at(of1), False{}, False{}, False{}, False{},
                Mc.Img.Out.cells(ov0), Mc.Img.Out.cells(ov1), Bk.Term.Let{q, v, f}, I.Cx.pre(v, I.Cx.pre(f, tail)), meta,
                Equal.cong(U32, U32, z => U32.sub(z, 1), Mc.Img.Out.at(ov1), Mc.Img.Out.at(ov0), ev_at), {==},
                si.cong2(U32, U32, U32, U32.max, Mc.Img.Out.fv(ov1), Mc.Img.Out.fv(ov0),
                  Mc.Img.down(Mc.Img.Out.fv(of1), 1), Mc.Img.down(Mc.Img.Out.fv(of0), 1), ev_fv,
                  Equal.cong(U32, U32, z => Mc.Img.down(z, 1), Mc.Img.Out.fv(of1), Mc.Img.Out.fv(of0), ef_fv)),
                ev_at, ef_at, {==}, {==}, {==}, {==}, hrv)))
    case Bk.Term.Typ{+x}:
      +ox0 = Mc.Img.go(x, ids, refs, prims, upto0, acc0)
      +ox1 = Mc.Img.go(x, ids, refs, meta, upto1, acc1)
      si.go.rel.elim(ox0, ox1, I.Cx.pre(x, tail), meta, SI.GoR(ids, refs, prims, meta, upto0, upto1, acc0, acc1, tail, Bk.Term.Typ{x}) , si.go.rel(x, ids, refs, prims, meta, hlow, upto0, upto1, eu, acc0, acc1, tail, hacc),
        +ex_at => +ex_fv => +_ => +_ => +hrx =>
          si.go.rel.mk_node(U32.sub(Mc.Img.Out.at(ox0), 1), U32.sub(Mc.Img.Out.at(ox1), 1), 4, 0, 1024, 1024,
            Mc.Img.Out.fv(ox0), Mc.Img.Out.fv(ox1), Mc.Img.Out.at(ox0), Mc.Img.Out.at(ox1), 0, 0, True{}, True{}, False{}, False{},
            Mc.Img.Out.cells(ox0), Mc.Img.Out.cells(ox1), Bk.Term.Typ{x}, I.Cx.pre(x, tail), meta,
            Equal.cong(U32, U32, z => U32.sub(z, 1), Mc.Img.Out.at(ox1), Mc.Img.Out.at(ox0), ex_at), {==}, ex_fv, ex_at, {==}, {==}, {==}, {==}, {==}, hrx))
    case Bk.Term.Min{+x, +y}:
      +oy0 = Mc.Img.go(y, ids, refs, prims, upto0, acc0)
      +oy1 = Mc.Img.go(y, ids, refs, meta, upto1, acc1)
      si.go.rel.elim(oy0, oy1, I.Cx.pre(y, tail), meta, SI.GoR(ids, refs, prims, meta, upto0, upto1, acc0, acc1, tail, Bk.Term.Min{x, y}) , si.go.rel(y, ids, refs, prims, meta, hlow, upto0, upto1, eu, acc0, acc1, tail, hacc),
        +ey_at => +ey_fv => +_ => +_ => +hry =>
          +ox0 = Mc.Img.go(x, ids, refs, prims, Mc.Img.Out.at(oy0), Mc.Img.Out.cells(oy0))
          +ox1 = Mc.Img.go(x, ids, refs, meta, Mc.Img.Out.at(oy1), Mc.Img.Out.cells(oy1))
          si.go.rel.elim(ox0, ox1, I.Cx.pre(x, I.Cx.pre(y, tail)), meta, SI.GoR(ids, refs, prims, meta, upto0, upto1, acc0, acc1, tail, Bk.Term.Min{x, y}) ,
            si.go.rel(x, ids, refs, prims, meta, hlow, Mc.Img.Out.at(oy0), Mc.Img.Out.at(oy1), ey_at, Mc.Img.Out.cells(oy0), Mc.Img.Out.cells(oy1), I.Cx.pre(y, tail), hry),
            +ex_at => +ex_fv => +_ => +_ => +hrx =>
              si.go.rel.mk_node(U32.sub(Mc.Img.Out.at(ox0), 1), U32.sub(Mc.Img.Out.at(ox1), 1), Mc.T.min(), 0, 1024, 1024,
                U32.max(Mc.Img.Out.fv(ox0), Mc.Img.Out.fv(oy0)), U32.max(Mc.Img.Out.fv(ox1), Mc.Img.Out.fv(oy1)),
                Mc.Img.Out.at(ox0), Mc.Img.Out.at(ox1), Mc.Img.Out.at(oy0), Mc.Img.Out.at(oy1), False{}, False{}, False{}, False{},
                Mc.Img.Out.cells(ox0), Mc.Img.Out.cells(ox1), Bk.Term.Min{x, y}, I.Cx.pre(x, I.Cx.pre(y, tail)), meta,
                Equal.cong(U32, U32, z => U32.sub(z, 1), Mc.Img.Out.at(ox1), Mc.Img.Out.at(ox0), ex_at), {==},
                si.cong2(U32, U32, U32, U32.max, Mc.Img.Out.fv(ox1), Mc.Img.Out.fv(ox0), Mc.Img.Out.fv(oy1), Mc.Img.Out.fv(oy0), ex_fv, ey_fv),
                ex_at, ey_at, {==}, {==}, {==}, {==}, hrx)))
    case Bk.Term.All{+q, +x, +y}:
      +oy0 = Mc.Img.go(y, ids, refs, prims, upto0, acc0)
      +oy1 = Mc.Img.go(y, ids, refs, meta, upto1, acc1)
      si.go.rel.elim(oy0, oy1, I.Cx.pre(y, tail), meta, SI.GoR(ids, refs, prims, meta, upto0, upto1, acc0, acc1, tail, Bk.Term.All{q, x, y}) , si.go.rel(y, ids, refs, prims, meta, hlow, upto0, upto1, eu, acc0, acc1, tail, hacc),
        +ey_at => +ey_fv => +_ => +_ => +hry =>
          +ox0 = Mc.Img.go(x, ids, refs, prims, Mc.Img.Out.at(oy0), Mc.Img.Out.cells(oy0))
          +ox1 = Mc.Img.go(x, ids, refs, meta, Mc.Img.Out.at(oy1), Mc.Img.Out.cells(oy1))
          si.go.rel.elim(ox0, ox1, I.Cx.pre(x, I.Cx.pre(y, tail)), meta, SI.GoR(ids, refs, prims, meta, upto0, upto1, acc0, acc1, tail, Bk.Term.All{q, x, y}) ,
            si.go.rel(x, ids, refs, prims, meta, hlow, Mc.Img.Out.at(oy0), Mc.Img.Out.at(oy1), ey_at, Mc.Img.Out.cells(oy0), Mc.Img.Out.cells(oy1), I.Cx.pre(y, tail), hry),
            +ex_at => +ex_fv => +_ => +_ => +hrx =>
              si.go.rel.mk_node(U32.sub(Mc.Img.Out.at(ox0), 1), U32.sub(Mc.Img.Out.at(ox1), 1), 6, Mc.Img.quan(q), 1024, 1024,
                U32.max(Mc.Img.Out.fv(ox0), Mc.Img.down(Mc.Img.Out.fv(oy0), 1)), U32.max(Mc.Img.Out.fv(ox1), Mc.Img.down(Mc.Img.Out.fv(oy1), 1)),
                Mc.Img.Out.at(ox0), Mc.Img.Out.at(ox1), Mc.Img.Out.at(oy0), Mc.Img.Out.at(oy1), True{}, True{}, False{}, False{},
                Mc.Img.Out.cells(ox0), Mc.Img.Out.cells(ox1), Bk.Term.All{q, x, y}, I.Cx.pre(x, I.Cx.pre(y, tail)), meta,
                Equal.cong(U32, U32, z => U32.sub(z, 1), Mc.Img.Out.at(ox1), Mc.Img.Out.at(ox0), ex_at), {==},
                si.cong2(U32, U32, U32, U32.max, Mc.Img.Out.fv(ox1), Mc.Img.Out.fv(ox0),
                  Mc.Img.down(Mc.Img.Out.fv(oy1), 1), Mc.Img.down(Mc.Img.Out.fv(oy0), 1), ex_fv,
                  Equal.cong(U32, U32, z => Mc.Img.down(z, 1), Mc.Img.Out.fv(oy1), Mc.Img.Out.fv(oy0), ey_fv)),
                ex_at, ey_at, {==}, {==}, {==}, {==}, hrx)))
    case Bk.Term.Lam{+q, +f}:
      +of0 = Mc.Img.go(f, ids, refs, prims, upto0, acc0)
      +of1 = Mc.Img.go(f, ids, refs, meta, upto1, acc1)
      si.go.rel.elim(of0, of1, I.Cx.pre(f, tail), meta, SI.GoR(ids, refs, prims, meta, upto0, upto1, acc0, acc1, tail, Bk.Term.Lam{q, f}) , si.go.rel(f, ids, refs, prims, meta, hlow, upto0, upto1, eu, acc0, acc1, tail, hacc),
        +ef_at => +ef_fv => +_ => +_ => +hrf =>
          si.go.rel.mk_node(U32.sub(Mc.Img.Out.at(of0), 1), U32.sub(Mc.Img.Out.at(of1), 1), Mc.T.lam(), Mc.Img.quan(q), 1024, 1024,
            Mc.Img.down(Mc.Img.Out.fv(of0), 1), Mc.Img.down(Mc.Img.Out.fv(of1), 1), Mc.Img.Out.at(of0), Mc.Img.Out.at(of1), 0, 0, True{}, True{}, False{}, False{},
            Mc.Img.Out.cells(of0), Mc.Img.Out.cells(of1), Bk.Term.Lam{q, f}, I.Cx.pre(f, tail), meta,
            Equal.cong(U32, U32, z => U32.sub(z, 1), Mc.Img.Out.at(of1), Mc.Img.Out.at(of0), ef_at), {==},
            Equal.cong(U32, U32, z => Mc.Img.down(z, 1), Mc.Img.Out.fv(of1), Mc.Img.Out.fv(of0), ef_fv), ef_at, {==}, {==}, {==}, {==}, {==}, hrf))
    case Bk.Term.App{+q, +f, +x}:
      +ox0 = Mc.Img.go(x, ids, refs, prims, upto0, acc0)
      +ox1 = Mc.Img.go(x, ids, refs, meta, upto1, acc1)
      si.go.rel.elim(ox0, ox1, I.Cx.pre(x, tail), meta, SI.GoR(ids, refs, prims, meta, upto0, upto1, acc0, acc1, tail, Bk.Term.App{q, f, x}) , si.go.rel(x, ids, refs, prims, meta, hlow, upto0, upto1, eu, acc0, acc1, tail, hacc),
        +ex_at => +ex_fv => +_ => +_ => +hrx =>
          +of0 = Mc.Img.go(f, ids, refs, prims, Mc.Img.Out.at(ox0), Mc.Img.Out.cells(ox0))
          +of1 = Mc.Img.go(f, ids, refs, meta, Mc.Img.Out.at(ox1), Mc.Img.Out.cells(ox1))
          si.go.rel.elim(of0, of1, I.Cx.pre(f, I.Cx.pre(x, tail)), meta, SI.GoR(ids, refs, prims, meta, upto0, upto1, acc0, acc1, tail, Bk.Term.App{q, f, x}) ,
            si.go.rel(f, ids, refs, prims, meta, hlow, Mc.Img.Out.at(ox0), Mc.Img.Out.at(ox1), ex_at, Mc.Img.Out.cells(ox0), Mc.Img.Out.cells(ox1), I.Cx.pre(x, tail), hrx),
            +ef_at => +ef_fv => +_ => +_ => +hrf =>
              si.go.rel.mk_node(U32.sub(Mc.Img.Out.at(of0), 1), U32.sub(Mc.Img.Out.at(of1), 1), Mc.T.app(), Mc.Img.quan(q), 1024, 1024,
                U32.max(Mc.Img.Out.fv(of0), Mc.Img.Out.fv(ox0)), U32.max(Mc.Img.Out.fv(of1), Mc.Img.Out.fv(ox1)),
                Mc.Img.Out.at(of0), Mc.Img.Out.at(of1), Mc.Img.Out.at(ox0), Mc.Img.Out.at(ox1), False{}, False{}, False{}, False{},
                Mc.Img.Out.cells(of0), Mc.Img.Out.cells(of1), Bk.Term.App{q, f, x}, I.Cx.pre(f, I.Cx.pre(x, tail)), meta,
                Equal.cong(U32, U32, z => U32.sub(z, 1), Mc.Img.Out.at(of1), Mc.Img.Out.at(of0), ef_at), {==},
                si.cong2(U32, U32, U32, U32.max, Mc.Img.Out.fv(of1), Mc.Img.Out.fv(of0), Mc.Img.Out.fv(ox1), Mc.Img.Out.fv(ox0), ef_fv, ex_fv),
                ef_at, ex_at, {==}, {==}, {==}, {==}, hrf)))
    case Bk.Term.Sig{+q, +x, +y}:
      +oy0 = Mc.Img.go(y, ids, refs, prims, upto0, acc0)
      +oy1 = Mc.Img.go(y, ids, refs, meta, upto1, acc1)
      si.go.rel.elim(oy0, oy1, I.Cx.pre(y, tail), meta, SI.GoR(ids, refs, prims, meta, upto0, upto1, acc0, acc1, tail, Bk.Term.Sig{q, x, y}) , si.go.rel(y, ids, refs, prims, meta, hlow, upto0, upto1, eu, acc0, acc1, tail, hacc),
        +ey_at => +ey_fv => +_ => +_ => +hry =>
          +ox0 = Mc.Img.go(x, ids, refs, prims, Mc.Img.Out.at(oy0), Mc.Img.Out.cells(oy0))
          +ox1 = Mc.Img.go(x, ids, refs, meta, Mc.Img.Out.at(oy1), Mc.Img.Out.cells(oy1))
          si.go.rel.elim(ox0, ox1, I.Cx.pre(x, I.Cx.pre(y, tail)), meta, SI.GoR(ids, refs, prims, meta, upto0, upto1, acc0, acc1, tail, Bk.Term.Sig{q, x, y}) ,
            si.go.rel(x, ids, refs, prims, meta, hlow, Mc.Img.Out.at(oy0), Mc.Img.Out.at(oy1), ey_at, Mc.Img.Out.cells(oy0), Mc.Img.Out.cells(oy1), I.Cx.pre(y, tail), hry),
            +ex_at => +ex_fv => +_ => +_ => +hrx =>
              si.go.rel.mk_node(U32.sub(Mc.Img.Out.at(ox0), 1), U32.sub(Mc.Img.Out.at(ox1), 1), 9, Mc.Img.quan(q), 1024, 1024,
                U32.max(Mc.Img.Out.fv(ox0), Mc.Img.down(Mc.Img.Out.fv(oy0), 1)), U32.max(Mc.Img.Out.fv(ox1), Mc.Img.down(Mc.Img.Out.fv(oy1), 1)),
                Mc.Img.Out.at(ox0), Mc.Img.Out.at(ox1), Mc.Img.Out.at(oy0), Mc.Img.Out.at(oy1), True{}, True{}, False{}, False{},
                Mc.Img.Out.cells(ox0), Mc.Img.Out.cells(ox1), Bk.Term.Sig{q, x, y}, I.Cx.pre(x, I.Cx.pre(y, tail)), meta,
                Equal.cong(U32, U32, z => U32.sub(z, 1), Mc.Img.Out.at(ox1), Mc.Img.Out.at(ox0), ex_at), {==},
                si.cong2(U32, U32, U32, U32.max, Mc.Img.Out.fv(ox1), Mc.Img.Out.fv(ox0),
                  Mc.Img.down(Mc.Img.Out.fv(oy1), 1), Mc.Img.down(Mc.Img.Out.fv(oy0), 1), ex_fv,
                  Equal.cong(U32, U32, z => Mc.Img.down(z, 1), Mc.Img.Out.fv(oy1), Mc.Img.Out.fv(oy0), ey_fv)),
                ex_at, ey_at, {==}, {==}, {==}, {==}, hrx)))
    case Bk.Term.Tup{+q, +x, +y}:
      +tt : Bk.Term = Bk.Term.Tup{q, x, y}
      f0 : List<&2, Cr.Cir.Cell> -> Mc.Img.Out = a =>
        +oy = Mc.Img.go(y, ids, refs, prims, upto0, a)
        +ox = Mc.Img.go(x, ids, refs, prims, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
        +dead = Bool.not(El.Quan.live(q))
        +v = (dead || Mc.Img.Out.value(ox)) && Mc.Img.Out.value(oy)
        +d = (dead || Mc.Img.Out.data(ox)) && Mc.Img.Out.data(oy)
        Mc.Img.node(U32.sub(Mc.Img.Out.at(ox), 1), Mc.T.tup(), Mc.Img.quan(q), Mc.Img.flags(v, d), U32.max(Mc.Img.Out.fv(ox), Mc.Img.Out.fv(oy)),
          Mc.Img.Out.at(ox), Mc.Img.Out.at(oy), v, d, Mc.Img.Out.cells(ox))
      f1 : List<&2, Cr.Cir.Cell> -> Mc.Img.Out = a =>
        +oy = Mc.Img.go(y, ids, refs, meta, upto1, a)
        +ox = Mc.Img.go(x, ids, refs, meta, Mc.Img.Out.at(oy), Mc.Img.Out.cells(oy))
        +dead = Bool.not(El.Quan.live(q))
        +v = (dead || Mc.Img.Out.value(ox)) && Mc.Img.Out.value(oy)
        +d = (dead || Mc.Img.Out.data(ox)) && Mc.Img.Out.data(oy)
        Mc.Img.node(U32.sub(Mc.Img.Out.at(ox), 1), Mc.T.tup(), Mc.Img.quan(q), Mc.Img.flags(v, d), U32.max(Mc.Img.Out.fv(ox), Mc.Img.Out.fv(oy)),
          Mc.Img.Out.at(ox), Mc.Img.Out.at(oy), v, d, Mc.Img.Out.cells(ox))
      +ts_none : List<&2, Bk.Term> = Con{tt, I.Cx.pre(x, I.Cx.pre(y, tail))}
      +oy0 = Mc.Img.go(y, ids, refs, prims, upto0, acc0)
      +oy1 = Mc.Img.go(y, ids, refs, meta, upto1, acc1)
      +hnone : SI.And<SI.OutEq<f0(acc0), f1(acc1)>, SI.ListRel(Mc.Img.Out.cells(f0(acc0)), Mc.Img.Out.cells(f1(acc1)), ts_none, meta)> =
        si.go.rel.elim(oy0, oy1, I.Cx.pre(y, tail), meta, SI.And<SI.OutEq<f0(acc0), f1(acc1)>, SI.ListRel(Mc.Img.Out.cells(f0(acc0)), Mc.Img.Out.cells(f1(acc1)), ts_none, meta)> , si.go.rel(y, ids, refs, prims, meta, hlow, upto0, upto1, eu, acc0, acc1, tail, hacc),
          +ey_at => +ey_fv => +ey_vl => +ey_dt => +hry =>
            +ox0 = Mc.Img.go(x, ids, refs, prims, Mc.Img.Out.at(oy0), Mc.Img.Out.cells(oy0))
            +ox1 = Mc.Img.go(x, ids, refs, meta, Mc.Img.Out.at(oy1), Mc.Img.Out.cells(oy1))
            si.go.rel.elim(ox0, ox1, I.Cx.pre(x, I.Cx.pre(y, tail)), meta, SI.And<SI.OutEq<f0(acc0), f1(acc1)>, SI.ListRel(Mc.Img.Out.cells(f0(acc0)), Mc.Img.Out.cells(f1(acc1)), ts_none, meta)> ,
              si.go.rel(x, ids, refs, prims, meta, hlow, Mc.Img.Out.at(oy0), Mc.Img.Out.at(oy1), ey_at, Mc.Img.Out.cells(oy0), Mc.Img.Out.cells(oy1), I.Cx.pre(y, tail), hry),
              +ex_at => +ex_fv => +ex_vl => +ex_dt => +hrx =>
                +dead = Bool.not(El.Quan.live(q))
                +v0 = (dead || Mc.Img.Out.value(ox0)) && Mc.Img.Out.value(oy0)
                +v1 = (dead || Mc.Img.Out.value(ox1)) && Mc.Img.Out.value(oy1)
                +d0 = (dead || Mc.Img.Out.data(ox0)) && Mc.Img.Out.data(oy0)
                +d1 = (dead || Mc.Img.Out.data(ox1)) && Mc.Img.Out.data(oy1)
                +ev : {v1 == v0 : Bool} = si.cong2(Bool, Bool, Bool, a => b => (dead || a) && b, Mc.Img.Out.value(ox1), Mc.Img.Out.value(ox0), Mc.Img.Out.value(oy1), Mc.Img.Out.value(oy0), ex_vl, ey_vl)
                +ed : {d1 == d0 : Bool} = si.cong2(Bool, Bool, Bool, a => b => (dead || a) && b, Mc.Img.Out.data(ox1), Mc.Img.Out.data(ox0), Mc.Img.Out.data(oy1), Mc.Img.Out.data(oy0), ex_dt, ey_dt)
                si.go.rel.mk_node(U32.sub(Mc.Img.Out.at(ox0), 1), U32.sub(Mc.Img.Out.at(ox1), 1), Mc.T.tup(), Mc.Img.quan(q),
                  Mc.Img.flags(v0, d0), Mc.Img.flags(v1, d1),
                  U32.max(Mc.Img.Out.fv(ox0), Mc.Img.Out.fv(oy0)), U32.max(Mc.Img.Out.fv(ox1), Mc.Img.Out.fv(oy1)),
                  Mc.Img.Out.at(ox0), Mc.Img.Out.at(ox1), Mc.Img.Out.at(oy0), Mc.Img.Out.at(oy1), v0, v1, d0, d1,
                  Mc.Img.Out.cells(ox0), Mc.Img.Out.cells(ox1), tt, I.Cx.pre(x, I.Cx.pre(y, tail)), meta,
                  Equal.cong(U32, U32, z => U32.sub(z, 1), Mc.Img.Out.at(ox1), Mc.Img.Out.at(ox0), ex_at),
                  si.cong2(Bool, Bool, U32, Mc.Img.flags, v1, v0, d1, d0, ev, ed),
                  si.cong2(U32, U32, U32, U32.max, Mc.Img.Out.fv(ox1), Mc.Img.Out.fv(ox0), Mc.Img.Out.fv(oy1), Mc.Img.Out.fv(oy0), ex_fv, ey_fv),
                  ex_at, ey_at, ev, ed, si.flags.lo0(v0, d0), {==}, hrx)))
      si.go.rel.tup(Mc.Img.fold(tt), tt, x, y, upto0, upto1, eu, acc0, acc1, tail, meta, {==}, hacc, f0, f1, hnone)
    case Bk.Term.Prj{+h}:
      +oh0 = Mc.Img.go(h, ids, refs, prims, upto0, acc0)
      +oh1 = Mc.Img.go(h, ids, refs, meta, upto1, acc1)
      si.go.rel.elim(oh0, oh1, I.Cx.pre(h, tail), meta, SI.GoR(ids, refs, prims, meta, upto0, upto1, acc0, acc1, tail, Bk.Term.Prj{h}) , si.go.rel(h, ids, refs, prims, meta, hlow, upto0, upto1, eu, acc0, acc1, tail, hacc),
        +eh_at => +eh_fv => +_ => +_ => +hrh =>
          si.go.rel.mk_node(U32.sub(Mc.Img.Out.at(oh0), 1), U32.sub(Mc.Img.Out.at(oh1), 1), Mc.T.prj(), 0, 1024, 1024,
            Mc.Img.Out.fv(oh0), Mc.Img.Out.fv(oh1), Mc.Img.Out.at(oh0), Mc.Img.Out.at(oh1), 0, 0, True{}, True{}, False{}, False{},
            Mc.Img.Out.cells(oh0), Mc.Img.Out.cells(oh1), Bk.Term.Prj{h}, I.Cx.pre(h, tail), meta,
            Equal.cong(U32, U32, z => U32.sub(z, 1), Mc.Img.Out.at(oh1), Mc.Img.Out.at(oh0), eh_at), {==}, eh_fv, eh_at, {==}, {==}, {==}, {==}, {==}, hrh))
    case Bk.Term.Enu{+ks}:
      SI.And{SI.OutEq{Equal.cong(U32, U32, z => U32.sub(z, 1), upto1, upto0, eu), {==}, {==}, {==}},
        SI.And{si.cell_pair.same_nr(Cr.Cir.Cell{Mc.Img.header(12, 0, 1024, 0), 0, 0, 0},
          Con{Bk.Term.Enu{ks}, tail}, meta, {==}), hacc}}
    case Bk.Term.Lab{+k}:
      SI.And{SI.OutEq{Equal.cong(U32, U32, z => U32.sub(z, 1), upto1, upto0, eu), {==}, {==}, {==}},
        SI.And{si.cell_pair.same_nr(Cr.Cir.Cell{Mc.Img.header(Mc.T.lab(), 0, 1536, 0), 0, Mc.Img.trie.find(ids, k), 0},
          Con{Bk.Term.Lab{k}, tail}, meta, {==}), hacc}}
    case Bk.Term.Mat{+k, +h, +m}:
      +om0 = Mc.Img.go(m, ids, refs, prims, upto0, acc0)
      +om1 = Mc.Img.go(m, ids, refs, meta, upto1, acc1)
      si.go.rel.elim(om0, om1, I.Cx.pre(m, tail), meta, SI.GoR(ids, refs, prims, meta, upto0, upto1, acc0, acc1, tail, Bk.Term.Mat{k, h, m}) , si.go.rel(m, ids, refs, prims, meta, hlow, upto0, upto1, eu, acc0, acc1, tail, hacc),
        +em_at => +em_fv => +_ => +_ => +hrm =>
          +oh0 = Mc.Img.go(h, ids, refs, prims, Mc.Img.Out.at(om0), Mc.Img.Out.cells(om0))
          +oh1 = Mc.Img.go(h, ids, refs, meta, Mc.Img.Out.at(om1), Mc.Img.Out.cells(om1))
          si.go.rel.elim(oh0, oh1, I.Cx.pre(h, I.Cx.pre(m, tail)), meta, SI.GoR(ids, refs, prims, meta, upto0, upto1, acc0, acc1, tail, Bk.Term.Mat{k, h, m}) ,
            si.go.rel(h, ids, refs, prims, meta, hlow, Mc.Img.Out.at(om0), Mc.Img.Out.at(om1), em_at, Mc.Img.Out.cells(om0), Mc.Img.Out.cells(om1), I.Cx.pre(m, tail), hrm),
            +eh_at => +eh_fv => +_ => +_ => +hrh =>
              +fv0 = U32.max(Mc.Img.Out.fv(oh0), Mc.Img.Out.fv(om0))
              +fv1 = U32.max(Mc.Img.Out.fv(oh1), Mc.Img.Out.fv(om1))
              +efv = si.cong2(U32, U32, U32, U32.max, Mc.Img.Out.fv(oh1), Mc.Img.Out.fv(oh0), Mc.Img.Out.fv(om1), Mc.Img.Out.fv(om0), eh_fv, em_fv)
              +pat0 = U32.sub(Mc.Img.Out.at(oh0), 1)
              +pat1 = U32.sub(Mc.Img.Out.at(oh1), 1)
              +epat = Equal.cong(U32, U32, z => U32.sub(z, 1), Mc.Img.Out.at(oh1), Mc.Img.Out.at(oh0), eh_at)
              +hrp = si.go.rel.mk_cell(Mc.T.pair(), fv0, fv1, Mc.Img.Out.at(oh0), Mc.Img.Out.at(oh1), Mc.Img.Out.at(om0), Mc.Img.Out.at(om1),
                Mc.Img.Out.cells(oh0), Mc.Img.Out.cells(oh1), Bk.Term.Efq{}, I.Cx.pre(h, I.Cx.pre(m, tail)), meta, efv, eh_at, em_at, {==}, hrh)
              si.go.rel.mk_node(U32.sub(pat0, 1), U32.sub(pat1, 1), Mc.T.mat(), 0, 1024, 1024, fv0, fv1,
                Mc.Img.trie.find(ids, k), Mc.Img.trie.find(ids, k), pat0, pat1, True{}, True{}, False{}, False{},
                Mc.Img.cell(Mc.Img.header(Mc.T.pair(), 0, 1024, fv0), Mc.Img.Out.at(oh0), Mc.Img.Out.at(om0), Mc.Img.Out.cells(oh0)),
                Mc.Img.cell(Mc.Img.header(Mc.T.pair(), 0, 1024, fv1), Mc.Img.Out.at(oh1), Mc.Img.Out.at(om1), Mc.Img.Out.cells(oh1)),
                Bk.Term.Mat{k, h, m}, Con{Bk.Term.Efq{}, I.Cx.pre(h, I.Cx.pre(m, tail))}, meta,
                Equal.cong(U32, U32, z => U32.sub(z, 1), pat1, pat0, epat), {==}, efv, {==}, epat, {==}, {==}, {==}, {==}, hrp)))
    case Bk.Term.Efq{}:
      SI.And{SI.OutEq{Equal.cong(U32, U32, z => U32.sub(z, 1), upto1, upto0, eu), {==}, {==}, {==}},
        SI.And{si.cell_pair.same_nr(Cr.Cir.Cell{Mc.Img.header(Mc.T.efq(), 0, 1024, 0), 0, 0, 0},
          Con{Bk.Term.Efq{}, tail}, meta, {==}), hacc}}
    case Bk.Term.Eql{+x, +y, +z}:
      +oz0 = Mc.Img.go(z, ids, refs, prims, upto0, acc0)
      +oz1 = Mc.Img.go(z, ids, refs, meta, upto1, acc1)
      si.go.rel.elim(oz0, oz1, I.Cx.pre(z, tail), meta, SI.GoR(ids, refs, prims, meta, upto0, upto1, acc0, acc1, tail, Bk.Term.Eql{x, y, z}) , si.go.rel(z, ids, refs, prims, meta, hlow, upto0, upto1, eu, acc0, acc1, tail, hacc),
        +ez_at => +ez_fv => +_ => +_ => +hrz =>
          +oy0 = Mc.Img.go(y, ids, refs, prims, Mc.Img.Out.at(oz0), Mc.Img.Out.cells(oz0))
          +oy1 = Mc.Img.go(y, ids, refs, meta, Mc.Img.Out.at(oz1), Mc.Img.Out.cells(oz1))
          si.go.rel.elim(oy0, oy1, I.Cx.pre(y, I.Cx.pre(z, tail)), meta, SI.GoR(ids, refs, prims, meta, upto0, upto1, acc0, acc1, tail, Bk.Term.Eql{x, y, z}) ,
            si.go.rel(y, ids, refs, prims, meta, hlow, Mc.Img.Out.at(oz0), Mc.Img.Out.at(oz1), ez_at, Mc.Img.Out.cells(oz0), Mc.Img.Out.cells(oz1), I.Cx.pre(z, tail), hrz),
            +ey_at => +ey_fv => +_ => +_ => +hry =>
              +pfv0 = U32.max(Mc.Img.Out.fv(oy0), Mc.Img.Out.fv(oz0))
              +pfv1 = U32.max(Mc.Img.Out.fv(oy1), Mc.Img.Out.fv(oz1))
              +epfv = si.cong2(U32, U32, U32, U32.max, Mc.Img.Out.fv(oy1), Mc.Img.Out.fv(oy0), Mc.Img.Out.fv(oz1), Mc.Img.Out.fv(oz0), ey_fv, ez_fv)
              +pat0 = U32.sub(Mc.Img.Out.at(oy0), 1)
              +pat1 = U32.sub(Mc.Img.Out.at(oy1), 1)
              +epat = Equal.cong(U32, U32, w => U32.sub(w, 1), Mc.Img.Out.at(oy1), Mc.Img.Out.at(oy0), ey_at)
              +pc0 = Mc.Img.cell(Mc.Img.header(Mc.T.pair(), 0, 1024, pfv0), Mc.Img.Out.at(oy0), Mc.Img.Out.at(oz0), Mc.Img.Out.cells(oy0))
              +pc1 = Mc.Img.cell(Mc.Img.header(Mc.T.pair(), 0, 1024, pfv1), Mc.Img.Out.at(oy1), Mc.Img.Out.at(oz1), Mc.Img.Out.cells(oy1))
              +ts_p : List<&2, Bk.Term> = Con{Bk.Term.Efq{}, I.Cx.pre(y, I.Cx.pre(z, tail))}
              +hrp = si.go.rel.mk_cell(Mc.T.pair(), pfv0, pfv1, Mc.Img.Out.at(oy0), Mc.Img.Out.at(oy1), Mc.Img.Out.at(oz0), Mc.Img.Out.at(oz1),
                Mc.Img.Out.cells(oy0), Mc.Img.Out.cells(oy1), Bk.Term.Efq{}, I.Cx.pre(y, I.Cx.pre(z, tail)), meta, epfv, ey_at, ez_at, {==}, hry)
              +ox0 = Mc.Img.go(x, ids, refs, prims, pat0, pc0)
              +ox1 = Mc.Img.go(x, ids, refs, meta, pat1, pc1)
              si.go.rel.elim(ox0, ox1, I.Cx.pre(x, ts_p), meta, SI.GoR(ids, refs, prims, meta, upto0, upto1, acc0, acc1, tail, Bk.Term.Eql{x, y, z}) ,
                si.go.rel(x, ids, refs, prims, meta, hlow, pat0, pat1, epat, pc0, pc1, ts_p, hrp),
                +ex_at => +ex_fv => +_ => +_ => +hrx =>
                  si.go.rel.mk_node(U32.sub(Mc.Img.Out.at(ox0), 1), U32.sub(Mc.Img.Out.at(ox1), 1), 16, 0, 1024, 1024,
                    U32.max(Mc.Img.Out.fv(ox0), pfv0), U32.max(Mc.Img.Out.fv(ox1), pfv1),
                    Mc.Img.Out.at(ox0), Mc.Img.Out.at(ox1), pat0, pat1, True{}, True{}, False{}, False{},
                    Mc.Img.Out.cells(ox0), Mc.Img.Out.cells(ox1), Bk.Term.Eql{x, y, z}, I.Cx.pre(x, ts_p), meta,
                    Equal.cong(U32, U32, w => U32.sub(w, 1), Mc.Img.Out.at(ox1), Mc.Img.Out.at(ox0), ex_at), {==},
                    si.cong2(U32, U32, U32, U32.max, Mc.Img.Out.fv(ox1), Mc.Img.Out.fv(ox0), pfv1, pfv0, ex_fv, epfv),
                    ex_at, epat, {==}, {==}, {==}, {==}, hrx))))
    case Bk.Term.Rfl{}:
      SI.And{SI.OutEq{Equal.cong(U32, U32, z => U32.sub(z, 1), upto1, upto0, eu), {==}, {==}, {==}},
        SI.And{si.cell_pair.same_nr(Cr.Cir.Cell{Mc.Img.header(Mc.T.rfl(), 0, 1536, 0), 0, 0, 0},
          Con{Bk.Term.Rfl{}, tail}, meta, {==}), hacc}}
    case Bk.Term.Rwt{+e, +p, +f}:
      +of0 = Mc.Img.go(f, ids, refs, prims, upto0, acc0)
      +of1 = Mc.Img.go(f, ids, refs, meta, upto1, acc1)
      si.go.rel.elim(of0, of1, I.Cx.pre(f, tail), meta, SI.GoR(ids, refs, prims, meta, upto0, upto1, acc0, acc1, tail, Bk.Term.Rwt{e, p, f}) , si.go.rel(f, ids, refs, prims, meta, hlow, upto0, upto1, eu, acc0, acc1, tail, hacc),
        +ef_at => +ef_fv => +_ => +_ => +hrf =>
          +op0 = Mc.Img.go(p, ids, refs, prims, Mc.Img.Out.at(of0), Mc.Img.Out.cells(of0))
          +op1 = Mc.Img.go(p, ids, refs, meta, Mc.Img.Out.at(of1), Mc.Img.Out.cells(of1))
          si.go.rel.elim(op0, op1, I.Cx.pre(p, I.Cx.pre(f, tail)), meta, SI.GoR(ids, refs, prims, meta, upto0, upto1, acc0, acc1, tail, Bk.Term.Rwt{e, p, f}) ,
            si.go.rel(p, ids, refs, prims, meta, hlow, Mc.Img.Out.at(of0), Mc.Img.Out.at(of1), ef_at, Mc.Img.Out.cells(of0), Mc.Img.Out.cells(of1), I.Cx.pre(f, tail), hrf),
            +ep_at => +ep_fv => +_ => +_ => +hrp0 =>
              +pfv0 = U32.max(Mc.Img.down(Mc.Img.Out.fv(op0), 2), Mc.Img.Out.fv(of0))
              +pfv1 = U32.max(Mc.Img.down(Mc.Img.Out.fv(op1), 2), Mc.Img.Out.fv(of1))
              +epfv = si.cong2(U32, U32, U32, U32.max, Mc.Img.down(Mc.Img.Out.fv(op1), 2), Mc.Img.down(Mc.Img.Out.fv(op0), 2),
                Mc.Img.Out.fv(of1), Mc.Img.Out.fv(of0),
                Equal.cong(U32, U32, w => Mc.Img.down(w, 2), Mc.Img.Out.fv(op1), Mc.Img.Out.fv(op0), ep_fv), ef_fv)
              +pat0 = U32.sub(Mc.Img.Out.at(op0), 1)
              +pat1 = U32.sub(Mc.Img.Out.at(op1), 1)
              +epat = Equal.cong(U32, U32, w => U32.sub(w, 1), Mc.Img.Out.at(op1), Mc.Img.Out.at(op0), ep_at)
              +pc0 = Mc.Img.cell(Mc.Img.header(Mc.T.rwt_pf(), 0, 1024, pfv0), Mc.Img.Out.at(op0), Mc.Img.Out.at(of0), Mc.Img.Out.cells(op0))
              +pc1 = Mc.Img.cell(Mc.Img.header(Mc.T.rwt_pf(), 0, 1024, pfv1), Mc.Img.Out.at(op1), Mc.Img.Out.at(of1), Mc.Img.Out.cells(op1))
              +ts_p : List<&2, Bk.Term> = Con{Bk.Term.Efq{}, I.Cx.pre(p, I.Cx.pre(f, tail))}
              +hrp = si.go.rel.mk_cell(Mc.T.rwt_pf(), pfv0, pfv1, Mc.Img.Out.at(op0), Mc.Img.Out.at(op1), Mc.Img.Out.at(of0), Mc.Img.Out.at(of1),
                Mc.Img.Out.cells(op0), Mc.Img.Out.cells(op1), Bk.Term.Efq{}, I.Cx.pre(p, I.Cx.pre(f, tail)), meta, epfv, ep_at, ef_at, {==}, hrp0)
              +oe0 = Mc.Img.go(e, ids, refs, prims, pat0, pc0)
              +oe1 = Mc.Img.go(e, ids, refs, meta, pat1, pc1)
              si.go.rel.elim(oe0, oe1, I.Cx.pre(e, ts_p), meta, SI.GoR(ids, refs, prims, meta, upto0, upto1, acc0, acc1, tail, Bk.Term.Rwt{e, p, f}) ,
                si.go.rel(e, ids, refs, prims, meta, hlow, pat0, pat1, epat, pc0, pc1, ts_p, hrp),
                +ee_at => +ee_fv => +_ => +_ => +hre =>
                  si.go.rel.mk_node(U32.sub(Mc.Img.Out.at(oe0), 1), U32.sub(Mc.Img.Out.at(oe1), 1), Mc.T.rwt(), 0, 1024, 1024,
                    U32.max(Mc.Img.Out.fv(oe0), pfv0), U32.max(Mc.Img.Out.fv(oe1), pfv1),
                    Mc.Img.Out.at(oe0), Mc.Img.Out.at(oe1), pat0, pat1, False{}, False{}, False{}, False{},
                    Mc.Img.Out.cells(oe0), Mc.Img.Out.cells(oe1), Bk.Term.Rwt{e, p, f}, I.Cx.pre(e, ts_p), meta,
                    Equal.cong(U32, U32, w => U32.sub(w, 1), Mc.Img.Out.at(oe1), Mc.Img.Out.at(oe0), ee_at), {==},
                    si.cong2(U32, U32, U32, U32.max, Mc.Img.Out.fv(oe1), Mc.Img.Out.fv(oe0), pfv1, pfv0, ee_fv, epfv),
                    ee_at, epat, {==}, {==}, {==}, {==}, hre))))

def si.go.rel.cells(
  +o0: Mc.Img.Out, +o1: Mc.Img.Out, +ts: List<&2, Bk.Term>, +meta: Mc.Img.Trie,
  p: SI.And<SI.OutEq<o0, o1>, SI.ListRel(Mc.Img.Out.cells(o0), Mc.Img.Out.cells(o1), ts, meta)>
) -> SI.ListRel(Mc.Img.Out.cells(o0), Mc.Img.Out.cells(o1), ts, meta):
  match p:
    case SI.And{_, +hlr}:
      hlr

def si.bodies.list_rel(dl: List<&2, Bk.Def>, +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +prims: Mc.Img.Trie, +meta: Mc.Img.Trie,
  +hlow: SI.MetaLow(prims, meta), +at: U32) ->
  SI.ListRel(IP.st.bodies.rec(dl, ids, refs, prims, at, Nil{}), IP.st.bodies.rec(dl, ids, refs, meta, at, Nil{}), I.Cx.bodies(dl), meta):
  match dl:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{_, _, +v, _}, +rest}:
      +upto = U32.add(at, Mc.Img.size(v))
      +hr = si.bodies.list_rel(rest, ids, refs, prims, meta, hlow, upto)
      +b0 = IP.st.bodies.rec(rest, ids, refs, prims, upto, Nil{})
      +b1 = IP.st.bodies.rec(rest, ids, refs, meta, upto, Nil{})
      +o0 = Mc.Img.go(v, ids, refs, prims, upto, b0)
      +o1 = Mc.Img.go(v, ids, refs, meta, upto, b1)
      si.go.rel.cells(o0, o1, I.Cx.pre(v, I.Cx.bodies(rest)), meta,
        si.go.rel(v, ids, refs, prims, meta, hlow, upto, upto, {==}, b0, b1, I.Cx.bodies(rest), hr))

def si.drop.rep(n: Nat, -A: Data, +a: A, +xs: List<&2, A>) ->
  {IP.st.Drop(A, n, List.append(&2, A, List.replicate(A, n, a), xs)) == xs : List<&2, A>}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      si.drop.rep(p, A, a, xs)

def si.drop307.terms(+ds: List<&2, Bk.Def>) ->
  {IP.st.Drop(Bk.Term, 307n, I.Cx.terms(ds)) == I.Cx.bodies(ds) : List<&2, Bk.Term>}:
  +e1 = Equal.trans(List<&2, Bk.Term>, IP.st.Drop(Bk.Term, 307n, I.Cx.terms(ds)),
    IP.st.Drop(Bk.Term, 282n, IP.st.Drop(Bk.Term, 25n, I.Cx.terms(ds))),
    IP.st.Drop(Bk.Term, 281n, List.append(&2, Bk.Term, List.replicate(Bk.Term, 281n, Bk.Term.Efq{}), I.Cx.bodies(ds))),
    si.drop.add(25n, 282n, Bk.Term, I.Cx.terms(ds)), {==})
  Equal.trans(List<&2, Bk.Term>, IP.st.Drop(Bk.Term, 307n, I.Cx.terms(ds)),
    IP.st.Drop(Bk.Term, 281n, List.append(&2, Bk.Term, List.replicate(Bk.Term, 281n, Bk.Term.Efq{}), I.Cx.bodies(ds))),
    I.Cx.bodies(ds), e1, si.drop.rep(281n, Bk.Term, Bk.Term.Efq{}, I.Cx.bodies(ds)))

def SI.cells_of.list_rel(+ds: List<&2, Bk.Def>, +meta: Mc.Img.Trie, +hlow: SI.MetaLow(SI.prims(ds), meta)) ->
  SI.ListRel(Mc.Img.cells(ds), SI.cells_of(ds, meta), I.Cx.terms(ds), meta):
  %Equal.sym(List<&2, Cr.Cir.Cell>, Mc.Img.cells(ds),
    Mc.Img.prefix(Mc.Img.trie.find(Hp.CgMeta.refs(ds), Pg.Program.name.main()),
      Mc.Img.bodies(ds, Hp.CgMeta.es(ds), Hp.CgMeta.ids(ds), Hp.CgMeta.refs(ds), Hp.CgMeta.prims(ds))),
    Hp.CgMeta.cells.eq(ds)) :
    SI.ListRel(_, SI.cells_of(ds, meta), I.Cx.terms(ds), meta)
  +ids = SI.ids(ds)
  +refs = SI.refs(ds)
  +prims = SI.prims(ds)
  +eb0 = IP.st.bodies.eq(ds, ids, refs, prims, Mc.I.book())
  +eb1 = IP.st.bodies.eq(ds, ids, refs, meta, Mc.I.book())
  +hb = si.bodies.list_rel(ds, ids, refs, prims, meta, hlow, Mc.I.book())
  +hb2 : SI.ListRel(Mc.Img.bodies(ds, SI.es(ds), ids, refs, prims), Mc.Img.bodies(ds, SI.es(ds), ids, refs, meta),
    IP.st.Drop(Bk.Term, 307n, I.Cx.terms(ds)), meta) =
    (%Equal.sym(List<&2, Cr.Cir.Cell>, Mc.Img.bodies(ds, SI.es(ds), ids, refs, prims), IP.st.bodies.rec(ds, ids, refs, prims, Mc.I.book(), Nil{}), eb0) :
      SI.ListRel(_, Mc.Img.bodies(ds, SI.es(ds), ids, refs, meta), IP.st.Drop(Bk.Term, 307n, I.Cx.terms(ds)), meta)
     %Equal.sym(List<&2, Cr.Cir.Cell>, Mc.Img.bodies(ds, SI.es(ds), ids, refs, meta), IP.st.bodies.rec(ds, ids, refs, meta, Mc.I.book(), Nil{}), eb1) :
      SI.ListRel(IP.st.bodies.rec(ds, ids, refs, prims, Mc.I.book(), Nil{}), _, IP.st.Drop(Bk.Term, 307n, I.Cx.terms(ds)), meta)
     %Equal.sym(List<&2, Bk.Term>, IP.st.Drop(Bk.Term, 307n, I.Cx.terms(ds)), I.Cx.bodies(ds), si.drop307.terms(ds)) :
      SI.ListRel(IP.st.bodies.rec(ds, ids, refs, prims, Mc.I.book(), Nil{}), IP.st.bodies.rec(ds, ids, refs, meta, Mc.I.book(), Nil{}), _, meta)
     hb)
  si.prefix.list_rel(Mc.Img.trie.find(refs, Pg.Program.name.main()),
    Mc.Img.bodies(ds, SI.es(ds), ids, refs, prims), Mc.Img.bodies(ds, SI.es(ds), ids, refs, meta),
    I.Cx.terms(ds), meta, hb2)

# Build a CellRel of two loaded lists over the context of a book
def si.crel.mk(+ds: List<&2, Bk.Def>, +k: U32, +first: U32, +meta: Mc.Img.Trie,
  +cs0: List<&2, Cr.Cir.Cell>, +cs1: List<&2, Cr.Cir.Cell>, +M: U32,
  +hlr: SI.ListRel(cs0, cs1, I.Cx.terms(ds), meta),
  +hb: N.Le(Nat.add(U32.to_nat(1), List.length(&2, Cr.Cir.Cell, cs0)), 1n+U32.to_nat(k)),
  +hM: N.Le(1n+U32.to_nat(k), U32.to_nat(M))
) -> SI.CellRel<I.Cx.of(ds, k, first), meta, Cr.Cir.load(cs0, 1, Cr.Cir.Cells.none{}), Cr.Cir.load(cs1, 1, Cr.Cir.Cells.none{})>:
  SI.CellRel{cs0, cs1, I.Cx.terms(ds), M, {==}, {==}, hlr, IP.st.drop0(I.Cx.terms(ds)), hb, hM}

def SI.cells_of.cell_rel(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +meta: Mc.Img.Trie, +k: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +ek: {k == Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)) : U32},
  +hlow: SI.MetaLow(SI.prims(ds), meta)
) -> SI.CellRel<I.Cx.of(ds, k, first), meta,
       Cr.Cir.load(Mc.Img.cells(ds), 1, Cr.Cir.Cells.none{}),
       Cr.Cir.load(SI.cells_of(ds, meta), 1, Cr.Cir.Cells.none{})>:
  +hsm = IP.st.hsm(p, ds, rd, small)
  +ekn = IP.st.k_nat(ds, k, ek, hsm)
  +l = List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds))
  +hkM : N.Le(1n+U32.to_nat(k), U32.to_nat(67108864)) = N.le_rw_l(1n+l, 1n+U32.to_nat(k), U32.to_nat(67108864),
    Equal.cong(Nat, Nat, z => 1n+z, l, U32.to_nat(k), Equal.sym(Nat, U32.to_nat(k), l, ekn)), hsm)
  +hb : N.Le(Nat.add(U32.to_nat(1), l), 1n+U32.to_nat(k)) =
    N.le_rw_r(1n+l, 1n+l, 1n+U32.to_nat(k),
      Equal.cong(Nat, Nat, z => 1n+z, l, U32.to_nat(k), Equal.sym(Nat, U32.to_nat(k), l, ekn)), N.le_refl(1n+l))
  si.crel.mk(ds, k, first, meta, Mc.Img.cells(ds), SI.cells_of(ds, meta), 67108864, SI.cells_of.list_rel(ds, meta, hlow), hb, hkM)

# Layout of SI.cells_of(ds, meta) and its table / bodies projections
def si.drop.bytes(n: Nat, +i: U32, +acc: List<&2, Cr.Cir.Cell>) ->
  {IP.st.Drop(Cr.Cir.Cell, n, Mc.Img.bytes(n, i, acc)) == acc : List<&2, Cr.Cir.Cell>}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      si.drop.bytes(p, U32.inc(i), acc)

def si.drop282.prefix(+main: U32, +acc: List<&2, Cr.Cir.Cell>) ->
  {IP.st.Drop(Cr.Cir.Cell, 282n, Mc.Img.prefix(main, acc)) == Mc.Img.table(acc) : List<&2, Cr.Cir.Cell>}:
  +e1 = si.drop.add(26n, 256n, Cr.Cir.Cell, Mc.Img.prefix(main, acc))
  Equal.trans(List<&2, Cr.Cir.Cell>, IP.st.Drop(Cr.Cir.Cell, 282n, Mc.Img.prefix(main, acc)),
    IP.st.Drop(Cr.Cir.Cell, 256n, Mc.Img.bytes(256n, 0, Mc.Img.table(acc))), Mc.Img.table(acc),
    e1, si.drop.bytes(256n, 0, Mc.Img.table(acc)))

def si.drop307.prefix(+main: U32, +acc: List<&2, Cr.Cir.Cell>) ->
  {IP.st.Drop(Cr.Cir.Cell, 307n, Mc.Img.prefix(main, acc)) == acc : List<&2, Cr.Cir.Cell>}:
  Equal.trans(List<&2, Cr.Cir.Cell>, IP.st.Drop(Cr.Cir.Cell, 307n, Mc.Img.prefix(main, acc)),
    IP.st.Drop(Cr.Cir.Cell, 25n, IP.st.Drop(Cr.Cir.Cell, 282n, Mc.Img.prefix(main, acc))), acc,
    si.drop.add(282n, 25n, Cr.Cir.Cell, Mc.Img.prefix(main, acc)),
    (%Equal.sym(List<&2, Cr.Cir.Cell>, IP.st.Drop(Cr.Cir.Cell, 282n, Mc.Img.prefix(main, acc)), Mc.Img.table(acc), si.drop282.prefix(main, acc)) :
      {IP.st.Drop(Cr.Cir.Cell, 25n, _) == acc : List<&2, Cr.Cir.Cell>}; {==}))

def si.table.append(+acc: List<&2, Cr.Cir.Cell>) ->
  {Mc.Img.table(acc) == List.append(&2, Cr.Cir.Cell, Mc.Img.table([]), acc) : List<&2, Cr.Cir.Cell>}:
  {==}

def si.lay.cells_of(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +meta: Mc.Img.Trie, +k: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +ek: {k == Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)) : U32}) ->
  IP.st.Lay(SI.cells_of(ds, meta), I.Cx.terms(ds),
    Cr.Cir.load(SI.cells_of(ds, meta), 1, Cr.Cir.Cells.none{}), I.Cx.terms(ds), k, 1):
  +hsm = IP.st.hsm(p, ds, rd, small)
  +ekn = IP.st.k_nat(ds, k, ek, hsm)
  +l0 = List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds))
  +l1 = List.length(&2, Cr.Cir.Cell, SI.cells_of(ds, meta))
  +el = SI.cells_of.len(ds, meta)
  +hkM = N.le_rw_l(1n+l0, 1n+U32.to_nat(k), U32.to_nat(67108864),
    Equal.cong(Nat, Nat, z => 1n+z, l0, U32.to_nat(k), Equal.sym(Nat, U32.to_nat(k), l0, ekn)), hsm)
  +hb : N.Le(Nat.add(U32.to_nat(1), l1), 1n+U32.to_nat(k)) =
    N.le_rw_r(1n+l1, 1n+l0, 1n+U32.to_nat(k),
      Equal.cong(Nat, Nat, z => 1n+z, l0, U32.to_nat(k), Equal.sym(Nat, U32.to_nat(k), l0, ekn)),
      N.le_rw_r(1n+l1, 1n+l1, 1n+l0, Equal.cong(Nat, Nat, z => 1n+z, l1, l0, el), N.le_refl(1n+l1)))
  IP.st.load.lay(SI.cells_of(ds, meta), I.Cx.terms(ds), 1, Cr.Cir.Cells.none{}, I.Cx.terms(ds), k, 67108864, 0n,
    IP.st.drop0(I.Cx.terms(ds)), {==}, hb, hkM)

def si.cells_of.table_ok(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +meta: Mc.Img.Trie, +k: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +ek: {k == Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)) : U32}) ->
  {Hp.ImgOK.table(Mc.Img.table([]), Cr.Cir.load(SI.cells_of(ds, meta), 1, Cr.Cir.Cells.none{}), Mc.I.table()) == True{} : Bool}:
  +m1 = Cr.Cir.load(SI.cells_of(ds, meta), 1, Cr.Cir.Cells.none{})
  +lay = si.lay.cells_of(p, ds, meta, k, rd, small, ek)
  +lay282 = IP.st.lay.drop(282n, SI.cells_of(ds, meta), I.Cx.terms(ds), m1, I.Cx.terms(ds), k, 1, lay)
  +bods = Mc.Img.bodies(ds, SI.es(ds), SI.ids(ds), SI.refs(ds), meta)
  +ed = Equal.trans(List<&2, Cr.Cir.Cell>, IP.st.Drop(Cr.Cir.Cell, 282n, SI.cells_of(ds, meta)),
    Mc.Img.table(bods), List.append(&2, Cr.Cir.Cell, Mc.Img.table([]), bods),
    si.drop282.prefix(Mc.Img.trie.find(SI.refs(ds), Pg.Program.name.main()), bods), si.table.append(bods))
  +lay_t : IP.st.Lay(List.append(&2, Cr.Cir.Cell, Mc.Img.table([]), bods), IP.st.Drop(Bk.Term, 282n, I.Cx.terms(ds)),
    m1, I.Cx.terms(ds), k, Mc.I.table()) =
    (%ed : IP.st.Lay(_, IP.st.Drop(Bk.Term, 282n, I.Cx.terms(ds)), m1, I.Cx.terms(ds), k, Mc.I.table()); lay282)
  IP.st.lay.tbl(Mc.Img.table([]), bods, IP.st.Drop(Bk.Term, 282n, I.Cx.terms(ds)), m1, I.Cx.terms(ds), k, Mc.I.table(), lay_t)

# --- VM-strip of the Codegen image equals the VM image ---

def si.vmstrip.list(cs: List<&2, Cr.Cir.Cell>) -> List<&2, Cr.Cir.Cell>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{+c, +rest}:
      Con{VM.StripCell(c), si.vmstrip.list(rest)}

def si.cellpair.strip(+c0: Cr.Cir.Cell, +c1: Cr.Cir.Cell, +ts: List<&2, Bk.Term>, +meta: Mc.Img.Trie,
  hp: SI.CellPair<c0, c1, ts, meta>) -> {VM.StripCell(c1) == c0 : Cr.Cir.Cell}:
  match hp:
    case SI.CellPair{+_, +_, +_, +_, +st, +_}:
      st

def si.list_rel.strip(cs0: List<&2, Cr.Cir.Cell>, cs1: List<&2, Cr.Cir.Cell>, +ts: List<&2, Bk.Term>, +meta: Mc.Img.Trie,
  h: SI.ListRel(cs0, cs1, ts, meta)) -> {si.vmstrip.list(cs1) == cs0 : List<&2, Cr.Cir.Cell>}:
  match cs0 cs1:
    case Nil{} Nil{}:
      {==}
    case Con{+c0, +r0} Con{+c1, +r1}:
      match h:
        case SI.And{hp, +hr}:
          +ec = si.cellpair.strip(c0, c1, ts, meta, hp)
          +er = si.list_rel.strip(r0, r1, List.tail(&2, Bk.Term, ts), meta, hr)
          Equal.trans(List<&2, Cr.Cir.Cell>,
            Con{VM.StripCell(c1), si.vmstrip.list(r1)}, Con{c0, si.vmstrip.list(r1)}, Con{c0, r0},
            Equal.cong(Cr.Cir.Cell, List<&2, Cr.Cir.Cell>, z => Con{z, si.vmstrip.list(r1)}, VM.StripCell(c1), c0, ec),
            Equal.cong(List<&2, Cr.Cir.Cell>, List<&2, Cr.Cir.Cell>, z => Con{c0, z}, si.vmstrip.list(r1), r0, er))
    case Nil{} Con{_, _}:
      Empty.absurd({si.vmstrip.list(cs1) == cs0 : List<&2, Cr.Cir.Cell>}, h)
    case Con{_, _} Nil{}:
      Empty.absurd({si.vmstrip.list(cs1) == cs0 : List<&2, Cr.Cir.Cell>}, h)

def si.vmstrip.load(cs: List<&2, Cr.Cir.Cell>, +i: U32, +m: Cr.Cir.Cells) ->
  {VM.StripCells(Cr.Cir.load(cs, i, m)) == Cr.Cir.load(si.vmstrip.list(cs), i, VM.StripCells(m)) : Cr.Cir.Cells}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +er = si.vmstrip.load(rest, U32.inc(i), Cr.Cir.Cells.set(m, i, c))
      +es = Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.load(si.vmstrip.list(rest), U32.inc(i), z),
        VM.StripCells(Cr.Cir.Cells.set(m, i, c)),
        Cr.Cir.Cells.set(VM.StripCells(m), i, VM.StripCell(c)),
        VM.vm.strip_cells_set(m, i, c))
      Equal.trans(Cr.Cir.Cells,
        VM.StripCells(Cr.Cir.load(Con{c, rest}, i, m)),
        Cr.Cir.load(si.vmstrip.list(rest), U32.inc(i), VM.StripCells(Cr.Cir.Cells.set(m, i, c))),
        Cr.Cir.load(si.vmstrip.list(Con{c, rest}), i, VM.StripCells(m)),
        si.vmstrip.load(rest, U32.inc(i), Cr.Cir.Cells.set(m, i, c)),
        es)

# the codegen image is low (Hp.ImgOK.low): its strip is the book's image
def si.low.start(+ds: List<&2, Bk.Def>, +meta: Mc.Img.Trie, +k: U32, +first: U32, +hlow: SI.MetaLow(SI.prims(ds), meta)) ->
  {Hp.ImgOK.low(I.Cx.of(ds, k, first), Cr.Cir.load(SI.cells_of(ds, meta), 1, Cr.Cir.Cells.none{})) == True{} : Bool}:
  +x = I.Cx.of(ds, k, first)
  +m1 = Cr.Cir.load(SI.cells_of(ds, meta), 1, Cr.Cir.Cells.none{})
  +m0 = Cr.Cir.load(Mc.Img.cells(ds), 1, Cr.Cir.Cells.none{})
  +hrl = SI.cells_of.list_rel(ds, meta, hlow)
  +estrip = si.list_rel.strip(Mc.Img.cells(ds), SI.cells_of(ds, meta), I.Cx.terms(ds), meta, hrl)
  +ecells : {VM.StripCells(m1) == m0 : Cr.Cir.Cells} =
    Equal.trans(Cr.Cir.Cells,
      VM.StripCells(m1),
      Cr.Cir.load(si.vmstrip.list(SI.cells_of(ds, meta)), 1, VM.StripCells(Cr.Cir.Cells.none{})),
      m0,
      si.vmstrip.load(SI.cells_of(ds, meta), 1, Cr.Cir.Cells.none{}),
      Equal.cong(List<&2, Cr.Cir.Cell>, Cr.Cir.Cells, z => Cr.Cir.load(z, 1, VM.StripCells(Cr.Cir.Cells.none{})),
        si.vmstrip.list(SI.cells_of(ds, meta)), Mc.Img.cells(ds), estrip))
  +hcg1 = {(%Equal.sym(Cr.Cir.Cells, VM.StripCells(m1), m0, ecells) : {Hp.ImgOK.cg(x, _) == True{} : Bool}; IP.img.cg.start(ds, k, first)) :
    {Hp.ImgOK.cg(x, VM.StripCells(m1)) == True{} : Bool}}
  IP.img.cg.low_of_strip(x, m1, VM.StripCells(m1), hcg1, VM.vm.strip_sr(x, m1))

# (image) a Ref cell's meta, from VM.RefMetaOk, as Hp.ImgOK.mb.refmeta
def si.cg.mb_ref(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, mt: Maybe<&2, Bk.Term>,
  +e: {Hp.V.img.at(Hp.Cx.img(x), c) == mt : Maybe<&2, Bk.Term>},
  +rm: VM.RefMetaOk(x, meta, m),
  +hnz: {Bool.not(U32.is_zero(c)) == True{} : Bool},
  +hle: {U32.is_le(c, Hp.Cx.im(x)) == True{} : Bool},
  +hr: {U32.is_eq(Hp.Tg(m, c), Mc.T.ref()) == True{} : Bool}) ->
  {Hp.ImgOK.mb.refmeta(meta, Hp.Fd(3n, m, c), mt) == True{} : Bool}:
  match mt:
    case None{}:
      {==}
    case Some{t}:
      match t:
        case Bk.Term.Ref{+k}:
          VM.vm.ref_meta_at(x, meta, m, c, k, rm, hnz, hle, hr, e)
        case Bk.Term.Var{_}: {==}
        case Bk.Term.Ann{_, _}: {==}
        case Bk.Term.Let{_, _, _}: {==}
        case Bk.Term.Typ{_}: {==}
        case Bk.Term.Min{_, _}: {==}
        case Bk.Term.All{_, _, _}: {==}
        case Bk.Term.Lam{_, _}: {==}
        case Bk.Term.App{_, _, _}: {==}
        case Bk.Term.Sig{_, _, _}: {==}
        case Bk.Term.Tup{_, _, _}: {==}
        case Bk.Term.Prj{_}: {==}
        case Bk.Term.Enu{_}: {==}
        case Bk.Term.Lab{_}: {==}
        case Bk.Term.Mat{_, _, _}: {==}
        case Bk.Term.Efq{}: {==}
        case Bk.Term.Eql{_, _, _}: {==}
        case Bk.Term.Rfl{}: {==}
        case Bk.Term.Rwt{_, _, _}: {==}

def si.cg.rbox.at(+x: Hp.Cx, +meta: Mc.Img.Trie, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells, +rm: VM.RefMetaOk(x, meta, m),
  +c: U32, +hnz0: {U32.is_zero(c) == False{} : Bool}, +hle: {U32.is_le(c, Hp.Cx.im(x)) == True{} : Bool},
  +e0: {Hp.Fd(0n, m, c) == Hp.Fd(0n, m0, c) : U32}) ->
  {Bool.not(U32.is_eq(Hp.Tg(m0, c), Mc.T.ref())) || Hp.ImgOK.mb.refmeta(meta, Hp.Fd(3n, m, c), Hp.V.img.at(Hp.Cx.img(x), c)) == True{} : Bool}:
  +mt = Hp.V.img.at(Hp.Cx.img(x), c)
  +etg = Equal.cong(U32, U32, z => U32.and(z, 63), Hp.Fd(0n, m, c), Hp.Fd(0n, m0, c), e0)
  K.bool.case(U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()),
    {Bool.not(U32.is_eq(Hp.Tg(m0, c), Mc.T.ref())) || Hp.ImgOK.mb.refmeta(meta, Hp.Fd(3n, m, c), mt) == True{} : Bool},
    +hr0 =>
      +hr = {(%Equal.sym(U32, Hp.Tg(m, c), Hp.Tg(m0, c), etg) : {U32.is_eq(_, Mc.T.ref()) == True{} : Bool}; hr0) :
        {U32.is_eq(Hp.Tg(m, c), Mc.T.ref()) == True{} : Bool}}
      +hnz = K.bool.not_f(U32.is_zero(c), hnz0)
      %Equal.sym(Bool, U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()), True{}, hr0) :
        {Bool.not(_) || Hp.ImgOK.mb.refmeta(meta, Hp.Fd(3n, m, c), mt) == True{} : Bool}
      si.cg.mb_ref(x, meta, m, c, mt, {==}, rm, hnz, hle, hr),
    +hn0 =>
      %Equal.sym(Bool, U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()), False{}, hn0) :
        {Bool.not(_) || Hp.ImgOK.mb.refmeta(meta, Hp.Fd(3n, m, c), mt) == True{} : Bool}
      {==})

def si.cg.go_meta(n: Nat, +c: U32, +x: Hp.Cx, +meta: Mc.Img.Trie, +meta0: Mc.Img.Trie, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells,
  +rm: VM.RefMetaOk(x, meta, m),
  +hlo: N.Le(1n, U32.to_nat(c)),
  hhi: N.Le(Nat.add(U32.to_nat(c), n), 1n+U32.to_nat(Hp.Cx.im(x))),
  +h: {Hp.ImgOK.snap.go(n, c, False{}, x, meta0, m0, m) == True{} : Bool}) ->
  {Hp.ImgOK.snap.go(n, c, True{}, x, meta, m0, m) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      match j:
        case 0n:
          +a = U32.to_nat(c)
          +I = U32.to_nat(Hp.Cx.im(x))
          +hhi1 : N.Le(1n+Nat.add(a, 0n), 1n+I) = (%N.add_succ_r(a, 0n) : N.Le(_, 1n+I); hhi)
          +hle = IP.st.le.to(c, Hp.Cx.im(x), N.le_trans(a, Nat.add(a, 0n), I, N.le_add_r(a, 0n), hhi1))
          +hc = K.bool.and_l(Hp.ImgOK.snap.cell(False{}, x, meta0, m0, m, c),
            Hp.ImgOK.snap.go(0n, U32.inc(c), False{}, x, meta0, m0, m), h)
          +e0 = IP.img.u32.eq_ok(Hp.Fd(0n, m, c), Hp.Fd(0n, m0, c), IP.img.bool.and3_1(U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m0, c)),
            U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m0, c)),
            Hp.ImgOK.snap.f3(U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()) || U32.is_eq(Hp.Tg(m0, c), Mc.K.free()), False{} && U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()),
              meta0, Hp.Fd(3n, m, c), Hp.Fd(3n, m0, c), Hp.V.img.at(Hp.Cx.img(x), c)), hc))
          K.bool.and_i(Hp.ImgOK.snap.cell(True{}, x, meta, m0, m, c), Hp.ImgOK.snap.go(0n, U32.inc(c), True{}, x, meta, m0, m),
            IP.img.cg.cell_meta(x, meta, meta0, m0, m, c, hc, si.cg.rbox.at(x, meta, m0, m, rm, c, IP.st.nz.to(c, hlo), hle, e0)), {==})
        case 1n+(+j2):
          +a = U32.to_nat(c)
          +I = U32.to_nat(Hp.Cx.im(x))
          +hhi1 : N.Le(1n+Nat.add(a, 1n+j2), 1n+I) = (%N.add_succ_r(a, 1n+j2) : N.Le(_, 1n+I); hhi)
          +hle = IP.st.le.to(c, Hp.Cx.im(x), N.le_trans(a, Nat.add(a, 1n+j2), I, N.le_add_r(a, 1n+j2), hhi1))
          +h2 : N.Le(1n+Nat.add(a, j2), I) = (%N.add_succ_r(a, j2) : N.Le(_, I); hhi1)
          +hlt = N.le_trans(1n+a, 1n+Nat.add(a, j2), I, N.le_add_r(a, j2), h2)
          +einc = IP.img.u32.inc_nat(c, Hp.Cx.im(x), hlt)
          +hhi2 = {(%Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+a, einc) : N.Le(Nat.add(_, 1n+j2), 1n+I); hhi1) :
            N.Le(Nat.add(U32.to_nat(U32.inc(c)), 1n+j2), 1n+I)}
          +hc = K.bool.and_l(Hp.ImgOK.snap.cell(False{}, x, meta0, m0, m, c),
            Hp.ImgOK.snap.go(1n+j2, U32.inc(c), False{}, x, meta0, m0, m), h)
          +hrest = K.bool.and_r(Hp.ImgOK.snap.cell(False{}, x, meta0, m0, m, c),
            Hp.ImgOK.snap.go(1n+j2, U32.inc(c), False{}, x, meta0, m0, m), h)
          +e0 = IP.img.u32.eq_ok(Hp.Fd(0n, m, c), Hp.Fd(0n, m0, c), IP.img.bool.and3_1(U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m0, c)),
            U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m0, c)),
            Hp.ImgOK.snap.f3(U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()) || U32.is_eq(Hp.Tg(m0, c), Mc.K.free()), False{} && U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()),
              meta0, Hp.Fd(3n, m, c), Hp.Fd(3n, m0, c), Hp.V.img.at(Hp.Cx.img(x), c)), hc))
          +hlo2 = {(%Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+a, einc) : N.Le(1n, _); N.le_add_r(1n, a)) : N.Le(1n, U32.to_nat(U32.inc(c)))}
          K.bool.and_i(Hp.ImgOK.snap.cell(True{}, x, meta, m0, m, c), Hp.ImgOK.snap.go(1n+j2, U32.inc(c), True{}, x, meta, m0, m),
            IP.img.cg.cell_meta(x, meta, meta0, m0, m, c, hc, si.cg.rbox.at(x, meta, m0, m, rm, c, IP.st.nz.to(c, hlo), hle, e0)),
            si.cg.go_meta(1n+j2, U32.inc(c), x, meta, meta0, m0, m, rm, hlo2, hhi2, hrest))

def si.cg.pair_meta(+x: Hp.Cx, +meta: Mc.Img.Trie, +meta0: Mc.Img.Trie, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells,
  +rm: VM.RefMetaOk(x, meta, m),
  +h307: N.Le(307n, U32.to_nat(Hp.Cx.im(x))),
  +h: {IP.img.cg.Pair(False{}, x, meta0, m0, m) == True{} : Bool}) ->
  {IP.img.cg.Pair(True{}, x, meta, m0, m) == True{} : Bool}:
  +n2 = Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)
  +hi1 : N.Le(283n, 1n+U32.to_nat(Hp.Cx.im(x))) =
    N.le_trans(283n, 307n, 1n+U32.to_nat(Hp.Cx.im(x)), Unit{}, N.le_succ(307n, U32.to_nat(Hp.Cx.im(x)), h307))
  +hc = {(%IP.img.cg.Pair.eq(False{}, x, meta0, m0, m) : {_ == True{} : Bool}; h) :
    {Hp.ImgOK.snap.go(282n, 1, False{}, x, meta0, m0, m) && Hp.ImgOK.snap.go(n2, Mc.I.book(), False{}, x, meta0, m0, m) == True{} : Bool}}
  %Equal.sym(Bool, IP.img.cg.Pair(True{}, x, meta, m0, m),
    Hp.ImgOK.snap.go(282n, 1, True{}, x, meta, m0, m) && Hp.ImgOK.snap.go(n2, Mc.I.book(), True{}, x, meta, m0, m),
    IP.img.cg.Pair.eq(True{}, x, meta, m0, m)) : {_ == True{} : Bool}
  K.bool.and_i(Hp.ImgOK.snap.go(282n, 1, True{}, x, meta, m0, m), Hp.ImgOK.snap.go(n2, Mc.I.book(), True{}, x, meta, m0, m),
    si.cg.go_meta(282n, 1, x, meta, meta0, m0, m, rm, Unit{}, hi1,
      K.bool.and_l(Hp.ImgOK.snap.go(282n, 1, False{}, x, meta0, m0, m), Hp.ImgOK.snap.go(n2, Mc.I.book(), False{}, x, meta0, m0, m), hc)),
    si.cg.go_meta(n2, Mc.I.book(), x, meta, meta0, m0, m, rm, Unit{}, IP.img.cg.book_hi(x, h307),
      K.bool.and_r(Hp.ImgOK.snap.go(282n, 1, False{}, x, meta0, m0, m), Hp.ImgOK.snap.go(n2, Mc.I.book(), False{}, x, meta0, m0, m), hc)))

# low, and the Ref cells' meta (CgMeta), give cg
def si.cg.of_rm(+x: Hp.Cx, +m: Cr.Cir.Cells,
  +hl: {Hp.ImgOK.low(x, m) == True{} : Bool},
  +rm: VM.RefMetaOk(x, Hp.CgMeta(Hp.Cx.ds(x)), m)) -> {Hp.ImgOK.cg(x, m) == True{} : Bool}:
  +rm2 = rm
  +p1 = U32.is_le(307, Hp.Cx.im(x))
  +p2 = VM.TblF3Low(25n, Mc.I.table(), m)
  +p3 = VM.RefMetaOk.go(Hp.Cx.img(x), x, Hp.CgMeta(Hp.Cx.ds(x)), m, 0n)
  +h307 = IP.img.u32.le_le(307, Hp.Cx.im(x), K.bool.and_l(p1, p2, K.bool.and_l(p1 && p2, p3, rm2)))
  %Equal.sym(Bool, Hp.ImgOK.cg(x, m), IP.img.cg.Pair(True{}, x, Hp.CgMeta(Hp.Cx.ds(x)), Hp.ImgOK.img0(x), m), IP.img.cg.cg.eq(x, m)) :
    {_ == True{} : Bool}
  si.cg.pair_meta(x, Hp.CgMeta(Hp.Cx.ds(x)), Mc.Img.Trie.none{}, Hp.ImgOK.img0(x), m,
    rm, h307, {(%IP.img.cg.low.eq(x, m) : {_ == True{} : Bool}; hl) : {IP.img.cg.Pair(False{}, x, Mc.Img.Trie.none{}, Hp.ImgOK.img0(x), m) == True{} : Bool}})

# Theorem 1a: SS.ImgOK at initial load of SI.cells_of(ds, meta)
def SI.img_ok.start(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +meta: Mc.Img.Trie, +i: List<&2, Word(8n)>,
  +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +s: {I.Start(SI.cells_of(ds, meta), i, m, k, len, pg, lim, first) == True{} : Bool},
  +hlow: SI.MetaLow(SI.prims(ds), meta)
) -> {SS.ImgOK(I.Cx.of(ds, k, first), meta, Cr.Cir.load(SI.cells_of(ds, meta), 1, Cr.Cir.Cells.none{})) == True{} : Bool}:
  +s0 : {I.Start(Mc.Img.cells(ds), i, m, k, len, pg, lim, first) == True{} : Bool} =
    (%SI.start.equiv(ds, meta, i, m, k, len, pg, lim, first) : {_ == True{} : Bool}; s)
  +ek = MeP.mb.start.k(Mc.Img.cells(ds), i, m, k, len, pg, lim, first, s0)
  SI.img_ok.lift(I.Cx.of(ds, k, first), meta,
    Cr.Cir.load(Mc.Img.cells(ds), 1, Cr.Cir.Cells.none{}),
    Cr.Cir.load(SI.cells_of(ds, meta), 1, Cr.Cir.Cells.none{}),
    SI.cells_of.cell_rel(p, ds, meta, k, first, rd, small, ek, hlow),
    si.cells_of.table_ok(p, ds, meta, k, rd, small, ek),
    si.low.start(ds, meta, k, first, hlow),
    I.img.start(p, ds, i, m, k, len, pg, lim, first, rd, small, s0))

# Theorem 1b: SS.ImgOK for Cg.compile(ds)
def SI.img_ok.compile(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>,
  +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +s: {I.Start(CS.Result.cells(Cg.Cg.compile(ds)), i, m, k, len, pg, lim, first) == True{} : Bool}
) -> {SS.ImgOK(I.Cx.of(ds, k, first), SI.meta(ds), Cr.Cir.load(CS.Result.cells(Cg.Cg.compile(ds)), 1, Cr.Cir.Cells.none{})) == True{} : Bool}:
  +ec = SI.compile.cells_eq(ds)
  +s1 : {I.Start(SI.cells_of(ds, SI.meta(ds)), i, m, k, len, pg, lim, first) == True{} : Bool} =
    (%ec : {I.Start(_, i, m, k, len, pg, lim, first) == True{} : Bool}; s)
  %Equal.sym(List<&2, Cr.Cir.Cell>, CS.Result.cells(Cg.Cg.compile(ds)), SI.cells_of(ds, SI.meta(ds)), ec) :
    {SS.ImgOK(I.Cx.of(ds, k, first), SI.meta(ds), Cr.Cir.load(_, 1, Cr.Cir.Cells.none{})) == True{} : Bool}
  SI.img_ok.start(p, ds, SI.meta(ds), i, m, k, len, pg, lim, first, rd, small, s1, SI.meta_low.ok(ds))

# Frame invariance of SS.V.tm, SS.ImgOK.at, and SS.ImgOK under I.ImgOK.agree
def si.vkeep_cg.build_true(zero: Bool, r: Maybe<&2, Bk.Term>, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat,
  +hb: {Hp.Fl(m, c, Mc.F.build()) == True{} : Bool}) ->
  {SS.V.keep(zero, r, x, meta, m, c, d) == None{} : Maybe<&2, Bk.Term>}:
  match zero r:
    case False{} Some{+t}:
      %Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), True{}, hb) :
        {Bool.pick(Maybe<&2, Bk.Term>, Bool.not(_) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
          (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
          (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
          SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t) &&
          Hp.V.fv.ok(m, c) && Hp.V.st.ok(m, c), Some{t}, None{}) == None{} : Maybe<&2, Bk.Term>}
      {==}
    case False{} None{}: {==}
    case True{} _: {==}

def si.vframe.chk(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +e0: {Hp.Fd(0n, m2, c) == Hp.Fd(0n, m, c) : U32}, +e2: {Hp.Fd(2n, m2, c) == Hp.Fd(2n, m, c) : U32},
  +e3: {Hp.Fd(3n, m2, c) == Hp.Fd(3n, m, c) : U32},
  +hb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool},
  hc2: @+hz: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)) == False{} : Bool} ->
    {Hp.Fd(0n, m2, Hp.Fd(2n, m, c)) == Hp.Fd(0n, m, Hp.Fd(2n, m, c)) : U32},
  hc3: @+hz: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)) == False{} : Bool} ->
    {Hp.Fd(0n, m2, Hp.Fd(3n, m, c)) == Hp.Fd(0n, m, Hp.Fd(3n, m, c)) : U32},
  hc2b: @+hz: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)) == False{} : Bool} ->
    {Hp.Fd(0n, m2, Hp.Fd(2n, m, c)) == Hp.Fd(0n, m, Hp.Fd(2n, m, c)) : U32},
  hc3b: @+hz: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)) == False{} : Bool} ->
    {Hp.Fd(0n, m2, Hp.Fd(3n, m, c)) == Hp.Fd(0n, m, Hp.Fd(3n, m, c)) : U32}) ->
  {SS.V.chk(x, meta, m2, c, d, t) == SS.V.chk(x, meta, m, c, d, t) : Bool}:
  +efvo = HpV.view.frame.fv_ok(m, m2, c, e0, e2, e3, hc2, hc3)
  +esto = HpV.view.frame.st_ok(m, m2, c, e0, e2, e3, hb, hc2b, hc3b)
  %Equal.sym(U32, Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), e0) :
    {Bool.not(U32.is_ne(U32.and(_, Mc.F.build()), 0)) && Hp.V.beq(U32.is_ne(U32.and(_, Mc.F.data()), 0), El.Term.is_data(t)) &&
      (Bool.not(U32.is_ne(U32.and(_, Mc.F.value()), 0)) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
      (Bool.not(U32.is_eq(U32.and(_, 63), Mc.T.con())) || U32.is_ne(U32.and(_, Mc.F.value()), 0)) &&
      Hp.V.q.ok(U32.and(U32.shrn(_, 6n), 3), t) &&
      SS.V.leaf.ok(x, meta, U32.is_zero(U32.shrn(_, 13n)), Hp.Fd(2n, m2, c), Hp.Fd(3n, m2, c), d, t) &&
      Hp.V.fv.ok(m2, c) && Hp.V.st.ok(m2, c) == SS.V.chk(x, meta, m, c, d, t) : Bool}
  %Equal.sym(U32, Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), e2) :
    {Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
      (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
      (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
      SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m, c)), _, Hp.Fd(3n, m2, c), d, t) && Hp.V.fv.ok(m2, c) && Hp.V.st.ok(m2, c) == SS.V.chk(x, meta, m, c, d, t) : Bool}
  %Equal.sym(U32, Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c), e3) :
    {Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
      (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
      (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
      SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), _, d, t) && Hp.V.fv.ok(m2, c) && Hp.V.st.ok(m2, c) == SS.V.chk(x, meta, m, c, d, t) : Bool}
  %Equal.sym(Bool, Hp.V.fv.ok(m2, c), Hp.V.fv.ok(m, c), efvo) :
    {Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
      (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
      (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
      SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t) && _ && Hp.V.st.ok(m2, c) == SS.V.chk(x, meta, m, c, d, t) : Bool}
  %Equal.sym(Bool, Hp.V.st.ok(m2, c), Hp.V.st.ok(m, c), esto) :
    {Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
      (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
      (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
      SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t) && Hp.V.fv.ok(m, c) && _ == SS.V.chk(x, meta, m, c, d, t) : Bool}
  {==}

def si.vframe.keep1(zero: Bool, r: Maybe<&2, Bk.Term>, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +d: Nat,
  +e0: {Hp.Fd(0n, m2, c) == Hp.Fd(0n, m, c) : U32}, +e2: {Hp.Fd(2n, m2, c) == Hp.Fd(2n, m, c) : U32},
  +e3: {Hp.Fd(3n, m2, c) == Hp.Fd(3n, m, c) : U32},
  +hb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool},
  +er: {Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
    e2 => None{}, e3 => None{}, tg => d1 => d2 => fn => None{}) == r : Maybe<&2, Bk.Term>}) ->
  {SS.V.keep(zero, r, x, meta, m2, c, d) == SS.V.keep(zero, r, x, meta, m, c, d) : Maybe<&2, Bk.Term>}:
  match zero r:
    case False{} Some{+t}:
      +hm = HpV.view.build.zero_mask(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)), t, {==}, er)
      Equal.cong(Bool, Maybe<&2, Bk.Term>, b => Bool.pick(Maybe<&2, Bk.Term>, b, Some{t}, None{}),
        SS.V.chk(x, meta, m2, c, d, t), SS.V.chk(x, meta, m, c, d, t),
        si.vframe.chk(x, meta, m, m2, c, d, t, e0, e2, e3, hb,
          hz => HpV.view.frame.zero_bit({Hp.Fd(0n, m2, Hp.Fd(2n, m, c)) == Hp.Fd(0n, m, Hp.Fd(2n, m, c)) : U32}, Hs.Tbl.mask(Hp.Tg(m, c)), 1, hm, hz),
          hz => HpV.view.frame.zero_bit({Hp.Fd(0n, m2, Hp.Fd(3n, m, c)) == Hp.Fd(0n, m, Hp.Fd(3n, m, c)) : U32}, Hs.Tbl.mask(Hp.Tg(m, c)), 2, hm, hz),
          hz => HpV.view.frame.zero_bit({Hp.Fd(0n, m2, Hp.Fd(2n, m, c)) == Hp.Fd(0n, m, Hp.Fd(2n, m, c)) : U32}, Hs.Tbl.mask(Hp.Tg(m, c)), 1, hm, hz),
          hz => HpV.view.frame.zero_bit({Hp.Fd(0n, m2, Hp.Fd(3n, m, c)) == Hp.Fd(0n, m, Hp.Fd(3n, m, c)) : U32}, Hs.Tbl.mask(Hp.Tg(m, c)), 2, hm, hz)))
    case False{} None{}: {==}
    case True{} _: {==}

def si.vframe.keep2(zero: Bool, r: Maybe<&2, Bk.Term>, +f2: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +d: Nat,
  +e0: {Hp.Fd(0n, m2, c) == Hp.Fd(0n, m, c) : U32}, +e2: {Hp.Fd(2n, m2, c) == Hp.Fd(2n, m, c) : U32},
  +e3: {Hp.Fd(3n, m2, c) == Hp.Fd(3n, m, c) : U32},
  +hb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool},
  +ar: {Hp.Agree(Hp.V.app(U32.and(Hp.V.mask(m, c), 1), Hp.V.cells(1n+f2, m, Hp.Fd(2n, m, c)),
    Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(1n+f2, m, Hp.Fd(3n, m, c)), [])), m, m2) == True{} : Bool}) ->
  {SS.V.keep(zero, r, x, meta, m2, c, d) == SS.V.keep(zero, r, x, meta, m, c, d) : Maybe<&2, Bk.Term>}:
  match zero r:
    case False{} Some{+t}:
      +mk = Hp.V.mask(m, c)
      +emk = HpV.view.mask.no_build(m, c, hb)
      +ar2 = HpV.agree.app.r(U32.and(mk, 1), Hp.V.cells(1n+f2, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(mk, 2), Hp.V.cells(1n+f2, m, Hp.Fd(3n, m, c)), []), m, m2, ar)
      Equal.cong(Bool, Maybe<&2, Bk.Term>, b => Bool.pick(Maybe<&2, Bk.Term>, b, Some{t}, None{}),
        SS.V.chk(x, meta, m2, c, d, t), SS.V.chk(x, meta, m, c, d, t),
        si.vframe.chk(x, meta, m, m2, c, d, t, e0, e2, e3, hb,
          hz => HpV.view.frame.cells_head_f0(f2, m, m2, Hp.Fd(2n, m, c),
            HpV.agree.app.l(U32.and(mk, 1), Hp.V.cells(1n+f2, m, Hp.Fd(2n, m, c)),
              Hp.V.app(U32.and(mk, 2), Hp.V.cells(1n+f2, m, Hp.Fd(3n, m, c)), []), m, m2,
              (%Equal.sym(U32, mk, Hs.Tbl.mask(Hp.Tg(m, c)), emk) : {U32.is_zero(U32.and(_, 1)) == False{} : Bool}; hz), ar)),
          hz => HpV.view.frame.cells_head_f0(f2, m, m2, Hp.Fd(3n, m, c),
            HpV.agree.app.l(U32.and(mk, 2), Hp.V.cells(1n+f2, m, Hp.Fd(3n, m, c)), [], m, m2,
              (%Equal.sym(U32, mk, Hs.Tbl.mask(Hp.Tg(m, c)), emk) : {U32.is_zero(U32.and(_, 2)) == False{} : Bool}; hz), ar2)),
          hz => HpV.view.frame.cells_head_f0(f2, m, m2, Hp.Fd(2n, m, c),
            HpV.agree.app.l(U32.and(mk, 1), Hp.V.cells(1n+f2, m, Hp.Fd(2n, m, c)),
              Hp.V.app(U32.and(mk, 2), Hp.V.cells(1n+f2, m, Hp.Fd(3n, m, c)), []), m, m2,
              (%Equal.sym(U32, mk, Hs.Tbl.mask(Hp.Tg(m, c)), emk) : {U32.is_zero(U32.and(_, 1)) == False{} : Bool}; hz), ar)),
          hz => HpV.view.frame.cells_head_f0(f2, m, m2, Hp.Fd(3n, m, c),
            HpV.agree.app.l(U32.and(mk, 2), Hp.V.cells(1n+f2, m, Hp.Fd(3n, m, c)), [], m, m2,
              (%Equal.sym(U32, mk, Hs.Tbl.mask(Hp.Tg(m, c)), emk) : {U32.is_zero(U32.and(_, 2)) == False{} : Bool}; hz), ar2))))
    case False{} None{}: {==}
    case True{} _: {==}

def si.vframe.aux_finish(f2: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +p: U32, +tg: U32,
  +d1: Nat, +d2: Nat, -fn: Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>,
  +e0: {Hp.Fd(0n, m2, p) == Hp.Fd(0n, m, p) : U32}, +e2: {Hp.Fd(2n, m2, p) == Hp.Fd(2n, m, p) : U32},
  +e3: {Hp.Fd(3n, m2, p) == Hp.Fd(3n, m, p) : U32}, +hbf: {Hp.Fl(m, p, Mc.F.build()) == False{} : Bool},
  +ap2: {Hp.Agree(Hp.V.cells(f2, m, Hp.Fd(2n, m, p)), m, m2) == True{} : Bool},
  +ap3: {Hp.Agree(Hp.V.cells(f2, m, Hp.Fd(3n, m, p)), m, m2) == True{} : Bool}) ->
  {Hp.V.aux(m2, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1), SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), fn) ==
   Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1), SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), fn) : Maybe<&2, Bk.Term>}:
  match f2:
    case 0n:
      {==}
    case 1n+(+f3):
      HpV.view.frame.aux_pick(m, m2, p, tg, SS.V.tm(1n+f3, x, meta, m, Hp.Fd(2n, m, p), d1), SS.V.tm(1n+f3, x, meta, m, Hp.Fd(3n, m, p), d2), fn,
        HpV.view.frame.aux_chk_eq(m, m2, p, tg, e0, e2, e3, hbf,
          HpV.view.frame.cells_head_f0(f3, m, m2, Hp.Fd(2n, m, p), ap2),
          HpV.view.frame.cells_head_f0(f3, m, m2, Hp.Fd(3n, m, p), ap3)))

def si.vframe.aux(+f2: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +p: U32, +tg: U32,
  +d1: Nat, +d2: Nat, -fn: Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>,
  +htg_mk: {Hs.Tbl.mask(tg) == 3 : U32},
  +ap: {Hp.Agree(Hp.V.cells(1n+f2, m, p), m, m2) == True{} : Bool},
  ih1: {Hp.Agree(Hp.V.cells(f2, m, Hp.Fd(2n, m, p)), m, m2) == True{} : Bool} ->
    {SS.V.tm(f2, x, meta, m2, Hp.Fd(2n, m, p), d1) == SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1) : Maybe<&2, Bk.Term>},
  ih2: {Hp.Agree(Hp.V.cells(f2, m, Hp.Fd(3n, m, p)), m, m2) == True{} : Bool} ->
    {SS.V.tm(f2, x, meta, m2, Hp.Fd(3n, m, p), d2) == SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2) : Maybe<&2, Bk.Term>}) ->
  {Hp.V.aux(m2, p, tg, SS.V.tm(f2, x, meta, m2, Hp.Fd(2n, m2, p), d1), SS.V.tm(f2, x, meta, m2, Hp.Fd(3n, m2, p), d2), fn) ==
   Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1), SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), fn) : Maybe<&2, Bk.Term>}:
  +mkp = Hp.V.mask(m, p)
  +rest = Hp.V.app(U32.and(mkp, 1), Hp.V.cells(f2, m, Hp.Fd(2n, m, p)),
    Hp.V.app(U32.and(mkp, 2), Hp.V.cells(f2, m, Hp.Fd(3n, m, p)), []))
  +hs = K.bool.and_l(Hp.V.same(m, m2, p), Hp.Agree(rest, m, m2), ap)
  +ar = K.bool.and_r(Hp.V.same(m, m2, p), Hp.Agree(rest, m, m2), ap)
  +e0 = HpV.agree.same.f0(m, m2, p, hs)
  +e2 = HpV.agree.same.f2(m, m2, p, hs)
  +e3 = HpV.agree.same.f3(m, m2, p, hs)
  K.bool.case(Hp.Fl(m, p, Mc.F.build()),
    {Hp.V.aux(m2, p, tg, SS.V.tm(f2, x, meta, m2, Hp.Fd(2n, m2, p), d1), SS.V.tm(f2, x, meta, m2, Hp.Fd(3n, m2, p), d2), fn) ==
     Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1), SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), fn) : Maybe<&2, Bk.Term>},
    hbt =>
      +hbt2 = Equal.trans(Bool, Hp.Fl(m2, p, Mc.F.build()), Hp.Fl(m, p, Mc.F.build()), True{},
        Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.build()), 0), Hp.Fd(0n, m2, p), Hp.Fd(0n, m, p), e0), hbt)
      Equal.trans(Maybe<&2, Bk.Term>,
        Hp.V.aux(m2, p, tg, SS.V.tm(f2, x, meta, m2, Hp.Fd(2n, m2, p), d1), SS.V.tm(f2, x, meta, m2, Hp.Fd(3n, m2, p), d2), fn), None{},
        Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1), SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), fn),
        HpV.view.aux.chk_false(m2, p, tg, SS.V.tm(f2, x, meta, m2, Hp.Fd(2n, m2, p), d1), SS.V.tm(f2, x, meta, m2, Hp.Fd(3n, m2, p), d2), fn,
          HpV.view.frame.aux_chk_build_f(m2, p, tg, hbt2)),
        Equal.sym(Maybe<&2, Bk.Term>,
          Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1), SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), fn), None{},
          HpV.view.aux.chk_false(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1), SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), fn,
            HpV.view.frame.aux_chk_build_f(m, p, tg, hbt)))),
    hbf =>
      +etg = Equal.cong(U32, U32, z => U32.and(z, 63), Hp.Fd(0n, m2, p), Hp.Fd(0n, m, p), e0)
      K.bool.case(U32.is_eq(Hp.Tg(m, p), tg),
        {Hp.V.aux(m2, p, tg, SS.V.tm(f2, x, meta, m2, Hp.Fd(2n, m2, p), d1), SS.V.tm(f2, x, meta, m2, Hp.Fd(3n, m2, p), d2), fn) ==
         Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1), SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), fn) : Maybe<&2, Bk.Term>},
        htg_t =>
          +ep_tg = HpV.agree.u32.cmp.eq(Hp.Tg(m, p), tg, htg_t)
          +emkp = Equal.trans(U32, mkp, Hs.Tbl.mask(Hp.Tg(m, p)), 3, HpV.view.mask.no_build(m, p, hbf),
            Equal.trans(U32, Hs.Tbl.mask(Hp.Tg(m, p)), Hs.Tbl.mask(tg), 3,
              Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(m, p), tg, ep_tg), htg_mk))
          +ap2 = HpV.agree.app.l(U32.and(mkp, 1), Hp.V.cells(f2, m, Hp.Fd(2n, m, p)),
            Hp.V.app(U32.and(mkp, 2), Hp.V.cells(f2, m, Hp.Fd(3n, m, p)), []), m, m2,
            (%Equal.sym(U32, mkp, 3, emkp) : {U32.is_zero(U32.and(_, 1)) == False{} : Bool}; {==}), ar)
          +ar2 = HpV.agree.app.r(U32.and(mkp, 1), Hp.V.cells(f2, m, Hp.Fd(2n, m, p)),
            Hp.V.app(U32.and(mkp, 2), Hp.V.cells(f2, m, Hp.Fd(3n, m, p)), []), m, m2, ar)
          +ap3 = HpV.agree.app.l(U32.and(mkp, 2), Hp.V.cells(f2, m, Hp.Fd(3n, m, p)), [], m, m2,
            (%Equal.sym(U32, mkp, 3, emkp) : {U32.is_zero(U32.and(_, 2)) == False{} : Bool}; {==}), ar2)
          +er1 = ih1(ap2)
          +er2 = ih2(ap3)
          %Equal.sym(U32, Hp.Fd(2n, m2, p), Hp.Fd(2n, m, p), e2) :
            {Hp.V.aux(m2, p, tg, SS.V.tm(f2, x, meta, m2, _, d1), SS.V.tm(f2, x, meta, m2, Hp.Fd(3n, m2, p), d2), fn) ==
             Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1), SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), fn) : Maybe<&2, Bk.Term>}
          %Equal.sym(U32, Hp.Fd(3n, m2, p), Hp.Fd(3n, m, p), e3) :
            {Hp.V.aux(m2, p, tg, SS.V.tm(f2, x, meta, m2, Hp.Fd(2n, m, p), d1), SS.V.tm(f2, x, meta, m2, _, d2), fn) ==
             Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1), SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), fn) : Maybe<&2, Bk.Term>}
          %Equal.sym(Maybe<&2, Bk.Term>, SS.V.tm(f2, x, meta, m2, Hp.Fd(2n, m, p), d1), SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1), er1) :
            {Hp.V.aux(m2, p, tg, _, SS.V.tm(f2, x, meta, m2, Hp.Fd(3n, m, p), d2), fn) ==
             Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1), SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), fn) : Maybe<&2, Bk.Term>}
          %Equal.sym(Maybe<&2, Bk.Term>, SS.V.tm(f2, x, meta, m2, Hp.Fd(3n, m, p), d2), SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), er2) :
            {Hp.V.aux(m2, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1), _, fn) ==
             Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1), SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), fn) : Maybe<&2, Bk.Term>}
          si.vframe.aux_finish(f2, x, meta, m, m2, p, tg, d1, d2, fn, e0, e2, e3, hbf, ap2, ap3),
        htg_f =>
          +htg_f2 = Equal.trans(Bool, U32.is_eq(Hp.Tg(m2, p), tg), U32.is_eq(Hp.Tg(m, p), tg), False{},
            Equal.cong(U32, Bool, z => U32.is_eq(z, tg), Hp.Tg(m2, p), Hp.Tg(m, p), etg), htg_f)
          Equal.trans(Maybe<&2, Bk.Term>,
            Hp.V.aux(m2, p, tg, SS.V.tm(f2, x, meta, m2, Hp.Fd(2n, m2, p), d1), SS.V.tm(f2, x, meta, m2, Hp.Fd(3n, m2, p), d2), fn), None{},
            Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1), SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), fn),
            HpV.view.aux.chk_false(m2, p, tg, SS.V.tm(f2, x, meta, m2, Hp.Fd(2n, m2, p), d1), SS.V.tm(f2, x, meta, m2, Hp.Fd(3n, m2, p), d2), fn,
              HpV.view.frame.aux_chk_tg_f(m2, p, tg, htg_f2)),
            Equal.sym(Maybe<&2, Bk.Term>,
              Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1), SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), fn), None{},
              HpV.view.aux.chk_false(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1), SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), fn,
                HpV.view.frame.aux_chk_tg_f(m, p, tg, htg_f))))))

def SI.vtm.frame(g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +d: Nat,
  +a: {Hp.Agree(Hp.V.cells(g, m, c), m, m2) == True{} : Bool}) ->
  {SS.V.tm(g, x, meta, m2, c, d) == SS.V.tm(g, x, meta, m, c, d) : Maybe<&2, Bk.Term>}:
  match g:
    case 0n:
      {==}
    case 1n:
      +mk = Hp.V.mask(m, c)
      +rest = Hp.V.app(U32.and(mk, 1), [], Hp.V.app(U32.and(mk, 2), [], []))
      +hs = K.bool.and_l(Hp.V.same(m, m2, c), Hp.Agree(rest, m, m2), a)
      +e0 = HpV.agree.same.f0(m, m2, c, hs)
      +e2 = HpV.agree.same.f2(m, m2, c, hs)
      +e3 = HpV.agree.same.f3(m, m2, c, hs)
      K.bool.case(Hp.Fl(m, c, Mc.F.build()), {SS.V.tm(1n, x, meta, m2, c, d) == SS.V.tm(1n, x, meta, m, c, d) : Maybe<&2, Bk.Term>},
        hbt =>
          +hbt2 = Equal.trans(Bool, Hp.Fl(m2, c, Mc.F.build()), Hp.Fl(m, c, Mc.F.build()), True{},
            Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.build()), 0), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), e0), hbt)
          Equal.trans(Maybe<&2, Bk.Term>, SS.V.tm(1n, x, meta, m2, c, d), None{}, SS.V.tm(1n, x, meta, m, c, d),
            si.vkeep_cg.build_true(U32.is_zero(c),
              Hp.V.build(U32.to_nat(Hp.Tg(m2, c)), x, m2, c, d, Hp.V.quan(Hp.Qn(m2, c)),
                ec => None{}, ec => None{}, tg => d1 => d2 => fn => None{}), x, meta, m2, c, d, hbt2),
            Equal.sym(Maybe<&2, Bk.Term>, SS.V.tm(1n, x, meta, m, c, d), None{},
              si.vkeep_cg.build_true(U32.is_zero(c),
                Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
                  ec => None{}, ec => None{}, tg => d1 => d2 => fn => None{}), x, meta, m, c, d, hbt))),
        hbf =>
          +etg = Equal.cong(U32, U32, z => U32.and(z, 63), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), e0)
          +eqn = Equal.cong(U32, U32, z => U32.and(U32.shrn(z, 6n), 3), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), e0)
          +efv = Equal.cong(U32, U32, z => U32.shrn(z, 13n), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), e0)
          +rb1 = Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
            ec => None{}, ec => None{}, tg => d1 => d2 => fn => None{})
          +rb2b = Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m2, c, d, Hp.V.quan(Hp.Qn(m, c)),
            ec => None{}, ec => None{}, tg => d1 => d2 => fn => None{})
          +erbb = HpV.view.frame.build(U32.to_nat(Hp.Tg(m, c)), x, m, m2, c, d, Hp.V.quan(Hp.Qn(m, c)),
            ec => None{}, ec => None{}, tg => d1 => d2 => fn => None{},
            ec => None{}, ec => None{}, tg => d1 => d2 => fn => None{},
            {==}, efv, e2, e3, hz => ec => {==}, hz => ec => {==}, hz => tg => hm => d1 => d2 => fn => {==})
          %Equal.sym(U32, Hp.Tg(m2, c), Hp.Tg(m, c), etg) :
            {SS.V.keep(U32.is_zero(c), Hp.V.build(U32.to_nat(_), x, m2, c, d, Hp.V.quan(Hp.Qn(m2, c)),
              ec => None{}, ec => None{}, tg => d1 => d2 => fn => None{}), x, meta, m2, c, d) == SS.V.tm(1n, x, meta, m, c, d) : Maybe<&2, Bk.Term>}
          %Equal.sym(U32, Hp.Qn(m2, c), Hp.Qn(m, c), eqn) :
            {SS.V.keep(U32.is_zero(c), Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m2, c, d, Hp.V.quan(_),
              ec => None{}, ec => None{}, tg => d1 => d2 => fn => None{}), x, meta, m2, c, d) == SS.V.tm(1n, x, meta, m, c, d) : Maybe<&2, Bk.Term>}
          %Equal.sym(Maybe<&2, Bk.Term>, rb2b, rb1, erbb) :
            {SS.V.keep(U32.is_zero(c), _, x, meta, m2, c, d) == SS.V.keep(U32.is_zero(c), rb1, x, meta, m, c, d) : Maybe<&2, Bk.Term>}
          si.vframe.keep1(U32.is_zero(c), rb1, x, meta, m, m2, c, d, e0, e2, e3, hbf, {==}))
    case 2n+(+f2):
      +mk = Hp.V.mask(m, c)
      +p = Hp.Fd(3n, m, c)
      +p2 = Hp.Fd(3n, m2, c)
      +rest = Hp.V.app(U32.and(mk, 1), Hp.V.cells(1n+f2, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(mk, 2), Hp.V.cells(1n+f2, m, p), []))
      +hs = K.bool.and_l(Hp.V.same(m, m2, c), Hp.Agree(rest, m, m2), a)
      +ar = K.bool.and_r(Hp.V.same(m, m2, c), Hp.Agree(rest, m, m2), a)
      +e0 = HpV.agree.same.f0(m, m2, c, hs)
      +e2 = HpV.agree.same.f2(m, m2, c, hs)
      +e3 = HpV.agree.same.f3(m, m2, c, hs)
      K.bool.case(Hp.Fl(m, c, Mc.F.build()), {SS.V.tm(2n+f2, x, meta, m2, c, d) == SS.V.tm(2n+f2, x, meta, m, c, d) : Maybe<&2, Bk.Term>},
        hbt =>
          +hbt2 = Equal.trans(Bool, Hp.Fl(m2, c, Mc.F.build()), Hp.Fl(m, c, Mc.F.build()), True{},
            Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.build()), 0), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), e0), hbt)
          Equal.trans(Maybe<&2, Bk.Term>, SS.V.tm(2n+f2, x, meta, m2, c, d), None{}, SS.V.tm(2n+f2, x, meta, m, c, d),
            si.vkeep_cg.build_true(U32.is_zero(c),
              Hp.V.build(U32.to_nat(Hp.Tg(m2, c)), x, m2, c, d, Hp.V.quan(Hp.Qn(m2, c)),
                ec => SS.V.tm(1n+f2, x, meta, m2, Hp.Fd(2n, m2, c), ec),
                ec => SS.V.tm(1n+f2, x, meta, m2, p2, ec),
                tg => d1 => d2 => fn => Hp.V.aux(m2, p2, tg, SS.V.tm(f2, x, meta, m2, Hp.Fd(2n, m2, p2), d1), SS.V.tm(f2, x, meta, m2, Hp.Fd(3n, m2, p2), d2), fn)),
              x, meta, m2, c, d, hbt2),
            Equal.sym(Maybe<&2, Bk.Term>, SS.V.tm(2n+f2, x, meta, m, c, d), None{},
              si.vkeep_cg.build_true(U32.is_zero(c),
                Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
                  ec => SS.V.tm(1n+f2, x, meta, m, Hp.Fd(2n, m, c), ec),
                  ec => SS.V.tm(1n+f2, x, meta, m, p, ec),
                  tg => d1 => d2 => fn => Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1), SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), fn)),
                x, meta, m, c, d, hbt))),
        hbf =>
          +etg = Equal.cong(U32, U32, z => U32.and(z, 63), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), e0)
          +eqn = Equal.cong(U32, U32, z => U32.and(U32.shrn(z, 6n), 3), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), e0)
          +efv = Equal.cong(U32, U32, z => U32.shrn(z, 13n), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), e0)
          +emk = HpV.view.mask.no_build(m, c, hbf)
          +ar2 = HpV.agree.app.r(U32.and(mk, 1), Hp.V.cells(1n+f2, m, Hp.Fd(2n, m, c)),
            Hp.V.app(U32.and(mk, 2), Hp.V.cells(1n+f2, m, p), []), m, m2, ar)
          +rb1 = Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
            ec => SS.V.tm(1n+f2, x, meta, m, Hp.Fd(2n, m, c), ec),
            ec => SS.V.tm(1n+f2, x, meta, m, p, ec),
            tg => d1 => d2 => fn => Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1), SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), fn))
          +rb2b = Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m2, c, d, Hp.V.quan(Hp.Qn(m, c)),
            ec => SS.V.tm(1n+f2, x, meta, m2, Hp.Fd(2n, m, c), ec),
            ec => SS.V.tm(1n+f2, x, meta, m2, p, ec),
            tg => d1 => d2 => fn => Hp.V.aux(m2, p, tg, SS.V.tm(f2, x, meta, m2, Hp.Fd(2n, m2, p), d1), SS.V.tm(f2, x, meta, m2, Hp.Fd(3n, m2, p), d2), fn))
          +erbb = HpV.view.frame.build(U32.to_nat(Hp.Tg(m, c)), x, m, m2, c, d, Hp.V.quan(Hp.Qn(m, c)),
            ec => SS.V.tm(1n+f2, x, meta, m, Hp.Fd(2n, m, c), ec),
            ec => SS.V.tm(1n+f2, x, meta, m, p, ec),
            tg => d1 => d2 => fn => Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1), SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), fn),
            ec => SS.V.tm(1n+f2, x, meta, m2, Hp.Fd(2n, m, c), ec),
            ec => SS.V.tm(1n+f2, x, meta, m2, p, ec),
            tg => d1 => d2 => fn => Hp.V.aux(m2, p, tg, SS.V.tm(f2, x, meta, m2, Hp.Fd(2n, m2, p), d1), SS.V.tm(f2, x, meta, m2, Hp.Fd(3n, m2, p), d2), fn),
            {==}, efv, e2, e3,
            hz => ec => SI.vtm.frame(1n+f2, x, meta, m, m2, Hp.Fd(2n, m, c), ec,
              HpV.agree.app.l(U32.and(mk, 1), Hp.V.cells(1n+f2, m, Hp.Fd(2n, m, c)),
                Hp.V.app(U32.and(mk, 2), Hp.V.cells(1n+f2, m, p), []), m, m2,
                (%Equal.sym(U32, mk, Hs.Tbl.mask(Hp.Tg(m, c)), emk) : {U32.is_zero(U32.and(_, 1)) == False{} : Bool}; hz), ar)),
            hz => ec => SI.vtm.frame(1n+f2, x, meta, m, m2, p, ec,
              HpV.agree.app.l(U32.and(mk, 2), Hp.V.cells(1n+f2, m, p), [], m, m2,
                (%Equal.sym(U32, mk, Hs.Tbl.mask(Hp.Tg(m, c)), emk) : {U32.is_zero(U32.and(_, 2)) == False{} : Bool}; hz), ar2)),
            hz => tg => htg_mk => d1 => d2 => fn => si.vframe.aux(f2, x, meta, m, m2, p, tg, d1, d2, fn, htg_mk,
              HpV.agree.app.l(U32.and(mk, 2), Hp.V.cells(1n+f2, m, p), [], m, m2,
                (%Equal.sym(U32, mk, Hs.Tbl.mask(Hp.Tg(m, c)), emk) : {U32.is_zero(U32.and(_, 2)) == False{} : Bool}; hz), ar2),
              ap2 => SI.vtm.frame(f2, x, meta, m, m2, Hp.Fd(2n, m, p), d1, ap2),
              ap3 => SI.vtm.frame(f2, x, meta, m, m2, Hp.Fd(3n, m, p), d2, ap3)))
          %Equal.sym(U32, Hp.Tg(m2, c), Hp.Tg(m, c), etg) :
            {SS.V.keep(U32.is_zero(c), Hp.V.build(U32.to_nat(_), x, m2, c, d, Hp.V.quan(Hp.Qn(m2, c)),
              ec => SS.V.tm(1n+f2, x, meta, m2, Hp.Fd(2n, m2, c), ec),
              ec => SS.V.tm(1n+f2, x, meta, m2, p2, ec),
              tg => d1 => d2 => fn => Hp.V.aux(m2, p2, tg, SS.V.tm(f2, x, meta, m2, Hp.Fd(2n, m2, p2), d1), SS.V.tm(f2, x, meta, m2, Hp.Fd(3n, m2, p2), d2), fn)),
              x, meta, m2, c, d) == SS.V.tm(2n+f2, x, meta, m, c, d) : Maybe<&2, Bk.Term>}
          %Equal.sym(U32, Hp.Qn(m2, c), Hp.Qn(m, c), eqn) :
            {SS.V.keep(U32.is_zero(c), Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m2, c, d, Hp.V.quan(_),
              ec => SS.V.tm(1n+f2, x, meta, m2, Hp.Fd(2n, m2, c), ec),
              ec => SS.V.tm(1n+f2, x, meta, m2, p2, ec),
              tg => d1 => d2 => fn => Hp.V.aux(m2, p2, tg, SS.V.tm(f2, x, meta, m2, Hp.Fd(2n, m2, p2), d1), SS.V.tm(f2, x, meta, m2, Hp.Fd(3n, m2, p2), d2), fn)),
              x, meta, m2, c, d) == SS.V.tm(2n+f2, x, meta, m, c, d) : Maybe<&2, Bk.Term>}
          %Equal.sym(U32, Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), e2) :
            {SS.V.keep(U32.is_zero(c), Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m2, c, d, Hp.V.quan(Hp.Qn(m, c)),
              ec => SS.V.tm(1n+f2, x, meta, m2, _, ec),
              ec => SS.V.tm(1n+f2, x, meta, m2, p2, ec),
              tg => d1 => d2 => fn => Hp.V.aux(m2, p2, tg, SS.V.tm(f2, x, meta, m2, Hp.Fd(2n, m2, p2), d1), SS.V.tm(f2, x, meta, m2, Hp.Fd(3n, m2, p2), d2), fn)),
              x, meta, m2, c, d) == SS.V.tm(2n+f2, x, meta, m, c, d) : Maybe<&2, Bk.Term>}
          %Equal.sym(U32, p2, p, e3) :
            {SS.V.keep(U32.is_zero(c), Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m2, c, d, Hp.V.quan(Hp.Qn(m, c)),
              ec => SS.V.tm(1n+f2, x, meta, m2, Hp.Fd(2n, m, c), ec),
              ec => SS.V.tm(1n+f2, x, meta, m2, _, ec),
              tg => d1 => d2 => fn => Hp.V.aux(m2, _, tg, SS.V.tm(f2, x, meta, m2, Hp.Fd(2n, m2, _), d1), SS.V.tm(f2, x, meta, m2, Hp.Fd(3n, m2, _), d2), fn)),
              x, meta, m2, c, d) == SS.V.tm(2n+f2, x, meta, m, c, d) : Maybe<&2, Bk.Term>}
          %Equal.sym(Maybe<&2, Bk.Term>, rb2b, rb1, erbb) :
            {SS.V.keep(U32.is_zero(c), _, x, meta, m2, c, d) == SS.V.keep(U32.is_zero(c), rb1, x, meta, m, c, d) : Maybe<&2, Bk.Term>}
          si.vframe.keep2(U32.is_zero(c), rb1, f2, x, meta, m, m2, c, d, e0, e2, e3, hbf, ar))

def si.img_ok.at.frame.go(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +t: Bk.Term,
  h307: N.Le(307n, U32.to_nat(Hp.Cx.im(x))), hg: N.Le(1n, g),
  +ha1: {I.ImgOK.agree.go(282n, 1, m, m2) == True{} : Bool},
  +ha2: {I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2) == True{} : Bool},
  +hat: {SS.ImgOK.at(g, x, meta, m, c, t) == True{} : Bool}) ->
  {SS.ImgOK.at(g, x, meta, m2, c, t) == True{} : Bool}:
  +hst = IP.img.bool.and3_1(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(SS.V.tm(g, x, meta, m, c, 0n), t),
    Hp.ImgOK.within(Hp.V.cells(g, m, c), x), hat)
  +hvi = IP.img.bool.and3_2(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(SS.V.tm(g, x, meta, m, c, 0n), t),
    Hp.ImgOK.within(Hp.V.cells(g, m, c), x), hat)
  +hwi = IP.img.bool.and3_3(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(SS.V.tm(g, x, meta, m, c, 0n), t),
    Hp.ImgOK.within(Hp.V.cells(g, m, c), x), hat)
  +hag = IP.img.frame.agree(Hp.V.cells(g, m, c), x, m, m2, h307, ha1, ha2, hwi)
  +e0 = IP.img.same.f0(m, m2, c, IP.img.frame.agree_head(g, m, m2, c, hg, hag))
  +hst2 = Equal.trans(Bool, Hp.Fl(m2, c, Mc.F.static()), Hp.Fl(m, c, Mc.F.static()), True{},
    Equal.cong(U32, Bool, w => U32.is_ne(U32.and(w, Mc.F.static()), 0), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), e0), hst)
  +etm = SI.vtm.frame(g, x, meta, m, m2, c, 0n, hag)
  +hvi2 = Equal.trans(Bool, Hp.V.is(SS.V.tm(g, x, meta, m2, c, 0n), t), Hp.V.is(SS.V.tm(g, x, meta, m, c, 0n), t), True{},
    Equal.cong(Maybe<&2, Bk.Term>, Bool, r => Hp.V.is(r, t), SS.V.tm(g, x, meta, m2, c, 0n), SS.V.tm(g, x, meta, m, c, 0n), etm), hvi)
  +ecells = IP.img.frame.cells(g, m, m2, c, hag)
  +hwi2 = Equal.trans(Bool, Hp.ImgOK.within(Hp.V.cells(g, m2, c), x), Hp.ImgOK.within(Hp.V.cells(g, m, c), x), True{},
    Equal.cong(List<&2, U32>, Bool, cs => Hp.ImgOK.within(cs, x), Hp.V.cells(g, m2, c), Hp.V.cells(g, m, c), ecells), hwi)
  IP.img.bool.and3_i(Hp.Fl(m2, c, Mc.F.static()), Hp.V.is(SS.V.tm(g, x, meta, m2, c, 0n), t),
    Hp.ImgOK.within(Hp.V.cells(g, m2, c), x), hst2, hvi2, hwi2)


def si.agree.split(+x: Hp.Cx, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +ha: {I.ImgOK.agree(x, m, m2) == True{} : Bool}, -G: Type,
  k: @+h307n:N.Le(307n, U32.to_nat(Hp.Cx.im(x))) ->
     @+ha1:{I.ImgOK.agree.go(282n, 1, m, m2) == True{} : Bool} ->
     @+hat:{I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2) == True{} : Bool} ->
     @+ha2:{I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2) == True{} : Bool} -> G) -> G:
  +h307n = IP.img.u32.le_le(307, Hp.Cx.im(x), h307)
  K.bool.case(U32.is_lt(Hp.Cx.im(x), 307), G,
    +hlt =>
      +hltn = IP.img.u32.lt_le(Hp.Cx.im(x), 307, hlt)
      Empty.absurd(G, si.le_succ_self(307n, N.le_trans(308n, 1n+U32.to_nat(Hp.Cx.im(x)), 307n, h307n, hltn))),
    +hnlt =>
      +ha0 : {I.ImgOK.agree.go(282n, 1, m, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2) &&
              I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2) == True{} : Bool} =
        (%hnlt : {_ || (I.ImgOK.agree.go(282n, 1, m, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2) &&
          I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2)) == True{} : Bool}; I.ImgOK.agree.unf(x, m, m2, ha))
      k(h307n,
        IP.img.bool.and3_1(I.ImgOK.agree.go(282n, 1, m, m2), I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2),
          I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2), ha0),
        IP.img.bool.and3_2(I.ImgOK.agree.go(282n, 1, m, m2), I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2),
          I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2), ha0),
        IP.img.bool.and3_3(I.ImgOK.agree.go(282n, 1, m, m2), I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2),
          I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2), ha0)))

def SI.img_ok.at.frame(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +t: Bk.Term,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +ha: {I.ImgOK.agree(x, m, m2) == True{} : Bool},
  +hat: {SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, m, c, t) == True{} : Bool}) ->
  {SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, m2, c, t) == True{} : Bool}:
  si.agree.split(x, m, m2, h307, ha, {SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, m2, c, t) == True{} : Bool},
    +h307n => +ha1 => +_ => +ha2 =>
      si.img_ok.at.frame.go(U32.to_nat(Hp.Cx.im(x)), x, meta, m, m2, c, t, h307n,
        N.le_trans(1n, 307n, U32.to_nat(Hp.Cx.im(x)), Unit{}, h307n), ha1, ha2, hat))

def si.img_ok.lab.frame(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +i: U32, +k: List<&2, Word(8n)>,
  h307: N.Le(307n, U32.to_nat(Hp.Cx.im(x))), hg: N.Le(1n, g),
  h1: N.Le(1n, U32.to_nat(Mc.I.lab(i))), h282: N.Le(U32.to_nat(Mc.I.lab(i)), 282n),
  +ha1: {I.ImgOK.agree.go(282n, 1, m, m2) == True{} : Bool},
  +ha2: {I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2) == True{} : Bool},
  +hl: {SS.ImgOK.lab(g, x, meta, m, i, k) == True{} : Bool}) ->
  {SS.ImgOK.lab(g, x, meta, m2, i, k) == True{} : Bool}:
  +hf2 = K.bool.and_l(U32.is_eq(Hp.Fd(2n, m, Mc.I.lab(i)), i), SS.ImgOK.at(g, x, meta, m, Mc.I.lab(i), Bk.Term.Lab{k}), hl)
  +hat = K.bool.and_r(U32.is_eq(Hp.Fd(2n, m, Mc.I.lab(i)), i), SS.ImgOK.at(g, x, meta, m, Mc.I.lab(i), Bk.Term.Lab{k}), hl)
  +e2 = IP.img.same.f2(m, m2, Mc.I.lab(i), IP.img.frame.same.lo(m, m2, Mc.I.lab(i), ha1, h1, h282))
  +hf2_2 = Equal.trans(Bool, U32.is_eq(Hp.Fd(2n, m2, Mc.I.lab(i)), i), U32.is_eq(Hp.Fd(2n, m, Mc.I.lab(i)), i), True{},
    Equal.cong(U32, Bool, w => U32.is_eq(w, i), Hp.Fd(2n, m2, Mc.I.lab(i)), Hp.Fd(2n, m, Mc.I.lab(i)), e2), hf2)
  K.bool.and_i(U32.is_eq(Hp.Fd(2n, m2, Mc.I.lab(i)), i), SS.ImgOK.at(g, x, meta, m2, Mc.I.lab(i), Bk.Term.Lab{k}),
    hf2_2, si.img_ok.at.frame.go(g, x, meta, m, m2, Mc.I.lab(i), Bk.Term.Lab{k}, h307, hg, ha1, ha2, hat))

def si.img_ok.fixed.frame(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h307: N.Le(307n, U32.to_nat(Hp.Cx.im(x))), +hg: N.Le(1n, g),
  +ha1: {I.ImgOK.agree.go(282n, 1, m, m2) == True{} : Bool},
  +ha2: {I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2) == True{} : Bool},
  +hf: {SS.ImgOK.fixed(g, x, meta, m) == True{} : Bool}) ->
  {SS.ImgOK.fixed(g, x, meta, m2) == True{} : Bool}:
  +p1 = SS.ImgOK.lab(g, x, meta, m, Mc.N.unit(), Pg.Program.name.unit())
  +q1 = SS.ImgOK.lab(g, x, meta, m2, Mc.N.unit(), Pg.Program.name.unit())
  +p2 = p1 && SS.ImgOK.lab(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil())
  +q2 = q1 && SS.ImgOK.lab(g, x, meta, m2, Mc.N.nil(), Pg.Program.name.nil())
  +p3 = p2 && SS.ImgOK.lab(g, x, meta, m, Mc.N.con(), Pg.Program.name.con())
  +q3 = q2 && SS.ImgOK.lab(g, x, meta, m2, Mc.N.con(), Pg.Program.name.con())
  +p4 = p3 && SS.ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil())
  +q4 = q3 && SS.ImgOK.lab(g, x, meta, m2, Mc.N.wnil(), Pg.Program.name.wnil())
  +p5 = p4 && SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon())
  +q5 = q4 && SS.ImgOK.lab(g, x, meta, m2, Mc.N.wcon(), Pg.Program.name.wcon())
  +p6 = p5 && SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true())
  +q6 = q5 && SS.ImgOK.lab(g, x, meta, m2, Mc.N.true(), Pg.Program.name.true())
  +p7 = p6 && SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false())
  +q7 = q6 && SS.ImgOK.lab(g, x, meta, m2, Mc.N.false(), Pg.Program.name.false())
  +p8 = p7 && SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{}))
  +q8 = q7 && SS.ImgOK.lab(g, x, meta, m2, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{}))
  +p9 = p8 && SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{}))
  +q9 = q8 && SS.ImgOK.lab(g, x, meta, m2, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{}))
  +p10 = p9 && SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{}))
  +q10 = q9 && SS.ImgOK.lab(g, x, meta, m2, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{}))
  +p11 = p10 && SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main())
  +q11 = q10 && SS.ImgOK.lab(g, x, meta, m2, Mc.N.main(), Pg.Program.name.main())
  +p12 = p11 && SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32())
  +q12 = q11 && SS.ImgOK.lab(g, x, meta, m2, Mc.N.u32(), Mc.Img.name.u32())
  +p13 = p12 && SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero())
  +q13 = q12 && SS.ImgOK.lab(g, x, meta, m2, Mc.N.zero(), Mc.Img.name.zero())
  +p14 = p13 && SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ())
  +q14 = q13 && SS.ImgOK.lab(g, x, meta, m2, Mc.N.succ(), Mc.Img.name.succ())
  +p15 = p14 && SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt())
  +q15 = q14 && SS.ImgOK.lab(g, x, meta, m2, Mc.N.lt(), Mc.Img.name.lt())
  +p16 = p15 && SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq())
  +q16 = q15 && SS.ImgOK.lab(g, x, meta, m2, Mc.N.eq(), Mc.Img.name.eq())
  +p17 = p16 && SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt())
  +q17 = q16 && SS.ImgOK.lab(g, x, meta, m2, Mc.N.gt(), Mc.Img.name.gt())
  +p18 = p17 && SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([]))
  +q18 = q17 && SS.ImgOK.at(g, x, meta, m2, Mc.I.nil(), Pg.Program.bytes([]))
  +p19 = p18 && SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{}))
  +q19 = q18 && SS.ImgOK.at(g, x, meta, m2, Mc.I.true(), Pg.Program.bit(True{}))
  +p20 = p19 && SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{}))
  +q20 = q19 && SS.ImgOK.at(g, x, meta, m2, Mc.I.false(), Pg.Program.bit(False{}))
  +p21 = p20 && SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{}))
  +q21 = q20 && SS.ImgOK.at(g, x, meta, m2, Mc.I.wnil(), Pg.Program.word(0n, WNil{}))
  +p22 = p21 && SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n))
  +q22 = q21 && SS.ImgOK.at(g, x, meta, m2, Mc.I.zero(), Hp.V.nat(0n))
  +p23 = p22 && SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), []))
  +q23 = q22 && SS.ImgOK.at(g, x, meta, m2, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), []))
  +p24 = p23 && SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), []))
  +q24 = q23 && SS.ImgOK.at(g, x, meta, m2, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), []))
  +p25 = p24 && SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), []))
  +q25 = q24 && SS.ImgOK.at(g, x, meta, m2, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), []))
  si.and_map(p25, SS.ImgOK.at(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}),
    q25, SS.ImgOK.at(g, x, meta, m2, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), hf,
    h25 => si.and_map(p24, SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])),
      q24, SS.ImgOK.at(g, x, meta, m2, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), h25,
    h24 => si.and_map(p23, SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])),
      q23, SS.ImgOK.at(g, x, meta, m2, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), h24,
    h23 => si.and_map(p22, SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])),
      q22, SS.ImgOK.at(g, x, meta, m2, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), h23,
    h22 => si.and_map(p21, SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)),
      q21, SS.ImgOK.at(g, x, meta, m2, Mc.I.zero(), Hp.V.nat(0n)), h22,
    h21 => si.and_map(p20, SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})),
      q20, SS.ImgOK.at(g, x, meta, m2, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), h21,
    h20 => si.and_map(p19, SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})),
      q19, SS.ImgOK.at(g, x, meta, m2, Mc.I.false(), Pg.Program.bit(False{})), h20,
    h19 => si.and_map(p18, SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})),
      q18, SS.ImgOK.at(g, x, meta, m2, Mc.I.true(), Pg.Program.bit(True{})), h19,
    h18 => si.and_map(p17, SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])),
      q17, SS.ImgOK.at(g, x, meta, m2, Mc.I.nil(), Pg.Program.bytes([])), h18,
    h17 => si.and_map(p16, SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()), q16, SS.ImgOK.lab(g, x, meta, m2, Mc.N.gt(), Mc.Img.name.gt()), h17,
    h16 => si.and_map(p15, SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()), q15, SS.ImgOK.lab(g, x, meta, m2, Mc.N.eq(), Mc.Img.name.eq()), h16,
    h15 => si.and_map(p14, SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()), q14, SS.ImgOK.lab(g, x, meta, m2, Mc.N.lt(), Mc.Img.name.lt()), h15,
    h14 => si.and_map(p13, SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()), q13, SS.ImgOK.lab(g, x, meta, m2, Mc.N.succ(), Mc.Img.name.succ()), h14,
    h13 => si.and_map(p12, SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()), q12, SS.ImgOK.lab(g, x, meta, m2, Mc.N.zero(), Mc.Img.name.zero()), h13,
    h12 => si.and_map(p11, SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()), q11, SS.ImgOK.lab(g, x, meta, m2, Mc.N.u32(), Mc.Img.name.u32()), h12,
    h11 => si.and_map(p10, SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()), q10, SS.ImgOK.lab(g, x, meta, m2, Mc.N.main(), Pg.Program.name.main()), h11,
    h10 => si.and_map(p9, SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})), q9, SS.ImgOK.lab(g, x, meta, m2, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})), h10,
    h9 => si.and_map(p8, SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})), q8, SS.ImgOK.lab(g, x, meta, m2, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})), h9,
    h8 => si.and_map(p7, SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})), q7, SS.ImgOK.lab(g, x, meta, m2, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})), h8,
    h7 => si.and_map(p6, SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false()), q6, SS.ImgOK.lab(g, x, meta, m2, Mc.N.false(), Pg.Program.name.false()), h7,
    h6 => si.and_map(p5, SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true()), q5, SS.ImgOK.lab(g, x, meta, m2, Mc.N.true(), Pg.Program.name.true()), h6,
    h5 => si.and_map(p4, SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon()), q4, SS.ImgOK.lab(g, x, meta, m2, Mc.N.wcon(), Pg.Program.name.wcon()), h5,
    h4 => si.and_map(p3, SS.ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil()), q3, SS.ImgOK.lab(g, x, meta, m2, Mc.N.wnil(), Pg.Program.name.wnil()), h4,
    h3 => si.and_map(p2, SS.ImgOK.lab(g, x, meta, m, Mc.N.con(), Pg.Program.name.con()), q2, SS.ImgOK.lab(g, x, meta, m2, Mc.N.con(), Pg.Program.name.con()), h3,
    h2 => si.and_map(p1, SS.ImgOK.lab(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil()), q1, SS.ImgOK.lab(g, x, meta, m2, Mc.N.nil(), Pg.Program.name.nil()), h2,
      (hl => si.img_ok.lab.frame(g, x, meta, m, m2, Mc.N.unit(), Pg.Program.name.unit(), h307, hg, Unit{}, Unit{}, ha1, ha2, hl)), (hl => si.img_ok.lab.frame(g, x, meta, m, m2, Mc.N.nil(), Pg.Program.name.nil(), h307, hg, Unit{}, Unit{}, ha1, ha2, hl))),
      (hl => si.img_ok.lab.frame(g, x, meta, m, m2, Mc.N.con(), Pg.Program.name.con(), h307, hg, Unit{}, Unit{}, ha1, ha2, hl))), (hl => si.img_ok.lab.frame(g, x, meta, m, m2, Mc.N.wnil(), Pg.Program.name.wnil(), h307, hg, Unit{}, Unit{}, ha1, ha2, hl))),
      (hl => si.img_ok.lab.frame(g, x, meta, m, m2, Mc.N.wcon(), Pg.Program.name.wcon(), h307, hg, Unit{}, Unit{}, ha1, ha2, hl))), (hl => si.img_ok.lab.frame(g, x, meta, m, m2, Mc.N.true(), Pg.Program.name.true(), h307, hg, Unit{}, Unit{}, ha1, ha2, hl))),
      (hl => si.img_ok.lab.frame(g, x, meta, m, m2, Mc.N.false(), Pg.Program.name.false(), h307, hg, Unit{}, Unit{}, ha1, ha2, hl))), (hl => si.img_ok.lab.frame(g, x, meta, m, m2, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{}), h307, hg, Unit{}, Unit{}, ha1, ha2, hl))),
      (hl => si.img_ok.lab.frame(g, x, meta, m, m2, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{}), h307, hg, Unit{}, Unit{}, ha1, ha2, hl))), (hl => si.img_ok.lab.frame(g, x, meta, m, m2, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{}), h307, hg, Unit{}, Unit{}, ha1, ha2, hl))),
      (hl => si.img_ok.lab.frame(g, x, meta, m, m2, Mc.N.main(), Pg.Program.name.main(), h307, hg, Unit{}, Unit{}, ha1, ha2, hl))), (hl => si.img_ok.lab.frame(g, x, meta, m, m2, Mc.N.u32(), Mc.Img.name.u32(), h307, hg, Unit{}, Unit{}, ha1, ha2, hl))),
      (hl => si.img_ok.lab.frame(g, x, meta, m, m2, Mc.N.zero(), Mc.Img.name.zero(), h307, hg, Unit{}, Unit{}, ha1, ha2, hl))), (hl => si.img_ok.lab.frame(g, x, meta, m, m2, Mc.N.succ(), Mc.Img.name.succ(), h307, hg, Unit{}, Unit{}, ha1, ha2, hl))),
      (hl => si.img_ok.lab.frame(g, x, meta, m, m2, Mc.N.lt(), Mc.Img.name.lt(), h307, hg, Unit{}, Unit{}, ha1, ha2, hl))), (hl => si.img_ok.lab.frame(g, x, meta, m, m2, Mc.N.eq(), Mc.Img.name.eq(), h307, hg, Unit{}, Unit{}, ha1, ha2, hl))),
      (hl => si.img_ok.lab.frame(g, x, meta, m, m2, Mc.N.gt(), Mc.Img.name.gt(), h307, hg, Unit{}, Unit{}, ha1, ha2, hl))),
      (ha => si.img_ok.at.frame.go(g, x, meta, m, m2, Mc.I.nil(), Pg.Program.bytes([]), h307, hg, ha1, ha2, ha))), (ha => si.img_ok.at.frame.go(g, x, meta, m, m2, Mc.I.true(), Pg.Program.bit(True{}), h307, hg, ha1, ha2, ha))),
      (ha => si.img_ok.at.frame.go(g, x, meta, m, m2, Mc.I.false(), Pg.Program.bit(False{}), h307, hg, ha1, ha2, ha))), (ha => si.img_ok.at.frame.go(g, x, meta, m, m2, Mc.I.wnil(), Pg.Program.word(0n, WNil{}), h307, hg, ha1, ha2, ha))),
      (ha => si.img_ok.at.frame.go(g, x, meta, m, m2, Mc.I.zero(), Hp.V.nat(0n), h307, hg, ha1, ha2, ha))), (ha => si.img_ok.at.frame.go(g, x, meta, m, m2, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), []), h307, hg, ha1, ha2, ha))),
      (ha => si.img_ok.at.frame.go(g, x, meta, m, m2, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), []), h307, hg, ha1, ha2, ha))), (ha => si.img_ok.at.frame.go(g, x, meta, m, m2, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), []), h307, hg, ha1, ha2, ha))),
      (ha => si.img_ok.at.frame.go(g, x, meta, m, m2, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}, h307, hg, ha1, ha2, ha)))

def si.img_ok.bodies.frame(dl: List<&2, Bk.Def>, +g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +at: U32,
  +h307: N.Le(307n, U32.to_nat(Hp.Cx.im(x))), +hg: N.Le(1n, g),
  +ha1: {I.ImgOK.agree.go(282n, 1, m, m2) == True{} : Bool},
  +ha2: {I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2) == True{} : Bool},
  +hb: {SS.ImgOK.bodies(dl, g, x, meta, m, at) == True{} : Bool}) ->
  {SS.ImgOK.bodies(dl, g, x, meta, m2, at) == True{} : Bool}:
  match dl:
    case Nil{}:
      IP.img.cg.lframe(x, m, m2, ha1, ha2, hb)
    case Con{Bk.Def{_, _, +v, _}, rest}:
      +nxt = U32.add(at, Mc.Img.size(v))
      +h1 = IP.img.bool.and4_1(Bool.not(U32.is_zero(at)), U32.is_le(at, Hp.Cx.im(x)),
        SS.ImgOK.at(g, x, meta, m, at, v), SS.ImgOK.bodies(rest, g, x, meta, m, nxt), hb)
      +h2 = IP.img.bool.and4_2(Bool.not(U32.is_zero(at)), U32.is_le(at, Hp.Cx.im(x)),
        SS.ImgOK.at(g, x, meta, m, at, v), SS.ImgOK.bodies(rest, g, x, meta, m, nxt), hb)
      +h3 = IP.img.bool.and4_3(Bool.not(U32.is_zero(at)), U32.is_le(at, Hp.Cx.im(x)),
        SS.ImgOK.at(g, x, meta, m, at, v), SS.ImgOK.bodies(rest, g, x, meta, m, nxt), hb)
      +h4 = IP.img.bool.and4_4(Bool.not(U32.is_zero(at)), U32.is_le(at, Hp.Cx.im(x)),
        SS.ImgOK.at(g, x, meta, m, at, v), SS.ImgOK.bodies(rest, g, x, meta, m, nxt), hb)
      IP.img.bool.and4_i(Bool.not(U32.is_zero(at)), U32.is_le(at, Hp.Cx.im(x)),
        SS.ImgOK.at(g, x, meta, m2, at, v), SS.ImgOK.bodies(rest, g, x, meta, m2, nxt),
        h1, h2, si.img_ok.at.frame.go(g, x, meta, m, m2, at, v, h307, hg, ha1, ha2, h3),
        si.img_ok.bodies.frame(rest, g, x, meta, m, m2, nxt, h307, hg, ha1, ha2, h4))

# Theorem 1c: Frame invariance of SS.ImgOK under I.ImgOK.agree
def SI.img_ok.frame(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h: {SS.ImgOK(x, meta, m) == True{} : Bool},
  +a: {I.ImgOK.agree(x, m, m2) == True{} : Bool}) ->
  {SS.ImgOK(x, meta, m2) == True{} : Bool}:
  +g = U32.to_nat(Hp.Cx.im(x))
  +h1 = IP.img.bool.and5_1(U32.is_le(307, Hp.Cx.im(x)), SS.ImgOK.fixed(g, x, meta, m),
    Hp.ImgOK.bytes(256n, 0, m), Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()),
    SS.ImgOK.bodies(Hp.Cx.ds(x), g, x, meta, m, Mc.I.book()), h)
  +h2 = IP.img.bool.and5_2(U32.is_le(307, Hp.Cx.im(x)), SS.ImgOK.fixed(g, x, meta, m),
    Hp.ImgOK.bytes(256n, 0, m), Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()),
    SS.ImgOK.bodies(Hp.Cx.ds(x), g, x, meta, m, Mc.I.book()), h)
  +h3 = IP.img.bool.and5_3(U32.is_le(307, Hp.Cx.im(x)), SS.ImgOK.fixed(g, x, meta, m),
    Hp.ImgOK.bytes(256n, 0, m), Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()),
    SS.ImgOK.bodies(Hp.Cx.ds(x), g, x, meta, m, Mc.I.book()), h)
  +h4 = IP.img.bool.and5_4(U32.is_le(307, Hp.Cx.im(x)), SS.ImgOK.fixed(g, x, meta, m),
    Hp.ImgOK.bytes(256n, 0, m), Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()),
    SS.ImgOK.bodies(Hp.Cx.ds(x), g, x, meta, m, Mc.I.book()), h)
  +h5 = IP.img.bool.and5_5(U32.is_le(307, Hp.Cx.im(x)), SS.ImgOK.fixed(g, x, meta, m),
    Hp.ImgOK.bytes(256n, 0, m), Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()),
    SS.ImgOK.bodies(Hp.Cx.ds(x), g, x, meta, m, Mc.I.book()), h)
  si.agree.split(x, m, m2, h1, a, {SS.ImgOK(x, meta, m2) == True{} : Bool},
    +h307n => +ha1 => +hat => +ha2 =>
      +hg = N.le_trans(1n, 307n, g, Unit{}, h307n)
      IP.img.bool.and5_i(U32.is_le(307, Hp.Cx.im(x)), SS.ImgOK.fixed(g, x, meta, m2),
        Hp.ImgOK.bytes(256n, 0, m2), Hp.ImgOK.table(Mc.Img.table([]), m2, Mc.I.table()),
        SS.ImgOK.bodies(Hp.Cx.ds(x), g, x, meta, m2, Mc.I.book()),
        h1, si.img_ok.fixed.frame(g, x, meta, m, m2, h307n, hg, ha1, ha2, h2),
        IP.img.frame.bytes(256n, 0, Mc.I.cache(), m, m2, {==}, IP.img.agree.go.drop(26n, 256n, 1, m, m2, ha1), h3),
        IP.img.frame.table(Mc.Img.table([]), m, m2, Mc.I.table(), hat, h4),
        si.img_ok.bodies.frame(Hp.Cx.ds(x), g, x, meta, m, m2, Mc.I.book(), h307n, hg, ha1, ha2, h5)))

# Theorem 1d: Def-body lookup from SS.ImgOK
def SI.ImgOK.ref.of(r: Maybe<Bk.Def>, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32) -> Bool:
  match r:
    case Some{Bk.Def{_, _, +v, _}}:
      Hp.V.img(x, m, c) && Hp.V.is(SS.V.tm(U32.to_nat(Hp.Cx.im(x)), x, meta, m, c, 0n), v) &&
        Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Hp.Cx.im(x)), m, c), x)
    case None{}:
      U32.is_zero(c)

def si.img_ok.ref.go(dl: List<&2, Bk.Def>, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +k: List<&2, Word(8n)>, +at: U32,
  +hb: {SS.ImgOK.bodies(dl, U32.to_nat(Hp.Cx.im(x)), x, meta, m, at) == True{} : Bool}) ->
  {SI.ImgOK.ref.of(El.Book.get(dl, k), x, meta, m, Mc.Img.ref(Mc.Img.defs(dl, at), k)) == True{} : Bool}:
  match dl:
    case Nil{}:
      {==}
    case Con{Bk.Def{+dk, +dT, +dv, +dop}, +rest}:
      +nxt = U32.add(at, Mc.Img.size(dv))
      +hnz = IP.img.bool.and4_1(Bool.not(U32.is_zero(at)), U32.is_le(at, Hp.Cx.im(x)),
        SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, m, at, dv),
        SS.ImgOK.bodies(rest, U32.to_nat(Hp.Cx.im(x)), x, meta, m, nxt), hb)
      +hle = IP.img.bool.and4_2(Bool.not(U32.is_zero(at)), U32.is_le(at, Hp.Cx.im(x)),
        SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, m, at, dv),
        SS.ImgOK.bodies(rest, U32.to_nat(Hp.Cx.im(x)), x, meta, m, nxt), hb)
      +hat = IP.img.bool.and4_3(Bool.not(U32.is_zero(at)), U32.is_le(at, Hp.Cx.im(x)),
        SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, m, at, dv),
        SS.ImgOK.bodies(rest, U32.to_nat(Hp.Cx.im(x)), x, meta, m, nxt), hb)
      +hrb = IP.img.bool.and4_4(Bool.not(U32.is_zero(at)), U32.is_le(at, Hp.Cx.im(x)),
        SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, m, at, dv),
        SS.ImgOK.bodies(rest, U32.to_nat(Hp.Cx.im(x)), x, meta, m, nxt), hb)
      K.bool.case(Sd.Name.is_eq(dk, k),
        {SI.ImgOK.ref.of(El.Book.get(Con{Bk.Def{dk, dT, dv, dop}, rest}, k), x, meta, m, Mc.Img.ref(Mc.Img.defs(Con{Bk.Def{dk, dT, dv, dop}, rest}, at), k)) == True{} : Bool},
        +heq =>
          %Equal.sym(Bool, Sd.Name.is_eq(dk, k), True{}, heq) :
            {SI.ImgOK.ref.of(El.Book.get.if(_, Bk.Def{dk, dT, dv, dop}, El.Book.get(rest, k)), x, meta, m,
              Mc.Img.ref.if(_, at, u => Mc.Img.ref(Mc.Img.defs(rest, nxt), k))) == True{} : Bool}
          +hst = IP.img.bool.and3_1(Hp.Fl(m, at, Mc.F.static()), Hp.V.is(SS.V.tm(U32.to_nat(Hp.Cx.im(x)), x, meta, m, at, 0n), dv),
            Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Hp.Cx.im(x)), m, at), x), hat)
          +hvi = IP.img.bool.and3_2(Hp.Fl(m, at, Mc.F.static()), Hp.V.is(SS.V.tm(U32.to_nat(Hp.Cx.im(x)), x, meta, m, at, 0n), dv),
            Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Hp.Cx.im(x)), m, at), x), hat)
          +hwi = IP.img.bool.and3_3(Hp.Fl(m, at, Mc.F.static()), Hp.V.is(SS.V.tm(U32.to_nat(Hp.Cx.im(x)), x, meta, m, at, 0n), dv),
            Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Hp.Cx.im(x)), m, at), x), hat)
          +himg = IP.img.bool.and3_i(Bool.not(U32.is_zero(at)), U32.is_le(at, Hp.Cx.im(x)), Hp.Fl(m, at, Mc.F.static()), hnz, hle, hst)
          IP.img.bool.and3_i(Hp.V.img(x, m, at), Hp.V.is(SS.V.tm(U32.to_nat(Hp.Cx.im(x)), x, meta, m, at, 0n), dv),
            Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Hp.Cx.im(x)), m, at), x), himg, hvi, hwi),
        +hne =>
          %Equal.sym(Bool, Sd.Name.is_eq(dk, k), False{}, hne) :
            {SI.ImgOK.ref.of(El.Book.get.if(_, Bk.Def{dk, dT, dv, dop}, El.Book.get(rest, k)), x, meta, m,
              Mc.Img.ref.if(_, at, u => Mc.Img.ref(Mc.Img.defs(rest, nxt), k))) == True{} : Bool}
          si.img_ok.ref.go(rest, x, meta, m, k, nxt, hrb))

def SI.img_ok.ref(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +k: List<&2, Word(8n)>,
  +him: {SS.ImgOK(x, meta, m) == True{} : Bool}) ->
  {SI.ImgOK.ref.of(El.Book.get(Hp.Cx.ds(x), k), x, meta, m, Mc.Img.ref(Mc.Img.defs(Hp.Cx.ds(x), Mc.I.book()), k)) == True{} : Bool}:
  +g = U32.to_nat(Hp.Cx.im(x))
  +hb = IP.img.bool.and5_5(U32.is_le(307, Hp.Cx.im(x)), SS.ImgOK.fixed(g, x, meta, m),
    Hp.ImgOK.bytes(256n, 0, m), Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()),
    SS.ImgOK.bodies(Hp.Cx.ds(x), g, x, meta, m, Mc.I.book()), him)
  si.img_ok.ref.go(Hp.Cx.ds(x), x, meta, m, k, Mc.I.book(), hb)

# =============================================================================
# Section 2: RefCellsOk(x, meta, m, SI.rc(ds)) and RefCellsOk.frame
# =============================================================================

# Direct proof that a loaded static Ref cell satisfies SS.ImgOK.at
def si.ref_cell.ok.g(g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +nm: List<&2, Word(8n)>,
  h2: N.Le(2n, g),
  +hst: {Hp.Fl(m, c, Mc.F.static()) == True{} : Bool},
  +etg: {Hp.Tg(m, c) == 1 : U32},
  +emk: {Hp.V.mask(m, c) == 0 : U32},
  +hnz: {U32.is_zero(c) == False{} : Bool},
  +hle: {U32.is_le(c, Hp.Cx.im(x)) == True{} : Bool},
  +hin: {Hp.ImgOK.in(x, c) == True{} : Bool},
  +etm: {Hp.V.img.at(Hp.Cx.img(x), c) == Some{Bk.Term.Ref{nm}} : Maybe<&2, Bk.Term>},
  +hchk: {SS.V.chk(x, meta, m, c, 0n, Bk.Term.Ref{nm}) == True{} : Bool}) ->
  {SS.ImgOK.at(g, x, meta, m, c, Bk.Term.Ref{nm}) == True{} : Bool}:
  match g:
    case 0n:
      Empty.absurd({SS.ImgOK.at(0n, x, meta, m, c, Bk.Term.Ref{nm}) == True{} : Bool}, h2)
    case 1n:
      Empty.absurd({SS.ImgOK.at(1n, x, meta, m, c, Bk.Term.Ref{nm}) == True{} : Bool}, h2)
    case 2n+(+f2):
      +ev : {SS.V.tm(2n+f2, x, meta, m, c, 0n) == Some{Bk.Term.Ref{nm}} : Maybe<&2, Bk.Term>} =
        %Equal.sym(U32, Hp.Tg(m, c), 1, etg) :
          {SS.V.keep(U32.is_zero(c), Hp.V.build(U32.to_nat(_), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
            e => SS.V.tm(1n+f2, x, meta, m, Hp.Fd(2n, m, c), e),
            e => SS.V.tm(1n+f2, x, meta, m, Hp.Fd(3n, m, c), e),
            tg => d1 => d2 => fn => Hp.V.aux(m, Hp.Fd(3n, m, c), tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1),
              SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), fn)), x, meta, m, c, 0n) == Some{Bk.Term.Ref{nm}} : Maybe<&2, Bk.Term>}
        %Equal.sym(Bool, U32.is_zero(c), False{}, hnz) :
          {SS.V.keep(_, Hp.V.ref(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c)), x, meta, m, c, 0n) == Some{Bk.Term.Ref{nm}} : Maybe<&2, Bk.Term>}
        %Equal.sym(Bool, U32.is_le(c, Hp.Cx.im(x)), True{}, hle) :
          {SS.V.keep(False{}, Hp.V.ref(_, Hp.V.img.at(Hp.Cx.img(x), c)), x, meta, m, c, 0n) == Some{Bk.Term.Ref{nm}} : Maybe<&2, Bk.Term>}
        %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.img.at(Hp.Cx.img(x), c), Some{Bk.Term.Ref{nm}}, etm) :
          {SS.V.keep(False{}, Hp.V.ref(True{}, _), x, meta, m, c, 0n) == Some{Bk.Term.Ref{nm}} : Maybe<&2, Bk.Term>}
        %Equal.sym(Bool, SS.V.chk(x, meta, m, c, 0n, Bk.Term.Ref{nm}), True{}, hchk) :
          {Bool.pick(Maybe<&2, Bk.Term>, _, Some{Bk.Term.Ref{nm}}, None{}) == Some{Bk.Term.Ref{nm}} : Maybe<&2, Bk.Term>}
        {==}
      +hvi : {Hp.V.is(SS.V.tm(2n+f2, x, meta, m, c, 0n), Bk.Term.Ref{nm}) == True{} : Bool} =
        %Equal.sym(Maybe<&2, Bk.Term>, SS.V.tm(2n+f2, x, meta, m, c, 0n), Some{Bk.Term.Ref{nm}}, ev) :
          {Hp.V.is(_, Bk.Term.Ref{nm}) == True{} : Bool}
        C.term.is_eq_refl(Bk.Term.Ref{nm})
      +hwi : {Hp.ImgOK.within(Hp.V.cells(2n+f2, m, c), x) == True{} : Bool} =
        %Equal.sym(U32, Hp.V.mask(m, c), 0, emk) :
          {Hp.ImgOK.within(Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(1n+f2, m, Hp.Fd(2n, m, c)),
            Hp.V.app(U32.and(_, 2), Hp.V.cells(1n+f2, m, Hp.Fd(3n, m, c)), []))}, x) == True{} : Bool}
        K.bool.and_i(Hp.ImgOK.in(x, c), True{}, hin, {==})
      IP.img.bool.and3_i(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(SS.V.tm(2n+f2, x, meta, m, c, 0n), Bk.Term.Ref{nm}),
        Hp.ImgOK.within(Hp.V.cells(2n+f2, m, c), x), hst, hvi, hwi)

def si.add_sub(a: Nat, b: Nat, h: N.Le(a, b)) -> {Nat.add(a, Nat.sub(b, a)) == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+p 0n:
      Empty.absurd({1n+Nat.add(p, Nat.sub(0n, 1n+p)) == 0n : Nat}, h)
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, Nat.sub(q, p)), q, si.add_sub(p, q, h))

def si.list_get.rep(n: Nat, j: Nat, -A: Data, +a: A, +xs: List<&2, A>, h: N.Le(1n+j, n)) ->
  {List.get(&2, A, List.append(&2, A, List.replicate(A, n, a), xs), j) == Some{a} : Maybe<&2, A>}:
  match n j:
    case 0n _:
      Empty.absurd({List.get(&2, A, xs, j) == Some{a} : Maybe<&2, A>}, h)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      si.list_get.rep(p, q, A, a, xs, h)

def si.terms.tbl_not_ref(+ds: List<&2, Bk.Def>, +c: U32, +nm: List<&2, Word(8n)>,
  +hlo: N.Le(283n, U32.to_nat(c)), +hhi: N.Le(U32.to_nat(c), 307n),
  +hat: {Hp.V.img.at(I.Cx.terms(ds), c) == Some{Bk.Term.Ref{nm}} : Maybe<&2, Bk.Term>}) -> Empty:
  +h1 : N.Le(1n, U32.to_nat(c)) = N.le_trans(1n, 283n, U32.to_nat(c), Unit{}, hlo)
  +ed = IP.st.dec.nat(c, h1)
  +d = U32.to_nat(U32.sub(c, 1))
  +hd_lo : N.Le(282n, d) = (%Equal.sym(Nat, 1n+d, U32.to_nat(c), ed) : N.Le(283n, _); hlo)
  +hd_hi : N.Le(d, 306n) = (%Equal.sym(Nat, 1n+d, U32.to_nat(c), ed) : N.Le(_, 307n); hhi)
  +e26 : {Nat.add(26n, Nat.sub(d, 26n)) == d : Nat} =
    si.add_sub(26n, d, N.le_trans(26n, 282n, d, Unit{}, hd_lo))
  +j = Nat.sub(d, 26n)
  +hsub : N.Le(Nat.add(26n, j), 306n) = (%Equal.sym(Nat, Nat.add(26n, j), d, e26) : N.Le(_, 306n); hd_hi)
  +hj_lt : N.Le(1n+j, 281n) = hsub
  +eefq : {List.get(&2, Bk.Term, I.Cx.terms(ds), d) == Some{Bk.Term.Efq{}} : Maybe<&2, Bk.Term>} =
    %e26 : {List.get(&2, Bk.Term, I.Cx.terms(ds), _) == Some{Bk.Term.Efq{}} : Maybe<&2, Bk.Term>}
    si.list_get.rep(281n, j, Bk.Term, Bk.Term.Efq{}, I.Cx.bodies(ds), hj_lt)
  +ebad = Equal.trans(Maybe<&2, Bk.Term>, Some{Bk.Term.Efq{}}, Hp.V.img.at(I.Cx.terms(ds), c), Some{Bk.Term.Ref{nm}},
    Equal.sym(Maybe<&2, Bk.Term>, List.get(&2, Bk.Term, I.Cx.terms(ds), d), Some{Bk.Term.Efq{}}, eefq), hat)
  +eer = si.some.inj(Bk.Term, Bk.Term.Efq{}, Bk.Term.Ref{nm}, ebad)
  K.bool.ff(Empty, Equal.cong(Bk.Term, Bool, t => si.is_ref(t), Bk.Term.Efq{}, Bk.Term.Ref{nm}, eer))

def si.in_of_ref.out(+ds: List<&2, Bk.Def>, +k: U32, +first: U32, +c: U32,
  +h1: N.Le(1n, U32.to_nat(c)), +hle: N.Le(U32.to_nat(c), U32.to_nat(k)),
  hout: Or(N.Le(1n+U32.to_nat(c), 283n), N.Le(308n, U32.to_nat(c)))) ->
  {Hp.ImgOK.in(I.Cx.of(ds, k, first), c) == True{} : Bool}:
  match hout:
    case Inl{+hlt}:
      K.bool.or_l(U32.is_le(1, c) && U32.is_le(c, 282), U32.is_le(Mc.I.book(), c) && U32.is_le(c, k),
        K.bool.and_i(U32.is_le(1, c), U32.is_le(c, 282), IP.st.le.to(1, c, h1), IP.st.le.to(c, 282, hlt)))
    case Inr{+hge}:
      K.bool.or_r(U32.is_le(1, c) && U32.is_le(c, 282), U32.is_le(Mc.I.book(), c) && U32.is_le(c, k),
        K.bool.and_i(U32.is_le(Mc.I.book(), c), U32.is_le(c, k), IP.st.le.to(Mc.I.book(), c, hge), IP.st.le.to(c, k, hle)))

# A cell of the image that reads as a Ref is not a table cell (283..307)
def si.in_of_ref(+ds: List<&2, Bk.Def>, +k: U32, +first: U32, +c: U32, +nm: List<&2, Word(8n)>,
  +h1: N.Le(1n, U32.to_nat(c)), +hle: N.Le(U32.to_nat(c), U32.to_nat(k)),
  +etm: {Hp.V.img.at(I.Cx.terms(ds), c) == Some{Bk.Term.Ref{nm}} : Maybe<&2, Bk.Term>}) ->
  {Hp.ImgOK.in(I.Cx.of(ds, k, first), c) == True{} : Bool}:
  si.u32.in_283_307(c, {Hp.ImgOK.in(I.Cx.of(ds, k, first), c) == True{} : Bool},
    hlo => hhi => Empty.absurd({Hp.ImgOK.in(I.Cx.of(ds, k, first), c) == True{} : Bool}, si.terms.tbl_not_ref(ds, c, nm, hlo, hhi, etm)),
    hout => si.in_of_ref.out(ds, k, first, c, h1, hle, hout))

def si.ref_cell.ok(
  +ds: List<&2, Bk.Def>, +meta: Mc.Img.Trie, +k: U32, +first: U32, +m: Cr.Cir.Cells, +c: U32, +nm: List<&2, Word(8n)>,
  +h307: N.Le(307n, U32.to_nat(k)),
  +h1: N.Le(1n, U32.to_nat(c)),
  +hle: N.Le(U32.to_nat(c), U32.to_nat(k)),
  +ec: {Cr.Cir.Cells.get(m, c) == Cr.Cir.Cell{1025, 0, Mc.Img.trie.find(SI.refs(ds), nm), Mc.Img.trie.find(meta, nm)} : Cr.Cir.Cell},
  +etm: {Hp.V.img.at(I.Cx.terms(ds), c) == Some{Bk.Term.Ref{nm}} : Maybe<&2, Bk.Term>}
) -> {SS.ImgOK.at(U32.to_nat(k), I.Cx.of(ds, k, first), meta, m, c, Bk.Term.Ref{nm}) == True{} : Bool}:
  +x = I.Cx.of(ds, k, first)
  +f2 = Mc.Img.trie.find(SI.refs(ds), nm)
  +f3 = Mc.Img.trie.find(meta, nm)
  +e0 = IP.st.fd0(m, c, 1025, 0, f2, f3, ec)
  +e2 = IP.st.fd2(m, c, 1025, 0, f2, f3, ec)
  +e3 = IP.st.fd3(m, c, 1025, 0, f2, f3, ec)
  +etg : {Hp.Tg(m, c) == 1 : U32} =
    (%Equal.sym(U32, Hp.Fd(0n, m, c), 1025, e0) : {U32.and(_, 63) == 1 : U32}; {==})
  +eqn : {Hp.Qn(m, c) == 0 : U32} =
    (%Equal.sym(U32, Hp.Fd(0n, m, c), 1025, e0) : {U32.and(U32.shrn(_, 6n), 3) == 0 : U32}; {==})
  +efv : {Hp.Fv(m, c) == 0 : U32} =
    (%Equal.sym(U32, Hp.Fd(0n, m, c), 1025, e0) : {U32.shrn(_, 13n) == 0 : U32}; {==})
  +hst : {Hp.Fl(m, c, Mc.F.static()) == True{} : Bool} =
    (%Equal.sym(U32, Hp.Fd(0n, m, c), 1025, e0) : {U32.is_ne(U32.and(_, Mc.F.static()), 0) == True{} : Bool}; {==})
  +hnb : {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool} =
    (%Equal.sym(U32, Hp.Fd(0n, m, c), 1025, e0) : {U32.is_ne(U32.and(_, Mc.F.build()), 0) == False{} : Bool}; {==})
  +hdt : {Hp.Fl(m, c, Mc.F.data()) == False{} : Bool} =
    (%Equal.sym(U32, Hp.Fd(0n, m, c), 1025, e0) : {U32.is_ne(U32.and(_, Mc.F.data()), 0) == False{} : Bool}; {==})
  +hvl : {Hp.Fl(m, c, Mc.F.value()) == False{} : Bool} =
    (%Equal.sym(U32, Hp.Fd(0n, m, c), 1025, e0) : {U32.is_ne(U32.and(_, Mc.F.value()), 0) == False{} : Bool}; {==})
  +emk : {Hp.V.mask(m, c) == 0 : U32} =
    si.snr.mask_ref(m, c, IP.img.u32.eq_of(Hp.Tg(m, c), 1, etg))
  +hle_b = IP.st.le.to(c, k, hle)
  +hnz_b : {U32.is_zero(c) == False{} : Bool} = IP.img.u32.ne_gt(c, 0, h1)
  +hin = si.in_of_ref(ds, k, first, c, nm, h1, hle, etm)
  +hlf : {SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), 0n, Bk.Term.Ref{nm}) == True{} : Bool} =
    %Equal.sym(U32, Hp.Fd(2n, m, c), f2, e2) :
      {U32.is_eq(_, Mc.Img.ref(Mc.Img.defs(ds, Mc.I.book()), nm)) && SS.V.ref.meta(meta, Hp.Fd(3n, m, c), nm) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(3n, m, c), f3, e3) :
      {U32.is_eq(f2, Mc.Img.ref(Mc.Img.defs(ds, Mc.I.book()), nm)) && SS.V.ref.meta(meta, _, nm) == True{} : Bool}
    K.bool.and_i(U32.is_eq(f2, Mc.Img.ref(Mc.Img.defs(ds, Mc.I.book()), nm)), SS.V.ref.meta(meta, f3, nm),
      IP.img.u32.eq_of(f2, Mc.Img.ref(Mc.Img.defs(ds, Mc.I.book()), nm), IP.st.tr.find.refs(SI.es(ds), nm)),
      K.bool.or_r(U32.is_zero(f3), U32.is_eq(f3, f3), IP.img.u32.eq_refl(f3)))
  +hfv : {Hp.V.fv.ok(m, c) == True{} : Bool} =
    %Equal.sym(U32, Hp.Tg(m, c), 1, etg) :
      {Bool.pick(Bool, U32.is_zero(_), U32.is_zero(Hp.Fv(m, c)) || U32.is_eq(Hp.Fv(m, c), Hp.V.fv.var(Hp.Fd(2n, m, c))),
        U32.is_eq(Hp.Fv(m, c), U32.max(
          Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, c)), U32.from_nat(Hs.Tbl.bind(_, 2n)))),
          Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), U32.from_nat(Hs.Tbl.bind(_, 3n))))))) == True{} : Bool}
    %Equal.sym(U32, Hp.Fv(m, c), 0, efv) : {U32.is_eq(_, 0) == True{} : Bool}
    {==}
  +hsto : {Hp.V.st.ok(m, c) == True{} : Bool} =
    %Equal.sym(U32, Hp.V.mask(m, c), 0, emk) :
      {Bool.not(Hp.Fl(m, c, Mc.F.static())) ||
        (Hp.V.all.static(Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, c), [])), m) &&
          (Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c))))) == True{} : Bool}
    %Equal.sym(U32, Hp.Tg(m, c), 1, etg) :
      {Bool.not(Hp.Fl(m, c, Mc.F.static())) || (True{} && (Bool.not(U32.is_zero(_)) || Bool.not(U32.is_zero(Hp.Fv(m, c))))) == True{} : Bool}
    K.bool.or_r(Bool.not(Hp.Fl(m, c, Mc.F.static())), True{}, {==})
  +hchk : {SS.V.chk(x, meta, m, c, 0n, Bk.Term.Ref{nm}) == True{} : Bool} =
    %Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), False{}, hnb) :
      {Bool.not(_) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), False{}) && (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(ds, Bk.Term.Ref{nm}, False{})) &&
        (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && True{} &&
        SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), 0n, Bk.Term.Ref{nm}) && Hp.V.fv.ok(m, c) && Hp.V.st.ok(m, c) == True{} : Bool}
    %Equal.sym(Bool, Hp.Fl(m, c, Mc.F.data()), False{}, hdt) :
      {Hp.V.beq(_, False{}) && (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(ds, Bk.Term.Ref{nm}, False{})) &&
        (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && True{} &&
        SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), 0n, Bk.Term.Ref{nm}) && Hp.V.fv.ok(m, c) && Hp.V.st.ok(m, c) == True{} : Bool}
    %Equal.sym(Bool, Hp.Fl(m, c, Mc.F.value()), False{}, hvl) :
      {(Bool.not(_) || El.Eval.vals(ds, Bk.Term.Ref{nm}, False{})) &&
        (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || _) && True{} &&
        SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), 0n, Bk.Term.Ref{nm}) && Hp.V.fv.ok(m, c) && Hp.V.st.ok(m, c) == True{} : Bool}
    %Equal.sym(U32, Hp.Tg(m, c), 1, etg) :
      {(Bool.not(U32.is_eq(_, Mc.T.con())) || False{}) && True{} &&
        SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), 0n, Bk.Term.Ref{nm}) && Hp.V.fv.ok(m, c) && Hp.V.st.ok(m, c) == True{} : Bool}
    IP.img.bool.and3_i(SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), 0n, Bk.Term.Ref{nm}),
      Hp.V.fv.ok(m, c), Hp.V.st.ok(m, c), hlf, hfv, hsto)
  +h2k : N.Le(2n, U32.to_nat(k)) = N.le_trans(2n, 307n, U32.to_nat(k), Unit{}, h307)
  si.ref_cell.ok.g(U32.to_nat(k), x, meta, m, c, nm, h2k, hst, etg, emk, hnz_b, hle_b, hin, etm, hchk)

def si.ref_cells.add.go(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +rc: Mc.Img.Trie,
  +nm: List<&2, Word(8n)>, +at: U32, +k: List<&2, Word(8n)>, +v: U32,
  +hnz: {U32.is_ne(v, 0) == True{} : Bool},
  hrc: SS.RefCellsOk(x, meta, m, rc),
  +hat: {SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, m, at, Bk.Term.Ref{nm}) == True{} : Bool},
  hfa: Or({Mc.Img.trie.find(rc, k) == v : U32}, {k == nm : List<&2, Word(8n)>} & {v == at : U32})
) -> {SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, m, v, Bk.Term.Ref{k}) == True{} : Bool}:
  match hfa:
    case Inl{+e_old}:
      +hnz_old : {U32.is_ne(Mc.Img.trie.find(rc, k), 0) == True{} : Bool} =
        (%Equal.sym(U32, Mc.Img.trie.find(rc, k), v, e_old) : {U32.is_ne(_, 0) == True{} : Bool}; hnz)
      %e_old : {SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, m, _, Bk.Term.Ref{k}) == True{} : Bool}
      hrc(k, hnz_old)
    case Inr{(ek, ev)}:
      %Equal.sym(List<&2, Word(8n)>, k, nm, ek) : {SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, m, v, Bk.Term.Ref{_}) == True{} : Bool}
      %Equal.sym(U32, v, at, ev) : {SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, m, _, Bk.Term.Ref{nm}) == True{} : Bool}
      hat

def si.ref_cells.add(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +rc: Mc.Img.Trie, +nm: List<&2, Word(8n)>, +at: U32,
  hrc: SS.RefCellsOk(x, meta, m, rc),
  +hat: {SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, m, at, Bk.Term.Ref{nm}) == True{} : Bool}
) -> SS.RefCellsOk(x, meta, m, Mc.Img.trie.add(rc, nm, at)):
  +k => +hnz =>
    +v = Mc.Img.trie.find(Mc.Img.trie.add(rc, nm, at), k)
    si.ref_cells.add.go(x, meta, m, rc, nm, at, k, v, hnz, hrc, hat, Pr.trie.find_add(rc, nm, at, k, v, {==}))

# Single-pass CPS proof: walking t once with lay yields BOTH the RefCellsOk transformer for Cg.ref_scan.term AND the remaining lay
type SI.ScanRes<+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +t: Bk.Term, +upto: U32,
  +acc: List<&2, Cr.Cir.Cell>, +tail: List<&2, Bk.Term>> is Type:
  SI.ScanRes{
    step: @+rc:Mc.Img.Trie -> SS.RefCellsOk(x, meta, m, rc) -> SS.RefCellsOk(x, meta, m, Cg.Cg.ref_scan.trie(Cg.Cg.ref_scan.term(t, upto, rc))),
    lay: IP.st.Lay(acc, tail, m, Hp.Cx.img(x), Hp.Cx.im(x), upto)
  }

def si.scan.elim(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +t: Bk.Term, +upto: U32,
  +acc: List<&2, Cr.Cir.Cell>, +tail: List<&2, Bk.Term>, -G: Type,
  r: SI.ScanRes<x, meta, m, t, upto, acc, tail>,
  k: (@+rc:Mc.Img.Trie -> SS.RefCellsOk(x, meta, m, rc) -> SS.RefCellsOk(x, meta, m, Cg.Cg.ref_scan.trie(Cg.Cg.ref_scan.term(t, upto, rc)))) ->
     IP.st.Lay(acc, tail, m, Hp.Cx.img(x), Hp.Cx.im(x), upto) -> G) -> G:
  match r:
    case SI.ScanRes{st, ly}:
      k(st, ly)

def si.lay.uncons_ref(
  +c0: Cr.Cir.Cell, +cs: List<&2, Cr.Cir.Cell>, +nm: List<&2, Word(8n)>, +ts: List<&2, Bk.Term>,
  +m: Cr.Cir.Cells, +img: List<&2, Bk.Term>, +im: U32, +at: U32, -G: Type,
  lay: IP.st.Lay(Con{c0, cs}, Con{Bk.Term.Ref{nm}, ts}, m, img, im, at),
  k: @+ec:{Cr.Cir.Cells.get(m, at) == c0 : Cr.Cir.Cell} ->
     @+etm:{Hp.V.img.at(img, at) == Some{Bk.Term.Ref{nm}} : Maybe<&2, Bk.Term>} ->
     @+h1:N.Le(1n, U32.to_nat(at)) ->
     @+hle:N.Le(U32.to_nat(at), U32.to_nat(im)) ->
     IP.st.Lay(cs, ts, m, img, im, U32.inc(at)) -> G) -> G:
  (ec, r1) = lay
  (etm, r2) = r1
  (pl, lay1) = r2
  (h1, hle) = pl
  k(ec, etm, h1, hle, lay1)

def si.lay.step(+c0: Cr.Cir.Cell, +cs: List<&2, Cr.Cir.Cell>, +t0: Bk.Term, +ts: List<&2, Bk.Term>,
  +m: Cr.Cir.Cells, +img: List<&2, Bk.Term>, +im: U32, +upto: U32,
  lay: IP.st.Lay(Con{c0, cs}, Con{t0, ts}, m, img, im, U32.sub(upto, 1))) ->
  IP.st.Lay(cs, ts, m, img, im, upto):
  IP.st.lay.rew(cs, ts, m, img, im, U32.inc(U32.sub(upto, 1)), upto, IP.st.u32.dec_inc(upto),
    IP.st.lay.tl(Con{c0, cs}, Con{t0, ts}, m, img, im, U32.sub(upto, 1), lay))

def si.ref_scan.tup(
  mf: Maybe<&2, Cr.Cir.Cell>, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term,
  +upto: U32, +acc: List<&2, Cr.Cir.Cell>, +tail: List<&2, Bk.Term>,
  -fi: List<&2, Cr.Cir.Cell> -> Mc.Img.Out,
  +emf: {Mc.Img.fold(Bk.Term.Tup{q, a, b}) == mf : Maybe<&2, Cr.Cir.Cell>},
  lay: IP.st.Lay(Mc.Img.Out.cells(Mc.Img.go.tup(mf, upto, acc, fi)), I.Cx.pre.tup(mf, Bk.Term.Tup{q, a, b}, tail, ac => Con{Bk.Term.Tup{q, a, b}, I.Cx.pre(a, I.Cx.pre(b, ac))}),
    m, Hp.Cx.img(x), Hp.Cx.im(x), Mc.Img.Out.at(Mc.Img.go.tup(mf, upto, acc, fi))),
  hnone: IP.st.Lay(Mc.Img.Out.cells(fi(acc)), Con{Bk.Term.Tup{q, a, b}, I.Cx.pre(a, I.Cx.pre(b, tail))}, m, Hp.Cx.img(x), Hp.Cx.im(x), Mc.Img.Out.at(fi(acc))) ->
    {Mc.Img.fold(Bk.Term.Tup{q, a, b}) == None{} : Maybe<&2, Cr.Cir.Cell>} ->
    SI.ScanRes<x, meta, m, Bk.Term.Tup{q, a, b}, upto, acc, tail>
) -> SI.ScanRes<x, meta, m, Bk.Term.Tup{q, a, b}, upto, acc, tail>:
  match mf:
    case Some{+cell}:
      SI.ScanRes{
        +rc => hrc =>
          %Equal.sym(Maybe<&2, Cr.Cir.Cell>, Mc.Img.fold(Bk.Term.Tup{q, a, b}), Some{cell}, emf) :
            SS.RefCellsOk(x, meta, m, Cg.Cg.ref_scan.trie(Cg.Cg.ref_scan.tup(_, upto, rc, _ =>
              Cg.Cg.RefScan{U32.sub(Cg.Cg.ref_scan.at(Cg.Cg.ref_scan.term(a, Cg.Cg.ref_scan.at(Cg.Cg.ref_scan.term(b, upto, rc)), Cg.Cg.ref_scan.trie(Cg.Cg.ref_scan.term(b, upto, rc)))), 1),
                Cg.Cg.ref_scan.trie(Cg.Cg.ref_scan.term(a, Cg.Cg.ref_scan.at(Cg.Cg.ref_scan.term(b, upto, rc)), Cg.Cg.ref_scan.trie(Cg.Cg.ref_scan.term(b, upto, rc))))})))
          hrc,
        si.lay.step(cell, acc, Bk.Term.Tup{q, a, b}, tail, m, Hp.Cx.img(x), Hp.Cx.im(x), upto, lay)}
    case None{}:
      hnone(lay, emf)

def si.ref_scan.term.ok(
  t: Bk.Term, +ds: List<&2, Bk.Def>, +ids: Mc.Img.Trie, +meta: Mc.Img.Trie,
  +k: U32, +first: U32, +m: Cr.Cir.Cells, +h307: N.Le(307n, U32.to_nat(k)),
  +upto: U32, +acc: List<&2, Cr.Cir.Cell>, +tail: List<&2, Bk.Term>,
  lay: IP.st.Lay(Mc.Img.Out.cells(Mc.Img.go(t, ids, SI.refs(ds), meta, upto, acc)), I.Cx.pre(t, tail),
    m, I.Cx.terms(ds), k, Mc.Img.Out.at(Mc.Img.go(t, ids, SI.refs(ds), meta, upto, acc)))
) -> SI.ScanRes<I.Cx.of(ds, k, first), meta, m, t, upto, acc, tail>:
  match t:
    case Bk.Term.Var{+i}:
      +u = U32.from_nat(i)
      +fv = Bool.pick(U32, U32.is_lt(u, 524286), U32.inc(u), 524287)
      SI.ScanRes{+rc => hrc => hrc,
        si.lay.step(Cr.Cir.Cell{Mc.Img.header(Mc.T.var(), 0, 1024, fv), 0, u, 0}, acc, Bk.Term.Var{i}, tail, m, I.Cx.terms(ds), k, upto, lay)}
    case Bk.Term.Ref{+nm}:
      +x = I.Cx.of(ds, k, first)
      +refs = SI.refs(ds)
      si.lay.uncons_ref(Cr.Cir.Cell{1025, 0, Mc.Img.trie.find(refs, nm), Mc.Img.trie.find(meta, nm)}, acc, nm, tail,
        m, I.Cx.terms(ds), k, U32.sub(upto, 1), SI.ScanRes<x, meta, m, Bk.Term.Ref{nm}, upto, acc, tail>, lay,
        +ec => +etm => +h1 => +hle => lay1 =>
          +at = U32.sub(upto, 1)
          +hat = si.ref_cell.ok(ds, meta, k, first, m, at, nm, h307, h1, hle, ec, etm)
          SI.ScanRes{+rc => hrc => si.ref_cells.add(x, meta, m, rc, nm, at, hrc, hat),
            IP.st.lay.rew(acc, tail, m, I.Cx.terms(ds), k, U32.inc(at), upto, IP.st.u32.dec_inc(upto), lay1)})
    case Bk.Term.Ann{+a, +b}:
      +x = I.Cx.of(ds, k, first)
      +refs = SI.refs(ds)
      +ob = Mc.Img.go(b, ids, refs, meta, upto, acc)
      +oa = Mc.Img.go(a, ids, refs, meta, Mc.Img.Out.at(ob), Mc.Img.Out.cells(ob))
      +laya = si.lay.step(Cr.Cir.Cell{Mc.Img.header(Mc.T.ann(), 0, 1024, U32.max(Mc.Img.Out.fv(oa), Mc.Img.Out.fv(ob))), 0, Mc.Img.Out.at(oa), Mc.Img.Out.at(ob)},
        Mc.Img.Out.cells(oa), Bk.Term.Ann{a, b}, I.Cx.pre(a, I.Cx.pre(b, tail)), m, I.Cx.terms(ds), k, Mc.Img.Out.at(oa), lay)
      si.scan.elim(x, meta, m, a, Mc.Img.Out.at(ob), Mc.Img.Out.cells(ob), I.Cx.pre(b, tail), SI.ScanRes<x, meta, m, Bk.Term.Ann{a, b}, upto, acc, tail>,
        si.ref_scan.term.ok(a, ds, ids, meta, k, first, m, h307, Mc.Img.Out.at(ob), Mc.Img.Out.cells(ob), I.Cx.pre(b, tail), laya),
        sa => layb =>
          si.scan.elim(x, meta, m, b, upto, acc, tail, SI.ScanRes<x, meta, m, Bk.Term.Ann{a, b}, upto, acc, tail>,
            si.ref_scan.term.ok(b, ds, ids, meta, k, first, m, h307, upto, acc, tail, layb),
            sb => lay_out =>
              SI.ScanRes{
                +rc => hrc =>
                  +rb = Cg.Cg.ref_scan.term(b, upto, rc)
                  +eab = CPf.ref_scan.at_eq(b, upto, upto, rc, ids, refs, meta, acc, {==})
                  %Equal.sym(U32, Cg.Cg.ref_scan.at(rb), Mc.Img.Out.at(ob), eab) :
                    SS.RefCellsOk(x, meta, m, Cg.Cg.ref_scan.trie(Cg.Cg.ref_scan.term(a, _, Cg.Cg.ref_scan.trie(rb))))
                  sa(Cg.Cg.ref_scan.trie(rb), sb(rc, hrc)),
                lay_out}))
    case Bk.Term.Let{+q, +v, +f}:
      +x = I.Cx.of(ds, k, first)
      +refs = SI.refs(ds)
      +of = Mc.Img.go(f, ids, refs, meta, upto, acc)
      +ov = Mc.Img.go(v, ids, refs, meta, Mc.Img.Out.at(of), Mc.Img.Out.cells(of))
      +layv = si.lay.step(Cr.Cir.Cell{Mc.Img.header(Mc.T.let(), Mc.Img.quan(q), 1024, U32.max(Mc.Img.Out.fv(ov), Mc.Img.down(Mc.Img.Out.fv(of), 1))), 0, Mc.Img.Out.at(ov), Mc.Img.Out.at(of)},
        Mc.Img.Out.cells(ov), Bk.Term.Let{q, v, f}, I.Cx.pre(v, I.Cx.pre(f, tail)), m, I.Cx.terms(ds), k, Mc.Img.Out.at(ov), lay)
      si.scan.elim(x, meta, m, v, Mc.Img.Out.at(of), Mc.Img.Out.cells(of), I.Cx.pre(f, tail), SI.ScanRes<x, meta, m, Bk.Term.Let{q, v, f}, upto, acc, tail>,
        si.ref_scan.term.ok(v, ds, ids, meta, k, first, m, h307, Mc.Img.Out.at(of), Mc.Img.Out.cells(of), I.Cx.pre(f, tail), layv),
        sv => layf =>
          si.scan.elim(x, meta, m, f, upto, acc, tail, SI.ScanRes<x, meta, m, Bk.Term.Let{q, v, f}, upto, acc, tail>,
            si.ref_scan.term.ok(f, ds, ids, meta, k, first, m, h307, upto, acc, tail, layf),
            sf => lay_out =>
              SI.ScanRes{
                +rc => hrc =>
                  +rf = Cg.Cg.ref_scan.term(f, upto, rc)
                  +ef = CPf.ref_scan.at_eq(f, upto, upto, rc, ids, refs, meta, acc, {==})
                  %Equal.sym(U32, Cg.Cg.ref_scan.at(rf), Mc.Img.Out.at(of), ef) :
                    SS.RefCellsOk(x, meta, m, Cg.Cg.ref_scan.trie(Cg.Cg.ref_scan.term(v, _, Cg.Cg.ref_scan.trie(rf))))
                  sv(Cg.Cg.ref_scan.trie(rf), sf(rc, hrc)),
                lay_out}))
    case Bk.Term.Typ{+a}:
      +x = I.Cx.of(ds, k, first)
      +refs = SI.refs(ds)
      +oa = Mc.Img.go(a, ids, refs, meta, upto, acc)
      +laya = si.lay.step(Cr.Cir.Cell{Mc.Img.header(4, 0, 1024, Mc.Img.Out.fv(oa)), 0, Mc.Img.Out.at(oa), 0},
        Mc.Img.Out.cells(oa), Bk.Term.Typ{a}, I.Cx.pre(a, tail), m, I.Cx.terms(ds), k, Mc.Img.Out.at(oa), lay)
      si.scan.elim(x, meta, m, a, upto, acc, tail, SI.ScanRes<x, meta, m, Bk.Term.Typ{a}, upto, acc, tail>,
        si.ref_scan.term.ok(a, ds, ids, meta, k, first, m, h307, upto, acc, tail, laya),
        sa => lay_out => SI.ScanRes{sa, lay_out})
    case Bk.Term.Min{+a, +b}:
      +x = I.Cx.of(ds, k, first)
      +refs = SI.refs(ds)
      +ob = Mc.Img.go(b, ids, refs, meta, upto, acc)
      +oa = Mc.Img.go(a, ids, refs, meta, Mc.Img.Out.at(ob), Mc.Img.Out.cells(ob))
      +laya = si.lay.step(Cr.Cir.Cell{Mc.Img.header(Mc.T.min(), 0, 1024, U32.max(Mc.Img.Out.fv(oa), Mc.Img.Out.fv(ob))), 0, Mc.Img.Out.at(oa), Mc.Img.Out.at(ob)},
        Mc.Img.Out.cells(oa), Bk.Term.Min{a, b}, I.Cx.pre(a, I.Cx.pre(b, tail)), m, I.Cx.terms(ds), k, Mc.Img.Out.at(oa), lay)
      si.scan.elim(x, meta, m, a, Mc.Img.Out.at(ob), Mc.Img.Out.cells(ob), I.Cx.pre(b, tail), SI.ScanRes<x, meta, m, Bk.Term.Min{a, b}, upto, acc, tail>,
        si.ref_scan.term.ok(a, ds, ids, meta, k, first, m, h307, Mc.Img.Out.at(ob), Mc.Img.Out.cells(ob), I.Cx.pre(b, tail), laya),
        sa => layb =>
          si.scan.elim(x, meta, m, b, upto, acc, tail, SI.ScanRes<x, meta, m, Bk.Term.Min{a, b}, upto, acc, tail>,
            si.ref_scan.term.ok(b, ds, ids, meta, k, first, m, h307, upto, acc, tail, layb),
            sb => lay_out =>
              SI.ScanRes{
                +rc => hrc =>
                  +rb = Cg.Cg.ref_scan.term(b, upto, rc)
                  +eab = CPf.ref_scan.at_eq(b, upto, upto, rc, ids, refs, meta, acc, {==})
                  %Equal.sym(U32, Cg.Cg.ref_scan.at(rb), Mc.Img.Out.at(ob), eab) :
                    SS.RefCellsOk(x, meta, m, Cg.Cg.ref_scan.trie(Cg.Cg.ref_scan.term(a, _, Cg.Cg.ref_scan.trie(rb))))
                  sa(Cg.Cg.ref_scan.trie(rb), sb(rc, hrc)),
                lay_out}))
    case Bk.Term.All{+q, +a, +b}:
      +x = I.Cx.of(ds, k, first)
      +refs = SI.refs(ds)
      +ob = Mc.Img.go(b, ids, refs, meta, upto, acc)
      +oa = Mc.Img.go(a, ids, refs, meta, Mc.Img.Out.at(ob), Mc.Img.Out.cells(ob))
      +laya = si.lay.step(Cr.Cir.Cell{Mc.Img.header(6, Mc.Img.quan(q), 1024, U32.max(Mc.Img.Out.fv(oa), Mc.Img.down(Mc.Img.Out.fv(ob), 1))), 0, Mc.Img.Out.at(oa), Mc.Img.Out.at(ob)},
        Mc.Img.Out.cells(oa), Bk.Term.All{q, a, b}, I.Cx.pre(a, I.Cx.pre(b, tail)), m, I.Cx.terms(ds), k, Mc.Img.Out.at(oa), lay)
      si.scan.elim(x, meta, m, a, Mc.Img.Out.at(ob), Mc.Img.Out.cells(ob), I.Cx.pre(b, tail), SI.ScanRes<x, meta, m, Bk.Term.All{q, a, b}, upto, acc, tail>,
        si.ref_scan.term.ok(a, ds, ids, meta, k, first, m, h307, Mc.Img.Out.at(ob), Mc.Img.Out.cells(ob), I.Cx.pre(b, tail), laya),
        sa => layb =>
          si.scan.elim(x, meta, m, b, upto, acc, tail, SI.ScanRes<x, meta, m, Bk.Term.All{q, a, b}, upto, acc, tail>,
            si.ref_scan.term.ok(b, ds, ids, meta, k, first, m, h307, upto, acc, tail, layb),
            sb => lay_out =>
              SI.ScanRes{
                +rc => hrc =>
                  +rb = Cg.Cg.ref_scan.term(b, upto, rc)
                  +eab = CPf.ref_scan.at_eq(b, upto, upto, rc, ids, refs, meta, acc, {==})
                  %Equal.sym(U32, Cg.Cg.ref_scan.at(rb), Mc.Img.Out.at(ob), eab) :
                    SS.RefCellsOk(x, meta, m, Cg.Cg.ref_scan.trie(Cg.Cg.ref_scan.term(a, _, Cg.Cg.ref_scan.trie(rb))))
                  sa(Cg.Cg.ref_scan.trie(rb), sb(rc, hrc)),
                lay_out}))
    case Bk.Term.Lam{+q, +f}:
      +x = I.Cx.of(ds, k, first)
      +refs = SI.refs(ds)
      +of = Mc.Img.go(f, ids, refs, meta, upto, acc)
      +layf = si.lay.step(Cr.Cir.Cell{Mc.Img.header(Mc.T.lam(), Mc.Img.quan(q), 1024, Mc.Img.down(Mc.Img.Out.fv(of), 1)), 0, Mc.Img.Out.at(of), 0},
        Mc.Img.Out.cells(of), Bk.Term.Lam{q, f}, I.Cx.pre(f, tail), m, I.Cx.terms(ds), k, Mc.Img.Out.at(of), lay)
      si.scan.elim(x, meta, m, f, upto, acc, tail, SI.ScanRes<x, meta, m, Bk.Term.Lam{q, f}, upto, acc, tail>,
        si.ref_scan.term.ok(f, ds, ids, meta, k, first, m, h307, upto, acc, tail, layf),
        sf => lay_out => SI.ScanRes{sf, lay_out})
    case Bk.Term.App{+q, +f, +a}:
      +x = I.Cx.of(ds, k, first)
      +refs = SI.refs(ds)
      +oa = Mc.Img.go(a, ids, refs, meta, upto, acc)
      +of = Mc.Img.go(f, ids, refs, meta, Mc.Img.Out.at(oa), Mc.Img.Out.cells(oa))
      +layf = si.lay.step(Cr.Cir.Cell{Mc.Img.header(Mc.T.app(), Mc.Img.quan(q), 1024, U32.max(Mc.Img.Out.fv(of), Mc.Img.Out.fv(oa))), 0, Mc.Img.Out.at(of), Mc.Img.Out.at(oa)},
        Mc.Img.Out.cells(of), Bk.Term.App{q, f, a}, I.Cx.pre(f, I.Cx.pre(a, tail)), m, I.Cx.terms(ds), k, Mc.Img.Out.at(of), lay)
      si.scan.elim(x, meta, m, f, Mc.Img.Out.at(oa), Mc.Img.Out.cells(oa), I.Cx.pre(a, tail), SI.ScanRes<x, meta, m, Bk.Term.App{q, f, a}, upto, acc, tail>,
        si.ref_scan.term.ok(f, ds, ids, meta, k, first, m, h307, Mc.Img.Out.at(oa), Mc.Img.Out.cells(oa), I.Cx.pre(a, tail), layf),
        sf => laya =>
          si.scan.elim(x, meta, m, a, upto, acc, tail, SI.ScanRes<x, meta, m, Bk.Term.App{q, f, a}, upto, acc, tail>,
            si.ref_scan.term.ok(a, ds, ids, meta, k, first, m, h307, upto, acc, tail, laya),
            sa => lay_out =>
              SI.ScanRes{
                +rc => hrc =>
                  +ra = Cg.Cg.ref_scan.term(a, upto, rc)
                  +ea = CPf.ref_scan.at_eq(a, upto, upto, rc, ids, refs, meta, acc, {==})
                  %Equal.sym(U32, Cg.Cg.ref_scan.at(ra), Mc.Img.Out.at(oa), ea) :
                    SS.RefCellsOk(x, meta, m, Cg.Cg.ref_scan.trie(Cg.Cg.ref_scan.term(f, _, Cg.Cg.ref_scan.trie(ra))))
                  sf(Cg.Cg.ref_scan.trie(ra), sa(rc, hrc)),
                lay_out}))
    case Bk.Term.Sig{+q, +a, +b}:
      +x = I.Cx.of(ds, k, first)
      +refs = SI.refs(ds)
      +ob = Mc.Img.go(b, ids, refs, meta, upto, acc)
      +oa = Mc.Img.go(a, ids, refs, meta, Mc.Img.Out.at(ob), Mc.Img.Out.cells(ob))
      +laya = si.lay.step(Cr.Cir.Cell{Mc.Img.header(9, Mc.Img.quan(q), 1024, U32.max(Mc.Img.Out.fv(oa), Mc.Img.down(Mc.Img.Out.fv(ob), 1))), 0, Mc.Img.Out.at(oa), Mc.Img.Out.at(ob)},
        Mc.Img.Out.cells(oa), Bk.Term.Sig{q, a, b}, I.Cx.pre(a, I.Cx.pre(b, tail)), m, I.Cx.terms(ds), k, Mc.Img.Out.at(oa), lay)
      si.scan.elim(x, meta, m, a, Mc.Img.Out.at(ob), Mc.Img.Out.cells(ob), I.Cx.pre(b, tail), SI.ScanRes<x, meta, m, Bk.Term.Sig{q, a, b}, upto, acc, tail>,
        si.ref_scan.term.ok(a, ds, ids, meta, k, first, m, h307, Mc.Img.Out.at(ob), Mc.Img.Out.cells(ob), I.Cx.pre(b, tail), laya),
        sa => layb =>
          si.scan.elim(x, meta, m, b, upto, acc, tail, SI.ScanRes<x, meta, m, Bk.Term.Sig{q, a, b}, upto, acc, tail>,
            si.ref_scan.term.ok(b, ds, ids, meta, k, first, m, h307, upto, acc, tail, layb),
            sb => lay_out =>
              SI.ScanRes{
                +rc => hrc =>
                  +rb = Cg.Cg.ref_scan.term(b, upto, rc)
                  +eab = CPf.ref_scan.at_eq(b, upto, upto, rc, ids, refs, meta, acc, {==})
                  %Equal.sym(U32, Cg.Cg.ref_scan.at(rb), Mc.Img.Out.at(ob), eab) :
                    SS.RefCellsOk(x, meta, m, Cg.Cg.ref_scan.trie(Cg.Cg.ref_scan.term(a, _, Cg.Cg.ref_scan.trie(rb))))
                  sa(Cg.Cg.ref_scan.trie(rb), sb(rc, hrc)),
                lay_out}))
    case Bk.Term.Tup{+q, +a, +b}:
      +x = I.Cx.of(ds, k, first)
      +refs = SI.refs(ds)
      +tt : Bk.Term = Bk.Term.Tup{q, a, b}
      fi : List<&2, Cr.Cir.Cell> -> Mc.Img.Out = ac =>
        +ob = Mc.Img.go(b, ids, refs, meta, upto, ac)
        +oa = Mc.Img.go(a, ids, refs, meta, Mc.Img.Out.at(ob), Mc.Img.Out.cells(ob))
        +dead = Bool.not(El.Quan.live(q))
        +v = (dead || Mc.Img.Out.value(oa)) && Mc.Img.Out.value(ob)
        +d = (dead || Mc.Img.Out.data(oa)) && Mc.Img.Out.data(ob)
        Mc.Img.node(U32.sub(Mc.Img.Out.at(oa), 1), Mc.T.tup(), Mc.Img.quan(q), Mc.Img.flags(v, d),
          U32.max(Mc.Img.Out.fv(oa), Mc.Img.Out.fv(ob)), Mc.Img.Out.at(oa), Mc.Img.Out.at(ob), v, d, Mc.Img.Out.cells(oa))
      si.ref_scan.tup(Mc.Img.fold(tt), x, meta, m, q, a, b, upto, acc, tail, fi, {==}, lay,
        layn => +enf =>
          +ob = Mc.Img.go(b, ids, refs, meta, upto, acc)
          +oa = Mc.Img.go(a, ids, refs, meta, Mc.Img.Out.at(ob), Mc.Img.Out.cells(ob))
          +dead = Bool.not(El.Quan.live(q))
          +v = (dead || Mc.Img.Out.value(oa)) && Mc.Img.Out.value(ob)
          +d = (dead || Mc.Img.Out.data(oa)) && Mc.Img.Out.data(ob)
          +laya = si.lay.step(Cr.Cir.Cell{Mc.Img.header(Mc.T.tup(), Mc.Img.quan(q), Mc.Img.flags(v, d), U32.max(Mc.Img.Out.fv(oa), Mc.Img.Out.fv(ob))), 0, Mc.Img.Out.at(oa), Mc.Img.Out.at(ob)},
            Mc.Img.Out.cells(oa), tt, I.Cx.pre(a, I.Cx.pre(b, tail)), m, I.Cx.terms(ds), k, Mc.Img.Out.at(oa), layn)
          si.scan.elim(x, meta, m, a, Mc.Img.Out.at(ob), Mc.Img.Out.cells(ob), I.Cx.pre(b, tail), SI.ScanRes<x, meta, m, Bk.Term.Tup{q, a, b}, upto, acc, tail>,
            si.ref_scan.term.ok(a, ds, ids, meta, k, first, m, h307, Mc.Img.Out.at(ob), Mc.Img.Out.cells(ob), I.Cx.pre(b, tail), laya),
            sa => layb =>
              si.scan.elim(x, meta, m, b, upto, acc, tail, SI.ScanRes<x, meta, m, Bk.Term.Tup{q, a, b}, upto, acc, tail>,
                si.ref_scan.term.ok(b, ds, ids, meta, k, first, m, h307, upto, acc, tail, layb),
                sb => lay_out =>
                  SI.ScanRes{
                    +rc => hrc =>
                      %Equal.sym(Maybe<&2, Cr.Cir.Cell>, Mc.Img.fold(tt), None{}, enf) :
                        SS.RefCellsOk(x, meta, m, Cg.Cg.ref_scan.trie(Cg.Cg.ref_scan.tup(_, upto, rc, _ =>
                          Cg.Cg.RefScan{U32.sub(Cg.Cg.ref_scan.at(Cg.Cg.ref_scan.term(a, Cg.Cg.ref_scan.at(Cg.Cg.ref_scan.term(b, upto, rc)), Cg.Cg.ref_scan.trie(Cg.Cg.ref_scan.term(b, upto, rc)))), 1),
                            Cg.Cg.ref_scan.trie(Cg.Cg.ref_scan.term(a, Cg.Cg.ref_scan.at(Cg.Cg.ref_scan.term(b, upto, rc)), Cg.Cg.ref_scan.trie(Cg.Cg.ref_scan.term(b, upto, rc))))})))
                      +rb = Cg.Cg.ref_scan.term(b, upto, rc)
                      +eab = CPf.ref_scan.at_eq(b, upto, upto, rc, ids, refs, meta, acc, {==})
                      %Equal.sym(U32, Cg.Cg.ref_scan.at(rb), Mc.Img.Out.at(ob), eab) :
                        SS.RefCellsOk(x, meta, m, Cg.Cg.ref_scan.trie(Cg.Cg.ref_scan.term(a, _, Cg.Cg.ref_scan.trie(rb))))
                      sa(Cg.Cg.ref_scan.trie(rb), sb(rc, hrc)),
                    lay_out})))
    case Bk.Term.Prj{+h}:
      +x = I.Cx.of(ds, k, first)
      +refs = SI.refs(ds)
      +oh = Mc.Img.go(h, ids, refs, meta, upto, acc)
      +layh = si.lay.step(Cr.Cir.Cell{Mc.Img.header(Mc.T.prj(), 0, 1024, Mc.Img.Out.fv(oh)), 0, Mc.Img.Out.at(oh), 0},
        Mc.Img.Out.cells(oh), Bk.Term.Prj{h}, I.Cx.pre(h, tail), m, I.Cx.terms(ds), k, Mc.Img.Out.at(oh), lay)
      si.scan.elim(x, meta, m, h, upto, acc, tail, SI.ScanRes<x, meta, m, Bk.Term.Prj{h}, upto, acc, tail>,
        si.ref_scan.term.ok(h, ds, ids, meta, k, first, m, h307, upto, acc, tail, layh),
        sh => lay_out => SI.ScanRes{sh, lay_out})
    case Bk.Term.Enu{+ks}:
      SI.ScanRes{+rc => hrc => hrc,
        si.lay.step(Cr.Cir.Cell{Mc.Img.header(12, 0, 1024, 0), 0, 0, 0}, acc, Bk.Term.Enu{ks}, tail, m, I.Cx.terms(ds), k, upto, lay)}
    case Bk.Term.Lab{+nm}:
      SI.ScanRes{+rc => hrc => hrc,
        si.lay.step(Cr.Cir.Cell{Mc.Img.header(Mc.T.lab(), 0, 1536, 0), 0, Mc.Img.trie.find(ids, nm), 0}, acc, Bk.Term.Lab{nm}, tail, m, I.Cx.terms(ds), k, upto, lay)}
    case Bk.Term.Mat{+nm, +h, +ml}:
      +x = I.Cx.of(ds, k, first)
      +refs = SI.refs(ds)
      +om = Mc.Img.go(ml, ids, refs, meta, upto, acc)
      +oh = Mc.Img.go(h, ids, refs, meta, Mc.Img.Out.at(om), Mc.Img.Out.cells(om))
      +fv = U32.max(Mc.Img.Out.fv(oh), Mc.Img.Out.fv(om))
      +pat = U32.sub(Mc.Img.Out.at(oh), 1)
      +pcell : Cr.Cir.Cell = Cr.Cir.Cell{Mc.Img.header(Mc.T.pair(), 0, 1024, fv), 0, Mc.Img.Out.at(oh), Mc.Img.Out.at(om)}
      +lay_p = si.lay.step(Cr.Cir.Cell{Mc.Img.header(Mc.T.mat(), 0, 1024, fv), 0, Mc.Img.trie.find(ids, nm), pat},
        Con{pcell, Mc.Img.Out.cells(oh)}, Bk.Term.Mat{nm, h, ml}, Con{Bk.Term.Efq{}, I.Cx.pre(h, I.Cx.pre(ml, tail))},
        m, I.Cx.terms(ds), k, pat, lay)
      +layh = si.lay.step(pcell, Mc.Img.Out.cells(oh), Bk.Term.Efq{}, I.Cx.pre(h, I.Cx.pre(ml, tail)), m, I.Cx.terms(ds), k, Mc.Img.Out.at(oh), lay_p)
      si.scan.elim(x, meta, m, h, Mc.Img.Out.at(om), Mc.Img.Out.cells(om), I.Cx.pre(ml, tail), SI.ScanRes<x, meta, m, Bk.Term.Mat{nm, h, ml}, upto, acc, tail>,
        si.ref_scan.term.ok(h, ds, ids, meta, k, first, m, h307, Mc.Img.Out.at(om), Mc.Img.Out.cells(om), I.Cx.pre(ml, tail), layh),
        sh => laym =>
          si.scan.elim(x, meta, m, ml, upto, acc, tail, SI.ScanRes<x, meta, m, Bk.Term.Mat{nm, h, ml}, upto, acc, tail>,
            si.ref_scan.term.ok(ml, ds, ids, meta, k, first, m, h307, upto, acc, tail, laym),
            sm => lay_out =>
              SI.ScanRes{
                +rc => hrc =>
                  +rm = Cg.Cg.ref_scan.term(ml, upto, rc)
                  +em = CPf.ref_scan.at_eq(ml, upto, upto, rc, ids, refs, meta, acc, {==})
                  %Equal.sym(U32, Cg.Cg.ref_scan.at(rm), Mc.Img.Out.at(om), em) :
                    SS.RefCellsOk(x, meta, m, Cg.Cg.ref_scan.trie(Cg.Cg.ref_scan.term(h, _, Cg.Cg.ref_scan.trie(rm))))
                  sh(Cg.Cg.ref_scan.trie(rm), sm(rc, hrc)),
                lay_out}))
    case Bk.Term.Efq{}:
      SI.ScanRes{+rc => hrc => hrc,
        si.lay.step(Cr.Cir.Cell{Mc.Img.header(Mc.T.efq(), 0, 1024, 0), 0, 0, 0}, acc, Bk.Term.Efq{}, tail, m, I.Cx.terms(ds), k, upto, lay)}
    case Bk.Term.Eql{+a, +b, +z}:
      +x = I.Cx.of(ds, k, first)
      +refs = SI.refs(ds)
      +oz = Mc.Img.go(z, ids, refs, meta, upto, acc)
      +oy = Mc.Img.go(b, ids, refs, meta, Mc.Img.Out.at(oz), Mc.Img.Out.cells(oz))
      +pfv = U32.max(Mc.Img.Out.fv(oy), Mc.Img.Out.fv(oz))
      +pat = U32.sub(Mc.Img.Out.at(oy), 1)
      +pcell : Cr.Cir.Cell = Cr.Cir.Cell{Mc.Img.header(Mc.T.pair(), 0, 1024, pfv), 0, Mc.Img.Out.at(oy), Mc.Img.Out.at(oz)}
      +pc : List<&2, Cr.Cir.Cell> = Con{pcell, Mc.Img.Out.cells(oy)}
      +ox = Mc.Img.go(a, ids, refs, meta, pat, pc)
      +laya = si.lay.step(Cr.Cir.Cell{Mc.Img.header(16, 0, 1024, U32.max(Mc.Img.Out.fv(ox), pfv)), 0, Mc.Img.Out.at(ox), pat},
        Mc.Img.Out.cells(ox), Bk.Term.Eql{a, b, z}, I.Cx.pre(a, Con{Bk.Term.Efq{}, I.Cx.pre(b, I.Cx.pre(z, tail))}), m, I.Cx.terms(ds), k, Mc.Img.Out.at(ox), lay)
      si.scan.elim(x, meta, m, a, pat, pc, Con{Bk.Term.Efq{}, I.Cx.pre(b, I.Cx.pre(z, tail))}, SI.ScanRes<x, meta, m, Bk.Term.Eql{a, b, z}, upto, acc, tail>,
        si.ref_scan.term.ok(a, ds, ids, meta, k, first, m, h307, pat, pc, Con{Bk.Term.Efq{}, I.Cx.pre(b, I.Cx.pre(z, tail))}, laya),
        sa => lay_p =>
          +layb = si.lay.step(pcell, Mc.Img.Out.cells(oy), Bk.Term.Efq{}, I.Cx.pre(b, I.Cx.pre(z, tail)), m, I.Cx.terms(ds), k, Mc.Img.Out.at(oy), lay_p)
          si.scan.elim(x, meta, m, b, Mc.Img.Out.at(oz), Mc.Img.Out.cells(oz), I.Cx.pre(z, tail), SI.ScanRes<x, meta, m, Bk.Term.Eql{a, b, z}, upto, acc, tail>,
            si.ref_scan.term.ok(b, ds, ids, meta, k, first, m, h307, Mc.Img.Out.at(oz), Mc.Img.Out.cells(oz), I.Cx.pre(z, tail), layb),
            sb => layz =>
              si.scan.elim(x, meta, m, z, upto, acc, tail, SI.ScanRes<x, meta, m, Bk.Term.Eql{a, b, z}, upto, acc, tail>,
                si.ref_scan.term.ok(z, ds, ids, meta, k, first, m, h307, upto, acc, tail, layz),
                sz => lay_out =>
                  SI.ScanRes{
                    +rc => hrc =>
                      +rz = Cg.Cg.ref_scan.term(z, upto, rc)
                      +ez = CPf.ref_scan.at_eq(z, upto, upto, rc, ids, refs, meta, acc, {==})
                      +ry = Cg.Cg.ref_scan.term(b, Cg.Cg.ref_scan.at(rz), Cg.Cg.ref_scan.trie(rz))
                      +ey = CPf.ref_scan.at_eq(b, Cg.Cg.ref_scan.at(rz), Mc.Img.Out.at(oz), Cg.Cg.ref_scan.trie(rz), ids, refs, meta, Mc.Img.Out.cells(oz), ez)
                      +ep = Equal.cong(U32, U32, w => U32.sub(w, 1), Cg.Cg.ref_scan.at(ry), Mc.Img.Out.at(oy), ey)
                      hrc_z = sz(rc, hrc)
                      hrc_y : SS.RefCellsOk(x, meta, m, Cg.Cg.ref_scan.trie(ry)) =
                        (%Equal.sym(U32, Cg.Cg.ref_scan.at(rz), Mc.Img.Out.at(oz), ez) :
                          SS.RefCellsOk(x, meta, m, Cg.Cg.ref_scan.trie(Cg.Cg.ref_scan.term(b, _, Cg.Cg.ref_scan.trie(rz))))
                         sb(Cg.Cg.ref_scan.trie(rz), hrc_z))
                      %Equal.sym(U32, U32.sub(Cg.Cg.ref_scan.at(ry), 1), pat, ep) :
                        SS.RefCellsOk(x, meta, m, Cg.Cg.ref_scan.trie(Cg.Cg.ref_scan.term(a, _, Cg.Cg.ref_scan.trie(ry))))
                      sa(Cg.Cg.ref_scan.trie(ry), hrc_y),
                    lay_out})))
    case Bk.Term.Rfl{}:
      SI.ScanRes{+rc => hrc => hrc,
        si.lay.step(Cr.Cir.Cell{Mc.Img.header(Mc.T.rfl(), 0, 1536, 0), 0, 0, 0}, acc, Bk.Term.Rfl{}, tail, m, I.Cx.terms(ds), k, upto, lay)}
    case Bk.Term.Rwt{+e, +p, +f}:
      +x = I.Cx.of(ds, k, first)
      +refs = SI.refs(ds)
      +of = Mc.Img.go(f, ids, refs, meta, upto, acc)
      +op = Mc.Img.go(p, ids, refs, meta, Mc.Img.Out.at(of), Mc.Img.Out.cells(of))
      +pfv = U32.max(Mc.Img.down(Mc.Img.Out.fv(op), 2), Mc.Img.Out.fv(of))
      +pat = U32.sub(Mc.Img.Out.at(op), 1)
      +pcell : Cr.Cir.Cell = Cr.Cir.Cell{Mc.Img.header(Mc.T.rwt_pf(), 0, 1024, pfv), 0, Mc.Img.Out.at(op), Mc.Img.Out.at(of)}
      +pc : List<&2, Cr.Cir.Cell> = Con{pcell, Mc.Img.Out.cells(op)}
      +oe = Mc.Img.go(e, ids, refs, meta, pat, pc)
      +laye = si.lay.step(Cr.Cir.Cell{Mc.Img.header(Mc.T.rwt(), 0, 1024, U32.max(Mc.Img.Out.fv(oe), pfv)), 0, Mc.Img.Out.at(oe), pat},
        Mc.Img.Out.cells(oe), Bk.Term.Rwt{e, p, f}, I.Cx.pre(e, Con{Bk.Term.Efq{}, I.Cx.pre(p, I.Cx.pre(f, tail))}), m, I.Cx.terms(ds), k, Mc.Img.Out.at(oe), lay)
      si.scan.elim(x, meta, m, e, pat, pc, Con{Bk.Term.Efq{}, I.Cx.pre(p, I.Cx.pre(f, tail))}, SI.ScanRes<x, meta, m, Bk.Term.Rwt{e, p, f}, upto, acc, tail>,
        si.ref_scan.term.ok(e, ds, ids, meta, k, first, m, h307, pat, pc, Con{Bk.Term.Efq{}, I.Cx.pre(p, I.Cx.pre(f, tail))}, laye),
        se => lay_p =>
          +layp = si.lay.step(pcell, Mc.Img.Out.cells(op), Bk.Term.Efq{}, I.Cx.pre(p, I.Cx.pre(f, tail)), m, I.Cx.terms(ds), k, Mc.Img.Out.at(op), lay_p)
          si.scan.elim(x, meta, m, p, Mc.Img.Out.at(of), Mc.Img.Out.cells(of), I.Cx.pre(f, tail), SI.ScanRes<x, meta, m, Bk.Term.Rwt{e, p, f}, upto, acc, tail>,
            si.ref_scan.term.ok(p, ds, ids, meta, k, first, m, h307, Mc.Img.Out.at(of), Mc.Img.Out.cells(of), I.Cx.pre(f, tail), layp),
            sp => layf =>
              si.scan.elim(x, meta, m, f, upto, acc, tail, SI.ScanRes<x, meta, m, Bk.Term.Rwt{e, p, f}, upto, acc, tail>,
                si.ref_scan.term.ok(f, ds, ids, meta, k, first, m, h307, upto, acc, tail, layf),
                sf => lay_out =>
                  SI.ScanRes{
                    +rc => hrc =>
                      +rf = Cg.Cg.ref_scan.term(f, upto, rc)
                      +ef = CPf.ref_scan.at_eq(f, upto, upto, rc, ids, refs, meta, acc, {==})
                      +rp = Cg.Cg.ref_scan.term(p, Cg.Cg.ref_scan.at(rf), Cg.Cg.ref_scan.trie(rf))
                      +ep0 = CPf.ref_scan.at_eq(p, Cg.Cg.ref_scan.at(rf), Mc.Img.Out.at(of), Cg.Cg.ref_scan.trie(rf), ids, refs, meta, Mc.Img.Out.cells(of), ef)
                      +ep = Equal.cong(U32, U32, w => U32.sub(w, 1), Cg.Cg.ref_scan.at(rp), Mc.Img.Out.at(op), ep0)
                      hrc_f = sf(rc, hrc)
                      hrc_p : SS.RefCellsOk(x, meta, m, Cg.Cg.ref_scan.trie(rp)) =
                        (%Equal.sym(U32, Cg.Cg.ref_scan.at(rf), Mc.Img.Out.at(of), ef) :
                          SS.RefCellsOk(x, meta, m, Cg.Cg.ref_scan.trie(Cg.Cg.ref_scan.term(p, _, Cg.Cg.ref_scan.trie(rf))))
                         sp(Cg.Cg.ref_scan.trie(rf), hrc_f))
                      %Equal.sym(U32, U32.sub(Cg.Cg.ref_scan.at(rp), 1), pat, ep) :
                        SS.RefCellsOk(x, meta, m, Cg.Cg.ref_scan.trie(Cg.Cg.ref_scan.term(e, _, Cg.Cg.ref_scan.trie(rp))))
                      se(Cg.Cg.ref_scan.trie(rp), hrc_p),
                    lay_out})))

def si.ref_scan.defs.ok(
  dl: List<&2, Bk.Def>, +ds: List<&2, Bk.Def>, +ids: Mc.Img.Trie, +meta: Mc.Img.Trie,
  +k: U32, +first: U32, +m: Cr.Cir.Cells, +h307: N.Le(307n, U32.to_nat(k)), +at: U32, +rc: Mc.Img.Trie,
  hrc: SS.RefCellsOk(I.Cx.of(ds, k, first), meta, m, rc),
  lay: IP.st.Lay(IP.st.bodies.rec(dl, ids, SI.refs(ds), meta, at, Nil{}), I.Cx.bodies(dl), m, I.Cx.terms(ds), k, at)
) -> SS.RefCellsOk(I.Cx.of(ds, k, first), meta, m, Cg.Cg.ref_scan.defs(dl, Mc.Img.defs(dl, at), rc)):
  match dl:
    case Nil{}:
      hrc
    case Con{Bk.Def{_, _, +v, _}, +rest}:
      +upto = U32.add(at, Mc.Img.size(v))
      +rest_cells = IP.st.bodies.rec(rest, ids, SI.refs(ds), meta, upto, Nil{})
      +ea = IP.st.body.at(v, ids, SI.refs(ds), meta, at, rest_cells)
      +lay_v : IP.st.Lay(Mc.Img.Out.cells(Mc.Img.go(v, ids, SI.refs(ds), meta, upto, rest_cells)), I.Cx.pre(v, I.Cx.bodies(rest)),
        m, I.Cx.terms(ds), k, Mc.Img.Out.at(Mc.Img.go(v, ids, SI.refs(ds), meta, upto, rest_cells))) =
        IP.st.lay.rew(Mc.Img.Out.cells(Mc.Img.go(v, ids, SI.refs(ds), meta, upto, rest_cells)), I.Cx.pre(v, I.Cx.bodies(rest)),
          m, I.Cx.terms(ds), k, at, Mc.Img.Out.at(Mc.Img.go(v, ids, SI.refs(ds), meta, upto, rest_cells)),
          Equal.sym(U32, Mc.Img.Out.at(Mc.Img.go(v, ids, SI.refs(ds), meta, upto, rest_cells)), at, ea), lay)
      si.scan.elim(I.Cx.of(ds, k, first), meta, m, v, upto, rest_cells, I.Cx.bodies(rest),
        SS.RefCellsOk(I.Cx.of(ds, k, first), meta, m, Cg.Cg.ref_scan.defs(rest, Mc.Img.defs(rest, upto), Cg.Cg.ref_scan.trie(Cg.Cg.ref_scan.term(v, upto, rc)))),
        si.ref_scan.term.ok(v, ds, ids, meta, k, first, m, h307, upto, rest_cells, I.Cx.bodies(rest), lay_v),
        sv => lay_rest =>
          si.ref_scan.defs.ok(rest, ds, ids, meta, k, first, m, h307, upto,
            Cg.Cg.ref_scan.trie(Cg.Cg.ref_scan.term(v, upto, rc)), sv(rc, hrc), lay_rest))

def si.ref_cells.h307(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +meta: Mc.Img.Trie, +k: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +ek: {k == Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)) : U32}
) -> N.Le(307n, U32.to_nat(k)):
  +hsm = IP.st.hsm(p, ds, rd, small)
  +ekn = IP.st.k_nat(ds, k, ek, hsm)
  N.le_rw_r(307n, List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), U32.to_nat(k),
    Equal.sym(Nat, U32.to_nat(k), List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), ekn),
    N.le_rw_r(307n, Nat.add(307n, IP.st.Fl(ds, 0n)), List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)),
      Equal.sym(Nat, List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), Nat.add(307n, IP.st.Fl(ds, 0n)), IP.st.cells.len(ds)),
      N.le_add_r(307n, IP.st.Fl(ds, 0n))))

def si.ref_cells.lay_b(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +meta: Mc.Img.Trie, +k: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +ek: {k == Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)) : U32}
) -> IP.st.Lay(IP.st.bodies.rec(ds, SI.ids(ds), SI.refs(ds), meta, Mc.I.book(), Nil{}), I.Cx.bodies(ds),
    Cr.Cir.load(SI.cells_of(ds, meta), 1, Cr.Cir.Cells.none{}), I.Cx.terms(ds), k, Mc.I.book()):
  +m1 = Cr.Cir.load(SI.cells_of(ds, meta), 1, Cr.Cir.Cells.none{})
  +lay = si.lay.cells_of(p, ds, meta, k, rd, small, ek)
  +lay307 = IP.st.lay.drop(307n, SI.cells_of(ds, meta), I.Cx.terms(ds), m1, I.Cx.terms(ds), k, 1, lay)
  +bods = Mc.Img.bodies(ds, SI.es(ds), SI.ids(ds), SI.refs(ds), meta)
  +eb = Equal.trans(List<&2, Cr.Cir.Cell>, IP.st.Drop(Cr.Cir.Cell, 307n, SI.cells_of(ds, meta)),
    bods, IP.st.bodies.rec(ds, SI.ids(ds), SI.refs(ds), meta, Mc.I.book(), Nil{}),
    si.drop307.prefix(Mc.Img.trie.find(SI.refs(ds), Pg.Program.name.main()), bods),
    IP.st.bodies.eq(ds, SI.ids(ds), SI.refs(ds), meta, Mc.I.book()))
  (%eb : IP.st.Lay(_, I.Cx.bodies(ds), m1, I.Cx.terms(ds), k, Mc.I.book())
   %si.drop307.terms(ds) : IP.st.Lay(IP.st.Drop(Cr.Cir.Cell, 307n, SI.cells_of(ds, meta)), _, m1, I.Cx.terms(ds), k, Mc.I.book()); lay307)

# Theorem 2a: RefCellsOk at initial load of SI.cells_of(ds, meta)
def SI.ref_cells.ok(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +meta: Mc.Img.Trie, +k: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +ek: {k == Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)) : U32}
) -> SS.RefCellsOk(I.Cx.of(ds, k, first), meta, Cr.Cir.load(SI.cells_of(ds, meta), 1, Cr.Cir.Cells.none{}), SI.rc(ds)):
  +x = I.Cx.of(ds, k, first)
  +m1 = Cr.Cir.load(SI.cells_of(ds, meta), 1, Cr.Cir.Cells.none{})
  +h307 = si.ref_cells.h307(p, ds, meta, k, rd, small, ek)
  +lay_b = si.ref_cells.lay_b(p, ds, meta, k, rd, small, ek)
  hrc0 : SS.RefCellsOk(x, meta, m1, Mc.Img.Trie.none{}) =
    +nm => +hnz => K.bool.ff({SS.ImgOK.at(U32.to_nat(k), x, meta, m1, 0, Bk.Term.Ref{nm}) == True{} : Bool}, hnz)
  si.ref_scan.defs.ok(ds, ds, SI.ids(ds), meta, k, first, m1, h307, Mc.I.book(), Mc.Img.Trie.none{}, hrc0, lay_b)

# Theorem 2b: RefCellsOk for Cg.compile(ds)
def SI.ref_cells.compile(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +k: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +ek: {k == Cr.Wasm.encode.len(Cr.Cir.Cell, CS.Result.cells(Cg.Cg.compile(ds))) : U32}
) -> SS.RefCellsOk(I.Cx.of(ds, k, first), SI.meta(ds), Cr.Cir.load(CS.Result.cells(Cg.Cg.compile(ds)), 1, Cr.Cir.Cells.none{}), SI.rc(ds)):
  +ec = SI.compile.cells_eq(ds)
  +ek0 = Equal.trans(U32, k, Cr.Wasm.encode.len(Cr.Cir.Cell, CS.Result.cells(Cg.Cg.compile(ds))), Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)), ek,
    Equal.trans(U32, Cr.Wasm.encode.len(Cr.Cir.Cell, CS.Result.cells(Cg.Cg.compile(ds))),
      Cr.Wasm.encode.len(Cr.Cir.Cell, SI.cells_of(ds, SI.meta(ds))), Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)),
      Equal.cong(List<&2, Cr.Cir.Cell>, U32, z => Cr.Wasm.encode.len(Cr.Cir.Cell, z), CS.Result.cells(Cg.Cg.compile(ds)), SI.cells_of(ds, SI.meta(ds)), ec),
      SI.cells_of.encode_len(ds, SI.meta(ds))))
  %Equal.sym(List<&2, Cr.Cir.Cell>, CS.Result.cells(Cg.Cg.compile(ds)), SI.cells_of(ds, SI.meta(ds)), ec) :
    SS.RefCellsOk(I.Cx.of(ds, k, first), SI.meta(ds), Cr.Cir.load(_, 1, Cr.Cir.Cells.none{}), SI.rc(ds))
  SI.ref_cells.ok(p, ds, SI.meta(ds), k, first, rd, small, ek0)

# Theorem 2c: Frame invariance of SS.RefCellsOk under I.ImgOK.agree
def SI.ref_cells.frame(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +rc: Mc.Img.Trie,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +ha: {I.ImgOK.agree(x, m, m2) == True{} : Bool},
  hrc: SS.RefCellsOk(x, meta, m, rc)) ->
  SS.RefCellsOk(x, meta, m2, rc):
  +k => +hnz => SI.img_ok.at.frame(x, meta, m, m2, Mc.Img.trie.find(rc, k), Bk.Term.Ref{k}, h307, ha, hrc(k, hnz))

# =============================================================================
# Section 3: ConstsOk(x, meta, m, SI.consts(ds))
# =============================================================================

def si.is_closed_val.vals(+ds: List<&2, Bk.Def>, t: Bk.Term, +h: {Cg.Cg.is_closed_val(t) == True{} : Bool}) ->
  {El.Eval.vals(ds, t, False{}) == True{} : Bool}:
  match t:
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Tup{q, +a, +b}:
      match q:
        case Bk.Quan.Q0{}:
          K.bool.ff({El.Eval.vals(ds, Bk.Term.Tup{Bk.Quan.Q0{}, a, b}, False{}) == True{} : Bool}, h)
        case Bk.Quan.Q1{}:
          +ha = si.is_closed_val.vals(ds, a, K.bool.and_l(Cg.Cg.is_closed_val(a), Cg.Cg.is_closed_val(b), h))
          +hb = si.is_closed_val.vals(ds, b, K.bool.and_r(Cg.Cg.is_closed_val(a), Cg.Cg.is_closed_val(b), h))
          K.bool.and_i(El.Eval.vals(ds, a, False{}), El.Eval.vals(ds, b, False{}), ha, hb)
        case Bk.Quan.Q2{}:
          +ha = si.is_closed_val.vals(ds, a, K.bool.and_l(Cg.Cg.is_closed_val(a), Cg.Cg.is_closed_val(b), h))
          +hb = si.is_closed_val.vals(ds, b, K.bool.and_r(Cg.Cg.is_closed_val(a), Cg.Cg.is_closed_val(b), h))
          K.bool.and_i(El.Eval.vals(ds, a, False{}), El.Eval.vals(ds, b, False{}), ha, hb)
    case Bk.Term.Var{_}:
      K.bool.ff({El.Eval.vals(ds, t, False{}) == True{} : Bool}, h)
    case Bk.Term.Ref{_}:
      K.bool.ff({El.Eval.vals(ds, t, False{}) == True{} : Bool}, h)
    case Bk.Term.Ann{_, _}:
      K.bool.ff({El.Eval.vals(ds, t, False{}) == True{} : Bool}, h)
    case Bk.Term.Let{_, _, _}:
      K.bool.ff({El.Eval.vals(ds, t, False{}) == True{} : Bool}, h)
    case Bk.Term.Typ{_}:
      K.bool.ff({El.Eval.vals(ds, t, False{}) == True{} : Bool}, h)
    case Bk.Term.Min{_, _}:
      K.bool.ff({El.Eval.vals(ds, t, False{}) == True{} : Bool}, h)
    case Bk.Term.All{_, _, _}:
      K.bool.ff({El.Eval.vals(ds, t, False{}) == True{} : Bool}, h)
    case Bk.Term.Lam{_, _}:
      K.bool.ff({El.Eval.vals(ds, t, False{}) == True{} : Bool}, h)
    case Bk.Term.App{_, _, _}:
      K.bool.ff({El.Eval.vals(ds, t, False{}) == True{} : Bool}, h)
    case Bk.Term.Sig{_, _, _}:
      K.bool.ff({El.Eval.vals(ds, t, False{}) == True{} : Bool}, h)
    case Bk.Term.Prj{_}:
      K.bool.ff({El.Eval.vals(ds, t, False{}) == True{} : Bool}, h)
    case Bk.Term.Mat{_, _, _}:
      K.bool.ff({El.Eval.vals(ds, t, False{}) == True{} : Bool}, h)
    case Bk.Term.Efq{}:
      K.bool.ff({El.Eval.vals(ds, t, False{}) == True{} : Bool}, h)
    case Bk.Term.Eql{_, _, _}:
      K.bool.ff({El.Eval.vals(ds, t, False{}) == True{} : Bool}, h)
    case Bk.Term.Rwt{_, _, _}:
      K.bool.ff({El.Eval.vals(ds, t, False{}) == True{} : Bool}, h)

# Trie lookup preservation helpers for Cg.consts.go
def si.trie.get_add_same(+k: List<&2, Word(8n)>, +t: Mc.Img.Trie, +v: U32,
  +hn: {Mc.Img.trie.get(k, t) == None{} : Maybe<&2, U32>}) ->
  {Mc.Img.trie.get(k, Mc.Img.trie.add(t, k, v)) == Some{v} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Mc.Img.trie.get(k, t), None{}, hn) :
    {Mc.Img.trie.get(k, Mc.Img.trie.add.if(_, t, Mc.Img.hash(k, 5381), k, v)) == Some{v} : Maybe<&2, U32>}
  IP.st.tr.get.put_at.same(k, t, v)

def si.trie.get_add_other(+k1: List<&2, Word(8n)>, +k2: List<&2, Word(8n)>, +t: Mc.Img.Trie, +v: U32,
  +hb: {Sd.Name.is_eq(k1, k2) == False{} : Bool}) ->
  {Mc.Img.trie.get(k2, Mc.Img.trie.add(t, k1, v)) == Mc.Img.trie.get(k2, t) : Maybe<&2, U32>}:
  IP.st.tr.maybe.split(Mc.Img.trie.get(k1, t),
    {Mc.Img.trie.get(k2, Mc.Img.trie.add.if(Mc.Img.trie.get(k1, t), t, Mc.Img.hash(k1, 5381), k1, v)) == Mc.Img.trie.get(k2, t) : Maybe<&2, U32>},
    hr =>
      %Equal.sym(Maybe<&2, U32>, Mc.Img.trie.get(k1, t), None{}, hr) :
        {Mc.Img.trie.get(k2, Mc.Img.trie.add.if(_, t, Mc.Img.hash(k1, 5381), k1, v)) == Mc.Img.trie.get(k2, t) : Maybe<&2, U32>}
      IP.st.tr.get.put_at.other(k1, k2, t, v, hb),
    u => hs =>
      %Equal.sym(Maybe<&2, U32>, Mc.Img.trie.get(k1, t), Some{u}, hs) :
        {Mc.Img.trie.get(k2, Mc.Img.trie.add.if(_, t, Mc.Img.hash(k1, 5381), k1, v)) == Mc.Img.trie.get(k2, t) : Maybe<&2, U32>}
      {==})

def si.trie.get_add_some(+k1: List<&2, Word(8n)>, +k2: List<&2, Word(8n)>, +t: Mc.Img.Trie, +v: U32, +u: U32,
  +hs: {Mc.Img.trie.get(k2, t) == Some{u} : Maybe<&2, U32>}) ->
  {Mc.Img.trie.get(k2, Mc.Img.trie.add(t, k1, v)) == Some{u} : Maybe<&2, U32>}:
  IP.st.tr.name.split(k1, k2, Sd.Name.is_eq(k1, k2), {==},
    {Mc.Img.trie.get(k2, Mc.Img.trie.add(t, k1, v)) == Some{u} : Maybe<&2, U32>},
    +eq => _ =>
      +hs1 = Equal.trans(Maybe<&2, U32>, Mc.Img.trie.get(k1, t), Mc.Img.trie.get(k2, t), Some{u},
        Equal.cong(List<&2, Word(8n)>, Maybe<&2, U32>, z => Mc.Img.trie.get(z, t), k1, k2, eq), hs)
      %Equal.sym(Maybe<&2, U32>, Mc.Img.trie.get(k1, t), Some{u}, hs1) :
        {Mc.Img.trie.get(k2, Mc.Img.trie.add.if(_, t, Mc.Img.hash(k1, 5381), k1, v)) == Some{u} : Maybe<&2, U32>}
      hs,
    _ => +hb =>
      Equal.trans(Maybe<&2, U32>, Mc.Img.trie.get(k2, Mc.Img.trie.add(t, k1, v)), Mc.Img.trie.get(k2, t), Some{u},
        si.trie.get_add_other(k1, k2, t, v, hb), hs))

def si.consts_go.preserves_some(
  dl: List<&2, Bk.Def>, el: List<&2, Mc.Img.Def>, +t: Mc.Img.Trie, +k: List<&2, Word(8n)>, +u: U32,
  +hs: {Mc.Img.trie.get(k, t) == Some{u} : Maybe<&2, U32>}
) -> {Mc.Img.trie.get(k, Cg.Cg.consts.go(dl, el, t)) == Some{u} : Maybe<&2, U32>}:
  match dl el:
    case Con{Bk.Def{+dk, _, +dv, _}, rds} Con{Mc.Img.Def{_, +at, _}, res}:
      +val = Bool.pick(U32, Cg.Cg.is_closed_val(dv), at, Bool.pick(U32, Cg.Cg.takes_term(dv), 1, 0))
      si.consts_go.preserves_some(rds, res, Mc.Img.trie.add(t, dk, val), k, u, si.trie.get_add_some(dk, k, t, val, u, hs))
    case Nil{} _:
      hs
    case Con{_, _} Nil{}:
      hs

# at >= 308 (and at <= im) implies at >= 2; actually any at >= 2 works, and ImgOK.bodies gives at >= 308
def si.cmp_ge(c: Cmp, +x: Nat, +y: Nat, r: N.Rel(c, x, y), h: N.Le(y, x)) -> {Cmp.is_ge(c) == True{} : Bool}:
  match c:
    case LT{}:
      Empty.absurd({Cmp.is_ge(LT{}) == True{} : Bool}, si.le_succ_self(x, N.le_trans(1n+x, y, x, r, h)))
    case EQ{}:
      {==}
    case GT{}:
      {==}

def si.u32.ge2_of_308(+at: U32, +h308: N.Le(308n, U32.to_nat(at))) -> {U32.is_ge(at, 2) == True{} : Bool}:
  +h2 = N.le_trans(2n, 308n, U32.to_nat(at), Unit{}, h308)
  si.cmp_ge(U32.cmp(at, 2), U32.to_nat(at), U32.to_nat(2), N.U32.rel(at, 2), h2)

def si.book_get.head(
  +dk: List<&2, Word(8n)>, +dT: Bk.Term, +dv: Bk.Term, +dop: Bool, +rest: List<&2, Bk.Def>,
  +k: List<&2, Word(8n)>, +heq: {Sd.Name.is_eq(dk, k) == True{} : Bool}
) -> {El.Book.get(Con{Bk.Def{dk, dT, dv, dop}, rest}, k) == Some{Bk.Def{dk, dT, dv, dop}} : Maybe<Bk.Def>}:
  %Equal.sym(Bool, Sd.Name.is_eq(dk, k), True{}, heq) :
    {El.Book.get.if(_, Bk.Def{dk, dT, dv, dop}, El.Book.get(rest, k)) == Some{Bk.Def{dk, dT, dv, dop}} : Maybe<Bk.Def>}
  {==}

def si.book_get.tail(
  +dk: List<&2, Word(8n)>, +dT: Bk.Term, +dv: Bk.Term, +dop: Bool, +rest: List<&2, Bk.Def>,
  +k: List<&2, Word(8n)>, +hne: {Sd.Name.is_eq(dk, k) == False{} : Bool}
) -> {El.Book.get(Con{Bk.Def{dk, dT, dv, dop}, rest}, k) == El.Book.get(rest, k) : Maybe<Bk.Def>}:
  %Equal.sym(Bool, Sd.Name.is_eq(dk, k), False{}, hne) :
    {El.Book.get.if(_, Bk.Def{dk, dT, dv, dop}, El.Book.get(rest, k)) == El.Book.get(rest, k) : Maybe<Bk.Def>}
  {==}

def si.consts.val_ok(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +k: List<&2, Word(8n)>,
  +dk: List<&2, Word(8n)>, +dT: Bk.Term, +dv: Bk.Term, +dop: Bool, +at: U32,
  +hget: {El.Book.get(Hp.Cx.ds(x), k) == Some{Bk.Def{dk, dT, dv, dop}} : Maybe<Bk.Def>},
  +hat: {SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, m, at, dv) == True{} : Bool},
  +hge2: {U32.is_ge(at, 2) == True{} : Bool}
) -> SS.ConstsOk.at(x, meta, m, k, Bool.pick(U32, Cg.Cg.is_closed_val(dv), at, Bool.pick(U32, Cg.Cg.takes_term(dv), 1, 0))):
  K.bool.case(Cg.Cg.is_closed_val(dv),
    SS.ConstsOk.at(x, meta, m, k, Bool.pick(U32, Cg.Cg.is_closed_val(dv), at, Bool.pick(U32, Cg.Cg.takes_term(dv), 1, 0))),
    +hcv =>
      %Equal.sym(Bool, Cg.Cg.is_closed_val(dv), True{}, hcv) :
        SS.ConstsOk.at(x, meta, m, k, Bool.pick(U32, _, at, Bool.pick(U32, Cg.Cg.takes_term(dv), 1, 0)))
      %Equal.sym(Bool, U32.is_ge(at, 2), True{}, hge2) :
        SS.ConstsOk.of(_, U32.is_eq(at, 1), x, meta, m, k, at)
      (dv, ((dk, (dT, (dop, hget))),
        IP.img.bool.and3_i(Cg.Cg.is_closed_val(dv), SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, m, at, dv),
          El.Eval.vals(Hp.Cx.ds(x), dv, False{}), hcv, hat, si.is_closed_val.vals(Hp.Cx.ds(x), dv, hcv)))),
    +hncv =>
      %Equal.sym(Bool, Cg.Cg.is_closed_val(dv), False{}, hncv) :
        SS.ConstsOk.at(x, meta, m, k, Bool.pick(U32, _, at, Bool.pick(U32, Cg.Cg.takes_term(dv), 1, 0)))
      K.bool.case(Cg.Cg.takes_term(dv),
        SS.ConstsOk.at(x, meta, m, k, Bool.pick(U32, Cg.Cg.takes_term(dv), 1, 0)),
        +htt =>
          %Equal.sym(Bool, Cg.Cg.takes_term(dv), True{}, htt) :
            SS.ConstsOk.at(x, meta, m, k, Bool.pick(U32, _, 1, 0))
          (dv, ((dk, (dT, (dop, hget))), htt)),
        +hntt =>
          %Equal.sym(Bool, Cg.Cg.takes_term(dv), False{}, hntt) :
            SS.ConstsOk.at(x, meta, m, k, Bool.pick(U32, _, 1, 0))
          Unit{}))

def si.up.to_nat(n: Nat, +a: U32, +M: U32, +h: N.Le(Nat.add(U32.to_nat(a), n), U32.to_nat(M))) ->
  {U32.to_nat(IP.img.up(n, a)) == Nat.add(U32.to_nat(a), n) : Nat}:
  match n:
    case 0n:
      Equal.sym(Nat, Nat.add(U32.to_nat(a), 0n), U32.to_nat(a), N.add_zero(U32.to_nat(a)))
    case 1n+(+p):
      +h1 = N.le_rw_l(Nat.add(U32.to_nat(a), 1n+p), 1n+Nat.add(U32.to_nat(a), p), U32.to_nat(M), N.add_succ_r(U32.to_nat(a), p), h)
      +haM = N.le_trans(1n+U32.to_nat(a), 1n+Nat.add(U32.to_nat(a), p), U32.to_nat(M), N.le_add_r(U32.to_nat(a), p), h1)
      +ei = IP.img.u32.inc_nat(a, M, haM)
      +h2 = N.le_rw_l(1n+Nat.add(U32.to_nat(a), p), Nat.add(U32.to_nat(U32.inc(a)), p), U32.to_nat(M),
        Equal.cong(Nat, Nat, z => Nat.add(z, p), 1n+U32.to_nat(a), U32.to_nat(U32.inc(a)),
          Equal.sym(Nat, U32.to_nat(U32.inc(a)), 1n+U32.to_nat(a), ei)), h1)
      Equal.trans(Nat, U32.to_nat(IP.img.up(p, U32.inc(a))), Nat.add(U32.to_nat(U32.inc(a)), p), Nat.add(U32.to_nat(a), 1n+p),
        si.up.to_nat(p, U32.inc(a), M, h2),
        Equal.trans(Nat, Nat.add(U32.to_nat(U32.inc(a)), p), 1n+Nat.add(U32.to_nat(a), p), Nat.add(U32.to_nat(a), 1n+p),
          Equal.cong(Nat, Nat, z => Nat.add(z, p), U32.to_nat(U32.inc(a)), 1n+U32.to_nat(a), ei),
          Equal.sym(Nat, Nat.add(U32.to_nat(a), 1n+p), 1n+Nat.add(U32.to_nat(a), p), N.add_succ_r(U32.to_nat(a), p))))

def si.consts_go.ok(
  dl: List<&2, Bk.Def>, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +t: Mc.Img.Trie,
  +at: U32, +k: List<&2, Word(8n)>, +M: U32,
  +hget: {El.Book.get(Hp.Cx.ds(x), k) == El.Book.get(dl, k) : Maybe<Bk.Def>},
  +hn: {Mc.Img.trie.get(k, t) == None{} : Maybe<&2, U32>},
  +hbod: {SS.ImgOK.bodies(dl, U32.to_nat(Hp.Cx.im(x)), x, meta, m, at) == True{} : Bool},
  +h308: N.Le(308n, U32.to_nat(at)),
  +hrem: N.Le(Nat.add(U32.to_nat(at), IP.st.Fl(dl, 0n)), 1n+U32.to_nat(Hp.Cx.im(x))),
  +hkM: N.Le(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(M))
) -> SS.ConstsOk.at(x, meta, m, k, Mc.Img.trie.find(Cg.Cg.consts.go(dl, Mc.Img.defs(dl, at), t), k)):
  match dl:
    case Nil{}:
      %Equal.sym(Maybe<&2, U32>, Mc.Img.trie.get(k, t), None{}, hn) :
        SS.ConstsOk.at(x, meta, m, k, Mc.Img.trie.find.of(_))
      Unit{}
    case Con{Bk.Def{+dk, +dT, +dv, +dop}, +rds}:
      +sz = Mc.Img.size(dv)
      +upto = U32.add(at, sz)
      +val = Bool.pick(U32, Cg.Cg.is_closed_val(dv), at, Bool.pick(U32, Cg.Cg.takes_term(dv), 1, 0))
      +hat = IP.img.bool.and4_3(Bool.not(U32.is_zero(at)), U32.is_le(at, Hp.Cx.im(x)),
        SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, m, at, dv),
        SS.ImgOK.bodies(rds, U32.to_nat(Hp.Cx.im(x)), x, meta, m, upto), hbod)
      +hrbod = IP.img.bool.and4_4(Bool.not(U32.is_zero(at)), U32.is_le(at, Hp.Cx.im(x)),
        SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, m, at, dv),
        SS.ImgOK.bodies(rds, U32.to_nat(Hp.Cx.im(x)), x, meta, m, upto), hbod)
      IP.st.tr.name.split(dk, k, Sd.Name.is_eq(dk, k), {==},
        SS.ConstsOk.at(x, meta, m, k, Mc.Img.trie.find(Cg.Cg.consts.go(rds, Mc.Img.defs(rds, upto), Mc.Img.trie.add(t, dk, val)), k)),
        +eq => +heq =>
          +hn_dk = Equal.trans(Maybe<&2, U32>, Mc.Img.trie.get(dk, t), Mc.Img.trie.get(k, t), None{},
            Equal.cong(List<&2, Word(8n)>, Maybe<&2, U32>, z => Mc.Img.trie.get(z, t), dk, k, eq), hn)
          +hs1 = Equal.trans(Maybe<&2, U32>, Mc.Img.trie.get(k, Mc.Img.trie.add(t, dk, val)),
            Mc.Img.trie.get(dk, Mc.Img.trie.add(t, dk, val)), Some{val},
            Equal.cong(List<&2, Word(8n)>, Maybe<&2, U32>, z => Mc.Img.trie.get(z, Mc.Img.trie.add(t, dk, val)), k, dk,
              Equal.sym(List<&2, Word(8n)>, dk, k, eq)),
            si.trie.get_add_same(dk, t, val, hn_dk))
          +hsf = si.consts_go.preserves_some(rds, Mc.Img.defs(rds, upto), Mc.Img.trie.add(t, dk, val), k, val, hs1)
          +hget_v = Equal.trans(Maybe<Bk.Def>, El.Book.get(Hp.Cx.ds(x), k),
            El.Book.get(Con{Bk.Def{dk, dT, dv, dop}, rds}, k), Some{Bk.Def{dk, dT, dv, dop}},
            hget, si.book_get.head(dk, dT, dv, dop, rds, k, heq))
          %Equal.sym(Maybe<&2, U32>, Mc.Img.trie.get(k, Cg.Cg.consts.go(rds, Mc.Img.defs(rds, upto), Mc.Img.trie.add(t, dk, val))), Some{val}, hsf) :
            SS.ConstsOk.at(x, meta, m, k, Mc.Img.trie.find.of(_))
          si.consts.val_ok(x, meta, m, k, dk, dT, dv, dop, at, hget_v, hat, si.u32.ge2_of_308(at, h308)),
        _ => +hne =>
          +hget_r = Equal.trans(Maybe<Bk.Def>, El.Book.get(Hp.Cx.ds(x), k),
            El.Book.get(Con{Bk.Def{dk, dT, dv, dop}, rds}, k), El.Book.get(rds, k),
            hget, si.book_get.tail(dk, dT, dv, dop, rds, k, hne))
          +hn_r = Equal.trans(Maybe<&2, U32>, Mc.Img.trie.get(k, Mc.Img.trie.add(t, dk, val)),
            Mc.Img.trie.get(k, t), None{}, si.trie.get_add_other(dk, k, t, val, hne), hn)
          +e_fsz = Equal.sym(Nat, Nat.add(IP.st.Fsz(dv, 0n), IP.st.Fl(rds, 0n)), IP.st.Fsz(dv, IP.st.Fl(rds, 0n)), IP.st.Fsz.dec_r(dv, IP.st.Fl(rds, 0n)))
          +hsum_all = N.le_rw_l(Nat.add(U32.to_nat(at), IP.st.Fsz(dv, IP.st.Fl(rds, 0n))),
            Nat.add(Nat.add(U32.to_nat(at), IP.st.Fsz(dv, 0n)), IP.st.Fl(rds, 0n)),
            1n+U32.to_nat(Hp.Cx.im(x)),
            Equal.trans(Nat, Nat.add(U32.to_nat(at), IP.st.Fsz(dv, IP.st.Fl(rds, 0n))),
              Nat.add(U32.to_nat(at), Nat.add(IP.st.Fsz(dv, 0n), IP.st.Fl(rds, 0n))),
              Nat.add(Nat.add(U32.to_nat(at), IP.st.Fsz(dv, 0n)), IP.st.Fl(rds, 0n)),
              Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(at), z), IP.st.Fsz(dv, IP.st.Fl(rds, 0n)),
                Nat.add(IP.st.Fsz(dv, 0n), IP.st.Fl(rds, 0n)), e_fsz),
              Equal.sym(Nat, Nat.add(Nat.add(U32.to_nat(at), IP.st.Fsz(dv, 0n)), IP.st.Fl(rds, 0n)),
                Nat.add(U32.to_nat(at), Nat.add(IP.st.Fsz(dv, 0n), IP.st.Fl(rds, 0n))),
                N.add_assoc(U32.to_nat(at), IP.st.Fsz(dv, 0n), IP.st.Fl(rds, 0n)))),
            hrem)
          +hsum_v = N.le_trans(Nat.add(U32.to_nat(at), IP.st.Fsz(dv, 0n)),
            Nat.add(Nat.add(U32.to_nat(at), IP.st.Fsz(dv, 0n)), IP.st.Fl(rds, 0n)),
            1n+U32.to_nat(Hp.Cx.im(x)),
            N.le_add_r(Nat.add(U32.to_nat(at), IP.st.Fsz(dv, 0n)), IP.st.Fl(rds, 0n)), hsum_all)
          +e_upto : {U32.to_nat(upto) == Nat.add(U32.to_nat(at), IP.st.Fsz(dv, 0n)) : Nat} =
            Equal.trans(Nat, U32.to_nat(upto), U32.to_nat(IP.img.up(IP.st.Fsz(dv, 0n), at)), Nat.add(U32.to_nat(at), IP.st.Fsz(dv, 0n)),
              Equal.cong(U32, Nat, U32.to_nat, upto, IP.img.up(IP.st.Fsz(dv, 0n), at), IP.st.size.up(dv, at)),
              si.up.to_nat(IP.st.Fsz(dv, 0n), at, M,
                N.le_trans(Nat.add(U32.to_nat(at), IP.st.Fsz(dv, 0n)), 1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(M), hsum_v, hkM)))
          +h308_u = N.le_rw_r(308n, Nat.add(U32.to_nat(at), IP.st.Fsz(dv, 0n)), U32.to_nat(upto),
            Equal.sym(Nat, U32.to_nat(upto), Nat.add(U32.to_nat(at), IP.st.Fsz(dv, 0n)), e_upto),
            N.le_trans(308n, U32.to_nat(at), Nat.add(U32.to_nat(at), IP.st.Fsz(dv, 0n)), h308, N.le_add_r(U32.to_nat(at), IP.st.Fsz(dv, 0n))))
          +hrem_u = N.le_rw_l(Nat.add(Nat.add(U32.to_nat(at), IP.st.Fsz(dv, 0n)), IP.st.Fl(rds, 0n)),
            Nat.add(U32.to_nat(upto), IP.st.Fl(rds, 0n)), 1n+U32.to_nat(Hp.Cx.im(x)),
            Equal.cong(Nat, Nat, z => Nat.add(z, IP.st.Fl(rds, 0n)), Nat.add(U32.to_nat(at), IP.st.Fsz(dv, 0n)), U32.to_nat(upto),
              Equal.sym(Nat, U32.to_nat(upto), Nat.add(U32.to_nat(at), IP.st.Fsz(dv, 0n)), e_upto)),
            hsum_all)
          si.consts_go.ok(rds, x, meta, m, Mc.Img.trie.add(t, dk, val), upto, k, M, hget_r, hn_r, hrbod, h308_u, hrem_u, hkM))

def si.consts.top(+ds: List<&2, Bk.Def>, +meta: Mc.Img.Trie, +k: U32, +first: U32, +m: Cr.Cir.Cells, +M: U32,
  +hbod: {SS.ImgOK.bodies(ds, U32.to_nat(k), I.Cx.of(ds, k, first), meta, m, Mc.I.book()) == True{} : Bool},
  +hrem: N.Le(Nat.add(U32.to_nat(Mc.I.book()), IP.st.Fl(ds, 0n)), 1n+U32.to_nat(k)),
  +hkM: N.Le(1n+U32.to_nat(k), U32.to_nat(M))
) -> SS.ConstsOk(I.Cx.of(ds, k, first), meta, m, SI.consts(ds)):
  +rk => si.consts_go.ok(ds, I.Cx.of(ds, k, first), meta, m, Mc.Img.Trie.none{}, Mc.I.book(), rk, M, {==}, {==}, hbod, Unit{}, hrem, hkM)

# Theorem 3: ConstsOk for any heap m satisfying SS.ImgOK(x, meta, m)
def SI.consts.ok(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +meta: Mc.Img.Trie, +k: U32, +first: U32, +m: Cr.Cir.Cells,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +ek: {k == Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)) : U32},
  +him: {SS.ImgOK(I.Cx.of(ds, k, first), meta, m) == True{} : Bool}
) -> SS.ConstsOk(I.Cx.of(ds, k, first), meta, m, SI.consts(ds)):
  +x = I.Cx.of(ds, k, first)
  +hsm = IP.st.hsm(p, ds, rd, small)
  +ekn = IP.st.k_nat(ds, k, ek, hsm)
  +hkM : N.Le(1n+U32.to_nat(k), U32.to_nat(67108864)) = N.le_rw_l(1n+List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), 1n+U32.to_nat(k), U32.to_nat(67108864),
    Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), U32.to_nat(k),
      Equal.sym(Nat, U32.to_nat(k), List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), ekn)), hsm)
  +ecl = Equal.trans(Nat, Nat.add(307n, IP.st.Fl(ds, 0n)), List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), U32.to_nat(k),
    Equal.sym(Nat, List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), Nat.add(307n, IP.st.Fl(ds, 0n)), IP.st.cells.len(ds)),
    Equal.sym(Nat, U32.to_nat(k), List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), ekn))
  +hrem : N.Le(Nat.add(U32.to_nat(Mc.I.book()), IP.st.Fl(ds, 0n)), 1n+U32.to_nat(k)) =
    N.le_rw_r(1n+Nat.add(307n, IP.st.Fl(ds, 0n)), 1n+Nat.add(307n, IP.st.Fl(ds, 0n)), 1n+U32.to_nat(k),
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(307n, IP.st.Fl(ds, 0n)), U32.to_nat(k), ecl),
      N.le_refl(1n+Nat.add(307n, IP.st.Fl(ds, 0n))))
  +hbod : {SS.ImgOK.bodies(ds, U32.to_nat(k), x, meta, m, Mc.I.book()) == True{} : Bool} = IP.img.bool.and5_5(U32.is_le(307, k), SS.ImgOK.fixed(U32.to_nat(k), x, meta, m),
    Hp.ImgOK.bytes(256n, 0, m), Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()),
    SS.ImgOK.bodies(ds, U32.to_nat(k), x, meta, m, Mc.I.book()), him)
  si.consts.top(ds, meta, k, first, m, 67108864, hbod, hrem, hkM)

def SI.consts.compile(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>,
  +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +s: {I.Start(CS.Result.cells(Cg.Cg.compile(ds)), i, m, k, len, pg, lim, first) == True{} : Bool}
) -> SS.ConstsOk(I.Cx.of(ds, k, first), SI.meta(ds), Cr.Cir.load(CS.Result.cells(Cg.Cg.compile(ds)), 1, Cr.Cir.Cells.none{}), SI.consts(ds)):
  +ec = SI.compile.cells_eq(ds)
  +s1 : {I.Start(SI.cells_of(ds, SI.meta(ds)), i, m, k, len, pg, lim, first) == True{} : Bool} =
    (%ec : {I.Start(_, i, m, k, len, pg, lim, first) == True{} : Bool}; s)
  +s0 : {I.Start(Mc.Img.cells(ds), i, m, k, len, pg, lim, first) == True{} : Bool} =
    (%SI.start.equiv(ds, SI.meta(ds), i, m, k, len, pg, lim, first) : {_ == True{} : Bool}; s1)
  +ek = MeP.mb.start.k(Mc.Img.cells(ds), i, m, k, len, pg, lim, first, s0)
  SI.consts.ok(p, ds, SI.meta(ds), k, first, Cr.Cir.load(CS.Result.cells(Cg.Cg.compile(ds)), 1, Cr.Cir.Cells.none{}),
    rd, small, ek, SI.img_ok.compile(p, ds, i, m, k, len, pg, lim, first, rd, small, s))

# =============================================================================
# Section 4: PrimsMetaOk(ds, meta)
# =============================================================================

def si.u32.ne_to_nz(+v: U32, +h: {U32.is_ne(v, 0) == True{} : Bool}) -> {U32.is_zero(v) == False{} : Bool}:
  K.bool.case(U32.is_zero(v), {U32.is_zero(v) == False{} : Bool},
    +ht => K.bool.ff({U32.is_zero(v) == False{} : Bool}, (%ht : {Bool.not(_) == True{} : Bool}; h)),
    +hf => hf)

# Initial PrimsMetaOk for Mc.Img.prims(ds, refs)
def SI.prims_meta.init(+ds: List<&2, Bk.Def>, +refs: Mc.Img.Trie) -> SS.PrimsMetaOk(ds, Mc.Img.prims(ds, refs)):
  +k => +hnz =>
    +v = Mc.Img.trie.find(Mc.Img.prims(ds, refs), k)
    +eb : {U32.and(v, 255) == v : U32} = IP.st.prims.byte(ds, refs, k)
    +hnz_v : {U32.is_ne(v, 0) == True{} : Bool} = (%eb : {U32.is_ne(_, 0) == True{} : Bool}; hnz)
    %Equal.sym(U32, U32.and(v, 255), v, eb) : Pr.PrimOk(ds, k, _)
    Pr.prims.body_ok(ds, refs, k, v, {==}, si.u32.ne_to_nz(v, hnz_v))

def si.prims_meta.add_meta.go(
  +ds: List<&2, Bk.Def>, +meta: Mc.Img.Trie, +k0: List<&2, Word(8n)>, +cid: U32, +ar: Nat, +qm: U32,
  +k: List<&2, Word(8n)>, +p: U32,
  +hnz: {U32.is_ne(U32.and(p, 255), 0) == True{} : Bool},
  hm: SS.PrimsMetaOk(ds, meta),
  hfa: Or({Mc.Img.trie.find(meta, k) == p : U32}, {k == k0 : List<&2, Word(8n)>} & {p == Cg.Cg.pack_meta(cid, ar, qm) : U32})
) -> Pr.PrimOk(ds, k, U32.and(p, 255)):
  match hfa:
    case Inl{+e_old}:
      +hnz_old : {U32.is_ne(U32.and(Mc.Img.trie.find(meta, k), 255), 0) == True{} : Bool} =
        (%Equal.sym(U32, Mc.Img.trie.find(meta, k), p, e_old) : {U32.is_ne(U32.and(_, 255), 0) == True{} : Bool}; hnz)
      %e_old : Pr.PrimOk(ds, k, U32.and(_, 255))
      hm(k, hnz_old)
    case Inr{(_, e_new)}:
      +elo : {U32.and(p, 255) == 0 : U32} =
        Equal.trans(U32, U32.and(p, 255), U32.and(Cg.Cg.pack_meta(cid, ar, qm), 255), 0,
          Equal.cong(U32, U32, z => U32.and(z, 255), p, Cg.Cg.pack_meta(cid, ar, qm), e_new),
          si.pack_meta.lo_zero(cid, ar, qm))
      K.bool.ff(Pr.PrimOk(ds, k, U32.and(p, 255)),
        (%elo : {U32.is_ne(_, 0) == True{} : Bool}; hnz))

# Adding pack_meta(cid, ar, qm) to meta preserves PrimsMetaOk
def SI.prims_meta.add_meta(
  +ds: List<&2, Bk.Def>, +meta: Mc.Img.Trie, +k0: List<&2, Word(8n)>, +cid: U32, +ar: Nat, +qm: U32,
  hm: SS.PrimsMetaOk(ds, meta)
) -> SS.PrimsMetaOk(ds, Mc.Img.trie.add(meta, k0, Cg.Cg.pack_meta(cid, ar, qm))):
  +k => +hnz =>
    +v0 = Cg.Cg.pack_meta(cid, ar, qm)
    +p = Mc.Img.trie.find(Mc.Img.trie.add(meta, k0, v0), k)
    si.prims_meta.add_meta.go(ds, meta, k0, cid, ar, qm, k, p, hnz, hm, Pr.trie.find_add(meta, k0, v0, k, p, {==}))

def si.prims_meta.commit(
  ok: Bool, +ds: List<&2, Bk.Def>, +cid: U32, +bud0: U32, +bud1: U32, +seen: Mc.Img.Trie,
  +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>,
  +k: List<&2, Word(8n)>, +info: U32, +ar: Nat, +qm: U32, +fn: Cr.Cir.Func,
  hm: SS.PrimsMetaOk(ds, meta)
) -> SS.PrimsMetaOk(ds, SI.acc.meta(Cg.Cg.compile_def.commit(ok, cid, bud0, bud1, seen, cg, meta, funcs, k, info, Cg.Cg.pack_meta(cid, ar, qm), fn, ar))):
  match ok:
    case False{}:
      hm
    case True{}:
      SI.prims_meta.add_meta(ds, meta, k, cid, ar, qm, hm)

def si.prims_meta.built(
  res: Maybe<&2, Cg.Cg.Out>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>,
  hm: SS.PrimsMetaOk(ds, meta)
) -> SS.PrimsMetaOk(ds, SI.acc.meta(Cg.Cg.compile_def.built(res, k, ar, qm, Cg.Cg.pack_meta(cid, ar, qm), cid, bud, seen, cg, meta, funcs))):
  match res:
    case None{}:
      hm
    case Some{Cg.Cg.Out{+body, +mr, +dp, _, +ue, +ul, +hnt}}:
      +wrapped = Cg.Cg.wrap_body(ar, ul, body)
      +bud1 = Cg.Cg.spend.stmt(wrapped, Cg.Cg.spend.nat(15n, bud))
      +fn : Cr.Cir.Func = Cr.Cir.Func{ar, Cg.Cg.nat_max(mr, Cg.Cg.r.first(ar)),
        wrapped, [Mc.M.g(Cg.Cg.r.st(ar)), Mc.M.g(Cg.Cg.r.res(ar))], [0, 0]}
      +info = Cg.Cg.pack_info(cid, ar, qm, dp, Bool.not(ue), hnt)
      si.prims_meta.commit(U32.is_ne(bud1, 0) && Nat.is_le(Cg.Cg.nat_max(mr, Cg.Cg.r.first(ar)), 64n), ds, cid, bud, bud1, seen, cg, meta, funcs, k, info, ar, qm, fn, hm)

def si.prims_meta.sig(
  sr: Cg.Cg.SigRes, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>,
  hm: SS.PrimsMetaOk(ds, meta)
) -> SS.PrimsMetaOk(ds, SI.acc.meta(Cg.Cg.compile_def.sig(sr, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs))):
  match sr:
    case Cg.Cg.SigRes.ok{+ar, +qm}:
      +smeta = Cg.Cg.pack_meta(cid, ar, qm)
      +ctx : Cg.Cg.Ctx = Cg.Cg.Ctx{k, at, smeta, ar, qm, ids, refs, rc, meta, consts, cg}
      si.prims_meta.built(
        Cg.Cg.tres.out(Cg.Cg.tree(128n, ctx, Nil{}, Nil{}, Nil{}, 0n, Cg.Cg.r.first(ar), Cg.Cg.TTask.tree{v})),
        ds, k, ar, qm, cid, bud, seen, cg, meta, funcs, hm)
    case Cg.Cg.SigRes.bad{}:
      hm
    case Cg.Cg.SigRes.any{}:
      hm

def si.prims_meta.if(
  ok: Bool, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>,
  hm: SS.PrimsMetaOk(ds, meta)
) -> SS.PrimsMetaOk(ds, SI.acc.meta(Cg.Cg.compile_def.if(ok, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs))):
  match ok:
    case False{}:
      hm
    case True{}:
      si.prims_meta.sig(Cg.Cg.sig.go(v, 0n, 0n, 0), ds, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, hm)

def SI.prims_meta.step(
  +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32, +sz: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie, acc: Cg.Cg.LoopAcc,
  hm: SS.PrimsMetaOk(ds, SI.acc.meta(acc))
) -> SS.PrimsMetaOk(ds, SI.acc.meta(Cg.Cg.compile_def(k, v, at, sz, ids, refs, rc, consts, acc))):
  match acc:
    case Cg.Cg.LoopAcc{+cid, +bud, +seen, +cg, +meta, +funcs}:
      +is_dup = U32.is_ne(Mc.Img.trie.find(seen, k), 0)
      +seen1 = Mc.Img.trie.add(seen, k, 1)
      +is_prim = U32.is_ne(U32.and(Mc.Img.trie.find(meta, k), 255), 0)
      +ok_size = U32.is_le(sz, 640) && U32.is_lt(cid, 8000)
      si.prims_meta.if(Bool.not(is_dup) && Bool.not(is_prim) && ok_size && Cg.Cg.takes_term(v),
        ds, k, v, at, ids, refs, rc, consts, cid, bud, seen1, cg, meta, funcs, hm)

def SI.prims_meta.defs(
  dl: List<&2, Bk.Def>, el: List<&2, Mc.Img.Def>, +ds: List<&2, Bk.Def>,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie, +acc: Cg.Cg.LoopAcc,
  hm: SS.PrimsMetaOk(ds, SI.acc.meta(acc))
) -> SS.PrimsMetaOk(ds, SI.acc.meta(Cg.Cg.compile_defs(dl, el, ids, refs, rc, consts, acc))):
  match dl el:
    case Con{Bk.Def{+k, _, +v, _}, rds} Con{Mc.Img.Def{_, +at, +upto}, res}:
      +acc1 = Cg.Cg.compile_def(k, v, at, U32.sub(upto, at), ids, refs, rc, consts, acc)
      SI.prims_meta.defs(rds, res, ds, ids, refs, rc, consts, acc1,
        SI.prims_meta.step(ds, k, v, at, U32.sub(upto, at), ids, refs, rc, consts, acc, hm))
    case Nil{} _:
      hm
    case Con{_, _} Nil{}:
      hm

# Theorem 4: PrimsMetaOk for the final compiled meta trie of Cg.compile(ds)
def SI.prims_meta.ok(+ds: List<&2, Bk.Def>) -> SS.PrimsMetaOk(ds, SI.meta(ds)):
  %Equal.sym(Mc.Img.Trie, Hp.CgMeta(ds), Hp.CgMeta.acc(Hp.CgMeta.accum(ds)), Hp.CgMeta.eq(ds)) : SS.PrimsMetaOk(ds, _)
  SI.prims_meta.defs(ds, SI.es(ds), ds, SI.ids(ds), SI.refs(ds), SI.rc(ds), SI.consts(ds),
    Cg.Cg.LoopAcc{1, 524288, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, SI.prims(ds), Nil{}},
    (%Equal.sym(Mc.Img.Trie, Hp.CgMeta.prims(ds), Mc.Img.prims(ds, Hp.CgMeta.refs(ds)), Hp.CgMeta.prims.eq(ds)) :
      SS.PrimsMetaOk(ds, _); SI.prims_meta.init(ds, Hp.CgMeta.refs(ds))))

# =============================================================================
# Section 5: StripMeta (CgH <-> H), M.input bridge, and Memory / Live-cell bridge
# =============================================================================

# --- 5A. StripMeta: strip field 3 of T.ref() cells outside the table (283..307) ---

def SI.strip.snr(+m: Cr.Cir.Cells) -> SI.SameNonRef<m, SI.strip.cells(m)>:
  SI.SameNonRef.strip{{==}}

def si.strip.tbl_agree.go(n: Nat, +c: U32, +m: Cr.Cir.Cells,
  +hlo: N.Le(283n, U32.to_nat(c)),
  +hhi: N.Le(Nat.add(U32.to_nat(c), n), 308n),
  +hM: N.Le(Nat.add(U32.to_nat(c), n), U32.to_nat(67108864))) ->
  {I.ImgOK.agree.tbl(n, c, m, SI.strip.cells(m)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +a = U32.to_nat(c)
      +hhi1 = N.le_rw_l(Nat.add(a, 1n+p), 1n+Nat.add(a, p), 308n, N.add_succ_r(a, p), hhi)
      +ha307 = N.le_trans(a, Nat.add(a, p), 307n, N.le_add_r(a, p), hhi1)
      +hM1 = N.le_rw_l(Nat.add(a, 1n+p), 1n+Nat.add(a, p), U32.to_nat(67108864), N.add_succ_r(a, p), hM)
      +haM = N.le_trans(1n+a, 1n+Nat.add(a, p), U32.to_nat(67108864), N.le_add_r(a, p), hM1)
      +ei = IP.img.u32.inc_nat(c, 67108864, haM)
      +ia = U32.to_nat(U32.inc(c))
      +ec = si.restore_tbl.get_in(25n, Mc.I.table(), m, si.strip.raw(m), c, hlo, ha307, Unit{})
      +g1 = IP.img.u32.eq_of(Hp.Fd(1n, SI.strip.cells(m), c), Hp.Fd(1n, m, c),
        Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(SI.strip.cells(m), c), Cr.Cir.Cells.get(m, c), ec))
      +g2 = IP.img.u32.eq_of(Hp.Fd(2n, SI.strip.cells(m), c), Hp.Fd(2n, m, c),
        Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(2n, z), Cr.Cir.Cells.get(SI.strip.cells(m), c), Cr.Cir.Cells.get(m, c), ec))
      +g3 = IP.img.u32.eq_of(Hp.Fd(3n, SI.strip.cells(m), c), Hp.Fd(3n, m, c),
        Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(3n, z), Cr.Cir.Cells.get(SI.strip.cells(m), c), Cr.Cir.Cells.get(m, c), ec))
      +hlo2 : N.Le(283n, ia) = (%Equal.sym(Nat, ia, 1n+a, ei) : N.Le(283n, _); N.le_succ(283n, a, hlo))
      +hhi2 = N.le_rw_l(1n+Nat.add(a, p), Nat.add(ia, p), 308n,
        Equal.cong(Nat, Nat, z => Nat.add(z, p), 1n+a, ia, Equal.sym(Nat, ia, 1n+a, ei)), hhi1)
      +hM2 = N.le_rw_l(1n+Nat.add(a, p), Nat.add(ia, p), U32.to_nat(67108864),
        Equal.cong(Nat, Nat, z => Nat.add(z, p), 1n+a, ia, Equal.sym(Nat, ia, 1n+a, ei)), hM1)
      IP.img.bool.and4_i(U32.is_eq(Hp.Fd(1n, SI.strip.cells(m), c), Hp.Fd(1n, m, c)),
        U32.is_eq(Hp.Fd(2n, SI.strip.cells(m), c), Hp.Fd(2n, m, c)),
        U32.is_eq(Hp.Fd(3n, SI.strip.cells(m), c), Hp.Fd(3n, m, c)),
        I.ImgOK.agree.tbl(p, U32.inc(c), m, SI.strip.cells(m)),
        g1, g2, g3, si.strip.tbl_agree.go(p, U32.inc(c), m, hlo2, hhi2, hM2))

def si.strip.tbl_agree(+m: Cr.Cir.Cells) ->
  {I.ImgOK.agree.tbl(25n, Mc.I.table(), m, SI.strip.cells(m)) == True{} : Bool}:
  si.strip.tbl_agree.go(25n, Mc.I.table(), m, Unit{}, Unit{}, Unit{})

def si.img_ok.table.agree(cs: List<&2, Cr.Cir.Cell>, +m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +at: U32,
  +ha: {I.ImgOK.agree.tbl(List.length(&2, Cr.Cir.Cell, cs), at, m0, m1) == True{} : Bool},
  +ht: {Hp.ImgOK.table(cs, m0, at) == True{} : Bool}) ->
  {Hp.ImgOK.table(cs, m1, at) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{Cr.Cir.Cell{_, +a, +b, +c}, rest}:
      +a1 = IP.img.bool.and4_1(U32.is_eq(Hp.Fd(1n, m1, at), Hp.Fd(1n, m0, at)), U32.is_eq(Hp.Fd(2n, m1, at), Hp.Fd(2n, m0, at)),
        U32.is_eq(Hp.Fd(3n, m1, at), Hp.Fd(3n, m0, at)), I.ImgOK.agree.tbl(List.length(&2, Cr.Cir.Cell, rest), U32.inc(at), m0, m1), ha)
      +a2 = IP.img.bool.and4_2(U32.is_eq(Hp.Fd(1n, m1, at), Hp.Fd(1n, m0, at)), U32.is_eq(Hp.Fd(2n, m1, at), Hp.Fd(2n, m0, at)),
        U32.is_eq(Hp.Fd(3n, m1, at), Hp.Fd(3n, m0, at)), I.ImgOK.agree.tbl(List.length(&2, Cr.Cir.Cell, rest), U32.inc(at), m0, m1), ha)
      +a3 = IP.img.bool.and4_3(U32.is_eq(Hp.Fd(1n, m1, at), Hp.Fd(1n, m0, at)), U32.is_eq(Hp.Fd(2n, m1, at), Hp.Fd(2n, m0, at)),
        U32.is_eq(Hp.Fd(3n, m1, at), Hp.Fd(3n, m0, at)), I.ImgOK.agree.tbl(List.length(&2, Cr.Cir.Cell, rest), U32.inc(at), m0, m1), ha)
      +ar = IP.img.bool.and4_4(U32.is_eq(Hp.Fd(1n, m1, at), Hp.Fd(1n, m0, at)), U32.is_eq(Hp.Fd(2n, m1, at), Hp.Fd(2n, m0, at)),
        U32.is_eq(Hp.Fd(3n, m1, at), Hp.Fd(3n, m0, at)), I.ImgOK.agree.tbl(List.length(&2, Cr.Cir.Cell, rest), U32.inc(at), m0, m1), ha)
      +t1 = IP.img.bool.and4_1(U32.is_eq(Hp.Fd(1n, m0, at), a), U32.is_eq(Hp.Fd(2n, m0, at), b),
        U32.is_eq(Hp.Fd(3n, m0, at), c), Hp.ImgOK.table(rest, m0, U32.inc(at)), ht)
      +t2 = IP.img.bool.and4_2(U32.is_eq(Hp.Fd(1n, m0, at), a), U32.is_eq(Hp.Fd(2n, m0, at), b),
        U32.is_eq(Hp.Fd(3n, m0, at), c), Hp.ImgOK.table(rest, m0, U32.inc(at)), ht)
      +t3 = IP.img.bool.and4_3(U32.is_eq(Hp.Fd(1n, m0, at), a), U32.is_eq(Hp.Fd(2n, m0, at), b),
        U32.is_eq(Hp.Fd(3n, m0, at), c), Hp.ImgOK.table(rest, m0, U32.inc(at)), ht)
      +tr = IP.img.bool.and4_4(U32.is_eq(Hp.Fd(1n, m0, at), a), U32.is_eq(Hp.Fd(2n, m0, at), b),
        U32.is_eq(Hp.Fd(3n, m0, at), c), Hp.ImgOK.table(rest, m0, U32.inc(at)), ht)
      +g1 : {U32.is_eq(Hp.Fd(1n, m1, at), a) == True{} : Bool} =
        (%Equal.sym(U32, Hp.Fd(1n, m1, at), Hp.Fd(1n, m0, at), SB.U32.eq(Hp.Fd(1n, m1, at), Hp.Fd(1n, m0, at), a1)) : {U32.is_eq(_, a) == True{} : Bool}; t1)
      +g2 : {U32.is_eq(Hp.Fd(2n, m1, at), b) == True{} : Bool} =
        (%Equal.sym(U32, Hp.Fd(2n, m1, at), Hp.Fd(2n, m0, at), SB.U32.eq(Hp.Fd(2n, m1, at), Hp.Fd(2n, m0, at), a2)) : {U32.is_eq(_, b) == True{} : Bool}; t2)
      +g3 : {U32.is_eq(Hp.Fd(3n, m1, at), c) == True{} : Bool} =
        (%Equal.sym(U32, Hp.Fd(3n, m1, at), Hp.Fd(3n, m0, at), SB.U32.eq(Hp.Fd(3n, m1, at), Hp.Fd(3n, m0, at), a3)) : {U32.is_eq(_, c) == True{} : Bool}; t3)
      IP.img.bool.and4_i(U32.is_eq(Hp.Fd(1n, m1, at), a), U32.is_eq(Hp.Fd(2n, m1, at), b),
        U32.is_eq(Hp.Fd(3n, m1, at), c), Hp.ImgOK.table(rest, m1, U32.inc(at)),
        g1, g2, g3, si.img_ok.table.agree(rest, m0, m1, U32.inc(at), ar, tr))

# Lift SS.V.tm on m -> Hp.V.tm on SI.strip.cells(m) (for x = I.Cx.of(ds, k, first))
def si.vkeep_cg.inv(z: Bool, r: Maybe<&2, Bk.Term>, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {SS.V.keep(z, r, x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}, -G: Type,
  k: @+hz:{z == False{} : Bool} -> @+hr:{r == Some{t} : Maybe<&2, Bk.Term>} -> @+hc:{SS.V.chk(x, meta, m, c, d, t) == True{} : Bool} -> G) -> G:
  match z r:
    case False{} Some{+u}:
      K.bool.case(SS.V.chk(x, meta, m, c, d, u), G,
        +hc =>
          +es = {(%hc : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{u}, None{}) == Some{t} : Maybe<&2, Bk.Term>}; h) : {Some{u} == Some{t} : Maybe<&2, Bk.Term>}}
          +eu = si.some.inj(Bk.Term, u, t, es)
          k({==}, Equal.cong(Bk.Term, Maybe<&2, Bk.Term>, w => Some{w}, u, t, eu),
            (%eu : {SS.V.chk(x, meta, m, c, d, _) == True{} : Bool}; hc)),
        +hnc =>
          Empty.absurd(G, si.some.ne(Bk.Term, t,
            (%hnc : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{u}, None{}) == Some{t} : Maybe<&2, Bk.Term>}; h))))
    case True{} _:
      Empty.absurd(G, si.some.ne(Bk.Term, t, h))
    case False{} None{}:
      Empty.absurd(G, si.some.ne(Bk.Term, t, h))

def si.vkeep_vm.intro(+z: Bool, -r: Maybe<&2, Bk.Term>, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hz: {z == False{} : Bool}, +hr: {r == Some{t} : Maybe<&2, Bk.Term>}, +hc: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) ->
  {Hp.V.keep(z, r, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}:
  %Equal.sym(Bool, z, False{}, hz) : {Hp.V.keep(_, r, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
  %Equal.sym(Maybe<&2, Bk.Term>, r, Some{t}, hr) : {Hp.V.keep(False{}, _, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
  %Equal.sym(Bool, Hp.V.chk(x, m, c, d, t), True{}, hc) : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
  {==}

def si.vchk.to_vm(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: SI.SameNonRef<m0, m1>,
  +hlf: {Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m1, c)), Hp.Fd(2n, m1, c), Hp.Fd(3n, m1, c), d, t) == True{} : Bool},
  +hc0: {SS.V.chk(x, meta, m0, c, d, t) == True{} : Bool}
) -> {Hp.V.chk(x, m1, c, d, t) == True{} : Bool}:
  +p1 = Bool.not(Hp.Fl(m0, c, Mc.F.build()))
  +p2 = Hp.V.beq(Hp.Fl(m0, c, Mc.F.data()), El.Term.is_data(t))
  +p3 = Bool.not(Hp.Fl(m0, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})
  +p4 = Bool.not(U32.is_eq(Hp.Tg(m0, c), Mc.T.con())) || Hp.Fl(m0, c, Mc.F.value())
  +p5 = Hp.V.q.ok(Hp.Qn(m0, c), t)
  +p6 = SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m0, c)), Hp.Fd(2n, m0, c), Hp.Fd(3n, m0, c), d, t)
  +p7 = Hp.V.fv.ok(m0, c)
  +p8 = Hp.V.st.ok(m0, c)
  +c7 = K.bool.and_l(p1 && p2 && p3 && p4 && p5 && p6 && p7, p8, hc0)
  +h8 = K.bool.and_r(p1 && p2 && p3 && p4 && p5 && p6 && p7, p8, hc0)
  +c6 = K.bool.and_l(p1 && p2 && p3 && p4 && p5 && p6, p7, c7)
  +h7 = K.bool.and_r(p1 && p2 && p3 && p4 && p5 && p6, p7, c7)
  +c5 = K.bool.and_l(p1 && p2 && p3 && p4 && p5, p6, c6)
  +c4 = K.bool.and_l(p1 && p2 && p3 && p4, p5, c5)
  +h5 = K.bool.and_r(p1 && p2 && p3 && p4, p5, c5)
  +c3 = K.bool.and_l(p1 && p2 && p3, p4, c4)
  +h4 = K.bool.and_r(p1 && p2 && p3, p4, c4)
  +c2 = K.bool.and_l(p1 && p2, p3, c3)
  +h3 = K.bool.and_r(p1 && p2, p3, c3)
  +h1 = K.bool.and_l(p1, p2, c2)
  +h2 = K.bool.and_r(p1, p2, c2)
  +g1 : {Bool.not(Hp.Fl(m1, c, Mc.F.build())) == True{} : Bool} =
    (%Equal.sym(Bool, Hp.Fl(m1, c, Mc.F.build()), Hp.Fl(m0, c, Mc.F.build()), si.snr.fl(m0, m1, c, Mc.F.build(), h)) : {Bool.not(_) == True{} : Bool}; h1)
  +g2 : {Hp.V.beq(Hp.Fl(m1, c, Mc.F.data()), El.Term.is_data(t)) == True{} : Bool} =
    (%Equal.sym(Bool, Hp.Fl(m1, c, Mc.F.data()), Hp.Fl(m0, c, Mc.F.data()), si.snr.fl(m0, m1, c, Mc.F.data(), h)) : {Hp.V.beq(_, El.Term.is_data(t)) == True{} : Bool}; h2)
  +g3 : {Bool.not(Hp.Fl(m1, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{}) == True{} : Bool} =
    (%Equal.sym(Bool, Hp.Fl(m1, c, Mc.F.value()), Hp.Fl(m0, c, Mc.F.value()), si.snr.fl(m0, m1, c, Mc.F.value(), h)) : {Bool.not(_) || El.Eval.vals(Hp.Cx.ds(x), t, False{}) == True{} : Bool}; h3)
  +g4 : {Bool.not(U32.is_eq(Hp.Tg(m1, c), Mc.T.con())) || Hp.Fl(m1, c, Mc.F.value()) == True{} : Bool} =
    (%Equal.sym(U32, Hp.Tg(m1, c), Hp.Tg(m0, c), si.snr.tg(m0, m1, c, h)) : {Bool.not(U32.is_eq(_, Mc.T.con())) || Hp.Fl(m1, c, Mc.F.value()) == True{} : Bool}
     %Equal.sym(Bool, Hp.Fl(m1, c, Mc.F.value()), Hp.Fl(m0, c, Mc.F.value()), si.snr.fl(m0, m1, c, Mc.F.value(), h)) : {Bool.not(U32.is_eq(Hp.Tg(m0, c), Mc.T.con())) || _ == True{} : Bool}; h4)
  +g5 : {Hp.V.q.ok(Hp.Qn(m1, c), t) == True{} : Bool} =
    (%Equal.sym(U32, Hp.Qn(m1, c), Hp.Qn(m0, c), si.snr.qn(m0, m1, c, h)) : {Hp.V.q.ok(_, t) == True{} : Bool}; h5)
  +g7 : {Hp.V.fv.ok(m1, c) == True{} : Bool} =
    (%Equal.sym(Bool, Hp.V.fv.ok(m1, c), Hp.V.fv.ok(m0, c), si.snr.fv_ok(m0, m1, c, h)) : {_ == True{} : Bool}; h7)
  +g8 : {Hp.V.st.ok(m1, c) == True{} : Bool} =
    (%Equal.sym(Bool, Hp.V.st.ok(m1, c), Hp.V.st.ok(m0, c), si.snr.st_ok(m0, m1, c, h)) : {_ == True{} : Bool}; h8)
  +q12 = K.bool.and_i(Bool.not(Hp.Fl(m1, c, Mc.F.build())), Hp.V.beq(Hp.Fl(m1, c, Mc.F.data()), El.Term.is_data(t)), g1, g2)
  +q123 = K.bool.and_i(Bool.not(Hp.Fl(m1, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m1, c, Mc.F.data()), El.Term.is_data(t)),
    Bool.not(Hp.Fl(m1, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{}), q12, g3)
  +q1234 = K.bool.and_i(Bool.not(Hp.Fl(m1, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m1, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m1, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})),
    Bool.not(U32.is_eq(Hp.Tg(m1, c), Mc.T.con())) || Hp.Fl(m1, c, Mc.F.value()), q123, g4)
  +q12345 = K.bool.and_i(Bool.not(Hp.Fl(m1, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m1, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m1, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m1, c), Mc.T.con())) || Hp.Fl(m1, c, Mc.F.value())),
    Hp.V.q.ok(Hp.Qn(m1, c), t), q1234, g5)
  +q123456 = K.bool.and_i(Bool.not(Hp.Fl(m1, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m1, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m1, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m1, c), Mc.T.con())) || Hp.Fl(m1, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m1, c), t),
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m1, c)), Hp.Fd(2n, m1, c), Hp.Fd(3n, m1, c), d, t), q12345, hlf)
  +q1234567 = K.bool.and_i(Bool.not(Hp.Fl(m1, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m1, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m1, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m1, c), Mc.T.con())) || Hp.Fl(m1, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m1, c), t) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m1, c)), Hp.Fd(2n, m1, c), Hp.Fd(3n, m1, c), d, t),
    Hp.V.fv.ok(m1, c), q123456, g7)
  K.bool.and_i(Bool.not(Hp.Fl(m1, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m1, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m1, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m1, c), Mc.T.con())) || Hp.Fl(m1, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m1, c), t) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m1, c)), Hp.Fd(2n, m1, c), Hp.Fd(3n, m1, c), d, t) && Hp.V.fv.ok(m1, c),
    Hp.V.st.ok(m1, c), q1234567, g8)

def si.vchk_cg.leaf_of(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hc: {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool}) ->
  {SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t) == True{} : Bool}:
  +p1 = Bool.not(Hp.Fl(m, c, Mc.F.build()))
  +p2 = Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t))
  +p3 = Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})
  +p4 = Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())
  +p5 = Hp.V.q.ok(Hp.Qn(m, c), t)
  +p6 = SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t)
  +p7 = Hp.V.fv.ok(m, c)
  +p8 = Hp.V.st.ok(m, c)
  +c7 = K.bool.and_l(p1 && p2 && p3 && p4 && p5 && p6 && p7, p8, hc)
  +c6 = K.bool.and_l(p1 && p2 && p3 && p4 && p5 && p6, p7, c7)
  K.bool.and_r(p1 && p2 && p3 && p4 && p5, p6, c6)

def si.vleaf.to_vm_nonref(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +c: U32, +d: Nat, t: Bk.Term,
  +h: SI.SameNonRef<m0, m1>,
  hnr: @+k:List<&2, Word(8n)> -> {t == Bk.Term.Ref{k} : Bk.Term} -> Empty,
  +hl0: {SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m0, c)), Hp.Fd(2n, m0, c), Hp.Fd(3n, m0, c), d, t) == True{} : Bool}
) -> {Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m1, c)), Hp.Fd(2n, m1, c), Hp.Fd(3n, m1, c), d, t) == True{} : Bool}:
  match t:
    case Bk.Term.Var{+i}:
      %Equal.sym(U32, Hp.Fv(m1, c), Hp.Fv(m0, c), si.snr.fv(m0, m1, c, h)) :
        {Bool.pick(Bool, U32.is_zero(_), Nat.is_eq(i, d), Nat.is_eq(i, U32.to_nat(Hp.Fd(2n, m1, c)))) == True{} : Bool}
      %Equal.sym(U32, Hp.Fd(2n, m1, c), Hp.Fd(2n, m0, c), si.snr.f2(m0, m1, c, h)) :
        {Bool.pick(Bool, U32.is_zero(Hp.Fv(m0, c)), Nat.is_eq(i, d), Nat.is_eq(i, U32.to_nat(_))) == True{} : Bool}
      hl0
    case Bk.Term.Ref{+k}:
      Empty.absurd({Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m1, c)), Hp.Fd(2n, m1, c), Hp.Fd(3n, m1, c), d, Bk.Term.Ref{k}) == True{} : Bool},
        hnr(k, {==}))
    case Bk.Term.Lab{+k}:
      %Equal.sym(U32, Hp.Fd(2n, m1, c), Hp.Fd(2n, m0, c), si.snr.f2(m0, m1, c, h)) :
        {U32.is_eq(_, Mc.Img.id(Hp.Cx.ks(x), k, 0)) == True{} : Bool}
      hl0
    case Bk.Term.Mat{+k, _, _}:
      %Equal.sym(U32, Hp.Fd(2n, m1, c), Hp.Fd(2n, m0, c), si.snr.f2(m0, m1, c, h)) :
        {U32.is_eq(_, Mc.Img.id(Hp.Cx.ks(x), k, 0)) == True{} : Bool}
      hl0
    case Bk.Term.Ann{_, _}: {==}
    case Bk.Term.Let{_, _, _}: {==}
    case Bk.Term.Typ{_}: {==}
    case Bk.Term.Min{_, _}: {==}
    case Bk.Term.All{_, _, _}: {==}
    case Bk.Term.Lam{_, _}: {==}
    case Bk.Term.App{_, _, _}: {==}
    case Bk.Term.Sig{_, _, _}: {==}
    case Bk.Term.Tup{_, _, _}: {==}
    case Bk.Term.Prj{_}: {==}
    case Bk.Term.Enu{_}: {==}
    case Bk.Term.Efq{}: {==}
    case Bk.Term.Eql{_, _, _}: {==}
    case Bk.Term.Rfl{}: {==}
    case Bk.Term.Rwt{_, _, _}: {==}

# Tiny helpers for si.build.ref_absurd (not Ref)
def si.not_ref_term(+u: Bk.Term, +k: List<&2, Word(8n)>,
  +he: {u == Bk.Term.Ref{k} : Bk.Term}, +h: {si.is_ref(u) == False{} : Bool}) -> Empty:
  K.bool.tf(Empty, (%he : {si.is_ref(_) == False{} : Bool}; h))

def si.vmk1.inv(-f: Bk.Term -> Bk.Term, r: Maybe<&2, Bk.Term>, +t: Bk.Term,
  +h: {Hp.V.mk1(f, r) == Some{t} : Maybe<&2, Bk.Term>}, k: @+a:Bk.Term -> {f(a) == t : Bk.Term} -> Empty) -> Empty:
  match r:
    case None{}: si.some.ne(Bk.Term, t, h)
    case Some{+a}: k(a, si.some.inj(Bk.Term, f(a), t, h))

def si.vmk2.inv(-f: Bk.Term -> Bk.Term -> Bk.Term, r1: Maybe<&2, Bk.Term>, r2: Maybe<&2, Bk.Term>, +t: Bk.Term,
  +h: {Hp.V.mk2(f, r1, r2) == Some{t} : Maybe<&2, Bk.Term>}, k: @+a:Bk.Term -> @+b:Bk.Term -> {f(a, b) == t : Bk.Term} -> Empty) -> Empty:
  match r1 r2:
    case Some{+a} Some{+b}: k(a, b, si.some.inj(Bk.Term, f(a, b), t, h))
    case None{} _: si.some.ne(Bk.Term, t, h)
    case Some{_} None{}: si.some.ne(Bk.Term, t, h)

def si.venu.not_ref(ins: Bool, r: Maybe<&2, Bk.Term>, +k: List<&2, Word(8n)>,
  +h: {Hp.V.enu(ins, r) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>}) -> Empty:
  match ins r:
    case True{} Some{Bk.Term.Enu{+ks}}:
      si.not_ref_term(Bk.Term.Enu{ks}, k, si.some.inj(Bk.Term, Bk.Term.Enu{ks}, Bk.Term.Ref{k}, h), {==})
    case True{} Some{Bk.Term.Var{_}}: si.some.ne(Bk.Term, Bk.Term.Ref{k}, h)
    case True{} Some{Bk.Term.Ref{_}}: si.some.ne(Bk.Term, Bk.Term.Ref{k}, h)
    case True{} Some{Bk.Term.Ann{_, _}}: si.some.ne(Bk.Term, Bk.Term.Ref{k}, h)
    case True{} Some{Bk.Term.Let{_, _, _}}: si.some.ne(Bk.Term, Bk.Term.Ref{k}, h)
    case True{} Some{Bk.Term.Typ{_}}: si.some.ne(Bk.Term, Bk.Term.Ref{k}, h)
    case True{} Some{Bk.Term.Min{_, _}}: si.some.ne(Bk.Term, Bk.Term.Ref{k}, h)
    case True{} Some{Bk.Term.All{_, _, _}}: si.some.ne(Bk.Term, Bk.Term.Ref{k}, h)
    case True{} Some{Bk.Term.Lam{_, _}}: si.some.ne(Bk.Term, Bk.Term.Ref{k}, h)
    case True{} Some{Bk.Term.App{_, _, _}}: si.some.ne(Bk.Term, Bk.Term.Ref{k}, h)
    case True{} Some{Bk.Term.Sig{_, _, _}}: si.some.ne(Bk.Term, Bk.Term.Ref{k}, h)
    case True{} Some{Bk.Term.Tup{_, _, _}}: si.some.ne(Bk.Term, Bk.Term.Ref{k}, h)
    case True{} Some{Bk.Term.Prj{_}}: si.some.ne(Bk.Term, Bk.Term.Ref{k}, h)
    case True{} Some{Bk.Term.Lab{_}}: si.some.ne(Bk.Term, Bk.Term.Ref{k}, h)
    case True{} Some{Bk.Term.Mat{_, _, _}}: si.some.ne(Bk.Term, Bk.Term.Ref{k}, h)
    case True{} Some{Bk.Term.Efq{}}: si.some.ne(Bk.Term, Bk.Term.Ref{k}, h)
    case True{} Some{Bk.Term.Eql{_, _, _}}: si.some.ne(Bk.Term, Bk.Term.Ref{k}, h)
    case True{} Some{Bk.Term.Rfl{}}: si.some.ne(Bk.Term, Bk.Term.Ref{k}, h)
    case True{} Some{Bk.Term.Rwt{_, _, _}}: si.some.ne(Bk.Term, Bk.Term.Ref{k}, h)
    case True{} None{}: si.some.ne(Bk.Term, Bk.Term.Ref{k}, h)
    case False{} _: si.some.ne(Bk.Term, Bk.Term.Ref{k}, h)

def si.vlab.not_ref(nm: Maybe<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>,
  +h: {Hp.V.lab(nm) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>}) -> Empty:
  match nm:
    case None{}: si.some.ne(Bk.Term, Bk.Term.Ref{k}, h)
    case Some{+n}:
      si.not_ref_term(Bk.Term.Lab{n}, k, si.some.inj(Bk.Term, Bk.Term.Lab{n}, Bk.Term.Ref{k}, h), {==})

def si.vword.not_ref(n: Nat, +v: U32, +k: List<&2, Word(8n)>, +e: {Hp.V.word(n, v) == Bk.Term.Ref{k} : Bk.Term}) -> Empty:
  match n:
    case 0n:
      si.not_ref_term(Hp.V.word(0n, v), k, e, {==})
    case 1n+p:
      si.not_ref_term(Hp.V.word(1n+p, v), k, e, {==})

def si.vnat.not_ref(n: Nat, +k: List<&2, Word(8n)>, +e: {Hp.V.nat(n) == Bk.Term.Ref{k} : Bk.Term}) -> Empty:
  match n:
    case 0n:
      si.not_ref_term(Hp.V.nat(0n), k, e, {==})
    case 1n+p:
      si.not_ref_term(Hp.V.nat(1n+p), k, e, {==})

def si.vaux_mat.not_ref(+m: Cr.Cir.Cells, +p: U32, +tg: U32, r1: Maybe<&2, Bk.Term>, r2: Maybe<&2, Bk.Term>,
  nm: Maybe<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>,
  +h: {Hp.V.aux(m, p, tg, r1, r2, a => b => Hp.V.mat(nm, Some{a}, Some{b})) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>}) -> Empty:
  match r1 r2 nm:
    case Some{+a} Some{+b} Some{+n}:
      K.bool.case(Hp.V.aux.chk(m, p, tg), Empty,
        +hc =>
          +e1 = si.some.inj(Bk.Term, Bk.Term.Mat{n, a, b}, Bk.Term.Ref{k},
            (%hc : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{Bk.Term.Mat{n, a, b}}, None{}) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>}; h))
          si.not_ref_term(Bk.Term.Mat{n, a, b}, k, e1, {==}),
        +hnc => si.some.ne(Bk.Term, Bk.Term.Ref{k}, (%hnc : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{Bk.Term.Mat{n, a, b}}, None{}) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>}; h)))
    case Some{_} Some{_} None{}:
      K.bool.case(Hp.V.aux.chk(m, p, tg), Empty,
        +hc => si.some.ne(Bk.Term, Bk.Term.Ref{k}, (%hc : {Bool.pick(Maybe<&2, Bk.Term>, _, None{}, None{}) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>}; h)),
        +hnc => si.some.ne(Bk.Term, Bk.Term.Ref{k}, (%hnc : {Bool.pick(Maybe<&2, Bk.Term>, _, None{}, None{}) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>}; h)))
    case None{} _ _: si.some.ne(Bk.Term, Bk.Term.Ref{k}, h)
    case Some{_} None{} _: si.some.ne(Bk.Term, Bk.Term.Ref{k}, h)

def si.vaux_k2.not_ref(+m: Cr.Cir.Cells, +p: U32, +tg: U32, r1: Maybe<&2, Bk.Term>, r2: Maybe<&2, Bk.Term>,
  -f: Bk.Term -> Bk.Term -> Bk.Term, +k: List<&2, Word(8n)>,
  hf: @+a:Bk.Term -> @+b:Bk.Term -> {f(a, b) == Bk.Term.Ref{k} : Bk.Term} -> Empty,
  +h: {Hp.V.aux(m, p, tg, r1, r2, a => b => Some{f(a, b)}) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>}) -> Empty:
  match r1 r2:
    case Some{+a} Some{+b}:
      K.bool.case(Hp.V.aux.chk(m, p, tg), Empty,
        +hc => hf(a, b, si.some.inj(Bk.Term, f(a, b), Bk.Term.Ref{k},
          (%hc : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{f(a, b)}, None{}) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>}; h))),
        +hnc => si.some.ne(Bk.Term, Bk.Term.Ref{k}, (%hnc : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{f(a, b)}, None{}) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>}; h)))
    case None{} _: si.some.ne(Bk.Term, Bk.Term.Ref{k}, h)
    case Some{_} None{}: si.some.ne(Bk.Term, Bk.Term.Ref{k}, h)

def si.vbind_not_ref(r: Maybe<&2, Bk.Term>, -fn: Bk.Term -> Maybe<&2, Bk.Term>, +k: List<&2, Word(8n)>,
  hfn: @+a:Bk.Term -> {fn(a) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>} -> Empty,
  +h: {Hp.V.bind(r, fn) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>}) -> Empty:
  match r:
    case None{}: si.some.ne(Bk.Term, Bk.Term.Ref{k}, h)
    case Some{+a}: hfn(a, h)

# If V.build(tag, ...) == Some{Ref{k}}, then tag == 1n (no other tag produces Bk.Term.Ref)
def si.build.ref_absurd(tag: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +q: Bk.Quan,
  r2: Nat -> Maybe<&2, Bk.Term>, r3: Nat -> Maybe<&2, Bk.Term>,
  -r3p: U32 -> Nat -> Nat -> (Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>,
  +k: List<&2, Word(8n)>, +hne1: {Nat.is_eq(tag, 1n) == False{} : Bool},
  hm14: @+nm:Maybe<&2, List<&2, Word(8n)>> ->
    {r3p(Mc.T.pair(), d, d, a => b => Hp.V.mat(nm, Some{a}, Some{b})) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>} -> Empty,
  hm16: @+a:Bk.Term ->
    {r3p(Mc.T.pair(), d, d, b => T => Some{Bk.Term.Eql{a, b, T}}) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>} -> Empty,
  hm18: @+a:Bk.Term ->
    {r3p(Mc.T.rwt_pf(), 2n+d, d, P => f => Some{Bk.Term.Rwt{a, P, f}}) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>} -> Empty,
  +hb: {Hp.V.build(tag, x, m, c, d, q, r2, r3, r3p) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>}) -> Empty:
  match tag:
    case 0n:
      si.not_ref_term(Bk.Term.Var{Bool.pick(Nat, U32.is_zero(Hp.Fv(m, c)), d, U32.to_nat(Hp.Fd(2n, m, c)))}, k,
        si.some.inj(Bk.Term, Bk.Term.Var{Bool.pick(Nat, U32.is_zero(Hp.Fv(m, c)), d, U32.to_nat(Hp.Fd(2n, m, c)))}, Bk.Term.Ref{k}, hb), {==})
    case 1n:
      K.bool.tf(Empty, hne1)
    case 2n:
      si.vmk2.inv(a => b => Bk.Term.Ann{a, b}, r2(d), r3(d), Bk.Term.Ref{k}, hb, +a => +b => +e => si.not_ref_term(Bk.Term.Ann{a, b}, k, e, {==}))
    case 3n:
      si.vmk2.inv(a => b => Bk.Term.Let{q, a, b}, r2(d), r3(1n+d), Bk.Term.Ref{k}, hb, +a => +b => +e => si.not_ref_term(Bk.Term.Let{q, a, b}, k, e, {==}))
    case 4n:
      si.vmk1.inv(a => Bk.Term.Typ{a}, r2(d), Bk.Term.Ref{k}, hb, +a => +e => si.not_ref_term(Bk.Term.Typ{a}, k, e, {==}))
    case 5n:
      si.vmk2.inv(a => b => Bk.Term.Min{a, b}, r2(d), r3(d), Bk.Term.Ref{k}, hb, +a => +b => +e => si.not_ref_term(Bk.Term.Min{a, b}, k, e, {==}))
    case 6n:
      si.vmk2.inv(a => b => Bk.Term.All{q, a, b}, r2(d), r3(1n+d), Bk.Term.Ref{k}, hb, +a => +b => +e => si.not_ref_term(Bk.Term.All{q, a, b}, k, e, {==}))
    case 7n:
      si.vmk1.inv(a => Bk.Term.Lam{q, a}, r2(1n+d), Bk.Term.Ref{k}, hb, +a => +e => si.not_ref_term(Bk.Term.Lam{q, a}, k, e, {==}))
    case 8n:
      si.vmk2.inv(a => b => Bk.Term.App{q, a, b}, r2(d), r3(d), Bk.Term.Ref{k}, hb, +a => +b => +e => si.not_ref_term(Bk.Term.App{q, a, b}, k, e, {==}))
    case 9n:
      si.vmk2.inv(a => b => Bk.Term.Sig{q, a, b}, r2(d), r3(1n+d), Bk.Term.Ref{k}, hb, +a => +b => +e => si.not_ref_term(Bk.Term.Sig{q, a, b}, k, e, {==}))
    case 10n:
      si.vmk2.inv(a => b => Bk.Term.Tup{q, a, b}, r2(d), r3(d), Bk.Term.Ref{k}, hb, +a => +b => +e => si.not_ref_term(Bk.Term.Tup{q, a, b}, k, e, {==}))
    case 11n:
      si.vmk1.inv(a => Bk.Term.Prj{a}, r2(d), Bk.Term.Ref{k}, hb, +a => +e => si.not_ref_term(Bk.Term.Prj{a}, k, e, {==}))
    case 12n:
      si.venu.not_ref(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c), k, hb)
    case 13n:
      si.vlab.not_ref(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), k, hb)
    case 14n:
      hm14(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), hb)
    case 15n:
      si.not_ref_term(Bk.Term.Efq{}, k, si.some.inj(Bk.Term, Bk.Term.Efq{}, Bk.Term.Ref{k}, hb), {==})
    case 16n:
      si.vbind_not_ref(r2(d), a => r3p(Mc.T.pair(), d, d, b => T => Some{Bk.Term.Eql{a, b, T}}), k, hm16, hb)
    case 17n:
      si.not_ref_term(Bk.Term.Rfl{}, k, si.some.inj(Bk.Term, Bk.Term.Rfl{}, Bk.Term.Ref{k}, hb), {==})
    case 18n:
      si.vbind_not_ref(r2(d), a => r3p(Mc.T.rwt_pf(), 2n+d, d, P => f => Some{Bk.Term.Rwt{a, P, f}}), k, hm18, hb)
    case 19n:
      K.bool.case(Hp.V.word.ok(Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)), Empty,
        +hw => si.vword.not_ref(U32.to_nat(Hp.Fd(2n, m, c)), Hp.Fd(3n, m, c), k,
          si.some.inj(Bk.Term, Hp.V.word(U32.to_nat(Hp.Fd(2n, m, c)), Hp.Fd(3n, m, c)), Bk.Term.Ref{k}, (%hw : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{Hp.V.word(U32.to_nat(Hp.Fd(2n, m, c)), Hp.Fd(3n, m, c))}, None{}) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>}; hb))),
        +hnw => si.some.ne(Bk.Term, Bk.Term.Ref{k}, (%hnw : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{Hp.V.word(U32.to_nat(Hp.Fd(2n, m, c)), Hp.Fd(3n, m, c))}, None{}) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>}; hb)))
    case 20n:
      si.not_ref_term(Hp.V.u32(Hp.Fd(2n, m, c)), k, si.some.inj(Bk.Term, Hp.V.u32(Hp.Fd(2n, m, c)), Bk.Term.Ref{k}, hb), {==})
    case 21n:
      si.vnat.not_ref(U32.to_nat(Hp.Fd(2n, m, c)), k, si.some.inj(Bk.Term, Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c))), Bk.Term.Ref{k}, hb))
    case 22n:
      si.vmk2.inv(h => tl => Hp.V.con(h, tl), r2(d), r3(d), Bk.Term.Ref{k}, hb, +h => +tl => +e => si.not_ref_term(Hp.V.con(h, tl), k, e, {==}))
    case 23n+_:
      si.some.ne(Bk.Term, Bk.Term.Ref{k}, hb)

def si.build.ref_absurd_none(+tag: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +q: Bk.Quan,
  +k: List<&2, Word(8n)>, +hne1: {Nat.is_eq(tag, 1n) == False{} : Bool},
  +hb: {Hp.V.build(tag, x, m, c, d, q, e => None{}, e => None{}, tg => d1 => d2 => fn => None{}) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>}) -> Empty:
  si.build.ref_absurd(tag, x, m, c, d, q, e => None{}, e => None{}, tg => d1 => d2 => fn => None{}, k, hne1,
    +_ => h => si.some.ne(Bk.Term, Bk.Term.Ref{k}, h),
    +_ => h => si.some.ne(Bk.Term, Bk.Term.Ref{k}, h),
    +_ => h => si.some.ne(Bk.Term, Bk.Term.Ref{k}, h),
    hb)

def si.build.ref_absurd_full(+tag: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +p: U32, +c: U32, +d: Nat, +q: Bk.Quan,
  +f2: Nat, +meta: Mc.Img.Trie, +k: List<&2, Word(8n)>, +hne1: {Nat.is_eq(tag, 1n) == False{} : Bool},
  +hb: {Hp.V.build(tag, x, m, c, d, q,
    e => SS.V.tm(1n+f2, x, meta, m, Hp.Fd(2n, m, c), e),
    e => SS.V.tm(1n+f2, x, meta, m, p, e),
    tg => d1 => d2 => fn => Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1), SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), fn)) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>}) -> Empty:
  si.build.ref_absurd(tag, x, m, c, d, q,
    e => SS.V.tm(1n+f2, x, meta, m, Hp.Fd(2n, m, c), e),
    e => SS.V.tm(1n+f2, x, meta, m, p, e),
    tg => d1 => d2 => fn => Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1), SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), fn),
    k, hne1,
    +nm => h => si.vaux_mat.not_ref(m, p, Mc.T.pair(), SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d), SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d), nm, k, h),
    +a => h => si.vaux_k2.not_ref(m, p, Mc.T.pair(), SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d), SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d),
      b => T => Bk.Term.Eql{a, b, T}, k, +b => +T => +e => si.not_ref_term(Bk.Term.Eql{a, b, T}, k, e, {==}), h),
    +a => h => si.vaux_k2.not_ref(m, p, Mc.T.rwt_pf(), SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), 2n+d), SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d),
      P => f => Bk.Term.Rwt{a, P, f}, k, +P => +f => +e => si.not_ref_term(Bk.Term.Rwt{a, P, f}, k, e, {==}), h),
    hb)

def si.vtm.to_vm.step(
  +ds: List<&2, Bk.Def>, +k: U32, +first: U32, +meta: Mc.Img.Trie, +m0: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  r20: Nat -> Maybe<&2, Bk.Term>, r30: Nat -> Maybe<&2, Bk.Term>,
  r3p0: U32 -> Nat -> Nat -> (Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>,
  r21: Nat -> Maybe<&2, Bk.Term>, r31: Nat -> Maybe<&2, Bk.Term>,
  r3p1: U32 -> Nat -> Nat -> (Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>,
  +built: Maybe<&2, Bk.Term>, +eb: {Hp.V.build(U32.to_nat(Hp.Tg(m0, c)), I.Cx.of(ds, k, first), m0, c, d, Hp.V.quan(Hp.Qn(m0, c)), r20, r30, r3p0) == built : Maybe<&2, Bk.Term>},
  +hk0: {SS.V.keep(U32.is_zero(c), built, I.Cx.of(ds, k, first), meta, m0, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  l2: @+e:Nat -> @+u:Bk.Term -> {r20(e) == Some{u} : Maybe<&2, Bk.Term>} -> {r21(e) == Some{u} : Maybe<&2, Bk.Term>},
  l3: @+hnt0:{U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()) == False{} : Bool} ->
    @+e:Nat -> @+u:Bk.Term -> {r30(e) == Some{u} : Maybe<&2, Bk.Term>} -> {r31(e) == Some{u} : Maybe<&2, Bk.Term>},
  l3p: @+hnt0:{U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()) == False{} : Bool} ->
    @+tg:U32 -> @+htg:{U32.is_eq(tg, Mc.T.ref()) == False{} : Bool} ->
    @+d1:Nat -> @+d2:Nat -> @-fn:(Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> @+u:Bk.Term ->
    {r3p0(tg, d1, d2, fn) == Some{u} : Maybe<&2, Bk.Term>} -> {r3p1(tg, d1, d2, fn) == Some{u} : Maybe<&2, Bk.Term>},
  hb_nr: @+hne1:{Nat.is_eq(U32.to_nat(Hp.Tg(m0, c)), 1n) == False{} : Bool} ->
    @+nm:List<&2, Word(8n)> -> {t == Bk.Term.Ref{nm} : Bk.Term} -> Empty
) -> {Hp.V.keep(U32.is_zero(c), Hp.V.build(U32.to_nat(Hp.Tg(SI.strip.cells(m0), c)), I.Cx.of(ds, k, first), SI.strip.cells(m0), c, d, Hp.V.quan(Hp.Qn(SI.strip.cells(m0), c)), r21, r31, r3p1), I.Cx.of(ds, k, first), SI.strip.cells(m0), c, d) == Some{t} : Maybe<&2, Bk.Term>}:
  +x = I.Cx.of(ds, k, first)
  +m1 = SI.strip.cells(m0)
  +hsnr = SI.strip.snr(m0)
  +etg = si.snr.tg(m0, m1, c, hsnr)
  +eqn = si.snr.qn(m0, m1, c, hsnr)
  %Equal.sym(U32, Hp.Tg(m1, c), Hp.Tg(m0, c), etg) :
    {Hp.V.keep(U32.is_zero(c), Hp.V.build(U32.to_nat(_), x, m1, c, d, Hp.V.quan(Hp.Qn(m1, c)), r21, r31, r3p1), x, m1, c, d) == Some{t} : Maybe<&2, Bk.Term>}
  %Equal.sym(U32, Hp.Qn(m1, c), Hp.Qn(m0, c), eqn) :
    {Hp.V.keep(U32.is_zero(c), Hp.V.build(U32.to_nat(Hp.Tg(m0, c)), x, m1, c, d, Hp.V.quan(_), r21, r31, r3p1), x, m1, c, d) == Some{t} : Maybe<&2, Bk.Term>}
  si.vkeep_cg.inv(U32.is_zero(c), built,
    x, meta, m0, c, d, t, hk0,
    {Hp.V.keep(U32.is_zero(c), Hp.V.build(U32.to_nat(Hp.Tg(m0, c)), x, m1, c, d, Hp.V.quan(Hp.Qn(m0, c)), r21, r31, r3p1), x, m1, c, d) == Some{t} : Maybe<&2, Bk.Term>},
    +hz => +hbuilt => +hc0 =>
      +hb0 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.build(U32.to_nat(Hp.Tg(m0, c)), x, m0, c, d, Hp.V.quan(Hp.Qn(m0, c)), r20, r30, r3p0), built, Some{t}, eb, hbuilt)
      K.bool.case(Nat.is_eq(U32.to_nat(Hp.Tg(m0, c)), 1n),
        {Hp.V.keep(U32.is_zero(c), Hp.V.build(U32.to_nat(Hp.Tg(m0, c)), x, m1, c, d, Hp.V.quan(Hp.Qn(m0, c)), r21, r31, r3p1), x, m1, c, d) == Some{t} : Maybe<&2, Bk.Term>},
        +heq1 =>
          +e1n = si.nat.eq1(U32.to_nat(Hp.Tg(m0, c)), heq1)
          +ht1 = si.tg_eq1(Hp.Tg(m0, c), e1n)
          +hb0_1 : {Hp.V.ref(U32.is_le(c, k), Hp.V.img.at(I.Cx.terms(ds), c)) == Some{t} : Maybe<&2, Bk.Term>} =
            (%e1n : {Hp.V.build(_, x, m0, c, d, Hp.V.quan(Hp.Qn(m0, c)), r20, r30, r3p0) == Some{t} : Maybe<&2, Bk.Term>}; hb0)
          si.vref.inv(U32.is_le(c, k), Hp.V.img.at(I.Cx.terms(ds), c), t, hb0_1,
            {Hp.V.keep(U32.is_zero(c), Hp.V.build(U32.to_nat(Hp.Tg(m0, c)), x, m1, c, d, Hp.V.quan(Hp.Qn(m0, c)), r21, r31, r3p1), x, m1, c, d) == Some{t} : Maybe<&2, Bk.Term>},
            +_ => +nm => +hat => +et =>
              +hl0 = si.vchk_cg.leaf_of(x, meta, m0, c, d, t, hc0)
              +hl0_r : {U32.is_eq(Hp.Fd(2n, m0, c), Mc.Img.ref(Mc.Img.defs(ds, Mc.I.book()), nm)) && SS.V.ref.meta(meta, Hp.Fd(3n, m0, c), nm) == True{} : Bool} =
                (%et : {SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m0, c)), Hp.Fd(2n, m0, c), Hp.Fd(3n, m0, c), d, _) == True{} : Bool}; hl0)
              +hrf0 = K.bool.and_l(U32.is_eq(Hp.Fd(2n, m0, c), Mc.Img.ref(Mc.Img.defs(ds, Mc.I.book()), nm)),
                SS.V.ref.meta(meta, Hp.Fd(3n, m0, c), nm), hl0_r)
              +hrf1 : {U32.is_eq(Hp.Fd(2n, m1, c), Mc.Img.ref(Mc.Img.defs(ds, Mc.I.book()), nm)) == True{} : Bool} =
                (%Equal.sym(U32, Hp.Fd(2n, m1, c), Hp.Fd(2n, m0, c), si.snr.f2(m0, m1, c, hsnr)) :
                  {U32.is_eq(_, Mc.Img.ref(Mc.Img.defs(ds, Mc.I.book()), nm)) == True{} : Bool}; hrf0)
              +ef3_0 : {Hp.Fd(3n, m1, c) == 0 : U32} =
                si.u32.in_283_307(c, {Hp.Fd(3n, m1, c) == 0 : U32},
                  hlo => hhi => Empty.absurd({Hp.Fd(3n, m1, c) == 0 : U32}, si.terms.tbl_not_ref(ds, c, nm, hlo, hhi, hat)),
                  hout =>
                    Equal.trans(U32, Hp.Fd(3n, m1, c), Cr.Cir.Cell.get(3n, SI.strip.cell(Cr.Cir.Cells.get(m0, c))), 0,
                      Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(3n, z), Cr.Cir.Cells.get(m1, c), SI.strip.cell(Cr.Cir.Cells.get(m0, c)),
                        Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m1, c), Cr.Cir.Cells.get(si.strip.raw(m0), c), SI.strip.cell(Cr.Cir.Cells.get(m0, c)),
                          si.restore_tbl.get_out(25n, Mc.I.table(), m0, si.strip.raw(m0), c, hout, Unit{}), si.strip.raw.get(m0, c))),
                      si.strip.cell.f3_ref(Cr.Cir.Cells.get(m0, c), ht1)))
              +hprim : {Hp.V.ref.prim(x, Hp.Fd(3n, m1, c), nm) == True{} : Bool} =
                (%Equal.sym(U32, Hp.Fd(3n, m1, c), 0, ef3_0) : {Hp.V.ref.prim(x, _, nm) == True{} : Bool}; {==})
              +hlf1 : {Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m1, c)), Hp.Fd(2n, m1, c), Hp.Fd(3n, m1, c), d, t) == True{} : Bool} =
                (%Equal.sym(Bk.Term, t, Bk.Term.Ref{nm}, et) :
                  {Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m1, c)), Hp.Fd(2n, m1, c), Hp.Fd(3n, m1, c), d, _) == True{} : Bool}
                 K.bool.and_i(U32.is_eq(Hp.Fd(2n, m1, c), Mc.Img.ref(Mc.Img.defs(ds, Mc.I.book()), nm)),
                   Hp.V.ref.prim(x, Hp.Fd(3n, m1, c), nm), hrf1, hprim))
              +hb1 : {Hp.V.build(U32.to_nat(Hp.Tg(m0, c)), x, m1, c, d, Hp.V.quan(Hp.Qn(m0, c)), r21, r31, r3p1) == Some{t} : Maybe<&2, Bk.Term>} =
                (%Equal.sym(Nat, U32.to_nat(Hp.Tg(m0, c)), 1n, e1n) :
                  {Hp.V.build(_, x, m1, c, d, Hp.V.quan(Hp.Qn(m0, c)), r21, r31, r3p1) == Some{t} : Maybe<&2, Bk.Term>}; hb0_1)
              si.vkeep_vm.intro(U32.is_zero(c), Hp.V.build(U32.to_nat(Hp.Tg(m0, c)), x, m1, c, d, Hp.V.quan(Hp.Qn(m0, c)), r21, r31, r3p1),
                x, m1, c, d, t, hz, hb1, si.vchk.to_vm(x, meta, m0, m1, c, d, t, hsnr, hlf1, hc0))),
        +hne1 =>
          +hnt = si.tg_ne1(Hp.Tg(m0, c), hne1)
          +hb1 = si.vbuild.lift_nonref(U32.to_nat(Hp.Tg(m0, c)), x, m0, m1, c, d, Hp.V.quan(Hp.Qn(m0, c)),
            r20, r30, r3p0, r21, r31, r3p1, t, hsnr, hnt, hne1, hb0, l2, l3, l3p)
          +hlf1 = si.vleaf.to_vm_nonref(x, meta, m0, m1, c, d, t, hsnr, hb_nr(hne1),
            si.vchk_cg.leaf_of(x, meta, m0, c, d, t, hc0))
          si.vkeep_vm.intro(U32.is_zero(c), Hp.V.build(U32.to_nat(Hp.Tg(m0, c)), x, m1, c, d, Hp.V.quan(Hp.Qn(m0, c)), r21, r31, r3p1),
            x, m1, c, d, t, hz, hb1, si.vchk.to_vm(x, meta, m0, m1, c, d, t, hsnr, hlf1, hc0))))

def SI.vtm.to_vm(g: Nat, +ds: List<&2, Bk.Def>, +k: U32, +first: U32, +meta: Mc.Img.Trie, +m0: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hv: {SS.V.tm(g, I.Cx.of(ds, k, first), meta, m0, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.tm(g, I.Cx.of(ds, k, first), SI.strip.cells(m0), c, d) == Some{t} : Maybe<&2, Bk.Term>}:
  match g:
    case 0n:
      Empty.absurd({None{} == Some{t} : Maybe<&2, Bk.Term>}, si.some.ne(Bk.Term, t, hv))
    case 1n+(+f1):
      match f1:
        case 0n:
          +x = I.Cx.of(ds, k, first)
          si.vtm.to_vm.step(ds, k, first, meta, m0, c, d, t,
            e => None{}, e => None{}, tg => d1 => d2 => fn => None{},
            e => None{}, e => None{}, tg => d1 => d2 => fn => None{},
            Hp.V.build(U32.to_nat(Hp.Tg(m0, c)), x, m0, c, d, Hp.V.quan(Hp.Qn(m0, c)), e => None{}, e => None{}, tg => d1 => d2 => fn => None{}), {==}, hv,
            +e => +u => h => h,
            +_ => +e => +u => h => h,
            +_ => +tg => +_ => +d1 => +d2 => fn => +u => h => h,
            +hne1 => +nm => +et =>
              si.vkeep_cg.inv(U32.is_zero(c), Hp.V.build(U32.to_nat(Hp.Tg(m0, c)), x, m0, c, d, Hp.V.quan(Hp.Qn(m0, c)),
                e => None{}, e => None{}, tg => d1 => d2 => fn => None{}), x, meta, m0, c, d, t, hv, Empty,
                +_ => +hb => +_ => si.build.ref_absurd_none(U32.to_nat(Hp.Tg(m0, c)), x, m0, c, d, Hp.V.quan(Hp.Qn(m0, c)), nm, hne1,
                  (%et : {Hp.V.build(U32.to_nat(Hp.Tg(m0, c)), x, m0, c, d, Hp.V.quan(Hp.Qn(m0, c)), e => None{}, e => None{}, tg => d1 => d2 => fn => None{}) == Some{_} : Maybe<&2, Bk.Term>}; hb))))
        case 1n+(+f2):
          +x = I.Cx.of(ds, k, first)
          +m1 = SI.strip.cells(m0)
          +hsnr = SI.strip.snr(m0)
          +p0 = Hp.Fd(3n, m0, c)
          +p1 = Hp.Fd(3n, m1, c)
          si.vtm.to_vm.step(ds, k, first, meta, m0, c, d, t,
            e => SS.V.tm(1n+f2, x, meta, m0, Hp.Fd(2n, m0, c), e),
            e => SS.V.tm(1n+f2, x, meta, m0, p0, e),
            tg => d1 => d2 => fn => Hp.V.aux(m0, p0, tg, SS.V.tm(f2, x, meta, m0, Hp.Fd(2n, m0, p0), d1), SS.V.tm(f2, x, meta, m0, Hp.Fd(3n, m0, p0), d2), fn),
            e => Hp.V.tm(1n+f2, x, m1, Hp.Fd(2n, m1, c), e),
            e => Hp.V.tm(1n+f2, x, m1, p1, e),
            tg => d1 => d2 => fn => Hp.V.aux(m1, p1, tg, Hp.V.tm(f2, x, m1, Hp.Fd(2n, m1, p1), d1), Hp.V.tm(f2, x, m1, Hp.Fd(3n, m1, p1), d2), fn),
            Hp.V.build(U32.to_nat(Hp.Tg(m0, c)), x, m0, c, d, Hp.V.quan(Hp.Qn(m0, c)), e => SS.V.tm(1n+f2, x, meta, m0, Hp.Fd(2n, m0, c), e),
            e => SS.V.tm(1n+f2, x, meta, m0, p0, e),
            tg => d1 => d2 => fn => Hp.V.aux(m0, p0, tg, SS.V.tm(f2, x, meta, m0, Hp.Fd(2n, m0, p0), d1), SS.V.tm(f2, x, meta, m0, Hp.Fd(3n, m0, p0), d2), fn)), {==}, hv,
            +e => +u => h2 =>
              %Equal.sym(U32, Hp.Fd(2n, m1, c), Hp.Fd(2n, m0, c), si.snr.f2(m0, m1, c, hsnr)) :
                {Hp.V.tm(1n+f2, x, m1, _, e) == Some{u} : Maybe<&2, Bk.Term>}
              SI.vtm.to_vm(1n+f2, ds, k, first, meta, m0, Hp.Fd(2n, m0, c), e, u, h2),
            +hnt => +e => +u => h3 =>
              %Equal.sym(U32, p1, p0, si.snr.f3(m0, m1, c, hsnr, hnt)) :
                {Hp.V.tm(1n+f2, x, m1, _, e) == Some{u} : Maybe<&2, Bk.Term>}
              SI.vtm.to_vm(1n+f2, ds, k, first, meta, m0, p0, e, u, h3),
            +hnt => +tg => +htg => +d1 => +d2 => fn => +u => h3p =>
              %Equal.sym(U32, p1, p0, si.snr.f3(m0, m1, c, hsnr, hnt)) :
                {Hp.V.aux(m1, _, tg, Hp.V.tm(f2, x, m1, Hp.Fd(2n, m1, _), d1), Hp.V.tm(f2, x, m1, Hp.Fd(3n, m1, _), d2), fn) == Some{u} : Maybe<&2, Bk.Term>}
              si.vaux.lift(m0, m1, p0, tg,
                SS.V.tm(f2, x, meta, m0, Hp.Fd(2n, m0, p0), d1), SS.V.tm(f2, x, meta, m0, Hp.Fd(3n, m0, p0), d2),
                Hp.V.tm(f2, x, m1, Hp.Fd(2n, m1, p0), d1), Hp.V.tm(f2, x, m1, Hp.Fd(3n, m1, p0), d2),
                fn, u, hsnr, htg, h3p,
                +a => ha =>
                  %Equal.sym(U32, Hp.Fd(2n, m1, p0), Hp.Fd(2n, m0, p0), si.snr.f2(m0, m1, p0, hsnr)) :
                    {Hp.V.tm(f2, x, m1, _, d1) == Some{a} : Maybe<&2, Bk.Term>}
                  SI.vtm.to_vm(f2, ds, k, first, meta, m0, Hp.Fd(2n, m0, p0), d1, a, ha),
                +hp_nr => +b => hb =>
                  %Equal.sym(U32, Hp.Fd(3n, m1, p0), Hp.Fd(3n, m0, p0), si.snr.f3(m0, m1, p0, hsnr, hp_nr)) :
                    {Hp.V.tm(f2, x, m1, _, d2) == Some{b} : Maybe<&2, Bk.Term>}
                  SI.vtm.to_vm(f2, ds, k, first, meta, m0, Hp.Fd(3n, m0, p0), d2, b, hb)),
            +hne1 => +nm => +et =>
              si.vkeep_cg.inv(U32.is_zero(c), Hp.V.build(U32.to_nat(Hp.Tg(m0, c)), x, m0, c, d, Hp.V.quan(Hp.Qn(m0, c)),
                e => SS.V.tm(1n+f2, x, meta, m0, Hp.Fd(2n, m0, c), e),
                e => SS.V.tm(1n+f2, x, meta, m0, p0, e),
                tg => d1 => d2 => fn => Hp.V.aux(m0, p0, tg, SS.V.tm(f2, x, meta, m0, Hp.Fd(2n, m0, p0), d1), SS.V.tm(f2, x, meta, m0, Hp.Fd(3n, m0, p0), d2), fn)),
                x, meta, m0, c, d, t, hv, Empty,
                +_ => +hb => +_ => si.build.ref_absurd_full(U32.to_nat(Hp.Tg(m0, c)), x, m0, p0, c, d, Hp.V.quan(Hp.Qn(m0, c)), f2, meta, nm, hne1,
                  (%et : {Hp.V.build(U32.to_nat(Hp.Tg(m0, c)), x, m0, c, d, Hp.V.quan(Hp.Qn(m0, c)),
                    e => SS.V.tm(1n+f2, x, meta, m0, Hp.Fd(2n, m0, c), e),
                    e => SS.V.tm(1n+f2, x, meta, m0, p0, e),
                    tg => d1 => d2 => fn => Hp.V.aux(m0, p0, tg, SS.V.tm(f2, x, meta, m0, Hp.Fd(2n, m0, p0), d1), SS.V.tm(f2, x, meta, m0, Hp.Fd(3n, m0, p0), d2), fn)) == Some{_} : Maybe<&2, Bk.Term>}; hb))))

# --- 5B. Lifting structural heap predicates across SI.SameNonRef & SI.ShapeRel ---

def si.snr.rc(g: Nat, +m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +c: U32, +d: Nat, +h: SI.SameNonRef<m0, m1>) ->
  {Hp.V.rc(g, m1, c, d) == Hp.V.rc(g, m0, c, d) : Bool}:
  match g:
    case 0n:
      {==}
    case 1n+(+f):
      +et = si.snr.tg(m0, m1, c, h)
      +efv = si.snr.fv(m0, m1, c, h)
      +em = si.snr.mask(m0, m1, c, h)
      +e2 = si.snr.f2(m0, m1, c, h)
      +er2 = Equal.trans(Bool, Hp.V.rc(f, m1, Hp.Fd(2n, m1, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m1, c), 2n))),
        Hp.V.rc(f, m1, Hp.Fd(2n, m0, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m0, c), 2n))),
        Hp.V.rc(f, m0, Hp.Fd(2n, m0, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m0, c), 2n))),
        si.cong2(U32, Nat, Bool, u => b => Hp.V.rc(f, m1, u, b),
          Hp.Fd(2n, m1, c), Hp.Fd(2n, m0, c),
          Nat.add(d, Hs.Tbl.bind(Hp.Tg(m1, c), 2n)), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m0, c), 2n)),
          e2, Equal.cong(U32, Nat, z => Nat.add(d, Hs.Tbl.bind(z, 2n)), Hp.Tg(m1, c), Hp.Tg(m0, c), et)),
        si.snr.rc(f, m0, m1, Hp.Fd(2n, m0, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m0, c), 2n)), h))
      K.bool.case(U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()),
        {Hp.V.rc(1n+f, m1, c, d) == Hp.V.rc(1n+f, m0, c, d) : Bool},
        +ht =>
          +em0 = si.snr.mask_ref(m0, c, ht)
          +em1 = Equal.trans(U32, Hp.V.mask(m1, c), Hp.V.mask(m0, c), 0, em, em0)
          %Equal.sym(U32, Hp.Tg(m1, c), Hp.Tg(m0, c), et) :
            {Bool.pick(Bool, U32.is_zero(_), U32.is_zero(Hp.Fv(m1, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m1, c)), d),
              Hp.V.rc.kid(U32.and(Hp.V.mask(m1, c), 1), Hp.V.rc(f, m1, Hp.Fd(2n, m1, c), Nat.add(d, Hs.Tbl.bind(_, 2n)))) &&
              Hp.V.rc.kid(U32.and(Hp.V.mask(m1, c), 2), Hp.V.rc(f, m1, Hp.Fd(3n, m1, c), Nat.add(d, Hs.Tbl.bind(_, 3n))))) == Hp.V.rc(1n+f, m0, c, d) : Bool}
          %Equal.sym(U32, Hp.Fv(m1, c), Hp.Fv(m0, c), efv) :
            {Bool.pick(Bool, U32.is_zero(Hp.Tg(m0, c)), U32.is_zero(_) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m1, c)), d),
              Hp.V.rc.kid(U32.and(Hp.V.mask(m1, c), 1), Hp.V.rc(f, m1, Hp.Fd(2n, m1, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m0, c), 2n)))) &&
              Hp.V.rc.kid(U32.and(Hp.V.mask(m1, c), 2), Hp.V.rc(f, m1, Hp.Fd(3n, m1, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m0, c), 3n))))) == Hp.V.rc(1n+f, m0, c, d) : Bool}
          %Equal.sym(U32, Hp.Fd(2n, m1, c), Hp.Fd(2n, m0, c), e2) :
            {Bool.pick(Bool, U32.is_zero(Hp.Tg(m0, c)), U32.is_zero(Hp.Fv(m0, c)) || Nat.is_lt(U32.to_nat(_), d),
              Hp.V.rc.kid(U32.and(Hp.V.mask(m1, c), 1), Hp.V.rc(f, m1, _, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m0, c), 2n)))) &&
              Hp.V.rc.kid(U32.and(Hp.V.mask(m1, c), 2), Hp.V.rc(f, m1, Hp.Fd(3n, m1, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m0, c), 3n))))) == Hp.V.rc(1n+f, m0, c, d) : Bool}
          %Equal.sym(U32, Hp.V.mask(m1, c), 0, em1) :
            {Bool.pick(Bool, U32.is_zero(Hp.Tg(m0, c)), U32.is_zero(Hp.Fv(m0, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m0, c)), d),
              Hp.V.rc.kid(U32.and(_, 1), Hp.V.rc(f, m1, Hp.Fd(2n, m0, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m0, c), 2n)))) &&
              Hp.V.rc.kid(U32.and(_, 2), Hp.V.rc(f, m1, Hp.Fd(3n, m1, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m0, c), 3n))))) == Hp.V.rc(1n+f, m0, c, d) : Bool}
          %Equal.sym(U32, Hp.V.mask(m0, c), 0, em0) :
            {Bool.pick(Bool, U32.is_zero(Hp.Tg(m0, c)), U32.is_zero(Hp.Fv(m0, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m0, c)), d), True{}) ==
             Bool.pick(Bool, U32.is_zero(Hp.Tg(m0, c)), U32.is_zero(Hp.Fv(m0, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m0, c)), d),
               Hp.V.rc.kid(U32.and(_, 1), Hp.V.rc(f, m0, Hp.Fd(2n, m0, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m0, c), 2n)))) &&
               Hp.V.rc.kid(U32.and(_, 2), Hp.V.rc(f, m0, Hp.Fd(3n, m0, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m0, c), 3n))))) : Bool}
          {==},
        +hnt =>
          +e3 = si.snr.f3(m0, m1, c, h, hnt)
          +er3 = Equal.trans(Bool, Hp.V.rc(f, m1, Hp.Fd(3n, m1, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m1, c), 3n))),
            Hp.V.rc(f, m1, Hp.Fd(3n, m0, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m0, c), 3n))),
            Hp.V.rc(f, m0, Hp.Fd(3n, m0, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m0, c), 3n))),
            si.cong2(U32, Nat, Bool, u => b => Hp.V.rc(f, m1, u, b),
              Hp.Fd(3n, m1, c), Hp.Fd(3n, m0, c),
              Nat.add(d, Hs.Tbl.bind(Hp.Tg(m1, c), 3n)), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m0, c), 3n)),
              e3, Equal.cong(U32, Nat, z => Nat.add(d, Hs.Tbl.bind(z, 3n)), Hp.Tg(m1, c), Hp.Tg(m0, c), et)),
            si.snr.rc(f, m0, m1, Hp.Fd(3n, m0, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m0, c), 3n)), h))
          %Equal.sym(Bool, Hp.V.rc(f, m1, Hp.Fd(2n, m1, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m1, c), 2n))),
            Hp.V.rc(f, m0, Hp.Fd(2n, m0, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m0, c), 2n))), er2) :
            {Bool.pick(Bool, U32.is_zero(Hp.Tg(m1, c)), U32.is_zero(Hp.Fv(m1, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m1, c)), d),
              Hp.V.rc.kid(U32.and(Hp.V.mask(m1, c), 1), _) &&
              Hp.V.rc.kid(U32.and(Hp.V.mask(m1, c), 2), Hp.V.rc(f, m1, Hp.Fd(3n, m1, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m1, c), 3n))))) == Hp.V.rc(1n+f, m0, c, d) : Bool}
          %Equal.sym(Bool, Hp.V.rc(f, m1, Hp.Fd(3n, m1, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m1, c), 3n))),
            Hp.V.rc(f, m0, Hp.Fd(3n, m0, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m0, c), 3n))), er3) :
            {Bool.pick(Bool, U32.is_zero(Hp.Tg(m1, c)), U32.is_zero(Hp.Fv(m1, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m1, c)), d),
              Hp.V.rc.kid(U32.and(Hp.V.mask(m1, c), 1), Hp.V.rc(f, m0, Hp.Fd(2n, m0, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m0, c), 2n)))) &&
              Hp.V.rc.kid(U32.and(Hp.V.mask(m1, c), 2), _)) == Hp.V.rc(1n+f, m0, c, d) : Bool}
          %Equal.sym(U32, Hp.Tg(m1, c), Hp.Tg(m0, c), et) :
            {Bool.pick(Bool, U32.is_zero(_), U32.is_zero(Hp.Fv(m1, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m1, c)), d),
              Hp.V.rc.kid(U32.and(Hp.V.mask(m1, c), 1), Hp.V.rc(f, m0, Hp.Fd(2n, m0, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m0, c), 2n)))) &&
              Hp.V.rc.kid(U32.and(Hp.V.mask(m1, c), 2), Hp.V.rc(f, m0, Hp.Fd(3n, m0, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m0, c), 3n))))) == Hp.V.rc(1n+f, m0, c, d) : Bool}
          %Equal.sym(U32, Hp.Fv(m1, c), Hp.Fv(m0, c), efv) :
            {Bool.pick(Bool, U32.is_zero(Hp.Tg(m0, c)), U32.is_zero(_) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m1, c)), d),
              Hp.V.rc.kid(U32.and(Hp.V.mask(m1, c), 1), Hp.V.rc(f, m0, Hp.Fd(2n, m0, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m0, c), 2n)))) &&
              Hp.V.rc.kid(U32.and(Hp.V.mask(m1, c), 2), Hp.V.rc(f, m0, Hp.Fd(3n, m0, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m0, c), 3n))))) == Hp.V.rc(1n+f, m0, c, d) : Bool}
          %Equal.sym(U32, Hp.Fd(2n, m1, c), Hp.Fd(2n, m0, c), e2) :
            {Bool.pick(Bool, U32.is_zero(Hp.Tg(m0, c)), U32.is_zero(Hp.Fv(m0, c)) || Nat.is_lt(U32.to_nat(_), d),
              Hp.V.rc.kid(U32.and(Hp.V.mask(m1, c), 1), Hp.V.rc(f, m0, Hp.Fd(2n, m0, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m0, c), 2n)))) &&
              Hp.V.rc.kid(U32.and(Hp.V.mask(m1, c), 2), Hp.V.rc(f, m0, Hp.Fd(3n, m0, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m0, c), 3n))))) == Hp.V.rc(1n+f, m0, c, d) : Bool}
          %Equal.sym(U32, Hp.V.mask(m1, c), Hp.V.mask(m0, c), em) :
            {Bool.pick(Bool, U32.is_zero(Hp.Tg(m0, c)), U32.is_zero(Hp.Fv(m0, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m0, c)), d),
              Hp.V.rc.kid(U32.and(_, 1), Hp.V.rc(f, m0, Hp.Fd(2n, m0, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m0, c), 2n)))) &&
              Hp.V.rc.kid(U32.and(_, 2), Hp.V.rc(f, m0, Hp.Fd(3n, m0, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m0, c), 3n))))) == Hp.V.rc(1n+f, m0, c, d) : Bool}
          {==})

# Same-shape state relation (all 10 non-cell fields identical, cells related by SI.SameNonRef)
type SI.ShapeRel<+st0: Cr.Cir.State, +st1: Cr.Cir.State> is Data:
  SI.ShapeRel{
    +rg: {Lg.St.regs(st1) == Lg.St.regs(st0) : List<&2, U32>},
    +fr: {Lg.St.free(st1) == Lg.St.free(st0) : U32},
    +nx: {Lg.St.next(st1) == Lg.St.next(st0) : U32},
    +fi: {Lg.St.first(st1) == Lg.St.first(st0) : U32},
    +im: {Lg.St.image(st1) == Lg.St.image(st0) : U32},
    +pg: {Lg.St.pages(st1) == Lg.St.pages(st0) : U32},
    +lm: {Lg.St.limit(st1) == Lg.St.limit(st0) : U32},
    +inp: {Lg.St.input(st1) == Lg.St.input(st0) : List<&2, Word(8n)>},
    +ou: {Lg.St.out(st1) == Lg.St.out(st0) : List<&2, Word(8n)>},
    +on: {Lg.St.outn(st1) == Lg.St.outn(st0) : U32},
    +snr: SI.SameNonRef<Lg.St.cells(st0), Lg.St.cells(st1)>
  }

def si.shape.strip(st: Cr.Cir.State) -> SI.ShapeRel<st, SI.strip.st(st)>:
  match st:
    case Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +inp, +ou, +on}:
      SI.ShapeRel{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, SI.strip.snr(cl)}

def si.shape.enx(+st0: Cr.Cir.State, +st1: Cr.Cir.State, sh: SI.ShapeRel<st0, st1>) ->
  {Lg.St.next(st1) == Lg.St.next(st0) : U32}:
  match sh:
    case SI.ShapeRel{+_, +_, +enx, +_, +_, +_, +_, +_, +_, +_, +_}:
      enx

def si.shape.snr(+st0: Cr.Cir.State, +st1: Cr.Cir.State, sh: SI.ShapeRel<st0, st1>) ->
  SI.SameNonRef<Lg.St.cells(st0), Lg.St.cells(st1)>:
  match sh:
    case SI.ShapeRel{+_, +_, +_, +_, +_, +_, +_, +_, +_, +_, +hsnr}:
      hsnr

def si.shape.mode0(st0: Cr.Cir.State, st1: Cr.Cir.State, sh: SI.ShapeRel<st0, st1>) ->
  SI.ShapeRel<R.Mode0(st0), R.Mode0(st1)>:
  match st0 st1 sh:
    case Cr.Cir.State{+rg0, +cl0, +fr0, +nx0, +fi0, +im0, +pg0, +lm0, +inp0, +ou0, +on0}
         Cr.Cir.State{+rg1, +cl1, +fr1, +nx1, +fi1, +im1, +pg1, +lm1, +inp1, +ou1, +on1}
         SI.ShapeRel{+erg, +efr, +enx, +efi, +eim, +epg, +elm, +einp, +eou, +eon, +hsnr}:
      SI.ShapeRel{
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.set(&2, U32, z, Mc.R.mode(), 0), rg1, rg0, erg),
        efr, enx, efi, eim, epg, elm, einp, eou, eon, hsnr
      }

def si.shape.reg(+st0: Cr.Cir.State, +st1: Cr.Cir.State, +r: Nat, sh: SI.ShapeRel<st0, st1>) ->
  {Lg.Reg(st1, r) == Lg.Reg(st0, r) : Maybe<&2, U32>}:
  match st0 st1 sh:
    case Cr.Cir.State{+rg0, _, _, _, _, _, _, _, _, _, _}
         Cr.Cir.State{+rg1, _, _, _, _, _, _, _, _, _, _}
         SI.ShapeRel{+erg, +_, +_, +_, +_, +_, +_, +_, +_, +_, +_}:
      Equal.cong(List<&2, U32>, Maybe<&2, U32>, z => List.get(&2, U32, z, r), rg1, rg0, erg)

def si.shape.st_reg(+st0: Cr.Cir.State, +st1: Cr.Cir.State, +r: Nat, sh: SI.ShapeRel<st0, st1>) ->
  {Lg.St.reg(st1, r) == Lg.St.reg(st0, r) : U32}:
  Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Lg.Reg(st1, r), Lg.Reg(st0, r), si.shape.reg(st0, st1, r, sh))

def si.shape.nregs(+st0: Cr.Cir.State, +st1: Cr.Cir.State, sh: SI.ShapeRel<st0, st1>) ->
  {Lg.St.nregs(st1) == Lg.St.nregs(st0) : Nat}:
  match sh:
    case SI.ShapeRel{+erg, +_, +_, +_, +_, +_, +_, +_, +_, +_, +_}:
      Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), Lg.St.regs(st1), Lg.St.regs(st0), erg)

def si.snr.free_list(n: Nat, +m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +c: U32, +h: SI.SameNonRef<m0, m1>) ->
  {Hp.Free.list(n, m1, c) == Hp.Free.list(n, m0, c) : Maybe<&2, List<&2, U32>>}:
  match n:
    case 0n: {==}
    case 1n+(+k):
      +et = si.snr.tg(m0, m1, c, h)
      +e1 = si.snr.f1(m0, m1, c, h)
      +er = Equal.trans(Maybe<&2, List<&2, U32>>,
        Hp.Free.list(k, m1, Hp.Fd(1n, m1, c)),
        Hp.Free.list(k, m1, Hp.Fd(1n, m0, c)),
        Hp.Free.list(k, m0, Hp.Fd(1n, m0, c)),
        Equal.cong(U32, Maybe<&2, List<&2, U32>>, z => Hp.Free.list(k, m1, z), Hp.Fd(1n, m1, c), Hp.Fd(1n, m0, c), e1),
        si.snr.free_list(k, m0, m1, Hp.Fd(1n, m0, c), h))
      si.cong2(U32, Maybe<&2, List<&2, U32>>, Maybe<&2, List<&2, U32>>,
        tg => r => Hp.V.free.step(U32.is_zero(c), U32.is_eq(tg, Mc.K.free()), c, r),
        Hp.Tg(m1, c), Hp.Tg(m0, c), Hp.Free.list(k, m1, Hp.Fd(1n, m1, c)), Hp.Free.list(k, m0, Hp.Fd(1n, m0, c)), et, er)

def si.shape.free(+st0: Cr.Cir.State, +st1: Cr.Cir.State, sh: SI.ShapeRel<st0, st1>) ->
  {Hp.V.free(st1) == Hp.V.free(st0) : Maybe<&2, List<&2, U32>>}:
  match sh:
    case SI.ShapeRel{+_, +efr, +enx, +_, +_, +_, +_, +_, +_, +_, +hsnr}:
      %Equal.sym(U32, Lg.St.next(st1), Lg.St.next(st0), enx) :
        {Hp.Free.list(U32.to_nat(_), Lg.St.cells(st1), Lg.St.free(st1)) == Hp.V.free(st0) : Maybe<&2, List<&2, U32>>}
      %Equal.sym(U32, Lg.St.free(st1), Lg.St.free(st0), efr) :
        {Hp.Free.list(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st1), _) == Hp.V.free(st0) : Maybe<&2, List<&2, U32>>}
      si.snr.free_list(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st0), Lg.St.cells(st1), Lg.St.free(st0), hsnr)

def si.shape.live(+st0: Cr.Cir.State, +st1: Cr.Cir.State, sh: SI.ShapeRel<st0, st1>) ->
  {Hp.V.Live(st1) == Hp.V.Live(st0) : List<&2, U32>}:
  match sh:
    case SI.ShapeRel{+_, +efr, +enx, +efi, +_, +_, +_, +_, +_, +_, +hsnr}:
      +ef : {Hp.V.free(st1) == Hp.V.free(st0) : Maybe<&2, List<&2, U32>>} =
        %Equal.sym(U32, Lg.St.next(st1), Lg.St.next(st0), enx) :
          {Hp.Free.list(U32.to_nat(_), Lg.St.cells(st1), Lg.St.free(st1)) == Hp.V.free(st0) : Maybe<&2, List<&2, U32>>}
        %Equal.sym(U32, Lg.St.free(st1), Lg.St.free(st0), efr) :
          {Hp.Free.list(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st1), _) == Hp.V.free(st0) : Maybe<&2, List<&2, U32>>}
        si.snr.free_list(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st0), Lg.St.cells(st1), Lg.St.free(st0), hsnr)
      %Equal.sym(U32, Lg.St.next(st1), Lg.St.next(st0), enx) :
        {Hp.V.live.go(Nat.sub(U32.to_nat(_), U32.to_nat(Lg.St.first(st1))), Lg.St.first(st1), Hp.V.free.or(Hp.V.free(st1))) == Hp.V.Live(st0) : List<&2, U32>}
      %Equal.sym(U32, Lg.St.first(st1), Lg.St.first(st0), efi) :
        {Hp.V.live.go(Nat.sub(U32.to_nat(Lg.St.next(st0)), U32.to_nat(_)), _, Hp.V.free.or(Hp.V.free(st1))) == Hp.V.Live(st0) : List<&2, U32>}
      %Equal.sym(Maybe<&2, List<&2, U32>>, Hp.V.free(st1), Hp.V.free(st0), ef) :
        {Hp.V.live.go(Nat.sub(U32.to_nat(Lg.St.next(st0)), U32.to_nat(Lg.St.first(st0))), Lg.St.first(st0), Hp.V.free.or(_)) == Hp.V.Live(st0) : List<&2, U32>}
      {==}

def si.snr.stat_go(n: Nat, +m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +c: U32, +h: SI.SameNonRef<m0, m1>) ->
  {Me.Stat.go(n, m1, c) == Me.Stat.go(n, m0, c) : Nat}:
  match n:
    case 0n: {==}
    case 1n+p:
      %Equal.sym(Bool, Hp.Fl(m1, c, Mc.F.static()), Hp.Fl(m0, c, Mc.F.static()), si.snr.fl(m0, m1, c, Mc.F.static(), h)) :
        {Nat.add(Bool.pick(Nat, _, 1n, 0n), Me.Stat.go(p, m1, U32.inc(c))) ==
         Nat.add(Bool.pick(Nat, Hp.Fl(m0, c, Mc.F.static()), 1n, 0n), Me.Stat.go(p, m0, U32.inc(c))) : Nat}
      Equal.cong(Nat, Nat, z => Nat.add(Bool.pick(Nat, Hp.Fl(m0, c, Mc.F.static()), 1n, 0n), z),
        Me.Stat.go(p, m1, U32.inc(c)), Me.Stat.go(p, m0, U32.inc(c)), si.snr.stat_go(p, m0, m1, U32.inc(c), h))

def si.shape.stat(+st0: Cr.Cir.State, +st1: Cr.Cir.State, sh: SI.ShapeRel<st0, st1>) ->
  {Me.Stat(st1) == Me.Stat(st0) : Nat}:
  match sh:
    case SI.ShapeRel{+_, +_, +enx, +efi, +_, +_, +_, +_, +_, +_, +hsnr}:
      %Equal.sym(U32, Lg.St.next(st1), Lg.St.next(st0), enx) :
        {R.Stat.go(Nat.sub(U32.to_nat(_), U32.to_nat(Lg.St.first(st1))), Lg.St.cells(st1), Lg.St.first(st1)) == Me.Stat(st0) : Nat}
      %Equal.sym(U32, Lg.St.first(st1), Lg.St.first(st0), efi) :
        {R.Stat.go(Nat.sub(U32.to_nat(Lg.St.next(st0)), U32.to_nat(_)), Lg.St.cells(st1), _) == Me.Stat(st0) : Nat}
      si.snr.stat_go(Nat.sub(U32.to_nat(Lg.St.next(st0)), U32.to_nat(Lg.St.first(st0))), Lg.St.cells(st0), Lg.St.cells(st1), Lg.St.first(st0), hsnr)

def si.shape.rstat(+st0: Cr.Cir.State, +st1: Cr.Cir.State, sh: SI.ShapeRel<st0, st1>) ->
  {R.Stat(st1) == R.Stat(st0) : Nat}:
  si.shape.stat(st0, st1, sh)

def si.shape.mem_cells(+st0: Cr.Cir.State, +st1: Cr.Cir.State, sh: SI.ShapeRel<st0, st1>) ->
  {Me.Mem.cells(st1) == Me.Mem.cells(st0) : Nat}:
  match sh:
    case SI.ShapeRel{+_, +_, +enx, +efi, +_, +_, +_, +_, +_, +_, +_}:
      %Equal.sym(U32, Lg.St.next(st1), Lg.St.next(st0), enx) : {Nat.sub(U32.to_nat(_), U32.to_nat(Lg.St.first(st1))) == Me.Mem.cells(st0) : Nat}
      %Equal.sym(U32, Lg.St.first(st1), Lg.St.first(st0), efi) : {Nat.sub(U32.to_nat(Lg.St.next(st0)), U32.to_nat(_)) == Me.Mem.cells(st0) : Nat}
      {==}

def si.snr.all_own(cs: List<&2, U32>, +x: Hp.Cx, +st0: Cr.Cir.State, +st1: Cr.Cir.State,
  +enx: {Lg.St.next(st1) == Lg.St.next(st0) : U32}) ->
  {Hp.V.all.own(cs, x, st1) == Hp.V.all.own(cs, x, st0) : Bool}:
  match cs:
    case Nil{}: {==}
    case Con{+c, rest}:
      %Equal.sym(U32, Lg.St.next(st1), Lg.St.next(st0), enx) :
        {U32.is_le(Hp.Cx.fi(x), c) && U32.is_lt(c, _) && Hp.V.all.own(rest, x, st1) == Hp.V.all.own(Con{c, rest}, x, st0) : Bool}
      Equal.cong(Bool, Bool, z => U32.is_le(Hp.Cx.fi(x), c) && U32.is_lt(c, Lg.St.next(st0)) && z,
        Hp.V.all.own(rest, x, st1), Hp.V.all.own(rest, x, st0), si.snr.all_own(rest, x, st0, st1, enx))

def si.shape.part_of(r: Maybe<&2, List<&2, U32>>, +x: Hp.Cx, +st0: Cr.Cir.State, +st1: Cr.Cir.State, +L: List<&2, U32>,
  +enx: {Lg.St.next(st1) == Lg.St.next(st0) : U32}) ->
  {Hp.Part.of(r, x, st1, L) == Hp.Part.of(r, x, st0, L) : Bool}:
  match r:
    case None{}: {==}
    case Some{+F}:
      +all = List.append(&2, U32, L, F)
      %Equal.sym(U32, Lg.St.next(st1), Lg.St.next(st0), enx) :
        {Hp.V.nodup(all) && Hp.V.all.own(all, x, st1) && Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(_), U32.to_nat(Hp.Cx.fi(x)))) ==
         Hp.Part.of(Some{F}, x, st0, L) : Bool}
      Equal.cong(Bool, Bool, z => Hp.V.nodup(all) && z && Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st0)), U32.to_nat(Hp.Cx.fi(x)))),
        Hp.V.all.own(all, x, st1), Hp.V.all.own(all, x, st0), si.snr.all_own(all, x, st0, st1, enx))

def si.shape.part(+x: Hp.Cx, +st0: Cr.Cir.State, +st1: Cr.Cir.State, +L: List<&2, U32>, sh: SI.ShapeRel<st0, st1>) ->
  {Hp.Part(x, st1, L) == Hp.Part(x, st0, L) : Bool}:
  match sh:
    case SI.ShapeRel{+_, +efr, +enx, +_, +_, +_, +_, +_, +_, +_, +hsnr}:
      +ef : {Hp.V.free(st1) == Hp.V.free(st0) : Maybe<&2, List<&2, U32>>} =
        %Equal.sym(U32, Lg.St.next(st1), Lg.St.next(st0), enx) :
          {Hp.Free.list(U32.to_nat(_), Lg.St.cells(st1), Lg.St.free(st1)) == Hp.V.free(st0) : Maybe<&2, List<&2, U32>>}
        %Equal.sym(U32, Lg.St.free(st1), Lg.St.free(st0), efr) :
          {Hp.Free.list(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st1), _) == Hp.V.free(st0) : Maybe<&2, List<&2, U32>>}
        si.snr.free_list(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st0), Lg.St.cells(st1), Lg.St.free(st0), hsnr)
      %Equal.sym(Maybe<&2, List<&2, U32>>, Hp.V.free(st1), Hp.V.free(st0), ef) :
        {Hp.Part.of(_, x, st1, L) == Hp.Part(x, st0, L) : Bool}
      si.shape.part_of(Hp.V.free(st0), x, st0, st1, L, enx)

def si.snr.vrefs(L: List<&2, U32>, +m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +c: U32, +h: SI.SameNonRef<m0, m1>) ->
  {Hp.V.refs(L, m1, c) == Hp.V.refs(L, m0, c) : Nat}:
  match L:
    case Nil{}: {==}
    case Con{+l, +rest}:
      si.cong2(List<&2, U32>, Nat, Nat, ps => r => Nat.add(Hp.V.occ(ps, c), r),
        Hp.Ptrs(m1, l), Hp.Ptrs(m0, l), Hp.V.refs(rest, m1, c), Hp.V.refs(rest, m0, c),
        si.snr.ptrs(m0, m1, l, h), si.snr.vrefs(rest, m0, m1, c, h))

def si.snr.cnt_go(cs: List<&2, U32>, +m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +h: SI.SameNonRef<m0, m1>) ->
  {Hp.Cnt.go(cs, m1, L, rs) == Hp.Cnt.go(cs, m0, L, rs) : Bool}:
  match cs:
    case Nil{}: {==}
    case Con{+c, rest}:
      +ect : {Hp.V.counted(m1, c) == Hp.V.counted(m0, c) : Bool} =
        %Equal.sym(U32, Hp.Tg(m1, c), Hp.Tg(m0, c), si.snr.tg(m0, m1, c, h)) :
          {U32.is_lt(_, 25) && Bool.not(Hp.Fl(m1, c, Mc.F.static())) && Bool.not(Hp.Fl(m1, c, Mc.F.build())) == Hp.V.counted(m0, c) : Bool}
        %Equal.sym(Bool, Hp.Fl(m1, c, Mc.F.static()), Hp.Fl(m0, c, Mc.F.static()), si.snr.fl(m0, m1, c, Mc.F.static(), h)) :
          {U32.is_lt(Hp.Tg(m0, c), 25) && Bool.not(_) && Bool.not(Hp.Fl(m1, c, Mc.F.build())) == Hp.V.counted(m0, c) : Bool}
        %Equal.sym(Bool, Hp.Fl(m1, c, Mc.F.build()), Hp.Fl(m0, c, Mc.F.build()), si.snr.fl(m0, m1, c, Mc.F.build(), h)) :
          {U32.is_lt(Hp.Tg(m0, c), 25) && Bool.not(Hp.Fl(m0, c, Mc.F.static())) && Bool.not(_) == Hp.V.counted(m0, c) : Bool}
        {==}
      %Equal.sym(Bool, Hp.V.counted(m1, c), Hp.V.counted(m0, c), ect) :
        {(Bool.not(_) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m1, c)), Nat.add(Hp.V.refs(L, m1, c), Hp.Rt.count(rs, c)))) &&
         Hp.Cnt.go(rest, m1, L, rs) == Hp.Cnt.go(Con{c, rest}, m0, L, rs) : Bool}
      %Equal.sym(U32, Hp.Fd(1n, m1, c), Hp.Fd(1n, m0, c), si.snr.f1(m0, m1, c, h)) :
        {(Bool.not(Hp.V.counted(m0, c)) || Nat.is_eq(U32.to_nat(_), Nat.add(Hp.V.refs(L, m1, c), Hp.Rt.count(rs, c)))) &&
         Hp.Cnt.go(rest, m1, L, rs) == Hp.Cnt.go(Con{c, rest}, m0, L, rs) : Bool}
      %Equal.sym(Nat, Hp.V.refs(L, m1, c), Hp.V.refs(L, m0, c), si.snr.vrefs(L, m0, m1, c, h)) :
        {(Bool.not(Hp.V.counted(m0, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m0, c)), Nat.add(_, Hp.Rt.count(rs, c)))) &&
         Hp.Cnt.go(rest, m1, L, rs) == Hp.Cnt.go(Con{c, rest}, m0, L, rs) : Bool}
      Equal.cong(Bool, Bool, z => (Bool.not(Hp.V.counted(m0, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m0, c)), Nat.add(Hp.V.refs(L, m0, c), Hp.Rt.count(rs, c)))) && z,
        Hp.Cnt.go(rest, m1, L, rs), Hp.Cnt.go(rest, m0, L, rs), si.snr.cnt_go(rest, m0, m1, L, rs, h))

def si.snr.cnt(+m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +h: SI.SameNonRef<m0, m1>) ->
  {Hp.Cnt(m1, L, rs) == Hp.Cnt(m0, L, rs) : Bool}:
  si.snr.cnt_go(L, m0, m1, L, rs, h)

def si.snr.all_in(ps: List<&2, U32>, +x: Hp.Cx, +st0: Cr.Cir.State, +st1: Cr.Cir.State, +L: List<&2, U32>,
  +h: SI.SameNonRef<Lg.St.cells(st0), Lg.St.cells(st1)>) ->
  {Hp.V.all.in(ps, x, st1, L) == Hp.V.all.in(ps, x, st0, L) : Bool}:
  match ps:
    case Nil{}: {==}
    case Con{+p, rest}:
      %Equal.sym(Bool, Hp.Fl(Lg.St.cells(st1), p, Mc.F.static()), Hp.Fl(Lg.St.cells(st0), p, Mc.F.static()),
        si.snr.fl(Lg.St.cells(st0), Lg.St.cells(st1), p, Mc.F.static(), h)) :
        {(K.Mem(L, p) || (Bool.not(U32.is_zero(p)) && U32.is_le(p, Hp.Cx.im(x)) && _)) &&
         Hp.V.all.in(rest, x, st1, L) == Hp.V.all.in(Con{p, rest}, x, st0, L) : Bool}
      Equal.cong(Bool, Bool, z => (K.Mem(L, p) || Hp.V.img(x, Lg.St.cells(st0), p)) && z,
        Hp.V.all.in(rest, x, st1, L), Hp.V.all.in(rest, x, st0, L), si.snr.all_in(rest, x, st0, st1, L, h))

def si.snr.clo_go(cs: List<&2, U32>, +x: Hp.Cx, +st0: Cr.Cir.State, +st1: Cr.Cir.State, +L: List<&2, U32>,
  +h: SI.SameNonRef<Lg.St.cells(st0), Lg.St.cells(st1)>) ->
  {Hp.Clo.go(cs, x, st1, L) == Hp.Clo.go(cs, x, st0, L) : Bool}:
  match cs:
    case Nil{}: {==}
    case Con{+c, +rest}:
      %Equal.sym(List<&2, U32>, Hp.Ptrs(Lg.St.cells(st1), c), Hp.Ptrs(Lg.St.cells(st0), c), si.snr.ptrs(Lg.St.cells(st0), Lg.St.cells(st1), c, h)) :
        {Hp.V.all.in(_, x, st1, L) && Hp.Clo.go(rest, x, st1, L) == Hp.Clo.go(Con{c, rest}, x, st0, L) : Bool}
      si.cong2(Bool, Bool, Bool, a => b => a && b,
        Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st0), c), x, st1, L), Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st0), c), x, st0, L),
        Hp.Clo.go(rest, x, st1, L), Hp.Clo.go(rest, x, st0, L),
        si.snr.all_in(Hp.Ptrs(Lg.St.cells(st0), c), x, st0, st1, L, h),
        si.snr.clo_go(rest, x, st0, st1, L, h))

def si.snr.clo(+x: Hp.Cx, +st0: Cr.Cir.State, +st1: Cr.Cir.State, +L: List<&2, U32>,
  +h: SI.SameNonRef<Lg.St.cells(st0), Lg.St.cells(st1)>) ->
  {Hp.Clo(x, st1, L) == Hp.Clo(x, st0, L) : Bool}:
  si.snr.clo_go(L, x, st0, st1, L, h)

def si.snr.vcells_ptrs(ps: List<&2, U32>, +st0: Cr.Cir.State, +st1: Cr.Cir.State,
  +enx: {Lg.St.next(st1) == Lg.St.next(st0) : U32}, +h: SI.SameNonRef<Lg.St.cells(st0), Lg.St.cells(st1)>) ->
  {Hp.V.cells.ptrs(ps, st1) == Hp.V.cells.ptrs(ps, st0) : List<&2, U32>}:
  match ps:
    case Nil{}: {==}
    case Con{+p, +rest}:
      +ec = Equal.trans(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), p),
        Hp.V.cells(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st1), p),
        Hp.V.cells(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st0), p),
        Equal.cong(U32, List<&2, U32>, z => Hp.V.cells(U32.to_nat(z), Lg.St.cells(st1), p), Lg.St.next(st1), Lg.St.next(st0), enx),
        si.snr.vcells(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st0), Lg.St.cells(st1), p, h))
      si.cong2(List<&2, U32>, List<&2, U32>, List<&2, U32>, a => b => List.append(&2, U32, a, b),
        Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), p), Hp.V.cells(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st0), p),
        Hp.V.cells.ptrs(rest, st1), Hp.V.cells.ptrs(rest, st0), ec, si.snr.vcells_ptrs(rest, st0, st1, enx, h))

def si.snr.rts_cells(rs: List<&2, Hp.Rt>, +st0: Cr.Cir.State, +st1: Cr.Cir.State,
  +enx: {Lg.St.next(st1) == Lg.St.next(st0) : U32}, +h: SI.SameNonRef<Lg.St.cells(st0), Lg.St.cells(st1)>) ->
  {Hp.Rts.cells(rs, st1) == Hp.Rts.cells(rs, st0) : List<&2, U32>}:
  match rs:
    case Nil{}: {==}
    case Con{Hp.Rt{+c, _, _}, +rest}:
      +ec = Equal.trans(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), c),
        Hp.V.cells(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st1), c),
        Hp.V.cells(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st0), c),
        Equal.cong(U32, List<&2, U32>, z => Hp.V.cells(U32.to_nat(z), Lg.St.cells(st1), c), Lg.St.next(st1), Lg.St.next(st0), enx),
        si.snr.vcells(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st0), Lg.St.cells(st1), c, h))
      si.cong2(List<&2, U32>, List<&2, U32>, List<&2, U32>, a => b => List.append(&2, U32, a, b),
        Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), c), Hp.V.cells(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st0), c),
        Hp.Rts.cells(rest, st1), Hp.Rts.cells(rest, st0), ec, si.snr.rts_cells(rest, st0, st1, enx, h))

def si.snr.frs_nodes(fs: List<&2, A.AF>, +m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +c: U32, +h: SI.SameNonRef<m0, m1>) ->
  {Hp.Frs.nodes(fs, m1, c) == Hp.Frs.nodes(fs, m0, c) : List<&2, U32>}:
  match fs:
    case Nil{}: {==}
    case Con{_, rest}:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z},
        Hp.Frs.nodes(rest, m1, Hp.Fd(1n, m1, c)), Hp.Frs.nodes(rest, m0, Hp.Fd(1n, m0, c)),
        Equal.trans(List<&2, U32>, Hp.Frs.nodes(rest, m1, Hp.Fd(1n, m1, c)), Hp.Frs.nodes(rest, m1, Hp.Fd(1n, m0, c)), Hp.Frs.nodes(rest, m0, Hp.Fd(1n, m0, c)),
          Equal.cong(U32, List<&2, U32>, z => Hp.Frs.nodes(rest, m1, z), Hp.Fd(1n, m1, c), Hp.Fd(1n, m0, c), si.snr.f1(m0, m1, c, h)),
          si.snr.frs_nodes(rest, m0, m1, Hp.Fd(1n, m0, c), h)))

def si.snr.frs_cells(fs: List<&2, A.AF>, +st0: Cr.Cir.State, +st1: Cr.Cir.State, +c: U32,
  +enx: {Lg.St.next(st1) == Lg.St.next(st0) : U32}, +h: SI.SameNonRef<Lg.St.cells(st0), Lg.St.cells(st1)>) ->
  {Hp.Frs.cells(fs, st1, c) == Hp.Frs.cells(fs, st0, c) : List<&2, U32>}:
  match fs:
    case Nil{}: {==}
    case Con{_, +rest}:
      +m0 = Lg.St.cells(st0)
      +m1 = Lg.St.cells(st1)
      +ep = Equal.trans(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), Hp.V.cells.ptrs(Hp.Ptrs(m0, c), st1), Hp.V.cells.ptrs(Hp.Ptrs(m0, c), st0),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, st1), Hp.Ptrs(m1, c), Hp.Ptrs(m0, c), si.snr.ptrs(m0, m1, c, h)),
        si.snr.vcells_ptrs(Hp.Ptrs(m0, c), st0, st1, enx, h))
      +er = Equal.trans(List<&2, U32>, Hp.Frs.cells(rest, st1, Hp.Fd(1n, m1, c)), Hp.Frs.cells(rest, st1, Hp.Fd(1n, m0, c)), Hp.Frs.cells(rest, st0, Hp.Fd(1n, m0, c)),
        Equal.cong(U32, List<&2, U32>, z => Hp.Frs.cells(rest, st1, z), Hp.Fd(1n, m1, c), Hp.Fd(1n, m0, c), si.snr.f1(m0, m1, c, h)),
        si.snr.frs_cells(rest, st0, st1, Hp.Fd(1n, m0, c), enx, h))
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z},
        List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), Hp.Frs.cells(rest, st1, Hp.Fd(1n, m1, c))),
        List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m0, c), st0), Hp.Frs.cells(rest, st0, Hp.Fd(1n, m0, c))),
        si.cong2(List<&2, U32>, List<&2, U32>, List<&2, U32>, a => b => List.append(&2, U32, a, b),
          Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), Hp.V.cells.ptrs(Hp.Ptrs(m0, c), st0),
          Hp.Frs.cells(rest, st1, Hp.Fd(1n, m1, c)), Hp.Frs.cells(rest, st0, Hp.Fd(1n, m0, c)), ep, er))

def si.snr.chs_nodes_go(as: List<&2, A.Ag>, +m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +c: U32, +h: SI.SameNonRef<m0, m1>) ->
  {Hp.Chs.nodes.go(as, m1, c) == Hp.Chs.nodes.go(as, m0, c) : List<&2, U32>}:
  match as:
    case Nil{}: {==}
    case Con{_, rest}:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z},
        Hp.Chs.nodes.go(rest, m1, Hp.Fd(1n, m1, c)), Hp.Chs.nodes.go(rest, m0, Hp.Fd(1n, m0, c)),
        Equal.trans(List<&2, U32>, Hp.Chs.nodes.go(rest, m1, Hp.Fd(1n, m1, c)), Hp.Chs.nodes.go(rest, m1, Hp.Fd(1n, m0, c)), Hp.Chs.nodes.go(rest, m0, Hp.Fd(1n, m0, c)),
          Equal.cong(U32, List<&2, U32>, z => Hp.Chs.nodes.go(rest, m1, z), Hp.Fd(1n, m1, c), Hp.Fd(1n, m0, c), si.snr.f1(m0, m1, c, h)),
          si.snr.chs_nodes_go(rest, m0, m1, Hp.Fd(1n, m0, c), h)))

def si.snr.chs_nodes(chs: List<&2, Hp.Ch>, +m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +h: SI.SameNonRef<m0, m1>) ->
  {Hp.Chs.nodes(chs, m1) == Hp.Chs.nodes(chs, m0) : List<&2, U32>}:
  match chs:
    case Nil{}: {==}
    case Con{Hp.Ch{+c, +as}, +rest}:
      si.cong2(List<&2, U32>, List<&2, U32>, List<&2, U32>, a => b => List.append(&2, U32, a, b),
        Hp.Chs.nodes.go(as, m1, c), Hp.Chs.nodes.go(as, m0, c),
        Hp.Chs.nodes(rest, m1), Hp.Chs.nodes(rest, m0),
        si.snr.chs_nodes_go(as, m0, m1, c, h), si.snr.chs_nodes(rest, m0, m1, h))

def si.snr.chs_cells_go(as: List<&2, A.Ag>, +st0: Cr.Cir.State, +st1: Cr.Cir.State, +c: U32,
  +enx: {Lg.St.next(st1) == Lg.St.next(st0) : U32}, +h: SI.SameNonRef<Lg.St.cells(st0), Lg.St.cells(st1)>) ->
  {Hp.Chs.cells.go(as, st1, c) == Hp.Chs.cells.go(as, st0, c) : List<&2, U32>}:
  match as:
    case Nil{}: {==}
    case Con{_, +rest}:
      +m0 = Lg.St.cells(st0)
      +m1 = Lg.St.cells(st1)
      +ep = Equal.trans(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), Hp.V.cells.ptrs(Hp.Ptrs(m0, c), st1), Hp.V.cells.ptrs(Hp.Ptrs(m0, c), st0),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, st1), Hp.Ptrs(m1, c), Hp.Ptrs(m0, c), si.snr.ptrs(m0, m1, c, h)),
        si.snr.vcells_ptrs(Hp.Ptrs(m0, c), st0, st1, enx, h))
      +er = Equal.trans(List<&2, U32>, Hp.Chs.cells.go(rest, st1, Hp.Fd(1n, m1, c)), Hp.Chs.cells.go(rest, st1, Hp.Fd(1n, m0, c)), Hp.Chs.cells.go(rest, st0, Hp.Fd(1n, m0, c)),
        Equal.cong(U32, List<&2, U32>, z => Hp.Chs.cells.go(rest, st1, z), Hp.Fd(1n, m1, c), Hp.Fd(1n, m0, c), si.snr.f1(m0, m1, c, h)),
        si.snr.chs_cells_go(rest, st0, st1, Hp.Fd(1n, m0, c), enx, h))
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z},
        List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), Hp.Chs.cells.go(rest, st1, Hp.Fd(1n, m1, c))),
        List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m0, c), st0), Hp.Chs.cells.go(rest, st0, Hp.Fd(1n, m0, c))),
        si.cong2(List<&2, U32>, List<&2, U32>, List<&2, U32>, a => b => List.append(&2, U32, a, b),
          Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), Hp.V.cells.ptrs(Hp.Ptrs(m0, c), st0),
          Hp.Chs.cells.go(rest, st1, Hp.Fd(1n, m1, c)), Hp.Chs.cells.go(rest, st0, Hp.Fd(1n, m0, c)), ep, er))

def si.snr.chs_cells(chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +st1: Cr.Cir.State,
  +enx: {Lg.St.next(st1) == Lg.St.next(st0) : U32}, +h: SI.SameNonRef<Lg.St.cells(st0), Lg.St.cells(st1)>) ->
  {Hp.Chs.cells(chs, st1) == Hp.Chs.cells(chs, st0) : List<&2, U32>}:
  match chs:
    case Nil{}: {==}
    case Con{Hp.Ch{+c, +as}, +rest}:
      si.cong2(List<&2, U32>, List<&2, U32>, List<&2, U32>, a => b => List.append(&2, U32, a, b),
        Hp.Chs.cells.go(as, st1, c), Hp.Chs.cells.go(as, st0, c),
        Hp.Chs.cells(rest, st1), Hp.Chs.cells(rest, st0),
        si.snr.chs_cells_go(as, st0, st1, c, enx, h), si.snr.chs_cells(rest, st0, st1, enx, h))

def si.snr.cov_go(cs: List<&2, U32>, +m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +hs: List<&2, U32>, +h: SI.SameNonRef<m0, m1>) ->
  {Hp.Cov.go(cs, m1, hs) == Hp.Cov.go(cs, m0, hs) : Bool}:
  match cs:
    case Nil{}: {==}
    case Con{+c, rest}:
      %Equal.sym(Bool, Hp.Fl(m1, c, Mc.F.build()), Hp.Fl(m0, c, Mc.F.build()), si.snr.fl(m0, m1, c, Mc.F.build(), h)) :
        {Bool.not(_) && (Hp.Fl(m1, c, Mc.F.static()) || K.Mem(hs, c)) && Hp.V.st.ok(m1, c) && Hp.Cov.go(rest, m1, hs) == Hp.Cov.go(Con{c, rest}, m0, hs) : Bool}
      %Equal.sym(Bool, Hp.Fl(m1, c, Mc.F.static()), Hp.Fl(m0, c, Mc.F.static()), si.snr.fl(m0, m1, c, Mc.F.static(), h)) :
        {Bool.not(Hp.Fl(m0, c, Mc.F.build())) && (_ || K.Mem(hs, c)) && Hp.V.st.ok(m1, c) && Hp.Cov.go(rest, m1, hs) == Hp.Cov.go(Con{c, rest}, m0, hs) : Bool}
      %Equal.sym(Bool, Hp.V.st.ok(m1, c), Hp.V.st.ok(m0, c), si.snr.st_ok(m0, m1, c, h)) :
        {Bool.not(Hp.Fl(m0, c, Mc.F.build())) && (Hp.Fl(m0, c, Mc.F.static()) || K.Mem(hs, c)) && _ && Hp.Cov.go(rest, m1, hs) == Hp.Cov.go(Con{c, rest}, m0, hs) : Bool}
      Equal.cong(Bool, Bool, z => Bool.not(Hp.Fl(m0, c, Mc.F.build())) && (Hp.Fl(m0, c, Mc.F.static()) || K.Mem(hs, c)) && Hp.V.st.ok(m0, c) && z,
        Hp.Cov.go(rest, m1, hs), Hp.Cov.go(rest, m0, hs), si.snr.cov_go(rest, m0, m1, hs, h))

def si.snr.vstat(L: List<&2, U32>, +m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +h: SI.SameNonRef<m0, m1>) ->
  {Hp.V.stat(L, m1) == Hp.V.stat(L, m0) : Nat}:
  match L:
    case Nil{}: {==}
    case Con{+c, rest}:
      %Equal.sym(Bool, Hp.Fl(m1, c, Mc.F.static()), Hp.Fl(m0, c, Mc.F.static()), si.snr.fl(m0, m1, c, Mc.F.static(), h)) :
        {Nat.add(Bool.pick(Nat, _, 1n, 0n), Hp.V.stat(rest, m1)) == Hp.V.stat(Con{c, rest}, m0) : Nat}
      Equal.cong(Nat, Nat, z => Nat.add(Bool.pick(Nat, Hp.Fl(m0, c, Mc.F.static()), 1n, 0n), z),
        Hp.V.stat(rest, m1), Hp.V.stat(rest, m0), si.snr.vstat(rest, m0, m1, h))

def si.shape.vheld(+st0: Cr.Cir.State, +st1: Cr.Cir.State, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +sh: SI.ShapeRel<st0, st1>) ->
  {Hp.V.held(st1, rs, fs, chs) == Hp.V.held(st0, rs, fs, chs) : List<&2, U32>}:
  +esp = si.shape.st_reg(st0, st1, Mc.R.sp(), sh)
  +enx = si.shape.enx(st0, st1, sh)
  +hsnr = si.shape.snr(st0, st1, sh)
  +erts = si.snr.rts_cells(rs, st0, st1, enx, hsnr)
  +efrs = Equal.trans(List<&2, U32>, Hp.Frs.cells(fs, st1, Lg.St.reg(st1, Mc.R.sp())),
    Hp.Frs.cells(fs, st1, Lg.St.reg(st0, Mc.R.sp())),
    Hp.Frs.cells(fs, st0, Lg.St.reg(st0, Mc.R.sp())),
    Equal.cong(U32, List<&2, U32>, z => Hp.Frs.cells(fs, st1, z), Lg.St.reg(st1, Mc.R.sp()), Lg.St.reg(st0, Mc.R.sp()), esp),
    si.snr.frs_cells(fs, st0, st1, Lg.St.reg(st0, Mc.R.sp()), enx, hsnr))
  +echs = si.snr.chs_cells(chs, st0, st1, enx, hsnr)
  si.cong2(List<&2, U32>, List<&2, U32>, List<&2, U32>, a => b => List.append(&2, U32, a, b),
    Hp.Rts.cells(rs, st1), Hp.Rts.cells(rs, st0),
    List.append(&2, U32, Hp.Frs.cells(fs, st1, Lg.St.reg(st1, Mc.R.sp())), Hp.Chs.cells(chs, st1)),
    List.append(&2, U32, Hp.Frs.cells(fs, st0, Lg.St.reg(st0, Mc.R.sp())), Hp.Chs.cells(chs, st0)),
    erts, si.cong2(List<&2, U32>, List<&2, U32>, List<&2, U32>, a => b => List.append(&2, U32, a, b),
      Hp.Frs.cells(fs, st1, Lg.St.reg(st1, Mc.R.sp())), Hp.Frs.cells(fs, st0, Lg.St.reg(st0, Mc.R.sp())),
      Hp.Chs.cells(chs, st1), Hp.Chs.cells(chs, st0), efrs, echs))

def si.shape.cov(+x: Hp.Cx, +st0: Cr.Cir.State, +st1: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +sh: SI.ShapeRel<st0, st1>) ->
  {Hp.Cov(x, st1, L, rs, fs, chs) == Hp.Cov(x, st0, L, rs, fs, chs) : Bool}:
  +eh = si.shape.vheld(st0, st1, rs, fs, chs, sh)
  +hsnr = si.shape.snr(st0, st1, sh)
  %Equal.sym(List<&2, U32>, Hp.V.held(st1, rs, fs, chs), Hp.V.held(st0, rs, fs, chs), eh) :
    {Hp.Cov.go(L, Lg.St.cells(st1), _) && Hp.V.all.in(_, x, st1, L) && Nat.is_le(Hp.V.stat(L, Lg.St.cells(st1)), 6144n) ==
     Hp.Cov(x, st0, L, rs, fs, chs) : Bool}
  %Equal.sym(Bool, Hp.Cov.go(L, Lg.St.cells(st1), Hp.V.held(st0, rs, fs, chs)), Hp.Cov.go(L, Lg.St.cells(st0), Hp.V.held(st0, rs, fs, chs)),
    si.snr.cov_go(L, Lg.St.cells(st0), Lg.St.cells(st1), Hp.V.held(st0, rs, fs, chs), hsnr)) :
    {_ && Hp.V.all.in(Hp.V.held(st0, rs, fs, chs), x, st1, L) && Nat.is_le(Hp.V.stat(L, Lg.St.cells(st1)), 6144n) ==
     Hp.Cov(x, st0, L, rs, fs, chs) : Bool}
  %Equal.sym(Bool, Hp.V.all.in(Hp.V.held(st0, rs, fs, chs), x, st1, L), Hp.V.all.in(Hp.V.held(st0, rs, fs, chs), x, st0, L),
    si.snr.all_in(Hp.V.held(st0, rs, fs, chs), x, st0, st1, L, hsnr)) :
    {Hp.Cov.go(L, Lg.St.cells(st0), Hp.V.held(st0, rs, fs, chs)) && _ && Nat.is_le(Hp.V.stat(L, Lg.St.cells(st1)), 6144n) ==
     Hp.Cov(x, st0, L, rs, fs, chs) : Bool}
  %Equal.sym(Nat, Hp.V.stat(L, Lg.St.cells(st1)), Hp.V.stat(L, Lg.St.cells(st0)),
    si.snr.vstat(L, Lg.St.cells(st0), Lg.St.cells(st1), hsnr)) :
    {Hp.Cov.go(L, Lg.St.cells(st0), Hp.V.held(st0, rs, fs, chs)) && Hp.V.all.in(Hp.V.held(st0, rs, fs, chs), x, st0, L) && Nat.is_le(_, 6144n) ==
     Hp.Cov(x, st0, L, rs, fs, chs) : Bool}
  {==}

# --- 5C. Lifting CgH <-> H (and CgMInv <-> MInv) ---

def SI.CgMInv(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, s: A.AS) -> Bool:
  match s:
    case A.AS{ret, t, fs}:
      R.MInv.mode(st, ret) &&
        SS.CgH(x, meta, Mc.Mach.regs(), st, Hp.V.Live(st), [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, t}], Lg.St.reg(st, Mc.R.sp()), fs, [])

# --- 5D. Memory / live-cell bridge for Cg.compile(ds) ---

# Theorem 5a: Start.ok for SI.cells_of(ds, meta) and Cg.compile(ds)
def SI.start.ok(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +meta: Mc.Img.Trie, +i: List<&2, Word(8n)>, +m: U32, +n: Nat,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +big: {Nat.is_le(Pg.Program.need(p, i, n), Pg.Program.memory(m)) == True{} : Bool}
) -> {Me.Start.ok(SI.cells_of(ds, meta), i, m) == True{} : Bool}:
  %MeP.so.ok.unf(SI.cells_of(ds, meta), i, m) : {_ == True{} : Bool}
  %Equal.sym(U32, Cr.Wasm.encode.len(Cr.Cir.Cell, SI.cells_of(ds, meta)), Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)), SI.cells_of.encode_len(ds, meta)) :
    {U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(_)), m) && Me.Start.len(Wa.Wasm.length32(i), _, Cr.Cir.pages(Cr.Cir.input.at(_)), Wa.Wasm.min(m, 65536)) == True{} : Bool}
  %Equal.sym(Bool,
    U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)))), m) &&
      Me.Start.len(Wa.Wasm.length32(i), Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)),
        Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)))), Wa.Wasm.min(m, 65536)),
    Me.Start.ok(Mc.Img.cells(ds), i, m), MeP.so.ok.unf(Mc.Img.cells(ds), i, m)) : {_ == True{} : Bool}
  Me.start.ok(p, ds, i, m, n, rd, big)

def SI.start.ok.compile(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +n: Nat,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +big: {Nat.is_le(Pg.Program.need(p, i, n), Pg.Program.memory(m)) == True{} : Bool}
) -> {Me.Start.ok(CS.Result.cells(Cg.Cg.compile(ds)), i, m) == True{} : Bool}:
  %Equal.sym(List<&2, Cr.Cir.Cell>, CS.Result.cells(Cg.Cg.compile(ds)), SI.cells_of(ds, SI.meta(ds)), SI.compile.cells_eq(ds)) :
    {Me.Start.ok(_, i, m) == True{} : Bool}
  SI.start.ok(p, ds, SI.meta(ds), i, m, n, rd, big)

# Theorem 5b: Input.budget <= F
def SI.input.need(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +meta: Mc.Img.Trie, +i: List<&2, Word(8n)>,
  +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32, +n: Nat,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +hs: {I.Start(SI.cells_of(ds, meta), i, m, k, len, pg, lim, first) == True{} : Bool}
) -> {Nat.is_le(R.Input.budget(first, i), Pg.Program.need(p, i, n)) == True{} : Bool}:
  +hs0 : {I.Start(Mc.Img.cells(ds), i, m, k, len, pg, lim, first) == True{} : Bool} =
    (%SI.start.equiv(ds, meta, i, m, k, len, pg, lim, first) : {_ == True{} : Bool}; hs)
  Me.input.need(p, ds, i, m, k, len, pg, lim, first, n, rd, hs0)

def SI.input.need.compile(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>,
  +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32, +n: Nat,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +hs: {I.Start(CS.Result.cells(Cg.Cg.compile(ds)), i, m, k, len, pg, lim, first) == True{} : Bool}
) -> {Nat.is_le(R.Input.budget(first, i), Pg.Program.need(p, i, n)) == True{} : Bool}:
  +hs1 : {I.Start(SI.cells_of(ds, SI.meta(ds)), i, m, k, len, pg, lim, first) == True{} : Bool} =
    (%SI.compile.cells_eq(ds) : {I.Start(_, i, m, k, len, pg, lim, first) == True{} : Bool}; hs)
  SI.input.need(p, ds, SI.meta(ds), i, m, k, len, pg, lim, first, n, rd, hs1)

# Theorem 5c: F <= Lim(St0)
def SI.need.lim(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +meta: Mc.Img.Trie, +i: List<&2, Word(8n)>,
  +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32, +n: Nat,
  +hs: {I.Start(SI.cells_of(ds, meta), i, m, k, len, pg, lim, first) == True{} : Bool},
  +big: {Nat.is_le(Pg.Program.need(p, i, n), Pg.Program.memory(m)) == True{} : Bool}
) -> {Nat.is_le(Pg.Program.need(p, i, n), Lg.Lim(I.St0(Mc.Mach.regs(), SI.cells_of(ds, meta), first, k, pg, lim, i))) == True{} : Bool}:
  +hs0 : {I.Start(Mc.Img.cells(ds), i, m, k, len, pg, lim, first) == True{} : Bool} =
    (%SI.start.equiv(ds, meta, i, m, k, len, pg, lim, first) : {_ == True{} : Bool}; hs)
  Me.need.lim(p, ds, i, m, k, len, pg, lim, first, n, hs0, big)

def SI.need.lim.compile(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>,
  +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32, +n: Nat,
  +hs: {I.Start(CS.Result.cells(Cg.Cg.compile(ds)), i, m, k, len, pg, lim, first) == True{} : Bool},
  +big: {Nat.is_le(Pg.Program.need(p, i, n), Pg.Program.memory(m)) == True{} : Bool}
) -> {Nat.is_le(Pg.Program.need(p, i, n), Lg.Lim(I.St0(Mc.Mach.regs(), CS.Result.cells(Cg.Cg.compile(ds)), first, k, pg, lim, i))) == True{} : Bool}:
  +hs1 : {I.Start(SI.cells_of(ds, SI.meta(ds)), i, m, k, len, pg, lim, first) == True{} : Bool} =
    (%SI.compile.cells_eq(ds) : {I.Start(_, i, m, k, len, pg, lim, first) == True{} : Bool}; hs)
  SI.need.lim(p, ds, SI.meta(ds), i, m, k, len, pg, lim, first, n, hs1, big)

# Theorem 5d: Cells.bytes(first, cap) <= F whenever cap <= Peak(ds, C, largest) and C <= 6144
def SI.peak.bytes_le_need(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +meta: Mc.Img.Trie, +i: List<&2, Word(8n)>,
  +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32, +n: Nat, +C: Nat, +cap: Nat,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +hs: {I.Start(SI.cells_of(ds, meta), i, m, k, len, pg, lim, first) == True{} : Bool},
  +hC: {Nat.is_le(C, 6144n) == True{} : Bool},
  +hcap: {Nat.is_le(cap, Me.Peak(ds, C, Pg.Program.largest(p, i, n))) == True{} : Bool}
) -> {Nat.is_le(I.Cells.bytes(first, cap), Pg.Program.need(p, i, n)) == True{} : Bool}:
  +hs0 : {I.Start(Mc.Img.cells(ds), i, m, k, len, pg, lim, first) == True{} : Bool} =
    (%SI.start.equiv(ds, meta, i, m, k, len, pg, lim, first) : {_ == True{} : Bool}; hs)
  +ek = MeP.mb.start.k(Mc.Img.cells(ds), i, m, k, len, pg, lim, first, hs0)
  +elen = MeP.mb.start.len(Mc.Img.cells(ds), i, m, k, len, pg, lim, first, hs0)
  +efirst = MeP.mb.start.first(Mc.Img.cells(ds), i, m, k, len, pg, lim, first, hs0)
  +hfi = MeP.mb.first.le(i, k, len, first, elen, efirst)
  +X : Nat = 1n+Nat.add(U32.to_nat(k), List.length(&2, Word(8n), i))
  +S0 = Pg.Program.largest(p, i, n)
  +hsum = N.add_mono(U32.to_nat(first), X, cap, Me.Peak(ds, C, S0), hfi, N.toLe(cap, Me.Peak(ds, C, S0), hcap))
  +hroom = MeP.mb.cells.room(ds, X, C, S0, first, cap, hsum)
  +hneed = MeP.mb.room.need(p, ds, i, n, k, C, rd, ek, MeP.mb.le_6144(C, hC))
  MeP.me.fromT(Nat.is_le(I.Cells.bytes(first, cap), Pg.Program.need(p, i, n)), N.le_trans(I.Cells.bytes(first, cap), MeP.mb.Room(ds, X, C, S0), Pg.Program.need(p, i, n), hroom, hneed))

# Theorem 5e: code.fits for Cg.compile(ds)
def SI.code.fits(+n: Nat, +ds: List<&2, Bk.Def>, +first: U32, +k: U32, +pg: U32, +lim: U32, +i: List<&2, Word(8n)>) ->
  {Me.Fits.halt(Cr.Cir.exec.with(n, CS.Result.funcs(Cg.Cg.compile(ds)), Mc.Mach.code(),
    I.St0(Mc.Mach.regs(), CS.Result.cells(Cg.Cg.compile(ds)), first, k, pg, lim, i))) == True{} : Bool}:
  Me.code.fits.with(n, CS.Result.funcs(Cg.Cg.compile(ds)), CS.Result.cells(Cg.Cg.compile(ds)), first, k, pg, lim, i)

def SI.strip_state.start.of(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>,
  +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +s: {I.Start(SI.cells_of(ds, SI.meta(ds)), i, m, k, len, pg, lim, first) == True{} : Bool}
) -> {VM.StripState(I.St0(Mc.Mach.regs(), SI.cells_of(ds, SI.meta(ds)), first, k, pg, lim, i)) ==
      I.St0(Mc.Mach.regs(), Mc.Img.cells(ds), first, k, pg, lim, i) : Cr.Cir.State}:
  +hrl = SI.cells_of.list_rel(ds, SI.meta(ds), SI.meta_low.ok(ds))
  +estrip = si.list_rel.strip(Mc.Img.cells(ds), SI.cells_of(ds, SI.meta(ds)), I.Cx.terms(ds), SI.meta(ds), hrl)
  +ecells : {VM.StripCells(Cr.Cir.load(SI.cells_of(ds, SI.meta(ds)), 1, Cr.Cir.Cells.none{})) ==
      Cr.Cir.load(Mc.Img.cells(ds), 1, Cr.Cir.Cells.none{}) : Cr.Cir.Cells} =
    Equal.trans(Cr.Cir.Cells,
      VM.StripCells(Cr.Cir.load(SI.cells_of(ds, SI.meta(ds)), 1, Cr.Cir.Cells.none{})),
      Cr.Cir.load(si.vmstrip.list(SI.cells_of(ds, SI.meta(ds))), 1, VM.StripCells(Cr.Cir.Cells.none{})),
      Cr.Cir.load(Mc.Img.cells(ds), 1, Cr.Cir.Cells.none{}),
      si.vmstrip.load(SI.cells_of(ds, SI.meta(ds)), 1, Cr.Cir.Cells.none{}),
      Equal.cong(List<&2, Cr.Cir.Cell>, Cr.Cir.Cells, z => Cr.Cir.load(z, 1, VM.StripCells(Cr.Cir.Cells.none{})),
        si.vmstrip.list(SI.cells_of(ds, SI.meta(ds))), Mc.Img.cells(ds), estrip))
  Equal.cong(Cr.Cir.Cells, Cr.Cir.State,
    z => Cr.Cir.State{List.replicate(U32, Mc.Mach.regs(), 0), z, 0, first, first, k, pg, lim, i, Nil{}, 0},
    VM.StripCells(Cr.Cir.load(SI.cells_of(ds, SI.meta(ds)), 1, Cr.Cir.Cells.none{})),
    Cr.Cir.load(Mc.Img.cells(ds), 1, Cr.Cir.Cells.none{}), ecells)

def SI.strip_state.start(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>,
  +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +s: {I.Start(CS.Result.cells(Cg.Cg.compile(ds)), i, m, k, len, pg, lim, first) == True{} : Bool}
) -> {VM.StripState(I.St0(Mc.Mach.regs(), CS.Result.cells(Cg.Cg.compile(ds)), first, k, pg, lim, i)) ==
      I.St0(Mc.Mach.regs(), Mc.Img.cells(ds), first, k, pg, lim, i) : Cr.Cir.State}:
  +ec = SI.compile.cells_eq(ds)
  +s1 : {I.Start(SI.cells_of(ds, SI.meta(ds)), i, m, k, len, pg, lim, first) == True{} : Bool} =
    (%ec : {I.Start(_, i, m, k, len, pg, lim, first) == True{} : Bool}; s)
  +e = Equal.cong(List<&2, Cr.Cir.Cell>, Cr.Cir.State,
    z => VM.StripState(I.St0(Mc.Mach.regs(), z, first, k, pg, lim, i)),
    CS.Result.cells(Cg.Cg.compile(ds)), SI.cells_of(ds, SI.meta(ds)), ec)
  Equal.trans(Cr.Cir.State,
    VM.StripState(I.St0(Mc.Mach.regs(), CS.Result.cells(Cg.Cg.compile(ds)), first, k, pg, lim, i)),
    VM.StripState(I.St0(Mc.Mach.regs(), SI.cells_of(ds, SI.meta(ds)), first, k, pg, lim, i)),
    I.St0(Mc.Mach.regs(), Mc.Img.cells(ds), first, k, pg, lim, i),
    e, SI.strip_state.start.of(p, ds, i, m, k, len, pg, lim, first, rd, small, s1))

# --- Strip commutation for the safe statement fragment that M.input uses ---

def SI.ConstNR(e: Cr.Cir.Expr) -> Bool:
  match e:
    case Cr.Cir.Expr.const{+v}:
      SI.plain_tag(U32.and(v, 63))
    case _:
      False{}

def SI.GoodStmt(s: Cr.Cir.Stmt) -> Bool:
  match s:
    case Cr.Cir.Stmt.nop{}:
      True{}
    case Cr.Cir.Stmt.set{_, e}:
      VM.SafeExpr(e)
    case Cr.Cir.Stmt.make{_, h, f1, f2, f3}:
      SI.ConstNR(h) && (VM.SafeExpr(f1) && (VM.SafeExpr(f2) && VM.SafeExpr(f3)))
    case Cr.Cir.Stmt.seq{a, b}:
      SI.GoodStmt(a) && SI.GoodStmt(b)
    case Cr.Cir.Stmt.while{c, body}:
      VM.SafeExpr(c) && SI.GoodStmt(body)
    case _:
      False{}

def si.exec_go_make(+fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +r: Nat, +v0: U32,
  +f1: Cr.Cir.Expr, +f2: Cr.Cir.Expr, +f3: Cr.Cir.Expr, +st: Cr.Cir.State) ->
  {Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.make{r, Cr.Cir.Expr.const{v0}, f1, f2, f3}, st) ==
    Cr.Cir.exec.make(r, Some{v0}, Cr.Cir.eval.in(False{}, f1, st), Cr.Cir.eval.in(False{}, f2, st),
      Cr.Cir.eval.in(False{}, f3, st), st) : Cr.Cir.Out}:
  match fuel:
    case 0n:
      {==}
    case 1n+(+f):
      {==}

def si.good.make(+fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +r: Nat,
  h: Cr.Cir.Expr, +f1: Cr.Cir.Expr, +f2: Cr.Cir.Expr, +f3: Cr.Cir.Expr, +st: Cr.Cir.State,
  +hs: {SI.GoodStmt(Cr.Cir.Stmt.make{r, h, f1, f2, f3}) == True{} : Bool}) ->
  {VM.StripOut(Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.make{r, h, f1, f2, f3}, st)) ==
    Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.make{r, h, f1, f2, f3}, VM.StripState(st)) : Cr.Cir.Out}:
  match h:
    case Cr.Cir.Expr.const{+v0}:
      +hs1 = K.bool.and_l(SI.ConstNR(Cr.Cir.Expr.const{v0}), VM.SafeExpr(f1) && (VM.SafeExpr(f2) && VM.SafeExpr(f3)), hs)
      +hsr = K.bool.and_r(SI.ConstNR(Cr.Cir.Expr.const{v0}), VM.SafeExpr(f1) && (VM.SafeExpr(f2) && VM.SafeExpr(f3)), hs)
      +hs2 = K.bool.and_l(VM.SafeExpr(f1), VM.SafeExpr(f2) && VM.SafeExpr(f3), hsr)
      +hsr2 = K.bool.and_r(VM.SafeExpr(f1), VM.SafeExpr(f2) && VM.SafeExpr(f3), hsr)
      +hs3 = K.bool.and_l(VM.SafeExpr(f2), VM.SafeExpr(f3), hsr2)
      +hs4 = K.bool.and_r(VM.SafeExpr(f2), VM.SafeExpr(f3), hsr2)
      +hnref : {U32.is_eq(U32.and(v0, 63), Mc.T.ref()) == False{} : Bool} =
        K.bool.not_t(U32.is_eq(U32.and(v0, 63), Mc.T.ref()),
          K.bool.and_l(Bool.not(U32.is_eq(U32.and(v0, 63), Mc.T.ref())), Bool.not(U32.is_eq(U32.and(v0, 63), Mc.K.free())), hs1))
      +hnfree = K.bool.not_t(U32.is_eq(U32.and(v0, 63), Mc.K.free()),
        K.bool.and_r(Bool.not(U32.is_eq(U32.and(v0, 63), Mc.T.ref())), Bool.not(U32.is_eq(U32.and(v0, 63), Mc.K.free())), hs1))
      +e1 = VM.vm.eval_safe(False{}, f1, st, hs2)
      +e2 = VM.vm.eval_safe(False{}, f2, st, hs3)
      +e3 = VM.vm.eval_safe(False{}, f3, st, hs4)
      +em = VM.vm.strip_exec_make(r, Some{v0}, Cr.Cir.eval.in(False{}, f1, st), Cr.Cir.eval.in(False{}, f2, st),
        Cr.Cir.eval.in(False{}, f3, st), st,
        w => e => (%VM.vm.some_inj(v0, w, e) : {U32.is_eq(U32.and(_, 63), Mc.T.ref()) == False{} : Bool}; hnref),
        w => e => (%VM.vm.some_inj(v0, w, e) : {U32.is_eq(U32.and(_, 63), Mc.K.free()) == False{} : Bool}; hnfree))
      +estrip2 : {Cr.Cir.exec.make(r, Some{v0}, Cr.Cir.eval.in(False{}, f1, st), Cr.Cir.eval.in(False{}, f2, st),
          Cr.Cir.eval.in(False{}, f3, st), VM.StripState(st)) ==
        Cr.Cir.exec.make(r, Some{v0}, Cr.Cir.eval.in(False{}, f1, VM.StripState(st)),
          Cr.Cir.eval.in(False{}, f2, VM.StripState(st)), Cr.Cir.eval.in(False{}, f3, VM.StripState(st)),
          VM.StripState(st)) : Cr.Cir.Out} =
        Equal.trans(Cr.Cir.Out,
          Cr.Cir.exec.make(r, Some{v0}, Cr.Cir.eval.in(False{}, f1, st), Cr.Cir.eval.in(False{}, f2, st),
            Cr.Cir.eval.in(False{}, f3, st), VM.StripState(st)),
          Cr.Cir.exec.make(r, Some{v0}, Cr.Cir.eval.in(False{}, f1, VM.StripState(st)), Cr.Cir.eval.in(False{}, f2, st),
            Cr.Cir.eval.in(False{}, f3, st), VM.StripState(st)),
          Cr.Cir.exec.make(r, Some{v0}, Cr.Cir.eval.in(False{}, f1, VM.StripState(st)),
            Cr.Cir.eval.in(False{}, f2, VM.StripState(st)), Cr.Cir.eval.in(False{}, f3, VM.StripState(st)),
            VM.StripState(st)),
          Equal.cong(Maybe<&2, U32>, Cr.Cir.Out,
            z => Cr.Cir.exec.make(r, Some{v0}, z, Cr.Cir.eval.in(False{}, f2, st), Cr.Cir.eval.in(False{}, f3, st), VM.StripState(st)),
            Cr.Cir.eval.in(False{}, f1, st), Cr.Cir.eval.in(False{}, f1, VM.StripState(st)), e1),
          Equal.trans(Cr.Cir.Out,
            Cr.Cir.exec.make(r, Some{v0}, Cr.Cir.eval.in(False{}, f1, VM.StripState(st)), Cr.Cir.eval.in(False{}, f2, st),
              Cr.Cir.eval.in(False{}, f3, st), VM.StripState(st)),
            Cr.Cir.exec.make(r, Some{v0}, Cr.Cir.eval.in(False{}, f1, VM.StripState(st)),
              Cr.Cir.eval.in(False{}, f2, VM.StripState(st)), Cr.Cir.eval.in(False{}, f3, st), VM.StripState(st)),
            Cr.Cir.exec.make(r, Some{v0}, Cr.Cir.eval.in(False{}, f1, VM.StripState(st)),
              Cr.Cir.eval.in(False{}, f2, VM.StripState(st)), Cr.Cir.eval.in(False{}, f3, VM.StripState(st)),
              VM.StripState(st)),
            Equal.cong(Maybe<&2, U32>, Cr.Cir.Out,
              z => Cr.Cir.exec.make(r, Some{v0}, Cr.Cir.eval.in(False{}, f1, VM.StripState(st)), z,
                Cr.Cir.eval.in(False{}, f3, st), VM.StripState(st)),
              Cr.Cir.eval.in(False{}, f2, st), Cr.Cir.eval.in(False{}, f2, VM.StripState(st)), e2),
            Equal.cong(Maybe<&2, U32>, Cr.Cir.Out,
              z => Cr.Cir.exec.make(r, Some{v0}, Cr.Cir.eval.in(False{}, f1, VM.StripState(st)),
                Cr.Cir.eval.in(False{}, f2, VM.StripState(st)), z, VM.StripState(st)),
              Cr.Cir.eval.in(False{}, f3, st), Cr.Cir.eval.in(False{}, f3, VM.StripState(st)), e3)))
      Equal.trans(Cr.Cir.Out,
        VM.StripOut(Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.make{r, Cr.Cir.Expr.const{v0}, f1, f2, f3}, st)),
        VM.StripOut(Cr.Cir.exec.make(r, Some{v0}, Cr.Cir.eval.in(False{}, f1, st), Cr.Cir.eval.in(False{}, f2, st),
          Cr.Cir.eval.in(False{}, f3, st), st)),
        Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.make{r, Cr.Cir.Expr.const{v0}, f1, f2, f3}, VM.StripState(st)),
        Equal.cong(Cr.Cir.Out, Cr.Cir.Out, z => VM.StripOut(z),
          Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.make{r, Cr.Cir.Expr.const{v0}, f1, f2, f3}, st),
          Cr.Cir.exec.make(r, Some{v0}, Cr.Cir.eval.in(False{}, f1, st), Cr.Cir.eval.in(False{}, f2, st),
            Cr.Cir.eval.in(False{}, f3, st), st),
          si.exec_go_make(fuel, funcs, r, v0, f1, f2, f3, st)),
        Equal.trans(Cr.Cir.Out,
          VM.StripOut(Cr.Cir.exec.make(r, Some{v0}, Cr.Cir.eval.in(False{}, f1, st), Cr.Cir.eval.in(False{}, f2, st),
            Cr.Cir.eval.in(False{}, f3, st), st)),
          Cr.Cir.exec.make(r, Some{v0}, Cr.Cir.eval.in(False{}, f1, VM.StripState(st)),
            Cr.Cir.eval.in(False{}, f2, VM.StripState(st)), Cr.Cir.eval.in(False{}, f3, VM.StripState(st)),
            VM.StripState(st)),
          Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.make{r, Cr.Cir.Expr.const{v0}, f1, f2, f3}, VM.StripState(st)),
          Equal.trans(Cr.Cir.Out,
            VM.StripOut(Cr.Cir.exec.make(r, Some{v0}, Cr.Cir.eval.in(False{}, f1, st), Cr.Cir.eval.in(False{}, f2, st),
              Cr.Cir.eval.in(False{}, f3, st), st)),
            Cr.Cir.exec.make(r, Some{v0}, Cr.Cir.eval.in(False{}, f1, st), Cr.Cir.eval.in(False{}, f2, st),
              Cr.Cir.eval.in(False{}, f3, st), VM.StripState(st)),
            Cr.Cir.exec.make(r, Some{v0}, Cr.Cir.eval.in(False{}, f1, VM.StripState(st)),
              Cr.Cir.eval.in(False{}, f2, VM.StripState(st)), Cr.Cir.eval.in(False{}, f3, VM.StripState(st)),
              VM.StripState(st)),
            em, estrip2),
          Equal.sym(Cr.Cir.Out,
            Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.make{r, Cr.Cir.Expr.const{v0}, f1, f2, f3}, VM.StripState(st)),
            Cr.Cir.exec.make(r, Some{v0}, Cr.Cir.eval.in(False{}, f1, VM.StripState(st)),
              Cr.Cir.eval.in(False{}, f2, VM.StripState(st)), Cr.Cir.eval.in(False{}, f3, VM.StripState(st)),
              VM.StripState(st)),
            si.exec_go_make(fuel, funcs, r, v0, f1, f2, f3, VM.StripState(st)))))
    case Cr.Cir.Expr.get{+rr}:
      +hbad : {False{} == True{} : Bool} =
        K.bool.and_l(SI.ConstNR(Cr.Cir.Expr.get{rr}), VM.SafeExpr(f1) && (VM.SafeExpr(f2) && VM.SafeExpr(f3)), hs)
      K.bool.ff({VM.StripOut(Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.make{r, Cr.Cir.Expr.get{rr}, f1, f2, f3}, st)) ==
        Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.make{r, Cr.Cir.Expr.get{rr}, f1, f2, f3}, VM.StripState(st)) : Cr.Cir.Out}, hbad)
    case Cr.Cir.Expr.op{+oo, +aa, +bb}:
      +hbad : {False{} == True{} : Bool} =
        K.bool.and_l(SI.ConstNR(Cr.Cir.Expr.op{oo, aa, bb}), VM.SafeExpr(f1) && (VM.SafeExpr(f2) && VM.SafeExpr(f3)), hs)
      K.bool.ff({VM.StripOut(Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.make{r, Cr.Cir.Expr.op{oo, aa, bb}, f1, f2, f3}, st)) ==
        Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.make{r, Cr.Cir.Expr.op{oo, aa, bb}, f1, f2, f3}, VM.StripState(st)) : Cr.Cir.Out}, hbad)
    case Cr.Cir.Expr.eqz{+aa}:
      +hbad : {False{} == True{} : Bool} =
        K.bool.and_l(SI.ConstNR(Cr.Cir.Expr.eqz{aa}), VM.SafeExpr(f1) && (VM.SafeExpr(f2) && VM.SafeExpr(f3)), hs)
      K.bool.ff({VM.StripOut(Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.make{r, Cr.Cir.Expr.eqz{aa}, f1, f2, f3}, st)) ==
        Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.make{r, Cr.Cir.Expr.eqz{aa}, f1, f2, f3}, VM.StripState(st)) : Cr.Cir.Out}, hbad)
    case Cr.Cir.Expr.field{+kk, +cc}:
      +hbad : {False{} == True{} : Bool} =
        K.bool.and_l(SI.ConstNR(Cr.Cir.Expr.field{kk, cc}), VM.SafeExpr(f1) && (VM.SafeExpr(f2) && VM.SafeExpr(f3)), hs)
      K.bool.ff({VM.StripOut(Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.make{r, Cr.Cir.Expr.field{kk, cc}, f1, f2, f3}, st)) ==
        Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.make{r, Cr.Cir.Expr.field{kk, cc}, f1, f2, f3}, VM.StripState(st)) : Cr.Cir.Out}, hbad)
    case Cr.Cir.Expr.byte{+ii}:
      +hbad : {False{} == True{} : Bool} =
        K.bool.and_l(SI.ConstNR(Cr.Cir.Expr.byte{ii}), VM.SafeExpr(f1) && (VM.SafeExpr(f2) && VM.SafeExpr(f3)), hs)
      K.bool.ff({VM.StripOut(Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.make{r, Cr.Cir.Expr.byte{ii}, f1, f2, f3}, st)) ==
        Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.make{r, Cr.Cir.Expr.byte{ii}, f1, f2, f3}, VM.StripState(st)) : Cr.Cir.Out}, hbad)
    case Cr.Cir.Expr.size{}:
      +hbad : {False{} == True{} : Bool} =
        K.bool.and_l(SI.ConstNR(Cr.Cir.Expr.size{}), VM.SafeExpr(f1) && (VM.SafeExpr(f2) && VM.SafeExpr(f3)), hs)
      K.bool.ff({VM.StripOut(Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.make{r, Cr.Cir.Expr.size{}, f1, f2, f3}, st)) ==
        Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.make{r, Cr.Cir.Expr.size{}, f1, f2, f3}, VM.StripState(st)) : Cr.Cir.Out}, hbad)

def si.good.comm(+fuel: Nat, s: Cr.Cir.Stmt, +funcs: List<&2, Cr.Cir.Func>, +st: Cr.Cir.State,
  +hs: {SI.GoodStmt(s) == True{} : Bool}) ->
  {VM.StripOut(Cr.Cir.exec.go(fuel, funcs, False{}, s, st)) ==
    Cr.Cir.exec.go(fuel, funcs, False{}, s, VM.StripState(st)) : Cr.Cir.Out}:
  match fuel s:
    case _ Cr.Cir.Stmt.nop{}:
      {==}
    case _ Cr.Cir.Stmt.set{+r, +e}:
      +ee = VM.vm.eval_safe(False{}, e, st, hs)
      Equal.trans(Cr.Cir.Out,
        VM.StripOut(Cr.Cir.exec.set(r, Cr.Cir.eval.in(False{}, e, st), st)),
        Cr.Cir.exec.set(r, Cr.Cir.eval.in(False{}, e, st), VM.StripState(st)),
        Cr.Cir.exec.set(r, Cr.Cir.eval.in(False{}, e, VM.StripState(st)), VM.StripState(st)),
        VM.vm.strip_exec_set(r, Cr.Cir.eval.in(False{}, e, st), st),
        Equal.cong(Maybe<&2, U32>, Cr.Cir.Out, z => Cr.Cir.exec.set(r, z, VM.StripState(st)),
          Cr.Cir.eval.in(False{}, e, st), Cr.Cir.eval.in(False{}, e, VM.StripState(st)), ee))
    case _ Cr.Cir.Stmt.make{+r, +h, +f1, +f2, +f3}:
      si.good.make(fuel, funcs, r, h, f1, f2, f3, st, hs)
    case _ Cr.Cir.Stmt.seq{+a, +b}:
      +ha = K.bool.and_l(SI.GoodStmt(a), SI.GoodStmt(b), hs)
      +hb = K.bool.and_r(SI.GoodStmt(a), SI.GoodStmt(b), hs)
      +ra = Cr.Cir.exec.go(fuel, funcs, False{}, a, st)
      +ea = si.good.comm(fuel, a, funcs, st, ha)
      Equal.trans(Cr.Cir.Out,
        VM.StripOut(Cr.Cir.exec.then(ra, t => Cr.Cir.exec.go(fuel, funcs, False{}, b, t))),
        Cr.Cir.exec.then(VM.StripOut(ra), t => Cr.Cir.exec.go(fuel, funcs, False{}, b, t)),
        Cr.Cir.exec.then(Cr.Cir.exec.go(fuel, funcs, False{}, a, VM.StripState(st)),
          t => Cr.Cir.exec.go(fuel, funcs, False{}, b, t)),
        VM.vm.strip_out_then(ra, _ => Unit, t => Cr.Cir.exec.go(fuel, funcs, False{}, b, t),
          t => Cr.Cir.exec.go(fuel, funcs, False{}, b, t), VM.vm.out_next_unit(ra),
          t => _ => si.good.comm(fuel, b, funcs, t, hb)),
        Equal.cong(Cr.Cir.Out, Cr.Cir.Out, z => Cr.Cir.exec.then(z, t => Cr.Cir.exec.go(fuel, funcs, False{}, b, t)),
          VM.StripOut(ra), Cr.Cir.exec.go(fuel, funcs, False{}, a, VM.StripState(st)), ea))
    case 0n Cr.Cir.Stmt.while{+c, +body}:
      {==}
    case 1n+(+f) Cr.Cir.Stmt.while{+c, +body}:
      +hc = K.bool.and_l(VM.SafeExpr(c), SI.GoodStmt(body), hs)
      +hbody = K.bool.and_r(VM.SafeExpr(c), SI.GoodStmt(body), hs)
      +ec = VM.vm.eval_safe(False{}, c, st, hc)
      +eb = si.good.comm(f, body, funcs, st, hbody)
      +rbody = Cr.Cir.exec.no_br(Cr.Cir.exec.go(f, funcs, False{}, body, st))
      +ebn = Equal.trans(Cr.Cir.Out, VM.StripOut(rbody),
        Cr.Cir.exec.no_br(VM.StripOut(Cr.Cir.exec.go(f, funcs, False{}, body, st))),
        Cr.Cir.exec.no_br(Cr.Cir.exec.go(f, funcs, False{}, body, VM.StripState(st))),
        VM.vm.strip_out_no_br(Cr.Cir.exec.go(f, funcs, False{}, body, st)),
        Equal.cong(Cr.Cir.Out, Cr.Cir.Out, z => Cr.Cir.exec.no_br(z),
          VM.StripOut(Cr.Cir.exec.go(f, funcs, False{}, body, st)), Cr.Cir.exec.go(f, funcs, False{}, body, VM.StripState(st)), eb))
      Equal.trans(Cr.Cir.Out,
        VM.StripOut(Cr.Cir.exec.if(Cr.Cir.eval.in(False{}, c, st),
          u => Cr.Cir.exec.then(rbody, t => Cr.Cir.exec.go(f, funcs, False{}, Cr.Cir.Stmt.while{c, body}, t)),
          u => Cr.Cir.Out.next{st})),
        Cr.Cir.exec.if(Cr.Cir.eval.in(False{}, c, st),
          u => Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(f, funcs, False{}, body, VM.StripState(st))),
            t => Cr.Cir.exec.go(f, funcs, False{}, Cr.Cir.Stmt.while{c, body}, t)),
          u => Cr.Cir.Out.next{VM.StripState(st)}),
        Cr.Cir.exec.if(Cr.Cir.eval.in(False{}, c, VM.StripState(st)),
          u => Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(f, funcs, False{}, body, VM.StripState(st))),
            t => Cr.Cir.exec.go(f, funcs, False{}, Cr.Cir.Stmt.while{c, body}, t)),
          u => Cr.Cir.Out.next{VM.StripState(st)}),
        VM.vm.strip_out_if(Cr.Cir.eval.in(False{}, c, st),
          u => Cr.Cir.exec.then(rbody, t => Cr.Cir.exec.go(f, funcs, False{}, Cr.Cir.Stmt.while{c, body}, t)),
          u => Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(f, funcs, False{}, body, VM.StripState(st))),
            t => Cr.Cir.exec.go(f, funcs, False{}, Cr.Cir.Stmt.while{c, body}, t)),
          u => Cr.Cir.Out.next{st}, u => Cr.Cir.Out.next{VM.StripState(st)},
          _ => _ => _ => Equal.trans(Cr.Cir.Out,
            VM.StripOut(Cr.Cir.exec.then(rbody, t => Cr.Cir.exec.go(f, funcs, False{}, Cr.Cir.Stmt.while{c, body}, t))),
            Cr.Cir.exec.then(VM.StripOut(rbody), t => Cr.Cir.exec.go(f, funcs, False{}, Cr.Cir.Stmt.while{c, body}, t)),
            Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(f, funcs, False{}, body, VM.StripState(st))),
              t => Cr.Cir.exec.go(f, funcs, False{}, Cr.Cir.Stmt.while{c, body}, t)),
            VM.vm.strip_out_then(rbody, _ => Unit,
              t => Cr.Cir.exec.go(f, funcs, False{}, Cr.Cir.Stmt.while{c, body}, t),
              t => Cr.Cir.exec.go(f, funcs, False{}, Cr.Cir.Stmt.while{c, body}, t),
              VM.vm.out_next_unit(rbody),
              t => _ => si.good.comm(f, Cr.Cir.Stmt.while{c, body}, funcs, t, hs)),
            Equal.cong(Cr.Cir.Out, Cr.Cir.Out, z => Cr.Cir.exec.then(z, t => Cr.Cir.exec.go(f, funcs, False{}, Cr.Cir.Stmt.while{c, body}, t)),
              VM.StripOut(rbody), Cr.Cir.exec.no_br(Cr.Cir.exec.go(f, funcs, False{}, body, VM.StripState(st))), ebn)),
          _ => _ => _ => {==}),
        Equal.cong(Maybe<&2, U32>, Cr.Cir.Out,
          z => Cr.Cir.exec.if(z,
            u => Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(f, funcs, False{}, body, VM.StripState(st))),
              t => Cr.Cir.exec.go(f, funcs, False{}, Cr.Cir.Stmt.while{c, body}, t)),
            u => Cr.Cir.Out.next{VM.StripState(st)}),
          Cr.Cir.eval.in(False{}, c, st), Cr.Cir.eval.in(False{}, c, VM.StripState(st)), ec))
    case _ Cr.Cir.Stmt.while{+c, +body}:
      +hbad : {False{} == True{} : Bool} = hs
      K.bool.ff({VM.StripOut(Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.while{c, body}, st)) ==
        Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.while{c, body}, VM.StripState(st)) : Cr.Cir.Out}, hbad)
    case _ Cr.Cir.Stmt.store{+kk, +cc, +vv}:
      +hbad : {False{} == True{} : Bool} = hs
      K.bool.ff({VM.StripOut(Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.store{kk, cc, vv}, st)) ==
        Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.store{kk, cc, vv}, VM.StripState(st)) : Cr.Cir.Out}, hbad)
    case _ Cr.Cir.Stmt.alloc{+rr}:
      +hbad : {False{} == True{} : Bool} = hs
      K.bool.ff({VM.StripOut(Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.alloc{rr}, st)) ==
        Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.alloc{rr}, VM.StripState(st)) : Cr.Cir.Out}, hbad)
    case _ Cr.Cir.Stmt.release{+cc}:
      +hbad : {False{} == True{} : Bool} = hs
      K.bool.ff({VM.StripOut(Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.release{cc}, st)) ==
        Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.release{cc}, VM.StripState(st)) : Cr.Cir.Out}, hbad)
    case _ Cr.Cir.Stmt.emit{+vv}:
      +hbad : {False{} == True{} : Bool} = hs
      K.bool.ff({VM.StripOut(Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.emit{vv}, st)) ==
        Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.emit{vv}, VM.StripState(st)) : Cr.Cir.Out}, hbad)
    case _ Cr.Cir.Stmt.if{+cc, +tt, +ee}:
      +hbad : {False{} == True{} : Bool} = hs
      K.bool.ff({VM.StripOut(Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.if{cc, tt, ee}, st)) ==
        Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.if{cc, tt, ee}, VM.StripState(st)) : Cr.Cir.Out}, hbad)
    case _ Cr.Cir.Stmt.br_table{+ee, +nn}:
      +hbad : {False{} == True{} : Bool} = hs
      K.bool.ff({VM.StripOut(Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.br_table{ee, nn}, st)) ==
        Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.br_table{ee, nn}, VM.StripState(st)) : Cr.Cir.Out}, hbad)
    case _ Cr.Cir.Stmt.arm{+ii, +bb, +rr}:
      +hbad : {False{} == True{} : Bool} = hs
      K.bool.ff({VM.StripOut(Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.arm{ii, bb, rr}, st)) ==
        Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.arm{ii, bb, rr}, VM.StripState(st)) : Cr.Cir.Out}, hbad)
    case _ Cr.Cir.Stmt.switch_end{+ii, +oo}:
      +hbad : {False{} == True{} : Bool} = hs
      K.bool.ff({VM.StripOut(Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.switch_end{ii, oo}, st)) ==
        Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.switch_end{ii, oo}, VM.StripState(st)) : Cr.Cir.Out}, hbad)
    case _ Cr.Cir.Stmt.call{+fn, +aa, +dd, +oz}:
      +hbad : {False{} == True{} : Bool} = hs
      K.bool.ff({VM.StripOut(Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.call{fn, aa, dd, oz}, st)) ==
        Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.call{fn, aa, dd, oz}, VM.StripState(st)) : Cr.Cir.Out}, hbad)
    case _ Cr.Cir.Stmt.halt{+ss}:
      +hbad : {False{} == True{} : Bool} = hs
      K.bool.ff({VM.StripOut(Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.halt{ss}, st)) ==
        Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.halt{ss}, VM.StripState(st)) : Cr.Cir.Out}, hbad)

def si.input.good() -> {SI.GoodStmt(Mc.M.input()) == True{} : Bool}:
  {==}

def si.input.comm(+fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +st: Cr.Cir.State) ->
  {VM.StripOut(Cr.Cir.exec.go(fuel, funcs, False{}, Mc.M.input(), st)) ==
    Cr.Cir.exec.go(fuel, funcs, False{}, Mc.M.input(), VM.StripState(st)) : Cr.Cir.Out}:
  si.good.comm(fuel, Mc.M.input(), funcs, st, si.input.good())

# --- VM MetaPrimOk from MetaLow ---

def si.metaprim.entry(+ds: List<&2, Bk.Def>, +meta: Mc.Img.Trie, +k: U32, +first: U32, t: Bk.Term,
  +hlow: SI.MetaLow(SI.prims(ds), meta)) ->
  {VM.MetaPrimOk.entry(I.Cx.of(ds, k, first), meta, t) == True{} : Bool}:
  match t:
    case Bk.Term.Ref{+nm}:
      +e = IP.img.u32.eq_of(U32.and(Mc.Img.trie.find(meta, nm), 255), Mc.Img.trie.find(SI.prims(ds), nm), si.metalow.at(SI.prims(ds), meta, hlow, nm))
      +raw = Mc.Img.prims(ds, Mc.Img.refs(Mc.Img.defs(ds, Mc.I.book()), Mc.Img.Trie.none{}))
      %Equal.sym(Mc.Img.Trie, raw, Hp.CgMeta.prims(ds), Equal.sym(Mc.Img.Trie, Hp.CgMeta.prims(ds), raw, Hp.CgMeta.prims.eq(ds))) :
        {U32.is_zero(U32.and(Mc.Img.trie.find(meta, nm), 255)) ||
          U32.is_eq(U32.and(Mc.Img.trie.find(meta, nm), 255), Mc.Img.trie.find(_, nm)) == True{} : Bool}
      K.bool.or_r(U32.is_zero(U32.and(Mc.Img.trie.find(meta, nm), 255)),
        U32.is_eq(U32.and(Mc.Img.trie.find(meta, nm), 255), Mc.Img.trie.find(SI.prims(ds), nm)), e)
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def si.metaprim.go(ts: List<&2, Bk.Term>, +ds: List<&2, Bk.Def>, +meta: Mc.Img.Trie, +k: U32, +first: U32,
  +hlow: SI.MetaLow(SI.prims(ds), meta)) ->
  {VM.MetaPrimOk.go(ts, I.Cx.of(ds, k, first), meta) == True{} : Bool}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      +he = si.metaprim.entry(ds, meta, k, first, t, hlow)
      +hr = si.metaprim.go(rest, ds, meta, k, first, hlow)
      K.bool.and_i(VM.MetaPrimOk.entry(I.Cx.of(ds, k, first), meta, t),
        VM.MetaPrimOk.go(rest, I.Cx.of(ds, k, first), meta), he, hr)

def si.metaprim.ok(+ds: List<&2, Bk.Def>, +k: U32, +first: U32) ->
  VM.MetaPrimOk(I.Cx.of(ds, k, first), SI.meta(ds)):
  si.metaprim.go(I.Cx.terms(ds), ds, SI.meta(ds), k, first, SI.meta_low.ok(ds))

def si.img_put_law() -> VM.ImgPutLaw():
  x => m => o => v => n => I.img.put(x, m, o, v, n)

def si.table.f3.low() -> {VM.vm.cells_f3_low(Mc.Img.table([])) == True{} : Bool}:
  {==}

# --- Length of Cx.pre / Cx.terms equals the image cells ---

def si.pre.tup.go(m: Maybe<&2, Cr.Cir.Cell>, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +acc: List<&2, Bk.Term>,
  ec: {List.length(&2, Bk.Term, I.Cx.pre(a, I.Cx.pre(b, acc))) ==
    IP.st.Fsz(a, IP.st.Fsz(b, List.length(&2, Bk.Term, acc))) : Nat}) ->
  {List.length(&2, Bk.Term, I.Cx.pre.tup(m, Bk.Term.Tup{q, a, b}, acc,
      ac => Con{Bk.Term.Tup{q, a, b}, I.Cx.pre(a, I.Cx.pre(b, ac))})) ==
    IP.st.Fsz.tup(m, List.length(&2, Bk.Term, acc),
      1n+IP.st.Fsz(a, IP.st.Fsz(b, List.length(&2, Bk.Term, acc)))) : Nat}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Bk.Term, I.Cx.pre(a, I.Cx.pre(b, acc))),
        IP.st.Fsz(a, IP.st.Fsz(b, List.length(&2, Bk.Term, acc))), ec)

def si.pre.len(t: Bk.Term, +acc: List<&2, Bk.Term>) ->
  {List.length(&2, Bk.Term, I.Cx.pre(t, acc)) == IP.st.Fsz(t, List.length(&2, Bk.Term, acc)) : Nat}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{+a, +b}:
      +ib = si.pre.len(b, acc)
      +ia = si.pre.len(a, I.Cx.pre(b, acc))
      +ec = Equal.trans(Nat, List.length(&2, Bk.Term, I.Cx.pre(a, I.Cx.pre(b, acc))),
        IP.st.Fsz(a, List.length(&2, Bk.Term, I.Cx.pre(b, acc))), IP.st.Fsz(a, IP.st.Fsz(b, List.length(&2, Bk.Term, acc))),
        ia, Equal.cong(Nat, Nat, z => IP.st.Fsz(a, z), List.length(&2, Bk.Term, I.Cx.pre(b, acc)),
          IP.st.Fsz(b, List.length(&2, Bk.Term, acc)), ib))
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Bk.Term, I.Cx.pre(a, I.Cx.pre(b, acc))),
        IP.st.Fsz(a, IP.st.Fsz(b, List.length(&2, Bk.Term, acc))), ec)
    case Bk.Term.Let{_, +a, +b}:
      +ib = si.pre.len(b, acc)
      +ia = si.pre.len(a, I.Cx.pre(b, acc))
      +ec = Equal.trans(Nat, List.length(&2, Bk.Term, I.Cx.pre(a, I.Cx.pre(b, acc))),
        IP.st.Fsz(a, List.length(&2, Bk.Term, I.Cx.pre(b, acc))), IP.st.Fsz(a, IP.st.Fsz(b, List.length(&2, Bk.Term, acc))),
        ia, Equal.cong(Nat, Nat, z => IP.st.Fsz(a, z), List.length(&2, Bk.Term, I.Cx.pre(b, acc)),
          IP.st.Fsz(b, List.length(&2, Bk.Term, acc)), ib))
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Bk.Term, I.Cx.pre(a, I.Cx.pre(b, acc))),
        IP.st.Fsz(a, IP.st.Fsz(b, List.length(&2, Bk.Term, acc))), ec)
    case Bk.Term.Typ{+a}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Bk.Term, I.Cx.pre(a, acc)),
        IP.st.Fsz(a, List.length(&2, Bk.Term, acc)), si.pre.len(a, acc))
    case Bk.Term.Min{+a, +b}:
      +ib = si.pre.len(b, acc)
      +ia = si.pre.len(a, I.Cx.pre(b, acc))
      +ec = Equal.trans(Nat, List.length(&2, Bk.Term, I.Cx.pre(a, I.Cx.pre(b, acc))),
        IP.st.Fsz(a, List.length(&2, Bk.Term, I.Cx.pre(b, acc))), IP.st.Fsz(a, IP.st.Fsz(b, List.length(&2, Bk.Term, acc))),
        ia, Equal.cong(Nat, Nat, z => IP.st.Fsz(a, z), List.length(&2, Bk.Term, I.Cx.pre(b, acc)),
          IP.st.Fsz(b, List.length(&2, Bk.Term, acc)), ib))
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Bk.Term, I.Cx.pre(a, I.Cx.pre(b, acc))),
        IP.st.Fsz(a, IP.st.Fsz(b, List.length(&2, Bk.Term, acc))), ec)
    case Bk.Term.All{_, +a, +b}:
      +ib = si.pre.len(b, acc)
      +ia = si.pre.len(a, I.Cx.pre(b, acc))
      +ec = Equal.trans(Nat, List.length(&2, Bk.Term, I.Cx.pre(a, I.Cx.pre(b, acc))),
        IP.st.Fsz(a, List.length(&2, Bk.Term, I.Cx.pre(b, acc))), IP.st.Fsz(a, IP.st.Fsz(b, List.length(&2, Bk.Term, acc))),
        ia, Equal.cong(Nat, Nat, z => IP.st.Fsz(a, z), List.length(&2, Bk.Term, I.Cx.pre(b, acc)),
          IP.st.Fsz(b, List.length(&2, Bk.Term, acc)), ib))
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Bk.Term, I.Cx.pre(a, I.Cx.pre(b, acc))),
        IP.st.Fsz(a, IP.st.Fsz(b, List.length(&2, Bk.Term, acc))), ec)
    case Bk.Term.Lam{_, +a}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Bk.Term, I.Cx.pre(a, acc)),
        IP.st.Fsz(a, List.length(&2, Bk.Term, acc)), si.pre.len(a, acc))
    case Bk.Term.App{_, +a, +b}:
      +ib = si.pre.len(b, acc)
      +ia = si.pre.len(a, I.Cx.pre(b, acc))
      +ec = Equal.trans(Nat, List.length(&2, Bk.Term, I.Cx.pre(a, I.Cx.pre(b, acc))),
        IP.st.Fsz(a, List.length(&2, Bk.Term, I.Cx.pre(b, acc))), IP.st.Fsz(a, IP.st.Fsz(b, List.length(&2, Bk.Term, acc))),
        ia, Equal.cong(Nat, Nat, z => IP.st.Fsz(a, z), List.length(&2, Bk.Term, I.Cx.pre(b, acc)),
          IP.st.Fsz(b, List.length(&2, Bk.Term, acc)), ib))
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Bk.Term, I.Cx.pre(a, I.Cx.pre(b, acc))),
        IP.st.Fsz(a, IP.st.Fsz(b, List.length(&2, Bk.Term, acc))), ec)
    case Bk.Term.Sig{_, +a, +b}:
      +ib = si.pre.len(b, acc)
      +ia = si.pre.len(a, I.Cx.pre(b, acc))
      +ec = Equal.trans(Nat, List.length(&2, Bk.Term, I.Cx.pre(a, I.Cx.pre(b, acc))),
        IP.st.Fsz(a, List.length(&2, Bk.Term, I.Cx.pre(b, acc))), IP.st.Fsz(a, IP.st.Fsz(b, List.length(&2, Bk.Term, acc))),
        ia, Equal.cong(Nat, Nat, z => IP.st.Fsz(a, z), List.length(&2, Bk.Term, I.Cx.pre(b, acc)),
          IP.st.Fsz(b, List.length(&2, Bk.Term, acc)), ib))
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Bk.Term, I.Cx.pre(a, I.Cx.pre(b, acc))),
        IP.st.Fsz(a, IP.st.Fsz(b, List.length(&2, Bk.Term, acc))), ec)
    case Bk.Term.Tup{+q, +a, +b}:
      +ib = si.pre.len(b, acc)
      +ia = si.pre.len(a, I.Cx.pre(b, acc))
      +ec = Equal.trans(Nat, List.length(&2, Bk.Term, I.Cx.pre(a, I.Cx.pre(b, acc))),
        IP.st.Fsz(a, List.length(&2, Bk.Term, I.Cx.pre(b, acc))), IP.st.Fsz(a, IP.st.Fsz(b, List.length(&2, Bk.Term, acc))),
        ia, Equal.cong(Nat, Nat, z => IP.st.Fsz(a, z), List.length(&2, Bk.Term, I.Cx.pre(b, acc)),
          IP.st.Fsz(b, List.length(&2, Bk.Term, acc)), ib))
      si.pre.tup.go(Mc.Img.fold(Bk.Term.Tup{q, a, b}), q, a, b, acc, ec)
    case Bk.Term.Prj{+a}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Bk.Term, I.Cx.pre(a, acc)),
        IP.st.Fsz(a, List.length(&2, Bk.Term, acc)), si.pre.len(a, acc))
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, +a, +b}:
      +ib = si.pre.len(b, acc)
      +ia = si.pre.len(a, I.Cx.pre(b, acc))
      +ec = Equal.trans(Nat, List.length(&2, Bk.Term, I.Cx.pre(a, I.Cx.pre(b, acc))),
        IP.st.Fsz(a, List.length(&2, Bk.Term, I.Cx.pre(b, acc))), IP.st.Fsz(a, IP.st.Fsz(b, List.length(&2, Bk.Term, acc))),
        ia, Equal.cong(Nat, Nat, z => IP.st.Fsz(a, z), List.length(&2, Bk.Term, I.Cx.pre(b, acc)),
          IP.st.Fsz(b, List.length(&2, Bk.Term, acc)), ib))
      Equal.cong(Nat, Nat, z => 1n+(1n+z), List.length(&2, Bk.Term, I.Cx.pre(a, I.Cx.pre(b, acc))),
        IP.st.Fsz(a, IP.st.Fsz(b, List.length(&2, Bk.Term, acc))), ec)
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +c}:
      +ic = si.pre.len(c, acc)
      +ib = si.pre.len(b, I.Cx.pre(c, acc))
      +ibc = Equal.trans(Nat, List.length(&2, Bk.Term, I.Cx.pre(b, I.Cx.pre(c, acc))),
        IP.st.Fsz(b, List.length(&2, Bk.Term, I.Cx.pre(c, acc))), IP.st.Fsz(b, IP.st.Fsz(c, List.length(&2, Bk.Term, acc))),
        ib, Equal.cong(Nat, Nat, z => IP.st.Fsz(b, z), List.length(&2, Bk.Term, I.Cx.pre(c, acc)),
          IP.st.Fsz(c, List.length(&2, Bk.Term, acc)), ic))
      +xacc : List<&2, Bk.Term> = Con{Bk.Term.Efq{}, I.Cx.pre(b, I.Cx.pre(c, acc))}
      +exw = Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Bk.Term, I.Cx.pre(b, I.Cx.pre(c, acc))),
        IP.st.Fsz(b, IP.st.Fsz(c, List.length(&2, Bk.Term, acc))), ibc)
      +ia = si.pre.len(a, xacc)
      +ea = Equal.trans(Nat, List.length(&2, Bk.Term, I.Cx.pre(a, xacc)),
        IP.st.Fsz(a, List.length(&2, Bk.Term, xacc)), IP.st.Fsz(a, 1n+IP.st.Fsz(b, IP.st.Fsz(c, List.length(&2, Bk.Term, acc)))),
        ia, Equal.cong(Nat, Nat, z => IP.st.Fsz(a, z), List.length(&2, Bk.Term, xacc),
          1n+IP.st.Fsz(b, IP.st.Fsz(c, List.length(&2, Bk.Term, acc))), exw))
      +e1 = Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Bk.Term, I.Cx.pre(a, xacc)),
        IP.st.Fsz(a, 1n+IP.st.Fsz(b, IP.st.Fsz(c, List.length(&2, Bk.Term, acc)))), ea)
      +es = Equal.sym(Nat, 1n+IP.st.Fsz(a, IP.st.Fsz(b, IP.st.Fsz(c, List.length(&2, Bk.Term, acc)))),
        IP.st.Fsz(a, 1n+IP.st.Fsz(b, IP.st.Fsz(c, List.length(&2, Bk.Term, acc)))),
        IP.st.Fsz.succ(a, IP.st.Fsz(b, IP.st.Fsz(c, List.length(&2, Bk.Term, acc)))))
      Equal.trans(Nat, 1n+List.length(&2, Bk.Term, I.Cx.pre(a, xacc)),
        1n+IP.st.Fsz(a, 1n+IP.st.Fsz(b, IP.st.Fsz(c, List.length(&2, Bk.Term, acc)))),
        1n+(1n+IP.st.Fsz(a, IP.st.Fsz(b, IP.st.Fsz(c, List.length(&2, Bk.Term, acc))))),
        e1, Equal.cong(Nat, Nat, z => 1n+z,
          IP.st.Fsz(a, 1n+IP.st.Fsz(b, IP.st.Fsz(c, List.length(&2, Bk.Term, acc)))),
          1n+IP.st.Fsz(a, IP.st.Fsz(b, IP.st.Fsz(c, List.length(&2, Bk.Term, acc)))), es))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+a, +b, +c}:
      +ic = si.pre.len(c, acc)
      +ib = si.pre.len(b, I.Cx.pre(c, acc))
      +ibc = Equal.trans(Nat, List.length(&2, Bk.Term, I.Cx.pre(b, I.Cx.pre(c, acc))),
        IP.st.Fsz(b, List.length(&2, Bk.Term, I.Cx.pre(c, acc))), IP.st.Fsz(b, IP.st.Fsz(c, List.length(&2, Bk.Term, acc))),
        ib, Equal.cong(Nat, Nat, z => IP.st.Fsz(b, z), List.length(&2, Bk.Term, I.Cx.pre(c, acc)),
          IP.st.Fsz(c, List.length(&2, Bk.Term, acc)), ic))
      +xacc : List<&2, Bk.Term> = Con{Bk.Term.Efq{}, I.Cx.pre(b, I.Cx.pre(c, acc))}
      +exw = Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Bk.Term, I.Cx.pre(b, I.Cx.pre(c, acc))),
        IP.st.Fsz(b, IP.st.Fsz(c, List.length(&2, Bk.Term, acc))), ibc)
      +ia = si.pre.len(a, xacc)
      +ea = Equal.trans(Nat, List.length(&2, Bk.Term, I.Cx.pre(a, xacc)),
        IP.st.Fsz(a, List.length(&2, Bk.Term, xacc)), IP.st.Fsz(a, 1n+IP.st.Fsz(b, IP.st.Fsz(c, List.length(&2, Bk.Term, acc)))),
        ia, Equal.cong(Nat, Nat, z => IP.st.Fsz(a, z), List.length(&2, Bk.Term, xacc),
          1n+IP.st.Fsz(b, IP.st.Fsz(c, List.length(&2, Bk.Term, acc))), exw))
      +e1 = Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Bk.Term, I.Cx.pre(a, xacc)),
        IP.st.Fsz(a, 1n+IP.st.Fsz(b, IP.st.Fsz(c, List.length(&2, Bk.Term, acc)))), ea)
      +es = Equal.sym(Nat, 1n+IP.st.Fsz(a, IP.st.Fsz(b, IP.st.Fsz(c, List.length(&2, Bk.Term, acc)))),
        IP.st.Fsz(a, 1n+IP.st.Fsz(b, IP.st.Fsz(c, List.length(&2, Bk.Term, acc)))),
        IP.st.Fsz.succ(a, IP.st.Fsz(b, IP.st.Fsz(c, List.length(&2, Bk.Term, acc)))))
      Equal.trans(Nat, 1n+List.length(&2, Bk.Term, I.Cx.pre(a, xacc)),
        1n+IP.st.Fsz(a, 1n+IP.st.Fsz(b, IP.st.Fsz(c, List.length(&2, Bk.Term, acc)))),
        1n+(1n+IP.st.Fsz(a, IP.st.Fsz(b, IP.st.Fsz(c, List.length(&2, Bk.Term, acc))))),
        e1, Equal.cong(Nat, Nat, z => 1n+z,
          IP.st.Fsz(a, 1n+IP.st.Fsz(b, IP.st.Fsz(c, List.length(&2, Bk.Term, acc)))),
          1n+IP.st.Fsz(a, IP.st.Fsz(b, IP.st.Fsz(c, List.length(&2, Bk.Term, acc)))), es))

def si.len.append(-A: Data, xs: List<&2, A>, +ys: List<&2, A>) ->
  {List.length(&2, A, List.append(&2, A, xs, ys)) == Nat.add(List.length(&2, A, xs), List.length(&2, A, ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      +ih = si.len.append(A, rest, ys)
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, A, List.append(&2, A, rest, ys)),
        Nat.add(List.length(&2, A, rest), List.length(&2, A, ys)), ih)

def si.len.rep(-A: Data, n: Nat, +v: A) -> {List.length(&2, A, List.replicate(A, n, v)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, A, List.replicate(A, p, v)), p, si.len.rep(A, p, v))

def si.bodies.len(ds: List<&2, Bk.Def>) ->
  {List.length(&2, Bk.Term, I.Cx.bodies(ds)) == IP.st.Fl(ds, 0n) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{_, _, +v, _}, +rest}:
      +ir = si.bodies.len(rest)
      +ip = si.pre.len(v, I.Cx.bodies(rest))
      Equal.trans(Nat, List.length(&2, Bk.Term, I.Cx.pre(v, I.Cx.bodies(rest))),
        IP.st.Fsz(v, List.length(&2, Bk.Term, I.Cx.bodies(rest))), IP.st.Fsz(v, IP.st.Fl(rest, 0n)),
        ip, Equal.cong(Nat, Nat, z => IP.st.Fsz(v, z), List.length(&2, Bk.Term, I.Cx.bodies(rest)), IP.st.Fl(rest, 0n), ir))

def si.terms.len(+ds: List<&2, Bk.Def>) ->
  {List.length(&2, Bk.Term, I.Cx.terms(ds)) == List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)) : Nat}:
  +rep25 = List.replicate(Bk.Term, 25n, Bk.Term.Efq{})
  +rep281 = List.replicate(Bk.Term, 281n, Bk.Term.Efq{})
  +tail = List.append(&2, Bk.Term, rep281, I.Cx.bodies(ds))
  +rest : List<&2, Bk.Term> = Con{Bk.Term.Ref{Pg.Program.name.main()}, tail}
  +e25 = si.len.rep(Bk.Term, 25n, Bk.Term.Efq{})
  +e281 = si.len.rep(Bk.Term, 281n, Bk.Term.Efq{})
  +et = si.len.append(Bk.Term, rep281, I.Cx.bodies(ds))
  +ea = si.len.append(Bk.Term, rep25, rest)
  +eb = si.bodies.len(ds)
  +et1 = Equal.trans(Nat, List.length(&2, Bk.Term, tail), Nat.add(List.length(&2, Bk.Term, rep281), List.length(&2, Bk.Term, I.Cx.bodies(ds))),
    Nat.add(281n, List.length(&2, Bk.Term, I.Cx.bodies(ds))), et,
    Equal.cong(Nat, Nat, z => Nat.add(z, List.length(&2, Bk.Term, I.Cx.bodies(ds))),
      List.length(&2, Bk.Term, rep281), 281n, e281))
  +s1 = Equal.trans(Nat, List.length(&2, Bk.Term, I.Cx.terms(ds)), Nat.add(List.length(&2, Bk.Term, rep25), List.length(&2, Bk.Term, rest)),
    Nat.add(25n, 1n+List.length(&2, Bk.Term, tail)), ea,
    Equal.cong(Nat, Nat, z => Nat.add(z, List.length(&2, Bk.Term, rest)),
      List.length(&2, Bk.Term, rep25), 25n, e25))
  +s2 = Equal.trans(Nat, List.length(&2, Bk.Term, I.Cx.terms(ds)),
    Nat.add(25n, 1n+List.length(&2, Bk.Term, tail)),
    Nat.add(25n, 1n+Nat.add(281n, List.length(&2, Bk.Term, I.Cx.bodies(ds)))), s1,
    Equal.cong(Nat, Nat, z => Nat.add(25n, 1n+z), List.length(&2, Bk.Term, tail),
      Nat.add(281n, List.length(&2, Bk.Term, I.Cx.bodies(ds))), et1))
  +s3 = Equal.trans(Nat, List.length(&2, Bk.Term, I.Cx.terms(ds)),
    Nat.add(25n, 1n+Nat.add(281n, List.length(&2, Bk.Term, I.Cx.bodies(ds)))),
    Nat.add(25n, 1n+Nat.add(281n, IP.st.Fl(ds, 0n))), s2,
    Equal.cong(Nat, Nat, z => Nat.add(25n, 1n+Nat.add(281n, z)),
      List.length(&2, Bk.Term, I.Cx.bodies(ds)), IP.st.Fl(ds, 0n), eb))
  Equal.trans(Nat, List.length(&2, Bk.Term, I.Cx.terms(ds)),
    Nat.add(307n, IP.st.Fl(ds, 0n)), List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), s3,
    Equal.sym(Nat, List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), Nat.add(307n, IP.st.Fl(ds, 0n)), IP.st.cells.len(ds)))

def si.terms.cells.len(+ds: List<&2, Bk.Def>, +meta: Mc.Img.Trie) ->
  {List.length(&2, Bk.Term, I.Cx.terms(ds)) == List.length(&2, Cr.Cir.Cell, SI.cells_of(ds, meta)) : Nat}:
  Equal.trans(Nat, List.length(&2, Bk.Term, I.Cx.terms(ds)), List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)),
    List.length(&2, Cr.Cir.Cell, SI.cells_of(ds, meta)), si.terms.len(ds),
    Equal.sym(Nat, List.length(&2, Cr.Cir.Cell, SI.cells_of(ds, meta)), List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)),
      SI.cells_of.len(ds, meta)))

# --- Initial RefMetaOk for the Codegen image ---

def si.nat.succ_ne_zero(n: Nat, +e: {1n+n == 0n : Nat}) -> Empty:
  K.bool.ff(Empty, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 1n+n, 0n, e))

def si.refmeta.tagcond(+x: Hp.Cx, +meta: Mc.Img.Trie, +m1: Cr.Cir.Cells, +c: U32,
  +c0: Cr.Cir.Cell, +c1: Cr.Cir.Cell, +k: List<&2, Word(8n)>, +tr: List<&2, Bk.Term>,
  hp: SI.CellPair<c0, c1, Con{Bk.Term.Ref{k}, tr}, meta>,
  +eget: {Cr.Cir.Cells.get(m1, c) == c1 : Cr.Cir.Cell}) ->
  {Bool.or(Bool.not(U32.is_eq(Hp.Tg(m1, c), Mc.T.ref())),
      SS.V.ref.meta(meta, Hp.Fd(3n, m1, c), k)) == True{} : Bool}:
  match hp:
    case SI.CellPair{+f0, +f1, +f2, +f3, +st, +rf}:
      +e0 : {Hp.Fd(0n, m1, c) == Cr.Cir.Cell.get(0n, c0) : U32} =
        Equal.trans(U32, Hp.Fd(0n, m1, c), Cr.Cir.Cell.get(0n, c1), Cr.Cir.Cell.get(0n, c0),
          Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m1, c), c1, eget), f0)
      +e3 : {Hp.Fd(3n, m1, c) == Cr.Cir.Cell.get(3n, c1) : U32} =
        Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(3n, z), Cr.Cir.Cells.get(m1, c), c1, eget)
      +etg : {Hp.Tg(m1, c) == U32.and(Cr.Cir.Cell.get(0n, c0), 63) : U32} =
        Equal.cong(U32, U32, z => U32.and(z, 63), Hp.Fd(0n, m1, c), Cr.Cir.Cell.get(0n, c0), e0)
      K.bool.case(U32.is_eq(Hp.Tg(m1, c), Mc.T.ref()),
        {Bool.or(Bool.not(U32.is_eq(Hp.Tg(m1, c), Mc.T.ref())),
          SS.V.ref.meta(meta, Hp.Fd(3n, m1, c), k)) == True{} : Bool},
        +ht => (
          +ht0 : {SI.cell.isref(c0) == True{} : Bool} =
            %etg : {U32.is_eq(_, Mc.T.ref()) == True{} : Bool}
            ht
          +hbm : {SI.mb.refmeta(meta, Cr.Cir.Cell.get(3n, c1), Some{Bk.Term.Ref{k}}) == True{} : Bool} =
            %ht0 :
              {Bool.or(Bool.not(_), SI.mb.refmeta(meta, Cr.Cir.Cell.get(3n, c1), Some{Bk.Term.Ref{k}})) == True{} : Bool}
            rf
          +hv : {SS.V.ref.meta(meta, Hp.Fd(3n, m1, c), k) == True{} : Bool} =
            Equal.trans(Bool, SS.V.ref.meta(meta, Hp.Fd(3n, m1, c), k),
              SS.V.ref.meta(meta, Cr.Cir.Cell.get(3n, c1), k), True{},
              Equal.cong(U32, Bool, z => SS.V.ref.meta(meta, z, k),
                Hp.Fd(3n, m1, c), Cr.Cir.Cell.get(3n, c1), e3), hbm)
          K.bool.or_r(Bool.not(U32.is_eq(Hp.Tg(m1, c), Mc.T.ref())),
            SS.V.ref.meta(meta, Hp.Fd(3n, m1, c), k), hv)),
        +hf => K.bool.or_l(Bool.not(U32.is_eq(Hp.Tg(m1, c), Mc.T.ref())),
          SS.V.ref.meta(meta, Hp.Fd(3n, m1, c), k),
          K.bool.not_f(U32.is_eq(Hp.Tg(m1, c), Mc.T.ref()), hf)))

def si.refmeta.hout.close(+c: U32,
  hout: Or(N.Le(1n+U32.to_nat(c), 283n), N.Le(308n, U32.to_nat(c)))) ->
  {(U32.is_le(c, 282) || U32.is_le(308, c)) == True{} : Bool}:
  match hout:
    case Inl{+hlt}:
      K.bool.or_l(U32.is_le(c, 282), U32.is_le(308, c),
        IP.st.le.to(c, 282, IP.img.nat.le_succ_inv(U32.to_nat(c), 282n, hlt)))
    case Inr{+hge}:
      K.bool.or_r(U32.is_le(c, 282), U32.is_le(308, c),
        IP.st.le.to(308, c, hge))

def si.refmeta.entry.go(+ds: List<&2, Bk.Def>, +k: U32, +first: U32, +meta: Mc.Img.Trie, +m1: Cr.Cir.Cells,
  +c: U32, +c0: Cr.Cir.Cell, +c1: Cr.Cir.Cell, t: Bk.Term, +tr: List<&2, Bk.Term>,
  +hp: SI.CellPair<c0, c1, Con{t, tr}, meta>,
  +eget: {Cr.Cir.Cells.get(m1, c) == c1 : Cr.Cir.Cell},
  +etm: {Hp.V.img.at(I.Cx.terms(ds), c) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {VM.RefMetaOk.entry(I.Cx.of(ds, k, first), meta, m1, c, t) == True{} : Bool}:
  match t:
    case Bk.Term.Ref{+nm}:
      +x = I.Cx.of(ds, k, first)
      si.u32.in_283_307(c, {VM.RefMetaOk.entry(x, meta, m1, c, Bk.Term.Ref{nm}) == True{} : Bool},
        hlo => hhi => Empty.absurd({VM.RefMetaOk.entry(x, meta, m1, c, Bk.Term.Ref{nm}) == True{} : Bool},
          si.terms.tbl_not_ref(ds, c, nm, hlo, hhi, etm)),
        hout => (
          +horb = si.refmeta.hout.close(c, hout)
          +htag = si.refmeta.tagcond(x, meta, m1, c, c0, c1, nm, tr, hp, eget)
          K.bool.or_r(Bool.not(Bool.not(U32.is_zero(c)) && U32.is_le(c, k)),
            (U32.is_le(c, 282) || U32.is_le(308, c)) &&
              (Bool.not(U32.is_eq(Hp.Tg(m1, c), Mc.T.ref())) ||
                SS.V.ref.meta(meta, Hp.Fd(3n, m1, c), nm)),
            K.bool.and_i(U32.is_le(c, 282) || U32.is_le(308, c),
              Bool.not(U32.is_eq(Hp.Tg(m1, c), Mc.T.ref())) || SS.V.ref.meta(meta, Hp.Fd(3n, m1, c), nm),
              horb, htag))))
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def si.listrel.refmeta.go(
  ts: List<&2, Bk.Term>, cs0: List<&2, Cr.Cir.Cell>, cs1: List<&2, Cr.Cir.Cell>,
  +meta: Mc.Img.Trie, +hlr: SI.ListRel(cs0, cs1, ts, meta),
  +ds: List<&2, Bk.Def>, +k: U32, +first: U32, +m1: Cr.Cir.Cells,
  +at: U32, +i: Nat, +ecat: {at == U32.inc(U32.from_nat(i)) : U32},
  +lay: IP.st.Lay(cs1, ts, m1, I.Cx.terms(ds), k, at),
  +hlen: {List.length(&2, Bk.Term, ts) == List.length(&2, Cr.Cir.Cell, cs1) : Nat}
) -> {VM.RefMetaOk.go(ts, I.Cx.of(ds, k, first), meta, m1, i) == True{} : Bool}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +tr}:
      match cs0 cs1:
        case Nil{} Nil{}:
          Empty.absurd({VM.RefMetaOk.go(Con{t, tr}, I.Cx.of(ds, k, first), meta, m1, i) == True{} : Bool},
            si.nat.succ_ne_zero(List.length(&2, Bk.Term, tr), hlen))
        case Con{c0, +r0} Con{c1, +r1}:
          match hlr:
            case SI.And{hp, +hrl}:
              (+ecell, q1) = lay
              (+etm_at, q2) = q1
              (_, lay1) = q2
              +c = U32.inc(U32.from_nat(i))
              +ecget : {Cr.Cir.Cells.get(m1, at) == Cr.Cir.Cells.get(m1, c) : Cr.Cir.Cell} =
                Equal.cong(U32, Cr.Cir.Cell, z => Cr.Cir.Cells.get(m1, z), at, c, ecat)
              +eget : {Cr.Cir.Cells.get(m1, c) == c1 : Cr.Cir.Cell} =
                Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m1, c), Cr.Cir.Cells.get(m1, at), c1,
                  Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(m1, at), Cr.Cir.Cells.get(m1, c), ecget), ecell)
              +etm_get : {Hp.V.img.at(I.Cx.terms(ds), at) == Hp.V.img.at(I.Cx.terms(ds), c) : Maybe<&2, Bk.Term>} =
                Equal.cong(U32, Maybe<&2, Bk.Term>, z => Hp.V.img.at(I.Cx.terms(ds), z), at, c, ecat)
              +etm : {Hp.V.img.at(I.Cx.terms(ds), c) == Some{t} : Maybe<&2, Bk.Term>} =
                Equal.trans(Maybe<&2, Bk.Term>, Hp.V.img.at(I.Cx.terms(ds), c),
                  Hp.V.img.at(I.Cx.terms(ds), at), Some{t},
                  Equal.sym(Maybe<&2, Bk.Term>, Hp.V.img.at(I.Cx.terms(ds), at), Hp.V.img.at(I.Cx.terms(ds), c), etm_get),
                  etm_at)
              +he = si.refmeta.entry.go(ds, k, first, meta, m1, c, c0, c1, t, tr, hp, eget, etm)
              +ecat1 : {U32.inc(at) == U32.inc(U32.from_nat(1n+i)) : U32} =
                Equal.cong(U32, U32, z => U32.inc(z), at, U32.inc(U32.from_nat(i)), ecat)
              +hlen1 : {List.length(&2, Bk.Term, tr) == List.length(&2, Cr.Cir.Cell, r1) : Nat} =
                IP.st.succ.inj(List.length(&2, Bk.Term, tr), List.length(&2, Cr.Cir.Cell, r1), hlen)
              +hr = si.listrel.refmeta.go(tr, r0, r1, meta, hrl, ds, k, first, m1,
                U32.inc(at), 1n+i, ecat1, lay1, hlen1)
              K.bool.and_i(VM.RefMetaOk.entry(I.Cx.of(ds, k, first), meta, m1, c, t),
                VM.RefMetaOk.go(tr, I.Cx.of(ds, k, first), meta, m1, 1n+i), he, hr)
        case Nil{} Con{_, _}:
          Empty.absurd({VM.RefMetaOk.go(Con{t, tr}, I.Cx.of(ds, k, first), meta, m1, i) == True{} : Bool}, hlr)
        case Con{_, _} Nil{}:
          Empty.absurd({VM.RefMetaOk.go(Con{t, tr}, I.Cx.of(ds, k, first), meta, m1, i) == True{} : Bool}, hlr)

def si.tbl_f3_low.of_table(es: List<&2, Cr.Cir.Cell>, +m: Cr.Cir.Cells, +at: U32,
  +hlow: {VM.vm.cells_f3_low(es) == True{} : Bool},
  +ht: {Hp.ImgOK.table(es, m, at) == True{} : Bool}) ->
  {VM.TblF3Low(List.length(&2, Cr.Cir.Cell, es), at, m) == True{} : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{Cr.Cir.Cell{_, +a, +b, +c}, +rest}:
      +hl1 = K.bool.and_l(U32.is_eq(U32.and(c, 255), c), VM.vm.cells_f3_low(rest), hlow)
      +hl2 = K.bool.and_r(U32.is_eq(U32.and(c, 255), c), VM.vm.cells_f3_low(rest), hlow)
      +h123 = K.bool.and_l(U32.is_eq(Hp.Fd(1n, m, at), a) && U32.is_eq(Hp.Fd(2n, m, at), b) && U32.is_eq(Hp.Fd(3n, m, at), c),
        Hp.ImgOK.table(rest, m, U32.inc(at)), ht)
      +hrest = K.bool.and_r(U32.is_eq(Hp.Fd(1n, m, at), a) && U32.is_eq(Hp.Fd(2n, m, at), b) && U32.is_eq(Hp.Fd(3n, m, at), c),
        Hp.ImgOK.table(rest, m, U32.inc(at)), ht)
      +h3 = K.bool.and_r(U32.is_eq(Hp.Fd(1n, m, at), a) && U32.is_eq(Hp.Fd(2n, m, at), b), U32.is_eq(Hp.Fd(3n, m, at), c), h123)
      +h12 = K.bool.and_l(U32.is_eq(Hp.Fd(1n, m, at), a) && U32.is_eq(Hp.Fd(2n, m, at), b), U32.is_eq(Hp.Fd(3n, m, at), c), h123)
      +e3 = VM.vm.u32_eq_ok(Hp.Fd(3n, m, at), c, h3)
      +g1 : {U32.is_eq(U32.and(Hp.Fd(3n, m, at), 255), Hp.Fd(3n, m, at)) == True{} : Bool} =
        %Equal.sym(U32, Hp.Fd(3n, m, at), c, e3) : {U32.is_eq(U32.and(_, 255), _) == True{} : Bool}
        hl1
      K.bool.and_i(U32.is_eq(U32.and(Hp.Fd(3n, m, at), 255), Hp.Fd(3n, m, at)),
        VM.TblF3Low(List.length(&2, Cr.Cir.Cell, rest), U32.inc(at), m),
        g1, si.tbl_f3_low.of_table(rest, m, U32.inc(at), hl2, hrest))

def si.refmeta.meta.start(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +k: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +ek1: {k == Cr.Wasm.encode.len(Cr.Cir.Cell, SI.cells_of(ds, SI.meta(ds))) : U32}
) -> VM.RefMetaOk(I.Cx.of(ds, k, first), SI.meta(ds),
  Cr.Cir.load(SI.cells_of(ds, SI.meta(ds)), 1, Cr.Cir.Cells.none{})):
  +ek = Equal.trans(U32, k, Cr.Wasm.encode.len(Cr.Cir.Cell, SI.cells_of(ds, SI.meta(ds))),
    Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)), ek1, SI.cells_of.encode_len(ds, SI.meta(ds)))
  +m1 = Cr.Cir.load(SI.cells_of(ds, SI.meta(ds)), 1, Cr.Cir.Cells.none{})
  +hlr = SI.cells_of.list_rel(ds, SI.meta(ds), SI.meta_low.ok(ds))
  +lay = si.lay.cells_of(p, ds, SI.meta(ds), k, rd, small, ek)
  +hlen = si.terms.cells.len(ds, SI.meta(ds))
  +hgo = si.listrel.refmeta.go(I.Cx.terms(ds), Mc.Img.cells(ds), SI.cells_of(ds, SI.meta(ds)),
    SI.meta(ds), hlr, ds, k, first, m1, 1, 0n, {==}, lay, hlen)
  +h307n = si.ref_cells.h307(p, ds, SI.meta(ds), k, rd, small, ek)
  +h307 = IP.st.le.to(307, k, h307n)
  +htbl = si.tbl_f3_low.of_table(Mc.Img.table([]), m1, Mc.I.table(), si.table.f3.low(),
    si.cells_of.table_ok(p, ds, SI.meta(ds), k, rd, small, ek))
  K.bool.and_i(U32.is_le(307, k) && VM.TblF3Low(25n, Mc.I.table(), m1),
    VM.RefMetaOk.go(I.Cx.terms(ds), I.Cx.of(ds, k, first), SI.meta(ds), m1, 0n),
    K.bool.and_i(U32.is_le(307, k), VM.TblF3Low(25n, Mc.I.table(), m1), h307, htbl), hgo)

def si.refmeta.start(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>,
  +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +s: {I.Start(CS.Result.cells(Cg.Cg.compile(ds)), i, m, k, len, pg, lim, first) == True{} : Bool}
) -> VM.RefMetaOk(I.Cx.of(ds, k, first), SI.meta(ds),
  Cr.Cir.load(CS.Result.cells(Cg.Cg.compile(ds)), 1, Cr.Cir.Cells.none{})):
  +ec = SI.compile.cells_eq(ds)
  +ek0 = MeP.mb.start.k(CS.Result.cells(Cg.Cg.compile(ds)), i, m, k, len, pg, lim, first, s)
  +ek1 = Equal.cong(List<&2, Cr.Cir.Cell>, U32, z => Cr.Wasm.encode.len(Cr.Cir.Cell, z),
    CS.Result.cells(Cg.Cg.compile(ds)), SI.cells_of(ds, SI.meta(ds)), ec)
  +ek = Equal.trans(U32, k, Cr.Wasm.encode.len(Cr.Cir.Cell, CS.Result.cells(Cg.Cg.compile(ds))),
    Cr.Wasm.encode.len(Cr.Cir.Cell, SI.cells_of(ds, SI.meta(ds))), ek0, ek1)
  +href = si.refmeta.meta.start(p, ds, k, first, rd, small, ek)
  +em = Equal.cong(List<&2, Cr.Cir.Cell>, Cr.Cir.Cells,
    z => Cr.Cir.load(z, 1, Cr.Cir.Cells.none{}), CS.Result.cells(Cg.Cg.compile(ds)),
    SI.cells_of(ds, SI.meta(ds)), ec)
  %Equal.sym(Cr.Cir.Cells, Cr.Cir.load(CS.Result.cells(Cg.Cg.compile(ds)), 1, Cr.Cir.Cells.none{}),
    Cr.Cir.load(SI.cells_of(ds, SI.meta(ds)), 1, Cr.Cir.Cells.none{}), em) : VM.RefMetaOk(I.Cx.of(ds, k, first), SI.meta(ds), _)
  href

# --- RefMetaOk and safe-state preservation for M.input ---

def SI.SafeRefB(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State) -> Bool:
  VM.RefMetaOkB(x, meta, Lg.St.cells(st)) &&
    U32.is_lt(Hp.Cx.im(x), Lg.St.next(st)) && U32.is_zero(Lg.St.free(st))

def si.safe.rm(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State,
  +h: {SI.SafeRefB(x, meta, st) == True{} : Bool}) ->
  {VM.RefMetaOkB(x, meta, Lg.St.cells(st)) == True{} : Bool}:
  +h12 = K.bool.and_l(VM.RefMetaOkB(x, meta, Lg.St.cells(st)) && U32.is_lt(Hp.Cx.im(x), Lg.St.next(st)),
    U32.is_zero(Lg.St.free(st)), h)
  K.bool.and_l(VM.RefMetaOkB(x, meta, Lg.St.cells(st)), U32.is_lt(Hp.Cx.im(x), Lg.St.next(st)), h12)

def si.safe.hnext(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State,
  +h: {SI.SafeRefB(x, meta, st) == True{} : Bool}) ->
  {U32.is_lt(Hp.Cx.im(x), Lg.St.next(st)) == True{} : Bool}:
  +h12 = K.bool.and_l(VM.RefMetaOkB(x, meta, Lg.St.cells(st)) && U32.is_lt(Hp.Cx.im(x), Lg.St.next(st)),
    U32.is_zero(Lg.St.free(st)), h)
  K.bool.and_r(VM.RefMetaOkB(x, meta, Lg.St.cells(st)), U32.is_lt(Hp.Cx.im(x), Lg.St.next(st)), h12)

def si.safe.hfree(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State,
  +h: {SI.SafeRefB(x, meta, st) == True{} : Bool}) ->
  {U32.is_zero(Lg.St.free(st)) == True{} : Bool}:
  K.bool.and_r(VM.RefMetaOkB(x, meta, Lg.St.cells(st)) && U32.is_lt(Hp.Cx.im(x), Lg.St.next(st)),
    U32.is_zero(Lg.St.free(st)), h)

def si.safe.of(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State,
  +hrm: {VM.RefMetaOkB(x, meta, Lg.St.cells(st)) == True{} : Bool},
  +hn: {U32.is_lt(Hp.Cx.im(x), Lg.St.next(st)) == True{} : Bool},
  +hf: {U32.is_zero(Lg.St.free(st)) == True{} : Bool}) ->
  {SI.SafeRefB(x, meta, st) == True{} : Bool}:
  K.bool.and_i(VM.RefMetaOkB(x, meta, Lg.St.cells(st)) && U32.is_lt(Hp.Cx.im(x), Lg.St.next(st)),
    U32.is_zero(Lg.St.free(st)),
    K.bool.and_i(VM.RefMetaOkB(x, meta, Lg.St.cells(st)), U32.is_lt(Hp.Cx.im(x), Lg.St.next(st)), hrm, hn), hf)

def si.out_inv_mono(o: Cr.Cir.Out, -Q1: Cr.Cir.State -> Type, -Q2: Cr.Cir.State -> Type,
  h: VM.OutInv(o, Q1), f: @+s:Cr.Cir.State -> Q1(s) -> Q2(s)) -> VM.OutInv(o, Q2):
  match o:
    case Cr.Cir.Out.next{+st}:
      f(st, h)
    case Cr.Cir.Out.br{_, +st}:
      f(st, h)
    case Cr.Cir.Out.halt{_, +st}:
      f(st, h)
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      Unit{}

def si.set.of_safe(rg1: Maybe<&2, List<&2, U32>>, st: Cr.Cir.State, +x: Hp.Cx, +meta: Mc.Img.Trie,
  +h: {SI.SafeRefB(x, meta, st) == True{} : Bool}) ->
  VM.OutInv(Cr.Cir.exec.set.of(rg1, st), z => {SI.SafeRefB(x, meta, z) == True{} : Bool}):
  match rg1:
    case Some{+rg2}:
      match st:
        case Cr.Cir.State{+rg0, +cl, +fr, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
          h
    case None{}:
      Unit{}

def si.set.safe(st: Cr.Cir.State, +r: Nat, +v: U32, +x: Hp.Cx, +meta: Mc.Img.Trie,
  +h: {SI.SafeRefB(x, meta, st) == True{} : Bool}) ->
  VM.OutInv(Cr.Cir.exec.set(r, Some{v}, st), z => {SI.SafeRefB(x, meta, z) == True{} : Bool}):
  match st:
    case Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      si.set.of_safe(Cr.Cir.regs.set(rg, r, v),
        Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}, x, meta, h)

def si.set_mb_safe(v: Maybe<&2, U32>, st: Cr.Cir.State, +r: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie,
  +h: {SI.SafeRefB(x, meta, st) == True{} : Bool}) ->
  VM.OutInv(Cr.Cir.exec.set(r, v, st), z => {SI.SafeRefB(x, meta, z) == True{} : Bool}):
  match v:
    case Some{+val}:
      si.set.safe(st, r, val, x, meta, h)
    case None{}:
      Unit{}

def si.bump_of_safe(pages: Maybe<&2, U32>, st: Cr.Cir.State, +r: Nat, +cell: Cr.Cir.Cell, +next: U32,
  +x: Hp.Cx, +meta: Mc.Img.Trie,
  +rm: {VM.RefMetaOkB(x, meta, Lg.St.cells(st)) == True{} : Bool},
  +himn: {U32.is_lt(Hp.Cx.im(x), next) == True{} : Bool},
  +hbound: {U32.is_lt(next, 268435456) == True{} : Bool}) ->
  VM.OutInv(Cr.Cir.exec.bump.of(r, cell, next, st, pages), z => {SI.SafeRefB(x, meta, z) == True{} : Bool}):
  match pages:
    case Some{+p}:
      match st:
        case Cr.Cir.State{+rg0, +cl0, +fr0, +nx0, +fi, +im, +pg0, +lm0, +in0, +ou, +on}:
          +rm2 = VM.vm.ref_meta.agree(x, meta, cl0, Cr.Cir.Cells.set(cl0, next, cell), rm,
            si.img_put_law()(x, cl0, next, cell, himn))
          +himN = IP.img.u32.lt_le(Hp.Cx.im(x), next, himn)
          +einc = HpV.view.u32.inc_exact(next, 268435456, hbound)
          +hle1 = N.le_succ(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(next), himN)
          +hle2 = N.le_rw_r(1n+U32.to_nat(Hp.Cx.im(x)), 1n+U32.to_nat(next), U32.to_nat(U32.inc(next)),
            Equal.sym(Nat, U32.to_nat(U32.inc(next)), 1n+U32.to_nat(next), einc), hle1)
          +hnext = HpV.view.u32.of_nat_lt(Hp.Cx.im(x), U32.inc(next), hle2)
          +hfree : {U32.is_zero(0) == True{} : Bool} = {==}
          +st2 : Cr.Cir.State = Cr.Cir.State{rg0, Cr.Cir.Cells.set(cl0, next, cell), 0, U32.inc(next), fi, im, p, lm0, in0, ou, on}
          +h2 = si.safe.of(x, meta, st2, rm2, hnext, hfree)
          si.set.safe(st2, r, next, x, meta, h2)
    case None{}:
      Unit{}

def si.bump_safe(ok: Bool, st: Cr.Cir.State, +r: Nat, +cell: Cr.Cir.Cell, +x: Hp.Cx, +meta: Mc.Img.Trie,
  +h: {SI.SafeRefB(x, meta, st) == True{} : Bool}) ->
  VM.OutInv(Cr.Cir.exec.bump(ok, r, cell, st), z => {SI.SafeRefB(x, meta, z) == True{} : Bool}):
  match ok st:
    case True{} Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      +rm = si.safe.rm(x, meta, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}, h)
      +himn = si.safe.hnext(x, meta, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}, h)
      K.bool.case(U32.is_lt(nx, 268435456),
        VM.OutInv(Cr.Cir.exec.bump.if(U32.is_lt(nx, 268435456), r, cell, nx, pg, lm,
          Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}), z => {SI.SafeRefB(x, meta, z) == True{} : Bool}),
        +hb =>
          %Equal.sym(Bool, U32.is_lt(nx, 268435456), True{}, hb) :
            VM.OutInv(Cr.Cir.exec.bump.if(_, r, cell, nx, pg, lm,
              Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}), z => {SI.SafeRefB(x, meta, z) == True{} : Bool})
          si.bump_of_safe(Cr.Cir.room(U32.add(Cr.Cir.at(nx), 15), pg, lm),
            Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}, r, cell, nx, x, meta, rm, himn, hb),
        +hf =>
          %Equal.sym(Bool, U32.is_lt(nx, 268435456), False{}, hf) :
            VM.OutInv(Cr.Cir.exec.bump.if(_, r, cell, nx, pg, lm,
              Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}), z => {SI.SafeRefB(x, meta, z) == True{} : Bool})
          Unit{})
    case False{} _:
      Unit{}

def si.make_safe(m0: Maybe<&2, U32>, m1: Maybe<&2, U32>, m2: Maybe<&2, U32>, m3: Maybe<&2, U32>,
  st: Cr.Cir.State, +r: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie,
  +h: {SI.SafeRefB(x, meta, st) == True{} : Bool}) ->
  VM.OutInv(Cr.Cir.exec.make(r, m0, m1, m2, m3, st), z => {SI.SafeRefB(x, meta, z) == True{} : Bool}):
  match m0 m1 m2 m3 st:
    case Some{+v0} Some{+v1} Some{+v2} Some{+v3}
      Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      +cell : Cr.Cir.Cell = Cr.Cir.Cell{v0, v1, v2, v3}
      K.bool.case(U32.is_zero(fr),
        VM.OutInv(Cr.Cir.exec.take(U32.is_zero(fr), r, cell, Some{cell},
          Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}), z => {SI.SafeRefB(x, meta, z) == True{} : Bool}),
        +hz =>
          %Equal.sym(Bool, U32.is_zero(fr), True{}, hz) :
            VM.OutInv(Cr.Cir.exec.take(_, r, cell, Some{cell},
              Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}), z => {SI.SafeRefB(x, meta, z) == True{} : Bool})
          si.bump_safe(U32.is_zero(on) && Bool.not(U32.is_zero(nx)),
            Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}, r, cell, x, meta, h),
        +hf => (
          +hfree = si.safe.hfree(x, meta, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}, h)
          Empty.absurd(VM.OutInv(Cr.Cir.exec.take(U32.is_zero(fr), r, cell, Some{cell},
            Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}), z => {SI.SafeRefB(x, meta, z) == True{} : Bool}),
            K.bool.ff(Empty, Equal.trans(Bool, False{}, U32.is_zero(fr), True{},
              Equal.sym(Bool, U32.is_zero(fr), False{}, hf), hfree)))))
    case Some{_} Some{_} Some{_} None{} _:
      Unit{}
    case Some{_} Some{_} None{} _ _:
      Unit{}
    case Some{_} None{} _ _ _:
      Unit{}
    case None{} _ _ _ _:
      Unit{}

def si.exec_go_make_eq(+fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +r: Nat,
  +h: Cr.Cir.Expr, +f1: Cr.Cir.Expr, +f2: Cr.Cir.Expr, +f3: Cr.Cir.Expr, +st: Cr.Cir.State) ->
  {Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.make{r, h, f1, f2, f3}, st) ==
    Cr.Cir.exec.make(r, Cr.Cir.eval.in(False{}, h, st), Cr.Cir.eval.in(False{}, f1, st),
      Cr.Cir.eval.in(False{}, f2, st), Cr.Cir.eval.in(False{}, f3, st), st) : Cr.Cir.Out}:
  match fuel:
    case 0n:
      {==}
    case 1n+(+f):
      {==}

def si.good.rinv(+fuel: Nat, s: Cr.Cir.Stmt, +funcs: List<&2, Cr.Cir.Func>, +st: Cr.Cir.State,
  +x: Hp.Cx, +meta: Mc.Img.Trie,
  +hs: {SI.GoodStmt(s) == True{} : Bool}, +h: {SI.SafeRefB(x, meta, st) == True{} : Bool}) ->
  VM.OutInv(Cr.Cir.exec.go(fuel, funcs, False{}, s, st), z => {SI.SafeRefB(x, meta, z) == True{} : Bool}):
  match fuel s:
    case _ Cr.Cir.Stmt.nop{}:
      h
    case _ Cr.Cir.Stmt.set{+r, +e}:
      si.set_mb_safe(Cr.Cir.eval.in(False{}, e, st), st, r, x, meta, h)
    case _ Cr.Cir.Stmt.make{+r, +hex, +f1, +f2, +f3}:
      +eg = si.exec_go_make_eq(fuel, funcs, r, hex, f1, f2, f3, st)
      %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.make{r, hex, f1, f2, f3}, st),
        Cr.Cir.exec.make(r, Cr.Cir.eval.in(False{}, hex, st), Cr.Cir.eval.in(False{}, f1, st),
          Cr.Cir.eval.in(False{}, f2, st), Cr.Cir.eval.in(False{}, f3, st), st), eg) :
        VM.OutInv(Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.make{r, hex, f1, f2, f3}, st),
          z => {SI.SafeRefB(x, meta, z) == True{} : Bool})
      si.make_safe(Cr.Cir.eval.in(False{}, hex, st), Cr.Cir.eval.in(False{}, f1, st),
        Cr.Cir.eval.in(False{}, f2, st), Cr.Cir.eval.in(False{}, f3, st), st, r, x, meta, h)
    case _ Cr.Cir.Stmt.seq{+a, +b}:
      +ha = K.bool.and_l(SI.GoodStmt(a), SI.GoodStmt(b), hs)
      +hb = K.bool.and_r(SI.GoodStmt(a), SI.GoodStmt(b), hs)
      VM.vm.out_inv_then(Cr.Cir.exec.go(fuel, funcs, False{}, a, st),
        z => {SI.SafeRefB(x, meta, z) == True{} : Bool},
        t => Cr.Cir.exec.go(fuel, funcs, False{}, b, t),
        si.good.rinv(fuel, a, funcs, st, x, meta, ha, h),
        t => ht => si.good.rinv(fuel, b, funcs, t, x, meta, hb, ht))
    case 0n Cr.Cir.Stmt.while{+c, +body}:
      Unit{}
    case 1n+(+f) Cr.Cir.Stmt.while{+c, +body}:
      +hc = K.bool.and_l(VM.SafeExpr(c), SI.GoodStmt(body), hs)
      +hbody = K.bool.and_r(VM.SafeExpr(c), SI.GoodStmt(body), hs)
      +rbody = Cr.Cir.exec.no_br(Cr.Cir.exec.go(f, funcs, False{}, body, st))
      VM.vm.out_inv_if(Cr.Cir.eval.in(False{}, c, st),
        z => {SI.SafeRefB(x, meta, z) == True{} : Bool},
        u => Cr.Cir.exec.then(rbody, t => Cr.Cir.exec.go(f, funcs, False{}, Cr.Cir.Stmt.while{c, body}, t)),
        u => Cr.Cir.Out.next{st},
        _ => _ => _ => VM.vm.out_inv_then(rbody,
          z => {SI.SafeRefB(x, meta, z) == True{} : Bool},
          t => Cr.Cir.exec.go(f, funcs, False{}, Cr.Cir.Stmt.while{c, body}, t),
          VM.vm.out_inv_no_br(Cr.Cir.exec.go(f, funcs, False{}, body, st),
            z => {SI.SafeRefB(x, meta, z) == True{} : Bool},
            si.good.rinv(f, body, funcs, st, x, meta, hbody, h)),
          t => ht => si.good.rinv(f, Cr.Cir.Stmt.while{c, body}, funcs, t, x, meta, hs, ht)),
        _ => _ => _ => h)
    case _ Cr.Cir.Stmt.store{+kk, +cc, +vv}:
      +hbad : {False{} == True{} : Bool} = hs
      K.bool.ff(VM.OutInv(Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.store{kk, cc, vv}, st),
        z => {SI.SafeRefB(x, meta, z) == True{} : Bool}), hbad)
    case _ Cr.Cir.Stmt.alloc{+rr}:
      +hbad : {False{} == True{} : Bool} = hs
      K.bool.ff(VM.OutInv(Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.alloc{rr}, st),
        z => {SI.SafeRefB(x, meta, z) == True{} : Bool}), hbad)
    case _ Cr.Cir.Stmt.release{+cc}:
      +hbad : {False{} == True{} : Bool} = hs
      K.bool.ff(VM.OutInv(Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.release{cc}, st),
        z => {SI.SafeRefB(x, meta, z) == True{} : Bool}), hbad)
    case _ Cr.Cir.Stmt.emit{+vv}:
      +hbad : {False{} == True{} : Bool} = hs
      K.bool.ff(VM.OutInv(Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.emit{vv}, st),
        z => {SI.SafeRefB(x, meta, z) == True{} : Bool}), hbad)
    case _ Cr.Cir.Stmt.if{+cc, +tt, +ee}:
      +hbad : {False{} == True{} : Bool} = hs
      K.bool.ff(VM.OutInv(Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.if{cc, tt, ee}, st),
        z => {SI.SafeRefB(x, meta, z) == True{} : Bool}), hbad)
    case _ Cr.Cir.Stmt.br_table{+ee, +nn}:
      +hbad : {False{} == True{} : Bool} = hs
      K.bool.ff(VM.OutInv(Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.br_table{ee, nn}, st),
        z => {SI.SafeRefB(x, meta, z) == True{} : Bool}), hbad)
    case _ Cr.Cir.Stmt.arm{+ii, +bb, +rr}:
      +hbad : {False{} == True{} : Bool} = hs
      K.bool.ff(VM.OutInv(Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.arm{ii, bb, rr}, st),
        z => {SI.SafeRefB(x, meta, z) == True{} : Bool}), hbad)
    case _ Cr.Cir.Stmt.switch_end{+ii, +oo}:
      +hbad : {False{} == True{} : Bool} = hs
      K.bool.ff(VM.OutInv(Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.switch_end{ii, oo}, st),
        z => {SI.SafeRefB(x, meta, z) == True{} : Bool}), hbad)
    case _ Cr.Cir.Stmt.call{+fn, +aa, +dd, +oz}:
      +hbad : {False{} == True{} : Bool} = hs
      K.bool.ff(VM.OutInv(Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.call{fn, aa, dd, oz}, st),
        z => {SI.SafeRefB(x, meta, z) == True{} : Bool}), hbad)
    case _ Cr.Cir.Stmt.halt{+ss}:
      +hbad : {False{} == True{} : Bool} = hs
      K.bool.ff(VM.OutInv(Cr.Cir.exec.go(fuel, funcs, False{}, Cr.Cir.Stmt.halt{ss}, st),
        z => {SI.SafeRefB(x, meta, z) == True{} : Bool}), hbad)

def si.input.rinv(+fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +st: Cr.Cir.State,
  +ds: List<&2, Bk.Def>, +k: U32, +first: U32,
  +h: {SI.SafeRefB(I.Cx.of(ds, k, first), SI.meta(ds), st) == True{} : Bool}) ->
  VM.OutInv(Cr.Cir.exec.go(fuel, funcs, False{}, Mc.M.input(), st),
    z => {SI.SafeRefB(I.Cx.of(ds, k, first), SI.meta(ds), z) == True{} : Bool}):
  si.good.rinv(fuel, Mc.M.input(), funcs, st, I.Cx.of(ds, k, first), SI.meta(ds), si.input.good(), h)

def si.input.rinv_next(+fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +st: Cr.Cir.State,
  +ds: List<&2, Bk.Def>, +k: U32, +first: U32,
  +h: {SI.SafeRefB(I.Cx.of(ds, k, first), SI.meta(ds), st) == True{} : Bool}) ->
  VM.OutNext(Cr.Cir.exec.go(fuel, funcs, False{}, Mc.M.input(), st),
    z => VM.RefMetaOk(I.Cx.of(ds, k, first), SI.meta(ds), Lg.St.cells(z))):
  +o = Cr.Cir.exec.go(fuel, funcs, False{}, Mc.M.input(), st)
  h1 = si.input.rinv(fuel, funcs, st, ds, k, first, h)
  h2 = si.out_inv_mono(o,
    z => {SI.SafeRefB(I.Cx.of(ds, k, first), SI.meta(ds), z) == True{} : Bool},
    z => VM.RefMetaOk(I.Cx.of(ds, k, first), SI.meta(ds), Lg.St.cells(z)),
    h1, z => hz => si.safe.rm(I.Cx.of(ds, k, first), SI.meta(ds), z, hz))
  VM.vm.out_inv_to_next(o, z => VM.RefMetaOk(I.Cx.of(ds, k, first), SI.meta(ds), Lg.St.cells(z)), h2)

def si.firstbounds.lt(+k: U32, +first: U32,
  fb: {U32.is_lt(k, first) == True{} : Bool} & {U32.is_le(first, 268435456) == True{} : Bool}) ->
  {U32.is_lt(k, first) == True{} : Bool}:
  match fb:
    case (+hkf, +hf28):
      hkf

def si.input.safe_start(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>,
  +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +s: {I.Start(CS.Result.cells(Cg.Cg.compile(ds)), i, m, k, len, pg, lim, first) == True{} : Bool}
) -> {SI.SafeRefB(I.Cx.of(ds, k, first), SI.meta(ds),
      I.St0(Mc.Mach.regs(), CS.Result.cells(Cg.Cg.compile(ds)), first, k, pg, lim, i)) == True{} : Bool}:
  +x = I.Cx.of(ds, k, first)
  +st0 = I.St0(Mc.Mach.regs(), CS.Result.cells(Cg.Cg.compile(ds)), first, k, pg, lim, i)
  +rm = si.refmeta.start(p, ds, i, m, k, len, pg, lim, first, rd, small, s)
  +ec = SI.compile.cells_eq(ds)
  +s1 : {I.Start(SI.cells_of(ds, SI.meta(ds)), i, m, k, len, pg, lim, first) == True{} : Bool} =
    (%ec : {I.Start(_, i, m, k, len, pg, lim, first) == True{} : Bool}; s)
  +s0 : {I.Start(Mc.Img.cells(ds), i, m, k, len, pg, lim, first) == True{} : Bool} =
    (%SI.start.equiv(ds, SI.meta(ds), i, m, k, len, pg, lim, first) :
      {_ == True{} : Bool}; s1)
  fb = RI.in.start_first_bounds(p, ds, i, m, k, len, pg, lim, first, rd, small, s0)
  +hkf = si.firstbounds.lt(k, first, fb)
  +hfree : {U32.is_zero(0) == True{} : Bool} = {==}
  si.safe.of(x, SI.meta(ds), st0, rm, hkf, hfree)

# (image) the image facts that the VM invariant gives: the image is cg, Mach.regs registers
def si.minv.fix(+x: Hp.Cx, +sts: Cr.Cir.State, s: A.AS, +h: {R.MInv(x, sts, s) == True{} : Bool}) ->
  {Hp.Fix(x, sts) == True{} : Bool}:
  match s:
    case A.AS{+ret, +t, +fs}:
      +L = Hp.V.Live(sts)
      +rs : List<&2, Hp.Rt> = [Hp.Rt{Lg.St.reg(sts, Mc.R.focus()), 0n, t}]
      +h2 = K.bool.and_r(R.MInv.mode(sts, ret), Hp.H(x, sts, L, rs, fs, []), h)
      +q1 = Hp.Room(x, sts, L)
      +q2 = Hp.Cnt(Lg.St.cells(sts), L, rs)
      +q3 = Hp.Clo(x, sts, L)
      +q4 = Hp.Rts(rs, x, sts)
      +q5 = Hp.Frs(fs, x, sts)
      +q6 = Hp.Chs([], x, sts)
      +q7 = Hp.Cov(x, sts, L, rs, fs, [])
      +hroom = K.bool.and_l(q1, q2, K.bool.and_l(q1 && q2, q3, K.bool.and_l(q1 && q2 && q3, q4,
        K.bool.and_l(q1 && q2 && q3 && q4, q5, K.bool.and_l(q1 && q2 && q3 && q4 && q5, q6,
          K.bool.and_l(q1 && q2 && q3 && q4 && q5 && q6, q7, h2))))))
      K.bool.and_r(Hp.Part(x, sts, L), Hp.Fix(x, sts), hroom)

def si.fix.img(+x: Hp.Cx, +sts: Cr.Cir.State, +hfix: {Hp.Fix(x, sts) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(sts)) == True{} : Bool}:
  +f1 = Hp.ImgOK(x, Lg.St.cells(sts))
  +f2 = U32.is_eq(Hp.Cx.im(x), Lg.St.image(sts))
  +f3 = U32.is_eq(Hp.Cx.fi(x), Lg.St.first(sts))
  +f4 = U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x))
  +f5 = U32.is_le(Hp.Cx.fi(x), Lg.St.next(sts))
  +f6 = U32.is_le(Lg.St.next(sts), 268435456)
  +f7 = Nat.is_eq(Lg.St.nregs(sts), Mc.Mach.regs())
  +f8 = U32.is_zero(Lg.St.outn(sts))
  +f9 = Hp.V.no_out(Lg.St.out(sts))
  +f10 = U32.is_zero(Lg.St.free(sts)) || Cr.Cir.is_cell(Lg.St.free(sts), Lg.St.image(sts), Lg.St.first(sts), Lg.St.next(sts))
  K.bool.and_l(f1, f2, K.bool.and_l(f1 && f2, f3, K.bool.and_l(f1 && f2 && f3, f4, K.bool.and_l(f1 && f2 && f3 && f4, f5,
    K.bool.and_l(f1 && f2 && f3 && f4 && f5, f6, K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6, f7,
      K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7, f8, K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7 && f8, f9,
        K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7 && f8 && f9, f10, hfix)))))))))

def si.fix.nregs(+x: Hp.Cx, +sts: Cr.Cir.State, +hfix: {Hp.Fix(x, sts) == True{} : Bool}) ->
  {Nat.is_eq(Lg.St.nregs(sts), Mc.Mach.regs()) == True{} : Bool}:
  +f1 = Hp.ImgOK(x, Lg.St.cells(sts))
  +f2 = U32.is_eq(Hp.Cx.im(x), Lg.St.image(sts))
  +f3 = U32.is_eq(Hp.Cx.fi(x), Lg.St.first(sts))
  +f4 = U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x))
  +f5 = U32.is_le(Hp.Cx.fi(x), Lg.St.next(sts))
  +f6 = U32.is_le(Lg.St.next(sts), 268435456)
  +f7 = Nat.is_eq(Lg.St.nregs(sts), Mc.Mach.regs())
  +f8 = U32.is_zero(Lg.St.outn(sts))
  +f9 = Hp.V.no_out(Lg.St.out(sts))
  +f10 = U32.is_zero(Lg.St.free(sts)) || Cr.Cir.is_cell(Lg.St.free(sts), Lg.St.image(sts), Lg.St.first(sts), Lg.St.next(sts))
  K.bool.and_r(f1 && f2 && f3 && f4 && f5 && f6, f7,
    K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7, f8, K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7 && f8, f9,
      K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7 && f8 && f9, f10, hfix))))

# on a real state st whose strip holds the VM invariant, and whose Ref cells carry CgMeta: the image is cg
def si.cg.of_strip_minv(+x: Hp.Cx, +st: Cr.Cir.State, s: A.AS,
  +h: {R.MInv(x, VM.StripState(st), s) == True{} : Bool},
  +rm: VM.RefMetaOk(x, Hp.CgMeta(Hp.Cx.ds(x)), Lg.St.cells(st))) ->
  {Hp.ImgOK.cg(x, Lg.St.cells(st)) && Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) == True{} : Bool}:
  +hfix = si.minv.fix(x, VM.StripState(st), s, h)
  +m = Lg.St.cells(st)
  +ec = VM.vm.strip_st_cells(Lg.St.regs(st), st)
  +es = VM.vm.strip_state_eq(st)
  +himg0 = si.fix.img(x, VM.StripState(st), hfix)
  +himg1 = {(%es : {Hp.ImgOK(x, Lg.St.cells(_)) == True{} : Bool}; himg0) :
    {Hp.ImgOK(x, Lg.St.cells(VM.StripStateRegs(Lg.St.regs(st), st))) == True{} : Bool}}
  +himg = {(%ec : {Hp.ImgOK(x, _) == True{} : Bool}; himg1) : {Hp.ImgOK(x, VM.StripCells(m)) == True{} : Bool}}
  +hlow = IP.img.cg.low_of_strip(x, m, VM.StripCells(m), IP.img.cg.of_imgok(x, VM.StripCells(m), himg), VM.vm.strip_sr(x, m))
  +hnr = {(%VM.vm.strip_state_nregs(st) : {Nat.is_eq(_, Mc.Mach.regs()) == True{} : Bool}; si.fix.nregs(x, VM.StripState(st), hfix)) :
    {Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) == True{} : Bool}}
  K.bool.and_i(Hp.ImgOK.cg(x, m), Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), si.cg.of_rm(x, m, hlow, rm), hnr)

# --- Input post -> CgIn and the two Codegen input obligations ---

# the image facts on the real state: the image is cg, Mach.regs registers
def SI.CgIn.img(+x: Hp.Cx, +st: Cr.Cir.State) -> Bool:
  Hp.ImgOK.cg(x, Lg.St.cells(st)) && Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs())

def SI.CgIn(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +k: U32, +first: U32, +st: Cr.Cir.State) -> Bool:
  VM.CgMInv(I.Cx.of(ds, k, first), SI.meta(ds), R.Mode0(st), A.AS{False{}, Pg.Program.start(i), []}) &&
    Nat.is_eq(R.Stat(R.Mode0(st)), 0n) && U32.is_zero(Lg.St.free(st)) && SI.CgIn.img(I.Cx.of(ds, k, first), R.Mode0(st))

def si.cgin.of_after(+x: Hp.Cx, +i: List<&2, Word(8n)>,
  st: Cr.Cir.State,
  hconj: RI.in.Post(x, i, VM.StripState(st)) &
    VM.RefMetaOk(x, Hp.CgMeta(Hp.Cx.ds(x)), Lg.St.cells(st))) ->
  {VM.CgMInv(x, Hp.CgMeta(Hp.Cx.ds(x)), R.Mode0(st), A.AS{False{}, Pg.Program.start(i), []}) &&
    Nat.is_eq(R.Stat(R.Mode0(st)), 0n) && U32.is_zero(Lg.St.free(st)) && SI.CgIn.img(x, R.Mode0(st)) == True{} : Bool}:
  match st hconj:
    case Cr.Cir.State{+rs, +cells, +free, +next, +first0, +img, +pages, +lim, +input, +out, +outn} Tuple{hp0, +rm}:
      +meta = Hp.CgMeta(Hp.Cx.ds(x))
      +s : Cr.Cir.State = Cr.Cir.State{rs, cells, free, next, first0, img, pages, lim, input, out, outn}
      +s0 : A.AS = A.AS{False{}, Pg.Program.start(i), []}
      +inv = R.MInv(x, VM.StripState(R.Mode0(s)), s0)
      +stat = Nat.is_eq(R.Stat(R.Mode0(VM.StripState(s))), 0n)
      +fr = U32.is_zero(free)
      +hp : {inv && stat && fr == True{} : Bool} = hp0
      +h12 = K.bool.and_l(inv && stat, fr, hp)
      +hcg = VM.vm.cgminv.from_minv(x, meta, R.Mode0(s), s0, rm, K.bool.and_l(inv, stat, h12))
      +hstat : {Nat.is_eq(R.Stat(R.Mode0(s)), 0n) == True{} : Bool} =
        %VM.vm.strip_state_stat(R.Mode0(s)) : {Nat.is_eq(_, 0n) == True{} : Bool}
        K.bool.and_r(inv, stat, h12)
      +cg = VM.CgMInv(x, meta, R.Mode0(s), s0)
      +ok = Nat.is_eq(R.Stat(R.Mode0(s)), 0n)
      +himg = si.cg.of_strip_minv(x, R.Mode0(s), s0, K.bool.and_l(inv, stat, h12), rm)
      # the goal's free-register fact reads Lg.St.free(s): stated so, the result matches it as written
      +frs = U32.is_zero(Lg.St.free(s))
      +hfr : {frs == True{} : Bool} = K.bool.and_r(inv && stat, fr, hp)
      K.bool.and_i(cg && ok && frs, SI.CgIn.img(x, R.Mode0(s)),
        K.bool.and_i(cg && ok, frs, K.bool.and_i(cg, ok, hcg, hstat), hfr), himg)

# the meta of a compiled book, as the statements about a Cx name it
def si.meta.cx(+ds: List<&2, Bk.Def>, +k: U32, +first: U32) ->
  {SI.meta(ds) == Hp.CgMeta(Hp.Cx.ds(I.Cx.of(ds, k, first))) : Mc.Img.Trie}:
  {==}

# Tot.with is Tot.go outside a function: this states it at an abstract statement, so a caller
# never converts its own statement (Mc.M.input() unfolded on both sides)
def si.tot.with_of_go(+funcs: List<&2, Cr.Cir.Func>, s: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  t: Lg.Tot.go(funcs, False{}, s, st, b, Q, H)) -> Lg.Tot.with(funcs, s, st, b, Q, H):
  t

# R.input.spec's run, moved to the codegen's start state, at abstract funcs and
# states (on the codegen's funcs a conversion would unfold Cg.compile)
def si.input.go_of(+funcs: List<&2, Cr.Cir.Func>, +st0: Cr.Cir.State, +hVMSt: Cr.Cir.State, +b: Nat, +x: Hp.Cx,
  +i: List<&2, Word(8n)>, +estrip: {VM.StripState(st0) == hVMSt : Cr.Cir.State},
  h: Lg.Tot.with(funcs, Mc.M.input(), hVMSt, b,
    st => {R.MInv(x, R.Mode0(st), A.AS{False{}, Pg.Program.start(i), []}) &&
      Nat.is_eq(R.Stat(R.Mode0(st)), 0n) && U32.is_zero(Lg.St.free(st)) == True{} : Bool}, Lg.No)) ->
  Lg.Tot.go(funcs, False{}, Mc.M.input(), VM.StripState(st0), b, z => RI.in.Post(x, i, z), Lg.No):
  %Equal.sym(Cr.Cir.State, VM.StripState(st0), hVMSt, estrip) :
    Lg.Tot.go(funcs, False{}, Mc.M.input(), _, b, z => RI.in.Post(x, i, z), Lg.No)
  h

# a run's halt judgment Lg.No, read through StripState, is Lg.No (at abstract
# funcs and states)
def si.tot.no_strip(+funcs: List<&2, Cr.Cir.Func>, s: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type,
  h: Lg.Tot.go(funcs, False{}, s, st, b, Q, k => st2 => Lg.No(k, VM.StripState(st2)))) -> Lg.Tot.go(funcs, False{}, s, st, b, Q, Lg.No):
  h

def cg.input.spec(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>,
  +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +s: {I.Start(CS.Result.cells(Cg.Cg.compile(ds)), i, m, k, len, pg, lim, first) == True{} : Bool}
) -> Lg.Tot.with(CS.Result.funcs(Cg.Cg.compile(ds)), Mc.M.input(),
  I.St0(Mc.Mach.regs(), CS.Result.cells(Cg.Cg.compile(ds)), first, k, pg, lim, i),
  R.Input.budget(first, i), st => {SI.CgIn(ds, i, k, first, st) == True{} : Bool}, Lg.No):
  +x = I.Cx.of(ds, k, first)
  +meta = SI.meta(ds)
  +funcs = CS.Result.funcs(Cg.Cg.compile(ds))
  +st0 = I.St0(Mc.Mach.regs(), CS.Result.cells(Cg.Cg.compile(ds)), first, k, pg, lim, i)
  +ec = SI.compile.cells_eq(ds)
  +s1 : {I.Start(SI.cells_of(ds, SI.meta(ds)), i, m, k, len, pg, lim, first) == True{} : Bool} =
    (%ec : {I.Start(_, i, m, k, len, pg, lim, first) == True{} : Bool}; s)
  +s0 : {I.Start(Mc.Img.cells(ds), i, m, k, len, pg, lim, first) == True{} : Bool} =
    (%SI.start.equiv(ds, SI.meta(ds), i, m, k, len, pg, lim, first) :
      {_ == True{} : Bool}; s1)
  +hVMSt = I.St0(Mc.Mach.regs(), Mc.Img.cells(ds), first, k, pg, lim, i)
  hVMtot = R.input.spec(funcs, p, ds, i, m, k, len, pg, lim, first, rd, small, s0)
  +estrip = SI.strip_state.start(p, ds, i, m, k, len, pg, lim, first, rd, small, s)
  -P = {z => RI.in.Post(x, i, z) : Cr.Cir.State -> Type}
  ht0 : Lg.Tot.go(funcs, False{}, Mc.M.input(), VM.StripState(st0), R.Input.budget(first, i), P, Lg.No) =
    si.input.go_of(funcs, st0, hVMSt, R.Input.budget(first, i), x, i, estrip, hVMtot)
  -Q = {z => VM.RefMetaOk(x, meta, Lg.St.cells(z)) : Cr.Cir.State -> Type}
  hQ = VM.vm.tot_lift_strip(funcs, False{}, Mc.M.input(), st0, R.Input.budget(first, i), P, Q, Lg.No,
    ht0, f => si.input.comm(f, funcs, st0),
    f => si.input.rinv_next(f, funcs, st0, ds, k, first,
      si.input.safe_start(p, ds, i, m, k, len, pg, lim, first, rd, small, s)))
  -Q1 = {z => P(VM.StripState(z)) & Q(z) : Cr.Cir.State -> Type}
  -Q2 = {z => {SI.CgIn(ds, i, k, first, z) == True{} : Bool} : Cr.Cir.State -> Type}
  si.tot.with_of_go(funcs, Mc.M.input(), st0, R.Input.budget(first, i), Q2, Lg.No,
    VM.vm.tot_mono(funcs, False{}, Mc.M.input(), st0, R.Input.budget(first, i), Q1, Q2, Lg.No,
      si.tot.no_strip(funcs, Mc.M.input(), st0, R.Input.budget(first, i), Q1, hQ),
      z => hz => si.cgin.of_after(x, i, z,
        {(%si.meta.cx(ds, k, first) : RI.in.Post(x, i, VM.StripState(z)) & VM.RefMetaOk(x, _, Lg.St.cells(z)); hz) :
          RI.in.Post(x, i, VM.StripState(z)) & VM.RefMetaOk(x, Hp.CgMeta(Hp.Cx.ds(x)), Lg.St.cells(z))})))

# the input run e on st0, moved to the stripped state hVMSt, at abstract funcs and
# states (on the codegen's funcs a conversion would unfold Cg.compile)
def si.input.strip_exec(+f: Nat, +funcs: List<&2, Cr.Cir.Func>, +st0: Cr.Cir.State, +st: Cr.Cir.State, +hVMSt: Cr.Cir.State,
  +e: {Cr.Cir.exec.with(f, funcs, Mc.M.input(), st0) == Cr.Cir.Out.next{st} : Cr.Cir.Out},
  +estrip: {VM.StripState(st0) == hVMSt : Cr.Cir.State}) ->
  {Cr.Cir.exec.with(f, funcs, Mc.M.input(), hVMSt) == Cr.Cir.Out.next{VM.StripState(st)} : Cr.Cir.Out}:
  +hcomm = si.input.comm(f, funcs, st0)
  +e_strip_out = Equal.cong(Cr.Cir.Out, Cr.Cir.Out, VM.StripOut,
    Cr.Cir.exec.go(f, funcs, False{}, Mc.M.input(), st0), Cr.Cir.Out.next{st},
    e)
  +e_at_strip0 : {Cr.Cir.exec.go(f, funcs, False{}, Mc.M.input(), VM.StripState(st0)) ==
      Cr.Cir.Out.next{VM.StripState(st)} : Cr.Cir.Out} =
    Equal.trans(Cr.Cir.Out, Cr.Cir.exec.go(f, funcs, False{}, Mc.M.input(), VM.StripState(st0)),
      VM.StripOut(Cr.Cir.exec.go(f, funcs, False{}, Mc.M.input(), st0)), Cr.Cir.Out.next{VM.StripState(st)},
      Equal.sym(Cr.Cir.Out, VM.StripOut(Cr.Cir.exec.go(f, funcs, False{}, Mc.M.input(), st0)),
        Cr.Cir.exec.go(f, funcs, False{}, Mc.M.input(), VM.StripState(st0)), hcomm),
      e_strip_out)
  +eVM : {Cr.Cir.exec.go(f, funcs, False{}, Mc.M.input(), hVMSt) ==
      Cr.Cir.Out.next{VM.StripState(st)} : Cr.Cir.Out} =
    Equal.trans(Cr.Cir.Out, Cr.Cir.exec.go(f, funcs, False{}, Mc.M.input(), hVMSt),
      Cr.Cir.exec.go(f, funcs, False{}, Mc.M.input(), VM.StripState(st0)), Cr.Cir.Out.next{VM.StripState(st)},
      Equal.sym(Cr.Cir.Out,
        Cr.Cir.exec.go(f, funcs, False{}, Mc.M.input(), VM.StripState(st0)),
        Cr.Cir.exec.go(f, funcs, False{}, Mc.M.input(), hVMSt),
        Equal.cong(Cr.Cir.State, Cr.Cir.Out, z => Cr.Cir.exec.go(f, funcs, False{}, Mc.M.input(), z),
          VM.StripState(st0), hVMSt, estrip)),
      e_at_strip0)
  eVM

def cg.input.mem(
  +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>,
  +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32, +n: Nat,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +s: {I.Start(CS.Result.cells(Cg.Cg.compile(ds)), i, m, k, len, pg, lim, first) == True{} : Bool},
  +f: Nat, +st: Cr.Cir.State,
  +e: {Cr.Cir.exec.with(f, CS.Result.funcs(Cg.Cg.compile(ds)), Mc.M.input(),
      I.St0(Mc.Mach.regs(), CS.Result.cells(Cg.Cg.compile(ds)), first, k, pg, lim, i)) ==
    Cr.Cir.Out.next{st} : Cr.Cir.Out}
) -> {Nat.is_le(Me.Stat(R.Mode0(st)), 6144n) &&
  Nat.is_le(Me.Mem.cells(R.Mode0(st)), Me.Peak(ds, Me.Stat(R.Mode0(st)), Pg.Program.largest(p, i, n))) == True{} : Bool}:
  +funcs = CS.Result.funcs(Cg.Cg.compile(ds))
  +st0 = I.St0(Mc.Mach.regs(), CS.Result.cells(Cg.Cg.compile(ds)), first, k, pg, lim, i)
  +ec = SI.compile.cells_eq(ds)
  +s1 : {I.Start(SI.cells_of(ds, SI.meta(ds)), i, m, k, len, pg, lim, first) == True{} : Bool} =
    (%ec : {I.Start(_, i, m, k, len, pg, lim, first) == True{} : Bool}; s)
  +s0 : {I.Start(Mc.Img.cells(ds), i, m, k, len, pg, lim, first) == True{} : Bool} =
    (%SI.start.equiv(ds, SI.meta(ds), i, m, k, len, pg, lim, first) :
      {_ == True{} : Bool}; s1)
  +estrip = SI.strip_state.start(p, ds, i, m, k, len, pg, lim, first, rd, small, s)
  +hVMSt = I.St0(Mc.Mach.regs(), Mc.Img.cells(ds), first, k, pg, lim, i)
  +eVM = si.input.strip_exec(f, funcs, st0, st, hVMSt, e, estrip)
  +hb = Me.input.mem.with(funcs, p, ds, i, m, k, len, pg, lim, first, n, rd, small, s0, f, VM.StripState(st), eVM)
  %VM.vm.strip_state_stat(R.Mode0(st)) :
    {Nat.is_le(_, 6144n) && Nat.is_le(Me.Mem.cells(R.Mode0(st)), Me.Peak(ds, _, Pg.Program.largest(p, i, n))) == True{} : Bool}
  %VM.vm.strip_state_mem_cells(R.Mode0(st)) :
    {Nat.is_le(Me.Stat(VM.StripState(R.Mode0(st))), 6144n) &&
      Nat.is_le(_, Me.Peak(ds, Me.Stat(VM.StripState(R.Mode0(st))), Pg.Program.largest(p, i, n))) == True{} : Bool}
  %Equal.sym(Cr.Cir.State, VM.StripState(R.Mode0(st)), R.Mode0(VM.StripState(st)), VM.vm.strip_state_mode0(st)) :
    {Nat.is_le(Me.Stat(_), 6144n) && Nat.is_le(Me.Mem.cells(_), Me.Peak(ds, Me.Stat(_), Pg.Program.largest(p, i, n))) == True{} : Bool}
  hb
