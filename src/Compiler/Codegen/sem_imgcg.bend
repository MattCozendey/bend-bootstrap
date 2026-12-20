# compiler: the image facts on the real codegen state (Hp.ImgOK.cg)
# =============================================================================
#
# The VM invariant R.MInv on the real state, from the codegen one (VM.CgMInv)
# and the image facts SI.CgIn carries (SI.CgIn.img).

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../Cir/impl.bend as Cr
import ../Machine/impl.bend as Mc
import ../Machine/shared.bend as K
import ../Machine/logic/spec.bend as Lg
import ../Machine/am/spec.bend as A
import ../Machine/heap/spec.bend as Hp
import ../Machine/image/spec.bend as I
import ../Machine/routines/spec.bend as R
import ./sem_spec.bend as SS
import ./sem_vm.bend as VM
import ./sem_prims.bend as SP
import ./sem_vm_dec.bend as VD
import ./sem_image.bend as Img
import ../need_big.bend as N
import ../Machine/header/spec.bend as Hs
import ../Machine/header/impl.bend as HsP
import ../Machine/image/impl.bend as IP
import ../Machine/prims/spec.bend as Pr
import ../Machine/prims/impl.bend as PrP
import ../Machine/moves/spec.bend as Mv
import ../Machine/memory/impl.bend as MeP
import ./impl.bend as Cg
import ./spec.bend as CS
import ./proof.bend as CPf
import ./sem_loop.bend as SL

# Functions
# ---------

def SIC.hst_eta(st: Cr.Cir.State) -> {SP.HSt(Lg.St.regs(st), st) == st : Cr.Cir.State}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

# the VM invariant on the real state, from the codegen one, the image facts and Mach.regs registers
def SIC.minv.of_cg(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, s: A.AS,
  +mp: VM.MetaPrimOk(x, meta),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +hnr: {Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) == True{} : Bool},
  +h: {VM.CgMInv(x, meta, st, s) == True{} : Bool}) ->
  {R.MInv(x, st, s) == True{} : Bool}:
  match s:
    case A.AS{+ret, +t, +fs}:
      +L = Hp.V.Live(st)
      +rs : List<&2, Hp.Rt> = [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, t}]
      +sp = Lg.St.reg(st, Mc.R.sp())
      +crg = Lg.St.regs(st)
      +hm = K.bool.and_l(R.MInv.mode(st, ret), SS.CgH(x, meta, Mc.Mach.regs(), st, L, rs, sp, fs, []), h)
      +hc = K.bool.and_r(R.MInv.mode(st, ret), SS.CgH(x, meta, Mc.Mach.regs(), st, L, rs, sp, fs, []), h)
      +hlen = VM.vm.nat_eq_ok(Lg.St.nregs(st), Mc.Mach.regs(), hnr)
      +eh = SIC.hst_eta(st)
      +hsp : {Lg.St.reg(SP.HSt(crg, st), Mc.R.sp()) == sp : U32} =
        (%Equal.sym(Cr.Cir.State, SP.HSt(crg, st), st, eh) : {Lg.St.reg(_, Mc.R.sp()) == sp : U32}; {==})
      +hh = VD.vmd.cgh.fwd(x, meta, Mc.Mach.regs(), crg, st, L, rs, sp, fs, [], mp, hic, hlen, hsp, hc)
      +hh2 = {(%eh : {Hp.H(x, _, L, rs, fs, []) == True{} : Bool}; hh) : {Hp.H(x, st, L, rs, fs, []) == True{} : Bool}}
      K.bool.and_i(R.MInv.mode(st, ret), Hp.H(x, st, L, rs, fs, []), hm, hh2)

# the VM invariant at the start, on the real state
def SIC.cgin.minv(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +k: U32, +first: U32, +st: Cr.Cir.State,
  +h: {Img.SI.CgIn(ds, i, k, first, st) == True{} : Bool}) ->
  {R.MInv(I.Cx.of(ds, k, first), R.Mode0(st), A.AS{False{}, Pg.Program.start(i), []}) == True{} : Bool}:
  +x = I.Cx.of(ds, k, first)
  +st1 = R.Mode0(st)
  +s0 = {A.AS{False{}, Pg.Program.start(i), []} : A.AS}
  +a1 = VM.CgMInv(x, Img.SI.meta(ds), st1, s0)
  +a2 = Nat.is_eq(R.Stat(st1), 0n)
  +a3 = U32.is_zero(Lg.St.free(st))
  +a4 = Img.SI.CgIn.img(x, st1)
  +h123 = K.bool.and_l(a1 && a2 && a3, a4, h)
  +h4 = K.bool.and_r(a1 && a2 && a3, a4, h)
  +h1 = K.bool.and_l(a1, a2, K.bool.and_l(a1 && a2, a3, h123))
  +hic = K.bool.and_l(Hp.ImgOK.cg(x, Lg.St.cells(st1)), Nat.is_eq(Lg.St.nregs(st1), Mc.Mach.regs()), h4)
  +hnr = K.bool.and_r(Hp.ImgOK.cg(x, Lg.St.cells(st1)), Nat.is_eq(Lg.St.nregs(st1), Mc.Mach.regs()), h4)
  SIC.minv.of_cg(x, Img.SI.meta(ds), st1, s0, Img.si.metaprim.ok(ds, k, first), hic, hnr, h1)

# =============================================================================
# The compile loop's meta trie: its dispatch fields match the cg trie
# (SIC.mc), and its prim ids are the book's (SIC.pl)
# =============================================================================

def SIC.none(r: Maybe<&2, U32>) -> Bool:
  match r:
    case None{}:
      True{}
    case Some{_}:
      False{}

def SIC.none_ok(r: Maybe<&2, U32>, +h: {SIC.none(r) == True{} : Bool}) -> {r == None{} : Maybe<&2, U32>}:
  match r:
    case None{}:
      {==}
    case Some{w}:
      K.bool.ff({Some{w} == None{} : Maybe<&2, U32>}, h)

def SIC.nz(+t: Mc.Img.Trie, +k: List<&2, Word(8n)>) -> Bool:
  U32.is_ne(Mc.Img.trie.find(t, k), 0)

def SIC.Ent(+a: U32, +b: U32) -> Bool:
  U32.is_eq(Mv.Disp.id(a), Cg.Cg.info.id(b)) &&
    Nat.is_eq(U32.to_nat(Mv.Disp.ar(a)), Cg.Cg.info.arity(b)) &&
    U32.is_eq(Mv.Disp.qm(a), Cg.Cg.info.qmask(b)) &&
    U32.is_le(Mv.Disp.ar(a), 4)

# the same shape as sem_round_disp's rdp.MetaCg
def SIC.MetaCg(+meta: Mc.Img.Trie, +cg: Mc.Img.Trie) -> Type:
  @+k:List<&2, Word(8n)> ->
  @+hi:{U32.is_ne(Mv.Disp.id(Mc.Img.trie.find(meta, k)), 0) == True{} : Bool} ->
  {U32.is_eq(Mv.Disp.id(Mc.Img.trie.find(meta, k)), Cg.Cg.info.id(Mc.Img.trie.find(cg, k))) &&
    Nat.is_eq(U32.to_nat(Mv.Disp.ar(Mc.Img.trie.find(meta, k))), Cg.Cg.info.arity(Mc.Img.trie.find(cg, k))) &&
    U32.is_eq(Mv.Disp.qm(Mc.Img.trie.find(meta, k)), Cg.Cg.info.qmask(Mc.Img.trie.find(cg, k))) &&
    U32.is_le(Mv.Disp.ar(Mc.Img.trie.find(meta, k)), 4) == True{} : Bool}

# --- the trie: a name's value after an add ---

def SIC.tr.get_diff(+t: Mc.Img.Trie, +n: List<&2, Word(8n)>, +v: U32, +k: List<&2, Word(8n)>,
  +hb: {Sd.Name.is_eq(n, k) == False{} : Bool}) ->
  {Mc.Img.trie.get(k, Mc.Img.trie.add(t, n, v)) == Mc.Img.trie.get(k, t) : Maybe<&2, U32>}:
  IP.st.tr.maybe.split(Mc.Img.trie.get(n, t),
    {Mc.Img.trie.get(k, Mc.Img.trie.add(t, n, v)) == Mc.Img.trie.get(k, t) : Maybe<&2, U32>},
    +hr =>
      %Equal.sym(Maybe<&2, U32>, Mc.Img.trie.get(n, t), None{}, hr) :
        {Mc.Img.trie.get(k, Mc.Img.trie.add.if(_, t, Mc.Img.hash(n, 5381), n, v)) == Mc.Img.trie.get(k, t) : Maybe<&2, U32>}
      IP.st.tr.get.put_at.other(n, k, t, v, hb),
    +w => +hs =>
      %Equal.sym(Maybe<&2, U32>, Mc.Img.trie.get(n, t), Some{w}, hs) :
        {Mc.Img.trie.get(k, Mc.Img.trie.add.if(_, t, Mc.Img.hash(n, 5381), n, v)) == Mc.Img.trie.get(k, t) : Maybe<&2, U32>}
      {==})

def SIC.tr.get_same_none(+t: Mc.Img.Trie, +n: List<&2, Word(8n)>, +v: U32,
  +hr: {Mc.Img.trie.get(n, t) == None{} : Maybe<&2, U32>}) ->
  {Mc.Img.trie.get(n, Mc.Img.trie.add(t, n, v)) == Some{v} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Mc.Img.trie.get(n, t), None{}, hr) :
    {Mc.Img.trie.get(n, Mc.Img.trie.add.if(_, t, Mc.Img.hash(n, 5381), n, v)) == Some{v} : Maybe<&2, U32>}
  IP.st.tr.get.put_at.same(n, t, v)

def SIC.tr.get_same_some(+t: Mc.Img.Trie, +n: List<&2, Word(8n)>, +v: U32, +w: U32,
  +hs: {Mc.Img.trie.get(n, t) == Some{w} : Maybe<&2, U32>}) ->
  {Mc.Img.trie.get(n, Mc.Img.trie.add(t, n, v)) == Mc.Img.trie.get(n, t) : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Mc.Img.trie.get(n, t), Some{w}, hs) :
    {Mc.Img.trie.get(n, Mc.Img.trie.add.if(_, t, Mc.Img.hash(n, 5381), n, v)) == Mc.Img.trie.get(n, t) : Maybe<&2, U32>}
  {==}

# --- the seen trie: its values are not 0 ---

def SIC.nz_add_self(+t: Mc.Img.Trie, +n: List<&2, Word(8n)>,
  +h: {SIC.none(Mc.Img.trie.get(n, t)) || SIC.nz(t, n) == True{} : Bool}) ->
  {SIC.nz(Mc.Img.trie.add(t, n, 1), n) == True{} : Bool}:
  IP.st.tr.maybe.split(Mc.Img.trie.get(n, t), {SIC.nz(Mc.Img.trie.add(t, n, 1), n) == True{} : Bool},
    +hr =>
      %Equal.sym(Maybe<&2, U32>, Mc.Img.trie.get(n, Mc.Img.trie.add(t, n, 1)), Some{1}, SIC.tr.get_same_none(t, n, 1, hr)) :
        {U32.is_ne(Mc.Img.trie.find.of(_), 0) == True{} : Bool}
      {==},
    +w => +hs =>
      %Equal.sym(Maybe<&2, U32>, Mc.Img.trie.get(n, Mc.Img.trie.add(t, n, 1)), Mc.Img.trie.get(n, t),
        SIC.tr.get_same_some(t, n, 1, w, hs)) :
        {U32.is_ne(Mc.Img.trie.find.of(_), 0) == True{} : Bool}
      %Equal.sym(Maybe<&2, U32>, Mc.Img.trie.get(n, t), Some{w}, hs) :
        {U32.is_ne(Mc.Img.trie.find.of(_), 0) == True{} : Bool}
      (%hs : {SIC.none(_) || U32.is_ne(Mc.Img.trie.find.of(_), 0) == True{} : Bool}; h))

def SIC.nz_add(+t: Mc.Img.Trie, +n: List<&2, Word(8n)>, +k: List<&2, Word(8n)>,
  +h: {SIC.nz(t, k) == True{} : Bool}) ->
  {SIC.nz(Mc.Img.trie.add(t, n, 1), k) == True{} : Bool}:
  IP.st.tr.name.split(n, k, Sd.Name.is_eq(n, k), {==}, {SIC.nz(Mc.Img.trie.add(t, n, 1), k) == True{} : Bool},
    +eq => _ =>
      +hn : {SIC.nz(t, n) == True{} : Bool} = (%Equal.sym(List<&2, Word(8n)>, n, k, eq) : {SIC.nz(t, _) == True{} : Bool}; h)
      %eq : {SIC.nz(Mc.Img.trie.add(t, n, 1), _) == True{} : Bool}
      SIC.nz_add_self(t, n, K.bool.or_r(SIC.none(Mc.Img.trie.get(n, t)), SIC.nz(t, n), hn)),
    _ => +hb =>
      %Equal.sym(Maybe<&2, U32>, Mc.Img.trie.get(k, Mc.Img.trie.add(t, n, 1)), Mc.Img.trie.get(k, t),
        SIC.tr.get_diff(t, n, 1, k, hb)) :
        {U32.is_ne(Mc.Img.trie.find.of(_), 0) == True{} : Bool}
      h)

def SIC.seen_add(+t: Mc.Img.Trie, +n: List<&2, Word(8n)>, +k: List<&2, Word(8n)>,
  +h: {SIC.none(Mc.Img.trie.get(k, t)) || SIC.nz(t, k) == True{} : Bool}) ->
  {SIC.none(Mc.Img.trie.get(k, Mc.Img.trie.add(t, n, 1))) || SIC.nz(Mc.Img.trie.add(t, n, 1), k) == True{} : Bool}:
  IP.st.tr.name.split(n, k, Sd.Name.is_eq(n, k), {==},
    {SIC.none(Mc.Img.trie.get(k, Mc.Img.trie.add(t, n, 1))) || SIC.nz(Mc.Img.trie.add(t, n, 1), k) == True{} : Bool},
    +eq => _ =>
      +hn : {SIC.none(Mc.Img.trie.get(n, t)) || SIC.nz(t, n) == True{} : Bool} =
        (%Equal.sym(List<&2, Word(8n)>, n, k, eq) : {SIC.none(Mc.Img.trie.get(_, t)) || SIC.nz(t, _) == True{} : Bool}; h)
      %eq : {SIC.none(Mc.Img.trie.get(_, Mc.Img.trie.add(t, n, 1))) || SIC.nz(Mc.Img.trie.add(t, n, 1), _) == True{} : Bool}
      K.bool.or_r(SIC.none(Mc.Img.trie.get(n, Mc.Img.trie.add(t, n, 1))), SIC.nz(Mc.Img.trie.add(t, n, 1), n),
        SIC.nz_add_self(t, n, hn)),
    _ => +hb =>
      %Equal.sym(Maybe<&2, U32>, Mc.Img.trie.get(k, Mc.Img.trie.add(t, n, 1)), Mc.Img.trie.get(k, t),
        SIC.tr.get_diff(t, n, 1, k, hb)) :
        {SIC.none(_) || U32.is_ne(Mc.Img.trie.find.of(_), 0) == True{} : Bool}
      h)

# --- bits of Cg.pack_meta ---

def SIC.id_hi(+cid: U32, +hid: {U32.is_lt(cid, 8192) == True{} : Bool}) ->
  {U32.shrn(U32.shrn(U32.shln(cid, 8n), 8n), 13n) == 0 : U32}:
  +M = U32.shrn(4294967295, 8n)
  %Equal.sym(U32, U32.shrn(U32.shln(cid, 8n), 8n), U32.and(cid, M), Hs.mask.shr_shl(cid, 8n)) : {U32.shrn(_, 13n) == 0 : U32}
  %Equal.sym(U32, U32.shrn(U32.and(cid, M), 13n), U32.and(U32.shrn(cid, 13n), U32.shrn(M, 13n)), Hs.mask.shr_and(cid, M, 13n)) :
    {_ == 0 : U32}
  %Equal.sym(U32, U32.shrn(cid, 13n), 0, Hs.mask.shr_low(cid, 13n, hid)) : {U32.and(_, U32.shrn(M, 13n)) == 0 : U32}
  Hs.mask.zero_and(U32.shrn(M, 13n))

def SIC.ar_hi(ar: Nat, +h4: {Nat.is_le(ar, 4n) == True{} : Bool}) ->
  {U32.shrn(U32.shln(U32.from_nat(ar), 21n), 24n) == 0 : U32}:
  match ar:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n+p:
      K.bool.ff({U32.shrn(U32.shln(U32.from_nat(5n+p), 21n), 24n) == 0 : U32}, h4)

def SIC.ar_le4(ar: Nat, +h4: {Nat.is_le(ar, 4n) == True{} : Bool}) ->
  {U32.is_le(U32.and(U32.from_nat(ar), 7), 4) == True{} : Bool}:
  match ar:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n+p:
      K.bool.ff({U32.is_le(U32.and(U32.from_nat(5n+p), 7), 4) == True{} : Bool}, h4)

def SIC.pm.ar(+cid: U32, +ar: Nat, +qm: U32, +hid: {U32.is_lt(cid, 8192) == True{} : Bool}) ->
  {Mv.Disp.ar(Cg.Cg.pack_meta(cid, ar, qm)) == U32.and(U32.from_nat(ar), 7) : U32}:
  +fa = U32.from_nat(ar)
  +sid = U32.shln(cid, 8n)
  +sar = U32.shln(fa, 21n)
  +sqm = U32.shln(qm, 24n)
  +R = U32.or(sar, sqm)
  +M21 = U32.shrn(4294967295, 21n)
  +e21 : {U32.shrn(sid, 21n) == 0 : U32} =
    Equal.trans(U32, U32.shrn(sid, 21n), U32.shrn(U32.shrn(sid, 8n), 13n), 0, {==}, SIC.id_hi(cid, hid))
  %Equal.sym(U32, U32.shrn(U32.or(sid, R), 21n), U32.or(U32.shrn(sid, 21n), U32.shrn(R, 21n)), Hs.mask.shr_or(sid, R, 21n)) :
    {U32.and(_, 7) == U32.and(fa, 7) : U32}
  %Equal.sym(U32, U32.shrn(sid, 21n), 0, e21) : {U32.and(U32.or(_, U32.shrn(R, 21n)), 7) == U32.and(fa, 7) : U32}
  %Equal.sym(U32, U32.or(0, U32.shrn(R, 21n)), U32.shrn(R, 21n), Hs.mask.zero_or(U32.shrn(R, 21n))) :
    {U32.and(_, 7) == U32.and(fa, 7) : U32}
  %Equal.sym(U32, U32.and(U32.shrn(R, 21n), 7), U32.and(U32.shrn(sar, 21n), 7),
    CPf.u32.shr_and_or_zero_r(sar, sqm, 21n, 7, CPf.u32.shr_shl_hi_zero(qm, 21n, 3n, 7, {==}))) :
    {_ == U32.and(fa, 7) : U32}
  %Equal.sym(U32, U32.shrn(sar, 21n), U32.and(fa, M21), Hs.mask.shr_shl(fa, 21n)) : {U32.and(_, 7) == U32.and(fa, 7) : U32}
  %Equal.sym(U32, U32.and(U32.and(fa, M21), 7), U32.and(fa, U32.and(M21, 7)), Hs.mask.and_and(fa, M21, 7)) :
    {_ == U32.and(fa, 7) : U32}
  {==}

def SIC.pm.qm(+cid: U32, +ar: Nat, +qm: U32, +hid: {U32.is_lt(cid, 8192) == True{} : Bool},
  +h4: {Nat.is_le(ar, 4n) == True{} : Bool}, +hqm: {U32.is_lt(qm, 16) == True{} : Bool}) ->
  {Mv.Disp.qm(Cg.Cg.pack_meta(cid, ar, qm)) == qm : U32}:
  +fa = U32.from_nat(ar)
  +sid = U32.shln(cid, 8n)
  +sar = U32.shln(fa, 21n)
  +sqm = U32.shln(qm, 24n)
  +R = U32.or(sar, sqm)
  +M24 = U32.shrn(4294967295, 24n)
  +e24 : {U32.shrn(sid, 24n) == 0 : U32} =
    Equal.cong(U32, U32, z => U32.shrn(z, 3n), U32.shrn(U32.shrn(sid, 8n), 13n), 0, SIC.id_hi(cid, hid))
  +eq = Hs.mask.and_low(qm, 4n, hqm)
  %Equal.sym(U32, U32.shrn(U32.or(sid, R), 24n), U32.or(U32.shrn(sid, 24n), U32.shrn(R, 24n)), Hs.mask.shr_or(sid, R, 24n)) :
    {U32.and(_, 63) == qm : U32}
  %Equal.sym(U32, U32.shrn(sid, 24n), 0, e24) : {U32.and(U32.or(_, U32.shrn(R, 24n)), 63) == qm : U32}
  %Equal.sym(U32, U32.or(0, U32.shrn(R, 24n)), U32.shrn(R, 24n), Hs.mask.zero_or(U32.shrn(R, 24n))) :
    {U32.and(_, 63) == qm : U32}
  %Equal.sym(U32, U32.shrn(R, 24n), U32.or(U32.shrn(sar, 24n), U32.shrn(sqm, 24n)), Hs.mask.shr_or(sar, sqm, 24n)) :
    {U32.and(_, 63) == qm : U32}
  %Equal.sym(U32, U32.shrn(sar, 24n), 0, SIC.ar_hi(ar, h4)) : {U32.and(U32.or(_, U32.shrn(sqm, 24n)), 63) == qm : U32}
  %Equal.sym(U32, U32.or(0, U32.shrn(sqm, 24n)), U32.shrn(sqm, 24n), Hs.mask.zero_or(U32.shrn(sqm, 24n))) :
    {U32.and(_, 63) == qm : U32}
  %Equal.sym(U32, U32.shrn(sqm, 24n), U32.and(qm, M24), Hs.mask.shr_shl(qm, 24n)) : {U32.and(_, 63) == qm : U32}
  %Equal.sym(U32, U32.and(U32.and(qm, M24), 63), U32.and(qm, U32.and(M24, 63)), Hs.mask.and_and(qm, M24, 63)) :
    {_ == qm : U32}
  %eq : {U32.and(_, 63) == qm : U32}
  Equal.trans(U32, U32.and(U32.and(qm, 15), 63), U32.and(qm, 15), qm, Hs.mask.and_and(qm, 15, 63), eq)

# a new entry: the meta and the info of one compiled def agree
def SIC.ent.new(+cid: U32, +ar: Nat, +qm: U32, +dp: U32, +pv: Bool, +nt: Bool,
  +hid: {U32.is_lt(cid, 8192) == True{} : Bool},
  +h1: {Nat.is_ge(ar, 1n) == True{} : Bool},
  +h4: {Nat.is_le(ar, 4n) == True{} : Bool},
  +hqm: {U32.is_lt(qm, 16) == True{} : Bool}) ->
  {SIC.Ent(Cg.Cg.pack_meta(cid, ar, qm), Cg.Cg.pack_info(cid, ar, qm, dp, pv, nt)) == True{} : Bool}:
  +pm = Cg.Cg.pack_meta(cid, ar, qm)
  +pi = Cg.Cg.pack_info(cid, ar, qm, dp, pv, nt)
  +eid : {Mv.Disp.id(pm) == cid : U32} = CPf.pack_meta.id(cid, ar, qm, hid)
  +iid = CPf.pack_info.id(cid, ar, qm, dp, pv, nt, hid)
  +b1 = IP.img.u32.eq_of(Mv.Disp.id(pm), Cg.Cg.info.id(pi),
    Equal.trans(U32, Mv.Disp.id(pm), cid, Cg.Cg.info.id(pi), eid, Equal.sym(U32, Cg.Cg.info.id(pi), cid, iid)))
  +ear : {U32.to_nat(Mv.Disp.ar(pm)) == ar : Nat} =
    Equal.trans(Nat, U32.to_nat(Mv.Disp.ar(pm)), U32.to_nat(U32.and(U32.from_nat(ar), 7)), ar,
      Equal.cong(U32, Nat, z => U32.to_nat(z), Mv.Disp.ar(pm), U32.and(U32.from_nat(ar), 7), SIC.pm.ar(cid, ar, qm, hid)),
      CPf.nat.ar_u32_to_nat(ar, h1, h4))
  +iar = CPf.pack_info.arity(cid, ar, qm, dp, pv, nt, hid, h1, h4)
  +b2 : {Nat.is_eq(U32.to_nat(Mv.Disp.ar(pm)), Cg.Cg.info.arity(pi)) == True{} : Bool} =
    %Equal.sym(Nat, U32.to_nat(Mv.Disp.ar(pm)), ar, ear) : {Nat.is_eq(_, Cg.Cg.info.arity(pi)) == True{} : Bool}
    %Equal.sym(Nat, Cg.Cg.info.arity(pi), ar, iar) : {Nat.is_eq(ar, _) == True{} : Bool}
    K.nat.is_eq_refl(ar)
  +b3 = IP.img.u32.eq_of(Mv.Disp.qm(pm), Cg.Cg.info.qmask(pi),
    Equal.trans(U32, Mv.Disp.qm(pm), qm, Cg.Cg.info.qmask(pi), SIC.pm.qm(cid, ar, qm, hid, h4, hqm),
      Equal.sym(U32, Cg.Cg.info.qmask(pi), qm, CPf.pack_info.qmask(cid, ar, qm, dp, pv, nt, hid, h4, hqm))))
  +b4 : {U32.is_le(Mv.Disp.ar(pm), 4) == True{} : Bool} =
    %Equal.sym(U32, Mv.Disp.ar(pm), U32.and(U32.from_nat(ar), 7), SIC.pm.ar(cid, ar, qm, hid)) :
      {U32.is_le(_, 4) == True{} : Bool}
    SIC.ar_le4(ar, h4)
  +E1 = U32.is_eq(Mv.Disp.id(pm), Cg.Cg.info.id(pi))
  +E2 = Nat.is_eq(U32.to_nat(Mv.Disp.ar(pm)), Cg.Cg.info.arity(pi))
  +E3 = U32.is_eq(Mv.Disp.qm(pm), Cg.Cg.info.qmask(pi))
  +E4 = U32.is_le(Mv.Disp.ar(pm), 4)
  K.bool.and_i(E1 && E2 && E3, E4, K.bool.and_i(E1 && E2, E3, K.bool.and_i(E1, E2, b1, b2), b3), b4)

# an entry against the info 0 has the id 0
def SIC.ent_zero(+a: U32, +h: {U32.is_eq(Mv.Disp.id(a), 0) || SIC.Ent(a, 0) == True{} : Bool}) ->
  {U32.is_eq(Mv.Disp.id(a), 0) == True{} : Bool}:
  K.bool.case(U32.is_eq(Mv.Disp.id(a), 0), {U32.is_eq(Mv.Disp.id(a), 0) == True{} : Bool},
    +ht => ht,
    +hf =>
      +E1 = U32.is_eq(Mv.Disp.id(a), Cg.Cg.info.id(0))
      +E2 = Nat.is_eq(U32.to_nat(Mv.Disp.ar(a)), Cg.Cg.info.arity(0))
      +E3 = U32.is_eq(Mv.Disp.qm(a), Cg.Cg.info.qmask(0))
      +E4 = U32.is_le(Mv.Disp.ar(a), 4)
      +he : {SIC.Ent(a, 0) == True{} : Bool} = (%hf : {Bool.or(_, SIC.Ent(a, 0)) == True{} : Bool}; h)
      +r : {U32.is_eq(Mv.Disp.id(a), 0) == True{} : Bool} =
        K.bool.and_l(E1, E2, K.bool.and_l(E1 && E2, E3, K.bool.and_l(E1 && E2 && E3, E4, he)))
      r)

# the prims trie has the id 0
# the SIC lemmas at an abstract prims trie P: only its all-byte fact is used,
# so no conversion hashes the prim names of Img.prims
def SIC.id_prim.gen(+P: Mc.Img.Trie, +k: List<&2, Word(8n)>, +eb: {U32.and(Mc.Img.trie.find(P, k), 255) == Mc.Img.trie.find(P, k) : U32}) ->
  {U32.is_eq(Mv.Disp.id(Mc.Img.trie.find(P, k)), 0) == True{} : Bool}:
  +p = Mc.Img.trie.find(P, k)
  +e1 = Hs.mask.shr_and(p, 255, 8n)
  +e2 : {U32.and(U32.shrn(p, 8n), U32.shrn(255, 8n)) == 0 : U32} = Hs.mask.and_zero(U32.shrn(p, 8n))
  +e = Equal.trans(U32, U32.shrn(U32.and(p, 255), 8n), U32.and(U32.shrn(p, 8n), U32.shrn(255, 8n)), 0, e1, e2)
  %eb : {U32.is_eq(Mv.Disp.id(_), 0) == True{} : Bool}
  %Equal.sym(U32, U32.shrn(U32.and(p, 255), 8n), 0, e) : {U32.is_eq(U32.and(_, 8191), 0) == True{} : Bool}
  {==}

# --- the invariant of the compile loop, at one name ---

# the cg trie has k only if seen has it; seen's values are not 0; the meta's
# dispatch fields match the cg's; a prim's meta is its prim id

def SIC.id_prim(+ds: List<&2, Bk.Def>, +refs: Mc.Img.Trie, +k: List<&2, Word(8n)>) ->
  {U32.is_eq(Mv.Disp.id(Mc.Img.trie.find(Mc.Img.prims(ds, refs), k)), 0) == True{} : Bool}:
  SIC.id_prim.gen(Mc.Img.prims(ds, refs), k, IP.st.tr.all_byte.unf(Mc.Img.prims(ds, refs), k, IP.st.prims.byte(ds, refs, k)))
def SIC.Jg(+prims: Mc.Img.Trie, +seen: Mc.Img.Trie, +k: List<&2, Word(8n)>, +gm: Maybe<&2, U32>, +gc: Maybe<&2, U32>) -> Bool:
  (SIC.none(gc) || SIC.nz(seen, k)) &&
    (SIC.none(Mc.Img.trie.get(k, seen)) || SIC.nz(seen, k)) &&
    (U32.is_eq(Mv.Disp.id(Mc.Img.trie.find.of(gm)), 0) || SIC.Ent(Mc.Img.trie.find.of(gm), Mc.Img.trie.find.of(gc))) &&
    (U32.is_zero(Mc.Img.trie.find(prims, k)) || U32.is_eq(Mc.Img.trie.find.of(gm), Mc.Img.trie.find(prims, k)))

def SIC.J(+prims: Mc.Img.Trie, +seen: Mc.Img.Trie, +meta: Mc.Img.Trie, +cg: Mc.Img.Trie, +k: List<&2, Word(8n)>) -> Bool:
  SIC.Jg(prims, seen, k, Mc.Img.trie.get(k, meta), Mc.Img.trie.get(k, cg))

type SIC.W<+d: Nat, +prims: Mc.Img.Trie, +seen: Mc.Img.Trie, +meta: Mc.Img.Trie, +cg: Mc.Img.Trie> is Data:
  SIC.W.init{ds: List<&2, Bk.Def>, prefs: Mc.Img.Trie, ep: {prims == Mc.Img.prims(ds, prefs) : Mc.Img.Trie}, es: {seen == Mc.Img.Trie.none{} : Mc.Img.Trie},
    em: {meta == Mc.Img.prims(ds, prefs) : Mc.Img.Trie}, ec: {cg == Mc.Img.Trie.none{} : Mc.Img.Trie}}
  SIC.W.seen{d0: Nat, s0: Mc.Img.Trie, nm: List<&2, Word(8n)>, w: SIC.W<d0, prims, s0, meta, cg>,
    en: {d == 1n+d0 : Nat}, es: {seen == Mc.Img.trie.add(s0, nm, 1) : Mc.Img.Trie}}
  SIC.W.add{d0: Nat, m0: Mc.Img.Trie, c0: Mc.Img.Trie, nm: List<&2, Word(8n)>, v0: U32, info: U32, w: SIC.W<d0, prims, seen, m0, c0>,
    hcg0: {SIC.none(Mc.Img.trie.get(nm, c0)) == True{} : Bool},
    hs1: {SIC.nz(seen, nm) == True{} : Bool},
    hprim: {U32.is_eq(U32.and(Mc.Img.trie.find(m0, nm), 255), 0) == True{} : Bool},
    hent: {SIC.Ent(v0, info) == True{} : Bool},
    hbyte: {U32.and(Mc.Img.trie.find(prims, nm), 255) == Mc.Img.trie.find(prims, nm) : U32},
    en: {d == 1n+d0 : Nat}, em: {meta == Mc.Img.trie.add(m0, nm, v0) : Mc.Img.Trie}, ec: {cg == Mc.Img.trie.add(c0, nm, info) : Mc.Img.Trie}}

type SIC.InvT<+prims: Mc.Img.Trie, +seen: Mc.Img.Trie, +meta: Mc.Img.Trie, +cg: Mc.Img.Trie> is Data:
  SIC.InvT{d: Nat, w: SIC.W<d, prims, seen, meta, cg>}

def SIC.Inv(+prims: Mc.Img.Trie, acc: Cg.Cg.LoopAcc) -> Data:
  match acc:
    case Cg.Cg.LoopAcc{_, _, +seen, +cg, +meta, _, +frs}:
      SIC.InvT<prims, seen, meta, cg>

def SIC.acc.meta(acc: Cg.Cg.LoopAcc) -> Mc.Img.Trie:
  Hp.CgMeta.acc(acc)

def SIC.acc.cg(acc: Cg.Cg.LoopAcc) -> Mc.Img.Trie:
  SL.sl.acc.cg(acc)

# a name added to seen
def SIC.j.seen(+prims: Mc.Img.Trie, +seen: Mc.Img.Trie, +k: List<&2, Word(8n)>, +n: List<&2, Word(8n)>,
  +gm: Maybe<&2, U32>, +gc: Maybe<&2, U32>,
  +h: {SIC.Jg(prims, seen, k, gm, gc) == True{} : Bool}) ->
  {SIC.Jg(prims, Mc.Img.trie.add(seen, n, 1), k, gm, gc) == True{} : Bool}:
  +s1 = Mc.Img.trie.add(seen, n, 1)
  +A = SIC.none(gc) || SIC.nz(seen, k)
  +B = SIC.none(Mc.Img.trie.get(k, seen)) || SIC.nz(seen, k)
  +C = U32.is_eq(Mv.Disp.id(Mc.Img.trie.find.of(gm)), 0) || SIC.Ent(Mc.Img.trie.find.of(gm), Mc.Img.trie.find.of(gc))
  +D = U32.is_zero(Mc.Img.trie.find(prims, k)) || U32.is_eq(Mc.Img.trie.find.of(gm), Mc.Img.trie.find(prims, k))
  +ha = IP.img.bool.and4_1(A, B, C, D, h)
  +hb = IP.img.bool.and4_2(A, B, C, D, h)
  +hc = IP.img.bool.and4_3(A, B, C, D, h)
  +hd = IP.img.bool.and4_4(A, B, C, D, h)
  +ha2 = K.bool.case(SIC.none(gc), {SIC.none(gc) || SIC.nz(s1, k) == True{} : Bool},
    +ht => K.bool.or_l(SIC.none(gc), SIC.nz(s1, k), ht),
    +hf => K.bool.or_r(SIC.none(gc), SIC.nz(s1, k),
      SIC.nz_add(seen, n, k, (%hf : {Bool.or(_, SIC.nz(seen, k)) == True{} : Bool}; ha))))
  IP.img.bool.and4_i(SIC.none(gc) || SIC.nz(s1, k), SIC.none(Mc.Img.trie.get(k, s1)) || SIC.nz(s1, k), C, D,
    ha2, SIC.seen_add(seen, n, k, hb), hc, hd)

def SIC.inv.seen(+prims: Mc.Img.Trie, +seen: Mc.Img.Trie, +meta: Mc.Img.Trie, +cg: Mc.Img.Trie, +n: List<&2, Word(8n)>,
  +inv: SIC.InvT<prims, seen, meta, cg>) -> SIC.InvT<prims, Mc.Img.trie.add(seen, n, 1), meta, cg>:
  match inv:
    case SIC.InvT{+d, +w}:
      SIC.InvT{1n+d, SIC.W.seen{d, seen, n, w, {==}, {==}}}

# a prim name's meta is not a compiled def's
def SIC.pz(+P: U32, +M: U32,
  +hD: {U32.is_zero(P) || U32.is_eq(M, P) == True{} : Bool},
  +hprim: {U32.is_eq(U32.and(M, 255), 0) == True{} : Bool},
  +hbyte: {U32.and(P, 255) == P : U32}) -> {U32.is_zero(P) == True{} : Bool}:
  K.bool.case(U32.is_zero(P), {U32.is_zero(P) == True{} : Bool},
    +ht => ht,
    +hf =>
      +he = IP.img.u32.eq_ok(M, P, (%hf : {Bool.or(_, U32.is_eq(M, P)) == True{} : Bool}; hD))
      +e0 : {P == 0 : U32} =
        Equal.trans(U32, P, U32.and(P, 255), 0, Equal.sym(U32, U32.and(P, 255), P, hbyte),
          Equal.trans(U32, U32.and(P, 255), U32.and(M, 255), 0,
            Equal.cong(U32, U32, z => U32.and(z, 255), P, M, Equal.sym(U32, M, P, he)),
            IP.img.u32.eq_ok(U32.and(M, 255), 0, hprim)))
      %Equal.sym(U32, P, 0, e0) : {U32.is_zero(_) == True{} : Bool}
      {==})

# the commit of a name n with seen's value not 0 and no cg value
def SIC.j.add_same(+prims: Mc.Img.Trie, +seen: Mc.Img.Trie, +meta: Mc.Img.Trie, +cg: Mc.Img.Trie,
  +n: List<&2, Word(8n)>, +v0: U32, +info: U32,
  +h: {SIC.J(prims, seen, meta, cg, n) == True{} : Bool},
  +hcg0: {SIC.none(Mc.Img.trie.get(n, cg)) == True{} : Bool},
  +hs1: {SIC.nz(seen, n) == True{} : Bool},
  +hprim: {U32.is_eq(U32.and(Mc.Img.trie.find(meta, n), 255), 0) == True{} : Bool},
  +hent: {SIC.Ent(v0, info) == True{} : Bool},
  +hbyte: {U32.and(Mc.Img.trie.find(prims, n), 255) == Mc.Img.trie.find(prims, n) : U32}) ->
  {SIC.J(prims, seen, Mc.Img.trie.add(meta, n, v0), Mc.Img.trie.add(cg, n, info), n) == True{} : Bool}:
  +gm = Mc.Img.trie.get(n, meta)
  +gc = Mc.Img.trie.get(n, cg)
  +gm2 = Mc.Img.trie.get(n, Mc.Img.trie.add(meta, n, v0))
  +gc2 = Mc.Img.trie.get(n, Mc.Img.trie.add(cg, n, info))
  +P = Mc.Img.trie.find(prims, n)
  +hn = SIC.none_ok(gc, hcg0)
  +ecg = SIC.tr.get_same_none(cg, n, info, hn)
  +A = SIC.none(gc) || SIC.nz(seen, n)
  +B = SIC.none(Mc.Img.trie.get(n, seen)) || SIC.nz(seen, n)
  +C = U32.is_eq(Mv.Disp.id(Mc.Img.trie.find.of(gm)), 0) || SIC.Ent(Mc.Img.trie.find.of(gm), Mc.Img.trie.find.of(gc))
  +D = U32.is_zero(P) || U32.is_eq(Mc.Img.trie.find.of(gm), P)
  +hb = IP.img.bool.and4_2(A, B, C, D, h)
  +hc = IP.img.bool.and4_3(A, B, C, D, h)
  +hd = IP.img.bool.and4_4(A, B, C, D, h)
  +hA = K.bool.or_r(SIC.none(Some{info}), SIC.nz(seen, n), hs1)
  +hz = SIC.pz(P, Mc.Img.trie.find(meta, n), hd, hprim, hbyte)
  %Equal.sym(Maybe<&2, U32>, gc2, Some{info}, ecg) : {SIC.Jg(prims, seen, n, gm2, _) == True{} : Bool}
  IP.st.tr.maybe.split(gm, {SIC.Jg(prims, seen, n, gm2, Some{info}) == True{} : Bool},
    +hr =>
      %Equal.sym(Maybe<&2, U32>, gm2, Some{v0}, SIC.tr.get_same_none(meta, n, v0, hr)) :
        {SIC.Jg(prims, seen, n, _, Some{info}) == True{} : Bool}
      IP.img.bool.and4_i(SIC.none(Some{info}) || SIC.nz(seen, n), B,
        U32.is_eq(Mv.Disp.id(v0), 0) || SIC.Ent(v0, info), U32.is_zero(P) || U32.is_eq(v0, P),
        hA, hb, K.bool.or_r(U32.is_eq(Mv.Disp.id(v0), 0), SIC.Ent(v0, info), hent),
        K.bool.or_l(U32.is_zero(P), U32.is_eq(v0, P), hz)),
    +w => +hs =>
      %Equal.sym(Maybe<&2, U32>, gm2, gm, SIC.tr.get_same_some(meta, n, v0, w, hs)) :
        {SIC.Jg(prims, seen, n, _, Some{info}) == True{} : Bool}
      +hc2 : {U32.is_eq(Mv.Disp.id(Mc.Img.trie.find.of(gm)), 0) || SIC.Ent(Mc.Img.trie.find.of(gm), 0) == True{} : Bool} =
        (%hn : {U32.is_eq(Mv.Disp.id(Mc.Img.trie.find.of(gm)), 0) || SIC.Ent(Mc.Img.trie.find.of(gm), Mc.Img.trie.find.of(_)) == True{} : Bool}; hc)
      IP.img.bool.and4_i(SIC.none(Some{info}) || SIC.nz(seen, n), B,
        U32.is_eq(Mv.Disp.id(Mc.Img.trie.find.of(gm)), 0) || SIC.Ent(Mc.Img.trie.find.of(gm), info), D,
        hA, hb,
        K.bool.or_l(U32.is_eq(Mv.Disp.id(Mc.Img.trie.find.of(gm)), 0), SIC.Ent(Mc.Img.trie.find.of(gm), info),
          SIC.ent_zero(Mc.Img.trie.find.of(gm), hc2)),
        hd))

def SIC.add.at(+prims: Mc.Img.Trie, +seen: Mc.Img.Trie, +meta: Mc.Img.Trie, +cg: Mc.Img.Trie,
  +n: List<&2, Word(8n)>, +v0: U32, +info: U32,
  +k: List<&2, Word(8n)>, +hk: {SIC.J(prims, seen, meta, cg, k) == True{} : Bool},
  +hcg0: {SIC.none(Mc.Img.trie.get(n, cg)) == True{} : Bool},
  +hs1: {SIC.nz(seen, n) == True{} : Bool},
  +hprim: {U32.is_eq(U32.and(Mc.Img.trie.find(meta, n), 255), 0) == True{} : Bool},
  +hent: {SIC.Ent(v0, info) == True{} : Bool},
  +hbyte: {U32.and(Mc.Img.trie.find(prims, n), 255) == Mc.Img.trie.find(prims, n) : U32}) ->
  {SIC.J(prims, seen, Mc.Img.trie.add(meta, n, v0), Mc.Img.trie.add(cg, n, info), k) == True{} : Bool}:
  +meta2 = Mc.Img.trie.add(meta, n, v0)
  +cg2 = Mc.Img.trie.add(cg, n, info)
  IP.st.tr.name.split(n, k, Sd.Name.is_eq(n, k), {==}, {SIC.J(prims, seen, meta2, cg2, k) == True{} : Bool},
  +eq => _ =>
    %eq : {SIC.J(prims, seen, meta2, cg2, _) == True{} : Bool}
    SIC.j.add_same(prims, seen, meta, cg, n, v0, info,
      (%Equal.sym(List<&2, Word(8n)>, n, k, eq) : {SIC.J(prims, seen, meta, cg, _) == True{} : Bool}; hk), hcg0, hs1, hprim, hent, hbyte),
  _ => +hb =>
    %Equal.sym(Maybe<&2, U32>, Mc.Img.trie.get(k, meta2), Mc.Img.trie.get(k, meta), SIC.tr.get_diff(meta, n, v0, k, hb)) :
      {SIC.Jg(prims, seen, k, _, Mc.Img.trie.get(k, cg2)) == True{} : Bool}
    %Equal.sym(Maybe<&2, U32>, Mc.Img.trie.get(k, cg2), Mc.Img.trie.get(k, cg), SIC.tr.get_diff(cg, n, info, k, hb)) :
      {SIC.Jg(prims, seen, k, Mc.Img.trie.get(k, meta), _) == True{} : Bool}
    hk)

def SIC.z_ne_s(+n0: Nat, +e: {0n == 1n+n0 : Nat}) -> Empty:
  K.bool.ff(Empty, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 1n+n0, 0n, Equal.sym(Nat, 0n, 1n+n0, e)))

def SIC.w.pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def SIC.succ_inj(+p: Nat, +n0: Nat, +e: {1n+p == 1n+n0 : Nat}) -> {n0 == p : Nat}:
  Equal.sym(Nat, p, n0, Equal.cong(Nat, Nat, z => SIC.w.pred(z), 1n+p, 1n+n0, e))

def SIC.init.at.gen(+P: Mc.Img.Trie, +k: List<&2, Word(8n)>, +eb: {U32.and(Mc.Img.trie.find(P, k), 255) == Mc.Img.trie.find(P, k) : U32}) ->
  {SIC.J(P, Mc.Img.Trie.none{}, P, Mc.Img.Trie.none{}, k) == True{} : Bool}:
  +gm = Mc.Img.trie.get(k, P)
  IP.img.bool.and4_i(SIC.none(Mc.Img.trie.get(k, Mc.Img.Trie.none{})) || SIC.nz(Mc.Img.Trie.none{}, k),
    SIC.none(Mc.Img.trie.get(k, Mc.Img.Trie.none{})) || SIC.nz(Mc.Img.Trie.none{}, k),
    U32.is_eq(Mv.Disp.id(Mc.Img.trie.find.of(gm)), 0) || SIC.Ent(Mc.Img.trie.find.of(gm), Mc.Img.trie.find.of(Mc.Img.trie.get(k, Mc.Img.Trie.none{}))),
    U32.is_zero(Mc.Img.trie.find(P, k)) || U32.is_eq(Mc.Img.trie.find.of(gm), Mc.Img.trie.find(P, k)),
    {==}, {==},
    K.bool.or_l(U32.is_eq(Mv.Disp.id(Mc.Img.trie.find.of(gm)), 0),
      SIC.Ent(Mc.Img.trie.find.of(gm), Mc.Img.trie.find.of(Mc.Img.trie.get(k, Mc.Img.Trie.none{}))),
      SIC.id_prim.gen(P, k, eb)),
    K.bool.or_r(U32.is_zero(Mc.Img.trie.find(P, k)), U32.is_eq(Mc.Img.trie.find.of(gm), Mc.Img.trie.find(P, k)),
      IP.img.u32.eq_refl(Mc.Img.trie.find(P, k))))

def SIC.init.at(+ds: List<&2, Bk.Def>, +prefs: Mc.Img.Trie, +k: List<&2, Word(8n)>) ->
  {SIC.J(Mc.Img.prims(ds, prefs), Mc.Img.Trie.none{}, Mc.Img.prims(ds, prefs), Mc.Img.Trie.none{}, k) == True{} : Bool}:
  SIC.init.at.gen(Mc.Img.prims(ds, prefs), k, IP.st.tr.all_byte.unf(Mc.Img.prims(ds, prefs), k, IP.st.prims.byte(ds, prefs, k)))

def SIC.init.ok(+ds: List<&2, Bk.Def>, +prefs: Mc.Img.Trie, +prims: Mc.Img.Trie, +seen: Mc.Img.Trie, +meta: Mc.Img.Trie, +cg: Mc.Img.Trie, +k: List<&2, Word(8n)>,
  +ep: {prims == Mc.Img.prims(ds, prefs) : Mc.Img.Trie}, +es: {seen == Mc.Img.Trie.none{} : Mc.Img.Trie},
  +em: {meta == Mc.Img.prims(ds, prefs) : Mc.Img.Trie}, +ec: {cg == Mc.Img.Trie.none{} : Mc.Img.Trie}) -> {SIC.J(prims, seen, meta, cg, k) == True{} : Bool}:
  +P = Mc.Img.prims(ds, prefs)
  +N : Mc.Img.Trie = Mc.Img.Trie.none{}
  +r0 = SIC.init.at(ds, prefs, k)
  +r1 : {SIC.J(prims, N, P, N, k) == True{} : Bool} = (%Equal.sym(Mc.Img.Trie, prims, P, ep) : {SIC.J(_, N, P, N, k) == True{} : Bool}; r0)
  +r2 : {SIC.J(prims, seen, P, N, k) == True{} : Bool} = (%Equal.sym(Mc.Img.Trie, seen, N, es) : {SIC.J(prims, _, P, N, k) == True{} : Bool}; r1)
  +r3 : {SIC.J(prims, seen, meta, N, k) == True{} : Bool} = (%Equal.sym(Mc.Img.Trie, meta, P, em) : {SIC.J(prims, seen, _, N, k) == True{} : Bool}; r2)
  (%Equal.sym(Mc.Img.Trie, cg, N, ec) : {SIC.J(prims, seen, meta, _, k) == True{} : Bool}; r3)

def SIC.w.at(+d: Nat, +prims: Mc.Img.Trie, +seen: Mc.Img.Trie, +meta: Mc.Img.Trie, +cg: Mc.Img.Trie, +w: SIC.W<d, prims, seen, meta, cg>, +k: List<&2, Word(8n)>) ->
  {SIC.J(prims, seen, meta, cg, k) == True{} : Bool}:
  match d:
    case 0n:
      match w:
        case SIC.W.init{+ds, +prefs, +ep, +es, +em, +ec}:
          SIC.init.ok(ds, prefs, prims, seen, meta, cg, k, ep, es, em, ec)
        case SIC.W.seen{+d0, _, _, _, +en, _}:
          Empty.absurd({SIC.J(prims, seen, meta, cg, k) == True{} : Bool}, SIC.z_ne_s(d0, en))
        case SIC.W.add{+d0, _, _, _, _, _, _, _, _, _, _, _, +en, _, _}:
          Empty.absurd({SIC.J(prims, seen, meta, cg, k) == True{} : Bool}, SIC.z_ne_s(d0, en))
    case 1n+p:
      match w:
        case SIC.W.init{+ds, +prefs, +ep, +es, +em, +ec}:
          SIC.init.ok(ds, prefs, prims, seen, meta, cg, k, ep, es, em, ec)
        case SIC.W.seen{+d0, +s0, +nm, +w0, +en, +es}:
          +w1 : SIC.W<p, prims, s0, meta, cg> = (%SIC.succ_inj(p, d0, en) : SIC.W<_, prims, s0, meta, cg>; w0)
          +r : {SIC.J(prims, Mc.Img.trie.add(s0, nm, 1), meta, cg, k) == True{} : Bool} =
            SIC.j.seen(prims, s0, k, nm, Mc.Img.trie.get(k, meta), Mc.Img.trie.get(k, cg), SIC.w.at(p, prims, s0, meta, cg, w1, k))
          (%Equal.sym(Mc.Img.Trie, seen, Mc.Img.trie.add(s0, nm, 1), es) : {SIC.J(prims, _, meta, cg, k) == True{} : Bool}; r)
        case SIC.W.add{+d0, +m0, +c0, +nm, +v0, +info, +w0, +hcg0, +hs1, +hprim, +hent, +hbyte, +en, +em, +ec}:
          +w1 : SIC.W<p, prims, seen, m0, c0> = (%SIC.succ_inj(p, d0, en) : SIC.W<_, prims, seen, m0, c0>; w0)
          +r : {SIC.J(prims, seen, Mc.Img.trie.add(m0, nm, v0), Mc.Img.trie.add(c0, nm, info), k) == True{} : Bool} =
            SIC.add.at(prims, seen, m0, c0, nm, v0, info, k, SIC.w.at(p, prims, seen, m0, c0, w1, k), hcg0, hs1, hprim, hent, hbyte)
          +r2 : {SIC.J(prims, seen, meta, Mc.Img.trie.add(c0, nm, info), k) == True{} : Bool} =
            (%Equal.sym(Mc.Img.Trie, meta, Mc.Img.trie.add(m0, nm, v0), em) : {SIC.J(prims, seen, _, Mc.Img.trie.add(c0, nm, info), k) == True{} : Bool}; r)
          (%Equal.sym(Mc.Img.Trie, cg, Mc.Img.trie.add(c0, nm, info), ec) : {SIC.J(prims, seen, meta, _, k) == True{} : Bool}; r2)

def SIC.inv.at(+prims: Mc.Img.Trie, +seen: Mc.Img.Trie, +meta: Mc.Img.Trie, +cg: Mc.Img.Trie,
  +inv: SIC.InvT<prims, seen, meta, cg>, +k: List<&2, Word(8n)>) -> {SIC.J(prims, seen, meta, cg, k) == True{} : Bool}:
  match inv:
    case SIC.InvT{+d, +w}:
      SIC.w.at(d, prims, seen, meta, cg, w, k)

def SIC.inv.add(+prims: Mc.Img.Trie, +seen: Mc.Img.Trie, +meta: Mc.Img.Trie, +cg: Mc.Img.Trie,
  +n: List<&2, Word(8n)>, +v0: U32, +info: U32,
  +inv: SIC.InvT<prims, seen, meta, cg>,
  +hcg0: {SIC.none(Mc.Img.trie.get(n, cg)) == True{} : Bool},
  +hs1: {SIC.nz(seen, n) == True{} : Bool},
  +hprim: {U32.is_eq(U32.and(Mc.Img.trie.find(meta, n), 255), 0) == True{} : Bool},
  +hent: {SIC.Ent(v0, info) == True{} : Bool},
  +hbyte: {U32.and(Mc.Img.trie.find(prims, n), 255) == Mc.Img.trie.find(prims, n) : U32}) ->
  SIC.InvT<prims, seen, Mc.Img.trie.add(meta, n, v0), Mc.Img.trie.add(cg, n, info)>:
  match inv:
    case SIC.InvT{+d, +w}:
      SIC.InvT{1n+d, SIC.W.add{d, meta, cg, n, v0, info, w, hcg0, hs1, hprim, hent, hbyte, {==}, {==}, {==}}}

# --- the invariant along Cg.compile_def ---

def SIC.Pre(+cid: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +k: List<&2, Word(8n)>) -> Bool:
  SIC.none(Mc.Img.trie.get(k, cg)) && SIC.nz(seen, k) && U32.is_lt(cid, 8192) &&
    U32.is_eq(U32.and(Mc.Img.trie.find(meta, k), 255), 0)

def SIC.inv.commit(ok: Bool, +prims: Mc.Img.Trie, +cid: U32, +bud0: U32, +bud1: U32, +seen: Mc.Img.Trie,
  +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>, +frs: List<&2, Nat>,
  +k: List<&2, Word(8n)>, +info: U32, +smeta: U32, +fn: Cr.Cir.Func, +ar: Nat, +nf: Nat,
  +inv: SIC.InvT<prims, seen, meta, cg>,
  +hcg0: {SIC.none(Mc.Img.trie.get(k, cg)) == True{} : Bool},
  +hs1: {SIC.nz(seen, k) == True{} : Bool},
  +hprim: {U32.is_eq(U32.and(Mc.Img.trie.find(meta, k), 255), 0) == True{} : Bool},
  +hent: {SIC.Ent(smeta, info) == True{} : Bool},
  +hbyte: {U32.and(Mc.Img.trie.find(prims, k), 255) == Mc.Img.trie.find(prims, k) : U32}) ->
  SIC.Inv(prims, Cg.Cg.compile_def.commit(ok, cid, bud0, bud1, seen, cg, meta, funcs, frs, k, info, smeta, fn, ar, nf)):
  match ok:
    case False{}:
      inv
    case True{}:
      SIC.inv.add(prims, seen, meta, cg, k, smeta, info, inv, hcg0, hs1, hprim, hent, hbyte)

def SIC.inv.built(res: Maybe<&2, Cg.Cg.Out>, +prims: Mc.Img.Trie, +k: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>, +frs: List<&2, Nat>,
  +inv: SIC.InvT<prims, seen, meta, cg>,
  +hcg0: {SIC.none(Mc.Img.trie.get(k, cg)) == True{} : Bool},
  +hs1: {SIC.nz(seen, k) == True{} : Bool},
  +hprim: {U32.is_eq(U32.and(Mc.Img.trie.find(meta, k), 255), 0) == True{} : Bool},
  +hbyte: {U32.and(Mc.Img.trie.find(prims, k), 255) == Mc.Img.trie.find(prims, k) : U32},
  +hid: {U32.is_lt(cid, 8192) == True{} : Bool},
  +h1: {Nat.is_ge(ar, 1n) == True{} : Bool},
  +h4: {Nat.is_le(ar, 4n) == True{} : Bool},
  +hqm: {U32.is_lt(qm, 16) == True{} : Bool}) ->
  SIC.Inv(prims, Cg.Cg.compile_def.built(res, k, ar, qm, Cg.Cg.pack_meta(cid, ar, qm), cid, bud, seen, cg, meta, funcs, frs)):
  match res:
    case None{}:
      inv
    case Some{Cg.Cg.Out{+body, +mr, +dp, _, +ue, +ul, +hnt}}:
      +wrapped = Cg.Cg.wrap_body(ar, ul, body)
      +bud1 = Cg.Cg.spend.stmt(wrapped, Cg.Cg.spend.nat(15n, bud))
      +fn : Cr.Cir.Func = Cr.Cir.Func{ar, Cg.Cg.nat_max(mr, Cg.Cg.r.first(ar)),
        wrapped, [Mc.M.g(Cg.Cg.r.st(ar)), Mc.M.g(Cg.Cg.r.res(ar))], [0, 0]}
      +info = Cg.Cg.pack_info(cid, ar, qm, dp, Bool.not(ue), hnt)
      +nf = Cg.Cg.frames.def(wrapped, frs, Nat.sub(U32.to_nat(cid), 1n))
      SIC.inv.commit(U32.is_ne(bud1, 0) && Nat.is_le(Cg.Cg.nat_max(mr, Cg.Cg.r.first(ar)), 64n) && Nat.is_le(nf, Cg.Cg.frames()), prims, cid, bud, bud1, seen, cg, meta, funcs, frs, k, info,
        Cg.Cg.pack_meta(cid, ar, qm), fn, ar, nf, inv, hcg0, hs1, hprim,
        SIC.ent.new(cid, ar, qm, dp, Bool.not(ue), hnt, hid, h1, h4, hqm), hbyte)

def SIC.inv.sig(sr: Cg.Cg.SigRes, +prims: Mc.Img.Trie, +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>, +frs: List<&2, Nat>,
  +inv: SIC.InvT<prims, seen, meta, cg>,
  +hcg0: {SIC.none(Mc.Img.trie.get(k, cg)) == True{} : Bool},
  +hs1: {SIC.nz(seen, k) == True{} : Bool},
  +hprim: {U32.is_eq(U32.and(Mc.Img.trie.find(meta, k), 255), 0) == True{} : Bool},
  +hbyte: {U32.and(Mc.Img.trie.find(prims, k), 255) == Mc.Img.trie.find(prims, k) : U32},
  +hid: {U32.is_lt(cid, 8192) == True{} : Bool},
  +hsr: {CS.Sig.ok(sr) == True{} : Bool}) ->
  SIC.Inv(prims, Cg.Cg.compile_def.sig(sr, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, frs)):
  match sr:
    case Cg.Cg.SigRes.ok{+ar, +qm}:
      +h14 = K.bool.and_l(Nat.is_ge(ar, 1n) && Nat.is_le(ar, 4n), U32.is_lt(qm, 16), hsr)
      +hqm = K.bool.and_r(Nat.is_ge(ar, 1n) && Nat.is_le(ar, 4n), U32.is_lt(qm, 16), hsr)
      +h1 = K.bool.and_l(Nat.is_ge(ar, 1n), Nat.is_le(ar, 4n), h14)
      +h4 = K.bool.and_r(Nat.is_ge(ar, 1n), Nat.is_le(ar, 4n), h14)
      +smeta = Cg.Cg.pack_meta(cid, ar, qm)
      +ctx : Cg.Cg.Ctx = Cg.Cg.Ctx{k, at, smeta, ar, qm, ids, refs, rc, meta, consts, cg}
      SIC.inv.built(
        Cg.Cg.tres.out(Cg.Cg.tree(128n, ctx, Nil{}, Nil{}, Nil{}, 0n, Cg.Cg.r.first(ar), Cg.Cg.TTask.tree{v})),
        prims, k, ar, qm, cid, bud, seen, cg, meta, funcs, frs, inv, hcg0, hs1, hprim, hbyte, hid, h1, h4, hqm)
    case Cg.Cg.SigRes.bad{}:
      inv
    case Cg.Cg.SigRes.any{}:
      inv

def SIC.inv.if(ok: Bool, +prims: Mc.Img.Trie, +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>, +frs: List<&2, Nat>,
  +inv: SIC.InvT<prims, seen, meta, cg>,
  hpre: @+hok:{ok == True{} : Bool} -> {SIC.Pre(cid, seen, cg, meta, k) == True{} : Bool},
  +hbyte: {U32.and(Mc.Img.trie.find(prims, k), 255) == Mc.Img.trie.find(prims, k) : U32}) ->
  SIC.Inv(prims, Cg.Cg.compile_def.if(ok, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, frs)):
  match ok:
    case False{}:
      inv
    case True{}:
      +hp = hpre({==})
      +A = SIC.none(Mc.Img.trie.get(k, cg))
      +B = SIC.nz(seen, k)
      +C = U32.is_lt(cid, 8192)
      +D = U32.is_eq(U32.and(Mc.Img.trie.find(meta, k), 255), 0)
      SIC.inv.sig(Cg.Cg.sig.go(v, 0n, 0n, 0), prims, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, frs, inv,
        IP.img.bool.and4_1(A, B, C, D, hp), IP.img.bool.and4_2(A, B, C, D, hp), IP.img.bool.and4_4(A, B, C, D, hp), hbyte,
        IP.img.bool.and4_3(A, B, C, D, hp), CPf.sig.ok(v))

def SIC.not_false(b: Bool, +h: {Bool.not(b) == False{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.bool.tf({False{} == True{} : Bool}, h)

def SIC.inv.step.gen(+prims: Mc.Img.Trie, +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32, +sz: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie, acc: Cg.Cg.LoopAcc,
  +eb: {U32.and(Mc.Img.trie.find(prims, k), 255) == Mc.Img.trie.find(prims, k) : U32},
  +inv: SIC.Inv(prims, acc)) ->
  SIC.Inv(prims, Cg.Cg.compile_def(k, v, at, sz, ids, refs, rc, consts, acc)):
  match acc:
    case Cg.Cg.LoopAcc{+cid, +bud, +seen, +cg, +meta, +funcs, +frs}:
      +seen1 = Mc.Img.trie.add(seen, k, 1)
      +is_dup = U32.is_ne(Mc.Img.trie.find(seen, k), 0)
      +is_prim = U32.is_ne(U32.and(Mc.Img.trie.find(meta, k), 255), 0)
      +ok_size = U32.is_le(sz, 640) && U32.is_lt(cid, 8000)
      +takes = Cg.Cg.takes_term(v)
      +ok = Bool.not(is_dup) && Bool.not(is_prim) && ok_size && takes
      +hj = SIC.inv.at(prims, seen, meta, cg, inv, k)
      +inv1 = SIC.inv.seen(prims, seen, meta, cg, k, inv)
      +gm = Mc.Img.trie.get(k, meta)
      +gc = Mc.Img.trie.get(k, cg)
      +A = SIC.none(gc) || SIC.nz(seen, k)
      +B = SIC.none(Mc.Img.trie.get(k, seen)) || SIC.nz(seen, k)
      +C = U32.is_eq(Mv.Disp.id(Mc.Img.trie.find.of(gm)), 0) || SIC.Ent(Mc.Img.trie.find.of(gm), Mc.Img.trie.find.of(gc))
      +D = U32.is_zero(Mc.Img.trie.find(prims, k)) || U32.is_eq(Mc.Img.trie.find.of(gm), Mc.Img.trie.find(prims, k))
      +ha = IP.img.bool.and4_1(A, B, C, D, hj)
      +hb = IP.img.bool.and4_2(A, B, C, D, hj)
      SIC.inv.if(ok, prims, k, v, at, ids, refs, rc, consts, cid, bud, seen1, cg, meta, funcs, frs, inv1,
        +hok => (
          +hl = K.bool.and_l((Bool.not(is_dup) && Bool.not(is_prim)) && ok_size, takes, hok)
          +hpair = K.bool.and_l(Bool.not(is_dup) && Bool.not(is_prim), ok_size, hl)
          +hos = K.bool.and_r(Bool.not(is_dup) && Bool.not(is_prim), ok_size, hl)
          +hnd = K.bool.and_l(Bool.not(is_dup), Bool.not(is_prim), hpair)
          +hnp = K.bool.and_r(Bool.not(is_dup), Bool.not(is_prim), hpair)
          +hdup : {SIC.nz(seen, k) == False{} : Bool} = K.bool.not_t(is_dup, hnd)
          +hprim : {U32.is_eq(U32.and(Mc.Img.trie.find(meta, k), 255), 0) == True{} : Bool} =
            SIC.not_false(U32.is_eq(U32.and(Mc.Img.trie.find(meta, k), 255), 0), K.bool.not_t(is_prim, hnp))
          +hlt = K.bool.and_r(U32.is_le(sz, 640), U32.is_lt(cid, 8000), hos)
          +hid = SL.sl.cid_lt8192(cid, hlt)
          +hcg0 = K.bool.case(SIC.none(gc), {SIC.none(gc) == True{} : Bool},
            +ht => ht,
            +hf => K.bool.tf2({SIC.none(gc) == True{} : Bool}, SIC.nz(seen, k),
              (%hf : {Bool.or(_, SIC.nz(seen, k)) == True{} : Bool}; ha), hdup))
          +hs1 = SIC.nz_add_self(seen, k, hb)
          IP.img.bool.and4_i(SIC.none(gc), SIC.nz(seen1, k), U32.is_lt(cid, 8192),
            U32.is_eq(U32.and(Mc.Img.trie.find(meta, k), 255), 0), hcg0, hs1, hid, hprim)),
        eb)

def SIC.inv.step(+ds: List<&2, Bk.Def>, +prefs: Mc.Img.Trie, +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32, +sz: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie, acc: Cg.Cg.LoopAcc,
  +inv: SIC.Inv(Mc.Img.prims(ds, prefs), acc)) ->
  SIC.Inv(Mc.Img.prims(ds, prefs), Cg.Cg.compile_def(k, v, at, sz, ids, refs, rc, consts, acc)):
  SIC.inv.step.gen(Mc.Img.prims(ds, prefs), k, v, at, sz, ids, refs, rc, consts, acc,
    IP.st.tr.all_byte.unf(Mc.Img.prims(ds, prefs), k, IP.st.prims.byte(ds, prefs, k)), inv)

def SIC.inv.defs.gen(dl: List<&2, Bk.Def>, el: List<&2, Mc.Img.Def>, +ds: List<&2, Bk.Def>, +prefs: Mc.Img.Trie, +P: Mc.Img.Trie,
  +eP: {Mc.Img.prims(ds, prefs) == P : Mc.Img.Trie},
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie, +acc: Cg.Cg.LoopAcc,
  +inv: SIC.Inv(P, acc)) ->
  SIC.Inv(P, Cg.Cg.compile_defs(dl, el, ids, refs, rc, consts, acc)):
  match dl el:
    case Con{Bk.Def{+k, _, +v, _}, rds} Con{Mc.Img.Def{_, +at, +upto}, res}:
      +acc1 = Cg.Cg.compile_def(k, v, at, U32.sub(upto, at), ids, refs, rc, consts, acc)
      +hb = {(%eP : {U32.and(Mc.Img.trie.find(_, k), 255) == Mc.Img.trie.find(_, k) : U32};
        IP.st.tr.all_byte.unf(Mc.Img.prims(ds, prefs), k, IP.st.prims.byte(ds, prefs, k))) :
        {U32.and(Mc.Img.trie.find(P, k), 255) == Mc.Img.trie.find(P, k) : U32}}
      SIC.inv.defs.gen(rds, res, ds, prefs, P, eP, ids, refs, rc, consts, acc1,
        SIC.inv.step.gen(P, k, v, at, U32.sub(upto, at), ids, refs, rc, consts, acc, hb, inv))
    case Nil{} _:
      inv
    case Con{_, _} Nil{}:
      inv

def SIC.inv.defs(dl: List<&2, Bk.Def>, el: List<&2, Mc.Img.Def>, +ds: List<&2, Bk.Def>, +prefs: Mc.Img.Trie,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie, +acc: Cg.Cg.LoopAcc,
  +inv: SIC.Inv(Mc.Img.prims(ds, prefs), acc)) ->
  SIC.Inv(Mc.Img.prims(ds, prefs), Cg.Cg.compile_defs(dl, el, ids, refs, rc, consts, acc)):
  SIC.inv.defs.gen(dl, el, ds, prefs, Mc.Img.prims(ds, prefs), {==}, ids, refs, rc, consts, acc, inv)

def SIC.inv.init(+ds: List<&2, Bk.Def>, +prefs: Mc.Img.Trie) ->
  SIC.InvT<Mc.Img.prims(ds, prefs), Mc.Img.Trie.none{}, Mc.Img.prims(ds, prefs), Mc.Img.Trie.none{}>:
  SIC.InvT{0n, SIC.W.init{ds, prefs, {==}, {==}, {==}, {==}}}

# the invariant at the end of Cg.compile's loop
# an InvT is the Inv of a loop accumulator that holds its tries, at abstract tries
def SIC.inv.of(+prims: Mc.Img.Trie, +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie,
  +funcs: List<&2, Cg.Cg.Compiled>, +frs: List<&2, Nat>, +h: SIC.InvT<prims, seen, meta, cg>) ->
  SIC.Inv(prims, Cg.Cg.LoopAcc{cid, bud, seen, cg, meta, funcs, frs}):
  h

def SIC.inv.ok(+ds: List<&2, Bk.Def>) -> SIC.Inv(Hp.CgMeta.prims(ds), Hp.CgMeta.accum(ds)):
  +prims0 = Mc.Img.prims(ds, Hp.CgMeta.refs(ds))
  +acc0 : Cg.Cg.LoopAcc = Cg.Cg.LoopAcc{1, 524288, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, Hp.CgMeta.prims(ds), Nil{}, Nil{}}
  +eacc : {Cg.Cg.compile_defs(ds, Hp.CgMeta.es(ds), Hp.CgMeta.ids(ds), Hp.CgMeta.refs(ds), Hp.CgMeta.rc(ds), Hp.CgMeta.consts(ds), acc0) ==
    Hp.CgMeta.accum(ds) : Cg.Cg.LoopAcc} = {==}
  %Equal.sym(Mc.Img.Trie, Hp.CgMeta.prims(ds), prims0, Hp.CgMeta.prims.eq(ds)) : SIC.Inv(_, Hp.CgMeta.accum(ds))
  %eacc : SIC.Inv(prims0, _)
  SIC.inv.defs(ds, Hp.CgMeta.es(ds), ds, Hp.CgMeta.refs(ds), Hp.CgMeta.ids(ds), Hp.CgMeta.refs(ds), Hp.CgMeta.rc(ds),
    Hp.CgMeta.consts(ds), acc0,
    SIC.inv.of(prims0, 1, 524288, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, Hp.CgMeta.prims(ds), Nil{}, Nil{},
      (%Equal.sym(Mc.Img.Trie, Hp.CgMeta.prims(ds), prims0, Hp.CgMeta.prims.eq(ds)) :
        SIC.InvT<prims0, Mc.Img.Trie.none{}, _, Mc.Img.Trie.none{}>; SIC.inv.init(ds, Hp.CgMeta.refs(ds)))))

def SIC.mc.of(+prims: Mc.Img.Trie, +seen: Mc.Img.Trie, +meta: Mc.Img.Trie, +cg: Mc.Img.Trie,
  +inv: SIC.InvT<prims, seen, meta, cg>) -> SIC.MetaCg(meta, cg):
  +k => +hi =>
    +gm = Mc.Img.trie.get(k, meta)
    +gc = Mc.Img.trie.get(k, cg)
    +A = SIC.none(gc) || SIC.nz(seen, k)
    +B = SIC.none(Mc.Img.trie.get(k, seen)) || SIC.nz(seen, k)
    +C = U32.is_eq(Mv.Disp.id(Mc.Img.trie.find.of(gm)), 0) || SIC.Ent(Mc.Img.trie.find.of(gm), Mc.Img.trie.find.of(gc))
    +D = U32.is_zero(Mc.Img.trie.find(prims, k)) || U32.is_eq(Mc.Img.trie.find.of(gm), Mc.Img.trie.find(prims, k))
    +hc = IP.img.bool.and4_3(A, B, C, D, SIC.inv.at(prims, seen, meta, cg, inv, k))
    K.bool.case(U32.is_eq(Mv.Disp.id(Mc.Img.trie.find(meta, k)), 0),
      {SIC.Ent(Mc.Img.trie.find(meta, k), Mc.Img.trie.find(cg, k)) == True{} : Bool},
      +ht => K.bool.ff({SIC.Ent(Mc.Img.trie.find(meta, k), Mc.Img.trie.find(cg, k)) == True{} : Bool}, (%ht : {Bool.not(_) == True{} : Bool}; hi)),
      +hf => (%hf : {Bool.or(_, SIC.Ent(Mc.Img.trie.find(meta, k), Mc.Img.trie.find(cg, k))) == True{} : Bool}; hc))

def SIC.pl.of(+prims: Mc.Img.Trie, +seen: Mc.Img.Trie, +meta: Mc.Img.Trie, +cg: Mc.Img.Trie,
  +inv: SIC.InvT<prims, seen, meta, cg>, +k: List<&2, Word(8n)>) ->
  {U32.is_zero(Mc.Img.trie.find(prims, k)) || U32.is_eq(Mc.Img.trie.find(meta, k), Mc.Img.trie.find(prims, k)) == True{} : Bool}:
  +gm = Mc.Img.trie.get(k, meta)
  +gc = Mc.Img.trie.get(k, cg)
  +A = SIC.none(gc) || SIC.nz(seen, k)
  +B = SIC.none(Mc.Img.trie.get(k, seen)) || SIC.nz(seen, k)
  +C = U32.is_eq(Mv.Disp.id(Mc.Img.trie.find.of(gm)), 0) || SIC.Ent(Mc.Img.trie.find.of(gm), Mc.Img.trie.find.of(gc))
  +D = U32.is_zero(Mc.Img.trie.find(prims, k)) || U32.is_eq(Mc.Img.trie.find.of(gm), Mc.Img.trie.find(prims, k))
  IP.img.bool.and4_4(A, B, C, D, SIC.inv.at(prims, seen, meta, cg, inv, k))

def SIC.inv.mc(+prims: Mc.Img.Trie, acc: Cg.Cg.LoopAcc, +inv: SIC.Inv(prims, acc)) ->
  SIC.MetaCg(SIC.acc.meta(acc), SIC.acc.cg(acc)):
  match acc:
    case Cg.Cg.LoopAcc{_, _, +seen, +cg, +meta, _, +frs}:
      SIC.mc.of(prims, seen, meta, cg, inv)

def SIC.inv.pl(+prims: Mc.Img.Trie, acc: Cg.Cg.LoopAcc, +inv: SIC.Inv(prims, acc), +k: List<&2, Word(8n)>) ->
  {U32.is_zero(Mc.Img.trie.find(prims, k)) || U32.is_eq(Mc.Img.trie.find(SIC.acc.meta(acc), k), Mc.Img.trie.find(prims, k)) == True{} : Bool}:
  match acc:
    case Cg.Cg.LoopAcc{_, _, +seen, +cg, +meta, _, +frs}:
      SIC.pl.of(prims, seen, meta, cg, inv, k)

def SIC.inv.mc2(+prims: Mc.Img.Trie, +acc: Cg.Cg.LoopAcc, +inv: SIC.Inv(prims, acc), +meta: Mc.Img.Trie, +cg: Mc.Img.Trie,
  +em: {SIC.acc.meta(acc) == meta : Mc.Img.Trie}, +ec: {SIC.acc.cg(acc) == cg : Mc.Img.Trie}) -> SIC.MetaCg(meta, cg):
  %em : SIC.MetaCg(_, cg)
  %ec : SIC.MetaCg(SIC.acc.meta(acc), _)
  SIC.inv.mc(prims, acc, inv)

def SIC.inv.pl2(+prims: Mc.Img.Trie, +acc: Cg.Cg.LoopAcc, +inv: SIC.Inv(prims, acc), +meta: Mc.Img.Trie,
  +em: {SIC.acc.meta(acc) == meta : Mc.Img.Trie}, +k: List<&2, Word(8n)>) ->
  {U32.is_zero(Mc.Img.trie.find(prims, k)) || U32.is_eq(Mc.Img.trie.find(meta, k), Mc.Img.trie.find(prims, k)) == True{} : Bool}:
  %em : {U32.is_zero(Mc.Img.trie.find(prims, k)) || U32.is_eq(Mc.Img.trie.find(_, k), Mc.Img.trie.find(prims, k)) == True{} : Bool}
  SIC.inv.pl(prims, acc, inv, k)

def SIC.eq.meta(+ds: List<&2, Bk.Def>) -> {SIC.acc.meta(Hp.CgMeta.accum(ds)) == Img.SI.meta(ds) : Mc.Img.Trie}:
  Equal.sym(Mc.Img.Trie, Hp.CgMeta(ds), Hp.CgMeta.acc(Hp.CgMeta.accum(ds)), Hp.CgMeta.eq(ds))

def SIC.eq.cg(+ds: List<&2, Bk.Def>) -> {SIC.acc.cg(Hp.CgMeta.accum(ds)) == SL.sl.cg(ds) : Mc.Img.Trie}:
  {==}

def SIC.inv.ok_si(+ds: List<&2, Bk.Def>) -> SIC.Inv(Img.SI.prims(ds), Hp.CgMeta.accum(ds)):
  SIC.inv.ok(ds)

# THEOREM (disp's rdp.st.mc): the meta's dispatch fields are the cg trie's
def SIC.mc(+ds: List<&2, Bk.Def>) -> SIC.MetaCg(Img.SI.meta(ds), SL.sl.cg(ds)):
  SIC.inv.mc2(Hp.CgMeta.prims(ds), Hp.CgMeta.accum(ds), SIC.inv.ok(ds), Img.SI.meta(ds), SL.sl.cg(ds),
    SIC.eq.meta(ds), SIC.eq.cg(ds))

# L': a prim's meta is its prim id
def SIC.pl(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) ->
  {U32.is_zero(Mc.Img.trie.find(Img.SI.prims(ds), k)) ||
    U32.is_eq(Mc.Img.trie.find(Img.SI.meta(ds), k), Mc.Img.trie.find(Img.SI.prims(ds), k)) == True{} : Bool}:
  SIC.inv.pl2(Img.SI.prims(ds), Hp.CgMeta.accum(ds), SIC.inv.ok_si(ds), Img.SI.meta(ds), SIC.eq.meta(ds), k)

# --- rdp.st.imf: an intact image keeps the codegen meta of its Ref cells ---

def SIC.snap.get(n: Nat, +c: U32, +rq: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells, +d: U32,
  +ha: {Hp.ImgOK.snap.go(n, c, rq, x, meta, m0, m) == True{} : Bool},
  hlo: N.Le(U32.to_nat(c), U32.to_nat(d)), hhi: N.Le(1n+U32.to_nat(d), Nat.add(U32.to_nat(c), n))) ->
  {Hp.ImgOK.snap.cell(rq, x, meta, m0, m, d) == True{} : Bool}:
  match n:
    case 0n:
      +hbad = {(%N.add_zero(U32.to_nat(c)) : N.Le(1n+U32.to_nat(d), _); hhi) : N.Le(1n+U32.to_nat(d), U32.to_nat(c))}
      Empty.absurd({Hp.ImgOK.snap.cell(rq, x, meta, m0, m, d) == True{} : Bool},
        N.not_succ_le(U32.to_nat(d), N.le_trans(1n+U32.to_nat(d), U32.to_nat(c), U32.to_nat(d), hbad, hlo)))
    case 1n+(+j):
      K.bool.case(U32.is_eq(c, d), {Hp.ImgOK.snap.cell(rq, x, meta, m0, m, d) == True{} : Bool},
        heq =>
          +ecd = IP.img.u32.eq_ok(c, d, heq)
          %ecd : {Hp.ImgOK.snap.cell(rq, x, meta, m0, m, _) == True{} : Bool}
          K.bool.and_l(Hp.ImgOK.snap.cell(rq, x, meta, m0, m, c), Hp.ImgOK.snap.go(j, U32.inc(c), rq, x, meta, m0, m), ha),
        hne =>
          +hlt = IP.img.u32.le_ne_lt(c, d, hlo, hne)
          +einc = IP.img.u32.inc_nat(c, d, hlt)
          +hlo2 = {(%Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc) : N.Le(_, U32.to_nat(d)); hlt) : N.Le(U32.to_nat(U32.inc(c)), U32.to_nat(d))}
          +hhi1 = {(%N.add_succ_r(U32.to_nat(c), j) : N.Le(1n+U32.to_nat(d), _); hhi) : N.Le(1n+U32.to_nat(d), 1n+Nat.add(U32.to_nat(c), j))}
          +hhi2 = {(%Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc) : N.Le(1n+U32.to_nat(d), Nat.add(_, j)); hhi1) : N.Le(1n+U32.to_nat(d), Nat.add(U32.to_nat(U32.inc(c)), j))}
          SIC.snap.get(j, U32.inc(c), rq, x, meta, m0, m, d,
            K.bool.and_r(Hp.ImgOK.snap.cell(rq, x, meta, m0, m, c), Hp.ImgOK.snap.go(j, U32.inc(c), rq, x, meta, m0, m), ha), hlo2, hhi2))

# the snap of an image cell (1 to 282, 308 to im)
def SIC.snap.at(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32,
  +hcg: {Hp.ImgOK.cgw(x, meta, m) == True{} : Bool},
  +h1: N.Le(1n, U32.to_nat(c)), +hle: N.Le(U32.to_nat(c), U32.to_nat(Hp.Cx.im(x))),
  +h307: N.Le(307n, U32.to_nat(Hp.Cx.im(x))),
  +hR: {(U32.is_le(c, 282) || U32.is_le(308, c)) == True{} : Bool}) ->
  {Hp.ImgOK.snap.cell(True{}, x, meta, Hp.ImgOK.img0(x), m, c) == True{} : Bool}:
  +Kn = U32.to_nat(Hp.Cx.im(x))
  +A = Hp.ImgOK.snap.go(282n, 1, True{}, x, meta, Hp.ImgOK.img0(x), m)
  +B = Hp.ImgOK.snap.go(Nat.sub(Kn, 307n), Mc.I.book(), True{}, x, meta, Hp.ImgOK.img0(x), m)
  +hcg : {A && B == True{} : Bool} = (%Hp.ImgOK.cgw.eq(x, meta, m) : {_ == True{} : Bool}; hcg)
  K.bool.case(U32.is_le(c, 282), {Hp.ImgOK.snap.cell(True{}, x, meta, Hp.ImgOK.img0(x), m, c) == True{} : Bool},
    +hl =>
      +hhi : N.Le(1n+U32.to_nat(c), Nat.add(U32.to_nat(1), 282n)) = IP.img.u32.le_le(c, 282, hl)
      SIC.snap.get(282n, 1, True{}, x, meta, Hp.ImgOK.img0(x), m, c, K.bool.and_l(A, B, hcg), h1, hhi),
    +hnl =>
      +hge : {U32.is_le(308, c) == True{} : Bool} = (%hnl : {Bool.or(_, U32.is_le(308, c)) == True{} : Bool}; hR)
      +eas = IP.img.nat.add_sub(Kn, 307n, h307)
      +hc2 = N.le_rw_r(U32.to_nat(c), Kn, Nat.add(307n, Nat.sub(Kn, 307n)),
        Equal.sym(Nat, Nat.add(307n, Nat.sub(Kn, 307n)), Kn, eas), hle)
      +hhi : N.Le(1n+U32.to_nat(c), Nat.add(U32.to_nat(Mc.I.book()), Nat.sub(Kn, 307n))) = hc2
      +hlo : N.Le(U32.to_nat(Mc.I.book()), U32.to_nat(c)) = IP.img.u32.le_le(308, c, hge)
      SIC.snap.get(Nat.sub(Kn, 307n), Mc.I.book(), True{}, x, meta, Hp.ImgOK.img0(x), m, c, K.bool.and_r(A, B, hcg),
        hlo, hhi))

# a Ref field 3 under the meta keeps that after its low 8 bits
def SIC.v.low(+ds: List<&2, Bk.Def>, +nm: List<&2, Word(8n)>, +f: U32,
  +hv: {SS.V.ref.meta(Img.SI.meta(ds), f, nm) == True{} : Bool}) ->
  {SS.V.ref.meta(Img.SI.meta(ds), U32.and(f, 255), nm) == True{} : Bool}:
  +M = Mc.Img.trie.find(Img.SI.meta(ds), nm)
  +P = Mc.Img.trie.find(Img.SI.prims(ds), nm)
  K.bool.case(U32.is_zero(f), {SS.V.ref.meta(Img.SI.meta(ds), U32.and(f, 255), nm) == True{} : Bool},
    +hz =>
      +ef = K.u32.is_zero_t(f, hz)
      %Equal.sym(U32, f, 0, ef) : {SS.V.ref.meta(Img.SI.meta(ds), U32.and(_, 255), nm) == True{} : Bool}
      {==},
    +hnz =>
      +hm : {U32.is_eq(f, M) == True{} : Bool} = (%hnz : {Bool.or(_, U32.is_eq(f, M)) == True{} : Bool}; hv)
      +efm = IP.img.u32.eq_ok(f, M, hm)
      +elow = Img.si.metalow.at(Img.SI.prims(ds), Img.SI.meta(ds), Img.SI.meta_low.ok(ds), nm)
      +e1 : {U32.and(f, 255) == P : U32} =
        Equal.trans(U32, U32.and(f, 255), U32.and(M, 255), P,
          Equal.cong(U32, U32, z => U32.and(z, 255), f, M, efm), elow)
      +hpl = SIC.pl(ds, nm)
      +hP : {SS.V.ref.meta(Img.SI.meta(ds), P, nm) == True{} : Bool} =
        K.bool.case(U32.is_zero(P), {SS.V.ref.meta(Img.SI.meta(ds), P, nm) == True{} : Bool},
          +hpz => K.bool.or_l(U32.is_zero(P), U32.is_eq(P, M), hpz),
          +hpnz =>
            +hmp : {U32.is_eq(M, P) == True{} : Bool} = (%hpnz : {Bool.or(_, U32.is_eq(M, P)) == True{} : Bool}; hpl)
            +emp = IP.img.u32.eq_ok(M, P, hmp)
            K.bool.or_r(U32.is_zero(P), U32.is_eq(P, M),
              (%emp : {U32.is_eq(_, M) == True{} : Bool}; IP.img.u32.eq_refl(M))))
      %Equal.sym(U32, U32.and(f, 255), P, e1) : {SS.V.ref.meta(Img.SI.meta(ds), _, nm) == True{} : Bool}
      hP)

# a Ref cell of m: its field 3 under the meta
def SIC.rm.v(+ds: List<&2, Bk.Def>, +k: U32, +first: U32, +m1: Cr.Cir.Cells, +m: Cr.Cir.Cells, +c: U32,
  +nm: List<&2, Word(8n)>,
  +etm: {Hp.V.img.at(I.Cx.terms(ds), c) == Some{Bk.Term.Ref{nm}} : Maybe<&2, Bk.Term>},
  +h1: N.Le(1n, U32.to_nat(c)), +hle: N.Le(U32.to_nat(c), U32.to_nat(k)), +h307: N.Le(307n, U32.to_nat(k)),
  +hR: {(U32.is_le(c, 282) || U32.is_le(308, c)) == True{} : Bool},
  +hT1: {Bool.not(U32.is_eq(Hp.Tg(m1, c), Mc.T.ref())) || SS.V.ref.meta(Img.SI.meta(ds), Hp.Fd(3n, m1, c), nm) == True{} : Bool},
  +hr: {U32.is_eq(Hp.Tg(m, c), Mc.T.ref()) == True{} : Bool},
  +ecells: {VM.StripCells(m1) == Hp.ImgOK.img0(I.Cx.of(ds, k, first)) : Cr.Cir.Cells},
  +hcg: {Hp.ImgOK.cg(I.Cx.of(ds, k, first), m) == True{} : Bool}) ->
  {SS.V.ref.meta(Img.SI.meta(ds), Hp.Fd(3n, m, c), nm) == True{} : Bool}:
  +x = I.Cx.of(ds, k, first)
  +meta = Img.SI.meta(ds)
  +m0 = Hp.ImgOK.img0(x)
  +hsc = SIC.snap.at(x, meta, m, c, hcg, h1, hle, h307, hR)
  +F0 = U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m0, c))
  +F2 = U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m0, c))
  +a = Hp.Fd(3n, m, c)
  +b = Hp.Fd(3n, m0, c)
  +mt = Hp.V.img.at(I.Cx.terms(ds), c)
  +S = Hp.ImgOK.snap.f3(U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()) || U32.is_eq(Hp.Tg(m0, c), Mc.K.free()),
    True{} && U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()), meta, a, b, mt)
  +h012 = K.bool.and_l(F0 && F2, S, hsc)
  +hS = K.bool.and_r(F0 && F2, S, hsc)
  +e0 = IP.img.u32.eq_ok(Hp.Fd(0n, m, c), Hp.Fd(0n, m0, c), K.bool.and_l(F0, F2, h012))
  +etg0 : {Hp.Tg(m0, c) == Hp.Tg(m, c) : U32} =
    Equal.cong(U32, U32, z => U32.and(z, 63), Hp.Fd(0n, m0, c), Hp.Fd(0n, m, c),
      Equal.sym(U32, Hp.Fd(0n, m, c), Hp.Fd(0n, m0, c), e0))
  +hr0 : {U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()) == True{} : Bool} =
    (%Equal.sym(U32, Hp.Tg(m0, c), Hp.Tg(m, c), etg0) : {U32.is_eq(_, Mc.T.ref()) == True{} : Bool}; hr)
  +hSa : {Hp.ImgOK.snap.f3(True{}, True{} && U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()), meta, a, b, mt) == True{} : Bool} =
    (%hr0 : {Hp.ImgOK.snap.f3(Bool.or(_, U32.is_eq(Hp.Tg(m0, c), Mc.K.free())),
      True{} && U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()), meta, a, b, mt) == True{} : Bool}; hS)
  +hS1 : {Hp.ImgOK.snap.f3(True{}, True{}, meta, a, b, mt) == True{} : Bool} =
    (%hr0 : {Hp.ImgOK.snap.f3(True{}, Bool.and(True{}, _), meta, a, b, mt) == True{} : Bool}; hSa)
  +ef0 : {Hp.Fd(0n, m0, c) == Hp.Fd(0n, m1, c) : U32} =
    Equal.trans(U32, Hp.Fd(0n, m0, c), Hp.Fd(0n, VM.StripCells(m1), c), Hp.Fd(0n, m1, c),
      Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(0n, z, c), m0, VM.StripCells(m1),
        Equal.sym(Cr.Cir.Cells, VM.StripCells(m1), m0, ecells)),
      VM.vm.strip_fd0(m1, c))
  +hr1 : {U32.is_eq(Hp.Tg(m1, c), Mc.T.ref()) == True{} : Bool} =
    (%ef0 : {U32.is_eq(U32.and(_, 63), Mc.T.ref()) == True{} : Bool}; hr0)
  +hv1 : {SS.V.ref.meta(meta, Hp.Fd(3n, m1, c), nm) == True{} : Bool} =
    (%hr1 : {Bool.or(Bool.not(_), SS.V.ref.meta(meta, Hp.Fd(3n, m1, c), nm)) == True{} : Bool}; hT1)
  +L = U32.and(Hp.Fd(3n, m1, c), 255)
  +hL = SIC.v.low(ds, nm, Hp.Fd(3n, m1, c), hv1)
  +eb : {b == L : U32} =
    Equal.trans(U32, b, Hp.Fd(3n, VM.StripCells(m1), c), L,
      Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(3n, z, c), m0, VM.StripCells(m1),
        Equal.sym(Cr.Cir.Cells, VM.StripCells(m1), m0, ecells)),
      VM.vm.strip_fd3_ref(m1, c, hr1))
  +hb : {SS.V.ref.meta(meta, b, nm) == True{} : Bool} =
    (%Equal.sym(U32, b, L, eb) : {SS.V.ref.meta(meta, _, nm) == True{} : Bool}; hL)
  +ebb : {U32.and(b, 255) == b : U32} =
    Equal.trans(U32, U32.and(b, 255), U32.and(L, 255), b,
      Equal.cong(U32, U32, z => U32.and(z, 255), b, L, eb),
      Equal.trans(U32, U32.and(L, 255), L, b, IP.img.cg.and_idemp(Hp.Fd(3n, m1, c), 255), Equal.sym(U32, b, L, eb)))
  +B2 = U32.is_eq(a, U32.and(b, 255))
  +C3 = U32.is_eq(U32.and(a, 255), U32.and(b, 255))
  +D3 = Bool.not(True{}) || Hp.ImgOK.mb.refmeta(meta, a, mt)
  K.bool.case(U32.is_eq(a, b), {SS.V.ref.meta(meta, a, nm) == True{} : Bool},
    +h1a =>
      +eab = IP.img.u32.eq_ok(a, b, h1a)
      %Equal.sym(U32, a, b, eab) : {SS.V.ref.meta(meta, _, nm) == True{} : Bool}
      hb,
    +h1n => K.bool.case(B2, {SS.V.ref.meta(meta, a, nm) == True{} : Bool},
      +h2a =>
        +eab2 = IP.img.u32.eq_ok(a, U32.and(b, 255), h2a)
        +eab3 = Equal.trans(U32, a, U32.and(b, 255), b, eab2, ebb)
        %Equal.sym(U32, a, b, eab3) : {SS.V.ref.meta(meta, _, nm) == True{} : Bool}
        hb,
      +h2n =>
        +hx1 : {Bool.or(Bool.or(False{}, B2), Bool.and(C3, D3)) == True{} : Bool} =
          (%h1n : {Bool.or(Bool.or(_, B2), Bool.and(C3, D3)) == True{} : Bool}; hS1)
        +hx2 : {Bool.and(C3, D3) == True{} : Bool} =
          (%h2n : {Bool.or(Bool.or(False{}, _), Bool.and(C3, D3)) == True{} : Bool}; hx1)
        +hmt : {Hp.ImgOK.mb.refmeta(meta, a, mt) == True{} : Bool} = K.bool.and_r(C3, D3, hx2)
        %etm : {Hp.ImgOK.mb.refmeta(meta, a, _) == True{} : Bool}
        hmt))

def SIC.rm.ref(+ds: List<&2, Bk.Def>, +k: U32, +first: U32, +m1: Cr.Cir.Cells, +m: Cr.Cir.Cells, +c: U32,
  +nm: List<&2, Word(8n)>,
  +etm: {Hp.V.img.at(I.Cx.terms(ds), c) == Some{Bk.Term.Ref{nm}} : Maybe<&2, Bk.Term>},
  +h1: N.Le(1n, U32.to_nat(c)), +hle: N.Le(U32.to_nat(c), U32.to_nat(k)), +h307: N.Le(307n, U32.to_nat(k)),
  +he1: {VM.RefMetaOk.entry(I.Cx.of(ds, k, first), Img.SI.meta(ds), m1, c, Bk.Term.Ref{nm}) == True{} : Bool},
  +ecells: {VM.StripCells(m1) == Hp.ImgOK.img0(I.Cx.of(ds, k, first)) : Cr.Cir.Cells},
  +hcg: {Hp.ImgOK.cg(I.Cx.of(ds, k, first), m) == True{} : Bool}) ->
  {VM.RefMetaOk.entry(I.Cx.of(ds, k, first), Img.SI.meta(ds), m, c, Bk.Term.Ref{nm}) == True{} : Bool}:
  +meta = Img.SI.meta(ds)
  +A = Bool.not(U32.is_zero(c)) && U32.is_le(c, k)
  +R = U32.is_le(c, 282) || U32.is_le(308, c)
  +T1 = Bool.not(U32.is_eq(Hp.Tg(m1, c), Mc.T.ref())) || SS.V.ref.meta(meta, Hp.Fd(3n, m1, c), nm)
  +T = Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.ref())) || SS.V.ref.meta(meta, Hp.Fd(3n, m, c), nm)
  K.bool.case(Bool.not(A), {Bool.or(Bool.not(A), Bool.and(R, T)) == True{} : Bool},
    +hna => K.bool.or_l(Bool.not(A), Bool.and(R, T), hna),
    +ha =>
      +hrt1 : {Bool.and(R, T1) == True{} : Bool} = (%ha : {Bool.or(_, Bool.and(R, T1)) == True{} : Bool}; he1)
      +hR = K.bool.and_l(R, T1, hrt1)
      +hT1 = K.bool.and_r(R, T1, hrt1)
      +hT : {T == True{} : Bool} = K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.ref()), {T == True{} : Bool},
        +hr => K.bool.or_r(Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.ref())), SS.V.ref.meta(meta, Hp.Fd(3n, m, c), nm),
          SIC.rm.v(ds, k, first, m1, m, c, nm, etm, h1, hle, h307, hR, hT1, hr, ecells, hcg)),
        +hnr => K.bool.or_l(Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.ref())), SS.V.ref.meta(meta, Hp.Fd(3n, m, c), nm),
          K.bool.not_f(U32.is_eq(Hp.Tg(m, c), Mc.T.ref()), hnr)))
      K.bool.or_r(Bool.not(A), Bool.and(R, T), K.bool.and_i(R, T, hR, hT)))

def SIC.rm.entry(+ds: List<&2, Bk.Def>, +k: U32, +first: U32, +m1: Cr.Cir.Cells, +m: Cr.Cir.Cells, +c: U32,
  t: Bk.Term,
  +etm: {Hp.V.img.at(I.Cx.terms(ds), c) == Some{t} : Maybe<&2, Bk.Term>},
  +h1: N.Le(1n, U32.to_nat(c)), +hle: N.Le(U32.to_nat(c), U32.to_nat(k)), +h307: N.Le(307n, U32.to_nat(k)),
  +he1: {VM.RefMetaOk.entry(I.Cx.of(ds, k, first), Img.SI.meta(ds), m1, c, t) == True{} : Bool},
  +ecells: {VM.StripCells(m1) == Hp.ImgOK.img0(I.Cx.of(ds, k, first)) : Cr.Cir.Cells},
  +hcg: {Hp.ImgOK.cg(I.Cx.of(ds, k, first), m) == True{} : Bool}) ->
  {VM.RefMetaOk.entry(I.Cx.of(ds, k, first), Img.SI.meta(ds), m, c, t) == True{} : Bool}:
  match t:
    case Bk.Term.Ref{+nm}:
      SIC.rm.ref(ds, k, first, m1, m, c, nm, etm, h1, hle, h307, he1, ecells, hcg)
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

def SIC.rm.go(ts: List<&2, Bk.Term>, cs1: List<&2, Cr.Cir.Cell>,
  +ds: List<&2, Bk.Def>, +k: U32, +first: U32, +m1: Cr.Cir.Cells, +m: Cr.Cir.Cells,
  +at: U32, +i: Nat, +ecat: {at == U32.inc(U32.from_nat(i)) : U32},
  +lay: IP.st.Lay(cs1, ts, m1, I.Cx.terms(ds), k, at),
  +hlen: {List.length(&2, Bk.Term, ts) == List.length(&2, Cr.Cir.Cell, cs1) : Nat},
  +hgo1: {VM.RefMetaOk.go(ts, I.Cx.of(ds, k, first), Img.SI.meta(ds), m1, i) == True{} : Bool},
  +h307: N.Le(307n, U32.to_nat(k)),
  +ecells: {VM.StripCells(m1) == Hp.ImgOK.img0(I.Cx.of(ds, k, first)) : Cr.Cir.Cells},
  +hcg: {Hp.ImgOK.cg(I.Cx.of(ds, k, first), m) == True{} : Bool}) ->
  {VM.RefMetaOk.go(ts, I.Cx.of(ds, k, first), Img.SI.meta(ds), m, i) == True{} : Bool}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +tr}:
      match cs1:
        case Nil{}:
          Empty.absurd({VM.RefMetaOk.go(Con{t, tr}, I.Cx.of(ds, k, first), Img.SI.meta(ds), m, i) == True{} : Bool},
            Img.si.nat.succ_ne_zero(List.length(&2, Bk.Term, tr), hlen))
        case Con{_, +r1}:
          (_, q1) = lay
          (+etm_at, q2) = q1
          (+pl, lay1) = q2
          (+p1, +p2) = pl
          +x = I.Cx.of(ds, k, first)
          +meta = Img.SI.meta(ds)
          +c = U32.inc(U32.from_nat(i))
          +he1c = K.bool.and_l(VM.RefMetaOk.entry(x, meta, m1, c, t), VM.RefMetaOk.go(tr, x, meta, m1, 1n+i), hgo1)
          +hr1 = K.bool.and_r(VM.RefMetaOk.entry(x, meta, m1, c, t), VM.RefMetaOk.go(tr, x, meta, m1, 1n+i), hgo1)
          +he1 : {VM.RefMetaOk.entry(x, meta, m1, at, t) == True{} : Bool} =
            (%Equal.sym(U32, at, c, ecat) : {VM.RefMetaOk.entry(x, meta, m1, _, t) == True{} : Bool}; he1c)
          +hea = SIC.rm.entry(ds, k, first, m1, m, at, t, etm_at, p1, p2, h307, he1, ecells, hcg)
          +he : {VM.RefMetaOk.entry(x, meta, m, c, t) == True{} : Bool} =
            (%ecat : {VM.RefMetaOk.entry(x, meta, m, _, t) == True{} : Bool}; hea)
          +ecat1 : {U32.inc(at) == U32.inc(U32.from_nat(1n+i)) : U32} =
            Equal.cong(U32, U32, z => U32.inc(z), at, U32.inc(U32.from_nat(i)), ecat)
          +hlen1 : {List.length(&2, Bk.Term, tr) == List.length(&2, Cr.Cir.Cell, r1) : Nat} =
            IP.st.succ.inj(List.length(&2, Bk.Term, tr), List.length(&2, Cr.Cir.Cell, r1), hlen)
          +hr = SIC.rm.go(tr, r1, ds, k, first, m1, m, U32.inc(at), 1n+i, ecat1, lay1, hlen1, hr1, h307, ecells, hcg)
          K.bool.and_i(VM.RefMetaOk.entry(x, meta, m, c, t), VM.RefMetaOk.go(tr, x, meta, m, 1n+i), he, hr)

# the codegen image's strip
def SIC.ecells(+ds: List<&2, Bk.Def>) ->
  {VM.StripCells(Cr.Cir.load(Img.SI.cells_of(ds, Img.SI.meta(ds)), 1, Cr.Cir.Cells.none{})) ==
    Hp.ImgOK.img0.of(ds) : Cr.Cir.Cells}:
  +meta = Img.SI.meta(ds)
  +m1 = Cr.Cir.load(Img.SI.cells_of(ds, meta), 1, Cr.Cir.Cells.none{})
  +m0 = Cr.Cir.load(Mc.Img.cells(ds), 1, Cr.Cir.Cells.none{})
  +hrl = Img.SI.cells_of.list_rel(ds, meta, Img.SI.meta_low.ok(ds))
  +estrip = Img.si.list_rel.strip(Mc.Img.cells(ds), Img.SI.cells_of(ds, meta), I.Cx.terms(ds), meta, hrl)
  %Equal.sym(Cr.Cir.Cells, Hp.ImgOK.img0.of(ds), m0, Hp.ImgOK.img0.eq(ds)) : {VM.StripCells(m1) == _ : Cr.Cir.Cells}
  +S0 = VM.StripCells(Cr.Cir.Cells.none{})
  Equal.trans(Cr.Cir.Cells,
    VM.StripCells(m1),
    Cr.Cir.load(Img.si.vmstrip.list(Img.SI.cells_of(ds, meta)), 1, S0),
    m0,
    Img.si.vmstrip.load(Img.SI.cells_of(ds, meta), 1, Cr.Cir.Cells.none{}),
    Equal.trans(Cr.Cir.Cells, Cr.Cir.load(Img.si.vmstrip.list(Img.SI.cells_of(ds, meta)), 1, S0), Cr.Cir.load(Mc.Img.cells(ds), 1, S0), m0,
      Equal.cong(List<&2, Cr.Cir.Cell>, Cr.Cir.Cells, z => Cr.Cir.load(z, 1, S0),
        Img.si.vmstrip.list(Img.SI.cells_of(ds, meta)), Mc.Img.cells(ds), estrip),
      Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, w => Cr.Cir.load(Mc.Img.cells(ds), 1, w), S0, Cr.Cir.Cells.none{}, Img.si.strip.none())))

# a snapped cell of m: the VM image and m's strip hold the same fields 0, 2, 3

# THEOREM (disp's rdp.st.imf): an intact image keeps the codegen meta of its Ref cells
def SIC.ref_meta(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>,
  +mm: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +hs: {I.Start(CS.Result.cells(Cg.Cg.compile(ds)), i, mm, k, len, pg, lim, first) == True{} : Bool},
  +m: Cr.Cir.Cells, +h: {Hp.ImgOK(I.Cx.of(ds, k, first), m) == True{} : Bool}) ->
  VM.RefMetaOk(I.Cx.of(ds, k, first), Img.SI.meta(ds), m):
  +x = I.Cx.of(ds, k, first)
  +meta = Img.SI.meta(ds)
  +ec = Img.SI.compile.cells_eq(ds)
  +ek0 = MeP.mb.start.k(CS.Result.cells(Cg.Cg.compile(ds)), i, mm, k, len, pg, lim, first, hs)
  +ek1 = Equal.cong(List<&2, Cr.Cir.Cell>, U32, z => Cr.Wasm.encode.len(Cr.Cir.Cell, z),
    CS.Result.cells(Cg.Cg.compile(ds)), Img.SI.cells_of(ds, meta), ec)
  +ekm = Equal.trans(U32, k, Cr.Wasm.encode.len(Cr.Cir.Cell, CS.Result.cells(Cg.Cg.compile(ds))),
    Cr.Wasm.encode.len(Cr.Cir.Cell, Img.SI.cells_of(ds, meta)), ek0, ek1)
  +ek = Equal.trans(U32, k, Cr.Wasm.encode.len(Cr.Cir.Cell, Img.SI.cells_of(ds, meta)),
    Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)), ekm, Img.SI.cells_of.encode_len(ds, meta))
  +m1 = Cr.Cir.load(Img.SI.cells_of(ds, meta), 1, Cr.Cir.Cells.none{})
  +m0 = Cr.Cir.load(Mc.Img.cells(ds), 1, Cr.Cir.Cells.none{})
  +rm1 = Img.si.refmeta.meta.start(p, ds, k, first, rd, small, ekm)
  +go1 = K.bool.and_r(U32.is_le(307, k) && VM.TblF3Low(25n, Mc.I.table(), m1),
    VM.RefMetaOk.go(I.Cx.terms(ds), x, meta, m1, 0n), rm1)
  +ei0 : {Hp.ImgOK.img0.of(ds) == Hp.ImgOK.img0(x) : Cr.Cir.Cells} = {==}
  +ecells : {VM.StripCells(m1) == Hp.ImgOK.img0(x) : Cr.Cir.Cells} =
    Equal.trans(Cr.Cir.Cells, VM.StripCells(m1), Hp.ImgOK.img0.of(ds), Hp.ImgOK.img0(x), SIC.ecells(ds), ei0)
  +lay = Img.si.lay.cells_of(p, ds, meta, k, rd, small, ek)
  +hlen = Img.si.terms.cells.len(ds, meta)
  +hcg = IP.img.cg.of_imgok(x, m, h)
  +g = U32.to_nat(k)
  +h307 = IP.img.bool.and5_1(U32.is_le(307, k), Hp.ImgOK.fixed(g, x, m), Hp.ImgOK.bytes(256n, 0, m),
    Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()), Hp.ImgOK.bodies(ds, g, x, m, Mc.I.book()), h)
  +htb = IP.img.bool.and5_4(U32.is_le(307, k), Hp.ImgOK.fixed(g, x, m), Hp.ImgOK.bytes(256n, 0, m),
    Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()), Hp.ImgOK.bodies(ds, g, x, m, Mc.I.book()), h)
  +h307n : N.Le(307n, U32.to_nat(k)) = IP.img.u32.le_le(307, k, h307)
  +htbl = Img.si.tbl_f3_low.of_table(Mc.Img.table([]), m, Mc.I.table(), Img.si.table.f3.low(), htb)
  +hgo = SIC.rm.go(I.Cx.terms(ds), Img.SI.cells_of(ds, meta), ds, k, first, m1, m, 1, 0n, {==}, lay, hlen, go1,
    h307n, ecells, hcg)
  K.bool.and_i(U32.is_le(307, k) && VM.TblF3Low(25n, Mc.I.table(), m), VM.RefMetaOk.go(I.Cx.terms(ds), x, meta, m, 0n),
    K.bool.and_i(U32.is_le(307, k), VM.TblF3Low(25n, Mc.I.table(), m), h307, htbl), hgo)

# the same shape as sem_round_disp's rdp.ImgRm
def SIC.ImgRm(+x: Hp.Cx, +meta: Mc.Img.Trie) -> Type:
  @+m:Cr.Cir.Cells -> @+h:{Hp.ImgOK(x, m) == True{} : Bool} -> VM.RefMetaOk(x, meta, m)

# THEOREM (disp's rdp.st.imf), in rdp.ImgRm's form
def SIC.imf(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>,
  +mm: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +hs: {I.Start(CS.Result.cells(Cg.Cg.compile(ds)), i, mm, k, len, pg, lim, first) == True{} : Bool}) ->
  SIC.ImgRm(I.Cx.of(ds, k, first), Img.SI.meta(ds)):
  +m => +h => SIC.ref_meta(p, ds, i, mm, k, len, pg, lim, first, rd, small, hs, m, h)

# --- SIC.at: an intact image reads as the codegen image at its static cells ---

def SIC.or_fl(a: Bool, -b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      K.bool.tf({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def SIC.or_fr(a: Bool, -b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      K.bool.tf({b == False{} : Bool}, h)
    case False{}:
      h

def SIC.stf3(+m: Cr.Cir.Cells, +c: U32,
  +hst: {(U32.is_eq(Hp.Tg(m, c), Mc.T.ref()) || U32.is_eq(Hp.Tg(m, c), Mc.K.free())) == True{} : Bool}) ->
  {Hp.Fd(3n, VM.StripCells(m), c) == U32.and(Hp.Fd(3n, m, c), 255) : U32}:
  K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.ref()), {Hp.Fd(3n, VM.StripCells(m), c) == U32.and(Hp.Fd(3n, m, c), 255) : U32},
    +hr => VM.vm.strip_fd3_ref(m, c, hr),
    +hnr => VM.vm.strip_fd3_free(m, c,
      (%hnr : {Bool.or(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free())) == True{} : Bool}; hst)))

def SIC.ag.cell(+x: Hp.Cx, +meta: Mc.Img.Trie, +m1: Cr.Cir.Cells, +m: Cr.Cir.Cells, +c: U32,
  +ecells: {VM.StripCells(m1) == Hp.ImgOK.img0(x) : Cr.Cir.Cells},
  +hsc: {Hp.ImgOK.snap.cell(True{}, x, meta, Hp.ImgOK.img0(x), m, c) == True{} : Bool}) ->
  {Hp.V.same(Hp.ImgOK.img0(x), VM.StripCells(m), c) == True{} : Bool}:
  +m0 = Hp.ImgOK.img0(x)
  +s = VM.StripCells(m)
  +F0 = U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m0, c))
  +F2 = U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m0, c))
  +a = Hp.Fd(3n, m, c)
  +b = Hp.Fd(3n, m0, c)
  +f1 = Hp.Fd(3n, m1, c)
  +mt = Hp.V.img.at(Hp.Cx.img(x), c)
  +st0 = U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()) || U32.is_eq(Hp.Tg(m0, c), Mc.K.free())
  +rt0 = True{} && U32.is_eq(Hp.Tg(m0, c), Mc.T.ref())
  +h012 = K.bool.and_l(F0 && F2, Hp.ImgOK.snap.f3(st0, rt0, meta, a, b, mt), hsc)
  +hS = K.bool.and_r(F0 && F2, Hp.ImgOK.snap.f3(st0, rt0, meta, a, b, mt), hsc)
  +e0 = IP.img.u32.eq_ok(Hp.Fd(0n, m, c), Hp.Fd(0n, m0, c), K.bool.and_l(F0, F2, h012))
  +e2 = IP.img.u32.eq_ok(Hp.Fd(2n, m, c), Hp.Fd(2n, m0, c), K.bool.and_r(F0, F2, h012))
  +g0 : {U32.is_eq(Hp.Fd(0n, s, c), Hp.Fd(0n, m0, c)) == True{} : Bool} =
    IP.img.u32.eq_of(Hp.Fd(0n, s, c), Hp.Fd(0n, m0, c),
      Equal.trans(U32, Hp.Fd(0n, s, c), Hp.Fd(0n, m, c), Hp.Fd(0n, m0, c), VM.vm.strip_fd0(m, c), e0))
  +g2 : {U32.is_eq(Hp.Fd(2n, s, c), Hp.Fd(2n, m0, c)) == True{} : Bool} =
    IP.img.u32.eq_of(Hp.Fd(2n, s, c), Hp.Fd(2n, m0, c),
      Equal.trans(U32, Hp.Fd(2n, s, c), Hp.Fd(2n, m, c), Hp.Fd(2n, m0, c), VM.vm.strip_fd2(m, c), e2))
  +etg : {Hp.Tg(m, c) == Hp.Tg(m0, c) : U32} =
    Equal.cong(U32, U32, z => U32.and(z, 63), Hp.Fd(0n, m, c), Hp.Fd(0n, m0, c), e0)
  +e01 : {Hp.Fd(0n, m0, c) == Hp.Fd(0n, m1, c) : U32} =
    Equal.trans(U32, Hp.Fd(0n, m0, c), Hp.Fd(0n, VM.StripCells(m1), c), Hp.Fd(0n, m1, c),
      Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(0n, z, c), m0, VM.StripCells(m1),
        Equal.sym(Cr.Cir.Cells, VM.StripCells(m1), m0, ecells)),
      VM.vm.strip_fd0(m1, c))
  +etg1 : {Hp.Tg(m1, c) == Hp.Tg(m0, c) : U32} =
    Equal.cong(U32, U32, z => U32.and(z, 63), Hp.Fd(0n, m1, c), Hp.Fd(0n, m0, c),
      Equal.sym(U32, Hp.Fd(0n, m0, c), Hp.Fd(0n, m1, c), e01))
  +g3 : {U32.is_eq(Hp.Fd(3n, s, c), b) == True{} : Bool} =
    K.bool.case(st0, {U32.is_eq(Hp.Fd(3n, s, c), b) == True{} : Bool},
      +hst =>
        +hst_m : {(U32.is_eq(Hp.Tg(m, c), Mc.T.ref()) || U32.is_eq(Hp.Tg(m, c), Mc.K.free())) == True{} : Bool} =
          Equal.trans(Bool, U32.is_eq(Hp.Tg(m, c), Mc.T.ref()) || U32.is_eq(Hp.Tg(m, c), Mc.K.free()), st0, True{},
            Equal.cong(U32, Bool, z => U32.is_eq(z, Mc.T.ref()) || U32.is_eq(z, Mc.K.free()), Hp.Tg(m, c), Hp.Tg(m0, c), etg), hst)
        +hst_1 : {(U32.is_eq(Hp.Tg(m1, c), Mc.T.ref()) || U32.is_eq(Hp.Tg(m1, c), Mc.K.free())) == True{} : Bool} =
          Equal.trans(Bool, U32.is_eq(Hp.Tg(m1, c), Mc.T.ref()) || U32.is_eq(Hp.Tg(m1, c), Mc.K.free()), st0, True{},
            Equal.cong(U32, Bool, z => U32.is_eq(z, Mc.T.ref()) || U32.is_eq(z, Mc.K.free()), Hp.Tg(m1, c), Hp.Tg(m0, c), etg1), hst)
        +es = SIC.stf3(m, c, hst_m)
        +e1 = SIC.stf3(m1, c, hst_1)
        +eb : {b == U32.and(f1, 255) : U32} =
          Equal.trans(U32, b, Hp.Fd(3n, VM.StripCells(m1), c), U32.and(f1, 255),
            Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(3n, z, c), m0, VM.StripCells(m1),
              Equal.sym(Cr.Cir.Cells, VM.StripCells(m1), m0, ecells)), e1)
        +hS1 : {Hp.ImgOK.snap.f3(True{}, rt0, meta, a, b, mt) == True{} : Bool} =
          (%hst : {Hp.ImgOK.snap.f3(_, rt0, meta, a, b, mt) == True{} : Bool}; hS)
        +elow = IP.img.cg.low255(rt0, meta, a, b, mt, hS1)
        +ebb : {U32.and(b, 255) == b : U32} =
          Equal.trans(U32, U32.and(b, 255), U32.and(U32.and(f1, 255), 255), b,
            Equal.cong(U32, U32, z => U32.and(z, 255), b, U32.and(f1, 255), eb),
            Equal.trans(U32, U32.and(U32.and(f1, 255), 255), U32.and(f1, 255), b, IP.img.cg.and_idemp(f1, 255),
              Equal.sym(U32, b, U32.and(f1, 255), eb)))
        IP.img.u32.eq_of(Hp.Fd(3n, s, c), b,
          Equal.trans(U32, Hp.Fd(3n, s, c), U32.and(a, 255), b, es,
            Equal.trans(U32, U32.and(a, 255), U32.and(b, 255), b, elow, ebb))),
      +hnst =>
        +hnr0 = SIC.or_fl(U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()), U32.is_eq(Hp.Tg(m0, c), Mc.K.free()), hnst)
        +hnf0 = SIC.or_fr(U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()), U32.is_eq(Hp.Tg(m0, c), Mc.K.free()), hnst)
        +hnr : {U32.is_eq(Hp.Tg(m, c), Mc.T.ref()) == False{} : Bool} =
          Equal.trans(Bool, U32.is_eq(Hp.Tg(m, c), Mc.T.ref()), U32.is_eq(Hp.Tg(m0, c), Mc.T.ref()), False{},
            Equal.cong(U32, Bool, z => U32.is_eq(z, Mc.T.ref()), Hp.Tg(m, c), Hp.Tg(m0, c), etg), hnr0)
        +hnf : {U32.is_eq(Hp.Tg(m, c), Mc.K.free()) == False{} : Bool} =
          Equal.trans(Bool, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), U32.is_eq(Hp.Tg(m0, c), Mc.K.free()), False{},
            Equal.cong(U32, Bool, z => U32.is_eq(z, Mc.K.free()), Hp.Tg(m, c), Hp.Tg(m0, c), etg), hnf0)
        +es = VM.vm.strip_fd3_non_ref(m, c, hnr, hnf)
        +hS0 : {Hp.ImgOK.snap.f3(False{}, rt0, meta, a, b, mt) == True{} : Bool} =
          (%hnst : {Hp.ImgOK.snap.f3(_, rt0, meta, a, b, mt) == True{} : Bool}; hS)
        +eab = IP.img.u32.eq_ok(a, b, hS0)
        IP.img.u32.eq_of(Hp.Fd(3n, s, c), b, Equal.trans(U32, Hp.Fd(3n, s, c), a, b, es, eab)))
  IP.img.bool.and3_i(U32.is_eq(Hp.Fd(0n, s, c), Hp.Fd(0n, m0, c)), U32.is_eq(Hp.Fd(2n, s, c), Hp.Fd(2n, m0, c)),
    U32.is_eq(Hp.Fd(3n, s, c), b), g0, g2, g3)

def SIC.ag.go(n: Nat, +c: U32, +x: Hp.Cx, +meta: Mc.Img.Trie, +m1: Cr.Cir.Cells, +m: Cr.Cir.Cells,
  +ecells: {VM.StripCells(m1) == Hp.ImgOK.img0(x) : Cr.Cir.Cells},
  +h: {Hp.ImgOK.snap.go(n, c, True{}, x, meta, Hp.ImgOK.img0(x), m) == True{} : Bool}) ->
  {I.ImgOK.agree.go(n, c, Hp.ImgOK.img0(x), VM.StripCells(m)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+j):
      +A = Hp.ImgOK.snap.cell(True{}, x, meta, Hp.ImgOK.img0(x), m, c)
      +B = Hp.ImgOK.snap.go(j, U32.inc(c), True{}, x, meta, Hp.ImgOK.img0(x), m)
      K.bool.and_i(Hp.V.same(Hp.ImgOK.img0(x), VM.StripCells(m), c),
        I.ImgOK.agree.go(j, U32.inc(c), Hp.ImgOK.img0(x), VM.StripCells(m)),
        SIC.ag.cell(x, meta, m1, m, c, ecells, K.bool.and_l(A, B, h)),
        SIC.ag.go(j, U32.inc(c), x, meta, m1, m, ecells, K.bool.and_r(A, B, h)))

# an image fact of the codegen image holds in every intact image m
def SIC.at.p(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>,
  +mm: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +hs: {I.Start(CS.Result.cells(Cg.Cg.compile(ds)), i, mm, k, len, pg, lim, first) == True{} : Bool},
  +m: Cr.Cir.Cells, +h: {Hp.ImgOK(I.Cx.of(ds, k, first), m) == True{} : Bool}, +c: U32, +t: Bk.Term,
  +hat0: {SS.ImgOK.at(U32.to_nat(Hp.Cx.im(I.Cx.of(ds, k, first))), I.Cx.of(ds, k, first), Img.SI.meta(ds),
    Cr.Cir.load(CS.Result.cells(Cg.Cg.compile(ds)), 1, Cr.Cir.Cells.none{}), c, t) == True{} : Bool}) ->
  {SS.ImgOK.at(U32.to_nat(Hp.Cx.im(I.Cx.of(ds, k, first))), I.Cx.of(ds, k, first), Img.SI.meta(ds), m, c, t) == True{} : Bool}:
  +eim : {k == Hp.Cx.im(I.Cx.of(ds, k, first)) : U32} = {==}
  %eim : {SS.ImgOK.at(U32.to_nat(_), I.Cx.of(ds, k, first), Img.SI.meta(ds), m, c, t) == True{} : Bool}
  +hat = {(%Equal.sym(U32, k, Hp.Cx.im(I.Cx.of(ds, k, first)), eim) :
      {SS.ImgOK.at(U32.to_nat(_), I.Cx.of(ds, k, first), Img.SI.meta(ds),
        Cr.Cir.load(CS.Result.cells(Cg.Cg.compile(ds)), 1, Cr.Cir.Cells.none{}), c, t) == True{} : Bool}; hat0) :
    {SS.ImgOK.at(U32.to_nat(k), I.Cx.of(ds, k, first), Img.SI.meta(ds),
      Cr.Cir.load(CS.Result.cells(Cg.Cg.compile(ds)), 1, Cr.Cir.Cells.none{}), c, t) == True{} : Bool}}
  +x = I.Cx.of(ds, k, first)
  +meta = Img.SI.meta(ds)
  +g = U32.to_nat(k)
  +mc = Cr.Cir.load(CS.Result.cells(Cg.Cg.compile(ds)), 1, Cr.Cir.Cells.none{})
  +m1 = Cr.Cir.load(Img.SI.cells_of(ds, meta), 1, Cr.Cir.Cells.none{})
  +m0 = Hp.ImgOK.img0(x)
  +em : {mc == m1 : Cr.Cir.Cells} =
    Equal.cong(List<&2, Cr.Cir.Cell>, Cr.Cir.Cells, z => Cr.Cir.load(z, 1, Cr.Cir.Cells.none{}),
      CS.Result.cells(Cg.Cg.compile(ds)), Img.SI.cells_of(ds, meta), Img.SI.compile.cells_eq(ds))
  +ecells = SIC.ecells(ds)
  +es0 : {VM.StripCells(mc) == m0 : Cr.Cir.Cells} =
    Equal.trans(Cr.Cir.Cells, VM.StripCells(mc), VM.StripCells(m1), m0,
      Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => VM.StripCells(z), mc, m1, em), ecells)
  +h1 = VM.vm.img_at.to_strip(g, x, meta, mc, c, t, Img.si.metaprim.ok(ds, k, first), hat)
  +h1b : {Hp.ImgOK.at(g, x, m0, c, t) == True{} : Bool} = (%es0 : {Hp.ImgOK.at(g, x, _, c, t) == True{} : Bool}; h1)
  +h307 = IP.img.bool.and5_1(U32.is_le(307, k), Hp.ImgOK.fixed(g, x, m), Hp.ImgOK.bytes(256n, 0, m),
    Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()), Hp.ImgOK.bodies(ds, g, x, m, Mc.I.book()), h)
  +h307n : N.Le(307n, U32.to_nat(k)) = IP.img.u32.le_le(307, k, h307)
  +hg : N.Le(1n, g) = N.le_trans(1n, 307n, g, Unit{}, h307n)
  +cm = Hp.CgMeta(Hp.Cx.ds(x))
  +A = Hp.ImgOK.snap.go(282n, 1, True{}, x, cm, m0, m)
  +B = Hp.ImgOK.snap.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), True{}, x, cm, m0, m)
  +hcg : {A && B == True{} : Bool} =
    (%Hp.ImgOK.cgw.eq(x, cm, m) : {_ == True{} : Bool}; (%Hp.ImgOK.cg.eq(x, m) : {_ == True{} : Bool}; IP.img.cg.of_imgok(x, m, h)))
  +ha1 = SIC.ag.go(282n, 1, x, cm, m1, m, ecells, K.bool.and_l(A, B, hcg))
  +ha2 = SIC.ag.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), x, cm, m1, m, ecells, K.bool.and_r(A, B, hcg))
  +h2 = IP.img.frame.at(g, x, m0, VM.StripCells(m), c, t, h307n, hg, ha1, ha2, h1b)
  VM.vm.img_at.from_strip(g, x, meta, m, c, t, SIC.ref_meta(p, ds, i, mm, k, len, pg, lim, first, rd, small, hs, m, h), h2)

def SIC.img_ok.p(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>,
  +mm: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +hs: {I.Start(CS.Result.cells(Cg.Cg.compile(ds)), i, mm, k, len, pg, lim, first) == True{} : Bool},
  +m: Cr.Cir.Cells, +h: {Hp.ImgOK(I.Cx.of(ds, k, first), m) == True{} : Bool}) ->
  {SS.ImgOK(I.Cx.of(ds, k, first), Img.SI.meta(ds), m) == True{} : Bool}:
  VD.vmd.img_ok.bwd(I.Cx.of(ds, k, first), Img.SI.meta(ds), m,
    SIC.ref_meta(p, ds, i, mm, k, len, pg, lim, first, rd, small, hs, m, h), h)

# RefCellsOk moved from m0 to m by an ImgOK.at transfer, at abstract images: BendTT's
# translation of SIC.ref_cells.p, which applied r at the codegen image itself, ran out of memory
def SIC.ref_cells.gen(+x: Hp.Cx, +meta: Mc.Img.Trie, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells, +rc: Mc.Img.Trie,
  at: @+c:U32 -> @+t:Bk.Term -> {SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, m0, c, t) == True{} : Bool} ->
    {SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, m, c, t) == True{} : Bool},
  r: SS.RefCellsOk(x, meta, m0, rc)) -> SS.RefCellsOk(x, meta, m, rc):
  +k2 => hk =>
    at(Mc.Img.trie.find(rc, k2), Bk.Term.Ref{k2}, r(k2, hk))

def SIC.ref_cells.p(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>,
  +mm: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +hs: {I.Start(CS.Result.cells(Cg.Cg.compile(ds)), i, mm, k, len, pg, lim, first) == True{} : Bool},
  +m: Cr.Cir.Cells, +h: {Hp.ImgOK(I.Cx.of(ds, k, first), m) == True{} : Bool}, +rc: Mc.Img.Trie,
  r: SS.RefCellsOk(I.Cx.of(ds, k, first), Img.SI.meta(ds), Cr.Cir.load(CS.Result.cells(Cg.Cg.compile(ds)), 1, Cr.Cir.Cells.none{}), rc)) ->
  SS.RefCellsOk(I.Cx.of(ds, k, first), Img.SI.meta(ds), m, rc):
  SIC.ref_cells.gen(I.Cx.of(ds, k, first), Img.SI.meta(ds), Cr.Cir.load(CS.Result.cells(Cg.Cg.compile(ds)), 1, Cr.Cir.Cells.none{}), m, rc,
    +c => +t => hat => SIC.at.p(p, ds, i, mm, k, len, pg, lim, first, rd, small, hs, m, h, c, t, hat), r)

# ConstsOk.of moved from m0 to m by an ImgOK.at transfer, at abstract images (as
# SIC.ref_cells.gen)
def SIC.cst.gen(is_c: Bool, is_t: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells,
  +k2: List<&2, Word(8n)>, +cat: U32,
  at: @+c:U32 -> @+t:Bk.Term -> {SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, m0, c, t) == True{} : Bool} ->
    {SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, m, c, t) == True{} : Bool},
  r: SS.ConstsOk.of(is_c, is_t, x, meta, m0, k2, cat)) ->
  SS.ConstsOk.of(is_c, is_t, x, meta, m, k2, cat):
  match is_c is_t:
    case True{} _:
      (+v, rest) = r
      (hd, +hb) = rest
      +g = U32.to_nat(Hp.Cx.im(x))
      +A = Cg.Cg.is_closed_val(v)
      +B = SS.ImgOK.at(g, x, meta, m0, cat, v)
      +C = El.Eval.vals(Hp.Cx.ds(x), v, False{})
      (v, (hd, IP.img.bool.and3_i(A, SS.ImgOK.at(g, x, meta, m, cat, v), C,
        IP.img.bool.and3_1(A, B, C, hb), at(cat, v, IP.img.bool.and3_2(A, B, C, hb)), IP.img.bool.and3_3(A, B, C, hb))))
    case False{} True{}:
      r
    case False{} False{}:
      r

def SIC.consts.gen(+x: Hp.Cx, +meta: Mc.Img.Trie, +m0: Cr.Cir.Cells, +m: Cr.Cir.Cells, +consts: Mc.Img.Trie,
  at: @+c:U32 -> @+t:Bk.Term -> {SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, m0, c, t) == True{} : Bool} ->
    {SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, m, c, t) == True{} : Bool},
  r: SS.ConstsOk(x, meta, m0, consts)) -> SS.ConstsOk(x, meta, m, consts):
  +k2 =>
    +cat = Mc.Img.trie.find(consts, k2)
    SIC.cst.gen(U32.is_ge(cat, 2), U32.is_eq(cat, 1), x, meta, m0, m, k2, cat, at, r(k2))

def SIC.consts.p(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>,
  +mm: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +hs: {I.Start(CS.Result.cells(Cg.Cg.compile(ds)), i, mm, k, len, pg, lim, first) == True{} : Bool},
  +m: Cr.Cir.Cells, +h: {Hp.ImgOK(I.Cx.of(ds, k, first), m) == True{} : Bool}, +consts: Mc.Img.Trie,
  r: SS.ConstsOk(I.Cx.of(ds, k, first), Img.SI.meta(ds), Cr.Cir.load(CS.Result.cells(Cg.Cg.compile(ds)), 1, Cr.Cir.Cells.none{}), consts)) ->
  SS.ConstsOk(I.Cx.of(ds, k, first), Img.SI.meta(ds), m, consts):
  SIC.consts.gen(I.Cx.of(ds, k, first), Img.SI.meta(ds), Cr.Cir.load(CS.Result.cells(Cg.Cg.compile(ds)), 1, Cr.Cir.Cells.none{}), m, consts,
    +c => +t => hat => SIC.at.p(p, ds, i, mm, k, len, pg, lim, first, rd, small, hs, m, h, c, t, hat), r)

# --- the posted forms: the start's facts in one record ---

type SIC.Static<+ds: List<&2, Bk.Def>, +k: U32, +first: U32> is Data:
  SIC.Static{
    p: List<&2, Word(8n)>,
    i: List<&2, Word(8n)>,
    mm: U32,
    len: U32,
    pg: U32,
    lim: U32,
    rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
    small: {Mc.Img.small(p, 0) == True{} : Bool},
    hs: {I.Start(CS.Result.cells(Cg.Cg.compile(ds)), i, mm, k, len, pg, lim, first) == True{} : Bool}
  }

def SIC.static(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>,
  +mm: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +s: {I.Start(CS.Result.cells(Cg.Cg.compile(ds)), i, mm, k, len, pg, lim, first) == True{} : Bool}) ->
  SIC.Static<ds, k, first>:
  SIC.Static{p, i, mm, len, pg, lim, rd, small, s}

def SIC.rm(+ds: List<&2, Bk.Def>, +k: U32, +first: U32, +m: Cr.Cir.Cells, +st: SIC.Static<ds, k, first>,
  +h: {Hp.ImgOK(I.Cx.of(ds, k, first), m) == True{} : Bool}) -> VM.RefMetaOk(I.Cx.of(ds, k, first), Img.SI.meta(ds), m):
  match st:
    case SIC.Static{+p, +i, +mm, +len, +pg, +lim, +rd, +small, +hs}:
      SIC.ref_meta(p, ds, i, mm, k, len, pg, lim, first, rd, small, hs, m, h)

def SIC.img_ok(+ds: List<&2, Bk.Def>, +k: U32, +first: U32, +m: Cr.Cir.Cells, +st: SIC.Static<ds, k, first>,
  +h: {Hp.ImgOK(I.Cx.of(ds, k, first), m) == True{} : Bool}) ->
  {SS.ImgOK(I.Cx.of(ds, k, first), Img.SI.meta(ds), m) == True{} : Bool}:
  match st:
    case SIC.Static{+p, +i, +mm, +len, +pg, +lim, +rd, +small, +hs}:
      SIC.img_ok.p(p, ds, i, mm, k, len, pg, lim, first, rd, small, hs, m, h)

def SIC.at(+ds: List<&2, Bk.Def>, +k: U32, +first: U32, +m: Cr.Cir.Cells, +st: SIC.Static<ds, k, first>,
  +h: {Hp.ImgOK(I.Cx.of(ds, k, first), m) == True{} : Bool}, +c: U32, +t: Bk.Term,
  +hat: {SS.ImgOK.at(U32.to_nat(Hp.Cx.im(I.Cx.of(ds, k, first))), I.Cx.of(ds, k, first), Img.SI.meta(ds),
    Cr.Cir.load(CS.Result.cells(Cg.Cg.compile(ds)), 1, Cr.Cir.Cells.none{}), c, t) == True{} : Bool}) ->
  {SS.ImgOK.at(U32.to_nat(Hp.Cx.im(I.Cx.of(ds, k, first))), I.Cx.of(ds, k, first), Img.SI.meta(ds), m, c, t) == True{} : Bool}:
  match st:
    case SIC.Static{+p, +i, +mm, +len, +pg, +lim, +rd, +small, +hs}:
      SIC.at.p(p, ds, i, mm, k, len, pg, lim, first, rd, small, hs, m, h, c, t, hat)

def SIC.ref_cells(+ds: List<&2, Bk.Def>, +k: U32, +first: U32, +m: Cr.Cir.Cells, +rc: Mc.Img.Trie,
  +st: SIC.Static<ds, k, first>, +h: {Hp.ImgOK(I.Cx.of(ds, k, first), m) == True{} : Bool},
  r: SS.RefCellsOk(I.Cx.of(ds, k, first), Img.SI.meta(ds), Cr.Cir.load(CS.Result.cells(Cg.Cg.compile(ds)), 1, Cr.Cir.Cells.none{}), rc)) ->
  SS.RefCellsOk(I.Cx.of(ds, k, first), Img.SI.meta(ds), m, rc):
  match st:
    case SIC.Static{+p, +i, +mm, +len, +pg, +lim, +rd, +small, +hs}:
      SIC.ref_cells.p(p, ds, i, mm, k, len, pg, lim, first, rd, small, hs, m, h, rc, r)

def SIC.consts(+ds: List<&2, Bk.Def>, +k: U32, +first: U32, +m: Cr.Cir.Cells, +consts: Mc.Img.Trie,
  +st: SIC.Static<ds, k, first>, +h: {Hp.ImgOK(I.Cx.of(ds, k, first), m) == True{} : Bool},
  r: SS.ConstsOk(I.Cx.of(ds, k, first), Img.SI.meta(ds), Cr.Cir.load(CS.Result.cells(Cg.Cg.compile(ds)), 1, Cr.Cir.Cells.none{}), consts)) ->
  SS.ConstsOk(I.Cx.of(ds, k, first), Img.SI.meta(ds), m, consts):
  match st:
    case SIC.Static{+p, +i, +mm, +len, +pg, +lim, +rd, +small, +hs}:
      SIC.consts.p(p, ds, i, mm, k, len, pg, lim, first, rd, small, hs, m, h, consts, r)
