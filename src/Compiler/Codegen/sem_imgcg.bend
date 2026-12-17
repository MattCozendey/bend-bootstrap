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
def SIC.id_prim(+ds: List<&2, Bk.Def>, +refs: Mc.Img.Trie, +k: List<&2, Word(8n)>) ->
  {U32.is_eq(Mv.Disp.id(Mc.Img.trie.find(Mc.Img.prims(ds, refs), k)), 0) == True{} : Bool}:
  +p = Mc.Img.trie.find(Mc.Img.prims(ds, refs), k)
  +eb : {U32.and(p, 255) == p : U32} = IP.st.prims.byte(ds, refs, k)
  +e1 = Hs.mask.shr_and(p, 255, 8n)
  +e2 : {U32.and(U32.shrn(p, 8n), U32.shrn(255, 8n)) == 0 : U32} = Hs.mask.and_zero(U32.shrn(p, 8n))
  +e = Equal.trans(U32, U32.shrn(U32.and(p, 255), 8n), U32.and(U32.shrn(p, 8n), U32.shrn(255, 8n)), 0, e1, e2)
  %eb : {U32.is_eq(Mv.Disp.id(_), 0) == True{} : Bool}
  %Equal.sym(U32, U32.shrn(U32.and(p, 255), 8n), 0, e) : {U32.is_eq(U32.and(_, 8191), 0) == True{} : Bool}
  {==}

# --- the invariant of the compile loop, at one name ---

# the cg trie has k only if seen has it; seen's values are not 0; the meta's
# dispatch fields match the cg's; a prim's meta is its prim id
def SIC.Jg(+prims: Mc.Img.Trie, +seen: Mc.Img.Trie, +k: List<&2, Word(8n)>, +gm: Maybe<&2, U32>, +gc: Maybe<&2, U32>) -> Bool:
  (SIC.none(gc) || SIC.nz(seen, k)) &&
    (SIC.none(Mc.Img.trie.get(k, seen)) || SIC.nz(seen, k)) &&
    (U32.is_eq(Mv.Disp.id(Mc.Img.trie.find.of(gm)), 0) || SIC.Ent(Mc.Img.trie.find.of(gm), Mc.Img.trie.find.of(gc))) &&
    (U32.is_zero(Mc.Img.trie.find(prims, k)) || U32.is_eq(Mc.Img.trie.find.of(gm), Mc.Img.trie.find(prims, k)))

def SIC.J(+prims: Mc.Img.Trie, +seen: Mc.Img.Trie, +meta: Mc.Img.Trie, +cg: Mc.Img.Trie, +k: List<&2, Word(8n)>) -> Bool:
  SIC.Jg(prims, seen, k, Mc.Img.trie.get(k, meta), Mc.Img.trie.get(k, cg))

type SIC.InvT<+prims: Mc.Img.Trie, +seen: Mc.Img.Trie, +meta: Mc.Img.Trie, +cg: Mc.Img.Trie> is Data:
  SIC.InvT{fn: @+k:List<&2, Word(8n)> -> {SIC.J(prims, seen, meta, cg, k) == True{} : Bool}}

def SIC.inv.at(+prims: Mc.Img.Trie, +seen: Mc.Img.Trie, +meta: Mc.Img.Trie, +cg: Mc.Img.Trie,
  inv: SIC.InvT<prims, seen, meta, cg>, +k: List<&2, Word(8n)>) -> {SIC.J(prims, seen, meta, cg, k) == True{} : Bool}:
  match inv:
    case SIC.InvT{fn}:
      fn(k)

def SIC.Inv(+prims: Mc.Img.Trie, acc: Cg.Cg.LoopAcc) -> Data:
  match acc:
    case Cg.Cg.LoopAcc{_, _, +seen, +cg, +meta, _}:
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
  inv: SIC.InvT<prims, seen, meta, cg>) -> SIC.InvT<prims, Mc.Img.trie.add(seen, n, 1), meta, cg>:
  match inv:
    case SIC.InvT{fn}:
      SIC.InvT{+k => SIC.j.seen(prims, seen, k, n, Mc.Img.trie.get(k, meta), Mc.Img.trie.get(k, cg), fn(k))}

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

def SIC.inv.add(+prims: Mc.Img.Trie, +seen: Mc.Img.Trie, +meta: Mc.Img.Trie, +cg: Mc.Img.Trie,
  +n: List<&2, Word(8n)>, +v0: U32, +info: U32,
  inv: SIC.InvT<prims, seen, meta, cg>,
  +hcg0: {SIC.none(Mc.Img.trie.get(n, cg)) == True{} : Bool},
  +hs1: {SIC.nz(seen, n) == True{} : Bool},
  +hprim: {U32.is_eq(U32.and(Mc.Img.trie.find(meta, n), 255), 0) == True{} : Bool},
  +hent: {SIC.Ent(v0, info) == True{} : Bool},
  +hbyte: {U32.and(Mc.Img.trie.find(prims, n), 255) == Mc.Img.trie.find(prims, n) : U32}) ->
  SIC.InvT<prims, seen, Mc.Img.trie.add(meta, n, v0), Mc.Img.trie.add(cg, n, info)>:
  match inv:
    case SIC.InvT{fn}:
      +meta2 = Mc.Img.trie.add(meta, n, v0)
      +cg2 = Mc.Img.trie.add(cg, n, info)
      SIC.InvT{+k =>
        +hk = fn(k)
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
          hk)}

# --- the invariant along Cg.compile_def ---

def SIC.Pre(+cid: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +k: List<&2, Word(8n)>) -> Bool:
  SIC.none(Mc.Img.trie.get(k, cg)) && SIC.nz(seen, k) && U32.is_lt(cid, 8192) &&
    U32.is_eq(U32.and(Mc.Img.trie.find(meta, k), 255), 0)

def SIC.inv.commit(ok: Bool, +prims: Mc.Img.Trie, +cid: U32, +bud0: U32, +bud1: U32, +seen: Mc.Img.Trie,
  +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>,
  +k: List<&2, Word(8n)>, +info: U32, +smeta: U32, +fn: Cr.Cir.Func, +ar: Nat,
  inv: SIC.InvT<prims, seen, meta, cg>,
  +hcg0: {SIC.none(Mc.Img.trie.get(k, cg)) == True{} : Bool},
  +hs1: {SIC.nz(seen, k) == True{} : Bool},
  +hprim: {U32.is_eq(U32.and(Mc.Img.trie.find(meta, k), 255), 0) == True{} : Bool},
  +hent: {SIC.Ent(smeta, info) == True{} : Bool},
  +hbyte: {U32.and(Mc.Img.trie.find(prims, k), 255) == Mc.Img.trie.find(prims, k) : U32}) ->
  SIC.Inv(prims, Cg.Cg.compile_def.commit(ok, cid, bud0, bud1, seen, cg, meta, funcs, k, info, smeta, fn, ar)):
  match ok:
    case False{}:
      inv
    case True{}:
      SIC.inv.add(prims, seen, meta, cg, k, smeta, info, inv, hcg0, hs1, hprim, hent, hbyte)

def SIC.inv.built(res: Maybe<&2, Cg.Cg.Out>, +prims: Mc.Img.Trie, +k: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>,
  inv: SIC.InvT<prims, seen, meta, cg>,
  +hcg0: {SIC.none(Mc.Img.trie.get(k, cg)) == True{} : Bool},
  +hs1: {SIC.nz(seen, k) == True{} : Bool},
  +hprim: {U32.is_eq(U32.and(Mc.Img.trie.find(meta, k), 255), 0) == True{} : Bool},
  +hbyte: {U32.and(Mc.Img.trie.find(prims, k), 255) == Mc.Img.trie.find(prims, k) : U32},
  +hid: {U32.is_lt(cid, 8192) == True{} : Bool},
  +h1: {Nat.is_ge(ar, 1n) == True{} : Bool},
  +h4: {Nat.is_le(ar, 4n) == True{} : Bool},
  +hqm: {U32.is_lt(qm, 16) == True{} : Bool}) ->
  SIC.Inv(prims, Cg.Cg.compile_def.built(res, k, ar, qm, Cg.Cg.pack_meta(cid, ar, qm), cid, bud, seen, cg, meta, funcs)):
  match res:
    case None{}:
      inv
    case Some{Cg.Cg.Out{+body, +mr, +dp, _, +ue, +ul, +hnt}}:
      +wrapped = Cg.Cg.wrap_body(ar, ul, body)
      +bud1 = Cg.Cg.spend.stmt(wrapped, Cg.Cg.spend.nat(15n, bud))
      +fn : Cr.Cir.Func = Cr.Cir.Func{ar, Cg.Cg.nat_max(mr, Cg.Cg.r.first(ar)),
        wrapped, [Mc.M.g(Cg.Cg.r.st(ar)), Mc.M.g(Cg.Cg.r.res(ar))], [0, 0]}
      +info = Cg.Cg.pack_info(cid, ar, qm, dp, Bool.not(ue), hnt)
      SIC.inv.commit(U32.is_ne(bud1, 0), prims, cid, bud, bud1, seen, cg, meta, funcs, k, info,
        Cg.Cg.pack_meta(cid, ar, qm), fn, ar, inv, hcg0, hs1, hprim,
        SIC.ent.new(cid, ar, qm, dp, Bool.not(ue), hnt, hid, h1, h4, hqm), hbyte)

def SIC.inv.sig(sr: Cg.Cg.SigRes, +prims: Mc.Img.Trie, +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>,
  inv: SIC.InvT<prims, seen, meta, cg>,
  +hcg0: {SIC.none(Mc.Img.trie.get(k, cg)) == True{} : Bool},
  +hs1: {SIC.nz(seen, k) == True{} : Bool},
  +hprim: {U32.is_eq(U32.and(Mc.Img.trie.find(meta, k), 255), 0) == True{} : Bool},
  +hbyte: {U32.and(Mc.Img.trie.find(prims, k), 255) == Mc.Img.trie.find(prims, k) : U32},
  +hid: {U32.is_lt(cid, 8192) == True{} : Bool},
  +hsr: {CS.Sig.ok(sr) == True{} : Bool}) ->
  SIC.Inv(prims, Cg.Cg.compile_def.sig(sr, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs)):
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
        prims, k, ar, qm, cid, bud, seen, cg, meta, funcs, inv, hcg0, hs1, hprim, hbyte, hid, h1, h4, hqm)
    case Cg.Cg.SigRes.bad{}:
      inv
    case Cg.Cg.SigRes.any{}:
      inv

def SIC.inv.if(ok: Bool, +prims: Mc.Img.Trie, +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>,
  inv: SIC.InvT<prims, seen, meta, cg>,
  hpre: @+hok:{ok == True{} : Bool} -> {SIC.Pre(cid, seen, cg, meta, k) == True{} : Bool},
  +hbyte: {U32.and(Mc.Img.trie.find(prims, k), 255) == Mc.Img.trie.find(prims, k) : U32}) ->
  SIC.Inv(prims, Cg.Cg.compile_def.if(ok, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs)):
  match ok:
    case False{}:
      inv
    case True{}:
      +hp = hpre({==})
      +A = SIC.none(Mc.Img.trie.get(k, cg))
      +B = SIC.nz(seen, k)
      +C = U32.is_lt(cid, 8192)
      +D = U32.is_eq(U32.and(Mc.Img.trie.find(meta, k), 255), 0)
      SIC.inv.sig(Cg.Cg.sig.go(v, 0n, 0n, 0), prims, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, inv,
        IP.img.bool.and4_1(A, B, C, D, hp), IP.img.bool.and4_2(A, B, C, D, hp), IP.img.bool.and4_4(A, B, C, D, hp), hbyte,
        IP.img.bool.and4_3(A, B, C, D, hp), CPf.sig.ok(v))

def SIC.not_false(b: Bool, +h: {Bool.not(b) == False{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.bool.tf({False{} == True{} : Bool}, h)

def SIC.inv.step(+ds: List<&2, Bk.Def>, +prefs: Mc.Img.Trie, +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32, +sz: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie, acc: Cg.Cg.LoopAcc,
  +inv: SIC.Inv(Mc.Img.prims(ds, prefs), acc)) ->
  SIC.Inv(Mc.Img.prims(ds, prefs), Cg.Cg.compile_def(k, v, at, sz, ids, refs, rc, consts, acc)):
  match acc:
    case Cg.Cg.LoopAcc{+cid, +bud, +seen, +cg, +meta, +funcs}:
      +prims = Mc.Img.prims(ds, prefs)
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
      SIC.inv.if(ok, prims, k, v, at, ids, refs, rc, consts, cid, bud, seen1, cg, meta, funcs, inv1,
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
        IP.st.prims.byte(ds, prefs, k))

def SIC.inv.defs(dl: List<&2, Bk.Def>, el: List<&2, Mc.Img.Def>, +ds: List<&2, Bk.Def>, +prefs: Mc.Img.Trie,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie, +acc: Cg.Cg.LoopAcc,
  inv: SIC.Inv(Mc.Img.prims(ds, prefs), acc)) ->
  SIC.Inv(Mc.Img.prims(ds, prefs), Cg.Cg.compile_defs(dl, el, ids, refs, rc, consts, acc)):
  match dl el:
    case Con{Bk.Def{+k, _, +v, _}, rds} Con{Mc.Img.Def{_, +at, +upto}, res}:
      +acc1 = Cg.Cg.compile_def(k, v, at, U32.sub(upto, at), ids, refs, rc, consts, acc)
      SIC.inv.defs(rds, res, ds, prefs, ids, refs, rc, consts, acc1,
        SIC.inv.step(ds, prefs, k, v, at, U32.sub(upto, at), ids, refs, rc, consts, acc, inv))
    case Nil{} _:
      inv
    case Con{_, _} Nil{}:
      inv

def SIC.inv.init(+ds: List<&2, Bk.Def>, +prefs: Mc.Img.Trie) ->
  SIC.InvT<Mc.Img.prims(ds, prefs), Mc.Img.Trie.none{}, Mc.Img.prims(ds, prefs), Mc.Img.Trie.none{}>:
  +P = Mc.Img.prims(ds, prefs)
  SIC.InvT{+k =>
    +gm = Mc.Img.trie.get(k, P)
    IP.img.bool.and4_i(SIC.none(Mc.Img.trie.get(k, Mc.Img.Trie.none{})) || SIC.nz(Mc.Img.Trie.none{}, k),
      SIC.none(Mc.Img.trie.get(k, Mc.Img.Trie.none{})) || SIC.nz(Mc.Img.Trie.none{}, k),
      U32.is_eq(Mv.Disp.id(Mc.Img.trie.find.of(gm)), 0) || SIC.Ent(Mc.Img.trie.find.of(gm), Mc.Img.trie.find.of(Mc.Img.trie.get(k, Mc.Img.Trie.none{}))),
      U32.is_zero(Mc.Img.trie.find(P, k)) || U32.is_eq(Mc.Img.trie.find.of(gm), Mc.Img.trie.find(P, k)),
      {==}, {==},
      K.bool.or_l(U32.is_eq(Mv.Disp.id(Mc.Img.trie.find.of(gm)), 0),
        SIC.Ent(Mc.Img.trie.find.of(gm), Mc.Img.trie.find.of(Mc.Img.trie.get(k, Mc.Img.Trie.none{}))),
        SIC.id_prim(ds, prefs, k)),
      K.bool.or_r(U32.is_zero(Mc.Img.trie.find(P, k)), U32.is_eq(Mc.Img.trie.find.of(gm), Mc.Img.trie.find(P, k)),
        IP.img.u32.eq_refl(Mc.Img.trie.find(P, k))))}

# the invariant at the end of Cg.compile's loop
def SIC.inv.ok(+ds: List<&2, Bk.Def>) -> SIC.Inv(Hp.CgMeta.prims(ds), Hp.CgMeta.accum(ds)):
  SIC.inv.defs(ds, Hp.CgMeta.es(ds), ds, Hp.CgMeta.refs(ds), Hp.CgMeta.ids(ds), Hp.CgMeta.refs(ds), Hp.CgMeta.rc(ds),
    Hp.CgMeta.consts(ds),
    Cg.Cg.LoopAcc{1, 524288, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, Hp.CgMeta.prims(ds), Nil{}},
    SIC.inv.init(ds, Hp.CgMeta.refs(ds)))

def SIC.mc.of(+prims: Mc.Img.Trie, +seen: Mc.Img.Trie, +meta: Mc.Img.Trie, +cg: Mc.Img.Trie,
  inv: SIC.InvT<prims, seen, meta, cg>) -> SIC.MetaCg(meta, cg):
  match inv:
    case SIC.InvT{fn}:
      +k => +hi =>
        +gm = Mc.Img.trie.get(k, meta)
        +gc = Mc.Img.trie.get(k, cg)
        +A = SIC.none(gc) || SIC.nz(seen, k)
        +B = SIC.none(Mc.Img.trie.get(k, seen)) || SIC.nz(seen, k)
        +C = U32.is_eq(Mv.Disp.id(Mc.Img.trie.find.of(gm)), 0) || SIC.Ent(Mc.Img.trie.find.of(gm), Mc.Img.trie.find.of(gc))
        +D = U32.is_zero(Mc.Img.trie.find(prims, k)) || U32.is_eq(Mc.Img.trie.find.of(gm), Mc.Img.trie.find(prims, k))
        +hc = IP.img.bool.and4_3(A, B, C, D, fn(k))
        K.bool.case(U32.is_eq(Mv.Disp.id(Mc.Img.trie.find(meta, k)), 0),
          {SIC.Ent(Mc.Img.trie.find(meta, k), Mc.Img.trie.find(cg, k)) == True{} : Bool},
          +ht => K.bool.ff({SIC.Ent(Mc.Img.trie.find(meta, k), Mc.Img.trie.find(cg, k)) == True{} : Bool}, (%ht : {Bool.not(_) == True{} : Bool}; hi)),
          +hf => (%hf : {Bool.or(_, SIC.Ent(Mc.Img.trie.find(meta, k), Mc.Img.trie.find(cg, k))) == True{} : Bool}; hc))

def SIC.pl.of(+prims: Mc.Img.Trie, +seen: Mc.Img.Trie, +meta: Mc.Img.Trie, +cg: Mc.Img.Trie,
  inv: SIC.InvT<prims, seen, meta, cg>, +k: List<&2, Word(8n)>) ->
  {U32.is_zero(Mc.Img.trie.find(prims, k)) || U32.is_eq(Mc.Img.trie.find(meta, k), Mc.Img.trie.find(prims, k)) == True{} : Bool}:
  +gm = Mc.Img.trie.get(k, meta)
  +gc = Mc.Img.trie.get(k, cg)
  +A = SIC.none(gc) || SIC.nz(seen, k)
  +B = SIC.none(Mc.Img.trie.get(k, seen)) || SIC.nz(seen, k)
  +C = U32.is_eq(Mv.Disp.id(Mc.Img.trie.find.of(gm)), 0) || SIC.Ent(Mc.Img.trie.find.of(gm), Mc.Img.trie.find.of(gc))
  +D = U32.is_zero(Mc.Img.trie.find(prims, k)) || U32.is_eq(Mc.Img.trie.find.of(gm), Mc.Img.trie.find(prims, k))
  IP.img.bool.and4_4(A, B, C, D, SIC.inv.at(prims, seen, meta, cg, inv, k))

def SIC.inv.mc(+prims: Mc.Img.Trie, acc: Cg.Cg.LoopAcc, inv: SIC.Inv(prims, acc)) ->
  SIC.MetaCg(SIC.acc.meta(acc), SIC.acc.cg(acc)):
  match acc:
    case Cg.Cg.LoopAcc{_, _, +seen, +cg, +meta, _}:
      SIC.mc.of(prims, seen, meta, cg, inv)

def SIC.inv.pl(+prims: Mc.Img.Trie, acc: Cg.Cg.LoopAcc, inv: SIC.Inv(prims, acc), +k: List<&2, Word(8n)>) ->
  {U32.is_zero(Mc.Img.trie.find(prims, k)) || U32.is_eq(Mc.Img.trie.find(SIC.acc.meta(acc), k), Mc.Img.trie.find(prims, k)) == True{} : Bool}:
  match acc:
    case Cg.Cg.LoopAcc{_, _, +seen, +cg, +meta, _}:
      SIC.pl.of(prims, seen, meta, cg, inv, k)

def SIC.inv.mc2(+prims: Mc.Img.Trie, +acc: Cg.Cg.LoopAcc, inv: SIC.Inv(prims, acc), +meta: Mc.Img.Trie, +cg: Mc.Img.Trie,
  +em: {SIC.acc.meta(acc) == meta : Mc.Img.Trie}, +ec: {SIC.acc.cg(acc) == cg : Mc.Img.Trie}) -> SIC.MetaCg(meta, cg):
  %em : SIC.MetaCg(_, cg)
  %ec : SIC.MetaCg(SIC.acc.meta(acc), _)
  SIC.inv.mc(prims, acc, inv)

def SIC.inv.pl2(+prims: Mc.Img.Trie, +acc: Cg.Cg.LoopAcc, inv: SIC.Inv(prims, acc), +meta: Mc.Img.Trie,
  +em: {SIC.acc.meta(acc) == meta : Mc.Img.Trie}, +k: List<&2, Word(8n)>) ->
  {U32.is_zero(Mc.Img.trie.find(prims, k)) || U32.is_eq(Mc.Img.trie.find(meta, k), Mc.Img.trie.find(prims, k)) == True{} : Bool}:
  %em : {U32.is_zero(Mc.Img.trie.find(prims, k)) || U32.is_eq(Mc.Img.trie.find(_, k), Mc.Img.trie.find(prims, k)) == True{} : Bool}
  SIC.inv.pl(prims, acc, inv, k)

def SIC.eq.meta(+ds: List<&2, Bk.Def>) -> {SIC.acc.meta(Hp.CgMeta.accum(ds)) == Img.SI.meta(ds) : Mc.Img.Trie}:
  {==}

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
