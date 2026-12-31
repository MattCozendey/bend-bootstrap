# The steps of a SPIR-V role
# ==========================
#
# LEMMA steps: each step of the resident machine stands for one of the low language with its answers in the slot (paged.bend).
# LEMMA reads: and others read in its memory what the low language has there.

import Base
import ../../../Shared/shared.bend as Sd2
import ../../../Shared/tree.bend as Tr
import ../../../Shared/order.bend as O
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/nums.bend as Nu
import ../../../Shared/proofs/lin.bend as Li
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Native/proofs/view.bend as Nv
import ../../../Compiler/Runtime/impl.bend as Rt
import ../../../Compiler/Runtime/program.bend as Rp
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../../shared/roles/proofs/state.bend as St
import ../../shared/roles/proofs/paged.bend as Pg
import ../../shared/roles/proofs/goes_map.bend as G
import ../../shared/roles/proofs/goes_slot.bend as Gs
import ../../Pair/Model/host.bend as H
import ../../Pair/role.bend as Ro
import ../tuning.bend as Tune
import ../Model/impl.bend as Sv
import ../Model/host.bend as Sh
import ../Model/shared/memory.bend as Mm
import ../Model/shared/dispatch.bend as Ds
import ../Model/proofs/free.bend as Sf
import ../Machine/impl.bend as Ma
import ../Machine/proofs/checks.bend as Ck
import ../Machine/proofs/host/model.bend as Md
import ../Machine/proofs/host/law.bend as Lw
import ../Machine/proofs/host/awake.bend as Aw
import ../Machine/proofs/host/serve.bend as Sr
import ../Machine/proofs/host/proof.bend as Pf
import ../Machine/proofs/host/slice.bend as Sc
import ../Machine/proofs/host/stand.bend as Sd
import ../Machine/proofs/host/loads.bend as Ld
import ../Link/impl.bend as Lk
import ../Link/spec.bend as Ls
import ../Link/proofs/rel.bend as Re
import ../Link/proofs/step.bend as Sp
import ../Link/proofs/frames.bend as Fr
import ../Machine/proofs/tail.bend as Tl
import ../Machine/proofs/host/live.bend as Lv
import ../../shared/place.bend as Pl
import ../../shared/label.bend as Lb
import ../Link/proofs/turn_out.bend as To
import ./role_read.bend as Rr
import ./role_step.bend as Rs

def Place.of(mapped: Bool) -> Sh.Spirv.Window:
  Bool.pick(Sh.Spirv.Window, mapped, Sh.Spirv.Window.request{}, Sh.Spirv.Window.local{})

# a step of the machine in a pair, as src/Targets/Pair/instances.bend drives it
def drive(live: H.Live, mapped: Bool, f: Nat, x: Rs.Res(), bs: T.Bytes()) -> Sc.Slice():
  Sh.Spirv.drive(live, Place.of(mapped), f, x, bs)

# Nothing to protect
# ------------------

def safe.of(+k: Nat, +t: H.Regions(), +ps: H.Ports(), fair: Ro.Live.is_fair(H.Live{k, t, ps}, Nil{})) -> (@+a: Nat -> @+n: Nat -> {H.Live.safe(H.Live{k, t, ps}, a, n) == True{} : Bool}):
  +a => +n => fair(a)(n)({==})

def free(live: H.Live, mapped: Bool, +f: Nat, +x: Rs.Res(), +bs: T.Bytes(), fair: Ro.Live.is_fair(live, Nil{}), far: {mapped == False{} : Bool}) ->
  {drive(live, mapped, f, x, bs) == Sh.Spirv.drive(Gs.Slot(Pg.Live.slot(live)), Sh.Spirv.Window.local{}, f, x, bs) : Sc.Slice()}:
  match live mapped:
    case H.Live{+k, +t, +ps} True{}:
      K.ft({drive(H.Live{k, t, ps}, True{}, f, x, bs) == Sh.Spirv.drive(Gs.Slot(k), Sh.Spirv.Window.local{}, f, x, bs) : Sc.Slice()}, far)
    case H.Live{+k, +t, +ps} False{}:
      Sf.drive.is_free(k, t, ps, Sh.Spirv.Window.local{}, f, x, bs, safe.of(k, t, ps, fair))

# what a step owes, whatever the pair protects
def Owes(+due: Bool, +fx: Nat, +fy: Nat, +long: Nat, +mo: Nat, +bs: T.Bytes(), +x: Rs.Res(), +y: St.Cell, +live: H.Live, +mapped: Bool, +f: Nat) -> Type:
  Rs.Owes(due, fx, fy, long, mo, bs, y, drive(live, mapped, f, x, bs))

# A machine that waits
# --------------------

# the same start with the row in place of the request
def starts.other(+top: Nat, +turn: U32, +bank: Bool, +j: Nat, +db: Mm.Buffers, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +most: U32, +m: Mm.Buffers, +g2: Sr.Grows(), +q: T.Bytes(), +bs: T.Bytes(),
  h: To.Starts(top, turn, bank, Md.Steps(j, Md.Next(db, Md.Rest{ts, gs, Nil{}, [q]}), most), m, g2, Nil{}, [q])) -> To.Starts(top, turn, bank, Md.Steps(j, Md.Next(db, Md.Rest{ts, gs, [bs], Nil{}}), most), m, g2, [bs], Nil{}):
  (+up, (+left, (+b, (+us, ((+o, +ec), cond))))) = h
  (up, (left, (b, (us, ((o, Sd.other(j, db, ts, gs, [q], [bs], Nil{}, most, Lv.Vars(Tl.Kept{Bool.pick(U32, up, 1, 0), left, U32.add(turn, 1), U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, U32.mul(2, U32.from_nat(top)), 4294967295, m}, o), m, b, us, g2, Nil{}, ec)), cond)))))

def live.at(+c: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Pl.Places, +ls: Lb.Labels, +turn: U32, +alloc: U32, +run: U32, +ba: Nt.Ins, +br: Nt.Ins, +words: Nat, +g: U32, +most: U32, +fx: Nat, +fy: Nat, +due: Bool, +fine: Rs.Fine(Rs.Prog{c, ds, top, ps, ls, turn, alloc, run, ba, br, words, g, most}), +ft: Rs.Fits(due, fx, fy, c), +x: Rs.Res(), +y: St.Cell, +live: H.Live, +mapped: Bool, fair: Ro.Live.is_fair(live, Nil{}), far: {mapped == False{} : Bool}, +f: Nat, +bs: T.Bytes(), +long: Nat, +mo: Nat, met: Ro.Due.is_met(Ro.Due{due, fx, long, mo}, f, Ro.size(bs)), h: Rs.Rests(Rs.Prog{c, ds, top, ps, ls, turn, alloc, run, ba, br, words, g, most}, x, y)) ->
  Owes(due, fx, fy, long, mo, bs, x, y, live, mapped, f):
  (+ws, (+gr, (+pg, (+oks, (+bank, (+db, (+os, (+ts, (+gs, (+j, (+m, (+g2, (+q, (+ex, (+ey, ((+one, (+hj, (+sd, +sts))), _)))))))))))))))) = h
  +i = Pg.Live.slot(live)
  %Equal.sym(Rs.Res(), x, Sd.Live(words, g, most, db, os, ts, gs), ex) : Owes(due, fx, fy, long, mo, bs, _, y, live, mapped, f)
  %Equal.sym(St.Cell, y, Rs.Low(c, ws, gr, pg, most, oks), ey) : Owes(due, fx, fy, long, mo, bs, Sd.Live(words, g, most, db, os, ts, gs), _, live, mapped, f)
  %Equal.sym(Sc.Slice(), drive(live, mapped, f, Sd.Live(words, g, most, db, os, ts, gs), bs), Sc.Adv(i, f, Lw.Host(words, g, most), Rs.Here(words, g, most, db, os, ts, gs, bs)),
    Equal.trans(Sc.Slice(), drive(live, mapped, f, Sd.Live(words, g, most, db, os, ts, gs), bs), Sh.Spirv.drive(Gs.Slot(i), Sh.Spirv.Window.local{}, f, Sd.Live(words, g, most, db, os, ts, gs), bs), Sc.Adv(i, f, Lw.Host(words, g, most), Rs.Here(words, g, most, db, os, ts, gs, bs)),
      free(live, mapped, f, Sd.Live(words, g, most, db, os, ts, gs), bs, fair, far), Sd.takes(i, f, words, g, most, db, os, ts, gs, bs, one))) : Rs.Owes(due, fx, fy, long, mo, bs, Rs.Low(c, ws, gr, pg, most, oks), _)
  Rs.begun(Rs.Prog{c, ds, top, ps, ls, turn, alloc, run, ba, br, words, g, most}, fx, fy, due, fine, ft, i, f, db, os, ts, gs, bs, j, hj, long, mo, Rs.met.data(due, fx, f, long, mo, Ro.size(bs), met), bank, ws, gr, pg, oks, m, g2,
    (one, (hj, (sd, starts.other(top, turn, bank, j, Mm.Buffers.settle(db), ts, gs, most, m, g2, q, bs, sts)))))

# LEMMA
def live.step(e: Rs.Prog, +fx: Nat, +fy: Nat, +due: Bool, +fine: Rs.Fine(e), +ft: Rs.Fits(due, fx, fy, Rs.Prog.src(e)), +x: Rs.Res(), +y: St.Cell, +live: H.Live, +mapped: Bool, fair: Ro.Live.is_fair(live, Nil{}), far: {mapped == False{} : Bool}, +f: Nat, +bs: T.Bytes(), +long: Nat, +mo: Nat, met: Ro.Due.is_met(Ro.Due{due, fx, long, mo}, f, Ro.size(bs)), h: Rs.Rests(e, x, y)) ->
  Owes(due, fx, fy, long, mo, bs, x, y, live, mapped, f):
  match e:
    case Rs.Prog{+c, +ds, +top, +ps, +ls, +turn, +alloc, +run, +ba, +br, +words, +g, +most}:
      live.at(c, ds, top, ps, ls, turn, alloc, run, ba, br, words, g, most, fx, fy, due, fine, ft, x, y, live, mapped, fair, far, f, bs, long, mo, met, h)

# LEMMA
def live.reads(+c: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Pl.Places, +ls: Lb.Labels, +turn: U32, +alloc: U32, +run: U32, +ba: Nt.Ins, +br: Nt.Ins, +words: Nat, +g: U32, +most: U32, +x: Rs.Res(), +y: St.Cell, +a: Nat, +n: Nat, +out: T.Bytes(), h: Rs.Rests(Rs.Prog{c, ds, top, ps, ls, turn, alloc, run, ba, br, words, g, most}, x, y), +e: {Pg.look(y, a, n) == Some{out} : Maybe<&2, T.Bytes()>}) -> {Sh.Spirv.read(x, a, n) == Some{out} : Maybe<&2, T.Bytes()>}:
  (+ws, (+gr, (+pg, (+oks, (+bank, (+db, (+os, (+ts, (+gs, (+j, (+m, (+g2, (+q, (+ex, (+ey, ((_, (_, ((_, (_, ((_, (_, ((_, (+hw, (+hc, _))), _))), _))), _))), +same)))))))))))))))) = h
  +e1 = {(%ey : {Pg.look(_, a, n) == Some{out} : Maybe<&2, T.Bytes()>}; e) : {Pg.look(Rs.Low(c, ws, gr, pg, most, oks), a, n) == Some{out} : Maybe<&2, T.Bytes()>}}
  %Equal.sym(Rs.Res(), x, Sd.Live(words, g, most, db, os, ts, gs), ex) : {Sh.Spirv.read(_, a, n) == Some{out} : Maybe<&2, T.Bytes()>}
  Equal.trans(Maybe<&2, T.Bytes()>, Sh.Spirv.read(Sd.Live(words, g, most, db, os, ts, gs), a, n), Maybe.bind(&2, Mm.Buffer, T.Bytes(), Mm.Buffers.at(Mm.Buffers.settle(db), 1), b => Sh.Spirv.slice(a, n, b)), Some{out}, Ld.reads(words, g, most, db, os, ts, gs, a, n),
    (%same : {Maybe.bind(&2, Mm.Buffer, T.Bytes(), _, b => Sh.Spirv.slice(a, n, b)) == Some{out} : Maybe<&2, T.Bytes()>}; Rr.slice.is(a, n, ws, pg, out, Re.Nums{ps, ls}, m, hw, hc, e1)))
