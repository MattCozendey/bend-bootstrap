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
import ../Machine/proofs/host/may.bend as Hm
import ../Machine/proofs/host/sure.bend as Sure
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
import ../Link/proofs/state.bend as Lst
import ../Link/proofs/step.bend as Sp
import ../Link/proofs/frames.bend as Fr
import ../Machine/proofs/tail.bend as Tl
import ../Machine/proofs/host/live.bend as Lv
import ../../shared/place.bend as Pl
import ../../shared/label.bend as Lb
import ../Link/proofs/session.bend as Ss
import ../Link/proofs/boot.bend as Bt
import ../Link/proofs/decode_prog.bend as De
import ../Shader/proofs/lane.bend as L
import ../Link/proofs/block.bend as Bl
import ../Link/proofs/turn.bend as Tu
import ../Code/impl.bend as Cd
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
    (%same : {Maybe.bind(&2, Mm.Buffer, T.Bytes(), _, b => Sh.Spirv.slice(a, n, b)) == Some{out} : Maybe<&2, T.Bytes()>}; Rr.slice.is(a, n, ws, pg, out, Re.Nums{ps, ls, Nil{}}, m, hw, hc, e1)))
# A new machine
# -------------

# The number of the words of the machine has no name here: the kernel would build the machine to see that the name and the length are one.

def Group(k: Word(16n)) -> U32:
  U32.inc(U32{Sd2.Word.pad(16n, 16n, k)})

# the machine of the module of c, before its first row
def New(+due: Bool, +fx: Nat, +fy: Nat, +x: Rs.Res(), +y: St.Cell) -> Data:
  Sigma<&2, &2, Rp.Source, c => Sigma<&2, &2, List<&2, Nat>, ds => Sigma<&2, &2, T.Bytes(), w => Sigma<&2, &2, Word(64n), m => Sigma<&2, &2, Sr.Grows(), grows => Sigma<&2, &2, List<&2, Sv.Spirv.Round>, ts => Sigma<&2, &2, Word(16n), groups => Sigma<&2, &2, List<&2, Nat>, os => Sigma<&2, &2, List<&2, Bool>, oks =>
    K.P2({x == Sh.Spirv.Resident.new{w, Sv.Spirv.Driver{m, grows, True{}, ts, groups, os}} : Rs.Res()}, K.P2({y == Rs.Low(c, Nil{}, Rp.Start.regs(~Tune.layout()), Rt.Start.pages(~Tune.layout()), Sv.Spirv.most(m), oks) : St.Cell}, K.P2(Ss.CompiledProg(c, ds, w), Rs.Fits(due, fx, fy, c))))>>>>>>>>>

def opened.of(+ms: List<&2, U32>, +code: List<&2, U32>, +w: T.Bytes(), +i: Nat, +f: Nat, +ok: Bool, +m: Word(64n), +grows: Sr.Grows(), +ts: List<&2, Sv.Spirv.Round>, +groups: Word(16n), +os: List<&2, Nat>, +bs: T.Bytes(),
  ep: {Maybe.bind(&2, List<&2, U32>, Sv.Spirv.Program, Sv.Spirv.words(w), ws => Sv.Spirv.program(ws)) == Some{Sv.Spirv.Program{[Sv.Spirv.Part{Ck.Tree(List.length(&2, U32, ms)), Ds.Code.of(Ck.Tree(List.length(&2, U32, ms)))}], code}} : Maybe<&2, Sv.Spirv.Program>}) ->
  {Sh.Spirv.drive(Gs.Slot(i), Sh.Spirv.Window.local{}, f, Sh.Spirv.Resident.new{w, Sv.Spirv.Driver{m, grows, ok, ts, groups, os}}, bs) ==
    Bool.pick(Sc.Slice(), ok, Sc.Adv(i, f, Lw.Host(List.length(&2, U32, ms), Group(groups), Sv.Spirv.most(m)), Rs.Here(List.length(&2, U32, ms), Group(groups), Sv.Spirv.most(m), Sv.Spirv.first(code), os, ts, grows, bs)), Sc.Ends(Oc.Outcome.refused{})) : Sc.Slice()}:
  match ok:
    case True{}:
      %Equal.sym(Maybe<&2, Sv.Spirv.Program>, Maybe.bind(&2, List<&2, U32>, Sv.Spirv.Program, Sv.Spirv.words(w), ws => Sv.Spirv.program(ws)), Some{Sv.Spirv.Program{[Sv.Spirv.Part{Ck.Tree(List.length(&2, U32, ms)), Ds.Code.of(Ck.Tree(List.length(&2, U32, ms)))}], code}}, ep) :
        {Sh.Spirv.start(Gs.Slot(i), Sh.Spirv.Window.local{}, _, True{}, f, m, groups, os, ts, grows, bs) == Sc.Adv(i, f, Lw.Host(List.length(&2, U32, ms), Group(groups), Sv.Spirv.most(m)), Rs.Here(List.length(&2, U32, ms), Group(groups), Sv.Spirv.most(m), Sv.Spirv.first(code), os, ts, grows, bs)) : Sc.Slice()}
      {==}
    case False{}:
      %Equal.sym(Maybe<&2, Sv.Spirv.Program>, Maybe.bind(&2, List<&2, U32>, Sv.Spirv.Program, Sv.Spirv.words(w), ws => Sv.Spirv.program(ws)), Some{Sv.Spirv.Program{[Sv.Spirv.Part{Ck.Tree(List.length(&2, U32, ms)), Ds.Code.of(Ck.Tree(List.length(&2, U32, ms)))}], code}}, ep) :
        {Sh.Spirv.start(Gs.Slot(i), Sh.Spirv.Window.local{}, _, False{}, f, m, groups, os, ts, grows, bs) == Sc.Ends(Oc.Outcome.refused{}) : Sc.Slice()}
      {==}

# the module decodes to the machine with its code
def opened(+code: List<&2, U32>, +w: T.Bytes(), +i: Nat, +f: Nat, +ok: Bool, +m: Word(64n), +grows: Sr.Grows(), +ts: List<&2, Sv.Spirv.Round>, +groups: Word(16n), +os: List<&2, Nat>, +bs: T.Bytes(), +ew: {w == Ls.Code.bytes(Ma.Machine.words(), code) : T.Bytes()}, hlim: De.CodeFits(code)) ->
  {Sh.Spirv.drive(Gs.Slot(i), Sh.Spirv.Window.local{}, f, Sh.Spirv.Resident.new{w, Sv.Spirv.Driver{m, grows, ok, ts, groups, os}}, bs) ==
    Bool.pick(Sc.Slice(), ok, Sc.Adv(i, f, Lw.Host(List.length(&2, U32, Ma.Machine.words()), Group(groups), Sv.Spirv.most(m)), Rs.Here(List.length(&2, U32, Ma.Machine.words()), Group(groups), Sv.Spirv.most(m), Sv.Spirv.first(code), os, ts, grows, bs)), Sc.Ends(Oc.Outcome.refused{})) : Sc.Slice()}:
  opened.of(Ma.Machine.words(), code, w, i, f, ok, m, grows, ts, groups, os, bs,
    (%Equal.sym(T.Bytes(), w, Ls.Code.bytes(Ma.Machine.words(), code), ew) : {Maybe.bind(&2, List<&2, U32>, Sv.Spirv.Program, Sv.Spirv.words(_), ws => Sv.Spirv.program(ws)) == Some{Sv.Spirv.Program{[Sv.Spirv.Part{Ck.Tree(List.length(&2, U32, Ma.Machine.words())), Ds.Code.of(Ck.Tree(List.length(&2, U32, Ma.Machine.words())))}], code}} : Maybe<&2, Sv.Spirv.Program>};  De.program.machine(code, hlim)))

def time.less(due: Bool, +a: Nat, +b: Nat, +f: Nat, h: L.Le(a, b), g: Rs.Time(due, b, f)) -> Rs.Time(due, a, f):
  match due:
    case True{}:
      K.le.trans(a, b, f, h, g)
    case False{}:
      Unit{}

# a host that gives up at once: what it owes for any step of the low language
def Ended(due: Bool, +s: Sc.Slice()) -> Data:
  Gs.Pulse.quits(Rs.Res(), due, s)

def ended.same(+due: Bool, +fx: Nat, +fy: Nat, m: Rs.Pulse(), +a: Rs.Res(), +o: Oc.Outcome, h: G.Quits(due, o)) -> Rs.Same(x => y => Rs.Live(due, fx, fy, x, y), due, m, Some{H.Pulse.end{a, o}}):
  match m:
    case None{}:
      Unit{}
    case Some{H.Pulse.end{_, _}}:
      Inr{Inr{h}}
    case Some{H.Pulse.reply{_, _}}:
      h

def ended.owes(+due: Bool, +fx: Nat, +fy: Nat, +long: Nat, +mo: Nat, +f: Nat, +ts: List<&2, Sv.Spirv.Round>, +bs: T.Bytes(), +y: St.Cell, s: Sc.Slice(), met: Ro.Due.is_met(Ro.Due{due, fx, long, mo}, f, Ro.size(bs)), h: Ended(due, s)) -> Rs.Owes(due, fx, fy, long, mo, bs, y, s):
  match s:
    case None{}:
      Empty.absurd(Rs.Owes(due, fx, fy, long, mo, bs, y, None{}), h)
    case Some{H.Pulse.reply{+a, +q}}:
      Empty.absurd(Rs.Owes(due, fx, fy, long, mo, bs, y, Some{H.Pulse.reply{a, q}}), h)
    case Some{H.Pulse.end{+a, +o}}:
      (0n, (Rs.Fuel(due, fy, f, ts), (Rs.fuel.met(due, fx, fy, f, ts, long, mo, Ro.size(bs), met), ended.same(due, fx, fy, Pg.drive(Gs.Slot(0n), False{}, Rs.Fuel(due, fy, f, ts), y, bs), a, o, h))))

# the boot found no memory
def seen.ends(+due: Bool, +i: Nat, +f: Nat, +h: Sv.Spirv.Host, +x: Sv.Spirv.Next, w: Rs.Seen(i, f, h, x, Sc.Ends(Oc.Outcome.out_of_memory{}), due)) -> Ended(due, Sc.Adv(i, f, h, x)):
  match w:
    case Inl{+e}:
      %Equal.sym(Sc.Slice(), Sc.Adv(i, f, h, x), Sc.Ends(Oc.Outcome.out_of_memory{}), e) : Ended(due, _)
      Inl{{==}}
    case Inr{(+e, +d)}:
      %Equal.sym(Sc.Slice(), Sc.Adv(i, f, h, x), Sc.Ends(Oc.Outcome.not_done{}), e) : Ended(due, _)
      Inr{({==}, d)}

def boot.none(+top: Nat, +linked: List<&2, U32>, +due: Bool, +i: Nat, +f: Nat, +m: Word(64n), +grows: Sr.Grows(), +ts: List<&2, Sv.Spirv.Round>, +groups: Word(16n), +os: List<&2, Nat>, +bs: T.Bytes(), +t: Rs.Time(due, Lw.Bound(Nu.n48(), O.Page.never()), f),
  h: Bt.BootOom.of(Nu.n48(), Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), ts, grows, [bs]), Nil{}, Sv.Spirv.most(m))) -> Ended(due, Sc.Adv(i, f, Lw.Host(List.length(&2, U32, Ma.Machine.words()), Group(groups), Sv.Spirv.most(m)), Rs.Here(List.length(&2, U32, Ma.Machine.words()), Group(groups), Sv.Spirv.most(m), Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), os, ts, grows, bs))):
  (+kb, (+hk, ((+d, (+vs, (+mb, (+b, (+r, (+ek, (+hq, +on))))))), +e))) = h
  seen.ends(due, i, f, Lw.Host(List.length(&2, U32, Ma.Machine.words()), Group(groups), Sv.Spirv.most(m)), Rs.Here(List.length(&2, U32, Ma.Machine.words()), Group(groups), Sv.Spirv.most(m), Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), os, ts, grows, bs),
    Rs.seen(due, i, f, List.length(&2, U32, Ma.Machine.words()), Group(groups), Sv.Spirv.most(m), Lw.Bound(1n+d, Lw.Peak(Group(groups), ts)), Rs.Here(List.length(&2, U32, Ma.Machine.words()), Group(groups), Sv.Spirv.most(m), Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), os, ts, grows, bs), Sc.Ends(Oc.Outcome.out_of_memory{}),
      time.less(due, Lw.Bound(1n+d, Lw.Peak(Group(groups), ts)), Lw.Bound(Nu.n48(), O.Page.never()), f, Ss.lw.bound.mono(O.Page.never(), {==}, 1n+d, Nu.n48(), Lw.Peak(Group(groups), ts), (%ek : L.Le(_, Nu.n48()); hk)), t),
      Sd.stops(i, List.length(&2, U32, Ma.Machine.words()), Group(groups), Sv.Spirv.most(m), De.machine.single.le(), (De.groups.pos(groups), De.most.lt65536(m)), d, Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), os, ts, grows, [bs], vs, mb, b, r, hq, Hm.free(d, Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), ts, grows, [bs]), Sv.Spirv.most(m), Md.plain.not(Sv.Spirv.most(m), De.most.lt65536(m)), Md.Cfg.on{vs, mb, b, r}, {==}, on), Oc.Outcome.out_of_memory{},
        (%ek : {Md.Steps(_, Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), ts, grows, [bs]), Sv.Spirv.most(m)) == Md.Cfg.end{Oc.Outcome.out_of_memory{}} : Md.Cfg};
         Hm.free(kb, Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), ts, grows, [bs]), Sv.Spirv.most(m), Md.plain.not(Sv.Spirv.most(m), De.most.lt65536(m)), Md.Cfg.end{Oc.Outcome.out_of_memory{}}, {==}, e)))))

def cost.is(+c: Rp.Source, +fy: Nat) -> {Lw.Bound(Nat.add(Nu.n48(), Rs.Turns(c, fy)), O.Page.never()) == Rs.Cost(c, fy) : Nat}:
  {==}

# the steps of the boot are among those of a turn
def boot.cost(+c: Rp.Source, +fy: Nat) -> L.Le(Lw.Bound(Nu.n48(), O.Page.never()), Rs.Cost(c, fy)):
  %cost.is(c, fy) : L.Le(Lw.Bound(Nu.n48(), O.Page.never()), _)
  Ss.lw.bound.mono(O.Page.never(), {==}, Nu.n48(), Nat.add(Nu.n48(), Rs.Turns(c, fy)), O.Page.never(), K.le.add(Nu.n48(), Rs.Turns(c, fy)))

def boot.time(due: Bool, +c: Rp.Source, +fx: Nat, +fy: Nat, +f: Nat, +long: Nat, +mo: Nat, +n: Nat, ft: Rs.Fits(due, fx, fy, c), h: Ro.Due.is_met(Ro.Due{due, fx, long, mo}, f, n)) -> Rs.Time(due, Lw.Bound(Nu.n48(), O.Page.never()), f):
  match due:
    case True{}:
      K.le.trans(Lw.Bound(Nu.n48(), O.Page.never()), Rs.Cost(c, fy), f, boot.cost(c, fy), K.le.trans(Rs.Cost(c, fy), fx, f, ft, K.and.l(Nat.is_le(fx, f), Nat.is_le(n, long), h)))
    case False{}:
      Unit{}

# the first turn after the boot
def boot.goes(+c: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Pl.Places, +ls: Lb.Labels, +turn: U32, +alloc: U32, +run: U32, +ba: Nt.Ins, +br: Nt.Ins, +linked: List<&2, U32>, +regs: List<&2, Nt.Wd>, +len: Li.Le(Nv.Wds.length(regs), 8n), +oks: List<&2, Bool>, +due: Bool, +fx: Nat, +fy: Nat, +i: Nat, +f: Nat, +m: Word(64n), +grows: Sr.Grows(), +ts: List<&2, Sv.Spirv.Round>, +groups: Word(16n), +os: List<&2, Nat>, +fine: Rs.Fine(Rs.Prog{c, ds, top, ps, ls, turn, alloc, run, ba, br, List.length(&2, U32, Ma.Machine.words()), Group(groups), Sv.Spirv.most(m)}), +ft: Rs.Fits(due, fx, fy, c), +bs: T.Bytes(), +long: Nat, +mo: Nat, +met: Rs.Met(due, fx, f, long, Ro.size(bs)),
  +lt: {U32.is_lt(Sv.Spirv.most(m), 65536) == True{} : Bool}, +env: Ss.ProgEnv(c, ds, top, ps, ls, Nil{}, Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked))), +bl: Bl.Block(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, ls, Nil{}}, Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), U32.add(turn, 1), U32.add(U32.add(turn, 1), 76)),
  h: Bt.BootEither.of(regs, Re.Nums{ps, ls, Nil{}}, top, U32.mul(2, U32.from_nat(top)), turn, U32.to_nat(Sv.Spirv.most(m)), Nil{}, Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), ts, grows, [bs]), Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), [bs], Nil{}, Sv.Spirv.most(m))) -> Rs.Owes(due, fx, fy, long, mo, bs, Rs.Low(c, Nil{}, regs, Rt.Start.pages(~Tune.layout()), Sv.Spirv.most(m), oks), Sc.Adv(i, f, Lw.Host(List.length(&2, U32, Ma.Machine.words()), Group(groups), Sv.Spirv.most(m)), Rs.Here(List.length(&2, U32, Ma.Machine.words()), Group(groups), Sv.Spirv.most(m), Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), os, ts, grows, bs))):
  match h:
    case Inl{hoom}:
      ended.owes(due, fx, fy, long, mo, f, ts, bs, Rs.Low(c, Nil{}, regs, Rt.Start.pages(~Tune.layout()), Sv.Spirv.most(m), oks), Sc.Adv(i, f, Lw.Host(List.length(&2, U32, Ma.Machine.words()), Group(groups), Sv.Spirv.most(m)), Rs.Here(List.length(&2, U32, Ma.Machine.words()), Group(groups), Sv.Spirv.most(m), Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), os, ts, grows, bs)), Rs.met.back(due, fx, f, long, mo, Ro.size(bs), met),
        boot.none(top, linked, due, i, f, m, grows, ts, groups, os, bs, boot.time(due, c, fx, fy, f, long, mo, Ro.size(bs), ft, Rs.met.back(due, fx, f, long, mo, Ro.size(bs), met)), hoom))
    case Inr{Tuple{+g2, Tuple{+kb, Tuple{+mb, Tuple{+hk, Tuple{+s3, Tuple{+s2, Tuple{+z1, Tuple{+z2, Tuple{+r5, Tuple{+inv, +at}}}}}}}}}}}:
      Rs.begun(Rs.Prog{c, ds, top, ps, ls, turn, alloc, run, ba, br, List.length(&2, U32, Ma.Machine.words()), Group(groups), Sv.Spirv.most(m)}, fx, fy, due, fine, ft, i, f, Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), os, ts, grows, bs, kb, hk, long, mo, met, True{}, Nil{}, regs, Rt.Start.pages(~Tune.layout()), oks, mb, g2,
        ({==}, (hk, ((Ss.prog_env.same3(c, ds, top, ps, ls, Nil{}, Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), mb, s3, env),
          (Bl.block.same3(Tu.Out.xs(Lk.Turn.out()), Re.Nums{ps, ls, Nil{}}, Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), mb, U32.add(turn, 1), U32.add(U32.add(turn, 1), 76), s3, bl),
            (inv, (r5, (Ss.flat_zero.of.none(mb, Mm.Buffers.at(mb, 2), {==}, s2), (Ss.size_most.to.bound(mb, 1, Sv.Spirv.most(m), lt, z1), (Ss.size_most.to.bound(mb, 2, Sv.Spirv.most(m), lt, z2), ({==}, Lst.regs.one(regs, len))))))))),
            (%Hm.same(kb, Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), ts, grows, [bs]), Sv.Spirv.most(m), Md.plain.not(Sv.Spirv.most(m), lt), Rs.quiet.sound(Sure.Steps(kb, Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), ts, grows, [bs]), Sv.Spirv.most(m)), [bs], Nil{}, Rs.starts.quiet(top, turn, True{}, Sure.Steps(kb, Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), ts, grows, [bs]), Sv.Spirv.most(m)), mb, g2, [bs], Nil{}, at))) : To.Starts(top, turn, True{}, _, mb, g2, [bs], Nil{}); at)))))

def boot.of(+c: Rp.Source, +top: Nat, +ps: Pl.Places, +ls: Lb.Labels, +turn: U32, +linked: List<&2, U32>, +regs: List<&2, Nt.Wd>, +eregs: {regs == Rp.Start.regs(~Tune.layout()) : List<&2, Nt.Wd>}, +m: Word(64n), +grows: Sr.Grows(), +ts: List<&2, Sv.Spirv.Round>, +groups: Word(16n), +os: List<&2, Nat>, +bs: T.Bytes(),
  +hl: Ss.Boots(Cd.Out.body(Lk.Boot.out.of(regs, Lk.Frames.pages(U32.from_nat(top))), Lk.Fn.boot(), 0n), ps, ls, linked), +t24: {N.fits(Nu.n24(), top) == True{} : Bool}, +p1: Re.Place.at(Re.Nums{ps, ls, Nil{}}, Lk.Fn.turn(), turn), hf: De.CodeFits(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked))) -> Bt.BootEither.of(regs, Re.Nums{ps, ls, Nil{}}, top, U32.mul(2, U32.from_nat(top)), turn, U32.to_nat(Sv.Spirv.most(m)), Nil{}, Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), ts, grows, [bs]), Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), [bs], Nil{}, Sv.Spirv.most(m)):
  (+lim, (+elim, +hlen)) = hf
  Bt.start.boot.run(regs, top, Re.Nums{ps, ls, Nil{}}, turn, U32.to_nat(Sv.Spirv.most(m)), Nil{}, linked, ts, grows, [bs], Sv.Spirv.most(m), (p1, {==}),
    (%Equal.sym(List<&2, Nt.Wd>, regs, Rp.Start.regs(~Tune.layout()), eregs) : {Nv.Wds.length(_) == 8n : Nat}; {==}),
    (%Equal.sym(List<&2, Nt.Wd>, regs, Rp.Start.regs(~Tune.layout()), eregs) : Bt.AllOk(_, Re.Nums{ps, ls, Nil{}}); Bt.start.regs.ok(Re.Nums{ps, ls, Nil{}})),
    t24, De.most.lt65536(m), lim, (%Equal.sym(U32, lim, 1073725440, elim) : {Bt.u32.hi30(_) == Word.zero(2n) : Word(2n)}; {==}), hlen,
    +mb => hcd => Ss.boot.code.extract.go(Lk.Boot.out.of(regs, Lk.Frames.pages(U32.from_nat(top))), Lk.Fn.boot(), 0n, ps, ls, linked, mb, hl, hcd))

def new.at(+due: Bool, +fx: Nat, +fy: Nat, +c: Rp.Source, +ds: List<&2, Nat>, +w: T.Bytes(), +m: Word(64n), +grows: Sr.Grows(), +ts: List<&2, Sv.Spirv.Round>, +groups: Word(16n), +os: List<&2, Nat>, +oks: List<&2, Bool>, +ft: Rs.Fits(due, fx, fy, c), +i: Nat, +f: Nat, +bs: T.Bytes(), +long: Nat, +mo: Nat, +met: Rs.Met(due, fx, f, long, Ro.size(bs)), h: Ss.CompiledProg(c, ds, w)) ->
  Rs.Owes(due, fx, fy, long, mo, bs, Rs.Low(c, Nil{}, Rp.Start.regs(~Tune.layout()), Rt.Start.pages(~Tune.layout()), Sv.Spirv.most(m), oks), Sh.Spirv.drive(Gs.Slot(i), Sh.Spirv.Window.local{}, f, Sh.Spirv.Resident.new{w, Sv.Spirv.Driver{m, grows, True{}, ts, groups, os}}, bs)):
  (+regs, (+top, (+ps, (+ls, (+linked, (+eregs, (_, (+hl, (+turn, (+alloc, (+run, (+ba, (+br, (+ew, (+hf, (+t8, (+t24, (+p1, (+p2, (+p3, (+f1, (+f2, (+env, +bl))))))))))))))))))))))) = h
  %eregs : Rs.Owes(due, fx, fy, long, mo, bs, Rs.Low(c, Nil{}, _, Rt.Start.pages(~Tune.layout()), Sv.Spirv.most(m), oks), Sh.Spirv.drive(Gs.Slot(i), Sh.Spirv.Window.local{}, f, Sh.Spirv.Resident.new{w, Sv.Spirv.Driver{m, grows, True{}, ts, groups, os}}, bs))
  %Equal.sym(Sc.Slice(), Sh.Spirv.drive(Gs.Slot(i), Sh.Spirv.Window.local{}, f, Sh.Spirv.Resident.new{w, Sv.Spirv.Driver{m, grows, True{}, ts, groups, os}}, bs), Sc.Adv(i, f, Lw.Host(List.length(&2, U32, Ma.Machine.words()), Group(groups), Sv.Spirv.most(m)), Rs.Here(List.length(&2, U32, Ma.Machine.words()), Group(groups), Sv.Spirv.most(m), Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), os, ts, grows, bs)), opened(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), w, i, f, True{}, m, grows, ts, groups, os, bs, ew, hf)) : Rs.Owes(due, fx, fy, long, mo, bs, Rs.Low(c, Nil{}, regs, Rt.Start.pages(~Tune.layout()), Sv.Spirv.most(m), oks), _)
  boot.goes(c, ds, top, ps, ls, turn, alloc, run, ba, br, linked, regs, (%Equal.sym(List<&2, Nt.Wd>, regs, Rp.Start.regs(~Tune.layout()), eregs) : Li.Le(Nv.Wds.length(_), 8n); {==}), oks, due, fx, fy, i, f, m, grows, ts, groups, os,
    (De.most.lt65536(m), (t24, (K.le.trans(5n, 8n, top, {==}, t8), (p1, (p2, (p3, (f1, (f2, (De.machine.single.le(), De.groups.pos(groups)))))))))), ft, bs, long, mo, met, De.most.lt65536(m), env, bl,
    boot.of(c, top, ps, ls, turn, linked, regs, eregs, m, grows, ts, groups, os, bs, hl, t24, p1, hf))

# LEMMA
def new.step(+due: Bool, +fx: Nat, +fy: Nat, +x: Rs.Res(), +y: St.Cell, +live: H.Live, +mapped: Bool, fair: Ro.Live.is_fair(live, Nil{}), far: {mapped == False{} : Bool}, +f: Nat, +bs: T.Bytes(), +long: Nat, +mo: Nat, met: Ro.Due.is_met(Ro.Due{due, fx, long, mo}, f, Ro.size(bs)), h: New(due, fx, fy, x, y)) -> Owes(due, fx, fy, long, mo, bs, x, y, live, mapped, f):
  (+c, (+ds, (+w, (+m, (+grows, (+ts, (+groups, (+os, (+oks, (+ex, (+ey, (+hc, +ft)))))))))))) = h
  +i = Pg.Live.slot(live)
  %Equal.sym(Sc.Slice(), drive(live, mapped, f, x, bs), Sh.Spirv.drive(Gs.Slot(i), Sh.Spirv.Window.local{}, f, x, bs), free(live, mapped, f, x, bs, fair, far)) : Rs.Owes(due, fx, fy, long, mo, bs, y, _)
  %Equal.sym(Rs.Res(), x, Sh.Spirv.Resident.new{w, Sv.Spirv.Driver{m, grows, True{}, ts, groups, os}}, ex) : Rs.Owes(due, fx, fy, long, mo, bs, y, Sh.Spirv.drive(Gs.Slot(i), Sh.Spirv.Window.local{}, f, _, bs))
  %Equal.sym(St.Cell, y, Rs.Low(c, Nil{}, Rp.Start.regs(~Tune.layout()), Rt.Start.pages(~Tune.layout()), Sv.Spirv.most(m), oks), ey) : Rs.Owes(due, fx, fy, long, mo, bs, _, Sh.Spirv.drive(Gs.Slot(i), Sh.Spirv.Window.local{}, f, Sh.Spirv.Resident.new{w, Sv.Spirv.Driver{m, grows, True{}, ts, groups, os}}, bs))
  new.at(due, fx, fy, c, ds, w, m, grows, ts, groups, os, oks, ft, i, f, bs, long, mo, Rs.met.data(due, fx, f, long, mo, Ro.size(bs), met), hc)

# The role
# --------

def Rel(on: Bool, +due: Bool, +fx: Nat, +fy: Nat, +long: Nat, +x: Rs.Res(), +y: St.Cell) -> Data:
  match on:
    case True{}:
      Rs.Live(due, fx, fy, x, y)
    case False{}:
      New(due, fx, fy, x, y)

def live.of(+due: Bool, +fx: Nat, +fy: Nat, +x: Rs.Res(), +y: St.Cell, +live: H.Live, +mapped: Bool, fair: Ro.Live.is_fair(live, Nil{}), far: {mapped == False{} : Bool}, +f: Nat, +bs: T.Bytes(), +long: Nat, +mo: Nat, met: Ro.Due.is_met(Ro.Due{due, fx, long, mo}, f, Ro.size(bs)), h: Rs.Live(due, fx, fy, x, y)) -> Owes(due, fx, fy, long, mo, bs, x, y, live, mapped, f):
  (+e, (+fine, (+ft, +r))) = h
  live.step(e, fx, fy, due, fine, ft, x, y, live, mapped, fair, far, f, bs, long, mo, met, r)

# LEMMA
def steps(on: Bool, +due: Bool, +fx: Nat, +fy: Nat, +long: Nat, +x: Rs.Res(), +y: St.Cell, w: Rel(on, due, fx, fy, long, x, y), +live: H.Live, +mapped: Bool, fair: Ro.Live.is_fair(live, Nil{}), far: {mapped == False{} : Bool}, +f: Nat, +bs: T.Bytes(), +mo: Nat, met: Ro.Due.is_met(Ro.Due{due, fx, long, mo}, f, Ro.size(bs))) ->
  Owes(due, fx, fy, long, mo, bs, x, y, live, mapped, f):
  match on w:
    case True{} r:
      live.of(due, fx, fy, x, y, live, mapped, fair, far, f, bs, long, mo, met, r)
    case False{} r:
      new.step(due, fx, fy, x, y, live, mapped, fair, far, f, bs, long, mo, met, r)

def reads.of(e: Rs.Prog, +x: Rs.Res(), +y: St.Cell, +a: Nat, +n: Nat, +out: T.Bytes(), h: Rs.Rests(e, x, y), +g: {Pg.look(y, a, n) == Some{out} : Maybe<&2, T.Bytes()>}) -> {Sh.Spirv.read(x, a, n) == Some{out} : Maybe<&2, T.Bytes()>}:
  match e:
    case Rs.Prog{+c, +ds, +top, +ps, +ls, +turn, +alloc, +run, +ba, +br, +words, +g0, +most}:
      live.reads(c, ds, top, ps, ls, turn, alloc, run, ba, br, words, g0, most, x, y, a, n, out, h, g)

# LEMMA
def reads(+due: Bool, +fx: Nat, +fy: Nat, +long: Nat, +x: Rs.Res(), +y: St.Cell, w: Rel(True{}, due, fx, fy, long, x, y), +a: Nat, +n: Nat, +out: T.Bytes(), +g: {Pg.look(y, a, n) == Some{out} : Maybe<&2, T.Bytes()>}) -> {Sh.Spirv.read(x, a, n) == Some{out} : Maybe<&2, T.Bytes()>}:
  (+e, (_, (_, r))) = w
  reads.of(e, x, y, a, n, out, r, g)
