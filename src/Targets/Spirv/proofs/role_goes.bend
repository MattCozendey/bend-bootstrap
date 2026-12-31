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
import ../Link/proofs/session.bend as Ss
import ../Link/proofs/boot.bend as Bt
import ../Link/proofs/decode_prog.bend as De
import ../Shader/proofs/lane.bend as L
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
# A new machine
# -------------

def Words() -> Nat:
  List.length(&2, U32, Ma.Machine.words())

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
    Bool.pick(Sc.Slice(), ok, Sc.Adv(i, f, Lw.Host(Words(), Group(groups), Sv.Spirv.most(m)), Rs.Here(Words(), Group(groups), Sv.Spirv.most(m), Sv.Spirv.first(code), os, ts, grows, bs)), Sc.Ends(Oc.Outcome.refused{})) : Sc.Slice()}:
  opened.of(Ma.Machine.words(), code, w, i, f, ok, m, grows, ts, groups, os, bs,
    (%Equal.sym(T.Bytes(), w, Ls.Code.bytes(Ma.Machine.words(), code), ew) : {Maybe.bind(&2, List<&2, U32>, Sv.Spirv.Program, Sv.Spirv.words(_), ws => Sv.Spirv.program(ws)) == Some{Sv.Spirv.Program{[Sv.Spirv.Part{Ck.Tree(Words()), Ds.Code.of(Ck.Tree(Words()))}], code}} : Maybe<&2, Sv.Spirv.Program>}; De.program.machine(code, hlim)))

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
  h: Bt.BootOom.of(Nu.n48(), Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), ts, grows, [bs]), Nil{}, Sv.Spirv.most(m))) -> Ended(due, Sc.Adv(i, f, Lw.Host(Words(), Group(groups), Sv.Spirv.most(m)), Rs.Here(Words(), Group(groups), Sv.Spirv.most(m), Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), os, ts, grows, bs))):
  (+kb, (+hk, ((+d, (+vs, (+mb, (+b, (+r, (+ek, (+hq, +on))))))), +e))) = h
  seen.ends(due, i, f, Lw.Host(Words(), Group(groups), Sv.Spirv.most(m)), Rs.Here(Words(), Group(groups), Sv.Spirv.most(m), Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), os, ts, grows, bs),
    Rs.seen(due, i, f, Words(), Group(groups), Sv.Spirv.most(m), Lw.Bound(1n+d, Lw.Peak(Group(groups), ts)), Rs.Here(Words(), Group(groups), Sv.Spirv.most(m), Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), os, ts, grows, bs), Sc.Ends(Oc.Outcome.out_of_memory{}),
      time.less(due, Lw.Bound(1n+d, Lw.Peak(Group(groups), ts)), Lw.Bound(Nu.n48(), O.Page.never()), f, Ss.lw.bound.mono(O.Page.never(), {==}, 1n+d, Nu.n48(), Lw.Peak(Group(groups), ts), (%ek : L.Le(_, Nu.n48()); hk)), t),
      Sd.stops(i, Words(), Group(groups), Sv.Spirv.most(m), De.machine.single.le(), De.groups.pos(groups), d, Sv.Spirv.first(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked)), os, ts, grows, [bs], vs, mb, b, r, hq, on, Oc.Outcome.out_of_memory{},
        (%ek : {Md.Steps(_, Md.Start(Bt.EntryCode(U32.mul(2, U32.from_nat(top)), linked), ts, grows, [bs]), Sv.Spirv.most(m)) == Md.Cfg.end{Oc.Outcome.out_of_memory{}} : Md.Cfg}; e))))
