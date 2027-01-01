# The lane comes to a call in a dispatch: the state that its save leaves
# ======================================================================
#
# The parts of ./lanes_call_save.bend, ./lanes_call_goes.bend, ./lanes_call_kept.bend and ./lanes_call_open.bend in one. bs: the buffers at the start of the turn. zs, w, ds: the variables of the first lane, what it sees and the buffers, where it
# is at the call. us: behind its save. LEMMA opened: then the lane has one task, which is the call, and all other lanes rest.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/numop.bend as Nmo
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Link/proofs/block.bend as Lb
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/banks_text.bend as Bn
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_exact_word.bend as Xw
import ./lanes_sees.bend as Se
import ./lanes_lane.bend as L
import ./lanes_idle_past.bend as Af
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as Ac
import ./lanes_boots_halt.bend as Hl
import ./lanes_boots_mid.bend as Md
import ./lanes_boots_near.bend as Ne
import ./lanes_boots_mids.bend as Mi
import ./lanes_first_turn.bend as Ft
import ./lanes_saves_on.bend as So
import ./lanes_start_saved.bend as Sa
import ./lanes_next_call.bend as Nx
import ./lanes_still_loaded.bend as Ld
import ./lanes_solo_call.bend as Ca
import ./lanes_solo_state.bend as Ss2
import ./lanes_fives.bend as Fi
import ./lanes_solo_serve.bend as Sv
import ./lanes_rides.bend as Ri
import ./lanes_unasked.bend as Qu
import ./lanes_call_kept.bend as Kp
import ./lanes_call_goes.bend as Cg
import ./lanes_call_open.bend as Cp
import ./lanes_call_save.bend as Cs

def Vs() -> Data:
  List<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

# What the save leaves
# --------------------

# a link of the slice is that of the view
def back(+two: Nat, +v: Mm.Buffers, +us: Mm.Buffers, +i: Nat, +x: U32, +hi: Gc.Le(1n+i, 128n), +uw: S.View.of(us, 0n, two, v), h: S.Link.is(us, two, Gr.U(i), x)) -> S.Link.is(v, two, Gr.U(i), x):
  +j = Nat.add(Sl.Slice.links(two), i)
  Hl.link.to(two, us, v, i, x, Equal.sym(Maybe<&2, U32>, Me.Read(v, 0, Gr.U(j)), Me.Read(us, 0, Gr.U(j)), Ft.inside(v, us, Sl.Slice.size(two), j, K.le.lt(j, Sl.Slice.size(two), Sl.link.word(two, i, hi)), uw)), h)

def root(+two: Nat, +e: U32, +v: Mm.Buffers, +us: Mm.Buffers, +uw: S.View.of(us, 0n, two, v), h: B.Root.quiet(two, e, us)) -> Cg.Root(two, e, v):
  match h:
    case Tuple{Tuple{+h17, _}, Tuple{Tuple{Tuple{+h119, _}, Tuple{_, Tuple{+h47, _}}}, _}}:
      (back(two, v, us, 47n, e, {==}, uw, h47), (back(two, v, us, 17n, 0, {==}, uw, h17), back(two, v, us, 119n, 0, {==}, uw, h119)))

def cells(+two: Nat, +zs: Vs(), +w: Mm.Buffers, +us: Mm.Buffers, a: Nx.Sees(two, w, So.Out(two, zs, w)), b: S.View.of(us, 0n, two, So.Out(two, zs, w))) -> {Mm.Buffers.at(w, 1) == Mm.Buffers.at(us, 1) : Mb()}:
  match a b:
    case Tuple{Tuple{+a1, _}, _} Tuple{_, Tuple{_, Tuple{+b1, _}}}:
      Equal.trans(Mb(), Mm.Buffers.at(w, 1), Mm.Buffers.at(So.Out(two, zs, w), 1), Mm.Buffers.at(us, 1), a1, b1)

def counted(+two: Nat, +zs: Vs(), +w: Mm.Buffers, +us: Mm.Buffers, +sz: So.Sized(two, w), +uw: S.View.of(us, 0n, two, So.Out(two, zs, w)), +e: {Mm.Buffers.at(w, 1) == Mm.Buffers.at(us, 1) : Mb()}, h: N.Counted(w)) -> N.Counted(us):
  match h:
    case Tuple{+p, Tuple{+n, Tuple{+hp, Tuple{+hn, +le}}}}:
      (p, (n, (Cs.control(two, zs, w, us, 34n, p, Cg.low(two, zs, w, 34n, sz, {==}, {==}), {==}, uw, hp), ((%e : {W.Size.of(_) == Some{n} : Maybe<&2, U32>}; hn), le))))

def loaded(g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +bs: Mm.Buffers, +us: Mm.Buffers, +same: Lb.Same3(bs, us), +w64: Gc.Le(wd, N.Lanes.most()), +cn: N.Counted(us), h: B.Code.there(g, fx, bs)) -> N.Loaded(N.Turn{g, fx, s, r, e, wd}, us):
  match g h:
    case N.Prog{+ps, +n, +y, +top, +two, +ms} Tuple{+pr, Tuple{Tuple{+tb, _}, +ey}}:
      (w64, (Ld.program(fx, ps, n, y, top, two, ms, bs, us, same, pr), (cn, (Ld.table(n, bs, us, same, tb), ey))))

def places(+g: N.Prog, +m: Ca.Words(), +x: S.Space, +e0: Mm.Buffers, +ew: Mm.Buffers, +w: Mm.Buffers, +us: Mm.Buffers, +rd: Qu.Rides(N.Prog.two(g), e0, ew), +fv: B.Fives(N.Prog.two(g), ew, w), +e: {Mm.Buffers.at(w, 1) == Mm.Buffers.at(us, 1) : Mb()}, +h: Ca.Places(g, m, x, e0)) -> Ca.Places(g, m, x, us):
  Ss2.places(g, m, x, w, us, e, Sv.same.of(g, m, x, ew, w, Fi.at(N.Prog.two(g), ew, w, fv), Sv.same.of(g, m, x, e0, ew, Ri.at(N.Prog.two(g), e0, ew, rd), h)))

def room(g: N.Prog, +fx: Ss.Fix, +m: Ca.Words(), +x: S.Space, +v: Mm.Buffers, h: Ca.Space(g, fx, m, x, v)) -> N.Room.now(m, x, 0n):
  match g h:
    case N.Prog{_, _, _, _, _, _} Tuple{_, Tuple{Tuple{_, Tuple{+r, _}}, _}}:
      r

# The state
# ---------

def pow.one(k: Nat) -> Gc.Le(1n, Bn.Pow(k)):
  match k:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Nat, Nat.double(Bn.Pow(p)), Nat.add(Bn.Pow(p), Bn.Pow(p)), Nmo.twice(Bn.Pow(p))) : Gc.Le(1n, _)
      K.le.trans(1n, Bn.Pow(p), Nat.add(Bn.Pow(p), Bn.Pow(p)), pow.one(p), K.le.add(Bn.Pow(p), Bn.Pow(p)))

def State(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +b: Bool, +e: U32, +k: Nat, +w0: Nat, +c: Ss.Call, +us: Mm.Buffers) -> Data:
  Hp.Ex(Nat, j => Hp.Ex(Bool, la => L.Open.far(Some{N.Far.on{False{}, j, la}}, N.Turn{g, fx, s, Me.Bit(Bool.not(b)), e, Bn.Pow(k)}, 0n, w0, N.Alone(c, None{}), us)))

def state.of(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +b: Bool, +e: U32, +k: Nat, +w0: Nat, +c: Ss.Call, +m: Ca.Words(), +x: S.Space, +us: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +sp: Ca.Space(g, fx, m, x, us), +pl: Ca.Places(g, m, x, us),
  t: Hp.Ex(Nat, j => Hp.Ex(Bool, la => Cp.Task(Some{N.Far.on{False{}, j, la}}, g, e, c, m, x, us))), +qu: Ac.Quiet(63n, N.Prog.nums(g), N.Prog.two(g), e, us), +rq: B.Root.quiet(N.Prog.two(g), e, us), +he: Cp.Heard(g, b, e, Bn.Pow(k), w0, us), +cal: Cp.Calm(N.Prog.two(g), us), +w64: Gc.Le(w0, N.Lanes.most()),
  +ld: N.Loaded(N.Turn{g, fx, s, Me.Bit(Bool.not(b)), e, Bn.Pow(k)}, us)) -> State(g, fx, s, b, e, k, w0, c, us):
  match t:
    case Tuple{+j, Tuple{+la, +task}}:
      (j, (la, Cp.open(j, la, g, fx, s, b, e, Bn.Pow(k), w0, c, m, x, us, sm, sp, pl, task, qu, rq, he, cal, w64, pow.one(k), ld)))

# the mode stays, and so does the memory
def arrives(+g: N.Prog, +fx: Ss.Fix, +m: Ca.Words(), +x: S.Space, +w: Mm.Buffers, +us: Mm.Buffers, +md: U32, +e: {Mm.Buffers.at(w, 1) == Mm.Buffers.at(us, 1) : Mb()}, +a: S.Link.is(w, N.Prog.two(g), 49, md), +b: S.Link.is(us, N.Prog.two(g), 49, md), h: Ca.Space(g, fx, m, x, w)) -> Ca.Space(g, fx, m, x, us):
  Ca.space.to(g, fx, m, x, w, us, Se.cap.read(w, us, x, e), +o => +c => (%K.some.inj(U32, md, o, (%a : {_ == Some{o} : Maybe<&2, U32>}; c)) : S.Link.is(us, N.Prog.two(g), 49, _); b), h)

def exact(+two: Nat, +zs: Vs(), +w: Mm.Buffers, +us: Mm.Buffers, +sh: U32, +sz: So.Sized(two, w), +uw: S.View.of(us, 0n, two, So.Out(two, zs, w)), +e: {Mm.Buffers.at(w, 1) == Mm.Buffers.at(us, 1) : Mb()}, h: Gc.Alt({U32.is_eq(sh, 1) == False{} : Bool}, N.Pages.exact(w))) -> Gc.Alt({U32.is_eq(sh, 1) == False{} : Bool}, N.Pages.exact(us)):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{x}:
      Inr{Xw.exact(w, us, p => hp => Cs.control(two, zs, w, us, 34n, p, Cg.low(two, zs, w, 34n, sz, {==}, {==}), {==}, uw, hp), Equal.cong(Mb(), Maybe<&2, U32>, b => W.Size.of(b), Mm.Buffers.at(us, 1), Mm.Buffers.at(w, 1), Equal.sym(Mb(), Mm.Buffers.at(w, 1), Mm.Buffers.at(us, 1), e)), x)}

# LEMMA. e0: the buffers of the walk, ew: where the way ends
def opened(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +b: Bool, +e: U32, +k: Nat, +w0: Nat, +c: Ss.Call, +m: Ca.Words(), +x: S.Space, +hs: N.Halfs(), +y: S.Cpu, +e0: Mm.Buffers, +ew: Mm.Buffers, +bs: Mm.Buffers, +zs: Vs(), +w: Mm.Buffers, +us: Mm.Buffers, +md: U32, +sh: U32, +k1: U32, +d1: Mm.Buffer, +d2: Mm.Buffer, +d3: Mm.Buffer,
  +p64: Gc.Le(Bn.Pow(k), N.Lanes.most()), +f30: Ac.Fits(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +sz: So.Sized(N.Prog.two(g), w), +uw: S.View.of(us, 0n, N.Prog.two(g), So.Out(N.Prog.two(g), zs, w)), +sl: Af.Slices.kept(64n, 0n, N.Prog.two(g), bs, us), +th: Md.Three(us, d1, d2, d3),
  +ca: Hl.Carried(Kp.Links(), N.Prog.two(g), bs, us), +idle: Cg.Idle(zs), +cp: S.Vars.cpu(zs, y), +pz: S.Placed(y), +st: S.Control.is(w, 0, 0), +as: S.Link.is(w, N.Prog.two(g), G.At.asks(), 0), +hsh: S.Link.is(w, N.Prog.two(g), G.At.short(), sh), +nsh: {U32.is_eq(sh, 2) == False{} : Bool}, +xsh: Gc.Alt({U32.is_eq(sh, 1) == False{} : Bool}, N.Pages.exact(w)),
  +cm: B.Calm.mode(md), +hm: S.Link.is(w, N.Prog.two(g), 49, md), be: Mi.Before(g, b, e, w0, k, bs), +co: B.Code.there(g, fx, bs), +same: Lb.Same3(bs, us), +cn: N.Counted(w), +s1: {W.Size(w, 1) == Some{k1} : Maybe<&2, U32>}, +sp: Ca.Space(g, fx, m, x, e0), +pl: Ca.Places(g, m, x, e0), +wk: Ca.Walk.read(g, c, m, x, hs, y, e0), +rd: Qu.Rides(N.Prog.two(g), e0, ew), +fv: B.Fives(N.Prog.two(g), ew, w)) ->
  State(g, fx, s, b, e, k, w0, c, us):
  match be:
    case Tuple{+qu, Tuple{+fi, Tuple{Tuple{_, +w64}, Tuple{+bqs, Tuple{+bq, Tuple{+bk, +rq}}}}}}:
      +tw = N.Prog.two(g)
      +blank = {Cg.blank(N.Prog.two(g), zs, w, sz, idle) : Cg.Blank(N.Prog.two(g), So.Out(N.Prog.two(g), zs, w))}
      +e1 = {cells(N.Prog.two(g), zs, w, us, Sa.sees(N.Prog.two(g), zs, w, sz), uw) : {Mm.Buffers.at(w, 1) == Mm.Buffers.at(us, 1) : Mb()}}
      +hmu = {Cs.link(N.Prog.two(g), zs, w, us, 49n, md, sz, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), uw, hm) : S.Link.is(us, N.Prog.two(g), 49, md)}
      +rq2 = {Cs.quiet(N.Prog.two(g), e, zs, w, bs, us, md, ca, uw, hmu, cm, blank, rq) : B.Root.quiet(N.Prog.two(g), e, us)}
      +bd = {Kp.board(b, N.Prog.two(g), e, bs, us, So.Out(N.Prog.two(g), zs, w), uw, ca, bq) : N.Board.quiet(us, N.Prog.two(g), Me.Bit(b), e, 0n)}
      +spe = {Ss2.space(g, fx, m, x, e0, ew, f30, rd, sp) : Ca.Space(g, fx, m, x, ew)}
      +spw = {Fi.space(g, fx, m, x, ew, w, f30, fv, spe) : Ca.Space(g, fx, m, x, w)}
      +se = {Fi.size.of(ew, w, 1, Some{k1}, Fi.one(N.Prog.two(g), ew, w, fv), s1) : {W.Size(ew, 1) == Some{k1} : Maybe<&2, U32>}}
      +go = {Cg.goes(g, c, m, x, hs, y, zs, e0, ew, w, k1, se, st, cp, pz, room(g, fx, m, x, e0, sp), f30, rd, fv, sz, blank, Ss2.cap(g, fx, m, x, ew, spe), wk) : Cg.Goes(g, c, m, x, So.Out(N.Prog.two(g), zs, w))}
      state.of(g, fx, s, b, e, k, w0, c, m, x, us, sm, arrives(g, fx, m, x, w, us, md, e1, hm, hmu, spw), places(g, m, x, e0, ew, w, us, rd, fv, e1, pl),
        Cg.task(g, e, c, m, x, So.Out(N.Prog.two(g), zs, w), us, uw, root(N.Prog.two(g), e, So.Out(N.Prog.two(g), zs, w), us, uw, rq2), blank, go),
        Md.lanes(63n, N.Prog.nums(g), bs, us, d1, d2, d3, tw, e, {==}, sl, th, qu), rq2,
        (Kp.firsts(b, tw, bs, us, e, w0, ca, fi), (Md.boards(w0, bs, us, d1, d2, d3, tw, Me.Bit(b), e, w64, sl, th, bd, bqs), Kp.banks(tw, Me.Bit(Bool.not(b)), 0n, Bn.Pow(k), bs, us, d1, d2, d3, sl, th, ca, bk))),
        Cs.calm(tw, zs, w, us, sh, sz, uw, st, as, hsh, nsh, exact(tw, zs, w, us, sh, sz, uw, e1, xsh)), w64, loaded(g, fx, s, Me.Bit(Bool.not(b)), e, Bn.Pow(k), bs, us, same, p64, counted(tw, zs, w, us, sz, uw, e1, cn), co))
