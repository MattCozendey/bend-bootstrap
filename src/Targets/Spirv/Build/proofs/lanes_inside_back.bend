# A pass that is one turn does not go back from a collection
# ==========================================================
#
# Site.law of ./lanes_inside_case.bend for the place back, for the kinds whose pass is one turn of the machine and no marked jump. The return of a collection is marked (./lanes_inside_returns.bend), so this place is not there. LEMMA law.of, from one premise: what this turn touches and leaves

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_own_notes.bend as On
import ./lanes_own_rule.bend as Os
import ./lanes_block.bend as Bl
import ./lanes_kept_rule.bend as Kr
import ./lanes_track.bend as Tr
import ./lanes_inside_store.bend as Sr
import ./lanes_inside_more.bend as Mr
import ./lanes_inside_mute.bend as Mu
import ./lanes_inside_ahead.bend as Ah
import ./lanes_lane.bend as L
import ./lanes_known_on.bend as Ko
import ./lanes_rest.bend as Re
import ./lanes_inside_counts.bend as Ct
import ./lanes_behind_here.bend as Bh
import ./lanes_inside_goes.bend as Go
import ./lanes_meets.bend as Mt
import ./lanes_inside_law.bend as I
import ./lanes_inside_step.bend as Ist
import ./lanes_behind_ground.bend as Bg
import ./lanes_host_starts.bend as Hs
import ./lanes_inside_onward.bend as Onw
import ./lanes_inside_stood.bend as Sta
import ./lanes_inside_case.bend as Cas
import ./lanes_says.bend as Lss
import ./lanes_behind_start.bend as Bst
import ./lanes_next_means.bend as Nxm
import ./lanes_main.bend as Lms
import ./lanes_inside_stay.bend as Isy
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/writes.bend as W
import ./lanes_walk_more.bend as Wm
import ./lanes_behind_sees.bend as Be
import ./lanes_inside_ended.bend as En
import ./lanes_inside_turn.bend as Itn
import ./lanes_inside_quit.bend as Qu
import ./lanes_inside_headed.bend as Hx
import ./lanes_inside_blank.bend as Bk
import ../../../../Compiler/Runtime/impl.bend as Rt
import ./lanes_inside_seen.bend as Ise
import ./lanes_inside_returns.bend as Rt2
import ./lanes_sprung.bend as Spr
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Machine/proofs/run.bend as R
import ./lanes_next_turn.bend as Nx
import ../../../../Compiler/Native/proofs/checked.bend as Ck

def Told.more(+own: Maybe<&2, S.Own>, +es: Isy.Es(), at: Ah.At, +l: Nat, +two: Nat, +q: Ck.Rule, +s: S.Space, +vs: Isy.Vs(), +w: Mm.Buffers, +ws: Isy.Vs(), +u1: Mm.Buffers) -> Data:
  match at:
    case Ah.At{_, _, _, _, _, +ns, +ms}:
      Mr.More(l, two, q, On.Notes(ms, N.Task.count(own, es, ns), s), vs, w, ws, u1)

# PREMISE, a fact of this turn: what More.law of ./lanes_inside_stay.bend says first of the turns that stay in the call
def More.back.law(+q: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+cs: S.Cells -> @+xs: Ist.Ts() -> @+ys: Ist.Ts() -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: Isy.Es() -> @+vm: Isy.Vs() -> @+more: Isy.Vs() -> @+s: S.Space -> @+k: Nt.Wd -> @+at: Ah.At -> @+j: Nat -> @+z: S.Cpu -> @+w: Mm.Buffers -> @+t: Mm.Buffers -> @+last: Bool -> @+pg: Nat -> @+d: Mt.Pose -> @+p: Bl.Where -> @+n: Nat -> @+goes: Bool -> @+z1: S.Cpu -> @+u1: Mm.Buffers -> @+gs: N.Halfs() ->
    Go.Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, Ah.Now{j, z, w, t, last}) -> Nxm.Low(own, es, Bl.Call.below(c)) -> Go.Past.call(h, own, c, es, s, k, at, Ah.Now{j, z, w, t, last}, pg, d, p, n) -> Cas.Made(goes, last, Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), Ist.Prog(I.Tn(h)), z, w, z1, u1, gs) -> Cas.Site.is(Cas.Site.back{}, goes, Ist.Prog(I.Tn(h)), Go.Fx(h, pg), L.Here.l(h), d, S.Cells.with(Go.Cells.of(L.Here.l(h), s, at), Mt.Pose.mem(d)), z, w, z1, u1) ->
      @+vs: Isy.Vs() -> @+ws: Isy.Vs() -> Tr.From(Go.Two(h), vs, z) -> N.Turned(Go.Two(h), vs, w, ws, u1) -> S.Vars.cpu(ws, z1) -> Told.more(own, es, at, L.Here.l(h), Go.Two(h), Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), s, vs, w, ws, u1)

# The turn of the lane
# --------------------

# the value of Back reads no buffer
def same.of(+ws: Isy.Vs(), +us: Isy.Vs(), +u1: Mm.Buffers, +v3: Mm.Buffers, +y: U32, +al: Ise.Alike(ws, us), b: R.Is(N.Back(), ws, u1, y)) -> R.Is(N.Back(), us, v3, y):
  Ts.value(N.Back(), Tr.More(), ws, us, v3, y, {==}, al, b)

def none.of(+l: Nat, +ly: Rt.Layout, +ks: Os.Spots(), +ms: N.Halfs(), +cn: Nat, +s: S.Space, +two: Nat, +vs: Isy.Vs(), +vm: Isy.Vs(), +more: Isy.Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +ws: Isy.Vs(), +u1: Mm.Buffers, +n: U32, +bs: Mm.Buffers, +start: U32, +size: Nat, +wd: U32, +me: U32, +la: Qu.Lane(vm, more, v, bs, start, size, wd, me), +mu: Mu.Mute(L.Deed.of(n, Me.St{Gt.Lane.vars(vm, more), bs})), +y: U32, +b: R.Is(N.Back(), ws, u1, y), +e: {U32.is_ne(y, 0) == True{} : Bool}, h: En.Comes(l, ly, ks, ms, cn, s, two, vs, vm, more, w, t, v, ws, u1)) -> Empty:
  match h:
    case Tuple{+us, Tuple{+v3, Tuple{+t3, Tuple{+ts, Tuple{Tuple{+tu, +al}, Tuple{_, Tuple{+sm, _}}}}}}}:
      Rt2.none(n, vm, more, v, bs, start, size, wd, me, us, v3, y, la, mu, tu, same.of(ws, us, u1, v3, y, al, b), e)

def turned(+g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m1: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ms: N.Halfs(), +last: Bool, +z: S.Cpu, +vs: Isy.Vs(), +vm: Isy.Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +own: Maybe<&2, S.Own>, +es: Isy.Es(), +ns: List<&2, S.Noted>, +x0: S.Cpu, +u0: Mm.Buffers, +m0: Os.Words(), +hs: N.Halfs(), +j: Nat, +more: Isy.Vs(), +bs: Mm.Buffers, +start: U32, +size: Nat, +wd: U32, +me: U32, +ws: Isy.Vs(), +u1: Mm.Buffers, +z1: S.Cpu, +goes: Bool, +sd: Gc.And(Sr.Stand(Hs.Word.count(), g, x, l, cs, m1, ks, s, p), Ct.Near(s, p)),
  +sz: {W.Size(v, 0) == W.Size(w, 0) : Maybe<&2, U32>}, +mi: Itn.Mine(l, vm, more, v, Gr.U(l), bs, start, size, wd, me), +fm: Gt.Full(vm), +tm: Wm.Two.is(vm, Gr.U(N.Prog.two(g))), +fr: Tr.From(N.Prog.two(g), vs, z), +tu: N.Turned(N.Prog.two(g), vs, w, ws, u1), +says: Lss.Step.says(Tr.Act.turn{}, False{}, goes, last, Kr.Rule(Hs.Word.count(), x, p), N.Prog.two(g), z, w, z1, u1),
  +mr: Mr.More(l, N.Prog.two(g), Kr.Rule(Hs.Word.count(), x, p), On.Notes(ms, N.Task.count(own, es, ns), s), vs, w, ws, u1), +on: Ah.Goes.on(g, l, own, es, cs, s, Ah.At{x0, u0, m0, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}, vm, v), +y: U32, +b: R.Is(N.Back(), ws, u1, y), +e: {U32.is_ne(y, 0) == True{} : Bool}) -> Empty:
  (+st, +ne) = sd
  (+la, (+mu, +num)) = mi
  +two = N.Prog.two(g)
  +cn = N.Task.count(own, es, ns)
  +ru = Kr.Rule(Hs.Word.count(), x, p)
  +to = {Onw.open(g, l, own, es, cs, s, Ah.At{x0, u0, m0, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}, vm, v, on) : Onw.Told(g, l, cs, s, x0, u0, m0, ks, hs, ms, cn, j, z, w, t, last, vm, v)}
  +rn = {Onw.run.of(g, vs, w, ws, u1, tu) : Gt.Runs(Ma.Turn(), 0, 0, vs, w, ws, u1)}
  +sa = {Itn.says(goes, last, ru, two, z, w, z1, u1, vs, ws, fr, rn, says) : Itn.Says(two, last, ru, Be.Touched(vs, w))}
  +f = {Itn.facts(Hs.Word.count(), g, x, l, cs, m1, ks, s, p, ms, cn, last, z, vs, vm, w, t, v, x0, u0, m0, hs, j, ws, u1, sz, st, sa, mr, fr, fm, tm, to) : Hx.Facts(Hs.Word.count(), g, x, l, cs, m1, ks, s, p, ms, cn, last, z, vs, vm, w, t, v)}
  none.of(l, N.Prog.layout(g), ks, ms, cn, s, two, vs, vm, more, w, t, v, ws, u1, Gr.U(l), bs, start, size, wd, me, la, mu, y, b, e,
    Bk.ended(Hs.Word.count(), g, x, l, cs, m1, ks, s, p, ms, cn, last, z, vs, vm, w, t, v, Gr.U(l), more, bs, start, size, wd, me, ws, u1, rn, f, la, Itn.goes.of(L.Deed.of(Gr.U(l), Me.St{Gt.Lane.vars(vm, more), bs}), mu), num, mr))

def went(+h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: Ist.Ts(), +ys: Ist.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Isy.Es(), +vm: Isy.Vs(), +more: Isy.Vs(), +s: S.Space, +k: Nt.Wd, +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +pg: Nat, +d: Mt.Pose, +p: Bl.Where, +n: Nat, +goes: Bool, +z1: S.Cpu, +u1: Mm.Buffers, +gs: N.Halfs(), +x0: S.Cpu, +u0: Mm.Buffers, +m: Os.Words(), +ks: Os.Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ms: N.Halfs(), +vs: Isy.Vs(), +ws: Isy.Vs(), +la: Isy.Lane(h, x, vm, more), +sd: Gc.And(Sr.Stand(Hs.Word.count(), Ist.Prog(I.Tn(h)), Go.Fx(h, pg), L.Here.l(h), cs, Bh.Mem(L.Here.l(h), m), ks, s, p), Ct.Near(s, p)), +sr: Ah.Start.is(Ist.Prog(I.Tn(h)), L.Here.l(h), own, c, es, k, cs, s, Ah.At{x0, u0, m, ks, hs, ns, ms}), +on: Ah.Goes.on(Ist.Prog(I.Tn(h)), L.Here.l(h), own, es, cs, s, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}, vm, Bg.V0(h, x)),
  +fr: Tr.From(Go.Two(h), vs, z), +tu: N.Turned(Go.Two(h), vs, w, ws, u1), +cy: S.Vars.cpu(ws, z1), +says: Lss.Step.says(Tr.Act.turn{}, False{}, goes, last, Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), Go.Two(h), z, w, z1, u1), +y: U32, +b: R.Is(N.Back(), ws, u1, y), +e: {U32.is_ne(y, 0) == True{} : Bool},
  +mr: Mr.More(L.Here.l(h), Go.Two(h), Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), On.Notes(ms, N.Task.count(own, es, ns), s), vs, w, ws, u1)) -> Empty:
  (+mi, ((+fm, +tm), (+z0, +sv))) = la
  +g = Ist.Prog(I.Tn(h))
  +l = L.Here.l(h)
  +v = {Bg.V0(h, x) : Mm.Buffers}
  turned(g, Go.Fx(h, pg), l, cs, Bh.Mem(l, m), ks, s, p, ms, last, z, vs, vm, w, t, v, own, es, ns, x0, u0, m, hs, j, more, C.St.bs(x), Ko.Start(l, Go.Two(h)), Ko.Size(Go.Two(h)), Gr.U(Lms.Turn.w(I.Tn(h))), Gr.U(l), ws, u1, z1, goes, sd,
    Isy.start.size(g, l, cs, s, x0, u0, m, ks, hs, ms, N.Task.count(own, es, ns), j, z, w, t, last, vm, v, c, k, sv, Onw.open(g, l, own, es, cs, s, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}, vm, v, on), Bst.called(g, l, own, c, es, k, cs, s, x0, u0, m, ks, hs, ns, ms, sr)),
    mi, fm, tm, fr, tu, says, mr, on, y, b, e)

# The two turns of the walk
# -------------------------

def more.of(+own: Maybe<&2, S.Own>, +es: Isy.Es(), +x0: S.Cpu, +u0: Mm.Buffers, +m: Os.Words(), +ks: Os.Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ms: N.Halfs(), +l: Nat, +two: Nat, +q: Ck.Rule, +s: S.Space, +vs: Isy.Vs(), +w: Mm.Buffers, +ws: Isy.Vs(), +u1: Mm.Buffers, h: Told.more(own, es, Ah.At{x0, u0, m, ks, hs, ns, ms}, l, two, q, s, vs, w, ws, u1)) -> Mr.More(l, two, q, On.Notes(ms, N.Task.count(own, es, ns), s), vs, w, ws, u1):
  h

def Site.backs(+goes: Bool, +g: N.Prog, +z: S.Cpu, +w: Mm.Buffers, h: Gc.Alt(Tr.Backs(True{}, N.Prog.two(g), z, w), Mt.Return.at(Nx.T(), g, z, w))) -> Tr.Backs(True{}, N.Prog.two(g), z, w):
  match h:
    case Inl{b}:
      b
    case Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, b}}}}}}:
      b

# any turn of the machine from there goes back, if one does
def at.is(b: Bool, +two: Nat, +z: S.Cpu, +w: Mm.Buffers, +vs: Isy.Vs(), +ws: Isy.Vs(), +u1: Mm.Buffers, +fr: Tr.From(two, vs, z), +tu: N.Turned(two, vs, w, ws, u1), +bk: Tr.Backs(True{}, two, z, w), +y: U32, +a: R.Is(N.Back(), ws, u1, y), +e: {U32.is_ne(y, 0) == b : Bool}, f: @+y: U32 -> @+b: R.Is(N.Back(), ws, u1, y) -> @+e: {U32.is_ne(y, 0) == True{} : Bool} -> Empty) -> Empty:
  match b:
    case True{}:
      f(y)(a)(e)
    case False{}:
      Tr.backs.not(Empty, two, z, w, bk, (vs, (ws, (u1, (y, (fr, (tu, (a, e))))))))

def at.value(+two: Nat, +z: S.Cpu, +w: Mm.Buffers, +vs: Isy.Vs(), +ws: Isy.Vs(), +u1: Mm.Buffers, +fr: Tr.From(two, vs, z), +tu: N.Turned(two, vs, w, ws, u1), +bk: Tr.Backs(True{}, two, z, w), f: @+y: U32 -> @+b: R.Is(N.Back(), ws, u1, y) -> @+e: {U32.is_ne(y, 0) == True{} : Bool} -> Empty, h: Sigma<&2, &2, U32, y => R.Is(N.Back(), ws, u1, y)>) -> Empty:
  (+y, +a) = h
  at.is(U32.is_ne(y, 0), two, z, w, vs, ws, u1, fr, tu, bk, y, a, {==}, f)

def at.back(+two: Nat, +z: S.Cpu, +w: Mm.Buffers, +vs: Isy.Vs(), +ws: Isy.Vs(), +u1: Mm.Buffers, +fr: Tr.From(two, vs, z), +tu: N.Turned(two, vs, w, ws, u1), +bk: Tr.Backs(True{}, two, z, w), f: @+y: U32 -> @+b: R.Is(N.Back(), ws, u1, y) -> @+e: {U32.is_ne(y, 0) == True{} : Bool} -> Empty) -> Empty:
  at.value(two, z, w, vs, ws, u1, fr, tu, bk, f, Spr.back.value(ws, u1, Spr.back.full(two, z, vs, w, ws, u1, fr, tu)))

def turn(+q: L.Deed, +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: Ist.Ts(), +ys: Ist.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Isy.Es(), +vm: Isy.Vs(), +more: Isy.Vs(), +s: S.Space, +k: Nt.Wd, +at: Ah.At, +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +pg: Nat, +d: Mt.Pose, +p: Bl.Where, +n: Nat, +goes: Bool, +z1: S.Cpu, +u1: Mm.Buffers, +gs: N.Halfs(), +mu: Mu.Mute(q), rule: More.back.law(q), +to: Go.Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, Ah.Now{j, z, w, t, last}), +lo: Nxm.Low(own, es, Bl.Call.below(c)), +pc: Go.Past.call(h, own, c, es, s, k, at, Ah.Now{j, z, w, t, last}, pg, d, p, n), +mk: Cas.Made(goes, last, Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), Ist.Prog(I.Tn(h)), z, w, z1, u1, gs), +si: Cas.Site.is(Cas.Site.back{}, goes, Ist.Prog(I.Tn(h)), Go.Fx(h, pg), L.Here.l(h), d, S.Cells.with(Go.Cells.of(L.Here.l(h), s, at), Mt.Pose.mem(d)), z, w, z1, u1)) -> Empty:
  match h at to pc mk si:
    case L.Here{N.Turn{+g0, +fq0, +sp0, +r0, +e0, +wd0}, +d0, +l0, +w0, +most0, +b0, +j0, +bs0} Ah.At{+x0, +u0, +m, +ks, +hs, +ns, +ms} Tuple{+kn, Tuple{Tuple{+sr, +ci}, Tuple{+on, +wo}}} +pc Tuple{Tuple{+vs, Tuple{+ws, Tuple{+fr, Tuple{+tu, Tuple{+cy, +eg}}}}}, +says} +si:
      +h = {L.Here{N.Turn{g0, fq0, sp0, r0, e0, wd0}, d0, l0, w0, most0, b0, j0, bs0} : L.Here}
      +at = {Ah.At{x0, u0, m, ks, hs, ns, ms} : Ah.At}
      +to = {(kn, ((sr, ci), (on, wo))) : Go.Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, Ah.Now{j, z, w, t, last})}
      +mk = {((vs, (ws, (fr, (tu, (cy, eg))))), says) : Cas.Made(goes, last, Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), Ist.Prog(I.Tn(h)), z, w, z1, u1, gs)}
      +kw = {Isy.stay.known(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, j, z, w, t, last, pg, d, p, n, goes, z1, u1, gs, mu, to) : Gc.And(Isy.Lane(h, x, vm, more), Gc.And(Gc.Le(1n+L.Here.l(h), 64n), Re.Room(Go.Two(h))))}
      +kx = {K.p2.snd(Isy.Lane(h, x, vm, more), Gc.And(Gc.Le(1n+L.Here.l(h), 64n), Re.Room(Go.Two(h))), kw) : Gc.And(Gc.Le(1n+L.Here.l(h), 64n), Re.Room(Go.Two(h)))}
      at.back(Go.Two(h), z, w, vs, ws, u1, fr, tu, Site.backs(goes, Ist.Prog(I.Tn(h)), z, w, si), +y => +b => +e => went(h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, j, z, w, t, last, pg, d, p, n, goes, z1, u1, gs, x0, u0, m, ks, hs, ns, ms, vs, ws, K.p2.fst(Isy.Lane(h, x, vm, more), Gc.And(Gc.Le(1n+L.Here.l(h), 64n), Re.Room(Go.Two(h))), kw),
        Sta.stood(h, own, c, es, cs, s, k, at, Ah.Now{j, z, w, t, last}, pg, d, p, n, Isy.space.of(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, kn), K.p2.fst(Gc.Le(1n+L.Here.l(h), 64n), Re.Room(Go.Two(h)), kx), K.p2.snd(Gc.Le(1n+L.Here.l(h), 64n), Re.Room(Go.Two(h)), kx), pc),
        sr, on, fr, tu, cy, says, y, b, e, more.of(own, es, x0, u0, m, ks, hs, ns, ms, L.Here.l(h), Go.Two(h), Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), s, vs, w, ws, u1, rule(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(vm)(more)(s)(k)(at)(j)(z)(w)(t)(last)(pg)(d)(p)(n)(goes)(z1)(u1)(gs)(to)(lo)(pc)(mk)(si)(vs)(ws)(fr)(tu)(cy))))

# LEMMA. Site.law of ./lanes_inside_case.bend for the return: there is none
def law.of(+q: L.Deed, +mu: Mu.Mute(q), rule: More.back.law(q)) -> Cas.Site.law(Cas.Site.back{}, q):
  +h => +x => +u => +a => +i => +cs => +xs => +ys => +own => +c => +es => +vm => +more => +s => +k => +at => +j => +z => +w => +t => +last => +pg => +d => +p => +n => +goes => +z1 => +u1 => +gs => right => me => +to => +lo => +pc => +mk => +si =>
    Empty.absurd(Go.Ends(h, x, u, a, cs, own, es, vm, more, s, at, Ah.Now{j, z, w, t, last}), turn(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, j, z, w, t, last, pg, d, p, n, goes, z1, u1, gs, mu, rule, to, lo, pc, mk, si))
