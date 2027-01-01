import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_after_at.bend as At
import ./lanes_bridge.bend as Br
import ./lanes_enter_runs.bend as Er
import ./lanes_idle_after.bend as Af
import ./lanes_idle_home.bend as Ho
import ./lanes_idle_kept.bend as Ik
import ./lanes_idle_mid.bend as Mi
import ./lanes_idle_save.bend as Iv
import ./lanes_idle_state.bend as Is
import ./lanes_idle_stop.bend as St1
import ./lanes_idle_vars.bend as Ia
import ./lanes_idle_way.bend as Wy
import ./lanes_inside_law.bend as I
import ./lanes_kept_back.bend as Kb
import ./lanes_lane.bend as La
import ./lanes_lane_sets.bend as Ls
import ./lanes_lane_vars.bend as Lv
import ./lanes_left_decided.bend as De
import ./lanes_left_facts.bend as Fa
import ./lanes_left_given.bend as Gv
import ./lanes_left_pass.bend as Lp
import ./lanes_left_read_law.bend as Lr
import ./lanes_left_reads.bend as Ld
import ./lanes_left_shared.bend as Sh
import ./lanes_links.bend as Ln
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_quits_saves.bend as Qs
import ./lanes_rest.bend as Re
import ./lanes_rests_known.bend as Rk
import ./lanes_state.bend as S
import ./lanes_stay_ways.bend as Wz
import ./lanes_steps.bend as T
import ../../Machine/proofs/search.bend as Se
import ./lanes_waits_now.bend as Wn
import ./lanes_waits_on.bend as Wx
import ./lanes_waits_open.bend as O
import ./lanes_waits_save.bend as Ws
import ./lanes_waits_vars.bend as Wv
import ./lanes_went.bend as We

# LAW Way.at of ./lanes_stay_ways.bend, for a lane with nothing to do
# ===================================================================
#
# The lane decides that nobody gave it work. Its turns end, and it saves its words: the state after that is ./lanes_idle_after.bend. LEMMA idle is the law.

def Xs() -> Data:
  List<&2, U32>

def hears(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +b0: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, h: La.Boarded(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, b0), Me.St{vs, bs})) -> Is.Seen(k, N.Prog.two(g), Bool.not(c), e, wd, w0, vs, bs):
  match h:
    case Inl{+x}:
      Inl{x}
    case Inr{Tuple{+xs, Tuple{+sh, Tuple{+ln, Tuple{+br, _}}}}}:
      Inr{(xs, ((%Sh.is.one(c) : Bt.Shown(xs, 0n, bs, N.Prog.two(g), _, e); sh), (ln, br)))}

def placed(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rp: U32, +rv: U32, +fc: U32, +vs: Xs(), +zs: Xs(), h: L.Has.all(Wv.Fin(1n+k, two, tn, b, p, m, jo, se, rp, rv, fc, vs), zs)) -> Wn.Where(k, two, tn, b, p, vs, zs):
  match h:
    case Tuple{+a1, Tuple{+a2, Tuple{+a3, Tuple{+a4, Tuple{+a5, Tuple{+a6, Tuple{+b1, Tuple{+b2, Tuple{+b3, Tuple{+b4, Tuple{+b5, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+va, _}}}}}}}}}}}}}}}}}}}}}}}}:
      ((a1, (a2, (a3, (a4, (a5, (a6, Unit{})))))), ((b1, (b2, (b3, (b4, (b5, Unit{}))))), va))

def zeros(+x: Me.St, h: La.Zeros([G.Fail(), G.Goes(), G.Again(), G.Taken(), G.Wish(), G.Flat(), G.Late.var()], x)) -> L.Has.all(Ls.Zeros(), C.St.vs(x)):
  match h:
    case Tuple{+a, Tuple{_, Tuple{_, Tuple{_, Tuple{+b, Tuple{+d, Tuple{+e, _}}}}}}}:
      (a, (b, (d, (e, Unit{}))))

def counts(+vs: Xs(), +x: U32, +h: Bt.Vars.has(vs, G.Vars(), x)) -> Bt.Vars.has(vs, G.Vars(), T.D(vs, G.Vars())):
  T.held.of(Me.At(U32, vs, G.Vars(), 0), (%Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Vars(), 0), Some{x}, h) : S.Yes(Maybe.is_some(&2, U32, _)); {==}))

# What the lane knows
# -------------------

def asked(+k: Nat, X: Data, h: N.Said.first(1n+k, X)) -> X:
  match h:
    case Inl{z}:
      K.zero.succ(X, k, Equal.sym(Nat, 1n+k, 0n, z))
    case Inr{x}:
      x

def base(+d: M.Disp, +k: Nat, +two: Nat, +tn: U32, +b: Bool, +e: U32, +wd: Nat, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +us: Mm.Buffers, +en: Le.Enough(vs), +sl: Se.Small(1n+k), +sm: Sw.Small(two), +hl: Gc.Le(2n+k, 64n), +vw: S.View.of(bs, 1n+k, two, v), +wh: L.Has.all(Lv.Where(1n+k, two, tn), vs), +bk: Bt.Vars.has(vs, G.Bank(), Me.Bit(b)), +ep: S.Link.is(v, two, G.At.epoch(), e), +sy: Wy.Says(Gr.U(1n+k), Me.St{vs, bs}), +ft: M.Fits(d, two, wd, bs),
    +run: {La.Does(La.Kept.code(), Gr.U(1n+k), Me.St{vs, bs}) == Some{Me.St{ws, us}} : Maybe<&2, Me.St>}) -> Is.Base(k, two, tn, b, e, vs, bs, v, ws, us):
  (((en, sl), (sm, Er.fits(d, two, wd, bs, ft))), ((Er.saves(k, two, tn, vs, bs, v, ws, us, sm, vw, Le.room(vs, en), run, wh), hl), ((wh, bk), (Sw.link.slot(bs, 1n+k, two, v, 47n, e, Ln.fits(two, sm), vw, ep), sy))))

def home(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +b0: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +us: Mm.Buffers, +hw: Gc.Le(2n+k, wd), +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +vw: S.View.of(bs, 1n+k, N.Prog.two(g), v), +sa: Kb.Saves(1n+k, N.Prog.two(g), Gr.U(1n+k), vs, bs, v, ws, us), +ft: M.Fits(d, N.Prog.two(g), wd, bs),
    +ec: La.Echoed(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, b0), Me.St{vs, bs}), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +h0: Gc.Le(w0, 64n), +ld: N.Loaded(O.T(g, q, s, c, e, wd), us), +nr: We.Near(most, j), +si: La.Since(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, b0), us), qa: Gc.And(N.Question.now(us, N.Prog.two(g)), N.Asks.fit(N.Stuck(g, s), N.Prog.two(g), a, us))) -> O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, b0, vs, us, us):
  match qa:
    case Tuple{+qs, +ak}:
      +two = N.Prog.two(g)
      ((hw, h0), (Ho.fits(d, wd, g, k, St1.None.cells(), vs, bs, v, ws, us, hl, ro, sa, ft), (Iv.self(us), (Ho.echoed(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, b0), k, two, vs, bs, v, ws, us, sm, vw, sa, ec), (Ho.link(two, k, vs, bs, v, ws, us, 47n, e, sm, vw, sa, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), ep), (nr, (si, (ld, (qs, ak)))))))))

# The end
# -------

def knows(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +b0: Mm.Buffers, +tn: U32, +p: U32, +vs: Xs(), +zs: Xs(), +bs: Mm.Buffers, +sl: Se.Small(1n+k), +r: L.Room(zs), +sm: Sw.Small(N.Prog.two(g)), +c2: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>}, +c4: {Me.Read(bs, 3, 4) == Some{Gr.U(N.Prog.two(g))} : Maybe<&2, U32>}, +hp: S.Link.is(bs, N.Prog.two(g), U32.add(G.At.pieces(), Me.Bit(Bool.not(c))), p),
    +hv: Bt.Vars.has(vs, G.Vars(), Gr.U(wd)), +hn: {List.length(&2, U32, vs) == List.length(&2, U32, M.Vars(d)) : Nat}, +ln: {List.length(&2, U32, zs) == List.length(&2, U32, vs) : Nat}, w: Wn.Where(k, N.Prog.two(g), tn, Bool.not(c), p, vs, zs)) -> Gc.And(La.Known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, b0), Me.St{zs, bs}), La.Stays(La.Lo.code(1n+k), Gr.U(1n+k), Me.St{zs, bs})):
  match w:
    case Tuple{+wa, Tuple{+wb, +wv}}:
      Rk.known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, b0), k, tn, Bool.not(c), p, zs, bs, {==}, sl, r, Ln.fine(N.Prog.two(g), sm), c2, c4, hp, wa, wb, Wn.bank(c, zs, Wn.banked(k, Bool.not(c), p, zs, wb)), Ws.left(vs, zs, G.Vars(), Gr.U(wd), hv, wv), Equal.trans(Nat, List.length(&2, U32, zs), List.length(&2, U32, vs), List.length(&2, U32, M.Vars(d)), ln, hn))

def calm(+k: Nat, +two: Nat, +b: Bool, +e: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, h: Mi.Rest(k, two, b, e, vs, bs, v)) -> S.Control.is(v, 0, 0):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, x}}}:
      x

def bare(+k: Nat, +two: Nat, +b: Bool, +e: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, h: Mi.Rest(k, two, b, e, vs, bs, v)) -> Is.Bare(vs):
  match h:
    case Tuple{x, _}:
      x

def me.says(+vs: Xs(), +bs: Mm.Buffers, h: Wy.Says(Gr.U(0n), Me.St{vs, bs})) -> {La.Is(G.V(G.Me()), Gr.U(0n), Me.St{vs, bs}) == True{} : Bool}:
  (a, _) = h
  a

def saved(+wc: Wz.Cells(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +b0: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +us: Mm.Buffers, +tn: U32, +ro: Re.Room(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +sl: Se.Small(1n+k), +en: Le.Enough(vs), +c2: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>}, +c4: {Me.Read(bs, 3, 4) == Some{Gr.U(N.Prog.two(g))} : Maybe<&2, U32>},
    +hv: Bt.Vars.has(vs, G.Vars(), Gr.U(wd)), +hn: {List.length(&2, U32, vs) == List.length(&2, U32, M.Vars(d)) : Nat}, +ru: Bt.Vars.has(vs, Ma.Run(), 1), +sa: Kb.Saves(1n+k, N.Prog.two(g), Gr.U(1n+k), vs, bs, v, ws, us), me: N.Means(O.T(g, q, s, c, e, wd), a), +ho: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, b0, vs, us, us), +hs: Mi.Has(wc, a, k), +mc: Wz.Mid.cells(wc, Some{j}, O.T(g, q, s, c, e, wd), 1n+k, w0, a, us), +fu: M.Fits(d, N.Prog.two(g), wd, us),
    h: Ik.Kept(g, k, tn, Bool.not(c), Af.Cl(wc), vs, bs, us)) -> Wz.Decided(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, b0), Me.St{vs, bs}, Me.St{ws, us}, wc):
  match h:
    case Tuple{+p, Tuple{+rv, Tuple{+zs, Tuple{Tuple{+hp, +go}, Tuple{Tuple{+r0, +ln}, Tuple{+fn, Tuple{+y, Tuple{+run, Tuple{+mv, +kp}}}}}}}}}:
      +two = N.Prog.two(g)
      +pl = {placed(k, two, tn, Bool.not(c), p, Ia.Ents(vs), T.D(vs, G.Join()), T.D(vs, G.Spec()), 0, rv, 0, vs, zs, fn) : Wn.Where(k, two, tn, Bool.not(c), p, vs, zs)}
      At.stopped(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, b0), Me.St{vs, bs}, Me.St{ws, us}, wc, Me.St{zs, bs}, ((1, (ru, {==})), go), r0,
        (knows(g, q, s, c, e, wd, d, k, w0, most, a, j, b0, tn, p, vs, zs, bs, sl, Lp.many(vs, zs, en, ln), sm, c2, c4, hp, hv, hn, ln, pl), (y, (run,
          Af.after(wc, g, q, s, c, e, wd, d, k, w0, most, a, j, b0, vs, us, C.St.bs(y), ro, sm, Wx.whole.of(d, two, wd, us, fu), (Iv.Us(two, vs, v), K.p2.fst(S.View.of(us, 1n+k, two, Iv.Us(two, vs, v)), Sc.Kept(Ln.Start(1n+k, two), Sl.Slice.size(two), bs, us, 0), Kb.end(1n+k, two, Gr.U(1n+k), vs, bs, v, ws, us, 0, sa))), mv, kp, me, ho, hs, mc)))))

# all that is read of the host, and what the lane sees
def told(+wc: Wz.Cells(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +b0: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +ws: Xs(), +us: Mm.Buffers, +hw: Gc.Le(2n+k, wd), me: N.Means(O.T(g, q, s, c, e, wd), a), +sy: Wy.Says(Gr.U(1n+k), Me.St{vs, bs}), +st: Bt.Vars.has(vs, G.Stage(), 9), +ru: Bt.Vars.has(vs, Ma.Run(), 1), +fr: La.Fresh(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, b0), Me.St{vs, bs}), +kn: La.Known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, b0), Me.St{vs, bs}),
    +bd: La.Boarded(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, b0), Me.St{vs, bs}), +ec: La.Echoed(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, b0), Me.St{vs, bs}), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +ft: M.Fits(d, N.Prog.two(g), wd, bs), +run: {La.Does(La.Kept.code(), Gr.U(1n+k), Me.St{vs, bs}) == Some{Me.St{ws, us}} : Maybe<&2, Me.St>},
    +mc: Wz.Mid.cells(wc, Some{j}, O.T(g, q, s, c, e, wd), 1n+k, w0, a, us), +qa: N.Said.first(1n+k, Gc.And(N.Question.now(us, N.Prog.two(g)), N.Asks.fit(N.Stuck(g, s), N.Prog.two(g), a, us))), +h0: Gc.Le(w0, 64n), +ld: N.Loaded(O.T(g, q, s, c, e, wd), us), +nr: We.Near(most, j), +si: La.Since(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, b0), us),
    +gv: Gv.Given(N.Prog.two(g), wd, bs), gw: Gv.Given(N.Prog.two(g), wd, bs), k2: La.Known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, b0), Me.St{vs, bs}), e2: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), f2: La.Fresh(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, b0), Me.St{vs, bs})) -> Wz.Decided(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, b0), Me.St{vs, bs}, Me.St{ws, us}, wc):
  match gw k2 e2 f2:
    case Tuple{+sm, Tuple{+w64, Tuple{+c4, Tuple{Tuple{+tn, +c2}, _}}}} Tuple{+hf, Tuple{+wo, Tuple{+bk, Tuple{+hv, +hn}}}} Tuple{+v, Tuple{+vw, +ev}} Tuple{+rs, Tuple{_, +ze}}:
      +two = N.Prog.two(g)
      +h = {O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, b0) : La.Here}
      +hl = {K.le.trans(2n+k, wd, 64n, hw, w64) : Gc.Le(2n+k, 64n)}
      +en = {(%Equal.sym(Nat, List.length(&2, U32, vs), 88n, Lv.Known.len(h, Me.St{vs, bs}, kn)) : {Nat.is_le(U32.to_nat(G.Vars()), _) == True{} : Bool}; {==}) : Le.Enough(vs)}
      +sl = {K.le.trans(1n+k, 2n+k, 448n, K.le.right(1n, 1n+k), K.le.trans(2n+k, 64n, 448n, hl, {==})) : Se.Small(1n+k)}
      +wh = {Lv.placed(1n+k, vs, bs, two, tn, sl, Le.room(vs, en), c2, c4, hf) : L.Has.all(Lv.Where(1n+k, two, tn), vs)}
      +bb = {De.bank(c, vs, bk) : Bt.Vars.has(vs, G.Bank(), Me.Bit(Bool.not(c)))}
      +ro = {Qs.room(d, two, wd, bs, ft) : Re.Room(two)}
      +ba = {base(d, k, two, tn, Bool.not(c), e, wd, vs, bs, v, ws, us, en, sl, sm, hl, vw, wh, bb, ev, sy, ft, run) : Is.Base(k, two, tn, Bool.not(c), e, vs, bs, v, ws, us)}
      +sa = {Er.saves(k, two, tn, vs, bs, v, ws, us, sm, vw, Le.room(vs, en), run, wh) : Kb.Saves(1n+k, two, Gr.U(1n+k), vs, bs, v, ws, us)}
      +mi = {Mi.mid(wc, j, g, q, s, c, e, wd, k, w0, tn, a, vs, bs, v, ws, us, hw, h0, ba, hears(g, q, s, c, e, wd, d, k, w0, most, a, j, b0, vs, bs, bd), mc) : Gc.And(Mi.Has(wc, a, k), Mi.Rest(k, two, Bool.not(c), e, vs, bs, v))}
      +re = {K.p2.snd(Mi.Has(wc, a, k), Mi.Rest(k, two, Bool.not(c), e, vs, bs, v), mi) : Mi.Rest(k, two, Bool.not(c), e, vs, bs, v)}
      +ra = {Ia.ran(k, two, tn, Bool.not(c), e, wd, vs, bs, v, ws, us, gv, st, ru, counts(vs, Gr.U(wd), hv), zeros(Me.St{vs, bs}, ze), wo, Ld.not.first(k, sl), Ia.pieces(two, wd, bs, Bool.not(c), gv), Gv.free(two, wd, bs, Bool.not(c), gv), (sm, vw), Fa.word(two, 1n+k, bs, v, sm, vw), ba, re) : Ia.Ran(k, two, tn, Bool.not(c), vs, bs)}
      saved(wc, g, q, s, c, e, wd, d, k, w0, most, a, j, b0, vs, bs, v, ws, us, tn, ro, sm, sl, en, c2, c4, hv, hn, ru, sa, me,
        home(g, q, s, c, e, wd, d, k, w0, most, a, j, b0, vs, bs, v, ws, us, hw, hl, ro, sm, vw, sa, ft, ec, ep, h0, ld, nr, si, asked(k, Gc.And(N.Question.now(us, two), N.Asks.fit(N.Stuck(g, s), two, a, us)), qa)), K.p2.fst(Mi.Has(wc, a, k), Mi.Rest(k, two, Bool.not(c), e, vs, bs, v), mi), mc, Ho.fits(d, wd, g, k, St1.None.cells(), vs, bs, v, ws, us, hl, ro, sa, ft),
        Ik.kept(g, k, tn, Bool.not(c), e, Af.Cl(wc), vs, bs, v, ws, us, ro, calm(k, two, Bool.not(c), e, vs, bs, v, re), bare(k, two, Bool.not(c), e, vs, bs, v, re), c4, rs, (sm, vw), ba, ra))

# The law
# -------

def H(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +b0: Mm.Buffers) -> La.Here:
  La.Here{N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a, j, b0}

# what the law says for one lane, when its bank is r
def Goal(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +b0: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +ws: Xs(), +us: Mm.Buffers, +wc: Wz.Cells(), +r: U32) -> Type:
  {La.Way.of(H(g, q, s, r, e, wd, d, l, w0, most, a, j, b0), Me.St{vs, bs}) == La.Way.idle{} : La.Way} -> N.Means(N.Turn{g, q, s, r, e, wd}, a) -> Wz.Decides(wc, H(g, q, s, r, e, wd, d, l, w0, most, a, j, b0), Me.St{vs, bs}, Me.St{ws, us}) -> Wz.Decided(H(g, q, s, r, e, wd, d, l, w0, most, a, j, b0), Me.St{vs, bs}, Me.St{ws, us}, wc)

def lane(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, l: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +b0: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +ws: Xs(), +us: Mm.Buffers, +wc: Wz.Cells(), +le: Gc.Le(1n+l, wd), +way: {La.Way.of(H(g, q, s, Me.Bit(c), e, wd, d, l, w0, most, a, j, b0), Me.St{vs, bs}) == La.Way.idle{} : La.Way}, me: N.Means(O.T(g, q, s, c, e, wd), a), dc: Wz.Decides(wc, H(g, q, s, Me.Bit(c), e, wd, d, l, w0, most, a, j, b0), Me.St{vs, bs}, Me.St{ws, us})) ->
  Wz.Decided(H(g, q, s, Me.Bit(c), e, wd, d, l, w0, most, a, j, b0), Me.St{vs, bs}, Me.St{ws, us}, wc):
  match l le way dc:
    case 0n +le +way Tuple{Tuple{_, Tuple{Tuple{+hf, Tuple{_, Tuple{_, Tuple{_, +hn}}}}, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+ft, _}}}}}}}, _}:
      Er.first.not(Wz.Decided(H(g, q, s, Me.Bit(c), e, wd, d, 0n, w0, most, a, j, b0), Me.St{vs, bs}, Me.St{ws, us}, wc), d, N.Prog.two(g), wd, vs, bs, Gv.given(d, N.Prog.two(g), wd, bs, ft), hn, hf, me.says(vs, bs, Wy.says(H(g, q, s, Me.Bit(c), e, wd, d, 0n, w0, most, a, j, b0), Me.St{vs, bs}, way)))
    case 1n+(+k) +le +way Tuple{Tuple{Tuple{+st, Tuple{+ru, +fr}}, Tuple{+kn, Tuple{_, Tuple{+bd, Tuple{+ec, Tuple{+ep, Tuple{+ft, _}}}}}}}, Tuple{+run, Tuple{Tuple{Tuple{+mc, +qa}, Tuple{+h0, +ld}}, Tuple{+nr, +si}}}}:
      +gv = {Gv.given(d, N.Prog.two(g), wd, bs, ft) : Gv.Given(N.Prog.two(g), wd, bs)}
      told(wc, g, q, s, c, e, wd, d, k, w0, most, a, j, b0, vs, bs, ws, us, le, me, Wy.says(H(g, q, s, Me.Bit(c), e, wd, d, 1n+k, w0, most, a, j, b0), Me.St{vs, bs}, way), st, ru, fr, kn, bd, ec, ep, ft, run, mc, qa, h0, ld, nr, si, gv, gv, kn, ep, fr)

def lane.all(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +b0: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +ws: Xs(), +us: Mm.Buffers, +wc: Wz.Cells(), +le: Gc.Le(1n+l, wd)) -> Goal(g, q, s, e, wd, d, l, w0, most, a, j, b0, vs, bs, ws, us, wc, Me.Bit(c)):
  w1 => m1 => d1 => lane(g, q, s, c, e, wd, d, l, w0, most, a, j, b0, vs, bs, ws, us, wc, le, w1, m1, d1)

def lane.at(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +b0: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +ws: Xs(), +us: Mm.Buffers, +wc: Wz.Cells(), h: Goal(g, q, s, e, wd, d, l, w0, most, a, j, b0, vs, bs, ws, us, wc, r), +way: {La.Way.of(H(g, q, s, r, e, wd, d, l, w0, most, a, j, b0), Me.St{vs, bs}) == La.Way.idle{} : La.Way}, me: N.Means(N.Turn{g, q, s, r, e, wd}, a), +dc: Wz.Decides(wc, H(g, q, s, r, e, wd, d, l, w0, most, a, j, b0), Me.St{vs, bs}, Me.St{ws, us})) -> Wz.Decided(H(g, q, s, r, e, wd, d, l, w0, most, a, j, b0), Me.St{vs, bs}, Me.St{ws, us}, wc):
  h(way)(me)(dc)

def bank(+h: La.Here, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +wc: Wz.Cells(), +j: N.Far, +l: Nat, +w0: Nat, +a: S.All, +ds: Mm.Buffers, m: Wz.Mid(wc, Some{j}, N.Turn{g, q, s, r, e, wd}, l, w0, a, ds)) -> S.Yes(U32.is_lt(r, 2)):
  match m:
    case Tuple{Tuple{+x, +y}, +z}:
      Lr.low(Some{j}, g, q, s, r, e, wd, l, w0, a, ds, ((Wz.mid.within(wc, Some{j}, N.Turn{g, q, s, r, e, wd}, l, w0, a, ds, x), y), z))

def came(+wc: Wz.Cells(), +h: La.Here, +x: Me.St, +u: Me.St, d: Wz.Decides(wc, h, x, u)) -> Wz.Mid(wc, Some{La.Here.j(h)}, La.Here.t(h), La.Here.l(h), La.Here.w0(h), La.Here.a(h), N.Now(La.Here.l(h), La.Here.two(h), C.St.bs(u))):
  match d:
    case Tuple{_, Tuple{_, Tuple{+m, _}}}:
      m

def go(h: La.Here, x: Me.St, u: Me.St, +wc: Wz.Cells(), +le: I.Wide(h), +way: {La.Way.of(h, x) == La.Way.idle{} : La.Way}, me: N.Means(La.Here.t(h), La.Here.a(h)), +d: Wz.Decides(wc, h, x, u)) -> Wz.Decided(h, x, u, wc):
  match h x u le way me d:
    case La.Here{N.Turn{+g, +q, +s, +r, +e, +wd}, +d, +l, +w0, +most, +a, +j, +b0} Me.St{+vs, +bs} Me.St{+ws, +us} +le +way me +dc:
      +c = U32.is_eq(r, 1)
      +hh = {H(g, q, s, r, e, wd, d, l, w0, most, a, j, b0) : La.Here}
      +er = {Br.bit.of(r, bank(hh, g, q, s, r, e, wd, wc, j, l, w0, a, N.Now(l, N.Prog.two(g), us), came(wc, hh, Me.St{vs, bs}, Me.St{ws, us}, dc))) : {Me.Bit(c) == r : U32}}
      lane.at(g, q, s, r, e, wd, d, l, w0, most, a, j, b0, vs, bs, ws, us, wc, (%er : Goal(g, q, s, e, wd, d, l, w0, most, a, j, b0, vs, bs, ws, us, wc, _); lane.all(g, q, s, c, e, wd, d, l, w0, most, a, j, b0, vs, bs, ws, us, wc, le)), way, me, dc)

# LEMMA
def idle() -> Wz.Way.at(La.Way.idle{}):
  +h => +x => +u => +wc => _ => +le => +way => me => +d => go(h, x, u, wc, le, way, me, d)
