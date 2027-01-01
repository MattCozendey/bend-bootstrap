import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/bulk_mark.bend as Bm
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/rule.bend as Qr
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Re
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/step.bend as Sp
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/block.bend as Bl
import ../../Link/proofs/contracts.bend as Ic
import ../../Link/proofs/scan_state.bend as Ss
import ../../Link/proofs/layout.bend as Ly
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_hop.bend as H
import ../../Link/proofs/ruled_ins.bend as Iq
import ../../Link/proofs/ruled_ins_hop.bend as Hq
import ../../Link/proofs/ruled_keep.bend as Kq
import ../../Link/proofs/ruled_front.bend as Fq
import ./lanes_bulk_left.bend as Lf
import ./lanes_mark_rounds.bend as Mr
import ./lanes_mark_walk.bend as Wa
import ./lanes_mark_quit.bend as Qt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_mark_machine.bend as Ma0
import ../../Link/proofs/grow.bend as Gw
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Gd
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ./lanes_mark_loop.bend as Lo1
import ./lanes_mark_run.bend as Ru
import ./lanes_mark_bound.bend as Bd
import ./lanes_mark_model.bend as Mo
import ../../Link/proofs/alike.bend as Al
import ../../Link/proofs/ins_walk.bend as Iw
import ../../Link/proofs/ruled_ins_step.bend as Isq
import ./lanes_scan_left.bend as Scl
import ./lanes_slide_left.bend as Sld

# A marked call in the link
# =========================
#
# LEMMA mark: a call of Rt.scan or Rt.slide, under a rule that asks about the marks, is what the ruled link asks of it (MarkOut of ../../Link/proofs/ruled_ins.bend).

# The code of the program for the function f
# ------------------------------------------

def host.in(+ev: I.Env, +f: Nt.Fn, +h: {Md.Has.host(I.Env.most(ev)) == Re.Nums.has_host(I.Env.n(ev)) : Bool}) -> {Md.Has.host(I.Env.most(ev)) == Re.Nums.has_host(I.Env.n(I.Env.at(ev, f))) : Bool}:
  Equal.trans(Bool, Md.Has.host(I.Env.most(ev)), Re.Marks.has_host(I.Env.ms(ev)), Re.Marks.has_host(Re.Marks.at(I.Env.ms(ev), f)), h, Re.host.at(I.Env.ms(ev), f))

def si.in(+ev: I.Env, +f: Nt.Fn, +cs: List<&2, Fr.Saved>, +bank: Bool, +us: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +v: Mm.Buffers, h: Ic.StateInv(I.Env.n(ev), I.Env.top(ev), U32.from_nat(Nat.double(I.Env.top(ev))), m, gs, pg, Md.Max(I.Env.most(ev)), us, cs, bank, v, I.Env.most(ev))) -> Ic.StateInv(I.Env.n(I.Env.at(ev, f)), I.Env.top(ev), U32.from_nat(Nat.double(I.Env.top(ev))), m, gs, pg, Md.Max(I.Env.most(ev)), us, cs, bank, v, I.Env.most(ev)):
  (hi, rest) = h
  (Al.inv.like(I.Env.top(ev), U32.from_nat(Nat.double(I.Env.top(ev))), Nt.State{m, gs, pg, Md.Max(I.Env.most(ev)), Nil{}}, us, cs, bank, I.Env.ps(ev), I.Env.ls(ev), I.Env.ms(ev), Re.Marks.at(I.Env.ms(ev), f), Al.like.at(I.Env.ms(ev), f), v, hi), rest)

def si.back(+ev: I.Env, +f: Nt.Fn, +cs: List<&2, Fr.Saved>, +bank: Bool, +us: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +v: Mm.Buffers, h: Ic.StateInv(I.Env.n(I.Env.at(ev, f)), I.Env.top(ev), U32.from_nat(Nat.double(I.Env.top(ev))), m, gs, pg, Md.Max(I.Env.most(ev)), us, cs, bank, v, I.Env.most(ev))) -> Ic.StateInv(I.Env.n(ev), I.Env.top(ev), U32.from_nat(Nat.double(I.Env.top(ev))), m, gs, pg, Md.Max(I.Env.most(ev)), us, cs, bank, v, I.Env.most(ev)):
  (hi, rest) = h
  (Al.inv.like(I.Env.top(ev), U32.from_nat(Nat.double(I.Env.top(ev))), Nt.State{m, gs, pg, Md.Max(I.Env.most(ev)), Nil{}}, us, cs, bank, I.Env.ps(ev), I.Env.ls(ev), Re.Marks.at(I.Env.ms(ev), f), I.Env.ms(ev), Al.like.back(I.Env.ms(ev), f), v, hi), rest)

def cap.counts(+w: Bool, +pg: Nat, +v: Mm.Buffers, h: Ls.Counts(w, v, 1, Nms.n16(), pg)) -> Ft.Cap(Gc.Pages.most(), Lf.Words(pg)):
  (+q, (+a, (+lt, _))) = h
  Ft.cap.of(Gc.Pages.most(), pg, (%Equal.sym(Nat, U32.to_nat(65536), Nms.n65536(), K.most.number()) : Li.Le(pg, _); K.le.trans(pg, q, Nms.n65536(), a, K.le.trans(q, 1n+q, Nms.n65536(), K.le.succ(q, q, K.le.refl(q)), K.lt.le(q, Nms.n65536(), lt)))))

def cap.of(+ev: I.Env, +cs: List<&2, Fr.Saved>, +bank: Bool, +us: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +v: Mm.Buffers, h: Ic.StateInv(I.Env.n(ev), I.Env.top(ev), U32.from_nat(Nat.double(I.Env.top(ev))), m, gs, pg, Md.Max(I.Env.most(ev)), us, cs, bank, v, I.Env.most(ev))) -> Ft.Cap(Gc.Pages.most(), Lf.Words(pg)):
  ((_, (_, ((_, (_, (c, _))), _))), _) = h
  cap.counts(Re.Nums.has_host(I.Env.n(ev)), pg, v, c)

# Behind the call
# ---------------

# 2 steps more for the return
def room(+j: Nat, +k: Nat, +n: Nat, +B: Nat, +a: Li.Le(j, n), +b: Li.Le(k, 2n), +c: Li.Le(Nat.add(n, 2n), B)) -> Li.Le(Nat.add(j, k), B):
  Li.le([j, k, n, B], [Li.Two{Li.E.v{0n}, Li.E.v{2n}}, Li.Two{Li.E.v{1n}, Li.E.k{2n}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.k{2n}}, Li.E.v{3n}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{3n}, (a, (b, (c, Unit{}))), {==})

def keeps(+m: Mm.Buffers, +m2: Mm.Buffers, +s: Bl.Same3(m, m2), +a: Kq.Done(m), +b: Kq.Done(m2)) -> Kq.Same3(m, m2):
  (s, Equal.trans(Bool, Kq.Whole(m2), True{}, Kq.Whole(m), b, Equal.sym(Bool, Kq.Whole(m), True{}, a)))

def Ent.words(e: Bm.Entry) -> Ss.Ws():
  match e:
    case Bm.Entry{_, Nt.State{m, _, _, _, _}}:
      m

def Ent.regs(e: Bm.Entry) -> Ss.Ws():
  match e:
    case Bm.Entry{_, Nt.State{_, gs, _, _, _}}:
      gs

def same.ends(+e: Bm.Entry, +u: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +u2: Ss.Ws(), +m2: Ss.Ws(), +gs2: Ss.Ws(), +pg2: Nat, +max: Nat, +a: {e == Bm.Entry{u, Mr.St(m, gs, pg, max, Nil{})} : Bm.Entry}, +b: {e == Bm.Entry{u2, Mr.St(m2, gs2, pg2, max, Nil{})} : Bm.Entry}) -> K.P2({m2 == m : Ss.Ws()}, {gs2 == gs : Ss.Ws()}):
  +q = Equal.trans(Bm.Entry, Bm.Entry{u2, Mr.St(m2, gs2, pg2, max, Nil{})}, e, Bm.Entry{u, Mr.St(m, gs, pg, max, Nil{})}, Equal.sym(Bm.Entry, e, Bm.Entry{u2, Mr.St(m2, gs2, pg2, max, Nil{})}, b), a)
  (Equal.cong(Bm.Entry, Ss.Ws(), z => Ent.words(z), Bm.Entry{u2, Mr.St(m2, gs2, pg2, max, Nil{})}, Bm.Entry{u, Mr.St(m, gs, pg, max, Nil{})}, q), Equal.cong(Bm.Entry, Ss.Ws(), z => Ent.regs(z), Bm.Entry{u2, Mr.St(m2, gs2, pg2, max, Nil{})}, Bm.Entry{u, Mr.St(m, gs, pg, max, Nil{})}, q))

def gives.at(+nr: Ck.Rule, +p: Nat, +b: Bool, +us: Ss.Ws(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +m: Ss.Ws(), +gs: Ss.Ws(), +m2: Ss.Ws(), +gs2: Ss.Ws(), +pg: Nat, +max: Nat, h: K.P2({m2 == m : Ss.Ws()}, {gs2 == gs : Ss.Ws()}), g: Mo.Gives(nr, p, Wa.Num(b), Qt.Body(b), us, s, fs, m, gs, pg, max)) -> Mo.Gives(nr, p, Wa.Num(b), Qt.Body(b), us, s, fs, m2, gs2, pg, max):
  (+a, +c) = h
  %Equal.sym(Ss.Ws(), m2, m, a) : Mo.Gives(nr, p, Wa.Num(b), Qt.Body(b), us, s, fs, _, gs2, pg, max)
  %Equal.sym(Ss.Ws(), gs2, gs, c) : Mo.Gives(nr, p, Wa.Num(b), Qt.Body(b), us, s, fs, m, _, pg, max)
  g

def dat.of(+ev: I.Env, +pc0: U32, +vs0: Ss.Ws(), +m0: Mm.Buffers, +v: Mm.Buffers, +s: Bl.Same3(m0, v), +h: F.At(m0, 3, U32.add(pc0, 3), U32.from_nat(Nv.Wds.length(vs0)))) -> F.At(v, 3, U32.add(pc0, 3), U32.from_nat(Nv.Wds.length(vs0))):
  Equal.trans(Maybe<&2, U32>, Me.Read(v, 3, U32.add(pc0, 3)), Me.Read(m0, 3, U32.add(pc0, 3)), Some{U32.from_nat(Nv.Wds.length(vs0))}, Bl.same3.read(m0, v, U32.add(pc0, 3), s), h)

# the machine is behind the return. bk, pc0, vs0: the frame of the caller
def Back(+nr: Ck.Rule, +ev: I.Env, +bk: Bool, +pc0: U32, +vs0: Ss.Ws(), +cs: List<&2, Fr.Saved>, +pg: Nat, +m: Ss.Ws(), +gs: Ss.Ws(), +m0: Mm.Buffers, +gg: List<&2, Maybe<&2, Nat>>, +bound: Nat, -c: Md.Cfg) -> Data:
  +sp0 = List.length(&2, Fr.Saved, cs)
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Maybe<&2, Nat>>, gs2 => K.P2(K.P2(Li.Le(k, bound), Gw.GrantsKept(gg, gs2)), K.P2(Kq.Same3(m0, m2), K.P2(Ic.StateInv(I.Env.n(ev), I.Env.top(ev), I.Env.two(ev), m, gs, pg, Md.Max(I.Env.most(ev)), Nt.Wds.snoc(vs0, Nt.Wd.num{0n}), cs, bk, m2, I.Env.most(ev)),
    Aw.At(Qr.Steps(Iq.Host(nr), k, c, I.Env.most(ev)), m2, U32.add(pc0, 4), U32.from_nat(Fr.Fp(sp0, I.Env.top(ev), bk)), U32.from_nat(Fr.Alt(sp0, I.Env.top(ev), bk)), U32.from_nat(sp0), I.Env.two(ev), 4294967295, gs2, I.Env.xs(ev), I.Env.qs(ev)))))>>>

def back.of(+nr: Ck.Rule, +ev: I.Env, +f: Nt.Fn, +bk: Bool, +pc0: U32, +vs0: Ss.Ws(), +cs: List<&2, Fr.Saved>, +pg: Nat, +m: Ss.Ws(), +gs: Ss.Ws(), +m0: Mm.Buffers, +gg: List<&2, Maybe<&2, Nat>>, +bound: Nat, +c: Md.Cfg, +n: Nat, +j: Nat, +v: Mm.Buffers, +gg2: List<&2, Maybe<&2, Nat>>, +lj: Li.Le(j, n), +lb: Li.Le(Nat.add(n, 2n), bound), +kg: Gw.GrantsKept(gg, gg2), +s: Kq.Same3(m0, v),
  h: Isq.RetOut5(Iq.Host(nr), 2n, I.Env.n(I.Env.at(ev, f)), I.Env.top(ev), m, gs, pg, Nt.Wds.snoc(vs0, Nt.Wd.num{0n}), cs, bk, pc0, Qr.Steps(Iq.Host(nr), j, c, I.Env.most(ev)), v, 4294967295, Sp.Streams{gg2, I.Env.xs(ev), I.Env.qs(ev)}, I.Env.most(ev))) -> Back(nr, ev, bk, pc0, vs0, cs, pg, m, gs, m0, gg, bound, c):
  (+k, (+m2, (+lk, (+s2, (+si, +ah))))) = h
  (Nat.add(j, k), (m2, (gg2, ((room(j, k, n, bound, lj, lk, lb), kg), (Kq.trans(m2, v, m0, s2, s), (si.back(ev, f, cs, bk, Nt.Wds.snoc(vs0, Nt.Wd.num{0n}), m, gs, pg, m2, si),
    (%Lo1.steps.then(nr, j, k, c, I.Env.most(ev), Qr.Steps(Iq.Host(nr), j, c, I.Env.most(ev)), {==}) : Aw.At(_, m2, U32.add(pc0, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), I.Env.top(ev), bk)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), I.Env.top(ev), bk)), U32.from_nat(List.length(&2, Fr.Saved, cs)), I.Env.two(ev), 4294967295, gg2, I.Env.xs(ev), I.Env.qs(ev)); ah)))))))

def back(+nr: Ck.Rule, +ev: I.Env, +f: Nt.Fn, +bk: Bool, +pc0: U32, +vs0: Ss.Ws(), +cs: List<&2, Fr.Saved>, +pg: Nat, +m: Ss.Ws(), +gs: Ss.Ws(), +m0: Mm.Buffers, +gg: List<&2, Maybe<&2, Nat>>, +bound: Nat, +c: Md.Cfg, +n: Nat, +j: Nat, +v: Mm.Buffers, +gg2: List<&2, Maybe<&2, Nat>>, +lj: Li.Le(j, n), +lb: Li.Le(Nat.add(n, 2n), bound), +kg: Gw.GrantsKept(gg, gg2), +s: Kq.Same3(m0, v),
  +hv: Li.Le(1n+Nv.Wds.length(vs0), I.Env.top(ev)), +hd: Li.Le(2n+List.length(&2, Fr.Saved, cs), Nms.n16()), +dt: F.At(m0, 3, U32.add(pc0, 3), U32.from_nat(Nv.Wds.length(vs0))),
  h: Hq.Before(nr, Nt.Wd.num{0n}, I.Env.at(ev, f), H.Cal{Fr.Saved{pc0, bk, vs0}, cs}, I.St{m, gs, pg}, v, gg2, Qr.Steps(Iq.Host(nr), j, c, I.Env.most(ev)))) -> Back(nr, ev, bk, pc0, vs0, cs, pg, m, gs, m0, gg, bound, c):
  (+bank, (+vs, (+pc, (+kc, (+re, (+xs, (+si, (+bl, (+rh, +ah))))))))) = h
  back.of(nr, ev, f, bk, pc0, vs0, cs, pg, m, gs, m0, gg, bound, c, n, j, v, gg2, lj, lb, kg, s,
    Fq.back(Iq.Host(nr), I.Env.n(I.Env.at(ev, f)), I.Env.top(ev), m, gs, pg, vs, pc0, bk, vs0, cs, bank, Nt.Wd.num{0n}, re, xs, Qr.Steps(Iq.Host(nr), j, c, I.Env.most(ev)), v, pc, kc, 4294967295, Sp.Streams{gg2, I.Env.xs(ev), I.Env.qs(ev)}, I.Env.most(ev), hv, hd, si, rh, dat.of(ev, pc0, vs0, m0, v, Kq.code(m0, v, s), dt), bl, ah))

# The model
# ---------

def marked(b: Bool, +nr: Ck.Rule, +h: {Ck.Marked(nr, Nt.Fn.rt{11n}) == True{} : Bool}) -> {Ck.Marked(nr, Nt.Fn.rt{Wa.Num(b)}) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      Equal.trans(Bool, Ck.Marked(nr, Nt.Fn.rt{12n}), Ly.Fn.is_bulk(Nt.Fn.rt{12n}), True{}, Iq.marked.is(nr, Nt.Fn.rt{12n}, h), {==})

def ends(b: Bool, +nr: Ck.Rule, +p: Nat, +us: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +fs: List<&2, Nt.Fun>, +rn: Iq.Runs(fs), +mk: {Ck.Marked(nr, Nt.Fn.rt{Wa.Num(b)}) == True{} : Bool}, +e: Bm.Entry, +sp: Mr.May(nr, Wa.Num(b), us, m, gs, pg, max), h: {Bm.Fn.entry(Nt.Fn.rt{Wa.Num(b)}, us, Mr.St(m, gs, pg, max, Nil{})) == Some{e} : Maybe<&2, Bm.Entry>}) ->
  Mo.Ends(nr, p, Wa.Num(b), Qt.Body(b), us, Mr.St(m, gs, pg, max, Nil{}), fs, e, pg, max):
  match b mk sp h:
    case True{} mk0 sp0 h0:
      Mo.scan(nr, p, us, m, gs, pg, max, fs, rn, mk0, e, sp0, h0)
    case False{} mk0 sp0 h0:
      Mo.slide(nr, p, us, m, gs, pg, max, fs, rn, mk0, e, sp0, h0)

def few.slide(+k: Nat, +us: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +e: Bm.Entry, h: Lf.Slide.left(k, us, Mr.St(m, gs, pg, max, Nil{}), e)) -> Li.Le(k, Bm.Many(Lf.Words(pg))):
  (+i, (+j, (+pe, (_, ((_, (+ek, +lt)), _))))) = h
  +l2 = {(%Equal.sym(Nat, Nat.add(k, i), Lf.Tp(gs), ek) : Li.Le(_, Lf.Words(pg)); lt) : Li.Le(Nat.add(k, i), Lf.Words(pg))}
  Li.le([k, i, Lf.Words(pg)], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.a{Li.E.v{2n}, Li.E.v{2n}}, (l2, Unit{}), {==})

def left.slide(+us: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +e: Bm.Entry, h: Hp.Ex(Nat, k => Lf.Slide.left(k, us, Mr.St(m, gs, pg, max, Nil{}), e))) -> Hp.Ex(Nat, k => K.P2(Li.Le(k, Bm.Many(Lf.Words(pg))), Lf.Left(Wa.Fun(False{}), k, us, Mr.St(m, gs, pg, max, Nil{}), e))):
  (+k, +l) = h
  (k, (few.slide(k, us, m, gs, pg, max, e, l), l))

def left(b: Bool, +us: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +e: Bm.Entry, h: {Bm.Fn.entry(Nt.Fn.rt{Wa.Num(b)}, us, Mr.St(m, gs, pg, max, Nil{})) == Some{e} : Maybe<&2, Bm.Entry>}) -> Hp.Ex(Nat, k => K.P2(Li.Le(k, Bm.Many(Lf.Words(pg))), Lf.Left(Wa.Fun(b), k, us, Mr.St(m, gs, pg, max, Nil{}), e))):
  match b h:
    case True{} h0:
      (Bm.Many(Lf.Words(pg)), (K.le.refl(Bm.Many(Lf.Words(pg))), Scl.enter(us, m, gs, pg, max, e, h0)))
    case False{} h0:
      left.slide(us, m, gs, pg, max, e, Sld.enter(us, m, gs, pg, max, e, h0))

def wrong.at(me: Maybe<&2, Bm.Entry>, ok: Bool, +all: Nt.Res, go: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, h: Gc.Alt({me == None{} : Maybe<&2, Bm.Entry>}, {ok == False{} : Bool})) -> {Ck.Mark.run(me, ok, all, go) == Nt.Res.wrong{} : Nt.Res}:
  match me ok h:
    case None{} _ _:
      {==}
    case Some{Bm.Entry{_, _}} False{} _:
      {==}
    case Some{Bm.Entry{+w, +s}} True{} Inl{e}:
      K.none.some(Bm.Entry, {Ck.Mark.run(Some{Bm.Entry{w, s}}, True{}, all, go) == Nt.Res.wrong{} : Nt.Res}, Bm.Entry{w, s}, Equal.sym(Maybe<&2, Bm.Entry>, Some{Bm.Entry{w, s}}, None{}, e))
    case Some{Bm.Entry{+w, +s}} True{} Inr{e}:
      K.ft({Ck.Mark.run(Some{Bm.Entry{w, s}}, True{}, all, go) == Nt.Res.wrong{} : Nt.Res}, e)

# the heap is not right for the mark, or the rule does not let it write there
def wrong(+nr: Ck.Rule, +p: Nat, +u: Nat, +b: Nt.Ins, +us: Ss.Ws(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +mk: {Ck.Marked(nr, Nt.Fn.rt{u}) == True{} : Bool}, me: Maybe<&2, Bm.Entry>, ok: Bool, +em: {Bm.Fn.entry(Nt.Fn.rt{u}, us, s) == me : Maybe<&2, Bm.Entry>}, +eo: {Ck.Spots.ok(nr, Bm.Fn.writes(Nt.Fn.rt{u}, us, s)) == ok : Bool}, h: Gc.Alt({me == None{} : Maybe<&2, Bm.Entry>}, {ok == False{} : Bool})) -> {Mo.CR(nr, p, u, b, us, s, fs) == Nt.Res.wrong{} : Nt.Res}:
  +f = {Nt.Fn.rt{u} : Nt.Fn}
  %Equal.sym(Bool, Ck.Marked(nr, f), True{}, mk) : {Ck.Call.if(_, nr, f, us, s, Nt.Ins.run(p, b, us, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)) == Nt.Res.wrong{} : Nt.Res}
  %Equal.sym(Maybe<&2, Bm.Entry>, Bm.Fn.entry(f, us, s), me, em) : {Ck.Mark.run(_, Ck.Spots.ok(nr, Bm.Fn.writes(f, us, s)), Nt.Ins.run(p, b, us, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)) == Nt.Res.wrong{} : Nt.Res}
  %Equal.sym(Bool, Ck.Spots.ok(nr, Bm.Fn.writes(f, us, s)), ok, eo) : {Ck.Mark.run(me, _, Nt.Ins.run(p, b, us, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs)) == Nt.Res.wrong{} : Nt.Res}
  wrong.at(me, ok, Nt.Ins.run(p, b, us, s, fs), +ws2 => +s0 => Ck.Ins.run(nr, p, b, ws2, s0, fs), h)

# All of it
# ---------

# what the program and the frames say. d: the depth of the callee
def Known(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +bk: Bool, +pc0: U32, +vs0: Ss.Ws(), +cs: List<&2, Fr.Saved>, +us: Ss.Ws(), +m0: Mm.Buffers, +at: U32, +to: U32, +kc: U32) -> Data:
  K.P2(K.P2(Re.Place.at(I.Env.n(ev), Wa.Fun(b), at), Ly.Lead(Wa.Fun(b), m0, at, to)), K.P2(Iq.EnvOk(nr, ev, I.Cal{bk, pc0, vs0, cs}, m0, Ma0.Depth(ev, b)), I.CodeOk(I.Env.at(ev, Wa.Fun(b)), Qt.Body(b), Cd.Out{0, Nv.Wds.length(us), Nil{}}, us, m0, U32.add(to, 1), kc, Ma0.Depth(ev, b))))

def placed(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +bk: Bool, +pc0: U32, +vs0: Ss.Ws(), +cs: List<&2, Fr.Saved>, +us: Ss.Ws(), +m0: Mm.Buffers, +at: U32, +to: U32, +kc: U32, +pg: Nat, +cap: Ft.Cap(Gc.Pages.most(), Lf.Words(pg)), +el: {Ma0.Len(b) == Nv.Wds.length(us) : Nat}, h: Known(nr, b, ev, bk, pc0, vs0, cs, us, m0, at, to, kc)) -> Ru.Placed(nr, b, I.Env.at(ev, Wa.Fun(b)), Fr.Saved{pc0, bk, vs0}, cs, pg, at, kc, m0, to):
  ((+pl, +ld), (((+hm, (+pe, (_, (_, +dp)))), (_, (+as, +hl))), +co)) = h
  ((((host.in(ev, Wa.Fun(b), hm), Iw.pe.in(ev, Wa.Fun(b), m0, pe)), ((dp, hl), as)), (cap, pl)), (ld, (%Equal.sym(Nat, Ma0.Len(b), Nv.Wds.length(us), el) : Ma0.Code(I.Env.at(ev, Wa.Fun(b)), Qt.Body(b), _, m0, U32.add(to, 1), kc, Ma0.Depth(ev, b)); co)))

def known.done(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +bk: Bool, +pc0: U32, +vs0: Ss.Ws(), +cs: List<&2, Fr.Saved>, +us: Ss.Ws(), +m0: Mm.Buffers, +at: U32, +to: U32, +kc: U32, h: Known(nr, b, ev, bk, pc0, vs0, cs, us, m0, at, to, kc)) -> K.P2(Kq.Done(m0), Iq.Ask(nr, I.Env.fs(ev))):
  (_, ((_, (a, (b2, _))), _)) = h
  (a, b2)

# the word of the call, and the room of the frames
def Frames(+ev: I.Env, +pc0: U32, +vs0: Ss.Ws(), +cs: List<&2, Fr.Saved>, +m0: Mm.Buffers) -> Data:
  K.P2(Li.Le(1n+Nv.Wds.length(vs0), I.Env.top(ev)), K.P2(Li.Le(2n+List.length(&2, Fr.Saved, cs), Nms.n16()), F.At(m0, 3, U32.add(pc0, 3), U32.from_nat(Nv.Wds.length(vs0)))))

def frames(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +bk: Bool, +pc0: U32, +vs0: Ss.Ws(), +cs: List<&2, Fr.Saved>, +us: Ss.Ws(), +m0: Mm.Buffers, +at: U32, +to: U32, +kc: U32, h: Known(nr, b, ev, bk, pc0, vs0, cs, us, m0, at, to, kc)) -> Frames(ev, pc0, vs0, cs, m0):
  (_, (((_, (_, (+dt, (+hv, +dp)))), _), _)) = h
  (hv, (Li.le([Ma0.Depth(ev, b), List.length(&2, Fr.Saved, cs)], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.k{15n}}], Li.E.a{Li.E.k{2n}, Li.E.v{1n}}, Li.E.k{16n}, (dp, Unit{}), {==}), dt))

def Out(+nr: Ck.Rule, +b: Bool, +p: Nat, +ev: I.Env, +bk: Bool, +pc0: U32, +vs0: Ss.Ws(), +cs: List<&2, Fr.Saved>, +us: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +m0: Mm.Buffers, +gg: List<&2, Maybe<&2, Nat>>, +bound: Nat, +c: Md.Cfg) -> Type:
  Iq.MarkOut(nr, bound, p, ev, I.Cal{bk, pc0, vs0, cs}, Wa.Num(b), Qt.Body(b), us, I.St{m, gs, pg}, I.Mch{c, m0, gg})

def out.back(+nr: Ck.Rule, +b: Bool, +p: Nat, +ev: I.Env, +bk: Bool, +pc0: U32, +vs0: Ss.Ws(), +cs: List<&2, Fr.Saved>, +us: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +m0: Mm.Buffers, +gg: List<&2, Maybe<&2, Nat>>, +bound: Nat, +c: Md.Cfg, +m2: Ss.Ws(), +gs2: Ss.Ws(), g: Mo.Gives(nr, p, Wa.Num(b), Qt.Body(b), us, Mr.St(m, gs, pg, Md.Max(I.Env.most(ev)), Nil{}), I.Env.fs(ev), m2, gs2, pg, Md.Max(I.Env.most(ev))),
  h: Back(nr, ev, bk, pc0, vs0, cs, pg, m2, gs2, m0, gg, bound, c)) -> Out(nr, b, p, ev, bk, pc0, vs0, cs, us, m, gs, pg, m0, gg, bound, c):
  (+k, (+v, (+gg2, ((+lk, +kg), (+s, (+si, +ah)))))) = h
  Inr{Inr{(Nt.Wd.num{0n}, (m2, (gs2, (pg, (k, (v, (gg2, (((lk, kg), (s, (si, ah))), g))))))))}}

def came(+nr: Ck.Rule, +b: Bool, +p: Nat, +ev: I.Env, +bk: Bool, +pc0: U32, +vs0: Ss.Ws(), +cs: List<&2, Fr.Saved>, +us: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +m0: Mm.Buffers, +gg: List<&2, Maybe<&2, Nat>>, +bound: Nat, +c: Md.Cfg, +at: U32, +kc: U32, +e: Bm.Entry, +T: Nat, +k: Nat, +dn: Kq.Done(m0), +fr: Frames(ev, pc0, vs0, cs, m0), few: @+z: Nat -> @+l: Li.Le(1n+z, T) -> Li.Le(Nat.add(Lo1.Cost(T, Lo1.Bound(b, pg, I.Env.fs(ev)), k, z), 2n), bound),
  +m2: Ss.Ws(), +gs2: Ss.Ws(), +u2: Ss.Ws(), +ee: {e == Bm.Entry{u2, Mr.St(m2, gs2, pg, Md.Max(I.Env.most(ev)), Nil{})} : Bm.Entry}, g: Mo.Gives(nr, p, Wa.Num(b), Qt.Body(b), us, Mr.St(m, gs, pg, Md.Max(I.Env.most(ev)), Nil{}), I.Env.fs(ev), m2, gs2, pg, Md.Max(I.Env.most(ev))),
  h: Ru.Came(nr, b, I.Env.at(ev, Wa.Fun(b)), Fr.Saved{pc0, bk, vs0}, cs, pg, at, kc, m0, e, T, k, gg, c)) -> Out(nr, b, p, ev, bk, pc0, vs0, cs, us, m, gs, pg, m0, gg, bound, c):
  (+hv, (+hd, +dt)) = fr
  (+z, (+lz, (+j, (+v2, (+gg2, ((+lj, +kg), ((+s2, +dn2), (+u3, (+m3, (+gs3, (+pe, (+ef, +bf)))))))))))) = h
  out.back(nr, b, p, ev, bk, pc0, vs0, cs, us, m, gs, pg, m0, gg, bound, c, m3, gs3, gives.at(nr, p, b, us, Mr.St(m, gs, pg, Md.Max(I.Env.most(ev)), Nil{}), I.Env.fs(ev), m2, gs2, m3, gs3, pg, Md.Max(I.Env.most(ev)), same.ends(e, u2, m2, gs2, pg, u3, m3, gs3, pe, Md.Max(I.Env.most(ev)), ee, ef), g),
    back(nr, ev, Wa.Fun(b), bk, pc0, vs0, cs, pg, m3, gs3, m0, gg, bound, c, Lo1.Cost(T, Lo1.Bound(b, pg, I.Env.fs(ev)), k, z), j, v2, gg2, lj, few(z)(lz), kg, keeps(m0, v2, s2, dn, dn2), hv, hd, dt, bf))

def done.at(+nr: Ck.Rule, +b: Bool, +p: Nat, +ev: I.Env, +bk: Bool, +pc0: U32, +vs0: Ss.Ws(), +cs: List<&2, Fr.Saved>, +us: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +m0: Mm.Buffers, +gg: List<&2, Maybe<&2, Nat>>, +bound: Nat, +c: Md.Cfg, +at: U32, +kc: U32, +e: Bm.Entry, +T: Nat, +k: Nat, +dn: Kq.Done(m0), +fr: Frames(ev, pc0, vs0, cs, m0), few: @+z: Nat -> @+l: Li.Le(1n+z, T) -> Li.Le(Nat.add(Lo1.Cost(T, Lo1.Bound(b, pg, I.Env.fs(ev)), k, z), 2n), bound),
  o: Mo.Ends(nr, p, Wa.Num(b), Qt.Body(b), us, Mr.St(m, gs, pg, Md.Max(I.Env.most(ev)), Nil{}), I.Env.fs(ev), e, pg, Md.Max(I.Env.most(ev))), h: Ru.Came(nr, b, I.Env.at(ev, Wa.Fun(b)), Fr.Saved{pc0, bk, vs0}, cs, pg, at, kc, m0, e, T, k, gg, c)) -> Out(nr, b, p, ev, bk, pc0, vs0, cs, us, m, gs, pg, m0, gg, bound, c):
  match o:
    case Tuple{+u2, Tuple{+m2, Tuple{+gs2, Tuple{+ee, Inl{Inl{+w}}}}}}:
      Inl{w}
    case Tuple{+u2, Tuple{+m2, Tuple{+gs2, Tuple{+ee, Inl{Inr{+w}}}}}}:
      Inr{Inl{w}}
    case Tuple{+u2, Tuple{+m2, Tuple{+gs2, Tuple{+ee, Inr{g}}}}}:
      came(nr, b, p, ev, bk, pc0, vs0, cs, us, m, gs, pg, m0, gg, bound, c, at, kc, e, T, k, dn, fr, few, m2, gs2, u2, ee, g, h)

# what the call starts from
def Entry(+ev: I.Env, +bk: Bool, +pc0: U32, +vs0: Ss.Ws(), +cs: List<&2, Fr.Saved>, +us: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +m0: Mm.Buffers, +gg: List<&2, Maybe<&2, Nat>>, +at: U32, -c: Md.Cfg) -> Data:
  K.P2(Ic.StateInv(I.Env.n(ev), I.Env.top(ev), U32.from_nat(Nat.double(I.Env.top(ev))), m, gs, pg, Md.Max(I.Env.most(ev)), us, Con{Fr.Saved{pc0, bk, vs0}, cs}, False{}, m0, I.Env.most(ev)),
    Aw.At(c, m0, U32.add(at, 1), U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, cs), I.Env.top(ev), False{})), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, cs), I.Env.top(ev), False{})), U32.from_nat(1n+List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(I.Env.top(ev))), 4294967295, gg, I.Env.xs(ev), I.Env.qs(ev)))

def goes(+nr: Ck.Rule, +b: Bool, +p: Nat, +ev: I.Env, +bk: Bool, +pc0: U32, +vs0: Ss.Ws(), +cs: List<&2, Fr.Saved>, +us: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +m0: Mm.Buffers, +gg: List<&2, Maybe<&2, Nat>>, +bound: Nat, +c: Md.Cfg, +at: U32, +to: U32, +kc: U32, +e: Bm.Entry, +ly: Li.Le(Bd.Most(I.Env.fs(ev)), bound), +dn: Kq.Done(m0), +mk: {Ck.Marked(nr, Nt.Fn.rt{11n}) == True{} : Bool}, +rn: Iq.Runs(I.Env.fs(ev)), +kn: Known(nr, b, ev, bk, pc0, vs0, cs, us, m0, at, to, kc),
  +my: Mr.May(nr, Wa.Num(b), us, m, gs, pg, Md.Max(I.Env.most(ev))), +he: {Bm.Fn.entry(Nt.Fn.rt{Wa.Num(b)}, us, Mr.St(m, gs, pg, Md.Max(I.Env.most(ev)), Nil{})) == Some{e} : Maybe<&2, Bm.Entry>}, +pl: Re.Place.at(I.Env.n(ev), Wa.Fun(b), at), +cap: Ft.Cap(Gc.Pages.most(), Lf.Words(pg)),
  l: Hp.Ex(Nat, k => K.P2(Li.Le(k, Bm.Many(Lf.Words(pg))), Lf.Left(Wa.Fun(b), k, us, Mr.St(m, gs, pg, Md.Max(I.Env.most(ev)), Nil{}), e))), h: Entry(ev, bk, pc0, vs0, cs, us, m, gs, pg, m0, gg, at, c)) -> Out(nr, b, p, ev, bk, pc0, vs0, cs, us, m, gs, pg, m0, gg, bound, c):
  (+k, (+lk, +lf)) = l
  (+si, +ah) = h
  done.at(nr, b, p, ev, bk, pc0, vs0, cs, us, m, gs, pg, m0, gg, bound, c, at, kc, e, U32.to_nat(1073741824), k, dn, frames(nr, b, ev, bk, pc0, vs0, cs, us, m0, at, to, kc, kn),
    +z => +lz => K.le.trans(Nat.add(Lo1.Cost(U32.to_nat(1073741824), Lo1.Bound(b, pg, I.Env.fs(ev)), k, z), 2n), Bd.Most(I.Env.fs(ev)), bound, Bd.cost.most(b, pg, I.Env.fs(ev), k, z, cap, rn, lk, lz), ly),
    ends(b, nr, p, us, m, gs, pg, Md.Max(I.Env.most(ev)), I.Env.fs(ev), rn, marked(b, nr, mk), e, my, he),
    Ru.run(nr, b, I.Env.at(ev, Wa.Fun(b)), Fr.Saved{pc0, bk, vs0}, cs, pg, at, kc, m0, e, U32.to_nat(1073741824), {==}, Bd.lit.up(0, 1073741824, {==}), to, k, gg, c, dn, us, m, gs, lf, my,
      placed(nr, b, ev, bk, pc0, vs0, cs, us, m0, at, to, kc, pg, cap, Ma0.len.is(b, k, us, m, gs, pg, Md.Max(I.Env.most(ev)), e, lf), kn),
      (False{}, (at, (pl, (si.in(ev, Wa.Fun(b), Con{Fr.Saved{pc0, bk, vs0}, cs}, False{}, us, m, gs, pg, m0, si), ah))))))

def entry(+nr: Ck.Rule, +b: Bool, +p: Nat, +ev: I.Env, +bk: Bool, +pc0: U32, +vs0: Ss.Ws(), +cs: List<&2, Fr.Saved>, +us: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +m0: Mm.Buffers, +gg: List<&2, Maybe<&2, Nat>>, +bound: Nat, +c: Md.Cfg, +at: U32, +to: U32, +kc: U32, +ly: Li.Le(Bd.Most(I.Env.fs(ev)), bound), +dn: Kq.Done(m0), +mk: {Ck.Marked(nr, Nt.Fn.rt{11n}) == True{} : Bool}, +rn: Iq.Runs(I.Env.fs(ev)), +kn: Known(nr, b, ev, bk, pc0, vs0, cs, us, m0, at, to, kc), +pl: Re.Place.at(I.Env.n(ev), Wa.Fun(b), at),
  +h: Entry(ev, bk, pc0, vs0, cs, us, m, gs, pg, m0, gg, at, c), me: Maybe<&2, Bm.Entry>, ok: Bool, he: {Bm.Fn.entry(Nt.Fn.rt{Wa.Num(b)}, us, Mr.St(m, gs, pg, Md.Max(I.Env.most(ev)), Nil{})) == me : Maybe<&2, Bm.Entry>}, hk: {Ck.Spots.ok(nr, Bm.Fn.writes(Nt.Fn.rt{Wa.Num(b)}, us, Mr.St(m, gs, pg, Md.Max(I.Env.most(ev)), Nil{}))) == ok : Bool}) -> Out(nr, b, p, ev, bk, pc0, vs0, cs, us, m, gs, pg, m0, gg, bound, c):
  match me ok he hk:
    case None{} +o0 he0 hk0:
      Inl{wrong(nr, p, Wa.Num(b), Qt.Body(b), us, Mr.St(m, gs, pg, Md.Max(I.Env.most(ev)), Nil{}), I.Env.fs(ev), marked(b, nr, mk), None{}, o0, he0, hk0, Inl{{==}})}
    case Some{+e0} False{} he0 hk0:
      Inl{wrong(nr, p, Wa.Num(b), Qt.Body(b), us, Mr.St(m, gs, pg, Md.Max(I.Env.most(ev)), Nil{}), I.Env.fs(ev), marked(b, nr, mk), Some{e0}, False{}, he0, hk0, Inr{{==}})}
    case Some{+e0} True{} +he0 +hk0:
      goes(nr, b, p, ev, bk, pc0, vs0, cs, us, m, gs, pg, m0, gg, bound, c, at, to, kc, e0, ly, dn, mk, rn, kn, hk0, he0, pl, cap.of(ev, Con{Fr.Saved{pc0, bk, vs0}, cs}, False{}, us, m, gs, pg, m0, K.p2.fst(Ic.StateInv(I.Env.n(ev), I.Env.top(ev), U32.from_nat(Nat.double(I.Env.top(ev))), m, gs, pg, Md.Max(I.Env.most(ev)), us, Con{Fr.Saved{pc0, bk, vs0}, cs}, False{}, m0, I.Env.most(ev)), Aw.At(c, m0, U32.add(at, 1), U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, cs), I.Env.top(ev), False{})), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, cs), I.Env.top(ev), False{})), U32.from_nat(1n+List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(I.Env.top(ev))), 4294967295, gg, I.Env.xs(ev), I.Env.qs(ev)), h)),
        left(b, us, m, gs, pg, Md.Max(I.Env.most(ev)), e0, he0), h)

def start(+nr: Ck.Rule, +b: Bool, +p: Nat, +ev: I.Env, +bk: Bool, +pc0: U32, +vs0: Ss.Ws(), +cs: List<&2, Fr.Saved>, +us: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +m0: Mm.Buffers, +gg: List<&2, Maybe<&2, Nat>>, +bound: Nat, +c: Md.Cfg, +at: U32, +to: U32, +kc: U32, +ly: Li.Le(Bd.Most(I.Env.fs(ev)), bound), q: K.P2(Kq.Done(m0), Iq.Ask(nr, I.Env.fs(ev))), +kn: Known(nr, b, ev, bk, pc0, vs0, cs, us, m0, at, to, kc), +pl: Re.Place.at(I.Env.n(ev), Wa.Fun(b), at),
  +h: Entry(ev, bk, pc0, vs0, cs, us, m, gs, pg, m0, gg, at, c)) -> Out(nr, b, p, ev, bk, pc0, vs0, cs, us, m, gs, pg, m0, gg, bound, c):
  (+dn, (+mk, +rn)) = q
  entry(nr, b, p, ev, bk, pc0, vs0, cs, us, m, gs, pg, m0, gg, bound, c, at, to, kc, ly, dn, mk, rn, kn, pl, h, Bm.Fn.entry(Nt.Fn.rt{Wa.Num(b)}, us, Mr.St(m, gs, pg, Md.Max(I.Env.most(ev)), Nil{})), Ck.Spots.ok(nr, Bm.Fn.writes(Nt.Fn.rt{Wa.Num(b)}, us, Mr.St(m, gs, pg, Md.Max(I.Env.most(ev)), Nil{}))), {==}, {==})

# The form that the ruled link asks for
# -------------------------------------

def which(u: Nat) -> Gc.Alt(Hp.Ex(Bool, b => {u == Wa.Num(b) : Nat}), {Ly.Fn.is_bulk(Nt.Fn.rt{u}) == False{} : Bool}):
  match u:
    case 0n:
      Inr{{==}}
    case 1n:
      Inr{{==}}
    case 2n:
      Inr{{==}}
    case 3n:
      Inr{{==}}
    case 4n:
      Inr{{==}}
    case 5n:
      Inr{{==}}
    case 6n:
      Inr{{==}}
    case 7n:
      Inr{{==}}
    case 8n:
      Inr{{==}}
    case 9n:
      Inr{{==}}
    case 10n:
      Inr{{==}}
    case 11n:
      Inl{(True{}, {==})}
    case 12n:
      Inl{(False{}, {==})}
    case 13n+k:
      Inr{{==}}

def body.by(+fs: List<&2, Nt.Fun>, +g: Nt.Fn, +f0: Nt.Fn, +ar: Nat, +body: Nt.Ins, +d: Nt.Fun, a: {Nt.Fun.find(fs, g) == Some{Nt.Fun{f0, ar, body}} : Maybe<&2, Nt.Fun>}, c: {Nt.Fun.find(fs, g) == Some{d} : Maybe<&2, Nt.Fun>}) -> {body == Gd.Fun.body(d) : Nt.Ins}:
  Equal.cong(Nt.Fun, Nt.Ins, z => Gd.Fun.body(z), Nt.Fun{f0, ar, body}, d, K.some.inj(Nt.Fun, Nt.Fun{f0, ar, body}, d, Equal.trans(Maybe<&2, Nt.Fun>, Some{Nt.Fun{f0, ar, body}}, Nt.Fun.find(fs, g), Some{d}, Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, g), Some{Nt.Fun{f0, ar, body}}, a), c)))

def body.is(b: Bool, +fs: List<&2, Nt.Fun>, +f0: Nt.Fn, +ar: Nat, +body: Nt.Ins, rn: Iq.Runs(fs), h: {Nt.Fun.find(fs, Nt.Fn.rt{Wa.Num(b)}) == Some{Nt.Fun{f0, ar, body}} : Maybe<&2, Nt.Fun>}) -> {body == Qt.Body(b) : Nt.Ins}:
  match b rn h:
    case True{} Tuple{_, Tuple{s, _}} h0:
      body.by(fs, Nt.Fn.rt{11n}, f0, ar, body, Rt.Fun.scan(), h0, s)
    case False{} Tuple{_, Tuple{_, s}} h0:
      body.by(fs, Nt.Fn.rt{12n}, f0, ar, body, Nt.Fun{Nt.Fn.rt{12n}, 2n, Rl.Slide.code()}, h0, s)

def runs.of(+nr: Ck.Rule, +ev: I.Env, +cl: I.Cal, +m: Mm.Buffers, +d: Nat, h: Iq.EnvOk(nr, ev, cl, m, d)) -> K.P2(Kq.Done(m), Iq.Ask(nr, I.Env.fs(ev))):
  (_, (a, (b, _))) = h
  (a, b)

def runs.in(+nr: Ck.Rule, +fs: List<&2, Nt.Fun>, +m: Mm.Buffers, h: K.P2(Kq.Done(m), Iq.Ask(nr, fs))) -> Iq.Runs(fs):
  (_, (_, r)) = h
  r

def mark.at(+nr: Ck.Rule, +hp: Nat, +p: Nat, +ev: I.Env, +cs: List<&2, Fr.Saved>, +bank: Bool, +vs: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +c: Md.Cfg, +gg: List<&2, Maybe<&2, Nat>>, +b: Bool, +ly: Li.Le(Bd.Most(I.Env.fs(ev)), hp), +us: Ss.Ws(), +body: Nt.Ins, +at: U32, +to: U32, +pc0: U32, +m0: Mm.Buffers, +kc: U32, +e: {body == Qt.Body(b) : Nt.Ins}, +pl: Re.Place.at(I.Env.n(ev), Wa.Fun(b), at), +ld: Ly.Lead(Wa.Fun(b), m0, at, to),
  +eo: Iq.EnvOk(nr, ev, I.Cal{bank, pc0, vs, cs}, m0, Ma0.Depth(ev, b)), +co: I.CodeOk(I.Env.at(ev, Wa.Fun(b)), body, Cd.Out{0, Nv.Wds.length(us), Nil{}}, us, m0, U32.add(to, 1), kc, Ma0.Depth(ev, b)), +h: Entry(ev, bank, pc0, vs, cs, us, m, gs, pg, m0, gg, at, c)) ->
  Iq.MarkOut(nr, Iq.CalBound(hp, p, I.Env.fs(ev)), p, ev, I.Cal{bank, pc0, vs, cs}, Wa.Num(b), body, us, I.St{m, gs, pg}, I.Mch{c, m0, gg}):
  +co2 = {(%e : I.CodeOk(I.Env.at(ev, Wa.Fun(b)), _, Cd.Out{0, Nv.Wds.length(us), Nil{}}, us, m0, U32.add(to, 1), kc, Ma0.Depth(ev, b)); co) : I.CodeOk(I.Env.at(ev, Wa.Fun(b)), Qt.Body(b), Cd.Out{0, Nv.Wds.length(us), Nil{}}, us, m0, U32.add(to, 1), kc, Ma0.Depth(ev, b))}
  %Equal.sym(Nt.Ins, body, Qt.Body(b), e) : Iq.MarkOut(nr, Iq.CalBound(hp, p, I.Env.fs(ev)), p, ev, I.Cal{bank, pc0, vs, cs}, Wa.Num(b), _, us, I.St{m, gs, pg}, I.Mch{c, m0, gg})
  start(nr, b, p, ev, bank, pc0, vs, cs, us, m, gs, pg, m0, gg, Iq.CalBound(hp, p, I.Env.fs(ev)), c, at, to, kc,
    K.le.trans(Bd.Most(I.Env.fs(ev)), hp, Iq.CalBound(hp, p, I.Env.fs(ev)), ly, K.le.right(I.MaxFunBound.go(I.Env.fs(ev), Iq.BoundPrev(hp, p, I.Env.fs(ev))), hp)),
    runs.of(nr, ev, I.Cal{bank, pc0, vs, cs}, m0, Ma0.Depth(ev, b), eo), ((pl, ld), (eo, co2)), pl, h)

# GoMark of ../../Link/proofs/ruled_ins.bend and of ../../Link/proofs/ruled_ins_hop.bend: ss are the frames under the one of the caller
def Go(+nr: Ck.Rule, +hp: Nat, +p: Nat, +ev: I.Env, +ss: List<&2, Fr.Saved>, +bank: Bool, +vs: Ss.Ws(), +st: I.St, +mc: I.Mch, +u: Nat) -> Type:
  {Ly.Fn.is_bulk(Nt.Fn.rt{u}) == True{} : Bool} -> @+us: Ss.Ws() -> @+body: Nt.Ins -> @+at: U32 -> @+to: U32 -> @+pc0: U32 -> @+k1: Nat -> @+m0: Mm.Buffers -> @+kc: U32 -> @+f0: Nt.Fn -> @+ar: Nat ->
    {Nt.Fun.find(I.Env.fs(ev), Nt.Fn.rt{u}) == Some{Nt.Fun{f0, ar, body}} : Maybe<&2, Nt.Fun>} -> Re.Place.at(I.Env.n(ev), Nt.Fn.rt{u}, at) -> Ly.Lead(Nt.Fn.rt{u}, m0, at, to) ->
    Iq.EnvOk(nr, ev, I.Cal{bank, pc0, vs, ss}, m0, Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev))) ->
    I.CodeOk(I.Env.at(ev, Nt.Fn.rt{u}), body, Cd.Out{0, Nv.Wds.length(us), Nil{}}, us, m0, U32.add(to, 1), kc, Nt.Fn.depth(Nt.Fn.rt{u}, I.Env.ds(ev))) ->
    I.SI(ev, I.Cal{bank, pc0, vs, ss}, False{}, us, st, m0) ->
    I.AtF(ev, I.Cal{bank, pc0, vs, ss}, False{}, Iq.Mch.step0(nr, mc, ev, k1, m0), U32.add(at, 1)) ->
    Iq.MarkOut(nr, Iq.CalBound(hp, p, I.Env.fs(ev)), p, ev, I.Cal{bank, pc0, vs, ss}, u, body, us, st, Iq.Mch.step0(nr, mc, ev, k1, m0))

def mark.b(+nr: Ck.Rule, +hp: Nat, +p: Nat, +ev: I.Env, +ss: List<&2, Fr.Saved>, +bank: Bool, +vs: Ss.Ws(), st: I.St, mc: I.Mch, +b: Bool, +ly: Li.Le(Bd.Most(I.Env.fs(ev)), hp)) -> Go(nr, hp, p, ev, ss, bank, vs, st, mc, Wa.Num(b)):
  match st mc:
    case I.St{+m, +gs, +pg} I.Mch{+c, +m9, +gg}:
      eb => +us => +body => +at => +to => +pc0 => +k1 => +m0 => +kc => +f0 => +ar => hf => +pl => +ld => +eo => +co => +si => +ah =>
        mark.at(nr, hp, p, ev, ss, bank, vs, m, gs, pg, Qr.Steps(Iq.Host(nr), k1, c, I.Env.most(ev)), gg, b, ly, us, body, at, to, pc0, m0, kc, body.is(b, I.Env.fs(ev), f0, ar, body, runs.in(nr, I.Env.fs(ev), m0, runs.of(nr, ev, I.Cal{bank, pc0, vs, ss}, m0, Ma0.Depth(ev, b), eo)), hf), pl, ld, eo, co, (si, ah))

def mark.of(+nr: Ck.Rule, +hp: Nat, +p: Nat, +ev: I.Env, +ss: List<&2, Fr.Saved>, +bank: Bool, +vs: Ss.Ws(), +st: I.St, +mc: I.Mch, +u: Nat, +ly: Li.Le(Bd.Most(I.Env.fs(ev)), hp), h: Hp.Ex(Bool, b => {u == Wa.Num(b) : Nat})) -> Go(nr, hp, p, ev, ss, bank, vs, st, mc, u):
  (+b, +e) = h
  %Equal.sym(Nat, u, Wa.Num(b), e) : Go(nr, hp, p, ev, ss, bank, vs, st, mc, _)
  mark.b(nr, hp, p, ev, ss, bank, vs, st, mc, b, ly)

def mark.or(+nr: Ck.Rule, +hp: Nat, +p: Nat, +ev: I.Env, +ss: List<&2, Fr.Saved>, +bank: Bool, +vs: Ss.Ws(), +st: I.St, +mc: I.Mch, +u: Nat, +ly: Li.Le(Bd.Most(I.Env.fs(ev)), hp), h: Gc.Alt(Hp.Ex(Bool, b => {u == Wa.Num(b) : Nat}), {Ly.Fn.is_bulk(Nt.Fn.rt{u}) == False{} : Bool})) -> Go(nr, hp, p, ev, ss, bank, vs, st, mc, u):
  match h:
    case Inl{a}:
      mark.of(nr, hp, p, ev, ss, bank, vs, st, mc, u, ly, a)
    case Inr{n}:
      +eb => +us => +body => +at => +to => +pc0 => +k1 => +m0 => +kc => +f0 => +ar => hf => +pl => +ld => +eo => +co => +si => +ah =>
        K.ft(Iq.MarkOut(nr, Iq.CalBound(hp, p, I.Env.fs(ev)), p, ev, I.Cal{bank, pc0, vs, ss}, u, body, us, st, Iq.Mch.step0(nr, mc, ev, k1, m0)), Equal.trans(Bool, True{}, Ly.Fn.is_bulk(Nt.Fn.rt{u}), False{}, Equal.sym(Bool, Ly.Fn.is_bulk(Nt.Fn.rt{u}), True{}, eb), n))

# LEMMA: hp bounds the steps of a marked call
def mark(+nr: Ck.Rule, +hp: Nat, +p: Nat, +ev: I.Env, +ss: List<&2, Fr.Saved>, +bank: Bool, +vs: Ss.Ws(), +st: I.St, +mc: I.Mch, +u: Nat, +ly: Li.Le(Bd.Most(I.Env.fs(ev)), hp)) -> Go(nr, hp, p, ev, ss, bank, vs, st, mc, u):
  mark.or(nr, hp, p, ev, ss, bank, vs, st, mc, u, ly, which(u))
