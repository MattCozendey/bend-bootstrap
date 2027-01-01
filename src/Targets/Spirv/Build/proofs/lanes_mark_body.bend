import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/bulk_mark.bend as Bm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../Link/proofs/scan_state.bend as Ss
import ../../Link/proofs/ruled_ins.bend as Iq
import ./lanes_bulk_left.bend as Lf
import ./lanes_mark_rounds.bend as Mr
import ../../../../Compiler/Native/proofs/hop.bend as Ho
import ../../../../Compiler/Native/proofs/checked_hop.bend as Hoc
import ./lanes_mark_model.bend as Mo
import ./lanes_mark_walk.bend as Wa
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/lane.bend as L
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/rule.bend as Sure
import ../../Link/proofs/grow.bend as Gw
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_hop.bend as H
import ../../Link/proofs/ruled_keep.bend as Kq
import ../../Link/proofs/ruled_ins_hop.bend as Hq
import ./lanes_mark_quit.bend as Qt
import ../../../../Compiler/Native/proofs/tagged_hop.bend as Tg

# One round of the plain code of a marked call, on the machine
# ============================================================
#
# LEMMA ran: what the run of the body (ruled_ins_hop.bend) leaves, by the rounds of ./lanes_mark_rounds.bend: the machine comes to the mark again, with less to do, or it is before the return of 0.

def On(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +cl: H.Cal, +k: Nat, +pg: Nat, +e: Bm.Entry, +v: Mm.Buffers, +gg: List<&2, Maybe<&2, Nat>>, -c: Md.Cfg) -> Data:
  Sigma<&2, &2, Ss.Ws(), us => Sigma<&2, &2, Ss.Ws(), m => Sigma<&2, &2, Ss.Ws(), gs => Sigma<&2, &2, Nat, k2 =>
    K.P2(K.P2(Li.Le(1n+k2, k), K.P2(Lf.Left(Nt.Fn.rt{Wa.Num(b)}, k2, us, Mr.St(m, gs, pg, Md.Max(I.Env.most(ev)), Nil{}), e), Mr.May(nr, Wa.Num(b), us, m, gs, pg, Md.Max(I.Env.most(ev))))), H.Comes(Nt.Fn.rt{Wa.Num(b)}, us, ev, cl, I.St{m, gs, pg}, v, gg, c))>>>>

def End(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +cl: H.Cal, +k: Nat, +pg: Nat, +e: Bm.Entry, +v: Mm.Buffers, +gg: List<&2, Maybe<&2, Nat>>, -c: Md.Cfg) -> Data:
  Sigma<&2, &2, Ss.Ws(), us => Sigma<&2, &2, Ss.Ws(), m => Sigma<&2, &2, Ss.Ws(), gs => Sigma<&2, &2, Nat, pe =>
    K.P2({e == Bm.Entry{us, Mr.St(m, gs, pe, Md.Max(I.Env.most(ev)), Nil{})} : Bm.Entry}, Hq.Before(nr, Nt.Wd.num{0n}, ev, cl, I.St{m, gs, pg}, v, gg, c))>>>>

def Out(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +cl: H.Cal, +k: Nat, +pg: Nat, +e: Bm.Entry, +v: Mm.Buffers, +gg: List<&2, Maybe<&2, Nat>>, -c: Md.Cfg) -> Data:
  Either<&2, &2, On(nr, b, ev, cl, k, pg, e, v, gg, c), End(nr, b, ev, cl, k, pg, e, v, gg, c)>

def Ran(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +cl: H.Cal, +k: Nat, +pg: Nat, +e: Bm.Entry, +bound: Nat, +mc: I.Mch) -> Data:
  Sigma<&2, &2, Nat, j => Sigma<&2, &2, Mm.Buffers, v => Sigma<&2, &2, List<&2, Maybe<&2, Nat>>, gg =>
    K.P2(L.Le(j, bound), K.P2(Gw.GrantsKept(I.Mch.gs(mc), gg), K.P2(Kq.Same3(I.Mch.m(mc), v), Out(nr, b, ev, cl, k, pg, e, v, gg, Sure.Steps(Iq.Host(nr), j, I.Mch.cfg(mc), I.Env.most(ev))))))>>>

def Is.ret(r: Nt.Res) -> Bool:
  match r:
    case Nt.Res.ret{_, _}:
      True{}
    case _:
      False{}

# where the machine is, by the result of the run
def At(+nr: Ck.Rule, r: Nt.Res, +ev: I.Env, +cl: H.Cal, +v: Mm.Buffers, +gg: List<&2, Maybe<&2, Nat>>, -c: Md.Cfg) -> Data:
  match r:
    case Nt.Res.ret{+w, Nt.State{+m, +gs, +pg, _, _}}:
      Hq.Lands(nr, w, ev, cl, I.St{m, gs, pg}, v, gg, c)
    case _:
      Unit

def no.end(+nr: Ck.Rule, +u: Nat, +k: Nat, +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +e: Bm.Entry, +q: Nat, +r: Nt.Res, -G: Type, +x: {Is.ret(r) == False{} : Bool}, h: Mr.Round(nr, u, k, pg, max, oks, e, q, r)) -> G:
  match h:
    case Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+er, _}}}}}}:
      K.ft(G, (%er : {Is.ret(_) == False{} : Bool}; x))
    case Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+er, _}}}}}}:
      K.ft(G, (%er : {Is.ret(_) == False{} : Bool}; x))

def not.ret(+r: Nt.Res, +x: Nt.Res, e: {r == x : Nt.Res}, +f: {Is.ret(x) == False{} : Bool}) -> {Is.ret(r) == False{} : Bool}:
  %Equal.sym(Nt.Res, r, x, e) : {Is.ret(_) == False{} : Bool}
  f

def out(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +cl: H.Cal, +k: Nat, +pg: Nat, +e: Bm.Entry, +oks: List<&2, Bool>, +q: Nat, +r: Nt.Res, +v: Mm.Buffers, +gg: List<&2, Maybe<&2, Nat>>, -c: Md.Cfg, +th: At(nr, r, ev, cl, v, gg, c), h: Mr.Round(nr, Wa.Num(b), k, pg, Md.Max(I.Env.most(ev)), oks, e, q, r)) -> Out(nr, b, ev, cl, k, pg, e, v, gg, c):
  match h:
    case Inl{Tuple{+us, Tuple{+m, Tuple{+gs, Tuple{+k2, Tuple{+er, Tuple{+le, Tuple{+lf, +my}}}}}}}}:
      Inl{(us, (m, (gs, (k2, ((le, (lf, my)), (%er : At(nr, _, ev, cl, v, gg, c); th))))))}
    case Inr{Tuple{+us, Tuple{+m, Tuple{+gs, Tuple{+pe, Tuple{+er, +ee}}}}}}:
      Inr{(us, (m, (gs, (pe, (ee, (%er : At(nr, _, ev, cl, v, gg, c); th))))))}

def at.bare(+nr: Ck.Rule, w: Nt.Wd, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +ev: I.Env, +cl: H.Cal, +v: Mm.Buffers, +gg: List<&2, Maybe<&2, Nat>>, -c: Md.Cfg, +x: Nat, +o: List<&2, Bool>, h: Hq.Lands(nr, Hq.Bare(w), ev, cl, I.St{m, gs, pg}, v, gg, c)) -> At(nr, Tg.Plain(Nt.Res.ret{w, Nt.State{m, gs, pg, x, o}}), ev, cl, v, gg, c):
  match w:
    case Nt.Wd.flat{_, _}:
      h
    case Nt.Wd.ptr{_, _, _, _}:
      h
    case Nt.Wd.ctor{_}:
      h
    case Nt.Wd.odd{_}:
      h
    case Nt.Wd.lab{_}:
      h
    case Nt.Wd.rfl{}:
      h
    case Nt.Wd.opq{}:
      h
    case Nt.Wd.nil{}:
      h
    case Nt.Wd.nat{_}:
      h
    case Nt.Wd.word{_, _}:
      h
    case Nt.Wd.u32{_}:
      h
    case Nt.Wd.fun{_}:
      h
    case Nt.Wd.exp{_}:
      h
    case Nt.Wd.none{}:
      h
    case Nt.Wd.hdr{_, _}:
      h
    case Nt.Wd.fwd{_}:
      h
    case Nt.Wd.adr{_}:
      h
    case Nt.Wd.num{_}:
      h
    case Nt.Wd.arr{_, _, _, _}:
      h
    case Nt.Wd.slot{_, _}:
      h
    case Nt.Wd.raw{_}:
      h

def plain.eq(+nr: Ck.Rule, +n: Nat, +b: Bool, +us: Ss.Ws(), +st: I.St, +ev: I.Env, +oks: List<&2, Bool>, +x: Nt.Res, e: {Hq.TagRun(nr, n, Qt.Body(b), us, st, ev, oks) == x : Nt.Res}) ->
  {Hoc.run(nr, n, Qt.Body(b), us, I.St.nt(st, ev, oks), I.Env.fs(ev)) == Tg.Plain(x) : Nt.Res}:
  Equal.trans(Nt.Res, Hoc.run(nr, n, Qt.Body(b), us, I.St.nt(st, ev, oks), I.Env.fs(ev)), Tg.Plain(Hq.TagRun(nr, n, Qt.Body(b), us, st, ev, oks)), Tg.Plain(x), Tg.plain(nr, n, Qt.Body(b), us, I.St.nt(st, ev, oks), I.Env.fs(ev)),
    Equal.cong(Nt.Res, Nt.Res, r => Tg.Plain(r), Hq.TagRun(nr, n, Qt.Body(b), us, st, ev, oks), x, e))

# LEMMA
def ran(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +cl: H.Cal, +k: Nat, +pg: Nat, +e: Bm.Entry, +bound: Nat, +r: Nat, +us: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +mc: I.Mch,
  rd: @+oks: List<&2, Bool> -> Mr.Round(nr, Wa.Num(b), k, pg, Md.Max(I.Env.most(ev)), oks, e, 2n+r, Hoc.run(nr, 3n+r, Qt.Body(b), us, Mr.St(m, gs, pg, Md.Max(I.Env.most(ev)), oks), I.Env.fs(ev))), +lo: {Hq.Low.is(cl) == False{} : Bool},
  h: Hq.ExecOut(nr, bound, 3n+r, ev, cl, Qt.Body(b), us, I.St{m, gs, pg}, mc)) -> Ran(nr, b, ev, cl, k, pg, e, bound, mc):
  match h:
    case Tuple{+oks, Inl{Tuple{_, +ew}}}:
      no.end(nr, Wa.Num(b), k, pg, Md.Max(I.Env.most(ev)), oks, e, 2n+r, Hoc.run(nr, 3n+r, Qt.Body(b), us, Mr.St(m, gs, pg, Md.Max(I.Env.most(ev)), oks), I.Env.fs(ev)), Ran(nr, b, ev, cl, k, pg, e, bound, mc), not.ret(Hoc.run(nr, 3n+r, Qt.Body(b), us, Mr.St(m, gs, pg, Md.Max(I.Env.most(ev)), oks), I.Env.fs(ev)), Nt.Res.wrong{}, plain.eq(nr, 3n+r, b, us, I.St{m, gs, pg}, ev, oks, Nt.Res.wrong{}, ew), {==}), rd(oks))
    case Tuple{+oks, Inr{Inl{Tuple{_, +ew}}}}:
      no.end(nr, Wa.Num(b), k, pg, Md.Max(I.Env.most(ev)), oks, e, 2n+r, Hoc.run(nr, 3n+r, Qt.Body(b), us, Mr.St(m, gs, pg, Md.Max(I.Env.most(ev)), oks), I.Env.fs(ev)), Ran(nr, b, ev, cl, k, pg, e, bound, mc), not.ret(Hoc.run(nr, 3n+r, Qt.Body(b), us, Mr.St(m, gs, pg, Md.Max(I.Env.most(ev)), oks), I.Env.fs(ev)), Nt.Res.more{}, plain.eq(nr, 3n+r, b, us, I.St{m, gs, pg}, ev, oks, Nt.Res.more{}, ew), {==}), rd(oks))
    case Tuple{+oks, Inr{Inr{Inl{Tuple{_, Tuple{+ew, _}}}}}}:
      no.end(nr, Wa.Num(b), k, pg, Md.Max(I.Env.most(ev)), oks, e, 2n+r, Hoc.run(nr, 3n+r, Qt.Body(b), us, Mr.St(m, gs, pg, Md.Max(I.Env.most(ev)), oks), I.Env.fs(ev)), Ran(nr, b, ev, cl, k, pg, e, bound, mc), not.ret(Hoc.run(nr, 3n+r, Qt.Body(b), us, Mr.St(m, gs, pg, Md.Max(I.Env.most(ev)), oks), I.Env.fs(ev)), Nt.Res.trap{}, plain.eq(nr, 3n+r, b, us, I.St{m, gs, pg}, ev, oks, Nt.Res.trap{}, ew), {==}), rd(oks))
    case Tuple{+oks, Inr{Inr{Inr{Tuple{+w, Tuple{+m2, Tuple{+g2, Tuple{+p2, Tuple{+j, Tuple{+v, Tuple{+gg, Tuple{Tuple{+hk, Tuple{+hg, Tuple{_, Tuple{+s3, Tuple{_, +th}}}}}, er}}}}}}}}}}}}:
      +ok2 = List.append(&2, Bool, oks, Nil{})
      +e2 = plain.eq(nr, 3n+r, b, us, I.St{m, gs, pg}, ev, ok2, Nt.Res.ret{w, Nt.State{m2, g2, p2, Md.Max(I.Env.most(ev)), Nil{}}}, er(Nil{}))
      (j, (v, (gg, (hk, (hg, (s3, out(nr, b, ev, cl, k, pg, e, ok2, 2n+r, Hoc.run(nr, 3n+r, Qt.Body(b), us, Mr.St(m, gs, pg, Md.Max(I.Env.most(ev)), ok2), I.Env.fs(ev)), v, gg, Sure.Steps(Iq.Host(nr), j, I.Mch.cfg(mc), I.Env.most(ev)),
        (%Equal.sym(Nt.Res, Hoc.run(nr, 3n+r, Qt.Body(b), us, Mr.St(m, gs, pg, Md.Max(I.Env.most(ev)), ok2), I.Env.fs(ev)), Tg.Plain(Nt.Res.ret{w, Nt.State{m2, g2, p2, Md.Max(I.Env.most(ev)), Nil{}}}), e2) : At(nr, _, ev, cl, v, gg, Sure.Steps(Iq.Host(nr), j, I.Mch.cfg(mc), I.Env.most(ev)));
          at.bare(nr, w, m2, g2, p2, ev, cl, v, gg, Sure.Steps(Iq.Host(nr), j, I.Mch.cfg(mc), I.Env.most(ev)), Md.Max(I.Env.most(ev)), Nil{}, Hq.deep(nr, w, ev, cl, I.St{m2, g2, p2}, v, gg, j, I.Mch.cfg(mc), lo, th))), rd(ok2))))))))
