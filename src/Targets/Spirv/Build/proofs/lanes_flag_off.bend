# A lane says that it gave its task up in the state "off": all but the place where the program goes on stays
# =======================================================================================================
#
# As ./lanes_rest_off_but.bend, for the turn of ./lanes_flag.bend.
#
#   buts     LEMMA

import Base
import ./lanes_sole_rest.bend as Lr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_alone.bend as Alo
import ./lanes_rest_root.bend as Ro
import ./lanes_boots_act.bend as Ac
import ./lanes_pieces.bend as P
import ./lanes_rest_told.bend as Wo
import ./lanes_rest_boards.bend as Bo
import ./lanes_rest_due.bend as Du
import ./lanes_rest_first.bend as Fi
import ./lanes_rest_join.bend as Rj
import ./lanes_rest_real.bend as Rl
import ./lanes_rest_cells_told.bend as Td
import ./lanes_rest_tasks_law.bend as Tw
import ./lanes_rest_walk.bend as Wk
import ./lanes_fewer_state.bend as Fs
import ./lanes_rest_off_but.bend as Ob
import ./lanes_flag.bend as Fw
import ./lanes_flag_deal.bend as Fd
import ./lanes_flag_tasks.bend as Ft
import ./lanes_flag_join.bend as Fj
import ./lanes_flag_others.bend as Fo

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def wants.pick(b: Bool, +own: Maybe<&2, S.Own>, +hd: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, +r: Re.Tasks(), +id: Nat, h: No(S.Nats.has(S.Tasks.wants(Bool.pick(Re.Tasks(), b, Con{S.Task{own, hd, p, es}, r}, r)), id))) -> No(S.Nats.has(S.Tasks.wants(r), id)):
  match b:
    case True{}:
      Ob.nat.right(S.Entries.ids(es), S.Tasks.wants(r), id, Ob.nat.right(S.Point.ids(p), List.append(&2, Nat, S.Entries.ids(es), S.Tasks.wants(r)), id, h))
    case False{}:
      h

def wants(ts: Re.Tasks(), +l: Nat, +id: Nat, h: No(S.Nats.has(S.Tasks.wants(Re.Tasks.but(ts, l)), id))) -> No(S.Nats.has(S.Tasks.wants(Re.Tasks.but(S.Tasks.rest(ts), l)), id)):
  match ts:
    case Nil{}:
      h
    case Con{S.Task{+own, +hd, +p, +es}, +rest}:
      wants.pick(Re.Hand.not(Re.Hand.lanes(hd), l), own, hd, p, es, Re.Tasks.but(rest, l), id, h)

# what the turn gives
def Given(+q: Ss.Fix, +g: N.Prog, +j: Nat, +id0: Nat, +i0: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +r: U32, +a: S.All, +k: U32) -> Data:
  Gc.And(Ob.Turn(g, j, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w), Gc.And(Re.Echo.right(g, 1n+j, ls, S.Tasks.owns(N.All.tasks(a)), u, w), Gc.And(Fj.Right(id0, i0, 1n+j, a), Gc.And(Gc.And(Al.Ids.noted(a, cs), Al.Ids.noted(a, cs2)), Gc.And(Al.Told.new(g, Fw.Rs(id0, i0), cs, cs2, w), Gc.And(Gc.And(Ob.Grew(j, g, q, gone, cs, cs2), Ro.Alone.right(1n+j, g, r, gone, cs, cs2, u)), Gc.And(Ob.Took(gone, k), S.All.once(a))))))))

# LEMMA
def buts(+q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +g: N.Prog, +j: Nat, +id0: Nat, +i0: U32, +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +w0: Nat, +a: S.All, +p: U32, +k: U32, +c: U32, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), gi: Given(q, g, j, id0, i0, ls, gone, cs, cs2, u, w, r, a, k), h: Ob.Buts(q, s, r, e, wd, g, 1n+j, w0, a, cs, u, p, k, c)) -> Ob.Buts(q, s, r, e, wd, g, 1n+j, w0, a, cs2, w, p, k, c):
  match gi h:
    case Tuple{Tuple{+st, +mi}, Tuple{+over, Tuple{Tuple{+h6, Tuple{+no, +wh}}, Tuple{Tuple{+n1, +n2}, Tuple{+tn, Tuple{Tuple{Tuple{+ck, +gl}, +ar}, Tuple{+tk, on}}}}}}} Tuple{Tuple{Tuple{_, Tuple{+re, to}}, _}, Tuple{tsk, Tuple{Tuple{sa, rc}, Tuple{Tuple{+ec, +la}, Tuple{Tuple{rd, Tuple{de, Tuple{+rp, Tuple{+m, +pi}}}}, Tuple{Tuple{Tuple{bk, bq}, ff}, Tuple{Tuple{ep, +rn}, Tuple{ba, lt}}}}}}}}:
      +l = {1n+j : Nat}
      +two = N.Prog.two(g)
      +ts = N.All.tasks(a)
      +sd = S.Said.ids(N.All.said(a))
      +ov2 = Re.right.over(g, l, ls, S.Tasks.owns(N.All.tasks(a)), u, w, over)
      +mb = Rj.boards.miss(ls, mi)
      +pr = Wo.pre(g, l, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w, st, mb)
      +cl = Rj.class(u, two, rn)
      +hv = {((st, mb), (re, (m, (p, (k, (c, ((pi, cl), rp))))))) : Du.Has(g, l, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w, r)}
      +rr = {(h6, (no, wh)) : Fj.Right(id0, i0, l, a)}
      +hl = Rj.number(g, l, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w, st)
      (Ob.cells(g, l, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w, st, re, to, tn, Rj.after(g, l, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w, st)),
        (Ft.tasks(None{}, g, q, s, r, e, wd, l, id0, i0, ls, gone, cs, cs2, u, w, st, S.Tasks.rest(ts), sd, hw, hr, h6, Inr{Ob.owned(S.Tasks.rest(ts), l, Ob.help(a, on))}, hv, re, wants(ts, l, id0, no), mb, tsk),
          (Fj.records(g, l, id0, i0, ls, gone, cs, cs2, u, w, q, s, r, e, wd, a, st, hw, hr, mb, ov2, re, rr, n1, n2, so => Lr.state(N.Turn{g, q, s, r, e, wd}, 1n+l, g, l, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w, e, a, p, k, c, st, re, n1, over, ec, la, so), sa, rc),
            ((Rj.echo(l, g, q, s, r, e, wd, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w, st, ts, sd, hw, hr, mb, re, Fo.works(id0, i0, S.Tasks.owns(ts), h6), ec), Fj.lanes(g, l, id0, i0, ls, gone, cs, cs2, u, w, q, s, r, e, wd, a, m, p, k, c, st, hw, hr, mb, ov2, re, rr, pi, cl, la)),
              ((Bo.read()(g)(q)(s)(r)(e)(wd)(l)(Fw.Rs(id0, i0))(ls)(gone)(cs)(cs2)(u)(w)(st)(mb)(1n+l)(w0)(ts)(K.le.refl(1n+l))(h0)(hr)(rd),
                (Fd.deal.of(g, l, id0, i0, ls, gone, cs, u, w, cs2, ts, q, s, r, e, wd, 1n+l, w0, K.le.refl(1n+l), hw, Fd.behind(g, l, id0, i0, ls, gone, cs, u, w, cs2, ts, pr, h6, st), hr, hv, pr, de),
                  (Ob.reads(j, g, q, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w, ck, st, mi, gl, r, hr, ar, p, k, c, rp), (m, Ob.are(j, g, q, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w, ck, st, mi, gl, m, p, k, c, tk, pi))))),
                (((Ob.known(Nat.sub(l, 1n), g, l, Fw.Rs(id0, i0), ls, gone, cs, u, w, r, e, K.le.trans(1n+Nat.sub(l, 1n), l, 64n, K.sub.le(j, 0n), Bo.less(l, hl)), hr, pr, bk), Bo.quiet(g, l, Fw.Rs(id0, i0), ls, gone, cs, u, w, 0n, r, U32.inc(e), {==}, hr, pr, bq)), Bo.firsts()(g)(l)(Fw.Rs(id0, i0))(ls)(gone)(cs)(cs2)(u)(w)(st)(mb)(r)(U32.inc(e))(wd)(0)(0)(0)(0)(hr)(ff)),
                  ((Rj.link(g, l, Fw.Rs(id0, i0), ls, gone, cs, cs2, u, w, st, mi, G.At.epoch(), U32.inc(e), {==}, ep), Fi.root()(g)(l)(Fw.Rs(id0, i0))(ls)(gone)(cs)(cs2)(u)(w)(st)(mi)(rn)), (Bo.banks()(g)(l)(Fw.Rs(id0, i0))(ls)(gone)(cs)(cs2)(u)(w)(st)(mb)(r)(l)(wd)(ba), lt))))))))
