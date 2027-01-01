# The first lane away waits for a record: how its pass lands
# ==========================================================
#
# us, ds: the variables and the memory behind the first half of Work.start. Without a value the lane looks at its place, and it rests or goes back. With one it is at work, and the pass ends as in ./lanes_away_done.bend.

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/leave_end_text.bend as Y
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/park_look_text.bend as Lk
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/work_away.bend as Wa
import ../../Machine/proofs/work_away_end.bend as Ae
import ../../Machine/proofs/work_away_left.bend as Lf
import ../../Machine/proofs/work_away_pass.bend as Ap
import ../../Machine/proofs/work_over.bend as Wo
import ../../Machine/proofs/work_over_text.bend as P
import ../../Machine/proofs/work_start.bend as Ws
import ../../Machine/proofs/work_start_text.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_away_done.bend as Dn
import ./lanes_away_ends.bend as En
import ./lanes_away_homes.bend as Ho
import ./lanes_away_leave_end.bend as Ld
import ./lanes_away_left_ran.bend as Lr
import ./lanes_away_middle.bend as Am
import ./lanes_away_needs.bend as Ne
import ./lanes_away_onward.bend as On
import ./lanes_away_over.bend as Av
import ./lanes_away_rests.bend as Ar
import ./lanes_away_worked.bend as Wv
import ./lanes_links.bend as Ln
import ./lanes_note_areas.bend as Na

def Xs() -> Data:
  List<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

# The variables behind Leave.end
# ------------------------------

def keep.left(g: Bool, +us: Xs(), +links: Nat, +o: Nat, +r: L.Room(us), +h: L.Has.all(Ho.Keep(), us)) -> L.Has.all(Ho.Keep(), Lf.After(us, g, links, o)):
  match g:
    case True{}:
      L.keep(Ho.Keep(), V.Un(Lf.Us(True{}), Y.Areas(links, o)), [G.Join(), G.Ripe(), G.Fc(), G.Ent(), G.T()], us, r, {==}, {==}, h, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))
    case False{}:
      L.keep(Ho.Keep(), V.Un(Lf.Us(False{}), Y.Areas(links, o)), [G.T()], us, r, {==}, {==}, h, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))

def ready.left(+two: Nat, +b: Bool, +p: U32, +k: Nat, +ea: U32, +rv: U32, +q: Bool, +fr: U32, +pc: U32, +us: Xs(), +links: Nat, +o: Nat, h: Am.Ready(two, b, p, k, 0, ea, rv, q, fr, pc, us)) -> Am.Ready(two, b, p, k, 0, ea, rv, q, fr, pc, Lf.After(us, False{}, links, o)):
  match h:
    case Tuple{+r, Tuple{+st, +la}}:
      (Lf.room(False{}, us, links, o, r), (L.keep(Am.Stay(two, b, p, k, 0, ea), V.Un(Lf.Us(False{}), Y.Areas(links, o)), [G.T()], us, r, {==}, {==}, st, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))), L.keep(Am.Later(k, rv, q, fr, pc), V.Un(Lf.Us(False{}), Y.Areas(links, o)), [G.T()], us, r, {==}, {==}, la, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))

def room.of(+two: Nat, +b: Bool, +p: U32, +k: Nat, +ea: U32, +rv: U32, +q: Bool, +fr: U32, +pc: U32, +us: Xs(), h: Am.Ready(two, b, p, k, 0, ea, rv, q, fr, pc, us)) -> L.Room(us):
  match h:
    case Tuple{+r, _}:
      r

def facts.of(+two: Nat, +b: Bool, +p: U32, +k: Nat, +ea: U32, +rv: U32, +q: Bool, +fr: U32, +pc: U32, +rec: Nat, +us: Xs(), h: Am.Ready(two, b, p, k, 0, ea, rv, q, fr, pc, us)) -> L.Has.all(Wa.Facts(0, b, p, q, Ar.Half(two), rec), us):
  match h:
    case Tuple{_, Tuple{+st, +la}}:
      Ar.facts(us, two, rec, b, p, k, 0, ea, rv, q, fr, pc, st, la)

# of these, what the end of the pass needs
def keep.less(+ea: U32, +ws: Xs(), h: L.Has.all(Ho.Keep(), ws)) -> L.Has.all(Av.Keep(ea), ws):
  match h:
    case Tuple{_, Tuple{_, Tuple{+fa, Tuple{+go, Tuple{+ag, Tuple{+lt, Tuple{+mo, _}}}}}}}:
      (fa, (go, (ag, (lt, (mo, Unit{})))))

# No value yet
# ------------

def waited.end(+two: Nat, +b: Bool, +p: U32, +rec: Nat, +x: U32, +idle: U32, +solo: U32, +gr: U32, +ea: U32, +q: Bool, +vs: Xs(), +bs: Mm.Buffers, +v0: Xs(), +b0: Mm.Buffers, +w1: Xs(), +cs: Mm.Buffers, +fo: Dn.Front(vs, bs, v0, b0), +ru: Bt.Vars.has(vs, Ma.Run(), 1), +fi: A.Areas.fine(Ar.Rs(two, rec)), +ri: Ho.Rich(two, cs, gr), +r1: L.Room(w1), +k1: L.Has.all(Ho.Keep(), w1),
    h: Hp.Ex(Mm.Buffers, es => En.Ends(v0, b0, L.Puts(Wa.Off(), w1), cs, Ar.Half(two), rec, b, x, Me.Bit(q), idle, solo, p, es))) -> Dn.Lands(two, vs, bs):
  match h:
    case Tuple{+es, Tuple{+run, Tuple{+ld, Tuple{+o, _}}}}:
      +ys = {En.Vars(x, Me.Bit(q), idle, Ar.Rs(two, rec), L.Puts(Wa.Off(), w1)) : Xs()}
      +ks = {Av.keeps(ea, two, rec, x, Me.Bit(q), idle, w1, (r1, keep.less(ea, w1, k1))) : L.Has.all(Av.Keep(ea), ys)}
      Inr{Av.lands.of(Ae.Go(x, Me.Bit(q), idle), two, ea, vs, bs, ys, es, Equal.trans(End(), Me.Code.run(Pa.Pass(), 0, 0, 0, vs, bs), T.Code(Dt.Rest(), 0, v0, b0), Some{Me.St{ys, es}}, fo, run), ru, Ho.rich.look(two, rec, gr, ys, cs, es, fi, o, Av.mode(ea, ys, ks), ri), ld, ks)}

# LEMMA. v: the word 17 then, which is not 1
def waited(+two: Nat, +b: Bool, +p: U32, +own: Nat, +rec: Nat, +x: U32, +idle: U32, +solo: U32, +u: U32, +sa: U32, +gr: U32, +k: Nat, +ea: U32, +rv: U32, +q: Bool, +fr: U32, +pc: U32, +id: Nat, +j: Nat, +vs: Xs(), +bs: Mm.Buffers, +v0: Xs(), +b0: Mm.Buffers, +us: Xs(), +ds: Mm.Buffers, +g: Bool, +v: U32, +sm: Sw.Small(two), +fo: Dn.Front(vs, bs, v0, b0), +ru: Bt.Vars.has(vs, Ma.Run(), 1), +e0: Ap.Seconds(0, v0, b0, us, ds), +pz: {U32.is_ne(p, 0) == True{} : Bool}, +d1: {U32.is_eq(v, 1) == False{} : Bool}, +rd: Am.Ready(two, b, p, k, 0, ea, rv, q, fr, pc, us), h: Lr.Some.ran(two, b, p, own, rec, x, idle, solo, u, sa, gr, id, j, us, ds, g, v)) -> Dn.Lands(two, vs, bs):
  match h:
    case Tuple{+cs, Tuple{Tuple{+up, +l17}, Tuple{Tuple{Tuple{+lk, +ri}, Tuple{_, +rg}}, _}}}:
      +links = Ar.Half(two)
      +rs = {Lk.Areas(links, rec) : A.Areas()}
      +r = {room.of(two, b, p, k, ea, rv, q, fr, pc, us, rd) : L.Room(us)}
      +w1 = {Lf.After(us, g, links, id) : Xs()}
      +r1 = {Lf.room(g, us, links, id, r) : L.Room(w1)}
      +k1 = {keep.left(g, us, links, id, r, Ho.keep.of(two, b, p, k, ea, rv, q, fr, pc, us, rd)) : L.Has.all(Ho.Keep(), w1)}
      +f1 = {Lf.facts(g, us, links, id, rec, 0, b, p, q, r, facts.of(two, b, p, k, ea, rv, q, fr, pc, rec, us, rd)) : L.Has.all(Wa.Facts(0, b, p, q, links, rec), w1)}
      +w2 = {L.Puts(Wa.Off(), w1) : Xs()}
      +r2 = {L.room.puts(Wa.Off(), w1, r1) : L.Room(w2)}
      +sb = {Ho.stage(w1, k1) : Gc.And(Bt.Vars.has(w1, G.Stage(), 0), Bt.Vars.has(w1, G.Base(), 0))}
      +fi = {Ar.fits(two, cs, b, rec, x, idle, solo, p, sm, lk) : A.Areas.fine(rs)}
      +al = {Ar.words(two, cs, b, rec, x, idle, solo, p, lk) : V.All(Lk.Words(b, x, idle, solo, p), rs, 0, cs)}
      +a17 = {Ar.link(cs, two, rec, 17, v, l17, {==}) : V.Holds(1n, 17, v, rs, 0, cs)}
      +e2 = {Wo.idles()(w1)(cs)(links)(0)(0)(b)(v)(p)(0)(Me.Bit(q))(d1)(Ln.fine(two, sm))(r1)(f1)((a17, Unit{})) : {T.Code(P.Part(), 0, w1, cs) == T.Code(P.Next(P.Look(p, 0, 0, Me.Bit(q))), 0, w2, cs) : End()}}
      +e3 = {En.next(P.Look(p, 0, 0, Me.Bit(q)), w2, cs, Wa.looks.rest(p, q, pz)) : {T.Code(P.Next(P.Look(p, 0, 0, Me.Bit(q))), 0, w2, cs) == T.Code(G.Park.look(), 0, w2, cs) : End()}}
      waited.end(two, b, p, rec, x, idle, solo, gr, ea, q, vs, bs, v0, b0, w1, cs, fo, ru, fi, ri, r1, k1,
        En.last(v0, b0, w2, cs, links, rec, b, x, Me.Bit(q), idle, solo, p, sa, fi, r2, L.knows(Wa.Off(), w1, G.Base(), 0, r1, {==}, K.p2.snd(Bt.Vars.has(w1, G.Stage(), 0), Bt.Vars.has(w1, G.Base(), 0), sb)), L.knows(Wa.Off(), w1, G.Stage(), 0, r1, {==}, K.p2.fst(Bt.Vars.has(w1, G.Stage(), 0), Bt.Vars.has(w1, G.Base(), 0), sb)), L.knows(Wa.Off(), w1, Ma.Run(), 0, r1, {==}, {==}), al, rg,
          Equal.trans(End(), T.Code(G.Work.start(), 0, v0, b0), T.Code(W.Second(), 0, us, ds), T.Code(G.Park.look(), 0, w2, cs), e0, Equal.trans(End(), T.Code(W.Second(), 0, us, ds), T.Code(P.Part(), 0, w1, cs), T.Code(G.Park.look(), 0, w2, cs), up, Equal.trans(End(), T.Code(P.Part(), 0, w1, cs), T.Code(P.Next(P.Look(p, 0, 0, Me.Bit(q))), 0, w2, cs), T.Code(G.Park.look(), 0, w2, cs), e2, e3))),
          En.looked(w2, cs, links, rec, b, x, Me.Bit(q), idle, solo, p, fi, r2, L.keep(V.Un(Lk.Facts(0, b, Me.Bit(q)), rs), Wa.Off(), [Ma.Run()], w1, r1, {==}, {==}, Wa.facts.look(0, b, p, q, links, rec, w1, f1), ({==}, ({==}, ({==}, ({==}, Unit{}))))), al)))

# A value
# -------

# LEMMA. n: its entries, pg: the pages of the memory
def valued(+two: Nat, +b: Bool, +p: U32, +own: Nat, +rec: Nat, +x: U32, +idle: U32, +solo: U32, +u: U32, +sa: U32, +gr: U32, +k: Nat, +ea: U32, +rv: U32, +q: Bool, +fr: U32, +pc: U32, +id: Nat, +j: Nat, +vs: Xs(), +bs: Mm.Buffers, +v0: Xs(), +b0: Mm.Buffers, +us: Xs(), +ds: Mm.Buffers, +n: Nat, +pg: Nat, +fc: U32, +sm: Sw.Small(two), +fo: Dn.Front(vs, bs, v0, b0), +ru: Bt.Vars.has(vs, Ma.Run(), 1), +e0: Ap.Seconds(0, v0, b0, us, ds), +pz: {U32.is_ne(p, 0) == True{} : Bool}, +h1: Gc.Le(1n, n), +h24: Gc.Le(n, 24n), +em: {U32.from_nat(k) == U32.from_nat(n) : U32}, +hf: Bt.Vars.has(us, G.Fc(), fc), +so: On.Solid(two, pg, ds), +ft: A.Area.fits(Na.Rec(own)), +ki: Ne.Kin(two, own, rec), +rd: Am.Ready(two, b, p, k, 0, ea, rv, q, fr, pc, us), h: Lr.Some.ran(two, b, p, own, rec, x, idle, solo, u, sa, gr, id, j, us, ds, False{}, 1)) -> Dn.Lands(two, vs, bs):
  match h:
    case Tuple{+cs, Tuple{Tuple{+up, +l17}, Tuple{Tuple{Tuple{+lk, +ri}, Tuple{Tuple{+lo, +nu}, +rg}}, +se}}}:
      +links = Ar.Half(two)
      +r = {room.of(two, b, p, k, ea, rv, q, fr, pc, us, rd) : L.Room(us)}
      +w1 = {Lf.After(us, False{}, links, id) : Xs()}
      +rd1 = {ready.left(two, b, p, k, ea, rv, q, fr, pc, us, links, id, rd) : Am.Ready(two, b, p, k, 0, ea, rv, q, fr, pc, w1)}
      +ha = {facts.of(two, b, p, k, ea, rv, q, fr, pc, rec, w1, rd1) : L.Has.all(Wa.Facts(0, b, p, q, links, rec), w1)}
      +a17 = {Ar.link(cs, two, rec, 17, 1, l17, {==}) : V.Holds(1n, 17, 1, Lk.Areas(links, rec), 0, cs)}
      +me = {K.p2.fst(Bt.Vars.has(w1, G.Me(), 0), Bt.Vars.has(w1, G.Aside(), p), Lr.aside(two, b, p, k, ea, rv, q, fr, pc, w1, rd1)) : Bt.Vars.has(w1, G.Me(), 0)}
      +e1 = {Ws.stays()(w1)(cs)(links)(0)(0)(0)(p)(1)(Ar.lent(p, pz))({==})(Ln.fine(two, sm))(Lf.room(False{}, us, links, id, r))(Ap.facts.start(0, b, p, q, links, rec, 0, w1, me, ha))((a17, Unit{})) : {T.Code(W.Second(), 0, w1, cs) == T.Code(P.Part(), 0, w1, cs) : End()}}
      +e2 = {Equal.trans(End(), T.Code(G.Work.start(), 0, v0, b0), T.Code(W.Second(), 0, us, ds), T.Code(W.Second(), 0, w1, cs), e0, Equal.trans(End(), T.Code(W.Second(), 0, us, ds), T.Code(P.Part(), 0, w1, cs), T.Code(W.Second(), 0, w1, cs), up, Equal.sym(End(), T.Code(W.Second(), 0, w1, cs), T.Code(P.Part(), 0, w1, cs), e1))) : Ap.Seconds(0, v0, b0, w1, cs)}
      Dn.ends(two, b, p, q, own, k, n, pg, ea, rv, fr, pc, fc, vs, bs, v0, b0, w1, cs, sm, h1, h24, em, fo, ru, L.knows(V.Un(Lf.Us(False{}), Y.Areas(links, id)), us, G.Fc(), fc, r, {==}, hf), On.solid(two, pg, ds, cs, se, so), rd1,
        Wv.ends(v0, b0, w1, cs, two, b, p, k, ea, rv, q, fr, pc, own, u, sa, gr, rec, x, idle, solo, sm, e2, pz, l17, lo, ft, nu, rg, ki, lk, ri, rd1, rd1))

# Which of the two
# ----------------

# LEMMA
def lands(h: Y.Heard, +two: Nat, +b: Bool, +p: U32, +own: Nat, +rec: Nat, +x: U32, +idle: U32, +solo: U32, +u: U32, +sa: U32, +gr: U32, +k: Nat, +ea: U32, +rv: U32, +q: Bool, +fr: U32, +pc: U32, +id: Nat, +j: Nat, +vs: Xs(), +bs: Mm.Buffers, +v0: Xs(), +b0: Mm.Buffers, +us: Xs(), +ds: Mm.Buffers, +n: Nat, +pg: Nat, +fc: U32, +wd: U32, +y: U32, +lf: Bool, +t: U32, +sm: Sw.Small(two), +fo: Dn.Front(vs, bs, v0, b0), +ru: Bt.Vars.has(vs, Ma.Run(), 1), +e0: Ap.Seconds(0, v0, b0, us, ds), +pz: {U32.is_ne(p, 0) == True{} : Bool}, +h1: Gc.Le(1n, n), +h24: Gc.Le(n, 24n), +em: {U32.from_nat(k) == U32.from_nat(n) : U32}, +hf: Bt.Vars.has(us, G.Fc(), fc), +so: On.Solid(two, pg, ds), +ft: A.Area.fits(Na.Rec(own)), +ki: Ne.Kin(two, own, rec), +rd: Am.Ready(two, b, p, k, 0, ea, rv, q, fr, pc, us),
    +h8: Gc.Le(1n+j, 8n), +f1: Ld.Fine(two, id, rec), +f2: Ld.Fine(two, id, own), +h0: Lr.Stood(two, b, p, own, rec, x, idle, solo, u, sa, gr, ds), a: Lf.Asks(us, ds, Ar.Half(two), id, 0, 0, 1n+j, b, h, 0, wd, lf, y, t)) -> Dn.Lands(two, vs, bs):
  match h a:
    case Y.Heard.none{} +a:
      waited(two, b, p, own, rec, x, idle, solo, u, sa, gr, k, ea, rv, q, fr, pc, id, j, vs, bs, v0, b0, us, ds, Lf.Free(0, wd, lf), Lf.Does(Lf.Free(0, wd, lf)), sm, fo, ru, e0, pz, Lf.does.no(Lf.Free(0, wd, lf)), rd, Lr.none(two, b, p, own, rec, x, idle, solo, u, sa, gr, id, j, wd, y, lf, t, us, ds, k, ea, rv, q, fr, pc, h8, f1, f2, a, h0, pz, rd))
    case Y.Heard.value{} +a:
      valued(two, b, p, own, rec, x, idle, solo, u, sa, gr, k, ea, rv, q, fr, pc, id, j, vs, bs, v0, b0, us, ds, n, pg, fc, sm, fo, ru, e0, pz, h1, h24, em, hf, so, ft, ki, rd, Lr.some(two, b, p, own, rec, x, idle, solo, u, sa, gr, id, j, Y.Heard.value{}, wd, y, lf, t, us, ds, k, ea, rv, q, fr, pc, {==}, h8, f1, f2, a, h0, pz, rd))
    case Y.Heard.never{} +a:
      valued(two, b, p, own, rec, x, idle, solo, u, sa, gr, k, ea, rv, q, fr, pc, id, j, vs, bs, v0, b0, us, ds, n, pg, fc, sm, fo, ru, e0, pz, h1, h24, em, hf, so, ft, ki, rd, Lr.some(two, b, p, own, rec, x, idle, solo, u, sa, gr, id, j, Y.Heard.never{}, wd, y, lf, t, us, ds, k, ea, rv, q, fr, pc, {==}, h8, f1, f2, a, h0, pz, rd))
