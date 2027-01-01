# The call after Show, from the state of the lane
# ================================================
#
# call: N.Call.at for the lane after the writes of Show, for the first lane and for a helper. Given: what the state says of its space (Out of ./lanes_more_space.bend) and of its registers (Regs and End of ./lanes_more_seen.bend), and that there is room to show (Room of ./lanes_shows_asked.bend).
# Numbers: what the numbers of the space say. fits: the place of a new nursery.

import Base
import ./lanes_shows_asked.bend as Ak
import ./lanes_apart.bend as Ap
import ./lanes_enter_state.bend as Ens
import ./lanes_fresh.bend as Frx
import ../../Machine/group.bend as G
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./lanes_holds.bend as H
import ../../../../Shared/proofs/kit.bend as K
import ./lanes_shows_keeps.bend as Kp
import ./lanes_shows_lane.bend as Lax
import ../../../../Shared/proofs/lin.bend as Li
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Lsx
import ./lanes_words.bend as Lw
import ./lanes_more_class.bend as Mcl
import ./lanes_more_due.bend as Mdu
import ../../Model/shared/memory.bend as Mm
import ./lanes_make_numbers.bend as Mn
import ./lanes_more_numbers.bend as Mnu
import ./lanes_more_stand.bend as Msd
import ./lanes_more_seen.bend as Mse
import ./lanes_more_shown.bend as Msh
import ./lanes_more_slots.bend as Msl
import ./lanes_more_space.bend as Msp
import ./lanes_shows_memory.bend as My
import ./lanes_now.bend as N
import ./lanes_next_moved.bend as Ncm
import ./lanes_more_news.bend as Ne
import ../../../../Compiler/Native/impl.bend as Nt
import ./lanes_shows_pages.bend as Pg
import ./lanes_records_all.bend as Ra
import ./lanes_shows_regs.bend as Rex
import ./lanes_records.bend as Rs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ./lanes_state.bend as S
import ./lanes_show_code.bend as Shc
import ../../Machine/proofs/group.bend as Sl
import ./lanes_saves_on.bend as So
import ./lanes_shows_space.bend as Sp
import ./lanes_shows_run.bend as Sr
import ./lanes_show_space.bend as Ss
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ssp
import ../../Machine/proofs/stores.bend as St
import ./lanes_shows_tight.bend as Ti
import ./lanes_watch.bend as Wa

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Dif(+es: Rs.Ones(), +hp: Nat) -> Nat:
  Rs.All.end(es, hp)

# The answers
# -----------

def Rm1(+two: Nat, +vs: Vs(), +v: Bs(), +me: U32, +al: U32, +hp: U32, +start: U32, +lim: U32, +tp: U32, +en: U32) -> Data:
  {Bool.or(Bool.not(Shc.Tight(lim, Shc.Free(Ak.Limit(v), hp, start), Mdu.Nb(two, vs, v))), Shc.Fits(me, tp, en, Ak.Link(two, v, G.At.need()), al, Mdu.Nb(two, vs, v))) == True{} : Bool}

def room(+two: Nat, +vs: Vs(), +v: Bs(), +me: U32, +al: U32, +hp: U32, +start: U32, +lim: U32, +tp: U32, +en: U32, +em: {Mdu.M(vs) == me : U32}, +ea: {Ak.Reg(v, 34) == al : U32}, +e16: {Ak.Reg(v, 16) == hp : U32}, +e40: {Ak.Reg(v, 40) == start : U32}, +e50: {Ak.Reg(v, 50) == lim : U32}, +e24: {Ak.Reg(v, 24) == tp : U32}, +e28: {Ak.Reg(v, 28) == en : U32}, h: {Ak.Room(two, vs, v) == True{} : Bool}) -> Rm1(two, vs, v, me, al, hp, start, lim, tp, en):
  %em : Rm1(two, vs, v, _, al, hp, start, lim, tp, en)
  %ea : Rm1(two, vs, v, Mdu.M(vs), _, hp, start, lim, tp, en)
  %e16 : Rm1(two, vs, v, Mdu.M(vs), Ak.Reg(v, 34), _, start, lim, tp, en)
  %e40 : Rm1(two, vs, v, Mdu.M(vs), Ak.Reg(v, 34), Ak.Reg(v, 16), _, lim, tp, en)
  %e50 : Rm1(two, vs, v, Mdu.M(vs), Ak.Reg(v, 34), Ak.Reg(v, 16), Ak.Reg(v, 40), _, tp, en)
  %e24 : Rm1(two, vs, v, Mdu.M(vs), Ak.Reg(v, 34), Ak.Reg(v, 16), Ak.Reg(v, 40), Ak.Reg(v, 50), _, en)
  %e28 : Rm1(two, vs, v, Mdu.M(vs), Ak.Reg(v, 34), Ak.Reg(v, 16), Ak.Reg(v, 40), Ak.Reg(v, 50), Ak.Reg(v, 24), _)
  h

def An1(+two: Nat, +vs: Vs(), +v: Bs(), +p: U32, +me: U32, +al: U32, +lr: U32, +start: U32, +lim: U32, +tp: U32, +en: U32) -> Data:
  Shc.Answers(Ak.Limit(v), Mdu.Q(two, vs, v, p), Mdu.Gq(two, vs, v, p), Mdu.Tq(two, vs, v, p), Mdu.Far.me(vs), Mdu.B3(two, v), Mdu.B0(two, v), me, Ak.Link(two, v, G.At.need()), Ak.Link(two, v, G.At.short()), p, lr, tp, en, al, start, lim, Mdu.Nb(two, vs, v))

def answers(+two: Nat, +vs: Vs(), +v: Bs(), +p: U32, +me: U32, +al: U32, +lr: U32, +start: U32, +lim: U32, +tp: U32, +en: U32, +em: {Mdu.M(vs) == me : U32}, +ea: {Ak.Reg(v, 34) == al : U32}, +e18: {Ak.Reg(v, 18) == lr : U32}, +e40: {Ak.Reg(v, 40) == start : U32}, +e50: {Ak.Reg(v, 50) == lim : U32}, +e24: {Ak.Reg(v, 24) == tp : U32}, +e28: {Ak.Reg(v, 28) == en : U32}) -> An1(two, vs, v, p, me, al, lr, start, lim, tp, en):
  %em : An1(two, vs, v, p, _, al, lr, start, lim, tp, en)
  %ea : An1(two, vs, v, p, Mdu.M(vs), _, lr, start, lim, tp, en)
  %e18 : An1(two, vs, v, p, Mdu.M(vs), Ak.Reg(v, 34), _, start, lim, tp, en)
  %e40 : An1(two, vs, v, p, Mdu.M(vs), Ak.Reg(v, 34), Ak.Reg(v, 18), _, lim, tp, en)
  %e50 : An1(two, vs, v, p, Mdu.M(vs), Ak.Reg(v, 34), Ak.Reg(v, 18), Ak.Reg(v, 40), _, tp, en)
  %e24 : An1(two, vs, v, p, Mdu.M(vs), Ak.Reg(v, 34), Ak.Reg(v, 18), Ak.Reg(v, 40), Ak.Reg(v, 50), _, en)
  %e28 : An1(two, vs, v, p, Mdu.M(vs), Ak.Reg(v, 34), Ak.Reg(v, 18), Ak.Reg(v, 40), Ak.Reg(v, 50), Ak.Reg(v, 24), _)
  (({==}, ({==}, {==})), ({==}, ({==}, ({==}, {==}))))

def Ans(+two: Nat, +vs: Vs(), +v: Bs(), +me: U32, +al: U32, +ne: Nat, +lr: Nat, +start: Nat, +lim: Nat, +tp: Nat, +en: Nat) -> Data:
  An1(two, vs, v, S.Bytes(ne), me, al, S.Bytes(lr), S.Bytes(start), S.Bytes(lim), S.Bytes(tp), S.Bytes(en))

# what the registers say: me the lane, al its pages
def Says(+two: Nat, +vs: Vs(), +v: Bs(), +me: U32, +al: U32, +ne: Nat, +start: Nat, +lim: Nat, +hp: Nat, +lr: Nat, +tp: Nat, +en: Nat) -> Data:
  Gc.And(Ans(two, vs, v, me, al, ne, lr, start, lim, tp, en), Rm1(two, vs, v, me, al, S.Bytes(hp), S.Bytes(start), S.Bytes(lim), S.Bytes(tp), S.Bytes(en)))

def says(+two: Nat, +vs: Vs(), +v: Bs(), +me: U32, +al: U32, +ne: Nat, +start: Nat, +lim: Nat, +base: Nat, +hp: Nat, +lr: Nat, +tp: Nat, +en: Nat, +em: {Mdu.M(vs) == me : U32}, +ea: {Ak.Reg(v, 34) == al : U32}, h: Mse.Regs(v, start, lim, base, hp, lr, tp, en), +yes: {Ak.Room(two, vs, v) == True{} : Bool}) -> Says(two, vs, v, me, al, ne, start, lim, hp, lr, tp, en):
  ((+e16, (+e18, (+e24, +e28))), (+e40, (+e50, _))) = h
  (answers(two, vs, v, S.Bytes(ne), me, al, S.Bytes(lr), S.Bytes(start), S.Bytes(lim), S.Bytes(tp), S.Bytes(en), em, ea, e18, e40, e50, e24, e28), room(two, vs, v, me, al, S.Bytes(hp), S.Bytes(start), S.Bytes(lim), S.Bytes(tp), S.Bytes(en), em, ea, e16, e40, e50, e24, e28, yes))

# The numbers
# -----------

def Nums(+b: Bool, +ne: Nat, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +tp: Nat, +en: Nat) -> Data:
  Gc.And(Gc.And(Rex.Nears(hp, lr, old, fr, tp, en, start, lim, base), Gc.And(Gc.And(Mn.Near(ne), Gc.And(Mn.Near(lim), Mn.Near(lr))), Gc.And(Mn.Near(tp), Mn.Near(en)))), Gc.And(Gc.And(Gc.Le(4n, hp), Gc.Le(64n, hp)), Gc.And(Ti.Inn(b, hp, start, lim), Gc.And(Gc.Le(Ss.At(b, tp, ne), en), Gc.Le(hp, lr)))))

def at.le(b: Bool, +tp: Nat, +ne: Nat, +en: Nat, +x: Gc.Le(tp, en), +y: Gc.Le(ne, en)) -> Gc.Le(Ss.At(b, tp, ne), en):
  match b:
    case True{}:
      x
    case False{}:
      y

def end.le(+ne: Nat, +hp: Nat, +lr: Nat, +en: Nat, +a: Gc.Le(ne, Nat.add(48n, hp)), +b: Gc.Le(hp, lr), +c: Gc.Le(Nat.add(64n, lr), en)) -> Gc.Le(ne, en):
  Li.le([ne, hp, lr, en], [Li.Two{Li.E.v{0n}, Li.E.a{Li.E.k{48n}, Li.E.v{1n}}}, Li.Two{Li.E.v{1n}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.k{64n}, Li.E.v{2n}}, Li.E.v{3n}}], Li.E.v{0n}, Li.E.v{3n}, (a, (b, (c, Unit{}))), {==})

def lim.le(+lim: Nat, +sp: Nat, +old: Nat, +en: Nat, +a: Gc.Le(Nat.add(sp, lim), old), +b: Gc.Le(old, en)) -> Gc.Le(lim, en):
  K.le.trans(lim, Nat.add(sp, lim), en, K.le.right(sp, lim), K.le.trans(Nat.add(sp, lim), old, en, a, b))

def sixty.four(+base: Nat, +hp: Nat, +a: Gc.Le(964n, base), +b: Gc.Le(base, hp)) -> Gc.Le(64n, hp):
  K.le.trans(64n, 964n, hp, {==}, K.le.trans(964n, base, hp, a, b))

def ends(+b: Bool, +y: Rt.Layout, +q: Nat, +ne: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +eb: {U32.is_eq(S.Bytes(lr), S.Bytes(lim)) == b : Bool}, +le: Gc.Le(ne, Nat.add(48n, hp)), +rn: Rex.Nears(hp, lr, old, fr, tp, en, start, lim, Ne.Base(bb)), +b9: Gc.Le(964n, Ne.Base(bb)), +bh: Gc.Le(Ne.Base(bb), hp), +tpe: Gc.Le(tp, en), +ole: Gc.Le(old, en), +enq: Gc.Le(en, Mn.T(13n, q)), +lre: Gc.Le(Nat.add(64n, lr), en), h: Mnu.Given(y, q, start, lim, Ne.Base(bb), old, hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next, new, olds)) -> Nums(b, ne, start, lim, Ne.Base(bb), old, hp, lr, fr, tp, en):
  match h:
    case Tuple{_, Tuple{Tuple{_, +lo}, Tuple{Tuple{+ti, +sl}, Tuple{+q6, _}}}}:
      +nne = {end.le(ne, hp, lr, en, le, ti, lre) : Gc.Le(ne, en)}
      +n0 = {Mnu.near(q, ne, q6, K.le.trans(ne, en, Mn.T(13n, q), nne, enq)) : Mn.Near(ne)}
      +n1 = {Mnu.near(q, lim, q6, K.le.trans(lim, en, Mn.T(13n, q), lim.le(lim, Rt.Layout.spare(y), old, en, lo, ole), enq)) : Mn.Near(lim)}
      +n2 = {Mnu.near(q, lr, q6, K.le.trans(lr, en, Mn.T(13n, q), K.le.trans(lr, Nat.add(64n, lr), en, K.le.right(64n, lr), lre), enq)) : Mn.Near(lr)}
      ((rn, ((n0, (n1, n2)), (Mnu.near(q, tp, q6, K.le.trans(tp, en, Mn.T(13n, q), tpe, enq)), Mnu.near(q, en, q6, enq)))), ((K.le.trans(4n, 964n, hp, {==}, K.le.trans(964n, Ne.Base(bb), hp, b9, bh)), sixty.four(Ne.Base(bb), hp, b9, bh)), ((%eb : Ti.Inn(_, hp, start, lim); Mnu.inn(hp, lr, start, lim, ti, sl, n2, n1)), (at.le(b, tp, ne, en, tpe, nne), ti))))

def nums(+b: Bool, +y: Rt.Layout, +q: Nat, +l: Nat, +ss: List<&2, S.Lane>, +shown: H.Spots(), +ne: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +eb: {U32.is_eq(S.Bytes(lr), S.Bytes(lim)) == b : Bool}, +le: Gc.Le(ne, Nat.add(48n, hp)), h: Msp.Out(y, q, l, ss, shown, start, lim, bb, old, hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next, new, olds)) -> Nums(b, ne, start, lim, Ne.Base(bb), old, hp, lr, fr, tp, en):
  match h:
    case Tuple{+gi, Tuple{Tuple{Tuple{_, Tuple{_, Tuple{+b9, +bh}}}, Tuple{Tuple{+h48, Tuple{+tpe, +ole}}, Tuple{+enq, +lre}}}, _}}:
      ends(b, y, q, ne, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, eb, le, Mnu.nears(y, q, start, lim, Ne.Base(bb), old, hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next, new, olds, gi), b9, bh, tpe, ole, enq, lre, gi)

# The call
# --------

# the lane after the words of Show, that gives tp1, st1 and lm1 for its registers 24, 40 and 50
def Shows(+l: Nat, +two: Nat, +vs: Vs(), +v: Bs(), +u: Bs(), +n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +c: Ssp.Call, +w: Nt.Wd, +x: S.Cpu, +m: H.Mem(), +shown: H.Spots(), +rs: Rs.Ones(), +notes2: H.Spots(), +ss2: List<&2, S.Lane>, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +tp1: U32, +st1: U32, +lm1: U32) -> Data:
  +pp = Mdu.P(rs, hp)
  +d = Dif(rs, hp)
  N.Call.at(n, ms, top, l, c, w, x, St.After(Sr.Words(rs, Ak.Limit(v), Mdu.Q(two, vs, v, pp), Mdu.Gq(two, vs, v, pp), Mdu.Tq(two, vs, v, pp), Mdu.Far.me(vs), Mdu.B3(two, v), Mdu.B0(two, v), Gr.U(Sl.Slice.links(two)), hp, tp1, st1, lm1, Mdu.Nb(two, vs, v), Nil{}), u), S.Cells{Ra.All.mem(rs, hp, My.First(Ne.Base(bb)), m, m), H.Show.of(S.Lay{new, olds}, shown), notes2, ss2},
    Ss.Showed(Ak.Limit(v), Mdu.Q(two, vs, v, pp), Mdu.Gq(two, vs, v, pp), Sp.Tn(Ak.Limit(v), Mdu.Q(two, vs, v, pp), d, tp, Mcl.Np(two, vs, v)), d, start, lim, tp, en, Ne.Base(bb), Mcl.Np(two, vs, v), next))

def Goal(+l: Nat, +two: Nat, +vs: Vs(), +v: Bs(), +u: Bs(), +n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +c: Ssp.Call, +w: Nt.Wd, +x: S.Cpu, +m: H.Mem(), +shown: H.Spots(), +rs: Rs.Ones(), +notes2: H.Spots(), +ss2: List<&2, S.Lane>, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots()) -> Data:
  Shows(l, two, vs, v, u, n, ms, top, c, w, x, m, shown, rs, notes2, ss2, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, Mdu.Tp(v), Mdu.St0(v), Mdu.Lm(v))

def named(+l: Nat, +two: Nat, +vs: Vs(), +v: Bs(), +u: Bs(), +n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +c: Ssp.Call, +w: Nt.Wd, +x: S.Cpu, +m: H.Mem(), +shown: H.Spots(), +rs: Rs.Ones(), +notes2: H.Spots(), +ss2: List<&2, S.Lane>, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +r: Mse.Regs(v, start, lim, Ne.Base(bb), hp, lr, tp, en), h: Shows(l, two, vs, v, u, n, ms, top, c, w, x, m, shown, rs, notes2, ss2, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, S.Bytes(tp), S.Bytes(start), S.Bytes(lim))) -> Goal(l, two, vs, v, u, n, ms, top, c, w, x, m, shown, rs, notes2, ss2, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds):
  ((_, (_, (+e24, _))), (+e40, (+e50, _))) = r
  %Equal.sym(U32, Ak.Reg(v, 24), S.Bytes(tp), e24) : Shows(l, two, vs, v, u, n, ms, top, c, w, x, m, shown, rs, notes2, ss2, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, _, Mdu.St0(v), Mdu.Lm(v))
  %Equal.sym(U32, Ak.Reg(v, 40), S.Bytes(start), e40) : Shows(l, two, vs, v, u, n, ms, top, c, w, x, m, shown, rs, notes2, ss2, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, S.Bytes(tp), _, Mdu.Lm(v))
  %Equal.sym(U32, Ak.Reg(v, 50), S.Bytes(lim), e50) : Shows(l, two, vs, v, u, n, ms, top, c, w, x, m, shown, rs, notes2, ss2, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, S.Bytes(tp), S.Bytes(start), _)
  h

# what has no word of the end of the memory in it. q: its pages
def Base.of(+l: Nat, +two: Nat, +vs: Vs(), +v: Bs(), +u: Bs(), +n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +c: Ssp.Call, +w: Nt.Wd, +x: S.Cpu, +m: H.Mem(), +shown: H.Spots(), +rs: Rs.Ones(), +q: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots()) -> Data:
  Gc.And(Gc.And(Gc.And(Wa.Fits16(q), Wa.Pages(u, q)), Gc.And(So.Sized(two, u), {Nat.is_eq(List.length(&2, Rs.One, rs), 8n) == True{} : Bool})), Gc.And(Gc.And(Gc.Le(Nat.add(48n, hp), Mn.T(13n, q)), Ra.Pointers(rs, n, ms, My.First(Ne.Base(bb)), m)),
    Gc.And(Gc.And({two == Nat.double(top) : Nat}, Gc.Le(Gc.Tree.count(Ssp.Call.trees(c)), top)), Gc.And(Gc.And(H.Flat.none(m), H.Keeps(m, S.Lay{new, olds}, shown, Ra.All.mem(rs, hp, My.First(Ne.Base(bb)), m, m), S.Lay{new, olds}, shown)), Mcl.Some(two, vs, v)))))

# and what has. al: the word of the pages of the lane
def High(+l: Nat, +two: Nat, +vs: Vs(), +v: Bs(), +u: Bs(), +n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +c: Ssp.Call, +w: Nt.Wd, +x: S.Cpu, +m: H.Mem(), +shown: H.Spots(), +rs: Rs.Ones(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +me: U32, +al: U32, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots()) -> Data:
  Gc.And(Gc.And(Nums(Ak.Limit(v), Dif(rs, hp), start, lim, Ne.Base(bb), old, hp, lr, fr, tp, en), Says(two, vs, v, me, al, Dif(rs, hp), start, lim, hp, lr, tp, en)), N.Call.at(n, ms, top, l, c, w, x, u, S.Cells{m, shown, notes, ss}, Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds)))

def links.le(+two: Nat) -> Gc.Le(Nat.add(64n, Ncm.Slot(two)), Sl.Slice.links(two)):
  K.le.refl(Sl.Slice.links(two))

def two.le(+two: Nat) -> Gc.Le(2n, Ncm.Slot(two)):
  {==}

def arrays.first(+n: Lr.Nums, +u: Bs(), +m: H.Mem(), +s: S.Space, h: S.Arrays.at(0n, n, u, m, s)) -> Gc.And(Lsx.Arrays(Nt.Mem.get(m, Nt.Flat.at()), n, u), S.Arrays.zero(u, Nt.Mem.get(m, Nt.Flat.at()))):
  match s h:
    case S.Space{_, _, _, _, _, _} Tuple{+a, _}:
      a

def arrays.other(+i: Nat, +n: Lr.Nums, +u: Bs(), +m: H.Mem(), +s: S.Space, h: S.Arrays.at(1n+i, n, u, m, s)) -> S.Words.zero(17n, u, 2):
  (+a, _) = h
  a

def owner(+two: Nat, +vs: Vs(), +v: Bs(), +u: Bs(), +n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +c: Ssp.Call, +w: Nt.Wd, +x: S.Cpu, +m: H.Mem(), +shown: H.Spots(), +rs: Rs.Ones(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +notes2: H.Spots(), +ss2: List<&2, S.Lane>, +q: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +pu: Nat, +pa: Nat,
  +b0: Base.of(0n, two, vs, v, u, n, ms, top, c, w, x, m, shown, rs, q, start, lim, bb, old, hp, lr, fr, to, tp, full, Mn.W(pu), next, new, olds), +h0: High(0n, two, vs, v, u, n, ms, top, c, w, x, m, shown, rs, notes, ss, 0, Gr.U(pa), start, lim, bb, old, hp, lr, fr, to, tp, full, Mn.W(pu), next, new, olds),
  +e0: Gc.And(Gc.And(Gc.Le(pu, pa), Gc.And(Gc.Le(pa, U32.to_nat(65535)), Pg.Size(u, pa))), Gc.And(S.Control.is(u, 32, Gr.U(pu)), Gc.And(S.Control.is(u, 34, Gr.U(pa)), Gc.And(S.Control.is(u, 33, 0), S.Control.is(u, 35, 0))))),
  +pr: Msd.Parts(n, ms, top, 0n, m, u, Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, Mn.W(pu), next, new, olds))) ->
  Shows(0n, two, vs, v, u, n, ms, top, c, w, x, m, shown, rs, notes2, ss2, start, lim, bb, old, hp, lr, fr, to, tp, full, Mn.W(pu), next, new, olds, S.Bytes(tp), S.Bytes(start), S.Bytes(lim)):
  (((+fq, +pg), (+sz, +ln)), ((+h48, +pt), ((+et, +wd), ((+fl, +kp), +so)))) = b0
  ((((+rn, ((+nr, (+nl, _)), _)), ((+a4, +a6), (+inn, _))), (+an, +rm)), +h) = h0
  ((+hup, (+hpa, +size)), (+h32, (+h34, (+z33, +z35)))) = e0
  (_, (_, (_, (+ar, _)))) = pr
  +k = So.links.of(two, u, sz)
  Lax.owner(rs, Ak.Limit(v), Mdu.Q(two, vs, v, Mdu.P(rs, hp)), Mdu.Gq(two, vs, v, Mdu.P(rs, hp)), Mdu.Tq(two, vs, v, Mdu.P(rs, hp)), Mdu.Far.me(vs), Mdu.B3(two, v), Mdu.B0(two, v), Sl.Slice.links(two), Nil{}, u, q, My.First(Ne.Base(bb)), Ncm.Slot(two), n, ms, top, two, c, w, x, m, shown, notes, notes2, ss, ss2, hp, lr, old, fr, to, tp, full, next, start, lim, Ne.Base(bb), S.Lay{new, olds}, pu, pa, Ak.Link(two, v, G.At.need()), Ak.Link(two, v, G.At.short()), Mcl.Np(two, vs, v), Mdu.Nb(two, vs, v),
    fq, pg, Ak.places(two, u, sz), Msl.slots(rs, two, u, hp, q, sz, ln, h48), Unit{}, k, Msl.beyond(Sl.Slice.links(two), k), Msh.most(rs, ln), pt, et, Ncm.halves(two), links.le(two), two.le(two), wd, a4, fl, kp, Mcl.nursery(two, vs, v, so), Mcl.quarter(two, vs, v, so), rn, nr, a6, nl, inn, Msl.eight(rs, hp, Msh.most(rs, ln)), h32, h34, rm, an, hpa, hup, z33, z35, size, arrays.first(n, u, m, Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, Mn.W(pu), next, new, olds), ar), {==}, h)

def far.me(+i: Nat, +l63: Gc.Le(2n+i, 64n)) -> {U32.is_ne(Gr.U(1n+i), 0) == True{} : Bool}:
  Ens.not.first(i, l63)

def helper(+j: Nat, +two: Nat, +vs: Vs(), +v: Bs(), +u: Bs(), +n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +c: Ssp.Call, +w: Nt.Wd, +x: S.Cpu, +m: H.Mem(), +shown: H.Spots(), +rs: Rs.Ones(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +notes2: H.Spots(), +ss2: List<&2, S.Lane>, +q: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +lj: Gc.Le(2n+j, 64n), +b0: Base.of(1n+j, two, vs, v, u, n, ms, top, c, w, x, m, shown, rs, q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds), +h0: High(1n+j, two, vs, v, u, n, ms, top, c, w, x, m, shown, rs, notes, ss, Gr.U(1n+j), 0, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds), +e0: Gc.And(S.Control.is(u, 32, 0), S.Control.is(u, 34, 0)), +pr: Msd.Parts(n, ms, top, 1n+j, m, u, Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds))) ->
  Shows(1n+j, two, vs, v, u, n, ms, top, c, w, x, m, shown, rs, notes2, ss2, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, S.Bytes(tp), S.Bytes(start), S.Bytes(lim)):
  (((+fq, +pg), (+sz, +ln)), ((+h48, +pt), ((+et, +wd), ((+fl, +kp), +so)))) = b0
  ((((+rn, ((+nr, (+nl, _)), _)), ((+a4, +a6), (+inn, (+oe, _)))), (+an, +rm)), +h) = h0
  (+h32, +h34) = e0
  (_, (_, (_, (+ar, _)))) = pr
  +k = So.links.of(two, u, sz)
  Lax.helper(rs, Ak.Limit(v), Mdu.Q(two, vs, v, Mdu.P(rs, hp)), Mdu.Gq(two, vs, v, Mdu.P(rs, hp)), Mdu.Tq(two, vs, v, Mdu.P(rs, hp)), Mdu.Far.me(vs), Mdu.B3(two, v), Mdu.B0(two, v), Sl.Slice.links(two), Nil{}, u, q, My.First(Ne.Base(bb)), Ncm.Slot(two), n, ms, top, two, j, c, w, x, m, shown, notes, notes2, ss, ss2, hp, lr, old, fr, to, tp, full, en, next, start, lim, Ne.Base(bb), S.Lay{new, olds}, Gr.U(1n+j), Ak.Link(two, v, G.At.need()), Ak.Link(two, v, G.At.short()), Mcl.Np(two, vs, v), Mdu.Nb(two, vs, v),
    fq, pg, Ak.places(two, u, sz), Msl.slots(rs, two, u, hp, q, sz, ln, h48), Unit{}, k, Msl.beyond(Sl.Slice.links(two), k), Msh.most(rs, ln), pt, et, Ncm.halves(two), links.le(two), two.le(two), wd, a4, fl, kp, Mcl.nursery(two, vs, v, so), Mcl.quarter(two, vs, v, so), rn, nr, a6, nl, inn, Msl.eight(rs, hp, Msh.most(rs, ln)), h32, h34, rm, an, far.me(j, lj), oe, arrays.other(j, n, u, m, Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds), ar), {==}, h)

def first(+two: Nat, +vs: Vs(), +v: Bs(), +u: Bs(), +n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +c: Ssp.Call, +w: Nt.Wd, +x: S.Cpu, +m: H.Mem(), +shown: H.Spots(), +rs: Rs.Ones(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +notes2: H.Spots(), +ss2: List<&2, S.Lane>, +q: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +em: {Mdu.M(vs) == 0 : U32}, +pu: Nat, +pa: Nat, +b0: Base.of(0n, two, vs, v, u, n, ms, top, c, w, x, m, shown, rs, q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds), +nu: Nums(Ak.Limit(v), Dif(rs, hp), start, lim, Ne.Base(bb), old, hp, lr, fr, tp, en), +r: Mse.Regs(v, start, lim, Ne.Base(bb), hp, lr, tp, en), +yes: {Ak.Room(two, vs, v) == True{} : Bool}, +h: N.Call.at(n, ms, top, 0n, c, w, x, u, S.Cells{m, shown, notes, ss}, Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds)), e: Mse.Pu(u, v, en, pu, pa)) ->
  Shows(0n, two, vs, v, u, n, ms, top, c, w, x, m, shown, rs, notes2, ss2, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, S.Bytes(tp), S.Bytes(start), S.Bytes(lim)):
  ((+ee, +ea), (+ec, +e34)) = e
  +pr = {Msd.parts(n, ms, top, 0n, c, w, x, u, m, shown, notes, ss, Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds), h) : Msd.Parts(n, ms, top, 0n, m, u, Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds))}
  +hi = {((nu, says(two, vs, v, 0, Gr.U(pa), Dif(rs, hp), start, lim, Ne.Base(bb), hp, lr, tp, en, em, e34, r, yes)), h) : High(0n, two, vs, v, u, n, ms, top, c, w, x, m, shown, rs, notes, ss, 0, Gr.U(pa), start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds)}
  %Equal.sym(Nat, en, Mn.W(pu), ee) : Shows(0n, two, vs, v, u, n, ms, top, c, w, x, m, shown, rs, notes2, ss2, start, lim, bb, old, hp, lr, fr, to, tp, full, _, next, new, olds, S.Bytes(tp), S.Bytes(start), S.Bytes(lim))
  owner(two, vs, v, u, n, ms, top, c, w, x, m, shown, rs, notes, ss, notes2, ss2, q, start, lim, bb, old, hp, lr, fr, to, tp, full, next, new, olds, pu, pa, (%ee : Base.of(0n, two, vs, v, u, n, ms, top, c, w, x, m, shown, rs, q, start, lim, bb, old, hp, lr, fr, to, tp, full, _, next, new, olds); b0), (%ee : High(0n, two, vs, v, u, n, ms, top, c, w, x, m, shown, rs, notes, ss, 0, Gr.U(pa), start, lim, bb, old, hp, lr, fr, to, tp, full, _, next, new, olds); hi), (ea, ec), (%ee : Msd.Parts(n, ms, top, 0n, m, u, Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, _, next, new, olds)); pr))

def other(+j: Nat, +two: Nat, +vs: Vs(), +v: Bs(), +u: Bs(), +n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +c: Ssp.Call, +w: Nt.Wd, +x: S.Cpu, +m: H.Mem(), +shown: H.Spots(), +rs: Rs.Ones(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +notes2: H.Spots(), +ss2: List<&2, S.Lane>, +q: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +lj: Gc.Le(2n+j, 64n), +em: {Mdu.M(vs) == Gr.U(1n+j) : U32}, +b0: Base.of(1n+j, two, vs, v, u, n, ms, top, c, w, x, m, shown, rs, q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds), +nu: Nums(Ak.Limit(v), Dif(rs, hp), start, lim, Ne.Base(bb), old, hp, lr, fr, tp, en), +r: Mse.Regs(v, start, lim, Ne.Base(bb), hp, lr, tp, en), +yes: {Ak.Room(two, vs, v) == True{} : Bool}, +h: N.Call.at(n, ms, top, 1n+j, c, w, x, u, S.Cells{m, shown, notes, ss}, Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds)), e: Mse.End(1n+j, u, v, en)) ->
  Shows(1n+j, two, vs, v, u, n, ms, top, c, w, x, m, shown, rs, notes2, ss2, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, S.Bytes(tp), S.Bytes(start), S.Bytes(lim)):
  (+ec, +e34) = e
  +pr = {Msd.parts(n, ms, top, 1n+j, c, w, x, u, m, shown, notes, ss, Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds), h) : Msd.Parts(n, ms, top, 1n+j, m, u, Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds))}
  +hi = {((nu, says(two, vs, v, Gr.U(1n+j), 0, Dif(rs, hp), start, lim, Ne.Base(bb), hp, lr, tp, en, em, e34, r, yes)), h) : High(1n+j, two, vs, v, u, n, ms, top, c, w, x, m, shown, rs, notes, ss, Gr.U(1n+j), 0, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds)}
  helper(j, two, vs, v, u, n, ms, top, c, w, x, m, shown, rs, notes, ss, notes2, ss2, q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, lj, b0, hi, ec, pr)

def either(l: Nat, +two: Nat, +vs: Vs(), +v: Bs(), +u: Bs(), +n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +c: Ssp.Call, +w: Nt.Wd, +x: S.Cpu, +m: H.Mem(), +shown: H.Spots(), +rs: Rs.Ones(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +notes2: H.Spots(), +ss2: List<&2, S.Lane>, +q: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +lj: Gc.Le(1n+l, 64n), +em: {Mdu.M(vs) == Gr.U(l) : U32}, +b0: Base.of(l, two, vs, v, u, n, ms, top, c, w, x, m, shown, rs, q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds), +nu: Nums(Ak.Limit(v), Dif(rs, hp), start, lim, Ne.Base(bb), old, hp, lr, fr, tp, en), +r: Mse.Regs(v, start, lim, Ne.Base(bb), hp, lr, tp, en), +yes: {Ak.Room(two, vs, v) == True{} : Bool}, +h: N.Call.at(n, ms, top, l, c, w, x, u, S.Cells{m, shown, notes, ss}, Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds)), e: Mse.End(l, u, v, en)) ->
  Shows(l, two, vs, v, u, n, ms, top, c, w, x, m, shown, rs, notes2, ss2, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, S.Bytes(tp), S.Bytes(start), S.Bytes(lim)):
  match l e:
    case 0n Tuple{+pu, Tuple{+pa, +e}}:
      first(two, vs, v, u, n, ms, top, c, w, x, m, shown, rs, notes, ss, notes2, ss2, q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, em, pu, pa, b0, nu, r, yes, h, e)
    case 1n++j e:
      other(j, two, vs, v, u, n, ms, top, c, w, x, m, shown, rs, notes, ss, notes2, ss2, q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, lj, em, b0, nu, r, yes, h, e)

def limit(+v: Bs(), +start: Nat, +lim: Nat, +base: Nat, +hp: Nat, +lr: Nat, +tp: Nat, +en: Nat, r: Mse.Regs(v, start, lim, base, hp, lr, tp, en)) -> {U32.is_eq(S.Bytes(lr), S.Bytes(lim)) == Ak.Limit(v) : Bool}:
  ((_, (+e18, _)), (_, (+e50, _))) = r
  %e18 : {U32.is_eq(_, S.Bytes(lim)) == Ak.Limit(v) : Bool}
  %e50 : {U32.is_eq(Ak.Reg(v, 18), _) == Ak.Limit(v) : Bool}
  {==}

# LEMMA. notes2, ss2: the cells of the other lanes, of which the call says nothing
def call(+l: Nat, +two: Nat, +vs: Vs(), +v: Bs(), +u: Bs(), +n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +c: Ssp.Call, +w: Nt.Wd, +x: S.Cpu, +m: H.Mem(), +shown: H.Spots(), +rs: Rs.Ones(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +notes2: H.Spots(), +ss2: List<&2, S.Lane>, +q: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +lj: Gc.Le(1n+l, 64n), +em: {Mdu.M(vs) == Gr.U(l) : U32}, +b0: Base.of(l, two, vs, v, u, n, ms, top, c, w, x, m, shown, rs, q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds), +ou: Msp.Out(y, q, l, ss, shown, start, lim, bb, old, hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next, new, olds), +r: Mse.Regs(v, start, lim, Ne.Base(bb), hp, lr, tp, en), +yes: {Ak.Room(two, vs, v) == True{} : Bool}, +h: N.Call.at(n, ms, top, l, c, w, x, u, S.Cells{m, shown, notes, ss}, Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds)), +e: Mse.End(l, u, v, en)) -> Goal(l, two, vs, v, u, n, ms, top, c, w, x, m, shown, rs, notes2, ss2, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds):
  ((_, (_, +ln)), _) = b0
  named(l, two, vs, v, u, n, ms, top, c, w, x, m, shown, rs, notes2, ss2, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, r, either(l, two, vs, v, u, n, ms, top, c, w, x, m, shown, rs, notes, ss, notes2, ss2, q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, lj, em, b0, nums(Ak.Limit(v), y, q, l, ss, shown, Dif(rs, hp), start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, limit(v, start, lim, Ne.Base(bb), hp, lr, tp, en, r), Msl.eight(rs, hp, Msh.most(rs, ln)), ou), r, yes, h, e))

# The cells
# ---------

# LEMMA. m0: the memory of the state, m: what the lane sees of it
def keeps(+y: Rt.Layout, +q: Nat, +l: Nat, +ss: List<&2, S.Lane>, +shown: H.Spots(), +notes: H.Spots(), +m0: H.Mem(), +m: H.Mem(), +rs: Rs.Ones(), +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +of: Ap.Of(ss, l, Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds)), +fine: S.Cells.fine(y, S.Cells{m0, shown, notes, ss}), +le: Gc.Le(Dif(rs, hp), Nat.add(48n, hp)), ou: Msp.Out(y, q, l, ss, shown, start, lim, bb, old, hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next, new, olds)) ->
  H.Keeps(m, S.Lay{new, olds}, shown, Ra.All.mem(rs, hp, My.First(Ne.Base(bb)), m, m), S.Lay{new, olds}, shown):
  match ou:
    case Tuple{Tuple{Tuple{+ft, Tuple{+sp, _}}, Tuple{_, Tuple{Tuple{+ti, _}, _}}}, _}:
      Kp.keeps(y, m, shown, notes, ss, l, start, lim, Ne.Base(bb), old, hp, lr, fr, to, tp, full, en, next, new, olds, rs, My.First(Ne.Base(bb)), of, fine, sp, ti, le, Frx.spans.are(y, 0n, m0, shown, notes, ss, l, Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds), of, fine), ft)
