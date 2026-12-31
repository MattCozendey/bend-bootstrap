# What the state says of the parked place, as the words of the way back
# =======================================================================
#
# Returning of ../../Machine/proofs/park_home.bend asks for the words of the place, and for the sizes and numbers. LEMMA returning gives it from the clauses of N.Root.parks (lanes_now.bend). LEMMA room: how far the buffer reaches.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as D0
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Machine/proofs/park_among.bend as Am
import ../../Machine/proofs/park_away.bend as Aw
import ../../Machine/proofs/park_home.bend as Ho
import ../../Machine/proofs/park_out.bend as Po
import ../../Machine/proofs/park_regs.bend as Re
import ../../Machine/proofs/park_round.bend as Ro
import ../../Machine/proofs/park_rows.bend as Pr
import ../../Machine/proofs/park_top.bend as Tq
import ../../Machine/proofs/park_whole.bend as Pk
import ../../Machine/proofs/park_words.bend as Pw
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/passes_step.bend as Ps
import ../../Link/proofs/frames.bend as Hf
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../../../Shared/proofs/order.bend as Or
import ../../Machine/proofs/find.bend as Fi
import ./lanes_note_law.bend as Nl
import ./lanes_stack.bend as Sk
import ./lanes_learn_cut.bend as Cu
import ./lanes_learns.bend as Ln
import ../../Machine/proofs/learn_step.bend as Lt
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_watch.bend as Wa

def Vals() -> Data:
  List<&2, U32>

def MU() -> Data:
  Maybe<&2, U32>

# Sizes
# -----

def twice(+n: Nat) -> {Nat.double(n) == Nat.mul(2n, n) : Nat}:
  Li.eq([n], Nil{}, Li.E.d{Li.E.v{0n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.k{0n}}}, Unit{}, {==}, {==})

def P(+q: Nat) -> Nat:
  Q.times2(13n, q)

# LEMMA room: q pages have top words of 32 bits, when half of them are before the end
def room(+v: Mm.Buffers, +q: Nat, +top: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +l: Gc.Le(top, Nat.double(P(q)))) -> Pw.Room(v, 1, top):
  +f30 = Ln.top.fits(q, fq)
  +ft = {N.fits.le(Nu.n30(), top, Nat.double(P(q)), l, f30) : {N.fits(Nu.n30(), top) == True{} : Bool}}
  +f2 = N.fits.more(Nu.n30(), 2n, top, ft)
  (Gr.U(Nat.double(P(q))), (Ln.pages.top(v, q, fq, pg), (Pk.le.word(top, Nat.double(P(q)), f2, N.fits.more(Nu.n30(), 2n, Nat.double(P(q)), f30), l), (Or.lt.le(Gr.U(top), 1073741824, Hf.lt.pow30(top, ft)), f2))))

# the parked place is in the buffer: it has 24 + two words of 64 bits
def place.room(+v: Mm.Buffers, +q: Nat, +two: Nat, +a: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Gc.Le(Nat.add(Nat.add(24n, two), a), P(q))) -> Pw.Room(v, 1, Nat.add(Pr.Note1(two, a), 40n)):
  room(v, q, Nat.add(Pr.Note1(two, a), 40n), fq, pg,
    (%Equal.sym(Nat, Nat.double(P(q)), Nat.mul(2n, P(q)), Cu.dbl(P(q))) : Gc.Le(Nat.add(Pr.Note1(two, a), 40n), _);
      Li.lin([a, two, P(q)], [Li.Hy{2n, Li.Ex.add{Li.Ex.add{Li.Ex.k{24n}, Li.Ex.v{1n}}, Li.Ex.v{0n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, Li.Ex.k{40n}}, Li.Ex.mul{2n, Li.Ex.v{2n}}, {==}, (le, {==}))))

def bytes(+q: Nat, +a: Nat, +fq: Wa.Fits16(q), +le: Gc.Le(a, P(q))) -> Pc.Fits(Nat.mul(8n, a)):
  %Sk.eight(a) : Pc.Fits(_)
  D0.fits.times2(3n, Nu.n29(), a, N.fits.le(Nu.n29(), a, P(q), le, D0.fits.times2(13n, Nu.n16(), q, fq)))

# the word k before the list
def before(+b: Nat, +k: Nat, +c: Nat, +e: {Pw.Note0(Nat.add(960n, b)) == Nat.add(k, c) : Nat}) -> {Tq.Before(Nat.add(960n, b), Gr.U(k)) == Gr.U(c) : U32}:
  %Equal.sym(Nat, Pw.Note0(Nat.add(960n, b)), Nat.add(k, c), e) : {U32.sub(Gr.U(_), Gr.U(k)) == Gr.U(c) : U32}
  Equal.trans(U32, U32.sub(Gr.U(Nat.add(k, c)), Gr.U(k)), Gr.U(Nat.sub(Nat.add(k, c), k)), Gr.U(c), Fi.sub.small(Nat.add(k, c), k, K.le.add(k, c)), Equal.cong(Nat, U32, z => Gr.U(z), Nat.sub(Nat.add(k, c), k), c, K.sub.add(k, c)))

def tops.of(+two: Nat, +b: Nat, +v: Mm.Buffers, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q), g: Lt.Ground(Nat.add(960n, b), Sk.Slots(b), v)) -> Tq.Tops(two, Nat.add(960n, b), Sk.Slots(b), v):
  ((+fb, +er), (+rd, +ro)) = g
  +t = Nat.add(1920n, Nat.mul(2n, b))
  +rt = {room(v, q, t, fq, pg, (%Equal.sym(Nat, Nat.double(P(q)), Nat.mul(2n, P(q)), Cu.dbl(P(q))) : Gc.Le(t, _); Li.lin([b, P(q)], [Li.Hy{2n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{958n}}}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.k{1920n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.mul{2n, Li.Ex.v{1n}}, {==}, (le, {==})))) : Pw.Room(v, 1, t)}
  +e1 = {before(b, 1920n, Nat.mul(2n, b), Li.lineq([b], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{960n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.k{1920n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, {==})) : {Tq.Before(Nat.add(960n, b), 1920) == Gr.U(Nat.mul(2n, b)) : U32}}
  +e2 = {before(b, 2n, Nat.add(1918n, Nat.mul(2n, b)), Li.lineq([b], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{960n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{1918n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}}, {==})) : {Tq.Before(Nat.add(960n, b), 2) == Gr.U(Nat.add(1918n, Nat.mul(2n, b))) : U32}}
  (((%Equal.sym(U32, Tq.Before(Nat.add(960n, b), 1920), Gr.U(Nat.mul(2n, b)), e1) : W.In(v, 1, _); Pw.room.in(v, 1, t, rt, Nat.mul(2n, b), Li.lin([b], Nil{}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.k{1920n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, {==}, {==}))),
    (%Equal.sym(U32, Tq.Before(Nat.add(960n, b), 2), Gr.U(Nat.add(1918n, Nat.mul(2n, b))), e2) : W.In(v, 1, _); Pw.room.in(v, 1, t, rt, Nat.add(1918n, Nat.mul(2n, b)), Li.lin([b], Nil{}, Li.Ex.add{Li.Ex.k{1919n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.k{1920n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, {==}, {==})))),
    ((fb, er), (ro, rd)))

# The words
# ---------

def flip(n: Nat, +u: Mm.Buffers, +b: U32, +i: Nat, +v: Mm.Buffers, +c: U32, +j: Nat, h: S.Words.both(n, u, b, i, v, c, j)) -> Am.Both(n, v, c, j, u, b, i):
  match n h:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{+e, more}:
      (Equal.sym(MU(), Me.Read(u, b, Gr.U(Nat.add(i, p))), Me.Read(v, c, Gr.U(Nat.add(j, p))), e), flip(p, u, b, i, v, c, j, more))

def moved(+n: Nat, +m: Nat, +v: Mm.Buffers, +c: U32, +j: Nat, +j2: Nat, +u: Mm.Buffers, +b: U32, +i: Nat, +i2: Nat, +en: {n == m : Nat}, +ej: {j == j2 : Nat}, +ei: {i == i2 : Nat}, h: Am.Both(n, v, c, j, u, b, i)) -> Am.Both(m, v, c, j2, u, b, i2):
  %en : Am.Both(_, v, c, j2, u, b, i2)
  %ej : Am.Both(n, v, c, _, u, b, i2)
  %ei : Am.Both(n, v, c, j, u, b, _)
  h

# THE LIST OF THE WATCHED FRAMES is in the place too, behind the words of the entries. N.Root.parks does not say it yet. b: the base of the lane is 960 + b
def Listed(+two: Nat, +a: Nat, +b: Nat, +u: Mm.Buffers, +v: Mm.Buffers) -> Data:
  S.Words.both(16n, u, 1, Nat.double(1n+b), v, 1, Nat.add(Nat.double(Nat.add(a, two)), 16n))

def behind(+a: Nat, +two: Nat) -> {Nat.double(Nat.add(a, two)) == Pr.Note1(two, a) : Nat}:
  Li.eq([a, two], Nil{}, Li.E.d{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.k{0n}}}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{1n}, Li.E.k{0n}}}}, Unit{}, {==}, {==})

# the word k of 32 bits behind the frames and the word a of 64 bits
def note(+a: Nat, +two: Nat, +k: Nat, +v: Mm.Buffers, +x: U32, h: S.Note.is(v, Nat.add(a, two), Gr.U(k), x)) -> {Me.Read(v, 1, Gr.U(Nat.add(Pr.Note1(two, a), k))) == Some{x} : MU()}:
  +at = Nat.add(a, two)
  +e = {Equal.trans(U32, U32.add(Ls.At(at), Gr.U(k)), U32.add(Gr.U(Nat.double(at)), Gr.U(k)), Gr.U(Nat.add(Pr.Note1(two, a), k)), Equal.cong(U32, U32, z => U32.add(z, Gr.U(k)), Ls.At(at), Gr.U(Nat.double(at)), Ls.at.u(at)),
    Equal.trans(U32, U32.add(Gr.U(Nat.double(at)), Gr.U(k)), Gr.U(Nat.add(Nat.double(at), k)), Gr.U(Nat.add(Pr.Note1(two, a), k)), Equal.sym(U32, Gr.U(Nat.add(Nat.double(at), k)), U32.add(Gr.U(Nat.double(at)), Gr.U(k)), Equal.sym(U32, U32.add(Gr.U(Nat.double(at)), Gr.U(k)), Gr.U(Nat.add(Nat.double(at), k)), Gr.add.nat(Nat.double(at), k))),
      Equal.cong(Nat, U32, z => Gr.U(Nat.add(z, k)), Nat.double(at), Pr.Note1(two, a), behind(a, two)))) : {U32.add(Ls.At(at), Gr.U(k)) == Gr.U(Nat.add(Pr.Note1(two, a), k)) : U32}}
  %e : {Me.Read(v, 1, _) == Some{x} : MU()}
  h

# what the place says of the registers. k: how many entries, rs: which of them have their value
def Eight(+k: Nat, +rs: U32, x: S.Cpu) -> Le.Sets():
  match x:
    case S.Cpu{+pc, +fp, +alt, _, +acc}:
      Pk.Eight(k, Gr.U(k), Gr.U(k), rs, fp, alt, acc, pc)

def Four(+two: Nat, +a: Nat, +k: Nat, +rs: U32, +v: Mm.Buffers) -> Data:
  Gc.And(S.Note.is(v, Nat.add(a, two), 32, Gr.U(k)), Gc.And(S.Note.is(v, Nat.add(a, two), 33, Gr.U(k)), Gc.And(S.Note.is(v, Nat.add(a, two), 34, Gr.U(k)), S.Note.is(v, Nat.add(a, two), 35, rs))))

def parked(+two: Nat, +a: Nat, +b: Nat, +k: Nat, +rs: U32, x: S.Cpu, +ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +u: Mm.Buffers, +v: Mm.Buffers, h: S.Parked.at(S.Prog{ps, n, y, top, two}, a, x, u, v), g: Four(two, a, k, rs, v), l: Listed(two, a, b, u, v)) -> Aw.Place(two, a, Sk.Slots(b), Eight(k, rs, x), u, v):
  match x h g:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{fr, Tuple{en, Tuple{h1, Tuple{h2, Tuple{h3, Tuple{h4, _}}}}}} Tuple{g1, Tuple{g2, Tuple{g3, g4}}}:
      ((moved(Nat.double(two), Ps.Two(two), v, 1, Nat.double(a), Pw.Note0(a), u, 0, Nat.add(128n, Nat.double(two)), Pw.Frame0(two), twice(two), twice(a), Equal.cong(Nat, Nat, z => Nat.add(128n, z), Nat.double(two), Nat.mul(2n, two), twice(two)), flip(Nat.double(two), u, 0, Nat.add(128n, Nat.double(two)), v, 1, Nat.double(a), fr)),
        moved(16n, 16n, v, 1, Nat.double(Nat.add(a, two)), Pr.Note1(two, a), u, 0, Pr.Ent0(two), Pr.Ent0(two), {==}, behind(a, two), {==}, flip(16n, u, 0, Pr.Ent0(two), v, 1, Nat.double(Nat.add(a, two)), en))),
        (moved(16n, 16n, v, 1, Nat.add(Nat.double(Nat.add(a, two)), 16n), Nat.add(Pr.Note1(two, a), 16n), u, 1, Nat.double(1n+b), Sk.Slots(b), {==}, Equal.cong(Nat, Nat, z => Nat.add(z, 16n), Nat.double(Nat.add(a, two)), Pr.Note1(two, a), behind(a, two)), twice(1n+b), flip(16n, u, 1, Nat.double(1n+b), v, 1, Nat.add(Nat.double(Nat.add(a, two)), 16n), l)),
          (note(a, two, 32n, v, Gr.U(k), g1), (note(a, two, 33n, v, Gr.U(k), g2), (note(a, two, 34n, v, Gr.U(k), g3), (note(a, two, 35n, v, rs, g4), (note(a, two, 36n, v, fp, h1), (note(a, two, 37n, v, alt, h2), (note(a, two, 38n, v, acc, h3), (note(a, two, 39n, v, pc, h4), Unit{}))))))))))

# the place is apart from the words of the lane, which are the 960 from b on
def Apart(+two: Nat, +a: Nat, +b: Nat) -> Data:
  Gc.Alt(Gc.Le(Nat.add(960n, b), a), Gc.Le(Nat.add(Nat.add(24n, two), a), b))

def away(+two: Nat, +a: Nat, +b: Nat, h: Apart(two, a, b)) -> Pk.Away(two, a, Sk.Slots(b)):
  match h:
    case Inl{+l}:
      Inl{Li.lin([a, two, b], [Li.Hy{2n, Li.Ex.add{Li.Ex.k{960n}, Li.Ex.v{2n}}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}, Li.Ex.k{16n}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, {==}, (l, {==}))}
    case Inr{+l}:
      Inr{Li.lin([a, two, b], [Li.Hy{2n, Li.Ex.add{Li.Ex.add{Li.Ex.k{24n}, Li.Ex.v{1n}}, Li.Ex.v{0n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.mul{2n, Li.Ex.v{1n}}}, Li.Ex.k{40n}}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}, {==}, (l, {==}))}

# the variables behind Park.look, and what is always there
def Turned(+two: Nat, +vs: Vals()) -> Data:
  K.P2(Le.Has.all([Le.Known{G.Stage(), 11}, Le.Known{G.CH(), 0}, Le.Known{Ma.Run(), 1}, Le.Known{Ma.Two(), Gr.U(two)}, Le.Known{G.Rel(), Gr.U(Sl.Slice.links(two))}], vs), Le.Room(vs))

def fits.of(+two: Nat, +v: Mm.Buffers, h: Po.Slice(two, v)) -> Pc.Fits(Sl.Slice.size(two)):
  (_, (_, (_, (_, f)))) = h
  f

# Returning of park_home.bend for the machine x
def Returns(+q: Nat, +two: Nat, +a: Nat, +b: Nat, +k: Nat, +rs: U32, x: S.Cpu, +u: Mm.Buffers, +vs: Vals(), +v: Mm.Buffers) -> Data:
  match x:
    case S.Cpu{+pc, +fp, +alt, _, +acc}:
      Ho.Returning(q, two, a, Nat.add(960n, b), Sk.Slots(b), Sk.Slots(b), k, Gr.U(k), Gr.U(k), rs, fp, alt, acc, pc, u, vs, v)

def returns(+q: Nat, +two: Nat, +a: Nat, +b: Nat, +k: Nat, +rs: U32, x: S.Cpu, +u: Mm.Buffers, +vs: Vals(), +v: Mm.Buffers, +t: Turned(two, vs), +pl: Aw.Place(two, a, Sk.Slots(b), Eight(k, rs, x), u, v), +lk: {Me.Read(v, 0, Gr.U(Po.L(two, 119n))) == Some{Gr.U(Nat.mul(8n, a))} : MU()}, +nu: Pr.Nums(two, a, Nat.add(960n, b), Sk.Slots(b)), +aw: Pk.Away(two, a, Sk.Slots(b)), +hm: Pk.Memory(two, a, Sk.Slots(b), v), +to: Tq.Tops(two, Nat.add(960n, b), Sk.Slots(b), v), +h4: {Me.Read(v, 3, 4) == Some{Gr.U(two)} : MU()}, +l8: Gc.Le(k, 8n), +fk: Pc.Fits(k), +en: Ro.Ends(q, two)) ->
  Returns(q, two, a, b, k, rs, x, u, vs, v):
  match x pl:
    case S.Cpu{+pc, +fp, +alt, _, +acc} +p0:
      (t, ((p0, lk), (((nu, aw), (hm, (to, h4))), ((l8, (Fn.lt.no(k, k, fk, fk, K.le.refl(k)), Fn.lt.no(k, k, fk, fk, K.le.refl(k)))), en))))

# LEMMA, with the base of the lane in any form
def returning.at(+p: Nat, +two: Nat, +a: Nat, +b: Nat, +k: Nat, +rs: U32, +x: S.Cpu, +ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +u: Mm.Buffers, +vs: Vals(), +v: Mm.Buffers, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q), +gr: Lt.Ground(Nat.add(960n, b), Sk.Slots(b), v), +t: Turned(two, vs), +sl: Po.Slice(two, v),
  pk: S.Parked.at(S.Prog{ps, n, y, top, two}, a, x, u, v), g: Four(two, a, k, rs, v), l: Listed(two, a, b, u, v), +lk: {Me.Read(v, 0, Gr.U(Po.L(two, 119n))) == Some{Gr.U(Nat.mul(8n, a))} : MU()}, +hi: Gc.Le(Nat.add(Nat.add(24n, two), a), P(q)), +ap: Apart(two, a, b), +h4: {Me.Read(v, 3, 4) == Some{Gr.U(two)} : MU()}, +l8: Gc.Le(k, 8n), +en: Ro.Ends(p, two)) -> Returns(p, two, a, b, k, rs, x, u, vs, v):
  +la = {K.le.trans(a, Nat.add(Nat.add(24n, two), a), P(q), Li.lin([a, two], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{24n}, Li.Ex.v{1n}}, Li.Ex.v{0n}}, {==}, {==}), hi) : Gc.Le(a, P(q))}
  returns(p, two, a, b, k, rs, x, u, vs, v, t, parked(two, a, b, k, rs, x, ps, n, y, top, u, v, pk, g, l), lk, ((bytes(q, a, fq, la), K.p2.fst(Pc.Fits(Nat.mul(8n, Nat.add(960n, b))), {Pw.Note0(Nat.add(960n, b)) == Nat.add(Sk.Slots(b), 1918n) : Nat}, K.p2.fst(K.P2(Pc.Fits(Nat.mul(8n, Nat.add(960n, b))), {Pw.Note0(Nat.add(960n, b)) == Nat.add(Sk.Slots(b), 1918n) : Nat}), K.P2({Me.Read(v, 0, 54) == Some{Gr.U(Nat.mul(8n, Nat.add(960n, b)))} : MU()}, Pw.Room(v, 1, Nat.add(Sk.Slots(b), 48n))), gr))),
      (K.p2.snd(Pc.Fits(Nat.mul(8n, Nat.add(960n, b))), {Pw.Note0(Nat.add(960n, b)) == Nat.add(Sk.Slots(b), 1918n) : Nat}, K.p2.fst(K.P2(Pc.Fits(Nat.mul(8n, Nat.add(960n, b))), {Pw.Note0(Nat.add(960n, b)) == Nat.add(Sk.Slots(b), 1918n) : Nat}), K.P2({Me.Read(v, 0, 54) == Some{Gr.U(Nat.mul(8n, Nat.add(960n, b)))} : MU()}, Pw.Room(v, 1, Nat.add(Sk.Slots(b), 48n))), gr)), fits.of(two, v, sl))),
    away(two, a, b, ap), (sl, (place.room(v, q, two, a, fq, pg, hi), Pk.room.less(v, 1, Nat.add(Sk.Slots(b), 48n), Nat.add(Sk.Slots(b), 16n), Ln.room.list(v, b, q, fq, pg, le), K.le.mono(Sk.Slots(b), 16n, 48n, {==})))),
    tops.of(two, b, v, q, fq, pg, le, gr), h4, l8, N.fits.le(Nu.n32(), k, 8n, l8, {==}), en)

# LEMMA. v: the view of the slice of the first lane, q: how many pages the memory has, p: how many passes the way back has before its last one
def returning(+p: Nat, +two: Nat, +a: Nat, +b: Nat, +k: Nat, +rs: U32, +x: S.Cpu, +ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +u: Mm.Buffers, +vs: Vals(), +v: Mm.Buffers, +start: Nat, +lim: Nat, +old: Nat, +r: Gc.Regs, +ly: S.Lay, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, ly}), +t: Turned(two, vs), +sl: Po.Slice(two, v),
  pk: S.Parked.at(S.Prog{ps, n, y, top, two}, a, x, u, v), g: Four(two, a, k, rs, v), l: Listed(two, a, b, u, v), +lk: {Me.Read(v, 0, Gr.U(Po.L(two, 119n))) == Some{Gr.U(Nat.mul(8n, a))} : MU()}, +hi: Gc.Le(Nat.add(Nat.add(24n, two), a), P(q)), +ap: Apart(two, a, b), +h4: {Me.Read(v, 3, 4) == Some{Gr.U(two)} : MU()}, +l8: Gc.Le(k, 8n), +en: Ro.Ends(p, two)) -> Returns(p, two, a, b, k, rs, x, u, vs, v):
  +gr = {Ln.ground(n, v, start, lim, b, old, r, ly, q, fq, pg, le, hsp) : Lt.Ground(Nat.add(960n, b), Sk.Slots(b), v)}
  returning.at(p, two, a, b, k, rs, x, ps, n, y, top, u, vs, v, q, fq, pg, le, gr, t, sl, pk, g, l, lk, hi, ap, h4, l8, en)
