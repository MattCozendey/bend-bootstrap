# The board, the bank, and nothing else
# ====================================
#
# From the state after Front (Middle of ./lanes_end_run.bend) the lane saves six words, or it says its board, saves them and turns its bank. The second way ends with the words of the first, but for the board and the bank.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/dry.bend as Dr
import ../../Machine/proofs/first_start.bend as Fi
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/names.bend as Na
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/places.bend as P
import ../../Machine/proofs/rooms.bend as Ro
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/sizes.bend as Sz
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/width.bend as Wd
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_main.bend as M
import ./lanes_lane.bend as Lane
import ./lanes_links.bend as Ln
import ./lanes_end_step.bend as St
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/nat.bend as Nt
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Machine/proofs/report_text.bend as Y
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/together_step.bend as Ts
import ../../Shader/proofs/code.bend as C
import ./lanes_still.bend as Q
import ./lanes_end_facts.bend as Ef
import ./lanes_end_words.bend as Ew
import ./lanes_end_report.bend as Er
import ./lanes_end_skip.bend as Es
import ./lanes_end_there.bend as Et
import ./lanes_end_own.bend as Eo
import ./lanes_end_move.bend as Em
import ./lanes_end_run.bend as Ru

def Vs() -> Data:
  List<&2, U32>

def Areas(+two: Nat) -> Ar.Areas():
  Ln.Areas(Ln.Halves(two))

# What it reads
# -------------

def pieces.link(+q: Nat, +two: Nat, +ds: Mm.Buffers, h: Et.Cell(0n, two, Ln.Halves(two), ds, 1n, Gr.U(q))) -> Hp.Ex(U32, p => S.Link.is(ds, two, Gr.U(q), p)):
  match h:
    case (+p, a):
      (p, Sw.first.link(ds, two, q, p, Ln.slot(ds, two, 0n, Ln.Halves(two), q, p, Ln.halves(two), a)))

# the word of the first lane, in the bank that this dispatch reads
def pieces.word(b: Bool, +two: Nat, +ds: Mm.Buffers, +g: Et.Longs(two, ds)) -> Hp.Ex(U32, p => S.Link.is(ds, two, U32.add(G.At.pieces(), Me.Bit(b)), p)):
  match b:
    case True{}:
      pieces.link(53n, two, ds, Et.link(0n, two, Ln.Halves(two), ds, 53n, Ln.halves(two), {==}, {==}, {==}, g))
    case False{}:
      pieces.link(52n, two, ds, Et.link(0n, two, Ln.Halves(two), ds, 52n, Ln.halves(two), {==}, {==}, {==}, g))

def Vals.as(v: Ru.Vals) -> U32:
  match v:
    case Ru.Vals{x, _, _, _, _, _, _, _}:
      x

def Vals.rp(v: Ru.Vals) -> U32:
  match v:
    case Ru.Vals{_, x, _, _, _, _, _, _}:
      x

def Vals.sp(v: Ru.Vals) -> U32:
  match v:
    case Ru.Vals{_, _, _, x, _, _, _, _}:
      x

def Vals.lo(v: Ru.Vals) -> U32:
  match v:
    case Ru.Vals{_, _, _, _, x, _, _, _}:
      x

def Vals.en(v: Ru.Vals) -> U32:
  match v:
    case Ru.Vals{_, _, _, _, _, x, _, _}:
      x

def Vals.jo(v: Ru.Vals) -> U32:
  match v:
    case Ru.Vals{_, _, _, _, _, _, x, _}:
      x

def Vals.rd(v: Ru.Vals) -> U32:
  match v:
    case Ru.Vals{_, _, _, _, _, _, _, x}:
      x

def three(+s: U32, +b: Bool, +me: U32, +as: U32, +rp: U32, +k: Nat, +sp: U32, +lo: U32, +half: Nat, +us: Vs(), h: L.Has.all(V.Un(Y.Facts(s, b, me, as, rp, k, sp, lo), Ln.Areas(half)), us)) -> L.Has.all(V.Un(Ln.Told.facts(s, b), Ln.Areas(half)), us):
  match h:
    case (a, (c, (d, _))):
      (a, (c, (d, Unit{})))

def facts(+l: Nat, +two: Nat, +b: Bool, +w: Nat, v: Ru.Vals, +us: Vs(), f: Ef.Fix(l, two, b, w, us), h: Ru.Vals.has(v, us)) -> L.Has.all(V.Un(Y.Facts(Ln.Start(l, two), b, Gr.U(l), Vals.as(v), Vals.rp(v), U32.to_nat(Ru.Vals.fc(v)), Vals.sp(v), Vals.lo(v)), Areas(two)), us):
  match v f h:
    case Ru.Vals{+as, +rp, +fc, +sp, +lo, +en, +jo, +rd} Tuple{h0, Tuple{h1, Tuple{_, Tuple{h3, Tuple{_, Tuple{h5, _}}}}}} Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, Tuple{a5, _}}}}}:
      (h3, (h1, (h5, (h0, (a1, (a2, ((%Equal.sym(U32, U32.from_nat(U32.to_nat(fc)), fc, Nt.from.to(fc)) : Ef.Has(us, G.Fc(), _); a3), (a4, (a5, Unit{})))))))))

# the value of ./lanes_end_report.bend for these variables
def Rep(+l: Nat, +b: Bool, +v: Ru.Vals, +p: U32, +c: Y.Recs, +t: Et.Tail) -> Er.Rep:
  Et.Rep.of(b, Gr.U(l), Vals.as(v), Vals.rp(v), U32.to_nat(Ru.Vals.fc(v)), Vals.sp(v), Vals.lo(v), p, c, t)

def Reads(+l: Nat, +two: Nat, +b: Bool, +v: Ru.Vals, +us: Vs(), +ds: Mm.Buffers, +p: U32) -> Data:
  Gc.And(S.Link.is(ds, two, U32.add(G.At.pieces(), Me.Bit(b)), p), Et.Reps(b, l, two, Ln.Halves(two), Gr.U(l), us, ds, Gr.U(l), Vals.as(v), Vals.rp(v), U32.to_nat(Ru.Vals.fc(v)), Vals.sp(v), Vals.lo(v), p))

def reads.of(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +v: Ru.Vals, +us: Vs(), +ds: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +g: Et.Longs(two, ds), +rm: L.Room(us), +f: Ef.Fix(l, two, b, w, us), +hv: Ru.Vals.has(v, us), +le: Gc.Le(U32.to_nat(Ru.Vals.fc(v)), 8n), x: Hp.Ex(U32, p => S.Link.is(ds, two, U32.add(G.At.pieces(), Me.Bit(b)), p))) -> Hp.Ex(U32, p => Reads(l, two, b, v, us, ds, p)):
  match x:
    case (+p, +a):
      +ha = {facts(l, two, b, w, v, us, f, hv) : L.Has.all(V.Un(Y.Facts(Ln.Start(l, two), b, Gr.U(l), Vals.as(v), Vals.rp(v), U32.to_nat(Ru.Vals.fc(v)), Vals.sp(v), Vals.lo(v)), Areas(two)), us)}
      (p, (a, Et.reps(b, l, two, Ln.Halves(two), Gr.U(l), us, ds, Gr.U(l), Vals.as(v), Vals.rp(v), U32.to_nat(Ru.Vals.fc(v)), Vals.sp(v), Vals.lo(v), p, Ln.halves(two), hl, g, le, Ln.told(G.At.pieces(), us, ds, two, Ln.Halves(two), Ln.Start(l, two), Gr.U(l), b, p, Ln.halves(two), Ln.fine(two, Et.small(two, ds, g)), rm, three(Ln.Start(l, two), b, Gr.U(l), Vals.as(v), Vals.rp(v), U32.to_nat(Ru.Vals.fc(v)), Vals.sp(v), Vals.lo(v), Ln.Halves(two), us, ha), a), ha)))

def reads(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +v: Ru.Vals, +us: Vs(), +ds: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +g: Et.Longs(two, ds), +rm: L.Room(us), +f: Ef.Fix(l, two, b, w, us), +hv: Ru.Vals.has(v, us), +le: Gc.Le(U32.to_nat(Ru.Vals.fc(v)), 8n)) -> Hp.Ex(U32, p => Reads(l, two, b, v, us, ds, p)):
  reads.of(l, two, b, w, v, us, ds, hl, g, rm, f, hv, le, pieces.word(b, two, ds, g))

# The variables after some code
# -----------------------------

# what is known of them before: all of Report, and three more
def More(r: Er.Rep, +s: U32, +en: U32, +jo: U32, +rd: U32) -> V.Facts():
  match r:
    case Er.Rep{+b, +me, +as, +rp, +k, +sp, +lo, _, _, _, _, _, _, _, _, _, _, _}:
      [V.Fact{G.Rel(), Ar.Wrd{1n, 0}}, V.Fact{G.Base(), Ar.Num{s}}, V.Fact{G.Ripe(), Ar.Num{rp}}, V.Fact{G.Ent(), Ar.Num{en}}, V.Fact{G.Join(), Ar.Num{jo}}, V.Fact{G.Spec(), Ar.Num{sp}}, V.Fact{G.Ready(), Ar.Num{rd}}]

def Own.new(r: Er.Rep, +en: U32, +jo: U32, +rd: U32) -> St.Own:
  match r:
    case Er.Rep{_, _, _, +rp, +k, +sp, _, +w, _, _, _, _, _, _, _, _, _, _}:
      St.Own{rp, en, jo, sp, U32.from_nat(Y.Skip(w, k, rp)), rd}

def own.skip(r: Er.Rep, +s: U32, +half: Nat, +en: U32, +jo: U32, +rd: U32, +us: Vs(), +rm: L.Room(us), +h: L.Has.all(V.Un(More(r, s, en, jo, rd), Ln.Areas(half)), us)) -> L.Has.all(V.Un(St.Own.vars(Own.new(r, en, jo, rd), s), Ln.Areas(half)), L.Puts(V.Un(Es.Skipped(r), Ln.Areas(half)), us)):
  match r h:
    case Er.Rep{+b, +me, +as, +rp, +k, +sp, +lo, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p} +h:
      +q = {Er.Rep{b, me, as, rp, k, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p} : Er.Rep}
      (Es.got(Es.Skipped(q), More(q, s, en, jo, rd), us, Ln.Areas(half), G.Rel(), Ar.Wrd{1n, 0}, rm, {==}, h, {==}), (Es.got(Es.Skipped(q), More(q, s, en, jo, rd), us, Ln.Areas(half), G.Base(), Ar.Num{s}, rm, {==}, h, {==}), (Es.got(Es.Skipped(q), More(q, s, en, jo, rd), us, Ln.Areas(half), G.Ripe(), Ar.Num{rp}, rm, {==}, h, {==}), (Es.got(Es.Skipped(q), More(q, s, en, jo, rd), us, Ln.Areas(half), G.Ent(), Ar.Num{en}, rm, {==}, h, {==}), (Es.got(Es.Skipped(q), More(q, s, en, jo, rd), us, Ln.Areas(half), G.Join(), Ar.Num{jo}, rm, {==}, h, {==}), (Es.got(Es.Skipped(q), More(q, s, en, jo, rd), us, Ln.Areas(half), G.Spec(), Ar.Num{sp}, rm, {==}, h, {==}), (Es.got(Es.Skipped(q), More(q, s, en, jo, rd), us, Ln.Areas(half), G.Fc(), Ar.Num{U32.from_nat(Y.Skip(w, k, rp))}, rm, {==}, h, {==}), (Es.got(Es.Skipped(q), More(q, s, en, jo, rd), us, Ln.Areas(half), G.Ready(), Ar.Num{rd}, rm, {==}, h, {==}), Unit{}))))))))

def own.told(r: Er.Rep, +s: U32, +half: Nat, +en: U32, +jo: U32, +rd: U32, +us: Vs(), +rm: L.Room(us), +h: L.Has.all(V.Un(More(r, s, en, jo, rd), Ln.Areas(half)), us)) -> L.Has.all(V.Un(St.Own.vars(Own.new(r, en, jo, rd), s), Ln.Areas(half)), Er.Vars(r, half, us)):
  match r h:
    case Er.Rep{+b, +me, +as, +rp, +k, +sp, +lo, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p} +h:
      +q = {Er.Rep{b, me, as, rp, k, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p} : Er.Rep}
      (Es.got(R.State.us(Er.Rep.after(q)), More(q, s, en, jo, rd), us, Ln.Areas(half), G.Rel(), Ar.Wrd{1n, 0}, rm, {==}, h, {==}), (Es.got(R.State.us(Er.Rep.after(q)), More(q, s, en, jo, rd), us, Ln.Areas(half), G.Base(), Ar.Num{s}, rm, {==}, h, {==}), (Es.got(R.State.us(Er.Rep.after(q)), More(q, s, en, jo, rd), us, Ln.Areas(half), G.Ripe(), Ar.Num{rp}, rm, {==}, h, {==}), (Es.got(R.State.us(Er.Rep.after(q)), More(q, s, en, jo, rd), us, Ln.Areas(half), G.Ent(), Ar.Num{en}, rm, {==}, h, {==}), (Es.got(R.State.us(Er.Rep.after(q)), More(q, s, en, jo, rd), us, Ln.Areas(half), G.Join(), Ar.Num{jo}, rm, {==}, h, {==}), (Es.got(R.State.us(Er.Rep.after(q)), More(q, s, en, jo, rd), us, Ln.Areas(half), G.Spec(), Ar.Num{sp}, rm, {==}, h, {==}), (Es.got(R.State.us(Er.Rep.after(q)), More(q, s, en, jo, rd), us, Ln.Areas(half), G.Fc(), Ar.Num{U32.from_nat(Y.Skip(w, k, rp))}, rm, {==}, h, {==}), (Es.got(R.State.us(Er.Rep.after(q)), More(q, s, en, jo, rd), us, Ln.Areas(half), G.Ready(), Ar.Num{rd}, rm, {==}, h, {==}), Unit{}))))))))

# Two ways from one state
# -----------------------

# the lists of the words that the pieces write
def All.xs(b: Bool) -> Ew.Nats():
  Con{45n, Con{20n, Con{21n, Con{22n, Con{44n, Con{103n, Con{48n, Er.Board(b)}}}}}}}

def in.six(b: Bool) -> S.Yes(Ew.All.in(St.Six.xs(), All.xs(b))):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def in.seven(b: Bool) -> S.Yes(Ew.All.in(St.Seven.xs(), All.xs(b))):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def in.board(b: Bool) -> S.Yes(Ew.All.in(Er.Board(b), All.xs(b))):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def in.all(b: Bool) -> S.Yes(Ew.All.in(All.xs(b), All.xs(b))):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def clear.six(r: Er.Rep) -> S.Yes(Em.Clear(Er.Rep.cells(r), St.Six.xs())):
  match r:
    case Er.Rep{True{}, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case Er.Rep{False{}, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def clear.seven(r: Er.Rep) -> S.Yes(Em.Clear(R.State.ps(Er.Rep.after(r)), St.Seven.xs())):
  match r:
    case Er.Rep{True{}, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case Er.Rep{False{}, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

# the words that a lane saves, from the state after Front
def Saves(+r: Er.Rep, +en: U32, +jo: U32, +rd: U32, +l: Nat, +two: Nat, +us: Vs(), +ds: Mm.Buffers, +yb: Mm.Buffers) -> Data:
  Gc.And(V.All(St.Own.cells(Own.new(r, en, jo, rd), Nil{}), Areas(two), Ln.Start(l, two), yb), Ew.But(l, St.Six.xs(), two, ds, yb))

def saves.of(+r: Er.Rep, +en: U32, +jo: U32, +rd: U32, +l: Nat, +two: Nat, +us: Vs(), +ds: Mm.Buffers, +vs: Vs(), +yv: Vs(), +yb: Mm.Buffers, +e: {T.Code(St.Six(), Gr.U(l), vs, ds) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, x: Hp.Ex(Mm.Buffers, cs => Eo.Six(Own.new(r, en, jo, rd), l, two, Ln.Halves(two), Gr.U(l), vs, ds, cs))) -> Saves(r, en, jo, rd, l, two, us, ds, yb):
  match x:
    case (+cs, (+a, +more)):
      %Ru.same.bufs(T.Code(St.Six(), Gr.U(l), vs, ds), vs, cs, yv, yb, a, e) : Saves(r, en, jo, rd, l, two, us, ds, _)
      more

def saves(+r: Er.Rep, +en: U32, +jo: U32, +rd: U32, +l: Nat, +two: Nat, +us: Vs(), +ds: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +g: Et.Longs(two, ds), +rm: L.Room(us), +hr: Er.Has(r, l, two, Ln.Halves(two), Gr.U(l), us, ds), +hm: L.Has.all(V.Un(More(r, Ln.Start(l, two), en, jo, rd), Areas(two)), us), +e: {T.Code(Ef.Rest(), Gr.U(l), us, ds) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}) -> Saves(r, en, jo, rd, l, two, us, ds, yb):
  +fi = {Ln.fine(two, Et.small(two, ds, g)) : Ar.Areas.fine(Areas(two))}
  +vs = L.Puts(V.Un(Es.Skipped(r), Areas(two)), us)
  saves.of(r, en, jo, rd, l, two, us, ds, vs, yv, yb, Equal.trans(Maybe<&2, Me.St>, T.Code(Lane.Kept.code(), Gr.U(l), vs, ds), T.Code(Ef.Rest(), Gr.U(l), us, ds), Some{Me.St{yv, yb}}, Equal.sym(Maybe<&2, Me.St>, T.Code(Ef.Rest(), Gr.U(l), us, ds), T.Code(Lane.Kept.code(), Gr.U(l), vs, ds), Es.skips(r, l, two, Ln.Halves(two), Gr.U(l), us, ds, fi, rm, hr)), e),
    Eo.six(Own.new(r, en, jo, rd), l, two, Ln.Halves(two), Gr.U(l), vs, ds, Ln.halves(two), hl, fi, L.room.puts(V.Un(Es.Skipped(r), Areas(two)), us, rm), g, own.skip(r, Ln.Start(l, two), Ln.Halves(two), en, jo, rd, us, rm, hm)))

# the words when it told the others, up to Last. q: the word of its bank before
def Tells(+r: Er.Rep, +en: U32, +jo: U32, +rd: U32, +l: Nat, +two: Nat, +us: Vs(), +ds: Mm.Buffers, +cs: Mm.Buffers, +q: U32) -> Data:
  Gc.And({T.Code(Ef.Tell(), Gr.U(l), us, ds) == T.Code(Ef.Last(), Gr.U(l), Er.Vars(r, Ln.Halves(two), us), cs) : Maybe<&2, Me.St>}, Gc.And(V.All(R.State.ps(Er.Rep.after(r)), Areas(two), Ln.Start(l, two), cs),
    Gc.And(V.All(St.Own.cells(Own.new(r, en, jo, rd), [V.Cell{1n, G.At.parity(), Ar.Num{U32.xor(q, 1)}}]), Areas(two), Ln.Start(l, two), cs), Gc.And(V.Holds(1n, G.At.parity(), q, Areas(two), Ln.Start(l, two), ds), Gc.And(Ew.But(l, All.xs(Er.Rep.bank(r)), two, ds, cs),
      Gc.And({W.Size(cs, 0) == W.Size(ds, 0) : Maybe<&2, U32>}, Sc.Shared.same(cs, ds)))))))

def bank.free(b: Bool) -> {Q.Has(Er.Board(b), 48n) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def hold.back(+b: Bool, +l: Nat, +two: Nat, +q: U32, +ds: Mm.Buffers, +c1: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +bk: Ew.But(l, Er.Board(b), two, ds, c1), h: V.Holds(1n, G.At.parity(), q, Areas(two), Ln.Start(l, two), c1)) -> V.Holds(1n, G.At.parity(), q, Areas(two), Ln.Start(l, two), ds):
  Em.link(l, Er.Board(b), two, Ln.Halves(two), 48n, q, c1, ds, Ln.halves(two), hl, {==}, bank.free(b), Ew.back(l, Er.Board(b), two, ds, c1, bk), h)

def dry.two(+a: Sh.Code, +c: Sh.Code, +k: U32, +n: U32, +us: Vs(), +ds: Mm.Buffers, +v1: Vs(), +c1: Mm.Buffers, +v2: Vs(), +cs: Mm.Buffers, +wa: {Dr.Dry(a, k) == True{} : Bool}, +wc: {Dr.Dry(c, k) == True{} : Bool}, +e: {T.Code(a, n, us, ds) == Some{Me.St{v1, c1}} : Maybe<&2, Me.St>}, +f: {T.Code(c, n, v1, c1) == Some{Me.St{v2, cs}} : Maybe<&2, Me.St>}) -> Sc.Buffer.same(cs, ds, k):
  Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(cs, k), Mm.Buffers.at(c1, k), Mm.Buffers.at(ds, k), Dr.dry(c, k, wc)(n)(v1)(c1)(v2)(cs)(f), Dr.dry(a, k, wa)(n)(us)(ds)(v1)(c1)(e))

def tells.on(+r: Er.Rep, +en: U32, +jo: U32, +rd: U32, +l: Nat, +two: Nat, +us: Vs(), +ds: Mm.Buffers, +c1: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +g: Et.Longs(two, ds), +rm: L.Room(us), +hr: Er.Has(r, l, two, Ln.Halves(two), Gr.U(l), us, ds), +hm: L.Has.all(V.Un(More(r, Ln.Start(l, two), en, jo, rd), Areas(two)), us), +rn: Er.Ran(r, l, two, Ln.Halves(two), Gr.U(l), us, ds, c1), x: Hp.Ex(Mm.Buffers, cs => Hp.Ex(U32, q => Eo.Seven(Own.new(r, en, jo, rd), l, two, Ln.Halves(two), Gr.U(l), Er.Vars(r, Ln.Halves(two), us), c1, cs, q)))) -> Hp.Ex(Mm.Buffers, cs => Hp.Ex(U32, q => Tells(r, en, jo, rd, l, two, us, ds, cs, q))):
  match rn x:
    case Tuple{+e, +al} Tuple{+cs, Tuple{+q, Tuple{+f, Tuple{+own, Tuple{+bt, +hq}}}}}:
      +n = Gr.U(l)
      +v2 = Er.Vars(r, Ln.Halves(two), us)
      +fi = {Ln.fine(two, Et.small(two, ds, g)) : Ar.Areas.fine(Areas(two))}
      +bk = {Er.but(r, l, two, Ln.Halves(two), n, us, ds, c1, Ln.halves(two), Et.all.fits(two, ds, g), hl, fi, rm, hr, rn) : Ew.But(l, Er.Board(Er.Rep.bank(r)), two, ds, c1)}
      (cs, (q, (Equal.trans(Maybe<&2, Me.St>, T.Code(Ef.Tell(), n, us, ds), T.Code(T.Then(St.Seven(), Ef.Last()), n, v2, c1), T.Code(Ef.Last(), n, v2, cs), Ef.next(G.Report(), T.Then(St.Seven(), Ef.Last()), n, us, ds, v2, c1, e), Ef.after(St.Seven(), Ef.Last(), n, v2, c1, v2, cs, {==}, f)),
        (Em.all(R.State.ps(Er.Rep.after(r)), l, St.Seven.xs(), two, Ln.Halves(two), c1, cs, Ln.halves(two), hl, {==}, clear.seven(r), bt, al), (own, (hold.back(Er.Rep.bank(r), l, two, q, ds, c1, hl, bk, hq), (Ew.join(l, Er.Board(Er.Rep.bank(r)), St.Seven.xs(), All.xs(Er.Rep.bank(r)), two, ds, c1, cs, in.board(Er.Rep.bank(r)), in.seven(Er.Rep.bank(r)), bk, bt),
          (Equal.trans(Maybe<&2, U32>, W.Size(cs, 0), W.Size(c1, 0), W.Size(ds, 0), Sz.sizes(St.Seven(), 0, {==})(n)(v2)(c1)(v2)(cs)(f), Sz.sizes(G.Report(), 0, {==})(n)(us)(ds)(v2)(c1)(e)), (dry.two(G.Report(), St.Seven(), 1, n, us, ds, v2, c1, v2, cs, {==}, {==}, e, f), (dry.two(G.Report(), St.Seven(), 2, n, us, ds, v2, c1, v2, cs, {==}, {==}, e, f), dry.two(G.Report(), St.Seven(), 3, n, us, ds, v2, c1, v2, cs, {==}, {==}, e, f)))))))))))

def tells.ran(+r: Er.Rep, +en: U32, +jo: U32, +rd: U32, +l: Nat, +two: Nat, +us: Vs(), +ds: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +g: Et.Longs(two, ds), +rm: L.Room(us), +hr: Er.Has(r, l, two, Ln.Halves(two), Gr.U(l), us, ds), +hm: L.Has.all(V.Un(More(r, Ln.Start(l, two), en, jo, rd), Areas(two)), us), x: Sigma<&2, &2, Mm.Buffers, cs => Er.Ran(r, l, two, Ln.Halves(two), Gr.U(l), us, ds, cs)>) -> Hp.Ex(Mm.Buffers, cs => Hp.Ex(U32, q => Tells(r, en, jo, rd, l, two, us, ds, cs, q))):
  match x:
    case (+c1, +rn):
      +fi = {Ln.fine(two, Et.small(two, ds, g)) : Ar.Areas.fine(Areas(two))}
      +v2 = Er.Vars(r, Ln.Halves(two), us)
      tells.on(r, en, jo, rd, l, two, us, ds, c1, hl, g, rm, hr, hm, rn, Eo.seven(Own.new(r, en, jo, rd), l, two, Ln.Halves(two), Gr.U(l), v2, c1, Ln.halves(two), hl, fi, L.room.puts(V.Un(R.State.us(Er.Rep.after(r)), Areas(two)), us, rm),
        Et.longs.move(two, ds, c1, Sz.sizes(G.Report(), 0, {==})(Gr.U(l))(us)(ds)(v2)(c1)(K.p2.fst({Er.Run(Gr.U(l), us, ds) == Some{Me.St{v2, c1}} : Maybe<&2, Me.St>}, V.All(R.State.ps(Er.Rep.after(r)), Areas(two), Ln.Start(l, two), c1), rn)), g), own.told(r, Ln.Start(l, two), Ln.Halves(two), en, jo, rd, us, rm, hm)))

# THE LANE TELLS
def tells(+r: Er.Rep, +en: U32, +jo: U32, +rd: U32, +l: Nat, +two: Nat, +us: Vs(), +ds: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +g: Et.Longs(two, ds), +rm: L.Room(us), +hr: Er.Has(r, l, two, Ln.Halves(two), Gr.U(l), us, ds), +hm: L.Has.all(V.Un(More(r, Ln.Start(l, two), en, jo, rd), Areas(two)), us)) -> Hp.Ex(Mm.Buffers, cs => Hp.Ex(U32, q => Tells(r, en, jo, rd, l, two, us, ds, cs, q))):
  +fi = {Ln.fine(two, Et.small(two, ds, g)) : Ar.Areas.fine(Areas(two))}
  tells.ran(r, en, jo, rd, l, two, us, ds, hl, g, rm, hr, hm, Er.ran(r, l, two, Ln.Halves(two), Gr.U(l), us, ds, fi, rm, hr))

# From the saved words to the told ones
# -------------------------------------

# the six words are the same
def less(+b: Bool, +l: Nat, +two: Nat, o: St.Own, +q: U32, +yb: Mm.Buffers, +cs: Mm.Buffers, ha: V.All(St.Own.cells(o, Nil{}), Areas(two), Ln.Start(l, two), yb), hb: V.All(St.Own.cells(o, [V.Cell{1n, G.At.parity(), Ar.Num{q}}]), Areas(two), Ln.Start(l, two), cs), h: Ew.But(l, All.xs(b), two, yb, cs)) -> Ew.But(l, Con{48n, Er.Board(b)}, two, yb, cs):
  match o ha hb:
    case St.Own{+rp, +en, +jo, +sp, +fc, +rd} Tuple{a0, Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, Tuple{a5, _}}}}}} Tuple{b0, Tuple{b1, Tuple{b2, Tuple{b3, Tuple{b4, Tuple{b5, _}}}}}}:
      Em.drop(l, 102n, Con{48n, Er.Board(b)}, two, Ln.Halves(two), rd, yb, cs, Ln.halves(two), a5, b5, Em.drop(l, 43n, Con{103n, Con{48n, Er.Board(b)}}, two, Ln.Halves(two), fc, yb, cs, Ln.halves(two), a4, b4, Em.drop(l, 21n, Con{44n, Con{103n, Con{48n, Er.Board(b)}}}, two, Ln.Halves(two), sp, yb, cs, Ln.halves(two), a3, b3, Em.drop(l, 20n, Con{22n, Con{44n, Con{103n, Con{48n, Er.Board(b)}}}}, two, Ln.Halves(two), jo, yb, cs, Ln.halves(two), a2, b2, Em.drop(l, 19n, Con{21n, Con{22n, Con{44n, Con{103n, Con{48n, Er.Board(b)}}}}}, two, Ln.Halves(two), en, yb, cs, Ln.halves(two), a1, b1, Em.drop(l, 44n, Con{20n, Con{21n, Con{22n, Con{44n, Con{103n, Con{48n, Er.Board(b)}}}}}}, two, Ln.Halves(two), rp, yb, cs, Ln.halves(two), a0, b0, h))))))

# WHAT THE LANE LEAVES, before Last. yb: the words that it saved, cs: those that it leaves. q: the word of its bank before
def Left(+r: Er.Rep, +o: St.Own, +l: Nat, +two: Nat, +yb: Mm.Buffers, +cs: Mm.Buffers, +q: U32) -> Data:
  Gc.And(V.All(Er.Rep.cells(r), Areas(two), Ln.Start(l, two), yb), Gc.And(V.All(R.State.ps(Er.Rep.after(r)), Areas(two), Ln.Start(l, two), cs), Gc.And(V.All(St.Own.cells(o, [V.Cell{1n, G.At.parity(), Ar.Num{U32.xor(q, 1)}}]), Areas(two), Ln.Start(l, two), cs),
    Gc.And(V.All(St.Own.cells(o, Nil{}), Areas(two), Ln.Start(l, two), yb), Gc.And(V.Holds(1n, G.At.parity(), q, Areas(two), Ln.Start(l, two), yb), Gc.And(Ew.But(l, Con{48n, Er.Board(Er.Rep.bank(r))}, two, yb, cs), Gc.And({W.Size(cs, 0) == W.Size(yb, 0) : Maybe<&2, U32>}, Sc.Shared.same(cs, yb))))))))

def to(+k: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +yb: Mm.Buffers, a: Sc.Buffer.same(cs, ds, k), c: Sc.Buffer.same(yb, ds, k)) -> Sc.Buffer.same(cs, yb, k):
  Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(cs, k), Mm.Buffers.at(ds, k), Mm.Buffers.at(yb, k), a, Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(yb, k), Mm.Buffers.at(ds, k), c))

def shared(+cs: Mm.Buffers, +ds: Mm.Buffers, +yb: Mm.Buffers, a: Sc.Shared.same(cs, ds), c: Sc.Shared.same(yb, ds)) -> Sc.Shared.same(cs, yb):
  match a c:
    case Tuple{a1, Tuple{a2, a3}} Tuple{c1, Tuple{c2, c3}}:
      (to(1, cs, ds, yb, a1, c1), (to(2, cs, ds, yb, a2, c2), to(3, cs, ds, yb, a3, c3)))

def left(+r: Er.Rep, +en: U32, +jo: U32, +rd: U32, +l: Nat, +two: Nat, +us: Vs(), +ds: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +cs: Mm.Buffers, +q: U32, +hl: Gc.Le(1n+l, 64n), +hr: Er.Has(r, l, two, Ln.Halves(two), Gr.U(l), us, ds), +e: {T.Code(Ef.Rest(), Gr.U(l), us, ds) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, a: Saves(r, en, jo, rd, l, two, us, ds, yb), t: Tells(r, en, jo, rd, l, two, us, ds, cs, q)) -> Left(r, Own.new(r, en, jo, rd), l, two, yb, cs, q):
  match a t:
    case Tuple{+oy, +b6} Tuple{_, Tuple{al, Tuple{+oc, Tuple{hq, Tuple{+bt, Tuple{sz, sh}}}}}}:
      +n = Gr.U(l)
      +bk = Er.Rep.bank(r)
      +hv = Ln.halves(two)
      (Em.all(Er.Rep.cells(r), l, St.Six.xs(), two, Ln.Halves(two), ds, yb, hv, hl, {==}, clear.six(r), b6, Er.cells(r, l, two, Ln.Halves(two), n, us, ds, hr)), (al, (oc, (oy, (Em.link(l, St.Six.xs(), two, Ln.Halves(two), 48n, q, ds, yb, hv, hl, {==}, {==}, b6, hq),
        (less(bk, l, two, Own.new(r, en, jo, rd), U32.xor(q, 1), yb, cs, oy, oc, Ew.join(l, St.Six.xs(), All.xs(bk), All.xs(bk), two, yb, ds, cs, in.six(bk), in.all(bk), Ew.back(l, St.Six.xs(), two, ds, yb, b6), bt)),
          (Equal.trans(Maybe<&2, U32>, W.Size(cs, 0), W.Size(ds, 0), W.Size(yb, 0), sz, Equal.sym(Maybe<&2, U32>, W.Size(yb, 0), W.Size(ds, 0), Sz.sizes(Ef.Rest(), 0, {==})(n)(us)(ds)(yv)(yb)(e))), shared(cs, ds, yb, sh, (Dr.dry(Ef.Rest(), 1, {==})(n)(us)(ds)(yv)(yb)(e), (Dr.dry(Ef.Rest(), 2, {==})(n)(us)(ds)(yv)(yb)(e), Dr.dry(Ef.Rest(), 3, {==})(n)(us)(ds)(yv)(yb)(e)))))))))))
