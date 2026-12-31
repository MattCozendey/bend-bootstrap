# A lane takes an offer: all cases of the state
# =============================================
#
# The state says of a free lane that gets an offer: it has no memory of this epoch or an idle room (Idle), it has made its room or none (Has), and its piece is a note or in its room (Due). Four of these cases are real, or fewer: here
# each other one is excluded, and the two that are left are noted and had of ./lanes_enter_piece.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as D0
import ../../../../Shared/proofs/u32.bend as Ut
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../tuning.bend as Tune
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/operand.bend as O
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Lr
import ./lanes_apart.bend as Ap
import ./lanes_holds.bend as H
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/refs.bend as Rf
import ./lanes_enter.bend as E
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ../../Link/proofs/frames.bend as Fm
import ../../Link/proofs/writes.bend as Wr
import ../../Link/proofs/turn.bend as Tu
import ./lanes_words.bend as Lw
import ./lanes_watch.bend as Wa
import ./lanes_jumps.bend as J
import ./lanes_show.bend as Shw
import ./lanes_clean_code.bend as Cc
import ./lanes_fresh_code.bend as Fc
import ./lanes_begin.bend as Be
import ./lanes_again.bend as Ag
import ./lanes_topped.bend as Td2
import ./lanes_make_numbers.bend as Mn
import ./lanes_enter_control.bend as Ec1
import ./lanes_enter_places.bend as Pl
import ./lanes_enter_begin.bend as Eb
import ./lanes_enter_again.bend as Ea
import ./lanes_enter_first.bend as Ef
import ./lanes_enter_counted.bend as Ec
import ./lanes_enter_memory.bend as Em
import ./lanes_enter_pass.bend as Ep
import ./lanes_enter_begins.bend as Eb0
import ./lanes_enter_numbers.bend as En
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../Machine/impl.bend as Ma
import ./lanes_steps.bend as T
import ./lanes_clean.bend as Cl
import ./lanes_pieces.bend as P
import ./lanes_atop.bend as At
import ./lanes_note_law.bend as Nl
import ./lanes_enter_top.bend as Et
import ./lanes_enter_law.bend as Lx
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_then.bend as T1
import ../../Machine/proofs/decides_text.bend as Y
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/work_over_text.bend as Ov
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/enter_ends.bend as Ee
import ./lanes_areas.bend as Ar
import ./lanes_enter_drops.bend as Dr
import ./lanes_left_law.bend as Ll
import ./lanes_decide_enter.bend as De
import ./lanes_enter_join.bend as Ej
import ./lanes_enter_kept.bend as Ek
import ./lanes_enter_outcome.bend as Oc
import ./lanes_enter_quiet.bend as Qu
import ./lanes_enter_ready.bend as Rd
import ./lanes_enter_starts.bend as Es
import ./lanes_enter_twice.bend as Tw
import ./lanes_links.bend as Ln
import ./lanes_takes_on.bend as To
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_due_places.bend as Dp
import ./lanes_enter_whole.bend as Ew
import ./lanes_enter_step.bend as Es2
import ./lanes_first.bend as Fi
import ./lanes_gather.bend as Ga
import ./lanes_sees.bend as Se
import ../../Machine/proofs/park_words.bend as Pw
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_enter_state.bend as Es3
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ./lanes_enter_had.bend as Eh
import ./lanes_enter_piece.bend as Ec2

def Xs() -> Data:
  List<&2, U32>

def Lanes() -> Data:
  List<&2, S.Lane>

# What the state says
# -------------------

def Before(+v: Mm.Buffers, +two: Nat, +e: U32) -> Data:
  Hp.Ex(U32, x => Gc.And(S.Link.is(v, two, G.At.made(), x), S.Yes(U32.is_lt(x, U32.inc(e)))))

def Rests(+n: Lr.Nums, +v: Mm.Buffers, +ss: Lanes(), +i: Nat) -> Data:
  Hp.Ex(S.Space, s => Gc.And(Ap.Of(ss, 1n+i, s), Gc.And(N.Space.idle(n, v, s), Hp.Ex(Nat, a => Hp.Ex(Nat, x => Eh.Counts(n, v, s, a, x))))))

def Idle(+n: Lr.Nums, +v: Mm.Buffers, +two: Nat, +e: U32, +ss: Lanes(), +i: Nat) -> Data:
  Gc.Alt(Gc.And(Before(v, two, e), Fc.Blank(n, v, Nt.Wd.raw{Nil{}})), Rests(n, v, ss, i))

def Pieced(+s: S.Space, +i: Nat, +p: U32, +c: U32) -> Data:
  N.Piece.has(N.Piece.spot(i, p, c), S.Space.spans(Tune.layout(), s), N.Space.last(s))

def Has(+v: Mm.Buffers, +two: Nat, +e: U32, +ss: Lanes(), +i: Nat, +p: U32, +c: U32) -> Data:
  Gc.Alt(Gc.And(S.Link.is(v, two, G.At.made(), U32.inc(e)), Hp.Ex(S.Space, s => Gc.And(Ap.Of(ss, 1n+i, s), Gc.And(Pieced(s, i, p, c), Gc.Le(1n+Ap.Space.old(s), N.Space.last(s)))))),
    Gc.And(Before(v, two, e), {S.Spaces.of(ss, 1n+i) == None{} : Maybe<&2, S.Space>}))

def Due(+ss: Lanes(), +notes: H.Spots(), +i: Nat, +p: U32, +c: U32) -> Data:
  Gc.Alt(N.Notes.have(notes, N.Piece.spot(i, p, c)), Hp.Ex(S.Space, s => Gc.And(Ap.Of(ss, 1n+i, s), Pieced(s, i, p, c))))

# p0, c0: the pieces of now. The lane read p and c: they are the same, or only the first lane has memory
def Same(+ss: Lanes(), +i: Nat, +p: U32, +c: U32, +p0: U32, +c0: U32) -> Data:
  Gc.Alt(Gc.And({p0 == p : U32}, {c0 == c : U32}), {S.Spaces.of(ss, 1n+i) == None{} : Maybe<&2, S.Space>})

# The cases that are none
# -----------------------

def none.of(-G: Type, +ss: Lanes(), +l: Nat, +s: S.Space, +e: {S.Spaces.of(ss, l) == None{} : Maybe<&2, S.Space>}, +h: Ap.Of(ss, l, s)) -> G:
  K.none.some(S.Space, G, s, Equal.trans(Maybe<&2, S.Space>, None{}, S.Spaces.of(ss, l), Some{s}, Equal.sym(Maybe<&2, S.Space>, S.Spaces.of(ss, l), None{}, e), h))

def same.of(+ss: Lanes(), +l: Nat, +s: S.Space, +z: S.Space, +h: Ap.Of(ss, l, s), +g: Ap.Of(ss, l, z)) -> {s == z : S.Space}:
  K.some.inj(S.Space, s, z, Equal.trans(Maybe<&2, S.Space>, Some{s}, S.Spaces.of(ss, l), Some{z}, Equal.sym(Maybe<&2, S.Space>, S.Spaces.of(ss, l), Some{s}, h), g))

# a room of this epoch is none of an epoch before
def made.not(-G: Type, +v: Mm.Buffers, +two: Nat, +e: U32, +h: S.Link.is(v, two, G.At.made(), U32.inc(e)), b: Before(v, two, e)) -> G:
  (+x, (+l, +lt)) = b
  +j = J.Link.word(two, G.At.made())
  +z = {K.some.inj(U32, x, U32.inc(e), Equal.trans(Maybe<&2, U32>, Some{x}, Me.Read(v, 0, j), Some{U32.inc(e)}, Equal.sym(Maybe<&2, U32>, Me.Read(v, 0, j), Some{x}, l), h)) : {x == U32.inc(e) : U32}}
  +y = U32.inc(e)
  +t = {(%z : {U32.is_lt(_, y) == True{} : Bool}; lt) : {U32.is_lt(y, y) == True{} : Bool}}
  K.ff(G, Equal.trans(Bool, False{}, U32.is_lt(y, y), True{}, Equal.sym(Bool, U32.is_lt(y, y), False{}, Q.lt.not(y, y, t)), t))

def above.not(-G: Type, +w: Nat, h: Gc.Le(960n+w, w)) -> G:
  K.ff(G, Equal.trans(Bool, False{}, Nat.is_lt(w, 960n+w), True{}, Equal.sym(Bool, Nat.is_lt(w, 960n+w), False{}, Q.nle(960n+w, w, h)), K.le.lt(w, 960n+w, K.le.right(959n, 1n+w))))

def over.not(-G: Type, +w: Nat, +a: Nat, +t: Nat, +lo: Gc.Le(a, w), +hi: Gc.Le(960n+w, t), h: Gc.Alt(Gc.Le(t, w), Gc.Le(960n+w, a))) -> G:
  match h:
    case Inl{+x}:
      above.not(G, w, K.le.trans(960n+w, t, w, hi, x))
    case Inr{+x}:
      above.not(G, w, K.le.trans(960n+w, a, w, x, lo))

def watch.pieced(s: S.Space, +i: Nat, +p: U32, +c: U32, h: Pieced(s, i, p, c)) -> Gc.And(Gc.Le(En.Place(i, p, c), Ar.Watch(s)), Gc.Le(960n+Ar.Watch(s), Nat.add(En.Words(c), En.Place(i, p, c)))):
  match s h:
    case S.Space{+start, +lim, +base, +old, +r, +la} Tuple{Tuple{a, _}, _}:
      a

# a piece with a room in it is no note
def note.not(-G: Type, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +i: Nat, +s: S.Space, +p: U32, +c: U32, +st: Ar.Stands(Tune.layout(), m, shown, notes, ss), +hc: Mn.Class(c), +of: Ap.Of(ss, 1n+i, s), +hs: Pieced(s, i, p, c), +hh: N.Notes.have(notes, N.Piece.spot(i, p, c))) -> G:
  +y = Tune.layout()
  +a = En.Place(i, p, c)
  +nw = En.Words(c)
  +w = Ar.Watch(s)
  +x = {watch.pieced(s, i, p, c, hs) : Gc.And(Gc.Le(a, w), Gc.Le(960n+w, Nat.add(nw, a)))}
  over.not(G, w, a, Nat.add(nw, a), K.p2.fst(Gc.Le(a, w), Gc.Le(960n+w, Nat.add(nw, a)), x), K.p2.snd(Gc.Le(a, w), Gc.Le(960n+w, Nat.add(nw, a)), x),
    Ar.note.front(y, m, shown, notes, ss, st, 1n+i, s, of, a, nw, w, 960n, Es3.have.has(notes, a, nw, hh), Ar.watch.in(y, s)))

# The two that are left
# ---------------------

def room.of(+n: Lr.Nums, +v: Mm.Buffers, +ss: Lanes(), +i: Nat, s: S.Space, +p: U32, +c: U32, +a: Nat, +x: Nat, +of: Ap.Of(ss, 1n+i, s), +ix: N.Space.idle(n, v, s), +cn: Eh.Counts(n, v, s, a, x), +le: Gc.Le(1n+Ap.Space.old(s), N.Space.last(s)), h: Pieced(s, i, p, c)) -> Ec2.Room(n, v, ss, i, p, c, a, x, s):
  (_, e) = h
  (of, ((ix, cn), (le, e)))

def fits.of(+m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +i: Nat, +s: S.Space, +q: Nat, +st: Dp.Stands(Tune.layout(), m, shown, notes, ss, q), +of: Ap.Of(ss, 1n+i, s)) -> S.Space.fit(Tune.layout(), s):
  Ep.fit.of(ss, Tune.layout(), 1n+i, s, of, Ec2.stands.fits(m, shown, notes, ss, q, st))

def Goal(+i: Nat, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Ec2.Goal(i, vs, bs)

# its room is made, and s is the one that rests
def made(+i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +q: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +e: U32, +vs: Xs(), +vs0: Xs(), +us: Xs(), +p: U32, +k: U32, +c: U32, +id: Nat, +o: S.Offer, +fs: S.Frames(), +at: U32, +b: Bool, +lt: U32, +md: U32, +p0: U32, +c0: U32, +cx: Ec2.Ctx(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e), +rc: Ec2.Rec(n, m, shown, notes, ss, id, o, fs, at), +en: Ew.Enters(i, two, b, p, k, c, lt, md, vs0, bs, id, us), +pa: Ec2.Passes(i, vs, vs0, bs, lt), +pc: Es3.Pieces(i, p, k, c), +hc: Mn.Class(c), +hd: S.Link.is(v, two, G.At.made(), U32.inc(e)), +s: S.Space, +a: Nat, +x: Nat, +of: Ap.Of(ss, 1n+i, s), +ix: N.Space.idle(n, v, s), +cn: Eh.Counts(n, v, s, a, x), +le: Gc.Le(1n+Ap.Space.old(s), N.Space.last(s)),
  +h0: Pieced(s, i, p0, c0), sa: Same(ss, i, p, c, p0, c0), du: Due(ss, notes, i, p, c)) -> Goal(i, vs, bs):
  match sa du:
    case Inr{+e0} _:
      none.of(Goal(i, vs, bs), ss, 1n+i, s, e0, of)
    case Inl{Tuple{+ep, +ek}} Inl{+hh}:
      +st = {Ec2.ctx.stands(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, cx) : Dp.Stands(Tune.layout(), m, shown, notes, ss, q)}
      +s0 = K.p2.fst(Ar.Stands(Tune.layout(), m, shown, notes, ss), Gc.And(Ap.Within(Ap.app(shown, Ap.app(notes, S.Spaces.spans(ss, Tune.layout()))), 0n, Dp.Total(q)), Gc.Le(Ar.Top(ss), Dp.Total(q))), st)
      +h1 = {(%ep : Pieced(s, i, _, c); (%ek : Pieced(s, i, p0, _); h0)) : Pieced(s, i, p, c)}
      note.not(Goal(i, vs, bs), m, shown, notes, ss, i, s, p, c, s0, hc, of, h1, hh)
    case Inl{_} Inr{Tuple{+z, Tuple{+og, +hz}}}:
      +es = {same.of(ss, 1n+i, z, s, og, of) : {z == s : S.Space}}
      +h1 = {(%es : Pieced(_, i, p, c); hz) : Pieced(s, i, p, c)}
      Ec2.had(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, vs, vs0, us, p, k, c, id, o, fs, at, b, lt, md, s, a, x, cx, rc, room.of(n, v, ss, i, s, p, c, a, x, of, ix, cn, le, h1), en, pa, pc, hd, fits.of(m, shown, notes, ss, i, s, q, Ec2.ctx.stands(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, cx), of))

# it has none
def new(+i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +q: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +e: U32, +vs: Xs(), +vs0: Xs(), +us: Xs(), +p: U32, +k: U32, +c: U32, +id: Nat, +o: S.Offer, +fs: S.Frames(), +at: U32, +b: Bool, +lt: U32, +md: U32, +mk: U32, +cx: Ec2.Ctx(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e), +rc: Ec2.Rec(n, m, shown, notes, ss, id, o, fs, at), +en: Ew.Enters(i, two, b, p, k, c, lt, md, vs0, bs, id, us), +pa: Ec2.Passes(i, vs, vs0, bs, lt), +pc: Es3.Pieces(i, p, k, c), +hd: S.Link.is(v, two, G.At.made(), mk), +lm: {U32.is_lt(mk, U32.inc(e)) == True{} : Bool}, +bl: Fc.Blank(n, v, Nt.Wd.raw{Nil{}}), +no: {S.Spaces.of(ss, 1n+i) == None{} : Maybe<&2, S.Space>}, du: Due(ss, notes, i, p, c)) -> Goal(i, vs, bs):
  match du:
    case Inl{+hh}:
      Ec2.noted(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, vs, vs0, us, p, k, c, id, o, fs, at, b, lt, md, mk, cx, rc, en, pa, pc, hd, lm, bl, hh)
    case Inr{Tuple{+s, Tuple{+of, _}}}:
      none.of(Goal(i, vs, bs), ss, 1n+i, s, no, of)

# LEMMA: the lane takes the offer, in each state
def takes(+i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +q: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +e: U32, +vs: Xs(), +vs0: Xs(), +us: Xs(), +p: U32, +k: U32, +c: U32, +id: Nat, +o: S.Offer, +fs: S.Frames(), +at: U32, +b: Bool, +lt: U32, +md: U32, +p0: U32, +c0: U32, +cx: Ec2.Ctx(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e), +rc: Ec2.Rec(n, m, shown, notes, ss, id, o, fs, at), +en: Ew.Enters(i, two, b, p, k, c, lt, md, vs0, bs, id, us), +pa: Ec2.Passes(i, vs, vs0, bs, lt), +pc: Es3.Pieces(i, p, k, c), +hc: Mn.Class(c), il: Idle(n, v, two, e, ss, i), ha: Has(v, two, e, ss, i, p0, c0), +sa: Same(ss, i, p, c, p0, c0), +du: Due(ss, notes, i, p, c)) -> Goal(i, vs, bs):
  match il ha:
    case Inl{Tuple{+be, _}} Inl{Tuple{+hd, _}}:
      made.not(Goal(i, vs, bs), v, two, e, hd, be)
    case Inl{Tuple{Tuple{+x, Tuple{+hd, +lm}}, +bl}} Inr{Tuple{_, +no}}:
      new(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, vs, vs0, us, p, k, c, id, o, fs, at, b, lt, md, x, cx, rc, en, pa, pc, hd, lm, bl, no, du)
    case Inr{Tuple{+s, Tuple{+of, _}}} Inr{Tuple{_, +no}}:
      none.of(Goal(i, vs, bs), ss, 1n+i, s, no, of)
    case Inr{Tuple{+s, Tuple{+of, Tuple{+ix, Tuple{+a, Tuple{+x, +cn}}}}}} Inl{Tuple{+hd, Tuple{+z, Tuple{+og, Tuple{+hz, +le}}}}}:
      +es = {same.of(ss, 1n+i, z, s, og, of) : {z == s : S.Space}}
      made(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, vs, vs0, us, p, k, c, id, o, fs, at, b, lt, md, p0, c0, cx, rc, en, pa, pc, hc, hd, s, a, x, of, ix, cn, (%es : Gc.Le(1n+Ap.Space.old(_), N.Space.last(_)); le), (%es : Pieced(_, i, p0, c0); hz), sa, du)
