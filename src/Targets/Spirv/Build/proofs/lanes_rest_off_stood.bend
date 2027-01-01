# The place where the program goes on stays in the turn of another lane
# =====================================================================
#
# For ./lanes_rest_off.bend. LEMMA stood: N.Root.stood.far after the turn of a lane from 1 on. The program stops, or it is on the way back to the checkpoint. In both forms it reads its own slice of control, the program, the arrays, and of the memory what LEMMA places and LEMMA under of ./lanes_rest_off_low.bend keep.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_words.bend as Lw
import ../../Link/proofs/state.bend as Ls
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rest_view.bend as Vi
import ./lanes_rest_lane.bend as La
import ./lanes_rest_seen.bend as Sn
import ./lanes_rest_held.bend as Hd
import ./lanes_rest_task.bend as Ta
import ./lanes_rest_past.bend as Pa
import ./lanes_rest_told.bend as Wo
import ./lanes_rest_lines.bend as Li
import ./lanes_rest_boards.bend as Bo
import ./lanes_rest_first.bend as Fi
import ./lanes_rest_cells_told.bend as Td
import ./lanes_rest_off_low.bend as Lo

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

# all that the turn says
def Turn(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +b: Nat) -> Data:
  Gc.And(Gc.And(Re.Step(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w), Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w)), Gc.And(Gc.And(No(Nat.is_eq(l, 0n)), No(Nat.is_eq(0n, l))), Gc.And(Gc.And(Sn.Known(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w), Sn.Parts(g, S.Cells{m, shown, ns, ss})), S.Words.both(Nat.double(b), u, 1, 0n, w, 1, 0n))))

# What stays of the cells
# -----------------------

def new.past(js: H.Spots(), +ps: H.Spots(), +b: Nat, h: Re.Shown.new(js, ps), +p: N.Notes.past(ps, b)) -> N.Notes.past(js, b):
  match js h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{Tuple{_, i}, r}:
      (Pa.in.past(ps, b, a, n, p, i), new.past(rest, ps, b, r, p))

def rest.past(ps: H.Spots(), +b: Nat, h: N.Notes.past(ps, b)) -> N.Notes.past(Re.Places.rest(ps), b):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{_, _}, _} Tuple{_, r}:
      r

# the spans of another lane than the first one
def own.past(ss: List<&2, S.Lane>, +l: Nat, +y: Rt.Layout, +b: Nat, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ne: No(Nat.is_eq(0n, l)), z: Pa.Led(ss), h: N.Others.past(y, b, S.Cells{m, shown, ns, ss})) -> N.Notes.past(Re.Own.spans(ss, l, y), b):
  match ss z h:
    case Nil{} no _:
      Empty.absurd(N.Notes.past(Re.Own.spans(Nil{}, l, y), b), no)
    case Con{S.Lane{+o, +s}, +rest} +z h:
      %Equal.sym(Nat, o, 0n, z) : N.Notes.past(Re.Own.spans(Con{S.Lane{_, s}, rest}, l, y), b)
      %Equal.sym(Bool, Nat.is_eq(0n, l), False{}, ne) : N.Notes.past(S.Spaces.spans(Bool.pick(List<&2, S.Lane>, _, [S.Lane{0n, s}], Re.Lanes.only(rest, l)), y), b)
      Pa.spans.only(rest, l, y, b, Lo.past.right(ns, S.Spaces.spans(rest, y), b, h))

def notes.past(+ns: H.Spots(), +ns2: H.Spots(), +ps: H.Spots(), +b: Nat, +p: N.Notes.past(ps, b), +q: N.Notes.past(ns, b), h: Re.Notes.step(ns, ns2, ps)) -> N.Notes.past(ns2, b):
  match h:
    case Tuple{+js, Tuple{+ks, Tuple{+e, Tuple{a, c}}}}:
      %Equal.sym(H.Spots(), ns2, Ap.app(js, ks), e) : N.Notes.past(_, b)
      Pa.app.past(js, ks, b, new.past(js, ps, b, a, p), Pa.had.past(ks, ns, b, c, q))

def first(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +b: Nat, h: N.Others.past(y, b, S.Cells{m, shown, ns, ss}), +z: Pa.Led(ss)) -> N.Notes.past(ns, b):
  match ss z h:
    case Nil{} no _:
      Empty.absurd(N.Notes.past(ns, b), no)
    case Con{S.Lane{_, _}, +rest} _ h:
      Lo.past.left(ns, S.Spaces.spans(rest, y), b, h)

# LEMMA
def past(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +b: Nat, +ne: No(Nat.is_eq(l, 0n)), +nz: No(Nat.is_eq(0n, l)), +c1: P.Cover(Re.Own.spans(ss2, l, N.Prog.layout(g)), Ap.app(Re.Own.spans(ss, l, N.Prog.layout(g)), gone)), +h: N.Others.past(N.Prog.layout(g), b, S.Cells{m, shown, ns, ss}), st: Re.Step(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w)) -> N.Others.past(N.Prog.layout(g), b, S.Cells{k, shown2, ns2, ss2}):
  match st:
    case Tuple{_, Tuple{_, Tuple{Tuple{Tuple{Tuple{_, Tuple{+la, _}}, Tuple{_, Tuple{+la2, _}}}, Tuple{Tuple{_, +e}, Tuple{Tuple{Tuple{+ne2, _}, Tuple{+had, _}}, _}}}, _}}}:
      +y = N.Prog.layout(g)
      +z1 = Pa.led(y, shown, ns, ss, la)
      +q = first(y, m, shown, ns, ss, b, h, z1)
      +gp = Pa.had.past(gone, ns, b, had, q)
      +op = own.past(ss, l, y, b, m, shown, ns, nz, z1, h)
      Pa.others.past(l, ne, y, b, gone, m, shown, ns, ss, k, shown2, ns2, ss2, z1, Pa.led(y, shown2, ns2, ss2, la2), e, c1, gp, notes.past(ns, ns2, Re.New.places(ss, l, y, gone), b, Pa.app.past(Re.Own.room(ss, l, y), gone, b, rest.past(Re.Own.spans(ss, l, y), b, op), gp), q, ne2), h)

# what the turn shows is in places that it had
def real(js: H.Spots(), +ps: H.Spots(), +shown: H.Spots(), +y: Rt.Layout, +b: Nat, +old: Gc.Le(Rt.Layout.old(y), b), h: Re.Shown.new(js, ps), +p: N.Notes.past(ps, b), s: N.Shown.real(shown, y)) -> N.Shown.real(Ap.app(js, shown), y):
  match js h:
    case Nil{} _:
      s
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{Tuple{o, i}, t}:
      ((o, K.le.trans(Rt.Layout.old(y), b, a, old, Pa.in.past(ps, b, a, n, p, i))), real(rest, ps, shown, y, b, old, t, p, s))

# LEMMA
def others(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +b: Nat, +ne: No(Nat.is_eq(l, 0n)), +nz: No(Nat.is_eq(0n, l)), +c1: P.Cover(Re.Own.spans(ss2, l, N.Prog.layout(g)), Ap.app(Re.Own.spans(ss, l, N.Prog.layout(g)), gone)), h: N.Others.stood(N.Prog.layout(g), b, S.Cells{m, shown, ns, ss}), +st: Re.Step(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w)) -> N.Others.stood(N.Prog.layout(g), b, S.Cells{k, shown2, ns2, ss2}):
  match h st:
    case Tuple{+h, Tuple{+old, +re}} Tuple{_, Tuple{_, Tuple{Tuple{Tuple{Tuple{_, Tuple{+la, _}}, _}, Tuple{Tuple{Tuple{+js, Tuple{+es, +nw}}, _}, Tuple{Tuple{_, Tuple{+had, _}}, _}}}, _}}}:
      +y = N.Prog.layout(g)
      +z1 = Pa.led(y, shown, ns, ss, la)
      +gp = Pa.had.past(gone, ns, b, had, first(y, m, shown, ns, ss, b, h, z1))
      (past(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b, ne, nz, c1, h, st), (old, (%Equal.sym(H.Spots(), shown2, Ap.app(js, shown), es) : N.Shown.real(_, y);
        real(js, Re.New.places(ss, l, y, gone), shown, y, b, old, nw, Pa.app.past(Re.Own.room(ss, l, y), gone, b, rest.past(Re.Own.spans(ss, l, y), b, own.past(ss, l, y, b, m, shown, ns, nz, z1, h)), gp), re))))

# The program stops
# -----------------

def in.app(js: H.Spots(), +ks: H.Spots(), +ps: H.Spots(), +a: Nat, +n: Nat, h: S.In(Ap.app(ks, ps), a, n)) -> S.In(Ap.app(Ap.app(js, ks), ps), a, n):
  match js:
    case Nil{}:
      h
    case Con{Gc.Spot{_, _}, +rest}:
      Inr{in.app(rest, ks, ps, a, n, h)}

def in.more(+y: Rt.Layout, +b: Nat, +js: H.Spots(), +ks: H.Spots(), +ps: H.Spots(), +a: Nat, +n: Nat, h: S.In(Con{Se.Bottom(), Con{N.Check.place(y, b), Ap.app(ks, ps)}}, a, n)) -> S.In(Con{Se.Bottom(), Con{N.Check.place(y, b), Ap.app(Ap.app(js, ks), ps)}}, a, n):
  match h:
    case Inl{i}:
      Inl{i}
    case Inr{Inl{i}}:
      Inr{Inl{i}}
    case Inr{Inr{i}}:
      Inr{Inr{in.app(js, ks, ps, a, n, i)}}

def cover.more(qs: H.Spots(), +y: Rt.Layout, +b: Nat, +js: H.Spots(), +ks: H.Spots(), +ps: H.Spots(), h: P.Cover(qs, Con{Se.Bottom(), Con{N.Check.place(y, b), Ap.app(ks, ps)}})) -> P.Cover(qs, Con{Se.Bottom(), Con{N.Check.place(y, b), Ap.app(Ap.app(js, ks), ps)}}):
  match qs h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{i, r}:
      (in.more(y, b, js, ks, ps, a, n, i), cover.more(rest, y, b, js, ks, ps, r))

def Shown.more(+shown: H.Spots(), +shown2: H.Spots()) -> Data:
  Hp.Ex(H.Spots(), js => {shown2 == Ap.app(js, shown) : H.Spots()})

# the turn takes none of the places away
def covers(+qs: H.Spots(), +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +b: Nat, +e: {S.Spaces.of(ss2, 0n) == S.Spaces.of(ss, 0n) : Maybe<&2, S.Space>}, j: Shown.more(shown, shown2), h: P.Cover(qs, N.Root.places(N.Prog.layout(g), b, S.Cells{m, shown, ns, ss}))) -> P.Cover(qs, N.Root.places(N.Prog.layout(g), b, S.Cells{k, shown2, ns2, ss2})):
  match j:
    case Tuple{+js, +ej}:
      +y = N.Prog.layout(g)
      %Equal.sym(Maybe<&2, S.Space>, S.Spaces.of(ss2, 0n), S.Spaces.of(ss, 0n), e) : P.Cover(qs, Con{Se.Bottom(), Con{N.Check.place(y, b), Ap.app(shown2, N.Space.places(y, _))}})
      %Equal.sym(H.Spots(), shown2, Ap.app(js, shown), ej) : P.Cover(qs, Con{Se.Bottom(), Con{N.Check.place(y, b), Ap.app(_, N.Space.places(y, S.Spaces.of(ss, 0n)))}})
      cover.more(qs, y, b, js, shown, N.Space.places(y, S.Spaces.of(ss, 0n)), h)

def size.same(+v: Mm.Buffers, +x: Mm.Buffers, e: Sc.Buffer.same(x, v, 1)) -> {W.Size(x, 1) == W.Size(v, 1) : Mu()}:
  Equal.cong(Mb(), Mu(), z => W.Size.of(z), Mm.Buffers.at(x, 1), Mm.Buffers.at(v, 1), e)

# x is the view after the turn, v the one before. o: what the program had when it stopped
def Both(+ps: H.Spots(), +v: Mm.Buffers, +x: Mm.Buffers) -> Data:
  Gc.And(Se.Spots.both(ps, v, x), Gc.And({W.Size(x, 1) == W.Size(v, 1) : Mu()}, Gc.And(Sc.Buffer.same(v, x, 2), Gc.And(Sc.Buffer.same(v, x, 3), La.Ctl(v, x)))))

def thru(+o: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +b: U32, a: Sc.Buffer.same(o, v, b), c: Sc.Buffer.same(v, x, b)) -> Sc.Buffer.same(o, x, b):
  Equal.trans(Mb(), Mm.Buffers.at(o, b), Mm.Buffers.at(v, b), Mm.Buffers.at(x, b), a, c)

def held(+ps: H.Spots(), +o: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +two: Nat, t: Both(ps, v, x), h: N.Halted.held(0n, ps, o, v, two)) -> N.Halted.held(0n, ps, o, x, two):
  match t h:
    case Tuple{+b1, Tuple{+sz, Tuple{+b2, Tuple{+b3, +e0}}}} Inl{Tuple{Tuple{+a1, Tuple{a2, a3}}, c}}:
      Inr{({==}, (Se.spots.trans(ps, o, v, x, Se.spots.moved(ps, o, o, v, a1, Se.spots.refl(ps, o)), b1), (Equal.trans(Mu(), W.Size(x, 1), W.Size(v, 1), W.Size(o, 1), sz, Equal.sym(Mu(), W.Size(o, 1), W.Size(v, 1), size.same(v, o, a1))), (thru(o, v, x, 2, a2, b2), (thru(o, v, x, 3, a3, b3), La.right(Nat.sub(Sl.Slice.links(two), 16n), o, v, x, 0, 16n, e0, c))))))}
    case Tuple{+b1, Tuple{+sz, Tuple{+b2, Tuple{+b3, +e0}}}} Inr{Tuple{_, Tuple{a, Tuple{z, Tuple{a2, Tuple{a3, c}}}}}}:
      Inr{({==}, (Se.spots.trans(ps, o, v, x, a, b1), (Equal.trans(Mu(), W.Size(x, 1), W.Size(v, 1), W.Size(o, 1), sz, z), (thru(o, v, x, 2, a2, b2), (thru(o, v, x, 3, a3, b3), La.right(Nat.sub(Sl.Slice.links(two), 16n), o, v, x, 0, 16n, e0, c))))))}

def ctl(+ps: H.Spots(), +v: Mm.Buffers, +x: Mm.Buffers, h: Both(ps, v, x)) -> La.Ctl(v, x):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, e}}}}:
      e

def body(+g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +v: Mm.Buffers, +x: Mm.Buffers, +a: S.Cpu, +z: S.Cpu, +o: Mm.Buffers, +p: Mm.Buffers, +last: Bool, +ps: H.Spots(), +t: Both(ps, v, x), h: N.Halts.body(g, q, c, ck, v, a, z, o, p, 0n, last, ps)) -> N.Halts.body(g, q, c, ck, x, a, z, o, p, 0n, last, ps):
  match h:
    case Tuple{r, Tuple{s, Tuple{Tuple{Tuple{a1, pl}, Tuple{Tuple{a2, a3}, Tuple{a4, Tuple{a5, Tuple{a6, Tuple{Tuple{Tuple{+l, Tuple{l1, l2}}, j1}, Tuple{+ep, Tuple{+la, Tuple{le, Tuple{ll, Tuple{lb, Tuple{+gd, Tuple{lg, ne}}}}}}}}}}}}}, Tuple{a7, a8}}}}:
      +two = N.Prog.two(g)
      +e = ctl(ps, v, x, t)
      (r, (s, (((La.saved(z, v, x, e, a1), pl), ((La.status(0n, two, p, v, x, e, a2), La.unread(last, p, v, x, e, a3)), (La.link(v, x, two, G.At.park(), 0, e, a4), (La.link(v, x, two, 44, 0, e, a5), (La.link(v, x, two, 45, 0, e, a6), (((l, (La.link(v, x, two, 20, l, e, l1), l2)), La.link(v, x, two, 21, 0, e, j1)), (ep, (la, (La.link(v, x, two, G.At.epoch(), ep, e, le), (La.link(v, x, two, G.At.last(), la, e, ll), (lb, (gd, (La.link(v, x, two, G.At.ground(), gd, e, lg), ne))))))))))))), (held(ps, p, v, x, two, t, a7), La.right(4n, p, v, x, 0, Nat.add(Sl.Slice.links(two), 96n), e, a8)))))

def asked(i: Maybe<&2, N.Far>, +f: N.Far, -A: Data, -B: Data, h: N.Asked(i, 0n, f, A), t: A -> B) -> N.Asked(i, 0n, f, B):
  match i h:
    case None{} a:
      t(a)
    case Some{_} Tuple{e, a}:
      (e, t(a))

def Stops(+g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +b: Nat, +ks: S.Cells, +v: Mm.Buffers, +a: S.Cpu, +z: S.Cpu, +o: Mm.Buffers, +p: Mm.Buffers, +last: Bool, +ps: H.Spots()) -> Data:
  Gc.And(P.Cover(ps, N.Root.places(N.Prog.layout(g), b, ks)), N.Halts.body(g, q, c, ck, v, a, z, o, p, 0n, last, ps))

# what the lane 0 sees after the turn
def Sees(+g: N.Prog, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, x => Gc.And(Vi.New(v, w, x), S.View.of(w, 0n, N.Prog.two(g), x)))

def sees(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +b: Nat, +v: Mm.Buffers, vw: S.View.of(u, 0n, N.Prog.two(g), v), t: Turn(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b)) -> Sees(g, v, w):
  match t:
    case Tuple{Tuple{_, se}, Tuple{Tuple{ne, _}, _}}:
      Ta.view(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, 0n, v, ne, {==}, se, vw)

def shared(+u: Mm.Buffers, +two: Nat, +v: Mm.Buffers, h: S.View.of(u, 0n, two, v)) -> Sc.Shared.same(v, u):
  match h:
    case Tuple{_, Tuple{_, s}}:
      s

# the sizes of the memory
def size(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +nz: No(Nat.is_eq(0n, l)), +kn: Sn.Known(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w), +pa: Sn.Parts(g, S.Cells{m, shown, ns, ss})) -> {W.Size(w, 1) == W.Size(u, 1) : Mu()}:
  Hd.size(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, kn, Sn.low(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, 0n, 1n, {==}, Inl{nz}, kn, pa))

def both(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +b: Nat, +ps: H.Spots(), +v: Mm.Buffers, +x: Mm.Buffers, +sv: Sc.Shared.same(v, u), new: Vi.New(v, w, x), cv: P.Cover(ps, N.Root.places(N.Prog.layout(g), b, S.Cells{m, shown, ns, ss})), t: Turn(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b)) -> Both(ps, v, x):
  match new t:
    case Tuple{+e0, +sx} Tuple{_, Tuple{Tuple{+ne, +nz}, Tuple{Tuple{+kn, +pa}, +un}}}:
      +e1 = Hd.one(v, u, sv)
      +e2 = Hd.one(x, w, sx)
      (Sn.moves(ps, u, w, v, x, e1, e2, Lo.cover(ps, N.Root.places(N.Prog.layout(g), b, S.Cells{m, shown, ns, ss}), u, w, cv, Lo.places(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b, ne, kn, pa, un))),
        (K.trans3(Mu(), W.Size(x, 1), W.Size(w, 1), W.Size(u, 1), W.Size(v, 1), size.same(w, x, e2), size(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, nz, kn, pa), Equal.sym(Mu(), W.Size(v, 1), W.Size(u, 1), size.same(u, v, e1))),
          (Hd.arrays(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, v, x, ne, kn, sv, sx), (Hd.program(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, v, x, kn, sv, sx), e0))))

def of.same(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +b: Nat, t: Turn(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b)) -> Gc.And({S.Spaces.of(ss2, 0n) == S.Spaces.of(ss, 0n) : Maybe<&2, S.Space>}, Shown.more(shown, shown2)):
  match t:
    case Tuple{Tuple{st, Tuple{_, Tuple{_, Tuple{_, Tuple{+js, Tuple{e, _}}}}}}, Tuple{Tuple{_, nz}, _}}:
      (Fi.spaces.of(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, 0n, nz, st), (js, e))

def stops(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +b: Nat, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +v: Mm.Buffers, +x: Mm.Buffers, +a: S.Cpu, +z: S.Cpu, +o: Mm.Buffers, +p: Mm.Buffers, +last: Bool, +ps: H.Spots(), +sv: Sc.Shared.same(v, u), +new: Vi.New(v, w, x), +t: Turn(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b), h: Stops(g, q, c, ck, b, S.Cells{m, shown, ns, ss}, v, a, z, o, p, last, ps), s: Gc.And({S.Spaces.of(ss2, 0n) == S.Spaces.of(ss, 0n) : Maybe<&2, S.Space>}, Shown.more(shown, shown2))) -> Stops(g, q, c, ck, b, S.Cells{k, shown2, ns2, ss2}, x, a, z, o, p, last, ps):
  match h s:
    case Tuple{+cv, d} Tuple{+e, j}:
      (covers(ps, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b, e, j, cv), body(g, q, c, ck, v, x, a, z, o, p, last, ps, both(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b, ps, v, x, sv, new, cv, t), d))

def Halted(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +b: Nat, +ks: S.Cells, +bs: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, 0n, N.Prog.two(g), v), N.Halts.first.far(i, g, q, c, ck, b, ks, v)))

def halted.seen(+i: Maybe<&2, N.Far>, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +b: Nat, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +v: Mm.Buffers, +sv: Sc.Shared.same(v, u), +t: Turn(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b), h: N.Halts.first.far(i, g, q, c, ck, b, S.Cells{m, shown, ns, ss}, v), e: Sees(g, v, w)) -> Halted(i, g, q, c, ck, b, S.Cells{k, shown2, ns2, ss2}, w):
  match h e:
    case Tuple{+a, Tuple{+z, Tuple{+o, Tuple{+p, Tuple{+last, Tuple{+ps, d}}}}}} Tuple{+x, Tuple{+new, y}}:
      (x, (y, (a, (z, (o, (p, (last, (ps, asked(i, N.Far.on{False{}, 0n, last}, Stops(g, q, c, ck, b, S.Cells{m, shown, ns, ss}, v, a, z, o, p, last, ps), Stops(g, q, c, ck, b, S.Cells{k, shown2, ns2, ss2}, x, a, z, o, p, last, ps), d, r => stops(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b, q, c, ck, v, x, a, z, o, p, last, ps, sv, new, t, r, of.same(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b, t)))))))))))

# LEMMA
def halted(+i: Maybe<&2, N.Far>, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +b: Nat, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +t: Turn(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b), h: Halted(i, g, q, c, ck, b, S.Cells{m, shown, ns, ss}, u)) -> Halted(i, g, q, c, ck, b, S.Cells{k, shown2, ns2, ss2}, w):
  match h:
    case Tuple{+v, Tuple{+vw, d}}:
      halted.seen(i, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b, q, c, ck, v, shared(u, N.Prog.two(g), v, vw), t, d, sees(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b, v, vw, t))
