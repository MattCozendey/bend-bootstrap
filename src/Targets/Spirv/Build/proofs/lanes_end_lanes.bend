# What the state says of the board of one lane
# ============================================
#
# yb: the buffers when the lane has saved its words. The state between the two halves of its end (Open of ./lanes_lane.bend) says what the numbers mean that Report reads: the offers are those of its task, the bit for a full
# piece is a bit, and the pages are those of its piece.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32.bend as Ut
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/report_text.bend as Y
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_links.bend as Ln
import ./lanes_main.bend as M
import ./lanes_apart.bend as Ap
import ./lanes_make_numbers.bend as Mn
import ./lanes_end_ids.bend as Id
import ./lanes_end_lead.bend as Le
import ./lanes_end_pages.bend as Pg
import ./lanes_end_piece.bend as Pi
import ./lanes_end_report.bend as Er
import ./lanes_end_says.bend as Sa
import ./lanes_end_shown.bend as Sh
import ./lanes_end_step.bend as St
import ./lanes_end_tasks.bend as Ta

def Areas(+two: Nat) -> Ar.Areas():
  Ln.Areas(Ln.Halves(two))

def Rep.me(r: Er.Rep) -> U32:
  Sh.Sees.me(Sh.Rep.sees(r))

def Rep.as(r: Er.Rep) -> U32:
  Sh.Sees.as(Sh.Rep.sees(r))

def Rep.lo(r: Er.Rep) -> U32:
  match r:
    case Er.Rep{_, _, _, _, _, _, lo, _, _, _, _, _, _, _, _, _, _, _}:
      lo

def Rep.p(r: Er.Rep) -> U32:
  match r:
    case Er.Rep{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, p}:
      p

# the words of the lane l
def Saved(+r: Er.Rep, +en: U32, +jo: U32, +rd: U32, +l: Nat, +two: Nat, +yb: Mm.Buffers) -> Data:
  Gc.And(Gc.Le(Sh.Rep.k(r), 8n), Gc.And(V.All(Er.Rep.cells(r), Areas(two), Ln.Start(l, two), yb), V.All(St.Own.cells(Sh.Rep.own(r, en, jo, rd), Nil{}), Areas(two), Ln.Start(l, two), yb)))

def see.of(+r: Er.Rep, +en: U32, +jo: U32, +rd: U32, +l: Nat, +two: Nat, +yb: Mm.Buffers, +v: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(yb, l, two, v), h: Saved(r, en, jo, rd, l, two, yb)) -> Sh.Has(v, two, Sh.Rep.sees(r)):
  match h:
    case (a, (b, c)):
      Sh.sees(r, en, jo, rd, l, two, yb, v, sm, vw, a, b, c)

# Another lane than the first one
# -------------------------------

def one.p(+r: Er.Rep, +en: U32, +jo: U32, +rd: U32, +i: Nat, +two: Nat, +yb: Mm.Buffers, +sm: Sw.Small(two), +me: {Rep.me(r) == Gr.U(1n+i) : U32}, +h: Saved(r, en, jo, rd, 1n+i, two, yb)) -> Sh.All.see(1n+i, two, yb, Sh.Rep.sees(r)):
  +v => vw => (see.of(r, en, jo, rd, 1n+i, two, yb, v, sm, vw, h), (me, Inl{K.le.of_zero(i)}))

def Has.epoch(z: Sh.Sees) -> U32:
  match z:
    case Sh.Sees{_, _, _, _, _, _, _, _, ep, _}:
      ep

def epoch.is(z: Sh.Sees, +v: Mm.Buffers, +two: Nat, +e: U32, h: Sh.Has(v, two, z), a: S.Link.is(v, two, G.At.epoch(), e)) -> {Has.epoch(z) == e : U32}:
  match z h:
    case Sh.Sees{_, _, _, _, _, _, _, _, +ep, _} Tuple{_, Tuple{Tuple{_, Tuple{_, b}}, _}}:
      Id.link.one(v, two, G.At.epoch(), ep, e, b, a)

# the bit for a full piece
def bit(b: Bool) -> {Bool.pick(U32, b, 1, 0) == Me.Bit(b) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def zeros(b: Bool) -> {Bool.pick(U32, b, 0, 0) == 0 : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def full.is(r: Er.Rep, +v: Mm.Buffers, +two: Nat, h: Sh.Has(v, two, Sh.Rep.sees(r)), f: N.Full.right(two, v)) -> Hp.Ex(Bool, b => {Sa.Rep.full(r) == Me.Bit(b) : U32}):
  match r h f:
    case Er.Rep{+b, +me, +as, +rp, +k, +sp, +lo, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p} Tuple{_, Tuple{Tuple{_, Tuple{a, _}}, _}} Inl{f}:
      %Equal.sym(U32, fl, 0, Id.link.one(v, two, G.At.full(), fl, 0, a, f)) : Hp.Ex(Bool, b => {Y.Full(me, _) == Me.Bit(b) : U32})
      (False{}, zeros(U32.is_ne(me, 0)))
    case Er.Rep{+b, +me, +as, +rp, +k, +sp, +lo, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p} Tuple{_, Tuple{Tuple{_, Tuple{a, _}}, _}} Inr{f}:
      %Equal.sym(U32, fl, 1, Id.link.one(v, two, G.At.full(), fl, 1, a, f)) : Hp.Ex(Bool, b => {Y.Full(me, _) == Me.Bit(b) : U32})
      (U32.is_ne(me, 0), bit(U32.is_ne(me, 0)))

# the word of the pieces, for the lane 1 + i: it says where its piece starts, or there is none
def Where(+r: Er.Rep, +i: Nat, +p: U32, +k: U32, +c: U32, +ks: S.Cells) -> Data:
  Gc.Alt(Gc.And({Rep.lo(r) == O.Left(Gr.U(Pg.Page(i, p, c)), 16n) : U32}, Gc.And(Gc.Le(N.Piece.pages(c), 64n), Gc.And({U32.and(O.Right(Rep.p(r), 16n), 255) == k : U32}, Gc.Le(U32.to_nat(k), 63n)))), Gc.And({S.Spaces.of(N.Cells.lanes(ks), 1n+i) == None{} : Maybe<&2, S.Space>}, {Rep.p(r) == 0 : U32}))

def where.told(+r: Er.Rep, +i: Nat, +p: U32, +k: U32, +c: U32, +ks: S.Cells, +x: U32, +hi: Gc.Le(i, 448n), +ex: {Rep.p(r) == x : U32}, +lo: {Rep.lo(r) == Pg.Lo.of(x, i) : U32}, +t: Pi.Told(x, p, k, c), +hk: Gc.Le(U32.to_nat(k), 63n), u: Gc.And({O.Right(64, U32.to_nat(U32.and(c, 31))) == Gr.U(N.Piece.pages(c)) : U32}, Gc.Le(N.Piece.pages(c), 64n))) -> Where(r, i, p, k, c, ks):
  match u:
    case (+a, +b):
      +t2 = {K.p2.fst({U32.and(O.Right(x, 16n), 255) == k : U32}, {O.Right(x, 24n) == c : U32}, K.p2.snd({U32.and(x, 65535) == p : U32}, Pi.Has(x, k, c), t)) : {U32.and(O.Right(x, 16n), 255) == k : U32}}
      Inl{(Equal.trans(U32, Rep.lo(r), Pg.Lo.of(x, i), O.Left(Gr.U(Pg.Page(i, p, c)), 16n), lo, Pg.lo.of(x, i, p, k, c, hi, a, t)), (b, ((%Equal.sym(U32, Rep.p(r), x, ex) : {U32.and(O.Right(_, 16n), 255) == k : U32}; t2), hk)))}

def none.other(c: S.Cells, +i: Nat, h: Hp.Ex(S.Space, s => {N.Cells.lanes(c) == [S.Lane{0n, s}] : List<&2, S.Lane>})) -> {S.Spaces.of(N.Cells.lanes(c), 1n+i) == None{} : Maybe<&2, S.Space>}:
  match h:
    case (+s, e):
      %Equal.sym(List<&2, S.Lane>, N.Cells.lanes(c), [S.Lane{0n, s}], e) : {S.Spaces.of(_, 1n+i) == None{} : Maybe<&2, S.Space>}
      {==}

# LEMMA. x: the word that the lane read
def where.of(+r: Er.Rep, +i: Nat, +p: U32, +k: U32, +c: U32, +ks: S.Cells, +yb: Mm.Buffers, +two: Nat, +b: U32, +hi: Gc.Le(i, 448n), +lo: {Rep.lo(r) == Pg.Lo.of(Rep.p(r), i) : U32}, +a: S.Link.is(yb, two, U32.add(G.At.pieces(), b), Rep.p(r)), h: N.Read.pieces(yb, two, b, p, k, c, ks)) -> Where(r, i, p, k, c, ks):
  match h:
    case Inl{Tuple{+w, Tuple{+hp, Tuple{+hk, +hc}}}}:
      +x = {N.Pieces.word(G.Mode.many(), p, k, c) : U32}
      +e = {Id.link.one(yb, two, U32.add(G.At.pieces(), b), Rep.p(r), x, a, w) : {Rep.p(r) == x : U32}}
      where.told(r, i, p, k, c, ks, x, hi, e, (%e : {Rep.lo(r) == Pg.Lo.of(_, i) : U32}; lo), (%Pi.many(p, k, c) : Pi.Told(_, p, k, c); Pi.told(p, k, c, hp, hk, hc)), hk, Pg.piece(c, hc))
    case Inr{Tuple{w, s}}:
      Inr{(none.other(ks, i, s), Id.link.one(yb, two, U32.add(G.At.pieces(), b), Rep.p(r), 0, a, w))}

# The pages
# ---------

def Made(r: Er.Rep) -> U32:
  match r:
    case Er.Rep{_, _, _, _, _, _, _, +w, _, _, _, _, _, _, _, _, _, _}:
      Y.Rec(w, 11n)

def Rep.old(r: Er.Rep) -> U32:
  match r:
    case Er.Rep{_, _, _, _, _, _, _, _, _, _, _, old, _, _, _, _, _, _}:
      old

def unused(r: Er.Rep, +e: {U32.is_eq(Made(r), U32.add(Sa.Rep.epoch(r), 1)) == False{} : Bool}) -> {Sa.Rep.pages(r) == 0 : U32}:
  match r e:
    case Er.Rep{+b, +me, +as, +rp, +k, +sp, +lo, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p} +e:
      +m = Y.Rec(w, 11n)
      +y = O.Right(U32.add(U32.sub(old, lo), 65535), 16n)
      %Equal.sym(Bool, U32.is_eq(m, U32.add(ep, 1)), False{}, e) : {Bool.pick(U32, U32.is_ne(me, 0), Bool.pick(U32, _, y, 0), 0) == 0 : U32}
      zeros(U32.is_ne(me, 0))

def used(r: Er.Rep, +e: {Made(r) == U32.add(Sa.Rep.epoch(r), 1) : U32}, +n: {U32.is_ne(Rep.me(r), 0) == True{} : Bool}) -> {Sa.Rep.pages(r) == Pg.Count(Rep.old(r), Rep.lo(r)) : U32}:
  match r e n:
    case Er.Rep{+b, +me, +as, +rp, +k, +sp, +lo, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p} +e +n:
      +m = Y.Rec(w, 11n)
      +y = O.Right(U32.add(U32.sub(old, lo), 65535), 16n)
      %Equal.sym(Bool, U32.is_ne(me, 0), True{}, n) : {Bool.pick(U32, _, Bool.pick(U32, U32.is_eq(m, U32.add(ep, 1)), y, 0), 0) == y : U32}
      %Equal.sym(U32, m, U32.add(ep, 1), e) : {Bool.pick(U32, U32.is_eq(_, U32.add(ep, 1)), y, 0) == y : U32}
      %Equal.sym(Bool, U32.is_eq(U32.add(ep, 1), U32.add(ep, 1)), True{}, No.eq.same(U32.add(ep, 1))) : {Bool.pick(U32, _, y, 0) == y : U32}
      {==}

def nothing(+r: Er.Rep, +ks: S.Cells, +i: Nat, +p: U32, +c: U32, +n: {S.Spaces.of(N.Cells.lanes(ks), 1n+i) == None{} : Maybe<&2, S.Space>}, +e: {Sa.Rep.pages(r) == 0 : U32}) -> Pg.Right(Sa.Rep.pages(r), ks, i, p, c):
  %Equal.sym(U32, Sa.Rep.pages(r), 0, e) : Pg.Right(_, ks, i, p, c)
  ({==}, (K.le.of_zero(N.Piece.pages(c)), Inl{n}))

def made.is(r: Er.Rep, +v: Mm.Buffers, +two: Nat, h: Sh.Has(v, two, Sh.Rep.sees(r))) -> S.Link.is(v, two, G.At.made(), Made(r)):
  match r h:
    case Er.Rep{+b, +me, +as, +rp, +k, +sp, +lo, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p} Tuple{_, Tuple{_, Tuple{a, _}}}:
      a

def old.cell(r: Er.Rep, +l: Nat, +two: Nat, +yb: Mm.Buffers, h: V.All(Er.Rep.cells(r), Areas(two), Ln.Start(l, two), yb)) -> {Me.Read(yb, 0, U32.add(Ln.Start(l, two), G.Reg.old())) == Some{Rep.old(r)} : Maybe<&2, U32>}:
  match r h:
    case Er.Rep{+b, +me, +as, +rp, +k, +sp, +lo, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{a, _}, _}}}}}}}}}}}}}}}}:
      a

def old.is(+r: Er.Rep, +l: Nat, +two: Nat, +yb: Mm.Buffers, +v: Mm.Buffers, +x: U32, +sm: Sw.Small(two), +vw: S.View.of(yb, l, two, v), +h: V.All(Er.Rep.cells(r), Areas(two), Ln.Start(l, two), yb), a: S.Control.is(v, G.Reg.old(), x)) -> {Rep.old(r) == x : U32}:
  +j = {U32.add(Ln.Start(l, two), G.Reg.old()) : U32}
  K.some.inj(U32, Rep.old(r), x, Equal.trans(Maybe<&2, U32>, Some{Rep.old(r)}, Me.Read(yb, 0, j), Some{x}, Equal.sym(Maybe<&2, U32>, Me.Read(yb, 0, j), Some{Rep.old(r)}, old.cell(r, l, two, yb, h)), Sc.read.zero(v, yb, Ln.Start(l, two), Sl.Slice.size(two), G.Reg.old(), x, Ln.fits(two, sm), vw, a)))

def spot.in(+y: Rt.Layout, +i: Nat, +p: U32, +c: U32, +s: S.Space, h: N.Piece.has(N.Piece.spot(i, p, c), S.Space.spans(y, s), N.Space.last(s))) -> Gc.And(Gc.Le(Mn.W(Pg.Page(i, p, c)), N.Space.old(s)), Gc.Le(N.Space.old(s), Nat.add(Mn.W(N.Piece.pages(c)), Mn.W(Pg.Page(i, p, c))))):
  match h:
    case (a, _):
      Pg.old.in(y, s, Mn.W(Pg.Page(i, p, c)), Nat.add(Mn.W(N.Piece.pages(c)), Mn.W(Pg.Page(i, p, c))), a)

def counts.of(+o: Nat, +a: Nat, +g: Nat, +n: Mn.Near(o), h: Gc.And(Gc.Le(Mn.W(a), o), Gc.Le(o, Nat.add(Mn.W(g), Mn.W(a))))) -> Pg.Counts(o, a, g, Pg.Count(S.Bytes(o), O.Left(Gr.U(a), 16n))):
  match h:
    case (x, z):
      Pg.count(o, a, g, n, x, z)

def busy.pages(+y: Rt.Layout, +r: Er.Rep, +ks: S.Cells, +i: Nat, +p: U32, +k: U32, +c: U32, +s: S.Space, +n: Mn.Near(N.Space.old(s)), +e: {S.Spaces.of(N.Cells.lanes(ks), 1n+i) == Some{s} : Maybe<&2, S.Space>}, +eq: {Sa.Rep.pages(r) == Pg.Count(Rep.old(r), Rep.lo(r)) : U32}, +eo: {Rep.old(r) == S.Bytes(N.Space.old(s)) : U32},
  +has: N.Piece.has(N.Piece.spot(i, p, c), S.Space.spans(y, s), N.Space.last(s)), w: Where(r, i, p, k, c, ks)) -> Pg.Right(Sa.Rep.pages(r), ks, i, p, c):
  match w:
    case Inl{Tuple{+l, Tuple{+g, _}}}:
      +a = {Pg.Page(i, p, c) : Nat}
      Pg.right.of(Sa.Rep.pages(r), ks, i, p, c, s, e, g, (%Equal.sym(U32, Sa.Rep.pages(r), Pg.Count(Rep.old(r), Rep.lo(r)), eq) : Pg.Counts(N.Space.old(s), a, N.Piece.pages(c), _); %Equal.sym(U32, Rep.old(r), S.Bytes(N.Space.old(s)), eo) : Pg.Counts(N.Space.old(s), a, N.Piece.pages(c), Pg.Count(_, Rep.lo(r)));
        %Equal.sym(U32, Rep.lo(r), O.Left(Gr.U(a), 16n), l) : Pg.Counts(N.Space.old(s), a, N.Piece.pages(c), Pg.Count(S.Bytes(N.Space.old(s)), _)); counts.of(N.Space.old(s), a, N.Piece.pages(c), n, spot.in(y, i, p, c, s, has))))
    case Inr{Tuple{l, _}}:
      K.none.some(S.Space, Pg.Right(Sa.Rep.pages(r), ks, i, p, c), s, Equal.trans(Maybe<&2, S.Space>, None{}, S.Spaces.of(N.Cells.lanes(ks), 1n+i), Some{s}, Equal.sym(Maybe<&2, S.Space>, S.Spaces.of(N.Cells.lanes(ks), 1n+i), None{}, l), e))

def before.not(+x: U32, +m: U32, +e: U32, +em: {m == x : U32}, h: {U32.is_lt(x, U32.inc(e)) == True{} : Bool}) -> {U32.is_eq(m, U32.add(e, 1)) == False{} : Bool}:
  %Equal.sym(U32, U32.add(e, 1), U32.inc(e), Oi.u32.inc_eq(e)) : {U32.is_eq(m, _) == False{} : Bool}
  %Equal.sym(U32, m, x, em) : {U32.is_eq(_, U32.inc(e)) == False{} : Bool}
  No.lt.ne(x, U32.inc(e), h)

# LEMMA. The pages on the board are those of the piece
def pages(+g: N.Prog, +e: U32, +i: Nat, +ks: S.Cells, +yb: Mm.Buffers, +v: Mm.Buffers, +p: U32, +k: U32, +c: U32, +busy: Bool, +r: Er.Rep, +sm: Sw.Small(N.Prog.two(g)), +hi: {U32.is_ne(Rep.me(r), 0) == True{} : Bool}, +me: {Sa.Rep.epoch(r) == e : U32}, +wh: M.Whole(yb, 1), +re: N.Cells.real(N.Prog.layout(g), yb, ks), +vw: S.View.of(yb, 1n+i, N.Prog.two(g), v), +al: V.All(Er.Rep.cells(r), Areas(N.Prog.two(g)), Ln.Start(1n+i, N.Prog.two(g)), yb), +has: Sh.Has(v, N.Prog.two(g), Sh.Rep.sees(r)),
  w: Where(r, i, p, k, c, ks), h: N.Piece.now(g, e, i, ks, yb, v, p, k, c, busy)) -> Pg.Right(Sa.Rep.pages(r), ks, i, p, c):
  match ks h:
    case S.Cells{+m, +shown, +notes, +ss} Inl{Tuple{Tuple{a, _}, Tuple{+s, Tuple{+a1, Tuple{+a2, Tuple{Tuple{a4, _}, _}}}}}}:
      +ks = {S.Cells{m, shown, notes, ss} : S.Cells}
      +em = {Id.link.one(v, N.Prog.two(g), G.At.made(), Made(r), U32.inc(e), made.is(r, v, N.Prog.two(g), has), a) : {Made(r) == U32.inc(e) : U32}}
      busy.pages(N.Prog.layout(g), r, ks, i, p, k, c, s, Pg.old.near(N.Prog.layout(g), yb, ks, 1n+i, s, wh, re, a1), a1, used(r, (%Equal.sym(U32, Sa.Rep.epoch(r), e, me) : {Made(r) == U32.add(_, 1) : U32}; %Equal.sym(U32, U32.add(e, 1), U32.inc(e), Oi.u32.inc_eq(e)) : {Made(r) == _ : U32}; em), hi), old.is(r, 1n+i, N.Prog.two(g), yb, v, S.Bytes(N.Space.old(s)), sm, vw, al, a4), a2, w)
    case S.Cells{+m, +shown, +notes, +ss} Inr{Tuple{Tuple{+x, Tuple{a, b}}, Tuple{+n, _}}}:
      nothing(r, S.Cells{m, shown, notes, ss}, i, p, c, n, unused(r, (%Equal.sym(U32, Sa.Rep.epoch(r), e, me) : {U32.is_eq(Made(r), U32.add(_, 1)) == False{} : Bool}; before.not(x, Made(r), e, Id.link.one(v, N.Prog.two(g), G.At.made(), Made(r), x, made.is(r, v, N.Prog.two(g), has), a), b))))

# LEMMA. A lane without a place among the pieces has no pages
def few(+g: N.Prog, +e: U32, +i: Nat, +ks: S.Cells, +yb: Mm.Buffers, +v: Mm.Buffers, +p: U32, +k: U32, +c: U32, +busy: Bool, +r: Er.Rep, +me: {Sa.Rep.epoch(r) == e : U32}, +has: Sh.Has(v, N.Prog.two(g), Sh.Rep.sees(r)), h: N.Piece.now(g, e, i, ks, yb, v, p, k, c, busy)) -> Gc.Alt(Gc.Le(1n+i, U32.to_nat(k)), {Sa.Rep.pages(r) == 0 : U32}):
  match ks h:
    case S.Cells{_, _, _, _} Inl{Tuple{Tuple{_, l}, _}}:
      Inl{l}
    case S.Cells{_, _, _, _} Inr{Tuple{Tuple{+x, Tuple{a, b}}, _}}:
      Inr{unused(r, (%Equal.sym(U32, Sa.Rep.epoch(r), e, me) : {U32.is_eq(Made(r), U32.add(_, 1)) == False{} : Bool}; before.not(x, Made(r), e, Id.link.one(v, N.Prog.two(g), G.At.made(), Made(r), x, made.is(r, v, N.Prog.two(g), has), a), b)))}

# Whether there is a piece for the lane, when it says that it is free
# -------------------------------------------------------------------

def none.under(b: Bool, +i: Nat, +hm: {U32.to_nat(Gr.U(1n+i)) == 1n+i : Nat}, +e: {U32.is_lt(Gr.U(1n+i), 1) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, K.lt.le(1n+i, 1n, (%hm : {Nat.is_lt(_, 1n) == True{} : Bool}; Equal.trans(Bool, Nat.is_lt(U32.to_nat(Gr.U(1n+i)), 1n), U32.is_lt(Gr.U(1n+i), 1), True{}, Equal.sym(Bool, U32.is_lt(Gr.U(1n+i), 1), Nat.is_lt(U32.to_nat(Gr.U(1n+i)), 1n), Nt.lt.to(Gr.U(1n+i), 1)), e))))
    case False{}:
      {==}

def under.if(b: Bool, +m: Nat, +k: U32, +hm: {U32.to_nat(Gr.U(m)) == m : Nat}, +hk: {U32.is_lt(k, 64) == True{} : Bool}, +e: {U32.is_lt(Gr.U(m), U32.add(k, 1)) == b : Bool}) -> Gc.Alt(Gc.Le(m, U32.to_nat(k)), {b == False{} : Bool}):
  match b:
    case True{}:
      +f = {(%Oi.u32.inc_eq(k) : {Nat.is_lt(U32.to_nat(Gr.U(m)), U32.to_nat(_)) == True{} : Bool}; Equal.trans(Bool, Nat.is_lt(U32.to_nat(Gr.U(m)), U32.to_nat(U32.add(k, 1))), U32.is_lt(Gr.U(m), U32.add(k, 1)), True{}, Equal.sym(Bool, U32.is_lt(Gr.U(m), U32.add(k, 1)), Nat.is_lt(U32.to_nat(Gr.U(m)), U32.to_nat(U32.add(k, 1))), Nt.lt.to(Gr.U(m), U32.add(k, 1))), e)) : {Nat.is_lt(U32.to_nat(Gr.U(m)), U32.to_nat(U32.inc(k))) == True{} : Bool}}
      Inl{K.lt.le(m, 1n+U32.to_nat(k), (%Nt.inc.to(k, 64, hk) : {Nat.is_lt(m, _) == True{} : Bool}; %hm : {Nat.is_lt(_, U32.to_nat(U32.inc(k))) == True{} : Bool}; f))}
    case False{}:
      Inr{{==}}

def Is.under(+m: Nat, +y: U32) -> Bool:
  U32.is_lt(Gr.U(m), U32.add(U32.and(O.Right(y, 16n), 255), 1))

# a lane without a place among the pieces is not free
def not.under(r: Er.Rep, +m: Nat, +me: {Rep.me(r) == Gr.U(m) : U32}, +e: {Is.under(m, Rep.p(r)) == False{} : Bool}) -> {Sh.Is.free(Sh.Rep.sees(r)) == False{} : Bool}:
  match r me e:
    case Er.Rep{+b, +me, +as, +rp, +k, +sp, +lo, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p} +e1 +e:
      +x1 = U32.is_ne(U32.or(me, as), 0)
      +x2 = U32.is_eq(wk, 0) && (U32.is_eq(me, 0) || U32.is_eq(fl, 0))
      %Equal.sym(Bool, U32.is_lt(me, U32.add(U32.and(O.Right(p, 16n), 255), 1)), False{}, (%Equal.sym(U32, me, Gr.U(m), e1) : {U32.is_lt(_, U32.add(U32.and(O.Right(p, 16n), 255), 1)) == False{} : Bool}; e)) : {x1 && (x2 && _) == False{} : Bool}
      %Equal.sym(Bool, Bool.and(x2, False{}), False{}, K.and.f(x2)) : {x1 && _ == False{} : Bool}
      K.and.f(x1)

def Free(+r: Er.Rep, +i: Nat, +k: U32) -> Data:
  Gc.Alt(Gc.Le(1n+i, U32.to_nat(k)), {Sh.Is.free(Sh.Rep.sees(r)) == False{} : Bool})

def free.of(+r: Er.Rep, +i: Nat, +k: U32, +me: {Rep.me(r) == Gr.U(1n+i) : U32}, h: Gc.Alt(Gc.Le(1n+i, U32.to_nat(k)), {Is.under(1n+i, Rep.p(r)) == False{} : Bool})) -> Free(r, i, k):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{a}:
      Inr{not.under(r, 1n+i, me, a)}

def small(+k: U32, +h: Gc.Le(U32.to_nat(k), 63n)) -> {U32.is_lt(k, 64) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(k, 64), Nat.is_lt(U32.to_nat(k), U32.to_nat(64)), Nt.lt.to(k, 64)) : {_ == True{} : Bool}
  K.le.lt(U32.to_nat(k), 64n, h)

def number(+i: Nat, +hi: Gc.Le(2n+i, 64n)) -> {U32.to_nat(Gr.U(1n+i)) == 1n+i : Nat}:
  Mn.small.to(1n+i, K.le.trans(1n+i, 64n, U32.to_nat(65535), K.le.trans(1n+i, 2n+i, 64n, K.le.succ(1n+i, 1n+i, K.le.refl(1n+i)), hi), {==}))

# LEMMA. A lane that says that it is free has a piece
def free(+r: Er.Rep, +i: Nat, +p: U32, +k: U32, +c: U32, +ks: S.Cells, +me: {Rep.me(r) == Gr.U(1n+i) : U32}, +hi: Gc.Le(2n+i, 64n), w: Where(r, i, p, k, c, ks)) -> Free(r, i, k):
  match w:
    case Inl{Tuple{_, Tuple{_, Tuple{+e, +hk}}}}:
      free.of(r, i, k, me, (%Equal.sym(U32, U32.and(O.Right(Rep.p(r), 16n), 255), k, e) : Gc.Alt(Gc.Le(1n+i, U32.to_nat(k)), {U32.is_lt(Gr.U(1n+i), U32.add(_, 1)) == False{} : Bool}); under.if(U32.is_lt(Gr.U(1n+i), U32.add(k, 1)), 1n+i, k, number(i, hi), small(k, hk), {==})))
    case Inr{Tuple{_, +e}}:
      Inr{not.under(r, 1n+i, me, (%Equal.sym(U32, Rep.p(r), 0, e) : {Is.under(1n+i, _) == False{} : Bool}; none.under(U32.is_lt(Gr.U(1n+i), 1), i, number(i, hi), {==})))}

# what its board says of its piece: there is one, or it is not free and has no pages
def Placed(+r: Er.Rep, +i: Nat, +k: U32) -> Data:
  Gc.Alt(Gc.Le(1n+i, U32.to_nat(k)), Gc.And({Sh.Is.free(Sh.Rep.sees(r)) == False{} : Bool}, {Sa.Rep.pages(r) == 0 : U32}))

def placed(+r: Er.Rep, +i: Nat, +k: U32, a: Free(r, i, k), b: Gc.Alt(Gc.Le(1n+i, U32.to_nat(k)), {Sa.Rep.pages(r) == 0 : U32})) -> Placed(r, i, k):
  match a b:
    case Inl{x} _:
      Inl{x}
    case Inr{_} Inl{y}:
      Inl{y}
    case Inr{x} Inr{y}:
      Inr{(x, y)}
