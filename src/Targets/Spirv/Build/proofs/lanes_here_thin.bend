# At its call the lane knows only its own cells and the shown ones
# ================================================================
#
# ./lanes_here_state.bend puts a lane at its call, with the cells of all lanes. The rule of ./lanes_kept_rule.bend lets a turn load a word of each place that the cells name, also of a note or of another lane. A turn loads none of those:
# the same place at the call holds with fewer cells, the shown ones ks and no other (Thin), and so the rule for them allows less.
# LEMMA first: for the first lane. LEMMA piece: for the lane 1 + j. The premises are those of ./lanes_here_state.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Runtime/proofs/lane_reserve.bend as Rv
import ../../Model/shared/memory.bend as Mm
import ../../Link/proofs/layout.bend as Ly
import ../../tuning.bend as Tn
import ./lane_funs.bend as La
import ./lane_named.bend as Nm
import ./seen_law/marks.bend as Mk
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ./lanes_says.bend as Sy
import ./lanes_turns.bend as Tu
import ./lanes_meets.bend as Mt
import ./lanes_stands_watch.bend as Wt
import ./lanes_stands_first.bend as Fi
import ./lanes_stands_now.bend as No
import ./lanes_stands_piece.bend as Pi
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lane_called.bend as Lc
import ./lanes_stands_home.bend as Sh
import ./lanes_here_state.bend as Hr
import ./lanes_follow.bend as Fo
import ./lanes_program.bend as Pr
import ../../Link/proofs/rel.bend as Lr
import ./lanes_words.bend as Lw

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

def Lanes() -> Data:
  List<&2, S.Lane>

def Bls() -> Data:
  List<&2, Fl.Block>

def Pts() -> Data:
  List<&2, Fs.Part>

def Mine(l: Nat, +s: S.Space) -> Lanes():
  match l:
    case 0n:
      [S.Lane{0n, s}]
    case 1n+_:
      Nil{}

# the cells of the lane l: the memory m, the shown cells ks, and its own words
def Thin(+l: Nat, +m: Words(), +ks: Spots(), +s: S.Space) -> S.Cells:
  S.Cells{m, ks, Nil{}, Mine(l, s)}

# Fewer places
# ------------

def fit.one(+y: Rt.Layout, +s: S.Space, +rest: Lanes(), h: S.Spaces.fit(Con{S.Lane{0n, s}, rest}, y)) -> S.Spaces.fit([S.Lane{0n, s}], y):
  (a, _) = h
  (a, Unit{})

def last.one(+y: Rt.Layout, +ks: Spots(), +notes: Spots(), s: S.Space, +rest: Lanes(), h: S.Cells.last(y, ks, notes, Con{S.Lane{0n, s}, rest})) -> S.Cells.last(y, ks, Nil{}, [S.Lane{0n, s}]):
  match s h:
    case S.Space{_, _, _, +old, _, _} Tuple{a, Tuple{b, _}}:
      (a, (b, (Unit{}, Unit{})))

def order.one(+y: Rt.Layout, s: S.Space, +rest: Lanes(), h: N.Spaces.order(Con{S.Lane{0n, s}, rest}, y)) -> N.Spaces.order([S.Lane{0n, s}], y):
  match s h:
    case S.Space{_, _, _, _, _, _} Tuple{a, _}:
      (a, Unit{})

def pages.one(+y: Rt.Layout, s: S.Space, +rest: Lanes(), h: N.Spaces.pages(Con{S.Lane{0n, s}, rest}, y)) -> N.Spaces.pages([S.Lane{0n, s}], y):
  match s h:
    case S.Space{_, _, _, _, _, _} Tuple{a, Tuple{b, _}}:
      (a, (b, Unit{}))

def are.one(+ks: Spots(), +notes: Spots(), +sp: Spots(), +rs: Spots(), h: P.Are(Con{S.Low.words(), Ap.app(ks, Ap.app(notes, Ap.app(sp, rs)))})) -> P.Are(Con{S.Low.words(), Ap.app(ks, Ap.app(sp, Nil{}))}):
  match h:
    case Tuple{a, t}:
      +y2 = Ap.app(sp, rs)
      +x2 = Ap.app(notes, y2)
      +a1 = {Ap.apart.app(ks, x2, 0n, 4n, a) : Gc.And(Hp.Spots.apart(ks, 0n, 4n), Hp.Spots.apart(x2, 0n, 4n))}
      +a2 = {Ap.apart.app(notes, y2, 0n, 4n, L.snd(Hp.Spots.apart(ks, 0n, 4n), Hp.Spots.apart(x2, 0n, 4n), a1)) : Gc.And(Hp.Spots.apart(notes, 0n, 4n), Hp.Spots.apart(y2, 0n, 4n))}
      +a3 = {Ap.apart.app(sp, rs, 0n, 4n, L.snd(Hp.Spots.apart(notes, 0n, 4n), Hp.Spots.apart(y2, 0n, 4n), a2)) : Gc.And(Hp.Spots.apart(sp, 0n, 4n), Hp.Spots.apart(rs, 0n, 4n))}
      +t1 = {P.are.split(ks, x2, t) : P.Split(ks, x2)}
      +t2 = {P.are.split(notes, y2, P.Split.b(ks, x2, t1)) : P.Split(notes, y2)}
      +t3 = {P.are.split(sp, rs, P.Split.b(notes, y2, t2)) : P.Split(sp, rs)}
      +c1 = {Ap.apart.right(ks, notes, y2, P.Split.c(ks, x2, t1)) : Gc.And(Ap.Apart(ks, notes), Ap.Apart(ks, y2))}
      +c2 = {Ap.apart.right(ks, sp, rs, L.snd(Ap.Apart(ks, notes), Ap.Apart(ks, y2), c1)) : Gc.And(Ap.Apart(ks, sp), Ap.Apart(ks, rs))}
      (P.apart.join(ks, Ap.app(sp, Nil{}), 0n, 4n, L.fst(Hp.Spots.apart(ks, 0n, 4n), Hp.Spots.apart(x2, 0n, 4n), a1), P.apart.join(sp, Nil{}, 0n, 4n, L.fst(Hp.Spots.apart(sp, 0n, 4n), Hp.Spots.apart(rs, 0n, 4n), a3), Unit{})),
        P.are.join(ks, Ap.app(sp, Nil{}), P.Split.a(ks, x2, t1), P.are.join(sp, Nil{}, P.Split.a(sp, rs, t3), Unit{}, Pi.apart.nil(sp)), P.apart.both(ks, sp, Nil{}, L.fst(Ap.Apart(ks, sp), Ap.Apart(ks, rs), c2), Pi.apart.nil(ks))))

def fine.one(+y: Rt.Layout, +m: Words(), +ks: Spots(), +notes: Spots(), +s: S.Space, +rest: Lanes(), h: S.Cells.fine(y, S.Cells{m, ks, notes, Con{S.Lane{0n, s}, rest}})) -> S.Cells.fine(y, S.Cells{m, ks, Nil{}, [S.Lane{0n, s}]}):
  (f, (l, +a)) = h
  (fit.one(y, s, rest, f), (last.one(y, ks, notes, s, rest, l), P.are.is(Con{S.Low.words(), Ap.app(ks, Ap.app(S.Space.spans(y, s), Nil{}))}, are.one(ks, notes, S.Space.spans(y, s), S.Spaces.spans(rest, y), P.are.of(Con{S.Low.words(), Ap.app(ks, Ap.app(notes, Ap.app(S.Space.spans(y, s), S.Spaces.spans(rest, y))))}, a)))))

def past.one(+ks: Spots(), +notes: Spots(), +sp: Spots(), +rs: Spots(), h: Lc.Past(Ap.app(ks, Ap.app(notes, Ap.app(sp, rs))), 32n)) -> Lc.Past(Ap.app(ks, Ap.app(sp, Nil{})), 32n):
  +y2 = Ap.app(sp, rs)
  +x2 = Ap.app(notes, y2)
  +a1 = {Lc.past.app(ks, x2, 32n, h) : Gc.And(Lc.Past(ks, 32n), Lc.Past(x2, 32n))}
  +a2 = {Lc.past.app(notes, y2, 32n, L.snd(Lc.Past(ks, 32n), Lc.Past(x2, 32n), a1)) : Gc.And(Lc.Past(notes, 32n), Lc.Past(y2, 32n))}
  +a3 = {Lc.past.app(sp, rs, 32n, L.snd(Lc.Past(notes, 32n), Lc.Past(y2, 32n), a2)) : Gc.And(Lc.Past(sp, 32n), Lc.Past(rs, 32n))}
  Lc.past.join(ks, Ap.app(sp, Nil{}), 32n, L.fst(Lc.Past(ks, 32n), Lc.Past(x2, 32n), a1), Lc.past.join(sp, Nil{}, 32n, L.fst(Lc.Past(sp, 32n), Lc.Past(rs, 32n), a3), Unit{}))

# a call does not say the places of others
def calls.any(g: N.Prog, +l: Nat, +c: Ss.Call, +k: Nt.Wd, z: S.Cpu, +u: Mm.Buffers, +m: Words(), +ks: Spots(), +notes: Spots(), +ss: Lanes(), +ns2: Spots(), +ss2: Lanes(), +s: S.Space, a: N.Prog.calls(g, l, c, k, z, u, S.Cells{m, ks, notes, ss}, s)) -> N.Prog.calls(g, l, c, k, z, u, S.Cells{m, ks, ns2, ss2}, s):
  match g z a:
    case N.Prog{_, _, _, _, _, _} S.Cpu{_, _, _, _, _} a:
      a

# The first lane
# --------------

def given.one(+bs: S.Blocks(), +ns: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +max: Nat, +st: Bls(), +ps: Pts(), +c: Ss.Call, +k: Nt.Wd, +z: S.Cpu, +u: Mm.Buffers, +m: Words(), +ks: Spots(), +notes: Spots(),
  +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +rest: Lanes(), +s: S.Space, h: No.Given(bs, ns, y, top, two, ms, max, st, ps, c, k, z, u, m, ks, notes, own, es, xs, Con{S.Lane{0n, s}, rest}, s)) -> No.Given(bs, ns, y, top, two, ms, max, st, ps, c, k, z, u, m, ks, Nil{}, own, es, xs, [S.Lane{0n, s}], s):
  (pa, (mo, (fi, (od, (pg, (wa, (eb, (sl, a)))))))) = h
  (past.one(ks, notes, S.Space.spans(y, s), S.Spaces.spans(rest, y), pa), (mo, (fine.one(y, m, ks, notes, s, rest, fi), (order.one(y, s, rest, od), (pages.one(y, s, rest, pg), (wa, (eb, (sl, calls.any(N.Prog{bs, ns, y, top, two, ms}, 0n, c, k, z, u, m, ks, notes, Con{S.Lane{0n, s}, rest}, Nil{}, [S.Lane{0n, s}], s, a)))))))))

def listed(+bs: S.Blocks(), +ns: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +c: Ss.Call, +k: Nt.Wd, +z: S.Cpu, +u: Mm.Buffers, +m: Words(), +ks: Spots(), +notes: Spots(),
  +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +ss: List<&2, S.Lane>, +s: S.Space, +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>, wd: Sh.Wide(y), hd: Hp.Ex(List<&2, S.Lane>, rest => {ss == Con{S.Lane{0n, s}, rest} : List<&2, S.Lane>}), +lm: N.Root.limits(ss, y, q, ck), +h: No.Given(bs, ns, y, top, two, ms, N.Pages.most(), st, ps, c, k, z, u, m, ks, notes, own, es, xs, ss, s)) ->
  No.Aim(N.Prog{bs, ns, y, top, two, ms}, Ss.Fix{y, Gc.Lim.none{}, N.Pages.most(), st, ps}, c, z, u, S.Cells{m, ks, Nil{}, [S.Lane{0n, s}]}, s, k, Wt.Trees(No.Kinds(own, c, es, xs))):
  match hd:
    case Tuple{+rest, +e}:
      No.stands.here(bs, ns, y, top, two, ms, N.Pages.most(), {==}, st, ps, c, k, z, u, m, ks, Nil{}, own, es, xs, Nil{}, s, wd, No.based(y, rest, s, q, ck, (%e : N.Root.limits(_, y, q, ck); lm)), given.one(bs, ns, y, top, two, ms, N.Pages.most(), st, ps, c, k, z, u, m, ks, notes, own, es, xs, rest, s, (%e : No.Given(bs, ns, y, top, two, ms, N.Pages.most(), st, ps, c, k, z, u, m, ks, notes, own, es, xs, _, s); h)))

def fixed(+bs: S.Blocks(), +ns: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +c: Ss.Call, +k: Nt.Wd, +z: S.Cpu, +v: Mm.Buffers, +u: Mm.Buffers, +m0: Words(), +shown: Spots(), +m: Words(), +ks: Spots(), +notes: Spots(),
  +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +ys: N.Halfs(), +ss: List<&2, S.Lane>, +s: S.Space, +q: Ss.Fix, +mo: U32, +p: U32, +kk: U32, +cl: U32, +ck: Maybe<&2, Ss.Call>,
  fa: No.Facts(N.Prog{bs, ns, y, top, two, ms}, q, S.Cells{m0, shown, notes, ss}, v, mo, p, kk, cl, ck), +of: {S.Spaces.of(ss, 0n) == Some{s} : Maybe<&2, S.Space>}, +mr: Hp.Spots.more(ks, shown), wa: No.Watches(own, c, k, es, xs, m, ks, s),
  a: N.Prog.calls(N.Prog{bs, ns, y, top, two, ms}, 0n, c, k, z, u, S.Cells{m, ks, notes, ss}, s), +sl: Fi.Slice(N.Prog{bs, ns, y, top, two, ms}, Ss.Fix{y, Gc.Lim.none{}, N.Pages.most(), st, ps}, u, m), eb: {bs == Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, N.Pages.most(), st, ps}) : S.Blocks()}) ->
  No.Aim(N.Prog{bs, ns, y, top, two, ms}, Ss.Fix{y, Gc.Lim.none{}, N.Pages.most(), st, ps}, c, z, u, S.Cells{m, ks, Nil{}, [S.Lane{0n, s}]}, s, k, Wt.Trees(No.Kinds(own, c, es, xs))):
  (+fi, (od, ((+cn, (pg, lm)), (+pi, +ly)))) = fa
  +g = {N.Prog{bs, ns, y, top, two, ms} : N.Prog}
  +cs = {S.Cells{m0, shown, notes, ss} : S.Cells}
  +f2 = {No.fine(y, ks, m, cs, mr, fi) : S.Cells.fine(y, S.Cells{m, ks, notes, ss})}
  listed(bs, ns, y, top, two, ms, st, ps, c, k, z, u, m, ks, notes, own, es, xs, ss, s, q, ck, Sh.wide(y, ly), No.of.head(y, shown, notes, ss, s, No.last.of(y, m0, shown, notes, ss, fi), of), lm,
    (No.past(y, ks, m, cs, mr, Sh.past(g, q, cs, v, mo, p, kk, cl, ck, ly, No.fit.of(y, cs, fi), cn, pi)), (Sh.more(g, q, cs, v, mo, p, kk, cl, ck, 0n, s, ly, of, cn, pi), (f2, (od, (pg, (wa, (eb, (sl, a)))))))))

def stands(g: N.Prog, x: Ss.Fix, cs: S.Cells, +v: Mm.Buffers, +mo: U32, +p: U32, +kk: U32, +cl: U32, +ck: Maybe<&2, Ss.Call>, +q: Ss.Fix, +s: S.Space, +c: Ss.Call, +k: Nt.Wd, +z: S.Cpu, +u: Mm.Buffers, +m: Words(), +ks: Spots(),
  +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +ys: N.Halfs(), +w: Mm.Buffers, +two: Nat,
  fa: No.Facts(g, q, cs, v, mo, p, kk, cl, ck), of: {S.Spaces.of(N.Cells.lanes(cs), 0n) == Some{s} : Maybe<&2, S.Space>}, mr: Hp.Spots.more(ks, Se.Cells.shown(cs)), wa: N.Task.words(own, c, k, es, xs, ys, w, two, Se.Cells.seen(cs, m, ks), s),
  a: N.Prog.calls(g, 0n, c, k, z, u, Se.Cells.seen(cs, m, ks), s), +sl: Fi.Slice(g, No.Big(x), u, m)) -> Fi.Here(g, No.Big(x), c, z, u, S.Cells{m, ks, Nil{}, [S.Lane{0n, s}]}, s, k, Wt.Trees(No.Kinds(own, c, es, xs))):
  match g x cs fa of mr wa a sl:
    case N.Prog{+bs, +ns, +y, +top, +tw, +ms} Ss.Fix{+y2, _, _, +st, +ps} S.Cells{+m0, +shown, +notes, +ss} fa +of +mr wa a +sl:
      +e = {L.fst({y2 == y : Rt.Layout}, {bs == Ss.Fix.bs(Ss.Fix{y2, Gc.Lim.none{}, N.Pages.most(), st, ps}) : S.Blocks()}, No.same.of(bs, ns, y, top, tw, ms, Ss.Fix{y2, Gc.Lim.none{}, N.Pages.most(), st, ps}, u, m, sl)) : {y2 == y : Rt.Layout}}
      +eb = {L.snd({y2 == y : Rt.Layout}, {bs == Ss.Fix.bs(Ss.Fix{y2, Gc.Lim.none{}, N.Pages.most(), st, ps}) : S.Blocks()}, No.same.of(bs, ns, y, top, tw, ms, Ss.Fix{y2, Gc.Lim.none{}, N.Pages.most(), st, ps}, u, m, sl)) : {bs == Ss.Fix.bs(Ss.Fix{y2, Gc.Lim.none{}, N.Pages.most(), st, ps}) : S.Blocks()}}
      %Equal.sym(Rt.Layout, y2, y, e) : Fi.Here(N.Prog{bs, ns, y, top, tw, ms}, Ss.Fix{_, Gc.Lim.none{}, N.Pages.most(), st, ps}, c, z, u, S.Cells{m, ks, Nil{}, [S.Lane{0n, s}]}, s, k, Wt.Trees(No.Kinds(own, c, es, xs)))
      fixed(bs, ns, y, top, tw, ms, st, ps, c, k, z, v, u, m0, shown, m, ks, notes, own, es, xs, ys, ss, s, q, mo, p, kk, cl, ck, fa, of, mr, No.watches(own, c, k, es, xs, ys, w, two, m, ks, notes, ss, s, wa), a,
        (%e : Fi.Slice(N.Prog{bs, ns, y, top, tw, ms}, Ss.Fix{_, Gc.Lim.none{}, N.Pages.most(), st, ps}, u, m); sl), eb)

def first(g: N.Prog, x: Ss.Fix, cs: S.Cells, +v: Mm.Buffers, +mo: U32, +p: U32, +kk: U32, +cl: U32, +ck: Maybe<&2, Ss.Call>, +q: Ss.Fix, +s: S.Space, +c: Ss.Call, +k: Nt.Wd, +z: S.Cpu, +u: Mm.Buffers, +m: Words(), +ks: Spots(),
  +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +ys: N.Halfs(), +w: Mm.Buffers, +two: Nat,
  fa: No.Facts(g, q, cs, v, mo, p, kk, cl, ck), of: {S.Spaces.of(N.Cells.lanes(cs), 0n) == Some{s} : Maybe<&2, S.Space>}, mr: Hp.Spots.more(ks, Se.Cells.shown(cs)), wa: N.Task.words(own, c, k, es, xs, ys, w, two, Se.Cells.seen(cs, m, ks), s),
  a: N.Prog.calls(g, 0n, c, k, z, u, Se.Cells.seen(cs, m, ks), s), sl: Fi.Slice(g, Hr.With(x, N.Pages.most()), u, m), few: Hr.Fix.few(x), fi: Nm.Fix.fine(x), sc: N.Scan.none(u, N.Prog.two(g)), t: S.Call.suits(N.Prog.blocks(g), c)) ->
  Hr.At(g, Hr.With(x, N.Pages.most()), 0n, c, k, m, s, Wt.Trees(No.Kinds(own, c, es, xs)), z, u, Thin(0n, m, ks, s)):
  match g x cs fa of mr wa a sl few fi sc t:
    case N.Prog{+bs, +ns, +y, +top, +tw, +ms} Ss.Fix{+y2, +l2, +n2, +st, +ps} S.Cells{+m0, +shown, +notes, +ss} +fa +of +mr +wa +a +sl +few +fi sc +t:
      +r = {No.same.of(bs, ns, y, top, tw, ms, Ss.Fix{y2, Gc.Lim.none{}, N.Pages.most(), st, ps}, u, m, sl) : Gc.And({y2 == y : Rt.Layout}, {bs == La.Blocks(st, ps) : S.Blocks()})}
      +e = {L.fst({y2 == y : Rt.Layout}, {bs == La.Blocks(st, ps) : S.Blocks()}, r) : {y2 == y : Rt.Layout}}
      +eb = {L.snd({y2 == y : Rt.Layout}, {bs == La.Blocks(st, ps) : S.Blocks()}, r) : {bs == La.Blocks(st, ps) : S.Blocks()}}
      +g = {N.Prog{bs, ns, y, top, tw, ms} : N.Prog}
      Hr.here(g, y2, N.Pages.most(), st, ps, 0n, c, k, m, s, Wt.Trees(No.Kinds(own, c, es, xs)), z, u, ks, Nil{}, [S.Lane{0n, s}], eb, Equal.trans(Rt.Layout, y2, y, Tn.layout(), e, Hr.layout.of(g, q, S.Cells{m0, shown, notes, ss}, v, mo, p, kk, cl, ck, fa)), few, fi,
        Hr.plain(st, ps, Hr.named.of(y2, N.Pages.most(), st, ps, fi), few, c), t, sc, Hr.holds.of(own, c, k, es, xs, m, ks, s, No.watches(own, c, k, es, xs, ys, w, two, m, ks, notes, ss, s, wa)), calls.any(g, 0n, c, k, z, u, m, ks, notes, ss, Nil{}, [S.Lane{0n, s}], s, a),
        stands(g, Ss.Fix{y2, l2, n2, st, ps}, S.Cells{m0, shown, notes, ss}, v, mo, p, kk, cl, ck, q, s, c, k, z, u, m, ks, own, es, xs, ys, w, two, fa, of, mr, wa, a, sl))

# The lane 1 + j
# --------------

def apart.one(+sp: Spots(), +ks: Spots(), +y: Rt.Layout, +notes: Spots(), +ss: Lanes(), +l: Nat, h: P.Free(sp, y, ks, notes, ss, l)) -> Ap.Apart(sp, Ap.app(ks, Nil{})):
  (a, _) = h
  P.apart.both(sp, ks, Nil{}, a, Pi.apart.nil(sp))

def fixed.piece(+bs: S.Blocks(), +ns: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +st: List<&2, Fl.Block>, +bps: List<&2, Fs.Part>, +j: Nat, +c: Ss.Call, +k: Nt.Wd, +z: S.Cpu, +u: Mm.Buffers, +v: Mm.Buffers, +m0: Words(), +shown: Spots(), +m: Words(), +ks: Spots(), +notes: Spots(), +ss: Lanes(), +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +s: S.Space, +sq: Ss.Fix, +mo: U32, +p: U32, +kk: U32, +cl: U32, +ck: Maybe<&2, Ss.Call>,
  fa: No.Facts(N.Prog{bs, ns, y, top, two, ms}, sq, S.Cells{m0, shown, notes, ss}, v, mo, p, kk, cl, ck), he: N.Helper.far(1n+j, y, u, ks, s), +of: Ap.Of(ss, 1n+j, s), +mr: Hp.Spots.more(ks, shown), wa: No.Watches(own, c, k, es, xs, m, ks, s), a: N.Prog.calls(N.Prog{bs, ns, y, top, two, ms}, 1n+j, c, k, z, u, S.Cells{m, ks, notes, ss}, s),
  +eb: {bs == Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, 0n, st, bps}) : S.Blocks()}, +sl: Pi.Slice(N.Prog{bs, ns, y, top, two, ms}, Ss.Fix{y, Gc.Lim.none{}, 0n, st, bps}, j, u, m)) -> Hp.Ex(Nat, pg => Pi.Here(N.Prog{bs, ns, y, top, two, ms}, Ss.Fix{y, Gc.Lim.none{}, pg, st, bps}, 1n+j, c, z, u, S.Cells{m, ks, Nil{}, Nil{}}, s, k, Wt.Trees(No.Kinds(own, c, es, xs)))):
  (+fi, (od, ((+cn, (pg, _)), (+pi, +ly)))) = fa
  ((+q, +pq), +hi) = he
  +g = {N.Prog{bs, ns, y, top, two, ms} : N.Prog}
  +cs = {S.Cells{m0, shown, notes, ss} : S.Cells}
  +t = {Pi.Total(U32.to_nat(q)) : Nat}
  +sp = {S.Space.spans(y, s) : Spots()}
  +f2 = {No.fine(y, ks, m, cs, mr, fi) : S.Cells.fine(y, S.Cells{m, ks, notes, ss})}
  +pa = {No.past(y, ks, m, cs, mr, Sh.past(g, sq, cs, v, mo, p, kk, cl, ck, ly, No.fit.of(y, cs, fi), cn, pi)) : Lc.Past(Ap.app(ks, Ap.app(notes, P.Spans(ss, y))), 32n)}
  +wi = {Pi.within.app(ks, sp, t, Pi.inside(Ap.app(ks, sp), u, q, pq, hi)) : Gc.And(Ap.Within(ks, 0n, t), Ap.Within(sp, 0n, t))}
  +ps = {Lc.past.app(ks, Ap.app(notes, P.Spans(ss, y)), 32n, pa) : Gc.And(Lc.Past(ks, 32n), Lc.Past(Ap.app(notes, P.Spans(ss, y)), 32n))}
  Pi.stands.at(bs, ns, y, top, two, ms, st, bps, j, c, k, z, u, m, ks, Nil{}, Nil{}, own, es, xs, q, s, Sh.wide(y, ly), eb, sl, pq, (Lc.past.join(ks, Nil{}, 32n, L.fst(Lc.Past(ks, 32n), Lc.Past(Ap.app(notes, P.Spans(ss, y)), 32n), ps), Unit{}), Pi.within.join(ks, Nil{}, t, L.fst(Ap.Within(ks, 0n, t), Ap.Within(sp, 0n, t), wi), Unit{})),
    (Pi.per.of(ss, y, 1n+j, s, of, No.fit.of(y, cs, fi), od, pg), (Sh.more(g, sq, cs, v, mo, p, kk, cl, ck, 1n+j, s, ly, of, cn, pi), ((Pi.spans.past(y, j, ks, notes, ss, s, of, pa), L.snd(Ap.Within(ks, 0n, t), Ap.Within(sp, 0n, t), wi)), (apart.one(sp, ks, y, notes, ss, 1n+j, P.free.own(y, m, ks, notes, ss, 1n+j, s, of, f2)), (wa, calls.any(g, 1n+j, c, k, z, u, m, ks, notes, ss, Nil{}, Nil{}, s, a)))))))

def stands.piece(g: N.Prog, x: Ss.Fix, cs: S.Cells, +j: Nat, +v: Mm.Buffers, +mo: U32, +p: U32, +kk: U32, +cl: U32, +ck: Maybe<&2, Ss.Call>, +sq: Ss.Fix, +s: S.Space, +c: Ss.Call, +k: Nt.Wd, +z: S.Cpu, +u: Mm.Buffers, +m: Words(), +ks: Spots(),
  +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +ys: N.Halfs(), +w: Mm.Buffers, +two: Nat,
  fa: No.Facts(g, sq, cs, v, mo, p, kk, cl, ck), he: N.Helper.far(1n+j, N.Prog.layout(g), u, ks, s), of: {S.Spaces.of(N.Cells.lanes(cs), 1n+j) == Some{s} : Maybe<&2, S.Space>}, mr: Hp.Spots.more(ks, Se.Cells.shown(cs)), wa: N.Task.words(own, c, k, es, xs, ys, w, two, Se.Cells.seen(cs, m, ks), s),
  a: N.Prog.calls(g, 1n+j, c, k, z, u, Se.Cells.seen(cs, m, ks), s), sl: Pi.Slice(g, Pi.With(x, 0n), j, u, m)) -> Hp.Ex(Nat, pg => Pi.Here(g, Pi.With(x, pg), 1n+j, c, z, u, S.Cells{m, ks, Nil{}, Nil{}}, s, k, Wt.Trees(No.Kinds(own, c, es, xs)))):
  match g x cs fa he of mr wa a sl:
    case N.Prog{+bs, +ns, +y, +top, +tw, +ms} Ss.Fix{+y2, _, _, +st, +ps} S.Cells{+m0, +shown, +notes, +ss} fa he +of +mr wa a +sl:
      +r = {Pi.same.of(bs, ns, y, top, tw, ms, Ss.Fix{y2, Gc.Lim.none{}, 0n, st, ps}, j, u, m, sl) : Gc.And({y2 == y : Rt.Layout}, {bs == Ss.Fix.bs(Ss.Fix{y2, Gc.Lim.none{}, 0n, st, ps}) : S.Blocks()})}
      +e = {L.fst({y2 == y : Rt.Layout}, {bs == Ss.Fix.bs(Ss.Fix{y2, Gc.Lim.none{}, 0n, st, ps}) : S.Blocks()}, r) : {y2 == y : Rt.Layout}}
      %Equal.sym(Rt.Layout, y2, y, e) : Hp.Ex(Nat, pg => Pi.Here(N.Prog{bs, ns, y, top, tw, ms}, Ss.Fix{_, Gc.Lim.none{}, pg, st, ps}, 1n+j, c, z, u, S.Cells{m, ks, Nil{}, Nil{}}, s, k, Wt.Trees(No.Kinds(own, c, es, xs))))
      fixed.piece(bs, ns, y, top, tw, ms, st, ps, j, c, k, z, u, v, m0, shown, m, ks, notes, ss, own, es, xs, s, sq, mo, p, kk, cl, ck, fa, he, of, mr, No.watches(own, c, k, es, xs, ys, w, two, m, ks, notes, ss, s, wa), a,
        L.snd({y2 == y : Rt.Layout}, {bs == Ss.Fix.bs(Ss.Fix{y2, Gc.Lim.none{}, 0n, st, ps}) : S.Blocks()}, r), (%e : Pi.Slice(N.Prog{bs, ns, y, top, tw, ms}, Ss.Fix{_, Gc.Lim.none{}, 0n, st, ps}, j, u, m); sl))

def piece.of(+g: N.Prog, +y2: Rt.Layout, +st: Bls(), +ps: Pts(), +j: Nat, +c: Ss.Call, +k: Nt.Wd, +m: Words(), +s: S.Space, +zs: Gc.Tree, +z: S.Cpu, +u: Mm.Buffers, +m0: Words(), +shown: Spots(), +ks: Spots(), +notes: Spots(), +ss: List<&2, S.Lane>, +y: Rt.Layout,
  +eg: {N.Prog.blocks(g) == La.Blocks(st, ps) : S.Blocks()}, +e: {y2 == Tn.layout() : Rt.Layout}, +few: La.Few(st), +fi: Nm.Fix.fine(Ss.Fix{y2, Gc.Lim.none{}, 0n, st, ps}), +p: Hr.Plain(La.Blocks(st, ps), c), +t: S.Call.suits(N.Prog.blocks(g), c), +sc: N.Scan.none(u, N.Prog.two(g)),
  +wh: Sy.Watch.holds(zs, m, S.Space.lay(s), ks, S.Space.watch(s, 0n)), +a: N.Prog.calls(g, 1n+j, c, k, z, u, S.Cells{m, ks, notes, ss}, s),
  sd: Hp.Ex(Nat, pg => Pi.Here(g, Ss.Fix{y2, Gc.Lim.none{}, pg, st, ps}, 1n+j, c, z, u, S.Cells{m, ks, Nil{}, Nil{}}, s, k, zs))) ->
  Hp.Ex(Nat, pg => Hr.At(g, Ss.Fix{y2, Gc.Lim.none{}, pg, st, ps}, 1n+j, c, k, m, s, zs, z, u, Thin(1n+j, m, ks, s))):
  match sd:
    case Tuple{+pg, h}:
      (pg, Hr.here(g, y2, pg, st, ps, 1n+j, c, k, m, s, zs, z, u, ks, Nil{}, Nil{}, eg, e, few, fi, p, t, sc, wh, calls.any(g, 1n+j, c, k, z, u, m, ks, notes, ss, Nil{}, Nil{}, s, a), h))

# LEMMA. pg: the pages up to the end of its piece
def piece(g: N.Prog, x: Ss.Fix, cs: S.Cells, +j: Nat, +v: Mm.Buffers, +mo: U32, +p: U32, +kk: U32, +cl: U32, +ck: Maybe<&2, Ss.Call>, +q: Ss.Fix, +s: S.Space, +c: Ss.Call, +k: Nt.Wd, +z: S.Cpu, +u: Mm.Buffers, +m: Words(), +ks: Spots(),
  +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +ys: N.Halfs(), +w: Mm.Buffers, +two: Nat,
  fa: No.Facts(g, q, cs, v, mo, p, kk, cl, ck), he: N.Helper.far(1n+j, N.Prog.layout(g), u, ks, s), of: {S.Spaces.of(N.Cells.lanes(cs), 1n+j) == Some{s} : Maybe<&2, S.Space>}, mr: Hp.Spots.more(ks, Se.Cells.shown(cs)), wa: N.Task.words(own, c, k, es, xs, ys, w, two, Se.Cells.seen(cs, m, ks), s),
  a: N.Prog.calls(g, 1n+j, c, k, z, u, Se.Cells.seen(cs, m, ks), s), sl: Pi.Slice(g, Hr.With(x, 0n), j, u, m), few: Hr.Fix.few(x), fi: Nm.Fix.fine(x), sc: N.Scan.none(u, N.Prog.two(g)), t: S.Call.suits(N.Prog.blocks(g), c)) ->
  Hp.Ex(Nat, pg => Hr.At(g, Hr.With(x, pg), 1n+j, c, k, m, s, Wt.Trees(No.Kinds(own, c, es, xs)), z, u, Thin(1n+j, m, ks, s))):
  match g x cs fa he of mr wa a sl few fi sc t:
    case N.Prog{+bs, +ns, +y, +top, +tw, +ms} Ss.Fix{+y2, +l2, +n2, +st, +ps} S.Cells{+m0, +shown, +notes, +ss} +fa he +of +mr +wa +a +sl +few +fi sc +t:
      +r = {Pi.same.of(bs, ns, y, top, tw, ms, Ss.Fix{y2, Gc.Lim.none{}, 0n, st, ps}, j, u, m, sl) : Gc.And({y2 == y : Rt.Layout}, {bs == La.Blocks(st, ps) : S.Blocks()})}
      +e = {L.fst({y2 == y : Rt.Layout}, {bs == La.Blocks(st, ps) : S.Blocks()}, r) : {y2 == y : Rt.Layout}}
      +eb = {L.snd({y2 == y : Rt.Layout}, {bs == La.Blocks(st, ps) : S.Blocks()}, r) : {bs == La.Blocks(st, ps) : S.Blocks()}}
      +g = {N.Prog{bs, ns, y, top, tw, ms} : N.Prog}
      piece.of(g, y2, st, ps, j, c, k, m, s, Wt.Trees(No.Kinds(own, c, es, xs)), z, u, m0, shown, ks, notes, ss, y, eb, Equal.trans(Rt.Layout, y2, y, Tn.layout(), e, Hr.layout.of(g, q, S.Cells{m0, shown, notes, ss}, v, mo, p, kk, cl, ck, fa)), few, fi,
        Hr.plain(st, ps, Hr.named.of(y2, 0n, st, ps, fi), few, c), t, sc, Hr.holds.of(own, c, k, es, xs, m, ks, s, No.watches(own, c, k, es, xs, ys, w, two, m, ks, notes, ss, s, wa)), a,
        stands.piece(g, Ss.Fix{y2, l2, n2, st, ps}, S.Cells{m0, shown, notes, ss}, j, v, mo, p, kk, cl, ck, q, s, c, k, z, u, m, ks, own, es, xs, ys, w, two, fa, he, of, mr, wa, a, sl))
