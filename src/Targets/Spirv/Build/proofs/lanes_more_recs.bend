# The records of the new entries
# ==============================
#
#   news    LEMMA: each new entry has its record in the notes
#   olds    LEMMA: the new records are no old ones
#   recs    LEMMA: the clauses of N.Since that the new records need

import Base
import Base
import ./lanes_apart.bend as Ap
import ./lanes_areas.bend as Ard
import ../../../../Compiler/Flow/impl.bend as Fl
import ./lanes_fewer.bend as Fw
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./lanes_holds.bend as H
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ./lanes_known_on.bend as Ko
import ../../../../Shared/proofs/lin.bend as Li
import ../../Model/shared/memory.bend as Mm
import ./lanes_more_state.bend as Mo
import ./lanes_shows_memory.bend as My
import ./lanes_more_zeros.bend as Mze
import ./lanes_now.bend as N
import ./lanes_shows_pads.bend as Pa
import ./lanes_shows_records.bend as Re
import ./lanes_records_kept.bend as Rk
import ./lanes_records_links.bend as Rl
import ./lanes_records.bend as Rs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ./lanes_state.bend as S
import ./lanes_shows_spans.bend as Spn
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ssp
import ./lanes_watch.bend as Wa

def Ids() -> Data:
  List<&2, Nat>

def New(+xs: Rl.News(), +a: Nat) -> Ids():
  S.Entries.ids(Rl.Entries(xs, a))

# a new entry waits for a lane
def open.same(xs: Rl.News(), +a: Nat) -> {S.Entries.open(Rl.Entries(xs, a)) == New(xs, a) : Ids()}:
  match xs:
    case Nil{}:
      {==}
    case Con{Rl.New.offer{+of, +fs, +m, +c, +fl, +fh, +fw}, +rest}:
      %open.same(rest, Nat.add(6n, a)) : {S.Entries.open(Rl.Entries(Con{Rl.New.offer{of, fs, m, c, fl, fh, fw}, rest}, a)) == Con{a, _} : Ids()}
      {==}
    case Con{Rl.New.closed{+of, +fs, +m, +c, +fl, +fh, +fw}, +rest}:
      open.same(rest, a)

def made(xs: Rl.News(), +a: Nat, +ns: H.Spots()) -> N.Noted(New(xs, a), Rk.All.notes(Rl.Ones(xs), a, ns)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{Rl.New.offer{+of, +fs, +m, +c, +fl, +fh, +fw}, +rest}:
      (Re.notes.more(Rl.Ones(rest), Nat.add(6n, a), Con{Gc.Spot{a, 6n}, ns}, a, 6n, Inl{({==}, {==})}), made(rest, Nat.add(6n, a), Con{Gc.Spot{a, 6n}, ns}))
    case Con{Rl.New.closed{+of, +fs, +m, +c, +fl, +fh, +fw}, +rest}:
      made(rest, a, ns)

# LEMMA
def news(+ps2: Rs.Ones(), +xs: Rl.News(), +qs: Rs.Ones(), +hp: Nat, +hq: Pa.Quiet(ps2), +hr: Pa.Quiet(qs)) -> N.Noted(New(xs, hp), My.Notes(ps2, xs, qs, hp)):
  %Equal.sym(H.Spots(), Rk.All.notes(My.Es(ps2, xs, qs), hp, Nil{}), Rk.All.notes(Rl.Ones(xs), hp, Nil{}), Pa.notes(ps2, Rl.Ones(xs), qs, hp, Nil{}, hq, hr)) : N.Noted(New(xs, hp), _)
  made(xs, hp, Nil{})

# The old notes
# -------------

def other.if(b: Bool, +id: Nat, +x: Nat, +k: Nat, +e: {Nat.is_eq(id, x) == b : Bool}, +s: Gc.Le(1n, k), h: Gc.Alt(Gc.Le(Nat.add(6n, id), x), Gc.Le(Nat.add(k, x), id))) -> {b == False{} : Bool}:
  match b h:
    case False{} _:
      {==}
    case True{} Inl{+l}:
      +q = {K.eq.nat(id, x, e) : {id == x : Nat}}
      K.ff({True{} == False{} : Bool}, Ko.no.succ(id, K.le.trans(1n+id, Nat.add(6n, id), id, Li.le([id], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{6n}, Li.E.v{0n}}, Unit{}, {==}), (%Equal.sym(Nat, id, x, q) : Gc.Le(Nat.add(6n, id), _); l))))
    case True{} Inr{+l}:
      +q = {K.eq.nat(id, x, e) : {id == x : Nat}}
      K.ff({True{} == False{} : Bool}, Ko.no.succ(id, K.le.trans(1n+id, Nat.add(k, id), id, Li.le([id, k], [Li.Two{Li.E.k{1n}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, (s, Unit{}), {==}), (%Equal.sym(Nat, id, x, q) : Gc.Le(Nat.add(k, _), id); l))))

def start.no(ns: H.Spots(), +id: Nat, s: Spn.Some(ns), h: Hp.Spots.apart(ns, id, 6n)) -> {S.Nats.has(Mo.Starts(ns), id) == False{} : Bool}:
  match ns s h:
    case Nil{} _ _:
      {==}
    case Con{Gc.Spot{+x, +k}, +rest} Tuple{sk, sr} Tuple{a, r}:
      %Equal.sym(Bool, Nat.is_eq(id, x), False{}, other.if(Nat.is_eq(id, x), id, x, k, {==}, sk, a)) : {Bool.or(_, S.Nats.has(Mo.Starts(rest), id)) == False{} : Bool}
      start.no(rest, id, sr, r)

def no.of(+ns: Ids(), +id: Nat, e: {S.Nats.has(ns, id) == False{} : Bool}) -> Fw.No(ns, id):
  %Equal.sym(Bool, S.Nats.has(ns, id), False{}, e) : {Bool.not(_) == True{} : Bool}
  {==}

def at(ps: H.Spots(), +ns: H.Spots(), +id: Nat, +n: Nat, g: Gc.Spots.has(ps, id, n), a: Ap.Apart(ps, ns)) -> Hp.Spots.apart(ns, id, n):
  match ps g a:
    case Nil{} g _:
      Empty.absurd(Hp.Spots.apart(ns, id, n), g)
    case Con{Gc.Spot{+b, +k}, +rest} Inl{Tuple{+e, +f}} Tuple{x, _}:
      %e : Hp.Spots.apart(ns, _, n)
      %f : Hp.Spots.apart(ns, b, _)
      x
    case Con{Gc.Spot{+b, +k}, +rest} Inr{g} Tuple{_, r}:
      at(rest, ns, id, n, g, r)

def old(ids: Ids(), +ps: H.Spots(), +ns: H.Spots(), +s: Spn.Some(ns), h: N.Noted(ids, ps), +a: Ap.Apart(ps, ns)) -> Mo.Old(ids, ns):
  match ids h:
    case Nil{} _:
      Unit{}
    case Con{+id, +rest} Tuple{g, r}:
      (no.of(Mo.Starts(ns), id, start.no(ns, id, s, at(ps, ns, id, 6n, g, a))), old(rest, ps, ns, s, r, a))

def notes.apart(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +ps: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, fine: S.Cells.fine(y, S.Cells{m, shown, Ap.app(ps, notes), ss})) -> Ap.Apart(ps, notes):
  +zs = {S.Spaces.spans(ss, y) : H.Spots()}
  +ns = {Ap.app(ps, notes) : H.Spots()}
  +h1 = {Ap.places.are(y, m, shown, ns, ss, fine) : S.Yes(S.Spots.are_apart(Ap.app(shown, Ap.app(ns, zs))))}
  +h2 = {Wa.fst(S.Yes(S.Spots.are_apart(Ap.app(ns, zs))), Ap.Apart(shown, Ap.app(ns, zs)), Ap.are.app(shown, Ap.app(ns, zs), h1)) : S.Yes(S.Spots.are_apart(Ap.app(ns, zs)))}
  +h3 = {Ard.are.left(ns, zs, h2) : S.Yes(S.Spots.are_apart(ns))}
  Wa.snd(S.Yes(S.Spots.are_apart(notes)), Ap.Apart(ps, notes), Ap.are.app(ps, notes, h3))

# LEMMA
def olds(+ps2: Rs.Ones(), +xs: Rl.News(), +qs: Rs.Ones(), +hp: Nat, +hq: Pa.Quiet(ps2), +hr: Pa.Quiet(qs), +y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: Spn.Some(notes), fine: S.Cells.fine(y, S.Cells{m, shown, Ap.app(My.Notes(ps2, xs, qs, hp), notes), ss})) ->
  Mo.Olds(Rl.Entries(xs, hp), notes):
  +o = {old(New(xs, hp), My.Notes(ps2, xs, qs, hp), notes, s, news(ps2, xs, qs, hp, hq, hr), notes.apart(y, m, shown, My.Notes(ps2, xs, qs, hp), notes, ss, fine)) : Mo.Old(New(xs, hp), notes)}
  (o, (%Equal.sym(Ids(), S.Entries.open(Rl.Entries(xs, hp)), New(xs, hp), open.same(xs, hp)) : Mo.Old(_, notes); o))

# The clauses
# -----------

def begun(ids: Ids(), +notes: H.Spots(), h: N.Noted(ids, notes)) -> Fw.Fewer(ids, Mo.Starts(notes)):
  match ids h:
    case Nil{} _:
      Unit{}
    case Con{+id, +rest} Tuple{g, r}:
      (Mo.starts(notes, id, 6n, g), begun(rest, notes, r))

def quiets(ids: Ids(), +said: Ids(), +w: Mm.Buffers, h: Mze.Zeros(ids, w)) -> N.Records.quiet(ids, said, w):
  match ids h:
    case Nil{} _:
      Unit{}
    case Con{+id, +rest} Tuple{Tuple{Tuple{Tuple{a, b}, n}, _}, r}:
      ((Inr{((0, (a, Inl{{==}})), (0, (b, Inl{{==}})))}, n), quiets(rest, said, w, r))

def opens(ids: Ids(), +t: N.Turn, +o: Nat, +owns: Ids(), +notes: H.Spots(), +w: Mm.Buffers, +f: Fw.Fewer(owns, Mo.Starts(notes)), h: Mo.Old(ids, notes)) -> N.Opens.now(ids, t, o, owns, w):
  match ids h:
    case Nil{} _:
      Unit{}
    case Con{+id, +rest} Tuple{n, r}:
      (Inl{Fw.none(owns, Mo.Starts(notes), id, f, n)}, opens(rest, t, o, owns, notes, w, f, r))

def flags(ids: Ids(), +lefts: Ids(), +w: Mm.Buffers, h: Mze.Zeros(ids, w)) -> N.Flags.now(ids, lefts, w):
  match ids h:
    case Nil{} _:
      Unit{}
    case Con{+id, +rest} Tuple{Tuple{_, c}, r}:
      (Inr{c}, flags(rest, lefts, w, r))

def fresh(ids: Ids(), +g: N.Prog, +q: Ssp.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +wd: Nat, +o: Nat, +owns: Ids(), +w: Mm.Buffers, h: Mze.Zeros(ids, w)) -> N.Fresh.now(ids, N.Turn{g, q, s, r0, e0, wd}, o, owns, w):
  match ids h:
    case Nil{} _:
      Unit{}
    case Con{+id, +rest} Tuple{Tuple{Tuple{b, _}, _}, r}:
      (Inl{b}, fresh(rest, g, q, s, r0, e0, wd, o, owns, w, r))

def left(ids: Ids(), +ps: H.Spots(), +notes: H.Spots(), h: N.Noted(ids, ps)) -> N.Noted(ids, Ap.app(ps, notes)):
  match ids h:
    case Nil{} _:
      Unit{}
    case Con{+id, +rest} Tuple{g, r}:
      (H.app.left(ps, notes, id, 6n, g), left(rest, ps, notes, r))

# LEMMA
def recs(+xs: Rl.News(), +hp: Nat, +ps: H.Spots(), +g: N.Prog, +q: Ssp.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +wd: Nat, +l: Nat, +ts: List<&2, S.Task>, +said: Ids(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +w: Mm.Buffers, +z: Mze.Zeros(New(xs, hp), w), +nw: N.Noted(New(xs, hp), ps), +od: Mo.Olds(Rl.Entries(xs, hp), notes),
  no: N.Noted(List.append(&2, Nat, S.Tasks.owns(ts), List.append(&2, Nat, S.Tasks.wants(ts), said)), notes)) -> Mo.Recs(Rl.Entries(xs, hp), ts, said, N.Turn{g, q, s, r0, e0, wd}, l, S.Cells{m, shown, Ap.app(ps, notes), ss}, w):
  (+o1, o2) = od
  +ow = S.Tasks.owns(ts)
  +wa = S.Tasks.wants(ts)
  +f = {begun(List.append(&2, Nat, ow, said), notes, Fw.noted(List.append(&2, Nat, ow, said), List.append(&2, Nat, ow, List.append(&2, Nat, wa, said)), notes, Fw.middle(ow, wa, said), no)) : Fw.Fewer(List.append(&2, Nat, ow, said), Mo.Starts(notes))}
  +t = {N.Turn{g, q, s, r0, e0, wd} : N.Turn}
  +ids = New(xs, hp)
  ((quiets(ids, said, w, z), left(ids, ps, notes, nw)), (%Equal.sym(Ids(), S.Entries.open(Rl.Entries(xs, hp)), ids, open.same(xs, hp)) :
    Gc.And(N.Opens.now(_, t, 1n+l, List.append(&2, Nat, ow, said), w), Gc.And(N.Flags.now(_, N.Tasks.lefts(ts), w), N.Fresh.now(_, t, 1n+l, ow, w))); (opens(ids, t, 1n+l, List.append(&2, Nat, ow, said), notes, w, f, o1), (flags(ids, N.Tasks.lefts(ts), w, z), fresh(ids, g, q, s, r0, e0, wd, 1n+l, ow, w, z)))))
