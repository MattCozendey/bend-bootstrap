# The records of the offers stay while a call goes on
# ===================================================
#
# A lane never writes what is shown, or a note (N.Lane.others of ./lanes_now.bend), and the record of an offer is a note whose words lead to shown cells. LEMMA records: so its offers have the same records in the memory of now, with
# the space that the lane has now.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ./lanes_holds.bend as H
import ./lanes_state.bend as S
import ./lanes_now.bend as Nw
import ./lanes_pieces.bend as P
import ./lanes_sees.bend as Se
import ./lanes_rest_shown.bend as Sh
import ./lanes_start_saved.bend as Ns

# the first words of two lists
def First(xs: List<&2, Nt.Wd>, +d: Nt.Wd) -> Nt.Wd:
  match xs:
    case Nil{}:
      d
    case Con{x, _}:
      x

# the word a of a note, from what stays
def word(ps: H.Spots(), +m: H.Mem(), +k: H.Mem(), +a: Nat, +n: Nat, h: Nw.Stay(ps, m, k), g: Gc.Spots.has(ps, a, 1n+n)) -> {Nt.Mem.get(m, a) == Nt.Mem.get(k, a) : Nt.Wd}:
  match ps h g:
    case Nil{} _ no:
      Empty.absurd({Nt.Mem.get(m, a) == Nt.Mem.get(k, a) : Nt.Wd}, no)
    case Con{Gc.Spot{+b, +j}, rest} Tuple{e, more} Inl{Tuple{+p, +q}}:
      +e1 = {(%q : {Hp.Mem.words(_, m, a) == Hp.Mem.words(_, k, a) : List<&2, Nt.Wd>}; (%p : {Hp.Mem.words(j, m, _) == Hp.Mem.words(j, k, _) : List<&2, Nt.Wd>}; e)) : {Hp.Mem.words(1n+n, m, a) == Hp.Mem.words(1n+n, k, a) : List<&2, Nt.Wd>}}
      Equal.cong(List<&2, Nt.Wd>, Nt.Wd, xs => First(xs, Nt.Mem.get(m, a)), Hp.Mem.words(1n+n, m, a), Hp.Mem.words(1n+n, k, a), e1)
    case Con{Gc.Spot{+b, +j}, rest} Tuple{e, more} Inr{r}:
      word(rest, m, k, a, n, more, r)

def push(+rest: H.Spots(), +qs: H.Spots(), +a: Nat, +n: Nat, +m: H.Mem(), +k: H.Mem(), e: {Hp.Mem.words(n, m, a) == Hp.Mem.words(n, k, a) : List<&2, Nt.Wd>}, h: Gc.And(Nw.Stay(rest, m, k), Nw.Stay(qs, m, k))) -> Gc.And(Nw.Stay(Con{Gc.Spot{a, n}, rest}, m, k), Nw.Stay(qs, m, k)):
  match h:
    case Tuple{b, c}:
      ((e, b), c)

# two parts of what stays
def split(ps: H.Spots(), +qs: H.Spots(), +m: H.Mem(), +k: H.Mem(), h: Nw.Stay(List.append(&2, Gc.Spot, ps, qs), m, k)) -> Gc.And(Nw.Stay(ps, m, k), Nw.Stay(qs, m, k)):
  match ps h:
    case Nil{} g:
      (Unit{}, g)
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{e, more}:
      push(rest, qs, a, n, m, k, e, split(rest, qs, m, k, more))

# the same thing as Hp.Spots.same has it
def same(ps: H.Spots(), +m: H.Mem(), +k: H.Mem(), h: Nw.Stay(ps, m, k)) -> Hp.Spots.same(ps, k, m):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{e, more}:
      (e, same(rest, m, k, more))

def Parts(+ks: H.Spots(), +ns: H.Spots(), +m: H.Mem(), +k: H.Mem()) -> Data:
  Gc.And(Sh.Low(k, m), Gc.And(Nw.Stay(ks, m, k), Nw.Stay(ns, m, k)))

def parts.two(+ks: H.Spots(), +ns: H.Spots(), +rs: H.Spots(), +m: H.Mem(), +k: H.Mem(), l: Sh.Low(k, m), a: Nw.Stay(ks, m, k), h: Gc.And(Nw.Stay(ns, m, k), Nw.Stay(rs, m, k))) -> Parts(ks, ns, m, k):
  match h:
    case Tuple{b, _}:
      (l, (a, b))

def parts.one(+ks: H.Spots(), +ns: H.Spots(), +rs: H.Spots(), +m: H.Mem(), +k: H.Mem(), l: Sh.Low(k, m), h: Gc.And(Nw.Stay(ks, m, k), Nw.Stay(List.append(&2, Gc.Spot, ns, rs), m, k))) -> Parts(ks, ns, m, k):
  match h:
    case Tuple{a, b}:
      parts.two(ks, ns, rs, m, k, l, a, split(ns, rs, m, k, b))

def parts(+l: Nat, +y: Rt.Layout, +k: H.Mem(), +ks: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), h: Nw.Stay(Nw.Lane.others(l, y, S.Cells{k, ks, ns, ss}), m, k)) -> Parts(ks, ns, m, k):
  match h:
    case Tuple{e, Tuple{_, more}}:
      +rs = S.Spaces.spans(P.Lanes.less(ss, l), y)
      parts.one(ks, ns, rs, m, k, e, split(ks, List.append(&2, Gc.Spot, ns, rs), m, k, more))

def record(+ks: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +rs: List<&2, S.Lane>, +m: H.Mem(), +k: H.Mem(), +a: Nat, +f: Fl.Frame, +fs: S.Frames(), p: Parts(ks, ns, m, k), h: S.Record.at(S.Cells{k, ks, ns, ss}, a, f, fs)) -> S.Record.at(S.Cells{m, ks, ns, rs}, a, f, fs):
  match p h:
    case Tuple{+l, Tuple{+b, +c}} Tuple{+j, t}:
      (j, Sh.shown(k, m, ks, ks, Re.Frames.tree(Con{f, fs}), a, same(ks, m, k, b), l, (Nil{}, {==}), word(ns, m, k, a, 5n, c, j), t))

def all(es: List<&2, S.Entry>, +ks: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +rs: List<&2, S.Lane>, +m: H.Mem(), +k: H.Mem(), +p: Parts(ks, ns, m, k), h: S.Records.at(es, S.Cells{k, ks, ns, ss})) -> S.Records.at(es, S.Cells{m, ks, ns, rs}):
  match es h:
    case Nil{} _:
      Unit{}
    case Con{S.Entry.closed{_, _}, rest} g:
      all(rest, ks, ns, ss, rs, m, k, p, g)
    case Con{S.Entry{+id, +o, _, +fs}, rest} Tuple{a, b}:
      (record(ks, ns, ss, rs, m, k, id, S.Offer.frame(o), fs, p, a), all(rest, ks, ns, ss, rs, m, k, p, b))

# LEMMA
def records(+l: Nat, +y: Rt.Layout, cs: S.Cells, +es: List<&2, S.Entry>, +m: H.Mem(), +s: S.Space, st: Nw.Stay(Nw.Lane.others(l, y, cs), m, S.Cells.mem(cs)), h: S.Records.at(es, cs)) -> S.Records.at(es, Ns.Now(l, cs, m, s)):
  match cs st h:
    case S.Cells{+k, +ks, +ns, +ss} st1 h1:
      all(es, ks, ns, ss, P.Lanes.put(ss, l, s), m, k, parts(l, y, k, ks, ns, ss, m, st1), h1)

# the same from less: the places where more than one lane looks stay
def open.parts(+m: H.Mem(), +k: H.Mem(), +ks: H.Spots(), +ns: H.Spots(), h: Nw.Stay(Con{Se.Bottom(), List.append(&2, Gc.Spot, ks, ns)}, m, k)) -> Parts(ks, ns, m, k):
  match h:
    case Tuple{e, more}:
      (e, split(ks, ns, m, k, more))

def open(+l: Nat, cs: S.Cells, +es: List<&2, S.Entry>, +m: H.Mem(), +s: S.Space, st: Nw.Stay(Se.Open(cs), m, S.Cells.mem(cs)), h: S.Records.at(es, cs)) -> S.Records.at(es, Ns.Now(l, cs, m, s)):
  match cs st h:
    case S.Cells{+k, +ks, +ns, +ss} st1 h1:
      all(es, ks, ns, ss, P.Lanes.put(ss, l, s), m, k, open.parts(m, k, ks, ns, st1), h1)
