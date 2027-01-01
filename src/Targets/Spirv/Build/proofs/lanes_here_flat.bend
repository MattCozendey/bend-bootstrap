# The memory of a helper, with a fresh memory of arrays
# =====================================================
#
# A helper uses no arrays: the word 0 of the memory of arrays is 0 (N.Bare). The word of it in the memory m of its lane may still count any pages, and no buffer shows them (Is of rel.bend says nothing of such a word). So m may as well have the fresh word, with one page: Fresh(m). Slice of
# ./lanes_stands_piece.bend asks for no more pages than the layout has, and Fresh(m) has them.
#
#   LEMMA kept      all that the lane holds in m it holds in Fresh(m)
#   LEMMA call      N.Call.at of the lane, in Fresh(m)
#   LEMMA memory    Lane.memory of ./lanes_sees.bend, in Fresh(m)
#   LEMMA words     N.Task.words, in Fresh(m)
#   LEMMA pages     the pages of Fresh(m)

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/cells.bend as Ce
import ../../../../Compiler/Native/proofs/view.bend as Vi
import ../../Model/shared/memory.bend as Mm
import ../../tuning.bend as Tn
import ./lanes_apart.bend as Ap
import ./lanes_holds.bend as H
import ./lanes_next_frames.bend as Nf
import ./lanes_next_joined.bend as Jo
import ./lanes_next_memory.bend as Nm
import ./lanes_next_notes.bend as No
import ./lanes_next_start.bend as Nr
import ./lanes_next_watched.bend as Nw
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_state.bend as S
import ./lanes_watch.bend as Wa
import ./lanes_words.bend as Lw

def Spots() -> Data:
  List<&2, Gc.Spot>

def Lanes() -> Data:
  List<&2, S.Lane>

def Arrs(w: Nt.Wd) -> Nt.Wd:
  match w:
    case Nt.Wd.flat{_, _}:
      Nt.Wd.flat{Nil{}, 1n}
    case w:
      w

def Fresh(m: H.Mem()) -> H.Mem():
  match m:
    case Con{a, Con{b, rest}}:
      Con{a, Con{Arrs(b), rest}}
    case m:
      m

# The word of the arrays
# ----------------------

def word.ws(w: Nt.Wd) -> {Nt.Flat.ws(Arrs(w)) == Nil{} : H.Mem()}:
  match w:
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}

def word.pages(w: Nt.Wd) -> {Nt.Flat.pages(Arrs(w)) == 1n : Nat}:
  match w:
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}

def word.has(w: Nt.Wd, +n: Lr.Nums, +v: Mm.Buffers, h: Ls.Has(n, w, v, 1, 1n)) -> Ls.Has(n, Arrs(w), v, 1, 1n):
  match w h:
    case Nt.Wd.ptr{_, _, _, _} h:
      h
    case Nt.Wd.ctor{_} h:
      h
    case Nt.Wd.odd{_} h:
      h
    case Nt.Wd.lab{_} h:
      h
    case Nt.Wd.rfl{} h:
      h
    case Nt.Wd.opq{} h:
      h
    case Nt.Wd.nil{} h:
      h
    case Nt.Wd.nat{_} h:
      h
    case Nt.Wd.word{_, _} h:
      h
    case Nt.Wd.u32{_} h:
      h
    case Nt.Wd.fun{_} h:
      h
    case Nt.Wd.exp{_} h:
      h
    case Nt.Wd.none{} h:
      h
    case Nt.Wd.hdr{_, _} h:
      h
    case Nt.Wd.fwd{_} h:
      h
    case Nt.Wd.adr{_} h:
      h
    case Nt.Wd.num{_} h:
      h
    case Nt.Wd.arr{_, _, _, _} h:
      h
    case Nt.Wd.flat{_, _} h:
      h
    case Nt.Wd.slot{_, _} h:
      h
    case Nt.Wd.raw{_} h:
      h

def get.one(m: H.Mem()) -> {Nt.Mem.get(Fresh(m), 1n) == Arrs(Nt.Mem.get(m, 1n)) : Nt.Wd}:
  match m:
    case Nil{}:
      {==}
    case Con{_, Nil{}}:
      {==}
    case Con{_, Con{_, _}}:
      {==}

def is.none(+w: Nt.Wd, +ws: {Nt.Flat.ws(w) == Nil{} : H.Mem()}, +pg: {Nt.Flat.pages(w) == 1n : Nat}, +max: Nat, +le: Gc.Le(1n, max)) -> A.Flat.is(w, Nil{}, max):
  %Equal.sym(H.Mem(), Nt.Flat.ws(w), Nil{}, ws) : Gc.And(Unit, Gc.And(A.Marks.at(Nil{}, _), Gc.And(Gc.Alt(Gc.And(A.Is(_, 1n, Nt.Wd.num{0n}), {Nt.Flat.pages(w) == 1n : Nat}), A.Is(_, 1n, Nt.Wd.num{A.Flat.end(w)})), Gc.And(Gc.Le(8n, A.Flat.end(w)), Gc.And(Gc.Le(1n, Nt.Flat.pages(w)), Gc.Le(Nt.Flat.pages(w), max))))))
  %Equal.sym(Nat, Nt.Flat.pages(w), 1n, pg) : Gc.And(Unit, Gc.And(A.Marks.at(Nil{}, Nil{}), Gc.And(Gc.Alt(Gc.And(A.Is(Nil{}, 1n, Nt.Wd.num{0n}), {_ == 1n : Nat}), A.Is(Nil{}, 1n, Nt.Wd.num{Nat.mul(_, Nt.Page.words())})), Gc.And(Gc.Le(8n, Nat.mul(_, Nt.Page.words())), Gc.And(Gc.Le(1n, _), Gc.Le(_, max))))))
  (Unit{}, ((Inl{({==}, {==})}, (Inl{({==}, {==})}, ((0n, ({==}, {==})), ((Inl{{==}}, (Unit{}, {==})), (0n, ({==}, {==})))))), (Inl{({==}, {==})}, (K.le.of_zero(Nat.sub(Nat.mul(1n, Nt.Page.words()), 8n)), ({==}, le)))))

def fresh.is(+m: H.Mem(), +max: Nat, +le: Gc.Le(1n, max)) -> A.Flat.is(Nt.Mem.get(Fresh(m), Nt.Flat.at()), Nil{}, max):
  %Equal.sym(Nt.Wd, Nt.Mem.get(Fresh(m), 1n), Arrs(Nt.Mem.get(m, 1n)), get.one(m)) : A.Flat.is(_, Nil{}, max)
  is.none(Arrs(Nt.Mem.get(m, 1n)), word.ws(Nt.Mem.get(m, 1n)), word.pages(Nt.Mem.get(m, 1n)), max, le)

def flats(+m: H.Mem()) -> Ah.Flats(Fresh(m), N.Pages.most()):
  (Nil{}, fresh.is(m, N.Pages.most(), {==}))

def none(+m: H.Mem()) -> H.Flat.none(Fresh(m)):
  %Equal.sym(Nt.Wd, Nt.Mem.get(Fresh(m), 1n), Arrs(Nt.Mem.get(m, 1n)), get.one(m)) : {A.At(Nt.Flat.ws(_), 0n) == Nt.Wd.num{0n} : Nt.Wd}
  %Equal.sym(H.Mem(), Nt.Flat.ws(Arrs(Nt.Mem.get(m, 1n))), Nil{}, word.ws(Nt.Mem.get(m, 1n))) : {A.At(_, 0n) == Nt.Wd.num{0n} : Nt.Wd}
  {==}

# LEMMA
def pages(+m: H.Mem(), +y: Rt.Layout, +e: {y == Tn.layout() : Rt.Layout}) -> Gc.Le(Nt.Flat.pages(Nt.Mem.get(Fresh(m), Nt.Flat.at())), Rt.Layout.pages(y)):
  %Equal.sym(Nt.Wd, Nt.Mem.get(Fresh(m), 1n), Arrs(Nt.Mem.get(m, 1n)), get.one(m)) : Gc.Le(Nt.Flat.pages(_), Rt.Layout.pages(y))
  %Equal.sym(Nat, Nt.Flat.pages(Arrs(Nt.Mem.get(m, 1n))), 1n, word.pages(Nt.Mem.get(m, 1n))) : Gc.Le(_, Rt.Layout.pages(y))
  %Equal.sym(Rt.Layout, y, Tn.layout(), e) : Gc.Le(1n, Rt.Layout.pages(_))
  {==}

def dir.none(+m: H.Mem(), +z: H.Flat.none(m), +ds: List<&2, A.Blk>, h: Ah.Dir.of(m, ds)) -> Ah.Grows(m, Fresh(m)):
  +h = h
  Inr{(Nil{}, (Nil{}, ((%H.none.dir(m, ds, z, h) : Ah.Dir.of(m, _); h), (Ah.dir.in(Fresh(m), Nil{}, 1n, {==}, fresh.is(m, 1n, {==})), Unit{}))))}

def grows(+m: H.Mem(), +z: H.Flat.none(m), h: Ah.Flats(m, N.Pages.most())) -> Ah.Grows(m, Fresh(m)):
  (+ds, f) = h
  dir.none(m, z, ds, Ah.dir.in(m, ds, N.Pages.most(), {==}, f))

# The other words
# ---------------

def get.far(m: H.Mem(), +a: Nat) -> {Nt.Mem.get(Fresh(m), 2n+a) == Nt.Mem.get(m, 2n+a) : Nt.Wd}:
  match m:
    case Nil{}:
      {==}
    case Con{_, Nil{}}:
      {==}
    case Con{_, Con{_, _}}:
      {==}

def words.far(n: Nat, +m: H.Mem(), +a: Nat) -> {Hp.Mem.words(n, Fresh(m), 2n+a) == Hp.Mem.words(n, m, 2n+a) : H.Mem()}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      %Equal.sym(Nt.Wd, Nt.Mem.get(Fresh(m), 2n+a), Nt.Mem.get(m, 2n+a), get.far(m, a)) : {Con{_, Hp.Mem.words(p, Fresh(m), 3n+a)} == Con{Nt.Mem.get(m, 2n+a), Hp.Mem.words(p, m, 3n+a)} : H.Mem()}
      %Equal.sym(H.Mem(), Hp.Mem.words(p, Fresh(m), 3n+a), Hp.Mem.words(p, m, 3n+a), words.far(p, m, 1n+a)) : {Con{Nt.Mem.get(m, 2n+a), _} == Con{Nt.Mem.get(m, 2n+a), Hp.Mem.words(p, m, 3n+a)} : H.Mem()}
      {==}

def words.ge(+n: Nat, +m: H.Mem(), +a: Nat, +le: Gc.Le(4n, a)) -> {Hp.Mem.words(n, Fresh(m), a) == Hp.Mem.words(n, m, a) : H.Mem()}:
  match a le:
    case 0n le:
      K.ff({Hp.Mem.words(n, Fresh(m), 0n) == Hp.Mem.words(n, m, 0n) : H.Mem()}, le)
    case 1n le:
      K.ff({Hp.Mem.words(n, Fresh(m), 1n) == Hp.Mem.words(n, m, 1n) : H.Mem()}, le)
    case 2n+(+b) _:
      words.far(n, m, b)

def spot(k: Nat, +m: H.Mem(), +b: Nat, h: Gc.Alt(Gc.Le(4n, b), Gc.Le(Nat.add(k, b), 0n))) -> {Hp.Mem.words(k, Fresh(m), b) == Hp.Mem.words(k, m, b) : H.Mem()}:
  match k h:
    case +k Inl{+le}:
      words.ge(k, m, b, le)
    case 0n Inr{_}:
      {==}
    case 1n+(+k) Inr{e}:
      K.ff({Hp.Mem.words(1n+k, Fresh(m), b) == Hp.Mem.words(1n+k, m, b) : H.Mem()}, e)

def same(ps: Spots(), +m: H.Mem(), h: Hp.Spots.apart(ps, 0n, 4n)) -> Hp.Spots.same(ps, m, Fresh(m)):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+b, +k}, rest} Tuple{a, t}:
      (spot(k, m, b, a), same(rest, m, t))

# The places
# ----------

# what the state says of the places of the lane l
def Placed(+y: Rt.Layout, +ss: Lanes(), +l: Nat, +s: S.Space, +ks: Spots(), +shown: Spots(), +notes: Spots(), +m0: H.Mem()) -> Data:
  Gc.And(S.Cells.fine(y, S.Cells{m0, shown, notes, ss}), Gc.And(Ap.Of(ss, l, s), Hp.Spots.more(ks, shown)))

def spans.low(+y: Rt.Layout, +ss: Lanes(), +l: Nat, +s: S.Space, e: Ap.Of(ss, l, s), h: Hp.Spots.apart(S.Spaces.spans(ss, y), 0n, 4n)) -> Hp.Spots.apart(S.Space.spans(y, s), 0n, 4n):
  L.fst(Hp.Spots.apart(S.Space.spans(y, s), 0n, 4n), Unit, Ap.spans.of(ss, y, l, s, [Gc.Spot{0n, 4n}], e, (h, Unit{})))

def low(+y: Rt.Layout, +ss: Lanes(), +l: Nat, +s: S.Space, +ks: Spots(), +shown: Spots(), +notes: Spots(), +m0: H.Mem(), +m: H.Mem(), h: Placed(y, ss, l, s, ks, shown, notes, m0)) -> Gc.And(Hp.Spots.same(ks, m, Fresh(m)), Hp.Spots.same(S.Space.spans(y, s), m, Fresh(m))):
  (fine, (of, mo)) = h
  +sp = S.Spaces.spans(ss, y)
  +ls = Ap.app(shown, Ap.app(notes, sp))
  +a = {L.snd(S.Yes(S.Spots.are_apart(ls)), Hp.Spots.apart(ls, 0n, 4n), Ap.places(y, m0, shown, notes, ss, fine)) : Hp.Spots.apart(ls, 0n, 4n)}
  +b = {Ap.apart.app(shown, Ap.app(notes, sp), 0n, 4n, a) : Gc.And(Hp.Spots.apart(shown, 0n, 4n), Hp.Spots.apart(Ap.app(notes, sp), 0n, 4n))}
  +c = {Ap.apart.app(notes, sp, 0n, 4n, L.snd(Hp.Spots.apart(shown, 0n, 4n), Hp.Spots.apart(Ap.app(notes, sp), 0n, 4n), b)) : Gc.And(Hp.Spots.apart(notes, 0n, 4n), Hp.Spots.apart(sp, 0n, 4n))}
  (Kp.same.more(ks, shown, m, Fresh(m), mo, same(shown, m, L.fst(Hp.Spots.apart(shown, 0n, 4n), Hp.Spots.apart(Ap.app(notes, sp), 0n, 4n), b))),
    same(S.Space.spans(y, s), m, spans.low(y, ss, l, s, of, L.snd(Hp.Spots.apart(notes, 0n, 4n), Hp.Spots.apart(sp, 0n, 4n), c))))

def fine.fit(+y: Rt.Layout, +ss: Lanes(), +shown: Spots(), +notes: Spots(), +m0: H.Mem(), h: S.Cells.fine(y, S.Cells{m0, shown, notes, ss})) -> S.Spaces.fit(ss, y):
  (f, _) = h
  f

def fitted(+y: Rt.Layout, +ss: Lanes(), +l: Nat, +s: S.Space, +ks: Spots(), +shown: Spots(), +notes: Spots(), +m0: H.Mem(), h: Placed(y, ss, l, s, ks, shown, notes, m0)) -> Gc.And(S.Space.fit(y, s), Ap.Apart(Wa.Room(y, s), Wa.Area(s))):
  (+fine, (+of, _)) = h
  (Wa.fits(ss, y, l, s, of, fine.fit(y, ss, shown, notes, m0, fine)), Wa.room(y, s, Wa.own(ss, y, l, s, of, L.fst(S.Yes(S.Spots.are_apart(S.Spaces.spans(ss, y))), Ap.Apart(notes, S.Spaces.spans(ss, y)), Ap.are.app(notes, S.Spaces.spans(ss, y), L.fst(S.Yes(S.Spots.are_apart(Ap.app(notes, S.Spaces.spans(ss, y)))), Ap.Apart(shown, Ap.app(notes, S.Spaces.spans(ss, y))), Ap.are.app(shown, Ap.app(notes, S.Spaces.spans(ss, y)), Ap.places.are(y, m0, shown, notes, ss, fine))))))))

def bottom(+m: H.Mem()) -> {Hp.Mem.words(2n, Fresh(m), Rt.Bottom.frame()) == Hp.Mem.words(2n, m, Rt.Bottom.frame()) : H.Mem()}:
  words.far(2n, m, 0n)

def kept.of(+y: Rt.Layout, +s: S.Space, +ks: Spots(), +m: H.Mem(), +h: Gc.And(Hp.Spots.same(ks, m, Fresh(m)), Hp.Spots.same(S.Space.spans(y, s), m, Fresh(m))), +f: Gc.And(S.Space.fit(y, s), Ap.Apart(Wa.Room(y, s), Wa.Area(s)))) -> Nm.Kept(m, Fresh(m), S.Space.lay(s), ks, ks):
  +sk = {L.fst(Hp.Spots.same(ks, m, Fresh(m)), Hp.Spots.same(S.Space.spans(y, s), m, Fresh(m)), h) : Hp.Spots.same(ks, m, Fresh(m))}
  +q = {Nm.cells.same(y, s, m, m, Fresh(m), L.fst(S.Space.fit(y, s), Ap.Apart(Wa.Room(y, s), Wa.Area(s)), f), L.snd(S.Space.fit(y, s), Ap.Apart(Wa.Room(y, s), Wa.Area(s)), f), Nil{}, {==}, Unit{}, L.snd(Hp.Spots.same(ks, m, Fresh(m)), Hp.Spots.same(S.Space.spans(y, s), m, Fresh(m)), h)) : Nf.Sames(m, Fresh(m), S.Space.lay(s))}
  ((q, sk), Nm.keeps.of(S.Space.lay(s), ks, ks, m, Fresh(m), q, bottom(m), sk, Kp.more.refl(ks)))

# LEMMA
def kept(+y: Rt.Layout, +ss: Lanes(), +l: Nat, +s: S.Space, +ks: Spots(), +shown: Spots(), +notes: Spots(), +m0: H.Mem(), +m: H.Mem(), +h: Placed(y, ss, l, s, ks, shown, notes, m0)) -> Nm.Kept(m, Fresh(m), S.Space.lay(s), ks, ks):
  kept.of(y, s, ks, m, low(y, ss, l, s, ks, shown, notes, m0, m, h), fitted(y, ss, l, s, ks, shown, notes, m0, h))

# LEMMA
def memory(+ks: Spots(), +cs: S.Cells, +m: H.Mem(), +q: Hp.Spots.same(ks, m, Fresh(m)), h: Se.Lane.memory(ks, cs, m)) -> Se.Lane.memory(ks, cs, Fresh(m)):
  (mo, sa) = h
  (mo, Nm.chain(Con{Se.Bottom(), ks}, S.Cells.mem(cs), m, Fresh(m), sa, (bottom(m), q)))

# The call
# --------

def shown.words(m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, h: Lw.Words(m, n, ms, v, 1, 0n)) -> Lw.Words(Fresh(m), n, ms, v, 1, 0n):
  match m h:
    case Nil{} h:
      h
    case Con{_, Nil{}} h:
      h
    case Con{_, Con{+b, _}} Tuple{x, Tuple{y, t}}:
      (x, (word.has(b, Lw.Marked(n, ms), v, y), t))

# LEMMA
# the arrays of a helper: no words, one page
def one.page(+p: Nat, +v: Mm.Buffers, +h: Gc.Le(1n, p), c: Ls.Counts(False{}, v, 2, 18n, p)) -> Ls.Counts(False{}, v, 2, 18n, 1n):
  (+q, (le, (lt, (sz, z)))) = c
  (q, (K.le.trans(1n, p, q, h, le), (lt, (sz, z))))

def bare.of(+n: Lr.Nums, +v: Mm.Buffers, +m: H.Mem(), +ds: List<&2, A.Blk>, fl: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, N.Pages.most()), h: S.Arrays.bare(n, v, Nt.Mem.get(m, Nt.Flat.at()))) -> S.Arrays.bare(n, v, Nt.Mem.get(Fresh(m), Nt.Flat.at())):
  (_, (_, (_, (_, (le, _))))) = fl
  (((_, c), (_, +z)), d) = h
  +w = Nt.Mem.get(m, 1n)
  %Equal.sym(Nt.Wd, Nt.Mem.get(Fresh(m), 1n), Arrs(w), get.one(m)) : S.Arrays.bare(n, v, _)
  ((((%Equal.sym(H.Mem(), Nt.Flat.ws(Arrs(w)), Nil{}, word.ws(w)) : Ls.Words(_, n, v, 2, 0n); Unit{}), (%Equal.sym(Nat, Nt.Flat.pages(Arrs(w)), 1n, word.pages(w)) : Ls.Counts(False{}, v, 2, 18n, _); one.page(Nt.Flat.pages(w), v, le, c))),
    ((%Equal.sym(H.Mem(), Nt.Flat.ws(Arrs(w)), Nil{}, word.ws(w)) : Ce.FlatZero(v, Vi.Wds.length(_)); z), z)), d)

def bare(+n: Lr.Nums, +v: Mm.Buffers, +m: H.Mem(), f: Ah.Flats(m, N.Pages.most()), h: S.Arrays.bare(n, v, Nt.Mem.get(m, Nt.Flat.at()))) -> S.Arrays.bare(n, v, Nt.Mem.get(Fresh(m), Nt.Flat.at())):
  (+ds, fl) = f
  bare.of(n, v, m, ds, fl, h)

def call(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +j: Nat, +c: Ss.Call, +w: Nt.Wd, x: S.Cpu, +v: Mm.Buffers, +m: H.Mem(), +ks: Spots(), +notes: Spots(), +ss: Lanes(), +s: S.Space, kp: H.Keeps(m, S.Space.lay(s), ks, Fresh(m), S.Space.lay(s), ks), g: Ah.Grows(m, Fresh(m)),
  h: N.Call.at(n, ms, top, 1n+j, c, w, x, v, S.Cells{m, ks, notes, ss}, s)) -> N.Call.at(n, ms, top, 1n+j, c, w, x, v, S.Cells{Fresh(m), ks, notes, ss}, s):
  match x kp g h:
    case S.Cpu{_, _, _, _, _} +kp +g Tuple{+bank, Tuple{+at, Tuple{+ws, Tuple{a, Tuple{b, Tuple{d, Tuple{e, Tuple{Tuple{f, ho}, Tuple{wo, Tuple{sp, Tuple{ti, Tuple{Tuple{ar, br}, Tuple{+fl, Tuple{ac, Tuple{cm, Tuple{gr, _}}}}}}}}}}}}}}}}:
      (bank, (at, (ws, (a, (b, (d, (e, ((f, H.keep.all(m, S.Space.lay(s), ks, Fresh(m), S.Space.lay(s), ks, Ss.Call.trees(c), ws, kp, g, ho)), (shown.words(m, n, ms, v, wo), (sp, (ti, ((ar, bare(n, v, m, fl, br)), (flats(m), (ac, (cm, (gr, none(m)))))))))))))))))

def call.bare(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +j: Nat, +c: Ss.Call, +w: Nt.Wd, x: S.Cpu, +v: Mm.Buffers, +m: H.Mem(), +ks: Spots(), +notes: Spots(), +ss: Lanes(), +s: S.Space, h: N.Call.at(n, ms, top, 1n+j, c, w, x, v, S.Cells{m, ks, notes, ss}, s)) ->
  Gc.And(Ah.Grows(m, Fresh(m)), Hp.Ex(H.Mem(), ws => Gc.And({w == N.Call.word(c, ws) : Nt.Wd}, S.Holds.all(m, S.Space.lay(s), ks, Ss.Call.trees(c), ws)))):
  match x h:
    case S.Cpu{_, _, _, _, _} Tuple{_, Tuple{_, Tuple{+ws, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{ho, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{f, Tuple{_, Tuple{_, Tuple{_, no}}}}}}}}}}}}}}}}:
      (grows(m, no, f), (ws, ho))

# The words of the task
# ---------------------

def area(+b: Nat, +m: H.Mem(), +le: Gc.Le(4n, b)) -> Nw.Room(b, m, Nil{}, Fresh(m)):
  words.ge(960n, m, b, le)

def misses(n: Nat, +a: Nat) -> Wa.Misses(n, Nil{}, a):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      (Unit{}, misses(p, 1n+a))

def count.le(+m: H.Mem(), +s: S.Space, +n: Nat, h: N.Room.now(m, s, n)) -> Gc.Le(n, 24n):
  (_, (_, (_, (_, le)))) = h
  le

def watched.at(+xs: Nw.Lists(), +b: Nat, +start: Nat, +lim: Nat, +old: Nat, +r: Gc.Regs, +ly: S.Lay, +m: H.Mem(), +ks: Spots(), +c: Ss.Call, +w: Nt.Wd, +few: Gc.Le(Nw.Many(xs), 24n), +lb: Gc.Le(4n, b), +u: Nw.Sure(m, Fresh(m), ly, ks, ks, S.Call.frames(c), w),
  h: N.Watched.at(xs, m, ly, ks, S.Space.watch(No.Sp(start, lim, b, old, r, ly), 0n), w, Nf.Len(S.Call.frames(c)))) -> N.Watched.at(xs, Fresh(m), ly, ks, S.Space.watch(No.Sp(start, lim, b, old, r, ly), 0n), w, Nf.Len(S.Call.frames(c))):
  +x = Nw.Many(xs)
  +e = {No.first(b) : {1n+Nat.add(b, 0n) == 1n+b : Nat}}
  +a1 = {Li.le([b, x], [Li.Two{Li.E.v{1n}, Li.E.k{24n}}], Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, Li.E.a{Li.E.k{960n}, Li.E.v{0n}}, (few, Unit{}), {==}) : Gc.Le(Nat.add(x, 1n+b), Nat.add(960n, b))}
  Nw.olds(xs, 1n+Nat.add(b, 0n), b, m, Nil{}, Fresh(m), ly, ks, ks, S.Call.frames(c), w, (%Equal.sym(Nat, 1n+Nat.add(b, 0n), 1n+b, e) : Gc.Le(b, _); K.le.right(1n, b)), (%Equal.sym(Nat, 1n+Nat.add(b, 0n), 1n+b, e) : Gc.Le(Nat.add(x, _), Nat.add(960n, b)); a1), area(b, m, lb), u, misses(x, 1n+Nat.add(b, 0n)), h)

def words.at(+own: Maybe<&2, S.Own>, +c: Ss.Call, +w: Nt.Wd, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +ys: N.Halfs(), +v: Mm.Buffers, +two: Nat, +m: H.Mem(), +ks: Spots(), +notes: Spots(), +ss: Lanes(), +b: Nat, +start: Nat, +lim: Nat, +old: Nat, +r: Gc.Regs, +ly: S.Lay, +lb: Gc.Le(4n, b),
  +u: Nw.Sure(m, Fresh(m), ly, ks, ks, S.Call.frames(c), w), h: N.Task.words(own, c, w, es, xs, ys, v, two, S.Cells{m, ks, notes, ss}, No.Sp(start, lim, b, old, r, ly))) -> N.Task.words(own, c, w, es, xs, ys, v, two, S.Cells{Fresh(m), ks, notes, ss}, No.Sp(start, lim, b, old, r, ly)):
  (a, (d, (o, (f, (jn, (+rm, wt)))))) = h
  +n = N.Task.count(own, es, xs)
  +fs = S.Watched.own(own, S.Call.is_own(own, c), S.Watched.entries(es, S.Watched.noted(xs)))
  (a, (d, (o, (f, (jn, (Nw.room(n, start, lim, b, old, r, ly, m, Nil{}, Fresh(m), area(b, m, lb), rm),
    watched.at(fs, b, start, lim, old, r, ly, m, ks, c, w, (%Equal.sym(Nat, Nw.Many(fs), n, Nr.many.of(own, S.Call.is_own(own, c), es, xs)) : Gc.Le(_, 24n); count.le(m, No.Sp(start, lim, b, old, r, ly), n, rm)), lb, u, wt)))))))

def Base(s: S.Space) -> Nat:
  match s:
    case S.Space{_, _, base, _, _, _}:
      base

def wide(+y: Rt.Layout, s: S.Space, +e: {y == Tn.layout() : Rt.Layout}, f: S.Space.fit(y, s)) -> Gc.Le(964n, Base(s)):
  match s f:
    case S.Space{_, _, +base, _, Gc.Regs{_, _, _, _, _, _, _, _}, S.Lay{_, _}} Tuple{l, _}:
      K.le.trans(964n, 1024n, base, {==}, (%e : Gc.Le(Rt.Layout.start(_), base); l))

def over.go(n: Nat, +a: Nat, b: Nat, h: Gc.Le(Nat.add(n, a), b)) -> Gc.Le(a, Nat.sub(b, n)):
  match n b h:
    case 0n 0n h:
      h
    case 0n 1n+_ h:
      h
    case 1n+_ 0n h:
      K.ff(Gc.Le(a, 0n), h)
    case 1n+(+n) 1n+(+b) h:
      over.go(n, a, b, h)

# LEMMA
def words(+own: Maybe<&2, S.Own>, +c: Ss.Call, +w: Nt.Wd, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +ys: N.Halfs(), +v: Mm.Buffers, +two: Nat, +m: H.Mem(), +ks: Spots(), +notes: Spots(), +ss: Lanes(), s: S.Space, +y: Rt.Layout, +e: {y == Tn.layout() : Rt.Layout}, ft: S.Space.fit(y, s),
  u: Nw.Sure(m, Fresh(m), S.Space.lay(s), ks, ks, S.Call.frames(c), w), h: N.Task.words(own, c, w, es, xs, ys, v, two, S.Cells{m, ks, notes, ss}, s)) -> N.Task.words(own, c, w, es, xs, ys, v, two, S.Cells{Fresh(m), ks, notes, ss}, s):
  match s ft u h:
    case S.Space{+start, +lim, +base, +old, +r, S.Lay{+new, +olds}} ft +u h:
      +l = {wide(y, S.Space{start, lim, base, old, r, S.Lay{new, olds}}, e, ft) : Gc.Le(964n, base)}
      +b = Nat.sub(base, 960n)
      +eb = {K.le.sub(960n, base, K.le.trans(960n, 964n, base, {==}, l)) : {Nat.add(960n, b) == base : Nat}}
      %eb : N.Task.words(own, c, w, es, xs, ys, v, two, S.Cells{Fresh(m), ks, notes, ss}, S.Space{start, lim, _, old, r, S.Lay{new, olds}})
      words.at(own, c, w, es, xs, ys, v, two, m, ks, notes, ss, b, start, lim, old, r, S.Lay{new, olds}, over.go(960n, 4n, base, l), u, (%Equal.sym(Nat, Nat.add(960n, b), base, eb) : N.Task.words(own, c, w, es, xs, ys, v, two, S.Cells{m, ks, notes, ss}, S.Space{start, lim, _, old, r, S.Lay{new, olds}}); h))
