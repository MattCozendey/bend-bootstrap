# lanes: the records of a lane after it showed
# ============================================
#
# S.Records.at after a turn that shows: each new offer has its record among the notes, and the first word of it is the pointer to the frame that the lane watched, whose cells are shown now (new). The records of the old offers
# are as they were (old).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/impl.bend as Slt
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_watch.bend as Wa
import ./lanes_records.bend as Rs
import ./lanes_records_links.bend as Rl
import ./lanes_records_memory.bend as Rm
import ./lanes_records_all.bend as Ra
import ./lanes_records_kept.bend as Rk
import ./lanes_shows_holds.bend as Sh
import ./lanes_shows_watched.bend as Sw
import ./lanes_shows_list.bend as Sl
import ./lanes_shows_task.bend as Ta

# The new records
# ---------------

# writes from a on leave the word x before a
def later(+es: Rs.Ones(), +a: Nat, +b: Nat, +m0: H.Mem(), +m: H.Mem(), +x: Nat, +l: Gc.Le(1n+x, a)) -> {Nt.Mem.get(Ra.All.mem(es, a, b, m0, m), x) == Nt.Mem.get(m, x) : Nt.Wd}:
  %Equal.sym(H.Mem(), Ra.All.mem(es, a, b, m0, m), S.Puts.on(Rk.All.puts(es, a, b, m0), m), Rk.all.is(es, a, b, m0, m)) : {Nt.Mem.get(_, x) == Nt.Mem.get(m, x) : Nt.Wd}
  Wa.get.other(Rk.All.puts(es, a, b, m0), m, x, Sl.all.miss(es, a, b, m0, x, l))

def one.more(e: Rs.One, +a: Nat, +ns: H.Spots(), +x: Nat, +n: Nat, h: Gc.Spots.has(ns, x, n)) -> Gc.Spots.has(Rk.One.notes(e, a, ns), x, n):
  match e:
    case Rs.One{True{}, True{}, _, _, _, _, _}:
      Inr{h}
    case Rs.One{True{}, False{}, _, _, _, _, _}:
      h
    case Rs.One{False{}, _, _, _, _, _, _}:
      h

def notes.more(es: Rs.Ones(), +a: Nat, +ns: H.Spots(), +x: Nat, +n: Nat, h: Gc.Spots.has(ns, x, n)) -> Gc.Spots.has(Rk.All.notes(es, a, ns), x, n):
  match es:
    case Nil{}:
      h
    case Con{+e, +rest}:
      notes.more(rest, Rs.Next(e, a), Rk.One.notes(e, a, ns), x, n, one.more(e, a, ns, x, n, h))

def no.ptr(+xs: Gc.Tree, +k: H.Mem(), +shown: H.Spots(), +w: Nt.Wd, h: H.Points(Nt.Cell.frame{}, False{}, xs, k, Nil{}, Nil{}, shown, w)) -> {Gc.Wd.is_arr(w) == False{} : Bool}:
  (+a, (+o, (+e, _))) = h
  %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, o}, e) : {Gc.Wd.is_arr(_) == False{} : Bool}
  {==}

# a word that holds frames is a pointer
def no.arr(fs: S.Frames(), +k: H.Mem(), +shown: H.Spots(), +w: Nt.Wd, h: S.Holds.at(Re.Frames.tree(fs), k, Nil{}, Nil{}, shown, Gc.At.word{w})) -> {Gc.Wd.is_arr(w) == False{} : Bool}:
  match fs:
    case Nil{}:
      no.ptr(Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n, Nt.Fn.rt{Slt.Rt.done()}}}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.none{}}, Gc.Tree.nil{}}}, k, shown, w, H.points(Nt.Cell.frame{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n, Nt.Fn.rt{Slt.Rt.done()}}}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.none{}}, Gc.Tree.nil{}}}, k, Nil{}, Nil{}, shown, w, h))
    case Con{Fl.Frame{+f, +vs}, +rest}:
      no.ptr(Sw.Cell(f, vs, rest), k, shown, w, H.points(Nt.Cell.frame{}, False{}, Sw.Cell(f, vs, rest), k, Nil{}, Nil{}, shown, w, h))

# what everybody can read at a
def shown.at(+fs: S.Frames(), +k: H.Mem(), +shown: H.Spots(), +a: Nat, +w: Nt.Wd, +e: {Nt.Mem.get(k, a) == w : Nt.Wd}, +fk: H.Flat.none(k), +h: S.Holds(k, Sh.none(), shown, Re.Frames.tree(fs), w)) -> S.Holds.shown(k, shown, Re.Frames.tree(fs), a):
  %Equal.sym(Nt.Wd, Nt.Mem.get(k, a), w, e) : Gc.And({Gc.Wd.is_arr(_) == False{} : Bool}, S.Holds(k, S.Lay{Nil{}, Nil{}}, shown, Re.Frames.tree(fs), _))
  (no.arr(fs, k, shown, w, H.plain(k, Sh.none(), shown, Re.Frames.tree(fs), w, fk, h)), h)

# LAW. xs: the new entries, whose records are from a on; b: where the lane has the word of the first one. m0: the memory before the turn, m: with the records before a, and k: with all of them. zs: the frames that stay noted
def new(xs: Rl.News(), +a: Nat, +b: Nat, +m0: H.Mem(), +m: H.Mem(), +k: H.Mem(), +ns: H.Spots(), +notes: H.Spots(), +shown: H.Spots(), +ss: List<&2, S.Lane>, +zs: Ta.Noteds(), +w: Nt.Wd, +n: Nat, +ek: {k == Ra.All.mem(Rl.Ones(xs), a, b, m0, m) : H.Mem()}, +fk: H.Flat.none(k),
  sa: Sw.Same.words(List.length(&2, S.Frames(), S.Watched.noted(Ta.All(xs, zs))), m0, k, b), h: N.Watched.at(S.Watched.noted(Ta.All(xs, zs)), k, Sh.none(), shown, b, w, n)) -> S.Records.at(Rl.Entries(xs, a), S.Cells{k, shown, Ap.app(Rk.All.notes(Rl.Ones(xs), a, ns), notes), ss}):
  match xs ek sa h:
    case Nil{} _ _ _:
      Unit{}
    case Con{Rl.New.offer{S.Offer{+f, +o}, +fs, +p, +c, +fl, +fh, +fw}, +rest} +ek Tuple{+e0, sr} Tuple{Tuple{+x, _}, hr}:
      +es = Rl.Ones(rest)
      +w0 = Nt.Mem.get(m0, b)
      +m1 = Rm.Mem(m, a, w0)
      +a1 = Nat.add(6n, a)
      +ns1 = {Con{Gc.Spot{a, S.Record.words()}, ns} : H.Spots()}
      +at = {Equal.trans(Nt.Wd, Nt.Mem.get(k, a), Nt.Mem.get(m1, a), w0, (%Equal.sym(H.Mem(), k, Ra.All.mem(es, a1, 1n+b, m0, m1), ek) : {Nt.Mem.get(_, a) == Nt.Mem.get(m1, a) : Nt.Wd}; later(es, a1, 1n+b, m0, m1, a, K.le.right(5n, 1n+a))),
        M.get.same(Nt.Wds.set(Nt.Wds.set(Nt.Wds.set(Nt.Wds.set(m, Nat.add(1n, a), Rm.Any()), Nat.add(3n, a), Rm.Any()), Nat.add(4n, a), Rm.Any()), Nat.add(5n, a), Rm.Any()), a, w0)) : {Nt.Mem.get(k, a) == w0 : Nt.Wd}}
      ((H.app.left(Rk.All.notes(es, a1, ns1), notes, a, 6n, notes.more(es, a1, ns1, a, 6n, Inl{({==}, {==})})), shown.at(Con{f, fs}, k, shown, a, w0, at, fk, (%e0 : S.Holds(k, Sh.none(), shown, Re.Frames.tree(Con{f, fs}), _); x))),
        new(rest, a1, 1n+b, m0, m1, k, ns1, notes, shown, ss, zs, w, n, ek, fk, sr, hr))
    case Con{Rl.New.closed{+f, +fs, +p, +c, +fl, +fh, +fw}, +rest} +ek Tuple{_, sr} Tuple{_, hr}:
      new(rest, a, 1n+b, m0, m, k, ns, notes, shown, ss, zs, w, n, ek, fk, sr, hr)

# The old records
# ---------------

# what was shown is so in k too, with more shown
def bare(+m: H.Mem(), +k: H.Mem(), y: S.Lay, +shown: H.Spots(), h: H.Keeps(m, y, shown, k, y, shown)) -> H.Keeps(m, Sh.none(), shown, k, Sh.none(), H.Show.of(y, shown)):
  match y h:
    case S.Lay{+new, +old} Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, sb}}}}, Tuple{ss, _}}:
      ((Unit{}, (Unit{}, (Kp.more.refl(Nil{}), (Kp.more.refl(Nil{}), sb)))), (ss, H.show.more(S.Lay{new, old}, shown)))

# the first word of a note is as it was
def first(ns: H.Spots(), +m: H.Mem(), +k: H.Mem(), +id: Nat, +j: Nat, s: Hp.Spots.same(ns, m, k), h: Gc.Spots.has(ns, id, 1n+j)) -> {Nt.Mem.get(k, id) == Nt.Mem.get(m, id) : Nt.Wd}:
  Kp.words.first(1n+j, m, k, id, K.le.of_zero(j), Kp.same.at(ns, m, k, id, 1n+j, s, h))

# LAW
def old(es: Ta.Entries(), +m: H.Mem(), +k: H.Mem(), +shown: H.Spots(), +shown2: H.Spots(), +ns: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +ss2: List<&2, S.Lane>, +keeps: H.Keeps(m, Sh.none(), shown, k, Sh.none(), shown2), +g: Ah.Grows(m, k), +s: Hp.Spots.same(notes, m, k),
  h: S.Records.at(es, S.Cells{m, shown, notes, ss})) -> S.Records.at(es, S.Cells{k, shown2, Ap.app(ns, notes), ss2}):
  match es h:
    case Nil{} _:
      Unit{}
    case Con{S.Entry.closed{_, _}, rest} t:
      old(rest, m, k, shown, shown2, ns, notes, ss, ss2, keeps, g, s, t)
    case Con{S.Entry{+id, +o, _, +fs}, +rest} Tuple{Tuple{+has, Tuple{no, x}}, t}:
      +z = Re.Frames.tree(Con{S.Offer.frame(o), fs})
      +e = first(notes, m, k, id, 5n, s, has)
      ((Kp.has.app(ns, notes, id, 6n, has), (%Equal.sym(Nt.Wd, Nt.Mem.get(k, id), Nt.Mem.get(m, id), e) : Gc.And({Gc.Wd.is_arr(_) == False{} : Bool}, S.Holds(k, S.Lay{Nil{}, Nil{}}, shown2, z, _)); (no, H.keep(m, Sh.none(), shown, k, Sh.none(), shown2, z, Nt.Mem.get(m, id), keeps, g, x)))),
        old(rest, m, k, shown, shown2, ns, notes, ss, ss2, keeps, g, s, t))

# LAW: the old entries, and then the new ones
def both(es: Ta.Entries(), +ys: Ta.Entries(), +cs: S.Cells, h: S.Records.at(es, cs), g: S.Records.at(ys, cs)) -> S.Records.at(List.append(&2, S.Entry, es, ys), cs):
  match es h:
    case Nil{} _:
      g
    case Con{S.Entry.closed{_, _}, rest} t:
      both(rest, ys, cs, t, g)
    case Con{S.Entry{_, _, _, _}, rest} Tuple{x, t}:
      (x, both(rest, ys, cs, t, g))

# LEMMA: no write of the lane is to a note. As same.of of ./lanes_shows_told.bend
def notes.same(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +s: S.Space, +e: Ap.Of(ss, l, s), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +ls: H.Spots(), +c: P.Cover(ls, S.Space.spans(y, s)), +vs: List<&2, S.Put>, +g: S.Puts.in(vs, ls)) -> Hp.Spots.same(notes, m, S.Puts.on(vs, m)):
  +all = S.Spaces.spans(ss, y)
  +qs = S.Space.spans(y, s)
  +r = Ap.are.app(shown, Ap.app(notes, all), Ap.places.are(y, m, shown, notes, ss, fine))
  +q = Ap.are.app(notes, all, L.fst(S.Yes(S.Spots.are_apart(Ap.app(notes, all))), Ap.Apart(shown, Ap.app(notes, all)), r))
  +ba = L.snd(S.Yes(S.Spots.are_apart(all)), Ap.Apart(notes, all), q)
  Ap.puts.spots(notes, vs, m, ls, Ap.apart.sym(ls, notes, P.cover.apart(ls, qs, notes, c, Ap.apart.sym(notes, qs, Ap.spans.of(ss, y, l, s, notes, e, ba)))), g)
