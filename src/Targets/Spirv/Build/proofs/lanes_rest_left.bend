# What a lane that leaves wrote down stays
# ========================================
#
# For ./lanes_rest.bend. LEMMA left: N.Left.at of a task that is not in the hand of l, with the cells and the buffers after its turn. v and x: the buffers that the clause reads, before and after.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/rel.bend as Rl
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_now.bend as N
import ./lanes_saved.bend as Sa
import ./lanes_saved_memory.bend as Me2
import ./lanes_rest.bend as Re
import ./lanes_rest_view.bend as Vi
import ./lanes_rest_places.bend as Pl
import ./lanes_rest_clear.bend as Cl
import ./lanes_rest_seen.bend as Sn
import ./lanes_rest_shown.bend as Sh
import ./lanes_rest_held.bend as Hd
import ./lanes_rest_notes.bend as No2

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

# The 24 words of the note
# ------------------------

# both the words of the state and those of the buffers are the same
def Same(+m: H.Mem(), +k: H.Mem(), +v: Mm.Buffers, +x: Mm.Buffers, +a: Nat) -> Data:
  Gc.And({Hp.Mem.words(24n, k, a) == Hp.Mem.words(24n, m, a) : H.Mem()}, S.Words.both(48n, v, 1, Nat.double(a), x, 1, Nat.double(a)))

def same(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +a: Nat, +ev: Sc.Buffer.same(v, u, 1), +ex: Sc.Buffer.same(x, w, 1), h: No2.World(g, l, rs, ls, gone, cs, cs2, u, w), +j: Gc.Spots.has(N.Cells.notes(cs), a, 24n)) ->
  Same(S.Cells.mem(cs), S.Cells.mem(cs2), v, x, a):
  match h:
    case Tuple{Tuple{+kp, Tuple{+c1, Tuple{+c2, Tuple{+r, Tuple{+rf, Tuple{+had, +wr}}}}}}, Tuple{Tuple{Tuple{+are, +ap}, Tuple{_, Tuple{_, Tuple{Tuple{_, +he}, Tuple{_, Tuple{+fn, _}}}}}}, Tuple{_, Tuple{_, Tuple{_, Tuple{+z, _}}}}}}:
      +k = {(kp, (c1, (c2, (r, (rf, (had, wr)))))) : Sn.Known(g, l, rs, ls, gone, cs, cs2, u, w)}
      +c = Cl.note(N.Prog.layout(g), l, cs, rs, gone, u, w, a, 24n, {==}, z, had, r, are, ap, he, j)
      (Sn.mem(g, l, rs, ls, gone, cs, cs2, u, w, a, 24n, k, c), Sn.move(48n, u, w, v, x, 1, Nat.double(a), ev, ex, Sn.both(g, l, rs, ls, gone, cs, cs2, u, w, a, 24n, Cl.fit.at(N.Cells.notes(cs), a, 24n, fn, j), k, c)))

# the word q of the note
def word(+m: H.Mem(), +k: H.Mem(), +v: Mm.Buffers, +x: Mm.Buffers, +a: Nat, +q: Nat, +lt: Gc.Le(1n+q, 24n), h: Same(m, k, v, x, a)) -> {Nt.Mem.get(k, Nat.add(q, a)) == Nt.Mem.get(m, Nat.add(q, a)) : Nt.Wd}:
  match h:
    case Tuple{e, _}:
      No2.get(24n, q, m, k, a, lt, e)

# the half i of it
def half(+m: H.Mem(), +k: H.Mem(), +v: Mm.Buffers, +x: Mm.Buffers, +a: Nat, +q: Nat, +i: U32, +y: U32, +lt: Gc.Le(1n+Nat.add(Nat.double(q), U32.to_nat(i)), 48n), h: Same(m, k, v, x, a), g: S.Note.is(v, Nat.add(q, a), i, y)) -> S.Note.is(x, Nat.add(q, a), i, y):
  match h:
    case Tuple{_, +e}:
      No2.inside(v, x, a, 48n, q, i, y, lt, e, g)

def zero.in(+q: Nat, +lt: Gc.Le(1n+q, 24n)) -> Gc.Le(1n+Nat.add(Nat.double(q), 0n), 48n):
  Li.le([q], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{24n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{24n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{0n}}}, Li.E.k{48n}, (lt, (lt, Unit{})), {==})

def one.in(+q: Nat, +lt: Gc.Le(1n+q, 24n)) -> Gc.Le(1n+Nat.add(Nat.double(q), 1n), 48n):
  Li.le([q], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{24n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{24n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{1n}}}, Li.E.k{48n}, (lt, (lt, Unit{})), {==})

# The state around
# ----------------

# what is shown is the same, and there may be more
def Around(+m: H.Mem(), +k: H.Mem(), +shown: H.Spots(), +shown2: H.Spots()) -> Data:
  Gc.And(Hp.Spots.same(Con{Se.Bottom(), shown}, m, k), Hp.Spots.more(shown, shown2))

def tree(+m: H.Mem(), +k: H.Mem(), +shown: H.Spots(), +shown2: H.Spots(), +z: Gc.Tree, +a: Nat, h: Around(m, k, shown, shown2), +e: {Nt.Mem.get(k, a) == Nt.Mem.get(m, a) : Nt.Wd}, t: S.Holds.shown(m, shown, z, a)) -> S.Holds.shown(k, shown2, z, a):
  match h:
    case Tuple{s, o}:
      No2.tree.of(m, k, shown, shown2, z, a, s, o, e, t)

def offer(t: S.Entry, +m: H.Mem(), +k: H.Mem(), +v: Mm.Buffers, +x: Mm.Buffers, +a: Nat, +q: Nat, +lt: Gc.Le(1n+q, 24n), +h: Same(m, k, v, x, a), g: S.Left.offer(t, v, Nat.add(q, a))) -> S.Left.offer(t, x, Nat.add(q, a)):
  match t g:
    case S.Entry{+id, _, +p, _} Tuple{b, c}:
      (half(m, k, v, x, a, q, 0, S.Bytes(id), zero.in(q, lt), h, b), half(m, k, v, x, a, q, 1, S.Phase.number(p), one.in(q, lt), h, c))
    case S.Entry.closed{_, _} Tuple{b, c}:
      (half(m, k, v, x, a, q, 0, 0, zero.in(q, lt), h, b), half(m, k, v, x, a, q, 1, 4, one.in(q, lt), h, c))

def first.in(+q: Nat, +n: Nat, +h: Gc.Le(Nat.add(q, Nat.double(1n+n)), 24n)) -> Gc.Le(2n+q, 24n):
  Li.le([q, n], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}}, Li.E.k{24n}}], Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{24n}, (h, Unit{}), {==})

def next.in(+q: Nat, +n: Nat, +h: Gc.Le(Nat.add(q, Nat.double(1n+n)), 24n)) -> Gc.Le(Nat.add(2n+q, Nat.double(n)), 24n):
  Li.le([q, n], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}}, Li.E.k{24n}}], Li.E.a{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.d{Li.E.v{1n}}}, Li.E.k{24n}, (h, Unit{}), {==})

def before(+q: Nat, +h: Gc.Le(2n+q, 24n)) -> Gc.Le(1n+q, 24n):
  K.le.trans(1n+q, 2n+q, 24n, K.le.succ(1n+q, 1n+q, K.le.refl(1n+q)), h)

def offers(es: Es(), +m: H.Mem(), +k: H.Mem(), +shown: H.Spots(), +shown2: H.Spots(), +ns: H.Spots(), +ns2: H.Spots(), +ss: List<&2, S.Lane>, +ss2: List<&2, S.Lane>, +v: Mm.Buffers, +x: Mm.Buffers, +a: Nat, +q: Nat, +lt: Gc.Le(Nat.add(q, Nat.double(List.length(&2, S.Entry, es))), 24n), +h: Same(m, k, v, x, a), +o: Around(m, k, shown, shown2),
  g: S.Left.offers(es, S.Cells{m, shown, ns, ss}, v, Nat.add(q, a))) -> S.Left.offers(es, S.Cells{k, shown2, ns2, ss2}, x, Nat.add(q, a)):
  match es lt g:
    case Nil{} _ _:
      Unit{}
    case Con{+t, +rest} +lt Tuple{b, Tuple{c, d}}:
      +n = List.length(&2, S.Entry, rest)
      +l2 = first.in(q, n, lt)
      (tree(m, k, shown, shown2, Rl.Frames.tree(S.Entry.watch(t)), Nat.add(q, a), o, word(m, k, v, x, a, q, before(q, l2), h), b), (offer(t, m, k, v, x, a, 1n+q, l2, h, c), offers(rest, m, k, shown, shown2, ns, ns2, ss, ss2, v, x, a, 2n+q, next.in(q, n, lt), h, o, d)))

# the words that it watched point down the frames that are left
def watched.one(+m: H.Mem(), +k: H.Mem(), +shown: H.Spots(), +b: Nat, +y: Nt.Wd, +fs: S.Frames(), +j: Nat, +e: {Nt.Mem.get(k, b) == Nt.Mem.get(m, b) : Nt.Wd}, +s: Hp.Spots.same(shown, m, k), +t: Sh.Held(fs, m, shown, y), g: {Nt.Mem.get(m, b) == N.Frame.down(Nat.sub(List.length(&2, Fl.Frame, fs), j), m, y) : Nt.Wd}) ->
  {Nt.Mem.get(k, b) == N.Frame.down(Nat.sub(List.length(&2, Fl.Frame, fs), j), k, y) : Nt.Wd}:
  +i = Nat.sub(List.length(&2, Fl.Frame, fs), j)
  K.trans3(Nt.Wd, Nt.Mem.get(k, b), Nt.Mem.get(m, b), N.Frame.down(i, m, y), N.Frame.down(i, k, y), e, g, Equal.sym(Nt.Wd, N.Frame.down(i, k, y), N.Frame.down(i, m, y), Sh.down(i, fs, m, k, shown, y, s, K.sub.le(List.length(&2, Fl.Frame, fs), j), t)))

def watched(xs: List<&2, S.Frames()>, +m: H.Mem(), +k: H.Mem(), +shown: H.Spots(), +v: Mm.Buffers, +x: Mm.Buffers, +a: Nat, +q: Nat, +y: Nt.Wd, +fs: S.Frames(), +lt: Gc.Le(Nat.add(q, Nat.double(List.length(&2, S.Frames(), xs))), 24n), +h: Same(m, k, v, x, a), +s: Hp.Spots.same(shown, m, k), +t: Sh.Held(fs, m, shown, y),
  g: N.Left.watched(xs, m, Nat.add(q, a), y, List.length(&2, Fl.Frame, fs))) -> N.Left.watched(xs, k, Nat.add(q, a), y, List.length(&2, Fl.Frame, fs)):
  match xs lt g:
    case Nil{} _ _:
      Unit{}
    case Con{+f, +rest} +lt Tuple{Tuple{b, c}, d}:
      +n = List.length(&2, S.Frames(), rest)
      ((b, watched.one(m, k, shown, Nat.add(q, a), y, fs, List.length(&2, Fl.Frame, f), word(m, k, v, x, a, q, before(q, first.in(q, n, lt)), h), s, t, c)), watched(rest, m, k, shown, v, x, a, 2n+q, y, fs, next.in(q, n, lt), h, s, t, d))

# a word that all can see, plain
def held(+fs: S.Frames(), +m: H.Mem(), +shown: H.Spots(), +a: Nat, h: S.Holds.shown(m, shown, Rl.Frames.tree(fs), a)) -> Sh.Held(fs, m, shown, Nt.Mem.get(m, a)):
  match h:
    case Tuple{+n, p}:
      H.shown.plain(m, shown, Rl.Frames.tree(fs), Nt.Mem.get(m, a), n, p)

def entries.length(es: Es()) -> {List.length(&2, S.Frames(), S.Watched.entries(es, Nil{})) == List.length(&2, S.Entry, es) : Nat}:
  match es:
    case Nil{}:
      {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, S.Frames(), S.Watched.entries(rest, Nil{})), List.length(&2, S.Entry, rest), entries.length(rest))

def six.in(+n: Nat, +h: Gc.Le(1n+n, 8n)) -> Gc.Le(Nat.add(4n, Nat.double(n)), 24n):
  Li.le([n], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}], Li.E.a{Li.E.k{4n}, Li.E.d{Li.E.v{0n}}}, Li.E.k{24n}, (h, (h, Unit{})), {==})

# The clause
# ----------

# the halves 6 + b and 8 of the record
def Halves(+v: Mm.Buffers, +x: Mm.Buffers, +id: Nat, +b: U32) -> Data:
  Gc.And({Me.Read(v, 1, U32.add(Ls.At(id), U32.add(6, b))) == Me.Read(x, 1, U32.add(Ls.At(id), U32.add(6, b))) : Mu()}, {Me.Read(v, 1, U32.add(Ls.At(id), 8)) == Me.Read(x, 1, U32.add(Ls.At(id), 8)) : Mu()})

def read(+v: Mm.Buffers, +x: Mm.Buffers, +i: U32, +y: U32, e: {Me.Read(v, 1, i) == Me.Read(x, 1, i) : Mu()}, h: {Me.Read(v, 1, i) == Some{y} : Mu()}) -> {Me.Read(x, 1, i) == Some{y} : Mu()}:
  Equal.trans(Mu(), Me.Read(x, 1, i), Me.Read(v, 1, i), Some{y}, Equal.sym(Mu(), Me.Read(v, 1, i), Me.Read(x, 1, i), e), h)

def watch.in(+n: Nat, +c: Nat, +e: {c == n : Nat}, +h: Gc.Le(1n+n, 8n)) -> Gc.Le(Nat.add(2n, Nat.double(1n+c)), 24n):
  %Equal.sym(Nat, c, n, e) : Gc.Le(Nat.add(2n, Nat.double(1n+_)), 24n)
  six.in(n, h)

def left.of(+own: Nat, +ob: Nc.Beside, +ofs: S.Frames(), +id: Nat, +r: Nc.Beside, +fs: S.Frames(), +es: Es(), +m: H.Mem(), +k: H.Mem(), +shown: H.Spots(), +shown2: H.Spots(), +ns: H.Spots(), +ns2: H.Spots(), +ss: List<&2, S.Lane>, +ss2: List<&2, S.Lane>, +v: Mm.Buffers, +x: Mm.Buffers, +b: U32, +a: Nat,
  +few: Gc.Le(1n+List.length(&2, S.Entry, es), 8n), +ar: Around(m, k, shown, shown2), +s: Hp.Spots.same(shown, m, k), +e6: {Me.Read(v, 1, U32.add(Ls.At(id), U32.add(6, b))) == Me.Read(x, 1, U32.add(Ls.At(id), U32.add(6, b))) : Mu()}, +e8: {Me.Read(v, 1, U32.add(Ls.At(id), 8)) == Me.Read(x, 1, U32.add(Ls.At(id), 8)) : Mu()},
  j: Gc.And(Gc.Spots.has(ns2, a, 24n), Same(m, k, v, x, a)), h1: S.Note.is(v, id, U32.add(6, b), 1), h2: S.Note.is(v, id, 8, S.Bytes(a)), h3: S.Note.is(v, a, 0, Gr.U(1n+List.length(&2, S.Entry, es))), +h4: S.Holds.shown(m, shown, Rl.Frames.tree(Nc.Beside.frames(r, fs)), 1n+a),
  h5: S.Holds.shown(m, shown, Rl.Frames.tree(Nc.Beside.frames(ob, ofs)), 2n+a), h6: S.Note.is(v, 3n+a, 0, S.Bytes(own)), h7: S.Note.is(v, 3n+a, 1, 3), h8: S.Left.offers(es, S.Cells{m, shown, ns, ss}, v, 4n+a),
  h9: N.Left.watched(Con{Nc.Beside.frames(ob, ofs), S.Watched.entries(es, Nil{})}, m, 2n+a, Nt.Mem.get(m, 1n+a), List.length(&2, Fl.Frame, Nc.Beside.frames(r, fs)))) ->
  Gc.And(Gc.Spots.has(ns2, a, N.Left.words()), Gc.And(S.Note.is(x, id, U32.add(6, b), 1), Gc.And(S.Note.is(x, id, 8, S.Bytes(a)), Gc.And(S.Note.is(x, a, 0, Gr.U(1n+List.length(&2, S.Entry, es))),
    Gc.And(S.Holds.shown(k, shown2, Rl.Frames.tree(Nc.Beside.frames(r, fs)), 1n+a), Gc.And(S.Holds.shown(k, shown2, Rl.Frames.tree(Nc.Beside.frames(ob, ofs)), 2n+a),
      Gc.And(S.Note.is(x, 3n+a, 0, S.Bytes(own)), Gc.And(S.Note.is(x, 3n+a, 1, 3), Gc.And(S.Left.offers(es, S.Cells{k, shown2, ns2, ss2}, x, 4n+a),
        N.Left.watched(Con{Nc.Beside.frames(ob, ofs), S.Watched.entries(es, Nil{})}, k, 2n+a, Nt.Mem.get(k, 1n+a), List.length(&2, Fl.Frame, Nc.Beside.frames(r, fs)))))))))))):
  match j:
    case Tuple{j2, +sm}:
      +gs = Nc.Beside.frames(r, fs)
      +e1 = word(m, k, v, x, a, 1n, {==}, sm)
      (j2, (read(v, x, U32.add(Ls.At(id), U32.add(6, b)), 1, e6, h1), (read(v, x, U32.add(Ls.At(id), 8), S.Bytes(a), e8, h2), (half(m, k, v, x, a, 0n, 0, Gr.U(1n+List.length(&2, S.Entry, es)), {==}, sm, h3),
        (tree(m, k, shown, shown2, Rl.Frames.tree(gs), 1n+a, ar, e1, h4), (tree(m, k, shown, shown2, Rl.Frames.tree(Nc.Beside.frames(ob, ofs)), 2n+a, ar, word(m, k, v, x, a, 2n, {==}, sm), h5),
          (half(m, k, v, x, a, 3n, 0, S.Bytes(own), {==}, sm, h6), (half(m, k, v, x, a, 3n, 1, 3, {==}, sm, h7), (offers(es, m, k, shown, shown2, ns, ns2, ss, ss2, v, x, a, 4n, six.in(List.length(&2, S.Entry, es), few), sm, ar, h8),
            (%Equal.sym(Nt.Wd, Nt.Mem.get(k, 1n+a), Nt.Mem.get(m, 1n+a), e1) : N.Left.watched(Con{Nc.Beside.frames(ob, ofs), S.Watched.entries(es, Nil{})}, k, 2n+a, _, List.length(&2, Fl.Frame, gs));
              watched(Con{Nc.Beside.frames(ob, ofs), S.Watched.entries(es, Nil{})}, m, k, shown, v, x, a, 2n, Nt.Mem.get(m, 1n+a), gs, watch.in(List.length(&2, S.Entry, es), List.length(&2, S.Frames(), S.Watched.entries(es, Nil{})), entries.length(es), few), sm, s, held(gs, m, shown, 1n+a, h4), h9)))))))))))

def around.same(+m: H.Mem(), +k: H.Mem(), +shown: H.Spots(), +shown2: H.Spots(), h: Around(m, k, shown, shown2)) -> Hp.Spots.same(shown, m, k):
  match h:
    case Tuple{Tuple{_, s}, _}:
      s

# LEMMA. next: the note is still one, and its words are the same
def left(+own: Nat, +oi: Fl.Frame, +ob: Nc.Beside, +ofs: S.Frames(), +hd: S.Hand, +id: Nat, +o: S.Offer, +r: Nc.Beside, +fs: S.Frames(), +es: Es(), +m: H.Mem(), +k: H.Mem(), +shown: H.Spots(), +shown2: H.Spots(), +ns: H.Spots(), +ns2: H.Spots(), +ss: List<&2, S.Lane>, +ss2: List<&2, S.Lane>, +v: Mm.Buffers, +x: Mm.Buffers, +b: U32,
  +few: Gc.Le(1n+List.length(&2, S.Entry, es), 8n), +ar: Around(m, k, shown, shown2), hs: Halves(v, x, id, b), next: @+a: Nat -> Gc.Spots.has(ns, a, 24n) -> Gc.And(Gc.Spots.has(ns2, a, 24n), Same(m, k, v, x, a)),
  h: N.Left.at(S.Cells{m, shown, ns, ss}, v, b, S.Task{Some{S.Own{own, S.Offer{oi, ob}, ofs}}, hd, S.Point.waits{id, o, r, fs}, es})) -> N.Left.at(S.Cells{k, shown2, ns2, ss2}, x, b, S.Task{Some{S.Own{own, S.Offer{oi, ob}, ofs}}, hd, S.Point.waits{id, o, r, fs}, es}):
  match hs h:
    case Tuple{e6, e8} Tuple{+a, Tuple{j, Tuple{h1, Tuple{h2, Tuple{h3, Tuple{h4, Tuple{h5, Tuple{h6, Tuple{h7, Tuple{h8, h9}}}}}}}}}}:
      (a, left.of(own, ob, ofs, id, r, fs, es, m, k, shown, shown2, ns, ns2, ss, ss2, v, x, b, a, few, ar, around.same(m, k, shown, shown2, ar), e6, e8, next(a)(j), h1, h2, h3, h4, h5, h6, h7, h8, h9))
