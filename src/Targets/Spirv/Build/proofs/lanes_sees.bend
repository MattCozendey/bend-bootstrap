# What a lane sees of the memory
# ==============================
#
# A lane that goes on with a call was at that call some turns ago, with a memory m. Since then other lanes have written into their own places, have shown cells, and have given places back. So m is the memory
# of that time, and the state ties it to the memory of now only where the lane can look:
#   the bottom frame, what was shown when the call began (ks, the end of what is shown now), and the spans of the lane.
# Nobody else writes there, so what others do changes nothing here: LAW held.keeps. A place of others is in none of these lists, also when it is shown now, or when nobody has it any more.
# The first lane also sees all from its old space on, and how long the memory is: there it asks for more, and nobody else is behind its old space (S.Cells.last).
#
# WHAT ONE LANE READS OF ANOTHER is not said here but by a clause of ./lanes_now.bend on the buffers of now:
#   the value of an offer (halves 2 and 3 of its record)            Said.now, Records.quiet
#   who gave a task up, and where it lies (halves 6, 7 and 8)       Flags.now, Left.at, Task.leaves
#   the frame of an offer, a value, what lies in a place            Cells.told here: the words of the bottom frame, the shown cells and the notes
#   the boards, who took what, how much was taken                   Boards.now, Read.now, Deal.now, Boards.pages
#   what is said a second time                                      Echo.now
#   the halves 9 and 10 of a record                                 only that they are in the memory (Cells.real): a lane looks there only for its own mark
# The word 1 of the memory, that of the arrays, is of the first lane alone: so only that lane has it here.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/double.bend as D0
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/refs.bend as Rf
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_holds.bend as H
import ./lanes_apart.bend as A

# The texts
# ---------

def Bottom() -> Gc.Spot:
  Gc.Spot{2n, 2n}

# the memory m with the shown cells ks, and the rest as now
def Cells.seen(c: S.Cells, m: H.Mem(), ks: H.Spots()) -> S.Cells:
  match c:
    case S.Cells{_, _, notes, ss}:
      S.Cells{m, ks, notes, ss}

def Cells.shown(c: S.Cells) -> H.Spots():
  match c:
    case S.Cells{_, shown, _, _}:
      shown

# the places where more than one lane looks: the bottom frame, what is shown, and the notes
def Open(c: S.Cells) -> H.Spots():
  match c:
    case S.Cells{_, +shown, +notes, _}:
      Con{Bottom(), List.append(&2, Gc.Spot, shown, notes)}

# the words of the places ps are the same in the buffer 1 of u and v
def Spots.both(ps: H.Spots(), +u: Mm.Buffers, +v: Mm.Buffers) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Gc.Spot{+a, +n}, rest}:
      Gc.And(S.Words.both(Nat.double(n), u, 1, Nat.double(a), v, 1, Nat.double(a)), Spots.both(rest, u, v))

# what else the first lane sees: the word of the arrays and the arrays, how long the memory is, and all from its old space on
def Rest.both(l: Nat, s: S.Space, +u: Mm.Buffers, +v: Mm.Buffers) -> Data:
  match l s:
    case 0n S.Space{_, _, _, +old, _, _}:
      Gc.And(S.Words.both(4n, u, 1, 0n, v, 1, 0n), Gc.And(Sc.Buffer.same(u, v, 2), Hp.Ex(U32, n => Gc.And({W.Size(u, 1) == Some{n} : Maybe<&2, U32>}, Gc.And({W.Size(v, 1) == Some{n} : Maybe<&2, U32>},
        S.Words.both(Nat.sub(U32.to_nat(n), Nat.double(old)), u, 1, Nat.double(old), v, 1, Nat.double(old)))))))
    case 1n+_ _:
      Unit

# in place of S.View.same: u and v are the same for the lane l, which has the memory s and sees the shown cells ks. The code, and its control from the registers on, are as there
def Lane.view(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +s: S.Space, +u: Mm.Buffers, +v: Mm.Buffers, +two: Nat) -> Data:
  Gc.And(Spots.both(Con{Bottom(), ks}, u, v), Gc.And(Spots.both(S.Space.spans(y, s), u, v), Gc.And(Rest.both(l, s, u, v), Gc.And(Sc.Buffer.same(u, v, 3), S.Words.both(Nat.sub(Sl.Slice.links(two), 16n), u, 0, 16n, v, 0, 16n)))))

# m has what the lane sees of the memory of now, but for its own words
def Lane.memory(+ks: H.Spots(), +cs: S.Cells, +m: H.Mem()) -> Data:
  Gc.And(Hp.Spots.more(ks, Cells.shown(cs)), Hp.Spots.same(Con{Bottom(), ks}, S.Cells.mem(cs), m))

# both, for a lane that goes on or leaves
def Lane.held(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +cs: S.Cells, +s: S.Space, +m: H.Mem(), +u: Mm.Buffers, +v: Mm.Buffers, +two: Nat) -> Data:
  Gc.And(Lane.memory(ks, cs, m), Lane.view(l, y, ks, s, u, v, two))

# the buffer 1 has the word of the memory. Behind its end the memory says nothing: there are the pieces of lanes that have not come yet
def Word.told(w: Maybe<&2, Nt.Wd>, +n: Lr.Nums, +ms: Lw.Marks(), +bs: Mm.Buffers, +a: Nat) -> Data:
  match w:
    case None{}:
      Unit
    case Some{w}:
      Lw.Has(n, ms, w, bs, 1, a)

def Words.told(k: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +bs: Mm.Buffers, +a: Nat) -> Data:
  match k:
    case 0n:
      Unit
    case 1n+p:
      Gc.And(Word.told(Nt.Wds.get(m, a), n, ms, bs, a), Words.told(p, n, ms, m, bs, 1n+a))

# the buffer 1 has the words of the places ps
def Spots.told(ps: H.Spots(), +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +bs: Mm.Buffers) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Gc.Spot{+a, +k}, rest}:
      Gc.And(Words.told(k, n, ms, m, bs, a), Spots.told(rest, n, ms, m, bs))

# ONE CLAUSE FOR ALL LANES: the memory of the state is that of the buffers where more than one lane looks. Who takes an offer, a value or a task that was left reads it from here
def Cells.told(+n: Lr.Nums, +ms: Lw.Marks(), +bs: Mm.Buffers, c: S.Cells) -> Data:
  match c:
    case S.Cells{+m, +shown, +notes, _}:
      Spots.told(Con{Bottom(), List.append(&2, Gc.Spot, shown, notes)}, n, ms, m, bs)

# Words that are the same
# -----------------------

def Mu() -> Data:
  Maybe<&2, U32>

def words.refl(n: Nat, +v: Mm.Buffers, +b: U32, +i: Nat) -> S.Words.both(n, v, b, i, v, b, i):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      ({==}, words.refl(p, v, b, i))

def words.trans(n: Nat, +t: Mm.Buffers, +u: Mm.Buffers, +v: Mm.Buffers, +b: U32, +i: Nat, h: S.Words.both(n, t, b, i, u, b, i), g: S.Words.both(n, u, b, i, v, b, i)) -> S.Words.both(n, t, b, i, v, b, i):
  match n h g:
    case 0n _ _:
      Unit{}
    case 1n++p Tuple{x, xs} Tuple{y, ys}:
      (Equal.trans(Mu(), Me.Read(t, b, Gr.U(Nat.add(i, p))), Me.Read(u, b, Gr.U(Nat.add(i, p))), Me.Read(v, b, Gr.U(Nat.add(i, p))), x, y), words.trans(p, t, u, v, b, i, xs, ys))

def spots.refl(ps: H.Spots(), +v: Mm.Buffers) -> Spots.both(ps, v, v):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest}:
      (words.refl(Nat.double(n), v, 1, Nat.double(a)), spots.refl(rest, v))

def spots.trans(ps: H.Spots(), +t: Mm.Buffers, +u: Mm.Buffers, +v: Mm.Buffers, h: Spots.both(ps, t, u), g: Spots.both(ps, u, v)) -> Spots.both(ps, t, v):
  match ps h g:
    case Nil{} _ _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{x, xs} Tuple{y, ys}:
      (words.trans(Nat.double(n), t, u, v, 1, Nat.double(a), x, y), spots.trans(rest, t, u, v, xs, ys))

# the end of a list
def spots.end(js: H.Spots(), +ks: H.Spots(), +u: Mm.Buffers, +v: Mm.Buffers, h: Spots.both(List.append(&2, Gc.Spot, js, ks), u, v)) -> Spots.both(ks, u, v):
  match js h:
    case Nil{} h:
      h
    case Con{Gc.Spot{_, _}, rest} Tuple{_, more}:
      spots.end(rest, ks, u, v, more)

def same.end(js: H.Spots(), +ks: H.Spots(), +m: H.Mem(), +k: H.Mem(), h: Hp.Spots.same(List.append(&2, Gc.Spot, js, ks), m, k)) -> Hp.Spots.same(ks, m, k):
  match js h:
    case Nil{} h:
      h
    case Con{Gc.Spot{_, _}, rest} Tuple{_, more}:
      same.end(rest, ks, m, k, more)

# m and k are the words of an old memory, n those of the one of now
def same.on(ps: H.Spots(), +m: H.Mem(), +n: H.Mem(), +k: H.Mem(), h: Hp.Spots.same(ps, m, k), g: Hp.Spots.same(ps, m, n)) -> Hp.Spots.same(ps, n, k):
  match ps h g:
    case Nil{} _ _:
      Unit{}
    case Con{Gc.Spot{+a, +j}, rest} Tuple{x, xs} Tuple{y, ys}:
      (Equal.trans(H.Mem(), Hp.Mem.words(j, k, a), Hp.Mem.words(j, m, a), Hp.Mem.words(j, n, a), x, Equal.sym(H.Mem(), Hp.Mem.words(j, n, a), Hp.Mem.words(j, m, a), y)), same.on(rest, m, n, k, xs, ys))

def buffer(+t: Mm.Buffers, +u: Mm.Buffers, +v: Mm.Buffers, +b: U32, h: Sc.Buffer.same(t, u, b), g: Sc.Buffer.same(u, v, b)) -> Sc.Buffer.same(t, v, b):
  Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(t, b), Mm.Buffers.at(u, b), Mm.Buffers.at(v, b), h, g)

def Size.words(+t: Mm.Buffers, +v: Mm.Buffers, +old: Nat, +n: U32) -> Data:
  S.Words.both(Nat.sub(U32.to_nat(n), Nat.double(old)), t, 1, Nat.double(old), v, 1, Nat.double(old))

def rest.trans(l: Nat, s: S.Space, +t: Mm.Buffers, +u: Mm.Buffers, +v: Mm.Buffers, h: Rest.both(l, s, t, u), g: Rest.both(l, s, u, v)) -> Rest.both(l, s, t, v):
  match l s h g:
    case 0n S.Space{_, _, _, +old, _, _} Tuple{a, Tuple{b, Tuple{+n, Tuple{c, Tuple{+d, e}}}}} Tuple{a2, Tuple{b2, Tuple{+k, Tuple{c2, Tuple{d2, +e2}}}}}:
      +q = {K.some.inj(U32, k, n, Equal.trans(Mu(), Some{k}, W.Size(u, 1), Some{n}, Equal.sym(Mu(), W.Size(u, 1), Some{k}, c2), d)) : {k == n : U32}}
      (words.trans(4n, t, u, v, 1, 0n, a, a2), (buffer(t, u, v, 2, b, b2), (n, (c, ((%q : {W.Size(v, 1) == Some{_} : Mu()}; d2), words.trans(Nat.sub(U32.to_nat(n), Nat.double(old)), t, u, v, 1, Nat.double(old), e, (%q : Size.words(u, v, old, _); e2)))))))
    case 1n+_ _ _ _:
      Unit{}

# When a buffer has the whole memory
# ----------------------------------

def read.same(+u: Mm.Buffers, +v: Mm.Buffers, +i: U32, +x: U32, e: Sc.Buffer.same(u, v, 1), h: {Me.Read(u, 1, i) == Some{x} : Mu()}) -> {Me.Read(v, 1, i) == Some{x} : Mu()}:
  Equal.trans(Mu(), Me.Read(v, 1, i), Me.Read(u, 1, i), Some{x}, Equal.sym(Mu(), Me.Read(u, 1, i), Me.Read(v, 1, i), Equal.cong(Maybe<&2, Mm.Buffer>, Mu(), d => W.Read.at(d, i), Mm.Buffers.at(u, 1), Mm.Buffers.at(v, 1), e)), h)

def has.same(+n: Lr.Nums, +w: Nt.Wd, +u: Mm.Buffers, +v: Mm.Buffers, +a: Nat, +e: Sc.Buffer.same(u, v, 1), h: Ls.Has(n, w, u, 1, a)) -> Ls.Has(n, w, v, 1, a):
  match h:
    case (+lo, (+hi, (z, (x, y)))):
      (lo, (hi, (z, (read.same(u, v, Ls.At(a), lo, e, x), read.same(u, v, U32.add(Ls.At(a), 1), hi, e, y)))))

def word.told(q: Maybe<&2, Nt.Wd>, +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +u: Mm.Buffers, +v: Mm.Buffers, +a: Nat, +e: Sc.Buffer.same(u, v, 1), h: Lw.Words(m, n, ms, u, 1, 0n), f: {Nt.Wds.get(m, a) == q : Maybe<&2, Nt.Wd>}) -> Word.told(q, n, ms, v, a):
  match q f:
    case None{} _:
      Unit{}
    case Some{+w} f:
      has.same(Lw.Marked(n, ms), w, u, v, a, e, (%K.add.zero(a) : Ls.Has(Lw.Marked(n, ms), w, u, 1, _); Ls.word.get(m, a, Lw.Marked(n, ms), u, 1, 0n, w, h, Equal.trans(Maybe<&2, Nt.Wd>, List.get(&2, Nt.Wd, m, a), Nt.Wds.get(m, a), Some{w}, Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(m, a), List.get(&2, Nt.Wd, m, a), Rf.wds.get.eq(m, a)), f))))

def words.told(k: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +u: Mm.Buffers, +v: Mm.Buffers, +a: Nat, +e: Sc.Buffer.same(u, v, 1), +h: Lw.Words(m, n, ms, u, 1, 0n)) -> Words.told(k, n, ms, m, v, a):
  match k:
    case 0n:
      Unit{}
    case 1n+p:
      (word.told(Nt.Wds.get(m, a), n, ms, m, u, v, a, e, h, {==}), words.told(p, n, ms, m, u, v, 1n+a, e, h))

# whatever the places are
def spots.told(ps: H.Spots(), +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +u: Mm.Buffers, +v: Mm.Buffers, +e: Sc.Buffer.same(u, v, 1), +h: Lw.Words(m, n, ms, u, 1, 0n)) -> Spots.told(ps, n, ms, m, v):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{+a, +k}, rest}:
      (words.told(k, n, ms, m, u, v, a, e, h), spots.told(rest, n, ms, m, u, v, e, h))

def word.same(q: Maybe<&2, Nt.Wd>, +n: Lr.Nums, +ms: Lw.Marks(), +u: Mm.Buffers, +v: Mm.Buffers, +a: Nat, +e: Sc.Buffer.same(u, v, 1), h: Word.told(q, n, ms, u, a)) -> Word.told(q, n, ms, v, a):
  match q h:
    case None{} _:
      Unit{}
    case Some{+w} h:
      has.same(Lw.Marked(n, ms), w, u, v, a, e, h)

def words.same(k: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +u: Mm.Buffers, +v: Mm.Buffers, +a: Nat, +e: Sc.Buffer.same(u, v, 1), h: Words.told(k, n, ms, m, u, a)) -> Words.told(k, n, ms, m, v, a):
  match k h:
    case 0n _:
      Unit{}
    case 1n+p Tuple{x, xs}:
      (word.same(Nt.Wds.get(m, a), n, ms, u, v, a, e, x), words.same(p, n, ms, m, u, v, 1n+a, e, xs))

def spots.same(ps: H.Spots(), +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +u: Mm.Buffers, +v: Mm.Buffers, +e: Sc.Buffer.same(u, v, 1), h: Spots.told(ps, n, ms, m, u)) -> Spots.told(ps, n, ms, m, v):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +k}, rest} Tuple{x, xs}:
      (words.same(k, n, ms, m, u, v, a, e, x), spots.same(rest, n, ms, m, u, v, e, xs))

def cells.same(+n: Lr.Nums, +ms: Lw.Marks(), +u: Mm.Buffers, +v: Mm.Buffers, c: S.Cells, +e: Sc.Buffer.same(u, v, 1), h: Cells.told(n, ms, u, c)) -> Cells.told(n, ms, v, c):
  match c h:
    case S.Cells{+m, +shown, +notes, _} h:
      spots.same(Con{Bottom(), List.append(&2, Gc.Spot, shown, notes)}, n, ms, m, u, v, e, h)

# What others do changes nothing
# ------------------------------

def view.end(+l: Nat, +y: Rt.Layout, +js: H.Spots(), +ks: H.Spots(), +s: S.Space, +t: Mm.Buffers, +u: Mm.Buffers, +v: Mm.Buffers, +two: Nat, h: Lane.view(l, y, ks, s, t, u, two), g: Lane.view(l, y, List.append(&2, Gc.Spot, js, ks), s, u, v, two)) -> Lane.view(l, y, ks, s, t, v, two):
  match h g:
    case Tuple{Tuple{a0, a}, Tuple{b, Tuple{c, Tuple{d, e}}}} Tuple{Tuple{a1, a2}, Tuple{b2, Tuple{c2, Tuple{d2, e2}}}}:
      ((words.trans(4n, t, u, v, 1, 4n, a0, a1), spots.trans(ks, t, u, v, a, spots.end(js, ks, u, v, a2))), (spots.trans(S.Space.spans(y, s), t, u, v, b, b2), (rest.trans(l, s, t, u, v, c, c2), (buffer(t, u, v, 3, d, d2),
        words.trans(Nat.sub(Sl.Slice.links(two), 16n), t, u, v, 0, 16n, e, e2)))))

def more.trans(+ks: H.Spots(), +shown: H.Spots(), +shown2: H.Spots(), +h: Hp.Spots.more(ks, shown), g: Hp.Spots.more(shown, shown2)) -> Hp.Spots.more(ks, shown2):
  match h g:
    case Tuple{+js, +e} Tuple{+as, +e2}:
      (List.append(&2, Gc.Spot, as, js), Equal.trans(H.Spots(), shown2, List.append(&2, Gc.Spot, as, shown), List.append(&2, Gc.Spot, List.append(&2, Gc.Spot, as, js), ks), e2,
        (%Equal.sym(H.Spots(), shown, List.append(&2, Gc.Spot, js, ks), e) : {List.append(&2, Gc.Spot, as, _) == List.append(&2, Gc.Spot, List.append(&2, Gc.Spot, as, js), ks) : H.Spots()};
          Equal.sym(H.Spots(), List.append(&2, Gc.Spot, List.append(&2, Gc.Spot, as, js), ks), List.append(&2, Gc.Spot, as, List.append(&2, Gc.Spot, js, ks)), K.app.assoc(Gc.Spot, as, js, ks)))))

# LAW: others have written, from the buffers u to v and from the memory of cs to that of cs2, and have shown more. All that the lane l may see now is as it was. Then the lane still holds what it held
def held.keeps(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +cs: S.Cells, +cs2: S.Cells, +s: S.Space, +m: H.Mem(), +t: Mm.Buffers, +u: Mm.Buffers, +v: Mm.Buffers, +two: Nat, h: Lane.held(l, y, ks, cs, s, m, t, u, two),
  +more: Hp.Spots.more(Cells.shown(cs), Cells.shown(cs2)), g: Hp.Spots.same(Con{Bottom(), Cells.shown(cs)}, S.Cells.mem(cs), S.Cells.mem(cs2)), w: Lane.view(l, y, Cells.shown(cs), s, u, v, two)) -> Lane.held(l, y, ks, cs2, s, m, t, v, two):
  match h g:
    case Tuple{Tuple{Tuple{+js, +e}, Tuple{a0, a}}, x} Tuple{b0, b}:
      ((more.trans(ks, Cells.shown(cs), Cells.shown(cs2), (js, e), more), same.on(Con{Bottom(), ks}, S.Cells.mem(cs), S.Cells.mem(cs2), m, (a0, a), (b0, same.end(js, ks, S.Cells.mem(cs), S.Cells.mem(cs2), (%e : Hp.Spots.same(_, S.Cells.mem(cs), S.Cells.mem(cs2)); b))))),
        view.end(l, y, js, ks, s, t, u, v, two, x, (%e : Lane.view(l, y, _, s, u, v, two); w)))

# The start: a lane that is at its call now
# -----------------------------------------

def same.refl(ps: H.Spots(), +m: H.Mem()) -> Hp.Spots.same(ps, m, m):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest}:
      ({==}, same.refl(rest, m))

def rest.refl(l: Nat, s: S.Space, +v: Mm.Buffers, +n: U32, +e: {W.Size(v, 1) == Some{n} : Maybe<&2, U32>}) -> Rest.both(l, s, v, v):
  match l s:
    case 0n S.Space{_, _, _, +old, _, _}:
      (words.refl(4n, v, 1, 0n), ({==}, (n, (e, (e, words.refl(Nat.sub(U32.to_nat(n), Nat.double(old)), v, 1, Nat.double(old)))))))
    case 1n+_ _:
      Unit{}

def view.refl(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +s: S.Space, +v: Mm.Buffers, +two: Nat, +n: U32, +e: {W.Size(v, 1) == Some{n} : Maybe<&2, U32>}) -> Lane.view(l, y, ks, s, v, v, two):
  (spots.refl(Con{Bottom(), ks}, v), (spots.refl(S.Space.spans(y, s), v), (rest.refl(l, s, v, n, e), ({==}, words.refl(Nat.sub(Sl.Slice.links(two), 16n), v, 0, 16n)))))

def held.refl(+l: Nat, +y: Rt.Layout, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, +two: Nat, +n: U32, +e: {W.Size(v, 1) == Some{n} : Maybe<&2, U32>}) -> Lane.held(l, y, Cells.shown(cs), cs, s, S.Cells.mem(cs), v, v, two):
  (((Nil{}, {==}), same.refl(Con{Bottom(), Cells.shown(cs)}, S.Cells.mem(cs))), view.refl(l, y, Cells.shown(cs), s, v, two, n, e))

# When the memory, the arrays and the code are the same buffers
# --------------------------------------------------------------

def words.moved(n: Nat, +t: Mm.Buffers, +u: Mm.Buffers, +v: Mm.Buffers, +i: Nat, +e: Sc.Buffer.same(u, v, 1), h: S.Words.both(n, t, 1, i, u, 1, i)) -> S.Words.both(n, t, 1, i, v, 1, i):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{x, xs}:
      +q = {Gr.U(Nat.add(i, p)) : U32}
      (Equal.trans(Mu(), Me.Read(t, 1, q), Me.Read(u, 1, q), Me.Read(v, 1, q), x, Equal.cong(Maybe<&2, Mm.Buffer>, Mu(), d => W.Read.at(d, q), Mm.Buffers.at(u, 1), Mm.Buffers.at(v, 1), e)), words.moved(p, t, u, v, i, e, xs))

def spots.moved(ps: H.Spots(), +t: Mm.Buffers, +u: Mm.Buffers, +v: Mm.Buffers, +e: Sc.Buffer.same(u, v, 1), h: Spots.both(ps, t, u)) -> Spots.both(ps, t, v):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{x, xs}:
      (words.moved(Nat.double(n), t, u, v, Nat.double(a), e, x), spots.moved(rest, t, u, v, e, xs))

def size.moved(+u: Mm.Buffers, +v: Mm.Buffers, +n: U32, e: Sc.Buffer.same(u, v, 1), h: {W.Size(u, 1) == Some{n} : Maybe<&2, U32>}) -> {W.Size(v, 1) == Some{n} : Maybe<&2, U32>}:
  %e : {W.Size.of(_) == Some{n} : Maybe<&2, U32>}
  h

def rest.moved(l: Nat, s: S.Space, +t: Mm.Buffers, +u: Mm.Buffers, +v: Mm.Buffers, +e: Sc.Buffer.same(u, v, 1), +f: Sc.Buffer.same(u, v, 2), h: Rest.both(l, s, t, u)) -> Rest.both(l, s, t, v):
  match l s h:
    case 0n S.Space{_, _, _, +old, _, _} Tuple{a, Tuple{b, Tuple{+n, Tuple{c, Tuple{d, x}}}}}:
      (words.moved(4n, t, u, v, 0n, e, a), (buffer(t, u, v, 2, b, f), (n, (c, (size.moved(u, v, n, e, d), words.moved(Nat.sub(U32.to_nat(n), Nat.double(old)), t, u, v, Nat.double(old), e, x))))))
    case 1n+_ _ _:
      Unit{}

# control: that the words from the registers on are there too
def held.moved(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +cs: S.Cells, +s: S.Space, +m: H.Mem(), +t: Mm.Buffers, +u: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +e: Sc.Buffer.same(u, v, 1), +f: Sc.Buffer.same(u, v, 2), g: Sc.Buffer.same(u, v, 3),
  control: S.Words.both(Nat.sub(Sl.Slice.links(two), 16n), t, 0, 16n, u, 0, 16n) -> S.Words.both(Nat.sub(Sl.Slice.links(two), 16n), t, 0, 16n, v, 0, 16n), h: Lane.held(l, y, ks, cs, s, m, t, u, two)) -> Lane.held(l, y, ks, cs, s, m, t, v, two):
  match h:
    case Tuple{a, Tuple{b, Tuple{c, Tuple{d, Tuple{x, z}}}}}:
      (a, (spots.moved(Con{Bottom(), ks}, t, u, v, e, b), (spots.moved(S.Space.spans(y, s), t, u, v, e, c), (rest.moved(l, s, t, u, v, e, f, d), (buffer(t, u, v, 3, x, g), control(z))))))

# A write in a place of others
# ----------------------------

def away(+i: Nat, +j: Nat, +fi: Fn.Fits(i), +fj: Fn.Fits(j), e: {Nat.is_eq(j, i) == False{} : Bool}) -> {W.Apart(1, Gr.U(i), 1, Gr.U(j)) == True{} : Bool}:
  Equal.cong(Bool, Bool, b => Bool.not(b), U32.is_eq(Gr.U(j), Gr.U(i)), False{}, Equal.trans(Bool, U32.is_eq(Gr.U(j), Gr.U(i)), Nat.is_eq(j, i), False{}, Fn.eq(j, i, fj, fi), e))

# the word k is not one of the n words from i on
def Out(+i: Nat, +n: Nat, +k: Nat) -> Data:
  Gc.Alt(Gc.Le(Nat.add(i, n), k), Gc.Le(1n+k, i))

def out.ne(+i: Nat, +p: Nat, +k: Nat, h: Out(i, 1n+p, k)) -> {Nat.is_eq(Nat.add(i, p), k) == False{} : Bool}:
  match h:
    case Inl{a}:
      K.lt.ne(Nat.add(i, p), k, K.le.lt(Nat.add(i, p), k, (%K.add.succ(i, p) : Gc.Le(_, k); a)))
    case Inr{a}:
      M.ne.gt(Nat.add(i, p), k, K.le.trans(1n+k, i, Nat.add(i, p), a, K.le.add(i, p)))

def out.less(+i: Nat, +p: Nat, +k: Nat, h: Out(i, 1n+p, k)) -> Out(i, p, k):
  match h:
    case Inl{a}:
      Inl{K.le.trans(Nat.add(i, p), 1n+Nat.add(i, p), k, K.le.succ(Nat.add(i, p), Nat.add(i, p), K.le.refl(Nat.add(i, p))), (%K.add.succ(i, p) : Gc.Le(_, k); a))}
    case Inr{a}:
      Inr{a}

def words.wrote(n: Nat, +i: Nat, +k: Nat, +x: U32, +u: Mm.Buffers, +v: Mm.Buffers, +w: {Me.Write(u, 1, Gr.U(k), x) == Some{v} : Maybe<&2, Mm.Buffers>}, +fk: Fn.Fits(k), +fi: Fn.Fits(Nat.add(i, n)), +h: Out(i, n, k)) -> S.Words.both(n, u, 1, i, v, 1, i):
  match n fi h:
    case 0n _ _:
      Unit{}
    case 1n++p +fi +h:
      +q = {Nat.add(i, p) : Nat}
      +fq = {Nm.fits.le(Nu.n32(), q, Nat.add(i, 1n+p), (%Equal.sym(Nat, Nat.add(i, 1n+p), 1n+q, K.add.succ(i, p)) : Gc.Le(q, _); K.le.succ(q, q, K.le.refl(q))), fi) : Fn.Fits(q)}
      (Equal.sym(Mu(), Me.Read(v, 1, Gr.U(q)), Me.Read(u, 1, Gr.U(q)), W.other(u, 1, Gr.U(k), x, v, 1, Gr.U(q), w, away(k, q, fk, fq, out.ne(i, p, k, h)))), words.wrote(p, i, k, x, u, v, w, fk, fq, out.less(i, p, k, h)))

# LAW: one half of the word b of 64 bits is written, the word k of the buffer. It is in none of the places ps. All places are below hi
def spots.wrote(ps: H.Spots(), +b: Nat, +k: Nat, +hi: Nat, +x: U32, +u: Mm.Buffers, +v: Mm.Buffers, +w: {Me.Write(u, 1, Gr.U(k), x) == Some{v} : Maybe<&2, Mm.Buffers>}, +fk: Fn.Fits(k), +lo: Gc.Le(Nat.double(b), k), +up: Gc.Le(1n+k, Nat.double(1n+b)),
  +fh: Fn.Fits(Nat.double(hi)), i: A.Within(ps, 0n, hi), h: Hp.Spots.apart(ps, b, 1n)) -> Spots.both(ps, u, v):
  match ps i h:
    case Nil{} _ _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{Tuple{_, r}, ins} Tuple{Inl{c}, hs}:
      +e = {D0.double.add(a, n) : {Nat.double(Nat.add(a, n)) == Nat.add(Nat.double(a), Nat.double(n)) : Nat}}
      (words.wrote(Nat.double(n), Nat.double(a), k, x, u, v, w, fk, (%e : Fn.Fits(_); Nm.fits.le(Nu.n32(), Nat.double(Nat.add(a, n)), Nat.double(hi), K.double.le(Nat.add(a, n), hi, (%K.add.comm(n, a) : Gc.Le(_, hi); r)), fh)),
        Inr{K.le.trans(1n+k, Nat.double(1n+b), Nat.double(a), up, K.double.le(1n+b, a, c))}), spots.wrote(rest, b, k, hi, x, u, v, w, fk, lo, up, fh, ins, hs))
    case Con{Gc.Spot{+a, +n}, rest} Tuple{Tuple{_, r}, ins} Tuple{Inr{c}, hs}:
      +e = {D0.double.add(a, n) : {Nat.double(Nat.add(a, n)) == Nat.add(Nat.double(a), Nat.double(n)) : Nat}}
      (words.wrote(Nat.double(n), Nat.double(a), k, x, u, v, w, fk, (%e : Fn.Fits(_); Nm.fits.le(Nu.n32(), Nat.double(Nat.add(a, n)), Nat.double(hi), K.double.le(Nat.add(a, n), hi, (%K.add.comm(n, a) : Gc.Le(_, hi); r)), fh)),
        Inl{(%e : Gc.Le(_, k); K.le.trans(Nat.double(Nat.add(a, n)), Nat.double(b), k, K.double.le(Nat.add(a, n), b, (%K.add.comm(n, a) : Gc.Le(_, b); c)), lo))}), spots.wrote(rest, b, k, hi, x, u, v, w, fk, lo, up, fh, ins, hs))
