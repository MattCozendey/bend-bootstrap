# One turn of the machine for a lane is one turn of its walk
# ==========================================================
#
# Lane.goes of lanes_now.bend says where a lane is by a walk of the plain machine (N.Since, N.Steps) from its call on. The buffers w at the end of the walk are not those that the lane sees, v: words of other lanes are in w as they were at the
# call, the lane has notes in its cells (N.Notes.kept), and the first words of control may have other numbers. Sees is what the state says of w and v.
#
# LEMMA code: a code that does something on w does the same on v, when each word that it touches is the lane's own (Touches.own): then Sees holds of the buffers after it, without an answer that waits. This is for each lane, the first one or a helper,
# for each place of its call, and for each code: the turn of the machine, and the one with a mark of ../../Machine/group.bend. LEMMA turn: for N.Turned. LEMMA back: from the turn that the lane made on v, when the walk makes one on w.
#
# The words of control that a turn may read are those from the registers on; and the question and the answer of the host, the words 3 to 5, when an answer waits. It may write each one. A HELPER TOUCHES NO WORD OF THE ARRAYS: its turn that reads one
# is no turn of the machine on v (Blank of ./lanes_inside_ahead.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_step.bend as Ts
import ../../Machine/proofs/together_exp.bend as Xt
import ../../Machine/proofs/together_law.bend as Tl
import ../../Machine/proofs/together_same.bend as Sm
import ../../Machine/proofs/together_alike.bend as Ta
import ../../Machine/proofs/like_code.bend as Lc
import ../../Machine/proofs/note_code.bend as Nc
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/stores_both.bend as Bo
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/group.bend as Sl
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_holds.bend as H
import ./lanes_now.bend as N
import ./lanes_own_view.bend as O
import ./lanes_own_notes.bend as On
import ./lanes_inside_like.bend as Il

def Mu() -> Data:
  Maybe<&2, U32>

def Ms() -> Data:
  Maybe<&2, Mm.Buffers>

def Mst() -> Data:
  Maybe<&2, Me.St>

def Vs() -> Data:
  List<&2, U32>

def Is(+w: Mm.Buffers, +v: Mm.Buffers, +b: U32, +i: U32) -> Data:
  {Me.Read(w, b, i) == Me.Read(v, b, i) : Mu()}

def Touches(+c: Sh.Code, +vs: Vs(), +w: Mm.Buffers) -> T.Touches():
  T.Code.touches(c, 0, 0, 0, vs, w)

# The words that are the lane's own
# ---------------------------------

# i is one of the n words from a on
def Among(+n: Nat, +a: Nat, +i: U32) -> Data:
  Hp.Ex(Nat, p => Gc.And(Gc.Le(1n+p, n), {i == Gr.U(Nat.add(a, p)) : U32}))

# the half word i is in one of the places ps
def Spot(ps: H.Spots(), +i: U32) -> Data:
  match ps:
    case Nil{}:
      Empty
    case Con{Gc.Spot{+a, +n}, rest}:
      Gc.Alt(Among(Nat.double(n), Nat.double(a), i), Spot(rest, i))

def Links(+two: Nat) -> Nat:
  Sl.Slice.links(two)

def Control(+two: Nat, +last: Bool, +i: U32) -> Data:
  Gc.Alt(Among(Nat.sub(Links(two), 16n), 16n, i), Gc.Alt(Gc.And({last == True{} : Bool}, Among(3n, 3n, i)), Among(4n, Nat.add(Links(two), 96n), i)))

# what only the first lane has: the arrays, the word of the arrays, and all from its old space on
def First(l: Nat, s: S.Space, +w: Mm.Buffers, +b: U32, +i: U32) -> Data:
  match l s:
    case 0n S.Space{_, _, _, +old, _, _}:
      Gc.Alt({b == 2 : U32}, Gc.And({b == 1 : U32}, Gc.Alt(Among(4n, 0n, i), Hp.Ex(U32, n => Gc.And({W.Size(w, 1) == Some{n} : Mu()}, Among(Nat.sub(U32.to_nat(n), Nat.double(old)), Nat.double(old), i))))))
    case 1n+_ _:
      Empty

def Own(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +s: S.Space, +two: Nat, +last: Bool, +w: Mm.Buffers, +b: U32, +i: U32) -> Data:
  Gc.Alt({b == 3 : U32}, Gc.Alt(Gc.And({b == 0 : U32}, Control(two, last, i)), Gc.Alt(Gc.And({b == 1 : U32}, Gc.Alt(Spot(Con{Se.Bottom(), ks}, i), Spot(S.Space.spans(y, s), i))), First(l, s, w, b, i))))

def Touch.own(t: T.Touch, +l: Nat, +y: Rt.Layout, +ks: H.Spots(), +s: S.Space, +two: Nat, +last: Bool, +w: Mm.Buffers) -> Data:
  match t:
    case T.Touch{False{}, +b, +i}:
      Own(l, y, ks, s, two, last, w, b, i)
    case T.Touch{True{}, +b, +i}:
      Gc.Alt(Own(l, y, ks, s, two, last, w, b, i), {b == 0 : U32})

def All.own(ts: T.Touches(), +l: Nat, +y: Rt.Layout, +ks: H.Spots(), +s: S.Space, +two: Nat, +last: Bool, +w: Mm.Buffers) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{+t, rest}:
      Gc.And(Touch.own(t, l, y, ks, s, two, last, w), All.own(rest, l, y, ks, s, two, last, w))

# the words that the lane notes since its call, and the last one of their list
def Notes(+ys: N.Halfs(), +n: Nat, +s: S.Space, +x: U32) -> O.Ps():
  List.append(&2, Nc.Note, On.Notes(ys, n, s), [On.Cell(S.Space.watch(s, 958n), 0, x)])

# ALL THAT IS ASKED OF THE TOUCHES: each word is the lane's own, and none is one of its notes
def Touches.own(+ts: T.Touches(), +l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +last: Bool, +w: Mm.Buffers) -> Data:
  Gc.And(All.own(ts, l, y, ks, s, two, last, w), O.Frees(Notes(ys, n, s, 0), ts))

# What the state says of the walk and of the lane
# -----------------------------------------------

def View(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +s: S.Space, +t: Mm.Buffers, +v: Mm.Buffers, +two: Nat) -> Data:
  Gc.And(Se.Lane.view(l, y, ks, s, t, v, two), N.Scan.same(t, v, two))

# w is where the walk is, t is w with the notes ys, and v is what the lane sees
def Sees(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +last: Bool, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(N.Unread(last, w, v), N.Arrays.none(l, w)), Gc.And(N.Notes.kept(ys, n, s, w, t), View(l, y, ks, s, t, v, two)))

# The notes
# ---------

def NRel(ps: O.Ps(), ts: T.Touches(), m: Mm.Buffers, u: Mm.Buffers) -> Data:
  K.P2(O.Frees(ps, ts), {O.Puts(ps, m) == Some{u} : Ms()})

def nreads(+ps: O.Ps(), +ts: T.Touches(), +c: U32, +j: U32, +m: Mm.Buffers, +u: Mm.Buffers, +a: NRel(ps, ts, m, u), +g: Ts.In(T.Touch{False{}, c, j}, ts)) -> Is(m, u, c, j):
  (f, e) = a
  O.puts.reads(ps, ts, c, j, m, u, f, e, g)

def NGoal(+ps: O.Ps(), +ts: T.Touches(), +u: Mm.Buffers, +c: U32, +j: U32, +x: U32, +z: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, z2 => K.P2({Me.Write(u, c, j, x) == Some{z2} : Ms()}, NRel(ps, ts, z, z2))>

def nwrites.of(+ps: O.Ps(), +ts: T.Touches(), +u: Mm.Buffers, +c: U32, +j: U32, +x: U32, +z: Mm.Buffers, f: O.Frees(ps, ts), h: O.Wrote2(ps, u, c, j, x, z)) -> NGoal(ps, ts, u, c, j, x, z):
  (+z2, (e, p)) = h
  (z2, (e, (f, p)))

def nwrites(+ps: O.Ps(), +ts: T.Touches(), +c: U32, +j: U32, +x: U32, +m: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +a: NRel(ps, ts, m, u), +g: Ts.In(T.Touch{True{}, c, j}, ts), +p: {Me.Write(m, c, j, x) == Some{z} : Ms()}) -> NGoal(ps, ts, u, c, j, x, z):
  (+f, e) = a
  nwrites.of(ps, ts, u, c, j, x, z, f, O.puts.writes(ps, ts, c, j, x, m, u, z, f, e, g, p))

# each word that is touched, read or written, is the same with the notes
def puts.read.of(+b: U32, +i: U32, +x: U32, +rest: O.Ps(), +c: U32, +j: U32, +m: Mm.Buffers, +u: Mm.Buffers, +f: {Nc.Is.at(c, j, b, i) == False{} : Bool}, h: O.Mid(m, b, i, x, rest, u), next: @+k: Mm.Buffers -> {O.Puts(rest, k) == Some{u} : Ms()} -> Is(k, u, c, j)) -> Is(m, u, c, j):
  (+k, (+e, r)) = h
  Equal.trans(Mu(), Me.Read(m, c, j), Me.Read(k, c, j), Me.Read(u, c, j), Equal.sym(Mu(), Me.Read(k, c, j), Me.Read(m, c, j), Nc.read.apart(m, b, i, x, k, K.p2.fst(Sm.Wrote(m, b, i, x, k), {Maybe.is_some(&2, U32, Me.Read(m, b, i)) == True{} : Bool}, Nc.wrote.of(m, b, i, x, k, e)), c, j, f)), next(k)(r))

def puts.read(ps: O.Ps(), +ts: T.Touches(), +w: Bool, +c: U32, +j: U32, +m: Mm.Buffers, +u: Mm.Buffers, fs: O.Frees(ps, ts), e: {O.Puts(ps, m) == Some{u} : Ms()}, +g: Ts.In(T.Touch{w, c, j}, ts)) -> Is(m, u, c, j):
  match ps fs e:
    case Nil{} _ e:
      Equal.cong(Mm.Buffers, Mu(), z => Me.Read(z, c, j), m, u, K.some.inj(Mm.Buffers, m, u, e))
    case Con{Nc.Note{+b, +i, +x}, +rest} Tuple{f, r} e:
      puts.read.of(b, i, x, rest, c, j, m, u, Nc.free.at(ts, w, c, j, b, i, f, g), O.mid.of(Me.Write(m, b, i, x), rest, u, e), k => p => puts.read(rest, ts, w, c, j, k, u, r, p, g))

def agree(xs: T.Touches(), +ps: O.Ps(), +ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers, +f: O.Frees(ps, ts), +e: {O.Puts(ps, m) == Some{u} : Ms()}, s: Xt.Subs(xs, ts)) -> Sm.Agree(xs, m, u):
  match xs s:
    case Nil{} _:
      Unit{}
    case Con{T.Touch{+w, +b, +i}, +rest} Tuple{+g, r}:
      (puts.read(ps, ts, w, b, i, m, u, f, e, g), agree(rest, ps, ts, m, u, f, e, r))

# no note changes a size
def puts.size.of(+b: U32, +i: U32, +x: U32, +rest: O.Ps(), +c: U32, +m: Mm.Buffers, +u: Mm.Buffers, h: O.Mid(m, b, i, x, rest, u), next: @+k: Mm.Buffers -> {O.Puts(rest, k) == Some{u} : Ms()} -> {W.Size(u, c) == W.Size(k, c) : Mu()}) -> {W.Size(u, c) == W.Size(m, c) : Mu()}:
  (+k, (+e, r)) = h
  Equal.trans(Mu(), W.Size(u, c), W.Size(k, c), W.Size(m, c), next(k)(r), W.size(m, b, i, x, k, c, e))

def puts.size(ps: O.Ps(), +c: U32, +m: Mm.Buffers, +u: Mm.Buffers, e: {O.Puts(ps, m) == Some{u} : Ms()}) -> {W.Size(u, c) == W.Size(m, c) : Mu()}:
  match ps e:
    case Nil{} e:
      Equal.cong(Mm.Buffers, Mu(), z => W.Size(z, c), u, m, Equal.sym(Mm.Buffers, m, u, K.some.inj(Mm.Buffers, m, u, e)))
    case Con{Nc.Note{+b, +i, +x}, +rest} e:
      puts.size.of(b, i, x, rest, c, m, u, O.mid.of(Me.Write(m, b, i, x), rest, u, e), k => p => puts.size(rest, c, k, u, p))

# The notes of the state are a list of writes
def Kept(+ys: N.Halfs(), +n: Nat, +s: S.Space, +ps: O.Ps()) -> Data:
  Gc.Alt({ps == On.Notes(ys, n, s) : O.Ps()}, Hp.Ex(U32, x => Gc.And(Gc.Le(U32.to_nat(x), 24n), {ps == Notes(ys, n, s, x) : O.Ps()})))

def kept.last(+ys: N.Halfs(), +n: Nat, +s: S.Space, +x: U32, +w: Mm.Buffers, +k: Mm.Buffers, +t: Mm.Buffers, +e: {N.Notes.put(ys, n, s, w) == Some{k} : Ms()}, +p: {N.Note.put(S.Space.watch(s, 958n), 0, x, k) == Some{t} : Ms()}) -> {O.Puts(Notes(ys, n, s, x), w) == Some{t} : Ms()}:
  +q = {[On.Cell(S.Space.watch(s, 958n), 0, x)] : O.Ps()}
  +f = {Equal.trans(Ms(), O.Puts(On.Notes(ys, n, s), w), N.Notes.put(ys, n, s, w), Some{k}, Equal.sym(Ms(), N.Notes.put(ys, n, s, w), O.Puts(On.Notes(ys, n, s), w), On.notes(ys, n, s, w)), e) : {O.Puts(On.Notes(ys, n, s), w) == Some{k} : Ms()}}
  K.trans3(Ms(), O.Puts(Notes(ys, n, s, x), w), On.After(O.Puts(On.Notes(ys, n, s), w), q), On.After(Some{k}, q), Some{t}, On.puts.app(On.Notes(ys, n, s), q, w), Equal.cong(Ms(), Ms(), z => On.After(z, q), O.Puts(On.Notes(ys, n, s), w), Some{k}, f),
    Equal.trans(Ms(), On.After(Some{k}, q), N.Note.put(S.Space.watch(s, 958n), 0, x, k), Some{t}, On.bind.some(N.Note.put(S.Space.watch(s, 958n), 0, x, k)), p))

def kept.to(+ys: N.Halfs(), +n: Nat, +s: S.Space, +w: Mm.Buffers, +t: Mm.Buffers, h: N.Notes.kept(ys, n, s, w, t)) -> Hp.Ex(O.Ps(), ps => Gc.And(Kept(ys, n, s, ps), {O.Puts(ps, w) == Some{t} : Ms()})):
  match h:
    case Inl{e}:
      (On.Notes(ys, n, s), (Inl{{==}}, Equal.trans(Ms(), O.Puts(On.Notes(ys, n, s), w), N.Notes.put(ys, n, s, w), Some{t}, Equal.sym(Ms(), N.Notes.put(ys, n, s, w), O.Puts(On.Notes(ys, n, s), w), On.notes(ys, n, s, w)), e)))
    case Inr{Tuple{+x, Tuple{l, Tuple{+k, Tuple{+e, +p}}}}}:
      (Notes(ys, n, s, x), (Inr{(x, (l, {==}))}, kept.last(ys, n, s, x, w, k, t, e, p)))

def last.mid(+ys: N.Halfs(), +n: Nat, +s: S.Space, +x: U32, +w: Mm.Buffers, +t: Mm.Buffers, +r: Ms(), +a: {O.Puts(On.Notes(ys, n, s), w) == r : Ms()}, h: {On.After(r, [On.Cell(S.Space.watch(s, 958n), 0, x)]) == Some{t} : Ms()}) ->
  Hp.Ex(Mm.Buffers, k => Gc.And({N.Notes.put(ys, n, s, w) == Some{k} : Ms()}, {N.Note.put(S.Space.watch(s, 958n), 0, x, k) == Some{t} : Ms()})):
  match r a h:
    case None{} _ h:
      K.none.some(Mm.Buffers, Hp.Ex(Mm.Buffers, k => Gc.And({N.Notes.put(ys, n, s, w) == Some{k} : Ms()}, {N.Note.put(S.Space.watch(s, 958n), 0, x, k) == Some{t} : Ms()})), t, h)
    case Some{+k} +a +h:
      (k, (Equal.trans(Ms(), N.Notes.put(ys, n, s, w), O.Puts(On.Notes(ys, n, s), w), Some{k}, On.notes(ys, n, s, w), a), Equal.trans(Ms(), N.Note.put(S.Space.watch(s, 958n), 0, x, k), On.After(Some{k}, [On.Cell(S.Space.watch(s, 958n), 0, x)]), Some{t}, Equal.sym(Ms(), On.After(Some{k}, [On.Cell(S.Space.watch(s, 958n), 0, x)]), N.Note.put(S.Space.watch(s, 958n), 0, x, k), On.bind.some(N.Note.put(S.Space.watch(s, 958n), 0, x, k))), h)))

def kept.back(+ys: N.Halfs(), +n: Nat, +s: S.Space, +ps: O.Ps(), +w: Mm.Buffers, +t: Mm.Buffers, k: Kept(ys, n, s, ps), +e: {O.Puts(ps, w) == Some{t} : Ms()}) -> N.Notes.kept(ys, n, s, w, t):
  match k:
    case Inl{+q}:
      Inl{Equal.trans(Ms(), N.Notes.put(ys, n, s, w), O.Puts(On.Notes(ys, n, s), w), Some{t}, On.notes(ys, n, s, w), (%q : {O.Puts(_, w) == Some{t} : Ms()}; e))}
    case Inr{Tuple{+x, Tuple{l, +q}}}:
      Inr{(x, (l, last.mid(ys, n, s, x, w, t, O.Puts(On.Notes(ys, n, s), w), {==}, Equal.trans(Ms(), On.After(O.Puts(On.Notes(ys, n, s), w), [On.Cell(S.Space.watch(s, 958n), 0, x)]), O.Puts(Notes(ys, n, s, x), w), Some{t},
        Equal.sym(Ms(), O.Puts(Notes(ys, n, s, x), w), On.After(O.Puts(On.Notes(ys, n, s), w), [On.Cell(S.Space.watch(s, 958n), 0, x)]), On.puts.app(On.Notes(ys, n, s), [On.Cell(S.Space.watch(s, 958n), 0, x)], w)), (%q : {O.Puts(_, w) == Some{t} : Ms()}; e)))))}

# whatever the last word of the list is, its place is the same
def frees.app.more(+b: U32, +j: U32, +c: U32, +rest: O.Ps(), +a: Nat, +i: U32, +z: U32, +ts: T.Touches(), +f: Nc.Free(ts, b, j), h: Gc.And(O.Frees(rest, ts), O.Frees(List.append(&2, Nc.Note, rest, [On.Cell(a, i, z)]), ts))) -> Gc.And(O.Frees(Con{Nc.Note{b, j, c}, rest}, ts), O.Frees(List.append(&2, Nc.Note, Con{Nc.Note{b, j, c}, rest}, [On.Cell(a, i, z)]), ts)):
  (g, r) = h
  ((f, g), (f, r))

def frees.app(ps: O.Ps(), +a: Nat, +i: U32, +x: U32, +z: U32, +ts: T.Touches(), h: O.Frees(List.append(&2, Nc.Note, ps, [On.Cell(a, i, x)]), ts)) -> Gc.And(O.Frees(ps, ts), O.Frees(List.append(&2, Nc.Note, ps, [On.Cell(a, i, z)]), ts)):
  match ps h:
    case Nil{} h:
      (Unit{}, h)
    case Con{Nc.Note{+b, +j, +c}, +rest} Tuple{+f, r}:
      frees.app.more(b, j, c, rest, a, i, z, ts, f, frees.app(rest, a, i, x, z, ts, r))

def frees.of(+ys: N.Halfs(), +n: Nat, +s: S.Space, +ps: O.Ps(), +ts: T.Touches(), k: Kept(ys, n, s, ps), h: O.Frees(Notes(ys, n, s, 0), ts)) -> O.Frees(ps, ts):
  match k:
    case Inl{+q}:
      %Equal.sym(O.Ps(), ps, On.Notes(ys, n, s), q) : O.Frees(_, ts)
      K.p2.fst(O.Frees(On.Notes(ys, n, s), ts), O.Frees(Notes(ys, n, s, 0), ts), frees.app(On.Notes(ys, n, s), S.Space.watch(s, 958n), 0, 0, 0, ts, h))
    case Inr{Tuple{+x, Tuple{_, +q}}}:
      %Equal.sym(O.Ps(), ps, Notes(ys, n, s, x), q) : O.Frees(_, ts)
      K.p2.snd(O.Frees(On.Notes(ys, n, s), ts), O.Frees(Notes(ys, n, s, x), ts), frees.app(On.Notes(ys, n, s), S.Space.watch(s, 958n), 0, 0, x, ts, h))

# An own word is the same in both
# -------------------------------

def one.if(q: Bool, +p: Nat, +k: Nat, +b: U32, +a: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +e: {Nat.is_eq(p, k) == q : Bool}, l: Gc.Le(1n+p, 1n+k), x: Is(t, v, b, Gr.U(Nat.add(a, k))), next: Gc.Le(1n+p, k) -> Is(t, v, b, Gr.U(Nat.add(a, p)))) -> Is(t, v, b, Gr.U(Nat.add(a, p))):
  match q:
    case True{}:
      %Equal.sym(Nat, p, k, K.eq.nat(p, k, e)) : Is(t, v, b, Gr.U(Nat.add(a, _)))
      x
    case False{}:
      next(O.le.drop(p, k, l, e))

def one(n: Nat, +p: Nat, +b: U32, +a: Nat, +t: Mm.Buffers, +v: Mm.Buffers, l: Gc.Le(1n+p, n), h: S.Words.both(n, t, b, a, v, b, a)) -> Is(t, v, b, Gr.U(Nat.add(a, p))):
  match n l h:
    case 0n l _:
      K.ff(Is(t, v, b, Gr.U(Nat.add(a, p))), l)
    case 1n++k l Tuple{x, r}:
      one.if(Nat.is_eq(p, k), p, k, b, a, t, v, {==}, l, x, z => one(k, p, b, a, t, v, z, r))

def among(+n: Nat, +a: Nat, +b: U32, +i: U32, +t: Mm.Buffers, +v: Mm.Buffers, g: Among(n, a, i), h: S.Words.both(n, t, b, a, v, b, a)) -> Is(t, v, b, i):
  (+p, (l, +e)) = g
  %Equal.sym(U32, i, Gr.U(Nat.add(a, p)), e) : Is(t, v, b, _)
  one(n, p, b, a, t, v, l, h)

def spot(ps: H.Spots(), +i: U32, +t: Mm.Buffers, +v: Mm.Buffers, g: Spot(ps, i), h: Se.Spots.both(ps, t, v)) -> Is(t, v, 1, i):
  match ps g h:
    case Nil{} g _:
      Empty.absurd(Is(t, v, 1, i), g)
    case Con{Gc.Spot{+a, +n}, +rest} Inl{g} Tuple{x, _}:
      among(Nat.double(n), Nat.double(a), 1, i, t, v, g, x)
    case Con{Gc.Spot{+a, +n}, +rest} Inr{g} Tuple{_, r}:
      spot(rest, i, t, v, g, r)

def control(+two: Nat, +last: Bool, +i: U32, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, g: Control(two, last, i), +wt: Is(w, t, 0, i), u: N.Unread(last, w, v), a: S.Words.both(Nat.sub(Links(two), 16n), t, 0, 16n, v, 0, 16n), b: N.Scan.same(t, v, two)) -> Is(t, v, 0, i):
  match g u:
    case Inl{g} _:
      among(Nat.sub(Links(two), 16n), 16n, 0, i, t, v, g, a)
    case Inr{Inl{Tuple{+e, _}}} Inl{+f}:
      K.ft(Is(t, v, 0, i), Equal.trans(Bool, True{}, last, False{}, Equal.sym(Bool, last, True{}, e), f))
    case Inr{Inl{Tuple{+e, g}}} Inr{Tuple{h, _}}:
      Equal.trans(Mu(), Me.Read(t, 0, i), Me.Read(w, 0, i), Me.Read(v, 0, i), Equal.sym(Mu(), Me.Read(w, 0, i), Me.Read(t, 0, i), wt), among(3n, 3n, 0, i, w, v, g, h))
    case Inr{Inr{g}} _:
      among(4n, Nat.add(Links(two), 96n), 0, i, t, v, g, b)

def first(l: Nat, s: S.Space, +b: U32, +i: U32, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, g: First(l, s, w, b, i), +z: {W.Size(t, 1) == W.Size(w, 1) : Mu()}, h: Se.Rest.both(l, s, t, v)) -> Is(t, v, b, i):
  match l s g h:
    case 0n S.Space{_, _, _, +old, _, _} Inl{+e} Tuple{_, Tuple{+a, _}}:
      %Equal.sym(U32, b, 2, e) : Is(t, v, _, i)
      O.buffer.read(t, v, 2, i, a)
    case 0n S.Space{_, _, _, +old, _, _} Inr{Tuple{+e, Inl{g}}} Tuple{a, _}:
      %Equal.sym(U32, b, 1, e) : Is(t, v, _, i)
      among(4n, 0n, 1, i, t, v, g, a)
    case 0n S.Space{_, _, _, +old, _, _} Inr{Tuple{+e, Inr{Tuple{+n, Tuple{+sn, +g}}}}} Tuple{_, Tuple{_, Tuple{+m, Tuple{+sm, Tuple{_, +a}}}}}:
      %Equal.sym(U32, b, 1, e) : Is(t, v, _, i)
      +q = {K.some.inj(U32, m, n, K.trans3(Mu(), Some{m}, W.Size(t, 1), W.Size(w, 1), Some{n}, Equal.sym(Mu(), W.Size(t, 1), Some{m}, sm), z, sn)) : {m == n : U32}}
      among(Nat.sub(U32.to_nat(n), Nat.double(old)), Nat.double(old), 1, i, t, v, g, (%q : S.Words.both(Nat.sub(U32.to_nat(_), Nat.double(old)), t, 1, Nat.double(old), v, 1, Nat.double(old)); a))
    case 1n+_ _ g _:
      Empty.absurd(Is(t, v, b, i), g)

# LEMMA
def own(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +s: S.Space, +two: Nat, +last: Bool, +b: U32, +i: U32, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, g: Own(l, y, ks, s, two, last, w, b, i), +z: {W.Size(t, 1) == W.Size(w, 1) : Mu()}, +wt: Is(w, t, b, i), u: N.Unread(last, w, v), a: View(l, y, ks, s, t, v, two)) -> Is(t, v, b, i):
  match g a:
    case Inl{+e} Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{+h, _}}}}, _}:
      %Equal.sym(U32, b, 3, e) : Is(t, v, _, i)
      O.buffer.read(t, v, 3, i, h)
    case Inr{Inl{Tuple{+e, g}}} Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, h}}}}, c}:
      %Equal.sym(U32, b, 0, e) : Is(t, v, _, i)
      control(two, last, i, w, t, v, g, (%e : Is(w, t, _, i); wt), u, h, c)
    case Inr{Inr{Inl{Tuple{+e, Inl{g}}}}} Tuple{Tuple{h, _}, _}:
      %Equal.sym(U32, b, 1, e) : Is(t, v, _, i)
      spot(Con{Se.Bottom(), ks}, i, t, v, g, h)
    case Inr{Inr{Inl{Tuple{+e, Inr{g}}}}} Tuple{Tuple{_, Tuple{h, _}}, _}:
      %Equal.sym(U32, b, 1, e) : Is(t, v, _, i)
      spot(S.Space.spans(y, s), i, t, v, g, h)
    case Inr{Inr{Inr{g}}} Tuple{Tuple{_, Tuple{_, Tuple{h, _}}}, _}:
      first(l, s, b, i, w, t, v, g, z, h)

# so the code meets the same words in t and in v
def meets(xs: T.Touches(), +ps: O.Ps(), +ts: T.Touches(), +l: Nat, +y: Rt.Layout, +ks: H.Spots(), +s: S.Space, +two: Nat, +last: Bool, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, h: All.own(xs, l, y, ks, s, two, last, w), sb: Xt.Subs(xs, ts), +f: O.Frees(ps, ts), +e: {O.Puts(ps, w) == Some{t} : Ms()},
  +z0: {W.Size(v, 0) == W.Size(t, 0) : Mu()}, +z1: {W.Size(t, 1) == W.Size(w, 1) : Mu()}, +u: N.Unread(last, w, v), +a: View(l, y, ks, s, t, v, two)) -> Bo.All(xs, t, v):
  match xs h sb:
    case Nil{} _ _:
      Unit{}
    case Con{T.Touch{False{}, +b, +i}, +rest} Tuple{g, r} Tuple{i0, q}:
      (own(l, y, ks, s, two, last, b, i, w, t, v, g, z1, puts.read(ps, ts, False{}, b, i, w, t, f, e, i0), u, a), meets(rest, ps, ts, l, y, ks, s, two, last, w, t, v, r, q, f, e, z0, z1, u, a))
    case Con{T.Touch{True{}, +b, +i}, +rest} Tuple{Inl{g}, r} Tuple{i0, q}:
      (Inl{own(l, y, ks, s, two, last, b, i, w, t, v, g, z1, puts.read(ps, ts, True{}, b, i, w, t, f, e, i0), u, a)}, meets(rest, ps, ts, l, y, ks, s, two, last, w, t, v, r, q, f, e, z0, z1, u, a))
    case Con{T.Touch{True{}, +b, +i}, +rest} Tuple{Inr{+g}, r} Tuple{_, q}:
      (Inr{Inl{(%Equal.sym(U32, b, 0, g) : {W.Size(v, _) == W.Size(t, _) : Mu()}; z0)}}, meets(rest, ps, ts, l, y, ks, s, two, last, w, t, v, r, q, f, e, z0, z1, u, a))

# What is the same after it
# -------------------------

def Same(+t: Mm.Buffers, +v: Mm.Buffers, +ts: T.Touches(), +t2: Mm.Buffers, +v2: Mm.Buffers) -> Data:
  Sigma<&2, &2, St.Stores(), cs => Bo.Done(t, v, ts, t2, v2, cs)>

def words(k: Nat, +b: U32, +a: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +ts: T.Touches(), +t2: Mm.Buffers, +v2: Mm.Buffers, +d: Same(t, v, ts, t2, v2), h: S.Words.both(k, t, b, a, v, b, a)) -> S.Words.both(k, t2, b, a, v2, b, a):
  match k h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{x, r}:
      (Bo.word(t, v, ts, t2, v2, b, Gr.U(Nat.add(a, p)), d, x), words(p, b, a, t, v, ts, t2, v2, d, r))

def spots(ps: H.Spots(), +t: Mm.Buffers, +v: Mm.Buffers, +ts: T.Touches(), +t2: Mm.Buffers, +v2: Mm.Buffers, +d: Same(t, v, ts, t2, v2), h: Se.Spots.both(ps, t, v)) -> Se.Spots.both(ps, t2, v2):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{x, r}:
      (words(Nat.double(n), 1, Nat.double(a), t, v, ts, t2, v2, d, x), spots(rest, t, v, ts, t2, v2, d, r))

def size.fst(+t: Mm.Buffers, +v: Mm.Buffers, +ts: T.Touches(), +t2: Mm.Buffers, +v2: Mm.Buffers, +b: U32, +d: Same(t, v, ts, t2, v2)) -> {W.Size(t2, b) == W.Size(t, b) : Mu()}:
  K.p2.fst({W.Size(t2, b) == W.Size(t, b) : Mu()}, {W.Size(v2, b) == W.Size(v, b) : Mu()}, Bo.sizes(t, v, ts, t2, v2, b, d))

def size.snd(+t: Mm.Buffers, +v: Mm.Buffers, +ts: T.Touches(), +t2: Mm.Buffers, +v2: Mm.Buffers, +b: U32, +d: Same(t, v, ts, t2, v2)) -> {W.Size(v2, b) == W.Size(v, b) : Mu()}:
  K.p2.snd({W.Size(t2, b) == W.Size(t, b) : Mu()}, {W.Size(v2, b) == W.Size(v, b) : Mu()}, Bo.sizes(t, v, ts, t2, v2, b, d))

def rest(l: Nat, s: S.Space, +t: Mm.Buffers, +v: Mm.Buffers, +ts: T.Touches(), +t2: Mm.Buffers, +v2: Mm.Buffers, +d: Same(t, v, ts, t2, v2), h: Se.Rest.both(l, s, t, v)) -> Se.Rest.both(l, s, t2, v2):
  match l s h:
    case 0n S.Space{_, _, _, +old, _, _} Tuple{a, Tuple{+b, Tuple{+n, Tuple{+x, Tuple{+y, c}}}}}:
      (words(4n, 1, 0n, t, v, ts, t2, v2, d, a), (Bo.buffer(t, v, ts, t2, v2, 2, d, b), (n, (Equal.trans(Mu(), W.Size(t2, 1), W.Size(t, 1), Some{n}, size.fst(t, v, ts, t2, v2, 1, d), x), (Equal.trans(Mu(), W.Size(v2, 1), W.Size(v, 1), Some{n}, size.snd(t, v, ts, t2, v2, 1, d), y),
        words(Nat.sub(U32.to_nat(n), Nat.double(old)), 1, Nat.double(old), t, v, ts, t2, v2, d, c))))))
    case 1n+_ _ _:
      Unit{}

# LEMMA
def view(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +s: S.Space, +two: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +ts: T.Touches(), +t2: Mm.Buffers, +v2: Mm.Buffers, +d: Same(t, v, ts, t2, v2), h: View(l, y, ks, s, t, v, two)) -> View(l, y, ks, s, t2, v2, two):
  ((a, (b, (c, (+e, f)))), g) = h
  ((spots(Con{Se.Bottom(), ks}, t, v, ts, t2, v2, d, a), (spots(S.Space.spans(y, s), t, v, ts, t2, v2, d, b), (rest(l, s, t, v, ts, t2, v2, d, c), (Bo.buffer(t, v, ts, t2, v2, 3, d, e), words(Nat.sub(Links(two), 16n), 0, 16n, t, v, ts, t2, v2, d, f))))), words(4n, 0, Nat.add(Links(two), 96n), t, v, ts, t2, v2, d, g))

# A helper writes no word of the arrays
# -------------------------------------

def apart.own(+p: Nat, +y: Rt.Layout, +ks: H.Spots(), +s: S.Space, +two: Nat, +last: Bool, +w: Mm.Buffers, +b: U32, +i: U32, h: Own(1n+p, y, ks, s, two, last, w, b, i)) -> {U32.is_eq(b, 2) == False{} : Bool}:
  match h:
    case Inl{+e}:
      %Equal.sym(U32, b, 3, e) : {U32.is_eq(_, 2) == False{} : Bool}
      {==}
    case Inr{Inl{Tuple{+e, _}}}:
      %Equal.sym(U32, b, 0, e) : {U32.is_eq(_, 2) == False{} : Bool}
      {==}
    case Inr{Inr{Inl{Tuple{+e, _}}}}:
      %Equal.sym(U32, b, 1, e) : {U32.is_eq(_, 2) == False{} : Bool}
      {==}
    case Inr{Inr{Inr{g}}}:
      Empty.absurd({U32.is_eq(b, 2) == False{} : Bool}, g)

def apart.touch(+p: Nat, +y: Rt.Layout, +ks: H.Spots(), +s: S.Space, +two: Nat, +last: Bool, +w: Mm.Buffers, +b: U32, +i: U32, h: Gc.Alt(Own(1n+p, y, ks, s, two, last, w, b, i), {b == 0 : U32})) -> {U32.is_eq(b, 2) == False{} : Bool}:
  match h:
    case Inl{g}:
      apart.own(p, y, ks, s, two, last, w, b, i, g)
    case Inr{+e}:
      %Equal.sym(U32, b, 0, e) : {U32.is_eq(_, 2) == False{} : Bool}
      {==}

def apart.at(ts: T.Touches(), +p: Nat, +y: Rt.Layout, +ks: H.Spots(), +s: S.Space, +two: Nat, +last: Bool, +w: Mm.Buffers, +b: U32, +i: U32, h: All.own(ts, 1n+p, y, ks, s, two, last, w), g: Ts.In(T.Touch{True{}, b, i}, ts)) -> {U32.is_eq(b, 2) == False{} : Bool}:
  match ts h g:
    case Nil{} _ g:
      Empty.absurd({U32.is_eq(b, 2) == False{} : Bool}, g)
    case Con{+x, +rest} Tuple{a, _} Inl{+e}:
      apart.touch(p, y, ks, s, two, last, w, b, i, (%Equal.sym(T.Touch, T.Touch{True{}, b, i}, x, e) : Touch.own(_, 1n+p, y, ks, s, two, last, w); a))
    case Con{+x, +rest} Tuple{_, r} Inr{g}:
      apart.at(rest, p, y, ks, s, two, last, w, b, i, r, g)

def not.none(cs: St.Stores(), +ts: T.Touches(), +p: Nat, +y: Rt.Layout, +ks: H.Spots(), +s: S.Space, +two: Nat, +last: Bool, +w: Mm.Buffers, +i: U32, +h: All.own(ts, 1n+p, y, ks, s, two, last, w), m: Il.Made(cs, ts)) -> {St.Not(cs, 2, i) == True{} : Bool}:
  match cs m:
    case Nil{} _:
      {==}
    case Con{St.Store{+b, +j, +x}, +rest} Tuple{g, r}:
      %Equal.sym(Bool, U32.is_eq(b, 2), False{}, apart.at(ts, p, y, ks, s, two, last, w, b, j, h, g)) : {Bool.not(Bool.and(_, U32.is_eq(j, i))) && St.Not(rest, 2, i) == True{} : Bool}
      not.none(rest, ts, p, y, ks, s, two, last, w, i, h, r)

def zeros(k: Nat, +cs: St.Stores(), +ts: T.Touches(), +p: Nat, +y: Rt.Layout, +ks: H.Spots(), +s: S.Space, +two: Nat, +last: Bool, +w: Mm.Buffers, +h: All.own(ts, 1n+p, y, ks, s, two, last, w), +t: St.There(cs, w), +m: Il.Made(cs, ts), z: S.Words.zero(k, w, 2)) -> S.Words.zero(k, St.After(cs, w), 2):
  match k z:
    case 0n _:
      Unit{}
    case 1n++q Tuple{x, r}:
      (Equal.trans(Mu(), Me.Read(St.After(cs, w), 2, Gr.U(q)), Me.Read(w, 2, Gr.U(q)), Some{0}, St.kept(cs, w, 2, Gr.U(q), t, not.none(cs, ts, p, y, ks, s, two, last, w, Gr.U(q), h, m)), x), zeros(q, cs, ts, p, y, ks, s, two, last, w, h, t, m, r))

def none(l: Nat, +y: Rt.Layout, +ks: H.Spots(), +s: S.Space, +two: Nat, +last: Bool, +ts: T.Touches(), +w: Mm.Buffers, +w2: Mm.Buffers, h: All.own(ts, l, y, ks, s, two, last, w), d: Il.Wrote(w, ts, w2), z: N.Arrays.none(l, w)) -> N.Arrays.none(l, w2):
  match l h d z:
    case 0n _ _ _:
      Unit{}
    case 1n++p +h Tuple{+cs, Tuple{+e, Tuple{+t, +m}}} z:
      %Equal.sym(Mm.Buffers, w2, St.After(cs, w), e) : S.Words.zero(17n, _, 2)
      zeros(17n, cs, ts, p, y, ks, s, two, last, w, h, t, m, z)

# The turn
# --------

# The code gives the same variables on v. What the lane sees then is the walk after the code, with the same notes. The writes are the same ones, in the same order (Same), so each other word that was the same in t and in v is so after it, too (Bo.word, Bo.buffer)
def After(+c: Sh.Code, +l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +vs: Vs(), +t: Mm.Buffers, +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +w2: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, v2 => Hp.Ex(Mm.Buffers, t2 => Gc.And({Me.Code.run(c, 0, 0, 0, vs, v) == Some{Me.St{ws, v2}} : Mst()}, Gc.And(Sees(l, y, ks, ys, n, s, two, False{}, w2, t2, v2), Same(t, v, Touches(c, vs, w), t2, v2)))))

def joined(+c: Sh.Code, +l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +vs: Vs(), +t: Mm.Buffers, +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +w2: Mm.Buffers, +t2: Mm.Buffers, +et: {Touches(c, vs, t) == Touches(c, vs, w) : T.Touches()}, +no: N.Arrays.none(l, w2), +kp: N.Notes.kept(ys, n, s, w2, t2), +a: View(l, y, ks, s, t, v, two),
  h: Bo.Ends(c, 0, vs, t, v, ws, t2)) -> After(c, l, y, ks, ys, n, s, two, vs, t, v, ws, w, w2):
  (+v2, (+e, +d0)) = h
  +d = {(%et : Same(t, v, _, t2, v2); d0) : Same(t, v, Touches(c, vs, w), t2, v2)}
  (v2, (t2, (e, (((Inl{{==}}, no), (kp, view(l, y, ks, s, two, t, v, Touches(c, vs, w), t2, v2, d, a))), d))))

def noted(+c: Sh.Code, +l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +last: Bool, +vs: Vs(), +t: Mm.Buffers, +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +w2: Mm.Buffers, +ps: O.Ps(), +kp: Kept(ys, n, s, ps), +e: {O.Puts(ps, w) == Some{t} : Ms()}, +run: {Me.Code.run(c, 0, 0, 0, vs, w) == Some{Me.St{ws, w2}} : Mst()}, +z0: {W.Size(v, 0) == W.Size(w, 0) : Mu()},
  +u: N.Unread(last, w, v), +no: N.Arrays.none(l, w2), +a: View(l, y, ks, s, t, v, two), +o: All.own(Touches(c, vs, w), l, y, ks, s, two, last, w), +f: O.Frees(ps, Touches(c, vs, w)),
  h: Lc.Res(~O.Ps(), ~NRel, ps, Touches(c, vs, w), Me.Code.run(c, 0, 0, 0, vs, t), Me.St{ws, w2})) -> After(c, l, y, ks, ys, n, s, two, vs, t, v, ws, w, w2):
  (+t2, (+rt, (_, +e2))) = h
  +ts = {Touches(c, vs, w) : T.Touches()}
  +et = {Ta.code(c, 0, 0, 0, vs, ts, w, t, Me.St{ws, w2}, run, Tl.subs.all(ts), agree(ts, ps, ts, w, t, f, e, Tl.subs.all(ts))) : {Touches(c, vs, t) == Touches(c, vs, w) : T.Touches()}}
  +m0 = {meets(ts, ps, ts, l, y, ks, s, two, last, w, t, v, o, Tl.subs.all(ts), f, e, Equal.trans(Mu(), W.Size(v, 0), W.Size(w, 0), W.Size(t, 0), z0, Equal.sym(Mu(), W.Size(t, 0), W.Size(w, 0), puts.size(ps, 0, w, t, e))), puts.size(ps, 1, w, t, e), u, a) : Bo.All(Touches(c, vs, w), t, v)}
  +m = {(%Equal.sym(T.Touches(), Touches(c, vs, t), Touches(c, vs, w), et) : Bo.All(_, t, v); m0) : Bo.All(Touches(c, vs, t), t, v)}
  joined(c, l, y, ks, ys, n, s, two, vs, t, v, ws, w, w2, t2, et, no, kept.back(ys, n, s, ps, w2, t2, kp, e2), a, Bo.run(c, 0, vs, t, v, ws, t2, rt, m))

def code.of(+c: Sh.Code, +l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +last: Bool, +vs: Vs(), +t: Mm.Buffers, +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +w2: Mm.Buffers, +run: {Me.Code.run(c, 0, 0, 0, vs, w) == Some{Me.St{ws, w2}} : Mst()}, +z0: {W.Size(v, 0) == W.Size(w, 0) : Mu()},
  +u: N.Unread(last, w, v), +no: N.Arrays.none(l, w2), +a: View(l, y, ks, s, t, v, two), +o: All.own(Touches(c, vs, w), l, y, ks, s, two, last, w), +f0: O.Frees(Notes(ys, n, s, 0), Touches(c, vs, w)), h: Hp.Ex(O.Ps(), ps => Gc.And(Kept(ys, n, s, ps), {O.Puts(ps, w) == Some{t} : Ms()}))) -> After(c, l, y, ks, ys, n, s, two, vs, t, v, ws, w, w2):
  (+ps, (+kp, +e)) = h
  +ts = {Touches(c, vs, w) : T.Touches()}
  +f = {frees.of(ys, n, s, ps, ts, kp, f0) : O.Frees(ps, ts)}
  noted(c, l, y, ks, ys, n, s, two, last, vs, t, v, ws, w, w2, ps, kp, e, run, z0, u, no, a, o, f, Lc.code(~O.Ps(), ~NRel, ~nreads, ~nwrites, ps, c, 0, 0, 0, vs, ts, w, t, Me.St{ws, w2}, run, Tl.subs.all(ts), (f, e)))

# LEMMA
def code(+c: Sh.Code, +l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +last: Bool, +vs: Vs(), +t: Mm.Buffers, +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +w2: Mm.Buffers, +run: {Me.Code.run(c, 0, 0, 0, vs, w) == Some{Me.St{ws, w2}} : Mst()}, +z0: {W.Size(v, 0) == W.Size(w, 0) : Mu()},
  h: Sees(l, y, ks, ys, n, s, two, last, w, t, v), o: Touches.own(Touches(c, vs, w), l, y, ks, ys, n, s, two, last, w)) -> After(c, l, y, ks, ys, n, s, two, vs, t, v, ws, w, w2):
  match h o:
    case Tuple{Tuple{+u, +z}, Tuple{+kp, +a}} Tuple{+o, +f}:
      code.of(c, l, y, ks, ys, n, s, two, last, vs, t, v, ws, w, w2, run, z0, u, none(l, y, ks, s, two, last, Touches(c, vs, w), w, w2, o, Il.stores(c, vs, w, Me.St{ws, w2}, run), z), a, o, f, kept.to(ys, n, s, w, t, kp))

# LEMMA: a turn of the machine in the walk is one of the lane
def turn(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +last: Bool, +vs: Vs(), +t: Mm.Buffers, +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +w2: Mm.Buffers, r: N.Turned(two, vs, w, ws, w2), +z0: {W.Size(v, 0) == W.Size(w, 0) : Mu()},
  h: Sees(l, y, ks, ys, n, s, two, last, w, t, v), o: Touches.own(Touches(Ma.Turn(), vs, w), l, y, ks, ys, n, s, two, last, w)) -> After(Ma.Turn(), l, y, ks, ys, n, s, two, vs, t, v, ws, w, w2):
  (_, +run) = r
  code(Ma.Turn(), l, y, ks, ys, n, s, two, last, vs, t, v, ws, w, w2, run, z0, h, o)

# A code has one result: so when the lane did it on v, this is what it gave
def Back(+c: Sh.Code, +l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +vs: Vs(), +t: Mm.Buffers, +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +w2: Mm.Buffers, +x: Me.St) -> Data:
  Gc.And({C.St.vs(x) == ws : Vs()}, Hp.Ex(Mm.Buffers, t2 => Gc.And(Sees(l, y, ks, ys, n, s, two, False{}, w2, t2, C.St.bs(x)), Same(t, v, Touches(c, vs, w), t2, C.St.bs(x)))))

# LEMMA
def back(+c: Sh.Code, +l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +vs: Vs(), +t: Mm.Buffers, +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +w2: Mm.Buffers, +x: Me.St, +r: {Me.Code.run(c, 0, 0, 0, vs, v) == Some{x} : Mst()}, h: After(c, l, y, ks, ys, n, s, two, vs, t, v, ws, w, w2)) -> Back(c, l, y, ks, ys, n, s, two, vs, t, v, ws, w, w2, x):
  (+v2, (+t2, (+e, d))) = h
  %K.some.inj(Me.St, Me.St{ws, v2}, x, Equal.trans(Mst(), Some{Me.St{ws, v2}}, Me.Code.run(c, 0, 0, 0, vs, v), Some{x}, Equal.sym(Mst(), Me.Code.run(c, 0, 0, 0, vs, v), Some{Me.St{ws, v2}}, e), r)) : Back(c, l, y, ks, ys, n, s, two, vs, t, v, ws, w, w2, _)
  ({==}, (t2, d))
