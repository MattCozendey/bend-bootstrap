# The clauses of the state that say something of one task, when a lane without work begins an epoch
# =================================================================================================
#
# As lanes_renew_lane.bend, for the tasks: what a lane does that has one. l: the lane that writes; r: whether the next dispatch reads the bank 1; bs, cs: the buffers before and after.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_now.bend as N
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_renew.bend as Q
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Machine/proofs/writes.bend as W
import ./lanes_words.bend as Lw
import ./lanes_holds.bend as Ho
import ./lanes_renew_lane.bend as L

# The status that a walk came to
# ------------------------------

def six(n: Nat, +w: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, a: S.Words.both(n, w, 0, 0n, v, 0, 0n), e: S.Words.both(n, u, 0, 0n, v, 0, 0n)) -> S.Words.both(n, w, 0, 0n, u, 0, 0n):
  match n a e:
    case 0n _ _:
      Unit{}
    case 1n++p Tuple{x, more} Tuple{y, rest}:
      (Equal.trans(Maybe<&2, U32>, Me.Read(w, 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), Me.Read(u, 0, Gr.U(p)), x, Equal.sym(Maybe<&2, U32>, Me.Read(u, 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), y)), six(p, w, v, u, more, rest))

def zero(+w: Mm.Buffers, +v: Mm.Buffers, a: S.Words.both(5n, w, 0, 0n, v, 0, 0n), z: S.Control.is(v, 0, 0)) -> S.Control.is(w, 0, 0):
  match a:
    case (_, (_, (_, (_, (x, _))))):
      Equal.trans(Maybe<&2, U32>, Me.Read(w, 0, 0), Me.Read(v, 0, 0), Some{0}, x, z)

def word(+v: Mm.Buffers, +u: Mm.Buffers, e: S.Words.both(5n, u, 0, 0n, v, 0, 0n)) -> {Me.Read(u, 0, 0) == Me.Read(v, 0, 0) : Maybe<&2, U32>}:
  match e:
    case (_, (_, (_, (_, (x, _))))):
      x

def helper(+w: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, s: Q.Status(v, u, 0n), h: N.Status.last(w, v)) -> N.Status.last(w, u):
  match s h:
    case _ Inl{a}:
      Inl{a}
    case Inl{e} Inr{a}:
      Inr{six(5n, w, v, u, a, e)}
    case Inr{Tuple{z, _}} Inr{a}:
      Inl{zero(w, v, a, z)}

def asks(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, k: @+x: U32 -> S.Link.is(v, two, G.At.asks(), x) -> S.Link.is(u, two, G.At.asks(), x), h: Gc.Alt(S.Link.is(v, two, G.At.asks(), 1), S.Link.is(v, two, G.At.asks(), 2))) -> Gc.Alt(S.Link.is(u, two, G.At.asks(), 1), S.Link.is(u, two, G.At.asks(), 2)):
  match h:
    case Inl{a}:
      Inl{k(1)(a)}
    case Inr{a}:
      Inr{k(2)(a)}

# LEMMA. The first words of the slice and At.asks are the same
def status.same(l: Nat, +two: Nat, +w: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +e: S.Words.both(5n, u, 0, 0n, v, 0, 0n), k: @+x: U32 -> S.Link.is(v, two, G.At.asks(), x) -> S.Link.is(u, two, G.At.asks(), x), h: N.Status.now(l, two, w, v)) -> N.Status.now(l, two, w, u):
  match l h:
    case 1n+_ h:
      helper(w, v, u, Inl{e}, h)
    case 0n Inl{Tuple{z, Inl{a}}}:
      Inl{(z, Inl{Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 0), Me.Read(v, 0, 0), Some{0}, word(v, u, e), a)})}
    case 0n Inl{Tuple{z, Inr{Tuple{a, n}}}}:
      Inl{(z, Inr{(Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 0), Me.Read(v, 0, 0), Some{4}, word(v, u, e), a), k(0)(n))})}
    case 0n Inr{Tuple{a, Inl{n}}}:
      Inr{(six(5n, w, v, u, a, e), Inl{n})}
    case 0n Inr{Tuple{a, Inr{n}}}:
      Inr{(six(5n, w, v, u, a, e), Inr{asks(two, v, u, k, n)})}

def Four(m: Maybe<&2, U32>) -> Bool:
  match m:
    case Some{4}:
      True{}
    case _:
      False{}

def not.both(+w: Mm.Buffers, -A: Type, a: S.Control.is(w, 0, 0), b: S.Control.is(w, 0, 4)) -> A:
  K.ft(A, Equal.sym(Bool, False{}, True{}, Equal.cong(Maybe<&2, U32>, Bool, m => Four(m), Some{0}, Some{4}, Equal.trans(Maybe<&2, U32>, Some{0}, Me.Read(w, 0, 0), Some{4}, Equal.sym(Maybe<&2, U32>, Me.Read(w, 0, 0), Some{0}, a), b))))

# What an end leaves of the status of the first lane: the word itself; or the lane asks for pages of its own now, and the program asked for none
def Own(l: Nat, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  match l:
    case 0n:
      Gc.Alt({Me.Read(u, 0, 0) == Me.Read(v, 0, 0) : Maybe<&2, U32>}, Gc.Alt(S.Control.is(v, 0, 4), S.Link.is(v, two, G.At.asks(), 0)))
    case 1n+_:
      Unit

def own.same(l: Nat, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, e: {Me.Read(u, 0, 0) == Me.Read(v, 0, 0) : Maybe<&2, U32>}) -> Own(l, two, v, u):
  match l:
    case 0n:
      Inl{e}
    case 1n+_:
      Unit{}

# the lane had the status 0
def asks.none(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +z: S.Control.is(v, 0, 0), +f: S.Control.is(u, 0, 4), h: Own(0n, two, v, u)) -> S.Link.is(v, two, G.At.asks(), 0):
  match h:
    case Inl{e}:
      not.both(u, S.Link.is(v, two, G.At.asks(), 0), Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 0), Me.Read(v, 0, 0), Some{0}, e, z), f)
    case Inr{Inl{a}}:
      not.both(v, S.Link.is(v, two, G.At.asks(), 0), z, a)
    case Inr{Inr{a}}:
      a

def walk.zero(+two: Nat, +w: Mm.Buffers, +v: Mm.Buffers, +z: S.Control.is(v, 0, 0), h: N.Status.first(two, w, v)) -> S.Control.is(w, 0, 0):
  match h:
    case Inl{Tuple{a, _}}:
      a
    case Inr{Tuple{a, _}}:
      zero(w, v, a, z)

# LEMMA
def status(l: Nat, +two: Nat, +w: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, s: Q.Status(v, u, 0n), o: Own(l, two, v, u), k: @+x: U32 -> S.Link.is(v, two, G.At.asks(), x) -> S.Link.is(u, two, G.At.asks(), x), h: N.Status.now(l, two, w, v)) -> N.Status.now(l, two, w, u):
  match l s o h:
    case 1n+_ s _ h:
      helper(w, v, u, s, h)
    case 0n Inl{a} _ h:
      status.same(0n, two, w, v, u, a, k, h)
    case 0n Inr{Tuple{+z, Inl{b}}} _ h:
      Inl{(walk.zero(two, w, v, z, h), Inl{b})}
    case 0n Inr{Tuple{+z, Inr{+b}}} o h:
      Inl{(walk.zero(two, w, v, z, h), Inr{(b, k(0)(asks.none(two, v, u, z, b, o)))})}

# The words 3 to 5 of the machine, where an answer of the host stands until a turn reads it, and the status
def Reads(+v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And(S.Words.both(3n, v, 0, 3n, u, 0, 3n), {Me.Read(u, 0, 0) == Me.Read(v, 0, 0) : Maybe<&2, U32>})

def three(n: Nat, +w: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, a: S.Words.both(n, w, 0, 3n, v, 0, 3n), e: S.Words.both(n, v, 0, 3n, u, 0, 3n)) -> S.Words.both(n, w, 0, 3n, u, 0, 3n):
  match n a e:
    case 0n _ _:
      Unit{}
    case 1n++p Tuple{x, more} Tuple{y, rest}:
      (Equal.trans(Maybe<&2, U32>, Me.Read(w, 0, Gr.U(Nat.add(3n, p))), Me.Read(v, 0, Gr.U(Nat.add(3n, p))), Me.Read(u, 0, Gr.U(Nat.add(3n, p))), x, y), three(p, w, v, u, more, rest))

# no answer waits behind these turns
def Done(f: N.Far) -> Data:
  match f:
    case N.Far.on{_, _, last}:
      {last == False{} : Bool}
    case N.Far.to{_}:
      Unit
    case N.Far.gathers{_, last}:
      {last == False{} : Bool}

# the number of the first lane says so. For another lane, or without the number, nothing does
def Fresh(i: Maybe<&2, N.Far>, l: Nat) -> Data:
  match i l:
    case Some{f} 0n:
      Done(f)
    case _ _:
      Empty

# What an end leaves of the answer: its words, or there is none. And what it leaves of the status
def Answer(+i: Maybe<&2, N.Far>, +l: Nat, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And(Gc.Alt(Reads(v, u), Fresh(i, l)), Own(l, two, v, u))

def unread(+last: Bool, +w: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, e: Gc.Alt(Reads(v, u), {last == False{} : Bool}), h: N.Unread(last, w, v)) -> N.Unread(last, w, u):
  match e h:
    case _ Inl{a}:
      Inl{a}
    case Inr{d} Inr{_}:
      Inl{d}
    case Inl{Tuple{e, o}} Inr{Tuple{a, c}}:
      Inr{(three(3n, w, v, u, a, e), N.unasked.same(w, v, u, o, c))}

# What the lane does
# ------------------

# under the question for the number of the first lane
def asked(i: Maybe<&2, N.Far>, l: Nat, +f: N.Far, -X: Data, -Y: Data, g: X -> Y, h: N.Asked(i, l, f, X)) -> N.Asked(i, l, f, Y):
  match i l h:
    case None{} _ a:
      g(a)
    case Some{_} 0n Tuple{e, a}:
      (e, g(a))
    case Some{_} 1n+_ a:
      g(a)

# with what the number says of the answer
def asked.done(i: Maybe<&2, N.Far>, l: Nat, +f: N.Far, -R: Data, -X: Data, -Y: Data, an: Gc.Alt(R, Fresh(i, l)), g: Gc.Alt(R, Done(f)) -> X -> Y, h: N.Asked(i, l, f, X)) -> N.Asked(i, l, f, Y):
  match i l an h:
    case None{} _ Inl{r} a:
      g(Inl{r})(a)
    case None{} 0n Inr{r} _:
      Empty.absurd(Y, r)
    case None{} 1n+_ Inr{r} _:
      Empty.absurd(Y, r)
    case Some{_} 0n Inl{r} Tuple{e, a}:
      (e, g(Inl{r})(a))
    case Some{_} 0n Inr{r} Tuple{+e, a}:
      (e, g(Inr{(%e : Done(_); r)})(a))
    case Some{_} 1n+_ Inl{r} a:
      g(Inl{r})(a)
    case Some{_} 1n+_ Inr{r} _:
      Empty.absurd(Y, r)

def Goes(+bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +cs: S.Cells, +s: S.Space, +x: S.Cpu, +z: S.Cpu, +u: Mm.Buffers, +w: Mm.Buffers, +m: List<&2, Nt.Wd>, +ks: List<&2, Gc.Spot>, +j: Nat, +hs: N.Halfs(), +k: Nt.Wd, +last: Bool, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Gc.And(N.Calls.in(u, two), N.Helper.far(l, y, u, ks, s)), N.Call.at(n, ms, top, l, c, k, x, u, Se.Cells.seen(cs, m, ks), s)), Gc.And(N.Since(j, l, N.Prog{bs, n, y, top, two, ms}, x, u, z, w, last, hs), Gc.And(Gc.And(S.Cpu.stands(z, v), Gc.And(Gc.And(N.Status.now(l, two, w, v), N.Unread(last, w, v)), N.Arrays.none(l, w))),
          Hp.Ex(List<&2, S.Noted>, xs => Hp.Ex(N.Halfs(), ys => Hp.Ex(Mm.Buffers, t => Gc.And(N.Noted.fine(xs, c, N.Entries.deep(es, S.Own.depth(own))), Gc.And(N.Halves.start(ys, hs), Gc.And(N.Notes.kept(ys, N.Task.count(own, es, xs), s, w, t),
            Gc.And(Gc.And(Se.Lane.held(l, y, ks, cs, s, m, t, v, two), N.Scan.same(t, v, two)), N.Task.words(own, c, k, es, xs, ys, v, two, Se.Cells.seen(cs, m, ks), s)))))))))))

def Comes(+bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +cs: S.Cells, +s: S.Space, +x: S.Cpu, +u: Mm.Buffers, +j: Nat, +k: Nt.Wd, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(S.Cpu.stands(x, v), Gc.And(N.Loads.same(S.Cells.mem(cs), u, v, two), Gc.And(N.Scan.same(u, v, two), Gc.And(S.Control.is(u, 0, 0), Gc.And(Hp.Ex(U32, m => Gc.And(S.Link.is(v, two, G.At.mode(), m), {Se.Cap.of(m) == 24n : Nat})), N.Silent.back(v, two)))))), Gc.And(Gc.And(N.Calls.in(u, two), N.Loads.way(j, n, ms, top, two, c, k, x, u, cs, s)),
          Gc.And(N.Room.keeps(S.Cells.mem(cs), s, 24n), N.Task.words(None{}, c, k, Nil{}, Nil{}, Nil{}, v, two, cs, s))))

def Gathers(+bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +cs: S.Cells, +s: S.Space, +x0: S.Cpu, +x: S.Cpu, +z: S.Cpu, +u: Mm.Buffers, +w: Mm.Buffers, +m: List<&2, Nt.Wd>, +ks: List<&2, Gc.Spot>, +j: Nat, +k: Nt.Wd, +last: Bool, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(N.Calls.in(u, two), Gc.And(N.Call.at(n, ms, top, 0n, c, k, x0, u, Se.Cells.seen(cs, m, ks), s), N.Gathers.at(n, top, c, x0, x, u))), Gc.And(N.Collects.on(j, two, x, u, z, w, last), Gc.And(Gc.And(S.Cpu.stands(z, v), Gc.And(N.Status.now(0n, two, w, v), N.Unread(last, w, v))),
          Hp.Ex(List<&2, S.Noted>, xs => Gc.And(N.Noted.fine(xs, c, N.Entries.deep(es, 0n)), Gc.And(Gc.And(Se.Lane.held(0n, y, ks, cs, s, m, w, v, two), N.Scan.same(w, v, two)), N.Task.words(None{}, c, k, es, xs, Nil{}, v, two, Se.Cells.seen(cs, m, ks), s)))))))

def goes.in(+bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +cs: S.Cells, +s: S.Space, +x: S.Cpu, +z: S.Cpu, +u: Mm.Buffers, +w: Mm.Buffers, +m: List<&2, Nt.Wd>, +ks: List<&2, Gc.Spot>, +j: Nat, +hs: N.Halfs(), +k: Nt.Wd, +last: Bool, +b: Bool, +r: Bool, +v: Mm.Buffers, +d: Mm.Buffers, +q: Q.Sim(False{}, r, two, v, d), an: Gc.Alt(Reads(v, d), {last == False{} : Bool}), ow: Own(l, two, v, d), h: Goes(bs, n, y, top, two, ms, l, own, c, es, cs, s, x, z, u, w, m, ks, j, hs, k, last, v)) -> Goes(bs, n, y, top, two, ms, l, own, c, es, cs, s, x, z, u, w, m, ks, j, hs, k, last, d):
  match h:
    case (a1, (a2, ((a3, ((a4, a5), a6)), (+xs, (+ys, (+t, (a7, (a8, (a9, ((b1, b2), b3)))))))))):
      (a1, (a2, ((L.stands(z, False{}, r, two, v, d, q, a3), ((status(l, two, w, v, d, Q.status(False{}, r, two, v, d, q), ow, +x => a => Q.link.at(False{}, r, two, v, d, 123n, x, q, {==}, {==}, a), a4), unread(last, w, v, d, an, a5)), a6)), (xs, (ys, (t, (a7, (a8, (a9, ((L.held(l, y, ks, cs, s, m, False{}, r, two, t, v, d, q, b1), L.scan.same(False{}, r, two, t, v, d, q, b2)),
        L.task.words(own, c, k, es, xs, ys, False{}, r, two, v, d, Se.Cells.seen(cs, m, ks), s, q, b3)))))))))))

def mode.not(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +d: Mm.Buffers, +q: Q.Sim(b, r, two, v, d), h: Hp.Ex(U32, m => Gc.And(S.Link.is(v, two, G.At.mode(), m), {Se.Cap.of(m) == 24n : Nat}))) -> Hp.Ex(U32, m => Gc.And(S.Link.is(d, two, G.At.mode(), m), {Se.Cap.of(m) == 24n : Nat})):
  match h:
    case (+m, (a, e)):
      (m, (Q.link(b, r, two, v, d, 49n, m, q, {==}, {==}, a), e))

# nothing is asked and nothing is wished
def silent(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +d: Mm.Buffers, +q: Q.Sim(b, r, two, v, d), +w: Q.Wish(two, v, d), h: N.Silent(v, two)) -> N.Silent(d, two):
  match h:
    case ((+m, (a, e)), (s, k)):
      ((m, (Q.link(b, r, two, v, d, 49n, m, q, {==}, {==}, a), e)), (Q.quiet.short(two, v, d, s, w), Q.link(b, r, two, v, d, 123n, 0, q, {==}, {==}, k)))

def silent.lane(l: Nat, +b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +d: Mm.Buffers, +q: Q.Sim(b, r, two, v, d), w: Q.Wish.lane(l, two, v, d), h: N.Silent.lane(l, v, two)) -> N.Silent.lane(l, d, two):
  match l w h:
    case 0n +w h:
      silent(b, r, two, v, d, q, w, h)
    case 1n+_ _ _:
      Unit{}

def asks.flat(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +d: Mm.Buffers, +q: Q.Sim(b, r, two, v, d), h: N.Asks.flat.no(v, two)) -> N.Asks.flat.no(d, two):
  match h:
    case (+a, (e, n)):
      (a, (Q.link(b, r, two, v, d, 123n, a, q, {==}, {==}, e), n))

def comes.in(+bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +cs: S.Cells, +s: S.Space, +x: S.Cpu, +u: Mm.Buffers, +j: Nat, +k: Nt.Wd, +b: Bool, +r: Bool, +v: Mm.Buffers, +d: Mm.Buffers, +q: Q.Sim(False{}, r, two, v, d), +wi: Q.Wish(two, v, d), h: Comes(bs, n, y, top, two, ms, l, own, c, es, cs, s, x, u, j, k, v)) -> Comes(bs, n, y, top, two, ms, l, own, c, es, cs, s, x, u, j, k, d):
  match h:
    case ((a1, (a2, (a3, (a4, (a5, (a9, aa)))))), (a6, (a7, a8))):
      ((L.stands(x, False{}, r, two, v, d, q, a1), (L.loads.same(S.Cells.mem(cs), False{}, r, two, u, v, d, q, a2), (L.scan.same(False{}, r, two, u, v, d, q, a3), (a4, (mode.not(False{}, r, two, v, d, q, a5), (silent(False{}, r, two, v, d, q, wi, a9), Q.link.at(False{}, r, two, v, d, 104n, 0, q, {==}, {==}, aa))))))), (a6, (a7, L.task.words(None{}, c, k, Nil{}, Nil{}, Nil{}, False{}, r, two, v, d, cs, s, q, a8))))

def gathers.in(+bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +cs: S.Cells, +s: S.Space, +x0: S.Cpu, +x: S.Cpu, +z: S.Cpu, +u: Mm.Buffers, +w: Mm.Buffers, +m: List<&2, Nt.Wd>, +ks: List<&2, Gc.Spot>, +j: Nat, +k: Nt.Wd, +last: Bool, +b: Bool, +r: Bool, +v: Mm.Buffers, +d: Mm.Buffers, +q: Q.Sim(False{}, r, two, v, d), an: Gc.Alt(Reads(v, d), {last == False{} : Bool}), ow: Own(0n, two, v, d), h: Gathers(bs, n, y, top, two, ms, l, own, c, es, cs, s, x0, x, z, u, w, m, ks, j, k, last, v)) -> Gathers(bs, n, y, top, two, ms, l, own, c, es, cs, s, x0, x, z, u, w, m, ks, j, k, last, d):
  match h:
    case (a1, (a2, ((a3, (a4, a5)), (+xs, (a7, ((b1, b2), b3)))))):
      (a1, (a2, ((L.stands(z, False{}, r, two, v, d, q, a3), (status(0n, two, w, v, d, Q.status(False{}, r, two, v, d, q), ow, +x => a => Q.link.at(False{}, r, two, v, d, 123n, x, q, {==}, {==}, a), a4), unread(last, w, v, d, an, a5))), (xs, (a7, ((L.held(0n, y, ks, cs, s, m, False{}, r, two, w, v, d, q, b1), L.scan.same(False{}, r, two, w, v, d, q, b2)),
        L.task.words(None{}, c, k, es, xs, Nil{}, False{}, r, two, v, d, Se.Cells.seen(cs, m, ks), s, q, b3)))))))

def arrays.of(+v: Mm.Buffers, +d: Mm.Buffers, e: Sc.Shared.same(d, v), h: {Me.Read(v, 2, 0) == Some{0} : Maybe<&2, U32>}) -> {Me.Read(d, 2, 0) == Some{0} : Maybe<&2, U32>}:
  match e:
    case (_, (e2, _)):
      Equal.trans(Maybe<&2, U32>, Me.Read(d, 2, 0), Me.Read(v, 2, 0), Some{0}, Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, m => W.Read.at(m, 0), Mm.Buffers.at(d, 2), Mm.Buffers.at(v, 2), e2), h)

def arrays(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +d: Mm.Buffers, +q: Q.Sim(b, r, two, v, d), h: {Me.Read(v, 2, 0) == Some{0} : Maybe<&2, U32>}) -> {Me.Read(d, 2, 0) == Some{0} : Maybe<&2, U32>}:
  arrays.of(v, d, Q.shared(b, r, two, v, d, q), h)

def gathers.mode(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +d: Mm.Buffers, +q: Q.Sim(b, r, two, v, d), h: N.Gathers.mode(v, two)) -> N.Gathers.mode(d, two):
  match h:
    case (a, (e, (+x, (c, n)))):
      (Q.link(b, r, two, v, d, 49n, G.Mode.none(), q, {==}, {==}, a), (arrays(b, r, two, v, d, q, e), (x, (Q.link(b, r, two, v, d, 55n, x, q, {==}, {==}, c), n))))

def goes(g: N.Prog, +i: Maybe<&2, N.Far>, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +cs: S.Cells, +p: S.Space, +b: Bool, +r: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +s: Q.Sim(False{}, r, N.Prog.two(g), v, u), an: Answer(i, l, N.Prog.two(g), v, u), h: N.Lane.goes.far(i, g, l, own, c, es, cs, p, v)) -> N.Lane.goes.far(i, g, l, own, c, es, cs, p, u):
  match g s an h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} +s Tuple{an, +ow} Tuple{+x, Tuple{+z, Tuple{+o, Tuple{+w, Tuple{+m, Tuple{+ns, Tuple{+j, Tuple{+hs, Tuple{+k, Tuple{+last, Tuple{+ag, a}}}}}}}}}}}:
      (x, (z, (o, (w, (m, (ns, (j, (hs, (k, (last, (ag, asked.done(i, l, N.Far.on{ag, j, last}, Reads(v, u), Gc.And(N.Roomed(ag, N.Prog{bs, n, y, top, two, ms}, c, p), Goes(bs, n, y, top, two, ms, l, own, c, es, cs, p, x, z, o, w, m, ns, j, hs, k, last, v)), Gc.And(N.Roomed(ag, N.Prog{bs, n, y, top, two, ms}, c, p), Goes(bs, n, y, top, two, ms, l, own, c, es, cs, p, x, z, o, w, m, ns, j, hs, k, last, u)), an, d => t => N.Roomed.and(N.Roomed(ag, N.Prog{bs, n, y, top, two, ms}, c, p), Goes(bs, n, y, top, two, ms, l, own, c, es, cs, p, x, z, o, w, m, ns, j, hs, k, last, v), Goes(bs, n, y, top, two, ms, l, own, c, es, cs, p, x, z, o, w, m, ns, j, hs, k, last, u), a9 => goes.in(bs, n, y, top, two, ms, l, own, c, es, cs, p, x, z, o, w, m, ns, j, hs, k, last, False{}, r, v, u, s, d, ow, a9), t), a))))))))))))

def comes(g: N.Prog, +i: Maybe<&2, N.Far>, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +cs: S.Cells, +p: S.Space, +b: Bool, +r: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +s: Q.Sim(False{}, r, N.Prog.two(g), v, u), +wi: Q.Wish.lane(l, N.Prog.two(g), v, u), h: N.Lane.comes.far(i, g, l, own, c, es, cs, p, v)) -> N.Lane.comes.far(i, g, l, own, c, es, cs, p, u):
  match g s wi h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} +s +wi Tuple{Tuple{+l0, a0}, Tuple{+x, Tuple{+o, Tuple{+j, Tuple{+k, a}}}}}:
      ((l0, a0), (x, (o, (j, (k, asked(i, l, N.Far.to{j}, Comes(bs, n, y, top, two, ms, l, own, c, es, cs, p, x, o, j, k, v), Comes(bs, n, y, top, two, ms, l, own, c, es, cs, p, x, o, j, k, u), t => comes.in(bs, n, y, top, two, ms, l, own, c, es, cs, p, x, o, j, k, False{}, r, v, u, s, (%l0 : Q.Wish.lane(_, two, v, u); wi), t), a))))))

def gathers(g: N.Prog, +i: Maybe<&2, N.Far>, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +cs: S.Cells, +p: S.Space, +b: Bool, +r: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +s: Q.Sim(False{}, r, N.Prog.two(g), v, u), an: Answer(i, l, N.Prog.two(g), v, u), h: N.Lane.gathers.far(i, g, l, own, c, es, cs, p, v)) -> N.Lane.gathers.far(i, g, l, own, c, es, cs, p, u):
  match g s an h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} +s Tuple{an, +ow} Tuple{Tuple{+a0, a8}, Tuple{d0, Tuple{+x0, Tuple{+x, Tuple{+z, Tuple{+o, Tuple{+w, Tuple{+m, Tuple{+ns, Tuple{+j, Tuple{+k, Tuple{+last, a}}}}}}}}}}}}:
      ((a0, a8), (gathers.mode(False{}, r, two, v, u, s, d0), (x0, (x, (z, (o, (w, (m, (ns, (j, (k, (last, asked.done(i, l, N.Far.gathers{j, last}, Reads(v, u), Gathers(bs, n, y, top, two, ms, l, own, c, es, cs, p, x0, x, z, o, w, m, ns, j, k, last, v), Gathers(bs, n, y, top, two, ms, l, own, c, es, cs, p, x0, x, z, o, w, m, ns, j, k, last, u), an, d => t => gathers.in(bs, n, y, top, two, ms, l, own, c, es, cs, p, x0, x, z, o, w, m, ns, j, k, last, False{}, r, v, u, s, d, (%a0 : Own(_, two, v, u); ow), t), a)))))))))))))

def has.memory(+k: Lr.Nums, +w: Nt.Wd, +v: Mm.Buffers, +u: Mm.Buffers, +i: Nat, +e: L.Memory.same(v, u), h: Ls.Has(k, w, v, 1, i)) -> Ls.Has(k, w, u, 1, i):
  match h:
    case (+lo, (+hi, (z, (a, c)))):
      (lo, (hi, (z, (Q.read(v, u, Ls.At(i), Some{lo}, e, a), Q.read(v, u, U32.add(Ls.At(i), 1), Some{hi}, e, c)))))

def rests(+k: Lr.Nums, ks: S.Cells, +b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +x: S.Space, +m: Q.Sim(b, r, two, v, u), h: N.Room.rests(k, ks, v, x)) -> N.Room.rests(k, ks, u, x):
  match ks h:
    case S.Cells{_, _, _, _} Tuple{a, Tuple{c, Tuple{+p, Tuple{+q, Tuple{d, e}}}}}:
      +i = Q.memory(b, r, two, v, u, m)
      (L.idle(k, b, r, two, v, u, x, m, a), (c, (p, (q, (has.memory(k, Nt.Wd.num{p}, v, u, Nat.sub(S.Space.watch(x, 0n), 1n), i, d), has.memory(k, Nt.Wd.num{q}, v, u, S.Space.watch(x, 958n), i, e))))))

def own.silent(own: Maybe<&2, S.Own>, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +s: Q.Sim(False{}, r, two, v, u), h: N.Own.silent(own, v, two)) -> N.Own.silent(own, u, two):
  match own:
    case None{}:
      Unit{}
    case Some{_}:
      Q.link.at(False{}, r, two, v, u, 104n, 0, s, {==}, {==}, h)

def leaves(+g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +es: L.Entries(), +q: Nc.Beside, +fs: S.Frames(), +id: Nat, +cs: S.Cells, +p: S.Space, +b: Bool, +r: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +s: Q.Sim(False{}, r, N.Prog.two(g), v, u), +wi: Q.Wish.lane(l, N.Prog.two(g), v, u), h: N.Lane.leaves(g, l, own, es, q, fs, id, cs, p, v)) -> N.Lane.leaves(g, l, own, es, q, fs, id, cs, p, u):
  match h:
    case Tuple{+x, Tuple{+o, Tuple{+m, Tuple{+ns, Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, Tuple{Tuple{a5, Tuple{b1, b2}}, Tuple{a6, Tuple{Tuple{a7, Tuple{a8, a9}}, Tuple{c1, Tuple{c2, c3}}}}}}}}}}}}}:
      +two = {N.Prog.two(g) : Nat}
      +k = Gr.U(Nat.add(S.Own.count(own), 1n+L.Len(es)))
      (x, (o, (m, (ns, (L.held(l, N.Prog.layout(g), ns, cs, p, m, False{}, r, two, o, v, u, s, a1), (L.scan.same(False{}, r, two, o, v, u, s, a2), (L.stands(x, False{}, r, two, v, u, s, a3), (a4, ((Q.link.at(False{}, r, two, v, u, 17n, 4, s, {==}, {==}, a5), (silent.lane(l, False{}, r, two, v, u, s, wi, b1), own.silent(own, r, two, v, u, s, b2))), (Q.link.at(False{}, r, two, v, u, 21n, 1, s, {==}, {==}, a6),
        ((Q.link.at(False{}, r, two, v, u, 20n, k, s, {==}, {==}, a7), (Q.link.at(False{}, r, two, v, u, 44n, k, s, {==}, {==}, a8), Q.link.at(False{}, r, two, v, u, 45n, k, s, {==}, {==}, a9))), (L.waits(False{}, r, two, v, u, own, es, id, s, c1), (L.space.regs(N.Prog.nums(g), p, False{}, r, two, v, u, s, c2), rests(N.Prog.nums(g), cs, False{}, r, two, v, u, p, s, c3))))))))))))))

# words of control that stand in the memory: a parked place
def parked.words(n: Nat, +f: U32, +o: Mm.Buffers, +i: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +j: Nat, +e: L.Memory.same(v, u), h: S.Words.both(n, o, f, i, v, 1, j)) -> S.Words.both(n, o, f, i, u, 1, j):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{x, more}:
      (Equal.trans(Maybe<&2, U32>, Me.Read(o, f, Gr.U(Nat.add(i, p))), Me.Read(v, 1, Gr.U(Nat.add(j, p))), Me.Read(u, 1, Gr.U(Nat.add(j, p))), x, Equal.sym(Maybe<&2, U32>, Me.Read(u, 1, Gr.U(Nat.add(j, p))), Me.Read(v, 1, Gr.U(Nat.add(j, p))), Q.read(v, u, Gr.U(Nat.add(j, p)), Me.Read(v, 1, Gr.U(Nat.add(j, p))), e, {==}))),
        parked.words(p, f, o, i, v, u, j, e, more))

def parked.at(g: S.Prog, +a: Nat, x: S.Cpu, +o: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +e: L.Memory.same(v, u), h: S.Parked.at(g, a, x, o, v)) -> S.Parked.at(g, a, x, o, u):
  match g x h:
    case S.Prog{_, _, _, _, +two} S.Cpu{+pc, +fp, +alt, _, +acc} Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, Tuple{a5, Tuple{a6, a7}}}}}}:
      +at = {Nat.add(a, two) : Nat}
      (parked.words(Nat.double(two), 0, o, Nat.add(128n, Nat.double(two)), v, u, Nat.double(a), e, a1), (parked.words(16n, 0, o, Nat.add(Sl.Slice.links(two), 64n), v, u, Nat.double(at), e, a2),
        (L.note(v, u, at, 36, fp, e, a3), (L.note(v, u, at, 37, alt, e, a4), (L.note(v, u, at, 38, acc, e, a5), (L.note(v, u, at, 39, pc, e, a6), a7))))))

def code(+o: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, k: Sc.Shared.same(u, v), h: Gc.And(Sc.Buffer.same(o, v, 2), Sc.Buffer.same(o, v, 3))) -> Gc.And(Sc.Buffer.same(o, u, 2), Sc.Buffer.same(o, u, 3)):
  match k h:
    case Tuple{_, Tuple{e2, e3}} Tuple{a, c}:
      (L.buffer(o, v, u, 2, e2, a), L.buffer(o, v, u, 3, e3, c))

def before(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +a: Nat, +s: Q.Sim(b, r, two, v, u), h: N.Pieces.before(v, two, a)) -> N.Pieces.before(u, two, a):
  match h:
    case (+p, (+k, (+c, (x, (y, (z, t)))))):
      (p, (k, (c, (Q.link(b, r, two, v, u, 54n, p, s, {==}, {==}, x), (Q.link(b, r, two, v, u, 55n, k, s, {==}, {==}, y), (Q.link(b, r, two, v, u, 100n, c, s, {==}, {==}, z), t))))))

def parks(+g: N.Prog, +es: L.Entries(), +q: Nc.Beside, +fs: S.Frames(), +id: Nat, +said: List<&2, Nat>, +cs: S.Cells, +p: S.Space, +b: Bool, +r: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +s: Q.Sim(b, r, N.Prog.two(g), v, u), h: N.Root.parks(g, es, q, fs, id, said, cs, p, v)) -> N.Root.parks(g, es, q, fs, id, said, cs, p, u):
  match h:
    case Tuple{+a, Tuple{+x, Tuple{+o, Tuple{+m, Tuple{+ns, Tuple{+rs, Tuple{a1, Tuple{Tuple{a2, b2}, Tuple{Tuple{a3, Tuple{+f1, f2}}, Tuple{a4, Tuple{Tuple{a5, Tuple{a6, Tuple{a7, Tuple{a8, Tuple{d1, Tuple{d2, d3}}}}}}, Tuple{c1, Tuple{Tuple{c2, c3}, c4}}}}}}}}}}}}}:
      +two = {N.Prog.two(g) : Nat}
      +e = Q.memory(b, r, two, v, u, s)
      +at = {Nat.add(a, two) : Nat}
      +k = Gr.U(1n+L.Len(es))
      (a, (x, (o, (m, (ns, (rs, (Q.link(b, r, two, v, u, 119n, S.Bytes(a), s, {==}, {==}, a1), ((Q.link(b, r, two, v, u, 120n, S.Bytes(id), s, {==}, {==}, a2), asks.flat(b, r, two, v, u, s, b2)), ((a3, (before(b, r, two, v, u, a, s, f1), arrays(b, r, two, v, u, s, f2))), (parked.at(N.Prog.old(g), a, x, o, v, u, e, a4),
        ((L.note(v, u, at, 32, k, e, a5), (L.note(v, u, at, 33, k, e, a6), (L.note(v, u, at, 34, k, e, a7), (L.note(v, u, at, 35, rs, e, a8), (parked.words(16n, 1, o, Nat.double(S.Space.watch(p, 0n)), v, u, Nat.add(Nat.double(at), 16n), e, d1), (Q.read(v, u, U32.add(Ls.At(Nat.sub(S.Space.watch(p, 0n), 1n)), 1), Some{0}, e, d2), Q.read(v, u, U32.add(Ls.At(S.Space.watch(p, 958n)), 1), Some{0}, e, d3))))))), (c1, ((c2, code(o, v, u, Q.shared(b, r, two, v, u, s), c3)), c4)))))))))))))
