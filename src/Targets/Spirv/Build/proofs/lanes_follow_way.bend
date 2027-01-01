import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/rule.bend as Qr
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/turns.bend as Tu
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_track.bend as Tr
import ./lanes_follow.bend as F
import ./lanes_like.bend as Li

# The way of a lane beside the steps of the model, one act at a time
# ==================================================================
#
# What Follow.law (./lanes_follow.bend) asks for a whole way, from what each act asks: the laws Turn.law .. Tail.law below, one for each kind of act. LEMMA way: with them each way has its rounds.
# The model is at one of two places between two acts: Ready, before a turn, or Stopped, behind the one turn of a dispatch.

def Vs() -> Data:
  List<&2, U32>

def Rs() -> Data:
  List<&2, Sv.Spirv.Round>

def Grants() -> Data:
  List<&2, Maybe<&2, Nat>>

def Nought() -> Word(16n):
  Word.zero(16n)

# the round with one turn; g: the pages that come before a turn that looks, b: whether the next step at a mark is one with the cells
def Rd(+g: Word(16n), +b: Bool) -> Sv.Spirv.Round:
  Sv.Spirv.Round{0n, g, b}

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Good(c: Md.Cfg) -> Data:
  {Tu.is_bad(c) == False{} : Bool}

# what does not change on a way. n: how many words Sim speaks of
def Env(+two: Nat, +most: U32, +n: Nat) -> Data:
  K.P2({U32.to_nat(Gr.U(two)) == two : Nat}, K.P2({Md.Plain(most) == False{} : Bool}, {n == U32.to_nat(1073741824) : Nat}))

# the model before a turn, the only one of its dispatch
def Ready(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: Li.Hs(), +us: Vs(), +m: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  K.P2(Tr.From(two, us, d), K.P2(Li.Sim(Md.Has.host(most), two, n, waits, hs, m, v), K.P2(K.P2(S.Control.is(v, 0, 0), S.Vars.has(us, Ma.Run(), 1)), K.P2(S.Vars.has(us, Ma.Left(), 0), S.Vars.has(us, Ma.Next(), Bool.pick(U32, waits, 0, 1))))))

# behind it: the machine stopped
def Stopped(+two: Nat, +most: U32, +n: Nat, +hs: Li.Hs(), +us: Vs(), +m: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  K.P2(Tr.From(two, us, d), K.P2(Li.Sim(Md.Has.host(most), two, n, False{}, hs, m, v), S.Vars.has(us, Ma.Run(), 0)))

def On(+us: Vs(), +m: Mm.Buffers, +b: Nat, +ts: Rs(), +gs: Grants(), +xs: Md.Bytes(), +qs: Md.Bytes()) -> Md.Cfg:
  Md.Cfg.on{us, m, b, Md.Rest{ts, gs, xs, qs}}

# the step of the model is no other one under the rule q
def Same(+q: Qr.Rule, +c: Md.Cfg, +most: U32) -> Data:
  {Qr.Step(q, c, most) == Mk.Step(c, most) : Md.Cfg}

# What each act asks
# ------------------
#
# The round and the answer that it takes depend on the lane alone. ts, gs, xs: what comes behind them. Each law takes a step that does not go bad

# the model goes to Stopped, and the two sides are as P says
def To.stopped(+two: Nat, +most: U32, +n: Nat, +hs: Li.Hs(), +c: Md.Cfg, +ts: Rs(), +gs: Grants(), +xs: Md.Bytes(), +qs: Md.Bytes(), +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  Sigma<&2, &2, Vs(), us2 => Sigma<&2, &2, Mm.Buffers, m2 => K.P2({Mk.Step(c, most) == On(us2, m2, 0n, ts, gs, xs, qs) : Md.Cfg}, Stopped(two, most, n, hs, us2, m2, d1, u))>>

def To.ready(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: Li.Hs(), +c: Md.Cfg, +ts: Rs(), +gs: Grants(), +xs: Md.Bytes(), +qs: Md.Bytes(), +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  Sigma<&2, &2, Vs(), us2 => Sigma<&2, &2, Mm.Buffers, m2 => K.P2({Mk.Step(c, most) == On(us2, m2, 1n, ts, gs, xs, qs) : Md.Cfg}, Ready(two, most, n, waits, hs, us2, m2, d1, u))>>

# The turn of a lane. Its round has no mark, and it stays at the head: the end of the dispatch takes it
def Turn.law() -> Type:
  @+two: Nat -> @+most: U32 -> @+n: Nat -> @+waits: Bool -> @+d: S.Cpu -> @+v: Mm.Buffers -> @+d1: S.Cpu -> @+u: Mm.Buffers -> @+ks: N.Halfs() -> Env(two, most, n) -> Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, ks) ->
    Sigma<&2, &1, Word(16n), g => @+q: Qr.Rule -> @+hs: Li.Hs() -> @+us: Vs() -> @+m: Mm.Buffers -> @+ts: Rs() -> @+gs: Grants() -> @+xs: Md.Bytes() -> @+x: List<&2, Word(8n)> -> @+qs: Md.Bytes() -> Ready(two, most, n, waits, hs, us, m, d, v) ->
      Good(Qr.Step(q, On(us, m, 1n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}), most)) -> K.P2(Same(q, On(us, m, 1n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}), most),
        K.P2(F.Turn.both(two, most, On(us, m, 1n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}), d, v, d1, u), To.stopped(two, most, n, hs, On(us, m, 1n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}), Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}, d1, u)))>

def Jumps(+v: Mm.Buffers, +d: S.Cpu, +d1: S.Cpu) -> Data:
  Hp.Ex(U32, n => Gc.And({Me.Read(v, 3, U32.add(F.Cpu.pc(d), 3)) == Some{n} : Maybe<&2, U32>}, {F.Cpu.pc(d1) == U32.add(F.Cpu.pc(d), n) : U32}))

# the jump at the front of a block, where the lane has a mark
def Front.law() -> Type:
  @+two: Nat -> @+most: U32 -> @+n: Nat -> @+waits: Bool -> @+d: S.Cpu -> @+v: Mm.Buffers -> @+d1: S.Cpu -> @+u: Mm.Buffers -> Env(two, most, n) -> Tr.Step(Tr.Act.bulk{d1, u}, two, d, v, d1, u, Nil{}) -> {Mk.At(v, F.Cpu.pc(d)) == False{} : Bool} ->
    Jumps(v, d, d1) -> Sigma<&2, &1, Word(16n), g => @+q: Qr.Rule -> @+hs: Li.Hs() -> @+us: Vs() -> @+m: Mm.Buffers -> @+ts: Rs() -> @+gs: Grants() -> @+xs: Md.Bytes() -> @+x: List<&2, Word(8n)> -> @+qs: Md.Bytes() -> Ready(two, most, n, waits, hs, us, m, d, v) ->
      Good(Qr.Step(q, On(us, m, 1n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}), most)) -> K.P2(Same(q, On(us, m, 1n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}), most),
        K.P2(F.Front.both(two, most, On(us, m, 1n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}), d, v, d1, u), To.stopped(two, most, n, hs, On(us, m, 1n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}), Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}, d1, u)))>

# the turn with the cells, at a mark of Rt.scan or Rt.slide. The step takes its round, and no dispatch ends
def Bulk.law() -> Type:
  @+two: Nat -> @+most: U32 -> @+n: Nat -> @+waits: Bool -> @+d: S.Cpu -> @+v: Mm.Buffers -> @+d1: S.Cpu -> @+u: Mm.Buffers -> Env(two, most, n) -> Tr.Step(Tr.Act.bulk{d1, u}, two, d, v, d1, u, Nil{}) -> {Mk.At(v, F.Cpu.pc(d)) == True{} : Bool} ->
    @+q: Qr.Rule -> @+hs: Li.Hs() -> @+us: Vs() -> @+m: Mm.Buffers -> @+ts: Rs() -> @+gs: Grants() -> @+xs: Md.Bytes() -> @+x: List<&2, Word(8n)> -> @+qs: Md.Bytes() -> Ready(two, most, n, waits, hs, us, m, d, v) ->
      Good(Qr.Step(q, On(us, m, 1n, Con{Rd(Nought(), True{}), ts}, gs, xs, Con{x, qs}), most)) -> K.P2(Same(q, On(us, m, 1n, Con{Rd(Nought(), True{}), ts}, gs, xs, Con{x, qs}), most),
        K.P2(F.Bulk.both(two, most, On(us, m, 1n, Con{Rd(Nought(), True{}), ts}, gs, xs, Con{x, qs}), d, v, d1, u), To.ready(two, most, n, False{}, hs, On(us, m, 1n, Con{Rd(Nought(), True{}), ts}, gs, xs, Con{x, qs}), ts, gs, xs, Con{x, qs}, d1, u)))

# the end of a dispatch in which the machine asked nothing, and the start of the next one, with the round at the head
def End.law() -> Type:
  @+two: Nat -> @+most: U32 -> @+n: Nat -> @+d: S.Cpu -> @+v: Mm.Buffers -> Env(two, most, n) -> S.Control.is(v, 0, 0) -> @+q: Qr.Rule -> @+hs: Li.Hs() -> @+us: Vs() -> @+m: Mm.Buffers -> @+ts: Rs() -> @+gs: Grants() -> @+xs: Md.Bytes() -> @+x: List<&2, Word(8n)> -> @+qs: Md.Bytes() -> @+g: Word(16n) -> @+b: Bool -> Stopped(two, most, n, hs, us, m, d, v) ->
      Good(Qr.Step(q, On(us, m, 0n, Con{Rd(g, b), ts}, gs, xs, Con{x, qs}), most)) -> K.P2(Same(q, On(us, m, 0n, Con{Rd(g, b), ts}, gs, xs, Con{x, qs}), most),
        K.P2(F.Over(On(us, m, 0n, Con{Rd(g, b), ts}, gs, xs, Con{x, qs}), 0), To.ready(two, most, n, False{}, hs, On(us, m, 0n, Con{Rd(g, b), ts}, gs, xs, Con{x, qs}), ts, gs, xs, Con{x, qs}, d, v)))

# the program asked for pages, and the host puts w
def Ask.law() -> Type:
  @+two: Nat -> @+most: U32 -> @+n: Nat -> @+d: S.Cpu -> @+v: Mm.Buffers -> @+w: Mm.Buffers -> Env(two, most, n) -> S.Control.is(v, 0, 4) -> N.Break.puts(v, w, two) -> F.Answers(Md.Has.host(most), most, v, w) ->
    Sigma<&2, &1, Maybe<&2, Nat>, y => @+q: Qr.Rule -> @+hs: Li.Hs() -> @+us: Vs() -> @+m: Mm.Buffers -> @+ts: Rs() -> @+gs: Grants() -> @+xs: Md.Bytes() -> @+x: List<&2, Word(8n)> -> @+qs: Md.Bytes() -> @+g: Word(16n) -> @+b: Bool -> Stopped(two, most, n, Con{w, hs}, us, m, d, v) ->
      Good(Qr.Step(q, On(us, m, 0n, Con{Rd(g, b), ts}, Con{y, gs}, xs, Con{x, qs}), most)) -> K.P2(Same(q, On(us, m, 0n, Con{Rd(g, b), ts}, Con{y, gs}, xs, Con{x, qs}), most),
        K.P2(F.Over(On(us, m, 0n, Con{Rd(g, b), ts}, Con{y, gs}, xs, Con{x, qs}), 4), To.ready(two, most, n, True{}, hs, On(us, m, 0n, Con{Rd(g, b), ts}, Con{y, gs}, xs, Con{x, qs}), ts, gs, xs, Con{x, qs}, d, w)))>

# the memory got longer, and nobody asked
def Rest.law() -> Type:
  @+two: Nat -> @+most: U32 -> @+n: Nat -> @+waits: Bool -> @+hs: Li.Hs() -> @+us: Vs() -> @+m: Mm.Buffers -> @+d: S.Cpu -> @+v: Mm.Buffers -> @+w: Mm.Buffers -> Env(two, most, n) -> N.Break.grown(v, w) -> N.Unread(waits, v, w) -> N.Break.puts(v, w, two) ->
    F.Answers(Md.Has.host(most), most, v, w) -> Ready(two, most, n, waits, Con{w, hs}, us, m, d, v) -> Ready(two, most, n, waits, hs, us, m, d, w)

# Behind the way: the model goes on by itself, and the lane does so too. i: how many steps are asked for
def Tail(+two: Nat, +most: U32, +i: Nat, +waits: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  Hp.Ex(F.Sides(), bs => Hp.Ex(Nat, j => Hp.Ex(Bool, b => Hp.Ex(S.Cpu, d3 => Hp.Ex(Mm.Buffers, u => Gc.And(Gc.And({F.Model.steps(bs) == j : Nat}, F.Quiet(bs)), Gc.And(F.Par(bs, two, most, waits, b, c, d, v, Mk.Steps(j, c, most), d3, u),
    Gc.And(F.Hosted(F.Lane.acts(bs), waits, most, two, d, v), Gc.Alt({j == i : Nat}, Gc.And(Gc.Lt(j, i), Gc.Alt({F.Is.end(Mk.Steps(1n+j, c, most)) == True{} : Bool}, F.Over(Mk.Steps(j, c, most), 3))))))))))))

def Tail.law() -> Type:
  @+two: Nat -> @+most: U32 -> @+n: Nat -> @+d: S.Cpu -> @+v: Mm.Buffers -> Env(two, most, n) -> Sigma<&2, &1, Md.Bytes(), xs => @+q: Qr.Rule -> @+i: Nat -> @+us: Vs() -> @+m: Mm.Buffers -> @+x: List<&2, Word(8n)> -> @+qs: Md.Bytes() ->
    (@+waits: Bool -> Ready(two, most, n, waits, Nil{}, us, m, d, v) -> Good(Qr.Steps(q, i, On(us, m, 1n, Nil{}, Nil{}, xs, Con{x, qs}), most)) -> Tail(two, most, i, waits, On(us, m, 1n, Nil{}, Nil{}, xs, Con{x, qs}), d, v)) &
    (@+g: Word(16n) -> @+b: Bool -> Stopped(two, most, n, Nil{}, us, m, d, v) -> Good(Qr.Steps(q, i, On(us, m, 0n, Con{Rd(g, b), Nil{}}, Nil{}, xs, Con{x, qs}), most)) -> Tail(two, most, i, False{}, On(us, m, 0n, Con{Rd(g, b), Nil{}}, Nil{}, xs, Con{x, qs}), d, v))>

# The way of the lane
# -------------------

# Tr.Track and F.Hosted in one
def Walk(as: Tr.Acts(), +two: Nat, +most: U32, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers) -> Data:
  match as:
    case Nil{}:
      K.P2({d2 == d : S.Cpu}, {w == v : Mm.Buffers})
    case Con{Tr.Act.turn{}, +rest}:
      Sigma<&2, &2, S.Cpu, d1 => Sigma<&2, &2, Mm.Buffers, u => Sigma<&2, &2, N.Halfs(), ks => K.P2(Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, ks), Walk(rest, two, most, False{}, d1, u, d2, w))>>>
    case Con{Tr.Act.bulk{+d1, +u}, +rest}:
      K.P2(Tr.Step(Tr.Act.bulk{d1, u}, two, d, v, d1, u, Nil{}), K.P2(F.Stays(v, d, d1), Walk(rest, two, most, False{}, d1, u, d2, w)))
    case Con{Tr.Act.host{+u}, +rest}:
      Sigma<&2, &2, Bool, b => K.P2(K.P2(N.Break.next(waits, v, u, b), F.Answers(Md.Has.host(most), most, v, u)), K.P2(N.Break.puts(v, u, two), Walk(rest, two, most, b, d, u, d2, w)))>

def Track.rest(+rest: Tr.Acts(), +two: Nat, +d2: S.Cpu, +w: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  Hp.Ex(N.Halfs(), ks => Tr.Track(rest, two, d1, u, d2, w, ks))

def host.move(+rest: Tr.Acts(), +most: U32, +two: Nat, +d1: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +d2: S.Cpu, +w: Mm.Buffers, +ks: N.Halfs(), o: Tr.One(d1, u, hs, d2, w, ks), h: F.Hosted(rest, False{}, most, two, d2, w)) -> F.Hosted(rest, False{}, most, two, d1, u):
  (+a, o1) = o
  (+b, _) = o1
  %Equal.sym(S.Cpu, d1, d2, a) : F.Hosted(rest, False{}, most, two, _, u)
  %Equal.sym(Mm.Buffers, u, w, b) : F.Hosted(rest, False{}, most, two, d2, _)
  h

def bulk.at(+rest: Tr.Acts(), +two: Nat, +most: U32, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +d2: S.Cpu, +w: Mm.Buffers, +ks: N.Halfs(), s: Tr.Step(Tr.Act.bulk{e, y}, two, d, v, d1, u, gs), t: Tr.Track(rest, two, d1, u, d2, w, ks)) ->
  K.P2(Tr.Step(Tr.Act.bulk{e, y}, two, d, v, e, y, Nil{}), Tr.Track(rest, two, e, y, d2, w, ks)):
  (s1, +s2) = s
  (+a, s3) = s1
  (+b, _) = s3
  ((({==}, ({==}, {==})), (%a : Hp.Ex(Tr.Vs(), vs => Hp.Ex(Tr.Vs(), ws => Gc.And(Tr.From(two, vs, d), Gc.And(N.Bulk(two, vs, v, ws, y), S.Vars.cpu(ws, _))))); (%b : Hp.Ex(Tr.Vs(), vs => Hp.Ex(Tr.Vs(), ws => Gc.And(Tr.From(two, vs, d), Gc.And(N.Bulk(two, vs, v, ws, _), S.Vars.cpu(ws, d1))))); s2))),
   (%a : Tr.Track(rest, two, _, y, d2, w, ks); (%b : Tr.Track(rest, two, d1, _, d2, w, ks); t)))

def host.at(+rest: Tr.Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +y: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +d2: S.Cpu, +w: Mm.Buffers, +ks: N.Halfs(), s: Tr.Step(Tr.Act.host{y}, two, d, v, d1, u, gs), t: Tr.Track(rest, two, d1, u, d2, w, ks)) ->
  K.P2(N.Break.puts(v, y, two), Tr.Track(rest, two, d, y, d2, w, ks)):
  (s1, +s2) = s
  (+a, s3) = s1
  (+b, _) = s3
  ((%b : N.Break.puts(v, _, two); s2), (%a : Tr.Track(rest, two, _, y, d2, w, ks); (%b : Tr.Track(rest, two, d1, _, d2, w, ks); t)))

def walk.bulk(+rest: Tr.Acts(), +two: Nat, +most: U32, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, +ks: N.Halfs(), +st: F.Stays(v, d, e), k: K.P2(Tr.Step(Tr.Act.bulk{e, y}, two, d, v, e, y, Nil{}), Tr.Track(rest, two, e, y, d2, w, ks)), f: Tr.Track(rest, two, e, y, d2, w, ks) -> Walk(rest, two, most, False{}, e, y, d2, w)) -> Walk(Con{Tr.Act.bulk{e, y}, rest}, two, most, waits, d, v, d2, w):
  (a, b) = k
  (a, (st, f(b)))

def walk.host(+rest: Tr.Acts(), +two: Nat, +most: U32, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +y: Mm.Buffers, +b: Bool, +ks: N.Halfs(), +st: K.P2(N.Break.next(waits, v, y, b), F.Answers(Md.Has.host(most), most, v, y)), k: K.P2(N.Break.puts(v, y, two), Tr.Track(rest, two, d, y, d2, w, ks)), f: Tr.Track(rest, two, d, y, d2, w, ks) -> Walk(rest, two, most, b, d, y, d2, w)) -> Walk(Con{Tr.Act.host{y}, rest}, two, most, waits, d, v, d2, w):
  (a, c) = k
  (b, (st, (a, f(c))))

# LEMMA
def walk.of(as: Tr.Acts(), +two: Nat, +most: U32, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), t: Tr.Track(as, two, d, v, d2, w, hs), h: F.Hosted(as, waits, most, two, d, v)) -> Walk(as, two, most, waits, d, v, d2, w):
  match as t h:
    case Nil{} t0 _:
      (a, t1) = t0
      (b, _) = t1
      (a, b)
    case Con{Tr.Act.turn{}, +rest} t0 h0:
      (+d1, t1) = t0
      (+u, t2) = t1
      (+gs, t3) = t2
      (+ks, t4) = t3
      (+s, t5) = t4
      (_, tr) = t5
      (+e1, h1) = h0
      (+y, h2) = h1
      (+js, h3) = h2
      (+s2, h4) = h3
      (d1, (u, (gs, (s, walk.of(rest, two, most, False{}, d1, u, d2, w, ks, tr, host.move(rest, most, two, d1, u, gs, e1, y, js, Tr.turn.one(two, d, v, d1, u, gs, e1, y, js, s, s2), h4))))))
    case Con{Tr.Act.bulk{+e, +y}, +rest} t0 h0:
      (+d1, t1) = t0
      (+u, t2) = t1
      (+gs, t3) = t2
      (+ks, t4) = t3
      (s, t5) = t4
      (_, tr) = t5
      (st, h1) = h0
      walk.bulk(rest, two, most, waits, d, v, d2, w, e, y, ks, st, bulk.at(rest, two, most, d, v, e, y, d1, u, gs, d2, w, ks, s, tr), r => walk.of(rest, two, most, False{}, e, y, d2, w, ks, r, h1))
    case Con{Tr.Act.host{+y}, +rest} t0 h0:
      (+d1, t1) = t0
      (+u, t2) = t1
      (+gs, t3) = t2
      (+ks, t4) = t3
      (s, t5) = t4
      (_, tr) = t5
      (+b, h1) = h0
      (a, h2) = h1
      walk.host(rest, two, most, waits, d, v, d2, w, y, b, ks, a, host.at(rest, two, d, v, y, d1, u, gs, d2, w, ks, s, tr), r => walk.of(rest, two, most, b, d, y, d2, w, ks, r, h2))
# The rounds of a way
# -------------------

# what the host puts on the way
def Hosts(as: Tr.Acts()) -> Li.Hs():
  match as:
    case Nil{}:
      Nil{}
    case Con{Tr.Act.host{w}, rest}:
      Con{w, Hosts(rest)}
    case Con{_, rest}:
      Hosts(rest)

# behind the k steps, of which the last place is d2 with w
def Rear(+k: Nat, +i: Nat, +a: Md.Cfg, +two: Nat, +most: U32, +waits: Bool, +last: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers) -> Data:
  Hp.Ex(F.Sides(), bs => Hp.Ex(Nat, j => Hp.Ex(Bool, b => Hp.Ex(S.Cpu, d3 => Hp.Ex(Mm.Buffers, u => Gc.And(Gc.And({F.Model.steps(bs) == j : Nat}, F.Quiet(bs)), Gc.And(F.Par(bs, two, most, last, b, Mk.Steps(k, a, most), d2, w, Mk.Steps(Nat.add(k, j), a, most), d3, u),
    Gc.And(F.Hosted(List.append(&2, Tr.Act, as, F.Lane.acts(bs)), waits, most, two, d, v), Gc.Alt({j == i : Nat}, Gc.And(Gc.Lt(j, i), Gc.Alt({F.Is.end(Mk.Steps(1n+Nat.add(k, j), a, most)) == True{} : Bool}, F.Over(Mk.Steps(Nat.add(k, j), a, most), 3))))))))))))

# as F.Goes.on, and an answer may wait at the start
def Goes(+k: Nat, +i: Nat, +a: Md.Cfg, +two: Nat, +most: U32, +waits: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers) -> Data:
  Hp.Ex(F.Sides(), ss => Hp.Ex(Bool, last => Gc.And(Gc.And({F.Lane.acts(ss) == as : Tr.Acts()}, {F.Model.steps(ss) == k : Nat}), Gc.And(F.Par(ss, two, most, waits, last, a, d, v, Mk.Steps(k, a, most), d2, w), Rear(k, i, a, two, most, waits, last, as, d, v, d2, w)))))

def Acts.eq(+xs: Tr.Acts(), +ys: Tr.Acts()) -> Data:
  {xs == ys : Tr.Acts()}

# one step of the model, with the act a of the lane
def push.act(+s: F.Side, +x: Tr.Act, +k: Nat, +i: Nat, +c: Md.Cfg, +two: Nat, +most: U32, +waits: Bool, +wt: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +y: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers,
  la: @+ss: F.Sides() -> Acts.eq(F.Lane.acts(Con{s, ss}), Con{x, F.Lane.acts(ss)}), ls: @+ss: F.Sides() -> {F.Model.steps(Con{s, ss}) == 1n+F.Model.steps(ss) : Nat},
  pa: @+ss: F.Sides() -> @+last: Bool -> @+c2: Md.Cfg -> F.Par(ss, two, most, wt, last, Mk.Step(c, most), d1, y, c2, d2, w) -> F.Par(Con{s, ss}, two, most, waits, last, c, d, v, c2, d2, w),
  ho: @+bs: Tr.Acts() -> F.Hosted(bs, wt, most, two, d1, y) -> F.Hosted(Con{x, bs}, waits, most, two, d, v), h: Goes(k, i, Mk.Step(c, most), two, most, wt, as, d1, y, d2, w)) -> Goes(1n+k, i, c, two, most, waits, Con{x, as}, d, v, d2, w):
  (+ss, h1) = h
  (+last, h2) = h1
  (e, h3) = h2
  (+ea, +es) = e
  (pr, r0) = h3
  (+bs, r1) = r0
  (+j, r2) = r1
  (+b, r3) = r2
  (+d3, r4) = r3
  (+u, r5) = r4
  (q, r6) = r5
  (pb, r7) = r6
  (hb, al) = r7
  (Con{s, ss}, (last, ((Equal.trans(Tr.Acts(), F.Lane.acts(Con{s, ss}), Con{x, F.Lane.acts(ss)}, Con{x, as}, la(ss), Equal.cong(Tr.Acts(), Tr.Acts(), z => Con{x, z}, F.Lane.acts(ss), as, ea)),
    Equal.trans(Nat, F.Model.steps(Con{s, ss}), 1n+F.Model.steps(ss), 1n+k, ls(ss), Equal.cong(Nat, Nat, z => 1n+z, F.Model.steps(ss), k, es))),
    (pa(ss)(last)(Mk.Steps(k, Mk.Step(c, most), most))(pr), (bs, (j, (b, (d3, (u, (q, (pb, (ho(List.append(&2, Tr.Act, as, F.Lane.acts(bs)))(hb), al))))))))))))

# one step of the model: the end of a dispatch
def push.end(+k: Nat, +i: Nat, +c: Md.Cfg, +two: Nat, +most: U32, +waits: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +me: F.Meets(two, most, waits, c, d, v), +ov: F.Over(c, 0), h: Goes(k, i, Mk.Step(c, most), two, most, waits, as, d, v, d2, w)) -> Goes(1n+k, i, c, two, most, waits, as, d, v, d2, w):
  (+ss, h1) = h
  (+last, h2) = h1
  (e, h3) = h2
  (+ea, +es) = e
  (pr, r0) = h3
  (Con{F.Side.end{}, ss}, (last, ((ea, Equal.cong(Nat, Nat, z => 1n+z, F.Model.steps(ss), k, es)), ((me, (ov, pr)), r0))))

# no step of the model: the host puts something although nobody asked
def push.rest(+k: Nat, +i: Nat, +c: Md.Cfg, +two: Nat, +most: U32, +waits: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +y: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +me: F.Meets(two, most, waits, c, d, v), +cl: S.Control.is(v, 0, 0), +bp: N.Break.puts(v, y, two), +nx: N.Break.next(waits, v, y, waits),
  +an: F.Answers(Md.Has.host(most), most, v, y), h: Goes(k, i, c, two, most, waits, as, d, y, d2, w)) -> Goes(k, i, c, two, most, waits, Con{Tr.Act.host{y}, as}, d, v, d2, w):
  (+ss, h1) = h
  (+last, h2) = h1
  (e, h3) = h2
  (+ea, +es) = e
  (pr, r0) = h3
  (+bs, r1) = r0
  (+j, r2) = r1
  (+b, r3) = r2
  (+d3, r4) = r3
  (+u, r5) = r4
  (q, r6) = r5
  (pb, r7) = r6
  (hb, al) = r7
  (Con{F.Side.rest{y}, ss}, (last, ((Equal.cong(Tr.Acts(), Tr.Acts(), z => Con{Tr.Act.host{y}, z}, F.Lane.acts(ss), as, ea), es), ((me, (cl, (bp, pr))), (bs, (j, (b, (d3, (u, (q, (pb, ((waits, ((nx, an), hb)), al))))))))))))

# the steps of a rule that do not go bad
def bad.steps(k: Nat, +q: Qr.Rule, +most: U32) -> {Qr.Steps(q, k, Md.Cfg.bad{}, most) == Md.Cfg.bad{} : Md.Cfg}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      bad.steps(p, q, most)

def good.of(c: Md.Cfg, +k: Nat, +q: Qr.Rule, +most: U32, h: Good(Qr.Steps(q, k, c, most))) -> Good(c):
  match c h:
    case Md.Cfg.bad{} h0:
      K.ft(Good(Md.Cfg.bad{}), (%bad.steps(k, q, most) : Good(_); h0))
    case Md.Cfg.on{_, _, _, _} _:
      {==}
    case Md.Cfg.end{_} _:
      {==}

# the first step, and the others
def good.head(+q: Qr.Rule, +k: Nat, +c: Md.Cfg, +most: U32, h: Good(Qr.Steps(q, 1n+k, c, most))) -> Good(Qr.Step(q, c, most)):
  good.of(Qr.Step(q, c, most), k, q, most, h)

def good.next(+q: Qr.Rule, +k: Nat, +c: Md.Cfg, +c2: Md.Cfg, +most: U32, s: Same(q, c, most), e: {Mk.Step(c, most) == c2 : Md.Cfg}, h: Good(Qr.Steps(q, 1n+k, c, most))) -> Good(Qr.Steps(q, k, c2, most)):
  %e : Good(Qr.Steps(q, k, _, most))
  %s : Good(Qr.Steps(q, k, _, most))
  h

# The model meets the lane at both places
def ready.meets(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: Li.Hs(), +us: Vs(), +m: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, +b: Nat, +r: Md.Rest, h: Ready(two, most, n, waits, hs, us, m, d, v)) -> F.Meets(two, most, waits, Md.Cfg.on{us, m, b, r}, d, v):
  (f, h1) = h
  (s, _) = h1
  (f, Li.alike(two, most, n, waits, hs, m, v, s))

def stopped.meets(+two: Nat, +most: U32, +n: Nat, +hs: Li.Hs(), +us: Vs(), +m: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, +b: Nat, +r: Md.Rest, h: Stopped(two, most, n, hs, us, m, d, v)) -> F.Meets(two, most, False{}, Md.Cfg.on{us, m, b, r}, d, v):
  (f, h1) = h
  (s, _) = h1
  (f, Li.alike(two, most, n, False{}, hs, m, v, s))

# The rounds of the way as from d and v to d2 and w
def Way.ready(+as: Tr.Acts(), +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers) -> Type:
  Sigma<&2, &1, Nat, k => Sigma<&2, &1, Rs(), ts => Sigma<&2, &1, Grants(), gs => Sigma<&2, &1, Md.Bytes(), xs => @+q: Qr.Rule -> @+i: Nat -> @+us: Vs() -> @+m: Mm.Buffers -> Ready(two, most, n, waits, Hosts(as), us, m, d, v) ->
    Good(Qr.Steps(q, Nat.add(k, i), On(us, m, 1n, ts, gs, xs, Con{x, qs}), most)) -> Goes(k, i, On(us, m, 1n, ts, gs, xs, Con{x, qs}), two, most, waits, as, d, v, d2, w)>>>>

def Way.stopped(+as: Tr.Acts(), +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers) -> Type:
  Sigma<&2, &1, Nat, k => Sigma<&2, &1, Rs(), ts => Sigma<&2, &1, Grants(), gs => Sigma<&2, &1, Md.Bytes(), xs => @+q: Qr.Rule -> @+i: Nat -> @+us: Vs() -> @+m: Mm.Buffers -> @+g: Word(16n) -> @+b: Bool -> Stopped(two, most, n, Hosts(as), us, m, d, v) ->
    Good(Qr.Steps(q, Nat.add(k, i), On(us, m, 0n, Con{Rd(g, b), ts}, gs, xs, Con{x, qs}), most)) -> Goes(k, i, On(us, m, 0n, Con{Rd(g, b), ts}, gs, xs, Con{x, qs}), two, most, False{}, as, d, v, d2, w)>>>>

