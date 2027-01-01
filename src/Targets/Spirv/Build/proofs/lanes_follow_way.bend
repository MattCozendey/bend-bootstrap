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
import ../../Machine/proofs/host/sure.bend as Su
import ../../Machine/proofs/host/turns.bend as Tu
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_track.bend as Tr
import ./lanes_follow.bend as F
import ./lanes_follow_swells.bend as Sw
import ./lanes_like.bend as Li
import ./lanes_follow_paged.bend as Pd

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
def Turn.at(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers) -> Type:
  Sigma<&2, &1, Word(16n), g => @+q: Qr.Rule -> @+hs: Li.Hs() -> @+us: Vs() -> @+m: Mm.Buffers -> @+ts: Rs() -> @+gs: Grants() -> @+xs: Md.Bytes() -> @+x: List<&2, Word(8n)> -> @+qs: Md.Bytes() -> Ready(two, most, n, waits, hs, us, m, d, v) ->
      Good(Qr.Step(q, On(us, m, 1n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}), most)) -> K.P2(Same(q, On(us, m, 1n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}), most),
        K.P2(F.Turn.both(two, most, On(us, m, 1n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}), d, v, d1, u), To.stopped(two, most, n, hs, On(us, m, 1n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}), Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}, d1, u)))>

def Turn.law() -> Type:
  @+two: Nat -> @+most: U32 -> @+n: Nat -> @+waits: Bool -> @+d: S.Cpu -> @+v: Mm.Buffers -> @+d1: S.Cpu -> @+u: Mm.Buffers -> @+ks: N.Halfs() -> Env(two, most, n) -> Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, ks) ->
    Turn.at(two, most, n, waits, d, v, d1, u)

def Jumps(+v: Mm.Buffers, +d: S.Cpu, +d1: S.Cpu) -> Data:
  Hp.Ex(U32, n => Gc.And(Gc.And(Gc.And({Me.Read(v, 3, F.Cpu.pc(d)) == Some{189} : Maybe<&2, U32>}, {Me.Read(v, 3, U32.add(F.Cpu.pc(d), 1)) == Some{3} : Maybe<&2, U32>}), {Me.Read(v, 3, U32.add(F.Cpu.pc(d), 3)) == Some{n} : Maybe<&2, U32>}), {F.Cpu.pc(d1) == U32.add(F.Cpu.pc(d), n) : U32}))

# the jump at the front of a block, where the lane has a mark
def Front.at(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers) -> Type:
  Sigma<&2, &1, Word(16n), g => @+q: Qr.Rule -> @+hs: Li.Hs() -> @+us: Vs() -> @+m: Mm.Buffers -> @+ts: Rs() -> @+gs: Grants() -> @+xs: Md.Bytes() -> @+x: List<&2, Word(8n)> -> @+qs: Md.Bytes() -> Ready(two, most, n, waits, hs, us, m, d, v) ->
      Good(Qr.Step(q, On(us, m, 1n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}), most)) -> K.P2(Same(q, On(us, m, 1n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}), most),
        K.P2(F.Front.both(two, most, On(us, m, 1n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}), d, v, d1, u), To.stopped(two, most, n, hs, On(us, m, 1n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}), Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}, d1, u)))>

def Front.law() -> Type:
  @+two: Nat -> @+most: U32 -> @+n: Nat -> @+waits: Bool -> @+d: S.Cpu -> @+v: Mm.Buffers -> @+d1: S.Cpu -> @+u: Mm.Buffers -> Env(two, most, n) -> Tr.Step(Tr.Act.bulk{d1, u}, two, d, v, d1, u, Nil{}) -> {Mk.At(v, F.Cpu.pc(d)) == False{} : Bool} ->
    Jumps(v, d, d1) -> Front.at(two, most, n, waits, d, v, d1, u)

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
def Ask.at(+two: Nat, +most: U32, +n: Nat, +d: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers) -> Type:
  Sigma<&2, &1, Maybe<&2, Nat>, y => @+q: Qr.Rule -> @+hs: Li.Hs() -> @+us: Vs() -> @+m: Mm.Buffers -> @+ts: Rs() -> @+gs: Grants() -> @+xs: Md.Bytes() -> @+x: List<&2, Word(8n)> -> @+qs: Md.Bytes() -> @+g: Word(16n) -> @+b: Bool -> Stopped(two, most, n, Con{w, hs}, us, m, d, v) ->
      Good(Qr.Step(q, On(us, m, 0n, Con{Rd(g, b), ts}, Con{y, gs}, xs, Con{x, qs}), most)) -> K.P2(Same(q, On(us, m, 0n, Con{Rd(g, b), ts}, Con{y, gs}, xs, Con{x, qs}), most),
        K.P2(F.Over(On(us, m, 0n, Con{Rd(g, b), ts}, Con{y, gs}, xs, Con{x, qs}), 4), K.P2(F.Fed(most, Mk.Step(On(us, m, 0n, Con{Rd(g, b), ts}, Con{y, gs}, xs, Con{x, qs}), most), v, w), To.ready(two, most, n, True{}, hs, On(us, m, 0n, Con{Rd(g, b), ts}, Con{y, gs}, xs, Con{x, qs}), ts, gs, xs, Con{x, qs}, d, w))))>

def Ask.law() -> Type:
  @+two: Nat -> @+most: U32 -> @+n: Nat -> @+d: S.Cpu -> @+v: Mm.Buffers -> @+w: Mm.Buffers -> Env(two, most, n) -> S.Control.is(v, 0, 4) -> N.Break.puts(v, w, two) -> F.Answers(Md.Has.host(most), most, v, w) ->
    Ask.at(two, most, n, d, v, w)

# the memory got longer, and nobody asked
def Rest.law() -> Type:
  @+two: Nat -> @+most: U32 -> @+n: Nat -> @+waits: Bool -> @+hs: Li.Hs() -> @+us: Vs() -> @+m: Mm.Buffers -> @+d: S.Cpu -> @+v: Mm.Buffers -> @+w: Mm.Buffers -> Env(two, most, n) -> N.Break.grown(v, w) -> N.Unread(waits, v, w) -> N.Break.puts(v, w, two) ->
    F.Answers(Md.Has.host(most), most, v, w) -> Ready(two, most, n, waits, Con{w, hs}, us, m, d, v) -> Ready(two, most, n, waits, hs, us, m, d, w)

# Behind the way: the model goes on by itself, and the lane does so too. i: how many steps are asked for
def Tail(+gr: Bool, +two: Nat, +most: U32, +i: Nat, +waits: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  Hp.Ex(F.Sides(), bs => Hp.Ex(Nat, j => Hp.Ex(Bool, b => Hp.Ex(S.Cpu, d3 => Hp.Ex(Mm.Buffers, u => Gc.And(Gc.And({F.Model.steps(bs) == j : Nat}, Gc.And(F.Quiet(bs), F.First(gr, bs, two, d, v))), Gc.And(F.Par(bs, two, most, waits, b, c, d, v, Mk.Steps(j, c, most), d3, u),
    Gc.And(F.Hosted(F.Lane.acts(bs), waits, most, two, d, v), Gc.Alt({j == i : Nat}, Gc.And(Gc.Lt(j, i), Gc.Alt({F.Is.end(Mk.Steps(1n+j, c, most)) == True{} : Bool}, F.Over(Mk.Steps(j, c, most), 3))))))))))))

# the round behind the way, which has the flag gr
def Later(+g: Word(16n), +gr: Bool) -> Rs():
  Con{Rd(g, gr), Nil{}}

def Tail.to(+gr: Bool, +two: Nat, +most: U32, +n: Nat, +d: S.Cpu, +v: Mm.Buffers, +h: Word(16n), +xs: Md.Bytes(), +q: Qr.Rule, +i: Nat, +us: Vs(), +m: Mm.Buffers, +x: List<&2, Word(8n)>, +qs: Md.Bytes()) -> Type:
  (@+waits: Bool -> Ready(two, most, n, waits, Nil{}, us, m, d, v) -> Good(Qr.Steps(q, i, On(us, m, 1n, Later(h, gr), Nil{}, xs, Con{x, qs}), most)) -> Tail(gr, two, most, i, waits, On(us, m, 1n, Later(h, gr), Nil{}, xs, Con{x, qs}), d, v)) &
    (@+g: Word(16n) -> @+b: Bool -> Stopped(two, most, n, Nil{}, us, m, d, v) -> Good(Qr.Steps(q, i, On(us, m, 0n, Con{Rd(g, b), Later(h, gr)}, Nil{}, xs, Con{x, qs}), most)) -> Tail(gr, two, most, i, False{}, On(us, m, 0n, Con{Rd(g, b), Later(h, gr)}, Nil{}, xs, Con{x, qs}), d, v))

def Tail.at(+gr: Bool, +two: Nat, +most: U32, +n: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Type:
  Sigma<&2, &1, Word(16n), h => Sigma<&2, &1, Md.Bytes(), xs => @+q: Qr.Rule -> @+i: Nat -> @+us: Vs() -> @+m: Mm.Buffers -> @+x: List<&2, Word(8n)> -> @+qs: Md.Bytes() -> Tail.to(gr, two, most, n, d, v, h, xs, q, i, us, m, x, qs)>>

def Tail.law() -> Type:
  @+gr: Bool -> @+two: Nat -> @+most: U32 -> @+n: Nat -> @+d: S.Cpu -> @+v: Mm.Buffers -> Env(two, most, n) -> F.Paged(Md.Has.host(most), two, v) -> Tail.at(gr, two, most, n, d, v)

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
      Sigma<&2, &2, Bool, b => K.P2(K.P2(N.Break.next(waits, v, u, b), F.Puts(Md.Has.host(most), most, v, u)), K.P2(N.Break.puts(v, u, two), Walk(rest, two, most, b, d, u, d2, w)))>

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

def walk.host(+rest: Tr.Acts(), +two: Nat, +most: U32, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +y: Mm.Buffers, +b: Bool, +ks: N.Halfs(), +st: K.P2(N.Break.next(waits, v, y, b), F.Puts(Md.Has.host(most), most, v, y)), k: K.P2(N.Break.puts(v, y, two), Tr.Track(rest, two, d, y, d2, w, ks)), f: Tr.Track(rest, two, d, y, d2, w, ks) -> Walk(rest, two, most, b, d, y, d2, w)) -> Walk(Con{Tr.Act.host{y}, rest}, two, most, waits, d, v, d2, w):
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
def Rear(+gr: Bool, +k: Nat, +i: Nat, +a: Md.Cfg, +two: Nat, +most: U32, +waits: Bool, +last: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers) -> Data:
  Hp.Ex(F.Sides(), bs => Hp.Ex(Nat, j => Hp.Ex(Bool, b => Hp.Ex(S.Cpu, d3 => Hp.Ex(Mm.Buffers, u => Gc.And(Gc.And({F.Model.steps(bs) == j : Nat}, Gc.And(F.Quiet(bs), F.First(gr, bs, two, d2, w))), Gc.And(F.Par(bs, two, most, last, b, Mk.Steps(k, a, most), d2, w, Mk.Steps(Nat.add(k, j), a, most), d3, u),
    Gc.And(F.Hosted(List.append(&2, Tr.Act, as, F.Lane.acts(bs)), waits, most, two, d, v), Gc.Alt({j == i : Nat}, Gc.And(Gc.Lt(j, i), Gc.Alt({F.Is.end(Mk.Steps(1n+Nat.add(k, j), a, most)) == True{} : Bool}, F.Over(Mk.Steps(Nat.add(k, j), a, most), 3))))))))))))

# as F.Goes.on, and an answer may wait at the start
def Goes(+gr: Bool, +k: Nat, +i: Nat, +a: Md.Cfg, +two: Nat, +most: U32, +waits: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers) -> Data:
  Hp.Ex(F.Sides(), ss => Hp.Ex(Bool, last => Gc.And(Gc.And({F.Lane.acts(ss) == as : Tr.Acts()}, {F.Model.steps(ss) == k : Nat}), Gc.And(F.Par(ss, two, most, waits, last, a, d, v, Mk.Steps(k, a, most), d2, w), Rear(gr, k, i, a, two, most, waits, last, as, d, v, d2, w)))))

def Acts.eq(+xs: Tr.Acts(), +ys: Tr.Acts()) -> Data:
  {xs == ys : Tr.Acts()}

# one step of the model, with the act a of the lane
def push.act(+gr: Bool, +s: F.Side, +x: Tr.Act, +k: Nat, +i: Nat, +c: Md.Cfg, +two: Nat, +most: U32, +waits: Bool, +wt: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +y: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers,
  la: @+ss: F.Sides() -> Acts.eq(F.Lane.acts(Con{s, ss}), Con{x, F.Lane.acts(ss)}), ls: @+ss: F.Sides() -> {F.Model.steps(Con{s, ss}) == 1n+F.Model.steps(ss) : Nat},
  pa: @+ss: F.Sides() -> @+last: Bool -> @+c2: Md.Cfg -> F.Par(ss, two, most, wt, last, Mk.Step(c, most), d1, y, c2, d2, w) -> F.Par(Con{s, ss}, two, most, waits, last, c, d, v, c2, d2, w),
  ho: @+bs: Tr.Acts() -> F.Hosted(bs, wt, most, two, d1, y) -> F.Hosted(Con{x, bs}, waits, most, two, d, v), h: Goes(gr, k, i, Mk.Step(c, most), two, most, wt, as, d1, y, d2, w)) -> Goes(gr, 1n+k, i, c, two, most, waits, Con{x, as}, d, v, d2, w):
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
def push.end(+gr: Bool, +k: Nat, +i: Nat, +c: Md.Cfg, +two: Nat, +most: U32, +waits: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +me: F.Meets(two, most, waits, c, d, v), +ov: F.Over(c, 0), +wf: {waits == False{} : Bool}, h: Goes(gr, k, i, Mk.Step(c, most), two, most, waits, as, d, v, d2, w)) -> Goes(gr, 1n+k, i, c, two, most, waits, as, d, v, d2, w):
  (+ss, h1) = h
  (+last, h2) = h1
  (e, h3) = h2
  (+ea, +es) = e
  (pr, r0) = h3
  (Con{F.Side.end{}, ss}, (last, ((ea, Equal.cong(Nat, Nat, z => 1n+z, F.Model.steps(ss), k, es)), (Sw.end(ss, two, most, waits, last, c, d, v, Mk.Steps(1n+k, c, most), d2, w, me, ov, wf, pr), r0))))

# no step of the model: the host puts something although nobody asked
def push.rest(+gr: Bool, +k: Nat, +i: Nat, +c: Md.Cfg, +two: Nat, +most: U32, +waits: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +y: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +me: F.Meets(two, most, waits, c, d, v), +cl: S.Control.is(v, 0, 0), +bp: N.Break.puts(v, y, two), +nx: N.Break.next(waits, v, y, waits),
  +an: F.Puts(Md.Has.host(most), most, v, y), h: Goes(gr, k, i, c, two, most, waits, as, d, y, d2, w)) -> Goes(gr, k, i, c, two, most, waits, Con{Tr.Act.host{y}, as}, d, v, d2, w):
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

# the first turn of a dispatch is the one behind an answer
def ready.heeds(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: Li.Hs(), +us: Vs(), +m: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, +b: Nat, +r: Md.Rest, h: Ready(two, most, n, waits, hs, us, m, d, v), nn: {Su.is.none(Md.Rest.reqs(r)) == False{} : Bool}) -> F.Heeds(waits, Md.Cfg.on{us, m, b, r}):
  (_, h1) = h
  (_, h2) = h1
  (c, h3) = h2
  (_, rn) = c
  (_, h4) = h3
  (h4, (rn, nn))

def stopped.meets(+two: Nat, +most: U32, +n: Nat, +hs: Li.Hs(), +us: Vs(), +m: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, +b: Nat, +r: Md.Rest, h: Stopped(two, most, n, hs, us, m, d, v)) -> F.Meets(two, most, False{}, Md.Cfg.on{us, m, b, r}, d, v):
  (f, h1) = h
  (s, _) = h1
  (f, Li.alike(two, most, n, False{}, hs, m, v, s))

# The rounds of the way as from d and v to d2 and w
def Way.ready(+gr: Bool, +as: Tr.Acts(), +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers) -> Type:
  Sigma<&2, &1, Nat, k => Sigma<&2, &1, Rs(), ts => Sigma<&2, &1, Grants(), gs => Sigma<&2, &1, Md.Bytes(), xs => @+q: Qr.Rule -> @+i: Nat -> @+us: Vs() -> @+m: Mm.Buffers -> Ready(two, most, n, waits, Hosts(as), us, m, d, v) ->
    Good(Qr.Steps(q, Nat.add(k, i), On(us, m, 1n, ts, gs, xs, Con{x, qs}), most)) -> Goes(gr, k, i, On(us, m, 1n, ts, gs, xs, Con{x, qs}), two, most, waits, as, d, v, d2, w)>>>>

def Way.stopped(+gr: Bool, +as: Tr.Acts(), +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers) -> Type:
  Sigma<&2, &1, Nat, k => Sigma<&2, &1, Rs(), ts => Sigma<&2, &1, Grants(), gs => Sigma<&2, &1, Md.Bytes(), xs => @+q: Qr.Rule -> @+i: Nat -> @+us: Vs() -> @+m: Mm.Buffers -> @+g: Word(16n) -> @+b: Bool -> Stopped(two, most, n, Hosts(as), us, m, d, v) ->
    Good(Qr.Steps(q, Nat.add(k, i), On(us, m, 0n, Con{Rd(g, b), ts}, gs, xs, Con{x, qs}), most)) -> Goes(gr, k, i, On(us, m, 0n, Con{Rd(g, b), ts}, gs, xs, Con{x, qs}), two, most, False{}, as, d, v, d2, w)>>>>

# One act more
# ------------

# the step of c is known to be c2, and what is said of c2 is said of the step
def step.goes(+gr: Bool, +k: Nat, +i: Nat, +c: Md.Cfg, +c2: Md.Cfg, +two: Nat, +most: U32, +waits: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, e: {Mk.Step(c, most) == c2 : Md.Cfg}, h: Goes(gr, k, i, c2, two, most, waits, as, d, v, d2, w)) -> Goes(gr, k, i, Mk.Step(c, most), two, most, waits, as, d, v, d2, w):
  %Equal.sym(Md.Cfg, Mk.Step(c, most), c2, e) : Goes(gr, k, i, _, two, most, waits, as, d, v, d2, w)
  h

def turn.step(+gr: Bool, +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +as: Tr.Acts(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +k: Nat, +i: Nat, +q: Qr.Rule, +ts: Rs(), +gs: Grants(), +xs: Md.Bytes(), +us: Vs(), +m: Mm.Buffers, +g: Word(16n), +ks: N.Halfs(), +tr: Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, ks), +rdy: Ready(two, most, n, waits, Hosts(as), us, m, d, v), +ok: Good(Qr.Steps(q, 1n+Nat.add(k, i), On(us, m, 1n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}), most)),
  l: K.P2(Same(q, On(us, m, 1n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}), most), K.P2(F.Turn.both(two, most, On(us, m, 1n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}), d, v, d1, u), To.stopped(two, most, n, Hosts(as), On(us, m, 1n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}), Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}, d1, u))),
  f: @+us: Vs() -> @+m: Mm.Buffers -> @+g: Word(16n) -> @+b: Bool -> Stopped(two, most, n, Hosts(as), us, m, d1, u) -> Good(Qr.Steps(q, Nat.add(k, i), On(us, m, 0n, Con{Rd(g, b), ts}, gs, xs, Con{x, qs}), most)) -> Goes(gr, k, i, On(us, m, 0n, Con{Rd(g, b), ts}, gs, xs, Con{x, qs}), two, most, False{}, as, d1, u, d2, w)) -> Goes(gr, 1n+k, i, On(us, m, 1n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}), two, most, waits, Con{Tr.Act.turn{}, as}, d, v, d2, w):
  (+sm, l1) = l
  (+bo, l2) = l1
  (+us2, l3) = l2
  (+m2, l4) = l3
  (+e, +st) = l4
  +me = {ready.meets(two, most, n, waits, Hosts(as), us, m, d, v, 1n, Md.Rest{Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}}, rdy) : F.Meets(two, most, waits, On(us, m, 1n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}), d, v)}
  +hd = {ready.heeds(two, most, n, waits, Hosts(as), us, m, d, v, 1n, Md.Rest{Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}}, rdy, {==}) : F.Heeds(waits, On(us, m, 1n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}))}
  push.act(gr, F.Side.turn{}, Tr.Act.turn{}, k, i, On(us, m, 1n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}), two, most, waits, False{}, as, d, v, d1, u, d2, w, +ss => {==}, +ss => {==}, +ss => +last => +c3 => p => Sw.turn(ss, two, most, waits, last, On(us, m, 1n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}), d, v, d1, u, c3, d2, w, me, bo, hd, p), +bs => h => (d1, (u, (ks, (tr, h)))),
    step.goes(gr, k, i, On(us, m, 1n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}), On(us2, m2, 0n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}), two, most, False{}, as, d1, u, d2, w, e, f(us2)(m2)(g)(False{})(st)(good.next(q, Nat.add(k, i), On(us, m, 1n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}), On(us2, m2, 0n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}), most, sm, e, ok))))

def front.step(+gr: Bool, +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +as: Tr.Acts(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +k: Nat, +i: Nat, +q: Qr.Rule, +ts: Rs(), +gs: Grants(), +xs: Md.Bytes(), +us: Vs(), +m: Mm.Buffers, +g: Word(16n), +sy: F.Stays(v, d, d1), +rdy: Ready(two, most, n, waits, Hosts(as), us, m, d, v), +ok: Good(Qr.Steps(q, 1n+Nat.add(k, i), On(us, m, 1n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}), most)),
  l: K.P2(Same(q, On(us, m, 1n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}), most), K.P2(F.Front.both(two, most, On(us, m, 1n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}), d, v, d1, u), To.stopped(two, most, n, Hosts(as), On(us, m, 1n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}), Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}, d1, u))),
  f: @+us: Vs() -> @+m: Mm.Buffers -> @+g: Word(16n) -> @+b: Bool -> Stopped(two, most, n, Hosts(as), us, m, d1, u) -> Good(Qr.Steps(q, Nat.add(k, i), On(us, m, 0n, Con{Rd(g, b), ts}, gs, xs, Con{x, qs}), most)) -> Goes(gr, k, i, On(us, m, 0n, Con{Rd(g, b), ts}, gs, xs, Con{x, qs}), two, most, False{}, as, d1, u, d2, w)) -> Goes(gr, 1n+k, i, On(us, m, 1n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}), two, most, waits, Con{Tr.Act.bulk{d1, u}, as}, d, v, d2, w):
  (+sm, l1) = l
  (+bo, l2) = l1
  (+us2, l3) = l2
  (+m2, l4) = l3
  (+e, +st) = l4
  +me = {ready.meets(two, most, n, waits, Hosts(as), us, m, d, v, 1n, Md.Rest{Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}}, rdy) : F.Meets(two, most, waits, On(us, m, 1n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}), d, v)}
  push.act(gr, F.Side.front{d1, u}, Tr.Act.bulk{d1, u}, k, i, On(us, m, 1n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}), two, most, waits, False{}, as, d, v, d1, u, d2, w, +ss => {==}, +ss => {==}, +ss => +last => +c3 => p => Sw.front(ss, two, most, waits, last, On(us, m, 1n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}), d, v, d1, u, c3, d2, w, me, bo, p), +bs => h => (sy, h),
    step.goes(gr, k, i, On(us, m, 1n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}), On(us2, m2, 0n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}), two, most, False{}, as, d1, u, d2, w, e, f(us2)(m2)(g)(False{})(st)(good.next(q, Nat.add(k, i), On(us, m, 1n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}), On(us2, m2, 0n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}), most, sm, e, ok))))

def bulk.step(+gr: Bool, +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +as: Tr.Acts(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +k: Nat, +i: Nat, +q: Qr.Rule, +ts: Rs(), +gs: Grants(), +xs: Md.Bytes(), +us: Vs(), +m: Mm.Buffers, +sy: F.Stays(v, d, d1), +rdy: Ready(two, most, n, waits, Hosts(as), us, m, d, v), +ok: Good(Qr.Steps(q, 1n+Nat.add(k, i), On(us, m, 1n, Con{Rd(Nought(), True{}), ts}, gs, xs, Con{x, qs}), most)),
  l: K.P2(Same(q, On(us, m, 1n, Con{Rd(Nought(), True{}), ts}, gs, xs, Con{x, qs}), most), K.P2(F.Bulk.both(two, most, On(us, m, 1n, Con{Rd(Nought(), True{}), ts}, gs, xs, Con{x, qs}), d, v, d1, u), To.ready(two, most, n, False{}, Hosts(as), On(us, m, 1n, Con{Rd(Nought(), True{}), ts}, gs, xs, Con{x, qs}), ts, gs, xs, Con{x, qs}, d1, u))),
  f: @+us: Vs() -> @+m: Mm.Buffers -> Ready(two, most, n, False{}, Hosts(as), us, m, d1, u) -> Good(Qr.Steps(q, Nat.add(k, i), On(us, m, 1n, ts, gs, xs, Con{x, qs}), most)) -> Goes(gr, k, i, On(us, m, 1n, ts, gs, xs, Con{x, qs}), two, most, False{}, as, d1, u, d2, w)) -> Goes(gr, 1n+k, i, On(us, m, 1n, Con{Rd(Nought(), True{}), ts}, gs, xs, Con{x, qs}), two, most, waits, Con{Tr.Act.bulk{d1, u}, as}, d, v, d2, w):
  (+sm, l1) = l
  (+bo, l2) = l1
  (+us2, l3) = l2
  (+m2, l4) = l3
  (+e, +st) = l4
  +me = {ready.meets(two, most, n, waits, Hosts(as), us, m, d, v, 1n, Md.Rest{Con{Rd(Nought(), True{}), ts}, gs, xs, Con{x, qs}}, rdy) : F.Meets(two, most, waits, On(us, m, 1n, Con{Rd(Nought(), True{}), ts}, gs, xs, Con{x, qs}), d, v)}
  push.act(gr, F.Side.bulk{d1, u}, Tr.Act.bulk{d1, u}, k, i, On(us, m, 1n, Con{Rd(Nought(), True{}), ts}, gs, xs, Con{x, qs}), two, most, waits, False{}, as, d, v, d1, u, d2, w, +ss => {==}, +ss => {==}, +ss => +last => +c3 => p => Sw.bulk(ss, two, most, waits, last, On(us, m, 1n, Con{Rd(Nought(), True{}), ts}, gs, xs, Con{x, qs}), d, v, d1, u, c3, d2, w, me, bo, p), +bs => h => (sy, h),
    step.goes(gr, k, i, On(us, m, 1n, Con{Rd(Nought(), True{}), ts}, gs, xs, Con{x, qs}), On(us2, m2, 1n, ts, gs, xs, Con{x, qs}), two, most, False{}, as, d1, u, d2, w, e, f(us2)(m2)(st)(good.next(q, Nat.add(k, i), On(us, m, 1n, Con{Rd(Nought(), True{}), ts}, gs, xs, Con{x, qs}), On(us2, m2, 1n, ts, gs, xs, Con{x, qs}), most, sm, e, ok))))

def end.step(+gr: Bool, +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +k: Nat, +i: Nat, +q: Qr.Rule, +ts: Rs(), +gs: Grants(), +xs: Md.Bytes(), +us: Vs(), +m: Mm.Buffers, +g: Word(16n), +b: Bool, +rdy: Stopped(two, most, n, Hosts(as), us, m, d, v), +ok: Good(Qr.Steps(q, 1n+Nat.add(k, i), On(us, m, 0n, Con{Rd(g, b), ts}, gs, xs, Con{x, qs}), most)),
  l: K.P2(Same(q, On(us, m, 0n, Con{Rd(g, b), ts}, gs, xs, Con{x, qs}), most), K.P2(F.Over(On(us, m, 0n, Con{Rd(g, b), ts}, gs, xs, Con{x, qs}), 0), To.ready(two, most, n, False{}, Hosts(as), On(us, m, 0n, Con{Rd(g, b), ts}, gs, xs, Con{x, qs}), ts, gs, xs, Con{x, qs}, d, v))),
  f: @+us: Vs() -> @+m: Mm.Buffers -> Ready(two, most, n, False{}, Hosts(as), us, m, d, v) -> Good(Qr.Steps(q, Nat.add(k, i), On(us, m, 1n, ts, gs, xs, Con{x, qs}), most)) -> Goes(gr, k, i, On(us, m, 1n, ts, gs, xs, Con{x, qs}), two, most, False{}, as, d, v, d2, w)) -> Goes(gr, 1n+k, i, On(us, m, 0n, Con{Rd(g, b), ts}, gs, xs, Con{x, qs}), two, most, False{}, as, d, v, d2, w):
  (+sm, l1) = l
  (+bo, l2) = l1
  (+us2, l3) = l2
  (+m2, l4) = l3
  (+e, +st) = l4
  +me = {stopped.meets(two, most, n, Hosts(as), us, m, d, v, 0n, Md.Rest{Con{Rd(g, b), ts}, gs, xs, Con{x, qs}}, rdy) : F.Meets(two, most, False{}, On(us, m, 0n, Con{Rd(g, b), ts}, gs, xs, Con{x, qs}), d, v)}
  push.end(gr, k, i, On(us, m, 0n, Con{Rd(g, b), ts}, gs, xs, Con{x, qs}), two, most, False{}, as, d, v, d2, w, me, bo, {==}, step.goes(gr, k, i, On(us, m, 0n, Con{Rd(g, b), ts}, gs, xs, Con{x, qs}), On(us2, m2, 1n, ts, gs, xs, Con{x, qs}), two, most, False{}, as, d, v, d2, w, e, f(us2)(m2)(st)(good.next(q, Nat.add(k, i), On(us, m, 0n, Con{Rd(g, b), ts}, gs, xs, Con{x, qs}), On(us2, m2, 1n, ts, gs, xs, Con{x, qs}), most, sm, e, ok))))

def ask.step(+gr: Bool, +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +u: Mm.Buffers, +k: Nat, +i: Nat, +q: Qr.Rule, +ts: Rs(), +gs: Grants(), +xs: Md.Bytes(), +us: Vs(), +m: Mm.Buffers, +y: Maybe<&2, Nat>, +g: Word(16n), +b: Bool, +rdy: Stopped(two, most, n, Con{u, Hosts(as)}, us, m, d, v), +ok: Good(Qr.Steps(q, 1n+Nat.add(k, i), On(us, m, 0n, Con{Rd(g, b), ts}, Con{y, gs}, xs, Con{x, qs}), most)), +cl: S.Control.is(v, 0, 4), +bp: N.Break.puts(v, u, two),
  +an: F.Puts(Md.Has.host(most), most, v, u), l: K.P2(Same(q, On(us, m, 0n, Con{Rd(g, b), ts}, Con{y, gs}, xs, Con{x, qs}), most), K.P2(F.Over(On(us, m, 0n, Con{Rd(g, b), ts}, Con{y, gs}, xs, Con{x, qs}), 4), K.P2(F.Fed(most, Mk.Step(On(us, m, 0n, Con{Rd(g, b), ts}, Con{y, gs}, xs, Con{x, qs}), most), v, u), To.ready(two, most, n, True{}, Hosts(as), On(us, m, 0n, Con{Rd(g, b), ts}, Con{y, gs}, xs, Con{x, qs}), ts, gs, xs, Con{x, qs}, d, u)))),
  f: @+us: Vs() -> @+m: Mm.Buffers -> Ready(two, most, n, True{}, Hosts(as), us, m, d, u) -> Good(Qr.Steps(q, Nat.add(k, i), On(us, m, 1n, ts, gs, xs, Con{x, qs}), most)) -> Goes(gr, k, i, On(us, m, 1n, ts, gs, xs, Con{x, qs}), two, most, True{}, as, d, u, d2, w)) -> Goes(gr, 1n+k, i, On(us, m, 0n, Con{Rd(g, b), ts}, Con{y, gs}, xs, Con{x, qs}), two, most, False{}, Con{Tr.Act.host{u}, as}, d, v, d2, w):
  (+sm, l1) = l
  (+bo, l1a) = l1
  (+fd, l2) = l1a
  (+us2, l3) = l2
  (+m2, l4) = l3
  (+e, +st) = l4
  +me = {stopped.meets(two, most, n, Con{u, Hosts(as)}, us, m, d, v, 0n, Md.Rest{Con{Rd(g, b), ts}, Con{y, gs}, xs, Con{x, qs}}, rdy) : F.Meets(two, most, False{}, On(us, m, 0n, Con{Rd(g, b), ts}, Con{y, gs}, xs, Con{x, qs}), d, v)}
  push.act(gr, F.Side.ask{u, False{}}, Tr.Act.host{u}, k, i, On(us, m, 0n, Con{Rd(g, b), ts}, Con{y, gs}, xs, Con{x, qs}), two, most, False{}, True{}, as, d, v, d, u, d2, w, +ss => {==}, +ss => {==}, +ss => +last => +c3 => p => Sw.ask(ss, False{}, two, most, False{}, last, On(us, m, 0n, Con{Rd(g, b), ts}, Con{y, gs}, xs, Con{x, qs}), d, v, u, c3, d2, w, me, bo, cl, bp, Unit{}, fd, p), +bs => h => (True{}, ((Inl{(cl, {==})}, an), h)),
    step.goes(gr, k, i, On(us, m, 0n, Con{Rd(g, b), ts}, Con{y, gs}, xs, Con{x, qs}), On(us2, m2, 1n, ts, gs, xs, Con{x, qs}), two, most, True{}, as, d, u, d2, w, e, f(us2)(m2)(st)(good.next(q, Nat.add(k, i), On(us, m, 0n, Con{Rd(g, b), ts}, Con{y, gs}, xs, Con{x, qs}), On(us2, m2, 1n, ts, gs, xs, Con{x, qs}), most, sm, e, ok))))

# The induction
# -------------
#
# The laws are functions, and a function is used once: so there is one of each for each act

def Pack() -> Type:
  Turn.law() & (Front.law() & (Bulk.law() & (End.law() & (Ask.law() & Rest.law()))))

def Laws(as: Tr.Acts()) -> Type:
  match as:
    case Nil{}:
      Tail.law()
    case Con{_, rest}:
      Pack() & Laws(rest)

def ready.turn(+gr: Bool, +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +as: Tr.Acts(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +ks: N.Halfs(), +tr: Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, ks), l: Turn.at(two, most, n, waits, d, v, d1, u), f: Way.stopped(gr, as, two, most, n, x, qs, d1, u, d2, w)) -> Way.ready(gr, Con{Tr.Act.turn{}, as}, two, most, n, x, qs, waits, d, v, d2, w):
  (+g, l1) = l
  (+k, f1) = f
  (+ts, f2) = f1
  (+gs, f3) = f2
  (+xs, h) = f3
  (1n+k, (Con{Rd(g, False{}), ts}, (gs, (xs, +q => +i => +us => +m => +rdy => +ok => turn.step(gr, two, most, n, x, qs, as, waits, d, v, d2, w, d1, u, k, i, q, ts, gs, xs, us, m, g, ks, tr, rdy, ok, l1(q)(Hosts(as))(us)(m)(ts)(gs)(xs)(x)(qs)(rdy)(good.head(q, Nat.add(k, i), On(us, m, 1n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}), most, ok)), h(q)(i))))))

def ready.front(+gr: Bool, +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +as: Tr.Acts(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +sy: F.Stays(v, d, d1), l: Front.at(two, most, n, waits, d, v, d1, u), f: Way.stopped(gr, as, two, most, n, x, qs, d1, u, d2, w)) -> Way.ready(gr, Con{Tr.Act.bulk{d1, u}, as}, two, most, n, x, qs, waits, d, v, d2, w):
  (+g, l1) = l
  (+k, f1) = f
  (+ts, f2) = f1
  (+gs, f3) = f2
  (+xs, h) = f3
  (1n+k, (Con{Rd(g, False{}), ts}, (gs, (xs, +q => +i => +us => +m => +rdy => +ok => front.step(gr, two, most, n, x, qs, as, waits, d, v, d2, w, d1, u, k, i, q, ts, gs, xs, us, m, g, sy, rdy, ok, l1(q)(Hosts(as))(us)(m)(ts)(gs)(xs)(x)(qs)(rdy)(good.head(q, Nat.add(k, i), On(us, m, 1n, Con{Rd(g, False{}), ts}, gs, xs, Con{x, qs}), most, ok)), h(q)(i))))))

def ready.bulk(+gr: Bool, +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +as: Tr.Acts(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +sy: F.Stays(v, d, d1), +e: Env(two, most, n), +tr: Tr.Step(Tr.Act.bulk{d1, u}, two, d, v, d1, u, Nil{}), +a: {Mk.At(v, F.Cpu.pc(d)) == True{} : Bool}, l: Bulk.law(), f: Way.ready(gr, as, two, most, n, x, qs, False{}, d1, u, d2, w)) -> Way.ready(gr, Con{Tr.Act.bulk{d1, u}, as}, two, most, n, x, qs, waits, d, v, d2, w):
  (+k, f1) = f
  (+ts, f2) = f1
  (+gs, f3) = f2
  (+xs, h) = f3
  (1n+k, (Con{Rd(Nought(), True{}), ts}, (gs, (xs, +q => +i => +us => +m => +rdy => +ok => bulk.step(gr, two, most, n, x, qs, as, waits, d, v, d2, w, d1, u, k, i, q, ts, gs, xs, us, m, sy, rdy, ok,
    l(two)(most)(n)(waits)(d)(v)(d1)(u)(e)(tr)(a)(q)(Hosts(as))(us)(m)(ts)(gs)(xs)(x)(qs)(rdy)(good.head(q, Nat.add(k, i), On(us, m, 1n, Con{Rd(Nought(), True{}), ts}, gs, xs, Con{x, qs}), most, ok)), h(q)(i))))))

# a dispatch ends before it
def stopped.end(+gr: Bool, +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +e: Env(two, most, n), +cl: S.Control.is(v, 0, 0), l: End.law(), f: Way.ready(gr, as, two, most, n, x, qs, False{}, d, v, d2, w)) -> Way.stopped(gr, as, two, most, n, x, qs, d, v, d2, w):
  (+k, f1) = f
  (+ts, f2) = f1
  (+gs, f3) = f2
  (+xs, h) = f3
  (1n+k, (ts, (gs, (xs, +q => +i => +us => +m => +g => +b => +rdy => +ok => end.step(gr, two, most, n, x, qs, as, d, v, d2, w, k, i, q, ts, gs, xs, us, m, g, b, rdy, ok,
    l(two)(most)(n)(d)(v)(e)(cl)(q)(Hosts(as))(us)(m)(ts)(gs)(xs)(x)(qs)(g)(b)(rdy)(good.head(q, Nat.add(k, i), On(us, m, 0n, Con{Rd(g, b), ts}, gs, xs, Con{x, qs}), most, ok)), h(q)(i))))))

def stopped.ask(+gr: Bool, +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +u: Mm.Buffers, +cl: S.Control.is(v, 0, 4), +bp: N.Break.puts(v, u, two), +an: F.Puts(Md.Has.host(most), most, v, u), l: Ask.at(two, most, n, d, v, u), f: Way.ready(gr, as, two, most, n, x, qs, True{}, d, u, d2, w)) -> Way.stopped(gr, Con{Tr.Act.host{u}, as}, two, most, n, x, qs, d, v, d2, w):
  (+y, l1) = l
  (+k, f1) = f
  (+ts, f2) = f1
  (+gs, f3) = f2
  (+xs, h) = f3
  (1n+k, (ts, (Con{y, gs}, (xs, +q => +i => +us => +m => +g => +b => +rdy => +ok => ask.step(gr, two, most, n, x, qs, as, d, v, d2, w, u, k, i, q, ts, gs, xs, us, m, y, g, b, rdy, ok, cl, bp, an,
    l1(q)(Hosts(as))(us)(m)(ts)(gs)(xs)(x)(qs)(g)(b)(rdy)(good.head(q, Nat.add(k, i), On(us, m, 0n, Con{Rd(g, b), ts}, Con{y, gs}, xs, Con{x, qs}), most, ok)), h(q)(i))))))

def ready.status(+two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +waits: Bool, +hs: Li.Hs(), +us: Vs(), +m: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, h: Ready(two, most, n, waits, hs, us, m, d, v)) -> S.Control.is(v, 0, 0):
  (_, h1) = h
  (_, h2) = h1
  (h3, _) = h2
  K.p2.fst(S.Control.is(v, 0, 0), S.Vars.has(us, Ma.Run(), 1), h3)

def ready.rest(+gr: Bool, +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +as: Tr.Acts(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +u: Mm.Buffers, +e: Env(two, most, n), +gw: N.Break.grown(v, u), +wf: {waits == False{} : Bool}, +bp: N.Break.puts(v, u, two), +an: F.Puts(Md.Has.host(most), most, v, u), l: Rest.law(), f: Way.ready(gr, as, two, most, n, x, qs, waits, d, u, d2, w)) -> Way.ready(gr, Con{Tr.Act.host{u}, as}, two, most, n, x, qs, waits, d, v, d2, w):
  (+k, f1) = f
  (+ts, f2) = f1
  (+gs, f3) = f2
  (+xs, h) = f3
  (k, (ts, (gs, (xs, +q => +i => +us => +m => +rdy => +ok => push.rest(gr, k, i, On(us, m, 1n, ts, gs, xs, Con{x, qs}), two, most, waits, as, d, v, u, d2, w, ready.meets(two, most, n, waits, Con{u, Hosts(as)}, us, m, d, v, 1n, Md.Rest{ts, gs, xs, Con{x, qs}}, rdy),
    ready.status(two, most, n, x, qs, waits, Con{u, Hosts(as)}, us, m, d, v, d2, w, rdy), bp, Inr{(gw, (wf, wf))}, an, h(q)(i)(us)(m)(l(two)(most)(n)(waits)(Hosts(as))(us)(m)(d)(v)(u)(e)(gw)(Inl{wf})(bp)(F.puts.of(Md.Has.host(most), most, v, u, an))(rdy))(ok))))))

# No act
# ------

def goes.nil(+gr: Bool, +i: Nat, +c: Md.Cfg, +two: Nat, +most: U32, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +a: {d2 == d : S.Cpu}, +b: {w == v : Mm.Buffers}, +me: F.Meets(two, most, waits, c, d, v), t: Tail(gr, two, most, i, waits, c, d, v)) -> Goes(gr, 0n, i, c, two, most, waits, Nil{}, d, v, d2, w):
  %Equal.sym(S.Cpu, d2, d, a) : Goes(gr, 0n, i, c, two, most, waits, Nil{}, d, v, _, w)
  %Equal.sym(Mm.Buffers, w, v, b) : Goes(gr, 0n, i, c, two, most, waits, Nil{}, d, v, d, _)
  (Nil{}, (waits, (({==}, {==}), ((me, ({==}, ({==}, ({==}, {==})))), t))))

def tail.ready(+gr: Bool, +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +d: S.Cpu, +v: Mm.Buffers, +h: Word(16n), +xs: Md.Bytes(), +q: Qr.Rule, +i: Nat, +us: Vs(), +m: Mm.Buffers, p: Tail.to(gr, two, most, n, d, v, h, xs, q, i, us, m, x, qs)) -> (@+waits: Bool -> Ready(two, most, n, waits, Nil{}, us, m, d, v) -> Good(Qr.Steps(q, i, On(us, m, 1n, Later(h, gr), Nil{}, xs, Con{x, qs}), most)) -> Tail(gr, two, most, i, waits, On(us, m, 1n, Later(h, gr), Nil{}, xs, Con{x, qs}), d, v)):
  (a, _) = p
  a

def tail.stopped(+gr: Bool, +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +d: S.Cpu, +v: Mm.Buffers, +h: Word(16n), +xs: Md.Bytes(), +q: Qr.Rule, +i: Nat, +us: Vs(), +m: Mm.Buffers, p: Tail.to(gr, two, most, n, d, v, h, xs, q, i, us, m, x, qs)) -> (@+g: Word(16n) -> @+b: Bool -> Stopped(two, most, n, Nil{}, us, m, d, v) -> Good(Qr.Steps(q, i, On(us, m, 0n, Con{Rd(g, b), Later(h, gr)}, Nil{}, xs, Con{x, qs}), most)) -> Tail(gr, two, most, i, False{}, On(us, m, 0n, Con{Rd(g, b), Later(h, gr)}, Nil{}, xs, Con{x, qs}), d, v)):
  (_, b) = p
  b

def ready.nil(+gr: Bool, +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +a: {d2 == d : S.Cpu}, +b: {w == v : Mm.Buffers}, l: Tail.at(gr, two, most, n, d, v)) -> Way.ready(gr, Nil{}, two, most, n, x, qs, waits, d, v, d2, w):
  (+h, l0) = l
  (+xs, l1) = l0
  (0n, (Later(h, gr), (Nil{}, (xs, +q => +i => +us => +m => +rdy => +ok => goes.nil(gr, i, On(us, m, 1n, Later(h, gr), Nil{}, xs, Con{x, qs}), two, most, waits, d, v, d2, w, a, b, ready.meets(two, most, n, waits, Nil{}, us, m, d, v, 1n, Md.Rest{Later(h, gr), Nil{}, xs, Con{x, qs}}, rdy),
    tail.ready(gr, two, most, n, x, qs, d, v, h, xs, q, i, us, m, l1(q)(i)(us)(m)(x)(qs))(waits)(rdy)(ok))))))

def stopped.nil(+gr: Bool, +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +a: {d2 == d : S.Cpu}, +b0: {w == v : Mm.Buffers}, l: Tail.at(gr, two, most, n, d, v)) -> Way.stopped(gr, Nil{}, two, most, n, x, qs, d, v, d2, w):
  (+h, l0) = l
  (+xs, l1) = l0
  (0n, (Later(h, gr), (Nil{}, (xs, +q => +i => +us => +m => +g => +b => +rdy => +ok => goes.nil(gr, i, On(us, m, 0n, Con{Rd(g, b), Later(h, gr)}, Nil{}, xs, Con{x, qs}), two, most, False{}, d, v, d2, w, a, b0, stopped.meets(two, most, n, Nil{}, us, m, d, v, 0n, Md.Rest{Con{Rd(g, b), Later(h, gr)}, Nil{}, xs, Con{x, qs}}, rdy),
    tail.stopped(gr, two, most, n, x, qs, d, v, h, xs, q, i, us, m, l1(q)(i)(us)(m)(x)(qs))(g)(b)(rdy)(ok))))))

# before a turn nobody asks
def zero.four(-G: Type, a: {Some{0} == Some{4} : Maybe<&2, U32>}) -> G:
  K.ft(G, Equal.cong(Maybe<&2, U32>, Bool, y => U32.is_eq(Maybe.default(&2, U32, y, 0), 0), Some{0}, Some{4}, a))

def no.ask(-G: Type, +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +waits: Bool, +hs: Li.Hs(), +us: Vs(), +m: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +cl: S.Control.is(v, 0, 4), h: Ready(two, most, n, waits, hs, us, m, d, v)) -> G:
  zero.four(G, Equal.trans(Maybe<&2, U32>, Some{0}, Me.Read(v, 0, 0), Some{4}, Equal.sym(Maybe<&2, U32>, Me.Read(v, 0, 0), Some{0}, ready.status(two, most, n, x, qs, waits, hs, us, m, d, v, d2, w, h)), cl))

def ready.no(+gr: Bool, +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +as: Tr.Acts(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +cl: S.Control.is(v, 0, 4)) -> Way.ready(gr, as, two, most, n, x, qs, waits, d, v, d2, w):
  (0n, (Nil{}, (Nil{}, (Nil{}, +q => +i => +us => +m => rdy => _ => no.ask(Goes(gr, 0n, i, On(us, m, 1n, Nil{}, Nil{}, Nil{}, Con{x, qs}), two, most, waits, as, d, v, d2, w), two, most, n, x, qs, waits, Hosts(as), us, m, d, v, d2, w, cl, rdy)))))

# One act, and what it asks
# -------------------------

# what is shown: from Ready, or from Stopped
def Way(+gr: Bool, st: Bool, +as: Tr.Acts(), +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers) -> Type:
  match st:
    case False{}:
      Way.ready(gr, as, two, most, n, x, qs, waits, d, v, d2, w)
    case True{}:
      Way.stopped(gr, as, two, most, n, x, qs, d, v, d2, w)

def Wt(st: Bool, +waits: Bool) -> Bool:
  Bool.pick(Bool, st, False{}, waits)

# a way from Ready, before which a dispatch may end
def way.both(+gr: Bool, st: Bool, +as: Tr.Acts(), +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +e: Env(two, most, n), +cl: S.Control.is(v, 0, 0), l: End.law(), f: Way.ready(gr, as, two, most, n, x, qs, Wt(st, waits), d, v, d2, w)) -> Way(gr, st, as, two, most, n, x, qs, waits, d, v, d2, w):
  match st:
    case False{}:
      f
    case True{}:
      stopped.end(gr, two, most, n, x, qs, as, d, v, d2, w, e, cl, l, f)

def turn.status(+two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +ks: N.Halfs(), h: Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, ks)) -> S.Control.is(v, 0, 0):
  (_, h1) = h
  (_, h2) = h1
  (_, h3) = h2
  (h4, _) = h3
  (h5, _) = h4
  (h6, _) = h5
  h6

def bulk.status(+two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, h: Tr.Step(Tr.Act.bulk{d1, u}, two, d, v, e, y, Nil{})) -> S.Control.is(v, 0, 0):
  (_, h0) = h
  (_, h1) = h0
  (_, h2) = h1
  (_, h3) = h2
  (h4, _) = h3
  (_, h5) = h4
  (_, h6) = h5
  (h7, _) = h6
  (h8, _) = h7
  h8

def way.nil(+gr: Bool, st: Bool, +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +a: {d2 == d : S.Cpu}, +b: {w == v : Mm.Buffers}, l: Tail.at(gr, two, most, n, d, v)) -> Way(gr, st, Nil{}, two, most, n, x, qs, waits, d, v, d2, w):
  match st:
    case False{}:
      ready.nil(gr, two, most, n, x, qs, waits, d, v, d2, w, a, b, l)
    case True{}:
      stopped.nil(gr, two, most, n, x, qs, d, v, d2, w, a, b, l)

# at a mark of Rt.scan or Rt.slide, or at another one
def way.bulk(+gr: Bool, b: Bool, +st: Bool, +as: Tr.Acts(), +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +e: Env(two, most, n), +tr: Tr.Step(Tr.Act.bulk{d1, u}, two, d, v, d1, u, Nil{}), +sy: F.Stays(v, d, d1), +a: {Mk.At(v, F.Cpu.pc(d)) == b : Bool},
  +j: Gc.Alt({b == True{} : Bool}, Jumps(v, d, d1)), fl: Front.law(), bl: Bulk.law(), f: Way(gr, Bool.not(b), as, two, most, n, x, qs, False{}, d1, u, d2, w)) -> Way.ready(gr, Con{Tr.Act.bulk{d1, u}, as}, two, most, n, x, qs, Wt(st, waits), d, v, d2, w):
  match b j:
    case True{} _:
      ready.bulk(gr, two, most, n, x, qs, as, Wt(st, waits), d, v, d2, w, d1, u, sy, e, tr, a, bl, f)
    case False{} Inl{k}:
      K.ft(Way.ready(gr, Con{Tr.Act.bulk{d1, u}, as}, two, most, n, x, qs, Wt(st, waits), d, v, d2, w), Equal.sym(Bool, False{}, True{}, k))
    case False{} Inr{+k}:
      ready.front(gr, two, most, n, x, qs, as, Wt(st, waits), d, v, d2, w, d1, u, sy, fl(two)(most)(n)(Wt(st, waits))(d)(v)(d1)(u)(e)(tr)(a)(k), f)

def way.turn(+gr: Bool, +st: Bool, +as: Tr.Acts(), +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +ks: N.Halfs(), +e: Env(two, most, n), +tr: Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, ks), p: Pack(), f: Way.stopped(gr, as, two, most, n, x, qs, d1, u, d2, w)) -> Way(gr, st, Con{Tr.Act.turn{}, as}, two, most, n, x, qs, waits, d, v, d2, w):
  (tl, p1) = p
  (_, p2) = p1
  (_, p3) = p2
  (en, _) = p3
  way.both(gr, st, Con{Tr.Act.turn{}, as}, two, most, n, x, qs, waits, d, v, d2, w, e, turn.status(two, d, v, d1, u, ks, tr), en, ready.turn(gr, two, most, n, x, qs, as, Wt(st, waits), d, v, d2, w, d1, u, ks, tr, tl(two)(most)(n)(Wt(st, waits))(d)(v)(d1)(u)(ks)(e)(tr), f))

def way.mark(+gr: Bool, +st: Bool, +as: Tr.Acts(), +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +e: Env(two, most, n), +tr: Tr.Step(Tr.Act.bulk{d1, u}, two, d, v, d1, u, Nil{}), +sy: F.Stays(v, d, d1), p: Pack(), f: Way(gr, Bool.not(Mk.At(v, F.Cpu.pc(d))), as, two, most, n, x, qs, False{}, d1, u, d2, w)) ->
  Way(gr, st, Con{Tr.Act.bulk{d1, u}, as}, two, most, n, x, qs, waits, d, v, d2, w):
  (_, p1) = p
  (fl, p2) = p1
  (bl, p3) = p2
  (en, _) = p3
  way.both(gr, st, Con{Tr.Act.bulk{d1, u}, as}, two, most, n, x, qs, waits, d, v, d2, w, e, bulk.status(two, d, v, d1, u, d1, u, tr), en, way.bulk(gr, Mk.At(v, F.Cpu.pc(d)), st, as, two, most, n, x, qs, waits, d, v, d2, w, d1, u, e, tr, sy, {==}, sy, fl, bl, f))

def grown.status(+v: Mm.Buffers, +u: Mm.Buffers, h: N.Break.grown(v, u)) -> S.Control.is(v, 0, 0):
  (a, _) = h
  a

def way.ask(+gr: Bool, st: Bool, +as: Tr.Acts(), +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +u: Mm.Buffers, +e: Env(two, most, n), +cl: S.Control.is(v, 0, 4), +bp: N.Break.puts(v, u, two), +an: F.Puts(Md.Has.host(most), most, v, u), l: Ask.law(), f: Way.ready(gr, as, two, most, n, x, qs, True{}, d, u, d2, w)) -> Way(gr, st, Con{Tr.Act.host{u}, as}, two, most, n, x, qs, waits, d, v, d2, w):
  match st:
    case False{}:
      ready.no(gr, two, most, n, x, qs, Con{Tr.Act.host{u}, as}, waits, d, v, d2, w, cl)
    case True{}:
      stopped.ask(gr, two, most, n, x, qs, as, d, v, d2, w, u, cl, bp, an, l(two)(most)(n)(d)(v)(u)(e)(cl)(bp)(F.puts.of(Md.Has.host(most), most, v, u, an)), f)

def way.host(+gr: Bool, +st: Bool, +as: Tr.Acts(), +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +u: Mm.Buffers, +b: Bool, +e: Env(two, most, n), +bp: N.Break.puts(v, u, two), +an: F.Puts(Md.Has.host(most), most, v, u), nx: N.Break.next(Wt(st, waits), v, u, b), en: End.law(), ak: Ask.law(), rs: Rest.law(), f: Way.ready(gr, as, two, most, n, x, qs, b, d, u, d2, w)) ->
  Way(gr, st, Con{Tr.Act.host{u}, as}, two, most, n, x, qs, waits, d, v, d2, w):
  match nx:
    case Inl{Tuple{+cl, +q}}:
      way.ask(gr, st, as, two, most, n, x, qs, waits, d, v, d2, w, u, e, cl, bp, an, ak, (%q : Way.ready(gr, as, two, most, n, x, qs, _, d, u, d2, w); f))
    case Inr{Tuple{+gw, Tuple{+q0, +q1}}}:
      way.both(gr, st, Con{Tr.Act.host{u}, as}, two, most, n, x, qs, waits, d, v, d2, w, e, grown.status(v, u, gw), en, ready.rest(gr, two, most, n, x, qs, as, Wt(st, waits), d, v, d2, w, u, e, gw, q0, bp, an, rs, (%N.next.same(Wt(st, waits), b, q0, q1) : Way.ready(gr, as, two, most, n, x, qs, _, d, u, d2, w); f)))

def way.puts(+gr: Bool, +st: Bool, +as: Tr.Acts(), +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +u: Mm.Buffers, +b: Bool, +e: Env(two, most, n), +bp: N.Break.puts(v, u, two), +an: F.Puts(Md.Has.host(most), most, v, u), nx: N.Break.next(Wt(st, waits), v, u, b), p: Pack(), f: Way.ready(gr, as, two, most, n, x, qs, b, d, u, d2, w)) ->
  Way(gr, st, Con{Tr.Act.host{u}, as}, two, most, n, x, qs, waits, d, v, d2, w):
  (_, p1) = p
  (_, p2) = p1
  (_, p3) = p2
  (en, p4) = p3
  (ak, rs) = p4
  way.host(gr, st, as, two, most, n, x, qs, waits, d, v, d2, w, u, b, e, bp, an, nx, en, ak, rs, f)

# no answer waits, from both
def same.walk(st: Bool, +as: Tr.Acts(), +two: Nat, +most: U32, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, h: Walk(as, two, most, False{}, d, v, d2, w)) -> Walk(as, two, most, Wt(st, False{}), d, v, d2, w):
  match st:
    case True{}:
      h
    case False{}:
      h

# LEMMA
def way(as: Tr.Acts(), +gr: Bool, +st: Bool, +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +e: Env(two, most, n), +pg: F.Paged(Md.Has.host(most), two, v), l: Laws(as), h: Walk(as, two, most, Wt(st, waits), d, v, d2, w)) -> Way(gr, st, as, two, most, n, x, qs, waits, d, v, d2, w):
  match as l h:
    case Nil{} t h0:
      (a, b) = h0
      way.nil(gr, st, two, most, n, x, qs, waits, d, v, d2, w, a, b, t(gr)(two)(most)(n)(d)(v)(e)(pg))
    case Con{Tr.Act.turn{}, +rest} l0 h0:
      (p, ls) = l0
      (+d1, h1) = h0
      (+u, h2) = h1
      (+ks, h3) = h2
      (+tr, hr) = h3
      way.turn(gr, st, rest, two, most, n, x, qs, waits, d, v, d2, w, d1, u, ks, e, tr, p, way(rest, gr, True{}, two, most, n, x, qs, False{}, d1, u, d2, w, e, Pd.turn(Md.Has.host(most), two, d, v, d1, u, ks, pg, tr), ls, hr))
    case Con{Tr.Act.bulk{+d1, +u}, +rest} l0 h0:
      (p, ls) = l0
      (+tr, h1) = h0
      (+sy, hr) = h1
      way.mark(gr, st, rest, two, most, n, x, qs, waits, d, v, d2, w, d1, u, e, tr, sy, p, way(rest, gr, Bool.not(Mk.At(v, F.Cpu.pc(d))), two, most, n, x, qs, False{}, d1, u, d2, w, e, Pd.bulk(Md.Has.host(most), two, d, v, d1, u, pg, tr), ls, same.walk(Bool.not(Mk.At(v, F.Cpu.pc(d))), rest, two, most, d1, u, d2, w, hr)))
    case Con{Tr.Act.host{+u}, +rest} l0 h0:
      (p, ls) = l0
      (+b, h1) = h0
      (h2, h3) = h1
      (nx, +an) = h2
      (+bp, hr) = h3
      way.puts(gr, st, rest, two, most, n, x, qs, waits, d, v, d2, w, u, b, e, bp, an, nx, p, way(rest, gr, False{}, two, most, n, x, qs, b, d, u, d2, w, e, Pd.host(Md.Has.host(most), most, two, v, u, pg, bp, F.puts.of(Md.Has.host(most), most, v, u, an)), ls, hr))
# The whole way
# -------------

# the variables of F.From
def Fresh(+two: Nat, +d: S.Cpu) -> Vs():
  S.Vars.put(S.Vars.put(S.Cpu.vars(d, Gr.U(two)), Ma.Run(), 1), Ma.Next(), 1)

# the buffers with which the model starts. hs: what the host will put on the way
def Start.at(+two: Nat, +most: U32, +n: Nat, +hs: Li.Hs(), +d: S.Cpu, +v: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, m => K.P2(F.Begin(v, m), Ready(two, most, n, False{}, hs, Fresh(two, d), m, d, v))>

def Start.law() -> Type:
  @+two: Nat -> @+most: U32 -> @+n: Nat -> @+d: S.Cpu -> @+v: Mm.Buffers -> @+as: Tr.Acts() -> @+d2: S.Cpu -> @+w: Mm.Buffers -> Env(two, most, n) -> F.Starts(two, most, v) -> Walk(as, two, most, False{}, d, v, d2, w) -> Start.at(two, most, n, Hosts(as), d, v)

def number(+x: U32) -> Sigma<&2, &2, Nat, n => {n == U32.to_nat(x) : Nat}>:
  (U32.to_nat(x), {==})

def Ends(+gr: Bool, +two: Nat, +most: U32, +d: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts(), +d2: S.Cpu, +w: Mm.Buffers, +x: List<&2, Word(8n)>, +qs: Md.Bytes()) -> Type:
  Sigma<&2, &1, Nat, k => Sigma<&2, &1, Rs(), ts => Sigma<&2, &1, Grants(), gs => Sigma<&2, &1, Md.Bytes(), xs => Sigma<&2, &1, Mm.Buffers, m => F.Begin(v, m) &
    @+q: Qr.Rule -> @+i: Nat -> {Tu.is_bad(Qr.Steps(q, Nat.add(k, i), F.From(d, two, m, ts, gs, xs, Con{x, qs}), most)) == False{} : Bool} -> F.Goes.on(gr, k, i, F.From(d, two, m, ts, gs, xs, Con{x, qs}), two, most, as, d, v, d2, w)>>>>>

def ends.of(+gr: Bool, +two: Nat, +most: U32, +n: Nat, +d: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts(), +d2: S.Cpu, +w: Mm.Buffers, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), b: Start.at(two, most, n, Hosts(as), d, v), f: Way.ready(gr, as, two, most, n, x, qs, False{}, d, v, d2, w)) -> Ends(gr, two, most, d, v, as, d2, w, x, qs):
  (+m, b1) = b
  (bg, +rdy) = b1
  (+k, f1) = f
  (+ts, f2) = f1
  (+gs, f3) = f2
  (+xs, h) = f3
  (k, (ts, (gs, (xs, (m, (bg, +q => +i => +ok => h(q)(i)(Fresh(two, d))(m)(rdy)(ok)))))))

def paged.of(+two: Nat, +most: U32, +v: Mm.Buffers, h: F.Starts(two, most, v)) -> F.Paged(Md.Has.host(most), two, v):
  (_, h1) = h
  (p, _) = h1
  p

def ends(+gr: Bool, +two: Nat, +most: U32, +d: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts(), +d2: S.Cpu, +w: Mm.Buffers, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +e2: {U32.to_nat(Gr.U(two)) == two : Nat}, +ep: {Md.Plain(most) == False{} : Bool}, +st: F.Starts(two, most, v), +h: Walk(as, two, most, False{}, d, v, d2, w),
  start: Start.law(), l: Laws(as), a: Sigma<&2, &2, Nat, n => {n == U32.to_nat(1073741824) : Nat}>) -> Ends(gr, two, most, d, v, as, d2, w, x, qs):
  (+n, +e) = a
  ends.of(gr, two, most, n, d, v, as, d2, w, x, qs, start(two)(most)(n)(d)(v)(as)(d2)(w)((e2, (ep, e)))(st)(h), way(as, gr, False{}, two, most, n, x, qs, False{}, d, v, d2, w, (e2, (ep, e)), paged.of(two, most, v, st), l, h))

# LEMMA. Follow.law from the laws of its acts
def follow(start: Start.law(), laws: @+as: Tr.Acts() -> Laws(as)) -> F.Follow.law():
  +two => +most => +d => +v => +as => +d2 => +w => +hs => +x => +qs => +e2 => +ep => +st => +tr => +ho => +gr => ends(gr, two, most, d, v, as, d2, w, x, qs, e2, ep, st, walk.of(as, two, most, False{}, d, v, d2, w, hs, tr, ho), start, laws(as), number(1073741824))
