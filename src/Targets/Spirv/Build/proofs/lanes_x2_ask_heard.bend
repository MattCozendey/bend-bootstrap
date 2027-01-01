# The first place of the module of many lanes, behind a call of the first one
# =========================================================================
#
# LEMMA work: where the first lane is at a call (Begun of ./lanes_x2_ask_solo.bend), all lanes are at Work, before a dispatch. The host heard nothing, as the last answer is already in the buffers:
# so they are those of a dispatch without a question, and On.Fresh of them is the same again.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/shared/tree.bend as Tr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../Model/shared/memory.bend as Mm
import ../../Model/impl.bend as Sv
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/together_writes.bend as Tw
import ../../Machine/proofs/blind_exact.bend as Bx
import ../../Machine/proofs/host/one.bend as One
import ../../Machine/proofs/host/model.bend as Md
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_rides.bend as Ri
import ./lanes_first.bend as Fi
import ./lanes_open_now.bend as Op
import ./lanes_boots.bend as Br
import ./lanes_boots_host.bend as Bh
import ./lanes_boots_turn.bend as Tu
import ./lanes_went.bend as We
import ./lanes_rank.bend as Rk
import ./lanes_most_turns.bend as Tn
import ./lanes_most_calls.bend as Mc
import ./lanes_x2.bend as X
import ./lanes_x2_laws.bend as L
import ./lanes_x2_boots.bend as Xb
import ./lanes_x2_zeros.bend as Zx
import ./lanes_x2_act.bend as Ac
import ./lanes_main.bend as M
import ./lanes_x2_ask_solo.bend as So

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

# On.Fresh twice
# --------------

def word.twice(d: Mm.Buffer, +i: U32, +x: Word(32n), +y: Word(32n)) -> {Mm.Buffer.with_word(Mm.Buffer.with_word(d, i, y), i, x) == Mm.Buffer.with_word(d, i, x) : Mm.Buffer}:
  match d:
    case Mm.Buffer{+n, +ws, +cs}:
      Equal.cong(Tr.Tree<Word(32n)>, Mm.Buffer, t => Mm.Buffer{n, t, cs}, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), ws, i, y), i, x), Tr.Tree.set(Word(32n), ws, i, x), Tw.twice(Word(32n), i, x, y, ws))

def put.twice.of(q: MB(), +m: Mm.Buffers, +i: U32, +x: Word(32n), +y: Word(32n), +e: {Mm.Buffers.at(m, 0) == q : MB()}) -> {Tw.Put(Tw.Put(m, 0, i, y), 0, i, x) == Tw.Put(m, 0, i, x) : Mm.Buffers}:
  match q:
    case None{}:
      %Equal.sym(Mm.Buffers, Tw.Put(m, 0, i, y), m, Tw.put.none(m, 0, i, y, e)) : {Tw.Put(_, 0, i, x) == Tw.Put(m, 0, i, x) : Mm.Buffers}
      {==}
    case Some{+d}:
      +d1 = Mm.Buffer.with_word(d, i, y)
      +m1 = Mm.Buffers.with(m, 0, d1)
      %Equal.sym(Mm.Buffers, Tw.Put(m, 0, i, y), m1, Tw.put.some(m, 0, i, y, d, e)) : {Tw.Put(_, 0, i, x) == Tw.Put(m, 0, i, x) : Mm.Buffers}
      K.trans3(Mm.Buffers, Tw.Put(m1, 0, i, x), Mm.Buffers.with(m1, 0, Mm.Buffer.with_word(d1, i, x)), Mm.Buffers.with(m, 0, Mm.Buffer.with_word(d1, i, x)), Tw.Put(m, 0, i, x), Tw.put.some(m1, 0, i, x, d1, W.with.same(m, 0, d1)), Tw.with.twice(m, 0, d1, Mm.Buffer.with_word(d1, i, x)),
        Equal.trans(Mm.Buffers, Mm.Buffers.with(m, 0, Mm.Buffer.with_word(d1, i, x)), Mm.Buffers.with(m, 0, Mm.Buffer.with_word(d, i, x)), Tw.Put(m, 0, i, x), Equal.cong(Mm.Buffer, Mm.Buffers, c => Mm.Buffers.with(m, 0, c), Mm.Buffer.with_word(d1, i, x), Mm.Buffer.with_word(d, i, x), word.twice(d, i, x, y)),
          Equal.sym(Mm.Buffers, Tw.Put(m, 0, i, x), Mm.Buffers.with(m, 0, Mm.Buffer.with_word(d, i, x)), Tw.put.some(m, 0, i, x, d, e))))

def put.twice(+m: Mm.Buffers, +i: U32, +x: Word(32n), +y: Word(32n)) -> {Tw.Put(Tw.Put(m, 0, i, y), 0, i, x) == Tw.Put(m, 0, i, x) : Mm.Buffers}:
  put.twice.of(Mm.Buffers.at(m, 0), m, i, x, y, {==})

# the two writes of a dispatch
def Puts(+m: Mm.Buffers, +x: Word(32n), +y: Word(32n)) -> Mm.Buffers:
  Tw.Put(Tw.Put(m, 0, 0, x), 0, 2, y)

def puts.twice(+m: Mm.Buffers, +x: Word(32n), +y: Word(32n)) -> {Puts(Puts(m, x, y), x, y) == Puts(m, x, y) : Mm.Buffers}:
  +a = Tw.Put(m, 0, 0, x)
  %Equal.sym(Mm.Buffers, Tw.Put(Tw.Put(a, 0, 2, y), 0, 0, x), Tw.Put(Tw.Put(a, 0, 0, x), 0, 2, y), Bx.swap(a, 2, 0, 0, y, x, {==})) : {Tw.Put(_, 0, 2, y) == Puts(m, x, y) : Mm.Buffers}
  %Equal.sym(Mm.Buffers, Tw.Put(a, 0, 0, x), a, put.twice(m, 0, x, x)) : {Tw.Put(Tw.Put(_, 0, 2, y), 0, 2, y) == Puts(m, x, y) : Mm.Buffers}
  put.twice(a, 2, y, y)

def ready.puts(+m: Mm.Buffers, +n: Nat) -> {Md.Ready(m, n) == Puts(m, Me.Word.of(0), Me.Word.of(U32.from_nat(n))) : Mm.Buffers}:
  +m1 = Sv.Spirv.with_control(m, 0, 0)
  Equal.trans(Mm.Buffers, Md.Ready(m, n), Tw.Put(m1, 0, 2, Me.Word.of(U32.from_nat(n))), Puts(m, Me.Word.of(0), Me.Word.of(U32.from_nat(n))), Ri.puts(m1, 2, U32.from_nat(n)),
    Equal.cong(Mm.Buffers, Mm.Buffers, c => Tw.Put(c, 0, 2, Me.Word.of(U32.from_nat(n))), m1, Tw.Put(m, 0, 0, Me.Word.of(0)), Ri.puts(m, 0, 0)))

def ready.twice(+m: Mm.Buffers, +n: Nat) -> {Md.Ready(Md.Ready(m, n), n) == Md.Ready(m, n) : Mm.Buffers}:
  +x = Me.Word.of(0)
  +y = Me.Word.of(U32.from_nat(n))
  %Equal.sym(Mm.Buffers, Md.Ready(Md.Ready(m, n), n), Puts(Md.Ready(m, n), x, y), ready.puts(Md.Ready(m, n), n)) : {_ == Md.Ready(m, n) : Mm.Buffers}
  %Equal.sym(Mm.Buffers, Md.Ready(m, n), Puts(m, x, y), ready.puts(m, n)) : {Puts(_, x, y) == _ : Mm.Buffers}
  puts.twice(m, x, y)

# LEMMA
def fresh(+ds: Mm.Buffers, +n: Nat) -> {Mm.Buffers.settle(One.Fresh(ds, n)) == Mm.Buffers.settle(One.Fresh(One.Fresh(ds, n), n)) : Mm.Buffers}:
  +u = One.Fresh(ds, n)
  +m = Mm.Buffers.settle(ds)
  Equal.sym(Mm.Buffers, Mm.Buffers.settle(One.Fresh(u, n)), Mm.Buffers.settle(u), K.trans3(Mm.Buffers, Mm.Buffers.settle(One.Fresh(u, n)), Md.Ready(Mm.Buffers.settle(u), n), Md.Ready(Md.Ready(m, n), n), Mm.Buffers.settle(u),
    Equal.sym(Mm.Buffers, Md.Ready(Mm.Buffers.settle(u), n), Mm.Buffers.settle(One.Fresh(u, n)), One.ready(u, n)), Equal.cong(Mm.Buffers, Mm.Buffers, c => Md.Ready(c, n), Mm.Buffers.settle(u), Md.Ready(m, n), Equal.sym(Mm.Buffers, Md.Ready(m, n), Mm.Buffers.settle(u), One.ready(ds, n))),
    Equal.trans(Mm.Buffers, Md.Ready(Md.Ready(m, n), n), Md.Ready(m, n), Mm.Buffers.settle(u), ready.twice(m, n), One.ready(ds, n))))

# No question
# -----------

def started(+two: Nat, +cs: Mm.Buffers, +z: Fi.Zero(128n, cs, two)) -> {N.Started(two, cs) == cs : Mm.Buffers}:
  Op.none.of(two, cs, Op.owed.quiet(two, cs, 0, 0, 0, Zx.link(G.At.asks(), cs, two, z, {==}), Zx.link(G.At.short(), cs, two, z, {==}), Zx.link(G.At.mode(), cs, two, z, {==}), {==}, {==}, {==}))

def asked(+z: X.Fixed, +s: Fl.Step, +cs: Mm.Buffers, +o: Fi.Zero(128n, cs, X.Fixed.two(z)), +st: S.Control.is(cs, 0, 0), +x: U32, +h3: S.Control.is(cs, 3, x), +y: U32, +h4: S.Control.is(cs, 4, y)) -> X.Asked(z, s, cs):
  +two = X.Fixed.two(z)
  ((0, (x, (0, (0, (0, ((st, (h3, (Zx.link(G.At.asks(), cs, two, o, {==}), (Zx.link(G.At.short(), cs, two, o, {==}), Zx.link(G.At.mode(), cs, two, o, {==}))))), (Inl{({==}, ({==}, ({==}, {==})))}, (Inl{{==}}, Inl{{==}})))))))), ((y, h4), (0, (st, Inl{{==}}))))

def answered(+two: Nat, +cs: Mm.Buffers, +o: Fi.Zero(128n, cs, two), +st: S.Control.is(cs, 0, 0)) -> M.Answered(two, cs):
  ((st, (0, (Zx.link(G.At.epoch(), cs, two, o, {==}), {==}))), ((0, (0, (Zx.link(G.At.mode(), cs, two, o, {==}), (Zx.link(G.At.short(), cs, two, o, {==}), Inl{({==}, {==})})))), (0, (Zx.link(G.At.asks(), cs, two, o, {==}), Inl{{==}}))))

# How many dispatches are left
# ----------------------------

def Starts(q: Maybe<&2, Nat>, +z: X.Fixed) -> Maybe<&2, Nat>:
  match q:
    case Some{+b}:
      Some{X.Cap(X.Fixed.size(z), b)}
    case None{}:
      None{}

def Known(left: Maybe<&2, Nat>, +z: X.Fixed, +s: Fl.Step, +xs: X.Bs()) -> Data:
  Hp.Ex(Maybe<&2, Nat>, q => Gc.And(L.Ends(q, z, s), X.Counts(left, X.Place.works{Starts(q, z)}, z, s, xs)))

def le(+a: Nat, +r: Nat, +n: Nat, +d: Nat, +l: Gc.Le(Nat.add(a, r), n), +g: Gc.Le(d, r)) -> Gc.Le(d, n):
  K.le.trans(d, r, n, g, K.le.trans(r, Nat.add(a, r), n, K.le.right(a, r), l))

def known.of(xs: X.Bs(), +z: X.Fixed, +s: Fl.Step, +n: Nat, +a: Nat, +r: Nat, +l: Gc.Le(Nat.add(a, r), n), g: X.Rest(xs, z, s, r)) -> Known(Some{n}, z, s, xs):
  match xs g:
    case Nil{} Tuple{+b, Tuple{+v, Tuple{+c, Tuple{+m, Tuple{+e, Tuple{+q, Tuple{+h, _}}}}}}}:
      +d = {Nat.add(X.Done.steps(X.Fixed.size(z), s, v, Nil{}), m) : Nat}
      (Some{b}, ((v, e), (b, (v, (X.Cap(X.Fixed.size(z), b), (m, (e, ({==}, (le(a, r, n, Nat.add(X.Cap(X.Fixed.size(z), b), d), l, (%q : Gc.Le(Nat.add(_, d), r); h)), Xb.rest.nil(Fs.Val.turn(v), z, m))))))))))
    case Con{+i, +us} Tuple{+b, Tuple{+v, Tuple{+c, Tuple{+m, Tuple{+e, Tuple{+q, Tuple{+h, +f}}}}}}}:
      +d = {Nat.add(X.Done.steps(X.Fixed.size(z), s, v, Con{i, us}), m) : Nat}
      (Some{b}, ((v, e), (b, (v, (X.Cap(X.Fixed.size(z), b), (m, (e, ({==}, (le(a, r, n, Nat.add(X.Cap(X.Fixed.size(z), b), d), l, (%q : Gc.Le(Nat.add(_, d), r); h)), Xb.rest.con(Fs.Val.turn(v), i, us, z, m, f))))))))))

# LEMMA
def known(left: Maybe<&2, Nat>, +z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +c: Maybe<&2, Nat>, h: X.Counts(left, X.Place.first{Br.Says.has{}, c}, z, s, xs)) -> Known(left, z, s, xs):
  match left h:
    case None{} _:
      (None{}, (Unit{}, Unit{}))
    case Some{+n} Tuple{+a, Tuple{+r, Tuple{_, Tuple{+l, +g}}}}:
      known.of(xs, z, s, n, a, r, l, g)

# The work
# --------

def T(+z: X.Fixed, +s: Fl.Step) -> N.Turn:
  X.Turn.of(z, s, 0, 0, 1n)

# X.Rank with most in place of its number, so that nobody computes it
def RankOf(+t: N.Turn, +a: S.All, +bs: Mm.Buffers, +most: Nat, +n: Nat) -> Data:
  Hp.Ex(N.Far, f => Gc.And(N.Between.far(Some{f}, t, a, bs), Gc.And(We.Near(most, f), Rk.Rank(t, We.Top(most), a, We.Left(most, f), bs, n))))

def ranked(q: Maybe<&2, Nat>, +most: Nat, +em: {most == Mc.Calls(Tn.big()) : Nat}, +z: X.Fixed, +s: Fl.Step, +cs: Mm.Buffers, +c: Ss.Call, +j: Nat, +la: Bool, +far: N.Between.far(Some{N.Far.on{False{}, j, la}}, T(z, s), N.Alone(c, None{}), cs), +at: Hp.Ex(Nat, n => {Fl.State.run(n, N.Prog.blocks(X.Fixed.g(z)), s) == Ss.Call.step(N.Prog.blocks(X.Fixed.g(z)), c) : Fl.Step}), en: L.Ends(q, z, s)) ->
  X.Ranked(Starts(q, z), z, T(z, s), N.Alone(c, None{}), cs):
  match q at en:
    case None{} _ _:
      Unit{}
    case Some{+b} Tuple{+n, +e} Tuple{+v, +h}:
      +x = {(N.Far.on{False{}, j, la}, (far, (We.near.on(False{}, most, j, la), Rk.begins(X.Fixed.g(z), X.Fixed.x(z), s, 0, 0, 1n, We.Top(most), b, v, c, None{}, n, We.Left(most, N.Far.on{False{}, j, la}), cs, We.near.on(False{}, most, j, la), h, e)))) : RankOf(T(z, s), N.Alone(c, None{}), cs, most, Rk.Cap(b, We.Top(most)))}
      %em : RankOf(T(z, s), N.Alone(c, None{}), cs, _, Rk.Cap(b, We.Top(_)))
      x

def Ready(+z: X.Fixed, +s: Fl.Step, +ds: Mm.Buffers, +n: Nat) -> Data:
  Gc.And(Fi.Zero(128n, Mm.Buffers.settle(One.Fresh(ds, n)), X.Fixed.two(z)), Gc.And(S.Control.is(Mm.Buffers.settle(One.Fresh(ds, n)), 0, 0), Gc.And(Hp.Ex(U32, x => S.Control.is(Mm.Buffers.settle(One.Fresh(ds, n)), 3, x)), Hp.Ex(U32, x => S.Control.is(Mm.Buffers.settle(One.Fresh(ds, n)), 4, x)))))

def heard(+z: X.Fixed, +s: Fl.Step, +ds: Mm.Buffers, +n: Nat, +a: S.All, +b: N.Between(T(z, s), a, Mm.Buffers.settle(One.Fresh(ds, n))), h: Ready(z, s, ds, n)) -> X.Heard(True{}, z, T(z, s), a, Mm.Buffers.settle(One.Fresh(ds, n))):
  (+o, (+st, ((+x, +h3), (+y, +h4)))) = h
  +u = One.Fresh(ds, n)
  (u, (Some{0n}, (n, (u, ((b, asked(z, s, Mm.Buffers.settle(u), o, st, x, h3, y, h4)), ((Inr{{==}}, Inl{(Ac.word(u, 0, 0, st), {==})}), fresh(ds, n)))))))

# LEMMA
def work(+most: Nat, +em: {most == Mc.Calls(Tn.big()) : Nat}, +z: X.Fixed, +s: Fl.Step, +ds: Mm.Buffers, +n: Nat, +q: Maybe<&2, Nat>, +en: L.Ends(q, z, s), +r: Ready(z, s, ds, n), h: So.Begun(X.Fixed.g(z), X.Fixed.x(z), s, Mm.Buffers.settle(One.Fresh(ds, n)))) -> X.Work(True{}, z, T(z, s), One.Fresh(ds, n), Starts(q, z)):
  (+o, _) = r
  (+c, (+j, (+la, (me, (+far, +at))))) = h
  +cs = Mm.Buffers.settle(One.Fresh(ds, n))
  +a = {N.Alone(c, None{}) : S.All}
  +b = {Tu.between(N.Far.on{False{}, j, la}, T(z, s), a, cs, far) : N.Between(T(z, s), a, cs)}
  +e = {Equal.sym(Mm.Buffers, N.Started(X.Fixed.two(z), cs), cs, started(X.Fixed.two(z), cs, o)) : {cs == N.Started(X.Fixed.two(z), cs) : Mm.Buffers}}
  (a, (me, (((%e : N.Between(T(z, s), a, _); b), (%e : X.Ranked(Starts(q, z), z, T(z, s), a, _); ranked(q, most, em, z, s, cs, c, j, la, far, at, en))), heard(z, s, ds, n, a, b, r))))
