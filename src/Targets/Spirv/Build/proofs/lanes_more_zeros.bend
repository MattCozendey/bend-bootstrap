# The flags of the new records
# ============================
#
# Record writes 0 to the words 2, 3, 6, 7, 9 and 10 of each new record, and nothing of the pass behind it writes there. hp: where the nursery of the lane begins to be free; the watched frames are below it.
#
#   zeros   LEMMA: the words are 0 in the buffers of the end

import Base
import Base
import ./lanes_shows_asked.bend as Ak
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/kit.bend as K
import ./lanes_kept_back.bend as Kb
import ./lanes_steps_known.bend as Kn
import ../../../../Shared/proofs/lin.bend as Li
import ./lanes_more_behind.bend as Mbh
import ./lanes_more_due.bend as Mdu
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_more_held.bend as Mhe
import ../../Model/shared/memory.bend as Mm
import ./lanes_more_moved.bend as Mo2
import ./lanes_more_passed.bend as Mpa
import ./lanes_more_runs.bend as Mr
import ./lanes_shows_memory.bend as My
import ./lanes_more_news.bend as Ne
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/num.bend as Nu
import ../../Machine/proofs/operand.bend as O
import ./lanes_shows_pads.bend as Pa
import ../../Machine/proofs/passes_count.bend as Pc
import ../../../../Shared/proofs/numop.bend as Q
import ./lanes_record_code.bend as Rc
import ./lanes_records_kept.bend as Rk
import ./lanes_records_links.bend as Rl
import ./lanes_records.bend as Rs
import ./lanes_state.bend as S
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_show_code.bend as Scd
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/stores.bend as St
import ./lanes_shows_swap.bend as Sx
import ./lanes_shows_tail.bend as Tax
import ./lanes_atop.bend as Ato
import ../../Link/proofs/state.bend as Lks

def Bs() -> Data:
  Mm.Buffers

def Mu() -> Data:
  Maybe<&2, U32>

def Zero(+cs: St.Stores(), +bs: Bs(), +a: Nat, +j: Nat) -> Data:
  Rs.Word.is(cs, bs, Nat.add(Nat.double(a), j), 0)

def Six(+cs: St.Stores(), +bs: Bs(), +a: Nat) -> Data:
  Gc.And(Gc.And(Gc.And(Zero(cs, bs, a, 2n), Zero(cs, bs, a, 3n)), Gc.And(Zero(cs, bs, a, 9n), Zero(cs, bs, a, 10n))), Gc.And(Zero(cs, bs, a, 6n), Zero(cs, bs, a, 7n)))

def Has(+cs: St.Stores(), +bs: Bs(), +hp: Nat, +sz: Nat, +a: Nat) -> Data:
  Gc.And(Gc.And(Gc.Le(hp, a), Rs.Room(a, sz)), Six(cs, bs, a))

def All(ids: List<&2, Nat>, +cs: St.Stores(), +bs: Bs(), +hp: Nat, +sz: Nat) -> Data:
  match ids:
    case Nil{}:
      Unit
    case Con{+a, rest}:
      Gc.And(Has(cs, bs, hp, sz, a), All(rest, cs, bs, hp, sz))

def Small(+sz: Nat) -> Data:
  {Nu.fits(Nm.n30(), sz) == True{} : Bool}

# One record
# ----------

def ne.if(b: Bool, +x: U32, +k: U32, +j: U32, +e: {U32.is_eq(U32.add(x, k), U32.add(x, j)) == b : Bool}, n: {U32.is_eq(k, j) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, U32.is_eq(k, j), False{}, Equal.sym(Bool, U32.is_eq(k, j), True{}, (%Gr.cancel(k, j, x, Equal.trans(U32, U32.add(k, x), U32.add(x, k), U32.add(j, x), Gr.comm(k, x), Equal.trans(U32, U32.add(x, k), U32.add(x, j), U32.add(j, x), Q.eq.of(U32.add(x, k), U32.add(x, j), e), Gr.comm(x, j)))) : {U32.is_eq(k, _) == True{} : Bool}; Q.eq.same(k))), n))

def ne(+a: Nat, +k: U32, +j: U32, n: {U32.is_eq(k, j) == False{} : Bool}) -> {U32.is_eq(Rc.Spot(S.Bytes(a), k), Rc.Spot(S.Bytes(a), j)) == False{} : Bool}:
  ne.if(U32.is_eq(Rc.Spot(S.Bytes(a), k), Rc.Spot(S.Bytes(a), j)), O.Right(S.Bytes(a), 2n), k, j, {==}, n)

# a read below a write to an other word
def under(+i: U32, +y: U32, +cs: St.Stores(), +bs: Bs(), +x: U32, ne: {U32.is_eq(i, x) == False{} : Bool}, h: {St.Get(cs, bs, 1, x) == Some{0} : Mu()}) -> {St.Get(Con{St.Store{1, i, y}, cs}, bs, 1, x) == Some{0} : Mu()}:
  %Equal.sym(Bool, U32.is_eq(i, x), False{}, ne) : {Bool.pick(Mu(), _, Some{y}, St.Get(cs, bs, 1, x)) == Some{0} : Mu()}
  h

def top(+i: U32, +cs: St.Stores(), +bs: Bs()) -> {St.Get(Con{St.Store{1, i, 0}, cs}, bs, 1, i) == Some{0} : Mu()}:
  %Equal.sym(Bool, U32.is_eq(i, i), True{}, Q.eq.same(i)) : {Bool.pick(Mu(), _, Some{0}, St.Get(cs, bs, 1, i)) == Some{0} : Mu()}
  {==}

# the writes of a record on those before it
def Cs(+rel: U32, +i: U32, +a: Nat, +fl: U32, +fh: U32, +cs: St.Stores()) -> St.Stores():
  Kn.Over(Rc.Recs(True{}, True{}, rel, i, S.Bytes(a), fl, fh), cs)

def Sp(+a: Nat, +k: U32) -> U32:
  Rc.Spot(S.Bytes(a), k)

def Rest0(+rel: U32, +i: U32, +a: Nat, +cs: St.Stores()) -> St.Stores():
  Kn.Over(Rc.Links1(rel, i, S.Bytes(a)), cs)

def At2(+a: Nat, +cs: St.Stores()) -> St.Stores():
  Con{St.Store{1, Sp(a, 2), 0}, cs}

def At3(+a: Nat, +cs: St.Stores()) -> St.Stores():
  Con{St.Store{1, Sp(a, 3), 0}, At2(a, cs)}

def At6(+a: Nat, +cs: St.Stores()) -> St.Stores():
  Con{St.Store{1, Sp(a, 6), 0}, At3(a, cs)}

def At7(+a: Nat, +cs: St.Stores()) -> St.Stores():
  Con{St.Store{1, Sp(a, 7), 0}, At6(a, cs)}

def heads(+a: Nat, +fl: U32, +fh: U32, +cs: St.Stores(), +bs: Bs(), +j: U32, +n10: {U32.is_eq(10, j) == False{} : Bool}, +n9: {U32.is_eq(9, j) == False{} : Bool}, +n0: {U32.is_eq(0, j) == False{} : Bool}, +n1: {U32.is_eq(1, j) == False{} : Bool}, h: {St.Get(At7(a, cs), bs, 1, Sp(a, j)) == Some{0} : Mu()}) ->
  {St.Get(Con{St.Store{1, Sp(a, 1), fh}, Con{St.Store{1, Sp(a, 0), fl}, Con{St.Store{1, Sp(a, 10), 0}, Con{St.Store{1, Sp(a, 9), 0}, At7(a, cs)}}}}, bs, 1, Sp(a, j)) == Some{0} : Mu()}:
  +x = Sp(a, j)
  +c9 = {Con{St.Store{1, Sp(a, 9), 0}, At7(a, cs)} : St.Stores()}
  +c10 = {Con{St.Store{1, Sp(a, 10), 0}, c9} : St.Stores()}
  +c0 = {Con{St.Store{1, Sp(a, 0), fl}, c10} : St.Stores()}
  under(Sp(a, 1), fh, c0, bs, x, ne(a, 1, j, n1), under(Sp(a, 0), fl, c10, bs, x, ne(a, 0, j, n0), under(Sp(a, 10), 0, c9, bs, x, ne(a, 10, j, n10), under(Sp(a, 9), 0, At7(a, cs), bs, x, ne(a, 9, j, n9), h))))

def first(+a: Nat, +fl: U32, +fh: U32, +cs: St.Stores(), +bs: Bs(), +j: U32, +n0: {U32.is_eq(0, j) == False{} : Bool}, +n1: {U32.is_eq(1, j) == False{} : Bool}, h: {St.Get(cs, bs, 1, Sp(a, j)) == Some{0} : Mu()}) -> {St.Get(Con{St.Store{1, Sp(a, 1), fh}, Con{St.Store{1, Sp(a, 0), fl}, cs}}, bs, 1, Sp(a, j)) == Some{0} : Mu()}:
  under(Sp(a, 1), fh, Con{St.Store{1, Sp(a, 0), fl}, cs}, bs, Sp(a, j), ne(a, 1, j, n1), under(Sp(a, 0), fl, cs, bs, Sp(a, j), ne(a, 0, j, n0), h))

def spot2(+a: Nat, +cs: St.Stores(), +bs: Bs()) -> {St.Get(At7(a, cs), bs, 1, Sp(a, 2)) == Some{0} : Mu()}:
  under(Sp(a, 7), 0, At6(a, cs), bs, Sp(a, 2), ne(a, 7, 2, {==}), under(Sp(a, 6), 0, At3(a, cs), bs, Sp(a, 2), ne(a, 6, 2, {==}), under(Sp(a, 3), 0, At2(a, cs), bs, Sp(a, 2), ne(a, 3, 2, {==}), top(Sp(a, 2), cs, bs))))

def spot3(+a: Nat, +cs: St.Stores(), +bs: Bs()) -> {St.Get(At7(a, cs), bs, 1, Sp(a, 3)) == Some{0} : Mu()}:
  under(Sp(a, 7), 0, At6(a, cs), bs, Sp(a, 3), ne(a, 7, 3, {==}), under(Sp(a, 6), 0, At3(a, cs), bs, Sp(a, 3), ne(a, 6, 3, {==}), top(Sp(a, 3), At2(a, cs), bs)))

def spot6(+a: Nat, +cs: St.Stores(), +bs: Bs()) -> {St.Get(At7(a, cs), bs, 1, Sp(a, 6)) == Some{0} : Mu()}:
  under(Sp(a, 7), 0, At6(a, cs), bs, Sp(a, 6), ne(a, 7, 6, {==}), top(Sp(a, 6), At3(a, cs), bs))

# in the words of the buffer
def word(+rel: U32, +i: U32, +a: Nat, +fl: U32, +fh: U32, +cs: St.Stores(), +bs: Bs(), +k: Nat, +f: Pc.Fits(Nat.mul(8n, a)), h: {St.Get(Kn.Over(Rc.Written(S.Bytes(a), fl, fh), Rest0(rel, i, a, cs)), bs, 1, Sp(a, Gr.U(k))) == Some{0} : Mu()}) -> Zero(Cs(rel, i, a, fl, fh, cs), bs, a, k):
  %Rs.spot(a, k, f) : {St.Get(Kn.Over(Rc.Written(S.Bytes(a), fl, fh), Rest0(rel, i, a, cs)), bs, 1, _) == Some{0} : Mu()}
  h

def record(+rel: U32, +i: U32, +a: Nat, +fl: U32, +fh: U32, +cs: St.Stores(), +bs: Bs(), +f: Pc.Fits(Nat.mul(8n, a))) -> Six(Cs(rel, i, a, fl, fh, cs), bs, a):
  +ds = {Rest0(rel, i, a, cs) : St.Stores()}
  (((word(rel, i, a, fl, fh, cs, bs, 2n, f, heads(a, fl, fh, ds, bs, 2, {==}, {==}, {==}, {==}, spot2(a, ds, bs))), word(rel, i, a, fl, fh, cs, bs, 3n, f, heads(a, fl, fh, ds, bs, 3, {==}, {==}, {==}, {==}, spot3(a, ds, bs)))),
      (word(rel, i, a, fl, fh, cs, bs, 9n, f, first(a, fl, fh, Con{St.Store{1, Sp(a, 10), 0}, Con{St.Store{1, Sp(a, 9), 0}, At7(a, ds)}}, bs, 9, {==}, {==}, under(Sp(a, 10), 0, Con{St.Store{1, Sp(a, 9), 0}, At7(a, ds)}, bs, Sp(a, 9), ne(a, 10, 9, {==}), top(Sp(a, 9), At7(a, ds), bs)))),
        word(rel, i, a, fl, fh, cs, bs, 10n, f, first(a, fl, fh, Con{St.Store{1, Sp(a, 10), 0}, Con{St.Store{1, Sp(a, 9), 0}, At7(a, ds)}}, bs, 10, {==}, {==}, top(Sp(a, 10), Con{St.Store{1, Sp(a, 9), 0}, At7(a, ds)}, bs))))),
    (word(rel, i, a, fl, fh, cs, bs, 6n, f, heads(a, fl, fh, ds, bs, 6, {==}, {==}, {==}, {==}, spot6(a, ds, bs))), word(rel, i, a, fl, fh, cs, bs, 7n, f, heads(a, fl, fh, ds, bs, 7, {==}, {==}, {==}, {==}, top(Sp(a, 7), At6(a, ds), bs)))))

# The records behind it
# ---------------------

def next.up(e: Rs.One, +a: Nat) -> Gc.Le(Rs.Next(e, a), Nat.add(48n, a)):
  match e:
    case Rs.One{True{}, True{}, _, _, _, _, _}:
      Li.le([a], [], Li.E.a{Li.E.k{6n}, Li.E.v{0n}}, Li.E.a{Li.E.k{48n}, Li.E.v{0n}}, Unit{}, {==})
    case Rs.One{True{}, False{}, _, _, _, _, _}:
      K.le.right(48n, a)
    case Rs.One{False{}, _, _, _, _, _, _}:
      K.le.right(48n, a)

def double.le(+a: Nat, +b: Nat, +m: Nat, +h: Gc.Le(1n+m, Nat.double(a)), +l: Gc.Le(a, b)) -> Gc.Le(1n+m, Nat.double(b)):
  Li.le([a, b, m], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.d{Li.E.v{0n}}}, Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.d{Li.E.v{1n}}, (h, (l, (l, Unit{}))), {==})

def kept(es: Rs.Ones(), +rel: U32, +i: U32, +a: Nat, +sz: Nat, +cs: St.Stores(), +bs: Bs(), +m: Nat, +f: Small(sz), +le: Gc.Le(1n+m, Nat.double(a)), s: Rs.Slots(es, i, rel, bs, a, sz), w: Rs.Word.is(cs, bs, m, 0)) -> Rs.Word.is(Rs.All(es, rel, i, a, cs), bs, m, 0):
  match es s:
    case Nil{} _:
      w
    case Con{+e, +rest} Tuple{Tuple{_, Tuple{_, r}}, t}:
      kept(rest, rel, U32.inc(i), Rs.Next(e, a), sz, Kn.Over(Rs.One.recs(e, rel, i, a), cs), bs, m, f, double.le(a, Rs.Next(e, a), m, le, Rk.next.le(e, a)), t,
        Rs.word.kept(e, rel, i, a, a, sz, cs, bs, m, 0, f, r, K.le.refl(a), next.up(e, a), Inl{le}, w))

def below(+a: Nat, +k: Nat, +l: Gc.Le(1n+k, 12n)) -> Gc.Le(1n+Nat.add(Nat.double(a), k), Nat.double(Nat.add(6n, a))):
  Li.le([a, k], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{12n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.v{1n}}}, Li.E.d{Li.E.a{Li.E.k{6n}, Li.E.v{0n}}}, (l, Unit{}), {==})

def fours(+es: Rs.Ones(), +rel: U32, +i: U32, +a: Nat, +sz: Nat, +cs: St.Stores(), +bs: Bs(), +f: Small(sz), +s: Rs.Slots(es, i, rel, bs, Nat.add(6n, a), sz), h: Six(cs, bs, a)) -> Six(Rs.All(es, rel, i, Nat.add(6n, a), cs), bs, a):
  (((h2, h3), (h9, h10)), (h6, h7)) = h
  +b = Nat.add(6n, a)
  +d = Nat.double(a)
  (((kept(es, rel, i, b, sz, cs, bs, Nat.add(d, 2n), f, below(a, 2n, {==}), s, h2), kept(es, rel, i, b, sz, cs, bs, Nat.add(d, 3n), f, below(a, 3n, {==}), s, h3)), (kept(es, rel, i, b, sz, cs, bs, Nat.add(d, 9n), f, below(a, 9n, {==}), s, h9), kept(es, rel, i, b, sz, cs, bs, Nat.add(d, 10n), f, below(a, 10n, {==}), s, h10))), (kept(es, rel, i, b, sz, cs, bs, Nat.add(d, 6n), f, below(a, 6n, {==}), s, h6), kept(es, rel, i, b, sz, cs, bs, Nat.add(d, 7n), f, below(a, 7n, {==}), s, h7)))

def made(xs: Rl.News(), +qs: Rs.Ones(), +rel: U32, +i: U32, +a: Nat, +hp: Nat, +sz: Nat, +cs: St.Stores(), +bs: Bs(), +f: Small(sz), +lo: Gc.Le(hp, a), +s: Rs.Slots(List.append(&2, Rs.One, Rl.Ones(xs), qs), i, rel, bs, a, sz)) -> All(S.Entries.ids(Rl.Entries(xs, a)), Rs.All(List.append(&2, Rs.One, Rl.Ones(xs), qs), rel, i, a, cs), bs, hp, sz):
  match xs s:
    case Nil{} _:
      Unit{}
    case Con{Rl.New.offer{+of, +fs, +m, +c, +fl, +fh, +fw}, +rest} Tuple{Tuple{_, Tuple{_, +r}}, +t}:
      +es = {List.append(&2, Rs.One, Rl.Ones(rest), qs) : Rs.Ones()}
      (((lo, r), fours(es, rel, U32.inc(i), a, sz, Cs(rel, i, a, fl, fh, cs), bs, f, t, record(rel, i, a, fl, fh, cs, bs, Rs.fits.at(a, sz, f, Rs.room.start(a, sz, r))))),
        made(rest, qs, rel, U32.inc(i), Nat.add(6n, a), hp, sz, Cs(rel, i, a, fl, fh, cs), bs, f, K.le.trans(hp, a, Nat.add(6n, a), lo, K.le.right(6n, a)), t))
    case Con{Rl.New.closed{+of, +fs, +m, +c, +fl, +fh, +fw}, +rest} Tuple{_, +t}:
      made(rest, qs, rel, U32.inc(i), a, hp, sz, Kn.Over(Rc.Recs(True{}, False{}, rel, i, S.Bytes(a), fl, fh), cs), bs, f, lo, t)

def front(ps: Rs.Ones(), +xs: Rl.News(), +qs: Rs.Ones(), +rel: U32, +i: U32, +hp: Nat, +sz: Nat, +cs: St.Stores(), +bs: Bs(), +f: Small(sz), h: Pa.Quiet(ps), +s: Rs.Slots(My.Es(ps, xs, qs), i, rel, bs, hp, sz)) -> All(S.Entries.ids(Rl.Entries(xs, hp)), Rs.All(My.Es(ps, xs, qs), rel, i, hp, cs), bs, hp, sz):
  match ps h s:
    case Nil{} _ +s:
      made(xs, qs, rel, i, hp, hp, sz, cs, bs, f, K.le.refl(hp), s)
    case Con{Rs.One{True{}, _, _, _, _, _, _}, +rest} h _:
      Empty.absurd(All(S.Entries.ids(Rl.Entries(xs, hp)), Rs.All(My.Es(ps, xs, qs), rel, i, hp, cs), bs, hp, sz), h)
    case Con{Rs.One{False{}, _, _, _, _, _, _}, +rest} h Tuple{_, +t}:
      front(rest, xs, qs, rel, U32.inc(i), hp, sz, cs, bs, f, h, t)

# The pass behind Record
# ----------------------

def skip(+ps: St.Stores(), +cs: St.Stores(), +bs: Bs(), +i: U32, n: {St.Not(ps, 1, i) == True{} : Bool}, h: {St.Get(cs, bs, 1, i) == Some{0} : Mu()}) -> {St.Get(Kn.Over(ps, cs), bs, 1, i) == Some{0} : Mu()}:
  Equal.trans(Mu(), St.Get(Kn.Over(ps, cs), bs, 1, i), St.Get(cs, bs, 1, i), Some{0}, Kn.not.over(ps, cs, bs, 1, i, n), h)

def shorts(t: Bool, m: Bool, b3: Bool, b0: Bool, +rel: U32, +i: U32) -> {St.Not(Scd.Shorts(t, m, b3, b0, rel), 1, i) == True{} : Bool}:
  match t m b3 b0:
    case False{} _ _ _:
      {==}
    case True{} True{} _ _:
      {==}
    case True{} False{} True{} _:
      {==}
    case True{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{}:
      {==}

def nexts(q: Bool, g: Bool, +o: U32, +u: U32, +i: U32) -> {St.Not(Scd.Nexts(q, g, o, u), 1, i) == True{} : Bool}:
  match q g:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} _:
      {==}

def moves(b: Bool, +hp: U32, +st: U32, +lm: U32, +i: U32) -> {St.Not(Scd.Moves(b, hp, st, lm), 1, i) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def shown(+es: Rs.Ones(), +two: Nat, +vs: List<&2, U32>, +v: Bs(), +hp: Nat, +i: U32, h: {St.Get(Rs.All(es, Gr.U(Sl.Slice.links(two)), 0, hp, Nil{}), v, 1, i) == Some{0} : Mu()}) -> {St.Get(Mdu.Hs(es, two, vs, v, hp), v, 1, i) == Some{0} : Mu()}:
  +b = {Ak.Limit(v) : Bool}
  +p0 = {Mdu.P(es, hp) : U32}
  +q = {Mdu.Q(two, vs, v, p0) : Bool}
  +g = {Mdu.Gq(two, vs, v, p0) : Bool}
  +t = {Mdu.Tq(two, vs, v, p0) : Bool}
  +rel = {Gr.U(Sl.Slice.links(two)) : U32}
  +hq = {S.Bytes(Rs.All.end(es, hp)) : U32}
  +p = {Scd.Free(b, hq, Mdu.St0(v)) : U32}
  +o = {Scd.Free(b, Mdu.Tp(v), hq) : U32}
  +u = {U32.add(o, Mdu.Nb(two, vs, v)) : U32}
  +c0 = {Rs.All(es, rel, 0, hp, Nil{}) : St.Stores()}
  +mv = {Scd.Moves(b, hq, Mdu.St0(v), Mdu.Lm(v)) : St.Stores()}
  +fz = {Scd.Froze(p, o) : St.Stores()}
  +nx = {Scd.Nexts(q, g, o, u) : St.Stores()}
  skip(Scd.Shorts(t, Mdu.Far.me(vs), Mdu.B3(two, v), Mdu.B0(two, v), rel), Kn.Over(nx, Kn.Over(fz, Kn.Over(mv, c0))), v, i, shorts(t, Mdu.Far.me(vs), Mdu.B3(two, v), Mdu.B0(two, v), rel, i),
    skip(nx, Kn.Over(fz, Kn.Over(mv, c0)), v, i, nexts(q, g, o, u, i), skip(fz, Kn.Over(mv, c0), v, i, {==}, skip(mv, c0, v, i, moves(b, hq, Mdu.St0(v), Mdu.Lm(v), i), h))))

# the word j behind a
def At(+a: Nat, +j: Nat) -> Nat:
  Nat.add(Nat.double(a), j)

def fits(+a: Nat, +j: Nat, +sz: Nat, +f: Small(sz), +r: Rs.Room(a, sz), +l: Gc.Le(j, 12n)) -> Pc.Fits(At(a, j)):
  Rs.fits.wide(At(a, j), Nu.fits.le(Nm.n30(), At(a, j), sz, Li.le([a, j, sz], [Li.Two{Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{12n}}, Li.E.v{2n}}, Li.Two{Li.E.v{1n}, Li.E.k{12n}}], Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.v{1n}}, Li.E.v{2n}, (r, (l, Unit{})), {==}), f))

def far(+a: Nat, +j: Nat, +k: Nat, +bb: Nat, +lk: Gc.Le(k, Nat.add(959n, bb)), +lo: Gc.Le(Nat.add(960n, bb), a)) -> Mo2.Far(At(a, j), k):
  Inr{Li.le([a, j, k, bb], [Li.Two{Li.E.v{2n}, Li.E.a{Li.E.k{959n}, Li.E.v{3n}}}, Li.Two{Li.E.v{2n}, Li.E.a{Li.E.k{959n}, Li.E.v{3n}}}, Li.Two{Li.E.a{Li.E.k{960n}, Li.E.v{3n}}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.k{960n}, Li.E.v{3n}}, Li.E.v{0n}}], Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{2n}}}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.v{1n}}, (lk, (lk, (lo, (lo, Unit{})))), {==})}

def fits.spot(+k: Nat, +a: Nat, +sz: Nat, +f: Small(sz), +r: Rs.Room(a, sz), +l: Gc.Le(k, a)) -> Pc.Fits(Nat.double(k)):
  Rs.fits.wide(Nat.double(k), Nu.fits.le(Nm.n30(), Nat.double(k), sz, Li.le([a, k, sz], [Li.Two{Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{12n}}, Li.E.v{2n}}, Li.Two{Li.E.v{1n}, Li.E.v{0n}}, Li.Two{Li.E.v{1n}, Li.E.v{0n}}], Li.E.d{Li.E.v{1n}}, Li.E.v{2n}, (r, (l, (l, Unit{}))), {==}), f))

def tops(+xs: List<&2, U32>, +bb: Nat, +c: Nat, +a: Nat, +j: Nat, +sz: Nat, +f: Small(sz), +r: Rs.Room(a, sz), +l: Gc.Le(j, 12n), +lo: Gc.Le(Nat.add(960n, bb), a)) -> {St.Not(Ato.Cs(xs, bb, c), 1, Gr.U(At(a, j))) == True{} : Bool}:
  +x = At(a, j)
  +fx = {fits(a, j, sz, f, r, l) : Pc.Fits(x)}
  +k2 = Nat.add(959n, bb)
  +l2 = {Li.le([a, bb], [Li.Two{Li.E.a{Li.E.k{960n}, Li.E.v{1n}}, Li.E.v{0n}}], Li.E.a{Li.E.k{959n}, Li.E.v{1n}}, Li.E.v{0n}, (lo, Unit{}), {==}) : Gc.Le(k2, a)}
  +l1 = {K.le.trans(bb, k2, a, K.le.right(959n, bb), l2) : Gc.Le(bb, a)}
  %Equal.sym(Bool, U32.is_eq(Lks.At(k2), Gr.U(x)), False{}, Mo2.apart(x, k2, fx, fits.spot(k2, a, sz, f, r, l2), far(a, j, k2, bb, K.le.refl(k2), lo))) : {Bool.and(Bool.not(_), Bool.and(Bool.not(U32.is_eq(Lks.At(bb), Gr.U(x))), True{})) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(Lks.At(bb), Gr.U(x)), False{}, Mo2.apart(x, bb, fx, fits.spot(bb, a, sz, f, r, l1), far(a, j, bb, bb, K.le.right(959n, bb), lo))) : {Bool.and(Bool.not(_), True{}) == True{} : Bool}
  {==}

def read(+gg: Tax.Gave, +i: Nat, +ts: St.Stores(), +hs: St.Stores(), +v: Bs(), +w: Bs(), +x: U32, +tt: St.There(ts, v), +th: St.There(hs, v), +n2: {St.Not(ts, 1, x) == True{} : Bool}, +tg: St.There(Tax.Gives(gg, Gr.U(i)), v), +sm: Sc.Buffer.same(Mr.Last(gg, i, ts, hs, v), w, 1), h: {St.Get(hs, v, 1, x) == Some{0} : Mu()}) -> {Me.Read(w, 1, x) == Some{0} : Mu()}:
  +a = {Sx.there.after(ts, hs, v, th, tt) : St.There(ts, St.After(hs, v))}
  +u = {St.After(ts, St.After(hs, v)) : Bs()}
  +tu = {Sx.there.after(Tax.Gives(gg, Gr.U(i)), ts, St.After(hs, v), a, Sx.there.after(Tax.Gives(gg, Gr.U(i)), hs, v, th, tg)) : St.There(Tax.Gives(gg, Gr.U(i)), u)}
  Sc.read.other(1, Mr.Last(gg, i, ts, hs, v), w, x, 0, sm,
    Sc.read.other(1, u, Mr.Last(gg, i, ts, hs, v), x, 0, Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Mr.Last(gg, i, ts, hs, v), 1), Mm.Buffers.at(u, 1), Kb.after.same(Tax.Gives(gg, Gr.U(i)), u, 1, tu, Mhe.low(gg, Gr.U(i)))),
      Equal.trans(Mu(), Me.Read(u, 1, x), Me.Read(St.After(hs, v), 1, x), Some{0}, St.kept(ts, St.After(hs, v), 1, x, a, n2), Equal.trans(Mu(), Me.Read(St.After(hs, v), 1, x), St.Get(hs, v, 1, x), Some{0}, St.get(hs, v, 1, x, th), h))))

# The end
# -------

def Flags(+w: Bs(), +a: Nat) -> Data:
  Gc.And(Gc.And(Gc.And(S.Note.is(w, a, 2, 0), S.Note.is(w, a, 3, 0)), Gc.And(S.Note.is(w, a, 9, 0), S.Note.is(w, a, 10, 0))), Gc.And(S.Note.is(w, a, 6, 0), S.Note.is(w, a, 7, 0)))

def Zeros(ids: List<&2, Nat>, +w: Bs()) -> Data:
  match ids:
    case Nil{}:
      Unit
    case Con{+a, rest}:
      Gc.And(Flags(w, a), Zeros(rest, w))

# what the pass gives
def Passed(+es: Rs.Ones(), +two: Nat, +vs: List<&2, U32>, +v: Bs(), +hp: Nat, +bb: Nat, +c: Nat, +gg: Tax.Gave, +i: Nat, +w: Bs()) -> Data:
  Gc.And(Gc.And(St.There(Mbh.Ts(es, two, vs, v, hp, bb, c), v), St.There(Mdu.Hs(es, two, vs, v, hp), v)), Gc.And(St.There(Tax.Gives(gg, Gr.U(i)), v), Gc.And(Sc.Buffer.same(Mpa.Mem(es, two, vs, v, hp, bb, c, gg, i), w, 1), Gc.Le(Nat.add(960n, bb), hp))))

def note(+es: Rs.Ones(), +two: Nat, +vs: List<&2, U32>, +v: Bs(), +hp: Nat, +bb: Nat, +c: Nat, +gg: Tax.Gave, +i: Nat, +w: Bs(), +sz: Nat, +a: Nat, +j: Nat, +f: Small(sz), +l: Gc.Le(j, 12n), +p: Passed(es, two, vs, v, hp, bb, c, gg, i, w), +r: Rs.Room(a, sz), +lo: Gc.Le(hp, a), h: Zero(Rs.All(es, Gr.U(Sl.Slice.links(two)), 0, hp, Nil{}), v, a, j)) -> S.Note.is(w, a, Gr.U(j), 0):
  ((+tt, +th), (+tg, (+sm, +bh))) = p
  +x = {Gr.U(At(a, j)) : U32}
  %Equal.sym(U32, Lks.At(a), Gr.U(Nat.double(a)), Lks.at.u(a)) : {Me.Read(w, 1, U32.add(_, Gr.U(j))) == Some{0} : Mu()}
  %Gr.nat(Nat.double(a), j) : {Me.Read(w, 1, _) == Some{0} : Mu()}
  read(gg, i, Mbh.Ts(es, two, vs, v, hp, bb, c), Mdu.Hs(es, two, vs, v, hp), v, w, x, tt, th, tops(Mbh.Xs(es, two, vs, v, hp, Ne.Ba(bb), Gr.U(c)), bb, c, a, j, sz, f, r, l, K.le.trans(Nat.add(960n, bb), hp, a, bh, lo)), tg, sm, shown(es, two, vs, v, hp, x, h))

def flags(+es: Rs.Ones(), +two: Nat, +vs: List<&2, U32>, +v: Bs(), +hp: Nat, +bb: Nat, +c: Nat, +gg: Tax.Gave, +i: Nat, +w: Bs(), +sz: Nat, +a: Nat, +f: Small(sz), +p: Passed(es, two, vs, v, hp, bb, c, gg, i, w), h: Has(Rs.All(es, Gr.U(Sl.Slice.links(two)), 0, hp, Nil{}), v, hp, sz, a)) -> Flags(w, a):
  ((+lo, +r), (((h2, h3), (h9, h10)), (h6, h7))) = h
  (((note(es, two, vs, v, hp, bb, c, gg, i, w, sz, a, 2n, f, {==}, p, r, lo, h2), note(es, two, vs, v, hp, bb, c, gg, i, w, sz, a, 3n, f, {==}, p, r, lo, h3)), (note(es, two, vs, v, hp, bb, c, gg, i, w, sz, a, 9n, f, {==}, p, r, lo, h9), note(es, two, vs, v, hp, bb, c, gg, i, w, sz, a, 10n, f, {==}, p, r, lo, h10))), (note(es, two, vs, v, hp, bb, c, gg, i, w, sz, a, 6n, f, {==}, p, r, lo, h6), note(es, two, vs, v, hp, bb, c, gg, i, w, sz, a, 7n, f, {==}, p, r, lo, h7)))

def each(ids: List<&2, Nat>, +es: Rs.Ones(), +two: Nat, +vs: List<&2, U32>, +v: Bs(), +hp: Nat, +bb: Nat, +c: Nat, +gg: Tax.Gave, +i: Nat, +w: Bs(), +sz: Nat, +f: Small(sz), +p: Passed(es, two, vs, v, hp, bb, c, gg, i, w), h: All(ids, Rs.All(es, Gr.U(Sl.Slice.links(two)), 0, hp, Nil{}), v, hp, sz)) -> Zeros(ids, w):
  match ids h:
    case Nil{} _:
      Unit{}
    case Con{+a, +rest} Tuple{x, t}:
      (flags(es, two, vs, v, hp, bb, c, gg, i, w, sz, a, f, p, x), each(rest, es, two, vs, v, hp, bb, c, gg, i, w, sz, f, p, t))

# LEMMA
def zeros(+ps2: Rs.Ones(), +xs: Rl.News(), +qs: Rs.Ones(), +two: Nat, +vs: List<&2, U32>, +v: Bs(), +hp: Nat, +bb: Nat, +c: Nat, +gg: Tax.Gave, +i: Nat, +w: Bs(), +sz: Nat, +f: Small(sz), +hq: Pa.Quiet(ps2), +s: Rs.Slots(My.Es(ps2, xs, qs), 0, Gr.U(Sl.Slice.links(two)), v, hp, sz), +p: Passed(My.Es(ps2, xs, qs), two, vs, v, hp, bb, c, gg, i, w)) -> Zeros(S.Entries.ids(Rl.Entries(xs, hp)), w):
  each(S.Entries.ids(Rl.Entries(xs, hp)), My.Es(ps2, xs, qs), two, vs, v, hp, bb, c, gg, i, w, sz, f, p, front(ps2, xs, qs, Gr.U(Sl.Slice.links(two)), 0, hp, sz, Nil{}, v, f, hq, s))
