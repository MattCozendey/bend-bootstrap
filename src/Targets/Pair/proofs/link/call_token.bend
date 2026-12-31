# The value of a call that is over
# ================================
#
# One proof that the value is right comes with it. The call keeps this proof while it is open, unless it had an answer before.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./opens.bend as Op
import ./supply.bend as Su
import ./atoms.bend as At
import ./tables.bend as Tb
import ./traces.bend as Tc
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./stops.bend as St
import ./release_run.bend as Rn
import ./blocks.bend as Bl
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./talk_steps.bend as Ts
import ./talk_says.bend as Sa
import ./rows.bend as R
import ./row_start.bend as Rw
import ./row_cut.bend as Rc
import ./line.bend as Ln
import ./arrive.bend as Ar
import ./block_link.bend as Bk
import ./wide.bend as Wi
import ./born.bend as Bn
import ./aside.bend as As
import ./room.bend as Rm
import ./rekey.bend as Rk
import ./says_law.bend as Sl
import ./step.bend as Sp
import ../../../../Shared/proofs/tree.bend as Tp
import ./lag.bend as La
import ./lag_key.bend as Lk
import ./unkey.bend as Uk
import ./says_block.bend as Sb
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/taut.bend as Tt
import ../../partner.bend as Pa
import ./keys.bend as Ks
import ./gets.bend as Ge
import ./direct.bend as Dc
import ./sees.bend as Se
import ./sees_value.bend as Sv
import ./talk_value.bend as Tv
import ./talk_over.bend as To
import ./talk_rows.bend as Rt
import ./free.bend as Fr
import ./close.bend as Cs
import ./over.bend as Ov
import ./ends.bend as Es
import ./ended.bend as Ed
import ./evict.bend as Ec
import ./says_evict.bend as Sv0
import ./call_over.bend as Co
import ./rest_use.bend as Us

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# The number is free or not
# -------------------------

def tidy.turn(m: Maybe<&2, L.Call>, +n: L.Link, +c: U32, +hx: {I.call(n, c) == m : Maybe<&2, L.Call>}) -> Tc.Turn(n, Fr.tidied(m, n, c), Nil{}, Nil{}):
  match m:
    case None{}:
      Tc.turn.same(n)
    case Some{L.Call{+node, +w1, +t0, +under, +root, True{}, +runs, +ans, +parts, +away}}:
      Tc.turn.same(n)
    case Some{L.Call{+node, +w1, +t0, +under, +root, False{}, L.Runs.none{}, +ans, +parts, +away}}:
      Tc.turn.out(n, c, L.Call{node, w1, t0, under, root, False{}, L.Runs.none{}, ans, parts, away}, hx, {==}, {==})
    case Some{L.Call{+node, +w1, +t0, +under, +root, False{}, L.Runs.new{+w}, +ans, +parts, +away}}:
      Tc.turn.same(n)
    case Some{L.Call{+node, +w1, +t0, +under, +root, False{}, L.Runs.at{+w}, +ans, +parts, +away}}:
      Tc.turn.same(n)
    case Some{L.Call{+node, +w1, +t0, +under, +root, False{}, L.Runs.stop{+w}, +ans, +parts, +away}}:
      Tc.turn.same(n)

def val.at(-l: L.Link, -m: L.Link, -cut: L.Us(), -done: L.Us(), -k: U32, h: Tc.Turn.at(l, m, cut, done, k)) -> Tc.Few(Tc.Val, Tc.val(m, k), Tc.val(l, k)):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, v}}}:
      v

def turn.val(+l: L.Link, +m: L.Link, +cut: L.Us(), +done: L.Us(), +k: U32, t: Tc.Turn(l, m, cut, done)) -> Tc.Few(Tc.Val, Tc.val(m, k), Tc.val(l, k)):
  val.at(l, m, cut, done, k, Ev.out(j => Tc.Turn.at(l, m, cut, done, j), Ov.turn.every(l, m, cut, done, t), k))

# The answer
# ----------

def put.val(+k: L.Link, +c: U32, +y: L.Call) -> {Tc.val(L.Link.put(k, c, y), c) == Tc.Call.val(y) : Maybe<&2, Tc.Val>}:
  Tc.ask.at(Tc.Val, L.Link.put(k, c, y), c, y, Tc.Call.val, St.call.put(k, c, y))

def use.if(m: Maybe<&2, L.Shape>, l: L.Link, -n: U32) -> {L.Link.calls(L.Link.use.of(m, l, n)) == L.Link.calls(l) : L.Dict(L.Call)}:
  match m l:
    case None{} _:
      {==}
    case Some{+y} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def far.calls(+l: L.Link, +w: L.Who, +c: U32) -> {L.Link.calls(L.Link.far(l, w, c)) == L.Link.calls(l) : L.Dict(L.Call)}:
  At.set.calls(l, w, L.Side.with_near(L.Link.side(l, w), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(l, w)), c)))

# the answer is new
def Due(+y: L.Call) -> Bool:
  L.Call.is_open(y) && L.Answer.is_none(L.Call.answer(y))

def answered(+k: L.Link, +c: U32, +y: L.Call, +n1: U32) -> L.Link:
  L.Link.answer.if(True{}, k, c, y, L.Answer.value{n1})

def answered.val(+k: L.Link, +c: U32, +y: L.Call, +n1: U32) -> {Tc.val(answered(k, c, y, n1), c) == Tc.Call.val(L.Call.with_answer(y, L.Answer.value{n1})) : Maybe<&2, Tc.Val>}:
  +z = {L.Call.with_answer(y, L.Answer.value{n1}) : L.Call}
  +p = {L.Link.put(k, c, z) : L.Link}
  +u = {L.Link.use(p, n1) : L.Link}
  +f = {L.Link.far(u, L.Call.from(y), c) : L.Link}
  +e = {Equal.trans(L.Dict(L.Call), L.Link.calls(answered(k, c, y, n1)), L.Link.calls(f), L.Link.calls(p), At.push.calls(f, L.Call.from(y), L.Dict.has(~Unit, L.Side.awaits(L.Link.side(f, L.Call.from(y))), c), L.What.answer{}, c),
    Equal.trans(L.Dict(L.Call), L.Link.calls(f), L.Link.calls(u), L.Link.calls(p), far.calls(u, L.Call.from(y), c), use.if(I.shape(p, n1), p, n1))) : {L.Link.calls(answered(k, c, y, n1)) == L.Link.calls(p) : L.Dict(L.Call)}}
  Equal.trans(Maybe<&2, Tc.Val>, Tc.val(answered(k, c, y, n1), c), Tc.val(p, c), Tc.Call.val(z), Tc.ask.to(Tc.Val, p, answered(k, c, y, n1), c, Tc.Call.val, e), put.val(k, c, z))

def Node(m: Maybe<&2, Tc.Opn>, -n: U32) -> Data:
  match m:
    case Some{Tc.Opn{node, _, _, _, _}}:
      {node == n : U32}
    case None{}:
      Unit

def node.few(o: Maybe<&2, Tc.Opn>, -a: Maybe<&2, Tc.Opn>, -n: U32, f: Tc.Few(Tc.Opn, o, a), h: Node(a, n)) -> Node(o, n):
  match o:
    case Some{Tc.Opn{+node, +w, +t, +u, +r}}:
      %f : Node(_, n)
      h
    case None{}:
      Unit{}

def Has.node(h: Tc.Has) -> U32:
  match h:
    case Tc.Has{n, _, _}:
      n

def node.has(m: Maybe<&2, L.Call>, -n: U32, -w: L.Who, -r: Maybe<&2, U32>, h: {I.by(L.Call, Tc.Has, m, Tc.Call.has) == Some{Tc.Has{n, w, r}} : Maybe<&2, Tc.Has>}) -> Node(I.by(L.Call, Tc.Opn, m, Tc.Call.opn), n):
  match m:
    case None{}:
      Unit{}
    case Some{L.Call{_, _, _, _, _, False{}, _, _, _, _}}:
      Unit{}
    case Some{L.Call{+a, _, _, _, +s, True{}, L.Runs.at{+v}, _, _, _}}:
      Equal.cong(Tc.Has, U32, z => Has.node(z), Tc.Has{a, v, s}, Tc.Has{n, w, r}, K.some.inj(Tc.Has, Tc.Has{a, v, s}, Tc.Has{n, w, r}, h))
    case Some{L.Call{+a, _, _, _, +s, True{}, L.Runs.stop{+v}, _, _, _}}:
      Equal.cong(Tc.Has, U32, z => Has.node(z), Tc.Has{a, v, s}, Tc.Has{n, w, r}, K.some.inj(Tc.Has, Tc.Has{a, v, s}, Tc.Has{n, w, r}, h))
    case Some{L.Call{+a, _, _, _, _, True{}, L.Runs.new{_}, _, _, _}}:
      K.none.some(Tc.Has, {a == n : U32}, Tc.Has{n, w, r}, h)
    case Some{L.Call{+a, _, _, _, _, True{}, L.Runs.none{}, _, _, _}}:
      K.none.some(Tc.Has, {a == n : U32}, Tc.Has{n, w, r}, h)

# b: whether the answer is new. The value of c after it
def Vals(b: Bool, -v: Maybe<&2, Tc.Val>, -a: Maybe<&2, Tc.Val>, -n: U32, -n1: U32) -> Data:
  match b:
    case True{}:
      {v == Some{Tc.Val{n, n1}} : Maybe<&2, Tc.Val>}
    case False{}:
      {v == a : Maybe<&2, Tc.Val>}

def due(m: Maybe<&2, L.Call>) -> Bool:
  Due(St.read(m))

def new.val(+k: L.Link, +c: U32, +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +parts: L.Marks(), +away: L.Marks(), +n: U32, +n1: U32, h: {node == n : U32}) -> {Tc.val(answered(k, c, L.Call{node, w1, t0, under, root, True{}, runs, L.Answer.none{}, parts, away}, n1), c) == Some{Tc.Val{n, n1}} : Maybe<&2, Tc.Val>}:
  Equal.trans(Maybe<&2, Tc.Val>, Tc.val(answered(k, c, L.Call{node, w1, t0, under, root, True{}, runs, L.Answer.none{}, parts, away}, n1), c), Some{Tc.Val{node, n1}}, Some{Tc.Val{n, n1}}, answered.val(k, c, L.Call{node, w1, t0, under, root, True{}, runs, L.Answer.none{}, parts, away}, n1), Equal.cong(U32, Maybe<&2, Tc.Val>, z => Some{Tc.Val{z, n1}}, node, n, h))

def answer.val(m: Maybe<&2, L.Call>, +k: L.Link, +c: U32, +n: U32, +n1: U32, +hx: {I.call(k, c) == m : Maybe<&2, L.Call>}, hn: Node(I.by(L.Call, Tc.Opn, m, Tc.Call.opn), n)) -> Vals(due(m), Tc.val(L.Link.answer.if(due(m), k, c, St.read(m), L.Answer.value{n1}), c), Tc.val(k, c), n, n1):
  match m:
    case None{}:
      {==}
    case Some{L.Call{+node, +w1, +t0, +under, +root, False{}, +runs, +ans, +parts, +away}}:
      {==}
    case Some{L.Call{+node, +w1, +t0, +under, +root, True{}, +runs, L.Answer.value{+v}, +parts, +away}}:
      {==}
    case Some{L.Call{+node, +w1, +t0, +under, +root, True{}, +runs, L.Answer.local{}, +parts, +away}}:
      {==}
    case Some{L.Call{+node, +w1, +t0, +under, +root, True{}, +runs, L.Answer.none{}, +parts, +away}}:
      new.val(k, c, node, w1, t0, under, root, runs, parts, away, n, n1, hn)

# All of it
# ---------

# after the end. b: whether the answer is new
def Last(b: Bool, m: L.Link, -l: L.Link, +c: U32, -n: U32, -n1: U32) -> Data:
  match b:
    case True{}:
      Tc.Few(Tc.Val, Tc.val(m, c), Some{Tc.Val{n, n1}})
    case False{}:
      Tc.Few(Tc.Val, Tc.val(m, c), Tc.val(l, c))

def last.of(b: Bool, -l: L.Link, -k: L.Link, -x: L.Link, +m: L.Link, +c: U32, -n: U32, -n1: U32, a: Tc.Few(Tc.Val, Tc.val(k, c), Tc.val(l, c)), v: Vals(b, Tc.val(x, c), Tc.val(k, c), n, n1), d: Tc.Few(Tc.Val, Tc.val(m, c), Tc.val(x, c))) -> Last(b, m, l, c, n, n1):
  match b:
    case True{}:
      %v : Tc.Few(Tc.Val, Tc.val(m, c), _)
      d
    case False{}:
      Tc.few.then(Tc.Val, Tc.val(m, c), Tc.val(k, c), Tc.val(l, c), (%v : Tc.Few(Tc.Val, Tc.val(m, c), _); d), a)

# the link where the call is over, and has no answer from that
def gone.of(m: Maybe<&2, L.Call>, +l: L.Link, +c: U32) -> L.Link:
  Ov.over.of(St.read(m), l, c)

def gone.turn(m: Maybe<&2, L.Call>, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +c: U32, -n: U32, -w: L.Who, -r: Maybe<&2, U32>, +hx: {I.call(l, c) == m : Maybe<&2, L.Call>}, hc: {I.by(L.Call, Tc.Has, m, Tc.Call.has) == Some{Tc.Has{n, w, r}} : Maybe<&2, Tc.Has>},
  hq: Co.Quiet(l, w), f: Sp.Stood(l, d, g, h)) -> Tc.Turn(l, gone.of(m, l, c), Co.cut.of(m), [c]):
  match m:
    case Some{L.Call{+node, +w1, +t0, +under, +root, +is_open, L.Runs.at{+w0}, +ans, +parts, +away}}:
      +x = {L.Call{node, w1, t0, under, root, is_open, L.Runs.at{w0}, ans, parts, away} : L.Call}
      +q1 = {Fr.with(Ov.barred(Sv0.q0(d, g, h), c), [c], Nil{}, Nil{}, Nil{}) : St.Mid}
      Fr.then.turn(l, Ov.over.of(x, l, c), q1, Nil{}, 0n, 0n, Co.cut.of(Some{x}), [c], Ov.over.is(l, Ov.over.of(x, l, c), q1, 0n, Co.cut.of(Some{x}), c, Ov.over.at(l, Sv0.q0(d, g, h), c, Nil{}, node, w1, t0, under, root, is_open, w0, ans, parts, away, 0n, hx,
        Co.quiet.mid(I.s.runs(l, w0), Bool.not(L.Us.are(I.Wait.names(L.Side.wait(L.Link.side(l, w0))))), (%Equal.sym(L.Who, w0, w, Co.who.of(node, w0, root, n, w, r, hc)) : Co.Quiet(l, _); hq)), f)))
    case Some{L.Call{+node, +w1, +t0, +under, +root, +is_open, L.Runs.stop{+w0}, +ans, +parts, +away}}:
      +x = {L.Call{node, w1, t0, under, root, is_open, L.Runs.stop{w0}, ans, parts, away} : L.Call}
      +q1 = {Fr.with(Ov.barred(Sv0.q0(d, g, h), c), [c], Nil{}, Nil{}, Nil{}) : St.Mid}
      Fr.then.turn(l, Ov.over.of(x, l, c), q1, Nil{}, 0n, 0n, Co.cut.of(Some{x}), [c], Ov.over.is(l, Ov.over.of(x, l, c), q1, 0n, Co.cut.of(Some{x}), c, Ov.over.stop(l, Sv0.q0(d, g, h), c, Nil{}, node, w1, t0, under, root, is_open, w0, ans, parts, away, 0n, hx,
        Co.quiet.mid(I.s.runs(l, w0), Bool.not(L.Us.are(I.Wait.names(L.Side.wait(L.Link.side(l, w0))))), (%Equal.sym(L.Who, w0, w, Co.who.of(node, w0, root, n, w, r, hc)) : Co.Quiet(l, _); hq)), f)))
    case Some{L.Call{+node, +w1, +t0, +under, +root, +is_open, L.Runs.new{+w0}, +ans, +parts, +away}}:
      +x = {L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w0}, ans, parts, away} : L.Call}
      K.none.some(Tc.Has, Tc.Turn(l, Ov.over.of(x, l, c), Co.cut.of(Some{x}), [c]), Tc.Has{n, w, r}, hc)
    case Some{L.Call{+node, +w1, +t0, +under, +root, +is_open, L.Runs.none{}, +ans, +parts, +away}}:
      +x = {L.Call{node, w1, t0, under, root, is_open, L.Runs.none{}, ans, parts, away} : L.Call}
      K.none.some(Tc.Has, Tc.Turn(l, Ov.over.of(x, l, c), Co.cut.of(Some{x}), [c]), Tc.Has{n, w, r}, hc)
    case None{}:
      K.none.some(Tc.Has, Tc.Turn(l, gone.of(None{}, l, c), Co.cut.of(None{}), [c]), Tc.Has{n, w, r}, hc)

def turn.few(+l: L.Link, +m: L.Link, +cut: L.Us(), +done: L.Us(), +k: U32, t: Tc.Turn(l, m, cut, done)) -> Tc.Few(Tc.Opn, Tc.opn(m, k), Tc.opn(l, k)):
  %Equal.sym(Maybe<&2, Tc.Opn>, Tc.opn(m, k), Tb.pick(Tc.Opn, I.has(cut, k), None{}, Tc.opn(l, k)), Ov.turn.opn(l, m, cut, done, k, Ev.out(j => Tc.Turn.at(l, m, cut, done, j), Ov.turn.every(l, m, cut, done, t), k))) : Tc.Few(Tc.Opn, _, Tc.opn(l, k))
  Co.few.pick(I.has(cut, k), Tc.opn(l, k), Tc.opn(l, k), {==})

def is.due(+l: L.Link, +c: U32) -> Bool:
  due(I.call(L.Link.over(l, c), c))

def last(+l: L.Link, +c: U32, +n: U32, +w: L.Who, +r: Maybe<&2, U32>, +n1: U32, +cut: L.Us(), +hc: {Tc.has(l, c) == Some{Tc.Has{n, w, r}} : Maybe<&2, Tc.Has>}, +t: Tc.Turn(l, L.Link.over(l, c), cut, [c])) -> Last(is.due(l, c), L.Link.ended(l, c, L.Answer.value{n1}), l, c, n, n1):
  +k = {L.Link.over(l, c) : L.Link}
  +x = {L.Link.answer(k, c, L.Answer.value{n1}) : L.Link}
  last.of(is.due(l, c), l, k, x, L.Link.tidy(x, c), c, n, n1, turn.val(l, k, cut, [c], c, t), answer.val(I.call(k, c), k, c, n, n1, {==}, node.few(Tc.opn(k, c), Tc.opn(l, c), n, turn.few(l, k, cut, [c], c, t), node.has(I.call(l, c), n, w, r, hc))),
    turn.val(x, L.Link.tidy(x, c), Nil{}, Nil{}, c, tidy.turn(I.call(x, c), x, c, {==})))

# The tokens
# ----------

type Tq is Data:
  Tq{l: L.Link, m: L.Link, cut: L.Us(), c: U32}

def ok.know(q: Tq) -> Data:
  match q:
    case Tq{l, m, cut, +c}:
      Sv.Turns(l, m, cut, [c])

def ok.goal(q: Tq, +k: U32) -> Data:
  match q:
    case Tq{l, m, _, +c}:
      Tk.Ok.at(I.has([c], k), I.has(Nil{}, k), l, m, k)

def ok.at(b: Bool, -l: L.Link, -m: L.Link, -k: U32, a: Tc.Gone(Tc.Has, b, Tc.new(m, k), Tc.new(l, k)), v: Tc.Less(Tc.Val, b, Tc.val(m, k), Tc.val(l, k))) -> Tk.Ok.at(b, False{}, l, m, k):
  match b:
    case True{}:
      Unit{}
    case False{}:
      Tuple{a, v}

def ok.on(-l: L.Link, -m: L.Link, -cut: L.Us(), +c: U32, +k: U32, h: Tc.Turn.on(True{}, l, m, cut, [c], k)) -> Tk.Ok.at(I.has([c], k), False{}, l, m, k):
  match h:
    case Tuple{_, Tuple{_, Tuple{a, v}}}:
      ok.at(I.has([c], k), l, m, k, a, v)

def ok.each(+q: Tq, +h: ok.know(q), +k: U32) -> ok.goal(q, k):
  match q:
    case Tq{+l, +m, +cut, +c}:
      ok.on(l, m, cut, c, k, Ev.out(j => Tc.Turn.on(True{}, l, m, cut, [c], j), h, k))

def ok(+l: L.Link, +m: L.Link, +cut: L.Us(), +c: U32, t: Tv.Turned(l, m, cut, [c])) -> Tk.Ok(l, m, Nil{}, [c]):
  Ev.in(~Tq, ~ok.know, ~ok.goal, ~ok.each, Tq{l, m, cut, c}, Tv.turned(l, m, cut, [c], t))

def new.none(b: Bool, -m: Maybe<&2, Tc.Has>, -a: Maybe<&2, Tc.Has>, e: So(b), h: Tc.Gone(Tc.Has, b, m, a)) -> {m == None{} : Maybe<&2, Tc.Has>}:
  match b:
    case True{}:
      h
    case False{}:
      K.ff({m == None{} : Maybe<&2, Tc.Has>}, e)

def new.on(-l: L.Link, -m: L.Link, -cut: L.Us(), +c: U32, h: Tc.Turn.on(True{}, l, m, cut, [c], c)) -> {Tc.new(m, c) == None{} : Maybe<&2, Tc.Has>}:
  match h:
    case Tuple{_, Tuple{_, Tuple{a, _}}}:
      new.none(I.has([c], c), Tc.new(m, c), Tc.new(l, c), Fr.has.first(c, False{}), a)

def new.gone(+l: L.Link, +m: L.Link, +cut: L.Us(), +c: U32, t: Tv.Turned(l, m, cut, [c])) -> {Tc.new(m, c) == None{} : Maybe<&2, Tc.Has>}:
  new.on(l, m, cut, c, Ev.out(j => Tc.Turn.on(True{}, l, m, cut, [c], j), Tv.turned(l, m, cut, [c], t), c))

# nothing is new
def same.know(q: Tq) -> Data:
  match q:
    case Tq{+l, +m, _, +c}:
      K.P2(Tk.Ok(l, m, Nil{}, [c]), K.P2({Tc.new(m, c) == None{} : Maybe<&2, Tc.Has>}, Tc.Few(Tc.Val, Tc.val(m, c), Tc.val(l, c))))

def same.goal(q: Tq, +k: U32) -> Data:
  match q:
    case Tq{l, m, _, _}:
      Tk.Ok.at(I.has(Nil{}, k), I.has(Nil{}, k), l, m, k)

def new.few(-m: Maybe<&2, Tc.Has>, -a: Maybe<&2, Tc.Has>, e: {m == None{} : Maybe<&2, Tc.Has>}) -> Tc.Few(Tc.Has, m, a):
  %Equal.sym(Maybe<&2, Tc.Has>, m, None{}, e) : Tc.Few(Tc.Has, _, a)
  Unit{}

def same.at(b: Bool, -l: L.Link, -m: L.Link, +c: U32, +k: U32, e: {U32.is_eq(c, k) == b : Bool}, h: Tk.Ok.at(b || False{}, False{}, l, m, k), n: {Tc.new(m, c) == None{} : Maybe<&2, Tc.Has>}, v: Tc.Few(Tc.Val, Tc.val(m, c), Tc.val(l, c))) -> Tk.Ok.at(False{}, False{}, l, m, k):
  match b:
    case True{}:
      %Q.eq.of(c, k, e) : Tk.Ok.at(False{}, False{}, l, m, _)
      Tuple{new.few(Tc.new(m, c), Tc.new(l, c), n), v}
    case False{}:
      h

def same.each(+q: Tq, +hs: same.know(q), +k: U32) -> same.goal(q, k):
  match q hs:
    case Tq{+l, +m, _, +c} Tuple{+a, Tuple{+n, +v}}:
      same.at(U32.is_eq(c, k), l, m, c, k, {==}, Ev.out(j => Tk.Ok.at(I.has([c], j), I.has(Nil{}, j), l, m, j), a, k), n, v)

def tokens.if(b: Bool, +r: Ro.Run, +l: L.Link, +m: L.Link, +d: I.Items(), +cut: L.Us(), +c: U32, +n: U32, +n1: U32, +t: Tv.Turned(l, m, cut, [c]), h: Last(b, m, l, c, n, n1), k: Tk.Gives(r, Ro.Item.offer(I.item(d, n)), Ro.Item.value(I.item(d, n1))), tk: Tk.Tokens(r, l, d)) -> Tk.Tokens(r, m, d):
  match b:
    case True{}:
      Tk.add(r, l, m, d, c, ok(l, m, cut, c, t), Tuple{Tk.new.few(Tc.new(m, c), None{}, r, d, new.few(Tc.new(m, c), None{}, new.gone(l, m, cut, c, t)), Unit{}), Tk.val.few(Tc.val(m, c), Some{Tc.Val{n, n1}}, r, d, h, k)}, tk)
    case False{}:
      Tk.move(r, l, m, d, Ev.in(~Tq, ~same.know, ~same.goal, ~same.each, Tq{l, m, cut, c}, Tuple{ok(l, m, cut, c, t), Tuple{new.gone(l, m, cut, c, t), h}}), tk)

# LAW: the call c is over with the value of the node n1, that is right
def tokens(+r: Ro.Run, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +c: U32, +n: U32, +w: L.Who, +s: Maybe<&2, U32>, +n1: U32, +hc: {Tc.has(l, c) == Some{Tc.Has{n, w, s}} : Maybe<&2, Tc.Has>}, +hq: Co.Quiet(l, w), +f: Sp.Stood(l, d, g, h), +t: Tv.Turned(l, L.Link.ended(l, c, L.Answer.value{n1}), Co.cut.of(I.call(l, c)), [c]),
  k: Tk.Gives(r, Ro.Item.offer(I.item(d, n)), Ro.Item.value(I.item(d, n1))), tk: Tk.Tokens(r, l, d)) -> Tk.Tokens(r, L.Link.ended(l, c, L.Answer.value{n1}), d):
  tokens.if(is.due(l, c), r, l, L.Link.ended(l, c, L.Answer.value{n1}), d, Co.cut.of(I.call(l, c)), c, n, n1, t, last(l, c, n, w, s, n1, Co.cut.of(I.call(l, c)), hc, gone.turn(I.call(l, c), l, d, g, h, c, n, w, s, {==}, hc, hq, f)), k, tk)
