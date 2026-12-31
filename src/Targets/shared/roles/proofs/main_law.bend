# A main is right in the low language
# ===================================
#
# LEMMA offers: Main.law of steps.bend, from what a step of a main owes (Main.step.law), from what its program is (Main.built.law), and from the end of
# the turns of a session that has a trace (Turns.law). As in work_law.bend the laws come n times for each n. The run is over in the end since each step
# makes Far larger, and Far has a bound then (main_count.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Session/impl.bend as Sn
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../target.bend as T
import ../../../Pair/role.bend as Ro
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ../../../Wasm/tuning.bend as Tune
import ../cut.bend as Cu
import ../slots.bend as Sl
import ./talk_held.bend as Th
import ./role_fine.bend as Rf
import ./paged.bend as Pd
import ./state.bend as Sa
import ./steps.bend as Sp
import ./role_answers.bend as An
import ./main_count.bend as Mc
import ./work_law.bend as Wl

def Bs() -> Data:
  List<&2, T.Bytes()>

def Ws() -> Data:
  List<&2, Sa.Row>

def Len(xs: Bs()) -> Nat:
  List.length(&2, T.Bytes(), xs)

# Where the run is
# ----------------

# the place of a main between two steps, and its talk when it ran before
def Known(+t: Ro.Talk, +o: Sa.Place, +s: Sa.Rest, +ws: Ws(), +run: Ro.Run) -> Data:
  K.P2(Sa.Rest.is_at(s, run, o, ws), Gc.Alt({s == Sa.Rest.new{} : Sa.Rest}, Sa.Main.talk(t, s, o, ws)))

def known.at(+t: Ro.Talk, +o: Sa.Place, +s: Sa.Rest, +ws: Ws(), +run: Ro.Run, h: Known(t, o, s, ws, run)) -> Sa.Rest.is_at(s, run, o, ws):
  (a, _) = h
  a

def rests.known(r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +o: Sa.Place, +s: Sa.Rest, +ws: Ws(), +h: Ss.Here, a: Sa.Main.rests(r, run, t, o, s, ws, h)) -> Known(t, o, s, ws, run):
  match r a:
    case Sa.Role{_, _, _, _, _, _} Tuple{b, Tuple{c, _}}: (c, Inr{b})

def known.of(+r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +o: Sa.Place, +s: Sa.Rest, +ws: Ws(), +st: Nt.State, a: Sp.Main.before(~Tune.layout(), r, run, t, o, s, ws, st)) -> Known(t, o, s, ws, run):
  match a:
    case Inl{Tuple{_, Tuple{+e, b}}}: ((%Equal.sym(Sa.Rest, s, Sa.Rest.new{}, e) : Sa.Rest.is_at(_, run, o, ws); b), Inl{e})
    case Inr{Tuple{+h, Tuple{_, Tuple{_, b}}}}: rests.known(r, run, t, o, s, ws, h, b)

# the turns so far had their responses
def turns.len(t: Nat, +n: Nat, +bs: List<&2, Fl.Block>, +k0: Maybe<&2, Fl.Val>, +i0: T.Bytes(), rs: Bs(), +us: Bs(), asked: Bs(), +k: Maybe<&2, Fl.Val>, +j: T.Bytes(), h: Sa.Turns.at(t, n, bs, k0, i0, rs, us, asked, k, j)) -> {Len(rs) == Nat.add(t, Len(us)) : Nat}:
  match t rs asked h:
    case 0n +vs Nil{} Tuple{_, Tuple{_, e}}: Equal.cong(Bs(), Nat, l => Len(l), vs, us, e)
    case 0n +vs Con{_, _} e: Empty.absurd({Len(vs) == Len(us) : Nat}, e)
    case 1n++m Con{+r, +rest} Con{+a, +more} Tuple{+f, Tuple{_, b}}: Equal.cong(Nat, Nat, x => 1n+x, Len(rest), Nat.add(m, Len(us)), turns.len(m, n, bs, Some{f}, r, rest, us, more, k, j, b))
    case 1n++m Nil{} Nil{} e: Empty.absurd({0n == 1n+Nat.add(m, Len(us)) : Nat}, e)
    case 1n++m Nil{} Con{_, _} e: Empty.absurd({0n == 1n+Nat.add(m, Len(us)) : Nat}, e)
    case 1n++m Con{+r, +rest} Nil{} e: Empty.absurd({1n+Len(rest) == 1n+Nat.add(m, Len(us)) : Nat}, e)

def turns.le(+t: Nat, +a: Nat, +b: Nat, e: {a == Nat.add(t, b) : Nat}) -> Mc.Le(t, a):
  %Equal.sym(Nat, a, Nat.add(t, b), e) : Mc.Le(t, _)
  K.le.add(t, b)

def Place.turn(o: Sa.Place) -> Nat:
  match o:
    case Sa.Place{t, _, _, _, _, _}: t

def Turns(+rs: Bs()) -> Nat:
  1n+Len(rs)

# the end of each turn, for a due main
def Ends(due: Bool, +deep: Nat, +run: Ro.Run) -> Type:
  match due:
    case True{}: Sp.Turns.end(deep, run)
    case False{}: Unit

def first.turn(+t: Nat, +m: Nat, +k: Maybe<&2, Fl.Val>, +j: T.Bytes(), +us: Bs(), +asked: Bs(), +i: T.Bytes(), +rs: Bs(), e: {Sa.Place{t, m, k, j, us, asked} == Sa.Place{0n, 0n, None{}, i, rs, Nil{}} : Sa.Place}) -> {t == 0n : Nat}:
  Equal.cong(Sa.Place, Nat, x => Place.turn(x), Sa.Place{t, m, k, j, us, asked}, Sa.Place{0n, 0n, None{}, i, rs, Nil{}}, e)

def goes.in(+deep: Nat, +q: Fs.Prog, +y: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +t: Nat, +m: Nat, +k: Maybe<&2, Fl.Val>, +j: T.Bytes(), +us: Bs(), +asked: Bs(), +x: Fl.Step, +kind: Nat, +few: Mc.Le(kind, 5n), h: Sa.Run.at(Ro.Run{q, y, i, rs}, Sa.Place{t, m, k, j, us, asked}, x),
  no: Sp.Turns.end(deep, Ro.Run{q, y, i, rs})) -> Mc.In(Turns(rs), deep, Sp.Far{t, m, kind}):
  (+n, h1) = h
  (+a, h2) = h1
  (_, real) = h2
  (K.le.succ(t, Len(rs), turns.le(t, Len(rs), Len(us), turns.len(t, n, Fs.Prog.blocks(q), None{}, i, rs, us, asked, k, j, a))),
    (Mc.deep.of(m, deep, Fs.Prog.blocks(q), Fl.Step.next{Fs.Turn.start(k, j)}, real, no(t)(n)(us)(asked)(k)(j)(a)), few))

# FACT: the bounds of Far
def far.in(+deep: Nat, +q: Fs.Prog, +y: T.Bytes(), +i: T.Bytes(), +rs: Bs(), o: Sa.Place, s: Sa.Rest, +ws: Ws(), h: Sa.Rest.is_at(s, Ro.Run{q, y, i, rs}, o, ws), no: Sp.Turns.end(deep, Ro.Run{q, y, i, rs})) ->
  Mc.In(Turns(rs), deep, Sp.Rests.far(o, s)):
  match o s h:
    case Sa.Place{+t, +m, +k, +j, +us, +asked} Sa.Rest.new{} Tuple{_, e}:
      %Equal.sym(Nat, t, 0n, first.turn(t, m, k, j, us, asked, i, rs, e)) : Mc.In(Turns(rs), deep, Sp.Far{_, 0n, 0n})
      ({==}, (K.le.of_zero(deep), {==}))
    case Sa.Place{+t, +m, +k, +j, +us, +asked} Sa.Rest.asked{_} Tuple{_, Tuple{+n, Tuple{_, Tuple{+bs, Tuple{_, Tuple{a, _}}}}}}:
      (turns.le(t, Len(rs), Len(us), turns.len(t, n, Fs.Prog.blocks(q), None{}, i, rs, us, bs, k, j, a)), (K.le.of_zero(deep), {==}))
    case Sa.Place{+t, +m, +k, +j, +us, +asked} Sa.Rest.offered{+c} +h1: goes.in(deep, q, y, i, rs, t, m, k, j, us, asked, Ss.Call.step(Fs.Prog.blocks(q), Sa.Call.on(c, Sa.Rows.real(ws))), 1n, {==}, h1, no)
    case Sa.Place{+t, +m, +k, +j, +us, +asked} Sa.Rest.waits{+v} +h1: goes.in(deep, q, y, i, rs, t, m, k, j, us, asked, Ss.Call.step(Fs.Prog.blocks(q), Ss.Give.call(v, Sa.Rows.real(ws))), 4n, {==}, h1, no)

# At the last turn
# ----------------

def add.over(t: Nat, +a: Nat, h: Mc.Le(Nat.add(t, a), t)) -> {a == 0n : Nat}:
  match t:
    case 0n: K.le.zero(a, h)
    case 1n++m: add.over(m, a, h)

def len.none(us: Bs(), e: {Len(us) == 0n : Nat}) -> {us == Nil{} : Bs()}:
  match us:
    case Nil{}: {==}
    case Con{+x, +rest}: K.ff({Con{x, rest} == Nil{} : Bs()}, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 0n), 1n+Len(rest), 0n, e))

def past(-G: Type, +t: Nat, +rs: Bs(), +us: Bs(), +e: {Len(rs) == Nat.add(t, Len(us)) : Nat}, +h: Mc.Le(Turns(rs), t)) -> G:
  K.lt.zero(G, Len(us), (%add.over(t, 1n+Len(us), (%Equal.sym(Nat, Nat.add(t, 1n+Len(us)), 1n+Nat.add(t, Len(us)), K.add.succ(t, Len(us))) : Mc.Le(_, t); %e : Mc.Le(1n+_, t); h)) : {Nat.is_lt(Len(us), _) == True{} : Bool}; K.lt.next(Len(us))))

def over.at(+got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), rest: Bs(), +asked: Bs(), e: {wait == Ro.Wait.response{} : Ro.Wait}, f: {rest == Nil{} : Bs()}) ->
  {Ro.Talk.is_over(Ro.Talk{got, sent, lent, wait, open, work, rest, asked}) == True{} : Bool}:
  %Equal.sym(Ro.Wait, wait, Ro.Wait.response{}, e) : {Ro.Talk.is_over(Ro.Talk{got, sent, lent, _, open, work, rest, asked}) == True{} : Bool}
  %Equal.sym(Bs(), rest, Nil{}, f) : {Ro.Talk.is_over(Ro.Talk{got, sent, lent, Ro.Wait.response{}, open, work, _, asked}) == True{} : Bool}
  {==}

def is_new(s: Sa.Rest) -> Bool:
  match s:
    case Sa.Rest.new{}: True{}
    case _: False{}

def Over(+t: Ro.Talk) -> Data:
  {Ro.Talk.is_over(t) == True{} : Bool}

def run.past(+q: Fs.Prog, +y: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +t: Nat, +m: Nat, +k: Maybe<&2, Fl.Val>, +j: T.Bytes(), +us: Bs(), +asked: Bs(), +x: Fl.Step, -G: Type, h: Sa.Run.at(Ro.Run{q, y, i, rs}, Sa.Place{t, m, k, j, us, asked}, x), +l: Mc.Le(Turns(rs), t)) -> G:
  (+n, h1) = h
  (a, _) = h1
  past(G, t, rs, us, turns.len(t, n, Fs.Prog.blocks(q), None{}, i, rs, us, asked, k, j, a), l)

# FACT: in the last turn the user gives no response any more
def over.of(+q: Fs.Prog, +y: T.Bytes(), +i: T.Bytes(), +rs: Bs(), t: Ro.Talk, o: Sa.Place, s: Sa.Rest, +ws: Ws(), h: Known(t, o, s, ws, Ro.Run{q, y, i, rs}), l: Mc.Le(Turns(rs), Mc.Far.turn(Sp.Rests.far(o, s)))) -> Over(t):
  match t o s h:
    case +t0 Sa.Place{+a, +m, +k, +j, +us, +asked} Sa.Rest.new{} Tuple{Tuple{_, e}, _}:
      K.ff(Over(t0), (%first.turn(a, m, k, j, us, asked, i, rs, e) : Mc.Le(Turns(rs), _); l))
    case +t0 Sa.Place{+a, +m, +k, +j, +us, +asked} Sa.Rest.offered{+c} Tuple{b, _}: run.past(q, y, i, rs, a, m, k, j, us, asked, Ss.Call.step(Fs.Prog.blocks(q), Sa.Call.on(c, Sa.Rows.real(ws))), Over(t0), b, l)
    case +t0 Sa.Place{+a, +m, +k, +j, +us, +asked} Sa.Rest.waits{+v} Tuple{b, _}: run.past(q, y, i, rs, a, m, k, j, us, asked, Ss.Call.step(Fs.Prog.blocks(q), Ss.Give.call(v, Sa.Rows.real(ws))), Over(t0), b, l)
    case +t0 Sa.Place{+a, +m, +k, +j, +us, +asked} Sa.Rest.asked{+f} Tuple{_, Inl{e}}: K.ff(Over(t0), Equal.cong(Sa.Rest, Bool, x => is_new(x), Sa.Rest.asked{f}, Sa.Rest.new{}, e))
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +had} Sa.Place{+a, +m, +k, +j, +us, +asked} Sa.Rest.asked{+f} Tuple{Tuple{_, Tuple{+n, Tuple{_, Tuple{+bs, Tuple{_, Tuple{b, _}}}}}}, Inr{Tuple{e1, Tuple{_, e2}}}}:
      over.at(got, sent, lent, wait, open, work, rest, had, e2, Equal.trans(Bs(), rest, us, Nil{}, e1, len.none(us, add.over(a, Len(us),
        (%turns.len(a, n, Fs.Prog.blocks(q), None{}, i, rs, us, bs, k, j, b) : Mc.Le(_, a); l)))))

# The laws, n times
# -----------------

def Law(~bound: Sp.Bounds(~Tune.limits()), ~steps: Sa.Role -> Ro.Run -> Nat -> Nat -> Nat, ~most: Sa.Role -> Nat) -> Type:
  Sp.Main.step.law(~Tune.layout(), ~Tune.limits(), ~bound, ~steps, ~most)

def Many(~bound: Sp.Bounds(~Tune.limits()), ~steps: Sa.Role -> Ro.Run -> Nat -> Nat -> Nat, ~most: Sa.Role -> Nat, n: Nat) -> Type:
  match n:
    case 0n: Unit
    case 1n+m: Law(~bound, ~steps, ~most) & Many(~bound, ~steps, ~most, m)

def Turned(~bound: Sp.Bounds(~Tune.limits()), n: Nat) -> Type:
  match n:
    case 0n: Unit
    case 1n+m: Sp.Turns.law(~Tune.limits(), ~bound) & Turned(~bound, m)

def Each(due: Bool, +deep: Nat, +run: Ro.Run, n: Nat) -> Type:
  match n:
    case 0n: Unit
    case 1n+m: Ends(due, deep, run) & Each(due, deep, run, m)

def each.none(n: Nat, +run: Ro.Run) -> Each(False{}, 0n, run, n):
  match n:
    case 0n: Unit{}
    case 1n+m: (Unit{}, each.none(m, run))

def each.of(~bound: Sp.Bounds(~Tune.limits()), n: Nat, h: Turned(~bound, n), +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +good: Sp.Run.good(~Tune.limits(), Ro.Run{q, p, i, rs}), +ns: List<&2, Nat>, +tr: Sn.Session.Trace,
  +g: {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) -> Each(True{}, bound(q, p, i, rs, good, ns, tr, g), Ro.Run{q, p, i, rs}, n):
  match n h:
    case 0n _: Unit{}
    case 1n+m Tuple{a, b}: (a(q)(p)(i)(rs)(good)(ns)(tr)(g), each.of(~bound, m, b, q, p, i, rs, good, ns, tr, g))

# The count
# ---------

def Count(due: Bool, +turns: Nat, +deep: Nat, +n: Nat, +a: Sp.Far) -> Data:
  match due:
    case True{}: Mc.Le(Mc.Left(turns, deep, a), n)
    case False{}: Unit

def count.next(due: Bool, +deep: Nat, +n: Nat, +q: Fs.Prog, +y: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +a: Sp.Far, +o: Sa.Place, +s: Sa.Rest, +ws: Ws(), +l: Sp.Far.less(a, Sp.Rests.far(o, s)), h: Sa.Rest.is_at(s, Ro.Run{q, y, i, rs}, o, ws),
  no: Ends(due, deep, Ro.Run{q, y, i, rs}), c: Count(due, Turns(rs), deep, 1n+n, a)) -> Count(due, Turns(rs), deep, n, Sp.Rests.far(o, s)):
  match due:
    case True{}:
      K.le.trans(1n+Mc.Left(Turns(rs), deep, Sp.Rests.far(o, s)), Mc.Left(Turns(rs), deep, a), 1n+n, Mc.less(Turns(rs), deep, a, Sp.Rests.far(o, s), l, far.in(deep, q, y, i, rs, o, s, ws, h, no)), c)
    case False{}: Unit{}

def count.over(due: Bool, +deep: Nat, +fuel: Nat, +long: Nat, +top: Nat, +q: Fs.Prog, +y: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +t: Ro.Talk, +o: Sa.Place, +s: Sa.Rest, +ws: Ws(), h: Known(t, o, s, ws, Ro.Run{q, y, i, rs}), c: Count(due, Turns(rs), deep, 0n, Sp.Rests.far(o, s))) ->
  {(Bool.not(True{}) || Bool.not(Ro.Due.is_due(Ro.Due{due, fuel, long, top})) || Ro.Talk.is_over(t)) == True{} : Bool}:
  match due:
    case False{}: {==}
    case True{}: over.of(q, y, i, rs, t, o, s, ws, h, Mc.none(Turns(rs), deep, Sp.Rests.far(o, s), c))

# The fuel
# --------

def Sum(~steps: Sa.Role -> Ro.Run -> Nat -> Nat -> Nat, +r: Sa.Role, +run: Ro.Run, +z: Nat, n: Nat) -> Nat:
  match n:
    case 0n: steps(r)(run)(z)(0n)
    case 1n+(+m): Nat.add(steps(r)(run)(z)(1n+m), Sum(~steps, r, run, z, m))

def sum.or(~steps: Sa.Role -> Ro.Run -> Nat -> Nat -> Nat, +r: Sa.Role, +run: Ro.Run, +z: Nat, +m: Nat, +k: Nat, b: Bool, +e: {Nat.is_le(k, m) == b : Bool}, +l: {Nat.is_le(k, 1n+m) == True{} : Bool},
  h: {Nat.is_le(k, m) == True{} : Bool} -> {Nat.is_le(steps(r)(run)(z)(k), Sum(~steps, r, run, z, m)) == True{} : Bool}) -> {Nat.is_le(steps(r)(run)(z)(k), Nat.add(steps(r)(run)(z)(1n+m), Sum(~steps, r, run, z, m))) == True{} : Bool}:
  match b:
    case True{}: K.le.trans(steps(r)(run)(z)(k), Sum(~steps, r, run, z, m), Nat.add(steps(r)(run)(z)(1n+m), Sum(~steps, r, run, z, m)), h(e), K.le.right(steps(r)(run)(z)(1n+m), Sum(~steps, r, run, z, m)))
    case False{}:
      %Wl.last.is(k, m, l, e) : {Nat.is_le(steps(r)(run)(z)(_), Nat.add(steps(r)(run)(z)(1n+m), Sum(~steps, r, run, z, m))) == True{} : Bool}
      K.le.add(steps(r)(run)(z)(1n+m), Sum(~steps, r, run, z, m))

def sum.has(~steps: Sa.Role -> Ro.Run -> Nat -> Nat -> Nat, +r: Sa.Role, +run: Ro.Run, +z: Nat, n: Nat, +k: Nat, +l: {Nat.is_le(k, n) == True{} : Bool}) -> {Nat.is_le(steps(r)(run)(z)(k), Sum(~steps, r, run, z, n)) == True{} : Bool}:
  match n:
    case 0n:
      %Equal.sym(Nat, k, 0n, K.le.zero(k, l)) : {Nat.is_le(steps(r)(run)(z)(_), steps(r)(run)(z)(0n)) == True{} : Bool}
      K.le.refl(steps(r)(run)(z)(0n))
    case 1n+(+m): sum.or(~steps, r, run, z, m, k, Nat.is_le(k, m), {==}, l, l2 => sum.has(~steps, r, run, z, m, k, l2))

# whether the fuel and the bytes of a due role are enough
def Pays(~bound: Sp.Bounds(~Tune.limits()), ~steps: Sa.Role -> Ro.Run -> Nat -> Nat -> Nat, ~most: Sa.Role -> Nat, due: Bool, +fuel: Nat, +long: Nat, +top: Nat, +r: Sa.Role, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: Bs()) -> Data:
  match due:
    case False{}: Unit
    case True{}: Gc.And(Gc.Le(most(r), top), Hp.Ex(Sp.Run.good(~Tune.limits(), Ro.Run{q, p, i, rs}), good => Hp.Ex(List<&2, Nat>, ns => Hp.Ex(Sn.Session.Trace, tr => Hp.Ex({Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}, g => Gc.Le(Sum(~steps, r, Ro.Run{q, p, i, rs}, bound(q, p, i, rs, good, ns, tr, g), long), fuel))))))

def paid(~bound: Sp.Bounds(~Tune.limits()), ~steps: Sa.Role -> Ro.Run -> Nat -> Nat -> Nat, ~most: Sa.Role -> Nat, due: Bool, +fuel: Nat, +long: Nat, +top: Nat, +r: Sa.Role, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +size: Nat, +f: Nat,
  h: Pays(~bound, ~steps, ~most, due, fuel, long, top, r, q, p, i, rs), m: Ro.Due.is_met(Ro.Due{due, fuel, long, top}, f, size)) -> Sp.Main.paid(~Tune.limits(), ~bound, ~steps, ~most, Ro.Due{due, fuel, long, top}, r, Ro.Run{q, p, i, rs}, size, f):
  match due h:
    case False{} _: Unit{}
    case True{} Tuple{a, Tuple{+good, Tuple{+ns, Tuple{+tr, Tuple{+g, +l}}}}}:
      +e = {m : {(Nat.is_le(fuel, f) && Nat.is_le(size, long)) == True{} : Bool}}
      +z = {bound(q, p, i, rs, good, ns, tr, g) : Nat}
      (a, (good, (ns, (tr, (g, K.le.trans(steps(r)(Ro.Run{q, p, i, rs})(z)(size), Sum(~steps, r, Ro.Run{q, p, i, rs}, z, long), f, sum.has(~steps, r, Ro.Run{q, p, i, rs}, z, long, size, K.and.r(Nat.is_le(fuel, f), Nat.is_le(size, long), e)),
        K.le.trans(Sum(~steps, r, Ro.Run{q, p, i, rs}, z, long), fuel, f, l, K.and.l(Nat.is_le(fuel, f), Nat.is_le(size, long), e))))))))

# The steps
# ---------

def next.of(+src: Rup.Source, +r: Sa.Role, +run: Ro.Run, +a: Sp.Far, +y: Sa.Cell, +v: Ro.Talk, -g: Sa.Cell -> Type,
  k: @+st: Nt.State -> @+o: Sa.Place -> @+s: Sa.Rest -> @+ws: Ws() -> Sp.Far.less(a, Sp.Rests.far(o, s)) -> Sp.Main.before(~Tune.layout(), r, run, v, o, s, ws, st) -> Th.Mines.right(run, Sa.Rows.mines(ws)) -> g(Sa.Cell{Rup.Source.program(~Tune.layout(), src), st}),
  h: Sp.Main.stays(~Tune.layout(), r, run, Rup.Source.program(~Tune.layout(), src), a)(y)(v)) -> g(y):
  (+st, h1) = h
  (+o, h2) = h1
  (+s, h3) = h2
  (+ws, h4) = h3
  (e, h5) = h4
  (l, h6) = h5
  (b, m) = h6
  %Equal.sym(Sa.Cell, y, Sa.Cell{Rup.Source.program(~Tune.layout(), src), st}, e) : g(_)
  k(st)(o)(s)(ws)(l)(b)(m)

# LEMMA
def goes(~bound: Sp.Bounds(~Tune.limits()), ~steps: Sa.Role -> Ro.Run -> Nat -> Nat -> Nat, ~most: Sa.Role -> Nat, n: Nat, laws: Many(~bound, ~steps, ~most, n), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: Bs(),
  +of: Sp.Main.is_of(~Tune.layout(), ~Tune.limits(), src, max, names, r, Ro.Run{q, p, i, rs}), +open: An.Open(r), +due: Bool, +fuel: Nat, +long: Nat, +top: Nat, +pays: Pays(~bound, ~steps, ~most, due, fuel, long, top, r, q, p, i, rs), +deep: Nat, ends: Each(due, deep, Ro.Run{q, p, i, rs}, n),
  +t: Ro.Talk, +o: Sa.Place, +s: Sa.Rest, +ws: Ws(), +st: Nt.State, +a: Sp.Main.before(~Tune.layout(), r, Ro.Run{q, p, i, rs}, t, o, s, ws, st), mines: Th.Mines.right(Ro.Run{q, p, i, rs}, Sa.Rows.mines(ws)), +c: Count(due, Turns(rs), deep, n, Sp.Rests.far(o, s))) ->
  Sp.Goes(n, Ro.Run{q, p, i, rs}, True{}, Ro.Due{due, fuel, long, top}, names, Sa.Cell{Rup.Source.program(~Tune.layout(), src), st}, t):
  match n laws ends c:
    case 0n _ _ +c0: count.over(due, deep, fuel, long, top, q, p, i, rs, t, o, s, ws, known.of(r, Ro.Run{q, p, i, rs}, t, o, s, ws, st, a), c0)
    case 1n+(+m) Tuple{law1, more} Tuple{end1, ends2} +c1:
      +f => +live => +mapped => +ss => +u => +cs => heard => claims => met => fair => far =>
        +oks = {Pd.Answers(Pd.Live.slot(live)) : List<&2, Bool>}
        +now = {Pd.State.with(st, oks) : Nt.State}
        Wl.pulse.next(Sa.Turn.pulse(Nt.Program.turn(f, Rup.Source.program(~Tune.layout(), src), Ro.Says.bytes(ss), now), Sa.Cell{Rup.Source.program(~Tune.layout(), src), now}), Ro.Run{q, p, i, rs}, True{}, due, fuel, long, top, names, u,
          Sp.Main.stays(~Tune.layout(), r, Ro.Run{q, p, i, rs}, Rup.Source.program(~Tune.layout(), src), Sp.Rests.far(o, s)), y => v => Sp.Goes(m, Ro.Run{q, p, i, rs}, True{}, Ro.Due{due, fuel, long, top}, names, y, v),
          +y => +v => h => next.of(src, r, Ro.Run{q, p, i, rs}, Sp.Rests.far(o, s), y, v, d => Sp.Goes(m, Ro.Run{q, p, i, rs}, True{}, Ro.Due{due, fuel, long, top}, names, d, v),
            +st2 => +o2 => +s2 => +ws2 => +l => +b => g => goes(~bound, ~steps, ~most, m, more, src, max, names, r, q, p, i, rs, of, open, due, fuel, long, top, pays, deep, ends2, v, o2, s2, ws2, st2, b, g,
              count.next(due, deep, m, q, p, i, rs, Sp.Rests.far(o, s), o2, s2, ws2, l, known.at(v, o2, s2, ws2, Ro.Run{q, p, i, rs}, known.of(r, Ro.Run{q, p, i, rs}, v, o2, s2, ws2, st2, b)), end1, c1)), h),
          law1(src)(max)(names)(r)(Ro.Run{q, p, i, rs})(of)(t)(o)(s)(ws)(now)(An.main.any(~Tune.layout(), r, Ro.Run{q, p, i, rs}, t, o, s, ws, st, oks, open, a))(mines)(ss)(u)(cs)(heard)(claims)(Ro.Due{due, fuel, long, top})(f)(paid(~bound, ~steps, ~most, due, fuel, long, top, r, q, p, i, rs, Ro.size(Ro.Says.bytes(ss)), f, pays, met)))

# From the start
# --------------

def Role(+q: Fs.Prog, +src: Rup.Source, +max: Nat) -> Sa.Role:
  Rf.Main.role(~Tune.layout(), ~Tune.limits(), q, src, Gc.Lim.none{}, max)

def Prog(+q: Fs.Prog) -> Fs.Prog:
  Rf.Prog.stubbed(Rf.Flow(~Tune.limits(), q, Cu.End.value{}))

def role.open(+q: Fs.Prog, +src: Rup.Source, +max: Nat) -> An.Open(Role(q, src, max)):
  Wl.fix.open(Prog(q), Sl.Layout.role(Tune.layout()), max)

def role.max(+q: Fs.Prog, +src: Rup.Source, +max: Nat) -> {Ss.Fix.max(Sa.Role.fix(Role(q, src, max))) == max : Nat}:
  Wl.fix.max(Prog(q), Sl.Layout.role(Tune.layout()), max)

def First(+i: T.Bytes(), +rs: Bs()) -> Sa.Place:
  Sa.Place{0n, 0n, None{}, i, rs, Nil{}}

def starts(+src: Rup.Source, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +max: Nat, +oks: List<&2, Bool>, m: Sp.Max.fits(~Tune.layout(), max)) ->
  Sp.Main.before(~Tune.layout(), Role(q, src, max), Ro.Run{q, p, i, rs}, Ro.Talk.new(True{}, rs), First(i, rs), Sa.Rest.new{}, Nil{}, Gc.Start.state(Tune.layout(), max, oks)):
  Inl{((%Equal.sym(Nat, Ss.Fix.max(Sa.Role.fix(Role(q, src, max))), max, role.max(q, src, max)) : Sa.Role.starts(Tune.layout(), _, True{}, Ro.Run{q, p, i, rs}, Ro.Talk.new(True{}, rs), Gc.Start.state(Tune.layout(), max, oks)); ({==}, (oks, ({==}, m)))), ({==}, ({==}, {==})))}

def Built() -> Type:
  Sp.Main.built.law(~Tune.layout(), ~Tune.limits())

# LEMMA
def offers(~bound: Sp.Bounds(~Tune.limits()), ~steps: Sa.Role -> Ro.Run -> Nat -> Nat -> Nat, ~most: Sa.Role -> Nat, laws: @+n: Nat -> Many(~bound, ~steps, ~most, n), laws2: @+n: Nat -> Many(~bound, ~steps, ~most, n), turns: @+n: Nat -> Turned(~bound, n), built: Built(), built2: Built()) -> Sp.Main.law(~Tune.layout(), ~Tune.limits()):
  +src => +q => +p => +good => +made =>
    (+i => +rs => +n => +max => +m => +oks =>
      goes(~bound, ~steps, ~most, n, laws(n), src, max, Wl.Names(q), Role(q, src, max), q, p, i, rs, built(src)(max)(q)(p)(i)(rs)(Wl.good.with(q, p, i, rs, good))(made), role.open(q, src, max),
        False{}, 0n, 0n, 0n, Unit{}, 0n, each.none(n, Ro.Run{q, p, i, rs}), Ro.Talk.new(True{}, rs), First(i, rs), Sa.Rest.new{}, Nil{}, Gc.Start.state(Tune.layout(), max, oks), starts(src, q, p, i, rs, max, oks, m), Unit{}, Unit{}),
     +i => +rs => +ns => +tr => +max => +m => +g =>
      +r = {Role(q, src, max) : Sa.Role}
      +good1 = {Wl.good.with(q, p, i, rs, good) : Sp.Run.good(~Tune.limits(), Ro.Run{q, p, i, rs})}
      +z = {bound(q, p, i, rs, good1, ns, tr, g) : Nat}
      (Mc.Left(Turns(rs), z, Sp.Far{0n, 0n, 0n}), (most(r), +long => (Sum(~steps, r, Ro.Run{q, p, i, rs}, z, long), +n => +oks => +enough =>
        goes(~bound, ~steps, ~most, n, laws2(n), src, max, Wl.Names(q), r, q, p, i, rs, built2(src)(max)(q)(p)(i)(rs)(good1)(made), role.open(q, src, max),
          True{}, Sum(~steps, r, Ro.Run{q, p, i, rs}, z, long), long, most(r), (K.le.refl(most(r)), (good1, (ns, (tr, (g, K.le.refl(Sum(~steps, r, Ro.Run{q, p, i, rs}, z, long))))))), z, each.of(~bound, n, turns(n), q, p, i, rs, good1, ns, tr, g),
          Ro.Talk.new(True{}, rs), First(i, rs), Sa.Rest.new{}, Nil{}, Gc.Start.state(Tune.layout(), max, oks), starts(src, q, p, i, rs, max, oks, m), Unit{}, enough)))))

# In the memory of the targets, since a template that nothing uses is not checked
def offers.here(laws: @+n: Nat -> Many(~Sp.None.bound(), ~Sp.Four, ~Sp.One, n), laws2: @+n: Nat -> Many(~Sp.None.bound(), ~Sp.Four, ~Sp.One, n), turns: @+n: Nat -> Turned(~Sp.None.bound(), n), built: Built(), built2: Built()) ->
  Sp.Main.law(~Tune.layout(), ~Tune.limits()):
  offers(~Sp.None.bound(), ~Sp.Four, ~Sp.One, laws, laws2, turns, built, built2)
