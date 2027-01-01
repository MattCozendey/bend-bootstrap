# The choices that no talk sees
# =============================
#
# The pair wakes a call, looks at the other role, gives up a block, or cleans the nodes. In each case the state stays right for the same talks.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
import ../../../../Shared/proofs/taut.bend as Tt
import ./inv.bend as I
import ./gets.bend as Ge
import ./whole.bend as W
import ./traces.bend as Tc
import ./rest.bend as Re
import ./stops.bend as St
import ./free.bend as Fr
import ./blocks.bend as Bl
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./talk_steps.bend as Ts
import ./release_run.bend as Rn
import ./rows.bend as R
import ./line.bend as Ln
import ./row_start.bend as Rw
import ./supply.bend as Su
import ./still.bend as Si
import ./wake.bend as Wa
import ./near.bend as Nr
import ./rest_word.bend as Lt
import ./message_end.bend as Mz
import ./out_law.bend as Ow
import ./pair_awake.bend as Bo
import ./says_law.bend as Sl
import ./pair_state.bend as Ps
import ./pair_keep.bend as Kp

# The users of the nodes
# ----------------------

# only nodes, their users and the free bodies change
def keep.hush(+d: I.Items(), +l: L.Link, +m: L.Link, +e: {Rn.hush(m) == Rn.hush(l) : Rn.Hush}, w: Rn.Fewer(l, m)) -> Kp.Keep(d, l, m):
  Tuple{Tuple{Ts.others.hush(d, l, m, L.Who.out{}, e), Rw.quiet.hush(l, m, L.Who.out{}, e)}, Tuple{Tuple{Ts.others.hush(d, l, m, L.Who.one{}, e), Rw.quiet.hush(l, m, L.Who.one{}, e)}, w}}

def kept(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +m: L.Link, +k: Rn.Kept(R.Fix.l0(f), m, Rw.base(f), Nil{}, 0n, 0n), h: Ps.Mid(f, a, b)) -> Ps.Mid(Kp.to(f, m), a, b):
  Kp.mid(f, a, b, m, Rn.kept.fine(R.Fix.l0(f), m, Rw.base(f), Nil{}, 0n, 0n, k), keep.hush(R.Fix.d(f), R.Fix.l0(f), m, Rn.kept.hush(R.Fix.l0(f), m, Rw.base(f), Nil{}, 0n, 0n, k), Rn.kept.few(R.Fix.l0(f), m, Rw.base(f), Nil{}, 0n, 0n, k)),
    t => Ln.tokens.calls(R.Fix.r(f), R.Fix.l0(f), m, R.Fix.d(f), Rn.calls.eq(R.Fix.l0(f), m, Rn.kept.hush(R.Fix.l0(f), m, Rw.base(f), Nil{}, 0n, 0n, k)), t), h)

# LAW: the nodes without users go
def clean(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +fl: Kp.Stood(f, R.Fix.l0(f)), h: Ps.Mid(f, a, b)) -> Ps.Mid(Kp.to(f, L.Link.clean(R.Fix.l0(f))), a, b):
  kept(f, a, b, L.Link.clean(R.Fix.l0(f)), Rn.clean(R.Fix.l0(f), Rw.base(f), Nil{}, 0n, 0n, fl), h)

# A call that wakes
# -----------------

def turned(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +m: L.Link, +fl: Kp.Stood(f, R.Fix.l0(f)), +fm: Kp.Stood(f, m), +t: Tc.Turn(R.Fix.l0(f), m, Nil{}, Nil{}), h: Ps.Mid(f, a, b)) -> Ps.Mid(Kp.to(f, m), a, b):
  +l = {R.Fix.l0(f) : L.Link}
  +sl = {Kp.stood.spots(f, l, fl) : W.Spots(y => I.Local(l, R.Fix.d(f), R.Fix.g(f), I.X.none(), y))}
  +sm = {Kp.stood.spots(f, m, fm) : W.Spots(y => I.Local(m, R.Fix.d(f), R.Fix.g(f), I.X.none(), y))}
  Kp.mid(f, a, b, m, fm, Tuple{Tuple{Si.others(l, m, R.Fix.d(f), R.Fix.g(f), I.X.none(), I.X.none(), L.Who.out{}, sl, sm, t), R.quiet.turn(False{}, l, m, Nil{}, Nil{}, L.Who.out{}, t)},
    Tuple{Tuple{Si.others(l, m, R.Fix.d(f), R.Fix.g(f), I.X.none(), I.X.none(), L.Who.one{}, sl, sm, t), R.quiet.turn(False{}, l, m, Nil{}, Nil{}, L.Who.one{}, t)}, R.fewer.calm(l, m, R.turn.calm(False{}, l, m, Nil{}, Nil{}, t))}},
    x => Tk.turn(R.Fix.r(f), l, m, R.Fix.d(f), Nil{}, Nil{}, t, x), h)

# LAW: nobody waits for the open call c any longer
def wake(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +c: U32, +ho: Su.Tr2(I.c.open(R.Fix.l0(f), c)), +fl: Kp.Stood(f, R.Fix.l0(f)), h: Ps.Mid(f, a, b)) -> Ps.Mid(Kp.to(f, L.Link.wake(R.Fix.l0(f), c)), a, b):
  +w = {Wa.wake(R.Fix.l0(f), R.Fix.d(f), R.Fix.g(f), Re.Held{R.Fix.h(f), Nil{}}, c, ho, Kp.stood.spots(f, R.Fix.l0(f), fl), Fr.fine.rest(R.Fix.l0(f), Rw.base(f), Nil{}, 0n, 0n, fl)) :
    Fr.Then(R.Fix.l0(f), L.Link.wake(R.Fix.l0(f), c), Rw.base(f), Nil{}, 0n, 0n, Nil{}, Nil{})}
  turned(f, a, b, L.Link.wake(R.Fix.l0(f), c), fl, Fr.then.fine(R.Fix.l0(f), L.Link.wake(R.Fix.l0(f), c), Rw.base(f), Nil{}, 0n, 0n, Nil{}, Nil{}, w), Fr.then.turn(R.Fix.l0(f), L.Link.wake(R.Fix.l0(f), c), Rw.base(f), Nil{}, 0n, 0n, Nil{}, Nil{}, w), h)

# A look at the other role
# ------------------------

def wants.blur(l: L.Link) -> {Kp.wants(L.Link.side(Nr.blur(l), L.Who.one{})) == Kp.wants(L.Link.side(l, L.Who.one{})) : Kp.Wants}:
  match l:
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, L.Wait.none{}, _, _, _, _, _, _, _, _}, _, _, _, _, _, _, _}:
      {==}
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, L.Wait.user{}, _, _, _, _, _, _, _, _}, _, _, _, _, _, _, _}:
      {==}
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, L.Wait.named{_, _}, _, _, _, _, _, _, _, _}, _, _, _, _, _, _, _}:
      {==}
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, L.Wait.any{}, _, _, _, _, _, _, _, _}, _, _, _, _, _, _, _}:
      {==}

def main.blur(l: L.Link) -> {L.Link.main(Nr.blur(l)) == L.Link.main(l) : Bool}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def looks.one(+l: L.Link, +m: L.Link, e: Nr.Looks(l, m)) -> Kp.One(l, m):
  %wants.blur(m) : {_ == Kp.wants(L.Link.side(l, L.Who.one{})) : Kp.Wants}
  %wants.blur(l) : {Kp.wants(L.Link.side(Nr.blur(m), L.Who.one{})) == _ : Kp.Wants}
  Equal.cong(L.Link, Kp.Wants, z => Kp.wants(L.Link.side(z, L.Who.one{})), Nr.blur(m), Nr.blur(l), e)

def looks.main(+l: L.Link, +m: L.Link, e: Nr.Looks(l, m)) -> {L.Link.main(m) == L.Link.main(l) : Bool}:
  %main.blur(m) : {_ == L.Link.main(l) : Bool}
  %main.blur(l) : {L.Link.main(Nr.blur(m)) == _ : Bool}
  Equal.cong(L.Link, Bool, z => L.Link.main(z), Nr.blur(m), Nr.blur(l), e)

def looks.at(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +m: L.Link, +fm: Kp.Stood(f, m), +e: Nr.Looks(R.Fix.l0(f), m), +s: Lt.Same(R.Fix.l0(f), m), +ec: {L.Link.calls(m) == L.Link.calls(R.Fix.l0(f)) : L.Dict(L.Call)}, h: Ps.Holds(f, a, b)) -> Ps.Holds(Kp.to(f, m), a, b):
  match h:
    case Tuple{tk0, Tuple{Tuple{_, Tuple{bl, Tuple{hp, Tuple{tk, aw}}}}, Tuple{em, Tuple{nd, Tuple{sa, sb}}}}}:
      Tuple{Ln.tokens.calls(R.Fix.r(f), R.Fix.l0(f), m, R.Fix.d(f), ec, tk0), Tuple{Tuple{fm, Tuple{Bl.fewer(R.Fix.l0(f), m, R.mean(f), R.fewer.bones(R.Fix.l0(f), m, Equal.cong(L.Dict(L.Shape), L.Dict(L.Shape), z => Tc.bones(z), L.Link.shapes(m), L.Link.shapes(R.Fix.l0(f)), Ow.looks.shapes(R.Fix.l0(f), m, e))), bl), Tuple{hp,
        Tuple{Mz.talks.same(R.Fix.d(f), R.Fix.l0(f), m, R.Fix.t(f), tk, Tuple{ec, Lt.seen.eq(R.Fix.l0(f), m, L.Who.out{}, s)}), Bo.awake.eq(R.Fix.l0(f), m, L.Who.out{}, Lt.runs.eq(R.Fix.l0(f), m, L.Who.out{}, s), Lt.dead.eq(R.Fix.l0(f), m, L.Who.out{}, s), aw)}}}},
        Tuple{Equal.trans(Bool, R.Fix.main(f), L.Link.main(R.Fix.l0(f)), L.Link.main(m), em, Equal.sym(Bool, L.Link.main(m), L.Link.main(R.Fix.l0(f)), looks.main(R.Fix.l0(f), m, e))),
          Tuple{(%Equal.sym(Bool, I.s.dead(m, L.Who.one{}), I.s.dead(R.Fix.l0(f), L.Who.one{}), Lt.dead.eq(R.Fix.l0(f), m, L.Who.one{}, s)) : Su.Fa(R.Fix.main(f) && _); nd),
            Tuple{Lt.rl.looks(R.Fix.l0(f), m, R.Fix.d(f), L.Who.one{}, a, s, sa), Lt.rl.looks(R.Fix.l0(f), m, R.Fix.d(f), L.Who.two{}, b, s, sb)}}}}}

def looks.holds(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +m: L.Link, +fm: Kp.Stood(f, m), +e: Nr.Looks(R.Fix.l0(f), m), h: Ps.Holds(f, a, b)) -> Ps.Holds(Kp.to(f, m), a, b):
  +l = {R.Fix.l0(f) : L.Link}
  +s = {Lt.same.look(l, m, e) : Lt.Same(l, m)}
  +ec = {Lt.calls.eq(l, m, s) : {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}}
  looks.at(f, a, b, m, fm, e, s, ec, h)

def looks.mid(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +m: L.Link, +fm: Kp.Stood(f, m), +e: Nr.Looks(R.Fix.l0(f), m), h: Ps.Mid(f, a, b)) -> Ps.Mid(Kp.to(f, m), a, b):
  match h:
    case Tuple{x, y}:
      +st = {Ow.looks.stays(R.Fix.l0(f), m, e) : Ow.Stays(R.Fix.l0(f), m)}
      Tuple{looks.holds(f, a, b, m, fm, e, x), Kp.between(f, a, m, Tuple{looks.one(R.Fix.l0(f), m, e), Tuple{Ow.ask.eq(R.Fix.l0(f), m, st), Ow.asked.eq(R.Fix.l0(f), m, st)}}, y)}

# A number that is no open call
# -----------------------------

def of.goes(m: Maybe<&2, L.Call>) -> {I.there(L.Call, m, x => I.Runs.goes(L.Call.runs(x))) == I.Runs.goes(L.Call.runs(Maybe.default(&2, L.Call, m, L.Call.none()))) : Bool}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      {==}

def of.open(m: Maybe<&2, L.Call>) -> {I.there(L.Call, m, x => L.Call.is_open(x)) == L.Call.is_open(Maybe.default(&2, L.Call, m, L.Call.none())) : Bool}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      {==}

def answer.no(b: Bool, -r: Bool, +l: L.Link, +c: U32, +y: L.Call, h: {b == False{} : Bool}) -> {L.Link.answer.if(b && r, l, c, y, L.Answer.local{}) == l : L.Link}:
  match b:
    case False{}:
      {==}
    case True{}:
      K.ft({L.Link.answer.if(r, l, c, y, L.Answer.local{}) == l : L.Link}, h)

def stop.no(r: L.Runs, +l: L.Link, +c: U32, +y: L.Call, h: {I.Runs.goes(r) == False{} : Bool}) -> {L.Runs.stop_by(r, l, c, y) == L.Stop{l, Nil{}} : L.Stop}:
  match r:
    case L.Runs.none{}:
      {==}
    case L.Runs.stop{_}:
      {==}
    case L.Runs.new{+w}:
      K.ft({L.Runs.stop_by(L.Runs.new{w}, l, c, y) == L.Stop{l, Nil{}} : L.Stop}, h)
    case L.Runs.at{+w}:
      K.ft({L.Runs.stop_by(L.Runs.at{w}, l, c, y) == L.Stop{l, Nil{}} : L.Stop}, h)

def stops.none(n: Nat, -l: L.Link) -> {L.Link.stops(n, Nil{}, l) == l : L.Link}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def wake.no(+l: L.Link, +c: U32, ho: {L.Call.is_open(L.Link.call(l, c)) == False{} : Bool}, hg: {I.Runs.goes(L.Call.runs(L.Link.call(l, c))) == False{} : Bool}) -> {L.Link.wake(l, c) == l : L.Link}:
  +n = U32.to_nat(L.Supply.top(L.Link.names(l)))
  %Equal.sym(L.Link, L.Link.answer(l, c, L.Answer.local{}), l, answer.no(L.Call.is_open(L.Link.call(l, c)), L.Answer.is_none(L.Call.answer(L.Link.call(l, c))), l, c, L.Link.call(l, c), ho)) :
    {L.Stop.then(L.Link.stop(_, c), Nil{}, more => k => L.Link.stops(n, more, k)) == l : L.Link}
  %Equal.sym(L.Stop, L.Link.stop(l, c), L.Stop{l, Nil{}}, stop.no(L.Call.runs(L.Link.call(l, c)), l, c, L.Link.call(l, c), hg)) : {L.Stop.then(_, Nil{}, more => k => L.Link.stops(n, more, k)) == l : L.Link}
  stops.none(n, l)

def goes.no(g: Bool, -o: Bool, -s: Bool, ho: {o == False{} : Bool}, h: Su.Tr2(Tt.so(g, (o && s) || False{}))) -> {g == False{} : Bool}:
  match g:
    case False{}:
      {==}
    case True{}:
      K.ff({True{} == False{} : Bool}, (%ho : Su.Tr2((_ && s) || False{}); h))

def self(f: R.Fix, -a: Ro.Talk, -b: Ro.Talk, h: Ps.Mid(f, a, b)) -> Ps.Mid(Kp.to(f, R.Fix.l0(f)), a, b):
  match f:
    case R.Fix{_, _, _, _, _, _, _, _, _, _, _, _}:
      h

def wake.if(b: Bool, +f: R.Fix, +a: Ro.Talk, +b1: Ro.Talk, +c: U32, +e: {I.c.open(R.Fix.l0(f), c) == b : Bool}, +fl: Kp.Stood(f, R.Fix.l0(f)), h: Ps.Mid(f, a, b1)) -> Ps.Mid(Kp.to(f, L.Link.wake(R.Fix.l0(f), c)), a, b1):
  match b:
    case True{}:
      wake(f, a, b1, c, e, fl, h)
    case False{}:
      +l = {R.Fix.l0(f) : L.Link}
      +hg = {goes.no(I.c.goes(l, c), I.c.open(l, c), I.c.silent(l, c), e, Ge.silent(l, R.Fix.d(f), R.Fix.g(f), I.X.none(), Kp.stood.spots(f, l, fl), L.Who.one{}, c, 0, 0)) : {I.c.goes(l, c) == False{} : Bool}}
      %Equal.sym(L.Link, L.Link.wake(l, c), l, wake.no(l, c, (%of.open(I.call(l, c)) : {_ == False{} : Bool}; e), (%of.goes(I.call(l, c)) : {_ == False{} : Bool}; hg))) : Ps.Mid(Kp.to(f, _), a, b1)
      self(f, a, b1, h)

# LAW: the pair wakes a number. A number that is no open call changes nothing
def wakes(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +c: U32, +fl: Kp.Stood(f, R.Fix.l0(f)), h: Ps.Mid(f, a, b)) -> Ps.Mid(Kp.to(f, L.Link.wake(R.Fix.l0(f), c)), a, b):
  wake.if(I.c.open(R.Fix.l0(f), c), f, a, b, c, {==}, fl, h)
