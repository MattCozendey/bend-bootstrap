# The parts of a step where no talk sees a thing, and a role that ends
# ===================================================================
#
# Act, Wake, Give, Clean and Fell of pair_parts.bend, word for word. The state is that of pair_p_quiet.bend and pair_p_died.bend. Here comes Small to it: what counts for the due stays.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
import ./inv.bend as I
import ./rest.bend as Re
import ./rest_end.bend as Rd
import ./release_run.bend as Rn
import ./lose.bend as Lo
import ./traces.bend as Tc
import ./stops.bend as St
import ./free.bend as Fr
import ./ends.bend as En
import ./died.bend as Di
import ./wake.bend as Wa
import ./supply.bend as Su
import ./rows.bend as R
import ./row_start.bend as Rw
import ./near.bend as Nr
import ./evict.bend as Ec
import ./gets.bend as Ge
import ./goes.bend as G
import ./roles.bend as Rk
import ./sizes.bend as Sz
import ./pair_state.bend as Ps
import ./pair_parts.bend as Pp
import ./pair_fit.bend as Pf
import ./pair_keep.bend as Kp
import ./pair_quiet.bend as Pq
import ./pair_p_quiet.bend as Pn
import ./pair_p_died.bend as Pd

# What counts for the due
# -----------------------

type See is Data:
  See{cap: Nat, user: Maybe<&2, Ro.Say<L.Body>>, ask: Maybe<&2, L.Body>, names: L.Us()}

def see(+l: L.Link) -> See:
  See{L.Link.cap(l), L.Side.user(L.Link.side(l, L.Who.one{})), L.Link.ask(l), I.Wait.names(L.Side.wait(L.Link.side(l, L.Who.one{})))}

def Small.see(all: Ro.Due, one: Ro.Due, -cap: Nat, s: See) -> Data:
  match all one s:
    case Ro.Due{True{}, _, +long, _} Ro.Due{True{}, _, _, +most} See{c, u, a, ns}:
      K.P2({c == cap : Nat}, K.P2(Ps.Le(Sz.Word.size(u), long), K.P2(Ps.Le(Sz.Ask.size(a), most), Ps.Le(List.length(&2, U32, ns), most))))
    case _ _ _:
      Unit

def small.to(all: Ro.Due, one: Ro.Due, -cap: Nat, +l: L.Link, h: Ps.Small.of(all, one, cap, l)) -> Small.see(all, one, cap, see(l)):
  match all one:
    case Ro.Due{True{}, _, _, _} Ro.Due{True{}, _, _, _}:
      h
    case Ro.Due{True{}, _, _, _} Ro.Due{False{}, _, _, _}:
      Unit{}
    case Ro.Due{False{}, _, _, _} Ro.Due{_, _, _, _}:
      Unit{}

def small.back(all: Ro.Due, one: Ro.Due, -cap: Nat, +l: L.Link, h: Small.see(all, one, cap, see(l))) -> Ps.Small.of(all, one, cap, l):
  match all one:
    case Ro.Due{True{}, _, _, _} Ro.Due{True{}, _, _, _}:
      h
    case Ro.Due{True{}, _, _, _} Ro.Due{False{}, _, _, _}:
      Unit{}
    case Ro.Due{False{}, _, _, _} Ro.Due{_, _, _, _}:
      Unit{}

# LAW
def small(d: Ps.Dues, +l: L.Link, +m: L.Link, e: {see(m) == see(l) : See}, h: Ps.Small(d, l)) -> Ps.Small(d, m):
  match d:
    case Ps.Dues{+all, +one, _, +cap}:
      small.back(all, one, cap, m, (%Equal.sym(See, see(m), see(l), e) : Small.see(all, one, cap, _); small.to(all, one, cap, l, h)))

# a word that is gone, and a wait that is over, are small too
def small.gone(d: Ps.Dues, +l: L.Link, +m: L.Link, ec: {L.Link.cap(m) == L.Link.cap(l) : Nat}, eu: {L.Side.user(L.Link.side(m, L.Who.one{})) == None{} : Maybe<&2, Ro.Say<L.Body>>}, ea: {L.Link.ask(m) == L.Link.ask(l) : Maybe<&2, L.Body>}, ew: {L.Side.wait(L.Link.side(m, L.Who.one{})) == L.Wait.none{} : L.Wait}, h: Ps.Small(d, l)) -> Ps.Small(d, m):
  match d h:
    case Ps.Dues{Ro.Due{True{}, _, +long, _}, Ro.Due{True{}, _, _, +most}, _, +cap} Tuple{a, Tuple{_, Tuple{c, _}}}:
      Tuple{Equal.trans(Nat, L.Link.cap(m), L.Link.cap(l), cap, ec, a), Tuple{(%Equal.sym(Maybe<&2, Ro.Say<L.Body>>, L.Side.user(L.Link.side(m, L.Who.one{})), None{}, eu) : Ps.Le(Sz.Word.size(_), long); K.le.of_zero(long)),
        Tuple{(%Equal.sym(Maybe<&2, L.Body>, L.Link.ask(m), L.Link.ask(l), ea) : Ps.Le(Sz.Ask.size(_), most); c), (%Equal.sym(L.Wait, L.Side.wait(L.Link.side(m, L.Who.one{})), L.Wait.none{}, ew) : Ps.Le(List.length(&2, U32, I.Wait.names(_)), most); K.le.of_zero(most))}}}
    case Ps.Dues{Ro.Due{True{}, _, _, _}, Ro.Due{False{}, _, _, _}, _, _} _:
      Unit{}
    case Ps.Dues{Ro.Due{False{}, _, _, _}, Ro.Due{_, _, _, _}, _, _} _:
      Unit{}

# Where it stays
# --------------

def calm.see(c: Tc.Calm) -> See:
  match c:
    case Tc.Calm{_, cap, _, _, Tc.CalmSide{_, _, w, _, _, u, _, _}, _, _, _, ask, _, _}:
      See{cap, u, ask, I.Wait.names(w)}

def see.calm(l: L.Link) -> {calm.see(Tc.calm(l)) == see(l) : See}:
  match l:
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _}:
      {==}

def see.aside(l: L.Link, w: L.Who, e: {L.Who.is_same(w, L.Who.one{}) == False{} : Bool}) -> {calm.see(R.aside(Tc.calm(l), w)) == see(l) : See}:
  match l w:
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _} L.Who.out{}:
      {==}
    case +l L.Who.one{}:
      K.ft({calm.see(R.aside(Tc.calm(l), L.Who.one{})) == see(l) : See}, e)

def hush.see(c: Rn.Hush) -> See:
  match c:
    case Rn.Hush{_, cap, _, _, _, +one, _, _, _, ask, _}:
      See{cap, L.Side.user(one), ask, I.Wait.names(L.Side.wait(one))}

def see.hush(l: L.Link) -> {hush.see(Rn.hush(l)) == see(l) : See}:
  match l:
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _}:
      {==}

def blur.names(x: L.Wait) -> {I.Wait.names(Nr.blur.wait(x)) == I.Wait.names(x) : L.Us()}:
  match x:
    case L.Wait.none{}:
      {==}
    case L.Wait.user{}:
      {==}
    case L.Wait.any{}:
      {==}
    case L.Wait.named{_, _}:
      {==}

def see.blur(l: L.Link) -> {see(Nr.blur(l)) == see(l) : See}:
  match l:
    case L.Link{_, +cap, _, _, _, _, L.Side{_, _, _, _, _, +w, _, _, _, +u, _, _, _, _}, _, _, _, +ask, _, _, _}:
      Equal.cong(L.Us(), See, z => See{cap, u, ask, z}, I.Wait.names(Nr.blur.wait(w)), I.Wait.names(w), blur.names(w))

def by(-A: Data, -f: A -> See, -x: L.Link -> A, +l: L.Link, +m: L.Link, el: {f(x(l)) == see(l) : See}, em: {f(x(m)) == see(m) : See}, e: {x(m) == x(l) : A}) -> {see(m) == see(l) : See}:
  %em : {_ == see(l) : See}
  %el : {f(x(m)) == _ : See}
  Equal.cong(A, See, z => f(z), x(m), x(l), e)

def from.calm(+l: L.Link, +m: L.Link, e: {Tc.calm(m) == Tc.calm(l) : Tc.Calm}) -> {see(m) == see(l) : See}:
  by(Tc.Calm, z => calm.see(z), z => Tc.calm(z), l, m, see.calm(l), see.calm(m), e)

def from.hush(+l: L.Link, +m: L.Link, e: {Rn.hush(m) == Rn.hush(l) : Rn.Hush}) -> {see(m) == see(l) : See}:
  by(Rn.Hush, z => hush.see(z), z => Rn.hush(z), l, m, see.hush(l), see.hush(m), e)

def from.quiet(+l: L.Link, +m: L.Link, +w: L.Who, +n: {L.Who.is_same(w, L.Who.one{}) == False{} : Bool}, e: {R.aside(Tc.calm(m), w) == R.aside(Tc.calm(l), w) : Tc.Calm}) -> {see(m) == see(l) : See}:
  by(Tc.Calm, z => calm.see(z), z => R.aside(Tc.calm(z), w), l, m, see.aside(l, w, n), see.aside(m, w, n), e)

def from.looks(+l: L.Link, +m: L.Link, e: Nr.Looks(l, m)) -> {see(m) == see(l) : See}:
  by(L.Link, z => see(z), z => Nr.blur(z), l, m, see.blur(l), see.blur(m), e)

# The next act
# ------------

def looks.at(x: L.Wait, +l: L.Link, +w: L.Who, +hx: {L.Side.wait(L.Link.side(l, w)) == x : L.Wait}) -> Nr.Looks(l, G.Woken.link(L.Wait.near(x, l, w))):
  match x:
    case L.Wait.none{}:
      {==}
    case L.Wait.user{}:
      {==}
    case L.Wait.any{}:
      {==}
    case L.Wait.named{+cs, +wake}:
      +more = {L.Calls.near(wake, l, w) : L.Us()}
      +s = {L.Link.side(l, w) : L.Side}
      Nr.blur.set(l, w, L.Side.with_wait(s, L.Wait.named{cs, more}), Nr.blur.look(s, cs, wake, more, hx))

def looks.if(b: Bool, +l: L.Link, +w: L.Who) -> Nr.Looks(l, G.Woken.link(L.Woken.if(b, l, w))):
  match b:
    case False{}:
      {==}
    case True{}:
      looks.at(L.Side.wait(L.Link.side(l, w)), l, w, {==})

def act.woken(x: L.Woken, -other: L.Link -> L.Acting, +l: L.Link, e: {see(G.Woken.link(x)) == see(l) : See}, go: @+m: L.Link -> {see(m) == see(l) : See} -> {see(Pp.act.link(other(m))) == see(l) : See}) -> {see(Pp.act.link(L.Woken.act(x, other))) == see(l) : See}:
  match x:
    case L.Woken{+m, Some{_}}:
      e
    case L.Woken{+m, None{}}:
      go(m)(e)

# l0: the link before both looks
def act.runs(t: Bool, +l0: L.Link, +l: L.Link, +w: L.Who, -other: L.Link -> L.Acting, +e: {see(l) == see(l0) : See}, go: @+m: L.Link -> {see(m) == see(l0) : See} -> {see(Pp.act.link(other(m))) == see(l0) : See}) -> {see(Pp.act.link(L.Runs.act(t, l, w, other))) == see(l0) : See}:
  match t:
    case True{}:
      e
    case False{}:
      act.woken(L.Link.near(l, w), other, l0, Equal.trans(See, see(G.Woken.link(L.Link.near(l, w))), see(l), see(l0), from.looks(l, G.Woken.link(L.Link.near(l, w)), looks.if(Nr.Stuck(l, w), l, w)), e), go)

def act.see(+l: L.Link, +w: L.Who) -> {see(Pp.act.link(L.Link.act(l, w))) == see(l) : See}:
  act.runs(L.Side.runs(L.Link.side(l, w)), l, l, w, m => L.Link.act_of(m, L.Who.other(w), k => L.Acting{k, L.Act.idle{}}), {==},
    +m => e => act.runs(L.Side.runs(L.Link.side(m, L.Who.other(w))), l, m, L.Who.other(w), k => L.Acting{k, L.Act.idle{}}, e, +k => y => y))

# A wake, a cell and the nodes
# ----------------------------

def wake.if(b: Bool, +f: R.Fix, +c: U32, +e: {I.c.open(R.Fix.l0(f), c) == b : Bool}, +fl: Kp.Stood(f, R.Fix.l0(f))) -> {see(L.Link.wake(R.Fix.l0(f), c)) == see(R.Fix.l0(f)) : See}:
  match b:
    case True{}:
      +l = {R.Fix.l0(f) : L.Link}
      +m = {L.Link.wake(l, c) : L.Link}
      +w = {Wa.wake(l, R.Fix.d(f), R.Fix.g(f), Re.Held{R.Fix.h(f), Nil{}}, c, e, Kp.stood.spots(f, l, fl), Fr.fine.rest(l, Rw.base(f), Nil{}, 0n, 0n, fl)) : Fr.Then(l, m, Rw.base(f), Nil{}, 0n, 0n, Nil{}, Nil{})}
      from.calm(l, m, R.turn.calm(False{}, l, m, Nil{}, Nil{}, Fr.then.turn(l, m, Rw.base(f), Nil{}, 0n, 0n, Nil{}, Nil{}, w)))
    case False{}:
      +l = {R.Fix.l0(f) : L.Link}
      +hg = {Pq.goes.no(I.c.goes(l, c), I.c.open(l, c), I.c.silent(l, c), e, Ge.silent(l, R.Fix.d(f), R.Fix.g(f), I.X.none(), Kp.stood.spots(f, l, fl), L.Who.one{}, c, 0, 0)) : {I.c.goes(l, c) == False{} : Bool}}
      %Equal.sym(L.Link, L.Link.wake(l, c), l, Pq.wake.no(l, c, (%Pq.of.open(I.call(l, c)) : {_ == False{} : Bool}; e), (%Pq.of.goes(I.call(l, c)) : {_ == False{} : Bool}; hg))) : {see(_) == see(l) : See}
      {==}

def kept.see(+f: R.Fix, +m: L.Link, k: Rn.Kept(R.Fix.l0(f), m, Rw.base(f), Nil{}, 0n, 0n)) -> {see(m) == see(R.Fix.l0(f)) : See}:
  from.hush(R.Fix.l0(f), m, Rn.kept.hush(R.Fix.l0(f), m, Rw.base(f), Nil{}, 0n, 0n, k))

# A role that ends
# ----------------

def Calm.wait(c: Tc.CalmSide) -> L.Wait:
  match c:
    case Tc.CalmSide{_, _, w, _, _, _, _, _}:
      w

def wait.calm(s: L.Side) -> {Calm.wait(Tc.calm.side(s)) == L.Side.wait(s) : L.Wait}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def wait.turn(-l: L.Link, +m: L.Link, +k: L.Link, +w: L.Who, e: {Tc.calm.side(L.Link.side(m, w)) == Tc.calm.side(L.Link.side(k, w)) : Tc.CalmSide}) -> {L.Side.wait(L.Link.side(m, w)) == L.Side.wait(L.Link.side(k, w)) : L.Wait}:
  %wait.calm(L.Link.side(m, w)) : {_ == L.Side.wait(L.Link.side(k, w)) : L.Wait}
  %wait.calm(L.Link.side(k, w)) : {Calm.wait(Tc.calm.side(L.Link.side(m, w))) == _ : L.Wait}
  Equal.cong(Tc.CalmSide, L.Wait, z => Calm.wait(z), Tc.calm.side(L.Link.side(m, w)), Tc.calm.side(L.Link.side(k, w)), e)

def wait.hush(l: L.Link, w: L.Who) -> {L.Side.wait(Rn.Hush.side(Rn.hush(l), w)) == L.Side.wait(L.Link.side(l, w)) : L.Wait}:
  match l w:
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _} L.Who.out{}:
      {==}

def wait.hushed(+m: L.Link, +k: L.Link, +w: L.Who, e: {Rn.hush(m) == Rn.hush(k) : Rn.Hush}) -> {L.Side.wait(L.Link.side(m, w)) == L.Side.wait(L.Link.side(k, w)) : L.Wait}:
  %wait.hush(m, w) : {_ == L.Side.wait(L.Link.side(k, w)) : L.Wait}
  %wait.hush(k, w) : {L.Side.wait(Rn.Hush.side(Rn.hush(m), w)) == _ : L.Wait}
  Equal.cong(Rn.Hush, L.Wait, z => L.Side.wait(Rn.Hush.side(z, w)), Rn.hush(m), Rn.hush(k), e)

def wait.end(s: L.Side) -> {L.Side.wait(L.Side.end(s)) == L.Wait.none{} : L.Wait}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

# a role that ended waits for nothing
def wait.over(+l: L.Link, +w: L.Who, +m: L.Link, -d: I.Items(), -g: I.Ranks(), -h: I.Ranks(), x: Di.Died(l, w, m, d, g, h)) -> {L.Side.wait(L.Link.side(m, w)) == L.Wait.none{} : L.Wait}:
  match x:
    case Tuple{_, Tuple{Tuple{+t, +u}, Tuple{+e, _}}}:
      +a = {Di.ended(l, w) : L.Link}
      +b = {Di.undone(l, w) : L.Link}
      +c = {Di.closed(l, w) : L.Link}
      +c1 = {En.cuts(Di.works(l, w), a) : L.Us()}
      +d1 = {Fr.undone(Di.works(l, w)) : L.Us()}
      +c2 = {Fr.undone(Di.offered(b, w)) : L.Us()}
      Equal.trans(L.Wait, L.Side.wait(L.Link.side(m, w)), L.Side.wait(L.Link.side(c, w)), L.Wait.none{}, wait.hushed(m, c, w, e),
        Equal.trans(L.Wait, L.Side.wait(L.Link.side(c, w)), L.Side.wait(L.Link.side(b, w)), L.Wait.none{}, wait.turn(l, c, b, w, En.side.turn(b, c, c2, Nil{}, w, u)),
          Equal.trans(L.Wait, L.Side.wait(L.Link.side(b, w)), L.Side.wait(L.Link.side(a, w)), L.Wait.none{}, wait.turn(l, b, a, w, En.side.turn(a, b, c1, d1, w, t)),
            (%Equal.sym(L.Side, L.Link.side(a, w), L.Side.end(L.Link.side(l, w)), Di.end.side(l, w, L.Side.end(L.Link.side(l, w)))) : {L.Side.wait(_) == L.Wait.none{} : L.Wait}; wait.end(L.Link.side(l, w))))))

def Calm.cap(c: Tc.Calm) -> Nat:
  match c:
    case Tc.Calm{_, x, _, _, _, _, _, _, _, _, _}:
      x

def cap.aside(l: L.Link, w: L.Who) -> {Calm.cap(R.aside(Tc.calm(l), w)) == L.Link.cap(l) : Nat}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def cap.eq(+l: L.Link, +m: L.Link, +w: L.Who, q: R.Quiet(l, m, w)) -> {L.Link.cap(m) == L.Link.cap(l) : Nat}:
  %cap.aside(m, w) : {_ == L.Link.cap(l) : Nat}
  %cap.aside(l, w) : {Calm.cap(R.aside(Tc.calm(m), w)) == _ : Nat}
  Equal.cong(Tc.Calm, Nat, z => Calm.cap(z), R.aside(Tc.calm(m), w), R.aside(Tc.calm(l), w), Kp.quiet.calm(l, m, w, q))

# what stays small when w ends
def small.died(w: L.Who, +d: Ps.Dues, +l: L.Link, +m: L.Link, r: Rk.is.role(w), +q: R.Quiet(l, m, w), eu: {L.Side.user(L.Link.side(m, w)) == None{} : Maybe<&2, Ro.Say<L.Body>>}, ew: {L.Side.wait(L.Link.side(m, w)) == L.Wait.none{} : L.Wait}, h: Ps.Small(d, l)) -> Ps.Small(d, m):
  match w:
    case L.Who.one{}:
      small.gone(d, l, m, cap.eq(l, m, L.Who.one{}, q), eu, Kp.ask.eq(l, m, L.Who.one{}, q), ew, h)
    case L.Who.two{}:
      small(d, l, m, from.quiet(l, m, L.Who.two{}, {==}, Kp.quiet.calm(l, m, L.Who.two{}, q)), h)
    case L.Who.out{}:
      Empty.absurd(Ps.Small(d, m), r)

# after a take the end of w is the same
def died.taken(l: L.Link, w: L.Who) -> {L.Link.died(L.Link.taken(l, w), w) == L.Link.died(l, w) : L.Link}:
  match l w:
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _} L.Who.out{}:
      {==}

def lead(+e: Pp.Env, w: L.Who, h: {Pp.leads(e, w) == False{} : Bool}) -> {Pd.Lead(Pp.Env.main(e), w) == False{} : Bool}:
  match w:
    case L.Who.one{}:
      %Equal.sym(Bool, Pp.Env.main(e), False{}, h) : {(_ && True{}) == False{} : Bool}
      {==}
    case L.Who.two{}:
      Pd.no.and(Pp.Env.main(e))
    case L.Who.out{}:
      Pd.no.and(Pp.Env.main(e))

# The word and its bytes
# ----------------------

def See.user(x: See) -> Maybe<&2, Ro.Say<L.Body>>:
  match x:
    case See{_, u, _, _}:
      u

def user.see(+l: L.Link, +m: L.Link, e: {see(m) == see(l) : See}) -> {L.Side.user(L.Link.side(m, L.Who.one{})) == L.Side.user(L.Link.side(l, L.Who.one{})) : Maybe<&2, Ro.Say<L.Body>>}:
  Equal.cong(See, Maybe<&2, Ro.Say<L.Body>>, z => See.user(z), see(m), see(l), e)

def sized(d: Ps.Dues, -h: Sz.Heap(), +l: L.Link, +m: L.Link, +e: {see(m) == see(l) : See}, k: Ps.Sized(d, h, l)) -> Ps.Sized(d, h, m):
  match k:
    case Tuple{a, b}:
      Tuple{small(d, l, m, e, a), Pf.same(h, l, m, user.see(l, m, e), b)}

def fits.died(w: L.Who, -h: Sz.Heap(), +l: L.Link, +m: L.Link, r: Rk.is.role(w), +q: R.Quiet(l, m, w), eu: {L.Side.user(L.Link.side(m, w)) == None{} : Maybe<&2, Ro.Say<L.Body>>}, k: Pf.Worded(h, l)) -> Pf.Worded(h, m):
  match w:
    case L.Who.one{}:
      Pf.quiet(h, m, eu)
    case L.Who.two{}:
      Pf.same(h, l, m, user.see(l, m, from.quiet(l, m, L.Who.two{}, {==}, Kp.quiet.calm(l, m, L.Who.two{}, q))), k)
    case L.Who.out{}:
      Empty.absurd(Pf.Worded(h, m), r)

def sized.died(+w: L.Who, +d: Ps.Dues, -h: Sz.Heap(), +l: L.Link, +m: L.Link, +r: Rk.is.role(w), +q: R.Quiet(l, m, w), +eu: {L.Side.user(L.Link.side(m, w)) == None{} : Maybe<&2, Ro.Say<L.Body>>}, ew: {L.Side.wait(L.Link.side(m, w)) == L.Wait.none{} : L.Wait}, k: Ps.Sized(d, h, l)) -> Ps.Sized(d, h, m):
  match k:
    case Tuple{a, b}:
      Tuple{small.died(w, d, l, m, r, q, eu, ew, a), fits.died(w, h, l, m, r, q, eu, b)}

# The parts
# ---------

def out(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +n: Ps.Dues, +ew: {R.Fix.w(f) == L.Who.out{} : L.Who}, +m: L.Link, x: Ps.Mid(Kp.to(f, m), a, b), y: Ps.Sized(n, Ne.Heap{R.Fix.names(f), R.Fix.b(f)}, m)) -> Pp.Good(Pp.Env{R.Fix.r(f), R.Fix.main(f), R.Fix.ns(f), n}, R.Fix.t(f), m, Ne.Heap{R.Fix.names(f), R.Fix.b(f)}, a, b):
  Tuple{R.Fix.d(f), Tuple{R.Fix.g(f), Tuple{R.Fix.h(f), Tuple{R.Fix.a(f), Tuple{(%ew : Ps.Mid(R.Fix{R.Fix.r(f), R.Fix.main(f), R.Fix.t(f), m, _, R.Fix.d(f), R.Fix.g(f), R.Fix.h(f), R.Fix.a(f), R.Fix.ns(f), R.Fix.names(f), R.Fix.b(f)}, a, b); x), y}}}}}

def act.at(+f: R.Fix, +n: Ps.Dues, +ew: {R.Fix.w(f) == L.Who.out{} : L.Who}, +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, x: Kp.Stood(f, R.Fix.l0(f)) & Ps.Mid(f, a, b), y: Ps.Sized(n, Ne.Heap{R.Fix.names(f), R.Fix.b(f)}, R.Fix.l0(f))) -> Pp.Good(Pp.Env{R.Fix.r(f), R.Fix.main(f), R.Fix.ns(f), n}, R.Fix.t(f), Pp.act.link(L.Link.act(R.Fix.l0(f), w)), Ne.Heap{R.Fix.names(f), R.Fix.b(f)}, a, b):
  match x:
    case Tuple{+fl, x}:
      out(f, a, b, n, ew, Pp.act.link(L.Link.act(R.Fix.l0(f), w)), Pn.act(f, a, b, w, x), sized(n, Ne.Heap{R.Fix.names(f), R.Fix.b(f)}, R.Fix.l0(f), Pp.act.link(L.Link.act(R.Fix.l0(f), w)), act.see(R.Fix.l0(f), w), y))

def act.of(e: Pp.Env, +t: Ro.Talk, +l: L.Link, h: Pp.Heap(), +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, k: Pp.Good(e, t, l, h, a, b)) -> Pp.Good(e, t, Pp.act.link(L.Link.act(l, w)), h, a, b):
  match e h k:
    case Pp.Env{+r, +main, +ns, +n} Ne.Heap{+names, +bs} Tuple{+d, Tuple{+g, Tuple{+z, Tuple{+o, Tuple{x, y}}}}}:
      +f = {R.Fix{r, main, t, l, L.Who.out{}, d, g, z, o, ns, names, bs} : R.Fix}
      act.at(f, n, {==}, a, b, w, Pn.stood(f, a, b, x), y)

# LAW
def act() -> Pp.Act(Unit{}):
  +e => +t => +l => +h => +a => +b => +w => k => act.of(e, t, l, h, a, b, w, k)

def wakes.at(+f: R.Fix, +n: Ps.Dues, +ew: {R.Fix.w(f) == L.Who.out{} : L.Who}, +a: Ro.Talk, +b: Ro.Talk, +c: U32, x: Kp.Stood(f, R.Fix.l0(f)) & Ps.Mid(f, a, b), y: Ps.Sized(n, Ne.Heap{R.Fix.names(f), R.Fix.b(f)}, R.Fix.l0(f))) -> Pp.Good(Pp.Env{R.Fix.r(f), R.Fix.main(f), R.Fix.ns(f), n}, R.Fix.t(f), L.Link.wake(R.Fix.l0(f), c), Ne.Heap{R.Fix.names(f), R.Fix.b(f)}, a, b):
  match x:
    case Tuple{+fl, x}:
      out(f, a, b, n, ew, L.Link.wake(R.Fix.l0(f), c), Pn.wake(f, a, b, c, x), sized(n, Ne.Heap{R.Fix.names(f), R.Fix.b(f)}, R.Fix.l0(f), L.Link.wake(R.Fix.l0(f), c), wake.if(I.c.open(R.Fix.l0(f), c), f, c, {==}, fl), y))

def wakes.of(e: Pp.Env, +t: Ro.Talk, +l: L.Link, h: Pp.Heap(), +a: Ro.Talk, +b: Ro.Talk, +c: U32, k: Pp.Good(e, t, l, h, a, b)) -> Pp.Good(e, t, L.Link.wake(l, c), h, a, b):
  match e h k:
    case Pp.Env{+r, +main, +ns, +n} Ne.Heap{+names, +bs} Tuple{+d, Tuple{+g, Tuple{+z, Tuple{+o, Tuple{x, y}}}}}:
      +f = {R.Fix{r, main, t, l, L.Who.out{}, d, g, z, o, ns, names, bs} : R.Fix}
      wakes.at(f, n, {==}, a, b, c, Pn.stood(f, a, b, x), y)

# LAW
def wakes() -> Pp.Wake(Unit{}):
  +e => +t => +l => +h => +a => +b => +c => k => wakes.of(e, t, l, h, a, b, c, k)

def give.at(+f: R.Fix, +n: Ps.Dues, +ew: {R.Fix.w(f) == L.Who.out{} : L.Who}, +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, +k: U32, x: Kp.Stood(f, R.Fix.l0(f)) & Ps.Mid(f, a, b), y: Ps.Sized(n, Ne.Heap{R.Fix.names(f), R.Fix.b(f)}, R.Fix.l0(f))) -> Pp.Good(Pp.Env{R.Fix.r(f), R.Fix.main(f), R.Fix.ns(f), n}, R.Fix.t(f), L.Link.give_up(R.Fix.l0(f), w, k), Ne.Heap{R.Fix.names(f), R.Fix.b(f)}, a, b):
  match x:
    case Tuple{+fl, x}:
      out(f, a, b, n, ew, L.Link.give_up(R.Fix.l0(f), w, k), Pn.give(f, a, b, w, k, x), sized(n, Ne.Heap{R.Fix.names(f), R.Fix.b(f)}, R.Fix.l0(f), L.Link.give_up(R.Fix.l0(f), w, k), kept.see(f, L.Link.give_up(R.Fix.l0(f), w, k), Ec.give.up(R.Fix.l0(f), w, k, Rw.base(f), Nil{}, 0n, 0n, fl)), y))

def give.of(e: Pp.Env, +t: Ro.Talk, +l: L.Link, h: Pp.Heap(), +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, +k: U32, j: Pp.Good(e, t, l, h, a, b)) -> Pp.Good(e, t, L.Link.give_up(l, w, k), h, a, b):
  match e h j:
    case Pp.Env{+r, +main, +ns, +n} Ne.Heap{+names, +bs} Tuple{+d, Tuple{+g, Tuple{+z, Tuple{+o, Tuple{x, y}}}}}:
      +f = {R.Fix{r, main, t, l, L.Who.out{}, d, g, z, o, ns, names, bs} : R.Fix}
      give.at(f, n, {==}, a, b, w, k, Pn.stood(f, a, b, x), y)

# LAW
def give() -> Pp.Give(Unit{}):
  +e => +t => +l => +h => +a => +b => +w => +k => j => give.of(e, t, l, h, a, b, w, k, j)

def clean.at(+f: R.Fix, +n: Ps.Dues, +ew: {R.Fix.w(f) == L.Who.out{} : L.Who}, +a: Ro.Talk, +b: Ro.Talk, x: Kp.Stood(f, R.Fix.l0(f)) & Ps.Mid(f, a, b), y: Ps.Sized(n, Ne.Heap{R.Fix.names(f), R.Fix.b(f)}, R.Fix.l0(f))) -> Pp.Good(Pp.Env{R.Fix.r(f), R.Fix.main(f), R.Fix.ns(f), n}, R.Fix.t(f), L.Link.clean(R.Fix.l0(f)), Ne.Heap{R.Fix.names(f), R.Fix.b(f)}, a, b):
  match x:
    case Tuple{+fl, x}:
      out(f, a, b, n, ew, L.Link.clean(R.Fix.l0(f)), Pn.clean(f, a, b, x), sized(n, Ne.Heap{R.Fix.names(f), R.Fix.b(f)}, R.Fix.l0(f), L.Link.clean(R.Fix.l0(f)), kept.see(f, L.Link.clean(R.Fix.l0(f)), Rn.clean(R.Fix.l0(f), Rw.base(f), Nil{}, 0n, 0n, fl)), y))

def clean.of(e: Pp.Env, +t: Ro.Talk, +l: L.Link, h: Pp.Heap(), +a: Ro.Talk, +b: Ro.Talk, k: Pp.Good(e, t, l, h, a, b)) -> Pp.Good(e, t, L.Link.clean(l), h, a, b):
  match e h k:
    case Pp.Env{+r, +main, +ns, +n} Ne.Heap{+names, +bs} Tuple{+d, Tuple{+g, Tuple{+z, Tuple{+o, Tuple{x, y}}}}}:
      +f = {R.Fix{r, main, t, l, L.Who.out{}, d, g, z, o, ns, names, bs} : R.Fix}
      clean.at(f, n, {==}, a, b, Pn.stood(f, a, b, x), y)

# LAW
def clean() -> Pp.Clean(Unit{}):
  +e => +t => +l => +h => +a => +b => k => clean.of(e, t, l, h, a, b, k)

# w: the role that ended
def fell.small(+f: R.Fix, +n: Ps.Dues, +w: L.Who, +r: Rk.is.role(w), +hl: {Pd.Lead(R.Fix.main(f), w) == False{} : Bool}, +fl: Kp.Stood(f, R.Fix.l0(f)), +e: {R.Fix.main(f) == L.Link.main(R.Fix.l0(f)) : Bool}, y: Ps.Sized(n, Ne.Heap{R.Fix.names(f), R.Fix.b(f)}, R.Fix.l0(f))) -> Ps.Sized(n, Ne.Heap{R.Fix.names(f), R.Fix.b(f)}, L.Link.died(R.Fix.l0(f), w)):
  +l = {R.Fix.l0(f) : L.Link}
  +m = {L.Link.died(l, w) : L.Link}
  +d = {R.Fix.d(f) : I.Items()}
  +g = {R.Fix.g(f) : I.Ranks()}
  +nl = {Pd.word.no(l, d, g, w, Pd.lead.eq(f, l, w, e, hl), Kp.stood.spots(f, l, fl)) : {Bool.not(I.s.word(l, w) || (I.s.waits_user(l, w) && Bool.not(I.s.runs(l, w)))) == True{} : Bool}}
  +hu = {Pd.user.seen(l, w, r, Pd.user.none(L.Side.user(L.Link.side(l, w)), I.s.waits_user(l, w) && Bool.not(I.s.runs(l, w)), nl)) : {Rd.user(Re.seen(l), w) == Nil{} : L.Us()}}
  +hw = {Pd.not_out(w, r) : {Bool.not(L.Who.is_same(w, L.Who.out{})) == True{} : Bool}}
  +x = {Di.died(l, w, d, g, R.Fix.h(f), hw, hu, fl) : Di.Died(l, w, m, d, g, R.Fix.h(f))}
  +fm = {Pd.fine.of(l, w, m, d, g, R.Fix.h(f), x) : Kp.Stood(f, m)}
  +q = {Pd.quiet.of(R.Fix.r(f), l, m, d, w, Pd.ends(R.Fix.r(f), l, w, d, g, R.Fix.h(f), hw, hu, fl)) : R.Quiet(l, m, w)}
  +em = {Equal.trans(Bool, R.Fix.main(f), L.Link.main(l), L.Link.main(m), e, Equal.sym(Bool, L.Link.main(m), L.Link.main(l), Kp.main.eq(l, m, w, q))) : {R.Fix.main(f) == L.Link.main(m) : Bool}}
  sized.died(w, n, Ne.Heap{R.Fix.names(f), R.Fix.b(f)}, l, m, r, q, Pd.user.none(L.Side.user(L.Link.side(m, w)), I.s.waits_user(m, w) && Bool.not(I.s.runs(m, w)), Pd.word.no(m, d, g, w, Pd.lead.eq(f, m, w, em, hl), Kp.stood.spots(f, m, fm))), wait.over(l, w, m, d, g, R.Fix.h(f), x), y)

def fell.main(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, h: Ps.Mid(f, a, b)) -> {R.Fix.main(f) == L.Link.main(R.Fix.l0(f)) : Bool} & Ps.Mid(f, a, b):
  match h:
    case Tuple{Tuple{t, Tuple{x, Tuple{+e, y}}}, z}:
      Tuple{e, Tuple{Tuple{t, Tuple{x, Tuple{e, y}}}, z}}

def fell.at(+f: R.Fix, +n: Ps.Dues, +ew: {R.Fix.w(f) == L.Who.out{} : L.Who}, +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, +r: Rk.is.role(w), +hl: {Pd.Lead(R.Fix.main(f), w) == False{} : Bool}, +fl: Kp.Stood(f, R.Fix.l0(f)), x: {R.Fix.main(f) == L.Link.main(R.Fix.l0(f)) : Bool} & Ps.Mid(f, a, b), y: Ps.Sized(n, Ne.Heap{R.Fix.names(f), R.Fix.b(f)}, R.Fix.l0(f))) ->
  Pp.Good(Pp.Env{R.Fix.r(f), R.Fix.main(f), R.Fix.ns(f), n}, R.Fix.t(f), L.Link.died(L.Link.taken(R.Fix.l0(f), w), w), Ne.Heap{R.Fix.names(f), R.Fix.b(f)}, a, b):
  match x:
    case Tuple{+e, x}:
      %Equal.sym(L.Link, L.Link.died(L.Link.taken(R.Fix.l0(f), w), w), L.Link.died(R.Fix.l0(f), w), died.taken(R.Fix.l0(f), w)) : Pp.Good(Pp.Env{R.Fix.r(f), R.Fix.main(f), R.Fix.ns(f), n}, R.Fix.t(f), _, Ne.Heap{R.Fix.names(f), R.Fix.b(f)}, a, b)
      out(f, a, b, n, ew, L.Link.died(R.Fix.l0(f), w), Pd.died(f, a, b, w, r, hl, x), fell.small(f, n, w, r, hl, fl, e, y))

def fell.split(+f: R.Fix, +n: Ps.Dues, +ew: {R.Fix.w(f) == L.Who.out{} : L.Who}, +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, +r: Rk.is.role(w), +hl: {Pd.Lead(R.Fix.main(f), w) == False{} : Bool}, x: Kp.Stood(f, R.Fix.l0(f)) & Ps.Mid(f, a, b), y: Ps.Sized(n, Ne.Heap{R.Fix.names(f), R.Fix.b(f)}, R.Fix.l0(f))) ->
  Pp.Good(Pp.Env{R.Fix.r(f), R.Fix.main(f), R.Fix.ns(f), n}, R.Fix.t(f), L.Link.died(L.Link.taken(R.Fix.l0(f), w), w), Ne.Heap{R.Fix.names(f), R.Fix.b(f)}, a, b):
  match x:
    case Tuple{+fl, x}:
      fell.at(f, n, ew, a, b, w, r, hl, fl, fell.main(f, a, b, x), y)

def fell.of(e: Pp.Env, +t: Ro.Talk, +l: L.Link, h: Pp.Heap(), +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, +r: Rk.is.role(w), +hl: {Pd.Lead(Pp.Env.main(e), w) == False{} : Bool}, k: Pp.Good(e, t, l, h, a, b)) -> Pp.Good(e, t, L.Link.died(L.Link.taken(l, w), w), h, a, b):
  match e h hl k:
    case Pp.Env{+r0, +main, +ns, +n} Ne.Heap{+names, +bs} +hl Tuple{+d, Tuple{+g, Tuple{+z, Tuple{+o, Tuple{x, y}}}}}:
      +f = {R.Fix{r0, main, t, l, L.Who.out{}, d, g, z, o, ns, names, bs} : R.Fix}
      fell.split(f, n, {==}, a, b, w, r, hl, Pn.stood(f, a, b, x), y)

# LAW
def fell() -> Pp.Fell(Unit{}):
  +e => +t => +l => +h => +a => +b => +w => +r => +hl => _ => k => fell.of(e, t, l, h, a, b, w, r, lead(e, w, hl), k)
