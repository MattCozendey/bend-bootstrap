# The calm parts of a step of a pair
# ==================================
#
# What pair_parts.bend asks of each operation for any link: the main stays, a full supply stays full, and nobody starts or ends but the role that is named.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../link.bend as L
import ./inv.bend as I
import ./grows.bend as Gr9
import ./flags.bend as Fg9
import ./grows_more.bend as Gm9
import ./pair_parts.bend as Pp9
import ./roles.bend as Rk9
import ./flags_more.bend as Fm9
def BE(a: Bool, b: Bool) -> Data:
  {a == b : Bool}

def fg.main(x: Fg9.Fg) -> Bool:
  match x:
    case Fg9.Fg{m, _, _, _}:
      m

def fg.of(x: Fg9.Fg, v: L.Who) -> Fg9.Sf:
  match x v:
    case Fg9.Fg{_, a, _, _} L.Who.one{}:
      a
    case Fg9.Fg{_, _, b, _} L.Who.two{}:
      b
    case Fg9.Fg{_, _, _, c} L.Who.out{}:
      c

def sf.runs(x: Fg9.Sf) -> Bool:
  match x:
    case Fg9.Sf{r, _}:
      r

def sf.dead(x: Fg9.Sf) -> Bool:
  match x:
    case Fg9.Sf{_, d}:
      d

def is.main(l: L.Link) -> {fg.main(Fg9.fg(l)) == L.Link.main(l) : Bool}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def is.runs(l: L.Link, v: L.Who) -> {sf.runs(fg.of(Fg9.fg(l), v)) == I.s.runs(l, v) : Bool}:
  match l v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def is.dead(l: L.Link, v: L.Who) -> {sf.dead(fg.of(Fg9.fg(l), v)) == I.s.dead(l, v) : Bool}:
  match l v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

# a fact of the flags is a fact of the links
def lift(-f: Fg9.Fg -> Bool, -g: L.Link -> Bool, -same: @l: L.Link -> {f(Fg9.fg(l)) == g(l) : Bool}, -l: L.Link, -m: L.Link, +e: Fg9.On(l, m), a: {f(Fg9.fg(l)) == g(l) : Bool}, b: {f(Fg9.fg(m)) == g(m) : Bool}) -> {g(m) == g(l) : Bool}:
  %a : {g(m) == _ : Bool}
  %b : {_ == f(Fg9.fg(l)) : Bool}
  %Equal.sym(Fg9.Fg, Fg9.fg(m), Fg9.fg(l), e) : {f(_) == f(Fg9.fg(l)) : Bool}
  {==}

def main.eq(+l: L.Link, +m: L.Link, +e: Fg9.On(l, m)) -> {L.Link.main(m) == L.Link.main(l) : Bool}:
  lift(fg.main, L.Link.main, is.main, l, m, e, is.main(l), is.main(m))

def runs.eq(+l: L.Link, +m: L.Link, +v: L.Who, +e: Fg9.On(l, m)) -> BE(I.s.runs(m, v), I.s.runs(l, v)):
  lift(x => sf.runs(fg.of(x, v)), k => I.s.runs(k, v), k => is.runs(k, v), l, m, e, is.runs(l, v), is.runs(m, v))

def dead.eq(+l: L.Link, +m: L.Link, +v: L.Who, +e: Fg9.On(l, m)) -> BE(I.s.dead(m, v), I.s.dead(l, v)):
  lift(x => sf.dead(fg.of(x, v)), k => I.s.dead(k, v), k => is.dead(k, v), l, m, e, is.dead(l, v), is.dead(m, v))

def flags(+l: L.Link, +m: L.Link, +v: L.Who, +e: Fg9.On(l, m)) -> Pp9.Flags(l, m, v):
  (runs.eq(l, m, v, e), dead.eq(l, m, v, e))

def calm(+l: L.Link, +m: L.Link, +e: Fg9.On(l, m), g: Gr9.On(l, m)) -> Pp9.Calm(l, m):
  (main.eq(l, m, e), (g, (flags(l, m, L.Who.one{}, e), (flags(l, m, L.Who.two{}, e), flags(l, m, L.Who.out{}, e)))))

# The operations
# --------------

def Hear.calm(-u: Unit) -> Pp9.Hear.calm(u):
  +l => +ss => +ps => calm(l, L.Link.says(ss, L.Link.next(l, ps)), Fg9.then(l, L.Link.next(l, ps), L.Link.says(ss, L.Link.next(l, ps)), Fg9.next(l, ps), Fg9.says(ss, L.Link.next(l, ps))),
    Gr9.then(l, L.Link.next(l, ps), L.Link.says(ss, L.Link.next(l, ps)), Gr9.next(l, ps), Gr9.says(ss, L.Link.next(l, ps))))

def Wake.calm(-u: Unit) -> Pp9.Wake.calm(u):
  +l => +c => calm(l, L.Link.wake(l, c), Fg9.wake(l, c), Gr9.wake(l, c))

def Give.calm(-u: Unit) -> Pp9.Give.calm(u):
  +l => +w => +k => calm(l, L.Link.give_up(l, w, k), Fm9.give_up(l, w, k), Gm9.give_up(l, w, k))

def Clean.calm(-u: Unit) -> Pp9.Clean.calm(u):
  +l => calm(l, L.Link.clean(l), Fm9.clean(l), Gm9.clean(l))

def Launch.full(-u: Unit) -> Pp9.Launch.full(u):
  +l => +w => Gm9.launch(l, w)

def Say.full(-u: Unit) -> Pp9.Say.full(u):
  +l => +b => Gm9.out_of(l, b)

# The next act
# ------------

def Acts(-l0: L.Link, +x: L.Acting) -> Data:
  K.P2(Fg9.On(l0, Pp9.act.link(x)), K.P2(Gr9.On(l0, Pp9.act.link(x)), Pp9.Takes(x)))

def More(-l0: L.Link, -other: L.Link -> L.Acting) -> Type:
  @+m: L.Link -> Fg9.On(l0, m) -> Gr9.On(l0, m) -> Acts(l0, other(m))

def take(w: L.Who, +l: L.Link, e: BE(I.s.runs(l, w), True{}), o: BE(I.s.runs(l, L.Who.out{}), False{})) -> Pp9.Takes(L.Acting{l, L.Act.take{w}}):
  match w:
    case L.Who.one{}:
      e
    case L.Who.two{}:
      e
    case L.Who.out{}:
      K.ft(Empty, Equal.trans(Bool, True{}, I.s.runs(l, L.Who.out{}), False{}, Equal.sym(Bool, I.s.runs(l, L.Who.out{}), True{}, e), o))

def woken(x: L.Woken, -l0: L.Link, -other: L.Link -> L.Acting, f: Fg9.On(l0, Fm9.Woken.link(x)), g: Gr9.On(l0, Gm9.Woken.link(x)), more: More(l0, other)) -> Acts(l0, L.Woken.act(x, other)):
  match x:
    case L.Woken{l, Some{c}}:
      (f, (g, Unit{}))
    case L.Woken{+l, None{}}:
      more(l)(f)(g)

def runs(b: Bool, +l0: L.Link, +l: L.Link, +w: L.Who, -other: L.Link -> L.Acting, e: BE(I.s.runs(l, w), b), o: BE(I.s.runs(l, L.Who.out{}), False{}), f: Fg9.On(l0, l), g: Gr9.On(l0, l), more: More(l0, other)) -> Acts(l0, L.Runs.act(b, l, w, other)):
  match b:
    case True{}:
      (f, (g, take(w, l, e, o)))
    case False{}:
      woken(L.Link.near(l, w), l0, other, Fg9.then(l0, l, Fm9.Woken.link(L.Link.near(l, w)), f, Fm9.near(l, w)), Gr9.then(l0, l, Gm9.Woken.link(L.Link.near(l, w)), g, Gm9.near(l, w)), more)

def act(+l: L.Link, +w: L.Who, +o: BE(I.s.runs(l, L.Who.out{}), False{})) -> Acts(l, L.Link.act(l, w)):
  runs(I.s.runs(l, w), l, l, w, m => L.Link.act_of(m, L.Who.other(w), k => L.Acting{k, L.Act.idle{}}), {==}, o, Fg9.self(l), Gr9.self(l), +m => +f => g =>
    runs(I.s.runs(m, L.Who.other(w)), l, m, L.Who.other(w), k => L.Acting{k, L.Act.idle{}}, {==}, Equal.trans(Bool, I.s.runs(m, L.Who.out{}), I.s.runs(l, L.Who.out{}), False{}, runs.eq(l, m, L.Who.out{}, f), o), f, g, +k => a => b => (a, (b, Unit{}))))

def acts.calm(+l: L.Link, +x: L.Acting, h: Acts(l, x)) -> K.P2(Pp9.Calm(l, Pp9.act.link(x)), Pp9.Takes(x)):
  (+f, r) = h
  (g, t) = r
  (calm(l, Pp9.act.link(x), f, g), t)

def Act.calm(-u: Unit) -> Pp9.Act.calm(u):
  +l => +w => +o => acts.calm(l, L.Link.act(l, w), act(l, w, o))

# A role that ends, and a step that is taken in
# ---------------------------------------------

def side.set(l: L.Link, w: L.Who, -s: L.Side) -> {L.Link.side(L.Link.set(l, w, s), w) == s : L.Side}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def side.other(l: L.Link, w: L.Who, -s: L.Side) -> {L.Link.side(L.Link.set(l, w, s), L.Who.other(w)) == L.Link.side(l, L.Who.other(w)) : L.Side}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def side.out(l: L.Link, w: L.Who, -s: L.Side, r: Rk9.is.role(w)) -> {L.Link.side(L.Link.set(l, w, s), L.Who.out{}) == L.Link.side(l, L.Who.out{}) : L.Side}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      Empty.absurd({L.Link.side(L.Link.set(l, w, s), L.Who.out{}) == L.Link.side(l, L.Who.out{}) : L.Side}, r)

def main.set(l: L.Link, w: L.Who, -s: L.Side) -> {L.Link.main(L.Link.set(l, w, s)) == L.Link.main(l) : Bool}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def flags.side(-l: L.Link, -m: L.Link, -v: L.Who, +e: {L.Link.side(m, v) == L.Link.side(l, v) : L.Side}) -> Pp9.Flags(l, m, v):
  (Equal.cong(L.Side, Bool, L.Side.runs, L.Link.side(m, v), L.Link.side(l, v), e), Equal.cong(L.Side, Bool, L.Side.is_dead, L.Link.side(m, v), L.Link.side(l, v), e))

def flags.then(-l: L.Link, -m: L.Link, -n: L.Link, -v: L.Who, a: Pp9.Flags(l, m, v), b: Pp9.Flags(m, n, v)) -> Pp9.Flags(l, n, v):
  (r, d) = a
  (s, e) = b
  (Equal.trans(Bool, I.s.runs(n, v), I.s.runs(m, v), I.s.runs(l, v), s, r), Equal.trans(Bool, I.s.dead(n, v), I.s.dead(m, v), I.s.dead(l, v), e, d))

# from the end of the side on
def dies(+l: L.Link, +w: L.Who) -> Fg9.On(L.Link.set(l, w, L.Side.end(L.Link.side(l, w))), L.Link.died(l, w)):
  +s = {L.Link.side(l, w) : L.Side}
  +a = {L.Link.set(l, w, L.Side.end(s)) : L.Link}
  +m = {L.Link.end_all(Tr.Tree.keys(~Unit, L.Side.work(s)), a) : L.Link}
  +open = {L.Side.open(L.Link.side(m, w)) : L.Dict(U32)}
  +b = {L.Link.close_all(L.Tickets.calls(Tr.Tree.keys(~U32, open), open), m) : L.Link}
  +c = {L.Link.lose_all(L.Tickets.calls(Tr.Tree.keys(~U32, L.Side.keys(s)), L.Side.keys(s)), b) : L.Link}
  Fg9.then(a, c, L.Link.unheld_all(Tr.Tree.keys(~U32, L.View.has(L.Side.view(s))), c), Fg9.then(a, b, c, Fg9.then(a, m, b, Fg9.end_all(Tr.Tree.keys(~Unit, L.Side.work(s)), a),
    Fg9.close_all(L.Tickets.calls(Tr.Tree.keys(~U32, open), open), m)), Fg9.lose_all(L.Tickets.calls(Tr.Tree.keys(~U32, L.Side.keys(s)), L.Side.keys(s)), b)), Fm9.unheld_all(Tr.Tree.keys(~U32, L.View.has(L.Side.view(s))), c))

def end.runs(s: L.Side) -> BE(L.Side.runs(L.Side.end(s)), False{}):
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def end.dead(s: L.Side) -> BE(L.Side.is_dead(L.Side.end(s)), True{}):
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def off.runs(s: L.Side) -> BE(L.Side.runs(L.Side.with_runs(s, False{})), False{}):
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def off.dead(s: L.Side) -> BE(L.Side.is_dead(L.Side.with_runs(s, False{})), L.Side.is_dead(s)):
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def at.runs(+l: L.Link, +w: L.Who, -s: L.Side, -b: Bool, e: BE(L.Side.runs(s), b)) -> BE(I.s.runs(L.Link.set(l, w, s), w), b):
  Equal.trans(Bool, I.s.runs(L.Link.set(l, w, s), w), L.Side.runs(s), b, Equal.cong(L.Side, Bool, L.Side.runs, L.Link.side(L.Link.set(l, w, s), w), s, side.set(l, w, s)), e)

def at.dead(+l: L.Link, +w: L.Who, -s: L.Side, -b: Bool, e: BE(L.Side.is_dead(s), b)) -> BE(I.s.dead(L.Link.set(l, w, s), w), b):
  Equal.trans(Bool, I.s.dead(L.Link.set(l, w, s), w), L.Side.is_dead(s), b, Equal.cong(L.Side, Bool, L.Side.is_dead, L.Link.side(L.Link.set(l, w, s), w), s, side.set(l, w, s)), e)

def Died.calm(-u: Unit) -> Pp9.Died.calm(u):
  +l => +w => +r =>
    +s = {L.Side.end(L.Link.side(l, w)) : L.Side}
    +a = {L.Link.set(l, w, s) : L.Link}
    +m = {L.Link.died(l, w) : L.Link}
    (Equal.trans(Bool, L.Link.main(m), L.Link.main(a), L.Link.main(l), main.eq(a, m, dies(l, w)), main.set(l, w, s)), (Gm9.died(l, w),
      (Equal.trans(Bool, I.s.dead(m, w), I.s.dead(a, w), True{}, dead.eq(a, m, w, dies(l, w)), at.dead(l, w, s, True{}, end.dead(L.Link.side(l, w)))),
      (Equal.trans(Bool, I.s.runs(m, w), I.s.runs(a, w), False{}, runs.eq(a, m, w, dies(l, w)), at.runs(l, w, s, False{}, end.runs(L.Link.side(l, w)))),
      (flags.then(l, a, m, L.Who.other(w), flags.side(l, a, L.Who.other(w), side.other(l, w, s)), flags(a, m, L.Who.other(w), dies(l, w))),
        flags.then(l, a, m, L.Who.out{}, flags.side(l, a, L.Who.out{}, side.out(l, w, s, r)), flags(a, m, L.Who.out{}, dies(l, w))))))))

def Taken.calm(-u: Unit) -> Pp9.Taken.calm(u):
  +l => +w => r =>
    +s = {L.Side.with_runs(L.Link.side(l, w), False{}) : L.Side}
    (main.set(l, w, s), (Gr9.taken(l, w), (at.runs(l, w, s, False{}, off.runs(L.Link.side(l, w))), (at.dead(l, w, s, L.Side.is_dead(L.Link.side(l, w)), off.dead(L.Link.side(l, w))),
      (flags.side(l, L.Link.taken(l, w), L.Who.other(w), side.other(l, w, s)), flags.side(l, L.Link.taken(l, w), L.Who.out{}, side.out(l, w, s, r)))))))
