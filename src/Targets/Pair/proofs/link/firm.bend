# What stays when a call goes to somebody
# =======================================
#
# firm: all of a link but its calls, its places, and what a side has of calls that it runs or hears of. For each of these steps the calls after it are those before with one of them changed.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./every.bend as Ev
import ./atoms.bend as At
import ./tables.bend as Tb
import ./rest.bend as Re
import ./talk_steps.bend as Ts

type Still is Data:
  Still{view: L.View, keys: L.Dict(U32), open: L.Dict(U32), wait: L.Wait, awaits: L.Marks(), drops: L.Us(), user: Maybe<&2, Ro.Say<L.Body>>, runs: Bool, is_dead: Bool}

def still(s: L.Side) -> Still:
  match s:
    case L.Side{view, keys, open, _, _, wait, awaits, _, drops, user, _, _, runs, is_dead}:
      Still{view, keys, open, wait, awaits, drops, user, runs, is_dead}

type Firm is Data:
  Firm{main: Bool, cap: Nat, slots: U32, names: L.Supply, shapes: L.Dict(L.Shape), one: Still, two: Still, out: Still, ask: Maybe<&2, L.Body>, asked: L.Us(), loose: L.Us(), gone: L.Us()}

def firm(l: L.Link) -> Firm:
  match l:
    case L.Link{main, cap, slots, names, shapes, _, one, two, out, _, ask, asked, loose, gone}:
      Firm{main, cap, slots, names, shapes, still(one), still(two), still(out), ask, asked, loose, gone}

def Same(-l: L.Link, -m: L.Link) -> Data:
  {firm(m) == firm(l) : Firm}

def then(-l: L.Link, -m: L.Link, -n: L.Link, a: Same(l, m), b: Same(m, n)) -> Same(l, n):
  Equal.trans(Firm, firm(n), firm(m), firm(l), b, a)

def set(l: L.Link, w: L.Who, -s: L.Side, e: {still(s) == still(L.Link.side(l, w)) : Still}) -> Same(l, L.Link.set(l, w, s)):
  match l w:
    case L.Link{main, cap, slots, names, shapes, _, one, two, out, _, ask, asked, loose, gone} L.Who.one{}:
      Equal.cong(Still, Firm, z => Firm{main, cap, slots, names, shapes, z, still(two), still(out), ask, asked, loose, gone}, still(s), still(one), e)
    case L.Link{main, cap, slots, names, shapes, _, one, two, out, _, ask, asked, loose, gone} L.Who.two{}:
      Equal.cong(Still, Firm, z => Firm{main, cap, slots, names, shapes, still(one), z, still(out), ask, asked, loose, gone}, still(s), still(two), e)
    case L.Link{main, cap, slots, names, shapes, _, one, two, out, _, ask, asked, loose, gone} L.Who.out{}:
      Equal.cong(Still, Firm, z => Firm{main, cap, slots, names, shapes, still(one), still(two), z, ask, asked, loose, gone}, still(s), still(out), e)

def put(l: L.Link, -c: U32, -y: L.Call) -> Same(l, L.Link.put(l, c, y)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def still.near(s: L.Side, -x: L.Marks()) -> {still(L.Side.with_near(s, x)) == still(s) : Still}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def still.work(s: L.Side, -c: U32) -> {still(L.Side.add_work(s, c)) == still(s) : Still}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def still.push(s: L.Side, -f: Bool, -x: L.What, -c: U32) -> {still(L.Side.push(s, f, x, c)) == still(s) : Still}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def push.if(b: Bool, +l: L.Link, +w: L.Who, -s: L.Side, e: {still(s) == still(L.Link.side(l, w)) : Still}) -> Same(l, L.Link.push.if(b, l, w, s)):
  match b:
    case True{}:
      {==}
    case False{}:
      set(l, w, s, e)

def push(+l: L.Link, +w: L.Who, +f: Bool, +x: L.What, +c: U32) -> Same(l, L.Link.push(l, w, f, x, c)):
  push.if(L.Side.is_dead(L.Link.side(l, w)), l, w, L.Side.push(L.Link.side(l, w), f, x, c), still.push(L.Link.side(l, w), f, x, c))

def far(+l: L.Link, +w: L.Who, +c: U32) -> Same(l, L.Link.far(l, w, c)):
  set(l, w, L.Side.with_near(L.Link.side(l, w), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(l, w)), c)), still.near(L.Link.side(l, w), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(l, w)), c)))

def work(+l: L.Link, +w: L.Who, +c: U32) -> Same(l, L.Link.set(l, w, L.Side.add_work(L.Link.side(l, w), c))):
  set(l, w, L.Side.add_work(L.Link.side(l, w), c), still.work(L.Link.side(l, w), c))

def nears(+l: L.Link, +w: L.Who, +c: U32) -> Same(l, L.Link.set(l, w, L.Side.with_near(L.Link.side(l, w), L.Marks.add(L.Side.near(L.Link.side(l, w)), c)))):
  set(l, w, L.Side.with_near(L.Link.side(l, w), L.Marks.add(L.Side.near(L.Link.side(l, w)), c)), still.near(L.Link.side(l, w), L.Marks.add(L.Side.near(L.Link.side(l, w)), c)))

# What one reads from it
# ----------------------

def Firm.side(f: Firm, w: L.Who) -> Still:
  match f w:
    case Firm{_, _, _, _, _, a, _, _, _, _, _, _} L.Who.one{}:
      a
    case Firm{_, _, _, _, _, _, a, _, _, _, _, _} L.Who.two{}:
      a
    case Firm{_, _, _, _, _, _, _, a, _, _, _, _} L.Who.out{}:
      a

def side.is(l: L.Link, w: L.Who) -> {Firm.side(firm(l), w) == still(L.Link.side(l, w)) : Still}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def side(+l: L.Link, +m: L.Link, +w: L.Who, e: Same(l, m)) -> {still(L.Link.side(m, w)) == still(L.Link.side(l, w)) : Still}:
  %side.is(m, w) : {_ == still(L.Link.side(l, w)) : Still}
  %side.is(l, w) : {Firm.side(firm(m), w) == _ : Still}
  Equal.cong(Firm, Still, z => Firm.side(z, w), firm(m), firm(l), e)

def Still.seen(s: Still) -> Ts.Seen:
  match s:
    case Still{v, k, o, _, _, _, _, _, _}:
      Ts.Seen{v, k, o}

def seen.is(s: L.Side) -> {Still.seen(still(s)) == Ts.seen(s) : Ts.Seen}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def seen(+l: L.Link, +m: L.Link, +w: L.Who, e: Same(l, m)) -> {Ts.seen(L.Link.side(m, w)) == Ts.seen(L.Link.side(l, w)) : Ts.Seen}:
  %seen.is(L.Link.side(m, w)) : {_ == Ts.seen(L.Link.side(l, w)) : Ts.Seen}
  %seen.is(L.Link.side(l, w)) : {Still.seen(still(L.Link.side(m, w))) == _ : Ts.Seen}
  Equal.cong(Still, Ts.Seen, z => Still.seen(z), still(L.Link.side(m, w)), still(L.Link.side(l, w)), side(l, m, w, e))

def Firm.shapes(f: Firm) -> L.Dict(L.Shape):
  match f:
    case Firm{_, _, _, _, a, _, _, _, _, _, _, _}:
      a

def shapes.is(l: L.Link) -> {Firm.shapes(firm(l)) == L.Link.shapes(l) : L.Dict(L.Shape)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def shapes(+l: L.Link, +m: L.Link, e: Same(l, m)) -> {L.Link.shapes(m) == L.Link.shapes(l) : L.Dict(L.Shape)}:
  %shapes.is(m) : {_ == L.Link.shapes(l) : L.Dict(L.Shape)}
  %shapes.is(l) : {Firm.shapes(firm(m)) == _ : L.Dict(L.Shape)}
  Equal.cong(Firm, L.Dict(L.Shape), z => Firm.shapes(z), firm(m), firm(l), e)

def Firm.main(f: Firm) -> Bool:
  match f:
    case Firm{a, _, _, _, _, _, _, _, _, _, _, _}:
      a

def main.is(l: L.Link) -> {Firm.main(firm(l)) == L.Link.main(l) : Bool}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def main(+l: L.Link, +m: L.Link, e: Same(l, m)) -> {L.Link.main(m) == L.Link.main(l) : Bool}:
  %main.is(m) : {_ == L.Link.main(l) : Bool}
  %main.is(l) : {Firm.main(firm(m)) == _ : Bool}
  Equal.cong(Firm, Bool, z => Firm.main(z), firm(m), firm(l), e)

def Still.dead(s: Still) -> Bool:
  match s:
    case Still{_, _, _, _, _, _, _, _, d}:
      d

def dead.is(s: L.Side) -> {Still.dead(still(s)) == L.Side.is_dead(s) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
