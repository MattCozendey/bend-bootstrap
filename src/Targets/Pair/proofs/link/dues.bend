# From the due of a pair to the due of its two roles, and back
# ============================================================
#
# Due (role.bend) names a fuel, a longest row and a largest message. The pair gives each role longest rows (Long) that the role can have a fuel for, and says
# messages of its own that are not larger than Said. Neither depends on the state: a number is below 2^32, so 4 times that is more than what can be said of all calls.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/amount.bend as Am
import ../../../shared/target.bend as T
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
import ./inv.bend as I
import ./whole.bend as W
import ./totals.bend as To
import ./sizes.bend as Sz
import ./sizes_row.bend as Sr
import ./sizes_out.bend as So
import ./most.bend as M
import ./fields.bend as Fi
import ./lessens.bend as Le0

def Le(-a: Nat, -b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

# The free numbers bound the turns
# --------------------------------

def turns.one(+n: U32, +x: L.Call) -> Le(Sz.Call.turns(n, x), Nat.mul(4n, 1n)):
  match x:
    case L.Call{_, _, _, _, _, True{}, L.Runs.none{}, _, _, _}:
      {==}
    case L.Call{_, _, _, _, _, True{}, L.Runs.new{_}, _, _, _}:
      {==}
    case L.Call{_, _, _, _, _, True{}, L.Runs.at{_}, _, _, _}:
      {==}
    case L.Call{_, _, _, _, _, True{}, L.Runs.stop{_}, _, _, _}:
      {==}
    case L.Call{_, _, _, _, _, False{}, L.Runs.none{}, _, _, _}:
      {==}
    case L.Call{_, _, _, _, _, False{}, L.Runs.new{_}, _, _, _}:
      {==}
    case L.Call{_, _, _, _, _, False{}, L.Runs.at{_}, _, _, _}:
      {==}
    case L.Call{_, _, _, _, _, False{}, L.Runs.stop{_}, _, _, _}:
      {==}

def node.le(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +e: Nat, h: Le(a, Nat.mul(4n, 1n)), g: Le(b, Nat.mul(4n, d)), k: Le(c, Nat.mul(4n, e))) -> Le(Nat.add(a, Nat.add(b, c)), Nat.mul(4n, Nat.add(1n, Nat.add(d, e)))):
  Li.lin([a, b, c, d, e], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{4n, Li.Ex.k{1n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.v{3n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.mul{4n, Li.Ex.v{4n}}}],
    Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}, {==}, Tuple{h, Tuple{g, Tuple{k, {==}}}})

def none.le(+b: Nat, +c: Nat, +d: Nat, +e: Nat, g: Le(b, Nat.mul(4n, d)), k: Le(c, Nat.mul(4n, e))) -> Le(Nat.add(b, c), Nat.mul(4n, Nat.add(d, e))):
  Li.lin([b, c, d, e], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{4n, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.v{3n}}}],
    Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, {==}, Tuple{g, Tuple{k, {==}}})

def turns.all(t: L.Dict(L.Call)) -> Le(I.sum(~L.Call, ~Sz.Call.turns, t, 0), Nat.mul(4n, W.count(~L.Call, t))):
  match t:
    case Tr.Tree.none{}:
      {==}
    case Tr.Tree.node{None{}, +lo, +hi}:
      none.le(I.sum(~L.Call, ~Sz.Call.turns, lo, 0), I.sum(~L.Call, ~Sz.Call.turns, hi, 0), W.count(~L.Call, lo), W.count(~L.Call, hi), turns.all(lo), turns.all(hi))
    case Tr.Tree.node{Some{+x}, +lo, +hi}:
      node.le(Sz.Call.turns(0, x), I.sum(~L.Call, ~Sz.Call.turns, lo, 0), I.sum(~L.Call, ~Sz.Call.turns, hi, 0), W.count(~L.Call, lo), W.count(~L.Call, hi), turns.one(0, x), turns.all(lo), turns.all(hi))

def few.le(+n: Nat, s: L.Supply, h: W.Names.is(s, n)) -> Le(n, U32.to_nat(L.Supply.top(s))):
  match s:
    case L.Supply{+top, +spare}:
      %h : Le(n, _)
      K.le.add(n, List.length(&2, U32, spare))

def times.le(+a: Nat, +b: Nat, +c: Nat, h: Le(a, Nat.mul(4n, b)), g: Le(b, c)) -> Le(a, Nat.mul(4n, c)):
  Li.lin([a, b, c], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{4n, Li.Ex.v{1n}}}, Li.Hy{4n, Li.Ex.v{1n}, Li.Ex.v{2n}}], Li.Ex.v{0n}, Li.Ex.mul{4n, Li.Ex.v{2n}}, {==}, Tuple{h, Tuple{g, {==}}})

# LAW: Few of sizes.bend
def few.of(+l: L.Link, h: W.Counts(l)) -> Le(Sz.turns(l), Nat.mul(4n, U32.to_nat(L.Supply.top(L.Link.names(l))))):
  match h:
    case Tuple{a, _}:
      times.le(Sz.turns(l), W.count(~L.Call, L.Link.calls(l)), U32.to_nat(L.Supply.top(L.Link.names(l))), turns.all(L.Link.calls(l)), few.le(W.count(~L.Call, L.Link.calls(l)), L.Link.names(l), a))

def few(+l: L.Link) -> Sz.Few(l):
  h => few.of(l, h)

# Without the state
# -----------------

def numbers() -> Nat:
  Q.times2(Nu.n32(), 1n)

def number(x: U32) -> Le(U32.to_nat(x), numbers()):
  match x:
    case U32{+w}:
      K.lt.weak(U32.to_nat(U32{w}), numbers(), Am.to.lt(Nu.n32(), w))

# the most turns that a link has are 4 times that
def turns.limit(+l: L.Link, h: W.Counts(l)) -> Le(Sz.turns(l), Nat.mul(4n, numbers())):
  times.le(Sz.turns(l), U32.to_nat(L.Supply.top(L.Link.names(l))), numbers(), few.of(l, h), number(L.Supply.top(L.Link.names(l))))

# The two bounds. cap: that of the driver, long: the longest row that the pair hears
def Long(+cap: Nat, +long: Nat) -> Nat:
  Sz.Row.most(cap, long, Nat.mul(4n, numbers()))

# most: the largest message of its first role
def Said(+cap: Nat, +most: Nat) -> Nat:
  Sz.Message.most(cap, most, most, Nat.mul(4n, numbers()))

def row.grows(+cap: Nat, +a: Nat, +b: Nat, +n: Nat, +m: Nat, h: Le(a, b), g: Le(n, m)) -> Le(Sz.Row.most(cap, a, n), Sz.Row.most(cap, b, m)):
  Li.lin([cap, a, b, n, m], [Li.Hy{2n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{12n, Li.Ex.v{3n}, Li.Ex.v{4n}}],
    Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.mul{12n, Li.Ex.v{3n}}}}},
    Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.mul{12n, Li.Ex.v{4n}}}}}, {==}, Tuple{h, Tuple{g, {==}}})

def message.grows(+cap: Nat, +q: Nat, +k: Nat, +b: Nat, +n: Nat, +m: Nat, h: Le(q, b), i: Le(k, b), g: Le(n, m)) -> Le(Sz.Message.most(cap, q, k, n), Sz.Message.most(cap, b, b, m)):
  Li.lin([cap, q, k, b, n, m], [Li.Hy{2n, Li.Ex.v{1n}, Li.Ex.v{3n}}, Li.Hy{12n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{32n, Li.Ex.v{4n}, Li.Ex.v{5n}}],
    Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.mul{32n, Li.Ex.v{4n}}}}}},
    Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.mul{32n, Li.Ex.v{5n}}}}}}, {==}, Tuple{h, Tuple{i, Tuple{g, {==}}}})

# A role has the fuel for its row
# -------------------------------

def both.fuel(w: L.Who, a: Nat, b: Nat) -> Nat:
  match w:
    case L.Who.one{}:
      a
    case _:
      b

def one.fuel(w: L.Who, +a: Nat, +b: Nat) -> Le(both.fuel(w, a, b), Nat.max(a, b)):
  match w:
    case L.Who.one{}:
      Mx.max.l(a, b)
    case L.Who.two{}:
      Mx.max.r(a, b)
    case L.Who.out{}:
      Mx.max.r(a, b)

# with a fuel of the pair that has room for the larger one of its roles, and a row that fits
def met(+w: L.Who, +a: Nat, +b: Nat, +f: Nat, +n: Nat, +long: Nat, -m: Nat, -most: Nat, -most2: Nat, +long2: Nat, h: Ro.Due.is_met(Ro.Due{True{}, Nat.max(a, b), long, most}, f, m), g: Le(n, long2)) ->
  Ro.Due.is_met(Ro.Due{True{}, both.fuel(w, a, b), long2, most2}, f, n):
  K.and.i(Nat.is_le(both.fuel(w, a, b), f), Nat.is_le(n, long2), K.le.trans(both.fuel(w, a, b), Nat.max(a, b), f, one.fuel(w, a, b), K.and.l(Nat.is_le(Nat.max(a, b), f), Nat.is_le(m, long), h)), g)

def row.long(m: Maybe<&2, List<&2, Ro.Say<L.Body>>>, -h: Sz.Heap(), +ss: List<&2, Ro.Say<L.Body>>, -n: Nat, a: Sz.Row.fits(h, m, n), e: {m == Some{ss} : Maybe<&2, List<&2, Ro.Say<L.Body>>>}) -> Le(Ro.size(Sr.bytes(ss, h)), n):
  %e : Sz.Row.fits(h, _, n)
  a

# LAW: when the pair has the fuel and the row that its due names, the role w has them too. ss: the row that starts, long: the longest row that the pair hears. The word of the user was in such a row
def role(+l: L.Link, +w: L.Who, +h: Sz.Heap(), +ss: List<&2, Ro.Say<L.Body>>, +a: Nat, +b: Nat, +f: Nat, +long: Nat, -m: Nat, -most: Nat, -most2: Nat, fs: Sz.Shapes.fit(h, l), fw: Sz.Word.fits(h, L.Side.user(L.Link.side(l, w))), c: W.Counts(l),
  +hw: Le(Sz.Word.size(L.Side.user(L.Link.side(l, w))), long), e: {Sz.Launch.row(L.Link.launch(l, w)) == Some{ss} : Maybe<&2, List<&2, Ro.Say<L.Body>>>}, d: Ro.Due.is_met(Ro.Due{True{}, Nat.max(a, b), long, most}, f, m)) ->
  Ro.Due.is_met(Ro.Due{True{}, both.fuel(w, a, b), Long(L.Link.cap(l), long), most2}, f, Ro.size(Sr.bytes(ss, h))):
  +u = {Sz.Word.size(L.Side.user(L.Link.side(l, w))) : Nat}
  met(w, a, b, f, Ro.size(Sr.bytes(ss, h)), long, m, most, most2, Long(L.Link.cap(l), long), d,
    K.le.trans(Ro.size(Sr.bytes(ss, h)), Sz.Row.most(L.Link.cap(l), u, Sz.turns(l)), Long(L.Link.cap(l), long),
      row.long(Sz.Launch.row(L.Link.launch(l, w)), h, ss, Sz.Row.most(L.Link.cap(l), u, Sz.turns(l)), Sr.row(l, w, h)(fs)(fw), e),
      row.grows(L.Link.cap(l), u, long, Sz.turns(l), Nat.mul(4n, numbers()), hw, turns.limit(l, c))))

# The pair keeps to its own largest message
# -----------------------------------------

# LAW: q, k: the request and the names that the first role said. They were in one message of it
def pair(+l: L.Link, +is_last: Bool, -fuel: Nat, -long: Nat, +most: Nat, c: W.Counts(l), hq: Le(Sz.Ask.size(L.Link.ask(l)), most), hk: Le(Sz.named(l), most)) ->
  {Ro.Due.is_kept(Ro.Due{True{}, fuel, long, Said(L.Link.cap(l), most)}, Sz.Out.bytes(L.Link.out_of(l, is_last))) == True{} : Bool}:
  K.le.trans(Sz.Out.bytes(L.Link.out_of(l, is_last)), Sz.Message.most(L.Link.cap(l), Sz.Ask.size(L.Link.ask(l)), Sz.named(l), Sz.turns(l)), Said(L.Link.cap(l), most), So.message(l, is_last),
    message.grows(L.Link.cap(l), Sz.Ask.size(L.Link.ask(l)), Sz.named(l), most, Sz.turns(l), Nat.mul(4n, numbers()), hq, hk, turns.limit(l, c)))

# what the last word of a role says of the pair: the bytes of a request, or how many offers it names
def need(x: Ro.Last) -> Nat:
  match x:
    case Ro.Last.go{}:
      0n
    case Ro.Last.ask{Ro.Spot{_, n}}:
      n
    case Ro.Last.wait{ts}:
      M.len(ts)

def put.more(+xs: M.Bs(), +tail: M.Bs()) -> Le(Ro.size(xs), Ro.size(Ro.Bytes.put(xs, tail))):
  +ys = List.append(&2, Word(8n), xs, tail)
  K.le.trans(Ro.size(xs), Ro.size(ys), Ro.size(Ro.Bytes.put(xs, tail)), (%Equal.sym(Nat, Ro.size(ys), Nat.add(Ro.size(xs), Ro.size(tail)), M.append(xs, tail)) : Le(Ro.size(xs), _); K.le.add(Ro.size(xs), Ro.size(tail))),
    Fi.field.size(Ro.size(xs), ys, ys, K.le.refl(Ro.size(ys))))

def ask.less(+a: Nat, +n: Nat, +e: Nat) -> Le(n, Nat.add(a, Nat.add(n, e))):
  Li.lin([a, n, e], Nil{}, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, {==}, {==})

# LAW: it is in the bytes of the message
def need.less(+es: So.Es(), +ns: So.Ns(), x: Ro.Last) -> Le(need(x), So.Tell.all(Ro.Tell{es, ns, x})):
  match x:
    case Ro.Last.go{}:
      K.le.of_zero(So.Tell.all(Ro.Tell{es, ns, Ro.Last.go{}}))
    case Ro.Last.ask{Ro.Spot{+a, +n}}:
      ask.less(Ro.size(Ro.Tell.bytes(Ro.Tell{es, ns, Ro.Last.ask{Ro.Spot{a, n}}})), n, Ro.Entries.size(es))
    case Ro.Last.wait{+ts}:
      +w = {Ro.Tell{es, ns, Ro.Last.wait{ts}} : Ro.Tell}
      +xs = Ro.Names.put(ts, Ro.Notes.put(ns))
      +r1 = Ro.Names.list(ts, Ro.Notes.put(ns))
      +hd = {Ro.Names.put([3], r1) : M.Bs()}
      K.le.trans(M.len(ts), Ro.size(Ro.Tell.bytes(w)), So.Tell.all(w),
        K.le.trans(M.len(ts), Ro.size(hd), Ro.size(Ro.Tell.bytes(w)),
          K.le.trans(M.len(ts), Ro.size(xs), Ro.size(hd), Fi.names.count(ts, Ro.Notes.put(ns)), K.le.succ(Ro.size(xs), Ro.size(r1), Fi.field.size(M.len(ts), xs, xs, K.le.refl(Ro.size(xs))))),
          put.more(hd, Ro.Entries.put(es))),
        K.le.add(Ro.size(Ro.Tell.bytes(w)), Ro.Tell.size(w)))

def Waits.cs(x: L.Waits) -> L.Us():
  match x:
    case L.Waits{cs, _, _}:
      cs

def waits.add(x: L.Waits, -c: U32, -b: Bool) -> {M.len(Waits.cs(L.Waits.add(x, c, b))) == 1n+M.len(Waits.cs(x)) : Nat}:
  match x:
    case L.Waits{_, _, _}:
      {==}

def waits.of(ts: L.Us(), +l: L.Link, +w: L.Who, +x: L.Waits) -> {M.len(Waits.cs(L.Waits.of(ts, l, w, x))) == Nat.add(M.len(ts), M.len(Waits.cs(x))) : Nat}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      +c = {Maybe.default(&2, U32, L.Link.by_ticket(l, w, t), 0) : U32}
      +b = {Bool.not(L.Answer.is_none(L.Call.answer(L.Link.call(l, c)))) : Bool}
      +y = {L.Waits.add(x, c, b) : L.Waits}
      Equal.trans(Nat, M.len(Waits.cs(L.Waits.of(rest, l, w, y))), Nat.add(M.len(rest), M.len(Waits.cs(y))), 1n+Nat.add(M.len(rest), M.len(Waits.cs(x))), waits.of(rest, l, w, y),
        (%Equal.sym(Nat, M.len(Waits.cs(y)), 1n+M.len(Waits.cs(x)), waits.add(x, c, b)) : {Nat.add(M.len(rest), _) == 1n+Nat.add(M.len(rest), M.len(Waits.cs(x))) : Nat}; K.add.succ(M.len(rest), M.len(Waits.cs(x)))))

def rests.names(s: L.Side, -x: L.Wait, -a: L.Marks(), -f: L.Us()) -> {Le0.names(L.Side.rests(s, x, a, f)) == I.Wait.names(x) : L.Us()}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def waits.names(s: L.Side, x: L.Waits) -> {Le0.names(L.Side.waits(s, x)) == Waits.cs(x) : L.Us()}:
  match x:
    case L.Waits{+cs, +a, +f}:
      rests.names(s, L.Wait.named{cs, cs}, a, f)

def own.set(l: L.Link, -s: L.Side) -> {So.own(L.Link.set(l, L.Who.one{}, s)) == So.Own{L.Link.ask(l), Le0.names(s)} : So.Own}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def own.ask(l: L.Link, -q: Maybe<&2, L.Body>) -> {So.own(L.Link.with_ask(l, q)) == So.Own{q, Le0.names(L.Link.side(l, L.Who.one{}))} : So.Own}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def Small(o: So.Own, -n: Nat) -> Data:
  match o:
    case So.Own{+q, +cs}:
      K.P2(Le(Sz.Ask.size(q), n), Le(M.len(cs), n))

def small.names(o: So.Own, -n: Nat, a: Small(o, n)) -> Le(So.Own.named(o), n):
  match o a:
    case So.Own{_, _} Tuple{_, h}:
      h

def small.set(+l: L.Link, s: L.Side, -x: L.Wait, +n: Nat, ha: {L.Link.ask(l) == None{} : Maybe<&2, L.Body>}, e: {Le0.names(s) == I.Wait.names(x) : L.Us()}, h: Le(M.len(I.Wait.names(x)), n)) -> Small(So.own(L.Link.set(l, L.Who.one{}, s)), n):
  %Equal.sym(So.Own, So.own(L.Link.set(l, L.Who.one{}, s)), So.Own{L.Link.ask(l), Le0.names(s)}, own.set(l, s)) : Small(_, n)
  Tuple{(%Equal.sym(Maybe<&2, L.Body>, L.Link.ask(l), None{}, ha) : Le(Sz.Ask.size(_), n); K.le.of_zero(n)), (%Equal.sym(L.Us(), Le0.names(s), I.Wait.names(x), e) : Le(M.len(_), n); h)}

# LAW: what the pair keeps of the last word of its first role. So `most` of that role bounds what `pair` asks for
def last(x: Ro.Last, +l: L.Link, +q: Maybe<&2, L.Body>, +ha: {L.Link.ask(l) == None{} : Maybe<&2, L.Body>}, hq: Le(Sz.Ask.size(q), need(x))) -> Small(So.own(L.Link.last(x, L.Who.one{}, l, q)), need(x)):
  match x:
    case Ro.Last.go{}:
      +s = {L.Side.rests(L.Link.side(l, L.Who.one{}), L.Wait.none{}, Tr.Tree.none{}, Nil{}) : L.Side}
      small.set(l, s, L.Wait.none{}, 0n, ha, rests.names(L.Link.side(l, L.Who.one{}), L.Wait.none{}, Tr.Tree.none{}, Nil{}), {==})
    case Ro.Last.ask{Ro.Spot{+a, +n}}:
      +s = {L.Side.rests(L.Link.side(l, L.Who.one{}), L.Wait.user{}, Tr.Tree.none{}, Nil{}) : L.Side}
      +m = {L.Link.set(l, L.Who.one{}, s) : L.Link}
      %Equal.sym(So.Own, So.own(L.Link.with_ask(m, q)), So.Own{q, Le0.names(L.Link.side(m, L.Who.one{}))}, own.ask(m, q)) : Small(_, n)
      Tuple{hq, small.names(So.own(m), n, small.set(l, s, L.Wait.user{}, n, ha, rests.names(L.Link.side(l, L.Who.one{}), L.Wait.user{}, Tr.Tree.none{}, Nil{}), K.le.of_zero(n)))}
    case Ro.Last.wait{Nil{}}:
      +s = {L.Side.rests(L.Link.side(l, L.Who.one{}), L.Wait.any{}, Tr.Tree.none{}, Nil{}) : L.Side}
      small.set(l, s, L.Wait.any{}, 0n, ha, rests.names(L.Link.side(l, L.Who.one{}), L.Wait.any{}, Tr.Tree.none{}, Nil{}), {==})
    case Ro.Last.wait{Con{+t, +ts}}:
      +y = {L.Waits.of(Con{t, ts}, l, L.Who.one{}, L.Waits{Nil{}, Tr.Tree.none{}, Nil{}}) : L.Waits}
      +cs = {Waits.cs(y) : L.Us()}
      +n = {M.len(Con{t, ts}) : Nat}
      small.set(l, L.Side.waits(L.Link.side(l, L.Who.one{}), y), L.Wait.named{cs, Nil{}}, n, ha, waits.names(L.Link.side(l, L.Who.one{}), y),
        (%Equal.sym(Nat, M.len(cs), Nat.add(n, 0n), waits.of(Con{t, ts}, l, L.Who.one{}, L.Waits{Nil{}, Tr.Tree.none{}, Nil{}})) : Le(_, n); %Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : Le(_, n); K.le.refl(n)))
