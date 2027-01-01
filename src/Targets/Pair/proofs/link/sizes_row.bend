# The row that a role gets is not longer than Row.most
# ====================================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../shared/target.bend as T
import ../../Model/impl.bend as F
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
import ./inv.bend as I
import ./every.bend as Ev
import ./sizes.bend as Sz
import ./turns.bend as Tu
import ./lessens.bend as Le0
import ./tally.bend as Ta
import ./tally_row.bend as Tw
import ./tally_evict.bend as Te
import ./most.bend as M

def Le(-a: Nat, -b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def Bs() -> Data:
  T.Bytes()

# Blocks
# ------

def Sent() -> Data:
  List<&2, Ro.Slice<T.Bytes()>>

def of(ss: Ta.Slices(), +h: Sz.Heap()) -> Sent():
  Ne.Slices.of(~T.Bytes(), ~Nil{}, ss, h)

def of.length(ss: Ta.Slices(), +h: Sz.Heap()) -> {List.length(&2, Ta.Slice(), ss) == List.length(&2, Ro.Slice<T.Bytes()>, of(ss, h)) : Nat}:
  match ss:
    case Nil{}:
      {==}
    case Con{Ro.Slice{_, _, _}, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Ta.Slice(), rest), List.length(&2, Ro.Slice<T.Bytes()>, of(rest, h)), of.length(rest, h))

# n names of children, a body of s bytes
def slice.le(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +l: Nat, +k: Nat, +s: Nat, +w: Nat, +t: Nat,
  ha: Le(a, Nat.add(5n, b)), hb: Le(b, 1n+Nat.add(Nat.mul(6n, k), c)), hc: Le(c, 1n+Nat.add(Nat.mul(2n, s), d)), hd: Le(Nat.add(l, d), Nat.add(Nat.mul(2n, w), t))) ->
  Le(1n+Nat.add(l, a), Nat.add(Nat.mul(2n, Nat.add(Nat.add(s, Nat.add(32n, Nat.mul(5n, k))), w)), t)):
  Li.lin([a, b, c, d, l, k, s, w, t],
    [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{5n}}, Li.Ex.v{2n}}}},
      Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{6n}}, Li.Ex.v{3n}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{7n}}, Li.Ex.v{8n}}}],
    Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{0n}}},
    Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.mul{5n, Li.Ex.v{5n}}}}, Li.Ex.v{7n}}}, Li.Ex.v{8n}}, {==}, Tuple{ha, Tuple{hb, Tuple{hc, Tuple{hd, {==}}}}})

# LAW: the bytes of blocks, with one more for each
def slices(ss: Ta.Slices(), +h: Sz.Heap(), +tail: Bs(), f: Ta.Fits(h, ss)) -> Le(Nat.add(List.length(&2, Ta.Slice(), ss), Ro.size(Ro.Slices.put(of(ss, h), tail))), Nat.add(Nat.mul(2n, Ta.weight(ss)), Ro.size(tail))):
  match ss f:
    case Nil{} _:
      K.le.refl(Ro.size(tail))
    case Con{Ro.Slice{+cell, +kids, L.Body{+n, +size}}, +rest} Tuple{f1, f2}:
      +body = Ne.Body.of(~T.Bytes(), ~Nil{}, h, L.Body{n, size})
      +r3 = Ro.Slices.put(of(rest, h), tail)
      +r2 = Ro.Bytes.put(body, r3)
      +r1 = Ro.Names.list(kids, r2)
      slice.le(Ro.size(Ro.Name.put(cell, r1)), Ro.size(r1), Ro.size(r2), Ro.size(r3), List.length(&2, Ta.Slice(), rest), M.len(kids), size, Ta.weight(rest), Ro.size(tail),
        M.name(cell, r1), M.list(kids, r2), M.bytes(body, r3, size, f1), slices(rest, h, tail, f2))

def handle(+root: U32, +ss: Ta.Slices(), +h: Sz.Heap(), +tail: Bs(), f: Ta.Fits(h, ss)) -> Le(Ro.size(Ro.Handle.put(Ro.Handle{root, of(ss, h)}, tail)), Nat.add(6n, Nat.add(Nat.mul(2n, Ta.weight(ss)), Ro.size(tail)))):
  +n = List.length(&2, Ta.Slice(), ss)
  +r2 = Ro.Slices.put(of(ss, h), tail)
  %of.length(ss, h) : Le(Ro.size(Ro.Name.put(root, F.Field.put(_, r2))), Nat.add(6n, Nat.add(Nat.mul(2n, Ta.weight(ss)), Ro.size(tail))))
  +r1 = F.Field.put(n, r2)
  Li.lin([Ro.size(Ro.Name.put(root, r1)), Ro.size(r1), n, Ro.size(r2), Ta.weight(ss), Ro.size(tail)],
    [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{5n}}}],
    Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{5n}}}, {==}, Tuple{M.name(root, r1), Tuple{M.number(n, r2), Tuple{slices(ss, h, tail, f), {==}}}})

# Commands
# --------

# the commands that say nothing of a call
def Odd.bytes(p: L.Put) -> Nat:
  match p:
    case L.Put.say{s}:
      2n+Nat.mul(2n, Sz.Word.size(Some{s}))
    case L.Put.evict{ks}:
      2n+Nat.mul(6n, M.len(ks))
    case _:
      0n

def Odds.bytes(ps: Ta.Puts()) -> Nat:
  match ps:
    case Nil{}:
      0n
    case Con{p, rest}:
      Nat.add(Odd.bytes(p), Odds.bytes(rest))

def Odd.fits(-h: Sz.Heap(), p: L.Put) -> Data:
  match p:
    case L.Put.say{s}:
      Sz.Word.fits(h, Some{s})
    case _:
      Unit

def Odds.fit(-h: Sz.Heap(), ps: Ta.Puts()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{p, rest}:
      K.P2(Odd.fits(h, p), Odds.fit(h, rest))

def Put.most(+p: L.Put, +n: Nat) -> Nat:
  Nat.add(Nat.mul(12n, Ta.Put.count(p)), Nat.add(Nat.mul(2n, Ta.weight(Ta.Put.slices(p))), Nat.add(Odd.bytes(p), n)))

def say(p: L.Put, +h: Sz.Heap()) -> Ro.Say<T.Bytes()>:
  Ne.Say.of(~T.Bytes(), ~Nil{}, L.Put.say(p), h)

def long.le(+a: Nat, +b: Nat, +w: Nat, +t: Nat, h: Le(a, Nat.add(5n, b)), g: Le(b, Nat.add(6n, Nat.add(Nat.mul(2n, w), t)))) -> Le(1n+a, Nat.add(12n, Nat.add(Nat.mul(2n, w), Nat.add(0n, t)))):
  Li.lin([a, b, w, t], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.v{3n}}}}],
    Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.v{3n}}}}, {==}, Tuple{h, Tuple{g, {==}}})

def short.le(+a: Nat, +t: Nat, h: Le(a, Nat.add(5n, t))) -> Le(1n+a, Nat.add(12n, Nat.add(0n, Nat.add(0n, t)))):
  Li.lin([a, t], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{12n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.v{1n}}}}, {==}, Tuple{h, {==}})

def word.bytes(+h: Sz.Heap(), b: L.Body, +tail: Bs(), f: Sz.Body.fits(h, b)) -> Le(Ro.size(Ro.Bytes.put(Ne.Body.of(~T.Bytes(), ~Nil{}, h, b), tail)), 1n+Nat.add(Nat.mul(2n, Sz.Body.size(b)), Ro.size(tail))):
  match b:
    case L.Body{+n, +size}:
      M.bytes(Ne.Body.of(~T.Bytes(), ~Nil{}, h, L.Body{n, size}), tail, size, f)

def no.word(-G: Type, -s: Ro.Say<L.Body>, h: {Some{s} == None{} : Maybe<&2, Ro.Say<L.Body>>}) -> G:
  K.none.some(Ro.Say<L.Body>, G, s, Equal.sym(Maybe<&2, Ro.Say<L.Body>>, Some{s}, None{}, h))

# LAW: the bytes of one command
def put(p: L.Put, +h: Sz.Heap(), +tail: Bs(), f: Ta.Fits(h, Ta.Put.slices(p)), g: Odd.fits(h, p)) -> Le(Ro.size(Ro.Say.put(say(p, h), tail)), Put.most(p, Ro.size(tail))):
  match p:
    case L.Put.call{_, +c, +cell, +ss}:
      +r1 = Ro.Handle.put(Ro.Handle{cell, of(ss, h)}, tail)
      long.le(Ro.size(Ro.Name.put(c, r1)), Ro.size(r1), Ta.weight(ss), Ro.size(tail), M.name(c, r1), handle(cell, ss, h, tail, f))
    case L.Put.value{+t, +cell, +ss}:
      +r1 = Ro.Handle.put(Ro.Handle{cell, of(ss, h)}, tail)
      long.le(Ro.size(Ro.Name.put(t, r1)), Ro.size(r1), Ta.weight(ss), Ro.size(tail), M.name(t, r1), handle(cell, ss, h, tail, f))
    case L.Put.stop{+c}:
      short.le(Ro.size(Ro.Name.put(c, tail)), Ro.size(tail), M.name(c, tail))
    case L.Put.local{+t}:
      short.le(Ro.size(Ro.Name.put(t, tail)), Ro.size(tail), M.name(t, tail))
    case L.Put.evict{+ks}:
      M.list(ks, tail)
    case L.Put.say{Ro.Say.begin{+b}}:
      word.bytes(h, b, tail, Sz.exact.fits(h, b, g))
    case L.Put.say{Ro.Say.response{+b}}:
      word.bytes(h, b, tail, Sz.exact.fits(h, b, g))
    case L.Put.say{Ro.Say.submit{+t, +x}}:
      no.word(Le(Ro.size(Ro.Say.put(say(L.Put.say{Ro.Say.submit{t, x}}, h), tail)), Put.most(L.Put.say{Ro.Say.submit{t, x}}, Ro.size(tail))), Ro.Say.submit{t, x}, g)
    case L.Put.say{Ro.Say.cancel{+t}}:
      no.word(Le(Ro.size(Ro.Say.put(say(L.Put.say{Ro.Say.cancel{t}}, h), tail)), Put.most(L.Put.say{Ro.Say.cancel{t}}, Ro.size(tail))), Ro.Say.cancel{t}, g)
    case L.Put.say{Ro.Say.local{+t}}:
      no.word(Le(Ro.size(Ro.Say.put(say(L.Put.say{Ro.Say.local{t}}, h), tail)), Put.most(L.Put.say{Ro.Say.local{t}}, Ro.size(tail))), Ro.Say.local{t}, g)
    case L.Put.say{Ro.Say.value{+t, +x}}:
      no.word(Le(Ro.size(Ro.Say.put(say(L.Put.say{Ro.Say.value{t, x}}, h), tail)), Put.most(L.Put.say{Ro.Say.value{t, x}}, Ro.size(tail))), Ro.Say.value{t, x}, g)
    case L.Put.say{Ro.Say.evict{+ks}}:
      no.word(Le(Ro.size(Ro.Say.put(say(L.Put.say{Ro.Say.evict{ks}}, h), tail)), Put.most(L.Put.say{Ro.Say.evict{ks}}, Ro.size(tail))), Ro.Say.evict{ks}, g)
    case L.Put.say{Ro.Say.welcome{+b}}:
      no.word(Le(Ro.size(Ro.Say.put(say(L.Put.say{Ro.Say.welcome{b}}, h), tail)), Put.most(L.Put.say{Ro.Say.welcome{b}}, Ro.size(tail))), Ro.Say.welcome{b}, g)

# The row
# -------

def Rows() -> Data:
  List<&2, Ro.Say<L.Body>>

def bytes(ss: Rows(), h: Sz.Heap()) -> Bs():
  Ro.Says.bytes(Ne.Says.of(~T.Bytes(), ~Nil{}, ss, h))

def Row.most(+ps: Ta.Puts(), +n: Nat) -> Nat:
  Nat.add(Nat.mul(12n, Ta.count(ps)), Nat.add(Nat.mul(2n, Ta.load(ps)), Nat.add(Odds.bytes(ps), n)))

def next.le(+x: Nat, +y: Nat, +t: Nat, +c: Nat, +w: Nat, +o: Nat, +c2: Nat, +w2: Nat, +o2: Nat,
  h: Le(x, Nat.add(Nat.mul(12n, c2), Nat.add(Nat.mul(2n, w2), Nat.add(o2, y)))), g: Le(y, Nat.add(Nat.mul(12n, c), Nat.add(Nat.mul(2n, w), Nat.add(o, t))))) ->
  Le(x, Nat.add(Nat.mul(12n, Nat.add(c, c2)), Nat.add(Nat.mul(2n, Nat.add(w, w2)), Nat.add(Nat.add(o, o2), t)))):
  Li.lin([x, y, t, c, w, o, c2, w2, o2],
    [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{6n}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{7n}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.v{1n}}}}},
      Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{2n}}}}}],
    Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{12n, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{6n}}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{7n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{8n}}, Li.Ex.v{2n}}}}, {==}, Tuple{h, Tuple{g, {==}}})

# LAW: the bytes of a row, by its commands
def puts(ps: Ta.Puts(), +rows: Rows(), +h: Sz.Heap(), f: Ta.Loads.fit(h, ps), g: Odds.fit(h, ps)) -> Le(Ro.size(bytes(L.Puts.says(ps, rows), h)), Row.most(ps, Ro.size(bytes(rows, h)))):
  match ps f g:
    case Nil{} _ _:
      K.le.refl(Ro.size(bytes(rows, h)))
    case Con{+p, +rest} Tuple{f1, f2} Tuple{g1, g2}:
      +more = {Con{L.Put.say(p), rows} : Rows()}
      next.le(Ro.size(bytes(L.Puts.says(rest, more), h)), Ro.size(bytes(more, h)), Ro.size(bytes(rows, h)), Ta.Put.count(p), Ta.weight(Ta.Put.slices(p)), Odd.bytes(p), Ta.count(rest), Ta.load(rest), Odds.bytes(rest),
        puts(rest, more, h, f2, g2), put(p, h, bytes(rows, h), f1, g1))

# The other commands of a row stay the ones of its start
# ------------------------------------------------------

def other.bytes(p: L.Put, +rest: Ta.Puts()) -> {Odds.bytes(Ta.other(p, rest)) == Nat.add(Odd.bytes(p), Odds.bytes(rest)) : Nat}:
  match p:
    case L.Put.say{_}:
      {==}
    case L.Put.evict{_}:
      {==}
    case L.Put.call{_, _, _, _}:
      {==}
    case L.Put.stop{_}:
      {==}
    case L.Put.value{_, _, _}:
      {==}
    case L.Put.local{_}:
      {==}

def others.bytes(ps: Ta.Puts()) -> {Odds.bytes(Ta.others(ps)) == Odds.bytes(ps) : Nat}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      Equal.trans(Nat, Odds.bytes(Ta.other(p, Ta.others(rest))), Nat.add(Odd.bytes(p), Odds.bytes(Ta.others(rest))), Nat.add(Odd.bytes(p), Odds.bytes(rest)), other.bytes(p, Ta.others(rest)),
        Equal.cong(Nat, Nat, n => Nat.add(Odd.bytes(p), n), Odds.bytes(Ta.others(rest)), Odds.bytes(rest), others.bytes(rest)))

def other.fits(p: L.Put, -rest: Ta.Puts(), -h: Sz.Heap(), a: Odds.fit(h, Ta.other(p, rest))) -> K.P2(Odd.fits(h, p), Odds.fit(h, rest)):
  match p:
    case L.Put.say{_}:
      a
    case L.Put.evict{_}:
      a
    case L.Put.call{_, _, _, _}:
      Tuple{Unit{}, a}
    case L.Put.stop{_}:
      Tuple{Unit{}, a}
    case L.Put.value{_, _, _}:
      Tuple{Unit{}, a}
    case L.Put.local{_}:
      Tuple{Unit{}, a}

def fits.then(-p: L.Put, -rest: Ta.Puts(), -os: Ta.Puts(), -h: Sz.Heap(), a: K.P2(Odd.fits(h, p), Odds.fit(h, os)), ih: Odds.fit(h, os) -> Odds.fit(h, rest)) -> Odds.fit(h, Con{p, rest}):
  match a:
    case Tuple{b, c}:
      Tuple{b, ih(c)}

def others.fit(ps: Ta.Puts(), -h: Sz.Heap(), a: Odds.fit(h, Ta.others(ps))) -> Odds.fit(h, ps):
  match ps:
    case Nil{}:
      Unit{}
    case Con{+p, +rest}:
      fits.then(p, rest, Ta.others(rest), h, other.fits(p, Ta.others(rest), h, a), b => others.fit(rest, h, b))

# The word of the user
# --------------------

def Heard() -> Data:
  Maybe<&2, Ro.Say<L.Body>>

def words(u: Heard()) -> Ta.Puts():
  match u:
    case Some{s}:
      [L.Put.say{s}]
    case None{}:
      Nil{}

def words.fit(u: Heard(), -h: Sz.Heap(), f: Sz.Word.fits(h, u)) -> Odds.fit(h, words(u)):
  match u:
    case Some{_}:
      Tuple{f, Unit{}}
    case None{}:
      Unit{}

def words.bytes(u: Heard()) -> Le(Odds.bytes(words(u)), 2n+Nat.mul(2n, Sz.Word.size(u))):
  match u:
    case Some{+s}:
      +n = {2n+Nat.mul(2n, Sz.Word.size(Some{s})) : Nat}
      Li.lin([n], Nil{}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.v{0n}, {==}, {==})
    case None{}:
      {==}

def said(l: L.Link, -ns: L.Us()) -> {Le0.still(L.Link.gone_too(l, ns)) == Le0.still(l) : Le0.Still}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def said.calls(l: L.Link, -ns: L.Us()) -> {L.Link.calls(l) == L.Link.calls(L.Link.gone_too(l, ns)) : Tu.Calls()}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def Begin(+l: L.Link, +cap: Nat, u: Heard()) -> Ta.Start:
  Ta.Start{Le0.still(l), cap, Sz.turns(l), words(u)}

# m: the link when nothing is in the queues of the side
def user(u: Heard(), +l: L.Link, +m: L.Link, +cap: Nat, -o: Bool, -h: Sz.Heap(), d: Le0.Down(l, m)) -> Ta.Tally(h, Begin(l, cap, u), L.Line.user(L.Line{m, Nil{}, cap, o}, u)):
  match u d:
    case Some{+s} Tuple{e, g}:
      +ns = {L.Say.body(s) : L.Us()}
      Tuple{Equal.trans(Le0.Still, Le0.still(L.Link.gone_too(m, ns)), Le0.still(m), Le0.still(l), said(m, ns), e), Tuple{K.le.refl(cap), Tuple{(%said.calls(m, ns) : Le(I.sum(~L.Call, ~Sz.Call.turns, _, 0), Sz.turns(l)); Tu.total.le(L.Link.calls(m), L.Link.calls(l), g)), Tuple{{==}, Tuple{Unit{}, Unit{}}}}}}
    case None{} Tuple{e, g}:
      Tuple{e, Tuple{K.le.refl(cap), Tuple{Tu.total.le(L.Link.calls(m), L.Link.calls(l), g), Tuple{{==}, Unit{}}}}}

# LAW: all that a side hears, from an empty row on
def line(+l: L.Link, +w: L.Who, +cap: Nat, +o: Bool, -h: Sz.Heap(), f: Sz.Shapes.fit(h, l)) -> Ta.Tally(h, Begin(l, cap, L.Side.user(L.Link.side(l, w))), L.Link.line(w, L.Line{l, Nil{}, cap, o})):
  +s = {L.Link.side(l, w) : L.Side}
  +m = {L.Link.set(l, w, L.Side.unheard(s)) : L.Link}
  Tw.line(Begin(l, cap, L.Side.user(s)), w, L.Line{l, Nil{}, cap, o}, h, f, user(L.Side.user(s), l, m, cap, o, h, Le0.set(l, w, L.Side.unheard(s), Le0.unheard(s))))

# The end of the row
# ------------------

def row.le(+n: Nat, +c: Nat, +w: Nat, +o: Nat, +k: Nat, +cap: Nat, +u: Nat, +turns: Nat, +room: Nat, +left: Nat,
  h: Le(n, Nat.add(Nat.mul(12n, c), Nat.add(Nat.mul(2n, w), Nat.add(Nat.add(2n+Nat.mul(6n, k), o), 1n)))), hc: Le(Nat.add(c, left), turns), hw: Le(Nat.add(w, room), cap), ho: Le(o, 2n+Nat.mul(2n, u)), hk: Le(Nat.mul(5n, k), cap)) ->
  Le(n, Sz.Row.most(cap, u, turns)):
  Li.lin([n, c, w, o, k, cap, u, turns, room, left],
    [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.mul{6n, Li.Ex.v{4n}}}, Li.Ex.v{3n}}, Li.Ex.k{1n}}}}},
      Li.Hy{12n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{9n}}, Li.Ex.v{7n}}, Li.Hy{2n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{8n}}, Li.Ex.v{5n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.mul{2n, Li.Ex.v{6n}}}},
      Li.Hy{2n, Li.Ex.mul{5n, Li.Ex.v{4n}}, Li.Ex.v{5n}}],
    Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{6n}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{5n}}, Li.Ex.mul{12n, Li.Ex.v{7n}}}}}, {==}, Tuple{h, Tuple{hc, Tuple{hw, Tuple{ho, Tuple{hk, {==}}}}}})

# the cells that are given up come last
def ended(ks: L.Us(), +rev: Ta.Puts(), +h: Sz.Heap(), f: Ta.Loads.fit(h, rev), g: Odds.fit(h, rev)) ->
  Le(Ro.size(bytes(L.Puts.says(L.Puts.evict(ks, rev), Nil{}), h)), Nat.add(Nat.mul(12n, Ta.count(rev)), Nat.add(Nat.mul(2n, Ta.load(rev)), Nat.add(Nat.add(2n+Nat.mul(6n, M.len(ks)), Odds.bytes(rev)), 1n)))):
  match ks:
    case Nil{}:
      +n = Ro.size(bytes(L.Puts.says(rev, Nil{}), h))
      Li.lin([n, Ta.count(rev), Ta.load(rev), Odds.bytes(rev)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{1n}}}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{12n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{3n}}, Li.Ex.k{1n}}}}, {==}, Tuple{puts(rev, Nil{}, h, f, g), {==}})
    case Con{+k, +rest}:
      puts(Con{L.Put.evict{Con{k, rest}}, rev}, Nil{}, h, Tuple{Unit{}, f}, Tuple{Unit{}, g})

def odds(+u: Heard(), +rev: Ta.Puts(), e: {Ta.others(rev) == words(u) : Ta.Puts()}) -> Le(Odds.bytes(rev), 2n+Nat.mul(2n, Sz.Word.size(u))):
  %others.bytes(rev) : Le(_, 2n+Nat.mul(2n, Sz.Word.size(u)))
  %Equal.sym(Ta.Puts(), Ta.others(rev), words(u), e) : Le(Odds.bytes(_), 2n+Nat.mul(2n, Sz.Word.size(u)))
  words.bytes(u)

def start.if(y: L.Line, +l: L.Link, +m: L.Link, +rev: Ta.Puts(), +room: Nat, +u: Heard(), +w: L.Who, +h: Sz.Heap(), +fu: Sz.Word.fits(h, u), +cap: Nat, +ec: {L.Link.cap(m) == cap : Nat},
  a: Ta.Tally(h, Begin(l, cap, u), L.Line{m, rev, room, True{}}), b: Te.Evicts(m, rev, room, y)) -> Sz.Row.fits(h, Sz.Launch.row(L.Line.start.if(True{}, y, w)), Sz.Row.most(cap, Sz.Word.size(u), Sz.turns(l))):
  match y a b:
    case L.Line{+k, +rev2, +room2, _} Tuple{_, Tuple{a2, Tuple{a3, Tuple{+a4, a5}}}} Tuple{_, Tuple{_, Tuple{+ks, Tuple{+e, hk}}}}:
      %Equal.sym(Ta.Puts(), rev2, L.Puts.evict(ks, rev), e) : Le(Ro.size(bytes(L.Puts.says(_, Nil{}), h)), Sz.Row.most(cap, Sz.Word.size(u), Sz.turns(l)))
      row.le(Ro.size(bytes(L.Puts.says(L.Puts.evict(ks, rev), Nil{}), h)), Ta.count(rev), Ta.load(rev), Odds.bytes(rev), M.len(ks), cap, Sz.Word.size(u), Sz.turns(l), room, Sz.turns(m),
        ended(ks, rev, h, a5, others.fit(rev, h, (%Equal.sym(Ta.Puts(), Ta.others(rev), words(u), a4) : Odds.fit(h, _); words.fit(u, h, fu)))), a3, a2, odds(u, rev, a4), (%ec : Le(Nat.mul(5n, M.len(ks)), _); hk))

def Still.cap(s: Le0.Still) -> Nat:
  match s:
    case Le0.Still{_, x, _, _}:
      x

def tally.cap(-h: Sz.Heap(), +l: L.Link, u: Heard(), -cap: Nat, +m: L.Link, -rev: Ta.Puts(), -room: Nat, -o: Bool, a: Ta.Tally(h, Begin(l, cap, u), L.Line{m, rev, room, o})) -> {L.Link.cap(m) == L.Link.cap(l) : Nat}:
  match a:
    case Tuple{e, _}:
      Equal.cong(Le0.Still, Nat, s => Still.cap(s), Le0.still(m), Le0.still(l), e)

def start(x: L.Line, +l: L.Link, +u: Heard(), +w: L.Who, +h: Sz.Heap(), +fu: Sz.Word.fits(h, u), +a: Ta.Tally(h, Begin(l, L.Link.cap(l), u), x)) -> Sz.Row.fits(h, Sz.Launch.row(L.Line.start(x, w)), Sz.Row.most(L.Link.cap(l), Sz.Word.size(u), Sz.turns(l))):
  match x:
    case L.Line{+m, +rev, +room, True{}}:
      start.if(L.Line.evict(L.Line{m, rev, room, True{}}, w), l, m, rev, room, u, w, h, fu, L.Link.cap(l), tally.cap(h, l, u, L.Link.cap(l), m, rev, room, True{}, a), a, Te.evict(m, rev, room, True{}, w))
    case L.Line{_, _, _, False{}}:
      Unit{}

def launch.if(b: Bool, +l: L.Link, +w: L.Who, +h: Sz.Heap(), f: Sz.Shapes.fit(h, l), fu: Sz.Word.fits(h, L.Side.user(L.Link.side(l, w)))) ->
  Sz.Row.fits(h, Sz.Launch.row(L.Link.launch.if(b, l, w)), Sz.Row.most(L.Link.cap(l), Sz.Word.size(L.Side.user(L.Link.side(l, w))), Sz.turns(l))):
  match b:
    case True{}:
      +o = {L.Wait.is_none(L.Side.wait(L.Link.side(l, w))) : Bool}
      start(L.Link.line(w, L.Line{l, Nil{}, L.Link.cap(l), o}), l, L.Side.user(L.Link.side(l, w)), w, h, fu, line(l, w, L.Link.cap(l), o, h, f))
    case False{}:
      Unit{}

# LAW: the row that a role gets
def row(+l: L.Link, +w: L.Who, +h: Sz.Heap()) -> Sz.Row.law(l, w, h):
  f => fu => launch.if(L.Link.is_ready(l, w), l, w, h, f, fu)
