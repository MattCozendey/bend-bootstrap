# Object: how many bytes a code is
# ================================
#
# Object counts the bytes that it writes. Code.size says how many the code xs is, and
# Code.labs how often it names a label: the table of labels gets at most so many more names.

import Base
import ../../shared/leb.bend as Lb
import ../../../../Shared/proofs/kit.bend as Kt
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Np
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../shared/flo.bend as Fo
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../Link/proofs/out.bend as Ou
import ../../../../Compiler/Build/proofs/kit.bend as K

# Tables
# ------

# how many names are in t
def Trie.count(-V: Data, t: Nm.Trie<V>) -> Nat:
  match t:
    case Nm.Trie.empty{}:
      0n
    case Nm.Trie.node{_, _, _, lo, hi}:
      1n+Nat.add(Trie.count(V, lo), Trie.count(V, hi))

def Tabs.labs(t: Ob.Tables) -> Nat:
  match t:
    case Ob.Tables{ls, _, _, _}:
      Trie.count(Ob.Place, ls)

# how many labels are in the table of o
def Labs(o: Ob.Out) -> Nat:
  Tabs.labs(Ou.tabs(o))

def le.mono.l(+a: Nat, +b: Nat, +c: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(Nat.add(a, c), Nat.add(b, c)) == True{} : Bool}:
  %Kt.add.comm(c, a) : {Nat.is_le(_, Nat.add(b, c)) == True{} : Bool}
  %Kt.add.comm(c, b) : {Nat.is_le(Nat.add(c, a), _) == True{} : Bool}
  Kt.le.mono(c, a, b, h)

def put.if(-V: Data, has: Bool, zero: Bool, -here: Unit -> Nm.Trie<V>, -lo: Unit -> Nm.Trie<V>, -hi: Unit -> Nm.Trie<V>, -n: Nat, a: {Nat.is_le(Trie.count(V, here(Unit{})), n) == True{} : Bool}, b: {Nat.is_le(Trie.count(V, lo(Unit{})), n) == True{} : Bool},
  c: {Nat.is_le(Trie.count(V, hi(Unit{})), n) == True{} : Bool}) -> {Nat.is_le(Trie.count(V, Nm.Put.if(V, has, zero, here, lo, hi)), n) == True{} : Bool}:
  match has zero:
    case True{} _:
      a
    case False{} True{}:
      b
    case False{} False{}:
      c

# a table with one more name
def put.count(-V: Data, t: Nm.Trie<V>, +b: U32, +h: U32, +k: List<&2, Word(8n)>, +v: Maybe<&2, V>) -> {Nat.is_le(Trie.count(V, Nm.Trie.put(V, t, b, h, k, v)), 1n+Trie.count(V, t)) == True{} : Bool}:
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{+i, +j, +u, +lo, +hi}:
      +n = Trie.count(V, lo)
      +m = Trie.count(V, hi)
      put.if(V, Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), x => Nm.Trie.node{i, j, v, lo, hi}, x => Nm.Trie.node{i, j, u, Nm.Trie.put(V, lo, U32.shr(b), h, k, v), hi}, x => Nm.Trie.node{i, j, u, lo, Nm.Trie.put(V, hi, U32.shr(b), h, k, v)}, 1n+(1n+Nat.add(n, m)),
        Kt.le.succ(1n+Nat.add(n, m), 1n+Nat.add(n, m), Kt.le.refl(1n+Nat.add(n, m))),
        le.mono.l(Trie.count(V, Nm.Trie.put(V, lo, U32.shr(b), h, k, v)), 1n+n, m, put.count(V, lo, U32.shr(b), h, k, v)),
        (%Kt.add.succ(n, m) : {Nat.is_le(Nat.add(n, Trie.count(V, Nm.Trie.put(V, hi, U32.shr(b), h, k, v))), _) == True{} : Bool}; Kt.le.mono(n, Trie.count(V, Nm.Trie.put(V, hi, U32.shr(b), h, k, v)), 1n+m, put.count(V, hi, U32.shr(b), h, k, v))))

def Added.table(a: Ob.Added) -> Nm.Trie<Ob.Place>:
  match a:
    case Ob.Added{t, _}:
      t

def add.if(p: Maybe<&2, Ob.Place>, +k: List<&2, Word(8n)>, +t: Nm.Trie<Ob.Place>) -> {Nat.is_le(Trie.count(Ob.Place, Added.table(Ob.Table.add.if(p, Nm.Name.hash(k), k, t))), 1n+Trie.count(Ob.Place, t)) == True{} : Bool}:
  match p:
    case Some{_}:
      Kt.le.succ(Trie.count(Ob.Place, t), Trie.count(Ob.Place, t), Kt.le.refl(Trie.count(Ob.Place, t)))
    case None{}:
      put.count(Ob.Place, t, Nm.Name.hash(k), Nm.Name.hash(k), k, Some{Ob.Table.free(t, Nm.Name.hash(k))})

def add.count(+k: List<&2, Word(8n)>, +t: Nm.Trie<Ob.Place>) -> {Nat.is_le(Trie.count(Ob.Place, Added.table(Ob.Table.add(k, t))), 1n+Trie.count(Ob.Place, t)) == True{} : Bool}:
  %Np.get.find(Ob.Place, k, t) : {Nat.is_le(Trie.count(Ob.Place, Added.table(Ob.Table.add.if(_, Nm.Name.hash(k), k, t))), 1n+Trie.count(Ob.Place, t)) == True{} : Bool}
  add.if(Nm.Trie.get(Ob.Place, k, t), k, t)

# Steps
# -----

# b is a with n more bytes, and at most m more labels
def More(-a: Ob.Out, -b: Ob.Out, -n: Nat, -m: Nat) -> Data:
  K.P2({Ou.size(b) == Nat.add(n, Ou.size(a)) : Nat}, {Nat.is_le(Labs(b), Nat.add(m, Labs(a))) == True{} : Bool})

def swap(+n: Nat, +m: Nat, +a: Nat) -> {Nat.add(m, Nat.add(n, a)) == Nat.add(Nat.add(n, m), a) : Nat}:
  Equal.trans(Nat, Nat.add(m, Nat.add(n, a)), Nat.add(n, Nat.add(m, a)), Nat.add(Nat.add(n, m), a), Kt.add.swap(n, m, a), Equal.sym(Nat, Nat.add(Nat.add(n, m), a), Nat.add(n, Nat.add(m, a)), Kt.add.assoc(n, m, a)))

# from a to b, and then to c
def more.next(+a: Ob.Out, +b: Ob.Out, +c: Ob.Out, +n: Nat, +x: Nat, +m: Nat, +y: Nat, p: More(a, b, n, x), q: More(b, c, m, y)) -> More(a, c, Nat.add(n, m), Nat.add(x, y)):
  (p1, p2) = p
  (q1, q2) = q
  (Equal.trans(Nat, Ou.size(c), Nat.add(m, Ou.size(b)), Nat.add(Nat.add(n, m), Ou.size(a)), q1,
    (%Equal.sym(Nat, Ou.size(b), Nat.add(n, Ou.size(a)), p1) : {Nat.add(m, _) == Nat.add(Nat.add(n, m), Ou.size(a)) : Nat}; swap(n, m, Ou.size(a)))),
   Kt.le.trans(Labs(c), Nat.add(y, Labs(b)), Nat.add(Nat.add(x, y), Labs(a)), q2,
    (%swap(x, y, Labs(a)) : {Nat.is_le(Nat.add(y, Labs(b)), _) == True{} : Bool}; Kt.le.mono(y, Labs(b), Nat.add(x, Labs(a)), p2))))

def more.none(+o: Ob.Out) -> More(o, o, 0n, 0n):
  ({==}, Kt.le.refl(Labs(o)))

def byte.more(+b: U32, o: Ob.Out) -> More(o, Ob.Out.byte(b, o), 1n, 0n):
  match o:
    case Ob.Out{0n, +w, +ps, +size, +t}:
      ({==}, Kt.le.refl(Tabs.labs(t)))
    case Ob.Out{1n, +w, +ps, +size, +t}:
      ({==}, Kt.le.refl(Tabs.labs(t)))
    case Ob.Out{2n, +w, +ps, +size, +t}:
      ({==}, Kt.le.refl(Tabs.labs(t)))
    case Ob.Out{1n+(1n+(1n+_)), +w, +ps, +size, +t}:
      ({==}, Kt.le.refl(Tabs.labs(t)))

# Numbers
# -------

def leb.more(last: Bool, +x: U32, more: Ob.Out -> Ob.Out, +o: Ob.Out, +n: Nat, h: More(Ob.Out.byte(Lb.Leb.more(x), o), more(Ob.Out.byte(Lb.Leb.more(x), o)), n, 0n)) -> More(o, Ob.Out.leb.if(last, x, more, o), Lk.Room.if(last, u => n), 0n):
  match last:
    case True{}:
      byte.more(x, o)
    case False{}:
      more.next(o, Ob.Out.byte(Lb.Leb.more(x), o), more(Ob.Out.byte(Lb.Leb.more(x), o)), 1n, 0n, n, 0n, byte.more(Lb.Leb.more(x), o), h)

def uleb.more(n: Nat, +x: U32, +o: Ob.Out) -> More(o, Ob.Out.uleb.go(n, x, o), Lk.Uleb.room.go(n, x), 0n):
  match n:
    case 0n:
      more.none(o)
    case 1n++p:
      %Ou.uleb.if(p, U32.is_lt(x, 128), x, o) : More(o, _, Lk.Uleb.room.go(1n+p, x), 0n)
      leb.more(U32.is_lt(x, 128), x, u => Ob.Out.uleb.go(p, U32.shrn(x, 7n), u), o, Lk.Uleb.room.go(p, U32.shrn(x, 7n)), uleb.more(p, U32.shrn(x, 7n), Ob.Out.byte(Lb.Leb.more(x), o)))

# how many bytes the signed LEB128 of the number with the halves hi and lo has, at most n,
# where last tells whether one byte is enough. The bytes after it are no function, so nothing
# evaluates them while last is not known
def Sleb.at(n: Nat, last: Bool, +hi: U32, +lo: U32) -> Nat:
  match n last:
    case 0n _:
      0n
    case 1n+_ True{}:
      1n
    case 1n+p False{}:
      1n+Sleb.at(p, U32.is_zero(U32.shrn(hi, 7n)) && U32.is_lt(Lb.Leb.next(hi, lo), 64), U32.shrn(hi, 7n), Lb.Leb.next(hi, lo))

def Sleb.room(n: Nat, +hi: U32, +lo: U32) -> Nat:
  Sleb.at(n, U32.is_zero(hi) && U32.is_lt(lo, 64), hi, lo)

# the bytes after the first one, as a function
def sleb.if(+p: Nat, last: Bool, +hi: U32, +lo: U32) -> {Lk.Room.if(last, u => Sleb.room(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo))) == Sleb.at(1n+p, last, hi, lo) : Nat}:
  match last:
    case True{}:
      {==}
    case False{}:
      {==}

def sleb.more(n: Nat, +hi: U32, +lo: U32, +o: Ob.Out) -> More(o, Ob.Out.sleb.go(n, hi, lo, o), Sleb.room(n, hi, lo), 0n):
  match n:
    case 0n:
      more.none(o)
    case 1n++p:
      %sleb.if(p, U32.is_zero(hi) && U32.is_lt(lo, 64), hi, lo) : More(o, Ob.Out.sleb.go(1n+p, hi, lo, o), _, 0n)
      %Ou.sleb.if(p, U32.is_zero(hi) && U32.is_lt(lo, 64), hi, lo, o) : More(o, _, Lk.Room.if(U32.is_zero(hi) && U32.is_lt(lo, 64), u => Sleb.room(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo))), 0n)
      leb.more(U32.is_zero(hi) && U32.is_lt(lo, 64), lo, u => Ob.Out.sleb.go(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), u), o, Sleb.room(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo)),
        sleb.more(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), Ob.Out.byte(Lb.Leb.more(lo), o)))

# the bytes after the 4 bytes of a name
def High.size(hi: U32) -> Nat:
  1n+Sleb.room(5n, 0, U32.shrn(hi, 3n))

def high.more(+hi: U32, +o: Ob.Out) -> More(o, Ob.Out.high(hi, o), High.size(hi), 0n):
  more.next(o, Ob.Out.byte(128, o), Ob.Out.high(hi, o), 1n, 0n, Sleb.room(5n, 0, U32.shrn(hi, 3n)), 0n, byte.more(128, o), sleb.more(5n, 0, U32.shrn(hi, 3n), Ob.Out.byte(128, o)))

# a constant of Em.Mask
def Mask.size(m: Em.Mask) -> Nat:
  match m:
    case Em.Mask.none{}:
      1n
    case Em.Mask.aligned{}:
      1n
    case Em.Mask.high{}:
      5n
    case Em.Mask.no_data{}:
      6n
    case Em.Mask.no_u{}:
      6n

# n bytes, each of them 128
def Fill(n: Nat, o: Ob.Out) -> Ob.Out:
  match n:
    case 0n:
      o
    case 1n+p:
      Fill(p, Ob.Out.byte(128, o))

def step.byte(+b: U32, +o: Ob.Out, +o2: Ob.Out, +n: Nat, +l: Nat, m: More(Ob.Out.byte(b, o), o2, n, l)) -> More(o, o2, 1n+n, l):
  more.next(o, Ob.Out.byte(b, o), o2, 1n, 0n, n, l, byte.more(b, o), m)

def step.byte2(+b1: U32, +b2: U32, +o: Ob.Out, +o2: Ob.Out, +n: Nat, +l: Nat, m: More(Ob.Out.byte(b2, Ob.Out.byte(b1, o)), o2, n, l)) -> More(o, o2, 2n+n, l):
  step.byte(b1, o, o2, 1n+n, l, step.byte(b2, Ob.Out.byte(b1, o), o2, n, l, m))

def step.byte3(+b1: U32, +b2: U32, +b3: U32, +o: Ob.Out, +o2: Ob.Out, +n: Nat, +l: Nat, m: More(Ob.Out.byte(b3, Ob.Out.byte(b2, Ob.Out.byte(b1, o))), o2, n, l)) -> More(o, o2, 3n+n, l):
  step.byte(b1, o, o2, 2n+n, l, step.byte2(b2, b3, Ob.Out.byte(b1, o), o2, n, l, m))

def step.byte4(+b1: U32, +b2: U32, +b3: U32, +b4: U32, +o: Ob.Out, +o2: Ob.Out, +n: Nat, +l: Nat, m: More(Ob.Out.byte(b4, Ob.Out.byte(b3, Ob.Out.byte(b2, Ob.Out.byte(b1, o)))), o2, n, l)) -> More(o, o2, 4n+n, l):
  step.byte2(b1, b2, o, o2, 2n+n, l, step.byte2(b3, b4, Ob.Out.byte(b2, Ob.Out.byte(b1, o)), o2, n, l, m))

def step.uleb(+b: U32, +i: U32, +o: Ob.Out, +o2: Ob.Out, +n: Nat, +l: Nat, m: More(Ob.Out.uleb(i, Ob.Out.byte(b, o)), o2, n, l)) -> More(o, o2, 1n+Nat.add(Lk.Uleb.room(i), n), l):
  step.byte(b, o, o2, Nat.add(Lk.Uleb.room(i), n), l, more.next(Ob.Out.byte(b, o), Ob.Out.uleb(i, Ob.Out.byte(b, o)), o2, Lk.Uleb.room(i), 0n, n, l, uleb.more(5n, i, Ob.Out.byte(b, o)), m))

def step.sleb(+b: U32, +hi: U32, +lo: U32, +o: Ob.Out, +o2: Ob.Out, +n: Nat, +l: Nat, m: More(Ob.Out.sleb(hi, lo, Ob.Out.byte(b, o)), o2, n, l)) -> More(o, o2, 1n+Nat.add(Sleb.room(10n, hi, lo), n), l):
  step.byte(b, o, o2, Nat.add(Sleb.room(10n, hi, lo), n), l, more.next(Ob.Out.byte(b, o), Ob.Out.sleb(hi, lo, Ob.Out.byte(b, o)), o2, Sleb.room(10n, hi, lo), 0n, n, l, sleb.more(10n, hi, lo, Ob.Out.byte(b, o)), m))

def fill.more(n: Nat, +o: Ob.Out) -> More(o, Fill(n, o), n, 0n):
  match n:
    case 0n:
      more.none(o)
    case 1n++p:
      step.byte(128, o, Fill(p, Ob.Out.byte(128, o)), p, 0n, fill.more(p, Ob.Out.byte(128, o)))

def mask.more(m: Em.Mask, +o: Ob.Out) -> More(o, Ob.Out.mask(m, o), Mask.size(m), 0n):
  match m:
    case Em.Mask.none{}:
      byte.more(127, o)
    case Em.Mask.aligned{}:
      byte.more(120, o)
    case Em.Mask.high{}:
      more.next(o, Fill(4n, o), Ob.Out.byte(112, Fill(4n, o)), 4n, 0n, 1n, 0n, fill.more(4n, o), byte.more(112, Fill(4n, o)))
    case Em.Mask.no_data{}:
      more.next(o, Fill(4n, o), Ob.Out.byte(117, Ob.Out.byte(240, Fill(4n, o))), 4n, 0n, 2n, 0n, fill.more(4n, o),
        step.byte(240, Fill(4n, o), Ob.Out.byte(117, Ob.Out.byte(240, Fill(4n, o))), 1n, 0n, byte.more(117, Ob.Out.byte(240, Fill(4n, o)))))
    case Em.Mask.no_u{}:
      +o4 = Ob.Out.byte(255, Ob.Out.byte(255, Ob.Out.byte(255, Ob.Out.byte(255, o))))
      step.byte4(255, 255, 255, 255, o, Ob.Out.byte(119, Ob.Out.byte(255, o4)), 2n, 0n,
        step.byte(255, o4, Ob.Out.byte(119, Ob.Out.byte(255, o4)), 1n, 0n, byte.more(119, Ob.Out.byte(255, o4))))

# Names
# -----

def label.if(a: Ob.Added, -f: Ob.Place -> Ob.Part, +c: Nat, hf: @-p: Ob.Place -> {Ob.Part.size(f(p)) == c : Nat}, +n: Nat, +w: U32, +ps: List<&2, Ob.Part>, +size: Nat, +ls: Nm.Trie<Ob.Place>, +cs: Nm.Trie<Ob.Place>, +vs: Nm.Trie<Ob.Place>, +ts: Nm.Trie<Ob.Place>,
  h: {Nat.is_le(Trie.count(Ob.Place, Added.table(a)), 1n+Trie.count(Ob.Place, ls)) == True{} : Bool}) ->
  More(Ob.Out{n, w, ps, size, Ob.Tables{ls, cs, vs, ts}}, Ob.Out.part(Ob.Added.named(a, l => Ob.Tables{l, cs, vs, ts}, f), n, w, ps, size), c, 1n):
  match a:
    case Ob.Added{+t, +p}:
      (Equal.cong(Nat, Nat, x => Nat.add(x, size), Ob.Part.size(f(p)), c, hf(p)), h)

# f: what is written for the place of the label k; it has c bytes
def label.more(+k: List<&2, Word(8n)>, -f: Ob.Place -> Ob.Part, +c: Nat, hf: @-p: Ob.Place -> {Ob.Part.size(f(p)) == c : Nat}, o: Ob.Out) -> More(o, Ob.Out.label(k, f, o), c, 1n):
  match o:
    case Ob.Out{+n, +w, +ps, +size, Ob.Tables{+ls, +cs, +vs, +ts}}:
      label.if(Ob.Table.add(k, ls), f, c, hf, n, w, ps, size, ls, cs, vs, ts, add.count(k, ls))

def def.if(a: Ob.Added, -f: Ob.Place -> Ob.Part, +c: Nat, hf: @-p: Ob.Place -> {Ob.Part.size(f(p)) == c : Nat}, +n: Nat, +w: U32, +ps: List<&2, Ob.Part>, +size: Nat, +t: Ob.Tables, -g: Nm.Trie<Ob.Place> -> Ob.Tables,
  h: @-l: Nm.Trie<Ob.Place> -> {Tabs.labs(g(l)) == Tabs.labs(t) : Nat}) -> More(Ob.Out{n, w, ps, size, t}, Ob.Out.part(Ob.Added.named(a, g, f), n, w, ps, size), c, 0n):
  match a:
    case Ob.Added{+l, +p}:
      (Equal.cong(Nat, Nat, x => Nat.add(x, size), Ob.Part.size(f(p)), c, hf(p)), (%Equal.sym(Nat, Tabs.labs(g(l)), Tabs.labs(t), h(l)) : {Nat.is_le(_, Tabs.labs(t)) == True{} : Bool}; Kt.le.refl(Tabs.labs(t))))

def def.more(s: Nt.Side, +k: List<&2, Word(8n)>, -f: Ob.Place -> Ob.Part, +c: Nat, hf: @-p: Ob.Place -> {Ob.Part.size(f(p)) == c : Nat}, o: Ob.Out) -> More(o, Ob.Out.def(s, k, f, o), c, 0n):
  match s o:
    case Nt.Side.call{} Ob.Out{+n, +w, +ps, +size, Ob.Tables{+ls, +cs, +vs, +ts}}:
      def.if(Ob.Table.add(k, cs), f, c, hf, n, w, ps, size, Ob.Tables{ls, cs, vs, ts}, l => Ob.Tables{ls, l, vs, ts}, l => {==})
    case Nt.Side.value{} Ob.Out{+n, +w, +ps, +size, Ob.Tables{+ls, +cs, +vs, +ts}}:
      def.if(Ob.Table.add(k, vs), f, c, hf, n, w, ps, size, Ob.Tables{ls, cs, vs, ts}, l => Ob.Tables{ls, cs, l, ts}, l => {==})
    case Nt.Side.tree{} Ob.Out{+n, +w, +ps, +size, Ob.Tables{+ls, +cs, +vs, +ts}}:
      def.if(Ob.Table.add(k, ts), f, c, hf, n, w, ps, size, Ob.Tables{ls, cs, vs, ts}, l => Ob.Tables{ls, cs, vs, l}, l => {==})

# the number of a function that a jump names
def Fn.size(f: Nt.Fn) -> Nat:
  match f:
    case Nt.Fn.def{_, _, _}:
      4n
    case Nt.Fn.rt{u}:
      Lk.Uleb.room(U32.from_nat(u))

def fn.more(f: Nt.Fn, +o: Ob.Out) -> More(o, Ob.Out.fn(f, o), Fn.size(f), 0n):
  match f:
    case Nt.Fn.def{+s, +k, +u}:
      def.more(s, k, p => Ob.Part.fn{s, p, u}, 4n, p => {==}, o)
    case Nt.Fn.rt{+u}:
      uleb.more(5n, U32.from_nat(u), o)

# Code
# ----

# an operation on floats, with the local t
def Flo.size(js: List<&2, Fo.Is>, +t: U32) -> Nat:
  match js:
    case Nil{}:
      0n
    case Con{Fo.Is.op{_}, rest}:
      1n+Flo.size(rest, t)
    case Con{Fo.Is.wrap{}, rest}:
      1n+Flo.size(rest, t)
    case Con{Fo.Is.from{}, rest}:
      1n+Flo.size(rest, t)
    case Con{Fo.Is.bits{}, rest}:
      1n+Flo.size(rest, t)
    case Con{Fo.Is.wide{}, rest}:
      1n+Flo.size(rest, t)
    case Con{Fo.Is.and{}, rest}:
      1n+Flo.size(rest, t)
    case Con{Fo.Is.less{}, rest}:
      1n+Flo.size(rest, t)
    case Con{Fo.Is.pick{}, rest}:
      1n+Flo.size(rest, t)
    case Con{Fo.Is.set{}, rest}:
      1n+Nat.add(Lk.Uleb.room(t), Flo.size(rest, t))
    case Con{Fo.Is.tee{}, rest}:
      1n+Nat.add(Lk.Uleb.room(t), Flo.size(rest, t))
    case Con{Fo.Is.get{}, rest}:
      1n+Nat.add(Lk.Uleb.room(t), Flo.size(rest, t))
    case Con{Fo.Is.num{hi, lo}, rest}:
      1n+Nat.add(Sleb.room(10n, hi, lo), Flo.size(rest, t))

# how many bytes the code xs is
def Code.size(xs: List<&2, Em.Instr>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{Em.Instr.get{i}, rest}:
      1n+Nat.add(Lk.Uleb.room(i), Code.size(rest))
    case Con{Em.Instr.op{_}, rest}:
      1n+Code.size(rest)
    case Con{Em.Instr.i64{hi, lo}, rest}:
      1n+Nat.add(Sleb.room(10n, hi, lo), Code.size(rest))
    case Con{Em.Instr.load{a}, rest}:
      2n+Nat.add(Lk.Uleb.room(a), Code.size(rest))
    case Con{Em.Instr.set{i}, rest}:
      1n+Nat.add(Lk.Uleb.room(i), Code.size(rest))
    case Con{Em.Instr.tee{i}, rest}:
      1n+Nat.add(Lk.Uleb.room(i), Code.size(rest))
    case Con{Em.Instr.store{a}, rest}:
      2n+Nat.add(Lk.Uleb.room(a), Code.size(rest))
    case Con{Em.Instr.if{a, b}, rest}:
      2n+Nat.add(Code.size(a), 1n+Nat.add(Code.size(b), 1n+Code.size(rest)))
    case Con{Em.Instr.ctor{_, _, _}, rest}:
      11n+Code.size(rest)
    case Con{Em.Instr.kind{_}, rest}:
      5n+Code.size(rest)
    case Con{Em.Instr.reg{_}, rest}:
      2n+Code.size(rest)
    case Con{Em.Instr.reg_set{_}, rest}:
      2n+Code.size(rest)
    case Con{Em.Instr.ref{hi, _, _, _}, rest}:
      5n+Nat.add(High.size(hi), Code.size(rest))
    case Con{Em.Instr.call{u}, rest}:
      1n+Nat.add(Lk.Uleb.room(u), Code.size(rest))
    case Con{Em.Instr.br{u}, rest}:
      1n+Nat.add(Lk.Uleb.room(u), Code.size(rest))
    case Con{Em.Instr.jump{f}, rest}:
      1n+Nat.add(Fn.size(f), Code.size(rest))
    case Con{Em.Instr.goto{y}, rest}:
      1n+Nat.add(Lk.Uleb.room(y), 1n+Code.size(rest))
    case Con{Em.Instr.mask{m}, rest}:
      1n+Nat.add(Mask.size(m), Code.size(rest))
    case Con{Em.Instr.i32{_}, rest}:
      2n+Code.size(rest)
    case Con{Em.Instr.lab{_}, rest}:
      5n+Nat.add(High.size(Em.Hi(Em.Kind.lab(), Em.Flag.data())), Code.size(rest))
    case Con{Em.Instr.when{a}, rest}:
      2n+Nat.add(Code.size(a), 1n+Code.size(rest))
    case Con{Em.Instr.loop{a}, rest}:
      2n+Nat.add(Code.size(a), 1n+Code.size(rest))
    case Con{Em.Instr.load8{}, rest}:
      3n+Code.size(rest)
    case Con{Em.Instr.store8{}, rest}:
      3n+Code.size(rest)
    case Con{Em.Instr.grow{}, rest}:
      2n+Code.size(rest)
    case Con{Em.Instr.flat_load{}, rest}:
      4n+Code.size(rest)
    case Con{Em.Instr.flat_store{}, rest}:
      4n+Code.size(rest)
    case Con{Em.Instr.flo{o, t}, rest}:
      Nat.add(Flo.size(Fo.Flo.code(o), t), Code.size(rest))
    case Con{Em.Instr.flat_grow{}, rest}:
      2n+Code.size(rest)

# how often it names a label
def Code.labs(xs: List<&2, Em.Instr>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{Em.Instr.if{a, b}, rest}:
      Nat.add(Code.labs(a), Nat.add(Code.labs(b), Code.labs(rest)))
    case Con{Em.Instr.ctor{_, _, _}, rest}:
      1n+Code.labs(rest)
    case Con{Em.Instr.kind{_}, rest}:
      1n+Code.labs(rest)
    case Con{Em.Instr.lab{_}, rest}:
      1n+Code.labs(rest)
    case Con{Em.Instr.when{a}, rest}:
      Nat.add(Code.labs(a), Code.labs(rest))
    case Con{Em.Instr.loop{a}, rest}:
      Nat.add(Code.labs(a), Code.labs(rest))
    case Con{_, rest}:
      Code.labs(rest)

# FACT: the code xs has so many bytes, and names so many labels
def flo.more(js: List<&2, Fo.Is>, +t: U32, +o: Ob.Out) -> More(o, Ob.Out.flo(js, t, o), Flo.size(js, t), 0n):
  match js:
    case Nil{}:
      more.none(o)
    case Con{Fo.Is.op{+x}, +rest}:
      step.byte(Fo.Flo.byte(x), o, Ob.Out.flo(rest, t, Ob.Out.byte(Fo.Flo.byte(x), o)), Flo.size(rest, t), 0n, flo.more(rest, t, Ob.Out.byte(Fo.Flo.byte(x), o)))
    case Con{Fo.Is.wrap{}, +rest}:
      step.byte(167, o, Ob.Out.flo(rest, t, Ob.Out.byte(167, o)), Flo.size(rest, t), 0n, flo.more(rest, t, Ob.Out.byte(167, o)))
    case Con{Fo.Is.from{}, +rest}:
      step.byte(190, o, Ob.Out.flo(rest, t, Ob.Out.byte(190, o)), Flo.size(rest, t), 0n, flo.more(rest, t, Ob.Out.byte(190, o)))
    case Con{Fo.Is.bits{}, +rest}:
      step.byte(188, o, Ob.Out.flo(rest, t, Ob.Out.byte(188, o)), Flo.size(rest, t), 0n, flo.more(rest, t, Ob.Out.byte(188, o)))
    case Con{Fo.Is.wide{}, +rest}:
      step.byte(173, o, Ob.Out.flo(rest, t, Ob.Out.byte(173, o)), Flo.size(rest, t), 0n, flo.more(rest, t, Ob.Out.byte(173, o)))
    case Con{Fo.Is.and{}, +rest}:
      step.byte(131, o, Ob.Out.flo(rest, t, Ob.Out.byte(131, o)), Flo.size(rest, t), 0n, flo.more(rest, t, Ob.Out.byte(131, o)))
    case Con{Fo.Is.less{}, +rest}:
      step.byte(84, o, Ob.Out.flo(rest, t, Ob.Out.byte(84, o)), Flo.size(rest, t), 0n, flo.more(rest, t, Ob.Out.byte(84, o)))
    case Con{Fo.Is.pick{}, +rest}:
      step.byte(27, o, Ob.Out.flo(rest, t, Ob.Out.byte(27, o)), Flo.size(rest, t), 0n, flo.more(rest, t, Ob.Out.byte(27, o)))
    case Con{Fo.Is.set{}, +rest}:
      step.uleb(33, t, o, Ob.Out.flo(rest, t, Ob.Out.uleb(t, Ob.Out.byte(33, o))), Flo.size(rest, t), 0n, flo.more(rest, t, Ob.Out.uleb(t, Ob.Out.byte(33, o))))
    case Con{Fo.Is.tee{}, +rest}:
      step.uleb(34, t, o, Ob.Out.flo(rest, t, Ob.Out.uleb(t, Ob.Out.byte(34, o))), Flo.size(rest, t), 0n, flo.more(rest, t, Ob.Out.uleb(t, Ob.Out.byte(34, o))))
    case Con{Fo.Is.get{}, +rest}:
      step.uleb(32, t, o, Ob.Out.flo(rest, t, Ob.Out.uleb(t, Ob.Out.byte(32, o))), Flo.size(rest, t), 0n, flo.more(rest, t, Ob.Out.uleb(t, Ob.Out.byte(32, o))))
    case Con{Fo.Is.num{+hi, +lo}, +rest}:
      step.sleb(66, hi, lo, o, Ob.Out.flo(rest, t, Ob.Out.sleb(hi, lo, Ob.Out.byte(66, o))), Flo.size(rest, t), 0n, flo.more(rest, t, Ob.Out.sleb(hi, lo, Ob.Out.byte(66, o))))

def step.mem(+b: U32, +a: U32, +rest: List<&2, Em.Instr>, +o: Ob.Out, m: More(Ob.Out.uleb(a, Ob.Out.byte(3, Ob.Out.byte(b, o))), Ob.Out.code(rest, Ob.Out.uleb(a, Ob.Out.byte(3, Ob.Out.byte(b, o)))), Code.size(rest), Code.labs(rest))) ->
  More(o, Ob.Out.code(rest, Ob.Out.uleb(a, Ob.Out.byte(3, Ob.Out.byte(b, o)))), 2n+Nat.add(Lk.Uleb.room(a), Code.size(rest)), Code.labs(rest)):
  step.byte(b, o, Ob.Out.code(rest, Ob.Out.uleb(a, Ob.Out.byte(3, Ob.Out.byte(b, o)))), 1n+Nat.add(Lk.Uleb.room(a), Code.size(rest)), Code.labs(rest),
    step.uleb(3, a, Ob.Out.byte(b, o), Ob.Out.code(rest, Ob.Out.uleb(a, Ob.Out.byte(3, Ob.Out.byte(b, o)))), Code.size(rest), Code.labs(rest), m))

def step.block(+b1: U32, +b2: U32, +a: List<&2, Em.Instr>, +rest: List<&2, Em.Instr>, +o: Ob.Out,
  ma: More(Ob.Out.byte(b2, Ob.Out.byte(b1, o)), Ob.Out.code(a, Ob.Out.byte(b2, Ob.Out.byte(b1, o))), Code.size(a), Code.labs(a)),
  mr: More(Ob.Out.byte(11, Ob.Out.code(a, Ob.Out.byte(b2, Ob.Out.byte(b1, o)))), Ob.Out.code(rest, Ob.Out.byte(11, Ob.Out.code(a, Ob.Out.byte(b2, Ob.Out.byte(b1, o))))), Code.size(rest), Code.labs(rest))) ->
  More(o, Ob.Out.code(rest, Ob.Out.byte(11, Ob.Out.code(a, Ob.Out.byte(b2, Ob.Out.byte(b1, o))))), 2n+Nat.add(Code.size(a), 1n+Code.size(rest)), Nat.add(Code.labs(a), Code.labs(rest))):
  +o2 = Ob.Out.byte(b2, Ob.Out.byte(b1, o))
  +o3 = Ob.Out.code(a, o2)
  +o4 = Ob.Out.byte(11, o3)
  step.byte2(b1, b2, o, Ob.Out.code(rest, o4), Nat.add(Code.size(a), 1n+Code.size(rest)), Nat.add(Code.labs(a), Code.labs(rest)),
    more.next(o2, o3, Ob.Out.code(rest, o4), Code.size(a), Code.labs(a), 1n+Code.size(rest), Code.labs(rest), ma,
      step.byte(11, o3, Ob.Out.code(rest, o4), Code.size(rest), Code.labs(rest), mr)))

def code.more(xs: List<&2, Em.Instr>, +o: Ob.Out) -> More(o, Ob.Out.code(xs, o), Code.size(xs), Code.labs(xs)):
  match xs:
    case Nil{}:
      more.none(o)
    case Con{Em.Instr.get{+i}, +rest}:
      step.uleb(32, i, o, Ob.Out.code(rest, Ob.Out.uleb(i, Ob.Out.byte(32, o))), Code.size(rest), Code.labs(rest), code.more(rest, Ob.Out.uleb(i, Ob.Out.byte(32, o))))
    case Con{Em.Instr.op{+x}, +rest}:
      step.byte(Ob.Opcode.byte(x), o, Ob.Out.code(rest, Ob.Out.byte(Ob.Opcode.byte(x), o)), Code.size(rest), Code.labs(rest), code.more(rest, Ob.Out.byte(Ob.Opcode.byte(x), o)))
    case Con{Em.Instr.i64{+hi, +lo}, +rest}:
      step.sleb(66, hi, lo, o, Ob.Out.code(rest, Ob.Out.sleb(hi, lo, Ob.Out.byte(66, o))), Code.size(rest), Code.labs(rest), code.more(rest, Ob.Out.sleb(hi, lo, Ob.Out.byte(66, o))))
    case Con{Em.Instr.load{+a}, +rest}:
      step.mem(41, a, rest, o, code.more(rest, Ob.Out.uleb(a, Ob.Out.byte(3, Ob.Out.byte(41, o)))))
    case Con{Em.Instr.set{+i}, +rest}:
      step.uleb(33, i, o, Ob.Out.code(rest, Ob.Out.uleb(i, Ob.Out.byte(33, o))), Code.size(rest), Code.labs(rest), code.more(rest, Ob.Out.uleb(i, Ob.Out.byte(33, o))))
    case Con{Em.Instr.tee{+i}, +rest}:
      step.uleb(34, i, o, Ob.Out.code(rest, Ob.Out.uleb(i, Ob.Out.byte(34, o))), Code.size(rest), Code.labs(rest), code.more(rest, Ob.Out.uleb(i, Ob.Out.byte(34, o))))
    case Con{Em.Instr.store{+a}, +rest}:
      step.mem(55, a, rest, o, code.more(rest, Ob.Out.uleb(a, Ob.Out.byte(3, Ob.Out.byte(55, o)))))
    case Con{Em.Instr.if{+a, +b}, +rest}:
      +o2 = Ob.Out.byte(126, Ob.Out.byte(4, o))
      +o3 = Ob.Out.code(a, o2)
      +o4 = Ob.Out.byte(5, o3)
      +o5 = Ob.Out.code(b, o4)
      +o6 = Ob.Out.byte(11, o5)
      step.byte2(4, 126, o, Ob.Out.code(rest, o6), Nat.add(Code.size(a), 1n+Nat.add(Code.size(b), 1n+Code.size(rest))), Nat.add(Code.labs(a), Nat.add(Code.labs(b), Code.labs(rest))),
        more.next(o2, o3, Ob.Out.code(rest, o6), Code.size(a), Code.labs(a), 1n+Nat.add(Code.size(b), 1n+Code.size(rest)), Nat.add(Code.labs(b), Code.labs(rest)), code.more(a, o2),
        step.byte(5, o3, Ob.Out.code(rest, o6), Nat.add(Code.size(b), 1n+Code.size(rest)), Nat.add(Code.labs(b), Code.labs(rest)),
        more.next(o4, o5, Ob.Out.code(rest, o6), Code.size(b), Code.labs(b), 1n+Code.size(rest), Code.labs(rest), code.more(b, o4),
        step.byte(11, o5, Ob.Out.code(rest, o6), Code.size(rest), Code.labs(rest), code.more(rest, o6))))))
    case Con{Em.Instr.ctor{+k, +flags, +lo}, +rest}:
      +o1 = Ob.Out.byte(66, o)
      +o2 = Ob.Out.label(k, p => Ob.Part.ctor{p, flags, lo}, o1)
      step.byte(66, o, Ob.Out.code(rest, o2), 10n+Code.size(rest), 1n+Code.labs(rest),
        more.next(o1, o2, Ob.Out.code(rest, o2), 10n, 1n, Code.size(rest), Code.labs(rest), label.more(k, p => Ob.Part.ctor{p, flags, lo}, 10n, p => {==}, o1), code.more(rest, o2)))
    case Con{Em.Instr.kind{+k}, +rest}:
      +o1 = Ob.Out.byte(66, o)
      +o2 = Ob.Out.label(k, p => Ob.Part.kind{p}, o1)
      step.byte(66, o, Ob.Out.code(rest, o2), 4n+Code.size(rest), 1n+Code.labs(rest),
        more.next(o1, o2, Ob.Out.code(rest, o2), 4n, 1n, Code.size(rest), Code.labs(rest), label.more(k, p => Ob.Part.kind{p}, 4n, p => {==}, o1), code.more(rest, o2)))
    case Con{Em.Instr.reg{+i}, +rest}:
      step.byte2(35, i, o, Ob.Out.code(rest, Ob.Out.byte(i, Ob.Out.byte(35, o))), Code.size(rest), Code.labs(rest), code.more(rest, Ob.Out.byte(i, Ob.Out.byte(35, o))))
    case Con{Em.Instr.reg_set{+i}, +rest}:
      step.byte2(36, i, o, Ob.Out.code(rest, Ob.Out.byte(i, Ob.Out.byte(36, o))), Code.size(rest), Code.labs(rest), code.more(rest, Ob.Out.byte(i, Ob.Out.byte(36, o))))
    case Con{Em.Instr.ref{+hi, +s, +k, +u}, +rest}:
      +o1 = Ob.Out.byte(66, o)
      +o2 = Ob.Out.def(s, k, p => Ob.Part.fn_low{s, p, u}, o1)
      +o3 = Ob.Out.high(hi, o2)
      step.byte(66, o, Ob.Out.code(rest, o3), 4n+Nat.add(High.size(hi), Code.size(rest)), Code.labs(rest),
        more.next(o1, o2, Ob.Out.code(rest, o3), 4n, 0n, Nat.add(High.size(hi), Code.size(rest)), Code.labs(rest), def.more(s, k, p => Ob.Part.fn_low{s, p, u}, 4n, p => {==}, o1),
        more.next(o2, o3, Ob.Out.code(rest, o3), High.size(hi), 0n, Code.size(rest), Code.labs(rest), high.more(hi, o2), code.more(rest, o3))))
    case Con{Em.Instr.call{+u}, +rest}:
      step.uleb(16, u, o, Ob.Out.code(rest, Ob.Out.uleb(u, Ob.Out.byte(16, o))), Code.size(rest), Code.labs(rest), code.more(rest, Ob.Out.uleb(u, Ob.Out.byte(16, o))))
    case Con{Em.Instr.br{+u}, +rest}:
      step.uleb(12, u, o, Ob.Out.code(rest, Ob.Out.uleb(u, Ob.Out.byte(12, o))), Code.size(rest), Code.labs(rest), code.more(rest, Ob.Out.uleb(u, Ob.Out.byte(12, o))))
    case Con{Em.Instr.jump{+f}, +rest}:
      +o1 = Ob.Out.byte(18, o)
      +o2 = Ob.Out.fn(f, o1)
      step.byte(18, o, Ob.Out.code(rest, o2), Nat.add(Fn.size(f), Code.size(rest)), Code.labs(rest),
        more.next(o1, o2, Ob.Out.code(rest, o2), Fn.size(f), 0n, Code.size(rest), Code.labs(rest), fn.more(f, o1), code.more(rest, o2)))
    case Con{Em.Instr.goto{+y}, +rest}:
      +o2 = Ob.Out.uleb(y, Ob.Out.byte(19, o))
      step.uleb(19, y, o, Ob.Out.code(rest, Ob.Out.byte(0, o2)), 1n+Code.size(rest), Code.labs(rest),
        step.byte(0, o2, Ob.Out.code(rest, Ob.Out.byte(0, o2)), Code.size(rest), Code.labs(rest), code.more(rest, Ob.Out.byte(0, o2))))
    case Con{Em.Instr.mask{+m}, +rest}:
      +o1 = Ob.Out.byte(66, o)
      +o2 = Ob.Out.mask(m, o1)
      step.byte(66, o, Ob.Out.code(rest, o2), Nat.add(Mask.size(m), Code.size(rest)), Code.labs(rest),
        more.next(o1, o2, Ob.Out.code(rest, o2), Mask.size(m), 0n, Code.size(rest), Code.labs(rest), mask.more(m, o1), code.more(rest, o2)))
    case Con{Em.Instr.i32{+x}, +rest}:
      step.byte2(65, x, o, Ob.Out.code(rest, Ob.Out.byte(x, Ob.Out.byte(65, o))), Code.size(rest), Code.labs(rest), code.more(rest, Ob.Out.byte(x, Ob.Out.byte(65, o))))
    case Con{Em.Instr.lab{+k}, +rest}:
      +o1 = Ob.Out.byte(66, o)
      +o2 = Ob.Out.label(k, p => Ob.Part.kind_low{p}, o1)
      +o3 = Ob.Out.high(Em.Hi(Em.Kind.lab(), Em.Flag.data()), o2)
      step.byte(66, o, Ob.Out.code(rest, o3), 4n+Nat.add(High.size(Em.Hi(Em.Kind.lab(), Em.Flag.data())), Code.size(rest)), 1n+Code.labs(rest),
        more.next(o1, o2, Ob.Out.code(rest, o3), 4n, 1n, Nat.add(High.size(Em.Hi(Em.Kind.lab(), Em.Flag.data())), Code.size(rest)), Code.labs(rest), label.more(k, p => Ob.Part.kind_low{p}, 4n, p => {==}, o1),
        more.next(o2, o3, Ob.Out.code(rest, o3), High.size(Em.Hi(Em.Kind.lab(), Em.Flag.data())), 0n, Code.size(rest), Code.labs(rest), high.more(Em.Hi(Em.Kind.lab(), Em.Flag.data()), o2), code.more(rest, o3))))
    case Con{Em.Instr.when{+a}, +rest}:
      step.block(4, 64, a, rest, o, code.more(a, Ob.Out.byte(64, Ob.Out.byte(4, o))), code.more(rest, Ob.Out.byte(11, Ob.Out.code(a, Ob.Out.byte(64, Ob.Out.byte(4, o))))))
    case Con{Em.Instr.loop{+a}, +rest}:
      step.block(3, 126, a, rest, o, code.more(a, Ob.Out.byte(126, Ob.Out.byte(3, o))), code.more(rest, Ob.Out.byte(11, Ob.Out.code(a, Ob.Out.byte(126, Ob.Out.byte(3, o))))))
    case Con{Em.Instr.load8{}, +rest}:
      step.byte3(49, 0, 0, o, Ob.Out.code(rest, Ob.Out.byte(0, Ob.Out.byte(0, Ob.Out.byte(49, o)))), Code.size(rest), Code.labs(rest), code.more(rest, Ob.Out.byte(0, Ob.Out.byte(0, Ob.Out.byte(49, o)))))
    case Con{Em.Instr.store8{}, +rest}:
      step.byte3(60, 0, 0, o, Ob.Out.code(rest, Ob.Out.byte(0, Ob.Out.byte(0, Ob.Out.byte(60, o)))), Code.size(rest), Code.labs(rest), code.more(rest, Ob.Out.byte(0, Ob.Out.byte(0, Ob.Out.byte(60, o)))))
    case Con{Em.Instr.grow{}, +rest}:
      step.byte2(64, 0, o, Ob.Out.code(rest, Ob.Out.byte(0, Ob.Out.byte(64, o))), Code.size(rest), Code.labs(rest), code.more(rest, Ob.Out.byte(0, Ob.Out.byte(64, o))))
    case Con{Em.Instr.flat_load{}, +rest}:
      step.byte4(41, 67, 1, 0, o, Ob.Out.code(rest, Ob.Out.byte(0, Ob.Out.byte(1, Ob.Out.byte(67, Ob.Out.byte(41, o))))), Code.size(rest), Code.labs(rest), code.more(rest, Ob.Out.byte(0, Ob.Out.byte(1, Ob.Out.byte(67, Ob.Out.byte(41, o))))))
    case Con{Em.Instr.flat_store{}, +rest}:
      step.byte4(55, 67, 1, 0, o, Ob.Out.code(rest, Ob.Out.byte(0, Ob.Out.byte(1, Ob.Out.byte(67, Ob.Out.byte(55, o))))), Code.size(rest), Code.labs(rest), code.more(rest, Ob.Out.byte(0, Ob.Out.byte(1, Ob.Out.byte(67, Ob.Out.byte(55, o))))))
    case Con{Em.Instr.flo{+x, +t}, +rest}:
      +o1 = Ob.Out.flo(Fo.Flo.code(x), t, o)
      more.next(o, o1, Ob.Out.code(rest, o1), Flo.size(Fo.Flo.code(x), t), 0n, Code.size(rest), Code.labs(rest), flo.more(Fo.Flo.code(x), t, o), code.more(rest, o1))
    case Con{Em.Instr.flat_grow{}, +rest}:
      step.byte2(64, 1, o, Ob.Out.code(rest, Ob.Out.byte(1, Ob.Out.byte(64, o))), Code.size(rest), Code.labs(rest), code.more(rest, Ob.Out.byte(1, Ob.Out.byte(64, o))))

# Functions
# ---------

def Locals.size(ls: Maybe<&2, U32>) -> Nat:
  match ls:
    case None{}:
      1n
    case Some{n}:
      1n+Nat.add(Lk.Uleb.room(n), 1n)

def locals.more(ls: Maybe<&2, U32>, +o: Ob.Out) -> More(o, Ob.Out.locals(ls, o), Locals.size(ls), 0n):
  match ls:
    case None{}:
      byte.more(0, o)
    case Some{+n}:
      step.uleb(1, n, o, Ob.Out.byte(126, Ob.Out.uleb(n, Ob.Out.byte(1, o))), 1n, 0n, byte.more(126, Ob.Out.uleb(n, Ob.Out.byte(1, o))))

# how many bytes the code of the function b is, with its locals and its end
def Fun.size(b: Em.Body) -> Nat:
  match b:
    case Em.Body{_, ls, xs}:
      Nat.add(Locals.size(ls), Nat.add(Code.size(xs), 1n))

def Fun.labs(b: Em.Body) -> Nat:
  match b:
    case Em.Body{_, _, xs}:
      Code.labs(xs)

# what Obj.add writes for a function
def Fun.out(b: Em.Body, t: Ob.Tables) -> Ob.Out:
  match b:
    case Em.Body{_, ls, xs}:
      Ob.Out.byte(11, Ob.Out.code(xs, Ob.Out.locals(ls, Ob.Out{0n, 0, Nil{}, 0n, t})))

def fun.more(b: Em.Body, +t: Ob.Tables) -> More(Ob.Out{0n, 0, Nil{}, 0n, t}, Fun.out(b, t), Fun.size(b), Fun.labs(b)):
  match b:
    case Em.Body{_, +ls, +xs}:
      +o = {Ob.Out{0n, 0, Nil{}, 0n, t} : Ob.Out}
      +o1 = Ob.Out.locals(ls, o)
      +o2 = Ob.Out.code(xs, o1)
      more.next(o, o1, Ob.Out.byte(11, o2), Locals.size(ls), 0n, Nat.add(Code.size(xs), 1n), Code.labs(xs), locals.more(ls, o),
        (%Kt.add.zero(Code.labs(xs)) : More(o1, Ob.Out.byte(11, o2), Nat.add(Code.size(xs), 1n), _); more.next(o1, o2, Ob.Out.byte(11, o2), Code.size(xs), Code.labs(xs), 1n, 0n, code.more(xs, o1), byte.more(11, o2))))

# FACT: how many bytes a function is
def fun.size(+b: Em.Body, +t: Ob.Tables) -> {Ou.size(Fun.out(b, t)) == Fun.size(b) : Nat}:
  Equal.trans(Nat, Ou.size(Fun.out(b, t)), Nat.add(Fun.size(b), 0n), Fun.size(b),
    K.p2.fst({Ou.size(Fun.out(b, t)) == Nat.add(Fun.size(b), 0n) : Nat}, {Nat.is_le(Labs(Fun.out(b, t)), Nat.add(Fun.labs(b), Tabs.labs(t))) == True{} : Bool}, fun.more(b, t)), Kt.add.zero(Fun.size(b)))

# FACT: and at most how many labels are in the table after it
def fun.labs(+b: Em.Body, +t: Ob.Tables) -> {Nat.is_le(Labs(Fun.out(b, t)), Nat.add(Fun.labs(b), Tabs.labs(t))) == True{} : Bool}:
  K.p2.snd({Ou.size(Fun.out(b, t)) == Nat.add(Fun.size(b), 0n) : Nat}, {Nat.is_le(Labs(Fun.out(b, t)), Nat.add(Fun.labs(b), Tabs.labs(t))) == True{} : Bool}, fun.more(b, t))
