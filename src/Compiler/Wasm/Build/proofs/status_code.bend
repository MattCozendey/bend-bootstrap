# Object: how many bytes a code is
# ================================
#
# Object counts the bytes that it writes. Code.size says how many the code xs is, and
# Code.labs how often it names a label: the table of labels gets at most so many more names.

import Base
import ../../shared/leb.bend as Lb
import ../../../../Shared/proofs/kit.bend as Kt
import ../../../Names/impl.bend as Nm
import ../../../Names/proof.bend as Np
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../shared/flo.bend as Fo
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../Link/proofs/out.bend as Ou
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/arith.bend as A

# Tables
# ------

# how many names are in t
def byte.byte(o1: Ob.Out) -> Ob.Out:
  Ob.Out.byte(255, Ob.Out.byte(255, Ob.Out.byte(255, Ob.Out.byte(255, o1))))

def Trie.count(-V: Data, t: Nm.Trie<V>) -> Nat:
  match t:
    case Nm.Trie.empty{}:
      0n
    case Nm.Trie.node{_, _, _, lo, hi}:
      1n+Nat.add(Trie.count(V, lo), Trie.count(V, hi))

def count.labels(rt: Ob.Obj) -> Nat:
  Trie.count(Ob.Place, Lk.Obj.labels(rt))


def Tabs.labs(t: Ob.Tables) -> Nat:
  match t:
    case Ob.Tables{ls, _, _, _}:
      Trie.count(Ob.Place, ls)

# how many labels are in the table of o
def Labs(o: Ob.Out) -> Nat:
  Tabs.labs(Ou.tabs(o))

# a table with one more name
def put.count(-V: Data, t: Nm.Trie<V>, +b: U32, +h: U32, +k: List<&2, Word(8n)>, +v: Maybe<&2, V>) -> Kt.Yes(Nat.is_le(Trie.count(V, Nm.Trie.put(V, t, b, h, k, v)), 1n+Trie.count(V, t))):
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{+i, +j, +u, +lo, +hi}:
      -t1 = Nm.Trie.put(V, hi, U32.shr(b), h, k, v)
      +n = Trie.count(V, lo)
      +m = Trie.count(V, hi)
      {\{True: _ => Kt.le.succ(1n+Nat.add(n, m), 1n+Nat.add(n, m), Kt.le.refl(1n+Nat.add(n, m))); \{False: \{True: Kt.le.add.r(Trie.count(V, Nm.Trie.put(V, lo, U32.shr(b), h, k, v)), 1n+n, m, put.count(V, lo, U32.shr(b), h, k, v)); \{False: (%Kt.add.succ(n, m) : Kt.Yes(Nat.is_le(Nat.add(n, Trie.count(V, t1)), _)); Kt.le.mono(n, Trie.count(V, t1), 1n+m, put.count(V, hi, U32.shr(b), h, k, v))); \{}}}; \{}}} : @has2: Bool -> @zero2: Bool -> {Nat.is_le(Trie.count(V, Nm.Put.if(V, has2, zero2, x => Nm.Trie.node{i, j, v, lo, hi}, x => Nm.Trie.node{i, j, u, Nm.Trie.put(V, lo, U32.shr(b), h, k, v), hi}, x => Nm.Trie.node{i, j, u, lo, t1})), 1n+(1n+Nat.add(n, m))) == True{} : Bool}}(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b))

def Added.table(a: Ob.Added) -> Nm.Trie<Ob.Place>:
  match a:
    case Ob.Added{t, _}:
      t

# Steps
# -----

# b is a with n more bytes, and at most m more labels
def More(-a: Ob.Out, -b: Ob.Out, -n: Nat, -m: Nat) -> Data:
  Kt.P2({Ou.size(b) == Nat.add(n, Ou.size(a)) : Nat}, Kt.Yes(Nat.is_le(Labs(b), Nat.add(m, Labs(a)))))

# from a to b, and then to c
def more.next(+a: Ob.Out, +b: Ob.Out, +c: Ob.Out, +n: Nat, +x: Nat, +m: Nat, +y: Nat, p: More(a, b, n, x), q: More(b, c, m, y)) -> More(a, c, Nat.add(n, m), Nat.add(x, y)):
  (p1, p2) = p
  (q1, q2) = q
  -t1 = Nat.add(Nat.add(n, m), Ou.size(a))
  (Equal.trans(Nat, Ou.size(c), Nat.add(m, Ou.size(b)), t1, q1,
    (%Equal.sym(Nat, Ou.size(b), Nat.add(n, Ou.size(a)), p1) : {Nat.add(m, _) == t1 : Nat}; Equal.sym(Nat, t1, Nat.add(m, Nat.add(n, Ou.size(a))), A.add.turn(n, m, Ou.size(a))))),
   Kt.le.trans(Labs(c), Nat.add(y, Labs(b)), Nat.add(Nat.add(x, y), Labs(a)), q2,
    (%Equal.sym(Nat, Nat.add(Nat.add(x, y), Labs(a)), Nat.add(y, Nat.add(x, Labs(a))), A.add.turn(x, y, Labs(a))) : Kt.Yes(Nat.is_le(Nat.add(y, Labs(b)), _)); Kt.le.mono(y, Labs(b), Nat.add(x, Labs(a)), p2))))

def more.none(+o: Ob.Out) -> More(o, o, 0n, 0n):
  ({==}, Kt.le.refl(Labs(o)))

def byte.more(+b: U32, o: Ob.Out) -> More(o, Ob.Out.byte(b, o), 1n, 0n):
  match o:
    case Ob.Out{0n, _, _, _, +t}:
      ({==}, Kt.le.refl(Tabs.labs(t)))
    case Ob.Out{1n, _, _, _, +t}:
      ({==}, Kt.le.refl(Tabs.labs(t)))
    case Ob.Out{2n, _, _, _, +t}:
      ({==}, Kt.le.refl(Tabs.labs(t)))
    case Ob.Out{1n+(1n+(1n+_)), _, _, _, +t}:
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
      +t1 = Lb.Leb.next(hi, lo)
      %sleb.if(p, U32.is_zero(hi) && U32.is_lt(lo, 64), hi, lo) : More(o, Ob.Out.sleb.go(1n+p, hi, lo, o), _, 0n)
      %Ou.sleb.if(p, U32.is_zero(hi) && U32.is_lt(lo, 64), hi, lo, o) : More(o, _, Lk.Room.if(U32.is_zero(hi) && U32.is_lt(lo, 64), u => Sleb.room(p, U32.shrn(hi, 7n), t1)), 0n)
      leb.more(U32.is_zero(hi) && U32.is_lt(lo, 64), lo, u => Ob.Out.sleb.go(p, U32.shrn(hi, 7n), t1, u), o, Sleb.room(p, U32.shrn(hi, 7n), t1),
        sleb.more(p, U32.shrn(hi, 7n), t1, Ob.Out.byte(Lb.Leb.more(lo), o)))

# the bytes after the 4 bytes of a name
def High.size(hi: U32) -> Nat:
  1n+Sleb.room(5n, 0, U32.shrn(hi, 3n))

def size.Hi() -> Nat:
  High.size(Em.Hi(Em.Kind.lab(), Em.Flag.data()))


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

def fill.more(n: Nat, +o: Ob.Out) -> More(o, Fill(n, o), n, 0n):
  match n:
    case 0n:
      more.none(o)
    case 1n++p:
      more.next(o, Ob.Out.byte(128, o), Fill(p, Ob.Out.byte(128, o)), 1n, 0n, p, 0n, byte.more(128, o), fill.more(p, Ob.Out.byte(128, o)))

# f: what is written for the place of the label k; it has c bytes
def label.more(+k: List<&2, Word(8n)>, -f: Ob.Place -> Ob.Part, +c: Nat, hf: @-p: Ob.Place -> {Ob.Part.size(f(p)) == c : Nat}, o: Ob.Out) -> More(o, Ob.Out.label(k, f, o), c, 1n):
  match o:
    case Ob.Out{+n, +w, +ps, +size, Ob.Tables{+ls, +cs, +vs, +ts}}:
      +t1 = Nm.Name.hash(k)
      {\{Ob.Added: _ => +p3 => h2 => (Equal.cong(Nat, Nat, x => Nat.add(x, size), Ob.Part.size(f(p3)), c, hf(p3)), h2); \{}} : @a2: Ob.Added -> @h2: Kt.Yes(Nat.is_le(Trie.count(Ob.Place, Added.table(a2)), 1n+Trie.count(Ob.Place, ls))) -> More(Ob.Out{n, w, ps, size, Ob.Tables{ls, cs, vs, ts}}, Ob.Out.part(Ob.Added.named(a2, l => Ob.Tables{l, cs, vs, ts}, f), n, w, ps, size), c, 1n)}(Ob.Table.add(k, ls), (%Np.get.find(Ob.Place, k, ls) : Kt.Yes(Nat.is_le(Trie.count(Ob.Place, Added.table(Ob.Table.add.if(_, t1, k, ls))), 1n+Trie.count(Ob.Place, ls))); By.maybe(Ob.Place, Nm.Trie.get(Ob.Place, k, ls), p2 => Kt.Yes(Nat.is_le(Trie.count(Ob.Place, Added.table(Ob.Table.add.if(p2, t1, k, ls))), 1n+Trie.count(Ob.Place, ls))), put.count(Ob.Place, ls, t1, t1, k, Some{Ob.Table.free(ls, t1)}), _ => Kt.le.succ(Trie.count(Ob.Place, ls), Trie.count(Ob.Place, ls), Kt.le.refl(Trie.count(Ob.Place, ls))))))

def def.if(a: Ob.Added, -f: Ob.Place -> Ob.Part, +c: Nat, hf: @-p: Ob.Place -> {Ob.Part.size(f(p)) == c : Nat}, +n: Nat, +w: U32, +ps: List<&2, Ob.Part>, +size: Nat, +t: Ob.Tables, -g: Nm.Trie<Ob.Place> -> Ob.Tables,
  h: @-l: Nm.Trie<Ob.Place> -> {Tabs.labs(g(l)) == Tabs.labs(t) : Nat}) -> More(Ob.Out{n, w, ps, size, t}, Ob.Out.part(Ob.Added.named(a, g, f), n, w, ps, size), c, 0n):
  match a:
    case Ob.Added{+l, +p}:
      (Equal.cong(Nat, Nat, x => Nat.add(x, size), Ob.Part.size(f(p)), c, hf(p)), (%Equal.sym(Nat, Tabs.labs(g(l)), Tabs.labs(t), h(l)) : Kt.Yes(Nat.is_le(_, Tabs.labs(t))); Kt.le.refl(Tabs.labs(t))))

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
      5n+Nat.add(size.Hi(), Code.size(rest))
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
      +o1 = Ob.Out.byte(Fo.Flo.byte(x), o)
      more.next(o, o1, Ob.Out.flo(rest, t, o1), 1n, 0n, Flo.size(rest, t), 0n, byte.more(Fo.Flo.byte(x), o), flo.more(rest, t, o1))
    case Con{Fo.Is.wrap{}, +rest}:
      +o1 = Ob.Out.byte(167, o)
      more.next(o, o1, Ob.Out.flo(rest, t, o1), 1n, 0n, Flo.size(rest, t), 0n, byte.more(167, o), flo.more(rest, t, o1))
    case Con{Fo.Is.from{}, +rest}:
      +o1 = Ob.Out.byte(190, o)
      more.next(o, o1, Ob.Out.flo(rest, t, o1), 1n, 0n, Flo.size(rest, t), 0n, byte.more(190, o), flo.more(rest, t, o1))
    case Con{Fo.Is.bits{}, +rest}:
      +o1 = Ob.Out.byte(188, o)
      more.next(o, o1, Ob.Out.flo(rest, t, o1), 1n, 0n, Flo.size(rest, t), 0n, byte.more(188, o), flo.more(rest, t, o1))
    case Con{Fo.Is.wide{}, +rest}:
      +o1 = Ob.Out.byte(173, o)
      more.next(o, o1, Ob.Out.flo(rest, t, o1), 1n, 0n, Flo.size(rest, t), 0n, byte.more(173, o), flo.more(rest, t, o1))
    case Con{Fo.Is.and{}, +rest}:
      +o1 = Ob.Out.byte(131, o)
      more.next(o, o1, Ob.Out.flo(rest, t, o1), 1n, 0n, Flo.size(rest, t), 0n, byte.more(131, o), flo.more(rest, t, o1))
    case Con{Fo.Is.less{}, +rest}:
      +o1 = Ob.Out.byte(84, o)
      more.next(o, o1, Ob.Out.flo(rest, t, o1), 1n, 0n, Flo.size(rest, t), 0n, byte.more(84, o), flo.more(rest, t, o1))
    case Con{Fo.Is.pick{}, +rest}:
      +o1 = Ob.Out.byte(27, o)
      more.next(o, o1, Ob.Out.flo(rest, t, o1), 1n, 0n, Flo.size(rest, t), 0n, byte.more(27, o), flo.more(rest, t, o1))
    case Con{Fo.Is.set{}, +rest}:
      +o1 = Ob.Out.byte(33, o)
      +o2 = Ob.Out.uleb(t, o1)
      more.next(o, o1, Ob.Out.flo(rest, t, o2), 1n, 0n, Nat.add(Lk.Uleb.room(t), Flo.size(rest, t)), 0n, byte.more(33, o),
        more.next(o1, o2, Ob.Out.flo(rest, t, o2), Lk.Uleb.room(t), 0n, Flo.size(rest, t), 0n, uleb.more(5n, t, o1), flo.more(rest, t, o2)))
    case Con{Fo.Is.tee{}, +rest}:
      +o1 = Ob.Out.byte(34, o)
      +o2 = Ob.Out.uleb(t, o1)
      more.next(o, o1, Ob.Out.flo(rest, t, o2), 1n, 0n, Nat.add(Lk.Uleb.room(t), Flo.size(rest, t)), 0n, byte.more(34, o),
        more.next(o1, o2, Ob.Out.flo(rest, t, o2), Lk.Uleb.room(t), 0n, Flo.size(rest, t), 0n, uleb.more(5n, t, o1), flo.more(rest, t, o2)))
    case Con{Fo.Is.get{}, +rest}:
      +o1 = Ob.Out.byte(32, o)
      +o2 = Ob.Out.uleb(t, o1)
      more.next(o, o1, Ob.Out.flo(rest, t, o2), 1n, 0n, Nat.add(Lk.Uleb.room(t), Flo.size(rest, t)), 0n, byte.more(32, o),
        more.next(o1, o2, Ob.Out.flo(rest, t, o2), Lk.Uleb.room(t), 0n, Flo.size(rest, t), 0n, uleb.more(5n, t, o1), flo.more(rest, t, o2)))
    case Con{Fo.Is.num{+hi, +lo}, +rest}:
      +o1 = Ob.Out.byte(66, o)
      +o2 = Ob.Out.sleb(hi, lo, o1)
      more.next(o, o1, Ob.Out.flo(rest, t, o2), 1n, 0n, Nat.add(Sleb.room(10n, hi, lo), Flo.size(rest, t)), 0n, byte.more(66, o),
        more.next(o1, o2, Ob.Out.flo(rest, t, o2), Sleb.room(10n, hi, lo), 0n, Flo.size(rest, t), 0n, sleb.more(10n, hi, lo, o1), flo.more(rest, t, o2)))

def code.more(xs: List<&2, Em.Instr>, +o: Ob.Out) -> More(o, Ob.Out.code(xs, o), Code.size(xs), Code.labs(xs)):
  match xs:
    case Nil{}:
      more.none(o)
    case Con{Em.Instr.get{+i}, +rest}:
      +o1 = Ob.Out.byte(32, o)
      +o2 = Ob.Out.uleb(i, o1)
      more.next(o, o1, Ob.Out.code(rest, o2), 1n, 0n, Nat.add(Lk.Uleb.room(i), Code.size(rest)), Code.labs(rest), byte.more(32, o),
        more.next(o1, o2, Ob.Out.code(rest, o2), Lk.Uleb.room(i), 0n, Code.size(rest), Code.labs(rest), uleb.more(5n, i, o1),
        code.more(rest, o2)))
    case Con{Em.Instr.op{+x}, +rest}:
      +o1 = Ob.Out.byte(Ob.Opcode.byte(x), o)
      more.next(o, o1, Ob.Out.code(rest, o1), 1n, 0n, Code.size(rest), Code.labs(rest), byte.more(Ob.Opcode.byte(x), o),
        code.more(rest, o1))
    case Con{Em.Instr.i64{+hi, +lo}, +rest}:
      +o1 = Ob.Out.byte(66, o)
      +o2 = Ob.Out.sleb(hi, lo, o1)
      more.next(o, o1, Ob.Out.code(rest, o2), 1n, 0n, Nat.add(Sleb.room(10n, hi, lo), Code.size(rest)), Code.labs(rest), byte.more(66, o),
        more.next(o1, o2, Ob.Out.code(rest, o2), Sleb.room(10n, hi, lo), 0n, Code.size(rest), Code.labs(rest), sleb.more(10n, hi, lo, o1),
        code.more(rest, o2)))
    case Con{Em.Instr.load{+a}, +rest}:
      +o1 = Ob.Out.byte(41, o)
      +o2 = Ob.Out.byte(3, o1)
      +o3 = Ob.Out.uleb(a, o2)
      +t1 = Ob.Out.code(rest, o3)
      more.next(o, o1, t1, 1n, 0n, 1n+Nat.add(Lk.Uleb.room(a), Code.size(rest)), Code.labs(rest), byte.more(41, o),
        more.next(o1, o2, t1, 1n, 0n, Nat.add(Lk.Uleb.room(a), Code.size(rest)), Code.labs(rest), byte.more(3, o1),
        more.next(o2, o3, t1, Lk.Uleb.room(a), 0n, Code.size(rest), Code.labs(rest), uleb.more(5n, a, o2),
        code.more(rest, o3))))
    case Con{Em.Instr.set{+i}, +rest}:
      +o1 = Ob.Out.byte(33, o)
      +o2 = Ob.Out.uleb(i, o1)
      more.next(o, o1, Ob.Out.code(rest, o2), 1n, 0n, Nat.add(Lk.Uleb.room(i), Code.size(rest)), Code.labs(rest), byte.more(33, o),
        more.next(o1, o2, Ob.Out.code(rest, o2), Lk.Uleb.room(i), 0n, Code.size(rest), Code.labs(rest), uleb.more(5n, i, o1),
        code.more(rest, o2)))
    case Con{Em.Instr.tee{+i}, +rest}:
      +o1 = Ob.Out.byte(34, o)
      +o2 = Ob.Out.uleb(i, o1)
      more.next(o, o1, Ob.Out.code(rest, o2), 1n, 0n, Nat.add(Lk.Uleb.room(i), Code.size(rest)), Code.labs(rest), byte.more(34, o),
        more.next(o1, o2, Ob.Out.code(rest, o2), Lk.Uleb.room(i), 0n, Code.size(rest), Code.labs(rest), uleb.more(5n, i, o1),
        code.more(rest, o2)))
    case Con{Em.Instr.store{+a}, +rest}:
      +o1 = Ob.Out.byte(55, o)
      +o2 = Ob.Out.byte(3, o1)
      +o3 = Ob.Out.uleb(a, o2)
      +t2 = Ob.Out.code(rest, o3)
      more.next(o, o1, t2, 1n, 0n, 1n+Nat.add(Lk.Uleb.room(a), Code.size(rest)), Code.labs(rest), byte.more(55, o),
        more.next(o1, o2, t2, 1n, 0n, Nat.add(Lk.Uleb.room(a), Code.size(rest)), Code.labs(rest), byte.more(3, o1),
        more.next(o2, o3, t2, Lk.Uleb.room(a), 0n, Code.size(rest), Code.labs(rest), uleb.more(5n, a, o2),
        code.more(rest, o3))))
    case Con{Em.Instr.if{+a, +b}, +rest}:
      +o1 = Ob.Out.byte(4, o)
      +o2 = Ob.Out.byte(126, o1)
      +o3 = Ob.Out.code(a, o2)
      +o4 = Ob.Out.byte(5, o3)
      +o5 = Ob.Out.code(b, o4)
      +o6 = Ob.Out.byte(11, o5)
      +t3 = Ob.Out.code(rest, o6)
      more.next(o, o1, t3, 1n, 0n, 1n+Nat.add(Code.size(a), 1n+Nat.add(Code.size(b), 1n+Code.size(rest))), Nat.add(Code.labs(a), Nat.add(Code.labs(b), Code.labs(rest))), byte.more(4, o),
        more.next(o1, o2, t3, 1n, 0n, Nat.add(Code.size(a), 1n+Nat.add(Code.size(b), 1n+Code.size(rest))), Nat.add(Code.labs(a), Nat.add(Code.labs(b), Code.labs(rest))), byte.more(126, o1),
        more.next(o2, o3, t3, Code.size(a), Code.labs(a), 1n+Nat.add(Code.size(b), 1n+Code.size(rest)), Nat.add(Code.labs(b), Code.labs(rest)), code.more(a, o2),
        more.next(o3, o4, t3, 1n, 0n, Nat.add(Code.size(b), 1n+Code.size(rest)), Nat.add(Code.labs(b), Code.labs(rest)), byte.more(5, o3),
        more.next(o4, o5, t3, Code.size(b), Code.labs(b), 1n+Code.size(rest), Code.labs(rest), code.more(b, o4),
        more.next(o5, o6, t3, 1n, 0n, Code.size(rest), Code.labs(rest), byte.more(11, o5),
        code.more(rest, o6)))))))
    case Con{Em.Instr.ctor{+k, +flags, +lo}, +rest}:
      +o1 = Ob.Out.byte(66, o)
      +o2 = Ob.Out.label(k, p => Ob.Part.ctor{p, flags, lo}, o1)
      more.next(o, o1, Ob.Out.code(rest, o2), 1n, 0n, 10n+Code.size(rest), 1n+Code.labs(rest), byte.more(66, o),
        more.next(o1, o2, Ob.Out.code(rest, o2), 10n, 1n, Code.size(rest), Code.labs(rest), label.more(k, p => Ob.Part.ctor{p, flags, lo}, 10n, p => {==}, o1),
        code.more(rest, o2)))
    case Con{Em.Instr.kind{+k}, +rest}:
      +o1 = Ob.Out.byte(66, o)
      +o2 = Ob.Out.label(k, p => Ob.Part.kind{p}, o1)
      more.next(o, o1, Ob.Out.code(rest, o2), 1n, 0n, 4n+Code.size(rest), 1n+Code.labs(rest), byte.more(66, o),
        more.next(o1, o2, Ob.Out.code(rest, o2), 4n, 1n, Code.size(rest), Code.labs(rest), label.more(k, p => Ob.Part.kind{p}, 4n, p => {==}, o1),
        code.more(rest, o2)))
    case Con{Em.Instr.reg{+i}, +rest}:
      +o1 = Ob.Out.byte(35, o)
      +o2 = Ob.Out.byte(i, o1)
      more.next(o, o1, Ob.Out.code(rest, o2), 1n, 0n, 1n+Code.size(rest), Code.labs(rest), byte.more(35, o),
        more.next(o1, o2, Ob.Out.code(rest, o2), 1n, 0n, Code.size(rest), Code.labs(rest), byte.more(i, o1),
        code.more(rest, o2)))
    case Con{Em.Instr.reg_set{+i}, +rest}:
      +o1 = Ob.Out.byte(36, o)
      +o2 = Ob.Out.byte(i, o1)
      more.next(o, o1, Ob.Out.code(rest, o2), 1n, 0n, 1n+Code.size(rest), Code.labs(rest), byte.more(36, o),
        more.next(o1, o2, Ob.Out.code(rest, o2), 1n, 0n, Code.size(rest), Code.labs(rest), byte.more(i, o1),
        code.more(rest, o2)))
    case Con{Em.Instr.ref{+hi, +s, +k, +u}, +rest}:
      +o1 = Ob.Out.byte(66, o)
      +o2 = Ob.Out.def(s, k, p => Ob.Part.fn_low{s, p, u}, o1)
      +o3 = Ob.Out.high(hi, o2)
      +t4 = Ob.Out.code(rest, o3)
      more.next(o, o1, t4, 1n, 0n, 4n+Nat.add(High.size(hi), Code.size(rest)), Code.labs(rest), byte.more(66, o),
        more.next(o1, o2, t4, 4n, 0n, Nat.add(High.size(hi), Code.size(rest)), Code.labs(rest), def.more(s, k, p => Ob.Part.fn_low{s, p, u}, 4n, p => {==}, o1),
        more.next(o2, o3, t4, High.size(hi), 0n, Code.size(rest), Code.labs(rest), high.more(hi, o2),
        code.more(rest, o3))))
    case Con{Em.Instr.call{+u}, +rest}:
      +o1 = Ob.Out.byte(16, o)
      +o2 = Ob.Out.uleb(u, o1)
      more.next(o, o1, Ob.Out.code(rest, o2), 1n, 0n, Nat.add(Lk.Uleb.room(u), Code.size(rest)), Code.labs(rest), byte.more(16, o),
        more.next(o1, o2, Ob.Out.code(rest, o2), Lk.Uleb.room(u), 0n, Code.size(rest), Code.labs(rest), uleb.more(5n, u, o1),
        code.more(rest, o2)))
    case Con{Em.Instr.br{+u}, +rest}:
      +o1 = Ob.Out.byte(12, o)
      +o2 = Ob.Out.uleb(u, o1)
      more.next(o, o1, Ob.Out.code(rest, o2), 1n, 0n, Nat.add(Lk.Uleb.room(u), Code.size(rest)), Code.labs(rest), byte.more(12, o),
        more.next(o1, o2, Ob.Out.code(rest, o2), Lk.Uleb.room(u), 0n, Code.size(rest), Code.labs(rest), uleb.more(5n, u, o1),
        code.more(rest, o2)))
    case Con{Em.Instr.jump{+f}, +rest}:
      +o1 = Ob.Out.byte(18, o)
      +o2 = Ob.Out.fn(f, o1)
      more.next(o, o1, Ob.Out.code(rest, o2), 1n, 0n, Nat.add(Fn.size(f), Code.size(rest)), Code.labs(rest), byte.more(18, o),
        more.next(o1, o2, Ob.Out.code(rest, o2), Fn.size(f), 0n, Code.size(rest), Code.labs(rest), {\{Nt.Fn.def: +s2 => k2 => u2 => def.more(s2, k2, p2 => Ob.Part.fn{s2, p2, u2}, 4n, p2 => {==}, o1); \{Nt.Fn.rt: u2 => uleb.more(5n, U32.from_nat(u2), o1); \{}}} : @f2: Nt.Fn -> More(o1, Ob.Out.fn(f2, o1), Fn.size(f2), 0n)}(f),
        code.more(rest, o2)))
    case Con{Em.Instr.goto{+y}, +rest}:
      +o1 = Ob.Out.byte(19, o)
      +o2 = Ob.Out.uleb(y, o1)
      +o3 = Ob.Out.byte(0, o2)
      +t5 = Ob.Out.code(rest, o3)
      more.next(o, o1, t5, 1n, 0n, Nat.add(Lk.Uleb.room(y), 1n+Code.size(rest)), Code.labs(rest), byte.more(19, o),
        more.next(o1, o2, t5, Lk.Uleb.room(y), 0n, 1n+Code.size(rest), Code.labs(rest), uleb.more(5n, y, o1),
        more.next(o2, o3, t5, 1n, 0n, Code.size(rest), Code.labs(rest), byte.more(0, o2),
        code.more(rest, o3))))
    case Con{Em.Instr.mask{+m}, +rest}:
      +o1 = Ob.Out.byte(66, o)
      +t10 = Ob.Out.byte(255, o1)
      +t9 = Ob.Out.byte(255, byte.byte(o1))
      +t8 = Ob.Out.byte(240, Fill(4n, o1))
      +t7 = Ob.Out.byte(255, t10)
      +t6 = Ob.Out.byte(119, t9)
      +o2 = Ob.Out.mask(m, o1)
      more.next(o, o1, Ob.Out.code(rest, o2), 1n, 0n, Nat.add(Mask.size(m), Code.size(rest)), Code.labs(rest), byte.more(66, o),
        more.next(o1, o2, Ob.Out.code(rest, o2), Mask.size(m), 0n, Code.size(rest), Code.labs(rest), {\{Em.Mask.none: byte.more(127, o1); \{Em.Mask.aligned: byte.more(120, o1); \{Em.Mask.high: more.next(o1, Fill(4n, o1), Ob.Out.byte(112, Fill(4n, o1)), 4n, 0n, 1n, 0n, fill.more(4n, o1), byte.more(112, Fill(4n, o1))); \{Em.Mask.no_data: more.next(o1, Fill(4n, o1), Ob.Out.byte(117, t8), 4n, 0n, 2n, 0n, fill.more(4n, o1), more.next(Fill(4n, o1), t8, Ob.Out.byte(117, t8), 1n, 0n, 1n, 0n, byte.more(240, Fill(4n, o1)), byte.more(117, t8))); \{Em.Mask.no_u: more.next(o1, t10, t6, 1n, 0n, 5n, 0n, byte.more(255, o1), more.next(t10, t7, t6, 1n, 0n, 4n, 0n, byte.more(255, t10), more.next(t7, Ob.Out.byte(255, t7), t6, 1n, 0n, 3n, 0n, byte.more(255, t7), more.next(Ob.Out.byte(255, t7), byte.byte(o1), t6, 1n, 0n, 2n, 0n, byte.more(255, Ob.Out.byte(255, t7)), more.next(byte.byte(o1), t9, t6, 1n, 0n, 1n, 0n, byte.more(255, byte.byte(o1)), byte.more(119, t9)))))); \{}}}}}} : @m2: Em.Mask -> More(o1, Ob.Out.mask(m2, o1), Mask.size(m2), 0n)}(m),
        code.more(rest, o2)))
    case Con{Em.Instr.i32{+x}, +rest}:
      +o1 = Ob.Out.byte(65, o)
      +o2 = Ob.Out.byte(x, o1)
      more.next(o, o1, Ob.Out.code(rest, o2), 1n, 0n, 1n+Code.size(rest), Code.labs(rest), byte.more(65, o),
        more.next(o1, o2, Ob.Out.code(rest, o2), 1n, 0n, Code.size(rest), Code.labs(rest), byte.more(x, o1),
        code.more(rest, o2)))
    case Con{Em.Instr.lab{+k}, +rest}:
      +o1 = Ob.Out.byte(66, o)
      +o2 = Ob.Out.label(k, p => Ob.Part.kind_low{p}, o1)
      +o3 = Ob.Out.high(Em.Hi(Em.Kind.lab(), Em.Flag.data()), o2)
      +t11 = Ob.Out.code(rest, o3)
      more.next(o, o1, t11, 1n, 0n, 4n+Nat.add(size.Hi(), Code.size(rest)), 1n+Code.labs(rest), byte.more(66, o),
        more.next(o1, o2, t11, 4n, 1n, Nat.add(size.Hi(), Code.size(rest)), Code.labs(rest), label.more(k, p => Ob.Part.kind_low{p}, 4n, p => {==}, o1),
        more.next(o2, o3, t11, size.Hi(), 0n, Code.size(rest), Code.labs(rest), high.more(Em.Hi(Em.Kind.lab(), Em.Flag.data()), o2),
        code.more(rest, o3))))
    case Con{Em.Instr.when{+a}, +rest}:
      +o1 = Ob.Out.byte(4, o)
      +o2 = Ob.Out.byte(64, o1)
      +o3 = Ob.Out.code(a, o2)
      +o4 = Ob.Out.byte(11, o3)
      +t12 = Ob.Out.code(rest, o4)
      more.next(o, o1, t12, 1n, 0n, 1n+Nat.add(Code.size(a), 1n+Code.size(rest)), Nat.add(Code.labs(a), Code.labs(rest)), byte.more(4, o),
        more.next(o1, o2, t12, 1n, 0n, Nat.add(Code.size(a), 1n+Code.size(rest)), Nat.add(Code.labs(a), Code.labs(rest)), byte.more(64, o1),
        more.next(o2, o3, t12, Code.size(a), Code.labs(a), 1n+Code.size(rest), Code.labs(rest), code.more(a, o2),
        more.next(o3, o4, t12, 1n, 0n, Code.size(rest), Code.labs(rest), byte.more(11, o3),
        code.more(rest, o4)))))
    case Con{Em.Instr.loop{+a}, +rest}:
      +o1 = Ob.Out.byte(3, o)
      +o2 = Ob.Out.byte(126, o1)
      +o3 = Ob.Out.code(a, o2)
      +o4 = Ob.Out.byte(11, o3)
      +t13 = Ob.Out.code(rest, o4)
      more.next(o, o1, t13, 1n, 0n, 1n+Nat.add(Code.size(a), 1n+Code.size(rest)), Nat.add(Code.labs(a), Code.labs(rest)), byte.more(3, o),
        more.next(o1, o2, t13, 1n, 0n, Nat.add(Code.size(a), 1n+Code.size(rest)), Nat.add(Code.labs(a), Code.labs(rest)), byte.more(126, o1),
        more.next(o2, o3, t13, Code.size(a), Code.labs(a), 1n+Code.size(rest), Code.labs(rest), code.more(a, o2),
        more.next(o3, o4, t13, 1n, 0n, Code.size(rest), Code.labs(rest), byte.more(11, o3),
        code.more(rest, o4)))))
    case Con{Em.Instr.load8{}, +rest}:
      +o1 = Ob.Out.byte(49, o)
      +o2 = Ob.Out.byte(0, o1)
      +o3 = Ob.Out.byte(0, o2)
      +t14 = Ob.Out.code(rest, o3)
      more.next(o, o1, t14, 1n, 0n, 2n+Code.size(rest), Code.labs(rest), byte.more(49, o),
        more.next(o1, o2, t14, 1n, 0n, 1n+Code.size(rest), Code.labs(rest), byte.more(0, o1),
        more.next(o2, o3, t14, 1n, 0n, Code.size(rest), Code.labs(rest), byte.more(0, o2),
        code.more(rest, o3))))
    case Con{Em.Instr.store8{}, +rest}:
      +o1 = Ob.Out.byte(60, o)
      +o2 = Ob.Out.byte(0, o1)
      +o3 = Ob.Out.byte(0, o2)
      +t15 = Ob.Out.code(rest, o3)
      more.next(o, o1, t15, 1n, 0n, 2n+Code.size(rest), Code.labs(rest), byte.more(60, o),
        more.next(o1, o2, t15, 1n, 0n, 1n+Code.size(rest), Code.labs(rest), byte.more(0, o1),
        more.next(o2, o3, t15, 1n, 0n, Code.size(rest), Code.labs(rest), byte.more(0, o2),
        code.more(rest, o3))))
    case Con{Em.Instr.grow{}, +rest}:
      +o1 = Ob.Out.byte(64, o)
      +o2 = Ob.Out.byte(0, o1)
      more.next(o, o1, Ob.Out.code(rest, o2), 1n, 0n, 1n+Code.size(rest), Code.labs(rest), byte.more(64, o),
        more.next(o1, o2, Ob.Out.code(rest, o2), 1n, 0n, Code.size(rest), Code.labs(rest), byte.more(0, o1),
        code.more(rest, o2)))
    case Con{Em.Instr.flat_load{}, +rest}:
      +o1 = Ob.Out.byte(41, o)
      +o2 = Ob.Out.byte(67, o1)
      +o3 = Ob.Out.byte(1, o2)
      +o4 = Ob.Out.byte(0, o3)
      +t16 = Ob.Out.code(rest, o4)
      more.next(o, o1, t16, 1n, 0n, 3n+Code.size(rest), Code.labs(rest), byte.more(41, o),
        more.next(o1, o2, t16, 1n, 0n, 2n+Code.size(rest), Code.labs(rest), byte.more(67, o1),
        more.next(o2, o3, t16, 1n, 0n, 1n+Code.size(rest), Code.labs(rest), byte.more(1, o2),
        more.next(o3, o4, t16, 1n, 0n, Code.size(rest), Code.labs(rest), byte.more(0, o3),
        code.more(rest, o4)))))
    case Con{Em.Instr.flat_store{}, +rest}:
      +o1 = Ob.Out.byte(55, o)
      +o2 = Ob.Out.byte(67, o1)
      +o3 = Ob.Out.byte(1, o2)
      +o4 = Ob.Out.byte(0, o3)
      +t17 = Ob.Out.code(rest, o4)
      more.next(o, o1, t17, 1n, 0n, 3n+Code.size(rest), Code.labs(rest), byte.more(55, o),
        more.next(o1, o2, t17, 1n, 0n, 2n+Code.size(rest), Code.labs(rest), byte.more(67, o1),
        more.next(o2, o3, t17, 1n, 0n, 1n+Code.size(rest), Code.labs(rest), byte.more(1, o2),
        more.next(o3, o4, t17, 1n, 0n, Code.size(rest), Code.labs(rest), byte.more(0, o3),
        code.more(rest, o4)))))
    case Con{Em.Instr.flo{+x, +t}, +rest}:
      +o1 = Ob.Out.flo(Fo.Flo.code(x), t, o)
      more.next(o, o1, Ob.Out.code(rest, o1), Flo.size(Fo.Flo.code(x), t), 0n, Code.size(rest), Code.labs(rest), flo.more(Fo.Flo.code(x), t, o), code.more(rest, o1))
    case Con{Em.Instr.flat_grow{}, +rest}:
      +o1 = Ob.Out.byte(64, o)
      +o2 = Ob.Out.byte(1, o1)
      more.next(o, o1, Ob.Out.code(rest, o2), 1n, 0n, 1n+Code.size(rest), Code.labs(rest), byte.more(64, o),
        more.next(o1, o2, Ob.Out.code(rest, o2), 1n, 0n, Code.size(rest), Code.labs(rest), byte.more(1, o1),
        code.more(rest, o2)))

# Functions
# ---------

def Locals.size(ls: Maybe<&2, U32>) -> Nat:
  match ls:
    case None{}:
      1n
    case Some{n}:
      1n+Nat.add(Lk.Uleb.room(n), 1n)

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
      more.next(o, o1, Ob.Out.byte(11, o2), Locals.size(ls), 0n, Nat.add(Code.size(xs), 1n), Code.labs(xs), By.maybe(U32, ls, ls2 => More(o, Ob.Out.locals(ls2, o), Locals.size(ls2), 0n), byte.more(0, o), +n => (+o12 = Ob.Out.byte(1, o); +o22 = Ob.Out.uleb(n, o12); more.next(o, o12, Ob.Out.byte(126, o22), 1n, 0n, Nat.add(Lk.Uleb.room(n), 1n), 0n, byte.more(1, o), more.next(o12, o22, Ob.Out.byte(126, o22), Lk.Uleb.room(n), 0n, 1n, 0n, uleb.more(5n, n, o12), byte.more(126, o22))))),
        (%Kt.add.zero(Code.labs(xs)) : More(o1, Ob.Out.byte(11, o2), Nat.add(Code.size(xs), 1n), _); more.next(o1, o2, Ob.Out.byte(11, o2), Code.size(xs), Code.labs(xs), 1n, 0n, code.more(xs, o1), byte.more(11, o2))))

# FACT: how many bytes a function is
def fun.size(+b: Em.Body, +t: Ob.Tables) -> {Ou.size(Fun.out(b, t)) == Fun.size(b) : Nat}:
  %Kt.add.zero(Fun.size(b)) : {Ou.size(Fun.out(b, t)) == _ : Nat}
  Kt.p2.fst({Ou.size(Fun.out(b, t)) == Nat.add(Fun.size(b), 0n) : Nat}, Kt.Yes(Nat.is_le(Labs(Fun.out(b, t)), Nat.add(Fun.labs(b), Tabs.labs(t)))), fun.more(b, t))
