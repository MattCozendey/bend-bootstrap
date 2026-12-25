import Base
import ../../Shared/shared.bend as Sd
import ./store.bend as S

# Parse
# =====
#
# The text of `bend -o` (README 1.4) into the store. The text comes in pieces that each have whole defs.

# Types
# -----

# 24 bytes of a name, in six numbers, after the bytes that prev has: the names are a table of rows, and
# the number of a name is that of the row of its last bytes
type Bytes is Data:
  Bytes{prev: U32, a: U32, b: U32, c: U32, d: U32, e: U32, f: U32, next: U32}

type Names is Type:
  # vars: under the number of a name, 1 and the level of the variable that has it, or 0; and from
  # LEVELS on, whether the variable of a level was read
  Names{rows: Array<Bytes>, heads: Array<U32>, count: U32, vars: Array<U32>}

# c: the byte that is next, or 0; and bs those after it. bad: the text is not a book
type Src is Type:
  Src{s: S.St, bs: List<&2, Word(8n)>, c: U32, bad: Bool, ns: Names}

type Got is Type:
  Got{p: Src, x: U32}

type Is is Type:
  Is{p: Src, ok: Bool}

type Chunk is Type:
  # more: the name goes on
  Chunk{bs: List<&2, Word(8n)>, y: U32, more: Bool, a: U32, b: U32, c: U32, d: U32, e: U32, f: U32}

# what is read next. A term t that was read has a name of its own in the job after it
type Read is Type:
  Read.done{p: Src, t: U32}
  Read.term{p: Src}
  # a ∀ or Σ of the kind k: its domain, and its body
  Read.dom{p: Src, k: U32, q: U32, x: U32}
  Read.body{p: Src, k: U32, q: U32, x: U32, old: U32, a: U32}
  Read.lam{p: Src, q: U32, x: U32, old: U32}
  Read.let{p: Src, q: U32, x: U32}
  Read.in{p: Src, q: U32, x: U32, old: U32, v: U32}
  # after {
  Read.brace{p: Src}
  Read.side{p: Src, a: U32}
  Read.eql{p: Src, a: U32, b: U32}
  Read.ann{p: Src, x: U32}
  Read.typ{p: Src}
  # after ( or a comma. top: after (
  Read.tup{p: Src, top: Bool}
  Read.first{p: Src, top: Bool, q: U32}
  Read.pair{p: Src, q: U32, a: U32}
  Read.min{p: Src, a: U32}
  Read.args{p: Src, f: U32}
  Read.arg{p: Src, f: U32, q: U32}
  # after λ{
  Read.prj{p: Src}
  Read.mat{p: Src, k: U32}
  Read.arm{p: Src, k: U32, h: U32}
  # after %
  Read.rwt{p: Src}
  Read.motive{p: Src, e: U32, x: U32, h: U32, oldx: U32, oldh: U32}
  Read.last{p: Src, e: U32, m: U32}

# Bytes
# -----

def Src.new(s: S.St, bs: List<&2, Word(8n)>, bad: Bool, ns: Names) -> Src:
  match bs:
    case Nil{}:
      Src{s, Nil{}, 0, bad, ns}
    case Con{b, rest}:
      Src{s, rest, Sd.Byte.to_u32(b), bad, ns}

def Src.next(p: Src) -> Src:
  match p:
    case Src{s, bs, _, bad, ns}:
      Src.new(s, bs, bad, ns)

def Src.fail(p: Src) -> Src:
  match p:
    case Src{s, _, _, _, ns}:
      Src{s, Nil{}, 0, True{}, ns}

def Byte.is_space(+c: U32) -> Bool:
  Bool.or(U32.is_eq(c, 32), U32.is_eq(c, 10))

def Src.skip.go(bs: List<&2, Word(8n)>, space: Bool, c: U32, s: S.St, bad: Bool, ns: Names) -> Src:
  match bs space:
    case bs False{}:
      Src{s, bs, c, bad, ns}
    case Nil{} True{}:
      Src{s, Nil{}, 0, bad, ns}
    case Con{b, rest} True{}:
      +x = Sd.Byte.to_u32(b)
      Src.skip.go(rest, Byte.is_space(x), x, s, bad, ns)

# without the spaces that are next
def Src.skip(p: Src) -> Src:
  match p:
    case Src{s, bs, +c, bad, ns}:
      Src.skip.go(bs, Byte.is_space(c), c, s, bad, ns)

def Is.if(ok: Bool, p: Src) -> Is:
  match ok:
    case True{}:
      Is{Src.next(p), True{}}
    case False{}:
      Is{p, False{}}

def Is.at(p: Src, x: U32) -> Is:
  match p:
    case Src{s, bs, +c, bad, ns}:
      Is.if(U32.is_eq(c, x), Src{s, bs, c, bad, ns})

# whether the byte x is next, after spaces; if so, it is read
def Is.next(p: Src, x: U32) -> Is:
  Is.at(Src.skip(p), x)

def Src.must(r: Is) -> Src:
  match r:
    case Is{p, True{}}:
      p
    case Is{p, False{}}:
      Src.fail(p)

def Is.see(p: Src, x: U32) -> Is:
  match p:
    case Src{s, bs, +c, bad, ns}:
      Is{Src{s, bs, c, bad, ns}, U32.is_eq(c, x)}

# whether the byte x is next, after spaces; it is not read
def Is.look(p: Src, x: U32) -> Is:
  Is.see(Src.skip(p), x)

# reads the byte x, which must be next
def Src.eat(p: Src, x: U32) -> Src:
  Src.must(Is.next(p, x))

# reads => or ->
def Src.arrow(p: Src, x: U32) -> Src:
  Src.eat(Src.eat(p, x), 62)

def Quan.plus(r: Is) -> Got:
  match r:
    case Is{p, True{}}:
      Got{p, 2}
    case Is{p, False{}}:
      Got{p, 1}

# the quantity that is next: 0 for -, 2 for +, and 1 for none
def Quan.minus(r: Is) -> Got:
  match r:
    case Is{p, True{}}:
      Got{p, 0}
    case Is{p, False{}}:
      Quan.plus(Is.at(p, 43))

def Quan.next(p: Src) -> Got:
  Quan.minus(Is.next(p, 45))

# Names
# -----

def LEVELS() -> U32:
  262144

def Byte.is_name(+c: U32) -> Bool:
  Bool.or(
    U32.is_lt(U32.sub(U32.or(c, 32), 97), 26), Bool.or(U32.is_lt(U32.sub(c, 48), 10), Bool.or(U32.is_eq(c, 95), U32.is_eq(c, 46))))

# at most n bytes of a name; y is the next one, and named: it is one of a name
def Chunk.go(n: Nat, named: Bool, bs: List<&2, Word(8n)>, y: U32, a: U32, +b: U32, +c: U32, +d: U32, +e: U32, +f: U32) -> Chunk:
  match n named bs:
    case _ False{} bs:
      Chunk{bs, y, False{}, a, b, c, d, e, f}
    case 0n True{} bs:
      Chunk{bs, y, True{}, a, b, c, d, e, f}
    case 1n+_ True{} Nil{}:
      Chunk{Nil{}, 0, False{}, U32.or(U32.shln(a, 8n), U32.shrn(b, 24n)), U32.or(U32.shln(b, 8n), U32.shrn(c, 24n)), U32.or(U32.shln(c, 8n), U32.shrn(d, 24n)), U32.or(U32.shln(d, 8n), U32.shrn(e, 24n)), U32.or(U32.shln(e, 8n), U32.shrn(f, 24n)), U32.or(U32.shln(f, 8n), y)}
    case 1n+p True{} Con{x, rest}:
      +z = Sd.Byte.to_u32(x)
      Chunk.go(
        p, Byte.is_name(z), rest, z, U32.or(U32.shln(a, 8n), U32.shrn(b, 24n)), U32.or(U32.shln(b, 8n), U32.shrn(c, 24n)), U32.or(U32.shln(c, 8n), U32.shrn(d, 24n)), U32.or(U32.shln(d, 8n), U32.shrn(e, 24n)), U32.or(U32.shln(e, 8n), U32.shrn(f, 24n)), U32.or(U32.shln(f, 8n), y))

# the walk of a chain is at the row i. end: i is the result
type Seek is Type:
  Seek{rows: Array<Bytes>, i: U32, end: Bool}

def Bytes.is(x: Bytes, y: Bytes) -> Bool & U32:
  match x y:
    case Bytes{p, a, b, c, d, e, f, _} Bytes{p2, a2, b2, c2, d2, e2, f2, next}:
      (U32.is_zero(
         U32.or(
           U32.or(U32.or(U32.xor(p, p2), U32.xor(a, a2)), U32.or(U32.xor(b, b2), U32.xor(c, c2))),
           U32.or(U32.or(U32.xor(d, d2), U32.xor(e, e2)), U32.xor(f, f2)))),
       next)

def Seek.if(r: Bool & U32, rows: Array<Bytes>, i: U32) -> Seek:
  (+hit, +next) = r
  Seek{rows, Bool.pick(U32, hit, i, next), Bool.or(hit, U32.is_zero(next))}

def Seek.next(r: Array<Bytes> & Bytes, x: Bytes, i: U32) -> Seek:
  (rows, y) = r
  Seek.if(Bytes.is(x, y), rows, i)

def Seek.go(n: Nat, w: Seek, +x: Bytes) -> Seek:
  match n w:
    case 0n w:
      w
    case 1n+_ Seek{rows, i, True{}}:
      Seek{rows, i, True{}}
    case 1n+p Seek{rows, +i, False{}}:
      Seek.go(p, Seek.next(Array.get(Bytes, rows, i), x, i), x)

# the rest of a name, whose first bytes are the name prev
type Named is Type:
  Named{ns: Names, i: U32}

def Bytes.after(x: Bytes, next: U32) -> Bytes:
  match x:
    case Bytes{p, a, b, c, d, e, f, _}:
      Bytes{p, a, b, c, d, e, f, next}

def Name.new(none: Bool, i: U32, rows: Array<Bytes>, heads: Array<U32>, +count: U32, vars: Array<U32>, x: Bytes, h: U32, first: U32) -> Named:
  match none:
    case False{}:
      Named{Names{rows, heads, count, vars}, i}
    case True{}:
      Named{
        Names{Array.set(Bytes, rows, count, Bytes.after(x, first)), Array.set(U32, heads, h, count), U32.inc(count), vars}, count}

def Name.found(w: Seek, heads: Array<U32>, count: U32, vars: Array<U32>, x: Bytes, h: U32, first: U32) -> Named:
  match w:
    case Seek{rows, +i, _}:
      Name.new(U32.is_zero(i), i, rows, heads, count, vars, x, h, first)

def Name.first(r: Array<U32> & U32, rows: Array<Bytes>, count: U32, vars: Array<U32>, +x: Bytes, h: U32) -> Named:
  (heads, +first) = r
  Name.found(Seek.go(S.STEPS(), Seek{rows, first, U32.is_zero(first)}, x), heads, count, vars, x, h, first)

def Bytes.hash(x: Bytes) -> U32:
  match x:
    case Bytes{p, a, b, c, d, e, f, _}:
      U32.and(S.Hash.of(S.Hash.of(p, a, b, c), d, e, f), 262143)

# the number of the bytes x
def Name.of(ns: Names, +x: Bytes) -> Named:
  match ns:
    case Names{rows, heads, count, vars}:
      +h = Bytes.hash(x)
      Name.first(Array.get(U32, heads, h), rows, count, vars, x, h)

type Naming is Type:
  Naming{ns: Names, prev: U32, bs: List<&2, Word(8n)>, y: U32, more: Bool}

def Naming.of(r: Named, bs: List<&2, Word(8n)>, y: U32, more: Bool) -> Naming:
  match r:
    case Named{ns, i}:
      Naming{ns, i, bs, y, more}

def Naming.next(c: Chunk, ns: Names, prev: U32) -> Naming:
  match c:
    case Chunk{bs, y, more, a, b, c, d, e, f}:
      Naming.of(Name.of(ns, Bytes{prev, a, b, c, d, e, f, 0}), bs, y, more)

def Naming.go(n: Nat, w: Naming) -> Naming:
  match n w:
    case 0n w:
      w
    case 1n+_ Naming{ns, i, bs, y, False{}}:
      Naming{ns, i, bs, y, False{}}
    case 1n+p Naming{ns, i, bs, y, True{}}:
      Naming.go(p, Naming.next(Chunk.go(24n, True{}, bs, y, 0, 0, 0, 0, 0, 0), ns, i))

def Naming.end(w: Naming, s: S.St, bad: Bool) -> Got:
  match w:
    case Naming{ns, i, bs, y, _}:
      Got{Src{s, bs, y, bad, ns}, i}

def Name.if(named: Bool, p: Src) -> Got:
  match named p:
    case True{} Src{s, bs, c, bad, ns}:
      Naming.end(Naming.go(S.STEPS(), Naming{ns, 0, bs, c, True{}}), s, bad)
    case False{} p:
      Got{Src.fail(p), 0}

def Name.at(p: Src) -> Got:
  match p:
    case Src{s, bs, +c, bad, ns}:
      Name.if(Byte.is_name(c), Src{s, bs, c, bad, ns})

# the name that is next
def Name.next(p: Src) -> Got:
  Name.at(Src.skip(p))

# the label () has the number 4
def Label.unit(p: Src) -> Got:
  Got{Src.eat(p, 41), 4}

def Label.dot(dot: Bool, p: Src) -> Got:
  match dot:
    case True{}:
      Name.at(Src.eat(p, 46))
    case False{}:
      Name.at(p)

def Label.if(r: Is, dot: Bool) -> Got:
  match r:
    case Is{p, True{}}:
      Label.unit(p)
    case Is{p, False{}}:
      Label.dot(dot, p)

# the label that is next; dot: with a dot before it, but for ()
def Label.next(p: Src, dot: Bool) -> Got:
  Label.if(Is.next(p, 40), dot)

# Variables
# ---------

def Vars.set(ns: Names, k: U32, v: U32) -> Names:
  match ns:
    case Names{rows, heads, count, vars}:
      Names{rows, heads, count, Array.set(U32, vars, k, v)}

type Var is Type:
  Var{ns: Names, v: U32}

def Vars.got(r: Array<U32> & U32, rows: Array<Bytes>, heads: Array<U32>, count: U32) -> Var:
  (vars, v) = r
  Var{Names{rows, heads, count, vars}, v}

def Vars.get(ns: Names, k: U32) -> Var:
  match ns:
    case Names{rows, heads, count, vars}:
      Vars.got(Array.get(U32, vars, k), rows, heads, count)

def Bound.new(r: Var, s: S.St, bs: List<&2, Word(8n)>, c: U32, bad: Bool, k: U32, +l: U32) -> Got:
  match r:
    case Var{ns, old}:
      Got{Src{s, bs, c, bad, Vars.set(Vars.set(ns, k, U32.inc(l)), U32.add(LEVELS(), l), 0)}, old}

# the name k is the variable of the level l; what it was before
def Bound.push(p: Src, +k: U32, l: U32) -> Got:
  match p:
    case Src{s, bs, c, bad, ns}:
      Bound.new(Vars.get(ns, k), s, bs, c, bad, k, l)

def Bound.end(r: Var, s: S.St, bs: List<&2, Word(8n)>, c: U32, bad: Bool, k: U32, old: U32) -> Got:
  match r:
    case Var{ns, used}:
      Got{Src{s, bs, c, bad, Vars.set(ns, k, old)}, used}

# the name k is what it was before; whether the variable of the level l was read
def Bound.pop(p: Src, k: U32, l: U32, old: U32) -> Got:
  match p:
    case Src{s, bs, c, bad, ns}:
      Bound.end(Vars.get(ns, U32.add(LEVELS(), l)), s, bs, c, bad, k, old)

# Terms
# -----

def Read.made(r: S.St & U32, bs: List<&2, Word(8n)>, c: U32, bad: Bool, ns: Names) -> Read:
  (s, t) = r
  Read.done{Src{s, bs, c, bad, ns}, t}

# v: 1 and the level of the variable k, or 0 for a def
def Ident.if(free: Bool, ns: Names, s: S.St, bs: List<&2, Word(8n)>, c: U32, bad: Bool, k: U32, +v: U32, l: U32) -> Read:
  match free:
    case True{}:
      Read.done{Src{s, bs, c, bad, ns}, S.Ref.ref(k)}
    case False{}:
      Read.done{Src{s, bs, c, bad, Vars.set(ns, U32.add(262143, v), 1)}, S.Ref.var(U32.sub(l, v))}

def Ident.got(r: Var, s: S.St, bs: List<&2, Word(8n)>, c: U32, bad: Bool, k: U32, l: U32) -> Read:
  match r:
    case Var{ns, +v}:
      Ident.if(U32.is_zero(v), ns, s, bs, c, bad, k, v, l)

def Ident.of(r: Got, l: U32) -> Read:
  match r:
    case Got{Src{s, bs, c, bad, ns}, +k}:
      Ident.got(Vars.get(ns, k), s, bs, c, bad, k, l)

def Leaf.of(r: Got) -> Read:
  match r:
    case Got{p, k}:
      Read.done{p, S.Ref.lab(k)}

# a binder: its quantity and its name
type Binder is Type:
  Binder{p: Src, q: U32, x: U32}

def Binder.name(r: Got, q: U32) -> Binder:
  match r:
    case Got{p, x}:
      Binder{p, q, x}

def Binder.quan(r: Got) -> Binder:
  match r:
    case Got{p, q}:
      Binder.name(Name.next(p), q)

def Binder.next(p: Src) -> Binder:
  Binder.quan(Quan.next(p))

def Dom.of(b: Binder, k: U32) -> Read:
  match b:
    case Binder{p, q, x}:
      Read.dom{Src.eat(p, 58), k, q, x}

def Let.of(b: Binder) -> Read:
  match b:
    case Binder{p, q, x}:
      Read.let{Src.eat(p, 61), q, x}

def Lam.push(r: Got, q: U32, x: U32) -> Read:
  match r:
    case Got{p, old}:
      Read.lam{p, q, x, old}

def Lam.of(b: Binder, l: U32) -> Read:
  match b:
    case Binder{p, q, +x}:
      Lam.push(Bound.push(Src.arrow(p, 61), x, l), q, x)

def Mat.of(r: Got) -> Read:
  match r:
    case Got{p, k}:
      Read.mat{Src.eat(p, 58), k}

def Match.unit(r: Is) -> Read:
  match r:
    case Is{p, True{}}:
      Read.prj{Src.eat(Src.eat(p, 41), 58)}
    case Is{p, False{}}:
      Mat.of(Label.unit(p))

def Match.paren(r: Is) -> Read:
  match r:
    case Is{p, True{}}:
      Match.unit(Is.next(p, 44))
    case Is{p, False{}}:
      Mat.of(Label.dot(True{}, p))

def Match.of(r: Is) -> Read:
  match r:
    case Is{p, True{}}:
      Read.done{p, S.EFQ()}
    case Is{p, False{}}:
      Match.paren(Is.next(p, 40))

# after λ
def Lambda.of(r: Is, l: U32) -> Read:
  match r:
    case Is{p, True{}}:
      Match.of(Is.next(p, 125))
    case Is{p, False{}}:
      Lam.of(Binder.next(p), l)

def Brace.of(r: Is) -> Read:
  match r:
    # {==}
    case Is{p, True{}}:
      Read.done{Src.eat(Src.eat(p, 61), 125), S.RFL()}
    case Is{p, False{}}:
      Read.brace{p}

def Paren.of(r: Is) -> Read:
  match r:
    case Is{p, True{}}:
      Read.done{p, S.Lab.unit()}
    case Is{p, False{}}:
      Read.tup{p, True{}}

def Star.if(is_two: Bool, p: Src) -> Read:
  match is_two:
    case True{}:
      Read.done{Src.next(p), S.T2()}
    case False{}:
      Read.done{Src.eat(p, 49), S.T1()}

def Star.at(p: Src) -> Read:
  match p:
    case Src{s, bs, +c, bad, ns}:
      Star.if(U32.is_eq(c, 50), Src{s, bs, c, bad, ns})

def Star.of(r: Is) -> Read:
  match r:
    case Is{p, True{}}:
      Read.typ{p}
    case Is{p, False{}}:
      Star.at(p)

def Greek.of(r: Is, l: U32) -> Read:
  match r:
    case Is{p, True{}}:
      Lambda.of(Is.next(p, 123), l)
    case Is{p, False{}}:
      Dom.of(Binder.next(Src.next(p)), S.K.SIG())

# the labels of an enum, after < or a comma
type Labels is Type:
  Labels{p: Src, ks: U32}

def Labels.put.at(r: S.St & U32, bs: List<&2, Word(8n)>, c: U32, bad: Bool, ns: Names) -> Labels:
  (s, ks) = r
  Labels{Src{s, bs, c, bad, ns}, ks}

def Labels.put(k: U32, r: Labels) -> Labels:
  match r:
    case Labels{Src{s, bs, c, bad, ns}, ks}:
      Labels.put.at(S.Labels.put(k, (s, ks)), bs, c, bad, ns)

# way: 0 a label is next, 1 the end
type Items is Type:
  Items{end: Bool, p: Src, k: U32}

def Items.comma(r: Is, k: U32) -> Items:
  match r:
    case Is{p, _}:
      Items{False{}, p, k}

def Items.label(r: Got) -> Items:
  match r:
    case Got{p, k}:
      Items.comma(Is.next(p, 44), k)

def Items.of(r: Is) -> Items:
  match r:
    case Is{p, True{}}:
      Items{True{}, p, 0}
    case Is{p, False{}}:
      Items.label(Label.next(p, False{}))

def Items.stop(end: Bool, +bad: Bool, s: S.St, bs: List<&2, Word(8n)>, c: U32, ns: Names, k: U32) -> Items:
  Items{Bool.or(end, bad), Src{s, bs, c, bad, ns}, k}

# a text that is bad ends the list
def Items.next(x: Items) -> Items:
  match x:
    case Items{end, Src{s, bs, c, +bad, ns}, k}:
      Items.stop(end, bad, s, bs, c, ns, k)

def Items.go(n: Nat, x: Items) -> Labels:
  match n x:
    case 0n Items{_, p, _}:
      Labels{Src.fail(p), 0}
    case 1n+_ Items{True{}, p, _}:
      Labels{p, 0}
    case 1n+p Items{False{}, t, k}:
      Labels.put(k, Items.go(p, Items.next(Items.of(Is.next(t, 62)))))

def Enum.of(r: Labels) -> Read:
  match r:
    case Labels{p, ks}:
      Read.done{p, S.Labels.enum(ks)}

# way: what the first byte of a term says
def Term.go(way: Nat, p: Src, l: U32) -> Read:
  match way:
    case 0n:
      Ident.of(Name.at(p), l)
    # (
    case 1n:
      Paren.of(Is.next(Src.next(p), 41))
    # the first byte of λ or Σ: the second one says which
    case 2n:
      Greek.of(Is.at(Src.next(p), 187), l)
    # ∀
    case 3n:
      Dom.of(Binder.next(Src.next(Src.next(Src.next(p)))), S.K.ALL())
    # {
    case 4n:
      Brace.of(Is.next(Src.next(p), 61))
    # .
    case 5n:
      Leaf.of(Label.next(p, True{}))
    # *
    case 6n:
      Star.of(Is.next(Src.next(p), 40))
    # <
    case 7n:
      Enum.of(Items.go(S.STEPS(), Items.of(Is.next(Src.next(p), 62))))
    # !
    case 8n:
      Let.of(Binder.next(Src.next(p)))
    # %
    case _:
      Read.rwt{Src.next(p)}

def Term.way(+c: U32) -> Nat:
  Bool.pick(
    Nat, U32.is_eq(c, 40), 1n,
    Bool.pick(
      Nat, U32.is_eq(c, 206), 2n,
      Bool.pick(
        Nat, U32.is_eq(c, 46), 5n,
        Bool.pick(
          Nat, Byte.is_name(c), 0n,
          Bool.pick(
            Nat, U32.is_eq(c, 226), 3n,
            Bool.pick(
              Nat, U32.is_eq(c, 123), 4n,
              Bool.pick(
                Nat, U32.is_eq(c, 42), 6n,
                Bool.pick(Nat, U32.is_eq(c, 60), 7n, Bool.pick(Nat, U32.is_eq(c, 33), 8n, Bool.pick(Nat, U32.is_eq(c, 37), 9n, 0n))))))))))

def Term.at(p: Src, l: U32) -> Read:
  match p:
    case Src{s, bs, +c, bad, ns}:
      Term.go(Term.way(c), Src{s, bs, c, bad, ns}, l)

# What follows a term t
# ---------------------

def Dom.push(r: Got, k: U32, q: U32, x: U32, a: U32) -> Read:
  match r:
    case Got{p, old}:
      Read.body{p, k, q, x, old, a}

def Dom.next(r: Got, k: U32, q: U32, +x: U32, l: U32) -> Read:
  match r:
    case Got{p, a}:
      Dom.push(Bound.push(Src.arrow(p, 45), x, l), k, q, x, a)

# a new term of a row
def Got.made(r: S.St & U32, bs: List<&2, Word(8n)>, c: U32, bad: Bool, ns: Names) -> Got:
  (s, t) = r
  Got{Src{s, bs, c, bad, ns}, t}

def Body.made(r: Got, k: U32, q: U32, a: U32, b: U32) -> Got:
  match r:
    case Got{Src{s, bs, c, bad, ns}, used}:
      Got.made(S.Mk.two(s, k, U32.or(q, U32.shln(used, 26n)), a, b, 1), bs, c, bad, ns)

def Body.end(r: Got, k: U32, q: U32, x: U32, old: U32, a: U32, l: U32) -> Got:
  match r:
    case Got{p, b}:
      Body.made(Bound.pop(p, x, l, old), k, q, a, b)

def Lam.made(r: Got, q: U32, f: U32) -> Got:
  match r:
    case Got{Src{s, bs, c, bad, ns}, _}:
      Got.made(S.Mk.one(s, S.K.LAM(), q, f, 1), bs, c, bad, ns)

def Lam.end(r: Got, q: U32, x: U32, old: U32, l: U32) -> Got:
  match r:
    case Got{p, f}:
      Lam.made(Bound.pop(p, x, l, old), q, f)

def Let.push(r: Got, q: U32, x: U32, v: U32) -> Read:
  match r:
    case Got{p, old}:
      Read.in{p, q, x, old, v}

def Let.next(r: Got, q: U32, +x: U32, l: U32) -> Read:
  match r:
    case Got{p, v}:
      Let.push(Bound.push(Src.eat(p, 59), x, l), q, x, v)

def In.made(r: Got, q: U32, v: U32, f: U32) -> Got:
  match r:
    case Got{Src{s, bs, c, bad, ns}, _}:
      Got.made(S.Mk.two(s, S.K.LET(), q, v, f, 1), bs, c, bad, ns)

def In.end(r: Got, q: U32, x: U32, old: U32, v: U32, l: U32) -> Got:
  match r:
    case Got{p, f}:
      In.made(Bound.pop(p, x, l, old), q, v, f)

def Brace.if(r: Is, a: U32) -> Read:
  match r:
    case Is{p, True{}}:
      Read.side{Src.eat(p, 61), a}
    case Is{p, False{}}:
      Read.ann{Src.eat(p, 58), a}

def Brace.next(r: Got) -> Read:
  match r:
    case Got{p, a}:
      Brace.if(Is.next(p, 61), a)

def Side.next(r: Got, a: U32) -> Read:
  match r:
    case Got{p, b}:
      Read.eql{Src.eat(p, 58), a, b}

def Src.three(p: Src, k: U32, a: U32, b: U32, c: U32, d: U32) -> Got:
  match p:
    case Src{s, bs, y, bad, ns}:
      Got.made(S.Mk.three(s, k, a, b, c, d), bs, y, bad, ns)

def Src.two(p: Src, k: U32, a: U32, b: U32) -> Got:
  match p:
    case Src{s, bs, c, bad, ns}:
      Got.made(S.Mk.two(s, k, 0, a, b, 0), bs, c, bad, ns)

def Src.one(p: Src, k: U32, a: U32) -> Got:
  match p:
    case Src{s, bs, c, bad, ns}:
      Got.made(S.Mk.one(s, k, 0, a, 0), bs, c, bad, ns)

def Eql.end(r: Got, a: U32, b: U32) -> Got:
  match r:
    case Got{p, t}:
      Src.three(Src.eat(p, 125), S.K.EQL(), a, b, t, 0)

def Ann.end(r: Got, x: U32) -> Got:
  match r:
    case Got{p, t}:
      Src.two(Src.eat(p, 125), S.K.ANN(), x, t)

def Typ.end(r: Got) -> Got:
  match r:
    case Got{p, q}:
      Src.one(Src.eat(p, 41), S.K.TYP(), q)

def Tup.quan(r: Got, top: Bool) -> Read:
  match r:
    case Got{p, q}:
      Read.first{p, top, q}

def First.min(r: Is, a: U32) -> Read:
  match r:
    case Is{p, True{}}:
      # <&>
      Read.min{Src.eat(Src.eat(p, 38), 62), a}
    case Is{p, False{}}:
      Read.args{p, a}

# a lone term in brackets has no quantity
def First.if(ok: Bool, top: Bool, p: Src, a: U32) -> Read:
  match ok top:
    case False{} _:
      Read.done{Src.fail(p), 0}
    case True{} False{}:
      Read.done{Src.eat(p, 41), a}
    case True{} True{}:
      First.min(Is.next(p, 60), a)

def First.comma(r: Is, top: Bool, +q: U32, a: U32) -> Read:
  match r:
    case Is{p, True{}}:
      Read.pair{p, q, a}
    case Is{p, False{}}:
      First.if(U32.is_eq(q, 1), top, p, a)

def First.next(r: Got, top: Bool, q: U32) -> Read:
  match r:
    case Got{p, a}:
      First.comma(Is.next(p, 44), top, q, a)

def Pair.end(r: Got, q: U32, a: U32) -> Got:
  match r:
    case Got{Src{s, bs, c, bad, ns}, b}:
      Got.made(S.Mk.tup(s, q, a, b), bs, c, bad, ns)

def Min.end(r: Got, a: U32) -> Got:
  match r:
    case Got{p, b}:
      Src.two(Src.eat(p, 41), S.K.MIN(), a, b)

def Args.quan(r: Got, f: U32) -> Read:
  match r:
    case Got{p, q}:
      Read.arg{p, f, q}

def Args.bad(bad: Bool, s: S.St, bs: List<&2, Word(8n)>, c: U32, ns: Names, f: U32) -> Read:
  match bad:
    case True{}:
      Read.done{Src{s, bs, c, True{}, ns}, 0}
    case False{}:
      Args.quan(Quan.next(Src{s, bs, c, False{}, ns}), f)

def Args.if(r: Is, f: U32) -> Read:
  match r:
    case Is{p, True{}}:
      Read.done{p, f}
    case Is{Src{s, bs, c, bad, ns}, False{}}:
      Args.bad(bad, s, bs, c, ns, f)

def Arg.made(r: Got) -> Read:
  match r:
    case Got{p, f}:
      Read.args{p, f}

def Arg.next(r: Got, f: U32, q: U32) -> Read:
  match r:
    case Got{Src{s, bs, c, bad, ns}, x}:
      Arg.made(Got.made(S.Mk.app(s, q, f, x), bs, c, bad, ns))

def Prj.end(r: Got) -> Got:
  match r:
    case Got{p, h}:
      Src.one(Src.eat(p, 125), S.K.PRJ(), h)

def Mat.next(r: Got, k: U32) -> Read:
  match r:
    case Got{p, h}:
      Read.arm{Src.eat(p, 59), k, h}

def Arm.made(p: Src, k: U32, h: U32, m: U32) -> Got:
  match p:
    case Src{s, bs, c, bad, ns}:
      Got.made(S.Mk.mat(s, k, h, m), bs, c, bad, ns)

def Arm.end(r: Got, k: U32, h: U32) -> Got:
  match r:
    case Got{p, m}:
      Arm.made(Src.eat(p, 125), k, h, m)

def Rwt.h.push(r: Got, e: U32, x: U32, h: U32, oldx: U32) -> Read:
  match r:
    case Got{p, oldh}:
      Read.motive{p, e, x, h, oldx, oldh}

def Rwt.x.push(r: Got, e: U32, x: U32, +h: U32, l: U32) -> Read:
  match r:
    case Got{p, oldx}:
      Rwt.h.push(Bound.push(p, h, U32.inc(l)), e, x, h, oldx)

def Rwt.h(r: Got, e: U32, +x: U32, +l: U32) -> Read:
  match r:
    case Got{p, h}:
      Rwt.x.push(Bound.push(Src.arrow(p, 61), x, l), e, x, h, l)

def Rwt.x(r: Got, e: U32, l: U32) -> Read:
  match r:
    case Got{p, x}:
      Rwt.h(Name.next(Src.eat(p, 44)), e, x, l)

def Rwt.next(r: Got, l: U32) -> Read:
  match r:
    case Got{p, e}:
      Rwt.x(Name.next(Src.eat(p, 58)), e, l)

def Motive.x(r: Got, e: U32, m: U32) -> Read:
  match r:
    case Got{p, _}:
      Read.last{Src.eat(p, 59), e, m}

def Motive.h(r: Got, e: U32, m: U32, x: U32, oldx: U32, l: U32) -> Read:
  match r:
    case Got{p, _}:
      Motive.x(Bound.pop(p, x, l, oldx), e, m)

def Motive.next(r: Got, e: U32, x: U32, h: U32, oldx: U32, oldh: U32, +l: U32) -> Read:
  match r:
    case Got{p, m}:
      Motive.h(Bound.pop(p, h, U32.inc(l), oldh), e, m, x, oldx, l)

def Last.end(r: Got, e: U32, m: U32) -> Got:
  match r:
    case Got{p, f}:
      Src.three(p, S.K.RWT(), e, m, f, 2)

# no step is left
def Read.halt(j: Read) -> Got:
  match j:
    case Read.done{p, _}:
      Got{Src.fail(p), 0}
    case Read.term{p}:
      Got{Src.fail(p), 0}
    case Read.dom{p, _, _, _}:
      Got{Src.fail(p), 0}
    case Read.body{p, _, _, _, _, _}:
      Got{Src.fail(p), 0}
    case Read.lam{p, _, _, _}:
      Got{Src.fail(p), 0}
    case Read.let{p, _, _}:
      Got{Src.fail(p), 0}
    case Read.in{p, _, _, _, _}:
      Got{Src.fail(p), 0}
    case Read.brace{p}:
      Got{Src.fail(p), 0}
    case Read.side{p, _}:
      Got{Src.fail(p), 0}
    case Read.eql{p, _, _}:
      Got{Src.fail(p), 0}
    case Read.ann{p, _}:
      Got{Src.fail(p), 0}
    case Read.typ{p}:
      Got{Src.fail(p), 0}
    case Read.tup{p, _}:
      Got{Src.fail(p), 0}
    case Read.first{p, _, _}:
      Got{Src.fail(p), 0}
    case Read.pair{p, _, _}:
      Got{Src.fail(p), 0}
    case Read.min{p, _}:
      Got{Src.fail(p), 0}
    case Read.args{p, _}:
      Got{Src.fail(p), 0}
    case Read.arg{p, _, _}:
      Got{Src.fail(p), 0}
    case Read.prj{p}:
      Got{Src.fail(p), 0}
    case Read.mat{p, _}:
      Got{Src.fail(p), 0}
    case Read.arm{p, _, _}:
      Got{Src.fail(p), 0}
    case Read.rwt{p}:
      Got{Src.fail(p), 0}
    case Read.motive{p, _, _, _, _, _}:
      Got{Src.fail(p), 0}
    case Read.last{p, _, _}:
      Got{Src.fail(p), 0}

# what the job reads, under l binders
def Read.go(n: Nat, j: Read, +l: U32) -> Got:
  match n j:
    case 1n+_ Read.done{p, t}:
      Got{p, t}
    case 1n+n Read.term{p}:
      Read.go(n, Term.at(Src.skip(p), l), l)
    case 1n++n Read.dom{p, k, q, +x}:
      Read.go(n, Dom.next(Read.go(n, Read.term{p}, l), k, q, x, l), l)
    case 1n+n Read.body{p, k, q, x, old, a}:
      Body.end(Read.go(n, Read.term{p}, U32.inc(l)), k, q, x, old, a, l)
    case 1n+n Read.lam{p, q, x, old}:
      Lam.end(Read.go(n, Read.term{p}, U32.inc(l)), q, x, old, l)
    case 1n++n Read.let{p, q, +x}:
      Read.go(n, Let.next(Read.go(n, Read.term{p}, l), q, x, l), l)
    case 1n+n Read.in{p, q, x, old, v}:
      In.end(Read.go(n, Read.term{p}, U32.inc(l)), q, x, old, v, l)
    case 1n++n Read.brace{p}:
      Read.go(n, Brace.next(Read.go(n, Read.term{p}, l)), l)
    case 1n++n Read.side{p, a}:
      Read.go(n, Side.next(Read.go(n, Read.term{p}, l), a), l)
    case 1n+n Read.eql{p, a, b}:
      Eql.end(Read.go(n, Read.term{p}, l), a, b)
    case 1n+n Read.ann{p, x}:
      Ann.end(Read.go(n, Read.term{p}, l), x)
    case 1n+n Read.typ{p}:
      Typ.end(Read.go(n, Read.term{p}, l))
    case 1n+n Read.tup{p, top}:
      Read.go(n, Tup.quan(Quan.next(p), top), l)
    case 1n++n Read.first{p, top, q}:
      Read.go(n, First.next(Read.go(n, Read.term{p}, l), top, q), l)
    case 1n+n Read.pair{p, q, a}:
      Pair.end(Read.go(n, Read.tup{p, False{}}, l), q, a)
    case 1n+n Read.min{p, a}:
      Min.end(Read.go(n, Read.term{p}, l), a)
    case 1n+n Read.args{p, f}:
      Read.go(n, Args.if(Is.next(p, 41), f), l)
    case 1n++n Read.arg{p, f, q}:
      Read.go(n, Arg.next(Read.go(n, Read.term{p}, l), f, q), l)
    case 1n+n Read.prj{p}:
      Prj.end(Read.go(n, Read.term{p}, l))
    case 1n++n Read.mat{p, k}:
      Read.go(n, Mat.next(Read.go(n, Read.term{p}, l), k), l)
    case 1n+n Read.arm{p, k, h}:
      Arm.end(Read.go(n, Read.term{p}, l), k, h)
    case 1n++n Read.rwt{p}:
      Read.go(n, Rwt.next(Read.go(n, Read.term{p}, l), l), l)
    case 1n++n Read.motive{p, e, x, h, oldx, oldh}:
      Read.go(n, Motive.next(Read.go(n, Read.term{p}, U32.add(l, 2)), e, x, h, oldx, oldh, l), l)
    case 1n+n Read.last{p, e, m}:
      Last.end(Read.go(n, Read.term{p}, l), e, m)
    case 0n j:
      Read.halt(j)

# the term that is next
def Term.next(p: Src) -> Got:
  Read.go(S.STEPS(), Read.term{p}, 0)

# Defs
# ----

type Word3 is Data:
  Word3{d: U32, e: U32, f: U32}

# the bytes of the names that the rules know, and of the word opaque: they have the numbers 1 to 12
def Known.of(n: Nat) -> Word3:
  match n:
    case 1n:
      Word3{0, 0, 20784}
    case 2n:
      Word3{0, 0, 20785}
    case 3n:
      Word3{0, 0, 20786}
    case 4n:
      Word3{0, 0, 10281}
    case 5n:
      Word3{0, 0, 1400202083}
    case 6n:
      Word3{0, 0, 1516597871}
    case 7n:
      Word3{0, 5136756, 778134628}
    case 8n:
      Word3{20065, 1949197423, 1969384549}
    case 9n:
      Word3{0, 5136756, 778268016}
    case 10n:
      Word3{0, 5136756, 779318626}
    case 11n:
      Word3{0, 5136756, 778925420}
    case 12n:
      Word3{0, 28528, 1634825573}
    case _:
      Word3{0, 0, 0}
