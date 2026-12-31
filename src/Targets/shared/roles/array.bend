import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Select/impl.bend as Sl
import ../../../Compiler/Runtime/impl.bend as Rt
import ./codec.bend as Cd

# Arrays in a block
# =================
#
# A flat array goes over as one record: a word with its size and the name of its rows, a word for
# each column, then the columns. A column whose values have the same high half has only their low
# halves. The writer takes the newest version of an array, and the reader puts one at the end of the
# memory of arrays, when it has room there: so neither of them looks for anything.

# the functions of a block that these need: a label for a number, a number for a label, and
# those that go on after a word; a: the first one of this file
type Codes is Data:
  Codes{a: Nat, next: Nat, read: Nat, label: Nat, name: Nat}

def Codes.at(c: Codes, i: Nat) -> Nat:
  match c:
    case Codes{a, _, _, _, _}:
      Nat.add(i, a)

def Codes.next(c: Codes) -> Nat:
  match c:
    case Codes{_, n, _, _, _}:
      n

def Codes.read(c: Codes) -> Nat:
  match c:
    case Codes{_, _, r, _, _}:
      r

def Codes.label(c: Codes) -> Nat:
  match c:
    case Codes{_, _, _, l, _}:
      l

def Codes.name(c: Codes) -> Nat:
  match c:
    case Codes{_, _, _, _, n}:
      n

def Code.write(c: Codes) -> Nat:
  Codes.at(c, 0n)

def Code.record(c: Codes) -> Nat:
  Codes.at(c, 1n)

def Code.heads(c: Codes) -> Nat:
  Codes.at(c, 2n)

def Code.same(c: Codes) -> Nat:
  Codes.at(c, 3n)

def Code.columns(c: Codes) -> Nat:
  Codes.at(c, 4n)

def Code.wide(c: Codes) -> Nat:
  Codes.at(c, 5n)

def Code.thin(c: Codes) -> Nat:
  Codes.at(c, 6n)

def Code.low(c: Codes) -> Nat:
  Codes.at(c, 7n)

def Code.high(c: Codes) -> Nat:
  Codes.at(c, 8n)

def Code.read(c: Codes) -> Nat:
  Codes.at(c, 9n)

def Code.rows(c: Codes) -> Nat:
  Codes.at(c, 10n)

def Code.fill(c: Codes) -> Nat:
  Codes.at(c, 11n)

def Code.put.wide(c: Codes) -> Nat:
  Codes.at(c, 12n)

def Code.put.thin(c: Codes) -> Nat:
  Codes.at(c, 13n)

def Code.scalar(c: Codes) -> Nat:
  Codes.at(c, 14n)

# how many functions there are
def Code.count() -> Nat:
  15n

def Tag.array() -> U32:
  16

# in place of the high half of a column whose values have more than one
def Mixed() -> Nt.Exp:
  Cd.Exp.u32(4294967295)

def No() -> Nt.Ins:
  Rt.Ret(Nt.Wd.none{})

# c, or none when the local i is none
def Some.or(i: Nat, c: Nt.Ins) -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.L(i), No(), c)

def Low(p: Nt.Prim, e: Nt.Exp) -> Nt.Exp:
  Rt.Op.u32(p, e, Sl.Exp.any())

# the high half of a Word of n bits
def High.word(n: Nat) -> U32:
  U32.add(9, U32.mul(256, U32.from_nat(n)))

# Scalars
# -------

# the halves of the Word e, of fewer than n bits; none for all else
def Words.low(n: Nat, +e: Nt.Exp) -> Nt.Ins:
  match n:
    case 0n:
      No()
    case 1n+(+p):
      Rt.If1(Nt.Test.num{Nt.Num.word{p}}, e, Nt.Ins.ret{Low(Nt.Prim.word_u32{p}, e)}, Words.low(p, e))

def Words.high(n: Nat, +e: Nt.Exp) -> Nt.Ins:
  match n:
    case 0n:
      Nt.Ins.ret{Cd.Exp.u32(0)}
    case 1n+(+p):
      Rt.If1(Nt.Test.num{Nt.Num.word{p}}, e, Nt.Ins.ret{Cd.Exp.u32(High.word(p))}, Words.high(p, e))

# v: the low half of the word of the scalar v; or none
def Fun.low(+c: Codes) -> Nt.Fun:
  +v = Rt.L(0n)
  +label = Codes.label(c)
  +zero = {Nt.Ins.ret{Cd.Exp.u32(0)} : Nt.Ins}
  Rt.Def(Code.low(c), 1n, Rt.If1(Nt.Test.num{Nt.Num.u32{}}, v, Nt.Ins.ret{v}, Rt.If1(Nt.Test.num{Nt.Num.nat{}}, v, Nt.Ins.ret{Low(Nt.Prim.u32_from_nat{}, v)},
    Rt.If1(Nt.Test.num{Nt.Num.word{32n}}, v, Nt.Ins.ret{Low(Nt.Prim.word_u32{32n}, v)}, Nt.Ins.if{Nt.Test.bits{}, Rt.W(Nt.Wd.ctor{Nt.Name.bool(True{})}), v, Words.low(32n, v),
      Rt.If1(Nt.Test.is_lab{}, v, Rt.Go(label, [v]), Rt.If1(Nt.Test.nil{}, v, zero, Rt.If1(Nt.Test.rfl{}, v, zero,
        Rt.If1(Nt.Test.is_ctor{}, v, Rt.If1(Nt.Test.data{}, v, Rt.Go(label, [Rt.Op1(Nt.Op.label{}, v)]), No()), No()))))}))))

# v: the high half of the word of the scalar v; 0 when it is a label or Fun.low gives none
def Fun.high(+c: Codes) -> Nt.Fun:
  +v = Rt.L(0n)
  Rt.Def(Code.high(c), 1n, Rt.If1(Nt.Test.num{Nt.Num.u32{}}, v, Nt.Ins.ret{Cd.Exp.u32(8)}, Rt.If1(Nt.Test.num{Nt.Num.nat{}}, v, Nt.Ins.ret{Cd.Exp.u32(7)},
    Nt.Ins.if{Nt.Test.bits{}, Rt.W(Nt.Wd.ctor{Nt.Name.bool(True{})}), v, Words.high(32n, v), Rt.If1(Nt.Test.num{Nt.Num.word{32n}}, v, Nt.Ins.ret{Cd.Exp.u32(High.word(32n))},
      Rt.If1(Nt.Test.nil{}, v, Nt.Ins.ret{Cd.Exp.u32(12)}, Rt.If1(Nt.Test.rfl{}, v, Nt.Ins.ret{Cd.Exp.u32(1)}, Rt.If1(Nt.Test.is_ctor{}, v, Nt.Ins.ret{Cd.Exp.u32(6)}, Nt.Ins.ret{Cd.Exp.u32(0)}))))})))

# h when the U32 in the local 1 is x, else m
def If.high(x: U32, h: Nt.Ins, m: Nt.Ins) -> Nt.Ins:
  Rt.If.rel(Nt.Rel.eq{}, Rt.L(1n), Cd.Exp.u32(x), h, m)

def Bits.when(n: Nat) -> Nt.Ins:
  match n:
    case 0n:
      No()
    case 1n+(+p):
      If.high(High.word(p), Nt.Ins.ret{Low(Nt.Prim.u32_fit{p}, Rt.L(0n))}, Bits.when(p))

# lo, hi: the scalar of these halves; or none
def Fun.scalar(+c: Codes) -> Nt.Fun:
  +lo = Rt.L(0n)
  Rt.Def(Code.scalar(c), 2n, If.high(8, Nt.Ins.ret{lo}, If.high(7, Nt.Ins.ret{Low(Nt.Prim.u32_to_nat{}, lo)}, If.high(0, Nt.Ins.call{Codes.name(c), [lo], Nt.Ins.ret{Rt.L(2n)}},
    If.high(6, Nt.Ins.call{Codes.name(c), [lo], Some.or(2n, Nt.Ins.ret{Nt.Exp.op{Nt.Op.build{}, Rt.L(2n), Rt.N(0n)}})}, If.high(12, Rt.Ret(Nt.Wd.nil{}), If.high(1, Rt.Ret(Nt.Wd.rfl{}), Bits.when(33n))))))))

# The writer
# ----------

# k, when the U32 n is 2^k and k <= m; else 0
def Exp.log(m: Nat, +n: Nt.Exp) -> Nt.Exp:
  match m:
    case 0n:
      Cd.Exp.u32(0)
    case 1n+(+p):
      Nt.Exp.if{Nt.Test.rel{Nt.Rel.eq{}}, n, Cd.Exp.u32(U32.shln(1, 1n+p)), Cd.Exp.u32(U32.from_nat(1n+p)), Exp.log(p, n)}

# the end of a column of n elements from the address a on, whose next value is r words on
def Column.end(a: Nt.Exp, r: Nt.Exp, n: Nt.Exp) -> Nt.Exp:
  Rt.Plus(a, Rt.Mul(r, n))

# p, x, s, z, m, w: put the record of the array w at x, and go on with the stack that ends at s. Older versions than the newest one do not go over
def Fun.write(+c: Codes) -> Nt.Fun:
  +w = Rt.L(5n)
  +t = Rt.L(7n)
  +r = Rt.L(9n)
  +n = Rt.L(10n)
  +log = Exp.log(23n, Sl.Exp.count(w))
  +row = {Cd.Exp.or(Cd.Exp.u32(Tag.array()), Cd.Exp.mul(Cd.Exp.u32(256), Cd.Exp.or(log, Cd.Exp.mul(Cd.Exp.u32(32), Rt.Op1(Nt.Op.u32_of_num{}, r))))) : Nt.Exp}
  +one = {Cd.Exp.or(Cd.Exp.u32(Tag.array()), Cd.Exp.mul(Cd.Exp.u32(256), log)) : Nt.Exp}
  Rt.Def(Code.write(c), 6n, Nt.Ins.let{Rt.Op1(Nt.Op.adr{}, w), Rt.Get(Rt.L(6n), Rt.Get(Rt.Shape.block(t), Rt.Eq(Rt.Adr(0n, Rt.L(8n)), Rt.L(6n),
    Nt.Ins.let{Rt.Shape.width(t), Nt.Ins.let{Rt.Block.count(w), Nt.Ins.let{Rt.Block.at(Rt.Shape.block(t), r, Rt.Op1(Nt.Op.from{}, w)),
      Rt.If1(Nt.Test.data{}, t, Nt.Ins.call{Codes.label(c), [Rt.Op1(Nt.Op.label{}, t)], Some.or(12n, Rt.Go(Code.record(c), [Rt.L(0n), Rt.L(1n), Rt.L(2n), Rt.L(3n), Rt.L(4n), Rt.L(11n), r, n, row, Rt.L(12n)]))}, Rt.Go(Code.record(c), [Rt.L(0n), Rt.L(1n), Rt.L(2n), Rt.L(3n), Rt.L(4n), Rt.L(11n), r, n, one, Cd.Exp.u32(0)]))}}}, No())))})

# p, x, s, z, m, a, r, n, hi, lo: put the record of n elements of r fields from the address a on, whose
# first word is lo and hi, and go on
def Fun.record(+c: Codes) -> Nt.Fun:
  +p = Rt.L(0n)
  +x = Rt.L(1n)
  +r = Rt.L(6n)
  +n = Rt.L(7n)
  +end = Rt.L(10n)
  +first = Cd.Exp.skip(x, 8n)
  Rt.Def(Code.record(c), 10n, Nt.Ins.let{Rt.Add(first, Rt.Mul(Rt.N(8n), Rt.L(4n))), Cd.Word.put(p, x, Rt.L(9n), Rt.L(8n),
    Nt.Ins.call{Code.heads(c), [p, first, Rt.L(5n), r, n, r, end], Some.or(11n, Nt.Ins.call{Code.columns(c), [p, Rt.L(11n), Rt.L(5n), r, n, r, end, first],
      Some.or(12n, Rt.Go(Codes.next(c), [p, Rt.L(12n), Rt.L(2n), Rt.L(3n), Rt.Op1(Nt.Op.half{}, Rt.Op1(Nt.Op.half{}, Rt.Op1(Nt.Op.half{}, Rt.Sub(end, Rt.L(12n)))))]))})})})

# p, x, a, r, n, i, e: put a word at x for each of i columns, the first one at the address a; the place after
# them, or none when it is past e
def Fun.heads(+c: Codes) -> Nt.Fun:
  +x = Rt.L(1n)
  +a = Rt.L(2n)
  +r = Rt.L(3n)
  +n = Rt.L(4n)
  +i = Rt.L(5n)
  +e = Rt.L(6n)
  +next = Cd.Exp.skip(x, 8n)
  Rt.Def(Code.heads(c), 7n, Rt.Eq(i, Rt.N(0n), Nt.Ins.ret{x}, Rt.Lt(e, next, No(), Rt.Get(a, Nt.Ins.call{Code.high(c), [Rt.L(7n)],
    Nt.Ins.call{Code.same(c), [Rt.Plus(a, r), r, Column.end(a, r, n), Rt.L(8n)], Cd.Word.put(Rt.L(0n), x, Rt.L(9n), Cd.Exp.u32(0),
      Rt.Go(Code.heads(c), [Rt.L(0n), next, Rt.Plus(a, Rt.N(1n)), r, n, Rt.Sub(i, Rt.N(1n)), e]))}}))))

# a, r, e, h: h when all values from a to e have the high half h, else Mixed
def Fun.same(+c: Codes) -> Nt.Fun:
  +a = Rt.L(0n)
  +h = Rt.L(3n)
  Rt.Def(Code.same(c), 4n, Rt.Eq(a, Rt.L(2n), Nt.Ins.ret{h}, Rt.Get(a, Nt.Ins.call{Code.high(c), [Rt.L(4n)],
    Rt.If.rel(Nt.Rel.eq{}, Rt.L(5n), h, Rt.Go(Code.same(c), [Rt.Plus(a, Rt.L(1n)), Rt.L(1n), Rt.L(2n), h]), Nt.Ins.ret{Mixed()})})))

# p, x, a, r, n, i, e, y: put the values of i columns, whose words are at y; the place after them, or none
def Fun.columns(+c: Codes) -> Nt.Fun:
  +p = Rt.L(0n)
  +x = Rt.L(1n)
  +a = Rt.L(2n)
  +r = Rt.L(3n)
  +n = Rt.L(4n)
  +i = Rt.L(5n)
  +e = Rt.L(6n)
  +y = Rt.L(7n)
  +args = {[p, x, a, r, Column.end(a, r, n), e] : List<&2, Nt.Exp>}
  +next = Some.or(9n, Rt.Go(Code.columns(c), [p, Rt.L(9n), Rt.Plus(a, Rt.N(1n)), r, n, Rt.Sub(i, Rt.N(1n)), e, Cd.Exp.skip(y, 8n)]))
  Rt.Def(Code.columns(c), 8n, Rt.Eq(i, Rt.N(0n), Nt.Ins.ret{x}, Nt.Ins.let{Cd.Half.get(p, y),
    Rt.If.rel(Nt.Rel.eq{}, Rt.L(8n), Mixed(), Nt.Ins.call{Code.wide(c), args, next}, Nt.Ins.call{Code.thin(c), args, next})}))

# p, x, a, r, b, e: put a word for each value from the address a to b; the place after them, or none
def Fun.wide(+c: Codes) -> Nt.Fun:
  +p = Rt.L(0n)
  +x = Rt.L(1n)
  +a = Rt.L(2n)
  +r = Rt.L(3n)
  +next = Cd.Exp.skip(x, 8n)
  Rt.Def(Code.wide(c), 6n, Rt.Eq(a, Rt.L(4n), Nt.Ins.ret{x}, Rt.Lt(Rt.L(5n), next, No(), Rt.Get(a, Nt.Ins.call{Code.low(c), [Rt.L(6n)], Some.or(7n, Nt.Ins.call{Code.high(c), [Rt.L(6n)],
    Cd.Word.put(p, x, Rt.L(7n), Rt.L(8n), Rt.Go(Code.wide(c), [p, next, Rt.Plus(a, r), r, Rt.L(4n), Rt.L(5n)]))})}))))

# the same with a word for two values: only their low halves
def Fun.thin(+c: Codes) -> Nt.Fun:
  +p = Rt.L(0n)
  +x = Rt.L(1n)
  +a = Rt.L(2n)
  +r = Rt.L(3n)
  +b = Rt.L(4n)
  +next = Cd.Exp.skip(x, 8n)
  +two = Rt.Plus(a, r)
  Rt.Def(Code.thin(c), 6n, Rt.Eq(a, b, Nt.Ins.ret{x}, Rt.Lt(Rt.L(5n), next, No(), Rt.Get(a, Nt.Ins.call{Code.low(c), [Rt.L(6n)], Some.or(7n,
    Rt.Eq(two, b, Cd.Word.put(p, x, Rt.L(7n), Cd.Exp.u32(0), Nt.Ins.ret{next}), Rt.Get(two, Nt.Ins.call{Code.low(c), [Rt.L(8n)], Some.or(9n,
      Cd.Word.put(p, x, Rt.L(7n), Rt.L(9n), Rt.Go(Code.thin(c), [p, next, Rt.Plus(two, r), r, b, Rt.L(5n)])))})))}))))

# The reader
# ----------

# p, x, e, s, lo, i: go on after the record at the place x, whose word has the low half lo and the count
# i, as Read.push of block.bend does; or none
def Fun.read(+c: Codes) -> Nt.Fun:
  +i = Rt.L(5n)
  +k = Rt.L(6n)
  +r = Rt.L(7n)
  +w = Rt.L(8n)
  +n = Rt.L(9n)
  Rt.Def(Code.read(c), 6n, Nt.Ins.let{Cd.Exp.and(i, Cd.Exp.u32(31)), Nt.Ins.let{Rt.Op1(Nt.Op.num{}, Cd.Exp.right(i, 5n)), Rt.If.rel(Nt.Rel.lt{}, Cd.Exp.u32(23), k, No(), Rt.Lt(Rt.N(Sl.Row.most()), r, No(),
    Nt.Ins.let{Nt.Exp.if{Nt.Test.eq{}, r, Rt.N(0n), Rt.N(1n), r}, Nt.Ins.let{Rt.Op1(Nt.Op.num{}, Rt.Op.u32(Nt.Prim.u32_shln{}, Cd.Exp.u32(1), Low(Nt.Prim.u32_to_nat{}, k))),
      Rt.Eq(r, Rt.N(0n), Rt.Go(Code.rows(c), [Rt.L(0n), Rt.L(1n), Rt.L(2n), Rt.L(3n), w, n, Rt.W(Rt.Shape.one())]), Nt.Ins.call{Codes.name(c), [Rt.L(4n)], Some.or(10n, Rt.Go(Code.rows(c), [Rt.L(0n), Rt.L(1n), Rt.L(2n), Rt.L(3n), w, n, Rt.Op1(Nt.Op.data{}, Nt.Exp.op{Nt.Op.build{}, Rt.L(10n), r})]))})}}))}})

# p, x, e, s, w, n, t: the same for n elements of the shape t with w fields. The room for them is at the end
# of the memory of arrays
def Fun.rows(+c: Codes) -> Nt.Fun:
  +p = Rt.L(0n)
  +x = Rt.L(1n)
  +e = Rt.L(2n)
  +s = Rt.L(3n)
  +w = Rt.L(4n)
  +n = Rt.L(5n)
  +t = Rt.L(6n)
  +b = Rt.L(8n)
  +heads = Cd.Exp.skip(x, 8n)
  Rt.Def(Code.rows(c), 7n, Rt.Get(Rt.A(0n), Nt.Ins.let{Rt.Room.or(7n, Rt.Block.first()), Rt.Get(Rt.A(1n), Nt.Ins.let{Rt.Room.or(9n, Nt.Page.words()),
    Rt.Lt(Rt.L(10n), Rt.Add(b, Rt.Block.size(w, n)), No(), Nt.Ins.call{Code.fill(c), [p, e, heads, Rt.Add(heads, Rt.Mul(Rt.N(8n), w)), Rt.Block.at(Rt.Adr(0n, b), w, Rt.N(0n)), w, n, w],
      Some.or(11n, Nt.Ins.call{Rt.Rt.array.seal(), [Rt.Adr(0n, b), n, t], Nt.Ins.store{s, 0n, Rt.L(12n), Rt.Go(Codes.read(c), [p, Rt.L(11n), e, Rt.Plus(s, Rt.N(1n))])}})})})}))

# p, e, y, x, a, w, n, i: put the values of i columns, whose words are at y and whose values are from x on, at the
# address a, each w words after the one before; the place after them, or none
def Fun.fill(+c: Codes) -> Nt.Fun:
  +p = Rt.L(0n)
  +e = Rt.L(1n)
  +y = Rt.L(2n)
  +x = Rt.L(3n)
  +a = Rt.L(4n)
  +w = Rt.L(5n)
  +n = Rt.L(6n)
  +i = Rt.L(7n)
  +hi = Rt.L(8n)
  +end = Column.end(a, w, n)
  +thin = Rt.Add(x, Nt.Exp.if{Nt.Test.eq{}, n, Rt.N(1n), Rt.N(8n), Rt.Mul(Rt.N(4n), n)})
  Rt.Def(Code.fill(c), 8n, Rt.Eq(i, Rt.N(0n), Nt.Ins.ret{x}, Rt.Lt(e, x, No(), Nt.Ins.let{Cd.Half.get(p, y), Rt.If.rel(Nt.Rel.eq{}, hi, Mixed(),
    Rt.Lt(e, Rt.Add(x, Rt.Mul(Rt.N(8n), n)), No(), Nt.Ins.call{Code.put.wide(c), [p, x, a, w, end], Some.or(9n, Rt.Go(Code.fill(c), [p, e, Cd.Exp.skip(y, 8n), Rt.L(9n), Rt.Plus(a, Rt.N(1n)), w, n, Rt.Sub(i, Rt.N(1n))]))}),
    Rt.Lt(e, thin, No(), Nt.Ins.call{Code.put.thin(c), [p, x, a, w, end, hi], Some.or(9n, Rt.Go(Code.fill(c), [p, e, Cd.Exp.skip(y, 8n), thin, Rt.Plus(a, Rt.N(1n)), w, n, Rt.Sub(i, Rt.N(1n))]))}))})))

# p, x, a, w, b: put the scalars of the words from x on from the address a to b; the place after them, or none
def Fun.put.wide(+c: Codes) -> Nt.Fun:
  +p = Rt.L(0n)
  +x = Rt.L(1n)
  +a = Rt.L(2n)
  Rt.Def(Code.put.wide(c), 5n, Rt.Eq(a, Rt.L(4n), Nt.Ins.ret{x}, Nt.Ins.call{Code.scalar(c), [Cd.Half.get(p, x), Cd.Half.get(p, Cd.Exp.skip(x, 4n))], Some.or(5n,
    Rt.Put(a, Rt.L(5n), Rt.Go(Code.put.wide(c), [p, Cd.Exp.skip(x, 8n), Rt.Plus(a, Rt.L(3n)), Rt.L(3n), Rt.L(4n)])))}))

# the same for the low halves from x on, whose high half is h
def Fun.put.thin(+c: Codes) -> Nt.Fun:
  +p = Rt.L(0n)
  +x = Rt.L(1n)
  +a = Rt.L(2n)
  Rt.Def(Code.put.thin(c), 6n, Rt.Eq(a, Rt.L(4n), Nt.Ins.ret{x}, Nt.Ins.call{Code.scalar(c), [Cd.Half.get(p, x), Rt.L(5n)], Some.or(6n,
    Rt.Put(a, Rt.L(6n), Rt.Go(Code.put.thin(c), [p, Cd.Exp.skip(x, 4n), Rt.Plus(a, Rt.L(3n)), Rt.L(3n), Rt.L(4n), Rt.L(5n)])))}))

def Array.funs(+c: Codes) -> List<&2, Nt.Fun>:
  [Fun.write(c), Fun.record(c), Fun.heads(c), Fun.same(c), Fun.columns(c), Fun.wide(c), Fun.thin(c), Fun.low(c), Fun.high(c), Fun.read(c), Fun.rows(c), Fun.fill(c),
    Fun.put.wide(c), Fun.put.thin(c), Fun.scalar(c)]
