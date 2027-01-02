# Module: its bytes are those of a module that Wasm knows
# =======================================================
#
# Mod is the module of the functions fs, in the form that the facts about Wasm speak of
# (Wasm/shared/proofs/module.bend). Module.bytes writes its bytes (bytes).

import Base
import ../../../Shared/shared.bend as Sd
import ../shared/bytes.bend as By
import ../Emit/impl.bend as Em
import ../../Runtime/impl.bend as Rt
import ../Object/impl.bend as Ob
import ../shared/leb.bend as Lb
import ../../../Shared/proofs/kit.bend as K
import ../shared/proofs/leb.bend as L
import ../shared/proofs/code.bend as C
import ../shared/proofs/parts.bend as P
import ../shared/proofs/func.bend as F
import ../shared/proofs/items.bend as It
import ../shared/proofs/sections.bend as Sc
import ../shared/proofs/module.bend as M
import ./impl.bend as Md
import ../../../Shared/proofs/split.bend as Sz
import ../../Spirv/Link/proofs/terms.bend as Te
import ../Link/proofs/terms.bend as Te2

def Bs() -> Data:
  List<&2, Word(8n)>

# The module
# ----------

# the types of the functions of i words, i + 1, and so on
def Types.words(n: Nat, +i: Nat) -> List<&2, It.Ty>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{It.Ty{i, True{}}, Types.words(p, 1n+i)}

# the types of alloc and run, then those of fewer than n words
def Types(n: Nat) -> List<&2, It.Ty>:
  Con{It.Ty{1n, False{}}, Con{It.Ty{2n, False{}}, Types.words(n, 0n)}}

def of.Types(+w: Nat) -> List<&2, Word(8n)>:
  Sc.List.of(List.length(&2, It.Ty, Types(w)), It.Tys.bytes(Types(w), Nil{}))


# a register that starts at the address a
def Reg(a: U32) -> List<&2, C.As>:
  [C.As.i64{0, U32.shln(a, 3n)}]

# registers that start at the addresses as, then next
def Regs(as: List<&2, U32>) -> List<&2, List<&2, C.As>>:
  match as:
    case Nil{}:
      [[C.As.i64{Em.Hi(Em.Kind.nil(), 0), 0}]]
    case Con{a, rest}:
      Con{Reg(a), Regs(rest)}

def Regs.start() -> List<&2, List<&2, C.As>>:
  Regs(Md.Regs.start(Rt.Layout.main()))


def of.Regs() -> List<&2, Word(8n)>:
  Sc.List.of(List.length(&2, List<&2, C.As>, Regs(Md.Regs.start(Rt.Layout.main()))), It.Gls.bytes(Regs(Md.Regs.start(Rt.Layout.main())), Nil{}))


def Name.run() -> Bs():
  [Sd.Byte.from_u32(114), Sd.Byte.from_u32(117), Sd.Byte.from_u32(110)]

def Name.save() -> Bs():
  [Sd.Byte.from_u32(115), Sd.Byte.from_u32(97), Sd.Byte.from_u32(118), Sd.Byte.from_u32(101)]

def Name.load() -> Bs():
  [Sd.Byte.from_u32(108), Sd.Byte.from_u32(111), Sd.Byte.from_u32(97), Sd.Byte.from_u32(100)]

def Name.flat() -> Bs():
  By.Puts([102, 108, 97, 116], Nil{})

# the part of the section of names that names functions. ns: how many functions have a
# name, then the names
def Names(+ns: Bs()) -> Bs():
  Sd.Byte.put(1, F.Sized(ns, Nil{}))

def put.Sized(+fs: List<&2, F.Fn>, ns: Bs()) -> List<&2, Word(8n)>:
  Sd.Byte.put(10, F.Sized(Sc.List.of(List.length(&2, F.Fn, fs), F.Fns.bytes(fs, Nil{})), Sc.Secs.bytes(M.names.secs(Some{Names(ns)}), Nil{})))


# a, r: the numbers of alloc and run, before those of save and load
def Exports(a: Nat, +r: Nat) -> List<&2, It.Xp>:
  [It.Xp{[Sd.Byte.from_u32(109), Sd.Byte.from_u32(101), Sd.Byte.from_u32(109), Sd.Byte.from_u32(111), Sd.Byte.from_u32(114), Sd.Byte.from_u32(121)], True{}, 0}, It.Xp{[Sd.Byte.from_u32(97), Sd.Byte.from_u32(108), Sd.Byte.from_u32(108), Sd.Byte.from_u32(111), Sd.Byte.from_u32(99)], False{}, U32.from_nat(a)}, It.Xp{Name.run(), False{}, U32.from_nat(r)}, It.Xp{Name.save(), False{}, U32.from_nat(1n+r)}, It.Xp{Name.load(), False{}, U32.from_nat(2n+r)}, It.Xp{Name.flat(), True{}, 1}]

def of.Exports(+a: Nat, +r: Nat) -> List<&2, Word(8n)>:
  Sc.List.of(List.length(&2, It.Xp, Exports(a, r)), It.Xps.bytes(Exports(a, r), Nil{}))

def put.Regs(a: Nat, r: Nat, +fs: List<&2, F.Fn>, ns: Bs()) -> List<&2, Word(8n)>:
  Sd.Byte.put(6, F.Sized(of.Regs(), Sd.Byte.put(7, F.Sized(of.Exports(a, r), Sd.Byte.put(9, F.Sized(M.bytes.Upto(fs), put.Sized(fs, ns)))))))


# the module of the functions fs, each of fewer than k words
def Mod(k: Nat, fs: List<&2, F.Fn>, a: Nat, +r: Nat, ns: Bs()) -> M.Mod:
  M.Mod{Types(k), fs, Te.from_nat.of3(), Regs.start(), Exports(a, r), Some{Names(ns)}}

def uleb.len.go(k: Nat, +x: U32, +r: Bs()) ->
  {Nat.add(List.length(&2, U32, Lb.Leb.unsigned.go(~U32, ~Ob.Byte.put, k, x, Nil{})), Sd.Name.len(r)) == Sd.Name.len(Lb.Leb.unsigned.go(~Word(8n), ~By.Put, k, x, r)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      %Sz.bool(U32.is_lt(x, 128), last => {Lb.Leb.if(~U32, ~Ob.Byte.put, last, U32.and(x, 127), Nil{}, s2 => Lb.Leb.unsigned.go(~U32, ~Ob.Byte.put, p, U32.shrn(x, 7n), s2)) == Lb.Leb.unsigned.at(~U32, ~Ob.Byte.put, 1n+p, last, x, Nil{}) : List<&2, U32>}, {==}, {==}) : {Nat.add(List.length(&2, U32, _), Sd.Name.len(r)) == Sd.Name.len(Lb.Leb.unsigned.go(~Word(8n), ~By.Put, 1n+p, x, r)) : Nat}
      %L.unsigned.if(p, U32.is_lt(x, 128), x, r) : {Nat.add(List.length(&2, U32, Lb.Leb.if(~U32, ~Ob.Byte.put, U32.is_lt(x, 128), U32.and(x, 127), Nil{}, s => Lb.Leb.unsigned.go(~U32, ~Ob.Byte.put, p, U32.shrn(x, 7n), s))), Sd.Name.len(r)) == Sd.Name.len(_) : Nat}
      Sz.bool(U32.is_lt(x, 128), z => {Nat.add(List.length(&2, U32, Lb.Leb.if(~U32, ~Ob.Byte.put, z, U32.and(x, 127), Nil{}, s => Lb.Leb.unsigned.go(~U32, ~Ob.Byte.put, p, U32.shrn(x, 7n), s))), Sd.Name.len(r)) == Sd.Name.len(Lb.Leb.if(~Word(8n), ~By.Put, z, U32.and(x, 127), r, s => Lb.Leb.unsigned.go(~Word(8n), ~By.Put, p, U32.shrn(x, 7n), s))) : Nat}, {==}, (%uleb.len.go(p, U32.shrn(x, 7n), r) : {1n+Nat.add(List.length(&2, U32, Lb.Leb.unsigned.go(~U32, ~Ob.Byte.put, p, U32.shrn(x, 7n), Nil{})), Sd.Name.len(r)) == 1n+_ : Nat}; {==}))

def uleb.len(+m: Nat, +r: Bs()) -> {Nat.add(Ob.Uleb.size(m), Sd.Name.len(r)) == Sd.Name.len(L.Uleb(U32.from_nat(m), r)) : Nat}:
  uleb.len.go(5n, U32.from_nat(m), r)

# Sections
# --------

def times(n: Nat, +r: Bs()) -> {Md.Puts.times(n, 126, r) == It.Times(n, 126, r) : Bs()}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %times(p, r) : {Sd.Byte.put(126, Md.Puts.times(p, 126, r)) == Sd.Byte.put(126, _) : Bs()}
      {==}

def words(n: Nat, +i: Nat) -> {Md.Types.words(n, i, Nil{}) == It.Tys.bytes(Types.words(n, i), Nil{}) : Bs()}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      +t1 = Sd.Byte.put(1, Sd.Byte.put(126, Md.Types.words(p, 1n+i, Nil{})))
      +s = It.Tys.bytes(Types.words(p, 1n+i), Nil{})
      %words(p, 1n+i) : {Md.Types.words(1n+p, i, Nil{}) == Sd.Byte.put(96, L.Uleb(U32.from_nat(i), It.Times(i, 126, Sd.Byte.put(1, Sd.Byte.put(126, _))))) : Bs()}
      %times(i, t1) : {Sd.Byte.put(96, L.Uleb(U32.from_nat(i), Md.Puts.times(i, 126, t1))) == Sd.Byte.put(96, L.Uleb(U32.from_nat(i), _)) : Bs()}
      {==}

def words.len(n: Nat, +i: Nat) -> {List.length(&2, It.Ty, Types.words(n, i)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %words.len(p, 1n+i) : {1n+List.length(&2, It.Ty, Types.words(p, 1n+i)) == 1n+_ : Nat}
      {==}

def types(+k: Nat) -> {Md.Types.content(1n+k) == of.Types(k) : Bs()}:
  -t2 = Md.Types.words(Nat.sub(k, 0n), 0n, Nil{})
  -t1 = It.Tys.bytes(Types.words(k, 0n), Nil{})
  %Equal.sym(Nat, List.length(&2, It.Ty, Types.words(k, 0n)), k, words.len(k, 0n)) : {Md.Types.content(1n+k) == Sc.List.of(2n+_, It.Tys.bytes(Types(k), Nil{})) : Bs()}
  Equal.cong(Bs(), Bs(), x => L.Uleb(U32.from_nat(2n+k), By.Puts([96, 1, 127, 1, 127, 96, 2, 127, 127, 1, 127], x)), t2, t1,
    (%Equal.sym(Nat, Nat.sub(k, 0n), k, K.sub.zero(k)) : {Md.Types.words(_, 0n, Nil{}) == t1 : Bs()}; words(k, 0n) : {t2 == t1 : Bs()}))

def regs(as: List<&2, U32>) -> {Md.Globals(as, By.Puts([126, 1, 66], By.Sleb(Em.Hi(Em.Kind.nil(), 0), 0, By.Put(11, Nil{})))) == It.Gls.bytes(Regs(as), Nil{}) : Bs()}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      Equal.cong(Bs(), Bs(), x => By.Puts([126, 1, 66], By.Sleb(0, U32.shln(a, 3n), By.Put(11, x))), Md.Globals(rest, By.Puts([126, 1, 66], By.Sleb(Em.Hi(Em.Kind.nil(), 0), 0, By.Put(11, Nil{})))), It.Gls.bytes(Regs(rest), Nil{}), regs(rest))

def regs.len(as: List<&2, U32>) -> {List.length(&2, List<&2, C.As>, Regs(as)) == 1n+List.length(&2, U32, as) : Nat}:
  match as:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      %regs.len(rest) : {1n+List.length(&2, List<&2, C.As>, Regs(rest)) == 1n+_ : Nat}
      {==}

def globals(+as: List<&2, U32>) -> {Md.Globals.content(as) == Sc.List.of(List.length(&2, List<&2, C.As>, Regs(as)), It.Gls.bytes(Regs(as), Nil{})) : Bs()}:
  %Equal.sym(Nat, List.length(&2, List<&2, C.As>, Regs(as)), 1n+List.length(&2, U32, as), regs.len(as)) : {Md.Globals.content(as) == Sc.List.of(_, It.Gls.bytes(Regs(as), Nil{})) : Bs()}
  Equal.cong(Bs(), Bs(), x => L.Uleb(U32.from_nat(1n+List.length(&2, U32, as)), x), Md.Globals(as, By.Puts([126, 1, 66], By.Sleb(Em.Hi(Em.Kind.nil(), 0), 0, By.Put(11, Nil{})))), It.Gls.bytes(Regs(as), Nil{}), regs(as))

def upto.snoc(n: Nat, +i: Nat, +r: Bs()) -> {It.Nums.bytes(M.Upto(1n+n, i), r) == It.Nums.bytes(M.Upto(n, i), L.Uleb(U32.from_nat(Nat.add(n, i)), r)) : Bs()}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %K.add.succ(p, i) : {It.Nums.bytes(M.Upto(2n+p, i), r) == It.Nums.bytes(M.Upto(1n+p, i), L.Uleb(U32.from_nat(_), r)) : Bs()}
      %upto.snoc(p, 1n+i, r) : {L.Uleb(U32.from_nat(i), It.Nums.bytes(M.Upto(1n+p, 1n+i), r)) == L.Uleb(U32.from_nat(i), _) : Bs()}
      {==}

def counts(n: Nat, +r: Bs()) -> {Md.Counts(n, r) == It.Nums.bytes(M.Upto(n, 0n), r) : Bs()}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Bs(), It.Nums.bytes(M.Upto(1n+p, 0n), r), It.Nums.bytes(M.Upto(p, 0n), L.Uleb(U32.from_nat(Nat.add(p, 0n)), r)), upto.snoc(p, 0n, r)) : {Md.Counts(1n+p, r) == _ : Bs()}
      %Equal.sym(Nat, Nat.add(p, 0n), p, K.add.zero(p)) : {Md.Counts(1n+p, r) == It.Nums.bytes(M.Upto(p, 0n), L.Uleb(U32.from_nat(_), r)) : Bs()}
      counts(p, L.Uleb(U32.from_nat(p), r))

# the functions fs, then r
def fns.app(fs: List<&2, F.Fn>, +r: Bs()) -> {F.Fns.bytes(fs, r) == P.app(F.Fns.bytes(fs, Nil{}), r) : Bs()}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      +b = F.Fn.body(f, Nil{})
      +n = U32.from_nat(Sd.Name.len(b))
      -t1 = L.Uleb(n, F.Fn.body(f, F.Fns.bytes(rest, r)))
      +s = F.Fns.bytes(rest, Nil{})
      +t3 = F.Fn.body(f, s)
      -t2 = P.app(b, P.app(s, r))
      %P.uleb(n, t3, r) : {t1 == _ : Bs()}
      %Equal.trans(Bs(), F.Fn.body(f, P.app(s, r)), t2, P.app(t3, r), F.body.app(f, P.app(s, r)),
              (%Equal.sym(Bs(), t3, P.app(b, s), F.body.app(f, s)) : {t2 == P.app(_, r) : Bs()};
                Equal.sym(Bs(), P.app(P.app(b, s), r), t2, K.app.assoc(Word(8n), b, s, r)) : {t2 == P.app(t3, r) : Bs()})) : {t1 == L.Uleb(n, _) : Bs()}
      %fns.app(rest, r) : {t1 == L.Uleb(n, F.Fn.body(f, _)) : Bs()}
      {==}

# the section of the types of the functions, before r
def funcs(+n: Nat, +ts: Bs(), +r: Bs()) -> {By.Put(3, By.Uleb.nat(Nat.add(Ob.Uleb.size(n), Sd.Name.len(ts)), By.Uleb.nat(n, P.app(ts, r)))) == Sd.Byte.put(3, F.Sized(Sc.List.of(n, ts), r)) : Bs()}:
  +c = Sc.List.of(n, ts)
  %Equal.sym(Nat, Nat.add(Ob.Uleb.size(n), Sd.Name.len(ts)), Sd.Name.len(c), uleb.len(n, ts)) : {By.Put(3, By.Uleb.nat(_, By.Uleb.nat(n, P.app(ts, r)))) == Sd.Byte.put(3, F.Sized(c, r)) : Bs()}
  Equal.cong(Bs(), Bs(), x => Sd.Byte.put(3, L.Uleb(U32.from_nat(Sd.Name.len(c)), x)), L.Uleb(U32.from_nat(n), P.app(ts, r)), P.app(c, r), P.uleb(U32.from_nat(n), ts, r))

def names(+ns: Bs()) -> {Md.Names.section(ns) == Sc.Secs.bytes(M.names.secs(Some{Names(ns)}), Nil{}) : Bs()}:
  -t2 = U32.from_nat(Sd.Name.len(ns))
  -t4 = By.Puts([4, 110, 97, 109, 101, 1], L.Uleb(t2, ns))
  -t1 = Nat.add(Ob.Uleb.size(Sd.Name.len(ns)), Sd.Name.len(ns))
  +c = F.Sized(M.Name.names(), Names(ns))
  -t3 = U32.from_nat(Sd.Name.len(c))
  %Equal.sym(Nat, Nat.add(6n, t1), Sd.Name.len(c), (+c = F.Sized(ns, Nil{}); Equal.cong(Nat, Nat, x => Nat.add(6n, x), t1, Sd.Name.len(c), (%Equal.sym(Bs(), P.app(ns, Nil{}), ns, K.app.nil(Word(8n), ns)) : {t1 == Sd.Name.len(L.Uleb(t2, _)) : Nat}; uleb.len(Sd.Name.len(ns), ns) : {t1 == Sd.Name.len(c) : Nat})))) :
    {Sd.Byte.put(0, L.Uleb(U32.from_nat(_), t4)) == Sc.Secs.bytes(M.names.secs(Some{Names(ns)}), Nil{}) : Bs()}
  %Equal.sym(Bs(), P.app(c, Nil{}), c, K.app.nil(Word(8n), c)) : {Sd.Byte.put(0, L.Uleb(t3, t4)) == Sd.Byte.put(0, L.Uleb(t3, _)) : Bs()}
  %K.app.nil(Word(8n), ns) : {Sd.Byte.put(0, L.Uleb(t3, By.Puts([4, 110, 97, 109, 101, 1], L.Uleb(t2, _)))) == Sd.Byte.put(0, L.Uleb(t3, c)) : Bs()}
  {==}

# Modules
# -------

# the sections between the types of the functions and the code
def Tables(+n: Nat, a: Nat, +r: Nat, s: Bs()) -> Bs():
  +xs = Exports(a, r)
  +rg = Regs.start()
  Sd.Byte.put(4, F.Sized(Sc.Table.bytes(U32.from_nat(n)), Sd.Byte.put(5, F.Sized(Sc.bytes.of3(), Sd.Byte.put(6, F.Sized(Sc.List.of(C.length.of2(rg), It.Gls.bytes(rg, Nil{})),
    Sd.Byte.put(7, F.Sized(Sc.List.of(List.length(&2, It.Xp, xs), It.Xps.bytes(xs, Nil{})), Sd.Byte.put(9, F.Sized(Sc.Elem.bytes(M.Upto(n, 0n)), s))))))))))

def sec.eq(+k: U32, +c: Bs(), +d: Bs(), +x: Bs(), +y: Bs(), ec: {c == d : Bs()}, ex: {x == y : Bs()}) -> {Md.Section(k, c, x) == Sd.Byte.put(k, F.Sized(d, y)) : Bs()}:
  %ec : {Md.Section(k, c, x) == Sd.Byte.put(k, F.Sized(_, y)) : Bs()}
  %ex : {Md.Section(k, c, x) == Sd.Byte.put(k, F.Sized(c, _)) : Bs()}
  {==}

def app.is(+x: Bs(), +y: Bs()) -> {P.app(x, y) == List.append(&2, Word(8n), x, y) : Bs()}:
  {==}

def tables.is(+n: Nat, +a: Nat, +r: Nat, +s: Bs()) -> {Sd.Byte.put(4, F.Sized(Sc.Table.bytes(U32.from_nat(n)), Sd.Byte.put(5, F.Sized(Sc.bytes.of3(), Sd.Byte.put(6, F.Sized(of.Regs(), Sd.Byte.put(7, F.Sized(of.Exports(a, r), Sd.Byte.put(9, F.Sized(Sc.Elem.bytes(M.Upto(n, 0n)), s)))))))))) == Tables(n, a, r, s) : List<&2, Word(8n)>}:
  K.heads.eq(Word(8n), Sd.Byte.put(4, F.Sized(Sc.Table.bytes(U32.from_nat(n)), Sd.Byte.put(5, F.Sized(Sc.bytes.of3(), Sd.Byte.put(6, F.Sized(of.Regs(), Sd.Byte.put(7, F.Sized(of.Exports(a, r), Sd.Byte.put(9, F.Sized(Sc.Elem.bytes(M.Upto(n, 0n)), s)))))))))), Tables(n, a, r, s), {==})

def tables(+n: Nat, +a: Nat, +r: Nat, +s: Bs()) -> {Md.Module.tables(n, a, r, s) == Tables(n, a, r, s) : Bs()}:
  +t7 = Md.Exports.content(a, r)
  +t4 = By.Puts([1, 112, 0], By.Uleb.nat(n, Nil{}))
  +t2 = Sd.Byte.put(9, F.Sized(Sc.Elem.bytes(M.Upto(n, 0n)), s))
  +t1 = Md.Counts(n, Nil{})
  +t8 = By.Puts([1, 0, 65, 0, 11], By.Uleb.nat(n, t1))
  +x9 = {By.Put(9, By.Uleb.nat(Nat.add(5n, Nat.add(Ob.Uleb.size(n), Sd.Name.len(t1))), By.Puts([1, 0, 65, 0, 11], By.Uleb.nat(n, List.append(&2, Word(8n), t1, s))))) : Bs()}
  +r9 = {t2 : Bs()}
  +x7 = {Md.Section(7, t7, x9) : Bs()}
  +r7 = {Sd.Byte.put(7, F.Sized(of.Exports(a, r), r9)) : Bs()}
  +x6 = {Md.Section(6, Te2.content.start(), x7) : Bs()}
  +r6 = {Sd.Byte.put(6, F.Sized(of.Regs(), r7)) : Bs()}
  +x5 = {Md.Section(5, Te2.Puts.nat(), x6) : Bs()}
  +r5 = {Sd.Byte.put(5, F.Sized(Sc.bytes.of3(), r6)) : Bs()}
  %K.heads.eq(Word(8n), Md.Section(4, t4, Md.Section(5, Te2.Puts.nat(), Md.Section(6, Te2.content.start(), Md.Section(7, t7, By.Put(9, By.Uleb.nat(Nat.add(5n, Nat.add(Ob.Uleb.size(n), Sd.Name.len(t1))), By.Puts([1, 0, 65, 0, 11], By.Uleb.nat(n, List.append(&2, Word(8n), t1, s))))))))), Md.Module.tables(n, a, r, s), {==}) : {_ == Tables(n, a, r, s) : Bs()}
  %tables.is(n, a, r, s) : {Md.Section(4, t4, x5) == _ : Bs()}
  sec.eq(4, t4, Sc.Table.bytes(U32.from_nat(n)), x5, r5, {==}, sec.eq(5, Te2.Puts.nat(), Sc.bytes.of3(), x6, r6, {==}, sec.eq(6, Te2.content.start(), of.Regs(), x7, r7, globals(Md.Regs.start(Rt.Layout.main())), sec.eq(7, t7, of.Exports(a, r), x9, r9, {==}, (+es = t1; -t6 = L.Uleb(U32.from_nat(n), es); -t5 = Nat.add(Ob.Uleb.size(n), Sd.Name.len(es)); -t3 = By.Puts([1, 0, 65, 0, 11], By.Uleb.nat(n, P.app(es, s))); %app.is(es, s) : {By.Put(9, By.Uleb.nat(Nat.add(5n, t5), By.Puts([1, 0, 65, 0, 11], By.Uleb.nat(n, _)))) == t2 : Bs()}; %{{==} : {Sd.Name.len(es) == Sd.Name.len(es) : Nat}} : {By.Put(9, By.Uleb.nat(Nat.add(5n, Nat.add(Ob.Uleb.size(n), _)), t3)) == t2 : Bs()}; %sec.eq(9, t8, Sc.Elem.bytes(M.Upto(n, 0n)), s, s, (%Equal.sym(Nat, List.length(&2, U32, M.Upto(n, 0n)), n, M.upto.len(n, 0n)) : {t8 == By.Puts([1, 0, 65, 0, 11], Sc.List.of(_, It.Nums.bytes(M.Upto(n, 0n), Nil{}))) : Bs()}; Equal.cong(Bs(), Bs(), x => By.Puts([1, 0, 65, 0, 11], L.Uleb(U32.from_nat(n), x)), t1, It.Nums.bytes(M.Upto(n, 0n), Nil{}), counts(n, Nil{}))), {==}) : {By.Put(9, By.Uleb.nat(Nat.add(5n, t5), t3)) == _ : Bs()}; %Equal.sym(Nat, t5, Sd.Name.len(t6), uleb.len(n, es)) : {By.Put(9, By.Uleb.nat(Nat.add(5n, _), t3)) == Md.Section(9, By.Puts([1, 0, 65, 0, 11], By.Uleb.nat(n, es)), s) : Bs()}; Equal.cong(Bs(), Bs(), x => By.Put(9, By.Uleb.nat(5n+Sd.Name.len(t6), By.Puts([1, 0, 65, 0, 11], x))), L.Uleb(U32.from_nat(n), P.app(es, s)), P.app(t6, s), P.uleb(U32.from_nat(n), es, s)))))))

def secs.one(+id: U32, +c: Bs(), +rest: List<&2, Sc.Sec>, +y: Bs(), e: {Sc.Secs.bytes(rest, Nil{}) == y : Bs()}) -> {Sc.Secs.bytes(Con{Sc.Sec{id, c}, rest}, Nil{}) == Sd.Byte.put(id, F.Sized(c, y)) : Bs()}:
  %e : {Sc.Secs.bytes(Con{Sc.Sec{id, c}, rest}, Nil{}) == Sd.Byte.put(id, F.Sized(c, _)) : Bs()}
  {==}

def module.is(+t: Nat, +n: Nat, +ts: Bs(), +a: Nat, +r: Nat, +m: Nat, +c: Bs()) ->
  {By.Puts([0, 97, 115, 109, 1, 0, 0, 0], Md.Section(1, Md.Types.content(t), By.Put(3, By.Uleb.nat(Nat.add(Ob.Uleb.size(n), Sd.Name.len(ts)), By.Uleb.nat(n, List.append(&2, Word(8n), ts, Md.Module.tables(n, a, r, Md.Module.code(n, m, c)))))))) == Md.Module.bytes(t, n, ts, a, r, m, c) : List<&2, Word(8n)>}:
  K.heads.eq(Word(8n), By.Puts([0, 97, 115, 109, 1, 0, 0, 0], Md.Section(1, Md.Types.content(t), By.Put(3, By.Uleb.nat(Nat.add(Ob.Uleb.size(n), Sd.Name.len(ts)), By.Uleb.nat(n, List.append(&2, Word(8n), ts, Md.Module.tables(n, a, r, Md.Module.code(n, m, c)))))))), Md.Module.bytes(t, n, ts, a, r, m, c), {==})

# n: how many functions there are; m: how many bytes they take
def bytes(+k: Nat, +fs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs(), +n: Nat, +m: Nat, +en: {n == List.length(&2, F.Fn, fs) : Nat}, +em: {m == Sd.Name.len(F.Fns.bytes(fs, Nil{})) : Nat}) ->
  {Md.Module.bytes(1n+k, n, It.bytes.types(fs), a, r, m, F.Fns.bytes(fs, Md.Names.section(ns))) == M.Mod.bytes(Mod(k, fs, a, r, ns)) : Bs()}:
  -t22 = Nat.add(Ob.Uleb.size(n), m)
  +t20 = Mod(k, fs, a, r, ns)
  +t18 = Sc.Table.bytes(U32.from_nat(List.length(&2, F.Fn, fs)))
  +t17 = put.Sized(fs, ns)
  +t23 = Sd.Byte.put(9, F.Sized(M.bytes.Upto(fs), t17))
  +t14: Sc.Sec = Sc.Sec{6, of.Regs()}
  +t13 = It.bytes.types(fs)
  +t12 = Sc.bytes.of3()
  +t21 = Sd.Byte.put(5, F.Sized(t12, put.Regs(a, r, fs, ns)))
  +t11 = Sc.List.of(List.length(&2, F.Fn, fs), It.Nums.bytes(F.Fns.types(fs), Nil{}))
  +t9: Sc.Sec = Sc.Sec{7, of.Exports(a, r)}
  +t8: Sc.Sec = Sc.Sec{9, M.bytes.Upto(fs)}
  +t7 = F.Fns.bytes(fs, Md.Names.section(ns))
  +t10 = Md.Module.tables(n, a, r, Md.Module.code(n, m, t7))
  +t6: Sc.Sec = Sc.Sec{10, Sc.of.bytes(fs)}
  +t5 = Sd.Byte.put(3, F.Sized(t11, Tables(List.length(&2, F.Fn, fs), a, r, t17)))
  -t25 = Sd.Byte.put(1, F.Sized(of.Types(k), t5))
  +t4 = Sd.Byte.put(4, F.Sized(t18, t21))
  +t1 = M.names.secs(Some{Names(ns)})
  +t19 = Sc.Secs.bytes(t1, Nil{})
  -t3 = Sc.Secs.bytes(Con{Sc.Sec{1, of.Types(k)}, Con{Sc.Sec{3, t11}, Con{Sc.Sec{4, t18}, Con{Sc.Sec{5, t12}, Con{t14, Con{t9, Con{t8, Con{t6, t1}}}}}}}}, Nil{})
  +x = {Md.Section(1, Md.Types.content(1n+k), By.Put(3, By.Uleb.nat(Nat.add(Ob.Uleb.size(n), Sd.Name.len(t13)), By.Uleb.nat(n, List.append(&2, Word(8n), t13, t10))))) : Bs()}
  -t15 = By.Puts([0, 97, 115, 109, 1, 0, 0, 0], x)
  %module.is(1n+k, n, t13, a, r, m, t7) : {_ == M.Mod.bytes(t20) : Bs()}
  %{{==} : {M.Header(Sc.Secs.bytes(M.Mod.secs(t20), Nil{})) == M.Mod.bytes(t20) : Bs()}} : {t15 == _ : Bs()}
  %{(%K.heads.eq(Sc.Sec, Con{Sc.Sec{1, of.Types(k)}, Con{Sc.Sec{3, t11}, Con{Sc.Sec{4, t18}, Con{Sc.Sec{5, t12}, Con{t14, Con{t9, Con{t8, Con{t6, t1}}}}}}}}, M.Mod.secs(t20), {==}) : {t25 == Sc.Secs.bytes(_, Nil{}) : Bs()}; %tables.is(List.length(&2, F.Fn, fs), a, r, t17) : {Sd.Byte.put(1, F.Sized(of.Types(k), Sd.Byte.put(3, F.Sized(t11, _)))) == t3 : Bs()}; Equal.sym(Bs(), t3, Sd.Byte.put(1, F.Sized(of.Types(k), Sd.Byte.put(3, F.Sized(t11, t4)))), secs.one(1, of.Types(k), Con{Sc.Sec{3, t11}, Con{Sc.Sec{4, t18}, Con{Sc.Sec{5, t12}, Con{t14, Con{t9, Con{t8, Con{t6, t1}}}}}}}, Sd.Byte.put(3, F.Sized(t11, t4)), secs.one(3, t11, Con{Sc.Sec{4, t18}, Con{Sc.Sec{5, t12}, Con{t14, Con{t9, Con{t8, Con{t6, t1}}}}}}, t4, secs.one(4, t18, Con{Sc.Sec{5, t12}, Con{t14, Con{t9, Con{t8, Con{t6, t1}}}}}, t21, secs.one(5, t12, Con{t14, Con{t9, Con{t8, Con{t6, t1}}}}, put.Regs(a, r, fs, ns), secs.one(6, of.Regs(), Con{t9, Con{t8, Con{t6, t1}}}, Sd.Byte.put(7, F.Sized(of.Exports(a, r), t23)), secs.one(7, of.Exports(a, r), Con{t8, Con{t6, t1}}, t23, secs.one(9, M.bytes.Upto(fs), Con{t6, t1}, t17, secs.one(10, Sc.of.bytes(fs), t1, t19, {==})))))))))) : {t25 == Sc.Secs.bytes(M.Mod.secs(t20), Nil{}) : Bs()}} : {t15 == M.Header(_) : Bs()}
  %sec.eq(1, Md.Types.content(1n+k), of.Types(k), By.Put(3, By.Uleb.nat(Nat.add(Ob.Uleb.size(n), Sd.Name.len(t13)), By.Uleb.nat(n, List.append(&2, Word(8n), t13, t10)))), t5, types(k), (+j = List.length(&2, F.Fn, fs); +ts = t13; -t24 = Nat.add(Ob.Uleb.size(n), Sd.Name.len(ts)); -t16 = Nat.add(Ob.Uleb.size(j), Sd.Name.len(ts)); +cd = {t17 : Bs()}; -t2 = Sd.Byte.put(3, F.Sized(Sc.List.of(j, ts), Tables(j, a, r, cd))); %app.is(ts, t10) : {By.Put(3, By.Uleb.nat(t24, By.Uleb.nat(n, _))) == t2 : Bs()}; %{{==} : {By.Put(10, By.Uleb.nat(Nat.add(Ob.Uleb.size(n), m), By.Uleb.nat(n, t7))) == Md.Module.code(n, m, t7) : Bs()}} : {By.Put(3, By.Uleb.nat(t24, By.Uleb.nat(n, P.app(ts, Md.Module.tables(n, a, r, _))))) == t2 : Bs()}; %Equal.sym(Nat, n, j, en) : {By.Put(3, By.Uleb.nat(Nat.add(Ob.Uleb.size(_), Sd.Name.len(ts)), By.Uleb.nat(_, P.app(ts, Md.Module.tables(_, a, r, By.Put(10, By.Uleb.nat(t22, By.Uleb.nat(n, t7)))))))) == t2 : Bs()}; %Equal.sym(Bs(), Md.Names.section(ns), t19, names(ns)) : {By.Put(3, By.Uleb.nat(t16, By.Uleb.nat(j, P.app(ts, Md.Module.tables(j, a, r, By.Put(10, By.Uleb.nat(t22, By.Uleb.nat(n, F.Fns.bytes(fs, _))))))))) == t2 : Bs()}; %Equal.sym(Bs(), By.Put(10, By.Uleb.nat(t22, By.Uleb.nat(n, F.Fns.bytes(fs, t19)))), cd, (-t2 = F.Fns.bytes(fs, t19); +b = F.Fns.bytes(fs, Nil{}); +j = List.length(&2, F.Fn, fs); -t1 = Sd.Byte.put(10, F.Sized(Sc.List.of(j, b), t19)); %Equal.sym(Nat, n, j, en) : {By.Put(10, By.Uleb.nat(Nat.add(Ob.Uleb.size(_), m), By.Uleb.nat(_, t2))) == t1 : Bs()}; %Equal.sym(Nat, m, Sd.Name.len(b), em) : {By.Put(10, By.Uleb.nat(Nat.add(Ob.Uleb.size(j), _), By.Uleb.nat(j, t2))) == t1 : Bs()}; %Equal.sym(Nat, Nat.add(Ob.Uleb.size(j), Sd.Name.len(b)), Sd.Name.len(Sc.List.of(j, b)), uleb.len(j, b)) : {By.Put(10, By.Uleb.nat(_, By.Uleb.nat(j, t2))) == t1 : Bs()}; Equal.cong(Bs(), Bs(), x => Sd.Byte.put(10, L.Uleb(U32.from_nat(Sd.Name.len(Sc.List.of(j, b))), x)), L.Uleb(U32.from_nat(j), t2), P.app(L.Uleb(U32.from_nat(j), b), t19), (%P.uleb(U32.from_nat(j), b, t19) : {L.Uleb(U32.from_nat(j), t2) == _ : Bs()}; Equal.cong(Bs(), Bs(), x => L.Uleb(U32.from_nat(j), x), t2, P.app(b, t19), fns.app(fs, t19)))))) : {By.Put(3, By.Uleb.nat(t16, By.Uleb.nat(j, P.app(ts, Md.Module.tables(j, a, r, _))))) == t2 : Bs()}; %Equal.sym(Bs(), Md.Module.tables(j, a, r, cd), Tables(j, a, r, cd), tables(j, a, r, cd)) : {By.Put(3, By.Uleb.nat(t16, By.Uleb.nat(j, P.app(ts, _)))) == t2 : Bs()}; funcs(j, ts, Tables(j, a, r, cd)))) : {t15 == M.Header(_) : Bs()}
  {==}
