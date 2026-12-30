# Module: its bytes are those of a module that Wasm knows
# =======================================================
#
# Mod is the module of the functions fs, in the form that the facts about Wasm speak of
# (Targets/Wasm/Model/shared/proofs/module.bend). Module.bytes writes its bytes (bytes).

import Base
import ../tuning.bend as Tune
import ../../../Shared/shared.bend as Sd
import ../shared/bytes.bend as By
import ../Emit/impl.bend as Em
import ../../../Compiler/Runtime/impl.bend as Rt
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
import ../../../Shared/proofs/u32.bend as U321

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

def Name.memory() -> Bs():
  [Sd.Byte.from_u32(109), Sd.Byte.from_u32(101), Sd.Byte.from_u32(109), Sd.Byte.from_u32(111), Sd.Byte.from_u32(114), Sd.Byte.from_u32(121)]

def Name.alloc() -> Bs():
  [Sd.Byte.from_u32(97), Sd.Byte.from_u32(108), Sd.Byte.from_u32(108), Sd.Byte.from_u32(111), Sd.Byte.from_u32(99)]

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
  U321.Put(1, F.Sized(ns, Nil{}))

# a, r: the numbers of alloc and run, before those of save and load
def Exports(a: Nat, +r: Nat) -> List<&2, It.Xp>:
  [It.Xp{Name.memory(), True{}, 0}, It.Xp{Name.alloc(), False{}, U32.from_nat(a)}, It.Xp{Name.run(), False{}, U32.from_nat(r)}, It.Xp{Name.save(), False{}, U32.from_nat(1n+r)}, It.Xp{Name.load(), False{}, U32.from_nat(2n+r)}, It.Xp{Name.flat(), True{}, 1}]

# the module of the functions fs, each of fewer than k words
def Mod(k: Nat, fs: List<&2, F.Fn>, a: Nat, +r: Nat, ns: Bs()) -> M.Mod:
  M.Mod{Types(k), fs, U32.from_nat(Rt.Start.pages(~Tune.layout())), Regs(Md.Regs.start(Tune.layout())), Exports(a, r), Some{Names(ns)}}

# Sizes in LEB128
# ---------------

def objs.if(+p: Nat, last: Bool, +x: U32, +r: List<&2, U32>) -> {Lb.Leb.if(~U32, ~Ob.Byte.put, last, U32.and(x, 127), r, s => Lb.Leb.unsigned.go(~U32, ~Ob.Byte.put, p, U32.shrn(x, 7n), s)) == Lb.Leb.unsigned.at(~U32, ~Ob.Byte.put, 1n+p, last, x, r) : List<&2, U32>}:
  match last:
    case True{}:
      {==}
    case False{}:
      {==}

def uleb.len.if(z: Bool, -b: U32, -r: Bs(), -f: List<&2, U32> -> List<&2, U32>, -g: Bs() -> Bs(), h: {Nat.add(List.length(&2, U32, f(Nil{})), F.len(r)) == F.len(g(r)) : Nat}) ->
  {Nat.add(List.length(&2, U32, Lb.Leb.if(~U32, ~Ob.Byte.put, z, b, Nil{}, f)), F.len(r)) == F.len(Lb.Leb.if(~Word(8n), ~By.Put, z, b, r, g)) : Nat}:
  match z:
    case True{}:
      {==}
    case False{}:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(List.length(&2, U32, f(Nil{})), F.len(r)), F.len(g(r)), h)

def uleb.len.go(k: Nat, +x: U32, +r: Bs()) ->
  {Nat.add(List.length(&2, U32, Lb.Leb.unsigned.go(~U32, ~Ob.Byte.put, k, x, Nil{})), F.len(r)) == F.len(Lb.Leb.unsigned.go(~Word(8n), ~By.Put, k, x, r)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      %objs.if(p, U32.is_lt(x, 128), x, Nil{}) : {Nat.add(List.length(&2, U32, _), F.len(r)) == F.len(Lb.Leb.unsigned.go(~Word(8n), ~By.Put, 1n+p, x, r)) : Nat}
      %L.unsigned.if(p, U32.is_lt(x, 128), x, r) : {Nat.add(List.length(&2, U32, Lb.Leb.if(~U32, ~Ob.Byte.put, U32.is_lt(x, 128), U32.and(x, 127), Nil{}, s => Lb.Leb.unsigned.go(~U32, ~Ob.Byte.put, p, U32.shrn(x, 7n), s))), F.len(r)) == F.len(_) : Nat}
      uleb.len.if(U32.is_lt(x, 128), U32.and(x, 127), r, s => Lb.Leb.unsigned.go(~U32, ~Ob.Byte.put, p, U32.shrn(x, 7n), s), s => Lb.Leb.unsigned.go(~Word(8n), ~By.Put, p, U32.shrn(x, 7n), s), uleb.len.go(p, U32.shrn(x, 7n), r))

def uleb.len(+m: Nat, +r: Bs()) -> {Nat.add(Ob.Uleb.size(m), F.len(r)) == F.len(L.Uleb(U32.from_nat(m), r)) : Nat}:
  uleb.len.go(5n, U32.from_nat(m), r)

# Sections
# --------

def times(n: Nat, +r: Bs()) -> {Md.Puts.times(n, 126, r) == It.Times(n, 126, r) : Bs()}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Bs(), Bs(), x => U321.Put(126, x), Md.Puts.times(p, 126, r), It.Times(p, 126, r), times(p, r))

def words(n: Nat, +i: Nat) -> {Md.Types.words(n, i, Nil{}) == It.Tys.bytes(Types.words(n, i), Nil{}) : Bs()}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      +s = It.Tys.bytes(Types.words(p, 1n+i), Nil{})
      %words(p, 1n+i) : {Md.Types.words(1n+p, i, Nil{}) == U321.Put(96, L.Uleb(U32.from_nat(i), It.Times(i, 126, U321.Put(1, U321.Put(126, _))))) : Bs()}
      Equal.cong(Bs(), Bs(), x => U321.Put(96, L.Uleb(U32.from_nat(i), x)), Md.Puts.times(i, 126, U321.Put(1, U321.Put(126, Md.Types.words(p, 1n+i, Nil{})))), It.Times(i, 126, U321.Put(1, U321.Put(126, Md.Types.words(p, 1n+i, Nil{})))), times(i, U321.Put(1, U321.Put(126, Md.Types.words(p, 1n+i, Nil{})))))

def words.len(n: Nat, +i: Nat) -> {List.length(&2, It.Ty, Types.words(n, i)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, It.Ty, Types.words(p, 1n+i)), p, words.len(p, 1n+i))

def types(+k: Nat) -> {Md.Types.content(1n+k) == Sc.List.of(List.length(&2, It.Ty, Types(k)), It.Tys.bytes(Types(k), Nil{})) : Bs()}:
  %Equal.sym(Nat, List.length(&2, It.Ty, Types.words(k, 0n)), k, words.len(k, 0n)) : {Md.Types.content(1n+k) == Sc.List.of(2n+_, It.Tys.bytes(Types(k), Nil{})) : Bs()}
  Equal.cong(Bs(), Bs(), x => L.Uleb(U32.from_nat(2n+k), By.Puts([96, 1, 127, 1, 127, 96, 2, 127, 127, 1, 127], x)), Md.Types.words(Nat.sub(k, 0n), 0n, Nil{}), It.Tys.bytes(Types.words(k, 0n), Nil{}),
    (%Equal.sym(Nat, Nat.sub(k, 0n), k, K.sub.zero(k)) : {Md.Types.words(_, 0n, Nil{}) == It.Tys.bytes(Types.words(k, 0n), Nil{}) : Bs()}; words(k, 0n) : {Md.Types.words(Nat.sub(k, 0n), 0n, Nil{}) == It.Tys.bytes(Types.words(k, 0n), Nil{}) : Bs()}))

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
    case Con{+a, +rest}:
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, List<&2, C.As>, Regs(rest)), 1n+List.length(&2, U32, rest), regs.len(rest))

def globals(+as: List<&2, U32>) -> {Md.Globals.content(as) == Sc.List.of(List.length(&2, List<&2, C.As>, Regs(as)), It.Gls.bytes(Regs(as), Nil{})) : Bs()}:
  %Equal.sym(Nat, List.length(&2, List<&2, C.As>, Regs(as)), 1n+List.length(&2, U32, as), regs.len(as)) : {Md.Globals.content(as) == Sc.List.of(_, It.Gls.bytes(Regs(as), Nil{})) : Bs()}
  Equal.cong(Bs(), Bs(), x => L.Uleb(U32.from_nat(1n+List.length(&2, U32, as)), x), Md.Globals(as, By.Puts([126, 1, 66], By.Sleb(Em.Hi(Em.Kind.nil(), 0), 0, By.Put(11, Nil{})))), It.Gls.bytes(Regs(as), Nil{}), regs(as))

def upto.snoc(n: Nat, +i: Nat, +r: Bs()) -> {It.Nums.bytes(M.Upto(1n+n, i), r) == It.Nums.bytes(M.Upto(n, i), L.Uleb(U32.from_nat(Nat.add(n, i)), r)) : Bs()}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %K.add.succ(p, i) : {It.Nums.bytes(M.Upto(2n+p, i), r) == It.Nums.bytes(M.Upto(1n+p, i), L.Uleb(U32.from_nat(_), r)) : Bs()}
      Equal.cong(Bs(), Bs(), x => L.Uleb(U32.from_nat(i), x), It.Nums.bytes(M.Upto(1n+p, 1n+i), r), It.Nums.bytes(M.Upto(p, 1n+i), L.Uleb(U32.from_nat(Nat.add(p, 1n+i)), r)), upto.snoc(p, 1n+i, r))

def counts(n: Nat, +r: Bs()) -> {Md.Counts(n, r) == It.Nums.bytes(M.Upto(n, 0n), r) : Bs()}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Bs(), It.Nums.bytes(M.Upto(1n+p, 0n), r), It.Nums.bytes(M.Upto(p, 0n), L.Uleb(U32.from_nat(Nat.add(p, 0n)), r)), upto.snoc(p, 0n, r)) : {Md.Counts(1n+p, r) == _ : Bs()}
      %Equal.sym(Nat, Nat.add(p, 0n), p, K.add.zero(p)) : {Md.Counts(1n+p, r) == It.Nums.bytes(M.Upto(p, 0n), L.Uleb(U32.from_nat(_), r)) : Bs()}
      counts(p, L.Uleb(U32.from_nat(p), r))

def elems(+n: Nat) -> {By.Puts([1, 0, 65, 0, 11], By.Uleb.nat(n, Md.Counts(n, Nil{}))) == Sc.Elem.bytes(M.Upto(n, 0n)) : Bs()}:
  %Equal.sym(Nat, List.length(&2, U32, M.Upto(n, 0n)), n, M.upto.len(n, 0n)) : {By.Puts([1, 0, 65, 0, 11], By.Uleb.nat(n, Md.Counts(n, Nil{}))) == By.Puts([1, 0, 65, 0, 11], Sc.List.of(_, It.Nums.bytes(M.Upto(n, 0n), Nil{}))) : Bs()}
  Equal.cong(Bs(), Bs(), x => By.Puts([1, 0, 65, 0, 11], L.Uleb(U32.from_nat(n), x)), Md.Counts(n, Nil{}), It.Nums.bytes(M.Upto(n, 0n), Nil{}), counts(n, Nil{}))

# the functions fs, then r
def fns.app(fs: List<&2, F.Fn>, +r: Bs()) -> {F.Fns.bytes(fs, r) == P.app(F.Fns.bytes(fs, Nil{}), r) : Bs()}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      +b = F.Fn.body(f, Nil{})
      +n = U32.from_nat(F.len(b))
      +s = F.Fns.bytes(rest, Nil{})
      Equal.trans(Bs(), L.Uleb(n, F.Fn.body(f, F.Fns.bytes(rest, r))), L.Uleb(n, P.app(F.Fn.body(f, s), r)), P.app(L.Uleb(n, F.Fn.body(f, s)), r),
        Equal.cong(Bs(), Bs(), x => L.Uleb(n, x), F.Fn.body(f, F.Fns.bytes(rest, r)), P.app(F.Fn.body(f, s), r),
          Equal.trans(Bs(), F.Fn.body(f, F.Fns.bytes(rest, r)), F.Fn.body(f, P.app(s, r)), P.app(F.Fn.body(f, s), r), Equal.cong(Bs(), Bs(), x => F.Fn.body(f, x), F.Fns.bytes(rest, r), P.app(s, r), fns.app(rest, r)),
            Equal.trans(Bs(), F.Fn.body(f, P.app(s, r)), P.app(b, P.app(s, r)), P.app(F.Fn.body(f, s), r), F.body.app(f, P.app(s, r)),
              (%Equal.sym(Bs(), F.Fn.body(f, s), P.app(b, s), F.body.app(f, s)) : {P.app(b, P.app(s, r)) == P.app(_, r) : Bs()};
                Equal.sym(Bs(), P.app(P.app(b, s), r), P.app(b, P.app(s, r)), K.app.assoc(Word(8n), b, s, r)) : {P.app(b, P.app(s, r)) == P.app(F.Fn.body(f, s), r) : Bs()})))),
        P.uleb(n, F.Fn.body(f, s), r))

# the section of the types of the functions, before r
def funcs(+n: Nat, +ts: Bs(), +r: Bs()) -> {By.Put(3, By.Uleb.nat(Nat.add(Ob.Uleb.size(n), Md.Bytes.size(ts)), By.Uleb.nat(n, P.app(ts, r)))) == U321.Put(3, F.Sized(Sc.List.of(n, ts), r)) : Bs()}:
  +c = Sc.List.of(n, ts)
  %Equal.sym(Nat, Nat.add(Ob.Uleb.size(n), F.len(ts)), F.len(c), uleb.len(n, ts)) : {By.Put(3, By.Uleb.nat(_, By.Uleb.nat(n, P.app(ts, r)))) == U321.Put(3, F.Sized(c, r)) : Bs()}
  Equal.cong(Bs(), Bs(), x => U321.Put(3, L.Uleb(U32.from_nat(F.len(c)), x)), L.Uleb(U32.from_nat(n), P.app(ts, r)), P.app(c, r), P.uleb(U32.from_nat(n), ts, r))

# the section of names
def names.size(+ns: Bs()) -> {Nat.add(6n, Nat.add(Ob.Uleb.size(F.len(ns)), F.len(ns))) == F.len(F.Sized(M.Name.names(), Names(ns))) : Nat}:
  +c = F.Sized(ns, Nil{})
  Equal.cong(Nat, Nat, x => Nat.add(6n, x), Nat.add(Ob.Uleb.size(F.len(ns)), F.len(ns)), F.len(c),
    (%Equal.sym(Bs(), P.app(ns, Nil{}), ns, K.app.nil(Word(8n), ns)) : {Nat.add(Ob.Uleb.size(F.len(ns)), F.len(ns)) == F.len(L.Uleb(U32.from_nat(F.len(ns)), _)) : Nat};
      uleb.len(F.len(ns), ns) : {Nat.add(Ob.Uleb.size(F.len(ns)), F.len(ns)) == F.len(c) : Nat}))

def names(+ns: Bs()) -> {Md.Names.section(ns) == Sc.Secs.bytes(M.names.secs(Some{Names(ns)}), Nil{}) : Bs()}:
  +c = F.Sized(M.Name.names(), Names(ns))
  %Equal.sym(Nat, Nat.add(6n, Nat.add(Ob.Uleb.size(F.len(ns)), F.len(ns))), F.len(c), names.size(ns)) :
    {U321.Put(0, L.Uleb(U32.from_nat(_), By.Puts([4, 110, 97, 109, 101, 1], L.Uleb(U32.from_nat(F.len(ns)), ns)))) == Sc.Secs.bytes(M.names.secs(Some{Names(ns)}), Nil{}) : Bs()}
  %Equal.sym(Bs(), P.app(c, Nil{}), c, K.app.nil(Word(8n), c)) : {U321.Put(0, L.Uleb(U32.from_nat(F.len(c)), By.Puts([4, 110, 97, 109, 101, 1], L.Uleb(U32.from_nat(F.len(ns)), ns)))) == U321.Put(0, L.Uleb(U32.from_nat(F.len(c)), _)) : Bs()}
  %K.app.nil(Word(8n), ns) : {U321.Put(0, L.Uleb(U32.from_nat(F.len(c)), By.Puts([4, 110, 97, 109, 101, 1], L.Uleb(U32.from_nat(F.len(ns)), _)))) == U321.Put(0, L.Uleb(U32.from_nat(F.len(c)), c)) : Bs()}
  {==}

# the section of code
def code(+n: Nat, +m: Nat, +fs: List<&2, F.Fn>, +r: Bs(), +e: {n == List.length(&2, F.Fn, fs) : Nat}, +g: {m == F.len(F.Fns.bytes(fs, Nil{})) : Nat}) ->
  {By.Put(10, By.Uleb.nat(Nat.add(Ob.Uleb.size(n), m), By.Uleb.nat(n, F.Fns.bytes(fs, r)))) == U321.Put(10, F.Sized(Sc.List.of(List.length(&2, F.Fn, fs), F.Fns.bytes(fs, Nil{})), r)) : Bs()}:
  +b = F.Fns.bytes(fs, Nil{})
  +j = List.length(&2, F.Fn, fs)
  %Equal.sym(Nat, n, j, e) : {By.Put(10, By.Uleb.nat(Nat.add(Ob.Uleb.size(_), m), By.Uleb.nat(_, F.Fns.bytes(fs, r)))) == U321.Put(10, F.Sized(Sc.List.of(j, b), r)) : Bs()}
  %Equal.sym(Nat, m, F.len(b), g) : {By.Put(10, By.Uleb.nat(Nat.add(Ob.Uleb.size(j), _), By.Uleb.nat(j, F.Fns.bytes(fs, r)))) == U321.Put(10, F.Sized(Sc.List.of(j, b), r)) : Bs()}
  %Equal.sym(Nat, Nat.add(Ob.Uleb.size(j), F.len(b)), F.len(Sc.List.of(j, b)), uleb.len(j, b)) : {By.Put(10, By.Uleb.nat(_, By.Uleb.nat(j, F.Fns.bytes(fs, r)))) == U321.Put(10, F.Sized(Sc.List.of(j, b), r)) : Bs()}
  Equal.cong(Bs(), Bs(), x => U321.Put(10, L.Uleb(U32.from_nat(F.len(Sc.List.of(j, b))), x)), L.Uleb(U32.from_nat(j), F.Fns.bytes(fs, r)), P.app(L.Uleb(U32.from_nat(j), b), r),
    Equal.trans(Bs(), L.Uleb(U32.from_nat(j), F.Fns.bytes(fs, r)), L.Uleb(U32.from_nat(j), P.app(b, r)), P.app(L.Uleb(U32.from_nat(j), b), r),
      Equal.cong(Bs(), Bs(), x => L.Uleb(U32.from_nat(j), x), F.Fns.bytes(fs, r), P.app(b, r), fns.app(fs, r)), P.uleb(U32.from_nat(j), b, r)))

# Modules
# -------

# the sections between the types of the functions and the code
def Tables(+n: Nat, a: Nat, +r: Nat, s: Bs()) -> Bs():
  +xs = Exports(a, r)
  +rg = Regs(Md.Regs.start(Tune.layout()))
  U321.Put(4, F.Sized(Sc.Table.bytes(U32.from_nat(n)), U321.Put(5, F.Sized(Sc.Mem.bytes(U32.from_nat(Rt.Start.pages(~Tune.layout()))), U321.Put(6, F.Sized(Sc.List.of(List.length(&2, List<&2, C.As>, rg), It.Gls.bytes(rg, Nil{})),
    U321.Put(7, F.Sized(Sc.List.of(List.length(&2, It.Xp, xs), It.Xps.bytes(xs, Nil{})), U321.Put(9, F.Sized(Sc.Elem.bytes(M.Upto(n, 0n)), s))))))))))

# the section of the table's entries, with its size given
def entries(+n: Nat, +es: Bs(), +s: Bs()) -> {By.Put(9, By.Uleb.nat(Nat.add(5n, Nat.add(Ob.Uleb.size(n), F.len(es))), By.Puts([1, 0, 65, 0, 11], By.Uleb.nat(n, P.app(es, s))))) == Md.Section(9, By.Puts([1, 0, 65, 0, 11], By.Uleb.nat(n, es)), s) : Bs()}:
  %Equal.sym(Nat, Nat.add(Ob.Uleb.size(n), F.len(es)), F.len(L.Uleb(U32.from_nat(n), es)), uleb.len(n, es)) : {By.Put(9, By.Uleb.nat(Nat.add(5n, _), By.Puts([1, 0, 65, 0, 11], By.Uleb.nat(n, P.app(es, s))))) == Md.Section(9, By.Puts([1, 0, 65, 0, 11], By.Uleb.nat(n, es)), s) : Bs()}
  Equal.cong(Bs(), Bs(), x => By.Put(9, By.Uleb.nat(5n+F.len(L.Uleb(U32.from_nat(n), es)), By.Puts([1, 0, 65, 0, 11], x))), L.Uleb(U32.from_nat(n), P.app(es, s)), P.app(L.Uleb(U32.from_nat(n), es), s), P.uleb(U32.from_nat(n), es, s))

# The Lean kernel compares two modules as they are written, or goes through all that they compute,
# and each length on its way doubles its work. So a def of its own opens each name, and the sections
# are compared one at a time.

def sec.is(+k: U32, +c: Bs(), +x: Bs()) -> {Md.Section(k, c, x) == U321.Put(k, F.Sized(c, x)) : Bs()}:
  {==}

def sec.eq(+k: U32, +c: Bs(), +d: Bs(), +x: Bs(), +y: Bs(), ec: {c == d : Bs()}, ex: {x == y : Bs()}) -> {Md.Section(k, c, x) == U321.Put(k, F.Sized(d, y)) : Bs()}:
  %ec : {Md.Section(k, c, x) == U321.Put(k, F.Sized(_, y)) : Bs()}
  %ex : {Md.Section(k, c, x) == U321.Put(k, F.Sized(c, _)) : Bs()}
  sec.is(k, c, x)

def app.is(+x: Bs(), +y: Bs()) -> {P.app(x, y) == List.append(&2, Word(8n), x, y) : Bs()}:
  {==}

def size.is(+x: Bs()) -> {F.len(x) == Md.Bytes.size(x) : Nat}:
  {==}

def table.is(+n: Nat) -> {By.Puts([1, 112, 0], By.Uleb.nat(n, Nil{})) == Sc.Table.bytes(U32.from_nat(n)) : Bs()}:
  {==}

def mem.is() -> {By.Puts([2, 0], By.Uleb.nat(Rt.Start.pages(~Tune.layout()), By.Puts([0, 1], Nil{}))) == Sc.Mem.bytes(U32.from_nat(Rt.Start.pages(~Tune.layout()))) : Bs()}:
  {==}

def exports.is(+a: Nat, +r: Nat) -> {Md.Exports.content(a, r) == Sc.List.of(List.length(&2, It.Xp, Exports(a, r)), It.Xps.bytes(Exports(a, r), Nil{})) : Bs()}:
  {==}

def tables.of(+n: Nat, +a: Nat, +r: Nat, +s: Bs()) -> {Md.Section(4, By.Puts([1, 112, 0], By.Uleb.nat(n, Nil{})), Md.Section(5, By.Puts([2, 0], By.Uleb.nat(Rt.Start.pages(~Tune.layout()), By.Puts([0, 1], Nil{}))), Md.Section(6, Md.Globals.content(Md.Regs.start(Tune.layout())), Md.Section(7, Md.Exports.content(a, r), By.Put(9, By.Uleb.nat(Nat.add(5n, Nat.add(Ob.Uleb.size(n), Md.Bytes.size(Md.Counts(n, Nil{})))), By.Puts([1, 0, 65, 0, 11], By.Uleb.nat(n, List.append(&2, Word(8n), Md.Counts(n, Nil{}), s))))))))) == Md.Module.tables(n, a, r, s) : List<&2, Word(8n)>}:
  K.heads.eq(Word(8n), Md.Section(4, By.Puts([1, 112, 0], By.Uleb.nat(n, Nil{})), Md.Section(5, By.Puts([2, 0], By.Uleb.nat(Rt.Start.pages(~Tune.layout()), By.Puts([0, 1], Nil{}))), Md.Section(6, Md.Globals.content(Md.Regs.start(Tune.layout())), Md.Section(7, Md.Exports.content(a, r), By.Put(9, By.Uleb.nat(Nat.add(5n, Nat.add(Ob.Uleb.size(n), Md.Bytes.size(Md.Counts(n, Nil{})))), By.Puts([1, 0, 65, 0, 11], By.Uleb.nat(n, List.append(&2, Word(8n), Md.Counts(n, Nil{}), s))))))))), Md.Module.tables(n, a, r, s), {==})

def tables.is(+n: Nat, +a: Nat, +r: Nat, +s: Bs()) -> {U321.Put(4, F.Sized(Sc.Table.bytes(U32.from_nat(n)), U321.Put(5, F.Sized(Sc.Mem.bytes(U32.from_nat(Rt.Start.pages(~Tune.layout()))), U321.Put(6, F.Sized(Sc.List.of(List.length(&2, List<&2, C.As>, Regs(Md.Regs.start(Tune.layout()))), It.Gls.bytes(Regs(Md.Regs.start(Tune.layout())), Nil{})), U321.Put(7, F.Sized(Sc.List.of(List.length(&2, It.Xp, Exports(a, r)), It.Xps.bytes(Exports(a, r), Nil{})), U321.Put(9, F.Sized(Sc.Elem.bytes(M.Upto(n, 0n)), s)))))))))) == Tables(n, a, r, s) : List<&2, Word(8n)>}:
  K.heads.eq(Word(8n), U321.Put(4, F.Sized(Sc.Table.bytes(U32.from_nat(n)), U321.Put(5, F.Sized(Sc.Mem.bytes(U32.from_nat(Rt.Start.pages(~Tune.layout()))), U321.Put(6, F.Sized(Sc.List.of(List.length(&2, List<&2, C.As>, Regs(Md.Regs.start(Tune.layout()))), It.Gls.bytes(Regs(Md.Regs.start(Tune.layout())), Nil{})), U321.Put(7, F.Sized(Sc.List.of(List.length(&2, It.Xp, Exports(a, r)), It.Xps.bytes(Exports(a, r), Nil{})), U321.Put(9, F.Sized(Sc.Elem.bytes(M.Upto(n, 0n)), s)))))))))), Tables(n, a, r, s), {==})

# the section of the table's entries, then s
def elems.sec(+n: Nat, +s: Bs()) -> {By.Put(9, By.Uleb.nat(Nat.add(5n, Nat.add(Ob.Uleb.size(n), Md.Bytes.size(Md.Counts(n, Nil{})))), By.Puts([1, 0, 65, 0, 11], By.Uleb.nat(n, List.append(&2, Word(8n), Md.Counts(n, Nil{}), s))))) == U321.Put(9, F.Sized(Sc.Elem.bytes(M.Upto(n, 0n)), s)) : Bs()}:
  +es = Md.Counts(n, Nil{})
  %app.is(es, s) : {By.Put(9, By.Uleb.nat(Nat.add(5n, Nat.add(Ob.Uleb.size(n), Md.Bytes.size(es))), By.Puts([1, 0, 65, 0, 11], By.Uleb.nat(n, _)))) == U321.Put(9, F.Sized(Sc.Elem.bytes(M.Upto(n, 0n)), s)) : Bs()}
  %size.is(es) : {By.Put(9, By.Uleb.nat(Nat.add(5n, Nat.add(Ob.Uleb.size(n), _)), By.Puts([1, 0, 65, 0, 11], By.Uleb.nat(n, P.app(es, s))))) == U321.Put(9, F.Sized(Sc.Elem.bytes(M.Upto(n, 0n)), s)) : Bs()}
  Equal.trans(Bs(), By.Put(9, By.Uleb.nat(Nat.add(5n, Nat.add(Ob.Uleb.size(n), F.len(es))), By.Puts([1, 0, 65, 0, 11], By.Uleb.nat(n, P.app(es, s))))), Md.Section(9, By.Puts([1, 0, 65, 0, 11], By.Uleb.nat(n, Md.Counts(n, Nil{}))), s), U321.Put(9, F.Sized(Sc.Elem.bytes(M.Upto(n, 0n)), s)), entries(n, es, s), sec.eq(9, By.Puts([1, 0, 65, 0, 11], By.Uleb.nat(n, Md.Counts(n, Nil{}))), Sc.Elem.bytes(M.Upto(n, 0n)), s, s, elems(n), {==}))

def tables(+n: Nat, +a: Nat, +r: Nat, +s: Bs()) -> {Md.Module.tables(n, a, r, s) == Tables(n, a, r, s) : Bs()}:
  +x9 = {By.Put(9, By.Uleb.nat(Nat.add(5n, Nat.add(Ob.Uleb.size(n), Md.Bytes.size(Md.Counts(n, Nil{})))), By.Puts([1, 0, 65, 0, 11], By.Uleb.nat(n, List.append(&2, Word(8n), Md.Counts(n, Nil{}), s))))) : Bs()}
  +r9 = {U321.Put(9, F.Sized(Sc.Elem.bytes(M.Upto(n, 0n)), s)) : Bs()}
  +x7 = {Md.Section(7, Md.Exports.content(a, r), x9) : Bs()}
  +r7 = {U321.Put(7, F.Sized(Sc.List.of(List.length(&2, It.Xp, Exports(a, r)), It.Xps.bytes(Exports(a, r), Nil{})), r9)) : Bs()}
  +x6 = {Md.Section(6, Md.Globals.content(Md.Regs.start(Tune.layout())), x7) : Bs()}
  +r6 = {U321.Put(6, F.Sized(Sc.List.of(List.length(&2, List<&2, C.As>, Regs(Md.Regs.start(Tune.layout()))), It.Gls.bytes(Regs(Md.Regs.start(Tune.layout())), Nil{})), r7)) : Bs()}
  +x5 = {Md.Section(5, By.Puts([2, 0], By.Uleb.nat(Rt.Start.pages(~Tune.layout()), By.Puts([0, 1], Nil{}))), x6) : Bs()}
  +r5 = {U321.Put(5, F.Sized(Sc.Mem.bytes(U32.from_nat(Rt.Start.pages(~Tune.layout()))), r6)) : Bs()}
  %tables.of(n, a, r, s) : {_ == Tables(n, a, r, s) : Bs()}
  %tables.is(n, a, r, s) : {Md.Section(4, By.Puts([1, 112, 0], By.Uleb.nat(n, Nil{})), x5) == _ : Bs()}
  sec.eq(4, By.Puts([1, 112, 0], By.Uleb.nat(n, Nil{})), Sc.Table.bytes(U32.from_nat(n)), x5, r5, table.is(n), sec.eq(5, By.Puts([2, 0], By.Uleb.nat(Rt.Start.pages(~Tune.layout()), By.Puts([0, 1], Nil{}))), Sc.Mem.bytes(U32.from_nat(Rt.Start.pages(~Tune.layout()))), x6, r6, mem.is(), sec.eq(6, Md.Globals.content(Md.Regs.start(Tune.layout())), Sc.List.of(List.length(&2, List<&2, C.As>, Regs(Md.Regs.start(Tune.layout()))), It.Gls.bytes(Regs(Md.Regs.start(Tune.layout())), Nil{})), x7, r7, globals(Md.Regs.start(Tune.layout())), sec.eq(7, Md.Exports.content(a, r), Sc.List.of(List.length(&2, It.Xp, Exports(a, r)), It.Xps.bytes(Exports(a, r), Nil{})), x9, r9, exports.is(a, r), elems.sec(n, s)))))

def secs.one(+id: U32, +c: Bs(), +rest: List<&2, Sc.Sec>, +y: Bs(), e: {Sc.Secs.bytes(rest, Nil{}) == y : Bs()}) -> {Sc.Secs.bytes(Con{Sc.Sec{id, c}, rest}, Nil{}) == U321.Put(id, F.Sized(c, y)) : Bs()}:
  %e : {Sc.Secs.bytes(Con{Sc.Sec{id, c}, rest}, Nil{}) == U321.Put(id, F.Sized(c, _)) : Bs()}
  {==}

def mod.is(+m: M.Mod) -> {M.Header(Sc.Secs.bytes(M.Mod.secs(m), Nil{})) == M.Mod.bytes(m) : Bs()}:
  {==}

def mod.secs(+k: Nat, +fs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs()) -> {Con{Sc.Sec{1, Sc.List.of(List.length(&2, It.Ty, Types(k)), It.Tys.bytes(Types(k), Nil{}))}, Con{Sc.Sec{3, Sc.List.of(List.length(&2, F.Fn, fs), It.Nums.bytes(F.Fns.types(fs), Nil{}))}, Con{Sc.Sec{4, Sc.Table.bytes(U32.from_nat(List.length(&2, F.Fn, fs)))}, Con{Sc.Sec{5, Sc.Mem.bytes(U32.from_nat(Rt.Start.pages(~Tune.layout())))}, Con{Sc.Sec{6, Sc.List.of(List.length(&2, List<&2, C.As>, Regs(Md.Regs.start(Tune.layout()))), It.Gls.bytes(Regs(Md.Regs.start(Tune.layout())), Nil{}))}, Con{Sc.Sec{7, Sc.List.of(List.length(&2, It.Xp, Exports(a, r)), It.Xps.bytes(Exports(a, r), Nil{}))}, Con{Sc.Sec{9, Sc.Elem.bytes(M.Upto(List.length(&2, F.Fn, fs), 0n))}, Con{Sc.Sec{10, Sc.List.of(List.length(&2, F.Fn, fs), F.Fns.bytes(fs, Nil{}))}, M.names.secs(Some{Names(ns)})}}}}}}}} == M.Mod.secs(Mod(k, fs, a, r, ns)) : List<&2, Sc.Sec>}:
  K.heads.eq(Sc.Sec, Con{Sc.Sec{1, Sc.List.of(List.length(&2, It.Ty, Types(k)), It.Tys.bytes(Types(k), Nil{}))}, Con{Sc.Sec{3, Sc.List.of(List.length(&2, F.Fn, fs), It.Nums.bytes(F.Fns.types(fs), Nil{}))}, Con{Sc.Sec{4, Sc.Table.bytes(U32.from_nat(List.length(&2, F.Fn, fs)))}, Con{Sc.Sec{5, Sc.Mem.bytes(U32.from_nat(Rt.Start.pages(~Tune.layout())))}, Con{Sc.Sec{6, Sc.List.of(List.length(&2, List<&2, C.As>, Regs(Md.Regs.start(Tune.layout()))), It.Gls.bytes(Regs(Md.Regs.start(Tune.layout())), Nil{}))}, Con{Sc.Sec{7, Sc.List.of(List.length(&2, It.Xp, Exports(a, r)), It.Xps.bytes(Exports(a, r), Nil{}))}, Con{Sc.Sec{9, Sc.Elem.bytes(M.Upto(List.length(&2, F.Fn, fs), 0n))}, Con{Sc.Sec{10, Sc.List.of(List.length(&2, F.Fn, fs), F.Fns.bytes(fs, Nil{}))}, M.names.secs(Some{Names(ns)})}}}}}}}}, M.Mod.secs(Mod(k, fs, a, r, ns)), {==})

# the sections of the module Mod
def mod.text(+k: Nat, +fs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs()) -> {U321.Put(1, F.Sized(Sc.List.of(List.length(&2, It.Ty, Types(k)), It.Tys.bytes(Types(k), Nil{})), U321.Put(3, F.Sized(Sc.List.of(List.length(&2, F.Fn, fs), It.Nums.bytes(F.Fns.types(fs), Nil{})), Tables(List.length(&2, F.Fn, fs), a, r, U321.Put(10, F.Sized(Sc.List.of(List.length(&2, F.Fn, fs), F.Fns.bytes(fs, Nil{})), Sc.Secs.bytes(M.names.secs(Some{Names(ns)}), Nil{})))))))) == Sc.Secs.bytes(M.Mod.secs(Mod(k, fs, a, r, ns)), Nil{}) : Bs()}:
  %mod.secs(k, fs, a, r, ns) : {U321.Put(1, F.Sized(Sc.List.of(List.length(&2, It.Ty, Types(k)), It.Tys.bytes(Types(k), Nil{})), U321.Put(3, F.Sized(Sc.List.of(List.length(&2, F.Fn, fs), It.Nums.bytes(F.Fns.types(fs), Nil{})), Tables(List.length(&2, F.Fn, fs), a, r, U321.Put(10, F.Sized(Sc.List.of(List.length(&2, F.Fn, fs), F.Fns.bytes(fs, Nil{})), Sc.Secs.bytes(M.names.secs(Some{Names(ns)}), Nil{})))))))) == Sc.Secs.bytes(_, Nil{}) : Bs()}
  %tables.is(List.length(&2, F.Fn, fs), a, r, U321.Put(10, F.Sized(Sc.List.of(List.length(&2, F.Fn, fs), F.Fns.bytes(fs, Nil{})), Sc.Secs.bytes(M.names.secs(Some{Names(ns)}), Nil{})))) : {U321.Put(1, F.Sized(Sc.List.of(List.length(&2, It.Ty, Types(k)), It.Tys.bytes(Types(k), Nil{})), U321.Put(3, F.Sized(Sc.List.of(List.length(&2, F.Fn, fs), It.Nums.bytes(F.Fns.types(fs), Nil{})), _)))) == Sc.Secs.bytes(Con{Sc.Sec{1, Sc.List.of(List.length(&2, It.Ty, Types(k)), It.Tys.bytes(Types(k), Nil{}))}, Con{Sc.Sec{3, Sc.List.of(List.length(&2, F.Fn, fs), It.Nums.bytes(F.Fns.types(fs), Nil{}))}, Con{Sc.Sec{4, Sc.Table.bytes(U32.from_nat(List.length(&2, F.Fn, fs)))}, Con{Sc.Sec{5, Sc.Mem.bytes(U32.from_nat(Rt.Start.pages(~Tune.layout())))}, Con{Sc.Sec{6, Sc.List.of(List.length(&2, List<&2, C.As>, Regs(Md.Regs.start(Tune.layout()))), It.Gls.bytes(Regs(Md.Regs.start(Tune.layout())), Nil{}))}, Con{Sc.Sec{7, Sc.List.of(List.length(&2, It.Xp, Exports(a, r)), It.Xps.bytes(Exports(a, r), Nil{}))}, Con{Sc.Sec{9, Sc.Elem.bytes(M.Upto(List.length(&2, F.Fn, fs), 0n))}, Con{Sc.Sec{10, Sc.List.of(List.length(&2, F.Fn, fs), F.Fns.bytes(fs, Nil{}))}, M.names.secs(Some{Names(ns)})}}}}}}}}, Nil{}) : Bs()}
  Equal.sym(Bs(), Sc.Secs.bytes(Con{Sc.Sec{1, Sc.List.of(List.length(&2, It.Ty, Types(k)), It.Tys.bytes(Types(k), Nil{}))}, Con{Sc.Sec{3, Sc.List.of(List.length(&2, F.Fn, fs), It.Nums.bytes(F.Fns.types(fs), Nil{}))}, Con{Sc.Sec{4, Sc.Table.bytes(U32.from_nat(List.length(&2, F.Fn, fs)))}, Con{Sc.Sec{5, Sc.Mem.bytes(U32.from_nat(Rt.Start.pages(~Tune.layout())))}, Con{Sc.Sec{6, Sc.List.of(List.length(&2, List<&2, C.As>, Regs(Md.Regs.start(Tune.layout()))), It.Gls.bytes(Regs(Md.Regs.start(Tune.layout())), Nil{}))}, Con{Sc.Sec{7, Sc.List.of(List.length(&2, It.Xp, Exports(a, r)), It.Xps.bytes(Exports(a, r), Nil{}))}, Con{Sc.Sec{9, Sc.Elem.bytes(M.Upto(List.length(&2, F.Fn, fs), 0n))}, Con{Sc.Sec{10, Sc.List.of(List.length(&2, F.Fn, fs), F.Fns.bytes(fs, Nil{}))}, M.names.secs(Some{Names(ns)})}}}}}}}}, Nil{}), U321.Put(1, F.Sized(Sc.List.of(List.length(&2, It.Ty, Types(k)), It.Tys.bytes(Types(k), Nil{})), U321.Put(3, F.Sized(Sc.List.of(List.length(&2, F.Fn, fs), It.Nums.bytes(F.Fns.types(fs), Nil{})), U321.Put(4, F.Sized(Sc.Table.bytes(U32.from_nat(List.length(&2, F.Fn, fs))), U321.Put(5, F.Sized(Sc.Mem.bytes(U32.from_nat(Rt.Start.pages(~Tune.layout()))), U321.Put(6, F.Sized(Sc.List.of(List.length(&2, List<&2, C.As>, Regs(Md.Regs.start(Tune.layout()))), It.Gls.bytes(Regs(Md.Regs.start(Tune.layout())), Nil{})), U321.Put(7, F.Sized(Sc.List.of(List.length(&2, It.Xp, Exports(a, r)), It.Xps.bytes(Exports(a, r), Nil{})), U321.Put(9, F.Sized(Sc.Elem.bytes(M.Upto(List.length(&2, F.Fn, fs), 0n)), U321.Put(10, F.Sized(Sc.List.of(List.length(&2, F.Fn, fs), F.Fns.bytes(fs, Nil{})), Sc.Secs.bytes(M.names.secs(Some{Names(ns)}), Nil{}))))))))))))))))),
    secs.one(1, Sc.List.of(List.length(&2, It.Ty, Types(k)), It.Tys.bytes(Types(k), Nil{})), Con{Sc.Sec{3, Sc.List.of(List.length(&2, F.Fn, fs), It.Nums.bytes(F.Fns.types(fs), Nil{}))}, Con{Sc.Sec{4, Sc.Table.bytes(U32.from_nat(List.length(&2, F.Fn, fs)))}, Con{Sc.Sec{5, Sc.Mem.bytes(U32.from_nat(Rt.Start.pages(~Tune.layout())))}, Con{Sc.Sec{6, Sc.List.of(List.length(&2, List<&2, C.As>, Regs(Md.Regs.start(Tune.layout()))), It.Gls.bytes(Regs(Md.Regs.start(Tune.layout())), Nil{}))}, Con{Sc.Sec{7, Sc.List.of(List.length(&2, It.Xp, Exports(a, r)), It.Xps.bytes(Exports(a, r), Nil{}))}, Con{Sc.Sec{9, Sc.Elem.bytes(M.Upto(List.length(&2, F.Fn, fs), 0n))}, Con{Sc.Sec{10, Sc.List.of(List.length(&2, F.Fn, fs), F.Fns.bytes(fs, Nil{}))}, M.names.secs(Some{Names(ns)})}}}}}}}, U321.Put(3, F.Sized(Sc.List.of(List.length(&2, F.Fn, fs), It.Nums.bytes(F.Fns.types(fs), Nil{})), U321.Put(4, F.Sized(Sc.Table.bytes(U32.from_nat(List.length(&2, F.Fn, fs))), U321.Put(5, F.Sized(Sc.Mem.bytes(U32.from_nat(Rt.Start.pages(~Tune.layout()))), U321.Put(6, F.Sized(Sc.List.of(List.length(&2, List<&2, C.As>, Regs(Md.Regs.start(Tune.layout()))), It.Gls.bytes(Regs(Md.Regs.start(Tune.layout())), Nil{})), U321.Put(7, F.Sized(Sc.List.of(List.length(&2, It.Xp, Exports(a, r)), It.Xps.bytes(Exports(a, r), Nil{})), U321.Put(9, F.Sized(Sc.Elem.bytes(M.Upto(List.length(&2, F.Fn, fs), 0n)), U321.Put(10, F.Sized(Sc.List.of(List.length(&2, F.Fn, fs), F.Fns.bytes(fs, Nil{})), Sc.Secs.bytes(M.names.secs(Some{Names(ns)}), Nil{}))))))))))))))), secs.one(3, Sc.List.of(List.length(&2, F.Fn, fs), It.Nums.bytes(F.Fns.types(fs), Nil{})), Con{Sc.Sec{4, Sc.Table.bytes(U32.from_nat(List.length(&2, F.Fn, fs)))}, Con{Sc.Sec{5, Sc.Mem.bytes(U32.from_nat(Rt.Start.pages(~Tune.layout())))}, Con{Sc.Sec{6, Sc.List.of(List.length(&2, List<&2, C.As>, Regs(Md.Regs.start(Tune.layout()))), It.Gls.bytes(Regs(Md.Regs.start(Tune.layout())), Nil{}))}, Con{Sc.Sec{7, Sc.List.of(List.length(&2, It.Xp, Exports(a, r)), It.Xps.bytes(Exports(a, r), Nil{}))}, Con{Sc.Sec{9, Sc.Elem.bytes(M.Upto(List.length(&2, F.Fn, fs), 0n))}, Con{Sc.Sec{10, Sc.List.of(List.length(&2, F.Fn, fs), F.Fns.bytes(fs, Nil{}))}, M.names.secs(Some{Names(ns)})}}}}}}, U321.Put(4, F.Sized(Sc.Table.bytes(U32.from_nat(List.length(&2, F.Fn, fs))), U321.Put(5, F.Sized(Sc.Mem.bytes(U32.from_nat(Rt.Start.pages(~Tune.layout()))), U321.Put(6, F.Sized(Sc.List.of(List.length(&2, List<&2, C.As>, Regs(Md.Regs.start(Tune.layout()))), It.Gls.bytes(Regs(Md.Regs.start(Tune.layout())), Nil{})), U321.Put(7, F.Sized(Sc.List.of(List.length(&2, It.Xp, Exports(a, r)), It.Xps.bytes(Exports(a, r), Nil{})), U321.Put(9, F.Sized(Sc.Elem.bytes(M.Upto(List.length(&2, F.Fn, fs), 0n)), U321.Put(10, F.Sized(Sc.List.of(List.length(&2, F.Fn, fs), F.Fns.bytes(fs, Nil{})), Sc.Secs.bytes(M.names.secs(Some{Names(ns)}), Nil{}))))))))))))), secs.one(4, Sc.Table.bytes(U32.from_nat(List.length(&2, F.Fn, fs))), Con{Sc.Sec{5, Sc.Mem.bytes(U32.from_nat(Rt.Start.pages(~Tune.layout())))}, Con{Sc.Sec{6, Sc.List.of(List.length(&2, List<&2, C.As>, Regs(Md.Regs.start(Tune.layout()))), It.Gls.bytes(Regs(Md.Regs.start(Tune.layout())), Nil{}))}, Con{Sc.Sec{7, Sc.List.of(List.length(&2, It.Xp, Exports(a, r)), It.Xps.bytes(Exports(a, r), Nil{}))}, Con{Sc.Sec{9, Sc.Elem.bytes(M.Upto(List.length(&2, F.Fn, fs), 0n))}, Con{Sc.Sec{10, Sc.List.of(List.length(&2, F.Fn, fs), F.Fns.bytes(fs, Nil{}))}, M.names.secs(Some{Names(ns)})}}}}}, U321.Put(5, F.Sized(Sc.Mem.bytes(U32.from_nat(Rt.Start.pages(~Tune.layout()))), U321.Put(6, F.Sized(Sc.List.of(List.length(&2, List<&2, C.As>, Regs(Md.Regs.start(Tune.layout()))), It.Gls.bytes(Regs(Md.Regs.start(Tune.layout())), Nil{})), U321.Put(7, F.Sized(Sc.List.of(List.length(&2, It.Xp, Exports(a, r)), It.Xps.bytes(Exports(a, r), Nil{})), U321.Put(9, F.Sized(Sc.Elem.bytes(M.Upto(List.length(&2, F.Fn, fs), 0n)), U321.Put(10, F.Sized(Sc.List.of(List.length(&2, F.Fn, fs), F.Fns.bytes(fs, Nil{})), Sc.Secs.bytes(M.names.secs(Some{Names(ns)}), Nil{}))))))))))), secs.one(5, Sc.Mem.bytes(U32.from_nat(Rt.Start.pages(~Tune.layout()))), Con{Sc.Sec{6, Sc.List.of(List.length(&2, List<&2, C.As>, Regs(Md.Regs.start(Tune.layout()))), It.Gls.bytes(Regs(Md.Regs.start(Tune.layout())), Nil{}))}, Con{Sc.Sec{7, Sc.List.of(List.length(&2, It.Xp, Exports(a, r)), It.Xps.bytes(Exports(a, r), Nil{}))}, Con{Sc.Sec{9, Sc.Elem.bytes(M.Upto(List.length(&2, F.Fn, fs), 0n))}, Con{Sc.Sec{10, Sc.List.of(List.length(&2, F.Fn, fs), F.Fns.bytes(fs, Nil{}))}, M.names.secs(Some{Names(ns)})}}}}, U321.Put(6, F.Sized(Sc.List.of(List.length(&2, List<&2, C.As>, Regs(Md.Regs.start(Tune.layout()))), It.Gls.bytes(Regs(Md.Regs.start(Tune.layout())), Nil{})), U321.Put(7, F.Sized(Sc.List.of(List.length(&2, It.Xp, Exports(a, r)), It.Xps.bytes(Exports(a, r), Nil{})), U321.Put(9, F.Sized(Sc.Elem.bytes(M.Upto(List.length(&2, F.Fn, fs), 0n)), U321.Put(10, F.Sized(Sc.List.of(List.length(&2, F.Fn, fs), F.Fns.bytes(fs, Nil{})), Sc.Secs.bytes(M.names.secs(Some{Names(ns)}), Nil{}))))))))), secs.one(6, Sc.List.of(List.length(&2, List<&2, C.As>, Regs(Md.Regs.start(Tune.layout()))), It.Gls.bytes(Regs(Md.Regs.start(Tune.layout())), Nil{})), Con{Sc.Sec{7, Sc.List.of(List.length(&2, It.Xp, Exports(a, r)), It.Xps.bytes(Exports(a, r), Nil{}))}, Con{Sc.Sec{9, Sc.Elem.bytes(M.Upto(List.length(&2, F.Fn, fs), 0n))}, Con{Sc.Sec{10, Sc.List.of(List.length(&2, F.Fn, fs), F.Fns.bytes(fs, Nil{}))}, M.names.secs(Some{Names(ns)})}}}, U321.Put(7, F.Sized(Sc.List.of(List.length(&2, It.Xp, Exports(a, r)), It.Xps.bytes(Exports(a, r), Nil{})), U321.Put(9, F.Sized(Sc.Elem.bytes(M.Upto(List.length(&2, F.Fn, fs), 0n)), U321.Put(10, F.Sized(Sc.List.of(List.length(&2, F.Fn, fs), F.Fns.bytes(fs, Nil{})), Sc.Secs.bytes(M.names.secs(Some{Names(ns)}), Nil{}))))))), secs.one(7, Sc.List.of(List.length(&2, It.Xp, Exports(a, r)), It.Xps.bytes(Exports(a, r), Nil{})), Con{Sc.Sec{9, Sc.Elem.bytes(M.Upto(List.length(&2, F.Fn, fs), 0n))}, Con{Sc.Sec{10, Sc.List.of(List.length(&2, F.Fn, fs), F.Fns.bytes(fs, Nil{}))}, M.names.secs(Some{Names(ns)})}}, U321.Put(9, F.Sized(Sc.Elem.bytes(M.Upto(List.length(&2, F.Fn, fs), 0n)), U321.Put(10, F.Sized(Sc.List.of(List.length(&2, F.Fn, fs), F.Fns.bytes(fs, Nil{})), Sc.Secs.bytes(M.names.secs(Some{Names(ns)}), Nil{}))))), secs.one(9, Sc.Elem.bytes(M.Upto(List.length(&2, F.Fn, fs), 0n)), Con{Sc.Sec{10, Sc.List.of(List.length(&2, F.Fn, fs), F.Fns.bytes(fs, Nil{}))}, M.names.secs(Some{Names(ns)})}, U321.Put(10, F.Sized(Sc.List.of(List.length(&2, F.Fn, fs), F.Fns.bytes(fs, Nil{})), Sc.Secs.bytes(M.names.secs(Some{Names(ns)}), Nil{}))), secs.one(10, Sc.List.of(List.length(&2, F.Fn, fs), F.Fns.bytes(fs, Nil{})), M.names.secs(Some{Names(ns)}), Sc.Secs.bytes(M.names.secs(Some{Names(ns)}), Nil{}), {==})))))))))

def head.eq(+x: Bs(), +y: Bs(), e: {x == y : Bs()}) -> {By.Puts([0, 97, 115, 109, 1, 0, 0, 0], x) == M.Header(y) : Bs()}:
  %e : {By.Puts([0, 97, 115, 109, 1, 0, 0, 0], x) == M.Header(_) : Bs()}
  {==}

def code.is(+n: Nat, +m: Nat, +x: Bs()) -> {By.Put(10, By.Uleb.nat(Nat.add(Ob.Uleb.size(n), m), By.Uleb.nat(n, x))) == Md.Module.code(n, m, x) : Bs()}:
  {==}

def module.is(+t: Nat, +n: Nat, +ts: Bs(), +a: Nat, +r: Nat, +m: Nat, +c: Bs()) ->
  {By.Puts([0, 97, 115, 109, 1, 0, 0, 0], Md.Section(1, Md.Types.content(t), By.Put(3, By.Uleb.nat(Nat.add(Ob.Uleb.size(n), Md.Bytes.size(ts)), By.Uleb.nat(n, List.append(&2, Word(8n), ts, Md.Module.tables(n, a, r, Md.Module.code(n, m, c)))))))) == Md.Module.bytes(t, n, ts, a, r, m, c) : List<&2, Word(8n)>}:
  K.heads.eq(Word(8n), By.Puts([0, 97, 115, 109, 1, 0, 0, 0], Md.Section(1, Md.Types.content(t), By.Put(3, By.Uleb.nat(Nat.add(Ob.Uleb.size(n), Md.Bytes.size(ts)), By.Uleb.nat(n, List.append(&2, Word(8n), ts, Md.Module.tables(n, a, r, Md.Module.code(n, m, c)))))))), Md.Module.bytes(t, n, ts, a, r, m, c), {==})

# the section of the types of the functions, and what comes after it
def funcs.sec(+k: Nat, +fs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs(), +n: Nat, +m: Nat, +en: {n == List.length(&2, F.Fn, fs) : Nat}, +em: {m == F.len(F.Fns.bytes(fs, Nil{})) : Nat}) ->
  {By.Put(3, By.Uleb.nat(Nat.add(Ob.Uleb.size(n), Md.Bytes.size(It.Nums.bytes(F.Fns.types(fs), Nil{}))), By.Uleb.nat(n, List.append(&2, Word(8n), It.Nums.bytes(F.Fns.types(fs), Nil{}), Md.Module.tables(n, a, r, Md.Module.code(n, m, F.Fns.bytes(fs, Md.Names.section(ns)))))))) == U321.Put(3, F.Sized(Sc.List.of(List.length(&2, F.Fn, fs), It.Nums.bytes(F.Fns.types(fs), Nil{})), Tables(List.length(&2, F.Fn, fs), a, r, U321.Put(10, F.Sized(Sc.List.of(List.length(&2, F.Fn, fs), F.Fns.bytes(fs, Nil{})), Sc.Secs.bytes(M.names.secs(Some{Names(ns)}), Nil{})))))) : Bs()}:
  +j = List.length(&2, F.Fn, fs)
  +ts = It.Nums.bytes(F.Fns.types(fs), Nil{})
  +cd = {U321.Put(10, F.Sized(Sc.List.of(List.length(&2, F.Fn, fs), F.Fns.bytes(fs, Nil{})), Sc.Secs.bytes(M.names.secs(Some{Names(ns)}), Nil{}))) : Bs()}
  %app.is(ts, Md.Module.tables(n, a, r, Md.Module.code(n, m, F.Fns.bytes(fs, Md.Names.section(ns))))) : {By.Put(3, By.Uleb.nat(Nat.add(Ob.Uleb.size(n), Md.Bytes.size(ts)), By.Uleb.nat(n, _))) == U321.Put(3, F.Sized(Sc.List.of(j, ts), Tables(j, a, r, cd))) : Bs()}
  %code.is(n, m, F.Fns.bytes(fs, Md.Names.section(ns))) : {By.Put(3, By.Uleb.nat(Nat.add(Ob.Uleb.size(n), Md.Bytes.size(ts)), By.Uleb.nat(n, P.app(ts, Md.Module.tables(n, a, r, _))))) == U321.Put(3, F.Sized(Sc.List.of(j, ts), Tables(j, a, r, cd))) : Bs()}
  %Equal.sym(Nat, n, j, en) : {By.Put(3, By.Uleb.nat(Nat.add(Ob.Uleb.size(_), Md.Bytes.size(ts)), By.Uleb.nat(_, P.app(ts, Md.Module.tables(_, a, r, By.Put(10, By.Uleb.nat(Nat.add(Ob.Uleb.size(n), m), By.Uleb.nat(n, F.Fns.bytes(fs, Md.Names.section(ns)))))))))) == U321.Put(3, F.Sized(Sc.List.of(j, ts), Tables(j, a, r, cd))) : Bs()}
  %Equal.sym(Bs(), Md.Names.section(ns), Sc.Secs.bytes(M.names.secs(Some{Names(ns)}), Nil{}), names(ns)) : {By.Put(3, By.Uleb.nat(Nat.add(Ob.Uleb.size(j), Md.Bytes.size(ts)), By.Uleb.nat(j, P.app(ts, Md.Module.tables(j, a, r, By.Put(10, By.Uleb.nat(Nat.add(Ob.Uleb.size(n), m), By.Uleb.nat(n, F.Fns.bytes(fs, _))))))))) == U321.Put(3, F.Sized(Sc.List.of(j, ts), Tables(j, a, r, cd))) : Bs()}
  %Equal.sym(Bs(), By.Put(10, By.Uleb.nat(Nat.add(Ob.Uleb.size(n), m), By.Uleb.nat(n, F.Fns.bytes(fs, Sc.Secs.bytes(M.names.secs(Some{Names(ns)}), Nil{}))))), cd, code(n, m, fs, Sc.Secs.bytes(M.names.secs(Some{Names(ns)}), Nil{}), en, em)) : {By.Put(3, By.Uleb.nat(Nat.add(Ob.Uleb.size(j), Md.Bytes.size(ts)), By.Uleb.nat(j, P.app(ts, Md.Module.tables(j, a, r, _))))) == U321.Put(3, F.Sized(Sc.List.of(j, ts), Tables(j, a, r, cd))) : Bs()}
  %Equal.sym(Bs(), Md.Module.tables(j, a, r, cd), Tables(j, a, r, cd), tables(j, a, r, cd)) : {By.Put(3, By.Uleb.nat(Nat.add(Ob.Uleb.size(j), Md.Bytes.size(ts)), By.Uleb.nat(j, P.app(ts, _)))) == U321.Put(3, F.Sized(Sc.List.of(j, ts), Tables(j, a, r, cd))) : Bs()}
  funcs(j, ts, Tables(j, a, r, cd))

# n: how many functions there are; m: how many bytes they take
def bytes(+k: Nat, +fs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs(), +n: Nat, +m: Nat, +en: {n == List.length(&2, F.Fn, fs) : Nat}, +em: {m == F.len(F.Fns.bytes(fs, Nil{})) : Nat}) ->
  {Md.Module.bytes(1n+k, n, It.Nums.bytes(F.Fns.types(fs), Nil{}), a, r, m, F.Fns.bytes(fs, Md.Names.section(ns))) == M.Mod.bytes(Mod(k, fs, a, r, ns)) : Bs()}:
  +x = {Md.Section(1, Md.Types.content(1n+k), By.Put(3, By.Uleb.nat(Nat.add(Ob.Uleb.size(n), Md.Bytes.size(It.Nums.bytes(F.Fns.types(fs), Nil{}))), By.Uleb.nat(n, List.append(&2, Word(8n), It.Nums.bytes(F.Fns.types(fs), Nil{}), Md.Module.tables(n, a, r, Md.Module.code(n, m, F.Fns.bytes(fs, Md.Names.section(ns))))))))) : Bs()}
  %module.is(1n+k, n, It.Nums.bytes(F.Fns.types(fs), Nil{}), a, r, m, F.Fns.bytes(fs, Md.Names.section(ns))) : {_ == M.Mod.bytes(Mod(k, fs, a, r, ns)) : Bs()}
  %mod.is(Mod(k, fs, a, r, ns)) : {By.Puts([0, 97, 115, 109, 1, 0, 0, 0], x) == _ : Bs()}
  %mod.text(k, fs, a, r, ns) : {By.Puts([0, 97, 115, 109, 1, 0, 0, 0], x) == M.Header(_) : Bs()}
  head.eq(x, U321.Put(1, F.Sized(Sc.List.of(List.length(&2, It.Ty, Types(k)), It.Tys.bytes(Types(k), Nil{})), U321.Put(3, F.Sized(Sc.List.of(List.length(&2, F.Fn, fs), It.Nums.bytes(F.Fns.types(fs), Nil{})), Tables(List.length(&2, F.Fn, fs), a, r, U321.Put(10, F.Sized(Sc.List.of(List.length(&2, F.Fn, fs), F.Fns.bytes(fs, Nil{})), Sc.Secs.bytes(M.names.secs(Some{Names(ns)}), Nil{})))))))), sec.eq(1, Md.Types.content(1n+k), Sc.List.of(List.length(&2, It.Ty, Types(k)), It.Tys.bytes(Types(k), Nil{})), By.Put(3, By.Uleb.nat(Nat.add(Ob.Uleb.size(n), Md.Bytes.size(It.Nums.bytes(F.Fns.types(fs), Nil{}))), By.Uleb.nat(n, List.append(&2, Word(8n), It.Nums.bytes(F.Fns.types(fs), Nil{}), Md.Module.tables(n, a, r, Md.Module.code(n, m, F.Fns.bytes(fs, Md.Names.section(ns)))))))), U321.Put(3, F.Sized(Sc.List.of(List.length(&2, F.Fn, fs), It.Nums.bytes(F.Fns.types(fs), Nil{})), Tables(List.length(&2, F.Fn, fs), a, r, U321.Put(10, F.Sized(Sc.List.of(List.length(&2, F.Fn, fs), F.Fns.bytes(fs, Nil{})), Sc.Secs.bytes(M.names.secs(Some{Names(ns)}), Nil{})))))), types(k), funcs.sec(k, fs, a, r, ns, n, m, en, em)))
