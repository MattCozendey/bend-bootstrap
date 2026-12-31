# roles: a value of a block, and its fields
# =========================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../Pair/body.bend as B
import ../names.bend as Nm
import ./block_spec.bend as S
import ./block_items.bend as I
import ./block_mean.bend as Me
import ./block_sense.bend as Se
import ./block_state.bend as T

def Vals() -> Data:
  List<&2, Fl.Val>

# Fields
# ------

def News(fs: Vals(), +js: I.Its()) -> I.Its():
  match fs:
    case Nil{}: js
    case Con{f, rest}: Con{I.It.new{S.Entry.val{f}}, News(rest, js)}

# fs without the first i
def Drop(i: Nat, fs: Vals()) -> Vals():
  match i fs:
    case 0n fs0: fs0
    case 1n+_ Nil{}: Nil{}
    case 1n+j Con{_, rest}: Drop(j, rest)

def drop.all(fs: Vals()) -> {Drop(Se.Len(fs), fs) == Nil{} : Vals()}:
  match fs:
    case Nil{}: {==}
    case Con{_, +rest}: drop.all(rest)

# each of fs can go over
def Goes(fs: Vals(), +ks: List<&2, Nm.Name()>) -> Data:
  match fs:
    case Nil{}: Unit
    case Con{+f, rest}: Gc.And({S.Val.goes(f, ks) == True{} : Bool}, Goes(rest, ks))

# the field f is at the place j
def Field(+fs: Vals(), +j: Nat, +u: Bool, +ks: List<&2, Nm.Name()>, +f: Fl.Val) -> Data:
  Gc.And({Drop(j, fs) == Con{f, Drop(1n+j, fs)} : Vals()}, Gc.And({Hp.Tree.at(Se.Trees(fs), j) == Some{Re.Tree.of(f)} : Maybe<&2, Gc.Tree>}, Gc.And(Se.Good(f), I.Cond(u, {S.Val.goes(f, ks) == True{} : Bool}))))

def cond.fst(u: Bool, -a: Data, -d: Data, h: I.Cond(u, Gc.And(a, d))) -> I.Cond(u, a):
  match u h:
    case True{} Tuple{x, _}: x
    case False{} _: Unit{}

def cond.snd(u: Bool, -a: Data, -d: Data, h: I.Cond(u, Gc.And(a, d))) -> I.Cond(u, d):
  match u h:
    case True{} Tuple{_, x}: x
    case False{} _: Unit{}

def cond.and(u: Bool, -a: Data, -d: Data, h: I.Cond(u, a), g: I.Cond(u, d)) -> I.Cond(u, Gc.And(a, d)):
  match u h g:
    case True{} x y: (x, y)
    case False{} _ _: Unit{}

def field.at(fs: Vals(), j: Nat, +u: Bool, +ks: List<&2, Nm.Name()>, lt: Gc.Le(1n+j, Se.Len(fs)), good: Se.Goods(fs), +goes: I.Cond(u, Goes(fs, ks))) -> Hp.Ex(Fl.Val, f => Field(fs, j, u, ks, f)):
  match fs j lt good:
    case Nil{} +j0 no _: K.ff(Hp.Ex(Fl.Val, f => Field(Nil{}, j0, u, ks, f)), no)
    case Con{+f, +rest} 0n _ Tuple{g, _}: (f, ({==}, ({==}, (g, cond.fst(u, {S.Val.goes(f, ks) == True{} : Bool}, Goes(rest, ks), goes)))))
    case Con{+f, +rest} 1n+(+i) l Tuple{_, g}: field.at(rest, i, u, ks, l, g, cond.snd(u, {S.Val.goes(f, ks) == True{} : Bool}, Goes(rest, ks), goes))

# there are no more items with fewer fields
def cnt.drop(fs: Vals(), i: Nat, +js: I.Its()) -> Gc.Le(I.Cnt(News(Drop(i, fs), js)), I.Cnt(News(fs, js))):
  match fs i:
    case Nil{} 0n: K.le.refl(I.Cnt(js))
    case Nil{} 1n+_: K.le.refl(I.Cnt(js))
    case Con{+f, +rest} 0n: K.le.refl(I.Cnt(News(Con{f, rest}, js)))
    case Con{_, +rest} 1n+(+j): K.le.succ(I.Cnt(News(Drop(j, rest), js)), I.Cnt(News(rest, js)), cnt.drop(rest, j, js))

def mean.news(fs: Vals(), +js: I.Its(), +bn: B.Names, +kids: B.Vals(), +g: Me.Got()) -> {T.Mean(News(fs, js), bn, kids, g) == T.Mean(js, bn, kids, Se.Push.all(fs, g)) : Me.Got()}:
  match fs:
    case Nil{}: {==}
    case Con{+f, +rest}: mean.news(rest, js, bn, kids, S.Item.push(B.Item.val{S.Val.sent(f)}, g))

# Counts
# ------

def Sum(fs: Vals()) -> Nat:
  match fs:
    case Nil{}: 0n
    case Con{f, rest}: Nat.add(S.Val.words(S.Val.sent(f), False{}), Sum(rest))

def words.news(fs: Vals(), +js: I.Its()) -> {T.Words(News(fs, js)) == Nat.add(Se.Len(fs), T.Words(js)) : Nat}:
  match fs:
    case Nil{}: {==}
    case Con{_, +rest}: Equal.cong(Nat, Nat, n => 1n+n, T.Words(News(rest, js)), Nat.add(Se.Len(rest), T.Words(js)), words.news(rest, js))

def Four(fs: Vals()) -> Nat:
  match fs:
    case Nil{}: 0n
    case Con{_, rest}: 4n+Four(rest)

def cost.news(fs: Vals(), +js: I.Its()) -> {T.Cost(News(fs, js)) == Nat.add(Four(fs), T.Cost(js)) : Nat}:
  match fs:
    case Nil{}: {==}
    case Con{_, +rest}: Equal.cong(Nat, Nat, n => 4n+n, T.Cost(News(rest, js)), Nat.add(Four(rest), T.Cost(js)), cost.news(rest, js))

def four.is(fs: Vals()) -> {Four(fs) == Nat.mul(4n, Se.Len(fs)) : Nat}:
  match fs:
    case Nil{}: {==}
    case Con{_, +rest}:
      +n = Se.Len(rest)
      Equal.trans(Nat, 4n+Four(rest), 4n+Nat.mul(4n, n), Nat.mul(4n, 1n+n), Equal.cong(Nat, Nat, x => 4n+x, Four(rest), Nat.mul(4n, n), four.is(rest)),
        Li.lineq([n], Li.Ex.add{Li.Ex.k{4n}, Li.Ex.mul{4n, Li.Ex.v{0n}}}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==}))

def need.news(fs: Vals(), +js: I.Its()) -> {T.Need(News(fs, js)) == Nat.add(Sum(fs), T.Need(js)) : Nat}:
  match fs:
    case Nil{}: {==}
    case Con{+f, +rest}:
      +a = S.Val.words(S.Val.sent(f), False{})
      Equal.trans(Nat, Nat.add(a, T.Need(News(rest, js))), Nat.add(a, Nat.add(Sum(rest), T.Need(js))), Nat.add(Nat.add(a, Sum(rest)), T.Need(js)),
        Equal.cong(Nat, Nat, x => Nat.add(a, x), T.Need(News(rest, js)), Nat.add(Sum(rest), T.Need(js)), need.news(rest, js)), Equal.sym(Nat, Nat.add(Nat.add(a, Sum(rest)), T.Need(js)), Nat.add(a, Nat.add(Sum(rest), T.Need(js))), K.add.assoc(a, Sum(rest), T.Need(js))))

# a value has a word at least
def one.word(x: Fl.Val) -> Gc.Le(1n, S.Val.words(x, False{})):
  match x:
    case Fl.Val.lab{_}: {==}
    case Fl.Val.rfl{}: {==}
    case Fl.Val.opq{}: {==}
    case Fl.Val.nat{_}: {==}
    case Fl.Val.u32{_}: {==}
    case Fl.Val.word{_, _}: {==}
    case Fl.Val.odd{_}: {==}
    case Fl.Val.fun{_, _}: {==}
    case Fl.Val.exp{_, _}: {==}
    case Fl.Val.nil{}: {==}
    case Fl.Val.tup{_, +y, +w}: K.le.of_zero(Nat.add(S.Val.words(y, False{}), S.Val.words(w, False{})))
    case Fl.Val.ctor{_, +w}: K.le.of_zero(S.Val.words(w, True{}))
    case Fl.Val.con{+y, +w}: K.le.of_zero(Nat.add(S.Val.words(y, False{}), S.Val.words(w, False{})))

def sum.len(fs: Vals()) -> Gc.Le(Se.Len(fs), Sum(fs)):
  match fs:
    case Nil{}: {==}
    case Con{+f, +rest}: L.le.both(1n, S.Val.words(S.Val.sent(f), False{}), Se.Len(rest), Sum(rest), one.word(S.Val.sent(f)), sum.len(rest))

def it.need(it: I.It) -> Gc.Le(T.It.words(it), T.It.need(it)):
  match it:
    case I.It.new{S.Entry.val{+x}}: one.word(S.Val.sent(x))
    case I.It.new{S.Entry.hole{}}: {==}
    case I.It.new{S.Entry.child{_}}: {==}
    case I.It.new{S.Entry.offer{_, _}}: {==}
    case I.It.old{+x}: K.le.refl(T.Own(x))

def need.words(js: I.Its()) -> Gc.Le(T.Words(js), T.Need(js)):
  match js:
    case Nil{}: {==}
    case Con{+it, +rest}: L.le.both(T.It.words(it), T.It.need(it), T.Words(rest), T.Need(rest), it.need(it), need.words(rest))

# how many more words its row has than one
def Extra(x: Fl.Val) -> Nat:
  match x:
    case Fl.Val.con{_, b}: Bool.pick(Nat, Se.Tail.is_cell(b), 2n, 4n)
    case y: Se.Len(Se.Flds(y))

def pick.eq(b: Bool) -> {1n+Bool.pick(Nat, b, 2n, 4n) == 2n+Bool.pick(Nat, b, 1n, 3n) : Nat}:
  match b:
    case True{}: {==}
    case False{}: {==}

def pick.le(b: Bool) -> Gc.Le(2n, Bool.pick(Nat, b, 2n, 4n)):
  match b:
    case True{}: {==}
    case False{}: {==}

def add.one(+n: Nat) -> {1n+n == Nat.add(n, 1n) : Nat}:
  Equal.sym(Nat, Nat.add(n, 1n), 1n+n, Equal.trans(Nat, Nat.add(n, 1n), 1n+Nat.add(n, 0n), 1n+n, K.add.succ(n, 0n), Equal.cong(Nat, Nat, x => 1n+x, Nat.add(n, 0n), n, K.add.zero(n))))

def extra.eq(x: Fl.Val, cell: Se.Is.cell(x)) -> {1n+Extra(x) == Nat.add(Se.Len(Se.Flds(x)), T.Own(x)) : Nat}:
  match x cell:
    case Fl.Val.tup{_, _, _} _: {==}
    case Fl.Val.con{_, +c} _: pick.eq(Se.Tail.is_cell(c))
    case Fl.Val.ctor{_, Fl.Val.con{_, +c}} _: add.one(1n+Se.Len(Se.List.of(c)))
    case Fl.Val.lab{+k} e: K.ff({1n+Extra(Fl.Val.lab{k}) == Nat.add(Se.Len(Se.Flds(Fl.Val.lab{k})), T.Own(Fl.Val.lab{k})) : Nat}, e)
    case Fl.Val.rfl{} e: K.ff({1n+Extra(Fl.Val.rfl{}) == Nat.add(Se.Len(Se.Flds(Fl.Val.rfl{})), T.Own(Fl.Val.rfl{})) : Nat}, e)
    case Fl.Val.opq{} e: K.ff({1n+Extra(Fl.Val.opq{}) == Nat.add(Se.Len(Se.Flds(Fl.Val.opq{})), T.Own(Fl.Val.opq{})) : Nat}, e)
    case Fl.Val.nat{+n} e: K.ff({1n+Extra(Fl.Val.nat{n}) == Nat.add(Se.Len(Se.Flds(Fl.Val.nat{n})), T.Own(Fl.Val.nat{n})) : Nat}, e)
    case Fl.Val.u32{+u} e: K.ff({1n+Extra(Fl.Val.u32{u}) == Nat.add(Se.Len(Se.Flds(Fl.Val.u32{u})), T.Own(Fl.Val.u32{u})) : Nat}, e)
    case Fl.Val.word{+n, +w} e: K.ff({1n+Extra(Fl.Val.word{n, w}) == Nat.add(Se.Len(Se.Flds(Fl.Val.word{n, w})), T.Own(Fl.Val.word{n, w})) : Nat}, e)
    case Fl.Val.odd{+k} e: K.ff({1n+Extra(Fl.Val.odd{k}) == Nat.add(Se.Len(Se.Flds(Fl.Val.odd{k})), T.Own(Fl.Val.odd{k})) : Nat}, e)
    case Fl.Val.fun{+f, +ws} e: K.ff({1n+Extra(Fl.Val.fun{f, ws}) == Nat.add(Se.Len(Se.Flds(Fl.Val.fun{f, ws})), T.Own(Fl.Val.fun{f, ws})) : Nat}, e)
    case Fl.Val.exp{+f, +ws} e: K.ff({1n+Extra(Fl.Val.exp{f, ws}) == Nat.add(Se.Len(Se.Flds(Fl.Val.exp{f, ws})), T.Own(Fl.Val.exp{f, ws})) : Nat}, e)
    case Fl.Val.nil{} e: K.ff({1n+Extra(Fl.Val.nil{}) == Nat.add(Se.Len(Se.Flds(Fl.Val.nil{})), T.Own(Fl.Val.nil{})) : Nat}, e)
    case Fl.Val.ctor{+j, Fl.Val.lab{+k}} e: K.ff({1n+Extra(Fl.Val.ctor{j, Fl.Val.lab{k}}) == Nat.add(Se.Len(Se.Flds(Fl.Val.ctor{j, Fl.Val.lab{k}})), T.Own(Fl.Val.ctor{j, Fl.Val.lab{k}})) : Nat}, e)
    case Fl.Val.ctor{+j, Fl.Val.rfl{}} e: K.ff({1n+Extra(Fl.Val.ctor{j, Fl.Val.rfl{}}) == Nat.add(Se.Len(Se.Flds(Fl.Val.ctor{j, Fl.Val.rfl{}})), T.Own(Fl.Val.ctor{j, Fl.Val.rfl{}})) : Nat}, e)
    case Fl.Val.ctor{+j, Fl.Val.opq{}} e: K.ff({1n+Extra(Fl.Val.ctor{j, Fl.Val.opq{}}) == Nat.add(Se.Len(Se.Flds(Fl.Val.ctor{j, Fl.Val.opq{}})), T.Own(Fl.Val.ctor{j, Fl.Val.opq{}})) : Nat}, e)
    case Fl.Val.ctor{+j, Fl.Val.tup{+q, +x, +y}} e: K.ff({1n+Extra(Fl.Val.ctor{j, Fl.Val.tup{q, x, y}}) == Nat.add(Se.Len(Se.Flds(Fl.Val.ctor{j, Fl.Val.tup{q, x, y}})), T.Own(Fl.Val.ctor{j, Fl.Val.tup{q, x, y}})) : Nat}, e)
    case Fl.Val.ctor{+j, Fl.Val.ctor{+k, +ws}} e: K.ff({1n+Extra(Fl.Val.ctor{j, Fl.Val.ctor{k, ws}}) == Nat.add(Se.Len(Se.Flds(Fl.Val.ctor{j, Fl.Val.ctor{k, ws}})), T.Own(Fl.Val.ctor{j, Fl.Val.ctor{k, ws}})) : Nat}, e)
    case Fl.Val.ctor{+j, Fl.Val.nat{+n}} e: K.ff({1n+Extra(Fl.Val.ctor{j, Fl.Val.nat{n}}) == Nat.add(Se.Len(Se.Flds(Fl.Val.ctor{j, Fl.Val.nat{n}})), T.Own(Fl.Val.ctor{j, Fl.Val.nat{n}})) : Nat}, e)
    case Fl.Val.ctor{+j, Fl.Val.u32{+u}} e: K.ff({1n+Extra(Fl.Val.ctor{j, Fl.Val.u32{u}}) == Nat.add(Se.Len(Se.Flds(Fl.Val.ctor{j, Fl.Val.u32{u}})), T.Own(Fl.Val.ctor{j, Fl.Val.u32{u}})) : Nat}, e)
    case Fl.Val.ctor{+j, Fl.Val.word{+n, +w}} e: K.ff({1n+Extra(Fl.Val.ctor{j, Fl.Val.word{n, w}}) == Nat.add(Se.Len(Se.Flds(Fl.Val.ctor{j, Fl.Val.word{n, w}})), T.Own(Fl.Val.ctor{j, Fl.Val.word{n, w}})) : Nat}, e)
    case Fl.Val.ctor{+j, Fl.Val.odd{+k}} e: K.ff({1n+Extra(Fl.Val.ctor{j, Fl.Val.odd{k}}) == Nat.add(Se.Len(Se.Flds(Fl.Val.ctor{j, Fl.Val.odd{k}})), T.Own(Fl.Val.ctor{j, Fl.Val.odd{k}})) : Nat}, e)
    case Fl.Val.ctor{+j, Fl.Val.fun{+f, +ws}} e: K.ff({1n+Extra(Fl.Val.ctor{j, Fl.Val.fun{f, ws}}) == Nat.add(Se.Len(Se.Flds(Fl.Val.ctor{j, Fl.Val.fun{f, ws}})), T.Own(Fl.Val.ctor{j, Fl.Val.fun{f, ws}})) : Nat}, e)
    case Fl.Val.ctor{+j, Fl.Val.exp{+f, +ws}} e: K.ff({1n+Extra(Fl.Val.ctor{j, Fl.Val.exp{f, ws}}) == Nat.add(Se.Len(Se.Flds(Fl.Val.ctor{j, Fl.Val.exp{f, ws}})), T.Own(Fl.Val.ctor{j, Fl.Val.exp{f, ws}})) : Nat}, e)
    case Fl.Val.ctor{+j, Fl.Val.nil{}} e: K.ff({1n+Extra(Fl.Val.ctor{j, Fl.Val.nil{}}) == Nat.add(Se.Len(Se.Flds(Fl.Val.ctor{j, Fl.Val.nil{}})), T.Own(Fl.Val.ctor{j, Fl.Val.nil{}})) : Nat}, e)

def extra.len(x: Fl.Val, cell: Se.Is.cell(x)) -> Gc.Le(Se.Len(Se.Flds(x)), Extra(x)):
  match x cell:
    case Fl.Val.tup{_, _, _} _: {==}
    case Fl.Val.con{_, +c} _: pick.le(Se.Tail.is_cell(c))
    case Fl.Val.ctor{_, Fl.Val.con{_, +c}} _: K.le.refl(1n+Se.Len(Se.List.of(c)))
    case Fl.Val.lab{+k} e: K.ff(Gc.Le(Se.Len(Se.Flds(Fl.Val.lab{k})), Extra(Fl.Val.lab{k})), e)
    case Fl.Val.rfl{} e: K.ff(Gc.Le(Se.Len(Se.Flds(Fl.Val.rfl{})), Extra(Fl.Val.rfl{})), e)
    case Fl.Val.opq{} e: K.ff(Gc.Le(Se.Len(Se.Flds(Fl.Val.opq{})), Extra(Fl.Val.opq{})), e)
    case Fl.Val.nat{+n} e: K.ff(Gc.Le(Se.Len(Se.Flds(Fl.Val.nat{n})), Extra(Fl.Val.nat{n})), e)
    case Fl.Val.u32{+u} e: K.ff(Gc.Le(Se.Len(Se.Flds(Fl.Val.u32{u})), Extra(Fl.Val.u32{u})), e)
    case Fl.Val.word{+n, +w} e: K.ff(Gc.Le(Se.Len(Se.Flds(Fl.Val.word{n, w})), Extra(Fl.Val.word{n, w})), e)
    case Fl.Val.odd{+k} e: K.ff(Gc.Le(Se.Len(Se.Flds(Fl.Val.odd{k})), Extra(Fl.Val.odd{k})), e)
    case Fl.Val.fun{+f, +ws} e: K.ff(Gc.Le(Se.Len(Se.Flds(Fl.Val.fun{f, ws})), Extra(Fl.Val.fun{f, ws})), e)
    case Fl.Val.exp{+f, +ws} e: K.ff(Gc.Le(Se.Len(Se.Flds(Fl.Val.exp{f, ws})), Extra(Fl.Val.exp{f, ws})), e)
    case Fl.Val.nil{} e: K.ff(Gc.Le(Se.Len(Se.Flds(Fl.Val.nil{})), Extra(Fl.Val.nil{})), e)
    case Fl.Val.ctor{+j, Fl.Val.lab{+k}} e: K.ff(Gc.Le(Se.Len(Se.Flds(Fl.Val.ctor{j, Fl.Val.lab{k}})), Extra(Fl.Val.ctor{j, Fl.Val.lab{k}})), e)
    case Fl.Val.ctor{+j, Fl.Val.rfl{}} e: K.ff(Gc.Le(Se.Len(Se.Flds(Fl.Val.ctor{j, Fl.Val.rfl{}})), Extra(Fl.Val.ctor{j, Fl.Val.rfl{}})), e)
    case Fl.Val.ctor{+j, Fl.Val.opq{}} e: K.ff(Gc.Le(Se.Len(Se.Flds(Fl.Val.ctor{j, Fl.Val.opq{}})), Extra(Fl.Val.ctor{j, Fl.Val.opq{}})), e)
    case Fl.Val.ctor{+j, Fl.Val.tup{+q, +x, +y}} e: K.ff(Gc.Le(Se.Len(Se.Flds(Fl.Val.ctor{j, Fl.Val.tup{q, x, y}})), Extra(Fl.Val.ctor{j, Fl.Val.tup{q, x, y}})), e)
    case Fl.Val.ctor{+j, Fl.Val.ctor{+k, +ws}} e: K.ff(Gc.Le(Se.Len(Se.Flds(Fl.Val.ctor{j, Fl.Val.ctor{k, ws}})), Extra(Fl.Val.ctor{j, Fl.Val.ctor{k, ws}})), e)
    case Fl.Val.ctor{+j, Fl.Val.nat{+n}} e: K.ff(Gc.Le(Se.Len(Se.Flds(Fl.Val.ctor{j, Fl.Val.nat{n}})), Extra(Fl.Val.ctor{j, Fl.Val.nat{n}})), e)
    case Fl.Val.ctor{+j, Fl.Val.u32{+u}} e: K.ff(Gc.Le(Se.Len(Se.Flds(Fl.Val.ctor{j, Fl.Val.u32{u}})), Extra(Fl.Val.ctor{j, Fl.Val.u32{u}})), e)
    case Fl.Val.ctor{+j, Fl.Val.word{+n, +w}} e: K.ff(Gc.Le(Se.Len(Se.Flds(Fl.Val.ctor{j, Fl.Val.word{n, w}})), Extra(Fl.Val.ctor{j, Fl.Val.word{n, w}})), e)
    case Fl.Val.ctor{+j, Fl.Val.odd{+k}} e: K.ff(Gc.Le(Se.Len(Se.Flds(Fl.Val.ctor{j, Fl.Val.odd{k}})), Extra(Fl.Val.ctor{j, Fl.Val.odd{k}})), e)
    case Fl.Val.ctor{+j, Fl.Val.fun{+f, +ws}} e: K.ff(Gc.Le(Se.Len(Se.Flds(Fl.Val.ctor{j, Fl.Val.fun{f, ws}})), Extra(Fl.Val.ctor{j, Fl.Val.fun{f, ws}})), e)
    case Fl.Val.ctor{+j, Fl.Val.exp{+f, +ws}} e: K.ff(Gc.Le(Se.Len(Se.Flds(Fl.Val.ctor{j, Fl.Val.exp{f, ws}})), Extra(Fl.Val.ctor{j, Fl.Val.exp{f, ws}})), e)
    case Fl.Val.ctor{+j, Fl.Val.nil{}} e: K.ff(Gc.Le(Se.Len(Se.Flds(Fl.Val.ctor{j, Fl.Val.nil{}})), Extra(Fl.Val.ctor{j, Fl.Val.nil{}})), e)

# FACT: the words that x needs are its own, and those of its fields
def ctor.sum(vs: Fl.Val, h: Se.Fields.good(vs)) -> {S.Val.words(vs, True{}) == Sum(Se.List.of(vs)) : Nat}:
  match vs h:
    case Fl.Val.nil{} _: {==}
    case Fl.Val.con{+a, +c} +e:
      +t = Se.term.same(a, Se.and.a(Fl.Val.is_term(a), Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(c, Re.Place.fields{}), e))
      +g = Se.and.c(Fl.Val.is_term(a), Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(c, Re.Place.fields{}), e)
      %Equal.sym(Fl.Val, S.Val.sent(a), a, t) : {Nat.add(S.Val.words(a, False{}), S.Val.words(c, True{})) == Nat.add(S.Val.words(_, False{}), Sum(Se.List.of(c))) : Nat}
      Equal.cong(Nat, Nat, x => Nat.add(S.Val.words(a, False{}), x), S.Val.words(c, True{}), Sum(Se.List.of(c)), ctor.sum(c, g))
    case Fl.Val.lab{+k} e: K.ff({S.Val.words(Fl.Val.lab{k}, True{}) == Sum(Se.List.of(Fl.Val.lab{k})) : Nat}, e)
    case Fl.Val.rfl{} e: K.ff({S.Val.words(Fl.Val.rfl{}, True{}) == Sum(Se.List.of(Fl.Val.rfl{})) : Nat}, e)
    case Fl.Val.opq{} e: K.ff({S.Val.words(Fl.Val.opq{}, True{}) == Sum(Se.List.of(Fl.Val.opq{})) : Nat}, e)
    case Fl.Val.tup{+q, +x, +y} e: K.ff({S.Val.words(Fl.Val.tup{q, x, y}, True{}) == Sum(Se.List.of(Fl.Val.tup{q, x, y})) : Nat}, e)
    case Fl.Val.ctor{+k, +ws} e: K.ff({S.Val.words(Fl.Val.ctor{k, ws}, True{}) == Sum(Se.List.of(Fl.Val.ctor{k, ws})) : Nat}, e)
    case Fl.Val.nat{+n} e: K.ff({S.Val.words(Fl.Val.nat{n}, True{}) == Sum(Se.List.of(Fl.Val.nat{n})) : Nat}, e)
    case Fl.Val.u32{+u} e: K.ff({S.Val.words(Fl.Val.u32{u}, True{}) == Sum(Se.List.of(Fl.Val.u32{u})) : Nat}, e)
    case Fl.Val.word{+n, +w} e: K.ff({S.Val.words(Fl.Val.word{n, w}, True{}) == Sum(Se.List.of(Fl.Val.word{n, w})) : Nat}, e)
    case Fl.Val.odd{+k} e: K.ff({S.Val.words(Fl.Val.odd{k}, True{}) == Sum(Se.List.of(Fl.Val.odd{k})) : Nat}, e)
    case Fl.Val.fun{+f, +ws} e: K.ff({S.Val.words(Fl.Val.fun{f, ws}, True{}) == Sum(Se.List.of(Fl.Val.fun{f, ws})) : Nat}, e)
    case Fl.Val.exp{+f, +ws} e: K.ff({S.Val.words(Fl.Val.exp{f, ws}, True{}) == Sum(Se.List.of(Fl.Val.exp{f, ws})) : Nat}, e)

def two.sum(+x: Nat, +y: Nat) -> {1n+Nat.add(x, y) == 1n+Nat.add(x, Nat.add(y, 0n)) : Nat}:
  %Equal.sym(Nat, Nat.add(y, 0n), y, K.add.zero(y)) : {1n+Nat.add(x, y) == 1n+Nat.add(x, _) : Nat}
  {==}

def end.sum(+x: Nat, +y: Nat) -> {1n+Nat.add(x, 1n+Nat.add(y, 1n)) == 3n+Nat.add(x, Nat.add(y, 0n)) : Nat}:
  L.ring([x, y], L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.C{1n}, L.P{L.V{1n}, L.C{1n}}}}}, L.P{L.C{3n}, L.P{L.V{0n}, L.P{L.V{1n}, L.C{0n}}}}, {==}, {==})

def cell.any(+a: Fl.Val, c: Fl.Val, h: Se.Is.cell(Fl.Val.con{a, c})) -> {I.Val.is_cell(Fl.Val.con{Fl.Val.rfl{}, c}) == True{} : Bool}:
  match c h:
    case Fl.Val.lab{_} _: {==}
    case Fl.Val.rfl{} _: {==}
    case Fl.Val.opq{} _: {==}
    case Fl.Val.tup{_, _, _} _: {==}
    case Fl.Val.ctor{_, _} _: {==}
    case Fl.Val.nat{_} _: {==}
    case Fl.Val.u32{_} _: {==}
    case Fl.Val.word{_, _} _: {==}
    case Fl.Val.odd{_} _: {==}
    case Fl.Val.fun{_, _} _: {==}
    case Fl.Val.exp{_, _} _: {==}
    case Fl.Val.con{_, _} _: {==}
    case Fl.Val.nil{} e: e

def con.sum(+x: Nat, c: Fl.Val, good: Se.Good(c), cell: {I.Val.is_cell(Fl.Val.con{Fl.Val.rfl{}, c}) == True{} : Bool}) ->
  {1n+Nat.add(x, S.Val.words(S.Tail.sent(c), False{})) == Nat.add(Bool.pick(Nat, Se.Tail.is_cell(c), 1n, 3n), Nat.add(x, Nat.add(S.Val.words(S.Val.sent(Se.Tail.val(c)), False{}), 0n))) : Nat}:
  match c good cell:
    case Fl.Val.lab{+k} _ _: end.sum(x, S.Val.words(Fl.Val.lab{k}, False{}))
    case Fl.Val.rfl{} _ _: end.sum(x, S.Val.words(Fl.Val.rfl{}, False{}))
    case Fl.Val.opq{} _ _: end.sum(x, S.Val.words(Fl.Val.opq{}, False{}))
    case Fl.Val.tup{+q, +x1, +y} _ _: end.sum(x, S.Val.words(Fl.Val.tup{q, x1, y}, False{}))
    case Fl.Val.ctor{+k, +ws} _ _: end.sum(x, S.Val.words(Fl.Val.ctor{k, ws}, False{}))
    case Fl.Val.nat{+n} _ _: end.sum(x, S.Val.words(Fl.Val.nat{n}, False{}))
    case Fl.Val.u32{+u} _ _: end.sum(x, S.Val.words(Fl.Val.u32{u}, False{}))
    case Fl.Val.word{+n, +w} _ _: end.sum(x, S.Val.words(Fl.Val.word{n, w}, False{}))
    case Fl.Val.odd{+k} _ _: end.sum(x, S.Val.words(Fl.Val.odd{k}, False{}))
    case Fl.Val.fun{+f, +ws} _ _: end.sum(x, S.Val.words(Fl.Val.fun{f, ws}, False{}))
    case Fl.Val.exp{+f, +ws} _ _: end.sum(x, S.Val.words(Fl.Val.exp{f, ws}, False{}))
    case Fl.Val.nil{} _ e: K.ff({1n+Nat.add(x, S.Val.words(S.Tail.sent(Fl.Val.nil{}), False{})) == Nat.add(Bool.pick(Nat, Se.Tail.is_cell(Fl.Val.nil{}), 1n, 3n), Nat.add(x, Nat.add(S.Val.words(S.Val.sent(Se.Tail.val(Fl.Val.nil{})), False{}), 0n))) : Nat}, e)
    case Fl.Val.con{+d, Fl.Val.nil{}} g _:
      %Equal.sym(Fl.Val, S.Val.sent(d), d, Se.term.same(d, Se.and.a(Fl.Val.is_term(d), Re.Val.is_good(d, Re.Place.value{}), True{}, g))) : {1n+Nat.add(x, 1n+Nat.add(S.Val.words(d, False{}), 1n)) == 3n+Nat.add(x, Nat.add(S.Val.words(_, False{}), 0n)) : Nat}
      end.sum(x, S.Val.words(d, False{}))
    case Fl.Val.con{+d, Fl.Val.lab{+k}} _ _: two.sum(x, S.Val.words(S.Val.sent(Fl.Val.con{d, Fl.Val.lab{k}}), False{}))
    case Fl.Val.con{+d, Fl.Val.rfl{}} _ _: two.sum(x, S.Val.words(S.Val.sent(Fl.Val.con{d, Fl.Val.rfl{}}), False{}))
    case Fl.Val.con{+d, Fl.Val.opq{}} _ _: two.sum(x, S.Val.words(S.Val.sent(Fl.Val.con{d, Fl.Val.opq{}}), False{}))
    case Fl.Val.con{+d, Fl.Val.tup{+q, +x1, +y}} _ _: two.sum(x, S.Val.words(S.Val.sent(Fl.Val.con{d, Fl.Val.tup{q, x1, y}}), False{}))
    case Fl.Val.con{+d, Fl.Val.ctor{+k, +ws}} _ _: two.sum(x, S.Val.words(S.Val.sent(Fl.Val.con{d, Fl.Val.ctor{k, ws}}), False{}))
    case Fl.Val.con{+d, Fl.Val.nat{+n}} _ _: two.sum(x, S.Val.words(S.Val.sent(Fl.Val.con{d, Fl.Val.nat{n}}), False{}))
    case Fl.Val.con{+d, Fl.Val.u32{+u}} _ _: two.sum(x, S.Val.words(S.Val.sent(Fl.Val.con{d, Fl.Val.u32{u}}), False{}))
    case Fl.Val.con{+d, Fl.Val.word{+n, +w}} _ _: two.sum(x, S.Val.words(S.Val.sent(Fl.Val.con{d, Fl.Val.word{n, w}}), False{}))
    case Fl.Val.con{+d, Fl.Val.odd{+k}} _ _: two.sum(x, S.Val.words(S.Val.sent(Fl.Val.con{d, Fl.Val.odd{k}}), False{}))
    case Fl.Val.con{+d, Fl.Val.fun{+f, +ws}} _ _: two.sum(x, S.Val.words(S.Val.sent(Fl.Val.con{d, Fl.Val.fun{f, ws}}), False{}))
    case Fl.Val.con{+d, Fl.Val.exp{+f, +ws}} _ _: two.sum(x, S.Val.words(S.Val.sent(Fl.Val.con{d, Fl.Val.exp{f, ws}}), False{}))
    case Fl.Val.con{+d, Fl.Val.con{+d1, +d2}} _ _: two.sum(x, S.Val.words(S.Val.sent(Fl.Val.con{d, Fl.Val.con{d1, d2}}), False{}))

def need.is(x: Fl.Val, good: Se.Good(x), cell: Se.Is.cell(x)) -> {S.Val.words(S.Val.sent(x), False{}) == Nat.add(T.Own(x), Sum(Se.Flds(x))) : Nat}:
  match x good cell:
    case Fl.Val.tup{+q, +a, +c} +e _:
      +ga = Se.term.same(a, K.and.l(Fl.Val.is_term(a), Fl.Val.is_term(c), Se.and.a(Fl.Val.is_term(a) && Fl.Val.is_term(c), Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(c, Re.Place.value{}), e)))
      +gc = Se.term.same(c, K.and.r(Fl.Val.is_term(a), Fl.Val.is_term(c), Se.and.a(Fl.Val.is_term(a) && Fl.Val.is_term(c), Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(c, Re.Place.value{}), e)))
      %Equal.sym(Fl.Val, S.Val.sent(a), a, ga) : {1n+Nat.add(S.Val.words(a, False{}), S.Val.words(c, False{})) == 1n+Nat.add(S.Val.words(_, False{}), Nat.add(S.Val.words(S.Val.sent(c), False{}), 0n)) : Nat}
      %Equal.sym(Fl.Val, S.Val.sent(c), c, gc) : {1n+Nat.add(S.Val.words(a, False{}), S.Val.words(c, False{})) == 1n+Nat.add(S.Val.words(a, False{}), Nat.add(S.Val.words(_, False{}), 0n)) : Nat}
      two.sum(S.Val.words(a, False{}), S.Val.words(c, False{}))
    case Fl.Val.con{+a, +c} +e +k:
      +ga = Se.term.same(a, Se.and.a(Fl.Val.is_term(a), Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(c, Re.Place.value{}), e))
      +gc = Se.and.c(Fl.Val.is_term(a), Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(c, Re.Place.value{}), e)
      %Equal.sym(Fl.Val, S.Val.sent(Fl.Val.con{a, c}), Fl.Val.con{a, S.Tail.sent(c)}, Se.con.sent(a, c, k)) : {S.Val.words(_, False{}) == Nat.add(T.Own(Fl.Val.con{a, c}), Sum(Se.Flds(Fl.Val.con{a, c}))) : Nat}
      %Equal.sym(Fl.Val, S.Val.sent(a), a, ga) : {1n+Nat.add(S.Val.words(a, False{}), S.Val.words(S.Tail.sent(c), False{})) == Nat.add(Bool.pick(Nat, Se.Tail.is_cell(c), 1n, 3n), Nat.add(S.Val.words(_, False{}), Nat.add(S.Val.words(S.Val.sent(Se.Tail.val(c)), False{}), 0n))) : Nat}
      con.sum(S.Val.words(a, False{}), c, gc, cell.any(a, c, k))
    case Fl.Val.ctor{+k, Fl.Val.con{+a, +c}} e _:
      +vs = {Fl.Val.con{a, c} : Fl.Val}
      Equal.cong(Nat, Nat, x => 1n+x, S.Val.words(vs, True{}), Sum(Se.List.of(vs)), ctor.sum(vs, K.and.r(Nat.is_lt(Fl.Val.length(vs), 16n), Re.Val.is_good(vs, Re.Place.fields{}), e)))
    case Fl.Val.lab{+k} _ e: K.ff({S.Val.words(S.Val.sent(Fl.Val.lab{k}), False{}) == Nat.add(T.Own(Fl.Val.lab{k}), Sum(Se.Flds(Fl.Val.lab{k}))) : Nat}, e)
    case Fl.Val.rfl{} _ e: K.ff({S.Val.words(S.Val.sent(Fl.Val.rfl{}), False{}) == Nat.add(T.Own(Fl.Val.rfl{}), Sum(Se.Flds(Fl.Val.rfl{}))) : Nat}, e)
    case Fl.Val.opq{} _ e: K.ff({S.Val.words(S.Val.sent(Fl.Val.opq{}), False{}) == Nat.add(T.Own(Fl.Val.opq{}), Sum(Se.Flds(Fl.Val.opq{}))) : Nat}, e)
    case Fl.Val.nat{+n} _ e: K.ff({S.Val.words(S.Val.sent(Fl.Val.nat{n}), False{}) == Nat.add(T.Own(Fl.Val.nat{n}), Sum(Se.Flds(Fl.Val.nat{n}))) : Nat}, e)
    case Fl.Val.u32{+u} _ e: K.ff({S.Val.words(S.Val.sent(Fl.Val.u32{u}), False{}) == Nat.add(T.Own(Fl.Val.u32{u}), Sum(Se.Flds(Fl.Val.u32{u}))) : Nat}, e)
    case Fl.Val.word{+n, +w} _ e: K.ff({S.Val.words(S.Val.sent(Fl.Val.word{n, w}), False{}) == Nat.add(T.Own(Fl.Val.word{n, w}), Sum(Se.Flds(Fl.Val.word{n, w}))) : Nat}, e)
    case Fl.Val.odd{+k} _ e: K.ff({S.Val.words(S.Val.sent(Fl.Val.odd{k}), False{}) == Nat.add(T.Own(Fl.Val.odd{k}), Sum(Se.Flds(Fl.Val.odd{k}))) : Nat}, e)
    case Fl.Val.fun{+f, +ws} _ e: K.ff({S.Val.words(S.Val.sent(Fl.Val.fun{f, ws}), False{}) == Nat.add(T.Own(Fl.Val.fun{f, ws}), Sum(Se.Flds(Fl.Val.fun{f, ws}))) : Nat}, e)
    case Fl.Val.exp{+f, +ws} _ e: K.ff({S.Val.words(S.Val.sent(Fl.Val.exp{f, ws}), False{}) == Nat.add(T.Own(Fl.Val.exp{f, ws}), Sum(Se.Flds(Fl.Val.exp{f, ws}))) : Nat}, e)
    case Fl.Val.nil{} _ e: K.ff({S.Val.words(S.Val.sent(Fl.Val.nil{}), False{}) == Nat.add(T.Own(Fl.Val.nil{}), Sum(Se.Flds(Fl.Val.nil{}))) : Nat}, e)
    case Fl.Val.ctor{+j, Fl.Val.lab{+k}} _ e: K.ff({S.Val.words(S.Val.sent(Fl.Val.ctor{j, Fl.Val.lab{k}}), False{}) == Nat.add(T.Own(Fl.Val.ctor{j, Fl.Val.lab{k}}), Sum(Se.Flds(Fl.Val.ctor{j, Fl.Val.lab{k}}))) : Nat}, e)
    case Fl.Val.ctor{+j, Fl.Val.rfl{}} _ e: K.ff({S.Val.words(S.Val.sent(Fl.Val.ctor{j, Fl.Val.rfl{}}), False{}) == Nat.add(T.Own(Fl.Val.ctor{j, Fl.Val.rfl{}}), Sum(Se.Flds(Fl.Val.ctor{j, Fl.Val.rfl{}}))) : Nat}, e)
    case Fl.Val.ctor{+j, Fl.Val.opq{}} _ e: K.ff({S.Val.words(S.Val.sent(Fl.Val.ctor{j, Fl.Val.opq{}}), False{}) == Nat.add(T.Own(Fl.Val.ctor{j, Fl.Val.opq{}}), Sum(Se.Flds(Fl.Val.ctor{j, Fl.Val.opq{}}))) : Nat}, e)
    case Fl.Val.ctor{+j, Fl.Val.tup{+q, +x, +y}} _ e: K.ff({S.Val.words(S.Val.sent(Fl.Val.ctor{j, Fl.Val.tup{q, x, y}}), False{}) == Nat.add(T.Own(Fl.Val.ctor{j, Fl.Val.tup{q, x, y}}), Sum(Se.Flds(Fl.Val.ctor{j, Fl.Val.tup{q, x, y}}))) : Nat}, e)
    case Fl.Val.ctor{+j, Fl.Val.ctor{+k, +ws}} _ e: K.ff({S.Val.words(S.Val.sent(Fl.Val.ctor{j, Fl.Val.ctor{k, ws}}), False{}) == Nat.add(T.Own(Fl.Val.ctor{j, Fl.Val.ctor{k, ws}}), Sum(Se.Flds(Fl.Val.ctor{j, Fl.Val.ctor{k, ws}}))) : Nat}, e)
    case Fl.Val.ctor{+j, Fl.Val.nat{+n}} _ e: K.ff({S.Val.words(S.Val.sent(Fl.Val.ctor{j, Fl.Val.nat{n}}), False{}) == Nat.add(T.Own(Fl.Val.ctor{j, Fl.Val.nat{n}}), Sum(Se.Flds(Fl.Val.ctor{j, Fl.Val.nat{n}}))) : Nat}, e)
    case Fl.Val.ctor{+j, Fl.Val.u32{+u}} _ e: K.ff({S.Val.words(S.Val.sent(Fl.Val.ctor{j, Fl.Val.u32{u}}), False{}) == Nat.add(T.Own(Fl.Val.ctor{j, Fl.Val.u32{u}}), Sum(Se.Flds(Fl.Val.ctor{j, Fl.Val.u32{u}}))) : Nat}, e)
    case Fl.Val.ctor{+j, Fl.Val.word{+n, +w}} _ e: K.ff({S.Val.words(S.Val.sent(Fl.Val.ctor{j, Fl.Val.word{n, w}}), False{}) == Nat.add(T.Own(Fl.Val.ctor{j, Fl.Val.word{n, w}}), Sum(Se.Flds(Fl.Val.ctor{j, Fl.Val.word{n, w}}))) : Nat}, e)
    case Fl.Val.ctor{+j, Fl.Val.odd{+k}} _ e: K.ff({S.Val.words(S.Val.sent(Fl.Val.ctor{j, Fl.Val.odd{k}}), False{}) == Nat.add(T.Own(Fl.Val.ctor{j, Fl.Val.odd{k}}), Sum(Se.Flds(Fl.Val.ctor{j, Fl.Val.odd{k}}))) : Nat}, e)
    case Fl.Val.ctor{+j, Fl.Val.fun{+f, +ws}} _ e: K.ff({S.Val.words(S.Val.sent(Fl.Val.ctor{j, Fl.Val.fun{f, ws}}), False{}) == Nat.add(T.Own(Fl.Val.ctor{j, Fl.Val.fun{f, ws}}), Sum(Se.Flds(Fl.Val.ctor{j, Fl.Val.fun{f, ws}}))) : Nat}, e)
    case Fl.Val.ctor{+j, Fl.Val.exp{+f, +ws}} _ e: K.ff({S.Val.words(S.Val.sent(Fl.Val.ctor{j, Fl.Val.exp{f, ws}}), False{}) == Nat.add(T.Own(Fl.Val.ctor{j, Fl.Val.exp{f, ws}}), Sum(Se.Flds(Fl.Val.ctor{j, Fl.Val.exp{f, ws}}))) : Nat}, e)
    case Fl.Val.ctor{+j, Fl.Val.nil{}} _ e: K.ff({S.Val.words(S.Val.sent(Fl.Val.ctor{j, Fl.Val.nil{}}), False{}) == Nat.add(T.Own(Fl.Val.ctor{j, Fl.Val.nil{}}), Sum(Se.Flds(Fl.Val.ctor{j, Fl.Val.nil{}}))) : Nat}, e)

# What goes over
# --------------

def ctor.goes(vs: Fl.Val, +ks: List<&2, Nm.Name()>, h: {S.Val.goes(vs, ks) == True{} : Bool}) -> Goes(Se.List.of(vs), ks):
  match vs h:
    case Fl.Val.con{+a, +c} +e: (K.and.l(S.Val.goes(a, ks), S.Val.goes(c, ks), e), ctor.goes(c, ks, K.and.r(S.Val.goes(a, ks), S.Val.goes(c, ks), e)))
    case Fl.Val.lab{_} _: Unit{}
    case Fl.Val.rfl{} _: Unit{}
    case Fl.Val.opq{} _: Unit{}
    case Fl.Val.tup{_, _, _} _: Unit{}
    case Fl.Val.ctor{_, _} _: Unit{}
    case Fl.Val.nat{_} _: Unit{}
    case Fl.Val.u32{_} _: Unit{}
    case Fl.Val.word{_, _} _: Unit{}
    case Fl.Val.odd{_} _: Unit{}
    case Fl.Val.fun{_, _} _: Unit{}
    case Fl.Val.exp{_, _} _: Unit{}
    case Fl.Val.nil{} _: Unit{}

def tail.goes(c: Fl.Val, +ks: List<&2, Nm.Name()>, h: {S.Val.goes(c, ks) == True{} : Bool}) -> {S.Val.goes(Se.Tail.val(c), ks) == True{} : Bool}:
  match c h:
    case Fl.Val.lab{+k} e: e
    case Fl.Val.rfl{} e: e
    case Fl.Val.opq{} e: e
    case Fl.Val.tup{+q, +x, +y} e: e
    case Fl.Val.ctor{+k, +ws} e: e
    case Fl.Val.nat{+n} e: e
    case Fl.Val.u32{+u} e: e
    case Fl.Val.word{+n, +w} e: e
    case Fl.Val.odd{+k} e: e
    case Fl.Val.fun{+f, +ws} e: e
    case Fl.Val.exp{+f, +ws} e: e
    case Fl.Val.nil{} e: e
    case Fl.Val.con{+d, Fl.Val.nil{}} e: K.and.l(S.Val.goes(d, ks), True{}, e)
    case Fl.Val.con{+d, Fl.Val.lab{+k}} e: e
    case Fl.Val.con{+d, Fl.Val.rfl{}} e: e
    case Fl.Val.con{+d, Fl.Val.opq{}} e: e
    case Fl.Val.con{+d, Fl.Val.tup{+q, +x, +y}} e: e
    case Fl.Val.con{+d, Fl.Val.ctor{+k, +ws}} e: e
    case Fl.Val.con{+d, Fl.Val.nat{+n}} e: e
    case Fl.Val.con{+d, Fl.Val.u32{+u}} e: e
    case Fl.Val.con{+d, Fl.Val.word{+n, +w}} e: e
    case Fl.Val.con{+d, Fl.Val.odd{+k}} e: e
    case Fl.Val.con{+d, Fl.Val.fun{+f, +ws}} e: e
    case Fl.Val.con{+d, Fl.Val.exp{+f, +ws}} e: e
    case Fl.Val.con{+d, Fl.Val.con{+d1, +d2}} e: e

# FACT: the fields of a value that goes over go over, and its name is known
def flds.goes(x: Fl.Val, +ks: List<&2, Nm.Name()>, h: {S.Val.goes(x, ks) == True{} : Bool}, cell: Se.Is.cell(x)) -> Gc.And(Goes(Se.Flds(x), ks), {I.Key.is(x, ks) == True{} : Bool}):
  match x h cell:
    case Fl.Val.tup{_, +a, +c} +e _: ((K.and.l(S.Val.goes(a, ks), S.Val.goes(c, ks), e), (K.and.r(S.Val.goes(a, ks), S.Val.goes(c, ks), e), Unit{})), {==})
    case Fl.Val.con{+a, +c} +e _: ((K.and.l(S.Val.goes(a, ks), S.Val.goes(c, ks), e), (tail.goes(c, ks, K.and.r(S.Val.goes(a, ks), S.Val.goes(c, ks), e)), Unit{})), {==})
    case Fl.Val.ctor{+k, Fl.Val.con{+a, +c}} +e _: (ctor.goes(Fl.Val.con{a, c}, ks, K.and.r(S.Names.has(ks, k), S.Val.goes(Fl.Val.con{a, c}, ks), e)), K.and.l(S.Names.has(ks, k), S.Val.goes(Fl.Val.con{a, c}, ks), e))
    case Fl.Val.lab{+k} _ e: K.ff(Gc.And(Goes(Se.Flds(Fl.Val.lab{k}), ks), {I.Key.is(Fl.Val.lab{k}, ks) == True{} : Bool}), e)
    case Fl.Val.rfl{} _ e: K.ff(Gc.And(Goes(Se.Flds(Fl.Val.rfl{}), ks), {I.Key.is(Fl.Val.rfl{}, ks) == True{} : Bool}), e)
    case Fl.Val.opq{} _ e: K.ff(Gc.And(Goes(Se.Flds(Fl.Val.opq{}), ks), {I.Key.is(Fl.Val.opq{}, ks) == True{} : Bool}), e)
    case Fl.Val.nat{+n} _ e: K.ff(Gc.And(Goes(Se.Flds(Fl.Val.nat{n}), ks), {I.Key.is(Fl.Val.nat{n}, ks) == True{} : Bool}), e)
    case Fl.Val.u32{+u} _ e: K.ff(Gc.And(Goes(Se.Flds(Fl.Val.u32{u}), ks), {I.Key.is(Fl.Val.u32{u}, ks) == True{} : Bool}), e)
    case Fl.Val.word{+n, +w} _ e: K.ff(Gc.And(Goes(Se.Flds(Fl.Val.word{n, w}), ks), {I.Key.is(Fl.Val.word{n, w}, ks) == True{} : Bool}), e)
    case Fl.Val.odd{+k} _ e: K.ff(Gc.And(Goes(Se.Flds(Fl.Val.odd{k}), ks), {I.Key.is(Fl.Val.odd{k}, ks) == True{} : Bool}), e)
    case Fl.Val.fun{+f, +ws} _ e: K.ff(Gc.And(Goes(Se.Flds(Fl.Val.fun{f, ws}), ks), {I.Key.is(Fl.Val.fun{f, ws}, ks) == True{} : Bool}), e)
    case Fl.Val.exp{+f, +ws} _ e: K.ff(Gc.And(Goes(Se.Flds(Fl.Val.exp{f, ws}), ks), {I.Key.is(Fl.Val.exp{f, ws}, ks) == True{} : Bool}), e)
    case Fl.Val.nil{} _ e: K.ff(Gc.And(Goes(Se.Flds(Fl.Val.nil{}), ks), {I.Key.is(Fl.Val.nil{}, ks) == True{} : Bool}), e)
    case Fl.Val.ctor{+j, Fl.Val.lab{+k}} _ e: K.ff(Gc.And(Goes(Se.Flds(Fl.Val.ctor{j, Fl.Val.lab{k}}), ks), {I.Key.is(Fl.Val.ctor{j, Fl.Val.lab{k}}, ks) == True{} : Bool}), e)
    case Fl.Val.ctor{+j, Fl.Val.rfl{}} _ e: K.ff(Gc.And(Goes(Se.Flds(Fl.Val.ctor{j, Fl.Val.rfl{}}), ks), {I.Key.is(Fl.Val.ctor{j, Fl.Val.rfl{}}, ks) == True{} : Bool}), e)
    case Fl.Val.ctor{+j, Fl.Val.opq{}} _ e: K.ff(Gc.And(Goes(Se.Flds(Fl.Val.ctor{j, Fl.Val.opq{}}), ks), {I.Key.is(Fl.Val.ctor{j, Fl.Val.opq{}}, ks) == True{} : Bool}), e)
    case Fl.Val.ctor{+j, Fl.Val.tup{+q, +x, +y}} _ e: K.ff(Gc.And(Goes(Se.Flds(Fl.Val.ctor{j, Fl.Val.tup{q, x, y}}), ks), {I.Key.is(Fl.Val.ctor{j, Fl.Val.tup{q, x, y}}, ks) == True{} : Bool}), e)
    case Fl.Val.ctor{+j, Fl.Val.ctor{+k, +ws}} _ e: K.ff(Gc.And(Goes(Se.Flds(Fl.Val.ctor{j, Fl.Val.ctor{k, ws}}), ks), {I.Key.is(Fl.Val.ctor{j, Fl.Val.ctor{k, ws}}, ks) == True{} : Bool}), e)
    case Fl.Val.ctor{+j, Fl.Val.nat{+n}} _ e: K.ff(Gc.And(Goes(Se.Flds(Fl.Val.ctor{j, Fl.Val.nat{n}}), ks), {I.Key.is(Fl.Val.ctor{j, Fl.Val.nat{n}}, ks) == True{} : Bool}), e)
    case Fl.Val.ctor{+j, Fl.Val.u32{+u}} _ e: K.ff(Gc.And(Goes(Se.Flds(Fl.Val.ctor{j, Fl.Val.u32{u}}), ks), {I.Key.is(Fl.Val.ctor{j, Fl.Val.u32{u}}, ks) == True{} : Bool}), e)
    case Fl.Val.ctor{+j, Fl.Val.word{+n, +w}} _ e: K.ff(Gc.And(Goes(Se.Flds(Fl.Val.ctor{j, Fl.Val.word{n, w}}), ks), {I.Key.is(Fl.Val.ctor{j, Fl.Val.word{n, w}}, ks) == True{} : Bool}), e)
    case Fl.Val.ctor{+j, Fl.Val.odd{+k}} _ e: K.ff(Gc.And(Goes(Se.Flds(Fl.Val.ctor{j, Fl.Val.odd{k}}), ks), {I.Key.is(Fl.Val.ctor{j, Fl.Val.odd{k}}, ks) == True{} : Bool}), e)
    case Fl.Val.ctor{+j, Fl.Val.fun{+f, +ws}} _ e: K.ff(Gc.And(Goes(Se.Flds(Fl.Val.ctor{j, Fl.Val.fun{f, ws}}), ks), {I.Key.is(Fl.Val.ctor{j, Fl.Val.fun{f, ws}}, ks) == True{} : Bool}), e)
    case Fl.Val.ctor{+j, Fl.Val.exp{+f, +ws}} _ e: K.ff(Gc.And(Goes(Se.Flds(Fl.Val.ctor{j, Fl.Val.exp{f, ws}}), ks), {I.Key.is(Fl.Val.ctor{j, Fl.Val.exp{f, ws}}, ks) == True{} : Bool}), e)
    case Fl.Val.ctor{+j, Fl.Val.nil{}} _ e: K.ff(Gc.And(Goes(Se.Flds(Fl.Val.ctor{j, Fl.Val.nil{}}), ks), {I.Key.is(Fl.Val.ctor{j, Fl.Val.nil{}}, ks) == True{} : Bool}), e)
