# Link: a program without homes fits when its runtime is small
# =============================================================
#
# Linked.fits has five tests. Without homes all that they count comes from the runtime:
# few functions with few words, few labels, few bytes.

import Base
import ../../shared/wasm/kit.bend as Kt
import ../../shared/wasm/num.bend as Nw
import ../../shared/wasm/numop.bend as Q
import ../../shared/wasm/word.bend as Wo
import ../../shared/wasm/limits.bend as Li
import ../../Names/impl.bend as Nm
import ../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../Link/numbers.bend as Nu
import ../../Link/proofs/num_func.bend as Nf
import ../../Link/proofs/object.bend as Oj
import ./kit.bend as K
import ./status_code.bend as Sc
import ./status_most.bend as Sm
import ./status_objs.bend as So
import ./status_sums.bend as Su
import ./status_labs.bend as Sl

# Numbers
# -------

# n doubled k times fits when n does with k bits less
def twice.bits(k: Nat, +w: Nat, +n: Nat, h: {Nw.fits(w, n) == True{} : Bool}) -> {Nw.fits(Nat.add(k, w), Lk.Nat.twice(k, n)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n++j:
      %Kt.add.succ(j, w) : {Nw.fits(_, Lk.Nat.twice(j, Nat.double(n))) == True{} : Bool}
      twice.bits(j, 1n+w, Nat.double(n), Q.fits.double(n, w, h))

# 4 bits are at most 15
def nibble(a: Bool, b: Bool, c: Bool, d: Bool) -> {Nat.is_le(U32.to_nat(U32{WCon{Bool.and(a, True{}), WCon{Bool.and(b, True{}), WCon{Bool.and(c, True{}), WCon{Bool.and(d, True{}), Word.zero(28n)}}}}}), 15n) == True{} : Bool}:
  match a b c d:
    case True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} False{}:
      {==}
    case True{} True{} False{} True{}:
      {==}
    case True{} True{} False{} False{}:
      {==}
    case True{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{}:
      {==}
    case True{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{}:
      {==}
    case False{} True{} True{} True{}:
      {==}
    case False{} True{} True{} False{}:
      {==}
    case False{} True{} False{} True{}:
      {==}
    case False{} True{} False{} False{}:
      {==}
    case False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{}:
      {==}

def and15(x: U32) -> {Nat.is_le(U32.to_nat(U32.and(x, 15)), 15n) == True{} : Bool}:
  match x:
    case U32{WCon{+a, WCon{+b, WCon{+c, WCon{+d, +r}}}}}:
      %Equal.sym(Word(28n), Word.and(28n, r, Word.zero(28n)), Word.zero(28n), Wo.and.zero(28n, r)) :
        {Nat.is_le(U32.to_nat(U32{WCon{Bool.and(a, True{}), WCon{Bool.and(b, True{}), WCon{Bool.and(c, True{}), WCon{Bool.and(d, True{}), _}}}}}), 15n) == True{} : Bool}
      nibble(a, b, c, d)

# up to 15 numbers stay free after the runtime
def free.le(+n: Nat) -> {Nat.is_le(Lk.Runtime.free(n), 15n) == True{} : Bool}:
  and15(U32.sub(0, U32.from_nat(n)))

# The slots of the runtime
# ------------------------

def slots.is(+rt: Ob.Obj) -> {Lk.Runtime.slots(rt) == Lk.Funcs.slots(Nf.Fns.of(Lk.Obj.bodies(rt), Nt.Home.rt{}, 0n, Nil{}), Lk.Slots.free(Lk.Runtime.free(Lk.Obj.count(rt)), Nil{})) : List<&2, Lk.Slot>}:
  Equal.cong(List<&2, Lk.Func>, List<&2, Lk.Slot>, fs => Lk.Funcs.slots(fs, Lk.Slots.free(Lk.Runtime.free(Lk.Obj.count(rt)), Nil{})), Lk.Home.funcs(Nt.Home.rt{}, rt, Nil{}), Nf.Fns.of(Lk.Obj.bodies(rt), Nt.Home.rt{}, 0n, Nil{}), Nf.home.funcs(Nt.Home.rt{}, rt, Nil{}))

def slots.size(+rt: Ob.Obj) -> {Nat.is_le(Lk.Slots.size(Lk.Runtime.slots(rt)), Nat.add(So.Bodies.room(Oj.Obj.bs(rt)), 270n)) == True{} : Bool}:
  +fr = Lk.Slots.free(Lk.Runtime.free(Lk.Obj.count(rt)), Nil{})
  %Equal.sym(List<&2, Lk.Slot>, Lk.Runtime.slots(rt), Lk.Funcs.slots(Nf.Fns.of(Lk.Obj.bodies(rt), Nt.Home.rt{}, 0n, Nil{}), fr), slots.is(rt)) : {Nat.is_le(Lk.Slots.size(_), Nat.add(So.Bodies.room(Oj.Obj.bs(rt)), 270n)) == True{} : Bool}
  %Equal.sym(Nat, Lk.Slots.size(Lk.Funcs.slots(Nf.Fns.of(Lk.Obj.bodies(rt), Nt.Home.rt{}, 0n, Nil{}), fr)), Nat.add(So.Bodies.room(Lk.Obj.bodies(rt)), Lk.Slots.size(fr)), Su.fns.size(Lk.Obj.bodies(rt), Nt.Home.rt{}, 0n, fr)) :
    {Nat.is_le(_, Nat.add(So.Bodies.room(Oj.Obj.bs(rt)), 270n)) == True{} : Bool}
  %Equal.sym(Nat, So.Bodies.room(Lk.Obj.bodies(rt)), So.Bodies.room(Oj.Obj.bs(rt)), Su.bodies.room(rt)) : {Nat.is_le(Nat.add(_, Lk.Slots.size(fr)), Nat.add(So.Bodies.room(Oj.Obj.bs(rt)), 270n)) == True{} : Bool}
  Kt.le.mono(So.Bodies.room(Oj.Obj.bs(rt)), Lk.Slots.size(fr), 270n, Su.free.size(Lk.Runtime.free(Lk.Obj.count(rt)), 15n, free.le(Lk.Obj.count(rt))))

def slots.low(+rt: Ob.Obj, h: {So.Bodies.low(Oj.Obj.bs(rt), 32768) == True{} : Bool}) -> {U32.is_lt(Lk.Slots.top(Lk.Runtime.slots(rt)), 32768) == True{} : Bool}:
  %Equal.sym(List<&2, Lk.Slot>, Lk.Runtime.slots(rt), Lk.Funcs.slots(Nf.Fns.of(Lk.Obj.bodies(rt), Nt.Home.rt{}, 0n, Nil{}), Lk.Slots.free(Lk.Runtime.free(Lk.Obj.count(rt)), Nil{})), slots.is(rt)) : {U32.is_lt(Lk.Slots.top(_), 32768) == True{} : Bool}
  Su.fns.low(Lk.Obj.bodies(rt), Nt.Home.rt{}, 0n, Lk.Runtime.free(Lk.Obj.count(rt)), 32768, Su.bodies.low(rt, 32768, h), {==})

def slots.names(+rt: Ob.Obj, +ms: Lk.Homes<Lk.Member>, h: {Nat.is_le(Lk.Obj.count(rt), 255n) == True{} : Bool}) -> {Nat.is_le(Lk.Slots.short.size(Lk.Runtime.slots(rt), 0, ms), Su.Names.most(255n, 0n)) == True{} : Bool}:
  +k = Lk.Runtime.free(Lk.Obj.count(rt))
  %Equal.sym(List<&2, Lk.Slot>, Lk.Runtime.slots(rt), Lk.Funcs.slots(Nf.Fns.of(Lk.Obj.bodies(rt), Nt.Home.rt{}, 0n, Nil{}), Lk.Slots.free(k, Nil{})), slots.is(rt)) : {Nat.is_le(Lk.Slots.short.size(_, 0, ms), Su.Names.most(255n, 0n)) == True{} : Bool}
  Kt.le.trans(Lk.Slots.short.size(Lk.Funcs.slots(Nf.Fns.of(Lk.Obj.bodies(rt), Nt.Home.rt{}, 0n, Nil{}), Lk.Slots.free(k, Nil{})), 0, ms), Su.Names.most(List.length(&2, Ob.Body, Lk.Obj.bodies(rt)), 0n), Su.Names.most(255n, 0n),
    Su.fns.names(Lk.Obj.bodies(rt), 0n, 0, k, ms),
    (%Equal.sym(Nat, List.length(&2, Ob.Body, Lk.Obj.bodies(rt)), Lk.Obj.count(rt), Su.bodies.count(rt)) : {Nat.is_le(Su.Names.most(_, 0n), Su.Names.most(255n, 0n)) == True{} : Bool}; Su.names.mono(Lk.Obj.count(rt), 255n, 0n, h)))

# The tests
# ---------

# the sums of a program without homes
def Alone(+rt: Ob.Obj) -> Lk.Total:
  Lk.Total{Lk.Sum.add(Lk.Slots.sum(Lk.Runtime.slots(rt), 0), Lk.Sum.zero()), Nat.add(Lk.Slots.short.size(Lk.Runtime.slots(rt), 0, Lk.Homes.none(Lk.Member)), 0n)}

# what Linked.fits says when there is only the runtime
def Tests(+rt: Ob.Obj) -> Bool:
  Bool.and(Nt.Nat.fits(Lk.Nat.twice(5n, 0n)), Bool.and(Nt.Nat.fits(Lk.Nat.twice(5n, Nat.add(Lk.Runtime.end(rt), 0n))), Bool.and(Nt.Nat.fits(Lk.Nat.twice(11n, 0n)),
    Bool.and(Nt.Nat.fits(Lk.Nat.twice(8n, List.length(&2, List<&2, Word(8n)>, Lk.Labels.others(Lk.Labels.more(Lk.Obj.labels(rt), Lk.Labels.none()))))), Lk.Total.fits(Alone(rt))))))

# The five tests, for any program. The kernel would evaluate the program to compare all of them at once
def Five(+a: Nat, +b: Nat, +c: Nat, +d: Lk.Labels, +e: Lk.Total) -> Bool:
  Bool.and(Nt.Nat.fits(Lk.Nat.twice(5n, a)), Bool.and(Nt.Nat.fits(Lk.Nat.twice(5n, b)), Bool.and(Nt.Nat.fits(Lk.Nat.twice(11n, c)),
    Bool.and(Nt.Nat.fits(Lk.Nat.twice(8n, List.length(&2, List<&2, Word(8n)>, Lk.Labels.others(d)))), Lk.Total.fits(e)))))

def fits.five(+l: Lk.Linked) -> {Lk.Linked.fits(l) == Five(Lk.Linked.count(l), Lk.Linked.size(l), U32.to_nat(Lk.Linked.width(l)), Lk.Linked.labels(l), Lk.Linked.total(l)) : Bool}:
  {==}

def tests.five(+rt: Ob.Obj) -> {Five(0n, Nat.add(Lk.Runtime.end(rt), 0n), 0n, Lk.Labels.more(Lk.Obj.labels(rt), Lk.Labels.none()), Alone(rt)) == Tests(rt) : Bool}:
  {==}

def count.none(+rt: Ob.Obj) -> {Lk.Linked.count(Nu.Parts.linked(rt, Nil{})) == 0n : Nat}:
  {==}

def size.none(+rt: Ob.Obj) -> {Lk.Linked.size(Nu.Parts.linked(rt, Nil{})) == Nat.add(Lk.Runtime.end(rt), 0n) : Nat}:
  {==}

def width.none(+rt: Ob.Obj) -> {U32.to_nat(Lk.Linked.width(Nu.Parts.linked(rt, Nil{}))) == 0n : Nat}:
  {==}

def labels.none(+rt: Ob.Obj) -> {Lk.Linked.labels(Nu.Parts.linked(rt, Nil{})) == Lk.Labels.more(Lk.Obj.labels(rt), Lk.Labels.none()) : Lk.Labels}:
  {==}

def total.none(+rt: Ob.Obj) -> {Lk.Linked.total(Nu.Parts.linked(rt, Nil{})) == Alone(rt) : Lk.Total}:
  {==}

def tests.is(+rt: Ob.Obj) -> {Lk.Linked.fits(Nu.Parts.linked(rt, Nil{})) == Tests(rt) : Bool}:
  %Equal.sym(Bool, Lk.Linked.fits(Nu.Parts.linked(rt, Nil{})), Five(Lk.Linked.count(Nu.Parts.linked(rt, Nil{})), Lk.Linked.size(Nu.Parts.linked(rt, Nil{})), U32.to_nat(Lk.Linked.width(Nu.Parts.linked(rt, Nil{}))), Lk.Linked.labels(Nu.Parts.linked(rt, Nil{})), Lk.Linked.total(Nu.Parts.linked(rt, Nil{}))), fits.five(Nu.Parts.linked(rt, Nil{}))) : {_ == Tests(rt) : Bool}
  %Equal.sym(Nat, Lk.Linked.count(Nu.Parts.linked(rt, Nil{})), 0n, count.none(rt)) : {Five(_, Lk.Linked.size(Nu.Parts.linked(rt, Nil{})), U32.to_nat(Lk.Linked.width(Nu.Parts.linked(rt, Nil{}))), Lk.Linked.labels(Nu.Parts.linked(rt, Nil{})), Lk.Linked.total(Nu.Parts.linked(rt, Nil{}))) == Tests(rt) : Bool}
  %Equal.sym(Nat, Lk.Linked.size(Nu.Parts.linked(rt, Nil{})), Nat.add(Lk.Runtime.end(rt), 0n), size.none(rt)) : {Five(0n, _, U32.to_nat(Lk.Linked.width(Nu.Parts.linked(rt, Nil{}))), Lk.Linked.labels(Nu.Parts.linked(rt, Nil{})), Lk.Linked.total(Nu.Parts.linked(rt, Nil{}))) == Tests(rt) : Bool}
  %Equal.sym(Nat, U32.to_nat(Lk.Linked.width(Nu.Parts.linked(rt, Nil{}))), 0n, width.none(rt)) : {Five(0n, Nat.add(Lk.Runtime.end(rt), 0n), _, Lk.Linked.labels(Nu.Parts.linked(rt, Nil{})), Lk.Linked.total(Nu.Parts.linked(rt, Nil{}))) == Tests(rt) : Bool}
  %Equal.sym(Lk.Labels, Lk.Linked.labels(Nu.Parts.linked(rt, Nil{})), Lk.Labels.more(Lk.Obj.labels(rt), Lk.Labels.none()), labels.none(rt)) : {Five(0n, Nat.add(Lk.Runtime.end(rt), 0n), 0n, _, Lk.Linked.total(Nu.Parts.linked(rt, Nil{}))) == Tests(rt) : Bool}
  %Equal.sym(Lk.Total, Lk.Linked.total(Nu.Parts.linked(rt, Nil{})), Alone(rt), total.none(rt)) : {Five(0n, Nat.add(Lk.Runtime.end(rt), 0n), 0n, Lk.Labels.more(Lk.Obj.labels(rt), Lk.Labels.none()), _) == Tests(rt) : Bool}
  tests.five(rt)

def end.fits(+rt: Ob.Obj, h: {Nat.is_le(Lk.Obj.count(rt), 255n) == True{} : Bool}) -> {Nt.Nat.fits(Lk.Nat.twice(5n, Nat.add(Lk.Runtime.end(rt), 0n))) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(Lk.Runtime.end(rt), 0n), Lk.Runtime.end(rt), Kt.add.zero(Lk.Runtime.end(rt))) : {Nt.Nat.fits(Lk.Nat.twice(5n, _)) == True{} : Bool}
  Li.fits.back(Lk.Nat.twice(5n, Lk.Runtime.end(rt)), twice.bits(5n, 27n, Lk.Runtime.end(rt), Nw.fits.le(27n, Lk.Runtime.end(rt), 270n, Sm.le.two(Lk.Obj.count(rt), 255n, Lk.Runtime.free(Lk.Obj.count(rt)), 15n, h, free.le(Lk.Obj.count(rt))), {==})))

def labels.is(rt: Ob.Obj) -> {Sc.Trie.count(Ob.Place, Lk.Obj.labels(rt)) == Sc.Tabs.labs(Oj.Obj.tabs(rt)) : Nat}:
  match rt:
    case Ob.Obj{_, _, _, Ob.Tables{_, _, _, _}}:
      {==}

def labels.fits(+rt: Ob.Obj, h: {Nat.is_le(Sc.Tabs.labs(Oj.Obj.tabs(rt)), 127n) == True{} : Bool}) -> {Nt.Nat.fits(Lk.Nat.twice(8n, List.length(&2, List<&2, Word(8n)>, Lk.Labels.others(Lk.Labels.more(Lk.Obj.labels(rt), Lk.Labels.none()))))) == True{} : Bool}:
  +n = List.length(&2, List<&2, Word(8n)>, Lk.Labels.others(Lk.Labels.more(Lk.Obj.labels(rt), Lk.Labels.none())))
  Li.fits.back(Lk.Nat.twice(8n, n), twice.bits(8n, 24n, n, Nw.fits.le(24n, n, Sl.Tri(127n), Sl.table.others(Lk.Obj.labels(rt), 127n, (%Equal.sym(Nat, Sc.Trie.count(Ob.Place, Lk.Obj.labels(rt)), Sc.Tabs.labs(Oj.Obj.tabs(rt)), labels.is(rt)) : {Nat.is_le(_, 127n) == True{} : Bool}; h)), {==})))

def div.go.le(n: Nat, +m: Nat, +d: Nat, +r: Nat) -> {Nat.is_le(Nat.div.go(Nat.divmod.go(n, m, d, r)), Nat.add(d, n)) == True{} : Bool}:
  match n m:
    case 0n _:
      %Equal.sym(Nat, Nat.add(d, 0n), d, Kt.add.zero(d)) : {Nat.is_le(d, _) == True{} : Bool}
      Kt.le.refl(d)
    case 1n++np 0n:
      %Equal.sym(Nat, Nat.add(d, 1n+np), 1n+Nat.add(d, np), Kt.add.succ(d, np)) : {Nat.is_le(Nat.div.go(Nat.divmod.go(np, r, 1n+d, 0n)), _) == True{} : Bool}
      div.go.le(np, r, 1n+d, 0n)
    case 1n++np 1n++mp:
      %Equal.sym(Nat, Nat.add(d, 1n+np), 1n+Nat.add(d, np), Kt.add.succ(d, np)) : {Nat.is_le(Nat.div.go(Nat.divmod.go(np, mp, d, 1n+r)), _) == True{} : Bool}
      Kt.le.succ(Nat.div.go(Nat.divmod.go(np, mp, d, 1n+r)), Nat.add(d, np), div.go.le(np, mp, d, 1n+r))

def div.le(+a: Nat, +bp: Nat) -> {Nat.is_le(Nat.div(a, 1n+bp), a) == True{} : Bool}:
  div.go.le(a, bp, 0n, 0n)

def sum.is(+rt: Ob.Obj) -> {Lk.Total.fits(Alone(rt)) ==
  Bool.and(U32.is_lt(U32.max(Lk.Slots.top(Lk.Runtime.slots(rt)), 0), 32768), Bool.and(Nt.Nat.fits(Nat.div(Nat.add(2048n, Nat.add(Lk.Slots.size(Lk.Runtime.slots(rt)), 0n)), 128n)), Nt.Nat.fits(32n+Nat.add(Lk.Slots.short.size(Lk.Runtime.slots(rt), 0, Lk.Homes.none(Lk.Member)), 0n)))) : Bool}:
  {==}

# the same number more on both sides, for any numbers
def up.le(+m: Nat, +k: Nat, h: {Nat.is_le(m, k) == True{} : Bool}) -> {Nat.is_le(32n+m, 32n+k) == True{} : Bool}:
  h

def room.le(+z: Nat, +r: Nat, h: {Nat.is_le(z, Nat.add(r, 270n)) == True{} : Bool}) -> {Nat.is_le(Nat.add(2048n, z), Nat.add(2318n, r)) == True{} : Bool}:
  %Kt.add.comm(r, 270n) : {Nat.is_le(z, _) == True{} : Bool}
  h

def most.fits() -> {Nt.Nat.fits(32n+Su.Names.most(255n, 0n)) == True{} : Bool}:
  {==}

def sum.fits(+rt: Ob.Obj, +c: {Nat.is_le(Lk.Obj.count(rt), 255n) == True{} : Bool}, +t: {So.Bodies.low(Oj.Obj.bs(rt), 32768) == True{} : Bool}, +b: {Nt.Nat.fits(Nat.add(2318n, So.Bodies.room(Oj.Obj.bs(rt)))) == True{} : Bool}) ->
  {Lk.Total.fits(Alone(rt)) == True{} : Bool}:
  +ss = Lk.Runtime.slots(rt)
  +z = Lk.Slots.size(ss)
  +m = Lk.Slots.short.size(ss, 0, Lk.Homes.none(Lk.Member))
  +r = So.Bodies.room(Oj.Obj.bs(rt))
  %Equal.sym(Bool, Lk.Total.fits(Alone(rt)), Bool.and(U32.is_lt(U32.max(Lk.Slots.top(ss), 0), 32768), Bool.and(Nt.Nat.fits(Nat.div(Nat.add(2048n, Nat.add(z, 0n)), 128n)), Nt.Nat.fits(32n+Nat.add(m, 0n)))), sum.is(rt)) : {_ == True{} : Bool}
  Kt.and.i(U32.is_lt(U32.max(Lk.Slots.top(ss), 0), 32768), Bool.and(Nt.Nat.fits(Nat.div(Nat.add(2048n, Nat.add(z, 0n)), 128n)), Nt.Nat.fits(32n+Nat.add(m, 0n))), Su.max.low(Lk.Slots.top(ss), 0, 32768, slots.low(rt, t), {==}),
    Kt.and.i(Nt.Nat.fits(Nat.div(Nat.add(2048n, Nat.add(z, 0n)), 128n)), Nt.Nat.fits(32n+Nat.add(m, 0n)),
      (%Equal.sym(Nat, Nat.add(z, 0n), z, Kt.add.zero(z)) : {Nt.Nat.fits(Nat.div(Nat.add(2048n, _), 128n)) == True{} : Bool};
        Li.fits.le(Nat.div(Nat.add(2048n, z), 128n), Nat.add(2318n, r), Kt.le.trans(Nat.div(Nat.add(2048n, z), 128n), Nat.add(2048n, z), Nat.add(2318n, r), div.le(Nat.add(2048n, z), 127n), room.le(z, r, slots.size(rt))), b)),
      (%Equal.sym(Nat, Nat.add(m, 0n), m, Kt.add.zero(m)) : {Nt.Nat.fits(32n+_) == True{} : Bool}; Li.fits.le(32n+m, 32n+Su.Names.most(255n, 0n), up.le(m, Su.Names.most(255n, 0n), slots.names(rt, Lk.Homes.none(Lk.Member), c)), most.fits()))))

# FACT: it fits, when the runtime has at most 255 functions, whose types have numbers below
# 2^15, at most 127 labels, and nearly 2^32 bytes
def none.fits(+rt: Ob.Obj, +c: {Nat.is_le(Lk.Obj.count(rt), 255n) == True{} : Bool}, +t: {So.Bodies.low(Oj.Obj.bs(rt), 32768) == True{} : Bool}, +l: {Nat.is_le(Sc.Tabs.labs(Oj.Obj.tabs(rt)), 127n) == True{} : Bool},
  +b: {Nt.Nat.fits(Nat.add(2318n, So.Bodies.room(Oj.Obj.bs(rt)))) == True{} : Bool}) -> {Lk.Linked.fits(Nu.Parts.linked(rt, Nil{})) == True{} : Bool}:
  +a4 = Nt.Nat.fits(Lk.Nat.twice(8n, List.length(&2, List<&2, Word(8n)>, Lk.Labels.others(Lk.Labels.more(Lk.Obj.labels(rt), Lk.Labels.none())))))
  +a5 = Lk.Total.fits(Alone(rt))
  %Equal.sym(Bool, Lk.Linked.fits(Nu.Parts.linked(rt, Nil{})), Tests(rt), tests.is(rt)) : {_ == True{} : Bool}
  Kt.and.i(Nt.Nat.fits(Lk.Nat.twice(5n, Nat.add(Lk.Runtime.end(rt), 0n))), Bool.and(a4, a5), end.fits(rt, c), Kt.and.i(a4, a5, labels.fits(rt, l), sum.fits(rt, c, t, b)))
