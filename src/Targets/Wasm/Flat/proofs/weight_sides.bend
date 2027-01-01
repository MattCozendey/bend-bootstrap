# flat: the small sides of a function
# ===================================
#
# The call side and the value side of a function take at most 19 arguments at once. The code of
# such a block is known but for the name of the function and the kinds of its arguments, and
# these do not change its bytes. So the load of each block evaluates, for each count of
# arguments (Step, Last, Call), and the sides are the sum of them.

import Base
import ../../../../Shared/proofs/kit.bend as Kt
import ../../../../Shared/proofs/list.bend as Ls
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/impl.bend as Sl
import ../../Emit/impl.bend as Em
import ../../../../Compiler/Flat/impl.bend as Fa
import ../../Build/proofs/status_code.bend as Sc
import ../../../../Compiler/Flat/proofs/weight_spec.bend as Ws
import ./weight_load.bend as Lo
import ./weight_spec.bend as prw
import ../../../../Shared/proofs/nums.bend as Nu

# LAW
def prw.fixed(k):
  %Equal.sym(Nat, prw.Blocks.load(Ws.Fixed.blocks(k)), Lo.Sum(Ws.Fixed.blocks(k)), Lo.load(Ws.Fixed.blocks(k))) : {Nat.is_le(_, Nu.n312()) == True{} : Bool}
  %Lo.sum.quick(Ws.Fixed.blocks(k)) : {Nat.is_le(_, Nu.n312()) == True{} : Bool}
  {==}

# Lists of arguments
# ------------------

def Bools() -> Data:
  List<&2, Bool>

def zip.nil(ds: Bools()) -> {Fa.Args.zip(ds, Nil{}) == Nil{} : List<&2, Fl.Atom>}:
  match ds:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# what comes after the arguments xs does not matter
def zip.cut(ds: Bools(), +d: Bool, +es: Bools(), xs: List<&2, Fl.Atom>, e: {List.length(&2, Fl.Atom, xs) == 1n+List.length(&2, Bool, ds) : Nat}) -> {Fa.Args.zip(List.append(&2, Bool, ds, [d]), xs) == Fa.Args.zip(List.append(&2, Bool, ds, Con{d, es}), xs) : List<&2, Fl.Atom>}:
  match ds xs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+x, Nil{}}:
      %Equal.sym(List<&2, Fl.Atom>, Fa.Args.zip(es, Nil{}), Nil{}, zip.nil(es)) : {Fa.Args.zip([d], [x]) == Con{Fl.Atom.imm{Fl.Val.lab{Cd.Name.quan(d)}}, Con{x, _}} : List<&2, Fl.Atom>}
      {==}
    case Nil{} Con{+x, Con{+y, +r}}:
      Kt.ff({Fa.Args.zip([d], Con{x, Con{y, r}}) == Fa.Args.zip(Con{d, es}, Con{x, Con{y, r}}) : List<&2, Fl.Atom>}, (%Equal.sym(Nat, 2n+List.length(&2, Fl.Atom, r), 1n, e) : {Nat.is_le(_, 1n) == True{} : Bool}; {==} : {False{} == True{} : Bool}))
    case Con{_, _} Nil{}:
      {==}
    case Con{+c, +ds2} Con{+x, +r}:
      Equal.cong(List<&2, Fl.Atom>, List<&2, Fl.Atom>, t => Con{Fl.Atom.imm{Fl.Val.lab{Cd.Name.quan(c)}}, Con{x, t}}, Fa.Args.zip(List.append(&2, Bool, ds2, [d]), r), Fa.Args.zip(List.append(&2, Bool, ds2, Con{d, es}), r),
        zip.cut(ds2, d, es, r, Kt.succ.inj(List.length(&2, Fl.Atom, r), 1n+List.length(&2, Bool, ds2), e)))

def code.cut(+k: List<&2, Word(8n)>, +ds: Bools(), +d: Bool, +es: Bools(), +xs: List<&2, Fl.Atom>, +n: Nat, e: {List.length(&2, Fl.Atom, xs) == 1n+List.length(&2, Bool, ds) : Nat}) -> {Fa.Args.code(k, List.append(&2, Bool, ds, [d]), xs, n) == Fa.Args.code(k, List.append(&2, Bool, ds, Con{d, es}), xs, n) : Fl.Code}:
  Equal.cong(List<&2, Fl.Atom>, Fl.Code, t => Fa.Atoms.list(t, n, p => m => Fl.Code.jump{Nt.Fn.tree(k), [p]}), Fa.Args.zip(List.append(&2, Bool, ds, [d]), xs), Fa.Args.zip(List.append(&2, Bool, ds, Con{d, es}), xs), zip.cut(ds, d, es, xs, e))

def levels.len(n: Nat, +i: Nat) -> {List.length(&2, Fl.Atom, List.append(&2, Fl.Atom, Fa.Atoms.levels(n, i), [Fl.Atom.loc{0n}])) == 1n+n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Fl.Atom, List.append(&2, Fl.Atom, Fa.Atoms.levels(p, 1n+i), [Fl.Atom.loc{0n}])), 1n+p, levels.len(p, 1n+i))

def le.both(+a: Nat, +b: Nat, +c: Nat, +d: Nat, h: {Nat.is_le(a, b) == True{} : Bool}, g: {Nat.is_le(c, d) == True{} : Bool}) -> {Nat.is_le(Nat.add(a, c), Nat.add(b, d)) == True{} : Bool}:
  Kt.le.trans(Nat.add(a, c), Nat.add(a, d), Nat.add(b, d), Kt.le.mono(a, c, d, g), Sc.le.mono.l(a, b, d, h))

# One block
# ---------

# at most what the block of a value with n arguments takes that waits for more
def Most.step(n: Nat) -> Nat:
  match n:
    case 0n:
      Nu.n80()
    case 1n+(+p):
      Nat.add(Nat.add(Nu.n107(), Nat.mul(Nu.n26(), p)), Nat.sub(p, 13n))

# at most what the block of a call with n arguments takes
def Most.call(+n: Nat) -> Nat:
  Nat.add(Nat.add(Nu.n53(), Nat.mul(Nu.n24(), n)), Nat.sub(Nat.sub(n, 15n), Nat.sub(n, Nu.n16())))

# the function of the block b takes at most n
def Light(b: Fl.Block, n: Nat) -> Data:
  {Nat.is_le(Lo.Fun.load(Sl.Block.fun(b)), n) == True{} : Bool}

def Step.block(+ds: Bools(), +k: List<&2, Word(8n)>, +d: Bool) -> Fl.Block:
  Fl.Block{Nt.Fn.value(k, List.length(&2, Bool, ds)), Fl.Way.fun{d}, 1n+List.length(&2, Bool, ds), Fa.Args.code(k, List.append(&2, Bool, ds, [d]), Fa.Vals.atoms(List.length(&2, Bool, ds)), 1n+List.length(&2, Bool, ds))}

# the value of k with the arguments ds, which waits for one of the kind d, and for more after it
def Step(+ds: Bools(), +k: List<&2, Word(8n)>, +d: Bool) -> Data:
  Light(Step.block(ds, k, d), Most.step(List.length(&2, Bool, ds)))

# the value of k with its first i arguments, which waits for the last one
def Last(+i: Nat, +k: List<&2, Word(8n)>, +d: Bool) -> Data:
  Light(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fl.Code.jump{Nt.Fn.call(k), Fa.Vals.atoms(i)}}, Nat.add(Nat.add(Nu.n20(), Nat.mul(6n, i)), Nat.sub(i, 15n)))

# a call of k with the arguments ds
def Call(+ds: Bools(), +k: List<&2, Word(8n)>) -> Data:
  Light(Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, List.length(&2, Bool, ds), Fa.Args.code(k, ds, Fa.Atoms.levels(List.length(&2, Bool, ds), 0n), List.length(&2, Bool, ds))}, Most.call(List.length(&2, Bool, ds)))

def Step.q(+ds: Bools(), +k: List<&2, Word(8n)>, +d: Bool) -> Data:
  {Nat.is_le(7n+Lo.Body.quick(Em.Fun.put(Sl.Block.fun(Step.block(ds, k, d)))), Most.step(List.length(&2, Bool, ds))) == True{} : Bool}

def step.q(+ds: Bools(), +k: List<&2, Word(8n)>, d: Bool, ht: Step.q(ds, k, True{}), hf: Step.q(ds, k, False{})) -> Step(ds, k, d):
  match d:
    case True{}:
      Lo.by.quick(Sl.Block.fun(Step.block(ds, k, True{})), Most.step(List.length(&2, Bool, ds)), ht)
    case False{}:
      Lo.by.quick(Sl.Block.fun(Step.block(ds, k, False{})), Most.step(List.length(&2, Bool, ds)), hf)

def last.q(+i: Nat, +k: List<&2, Word(8n)>, d: Bool, ht: Last(i, k, True{}), hf: Last(i, k, False{})) -> Last(i, k, d):
  match d:
    case True{}:
      ht
    case False{}:
      hf

def call.quick(+ds: Bools(), +k: List<&2, Word(8n)>, h: {Nat.is_le(7n+Lo.Body.quick(Em.Fun.put(Sl.Block.fun(Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, List.length(&2, Bool, ds), Fa.Args.code(k, ds, Fa.Atoms.levels(List.length(&2, Bool, ds), 0n), List.length(&2, Bool, ds))}))), Most.call(List.length(&2, Bool, ds))) == True{} : Bool}) -> Call(ds, k):
  Lo.by.quick(Sl.Block.fun(Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, List.length(&2, Bool, ds), Fa.Args.code(k, ds, Fa.Atoms.levels(List.length(&2, Bool, ds), 0n), List.length(&2, Bool, ds))}), Most.call(List.length(&2, Bool, ds)), h)

def step(ds: Bools(), +k: List<&2, Word(8n)>, +d: Bool, few: {Nat.is_le(2n+List.length(&2, Bool, ds), Nu.n19()) == True{} : Bool}) -> Step(ds, k, d):
  match ds:
    case Nil{}:
      step.q(Nil{}, k, d, {==}, {==})
    case Con{+q0, Nil{}}:
      step.q([q0], k, d, {==}, {==})
    case Con{+q0, Con{+q1, Nil{}}}:
      step.q([q0, q1], k, d, {==}, {==})
    case Con{+q0, Con{+q1, Con{+q2, Nil{}}}}:
      step.q([q0, q1, q2], k, d, {==}, {==})
    case Con{+q0, Con{+q1, Con{+q2, Con{+q3, Nil{}}}}}:
      step.q([q0, q1, q2, q3], k, d, {==}, {==})
    case Con{+q0, Con{+q1, Con{+q2, Con{+q3, Con{+q4, Nil{}}}}}}:
      step.q([q0, q1, q2, q3, q4], k, d, {==}, {==})
    case Con{+q0, Con{+q1, Con{+q2, Con{+q3, Con{+q4, Con{+q5, Nil{}}}}}}}:
      step.q([q0, q1, q2, q3, q4, q5], k, d, {==}, {==})
    case Con{+q0, Con{+q1, Con{+q2, Con{+q3, Con{+q4, Con{+q5, Con{+q6, Nil{}}}}}}}}:
      step.q([q0, q1, q2, q3, q4, q5, q6], k, d, {==}, {==})
    case Con{+q0, Con{+q1, Con{+q2, Con{+q3, Con{+q4, Con{+q5, Con{+q6, Con{+q7, Nil{}}}}}}}}}:
      step.q([q0, q1, q2, q3, q4, q5, q6, q7], k, d, {==}, {==})
    case Con{+q0, Con{+q1, Con{+q2, Con{+q3, Con{+q4, Con{+q5, Con{+q6, Con{+q7, Con{+q8, Nil{}}}}}}}}}}:
      step.q([q0, q1, q2, q3, q4, q5, q6, q7, q8], k, d, {==}, {==})
    case Con{+q0, Con{+q1, Con{+q2, Con{+q3, Con{+q4, Con{+q5, Con{+q6, Con{+q7, Con{+q8, Con{+q9, Nil{}}}}}}}}}}}:
      step.q([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9], k, d, {==}, {==})
    case Con{+q0, Con{+q1, Con{+q2, Con{+q3, Con{+q4, Con{+q5, Con{+q6, Con{+q7, Con{+q8, Con{+q9, Con{+q10, Nil{}}}}}}}}}}}}:
      step.q([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10], k, d, {==}, {==})
    case Con{+q0, Con{+q1, Con{+q2, Con{+q3, Con{+q4, Con{+q5, Con{+q6, Con{+q7, Con{+q8, Con{+q9, Con{+q10, Con{+q11, Nil{}}}}}}}}}}}}}:
      step.q([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11], k, d, {==}, {==})
    case Con{+q0, Con{+q1, Con{+q2, Con{+q3, Con{+q4, Con{+q5, Con{+q6, Con{+q7, Con{+q8, Con{+q9, Con{+q10, Con{+q11, Con{+q12, Nil{}}}}}}}}}}}}}}:
      step.q([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12], k, d, {==}, {==})
    case Con{+q0, Con{+q1, Con{+q2, Con{+q3, Con{+q4, Con{+q5, Con{+q6, Con{+q7, Con{+q8, Con{+q9, Con{+q10, Con{+q11, Con{+q12, Con{+q13, Nil{}}}}}}}}}}}}}}}:
      step.q([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13], k, d, {==}, {==})
    case Con{+q0, Con{+q1, Con{+q2, Con{+q3, Con{+q4, Con{+q5, Con{+q6, Con{+q7, Con{+q8, Con{+q9, Con{+q10, Con{+q11, Con{+q12, Con{+q13, Con{+q14, Nil{}}}}}}}}}}}}}}}}:
      step.q([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14], k, d, {==}, {==})
    case Con{+q0, Con{+q1, Con{+q2, Con{+q3, Con{+q4, Con{+q5, Con{+q6, Con{+q7, Con{+q8, Con{+q9, Con{+q10, Con{+q11, Con{+q12, Con{+q13, Con{+q14, Con{+q15, Nil{}}}}}}}}}}}}}}}}}:
      step.q([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15], k, d, {==}, {==})
    case Con{+q0, Con{+q1, Con{+q2, Con{+q3, Con{+q4, Con{+q5, Con{+q6, Con{+q7, Con{+q8, Con{+q9, Con{+q10, Con{+q11, Con{+q12, Con{+q13, Con{+q14, Con{+q15, Con{+q16, Nil{}}}}}}}}}}}}}}}}}}:
      step.q([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16], k, d, {==}, {==})
    case Con{+q0, Con{+q1, Con{+q2, Con{+q3, Con{+q4, Con{+q5, Con{+q6, Con{+q7, Con{+q8, Con{+q9, Con{+q10, Con{+q11, Con{+q12, Con{+q13, Con{+q14, Con{+q15, Con{+q16, Con{+q17, +r17}}}}}}}}}}}}}}}}}}:
      Kt.ff(Step(Con{q0, Con{q1, Con{q2, Con{q3, Con{q4, Con{q5, Con{q6, Con{q7, Con{q8, Con{q9, Con{q10, Con{q11, Con{q12, Con{q13, Con{q14, Con{q15, Con{q16, Con{q17, r17}}}}}}}}}}}}}}}}}}, k, d), few)

def last(i: Nat, +k: List<&2, Word(8n)>, +d: Bool, few: {Nat.is_le(1n+i, Nu.n19()) == True{} : Bool}) -> Last(i, k, d):
  match i:
    case 0n:
      last.q(0n, k, d, {==}, {==})
    case 1n:
      last.q(1n, k, d, {==}, {==})
    case 2n:
      last.q(2n, k, d, {==}, {==})
    case 3n:
      last.q(3n, k, d, {==}, {==})
    case 4n:
      last.q(4n, k, d, {==}, {==})
    case 5n:
      last.q(5n, k, d, {==}, {==})
    case 6n:
      last.q(6n, k, d, {==}, {==})
    case 7n:
      last.q(7n, k, d, {==}, {==})
    case 8n:
      last.q(8n, k, d, {==}, {==})
    case 9n:
      last.q(9n, k, d, {==}, {==})
    case 10n:
      last.q(10n, k, d, {==}, {==})
    case 11n:
      last.q(11n, k, d, {==}, {==})
    case 12n:
      last.q(12n, k, d, {==}, {==})
    case 13n:
      last.q(13n, k, d, {==}, {==})
    case 14n:
      last.q(14n, k, d, {==}, {==})
    case 15n:
      last.q(15n, k, d, {==}, {==})
    case 16n:
      last.q(Nu.n16(), k, d, {==}, {==})
    case 17n:
      last.q(Nu.n17(), k, d, {==}, {==})
    case 18n:
      last.q(Nu.n18(), k, d, {==}, {==})
    case 19n++r:
      Kt.ff(Last(19n+r, k, d), few)

def call(ds: Bools(), +q0: Bool, +k: List<&2, Word(8n)>, few: {Nat.is_le(List.length(&2, Bool, ds), Nu.n18()) == True{} : Bool}) -> Call(Con{q0, ds}, k):
  match ds:
    case Nil{}:
      call.quick([q0], k, {==})
    case Con{+q1, Nil{}}:
      call.quick([q0, q1], k, {==})
    case Con{+q1, Con{+q2, Nil{}}}:
      call.quick([q0, q1, q2], k, {==})
    case Con{+q1, Con{+q2, Con{+q3, Nil{}}}}:
      call.quick([q0, q1, q2, q3], k, {==})
    case Con{+q1, Con{+q2, Con{+q3, Con{+q4, Nil{}}}}}:
      call.quick([q0, q1, q2, q3, q4], k, {==})
    case Con{+q1, Con{+q2, Con{+q3, Con{+q4, Con{+q5, Nil{}}}}}}:
      call.quick([q0, q1, q2, q3, q4, q5], k, {==})
    case Con{+q1, Con{+q2, Con{+q3, Con{+q4, Con{+q5, Con{+q6, Nil{}}}}}}}:
      call.quick([q0, q1, q2, q3, q4, q5, q6], k, {==})
    case Con{+q1, Con{+q2, Con{+q3, Con{+q4, Con{+q5, Con{+q6, Con{+q7, Nil{}}}}}}}}:
      call.quick([q0, q1, q2, q3, q4, q5, q6, q7], k, {==})
    case Con{+q1, Con{+q2, Con{+q3, Con{+q4, Con{+q5, Con{+q6, Con{+q7, Con{+q8, Nil{}}}}}}}}}:
      call.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8], k, {==})
    case Con{+q1, Con{+q2, Con{+q3, Con{+q4, Con{+q5, Con{+q6, Con{+q7, Con{+q8, Con{+q9, Nil{}}}}}}}}}}:
      call.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9], k, {==})
    case Con{+q1, Con{+q2, Con{+q3, Con{+q4, Con{+q5, Con{+q6, Con{+q7, Con{+q8, Con{+q9, Con{+q10, Nil{}}}}}}}}}}}:
      call.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10], k, {==})
    case Con{+q1, Con{+q2, Con{+q3, Con{+q4, Con{+q5, Con{+q6, Con{+q7, Con{+q8, Con{+q9, Con{+q10, Con{+q11, Nil{}}}}}}}}}}}}:
      call.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11], k, {==})
    case Con{+q1, Con{+q2, Con{+q3, Con{+q4, Con{+q5, Con{+q6, Con{+q7, Con{+q8, Con{+q9, Con{+q10, Con{+q11, Con{+q12, Nil{}}}}}}}}}}}}}:
      call.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12], k, {==})
    case Con{+q1, Con{+q2, Con{+q3, Con{+q4, Con{+q5, Con{+q6, Con{+q7, Con{+q8, Con{+q9, Con{+q10, Con{+q11, Con{+q12, Con{+q13, Nil{}}}}}}}}}}}}}}:
      call.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13], k, {==})
    case Con{+q1, Con{+q2, Con{+q3, Con{+q4, Con{+q5, Con{+q6, Con{+q7, Con{+q8, Con{+q9, Con{+q10, Con{+q11, Con{+q12, Con{+q13, Con{+q14, Nil{}}}}}}}}}}}}}}}:
      call.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14], k, {==})
    case Con{+q1, Con{+q2, Con{+q3, Con{+q4, Con{+q5, Con{+q6, Con{+q7, Con{+q8, Con{+q9, Con{+q10, Con{+q11, Con{+q12, Con{+q13, Con{+q14, Con{+q15, Nil{}}}}}}}}}}}}}}}}:
      call.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15], k, {==})
    case Con{+q1, Con{+q2, Con{+q3, Con{+q4, Con{+q5, Con{+q6, Con{+q7, Con{+q8, Con{+q9, Con{+q10, Con{+q11, Con{+q12, Con{+q13, Con{+q14, Con{+q15, Con{+q16, Nil{}}}}}}}}}}}}}}}}}:
      call.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16], k, {==})
    case Con{+q1, Con{+q2, Con{+q3, Con{+q4, Con{+q5, Con{+q6, Con{+q7, Con{+q8, Con{+q9, Con{+q10, Con{+q11, Con{+q12, Con{+q13, Con{+q14, Con{+q15, Con{+q16, Con{+q17, Nil{}}}}}}}}}}}}}}}}}}:
      call.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17], k, {==})
    case Con{+q1, Con{+q2, Con{+q3, Con{+q4, Con{+q5, Con{+q6, Con{+q7, Con{+q8, Con{+q9, Con{+q10, Con{+q11, Con{+q12, Con{+q13, Con{+q14, Con{+q15, Con{+q16, Con{+q17, Con{+q18, Nil{}}}}}}}}}}}}}}}}}}}:
      call.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18], k, {==})
    case Con{+q1, Con{+q2, Con{+q3, Con{+q4, Con{+q5, Con{+q6, Con{+q7, Con{+q8, Con{+q9, Con{+q10, Con{+q11, Con{+q12, Con{+q13, Con{+q14, Con{+q15, Con{+q16, Con{+q17, Con{+q18, Con{+q19, +r18}}}}}}}}}}}}}}}}}}}:
      Kt.ff(Call(Con{q0, Con{q1, Con{q2, Con{q3, Con{q4, Con{q5, Con{q6, Con{q7, Con{q8, Con{q9, Con{q10, Con{q11, Con{q12, Con{q13, Con{q14, Con{q15, Con{q16, Con{q17, Con{q18, Con{q19, r18}}}}}}}}}}}}}}}}}}}}, k), few)

# The sides
# ---------

# at most what the value blocks take, for n arguments from the i-th one on
def One.most(p: Nat, +i: Nat) -> Nat:
  match p:
    case 0n:
      Nat.add(Nat.add(Nu.n20(), Nat.mul(6n, i)), Nat.sub(i, 15n))
    case 1n+_:
      Most.step(i)

def Vals.most(n: Nat, +i: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+(+p):
      Nat.add(One.most(p, i), Vals.most(p, 1n+i))

# the block for the argument after the arguments ds; rest: those after it; all: all of them
def val(rest: Bools(), +ds: Bools(), +d: Bool, +i: Nat, +all: Bools(), +k: List<&2, Word(8n)>, +ei: {List.length(&2, Bool, ds) == i : Nat}, +ea: {List.append(&2, Bool, ds, Con{d, rest}) == all : Bools()}, +few: {Nat.is_le(1n+Nat.add(List.length(&2, Bool, rest), i), Nu.n19()) == True{} : Bool}) ->
  Light(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fa.Val.code(Fa.Bools.is_nil(rest), k, i, all)}, One.most(List.length(&2, Bool, rest), i)):
  match rest:
    case Nil{}:
      last(i, k, d, few)
    case Con{+e, +es}:
      %ea : Light(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fa.Args.code(k, _, Fa.Vals.atoms(i), 1n+i)}, Most.step(i))
      %code.cut(k, ds, d, Con{e, es}, Fa.Vals.atoms(i), 1n+i, (%Equal.sym(Nat, List.length(&2, Bool, ds), i, ei) : {List.length(&2, Fl.Atom, Fa.Vals.atoms(i)) == 1n+_ : Nat}; levels.len(i, 1n) : {List.length(&2, Fl.Atom, Fa.Vals.atoms(i)) == 1n+List.length(&2, Bool, ds) : Nat})) :
        Light(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, _}, Most.step(i))
      %ei : Light(Fl.Block{Nt.Fn.value(k, _), Fl.Way.fun{d}, 1n+_, Fa.Args.code(k, List.append(&2, Bool, ds, [d]), Fa.Vals.atoms(_), 1n+_)}, Most.step(_))
      step(ds, k, d, (%Equal.sym(Nat, List.length(&2, Bool, ds), i, ei) : {Nat.is_le(2n+_, Nu.n19()) == True{} : Bool}; Kt.le.trans(2n+i, 2n+Nat.add(List.length(&2, Bool, es), i), Nu.n19(), (%Kt.add.comm(i, List.length(&2, Bool, es)) : {Nat.is_le(2n+i, 2n+_) == True{} : Bool}; Kt.le.add(i, List.length(&2, Bool, es)) : {Nat.is_le(2n+i, 2n+Nat.add(List.length(&2, Bool, es), i)) == True{} : Bool}), few) :
        {Nat.is_le(2n+List.length(&2, Bool, ds), Nu.n19()) == True{} : Bool}))

def vals(rest: Bools(), +ds: Bools(), +i: Nat, +all: Bools(), +k: List<&2, Word(8n)>, +ei: {List.length(&2, Bool, ds) == i : Nat}, +ea: {List.append(&2, Bool, ds, rest) == all : Bools()}, +few: {Nat.is_le(Nat.add(List.length(&2, Bool, rest), i), Nu.n19()) == True{} : Bool}) ->
  {Nat.is_le(Lo.Sum(Fa.Vals.blocks(rest, k, i, all)), Vals.most(List.length(&2, Bool, rest), i)) == True{} : Bool}:
  match rest:
    case Nil{}:
      {==}
    case Con{+d, +es}:
      le.both(Lo.Fun.load(Sl.Block.fun(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fa.Val.code(Fa.Bools.is_nil(es), k, i, all)})), One.most(List.length(&2, Bool, es), i), Lo.Sum(Fa.Vals.blocks(es, k, 1n+i, all)), Vals.most(List.length(&2, Bool, es), 1n+i),
        val(es, ds, d, i, all, k, ei, ea, few),
        vals(es, List.append(&2, Bool, ds, [d]), 1n+i, all, k, Equal.trans(Nat, List.length(&2, Bool, List.append(&2, Bool, ds, [d])), 1n+List.length(&2, Bool, ds), 1n+i, Ls.len.snoc(Bool, ds, d), Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Bool, ds), i, ei)),
          Equal.trans(Bools(), List.append(&2, Bool, List.append(&2, Bool, ds, [d]), es), List.append(&2, Bool, ds, Con{d, es}), all, Kt.app.assoc(Bool, ds, [d], es), ea),
          (%Equal.sym(Nat, Nat.add(List.length(&2, Bool, es), 1n+i), 1n+Nat.add(List.length(&2, Bool, es), i), Kt.add.succ(List.length(&2, Bool, es), i)) : {Nat.is_le(_, Nu.n19()) == True{} : Bool}; few)))

# both sides with 1 + l arguments stay below the bound of the law
def Fits(+l: Nat) -> Data:
  {Nat.is_le(Nat.add(Nat.add(Most.call(1n+l), 0n), Vals.most(1n+l, 0n)), Nat.add(Nu.n1060(), Nat.mul(Nu.n279(), l))) == True{} : Bool}

def fits(l: Nat, few: {Nat.is_le(l, Nu.n18()) == True{} : Bool}) -> Fits(l):
  match l:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      {==}
    case 12n:
      {==}
    case 13n:
      {==}
    case 14n:
      {==}
    case 15n:
      {==}
    case 16n:
      {==}
    case 17n:
      {==}
    case 18n:
      {==}
    case 19n++r:
      Kt.ff(Fits(19n+r), few)

# LAW
def prw.sides(ns, k, dead, c, q, qs, few):
  +small = {few : {Nat.is_le(List.length(&2, Bool, qs), Nu.n18()) == True{} : Bool}}
  +ds = {Con{q, qs} : Bools()}
  +d = {Cd.Def.fun{k, dead, c} : Cd.Def}
  +n = Nat.add(Nu.n1060(), Nat.mul(Nu.n279(), List.length(&2, Bool, qs)))
  +b = {Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, List.length(&2, Bool, ds), Fa.Args.code(k, ds, Fa.Atoms.levels(List.length(&2, Bool, ds), 0n), List.length(&2, Bool, ds))} : Fl.Block}
  %Equal.sym(Nat, prw.Blocks.load(Fa.Def.call(ns, ds, d)), Lo.Sum(Fa.Def.call(ns, ds, d)), Lo.load(Fa.Def.call(ns, ds, d))) : {Nat.is_le(Nat.add(_, prw.Blocks.load(Fa.Def.value(ds, d))), n) == True{} : Bool}
  %Equal.sym(Nat, prw.Blocks.load(Fa.Def.value(ds, d)), Lo.Sum(Fa.Def.value(ds, d)), Lo.load(Fa.Def.value(ds, d))) : {Nat.is_le(Nat.add(Lo.Sum(Fa.Def.call(ns, ds, d)), _), n) == True{} : Bool}
  Kt.le.trans(Nat.add(Lo.Sum([b]), Lo.Sum(Fa.Vals.blocks(ds, k, 0n, ds))), Nat.add(Nat.add(Most.call(1n+List.length(&2, Bool, qs)), 0n), Vals.most(1n+List.length(&2, Bool, qs), 0n)), n,
    le.both(Lo.Sum([b]), Nat.add(Most.call(1n+List.length(&2, Bool, qs)), 0n), Lo.Sum(Fa.Vals.blocks(ds, k, 0n, ds)), Vals.most(1n+List.length(&2, Bool, qs), 0n),
      le.both(Lo.Fun.load(Sl.Block.fun(b)), Most.call(1n+List.length(&2, Bool, qs)), 0n, 0n, call(qs, q, k, small), {==}),
      vals(ds, Nil{}, 0n, ds, k, {==}, {==}, (%Equal.sym(Nat, Nat.add(List.length(&2, Bool, qs), 0n), List.length(&2, Bool, qs), Kt.add.zero(List.length(&2, Bool, qs))) : {Nat.is_le(1n+_, Nu.n19()) == True{} : Bool}; small))),
    fits(List.length(&2, Bool, qs), small))
