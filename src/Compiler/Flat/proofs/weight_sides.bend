# flat: the small sides of a function
# ===================================
#
# The call side and the value side of a function take at most 19 arguments at once. The code of
# such a block is known but for the name of the function and the kinds of its arguments, and
# these do not change its bytes. So the load of each block evaluates, for each count of
# arguments (Step, Last, Call), and the sides are the sum of them.

import Base
import ../../shared/wasm/kit.bend as Kt
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Select/impl.bend as Sl
import ../../Emit/impl.bend as Em
import ../impl.bend as Fa
import ../../Build/proofs/status_code.bend as Sc
import ./weight_spec.bend as Ws
import ./weight_load.bend as Lo

# LAW
def Ws.fixed(k):
  %Equal.sym(Nat, Ws.Blocks.load(Ws.Fixed.blocks(k)), Lo.Sum(Ws.Fixed.blocks(k)), Lo.load(Ws.Fixed.blocks(k))) : {Nat.is_le(_, 310n) == True{} : Bool}
  %Lo.sum.quick(Ws.Fixed.blocks(k)) : {Nat.is_le(_, 310n) == True{} : Bool}
  {==}

# Lists of arguments
# ------------------

def Bools() -> Data:
  List<&2, Bool>

def length.more(ds: Bools(), +d: Bool) -> {List.length(&2, Bool, List.append(&2, Bool, ds, [d])) == 1n+List.length(&2, Bool, ds) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Bool, List.append(&2, Bool, rest, [d])), 1n+List.length(&2, Bool, rest), length.more(rest, d))

def append.more(ds: Bools(), +d: Bool, +es: Bools()) -> {List.append(&2, Bool, List.append(&2, Bool, ds, [d]), es) == List.append(&2, Bool, ds, Con{d, es}) : Bools()}:
  match ds:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(Bools(), Bools(), t => Con{x, t}, List.append(&2, Bool, List.append(&2, Bool, rest, [d]), es), List.append(&2, Bool, rest, Con{d, es}), append.more(rest, d, es))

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

# the function of the block b takes at most n
def Light(b: Fl.Block, n: Nat) -> Data:
  {Nat.is_le(Lo.Fun.load(Sl.Block.fun(b)), n) == True{} : Bool}

# the value of k with the arguments ds, which waits for one of the kind d, and for more after it
def Step(+ds: Bools(), +k: List<&2, Word(8n)>, +d: Bool) -> Data:
  Light(Fl.Block{Nt.Fn.value(k, List.length(&2, Bool, ds)), Fl.Way.fun{d}, 1n+List.length(&2, Bool, ds), Fa.Args.code(k, List.append(&2, Bool, ds, [d]), Fa.Vals.atoms(List.length(&2, Bool, ds)), 1n+List.length(&2, Bool, ds))}, Nat.add(Nat.add(81n, Nat.mul(26n, List.length(&2, Bool, ds))), Nat.sub(List.length(&2, Bool, ds), 14n)))

# the value of k with its first i arguments, which waits for the last one
def Last(+i: Nat, +k: List<&2, Word(8n)>, +d: Bool) -> Data:
  Light(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fl.Code.jump{Nt.Fn.call(k), Fa.Vals.atoms(i)}}, Nat.add(Nat.add(20n, Nat.mul(6n, i)), Nat.sub(i, 15n)))

# a call of k with the arguments ds
def Call(+ds: Bools(), +k: List<&2, Word(8n)>) -> Data:
  Light(Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, List.length(&2, Bool, ds), Fa.Args.code(k, ds, Fa.Atoms.levels(List.length(&2, Bool, ds), 0n), List.length(&2, Bool, ds))}, Nat.add(Nat.add(53n, Nat.mul(24n, List.length(&2, Bool, ds))), Nat.sub(List.length(&2, Bool, ds), 15n)))

def step.quick(+ds: Bools(), +k: List<&2, Word(8n)>, +d: Bool, h: {Nat.is_le(7n+Lo.Body.quick(Em.Fun.put(Sl.Block.fun(Fl.Block{Nt.Fn.value(k, List.length(&2, Bool, ds)), Fl.Way.fun{d}, 1n+List.length(&2, Bool, ds), Fa.Args.code(k, List.append(&2, Bool, ds, [d]), Fa.Vals.atoms(List.length(&2, Bool, ds)), 1n+List.length(&2, Bool, ds))}))), Nat.add(Nat.add(81n, Nat.mul(26n, List.length(&2, Bool, ds))), Nat.sub(List.length(&2, Bool, ds), 14n))) == True{} : Bool}) -> Step(ds, k, d):
  Lo.by.quick(Sl.Block.fun(Fl.Block{Nt.Fn.value(k, List.length(&2, Bool, ds)), Fl.Way.fun{d}, 1n+List.length(&2, Bool, ds), Fa.Args.code(k, List.append(&2, Bool, ds, [d]), Fa.Vals.atoms(List.length(&2, Bool, ds)), 1n+List.length(&2, Bool, ds))}), Nat.add(Nat.add(81n, Nat.mul(26n, List.length(&2, Bool, ds))), Nat.sub(List.length(&2, Bool, ds), 14n)), h)

def call.quick(+ds: Bools(), +k: List<&2, Word(8n)>, h: {Nat.is_le(7n+Lo.Body.quick(Em.Fun.put(Sl.Block.fun(Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, List.length(&2, Bool, ds), Fa.Args.code(k, ds, Fa.Atoms.levels(List.length(&2, Bool, ds), 0n), List.length(&2, Bool, ds))}))), Nat.add(Nat.add(53n, Nat.mul(24n, List.length(&2, Bool, ds))), Nat.sub(List.length(&2, Bool, ds), 15n))) == True{} : Bool}) -> Call(ds, k):
  Lo.by.quick(Sl.Block.fun(Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, List.length(&2, Bool, ds), Fa.Args.code(k, ds, Fa.Atoms.levels(List.length(&2, Bool, ds), 0n), List.length(&2, Bool, ds))}), Nat.add(Nat.add(53n, Nat.mul(24n, List.length(&2, Bool, ds))), Nat.sub(List.length(&2, Bool, ds), 15n)), h)

def step0(+k: List<&2, Word(8n)>, +d: Bool) -> Step(Nil{}, k, d):
  match d:
    case True{}:
      step.quick(Nil{}, k, True{}, {==})
    case False{}:
      step.quick(Nil{}, k, False{}, {==})

def step1(+k: List<&2, Word(8n)>, +q0: Bool, +d: Bool) -> Step([q0], k, d):
  match d:
    case True{}:
      step.quick([q0], k, True{}, {==})
    case False{}:
      step.quick([q0], k, False{}, {==})

def step2(+k: List<&2, Word(8n)>, +q0: Bool, +q1: Bool, +d: Bool) -> Step([q0, q1], k, d):
  match d:
    case True{}:
      step.quick([q0, q1], k, True{}, {==})
    case False{}:
      step.quick([q0, q1], k, False{}, {==})

def step3(+k: List<&2, Word(8n)>, +q0: Bool, +q1: Bool, +q2: Bool, +d: Bool) -> Step([q0, q1, q2], k, d):
  match d:
    case True{}:
      step.quick([q0, q1, q2], k, True{}, {==})
    case False{}:
      step.quick([q0, q1, q2], k, False{}, {==})

def step4(+k: List<&2, Word(8n)>, +q0: Bool, +q1: Bool, +q2: Bool, +q3: Bool, +d: Bool) -> Step([q0, q1, q2, q3], k, d):
  match d:
    case True{}:
      step.quick([q0, q1, q2, q3], k, True{}, {==})
    case False{}:
      step.quick([q0, q1, q2, q3], k, False{}, {==})

def step5(+k: List<&2, Word(8n)>, +q0: Bool, +q1: Bool, +q2: Bool, +q3: Bool, +q4: Bool, +d: Bool) -> Step([q0, q1, q2, q3, q4], k, d):
  match d:
    case True{}:
      step.quick([q0, q1, q2, q3, q4], k, True{}, {==})
    case False{}:
      step.quick([q0, q1, q2, q3, q4], k, False{}, {==})

def step6(+k: List<&2, Word(8n)>, +q0: Bool, +q1: Bool, +q2: Bool, +q3: Bool, +q4: Bool, +q5: Bool, +d: Bool) -> Step([q0, q1, q2, q3, q4, q5], k, d):
  match d:
    case True{}:
      step.quick([q0, q1, q2, q3, q4, q5], k, True{}, {==})
    case False{}:
      step.quick([q0, q1, q2, q3, q4, q5], k, False{}, {==})

def step7(+k: List<&2, Word(8n)>, +q0: Bool, +q1: Bool, +q2: Bool, +q3: Bool, +q4: Bool, +q5: Bool, +q6: Bool, +d: Bool) -> Step([q0, q1, q2, q3, q4, q5, q6], k, d):
  match d:
    case True{}:
      step.quick([q0, q1, q2, q3, q4, q5, q6], k, True{}, {==})
    case False{}:
      step.quick([q0, q1, q2, q3, q4, q5, q6], k, False{}, {==})

def step8(+k: List<&2, Word(8n)>, +q0: Bool, +q1: Bool, +q2: Bool, +q3: Bool, +q4: Bool, +q5: Bool, +q6: Bool, +q7: Bool, +d: Bool) -> Step([q0, q1, q2, q3, q4, q5, q6, q7], k, d):
  match d:
    case True{}:
      step.quick([q0, q1, q2, q3, q4, q5, q6, q7], k, True{}, {==})
    case False{}:
      step.quick([q0, q1, q2, q3, q4, q5, q6, q7], k, False{}, {==})

def step9(+k: List<&2, Word(8n)>, +q0: Bool, +q1: Bool, +q2: Bool, +q3: Bool, +q4: Bool, +q5: Bool, +q6: Bool, +q7: Bool, +q8: Bool, +d: Bool) -> Step([q0, q1, q2, q3, q4, q5, q6, q7, q8], k, d):
  match d:
    case True{}:
      step.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8], k, True{}, {==})
    case False{}:
      step.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8], k, False{}, {==})

def step10(+k: List<&2, Word(8n)>, +q0: Bool, +q1: Bool, +q2: Bool, +q3: Bool, +q4: Bool, +q5: Bool, +q6: Bool, +q7: Bool, +q8: Bool, +q9: Bool, +d: Bool) -> Step([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9], k, d):
  match d:
    case True{}:
      step.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9], k, True{}, {==})
    case False{}:
      step.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9], k, False{}, {==})

def step11(+k: List<&2, Word(8n)>, +q0: Bool, +q1: Bool, +q2: Bool, +q3: Bool, +q4: Bool, +q5: Bool, +q6: Bool, +q7: Bool, +q8: Bool, +q9: Bool, +q10: Bool, +d: Bool) -> Step([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10], k, d):
  match d:
    case True{}:
      step.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10], k, True{}, {==})
    case False{}:
      step.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10], k, False{}, {==})

def step12(+k: List<&2, Word(8n)>, +q0: Bool, +q1: Bool, +q2: Bool, +q3: Bool, +q4: Bool, +q5: Bool, +q6: Bool, +q7: Bool, +q8: Bool, +q9: Bool, +q10: Bool, +q11: Bool, +d: Bool) -> Step([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11], k, d):
  match d:
    case True{}:
      step.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11], k, True{}, {==})
    case False{}:
      step.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11], k, False{}, {==})

def step13(+k: List<&2, Word(8n)>, +q0: Bool, +q1: Bool, +q2: Bool, +q3: Bool, +q4: Bool, +q5: Bool, +q6: Bool, +q7: Bool, +q8: Bool, +q9: Bool, +q10: Bool, +q11: Bool, +q12: Bool, +d: Bool) -> Step([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12], k, d):
  match d:
    case True{}:
      step.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12], k, True{}, {==})
    case False{}:
      step.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12], k, False{}, {==})

def step14(+k: List<&2, Word(8n)>, +q0: Bool, +q1: Bool, +q2: Bool, +q3: Bool, +q4: Bool, +q5: Bool, +q6: Bool, +q7: Bool, +q8: Bool, +q9: Bool, +q10: Bool, +q11: Bool, +q12: Bool, +q13: Bool, +d: Bool) -> Step([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13], k, d):
  match d:
    case True{}:
      step.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13], k, True{}, {==})
    case False{}:
      step.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13], k, False{}, {==})

def step15(+k: List<&2, Word(8n)>, +q0: Bool, +q1: Bool, +q2: Bool, +q3: Bool, +q4: Bool, +q5: Bool, +q6: Bool, +q7: Bool, +q8: Bool, +q9: Bool, +q10: Bool, +q11: Bool, +q12: Bool, +q13: Bool, +q14: Bool, +d: Bool) -> Step([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14], k, d):
  match d:
    case True{}:
      step.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14], k, True{}, {==})
    case False{}:
      step.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14], k, False{}, {==})

def step16(+k: List<&2, Word(8n)>, +q0: Bool, +q1: Bool, +q2: Bool, +q3: Bool, +q4: Bool, +q5: Bool, +q6: Bool, +q7: Bool, +q8: Bool, +q9: Bool, +q10: Bool, +q11: Bool, +q12: Bool, +q13: Bool, +q14: Bool, +q15: Bool, +d: Bool) -> Step([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15], k, d):
  match d:
    case True{}:
      step.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15], k, True{}, {==})
    case False{}:
      step.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15], k, False{}, {==})

def step17(+k: List<&2, Word(8n)>, +q0: Bool, +q1: Bool, +q2: Bool, +q3: Bool, +q4: Bool, +q5: Bool, +q6: Bool, +q7: Bool, +q8: Bool, +q9: Bool, +q10: Bool, +q11: Bool, +q12: Bool, +q13: Bool, +q14: Bool, +q15: Bool, +q16: Bool, +d: Bool) -> Step([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16], k, d):
  match d:
    case True{}:
      step.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16], k, True{}, {==})
    case False{}:
      step.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16], k, False{}, {==})

def step(ds: Bools(), +k: List<&2, Word(8n)>, +d: Bool, few: {Nat.is_le(2n+List.length(&2, Bool, ds), 19n) == True{} : Bool}) -> Step(ds, k, d):
  match ds:
    case Nil{}:
      step0(k, d)
    case Con{+q0, r0}:
      match r0:
        case Nil{}:
          step1(k, q0, d)
        case Con{+q1, r1}:
          match r1:
            case Nil{}:
              step2(k, q0, q1, d)
            case Con{+q2, r2}:
              match r2:
                case Nil{}:
                  step3(k, q0, q1, q2, d)
                case Con{+q3, r3}:
                  match r3:
                    case Nil{}:
                      step4(k, q0, q1, q2, q3, d)
                    case Con{+q4, r4}:
                      match r4:
                        case Nil{}:
                          step5(k, q0, q1, q2, q3, q4, d)
                        case Con{+q5, r5}:
                          match r5:
                            case Nil{}:
                              step6(k, q0, q1, q2, q3, q4, q5, d)
                            case Con{+q6, r6}:
                              match r6:
                                case Nil{}:
                                  step7(k, q0, q1, q2, q3, q4, q5, q6, d)
                                case Con{+q7, r7}:
                                  match r7:
                                    case Nil{}:
                                      step8(k, q0, q1, q2, q3, q4, q5, q6, q7, d)
                                    case Con{+q8, r8}:
                                      match r8:
                                        case Nil{}:
                                          step9(k, q0, q1, q2, q3, q4, q5, q6, q7, q8, d)
                                        case Con{+q9, r9}:
                                          match r9:
                                            case Nil{}:
                                              step10(k, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, d)
                                            case Con{+q10, r10}:
                                              match r10:
                                                case Nil{}:
                                                  step11(k, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, d)
                                                case Con{+q11, r11}:
                                                  match r11:
                                                    case Nil{}:
                                                      step12(k, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, d)
                                                    case Con{+q12, r12}:
                                                      match r12:
                                                        case Nil{}:
                                                          step13(k, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, d)
                                                        case Con{+q13, r13}:
                                                          match r13:
                                                            case Nil{}:
                                                              step14(k, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, d)
                                                            case Con{+q14, r14}:
                                                              match r14:
                                                                case Nil{}:
                                                                  step15(k, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, d)
                                                                case Con{+q15, r15}:
                                                                  match r15:
                                                                    case Nil{}:
                                                                      step16(k, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, d)
                                                                    case Con{+q16, r16}:
                                                                      match r16:
                                                                        case Nil{}:
                                                                          step17(k, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, d)
                                                                        case Con{+q17, +r17}:
                                                                          Kt.ff(Step(Con{q0, Con{q1, Con{q2, Con{q3, Con{q4, Con{q5, Con{q6, Con{q7, Con{q8, Con{q9, Con{q10, Con{q11, Con{q12, Con{q13, Con{q14, Con{q15, Con{q16, Con{q17, r17}}}}}}}}}}}}}}}}}}, k, d), few)

def last0(+k: List<&2, Word(8n)>, +d: Bool) -> Last(0n, k, d):
  match d:
    case True{}:
      {==}
    case False{}:
      {==}

def last1(+k: List<&2, Word(8n)>, +d: Bool) -> Last(1n, k, d):
  match d:
    case True{}:
      {==}
    case False{}:
      {==}

def last2(+k: List<&2, Word(8n)>, +d: Bool) -> Last(2n, k, d):
  match d:
    case True{}:
      {==}
    case False{}:
      {==}

def last3(+k: List<&2, Word(8n)>, +d: Bool) -> Last(3n, k, d):
  match d:
    case True{}:
      {==}
    case False{}:
      {==}

def last4(+k: List<&2, Word(8n)>, +d: Bool) -> Last(4n, k, d):
  match d:
    case True{}:
      {==}
    case False{}:
      {==}

def last5(+k: List<&2, Word(8n)>, +d: Bool) -> Last(5n, k, d):
  match d:
    case True{}:
      {==}
    case False{}:
      {==}

def last6(+k: List<&2, Word(8n)>, +d: Bool) -> Last(6n, k, d):
  match d:
    case True{}:
      {==}
    case False{}:
      {==}

def last7(+k: List<&2, Word(8n)>, +d: Bool) -> Last(7n, k, d):
  match d:
    case True{}:
      {==}
    case False{}:
      {==}

def last8(+k: List<&2, Word(8n)>, +d: Bool) -> Last(8n, k, d):
  match d:
    case True{}:
      {==}
    case False{}:
      {==}

def last9(+k: List<&2, Word(8n)>, +d: Bool) -> Last(9n, k, d):
  match d:
    case True{}:
      {==}
    case False{}:
      {==}

def last10(+k: List<&2, Word(8n)>, +d: Bool) -> Last(10n, k, d):
  match d:
    case True{}:
      {==}
    case False{}:
      {==}

def last11(+k: List<&2, Word(8n)>, +d: Bool) -> Last(11n, k, d):
  match d:
    case True{}:
      {==}
    case False{}:
      {==}

def last12(+k: List<&2, Word(8n)>, +d: Bool) -> Last(12n, k, d):
  match d:
    case True{}:
      {==}
    case False{}:
      {==}

def last13(+k: List<&2, Word(8n)>, +d: Bool) -> Last(13n, k, d):
  match d:
    case True{}:
      {==}
    case False{}:
      {==}

def last14(+k: List<&2, Word(8n)>, +d: Bool) -> Last(14n, k, d):
  match d:
    case True{}:
      {==}
    case False{}:
      {==}

def last15(+k: List<&2, Word(8n)>, +d: Bool) -> Last(15n, k, d):
  match d:
    case True{}:
      {==}
    case False{}:
      {==}

def last16(+k: List<&2, Word(8n)>, +d: Bool) -> Last(16n, k, d):
  match d:
    case True{}:
      {==}
    case False{}:
      {==}

def last17(+k: List<&2, Word(8n)>, +d: Bool) -> Last(17n, k, d):
  match d:
    case True{}:
      {==}
    case False{}:
      {==}

def last18(+k: List<&2, Word(8n)>, +d: Bool) -> Last(18n, k, d):
  match d:
    case True{}:
      {==}
    case False{}:
      {==}

def last(i: Nat, +k: List<&2, Word(8n)>, +d: Bool, few: {Nat.is_le(1n+i, 19n) == True{} : Bool}) -> Last(i, k, d):
  match i:
    case 0n:
      last0(k, d)
    case 1n+r0:
      match r0:
        case 0n:
          last1(k, d)
        case 1n+r1:
          match r1:
            case 0n:
              last2(k, d)
            case 1n+r2:
              match r2:
                case 0n:
                  last3(k, d)
                case 1n+r3:
                  match r3:
                    case 0n:
                      last4(k, d)
                    case 1n+r4:
                      match r4:
                        case 0n:
                          last5(k, d)
                        case 1n+r5:
                          match r5:
                            case 0n:
                              last6(k, d)
                            case 1n+r6:
                              match r6:
                                case 0n:
                                  last7(k, d)
                                case 1n+r7:
                                  match r7:
                                    case 0n:
                                      last8(k, d)
                                    case 1n+r8:
                                      match r8:
                                        case 0n:
                                          last9(k, d)
                                        case 1n+r9:
                                          match r9:
                                            case 0n:
                                              last10(k, d)
                                            case 1n+r10:
                                              match r10:
                                                case 0n:
                                                  last11(k, d)
                                                case 1n+r11:
                                                  match r11:
                                                    case 0n:
                                                      last12(k, d)
                                                    case 1n+r12:
                                                      match r12:
                                                        case 0n:
                                                          last13(k, d)
                                                        case 1n+r13:
                                                          match r13:
                                                            case 0n:
                                                              last14(k, d)
                                                            case 1n+r14:
                                                              match r14:
                                                                case 0n:
                                                                  last15(k, d)
                                                                case 1n+r15:
                                                                  match r15:
                                                                    case 0n:
                                                                      last16(k, d)
                                                                    case 1n+r16:
                                                                      match r16:
                                                                        case 0n:
                                                                          last17(k, d)
                                                                        case 1n+r17:
                                                                          match r17:
                                                                            case 0n:
                                                                              last18(k, d)
                                                                            case 1n++r18:
                                                                              Kt.ff(Last(19n+r18, k, d), few)

def call1(+k: List<&2, Word(8n)>, +q0: Bool) -> Call([q0], k):
  call.quick([q0], k, {==})

def call2(+k: List<&2, Word(8n)>, +q0: Bool, +q1: Bool) -> Call([q0, q1], k):
  call.quick([q0, q1], k, {==})

def call3(+k: List<&2, Word(8n)>, +q0: Bool, +q1: Bool, +q2: Bool) -> Call([q0, q1, q2], k):
  call.quick([q0, q1, q2], k, {==})

def call4(+k: List<&2, Word(8n)>, +q0: Bool, +q1: Bool, +q2: Bool, +q3: Bool) -> Call([q0, q1, q2, q3], k):
  call.quick([q0, q1, q2, q3], k, {==})

def call5(+k: List<&2, Word(8n)>, +q0: Bool, +q1: Bool, +q2: Bool, +q3: Bool, +q4: Bool) -> Call([q0, q1, q2, q3, q4], k):
  call.quick([q0, q1, q2, q3, q4], k, {==})

def call6(+k: List<&2, Word(8n)>, +q0: Bool, +q1: Bool, +q2: Bool, +q3: Bool, +q4: Bool, +q5: Bool) -> Call([q0, q1, q2, q3, q4, q5], k):
  call.quick([q0, q1, q2, q3, q4, q5], k, {==})

def call7(+k: List<&2, Word(8n)>, +q0: Bool, +q1: Bool, +q2: Bool, +q3: Bool, +q4: Bool, +q5: Bool, +q6: Bool) -> Call([q0, q1, q2, q3, q4, q5, q6], k):
  call.quick([q0, q1, q2, q3, q4, q5, q6], k, {==})

def call8(+k: List<&2, Word(8n)>, +q0: Bool, +q1: Bool, +q2: Bool, +q3: Bool, +q4: Bool, +q5: Bool, +q6: Bool, +q7: Bool) -> Call([q0, q1, q2, q3, q4, q5, q6, q7], k):
  call.quick([q0, q1, q2, q3, q4, q5, q6, q7], k, {==})

def call9(+k: List<&2, Word(8n)>, +q0: Bool, +q1: Bool, +q2: Bool, +q3: Bool, +q4: Bool, +q5: Bool, +q6: Bool, +q7: Bool, +q8: Bool) -> Call([q0, q1, q2, q3, q4, q5, q6, q7, q8], k):
  call.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8], k, {==})

def call10(+k: List<&2, Word(8n)>, +q0: Bool, +q1: Bool, +q2: Bool, +q3: Bool, +q4: Bool, +q5: Bool, +q6: Bool, +q7: Bool, +q8: Bool, +q9: Bool) -> Call([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9], k):
  call.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9], k, {==})

def call11(+k: List<&2, Word(8n)>, +q0: Bool, +q1: Bool, +q2: Bool, +q3: Bool, +q4: Bool, +q5: Bool, +q6: Bool, +q7: Bool, +q8: Bool, +q9: Bool, +q10: Bool) -> Call([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10], k):
  call.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10], k, {==})

def call12(+k: List<&2, Word(8n)>, +q0: Bool, +q1: Bool, +q2: Bool, +q3: Bool, +q4: Bool, +q5: Bool, +q6: Bool, +q7: Bool, +q8: Bool, +q9: Bool, +q10: Bool, +q11: Bool) -> Call([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11], k):
  call.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11], k, {==})

def call13(+k: List<&2, Word(8n)>, +q0: Bool, +q1: Bool, +q2: Bool, +q3: Bool, +q4: Bool, +q5: Bool, +q6: Bool, +q7: Bool, +q8: Bool, +q9: Bool, +q10: Bool, +q11: Bool, +q12: Bool) -> Call([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12], k):
  call.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12], k, {==})

def call14(+k: List<&2, Word(8n)>, +q0: Bool, +q1: Bool, +q2: Bool, +q3: Bool, +q4: Bool, +q5: Bool, +q6: Bool, +q7: Bool, +q8: Bool, +q9: Bool, +q10: Bool, +q11: Bool, +q12: Bool, +q13: Bool) -> Call([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13], k):
  call.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13], k, {==})

def call15(+k: List<&2, Word(8n)>, +q0: Bool, +q1: Bool, +q2: Bool, +q3: Bool, +q4: Bool, +q5: Bool, +q6: Bool, +q7: Bool, +q8: Bool, +q9: Bool, +q10: Bool, +q11: Bool, +q12: Bool, +q13: Bool, +q14: Bool) -> Call([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14], k):
  call.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14], k, {==})

def call16(+k: List<&2, Word(8n)>, +q0: Bool, +q1: Bool, +q2: Bool, +q3: Bool, +q4: Bool, +q5: Bool, +q6: Bool, +q7: Bool, +q8: Bool, +q9: Bool, +q10: Bool, +q11: Bool, +q12: Bool, +q13: Bool, +q14: Bool, +q15: Bool) -> Call([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15], k):
  call.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15], k, {==})

def call17(+k: List<&2, Word(8n)>, +q0: Bool, +q1: Bool, +q2: Bool, +q3: Bool, +q4: Bool, +q5: Bool, +q6: Bool, +q7: Bool, +q8: Bool, +q9: Bool, +q10: Bool, +q11: Bool, +q12: Bool, +q13: Bool, +q14: Bool, +q15: Bool, +q16: Bool) -> Call([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16], k):
  call.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16], k, {==})

def call18(+k: List<&2, Word(8n)>, +q0: Bool, +q1: Bool, +q2: Bool, +q3: Bool, +q4: Bool, +q5: Bool, +q6: Bool, +q7: Bool, +q8: Bool, +q9: Bool, +q10: Bool, +q11: Bool, +q12: Bool, +q13: Bool, +q14: Bool, +q15: Bool, +q16: Bool, +q17: Bool) -> Call([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17], k):
  call.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17], k, {==})

def call19(+k: List<&2, Word(8n)>, +q0: Bool, +q1: Bool, +q2: Bool, +q3: Bool, +q4: Bool, +q5: Bool, +q6: Bool, +q7: Bool, +q8: Bool, +q9: Bool, +q10: Bool, +q11: Bool, +q12: Bool, +q13: Bool, +q14: Bool, +q15: Bool, +q16: Bool, +q17: Bool, +q18: Bool) -> Call([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18], k):
  call.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18], k, {==})

def call(ds: Bools(), +q0: Bool, +k: List<&2, Word(8n)>, few: {Nat.is_le(List.length(&2, Bool, ds), 18n) == True{} : Bool}) -> Call(Con{q0, ds}, k):
  match ds:
    case Nil{}:
      call1(k, q0)
    case Con{+q1, r0}:
      match r0:
        case Nil{}:
          call2(k, q0, q1)
        case Con{+q2, r1}:
          match r1:
            case Nil{}:
              call3(k, q0, q1, q2)
            case Con{+q3, r2}:
              match r2:
                case Nil{}:
                  call4(k, q0, q1, q2, q3)
                case Con{+q4, r3}:
                  match r3:
                    case Nil{}:
                      call5(k, q0, q1, q2, q3, q4)
                    case Con{+q5, r4}:
                      match r4:
                        case Nil{}:
                          call6(k, q0, q1, q2, q3, q4, q5)
                        case Con{+q6, r5}:
                          match r5:
                            case Nil{}:
                              call7(k, q0, q1, q2, q3, q4, q5, q6)
                            case Con{+q7, r6}:
                              match r6:
                                case Nil{}:
                                  call8(k, q0, q1, q2, q3, q4, q5, q6, q7)
                                case Con{+q8, r7}:
                                  match r7:
                                    case Nil{}:
                                      call9(k, q0, q1, q2, q3, q4, q5, q6, q7, q8)
                                    case Con{+q9, r8}:
                                      match r8:
                                        case Nil{}:
                                          call10(k, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9)
                                        case Con{+q10, r9}:
                                          match r9:
                                            case Nil{}:
                                              call11(k, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10)
                                            case Con{+q11, r10}:
                                              match r10:
                                                case Nil{}:
                                                  call12(k, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11)
                                                case Con{+q12, r11}:
                                                  match r11:
                                                    case Nil{}:
                                                      call13(k, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12)
                                                    case Con{+q13, r12}:
                                                      match r12:
                                                        case Nil{}:
                                                          call14(k, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13)
                                                        case Con{+q14, r13}:
                                                          match r13:
                                                            case Nil{}:
                                                              call15(k, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14)
                                                            case Con{+q15, r14}:
                                                              match r14:
                                                                case Nil{}:
                                                                  call16(k, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15)
                                                                case Con{+q16, r15}:
                                                                  match r15:
                                                                    case Nil{}:
                                                                      call17(k, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16)
                                                                    case Con{+q17, r16}:
                                                                      match r16:
                                                                        case Nil{}:
                                                                          call18(k, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17)
                                                                        case Con{+q18, r17}:
                                                                          match r17:
                                                                            case Nil{}:
                                                                              call19(k, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18)
                                                                            case Con{+q19, +r18}:
                                                                              Kt.ff(Call(Con{q0, Con{q1, Con{q2, Con{q3, Con{q4, Con{q5, Con{q6, Con{q7, Con{q8, Con{q9, Con{q10, Con{q11, Con{q12, Con{q13, Con{q14, Con{q15, Con{q16, Con{q17, Con{q18, Con{q19, r18}}}}}}}}}}}}}}}}}}}}, k), few)

# The sides
# ---------

# at most what the value blocks take, for n arguments from the i-th one on
def One.most(p: Nat, +i: Nat) -> Nat:
  match p:
    case 0n:
      Nat.add(Nat.add(20n, Nat.mul(6n, i)), Nat.sub(i, 15n))
    case 1n+_:
      Nat.add(Nat.add(81n, Nat.mul(26n, i)), Nat.sub(i, 14n))

def Vals.most(n: Nat, +i: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+(+p):
      Nat.add(One.most(p, i), Vals.most(p, 1n+i))

# the block for the argument after the arguments ds; rest: those after it; all: all of them
def val(rest: Bools(), +ds: Bools(), +d: Bool, +i: Nat, +all: Bools(), +k: List<&2, Word(8n)>, +ei: {List.length(&2, Bool, ds) == i : Nat}, +ea: {List.append(&2, Bool, ds, Con{d, rest}) == all : Bools()}, +few: {Nat.is_le(1n+Nat.add(List.length(&2, Bool, rest), i), 19n) == True{} : Bool}) ->
  Light(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fa.Val.code(Fa.Bools.is_nil(rest), k, i, all)}, One.most(List.length(&2, Bool, rest), i)):
  match rest:
    case Nil{}:
      last(i, k, d, few)
    case Con{+e, +es}:
      %ea : Light(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fa.Args.code(k, _, Fa.Vals.atoms(i), 1n+i)}, Nat.add(Nat.add(81n, Nat.mul(26n, i)), Nat.sub(i, 14n)))
      %code.cut(k, ds, d, Con{e, es}, Fa.Vals.atoms(i), 1n+i, (%Equal.sym(Nat, List.length(&2, Bool, ds), i, ei) : {List.length(&2, Fl.Atom, Fa.Vals.atoms(i)) == 1n+_ : Nat}; levels.len(i, 1n) : {List.length(&2, Fl.Atom, Fa.Vals.atoms(i)) == 1n+List.length(&2, Bool, ds) : Nat})) :
        Light(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, _}, Nat.add(Nat.add(81n, Nat.mul(26n, i)), Nat.sub(i, 14n)))
      %ei : Light(Fl.Block{Nt.Fn.value(k, _), Fl.Way.fun{d}, 1n+_, Fa.Args.code(k, List.append(&2, Bool, ds, [d]), Fa.Vals.atoms(_), 1n+_)}, Nat.add(Nat.add(81n, Nat.mul(26n, _)), Nat.sub(_, 14n)))
      step(ds, k, d, (%Equal.sym(Nat, List.length(&2, Bool, ds), i, ei) : {Nat.is_le(2n+_, 19n) == True{} : Bool}; Kt.le.trans(2n+i, 2n+Nat.add(List.length(&2, Bool, es), i), 19n, (%Kt.add.comm(i, List.length(&2, Bool, es)) : {Nat.is_le(2n+i, 2n+_) == True{} : Bool}; Kt.le.add(i, List.length(&2, Bool, es)) : {Nat.is_le(2n+i, 2n+Nat.add(List.length(&2, Bool, es), i)) == True{} : Bool}), few) :
        {Nat.is_le(2n+List.length(&2, Bool, ds), 19n) == True{} : Bool}))

def vals(rest: Bools(), +ds: Bools(), +i: Nat, +all: Bools(), +k: List<&2, Word(8n)>, +ei: {List.length(&2, Bool, ds) == i : Nat}, +ea: {List.append(&2, Bool, ds, rest) == all : Bools()}, +few: {Nat.is_le(Nat.add(List.length(&2, Bool, rest), i), 19n) == True{} : Bool}) ->
  {Nat.is_le(Lo.Sum(Fa.Vals.blocks(rest, k, i, all)), Vals.most(List.length(&2, Bool, rest), i)) == True{} : Bool}:
  match rest:
    case Nil{}:
      {==}
    case Con{+d, +es}:
      le.both(Lo.Fun.load(Sl.Block.fun(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fa.Val.code(Fa.Bools.is_nil(es), k, i, all)})), One.most(List.length(&2, Bool, es), i), Lo.Sum(Fa.Vals.blocks(es, k, 1n+i, all)), Vals.most(List.length(&2, Bool, es), 1n+i),
        val(es, ds, d, i, all, k, ei, ea, few),
        vals(es, List.append(&2, Bool, ds, [d]), 1n+i, all, k, Equal.trans(Nat, List.length(&2, Bool, List.append(&2, Bool, ds, [d])), 1n+List.length(&2, Bool, ds), 1n+i, length.more(ds, d), Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Bool, ds), i, ei)),
          Equal.trans(Bools(), List.append(&2, Bool, List.append(&2, Bool, ds, [d]), es), List.append(&2, Bool, ds, Con{d, es}), all, append.more(ds, d, es), ea),
          (%Equal.sym(Nat, Nat.add(List.length(&2, Bool, es), 1n+i), 1n+Nat.add(List.length(&2, Bool, es), i), Kt.add.succ(List.length(&2, Bool, es), i)) : {Nat.is_le(_, 19n) == True{} : Bool}; few)))

# both sides with 1 + l arguments stay below the bound of the law
def Fits(+l: Nat) -> Data:
  {Nat.is_le(Nat.add(Nat.add(Nat.add(Nat.add(53n, Nat.mul(24n, 1n+l)), Nat.sub(1n+l, 15n)), 0n), Vals.most(1n+l, 0n)), Nat.add(960n, Nat.mul(273n, l))) == True{} : Bool}

def fits(l: Nat, few: {Nat.is_le(l, 18n) == True{} : Bool}) -> Fits(l):
  match l:
    case 0n:
      {==}
    case 1n+r0:
      match r0:
        case 0n:
          {==}
        case 1n+r1:
          match r1:
            case 0n:
              {==}
            case 1n+r2:
              match r2:
                case 0n:
                  {==}
                case 1n+r3:
                  match r3:
                    case 0n:
                      {==}
                    case 1n+r4:
                      match r4:
                        case 0n:
                          {==}
                        case 1n+r5:
                          match r5:
                            case 0n:
                              {==}
                            case 1n+r6:
                              match r6:
                                case 0n:
                                  {==}
                                case 1n+r7:
                                  match r7:
                                    case 0n:
                                      {==}
                                    case 1n+r8:
                                      match r8:
                                        case 0n:
                                          {==}
                                        case 1n+r9:
                                          match r9:
                                            case 0n:
                                              {==}
                                            case 1n+r10:
                                              match r10:
                                                case 0n:
                                                  {==}
                                                case 1n+r11:
                                                  match r11:
                                                    case 0n:
                                                      {==}
                                                    case 1n+r12:
                                                      match r12:
                                                        case 0n:
                                                          {==}
                                                        case 1n+r13:
                                                          match r13:
                                                            case 0n:
                                                              {==}
                                                            case 1n+r14:
                                                              match r14:
                                                                case 0n:
                                                                  {==}
                                                                case 1n+r15:
                                                                  match r15:
                                                                    case 0n:
                                                                      {==}
                                                                    case 1n+r16:
                                                                      match r16:
                                                                        case 0n:
                                                                          {==}
                                                                        case 1n+r17:
                                                                          match r17:
                                                                            case 0n:
                                                                              {==}
                                                                            case 1n++r18:
                                                                              Kt.ff(Fits(19n+r18), few)

# LAW
def Ws.sides(ns, k, dead, c, q, qs, few):
  +small = {few : {Nat.is_le(List.length(&2, Bool, qs), 18n) == True{} : Bool}}
  +ds = {Con{q, qs} : Bools()}
  +d = {Cd.Def.fun{k, dead, c} : Cd.Def}
  +n = Nat.add(960n, Nat.mul(273n, List.length(&2, Bool, qs)))
  +b = {Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, List.length(&2, Bool, ds), Fa.Args.code(k, ds, Fa.Atoms.levels(List.length(&2, Bool, ds), 0n), List.length(&2, Bool, ds))} : Fl.Block}
  %Equal.sym(Nat, Ws.Blocks.load(Fa.Def.call(ns, ds, d)), Lo.Sum(Fa.Def.call(ns, ds, d)), Lo.load(Fa.Def.call(ns, ds, d))) : {Nat.is_le(Nat.add(_, Ws.Blocks.load(Fa.Def.value(ds, d))), n) == True{} : Bool}
  %Equal.sym(Nat, Ws.Blocks.load(Fa.Def.value(ds, d)), Lo.Sum(Fa.Def.value(ds, d)), Lo.load(Fa.Def.value(ds, d))) : {Nat.is_le(Nat.add(Lo.Sum(Fa.Def.call(ns, ds, d)), _), n) == True{} : Bool}
  Kt.le.trans(Nat.add(Lo.Sum([b]), Lo.Sum(Fa.Vals.blocks(ds, k, 0n, ds))), Nat.add(Nat.add(Nat.add(Nat.add(53n, Nat.mul(24n, 1n+List.length(&2, Bool, qs))), Nat.sub(1n+List.length(&2, Bool, qs), 15n)), 0n), Vals.most(1n+List.length(&2, Bool, qs), 0n)), n,
    le.both(Lo.Sum([b]), Nat.add(Nat.add(Nat.add(53n, Nat.mul(24n, 1n+List.length(&2, Bool, qs))), Nat.sub(1n+List.length(&2, Bool, qs), 15n)), 0n), Lo.Sum(Fa.Vals.blocks(ds, k, 0n, ds)), Vals.most(1n+List.length(&2, Bool, qs), 0n),
      le.both(Lo.Fun.load(Sl.Block.fun(b)), Nat.add(Nat.add(53n, Nat.mul(24n, 1n+List.length(&2, Bool, qs))), Nat.sub(1n+List.length(&2, Bool, qs), 15n)), 0n, 0n, call(qs, q, k, small), {==}),
      vals(ds, Nil{}, 0n, ds, k, {==}, {==}, (%Equal.sym(Nat, Nat.add(List.length(&2, Bool, qs), 0n), List.length(&2, Bool, qs), Kt.add.zero(List.length(&2, Bool, qs))) : {Nat.is_le(1n+_, 19n) == True{} : Bool}; small))),
    fits(List.length(&2, Bool, qs), small))
