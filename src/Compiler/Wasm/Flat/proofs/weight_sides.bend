# flat: the small sides of a function
# ===================================
#
# The call side and the value side of a function take at most 19 arguments at once. The code of
# such a block is known but for the name of the function and the kinds of its arguments, and
# these do not change its bytes. So the load of each block evaluates, for each count of
# arguments (Step, Last, Call), and the sides are the sum of them.

import Base
import ../../../../Shared/proofs/kit.bend as Kt
import ../../../Code/impl.bend as Cd
import ../../../Native/impl.bend as Nt
import ../../../Flow/impl.bend as Fl
import ../../../Select/impl.bend as Sl
import ../../Emit/impl.bend as Em
import ../../../Flat/impl.bend as Fa
import ../../Build/proofs/status_code.bend as Sc
import ../../../Flat/proofs/weight_spec.bend as Ws
import ./weight_load.bend as Lo
import ./weight_spec.bend as prw
import ../../../../Shared/proofs/split.bend as By

# LAW
def prw.fixed(k):
  %Equal.sym(Nat, prw.Blocks.load(Ws.Fixed.blocks(k)), Lo.Sum(Ws.Fixed.blocks(k)), Lo.load(Ws.Fixed.blocks(k))) : {Nat.is_le(_, 312n) == True{} : Bool}
  %Lo.sum.quick(Ws.Fixed.blocks(k)) : {Nat.is_le(_, 312n) == True{} : Bool}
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

# what comes after the arguments xs does not matter
def zip.cut(ds: Bools(), +d: Bool, +es: Bools(), xs: List<&2, Fl.Atom>, e: {List.length(&2, Fl.Atom, xs) == 1n+List.length(&2, Bool, ds) : Nat}) -> {Fa.Args.zip(List.append(&2, Bool, ds, [d]), xs) == Fa.Args.zip(List.append(&2, Bool, ds, Con{d, es}), xs) : List<&2, Fl.Atom>}:
  match ds xs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+x, Nil{}}:
      %Equal.sym(List<&2, Fl.Atom>, Fa.Args.zip(es, ds), ds, {\{Nil: {==}; \{Con: _ => _ => {==}; \{}}} : @ds3: Bools() -> {Fa.Args.zip(ds3, Nil{}) == Nil{} : List<&2, Fl.Atom>}}(es)) : {Fa.Args.zip([d], [x]) == Con{Fl.Atom.imm{Fl.Val.lab{Cd.Name.quan(d)}}, Con{x, _}} : List<&2, Fl.Atom>}
      {==}
    case Nil{} Con{_, Con{_, +r}}:
      Kt.ff({Fa.Args.zip([d], xs) == Fa.Args.zip(Con{d, es}, xs) : List<&2, Fl.Atom>}, (%Equal.sym(Nat, 2n+List.length(&2, Fl.Atom, r), 1n, e) : {Nat.is_le(_, 1n) == True{} : Bool}; {==} : {False{} == True{} : Bool}))
    case Con{_, _} Nil{}:
      {==}
    case Con{+c, +ds2} Con{+x, +r}:
      Equal.cong(List<&2, Fl.Atom>, List<&2, Fl.Atom>, t => Con{Fl.Atom.imm{Fl.Val.lab{Cd.Name.quan(c)}}, Con{x, t}}, Fa.Args.zip(List.append(&2, Bool, ds2, [d]), r), Fa.Args.zip(List.append(&2, Bool, ds2, Con{d, es}), r),
        zip.cut(ds2, d, es, r, Kt.succ.inj(List.length(&2, Fl.Atom, r), 1n+List.length(&2, Bool, ds2), e)))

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
      80n
    case 1n+(+p):
      Nat.add(Nat.add(107n, Nat.mul(26n, p)), Nat.sub(p, 13n))

# at most what the block of a call with n arguments takes
def Most.call(+n: Nat) -> Nat:
  Nat.add(Nat.add(53n, Nat.mul(24n, n)), Nat.sub(Nat.sub(n, 15n), Nat.sub(n, 16n)))

# the function of the block b takes at most n
def Light(b: Fl.Block, n: Nat) -> Data:
  {Nat.is_le(Lo.Fun.load(Sl.Block.fun(b)), n) == True{} : Bool}

# the value of k with the arguments ds, which waits for one of the kind d, and for more after it
def Step(+ds: Bools(), +k: List<&2, Word(8n)>, +d: Bool) -> Data:
  Light(Fl.Block{Nt.Fn.value(k, List.length(&2, Bool, ds)), Fl.Way.fun{d}, 1n+List.length(&2, Bool, ds), Fa.Args.code(k, List.append(&2, Bool, ds, [d]), Fa.Vals.atoms(List.length(&2, Bool, ds)), 1n+List.length(&2, Bool, ds))}, Most.step(List.length(&2, Bool, ds)))

# the value of k with its first i arguments, which waits for the last one
def Last(+i: Nat, +k: List<&2, Word(8n)>, +d: Bool) -> Data:
  Light(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fl.Code.jump{Nt.Fn.call(k), Fa.Vals.atoms(i)}}, Nat.add(Nat.add(20n, Nat.mul(6n, i)), Nat.sub(i, 15n)))

# a call of k with the arguments ds
def Call(+ds: Bools(), +k: List<&2, Word(8n)>) -> Data:
  Light(Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, List.length(&2, Bool, ds), Fa.Args.code(k, ds, Fa.Atoms.levels(List.length(&2, Bool, ds), 0n), List.length(&2, Bool, ds))}, Most.call(List.length(&2, Bool, ds)))

def step.quick(+ds: Bools(), +k: List<&2, Word(8n)>, +d: Bool, h: {Nat.is_le(7n+Lo.Body.quick(Em.Fun.put(Sl.Block.fun(Fl.Block{Nt.Fn.value(k, List.length(&2, Bool, ds)), Fl.Way.fun{d}, 1n+List.length(&2, Bool, ds), Fa.Args.code(k, List.append(&2, Bool, ds, [d]), Fa.Vals.atoms(List.length(&2, Bool, ds)), 1n+List.length(&2, Bool, ds))}))), Most.step(List.length(&2, Bool, ds))) == True{} : Bool}) -> Step(ds, k, d):
  Lo.by.quick(Sl.Block.fun(Fl.Block{Nt.Fn.value(k, List.length(&2, Bool, ds)), Fl.Way.fun{d}, 1n+List.length(&2, Bool, ds), Fa.Args.code(k, List.append(&2, Bool, ds, [d]), Fa.Vals.atoms(List.length(&2, Bool, ds)), 1n+List.length(&2, Bool, ds))}), Most.step(List.length(&2, Bool, ds)), h)

def call.quick(+ds: Bools(), +k: List<&2, Word(8n)>, h: {Nat.is_le(7n+Lo.Body.quick(Em.Fun.put(Sl.Block.fun(Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, List.length(&2, Bool, ds), Fa.Args.code(k, ds, Fa.Atoms.levels(List.length(&2, Bool, ds), 0n), List.length(&2, Bool, ds))}))), Most.call(List.length(&2, Bool, ds))) == True{} : Bool}) -> Call(ds, k):
  Lo.by.quick(Sl.Block.fun(Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, List.length(&2, Bool, ds), Fa.Args.code(k, ds, Fa.Atoms.levels(List.length(&2, Bool, ds), 0n), List.length(&2, Bool, ds))}), Most.call(List.length(&2, Bool, ds)), h)

def last(i: Nat, +k: List<&2, Word(8n)>, +d: Bool, few: {Nat.is_le(1n+i, 19n) == True{} : Bool}) -> Last(i, k, d):
  match i:
    case 0n:
      By.bool(d, d2 => Last(0n, k, d2), {==}, {==})
    case 1n+r0:
      match r0:
        case 0n:
          By.bool(d, d3 => Last(1n, k, d3), {==}, {==})
        case 1n+r1:
          match r1:
            case 0n:
              By.bool(d, d4 => Last(2n, k, d4), {==}, {==})
            case 1n+r2:
              match r2:
                case 0n:
                  By.bool(d, d5 => Last(3n, k, d5), {==}, {==})
                case 1n+r3:
                  match r3:
                    case 0n:
                      By.bool(d, d6 => Last(4n, k, d6), {==}, {==})
                    case 1n+r4:
                      match r4:
                        case 0n:
                          By.bool(d, d7 => Last(5n, k, d7), {==}, {==})
                        case 1n+r5:
                          match r5:
                            case 0n:
                              By.bool(d, d8 => Last(6n, k, d8), {==}, {==})
                            case 1n+r6:
                              match r6:
                                case 0n:
                                  By.bool(d, d9 => Last(7n, k, d9), {==}, {==})
                                case 1n+r7:
                                  match r7:
                                    case 0n:
                                      By.bool(d, d10 => Last(8n, k, d10), {==}, {==})
                                    case 1n+r8:
                                      match r8:
                                        case 0n:
                                          By.bool(d, d11 => Last(9n, k, d11), {==}, {==})
                                        case 1n+r9:
                                          match r9:
                                            case 0n:
                                              By.bool(d, d12 => Last(10n, k, d12), {==}, {==})
                                            case 1n+r10:
                                              match r10:
                                                case 0n:
                                                  By.bool(d, d13 => Last(11n, k, d13), {==}, {==})
                                                case 1n+r11:
                                                  match r11:
                                                    case 0n:
                                                      By.bool(d, d14 => Last(12n, k, d14), {==}, {==})
                                                    case 1n+r12:
                                                      match r12:
                                                        case 0n:
                                                          By.bool(d, d15 => Last(13n, k, d15), {==}, {==})
                                                        case 1n+r13:
                                                          match r13:
                                                            case 0n:
                                                              By.bool(d, d16 => Last(14n, k, d16), {==}, {==})
                                                            case 1n+r14:
                                                              match r14:
                                                                case 0n:
                                                                  By.bool(d, d17 => Last(15n, k, d17), {==}, {==})
                                                                case 1n+r15:
                                                                  match r15:
                                                                    case 0n:
                                                                      By.bool(d, d18 => Last(16n, k, d18), {==}, {==})
                                                                    case 1n+r16:
                                                                      match r16:
                                                                        case 0n:
                                                                          By.bool(d, d19 => Last(17n, k, d19), {==}, {==})
                                                                        case 1n+r17:
                                                                          match r17:
                                                                            case 0n:
                                                                              By.bool(d, d20 => Last(18n, k, d20), {==}, {==})
                                                                            case 1n++r18:
                                                                              Kt.ff(Last(19n+r18, k, d), few)

def call(ds: Bools(), +q0: Bool, +k: List<&2, Word(8n)>, few: {Nat.is_le(List.length(&2, Bool, ds), 18n) == True{} : Bool}) -> Call(Con{q0, ds}, k):
  match ds:
    case Nil{}:
      call.quick([q0], k, {==})
    case Con{+q1, r0}:
      match r0:
        case Nil{}:
          call.quick([q0, q1], k, {==})
        case Con{+q2, r1}:
          match r1:
            case Nil{}:
              call.quick([q0, q1, q2], k, {==})
            case Con{+q3, r2}:
              match r2:
                case Nil{}:
                  call.quick([q0, q1, q2, q3], k, {==})
                case Con{+q4, r3}:
                  match r3:
                    case Nil{}:
                      call.quick([q0, q1, q2, q3, q4], k, {==})
                    case Con{+q5, r4}:
                      match r4:
                        case Nil{}:
                          call.quick([q0, q1, q2, q3, q4, q5], k, {==})
                        case Con{+q6, r5}:
                          match r5:
                            case Nil{}:
                              call.quick([q0, q1, q2, q3, q4, q5, q6], k, {==})
                            case Con{+q7, r6}:
                              match r6:
                                case Nil{}:
                                  call.quick([q0, q1, q2, q3, q4, q5, q6, q7], k, {==})
                                case Con{+q8, r7}:
                                  match r7:
                                    case Nil{}:
                                      call.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8], k, {==})
                                    case Con{+q9, r8}:
                                      match r8:
                                        case Nil{}:
                                          call.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9], k, {==})
                                        case Con{+q10, r9}:
                                          match r9:
                                            case Nil{}:
                                              call.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10], k, {==})
                                            case Con{+q11, r10}:
                                              match r10:
                                                case Nil{}:
                                                  call.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11], k, {==})
                                                case Con{+q12, r11}:
                                                  match r11:
                                                    case Nil{}:
                                                      call.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12], k, {==})
                                                    case Con{+q13, r12}:
                                                      match r12:
                                                        case Nil{}:
                                                          call.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13], k, {==})
                                                        case Con{+q14, r13}:
                                                          match r13:
                                                            case Nil{}:
                                                              call.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14], k, {==})
                                                            case Con{+q15, r14}:
                                                              match r14:
                                                                case Nil{}:
                                                                  call.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15], k, {==})
                                                                case Con{+q16, r15}:
                                                                  match r15:
                                                                    case Nil{}:
                                                                      call.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16], k, {==})
                                                                    case Con{+q17, r16}:
                                                                      match r16:
                                                                        case Nil{}:
                                                                          call.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17], k, {==})
                                                                        case Con{+q18, r17}:
                                                                          match r17:
                                                                            case Nil{}:
                                                                              call.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18], k, {==})
                                                                            case Con{_, _}:
                                                                              Kt.ff(Call(Con{q0, ds}, k), few)

# The sides
# ---------

# at most what the value blocks take, for n arguments from the i-th one on
def One.most(p: Nat, +i: Nat) -> Nat:
  match p:
    case 0n:
      Nat.add(Nat.add(20n, Nat.mul(6n, i)), Nat.sub(i, 15n))
    case 1n+_:
      Most.step(i)

def Vals.most(n: Nat, +i: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+(+p):
      Nat.add(One.most(p, i), Vals.most(p, 1n+i))

def vals(rest: Bools(), +ds: Bools(), +i: Nat, +all: Bools(), +k: List<&2, Word(8n)>, +ei: {List.length(&2, Bool, ds) == i : Nat}, +ea: {List.append(&2, Bool, ds, rest) == all : Bools()}, +few: {Nat.is_le(Nat.add(List.length(&2, Bool, rest), i), 19n) == True{} : Bool}) ->
  {Nat.is_le(Lo.Sum(Fa.Vals.blocks(rest, k, i, all)), Vals.most(List.length(&2, Bool, rest), i)) == True{} : Bool}:
  match rest:
    case Nil{}:
      {==}
    case Con{+d, +es}:
      le.both(Lo.Fun.load(Sl.Block.fun(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fa.Val.code(Fa.Bools.is_nil(es), k, i, all)})), One.most(List.length(&2, Bool, es), i), Lo.Sum(Fa.Vals.blocks(es, k, 1n+i, all)), Vals.most(List.length(&2, Bool, es), 1n+i),
        {\{Nil: +ea2 => +few3 => last(i, k, d, few3); \{Con: +e => +es2 => +ea2 => +few3 => (%ea2 : Light(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fa.Args.code(k, _, Fa.Vals.atoms(i), 1n+i)}, Most.step(i)); %Equal.cong(List<&2, Fl.Atom>, Fl.Code, t => Fa.Atoms.list(t, 1n+i, p => m => Fl.Code.jump{Nt.Fn.tree(k), [p]}), Fa.Args.zip(List.append(&2, Bool, ds, [d]), Fa.Vals.atoms(i)), Fa.Args.zip(List.append(&2, Bool, ds, Con{d, Con{e, es2}}), Fa.Vals.atoms(i)), zip.cut(ds, d, Con{e, es2}, Fa.Vals.atoms(i), (%Equal.sym(Nat, List.length(&2, Bool, ds), i, ei) : {List.length(&2, Fl.Atom, Fa.Vals.atoms(i)) == 1n+_ : Nat}; levels.len(i, 1n) : {List.length(&2, Fl.Atom, Fa.Vals.atoms(i)) == 1n+List.length(&2, Bool, ds) : Nat}))) : Light(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, _}, Most.step(i)); %ei : Light(Fl.Block{Nt.Fn.value(k, _), Fl.Way.fun{d}, 1n+_, Fa.Args.code(k, List.append(&2, Bool, ds, [d]), Fa.Vals.atoms(_), 1n+_)}, Most.step(_)); {\{Nil: few2 => By.bool(d, d2 => Step(Nil{}, k, d2), step.quick(Nil{}, k, True{}, {==}), step.quick(Nil{}, k, False{}, {==})); \{Con: +q0 => \{Nil: few2 => By.bool(d, d3 => Step([q0], k, d3), step.quick([q0], k, True{}, {==}), step.quick([q0], k, False{}, {==})); \{Con: +q1 => \{Nil: few2 => By.bool(d, d4 => Step([q0, q1], k, d4), step.quick([q0, q1], k, True{}, {==}), step.quick([q0, q1], k, False{}, {==})); \{Con: +q2 => \{Nil: few2 => By.bool(d, d5 => Step([q0, q1, q2], k, d5), step.quick([q0, q1, q2], k, True{}, {==}), step.quick([q0, q1, q2], k, False{}, {==})); \{Con: +q3 => \{Nil: few2 => By.bool(d, d6 => Step([q0, q1, q2, q3], k, d6), step.quick([q0, q1, q2, q3], k, True{}, {==}), step.quick([q0, q1, q2, q3], k, False{}, {==})); \{Con: +q4 => \{Nil: few2 => By.bool(d, d7 => Step([q0, q1, q2, q3, q4], k, d7), step.quick([q0, q1, q2, q3, q4], k, True{}, {==}), step.quick([q0, q1, q2, q3, q4], k, False{}, {==})); \{Con: +q5 => \{Nil: few2 => By.bool(d, d8 => Step([q0, q1, q2, q3, q4, q5], k, d8), step.quick([q0, q1, q2, q3, q4, q5], k, True{}, {==}), step.quick([q0, q1, q2, q3, q4, q5], k, False{}, {==})); \{Con: +q6 => \{Nil: few2 => By.bool(d, d9 => Step([q0, q1, q2, q3, q4, q5, q6], k, d9), step.quick([q0, q1, q2, q3, q4, q5, q6], k, True{}, {==}), step.quick([q0, q1, q2, q3, q4, q5, q6], k, False{}, {==})); \{Con: +q7 => \{Nil: few2 => By.bool(d, d10 => Step([q0, q1, q2, q3, q4, q5, q6, q7], k, d10), step.quick([q0, q1, q2, q3, q4, q5, q6, q7], k, True{}, {==}), step.quick([q0, q1, q2, q3, q4, q5, q6, q7], k, False{}, {==})); \{Con: +q8 => \{Nil: few2 => By.bool(d, d11 => Step([q0, q1, q2, q3, q4, q5, q6, q7, q8], k, d11), step.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8], k, True{}, {==}), step.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8], k, False{}, {==})); \{Con: +q9 => \{Nil: few2 => By.bool(d, d12 => Step([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9], k, d12), step.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9], k, True{}, {==}), step.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9], k, False{}, {==})); \{Con: +q10 => \{Nil: few2 => By.bool(d, d13 => Step([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10], k, d13), step.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10], k, True{}, {==}), step.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10], k, False{}, {==})); \{Con: +q11 => \{Nil: few2 => By.bool(d, d14 => Step([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11], k, d14), step.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11], k, True{}, {==}), step.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11], k, False{}, {==})); \{Con: +q12 => \{Nil: few2 => By.bool(d, d15 => Step([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12], k, d15), step.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12], k, True{}, {==}), step.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12], k, False{}, {==})); \{Con: +q13 => \{Nil: few2 => By.bool(d, d16 => Step([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13], k, d16), step.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13], k, True{}, {==}), step.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13], k, False{}, {==})); \{Con: +q14 => \{Nil: few2 => By.bool(d, d17 => Step([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14], k, d17), step.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14], k, True{}, {==}), step.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14], k, False{}, {==})); \{Con: +q15 => \{Nil: few2 => By.bool(d, d18 => Step([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15], k, d18), step.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15], k, True{}, {==}), step.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15], k, False{}, {==})); \{Con: +q16 => \{Nil: few2 => By.bool(d, d19 => Step([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16], k, d19), step.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16], k, True{}, {==}), step.quick([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16], k, False{}, {==})); \{Con: +w990 => +w991 => few2 => Kt.ff(Step(Con{q0, Con{q1, Con{q2, Con{q3, Con{q4, Con{q5, Con{q6, Con{q7, Con{q8, Con{q9, Con{q10, Con{q11, Con{q12, Con{q13, Con{q14, Con{q15, Con{q16, Con{w990, w991}}}}}}}}}}}}}}}}}}, k, d), few2); \{}}}; \{}}}; \{}}}; \{}}}; \{}}}; \{}}}; \{}}}; \{}}}; \{}}}; \{}}}; \{}}}; \{}}}; \{}}}; \{}}}; \{}}}; \{}}}; \{}}}; \{}}} : @ds2: Bools() -> @few2: {Nat.is_le(2n+List.length(&2, Bool, ds2), 19n) == True{} : Bool} -> Step(ds2, k, d)}(ds, (%Equal.sym(Nat, List.length(&2, Bool, ds), i, ei) : {Nat.is_le(2n+_, 19n) == True{} : Bool}; Kt.le.trans(2n+i, 2n+Nat.add(List.length(&2, Bool, es2), i), 19n, (%Kt.add.comm(i, List.length(&2, Bool, es2)) : {Nat.is_le(2n+i, 2n+_) == True{} : Bool}; Kt.le.add(i, List.length(&2, Bool, es2)) : {Nat.is_le(2n+i, 2n+Nat.add(List.length(&2, Bool, es2), i)) == True{} : Bool}), few3) : {Nat.is_le(2n+List.length(&2, Bool, ds), 19n) == True{} : Bool}))); \{}}} : @+rest2: Bools() -> @+ea2: {List.append(&2, Bool, ds, Con{d, rest2}) == all : Bools()} -> @+few3: {Nat.is_le(1n+Nat.add(List.length(&2, Bool, rest2), i), 19n) == True{} : Bool} -> Light(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fa.Val.code(Fa.Bools.is_nil(rest2), k, i, all)}, One.most(List.length(&2, Bool, rest2), i))}(es, ea, few),
        vals(es, List.append(&2, Bool, ds, [d]), 1n+i, all, k, Equal.trans(Nat, List.length(&2, Bool, List.append(&2, Bool, ds, [d])), 1n+List.length(&2, Bool, ds), 1n+i, length.more(ds, d), Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Bool, ds), i, ei)),
          Equal.trans(Bools(), List.append(&2, Bool, List.append(&2, Bool, ds, [d]), es), List.append(&2, Bool, ds, rest), all, append.more(ds, d, es), ea),
          (%Equal.sym(Nat, Nat.add(List.length(&2, Bool, es), 1n+i), 1n+Nat.add(List.length(&2, Bool, es), i), Kt.add.succ(List.length(&2, Bool, es), i)) : {Nat.is_le(_, 19n) == True{} : Bool}; few)))

# both sides with 1 + l arguments stay below the bound of the law
def Fits(+l: Nat) -> Data:
  {Nat.is_le(Nat.add(Nat.add(Most.call(1n+l), 0n), Vals.most(1n+l, 0n)), Nat.add(1060n, Nat.mul(279n, l))) == True{} : Bool}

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
def prw.sides(ns, k, dead, c, q, qs, few):
  +small = {few : {Nat.is_le(List.length(&2, Bool, qs), 18n) == True{} : Bool}}
  +ds = {Con{q, qs} : Bools()}
  +d = {Cd.Def.fun{k, dead, c} : Cd.Def}
  +n = Nat.add(1060n, Nat.mul(279n, List.length(&2, Bool, qs)))
  +b = {Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, List.length(&2, Bool, ds), Fa.Args.code(k, ds, Fa.Atoms.levels(List.length(&2, Bool, ds), 0n), List.length(&2, Bool, ds))} : Fl.Block}
  %Equal.sym(Nat, prw.Blocks.load(Fa.Def.call(ns, ds, d)), Lo.Sum(Fa.Def.call(ns, ds, d)), Lo.load(Fa.Def.call(ns, ds, d))) : {Nat.is_le(Nat.add(_, prw.Blocks.load(Fa.Def.value(ds, d))), n) == True{} : Bool}
  %Equal.sym(Nat, prw.Blocks.load(Fa.Def.value(ds, d)), Lo.Sum(Fa.Def.value(ds, d)), Lo.load(Fa.Def.value(ds, d))) : {Nat.is_le(Nat.add(Lo.Sum(Fa.Def.call(ns, ds, d)), _), n) == True{} : Bool}
  Kt.le.trans(Nat.add(Lo.Sum([b]), Lo.Sum(Fa.Vals.blocks(ds, k, 0n, ds))), Nat.add(Nat.add(Most.call(1n+List.length(&2, Bool, qs)), 0n), Vals.most(1n+List.length(&2, Bool, qs), 0n)), n,
    le.both(Lo.Sum([b]), Nat.add(Most.call(1n+List.length(&2, Bool, qs)), 0n), Lo.Sum(Fa.Vals.blocks(ds, k, 0n, ds)), Vals.most(1n+List.length(&2, Bool, qs), 0n),
      le.both(Lo.Fun.load(Sl.Block.fun(b)), Most.call(1n+List.length(&2, Bool, qs)), 0n, 0n, call(qs, q, k, small), {==}),
      vals(ds, Nil{}, 0n, ds, k, {==}, {==}, (%Equal.sym(Nat, Nat.add(List.length(&2, Bool, qs), 0n), List.length(&2, Bool, qs), Kt.add.zero(List.length(&2, Bool, qs))) : {Nat.is_le(1n+_, 19n) == True{} : Bool}; small))),
    fits(List.length(&2, Bool, qs), small))
