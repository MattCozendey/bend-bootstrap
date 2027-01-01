# Facts about Wasm: one step
# ==========================
#
# What one step of a run does with each instruction. At(e, k, st, ls, s) is a
# run that is about to run the code k, on the stack st (top first), with the
# locals ls and the store s; Env is what the code leaves as it is. Each fact
# has the code Con{i, k} on the left and k on the right.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/exec.bend as Ex
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ./code.bend as C
import ./run.bend as R
import ../../../../Shared/proofs/nums.bend as Nu

# Configurations
# --------------

type Env is Data:
  Env{labels: List<&2, Ex.Wasm.Label>, results: Nat, callers: List<&2, Ex.Wasm.Frame>, cs: List<&2, Nat>}

def At(e: Env, k: List<&2, Sx.Wasm.Instr>, st: List<&2, Sx.Wasm.Value>, ls: List<&2, Sx.Wasm.Value>, s: Ex.Wasm.Store) -> R.Cfg:
  match e:
    case Env{labels, results, callers, cs}:
      R.Cfg.on{Con{Ex.Wasm.Frame{k, labels, results, st, ls}, callers}, s, cs}

# inside a block of q results, after which the code k comes; h: the height of
# the stack under it
def Env.in(e: Env, q: Nat, k: List<&2, Sx.Wasm.Instr>, h: Nat) -> Env:
  match e:
    case Env{labels, results, callers, cs}:
      Env{Con{Ex.Wasm.Label{q, None{}, k, h, Nil{}}, labels}, results, callers, cs}

# words of 64 bits and of 32, and a test, on the stack
def V(w: Word(Nu.n64())) -> Sx.Wasm.Value:
  Sx.Wasm.Value.i64{w}

def I(u: U32) -> Sx.Wasm.Value:
  Sx.Wasm.Value.i32{u}

def T(b: Bool) -> Sx.Wasm.Value:
  Sx.Wasm.Value.i32{Bool.to_u32(b)}

def bits.same(s: Ex.Wasm.Store) -> {Ex.Wasm.Store.with_bits(s, Ex.Wasm.Store.bits(s)) == s : Ex.Wasm.Store}:
  match s:
    case Ex.Wasm.Store{_, _, _, _, _, _, _, _}:
      {==}

# a step that keeps the engine's bits
def kept(+e: Env, -k: List<&2, Sx.Wasm.Instr>, -st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, -c: R.Cfg,
  h: {c == At(e, k, st, ls, Ex.Wasm.Store.with_bits(s, Ex.Wasm.Store.bits(s))) : R.Cfg}) -> {c == At(e, k, st, ls, s) : R.Cfg}:
  %bits.same(s) : {c == At(e, k, st, ls, _) : R.Cfg}
  h

# Constants, locals and globals
# -----------------------------

def const(-fx: Ex.Wasm.Fixed, e: Env, -v: Sx.Wasm.Value, -k: List<&2, Sx.Wasm.Instr>, -st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store) ->
  {R.Cfg.step(fx, At(e, Con{Sx.Wasm.Instr.const{v}, k}, st, ls, s)) == At(e, k, Con{v, st}, ls, s) : R.Cfg}:
  match e:
    case Env{_, _, _, _}:
      {==}

def get(-fx: Ex.Wasm.Fixed, +e: Env, -i: U32, -v: Sx.Wasm.Value, -k: List<&2, Sx.Wasm.Instr>, -st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store,
  h: {Ex.Wasm.at(Sx.Wasm.Value, ls, i) == Some{v} : Maybe<&2, Sx.Wasm.Value>}) ->
  {R.Cfg.step(fx, At(e, Con{Sx.Wasm.Instr.local_get{i}, k}, st, ls, s)) == At(e, k, Con{v, st}, ls, s) : R.Cfg}:
  match e:
    case Env{+labels, +results, +callers, +cs}:
      Equal.cong(Maybe<&2, Sx.Wasm.Value>, R.Cfg, m => At(Env{labels, results, callers, cs}, k, Con{Maybe.default(&2, Sx.Wasm.Value, m, Sx.Wasm.Value.i32{0}), st}, ls, s),
        Ex.Wasm.at(Sx.Wasm.Value, ls, i), Some{v}, h)

def set(-fx: Ex.Wasm.Fixed, e: Env, -i: U32, -v: Sx.Wasm.Value, -k: List<&2, Sx.Wasm.Instr>, -st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store) ->
  {R.Cfg.step(fx, At(e, Con{Sx.Wasm.Instr.local_set{i}, k}, Con{v, st}, ls, s)) == At(e, k, st, Ex.Wasm.put(Sx.Wasm.Value, ls, i, v), s) : R.Cfg}:
  match e:
    case Env{_, _, _, _}:
      {==}

def tee(-fx: Ex.Wasm.Fixed, e: Env, -i: U32, -v: Sx.Wasm.Value, -k: List<&2, Sx.Wasm.Instr>, -st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store) ->
  {R.Cfg.step(fx, At(e, Con{Sx.Wasm.Instr.local_tee{i}, k}, Con{v, st}, ls, s)) == At(e, k, Con{v, st}, Ex.Wasm.put(Sx.Wasm.Value, ls, i, v), s) : R.Cfg}:
  match e:
    case Env{_, _, _, _}:
      {==}

def reg(-fx: Ex.Wasm.Fixed, +e: Env, -i: U32, -v: Sx.Wasm.Value, -k: List<&2, Sx.Wasm.Instr>, -st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store,
  h: {Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.Store.globals(s), i) == Some{v} : Maybe<&2, Sx.Wasm.Value>}) ->
  {R.Cfg.step(fx, At(e, Con{Sx.Wasm.Instr.global_get{i}, k}, st, ls, s)) == At(e, k, Con{v, st}, ls, s) : R.Cfg}:
  match e:
    case Env{+labels, +results, +callers, +cs}:
      Equal.cong(Maybe<&2, Sx.Wasm.Value>, R.Cfg, m => R.Cfg.stepped(Ex.Wasm.step.plain(Ex.Wasm.push(m, st, s), k, labels, results, ls), callers, cs),
        Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.Store.globals(s), i), Some{v}, h)

def reg_set(-fx: Ex.Wasm.Fixed, e: Env, -i: U32, -v: Sx.Wasm.Value, -k: List<&2, Sx.Wasm.Instr>, -st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store) ->
  {R.Cfg.step(fx, At(e, Con{Sx.Wasm.Instr.global_set{i}, k}, Con{v, st}, ls, s)) ==
    At(e, k, st, ls, Ex.Wasm.Store.with_globals(s, Ex.Wasm.put(Sx.Wasm.Value, Ex.Wasm.Store.globals(s), i, v))) : R.Cfg}:
  match e:
    case Env{_, _, _, _}:
      {==}

# Arithmetic on 64 bits
# ---------------------

# z is what o gives of x and y
def bin(-fx: Ex.Wasm.Fixed, +e: Env, -o: Sx.Wasm.Binop, -x: Word(Nu.n64()), -y: Word(Nu.n64()), -z: Word(Nu.n64()), -k: List<&2, Sx.Wasm.Instr>, -st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store,
  h: {Ex.Wasm.ibinop(Nu.n64(), o, x, y) == Some{z} : Maybe<&2, Word(Nu.n64())>}) ->
  {R.Cfg.step(fx, At(e, Con{C.Op.instr(C.Op.bin{o}), k}, Con{V(y), Con{V(x), st}}, ls, s)) == At(e, k, Con{V(z), st}, ls, s) : R.Cfg}:
  match e:
    case Env{+labels, +results, +callers, +cs}:
      kept(Env{labels, results, callers, cs}, k, Con{V(z), st}, ls, s, R.Cfg.step(fx, At(Env{labels, results, callers, cs}, Con{C.Op.instr(C.Op.bin{o}), k}, Con{V(y), Con{V(x), st}}, ls, s)),
        Equal.cong(Maybe<&2, Word(Nu.n64())>, R.Cfg, m => R.Cfg.stepped(Ex.Wasm.step.plain(Ex.Wasm.pushed(Ex.Wasm.got.i64(m, Ex.Wasm.Store.bits(s)), st, s), k, labels, results, ls), callers, cs),
          Ex.Wasm.ibinop(Nu.n64(), o, x, y), Some{z}, h))

def rel(-fx: Ex.Wasm.Fixed, e: Env, -o: Sx.Wasm.Relop, -x: Word(Nu.n64()), -y: Word(Nu.n64()), -k: List<&2, Sx.Wasm.Instr>, -st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store) ->
  {R.Cfg.step(fx, At(e, Con{C.Op.instr(C.Op.rel{o}), k}, Con{V(y), Con{V(x), st}}, ls, s)) == At(e, k, Con{T(Ex.Wasm.irelop(Nu.n64(), o, x, y)), st}, ls, s) : R.Cfg}:
  match e:
    case Env{_, _, _, _}:
      {==}

def eqz(-fx: Ex.Wasm.Fixed, e: Env, -x: Word(Nu.n64()), -k: List<&2, Sx.Wasm.Instr>, -st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store) ->
  {R.Cfg.step(fx, At(e, Con{C.Op.instr(C.Op.eqz{}), k}, Con{V(x), st}, ls, s)) == At(e, k, Con{T(Sd.Word.is_zero(Nu.n64(), x)), st}, ls, s) : R.Cfg}:
  match e:
    case Env{_, _, _, _}:
      {==}

# On 32 bits
# ----------

def bin32(-fx: Ex.Wasm.Fixed, +e: Env, -o: Sx.Wasm.Binop, -x: U32, -y: U32, -z: U32, -k: List<&2, Sx.Wasm.Instr>, -st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store,
  h: {Ex.Wasm.op(o, x, y) == Some{z} : Maybe<&2, U32>}) ->
  {R.Cfg.step(fx, At(e, Con{C.Op.instr(C.Op.bin32{o}), k}, Con{I(y), Con{I(x), st}}, ls, s)) == At(e, k, Con{I(z), st}, ls, s) : R.Cfg}:
  match e:
    case Env{+labels, +results, +callers, +cs}:
      kept(Env{labels, results, callers, cs}, k, Con{I(z), st}, ls, s, R.Cfg.step(fx, At(Env{labels, results, callers, cs}, Con{C.Op.instr(C.Op.bin32{o}), k}, Con{I(y), Con{I(x), st}}, ls, s)),
        Equal.cong(Maybe<&2, U32>, R.Cfg, m => R.Cfg.stepped(Ex.Wasm.step.plain(Ex.Wasm.pushed(Ex.Wasm.Got{Maybe.map(&2, U32, Sx.Wasm.Value, u => Sx.Wasm.Value.i32{u}, m), Ex.Wasm.Store.bits(s)}, st, s), k, labels, results, ls), callers, cs),
          Ex.Wasm.op(o, x, y), Some{z}, h))

def rel32(-fx: Ex.Wasm.Fixed, e: Env, -o: Sx.Wasm.Relop, -x: U32, -y: U32, -k: List<&2, Sx.Wasm.Instr>, -st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store) ->
  {R.Cfg.step(fx, At(e, Con{C.Op.instr(C.Op.rel32{o}), k}, Con{I(y), Con{I(x), st}}, ls, s)) == At(e, k, Con{T(Ex.Wasm.rel(o, x, y)), st}, ls, s) : R.Cfg}:
  match e:
    case Env{_, _, _, _}:
      {==}

def eqz32(-fx: Ex.Wasm.Fixed, e: Env, -x: U32, -k: List<&2, Sx.Wasm.Instr>, -st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store) ->
  {R.Cfg.step(fx, At(e, Con{C.Op.instr(C.Op.eqz32{}), k}, Con{I(x), st}, ls, s)) == At(e, k, Con{T(U32.is_zero(x)), st}, ls, s) : R.Cfg}:
  match e:
    case Env{_, _, _, _}:
      {==}

# Between 32 and 64 bits
# ----------------------

# an operation on one word
def un(-fx: Ex.Wasm.Fixed, +e: Env, -o: Sx.Wasm.Unop, -x: Word(Nu.n64()), -k: List<&2, Sx.Wasm.Instr>, -st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) ->
  {R.Cfg.step(fx, At(e, Con{C.Op.instr(C.Op.un{o}), k}, Con{V(x), st}, ls, s)) == At(e, k, Con{V(Ex.Wasm.iunop64(o, x)), st}, ls, s) : R.Cfg}:
  match e:
    case Env{+labels, +results, +callers, +cs}:
      kept(Env{labels, results, callers, cs}, k, Con{V(Ex.Wasm.iunop64(o, x)), st}, ls, s, R.Cfg.step(fx, At(Env{labels, results, callers, cs}, Con{C.Op.instr(C.Op.un{o}), k}, Con{V(x), st}, ls, s)), {==})

def wrap(-fx: Ex.Wasm.Fixed, +e: Env, -x: Word(Nu.n64()), -k: List<&2, Sx.Wasm.Instr>, -st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) ->
  {R.Cfg.step(fx, At(e, Con{C.Op.instr(C.Op.wrap{}), k}, Con{V(x), st}, ls, s)) == At(e, k, Con{I(H.lo(x)), st}, ls, s) : R.Cfg}:
  match e:
    case Env{+labels, +results, +callers, +cs}:
      kept(Env{labels, results, callers, cs}, k, Con{I(H.lo(x)), st}, ls, s, R.Cfg.step(fx, At(Env{labels, results, callers, cs}, Con{C.Op.instr(C.Op.wrap{}), k}, Con{V(x), st}, ls, s)), {==})

def extend.of(-fx: Ex.Wasm.Fixed, +e: Env, -g: Bool, -w: Word(Nu.n32()), -k: List<&2, Sx.Wasm.Instr>, -st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) ->
  {R.Cfg.step(fx, At(e, Con{C.Op.instr(C.Op.extend{g}), k}, Con{I(U32{w}), st}, ls, s)) == At(e, k, Con{V(Sd.Word.extend(Nu.n32(), Nu.n32(), g, w)), st}, ls, s) : R.Cfg}:
  match e:
    case Env{+labels, +results, +callers, +cs}:
      kept(Env{labels, results, callers, cs}, k, Con{V(Sd.Word.extend(Nu.n32(), Nu.n32(), g, w)), st}, ls, s, R.Cfg.step(fx, At(Env{labels, results, callers, cs}, Con{C.Op.instr(C.Op.extend{g}), k}, Con{I(U32{w}), st}, ls, s)), {==})

# with 0 bits
def extend(-fx: Ex.Wasm.Fixed, +e: Env, u: U32, -k: List<&2, Sx.Wasm.Instr>, -st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) ->
  {R.Cfg.step(fx, At(e, Con{C.Op.instr(C.Op.extend{False{}}), k}, Con{I(u), st}, ls, s)) == At(e, k, Con{V(H.W64(0, u)), st}, ls, s) : R.Cfg}:
  match u:
    case U32{+w}:
      %H.extend_u(U32{w}) : {R.Cfg.step(fx, At(e, Con{C.Op.instr(C.Op.extend{False{}}), k}, Con{I(U32{w}), st}, ls, s)) == At(e, k, Con{V(_), st}, ls, s) : R.Cfg}
      extend.of(fx, e, False{}, w, k, st, ls, s)

# with copies of the sign
def extend_s(-fx: Ex.Wasm.Fixed, +e: Env, u: U32, -k: List<&2, Sx.Wasm.Instr>, -st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) ->
  {R.Cfg.step(fx, At(e, Con{C.Op.instr(C.Op.extend{True{}}), k}, Con{I(u), st}, ls, s)) == At(e, k, Con{V(H.W64(Bool.pick(U32, H.sign(u), 4294967295, 0), u)), st}, ls, s) : R.Cfg}:
  match u:
    case U32{+w}:
      %H.extend_s(U32{w}) : {R.Cfg.step(fx, At(e, Con{C.Op.instr(C.Op.extend{True{}}), k}, Con{I(U32{w}), st}, ls, s)) == At(e, k, Con{V(_), st}, ls, s) : R.Cfg}
      extend.of(fx, e, True{}, w, k, st, ls, s)

# Tests
# -----

def zero(b: Bool) -> {U32.is_zero(Bool.to_u32(b)) == Bool.not(b) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def both(a: Bool, b: Bool) -> {U32.and(Bool.to_u32(a), Bool.to_u32(b)) == Bool.to_u32(Bool.and(a, b)) : U32}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def either(a: Bool, b: Bool) -> {U32.or(Bool.to_u32(a), Bool.to_u32(b)) == Bool.to_u32(Bool.or(a, b)) : U32}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def drop(-fx: Ex.Wasm.Fixed, e: Env, -v: Sx.Wasm.Value, -k: List<&2, Sx.Wasm.Instr>, -st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store) ->
  {R.Cfg.step(fx, At(e, Con{C.Op.instr(C.Op.drop{}), k}, Con{v, st}, ls, s)) == At(e, k, st, ls, s) : R.Cfg}:
  match e:
    case Env{_, _, _, _}:
      {==}

# a when the test b holds, else c
def select(-fx: Ex.Wasm.Fixed, e: Env, b: Bool, -a: Sx.Wasm.Value, -c: Sx.Wasm.Value, -k: List<&2, Sx.Wasm.Instr>, -st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store) ->
  {R.Cfg.step(fx, At(e, Con{C.Op.instr(C.Op.select{}), k}, Con{T(b), Con{c, Con{a, st}}}, ls, s)) == At(e, k, Con{Bool.pick(Sx.Wasm.Value, b, a, c), st}, ls, s) : R.Cfg}:
  match e b:
    case Env{_, _, _, _} True{}:
      {==}
    case Env{_, _, _, _} False{}:
      {==}

# Blocks
# ------

def value() -> Sx.Wasm.Blocktype:
  Sx.Wasm.Blocktype.value{C.i64()}

# if (result i64): the code of a when the test b holds, else that of c
def if(-fx: Ex.Wasm.Fixed, e: Env, b: Bool, -a: List<&2, Sx.Wasm.Instr>, -c: List<&2, Sx.Wasm.Instr>, -k: List<&2, Sx.Wasm.Instr>, -st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store) ->
  {R.Cfg.step(fx, At(e, Con{Sx.Wasm.Instr.if{value(), a, c}, k}, Con{T(b), st}, ls, s)) ==
    At(Env.in(e, 1n, k, Nat.sub(List.length(&2, Sx.Wasm.Value, st), 0n)), Bool.pick(List<&2, Sx.Wasm.Instr>, b, a, c), st, ls, s) : R.Cfg}:
  match e b:
    case Env{_, _, _, _} True{}:
      {==}
    case Env{_, _, _, _} False{}:
      {==}

# if with no result
def when(-fx: Ex.Wasm.Fixed, e: Env, b: Bool, -a: List<&2, Sx.Wasm.Instr>, -c: List<&2, Sx.Wasm.Instr>, -k: List<&2, Sx.Wasm.Instr>, -st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store) ->
  {R.Cfg.step(fx, At(e, Con{Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, a, c}, k}, Con{T(b), st}, ls, s)) ==
    At(Env.in(e, 0n, k, Nat.sub(List.length(&2, Sx.Wasm.Value, st), 0n)), Bool.pick(List<&2, Sx.Wasm.Instr>, b, a, c), st, ls, s) : R.Cfg}:
  match e b:
    case Env{_, _, _, _} True{}:
      {==}
    case Env{_, _, _, _} False{}:
      {==}

# the end of a block
def end(-fx: Ex.Wasm.Fixed, e: Env, -q: Nat, -h: Nat, -k: List<&2, Sx.Wasm.Instr>, -st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store) ->
  {R.Cfg.step(fx, At(Env.in(e, q, k, h), Nil{}, st, ls, s)) == At(e, k, st, ls, s) : R.Cfg}:
  match e:
    case Env{_, _, _, _}:
      {==}

# A loop
# ------

# the label of a loop of the code a, at the end of which nothing comes, on no stack
def Round(a: List<&2, Sx.Wasm.Instr>) -> Ex.Wasm.Label:
  Ex.Wasm.Label{0n, Some{a}, Nil{}, 0n, Nil{}}

# loop (result i64): its code runs
def loop(-fx: Ex.Wasm.Fixed, -a: List<&2, Sx.Wasm.Instr>, -ls: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store, -callers: List<&2, Ex.Wasm.Frame>, -cs: List<&2, Nat>) ->
  {R.Cfg.step(fx, At(Env{Nil{}, 1n, callers, cs}, Con{Sx.Wasm.Instr.loop{value(), a}, Nil{}}, Nil{}, ls, s)) == At(Env{[Round(a)], 1n, callers, cs}, a, Nil{}, ls, s) : R.Cfg}:
  {==}

def none.left(+st: List<&2, Sx.Wasm.Value>) -> {List.append(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, st, 0n), List.drop(&2, Sx.Wasm.Value, st, Nat.sub(List.length(&2, Sx.Wasm.Value, st), 0n))) == Nil{} : List<&2, Sx.Wasm.Value>}:
  %Equal.sym(List<&2, Sx.Wasm.Value>, List.take(&2, Sx.Wasm.Value, st, 0n), Nil{}, K.take.zero(Sx.Wasm.Value, st)) : {List.append(&2, Sx.Wasm.Value, _, List.drop(&2, Sx.Wasm.Value, st, Nat.sub(List.length(&2, Sx.Wasm.Value, st), 0n))) == Nil{} : List<&2, Sx.Wasm.Value>}
  %Equal.sym(Nat, Nat.sub(List.length(&2, Sx.Wasm.Value, st), 0n), List.length(&2, Sx.Wasm.Value, st), K.sub.zero(List.length(&2, Sx.Wasm.Value, st))) : {List.drop(&2, Sx.Wasm.Value, st, _) == Nil{} : List<&2, Sx.Wasm.Value>}
  K.drop.all(Sx.Wasm.Value, st)

# br to it: its code runs again
def br(-fx: Ex.Wasm.Fixed, +labels: List<&2, Ex.Wasm.Label>, +d: U32, +a: List<&2, Sx.Wasm.Instr>, -k: List<&2, Sx.Wasm.Instr>, +st: List<&2, Sx.Wasm.Value>, +ls: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>,
  e: {List.drop(&2, Ex.Wasm.Label, labels, U32.to_nat(d)) == [Round(a)] : List<&2, Ex.Wasm.Label>}) ->
  {R.Cfg.step(fx, At(Env{labels, 1n, callers, cs}, Con{Sx.Wasm.Instr.br{d}, k}, st, ls, s)) == At(Env{[Round(a)], 1n, callers, cs}, a, Nil{}, ls, s) : R.Cfg}:
  %Equal.sym(List<&2, Ex.Wasm.Label>, List.drop(&2, Ex.Wasm.Label, labels, U32.to_nat(d)), [Round(a)], e) : {R.Cfg.stepped(Ex.Wasm.step.br(_, 1n, st, ls, s), callers, cs) == At(Env{[Round(a)], 1n, callers, cs}, a, Nil{}, ls, s) : R.Cfg}
  Equal.cong(List<&2, Sx.Wasm.Value>, R.Cfg, x => At(Env{[Round(a)], 1n, callers, cs}, a, x, ls, s), List.append(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, st, 0n), List.drop(&2, Sx.Wasm.Value, st, Nat.sub(List.length(&2, Sx.Wasm.Value, st), 0n))), Nil{}, none.left(st))

# Ends
# ----

# the function of the code gives v to its caller
def Env.gives(e: Env, v: Sx.Wasm.Value, s: Ex.Wasm.Store) -> R.Cfg:
  match e:
    case Env{_, _, callers, cs}:
      R.Cfg.returned([v], callers, s, cs)

def Env.traps(e: Env, s: Ex.Wasm.Store) -> R.Cfg:
  match e:
    case Env{_, _, _, cs}:
      R.Cfg.off{R.End.trap{}, s, cs}

def unreachable(-fx: Ex.Wasm.Fixed, e: Env, -k: List<&2, Sx.Wasm.Instr>, -st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store) ->
  {R.Cfg.step(fx, At(e, Con{C.Op.instr(C.Op.unreachable{}), k}, st, ls, s)) == Env.traps(e, s) : R.Cfg}:
  match e:
    case Env{_, _, _, _}:
      {==}

# where the code of a function of one result is, inside no block
def Env.top(callers: List<&2, Ex.Wasm.Frame>, cs: List<&2, Nat>) -> Env:
  Env{Nil{}, 1n, callers, cs}

# a function of one result
def Env.is_fun(e: Env) -> Bool:
  match e:
    case Env{_, 1n, _, _}:
      True{}
    case _:
      False{}

def taken(-v: Sx.Wasm.Value, st: List<&2, Sx.Wasm.Value>) -> {Ex.Wasm.results(Con{v, st}, 1n) == [v] : List<&2, Sx.Wasm.Value>}:
  match st:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def ret(-fx: Ex.Wasm.Fixed, e: Env, -v: Sx.Wasm.Value, -k: List<&2, Sx.Wasm.Instr>, +st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, h: {Env.is_fun(e) == True{} : Bool}) ->
  {R.Cfg.step(fx, At(e, Con{C.Op.instr(C.Op.return{}), k}, Con{v, st}, ls, s)) == Env.gives(e, v, s) : R.Cfg}:
  match e:
    case Env{+labels, 0n, +callers, +cs}:
      K.ff({R.Cfg.step(fx, At(Env{labels, 0n, callers, cs}, Con{C.Op.instr(C.Op.return{}), k}, Con{v, st}, ls, s)) == Env.gives(Env{labels, 0n, callers, cs}, v, s) : R.Cfg}, h)
    case Env{+labels, 1n, +callers, +cs}:
      Equal.cong(List<&2, Sx.Wasm.Value>, R.Cfg, rs => R.Cfg.returned(rs, callers, s, cs), Ex.Wasm.results(Con{v, st}, 1n), [v], taken(v, st))
    case Env{+labels, 2n++n, +callers, +cs}:
      K.ff({R.Cfg.step(fx, At(Env{labels, 2n+n, callers, cs}, Con{C.Op.instr(C.Op.return{}), k}, Con{v, st}, ls, s)) == Env.gives(Env{labels, 2n+n, callers, cs}, v, s) : R.Cfg}, h)

# the end of a function's code
def last(-fx: Ex.Wasm.Fixed, +callers: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>, -v: Sx.Wasm.Value, +st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) ->
  {R.Cfg.step(fx, At(Env.top(callers, cs), Nil{}, Con{v, st}, ls, s)) == R.Cfg.returned([v], callers, s, cs) : R.Cfg}:
  Equal.cong(List<&2, Sx.Wasm.Value>, R.Cfg, rs => R.Cfg.returned(rs, callers, s, cs), Ex.Wasm.results(Con{v, st}, 1n), [v], taken(v, st))

# the frames of a run that waits for a call, with the code k after it
def Env.frames(e: Env, k: List<&2, Sx.Wasm.Instr>, st: List<&2, Sx.Wasm.Value>, ls: List<&2, Sx.Wasm.Value>) -> List<&2, Ex.Wasm.Frame>:
  match e:
    case Env{labels, results, callers, _}:
      Con{Ex.Wasm.Frame{k, labels, results, st, ls}, callers}

# e with the engine's answers cs
def Env.after(e: Env, cs: List<&2, Nat>) -> Env:
  match e:
    case Env{labels, results, callers, _}:
      Env{labels, results, callers, cs}

# the caller goes on with the word v
def back(-fx: Ex.Wasm.Fixed, e: Env, -v: Sx.Wasm.Value, -k: List<&2, Sx.Wasm.Instr>, -st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store, -cs: List<&2, Nat>) ->
  {R.Cfg.returned([v], Env.frames(e, k, st, ls), s, cs) == At(Env.after(e, cs), k, Con{v, st}, ls, s) : R.Cfg}:
  match e:
    case Env{_, _, _, _}:
      {==}
