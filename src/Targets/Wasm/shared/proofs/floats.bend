# Facts about Wasm: the code of an operation on floats
# ====================================================
#
# What a run does with the code of flo.bend: it takes the low halves of the words on the
# stack, and leaves the word of the result, also in the local t.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/f32.bend as F32
import ../../Model/shared/shared/syntax.bend as Sx
import ../../../../Shared/num/float.bend as Fl
import ../../Model/shared/exec.bend as Ex
import ../flo.bend as Fo
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/numop.bend as Q
import ./blind.bend as Bl
import ./run.bend as R
import ./step.bend as S
import ./locals.bend as Lc
import ../../../../Shared/proofs/nums.bend as Nu

def Code() -> Data:
  List<&2, Sx.Wasm.Instr>

# the float of the bits w
def F(w: Word(Nu.n32())) -> Sx.Wasm.Value:
  Sx.Wasm.Value.f32{w}

# Steps
# -----

def from(-fx: Ex.Wasm.Fixed, +e: S.Env, -t: U32, -w: Word(Nu.n32()), -k: Code(), -st: Lc.Values(), -ls: Lc.Values(), +s: Ex.Wasm.Store) ->
  {R.Cfg.step(fx, S.At(e, Con{Bl.Is.instr(Fo.Is.from{}, t), k}, Con{S.I(U32{w}), st}, ls, s)) == S.At(e, k, Con{F(w), st}, ls, s) : R.Cfg}:
  match e:
    case S.Env{+labels, +results, +callers, +cs}:
      S.kept(S.Env{labels, results, callers, cs}, k, Con{F(w), st}, ls, s, R.Cfg.step(fx, S.At(S.Env{labels, results, callers, cs}, Con{Bl.Is.instr(Fo.Is.from{}, t), k}, Con{S.I(U32{w}), st}, ls, s)), {==})

def bits(-fx: Ex.Wasm.Fixed, +e: S.Env, -t: U32, -w: Word(Nu.n32()), -k: Code(), -st: Lc.Values(), -ls: Lc.Values(), +s: Ex.Wasm.Store) ->
  {R.Cfg.step(fx, S.At(e, Con{Bl.Is.instr(Fo.Is.bits{}, t), k}, Con{F(w), st}, ls, s)) == S.At(e, k, Con{S.I(U32{w}), st}, ls, s) : R.Cfg}:
  match e:
    case S.Env{+labels, +results, +callers, +cs}:
      S.kept(S.Env{labels, results, callers, cs}, k, Con{S.I(U32{w}), st}, ls, s, R.Cfg.step(fx, S.At(S.Env{labels, results, callers, cs}, Con{Bl.Is.instr(Fo.Is.bits{}, t), k}, Con{F(w), st}, ls, s)), {==})

def convert(-fx: Ex.Wasm.Fixed, +e: S.Env, -t: U32, -w: Word(Nu.n32()), -k: Code(), -st: Lc.Values(), -ls: Lc.Values(), +s: Ex.Wasm.Store) ->
  {R.Cfg.step(fx, S.At(e, Con{Bl.Is.instr(Fo.Is.op{F32.Flo.convert{}}, t), k}, Con{S.I(U32{w}), st}, ls, s)) == S.At(e, k, Con{F(F32.Float32.convert(w)), st}, ls, s) : R.Cfg}:
  match e:
    case S.Env{+labels, +results, +callers, +cs}:
      S.kept(S.Env{labels, results, callers, cs}, k, Con{F(F32.Float32.convert(w)), st}, ls, s, R.Cfg.step(fx, S.At(S.Env{labels, results, callers, cs}, Con{Bl.Is.instr(Fo.Is.op{F32.Flo.convert{}}, t), k}, Con{S.I(U32{w}), st}, ls, s)), {==})

# the low half of a word
def low(-fx: Ex.Wasm.Fixed, +e: S.Env, -t: U32, +h: U32, +l: U32, -k: Code(), -st: Lc.Values(), -ls: Lc.Values(), +s: Ex.Wasm.Store) ->
  {R.Cfg.step(fx, S.At(e, Con{Bl.Is.instr(Fo.Is.wrap{}, t), k}, Con{S.V(H.W64(h, l)), st}, ls, s)) == S.At(e, k, Con{S.I(l), st}, ls, s) : R.Cfg}:
  %H.lo.of(h, l) : {R.Cfg.step(fx, S.At(e, Con{Bl.Is.instr(Fo.Is.wrap{}, t), k}, Con{S.V(H.W64(h, l)), st}, ls, s)) == S.At(e, k, Con{S.I(_), st}, ls, s) : R.Cfg}
  S.wrap(fx, e, H.W64(h, l), k, st, ls, s)

def nop(-fx: Ex.Wasm.Fixed, e: S.Env, -k: Code(), -st: Lc.Values(), -ls: Lc.Values(), -s: Ex.Wasm.Store) -> {R.Cfg.step(fx, S.At(e, Con{Sx.Wasm.Instr.nop{}, k}, st, ls, s)) == S.At(e, k, st, ls, s) : R.Cfg}:
  match e:
    case S.Env{_, _, _, _}:
      {==}

def nops(n: Nat, -fx: Ex.Wasm.Fixed, +e: S.Env, -k: Code(), -st: Lc.Values(), -ls: Lc.Values(), -s: Ex.Wasm.Store, +z: Nat) -> R.Goes(fx, S.At(e, Bl.Nops(n, k), st, ls, s), S.At(e, k, st, ls, s), Nat.add(n, z), z):
  match n:
    case 0n:
      R.here(fx, S.At(e, k, st, ls, s), z)
    case 1n++p:
      R.then(fx, S.At(e, Con{Sx.Wasm.Instr.nop{}, Bl.Nops(p, k)}, st, ls, s), S.At(e, Bl.Nops(p, k), st, ls, s), S.At(e, k, st, ls, s), Nat.add(p, z), z,
        nop(fx, e, Bl.Nops(p, k), st, ls, s), nops(p, fx, e, k, st, ls, s, z))

# The instruction and Canon
# -------------------------

def canon.found(+t: U32, -k: Code()) -> {Bl.After(Fo.Canon(), t, Bl.Is.code(Fo.Canon(), t, k)) == Some{k} : Maybe<&2, Code()>}:
  %Equal.sym(Bool, U32.is_eq(t, t), True{}, Q.eq.same(t)) :
    {Bl.After.if(_, Bl.After.if(_, Bl.After.if(_, Some{k}))) == Some{k} : Maybe<&2, Code()>}
  {==}

# a step at an instruction on floats that gives the word w
def step(-fx: Ex.Wasm.Fixed, +e: S.Env, +t: U32, +w: Word(Nu.n32()), -v: Sx.Wasm.Value, +x: Sx.Wasm.Instr, +k: Code(), +st: Lc.Values(), +us: Lc.Values(), +ls: Lc.Values(), +s: Ex.Wasm.Store,
  hw: {Bl.How.of(x, us) == Bl.How.float{w, st} : Bl.How}, hv: {Ex.Wasm.at(Sx.Wasm.Value, ls, t) == Some{v} : Maybe<&2, Sx.Wasm.Value>}) ->
  {R.Cfg.step(fx, S.At(e, Con{x, Bl.Is.code(Fo.Canon(), t, k)}, us, ls, s)) == S.At(e, Bl.Nops(11n, k), Con{Bl.Canon.value(w), st}, Lc.put(ls, t, Bl.Canon.value(w)), s) : R.Cfg}:
  match e:
    case S.Env{+labels, +results, +callers, +cs}:
      %Equal.sym(Bl.How, Bl.How.of(x, us), Bl.How.float{w, st}, hw) :
        {R.Cfg.blind(Bl.Blind.instr(_, fx, x, Bl.Is.code(Fo.Canon(), t, k), labels, results, us, ls, s), s, callers, cs) == S.At(S.Env{labels, results, callers, cs}, Bl.Nops(11n, k), Con{Bl.Canon.value(w), st}, Lc.put(ls, t, Bl.Canon.value(w)), s) : R.Cfg}
      %Equal.sym(Maybe<&2, Code()>, Bl.After(Fo.Canon(), t, Bl.Is.code(Fo.Canon(), t, k)), Some{k}, canon.found(t, k)) :
        {R.Cfg.blind(Bl.Blind.float(_, Ex.Wasm.at(Sx.Wasm.Value, ls, t), t, w, labels, results, st, ls, s), s, callers, cs) == S.At(S.Env{labels, results, callers, cs}, Bl.Nops(11n, k), Con{Bl.Canon.value(w), st}, Lc.put(ls, t, Bl.Canon.value(w)), s) : R.Cfg}
      %Equal.sym(Maybe<&2, Sx.Wasm.Value>, Ex.Wasm.at(Sx.Wasm.Value, ls, t), Some{v}, hv) :
        {R.Cfg.blind(Bl.Blind.float(Some{k}, _, t, w, labels, results, st, ls, s), s, callers, cs) == S.At(S.Env{labels, results, callers, cs}, Bl.Nops(11n, k), Con{Bl.Canon.value(w), st}, Lc.put(ls, t, Bl.Canon.value(w)), s) : R.Cfg}
      {==}

# the same, up to the end of Canon
def ran(-fx: Ex.Wasm.Fixed, +e: S.Env, +t: U32, +w: Word(Nu.n32()), -v: Sx.Wasm.Value, +x: Sx.Wasm.Instr, +k: Code(), +st: Lc.Values(), +us: Lc.Values(), +ls: Lc.Values(), +s: Ex.Wasm.Store, +z: Nat,
  hw: {Bl.How.of(x, us) == Bl.How.float{w, st} : Bl.How}, hv: {Ex.Wasm.at(Sx.Wasm.Value, ls, t) == Some{v} : Maybe<&2, Sx.Wasm.Value>}) ->
  R.Goes(fx, S.At(e, Con{x, Bl.Is.code(Fo.Canon(), t, k)}, us, ls, s), S.At(e, k, Con{Bl.Canon.value(w), st}, Lc.put(ls, t, Bl.Canon.value(w)), s), 12n+z, z):
  R.then(fx, S.At(e, Con{x, Bl.Is.code(Fo.Canon(), t, k)}, us, ls, s), S.At(e, Bl.Nops(11n, k), Con{Bl.Canon.value(w), st}, Lc.put(ls, t, Bl.Canon.value(w)), s), S.At(e, k, Con{Bl.Canon.value(w), st}, Lc.put(ls, t, Bl.Canon.value(w)), s), 11n+z, z,
    step(fx, e, t, w, v, x, k, st, us, ls, s, hw, hv), nops(11n, fx, e, k, Con{Bl.Canon.value(w), st}, Lc.put(ls, t, Bl.Canon.value(w)), s, z))

# The code of an operation
# ------------------------

def W(w: Word(Nu.n32())) -> Sx.Wasm.Value:
  Bl.Canon.value(w)

# the operation o on the low half of the first word on the stack, with us below it
def one(-fx: Ex.Wasm.Fixed, +e: S.Env, +t: U32, +o: F32.Flo, +w: Word(Nu.n32()), -v: Sx.Wasm.Value, +h: U32, +a: Word(Nu.n32()), +k: Code(), +st: Lc.Values(), +us: Lc.Values(), +ls: Lc.Values(), +s: Ex.Wasm.Store, +z: Nat,
  hw: {Bl.How.of(Bl.Flo.instr(o), Con{F(a), us}) == Bl.How.float{w, st} : Bl.How}, hv: {Ex.Wasm.at(Sx.Wasm.Value, ls, t) == Some{v} : Maybe<&2, Sx.Wasm.Value>}) ->
  R.Goes(fx, S.At(e, Bl.Is.code(Fo.Flo.one(o), t, k), Con{S.V(H.W64(h, U32{a})), us}, ls, s), S.At(e, k, Con{W(w), st}, Lc.put(ls, t, W(w)), s), 14n+z, z):
  +x = Bl.Flo.instr(o)
  +k1 = {Con{x, Bl.Is.code(Fo.Canon(), t, k)} : Code()}
  +k2 = {Con{Bl.Is.instr(Fo.Is.from{}, t), k1} : Code()}
  +d = {S.At(e, k, Con{W(w), st}, Lc.put(ls, t, W(w)), s) : R.Cfg}
  R.then(fx, S.At(e, Con{Bl.Is.instr(Fo.Is.wrap{}, t), k2}, Con{S.V(H.W64(h, U32{a})), us}, ls, s), S.At(e, k2, Con{S.I(U32{a}), us}, ls, s), d, 13n+z, z,
    low(fx, e, t, h, U32{a}, k2, us, ls, s),
    R.then(fx, S.At(e, k2, Con{S.I(U32{a}), us}, ls, s), S.At(e, k1, Con{F(a), us}, ls, s), d, 12n+z, z,
      from(fx, e, t, a, k1, us, ls, s), ran(fx, e, t, w, v, x, k, st, Con{F(a), us}, ls, s, z, hw, hv)))

def two(-fx: Ex.Wasm.Fixed, +e: S.Env, +t: U32, +o: F32.Flo, +w: Word(Nu.n32()), +h: U32, +a: Word(Nu.n32()), +g: U32, +b: Word(Nu.n32()), +k: Code(), +st: Lc.Values(), +ls: Lc.Values(), +s: Ex.Wasm.Store, +z: Nat,
  hw: {Bl.How.of(Bl.Flo.instr(o), Con{F(b), Con{F(a), st}}) == Bl.How.float{w, st} : Bl.How}, +ht: Lc.InLocals(t, ls)) ->
  R.Goes(fx, S.At(e, Bl.Is.code(Fo.Flo.two(o), t, k), Con{S.V(H.W64(g, U32{b})), Con{S.V(H.W64(h, U32{a})), st}}, ls, s), S.At(e, k, Con{W(w), st}, Lc.put(ls, t, W(w)), s), 18n+z, z):
  +y = {S.V(H.W64(g, U32{b})) : Sx.Wasm.Value}
  +l1 = Lc.put(ls, t, y)
  +k4 = {Bl.Is.code(Fo.Flo.one(o), t, k) : Code()}
  +k3 = {Con{Bl.Is.instr(Fo.Is.get{}, t), k4} : Code()}
  +k2 = {Con{Bl.Is.instr(Fo.Is.from{}, t), k3} : Code()}
  +k1 = {Con{Bl.Is.instr(Fo.Is.wrap{}, t), k2} : Code()}
  +x = {S.V(H.W64(h, U32{a})) : Sx.Wasm.Value}
  %Lc.put.put(ls, t, y, W(w)) : R.Goes(fx, S.At(e, Con{Bl.Is.instr(Fo.Is.set{}, t), k1}, Con{y, Con{x, st}}, ls, s), S.At(e, k, Con{W(w), st}, _, s), 18n+z, z)
  +d = {S.At(e, k, Con{W(w), st}, Lc.put(l1, t, W(w)), s) : R.Cfg}
  R.then(fx, S.At(e, Con{Bl.Is.instr(Fo.Is.set{}, t), k1}, Con{y, Con{x, st}}, ls, s), S.At(e, k1, Con{x, st}, l1, s), d, 17n+z, z, S.set(fx, e, t, y, k1, Con{x, st}, ls, s),
    R.then(fx, S.At(e, k1, Con{x, st}, l1, s), S.At(e, k2, Con{S.I(U32{a}), st}, l1, s), d, 16n+z, z, low(fx, e, t, h, U32{a}, k2, st, l1, s),
      R.then(fx, S.At(e, k2, Con{S.I(U32{a}), st}, l1, s), S.At(e, k3, Con{F(a), st}, l1, s), d, 15n+z, z, from(fx, e, t, a, k3, st, l1, s),
        R.then(fx, S.At(e, k3, Con{F(a), st}, l1, s), S.At(e, k4, Con{y, Con{F(a), st}}, l1, s), d, 14n+z, z, S.get(fx, e, t, y, k4, Con{F(a), st}, l1, s, Lc.at.put(ls, t, y, ht)),
          one(fx, e, t, o, w, y, g, b, k, st, Con{F(a), st}, l1, s, z, hw, Lc.at.put(ls, t, y, ht))))))

# w: the bits of the float that the number a gives
def number(-fx: Ex.Wasm.Fixed, +e: S.Env, +t: U32, +w: Word(Nu.n32()), +h: U32, +a: Word(Nu.n32()), +k: Code(), +st: Lc.Values(), +ls: Lc.Values(), +s: Ex.Wasm.Store, +z: Nat, hc: {F32.Float32.convert(a) == w : Word(Nu.n32())}) ->
  R.Goes(fx, S.At(e, Bl.Is.code(Fo.Flo.code(F32.Flo.convert{}), t, k), Con{S.V(H.W64(h, U32{a})), st}, ls, s), S.At(e, k, Con{W(w), st}, Lc.put(ls, t, W(w)), s), 5n+z, z):
  +k4 = {Con{Sx.Wasm.Instr.local_tee{t}, k} : Code()}
  +k3 = {Con{Bl.Is.instr(Fo.Is.wide{}, t), k4} : Code()}
  +k2 = {Con{Bl.Is.instr(Fo.Is.bits{}, t), k3} : Code()}
  +k1 = {Con{Bl.Is.instr(Fo.Is.op{F32.Flo.convert{}}, t), k2} : Code()}
  +d = {S.At(e, k, Con{W(w), st}, Lc.put(ls, t, W(w)), s) : R.Cfg}
  R.then(fx, S.At(e, Con{Bl.Is.instr(Fo.Is.wrap{}, t), k1}, Con{S.V(H.W64(h, U32{a})), st}, ls, s), S.At(e, k1, Con{S.I(U32{a}), st}, ls, s), d, 4n+z, z, low(fx, e, t, h, U32{a}, k1, st, ls, s),
    R.then(fx, S.At(e, k1, Con{S.I(U32{a}), st}, ls, s), S.At(e, k2, Con{F(w), st}, ls, s), d, 3n+z, z,
        (%hc : {R.Cfg.step(fx, S.At(e, k1, Con{S.I(U32{a}), st}, ls, s)) == S.At(e, k2, Con{F(_), st}, ls, s) : R.Cfg}; convert(fx, e, t, a, k2, st, ls, s) : {R.Cfg.step(fx, S.At(e, k1, Con{S.I(U32{a}), st}, ls, s)) == S.At(e, k2, Con{F(w), st}, ls, s) : R.Cfg}),
      R.then(fx, S.At(e, k2, Con{F(w), st}, ls, s), S.At(e, k3, Con{S.I(U32{w}), st}, ls, s), d, 2n+z, z, bits(fx, e, t, w, k3, st, ls, s),
        R.then(fx, S.At(e, k3, Con{S.I(U32{w}), st}, ls, s), S.At(e, k4, Con{W(w), st}, ls, s), d, 1n+z, z, S.extend(fx, e, U32{w}, k4, st, ls, s),
          R.one(fx, S.At(e, k4, Con{W(w), st}, ls, s), d, z, S.tee(fx, e, t, W(w), k, st, ls, s))))))
