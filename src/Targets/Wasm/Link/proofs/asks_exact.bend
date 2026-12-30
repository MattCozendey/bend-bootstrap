# Link: what a test of a constructor with a cell says
# ===================================================
#
# The test Nt.Test.exact{k, i}: the word has the label k and i fields.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ./table.bend as Tb
import ./nums.bend as Nu
import ./rel.bend as Re
import ./special.bend as Sp
import ./ctors.bend as Ct
import ./asks_count.bend as Co

def and.first(a: Bool, -b: Bool, h: {a == False{} : Bool}) -> {False{} == Bool.and(a, b) : Bool}:
  match a:
    case True{}: K.ft({False{} == Bool.and(True{}, b) : Bool}, h)
    case False{}: {==}

def and.second(a: Bool, b: Bool, h: {False{} == b : Bool}) -> {False{} == Bool.and(a, b) : Bool}:
  match a b:
    case True{} True{}: h
    case True{} False{}: {==}
    case False{} _: {==}

def and.same(a: Bool) -> {Bool.and(a, a) == Bool.and(a, True{}) : Bool}:
  match a:
    case True{}: {==}
    case False{}: {==}

def and.again(a: Bool, -b: Bool) -> {Bool.and(a, Bool.and(a, b)) == Bool.and(a, b) : Bool}:
  match a:
    case True{}: {==}
    case False{}: {==}

# Shared dispatcher for Nt.Test.exact{j, i}
# -----------------------------------------

type Mode is Data:
  M.bare{j: Tb.Key()}
  M.celled{j: Tb.Key(), i: Nat}
  M.false{}
  M.same0{s: Nt.Special, j: Tb.Key()}
  M.sameN{s: Nt.Special, j: Tb.Key(), i: Nat}

def Mode.g(m: Mode, +x: Nt.Wd) -> Bool:
  match m:
    case M.bare{j}: Ct.Bare(x, j)
    case M.celled{j, i}: Ct.Celled(x, j, i)
    case M.false{}: False{}
    case M.same0{s, +j}: Bool.and(Bool.or(Ct.Is(s, x), Ct.Lab(x, j)), Bool.or(Ct.Packed(x), Ct.Bare(x, j)))
    case M.sameN{s, +j, i}: Bool.and(Bool.or(Ct.Is(s, x), Ct.Lab(x, j)), Bool.or(Ct.Packed(x), Ct.Celled(x, j, i)))

def mode.f(m: Mode, +x: Nt.Wd, -b: Bool,
  h_is: @+s: Nt.Special -> {Ct.Is(s, x) == False{} : Bool},
  h_lab: @+j: Tb.Key() -> {Ct.Lab(x, j) == False{} : Bool},
  h_bare: @+j: Tb.Key() -> {Ct.Bare(x, j) == False{} : Bool},
  h_cel: @+j: Tb.Key() -> @+i: Nat -> {Ct.Celled(x, j, i) == False{} : Bool},
  e: {Some{False{}} == Some{b} : Maybe<&2, Bool>}) -> {Mode.g(m, x) == b : Bool}:
  match m:
    case M.bare{+j}: Equal.trans(Bool, Ct.Bare(x, j), False{}, b, h_bare(j), K.some.inj(Bool, False{}, b, e))
    case M.celled{+j, +i}: Equal.trans(Bool, Ct.Celled(x, j, i), False{}, b, h_cel(j, i), K.some.inj(Bool, False{}, b, e))
    case M.false{}: K.some.inj(Bool, False{}, b, e)
    case M.same0{+s, +j}:
      %Equal.sym(Bool, Ct.Is(s, x), False{}, h_is(s)) : {Bool.and(Bool.or(_, Ct.Lab(x, j)), Bool.or(Ct.Packed(x), Ct.Bare(x, j))) == b : Bool}
      %Equal.sym(Bool, Ct.Lab(x, j), False{}, h_lab(j)) : {Bool.and(Bool.or(False{}, _), Bool.or(Ct.Packed(x), Ct.Bare(x, j))) == b : Bool}
      K.some.inj(Bool, False{}, b, e)
    case M.sameN{+s, +j, +i}:
      %Equal.sym(Bool, Ct.Is(s, x), False{}, h_is(s)) : {Bool.and(Bool.or(_, Ct.Lab(x, j)), Bool.or(Ct.Packed(x), Ct.Celled(x, j, i))) == b : Bool}
      %Equal.sym(Bool, Ct.Lab(x, j), False{}, h_lab(j)) : {Bool.and(Bool.or(False{}, _), Bool.or(Ct.Packed(x), Ct.Celled(x, j, i))) == b : Bool}
      K.some.inj(Bool, False{}, b, e)

def exact.by(x: Nt.Wd, +m: Mode, +j: Tb.Key(), +i: Nat, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x),
  e: {Nt.Test.run(Nt.Test.exact{j, i}, x, y) == Some{b} : Maybe<&2, Bool>},
  h_ptr: @+k: Tb.Key() -> @+c: Nat -> @+d: Bool -> @+a: Nat -> @+u: Bool -> Re.Ok(n, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, u}) -> {Some{Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(i, c))} == Some{b} : Maybe<&2, Bool>} -> {Mode.g(m, Nt.Wd.ptr{Nt.Cell.ctor{k, c}, d, a, u}) == b : Bool},
  h_ctor: @+k: Tb.Key() -> {Some{Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(i, 0n))} == Some{b} : Maybe<&2, Bool>} -> {Mode.g(m, Nt.Wd.ctor{k}) == b : Bool},
  h_odd: @+k: Tb.Key() -> {Some{False{}} == Some{b} : Maybe<&2, Bool>} -> {Mode.g(m, Nt.Wd.odd{k}) == b : Bool},
  h0: {Some{Bool.and(Sd.Name.is_eq(Nt.Name.zero(), j), Nat.is_eq(i, 0n))} == Some{b} : Maybe<&2, Bool>} -> {Mode.g(m, Nt.Wd.nat{0n}) == b : Bool},
  h1: @+c: Nat -> {Some{Bool.and(Sd.Name.is_eq(Nt.Name.succ(), j), Nat.is_eq(i, 1n))} == Some{b} : Maybe<&2, Bool>} -> {Mode.g(m, Nt.Wd.nat{1n+c}) == b : Bool},
  h2: {Some{Bool.and(Sd.Name.is_eq(Pg.Program.name.wnil(), j), Nat.is_eq(i, 0n))} == Some{b} : Maybe<&2, Bool>} -> {Mode.g(m, Nt.Wd.word{0n, WNil{}}) == b : Bool},
  h3: @+c: Nat -> @+b0: Bool -> @+w: Word(c) -> {Some{Bool.and(Sd.Name.is_eq(Pg.Program.name.wcon(), j), Nat.is_eq(i, 2n))} == Some{b} : Maybe<&2, Bool>} -> {Mode.g(m, Nt.Wd.word{1n+c, WCon{b0, w}}) == b : Bool},
  h4: @+w: Word(32n) -> {Some{Bool.and(Sd.Name.is_eq(Nt.Name.u32(), j), Nat.is_eq(i, 1n))} == Some{b} : Maybe<&2, Bool>} -> {Mode.g(m, Nt.Wd.u32{w}) == b : Bool}) -> {Mode.g(m, x) == b : Bool}:
  match x o e:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +c}, +d, +a, +u} o0 e0: h_ptr(k, c, d, a, u, o0, e0)
    case Nt.Wd.ctor{+k} _ e0: h_ctor(k, e0)
    case Nt.Wd.odd{+k} _ e0: h_odd(k, e0)
    case Nt.Wd.nat{0n} _ e0: h0(e0)
    case Nt.Wd.nat{1n++c} _ e0: h1(c, e0)
    case Nt.Wd.word{0n, WNil{}} _ e0: h2(e0)
    case Nt.Wd.word{1n++c, WCon{+b0, +w}} _ e0: h3(c, b0, w, e0)
    case Nt.Wd.u32{+w} _ e0: h4(w, e0)
    case Nt.Wd.none{} _ e0: K.none.some(Bool, {Mode.g(m, Nt.Wd.none{}) == b : Bool}, b, e0)
    case Nt.Wd.hdr{+c, +f} _ e0: K.none.some(Bool, {Mode.g(m, Nt.Wd.hdr{c, f}) == b : Bool}, b, e0)
    case Nt.Wd.fwd{+a} _ e0: K.none.some(Bool, {Mode.g(m, Nt.Wd.fwd{a}) == b : Bool}, b, e0)
    case Nt.Wd.adr{+a} _ e0: K.none.some(Bool, {Mode.g(m, Nt.Wd.adr{a}) == b : Bool}, b, e0)
    case Nt.Wd.num{+c} _ e0: K.none.some(Bool, {Mode.g(m, Nt.Wd.num{c}) == b : Bool}, b, e0)
    case Nt.Wd.slot{+a, +c} _ e0: K.none.some(Bool, {Mode.g(m, Nt.Wd.slot{a, c}) == b : Bool}, b, e0)
    case Nt.Wd.raw{+bs} _ e0: K.none.some(Bool, {Mode.g(m, Nt.Wd.raw{bs}) == b : Bool}, b, e0)
    case Nt.Wd.flat{+ws, +pg} _ e0: K.none.some(Bool, {Mode.g(m, Nt.Wd.flat{ws, pg}) == b : Bool}, b, e0)
    case Nt.Wd.ptr{Nt.Cell.pair{+q}, +d, +a, +u} _ e0: mode.f(m, Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, u}, b, _ => {==}, _ => {==}, _ => {==}, _ => _ => {==}, e0)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +u} _ e0: mode.f(m, Nt.Wd.ptr{Nt.Cell.con{}, d, a, u}, b, _ => {==}, _ => {==}, _ => {==}, _ => _ => {==}, e0)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +u} _ e0: mode.f(m, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, u}, b, _ => {==}, _ => {==}, _ => {==}, _ => _ => {==}, e0)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +u} _ e0: mode.f(m, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, u}, b, _ => {==}, _ => {==}, _ => {==}, _ => _ => {==}, e0)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +u} _ e0: mode.f(m, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, u}, b, _ => {==}, _ => {==}, _ => {==}, _ => _ => {==}, e0)
    case Nt.Wd.lab{+k} _ e0: mode.f(m, Nt.Wd.lab{k}, b, _ => {==}, _ => {==}, _ => {==}, _ => _ => {==}, e0)
    case Nt.Wd.rfl{} _ e0: mode.f(m, Nt.Wd.rfl{}, b, _ => {==}, _ => {==}, _ => {==}, _ => _ => {==}, e0)
    case Nt.Wd.opq{} _ e0: mode.f(m, Nt.Wd.opq{}, b, _ => {==}, _ => {==}, _ => {==}, _ => _ => {==}, e0)
    case Nt.Wd.nil{} _ e0: mode.f(m, Nt.Wd.nil{}, b, _ => {==}, _ => {==}, _ => {==}, _ => _ => {==}, e0)
    case Nt.Wd.fun{+f} _ e0: mode.f(m, Nt.Wd.fun{f}, b, _ => {==}, _ => {==}, _ => {==}, _ => _ => {==}, e0)
    case Nt.Wd.exp{+f} _ e0: mode.f(m, Nt.Wd.exp{f}, b, _ => {==}, _ => {==}, _ => {==}, _ => _ => {==}, e0)
    case Nt.Wd.arr{+a, +s, +k, +u} _ e0: mode.f(m, Nt.Wd.arr{a, s, k, u}, b, _ => {==}, _ => {==}, _ => {==}, _ => _ => {==}, e0)

def exact.bare(x: Nt.Wd, +j: Tb.Key(), -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x),
  e: {Nt.Test.run(Nt.Test.exact{j, 0n}, x, y) == Some{b} : Maybe<&2, Bool>},
  h0: {Some{Bool.and(Sd.Name.is_eq(Nt.Name.zero(), j), True{})} == Some{b} : Maybe<&2, Bool>} -> {False{} == b : Bool},
  h1: {Some{Bool.and(Sd.Name.is_eq(Nt.Name.succ(), j), False{})} == Some{b} : Maybe<&2, Bool>} -> {False{} == b : Bool},
  h2: {Some{Bool.and(Sd.Name.is_eq(Pg.Program.name.wnil(), j), True{})} == Some{b} : Maybe<&2, Bool>} -> {False{} == b : Bool},
  h3: {Some{Bool.and(Sd.Name.is_eq(Pg.Program.name.wcon(), j), False{})} == Some{b} : Maybe<&2, Bool>} -> {False{} == b : Bool},
  h4: {Some{Bool.and(Sd.Name.is_eq(Nt.Name.u32(), j), False{})} == Some{b} : Maybe<&2, Bool>} -> {False{} == b : Bool}) -> {Ct.Bare(x, j) == b : Bool}:
  exact.by(x, M.bare{j}, j, 0n, y, b, n, o, e,
    +k => +c => +d0 => +a0 => +u0 => o0 => e0 => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(0n, c)), b, and.second(Sd.Name.is_eq(k, j), Nat.is_eq(0n, c), Co.celled.zero(n, k, c, d0, a0, u0, o0)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(0n, c)), b, e0)),
    +k => e0 => Equal.trans(Bool, Sd.Name.is_eq(k, j), Bool.and(Sd.Name.is_eq(k, j), True{}), b, Equal.sym(Bool, Bool.and(Sd.Name.is_eq(k, j), True{}), Sd.Name.is_eq(k, j), K.and.t(Sd.Name.is_eq(k, j))), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, j), True{}), b, e0)),
    _ => e0 => K.some.inj(Bool, False{}, b, e0),
    h0, _ => h1, h2, _ => _ => _ => h3, _ => h4)

def exact.celled(x: Nt.Wd, +j: Tb.Key(), +p: Nat, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x),
  e: {Nt.Test.run(Nt.Test.exact{j, 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>},
  h0: {Some{Bool.and(Sd.Name.is_eq(Nt.Name.zero(), j), False{})} == Some{b} : Maybe<&2, Bool>} -> {False{} == b : Bool},
  h1: {Some{Bool.and(Sd.Name.is_eq(Nt.Name.succ(), j), Nat.is_eq(1n+p, 1n))} == Some{b} : Maybe<&2, Bool>} -> {False{} == b : Bool},
  h2: {Some{Bool.and(Sd.Name.is_eq(Pg.Program.name.wnil(), j), False{})} == Some{b} : Maybe<&2, Bool>} -> {False{} == b : Bool},
  h3: {Some{Bool.and(Sd.Name.is_eq(Pg.Program.name.wcon(), j), Nat.is_eq(1n+p, 2n))} == Some{b} : Maybe<&2, Bool>} -> {False{} == b : Bool},
  h4: {Some{Bool.and(Sd.Name.is_eq(Nt.Name.u32(), j), Nat.is_eq(1n+p, 1n))} == Some{b} : Maybe<&2, Bool>} -> {False{} == b : Bool}) -> {Ct.Celled(x, j, 1n+p) == b : Bool}:
  exact.by(x, M.celled{j, 1n+p}, j, 1n+p, y, b, n, o, e,
    +k => +c => _ => _ => _ => _ => e0 => Equal.trans(Bool, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(c, 1n+p)), Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, c)), b, Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, j), z), Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c), Q.neq.sym(c, 1n+p)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, c)), b, e0)),
    +k => e0 => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, j), False{}), b, and.second(Sd.Name.is_eq(k, j), False{}, {==}), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, j), False{}), b, e0)),
    _ => e0 => K.some.inj(Bool, False{}, b, e0),
    h0, _ => h1, h2, _ => _ => _ => h3, _ => h4)

def exact.many(x: Nt.Wd, +j: Tb.Key(), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x),
  e: {Nt.Test.run(Nt.Test.exact{j, 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>},
  h0: {Some{Bool.and(Sd.Name.is_eq(Nt.Name.zero(), j), False{})} == Some{b} : Maybe<&2, Bool>} -> {False{} == b : Bool},
  h1: {Some{Bool.and(Sd.Name.is_eq(Nt.Name.succ(), j), Nat.is_eq(1n+p, 1n))} == Some{b} : Maybe<&2, Bool>} -> {False{} == b : Bool},
  h2: {Some{Bool.and(Sd.Name.is_eq(Pg.Program.name.wnil(), j), False{})} == Some{b} : Maybe<&2, Bool>} -> {False{} == b : Bool},
  h3: {Some{Bool.and(Sd.Name.is_eq(Pg.Program.name.wcon(), j), Nat.is_eq(1n+p, 2n))} == Some{b} : Maybe<&2, Bool>} -> {False{} == b : Bool},
  h4: {Some{Bool.and(Sd.Name.is_eq(Nt.Name.u32(), j), Nat.is_eq(1n+p, 1n))} == Some{b} : Maybe<&2, Bool>} -> {False{} == b : Bool}) -> {False{} == b : Bool}:
  exact.by(x, M.false{}, j, 1n+p, y, b, n, o, e,
    +k => +c => +d0 => +a0 => +u0 => o0 => e0 => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, c)), b, and.second(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, c), Co.celled.big(n, k, c, d0, a0, u0, o0, p, hp)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(1n+p, c)), b, e0)),
    +k => e0 => Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(k, j), False{}), b, and.second(Sd.Name.is_eq(k, j), False{}, {==}), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, j), False{}), b, e0)),
    _ => e0 => K.some.inj(Bool, False{}, b, e0),
    h0, _ => h1, h2, _ => _ => _ => h3, _ => h4)

def exact.same0(x: Nt.Wd, +s: Nt.Special, +j: Tb.Key(), -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x),
  e: {Nt.Test.run(Nt.Test.exact{j, 0n}, x, y) == Some{b} : Maybe<&2, Bool>},
  h0: {Some{Bool.and(Sd.Name.is_eq(Nt.Name.zero(), j), True{})} == Some{b} : Maybe<&2, Bool>} -> {Bool.and(Bool.or(Ct.Is.num(0n, s), False{}), True{}) == b : Bool},
  h1: {Some{Bool.and(Sd.Name.is_eq(Nt.Name.succ(), j), False{})} == Some{b} : Maybe<&2, Bool>} -> {Bool.and(Bool.or(Ct.Is.num(1n, s), False{}), True{}) == b : Bool},
  h2: {Some{Bool.and(Sd.Name.is_eq(Pg.Program.name.wnil(), j), True{})} == Some{b} : Maybe<&2, Bool>} -> {Bool.and(Bool.or(Ct.Is.num(2n, s), False{}), True{}) == b : Bool},
  h3: {Some{Bool.and(Sd.Name.is_eq(Pg.Program.name.wcon(), j), False{})} == Some{b} : Maybe<&2, Bool>} -> {Bool.and(Bool.or(Ct.Is.num(3n, s), False{}), True{}) == b : Bool},
  h4: {Some{Bool.and(Sd.Name.is_eq(Nt.Name.u32(), j), False{})} == Some{b} : Maybe<&2, Bool>} -> {Bool.and(Bool.or(Ct.Is.num(4n, s), False{}), True{}) == b : Bool}) ->
  {Bool.and(Bool.or(Ct.Is(s, x), Ct.Lab(x, j)), Bool.or(Ct.Packed(x), Ct.Bare(x, j))) == b : Bool}:
  exact.by(x, M.same0{s, j}, j, 0n, y, b, n, o, e,
    +k => +c => +d0 => +a0 => +u0 => o0 => e0 => Equal.trans(Bool, Bool.and(Sd.Name.is_eq(k, j), False{}), Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(0n, c)), b, Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, j), z), False{}, Nat.is_eq(0n, c), Co.celled.zero(n, k, c, d0, a0, u0, o0)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(0n, c)), b, e0)),
    +k => e0 => Equal.trans(Bool, Bool.and(Sd.Name.is_eq(k, j), Sd.Name.is_eq(k, j)), Bool.and(Sd.Name.is_eq(k, j), True{}), b, and.same(Sd.Name.is_eq(k, j)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, j), True{}), b, e0)),
    +k => e0 => Equal.trans(Bool, Bool.and(Sd.Name.is_eq(k, j), False{}), False{}, b, K.and.f(Sd.Name.is_eq(k, j)), K.some.inj(Bool, False{}, b, e0)),
    h0, _ => h1, h2, _ => _ => _ => h3, _ => h4)

def exact.sameN(x: Nt.Wd, +s: Nt.Special, +j: Tb.Key(), +i: Nat, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x),
  e: {Nt.Test.run(Nt.Test.exact{j, i}, x, y) == Some{b} : Maybe<&2, Bool>},
  h_ct: @+k: Tb.Key() -> {Some{Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(i, 0n))} == Some{b} : Maybe<&2, Bool>} -> {Bool.and(Sd.Name.is_eq(k, j), False{}) == b : Bool},
  h0: {Some{Bool.and(Sd.Name.is_eq(Nt.Name.zero(), j), Nat.is_eq(i, 0n))} == Some{b} : Maybe<&2, Bool>} -> {Bool.and(Bool.or(Ct.Is.num(0n, s), False{}), True{}) == b : Bool},
  h1: {Some{Bool.and(Sd.Name.is_eq(Nt.Name.succ(), j), Nat.is_eq(i, 1n))} == Some{b} : Maybe<&2, Bool>} -> {Bool.and(Bool.or(Ct.Is.num(1n, s), False{}), True{}) == b : Bool},
  h2: {Some{Bool.and(Sd.Name.is_eq(Pg.Program.name.wnil(), j), Nat.is_eq(i, 0n))} == Some{b} : Maybe<&2, Bool>} -> {Bool.and(Bool.or(Ct.Is.num(2n, s), False{}), True{}) == b : Bool},
  h3: {Some{Bool.and(Sd.Name.is_eq(Pg.Program.name.wcon(), j), Nat.is_eq(i, 2n))} == Some{b} : Maybe<&2, Bool>} -> {Bool.and(Bool.or(Ct.Is.num(3n, s), False{}), True{}) == b : Bool},
  h4: {Some{Bool.and(Sd.Name.is_eq(Nt.Name.u32(), j), Nat.is_eq(i, 1n))} == Some{b} : Maybe<&2, Bool>} -> {Bool.and(Bool.or(Ct.Is.num(4n, s), False{}), True{}) == b : Bool}) ->
  {Bool.and(Bool.or(Ct.Is(s, x), Ct.Lab(x, j)), Bool.or(Ct.Packed(x), Ct.Celled(x, j, i))) == b : Bool}:
  exact.by(x, M.sameN{s, j, i}, j, i, y, b, n, o, e,
    +k => +c => _ => _ => _ => _ => e0 => K.trans3(Bool, Bool.and(Sd.Name.is_eq(k, j), Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(c, i))), Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(c, i)), Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(i, c)), b, and.again(Sd.Name.is_eq(k, j), Nat.is_eq(c, i)), Equal.cong(Bool, Bool, z => Bool.and(Sd.Name.is_eq(k, j), z), Nat.is_eq(c, i), Nat.is_eq(i, c), Q.neq.sym(c, i)), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(i, c)), b, e0)),
    h_ct,
    +k => e0 => Equal.trans(Bool, Bool.and(Sd.Name.is_eq(k, j), False{}), False{}, b, K.and.f(Sd.Name.is_eq(k, j)), K.some.inj(Bool, False{}, b, e0)),
    h0, _ => h1, h2, _ => _ => _ => h3, _ => h4)

def other.num(+nm: Tb.Key(), +j: Tb.Key(), +c: Bool, -b: Bool, h: {Sd.Name.is_eq(nm, j) == False{} : Bool}, e: {Some{Bool.and(Sd.Name.is_eq(nm, j), c)} == Some{b} : Maybe<&2, Bool>}) -> {False{} == b : Bool}:
  Equal.trans(Bool, False{}, Bool.and(Sd.Name.is_eq(nm, j), c), b, and.first(Sd.Name.is_eq(nm, j), c, h), K.some.inj(Bool, Bool.and(Sd.Name.is_eq(nm, j), c), b, e))

def same.t(-b: Bool, e: {Some{True{}} == Some{b} : Maybe<&2, Bool>}) -> {True{} == b : Bool}:
  K.some.inj(Bool, True{}, b, e)

def same.f(-b: Bool, e: {Some{False{}} == Some{b} : Maybe<&2, Bool>}) -> {False{} == b : Bool}:
  K.some.inj(Bool, False{}, b, e)

# A label that is no name of a number
# -----------------------------------

def none.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +j: Tb.Key(), +s: Sp.Other(j), e: {Nt.Test.run(Nt.Test.exact{j, 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Bare(x, j) == b : Bool}:
  exact.bare(x, j, y, b, n, o, e,
    e0 => other.num(Nt.Name.zero(), j, True{}, b, Sp.not.zero(j, s), e0), e0 => other.num(Nt.Name.succ(), j, False{}, b, Sp.not.succ(j, s), e0),
    e0 => other.num(Pg.Program.name.wnil(), j, True{}, b, Sp.not.wnil(j, s), e0), e0 => other.num(Pg.Program.name.wcon(), j, False{}, b, Sp.not.wcon(j, s), e0),
    e0 => other.num(Nt.Name.u32(), j, False{}, b, Sp.not.u32(j, s), e0))

def none.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +j: Tb.Key(), +s: Sp.Other(j), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{j, 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Celled(x, j, 1n+p) == b : Bool}:
  exact.celled(x, j, p, y, b, n, o, e,
    e0 => other.num(Nt.Name.zero(), j, False{}, b, Sp.not.zero(j, s), e0), e0 => other.num(Nt.Name.succ(), j, Nat.is_eq(1n+p, 1n), b, Sp.not.succ(j, s), e0),
    e0 => other.num(Pg.Program.name.wnil(), j, False{}, b, Sp.not.wnil(j, s), e0), e0 => other.num(Pg.Program.name.wcon(), j, Nat.is_eq(1n+p, 2n), b, Sp.not.wcon(j, s), e0),
    e0 => other.num(Nt.Name.u32(), j, Nat.is_eq(1n+p, 1n), b, Sp.not.u32(j, s), e0))

def none.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +j: Tb.Key(), +s: Sp.Other(j), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{j, 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {False{} == b : Bool}:
  exact.many(x, j, p, hp, y, b, n, o, e,
    e0 => other.num(Nt.Name.zero(), j, False{}, b, Sp.not.zero(j, s), e0), e0 => other.num(Nt.Name.succ(), j, Nat.is_eq(1n+p, 1n), b, Sp.not.succ(j, s), e0),
    e0 => other.num(Pg.Program.name.wnil(), j, False{}, b, Sp.not.wnil(j, s), e0), e0 => other.num(Pg.Program.name.wcon(), j, Nat.is_eq(1n+p, 2n), b, Sp.not.wcon(j, s), e0),
    e0 => other.num(Nt.Name.u32(), j, Nat.is_eq(1n+p, 1n), b, Sp.not.u32(j, s), e0))

# The names of numbers
# --------------------

def zero.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.exact{Nt.Name.zero(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.or(Ct.Is(Nt.Special.zero{}, x), Ct.Lab(x, Nt.Name.zero())), Bool.or(Ct.Packed(x), Ct.Bare(x, Nt.Name.zero()))) == b : Bool}:
  exact.same0(x, Nt.Special.zero{}, Nt.Name.zero(), y, b, n, o, e, same.t(b), same.f(b), same.f(b), same.f(b), same.f(b))

def zero.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(0n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.zero(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Bare(x, Nt.Name.zero()) == b : Bool}:
  exact.bare(x, Nt.Name.zero(), y, b, n, o, e, Co.hit.one(True{}, 0n, 0n, b, False{}, Co.not.eq(0n, 0n, d)), same.f(b), same.f(b), same.f(b), same.f(b))

def zero.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(0n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.zero(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Celled(x, Nt.Name.zero(), 1n+p) == b : Bool}:
  exact.celled(x, Nt.Name.zero(), p, y, b, n, o, e, same.f(b), same.f(b), same.f(b), same.f(b), same.f(b))

def zero.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(0n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.zero(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {False{} == b : Bool}:
  exact.many(x, Nt.Name.zero(), p, hp, y, b, n, o, e, same.f(b), same.f(b), same.f(b), same.f(b), same.f(b))

def succ.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.exact{Nt.Name.succ(), 1n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.or(Ct.Is(Nt.Special.succ{}, x), Ct.Lab(x, Nt.Name.succ())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.succ(), 1n))) == b : Bool}:
  exact.sameN(x, Nt.Special.succ{}, Nt.Name.succ(), 1n, y, b, n, o, e, +k => e0 => K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.succ()), False{}), b, e0), same.f(b), same.t(b), same.f(b), same.f(b), same.f(b))

def succ.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(1n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.succ(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Bare(x, Nt.Name.succ()) == b : Bool}:
  exact.bare(x, Nt.Name.succ(), y, b, n, o, e, same.f(b), same.f(b), same.f(b), same.f(b), same.f(b))

def succ.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(1n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.succ(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Celled(x, Nt.Name.succ(), 1n+p) == b : Bool}:
  exact.celled(x, Nt.Name.succ(), p, y, b, n, o, e, same.f(b), Co.hit.one(True{}, 1n, 1n+p, b, False{}, Co.not.eq(1n, 1n+p, d)), same.f(b), same.f(b), same.f(b))

def succ.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(1n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.succ(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {False{} == b : Bool}:
  exact.many(x, Nt.Name.succ(), p, hp, y, b, n, o, e, same.f(b), Co.hit.one(True{}, 1n, 1n+p, b, False{}, Co.not.eq(1n, 1n+p, d)), same.f(b), same.f(b), same.f(b))

def wnil.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wnil(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.or(Ct.Is(Nt.Special.wnil{}, x), Ct.Lab(x, Pg.Program.name.wnil())), Bool.or(Ct.Packed(x), Ct.Bare(x, Pg.Program.name.wnil()))) == b : Bool}:
  exact.same0(x, Nt.Special.wnil{}, Pg.Program.name.wnil(), y, b, n, o, e, same.f(b), same.f(b), same.t(b), same.f(b), same.f(b))

def wnil.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(0n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wnil(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Bare(x, Pg.Program.name.wnil()) == b : Bool}:
  exact.bare(x, Pg.Program.name.wnil(), y, b, n, o, e, same.f(b), same.f(b), Co.hit.one(True{}, 0n, 0n, b, False{}, Co.not.eq(0n, 0n, d)), same.f(b), same.f(b))

def wnil.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(0n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wnil(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Celled(x, Pg.Program.name.wnil(), 1n+p) == b : Bool}:
  exact.celled(x, Pg.Program.name.wnil(), p, y, b, n, o, e, same.f(b), same.f(b), same.f(b), same.f(b), same.f(b))

def wnil.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(0n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wnil(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {False{} == b : Bool}:
  exact.many(x, Pg.Program.name.wnil(), p, hp, y, b, n, o, e, same.f(b), same.f(b), same.f(b), same.f(b), same.f(b))

def wcon.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wcon(), 2n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.or(Ct.Is(Nt.Special.wcon{}, x), Ct.Lab(x, Pg.Program.name.wcon())), Bool.or(Ct.Packed(x), Ct.Celled(x, Pg.Program.name.wcon(), 2n))) == b : Bool}:
  exact.sameN(x, Nt.Special.wcon{}, Pg.Program.name.wcon(), 2n, y, b, n, o, e, +k => e0 => K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), False{}), b, e0), same.f(b), same.f(b), same.f(b), same.t(b), same.f(b))

def wcon.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(2n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wcon(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Bare(x, Pg.Program.name.wcon()) == b : Bool}:
  exact.bare(x, Pg.Program.name.wcon(), y, b, n, o, e, same.f(b), same.f(b), same.f(b), same.f(b), same.f(b))

def wcon.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(2n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wcon(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Celled(x, Pg.Program.name.wcon(), 1n+p) == b : Bool}:
  exact.celled(x, Pg.Program.name.wcon(), p, y, b, n, o, e, same.f(b), same.f(b), same.f(b), Co.hit.one(True{}, 2n, 1n+p, b, False{}, Co.not.eq(2n, 1n+p, d)), same.f(b))

def wcon.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(2n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Pg.Program.name.wcon(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {False{} == b : Bool}:
  exact.many(x, Pg.Program.name.wcon(), p, hp, y, b, n, o, e, same.f(b), same.f(b), same.f(b), Co.hit.one(True{}, 2n, 1n+p, b, False{}, Co.not.eq(2n, 1n+p, d)), same.f(b))

def u32.same(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), e: {Nt.Test.run(Nt.Test.exact{Nt.Name.u32(), 1n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.or(Ct.Is(Nt.Special.u32{}, x), Ct.Lab(x, Nt.Name.u32())), Bool.or(Ct.Packed(x), Ct.Celled(x, Nt.Name.u32(), 1n))) == b : Bool}:
  exact.sameN(x, Nt.Special.u32{}, Nt.Name.u32(), 1n, y, b, n, o, e, +k => e0 => K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.u32()), False{}), b, e0), same.f(b), same.f(b), same.f(b), same.f(b), same.t(b))

def u32.zero(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +d: {Nat.is_eq(1n, 0n) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.u32(), 0n}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Bare(x, Nt.Name.u32()) == b : Bool}:
  exact.bare(x, Nt.Name.u32(), y, b, n, o, e, same.f(b), same.f(b), same.f(b), same.f(b), same.f(b))

def u32.some(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == True{} : Bool}, +d: {Nat.is_eq(1n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.u32(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Ct.Celled(x, Nt.Name.u32(), 1n+p) == b : Bool}:
  exact.celled(x, Nt.Name.u32(), p, y, b, n, o, e, same.f(b), same.f(b), same.f(b), same.f(b), Co.hit.one(True{}, 1n, 1n+p, b, False{}, Co.not.eq(1n, 1n+p, d)))

def u32.many(x: Nt.Wd, -y: Nt.Wd, -b: Bool, +n: Nu.Nums, o: Re.Ok(n, x), +p: Nat, +hp: {Nat.is_lt(p, 15n) == False{} : Bool}, +d: {Nat.is_eq(1n, 1n+p) == False{} : Bool}, e: {Nt.Test.run(Nt.Test.exact{Nt.Name.u32(), 1n+p}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {False{} == b : Bool}:
  exact.many(x, Nt.Name.u32(), p, hp, y, b, n, o, e, same.f(b), same.f(b), same.f(b), same.f(b), Co.hit.one(True{}, 1n, 1n+p, b, False{}, Co.not.eq(1n, 1n+p, d)))
