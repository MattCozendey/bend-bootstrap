# Which code the link takes
# =========================
#
# As Nt.Program.is_valid, but a code may also use the registers from 12 to 23: those that the runtime of a lane reads (../../../../Compiler/Runtime/lanes.bend). 8 to 11 are the places
# of the counts of pages, 15 and 16 those of the words 46 to 49 of control, which no code reads (../../Machine/proofs/may.bend), and 18 is the place of Wait.wide of ../../Machine/group.bend. It may write what it may read, but for 12 and 19, where the memory and the watched frames start: only the start of the program sets these. A collection of all of the old space sets 13 and 14. Each program that is valid in Native is valid here (of_native).

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li

def Reg.is_near(+i: Nat) -> Bool:
  Bool.or(Nat.is_le(12n, i) && Nat.is_lt(i, 15n), Nat.is_le(17n, i) && Nat.is_lt(i, 24n))

def Reg.is_lane(+i: Nat) -> Bool:
  Reg.is_near(i) && Bool.not(Nat.is_eq(18n, i))

def Reg.is_valid(+i: Nat) -> Bool:
  Bool.or(Nat.is_lt(i, 8n), Reg.is_lane(i))

# one that a function may write
def Reg.is_set(+i: Nat) -> Bool:
  Reg.is_valid(i) && Bool.not(Bool.or(Nat.is_eq(12n, i), Nat.is_eq(19n, i)))

def set.valid(+i: Nat, h: {Reg.is_set(i) == True{} : Bool}) -> {Reg.is_valid(i) == True{} : Bool}:
  K.and.l(Reg.is_valid(i), Bool.not(Bool.or(Nat.is_eq(12n, i), Nat.is_eq(19n, i))), h)

def Exp.is_valid(e: Nt.Exp, +n: Nat) -> Bool:
  match e:
    case Nt.Exp.loc{i}:
      Nat.is_lt(i, n)
    case Nt.Exp.imm{w}:
      Nt.Wd.is_const(w)
    case Nt.Exp.reg{i}:
      Reg.is_valid(i)
    case Nt.Exp.load{x, _}:
      Exp.is_valid(x, n)
    case Nt.Exp.field{_, x, _}:
      Exp.is_valid(x, n)
    case Nt.Exp.byte{x, y}:
      Exp.is_valid(x, n) && Exp.is_valid(y, n)
    case Nt.Exp.op{o, x, y}:
      Nt.Op.is_valid(o) && Exp.is_valid(x, n) && Exp.is_valid(y, n)
    case Nt.Exp.if{o, x, y, a, b}:
      Nt.Test.is_valid(o) && Exp.is_valid(x, n) && Exp.is_valid(y, n) && Exp.is_valid(a, n) && Exp.is_valid(b, n)

def Exp.all_valid(es: List<&2, Nt.Exp>, +n: Nat) -> Bool:
  match es:
    case Nil{}:
      True{}
    case Con{e, rest}:
      Exp.is_valid(e, n) && Exp.all_valid(rest, n)

# A program with a host may ask for any count of pages. A lane without one (w: False{}) asks for some, and a fixed count: Native says yes to a request for 0 pages
def Exp.is_some(e: Nt.Exp) -> Bool:
  match e:
    case Nt.Exp.imm{Nt.Wd.num{1n+_}}:
      True{}
    case _:
      False{}

def Exp.is_asked(+w: Bool, e: Nt.Exp) -> Bool:
  Bool.or(w, Exp.is_some(e))

def Ins.is_valid(+w: Bool, c: Nt.Ins, +n: Nat, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +d: Nat) -> Bool:
  match c:
    case Nt.Ins.let{e, c2}:
      Exp.is_valid(e, n) && Ins.is_valid(w, c2, 1n+n, fs, ds, d)
    case Nt.Ins.if{o, x, y, h, m}:
      Nt.Test.is_valid(o) && Exp.is_valid(x, n) && Exp.is_valid(y, n) && Ins.is_valid(w, h, n, fs, ds, d) && Ins.is_valid(w, m, n, fs, ds, d)
    case Nt.Ins.cell{_, es, c2}:
      Exp.all_valid(es, n) && Ins.is_valid(w, c2, 1n+n, fs, ds, d)
    case Nt.Ins.call{u, +es, c2}:
      Exp.all_valid(es, n) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d) && Ins.is_valid(w, c2, 1n+n, fs, ds, d)
    case Nt.Ins.fix{o, x, y, a, u, +es, c2}:
      Nt.Test.is_valid(o) && Exp.is_valid(x, n) && Exp.is_valid(y, n) && Exp.is_valid(a, n) &&
        Exp.all_valid(es, n) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d) && Ins.is_valid(w, c2, 1n+n, fs, ds, d)
    case Nt.Ins.store{a, _, e, c2}:
      Exp.is_valid(a, n) && Exp.is_valid(e, n) && Ins.is_valid(w, c2, n, fs, ds, d)
    case Nt.Ins.set{i, e, c2}:
      Reg.is_set(i) && Exp.is_valid(e, n) && Ins.is_valid(w, c2, n, fs, ds, d)
    case Nt.Ins.put{a, x, e, c2}:
      Exp.is_valid(a, n) && Exp.is_valid(x, n) && Exp.is_valid(e, n) && Ins.is_valid(w, c2, n, fs, ds, d)
    case Nt.Ins.grow{+e, c2}:
      Exp.is_valid(e, n) && Exp.is_asked(w, e) && Ins.is_valid(w, c2, 1n+n, fs, ds, d)
    case Nt.Ins.flat_get{e, c2}:
      Exp.is_valid(e, n) && Ins.is_valid(w, c2, 1n+n, fs, ds, d)
    case Nt.Ins.flat_set{a, e, c2}:
      Exp.is_valid(a, n) && Exp.is_valid(e, n) && Ins.is_valid(w, c2, n, fs, ds, d)
    case Nt.Ins.flat_grow{+e, c2}:
      Exp.is_valid(e, n) && Exp.is_asked(w, e) && Ins.is_valid(w, c2, 1n+n, fs, ds, d)
    case Nt.Ins.jump{+f, +es}:
      Exp.all_valid(es, n) && Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es)) && Nat.is_le(Nt.Fn.depth(f, ds), d)
    case Nt.Ins.goto{e, +es}:
      Exp.is_valid(e, n) && Exp.all_valid(es, n) && Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)) && Nat.is_le(Nt.Call.limit(), d)
    case Nt.Ins.ret{e}:
      Exp.is_valid(e, n)
    case Nt.Ins.trap{}:
      True{}

def Fun.all_valid(+w: Bool, gs: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>) -> Bool:
  match gs:
    case Nil{}:
      True{}
    case Con{Nt.Fun{f, +n, c}, rest}:
      Nat.is_lt(n, Nt.Fun.limit()) && Ins.is_valid(w, c, n, fs, ds, Nt.Fn.depth(f, ds)) && Fun.all_valid(w, rest, fs, ds)

def Program.is_valid(+w: Bool, p: Nt.Program, +ds: List<&2, Nat>) -> Bool:
  match p:
    case Nt.Program{+ps, alloc, run, _, _}:
      +fs = Nt.Parts.funs(ps)
      Nt.Fun.is_in(fs, Nt.Fn.rt{alloc}, 1n) && Nt.Fun.is_in(fs, Nt.Fn.rt{run}, 2n) && Fun.all_valid(w, fs, fs, ds)


# The two ranges of slots
# -----------------------

def cases.lane(q: Bool, -A: Type, +i: Nat, low: Li.Le(1n+i, 15n) -> A, high: Li.Le(17n, i) -> Li.Le(1n+i, 24n) -> A, +e: {Nat.is_le(12n, i) && Nat.is_lt(i, 15n) == q : Bool}, +h: {Bool.or(q, Nat.is_le(17n, i) && Nat.is_lt(i, 24n)) == True{} : Bool}) -> A:
  match q:
    case True{}:
      low(K.lt.le(i, 15n, K.and.r(Nat.is_le(12n, i), Nat.is_lt(i, 15n), e)))
    case False{}:
      high(K.and.l(Nat.is_le(17n, i), Nat.is_lt(i, 24n), h))(K.lt.le(i, 24n, K.and.r(Nat.is_le(17n, i), Nat.is_lt(i, 24n), h)))

def cases.if(q: Bool, -A: Type, +i: Nat, low: Li.Le(1n+i, 15n) -> A, high: Li.Le(17n, i) -> Li.Le(1n+i, 24n) -> A, +e: {Nat.is_lt(i, 8n) == q : Bool}, +h: {Bool.or(q, Reg.is_lane(i)) == True{} : Bool}) -> A:
  match q:
    case True{}:
      low(K.le.trans(1n+i, 8n, 15n, K.lt.le(i, 8n, e), {==}))
    case False{}:
      cases.lane(Nat.is_le(12n, i) && Nat.is_lt(i, 15n), A, i, low, high, {==}, K.and.l(Reg.is_near(i), Bool.not(Nat.is_eq(18n, i)), h))

def cases(-A: Type, +i: Nat, h: {Reg.is_valid(i) == True{} : Bool}, low: Li.Le(1n+i, 15n) -> A, high: Li.Le(17n, i) -> Li.Le(1n+i, 24n) -> A) -> A:
  cases.if(Nat.is_lt(i, 8n), A, i, low, high, {==}, h)

def sides.lane(q: Bool, -A: Type, +i: Nat, high: Li.Le(12n, i) -> Li.Le(1n+i, 24n) -> A, +e: {Nat.is_le(12n, i) && Nat.is_lt(i, 15n) == q : Bool}, +h: {Bool.or(q, Nat.is_le(17n, i) && Nat.is_lt(i, 24n)) == True{} : Bool}) -> A:
  match q:
    case True{}:
      high(K.and.l(Nat.is_le(12n, i), Nat.is_lt(i, 15n), e))(K.le.trans(1n+i, 15n, 24n, K.lt.le(i, 15n, K.and.r(Nat.is_le(12n, i), Nat.is_lt(i, 15n), e)), {==}))
    case False{}:
      high(K.le.trans(12n, 17n, i, {==}, K.and.l(Nat.is_le(17n, i), Nat.is_lt(i, 24n), h)))(K.lt.le(i, 24n, K.and.r(Nat.is_le(17n, i), Nat.is_lt(i, 24n), h)))

def sides.if(q: Bool, -A: Type, +i: Nat, low: Li.Le(1n+i, 8n) -> A, high: Li.Le(12n, i) -> Li.Le(1n+i, 24n) -> A, +e: {Nat.is_lt(i, 8n) == q : Bool}, +h: {Bool.or(q, Reg.is_lane(i)) == True{} : Bool}) -> A:
  match q:
    case True{}:
      low(K.lt.le(i, 8n, e))
    case False{}:
      sides.lane(Nat.is_le(12n, i) && Nat.is_lt(i, 15n), A, i, high, {==}, K.and.l(Reg.is_near(i), Bool.not(Nat.is_eq(18n, i)), h))

# below the gap, or behind it
def sides(-A: Type, +i: Nat, h: {Reg.is_valid(i) == True{} : Bool}, low: Li.Le(1n+i, 8n) -> A, high: Li.Le(12n, i) -> Li.Le(1n+i, 24n) -> A) -> A:
  sides.if(Nat.is_lt(i, 8n), A, i, low, high, {==}, h)

def no.wide(q: Bool, h: {Bool.not(q) == True{} : Bool}) -> {q == False{} : Bool}:
  match q:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def under.wide(i: Nat, h: {Nat.is_lt(i, 8n) == True{} : Bool}) -> {Nat.is_eq(18n, i) == False{} : Bool}:
  match i:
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
    case 8n+p:
      K.lt.zero({Nat.is_eq(10n, p) == False{} : Bool}, p, h)

def not.wide.if(q: Bool, +i: Nat, +e: {Nat.is_lt(i, 8n) == q : Bool}, h: {Bool.or(q, Reg.is_lane(i)) == True{} : Bool}) -> {Nat.is_eq(18n, i) == False{} : Bool}:
  match q:
    case True{}:
      under.wide(i, e)
    case False{}:
      no.wide(Nat.is_eq(18n, i), K.and.r(Reg.is_near(i), Bool.not(Nat.is_eq(18n, i)), h))

# the register 18 holds the word Wait.wide of ../../Machine/group.bend: no code of a function touches it
def not.wide(+i: Nat, h: {Reg.is_valid(i) == True{} : Bool}) -> {Nat.is_eq(18n, i) == False{} : Bool}:
  not.wide.if(Nat.is_lt(i, 8n), i, {==}, h)

def small(+i: Nat, h: {Reg.is_valid(i) == True{} : Bool}) -> Li.Le(1n+i, 24n):
  cases(Li.Le(1n+i, 24n), i, h, l => K.le.trans(1n+i, 15n, 24n, l, {==}), _ => l => l)

# Each program that is valid in Native is valid here
# --------------------------------------------------

def reg.set(i: Nat, h: {Nat.is_lt(i, 8n) == True{} : Bool}) -> {Reg.is_set(i) == True{} : Bool}:
  match i:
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
    case 8n+p:
      K.lt.zero({Reg.is_set(8n+p) == True{} : Bool}, p, h)

def reg.of(q: Bool, +i: Nat, h: {q == True{} : Bool}) -> {Bool.or(q, Reg.is_lane(i)) == True{} : Bool}:
  match q:
    case True{}:
      {==}
    case False{}:
      K.ff({Bool.or(False{}, Reg.is_lane(i)) == True{} : Bool}, h)

def exp(e: Nt.Exp, +n: Nat, h: {Nt.Exp.is_valid(e, n) == True{} : Bool}) -> {Exp.is_valid(e, n) == True{} : Bool}:
  match e h:
    case Nt.Exp.loc{_} h0:
      h0
    case Nt.Exp.imm{_} h0:
      h0
    case Nt.Exp.reg{+i} h0:
      reg.of(Nat.is_lt(i, 8n), i, h0)
    case Nt.Exp.load{+x, _} +h0:
      exp(x, n, h0)
    case Nt.Exp.field{_, +x, _} +h0:
      exp(x, n, h0)
    case Nt.Exp.byte{+x, +y} +h0:
      K.and.i(Exp.is_valid(x, n), Exp.is_valid(y, n), exp(x, n, K.and.l(Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(y, n), h0)), exp(y, n, K.and.r(Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(y, n), h0)))
    case Nt.Exp.op{+o, +x, +y} +h0:
      K.and.i(Nt.Op.is_valid(o) && Exp.is_valid(x, n), Exp.is_valid(y, n), K.and.i(Nt.Op.is_valid(o), Exp.is_valid(x, n), K.and.l(Nt.Op.is_valid(o), Nt.Exp.is_valid(x, n), K.and.l(Nt.Op.is_valid(o) && Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(y, n), h0)), exp(x, n, K.and.r(Nt.Op.is_valid(o), Nt.Exp.is_valid(x, n), K.and.l(Nt.Op.is_valid(o) && Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(y, n), h0)))), exp(y, n, K.and.r(Nt.Op.is_valid(o) && Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(y, n), h0)))
    case Nt.Exp.if{+o, +x, +y, +a, +b} +h0:
      K.and.i(Nt.Test.is_valid(o) && Exp.is_valid(x, n) && Exp.is_valid(y, n) && Exp.is_valid(a, n), Exp.is_valid(b, n), K.and.i(Nt.Test.is_valid(o) && Exp.is_valid(x, n) && Exp.is_valid(y, n), Exp.is_valid(a, n), K.and.i(Nt.Test.is_valid(o) && Exp.is_valid(x, n), Exp.is_valid(y, n), K.and.i(Nt.Test.is_valid(o), Exp.is_valid(x, n), K.and.l(Nt.Test.is_valid(o), Nt.Exp.is_valid(x, n), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(y, n), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n), Nt.Exp.is_valid(a, n), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n), Nt.Exp.is_valid(b, n), h0)))), exp(x, n, K.and.r(Nt.Test.is_valid(o), Nt.Exp.is_valid(x, n), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(y, n), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n), Nt.Exp.is_valid(a, n), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n), Nt.Exp.is_valid(b, n), h0)))))), exp(y, n, K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(y, n), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n), Nt.Exp.is_valid(a, n), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n), Nt.Exp.is_valid(b, n), h0))))), exp(a, n, K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n), Nt.Exp.is_valid(a, n), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n), Nt.Exp.is_valid(b, n), h0)))), exp(b, n, K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n), Nt.Exp.is_valid(b, n), h0)))

def exps(es: List<&2, Nt.Exp>, +n: Nat, h: {Nt.Exp.all_valid(es, n) == True{} : Bool}) -> {Exp.all_valid(es, n) == True{} : Bool}:
  match es h:
    case Nil{} _:
      {==}
    case Con{+e, +rest} +h0:
      K.and.i(Exp.is_valid(e, n), Exp.all_valid(rest, n), exp(e, n, K.and.l(Nt.Exp.is_valid(e, n), Nt.Exp.all_valid(rest, n), h0)), exps(rest, n, K.and.r(Nt.Exp.is_valid(e, n), Nt.Exp.all_valid(rest, n), h0)))

def ins(c: Nt.Ins, +n: Nat, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +d: Nat, h: {Nt.Ins.is_valid(c, n, fs, ds, d) == True{} : Bool}) -> {Ins.is_valid(True{}, c, n, fs, ds, d) == True{} : Bool}:
  match c h:
    case Nt.Ins.let{+e, +c2} +h0:
      K.and.i(Exp.is_valid(e, n), Ins.is_valid(True{}, c2, 1n+n, fs, ds, d), exp(e, n, K.and.l(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), h0)), ins(c2, 1n+n, fs, ds, d, K.and.r(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), h0)))
    case Nt.Ins.if{+o, +x, +y, +h1, +m} +h0:
      K.and.i(Nt.Test.is_valid(o) && Exp.is_valid(x, n) && Exp.is_valid(y, n) && Ins.is_valid(True{}, h1, n, fs, ds, d), Ins.is_valid(True{}, m, n, fs, ds, d), K.and.i(Nt.Test.is_valid(o) && Exp.is_valid(x, n) && Exp.is_valid(y, n), Ins.is_valid(True{}, h1, n, fs, ds, d), K.and.i(Nt.Test.is_valid(o) && Exp.is_valid(x, n), Exp.is_valid(y, n), K.and.i(Nt.Test.is_valid(o), Exp.is_valid(x, n), K.and.l(Nt.Test.is_valid(o), Nt.Exp.is_valid(x, n), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(y, n), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n), Nt.Ins.is_valid(h1, n, fs, ds, d), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Ins.is_valid(h1, n, fs, ds, d), Nt.Ins.is_valid(m, n, fs, ds, d), h0)))), exp(x, n, K.and.r(Nt.Test.is_valid(o), Nt.Exp.is_valid(x, n), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(y, n), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n), Nt.Ins.is_valid(h1, n, fs, ds, d), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Ins.is_valid(h1, n, fs, ds, d), Nt.Ins.is_valid(m, n, fs, ds, d), h0)))))), exp(y, n, K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(y, n), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n), Nt.Ins.is_valid(h1, n, fs, ds, d), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Ins.is_valid(h1, n, fs, ds, d), Nt.Ins.is_valid(m, n, fs, ds, d), h0))))), ins(h1, n, fs, ds, d, K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n), Nt.Ins.is_valid(h1, n, fs, ds, d), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Ins.is_valid(h1, n, fs, ds, d), Nt.Ins.is_valid(m, n, fs, ds, d), h0)))), ins(m, n, fs, ds, d, K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Ins.is_valid(h1, n, fs, ds, d), Nt.Ins.is_valid(m, n, fs, ds, d), h0)))
    case Nt.Ins.cell{_, +es, +c2} +h0:
      K.and.i(Exp.all_valid(es, n), Ins.is_valid(True{}, c2, 1n+n, fs, ds, d), exps(es, n, K.and.l(Nt.Exp.all_valid(es, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), h0)), ins(c2, 1n+n, fs, ds, d, K.and.r(Nt.Exp.all_valid(es, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), h0)))
    case Nt.Ins.call{+u, +es, +c2} +h0:
      K.and.i(Exp.all_valid(es, n) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), Ins.is_valid(True{}, c2, 1n+n, fs, ds, d), K.and.i(Exp.all_valid(es, n), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), exps(es, n, K.and.l(Nt.Exp.all_valid(es, n), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), K.and.l(Nt.Exp.all_valid(es, n) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), h0))), K.and.r(Nt.Exp.all_valid(es, n), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), K.and.l(Nt.Exp.all_valid(es, n) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), h0))), ins(c2, 1n+n, fs, ds, d, K.and.r(Nt.Exp.all_valid(es, n) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), h0)))
    case Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +c2} +h0:
      K.and.i(Nt.Test.is_valid(o) && Exp.is_valid(x, n) && Exp.is_valid(y, n) && Exp.is_valid(a, n) && Exp.all_valid(es, n) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), Ins.is_valid(True{}, c2, 1n+n, fs, ds, d), K.and.i(Nt.Test.is_valid(o) && Exp.is_valid(x, n) && Exp.is_valid(y, n) && Exp.is_valid(a, n) && Exp.all_valid(es, n), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), K.and.i(Nt.Test.is_valid(o) && Exp.is_valid(x, n) && Exp.is_valid(y, n) && Exp.is_valid(a, n), Exp.all_valid(es, n), K.and.i(Nt.Test.is_valid(o) && Exp.is_valid(x, n) && Exp.is_valid(y, n), Exp.is_valid(a, n), K.and.i(Nt.Test.is_valid(o) && Exp.is_valid(x, n), Exp.is_valid(y, n), K.and.i(Nt.Test.is_valid(o), Exp.is_valid(x, n), K.and.l(Nt.Test.is_valid(o), Nt.Exp.is_valid(x, n), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(y, n), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n), Nt.Exp.is_valid(a, n), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n), Nt.Exp.all_valid(es, n), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n) && Nt.Exp.all_valid(es, n), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n) && Nt.Exp.all_valid(es, n) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), h0)))))), exp(x, n, K.and.r(Nt.Test.is_valid(o), Nt.Exp.is_valid(x, n), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(y, n), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n), Nt.Exp.is_valid(a, n), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n), Nt.Exp.all_valid(es, n), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n) && Nt.Exp.all_valid(es, n), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n) && Nt.Exp.all_valid(es, n) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), h0)))))))), exp(y, n, K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(y, n), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n), Nt.Exp.is_valid(a, n), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n), Nt.Exp.all_valid(es, n), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n) && Nt.Exp.all_valid(es, n), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n) && Nt.Exp.all_valid(es, n) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), h0))))))), exp(a, n, K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n), Nt.Exp.is_valid(a, n), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n), Nt.Exp.all_valid(es, n), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n) && Nt.Exp.all_valid(es, n), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n) && Nt.Exp.all_valid(es, n) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), h0)))))), exps(es, n, K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n), Nt.Exp.all_valid(es, n), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n) && Nt.Exp.all_valid(es, n), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n) && Nt.Exp.all_valid(es, n) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), h0))))), K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n) && Nt.Exp.all_valid(es, n), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), K.and.l(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n) && Nt.Exp.all_valid(es, n) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), h0))), ins(c2, 1n+n, fs, ds, d, K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n) && Nt.Exp.all_valid(es, n) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), h0)))
    case Nt.Ins.store{+a, _, +e, +c2} +h0:
      K.and.i(Exp.is_valid(a, n) && Exp.is_valid(e, n), Ins.is_valid(True{}, c2, n, fs, ds, d), K.and.i(Exp.is_valid(a, n), Exp.is_valid(e, n), exp(a, n, K.and.l(Nt.Exp.is_valid(a, n), Nt.Exp.is_valid(e, n), K.and.l(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), h0))), exp(e, n, K.and.r(Nt.Exp.is_valid(a, n), Nt.Exp.is_valid(e, n), K.and.l(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), h0)))), ins(c2, n, fs, ds, d, K.and.r(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), h0)))
    case Nt.Ins.set{+i, +e, +c2} +h0:
      K.and.i(Reg.is_set(i) && Exp.is_valid(e, n), Ins.is_valid(True{}, c2, n, fs, ds, d), K.and.i(Reg.is_set(i), Exp.is_valid(e, n), reg.set(i, K.and.l(Nat.is_lt(i, 8n), Nt.Exp.is_valid(e, n), K.and.l(Nat.is_lt(i, 8n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), h0))), exp(e, n, K.and.r(Nat.is_lt(i, 8n), Nt.Exp.is_valid(e, n), K.and.l(Nat.is_lt(i, 8n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), h0)))), ins(c2, n, fs, ds, d, K.and.r(Nat.is_lt(i, 8n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), h0)))
    case Nt.Ins.put{+a, +x, +e, +c2} +h0:
      K.and.i(Exp.is_valid(a, n) && Exp.is_valid(x, n) && Exp.is_valid(e, n), Ins.is_valid(True{}, c2, n, fs, ds, d), K.and.i(Exp.is_valid(a, n) && Exp.is_valid(x, n), Exp.is_valid(e, n), K.and.i(Exp.is_valid(a, n), Exp.is_valid(x, n), exp(a, n, K.and.l(Nt.Exp.is_valid(a, n), Nt.Exp.is_valid(x, n), K.and.l(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(e, n), K.and.l(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), h0)))), exp(x, n, K.and.r(Nt.Exp.is_valid(a, n), Nt.Exp.is_valid(x, n), K.and.l(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(e, n), K.and.l(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), h0))))), exp(e, n, K.and.r(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(e, n), K.and.l(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), h0)))), ins(c2, n, fs, ds, d, K.and.r(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), h0)))
    case Nt.Ins.grow{+e, +c2} +h0:
      K.and.i(Exp.is_valid(e, n) && Exp.is_asked(True{}, e), Ins.is_valid(True{}, c2, 1n+n, fs, ds, d), K.and.i(Exp.is_valid(e, n), Exp.is_asked(True{}, e), exp(e, n, K.and.l(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), h0)), {==}), ins(c2, 1n+n, fs, ds, d, K.and.r(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), h0)))
    case Nt.Ins.flat_get{+e, +c2} +h0:
      K.and.i(Exp.is_valid(e, n), Ins.is_valid(True{}, c2, 1n+n, fs, ds, d), exp(e, n, K.and.l(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), h0)), ins(c2, 1n+n, fs, ds, d, K.and.r(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), h0)))
    case Nt.Ins.flat_set{+a, +e, +c2} +h0:
      K.and.i(Exp.is_valid(a, n) && Exp.is_valid(e, n), Ins.is_valid(True{}, c2, n, fs, ds, d), K.and.i(Exp.is_valid(a, n), Exp.is_valid(e, n), exp(a, n, K.and.l(Nt.Exp.is_valid(a, n), Nt.Exp.is_valid(e, n), K.and.l(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), h0))), exp(e, n, K.and.r(Nt.Exp.is_valid(a, n), Nt.Exp.is_valid(e, n), K.and.l(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), h0)))), ins(c2, n, fs, ds, d, K.and.r(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), h0)))
    case Nt.Ins.flat_grow{+e, +c2} +h0:
      K.and.i(Exp.is_valid(e, n) && Exp.is_asked(True{}, e), Ins.is_valid(True{}, c2, 1n+n, fs, ds, d), K.and.i(Exp.is_valid(e, n), Exp.is_asked(True{}, e), exp(e, n, K.and.l(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), h0)), {==}), ins(c2, 1n+n, fs, ds, d, K.and.r(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), h0)))
    case Nt.Ins.jump{+f, +es} +h0:
      K.and.i(Exp.all_valid(es, n) && Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Fn.depth(f, ds), d), K.and.i(Exp.all_valid(es, n), Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es)), exps(es, n, K.and.l(Nt.Exp.all_valid(es, n), Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es)), K.and.l(Nt.Exp.all_valid(es, n) && Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Fn.depth(f, ds), d), h0))), K.and.r(Nt.Exp.all_valid(es, n), Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es)), K.and.l(Nt.Exp.all_valid(es, n) && Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Fn.depth(f, ds), d), h0))), K.and.r(Nt.Exp.all_valid(es, n) && Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Fn.depth(f, ds), d), h0))
    case Nt.Ins.goto{+e, +es} +h0:
      K.and.i(Exp.is_valid(e, n) && Exp.all_valid(es, n) && Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Call.limit(), d), K.and.i(Exp.is_valid(e, n) && Exp.all_valid(es, n), Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), K.and.i(Exp.is_valid(e, n), Exp.all_valid(es, n), exp(e, n, K.and.l(Nt.Exp.is_valid(e, n), Nt.Exp.all_valid(es, n), K.and.l(Nt.Exp.is_valid(e, n) && Nt.Exp.all_valid(es, n), Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), K.and.l(Nt.Exp.is_valid(e, n) && Nt.Exp.all_valid(es, n) && Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Call.limit(), d), h0)))), exps(es, n, K.and.r(Nt.Exp.is_valid(e, n), Nt.Exp.all_valid(es, n), K.and.l(Nt.Exp.is_valid(e, n) && Nt.Exp.all_valid(es, n), Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), K.and.l(Nt.Exp.is_valid(e, n) && Nt.Exp.all_valid(es, n) && Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Call.limit(), d), h0))))), K.and.r(Nt.Exp.is_valid(e, n) && Nt.Exp.all_valid(es, n), Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), K.and.l(Nt.Exp.is_valid(e, n) && Nt.Exp.all_valid(es, n) && Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Call.limit(), d), h0))), K.and.r(Nt.Exp.is_valid(e, n) && Nt.Exp.all_valid(es, n) && Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Call.limit(), d), h0))
    case Nt.Ins.ret{+e} +h0:
      exp(e, n, h0)
    case Nt.Ins.trap{} _:
      {==}

def funs(gs: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, h: {Nt.Fun.all_valid(gs, fs, ds) == True{} : Bool}) -> {Fun.all_valid(True{}, gs, fs, ds) == True{} : Bool}:
  match gs h:
    case Nil{} _:
      {==}
    case Con{Nt.Fun{+f, +n, +c}, +rest} +h0:
      K.and.i(Nat.is_lt(n, Nt.Fun.limit()) && Ins.is_valid(True{}, c, n, fs, ds, Nt.Fn.depth(f, ds)), Fun.all_valid(True{}, rest, fs, ds), K.and.i(Nat.is_lt(n, Nt.Fun.limit()), Ins.is_valid(True{}, c, n, fs, ds, Nt.Fn.depth(f, ds)), K.and.l(Nat.is_lt(n, Nt.Fun.limit()), Nt.Ins.is_valid(c, n, fs, ds, Nt.Fn.depth(f, ds)), K.and.l(Nat.is_lt(n, Nt.Fun.limit()) && Nt.Ins.is_valid(c, n, fs, ds, Nt.Fn.depth(f, ds)), Nt.Fun.all_valid(rest, fs, ds), h0)), ins(c, n, fs, ds, Nt.Fn.depth(f, ds), K.and.r(Nat.is_lt(n, Nt.Fun.limit()), Nt.Ins.is_valid(c, n, fs, ds, Nt.Fn.depth(f, ds)), K.and.l(Nat.is_lt(n, Nt.Fun.limit()) && Nt.Ins.is_valid(c, n, fs, ds, Nt.Fn.depth(f, ds)), Nt.Fun.all_valid(rest, fs, ds), h0)))), funs(rest, fs, ds, K.and.r(Nat.is_lt(n, Nt.Fun.limit()) && Nt.Ins.is_valid(c, n, fs, ds, Nt.Fn.depth(f, ds)), Nt.Fun.all_valid(rest, fs, ds), h0)))

# LEMMA
def of_native(p: Nt.Program, +ds: List<&2, Nat>, h: {Nt.Program.is_valid(p, ds) == True{} : Bool}) -> {Program.is_valid(True{}, p, ds) == True{} : Bool}:
  match p h:
    case Nt.Program{+ps, +alloc, +run, _, _} +h0:
      +fs = Nt.Parts.funs(ps)
      +a = Nt.Parts.are_named(ps)
      +b = Nt.Fun.is_in(fs, Nt.Fn.rt{alloc}, 1n)
      +c = Nt.Fun.is_in(fs, Nt.Fn.rt{run}, 2n)
      +d = Nt.Fun.all_valid(fs, fs, ds)
      +h3 = K.and.l(a && b && c, d, h0)
      K.and.i(b && c, Fun.all_valid(True{}, fs, fs, ds), K.and.i(b, c, K.and.r(a, b, K.and.l(a && b, c, h3)), K.and.r(a && b, c, h3)), funs(fs, fs, ds, K.and.r(a && b && c, d, h0)))
