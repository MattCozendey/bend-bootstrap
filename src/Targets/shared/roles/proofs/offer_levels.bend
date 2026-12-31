# roles: the entries of an offer
# ==============================
#
# The run of Fun.levels: the values of a frame go to the stack of the writer, the last one first, and a value whose level has no bit
# in the mask as a hole. So the first value is on top, and the stack is the one of block_spec.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../codec.bend as Cd
import ../main.bend as Ma
import ./field_spec.bend as Fs
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./commands_evict.bend as Ev
import ./block_spec.bend as S
import ./block_items.bend as I
import ./said_put.bend as Sp

def Vals() -> Data:
  List<&2, Fl.Val>

def Spots() -> Data:
  List<&2, Gc.Spot>

def len(rs: Vals()) -> Nat:
  List.length(&2, Fl.Val, rs)

# whether the level i stays, and the entry of its value x
def Stays(+mask: U32, +i: Nat) -> Bool:
  U32.is_eq(U32.and(U32.shrn(mask, i), 1), 0)

def Level(stays: Bool, x: Fl.Val) -> S.Entry:
  match stays:
    case True{}:
      S.Entry.hole{}
    case False{}:
      S.Entry.val{x}

# rs: the values of the levels, the last one first. The entries of all of them, before those of es
def Entries(rs: Vals(), +mask: U32, es: List<&2, S.Entry>) -> List<&2, S.Entry>:
  match rs:
    case Nil{}:
      es
    case Con{x, +rest}:
      Entries(rest, mask, Con{Level(Stays(mask, 1n+len(rest)), x), es})

# the words of the frame at the address a hold these values
def Held(rs: Vals(), +m: T.Mem(), +new: Spots(), +old: Spots(), +a: Nat) -> Data:
  match rs:
    case Nil{}:
      Unit
    case Con{+x, +rest}:
      Gc.And(Gc.And({Re.Val.is_good(x, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(x), m, new, old, Nt.Mem.get(m, 2n+Nat.add(len(rest), a)))), Held(rest, m, new, old, a))

# The memory
# ----------

def Put(stays: Bool, w: Nt.Wd) -> Nt.Wd:
  match stays:
    case True{}:
      Nt.Wd.none{}
    case False{}:
      w

def Two(+m: T.Mem(), +s: Nat, +w: Nt.Wd, +f: Nt.Wd) -> T.Mem():
  Nt.Wds.set(Nt.Wds.set(m, s, w), 1n+s, f)

def Mem(rs: Vals(), +mask: U32, +m: T.Mem(), +a: Nat, +s: Nat) -> T.Mem():
  match rs:
    case Nil{}:
      m
    case Con{_, +rest}:
      Mem(rest, mask, Two(m, s, Put(Stays(mask, 1n+len(rest)), Nt.Mem.get(m, 2n+Nat.add(len(rest), a))), Nt.Wd.num{0n}), a, 2n+s)

def Next(rs: Vals(), +s: Nat) -> Nat:
  match rs:
    case Nil{}:
      s
    case Con{_, rest}:
      Next(rest, 2n+s)

# The words of the code
# ---------------------

def nat.back(+n: Nat, h: {Nt.Nat.fits(n) == True{} : Bool}) -> {U32.to_nat(U32.from_nat(n)) == n : Nat}:
  K.eq.nat(U32.to_nat(U32.from_nat(n)), n, h)

def nat.run(+n: Nat, -ok: Bool, h: {ok == True{} : Bool}, +g: {Nt.Nat.fits(n) == True{} : Bool}) -> {Nt.Wd.fit(Nt.Wd.nat.if(ok, n)) == Some{Nt.Wd.nat{n}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Bool, ok, True{}, h) : {Nt.Wd.fit(Nt.Wd.nat.if(_, n)) == Some{Nt.Wd.nat{n}} : Maybe<&2, Nt.Wd>}
  O.fit.yes(Nt.Wd.nat{n}, Nt.Nat.fits(n), g)

# a U32 as a Nat
def to.nat(u: U32, +n: Nat, +e: {U32.to_nat(u) == n : Nat}, +h: {Nt.Nat.fits(n) == True{} : Bool}) -> {Nt.Op.run(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Fs.Wd.u32(u), Nt.Wd.none{}) == Some{Nt.Wd.nat{n}} : Maybe<&2, Nt.Wd>}:
  match u e:
    case U32{+w} +e:
      %Equal.sym(Nat, U32.to_nat(U32{w}), n, e) : {Nt.Wd.fit(Nt.Wd.nat.if(Nt.Nat.fits(_), _)) == Some{Nt.Wd.nat{n}} : Maybe<&2, Nt.Wd>}
      nat.run(n, Nt.Nat.fits(n), h, h)

# the bit of the level i: the local 3 has i, and 4 the mask
def Bit() -> Nt.Exp:
  Cd.Exp.and(Rt.Op.u32(Nt.Prim.u32_shrn{}, Rt.L(4n), Rt.Op.u32(Nt.Prim.u32_to_nat{}, Rt.Op1(Nt.Op.u32_of_num{}, Rt.L(3n)), Rt.W(Nt.Wd.none{}))), Cd.Exp.u32(1))

# the word of a U32 that is known
def num.wd(-u: U32, +b: Word(32n), e: {u == U32{b} : U32}) -> {Nt.Wd.fit(Nt.Number.wd(Nt.Number.u32{u})) == Some{Nt.Wd.u32{b}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(U32, u, U32{b}, e) : {Nt.Wd.fit(Nt.Number.wd(Nt.Number.u32{_})) == Some{Nt.Wd.u32{b}} : Maybe<&2, Nt.Wd>}
  {==}

def and.of(a: U32, r: U32, e: {U32.and(a, 1) == r : U32}) -> {Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_and{}}, Some{Fs.Wd.u32(a)}, Some{Fs.Wd.u32(1)}) == Some{Fs.Wd.u32(r)} : Maybe<&2, Nt.Wd>}:
  match a r e:
    case U32{+a1} U32{+b} +e:
      num.wd(U32.and(U32{a1}, 1), b, e)

def shift.to(mask: U32, r: U32, +k: Nat, e: {U32.shrn(mask, k) == r : U32}, +y: Maybe<&2, Nt.Wd>, h: {y == Some{Nt.Wd.nat{k}} : Maybe<&2, Nt.Wd>}) -> {Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Some{Fs.Wd.u32(mask)}, y) == Some{Fs.Wd.u32(r)} : Maybe<&2, Nt.Wd>}:
  match mask r e:
    case U32{+a} U32{+b} +e:
      %Equal.sym(Maybe<&2, Nt.Wd>, y, Some{Nt.Wd.nat{k}}, h) : {Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Some{Nt.Wd.u32{a}}, _) == Some{Nt.Wd.u32{b}} : Maybe<&2, Nt.Wd>}
      num.wd(U32.shrn(U32{a}, k), b, e)

def bit.exp(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +mask: U32, +i: Nat, +hi: {Nt.Nat.fits(i) == True{} : Bool}, +l3: {Nt.Wds.get(ls, 3n) == Some{Nt.Wd.num{i}} : Maybe<&2, Nt.Wd>}, +l4: {Nt.Wds.get(ls, 4n) == Some{Fs.Wd.u32(mask)} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exp(R.St(m, r, g), Bit(), ls) == Some{Fs.Wd.u32(U32.and(U32.shrn(mask, i), 1))} : Maybe<&2, Nt.Wd>}:
  +o = {Nt.Op.prim{Nt.Prim.u32_and{}} : Nt.Op}
  +z = {Some{Fs.Wd.u32(U32.and(U32.shrn(mask, i), 1))} : Maybe<&2, Nt.Wd>}
  +one = {Some{Fs.Wd.u32(1)} : Maybe<&2, Nt.Wd>}
  +l = Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Nt.State.exp(R.St(m, r, g), Rt.Op1(Nt.Op.u32_of_num{}, Rt.L(3n)), ls), Some{Nt.Wd.none{}})
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(ls, 4n), Some{Fs.Wd.u32(mask)}, l4) : {Nt.Exp.op.run(o, Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_shrn{}}, _, l), one) == z : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Some{Fs.Wd.u32(mask)}, l), Some{Fs.Wd.u32(U32.shrn(mask, i))}, shift.to(mask, U32.shrn(mask, i), i, {==}, l,
    (%Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), Rt.Op1(Nt.Op.u32_of_num{}, Rt.L(3n)), ls), Some{Fs.Wd.u32(U32.from_nat(i))}, Sp.u32.exp(m, r, g, ls, Rt.L(3n), i, l3, hi)) : {Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, _, Some{Nt.Wd.none{}}) == Some{Nt.Wd.nat{i}} : Maybe<&2, Nt.Wd>};
      to.nat(U32.from_nat(i), i, nat.back(i, hi), hi)))) : {Nt.Exp.op.run(o, _, one) == z : Maybe<&2, Nt.Wd>}
  and.of(U32.shrn(mask, i), U32.and(U32.shrn(mask, i), 1), {==})

# The run
# -------

def put.pick(b: Bool, +w: Nt.Wd) -> {Nt.Exp.if.run(Some{b}, Some{Nt.Wd.none{}}, Some{w}) == Some{Put(b, w)} : Maybe<&2, Nt.Wd>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def Args(+p: Nt.Wd, +s: Nat, +d: Bool, +a: Nat, +u: Bool, +i: Nat, +mask: U32) -> T.Mem():
  [p, Nt.Wd.adr{s}, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, u}, Nt.Wd.num{i}, Fs.Wd.u32(mask)]

def Value() -> Nt.Exp:
  Nt.Exp.if{Nt.Test.rel{Nt.Rel.eq{}}, Bit(), Cd.Exp.u32(0), Rt.W(Nt.Wd.none{}), Nt.Exp.load{Rt.Plus(Rt.Op1(Nt.Op.adr{}, Rt.L(2n)), Rt.L(3n)), 1n}}

def test.zero(v: U32) -> {Nt.Test.run(Nt.Test.rel{Nt.Rel.eq{}}, Fs.Wd.u32(v), Fs.Wd.u32(0)) == Some{U32.is_eq(v, 0)} : Maybe<&2, Bool>}:
  match v:
    case U32{_}:
      {==}

def load.exp(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +p: Nt.Wd, +s: Nat, +d: Bool, +a: Nat, +u: Bool, +k: Nat, +mask: U32, +fa: {Nt.Nat.fits(a) == True{} : Bool}, +fk: {Nt.Nat.fits(1n+Nat.add(k, a)) == True{} : Bool}, +le: Gc.Le(3n+Nat.add(k, a), end)) ->
  {Nt.State.exp(R.St(m, r, g), Nt.Exp.load{Rt.Plus(Rt.Op1(Nt.Op.adr{}, Rt.L(2n)), Rt.L(3n)), 1n}, Args(p, s, d, a, u, 1n+k, mask)) == Some{Nt.Mem.get(m, 2n+Nat.add(k, a))} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.adr{}, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, u}, Nt.Wd.none{}), Some{Nt.Wd.adr{a}}, O.adr.ptr(Nt.Cell.frame{}, d, a, u, Nt.Wd.none{}, fa)) :
    {Nt.Exp.load.run(m, Hp.Eng.pages(g), Nt.Exp.op.run(Nt.Op.plus{}, _, Some{Nt.Wd.num{1n+k}}), 1n) == Some{Nt.Mem.get(m, 2n+Nat.add(k, a))} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{1n+k}), Some{Nt.Wd.adr{1n+Nat.add(k, a)}}, O.plus(a, 1n+k, fk)) : {Nt.Exp.load.run(m, Hp.Eng.pages(g), _, 1n) == Some{Nt.Mem.get(m, 2n+Nat.add(k, a))} : Maybe<&2, Nt.Wd>}
  O.load(m, Hp.Eng.pages(g), end, 1n+Nat.add(k, a), 1n, e, le)

def value.exp(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +p: Nt.Wd, +s: Nat, +d: Bool, +a: Nat, +u: Bool, +k: Nat, +mask: U32, +le: Gc.Le(3n+Nat.add(k, a), end)) ->
  {Nt.State.exp(R.St(m, r, g), Value(), Args(p, s, d, a, u, 1n+k, mask)) == Some{Put(Stays(mask, 1n+k), Nt.Mem.get(m, 2n+Nat.add(k, a)))} : Maybe<&2, Nt.Wd>}:
  +ls = Args(p, s, d, a, u, 1n+k, mask)
  +st = {R.St(m, r, g) : Nt.State}
  +i = {1n+k : Nat}
  +ae = {K.le.trans(a, 3n+Nat.add(k, a), end, L.le.up(3n+k, a), le) : Gc.Le(a, end)}
  +ie = {K.le.trans(i, 3n+Nat.add(k, a), end, L.lin([k, a], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{3n}, L.P{L.V{0n}, L.V{1n}}}, [], Unit{}, {==}), le) : Gc.Le(i, end)}
  +pe = {K.le.trans(1n+Nat.add(k, a), 3n+Nat.add(k, a), end, L.le.up(2n, 1n+Nat.add(k, a)), le) : Gc.Le(1n+Nat.add(k, a), end)}
  +ld = {Nt.State.exp(st, Nt.Exp.load{Rt.Plus(Rt.Op1(Nt.Op.adr{}, Rt.L(2n)), Rt.L(3n)), 1n}, ls) : Maybe<&2, Nt.Wd>}
  +w = Nt.Mem.get(m, 2n+Nat.add(k, a))
  %Equal.sym(Maybe<&2, Bool>, Nt.State.test(st, Nt.Test.rel{Nt.Rel.eq{}}, Bit(), Cd.Exp.u32(0), ls), Some{Stays(mask, i)},
    Ao.test.at(Nt.Test.rel{Nt.Rel.eq{}}, Nt.State.exp(st, Bit(), ls), Some{Fs.Wd.u32(0)}, Fs.Wd.u32(U32.and(U32.shrn(mask, i), 1)), Fs.Wd.u32(0), Some{Stays(mask, i)}, bit.exp(m, r, g, ls, mask, i, Ft.below(i, end, cap, ie), {==}, {==}), {==}, test.zero(U32.and(U32.shrn(mask, i), 1)))) :
    {Nt.Exp.if.run(_, Some{Nt.Wd.none{}}, ld) == Some{Put(Stays(mask, i), w)} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, ld, Some{w}, load.exp(m, r, g, end, e, p, s, d, a, u, k, mask, Ft.below(a, end, cap, ae), Ft.below(1n+Nat.add(k, a), end, cap, pe), le)) : {Nt.Exp.if.run(Some{Stays(mask, i)}, Some{Nt.Wd.none{}}, _) == Some{Put(Stays(mask, i), w)} : Maybe<&2, Nt.Wd>}
  put.pick(Stays(mask, i), w)

def step.args(+p: Nt.Wd, +s: Nat, +w: Nt.Wd, +n: Nat, +v: Nt.Wd, +fs: {Nt.Nat.fits(2n+s) == True{} : Bool}, +fn: {Nt.Nat.fits(n) == True{} : Bool}) ->
  {Nt.Wds.cons(Some{p}, Nt.Wds.cons(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{s}, Nt.Wd.num{2n}), Nt.Wds.cons(Some{w}, Nt.Wds.cons(Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{1n+n}, Nt.Wd.num{1n}), Nt.Wds.cons(Some{v}, Some{Nil{}}))))) == Some{[p, Nt.Wd.adr{2n+s}, w, Nt.Wd.num{n}, v]} : Maybe<&2, T.Mem()>}:
  +z = {Some{[p, Nt.Wd.adr{2n+s}, w, Nt.Wd.num{n}, v]} : Maybe<&2, T.Mem()>}
  +dn = {Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{1n+n}, Nt.Wd.num{1n}) : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{s}, Nt.Wd.num{2n}), Some{Nt.Wd.adr{2n+s}}, O.plus(s, 2n, fs)) : {Nt.Wds.cons(Some{p}, Nt.Wds.cons(_, Nt.Wds.cons(Some{w}, Nt.Wds.cons(dn, Nt.Wds.cons(Some{v}, Some{Nil{}}))))) == z : Maybe<&2, T.Mem()>}
  %Equal.sym(Maybe<&2, Nt.Wd>, dn, Some{Nt.Wd.num{n}}, Ev.less.one(n, fn)) : {Nt.Wds.cons(Some{p}, Nt.Wds.cons(Some{Nt.Wd.adr{2n+s}}, Nt.Wds.cons(Some{w}, Nt.Wds.cons(_, Nt.Wds.cons(Some{v}, Some{Nil{}}))))) == z : Maybe<&2, T.Mem()>}
  {==}

def next.le(rs: Vals(), +s: Nat) -> Gc.Le(s, Next(rs, s)):
  match rs:
    case Nil{}:
      K.le.refl(s)
    case Con{_, +rest}:
      K.le.trans(s, 2n+s, Next(rest, 2n+s), L.le.up(2n, s), next.le(rest, 2n+s))

# FACT: the run of Fun.levels
def levels.run(rs: Vals(), q: Nat, +b: Nat, +p: Nt.Wd, +s: Nat, +d: Bool, +a: Nat, +u: Bool, +mask: U32, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +fs: R.Funs(),
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Ma.Code.levels(b)}) == Some{Ma.Fun.levels(b)} : Maybe<&2, Nt.Fun>}, +two: Gc.Le(2n, s), +top: Gc.Le(Next(rs, s), end), +le: Gc.Le(2n+Nat.add(len(rs), a), end), +steps: Gc.Le(1n+len(rs), q)) ->
  {Gc.Fn.run(q, Nt.Fn.rt{Ma.Code.levels(b)}, Args(p, s, d, a, u, len(rs), mask), R.St(m, r, g), fs) == Nt.Res.ret{Nt.Wd.adr{Next(rs, s)}, R.St(Mem(rs, mask, m, a, s), r, g)} : Nt.Res}:
  match rs q top le:
    case rs 0n _ _:
      K.ff({Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.levels(b)}, Args(p, s, d, a, u, len(rs), mask), R.St(m, r, g), fs) == Nt.Res.ret{Nt.Wd.adr{Next(rs, s)}, R.St(Mem(rs, mask, m, a, s), r, g)} : Nt.Res}, steps)
    case Nil{} 1n+(+k) _ _:
      Do.fun.run(Ma.Fun.levels(b), k, Args(p, s, d, a, u, 0n, mask), R.St(m, r, g), fs, Nt.Res.ret{Nt.Wd.adr{s}, R.St(m, r, g)}, found, {==}, Inl{({==}, (Nt.Wd.adr{s}, ({==}, {==})))})
    case Con{+x, +rest} 1n+(+k) +top +le:
      +n = len(rest)
      +w = Put(Stays(mask, 1n+n), Nt.Mem.get(m, 2n+Nat.add(n, a)))
      +m1 = {Nt.Wds.set(m, s, w) : T.Mem()}
      +m2 = {Two(m, s, w, Nt.Wd.num{0n}) : T.Mem()}
      +se = {K.le.trans(2n+s, Next(rest, 2n+s), end, next.le(rest, 2n+s), top) : Gc.Le(2n+s, end)}
      +ne = {K.le.trans(n, 3n+Nat.add(n, a), end, L.lin([n, a], L.V{0n}, L.P{L.C{3n}, L.P{L.V{0n}, L.V{1n}}}, [], Unit{}, {==}), le) : Gc.Le(n, end)}
      Do.fun.run(Ma.Fun.levels(b), k, Args(p, s, d, a, u, 1n+n, mask), R.St(m, r, g), fs, Nt.Res.ret{Nt.Wd.adr{Next(rest, 2n+s)}, R.St(Mem(rest, mask, m2, a, 2n+s), r, g)}, found, {==},
        Inr{({==}, (s, (w, (R.St(m1, r, g), ({==}, (value.exp(m, r, g, end, e, cap, p, s, d, a, u, n, mask, le), (O.store(m, r, g, end, s, w, e, K.le.trans(1n+s, 2n+s, end, L.le.up(1n, 1n+s), se), two),
          (1n+s, (Nt.Wd.num{0n}, (R.St(m2, r, g), ({==}, ({==}, (O.store(m1, r, g, end, 1n+s, Nt.Wd.num{0n}, e, se, K.le.trans(2n, s, 1n+s, two, L.le.up(1n, s))),
            (Args(p, 2n+s, d, a, u, n, mask), (step.args(p, s, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, u}, n, Fs.Wd.u32(mask), Ft.below(2n+s, end, cap, se), Ft.below(n, end, cap, ne)),
              levels.run(rest, k, b, p, 2n+s, d, a, u, mask, m2, r, g, end, e, cap, fs, found, K.le.trans(2n, s, 2n+s, two, L.le.up(2n, s)), top, K.le.trans(2n+Nat.add(n, a), 3n+Nat.add(n, a), end, L.le.up(1n, 2n+Nat.add(n, a)), le), steps))))))))))))))))})

# The stack
# ---------

def Es() -> Data:
  List<&2, S.Entry>

# a write past the stack changes no entry
def entries.keep(es: Es(), +m: T.Mem(), +p: Nat, +v: Nt.Wd, +new: Spots(), +old: Spots(), +z: Nat, s: Nat, +keeps: Ah.Keeps(m, new, old, Nt.Wds.set(m, p, v), new, old), +le: Gc.Le(s, p), h: S.Entries.at(es, m, new, old, z, s)) -> S.Entries.at(es, Nt.Wds.set(m, p, v), new, old, z, s):
  match es s le h:
    case Nil{} +s0 _ h:
      h
    case Con{+e, +rest} 2n+(+t) +le Tuple{h, g}:
      +n = Nt.Wds.set(m, p, v)
      +w0 = {Equal.sym(Nt.Wd, Nt.Mem.get(n, t), Nt.Mem.get(m, t), Me.get.other(m, p, t, v, Me.ne.gt(p, t, K.le.trans(1n+t, 2n+t, p, L.le.up(1n, 1n+t), le)))) : {Nt.Mem.get(m, t) == Nt.Mem.get(n, t) : Nt.Wd}}
      +w1 = {Equal.sym(Nt.Wd, Nt.Mem.get(n, 1n+t), Nt.Mem.get(m, 1n+t), Me.get.other(m, p, 1n+t, v, Me.ne.gt(p, 1n+t, le))) : {Nt.Mem.get(m, 1n+t) == Nt.Mem.get(n, 1n+t) : Nt.Wd}}
      ((%w0 : S.Entry.at(e, n, new, old, _, Nt.Mem.get(n, 1n+t)); %w1 : S.Entry.at(e, n, new, old, Nt.Mem.get(m, t), _); I.entry.keep(e, m, n, new, old, Nt.Mem.get(m, t), Nt.Mem.get(m, 1n+t), keeps, h)),
        entries.keep(rest, m, p, v, new, old, z, t, keeps, K.le.trans(t, 2n+t, p, L.le.up(2n, t), le), g))
    case Con{+e, +rest} 0n _ h:
      Empty.absurd(S.Entries.at(Con{e, rest}, Nt.Wds.set(m, p, v), new, old, z, 0n), h)
    case Con{+e, +rest} 1n _ h:
      Empty.absurd(S.Entries.at(Con{e, rest}, Nt.Wds.set(m, p, v), new, old, z, 1n), h)

# and none of the values
def held.keep(rs: Vals(), +m: T.Mem(), +p: Nat, +v: Nt.Wd, +new: Spots(), +old: Spots(), +a: Nat, +keeps: Ah.Keeps(m, new, old, Nt.Wds.set(m, p, v), new, old), +le: Gc.Le(2n+Nat.add(len(rs), a), p), h: Held(rs, m, new, old, a)) -> Held(rs, Nt.Wds.set(m, p, v), new, old, a):
  match rs le h:
    case Nil{} _ _:
      Unit{}
    case Con{+x, +rest} +le Tuple{Tuple{good, h}, g}:
      +n = Nt.Wds.set(m, p, v)
      +i = {2n+Nat.add(len(rest), a) : Nat}
      +w = Nt.Mem.get(m, i)
      ((good, (%Equal.sym(Nt.Wd, Nt.Mem.get(n, i), w, Me.get.other(m, p, i, v, Me.ne.gt(p, i, le))) : Ah.Holds(Re.Tree.of(x), n, new, old, _); Ah.keep(Re.Tree.of(x), m, new, old, n, new, old, keeps, w, h))),
        held.keep(rest, m, p, v, new, old, a, keeps, K.le.trans(i, 1n+i, p, L.le.up(1n, i), le), g))

def level.at(b: Bool, +x: Fl.Val, +m: T.Mem(), +n: T.Mem(), +new: Spots(), +old: Spots(), +w: Nt.Wd, +keeps: Ah.Keeps(m, new, old, n, new, old), +good: {Re.Val.is_good(x, Re.Place.value{}) == True{} : Bool}, h: Ah.Holds(Re.Tree.of(x), m, new, old, w)) -> S.Entry.at(Level(b, x), n, new, old, Put(b, w), Nt.Wd.num{0n}):
  match b:
    case True{}:
      ({==}, {==})
    case False{}:
      ((good, Ah.keep(Re.Tree.of(x), m, new, old, n, new, old, keeps, w, h)), {==})

# FACT: then the stack has the entries of the frame before those that it had
def levels.at(rs: Vals(), +mask: U32, +es: Es(), +m: T.Mem(), +new: Spots(), +old: Spots(), +a: Nat, +z: Nat, +s: Nat, +hi: Nat, +end: Nat, +free: I.Free(z, hi, new, old, end), +zs: Gc.Le(z, s), +top: Gc.Le(Next(rs, s), hi), +before: Gc.Le(2n+Nat.add(len(rs), a), z), h: Held(rs, m, new, old, a),
  +at: S.Entries.at(es, m, new, old, z, s)) -> S.Entries.at(Entries(rs, mask, es), Mem(rs, mask, m, a, s), new, old, z, Next(rs, s)):
  match rs top before h:
    case Nil{} _ _ _:
      at
    case Con{+x, +rest} +top +before Tuple{Tuple{+good, +h}, +g}:
      +n = len(rest)
      +b = Stays(mask, 1n+n)
      +w0 = Nt.Mem.get(m, 2n+Nat.add(n, a))
      +w = Put(b, w0)
      +m1 = {Nt.Wds.set(m, s, w) : T.Mem()}
      +m2 = {Two(m, s, w, Nt.Wd.num{0n}) : T.Mem()}
      +sh = {K.le.trans(2n+s, Next(rest, 2n+s), hi, next.le(rest, 2n+s), top) : Gc.Le(2n+s, hi)}
      +k1 = {I.write.keeps(m, s, w, z, hi, new, old, end, free, zs, K.le.trans(1n+s, 2n+s, hi, L.le.up(1n, 1n+s), sh)) : Ah.Keeps(m, new, old, m1, new, old)}
      +z1 = {K.le.trans(z, s, 1n+s, zs, L.le.up(1n, s)) : Gc.Le(z, 1n+s)}
      +k2 = {I.write.keeps(m1, 1n+s, Nt.Wd.num{0n}, z, hi, new, old, end, free, z1, sh) : Ah.Keeps(m1, new, old, m2, new, old)}
      +ls = {K.le.trans(2n+Nat.add(n, a), 3n+Nat.add(n, a), z, L.le.up(1n, 2n+Nat.add(n, a)), before) : Gc.Le(2n+Nat.add(n, a), z)}
      +gs = {Equal.trans(Nt.Wd, Nt.Mem.get(m2, s), Nt.Mem.get(m1, s), w, Me.get.other(m1, 1n+s, s, Nt.Wd.num{0n}, Me.ne.gt(1n+s, s, K.le.refl(1n+s))), Me.get.same(m, s, w)) : {Nt.Mem.get(m2, s) == w : Nt.Wd}}
      levels.at(rest, mask, Con{Level(b, x), es}, m2, new, old, a, z, 2n+s, hi, end, free, K.le.trans(z, s, 2n+s, zs, L.le.up(2n, s)), top, ls,
        held.keep(rest, m1, 1n+s, Nt.Wd.num{0n}, new, old, a, k2, K.le.trans(2n+Nat.add(n, a), z, 1n+s, ls, z1), held.keep(rest, m, s, w, new, old, a, k1, K.le.trans(2n+Nat.add(n, a), z, s, ls, zs), g)),
        ((%Equal.sym(Nt.Wd, Nt.Mem.get(m2, s), w, gs) : S.Entry.at(Level(b, x), m2, new, old, _, Nt.Mem.get(m2, 1n+s)); %Equal.sym(Nt.Wd, Nt.Mem.get(m2, 1n+s), Nt.Wd.num{0n}, Me.get.same(m1, 1n+s, Nt.Wd.num{0n})) : S.Entry.at(Level(b, x), m2, new, old, w, _);
            level.at(b, x, m, m2, new, old, w0, Ah.keeps.trans(m, new, old, m1, new, old, m2, new, old, k1, k2), good, h)),
          entries.keep(es, m1, 1n+s, Nt.Wd.num{0n}, new, old, z, s, k2, L.le.up(1n, s), entries.keep(es, m, s, w, new, old, z, s, k1, K.le.refl(s), at))))
