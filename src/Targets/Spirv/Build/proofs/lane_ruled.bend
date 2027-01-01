# The frames that a run noted, as the rule of a run
# =================================================
#
# FACT ruled: when a noted run (../../../../Compiler/Native/proofs/logged.bend) ends with a jump, left no mark, and each address that it noted is in the list as, then the run that may make a frame only at these addresses
# (../../../../Compiler/Native/proofs/checked_hop.bend) goes on with the same function. FACT quiet: a function that only calls helpers and makes no frame runs the same with this rule. Made by handover/inside/ruled.py

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Native/proofs/leg.bend as Leg
import ../../../../Compiler/Native/proofs/hop.bend as Ho
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/checked_hop.bend as Hc
import ../../../../Compiler/Native/proofs/logged.bend as Lg
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/lane_marked.bend as Mk
import ../../../shared/roles/proofs/closed.bend as Cl
import ./lanes_last.bend as La

def Adrs() -> Data:
  List<&2, Nat>

def Funs() -> Data:
  List<&2, Nt.Fun>

def Words() -> Data:
  List<&2, Nt.Wd>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Eq(+r: Nt.Res, +s: Nt.Res) -> Data:
  {r == s : Nt.Res}

# A function that makes no frame
# ------------------------------

def Fn.still(f: Nt.Fn, +us: Adrs()) -> Bool:
  match f:
    case Nt.Fn.rt{u}:
      Ck.Among(us, u)
    case _:
      False{}

def still(c: Nt.Ins, +us: Adrs()) -> Bool:
  match c:
    case Nt.Ins.let{_, d}:
      still(d, us)
    case Nt.Ins.if{_, _, _, h, m}:
      still(h, us) && still(m, us)
    case Nt.Ins.cell{t, _, d}:
      Bool.not(Mk.is_frame(t)) && still(d, us)
    case Nt.Ins.call{u, _, d}:
      Ck.Among(us, u) && still(d, us)
    case Nt.Ins.fix{_, _, _, _, u, _, d}:
      Ck.Among(us, u) && still(d, us)
    case Nt.Ins.store{_, _, _, d}:
      still(d, us)
    case Nt.Ins.set{_, _, d}:
      still(d, us)
    case Nt.Ins.put{_, _, _, _}:
      False{}
    case Nt.Ins.grow{_, d}:
      still(d, us)
    case Nt.Ins.flat_get{_, d}:
      still(d, us)
    case Nt.Ins.flat_set{_, _, d}:
      still(d, us)
    case Nt.Ins.flat_grow{_, d}:
      still(d, us)
    case Nt.Ins.jump{f, _}:
      Fn.still(f, us)
    case Nt.Ins.goto{_, _}:
      False{}
    case Nt.Ins.ret{_}:
      True{}
    case Nt.Ins.trap{}:
      True{}

def Code.still(d: Maybe<&2, Nt.Fun>, +us: Adrs()) -> Bool:
  match d:
    case Some{Nt.Fun{_, _, c}}:
      still(c, us)
    case None{}:
      True{}

# each function of us calls only functions of ws and makes no frame
def Each(us: Adrs(), +ws: Adrs(), +fs: Funs()) -> Data:
  match us:
    case Nil{}:
      Unit
    case Con{u, rest}:
      Gc.And(Yes(Code.still(Nt.Fun.find(fs, Nt.Fn.rt{u}), ws)), Each(rest, ws, fs))

def Stills(+us: Adrs(), +fs: Funs()) -> Data:
  Each(us, us, fs)

def each.if(z: Bool, +v: Nat, +u: Nat, +ws: Adrs(), +fs: Funs(), -b: Bool, +e: {Nat.is_eq(v, u) == z : Bool}, a: Yes(Code.still(Nt.Fun.find(fs, Nt.Fn.rt{v}), ws)), k: Yes(b) -> Yes(Code.still(Nt.Fun.find(fs, Nt.Fn.rt{u}), ws)), h: Yes(Bool.or(z, b))) -> Yes(Code.still(Nt.Fun.find(fs, Nt.Fn.rt{u}), ws)):
  match z:
    case True{}:
      %K.eq.nat(v, u, e) : Yes(Code.still(Nt.Fun.find(fs, Nt.Fn.rt{_}), ws))
      a
    case False{}:
      k(h)

def each.at(us: Adrs(), +ws: Adrs(), +fs: Funs(), +u: Nat, a: Each(us, ws, fs), h: Yes(Ck.Among(us, u))) -> Yes(Code.still(Nt.Fun.find(fs, Nt.Fn.rt{u}), ws)):
  match us a:
    case Nil{} _:
      K.ff(Yes(Code.still(Nt.Fun.find(fs, Nt.Fn.rt{u}), ws)), h)
    case Con{+v, +rest} Tuple{b, c}:
      each.if(Nat.is_eq(v, u), v, u, ws, fs, Ck.Among(rest, u), {==}, b, x => each.at(rest, ws, fs, u, c, x), h)

def code.if(z: Bool, +c: Nt.Ins, +b: Nt.Ins, +us: Adrs(), e: {Nt.Fun.code.if(z, c) == Some{b} : Maybe<&2, Nt.Ins>}, w: Yes(still(c, us))) -> Yes(still(b, us)):
  match z:
    case True{}:
      %K.some.inj(Nt.Ins, c, b, e) : Yes(still(_, us))
      w
    case False{}:
      K.none.some(Nt.Ins, Yes(still(b, us)), b, e)

def code.in(d: Maybe<&2, Nt.Fun>, +n: Nat, +b: Nt.Ins, +us: Adrs(), e: {Nt.Fun.code(d, n) == Some{b} : Maybe<&2, Nt.Ins>}, w: Yes(Code.still(d, us))) -> Yes(still(b, us)):
  match d:
    case Some{Nt.Fun{_, +m, +c}}:
      code.if(Nat.is_eq(m, n), c, b, us, e, w)
    case None{}:
      K.none.some(Nt.Ins, Yes(still(b, us)), b, e)

def helper.code(+fs: Funs(), +u: Nat, +n: Nat, +b: Nt.Ins, +hs: Adrs(), all: Stills(hs, fs), hu: Yes(Ck.Among(hs, u)), e: {Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), n) == Some{b} : Maybe<&2, Nt.Ins>}) -> Yes(still(b, hs)):
  code.in(Nt.Fun.find(fs, Nt.Fn.rt{u}), n, b, hs, e, each.at(hs, hs, fs, u, all, hu))

# The rule changes no word that is read
# -------------------------------------

def Mw() -> Data:
  Maybe<&2, Nt.Wd>

def two(-A: Data, -B: Data, -C: Data, -f: A -> B -> C, -a: A, -a2: A, -b: B, -b2: B, e: {a == a2 : A}, g: {b == b2 : B}) -> {f(a)(b) == f(a2)(b2) : C}:
  %e : {f(a)(b) == f(_)(b2) : C}
  %g : {f(a)(b) == f(a)(_) : C}
  {==}

def one.pick(-A: Data, b: Bool, e: Yes(b), -x: A, -y: A) -> {Bool.pick(A, b, x, y) == x : A}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.ff({Bool.pick(A, False{}, x, y) == x : A}, e)

def ok.yes(+a: Nat) -> Yes(Nat.is_le(0n, a) && True{}):
  K.and.i(Nat.is_le(0n, a), True{}, K.le.of_zero(a), {==})

def ok.or(b: Bool, -c: Bool, e: Yes(b)) -> Yes(Bool.or(b, c)):
  match b:
    case True{}:
      {==}
    case False{}:
      K.ff(Yes(c), e)

def mem.load(+as: Adrs(), +m: Words(), +pages: Nat, +w: Nt.Wd, +i: Nat) -> {Ck.Mem.load(La.Frames.only(as), m, pages, w, i) == Nt.Mem.load(m, pages, w, i) : Mw()}:
  one.pick(Mw(), Ck.Ok(La.Frames.only(as), Ck.Adr(w, i)), ok.or(Nat.is_le(0n, Ck.Adr(w, i)) && True{}, False{}, ok.yes(Ck.Adr(w, i))), Nt.Mem.load(m, pages, w, i), None{})

def field.if(+as: Adrs(), ok: Bool, +m: Words(), +pages: Nat, w: Nt.Wd, +i: Nat) -> {Ck.Exp.field.if(La.Frames.only(as), ok, m, pages, w, i) == Nt.Exp.field.if(ok, m, pages, w, i) : Mw()}:
  match ok w:
    case False{} _:
      {==}
    case True{} Nt.Wd.ptr{+t, +d, +a, +u}:
      mem.load(as, m, pages, Nt.Wd.ptr{t, d, a, u}, i)
    case True{} Nt.Wd.ctor{_}:
      {==}
    case True{} Nt.Wd.odd{_}:
      {==}
    case True{} Nt.Wd.lab{_}:
      {==}
    case True{} Nt.Wd.rfl{}:
      {==}
    case True{} Nt.Wd.opq{}:
      {==}
    case True{} Nt.Wd.nil{}:
      {==}
    case True{} Nt.Wd.nat{_}:
      {==}
    case True{} Nt.Wd.word{_, _}:
      {==}
    case True{} Nt.Wd.u32{_}:
      {==}
    case True{} Nt.Wd.fun{_}:
      {==}
    case True{} Nt.Wd.exp{_}:
      {==}
    case True{} Nt.Wd.none{}:
      {==}
    case True{} Nt.Wd.hdr{_, _}:
      {==}
    case True{} Nt.Wd.fwd{_}:
      {==}
    case True{} Nt.Wd.adr{_}:
      {==}
    case True{} Nt.Wd.num{_}:
      {==}
    case True{} Nt.Wd.arr{_, _, _, _}:
      {==}
    case True{} Nt.Wd.flat{_, _}:
      {==}
    case True{} Nt.Wd.slot{_, _}:
      {==}
    case True{} Nt.Wd.raw{_}:
      {==}

def load.run(+as: Adrs(), +m: Words(), +pages: Nat, w: Mw(), +i: Nat) -> {Ck.Exp.load.run(La.Frames.only(as), m, pages, w, i) == Nt.Exp.load.run(m, pages, w, i) : Mw()}:
  match w:
    case Some{+x}:
      mem.load(as, m, pages, x, i)
    case None{}:
      {==}

def field.run(+as: Adrs(), +m: Words(), +pages: Nat, +k: List<&2, Word(8n)>, w: Mw(), +i: Nat) -> {Ck.Exp.field.run(La.Frames.only(as), m, pages, k, w, i) == Nt.Exp.field.run(m, pages, k, w, i) : Mw()}:
  match w:
    case Some{+x}:
      field.if(as, Nt.Label.is(Nt.Wd.label(x), k) && Nat.is_lt(i, Nt.Wd.count(x)), m, pages, x, i)
    case None{}:
      {==}

def place.byte(+as: Adrs(), +m: Words(), +pages: Nat, p: Nt.Place) -> {Ck.Mem.byte(La.Frames.only(as), m, pages, p) == Nt.Mem.byte(m, pages, p) : Mw()}:
  match p:
    case Nt.Place{+a, +i}:
      Equal.cong(Mw(), Mw(), z => Nt.Raw.get(z, i), Ck.Mem.load(La.Frames.only(as), m, pages, Nt.Wd.adr{a}, 0n), Nt.Mem.load(m, pages, Nt.Wd.adr{a}, 0n), mem.load(as, m, pages, Nt.Wd.adr{a}, 0n))

def byte.run(+as: Adrs(), +m: Words(), +pages: Nat, a: Mw(), x: Mw()) -> {Ck.Exp.byte.run(La.Frames.only(as), m, pages, a, x) == Nt.Exp.byte.run(m, pages, a, x) : Mw()}:
  match a x:
    case None{} _:
      {==}
    case Some{Nt.Wd.ptr{_, _, _, _}} _:
      {==}
    case Some{Nt.Wd.ctor{_}} _:
      {==}
    case Some{Nt.Wd.odd{_}} _:
      {==}
    case Some{Nt.Wd.lab{_}} _:
      {==}
    case Some{Nt.Wd.rfl{}} _:
      {==}
    case Some{Nt.Wd.opq{}} _:
      {==}
    case Some{Nt.Wd.nil{}} _:
      {==}
    case Some{Nt.Wd.nat{_}} _:
      {==}
    case Some{Nt.Wd.word{_, _}} _:
      {==}
    case Some{Nt.Wd.u32{_}} _:
      {==}
    case Some{Nt.Wd.fun{_}} _:
      {==}
    case Some{Nt.Wd.exp{_}} _:
      {==}
    case Some{Nt.Wd.none{}} _:
      {==}
    case Some{Nt.Wd.hdr{_, _}} _:
      {==}
    case Some{Nt.Wd.fwd{_}} _:
      {==}
    case Some{Nt.Wd.num{_}} _:
      {==}
    case Some{Nt.Wd.arr{_, _, _, _}} _:
      {==}
    case Some{Nt.Wd.flat{_, _}} _:
      {==}
    case Some{Nt.Wd.slot{_, _}} _:
      {==}
    case Some{Nt.Wd.raw{_}} _:
      {==}
    case Some{Nt.Wd.adr{_}} None{}:
      {==}
    case Some{Nt.Wd.adr{_}} Some{Nt.Wd.ptr{_, _, _, _}}:
      {==}
    case Some{Nt.Wd.adr{_}} Some{Nt.Wd.ctor{_}}:
      {==}
    case Some{Nt.Wd.adr{_}} Some{Nt.Wd.odd{_}}:
      {==}
    case Some{Nt.Wd.adr{_}} Some{Nt.Wd.lab{_}}:
      {==}
    case Some{Nt.Wd.adr{_}} Some{Nt.Wd.rfl{}}:
      {==}
    case Some{Nt.Wd.adr{_}} Some{Nt.Wd.opq{}}:
      {==}
    case Some{Nt.Wd.adr{_}} Some{Nt.Wd.nil{}}:
      {==}
    case Some{Nt.Wd.adr{_}} Some{Nt.Wd.nat{_}}:
      {==}
    case Some{Nt.Wd.adr{_}} Some{Nt.Wd.word{_, _}}:
      {==}
    case Some{Nt.Wd.adr{_}} Some{Nt.Wd.u32{_}}:
      {==}
    case Some{Nt.Wd.adr{_}} Some{Nt.Wd.fun{_}}:
      {==}
    case Some{Nt.Wd.adr{_}} Some{Nt.Wd.exp{_}}:
      {==}
    case Some{Nt.Wd.adr{_}} Some{Nt.Wd.none{}}:
      {==}
    case Some{Nt.Wd.adr{_}} Some{Nt.Wd.hdr{_, _}}:
      {==}
    case Some{Nt.Wd.adr{_}} Some{Nt.Wd.fwd{_}}:
      {==}
    case Some{Nt.Wd.adr{_}} Some{Nt.Wd.adr{_}}:
      {==}
    case Some{Nt.Wd.adr{+b}} Some{Nt.Wd.num{+n}}:
      place.byte(as, m, pages, Nt.Place.of(n, b))
    case Some{Nt.Wd.adr{_}} Some{Nt.Wd.arr{_, _, _, _}}:
      {==}
    case Some{Nt.Wd.adr{_}} Some{Nt.Wd.flat{_, _}}:
      {==}
    case Some{Nt.Wd.adr{_}} Some{Nt.Wd.slot{_, _}}:
      {==}
    case Some{Nt.Wd.adr{_}} Some{Nt.Wd.raw{_}}:
      {==}

def exp.run(+as: Adrs(), e: Nt.Exp, +ls: Words(), +m: Words(), +gs: Words(), +pages: Nat) -> {Ck.Exp.run(La.Frames.only(as), e, ls, m, gs, pages) == Nt.Exp.run(e, ls, m, gs, pages) : Mw()}:
  match e:
    case Nt.Exp.loc{_}:
      {==}
    case Nt.Exp.imm{_}:
      {==}
    case Nt.Exp.reg{_}:
      {==}
    case Nt.Exp.load{+x, +i}:
      Equal.trans(Mw(), Ck.Exp.run(La.Frames.only(as), Nt.Exp.load{x, i}, ls, m, gs, pages), Nt.Exp.load.run(m, pages, Ck.Exp.run(La.Frames.only(as), x, ls, m, gs, pages), i), Nt.Exp.run(Nt.Exp.load{x, i}, ls, m, gs, pages), load.run(as, m, pages, Ck.Exp.run(La.Frames.only(as), x, ls, m, gs, pages), i),
        Equal.cong(Mw(), Mw(), z => Nt.Exp.load.run(m, pages, z, i), Ck.Exp.run(La.Frames.only(as), x, ls, m, gs, pages), Nt.Exp.run(x, ls, m, gs, pages), exp.run(as, x, ls, m, gs, pages)))
    case Nt.Exp.field{+k, +x, +i}:
      Equal.trans(Mw(), Ck.Exp.run(La.Frames.only(as), Nt.Exp.field{k, x, i}, ls, m, gs, pages), Nt.Exp.field.run(m, pages, k, Ck.Exp.run(La.Frames.only(as), x, ls, m, gs, pages), i), Nt.Exp.run(Nt.Exp.field{k, x, i}, ls, m, gs, pages), field.run(as, m, pages, k, Ck.Exp.run(La.Frames.only(as), x, ls, m, gs, pages), i),
        Equal.cong(Mw(), Mw(), z => Nt.Exp.field.run(m, pages, k, z, i), Ck.Exp.run(La.Frames.only(as), x, ls, m, gs, pages), Nt.Exp.run(x, ls, m, gs, pages), exp.run(as, x, ls, m, gs, pages)))
    case Nt.Exp.byte{+x, +y}:
      Equal.trans(Mw(), Ck.Exp.run(La.Frames.only(as), Nt.Exp.byte{x, y}, ls, m, gs, pages), Nt.Exp.byte.run(m, pages, Ck.Exp.run(La.Frames.only(as), x, ls, m, gs, pages), Ck.Exp.run(La.Frames.only(as), y, ls, m, gs, pages)), Nt.Exp.run(Nt.Exp.byte{x, y}, ls, m, gs, pages),
        byte.run(as, m, pages, Ck.Exp.run(La.Frames.only(as), x, ls, m, gs, pages), Ck.Exp.run(La.Frames.only(as), y, ls, m, gs, pages)),
        two(Mw(), Mw(), Mw(), a => b => Nt.Exp.byte.run(m, pages, a, b), Ck.Exp.run(La.Frames.only(as), x, ls, m, gs, pages), Nt.Exp.run(x, ls, m, gs, pages), Ck.Exp.run(La.Frames.only(as), y, ls, m, gs, pages), Nt.Exp.run(y, ls, m, gs, pages), exp.run(as, x, ls, m, gs, pages), exp.run(as, y, ls, m, gs, pages)))
    case Nt.Exp.op{+o, +x, +y}:
      two(Mw(), Mw(), Mw(), a => b => Nt.Exp.op.run(o, a, b), Ck.Exp.run(La.Frames.only(as), x, ls, m, gs, pages), Nt.Exp.run(x, ls, m, gs, pages), Ck.Exp.run(La.Frames.only(as), y, ls, m, gs, pages), Nt.Exp.run(y, ls, m, gs, pages), exp.run(as, x, ls, m, gs, pages), exp.run(as, y, ls, m, gs, pages))
    case Nt.Exp.if{+o, +x, +y, +a, +b}:
      Equal.trans(Mw(), Ck.Exp.run(La.Frames.only(as), Nt.Exp.if{o, x, y, a, b}, ls, m, gs, pages), Nt.Exp.if.run(Nt.Exp.test.run(o, Nt.Exp.run(x, ls, m, gs, pages), Nt.Exp.run(y, ls, m, gs, pages)), Ck.Exp.run(La.Frames.only(as), a, ls, m, gs, pages), Ck.Exp.run(La.Frames.only(as), b, ls, m, gs, pages)), Nt.Exp.run(Nt.Exp.if{o, x, y, a, b}, ls, m, gs, pages),
        two(Mw(), Mw(), Mw(), u => v => Nt.Exp.if.run(Nt.Exp.test.run(o, u, v), Ck.Exp.run(La.Frames.only(as), a, ls, m, gs, pages), Ck.Exp.run(La.Frames.only(as), b, ls, m, gs, pages)), Ck.Exp.run(La.Frames.only(as), x, ls, m, gs, pages), Nt.Exp.run(x, ls, m, gs, pages), Ck.Exp.run(La.Frames.only(as), y, ls, m, gs, pages), Nt.Exp.run(y, ls, m, gs, pages), exp.run(as, x, ls, m, gs, pages), exp.run(as, y, ls, m, gs, pages)),
        two(Mw(), Mw(), Mw(), u => v => Nt.Exp.if.run(Nt.Exp.test.run(o, Nt.Exp.run(x, ls, m, gs, pages), Nt.Exp.run(y, ls, m, gs, pages)), u, v), Ck.Exp.run(La.Frames.only(as), a, ls, m, gs, pages), Nt.Exp.run(a, ls, m, gs, pages), Ck.Exp.run(La.Frames.only(as), b, ls, m, gs, pages), Nt.Exp.run(b, ls, m, gs, pages), exp.run(as, a, ls, m, gs, pages), exp.run(as, b, ls, m, gs, pages)))

def exp.runs(+as: Adrs(), es: List<&2, Nt.Exp>, +ls: Words(), +m: Words(), +gs: Words(), +pages: Nat) -> {Ck.Exp.runs(La.Frames.only(as), es, ls, m, gs, pages) == Nt.Exp.runs(es, ls, m, gs, pages) : Maybe<&2, Words()>}:
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      two(Mw(), Maybe<&2, Words()>, Maybe<&2, Words()>, a => b => Nt.Wds.cons(a, b), Ck.Exp.run(La.Frames.only(as), e, ls, m, gs, pages), Nt.Exp.run(e, ls, m, gs, pages), Ck.Exp.runs(La.Frames.only(as), rest, ls, m, gs, pages), Nt.Exp.runs(rest, ls, m, gs, pages), exp.run(as, e, ls, m, gs, pages), exp.runs(as, rest, ls, m, gs, pages))

def state.exp(+as: Adrs(), s: Nt.State, +e: Nt.Exp, +ls: Words()) -> {Ck.State.exp(La.Frames.only(as), s, e, ls) == Nt.State.exp(s, e, ls) : Mw()}:
  match s:
    case Nt.State{+m, +gs, +pages, _, _}:
      exp.run(as, e, ls, m, gs, pages)

def state.exps(+as: Adrs(), s: Nt.State, +es: List<&2, Nt.Exp>, +ls: Words()) -> {Ck.State.exps(La.Frames.only(as), s, es, ls) == Nt.State.exps(s, es, ls) : Maybe<&2, Words()>}:
  match s:
    case Nt.State{+m, +gs, +pages, _, _}:
      exp.runs(as, es, ls, m, gs, pages)

def state.test(+as: Adrs(), +s: Nt.State, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +ls: Words()) -> {Ck.State.test(La.Frames.only(as), s, o, x, y, ls) == Nt.State.test(s, o, x, y, ls) : Maybe<&2, Bool>}:
  match s:
    case Nt.State{+m, +gs, +pages, _, _}:
      two(Mw(), Mw(), Maybe<&2, Bool>, a => b => Nt.Exp.test.run(o, a, b), Ck.Exp.run(La.Frames.only(as), x, ls, m, gs, pages), Nt.Exp.run(x, ls, m, gs, pages), Ck.Exp.run(La.Frames.only(as), y, ls, m, gs, pages), Nt.Exp.run(y, ls, m, gs, pages), exp.run(as, x, ls, m, gs, pages), exp.run(as, y, ls, m, gs, pages))

def state.store(+as: Adrs(), +s: Nt.State, +a: Nat, +w: Nt.Wd) -> {Ck.State.store(La.Frames.only(as), s, a, w) == Nt.State.store(s, a, w) : Maybe<&2, Nt.State>}:
  one.pick(Maybe<&2, Nt.State>, Ck.Put.ok(La.Frames.only(as), a), ok.yes(a), Nt.State.store(s, a, w), None{})

def state.put.of(+as: Adrs(), w: Mw(), +s: Nt.State, +a: Nat) -> {Ck.State.put.of(La.Frames.only(as), w, s, a) == Nt.State.put.of(w, s, a) : Maybe<&2, Nt.State>}:
  match w:
    case Some{+x}:
      state.store(as, s, a, x)
    case None{}:
      {==}

def state.put(+as: Adrs(), +s: Nt.State, p: Nt.Place, +b: Word(8n)) -> {Ck.State.put(La.Frames.only(as), s, p, b) == Nt.State.put(s, p, b) : Maybe<&2, Nt.State>}:
  match p:
    case Nt.Place{+a, +i}:
      state.put.of(as, Nt.Raw.put(i, Nt.State.get(s, a), b), s, a)

def place.same(-a: Mw(), -a2: Mw(), -x: Mw(), -x2: Mw(), e: {a == a2 : Mw()}, g: {x == x2 : Mw()}) -> {Nt.Wd.place(a, x) == Nt.Wd.place(a2, x2) : Maybe<&2, Nt.Place>}:
  two(Mw(), Mw(), Maybe<&2, Nt.Place>, u => v => Nt.Wd.place(u, v), a, a2, x, x2, e, g)

# A new cell
# ----------

def puts.ok(+as: Adrs(), +a: Nat, n: Nat) -> Yes(Ck.Puts.ok(La.Frames.only(as), a, n)):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      K.and.i(Ck.Put.ok(La.Frames.only(as), Nat.add(p, a)), Ck.Puts.ok(La.Frames.only(as), a, p), ok.yes(Nat.add(p, a)), puts.ok(as, a, p))

def cell.if(+as: Adrs(), +s: Nt.State, +t: Nt.Cell, +ws: Words(), f: Yes(Ck.Fork.ok(La.Frames.only(as), t, Ck.State.next(s)))) -> {Ck.State.cell(La.Frames.only(as), s, t, ws) == Nt.State.cell(s, t, ws) : Nt.Made}:
  %Equal.sym(Bool, Ck.Fork.ok(La.Frames.only(as), t, Ck.State.next(s)), True{}, f) : {Bool.pick(Nt.Made, _ && Ck.Puts.ok(La.Frames.only(as), Ck.State.next(s), List.length(&2, Nt.Wd, ws)), Nt.State.cell(s, t, ws), Nt.Made.wrong{}) == Nt.State.cell(s, t, ws) : Nt.Made}
  %Equal.sym(Bool, Ck.Puts.ok(La.Frames.only(as), Ck.State.next(s), List.length(&2, Nt.Wd, ws)), True{}, puts.ok(as, Ck.State.next(s), List.length(&2, Nt.Wd, ws))) : {Bool.pick(Nt.Made, _, Nt.State.cell(s, t, ws), Nt.Made.wrong{}) == Nt.State.cell(s, t, ws) : Nt.Made}
  {==}

def fork.no(+as: Adrs(), t: Nt.Cell, +a: Nat, no: Yes(Bool.not(Mk.is_frame(t)))) -> Yes(Ck.Fork.ok(La.Frames.only(as), t, a)):
  match t:
    case Nt.Cell.frame{}:
      K.ff(Yes(Ck.Among(as, a)), no)
    case Nt.Cell.ctor{_, _}:
      {==}
    case Nt.Cell.pair{_}:
      {==}
    case Nt.Cell.con{}:
      {==}
    case Nt.Cell.fun{}:
      {==}
    case Nt.Cell.exp{}:
      {==}

def cell.still(+as: Adrs(), +s: Nt.State, +t: Nt.Cell, +ws: Words(), no: Yes(Bool.not(Mk.is_frame(t)))) -> {Ck.State.cell(La.Frames.only(as), s, t, ws) == Nt.State.cell(s, t, ws) : Nt.Made}:
  cell.if(as, s, t, ws, fork.no(as, t, Ck.State.next(s), no))

def Made.adr(r: Nt.Made) -> Nat:
  match r:
    case Nt.Made{w, _}:
      Ck.Adr(w, 0n)
    case Nt.Made.wrong{}:
      0n

def Is.made(r: Nt.Made) -> Bool:
  match r:
    case Nt.Made{_, _}:
      True{}
    case Nt.Made.wrong{}:
      False{}

def next.if(ok: Bool, +t: Nt.Cell, +ws: Words(), +h: Nat, +m: Words(), +gs: Words(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +w: Nt.Wd, +s2: Nt.State, e: {Nt.State.cell.if(ok, t, ws, h, m, gs, pages, max, oks) == Nt.Made{w, s2} : Nt.Made}) -> {h == Ck.Adr(w, 0n) : Nat}:
  match ok:
    case True{}:
      Equal.cong(Nt.Made, Nat, r => Made.adr(r), Nt.State.cell.if(True{}, t, ws, h, m, gs, pages, max, oks), Nt.Made{w, s2}, e)
    case False{}:
      K.ft({h == Ck.Adr(w, 0n) : Nat}, Equal.sym(Bool, False{}, True{}, Equal.cong(Nt.Made, Bool, r => Is.made(r), Nt.Made.wrong{}, Nt.Made{w, s2}, e)))

def wrong.not(-X: Type, +w: Nt.Wd, +s2: Nt.State, e: {Nt.Made.wrong{} == Nt.Made{w, s2} : Nt.Made}) -> X:
  K.ft(X, Equal.sym(Bool, False{}, True{}, Equal.cong(Nt.Made, Bool, r => Is.made(r), Nt.Made.wrong{}, Nt.Made{w, s2}, e)))

def next.adr(s: Nt.State, +t: Nt.Cell, +ws: Words(), +w: Nt.Wd, +s2: Nt.State, e: {Nt.State.cell(s, t, ws) == Nt.Made{w, s2} : Nt.Made}) -> {Ck.State.next(s) == Ck.Adr(w, 0n) : Nat}:
  match s:
    case Nt.State{+m, Nil{}, +pages, +max, +oks}:
      wrong.not({0n == Ck.Adr(w, 0n) : Nat}, w, s2, e)
    case Nt.State{+m, Con{Nt.Wd.ptr{_, _, _, _}, _}, +pages, +max, +oks}:
      wrong.not({0n == Ck.Adr(w, 0n) : Nat}, w, s2, e)
    case Nt.State{+m, Con{Nt.Wd.ctor{_}, _}, +pages, +max, +oks}:
      wrong.not({0n == Ck.Adr(w, 0n) : Nat}, w, s2, e)
    case Nt.State{+m, Con{Nt.Wd.odd{_}, _}, +pages, +max, +oks}:
      wrong.not({0n == Ck.Adr(w, 0n) : Nat}, w, s2, e)
    case Nt.State{+m, Con{Nt.Wd.lab{_}, _}, +pages, +max, +oks}:
      wrong.not({0n == Ck.Adr(w, 0n) : Nat}, w, s2, e)
    case Nt.State{+m, Con{Nt.Wd.rfl{}, _}, +pages, +max, +oks}:
      wrong.not({0n == Ck.Adr(w, 0n) : Nat}, w, s2, e)
    case Nt.State{+m, Con{Nt.Wd.opq{}, _}, +pages, +max, +oks}:
      wrong.not({0n == Ck.Adr(w, 0n) : Nat}, w, s2, e)
    case Nt.State{+m, Con{Nt.Wd.nil{}, _}, +pages, +max, +oks}:
      wrong.not({0n == Ck.Adr(w, 0n) : Nat}, w, s2, e)
    case Nt.State{+m, Con{Nt.Wd.nat{_}, _}, +pages, +max, +oks}:
      wrong.not({0n == Ck.Adr(w, 0n) : Nat}, w, s2, e)
    case Nt.State{+m, Con{Nt.Wd.word{_, _}, _}, +pages, +max, +oks}:
      wrong.not({0n == Ck.Adr(w, 0n) : Nat}, w, s2, e)
    case Nt.State{+m, Con{Nt.Wd.u32{_}, _}, +pages, +max, +oks}:
      wrong.not({0n == Ck.Adr(w, 0n) : Nat}, w, s2, e)
    case Nt.State{+m, Con{Nt.Wd.fun{_}, _}, +pages, +max, +oks}:
      wrong.not({0n == Ck.Adr(w, 0n) : Nat}, w, s2, e)
    case Nt.State{+m, Con{Nt.Wd.exp{_}, _}, +pages, +max, +oks}:
      wrong.not({0n == Ck.Adr(w, 0n) : Nat}, w, s2, e)
    case Nt.State{+m, Con{Nt.Wd.none{}, _}, +pages, +max, +oks}:
      wrong.not({0n == Ck.Adr(w, 0n) : Nat}, w, s2, e)
    case Nt.State{+m, Con{Nt.Wd.hdr{_, _}, _}, +pages, +max, +oks}:
      wrong.not({0n == Ck.Adr(w, 0n) : Nat}, w, s2, e)
    case Nt.State{+m, Con{Nt.Wd.fwd{_}, _}, +pages, +max, +oks}:
      wrong.not({0n == Ck.Adr(w, 0n) : Nat}, w, s2, e)
    case Nt.State{+m, Con{Nt.Wd.adr{+h}, +gs}, +pages, +max, +oks}:
      next.if(Nat.is_lt(Nt.Flat.at(), h) && Nat.is_le(Nat.add(List.length(&2, Nt.Wd, ws), h), Nat.mul(pages, Nt.Page.words())) && Nt.Cell.fits(t, List.length(&2, Nt.Wd, ws), ws), t, ws, h, m, gs, pages, max, oks, w, s2, e)
    case Nt.State{+m, Con{Nt.Wd.num{_}, _}, +pages, +max, +oks}:
      wrong.not({0n == Ck.Adr(w, 0n) : Nat}, w, s2, e)
    case Nt.State{+m, Con{Nt.Wd.arr{_, _, _, _}, _}, +pages, +max, +oks}:
      wrong.not({0n == Ck.Adr(w, 0n) : Nat}, w, s2, e)
    case Nt.State{+m, Con{Nt.Wd.flat{_, _}, _}, +pages, +max, +oks}:
      wrong.not({0n == Ck.Adr(w, 0n) : Nat}, w, s2, e)
    case Nt.State{+m, Con{Nt.Wd.slot{_, _}, _}, +pages, +max, +oks}:
      wrong.not({0n == Ck.Adr(w, 0n) : Nat}, w, s2, e)
    case Nt.State{+m, Con{Nt.Wd.raw{_}, _}, +pages, +max, +oks}:
      wrong.not({0n == Ck.Adr(w, 0n) : Nat}, w, s2, e)

def fork.at(+as: Adrs(), t: Nt.Cell, +a: Nat, +b: Nat, e: {a == b : Nat}, f: Yes(Ck.Fork.ok(La.Frames.only(as), t, b))) -> Yes(Ck.Fork.ok(La.Frames.only(as), t, a)):
  %Equal.sym(Nat, a, b, e) : Yes(Ck.Fork.ok(La.Frames.only(as), t, _))
  f

def cell.rule(+as: Adrs(), +s: Nt.State, +t: Nt.Cell, +ws: Words(), +w: Nt.Wd, +s2: Nt.State, +e: {Nt.State.cell(s, t, ws) == Nt.Made{w, s2} : Nt.Made}, f: Yes(Ck.Fork.ok(La.Frames.only(as), t, Ck.Adr(w, 0n)))) -> {Ck.State.cell(La.Frames.only(as), s, t, ws) == Nt.Made{w, s2} : Nt.Made}:
  Equal.trans(Nt.Made, Ck.State.cell(La.Frames.only(as), s, t, ws), Nt.State.cell(s, t, ws), Nt.Made{w, s2}, cell.if(as, s, t, ws, fork.at(as, t, Ck.State.next(s), Ck.Adr(w, 0n), next.adr(s, t, ws, w, s2, e), f)), e)

def cell.pick(b: Bool, -r: Nt.Made, e: {r == Nt.Made.wrong{} : Nt.Made}) -> {Bool.pick(Nt.Made, b, r, Nt.Made.wrong{}) == Nt.Made.wrong{} : Nt.Made}:
  match b:
    case True{}:
      e
    case False{}:
      {==}

def cell.wrong(+as: Adrs(), +s: Nt.State, +t: Nt.Cell, +ws: Words(), e: {Nt.State.cell(s, t, ws) == Nt.Made.wrong{} : Nt.Made}) -> {Ck.State.cell(La.Frames.only(as), s, t, ws) == Nt.Made.wrong{} : Nt.Made}:
  cell.pick(Ck.Cell.ok(La.Frames.only(as), t, Ck.State.next(s), List.length(&2, Nt.Wd, ws)), Nt.State.cell(s, t, ws), e)

# Where a noted run ends
# ----------------------

# the run ends with a jump, noted only addresses of as, and left no mark
def Lands.ws(ws: Words(), +as: Adrs()) -> Data:
  match ws:
    case Con{Nt.Wd.adr{+a}, rest}:
      Gc.And(Yes(Ck.Among(as, a)), Lands.ws(rest, as))
    case Con{Nt.Wd.fun{_}, _}:
      Unit
    case Con{Nt.Wd.none{}, _}:
      Unit
    case _:
      Empty

def Lands.at(n: Nat, +ws: Words(), +as: Adrs()) -> Data:
  match n:
    case 0n:
      Empty
    case 1n+_:
      Lands.ws(ws, as)

def Lands.wd(w: Nt.Wd, +as: Adrs()) -> Data:
  match w:
    case Nt.Wd.flat{+ws, n}:
      Lands.at(n, ws, as)
    case _:
      Empty

def Lands(r: Nt.Res, +as: Adrs()) -> Data:
  match r:
    case Nt.Res.ret{w, _}:
      Lands.wd(w, as)
    case Nt.Res.trap{}:
      Empty
    case Nt.Res.more{}:
      Empty
    case Nt.Res.wrong{}:
      Empty

# the function that comes, when the program has it with so many words
def Hop.goto(+p: Nat, us: Words(), +s: Nt.State, +fs: Funs()) -> Nt.Res:
  match us:
    case Con{+x, +ws}:
      Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), _ => Ho.tail(p, Ho.Name(Nt.Wd.fn(x)), ws, s))
    case Nil{}:
      Nt.Res.wrong{}

def Hop.fun(+p: Nat, us: Words(), +s: Nt.State, +fs: Funs()) -> Nt.Res:
  match us:
    case Con{Nt.Wd.fun{+f}, +ws}:
      Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), _ => Ho.tail(p, f, ws, s))
    case Con{Nt.Wd.none{}, +ws}:
      Hop.goto(p, ws, s, fs)
    case _:
      Nt.Res.wrong{}

def Hop.at(n: Nat, +ws: Words(), +s: Nt.State, +fs: Funs()) -> Nt.Res:
  match n:
    case 0n:
      Nt.Res.ret{Nt.Wd.flat{ws, 0n}, s}
    case 1n+(+p):
      Hop.fun(p, ws, s, fs)

def Hop.wd(w: Nt.Wd, +s: Nt.State, +fs: Funs()) -> Nt.Res:
  match w:
    case Nt.Wd.flat{+ws, n}:
      Hop.at(n, ws, s, fs)
    case w0:
      Nt.Res.ret{w0, s}

def Hop(r: Nt.Res, +fs: Funs()) -> Nt.Res:
  match r:
    case Nt.Res.ret{w, +s}:
      Hop.wd(w, s, fs)
    case r0:
      r0

def Hopd(r: Nt.Res, +fs: Funs()) -> Nt.Res:
  Hop(Lg.Strip(r), fs)

def note.at(n: Nat, +ws: Words(), +a: Nat, +as: Adrs(), h: Lands.wd(Lg.Note.at(n, a, ws), as)) -> Gc.And(Yes(Ck.Among(as, a)), Lands.wd(Nt.Wd.flat{ws, n}, as)):
  match n:
    case 0n:
      Empty.absurd(Gc.And(Yes(Ck.Among(as, a)), Empty), h)
    case 1n+_:
      h

def note.wd(w: Nt.Wd, +a: Nat, +as: Adrs(), h: Lands.wd(Lg.Note.wd(w, a), as)) -> Gc.And(Yes(Ck.Among(as, a)), Lands.wd(w, as)):
  match w:
    case Nt.Wd.ptr{_, _, _, _}:
      Empty.absurd(Gc.And(Yes(Ck.Among(as, a)), Empty), h)
    case Nt.Wd.ctor{_}:
      Empty.absurd(Gc.And(Yes(Ck.Among(as, a)), Empty), h)
    case Nt.Wd.odd{_}:
      Empty.absurd(Gc.And(Yes(Ck.Among(as, a)), Empty), h)
    case Nt.Wd.lab{_}:
      Empty.absurd(Gc.And(Yes(Ck.Among(as, a)), Empty), h)
    case Nt.Wd.rfl{}:
      Empty.absurd(Gc.And(Yes(Ck.Among(as, a)), Empty), h)
    case Nt.Wd.opq{}:
      Empty.absurd(Gc.And(Yes(Ck.Among(as, a)), Empty), h)
    case Nt.Wd.nil{}:
      Empty.absurd(Gc.And(Yes(Ck.Among(as, a)), Empty), h)
    case Nt.Wd.nat{_}:
      Empty.absurd(Gc.And(Yes(Ck.Among(as, a)), Empty), h)
    case Nt.Wd.word{_, _}:
      Empty.absurd(Gc.And(Yes(Ck.Among(as, a)), Empty), h)
    case Nt.Wd.u32{_}:
      Empty.absurd(Gc.And(Yes(Ck.Among(as, a)), Empty), h)
    case Nt.Wd.fun{_}:
      Empty.absurd(Gc.And(Yes(Ck.Among(as, a)), Empty), h)
    case Nt.Wd.exp{_}:
      Empty.absurd(Gc.And(Yes(Ck.Among(as, a)), Empty), h)
    case Nt.Wd.none{}:
      Empty.absurd(Gc.And(Yes(Ck.Among(as, a)), Empty), h)
    case Nt.Wd.hdr{_, _}:
      Empty.absurd(Gc.And(Yes(Ck.Among(as, a)), Empty), h)
    case Nt.Wd.fwd{_}:
      Empty.absurd(Gc.And(Yes(Ck.Among(as, a)), Empty), h)
    case Nt.Wd.adr{_}:
      Empty.absurd(Gc.And(Yes(Ck.Among(as, a)), Empty), h)
    case Nt.Wd.num{_}:
      Empty.absurd(Gc.And(Yes(Ck.Among(as, a)), Empty), h)
    case Nt.Wd.arr{_, _, _, _}:
      Empty.absurd(Gc.And(Yes(Ck.Among(as, a)), Empty), h)
    case Nt.Wd.flat{+ws, +n}:
      note.at(n, ws, a, as, h)
    case Nt.Wd.slot{_, _}:
      Empty.absurd(Gc.And(Yes(Ck.Among(as, a)), Empty), h)
    case Nt.Wd.raw{_}:
      Empty.absurd(Gc.And(Yes(Ck.Among(as, a)), Empty), h)

def note(r: Nt.Res, +a: Nat, +as: Adrs(), h: Lands(Lg.Note(r, a), as)) -> Gc.And(Yes(Ck.Among(as, a)), Lands(r, as)):
  match r:
    case Nt.Res.ret{+w, _}:
      note.wd(w, a, as, h)
    case Nt.Res.trap{}:
      Empty.absurd(Gc.And(Yes(Ck.Among(as, a)), Empty), h)
    case Nt.Res.wrong{}:
      Empty.absurd(Gc.And(Yes(Ck.Among(as, a)), Empty), h)
    case Nt.Res.more{}:
      Empty.absurd(Gc.And(Yes(Ck.Among(as, a)), Empty), h)

def Pair.first.of(-r: Nt.Res, -a: Nat, -as: Adrs(), h: Gc.And(Yes(Ck.Among(as, a)), Lands(r, as))) -> Yes(Ck.Among(as, a)):
  (x, _) = h
  x

def note.first(+r: Nt.Res, +a: Nat, +as: Adrs(), h: Lands(Lg.Note(r, a), as)) -> Yes(Ck.Among(as, a)):
  Pair.first.of(r, a, as, note(r, a, as, h))

def rest.of(-r: Nt.Res, -a: Nat, -as: Adrs(), h: Gc.And(Yes(Ck.Among(as, a)), Lands(r, as))) -> Lands(r, as):
  (_, x) = h
  x

def note.rest(+r: Nt.Res, +a: Nat, +as: Adrs(), h: Lands(Lg.Note(r, a), as)) -> Lands(r, as):
  rest.of(r, a, as, note(r, a, as, h))

def mark.at(-X: Data, n: Nat, +ws: Words(), +as: Adrs(), h: Lands.wd(Lg.Mark.at(n, ws), as)) -> X:
  match n:
    case 0n:
      Empty.absurd(X, h)
    case 1n+_:
      Empty.absurd(X, h)

def mark.wd(-X: Data, w: Nt.Wd, +as: Adrs(), h: Lands.wd(Lg.Mark.wd(w), as)) -> X:
  match w:
    case Nt.Wd.ptr{_, _, _, _}:
      Empty.absurd(X, h)
    case Nt.Wd.ctor{_}:
      Empty.absurd(X, h)
    case Nt.Wd.odd{_}:
      Empty.absurd(X, h)
    case Nt.Wd.lab{_}:
      Empty.absurd(X, h)
    case Nt.Wd.rfl{}:
      Empty.absurd(X, h)
    case Nt.Wd.opq{}:
      Empty.absurd(X, h)
    case Nt.Wd.nil{}:
      Empty.absurd(X, h)
    case Nt.Wd.nat{_}:
      Empty.absurd(X, h)
    case Nt.Wd.word{_, _}:
      Empty.absurd(X, h)
    case Nt.Wd.u32{_}:
      Empty.absurd(X, h)
    case Nt.Wd.fun{_}:
      Empty.absurd(X, h)
    case Nt.Wd.exp{_}:
      Empty.absurd(X, h)
    case Nt.Wd.none{}:
      Empty.absurd(X, h)
    case Nt.Wd.hdr{_, _}:
      Empty.absurd(X, h)
    case Nt.Wd.fwd{_}:
      Empty.absurd(X, h)
    case Nt.Wd.adr{_}:
      Empty.absurd(X, h)
    case Nt.Wd.num{_}:
      Empty.absurd(X, h)
    case Nt.Wd.arr{_, _, _, _}:
      Empty.absurd(X, h)
    case Nt.Wd.flat{+ws, +n}:
      mark.at(X, n, ws, as, h)
    case Nt.Wd.slot{_, _}:
      Empty.absurd(X, h)
    case Nt.Wd.raw{_}:
      Empty.absurd(X, h)

def mark.no(-X: Data, r: Nt.Res, +as: Adrs(), h: Lands(Lg.Mark(r), as)) -> X:
  match r:
    case Nt.Res.ret{+w, _}:
      mark.wd(X, w, as, h)
    case Nt.Res.trap{}:
      Empty.absurd(X, h)
    case Nt.Res.wrong{}:
      Empty.absurd(X, h)
    case Nt.Res.more{}:
      Empty.absurd(X, h)

def fork.yes(+as: Adrs(), t: Nt.Cell, +w: Nt.Wd, +r: Nt.Res, h: Lands(Lg.Log(t, w, r), as)) -> Yes(Ck.Fork.ok(La.Frames.only(as), t, Ck.Adr(w, 0n))):
  match t:
    case Nt.Cell.frame{}:
      note.first(r, Ck.Adr(w, 0n), as, h)
    case Nt.Cell.ctor{_, _}:
      {==}
    case Nt.Cell.pair{_}:
      {==}
    case Nt.Cell.con{}:
      {==}
    case Nt.Cell.fun{}:
      {==}
    case Nt.Cell.exp{}:
      {==}


# The steps, for a run without a frame
# ------------------------------------

def q.word(-w: Maybe<&2, Nt.Wd>, +v: Maybe<&2, Nt.Wd>, e: {w == v : Maybe<&2, Nt.Wd>}, -f: Nt.Wd -> Nt.Res, -g: Nt.Wd -> Nt.Res, next: @+x: Nt.Wd -> Eq(f(x), g(x))) -> Eq(Nt.Res.word(w, f), Nt.Res.word(v, g)):
  %Equal.sym(Maybe<&2, Nt.Wd>, w, v, e) : Eq(Nt.Res.word(_, f), Nt.Res.word(v, g))
  Cl.word(v, f, g, next)

def q.words(-w: Maybe<&2, List<&2, Nt.Wd>>, +v: Maybe<&2, List<&2, Nt.Wd>>, e: {w == v : Maybe<&2, List<&2, Nt.Wd>>}, -f: List<&2, Nt.Wd> -> Nt.Res, -g: List<&2, Nt.Wd> -> Nt.Res, next: @+x: List<&2, Nt.Wd> -> Eq(f(x), g(x))) -> Eq(Nt.Res.words(w, f), Nt.Res.words(v, g)):
  %Equal.sym(Maybe<&2, List<&2, Nt.Wd>>, w, v, e) : Eq(Nt.Res.words(_, f), Nt.Res.words(v, g))
  Cl.words(v, f, g, next)

def q.state(-w: Maybe<&2, Nt.State>, +v: Maybe<&2, Nt.State>, e: {w == v : Maybe<&2, Nt.State>}, -f: Nt.State -> Nt.Res, -g: Nt.State -> Nt.Res, next: @+x: Nt.State -> Eq(f(x), g(x))) -> Eq(Nt.Res.state(w, f), Nt.Res.state(v, g)):
  %Equal.sym(Maybe<&2, Nt.State>, w, v, e) : Eq(Nt.Res.state(_, f), Nt.Res.state(v, g))
  Cl.state(v, f, g, next)

def q.place(-w: Maybe<&2, Nt.Place>, +v: Maybe<&2, Nt.Place>, e: {w == v : Maybe<&2, Nt.Place>}, -f: Nt.Place -> Nt.Res, -g: Nt.Place -> Nt.Res, next: @+x: Nt.Place -> Eq(f(x), g(x))) -> Eq(Nt.Res.place(w, f), Nt.Res.place(v, g)):
  %Equal.sym(Maybe<&2, Nt.Place>, w, v, e) : Eq(Nt.Res.place(_, f), Nt.Res.place(v, g))
  Cl.place(v, f, g, next)

def q.adr(-w: Maybe<&2, Nat>, +v: Maybe<&2, Nat>, e: {w == v : Maybe<&2, Nat>}, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, next: @+x: Nat -> Eq(f(x), g(x))) -> Eq(Nt.Res.adr(w, f), Nt.Res.adr(v, g)):
  %Equal.sym(Maybe<&2, Nat>, w, v, e) : Eq(Nt.Res.adr(_, f), Nt.Res.adr(v, g))
  Cl.adr(v, f, g, next)

def q.num(-w: Maybe<&2, Nt.Wd>, +v: Maybe<&2, Nt.Wd>, e: {w == v : Maybe<&2, Nt.Wd>}, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, next: @+x: Nat -> Eq(f(x), g(x))) -> Eq(Nt.Res.num(w, f), Nt.Res.num(v, g)):
  %Equal.sym(Maybe<&2, Nt.Wd>, w, v, e) : Eq(Nt.Res.num(_, f), Nt.Res.num(v, g))
  Cl.num(v, f, g, next)

def q.made(-w: Nt.Made, +v: Nt.Made, e: {w == v : Nt.Made}, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, next: @+x: Nt.Wd -> @+s: Nt.State -> Eq(f(x)(s), g(x)(s))) -> Eq(Nt.Res.made(w, f), Nt.Res.made(v, g)):
  %Equal.sym(Nt.Made, w, v, e) : Eq(Nt.Res.made(_, f), Nt.Res.made(v, g))
  Cl.made(v, f, g, next)

def q.then(-w: Nt.Res, +v: Nt.Res, e: {w == v : Nt.Res}, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, next: @+x: Nt.Wd -> @+s: Nt.State -> Eq(f(x)(s), g(x)(s))) -> Eq(Nt.Res.then(w, f), Nt.Res.then(v, g)):
  %Equal.sym(Nt.Res, w, v, e) : Eq(Nt.Res.then(_, f), Nt.Res.then(v, g))
  Cl.then(v, f, g, next)

def q.need(-w: Nt.Res, +v: Nt.Res, e: {w == v : Nt.Res}, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, next: @+x: Nt.Wd -> @+s: Nt.State -> Eq(f(x)(s), g(x)(s))) -> Eq(Nt.Res.need(w, f), Nt.Res.need(v, g)):
  %Equal.sym(Nt.Res, w, v, e) : Eq(Nt.Res.need(_, f), Nt.Res.need(v, g))
  Cl.need(v, f, g, next)

def q.code(+m: Maybe<&2, Nt.Ins>, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, next: @+b: Nt.Ins -> @e: {m == Some{b} : Maybe<&2, Nt.Ins>} -> Eq(f(b), g(b))) -> Eq(Nt.Res.code(m, f), Nt.Res.code(m, g)):
  Cl.code(m, f, g, next)

def q.test(-w: Maybe<&2, Bool>, +v: Maybe<&2, Bool>, e: {w == v : Maybe<&2, Bool>}, -f: Nt.Res, -g: Nt.Res, -f2: Nt.Res, -g2: Nt.Res, h: Eq(f, f2), k: Eq(g, g2)) -> Eq(Nt.Res.if(w, u => f, u => g), Nt.Res.if(v, u => f2, u => g2)):
  %Equal.sym(Maybe<&2, Bool>, w, v, e) : Eq(Nt.Res.if(_, u => f, u => g), Nt.Res.if(v, u => f2, u => g2))
  Cl.test(v, f, g, f2, g2, h, k)

def q.fix(-b: Maybe<&2, Bool>, +c: Maybe<&2, Bool>, e: {b == c : Maybe<&2, Bool>}, -w: Maybe<&2, Nt.Wd>, +v: Maybe<&2, Nt.Wd>, e2: {w == v : Maybe<&2, Nt.Wd>}, -f: Nt.Wd -> Nt.Res, -g: Nt.Wd -> Nt.Res, -k: Nt.Res, -l: Nt.Res, h: @+x: Nt.Wd -> Eq(f(x), g(x)), m: Eq(k, l)) ->
  Eq(Nt.Res.fix(b, w, f, u => k), Nt.Res.fix(c, v, g, u => l)):
  %Equal.sym(Maybe<&2, Bool>, b, c, e) : Eq(Nt.Res.fix(_, w, f, u => k), Nt.Res.fix(c, v, g, u => l))
  %Equal.sym(Maybe<&2, Nt.Wd>, w, v, e2) : Eq(Nt.Res.fix(c, _, f, u => k), Nt.Res.fix(c, v, g, u => l))
  Cl.fix(c, v, f, g, k, l, h, m)

def quiet(n: Nat, c: Nt.Ins, +as: Adrs(), +fs: Funs(), +hs: Adrs(), +all: Stills(hs, fs), +ls: Words(), +s: Nt.State, +h: Yes(still(c, hs))) -> Eq(Ck.Ins.run(La.Frames.only(as), n, c, ls, s, fs), Nt.Ins.run(n, c, ls, s, fs)):
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      q.word(Ck.State.exp(La.Frames.only(as), s, e, ls), Nt.State.exp(s, e, ls), state.exp(as, s, e, ls), w => Ck.Ins.run(La.Frames.only(as), n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s, fs), +w => quiet(n0, d, as, fs, hs, all, Nt.Wds.snoc(ls, w), s, h))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      +no = K.and.l(Bool.not(Mk.is_frame(t)), still(d, hs), h)
      q.words(Ck.State.exps(La.Frames.only(as), s, es, ls), Nt.State.exps(s, es, ls), state.exps(as, s, es, ls), ws => Nt.Res.made(Ck.State.cell(La.Frames.only(as), s, t, ws), w => s2 => Ck.Ins.run(La.Frames.only(as), n0, d, Nt.Wds.snoc(ls, w), s2, fs)), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), +ws => q.made(Ck.State.cell(La.Frames.only(as), s, t, ws), Nt.State.cell(s, t, ws), cell.still(as, s, t, ws, no), w => s2 => Ck.Ins.run(La.Frames.only(as), n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => quiet(n0, d, as, fs, hs, all, Nt.Wds.snoc(ls, w), s2, K.and.r(Bool.not(Mk.is_frame(t)), still(d, hs), h))))
    case +n0 Nt.Ins.store{+a, +i, +e, +d}:
      q.adr(Nt.Wd.plus(Ck.State.exp(La.Frames.only(as), s, a, ls), i), Nt.Wd.plus(Nt.State.exp(s, a, ls), i), Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nat>, z => Nt.Wd.plus(z, i), Ck.State.exp(La.Frames.only(as), s, a, ls), Nt.State.exp(s, a, ls), state.exp(as, s, a, ls)), b => Nt.Res.word(Ck.State.exp(La.Frames.only(as), s, e, ls), w => Nt.Res.state(Ck.State.store(La.Frames.only(as), s, b, w), s2 => Ck.Ins.run(La.Frames.only(as), n0, d, ls, s2, fs))), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(n0, d, ls, s2, fs))), +b => q.word(Ck.State.exp(La.Frames.only(as), s, e, ls), Nt.State.exp(s, e, ls), state.exp(as, s, e, ls), w => Nt.Res.state(Ck.State.store(La.Frames.only(as), s, b, w), s2 => Ck.Ins.run(La.Frames.only(as), n0, d, ls, s2, fs)), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(n0, d, ls, s2, fs)), +w => q.state(Ck.State.store(La.Frames.only(as), s, b, w), Nt.State.store(s, b, w), state.store(as, s, b, w), s2 => Ck.Ins.run(La.Frames.only(as), n0, d, ls, s2, fs), s2 => Nt.Ins.run(n0, d, ls, s2, fs), +s2 => quiet(n0, d, as, fs, hs, all, ls, s2, h))))
    case +n0 Nt.Ins.set{+i, +e, +d}:
      q.word(Ck.State.exp(La.Frames.only(as), s, e, ls), Nt.State.exp(s, e, ls), state.exp(as, s, e, ls), w => Ck.Ins.run(La.Frames.only(as), n0, d, ls, Nt.State.set(s, i, w), fs), w => Nt.Ins.run(n0, d, ls, Nt.State.set(s, i, w), fs), +w => quiet(n0, d, as, fs, hs, all, ls, Nt.State.set(s, i, w), h))
    case +n0 Nt.Ins.put{+a, +x, +e, +d}:
      K.ff(Eq(Ck.Ins.run(La.Frames.only(as), n0, Nt.Ins.put{a, x, e, d}, ls, s, fs), Nt.Ins.run(n0, Nt.Ins.put{a, x, e, d}, ls, s, fs)), h)
    case +n0 Nt.Ins.grow{+e, +d}:
      q.num(Ck.State.exp(La.Frames.only(as), s, e, ls), Nt.State.exp(s, e, ls), state.exp(as, s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Ck.Ins.run(La.Frames.only(as), n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), +k => q.made(Nt.State.grow(s, k), Nt.State.grow(s, k), {==}, w => s2 => Ck.Ins.run(La.Frames.only(as), n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => quiet(n0, d, as, fs, hs, all, Nt.Wds.snoc(ls, w), s2, h)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      q.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(La.Frames.only(as), s, e, ls)), Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Wd>, z => Nt.Flat.get(Nt.State.flat(s), z), Ck.State.exp(La.Frames.only(as), s, e, ls), Nt.State.exp(s, e, ls), state.exp(as, s, e, ls)), w => Ck.Ins.run(La.Frames.only(as), n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s, fs), +w => quiet(n0, d, as, fs, hs, all, Nt.Wds.snoc(ls, w), s, h))
    case +n0 Nt.Ins.flat_set{+a, +e, +d}:
      q.word(Ck.State.exp(La.Frames.only(as), s, e, ls), Nt.State.exp(s, e, ls), state.exp(as, s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(La.Frames.only(as), s, a, ls), w), s), s2 => Ck.Ins.run(La.Frames.only(as), n0, d, ls, s2, fs)), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Nt.Ins.run(n0, d, ls, s2, fs)), +w => q.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(La.Frames.only(as), s, a, ls), w), s), Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.State>, z => Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), z, w), s), Ck.State.exp(La.Frames.only(as), s, a, ls), Nt.State.exp(s, a, ls), state.exp(as, s, a, ls)), s2 => Ck.Ins.run(La.Frames.only(as), n0, d, ls, s2, fs), s2 => Nt.Ins.run(n0, d, ls, s2, fs), +s2 => quiet(n0, d, as, fs, hs, all, ls, s2, h)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      q.num(Ck.State.exp(La.Frames.only(as), s, e, ls), Nt.State.exp(s, e, ls), state.exp(as, s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Ck.Ins.run(La.Frames.only(as), n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), +k => q.made(Nt.State.flat.grow(s, k), Nt.State.flat.grow(s, k), {==}, w => s2 => Ck.Ins.run(La.Frames.only(as), n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => quiet(n0, d, as, fs, hs, all, Nt.Wds.snoc(ls, w), s2, h)))
    case +n0 Nt.Ins.if{+o, +x, +y, +a, +b}:
      q.test(Ck.State.test(La.Frames.only(as), s, o, x, y, ls), Nt.State.test(s, o, x, y, ls), state.test(as, s, o, x, y, ls), Ck.Ins.run(La.Frames.only(as), n0, a, ls, s, fs), Ck.Ins.run(La.Frames.only(as), n0, b, ls, s, fs), Nt.Ins.run(n0, a, ls, s, fs), Nt.Ins.run(n0, b, ls, s, fs), quiet(n0, a, as, fs, hs, all, ls, s, K.and.l(still(a, hs), still(b, hs), h)), quiet(n0, b, as, fs, hs, all, ls, s, K.and.r(still(a, hs), still(b, hs), h)))
    case 0n Nt.Ins.call{_, _, _}:
      {==}
    case 1n+(+p) Nt.Ins.call{+u, +es, +d}:
      +hu = K.and.l(Ck.Among(hs, u), still(d, hs), h)
      +hd = K.and.r(Ck.Among(hs, u), still(d, hs), h)
      q.words(Ck.State.exps(La.Frames.only(as), s, es, ls), Nt.State.exps(s, es, ls), state.exps(as, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Ck.Ins.run(La.Frames.only(as), p, b, ws, s, fs), w => s2 => Ck.Ins.run(La.Frames.only(as), 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => q.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Ck.Ins.run(La.Frames.only(as), p, b, ws, s, fs), w => s2 => Ck.Ins.run(La.Frames.only(as), 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), +b => eb => q.then(Ck.Ins.run(La.Frames.only(as), p, b, ws, s, fs), Nt.Ins.run(p, b, ws, s, fs), quiet(p, b, as, fs, hs, all, ws, s, helper.code(fs, u, List.length(&2, Nt.Wd, ws), b, hs, all, hu, eb)), w => s2 => Ck.Ins.run(La.Frames.only(as), 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => quiet(1n+p, d, as, fs, hs, all, Nt.Wds.snoc(ls, w), s2, hd))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d}:
      +hu = K.and.l(Ck.Among(hs, u), still(d, hs), h)
      +hd = K.and.r(Ck.Among(hs, u), still(d, hs), h)
      q.fix(Ck.State.test(La.Frames.only(as), s, o, x, y, ls), Nt.State.test(s, o, x, y, ls), state.test(as, s, o, x, y, ls), Ck.State.exp(La.Frames.only(as), s, a, ls), Nt.State.exp(s, a, ls), state.exp(as, s, a, ls), w => Ck.Ins.run(La.Frames.only(as), 0n, d, Nt.Wds.snoc(ls, w), s, fs), w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), Nt.Res.more{}, Nt.Res.more{}, +w => quiet(0n, d, as, fs, hs, all, Nt.Wds.snoc(ls, w), s, hd), {==})
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d}:
      +hu = K.and.l(Ck.Among(hs, u), still(d, hs), h)
      +hd = K.and.r(Ck.Among(hs, u), still(d, hs), h)
      q.fix(Ck.State.test(La.Frames.only(as), s, o, x, y, ls), Nt.State.test(s, o, x, y, ls), state.test(as, s, o, x, y, ls), Ck.State.exp(La.Frames.only(as), s, a, ls), Nt.State.exp(s, a, ls), state.exp(as, s, a, ls), w => Ck.Ins.run(La.Frames.only(as), 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), Nt.Res.words(Ck.State.exps(La.Frames.only(as), s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(La.Frames.only(as), p, b, ws, s, fs), w => s2 => Ck.Ins.run(La.Frames.only(as), 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), +w => quiet(1n+p, d, as, fs, hs, all, Nt.Wds.snoc(ls, w), s, hd), q.words(Ck.State.exps(La.Frames.only(as), s, es, ls), Nt.State.exps(s, es, ls), state.exps(as, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(La.Frames.only(as), p, b, ws, s, fs), w => s2 => Ck.Ins.run(La.Frames.only(as), 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => q.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(La.Frames.only(as), p, b, ws, s, fs), w => s2 => Ck.Ins.run(La.Frames.only(as), 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), +b => eb => q.need(Ck.Ins.run(La.Frames.only(as), p, b, ws, s, fs), Nt.Ins.run(p, b, ws, s, fs), quiet(p, b, as, fs, hs, all, ws, s, helper.code(fs, u, List.length(&2, Nt.Wd, ws), b, hs, all, hu, eb)), w => s2 => Ck.Ins.run(La.Frames.only(as), 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => quiet(1n+p, d, as, fs, hs, all, Nt.Wds.snoc(ls, w), s2, hd)))))
    case 0n Nt.Ins.jump{_, _}:
      {==}
    case 1n+(+p) Nt.Ins.jump{Nt.Fn.rt{+u}, +es}:
      q.words(Ck.State.exps(La.Frames.only(as), s, es, ls), Nt.State.exps(s, es, ls), state.exps(as, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Ck.Ins.run(La.Frames.only(as), p, b, ws, s, fs)), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, s, fs)), +ws => q.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Ck.Ins.run(La.Frames.only(as), p, b, ws, s, fs), b => Nt.Ins.run(p, b, ws, s, fs), +b => eb => quiet(p, b, as, fs, hs, all, ws, s, helper.code(fs, u, List.length(&2, Nt.Wd, ws), b, hs, all, h, eb))))
    case 1n+(+p) Nt.Ins.jump{Nt.Fn.def{+t, +k, +i}, +es}:
      K.ff(Eq(Ck.Ins.run(La.Frames.only(as), 1n+p, Nt.Ins.jump{Nt.Fn.def{t, k, i}, es}, ls, s, fs), Nt.Ins.run(1n+p, Nt.Ins.jump{Nt.Fn.def{t, k, i}, es}, ls, s, fs)), h)
    case 0n Nt.Ins.goto{_, _}:
      {==}
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      K.ff(Eq(Ck.Ins.run(La.Frames.only(as), 1n+p, Nt.Ins.goto{i, es}, ls, s, fs), Nt.Ins.run(1n+p, Nt.Ins.goto{i, es}, ls, s, fs)), h)
    case 0n Nt.Ins.ret{+e}:
      q.word(Ck.State.exp(La.Frames.only(as), s, e, ls), Nt.State.exp(s, e, ls), state.exp(as, s, e, ls), w => Nt.Res.ret{w, s}, w => Nt.Res.ret{w, s}, +w => {==})
    case 1n+_ Nt.Ins.ret{+e}:
      q.word(Ck.State.exp(La.Frames.only(as), s, e, ls), Nt.State.exp(s, e, ls), state.exp(as, s, e, ls), w => Nt.Res.ret{w, s}, w => Nt.Res.ret{w, s}, +w => {==})
    case _ Nt.Ins.trap{}:
      {==}

# The steps, for a noted run
# --------------------------

def one.word(w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -G: Nt.Wd -> Data, +as: Adrs(), h: Lands(Nt.Res.word(w, f), as), next: @+x: Nt.Wd -> Lands(f(x), as) -> G(x)) -> P.In.word(w, G):
  match w:
    case Some{+x}:
      next(x)(h)
    case None{}:
      h

def one.words(w: Maybe<&2, List<&2, Nt.Wd>>, -f: List<&2, Nt.Wd> -> Nt.Res, -G: List<&2, Nt.Wd> -> Data, +as: Adrs(), h: Lands(Nt.Res.words(w, f), as), next: @+x: List<&2, Nt.Wd> -> Lands(f(x), as) -> G(x)) -> P.In.words(w, G):
  match w:
    case Some{+x}:
      next(x)(h)
    case None{}:
      h

def one.state(w: Maybe<&2, Nt.State>, -f: Nt.State -> Nt.Res, -G: Nt.State -> Data, +as: Adrs(), h: Lands(Nt.Res.state(w, f), as), next: @+x: Nt.State -> Lands(f(x), as) -> G(x)) -> P.In.state(w, G):
  match w:
    case Some{+x}:
      next(x)(h)
    case None{}:
      h

def one.place(w: Maybe<&2, Nt.Place>, -f: Nt.Place -> Nt.Res, -G: Nt.Place -> Data, +as: Adrs(), h: Lands(Nt.Res.place(w, f), as), next: @+x: Nt.Place -> Lands(f(x), as) -> G(x)) -> P.In.place(w, G):
  match w:
    case Some{+x}:
      next(x)(h)
    case None{}:
      h

def one.adr(w: Maybe<&2, Nat>, -f: Nat -> Nt.Res, -G: Nat -> Data, +as: Adrs(), h: Lands(Nt.Res.adr(w, f), as), next: @+x: Nat -> Lands(f(x), as) -> G(x)) -> P.In.adr(w, G):
  match w:
    case Some{+x}:
      next(x)(h)
    case None{}:
      h

def one.code(w: Maybe<&2, Nt.Ins>, -f: Nt.Ins -> Nt.Res, -G: Nt.Ins -> Data, +as: Adrs(), h: Lands(Nt.Res.code(w, f), as), next: @+x: Nt.Ins -> Lands(f(x), as) -> G(x)) -> P.In.code(w, G):
  match w:
    case Some{+x}:
      next(x)(h)
    case None{}:
      h

def one.made(r: Nt.Made, -f: Nt.Wd -> Nt.State -> Nt.Res, -G: Nt.Wd -> Nt.State -> Data, +as: Adrs(), h: Lands(Nt.Res.made(r, f), as), next: @+w: Nt.Wd -> @+s: Nt.State -> Lands(f(w)(s), as) -> G(w)(s)) -> P.In.made(r, G):
  match r:
    case Nt.Made{+w, +s}:
      next(w)(s)(h)
    case Nt.Made.wrong{}:
      h

def one.then(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -G: Nt.Wd -> Nt.State -> Data, +as: Adrs(), h: Lands(Nt.Res.then(r, f), as), next: @+w: Nt.Wd -> @+s: Nt.State -> Lands(f(w)(s), as) -> G(w)(s)) -> P.In.then(r, G):
  match r:
    case Nt.Res.ret{+w, +s}:
      next(w)(s)(h)
    case Nt.Res.trap{}:
      h
    case Nt.Res.wrong{}:
      h
    case Nt.Res.more{}:
      h

def one.need.if(b: Maybe<&2, Bool>, +w: Nt.Wd, +s: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, -G: Nt.Wd -> Nt.State -> Data, +as: Adrs(), +e: {Nt.Test.run(Nt.Test.none{}, w, w) == b : Maybe<&2, Bool>}, h: Lands(Leg.need.if(b, w, s, f), as), next: @+w: Nt.Wd -> @+s: Nt.State -> Lands(f(w)(s), as) -> G(w)(s)) -> P.In.need(Nt.Res.ret{w, s}, G):
  match b:
    case Some{True{}}:
      Empty.absurd(P.In.need(Nt.Res.ret{w, s}, G), h)
    case Some{False{}}:
      (w, (s, ({==}, (e, next(w)(s)(h)))))
    case None{}:
      Empty.absurd(P.In.need(Nt.Res.ret{w, s}, G), h)

def one.need(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -G: Nt.Wd -> Nt.State -> Data, +as: Adrs(), h: Lands(Leg.need(r, f), as), next: @+w: Nt.Wd -> @+s: Nt.State -> Lands(f(w)(s), as) -> G(w)(s)) -> P.In.need(r, G):
  match r:
    case Nt.Res.ret{+w, +s}:
      one.need.if(Nt.Test.run(Nt.Test.none{}, w, w), w, s, f, G, as, {==}, h, next)
    case Nt.Res.trap{}:
      Empty.absurd(P.In.need(Nt.Res.trap{}, G), h)
    case Nt.Res.wrong{}:
      Empty.absurd(P.In.need(Nt.Res.wrong{}, G), h)
    case Nt.Res.more{}:
      Empty.absurd(P.In.need(Nt.Res.more{}, G), h)

def one.if(b: Maybe<&2, Bool>, -f: Unit -> Nt.Res, -k: Unit -> Nt.Res, -F: Unit -> Data, -G: Unit -> Data, +as: Adrs(), h: Lands(Nt.Res.if(b, f, k), as), yes: Lands(f(Unit{}), as) -> F(Unit{}), no: Lands(k(Unit{}), as) -> G(Unit{})) -> P.In.if(b, F, G):
  match b:
    case Some{True{}}:
      yes(h)
    case Some{False{}}:
      no(h)
    case None{}:
      h

def one.fix(b: Maybe<&2, Bool>, w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -k: Unit -> Nt.Res, -F: Nt.Wd -> Data, -G: Unit -> Data, +as: Adrs(), h: Lands(Nt.Res.fix(b, w, f, k), as), yes: @+x: Nt.Wd -> Lands(f(x), as) -> F(x), no: Lands(k(Unit{}), as) -> G(Unit{})) -> P.In.fix(b, w, F, G):
  match b:
    case Some{True{}}:
      one.word(w, f, F, as, h, yes)
    case Some{False{}}:
      no(h)
    case None{}:
      h

def one.num(w: Maybe<&2, Nt.Wd>, -f: Nat -> Nt.Res, -G: Nat -> Data, +as: Adrs(), h: Lands(Nt.Res.num(w, f), as), next: @+x: Nat -> Lands(f(x), as) -> G(x)) -> P.In.num(w, G):
  match w:
    case Some{Nt.Wd.num{+x}}:
      (x, ({==}, next(x)(h)))
    case Some{Nt.Wd.ptr{+x0, +x1, +x2, +x3}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.ptr{x0, x1, x2, x3}}, G), h)
    case Some{Nt.Wd.ctor{+x0}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.ctor{x0}}, G), h)
    case Some{Nt.Wd.odd{+x0}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.odd{x0}}, G), h)
    case Some{Nt.Wd.lab{+x0}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.lab{x0}}, G), h)
    case Some{Nt.Wd.rfl{}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.rfl{}}, G), h)
    case Some{Nt.Wd.opq{}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.opq{}}, G), h)
    case Some{Nt.Wd.nil{}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.nil{}}, G), h)
    case Some{Nt.Wd.nat{+x0}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.nat{x0}}, G), h)
    case Some{Nt.Wd.word{+x0, +x1}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.word{x0, x1}}, G), h)
    case Some{Nt.Wd.u32{+x0}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.u32{x0}}, G), h)
    case Some{Nt.Wd.fun{+x0}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.fun{x0}}, G), h)
    case Some{Nt.Wd.exp{+x0}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.exp{x0}}, G), h)
    case Some{Nt.Wd.none{}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.none{}}, G), h)
    case Some{Nt.Wd.hdr{+x0, +x1}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.hdr{x0, x1}}, G), h)
    case Some{Nt.Wd.fwd{+x0}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.fwd{x0}}, G), h)
    case Some{Nt.Wd.adr{+x0}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.adr{x0}}, G), h)
    case Some{Nt.Wd.arr{+x0, +x1, +x2, +x3}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.arr{x0, x1, x2, x3}}, G), h)
    case Some{Nt.Wd.flat{+x0, +x1}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.flat{x0, x1}}, G), h)
    case Some{Nt.Wd.slot{+x0, +x1}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.slot{x0, x1}}, G), h)
    case Some{Nt.Wd.raw{+x0}}:
      Empty.absurd(P.In.num(Some{Nt.Wd.raw{x0}}, G), h)
    case None{}:
      Empty.absurd(P.In.num(None{}, G), h)

def one.byte.n(n: Nat, +b: Word(n), -f: Word(8n) -> Nt.Res, -G: Word(8n) -> Data, +as: Adrs(), h: Lands(Nt.Res.byte(Some{Nt.Wd.word{n, b}}, f), as), next: @+x: Word(8n) -> Lands(f(x), as) -> G(x)) -> P.In.byte(Some{Nt.Wd.word{n, b}}, G):
  match n b:
    case 0n +b0:
      Empty.absurd(P.In.byte(Some{Nt.Wd.word{0n, b0}}, G), h)
    case 1n +b0:
      Empty.absurd(P.In.byte(Some{Nt.Wd.word{1n, b0}}, G), h)
    case 2n +b0:
      Empty.absurd(P.In.byte(Some{Nt.Wd.word{2n, b0}}, G), h)
    case 3n +b0:
      Empty.absurd(P.In.byte(Some{Nt.Wd.word{3n, b0}}, G), h)
    case 4n +b0:
      Empty.absurd(P.In.byte(Some{Nt.Wd.word{4n, b0}}, G), h)
    case 5n +b0:
      Empty.absurd(P.In.byte(Some{Nt.Wd.word{5n, b0}}, G), h)
    case 6n +b0:
      Empty.absurd(P.In.byte(Some{Nt.Wd.word{6n, b0}}, G), h)
    case 7n +b0:
      Empty.absurd(P.In.byte(Some{Nt.Wd.word{7n, b0}}, G), h)
    case 8n +b0:
      (b0, ({==}, next(b0)(h)))
    case 9n+(+n0) +b0:
      Empty.absurd(P.In.byte(Some{Nt.Wd.word{9n+n0, b0}}, G), h)

def one.byte(w: Maybe<&2, Nt.Wd>, -f: Word(8n) -> Nt.Res, -G: Word(8n) -> Data, +as: Adrs(), h: Lands(Nt.Res.byte(w, f), as), next: @+x: Word(8n) -> Lands(f(x), as) -> G(x)) -> P.In.byte(w, G):
  match w:
    case Some{Nt.Wd.word{+n, +b}}:
      one.byte.n(n, b, f, G, as, h, next)
    case Some{Nt.Wd.ptr{+x0, +x1, +x2, +x3}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.ptr{x0, x1, x2, x3}}, G), h)
    case Some{Nt.Wd.ctor{+x0}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.ctor{x0}}, G), h)
    case Some{Nt.Wd.odd{+x0}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.odd{x0}}, G), h)
    case Some{Nt.Wd.lab{+x0}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.lab{x0}}, G), h)
    case Some{Nt.Wd.rfl{}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.rfl{}}, G), h)
    case Some{Nt.Wd.opq{}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.opq{}}, G), h)
    case Some{Nt.Wd.nil{}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.nil{}}, G), h)
    case Some{Nt.Wd.nat{+x0}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.nat{x0}}, G), h)
    case Some{Nt.Wd.u32{+x0}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.u32{x0}}, G), h)
    case Some{Nt.Wd.fun{+x0}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.fun{x0}}, G), h)
    case Some{Nt.Wd.exp{+x0}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.exp{x0}}, G), h)
    case Some{Nt.Wd.none{}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.none{}}, G), h)
    case Some{Nt.Wd.hdr{+x0, +x1}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.hdr{x0, x1}}, G), h)
    case Some{Nt.Wd.fwd{+x0}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.fwd{x0}}, G), h)
    case Some{Nt.Wd.adr{+x0}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.adr{x0}}, G), h)
    case Some{Nt.Wd.num{+x0}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.num{x0}}, G), h)
    case Some{Nt.Wd.arr{+x0, +x1, +x2, +x3}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.arr{x0, x1, x2, x3}}, G), h)
    case Some{Nt.Wd.flat{+x0, +x1}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.flat{x0, x1}}, G), h)
    case Some{Nt.Wd.slot{+x0, +x1}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.slot{x0, x1}}, G), h)
    case Some{Nt.Wd.raw{+x0}}:
      Empty.absurd(P.In.byte(Some{Nt.Wd.raw{x0}}, G), h)
    case None{}:
      Empty.absurd(P.In.byte(None{}, G), h)

def r.word.of(+as: Adrs(), +fs: Funs(), w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -g: Nt.Wd -> Nt.Res, h: P.In.word(w, x => Lands(g(x), as)), next: @+x: Nt.Wd -> Lands(g(x), as) -> Eq(f(x), Hopd(g(x), fs))) -> Eq(Nt.Res.word(w, f), Hopd(Nt.Res.word(w, g), fs)):
  match w:
    case Some{+x}:
      next(x)(h)
    case None{}:
      {==}

def r.word(+as: Adrs(), +fs: Funs(), -w: Maybe<&2, Nt.Wd>, +v: Maybe<&2, Nt.Wd>, e: {w == v : Maybe<&2, Nt.Wd>}, -f: Nt.Wd -> Nt.Res, -g: Nt.Wd -> Nt.Res, h: Lands(Nt.Res.word(v, g), as), next: @+x: Nt.Wd -> Lands(g(x), as) -> Eq(f(x), Hopd(g(x), fs))) -> Eq(Nt.Res.word(w, f), Hopd(Nt.Res.word(v, g), fs)):
  %Equal.sym(Maybe<&2, Nt.Wd>, w, v, e) : Eq(Nt.Res.word(_, f), Hopd(Nt.Res.word(v, g), fs))
  r.word.of(as, fs, v, f, g, one.word(v, g, x => Lands(g(x), as), as, h, +x => k => k), next)

def r.words.of(+as: Adrs(), +fs: Funs(), w: Maybe<&2, List<&2, Nt.Wd>>, -f: List<&2, Nt.Wd> -> Nt.Res, -g: List<&2, Nt.Wd> -> Nt.Res, h: P.In.words(w, x => Lands(g(x), as)), next: @+x: List<&2, Nt.Wd> -> Lands(g(x), as) -> Eq(f(x), Hopd(g(x), fs))) -> Eq(Nt.Res.words(w, f), Hopd(Nt.Res.words(w, g), fs)):
  match w:
    case Some{+x}:
      next(x)(h)
    case None{}:
      {==}

def r.words(+as: Adrs(), +fs: Funs(), -w: Maybe<&2, List<&2, Nt.Wd>>, +v: Maybe<&2, List<&2, Nt.Wd>>, e: {w == v : Maybe<&2, List<&2, Nt.Wd>>}, -f: List<&2, Nt.Wd> -> Nt.Res, -g: List<&2, Nt.Wd> -> Nt.Res, h: Lands(Nt.Res.words(v, g), as), next: @+x: List<&2, Nt.Wd> -> Lands(g(x), as) -> Eq(f(x), Hopd(g(x), fs))) -> Eq(Nt.Res.words(w, f), Hopd(Nt.Res.words(v, g), fs)):
  %Equal.sym(Maybe<&2, List<&2, Nt.Wd>>, w, v, e) : Eq(Nt.Res.words(_, f), Hopd(Nt.Res.words(v, g), fs))
  r.words.of(as, fs, v, f, g, one.words(v, g, x => Lands(g(x), as), as, h, +x => k => k), next)

def r.state.of(+as: Adrs(), +fs: Funs(), w: Maybe<&2, Nt.State>, -f: Nt.State -> Nt.Res, -g: Nt.State -> Nt.Res, h: P.In.state(w, x => Lands(g(x), as)), next: @+x: Nt.State -> Lands(g(x), as) -> Eq(f(x), Hopd(g(x), fs))) -> Eq(Nt.Res.state(w, f), Hopd(Nt.Res.state(w, g), fs)):
  match w:
    case Some{+x}:
      next(x)(h)
    case None{}:
      {==}

def r.state(+as: Adrs(), +fs: Funs(), -w: Maybe<&2, Nt.State>, +v: Maybe<&2, Nt.State>, e: {w == v : Maybe<&2, Nt.State>}, -f: Nt.State -> Nt.Res, -g: Nt.State -> Nt.Res, h: Lands(Nt.Res.state(v, g), as), next: @+x: Nt.State -> Lands(g(x), as) -> Eq(f(x), Hopd(g(x), fs))) -> Eq(Nt.Res.state(w, f), Hopd(Nt.Res.state(v, g), fs)):
  %Equal.sym(Maybe<&2, Nt.State>, w, v, e) : Eq(Nt.Res.state(_, f), Hopd(Nt.Res.state(v, g), fs))
  r.state.of(as, fs, v, f, g, one.state(v, g, x => Lands(g(x), as), as, h, +x => k => k), next)

def r.place.of(+as: Adrs(), +fs: Funs(), w: Maybe<&2, Nt.Place>, -f: Nt.Place -> Nt.Res, -g: Nt.Place -> Nt.Res, h: P.In.place(w, x => Lands(g(x), as)), next: @+x: Nt.Place -> Lands(g(x), as) -> Eq(f(x), Hopd(g(x), fs))) -> Eq(Nt.Res.place(w, f), Hopd(Nt.Res.place(w, g), fs)):
  match w:
    case Some{+x}:
      next(x)(h)
    case None{}:
      {==}

def r.place(+as: Adrs(), +fs: Funs(), -w: Maybe<&2, Nt.Place>, +v: Maybe<&2, Nt.Place>, e: {w == v : Maybe<&2, Nt.Place>}, -f: Nt.Place -> Nt.Res, -g: Nt.Place -> Nt.Res, h: Lands(Nt.Res.place(v, g), as), next: @+x: Nt.Place -> Lands(g(x), as) -> Eq(f(x), Hopd(g(x), fs))) -> Eq(Nt.Res.place(w, f), Hopd(Nt.Res.place(v, g), fs)):
  %Equal.sym(Maybe<&2, Nt.Place>, w, v, e) : Eq(Nt.Res.place(_, f), Hopd(Nt.Res.place(v, g), fs))
  r.place.of(as, fs, v, f, g, one.place(v, g, x => Lands(g(x), as), as, h, +x => k => k), next)

def r.adr.of(+as: Adrs(), +fs: Funs(), w: Maybe<&2, Nat>, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, h: P.In.adr(w, x => Lands(g(x), as)), next: @+x: Nat -> Lands(g(x), as) -> Eq(f(x), Hopd(g(x), fs))) -> Eq(Nt.Res.adr(w, f), Hopd(Nt.Res.adr(w, g), fs)):
  match w:
    case Some{+x}:
      next(x)(h)
    case None{}:
      {==}

def r.adr(+as: Adrs(), +fs: Funs(), -w: Maybe<&2, Nat>, +v: Maybe<&2, Nat>, e: {w == v : Maybe<&2, Nat>}, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, h: Lands(Nt.Res.adr(v, g), as), next: @+x: Nat -> Lands(g(x), as) -> Eq(f(x), Hopd(g(x), fs))) -> Eq(Nt.Res.adr(w, f), Hopd(Nt.Res.adr(v, g), fs)):
  %Equal.sym(Maybe<&2, Nat>, w, v, e) : Eq(Nt.Res.adr(_, f), Hopd(Nt.Res.adr(v, g), fs))
  r.adr.of(as, fs, v, f, g, one.adr(v, g, x => Lands(g(x), as), as, h, +x => k => k), next)

def r.num.of(+as: Adrs(), +fs: Funs(), +w: Maybe<&2, Nt.Wd>, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, h: P.In.num(w, x => Lands(g(x), as)), next: @+x: Nat -> Lands(g(x), as) -> Eq(f(x), Hopd(g(x), fs))) -> Eq(Nt.Res.num(w, f), Hopd(Nt.Res.num(w, g), fs)):
  (+n, (+e, k)) = h
  %Equal.sym(Maybe<&2, Nt.Wd>, w, Some{Nt.Wd.num{n}}, e) : Eq(Nt.Res.num(_, f), Hopd(Nt.Res.num(_, g), fs))
  next(n)(k)

def r.num(+as: Adrs(), +fs: Funs(), -w: Maybe<&2, Nt.Wd>, +v: Maybe<&2, Nt.Wd>, e: {w == v : Maybe<&2, Nt.Wd>}, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, h: Lands(Nt.Res.num(v, g), as), next: @+x: Nat -> Lands(g(x), as) -> Eq(f(x), Hopd(g(x), fs))) -> Eq(Nt.Res.num(w, f), Hopd(Nt.Res.num(v, g), fs)):
  %Equal.sym(Maybe<&2, Nt.Wd>, w, v, e) : Eq(Nt.Res.num(_, f), Hopd(Nt.Res.num(v, g), fs))
  r.num.of(as, fs, v, f, g, one.num(v, g, x => Lands(g(x), as), as, h, +x => k => k), next)

def r.byte.of(+as: Adrs(), +fs: Funs(), +w: Maybe<&2, Nt.Wd>, -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Nt.Res, h: P.In.byte(w, x => Lands(g(x), as)), next: @+x: Word(8n) -> Lands(g(x), as) -> Eq(f(x), Hopd(g(x), fs))) -> Eq(Nt.Res.byte(w, f), Hopd(Nt.Res.byte(w, g), fs)):
  (+b, (+e, k)) = h
  %Equal.sym(Maybe<&2, Nt.Wd>, w, Some{Nt.Wd.word{8n, b}}, e) : Eq(Nt.Res.byte(_, f), Hopd(Nt.Res.byte(_, g), fs))
  next(b)(k)

def r.byte(+as: Adrs(), +fs: Funs(), -w: Maybe<&2, Nt.Wd>, +v: Maybe<&2, Nt.Wd>, e: {w == v : Maybe<&2, Nt.Wd>}, -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Nt.Res, h: Lands(Nt.Res.byte(v, g), as), next: @+x: Word(8n) -> Lands(g(x), as) -> Eq(f(x), Hopd(g(x), fs))) -> Eq(Nt.Res.byte(w, f), Hopd(Nt.Res.byte(v, g), fs)):
  %Equal.sym(Maybe<&2, Nt.Wd>, w, v, e) : Eq(Nt.Res.byte(_, f), Hopd(Nt.Res.byte(v, g), fs))
  r.byte.of(as, fs, v, f, g, one.byte(v, g, x => Lands(g(x), as), as, h, +x => k => k), next)

def r.made.one(+as: Adrs(), +fs: Funs(), r: Nt.Made, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, h: Lands(Nt.Res.made(r, g), as), next: @+w: Nt.Wd -> @+s: Nt.State -> Lands(g(w)(s), as) -> Eq(f(w)(s), Hopd(g(w)(s), fs))) -> Eq(Nt.Res.made(r, f), Hopd(Nt.Res.made(r, g), fs)):
  match r:
    case Nt.Made{+w, +s}:
      next(w)(s)(h)
    case Nt.Made.wrong{}:
      {==}

def r.made(+as: Adrs(), +fs: Funs(), -q: Nt.Made, +r: Nt.Made, e: {q == r : Nt.Made}, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, h: Lands(Nt.Res.made(r, g), as), next: @+w: Nt.Wd -> @+s: Nt.State -> Lands(g(w)(s), as) -> Eq(f(w)(s), Hopd(g(w)(s), fs))) -> Eq(Nt.Res.made(q, f), Hopd(Nt.Res.made(r, g), fs)):
  %Equal.sym(Nt.Made, q, r, e) : Eq(Nt.Res.made(_, f), Hopd(Nt.Res.made(r, g), fs))
  r.made.one(as, fs, r, f, g, h, next)

def r.then.one(+as: Adrs(), +fs: Funs(), r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, h: Lands(Nt.Res.then(r, g), as), next: @+w: Nt.Wd -> @+s: Nt.State -> Lands(g(w)(s), as) -> Eq(f(w)(s), Hopd(g(w)(s), fs))) -> Eq(Nt.Res.then(r, f), Hopd(Nt.Res.then(r, g), fs)):
  match r:
    case Nt.Res.ret{+w, +s}:
      next(w)(s)(h)
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      {==}

def r.then(+as: Adrs(), +fs: Funs(), -q: Nt.Res, +r: Nt.Res, e: {q == r : Nt.Res}, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, h: Lands(Nt.Res.then(r, g), as), next: @+w: Nt.Wd -> @+s: Nt.State -> Lands(g(w)(s), as) -> Eq(f(w)(s), Hopd(g(w)(s), fs))) -> Eq(Nt.Res.then(q, f), Hopd(Nt.Res.then(r, g), fs)):
  %Equal.sym(Nt.Res, q, r, e) : Eq(Nt.Res.then(_, f), Hopd(Nt.Res.then(r, g), fs))
  r.then.one(as, fs, r, f, g, h, next)

def r.need.if(+as: Adrs(), +fs: Funs(), b: Maybe<&2, Bool>, +w: Nt.Wd, +s: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, h: Lands(Leg.need.if(b, w, s, g), as), next: Lands(g(w)(s), as) -> Eq(f(w)(s), Hopd(g(w)(s), fs))) -> Eq(Ho.need.if(b, w, s, f), Hopd(Leg.need.if(b, w, s, g), fs)):
  match b:
    case Some{True{}}:
      Empty.absurd(Eq(Ho.done(Nt.Status.none(), s), Hopd(Leg.done(Nt.Status.none(), s), fs)), h)
    case Some{False{}}:
      next(h)
    case None{}:
      {==}

def r.need.one(+as: Adrs(), +fs: Funs(), r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, h: Lands(Leg.need(r, g), as), next: @+w: Nt.Wd -> @+s: Nt.State -> Lands(g(w)(s), as) -> Eq(f(w)(s), Hopd(g(w)(s), fs))) -> Eq(Ho.need(r, f), Hopd(Leg.need(r, g), fs)):
  match r:
    case Nt.Res.ret{+w, +s}:
      r.need.if(as, fs, Nt.Test.run(Nt.Test.none{}, w, w), w, s, f, g, h, next(w)(s))
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      {==}

def r.need(+as: Adrs(), +fs: Funs(), -q: Nt.Res, +r: Nt.Res, e: {q == r : Nt.Res}, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, h: Lands(Leg.need(r, g), as), next: @+w: Nt.Wd -> @+s: Nt.State -> Lands(g(w)(s), as) -> Eq(f(w)(s), Hopd(g(w)(s), fs))) -> Eq(Ho.need(q, f), Hopd(Leg.need(r, g), fs)):
  %Equal.sym(Nt.Res, q, r, e) : Eq(Ho.need(_, f), Hopd(Leg.need(r, g), fs))
  r.need.one(as, fs, r, f, g, h, next)

def r.code(+as: Adrs(), +fs: Funs(), m: Maybe<&2, Nt.Ins>, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, h: Lands(Nt.Res.code(m, g), as), next: @+b: Nt.Ins -> @+e: {m == Some{b} : Maybe<&2, Nt.Ins>} -> Lands(g(b), as) -> Eq(f(b), Hopd(g(b), fs))) -> Eq(Nt.Res.code(m, f), Hopd(Nt.Res.code(m, g), fs)):
  match m:
    case Some{+b}:
      next(b)({==})(h)
    case None{}:
      {==}

def r.test.one(+as: Adrs(), +fs: Funs(), b: Maybe<&2, Bool>, -f: Unit -> Nt.Res, -f2: Unit -> Nt.Res, -g: Unit -> Nt.Res, -g2: Unit -> Nt.Res, h: Lands(Nt.Res.if(b, g, g2), as), yes: Lands(g(Unit{}), as) -> Eq(f(Unit{}), Hopd(g(Unit{}), fs)), no: Lands(g2(Unit{}), as) -> Eq(f2(Unit{}), Hopd(g2(Unit{}), fs))) ->
  Eq(Nt.Res.if(b, f, f2), Hopd(Nt.Res.if(b, g, g2), fs)):
  match b:
    case Some{True{}}:
      yes(h)
    case Some{False{}}:
      no(h)
    case None{}:
      {==}

def r.test(+as: Adrs(), +fs: Funs(), -w: Maybe<&2, Bool>, +v: Maybe<&2, Bool>, e: {w == v : Maybe<&2, Bool>}, -f: Unit -> Nt.Res, -f2: Unit -> Nt.Res, -g: Unit -> Nt.Res, -g2: Unit -> Nt.Res, h: Lands(Nt.Res.if(v, g, g2), as), yes: Lands(g(Unit{}), as) -> Eq(f(Unit{}), Hopd(g(Unit{}), fs)), no: Lands(g2(Unit{}), as) -> Eq(f2(Unit{}), Hopd(g2(Unit{}), fs))) ->
  Eq(Nt.Res.if(w, f, f2), Hopd(Nt.Res.if(v, g, g2), fs)):
  %Equal.sym(Maybe<&2, Bool>, w, v, e) : Eq(Nt.Res.if(_, f, f2), Hopd(Nt.Res.if(v, g, g2), fs))
  r.test.one(as, fs, v, f, f2, g, g2, h, yes, no)

def r.fix.one(+as: Adrs(), +fs: Funs(), b: Maybe<&2, Bool>, w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -g: Nt.Wd -> Nt.Res, -k: Unit -> Nt.Res, -l: Unit -> Nt.Res, h: Lands(Nt.Res.fix(b, w, g, l), as), yes: @+x: Nt.Wd -> Lands(g(x), as) -> Eq(f(x), Hopd(g(x), fs)), no: Lands(l(Unit{}), as) -> Eq(k(Unit{}), Hopd(l(Unit{}), fs))) ->
  Eq(Nt.Res.fix(b, w, f, k), Hopd(Nt.Res.fix(b, w, g, l), fs)):
  match b w:
    case Some{True{}} Some{+x}:
      yes(x)(h)
    case Some{True{}} None{}:
      {==}
    case Some{False{}} _:
      no(h)
    case None{} _:
      {==}

def r.fix(+as: Adrs(), +fs: Funs(), -b: Maybe<&2, Bool>, +c: Maybe<&2, Bool>, e: {b == c : Maybe<&2, Bool>}, -w: Maybe<&2, Nt.Wd>, +v: Maybe<&2, Nt.Wd>, e2: {w == v : Maybe<&2, Nt.Wd>}, -f: Nt.Wd -> Nt.Res, -g: Nt.Wd -> Nt.Res, -k: Unit -> Nt.Res, -l: Unit -> Nt.Res, h: Lands(Nt.Res.fix(c, v, g, l), as), yes: @+x: Nt.Wd -> Lands(g(x), as) -> Eq(f(x), Hopd(g(x), fs)), no: Lands(l(Unit{}), as) -> Eq(k(Unit{}), Hopd(l(Unit{}), fs))) ->
  Eq(Nt.Res.fix(b, w, f, k), Hopd(Nt.Res.fix(c, v, g, l), fs)):
  %Equal.sym(Maybe<&2, Bool>, b, c, e) : Eq(Nt.Res.fix(_, w, f, k), Hopd(Nt.Res.fix(c, v, g, l), fs))
  %Equal.sym(Maybe<&2, Nt.Wd>, w, v, e2) : Eq(Nt.Res.fix(c, _, f, k), Hopd(Nt.Res.fix(c, v, g, l), fs))
  r.fix.one(as, fs, c, v, f, g, k, l, h, yes, no)

def r.guard.if(+as: Adrs(), +fs: Funs(), b: Bool, +u: Nat, +e: {Ck.Among(Lg.Helpers(), u) == b : Bool}, -a: Nt.Res, +r: Nt.Res, h: Lands(Bool.pick(Nt.Res, b, r, Lg.Mark(r)), as), next: @+hu: Yes(Ck.Among(Lg.Helpers(), u)) -> Lands(r, as) -> Eq(a, Hopd(r, fs))) -> Eq(a, Hopd(Bool.pick(Nt.Res, b, r, Lg.Mark(r)), fs)):
  match b:
    case True{}:
      next(e)(h)
    case False{}:
      mark.no(Eq(a, Hopd(Lg.Mark(r), fs)), r, as, h)

def r.guard(+as: Adrs(), +fs: Funs(), +u: Nat, -a: Nt.Res, +r: Nt.Res, h: Lands(Lg.Guard(u, r), as), next: @+hu: Yes(Ck.Among(Lg.Helpers(), u)) -> Lands(r, as) -> Eq(a, Hopd(r, fs))) -> Eq(a, Hopd(Lg.Guard(u, r), fs)):
  r.guard.if(as, fs, Ck.Among(Lg.Helpers(), u), u, {==}, a, r, h, next)

def r.cell.log(+as: Adrs(), +fs: Funs(), t: Nt.Cell, +w: Nt.Wd, -a: Nt.Res, +r: Nt.Res, h: Lands(Lg.Log(t, w, r), as), next: Lands(r, as) -> Eq(a, Hopd(r, fs))) -> Eq(a, Hopd(Lg.Log(t, w, r), fs)):
  match t:
    case Nt.Cell.frame{}:
      %Equal.sym(Nt.Res, Hopd(Lg.Note(r, Ck.Adr(w, 0n)), fs), Hopd(r, fs), Equal.cong(Nt.Res, Nt.Res, z => Hop(z, fs), Lg.Strip(Lg.Note(r, Ck.Adr(w, 0n))), Lg.Strip(r), Lg.strip.note(r, Ck.Adr(w, 0n)))) : Eq(a, _)
      next(note.rest(r, Ck.Adr(w, 0n), as, h))
    case Nt.Cell.ctor{_, _}:
      next(h)
    case Nt.Cell.pair{_}:
      next(h)
    case Nt.Cell.con{}:
      next(h)
    case Nt.Cell.fun{}:
      next(h)
    case Nt.Cell.exp{}:
      next(h)

def r.cell.go(+as: Adrs(), +fs: Funs(), +s: Nt.State, +t: Nt.Cell, +ws: Words(), -f: Nt.Wd -> Nt.State -> Nt.Res, +w: Nt.Wd, +s2: Nt.State, +r: Nt.Res, +e: {Nt.State.cell(s, t, ws) == Nt.Made{w, s2} : Nt.Made}, +h: Lands(Lg.Log(t, w, r), as), next: Lands(r, as) -> Eq(f(w)(s2), Hopd(r, fs))) -> Eq(Nt.Res.made(Ck.State.cell(La.Frames.only(as), s, t, ws), f), Hopd(Lg.Log(t, w, r), fs)):
  %Equal.sym(Nt.Made, Ck.State.cell(La.Frames.only(as), s, t, ws), Nt.Made{w, s2}, cell.rule(as, s, t, ws, w, s2, e, fork.yes(as, t, w, r, h))) : Eq(Nt.Res.made(_, f), Hopd(Lg.Log(t, w, r), fs))
  r.cell.log(as, fs, t, w, f(w)(s2), r, h, next)

def r.cell.made(+as: Adrs(), +fs: Funs(), m: Nt.Made, +s: Nt.State, +t: Nt.Cell, +ws: Words(), -f: Nt.Wd -> Nt.State -> Nt.Res, g: Nt.Wd -> Nt.State -> Nt.Res, +e: {Nt.State.cell(s, t, ws) == m : Nt.Made}, +h: Lands(Nt.Res.made(m, +w => s2 => Lg.Log(t, w, g(w)(s2))), as), next: @+w: Nt.Wd -> @+s: Nt.State -> Lands(g(w)(s), as) -> Eq(f(w)(s), Hopd(g(w)(s), fs))) ->
  Eq(Nt.Res.made(Ck.State.cell(La.Frames.only(as), s, t, ws), f), Hopd(Nt.Res.made(m, +w => s2 => Lg.Log(t, w, g(w)(s2))), fs)):
  match m:
    case Nt.Made{+w, +s2}:
      r.cell.go(as, fs, s, t, ws, f, w, s2, g(w)(s2), e, h, next(w)(s2))
    case Nt.Made.wrong{}:
      %Equal.sym(Nt.Made, Ck.State.cell(La.Frames.only(as), s, t, ws), Nt.Made.wrong{}, cell.wrong(as, s, t, ws, e)) : Eq(Nt.Res.made(_, f), Nt.Res.wrong{})
      {==}

def r.cell(+as: Adrs(), +fs: Funs(), +s: Nt.State, +t: Nt.Cell, +ws: Words(), -f: Nt.Wd -> Nt.State -> Nt.Res, g: Nt.Wd -> Nt.State -> Nt.Res, h: Lands(Nt.Res.made(Nt.State.cell(s, t, ws), +w => s2 => Lg.Log(t, w, g(w)(s2))), as), next: @+w: Nt.Wd -> @+s: Nt.State -> Lands(g(w)(s), as) -> Eq(f(w)(s), Hopd(g(w)(s), fs))) -> Eq(Nt.Res.made(Ck.State.cell(La.Frames.only(as), s, t, ws), f), Hopd(Nt.Res.made(Nt.State.cell(s, t, ws), +w => s2 => Lg.Log(t, w, g(w)(s2))), fs)):
  r.cell.made(as, fs, Nt.State.cell(s, t, ws), s, t, ws, f, g, {==}, h, next)

# this rule asks about no mark
def named.goto(m: Maybe<&2, Nt.Fn>, +as: Adrs(), +fs: Funs(), +n: Nat, +p: Nat, +ws: Words(), +s: Nt.State) -> {Nt.Res.goto(Ck.Plain.named(La.Frames.only(as), fs, m), n, _ => Ho.tail(p, Ho.Name(m), ws, s)) == Nt.Res.goto(Nt.Fun.named(fs, m), n, _ => Ho.tail(p, Ho.Name(m), ws, s)) : Nt.Res}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      {==}

# FACT
def ruled(n: Nat, c: Nt.Ins, +as: Adrs(), +fs: Funs(), +all: Stills(Lg.Helpers(), fs), +ls: Words(), +s: Nt.State, h: Lands(Lg.run(n, c, ls, s, fs), as)) -> Eq(Hc.run(La.Frames.only(as), n, c, ls, s, fs), Hopd(Lg.run(n, c, ls, s, fs), fs)):
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      r.word(as, fs, Ck.State.exp(La.Frames.only(as), s, e, ls), Nt.State.exp(s, e, ls), state.exp(as, s, e, ls), w => Hc.run(La.Frames.only(as), n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Lg.run(n0, d, Nt.Wds.snoc(ls, w), s, fs), h, +w => h0 => ruled(n0, d, as, fs, all, Nt.Wds.snoc(ls, w), s, h0))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      r.words(as, fs, Ck.State.exps(La.Frames.only(as), s, es, ls), Nt.State.exps(s, es, ls), state.exps(as, s, es, ls), ws => Nt.Res.made(Ck.State.cell(La.Frames.only(as), s, t, ws), w => s2 => Hc.run(La.Frames.only(as), n0, d, Nt.Wds.snoc(ls, w), s2, fs)), ws => Nt.Res.made(Nt.State.cell(s, t, ws), +w => s2 => Lg.Log(t, w, Lg.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs))), h, +ws => h0 => r.cell(as, fs, s, t, ws, w => s2 => Hc.run(La.Frames.only(as), n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Lg.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), h0, +w => +s2 => h00 => ruled(n0, d, as, fs, all, Nt.Wds.snoc(ls, w), s2, h00)))
    case +n0 Nt.Ins.store{+a, +i, +e, +d}:
      r.adr(as, fs, Nt.Wd.plus(Ck.State.exp(La.Frames.only(as), s, a, ls), i), Nt.Wd.plus(Nt.State.exp(s, a, ls), i), Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nat>, z => Nt.Wd.plus(z, i), Ck.State.exp(La.Frames.only(as), s, a, ls), Nt.State.exp(s, a, ls), state.exp(as, s, a, ls)), b => Nt.Res.word(Ck.State.exp(La.Frames.only(as), s, e, ls), w => Nt.Res.state(Ck.State.store(La.Frames.only(as), s, b, w), s2 => Hc.run(La.Frames.only(as), n0, d, ls, s2, fs))), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Lg.run(n0, d, ls, s2, fs))), h, +b => h0 => r.word(as, fs, Ck.State.exp(La.Frames.only(as), s, e, ls), Nt.State.exp(s, e, ls), state.exp(as, s, e, ls), w => Nt.Res.state(Ck.State.store(La.Frames.only(as), s, b, w), s2 => Hc.run(La.Frames.only(as), n0, d, ls, s2, fs)), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Lg.run(n0, d, ls, s2, fs)), h0, +w => h00 => r.state(as, fs, Ck.State.store(La.Frames.only(as), s, b, w), Nt.State.store(s, b, w), state.store(as, s, b, w), s2 => Hc.run(La.Frames.only(as), n0, d, ls, s2, fs), s2 => Lg.run(n0, d, ls, s2, fs), h00, +s2 => h000 => ruled(n0, d, as, fs, all, ls, s2, h000))))
    case +n0 Nt.Ins.set{+i, +e, +d}:
      r.word(as, fs, Ck.State.exp(La.Frames.only(as), s, e, ls), Nt.State.exp(s, e, ls), state.exp(as, s, e, ls), w => Hc.run(La.Frames.only(as), n0, d, ls, Nt.State.set(s, i, w), fs), w => Lg.run(n0, d, ls, Nt.State.set(s, i, w), fs), h, +w => h0 => ruled(n0, d, as, fs, all, ls, Nt.State.set(s, i, w), h0))
    case +n0 Nt.Ins.put{+a, +x, +e, +d}:
      r.place(as, fs, Nt.Wd.place(Ck.State.exp(La.Frames.only(as), s, a, ls), Ck.State.exp(La.Frames.only(as), s, x, ls)), Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), place.same(Ck.State.exp(La.Frames.only(as), s, a, ls), Nt.State.exp(s, a, ls), Ck.State.exp(La.Frames.only(as), s, x, ls), Nt.State.exp(s, x, ls), state.exp(as, s, a, ls), state.exp(as, s, x, ls)), q => Nt.Res.byte(Ck.State.exp(La.Frames.only(as), s, e, ls), b => Nt.Res.state(Ck.State.put(La.Frames.only(as), s, q, b), s2 => Hc.run(La.Frames.only(as), n0, d, ls, s2, fs))), q => Nt.Res.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => Lg.run(n0, d, ls, s2, fs))), h, +q => h0 => r.byte(as, fs, Ck.State.exp(La.Frames.only(as), s, e, ls), Nt.State.exp(s, e, ls), state.exp(as, s, e, ls), b => Nt.Res.state(Ck.State.put(La.Frames.only(as), s, q, b), s2 => Hc.run(La.Frames.only(as), n0, d, ls, s2, fs)), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => Lg.run(n0, d, ls, s2, fs)), h0, +b => h00 => r.state(as, fs, Ck.State.put(La.Frames.only(as), s, q, b), Nt.State.put(s, q, b), state.put(as, s, q, b), s2 => Hc.run(La.Frames.only(as), n0, d, ls, s2, fs), s2 => Lg.run(n0, d, ls, s2, fs), h00, +s2 => h000 => ruled(n0, d, as, fs, all, ls, s2, h000))))
    case +n0 Nt.Ins.grow{+e, +d}:
      r.num(as, fs, Ck.State.exp(La.Frames.only(as), s, e, ls), Nt.State.exp(s, e, ls), state.exp(as, s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Hc.run(La.Frames.only(as), n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Lg.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), h, +k => h0 => r.made(as, fs, Nt.State.grow(s, k), Nt.State.grow(s, k), {==}, w => s2 => Hc.run(La.Frames.only(as), n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Lg.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), h0, +w => +s2 => h00 => ruled(n0, d, as, fs, all, Nt.Wds.snoc(ls, w), s2, h00)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      r.word(as, fs, Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(La.Frames.only(as), s, e, ls)), Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Wd>, z => Nt.Flat.get(Nt.State.flat(s), z), Ck.State.exp(La.Frames.only(as), s, e, ls), Nt.State.exp(s, e, ls), state.exp(as, s, e, ls)), w => Hc.run(La.Frames.only(as), n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Lg.run(n0, d, Nt.Wds.snoc(ls, w), s, fs), h, +w => h0 => ruled(n0, d, as, fs, all, Nt.Wds.snoc(ls, w), s, h0))
    case +n0 Nt.Ins.flat_set{+a, +e, +d}:
      r.word(as, fs, Ck.State.exp(La.Frames.only(as), s, e, ls), Nt.State.exp(s, e, ls), state.exp(as, s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(La.Frames.only(as), s, a, ls), w), s), s2 => Hc.run(La.Frames.only(as), n0, d, ls, s2, fs)), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Lg.run(n0, d, ls, s2, fs)), h, +w => h0 => r.state(as, fs, Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(La.Frames.only(as), s, a, ls), w), s), Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.State>, z => Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), z, w), s), Ck.State.exp(La.Frames.only(as), s, a, ls), Nt.State.exp(s, a, ls), state.exp(as, s, a, ls)), s2 => Hc.run(La.Frames.only(as), n0, d, ls, s2, fs), s2 => Lg.run(n0, d, ls, s2, fs), h0, +s2 => h00 => ruled(n0, d, as, fs, all, ls, s2, h00)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      r.num(as, fs, Ck.State.exp(La.Frames.only(as), s, e, ls), Nt.State.exp(s, e, ls), state.exp(as, s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Hc.run(La.Frames.only(as), n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Lg.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), h, +k => h0 => r.made(as, fs, Nt.State.flat.grow(s, k), Nt.State.flat.grow(s, k), {==}, w => s2 => Hc.run(La.Frames.only(as), n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Lg.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), h0, +w => +s2 => h00 => ruled(n0, d, as, fs, all, Nt.Wds.snoc(ls, w), s2, h00)))
    case +n0 Nt.Ins.if{+o, +x, +y, +a, +b}:
      r.test(as, fs, Ck.State.test(La.Frames.only(as), s, o, x, y, ls), Nt.State.test(s, o, x, y, ls), state.test(as, s, o, x, y, ls), u => Hc.run(La.Frames.only(as), n0, a, ls, s, fs), u => Hc.run(La.Frames.only(as), n0, b, ls, s, fs), u => Lg.run(n0, a, ls, s, fs), u => Lg.run(n0, b, ls, s, fs), h, h1 => ruled(n0, a, as, fs, all, ls, s, h1), h1 => ruled(n0, b, as, fs, all, ls, s, h1))
    case 0n Nt.Ins.call{+u, +es, +d}:
      Empty.absurd(Eq(Hc.run(La.Frames.only(as), 0n, Nt.Ins.call{u, es, d}, ls, s, fs), Hopd(Lg.run(0n, Nt.Ins.call{u, es, d}, ls, s, fs), fs)), h)
    case 1n+(+p) Nt.Ins.call{+u, +es, +d}:
      r.guard(as, fs, u, Nt.Res.words(Ck.State.exps(La.Frames.only(as), s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Ck.Ins.run(La.Frames.only(as), p, b, ws, s, fs), w => s2 => Hc.run(La.Frames.only(as), 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), h, +hu => h1 => r.words(as, fs, Ck.State.exps(La.Frames.only(as), s, es, ls), Nt.State.exps(s, es, ls), state.exps(as, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Ck.Ins.run(La.Frames.only(as), p, b, ws, s, fs), w => s2 => Hc.run(La.Frames.only(as), 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), h1, +ws => h2 => r.code(as, fs, Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Ck.Ins.run(La.Frames.only(as), p, b, ws, s, fs), w => s2 => Hc.run(La.Frames.only(as), 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), h2, +b => +eb => h3 => r.then(as, fs, Ck.Ins.run(La.Frames.only(as), p, b, ws, s, fs), Nt.Ins.run(p, b, ws, s, fs), quiet(p, b, as, fs, Lg.Helpers(), all, ws, s, helper.code(fs, u, List.length(&2, Nt.Wd, ws), b, Lg.Helpers(), all, hu, eb)), w => s2 => Hc.run(La.Frames.only(as), 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), h3, +w => +s2 => h4 => ruled(1n+p, d, as, fs, all, Nt.Wds.snoc(ls, w), s2, h4)))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d}:
      r.fix(as, fs, Ck.State.test(La.Frames.only(as), s, o, x, y, ls), Nt.State.test(s, o, x, y, ls), state.test(as, s, o, x, y, ls), Ck.State.exp(La.Frames.only(as), s, a, ls), Nt.State.exp(s, a, ls), state.exp(as, s, a, ls), w => Hc.run(La.Frames.only(as), 0n, d, Nt.Wds.snoc(ls, w), s, fs), w => Lg.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), v => Nt.Res.more{}, v => Nt.Res.more{}, h, +w => h1 => ruled(0n, d, as, fs, all, Nt.Wds.snoc(ls, w), s, h1), h1 => {==})
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d}:
      r.fix(as, fs, Ck.State.test(La.Frames.only(as), s, o, x, y, ls), Nt.State.test(s, o, x, y, ls), state.test(as, s, o, x, y, ls), Ck.State.exp(La.Frames.only(as), s, a, ls), Nt.State.exp(s, a, ls), state.exp(as, s, a, ls), w => Hc.run(La.Frames.only(as), 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), w => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), v => Nt.Res.words(Ck.State.exps(La.Frames.only(as), s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Ho.need(Ck.Ins.run(La.Frames.only(as), p, b, ws, s, fs), w => s2 => Hc.run(La.Frames.only(as), 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), v => Lg.Guard(u, Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Leg.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))))), h, +w => h1 => ruled(1n+p, d, as, fs, all, Nt.Wds.snoc(ls, w), s, h1), h0 => r.guard(as, fs, u, Nt.Res.words(Ck.State.exps(La.Frames.only(as), s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Ho.need(Ck.Ins.run(La.Frames.only(as), p, b, ws, s, fs), w => s2 => Hc.run(La.Frames.only(as), 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Leg.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), h0, +hu => h1 => r.words(as, fs, Ck.State.exps(La.Frames.only(as), s, es, ls), Nt.State.exps(s, es, ls), state.exps(as, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Ho.need(Ck.Ins.run(La.Frames.only(as), p, b, ws, s, fs), w => s2 => Hc.run(La.Frames.only(as), 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Leg.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), h1, +ws => h2 => r.code(as, fs, Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Ho.need(Ck.Ins.run(La.Frames.only(as), p, b, ws, s, fs), w => s2 => Hc.run(La.Frames.only(as), 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => Leg.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), h2, +b => +eb => h3 => r.need(as, fs, Ck.Ins.run(La.Frames.only(as), p, b, ws, s, fs), Nt.Ins.run(p, b, ws, s, fs), quiet(p, b, as, fs, Lg.Helpers(), all, ws, s, helper.code(fs, u, List.length(&2, Nt.Wd, ws), b, Lg.Helpers(), all, hu, eb)), w => s2 => Hc.run(La.Frames.only(as), 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), h3, +w => +s2 => h4 => ruled(1n+p, d, as, fs, all, Nt.Wds.snoc(ls, w), s2, h4))))))
    case 0n Nt.Ins.jump{+f, +es}:
      Empty.absurd(Eq(Hc.run(La.Frames.only(as), 0n, Nt.Ins.jump{f, es}, ls, s, fs), Hopd(Lg.run(0n, Nt.Ins.jump{f, es}, ls, s, fs), fs)), h)
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      r.words(as, fs, Ck.State.exps(La.Frames.only(as), s, es, ls), Nt.State.exps(s, es, ls), state.exps(as, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), _ => Ho.tail(p, f, ws, s)), +ws => Leg.jump(p, f, ws, s), h, +ws => h1 => {==})
    case 0n Nt.Ins.goto{+i, +es}:
      Empty.absurd(Eq(Hc.run(La.Frames.only(as), 0n, Nt.Ins.goto{i, es}, ls, s, fs), Hopd(Lg.run(0n, Nt.Ins.goto{i, es}, ls, s, fs), fs)), h)
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      r.words(as, fs, Ck.State.exps(La.Frames.only(as), s, es, ls), Nt.State.exps(s, es, ls), state.exps(as, s, es, ls), +ws => Nt.Res.word(Ck.State.exp(La.Frames.only(as), s, i, ls), +x => Nt.Res.goto(Ck.Plain.named(La.Frames.only(as), fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), _ => Ho.tail(p, Ho.Name(Nt.Wd.fn(x)), ws, s))), +ws => Nt.Res.word(Nt.State.exp(s, i, ls), x => Leg.goto(p, x, ws, s)), h, +ws => h1 => r.word(as, fs, Ck.State.exp(La.Frames.only(as), s, i, ls), Nt.State.exp(s, i, ls), state.exp(as, s, i, ls), +x => Nt.Res.goto(Ck.Plain.named(La.Frames.only(as), fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), _ => Ho.tail(p, Ho.Name(Nt.Wd.fn(x)), ws, s)), x => Leg.goto(p, x, ws, s), h1, +x => h2 => named.goto(Nt.Wd.fn(x), as, fs, List.length(&2, Nt.Wd, ws), p, ws, s)))
    case 0n Nt.Ins.ret{+e}:
      r.word(as, fs, Ck.State.exp(La.Frames.only(as), s, e, ls), Nt.State.exp(s, e, ls), state.exp(as, s, e, ls), w => Ho.done(w, s), w => Leg.done(w, s), h, +w => h1 => {==})
    case 1n+_ Nt.Ins.ret{+e}:
      r.word(as, fs, Ck.State.exp(La.Frames.only(as), s, e, ls), Nt.State.exp(s, e, ls), state.exp(as, s, e, ls), w => Ho.done(w, s), w => Leg.done(w, s), h, +w => h1 => {==})
    case 0n Nt.Ins.trap{}:
      {==}
    case 1n+_ Nt.Ins.trap{}:
      {==}
