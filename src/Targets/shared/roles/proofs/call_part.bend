# roles: the cut that a helper finds for a frame
# ==============================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../Pair/body.bend as B
import ../codec.bend as Cd
import ../names.bend as Nm
import ../cut.bend as Cu
import ../worker.bend as Wk
import ./call_spec.bend as C

def Parts() -> Data:
  List<&2, Wk.Part>

# w is the word of one of ps, which has the number u and k values
def Says(ps: Parts(), +u: U32, +k: Nat, +w: Nt.Wd) -> Data:
  match ps:
    case Nil{}: Empty
    case Con{Wk.Part{n, +v}, rest}: Gc.Alt(Gc.And({n == u : U32}, Gc.And({v == w : Nt.Wd}, {Wk.Part.args(v) == k : Nat})), Says(rest, u, k, w))

def Is(ps: Parts(), +u: U32, +k: Nat, +w: Nt.Wd) -> Data:
  Gc.Alt({w == Wk.Part.none() : Nt.Wd}, Says(ps, u, k, w))

def with.if(b: Bool, +n: U32, +v: Nt.Wd, +more: Parts(), +rest: Parts(), +u: U32, +k: Nat, +w: Nt.Wd, h: Says(Bool.pick(Parts(), b, Con{Wk.Part{n, v}, more}, more), u, k, w), f: Says(more, u, k, w) -> Says(rest, u, k, w)) -> Says(Con{Wk.Part{n, v}, rest}, u, k, w):
  match b h:
    case True{} Inl{x}: Inl{x}
    case True{} Inr{x}: Inr{f(x)}
    case False{} x: Inr{f(x)}

def with.says(ps: Parts(), +bit: U32, +set: Bool, +u: U32, +k: Nat, +w: Nt.Wd, h: Says(Wk.Parts.with(ps, bit, set), u, k, w)) -> Says(ps, u, k, w):
  match ps h:
    case Nil{} e: e
    case Con{Wk.Part{+n, +v}, +rest} h1: with.if(Bool.xor(U32.is_eq(U32.and(n, bit), 0), set), n, v, Wk.Parts.with(rest, bit, set), rest, u, k, w, h1, x => with.says(rest, bit, set, u, k, w, x))

def with.is(+ps: Parts(), +bit: U32, +set: Bool, +u: U32, +k: Nat, +w: Nt.Wd, h: Is(Wk.Parts.with(ps, bit, set), u, k, w)) -> Is(ps, u, k, w):
  match h:
    case Inl{e}: Inl{e}
    case Inr{x}: Inr{with.says(ps, bit, set, u, k, w, x)}

def Does(+c: Nt.Ins, +ps: Parts(), +q: Nat, +u: Word(32n), +k: Nat, +mm: List<&2, Nt.Wd>, +r: Gc.Regs, +g0: Hp.Eng, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Nt.Wd, w => Gc.And(Is(ps, U32{u}, k, w), Do.Does(c, q, [Nt.Wd.u32{u}, Nt.Wd.num{k}], Hp.State.of(mm, r, g0), fs, Nt.Res.ret{w, Hp.State.of(mm, r, g0)})))

def some(+a: Bool, +b: Bool, e: {a == b : Bool}) -> {Some{a} == Some{b} : Maybe<&2, Bool>}:
  Equal.cong(Bool, Maybe<&2, Bool>, x => Some{x}, a, b, e)

def no(+ps: Parts(), +q: Nat, +u: Word(32n), +k: Nat, +mm: List<&2, Nt.Wd>, +r: Gc.Regs, +g0: Hp.Eng, +fs: List<&2, Nt.Fun>) -> Does(Rt.Ret(Wk.Part.none()), ps, q, u, k, mm, r, g0, fs):
  (Wk.Part.none(), (Inl{{==}}, (Wk.Part.none(), ({==}, {==}))))

def size(b: Bool, +v: Word(32n), +w: Nt.Wd, +q: Nat, +u: Word(32n), +k: Nat, +mm: List<&2, Nt.Wd>, +r: Gc.Regs, +g0: Hp.Eng, +fs: List<&2, Nt.Fun>, +rest: Parts(), +en: {U32{v} == U32{u} : U32}, +e: {Nat.is_eq(k, Wk.Part.args(w)) == b : Bool}) ->
  Does(Rt.Eq(Rt.L(1n), Rt.N(Wk.Part.args(w)), Rt.Ret(w), Rt.Ret(Wk.Part.none())), Con{Wk.Part{U32{v}, w}, rest}, q, u, k, mm, r, g0, fs):
  match b:
    case True{}: (w, (Inr{Inl{(en, ({==}, Equal.sym(Nat, k, Wk.Part.args(w), K.eq.nat(k, Wk.Part.args(w), e))))}}, Inl{(some(Nat.is_eq(k, Wk.Part.args(w)), True{}, e), (w, ({==}, {==})))}))
    case False{}: (Wk.Part.none(), (Inl{{==}}, Inr{(some(Nat.is_eq(k, Wk.Part.args(w)), False{}, e), (Wk.Part.none(), ({==}, {==})))}))

def yes(+c: Nt.Ins, +d: Nt.Ins, +v: Word(32n), +ps: Parts(), +q: Nat, +u: Word(32n), +k: Nat, +mm: List<&2, Nt.Wd>, +r: Gc.Regs, +g0: Hp.Eng, +fs: List<&2, Nt.Fun>, +e: {U32.is_eq(U32{u}, U32{v}) == True{} : Bool}, h: Does(c, ps, q, u, k, mm, r, g0, fs)) -> Does(Rt.If.rel(Nt.Rel.eq{}, Rt.L(0n), Cd.Exp.u32(U32{v}), c, d), ps, q, u, k, mm, r, g0, fs):
  (+w, (i, h1)) = h
  (w, (i, Inl{(some(U32.is_eq(U32{u}, U32{v}), True{}, e), h1)}))

def last(b: Bool, +v: Word(32n), +w: Nt.Wd, +q: Nat, +u: Word(32n), +k: Nat, +mm: List<&2, Nt.Wd>, +r: Gc.Regs, +g0: Hp.Eng, +fs: List<&2, Nt.Fun>, +rest: Parts(), +e: {U32.is_eq(U32{u}, U32{v}) == b : Bool}) ->
  Does(Rt.If.rel(Nt.Rel.eq{}, Rt.L(0n), Cd.Exp.u32(U32{v}), Rt.Eq(Rt.L(1n), Rt.N(Wk.Part.args(w)), Rt.Ret(w), Rt.Ret(Wk.Part.none())), Rt.Ret(Wk.Part.none())), Con{Wk.Part{U32{v}, w}, rest}, q, u, k, mm, r, g0, fs):
  match b:
    case True{}: yes(Rt.Eq(Rt.L(1n), Rt.N(Wk.Part.args(w)), Rt.Ret(w), Rt.Ret(Wk.Part.none())), Rt.Ret(Wk.Part.none()), v, Con{Wk.Part{U32{v}, w}, rest}, q, u, k, mm, r, g0, fs, e,
      size(Nat.is_eq(k, Wk.Part.args(w)), v, w, q, u, k, mm, r, g0, fs, rest, Equal.sym(U32, U32{u}, U32{v}, U.u32.eq(U32{u}, U32{v}, e)), {==}))
    case False{}: (Wk.Part.none(), (Inl{{==}}, Inr{(some(U32.is_eq(U32{u}, U32{v}), False{}, e), (Wk.Part.none(), ({==}, {==})))}))

def Bit(+u: Word(32n), +t: Word(32n)) -> Bool:
  U32.is_eq(U32.and(U32{u}, U32{t}), 0)

def both(b: Bool, +c: Nt.Ins, +d: Nt.Ins, +t: Word(32n), +ps: Parts(), +q: Nat, +u: Word(32n), +k: Nat, +mm: List<&2, Nt.Wd>, +r: Gc.Regs, +g0: Hp.Eng, +fs: List<&2, Nt.Fun>, +e: {Bit(u, t) == b : Bool}, hc: Does(c, Wk.Parts.with(ps, U32{t}, False{}), q, u, k, mm, r, g0, fs), hd: Does(d, Wk.Parts.with(ps, U32{t}, True{}), q, u, k, mm, r, g0, fs)) ->
  Does(Rt.If.rel(Nt.Rel.eq{}, Cd.Exp.and(Rt.L(0n), Cd.Exp.u32(U32{t})), Cd.Exp.u32(0), c, d), ps, q, u, k, mm, r, g0, fs):
  match b hc hd:
    case True{} Tuple{+w, Tuple{i, h}} _: (w, (with.is(ps, U32{t}, False{}, U32{u}, k, w, i), Inl{(some(Bit(u, t), True{}, e), h)}))
    case False{} _ Tuple{+w, Tuple{i, h}}: (w, (with.is(ps, U32{t}, True{}, U32{u}, k, w, i), Inr{(some(Bit(u, t), False{}, e), h)}))

def tests(m: Nat, bit: U32, ps: Parts(), +q: Nat, +u: Word(32n), +k: Nat, +mm: List<&2, Nt.Wd>, +r: Gc.Regs, +g0: Hp.Eng, +fs: List<&2, Nt.Fun>) -> Does(Wk.Parts.tests(m, bit, ps), ps, q, u, k, mm, r, g0, fs):
  match m bit ps:
    case 0n _ Nil{}: no(Nil{}, q, u, k, mm, r, g0, fs)
    case 1n+_ _ Nil{}: no(Nil{}, q, u, k, mm, r, g0, fs)
    case 0n _ Con{Wk.Part{U32{+v}, +w}, Nil{}}: last(U32.is_eq(U32{u}, U32{v}), v, w, q, u, k, mm, r, g0, fs, Nil{}, {==})
    case 1n+_ _ Con{Wk.Part{U32{+v}, +w}, Nil{}}: last(U32.is_eq(U32{u}, U32{v}), v, w, q, u, k, mm, r, g0, fs, Nil{}, {==})
    case 0n _ Con{Wk.Part{+n, +w}, Con{+y, +rest}}: no(Con{Wk.Part{n, w}, Con{y, rest}}, q, u, k, mm, r, g0, fs)
    case 1n+(+p) U32{+t} Con{Wk.Part{+n, +w}, Con{+y, +rest}}:
      +more = {Con{Wk.Part{n, w}, Con{y, rest}} : Parts()}
      both(Bit(u, t), Wk.Parts.tests(p, U32.shl(U32{t}), Wk.Parts.with(more, U32{t}, False{})), Wk.Parts.tests(p, U32.shl(U32{t}), Wk.Parts.with(more, U32{t}, True{})), t, more, q, u, k, mm, r, g0, fs, {==},
        tests(p, U32.shl(U32{t}), Wk.Parts.with(more, U32{t}, False{}), q, u, k, mm, r, g0, fs), tests(p, U32.shl(U32{t}), Wk.Parts.with(more, U32{t}, True{}), q, u, k, mm, r, g0, fs))

# The cuts
# --------

# the first word of a call of the function g with k values
def First(k: Nat, g: Nt.Fn) -> Nt.Wd:
  match k:
    case 0n: Nt.Wd.fun{g}
    case 1n+e: Nt.Wd.hdr{2n+e, g}

# f has a cut with k values, and w is the first word of its call
def Finds(+cs: List<&2, Cu.Cut>, +f: Nt.Fn, +k: Nat, +w: Nt.Wd) -> Data:
  Hp.Ex(Nt.Fn, g => Gc.And(C.Cuts.has(cs, f, g, k), {w == First(k, g) : Nt.Wd}))

def word.of(n: Nat, +g: Nt.Fn, +k: Nat, +w: Nt.Wd, e: {Wk.Part.word(n, g) == w : Nt.Wd}, h: {Wk.Part.args(Wk.Part.word(n, g)) == k : Nat}) -> Gc.And({Nat.sub(n, 1n) == k : Nat}, {w == First(k, g) : Nt.Wd}):
  match n e h:
    case 0n +e1 +h1: (h1, (%h1 : {w == First(_, g) : Nt.Wd}; Equal.sym(Nt.Wd, Nt.Wd.fun{g}, w, e1)))
    case 1n +e1 +h1: (h1, (%h1 : {w == First(_, g) : Nt.Wd}; Equal.sym(Nt.Wd, Nt.Wd.fun{g}, w, e1)))
    case 2n+(+m) +e1 +h1: (h1, (%h1 : {w == First(_, g) : Nt.Wd}; Equal.sym(Nt.Wd, Nt.Wd.hdr{2n+m, g}, w, e1)))

def finds.next(+c: Cu.Cut, +cs: List<&2, Cu.Cut>, +f: Nt.Fn, +k: Nat, +w: Nt.Wd, h: Finds(cs, f, k, w)) -> Finds(Con{c, cs}, f, k, w):
  match c h:
    case Cu.Cut{_, _, _, Fl.Block{_, _, _, _}} Tuple{+g, Tuple{x, e}}: (g, (Inr{x}, e))

# the number u is that of the frame h, and the law reads it as f
def same(+u: U32, +n: U32, +f: Nt.Fn, +h: Nt.Fn, +us: List<&2, B.Func>, +en: {n == u : U32}, +ef: {B.Funcs.find(us, u) == Some{f} : Maybe<&2, Nt.Fn>}, +eh: {B.Funcs.find(us, n) == Some{h} : Maybe<&2, Nt.Fn>}) -> {h == f : Nt.Fn}:
  K.some.inj(Nt.Fn, h, f, Equal.trans(Maybe<&2, Nt.Fn>, Some{h}, B.Funcs.find(us, u), Some{f}, Equal.sym(Maybe<&2, Nt.Fn>, B.Funcs.find(us, u), Some{h}, (%en : {B.Funcs.find(us, _) == Some{h} : Maybe<&2, Nt.Fn>}; eh)), ef))

def first.of(+h: Nt.Fn, +n: Nat, +mask: U32, +g: Nt.Fn, +y: Fl.Way, +a: Nat, +d: Fl.Code, +rest: List<&2, Cu.Cut>, +f: Nt.Fn, +k: Nat, +w: Nt.Wd, +eh: {h == f : Nt.Fn}, x: Gc.And({Nat.sub(n, 1n) == k : Nat}, {w == First(k, g) : Nt.Wd})) -> Finds(Con{Cu.Cut{h, n, mask, Fl.Block{g, y, a, d}}, rest}, f, k, w):
  (i, e) = x
  (g, (Inl{(eh, ({==}, i))}, e))

def says.cuts(cs: List<&2, Cu.Cut>, +ns: Nm.Names, +us: List<&2, B.Func>, +u: U32, +f: Nt.Fn, +k: Nat, +w: Nt.Wd, +ef: {B.Funcs.find(us, u) == Some{f} : Maybe<&2, Nt.Fn>}, named: C.Cuts.named(cs, ns, us), h: Says(Wk.Cuts.parts(cs, ns), u, k, w)) -> Finds(cs, f, k, w):
  match cs named h:
    case Nil{} _ e: Empty.absurd(Finds(Nil{}, f, k, w), e)
    case Con{Cu.Cut{+h, +n, +mask, Fl.Block{+g, +y, +a, +d}}, +rest} Tuple{+eh, _} Inl{Tuple{+en, Tuple{ew, ek}}}:
      first.of(h, n, mask, g, y, a, d, rest, f, k, w, same(u, Nm.Names.frame(ns, h), f, h, us, en, ef, eh), word.of(n, g, k, w, ew, ek))
    case Con{Cu.Cut{+h, +n, +mask, Fl.Block{+g, +y, +a, +d}}, +rest} Tuple{_, more} Inr{x}:
      finds.next(Cu.Cut{h, n, mask, Fl.Block{g, y, a, d}}, rest, f, k, w, says.cuts(rest, ns, us, u, f, k, w, ef, more, x))

def Found(+cs: List<&2, Cu.Cut>, +f: Nt.Fn, +k: Nat, +w: Nt.Wd) -> Data:
  Gc.Alt({w == Wk.Part.none() : Nt.Wd}, Finds(cs, f, k, w))

def found.of(+cs: List<&2, Cu.Cut>, +ns: Nm.Names, +us: List<&2, B.Func>, +u: U32, +f: Nt.Fn, +k: Nat, +w: Nt.Wd, +ef: {B.Funcs.find(us, u) == Some{f} : Maybe<&2, Nt.Fn>}, named: C.Cuts.named(cs, ns, us), h: Is(Wk.Cuts.parts(cs, ns), u, k, w)) -> Found(cs, f, k, w):
  match h:
    case Inl{e}: Inl{e}
    case Inr{x}: Inr{says.cuts(cs, ns, us, u, f, k, w, ef, named, x)}

def run.of(+b: Nat, +cs: List<&2, Cu.Cut>, +ns: Nm.Names, +us: List<&2, B.Func>, +u: Word(32n), +f: Nt.Fn, +k: Nat, +q: Nat, +mm: List<&2, Nt.Wd>, +r: Gc.Regs, +g0: Hp.Eng, +fs: List<&2, Nt.Fun>, +find: {Nt.Fun.find(fs, Nt.Fn.rt{Wk.Code.part(b)}) == Some{C.Part.fun(b, cs, ns)} : Maybe<&2, Nt.Fun>},
  +ef: {B.Funcs.find(us, U32{u}) == Some{f} : Maybe<&2, Nt.Fn>}, named: C.Cuts.named(cs, ns, us), h: Does(Wk.Parts.tests(24n, 1, Wk.Cuts.parts(cs, ns)), Wk.Cuts.parts(cs, ns), q, u, k, mm, r, g0, fs)) ->
  Hp.Ex(Nt.Wd, w => Gc.And(Found(cs, f, k, w), {Gc.Fn.run(1n+q, Nt.Fn.rt{Wk.Code.part(b)}, [Nt.Wd.u32{u}, Nt.Wd.num{k}], Hp.State.of(mm, r, g0), fs) == Nt.Res.ret{w, Hp.State.of(mm, r, g0)} : Nt.Res})):
  (+w, (i, d)) = h
  (w, (found.of(cs, ns, us, U32{u}, f, k, w, ef, named, i), Do.fun.run(C.Part.fun(b, cs, ns), q, [Nt.Wd.u32{u}, Nt.Wd.num{k}], Hp.State.of(mm, r, g0), fs, Nt.Res.ret{w, Hp.State.of(mm, r, g0)}, find, {==}, d)))

# FACT: for the number of the frame f and k values, the first word of the call of a cut of f, or the word for none
def found(+b: Nat, +cs: List<&2, Cu.Cut>, +ns: Nm.Names, +us: List<&2, B.Func>, +u: Word(32n), +f: Nt.Fn, +k: Nat, +q: Nat, +mm: List<&2, Nt.Wd>, +r: Gc.Regs, +g0: Hp.Eng, +fs: List<&2, Nt.Fun>, +find: {Nt.Fun.find(fs, Nt.Fn.rt{Wk.Code.part(b)}) == Some{C.Part.fun(b, cs, ns)} : Maybe<&2, Nt.Fun>},
  +ef: {B.Funcs.find(us, U32{u}) == Some{f} : Maybe<&2, Nt.Fn>}, named: C.Cuts.named(cs, ns, us)) ->
  Hp.Ex(Nt.Wd, w => Gc.And(Found(cs, f, k, w), {Gc.Fn.run(1n+q, Nt.Fn.rt{Wk.Code.part(b)}, [Nt.Wd.u32{u}, Nt.Wd.num{k}], Hp.State.of(mm, r, g0), fs) == Nt.Res.ret{w, Hp.State.of(mm, r, g0)} : Nt.Res})):
  run.of(b, cs, ns, us, u, f, k, q, mm, r, g0, fs, find, ef, named, tests(24n, 1, Wk.Cuts.parts(cs, ns), q, u, k, mm, r, g0, fs))
