# roles: the label that Native code finds for a number
# ====================================================

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../Pair/body.bend as B
import ../codec.bend as Cd
import ../names.bend as Nm
import ../block.bend as Bl
import ./block_spec.bend as S
import ./names_spec.bend as Ns

# the number of each of ks is that of its label in all
def Known(ks: List<&2, Bl.Numbered>, +all: List<&2, B.Label>) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{Bl.Numbered{+n, +k}, rest}:
      Gc.And({B.Labels.find(all, n) == Some{k} : Maybe<&2, Nm.Name()>}, Known(rest, all))

def known.if(b: Bool, +n: U32, +k: Nm.Name(), +more: List<&2, Bl.Numbered>, +all: List<&2, B.Label>, +h: {B.Labels.find(all, n) == Some{k} : Maybe<&2, Nm.Name()>}, +g: Known(more, all)) ->
  Known(Bool.pick(List<&2, Bl.Numbered>, b, Con{Bl.Numbered{n, k}, more}, more), all):
  match b:
    case True{}:
      (h, g)
    case False{}:
      g

def known.with(ks: List<&2, Bl.Numbered>, +bit: U32, +set: Bool, +all: List<&2, B.Label>, h: Known(ks, all)) -> Known(Bl.Numbered.with(ks, bit, set), all):
  match ks h:
    case Nil{} _:
      Unit{}
    case Con{Bl.Numbered{+n, +k}, +rest} Tuple{h1, h2}:
      known.if(Bool.xor(U32.is_eq(U32.and(n, bit), 0), set), n, k, Bl.Numbered.with(rest, bit, set), all, h1, known.with(rest, bit, set, all, h2))

def known.all(ks: List<&2, Nm.Name()>, +ns: Nm.Names, +all: List<&2, B.Label>, h: Ns.Labels.apart(ks, all, ns)) -> Known(Bl.Names.numbered(ks, ns), all):
  match ks h:
    case Nil{} _:
      Unit{}
    case Con{+k, +rest} Tuple{h1, Tuple{_, h3}}:
      (h1, known.all(rest, ns, all, h3))

# w is none, or the label that the law reads for the number n
def Label.is(+w: Nt.Wd, +n: U32, +all: List<&2, B.Label>) -> Data:
  Gc.Alt({w == Nt.Wd.none{} : Nt.Wd}, Hp.Ex(Nm.Name(), k => Gc.And({w == Nt.Wd.lab{k} : Nt.Wd}, {B.Labels.find(all, n) == Some{k} : Maybe<&2, Nm.Name()>})))

def Does(+c: Nt.Ins, +q: Nat, +n: U32, +all: List<&2, B.Label>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Nt.Wd, w => Gc.And(Label.is(w, n, all), Do.Does(c, q, [S.Wd.u32(n)], Hp.State.of(m, r, g), fs, Nt.Res.ret{w, Hp.State.of(m, r, g)})))

def no(+q: Nat, +n: U32, +all: List<&2, B.Label>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>) -> Does(Bl.No(), q, n, all, m, r, g, fs):
  (Nt.Wd.none{}, (Inl{{==}}, (Nt.Wd.none{}, ({==}, {==}))))

def last(b: Bool, +q: Nat, +w: Word(32n), +v: Word(32n), +k: Nm.Name(), +all: List<&2, B.Label>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +h: {B.Labels.find(all, U32{v}) == Some{k} : Maybe<&2, Nm.Name()>}, +e: {U32.is_eq(U32{w}, U32{v}) == b : Bool}) ->
  Does(Rt.If.rel(Nt.Rel.eq{}, Rt.L(0n), Cd.Exp.u32(U32{v}), Rt.Ret(Nt.Wd.lab{k}), Bl.No()), q, U32{w}, all, m, r, g, fs):
  match b:
    case True{}:
      (Nt.Wd.lab{k}, (Inr{(k, ({==}, (%Equal.sym(U32, U32{w}, U32{v}, U.u32.eq(U32{w}, U32{v}, e)) : {B.Labels.find(all, _) == Some{k} : Maybe<&2, Nm.Name()>}; h)))},
        Inl{(Equal.cong(Bool, Maybe<&2, Bool>, x => Some{x}, U32.is_eq(U32{w}, U32{v}), True{}, e), (Nt.Wd.lab{k}, ({==}, {==})))}))
    case False{}:
      (Nt.Wd.none{}, (Inl{{==}}, Inr{(Equal.cong(Bool, Maybe<&2, Bool>, x => Some{x}, U32.is_eq(U32{w}, U32{v}), False{}, e), (Nt.Wd.none{}, ({==}, {==})))}))

def split(b: Bool, +q: Nat, +w: Word(32n), +bit: Word(32n), +c: Nt.Ins, +d: Nt.Ins, +all: List<&2, B.Label>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, hc: Does(c, q, U32{w}, all, m, r, g, fs), hd: Does(d, q, U32{w}, all, m, r, g, fs),
  +e: {U32.is_eq(U32.and(U32{w}, U32{bit}), 0) == b : Bool}) -> Does(Rt.If.rel(Nt.Rel.eq{}, Cd.Exp.and(Rt.L(0n), Cd.Exp.u32(U32{bit})), Cd.Exp.u32(0), c, d), q, U32{w}, all, m, r, g, fs):
  match b hc hd:
    case True{} Tuple{+v, Tuple{i, h}} _:
      (v, (i, Inl{(Equal.cong(Bool, Maybe<&2, Bool>, x => Some{x}, U32.is_eq(U32.and(U32{w}, U32{bit}), 0), True{}, e), h)}))
    case False{} _ Tuple{+v, Tuple{i, h}}:
      (v, (i, Inr{(Equal.cong(Bool, Maybe<&2, Bool>, x => Some{x}, U32.is_eq(U32.and(U32{w}, U32{bit}), 0), False{}, e), h)}))

def tests(m0: Nat, bit: U32, ks: List<&2, Bl.Numbered>, +q: Nat, +w: Word(32n), +all: List<&2, B.Label>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, h: Known(ks, all)) ->
  Does(Bl.Name.tests(m0, bit, ks), q, U32{w}, all, m, r, g, fs):
  match m0 bit ks h:
    case 0n _ Nil{} _:
      no(q, U32{w}, all, m, r, g, fs)
    case 1n+_ _ Nil{} _:
      no(q, U32{w}, all, m, r, g, fs)
    case 0n _ Con{Bl.Numbered{U32{+v}, +k}, Nil{}} Tuple{h1, _}:
      last(U32.is_eq(U32{w}, U32{v}), q, w, v, k, all, m, r, g, fs, h1, {==})
    case 1n+_ _ Con{Bl.Numbered{U32{+v}, +k}, Nil{}} Tuple{h1, _}:
      last(U32.is_eq(U32{w}, U32{v}), q, w, v, k, all, m, r, g, fs, h1, {==})
    case 0n _ Con{Bl.Numbered{_, _}, Con{_, _}} _:
      no(q, U32{w}, all, m, r, g, fs)
    case 1n+(+p) U32{+b} Con{Bl.Numbered{+n1, +k1}, Con{+x2, +rest}} +h0:
      +bt = {U32{b} : U32}
      +more = {Con{Bl.Numbered{n1, k1}, Con{x2, rest}} : List<&2, Bl.Numbered>}
      +lo = Bl.Numbered.with(more, bt, False{})
      +hi = Bl.Numbered.with(more, bt, True{})
      split(U32.is_eq(U32.and(U32{w}, bt), 0), q, w, b, Bl.Name.tests(p, U32.shl(bt), lo), Bl.Name.tests(p, U32.shl(bt), hi), all, m, r, g, fs,
        tests(p, U32.shl(bt), lo, q, w, all, m, r, g, fs, known.with(more, bt, False{}, all, h0)), tests(p, U32.shl(bt), hi, q, w, all, m, r, g, fs, known.with(more, bt, True{}, all, h0)), {==})

def run.of(+b: Nat, +q: Nat, +n: Word(32n), +c: Nt.Ins, +all: List<&2, B.Label>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +find: {Nt.Fun.find(fs, Nt.Fn.rt{Bl.Code.name(b)}) == Some{Rt.Def(Bl.Code.name(b), 1n, c)} : Maybe<&2, Nt.Fun>},
  h: Does(c, q, U32{n}, all, m, r, g, fs)) ->
  Hp.Ex(Nt.Wd, w => Gc.And(Label.is(w, U32{n}, all), {Gc.Fn.run(1n+q, Nt.Fn.rt{Bl.Code.name(b)}, [Nt.Wd.u32{n}], Hp.State.of(m, r, g), fs) == Nt.Res.ret{w, Hp.State.of(m, r, g)} : Nt.Res})):
  (+w, (i, d)) = h
  (w, (i, Do.fun.run(Rt.Def(Bl.Code.name(b), 1n, c), q, [Nt.Wd.u32{n}], Hp.State.of(m, r, g), fs, Nt.Res.ret{w, Hp.State.of(m, r, g)}, find, {==}, d)))

# FACT: the function Code.name gives none, or the label that the law reads for the number n
def found(+b: Nat, +q: Nat, +n: Word(32n), +ks: List<&2, Nm.Name()>, +ns: Nm.Names, +all: List<&2, B.Label>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>,
  +find: {Nt.Fun.find(fs, Nt.Fn.rt{Bl.Code.name(b)}) == Some{Rt.Def(Bl.Code.name(b), 1n, Bl.Name.tests(24n, 1, Bl.Names.numbered(ks, ns)))} : Maybe<&2, Nt.Fun>}, h: Ns.Labels.apart(ks, all, ns)) ->
  Hp.Ex(Nt.Wd, w => Gc.And(Label.is(w, U32{n}, all), {Gc.Fn.run(1n+q, Nt.Fn.rt{Bl.Code.name(b)}, [Nt.Wd.u32{n}], Hp.State.of(m, r, g), fs) == Nt.Res.ret{w, Hp.State.of(m, r, g)} : Nt.Res})):
  run.of(b, q, n, Bl.Name.tests(24n, 1, Bl.Names.numbered(ks, ns)), all, m, r, g, fs, find, tests(24n, 1, Bl.Names.numbered(ks, ns), q, n, all, m, r, g, fs, known.all(ks, ns, all, h)))
