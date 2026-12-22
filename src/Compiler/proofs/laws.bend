# compiler: the laws of sessions, for each optimization fuel
# ==========================================================
#
# Bd.Bytes.build(n) is the compiler with the fuel n. Here are the four laws of
# Session/spec.bend for it, for every n.

import Base
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../../Session/impl.bend as Sn
import ../../Session/spec.bend as Sp
import ../../Wasm/impl.bend as Wa
import ../Naive/proofs/kit.bend as K
import ../Naive/proofs/lin.bend as Li
import ../Naive/proofs/size.bend as Si
import ../Native/impl.bend as Nt
import ../Flow/spec.bend as Fs
import ../Runtime/impl.bend as Rt
import ../Object/impl.bend as Ob
import ../Select/proofs/spec.bend as Ss
import ../Link/spec.bend as Ls
import ../Build/impl.bend as Bd
import ../Build/program.bend as Pr
import ../Drive/proofs/prog_whole.bend as Ho
import ../Runtime/proofs/gc_num.bend as Nm
import ./reader_spec.bend as Rd
import ./reader.bend as Re
import ./reader_few.bend as Rf
import ./arith.bend as Ar
import ./core.bend as Co
import ./modules.bend as Mo
import ./build.bend as Bu

# Books of a compile
# ------------------

def lt.to(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> Li.Le(1n+a, b):
  match a b:
    case 0n 0n:
      K.ff(Li.Le(1n, 0n), h)
    case 1n+p 0n:
      K.ff(Li.Le(2n+p, 0n), h)
    case 0n 1n+q:
      Li.le.zero(q)
    case 1n+p 1n+q:
      lt.to(p, q, h)

def lt.of(a: Nat, b: Nat, h: Li.Le(1n+a, b)) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      K.ff({Nat.is_lt(0n, 0n) == True{} : Bool}, h)
    case 1n+p 0n:
      K.ff({Nat.is_lt(1n+p, 0n) == True{} : Bool}, h)
    case 0n 1n+_:
      {==}
    case 1n+p 1n+q:
      lt.of(p, q, h)

def lt.not(+a: Nat, +b: Nat, +l: Nat, h: Li.Le(Nat.mul(2n, a), l), g: Li.Le(1n+l, Nat.add(b, b)), t: Li.Le(1n+a, b) | Li.Le(1n+b, 1n+a)) -> Li.Le(1n+a, b):
  match t:
    case Inl{e}:
      e
    case Inr{+e}:
      Ar.no.less(Nat.add(b, b), Li.Le(1n+a, b),
        Li.lin([a, b, l], [Li.Hy{2n, Li.Ex.v{1n}, Li.Ex.v{0n}}, Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}}],
          Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}, {==}, (e, (h, (g, {==})))))

# twice a is at most l, and l is less than twice b
def half.lt(+a: Nat, +l: Nat, +b: Nat, +c: Nat, +h: Li.Le(Nat.mul(2n, a), l), g: {Nat.is_lt(l, c) == True{} : Bool}, +e: {Nat.add(b, b) == c : Nat}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  lt.of(a, b, lt.not(a, b, l, h, (%Equal.sym(Nat, Nat.add(b, b), c, e) : Li.Le(1n+l, _); lt.to(l, c, g) : Li.Le(1n+l, Nat.add(b, b))), Ar.total(1n+a, b)))

def twice() -> {Nat.add(U32.to_nat(33554432), U32.to_nat(33554432)) == U32.to_nat(67108864) : Nat}:
  Equal.trans(Nat, Nat.add(U32.to_nat(33554432), U32.to_nat(33554432)), U32.to_nat(U32.add(33554432, 33554432)), U32.to_nat(67108864), Nm.lit.add(33554432, 33554432, {==}),
    Equal.cong(U32, Nat, u => U32.to_nat(u), U32.add(33554432, 33554432), 67108864, {==}))

# a book that the compiler takes is small
def small(+p: Mo.Bytes(), +ds: List<&2, Bk.Def>, read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, few: {Bd.Bytes.are_few(p, 0) == True{} : Bool}) -> {Nat.is_lt(Pr.Book.nodes(ds), U32.to_nat(33554432)) == True{} : Bool}:
  half.lt(Pr.Book.nodes(ds), List.length(&2, Word(8n), p), U32.to_nat(33554432), U32.to_nat(67108864), Rd.book.nodes(p, ds, read), Rd.few.yes(p, few), twice())

def ok(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hs.ok: Pr.Homes.are_ok(n, ds, hs), +small: {Nat.is_lt(Pr.Book.nodes(ds), U32.to_nat(33554432)) == True{} : Bool}) -> {Fs.Prog.is_ok(Pr.Book.prog(n, ds, hs)) == True{} : Bool}:
  Pr.prog.is_ok(n, ds, small, hs, hs.ok)

# No wrong trace
# --------------

def right.of(+n: Nat, +p: Mo.Bytes(), few: Bool, r: Maybe<List<&2, Bk.Def>>, e: {Bd.Bytes.are_few(p, 0) == few : Bool}, g: {Bk.Book.read(p) == r : Maybe<List<&2, Bk.Def>>}) -> Mo.Right(Bd.Bytes.build.of(Bd.Own{}, few, n, r), r):
  match few r:
    case False{} r0:
      Bu.case.big(w => Mo.Right(w, r0), n, r0, Mo.status.right(False{}, Bd.Status.module(Ob.Obj.of(Rt.Runtime.funs()), Ss.Status.word(False{})), Pr.module.status(False{}), r0))
    case True{} None{}:
      Bu.case.none(w => Mo.Right(w, None{}), n, Mo.status.right(True{}, Bd.Status.module(Ob.Obj.of(Rt.Runtime.funs()), Ss.Status.word(True{})), Pr.module.status(True{}), None{}))
    case True{} Some{+ds}:
      +s = small(p, ds, g, e)
      Bu.case.book(w => Mo.Right(w, Some{ds}), n, ds, m => hs => h => w => made => Mo.right.prog(m, ds, hs, h, ok(m, ds, hs, h, s), w, made),
        no => Mo.status.right(False{}, Bd.Status.module(Ob.Obj.of(Rt.Runtime.funs()), Ss.Status.word(False{})), Pr.module.status(False{}), Some{ds}))
