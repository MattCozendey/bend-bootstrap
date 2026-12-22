# engine: the proof of the incremental law
# ========================================
#
# The proofs folder has what the engine keeps true: proofs/history.bend says how.

import Base
import ../../Book/impl.bend as Bk
import ../../Compiler/Object/impl.bend as Ob
import ../../Compiler/Build/impl.bend as Bd
import ../../Compiler/Build/proofs/kit.bend as K
import ../impl.bend as Inc
import ./impl.bend as Eg
import ./spec.bend as Sp
import ./proofs/moves.bend as Mv
import ./proofs/history.bend as Hi
import ./proofs/books.bend as Bo
import ./proofs/fresh.bend as Fr
import ./proofs/compile.bend as Co

# the engine st is one of the book b
def Is(st: Eg.Engine, +n: Hi.Seed, +b: List<&2, Bk.Def>) -> Data:
  +st0 = st
  Sigma<&2, &2, List<&2, Hi.Op>, h => K.P2({st0 == Hi.run(h, n) : Eg.Engine}, {Bo.book(h) == b : List<&2, Bk.Def>})>

# what follows a compile
def after(+c: Eg.Compiled, -p: List<&2, Word(8n)>, +n: Hi.Seed, +b: List<&2, Bk.Def>, +rest: List<&2, Sp.Step>, r: Co.Ends(c, p, n, b),
  ih: @+h: List<&2, Hi.Op> -> @+u: {Bo.book(h) == b : List<&2, Bk.Def>} -> Is(Sp.Engine.steps(rest, Hi.run(h, n)), n, Sp.Book.steps(rest, b))) -> Is(Sp.Engine.steps(rest, Eg.Compiled.engine(c)), n, Sp.Book.steps(rest, b)):
  (+h, (+x, +u)) = r
  %Equal.sym(Eg.Compiled, c, Eg.Compiled{p, Hi.run(h, n)}, x) : Is(Sp.Engine.steps(rest, Eg.Compiled.engine(_)), n, Sp.Book.steps(rest, b))
  ih(h, u)

# FACT: after any steps, the engine is one of the final book
def steps.ok(xs: List<&2, Sp.Step>, +h: List<&2, Hi.Op>, +n: Hi.Seed, +b: List<&2, Bk.Def>, +u: {Bo.book(h) == b : List<&2, Bk.Def>}) -> Is(Sp.Engine.steps(xs, Hi.run(h, n)), n, Sp.Book.steps(xs, b)):
  match xs:
    case Nil{}:
      Tuple{h, Tuple{{==}, u}}
    case Con{Sp.Step.load{+ds}, +rest}:
      steps.ok(rest, Con{Hi.Op.move{Mv.Move.load{ds}}, h}, n, ds, {==})
    case Con{Sp.Step.edit{+es}, +rest}:
      steps.ok(rest, Con{Hi.Op.move{Mv.Move.edit{es}}, h}, n, Inc.Book.apply_deltas(b, es), (%u : {Inc.Book.apply_deltas(Bo.book(h), es) == Inc.Book.apply_deltas(_, es) : List<&2, Bk.Def>}; {==} : {Inc.Book.apply_deltas(Bo.book(h), es) == Inc.Book.apply_deltas(b, es) : List<&2, Bk.Def>}))
    case Con{Sp.Step.compile{}, +rest}:
      %u : Is(Sp.Engine.steps(rest, Eg.Compiled.engine(Eg.Engine.compile(Hi.run(h, n)))), n, Sp.Book.steps(rest, _))
      after(Eg.Engine.compile(Hi.run(h, n)), Co.Whole(n, Bo.book(h)), n, Bo.book(h), rest, Co.compile.ok(h, n, Bo.book(h), Bo.agree.refl(Sp.Book.names(Bo.book(h), Sp.Book.names(Bo.book(h), Nil{})), Bo.book(h))),
        +g => +v => steps.ok(rest, g, n, Bo.book(h), v))

# The law
# -------

def ends.module(+c: Eg.Compiled, +p: List<&2, Word(8n)>, +n: Hi.Seed, +b: List<&2, Bk.Def>, r: Co.Ends(c, p, n, b)) -> {Eg.Compiled.module(c) == p : List<&2, Word(8n)>}:
  (+h, (+x, _)) = r
  %Equal.sym(Eg.Compiled, c, Eg.Compiled{p, Hi.run(h, n)}, x) : {Eg.Compiled.module(_) == p : List<&2, Word(8n)>}
  {==}

def law.at(+st: Eg.Engine, +n: Hi.Seed, +ds: List<&2, Bk.Def>, +b: List<&2, Bk.Def>, +e: Sp.Books.same(ds, b), r: Is(st, n, b)) -> {Eg.Compiled.module(Eg.Engine.compile(st)) == Co.Whole(n, ds) : List<&2, Word(8n)>}:
  (+h, (+x, +u)) = r
  %Equal.sym(Eg.Engine, st, Hi.run(h, n), x) : {Eg.Compiled.module(Eg.Engine.compile(_)) == Co.Whole(n, ds) : List<&2, Word(8n)>}
  ends.module(Eg.Engine.compile(Hi.run(h, n)), Co.Whole(n, ds), n, Bo.book(h), Co.compile.ok(h, n, ds, (%Equal.sym(List<&2, Bk.Def>, Bo.book(h), b, u) : Sp.Books.same(ds, _); e : Fr.Same(ds, h))))

def whole.is(+rt: Ob.Obj, +f: Nat, +ds: List<&2, Bk.Def>) -> {Bd.Book.build(rt, f, ds) == Co.Whole(Hi.Seed{f, rt}, ds) : List<&2, Word(8n)>}:
  %Equal.sym(List<&2, Word(8n)>, Bd.Book.build(rt, f, ds), Bd.Book.build.of(rt, Bd.Defs.of(ds), Fr.Fresh(f, ds)), Co.build.unfold(rt, f, ds)) : {_ == Co.Whole(Hi.Seed{f, rt}, ds) : List<&2, Word(8n)>}
  Co.whole.ok(Hi.Seed{f, rt}, ds)

def Sp.incremental_equals_fresh(rt, n, xs, ds, same):
  %Equal.sym(List<&2, Word(8n)>, Bd.Book.build(rt, n, ds), Co.Whole(Hi.Seed{n, rt}, ds), whole.is(rt, n, ds)) : {Eg.Compiled.module(Eg.Engine.compile(Sp.Engine.steps(xs, Eg.Engine.open(rt, n)))) == _ : List<&2, Word(8n)>}
  law.at(Sp.Engine.steps(xs, Eg.Engine.open(rt, n)), Hi.Seed{n, rt}, ds, Sp.Book.steps(xs, Nil{}), same, steps.ok(xs, Nil{}, Hi.Seed{n, rt}, Nil{}, {==}))
