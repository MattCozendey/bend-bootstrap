import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Shared/proofs/kit.bend as K
import ../../../Program/impl.bend as Pg
import ../../../Solver/spec.bend as D
import ../../../Solver/Core/proofs/solver_check.bend as Ck
import ../../../Solver/Core/rest.bend as Y
import ../../../Solver/Core/solver.bend as V
import ../../../Theory/impl.bend as Th
import ../part.bend as P
import ../spec.bend as S
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/bools.bend as Bo

# The part that runs: the check is right
# ======================================
#
# Nothing here is about the guess.

def clear.of(t: Bk.Term, js: List<&2, List<&2, Word(8n)>>) -> Bool:
  P.Term.clear(t, V.Marks.of(js))

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Defs() -> Data:
  List<&2, Bk.Def>

def no_mark(+js: Names(), +k: List<&2, Word(8n)>) -> {Bool.not(Y.Marks.has(k, V.Marks.of(js))) == Bool.not(Th.Names.has(js, k)) : Bool}:
  %Ck.marks(js, k) : {Bool.not(Y.Marks.has(k, V.Marks.of(js))) == Bool.not(_) : Bool}
  {==}

def clear_miss(t: Bk.Term, +js: Names()) -> {clear.of(t, js) == S.Term.miss(t, js) : Bool}:
  match t:
    case Bk.Term.Ref{+k}:
      no_mark(js, k)
    case Bk.Term.Ann{+x, +T}:
      Bo.and.both(clear.of(x, js), clear.of(T, js), S.Term.miss(x, js), S.Term.miss(T, js), clear_miss(x, js), clear_miss(T, js))
    case Bk.Term.Let{_, +v, +f}:
      Bo.and.both(clear.of(v, js), clear.of(f, js), S.Term.miss(v, js), S.Term.miss(f, js), clear_miss(v, js), clear_miss(f, js))
    case Bk.Term.Typ{+q}:
      clear_miss(q, js)
    case Bk.Term.Min{+a, +b}:
      Bo.and.both(clear.of(a, js), clear.of(b, js), S.Term.miss(a, js), S.Term.miss(b, js), clear_miss(a, js), clear_miss(b, js))
    case Bk.Term.All{_, +A, +B}:
      Bo.and.both(clear.of(A, js), clear.of(B, js), S.Term.miss(A, js), S.Term.miss(B, js), clear_miss(A, js), clear_miss(B, js))
    case Bk.Term.Lam{_, +f}:
      clear_miss(f, js)
    case Bk.Term.App{_, +f, +x}:
      Bo.and.both(clear.of(f, js), clear.of(x, js), S.Term.miss(f, js), S.Term.miss(x, js), clear_miss(f, js), clear_miss(x, js))
    case Bk.Term.Sig{_, +A, +B}:
      Bo.and.both(clear.of(A, js), clear.of(B, js), S.Term.miss(A, js), S.Term.miss(B, js), clear_miss(A, js), clear_miss(B, js))
    case Bk.Term.Tup{_, +a, +b}:
      Bo.and.both(clear.of(a, js), clear.of(b, js), S.Term.miss(a, js), S.Term.miss(b, js), clear_miss(a, js), clear_miss(b, js))
    case Bk.Term.Prj{+h}:
      clear_miss(h, js)
    case Bk.Term.Mat{_, +h, +m}:
      Bo.and.both(clear.of(h, js), clear.of(m, js), S.Term.miss(h, js), S.Term.miss(m, js), clear_miss(h, js), clear_miss(m, js))
    case Bk.Term.Eql{+a, +b, +T}:
      Bo.and.both(clear.of(a, js), Bool.and(clear.of(b, js), clear.of(T, js)), S.Term.miss(a, js), Bool.and(S.Term.miss(b, js), S.Term.miss(T, js)), clear_miss(a, js), Bo.and.both(clear.of(b, js), clear.of(T, js), S.Term.miss(b, js), S.Term.miss(T, js), clear_miss(b, js), clear_miss(T, js)))
    case Bk.Term.Rwt{+e, +P, +f}:
      Bo.and.both(clear.of(e, js), Bool.and(clear.of(P, js), clear.of(f, js)), S.Term.miss(e, js), Bool.and(S.Term.miss(P, js), S.Term.miss(f, js)), clear_miss(e, js), Bo.and.both(clear.of(P, js), clear.of(f, js), S.Term.miss(P, js), S.Term.miss(f, js), clear_miss(P, js), clear_miss(f, js)))
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Rfl{}:
      {==}

def clears_miss(ds: Defs(), +js: Names()) -> {P.Defs.clear(ds, V.Marks.of(js)) == S.Defs.miss(ds, js) : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{_, +T, +v, _}, +rest}:
      +s = V.Marks.of(js)
      Bo.and.both(Bool.and(P.Term.clear(T, s), P.Term.clear(v, s)), P.Defs.clear(rest, s), Bool.and(S.Term.miss(T, js), S.Term.miss(v, js)), S.Defs.miss(rest, js), Bo.and.both(P.Term.clear(T, s), P.Term.clear(v, s), S.Term.miss(T, js), S.Term.miss(v, js), clear_miss(T, js), clear_miss(v, js)), clears_miss(rest, js))

def out_without(ds: Defs(), +js: Names()) -> {P.Defs.out(ds, V.Marks.of(js)) == S.Defs.without(ds, js) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      -t1 = Bool.pick(Defs() -> Defs(), Y.Marks.has(k, V.Marks.of(js)), x => x, x => Con{Bk.Def{k, T, v, o}, x})
      %Ck.marks(js, k) : {t1(P.Defs.out(rest, V.Marks.of(js))) == D.Defs.keep.if(Bool.not(_), Bk.Def{k, T, v, o}, S.Defs.without(rest, js)) : Defs()}
      %out_without(rest, js) : {t1(P.Defs.out(rest, V.Marks.of(js))) == D.Defs.keep.if(Bool.not(Y.Marks.has(k, V.Marks.of(js))), Bk.Def{k, T, v, o}, _) : Defs()}
      By.bool(Y.Marks.has(k, V.Marks.of(js)), b2 => {Bool.pick(Defs() -> Defs(), b2, x2 => x2, x2 => Con{Bk.Def{k, T, v, o}, x2})(P.Defs.out(rest, V.Marks.of(js))) == D.Defs.keep.if(Bool.not(b2), Bk.Def{k, T, v, o}, P.Defs.out(rest, V.Marks.of(js))) : Defs()}, {==}, {==})

# with no name to leave out, all defs stay
def without_none(ds: Defs()) -> {S.Defs.without(ds, Nil{}) == ds : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      Equal.cong(Defs(), Defs(), r => Con{Bk.Def{k, T, v, o}, r}, S.Defs.without(rest, Nil{}), rest, without_none(rest))

def term_none(t: Bk.Term) -> K.Yes(S.Term.miss(t, Nil{})):
  match t:
    case Bk.Term.Ann{+x, +T}:
      Bo.and.both(S.Term.miss(x, Nil{}), S.Term.miss(T, Nil{}), True{}, True{}, term_none(x), term_none(T))
    case Bk.Term.Let{_, +v, +f}:
      Bo.and.both(S.Term.miss(v, Nil{}), S.Term.miss(f, Nil{}), True{}, True{}, term_none(v), term_none(f))
    case Bk.Term.Typ{+q}:
      term_none(q)
    case Bk.Term.Min{+a, +b}:
      Bo.and.both(S.Term.miss(a, Nil{}), S.Term.miss(b, Nil{}), True{}, True{}, term_none(a), term_none(b))
    case Bk.Term.All{_, +A, +B}:
      Bo.and.both(S.Term.miss(A, Nil{}), S.Term.miss(B, Nil{}), True{}, True{}, term_none(A), term_none(B))
    case Bk.Term.Lam{_, +f}:
      term_none(f)
    case Bk.Term.App{_, +f, +x}:
      Bo.and.both(S.Term.miss(f, Nil{}), S.Term.miss(x, Nil{}), True{}, True{}, term_none(f), term_none(x))
    case Bk.Term.Sig{_, +A, +B}:
      Bo.and.both(S.Term.miss(A, Nil{}), S.Term.miss(B, Nil{}), True{}, True{}, term_none(A), term_none(B))
    case Bk.Term.Tup{_, +a, +b}:
      Bo.and.both(S.Term.miss(a, Nil{}), S.Term.miss(b, Nil{}), True{}, True{}, term_none(a), term_none(b))
    case Bk.Term.Prj{+h}:
      term_none(h)
    case Bk.Term.Mat{_, +h, +m}:
      Bo.and.both(S.Term.miss(h, Nil{}), S.Term.miss(m, Nil{}), True{}, True{}, term_none(h), term_none(m))
    case Bk.Term.Eql{+a, +b, +T}:
      Bo.and.both(S.Term.miss(a, Nil{}), Bool.and(S.Term.miss(b, Nil{}), S.Term.miss(T, Nil{})), True{}, True{}, term_none(a), Bo.and.both(S.Term.miss(b, Nil{}), S.Term.miss(T, Nil{}), True{}, True{}, term_none(b), term_none(T)))
    case Bk.Term.Rwt{+e, +P, +f}:
      Bo.and.both(S.Term.miss(e, Nil{}), Bool.and(S.Term.miss(P, Nil{}), S.Term.miss(f, Nil{})), True{}, True{}, term_none(e), Bo.and.both(S.Term.miss(P, Nil{}), S.Term.miss(f, Nil{}), True{}, True{}, term_none(P), term_none(f)))
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Rfl{}:
      {==}

def miss_none(ds: Defs()) -> K.Yes(S.Defs.miss(ds, Nil{})):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{_, +T, +v, _}, +rest}:
      Bo.and.both(Bool.and(S.Term.miss(T, Nil{}), S.Term.miss(v, Nil{})), S.Defs.miss(rest, Nil{}), True{}, True{}, Bo.and.both(S.Term.miss(T, Nil{}), S.Term.miss(v, Nil{}), True{}, True{}, term_none(T), term_none(v)), miss_none(rest))

def Part(ds: Defs(), p: Defs()) -> Type:
  Sigma<Names(), +js => (K.Yes(S.Defs.miss(p, js)) & K.No(Th.Names.has(js, Pg.Program.name.main())) & {p == S.Defs.without(ds, js) : Defs()})>

def part_right(+ds: Defs()) -> Part(ds, P.Book.part(ds)):
  +js = P.Book.spare(ds)
  +t1 = P.Part.is_whole(P.Defs.out(ds, V.Marks.of(js)), V.Marks.of(js))
  {\{True: e3 => (+s = V.Marks.of(js); +p = P.Defs.out(ds, s); +m = Pg.Program.name.main(); +l = Bool.not(Y.Marks.has(m, s)); +e2 = e3; (js, ((%clears_miss(p, js) : K.Yes(_); K.and.r(l, P.Defs.clear(p, s), e2)), (By.bool(Th.Names.has(js, m), b2 => @h: K.Yes(Bool.not(b2)) -> K.No(b2), h => K.ff(K.No(True{}), h), h => {==})((%no_mark(js, m) : K.Yes(_); K.and.l(l, P.Defs.clear(p, s), e2))), out_without(ds, js))))); \{False: e3 => (Nil{}, (miss_none(ds), ({==}, Equal.sym(Defs(), S.Defs.without(ds, Nil{}), ds, without_none(ds))))); \{}}} : @b3: Bool -> @e3: {t1 == b3 : Bool} -> Part(ds, P.Part.if(b3, P.Defs.out(ds, V.Marks.of(js)), ds))}(t1, {==})
