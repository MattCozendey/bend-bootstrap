import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Program/impl.bend as Pg
import ../../../Solver/spec.bend as D
import ../../../Solver/Core/proofs/solver_check.bend as Ck
import ../../../Solver/Core/rest.bend as Y
import ../../../Solver/Core/solver.bend as V
import ../../../Theory/impl.bend as Th
import ../part.bend as P
import ../spec.bend as S

# The part that runs: the check is right
# ======================================
#
# Nothing here is about the guess.

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Defs() -> Data:
  List<&2, Bk.Def>

def both(-a: Bool, -b: Bool, -c: Bool, -d: Bool, x: {a == b : Bool}, y: {c == d : Bool}) -> {Bool.and(a, c) == Bool.and(b, d) : Bool}:
  %x : {Bool.and(a, c) == Bool.and(_, d) : Bool}
  %y : {Bool.and(a, c) == Bool.and(a, _) : Bool}
  {==}

def no_mark(+js: Names(), +k: List<&2, Word(8n)>) -> {Bool.not(Y.Marks.has(k, V.Marks.of(js))) == Bool.not(Th.Names.has(js, k)) : Bool}:
  Equal.cong(Bool, Bool, b => Bool.not(b), Y.Marks.has(k, V.Marks.of(js)), Th.Names.has(js, k), Ck.marks(js, k))

def clear_miss(t: Bk.Term, +js: Names()) -> {P.Term.clear(t, V.Marks.of(js)) == S.Term.miss(t, js) : Bool}:
  match t:
    case Bk.Term.Ref{+k}:
      no_mark(js, k)
    case Bk.Term.Ann{+x, +T}:
      both(P.Term.clear(x, V.Marks.of(js)), S.Term.miss(x, js), P.Term.clear(T, V.Marks.of(js)), S.Term.miss(T, js), clear_miss(x, js), clear_miss(T, js))
    case Bk.Term.Let{_, +v, +f}:
      both(P.Term.clear(v, V.Marks.of(js)), S.Term.miss(v, js), P.Term.clear(f, V.Marks.of(js)), S.Term.miss(f, js), clear_miss(v, js), clear_miss(f, js))
    case Bk.Term.Typ{+q}:
      clear_miss(q, js)
    case Bk.Term.Min{+a, +b}:
      both(P.Term.clear(a, V.Marks.of(js)), S.Term.miss(a, js), P.Term.clear(b, V.Marks.of(js)), S.Term.miss(b, js), clear_miss(a, js), clear_miss(b, js))
    case Bk.Term.All{_, +A, +B}:
      both(P.Term.clear(A, V.Marks.of(js)), S.Term.miss(A, js), P.Term.clear(B, V.Marks.of(js)), S.Term.miss(B, js), clear_miss(A, js), clear_miss(B, js))
    case Bk.Term.Lam{_, +f}:
      clear_miss(f, js)
    case Bk.Term.App{_, +f, +x}:
      both(P.Term.clear(f, V.Marks.of(js)), S.Term.miss(f, js), P.Term.clear(x, V.Marks.of(js)), S.Term.miss(x, js), clear_miss(f, js), clear_miss(x, js))
    case Bk.Term.Sig{_, +A, +B}:
      both(P.Term.clear(A, V.Marks.of(js)), S.Term.miss(A, js), P.Term.clear(B, V.Marks.of(js)), S.Term.miss(B, js), clear_miss(A, js), clear_miss(B, js))
    case Bk.Term.Tup{_, +a, +b}:
      both(P.Term.clear(a, V.Marks.of(js)), S.Term.miss(a, js), P.Term.clear(b, V.Marks.of(js)), S.Term.miss(b, js), clear_miss(a, js), clear_miss(b, js))
    case Bk.Term.Prj{+h}:
      clear_miss(h, js)
    case Bk.Term.Mat{_, +h, +m}:
      both(P.Term.clear(h, V.Marks.of(js)), S.Term.miss(h, js), P.Term.clear(m, V.Marks.of(js)), S.Term.miss(m, js), clear_miss(h, js), clear_miss(m, js))
    case Bk.Term.Eql{+a, +b, +T}:
      both(P.Term.clear(a, V.Marks.of(js)), S.Term.miss(a, js), Bool.and(P.Term.clear(b, V.Marks.of(js)), P.Term.clear(T, V.Marks.of(js))), Bool.and(S.Term.miss(b, js), S.Term.miss(T, js)), clear_miss(a, js), both(P.Term.clear(b, V.Marks.of(js)), S.Term.miss(b, js), P.Term.clear(T, V.Marks.of(js)), S.Term.miss(T, js), clear_miss(b, js), clear_miss(T, js)))
    case Bk.Term.Rwt{+e, +P, +f}:
      both(P.Term.clear(e, V.Marks.of(js)), S.Term.miss(e, js), Bool.and(P.Term.clear(P, V.Marks.of(js)), P.Term.clear(f, V.Marks.of(js))), Bool.and(S.Term.miss(P, js), S.Term.miss(f, js)), clear_miss(e, js), both(P.Term.clear(P, V.Marks.of(js)), S.Term.miss(P, js), P.Term.clear(f, V.Marks.of(js)), S.Term.miss(f, js), clear_miss(P, js), clear_miss(f, js)))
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
      both(Bool.and(P.Term.clear(T, s), P.Term.clear(v, s)), Bool.and(S.Term.miss(T, js), S.Term.miss(v, js)), P.Defs.clear(rest, s), S.Defs.miss(rest, js),
        both(P.Term.clear(T, s), S.Term.miss(T, js), P.Term.clear(v, s), S.Term.miss(v, js), clear_miss(T, js), clear_miss(v, js)), clears_miss(rest, js))

def out_same(b: Bool, -d: Bk.Def, -q: Defs()) -> {Bool.pick(Defs() -> Defs(), b, x => x, x => Con{d, x})(q) == D.Defs.keep.if(Bool.not(b), d, q) : Defs()}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def out_if(b: Bool, -c: Bool, -d: Bk.Def, -r: Defs(), -q: Defs(), e: {b == c : Bool}, h: {r == q : Defs()}) ->
  {Bool.pick(Defs() -> Defs(), b, x => x, x => Con{d, x})(r) == D.Defs.keep.if(Bool.not(c), d, q) : Defs()}:
  %e : {Bool.pick(Defs() -> Defs(), b, x => x, x => Con{d, x})(r) == D.Defs.keep.if(Bool.not(_), d, q) : Defs()}
  %h : {Bool.pick(Defs() -> Defs(), b, x => x, x => Con{d, x})(r) == D.Defs.keep.if(Bool.not(b), d, _) : Defs()}
  out_same(b, d, r)

def out_without(ds: Defs(), +js: Names()) -> {P.Defs.out(ds, V.Marks.of(js)) == S.Defs.without(ds, js) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      out_if(Y.Marks.has(k, V.Marks.of(js)), Th.Names.has(js, k), Bk.Def{k, T, v, o}, P.Defs.out(rest, V.Marks.of(js)), S.Defs.without(rest, js), Ck.marks(js, k), out_without(rest, js))

# with no name to leave out, all defs stay
def without_none(ds: Defs()) -> {S.Defs.without(ds, Nil{}) == ds : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      Equal.cong(Defs(), Defs(), r => Con{Bk.Def{k, T, v, o}, r}, S.Defs.without(rest, Nil{}), rest, without_none(rest))

def term_none(t: Bk.Term) -> {S.Term.miss(t, Nil{}) == True{} : Bool}:
  match t:
    case Bk.Term.Ann{+x, +T}:
      both(S.Term.miss(x, Nil{}), True{}, S.Term.miss(T, Nil{}), True{}, term_none(x), term_none(T))
    case Bk.Term.Let{_, +v, +f}:
      both(S.Term.miss(v, Nil{}), True{}, S.Term.miss(f, Nil{}), True{}, term_none(v), term_none(f))
    case Bk.Term.Typ{+q}:
      term_none(q)
    case Bk.Term.Min{+a, +b}:
      both(S.Term.miss(a, Nil{}), True{}, S.Term.miss(b, Nil{}), True{}, term_none(a), term_none(b))
    case Bk.Term.All{_, +A, +B}:
      both(S.Term.miss(A, Nil{}), True{}, S.Term.miss(B, Nil{}), True{}, term_none(A), term_none(B))
    case Bk.Term.Lam{_, +f}:
      term_none(f)
    case Bk.Term.App{_, +f, +x}:
      both(S.Term.miss(f, Nil{}), True{}, S.Term.miss(x, Nil{}), True{}, term_none(f), term_none(x))
    case Bk.Term.Sig{_, +A, +B}:
      both(S.Term.miss(A, Nil{}), True{}, S.Term.miss(B, Nil{}), True{}, term_none(A), term_none(B))
    case Bk.Term.Tup{_, +a, +b}:
      both(S.Term.miss(a, Nil{}), True{}, S.Term.miss(b, Nil{}), True{}, term_none(a), term_none(b))
    case Bk.Term.Prj{+h}:
      term_none(h)
    case Bk.Term.Mat{_, +h, +m}:
      both(S.Term.miss(h, Nil{}), True{}, S.Term.miss(m, Nil{}), True{}, term_none(h), term_none(m))
    case Bk.Term.Eql{+a, +b, +T}:
      both(S.Term.miss(a, Nil{}), True{}, Bool.and(S.Term.miss(b, Nil{}), S.Term.miss(T, Nil{})), True{}, term_none(a), both(S.Term.miss(b, Nil{}), True{}, S.Term.miss(T, Nil{}), True{}, term_none(b), term_none(T)))
    case Bk.Term.Rwt{+e, +P, +f}:
      both(S.Term.miss(e, Nil{}), True{}, Bool.and(S.Term.miss(P, Nil{}), S.Term.miss(f, Nil{})), True{}, term_none(e), both(S.Term.miss(P, Nil{}), True{}, S.Term.miss(f, Nil{}), True{}, term_none(P), term_none(f)))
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

def miss_none(ds: Defs()) -> {S.Defs.miss(ds, Nil{}) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{_, +T, +v, _}, +rest}:
      both(Bool.and(S.Term.miss(T, Nil{}), S.Term.miss(v, Nil{})), True{}, S.Defs.miss(rest, Nil{}), True{},
        both(S.Term.miss(T, Nil{}), True{}, S.Term.miss(v, Nil{}), True{}, term_none(T), term_none(v)), miss_none(rest))

# what the law says of the part p of ds, but for the names that are left out
def Whole(ds: Defs(), p: Defs(), +js: Names()) -> Type:
  {S.Defs.miss(p, js) == True{} : Bool} & {Th.Names.has(js, Pg.Program.name.main()) == False{} : Bool} & {p == S.Defs.without(ds, js) : Defs()}

def Part(ds: Defs(), p: Defs()) -> Type:
  Sigma<Names(), js => Whole(ds, p, js)>

def not_true(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def if_right(b: Bool, +ds: Defs(), +js: Names(), e: {P.Part.is_whole(P.Defs.out(ds, V.Marks.of(js)), V.Marks.of(js)) == b : Bool}) ->
  Part(ds, P.Part.if(b, P.Defs.out(ds, V.Marks.of(js)), ds)):
  match b:
    case True{}:
      +s = V.Marks.of(js)
      +p = P.Defs.out(ds, s)
      +m = Pg.Program.name.main()
      +l = Bool.not(Y.Marks.has(m, s))
      +e = e
      (js, ((%clears_miss(p, js) : {_ == True{} : Bool}; K.and.r(l, P.Defs.clear(p, s), e)),
        (not_true(Th.Names.has(js, m), (%no_mark(js, m) : {_ == True{} : Bool}; K.and.l(l, P.Defs.clear(p, s), e))), out_without(ds, js))))
    case False{}:
      (Nil{}, (miss_none(ds), ({==}, Equal.sym(Defs(), S.Defs.without(ds, Nil{}), ds, without_none(ds)))))

def part_right(+ds: Defs()) -> Part(ds, P.Book.part(ds)):
  +js = P.Book.spare(ds)
  if_right(P.Part.is_whole(P.Defs.out(ds, V.Marks.of(js)), V.Marks.of(js)), ds, js, {==})
