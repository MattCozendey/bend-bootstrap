import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/live.bend as Lv
import ../../../Shared/proofs/kit.bend as K
import ./heads_typed.bend as Hd
import ../../../Shared/proofs/split.bend as By

# The live check in a book with heads
# ===================================
#
# The live check reads of the book only the order of the names. So a book with heads gives the same answer
# as each book with bodies in their place. The cases are made by a script from ../../../Theory/live.bend.

# The descent
# -----------
#
# It reads nothing of the book: these hold for any two books and any two indexes.

def guard_at(+x: Bk.Term, +ds: List<&2, Bk.Def>, +i: Nat, +ds2: List<&2, Bk.Def>, +i2: Nat, +cols: List<&2, Bool>, +tags: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>, +j: Nat, +path: List<&2, Bool>) -> {Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, x) == Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, x) : Bool}:
  match x:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, +T1}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, +A1, +B1}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, +A1, +B1}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, +T1}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, +P1, _}:
      {==}

def fields_same(+a: Bool, -b: Bool, e: {a == b : Bool}, -f: Unit -> Lv.Walked, -g: Unit -> Lv.Walked, ef: {f(Unit{}) == g(Unit{}) : Lv.Walked}) -> {Lv.Pat.walk.fields(a, f) == Lv.Pat.walk.fields(b, g) : Lv.Walked}:
  %e : {Lv.Pat.walk.fields(a, f) == Lv.Pat.walk.fields(_, g) : Lv.Walked}
  By.bool(a, a2 => {Lv.Pat.walk.fields(a2, f) == Lv.Pat.walk.fields(a2, g) : Lv.Walked}, {==}, ef)

def first_same(q: Bool, -f: Unit -> Lv.Walked, -g: Unit -> Lv.Walked, -a: Unit -> Bool, -b: Unit -> Bool, ef: {f(Unit{}) == g(Unit{}) : Lv.Walked}, ea: {a(Unit{}) == b(Unit{}) : Bool}) -> {Lv.Pat.walk.first(q, f, a) == Lv.Pat.walk.first(q, g, b) : Lv.Walked}:
  match q:
    case True{}:
      ef
    case False{}:
      Equal.cong(Bool, Lv.Walked, x => Lv.Walked.bool{x}, a(Unit{}), b(Unit{}), ea)

def pair_same(+a: Lv.Walked, -b: Lv.Walked, e: {a == b : Lv.Walked}, -path: List<&2, Bool>, -f: Cmp -> Lv.Walked, -g: Cmp -> Lv.Walked, ef: @+c: Cmp -> {f(c) == g(c) : Lv.Walked}) -> {Lv.Pat.walk.pair(a, path, f) == Lv.Pat.walk.pair(b, path, g) : Lv.Walked}:
  %e : {Lv.Pat.walk.pair(a, path, f) == Lv.Pat.walk.pair(_, path, g) : Lv.Walked}
  {\{Lv.Walked.cmp: \{GT: {==}; \{LT: ef(LT{}); \{EQ: ef(EQ{}); \{}}}}; \{Lv.Walked.bool: \{True: ef(EQ{}); \{False: {==}; \{}}}; \{Lv.Walked.bad: _ => {==}; \{}}}} : @w2: Lv.Walked -> {Lv.Pat.walk.pair(w2, path, f) == Lv.Pat.walk.pair(w2, path, g) : Lv.Walked}}(a)

def cmp_same(+a: Lv.Walked, -b: Lv.Walked, e: {a == b : Lv.Walked}, -f: List<&2, Bool> -> Lv.Walked, -g: List<&2, Bool> -> Lv.Walked, ef: @+p: List<&2, Bool> -> {f(p) == g(p) : Lv.Walked}) -> {Lv.Pat.walk.cmp(a, f) == Lv.Pat.walk.cmp(b, g) : Lv.Walked}:
  %e : {Lv.Pat.walk.cmp(a, f) == Lv.Pat.walk.cmp(_, g) : Lv.Walked}
  {\{Lv.Walked.cmp: _ => {==}; \{Lv.Walked.bool: _ => {==}; \{Lv.Walked.bad: +p2 => Equal.cong(Lv.Walked, Lv.Walked, x => Lv.Pat.walk.visited(x), f(p2), g(p2), ef(p2)); \{}}}} : @w2: Lv.Walked -> {Lv.Pat.walk.cmp(w2, f) == Lv.Pat.walk.cmp(w2, g) : Lv.Walked}}(a)

def found_go(w: Lv.Walked, -f: Unit -> Lv.Walked, -g: Unit -> Lv.Walked, ef: {f(Unit{}) == g(Unit{}) : Lv.Walked}) -> {Lv.Pat.walk.found(w, f) == Lv.Pat.walk.found(w, g) : Lv.Walked}:
  match w:
    case Lv.Walked.cmp{GT{}}:
      ef
    case Lv.Walked.cmp{LT{}}:
      {==}
    case Lv.Walked.cmp{EQ{}}:
      {==}
    case Lv.Walked.bad{_}:
      ef
    case Lv.Walked.bool{_}:
      ef

def found_same(+a: Lv.Walked, -b: Lv.Walked, e: {a == b : Lv.Walked}, -f: Unit -> Lv.Walked, -g: Unit -> Lv.Walked, ef: {f(Unit{}) == g(Unit{}) : Lv.Walked}) -> {Lv.Pat.walk.found(a, f) == Lv.Pat.walk.found(b, g) : Lv.Walked}:
  %e : {Lv.Pat.walk.found(a, f) == Lv.Pat.walk.found(_, g) : Lv.Walked}
  found_go(a, f, g, ef)

def visit_same(z: Bool, a: Unit -> Lv.Walked, -b: Unit -> Lv.Walked, -f: Unit -> Lv.Walked, -g: Unit -> Lv.Walked, ea: {a(Unit{}) == b(Unit{}) : Lv.Walked}, ef: {f(Unit{}) == g(Unit{}) : Lv.Walked}) -> {Lv.Pat.walk.visit(z, a, f) == Lv.Pat.walk.visit(z, b, g) : Lv.Walked}:
  match z:
    case True{}:
      ef
    case False{}:
      found_same(a(Unit{}), b(Unit{}), ea, f, g, ef)

def walk(+p: Lv.Pat, step: Nat, mode: Lv.Walk, +ds: List<&2, Bk.Def>, +i: Nat, +ds2: List<&2, Bk.Def>, +i2: Nat, +cols: List<&2, Bool>, +tags: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>, +j: Nat, +path: List<&2, Bool>, +x: Bk.Term) -> {Lv.Pat.walk(p, step, mode, Lv.Guard{ds, i, cols, tags, hits}, j, path, x) == Lv.Pat.walk(p, step, mode, Lv.Guard{ds2, i2, cols, tags, hits}, j, path, x) : Lv.Walked}:
  match p step mode x:
    case Lv.Pat.hole{} 0n Lv.Walk.cmp{} _:
      {==}
    case Lv.Pat.pair{_, _} 0n Lv.Walk.cmp{} _:
      {==}
    case Lv.Pat.hole{} 1n++z Lv.Walk.cmp{} +x:
      cmp_same(Lv.Pat.walk(Lv.Pat.hole{}, z, Lv.Walk.fields{}, Lv.Guard{ds, i, cols, tags, hits}, j, path, x), Lv.Pat.walk(Lv.Pat.hole{}, z, Lv.Walk.fields{}, Lv.Guard{ds2, i2, cols, tags, hits}, j, path, x), walk(Lv.Pat.hole{}, z, Lv.Walk.fields{}, ds, i, ds2, i2, cols, tags, hits, j, path, x), bad => Lv.Walked.bool{False{}}, bad => Lv.Walked.bool{False{}}, +p => {==})
    case Lv.Pat.pair{+a, +b} 1n++z Lv.Walk.cmp{} +x:
      cmp_same(Lv.Pat.walk(Lv.Pat.pair{a, b}, z, Lv.Walk.fields{}, Lv.Guard{ds, i, cols, tags, hits}, j, path, x), Lv.Pat.walk(Lv.Pat.pair{a, b}, z, Lv.Walk.fields{}, Lv.Guard{ds2, i2, cols, tags, hits}, j, path, x), walk(Lv.Pat.pair{a, b}, z, Lv.Walk.fields{}, ds, i, ds2, i2, cols, tags, hits, j, path, x),
        bad => Lv.Pat.walk(b, 0n, Lv.Walk.visit{bad}, Lv.Guard{ds, i, cols, tags, hits}, j, Con{True{}, path}, x), bad => Lv.Pat.walk(b, 0n, Lv.Walk.visit{bad}, Lv.Guard{ds2, i2, cols, tags, hits}, j, Con{True{}, path}, x), +bad => walk(b, 0n, Lv.Walk.visit{bad}, ds, i, ds2, i2, cols, tags, hits, j, Con{True{}, path}, x))
    case Lv.Pat.hole{} 0n Lv.Walk.visit{_} _:
      {==}
    case Lv.Pat.pair{+a, +b} 0n Lv.Walk.visit{+bad} +x:
      visit_same(Lv.Path.is_eq(bad, Con{False{}, path}), u => Lv.Pat.walk(a, 1n, Lv.Walk.cmp{}, Lv.Guard{ds, i, cols, tags, hits}, j, Con{False{}, path}, x), u => Lv.Pat.walk(a, 1n, Lv.Walk.cmp{}, Lv.Guard{ds2, i2, cols, tags, hits}, j, Con{False{}, path}, x), u => Lv.Pat.walk(b, 0n, Lv.Walk.visit{bad}, Lv.Guard{ds, i, cols, tags, hits}, j, Con{True{}, path}, x), u => Lv.Pat.walk(b, 0n, Lv.Walk.visit{bad}, Lv.Guard{ds2, i2, cols, tags, hits}, j, Con{True{}, path}, x), walk(a, 1n, Lv.Walk.cmp{}, ds, i, ds2, i2, cols, tags, hits, j, Con{False{}, path}, x), walk(b, 0n, Lv.Walk.visit{bad}, ds, i, ds2, i2, cols, tags, hits, j, Con{True{}, path}, x))
    case Lv.Pat.hole{} 0n Lv.Walk.fields{} +x:
      fields_same(Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, x), Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, x), guard_at(x, ds, i, ds2, i2, cols, tags, hits, j, path), u => Lv.Walked.bad{path}, u => Lv.Walked.bad{path}, {==})
    case Lv.Pat.pair{_, _} 0n Lv.Walk.fields{} Bk.Term.Var{+i1}:
      fields_same(Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, Bk.Term.Var{i1}), Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, Bk.Term.Var{i1}), guard_at(Bk.Term.Var{i1}, ds, i, ds2, i2, cols, tags, hits, j, path), u => Lv.Walked.bad{path}, u => Lv.Walked.bad{path}, {==})
    case Lv.Pat.pair{_, _} 0n Lv.Walk.fields{} Bk.Term.Ref{+k1}:
      fields_same(Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, Bk.Term.Ref{k1}), Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, Bk.Term.Ref{k1}), guard_at(Bk.Term.Ref{k1}, ds, i, ds2, i2, cols, tags, hits, j, path), u => Lv.Walked.bad{path}, u => Lv.Walked.bad{path}, {==})
    case Lv.Pat.pair{_, _} 0n Lv.Walk.fields{} Bk.Term.Ann{+x1, +T1}:
      fields_same(Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, Bk.Term.Ann{x1, T1}), Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, Bk.Term.Ann{x1, T1}), guard_at(Bk.Term.Ann{x1, T1}, ds, i, ds2, i2, cols, tags, hits, j, path), u => Lv.Walked.bad{path}, u => Lv.Walked.bad{path}, {==})
    case Lv.Pat.pair{_, _} 0n Lv.Walk.fields{} Bk.Term.Let{+q1, +v1, +f1}:
      fields_same(Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, Bk.Term.Let{q1, v1, f1}), Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, Bk.Term.Let{q1, v1, f1}), guard_at(Bk.Term.Let{q1, v1, f1}, ds, i, ds2, i2, cols, tags, hits, j, path), u => Lv.Walked.bad{path}, u => Lv.Walked.bad{path}, {==})
    case Lv.Pat.pair{_, _} 0n Lv.Walk.fields{} Bk.Term.Typ{+q1}:
      fields_same(Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, Bk.Term.Typ{q1}), Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, Bk.Term.Typ{q1}), guard_at(Bk.Term.Typ{q1}, ds, i, ds2, i2, cols, tags, hits, j, path), u => Lv.Walked.bad{path}, u => Lv.Walked.bad{path}, {==})
    case Lv.Pat.pair{_, _} 0n Lv.Walk.fields{} Bk.Term.Min{+a1, +b1}:
      fields_same(Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, Bk.Term.Min{a1, b1}), Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, Bk.Term.Min{a1, b1}), guard_at(Bk.Term.Min{a1, b1}, ds, i, ds2, i2, cols, tags, hits, j, path), u => Lv.Walked.bad{path}, u => Lv.Walked.bad{path}, {==})
    case Lv.Pat.pair{_, _} 0n Lv.Walk.fields{} Bk.Term.All{+q1, +A1, +B1}:
      fields_same(Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, Bk.Term.All{q1, A1, B1}), Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, Bk.Term.All{q1, A1, B1}), guard_at(Bk.Term.All{q1, A1, B1}, ds, i, ds2, i2, cols, tags, hits, j, path), u => Lv.Walked.bad{path}, u => Lv.Walked.bad{path}, {==})
    case Lv.Pat.pair{_, _} 0n Lv.Walk.fields{} Bk.Term.Lam{+q1, +f1}:
      fields_same(Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, Bk.Term.Lam{q1, f1}), Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, Bk.Term.Lam{q1, f1}), guard_at(Bk.Term.Lam{q1, f1}, ds, i, ds2, i2, cols, tags, hits, j, path), u => Lv.Walked.bad{path}, u => Lv.Walked.bad{path}, {==})
    case Lv.Pat.pair{_, _} 0n Lv.Walk.fields{} Bk.Term.App{+q1, +f1, +x1}:
      fields_same(Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, Bk.Term.App{q1, f1, x1}), Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, Bk.Term.App{q1, f1, x1}), guard_at(Bk.Term.App{q1, f1, x1}, ds, i, ds2, i2, cols, tags, hits, j, path), u => Lv.Walked.bad{path}, u => Lv.Walked.bad{path}, {==})
    case Lv.Pat.pair{_, _} 0n Lv.Walk.fields{} Bk.Term.Sig{+q1, +A1, +B1}:
      fields_same(Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, Bk.Term.Sig{q1, A1, B1}), Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, Bk.Term.Sig{q1, A1, B1}), guard_at(Bk.Term.Sig{q1, A1, B1}, ds, i, ds2, i2, cols, tags, hits, j, path), u => Lv.Walked.bad{path}, u => Lv.Walked.bad{path}, {==})
    case Lv.Pat.pair{_, _} 0n Lv.Walk.fields{} Bk.Term.Prj{+h1}:
      fields_same(Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, Bk.Term.Prj{h1}), Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, Bk.Term.Prj{h1}), guard_at(Bk.Term.Prj{h1}, ds, i, ds2, i2, cols, tags, hits, j, path), u => Lv.Walked.bad{path}, u => Lv.Walked.bad{path}, {==})
    case Lv.Pat.pair{_, _} 0n Lv.Walk.fields{} Bk.Term.Enu{+ks1}:
      fields_same(Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, Bk.Term.Enu{ks1}), Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, Bk.Term.Enu{ks1}), guard_at(Bk.Term.Enu{ks1}, ds, i, ds2, i2, cols, tags, hits, j, path), u => Lv.Walked.bad{path}, u => Lv.Walked.bad{path}, {==})
    case Lv.Pat.pair{_, _} 0n Lv.Walk.fields{} Bk.Term.Lab{+k1}:
      fields_same(Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, Bk.Term.Lab{k1}), Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, Bk.Term.Lab{k1}), guard_at(Bk.Term.Lab{k1}, ds, i, ds2, i2, cols, tags, hits, j, path), u => Lv.Walked.bad{path}, u => Lv.Walked.bad{path}, {==})
    case Lv.Pat.pair{_, _} 0n Lv.Walk.fields{} Bk.Term.Mat{+k1, +h1, +m1}:
      fields_same(Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, Bk.Term.Mat{k1, h1, m1}), Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, Bk.Term.Mat{k1, h1, m1}), guard_at(Bk.Term.Mat{k1, h1, m1}, ds, i, ds2, i2, cols, tags, hits, j, path), u => Lv.Walked.bad{path}, u => Lv.Walked.bad{path}, {==})
    case Lv.Pat.pair{_, _} 0n Lv.Walk.fields{} Bk.Term.Efq{}:
      fields_same(Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, Bk.Term.Efq{}), Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, Bk.Term.Efq{}), guard_at(Bk.Term.Efq{}, ds, i, ds2, i2, cols, tags, hits, j, path), u => Lv.Walked.bad{path}, u => Lv.Walked.bad{path}, {==})
    case Lv.Pat.pair{_, _} 0n Lv.Walk.fields{} Bk.Term.Eql{+a1, +b1, +T1}:
      fields_same(Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, Bk.Term.Eql{a1, b1, T1}), Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, Bk.Term.Eql{a1, b1, T1}), guard_at(Bk.Term.Eql{a1, b1, T1}, ds, i, ds2, i2, cols, tags, hits, j, path), u => Lv.Walked.bad{path}, u => Lv.Walked.bad{path}, {==})
    case Lv.Pat.pair{_, _} 0n Lv.Walk.fields{} Bk.Term.Rfl{}:
      fields_same(Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, Bk.Term.Rfl{}), Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, Bk.Term.Rfl{}), guard_at(Bk.Term.Rfl{}, ds, i, ds2, i2, cols, tags, hits, j, path), u => Lv.Walked.bad{path}, u => Lv.Walked.bad{path}, {==})
    case Lv.Pat.pair{_, _} 0n Lv.Walk.fields{} Bk.Term.Rwt{+e1, +P1, +f1}:
      fields_same(Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, Bk.Term.Rwt{e1, P1, f1}), Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, Bk.Term.Rwt{e1, P1, f1}), guard_at(Bk.Term.Rwt{e1, P1, f1}, ds, i, ds2, i2, cols, tags, hits, j, path), u => Lv.Walked.bad{path}, u => Lv.Walked.bad{path}, {==})
    case Lv.Pat.pair{+a, +b} 0n Lv.Walk.fields{} Bk.Term.Tup{+q, +xa, +xb}:
      fields_same(Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, Bk.Term.Tup{q, xa, xb}), Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, Bk.Term.Tup{q, xa, xb}), guard_at(Bk.Term.Tup{q, xa, xb}, ds, i, ds2, i2, cols, tags, hits, j, path), u => Lv.Pat.walk.pair(Lv.Pat.walk.first(Ev.Quan.live(q), v => Lv.Pat.walk(a, 1n, Lv.Walk.cmp{}, Lv.Guard{ds, i, cols, tags, hits}, j, Con{False{}, path}, xa), v => Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, Con{False{}, path}, xa)), Con{False{}, path}, c => Lv.Pat.walk.then(c, Lv.Pat.walk(b, 0n, mode, Lv.Guard{ds, i, cols, tags, hits}, j, Con{True{}, path}, xb))), u => Lv.Pat.walk.pair(Lv.Pat.walk.first(Ev.Quan.live(q), v => Lv.Pat.walk(a, 1n, Lv.Walk.cmp{}, Lv.Guard{ds2, i2, cols, tags, hits}, j, Con{False{}, path}, xa), v => Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, Con{False{}, path}, xa)), Con{False{}, path}, c => Lv.Pat.walk.then(c, Lv.Pat.walk(b, 0n, mode, Lv.Guard{ds2, i2, cols, tags, hits}, j, Con{True{}, path}, xb))),
        pair_same(Lv.Pat.walk.first(Ev.Quan.live(q), v => Lv.Pat.walk(a, 1n, Lv.Walk.cmp{}, Lv.Guard{ds, i, cols, tags, hits}, j, Con{False{}, path}, xa), v => Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, Con{False{}, path}, xa)), Lv.Pat.walk.first(Ev.Quan.live(q), v => Lv.Pat.walk(a, 1n, Lv.Walk.cmp{}, Lv.Guard{ds2, i2, cols, tags, hits}, j, Con{False{}, path}, xa), v => Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, Con{False{}, path}, xa)),
          first_same(Ev.Quan.live(q), v => Lv.Pat.walk(a, 1n, Lv.Walk.cmp{}, Lv.Guard{ds, i, cols, tags, hits}, j, Con{False{}, path}, xa), v => Lv.Pat.walk(a, 1n, Lv.Walk.cmp{}, Lv.Guard{ds2, i2, cols, tags, hits}, j, Con{False{}, path}, xa), v => Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, Con{False{}, path}, xa), v => Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, Con{False{}, path}, xa),
            walk(a, 1n, Lv.Walk.cmp{}, ds, i, ds2, i2, cols, tags, hits, j, Con{False{}, path}, xa), guard_at(xa, ds, i, ds2, i2, cols, tags, hits, j, Con{False{}, path})),
          Con{False{}, path}, c => Lv.Pat.walk.then(c, Lv.Pat.walk(b, 0n, mode, Lv.Guard{ds, i, cols, tags, hits}, j, Con{True{}, path}, xb)), c => Lv.Pat.walk.then(c, Lv.Pat.walk(b, 0n, mode, Lv.Guard{ds2, i2, cols, tags, hits}, j, Con{True{}, path}, xb)),
          +c => Equal.cong(Lv.Walked, Lv.Walked, x => Lv.Pat.walk.then(c, x), Lv.Pat.walk(b, 0n, mode, Lv.Guard{ds, i, cols, tags, hits}, j, Con{True{}, path}, xb), Lv.Pat.walk(b, 0n, mode, Lv.Guard{ds2, i2, cols, tags, hits}, j, Con{True{}, path}, xb), walk(b, 0n, mode, ds, i, ds2, i2, cols, tags, hits, j, Con{True{}, path}, xb))))
    case Lv.Pat.hole{} 1n+_ Lv.Walk.visit{_} _:
      {==}
    case Lv.Pat.pair{+a, +b} 1n+_ Lv.Walk.visit{+bad} +x:
      visit_same(Lv.Path.is_eq(bad, Con{False{}, path}), u => Lv.Pat.walk(a, 1n, Lv.Walk.cmp{}, Lv.Guard{ds, i, cols, tags, hits}, j, Con{False{}, path}, x), u => Lv.Pat.walk(a, 1n, Lv.Walk.cmp{}, Lv.Guard{ds2, i2, cols, tags, hits}, j, Con{False{}, path}, x), u => Lv.Pat.walk(b, 0n, Lv.Walk.visit{bad}, Lv.Guard{ds, i, cols, tags, hits}, j, Con{True{}, path}, x), u => Lv.Pat.walk(b, 0n, Lv.Walk.visit{bad}, Lv.Guard{ds2, i2, cols, tags, hits}, j, Con{True{}, path}, x), walk(a, 1n, Lv.Walk.cmp{}, ds, i, ds2, i2, cols, tags, hits, j, Con{False{}, path}, x), walk(b, 0n, Lv.Walk.visit{bad}, ds, i, ds2, i2, cols, tags, hits, j, Con{True{}, path}, x))
    case Lv.Pat.hole{} 1n+_ Lv.Walk.fields{} +x:
      fields_same(Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, x), Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, x), guard_at(x, ds, i, ds2, i2, cols, tags, hits, j, path), u => Lv.Walked.bad{path}, u => Lv.Walked.bad{path}, {==})
    case Lv.Pat.pair{_, _} 1n+_ Lv.Walk.fields{} Bk.Term.Var{+i1}:
      fields_same(Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, Bk.Term.Var{i1}), Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, Bk.Term.Var{i1}), guard_at(Bk.Term.Var{i1}, ds, i, ds2, i2, cols, tags, hits, j, path), u => Lv.Walked.bad{path}, u => Lv.Walked.bad{path}, {==})
    case Lv.Pat.pair{_, _} 1n+_ Lv.Walk.fields{} Bk.Term.Ref{+k1}:
      fields_same(Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, Bk.Term.Ref{k1}), Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, Bk.Term.Ref{k1}), guard_at(Bk.Term.Ref{k1}, ds, i, ds2, i2, cols, tags, hits, j, path), u => Lv.Walked.bad{path}, u => Lv.Walked.bad{path}, {==})
    case Lv.Pat.pair{_, _} 1n+_ Lv.Walk.fields{} Bk.Term.Ann{+x1, +T1}:
      fields_same(Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, Bk.Term.Ann{x1, T1}), Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, Bk.Term.Ann{x1, T1}), guard_at(Bk.Term.Ann{x1, T1}, ds, i, ds2, i2, cols, tags, hits, j, path), u => Lv.Walked.bad{path}, u => Lv.Walked.bad{path}, {==})
    case Lv.Pat.pair{_, _} 1n+_ Lv.Walk.fields{} Bk.Term.Let{+q1, +v1, +f1}:
      fields_same(Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, Bk.Term.Let{q1, v1, f1}), Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, Bk.Term.Let{q1, v1, f1}), guard_at(Bk.Term.Let{q1, v1, f1}, ds, i, ds2, i2, cols, tags, hits, j, path), u => Lv.Walked.bad{path}, u => Lv.Walked.bad{path}, {==})
    case Lv.Pat.pair{_, _} 1n+_ Lv.Walk.fields{} Bk.Term.Typ{+q1}:
      fields_same(Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, Bk.Term.Typ{q1}), Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, Bk.Term.Typ{q1}), guard_at(Bk.Term.Typ{q1}, ds, i, ds2, i2, cols, tags, hits, j, path), u => Lv.Walked.bad{path}, u => Lv.Walked.bad{path}, {==})
    case Lv.Pat.pair{_, _} 1n+_ Lv.Walk.fields{} Bk.Term.Min{+a1, +b1}:
      fields_same(Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, Bk.Term.Min{a1, b1}), Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, Bk.Term.Min{a1, b1}), guard_at(Bk.Term.Min{a1, b1}, ds, i, ds2, i2, cols, tags, hits, j, path), u => Lv.Walked.bad{path}, u => Lv.Walked.bad{path}, {==})
    case Lv.Pat.pair{_, _} 1n+_ Lv.Walk.fields{} Bk.Term.All{+q1, +A1, +B1}:
      fields_same(Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, Bk.Term.All{q1, A1, B1}), Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, Bk.Term.All{q1, A1, B1}), guard_at(Bk.Term.All{q1, A1, B1}, ds, i, ds2, i2, cols, tags, hits, j, path), u => Lv.Walked.bad{path}, u => Lv.Walked.bad{path}, {==})
    case Lv.Pat.pair{_, _} 1n+_ Lv.Walk.fields{} Bk.Term.Lam{+q1, +f1}:
      fields_same(Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, Bk.Term.Lam{q1, f1}), Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, Bk.Term.Lam{q1, f1}), guard_at(Bk.Term.Lam{q1, f1}, ds, i, ds2, i2, cols, tags, hits, j, path), u => Lv.Walked.bad{path}, u => Lv.Walked.bad{path}, {==})
    case Lv.Pat.pair{_, _} 1n+_ Lv.Walk.fields{} Bk.Term.App{+q1, +f1, +x1}:
      fields_same(Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, Bk.Term.App{q1, f1, x1}), Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, Bk.Term.App{q1, f1, x1}), guard_at(Bk.Term.App{q1, f1, x1}, ds, i, ds2, i2, cols, tags, hits, j, path), u => Lv.Walked.bad{path}, u => Lv.Walked.bad{path}, {==})
    case Lv.Pat.pair{_, _} 1n+_ Lv.Walk.fields{} Bk.Term.Sig{+q1, +A1, +B1}:
      fields_same(Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, Bk.Term.Sig{q1, A1, B1}), Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, Bk.Term.Sig{q1, A1, B1}), guard_at(Bk.Term.Sig{q1, A1, B1}, ds, i, ds2, i2, cols, tags, hits, j, path), u => Lv.Walked.bad{path}, u => Lv.Walked.bad{path}, {==})
    case Lv.Pat.pair{_, _} 1n+_ Lv.Walk.fields{} Bk.Term.Prj{+h1}:
      fields_same(Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, Bk.Term.Prj{h1}), Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, Bk.Term.Prj{h1}), guard_at(Bk.Term.Prj{h1}, ds, i, ds2, i2, cols, tags, hits, j, path), u => Lv.Walked.bad{path}, u => Lv.Walked.bad{path}, {==})
    case Lv.Pat.pair{_, _} 1n+_ Lv.Walk.fields{} Bk.Term.Enu{+ks1}:
      fields_same(Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, Bk.Term.Enu{ks1}), Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, Bk.Term.Enu{ks1}), guard_at(Bk.Term.Enu{ks1}, ds, i, ds2, i2, cols, tags, hits, j, path), u => Lv.Walked.bad{path}, u => Lv.Walked.bad{path}, {==})
    case Lv.Pat.pair{_, _} 1n+_ Lv.Walk.fields{} Bk.Term.Lab{+k1}:
      fields_same(Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, Bk.Term.Lab{k1}), Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, Bk.Term.Lab{k1}), guard_at(Bk.Term.Lab{k1}, ds, i, ds2, i2, cols, tags, hits, j, path), u => Lv.Walked.bad{path}, u => Lv.Walked.bad{path}, {==})
    case Lv.Pat.pair{_, _} 1n+_ Lv.Walk.fields{} Bk.Term.Mat{+k1, +h1, +m1}:
      fields_same(Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, Bk.Term.Mat{k1, h1, m1}), Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, Bk.Term.Mat{k1, h1, m1}), guard_at(Bk.Term.Mat{k1, h1, m1}, ds, i, ds2, i2, cols, tags, hits, j, path), u => Lv.Walked.bad{path}, u => Lv.Walked.bad{path}, {==})
    case Lv.Pat.pair{_, _} 1n+_ Lv.Walk.fields{} Bk.Term.Efq{}:
      fields_same(Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, Bk.Term.Efq{}), Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, Bk.Term.Efq{}), guard_at(Bk.Term.Efq{}, ds, i, ds2, i2, cols, tags, hits, j, path), u => Lv.Walked.bad{path}, u => Lv.Walked.bad{path}, {==})
    case Lv.Pat.pair{_, _} 1n+_ Lv.Walk.fields{} Bk.Term.Eql{+a1, +b1, +T1}:
      fields_same(Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, Bk.Term.Eql{a1, b1, T1}), Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, Bk.Term.Eql{a1, b1, T1}), guard_at(Bk.Term.Eql{a1, b1, T1}, ds, i, ds2, i2, cols, tags, hits, j, path), u => Lv.Walked.bad{path}, u => Lv.Walked.bad{path}, {==})
    case Lv.Pat.pair{_, _} 1n+_ Lv.Walk.fields{} Bk.Term.Rfl{}:
      fields_same(Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, Bk.Term.Rfl{}), Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, Bk.Term.Rfl{}), guard_at(Bk.Term.Rfl{}, ds, i, ds2, i2, cols, tags, hits, j, path), u => Lv.Walked.bad{path}, u => Lv.Walked.bad{path}, {==})
    case Lv.Pat.pair{_, _} 1n+_ Lv.Walk.fields{} Bk.Term.Rwt{+e1, +P1, +f1}:
      fields_same(Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, Bk.Term.Rwt{e1, P1, f1}), Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, Bk.Term.Rwt{e1, P1, f1}), guard_at(Bk.Term.Rwt{e1, P1, f1}, ds, i, ds2, i2, cols, tags, hits, j, path), u => Lv.Walked.bad{path}, u => Lv.Walked.bad{path}, {==})
    case Lv.Pat.pair{+a, +b} 1n+_ Lv.Walk.fields{} Bk.Term.Tup{+q, +xa, +xb}:
      fields_same(Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, Bk.Term.Tup{q, xa, xb}), Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, Bk.Term.Tup{q, xa, xb}), guard_at(Bk.Term.Tup{q, xa, xb}, ds, i, ds2, i2, cols, tags, hits, j, path), u => Lv.Pat.walk.pair(Lv.Pat.walk.first(Ev.Quan.live(q), v => Lv.Pat.walk(a, 1n, Lv.Walk.cmp{}, Lv.Guard{ds, i, cols, tags, hits}, j, Con{False{}, path}, xa), v => Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, Con{False{}, path}, xa)), Con{False{}, path}, c => Lv.Pat.walk.then(c, Lv.Pat.walk(b, 0n, mode, Lv.Guard{ds, i, cols, tags, hits}, j, Con{True{}, path}, xb))), u => Lv.Pat.walk.pair(Lv.Pat.walk.first(Ev.Quan.live(q), v => Lv.Pat.walk(a, 1n, Lv.Walk.cmp{}, Lv.Guard{ds2, i2, cols, tags, hits}, j, Con{False{}, path}, xa), v => Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, Con{False{}, path}, xa)), Con{False{}, path}, c => Lv.Pat.walk.then(c, Lv.Pat.walk(b, 0n, mode, Lv.Guard{ds2, i2, cols, tags, hits}, j, Con{True{}, path}, xb))),
        pair_same(Lv.Pat.walk.first(Ev.Quan.live(q), v => Lv.Pat.walk(a, 1n, Lv.Walk.cmp{}, Lv.Guard{ds, i, cols, tags, hits}, j, Con{False{}, path}, xa), v => Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, Con{False{}, path}, xa)), Lv.Pat.walk.first(Ev.Quan.live(q), v => Lv.Pat.walk(a, 1n, Lv.Walk.cmp{}, Lv.Guard{ds2, i2, cols, tags, hits}, j, Con{False{}, path}, xa), v => Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, Con{False{}, path}, xa)),
          first_same(Ev.Quan.live(q), v => Lv.Pat.walk(a, 1n, Lv.Walk.cmp{}, Lv.Guard{ds, i, cols, tags, hits}, j, Con{False{}, path}, xa), v => Lv.Pat.walk(a, 1n, Lv.Walk.cmp{}, Lv.Guard{ds2, i2, cols, tags, hits}, j, Con{False{}, path}, xa), v => Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, Con{False{}, path}, xa), v => Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, Con{False{}, path}, xa),
            walk(a, 1n, Lv.Walk.cmp{}, ds, i, ds2, i2, cols, tags, hits, j, Con{False{}, path}, xa), guard_at(xa, ds, i, ds2, i2, cols, tags, hits, j, Con{False{}, path})),
          Con{False{}, path}, c => Lv.Pat.walk.then(c, Lv.Pat.walk(b, 0n, mode, Lv.Guard{ds, i, cols, tags, hits}, j, Con{True{}, path}, xb)), c => Lv.Pat.walk.then(c, Lv.Pat.walk(b, 0n, mode, Lv.Guard{ds2, i2, cols, tags, hits}, j, Con{True{}, path}, xb)),
          +c => Equal.cong(Lv.Walked, Lv.Walked, x => Lv.Pat.walk.then(c, x), Lv.Pat.walk(b, 0n, mode, Lv.Guard{ds, i, cols, tags, hits}, j, Con{True{}, path}, xb), Lv.Pat.walk(b, 0n, mode, Lv.Guard{ds2, i2, cols, tags, hits}, j, Con{True{}, path}, xb), walk(b, 0n, mode, ds, i, ds2, i2, cols, tags, hits, j, Con{True{}, path}, xb))))

def pick_same(+c: Cmp, -d: Cmp, e: {c == d : Cmp}, -f: Unit -> Cmp, -g: Unit -> Cmp, ef: {f(Unit{}) == g(Unit{}) : Cmp}) -> {Lv.Arg.descend.pick(c, f) == Lv.Arg.descend.pick(d, g) : Cmp}:
  %e : {Lv.Arg.descend.pick(c, f) == Lv.Arg.descend.pick(_, g) : Cmp}
  By.cmp(c, c2 => {Lv.Arg.descend.pick(c2, f) == Lv.Arg.descend.pick(c2, g) : Cmp}, {==}, ef, {==})

def descend(xs: List<&2, Ev.Arg>, +ds: List<&2, Bk.Def>, +i: Nat, +ds2: List<&2, Bk.Def>, +i2: Nat, +cols: List<&2, Bool>, +tags: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>, +j: Nat) -> {Lv.Arg.descend(xs, Lv.Guard{ds, i, cols, tags, hits}, j) == Lv.Arg.descend(xs, Lv.Guard{ds2, i2, cols, tags, hits}, j) : Cmp}:
  match xs:
    case Nil{}:
      {==}
    case Con{Ev.Arg{+q, +x}, +rest}:
      pick_same(Lv.Arg.cmp(Lv.Guard{ds, i, cols, tags, hits}, j, Ev.Arg{q, x}), Lv.Arg.cmp(Lv.Guard{ds2, i2, cols, tags, hits}, j, Ev.Arg{q, x}), {\{Some: \{True: \{True: Equal.cong(Lv.Walked, Cmp, w => Lv.Walked.cmp(w), Lv.Pat.walk(Lv.Guard.pat(Lv.Guard{ds, i, cols, tags, hits}, j), 1n, Lv.Walk.cmp{}, Lv.Guard{ds, i, cols, tags, hits}, j, Nil{}, x), Lv.Pat.walk(Lv.Guard.pat(Lv.Guard{ds, i, cols, tags, hits}, j), 1n, Lv.Walk.cmp{}, Lv.Guard{ds2, i2, cols, tags, hits}, j, Nil{}, x), walk(Lv.Guard.pat(Lv.Guard{ds, i, cols, tags, hits}, j), 1n, Lv.Walk.cmp{}, ds, i, ds2, i2, cols, tags, hits, j, Nil{}, x)); \{False: {==}; \{}}}; \{False: \{False: {==}; \{True: {==}; \{}}}; \{}}}; \{None: \{True: {==}; \{False: {==}; \{}}}; \{}}} : @m2: Maybe<&2, Bool> -> @l2: Bool -> {Lv.Arg.cmp.of(m2, l2, u2 => Lv.Pat.cmp(Lv.Guard.pat(Lv.Guard{ds, i, cols, tags, hits}, j), Lv.Guard{ds, i, cols, tags, hits}, j, Nil{}, x)) == Lv.Arg.cmp.of(m2, l2, u2 => Lv.Pat.cmp(Lv.Guard.pat(Lv.Guard{ds2, i2, cols, tags, hits}, j), Lv.Guard{ds2, i2, cols, tags, hits}, j, Nil{}, x)) : Cmp}}(Lv.Cols.at(cols, j), Ev.Quan.live(q)), u => Lv.Arg.descend(rest, Lv.Guard{ds, i, cols, tags, hits}, 1n+j), u => Lv.Arg.descend(rest, Lv.Guard{ds2, i2, cols, tags, hits}, 1n+j), descend(rest, ds, i, ds2, i2, cols, tags, hits, 1n+j))

def index(ds: List<&2, Bk.Def>, ds2: List<&2, Bk.Def>, hd: Hd.Heads(ds, ds2), +k: List<&2, Word(8n)>) -> {Lv.Book.index(ds, k) == Lv.Book.index(ds2, k) : Maybe<&2, Nat>}:
  match ds ds2 hd:
    case Nil{} Nil{} _:
      {==}
    case Con{Bk.Def{+k1, T1, _, _}, +rest} Con{Bk.Def{_, T2, _, _}, +rest2} Tuple{ek, Tuple{_, Tuple{_, hd}}}:
      %ek : {Lv.Book.index.if(Sd.Name.is_eq(k1, k), Lv.Book.index(rest, k)) == Lv.Book.index.if(Sd.Name.is_eq(_, k), Lv.Book.index(rest2, k)) : Maybe<&2, Nat>}
      %index(rest, rest2, hd, k) : {Lv.Book.index.if(Sd.Name.is_eq(k1, k), Lv.Book.index(rest, k)) == Lv.Book.index.if(Sd.Name.is_eq(k1, k), _) : Maybe<&2, Nat>}
      {==}
    case Nil{} Con{_, _} hd:
      Empty.absurd({Lv.Book.index(ds, k) == Lv.Book.index(ds2, k) : Maybe<&2, Nat>}, hd)
    case Con{_, _} Nil{} hd:
      Empty.absurd({Lv.Book.index(ds, k) == Lv.Book.index(ds2, k) : Maybe<&2, Nat>}, hd)

def or_same(b: Bool, -f: Unit -> Bool, -g: Unit -> Bool, ef: {f(Unit{}) == g(Unit{}) : Bool}) -> {Lv.Bool.or_else(b, f) == Lv.Bool.or_else(b, g) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      ef

def at_same(m: Maybe<&2, Nat>, +i: Nat, -f: Unit -> Cmp, -g: Unit -> Cmp, ef: {f(Unit{}) == g(Unit{}) : Cmp}) -> {Lv.Term.called.at(m, i, f) == Lv.Term.called.at(m, i, g) : Bool}:
  match m:
    case None{}:
      {==}
    case Some{+n}:
      or_same(Nat.is_lt(n, i), u => Lv.Term.called.own(Nat.is_eq(n, i), f), u => Lv.Term.called.own(Nat.is_eq(n, i), g), By.bool(Nat.is_eq(n, i), b => {Lv.Term.called.own(b, f) == Lv.Term.called.own(b, g) : Bool}, Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), f(Unit{}), g(Unit{}), ef), {==}))

def head_same(t: Bk.Term, +xs: List<&2, Ev.Arg>, +ds: List<&2, Bk.Def>, +ds2: List<&2, Bk.Def>, +hd: Hd.Heads(ds, ds2), +i: Nat, +cols: List<&2, Bool>, +tags: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>) -> {Lv.Term.called.head(t, xs, Lv.Guard{ds, i, cols, tags, hits}) == Lv.Term.called.head(t, xs, Lv.Guard{ds2, i, cols, tags, hits}) : Bool}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{+k}:
      %index(ds, ds2, hd, k) : {Lv.Term.called.at(Lv.Book.index(ds, k), i, u => Lv.Arg.descend(xs, Lv.Guard{ds, i, cols, tags, hits}, 0n)) == Lv.Term.called.at(_, i, u => Lv.Arg.descend(xs, Lv.Guard{ds2, i, cols, tags, hits}, 0n)) : Bool}
      at_same(Lv.Book.index(ds, k), i, u => Lv.Arg.descend(xs, Lv.Guard{ds, i, cols, tags, hits}, 0n), u => Lv.Arg.descend(xs, Lv.Guard{ds2, i, cols, tags, hits}, 0n), descend(xs, ds, i, ds2, i, cols, tags, hits, 0n))
    case Bk.Term.Ann{_, T1}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, A1, B1}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, A1, B1}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, T1}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, P1, _}:
      {==}

def called(+t: Bk.Term, +ds: List<&2, Bk.Def>, +ds2: List<&2, Bk.Def>, +hd: Hd.Heads(ds, ds2), +i: Nat, +cols: List<&2, Bool>, +tags: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>) -> {Lv.Term.called(Lv.Guard{ds, i, cols, tags, hits}, t) == Lv.Term.called(Lv.Guard{ds2, i, cols, tags, hits}, t) : Bool}:
  head_same(Ev.Term.head(t), Ev.Term.args(t, Nil{}), ds, ds2, hd, i, cols, tags, hits)

def and_same(+a: Bool, -b: Bool, +c: Bool, -d: Bool, e: {a == b : Bool}, f: {c == d : Bool}) -> {Bool.and(a, c) == Bool.and(b, d) : Bool}:
  %e : {Bool.and(a, c) == Bool.and(_, d) : Bool}
  %f : {Bool.and(a, c) == Bool.and(a, _) : Bool}
  {==}

# The check
# ---------

def live(t: Bk.Term, +ds: List<&2, Bk.Def>, +ds2: List<&2, Bk.Def>, +hd: Hd.Heads(ds, ds2), +i: Nat, +cols: List<&2, Bool>, +tags: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>, +top: Bool) -> {Lv.Term.live(t, Lv.Guard{ds, i, cols, tags, hits}, top) == Lv.Term.live(t, Lv.Guard{ds2, i, cols, tags, hits}, top) : Bool}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{+k}:
      or_same(Bool.not(top), u => Lv.Term.called(Lv.Guard{ds, i, cols, tags, hits}, t), u => Lv.Term.called(Lv.Guard{ds2, i, cols, tags, hits}, t), called(t, ds, ds2, hd, i, cols, tags, hits))
    case Bk.Term.Ann{+x, +T}:
      live(x, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.Let{+q, +v, +f}:
      and_same(Bool.and(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(v, Lv.Guard{ds, i, cols, tags, hits}, True{}))), Bool.and(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(v, Lv.Guard{ds2, i, cols, tags, hits}, True{}))), Lv.Term.live(f, Lv.Guard{ds, i, cols, Con{None{}, tags}, hits}, True{}), Lv.Term.live(f, Lv.Guard{ds2, i, cols, Con{None{}, tags}, hits}, True{}), and_same(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(v, Lv.Guard{ds, i, cols, tags, hits}, True{})), Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(v, Lv.Guard{ds2, i, cols, tags, hits}, True{})), {==}, or_same(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(v, Lv.Guard{ds, i, cols, tags, hits}, True{}), u => Lv.Term.live(v, Lv.Guard{ds2, i, cols, tags, hits}, True{}), live(v, ds, ds2, hd, i, cols, tags, hits, True{}))), live(f, ds, ds2, hd, i, cols, Con{None{}, tags}, hits, True{}))
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{+a, +b}:
      and_same(Lv.Term.live(a, Lv.Guard{ds, i, cols, tags, hits}, True{}), Lv.Term.live(a, Lv.Guard{ds2, i, cols, tags, hits}, True{}), Lv.Term.live(b, Lv.Guard{ds, i, cols, tags, hits}, True{}), Lv.Term.live(b, Lv.Guard{ds2, i, cols, tags, hits}, True{}), live(a, ds, ds2, hd, i, cols, tags, hits, True{}), live(b, ds, ds2, hd, i, cols, tags, hits, True{}))
    case Bk.Term.All{_, A1, B1}:
      {==}
    case Bk.Term.Lam{+q, +f}:
      and_same(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Term.live(f, Lv.Guard{ds, i, cols, Con{None{}, tags}, hits}, True{}), Lv.Term.live(f, Lv.Guard{ds2, i, cols, Con{None{}, tags}, hits}, True{}), {==}, live(f, ds, ds2, hd, i, cols, Con{None{}, tags}, hits, True{}))
    case Bk.Term.App{+q, +f, +x}:
      and_same(Bool.and(Lv.Bool.or_else(Bool.not(top), u => Lv.Term.called(Lv.Guard{ds, i, cols, tags, hits}, t)), Lv.Term.live(f, Lv.Guard{ds, i, cols, tags, hits}, False{})), Bool.and(Lv.Bool.or_else(Bool.not(top), u => Lv.Term.called(Lv.Guard{ds2, i, cols, tags, hits}, t)), Lv.Term.live(f, Lv.Guard{ds2, i, cols, tags, hits}, False{})), Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(x, Lv.Guard{ds, i, cols, tags, hits}, True{})), Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(x, Lv.Guard{ds2, i, cols, tags, hits}, True{})), and_same(Lv.Bool.or_else(Bool.not(top), u => Lv.Term.called(Lv.Guard{ds, i, cols, tags, hits}, t)), Lv.Bool.or_else(Bool.not(top), u => Lv.Term.called(Lv.Guard{ds2, i, cols, tags, hits}, t)), Lv.Term.live(f, Lv.Guard{ds, i, cols, tags, hits}, False{}), Lv.Term.live(f, Lv.Guard{ds2, i, cols, tags, hits}, False{}), or_same(Bool.not(top), u => Lv.Term.called(Lv.Guard{ds, i, cols, tags, hits}, t), u => Lv.Term.called(Lv.Guard{ds2, i, cols, tags, hits}, t), called(t, ds, ds2, hd, i, cols, tags, hits)), live(f, ds, ds2, hd, i, cols, tags, hits, False{})), or_same(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(x, Lv.Guard{ds, i, cols, tags, hits}, True{}), u => Lv.Term.live(x, Lv.Guard{ds2, i, cols, tags, hits}, True{}), live(x, ds, ds2, hd, i, cols, tags, hits, True{})))
    case Bk.Term.Sig{_, A1, B1}:
      {==}
    case Bk.Term.Tup{+q, +a, +b}:
      and_same(Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(a, Lv.Guard{ds, i, cols, tags, hits}, True{})), Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(a, Lv.Guard{ds2, i, cols, tags, hits}, True{})), Lv.Term.live(b, Lv.Guard{ds, i, cols, tags, hits}, True{}), Lv.Term.live(b, Lv.Guard{ds2, i, cols, tags, hits}, True{}), or_same(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(a, Lv.Guard{ds, i, cols, tags, hits}, True{}), u => Lv.Term.live(a, Lv.Guard{ds2, i, cols, tags, hits}, True{}), live(a, ds, ds2, hd, i, cols, tags, hits, True{})), live(b, ds, ds2, hd, i, cols, tags, hits, True{}))
    case Bk.Term.Prj{+h}:
      live(h, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, +h, +m}:
      and_same(Lv.Term.live(h, Lv.Guard{ds, i, cols, tags, hits}, True{}), Lv.Term.live(h, Lv.Guard{ds2, i, cols, tags, hits}, True{}), Lv.Term.live(m, Lv.Guard{ds, i, cols, tags, hits}, True{}), Lv.Term.live(m, Lv.Guard{ds2, i, cols, tags, hits}, True{}), live(h, ds, ds2, hd, i, cols, tags, hits, True{}), live(m, ds, ds2, hd, i, cols, tags, hits, True{}))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, T1}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      and_same(Lv.Term.live(e, Lv.Guard{ds, i, cols, tags, hits}, True{}), Lv.Term.live(e, Lv.Guard{ds2, i, cols, tags, hits}, True{}), Lv.Term.live(f, Lv.Guard{ds, i, cols, tags, hits}, True{}), Lv.Term.live(f, Lv.Guard{ds2, i, cols, tags, hits}, True{}), live(e, ds, ds2, hd, i, cols, tags, hits, True{}), live(f, ds, ds2, hd, i, cols, tags, hits, True{}))

def tree_app(b: Bool, -f: Unit -> Bool, -f2: Unit -> Bool, -l: Unit -> Bool, -l2: Unit -> Bool, ef: {f(Unit{}) == f2(Unit{}) : Bool}, el: {l(Unit{}) == l2(Unit{}) : Bool}) -> {Lv.Term.tree.app(b, f, l) == Lv.Term.tree.app(b, f2, l2) : Bool}:
  match b:
    case True{}:
      ef
    case False{}:
      el

def tree(t: Bk.Term, +ds: List<&2, Bk.Def>, +ds2: List<&2, Bk.Def>, +hd: Hd.Heads(ds, ds2), +i: Nat, +cols: List<&2, Bool>, +tags: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>, +ps: List<&2, Maybe<&2, Lv.Piece>>) -> {Lv.Term.tree(t, Lv.Guard{ds, i, cols, tags, hits}, ps) == Lv.Term.tree(t, Lv.Guard{ds2, i, cols, tags, hits}, ps) : Bool}:
  match t ps:
    case Bk.Term.Lam{+q, +f} Nil{}:
      and_same(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Term.tree(f, Lv.Guard{ds, i, Lv.Cols.add(cols, Ev.Quan.live(q)), Con{Some{Lv.Piece{List.length(&2, Bool, cols), ps}}, tags}, hits}, ps), Lv.Term.tree(f, Lv.Guard{ds2, i, Lv.Cols.add(cols, Ev.Quan.live(q)), Con{Some{Lv.Piece{List.length(&2, Bool, cols), ps}}, tags}, hits}, ps), {==}, tree(f, ds, ds2, hd, i, Lv.Cols.add(cols, Ev.Quan.live(q)), Con{Some{Lv.Piece{List.length(&2, Bool, cols), ps}}, tags}, hits, ps))
    case Bk.Term.Lam{+q, +f} Con{+p1, +rest}:
      and_same(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Term.tree(f, Lv.Guard{ds, i, cols, Con{p1, tags}, hits}, rest), Lv.Term.tree(f, Lv.Guard{ds2, i, cols, Con{p1, tags}, hits}, rest), {==}, tree(f, ds, ds2, hd, i, cols, Con{p1, tags}, hits, rest))
    case Bk.Term.Prj{+h} Nil{}:
      tree(h, ds, ds2, hd, i, Lv.Cols.add(cols, True{}), tags, hits, Con{Lv.Piece.field(Some{Lv.Piece{List.length(&2, Bool, cols), ps}}, False{}), Con{Lv.Piece.field(Some{Lv.Piece{List.length(&2, Bool, cols), ps}}, True{}), ps}})
    case Bk.Term.Prj{+h} Con{+p1, +rest}:
      tree(h, ds, ds2, hd, i, cols, tags, hits, Con{Lv.Piece.field(p1, False{}), Con{Lv.Piece.field(p1, True{}), rest}})
    case Bk.Term.Mat{+k, +h, +m} Nil{}:
      and_same(Lv.Term.tree(h, Lv.Guard{ds, i, Lv.Cols.add(cols, True{}), tags, Con{Lv.Hit{List.length(&2, Bool, cols), ps, k}, hits}}, ps), Lv.Term.tree(h, Lv.Guard{ds2, i, Lv.Cols.add(cols, True{}), tags, Con{Lv.Hit{List.length(&2, Bool, cols), ps, k}, hits}}, ps), Lv.Term.tree(m, Lv.Guard{ds, i, Lv.Cols.add(cols, True{}), tags, hits}, Con{Some{Lv.Piece{List.length(&2, Bool, cols), ps}}, ps}), Lv.Term.tree(m, Lv.Guard{ds2, i, Lv.Cols.add(cols, True{}), tags, hits}, Con{Some{Lv.Piece{List.length(&2, Bool, cols), ps}}, ps}), tree(h, ds, ds2, hd, i, Lv.Cols.add(cols, True{}), tags, Con{Lv.Hit{List.length(&2, Bool, cols), ps, k}, hits}, ps), tree(m, ds, ds2, hd, i, Lv.Cols.add(cols, True{}), tags, hits, Con{Some{Lv.Piece{List.length(&2, Bool, cols), ps}}, ps}))
    case Bk.Term.Mat{_, +h, +m} Con{None{}, +rest}:
      and_same(Lv.Term.tree(h, Lv.Guard{ds, i, cols, tags, hits}, rest), Lv.Term.tree(h, Lv.Guard{ds2, i, cols, tags, hits}, rest), Lv.Term.tree(m, Lv.Guard{ds, i, cols, tags, hits}, ps), Lv.Term.tree(m, Lv.Guard{ds2, i, cols, tags, hits}, ps), tree(h, ds, ds2, hd, i, cols, tags, hits, rest), tree(m, ds, ds2, hd, i, cols, tags, hits, ps))
    case Bk.Term.Mat{+k, +h, +m} Con{Some{Lv.Piece{+pj, +pp}}, +rest}:
      and_same(Lv.Term.tree(h, Lv.Guard{ds, i, cols, tags, Con{Lv.Hit{pj, pp, k}, hits}}, rest), Lv.Term.tree(h, Lv.Guard{ds2, i, cols, tags, Con{Lv.Hit{pj, pp, k}, hits}}, rest), Lv.Term.tree(m, Lv.Guard{ds, i, cols, tags, hits}, ps), Lv.Term.tree(m, Lv.Guard{ds2, i, cols, tags, hits}, ps), tree(h, ds, ds2, hd, i, cols, tags, Con{Lv.Hit{pj, pp, k}, hits}, rest), tree(m, ds, ds2, hd, i, cols, tags, hits, ps))
    case Bk.Term.Var{+i1} +ps:
      live(t, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.Ref{+k1} +ps:
      live(t, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.Ann{+x1, +T1} +ps:
      live(t, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.Let{+q1, +v1, +f1} +ps:
      live(t, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.Typ{+q1} +ps:
      live(t, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.Min{+a1, +b1} +ps:
      live(t, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.All{+q1, +A1, +B1} +ps:
      live(t, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Var{+i1}} +ps:
      tree_app(Lv.Term.node(t), u => Lv.Term.tree(f, Lv.Guard{ds, i, cols, tags, hits}, Con{Lv.Tags.at(tags, i1), ps}), u => Lv.Term.tree(f, Lv.Guard{ds2, i, cols, tags, hits}, Con{Lv.Tags.at(tags, i1), ps}), u => Lv.Term.live(t, Lv.Guard{ds, i, cols, tags, hits}, True{}), u => Lv.Term.live(t, Lv.Guard{ds2, i, cols, tags, hits}, True{}), tree(f, ds, ds2, hd, i, cols, tags, hits, Con{Lv.Tags.at(tags, i1), ps}), live(t, ds, ds2, hd, i, cols, tags, hits, True{}))
    case Bk.Term.App{+q, +f, Bk.Term.Ref{+k1}} +ps:
      live(t, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Ann{+x1, +T1}} +ps:
      live(t, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Let{+q1, +v1, +f1}} +ps:
      live(t, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Typ{+q1}} +ps:
      live(t, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Min{+a1, +b1}} +ps:
      live(t, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.All{+q1, +A1, +B1}} +ps:
      live(t, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Lam{+q1, +f1}} +ps:
      live(t, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.App{+q1, +f1, +x1}} +ps:
      live(t, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Sig{+q1, +A1, +B1}} +ps:
      live(t, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Tup{+q1, +a1, +b1}} +ps:
      live(t, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Prj{+h1}} +ps:
      live(t, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Enu{+ks1}} +ps:
      live(t, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Lab{+k1}} +ps:
      live(t, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Mat{+k1, +h1, +m1}} +ps:
      live(t, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Efq{}} +ps:
      live(t, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Eql{+a1, +b1, +T1}} +ps:
      live(t, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Rfl{}} +ps:
      live(t, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.App{+q, +f, Bk.Term.Rwt{+e1, +P1, +f1}} +ps:
      live(t, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.Sig{+q1, +A1, +B1} +ps:
      live(t, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.Tup{+q1, +a1, +b1} +ps:
      live(t, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.Enu{+ks1} +ps:
      live(t, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.Lab{+k1} +ps:
      live(t, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.Efq{} +ps:
      {==}
    case Bk.Term.Eql{+a1, +b1, +T1} +ps:
      live(t, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.Rfl{} +ps:
      live(t, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.Rwt{+e1, +P1, +f1} +ps:
      live(t, ds, ds2, hd, i, cols, tags, hits, True{})

# a def is live in a book with heads when it is live with any bodies in their place, and the other way
def is_live(+ds: List<&2, Bk.Def>, +ds2: List<&2, Bk.Def>, +hd: Hd.Heads(ds, ds2), +i: Nat, +v: Bk.Term) -> {Lv.Def.is_live(ds, i, v) == Lv.Def.is_live(ds2, i, v) : Bool}:
  tree(v, ds, ds2, hd, i, Nil{}, Nil{}, Nil{}, Nil{})
