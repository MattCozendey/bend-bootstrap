import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Book/proofs/view_term.bend as Vt
import ../../../Eval/impl.bend as Ev
import ../../../Theory/live.bend as Lv
import ../../../Shared/proofs/kit.bend as K
import ./heads_typed.bend as Hd

# The live check in a book with heads
# ===================================
#
# The live check reads of the book only the order of the names. So a book with heads gives the same answer
# as each book with bodies in their place.

# The descent
# -----------

def guard_at(+x: Bk.Term, +ds: List<&2, Bk.Def>, +i: Nat, +ds2: List<&2, Bk.Def>, +i2: Nat, +cols: List<&2, Bool>, +tags: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>, +j: Nat, +path: List<&2, Bool>) -> {Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, x) == Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, x) : Bool}:
  Vt.term.at.f(0n, Bool, x, t => Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, t), t => Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, t), t => r => {r == Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, t) : Bool}, +_ => {==}, {==}, +_ => {==})

def fields_go(a: Bool, -f: Unit -> Lv.Walked, -g: Unit -> Lv.Walked, ef: {f(Unit{}) == g(Unit{}) : Lv.Walked}) -> {Lv.Pat.walk.fields(a, f) == Lv.Pat.walk.fields(a, g) : Lv.Walked}:
  match a:
    case True{}: {==}
    case False{}: ef

def fields_same(+a: Bool, -b: Bool, e: {a == b : Bool}, -f: Unit -> Lv.Walked, -g: Unit -> Lv.Walked, ef: {f(Unit{}) == g(Unit{}) : Lv.Walked}) -> {Lv.Pat.walk.fields(a, f) == Lv.Pat.walk.fields(b, g) : Lv.Walked}:
  %e : {Lv.Pat.walk.fields(a, f) == Lv.Pat.walk.fields(_, g) : Lv.Walked}
  fields_go(a, f, g, ef)

def first_same(q: Bool, -f: Unit -> Lv.Walked, -g: Unit -> Lv.Walked, -a: Unit -> Bool, -b: Unit -> Bool, ef: {f(Unit{}) == g(Unit{}) : Lv.Walked}, ea: {a(Unit{}) == b(Unit{}) : Bool}) -> {Lv.Pat.walk.first(q, f, a) == Lv.Pat.walk.first(q, g, b) : Lv.Walked}:
  match q:
    case True{}: ef
    case False{}: Equal.cong(Bool, Lv.Walked, x => Lv.Walked.bool{x}, a(Unit{}), b(Unit{}), ea)

def pair_go(w: Lv.Walked, -path: List<&2, Bool>, -f: Cmp -> Lv.Walked, -g: Cmp -> Lv.Walked, ef: @+c: Cmp -> {f(c) == g(c) : Lv.Walked}) -> {Lv.Pat.walk.pair(w, path, f) == Lv.Pat.walk.pair(w, path, g) : Lv.Walked}:
  match w:
    case Lv.Walked.cmp{GT{}}: {==}
    case Lv.Walked.cmp{LT{}}: ef(LT{})
    case Lv.Walked.cmp{EQ{}}: ef(EQ{})
    case Lv.Walked.bool{True{}}: ef(EQ{})
    case Lv.Walked.bool{False{}}: {==}
    case Lv.Walked.bad{_}: {==}

def pair_same(+a: Lv.Walked, -b: Lv.Walked, e: {a == b : Lv.Walked}, -path: List<&2, Bool>, -f: Cmp -> Lv.Walked, -g: Cmp -> Lv.Walked, ef: @+c: Cmp -> {f(c) == g(c) : Lv.Walked}) -> {Lv.Pat.walk.pair(a, path, f) == Lv.Pat.walk.pair(b, path, g) : Lv.Walked}:
  %e : {Lv.Pat.walk.pair(a, path, f) == Lv.Pat.walk.pair(_, path, g) : Lv.Walked}
  pair_go(a, path, f, g, ef)

def cmp_go(w: Lv.Walked, -f: List<&2, Bool> -> Lv.Walked, -g: List<&2, Bool> -> Lv.Walked, ef: @+p: List<&2, Bool> -> {f(p) == g(p) : Lv.Walked}) -> {Lv.Pat.walk.cmp(w, f) == Lv.Pat.walk.cmp(w, g) : Lv.Walked}:
  match w:
    case Lv.Walked.cmp{_}: {==}
    case Lv.Walked.bool{_}: {==}
    case Lv.Walked.bad{+p}: Equal.cong(Lv.Walked, Lv.Walked, x => Lv.Pat.walk.visited(x), f(p), g(p), ef(p))

def cmp_same(+a: Lv.Walked, -b: Lv.Walked, e: {a == b : Lv.Walked}, -f: List<&2, Bool> -> Lv.Walked, -g: List<&2, Bool> -> Lv.Walked, ef: @+p: List<&2, Bool> -> {f(p) == g(p) : Lv.Walked}) -> {Lv.Pat.walk.cmp(a, f) == Lv.Pat.walk.cmp(b, g) : Lv.Walked}:
  %e : {Lv.Pat.walk.cmp(a, f) == Lv.Pat.walk.cmp(_, g) : Lv.Walked}
  cmp_go(a, f, g, ef)

def found_go(w: Lv.Walked, -f: Unit -> Lv.Walked, -g: Unit -> Lv.Walked, ef: {f(Unit{}) == g(Unit{}) : Lv.Walked}) -> {Lv.Pat.walk.found(w, f) == Lv.Pat.walk.found(w, g) : Lv.Walked}:
  match w:
    case Lv.Walked.cmp{GT{}}: ef
    case Lv.Walked.cmp{LT{}}: {==}
    case Lv.Walked.cmp{EQ{}}: {==}
    case Lv.Walked.bad{_}: ef
    case Lv.Walked.bool{_}: ef

def found_same(+a: Lv.Walked, -b: Lv.Walked, e: {a == b : Lv.Walked}, -f: Unit -> Lv.Walked, -g: Unit -> Lv.Walked, ef: {f(Unit{}) == g(Unit{}) : Lv.Walked}) -> {Lv.Pat.walk.found(a, f) == Lv.Pat.walk.found(b, g) : Lv.Walked}:
  %e : {Lv.Pat.walk.found(a, f) == Lv.Pat.walk.found(_, g) : Lv.Walked}
  found_go(a, f, g, ef)

def visit_same(z: Bool, a: Unit -> Lv.Walked, -b: Unit -> Lv.Walked, -f: Unit -> Lv.Walked, -g: Unit -> Lv.Walked, ea: {a(Unit{}) == b(Unit{}) : Lv.Walked}, ef: {f(Unit{}) == g(Unit{}) : Lv.Walked}) -> {Lv.Pat.walk.visit(z, a, f) == Lv.Pat.walk.visit(z, b, g) : Lv.Walked}:
  match z:
    case True{}: ef
    case False{}: found_same(a(Unit{}), b(Unit{}), ea, f, g, ef)

def walk_fields(+a: Lv.Pat, +b: Lv.Pat, step: Nat, +ds: List<&2, Bk.Def>, +i: Nat, +ds2: List<&2, Bk.Def>, +i2: Nat, +cols: List<&2, Bool>, +tags: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>, +j: Nat, +path: List<&2, Bool>, +x: Bk.Term,
  ih_a: @+xa: Bk.Term -> {Lv.Pat.walk(a, 1n, Lv.Walk.cmp{}, Lv.Guard{ds, i, cols, tags, hits}, j, Con{False{}, path}, xa) == Lv.Pat.walk(a, 1n, Lv.Walk.cmp{}, Lv.Guard{ds2, i2, cols, tags, hits}, j, Con{False{}, path}, xa) : Lv.Walked},
  ih_b: @+xb: Bk.Term -> {Lv.Pat.walk(b, 0n, Lv.Walk.fields{}, Lv.Guard{ds, i, cols, tags, hits}, j, Con{True{}, path}, xb) == Lv.Pat.walk(b, 0n, Lv.Walk.fields{}, Lv.Guard{ds2, i2, cols, tags, hits}, j, Con{True{}, path}, xb) : Lv.Walked}
) -> {Lv.Pat.walk(Lv.Pat.pair{a, b}, step, Lv.Walk.fields{}, Lv.Guard{ds, i, cols, tags, hits}, j, path, x) == Lv.Pat.walk(Lv.Pat.pair{a, b}, step, Lv.Walk.fields{}, Lv.Guard{ds2, i2, cols, tags, hits}, j, path, x) : Lv.Walked}:
  match step:
    case 0n:
      +g1: Lv.Guard = Lv.Guard{ds, i, cols, tags, hits}
      +g2: Lv.Guard = Lv.Guard{ds2, i2, cols, tags, hits}
      Vt.term.at.f(10n, K.P2(Lv.Walked, Lv.Walked), x, u => (Lv.Pat.walk(Lv.Pat.pair{a, b}, 0n, Lv.Walk.fields{}, g1, j, path, u), Lv.Pat.walk(Lv.Pat.pair{a, b}, 0n, Lv.Walk.fields{}, g2, j, path, u)), u => (Lv.Pat.walk.fields(Lv.Guard.at(g1, j, path, u), _ => Lv.Walked.bad{path}), Lv.Pat.walk.fields(Lv.Guard.at(g2, j, path, u), _ => Lv.Walked.bad{path})), u => p => {K.p2.fst(Lv.Walked, Lv.Walked, p) == K.p2.snd(Lv.Walked, Lv.Walked, p) : Lv.Walked}, +u => fields_same(Lv.Guard.at(g1, j, path, u), Lv.Guard.at(g2, j, path, u), guard_at(u, ds, i, ds2, i2, cols, tags, hits, j, path), _ => Lv.Walked.bad{path}, _ => Lv.Walked.bad{path}, {==}), {==}, +q => +xa => +xb => fields_same(Lv.Guard.at(g1, j, path, Bk.Term.Tup{q, xa, xb}), Lv.Guard.at(g2, j, path, Bk.Term.Tup{q, xa, xb}), guard_at(Bk.Term.Tup{q, xa, xb}, ds, i, ds2, i2, cols, tags, hits, j, path), _ => Lv.Pat.walk.pair(Lv.Pat.walk.first(Ev.Quan.live(q), _ => Lv.Pat.walk(a, 1n, Lv.Walk.cmp{}, g1, j, Con{False{}, path}, xa), _ => Lv.Guard.at(g1, j, Con{False{}, path}, xa)), Con{False{}, path}, c => Lv.Pat.walk.then(c, Lv.Pat.walk(b, 0n, Lv.Walk.fields{}, g1, j, Con{True{}, path}, xb))), _ => Lv.Pat.walk.pair(Lv.Pat.walk.first(Ev.Quan.live(q), _ => Lv.Pat.walk(a, 1n, Lv.Walk.cmp{}, g2, j, Con{False{}, path}, xa), _ => Lv.Guard.at(g2, j, Con{False{}, path}, xa)), Con{False{}, path}, c => Lv.Pat.walk.then(c, Lv.Pat.walk(b, 0n, Lv.Walk.fields{}, g2, j, Con{True{}, path}, xb))), pair_same(Lv.Pat.walk.first(Ev.Quan.live(q), _ => Lv.Pat.walk(a, 1n, Lv.Walk.cmp{}, g1, j, Con{False{}, path}, xa), _ => Lv.Guard.at(g1, j, Con{False{}, path}, xa)), Lv.Pat.walk.first(Ev.Quan.live(q), _ => Lv.Pat.walk(a, 1n, Lv.Walk.cmp{}, g2, j, Con{False{}, path}, xa), _ => Lv.Guard.at(g2, j, Con{False{}, path}, xa)), first_same(Ev.Quan.live(q), _ => Lv.Pat.walk(a, 1n, Lv.Walk.cmp{}, g1, j, Con{False{}, path}, xa), _ => Lv.Pat.walk(a, 1n, Lv.Walk.cmp{}, g2, j, Con{False{}, path}, xa), _ => Lv.Guard.at(g1, j, Con{False{}, path}, xa), _ => Lv.Guard.at(g2, j, Con{False{}, path}, xa), ih_a(xa), guard_at(xa, ds, i, ds2, i2, cols, tags, hits, j, Con{False{}, path})), Con{False{}, path}, c => Lv.Pat.walk.then(c, Lv.Pat.walk(b, 0n, Lv.Walk.fields{}, g1, j, Con{True{}, path}, xb)), c => Lv.Pat.walk.then(c, Lv.Pat.walk(b, 0n, Lv.Walk.fields{}, g2, j, Con{True{}, path}, xb)), +c => Equal.cong(Lv.Walked, Lv.Walked, v => Lv.Pat.walk.then(c, v), Lv.Pat.walk(b, 0n, Lv.Walk.fields{}, g1, j, Con{True{}, path}, xb), Lv.Pat.walk(b, 0n, Lv.Walk.fields{}, g2, j, Con{True{}, path}, xb), ih_b(xb)))))
    case 1n++z:
      +g1: Lv.Guard = Lv.Guard{ds, i, cols, tags, hits}
      +g2: Lv.Guard = Lv.Guard{ds2, i2, cols, tags, hits}
      Vt.term.at.f(10n, K.P2(Lv.Walked, Lv.Walked), x, u => (Lv.Pat.walk(Lv.Pat.pair{a, b}, 1n+z, Lv.Walk.fields{}, g1, j, path, u), Lv.Pat.walk(Lv.Pat.pair{a, b}, 1n+z, Lv.Walk.fields{}, g2, j, path, u)), u => (Lv.Pat.walk.fields(Lv.Guard.at(g1, j, path, u), _ => Lv.Walked.bad{path}), Lv.Pat.walk.fields(Lv.Guard.at(g2, j, path, u), _ => Lv.Walked.bad{path})), u => p => {K.p2.fst(Lv.Walked, Lv.Walked, p) == K.p2.snd(Lv.Walked, Lv.Walked, p) : Lv.Walked}, +u => fields_same(Lv.Guard.at(g1, j, path, u), Lv.Guard.at(g2, j, path, u), guard_at(u, ds, i, ds2, i2, cols, tags, hits, j, path), _ => Lv.Walked.bad{path}, _ => Lv.Walked.bad{path}, {==}), {==}, +q => +xa => +xb => fields_same(Lv.Guard.at(g1, j, path, Bk.Term.Tup{q, xa, xb}), Lv.Guard.at(g2, j, path, Bk.Term.Tup{q, xa, xb}), guard_at(Bk.Term.Tup{q, xa, xb}, ds, i, ds2, i2, cols, tags, hits, j, path), _ => Lv.Pat.walk.pair(Lv.Pat.walk.first(Ev.Quan.live(q), _ => Lv.Pat.walk(a, 1n, Lv.Walk.cmp{}, g1, j, Con{False{}, path}, xa), _ => Lv.Guard.at(g1, j, Con{False{}, path}, xa)), Con{False{}, path}, c => Lv.Pat.walk.then(c, Lv.Pat.walk(b, 0n, Lv.Walk.fields{}, g1, j, Con{True{}, path}, xb))), _ => Lv.Pat.walk.pair(Lv.Pat.walk.first(Ev.Quan.live(q), _ => Lv.Pat.walk(a, 1n, Lv.Walk.cmp{}, g2, j, Con{False{}, path}, xa), _ => Lv.Guard.at(g2, j, Con{False{}, path}, xa)), Con{False{}, path}, c => Lv.Pat.walk.then(c, Lv.Pat.walk(b, 0n, Lv.Walk.fields{}, g2, j, Con{True{}, path}, xb))), pair_same(Lv.Pat.walk.first(Ev.Quan.live(q), _ => Lv.Pat.walk(a, 1n, Lv.Walk.cmp{}, g1, j, Con{False{}, path}, xa), _ => Lv.Guard.at(g1, j, Con{False{}, path}, xa)), Lv.Pat.walk.first(Ev.Quan.live(q), _ => Lv.Pat.walk(a, 1n, Lv.Walk.cmp{}, g2, j, Con{False{}, path}, xa), _ => Lv.Guard.at(g2, j, Con{False{}, path}, xa)), first_same(Ev.Quan.live(q), _ => Lv.Pat.walk(a, 1n, Lv.Walk.cmp{}, g1, j, Con{False{}, path}, xa), _ => Lv.Pat.walk(a, 1n, Lv.Walk.cmp{}, g2, j, Con{False{}, path}, xa), _ => Lv.Guard.at(g1, j, Con{False{}, path}, xa), _ => Lv.Guard.at(g2, j, Con{False{}, path}, xa), ih_a(xa), guard_at(xa, ds, i, ds2, i2, cols, tags, hits, j, Con{False{}, path})), Con{False{}, path}, c => Lv.Pat.walk.then(c, Lv.Pat.walk(b, 0n, Lv.Walk.fields{}, g1, j, Con{True{}, path}, xb)), c => Lv.Pat.walk.then(c, Lv.Pat.walk(b, 0n, Lv.Walk.fields{}, g2, j, Con{True{}, path}, xb)), +c => Equal.cong(Lv.Walked, Lv.Walked, v => Lv.Pat.walk.then(c, v), Lv.Pat.walk(b, 0n, Lv.Walk.fields{}, g1, j, Con{True{}, path}, xb), Lv.Pat.walk(b, 0n, Lv.Walk.fields{}, g2, j, Con{True{}, path}, xb), ih_b(xb)))))

def walk(+p: Lv.Pat, step: Nat, mode: Lv.Walk, +ds: List<&2, Bk.Def>, +i: Nat, +ds2: List<&2, Bk.Def>, +i2: Nat, +cols: List<&2, Bool>, +tags: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>, +j: Nat, +path: List<&2, Bool>, +x: Bk.Term) -> {Lv.Pat.walk(p, step, mode, Lv.Guard{ds, i, cols, tags, hits}, j, path, x) == Lv.Pat.walk(p, step, mode, Lv.Guard{ds2, i2, cols, tags, hits}, j, path, x) : Lv.Walked}:
  match p step mode:
    case Lv.Pat.hole{} 0n Lv.Walk.cmp{}: {==}
    case Lv.Pat.pair{_, _} 0n Lv.Walk.cmp{}: {==}
    case Lv.Pat.hole{} 1n++z Lv.Walk.cmp{}: cmp_same(Lv.Pat.walk(Lv.Pat.hole{}, z, Lv.Walk.fields{}, Lv.Guard{ds, i, cols, tags, hits}, j, path, x), Lv.Pat.walk(Lv.Pat.hole{}, z, Lv.Walk.fields{}, Lv.Guard{ds2, i2, cols, tags, hits}, j, path, x), walk(Lv.Pat.hole{}, z, Lv.Walk.fields{}, ds, i, ds2, i2, cols, tags, hits, j, path, x), _ => Lv.Walked.bool{False{}}, _ => Lv.Walked.bool{False{}}, +_ => {==})
    case Lv.Pat.pair{+a, +b} 1n++z Lv.Walk.cmp{}: cmp_same(Lv.Pat.walk(Lv.Pat.pair{a, b}, z, Lv.Walk.fields{}, Lv.Guard{ds, i, cols, tags, hits}, j, path, x), Lv.Pat.walk(Lv.Pat.pair{a, b}, z, Lv.Walk.fields{}, Lv.Guard{ds2, i2, cols, tags, hits}, j, path, x), walk(Lv.Pat.pair{a, b}, z, Lv.Walk.fields{}, ds, i, ds2, i2, cols, tags, hits, j, path, x), bad => Lv.Pat.walk(b, 0n, Lv.Walk.visit{bad}, Lv.Guard{ds, i, cols, tags, hits}, j, Con{True{}, path}, x), bad => Lv.Pat.walk(b, 0n, Lv.Walk.visit{bad}, Lv.Guard{ds2, i2, cols, tags, hits}, j, Con{True{}, path}, x), +bad => walk(b, 0n, Lv.Walk.visit{bad}, ds, i, ds2, i2, cols, tags, hits, j, Con{True{}, path}, x))
    case Lv.Pat.hole{} 0n Lv.Walk.visit{_}: {==}
    case Lv.Pat.hole{} 1n+_ Lv.Walk.visit{_}: {==}
    case Lv.Pat.pair{+a, +b} 0n Lv.Walk.visit{+bad}: visit_same(Lv.Path.is_eq(bad, Con{False{}, path}), _ => Lv.Pat.walk(a, 1n, Lv.Walk.cmp{}, Lv.Guard{ds, i, cols, tags, hits}, j, Con{False{}, path}, x), _ => Lv.Pat.walk(a, 1n, Lv.Walk.cmp{}, Lv.Guard{ds2, i2, cols, tags, hits}, j, Con{False{}, path}, x), _ => Lv.Pat.walk(b, 0n, Lv.Walk.visit{bad}, Lv.Guard{ds, i, cols, tags, hits}, j, Con{True{}, path}, x), _ => Lv.Pat.walk(b, 0n, Lv.Walk.visit{bad}, Lv.Guard{ds2, i2, cols, tags, hits}, j, Con{True{}, path}, x), walk(a, 1n, Lv.Walk.cmp{}, ds, i, ds2, i2, cols, tags, hits, j, Con{False{}, path}, x), walk(b, 0n, Lv.Walk.visit{bad}, ds, i, ds2, i2, cols, tags, hits, j, Con{True{}, path}, x))
    case Lv.Pat.pair{+a, +b} 1n+_ Lv.Walk.visit{+bad}: visit_same(Lv.Path.is_eq(bad, Con{False{}, path}), _ => Lv.Pat.walk(a, 1n, Lv.Walk.cmp{}, Lv.Guard{ds, i, cols, tags, hits}, j, Con{False{}, path}, x), _ => Lv.Pat.walk(a, 1n, Lv.Walk.cmp{}, Lv.Guard{ds2, i2, cols, tags, hits}, j, Con{False{}, path}, x), _ => Lv.Pat.walk(b, 0n, Lv.Walk.visit{bad}, Lv.Guard{ds, i, cols, tags, hits}, j, Con{True{}, path}, x), _ => Lv.Pat.walk(b, 0n, Lv.Walk.visit{bad}, Lv.Guard{ds2, i2, cols, tags, hits}, j, Con{True{}, path}, x), walk(a, 1n, Lv.Walk.cmp{}, ds, i, ds2, i2, cols, tags, hits, j, Con{False{}, path}, x), walk(b, 0n, Lv.Walk.visit{bad}, ds, i, ds2, i2, cols, tags, hits, j, Con{True{}, path}, x))
    case Lv.Pat.hole{} 0n Lv.Walk.fields{}: fields_same(Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, x), Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, x), guard_at(x, ds, i, ds2, i2, cols, tags, hits, j, path), _ => Lv.Walked.bad{path}, _ => Lv.Walked.bad{path}, {==})
    case Lv.Pat.hole{} 1n+_ Lv.Walk.fields{}: fields_same(Lv.Guard.at(Lv.Guard{ds, i, cols, tags, hits}, j, path, x), Lv.Guard.at(Lv.Guard{ds2, i2, cols, tags, hits}, j, path, x), guard_at(x, ds, i, ds2, i2, cols, tags, hits, j, path), _ => Lv.Walked.bad{path}, _ => Lv.Walked.bad{path}, {==})
    case Lv.Pat.pair{+a, +b} 0n Lv.Walk.fields{}: walk_fields(a, b, 0n, ds, i, ds2, i2, cols, tags, hits, j, path, x, +xa => walk(a, 1n, Lv.Walk.cmp{}, ds, i, ds2, i2, cols, tags, hits, j, Con{False{}, path}, xa), +xb => walk(b, 0n, Lv.Walk.fields{}, ds, i, ds2, i2, cols, tags, hits, j, Con{True{}, path}, xb))
    case Lv.Pat.pair{+a, +b} 1n++z Lv.Walk.fields{}: walk_fields(a, b, 1n+z, ds, i, ds2, i2, cols, tags, hits, j, path, x, +xa => walk(a, 1n, Lv.Walk.cmp{}, ds, i, ds2, i2, cols, tags, hits, j, Con{False{}, path}, xa), +xb => walk(b, 0n, Lv.Walk.fields{}, ds, i, ds2, i2, cols, tags, hits, j, Con{True{}, path}, xb))

def of_same(m: Maybe<&2, Bool>, l: Bool, -f: Unit -> Cmp, -g: Unit -> Cmp, ef: {f(Unit{}) == g(Unit{}) : Cmp}) -> {Lv.Arg.cmp.of(m, l, f) == Lv.Arg.cmp.of(m, l, g) : Cmp}:
  match m l:
    case Some{True{}} True{}: ef
    case Some{True{}} False{}: {==}
    case Some{False{}} False{}: {==}
    case Some{False{}} True{}: {==}
    case None{} True{}: {==}
    case None{} False{}: {==}

def arg_same(+q: Bk.Quan, +x: Bk.Term, +ds: List<&2, Bk.Def>, +i: Nat, +ds2: List<&2, Bk.Def>, +i2: Nat, +cols: List<&2, Bool>, +tags: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>, +j: Nat) -> {Lv.Arg.cmp(Lv.Guard{ds, i, cols, tags, hits}, j, Ev.Arg{q, x}) == Lv.Arg.cmp(Lv.Guard{ds2, i2, cols, tags, hits}, j, Ev.Arg{q, x}) : Cmp}:
  of_same(Lv.Cols.at(cols, j), Ev.Quan.live(q), _ => Lv.Pat.cmp(Lv.Guard.pat(Lv.Guard{ds, i, cols, tags, hits}, j), Lv.Guard{ds, i, cols, tags, hits}, j, Nil{}, x), _ => Lv.Pat.cmp(Lv.Guard.pat(Lv.Guard{ds2, i2, cols, tags, hits}, j), Lv.Guard{ds2, i2, cols, tags, hits}, j, Nil{}, x), Equal.cong(Lv.Walked, Cmp, w => Lv.Walked.cmp(w), Lv.Pat.walk(Lv.Guard.pat(Lv.Guard{ds, i, cols, tags, hits}, j), 1n, Lv.Walk.cmp{}, Lv.Guard{ds, i, cols, tags, hits}, j, Nil{}, x), Lv.Pat.walk(Lv.Guard.pat(Lv.Guard{ds2, i2, cols, tags, hits}, j), 1n, Lv.Walk.cmp{}, Lv.Guard{ds2, i2, cols, tags, hits}, j, Nil{}, x), walk(Lv.Guard.pat(Lv.Guard{ds, i, cols, tags, hits}, j), 1n, Lv.Walk.cmp{}, ds, i, ds2, i2, cols, tags, hits, j, Nil{}, x)))

def pick_go(c: Cmp, -f: Unit -> Cmp, -g: Unit -> Cmp, ef: {f(Unit{}) == g(Unit{}) : Cmp}) -> {Lv.Arg.descend.pick(c, f) == Lv.Arg.descend.pick(c, g) : Cmp}:
  match c:
    case EQ{}: ef
    case LT{}: {==}
    case GT{}: {==}

def pick_same(+c: Cmp, -d: Cmp, e: {c == d : Cmp}, -f: Unit -> Cmp, -g: Unit -> Cmp, ef: {f(Unit{}) == g(Unit{}) : Cmp}) -> {Lv.Arg.descend.pick(c, f) == Lv.Arg.descend.pick(d, g) : Cmp}:
  %e : {Lv.Arg.descend.pick(c, f) == Lv.Arg.descend.pick(_, g) : Cmp}
  pick_go(c, f, g, ef)

def descend(xs: List<&2, Ev.Arg>, +ds: List<&2, Bk.Def>, +i: Nat, +ds2: List<&2, Bk.Def>, +i2: Nat, +cols: List<&2, Bool>, +tags: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>, +j: Nat) -> {Lv.Arg.descend(xs, Lv.Guard{ds, i, cols, tags, hits}, j) == Lv.Arg.descend(xs, Lv.Guard{ds2, i2, cols, tags, hits}, j) : Cmp}:
  match xs:
    case Nil{}: {==}
    case Con{Ev.Arg{+q, +x}, +rest}: pick_same(Lv.Arg.cmp(Lv.Guard{ds, i, cols, tags, hits}, j, Ev.Arg{q, x}), Lv.Arg.cmp(Lv.Guard{ds2, i2, cols, tags, hits}, j, Ev.Arg{q, x}), arg_same(q, x, ds, i, ds2, i2, cols, tags, hits, j), _ => Lv.Arg.descend(rest, Lv.Guard{ds, i, cols, tags, hits}, 1n+j), _ => Lv.Arg.descend(rest, Lv.Guard{ds2, i2, cols, tags, hits}, 1n+j), descend(rest, ds, i, ds2, i2, cols, tags, hits, 1n+j))

# Calls
# -----

def index_go(b: Bool, -m: Maybe<&2, Nat>, -m2: Maybe<&2, Nat>, e: {m == m2 : Maybe<&2, Nat>}) -> {Lv.Book.index.if(b, m) == Lv.Book.index.if(b, m2) : Maybe<&2, Nat>}:
  %e : {Lv.Book.index.if(b, m) == Lv.Book.index.if(b, _) : Maybe<&2, Nat>}
  {==}

def index(ds: List<&2, Bk.Def>, ds2: List<&2, Bk.Def>, hd: Hd.Heads(ds, ds2), +k: List<&2, Word(8n)>) -> {Lv.Book.index(ds, k) == Lv.Book.index(ds2, k) : Maybe<&2, Nat>}:
  match ds ds2 hd:
    case Nil{} Nil{} _: {==}
    case Con{Bk.Def{+k1, _, _, _}, +rest} Con{Bk.Def{+k2, _, _, _}, +rest2} Tuple{ek, Tuple{_, Tuple{_, hd}}}: %ek : {Lv.Book.index.if(Sd.Name.is_eq(k1, k), Lv.Book.index(rest, k)) == Lv.Book.index.if(Sd.Name.is_eq(_, k), Lv.Book.index(rest2, k)) : Maybe<&2, Nat>}; index_go(Sd.Name.is_eq(k1, k), Lv.Book.index(rest, k), Lv.Book.index(rest2, k), index(rest, rest2, hd, k))
    case Nil{} Con{+d, +r} hd: Empty.absurd({Lv.Book.index(Nil{}, k) == Lv.Book.index(Con{d, r}, k) : Maybe<&2, Nat>}, hd)
    case Con{+d, +r} Nil{} hd: Empty.absurd({Lv.Book.index(Con{d, r}, k) == Lv.Book.index(Nil{}, k) : Maybe<&2, Nat>}, hd)

def own_same(b: Bool, -f: Unit -> Cmp, -g: Unit -> Cmp, ef: {f(Unit{}) == g(Unit{}) : Cmp}) -> {Lv.Term.called.own(b, f) == Lv.Term.called.own(b, g) : Bool}:
  match b:
    case True{}: Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), f(Unit{}), g(Unit{}), ef)
    case False{}: {==}

def or_same(b: Bool, -f: Unit -> Bool, -g: Unit -> Bool, ef: {f(Unit{}) == g(Unit{}) : Bool}) -> {Lv.Bool.or_else(b, f) == Lv.Bool.or_else(b, g) : Bool}:
  match b:
    case True{}: {==}
    case False{}: ef

def at_same(m: Maybe<&2, Nat>, +i: Nat, -f: Unit -> Cmp, -g: Unit -> Cmp, ef: {f(Unit{}) == g(Unit{}) : Cmp}) -> {Lv.Term.called.at(m, i, f) == Lv.Term.called.at(m, i, g) : Bool}:
  match m:
    case None{}: {==}
    case Some{+n}: or_same(Nat.is_lt(n, i), _ => Lv.Term.called.own(Nat.is_eq(n, i), f), _ => Lv.Term.called.own(Nat.is_eq(n, i), g), own_same(Nat.is_eq(n, i), f, g, ef))

def head_same(t: Bk.Term, +xs: List<&2, Ev.Arg>, +ds: List<&2, Bk.Def>, +ds2: List<&2, Bk.Def>, +hd: Hd.Heads(ds, ds2), +i: Nat, +cols: List<&2, Bool>, +tags: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>) -> {Lv.Term.called.head(t, xs, Lv.Guard{ds, i, cols, tags, hits}) == Lv.Term.called.head(t, xs, Lv.Guard{ds2, i, cols, tags, hits}) : Bool}:
  Vt.term.at.f(1n, Bool, t, u => Lv.Term.called.head(u, xs, Lv.Guard{ds, i, cols, tags, hits}), u => Lv.Term.called.head(u, xs, Lv.Guard{ds2, i, cols, tags, hits}), u => r => {r == Lv.Term.called.head(u, xs, Lv.Guard{ds2, i, cols, tags, hits}) : Bool}, +_ => {==}, {==}, +k => (%index(ds, ds2, hd, k) : {Lv.Term.called.at(Lv.Book.index(ds, k), i, _ => Lv.Arg.descend(xs, Lv.Guard{ds, i, cols, tags, hits}, 0n)) == Lv.Term.called.at(_, i, _ => Lv.Arg.descend(xs, Lv.Guard{ds2, i, cols, tags, hits}, 0n)) : Bool}; at_same(Lv.Book.index(ds, k), i, _ => Lv.Arg.descend(xs, Lv.Guard{ds, i, cols, tags, hits}, 0n), _ => Lv.Arg.descend(xs, Lv.Guard{ds2, i, cols, tags, hits}, 0n), descend(xs, ds, i, ds2, i, cols, tags, hits, 0n))))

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
    case Bk.Term.Var{_}: {==}
    case Bk.Term.Ref{+k}: or_same(Bool.not(top), _ => Lv.Term.called(Lv.Guard{ds, i, cols, tags, hits}, Bk.Term.Ref{k}), _ => Lv.Term.called(Lv.Guard{ds2, i, cols, tags, hits}, Bk.Term.Ref{k}), called(Bk.Term.Ref{k}, ds, ds2, hd, i, cols, tags, hits))
    case Bk.Term.Ann{+x, _}: live(x, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.Let{+q, +v, +f}:
      +g1: Lv.Guard = Lv.Guard{ds, i, cols, tags, hits}
      +g2: Lv.Guard = Lv.Guard{ds2, i, cols, tags, hits}
      and_same(Bool.and(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), _ => Lv.Term.live(v, g1, True{}))), Bool.and(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), _ => Lv.Term.live(v, g2, True{}))), Lv.Term.live(f, Lv.Guard{ds, i, cols, Con{None{}, tags}, hits}, True{}), Lv.Term.live(f, Lv.Guard{ds2, i, cols, Con{None{}, tags}, hits}, True{}), and_same(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), _ => Lv.Term.live(v, g1, True{})), Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), _ => Lv.Term.live(v, g2, True{})), {==}, or_same(Bool.not(Ev.Quan.live(q)), _ => Lv.Term.live(v, g1, True{}), _ => Lv.Term.live(v, g2, True{}), live(v, ds, ds2, hd, i, cols, tags, hits, True{}))), live(f, ds, ds2, hd, i, cols, Con{None{}, tags}, hits, True{}))
    case Bk.Term.Typ{_}: {==}
    case Bk.Term.Min{+a, +b}: and_same(Lv.Term.live(a, Lv.Guard{ds, i, cols, tags, hits}, True{}), Lv.Term.live(a, Lv.Guard{ds2, i, cols, tags, hits}, True{}), Lv.Term.live(b, Lv.Guard{ds, i, cols, tags, hits}, True{}), Lv.Term.live(b, Lv.Guard{ds2, i, cols, tags, hits}, True{}), live(a, ds, ds2, hd, i, cols, tags, hits, True{}), live(b, ds, ds2, hd, i, cols, tags, hits, True{}))
    case Bk.Term.All{_, _, _}: {==}
    case Bk.Term.Lam{+q, +f}: and_same(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Term.live(f, Lv.Guard{ds, i, cols, Con{None{}, tags}, hits}, True{}), Lv.Term.live(f, Lv.Guard{ds2, i, cols, Con{None{}, tags}, hits}, True{}), {==}, live(f, ds, ds2, hd, i, cols, Con{None{}, tags}, hits, True{}))
    case Bk.Term.App{+q, +f, +x}:
      +g1: Lv.Guard = Lv.Guard{ds, i, cols, tags, hits}
      +g2: Lv.Guard = Lv.Guard{ds2, i, cols, tags, hits}
      and_same(Bool.and(Lv.Bool.or_else(Bool.not(top), _ => Lv.Term.called(g1, Bk.Term.App{q, f, x})), Lv.Term.live(f, g1, False{})), Bool.and(Lv.Bool.or_else(Bool.not(top), _ => Lv.Term.called(g2, Bk.Term.App{q, f, x})), Lv.Term.live(f, g2, False{})), Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), _ => Lv.Term.live(x, g1, True{})), Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), _ => Lv.Term.live(x, g2, True{})), and_same(Lv.Bool.or_else(Bool.not(top), _ => Lv.Term.called(g1, Bk.Term.App{q, f, x})), Lv.Bool.or_else(Bool.not(top), _ => Lv.Term.called(g2, Bk.Term.App{q, f, x})), Lv.Term.live(f, g1, False{}), Lv.Term.live(f, g2, False{}), or_same(Bool.not(top), _ => Lv.Term.called(g1, Bk.Term.App{q, f, x}), _ => Lv.Term.called(g2, Bk.Term.App{q, f, x}), called(Bk.Term.App{q, f, x}, ds, ds2, hd, i, cols, tags, hits)), live(f, ds, ds2, hd, i, cols, tags, hits, False{})), or_same(Bool.not(Ev.Quan.live(q)), _ => Lv.Term.live(x, g1, True{}), _ => Lv.Term.live(x, g2, True{}), live(x, ds, ds2, hd, i, cols, tags, hits, True{})))
    case Bk.Term.Sig{_, _, _}: {==}
    case Bk.Term.Tup{+q, +a, +b}: and_same(Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), _ => Lv.Term.live(a, Lv.Guard{ds, i, cols, tags, hits}, True{})), Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), _ => Lv.Term.live(a, Lv.Guard{ds2, i, cols, tags, hits}, True{})), Lv.Term.live(b, Lv.Guard{ds, i, cols, tags, hits}, True{}), Lv.Term.live(b, Lv.Guard{ds2, i, cols, tags, hits}, True{}), or_same(Bool.not(Ev.Quan.live(q)), _ => Lv.Term.live(a, Lv.Guard{ds, i, cols, tags, hits}, True{}), _ => Lv.Term.live(a, Lv.Guard{ds2, i, cols, tags, hits}, True{}), live(a, ds, ds2, hd, i, cols, tags, hits, True{})), live(b, ds, ds2, hd, i, cols, tags, hits, True{}))
    case Bk.Term.Prj{+h}: live(h, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.Enu{_}: {==}
    case Bk.Term.Lab{_}: {==}
    case Bk.Term.Mat{_, +h, +m}: and_same(Lv.Term.live(h, Lv.Guard{ds, i, cols, tags, hits}, True{}), Lv.Term.live(h, Lv.Guard{ds2, i, cols, tags, hits}, True{}), Lv.Term.live(m, Lv.Guard{ds, i, cols, tags, hits}, True{}), Lv.Term.live(m, Lv.Guard{ds2, i, cols, tags, hits}, True{}), live(h, ds, ds2, hd, i, cols, tags, hits, True{}), live(m, ds, ds2, hd, i, cols, tags, hits, True{}))
    case Bk.Term.Efq{}: {==}
    case Bk.Term.Eql{_, _, _}: {==}
    case Bk.Term.Rfl{}: {==}
    case Bk.Term.Rwt{+e, _, +f}: and_same(Lv.Term.live(e, Lv.Guard{ds, i, cols, tags, hits}, True{}), Lv.Term.live(e, Lv.Guard{ds2, i, cols, tags, hits}, True{}), Lv.Term.live(f, Lv.Guard{ds, i, cols, tags, hits}, True{}), Lv.Term.live(f, Lv.Guard{ds2, i, cols, tags, hits}, True{}), live(e, ds, ds2, hd, i, cols, tags, hits, True{}), live(f, ds, ds2, hd, i, cols, tags, hits, True{}))

def tree_app(b: Bool, -f: Unit -> Bool, -f2: Unit -> Bool, -l: Unit -> Bool, -l2: Unit -> Bool, ef: {f(Unit{}) == f2(Unit{}) : Bool}, el: {l(Unit{}) == l2(Unit{}) : Bool}) -> {Lv.Term.tree.app(b, f, l) == Lv.Term.tree.app(b, f2, l2) : Bool}:
  match b:
    case True{}: ef
    case False{}: el

def tree_app_arg(+q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +ds: List<&2, Bk.Def>, +ds2: List<&2, Bk.Def>, +hd: Hd.Heads(ds, ds2), +i: Nat, +cols: List<&2, Bool>, +tags: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>, +ps: List<&2, Maybe<&2, Lv.Piece>>,
  ih: @+i1: Nat -> {Lv.Term.tree(f, Lv.Guard{ds, i, cols, tags, hits}, Con{Lv.Tags.at(tags, i1), ps}) == Lv.Term.tree(f, Lv.Guard{ds2, i, cols, tags, hits}, Con{Lv.Tags.at(tags, i1), ps}) : Bool}
) -> {Lv.Term.tree(Bk.Term.App{q, f, x}, Lv.Guard{ds, i, cols, tags, hits}, ps) == Lv.Term.tree(Bk.Term.App{q, f, x}, Lv.Guard{ds2, i, cols, tags, hits}, ps) : Bool}:
  +g1: Lv.Guard = Lv.Guard{ds, i, cols, tags, hits}
  +g2: Lv.Guard = Lv.Guard{ds2, i, cols, tags, hits}
  Vt.term.at.f(0n, K.P2(Bool, Bool), x, u => (Lv.Term.tree(Bk.Term.App{q, f, u}, g1, ps), Lv.Term.tree(Bk.Term.App{q, f, u}, g2, ps)), u => (Lv.Term.live(Bk.Term.App{q, f, u}, g1, True{}), Lv.Term.live(Bk.Term.App{q, f, u}, g2, True{})), u => p => {K.p2.fst(Bool, Bool, p) == K.p2.snd(Bool, Bool, p) : Bool}, +u => live(Bk.Term.App{q, f, u}, ds, ds2, hd, i, cols, tags, hits, True{}), {==}, +i1 => tree_app(Lv.Term.node(Bk.Term.App{q, f, Bk.Term.Var{i1}}), _ => Lv.Term.tree(f, g1, Con{Lv.Tags.at(tags, i1), ps}), _ => Lv.Term.tree(f, g2, Con{Lv.Tags.at(tags, i1), ps}), _ => Lv.Term.live(Bk.Term.App{q, f, Bk.Term.Var{i1}}, g1, True{}), _ => Lv.Term.live(Bk.Term.App{q, f, Bk.Term.Var{i1}}, g2, True{}), ih(i1), live(Bk.Term.App{q, f, Bk.Term.Var{i1}}, ds, ds2, hd, i, cols, tags, hits, True{})))

def tree(t: Bk.Term, +ds: List<&2, Bk.Def>, +ds2: List<&2, Bk.Def>, +hd: Hd.Heads(ds, ds2), +i: Nat, +cols: List<&2, Bool>, +tags: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>, +ps: List<&2, Maybe<&2, Lv.Piece>>) -> {Lv.Term.tree(t, Lv.Guard{ds, i, cols, tags, hits}, ps) == Lv.Term.tree(t, Lv.Guard{ds2, i, cols, tags, hits}, ps) : Bool}:
  match t ps:
    case Bk.Term.Lam{+q, +f} Nil{}: and_same(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Term.tree(f, Lv.Guard{ds, i, Lv.Cols.add(cols, Ev.Quan.live(q)), Con{Some{Lv.Piece{List.length(&2, Bool, cols), Nil{}}}, tags}, hits}, Nil{}), Lv.Term.tree(f, Lv.Guard{ds2, i, Lv.Cols.add(cols, Ev.Quan.live(q)), Con{Some{Lv.Piece{List.length(&2, Bool, cols), Nil{}}}, tags}, hits}, Nil{}), {==}, tree(f, ds, ds2, hd, i, Lv.Cols.add(cols, Ev.Quan.live(q)), Con{Some{Lv.Piece{List.length(&2, Bool, cols), Nil{}}}, tags}, hits, Nil{}))
    case Bk.Term.Lam{+q, +f} Con{+p1, +rest}: and_same(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Term.tree(f, Lv.Guard{ds, i, cols, Con{p1, tags}, hits}, rest), Lv.Term.tree(f, Lv.Guard{ds2, i, cols, Con{p1, tags}, hits}, rest), {==}, tree(f, ds, ds2, hd, i, cols, Con{p1, tags}, hits, rest))
    case Bk.Term.Prj{+h} Nil{}: tree(h, ds, ds2, hd, i, Lv.Cols.add(cols, True{}), tags, hits, Con{Lv.Piece.field(Some{Lv.Piece{List.length(&2, Bool, cols), Nil{}}}, False{}), Con{Lv.Piece.field(Some{Lv.Piece{List.length(&2, Bool, cols), Nil{}}}, True{}), Nil{}}})
    case Bk.Term.Prj{+h} Con{+p1, +rest}: tree(h, ds, ds2, hd, i, cols, tags, hits, Con{Lv.Piece.field(p1, False{}), Con{Lv.Piece.field(p1, True{}), rest}})
    case Bk.Term.Mat{+k, +h, +m} Nil{}: and_same(Lv.Term.tree(h, Lv.Guard{ds, i, Lv.Cols.add(cols, True{}), tags, Con{Lv.Hit{List.length(&2, Bool, cols), Nil{}, k}, hits}}, Nil{}), Lv.Term.tree(h, Lv.Guard{ds2, i, Lv.Cols.add(cols, True{}), tags, Con{Lv.Hit{List.length(&2, Bool, cols), Nil{}, k}, hits}}, Nil{}), Lv.Term.tree(m, Lv.Guard{ds, i, Lv.Cols.add(cols, True{}), tags, hits}, Con{Some{Lv.Piece{List.length(&2, Bool, cols), Nil{}}}, Nil{}}), Lv.Term.tree(m, Lv.Guard{ds2, i, Lv.Cols.add(cols, True{}), tags, hits}, Con{Some{Lv.Piece{List.length(&2, Bool, cols), Nil{}}}, Nil{}}), tree(h, ds, ds2, hd, i, Lv.Cols.add(cols, True{}), tags, Con{Lv.Hit{List.length(&2, Bool, cols), Nil{}, k}, hits}, Nil{}), tree(m, ds, ds2, hd, i, Lv.Cols.add(cols, True{}), tags, hits, Con{Some{Lv.Piece{List.length(&2, Bool, cols), Nil{}}}, Nil{}}))
    case Bk.Term.Mat{+k, +h, +m} Con{None{}, +rest}: and_same(Lv.Term.tree(h, Lv.Guard{ds, i, cols, tags, hits}, rest), Lv.Term.tree(h, Lv.Guard{ds2, i, cols, tags, hits}, rest), Lv.Term.tree(m, Lv.Guard{ds, i, cols, tags, hits}, Con{None{}, rest}), Lv.Term.tree(m, Lv.Guard{ds2, i, cols, tags, hits}, Con{None{}, rest}), tree(h, ds, ds2, hd, i, cols, tags, hits, rest), tree(m, ds, ds2, hd, i, cols, tags, hits, Con{None{}, rest}))
    case Bk.Term.Mat{+k, +h, +m} Con{Some{Lv.Piece{+pj, +pp}}, +rest}: and_same(Lv.Term.tree(h, Lv.Guard{ds, i, cols, tags, Con{Lv.Hit{pj, pp, k}, hits}}, rest), Lv.Term.tree(h, Lv.Guard{ds2, i, cols, tags, Con{Lv.Hit{pj, pp, k}, hits}}, rest), Lv.Term.tree(m, Lv.Guard{ds, i, cols, tags, hits}, Con{Some{Lv.Piece{pj, pp}}, rest}), Lv.Term.tree(m, Lv.Guard{ds2, i, cols, tags, hits}, Con{Some{Lv.Piece{pj, pp}}, rest}), tree(h, ds, ds2, hd, i, cols, tags, Con{Lv.Hit{pj, pp, k}, hits}, rest), tree(m, ds, ds2, hd, i, cols, tags, hits, Con{Some{Lv.Piece{pj, pp}}, rest}))
    case Bk.Term.App{+q, +f, +x} +ps: tree_app_arg(q, f, x, ds, ds2, hd, i, cols, tags, hits, ps, +i1 => tree(f, ds, ds2, hd, i, cols, tags, hits, Con{Lv.Tags.at(tags, i1), ps}))
    case Bk.Term.Var{+i1} _: live(Bk.Term.Var{i1}, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.Ref{+k1} _: live(Bk.Term.Ref{k1}, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.Ann{+x1, +T1} _: live(Bk.Term.Ann{x1, T1}, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.Let{+q1, +v1, +f1} _: live(Bk.Term.Let{q1, v1, f1}, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.Typ{+q1} _: live(Bk.Term.Typ{q1}, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.Min{+a1, +b1} _: live(Bk.Term.Min{a1, b1}, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.All{+q1, +A1, +B1} _: live(Bk.Term.All{q1, A1, B1}, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.Sig{+q1, +A1, +B1} _: live(Bk.Term.Sig{q1, A1, B1}, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.Tup{+q1, +a1, +b1} _: live(Bk.Term.Tup{q1, a1, b1}, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.Enu{+ks1} _: live(Bk.Term.Enu{ks1}, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.Lab{+k1} _: live(Bk.Term.Lab{k1}, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.Efq{} _: {==}
    case Bk.Term.Eql{+a1, +b1, +T1} _: live(Bk.Term.Eql{a1, b1, T1}, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.Rfl{} _: live(Bk.Term.Rfl{}, ds, ds2, hd, i, cols, tags, hits, True{})
    case Bk.Term.Rwt{+e1, +P1, +f1} _: live(Bk.Term.Rwt{e1, P1, f1}, ds, ds2, hd, i, cols, tags, hits, True{})

# a def is live in a book with heads when it is live with any bodies in their place, and the other way
def is_live(+ds: List<&2, Bk.Def>, +ds2: List<&2, Bk.Def>, +hd: Hd.Heads(ds, ds2), +i: Nat, +v: Bk.Term) -> {Lv.Def.is_live(ds, i, v) == Lv.Def.is_live(ds2, i, v) : Bool}:
  tree(v, ds, ds2, hd, i, Nil{}, Nil{}, Nil{}, Nil{})
