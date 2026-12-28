# arrays: a new version of a block
# ================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./arr_spec.bend as A
import ./arr_mem.bend as Am
import ./arr_els.bend as Ae

# Writes in a block
# -----------------

# all words of ps are from lo to hi
def Inside(ps: List<&2, Am.Put>, +lo: Nat, +hi: Nat) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Am.Put{+x, _}, rest}:
      Sp.And(Sp.And(Sp.Le(lo, x), Sp.Le(1n+x, hi)), Inside(rest, lo, hi))

def out.below(ps: List<&2, Am.Put>, +lo: Nat, +hi: Nat, +a: Nat, +b: Nat, +le: Sp.Le(b, lo), h: Inside(ps, lo, hi)) -> Am.Out(ps, a, b):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Am.Put{+x, _}, rest} Tuple{Tuple{l, _}, more}:
      (Inr{K.le.trans(b, lo, x, le, l)}, out.below(rest, lo, hi, a, b, le, more))

def out.above(ps: List<&2, Am.Put>, +lo: Nat, +hi: Nat, +a: Nat, +b: Nat, +le: Sp.Le(hi, a), h: Inside(ps, lo, hi)) -> Am.Out(ps, a, b):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Am.Put{+x, _}, rest} Tuple{Tuple{_, l}, more}:
      (Inl{K.le.trans(1n+x, hi, a, l, le)}, out.above(rest, lo, hi, a, b, le, more))

# the words v from x on
def Row.puts(v: List<&2, Nt.Wd>, +x: Nat) -> List<&2, Am.Put>:
  match v:
    case Nil{}:
      Nil{}
    case Con{w, rest}:
      Con{Am.Put{x, w}, Row.puts(rest, 1n+x)}

def inside.up(ps: List<&2, Am.Put>, +lo: Nat, +hi: Nat, +lo2: Nat, +hi2: Nat, +a: Sp.Le(lo2, lo), +b: Sp.Le(hi, hi2), h: Inside(ps, lo, hi)) -> Inside(ps, lo2, hi2):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Am.Put{+x, _}, rest} Tuple{Tuple{l, u}, more}:
      ((K.le.trans(lo2, lo, x, a, l), K.le.trans(1n+x, hi, hi2, u, b)), inside.up(rest, lo, hi, lo2, hi2, a, b, more))

def row.inside.len(v: List<&2, Nt.Wd>, +x: Nat) -> Inside(Row.puts(v, x), x, Nat.add(List.length(&2, Nt.Wd, v), x)):
  match v:
    case Nil{}:
      Unit{}
    case Con{_, +rest}:
      +n = List.length(&2, Nt.Wd, rest)
      ((K.le.refl(x), L.lin([x, n], L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{1n}}, L.V{0n}}, [], Unit{}, {==})),
        inside.up(Row.puts(rest, 1n+x), 1n+x, Nat.add(n, 1n+x), x, 1n+Nat.add(n, x), L.lin([x], L.V{0n}, L.P{L.C{1n}, L.V{0n}}, [], Unit{}, {==}), L.lin([n, x], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, [], Unit{}, {==}), row.inside.len(rest, 1n+x)))

def row.inside(+r: Nat, +v: List<&2, Nt.Wd>, +x: Nat, +lo: Nat, +hi: Nat, +len: {List.length(&2, Nt.Wd, v) == r : Nat}, +a: Sp.Le(lo, x), +b: Sp.Le(Nat.add(r, x), hi)) -> Inside(Row.puts(v, x), lo, hi):
  inside.up(Row.puts(v, x), x, Nat.add(List.length(&2, Nt.Wd, v), x), lo, hi, a, (%Equal.sym(Nat, List.length(&2, Nt.Wd, v), r, len) : Sp.Le(Nat.add(_, x), hi); b), row.inside.len(v, x))

# the words are there
def row.same(v: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +x: Nat) -> A.Row.in(v, Am.Puts(Row.puts(v, x), ws), x):
  match v:
    case Nil{}:
      Unit{}
    case Con{+w, +rest}:
      +w1 = Nt.Flat.sets(ws, x, w)
      +hi = Nat.add(List.length(&2, Nt.Wd, rest), 1n+x)
      (Am.is.out(Row.puts(rest, 1n+x), w1, x, 1n+x, x, w, K.le.refl(x), K.le.refl(1n+x), out.below(Row.puts(rest, 1n+x), 1n+x, hi, x, 1n+x, K.le.refl(1n+x), row.inside.len(rest, 1n+x)), Am.sets.same(ws, x, w)), row.same(rest, w1, 1n+x))

# Two lists of writes
# -------------------

def Then(ps: List<&2, Am.Put>, qs: List<&2, Am.Put>) -> List<&2, Am.Put>:
  match ps:
    case Nil{}:
      qs
    case Con{p, rest}:
      Con{p, Then(rest, qs)}

def then.puts(ps: List<&2, Am.Put>, +qs: List<&2, Am.Put>, +ws: List<&2, Nt.Wd>) -> {Am.Puts(Then(ps, qs), ws) == Am.Puts(qs, Am.Puts(ps, ws)) : List<&2, Nt.Wd>}:
  match ps:
    case Nil{}:
      {==}
    case Con{Am.Put{+x, +w}, +rest}:
      then.puts(rest, qs, Nt.Flat.sets(ws, x, w))

def then.inside(ps: List<&2, Am.Put>, +qs: List<&2, Am.Put>, +lo: Nat, +hi: Nat, a: Inside(ps, lo, hi), +b: Inside(qs, lo, hi)) -> Inside(Then(ps, qs), lo, hi):
  match ps a:
    case Nil{} _:
      b
    case Con{Am.Put{_, _}, +rest} Tuple{x, more}:
      (x, then.inside(rest, qs, lo, hi, more, b))

# The element
# -----------

# the element j of the elements at a becomes v
def els.put(+r: Nat, es: List<&2, A.Row()>, +ws: List<&2, Nt.Wd>, +a: Nat, j: Nat, +v: A.Row(), +len: {List.length(&2, Nt.Wd, v) == r : Nat}, fine: A.Els.fine(r, es), in: A.Els.in(r, es, ws, a)) -> A.Els.in(r, A.Els.set(es, j, v), Am.Puts(Row.puts(v, Nat.add(Nat.mul(j, r), a)), ws), a):
  match es j fine in:
    case Nil{} _ _ _:
      Unit{}
    case Con{_, +rest} 0n Tuple{_, f2} Tuple{_, more}:
      +a2 = Nat.add(r, a)
      +hi = Nat.add(Nat.mul(A.Els.len(rest), r), a2)
      (row.same(v, ws, a), Am.els.out(r, rest, Row.puts(v, a), ws, a2, hi, a2, K.le.refl(a2), K.le.refl(hi), out.above(Row.puts(v, a), a, a2, a2, hi, K.le.refl(a2), row.inside(r, v, a, a, a2, len, K.le.refl(a), K.le.refl(a2))), f2, more))
    case Con{+w, +rest} 1n+(+p) Tuple{Tuple{+lw, _}, f2} Tuple{k, more}:
      +a2 = Nat.add(r, a)
      +y = Nat.mul(p, r)
      +x = Nat.add(y, a2)
      %L.ring([y, a, r], L.P{L.V{0n}, L.P{L.V{2n}, L.V{1n}}}, L.P{L.P{L.V{2n}, L.V{0n}}, L.V{1n}}, {==}, {==}) : Sp.And(A.Row.in(w, Am.Puts(Row.puts(v, _), ws), a), A.Els.in(r, A.Els.set(rest, p, v), Am.Puts(Row.puts(v, _), ws), a2))
      (Am.row.stay(r, w, Row.puts(v, x), ws, a, a2, a, K.le.refl(a), K.le.refl(a2), out.below(Row.puts(v, x), a2, Nat.add(r, x), a, a2, K.le.refl(a2), row.inside(r, v, x, a2, Nat.add(r, x), len, L.le.up(y, a2), K.le.refl(Nat.add(r, x)))), lw, k),
        els.put(r, rest, ws, a2, p, v, len, f2, more))

# The log
# -------

# the words of the version e at q
def Entry(e: A.Ent, +q: Nat) -> List<&2, Am.Put>:
  match e:
    case A.Ent{t, b, p, j, w}:
      Con{Am.Put{q, A.Sh.wd(t, b)}, Con{Am.Put{1n+q, Nt.Wd.num{p}}, Con{Am.Put{2n+q, Nt.Wd.num{j}}, Row.puts(w, 3n+q)}}}

def entry.inside(e: A.Ent, +q: Nat) -> Inside(Entry(e, q), q, Nat.add(A.Ent.size(e), q)):
  match e:
    case A.Ent{_, _, _, _, +w}:
      +n = List.length(&2, Nt.Wd, w)
      ((K.le.refl(q), L.lin([q, n], L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{3n}, L.V{1n}}, L.V{0n}}, [], Unit{}, {==})), ((L.lin([q], L.V{0n}, L.P{L.C{1n}, L.V{0n}}, [], Unit{}, {==}), L.lin([q, n], L.P{L.C{2n}, L.V{0n}}, L.P{L.P{L.C{3n}, L.V{1n}}, L.V{0n}}, [], Unit{}, {==})), ((L.lin([q], L.V{0n}, L.P{L.C{2n}, L.V{0n}}, [], Unit{}, {==}), L.lin([q, n], L.P{L.C{3n}, L.V{0n}}, L.P{L.P{L.C{3n}, L.V{1n}}, L.V{0n}}, [], Unit{}, {==})),
        row.inside(n, w, 3n+q, q, Nat.add(3n+n, q), {==}, L.lin([q], L.V{0n}, L.P{L.C{3n}, L.V{0n}}, [], Unit{}, {==}), L.lin([q, n], L.P{L.V{1n}, L.P{L.C{3n}, L.V{0n}}}, L.P{L.P{L.C{3n}, L.V{1n}}, L.V{0n}}, [], Unit{}, {==})))))

def entry.same(e: A.Ent, +q: Nat, +ws: List<&2, Nt.Wd>) -> A.Ent.in(e, Am.Puts(Entry(e, q), ws), q):
  match e:
    case A.Ent{+t, +b, +p, +j, +w}:
      +n = List.length(&2, Nt.Wd, w)
      +hi = Nat.add(n, 3n+q)
      +w1 = Nt.Flat.sets(ws, q, A.Sh.wd(t, b))
      +w2 = Nt.Flat.sets(w1, 1n+q, Nt.Wd.num{p})
      +w3 = Nt.Flat.sets(w2, 2n+q, Nt.Wd.num{j})
      +ps = Row.puts(w, 3n+q)
      +o = {out.below(ps, 3n+q, hi, q, 3n+q, K.le.refl(3n+q), row.inside.len(w, 3n+q)) : Am.Out(ps, q, 3n+q)}
      +one = {[Am.Put{2n+q, Nt.Wd.num{j}}] : List<&2, Am.Put>}
      +two = {[Am.Put{1n+q, Nt.Wd.num{p}}, Am.Put{2n+q, Nt.Wd.num{j}}] : List<&2, Am.Put>}
      (Am.is.out(ps, w3, q, 3n+q, q, A.Sh.wd(t, b), K.le.refl(q), L.lin([q], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{3n}, L.V{0n}}, [], Unit{}, {==}), o, Am.is.out(two, w1, q, 1n+q, q, A.Sh.wd(t, b), K.le.refl(q), K.le.refl(1n+q), (Inr{K.le.refl(1n+q)}, (Inr{L.lin([q], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{2n}, L.V{0n}}, [], Unit{}, {==})}, Unit{})), Am.sets.same(ws, q, A.Sh.wd(t, b)))),
        (Am.is.out(ps, w3, q, 3n+q, 1n+q, Nt.Wd.num{p}, L.lin([q], L.V{0n}, L.P{L.C{1n}, L.V{0n}}, [], Unit{}, {==}), L.lin([q], L.P{L.C{2n}, L.V{0n}}, L.P{L.C{3n}, L.V{0n}}, [], Unit{}, {==}), o, Am.is.out(one, w2, q, 2n+q, 1n+q, Nt.Wd.num{p}, L.lin([q], L.V{0n}, L.P{L.C{1n}, L.V{0n}}, [], Unit{}, {==}), K.le.refl(2n+q), (Inr{K.le.refl(2n+q)}, Unit{}), Am.sets.same(w1, 1n+q, Nt.Wd.num{p}))),
          (Am.is.out(ps, w3, q, 3n+q, 2n+q, Nt.Wd.num{j}, L.lin([q], L.V{0n}, L.P{L.C{2n}, L.V{0n}}, [], Unit{}, {==}), K.le.refl(3n+q), o, Am.sets.same(w2, 2n+q, Nt.Wd.num{j})), row.same(w, w3, 3n+q))))

# the chunk at c gets the version e, at q
def Logged(+c: Nat, +e: A.Ent, +q: Nat) -> List<&2, Am.Put>:
  Then(Entry(e, q), [Am.Put{2n+c, Nt.Wd.num{Nat.add(A.Ent.size(e), q)}}])

def logged.inside(+c: Nat, +n: Nat, +e: A.Ent, +q: Nat, +low: Sp.Le(3n+c, q), +room: Sp.Le(Nat.add(A.Ent.size(e), q), 3n+Nat.add(n, c))) -> Inside(Logged(c, e, q), c, Nat.add(3n+n, c)):
  then.inside(Entry(e, q), [Am.Put{2n+c, Nt.Wd.num{Nat.add(A.Ent.size(e), q)}}], c, Nat.add(3n+n, c),
    inside.up(Entry(e, q), q, Nat.add(A.Ent.size(e), q), c, Nat.add(3n+n, c), L.lin([c, q], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (low, Unit{}), {==}), room, entry.inside(e, q)), ((L.lin([c], L.V{0n}, L.P{L.C{2n}, L.V{0n}}, [], Unit{}, {==}), L.lin([c, n], L.P{L.C{3n}, L.V{0n}}, L.P{L.P{L.C{3n}, L.V{1n}}, L.V{0n}}, [], Unit{}, {==})), Unit{}))

def log.push(+c: Nat, +n: Nat, +vs: List<&2, A.Ent>, +e: A.Ent, +ws: List<&2, Nt.Wd>, in: A.Blk.in(A.Log{n, vs}, ws, c)) -> A.Blk.in(A.Log{n, Con{e, vs}}, Am.Puts(Logged(c, e, A.Ents.end(vs, c)), ws), c):
  (i, (j, (_, l))) = in
  +q = A.Ents.end(vs, c)
  +end = Nat.add(A.Ent.size(e), q)
  +ps = Entry(e, q)
  +qs = {[Am.Put{2n+c, Nt.Wd.num{end}}] : List<&2, Am.Put>}
  +w1 = Am.Puts(ps, ws)
  +low = {Am.ents.low(vs, c) : Sp.Le(3n+c, q)}
  +ins = {entry.inside(e, q) : Inside(ps, q, end)}
  +o = {out.below(ps, q, end, c, 3n+c, low, ins) : Am.Out(ps, c, 3n+c)}
  +o2 = {(Inr{K.le.refl(2n+c)}, Unit{}) : Am.Out(qs, c, 2n+c)}
  +up = {((K.le.refl(2n+c), K.le.refl(3n+c)), Unit{}) : Inside(qs, 2n+c, 3n+c)}
  %Equal.sym(List<&2, Nt.Wd>, Am.Puts(Logged(c, e, q), ws), Am.Puts(qs, w1), then.puts(ps, qs, ws)) : A.Blk.in(A.Log{n, Con{e, vs}}, _, c)
  (Am.is.out(qs, w1, c, 2n+c, c, Nt.Wd.num{1n}, K.le.refl(c), L.lin([c], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{2n}, L.V{0n}}, [], Unit{}, {==}), o2, Am.is.out(ps, ws, c, 3n+c, c, Nt.Wd.num{1n}, K.le.refl(c), L.lin([c], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{3n}, L.V{0n}}, [], Unit{}, {==}), o, i)),
    (Am.is.out(qs, w1, c, 2n+c, 1n+c, Nt.Wd.num{3n+n}, L.lin([c], L.V{0n}, L.P{L.C{1n}, L.V{0n}}, [], Unit{}, {==}), K.le.refl(2n+c), o2, Am.is.out(ps, ws, c, 3n+c, 1n+c, Nt.Wd.num{3n+n}, L.lin([c], L.V{0n}, L.P{L.C{1n}, L.V{0n}}, [], Unit{}, {==}), L.lin([c], L.P{L.C{2n}, L.V{0n}}, L.P{L.C{3n}, L.V{0n}}, [], Unit{}, {==}), o, j)),
      (Am.sets.same(w1, 2n+c, Nt.Wd.num{end}),
        (Am.ent.out(e, qs, w1, q, end, q, K.le.refl(q), K.le.refl(end), out.above(qs, 2n+c, 3n+c, q, end, low, up), entry.same(e, q, ws)),
          Am.ents.out(vs, qs, w1, 3n+c, q, c, K.le.refl(3n+c), K.le.refl(q), out.above(qs, 2n+c, 3n+c, 3n+c, q, K.le.refl(3n+c), up), Am.ents.out(vs, ps, ws, 3n+c, q, c, K.le.refl(3n+c), K.le.refl(q), out.below(ps, q, end, 3n+c, q, K.le.refl(q), ins), l))))))

# The block
# ---------

# the block with the version at q, which puts v in place of the element j, which was w
def Pushed(+t: A.Sh, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +q: Nat, +j: Nat, +w: A.Row(), +v: A.Row()) -> A.Blk:
  A.Blk{t, k, A.Els.set(es, j, v), Con{A.Old{q, j, w}, us}}

def Newer(+r: Nat, +b: Nat, +j: Nat, +v: A.Row(), +q: Nat) -> List<&2, Am.Put>:
  Then(Row.puts(v, Nat.add(Nat.mul(j, r), 3n+b)), [Am.Put{b, Nt.Wd.num{q}}])

# the end of an element of a block
def place.end(+r: Nat, +j: Nat, +n: Nat, +b: Nat, +lt: Sp.Le(1n+j, n)) -> Sp.Le(Nat.add(r, Nat.add(Nat.mul(j, r), 3n+b)), Nat.add(A.Block.size(r, n), b)):
  L.lin([Nat.mul(j, r), Nat.mul(n, r), b, r], L.P{L.V{3n}, L.P{L.V{0n}, L.P{L.C{3n}, L.V{2n}}}}, L.P{L.P{L.C{3n}, L.V{1n}}, L.V{2n}}, [L.F{L.P{L.V{3n}, L.V{0n}}, L.V{1n}}], (Am.mul.le(1n+j, n, r, lt), Unit{}), {==})

def newer.inside(+r: Nat, +b: Nat, +n: Nat, +j: Nat, +v: A.Row(), +q: Nat, +len: {List.length(&2, Nt.Wd, v) == r : Nat}, +lt: Sp.Le(1n+j, n)) -> Inside(Newer(r, b, j, v, q), b, Nat.add(A.Block.size(r, n), b)):
  +x = Nat.add(Nat.mul(j, r), 3n+b)
  then.inside(Row.puts(v, x), [Am.Put{b, Nt.Wd.num{q}}], b, Nat.add(A.Block.size(r, n), b), row.inside(r, v, x, b, Nat.add(A.Block.size(r, n), b), len, L.lin([b, Nat.mul(j, r)], L.V{0n}, L.P{L.V{1n}, L.P{L.C{3n}, L.V{0n}}}, [], Unit{}, {==}), place.end(r, j, n, b, lt)), ((K.le.refl(b), L.lin([b, Nat.mul(n, r)], L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{3n}, L.V{1n}}, L.V{0n}}, [], Unit{}, {==})), Unit{}))

def blk.push(+t: A.Sh, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +q: Nat, +j: Nat, +w: A.Row(), +v: A.Row(), +b: Nat, +ws: List<&2, Nt.Wd>, +rv: A.Row.is(A.Sh.r(t), v), +fe: A.Els.fine(A.Sh.r(t), es), in: A.Blk.in(A.Blk{t, k, es, us}, ws, b)) -> A.Blk.in(Pushed(t, k, es, us, q, j, w, v), Am.Puts(Newer(A.Sh.r(t), b, j, v, q), ws), b):
  (_, (i, (s, l))) = in
  +r = A.Sh.r(t)
  +len = {L.fst({List.length(&2, Nt.Wd, v) == r : Nat}, A.Row.fine(v), rv) : {List.length(&2, Nt.Wd, v) == r : Nat}}
  +x = Nat.add(Nat.mul(j, r), 3n+b)
  +ps = Row.puts(v, x)
  +qs = {[Am.Put{b, Nt.Wd.num{q}}] : List<&2, Am.Put>}
  +w1 = Am.Puts(ps, ws)
  +es2 = A.Els.set(es, j, v)
  +hi = Nat.add(Nat.mul(A.Els.len(es2), r), 3n+b)
  +o = {out.below(ps, x, Nat.add(r, x), b, 3n+b, L.le.up(Nat.mul(j, r), 3n+b), row.inside(r, v, x, x, Nat.add(r, x), len, K.le.refl(x), K.le.refl(Nat.add(r, x)))) : Am.Out(ps, b, 3n+b)}
  +up = {((K.le.refl(b), K.le.refl(1n+b)), Unit{}) : Inside(qs, b, 1n+b)}
  +o2 = {out.above(qs, b, 1n+b, 1n+b, 3n+b, K.le.refl(1n+b), up) : Am.Out(qs, 1n+b, 3n+b)}
  %Equal.sym(List<&2, Nt.Wd>, Am.Puts(Newer(r, b, j, v, q), ws), Am.Puts(qs, w1), then.puts(ps, qs, ws)) : A.Blk.in(Pushed(t, k, es, us, q, j, w, v), _, b)
  (Am.sets.same(w1, b, Nt.Wd.num{q}),
    (Am.is.out(qs, w1, 1n+b, 3n+b, 1n+b, Nt.Wd.num{Nt.Flat.size(k)}, K.le.refl(1n+b), L.lin([b], L.P{L.C{2n}, L.V{0n}}, L.P{L.C{3n}, L.V{0n}}, [], Unit{}, {==}), o2, Am.is.out(ps, ws, b, 3n+b, 1n+b, Nt.Wd.num{Nt.Flat.size(k)}, L.lin([b], L.V{0n}, L.P{L.C{1n}, L.V{0n}}, [], Unit{}, {==}), L.lin([b], L.P{L.C{2n}, L.V{0n}}, L.P{L.C{3n}, L.V{0n}}, [], Unit{}, {==}), o, i)),
      (Am.is.out(qs, w1, 1n+b, 3n+b, 2n+b, A.Sh.wd(t, b), L.lin([b], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{2n}, L.V{0n}}, [], Unit{}, {==}), K.le.refl(3n+b), o2, Am.is.out(ps, ws, b, 3n+b, 2n+b, A.Sh.wd(t, b), L.lin([b], L.V{0n}, L.P{L.C{2n}, L.V{0n}}, [], Unit{}, {==}), K.le.refl(3n+b), o, s)),
        Am.els.out(r, es2, qs, w1, 3n+b, hi, 3n+b, K.le.refl(3n+b), K.le.refl(hi), out.above(qs, b, 1n+b, 3n+b, hi, L.lin([b], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{3n}, L.V{0n}}, [], Unit{}, {==}), up), Ae.fine.set(r, es, j, v, rv, fe), els.put(r, es, ws, 3n+b, j, v, len, fe, l)))))
