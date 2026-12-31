# compiler: the bytes of a book and its size
# ==========================================
#
# Laws book.size and book.nodes. The bytes of a book are exactly the ones that the reader
# took for its defs (reader_took.bend). So a book has two bytes for each token of its defs:
# the data form has a node or more for each byte, and Book.nodes counts one for a token.

import Base
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../Build/program.bend as Pr
import ../Flat/proofs/plain.bend as Pl
import ../../Shared/proofs/lin.bend as Li
import ./reader_spec.bend as Rd
import ./reader_took.bend as T
import ../../Shared/proofs/nums.bend as Nu

# The data form is large
# ----------------------
#
# u: the bytes of a constructor with the parts x, y and z, whose sizes these are; b and d:
# the bytes below a part. c: how many nodes the constructor has more than it needs. The
# ones with a quantity have one part more.

def one.size(+c: Nat, +u: Nat, +x: Nat, +a: Nat, h: Li.Le(u, Nat.add(x, a))) -> Li.Le(2n+u, Nat.add(Nat.add(2n+c, x), a)):
  Li.lin([c, u, x, a], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.v{2n}}, Li.Ex.v{3n}}, {==}, (h, {==}))

def one.quan(+c: Nat, +u: Nat, +x: Nat, +a: Nat, h: Li.Le(u, Nat.add(x, 2n+a))) -> Li.Le(2n+u, Nat.add(Nat.add(4n+c, x), a)):
  Li.lin([c, u, x, a], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{3n}}}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{0n}}, Li.Ex.v{2n}}, Li.Ex.v{3n}}, {==}, (h, {==}))

def two.size(+c: Nat, +u: Nat, +b: Nat, +x: Nat, +y: Nat, +a: Nat, h: Li.Le(u, Nat.add(y, b)), g: Li.Le(b, Nat.add(x, a))) -> Li.Le(2n+u, Nat.add(Nat.add(2n+c, Nat.add(x, y)), a)):
  Li.lin([c, u, b, x, y, a], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{5n}}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, Li.Ex.v{5n}}, {==}, (h, (g, {==})))

def two.quan(+c: Nat, +u: Nat, +b: Nat, +x: Nat, +y: Nat, +a: Nat, h: Li.Le(u, Nat.add(y, b)), g: Li.Le(b, Nat.add(x, 2n+a))) -> Li.Le(2n+u, Nat.add(Nat.add(4n+c, Nat.add(x, y)), a)):
  Li.lin([c, u, b, x, y, a], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{5n}}}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, Li.Ex.v{5n}}, {==}, (h, (g, {==})))

def three.size(+c: Nat, +u: Nat, +b: Nat, +d: Nat, +x: Nat, +y: Nat, +z: Nat, +a: Nat, h: Li.Le(u, Nat.add(z, b)), g: Li.Le(b, Nat.add(y, d)), f: Li.Le(d, Nat.add(x, a))) -> Li.Le(2n+u, Nat.add(Nat.add(2n+c, Nat.add(x, Nat.add(y, z))), a)):
  Li.lin([c, u, b, d, x, y, z, a], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{3n}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{7n}}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}}, Li.Ex.v{7n}}, {==}, (h, (g, (f, {==}))))

def none.size(+a: Nat) -> Li.Le(2n+a, 3n+a):
  Li.lin([a], [], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{0n}}, {==}, {==})

def idx.more(+u: Nat, +p: Nat, +a: Nat, h: Li.Le(u, Nat.add(3n+Nat.mul(4n, p), a))) -> Li.Le(2n+u, Nat.add(3n+Nat.mul(4n, 1n+p), a)):
  Li.lin([u, p, a], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{3n}, Li.Ex.mul{4n, Li.Ex.v{1n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{3n}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}, {==}, (h, {==}))

def name.more(+u: Nat, +p: Nat, +a: Nat, h: Li.Le(u, Nat.add(3n+Nat.mul(Nu.n72(), p), a))) -> Li.Le(2n+u, Nat.add(3n+Nat.mul(Nu.n72(), 1n+p), a)):
  Li.lin([u, p, a], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{3n}, Li.Ex.mul{Nu.n72(), Li.Ex.v{1n}}}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{3n}, Li.Ex.mul{Nu.n72(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}, {==}, (h, {==}))

def pair.size(+u: Nat, +b: Nat, +x: Nat, +y: Nat, +a: Nat, h: Li.Le(u, Nat.add(x, b)), g: Li.Le(b, Nat.add(y, a))) -> Li.Le(2n+u, Nat.add(5n+Nat.add(x, y), a)):
  Li.lin([u, b, x, y, a], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}, {==}, (h, (g, {==})))

def idx.size(i: Nat, +a: Nat) -> Li.Le(T.Idx.bytes(i, a), Nat.add(Pg.Form.size.nat(i), a)):
  match i:
    case 0n:
      none.size(a)
    case 1n+(+p):
      idx.more(T.Idx.bytes(p, a), p, a, idx.size(p, a))

def name.size(k: List<&2, Word(8n)>, +a: Nat) -> Li.Le(T.Name.bytes(k, a), Nat.add(Pg.Form.size.name(k), a)):
  match k:
    case Nil{}:
      none.size(a)
    case Con{_, +rest}:
      name.more(T.Name.bytes(rest, a), List.length(&2, Word(8n), rest), a, name.size(rest, a))

# here the first part is the one that the reader took last
def names.size(ks: List<&2, List<&2, Word(8n)>>, +a: Nat) -> Li.Le(T.Names.bytes(ks, a), Nat.add(Pg.Form.size.names(ks), a)):
  match ks:
    case Nil{}:
      none.size(a)
    case Con{+k, +rest}:
      +b = T.Names.bytes(rest, a)
      pair.size(T.Name.bytes(k, b), b, Pg.Form.size.name(k), Pg.Form.size.names(rest), a, name.size(k, b), names.size(rest, a))

def term.size(t: Bk.Term, +a: Nat) -> Li.Le(T.Term.bytes(t, a), Nat.add(Pg.Form.size.term(t), a)):
  match t:
    case Bk.Term.Var{+i}:
      one.size(2n, T.Idx.bytes(i, a), Pg.Form.size.nat(i), a, idx.size(i, a))
    case Bk.Term.Ref{+k}:
      one.size(2n, T.Name.bytes(k, a), Pg.Form.size.name(k), a, name.size(k, a))
    case Bk.Term.Ann{+x, +T}:
      two.size(3n, T.Term.bytes(T, T.Term.bytes(x, a)), T.Term.bytes(x, a), Pg.Form.size.term(x), Pg.Form.size.term(T), a, term.size(T, T.Term.bytes(x, a)), term.size(x, a))
    case Bk.Term.Let{_, +v, +f}:
      two.quan(5n, T.Term.bytes(f, T.Term.bytes(v, 2n+a)), T.Term.bytes(v, 2n+a), Pg.Form.size.term(v), Pg.Form.size.term(f), a, term.size(f, T.Term.bytes(v, 2n+a)), term.size(v, 2n+a))
    case Bk.Term.Typ{+q}:
      one.size(2n, T.Term.bytes(q, a), Pg.Form.size.term(q), a, term.size(q, a))
    case Bk.Term.Min{+x, +y}:
      two.size(3n, T.Term.bytes(y, T.Term.bytes(x, a)), T.Term.bytes(x, a), Pg.Form.size.term(x), Pg.Form.size.term(y), a, term.size(y, T.Term.bytes(x, a)), term.size(x, a))
    case Bk.Term.All{_, +A, +B}:
      two.quan(5n, T.Term.bytes(B, T.Term.bytes(A, 2n+a)), T.Term.bytes(A, 2n+a), Pg.Form.size.term(A), Pg.Form.size.term(B), a, term.size(B, T.Term.bytes(A, 2n+a)), term.size(A, 2n+a))
    case Bk.Term.Lam{_, +f}:
      one.quan(4n, T.Term.bytes(f, 2n+a), Pg.Form.size.term(f), a, term.size(f, 2n+a))
    case Bk.Term.App{_, +f, +x}:
      two.quan(5n, T.Term.bytes(x, T.Term.bytes(f, 2n+a)), T.Term.bytes(f, 2n+a), Pg.Form.size.term(f), Pg.Form.size.term(x), a, term.size(x, T.Term.bytes(f, 2n+a)), term.size(f, 2n+a))
    case Bk.Term.Sig{_, +A, +B}:
      two.quan(5n, T.Term.bytes(B, T.Term.bytes(A, 2n+a)), T.Term.bytes(A, 2n+a), Pg.Form.size.term(A), Pg.Form.size.term(B), a, term.size(B, T.Term.bytes(A, 2n+a)), term.size(A, 2n+a))
    case Bk.Term.Tup{_, +x, +y}:
      two.quan(5n, T.Term.bytes(y, T.Term.bytes(x, 2n+a)), T.Term.bytes(x, 2n+a), Pg.Form.size.term(x), Pg.Form.size.term(y), a, term.size(y, T.Term.bytes(x, 2n+a)), term.size(x, 2n+a))
    case Bk.Term.Prj{+h}:
      one.size(2n, T.Term.bytes(h, a), Pg.Form.size.term(h), a, term.size(h, a))
    case Bk.Term.Enu{+ks}:
      one.size(2n, T.Names.bytes(ks, a), Pg.Form.size.names(ks), a, names.size(ks, a))
    case Bk.Term.Lab{+k}:
      one.size(2n, T.Name.bytes(k, a), Pg.Form.size.name(k), a, name.size(k, a))
    case Bk.Term.Mat{+k, +h, +m}:
      three.size(4n, T.Term.bytes(m, T.Term.bytes(h, T.Name.bytes(k, a))), T.Term.bytes(h, T.Name.bytes(k, a)), T.Name.bytes(k, a), Pg.Form.size.name(k), Pg.Form.size.term(h), Pg.Form.size.term(m), a, term.size(m, T.Term.bytes(h, T.Name.bytes(k, a))), term.size(h, T.Name.bytes(k, a)), name.size(k, a))
    case Bk.Term.Efq{}:
      none.size(a)
    case Bk.Term.Eql{+x, +y, +T}:
      three.size(4n, T.Term.bytes(T, T.Term.bytes(y, T.Term.bytes(x, a))), T.Term.bytes(y, T.Term.bytes(x, a)), T.Term.bytes(x, a), Pg.Form.size.term(x), Pg.Form.size.term(y), Pg.Form.size.term(T), a, term.size(T, T.Term.bytes(y, T.Term.bytes(x, a))), term.size(y, T.Term.bytes(x, a)), term.size(x, a))
    case Bk.Term.Rfl{}:
      none.size(a)
    case Bk.Term.Rwt{+e, +P, +f}:
      three.size(4n, T.Term.bytes(f, T.Term.bytes(P, T.Term.bytes(e, a))), T.Term.bytes(P, T.Term.bytes(e, a)), T.Term.bytes(e, a), Pg.Form.size.term(e), Pg.Form.size.term(P), Pg.Form.size.term(f), a, term.size(f, T.Term.bytes(P, T.Term.bytes(e, a))), term.size(P, T.Term.bytes(e, a)), term.size(e, a))

# r: the bytes of the defs after this one
def def.size(+u: Nat, +b: Nat, +d: Nat, +r: Nat, +k: Nat, +x: Nat, +y: Nat, +z: Nat, +a: Nat, h: Li.Le(u, Nat.add(y, b)), g: Li.Le(b, Nat.add(x, d)), f: Li.Le(d, Nat.add(k, r)), e: Li.Le(r, Nat.add(z, a))) -> Li.Le(6n+u, Nat.add(5n+Nat.add(7n+3n+Nat.add(k, Nat.add(x, y)), z), a)):
  Li.lin([u, b, d, r, k, x, y, z, a], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{3n}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{8n}}}], Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}}}, Li.Ex.v{7n}}}, Li.Ex.v{8n}}, {==}, (h, (g, (f, (e, {==})))))

# the bytes of a book are at most the nodes of its data form
def defs.size(ds: List<&2, Bk.Def>, +a: Nat) -> Li.Le(T.Defs.bytes(ds, a), Nat.add(Pg.Form.size.defs(ds), a)):
  match ds:
    case Nil{}:
      none.size(a)
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      +r = T.Defs.bytes(rest, a)
      +d = T.Name.bytes(k, r)
      +b = T.Term.bytes(T, d)
      def.size(T.Term.bytes(v, b), b, d, r, Pg.Form.size.name(k), Pg.Form.size.term(T), Pg.Form.size.term(v), Pg.Form.size.defs(rest), a, term.size(v, b), term.size(T, d), name.size(k, r), defs.size(rest, a))

# There are few nodes
# -------------------
#
# The other way round: x, y and z are the nodes of the parts.

def one.node(+u: Nat, +x: Nat, +a: Nat, h: Li.Le(Nat.add(Nat.mul(2n, x), a), u)) -> Li.Le(Nat.add(Nat.mul(2n, 1n+x), a), 2n+u):
  Li.lin([u, x, a], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, {==}, (h, {==}))

def one.node.quan(+u: Nat, +x: Nat, +a: Nat, h: Li.Le(Nat.add(Nat.mul(2n, x), 2n+a), u)) -> Li.Le(Nat.add(Nat.mul(2n, 1n+x), a), 2n+u):
  Li.lin([u, x, a], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, {==}, (h, {==}))

def two.node(+u: Nat, +b: Nat, +x: Nat, +y: Nat, +a: Nat, h: Li.Le(Nat.add(Nat.mul(2n, y), b), u), g: Li.Le(Nat.add(Nat.mul(2n, x), a), b)) -> Li.Le(Nat.add(Nat.mul(2n, 1n+Nat.add(x, y)), a), 2n+u):
  Li.lin([u, b, x, y, a], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}, Li.Ex.v{0n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.v{4n}}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, {==}, (h, (g, {==})))

def two.node.quan(+u: Nat, +b: Nat, +x: Nat, +y: Nat, +a: Nat, h: Li.Le(Nat.add(Nat.mul(2n, y), b), u), g: Li.Le(Nat.add(Nat.mul(2n, x), 2n+a), b)) -> Li.Le(Nat.add(Nat.mul(2n, 1n+Nat.add(x, y)), a), 2n+u):
  Li.lin([u, b, x, y, a], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{1n}}, Li.Ex.v{0n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{4n}}}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, {==}, (h, (g, {==})))

def three.node(+u: Nat, +b: Nat, +d: Nat, +x: Nat, +y: Nat, +z: Nat, +a: Nat, h: Li.Le(Nat.add(Nat.mul(2n, z), b), u), g: Li.Le(Nat.add(Nat.mul(2n, y), d), b), f: Li.Le(Nat.add(Nat.mul(2n, x), a), d)) -> Li.Le(Nat.add(Nat.mul(2n, 1n+Nat.add(x, Nat.add(y, z))), a), 2n+u):
  Li.lin([u, b, d, x, y, z, a], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{5n}}, Li.Ex.v{1n}}, Li.Ex.v{0n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{6n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}}, Li.Ex.v{6n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, {==}, (h, (g, (f, {==}))))

def mat.node(+u: Nat, +b: Nat, +d: Nat, +x: Nat, +y: Nat, +a: Nat, h: Li.Le(Nat.add(Nat.mul(2n, y), b), u), g: Li.Le(Nat.add(Nat.mul(2n, x), d), b), f: Li.Le(a, d)) -> Li.Le(Nat.add(Nat.mul(2n, 1n+Nat.add(x, y)), a), 2n+u):
  Li.lin([u, b, d, x, y, a], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{1n}}, Li.Ex.v{0n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{2n}}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, {==}, (h, (g, (f, {==}))))

def leaf.node(+u: Nat, +a: Nat, h: Li.Le(a, u)) -> Li.Le(2n+a, 2n+u):
  Li.lin([u, a], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, {==}, (h, {==}))

def name.next(+u: Nat, +a: Nat, h: Li.Le(a, u)) -> Li.Le(a, 2n+u):
  Li.lin([u, a], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{0n}}], Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, {==}, (h, {==}))

def le.same(+a: Nat) -> Li.Le(a, a):
  Li.lin([a], [], Li.Ex.v{0n}, Li.Ex.v{0n}, {==}, {==})

def idx.next(+u: Nat, +i: Nat, +a: Nat, h: Li.Le(2n+Nat.add(Nat.mul(2n, i), a), u)) -> Li.Le(2n+Nat.add(Nat.mul(2n, 1n+i), a), 2n+u):
  Li.lin([u, i, a], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.v{2n}}}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, {==}, (h, {==}))

def var.node(+u: Nat, +i: Nat, +a: Nat, h: Li.Le(2n+Nat.add(Nat.mul(2n, i), a), u)) -> Li.Le(Nat.add(Nat.mul(2n, 1n+i), a), 2n+u):
  Li.lin([u, i, a], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.v{2n}}}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, {==}, (h, {==}))

def idx.node(i: Nat, +a: Nat) -> Li.Le(2n+Nat.add(Nat.mul(2n, i), a), T.Idx.bytes(i, a)):
  match i:
    case 0n:
      le.same(2n+a)
    case 1n+(+p):
      idx.next(T.Idx.bytes(p, a), p, a, idx.node(p, a))

def name.node(k: List<&2, Word(8n)>, +a: Nat) -> Li.Le(a, T.Name.bytes(k, a)):
  match k:
    case Nil{}:
      name.next(a, a, le.same(a))
    case Con{_, +rest}:
      name.next(T.Name.bytes(rest, a), a, name.node(rest, a))

def names.next(+u: Nat, +b: Nat, +a: Nat, h: Li.Le(b, u), g: Li.Le(a, b)) -> Li.Le(a, 2n+u):
  Li.lin([u, b, a], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{0n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{1n}}], Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, {==}, (h, (g, {==})))

def names.node(ks: List<&2, List<&2, Word(8n)>>, +a: Nat) -> Li.Le(a, T.Names.bytes(ks, a)):
  match ks:
    case Nil{}:
      name.next(a, a, le.same(a))
    case Con{+k, +rest}:
      +b = T.Names.bytes(rest, a)
      names.next(T.Name.bytes(k, b), b, a, name.node(k, b), names.node(rest, a))

def term.node(t: Bk.Term, +a: Nat) -> Li.Le(Nat.add(Nat.mul(2n, Pl.Term.units(t)), a), T.Term.bytes(t, a)):
  match t:
    case Bk.Term.Var{+i}:
      var.node(T.Idx.bytes(i, a), i, a, idx.node(i, a))
    case Bk.Term.Ref{+k}:
      leaf.node(T.Name.bytes(k, a), a, name.node(k, a))
    case Bk.Term.Ann{+x, +T}:
      two.node(T.Term.bytes(T, T.Term.bytes(x, a)), T.Term.bytes(x, a), Pl.Term.units(x), Pl.Term.units(T), a, term.node(T, T.Term.bytes(x, a)), term.node(x, a))
    case Bk.Term.Let{_, +v, +f}:
      two.node.quan(T.Term.bytes(f, T.Term.bytes(v, 2n+a)), T.Term.bytes(v, 2n+a), Pl.Term.units(v), Pl.Term.units(f), a, term.node(f, T.Term.bytes(v, 2n+a)), term.node(v, 2n+a))
    case Bk.Term.Typ{+q}:
      one.node(T.Term.bytes(q, a), Pl.Term.units(q), a, term.node(q, a))
    case Bk.Term.Min{+x, +y}:
      two.node(T.Term.bytes(y, T.Term.bytes(x, a)), T.Term.bytes(x, a), Pl.Term.units(x), Pl.Term.units(y), a, term.node(y, T.Term.bytes(x, a)), term.node(x, a))
    case Bk.Term.All{_, +A, +B}:
      two.node.quan(T.Term.bytes(B, T.Term.bytes(A, 2n+a)), T.Term.bytes(A, 2n+a), Pl.Term.units(A), Pl.Term.units(B), a, term.node(B, T.Term.bytes(A, 2n+a)), term.node(A, 2n+a))
    case Bk.Term.Lam{_, +f}:
      one.node.quan(T.Term.bytes(f, 2n+a), Pl.Term.units(f), a, term.node(f, 2n+a))
    case Bk.Term.App{_, +f, +x}:
      two.node.quan(T.Term.bytes(x, T.Term.bytes(f, 2n+a)), T.Term.bytes(f, 2n+a), Pl.Term.units(f), Pl.Term.units(x), a, term.node(x, T.Term.bytes(f, 2n+a)), term.node(f, 2n+a))
    case Bk.Term.Sig{_, +A, +B}:
      two.node.quan(T.Term.bytes(B, T.Term.bytes(A, 2n+a)), T.Term.bytes(A, 2n+a), Pl.Term.units(A), Pl.Term.units(B), a, term.node(B, T.Term.bytes(A, 2n+a)), term.node(A, 2n+a))
    case Bk.Term.Tup{_, +x, +y}:
      two.node.quan(T.Term.bytes(y, T.Term.bytes(x, 2n+a)), T.Term.bytes(x, 2n+a), Pl.Term.units(x), Pl.Term.units(y), a, term.node(y, T.Term.bytes(x, 2n+a)), term.node(x, 2n+a))
    case Bk.Term.Prj{+h}:
      one.node(T.Term.bytes(h, a), Pl.Term.units(h), a, term.node(h, a))
    case Bk.Term.Enu{+ks}:
      leaf.node(T.Names.bytes(ks, a), a, names.node(ks, a))
    case Bk.Term.Lab{+k}:
      leaf.node(T.Name.bytes(k, a), a, name.node(k, a))
    case Bk.Term.Mat{+k, +h, +m}:
      mat.node(T.Term.bytes(m, T.Term.bytes(h, T.Name.bytes(k, a))), T.Term.bytes(h, T.Name.bytes(k, a)), T.Name.bytes(k, a), Pl.Term.units(h), Pl.Term.units(m), a, term.node(m, T.Term.bytes(h, T.Name.bytes(k, a))), term.node(h, T.Name.bytes(k, a)), name.node(k, a))
    case Bk.Term.Efq{}:
      le.same(2n+a)
    case Bk.Term.Eql{+x, +y, +T}:
      three.node(T.Term.bytes(T, T.Term.bytes(y, T.Term.bytes(x, a))), T.Term.bytes(y, T.Term.bytes(x, a)), T.Term.bytes(x, a), Pl.Term.units(x), Pl.Term.units(y), Pl.Term.units(T), a, term.node(T, T.Term.bytes(y, T.Term.bytes(x, a))), term.node(y, T.Term.bytes(x, a)), term.node(x, a))
    case Bk.Term.Rfl{}:
      le.same(2n+a)
    case Bk.Term.Rwt{+e, +P, +f}:
      three.node(T.Term.bytes(f, T.Term.bytes(P, T.Term.bytes(e, a))), T.Term.bytes(P, T.Term.bytes(e, a)), T.Term.bytes(e, a), Pl.Term.units(e), Pl.Term.units(P), Pl.Term.units(f), a, term.node(f, T.Term.bytes(P, T.Term.bytes(e, a))), term.node(P, T.Term.bytes(e, a)), term.node(e, a))

def def.node(+u: Nat, +b: Nat, +d: Nat, +r: Nat, +x: Nat, +y: Nat, +z: Nat, +a: Nat, h: Li.Le(Nat.add(Nat.mul(2n, y), b), u), g: Li.Le(Nat.add(Nat.mul(2n, x), d), b), f: Li.Le(r, d), e: Li.Le(Nat.add(Nat.mul(2n, z), a), r)) -> Li.Le(Nat.add(Nat.mul(2n, 1n+Nat.add(Nat.add(x, y), z)), a), 6n+u):
  Li.lin([u, b, d, r, x, y, z, a], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{5n}}, Li.Ex.v{1n}}, Li.Ex.v{0n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{4n}}, Li.Ex.v{2n}}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{6n}}, Li.Ex.v{7n}}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}, Li.Ex.v{6n}}}}, Li.Ex.v{7n}}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{0n}}, {==}, (h, (g, (f, (e, {==})))))

# a book has two bytes for each node
def defs.node(ds: List<&2, Bk.Def>, +a: Nat) -> Li.Le(Nat.add(Nat.mul(2n, Pr.Book.nodes(ds)), a), T.Defs.bytes(ds, a)):
  match ds:
    case Nil{}:
      name.next(a, a, le.same(a))
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      +r = T.Defs.bytes(rest, a)
      +d = T.Name.bytes(k, r)
      +b = T.Term.bytes(T, d)
      def.node(T.Term.bytes(v, b), b, d, r, Pl.Term.units(T), Pl.Term.units(v), Pr.Book.nodes(rest), a, term.node(v, b), term.node(T, d), name.node(k, r), defs.node(rest, a))

# The laws
# --------

def size.end(+u: Nat, +x: Nat, h: Li.Le(u, Nat.add(x, 0n))) -> Li.Le(u, x):
  Li.lin([u, x], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}], Li.Ex.v{0n}, Li.Ex.v{1n}, {==}, (h, {==}))

def node.end(+u: Nat, +x: Nat, h: Li.Le(Nat.add(Nat.mul(2n, x), 0n), u)) -> Li.Le(Nat.mul(2n, x), u):
  Li.lin([u, x], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.k{0n}}, Li.Ex.v{0n}}], Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.v{0n}, {==}, (h, {==}))

def Rd.book.size(p, ds, read):
  %Equal.sym(Nat, List.length(&2, Word(8n), p), T.Defs.bytes(ds, 0n), T.read.took(p, ds, read)) : Li.Le(_, Pg.Form.size.defs(ds))
  size.end(T.Defs.bytes(ds, 0n), Pg.Form.size.defs(ds), defs.size(ds, 0n))

def Rd.book.nodes(p, ds, read):
  %Equal.sym(Nat, List.length(&2, Word(8n), p), T.Defs.bytes(ds, 0n), T.read.took(p, ds, read)) : Li.Le(Nat.mul(2n, Pr.Book.nodes(ds)), _)
  node.end(T.Defs.bytes(ds, 0n), Pr.Book.nodes(ds), defs.node(ds, 0n))
