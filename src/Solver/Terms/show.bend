import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ./impl.bend as T
import ./machine.bend as M
import ./synth.bend as Y

# Show
# ====
#
# The text of a term of the solver, in the form of the kernel's printer (Term.show of
# bendtt.lean): a suggestion goes back to an agent as this text.

# Types
# -----

# the names of the defs by index, and the names of the labels, the last number first, and how
# many there are
type Names is Data:
  Names{keys: M.Table<List<&2, Word(8n)>>, labels: List<&2, List<&2, Word(8n)>>, count: Nat}

# Parts
# -----

# the bytes of the codes, then rest
def Show.codes(cs: List<&2, U32>, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match cs:
    case Nil{}:
      rest
    case Con{c, more}:
      Con{Sd.Byte.from_u32(c), Show.codes(more, rest)}

# the bytes k, then rest
def Show.bytes(k: List<&2, Word(8n)>, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match k:
    case Nil{}:
      rest
    case Con{b, more}:
      Con{b, Show.bytes(more, rest)}

# the digits of a number that is not 0, then rest
def Show.digits(f: Nat, n: Nat, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match f n:
    case 0n _:
      rest
    case _ 0n:
      rest
    case 1n+g 1n++m:
      Show.digits(g, Nat.div(1n+m, 10n), Con{Sd.Word.from_nat(8n, Nat.add(48n, Nat.mod(1n+m, 10n))), rest})

# the name of the variable bound at the depth n: x and the number
def Show.var(n: Nat, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      Show.codes([120, 48], rest)
    case 1n+m:
      Con{Sd.Byte.from_u32(120), Show.digits(20n, 1n+m, rest)}

def Show.mark(q: Bk.Quan, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match q:
    case Bk.Quan.Q0{}:
      Con{Sd.Byte.from_u32(45), rest}
    case Bk.Quan.Q1{}:
      rest
    case Bk.Quan.Q2{}:
      Con{Sd.Byte.from_u32(43), rest}

def Names.at(xs: List<&2, List<&2, Word(8n)>>, n: Nat) -> List<&2, Word(8n)>:
  match xs n:
    case Nil{} _:
      Nil{}
    case Con{k, _} 0n:
      k
    case Con{_, rest} 1n+m:
      Names.at(rest, m)

# the name of a label
def Names.label(ns: Names, l: T.Label) -> List<&2, Word(8n)>:
  match ns l:
    case Names{_, labels, count} T.Label{i}:
      Names.at(labels, Nat.sub(Nat.sub(count, i), 1n))

def Names.key(k: Maybe<&2, List<&2, Word(8n)>>) -> List<&2, Word(8n)>:
  match k:
    case Some{n}:
      n
    case None{}:
      [Sd.Byte.from_u32(63)]

# the name of the def at an index
def Names.def(ns: Names, d: Nat) -> List<&2, Word(8n)>:
  match ns:
    case Names{keys, _, _}:
      Names.key(M.Table.get(List<&2, Word(8n)>, keys, d))

def Name.is_unit(k: List<&2, Word(8n)>) -> Bool:
  Sd.Name.is_eq(k, [Sd.Byte.from_u32(40), Sd.Byte.from_u32(41)])

def Show.dot(unit: Bool, k: List<&2, Word(8n)>, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match unit:
    case True{}:
      Show.bytes(k, rest)
    case False{}:
      Con{Sd.Byte.from_u32(46), Show.bytes(k, rest)}

# a label as a term: () as it is, any other name after a dot
def Show.label(+k: List<&2, Word(8n)>, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Show.dot(Name.is_unit(k), k, rest)

# the names of the labels, with a comma between two
def Show.enum(ks: List<&2, T.Label>, +ns: Names, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match ks:
    case Nil{}:
      rest
    case Con{k, Nil{}}:
      Show.bytes(Names.label(ns, k), rest)
    case Con{k, more}:
      Show.bytes(Names.label(ns, k), Show.codes([44, 32], Show.enum(more, ns, rest)))

# The text
# --------

# the text of the term t under d binders, then rest
def Tm.show(t: T.Tm, +d: Nat, +ns: Names, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match t:
    case T.Tm.Var{i}:
      Show.var(Nat.sub(Nat.sub(d, i), 1n), rest)
    case T.Tm.Ref{r}:
      Show.bytes(Names.def(ns, r), rest)
    case T.Tm.Out{k}:
      Show.bytes(k, rest)
    case T.Tm.Ann{x, A}:
      Con{Sd.Byte.from_u32(123), Tm.show(x, d, ns, Show.codes([32, 58, 32], Tm.show(A, d, ns, Con{Sd.Byte.from_u32(125), rest})))}
    case T.Tm.Let{q, v, f}:
      Con{
        Sd.Byte.from_u32(33),
        Show.mark(q, Show.var(d, Show.codes([32, 61, 32], Tm.show(v, d, ns, Show.codes([59, 32], Tm.show(f, 1n+d, ns, rest))))))
      }
    case T.Tm.Typ{q}:
      Show.codes([42, 40], Tm.show(q, d, ns, Con{Sd.Byte.from_u32(41), rest}))
    case T.Tm.Min{a, b}:
      Con{Sd.Byte.from_u32(40), Tm.show(a, d, ns, Show.codes([32, 60, 38, 62, 32], Tm.show(b, d, ns, Con{Sd.Byte.from_u32(41), rest})))}
    case T.Tm.All{q, A, B}:
      Show.codes(
        [226, 136, 128],
        Show.mark(q, Show.var(d, Show.codes([32, 58, 32], Tm.show(A, d, ns, Show.codes([32, 45, 62, 32], Tm.show(B, 1n+d, ns, rest))))))
      )
    case T.Tm.Lam{q, f}:
      Show.codes([206, 187], Show.mark(q, Show.var(d, Show.codes([32, 61, 62, 32], Tm.show(f, 1n+d, ns, rest)))))
    case T.Tm.App{q, f, x}:
      Con{Sd.Byte.from_u32(40), Tm.show(f, d, ns, Con{Sd.Byte.from_u32(32), Show.mark(q, Tm.show(x, d, ns, Con{Sd.Byte.from_u32(41), rest}))})}
    case T.Tm.Sig{q, A, B}:
      Show.codes(
        [206, 163],
        Show.mark(q, Show.var(d, Show.codes([32, 58, 32], Tm.show(A, d, ns, Show.codes([32, 45, 62, 32], Tm.show(B, 1n+d, ns, rest))))))
      )
    case T.Tm.Tup{q, a, b}:
      Con{Sd.Byte.from_u32(40), Show.mark(q, Tm.show(a, d, ns, Show.codes([44, 32], Tm.show(b, d, ns, Con{Sd.Byte.from_u32(41), rest}))))}
    case T.Tm.Prj{h}:
      Show.codes([206, 187, 123, 40, 44, 41, 58, 32], Tm.show(h, d, ns, Con{Sd.Byte.from_u32(125), rest}))
    case T.Tm.Enu{ks}:
      Con{Sd.Byte.from_u32(60), Show.enum(ks, ns, Con{Sd.Byte.from_u32(62), rest})}
    case T.Tm.Lab{k}:
      Show.label(Names.label(ns, k), rest)
    case T.Tm.Mat{k, h, m}:
      Show.codes(
        [206, 187, 123],
        Show.label(Names.label(ns, k), Show.codes([58, 32], Tm.show(h, d, ns, Show.codes([59, 32], Tm.show(m, d, ns, Con{Sd.Byte.from_u32(125), rest})))))
      )
    case T.Tm.Efq{}:
      Show.codes([206, 187, 123, 125], rest)
    case T.Tm.Eql{a, b, A}:
      Con{
        Sd.Byte.from_u32(123),
        Tm.show(a, d, ns, Show.codes([32, 61, 61, 32], Tm.show(b, d, ns, Show.codes([32, 58, 32], Tm.show(A, d, ns, Con{Sd.Byte.from_u32(125), rest})))))
      }
    case T.Tm.Rfl{}:
      Show.codes([123, 61, 61, 125], rest)
    case T.Tm.Rwt{e, P, f}:
      Con{
        Sd.Byte.from_u32(37),
        Tm.show(
          e,
          d,
          ns,
          Show.codes(
            [32, 58, 32],
            Show.var(d, Show.codes([44, 32], Show.var(1n+d, Show.codes([32, 61, 62, 32], Tm.show(P, 2n+d, ns, Show.codes([59, 32], Tm.show(f, d, ns, rest)))))))
          )
        )
      }

# Holes
# -----

# a ∀ for each variable in reach, the outermost first, then rest
def Show.binders(types: List<&2, T.Tm>, d: Nat, +ns: Names, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match types d:
    case Con{U, more} 1n++e:
      Show.binders(
        more,
        e,
        ns,
        Show.codes([226, 136, 128], Show.var(e, Show.codes([32, 58, 32], Tm.show(U, e, ns, Show.codes([32, 45, 62, 32], rest)))))
      )
    case _ _:
      rest

# a line for each hole: ? and its goal as the statement of a lemma, over the variables in
# reach. A body of that type, applied to those variables, fills the hole
def Show.holes(hs: List<&2, Y.Hole>, +ns: Names, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match hs:
    case Nil{}:
      rest
    case Con{Y.Hole{+size, types, A}, more}:
      Show.codes(
        [10, 63, 32, 58, 32],
        Show.binders(types, size, ns, Tm.show(A, size, ns, Show.holes(more, ns, rest)))
      )
