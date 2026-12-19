import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/shared.bend as Sd
import ../../../Program/impl.bend as Pg

# The first definition wins even if a later one shadows its spelling.
# Inspect the term shape before comparing any names. Each comparison is
# bounded by the length of its literal even on a malformed Book.
def accepts(+ds: List<&2, Bk.Def>) -> Bool:
  match ds:
    case Con{Bk.Def{k, _, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{nil}, Bk.Term.Lab{unit}}}, _}, _}:
      Sd.Name.is_eq(k, Pg.Program.name.main()) &&
        (Sd.Name.is_eq(nil, Pg.Program.name.nil()) && Sd.Name.is_eq(unit, Pg.Program.name.unit()))
    case _:
      False{}

# Return a shared suffix. Stop at the first main even if its body is
# unsupported. A thunk keeps the remainder of the search off the hit path.
def branch(hit: Bool, ds: List<&2, Bk.Def>, more: Unit -> List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match hit:
    case True{}: ds
    case False{}: more(Unit{})

def seek(fuel: Nat, +ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match fuel ds:
    case 0n _: ds
    case 1n+_ Nil{}: []
    case 1n+n Con{Bk.Def{k, _, _, _}, tail}:
      branch(Sd.Name.is_eq(k, Pg.Program.name.main()), ds, u => seek(n, tail))

def extend(hit: Bool, fuel: Nat, +ds: List<&2, Bk.Def>) -> Bool:
  match hit fuel:
    case True{} _: True{}
    case False{} 0n: False{}
    case False{} 1n+n: accepts(seek(1n+n, ds))

def probe(fuel: Nat, +ds: List<&2, Bk.Def>) -> Bool:
  extend(accepts(ds), fuel, ds)
