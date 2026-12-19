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
