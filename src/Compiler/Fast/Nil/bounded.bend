import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Machine/impl.bend as Mc
import ../../impl.bend as C
import ../../need_big.bend as N
import ./emit.bend as Emit
import ./selection.bend as S

def fits(+p: List<&2, Word(8n)>, b: Bool,
  bound: N.Le(1n+List.length(&2, Word(8n), p), N.D(26n, 1n)),
  small: {Mc.Img.small(p, 0) == b : Bool}) ->
  {Mc.Img.small(p, 0) == True{} : Bool}:
  match b:
    case True{}: small
    case False{}:
      +n = List.length(&2, Word(8n), p)
      +ge = N.le_rw_r(N.D(26n, 1n), Nat.add(U32.to_nat(0), n), n, N.zero_add(n), N.small.len(p, 0, small))
      Empty.absurd({Mc.Img.small(p, 0) == True{} : Bool},
        N.not_succ_le(n, N.le_trans(1n+n, N.D(26n, 1n), n, bound, ge)))

def bounded(+p: List<&2, Word(8n)>, +ty: Bk.Term, +ds: List<&2, Bk.Def>,
  bound: N.Le(1n+List.length(&2, Word(8n), p), N.D(26n, 1n)),
  read: {Bk.Book.read(p) == Some{Con{Bk.Def{Pg.Program.name.main(), ty,
    Bk.Term.Lam{Bk.Quan.Q1{}, Pg.Program.bytes([])}, False{}}, ds}} : Maybe<List<&2, Bk.Def>>}) ->
  {C.Compiler.compile(p) == Emit.bytes() : List<&2, Word(8n)>}:
  S.selection(p, ty, ds, fits(p, Mc.Img.small(p, 0), bound, {==}), read)
