# What enough memory gives
# ========================

import Base
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../../Shared/proofs/lin.bend as Li
import ../../Shared/proofs/arith.bend as A

def big.to(+ds: List<&2, Bk.Def>, +L: Nat, +m: Word(64n), big: {Nat.is_le(Nat.add(Nat.mul(64n, Nat.add(Pg.Program.size.of(Some{ds}), L)), 16777216n), Pg.Program.memory(m)) == True{} : Bool}) ->
  Li.Le(Nat.add(Nat.mul(64n, Nat.add(Pg.Form.size.defs(ds), L)), 16777216n), Nat.mul(65536n, Nat.min(Word.to_nat(64n, m), 65536n))):
  -t2 = Nat.mul(65536n, Nat.min(Word.to_nat(64n, m), 65536n))
  -t1 = Nat.add(Nat.mul(64n, Nat.add(Pg.Program.size.of(Some{ds}), L)), 16777216n)
  %{{==} : {Pg.Program.size.of(Some{ds}) == Pg.Form.size.defs(ds) : Nat}} : Li.Le(Nat.add(Nat.mul(64n, Nat.add(_, L)), 16777216n), t2)
  %{{==} : {Pg.Program.memory(m) == t2 : Nat}} : Li.Le(t1, _)
  A.le.to(t1, Pg.Program.memory(m), Pg.Program.memory(m), big, {==})
