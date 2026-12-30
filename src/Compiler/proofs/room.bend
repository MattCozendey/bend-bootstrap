# What enough memory gives
# ========================

import Base
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../../Shared/proofs/lin.bend as Li
import ./memory.bend as Me

def size.is(+ds: List<&2, Bk.Def>) -> {Pg.Program.size.of(Some{ds}) == Pg.Form.size.defs(ds) : Nat}:
  {==}

def memory.is(+m: Word(64n)) -> {Pg.Program.memory(m) == Nat.mul(65536n, Nat.min(Word.to_nat(64n, m), 65536n)) : Nat}:
  {==}

def big.to(+ds: List<&2, Bk.Def>, +L: Nat, +m: Word(64n), big: {Nat.is_le(Nat.add(Nat.mul(64n, Nat.add(Pg.Program.size.of(Some{ds}), L)), 16777216n), Pg.Program.memory(m)) == True{} : Bool}) ->
  Li.Le(Nat.add(Nat.mul(64n, Nat.add(Pg.Form.size.defs(ds), L)), 16777216n), Nat.mul(65536n, Nat.min(Word.to_nat(64n, m), 65536n))):
  %size.is(ds) : Li.Le(Nat.add(Nat.mul(64n, Nat.add(_, L)), 16777216n), Nat.mul(65536n, Nat.min(Word.to_nat(64n, m), 65536n)))
  %memory.is(m) : Li.Le(Nat.add(Nat.mul(64n, Nat.add(Pg.Program.size.of(Some{ds}), L)), 16777216n), _)
  Me.le.of(Nat.add(Nat.mul(64n, Nat.add(Pg.Program.size.of(Some{ds}), L)), 16777216n), Pg.Program.memory(m), big)
