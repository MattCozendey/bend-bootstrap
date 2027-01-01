# What enough memory gives
# ========================

import Base
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../../Shared/proofs/lin.bend as Li
import ./memory.bend as Me
import ../../Shared/proofs/nums.bend as Nu

def size.is(+ds: List<&2, Bk.Def>) -> {Pg.Program.size.of(Some{ds}) == Pg.Form.size.defs(ds) : Nat}:
  {==}

def memory.is(+m: Word(Nu.n64())) -> {Pg.Program.memory(m) == Nat.mul(Nu.n65536(), Nat.min(Word.to_nat(Nu.n64(), m), Nu.n65536())) : Nat}:
  {==}

def big.to(+ds: List<&2, Bk.Def>, +L: Nat, +m: Word(Nu.n64()), big: {Nat.is_le(Nat.add(Nat.mul(Nu.n64(), Nat.add(Pg.Program.size.of(Some{ds}), L)), Nu.n16777216()), Pg.Program.memory(m)) == True{} : Bool}) ->
  Li.Le(Nat.add(Nat.mul(Nu.n64(), Nat.add(Pg.Form.size.defs(ds), L)), Nu.n16777216()), Nat.mul(Nu.n65536(), Nat.min(Word.to_nat(Nu.n64(), m), Nu.n65536()))):
  %size.is(ds) : Li.Le(Nat.add(Nat.mul(Nu.n64(), Nat.add(_, L)), Nu.n16777216()), Nat.mul(Nu.n65536(), Nat.min(Word.to_nat(Nu.n64(), m), Nu.n65536())))
  %memory.is(m) : Li.Le(Nat.add(Nat.mul(Nu.n64(), Nat.add(Pg.Program.size.of(Some{ds}), L)), Nu.n16777216()), _)
  Me.le.of(Nat.add(Nat.mul(Nu.n64(), Nat.add(Pg.Program.size.of(Some{ds}), L)), Nu.n16777216()), Pg.Program.memory(m), big)
