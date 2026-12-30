# Build laws for the WASM target.
# ===============================

import Base
import ../tuning.bend as Tune
import ../../../Book/impl.bend as Bk
import ../Object/impl.bend as Ob
import ../../../Compiler/Facts/impl.bend as Fx
import ../../../Compiler/Facts/proofs/both.bend as Fb
import ../../../Compiler/Build/impl.bend as Bd
import ./spec.bend as Sp
import ../../../Compiler/Facts/proof.bend as Fp
import ../../shared/proofs/log.bend as Logs

def Sp.the_log_is_the_truth(n, ds, s, d):
  Logs.truth(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of)(n, ds, s, d)

# What the answer of our solver means
# -----------------------------------

def and.l(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

# FACT: when it found the book ds, it checked a book in which each program does what it does in ds
def found.checked(+n: Nat, +ds: List<&2, Bk.Def>, h: {Bd.Known.found(Bd.Known.of(~Tune.limits(), n, ds)) == True{} : Bool}) -> Sigma<List<&2, Bk.Def>, es => Fp.Checked(ds, es)>:
  +k = Bd.Known.work(Bd.Defs.of(ds))
  Fp.book.checked(ds, k, and.l(Fx.Book.is_found(k, ds), Fx.Book.is_whole(ds),
    (%Fb.book.found_whole.eq(k, ds) : {_ == True{} : Bool}; h)))
