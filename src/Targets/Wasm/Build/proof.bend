# Build laws for the WASM target.
# ===============================

import Base
import ../tuning.bend as Tune
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Naive/impl.bend as Nv
import ../../../Compiler/Native/impl.bend as Nt
import ../Object/impl.bend as Ob
import ../../../Compiler/Facts/impl.bend as Fx
import ../../../Compiler/Facts/proofs/both.bend as Fb
import ../../../Compiler/Build/impl.bend as Bd
import ./spec.bend as Sp
import ./impl.bend as Bui
import ../../shared/walk.bend as Wk
import ../../../Compiler/Facts/proof.bend as Fp
import ../../shared/proofs/log.bend as Logs

# FACT: the replay in the words of this target, over variables. With a real book a checker would
# compute all that is known of it to compare the two spellings
def known.ok(+n: Nat, +sg: Nm.Trie<Nv.Sig>, +ifs: Nm.Trie<Bd.Iface>, +fd: Bool, +s: Nt.Side, +d: Bk.Def) ->
  {Sp.Known.replay(Bd.Known{0n, sg, ifs, fd}, s, Wk.Out.log(Ob.Obj, Bui.Known.out(Bd.Known{n, sg, ifs, fd}, s, d)), d) == Some{Wk.Out.obj(Ob.Obj, Bui.Known.out(Bd.Known{n, sg, ifs, fd}, s, d))} : Maybe<&2, Ob.Obj>}:
  Logs.known.ok(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, n, sg, ifs, fd, s, d)

def Sp.the_log_is_the_truth(n, ds, s, d):
  (Wk.Out.log(Ob.Obj, Bui.Known.out(Bd.Known.of(~Tune.limits(), n, ds), s, d)),
    (Logs.log_perm_refl(Wk.Out.log(Ob.Obj, Bui.Known.out(Bd.Known.of(~Tune.limits(), n, ds), s, d))),
      known.ok(n, Nv.Sigs.of(ds), Bd.Defs.ifaces(~Tune.limits(), ds, Bd.Known.found(Bd.Known.of(~Tune.limits(), n, ds)), Nv.Sigs.of(ds), Bd.Defs.of(ds)), Bd.Known.found(Bd.Known.of(~Tune.limits(), n, ds)), s, d)))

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
