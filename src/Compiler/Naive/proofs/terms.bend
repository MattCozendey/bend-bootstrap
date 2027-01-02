# names for the terms that the proofs of this area write again and again

import Base
import ../../../Book/impl.bend as Im
import ../../../Eval/impl.bend as Im2
import ../impl.bend as Im3
import ../../Names/impl.bend as Im4
import ../../Code/impl.bend as Im5
import ../../../Shared/shared.bend as Sh

def App.Var(q: Im.Quan, f: Im.Term, v: Nat) -> Im.Term:
  Im.Term.App{q, f, Im.Term.Var{v}}

def call.App(ds: List<&2, Im.Def>, q: Im.Quan, f: Im.Term, x: Im.Term) -> Maybe<Im.Term>:
  Im2.Eval.call(ds, Im.Term.App{q, f, x})

def is_eq.unit(j: List<&2, Word(8n)>) -> Bool:
  Sh.Name.is_eq(j, Im5.Name.unit())

def waits.callWalk(ds: List<&2, Im.Def>, q: Im.Quan, f: Im.Term, x: Im.Term) -> Bool:
  Im2.Eval.waits(Im2.Eval.callWalk(ds, Im.Term.App{q, f, x}))

def find.code(ds: List<&2, Im.Def>, k: List<&2, Word(8n)>) -> Maybe<&2, Im5.Def>:
  Im5.Def.find(Im3.Book.code(ds), k)

def exp.stuck() -> Im5.Val:
  Im5.Val.exp{Im5.Code.stuck{}, Im5.Val.nil{}}

def of.is_fun(+v2: Im.Term) -> Im3.Sig:
  Im3.Sig.of(Im3.Term.is_fun(v2), Im3.Term.arity(v2))

def get.of(k: List<&2, Word(8n)>, ds: List<&2, Im.Def>) -> Maybe<&2, (Im3.Sig)>:
  Im4.Trie.get(Im3.Sig, k, Im3.Sigs.of(ds))

def takes.head(f: Im.Term) -> Bool:
  Im2.Term.takes(Im2.Term.head(f))

