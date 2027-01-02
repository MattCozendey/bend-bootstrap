# names for the terms that the proofs of this area write again and again

import Base
import ../../../Book/impl.bend as Im
import ../impl.bend as Im2
import ../../../Eval/impl.bend as Im3

def tup.live(+q2: Im.Quan, +a: Im.Term, +t: Im.Term, +ds: List<&2, Im.Def>) -> Maybe<Im.Term>:
  Im3.Eval.step.tup(q2, a, t, Im3.Quan.live(q2), Im3.Eval.step(ds, a), Im3.Eval.vals(ds, a, False{}), Im3.Eval.step(ds, t))

def names.rest(t: Im.Term, js: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  Im2.Term.names(t, Im2.Part.rest{}, js)

def min.step(+x: Im.Term, +y: Im.Term, +ds: List<&2, Im.Def>) -> Maybe<Im.Term>:
  Im3.Eval.step.min(x, y, Im3.Eval.step(ds, x), Im3.Eval.vals(ds, x, False{}), Im3.Eval.step(ds, y), Im3.Eval.vals(ds, y, False{}), Im3.Eval.meet(x, y))

def names.none(T: Im.Term, ks: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  Im2.Term.names(T, Im2.Part.none{}, ks)

def app.step(+q: Im.Quan, +f: Im.Term, +x: Im.Term, +ds: List<&2, Im.Def>) -> Maybe<Im.Term>:
  Im3.Eval.step.app(q, f, x, Im3.Eval.step(ds, f), Im3.Eval.vals(ds, f, False{}), Im3.Quan.live(q), Im3.Eval.step(ds, x), Im3.Eval.vals(ds, x, False{}), Im3.Eval.redex(ds, q, f, x))

def names.all(T: Im.Term, ks: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  Im2.Term.names(T, Im2.Part.all{}, ks)

def names.all2(b: Im.Term, T: Im.Term, ks: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  Im2.Term.names(b, Im2.Part.all{}, names.all(T, ks))

