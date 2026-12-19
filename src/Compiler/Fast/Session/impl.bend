import Base
import ../../../Book/impl.bend as B
import ../../../Program/impl.bend as P
import ../../impl.bend as C
import ../State/impl.bend as S
import ./demand.bend as I
import ../Optimize/impl.bend as O
import ../Nil/emit.bend as E
import ./journal.bend as J
import ./recognize.bend as R
import ./wire.bend as W

# Compile each published revision. Reduction and lookup are shared
# between the ordered view and the persistent name directory.
def hit(+index: I.Index(), journal: J.Journal) -> Bool:
  R.accepts(J.leads(journal), I.get(index))

type Revision is Data:
  Revision{bytes: List<&2, Word(8n)>, journal: J.Journal}

def publish(ok: Bool, journal: J.Journal, cached: List<&2, Word(8n)>) -> Revision:
  match ok:
    case True{}: Revision{cached, journal}
    case False{}:
      +ds = J.flush(journal)
      Revision{C.Compiler.reference(ds), J.from(ds)}

def output(r: Revision) -> List<&2, Word(8n)>:
  match r:
    case Revision{bytes, _}: bytes

def after(r: Revision) -> J.Journal:
  match r:
    case Revision{_, j}: j

def loop(batches: List<&2, W.Batch>, index: I.Index(), journal: J.Journal, +cached: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match batches:
    case Nil{}: []
    case Con{W.Batch{fuel, edits}, tail}:
      +es = O.reduce(fuel, edits)
      +next = I.batch(es, index)
      +log = J.advance(es, journal)
      +r = publish(hit(next, log), log, cached)
      W.frame(output(r), loop(tail, next, after(r), cached))

def compile(trace: Maybe<W.Trace>) -> List<&2, Word(8n)>:
  match trace:
    case None{}: []
    case Some{W.Trace{+ds, batches}}:
      loop(batches, I.from(ds), J.from(ds), E.bytes())
