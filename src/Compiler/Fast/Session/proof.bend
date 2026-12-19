import Base
import ../../../Book/impl.bend as B
import ../../../Program/impl.bend as P
import ../../../Eval/impl.bend as El
import ../../impl.bend as C
import ../impl.bend as F
import ../Nil/impl.bend as N
import ../Nil/emit.bend as E
import ./demand.bend as I
import ../Index/spec.bend as IS
import ../Optimize/impl.bend as O
import ../Optimize/spec.bend as OS
import ../Optimize/stable.bend as Stable
import ../State/impl.bend as S
import ./demand_proof.bend as IP
import ./journal.bend as J
import ./journal_proof.bend as JP
import ./recognize.bend as R
import ./recognize_proof.bend as RP
import ./wire.bend as W
import ./impl.bend as M

# The reference folds the original edits in order and compiles each
# complete decoded revision from scratch, without an optimization budget.
def full(batches: List<&2, W.Batch>, ds: List<&2, B.Def>) -> List<&2, Word(8n)>:
  match batches:
    case Nil{}: []
    case Con{W.Batch{_, es}, tail}:
      +next = IS.edited(es, ds)
      W.frame(C.Compiler.compile.of(True{}, Some{next}), full(tail, next))

def hit(+index: I.Index(), +j: J.Journal, +ds: List<&2, B.Def>,
  ix: IP.Valid(index, ds), eq: {J.flush(j) == ds : List<&2, B.Def>}, h: JP.valid(j)) ->
  {M.hit(index, j) == N.accepts(ds) : Bool}:
  +k = P.Program.name.main()
  +head = Equal.trans(Bool, J.leads(j), J.head(J.flush(j)), J.head(ds), h,
    Equal.cong(List<&2, B.Def>, Bool, x => J.head(x), J.flush(j), ds, eq))
  %Equal.sym(Bool, J.leads(j), J.head(ds), head) :
    {R.accepts(_, I.get(index)) == N.accepts(ds) : Bool}
  %Equal.sym(Maybe<B.Def>, I.get(index), El.Book.get(ds, k), IP.read(index, ds, ix)) :
    {R.accepts(J.head(ds), _) == N.accepts(ds) : Bool}
  RP.same(ds)

def output(+ok: Bool, +j: J.Journal, +ds: List<&2, B.Def>, eq: {J.flush(j) == ds : List<&2, B.Def>}) ->
  {M.output(M.publish(ok, j, E.bytes())) == C.Compiler.choose(ds, F.Fast.select(ok)) : List<&2, Word(8n)>}:
  match ok:
    case True{}: {==}
    case False{}:
      Equal.cong(List<&2, B.Def>, List<&2, Word(8n)>, x => C.Compiler.reference(x), J.flush(j), ds, eq)

def keep(ok: Bool, +j: J.Journal, h: JP.valid(j)) -> JP.valid(M.after(M.publish(ok, j, E.bytes()))):
  match ok:
    case True{}: h
    case False{}: JP.start(J.flush(j))

def retain(ok: Bool, +j: J.Journal) ->
  {J.flush(M.after(M.publish(ok, j, E.bytes()))) == J.flush(j) : List<&2, B.Def>}:
  match ok:
    case True{}: {==}
    case False{}: JP.initial(J.flush(j))

def flush(+es: List<&2, S.Edit>, +j: J.Journal, +ds: List<&2, B.Def>,
  eq: {J.flush(j) == ds : List<&2, B.Def>}) ->
  {J.flush(J.advance(es, j)) == IS.edited(es, ds) : List<&2, B.Def>}:
  Equal.trans(List<&2, B.Def>, J.flush(J.advance(es, j)), IS.edited(es, J.flush(j)), IS.edited(es, ds),
    JP.batch(es, j), Equal.cong(List<&2, B.Def>, List<&2, B.Def>, x => IS.edited(es, x), J.flush(j), ds, eq))

def compiled(+index: I.Index(), +j: J.Journal, +ds: List<&2, B.Def>,
  ix: IP.Valid(index, ds), +eq: {J.flush(j) == ds : List<&2, B.Def>}, h: JP.valid(j)) ->
  {M.output(M.publish(M.hit(index, j), j, E.bytes())) == C.Compiler.compile.of(True{}, Some{ds}) : List<&2, Word(8n)>}:
  %hit(index, j, ds, ix, eq, h) :
    {M.output(M.publish(M.hit(index, j), j, E.bytes())) == C.Compiler.choose(ds, F.Fast.select(_)) : List<&2, Word(8n)>}
  output(M.hit(index, j), j, ds, eq)

def loop(batches: List<&2, W.Batch>, +index: I.Index(), +j: J.Journal, +ds: List<&2, B.Def>,
  ix: IP.Valid(index, ds), eq: {J.flush(j) == ds : List<&2, B.Def>}, h: JP.valid(j)) ->
  {M.loop(batches, index, j, E.bytes()) == full(batches, ds) : List<&2, Word(8n)>}:
  match batches:
    case Nil{}: {==}
    case Con{W.Batch{+fuel, +edits}, +tail}:
      +es = O.reduce(fuel, edits)
      +next = I.batch(es, index)
      +log = J.advance(es, j)
      +changed = IS.edited(es, ds)
      +ok = M.hit(next, log)
      +r = M.publish(ok, log, E.bytes())
      +ix2 = IP.reduced(es, index, ds, ix)
      +eq2 = flush(es, j, ds, eq)
      +h2 = JP.step(es, j, h)
      +saved = Equal.trans(List<&2, B.Def>, J.flush(M.after(r)), J.flush(log), changed, retain(ok, log), eq2)
      %OS.publication(fuel, ds, edits) :
        {W.frame(M.output(r), M.loop(tail, next, M.after(r), E.bytes())) ==
          W.frame(C.Compiler.compile.of(True{}, Some{_}), full(tail, _)) : List<&2, Word(8n)>}
      %compiled(next, log, changed, ix2, eq2, h2) :
        {W.frame(M.output(r), M.loop(tail, next, M.after(r), E.bytes())) == W.frame(_, full(tail, changed)) : List<&2, Word(8n)>}
      Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, x => W.frame(M.output(r), x),
        M.loop(tail, next, M.after(r), E.bytes()), full(tail, changed),
        loop(tail, next, M.after(r), changed, ix2, saved, keep(ok, log, h2)))

def fresh(trace: Maybe<W.Trace>) -> List<&2, Word(8n)>:
  match trace:
    case None{}: []
    case Some{W.Trace{ds, batches}}: full(batches, ds)

def equivalent(trace: Maybe<W.Trace>) ->
  {M.compile(trace) == fresh(trace) : List<&2, Word(8n)>}:
  match trace:
    case None{}: {==}
    case Some{W.Trace{+ds, +batches}}:
      loop(batches, I.from(ds), J.from(ds), ds, IP.from(ds), JP.initial(ds), JP.start(ds))
