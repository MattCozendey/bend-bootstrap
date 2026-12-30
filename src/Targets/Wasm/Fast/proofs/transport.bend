import Base
import ../../../../Shared/proofs/kit.bend as Kt
import ../../../../Book/impl.bend as Bk
import ../../../../Eval/impl.bend as El
import ../../../../Program/impl.bend as Pg
import ../../../../Session/impl.bend as Ss
import ../../../../Theory/swaps.bend as Sw
import ../../../../Theory/form.bend as Fo
import ../../../../Theory/proofs/swap_session.bend as SE
import ../../../../Compiler/Facts/proofs/used_run.bend as R
import ../../../../Compiler/Facts/proofs/used_names.bend as N
import ../../../../Compiler/Build/proofs/kit.bend as K
import ../../../../Theory/claims.bend as Cl
import ../../../../Theory/ends.bend as En
import ../../../../Theory/proofs/swap_main.bend as SM
import ../../../../Theory/proofs/swap_test.bend as ST
import ../../../../Compiler/Facts/impl.bend as Fx
import ../../../../Compiler/Facts/proofs/used_walk.bend as W
import ../../../../Compiler/Facts/proofs/laws.bend as La
import ../../../../Compiler/Facts/proofs/bridge.bend as Br
import ../../../../Compiler/Fast/impl.bend as F
import ../../../../Compiler/Fast/proof.bend as FP
import ../../../../Compiler/Fast/proofs/agree.bend as Ag
import ../../../../Compiler/Fast/proofs/names.bend as Na
import ../../../../Compiler/Names/impl.bend as Nm
import ../../proofs/modules.bend as Mo
import ../../Model/impl.bend as Wa
import ../../../../Shared/proofs/nums.bend as Nu

# From the swapped book back to the book
# ======================================
#
# The compiler builds F.Fast.book(ds) in place of ds. A session of it gives a trace when one of ds does, for some
# steps per turn: ds agrees with the solver's book es (Facts), es gives what es swapped gives (Sw.Claim.same), and
# es swapped agrees with F.Fast.book(ds).

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

# Sessions of books that agree
# ----------------------------

# a run of a term with the names N stays one with the names N
def run_in(n: Nat, m: Maybe<Bk.Term>, +N: Names(), +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: R.Agree(N, N, ds, es), +h: {R.one(m, N) == True{} : Bool}) -> {R.one(El.Eval.run(n, ds, m), N) == True{} : Bool}:
  match n m:
    case 0n _:
      h
    case 1n+_ None{}:
      {==}
    case 1n++p Some{+t}:
      run_in(p, El.Eval.step(ds, t), N, ds, es, a, R.step.in(t, N, ds, es, a, h))

# the rest of a session, from a Do, names only N
def StepIn(s: Maybe<&2, Ss.Session.Step>, +N: Names()) -> Bool:
  match s:
    case Some{Ss.Session.Step.do{_, k}}:
      N.known(k, N)
    case _:
      True{}

def do_in(+rq: Bk.Term, +k: Bk.Term, +N: Names(),
  h: {N.known(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Ss.Session.name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, rq, Bk.Term.Tup{Bk.Quan.Q1{}, k, Bk.Term.Lab{Pg.Program.name.unit()}}}}, N) == True{} : Bool}) ->
  {N.known(k, N) == True{} : Bool}:
  +b = Bool.and(N.known(k, N), True{})
  Kt.and.l(N.known(k, N), True{}, K.and.r(N.known(rq, N), b, K.and.r(True{}, Bool.and(N.known(rq, N), b), h)))

def isdo_in(-v: Bk.Term, -req: List<&2, Word(8n)>, +k: Bk.Term, +N: Names(), hv: {N.known(v, N) == True{} : Bool}, x: SE.IsDo<v, req, k>) -> {N.known(k, N) == True{} : Bool}:
  match x:
    case SE.IsDo{+rq, e, _}:
      do_in(rq, k, N, (%e : {N.known(_, N) == True{} : Bool}; hv))

def unstep_in(s: Maybe<&2, Ss.Session.Step>, +v: Bk.Term, +N: Names(), hv: {N.known(v, N) == True{} : Bool}, h: {Ss.Session.unstep(v) == s : Maybe<&2, Ss.Session.Step>}) -> {StepIn(s, N) == True{} : Bool}:
  match s:
    case None{}:
      {==}
    case Some{Ss.Session.Step.halt{_}}:
      {==}
    case Some{Ss.Session.Step.do{+req, +k}}:
      isdo_in(v, req, k, N, hv, SE.do.of(Pg.Program.unbytes(v), v, req, k, h))

def stepof_if(b: Bool, +v: Bk.Term, +N: Names(), hv: {N.known(v, N) == True{} : Bool}) -> {StepIn(Ss.Session.step_of.if(b, v), N) == True{} : Bool}:
  match b:
    case True{}:
      unstep_in(Ss.Session.unstep(v), v, N, hv, {==})
    case False{}:
      {==}

def stepof_in(+ds: List<&2, Bk.Def>, r: Maybe<Bk.Term>, +N: Names(), h: {R.one(r, N) == True{} : Bool}) -> {StepIn(Ss.Session.step_of(ds, r), N) == True{} : Bool}:
  match r:
    case None{}:
      {==}
    case Some{+v}:
      stepof_if(El.Eval.vals(ds, v, False{}), v, N, h)

def stepof_same(r: Maybe<Bk.Term>, +N: Names(), +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: R.Agree(N, N, ds, es), h: {R.one(r, N) == True{} : Bool}) ->
  {Ss.Session.step_of(ds, r) == Ss.Session.step_of(es, r) : Maybe<&2, Ss.Session.Step>}:
  match r:
    case None{}:
      {==}
    case Some{+v}:
      %R.vals.same(v, False{}, N, ds, es, a, h) : {Ss.Session.step_of.if(El.Eval.vals(ds, v, False{}), v) == Ss.Session.step_of.if(_, v) : Maybe<&2, Ss.Session.Step>}
      {==}

# a turn and the next ones run in es as in ds, for the same steps
def next_same(+n: Nat, +t: Bk.Term, +N: Names(), +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: R.Agree(N, N, ds, es), +h: {N.known(t, N) == True{} : Bool}) ->
  {Ss.Session.step_of(ds, El.Eval.steps(n, ds, t)) == Ss.Session.step_of(es, El.Eval.steps(n, es, t)) : Maybe<&2, Ss.Session.Step>}:
  %R.runs(n, Some{t}, N, ds, es, a, h) : {Ss.Session.step_of(ds, El.Eval.steps(n, ds, t)) == Ss.Session.step_of(es, _) : Maybe<&2, Ss.Session.Step>}
  stepof_same(El.Eval.steps(n, ds, t), N, ds, es, a, run_in(n, Some{t}, N, ds, es, a, h))

def turn_same(rs: List<&2, List<&2, Word(8n)>>, st: Maybe<&2, Ss.Session.Step>, ns: List<&2, Nat>, +N: Names(), +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: R.Agree(N, N, ds, es), +hs: {StepIn(st, N) == True{} : Bool}) ->
  {Ss.Session.gives.turn(ds, rs, st, ns) == Ss.Session.gives.turn(es, rs, st, ns) : Maybe<&2, Ss.Session.Trace>}:
  match rs st ns:
    case _ None{} _:
      {==}
    case _ Some{Ss.Session.Step.halt{_}} _:
      {==}
    case Nil{} Some{Ss.Session.Step.do{_, _}} _:
      {==}
    case Con{_, _} Some{Ss.Session.Step.do{_, _}} Nil{}:
      {==}
    case Con{+r, +rs2} Some{Ss.Session.Step.do{+req, +k}} Con{+n, +ns2}:
      +t = Ss.Session.resume(k, r)
      +kt : {N.known(t, N) == True{} : Bool} = N.both(N.known(k, N), N.known(Pg.Program.bytes(r), N), hs, R.bytes(r, N))
      +A = Ss.Session.step_of(ds, El.Eval.steps(n, ds, t))
      +B = Ss.Session.step_of(es, El.Eval.steps(n, es, t))
      +hA : {StepIn(A, N) == True{} : Bool} = stepof_in(ds, El.Eval.steps(n, ds, t), N, run_in(n, Some{t}, N, ds, es, a, kt))
      Equal.cong(Maybe<&2, Ss.Session.Trace>, Maybe<&2, Ss.Session.Trace>, x => Ss.Session.trace.cons(req, x), Ss.Session.gives.turn(ds, rs2, A, ns2), Ss.Session.gives.turn(es, rs2, B, ns2),
        Equal.trans(Maybe<&2, Ss.Session.Trace>, Ss.Session.gives.turn(ds, rs2, A, ns2), Ss.Session.gives.turn(es, rs2, A, ns2), Ss.Session.gives.turn(es, rs2, B, ns2),
          turn_same(rs2, A, ns2, N, ds, es, a, hA),
          Equal.cong(Maybe<&2, Ss.Session.Step>, Maybe<&2, Ss.Session.Trace>, s => Ss.Session.gives.turn(es, rs2, s, ns2), A, B, next_same(n, t, N, ds, es, a, kt))))

# FACT: books that agree on names with main among them give the same session, for the same steps
def session_same(ns: List<&2, Nat>, +i: List<&2, Word(8n)>, +as: List<&2, List<&2, Word(8n)>>, +N: Names(), +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: R.Agree(N, N, ds, es),
  +hm: {N.has(N, Pg.Program.name.main()) == True{} : Bool}) ->
  {Ss.Session.gives.of(Some{ds}, ns, i, as) == Ss.Session.gives.of(Some{es}, ns, i, as) : Maybe<&2, Ss.Session.Trace>}:
  match ns:
    case Nil{}:
      {==}
    case Con{+n, +ns2}:
      +t = Pg.Program.start(i)
      +kt : {N.known(t, N) == True{} : Bool} = N.both(N.has(N, Pg.Program.name.main()), N.known(Pg.Program.bytes(i), N), hm, R.bytes(i, N))
      +A = Ss.Session.step_of(ds, El.Eval.steps(n, ds, t))
      +B = Ss.Session.step_of(es, El.Eval.steps(n, es, t))
      +hA : {StepIn(A, N) == True{} : Bool} = stepof_in(ds, El.Eval.steps(n, ds, t), N, run_in(n, Some{t}, N, ds, es, a, kt))
      Equal.trans(Maybe<&2, Ss.Session.Trace>, Ss.Session.gives.turn(ds, as, A, ns2), Ss.Session.gives.turn(es, as, A, ns2), Ss.Session.gives.turn(es, as, B, ns2),
        turn_same(as, A, ns2, N, ds, es, a, hA),
        Equal.cong(Maybe<&2, Ss.Session.Step>, Maybe<&2, Ss.Session.Trace>, s => Ss.Session.gives.turn(es, as, s, ns2), A, B, next_same(n, t, N, ds, es, a, kt)))

def agree_to(+i: List<&2, Word(8n)>, +as: List<&2, List<&2, Word(8n)>>, -tr: Ss.Session.Trace, +N: Names(), +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: R.Agree(N, N, ds, es),
  +hm: {N.has(N, Pg.Program.name.main()) == True{} : Bool}, x: Sw.Traces(ds, i, as, tr)) -> Sw.Traces(es, i, as, tr):
  match x:
    case (+ns, e):
      (ns, Equal.trans(Maybe<&2, Ss.Session.Trace>, Ss.Session.gives.of(Some{es}, ns, i, as), Ss.Session.gives.of(Some{ds}, ns, i, as), Some{tr},
        Equal.sym(Maybe<&2, Ss.Session.Trace>, Ss.Session.gives.of(Some{ds}, ns, i, as), Ss.Session.gives.of(Some{es}, ns, i, as), session_same(ns, i, as, N, ds, es, a, hm)), e))

def agree_from(+i: List<&2, Word(8n)>, +as: List<&2, List<&2, Word(8n)>>, -tr: Ss.Session.Trace, +N: Names(), +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: R.Agree(N, N, ds, es),
  +hm: {N.has(N, Pg.Program.name.main()) == True{} : Bool}, x: Sw.Traces(es, i, as, tr)) -> Sw.Traces(ds, i, as, tr):
  match x:
    case (+ns, e):
      (ns, Equal.trans(Maybe<&2, Ss.Session.Trace>, Ss.Session.gives.of(Some{ds}, ns, i, as), Ss.Session.gives.of(Some{es}, ns, i, as), Some{tr}, session_same(ns, i, as, N, ds, es, a, hm), e))

# so a trace of one is a trace of the other
def traces_agree(+i: List<&2, Word(8n)>, +as: List<&2, List<&2, Word(8n)>>, -tr: Ss.Session.Trace, +N: Names(), +ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, +a: R.Agree(N, N, ds, es),
  +hm: {N.has(N, Pg.Program.name.main()) == True{} : Bool}) -> Sw.Iff(Sw.Traces(ds, i, as, tr), Sw.Traces(es, i, as, tr)):
  (x => agree_to(i, as, tr, N, ds, es, a, hm, x), y => agree_from(i, as, tr, N, ds, es, a, hm, y))

# The book that the solver found
# ------------------------------

# es agrees with ds on names N that main is among
type Pin<-ds: List<&2, Bk.Def>, -es: List<&2, Bk.Def>> is Data:
  Pin{N: Names(), agree: R.Agree(N, N, ds, es), main: {N.has(N, Pg.Program.name.main()) == True{} : Bool}}

# so it does on the laws js too
type Pinned<-ds: List<&2, Bk.Def>, -es: List<&2, Bk.Def>, -js: Names()> is Data:
  Pinned{N: Names(), agree: R.Agree(N, N, ds, es), main: {N.has(N, Pg.Program.name.main()) == True{} : Bool}, laws: {N.sub(js, N) == True{} : Bool}}

def Question.ds(q: Maybe<&2, Fx.Question>) -> List<&2, Bk.Def>:
  match q:
    case Some{Fx.Question{ds, _}}:
      ds
    case None{}:
      Nil{}

def Question.has(q: Maybe<&2, Fx.Question>) -> Bool:
  match q:
    case Some{_}:
      True{}
    case None{}:
      False{}

def used.pin(+ds: List<&2, Bk.Def>, +js: Names(), +T: Bk.Term, +out: List<&2, Bk.Def>,
  wh: K.P2({N.sub(Con{Pg.Program.name.main(), js}, W.names(out)) == True{} : Bool}, W.Wholes(out, ds, W.names(out)))) -> Pinned<ds, Fx.Used.book(T, out), js>:
  match wh:
    case Tuple{+sub, +all}:
      Pinned{W.names(out), W.agree(out, out, Fx.Start.defs(T), ds, all, all, N.sub.refl(W.names(out))), N.sub.at(Con{Pg.Program.name.main(), js}, W.names(out), Pg.Program.name.main(), sub, {==}),
        K.and.r(N.has(W.names(out), Pg.Program.name.main()), N.sub(js, W.names(out)), sub)}

def walk.pin(w: Fx.Walk, +n: Nat, +ds: List<&2, Bk.Def>, +js: Names(), +T: Bk.Term, +x: Fx.Links, -es: List<&2, Bk.Def>, -ls: Fx.Links,
  ew: {Fx.Used.walk.from(n, Fx.Defs.of(ds), Con{Pg.Program.name.main(), js}) == w : Fx.Walk}, eq: {Fx.Walk.question(T, w, x) == Some{Fx.Question{es, ls}} : Maybe<&2, Fx.Question>}) -> Pinned<ds, es, js>:
  match w:
    case Fx.Walk{+seen, +out, +more, True{}}:
      (%Equal.cong(Maybe<&2, Fx.Question>, List<&2, Bk.Def>, q => Question.ds(q), Some{Fx.Question{Fx.Used.book(T, out), x}}, Some{Fx.Question{es, ls}}, eq) : Pinned<ds, _, js>;
        used.pin(ds, js, T, out, La.from.used(n, ds, seen, out, more, Con{Pg.Program.name.main(), js}, ew)))
    case Fx.Walk{_, _, _, False{}}:
      K.ff(Pinned<ds, es, js>, Equal.cong(Maybe<&2, Fx.Question>, Bool, q => Question.has(q), None{}, Some{Fx.Question{es, ls}}, eq))

def main.pin(m: Maybe<&2, Fx.Link>, +ds: List<&2, Bk.Def>, +js: Names(), +x: Fx.Links, -es: List<&2, Bk.Def>, -ls: Fx.Links,
  eq: {Fx.Laws.question.of(m, Fx.Trie.links(Fx.Defs.of(ds)), js, x) == Some{Fx.Question{es, ls}} : Maybe<&2, Fx.Question>}) -> Pinned<ds, es, js>:
  match m:
    case None{}:
      K.ff(Pinned<ds, es, js>, Equal.cong(Maybe<&2, Fx.Question>, Bool, q => Question.has(q), None{}, Some{Fx.Question{es, ls}}, eq))
    case Some{Fx.Link{Bk.Def{_, +T, _, _}, _, _, _, _, _, _, _}}:
      +ks = {Con{Pg.Program.name.main(), js} : Names()}
      walk.pin(Fx.Used.walk.from(Fx.Walk.room(), Fx.Defs.of(ds), ks), Fx.Walk.room(), ds, js, T, x, es, ls, {==},
        (%La.links.from(Fx.Walk.room(), Fx.Defs.of(ds), ks) : {Fx.Walk.question(T, _, x) == Some{Fx.Question{es, ls}} : Maybe<&2, Fx.Question>}; eq))

# FACT: the book es that the solver gets for ds and the laws js agrees with ds on names that main is among
def laws.pin(+ds: List<&2, Bk.Def>, +js: Names(), -es: List<&2, Bk.Def>, -ls: Fx.Links, eq: {Fx.Laws.book(Fx.Defs.of(ds), js) == Some{Fx.Question{es, ls}} : Maybe<&2, Fx.Question>}) -> Pinned<ds, es, js>:
  +t = Fx.Trie.links(Fx.Defs.of(ds))
  +m = Nm.Trie.get(Fx.Link, Pg.Program.name.main(), t)
  main.pin(m, ds, js, Fx.Links.on(Fx.Link.starts(m), t), es, ls, eq)

# The gate
# --------

# what the gate checked when the compiler swaps the rules Con{r, more} in ds
type Open<-ds: List<&2, Bk.Def>, -r: Sw.Rule, -more: List<&2, Sw.Rule>> is Data:
  Open{js: Names(), es: List<&2, Bk.Def>, ls: Fx.Links, p: Nat,
    ej: {Fx.Trie.laws(Fx.Defs.of(ds)) == js : Names()}, ek: {F.Gate.work(Fx.Trie.steps(Fx.Defs.of(ds))) == 1n+p : Nat},
    eq: {Fx.Laws.book(Fx.Defs.of(ds), js) == Some{Fx.Question{es, ls}} : Maybe<&2, Fx.Question>},
    found: {Fx.Defs.are_found(U32.from_nat(1n+p), es, ls) == True{} : Bool},
    fits: {F.Gate.fits(js, es, F.Rules.of(es, js)) == True{} : Bool},
    er: {F.Gate.rules(True{}, F.Rules.of(es, js)) == Con{r, more} : List<&2, Sw.Rule>}}

def Rules.has(rs: List<&2, Sw.Rule>) -> Bool:
  match rs:
    case Nil{}:
      False{}
    case Con{_, _}:
      True{}

def no_rules(-A: Type, -r: Sw.Rule, -more: List<&2, Sw.Rule>, e: {Nil{} == Con{r, more} : List<&2, Sw.Rule>}) -> A:
  K.ff(A, Equal.cong(List<&2, Sw.Rule>, Bool, x => Rules.has(x), Nil{}, Con{r, more}, e))

def gate_of(b: Bool, +ds: List<&2, Bk.Def>, +js: Names(), +es: List<&2, Bk.Def>, +ls: Fx.Links, +p: Nat, -r: Sw.Rule, -more: List<&2, Sw.Rule>,
  ej: {Fx.Trie.laws(Fx.Defs.of(ds)) == js : Names()}, ek: {F.Gate.work(Fx.Trie.steps(Fx.Defs.of(ds))) == 1n+p : Nat}, eq: {Fx.Laws.book(Fx.Defs.of(ds), js) == Some{Fx.Question{es, ls}} : Maybe<&2, Fx.Question>},
  found: {Fx.Defs.are_found(U32.from_nat(1n+p), es, ls) == True{} : Bool}, eb: {F.Gate.fits(js, es, F.Rules.of(es, js)) == b : Bool},
  e: {F.Gate.rules(b, F.Rules.of(es, js)) == Con{r, more} : List<&2, Sw.Rule>}) -> Open<ds, r, more>:
  match b:
    case True{}:
      Open{js, es, ls, p, ej, ek, eq, found, eb, e}
    case False{}:
      no_rules(Open<ds, r, more>, r, more, e)

def gate_found(b: Bool, +ds: List<&2, Bk.Def>, +js: Names(), +es: List<&2, Bk.Def>, +ls: Fx.Links, +p: Nat, -r: Sw.Rule, -more: List<&2, Sw.Rule>,
  ej: {Fx.Trie.laws(Fx.Defs.of(ds)) == js : Names()}, ek: {F.Gate.work(Fx.Trie.steps(Fx.Defs.of(ds))) == 1n+p : Nat}, eq: {Fx.Laws.book(Fx.Defs.of(ds), js) == Some{Fx.Question{es, ls}} : Maybe<&2, Fx.Question>},
  eb: {Fx.Defs.are_found(U32.from_nat(1n+p), es, ls) == b : Bool}, e: {F.Gate.found(b, es, js) == Con{r, more} : List<&2, Sw.Rule>}) -> Open<ds, r, more>:
  match b:
    case True{}:
      gate_of(F.Gate.fits(js, es, F.Rules.of(es, js)), ds, js, es, ls, p, r, more, ej, ek, eq, eb, {==}, e)
    case False{}:
      no_rules(Open<ds, r, more>, r, more, e)

def gate_asked(k: Nat, q: Maybe<&2, Fx.Question>, +ds: List<&2, Bk.Def>, +js: Names(), -r: Sw.Rule, -more: List<&2, Sw.Rule>,
  ej: {Fx.Trie.laws(Fx.Defs.of(ds)) == js : Names()}, ek: {F.Gate.work(Fx.Trie.steps(Fx.Defs.of(ds))) == k : Nat}, eq: {Fx.Laws.book(Fx.Defs.of(ds), js) == q : Maybe<&2, Fx.Question>},
  e: {F.Gate.asked(k, js, q) == Con{r, more} : List<&2, Sw.Rule>}) -> Open<ds, r, more>:
  match k q:
    case 1n+(+p) Some{Fx.Question{+es, +ls}}:
      gate_found(Fx.Defs.are_found(U32.from_nat(1n+p), es, ls), ds, js, es, ls, p, r, more, ej, ek, eq, {==}, e)
    case 0n _:
      no_rules(Open<ds, r, more>, r, more, e)
    case 1n+_ None{}:
      no_rules(Open<ds, r, more>, r, more, e)

def gate_laws(js: Names(), +ds: List<&2, Bk.Def>, -r: Sw.Rule, -more: List<&2, Sw.Rule>, ej: {Fx.Trie.laws(Fx.Defs.of(ds)) == js : Names()},
  e: {F.Gate.laws(Fx.Defs.of(ds), js) == Con{r, more} : List<&2, Sw.Rule>}) -> Open<ds, r, more>:
  match js:
    case Nil{}:
      no_rules(Open<ds, r, more>, r, more, e)
    case Con{+j, +rest}:
      gate_asked(F.Gate.work(Fx.Trie.steps(Fx.Defs.of(ds))), Fx.Laws.book(Fx.Defs.of(ds), Con{j, rest}), ds, Con{j, rest}, r, more, ej, {==}, {==}, e)

# FACT: when the compiler swaps the rules Con{r, more} in ds, the gate passed
def gate_open(+ds: List<&2, Bk.Def>, -r: Sw.Rule, -more: List<&2, Sw.Rule>, e: {F.Fast.rules(ds) == Con{r, more} : List<&2, Sw.Rule>}) -> Open<ds, r, more>:
  gate_laws(Fx.Trie.laws(Fx.Defs.of(ds)), ds, r, more, {==}, e)

# The swapped book
# ----------------

def then_l(a: Bool, -b: Unit -> Bool, h: {Fx.And.then(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

# what es swapped is: the order of the walk, with the calls of the rules swapped
def Swapped.of(+js: Names(), +r: Sw.Rule, +more: List<&2, Sw.Rule>, +es: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  F.Book.order(js, F.Book.swap(Con{r, more}, es))

# what the gate gives: es agrees with ds, es swapped gives what es gives, and main of es fits
type Gate.Is<-ds: List<&2, Bk.Def>, -r: Sw.Rule, -more: List<&2, Sw.Rule>> is Type:
  Gate.Is{js: Names(), es: List<&2, Bk.Def>, ls: Fx.Links, pin: Pinned<ds, es, js>,
    book: Sw.Swapped<es, Con{r, more}, Swapped.of(js, r, more, es)>, fits: {Fo.Main.fits(es) == True{} : Bool},
    ej: {Fx.Trie.laws(Fx.Defs.of(ds)) == js : Names()}, eq: {Fx.Laws.book(Fx.Defs.of(ds), js) == Some{Fx.Question{es, ls}} : Maybe<&2, Fx.Question>},
    er: {F.Rules.of(es, js) == Con{r, more} : List<&2, Sw.Rule>}}

def gate_is(+ds: List<&2, Bk.Def>, +r: Sw.Rule, +more: List<&2, Sw.Rule>, o: Open<ds, r, more>) -> Gate.Is<ds, r, more>:
  match o:
    case Open{+js, +es, +ls, +p, ej, ek, +eq, +found, +fits, +er}:
      +rs = F.Rules.of(es, js)
      +fs = Swapped.of(js, r, more, es)
      +A = F.Main.is_program(El.Book.get(es, Pg.Program.name.main()))
      +B = Fo.Main.fits(es)
      +C = En.Book.is_short(es)
      +D = Cl.Book.is_live(fs)
      +E = En.Book.is_short(fs)
      +g : {Bool.and(Bool.and(Bool.and(Bool.and(A, B), C), D), E) == True{} : Bool} = (%er : {F.Gate.fits(js, es, _) == True{} : Bool}; fits)
      +g4 = Kt.and.l(Bool.and(Bool.and(Bool.and(A, B), C), D), E, g)
      +g3 = Kt.and.l(Bool.and(Bool.and(A, B), C), D, g4)
      +g2 = Kt.and.l(Bool.and(A, B), C, g3)
      +nw = then_l(Fx.Defs.are_new(es, Nm.Trie.empty{}), u => Fx.Groups.are_found(U32.from_nat(1n+p), Fx.Groups.of(es), Fx.Defs.shelf(es), ls), found)
      Gate.Is{js, es, ls, laws.pin(ds, js, es, ls, eq),
        Sw.Swapped{K.p2.fst(Cl.Defs.Typed(es, es), {Cl.Book.is_live(es) == True{} : Bool}, Br.found.typed(U32.from_nat(1n+p), es, ls, found)), K.p2.snd(Cl.Defs.Typed(es, es), {Cl.Book.is_live(es) == True{} : Bool}, Br.found.typed(U32.from_nat(1n+p), es, ls, found)),
          K.and.r(Bool.and(A, B), C, g3), (%er : Sw.Rules.Hold(es, _); ST.rules_held()(es, rs, FP.rules.held(es, js))),
          FP.swapped(r, more, js, es, nw), K.and.r(Bool.and(Bool.and(A, B), C), D, g4), K.and.r(Bool.and(Bool.and(Bool.and(A, B), C), D), E, g)},
        K.and.r(A, B, g2), ej, eq, er}

# the book that the compiler swaps agrees with es swapped on the same names (Ag.agree.fast)
def fast.pin(+ds: List<&2, Bk.Def>, +r: Sw.Rule, +more: List<&2, Sw.Rule>, +js: Names(), +es: List<&2, Bk.Def>, x: Pinned<ds, es, js>, +er: {F.Rules.of(es, js) == Con{r, more} : List<&2, Sw.Rule>}) ->
  Pin<F.Book.swap(Con{r, more}, ds), Swapped.of(js, r, more, es)>:
  match x:
    case Pinned{+N, +a, +hm, +hj}:
      Pin{N, Ag.agree.fast(N, N, ds, es, r, more, js, a, (%er : {Na.Bs.known(_, N) == True{} : Bool}; Na.rules.known(es, js, N, Ag.laws.named(js, N, ds, es, a, hj)))), hm}

def pin_of(-ds: List<&2, Bk.Def>, -es: List<&2, Bk.Def>, -js: Names(), x: Pinned<ds, es, js>) -> Pin<ds, es>:
  match x:
    case Pinned{+N, +a, +hm, _}:
      Pin{N, a, hm}

# Traces
# ------

def T(ds: List<&2, Bk.Def>, i: List<&2, Word(8n)>, as: List<&2, List<&2, Word(8n)>>, tr: Ss.Session.Trace) -> Type:
  Sw.Traces(ds, i, as, tr)

def iff_trans(-A: Type, -B: Type, -C: Type, x: Sw.Iff(A, B), y: Sw.Iff(B, C)) -> Sw.Iff(A, C):
  match x y:
    case Tuple{f, g} Tuple{h, k}:
      (a => h(f(a)), c => g(k(c)))

def iff_sym(-A: Type, -B: Type, x: Sw.Iff(A, B)) -> Sw.Iff(B, A):
  match x:
    case (f, g):
      (g, f)

def iff_fwd(-A: Type, -B: Type, x: Sw.Iff(A, B), a: A) -> B:
  match x:
    case (f, _):
      f(a)

def iff_back(-A: Type, -B: Type, x: Sw.Iff(A, B), b: B) -> A:
  match x:
    case (_, g):
      g(b)

def iff_refl(-A: Type) -> Sw.Iff(A, A):
  (a => a, a => a)

def pin_traces(+ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>, x: Pin<ds, es>, +i: List<&2, Word(8n)>, +as: List<&2, List<&2, Word(8n)>>, -tr: Ss.Session.Trace) -> Sw.Iff(T(ds, i, as, tr), T(es, i, as, tr)):
  match x:
    case Pin{+N, +a, +hm}:
      traces_agree(i, as, tr, N, ds, es, a, hm)

def same_of(-es: List<&2, Bk.Def>, -fs: List<&2, Bk.Def>, -i: List<&2, Word(8n)>, +as: List<&2, List<&2, Word(8n)>>, +tr: Ss.Session.Trace,
  x: Sigma<(@+o: List<&2, Word(8n)> -> Sw.Iff(Sw.Gives(es, i, o), Sw.Gives(fs, i, o))), _ => (@+as: List<&2, List<&2, Word(8n)>> -> @+tr: Ss.Session.Trace -> Sw.Iff(T(es, i, as, tr), T(fs, i, as, tr)))>) ->
  Sw.Iff(T(es, i, as, tr), T(fs, i, as, tr)):
  match x:
    case (_, f):
      f(as, tr)

def gate_traces(+ds: List<&2, Bk.Def>, +r: Sw.Rule, +more: List<&2, Sw.Rule>, g: Gate.Is<ds, r, more>, +i: List<&2, Word(8n)>, +as: List<&2, List<&2, Word(8n)>>, +tr: Ss.Session.Trace) ->
  Sw.Iff(T(ds, i, as, tr), T(F.Book.swap(Con{r, more}, ds), i, as, tr)):
  match g:
    case Gate.Is{+js, +es, +ls, +pin, +book, +fits, +ej, +eq, +er}:
      +fs = Swapped.of(js, r, more, es)
      iff_trans(T(ds, i, as, tr), T(es, i, as, tr), T(F.Book.swap(Con{r, more}, ds), i, as, tr), pin_traces(ds, es, pin_of(ds, es, js, pin), i, as, tr),
        iff_trans(T(es, i, as, tr), T(fs, i, as, tr), T(F.Book.swap(Con{r, more}, ds), i, as, tr), same_of(es, fs, i, as, tr, SM.same()(es, Con{r, more}, fs, book, fits, i)),
          iff_sym(T(F.Book.swap(Con{r, more}, ds), i, as, tr), T(fs, i, as, tr), pin_traces(F.Book.swap(Con{r, more}, ds), fs, fast.pin(ds, r, more, js, es, pin, er), i, as, tr))))

def rules_traces(rs: List<&2, Sw.Rule>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +as: List<&2, List<&2, Word(8n)>>, +tr: Ss.Session.Trace, e: {F.Fast.rules(ds) == rs : List<&2, Sw.Rule>}) ->
  Sw.Iff(T(ds, i, as, tr), T(F.Book.swap(rs, ds), i, as, tr)):
  match rs:
    case Nil{}:
      iff_refl(T(ds, i, as, tr))
    case Con{+r, +more}:
      gate_traces(ds, r, more, gate_is(ds, r, more, gate_open(ds, r, more, e)), i, as, tr)

# FACT: a session of the book that the compiler compiles gives a trace when one of ds gives it, for some steps per turn
def same_traces(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +as: List<&2, List<&2, Word(8n)>>, +tr: Ss.Session.Trace) -> Sw.Iff(T(ds, i, as, tr), T(F.Fast.book(ds), i, as, tr)):
  rules_traces(F.Fast.rules(ds), ds, i, as, tr, {==})

# The laws of the compiler
# ------------------------

def right_of(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +tr: Ss.Session.Trace, x: T(F.Fast.book(ds), i, rs, tr)) -> T(ds, i, rs, tr):
  iff_back(T(ds, i, rs, tr), T(F.Fast.book(ds), i, rs, tr), same_traces(ds, i, rs, tr), x)

def fast.right(+ds: List<&2, Bk.Def>, +w: Mo.Bytes(), h: Mo.Right(w, Some{F.Fast.book(ds)})) -> Mo.Right(w, Some{ds}):
  +f => +i => +rs => +eng => +tr => hr => right_of(ds, i, rs, tr, h(f, i, rs, eng, tr, hr))

def fine_at(-w: Mo.Bytes(), -ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +tr: Ss.Session.Trace, +m: Word(Nu.n64()),
  h: Mo.Fine(w, Some{F.Fast.book(ds)}), x: T(F.Fast.book(ds), i, rs, tr)) ->
  Sigma<Nat, f => @+gs: List<&2, Bool> -> @+a: Bool -> @+cs: List<&2, Nat> -> @+x: List<&2, Bool> -> Mo.Outcomes(Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, gs, a, cs, x}), tr)>:
  match x:
    case (+ns, e):
      h(i, rs, ns, tr, m, e)

def fast.fine(+ds: List<&2, Bk.Def>, +w: Mo.Bytes(), h: Mo.Fine(w, Some{F.Fast.book(ds)})) -> Mo.Fine(w, Some{ds}):
  +i => +rs => +ns => +tr => +m => hd => fine_at(w, ds, i, rs, tr, m, h, iff_fwd(T(ds, i, rs, tr), T(F.Fast.book(ds), i, rs, tr), same_traces(ds, i, rs, tr), (ns, hd)))
