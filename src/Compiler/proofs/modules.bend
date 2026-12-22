# compiler: what the module of a program does
# ===========================================
#
# From the ends of a program in the low language (core.bend, memory.bend) to those of its
# module (Link/spec.bend): the four laws of sessions, for the module w of a program of the
# book ds, and for the module of a program that ends at once with a status.

import Base
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../../Session/impl.bend as Sn
import ../../Session/spec.bend as Sp
import ../../Wasm/impl.bend as Wa
import ../Naive/turns.bend as Nu
import ../Naive/proofs/kit.bend as K
import ../Naive/proofs/lin.bend as Li
import ../Native/impl.bend as Nt
import ../Flow/spec.bend as Fs
import ../Select/proofs/spec.bend as Ss
import ../Select/proofs/status_run.bend as Sr
import ../Select/proofs/status_valid.bend as Sv
import ../Select/proofs/proof.bend as Sf
import ../Link/spec.bend as Ls
import ../Build/program.bend as Pr
import ./answers.bend as An
import ./core.bend as Co
import ./memory.bend as Me
import ../Select/proofs/run_proof.bend as RunsFill
import ../Link/proofs/laws.bend as LinkFill

def Bytes() -> Data:
  List<&2, Word(8n)>

# The laws, for a module
# ----------------------
#
# r: the book of the module w, if its bytes are one. With r = Book.read(p) and
# w = compile(p) these are the laws of Session/spec.bend.

def Right(-w: Bytes(), -r: Maybe<List<&2, Bk.Def>>) -> Type:
  @+f: Nat -> @+i: Bytes() -> @+rs: List<&2, Bytes()> -> @+eng: Wa.Wasm.Engine -> @+tr: Sn.Session.Trace -> @h: {Wa.Wasm.run_session(f, w, i, rs, eng) == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome} ->
    Sigma<List<&2, Nat>, ns => {Sn.Session.gives.of(r, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>

# Ends
# ----

# the end that an outcome is of
def Outcome.end(o: Wa.Wasm.SessionOutcome) -> Nt.End:
  match o:
    case Wa.Wasm.SessionOutcome.halt{r, b}:
      Nt.End.halt{r, b}
    case Wa.Wasm.SessionOutcome.yield{r}:
      Nt.End.yield{r}
    case Wa.Wasm.SessionOutcome.out_of_memory{}:
      Nt.End.memory{}
    case Wa.Wasm.SessionOutcome.no_result{}:
      Nt.End.none{}
    case _:
      Nt.End.more{}

def outcome.end(tr: Sn.Session.Trace) -> {Outcome.end(Sp.Session.outcome_of(tr)) == Nu.Trace.end(tr) : Nt.End}:
  match tr:
    case Sn.Session.Trace.halt{_, _}:
      {==}
    case Sn.Session.Trace.yield{_}:
      {==}

# an outcome that says tr is of the end that says it
def said.end(+o: Wa.Wasm.SessionOutcome, +tr: Sn.Session.Trace, h: {o == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome}) -> {Outcome.end(o) == Nu.Trace.end(tr) : Nt.End}:
  Equal.trans(Nt.End, Outcome.end(o), Outcome.end(Sp.Session.outcome_of(tr)), Nu.Trace.end(tr), Equal.cong(Wa.Wasm.SessionOutcome, Nt.End, u => Outcome.end(u), o, Sp.Session.outcome_of(tr), h), outcome.end(tr))

def no.more(-X: Type, +tr: Sn.Session.Trace, h: {Nt.End.more{} == Nu.Trace.end(tr) : Nt.End}) -> X:
  An.end.no(X, tr, Nt.End.more{}, {==}, h)

def session.inv(e: Nt.End, +tr: Sn.Session.Trace, h: {Ls.End.session(e) == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome}) -> {e == Nu.Trace.end(tr) : Nt.End}:
  match e:
    case Nt.End.halt{+r, +b}:
      said.end(Wa.Wasm.SessionOutcome.halt{r, b}, tr, h)
    case Nt.End.yield{+r}:
      said.end(Wa.Wasm.SessionOutcome.yield{r}, tr, h)
    case Nt.End.memory{}:
      said.end(Wa.Wasm.SessionOutcome.out_of_memory{}, tr, h)
    case Nt.End.none{}:
      said.end(Wa.Wasm.SessionOutcome.no_result{}, tr, h)
    case Nt.End.trap{}:
      no.more({Nt.End.trap{} == Nu.Trace.end(tr) : Nt.End}, tr, said.end(Wa.Wasm.SessionOutcome.trap{}, tr, h))
    case Nt.End.wrong{}:
      no.more({Nt.End.wrong{} == Nu.Trace.end(tr) : Nt.End}, tr, said.end(Wa.Wasm.SessionOutcome.not_done{}, tr, h))
    case Nt.End.more{}:
      no.more({Nt.End.more{} == Nu.Trace.end(tr) : Nt.End}, tr, said.end(Wa.Wasm.SessionOutcome.not_done{}, tr, h))

# No wrong trace
# --------------

# what a_session_ends_only_as_its_program_does says of an outcome o and the end e
def Only(-e: Nt.End, -o: Wa.Wasm.SessionOutcome) -> Type:
  {e == Nt.End.wrong{} : Nt.End} | {o == Ls.End.session(e) : Wa.Wasm.SessionOutcome} | {o == Wa.Wasm.SessionOutcome.not_done{} : Wa.Wasm.SessionOutcome} |
    {o == Wa.Wasm.SessionOutcome.out_of_stack{} : Wa.Wasm.SessionOutcome} | {o == Wa.Wasm.SessionOutcome.refused{} : Wa.Wasm.SessionOutcome}

def other(-X: Type, -o: Wa.Wasm.SessionOutcome, +u: Wa.Wasm.SessionOutcome, +tr: Sn.Session.Trace, m: {Outcome.end(u) == Nt.End.more{} : Nt.End}, h: {o == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome}, g: {o == u : Wa.Wasm.SessionOutcome}) -> X:
  no.more(X, tr, Equal.trans(Nt.End, Nt.End.more{}, Outcome.end(u), Nu.Trace.end(tr), Equal.sym(Nt.End, Outcome.end(u), Nt.End.more{}, m),
    said.end(u, tr, (%g : {_ == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome}; h : {u == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome}))))

# so an outcome that says tr is of an end that says tr
def only.said(+e: Nt.End, +o: Wa.Wasm.SessionOutcome, +tr: Sn.Session.Trace, d: Only(e, o), nw: {e != Nt.End.wrong{} : Nt.End}, h: {o == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome}) -> {e == Nu.Trace.end(tr) : Nt.End}:
  match d:
    case Inl{w}:
      Empty.absurd({e == Nu.Trace.end(tr) : Nt.End}, nw(w))
    case Inr{Inl{s}}:
      session.inv(e, tr, (%s : {_ == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome}; h : {Ls.End.session(e) == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome}))
    case Inr{Inr{Inl{g}}}:
      other({e == Nu.Trace.end(tr) : Nt.End}, o, Wa.Wasm.SessionOutcome.not_done{}, tr, {==}, h, g)
    case Inr{Inr{Inr{Inl{g}}}}:
      other({e == Nu.Trace.end(tr) : Nt.End}, o, Wa.Wasm.SessionOutcome.out_of_stack{}, tr, {==}, h, g)
    case Inr{Inr{Inr{Inr{g}}}}:
      other({e == Nu.Trace.end(tr) : Nt.End}, o, Wa.Wasm.SessionOutcome.refused{}, tr, {==}, h, g)

# Programs of a book
# ------------------

def Valid(+p: Fs.Prog) -> Type:
  &ds: List<&2, Nat> -> {Nt.Program.is_valid(Ls.Source.program(Ss.Prog.source(p)), ds) == True{} : Bool}

def valid(+p: Fs.Prog, +ok: {Fs.Prog.is_ok(p) == True{} : Bool}) -> Valid(p):
  Ss.a_program_is_valid(p, ok)

# when the module of p says tr, p does
def prog.said(+p: Fs.Prog, +ok: {Fs.Prog.is_ok(p) == True{} : Bool}, +w: Bytes(), made: {Ls.Source.module(Ss.Prog.source(p)) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}, v: Valid(p), +f: Nat, +i: Bytes(), +rs: List<&2, Bytes()>, +m: Word(64n), +gs: List<&2, Bool>, +a: Bool, +cs: List<&2, Nat>, +x: List<&2, Bool>, +tr: Sn.Session.Trace,
  safe: Fs.Safe(p, i, rs), h: {Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, gs, a, cs, x}) == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome}) -> {Co.Low(f, p, i, rs, m, gs) == Nu.Trace.end(tr) : Nt.End}:
  (+ds, valid) = v
  only.said(Co.Low(f, p, i, rs, m, gs), Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, gs, a, cs, x}), tr, Ls.a_session_ends_only_as_its_program_does(Ss.Prog.source(p), ds, w, valid, made, f, i, rs, m, gs, a, cs, x),
    Ss.a_run_is_never_wrong(p, ok, i, rs, safe, f, Nat.min(Word.to_nat(64n, m), 65536n), Co.pages.fit(m), gs), h)

# the book ds has the program with the homes hs, and w is its module
def right.at(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hs.ok: Pr.Homes.are_ok(n, ds, hs), +ok: {Fs.Prog.is_ok(Pr.Book.prog(n, ds, hs)) == True{} : Bool}, +w: Bytes(), +made: {Ls.Source.module(Ss.Prog.source(Pr.Book.prog(n, ds, hs))) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}, +f: Nat, +i: Bytes(), +rs: List<&2, Bytes()>, eng: Wa.Wasm.Engine, +tr: Sn.Session.Trace,
  h: {Wa.Wasm.run_session(f, w, i, rs, eng) == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome}) -> &ns: List<&2, Nat> -> {Sn.Session.gives.of(Some{ds}, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}:
  match eng:
    case Wa.Wasm.Engine{+m, +gs, +a, +cs, +x}:
      Co.sound(n, ds, hs, hs.ok, ok, f, i, rs, m, gs, tr, prog.said(Pr.Book.prog(n, ds, hs), ok, w, made, valid(Pr.Book.prog(n, ds, hs), ok), f, i, rs, m, gs, a, cs, x, tr, Pr.prog.safe(n, ds, hs, hs.ok, i, rs), h))

def right.prog(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hs.ok: Pr.Homes.are_ok(n, ds, hs), +ok: {Fs.Prog.is_ok(Pr.Book.prog(n, ds, hs)) == True{} : Bool}, +w: Bytes(), +made: {Ls.Source.module(Ss.Prog.source(Pr.Book.prog(n, ds, hs))) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> Right(w, Some{ds}):
  f => i => rs => eng => tr => h => right.at(n, ds, hs, hs.ok, ok, w, made, f, i, rs, eng, tr, h)

# No other failure
# ----------------

def Outcomes(-o: Wa.Wasm.SessionOutcome, +tr: Sn.Session.Trace) -> Type:
  {o == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome} | {o == Wa.Wasm.SessionOutcome.out_of_memory{} : Wa.Wasm.SessionOutcome} |
    {o == Wa.Wasm.SessionOutcome.out_of_stack{} : Wa.Wasm.SessionOutcome} | {o == Wa.Wasm.SessionOutcome.refused{} : Wa.Wasm.SessionOutcome}

def Fine(-w: Bytes(), -r: Maybe<List<&2, Bk.Def>>) -> Type:
  @+i: Bytes() -> @+rs: List<&2, Bytes()> -> @+ns: List<&2, Nat> -> @+tr: Sn.Session.Trace -> @+m: Word(64n) -> @h: {Sn.Session.gives.of(r, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>} ->
    Sigma<Nat, f => @+gs: List<&2, Bool> -> @+a: Bool -> @+cs: List<&2, Nat> -> @+x: List<&2, Bool> -> Outcomes(Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, gs, a, cs, x}), tr)>

def session.tr(tr: Sn.Session.Trace) -> {Ls.End.session(Nu.Trace.end(tr)) == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome}:
  match tr:
    case Sn.Session.Trace.halt{_, _}:
      {==}
    case Sn.Session.Trace.yield{_}:
      {==}

def known.tr(tr: Sn.Session.Trace) -> {Ls.End.is_known(Nu.Trace.end(tr)) == True{} : Bool}:
  match tr:
    case Sn.Session.Trace.halt{_, _}:
      {==}
    case Sn.Session.Trace.yield{_}:
      {==}

def Told(-e: Nt.End, +tr: Sn.Session.Trace) -> Type:
  {Ls.End.session(e) == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome} | {Ls.End.session(e) == Wa.Wasm.SessionOutcome.out_of_memory{} : Wa.Wasm.SessionOutcome}

# both facts from what an end says
def says.then(-e: Nt.End, +tr: Sn.Session.Trace, -G: Type, s: Co.Says(e, tr), f: @k: {Ls.End.is_known(e) == True{} : Bool} -> @d: Told(e, tr) -> G) -> G:
  match s:
    case Inl{r}:
      Co.use(@k: {Ls.End.is_known(e) == True{} : Bool} -> @d: Told(e, tr) -> G, G,
        (%Equal.sym(Nt.End, e, Nu.Trace.end(tr), r) : @f: (@k: {Ls.End.is_known(_) == True{} : Bool} -> @d: Told(_, tr) -> G) -> G; f => f(known.tr(tr), Inl{session.tr(tr)})
          : @f: (@k: {Ls.End.is_known(e) == True{} : Bool} -> @d: Told(e, tr) -> G) -> G), f)
    case Inr{r}:
      Co.use(@k: {Ls.End.is_known(e) == True{} : Bool} -> @d: Told(e, tr) -> G, G,
        (%Equal.sym(Nt.End, e, Nt.End.memory{}, r) : @f: (@k: {Ls.End.is_known(_) == True{} : Bool} -> @d: Told(_, tr) -> G) -> G; f => f({==}, Inr{{==}})
          : @f: (@k: {Ls.End.is_known(e) == True{} : Bool} -> @d: Told(e, tr) -> G) -> G), f)

# what a_session_ends_when_its_program_does says of an outcome o and the end e
def When(-e: Nt.End, -o: Wa.Wasm.SessionOutcome, -a: Bool, -cs: List<&2, Nat>) -> Type:
  {o == Ls.End.session(e) : Wa.Wasm.SessionOutcome} | ({a == False{} : Bool} & {o == Wa.Wasm.SessionOutcome.refused{} : Wa.Wasm.SessionOutcome}) |
    ({Wa.Wasm.holds(cs, Pg.Program.frames()) == False{} : Bool} & {o == Wa.Wasm.SessionOutcome.out_of_stack{} : Wa.Wasm.SessionOutcome})

def when.told(-e: Nt.End, -o: Wa.Wasm.SessionOutcome, -a: Bool, -cs: List<&2, Nat>, +tr: Sn.Session.Trace, d: When(e, o, a, cs), t: Told(e, tr)) -> Outcomes(o, tr):
  match d t:
    case Inl{s} Inl{u}:
      Inl{Equal.trans(Wa.Wasm.SessionOutcome, o, Ls.End.session(e), Sp.Session.outcome_of(tr), s, u)}
    case Inl{s} Inr{u}:
      Inr{Inl{Equal.trans(Wa.Wasm.SessionOutcome, o, Ls.End.session(e), Wa.Wasm.SessionOutcome.out_of_memory{}, s, u)}}
    case Inr{Inl{(_, g)}} _:
      Inr{Inr{Inr{g}}}
    case Inr{Inr{(_, g)}} _:
      Inr{Inr{Inl{g}}}

# The functions c of a program are a variable here too.

def Valued(+c: Ls.Source) -> Type:
  &ds: List<&2, Nat> -> {Nt.Program.is_valid(Ls.Source.program(c), ds) == True{} : Bool}

# after f0 steps the program c says tr, or it ends for want of memory, on each engine
def Runs(+c: Ls.Source, +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace) -> Type:
  &f0: Nat -> @+m: Word(64n) -> @+gs: List<&2, Bool> -> Co.Says(Ls.Source.run(f0, c, i, rs, m, gs), tr)

def runs.prog(+p: Fs.Prog, +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace, h: Co.Lows(p, i, rs, tr)) -> Runs(Ss.Prog.source(p), i, rs, tr):
  h

def Ends(-c: Ls.Source, -w: Bytes(), -rs: List<&2, Bytes()>, -f0: Nat, -f: Nat) -> Type:
  @+i: Bytes() -> @+m: Word(64n) -> @+gs: List<&2, Bool> -> @+a: Bool -> @+cs: List<&2, Nat> -> @+x: List<&2, Bool> -> @known: {Ls.End.is_known(Ls.Source.run(f0, c, i, rs, m, gs)) == True{} : Bool} ->
    When(Ls.Source.run(f0, c, i, rs, m, gs), Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, gs, a, cs, x}), a, cs)

def Kinds(-w: Bytes(), +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace, +m: Word(64n)) -> Type:
  Sigma<Nat, f => @+gs: List<&2, Bool> -> @+a: Bool -> @+cs: List<&2, Nat> -> @+x: List<&2, Bool> -> Outcomes(Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, gs, a, cs, x}), tr)>

def fine.end(+c: Ls.Source, +w: Bytes(), +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace, +m: Word(64n), +f0: Nat, k: @+m: Word(64n) -> @+gs: List<&2, Bool> -> Co.Says(Ls.Source.run(f0, c, i, rs, m, gs), tr), h: &f: Nat -> Ends(c, w, rs, f0, f)) -> Kinds(w, i, rs, tr, m):
  (+f, e) = h
  (f, gs => a => cs => x => says.then(Ls.Source.run(f0, c, i, rs, m, gs), tr, Outcomes(Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, gs, a, cs, x}), tr), k(m, gs),
    known => told => when.told(Ls.Source.run(f0, c, i, rs, m, gs), Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, gs, a, cs, x}), a, cs, tr, e(i, m, gs, a, cs, x, known), told)))

def fine.of(+c: Ls.Source, +w: Bytes(), made: {Ls.Source.module(c) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}, +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace, +m: Word(64n), v: Valued(c), h: Runs(c, i, rs, tr)) -> Kinds(w, i, rs, tr, m):
  (+ds, val) = v
  (+f0, k) = h
  fine.end(c, w, i, rs, tr, m, f0, k, Ls.a_session_ends_when_its_program_does(c, ds, w, val, made, f0, rs))

# the same with the program p a variable
def fine.low(+p: Fs.Prog, +ok: {Fs.Prog.is_ok(p) == True{} : Bool}, +w: Bytes(), made: {Ls.Source.module(Ss.Prog.source(p)) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}, +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace, +m: Word(64n), h: Co.Lows(p, i, rs, tr)) -> Kinds(w, i, rs, tr, m):
  fine.of(Ss.Prog.source(p), w, made, i, rs, tr, m, valid(p, ok), runs.prog(p, i, rs, tr, h))

def fine.prog(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hs.ok: Pr.Homes.are_ok(n, ds, hs), +ok: {Fs.Prog.is_ok(Pr.Book.prog(n, ds, hs)) == True{} : Bool}, +w: Bytes(), +made: {Ls.Source.module(Ss.Prog.source(Pr.Book.prog(n, ds, hs))) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> Fine(w, Some{ds}):
  i => rs => ns => tr => m => h => fine.low(Pr.Book.prog(n, ds, hs), ok, w, made, i, rs, tr, m, Co.complete(n, ds, hs, hs.ok, ok, i, rs, ns, tr, h))

# Enough memory
# -------------

# need: the memory that README 3.1 asks for (Session.need)
def Holds(-w: Bytes(), -r: Maybe<List<&2, Bk.Def>>) -> Type:
  @+i: Bytes() -> @+rs: List<&2, Bytes()> -> @+ns: List<&2, Nat> -> @+tr: Sn.Session.Trace -> @+m: Word(64n) -> @h: {Sn.Session.gives.of(r, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>} ->
    @big: {Nat.is_le(Nat.add(Nat.mul(64n, Nat.add(Pg.Program.size.of(r), Sn.Session.largest.of(r, ns, i, rs))), 16777216n), Pg.Program.memory(m)) == True{} : Bool} ->
    Sigma<Nat, f => @+cs: List<&2, Nat> -> @deep: {Wa.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} -> @+x: List<&2, Bool> ->
      {Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, Nil{}, True{}, cs, x}) == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome}>

def true.not(-X: Type, h: {True{} == False{} : Bool}) -> X:
  K.ft(X, h)

# with a deep stack, and an engine that takes the module, only the end is left
def when.end(-e: Nt.End, -o: Wa.Wasm.SessionOutcome, -cs: List<&2, Nat>, +tr: Sn.Session.Trace, d: When(e, o, True{}, cs), deep: {Wa.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool}, s: {Ls.End.session(e) == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome}) ->
  {o == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome}:
  match d:
    case Inl{q}:
      Equal.trans(Wa.Wasm.SessionOutcome, o, Ls.End.session(e), Sp.Session.outcome_of(tr), q, s)
    case Inr{Inl{(no, _)}}:
      true.not({o == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome}, no)
    case Inr{Inr{(no, _)}}:
      true.not({o == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome}, Equal.trans(Bool, True{}, Wa.Wasm.holds(cs, Pg.Program.frames()), False{}, Equal.sym(Bool, Wa.Wasm.holds(cs, Pg.Program.frames()), True{}, deep), no))

# both facts from an end that is tr
def ended(-e: Nt.End, +tr: Sn.Session.Trace, -G: Type, r: {e == Nu.Trace.end(tr) : Nt.End}, f: @k: {Ls.End.is_known(e) == True{} : Bool} -> @s: {Ls.End.session(e) == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome} -> G) -> G:
  Co.use(@k: {Ls.End.is_known(e) == True{} : Bool} -> @s: {Ls.End.session(e) == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome} -> G, G,
    (%Equal.sym(Nt.End, e, Nu.Trace.end(tr), r) : @f: (@k: {Ls.End.is_known(_) == True{} : Bool} -> @s: {Ls.End.session(_) == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome} -> G) -> G; f => f(known.tr(tr), session.tr(tr))
      : @f: (@k: {Ls.End.is_known(e) == True{} : Bool} -> @s: {Ls.End.session(e) == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome} -> G) -> G), f)

def Kept(-w: Bytes(), +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace, +m: Word(64n)) -> Type:
  Sigma<Nat, f => @+cs: List<&2, Nat> -> @deep: {Wa.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} -> @+x: List<&2, Bool> ->
    {Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, Nil{}, True{}, cs, x}) == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome}>

def holds.end(+c: Ls.Source, +w: Bytes(), +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace, +m: Word(64n), +f0: Nat, r: {Ls.Source.run(f0, c, i, rs, m, Nil{}) == Nu.Trace.end(tr) : Nt.End}, h: &f: Nat -> Ends(c, w, rs, f0, f)) -> Kept(w, i, rs, tr, m):
  (+f, e) = h
  (f, cs => deep => x => ended(Ls.Source.run(f0, c, i, rs, m, Nil{}), tr, {Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, Nil{}, True{}, cs, x}) == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome}, r,
    known => s => when.end(Ls.Source.run(f0, c, i, rs, m, Nil{}), Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, Nil{}, True{}, cs, x}), cs, tr, e(i, m, Nil{}, True{}, cs, x, known), deep, s)))

def Said(+c: Ls.Source, +i: Bytes(), +rs: List<&2, Bytes()>, +m: Word(64n), +tr: Sn.Session.Trace) -> Type:
  &f: Nat -> {Ls.Source.run(f, c, i, rs, m, Nil{}) == Nu.Trace.end(tr) : Nt.End}

def said.prog(+p: Fs.Prog, +i: Bytes(), +rs: List<&2, Bytes()>, +m: Word(64n), +tr: Sn.Session.Trace, h: Me.Enough(p, i, rs, m, tr)) -> Said(Ss.Prog.source(p), i, rs, m, tr):
  h

def holds.of(+c: Ls.Source, +w: Bytes(), made: {Ls.Source.module(c) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}, +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace, +m: Word(64n), v: Valued(c), h: Said(c, i, rs, m, tr)) -> Kept(w, i, rs, tr, m):
  (+ds, val) = v
  (+f0, r) = h
  holds.end(c, w, i, rs, tr, m, f0, r, Ls.a_session_ends_when_its_program_does(c, ds, w, val, made, f0, rs))

def holds.low(+p: Fs.Prog, +ok: {Fs.Prog.is_ok(p) == True{} : Bool}, +w: Bytes(), made: {Ls.Source.module(Ss.Prog.source(p)) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}, +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace, +m: Word(64n), h: Me.Enough(p, i, rs, m, tr)) -> Kept(w, i, rs, tr, m):
  holds.of(Ss.Prog.source(p), w, made, i, rs, tr, m, valid(p, ok), said.prog(p, i, rs, m, tr, h))

def size.is(+ds: List<&2, Bk.Def>) -> {Pg.Program.size.of(Some{ds}) == Pg.Form.size.defs(ds) : Nat}:
  {==}

def memory.is(+m: Word(64n)) -> {Pg.Program.memory(m) == Nat.mul(65536n, Nat.min(Word.to_nat(64n, m), 65536n)) : Nat}:
  {==}

def big.to(+ds: List<&2, Bk.Def>, +L: Nat, +m: Word(64n), big: {Nat.is_le(Nat.add(Nat.mul(64n, Nat.add(Pg.Program.size.of(Some{ds}), L)), 16777216n), Pg.Program.memory(m)) == True{} : Bool}) ->
  Li.Le(Nat.add(Nat.mul(64n, Nat.add(Pg.Form.size.defs(ds), L)), 16777216n), Nat.mul(65536n, Nat.min(Word.to_nat(64n, m), 65536n))):
  %size.is(ds) : Li.Le(Nat.add(Nat.mul(64n, Nat.add(_, L)), 16777216n), Nat.mul(65536n, Nat.min(Word.to_nat(64n, m), 65536n)))
  %memory.is(m) : Li.Le(Nat.add(Nat.mul(64n, Nat.add(Pg.Program.size.of(Some{ds}), L)), 16777216n), _)
  Me.le.of(Nat.add(Nat.mul(64n, Nat.add(Pg.Program.size.of(Some{ds}), L)), 16777216n), Pg.Program.memory(m), big)

def holds.prog(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hs.ok: Pr.Homes.are_ok(n, ds, hs), +ok: {Fs.Prog.is_ok(Pr.Book.prog(n, ds, hs)) == True{} : Bool}, +w: Bytes(), +made: {Ls.Source.module(Ss.Prog.source(Pr.Book.prog(n, ds, hs))) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> Holds(w, Some{ds}):
  i => rs => ns => tr => m => h => big => holds.low(Pr.Book.prog(n, ds, hs), ok, w, made, i, rs, tr, m,
    Me.enough(n, ds, hs, hs.ok, ok, i, rs, ns, tr, m, h, big.to(ds, Sn.Session.largest.of(Some{ds}, ns, i, rs), m, big)))

# In the subset
# -------------

def Inside(-w: Bytes()) -> Type:
  @+f: Nat -> @+i: Bytes() -> @+rs: List<&2, Bytes()> -> @+eng: Wa.Wasm.Engine -> {Wa.Wasm.run_session(f, w, i, rs, eng) != Wa.Wasm.SessionOutcome.unsupported{} : Wa.Wasm.SessionOutcome}

def inside.of(+c: Ls.Source, +w: Bytes(), +made: {Ls.Source.module(c) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}, v: &ds: List<&2, Nat> -> {Nt.Program.is_valid(Ls.Source.program(c), ds) == True{} : Bool}) -> Inside(w):
  (+ds, val) = v
  f => i => rs => eng => Ls.a_session_is_in_the_subset(c, ds, w, val, made, f, i, rs, eng)

# Programs that end at once
# -------------------------

def status.is(none: Bool, +tr: Sn.Session.Trace, -X: Type, h: {Ss.Status.end(none) == Nu.Trace.end(tr) : Nt.End}) -> X:
  match none:
    case True{}:
      An.end.no(X, tr, Nt.End.none{}, {==}, h)
    case False{}:
      An.end.no(X, tr, Nt.End.memory{}, {==}, h)

# it never says a trace
def status.never(-e: Nt.End, +none: Bool, +tr: Sn.Session.Trace, -X: Type, d: {e == Ss.Status.end(none) : Nt.End} | {e == Nt.End.memory{} : Nt.End} | {e == Nt.End.more{} : Nt.End}, h: {e == Nu.Trace.end(tr) : Nt.End}) -> X:
  match d:
    case Inl{a}:
      status.is(none, tr, X, (%a : {_ == Nu.Trace.end(tr) : Nt.End}; h : {Ss.Status.end(none) == Nu.Trace.end(tr) : Nt.End}))
    case Inr{Inl{a}}:
      An.end.no(X, tr, Nt.End.memory{}, {==}, (%a : {_ == Nu.Trace.end(tr) : Nt.End}; h : {Nt.End.memory{} == Nu.Trace.end(tr) : Nt.End}))
    case Inr{Inr{a}}:
      An.end.no(X, tr, Nt.End.more{}, {==}, (%a : {_ == Nu.Trace.end(tr) : Nt.End}; h : {Nt.End.more{} == Nu.Trace.end(tr) : Nt.End}))

def End.is_wrong(e: Nt.End) -> Bool:
  match e:
    case Nt.End.wrong{}:
      True{}
    case _:
      False{}

def wrong.no(+e: Nt.End, n: {End.is_wrong(e) == False{} : Bool}, h: {e == Nt.End.wrong{} : Nt.End}) -> Empty:
  K.ff(Empty, Equal.trans(Bool, False{}, End.is_wrong(e), True{}, Equal.sym(Bool, End.is_wrong(e), False{}, n), Equal.cong(Nt.End, Bool, x => End.is_wrong(x), e, Nt.End.wrong{}, h)))

def not.wrong(-e: Nt.End, none: Bool, d: {e == Ss.Status.end(none) : Nt.End} | {e == Nt.End.memory{} : Nt.End} | {e == Nt.End.more{} : Nt.End}, h: {e == Nt.End.wrong{} : Nt.End}) -> Empty:
  match none d:
    case True{} Inl{a}:
      wrong.no(Nt.End.none{}, {==}, (%a : {_ == Nt.End.wrong{} : Nt.End}; h : {Nt.End.none{} == Nt.End.wrong{} : Nt.End}))
    case False{} Inl{a}:
      wrong.no(Nt.End.memory{}, {==}, (%a : {_ == Nt.End.wrong{} : Nt.End}; h : {Nt.End.memory{} == Nt.End.wrong{} : Nt.End}))
    case _ Inr{Inl{a}}:
      wrong.no(Nt.End.memory{}, {==}, (%a : {_ == Nt.End.wrong{} : Nt.End}; h : {Nt.End.memory{} == Nt.End.wrong{} : Nt.End}))
    case _ Inr{Inr{a}}:
      wrong.no(Nt.End.more{}, {==}, (%a : {_ == Nt.End.wrong{} : Nt.End}; h : {Nt.End.more{} == Nt.End.wrong{} : Nt.End}))

# Bend would run the program with the status to compare two forms of a claim on it: so the
# functions c of the program are a variable where such a claim changes its form.

def Quits(-e: Nt.End, +none: Bool) -> Type:
  {e == Ss.Status.end(none) : Nt.End} | {e == Nt.End.memory{} : Nt.End} | {e == Nt.End.more{} : Nt.End}

def quits.run(-c: Ls.Source, -none: Bool, -i: Bytes(), -rs: List<&2, Bytes()>, -f: Nat, -m: Word(64n), -gs: List<&2, Bool>,
  h: {Nt.Program.run(f, Ls.Source.program(c), i, rs, Nat.min(Word.to_nat(64n, m), 65536n), gs) == Ss.Status.end(none) : Nt.End} | {Nt.Program.run(f, Ls.Source.program(c), i, rs, Nat.min(Word.to_nat(64n, m), 65536n), gs) == Nt.End.memory{} : Nt.End} |
    {Nt.Program.run(f, Ls.Source.program(c), i, rs, Nat.min(Word.to_nat(64n, m), 65536n), gs) == Nt.End.more{} : Nt.End}) -> Quits(Ls.Source.run(f, c, i, rs, m, gs), none):
  h

def valued(-c: Ls.Source, h: &ds: List<&2, Nat> -> {Nt.Program.is_valid(Ls.Source.program(c), ds) == True{} : Bool}) -> Valued(c):
  h

def status.only(+none: Bool, +i: Bytes(), +rs: List<&2, Bytes()>, +f: Nat, +m: Word(64n), +gs: List<&2, Bool>) -> Quits(Ls.Source.run(f, Ss.Status.source(none), i, rs, m, gs), none):
  quits.run(Ss.Status.source(none), none, i, rs, f, m, gs, Ss.a_status_ends_only_so(none, i, rs, f, Nat.min(Word.to_nat(64n, m), 65536n), Co.pages.fit(m), gs))

# a program that only quits says nothing. c: its functions
def quits.at(+none: Bool, +c: Ls.Source, +w: Bytes(), q: {Ls.Source.module(c) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}, +ds: List<&2, Nat>, val: {Nt.Program.is_valid(Ls.Source.program(c), ds) == True{} : Bool}, +f: Nat, +i: Bytes(), +rs: List<&2, Bytes()>, eng: Wa.Wasm.Engine, +tr: Sn.Session.Trace, -X: Type,
  only: @+m: Word(64n) -> @+gs: List<&2, Bool> -> Quits(Ls.Source.run(f, c, i, rs, m, gs), none), again: @+m: Word(64n) -> @+gs: List<&2, Bool> -> Quits(Ls.Source.run(f, c, i, rs, m, gs), none),
  h: {Wa.Wasm.run_session(f, w, i, rs, eng) == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome}) -> X:
  match eng:
    case Wa.Wasm.Engine{+m, +gs, +a, +cs, +x}:
      status.never(Ls.Source.run(f, c, i, rs, m, gs), none, tr, X, only(m, gs),
        only.said(Ls.Source.run(f, c, i, rs, m, gs), Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, gs, a, cs, x}), tr, Ls.a_session_ends_only_as_its_program_does(c, ds, w, val, q, f, i, rs, m, gs, a, cs, x),
          k => not.wrong(Ls.Source.run(f, c, i, rs, m, gs), none, again(m, gs), k), h))

def status.right.of(+none: Bool, +w: Bytes(), +q: {Ls.Source.module(Ss.Status.source(none)) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}, -r: Maybe<List<&2, Bk.Def>>, v: Valued(Ss.Status.source(none))) -> Right(w, r):
  (+ds, val) = v
  f => i => rs => eng => tr => h => quits.at(none, Ss.Status.source(none), w, q, ds, val, f, i, rs, eng, tr, Sigma<List<&2, Nat>, ns => {Sn.Session.gives.of(r, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>,
    m => gs => status.only(none, i, rs, f, m, gs), m => gs => status.only(none, i, rs, f, m, gs), h)

def status.right(+none: Bool, +w: Bytes(), +q: {Ls.Source.module(Ss.Status.source(none)) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}, -r: Maybe<List<&2, Bk.Def>>) -> Right(w, r):
  status.right.of(none, w, q, r, valued(Ss.Status.source(none), Ss.a_status_is_valid(none)))

def status.says(-e: Nt.End, +tr: Sn.Session.Trace, d: {e == Ss.Status.end(False{}) : Nt.End} | {e == Nt.End.memory{} : Nt.End}) -> Co.Says(e, tr):
  match d:
    case Inl{a}:
      Inr{a}
    case Inr{a}:
      Inr{a}

# with the status memory it fails as it may
def status.runs(+c: Ls.Source, +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace, h: &n: Nat -> @+max: Nat -> @few: Ss.Pages.fit(max) -> @+oks: List<&2, Bool> ->
    {Nt.Program.run(n, Ls.Source.program(c), i, rs, max, oks) == Ss.Status.end(False{}) : Nt.End} | {Nt.Program.run(n, Ls.Source.program(c), i, rs, max, oks) == Nt.End.memory{} : Nt.End}) -> Runs(c, i, rs, tr):
  (+n, k) = h
  (n, m => gs => status.says(Ls.Source.run(n, c, i, rs, m, gs), tr, k(Nat.min(Word.to_nat(64n, m), 65536n), Co.pages.fit(m), gs)))

def status.fine(+w: Bytes(), +q: {Ls.Source.module(Ss.Status.source(False{})) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}, -r: Maybe<List<&2, Bk.Def>>) -> Fine(w, r):
  i => rs => ns => tr => m => h => fine.of(Ss.Status.source(False{}), w, q, i, rs, tr, m, valued(Ss.Status.source(False{}), Ss.a_status_is_valid(False{})), status.runs(Ss.Status.source(False{}), i, rs, tr, Ss.a_status_ends(False{}, i, rs)))

def status.inside(+none: Bool, +w: Bytes(), +q: {Ls.Source.module(Ss.Status.source(none)) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> Inside(w):
  inside.of(Ss.Status.source(none), w, q, Ss.a_status_is_valid(none))
