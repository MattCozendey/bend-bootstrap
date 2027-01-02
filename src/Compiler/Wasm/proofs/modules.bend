# compiler: what the module of a program does
# ===========================================
#
# From the ends of a program in the low language (core.bend, memory.bend) to those of its
# module (Link/spec.bend): the four laws of sessions, for the module w of a program of the
# book ds, and for the module of a program that ends at once with a status.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Session/impl.bend as Sn
import ../../../Session/spec.bend as Sp
import ../../../Wasm/impl.bend as Wa
import ../../Naive/turns.bend as Nu
import ../../Naive/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/spec.bend as Fs
import ../../Select/proofs/spec.bend as Ss
import ../../Select/proofs/status_run.bend as Sr
import ../../Select/proofs/status_valid.bend as Sv
import ../Link/spec.bend as Ls
import ../../Build/program.bend as Pr
import ../../proofs/answers.bend as An
import ../../proofs/core.bend as Co
import ../../proofs/memory.bend as Me
import ../../Select/proofs/join_laws.bend as RunsFill
import ../Link/proofs/laws.bend as LinkFill
import ../../Runtime/program.bend as Rup
import ../../proofs/room.bend as Roo
import ../../../Shared/proofs/split.bend as By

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

# an outcome that says tr is of the end that says it
def said.end(+o: Wa.Wasm.SessionOutcome, +tr: Sn.Session.Trace, h: {o == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome}) -> {Outcome.end(o) == Nu.Trace.end(tr) : Nt.End}:
  Equal.trans(Nt.End, Outcome.end(o), Outcome.end(Sp.Session.outcome_of(tr)), Nu.Trace.end(tr), Equal.cong(Wa.Wasm.SessionOutcome, Nt.End, u => Outcome.end(u), o, Sp.Session.outcome_of(tr), h), {\{Sn.Session.Trace.halt: _ => _ => {==}; \{Sn.Session.Trace.yield: _ => {==}; \{}}} : @tr2: Sn.Session.Trace -> {Outcome.end(Sp.Session.outcome_of(tr2)) == Nu.Trace.end(tr2) : Nt.End}}(tr))

def no.more(-X: Type, +tr: Sn.Session.Trace, h: {Nt.End.more{} == Nu.Trace.end(tr) : Nt.End}) -> X:
  An.end.no(X, tr, Nt.End.more{}, {==}, h)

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
      {\{Nt.End.halt: +r => +b => h2 => said.end(Wa.Wasm.SessionOutcome.halt{r, b}, tr, h2); \{Nt.End.yield: +r => h2 => said.end(Wa.Wasm.SessionOutcome.yield{r}, tr, h2); \{Nt.End.memory: h2 => said.end(Wa.Wasm.SessionOutcome.out_of_memory{}, tr, h2); \{Nt.End.none: h2 => said.end(Wa.Wasm.SessionOutcome.no_result{}, tr, h2); \{Nt.End.trap: h2 => no.more({Nt.End.trap{} == Nu.Trace.end(tr) : Nt.End}, tr, said.end(Wa.Wasm.SessionOutcome.trap{}, tr, h2)); \{Nt.End.wrong: h2 => no.more({Nt.End.wrong{} == Nu.Trace.end(tr) : Nt.End}, tr, said.end(Wa.Wasm.SessionOutcome.not_done{}, tr, h2)); \{Nt.End.more: h2 => no.more({Nt.End.more{} == Nu.Trace.end(tr) : Nt.End}, tr, said.end(Wa.Wasm.SessionOutcome.not_done{}, tr, h2)); \{}}}}}}}} : @e2: Nt.End -> @h2: {Ls.End.session(e2) == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome} -> {e2 == Nu.Trace.end(tr) : Nt.End}}(e, (%s : {_ == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome}; h : {Ls.End.session(e) == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome}))
    case Inr{Inr{Inl{g}}}:
      other({e == Nu.Trace.end(tr) : Nt.End}, o, Wa.Wasm.SessionOutcome.not_done{}, tr, {==}, h, g)
    case Inr{Inr{Inr{Inl{g}}}}:
      other({e == Nu.Trace.end(tr) : Nt.End}, o, Wa.Wasm.SessionOutcome.out_of_stack{}, tr, {==}, h, g)
    case Inr{Inr{Inr{Inr{g}}}}:
      other({e == Nu.Trace.end(tr) : Nt.End}, o, Wa.Wasm.SessionOutcome.refused{}, tr, {==}, h, g)

# Programs of a book
# ------------------

def Valid(+p: Fs.Prog) -> Type:
  &ds: List<&2, Nat> -> {Nt.Program.is_valid(Rup.Source.program(Ss.Prog.source(p)), ds) == True{} : Bool}

def valid(+p: Fs.Prog, +ok: {Fs.Prog.is_ok(p) == True{} : Bool}) -> Valid(p):
  Ss.a_program_is_valid(p, ok)

def right.prog(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hs.ok: Pr.Homes.are_ok(n, ds, hs), +ok: {Fs.Prog.is_ok(Pr.Book.prog(n, ds, hs)) == True{} : Bool}, +w: Bytes(), +made: {Ls.Source.module(Ss.Prog.source(Pr.Book.prog(n, ds, hs))) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> Right(w, Some{ds}):
  +f => +i => +rs => eng => +tr => h => {\{Wa.Wasm.Engine: +m => +gs => +a => +cs => +x => h2 => Co.sound(n, ds, hs, hs.ok, ok, f, i, rs, m, gs, tr, {\{Tuple: +ds2 => valid2 => only.said(Co.Low(f, Pr.Book.prog(n, ds, hs), i, rs, m, gs), Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, gs, a, cs, x}), tr, Ls.a_session_ends_only_as_its_program_does(Ss.Prog.source(Pr.Book.prog(n, ds, hs)), ds2, w, valid2, made, f, i, rs, m, gs, a, cs, x), Ss.a_run_is_never_wrong(Pr.Book.prog(n, ds, hs), ok, i, rs, Pr.prog.safe(n, ds, hs, hs.ok, i, rs), f, Nat.min(Word.to_nat(64n, m), 65536n), Co.pages.fit(m), gs), h2); \{}} : @v2: Valid(Pr.Book.prog(n, ds, hs)) -> {Co.Low(f, Pr.Book.prog(n, ds, hs), i, rs, m, gs) == Nu.Trace.end(tr) : Nt.End}}(valid(Pr.Book.prog(n, ds, hs), ok))); \{}} : @eng2: Wa.Wasm.Engine -> @h2: {Wa.Wasm.run_session(f, w, i, rs, eng2) == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome} -> &ns: List<&2, Nat> -> {Sn.Session.gives.of(Some{ds}, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}}(eng, h)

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

def Valued(+c: Rup.Source) -> Type:
  &ds: List<&2, Nat> -> {Nt.Program.is_valid(Rup.Source.program(c), ds) == True{} : Bool}

# after f0 steps the program c says tr, or it ends for want of memory, on each engine
def Runs(+c: Rup.Source, +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace) -> Type:
  &f0: Nat -> @+m: Word(64n) -> @+gs: List<&2, Bool> -> Co.Says(Rup.Source.run(f0, c, i, rs, m, gs), tr)

def Ends(-c: Rup.Source, -w: Bytes(), -rs: List<&2, Bytes()>, -f0: Nat, -f: Nat) -> Type:
  @+i: Bytes() -> @+m: Word(64n) -> @+gs: List<&2, Bool> -> @+a: Bool -> @+cs: List<&2, Nat> -> @+x: List<&2, Bool> -> @known: {Ls.End.is_known(Rup.Source.run(f0, c, i, rs, m, gs)) == True{} : Bool} ->
    When(Rup.Source.run(f0, c, i, rs, m, gs), Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, gs, a, cs, x}), a, cs)

def Kinds(-w: Bytes(), +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace, +m: Word(64n)) -> Type:
  Sigma<Nat, f => @+gs: List<&2, Bool> -> @+a: Bool -> @+cs: List<&2, Nat> -> @+x: List<&2, Bool> -> Outcomes(Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, gs, a, cs, x}), tr)>

def fine.of(+c: Rup.Source, +w: Bytes(), made: {Ls.Source.module(c) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}, +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace, +m: Word(64n), v: Valued(c), h: Runs(c, i, rs, tr)) -> Kinds(w, i, rs, tr, m):
  (+ds, val) = v
  (+f0, k) = h
  {\{Tuple: +f => e => (f, gs => a => cs => x => says.then(Rup.Source.run(f0, c, i, rs, m, gs), tr, Outcomes(Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, gs, a, cs, x}), tr), k(m, gs), known => told => when.told(Rup.Source.run(f0, c, i, rs, m, gs), Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, gs, a, cs, x}), a, cs, tr, e(i, m, gs, a, cs, x, known), told))); \{}} : @h2: (&f2: Nat -> Ends(c, w, rs, f0, f2)) -> Kinds(w, i, rs, tr, m)}(Ls.a_session_ends_when_its_program_does(c, ds, w, val, made, f0, rs))

def fine.prog(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hs.ok: Pr.Homes.are_ok(n, ds, hs), +ok: {Fs.Prog.is_ok(Pr.Book.prog(n, ds, hs)) == True{} : Bool}, +w: Bytes(), +made: {Ls.Source.module(Ss.Prog.source(Pr.Book.prog(n, ds, hs))) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> Fine(w, Some{ds}):
  i => rs => ns => tr => m => h => fine.of(Ss.Prog.source(Pr.Book.prog(n, ds, hs)), w, made, i, rs, tr, m, valid(Pr.Book.prog(n, ds, hs), ok), Co.complete(n, ds, hs, hs.ok, ok, i, rs, ns, tr, h))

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

# both facts from an end that is tr
def ended(-e: Nt.End, +tr: Sn.Session.Trace, -G: Type, r: {e == Nu.Trace.end(tr) : Nt.End}, f: @k: {Ls.End.is_known(e) == True{} : Bool} -> @s: {Ls.End.session(e) == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome} -> G) -> G:
  Co.use(@k: {Ls.End.is_known(e) == True{} : Bool} -> @s: {Ls.End.session(e) == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome} -> G, G,
    (%Equal.sym(Nt.End, e, Nu.Trace.end(tr), r) : @f: (@k: {Ls.End.is_known(_) == True{} : Bool} -> @s: {Ls.End.session(_) == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome} -> G) -> G; f => f(known.tr(tr), session.tr(tr))
      : @f: (@k: {Ls.End.is_known(e) == True{} : Bool} -> @s: {Ls.End.session(e) == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome} -> G) -> G), f)

def Kept(-w: Bytes(), +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace, +m: Word(64n)) -> Type:
  Sigma<Nat, f => @+cs: List<&2, Nat> -> @deep: {Wa.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} -> @+x: List<&2, Bool> ->
    {Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, Nil{}, True{}, cs, x}) == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome}>

def Said(+c: Rup.Source, +i: Bytes(), +rs: List<&2, Bytes()>, +m: Word(64n), +tr: Sn.Session.Trace) -> Type:
  &f: Nat -> {Rup.Source.run(f, c, i, rs, m, Nil{}) == Nu.Trace.end(tr) : Nt.End}

def holds.prog(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hs.ok: Pr.Homes.are_ok(n, ds, hs), +ok: {Fs.Prog.is_ok(Pr.Book.prog(n, ds, hs)) == True{} : Bool}, +w: Bytes(), +made: {Ls.Source.module(Ss.Prog.source(Pr.Book.prog(n, ds, hs))) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> Holds(w, Some{ds}):
  +i => +rs => ns => +tr => +m => h => big => {\{Tuple: +ds2 => val => \{Tuple: +f0 => r => {\{Tuple: +f => e => (f, cs => deep => x => ended(Rup.Source.run(f0, Ss.Prog.source(Pr.Book.prog(n, ds, hs)), i, rs, m, Nil{}), tr, {Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, Nil{}, True{}, cs, x}) == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome}, r, known => s => {\{Inl: q => Equal.trans(Wa.Wasm.SessionOutcome, Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, Nil{}, True{}, cs, x}), Ls.End.session(Rup.Source.run(f0, Ss.Prog.source(Pr.Book.prog(n, ds, hs)), i, rs, m, Nil{})), Sp.Session.outcome_of(tr), q, s); \{Inr: \{Inl: \{Tuple: no => _ => true.not({Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, Nil{}, True{}, cs, x}) == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome}, no); \{}}; \{Inr: \{Tuple: no => _ => true.not({Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, Nil{}, True{}, cs, x}) == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome}, Equal.trans(Bool, True{}, Wa.Wasm.holds(cs, Pg.Program.frames()), False{}, Equal.sym(Bool, Wa.Wasm.holds(cs, Pg.Program.frames()), True{}, deep), no)); \{}}; \{}}}; \{}}} : @d2: When(Rup.Source.run(f0, Ss.Prog.source(Pr.Book.prog(n, ds, hs)), i, rs, m, Nil{}), Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, Nil{}, True{}, cs, x}), True{}, cs) -> {Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, Nil{}, True{}, cs, x}) == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome}}(e(i, m, Nil{}, True{}, cs, x, known)))); \{}} : @h2: (&f2: Nat -> Ends(Ss.Prog.source(Pr.Book.prog(n, ds, hs)), w, rs, f0, f2)) -> Kept(w, i, rs, tr, m)}(Ls.a_session_ends_when_its_program_does(Ss.Prog.source(Pr.Book.prog(n, ds, hs)), ds2, w, val, made, f0, rs)); \{}}; \{}} : @v2: Valued(Ss.Prog.source(Pr.Book.prog(n, ds, hs))) -> @h3: Said(Ss.Prog.source(Pr.Book.prog(n, ds, hs)), i, rs, m, tr) -> Kept(w, i, rs, tr, m)}(valid(Pr.Book.prog(n, ds, hs), ok), Me.enough(n, ds, hs, hs.ok, ok, i, rs, ns, tr, m, h, Roo.big.to(ds, Sn.Session.largest.of(Some{ds}, ns, i, rs), m, big)))

# In the subset
# -------------

def Inside(-w: Bytes()) -> Type:
  @+f: Nat -> @+i: Bytes() -> @+rs: List<&2, Bytes()> -> @+eng: Wa.Wasm.Engine -> {Wa.Wasm.run_session(f, w, i, rs, eng) != Wa.Wasm.SessionOutcome.unsupported{} : Wa.Wasm.SessionOutcome}

def inside.of(+c: Rup.Source, +w: Bytes(), +made: {Ls.Source.module(c) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}, v: &ds: List<&2, Nat> -> {Nt.Program.is_valid(Rup.Source.program(c), ds) == True{} : Bool}) -> Inside(w):
  (+ds, val) = v
  f => i => rs => eng => Ls.a_session_is_in_the_subset(c, ds, w, val, made, f, i, rs, eng)

# it never says a trace
def status.never(-e: Nt.End, +none: Bool, +tr: Sn.Session.Trace, -X: Type, d: {e == Ss.Status.end(none) : Nt.End} | {e == Nt.End.memory{} : Nt.End} | {e == Nt.End.more{} : Nt.End}, h: {e == Nu.Trace.end(tr) : Nt.End}) -> X:
  match d:
    case Inl{a}:
      By.bool(none, none2 => @h2: {Ss.Status.end(none2) == Nu.Trace.end(tr) : Nt.End} -> X, h2 => An.end.no(X, tr, Nt.End.none{}, {==}, h2), h2 => An.end.no(X, tr, Nt.End.memory{}, {==}, h2))((%a : {_ == Nu.Trace.end(tr) : Nt.End}; h : {Ss.Status.end(none) == Nu.Trace.end(tr) : Nt.End}))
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

def valued(-c: Rup.Source, h: &ds: List<&2, Nat> -> {Nt.Program.is_valid(Rup.Source.program(c), ds) == True{} : Bool}) -> Valued(c):
  h

def status.only(+none: Bool, +i: Bytes(), +rs: List<&2, Bytes()>, +f: Nat, +m: Word(64n), +gs: List<&2, Bool>) -> Quits(Rup.Source.run(f, Ss.Status.source(none), i, rs, m, gs), none):
  Ss.a_status_ends_only_so(none, i, rs, f, Nat.min(Word.to_nat(64n, m), 65536n), Co.pages.fit(m), gs)

def status.right(+none: Bool, +w: Bytes(), +q: {Ls.Source.module(Ss.Status.source(none)) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}, -r: Maybe<List<&2, Bk.Def>>) -> Right(w, r):
  {\{Tuple: +ds => val => (+f => +i => +rs => eng => +tr => h => {\{Wa.Wasm.Engine: +m2 => +gs2 => +a => +cs => +x => h2 => status.never(Rup.Source.run(f, Ss.Status.source(none), i, rs, m2, gs2), none, tr, Sigma<List<&2, Nat>, ns => {Sn.Session.gives.of(r, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>, status.only(none, i, rs, f, m2, gs2), only.said(Rup.Source.run(f, Ss.Status.source(none), i, rs, m2, gs2), Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m2, gs2, a, cs, x}), tr, Ls.a_session_ends_only_as_its_program_does(Ss.Status.source(none), ds, w, val, q, f, i, rs, m2, gs2, a, cs, x), k => not.wrong(Rup.Source.run(f, Ss.Status.source(none), i, rs, m2, gs2), none, status.only(none, i, rs, f, m2, gs2), k), h2)); \{}} : @eng2: Wa.Wasm.Engine -> @h2: {Wa.Wasm.run_session(f, w, i, rs, eng2) == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome} -> (Sigma<List<&2, Nat>, ns => {Sn.Session.gives.of(r, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>)}(eng, h)); \{}} : @v2: Valued(Ss.Status.source(none)) -> Right(w, r)}(valued(Ss.Status.source(none), Ss.a_status_is_valid(none)))

def status.fine(+w: Bytes(), +q: {Ls.Source.module(Ss.Status.source(False{})) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}, -r: Maybe<List<&2, Bk.Def>>) -> Fine(w, r):
  +i => +rs => ns => tr => m => h => fine.of(Ss.Status.source(False{}), w, q, i, rs, tr, m, valued(Ss.Status.source(False{}), Ss.a_status_is_valid(False{})), {\{Tuple: +n => k => (n, m2 => gs => {\{Inl: a => Inr{a}; \{Inr: +w979 => Inr{w979}; \{}}} : @d2: {Rup.Source.run(n, Ss.Status.source(False{}), i, rs, m2, gs) == Ss.Status.end(False{}) : Nt.End} | {Rup.Source.run(n, Ss.Status.source(False{}), i, rs, m2, gs) == Nt.End.memory{} : Nt.End} -> Co.Says(Rup.Source.run(n, Ss.Status.source(False{}), i, rs, m2, gs), tr)}(k(Nat.min(Word.to_nat(64n, m2), 65536n), Co.pages.fit(m2), gs))); \{}} : @h2: (&n2: Nat -> @+max: Nat -> @few: Ss.Pages.fit(max) -> @+oks: List<&2, Bool> -> {Nt.Program.run(n2, Rup.Source.program(Ss.Status.source(False{})), i, rs, max, oks) == Ss.Status.end(False{}) : Nt.End} | {Nt.Program.run(n2, Rup.Source.program(Ss.Status.source(False{})), i, rs, max, oks) == Nt.End.memory{} : Nt.End}) -> Runs(Ss.Status.source(False{}), i, rs, tr)}(Ss.a_status_ends(False{}, i, rs)))

def status.inside(+none: Bool, +w: Bytes(), +q: {Ls.Source.module(Ss.Status.source(none)) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> Inside(w):
  inside.of(Ss.Status.source(none), w, q, Ss.a_status_is_valid(none))
