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
import ../Link/spec.bend as Ls
import ../Build/program.bend as Pr
import ./answers.bend as An
import ./core.bend as Co
import ./memory.bend as Me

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

# w is the module of the program p
def Made(-w: Bytes(), +p: Fs.Prog) -> Data:
  {Ls.Source.module(Ss.Prog.source(p)) == Some{w} : Maybe<&2, Bytes()>}

def Valid(+p: Fs.Prog) -> Type:
  &ds: List<&2, Nat> -> {Nt.Program.is_valid(Ls.Source.program(Ss.Prog.source(p)), ds) == True{} : Bool}

def valid(+p: Fs.Prog, +ok: {Fs.Prog.is_ok(p) == True{} : Bool}) -> Valid(p):
  Ss.a_program_is_valid(p, ok)

# when the module of p says tr, p does
def prog.said(+p: Fs.Prog, +ok: {Fs.Prog.is_ok(p) == True{} : Bool}, +w: Bytes(), made: Made(w, p), v: Valid(p), +f: Nat, +i: Bytes(), +rs: List<&2, Bytes()>, +m: Word(64n), +gs: List<&2, Bool>, +a: Bool, +cs: List<&2, Nat>, +x: List<&2, Bool>, +tr: Sn.Session.Trace,
  safe: Fs.Safe(p, i, rs), h: {Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, gs, a, cs, x}) == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome}) -> {Co.Low(f, p, i, rs, m, gs) == Nu.Trace.end(tr) : Nt.End}:
  (+ds, valid) = v
  only.said(Co.Low(f, p, i, rs, m, gs), Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, gs, a, cs, x}), tr, Ls.a_session_ends_only_as_its_program_does(Ss.Prog.source(p), ds, w, valid, made, f, i, rs, m, gs, a, cs, x),
    Ss.a_run_is_never_wrong(p, ok, i, rs, safe, f, Nat.min(Word.to_nat(64n, m), 65536n), Co.pages.fit(m), gs), h)

# the book ds has the program with the homes hs, and w is its module
def right.at(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hs.ok: Pr.Homes.are_ok(n, ds, hs), +ok: {Fs.Prog.is_ok(Pr.Book.prog(n, ds, hs)) == True{} : Bool}, +w: Bytes(), +made: Made(w, Pr.Book.prog(n, ds, hs)), +f: Nat, +i: Bytes(), +rs: List<&2, Bytes()>, eng: Wa.Wasm.Engine, +tr: Sn.Session.Trace,
  h: {Wa.Wasm.run_session(f, w, i, rs, eng) == Sp.Session.outcome_of(tr) : Wa.Wasm.SessionOutcome}) -> &ns: List<&2, Nat> -> {Sn.Session.gives.of(Some{ds}, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}:
  match eng:
    case Wa.Wasm.Engine{+m, +gs, +a, +cs, +x}:
      Co.sound(n, ds, hs, hs.ok, ok, f, i, rs, m, gs, tr, prog.said(Pr.Book.prog(n, ds, hs), ok, w, made, valid(Pr.Book.prog(n, ds, hs), ok), f, i, rs, m, gs, a, cs, x, tr, Pr.prog.safe(n, ds, hs, hs.ok, i, rs), h))

def right.prog(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hs.ok: Pr.Homes.are_ok(n, ds, hs), +ok: {Fs.Prog.is_ok(Pr.Book.prog(n, ds, hs)) == True{} : Bool}, +w: Bytes(), +made: Made(w, Pr.Book.prog(n, ds, hs))) -> Right(w, Some{ds}):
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

# a program that says tr, or ends for want of memory, on each engine after f0 steps
def fine.end(+p: Fs.Prog, +w: Bytes(), +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace, +m: Word(64n), +f0: Nat, k: @+m: Word(64n) -> @+gs: List<&2, Bool> -> Co.Says(Co.Low(f0, p, i, rs, m, gs), tr), +f: Nat,
  ends: @+i: Bytes() -> @+m: Word(64n) -> @+gs: List<&2, Bool> -> @+a: Bool -> @+cs: List<&2, Nat> -> @+x: List<&2, Bool> -> @known: {Ls.End.is_known(Co.Low(f0, p, i, rs, m, gs)) == True{} : Bool} ->
    When(Co.Low(f0, p, i, rs, m, gs), Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, gs, a, cs, x}), a, cs)) ->
  Sigma<Nat, f => @+gs: List<&2, Bool> -> @+a: Bool -> @+cs: List<&2, Nat> -> @+x: List<&2, Bool> -> Outcomes(Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, gs, a, cs, x}), tr)>:
  (f, gs => a => cs => x => says.then(Co.Low(f0, p, i, rs, m, gs), tr, Outcomes(Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, gs, a, cs, x}), tr), k(m, gs),
    known => told => when.told(Co.Low(f0, p, i, rs, m, gs), Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, gs, a, cs, x}), a, cs, tr, ends(i, m, gs, a, cs, x, known), told)))
