# compiler: what the SPIR-V program of a Native program does
# ==========================================================
#
# From the ends of a program in the low language (Select/proofs/spec.bend, core.bend,
# memory.bend) to those of its SPIR-V program (Link/spec.bend): the four laws of
# Compiler/Spirv/spec.bend for a program of the book ds, and for a program that ends
# at once with a status.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Session/impl.bend as Sn
import ../../../Spirv/impl.bend as Sv
import ../../../Shared/proofs/kit.bend as Wk
import ../../Naive/turns.bend as Nu
import ../../Naive/proofs/sessions.bend as Se
import ../../Naive/proofs/kit.bend as K
import ../../../Shared/proofs/lin.bend as Li
import ../../Native/impl.bend as Nt
import ../../Flow/spec.bend as Fs
import ../../Select/proofs/spec.bend as Ss
import ../../Select/proofs/status_run.bend as Ssr
import ../../Select/proofs/status_valid.bend as Ssv
import ../../Select/proofs/join_laws.bend as RunsFill
import ../../Runtime/program.bend as Rup
import ../../Build/program.bend as Pr
import ../../proofs/answers.bend as An
import ../../proofs/core.bend as Co
import ../../proofs/memory.bend as Me
import ../Link/impl.bend as Lk
import ../Link/spec.bend as Ls
import ../Link/proofs/laws.bend as LinkFill
import ../spec.bend as Sp
import ../../../Shared/proofs/split.bend as By

def Bytes() -> Data:
  List<&2, Word(8n)>

# Pages (65535 <= 65536)
# ----------------------

def min.le.succ(a: Nat, b: Nat) -> {Nat.is_le(Nat.min(a, b), 1n+b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      min.le.succ(p, q)

def pages.fit(+m: Word(64n)) -> Ss.Pages.fit(Ls.Pages(m)):
  min.le.succ(Word.to_nat(64n, m), 65535n)

# The low run with SPIR-V's 65535-page cap
def Low(f: Nat, p: Fs.Prog, i: Bytes(), rs: List<&2, Bytes()>, m: Word(64n), oks: List<&2, Bool>) -> Nt.End:
  Nt.Program.run(f, Rup.Source.program(Ss.Prog.source(p)), i, rs, Ls.Pages(m), oks)

def Low.src(f: Nat, c: Rup.Source, i: Bytes(), rs: List<&2, Bytes()>, m: Word(64n), oks: List<&2, Bool>) -> Nt.End:
  Nt.Program.run(f, Rup.Source.program(c), i, rs, Ls.Pages(m), oks)

# The laws, for a compiled SPIR-V program
# ---------------------------------------

def Right(-w: Bytes(), -r: Maybe<List<&2, Bk.Def>>) -> Type:
  @+f: Nat -> @+i: Bytes() -> @+rs: List<&2, Bytes()> -> @+d: Sv.Spirv.Driver -> @+tr: Sn.Session.Trace ->
    @h: {Sv.Spirv.run(f, w, i, rs, d) == Sp.Outcome.of(tr) : Sv.Spirv.Outcome} ->
    Sigma<List<&2, Nat>, ns => {Sn.Session.gives.of(r, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>

# Ends
# ----

def Outcome.end(o: Sv.Spirv.Outcome) -> Nt.End:
  match o:
    case Sv.Spirv.Outcome.halt{r, b}:
      Nt.End.halt{r, b}
    case Sv.Spirv.Outcome.yield{r}:
      Nt.End.yield{r}
    case Sv.Spirv.Outcome.out_of_memory{}:
      Nt.End.memory{}
    case Sv.Spirv.Outcome.no_result{}:
      Nt.End.none{}
    case _:
      Nt.End.more{}

def said.end(+o: Sv.Spirv.Outcome, +tr: Sn.Session.Trace, h: {o == Sp.Outcome.of(tr) : Sv.Spirv.Outcome}) -> {Outcome.end(o) == Nu.Trace.end(tr) : Nt.End}:
  Equal.trans(Nt.End, Outcome.end(o), Outcome.end(Sp.Outcome.of(tr)), Nu.Trace.end(tr),
    Equal.cong(Sv.Spirv.Outcome, Nt.End, u => Outcome.end(u), o, Sp.Outcome.of(tr), h), {\{Sn.Session.Trace.halt: _ => _ => {==}; \{Sn.Session.Trace.yield: _ => {==}; \{}}} : @tr2: Sn.Session.Trace -> {Outcome.end(Sp.Outcome.of(tr2)) == Nu.Trace.end(tr2) : Nt.End}}(tr))

def no.more(-X: Type, +tr: Sn.Session.Trace, h: {Nt.End.more{} == Nu.Trace.end(tr) : Nt.End}) -> X:
  An.end.no(X, tr, Nt.End.more{}, {==}, h)

def outcome.inv(e: Nt.End, +tr: Sn.Session.Trace, h: {Ls.End.outcome(e) == Sp.Outcome.of(tr) : Sv.Spirv.Outcome}) -> {e == Nu.Trace.end(tr) : Nt.End}:
  match e:
    case Nt.End.halt{+r, +b}:
      said.end(Sv.Spirv.Outcome.halt{r, b}, tr, h)
    case Nt.End.yield{+r}:
      said.end(Sv.Spirv.Outcome.yield{r}, tr, h)
    case Nt.End.memory{}:
      An.end.no({e == Nu.Trace.end(tr) : Nt.End}, tr, e, {==}, said.end(Sv.Spirv.Outcome.out_of_memory{}, tr, h))
    case Nt.End.none{}:
      An.end.no({e == Nu.Trace.end(tr) : Nt.End}, tr, e, {==}, said.end(Sv.Spirv.Outcome.no_result{}, tr, h))
    case Nt.End.trap{}:
      An.end.no({e == Nu.Trace.end(tr) : Nt.End}, tr, Nt.End.none{}, {==}, said.end(Sv.Spirv.Outcome.no_result{}, tr, h))
    case Nt.End.wrong{}:
      no.more({e == Nu.Trace.end(tr) : Nt.End}, tr, said.end(Sv.Spirv.Outcome.not_done{}, tr, h))
    case Nt.End.more{}:
      no.more({e == Nu.Trace.end(tr) : Nt.End}, tr, said.end(Sv.Spirv.Outcome.not_done{}, tr, h))

# No wrong trace
# --------------

def Only(-e: Nt.End, -o: Sv.Spirv.Outcome) -> Type:
  {e == Nt.End.wrong{} : Nt.End} | {o == Ls.End.outcome(e) : Sv.Spirv.Outcome} |
    {o == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome} |
    {o == Sv.Spirv.Outcome.out_of_memory{} : Sv.Spirv.Outcome} |
    {o == Sv.Spirv.Outcome.refused{} : Sv.Spirv.Outcome}

def other(-X: Type, -o: Sv.Spirv.Outcome, +u: Sv.Spirv.Outcome, +tr: Sn.Session.Trace, +e0: Nt.End,
  m: {Outcome.end(u) == e0 : Nt.End}, no: {Se.tr.of(e0) == None{} : Maybe<&2, Sn.Session.Trace>},
  h: {o == Sp.Outcome.of(tr) : Sv.Spirv.Outcome}, g: {o == u : Sv.Spirv.Outcome}) -> X:
  An.end.no(X, tr, e0, no,
    Equal.trans(Nt.End, e0, Outcome.end(u), Nu.Trace.end(tr), Equal.sym(Nt.End, Outcome.end(u), e0, m),
      said.end(u, tr, (%g : {_ == Sp.Outcome.of(tr) : Sv.Spirv.Outcome}; h : {u == Sp.Outcome.of(tr) : Sv.Spirv.Outcome}))))

def only.said(+e: Nt.End, +o: Sv.Spirv.Outcome, +tr: Sn.Session.Trace, d: Only(e, o), nw: {e != Nt.End.wrong{} : Nt.End},
  h: {o == Sp.Outcome.of(tr) : Sv.Spirv.Outcome}) -> {e == Nu.Trace.end(tr) : Nt.End}:
  match d:
    case Inl{w}:
      Empty.absurd({e == Nu.Trace.end(tr) : Nt.End}, nw(w))
    case Inr{Inl{s}}:
      outcome.inv(e, tr, (%s : {_ == Sp.Outcome.of(tr) : Sv.Spirv.Outcome}; h : {Ls.End.outcome(e) == Sp.Outcome.of(tr) : Sv.Spirv.Outcome}))
    case Inr{Inr{Inl{g}}}:
      other({e == Nu.Trace.end(tr) : Nt.End}, o, Sv.Spirv.Outcome.not_done{}, tr, Nt.End.more{}, {==}, {==}, h, g)
    case Inr{Inr{Inr{Inl{g}}}}:
      other({e == Nu.Trace.end(tr) : Nt.End}, o, Sv.Spirv.Outcome.out_of_memory{}, tr, Nt.End.memory{}, {==}, {==}, h, g)
    case Inr{Inr{Inr{Inr{g}}}}:
      other({e == Nu.Trace.end(tr) : Nt.End}, o, Sv.Spirv.Outcome.refused{}, tr, Nt.End.more{}, {==}, {==}, h, g)

def Valued(+c: Rup.Source) -> Type:
  &ds: List<&2, Nat> -> {Nt.Program.is_valid(Rup.Source.program(c), ds) == True{} : Bool}

def valued(-c: Rup.Source, h: &ds: List<&2, Nat> -> {Nt.Program.is_valid(Rup.Source.program(c), ds) == True{} : Bool}) -> Valued(c):
  h

def valid(+p: Fs.Prog, +ok: {Fs.Prog.is_ok(p) == True{} : Bool}) -> Valued(Ss.Prog.source(p)):
  valued(Ss.Prog.source(p), Ss.a_program_is_valid(p, ok))

def right.prog(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hs.ok: Pr.Homes.are_ok(n, ds, hs),
  +ok: {Fs.Prog.is_ok(Pr.Book.prog(n, ds, hs)) == True{} : Bool}, +most: U32, +w: Bytes(),
  +made: {Ls.Source.bytes(Ss.Prog.source(Pr.Book.prog(n, ds, hs)), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> Right(w, Some{ds}):
  +f => +i => +rs => d => +tr => h => {\{Sv.Spirv.Driver: +m => +grows => +acc => +turns => +k => +order => h2 => {\{Tuple: +f04 => \{Tuple: +oks4 => +e => Co.flow.eval.of(n, ds, hs, hs.ok, i, rs, tr, (%e : &k2: Nat -> {Fs.Flow.run(k2, Pr.Book.prog(n, ds, hs), i, rs) == Ss.End.said(_) : Nt.End}; Ss.a_run_says_what_flow_says(Pr.Book.prog(n, ds, hs), ok, i, rs, Pr.prog.safe(n, ds, hs, hs.ok, i, rs), f04, Ls.Pages(m), pages.fit(m), oks4, (%Equal.sym(Nt.End, Low(f04, Pr.Book.prog(n, ds, hs), i, rs, m, oks4), Nu.Trace.end(tr), e) : {Ss.End.is_said(_) == True{} : Bool}; Co.said(tr) : {Ss.End.is_said(Low(f04, Pr.Book.prog(n, ds, hs), i, rs, m, oks4)) == True{} : Bool})))); \{}}; \{}} : @q3: Sigma<Nat, f05 => Sigma<List<&2, Bool>, oks5 => {Low(f05, Pr.Book.prog(n, ds, hs), i, rs, m, oks5) == Nu.Trace.end(tr) : Nt.End}>> -> &ns3: List<&2, Nat> -> {Sn.Session.gives.of(Some{ds}, ns3, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}}({\{Tuple: +ds2 => val => {\{Tuple: +f02 => \{Tuple: +oks2 => d2 => (f02, (oks2, only.said(Low(f02, Pr.Book.prog(n, ds, hs), i, rs, m, oks2), Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, acc, turns, k, order}), tr, d2, Ss.a_run_is_never_wrong(Pr.Book.prog(n, ds, hs), ok, i, rs, Pr.prog.safe(n, ds, hs, hs.ok, i, rs), f02, Ls.Pages(m), pages.fit(m), oks2), h2))); \{}}; \{}} : @q2: Sigma<Nat, f03 => Sigma<List<&2, Bool>, oks3 => Only(Low(f03, Pr.Book.prog(n, ds, hs), i, rs, m, oks3), Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, acc, turns, k, order}))>> -> Sigma<Nat, f03 => Sigma<List<&2, Bool>, oks3 => {Low(f03, Pr.Book.prog(n, ds, hs), i, rs, m, oks3) == Nu.Trace.end(tr) : Nt.End}>>}(Ls.a_run_ends_only_as_its_program_does(Ss.Prog.source(Pr.Book.prog(n, ds, hs)), ds2, most, w, val, made, f, i, rs, m, grows, acc, turns, k, order)); \{}} : @v2: Valued(Ss.Prog.source(Pr.Book.prog(n, ds, hs))) -> Sigma<Nat, f0 => Sigma<List<&2, Bool>, oks => {Low(f0, Pr.Book.prog(n, ds, hs), i, rs, m, oks) == Nu.Trace.end(tr) : Nt.End}>>}(valid(Pr.Book.prog(n, ds, hs), ok))); \{}} : @d3: Sv.Spirv.Driver -> @h2: {Sv.Spirv.run(f, w, i, rs, d3) == Sp.Outcome.of(tr) : Sv.Spirv.Outcome} -> &ns: List<&2, Nat> -> {Sn.Session.gives.of(Some{ds}, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}}(d, h)

# No other failure
# ----------------

def Outcomes(-o: Sv.Spirv.Outcome, +tr: Sn.Session.Trace) -> Type:
  {o == Sp.Outcome.of(tr) : Sv.Spirv.Outcome} |
    {o == Sv.Spirv.Outcome.out_of_memory{} : Sv.Spirv.Outcome} |
    {o == Sv.Spirv.Outcome.refused{} : Sv.Spirv.Outcome}

def Fine(-w: Bytes(), -r: Maybe<List<&2, Bk.Def>>) -> Type:
  @+i: Bytes() -> @+rs: List<&2, Bytes()> -> @+ns: List<&2, Nat> -> @+tr: Sn.Session.Trace ->
    @+m: Word(64n) -> @+k: Word(16n) ->
    @h: {Sn.Session.gives.of(r, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>} ->
    Sigma<Nat, f => @+d: Sv.Spirv.Driver -> @of: {Sv.Spirv.Driver.pages(d) == m : Word(64n)} ->
      @ok: {Sv.Spirv.Driver.groups(d) == k : Word(16n)} -> Outcomes(Sv.Spirv.run(f, w, i, rs, d), tr)>

def outcome.tr(tr: Sn.Session.Trace) -> {Ls.End.outcome(Nu.Trace.end(tr)) == Sp.Outcome.of(tr) : Sv.Spirv.Outcome}:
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
  {Ls.End.outcome(e) == Sp.Outcome.of(tr) : Sv.Spirv.Outcome} | {Ls.End.outcome(e) == Sv.Spirv.Outcome.out_of_memory{} : Sv.Spirv.Outcome}

def says.then(-e: Nt.End, +tr: Sn.Session.Trace, -G: Type, s: Co.Says(e, tr),
  f: @k: {Ls.End.is_known(e) == True{} : Bool} -> @d: Told(e, tr) -> G) -> G:
  match s:
    case Inl{r}:
      Co.use(@k: {Ls.End.is_known(e) == True{} : Bool} -> @d: Told(e, tr) -> G, G,
        (%Equal.sym(Nt.End, e, Nu.Trace.end(tr), r) : @f: (@k: {Ls.End.is_known(_) == True{} : Bool} -> @d: Told(_, tr) -> G) -> G;
         f => f(known.tr(tr), Inl{outcome.tr(tr)}) : @f: (@k: {Ls.End.is_known(e) == True{} : Bool} -> @d: Told(e, tr) -> G) -> G), f)
    case Inr{r}:
      Co.use(@k: {Ls.End.is_known(e) == True{} : Bool} -> @d: Told(e, tr) -> G, G,
        (%Equal.sym(Nt.End, e, Nt.End.memory{}, r) : @f: (@k: {Ls.End.is_known(_) == True{} : Bool} -> @d: Told(_, tr) -> G) -> G;
         f => f({==}, Inr{{==}}) : @f: (@k: {Ls.End.is_known(e) == True{} : Bool} -> @d: Told(e, tr) -> G) -> G), f)

def When(-e: Nt.End, -o: Sv.Spirv.Outcome) -> Type:
  {o == Ls.End.outcome(e) : Sv.Spirv.Outcome} |
    {o == Sv.Spirv.Outcome.out_of_memory{} : Sv.Spirv.Outcome} |
    {o == Sv.Spirv.Outcome.refused{} : Sv.Spirv.Outcome}

def when.told(-e: Nt.End, -o: Sv.Spirv.Outcome, +tr: Sn.Session.Trace, d: When(e, o), t: Told(e, tr)) -> Outcomes(o, tr):
  match d t:
    case Inl{s} Inl{u}:
      Inl{Equal.trans(Sv.Spirv.Outcome, o, Ls.End.outcome(e), Sp.Outcome.of(tr), s, u)}
    case Inl{s} Inr{u}:
      Inr{Inl{Equal.trans(Sv.Spirv.Outcome, o, Ls.End.outcome(e), Sv.Spirv.Outcome.out_of_memory{}, s, u)}}
    case Inr{Inl{_}} _:
      d
    case Inr{Inr{_}} _:
      d

def Runs(+c: Rup.Source, +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace) -> Type:
  &f0: Nat -> @+m: Word(64n) -> @+oks: List<&2, Bool> -> Co.Says(Low.src(f0, c, i, rs, m, oks), tr)

def flow.low(+p: Fs.Prog, +ok: {Fs.Prog.is_ok(p) == True{} : Bool}, +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace,
  h: &k: Nat -> {Fs.Flow.run(k, p, i, rs) == Nu.Trace.end(tr) : Nt.End}) -> Runs(Ss.Prog.source(p), i, rs, tr):
  (+k, e) = h
  {\{Tuple: +f0 => q => (f0, m => oks => Co.says.of(Low(f0, p, i, rs, m, oks), tr, q(Ls.Pages(m), pages.fit(m), oks))); \{}} : @h2: Co.Each(p, i, rs, Nu.Trace.end(tr)) -> Runs(Ss.Prog.source(p), i, rs, tr)}(Co.use({Ss.End.is_said(Nu.Trace.end(tr)) == True{} : Bool}, Co.Each(p, i, rs, Nu.Trace.end(tr)), (%e : @s: {Ss.End.is_said(_) == True{} : Bool} -> Co.Each(p, i, rs, _); s => Ss.flow_says_what_a_run_says(p, ok, i, rs, k, s) : @s: {Ss.End.is_said(Nu.Trace.end(tr)) == True{} : Bool} -> Co.Each(p, i, rs, Nu.Trace.end(tr))), Co.said(tr)))

def Ends(-c: Rup.Source, -w: Bytes(), -i: Bytes(), -rs: List<&2, Bytes()>, -m: Word(64n), -k: Word(16n), -f0: Nat, -f: Nat) -> Type:
  @+grows: List<&2, Maybe<&2, Nat>> -> @+acc: Bool -> @+turns: List<&2, Nat> -> @+order: List<&2, Nat> ->
    Sigma<List<&2, Bool>, oks =>
      @known: {Ls.End.is_known(Low.src(f0, c, i, rs, m, oks)) == True{} : Bool} ->
      When(Low.src(f0, c, i, rs, m, oks), Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, acc, turns, k, order}))>

def Kinds(-w: Bytes(), +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace, +m: Word(64n), +k: Word(16n)) -> Type:
  Sigma<Nat, f => @+d: Sv.Spirv.Driver -> @of: {Sv.Spirv.Driver.pages(d) == m : Word(64n)} ->
    @ok: {Sv.Spirv.Driver.groups(d) == k : Word(16n)} -> Outcomes(Sv.Spirv.run(f, w, i, rs, d), tr)>

def fine.of(+c: Rup.Source, +most: U32, +w: Bytes(), made: {Ls.Source.bytes(c, most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>},
  +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace, +m: Word(64n), +k: Word(16n),
  v: Valued(c), h: Runs(c, i, rs, tr)) -> Kinds(w, i, rs, tr, m, k):
  (+ds, val) = v
  (+f0, q) = h
  {\{Tuple: +f => e => (f, d => of => ok => {\{Sv.Spirv.Driver: +m0 => +grows => +acc => +turns => +k0 => +order => em => ek => (%Equal.sym(Word(64n), m0, m, em) : Outcomes(Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{_, grows, acc, turns, k0, order}), tr); %Equal.sym(Word(16n), k0, k, ek) : Outcomes(Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, acc, turns, _, order}), tr); {\{Tuple: +oks2 => step => says.then(Low.src(f0, c, i, rs, m, oks2), tr, Outcomes(Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, acc, turns, k, order}), tr), q(m, oks2), known => told => when.told(Low.src(f0, c, i, rs, m, oks2), Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, acc, turns, k, order}), tr, step(known), told)); \{}} : @s2: (Sigma<List<&2, Bool>, oks3 => @known2: {Ls.End.is_known(Low.src(f0, c, i, rs, m, oks3)) == True{} : Bool} -> When(Low.src(f0, c, i, rs, m, oks3), Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, acc, turns, k, order}))>) -> Outcomes(Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, acc, turns, k, order}), tr)}(e(grows, acc, turns, order))); \{}} : @d2: Sv.Spirv.Driver -> @of2: {Sv.Spirv.Driver.pages(d2) == m : Word(64n)} -> @ok2: {Sv.Spirv.Driver.groups(d2) == k : Word(16n)} -> Outcomes(Sv.Spirv.run(f, w, i, rs, d2), tr)}(d, of, ok)); \{}} : @h2: (&f2: Nat -> Ends(c, w, i, rs, m, k, f0, f2)) -> Kinds(w, i, rs, tr, m, k)}(Ls.a_run_ends_when_its_program_does(c, ds, most, w, val, made, f0, i, rs, m, k))

def fine.prog(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hs.ok: Pr.Homes.are_ok(n, ds, hs),
  +ok: {Fs.Prog.is_ok(Pr.Book.prog(n, ds, hs)) == True{} : Bool}, +most: U32, +w: Bytes(),
  +made: {Ls.Source.bytes(Ss.Prog.source(Pr.Book.prog(n, ds, hs)), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> Fine(w, Some{ds}):
  +i => +rs => ns => +tr => m => k => h =>
    fine.of(Ss.Prog.source(Pr.Book.prog(n, ds, hs)), most, w, made, i, rs, tr, m, k,
      valid(Pr.Book.prog(n, ds, hs), ok), flow.low(Pr.Book.prog(n, ds, hs), ok, i, rs, tr, Co.eval.flow(n, ds, hs, hs.ok, i, rs, ns, tr, h)))

# Enough memory
# -------------

def Holds(-w: Bytes(), -r: Maybe<List<&2, Bk.Def>>) -> Type:
  @+i: Bytes() -> @+rs: List<&2, Bytes()> -> @+ns: List<&2, Nat> -> @+tr: Sn.Session.Trace ->
    @+m: Word(64n) -> @+k: Word(16n) ->
    @h: {Sn.Session.gives.of(r, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>} ->
    @+big: {Nat.is_le(Nat.add(Nat.add(Nat.mul(64n, Nat.add(Pg.Program.size.of(r), Sn.Session.largest.of(r, ns, i, rs))), 16777216n), Nat.mul(960n, Pg.Program.size.of(r))), Nat.mul(65536n, Ls.Pages(m))) == True{} : Bool} ->
    Sigma<Nat, f => @+d: Sv.Spirv.Driver -> @of: {Sv.Spirv.Driver.pages(d) == m : Word(64n)} ->
      @ok: {Sv.Spirv.Driver.groups(d) == k : Word(16n)} -> @open: {Sv.Spirv.Driver.is_open(d) == True{} : Bool} ->
      {Sv.Spirv.run(f, w, i, rs, d) == Sp.Outcome.of(tr) : Sv.Spirv.Outcome}>

def Enough(+c: Rup.Source, +i: Bytes(), +rs: List<&2, Bytes()>, +m: Word(64n), +tr: Sn.Session.Trace) -> Type:
  &f: Nat -> {Low.src(f, c, i, rs, m, Nil{}) == Nu.Trace.end(tr) : Nt.End}

def Kept(-w: Bytes(), +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace, +m: Word(64n), +k: Word(16n)) -> Type:
  Sigma<Nat, f => @+d: Sv.Spirv.Driver -> @of: {Sv.Spirv.Driver.pages(d) == m : Word(64n)} ->
    @ok: {Sv.Spirv.Driver.groups(d) == k : Word(16n)} -> @open: {Sv.Spirv.Driver.is_open(d) == True{} : Bool} ->
    {Sv.Spirv.run(f, w, i, rs, d) == Sp.Outcome.of(tr) : Sv.Spirv.Outcome}>

def holds.prog(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hs.ok: Pr.Homes.are_ok(n, ds, hs),
  +ok: {Fs.Prog.is_ok(Pr.Book.prog(n, ds, hs)) == True{} : Bool}, +most: U32, +w: Bytes(),
  +made: {Ls.Source.bytes(Ss.Prog.source(Pr.Book.prog(n, ds, hs)), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>},
  frames_fit: @+m: Word(64n) -> @+L: Nat ->
    {Nat.is_le(Nat.add(Nat.add(Nat.mul(64n, Nat.add(Pg.Form.size.defs(ds), L)), 16777216n), Nat.mul(960n, Pg.Form.size.defs(ds))), Nat.mul(65536n, Ls.Pages(m))) == True{} : Bool} ->
    {Nat.is_le(U32.to_nat(Lk.Frames.pages(U32.from_nat(Lk.Bodies.top(Ls.Source.bodies(Ss.Prog.source(Pr.Book.prog(n, ds, hs))), 8n)))), Ls.Pages(m)) == True{} : Bool}) ->
  Holds(w, Some{ds}):
  +i => +rs => +ns => +tr => +m => +k => h => +big =>
    {\{Tuple: +ds2 => val => \{Tuple: +f0 => r2 => Co.use(@k22: {Ls.End.is_known(Low.src(f0, Ss.Prog.source(Pr.Book.prog(n, ds, hs)), i, rs, m, Nil{})) == True{} : Bool} -> @s2: {Ls.End.outcome(Low.src(f0, Ss.Prog.source(Pr.Book.prog(n, ds, hs)), i, rs, m, Nil{})) == Sp.Outcome.of(tr) : Sv.Spirv.Outcome} -> Kept(w, i, rs, tr, m, k), Kept(w, i, rs, tr, m, k), (%Equal.sym(Nt.End, Low.src(f0, Ss.Prog.source(Pr.Book.prog(n, ds, hs)), i, rs, m, Nil{}), Nu.Trace.end(tr), r2) : @f22: (@k22: {Ls.End.is_known(_) == True{} : Bool} -> @s2: {Ls.End.outcome(_) == Sp.Outcome.of(tr) : Sv.Spirv.Outcome} -> Kept(w, i, rs, tr, m, k)) -> Kept(w, i, rs, tr, m, k); f22 => f22(known.tr(tr), outcome.tr(tr)) : @f22: (@k22: {Ls.End.is_known(Low.src(f0, Ss.Prog.source(Pr.Book.prog(n, ds, hs)), i, rs, m, Nil{})) == True{} : Bool} -> @s2: {Ls.End.outcome(Low.src(f0, Ss.Prog.source(Pr.Book.prog(n, ds, hs)), i, rs, m, Nil{})) == Sp.Outcome.of(tr) : Sv.Spirv.Outcome} -> Kept(w, i, rs, tr, m, k)) -> Kept(w, i, rs, tr, m, k)), known => s3 => {\{Tuple: +f4 => e2 => (f4, d => of => ok3 => open => {\{Sv.Spirv.Driver: +m0 => +grows2 => +acc => +turns2 => +k0 => +order2 => em => ek => +eop => (+eacc : {acc == True{} : Bool} = Wk.and.l(acc, Sv.Spirv.grants(grows2), eop); +egr : {Sv.Spirv.grants(grows2) == True{} : Bool} = Wk.and.r(acc, Sv.Spirv.grants(grows2), eop); %Equal.sym(Word(64n), m0, m, em) : {Sv.Spirv.run(f4, w, i, rs, Sv.Spirv.Driver{_, grows2, acc, turns2, k0, order2}) == Sp.Outcome.of(tr) : Sv.Spirv.Outcome}; %Equal.sym(Bool, acc, True{}, eacc) : {Sv.Spirv.run(f4, w, i, rs, Sv.Spirv.Driver{m, grows2, _, turns2, k0, order2}) == Sp.Outcome.of(tr) : Sv.Spirv.Outcome}; %Equal.sym(Word(16n), k0, k, ek) : {Sv.Spirv.run(f4, w, i, rs, Sv.Spirv.Driver{m, grows2, True{}, turns2, _, order2}) == Sp.Outcome.of(tr) : Sv.Spirv.Outcome}; Equal.trans(Sv.Spirv.Outcome, Sv.Spirv.run(f4, w, i, rs, Sv.Spirv.Driver{m, grows2, True{}, turns2, k, order2}), Ls.End.outcome(Low.src(f0, Ss.Prog.source(Pr.Book.prog(n, ds, hs)), i, rs, m, Nil{})), Sp.Outcome.of(tr), e2(grows2, turns2, order2, egr), s3)); \{}} : @d2: Sv.Spirv.Driver -> @of2: {Sv.Spirv.Driver.pages(d2) == m : Word(64n)} -> @ok2: {Sv.Spirv.Driver.groups(d2) == k : Word(16n)} -> @+open2: {Sv.Spirv.Driver.is_open(d2) == True{} : Bool} -> {Sv.Spirv.run(f4, w, i, rs, d2) == Sp.Outcome.of(tr) : Sv.Spirv.Outcome}}(d, of, ok3, open)); \{}} : @h22: (&f32: Nat -> @+grows: List<&2, Maybe<&2, Nat>> -> @+turns: List<&2, Nat> -> @+order: List<&2, Nat> -> @grants: {Sv.Spirv.grants(grows) == True{} : Bool} -> {Sv.Spirv.run(f32, w, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Ls.End.outcome(Low.src(f0, Ss.Prog.source(Pr.Book.prog(n, ds, hs)), i, rs, m, Nil{})) : Sv.Spirv.Outcome}) -> Kept(w, i, rs, tr, m, k)}(Ls.a_run_ends_with_enough_memory(Ss.Prog.source(Pr.Book.prog(n, ds, hs)), ds2, most, w, val, made, f0, i, rs, m, k, frames_fit(m, Sn.Session.largest.of(Some{ds}, ns, i, rs), big), known))); \{}}; \{}} : @v2: Valued(Ss.Prog.source(Pr.Book.prog(n, ds, hs))) -> @h32: (&f02: Nat -> {Low.src(f02, Ss.Prog.source(Pr.Book.prog(n, ds, hs)), i, rs, m, Nil{}) == Nu.Trace.end(tr) : Nt.End}) -> Kept(w, i, rs, tr, m, k)}(valid(Pr.Book.prog(n, ds, hs), ok), {\{Tuple: +g => \{Tuple: +e => hi => {\{Tuple: +k3 => r => (+p = Pr.Book.prog(n, ds, hs); +us = An.used(rs, An.reqs(tr)); Me.ran(Fs.Flow.run(k3, p, i, us), tr, Enough(Ss.Prog.source(p), i, rs, m, tr), r, s => q => {\{Tuple: +f => q2 => (f, An.same.run(f, Rup.Source.program(Ss.Prog.source(p)), i, rs, Ls.Pages(m), Nil{}, tr, Me.decide(Low(f, p, i, An.used(rs, An.reqs(tr)), m, Nil{}), tr, q2(m, Nil{}), {f2 => Ss.a_run_has_enough_memory(p, ok, i, us, k3, s, Ls.Pages(m), pages.fit(m), Me.le.to(Ss.Need.words(Fs.Flow.words(k3, p, i, us), Nat.max(Fs.Prog.room(p, i, us), U32.to_nat(262144)), U32.to_nat(1051000)), Nat.mul(Ls.Pages(m), Nt.Page.words()), Me.book.need(n, ds, hs, hs.ok, i, us, ns, tr, g, Sn.Session.largest.of(Some{ds}, ns, i, rs), e, hi, k3, Ls.Pages(m), Me.le.of(Nat.add(Nat.mul(64n, Nat.add(Pg.Form.size.defs(ds), Sn.Session.largest.of(Some{ds}, ns, i, rs))), 16777216n), Nat.mul(65536n, Ls.Pages(m)), Li.le([Nat.add(Nat.mul(64n, Nat.add(Pg.Form.size.defs(ds), Sn.Session.largest.of(Some{ds}, ns, i, rs))), 16777216n), Nat.mul(960n, Pg.Form.size.defs(ds)), Nat.mul(65536n, Ls.Pages(m))], [Li.F{Li.P{Li.V{0n}, Li.V{1n}}, Li.V{2n}}], Li.V{0n}, Li.V{2n}, (big, {==}))), Pr.prog.words(n, ds, hs, hs.ok, i, us, k3))), f2) : @+f3: Nat -> {Low(f3, p, i, us, m, Nil{}) != Nt.End.memory{} : Nt.End}}(f)))); \{}} : @h2: Runs(Ss.Prog.source(p), i, An.used(rs, An.reqs(tr)), tr) -> Enough(Ss.Prog.source(p), i, rs, m, tr)}(flow.low(p, ok, i, us, tr, (k3, q))))); \{}} : @h3: (&k2: Nat -> {Fs.Flow.run(k2, Pr.Book.prog(n, ds, hs), i, An.used(rs, An.reqs(tr))) == Nu.Trace.end(tr) : Nt.End}) -> Enough(Ss.Prog.source(Pr.Book.prog(n, ds, hs)), i, rs, m, tr)}(Co.eval.flow(n, ds, hs, hs.ok, i, An.used(rs, An.reqs(tr)), ns, tr, g)); \{}}; \{}} : @u2: An.Used(ds, ns, i, rs, An.used(rs, An.reqs(tr)), tr) -> Enough(Ss.Prog.source(Pr.Book.prog(n, ds, hs)), i, rs, m, tr)}(An.eval.used(ds, ns, i, rs, tr, h)))

# In the subset
# -------------

def Inside(-w: Bytes()) -> Type:
  @+f: Nat -> @+i: Bytes() -> @+rs: List<&2, Bytes()> -> @+d: Sv.Spirv.Driver ->
    {Sv.Spirv.run(f, w, i, rs, d) != Sv.Spirv.Outcome.unsupported{} : Sv.Spirv.Outcome}

def inside.of(+c: Rup.Source, +most: U32, +w: Bytes(), +made: {Ls.Source.bytes(c, most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>},
  v: Valued(c),
  safe: @+i: Bytes() -> @+rs: List<&2, Bytes()> -> @+m: Word(64n) -> @+f0: Nat -> @+oks: List<&2, Bool> ->
    {Low.src(f0, c, i, rs, m, oks) != Nt.End.wrong{} : Nt.End}) -> Inside(w):
  (+ds, val) = v
  f => i => rs => d => Ls.a_run_is_in_the_subset(c, ds, most, w, val, made, f, i, rs, d,
    f0 => oks => safe(i, rs, Sv.Spirv.Driver.pages(d), f0, oks))

def status.never(-e: Nt.End, +none: Bool, +tr: Sn.Session.Trace, -X: Type,
  d: {e == Ss.Status.end(none) : Nt.End} | {e == Nt.End.memory{} : Nt.End} | {e == Nt.End.more{} : Nt.End},
  h: {e == Nu.Trace.end(tr) : Nt.End}) -> X:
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
  K.ff(Empty, Equal.trans(Bool, False{}, End.is_wrong(e), True{},
    Equal.sym(Bool, End.is_wrong(e), False{}, n), Equal.cong(Nt.End, Bool, x => End.is_wrong(x), e, Nt.End.wrong{}, h)))

def not.wrong(-e: Nt.End, none: Bool,
  d: {e == Ss.Status.end(none) : Nt.End} | {e == Nt.End.memory{} : Nt.End} | {e == Nt.End.more{} : Nt.End},
  h: {e == Nt.End.wrong{} : Nt.End}) -> Empty:
  match none d:
    case True{} Inl{a}:
      wrong.no(Nt.End.none{}, {==}, (%a : {_ == Nt.End.wrong{} : Nt.End}; h : {Nt.End.none{} == Nt.End.wrong{} : Nt.End}))
    case False{} Inl{a}:
      wrong.no(Nt.End.memory{}, {==}, (%a : {_ == Nt.End.wrong{} : Nt.End}; h : {Nt.End.memory{} == Nt.End.wrong{} : Nt.End}))
    case _ Inr{Inl{a}}:
      wrong.no(Nt.End.memory{}, {==}, (%a : {_ == Nt.End.wrong{} : Nt.End}; h : {Nt.End.memory{} == Nt.End.wrong{} : Nt.End}))
    case _ Inr{Inr{a}}:
      wrong.no(Nt.End.more{}, {==}, (%a : {_ == Nt.End.wrong{} : Nt.End}; h : {Nt.End.more{} == Nt.End.wrong{} : Nt.End}))

def Quits(-e: Nt.End, +none: Bool) -> Type:
  {e == Ss.Status.end(none) : Nt.End} | {e == Nt.End.memory{} : Nt.End} | {e == Nt.End.more{} : Nt.End}

def status.only(+none: Bool, +i: Bytes(), +rs: List<&2, Bytes()>, +f: Nat, +m: Word(64n), +oks: List<&2, Bool>) ->
  Quits(Low.src(f, Ss.Status.source(none), i, rs, m, oks), none):
  Ss.a_status_ends_only_so(none, i, rs, f, Ls.Pages(m), pages.fit(m), oks)

def status.right(+none: Bool, +most: U32, +w: Bytes(),
  +q: {Ls.Source.bytes(Ss.Status.source(none), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>},
  -r: Maybe<List<&2, Bk.Def>>) -> Right(w, r):
  {\{Tuple: +ds => val => (+f => +i => +rs => d => +tr => h => {\{Sv.Spirv.Driver: +m2 => +grows => +acc => +turns => +k => +order => h2 => {\{Tuple: +f02 => \{Tuple: +oks2 => d2 => status.never(Low.src(f02, Ss.Status.source(none), i, rs, m2, oks2), none, tr, Sigma<List<&2, Nat>, ns => {Sn.Session.gives.of(r, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>, status.only(none, i, rs, f02, m2, oks2), only.said(Low.src(f02, Ss.Status.source(none), i, rs, m2, oks2), Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m2, grows, acc, turns, k, order}), tr, d2, k2 => not.wrong(Low.src(f02, Ss.Status.source(none), i, rs, m2, oks2), none, status.only(none, i, rs, f02, m2, oks2), k2), h2)); \{}}; \{}} : @q2: Sigma<Nat, f03 => Sigma<List<&2, Bool>, oks3 => Only(Low.src(f03, Ss.Status.source(none), i, rs, m2, oks3), Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m2, grows, acc, turns, k, order}))>> -> (Sigma<List<&2, Nat>, ns => {Sn.Session.gives.of(r, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>)}(Ls.a_run_ends_only_as_its_program_does(Ss.Status.source(none), ds, most, w, val, q, f, i, rs, m2, grows, acc, turns, k, order)); \{}} : @d3: Sv.Spirv.Driver -> @h2: {Sv.Spirv.run(f, w, i, rs, d3) == Sp.Outcome.of(tr) : Sv.Spirv.Outcome} -> (Sigma<List<&2, Nat>, ns => {Sn.Session.gives.of(r, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>)}(d, h)); \{}} : @v2: Valued(Ss.Status.source(none)) -> Right(w, r)}(valued(Ss.Status.source(none), Ss.a_status_is_valid(none)))

def status.runs(+c: Rup.Source, +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace,
  h: &n: Nat -> @+max: Nat -> @few: Ss.Pages.fit(max) -> @+oks: List<&2, Bool> ->
    {Nt.Program.run(n, Rup.Source.program(c), i, rs, max, oks) == Ss.Status.end(False{}) : Nt.End} |
    {Nt.Program.run(n, Rup.Source.program(c), i, rs, max, oks) == Nt.End.memory{} : Nt.End}) -> Runs(c, i, rs, tr):
  (+n, q) = h
  (n, m => oks => {\{Inl: a => Inr{a}; \{Inr: +w2022 => Inr{w2022}; \{}}} : @d2: {Low.src(n, c, i, rs, m, oks) == Ss.Status.end(False{}) : Nt.End} | {Low.src(n, c, i, rs, m, oks) == Nt.End.memory{} : Nt.End} -> Co.Says(Low.src(n, c, i, rs, m, oks), tr)}(q(Ls.Pages(m), pages.fit(m), oks)))

def status.fine(+most: U32, +w: Bytes(),
  +q: {Ls.Source.bytes(Ss.Status.source(False{}), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>},
  -r: Maybe<List<&2, Bk.Def>>) -> Fine(w, r):
  i => rs => ns => tr => m => k => h =>
    fine.of(Ss.Status.source(False{}), most, w, q, i, rs, tr, m, k,
      valued(Ss.Status.source(False{}), Ss.a_status_is_valid(False{})), status.runs(Ss.Status.source(False{}), i, rs, tr, Ss.a_status_ends(False{}, i, rs)))

def status.inside(+none: Bool, +most: U32, +w: Bytes(),
  +q: {Ls.Source.bytes(Ss.Status.source(none), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> Inside(w):
  inside.of(Ss.Status.source(none), most, w, q, valued(Ss.Status.source(none), Ss.a_status_is_valid(none)), i2 => rs2 => m2 => f02 => oks2 => k => not.wrong(Low.src(f02, Ss.Status.source(none), i2, rs2, m2, oks2), none, status.only(none, i2, rs2, f02, m2, oks2), k))
