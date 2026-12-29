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
import ../../Naive/proofs/lin.bend as Li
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

def outcome.end(tr: Sn.Session.Trace) -> {Outcome.end(Sp.Outcome.of(tr)) == Nu.Trace.end(tr) : Nt.End}:
  match tr:
    case Sn.Session.Trace.halt{_, _}:
      {==}
    case Sn.Session.Trace.yield{_}:
      {==}

def said.end(+o: Sv.Spirv.Outcome, +tr: Sn.Session.Trace, h: {o == Sp.Outcome.of(tr) : Sv.Spirv.Outcome}) -> {Outcome.end(o) == Nu.Trace.end(tr) : Nt.End}:
  Equal.trans(Nt.End, Outcome.end(o), Outcome.end(Sp.Outcome.of(tr)), Nu.Trace.end(tr),
    Equal.cong(Sv.Spirv.Outcome, Nt.End, u => Outcome.end(u), o, Sp.Outcome.of(tr), h), outcome.end(tr))

def no.more(-X: Type, +tr: Sn.Session.Trace, h: {Nt.End.more{} == Nu.Trace.end(tr) : Nt.End}) -> X:
  An.end.no(X, tr, Nt.End.more{}, {==}, h)

def outcome.inv(e: Nt.End, +tr: Sn.Session.Trace, h: {Ls.End.outcome(e) == Sp.Outcome.of(tr) : Sv.Spirv.Outcome}) -> {e == Nu.Trace.end(tr) : Nt.End}:
  match e:
    case Nt.End.halt{+r, +b}:
      said.end(Sv.Spirv.Outcome.halt{r, b}, tr, h)
    case Nt.End.yield{+r}:
      said.end(Sv.Spirv.Outcome.yield{r}, tr, h)
    case Nt.End.memory{}:
      An.end.no({Nt.End.memory{} == Nu.Trace.end(tr) : Nt.End}, tr, Nt.End.memory{}, {==}, said.end(Sv.Spirv.Outcome.out_of_memory{}, tr, h))
    case Nt.End.none{}:
      An.end.no({Nt.End.none{} == Nu.Trace.end(tr) : Nt.End}, tr, Nt.End.none{}, {==}, said.end(Sv.Spirv.Outcome.no_result{}, tr, h))
    case Nt.End.trap{}:
      An.end.no({Nt.End.trap{} == Nu.Trace.end(tr) : Nt.End}, tr, Nt.End.none{}, {==}, said.end(Sv.Spirv.Outcome.no_result{}, tr, h))
    case Nt.End.wrong{}:
      no.more({Nt.End.wrong{} == Nu.Trace.end(tr) : Nt.End}, tr, said.end(Sv.Spirv.Outcome.not_done{}, tr, h))
    case Nt.End.more{}:
      no.more({Nt.End.more{} == Nu.Trace.end(tr) : Nt.End}, tr, said.end(Sv.Spirv.Outcome.not_done{}, tr, h))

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

def low.flow(+p: Fs.Prog, +ok: {Fs.Prog.is_ok(p) == True{} : Bool}, +i: Bytes(), +rs: List<&2, Bytes()>,
  safe: Fs.Safe(p, i, rs), +f: Nat, +m: Word(64n), +oks: List<&2, Bool>, +e: Nt.End,
  +h: {Low(f, p, i, rs, m, oks) == e : Nt.End}, +s: {Ss.End.is_said(e) == True{} : Bool}) ->
  &k: Nat -> {Fs.Flow.run(k, p, i, rs) == Ss.End.said(e) : Nt.End}:
  %h : &k: Nat -> {Fs.Flow.run(k, p, i, rs) == Ss.End.said(_) : Nt.End}
  Ss.a_run_says_what_flow_says(p, ok, i, rs, safe, f, Ls.Pages(m), pages.fit(m), oks,
    (%Equal.sym(Nt.End, Low(f, p, i, rs, m, oks), e, h) : {Ss.End.is_said(_) == True{} : Bool}; s : {Ss.End.is_said(Low(f, p, i, rs, m, oks)) == True{} : Bool}))

def prog.said.in(+p: Fs.Prog, +ok: {Fs.Prog.is_ok(p) == True{} : Bool}, +i: Bytes(), +rs: List<&2, Bytes()>,
  +m: Word(64n), +o: Sv.Spirv.Outcome, +tr: Sn.Session.Trace, safe: Fs.Safe(p, i, rs),
  h: {o == Sp.Outcome.of(tr) : Sv.Spirv.Outcome},
  q: Sigma<Nat, f0 => Sigma<List<&2, Bool>, oks => Only(Low(f0, p, i, rs, m, oks), o)>>) ->
  Sigma<Nat, f0 => Sigma<List<&2, Bool>, oks => {Low(f0, p, i, rs, m, oks) == Nu.Trace.end(tr) : Nt.End}>>:
  (+f0, (+oks, d)) = q
  (f0, (oks, only.said(Low(f0, p, i, rs, m, oks), o, tr, d,
    Ss.a_run_is_never_wrong(p, ok, i, rs, safe, f0, Ls.Pages(m), pages.fit(m), oks), h)))

def prog.said(+p: Fs.Prog, +ok: {Fs.Prog.is_ok(p) == True{} : Bool}, +most: U32, +w: Bytes(),
  made: {Ls.Source.bytes(Ss.Prog.source(p), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}, v: Valued(Ss.Prog.source(p)),
  +f: Nat, +i: Bytes(), +rs: List<&2, Bytes()>, +m: Word(64n), +grows: List<&2, Maybe<&2, Nat>>, +acc: Bool,
  +turns: List<&2, Nat>, +k: Word(16n), +order: List<&2, Nat>, +tr: Sn.Session.Trace, safe: Fs.Safe(p, i, rs),
  h: {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, acc, turns, k, order}) == Sp.Outcome.of(tr) : Sv.Spirv.Outcome}) ->
  Sigma<Nat, f0 => Sigma<List<&2, Bool>, oks => {Low(f0, p, i, rs, m, oks) == Nu.Trace.end(tr) : Nt.End}>>:
  (+ds, val) = v
  prog.said.in(p, ok, i, rs, m, Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, acc, turns, k, order}), tr, safe, h,
    Ls.a_run_ends_only_as_its_program_does(Ss.Prog.source(p), ds, most, w, val, made, f, i, rs, m, grows, acc, turns, k, order))

def sound.from(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hs.ok: Pr.Homes.are_ok(n, ds, hs),
  +ok: {Fs.Prog.is_ok(Pr.Book.prog(n, ds, hs)) == True{} : Bool}, +i: Bytes(), +rs: List<&2, Bytes()>,
  +m: Word(64n), +tr: Sn.Session.Trace,
  q: Sigma<Nat, f0 => Sigma<List<&2, Bool>, oks => {Low(f0, Pr.Book.prog(n, ds, hs), i, rs, m, oks) == Nu.Trace.end(tr) : Nt.End}>>) ->
  &ns: List<&2, Nat> -> {Sn.Session.gives.of(Some{ds}, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}:
  (+f0, (+oks, e)) = q
  Co.flow.eval.of(n, ds, hs, hs.ok, i, rs, tr,
    low.flow(Pr.Book.prog(n, ds, hs), ok, i, rs, Pr.prog.safe(n, ds, hs, hs.ok, i, rs), f0, m, oks, Nu.Trace.end(tr), e, Co.said(tr)))

def right.at(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hs.ok: Pr.Homes.are_ok(n, ds, hs),
  +ok: {Fs.Prog.is_ok(Pr.Book.prog(n, ds, hs)) == True{} : Bool}, +most: U32, +w: Bytes(),
  +made: {Ls.Source.bytes(Ss.Prog.source(Pr.Book.prog(n, ds, hs)), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>},
  +f: Nat, +i: Bytes(), +rs: List<&2, Bytes()>, d: Sv.Spirv.Driver, +tr: Sn.Session.Trace,
  h: {Sv.Spirv.run(f, w, i, rs, d) == Sp.Outcome.of(tr) : Sv.Spirv.Outcome}) ->
  &ns: List<&2, Nat> -> {Sn.Session.gives.of(Some{ds}, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}:
  match d:
    case Sv.Spirv.Driver{+m, +grows, +acc, +turns, +k, +order}:
      sound.from(n, ds, hs, hs.ok, ok, i, rs, m, tr,
        prog.said(Pr.Book.prog(n, ds, hs), ok, most, w, made, valid(Pr.Book.prog(n, ds, hs), ok),
          f, i, rs, m, grows, acc, turns, k, order, tr, Pr.prog.safe(n, ds, hs, hs.ok, i, rs), h))

def right.prog(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hs.ok: Pr.Homes.are_ok(n, ds, hs),
  +ok: {Fs.Prog.is_ok(Pr.Book.prog(n, ds, hs)) == True{} : Bool}, +most: U32, +w: Bytes(),
  +made: {Ls.Source.bytes(Ss.Prog.source(Pr.Book.prog(n, ds, hs)), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> Right(w, Some{ds}):
  f => i => rs => d => tr => h => right.at(n, ds, hs, hs.ok, ok, most, w, made, f, i, rs, d, tr, h)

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
    case Inr{Inl{g}} _:
      Inr{Inl{g}}
    case Inr{Inr{g}} _:
      Inr{Inr{g}}

def Runs(+c: Rup.Source, +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace) -> Type:
  &f0: Nat -> @+m: Word(64n) -> @+oks: List<&2, Bool> -> Co.Says(Low.src(f0, c, i, rs, m, oks), tr)

def low.each(+p: Fs.Prog, +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace, h: Co.Each(p, i, rs, Nu.Trace.end(tr))) -> Runs(Ss.Prog.source(p), i, rs, tr):
  (+f0, q) = h
  (f0, m => oks => Co.says.of(Low(f0, p, i, rs, m, oks), tr, q(Ls.Pages(m), pages.fit(m), oks)))

def flow.low(+p: Fs.Prog, +ok: {Fs.Prog.is_ok(p) == True{} : Bool}, +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace,
  h: &k: Nat -> {Fs.Flow.run(k, p, i, rs) == Nu.Trace.end(tr) : Nt.End}) -> Runs(Ss.Prog.source(p), i, rs, tr):
  (+k, e) = h
  low.each(p, i, rs, tr, Co.use({Ss.End.is_said(Nu.Trace.end(tr)) == True{} : Bool}, Co.Each(p, i, rs, Nu.Trace.end(tr)),
    (%e : @s: {Ss.End.is_said(_) == True{} : Bool} -> Co.Each(p, i, rs, _); s => Ss.flow_says_what_a_run_says(p, ok, i, rs, k, s)
      : @s: {Ss.End.is_said(Nu.Trace.end(tr)) == True{} : Bool} -> Co.Each(p, i, rs, Nu.Trace.end(tr))), Co.said(tr)))

def complete(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hs.ok: Pr.Homes.are_ok(n, ds, hs),
  +ok: {Fs.Prog.is_ok(Pr.Book.prog(n, ds, hs)) == True{} : Bool}, +i: Bytes(), +rs: List<&2, Bytes()>, +ns: List<&2, Nat>, +tr: Sn.Session.Trace,
  h: {Sn.Session.gives.of(Some{ds}, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) -> Runs(Ss.Prog.source(Pr.Book.prog(n, ds, hs)), i, rs, tr):
  flow.low(Pr.Book.prog(n, ds, hs), ok, i, rs, tr, Co.eval.flow(n, ds, hs, hs.ok, i, rs, ns, tr, h))

def Ends(-c: Rup.Source, -w: Bytes(), -i: Bytes(), -rs: List<&2, Bytes()>, -m: Word(64n), -k: Word(16n), -f0: Nat, -f: Nat) -> Type:
  @+grows: List<&2, Maybe<&2, Nat>> -> @+acc: Bool -> @+turns: List<&2, Nat> -> @+order: List<&2, Nat> ->
    Sigma<List<&2, Bool>, oks =>
      @known: {Ls.End.is_known(Low.src(f0, c, i, rs, m, oks)) == True{} : Bool} ->
      When(Low.src(f0, c, i, rs, m, oks), Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, acc, turns, k, order}))>

def Kinds(-w: Bytes(), +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace, +m: Word(64n), +k: Word(16n)) -> Type:
  Sigma<Nat, f => @+d: Sv.Spirv.Driver -> @of: {Sv.Spirv.Driver.pages(d) == m : Word(64n)} ->
    @ok: {Sv.Spirv.Driver.groups(d) == k : Word(16n)} -> Outcomes(Sv.Spirv.run(f, w, i, rs, d), tr)>

def fine.step(+c: Rup.Source, +w: Bytes(), +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace,
  +m: Word(64n), +grows: List<&2, Maybe<&2, Nat>>, +acc: Bool, +turns: List<&2, Nat>, +k: Word(16n), +order: List<&2, Nat>,
  +f0: Nat, +f: Nat,
  q: @+m: Word(64n) -> @+oks: List<&2, Bool> -> Co.Says(Low.src(f0, c, i, rs, m, oks), tr),
  s: Sigma<List<&2, Bool>, oks =>
    @known: {Ls.End.is_known(Low.src(f0, c, i, rs, m, oks)) == True{} : Bool} ->
    When(Low.src(f0, c, i, rs, m, oks), Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, acc, turns, k, order}))>) ->
  Outcomes(Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, acc, turns, k, order}), tr):
  (+oks, step) = s
  says.then(Low.src(f0, c, i, rs, m, oks), tr,
    Outcomes(Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, acc, turns, k, order}), tr),
    q(m, oks),
    known => told => when.told(Low.src(f0, c, i, rs, m, oks), Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, acc, turns, k, order}), tr, step(known), told))

def fine.driver(+c: Rup.Source, +w: Bytes(), +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace,
  +m: Word(64n), +k: Word(16n), +f0: Nat, +f: Nat,
  q: @+m: Word(64n) -> @+oks: List<&2, Bool> -> Co.Says(Low.src(f0, c, i, rs, m, oks), tr),
  e: Ends(c, w, i, rs, m, k, f0, f),
  d: Sv.Spirv.Driver, of: {Sv.Spirv.Driver.pages(d) == m : Word(64n)}, ok: {Sv.Spirv.Driver.groups(d) == k : Word(16n)}) ->
  Outcomes(Sv.Spirv.run(f, w, i, rs, d), tr):
  match d of ok:
    case Sv.Spirv.Driver{+m0, +grows, +acc, +turns, +k0, +order} em ek:
      %Equal.sym(Word(64n), m0, m, em) : Outcomes(Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{_, grows, acc, turns, k0, order}), tr)
      %Equal.sym(Word(16n), k0, k, ek) : Outcomes(Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, acc, turns, _, order}), tr)
      fine.step(c, w, i, rs, tr, m, grows, acc, turns, k, order, f0, f, q, e(grows, acc, turns, order))

def fine.end(+c: Rup.Source, +w: Bytes(), +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace,
  +m: Word(64n), +k: Word(16n), +f0: Nat,
  q: @+m: Word(64n) -> @+oks: List<&2, Bool> -> Co.Says(Low.src(f0, c, i, rs, m, oks), tr),
  h: &f: Nat -> Ends(c, w, i, rs, m, k, f0, f)) -> Kinds(w, i, rs, tr, m, k):
  (+f, e) = h
  (f, d => of => ok => fine.driver(c, w, i, rs, tr, m, k, f0, f, q, e, d, of, ok))

def fine.of(+c: Rup.Source, +most: U32, +w: Bytes(), made: {Ls.Source.bytes(c, most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>},
  +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace, +m: Word(64n), +k: Word(16n),
  v: Valued(c), h: Runs(c, i, rs, tr)) -> Kinds(w, i, rs, tr, m, k):
  (+ds, val) = v
  (+f0, q) = h
  fine.end(c, w, i, rs, tr, m, k, f0, q, Ls.a_run_ends_when_its_program_does(c, ds, most, w, val, made, f0, i, rs, m, k))

def fine.prog(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hs.ok: Pr.Homes.are_ok(n, ds, hs),
  +ok: {Fs.Prog.is_ok(Pr.Book.prog(n, ds, hs)) == True{} : Bool}, +most: U32, +w: Bytes(),
  +made: {Ls.Source.bytes(Ss.Prog.source(Pr.Book.prog(n, ds, hs)), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> Fine(w, Some{ds}):
  i => rs => ns => tr => m => k => h =>
    fine.of(Ss.Prog.source(Pr.Book.prog(n, ds, hs)), most, w, made, i, rs, tr, m, k,
      valid(Pr.Book.prog(n, ds, hs), ok), complete(n, ds, hs, hs.ok, ok, i, rs, ns, tr, h))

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

def low.all(+p: Fs.Prog, +i: Bytes(), +rs: List<&2, Bytes()>, +m: Word(64n), +tr: Sn.Session.Trace,
  no: @+f: Nat -> {Low(f, p, i, An.used(rs, An.reqs(tr)), m, Nil{}) != Nt.End.memory{} : Nt.End},
  h: Runs(Ss.Prog.source(p), i, An.used(rs, An.reqs(tr)), tr)) -> Enough(Ss.Prog.source(p), i, rs, m, tr):
  (+f, q) = h
  (f, An.same.run(f, Rup.Source.program(Ss.Prog.source(p)), i, rs, Ls.Pages(m), Nil{}, tr,
    Me.decide(Low(f, p, i, An.used(rs, An.reqs(tr)), m, Nil{}), tr, q(m, Nil{}), no(f))))

def never(+p: Fs.Prog, +ok: {Fs.Prog.is_ok(p) == True{} : Bool}, +i: Bytes(), +us: List<&2, Bytes()>, +k: Nat,
  said: {Ss.End.is_said(Fs.Flow.run(k, p, i, us)) == True{} : Bool}, +m: Word(64n),
  big: Li.Le(Ss.Need.words(Fs.Flow.words(k, p, i, us), Nat.max(Fs.Prog.room(p, i, us), U32.to_nat(262144)), U32.to_nat(1051000)), Nat.mul(Ls.Pages(m), Nt.Page.words()))) ->
  @+f: Nat -> {Low(f, p, i, us, m, Nil{}) != Nt.End.memory{} : Nt.End}:
  f => Ss.a_run_has_enough_memory(p, ok, i, us, k, said, Ls.Pages(m), pages.fit(m),
    Me.le.to(Ss.Need.words(Fs.Flow.words(k, p, i, us), Nat.max(Fs.Prog.room(p, i, us), U32.to_nat(262144)), U32.to_nat(1051000)), Nat.mul(Ls.Pages(m), Nt.Page.words()), big), f)

def enough.at(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hs.ok: Pr.Homes.are_ok(n, ds, hs),
  +ok: {Fs.Prog.is_ok(Pr.Book.prog(n, ds, hs)) == True{} : Bool}, +i: Bytes(), +rs: List<&2, Bytes()>, +ns: List<&2, Nat>, +tr: Sn.Session.Trace,
  +m: Word(64n), +g: {Sn.Session.gives.of(Some{ds}, ns, i, An.used(rs, An.reqs(tr))) == Some{tr} : Maybe<&2, Sn.Session.Trace>},
  +L: Nat, +e: {Sn.Session.largest.of(Some{ds}, ns, i, An.used(rs, An.reqs(tr))) == L : Nat},
  hi: An.Few(Con{i, An.used(rs, An.reqs(tr))}, L),
  big: Li.Le(Nat.add(Nat.mul(64n, Nat.add(Pg.Form.size.defs(ds), L)), 16777216n), Nat.mul(65536n, Ls.Pages(m))),
  h: &k: Nat -> {Fs.Flow.run(k, Pr.Book.prog(n, ds, hs), i, An.used(rs, An.reqs(tr))) == Nu.Trace.end(tr) : Nt.End}) ->
  Enough(Ss.Prog.source(Pr.Book.prog(n, ds, hs)), i, rs, m, tr):
  (+k, r) = h
  +p = Pr.Book.prog(n, ds, hs)
  +us = An.used(rs, An.reqs(tr))
  Me.ran(Fs.Flow.run(k, p, i, us), tr, Enough(Ss.Prog.source(p), i, rs, m, tr), r, s => q =>
    low.all(p, i, rs, m, tr,
      never(p, ok, i, us, k, s, m,
        Me.book.need(n, ds, hs, hs.ok, i, us, ns, tr, g, L, e, hi, k, Ls.Pages(m), big, Pr.prog.words(n, ds, hs, hs.ok, i, us, k))),
      flow.low(p, ok, i, us, tr, (k, q))))

def enough.used(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hs.ok: Pr.Homes.are_ok(n, ds, hs),
  +ok: {Fs.Prog.is_ok(Pr.Book.prog(n, ds, hs)) == True{} : Bool}, +i: Bytes(), +rs: List<&2, Bytes()>, +ns: List<&2, Nat>, +tr: Sn.Session.Trace, +m: Word(64n),
  big: Li.Le(Nat.add(Nat.mul(64n, Nat.add(Pg.Form.size.defs(ds), Sn.Session.largest.of(Some{ds}, ns, i, rs))), 16777216n), Nat.mul(65536n, Ls.Pages(m))),
  u: An.Used(ds, ns, i, rs, An.used(rs, An.reqs(tr)), tr)) -> Enough(Ss.Prog.source(Pr.Book.prog(n, ds, hs)), i, rs, m, tr):
  (+g, (+e, hi)) = u
  enough.at(n, ds, hs, hs.ok, ok, i, rs, ns, tr, m, g, Sn.Session.largest.of(Some{ds}, ns, i, rs), e, hi, big,
    Co.eval.flow(n, ds, hs, hs.ok, i, An.used(rs, An.reqs(tr)), ns, tr, g))

def enough(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hs.ok: Pr.Homes.are_ok(n, ds, hs),
  +ok: {Fs.Prog.is_ok(Pr.Book.prog(n, ds, hs)) == True{} : Bool}, +i: Bytes(), +rs: List<&2, Bytes()>, +ns: List<&2, Nat>, +tr: Sn.Session.Trace, +m: Word(64n),
  h: {Sn.Session.gives.of(Some{ds}, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>},
  big: Li.Le(Nat.add(Nat.mul(64n, Nat.add(Pg.Form.size.defs(ds), Sn.Session.largest.of(Some{ds}, ns, i, rs))), 16777216n), Nat.mul(65536n, Ls.Pages(m)))) ->
  Enough(Ss.Prog.source(Pr.Book.prog(n, ds, hs)), i, rs, m, tr):
  enough.used(n, ds, hs, hs.ok, ok, i, rs, ns, tr, m, big, An.eval.used(ds, ns, i, rs, tr, h))

def ended(-e: Nt.End, +tr: Sn.Session.Trace, -G: Type, r: {e == Nu.Trace.end(tr) : Nt.End},
  f: @k: {Ls.End.is_known(e) == True{} : Bool} -> @s: {Ls.End.outcome(e) == Sp.Outcome.of(tr) : Sv.Spirv.Outcome} -> G) -> G:
  Co.use(@k: {Ls.End.is_known(e) == True{} : Bool} -> @s: {Ls.End.outcome(e) == Sp.Outcome.of(tr) : Sv.Spirv.Outcome} -> G, G,
    (%Equal.sym(Nt.End, e, Nu.Trace.end(tr), r) : @f: (@k: {Ls.End.is_known(_) == True{} : Bool} -> @s: {Ls.End.outcome(_) == Sp.Outcome.of(tr) : Sv.Spirv.Outcome} -> G) -> G;
     f => f(known.tr(tr), outcome.tr(tr)) : @f: (@k: {Ls.End.is_known(e) == True{} : Bool} -> @s: {Ls.End.outcome(e) == Sp.Outcome.of(tr) : Sv.Spirv.Outcome} -> G) -> G), f)

def Kept(-w: Bytes(), +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace, +m: Word(64n), +k: Word(16n)) -> Type:
  Sigma<Nat, f => @+d: Sv.Spirv.Driver -> @of: {Sv.Spirv.Driver.pages(d) == m : Word(64n)} ->
    @ok: {Sv.Spirv.Driver.groups(d) == k : Word(16n)} -> @open: {Sv.Spirv.Driver.is_open(d) == True{} : Bool} ->
    {Sv.Spirv.run(f, w, i, rs, d) == Sp.Outcome.of(tr) : Sv.Spirv.Outcome}>

def holds.driver(+c: Rup.Source, +w: Bytes(), +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace,
  +m: Word(64n), +k: Word(16n), +f0: Nat, +f: Nat,
  s: {Ls.End.outcome(Low.src(f0, c, i, rs, m, Nil{})) == Sp.Outcome.of(tr) : Sv.Spirv.Outcome},
  e: @+grows: List<&2, Maybe<&2, Nat>> -> @+turns: List<&2, Nat> -> @+order: List<&2, Nat> ->
     @grants: {Sv.Spirv.grants(grows) == True{} : Bool} ->
     {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Ls.End.outcome(Low.src(f0, c, i, rs, m, Nil{})) : Sv.Spirv.Outcome},
  d: Sv.Spirv.Driver, of: {Sv.Spirv.Driver.pages(d) == m : Word(64n)}, ok: {Sv.Spirv.Driver.groups(d) == k : Word(16n)},
  +open: {Sv.Spirv.Driver.is_open(d) == True{} : Bool}) ->
  {Sv.Spirv.run(f, w, i, rs, d) == Sp.Outcome.of(tr) : Sv.Spirv.Outcome}:
  match d of ok open:
    case Sv.Spirv.Driver{+m0, +grows, +acc, +turns, +k0, +order} em ek +eop:
      +eacc : {acc == True{} : Bool} = Wk.and.l(acc, Sv.Spirv.grants(grows), eop)
      +egr : {Sv.Spirv.grants(grows) == True{} : Bool} = Wk.and.r(acc, Sv.Spirv.grants(grows), eop)
      %Equal.sym(Word(64n), m0, m, em) : {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{_, grows, acc, turns, k0, order}) == Sp.Outcome.of(tr) : Sv.Spirv.Outcome}
      %Equal.sym(Bool, acc, True{}, eacc) : {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, _, turns, k0, order}) == Sp.Outcome.of(tr) : Sv.Spirv.Outcome}
      %Equal.sym(Word(16n), k0, k, ek) : {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, _, order}) == Sp.Outcome.of(tr) : Sv.Spirv.Outcome}
      Equal.trans(Sv.Spirv.Outcome,
        Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}),
        Ls.End.outcome(Low.src(f0, c, i, rs, m, Nil{})),
        Sp.Outcome.of(tr),
        e(grows, turns, order, egr), s)

def holds.end(+c: Rup.Source, +w: Bytes(), +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace,
  +m: Word(64n), +k: Word(16n), +f0: Nat,
  s: {Ls.End.outcome(Low.src(f0, c, i, rs, m, Nil{})) == Sp.Outcome.of(tr) : Sv.Spirv.Outcome},
  h: &f: Nat -> @+grows: List<&2, Maybe<&2, Nat>> -> @+turns: List<&2, Nat> -> @+order: List<&2, Nat> ->
     @grants: {Sv.Spirv.grants(grows) == True{} : Bool} ->
     {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, True{}, turns, k, order}) == Ls.End.outcome(Low.src(f0, c, i, rs, m, Nil{})) : Sv.Spirv.Outcome}) ->
  Kept(w, i, rs, tr, m, k):
  (+f, e) = h
  (f, d => of => ok => open => holds.driver(c, w, i, rs, tr, m, k, f0, f, s, e, d, of, ok, open))

def holds.of(+c: Rup.Source, +most: U32, +w: Bytes(), made: {Ls.Source.bytes(c, most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>},
  +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace, +m: Word(64n), +k: Word(16n),
  frames_fit: {Nat.is_le(U32.to_nat(Lk.Frames.pages(U32.from_nat(Lk.Bodies.top(Ls.Source.bodies(c), 8n)))), Ls.Pages(m)) == True{} : Bool},
  v: Valued(c), h: &f0: Nat -> {Low.src(f0, c, i, rs, m, Nil{}) == Nu.Trace.end(tr) : Nt.End}) -> Kept(w, i, rs, tr, m, k):
  (+ds, val) = v
  (+f0, r) = h
  ended(Low.src(f0, c, i, rs, m, Nil{}), tr, Kept(w, i, rs, tr, m, k), r,
    known => s => holds.end(c, w, i, rs, tr, m, k, f0, s,
      Ls.a_run_ends_with_enough_memory(c, ds, most, w, val, made, f0, i, rs, m, k, frames_fit, known)))

def le.add.drop(+a: Nat, +b: Nat, +c: Nat, h: {Nat.is_le(Nat.add(a, b), c) == True{} : Bool}) -> {Nat.is_le(a, c) == True{} : Bool}:
  Li.lin([a, b, c], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.v{0n}, Li.Ex.v{2n}, {==}, (h, {==}))

def holds.low(+p: Fs.Prog, +ok: {Fs.Prog.is_ok(p) == True{} : Bool}, +most: U32, +w: Bytes(),
  made: {Ls.Source.bytes(Ss.Prog.source(p), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>},
  +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace, +m: Word(64n), +k: Word(16n),
  frames_fit: {Nat.is_le(U32.to_nat(Lk.Frames.pages(U32.from_nat(Lk.Bodies.top(Ls.Source.bodies(Ss.Prog.source(p)), 8n)))), Ls.Pages(m)) == True{} : Bool},
  h: Enough(Ss.Prog.source(p), i, rs, m, tr)) -> Kept(w, i, rs, tr, m, k):
  holds.of(Ss.Prog.source(p), most, w, made, i, rs, tr, m, k, frames_fit, valid(p, ok), h)

def big.drop(+s: Nat, +l: Nat, +b: Nat, +y: Nat,
  big: {Nat.is_le(Nat.add(Nat.add(Nat.mul(64n, Nat.add(s, l)), b), Nat.mul(960n, s)), Nat.mul(65536n, y)) == True{} : Bool}) ->
  Li.Le(Nat.add(Nat.mul(64n, Nat.add(s, l)), b), Nat.mul(65536n, y)):
  Me.le.of(Nat.add(Nat.mul(64n, Nat.add(s, l)), b), Nat.mul(65536n, y),
    le.add.drop(Nat.add(Nat.mul(64n, Nat.add(s, l)), b), Nat.mul(960n, s), Nat.mul(65536n, y), big))

def holds.prog(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hs.ok: Pr.Homes.are_ok(n, ds, hs),
  +ok: {Fs.Prog.is_ok(Pr.Book.prog(n, ds, hs)) == True{} : Bool}, +most: U32, +w: Bytes(),
  +made: {Ls.Source.bytes(Ss.Prog.source(Pr.Book.prog(n, ds, hs)), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>},
  frames_fit: @+m: Word(64n) -> @+L: Nat ->
    {Nat.is_le(Nat.add(Nat.add(Nat.mul(64n, Nat.add(Pg.Form.size.defs(ds), L)), 16777216n), Nat.mul(960n, Pg.Form.size.defs(ds))), Nat.mul(65536n, Ls.Pages(m))) == True{} : Bool} ->
    {Nat.is_le(U32.to_nat(Lk.Frames.pages(U32.from_nat(Lk.Bodies.top(Ls.Source.bodies(Ss.Prog.source(Pr.Book.prog(n, ds, hs))), 8n)))), Ls.Pages(m)) == True{} : Bool}) ->
  Holds(w, Some{ds}):
  i => rs => ns => tr => m => k => h => +big =>
    holds.low(Pr.Book.prog(n, ds, hs), ok, most, w, made, i, rs, tr, m, k,
      frames_fit(m, Sn.Session.largest.of(Some{ds}, ns, i, rs), big),
      enough(n, ds, hs, hs.ok, ok, i, rs, ns, tr, m, h,
        big.drop(Pg.Form.size.defs(ds), Sn.Session.largest.of(Some{ds}, ns, i, rs), 16777216n, Ls.Pages(m), big)))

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

# Programs that end at once
# -------------------------

def status.is(none: Bool, +tr: Sn.Session.Trace, -X: Type, h: {Ss.Status.end(none) == Nu.Trace.end(tr) : Nt.End}) -> X:
  match none:
    case True{}:
      An.end.no(X, tr, Nt.End.none{}, {==}, h)
    case False{}:
      An.end.no(X, tr, Nt.End.memory{}, {==}, h)

def status.never(-e: Nt.End, +none: Bool, +tr: Sn.Session.Trace, -X: Type,
  d: {e == Ss.Status.end(none) : Nt.End} | {e == Nt.End.memory{} : Nt.End} | {e == Nt.End.more{} : Nt.End},
  h: {e == Nu.Trace.end(tr) : Nt.End}) -> X:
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

def quits.run(-c: Rup.Source, -none: Bool, -i: Bytes(), -rs: List<&2, Bytes()>, -f: Nat, -m: Word(64n), -oks: List<&2, Bool>,
  h: {Nt.Program.run(f, Rup.Source.program(c), i, rs, Ls.Pages(m), oks) == Ss.Status.end(none) : Nt.End} |
    {Nt.Program.run(f, Rup.Source.program(c), i, rs, Ls.Pages(m), oks) == Nt.End.memory{} : Nt.End} |
    {Nt.Program.run(f, Rup.Source.program(c), i, rs, Ls.Pages(m), oks) == Nt.End.more{} : Nt.End}) ->
  Quits(Low.src(f, c, i, rs, m, oks), none):
  h

def status.only(+none: Bool, +i: Bytes(), +rs: List<&2, Bytes()>, +f: Nat, +m: Word(64n), +oks: List<&2, Bool>) ->
  Quits(Low.src(f, Ss.Status.source(none), i, rs, m, oks), none):
  quits.run(Ss.Status.source(none), none, i, rs, f, m, oks, Ss.a_status_ends_only_so(none, i, rs, f, Ls.Pages(m), pages.fit(m), oks))

def quits.in(+none: Bool, +c: Rup.Source, +i: Bytes(), +rs: List<&2, Bytes()>, +m: Word(64n), +o: Sv.Spirv.Outcome, +tr: Sn.Session.Trace, -X: Type,
  only: @+f0: Nat -> @+oks: List<&2, Bool> -> Quits(Low.src(f0, c, i, rs, m, oks), none),
  again: @+f0: Nat -> @+oks: List<&2, Bool> -> Quits(Low.src(f0, c, i, rs, m, oks), none),
  h: {o == Sp.Outcome.of(tr) : Sv.Spirv.Outcome},
  q: Sigma<Nat, f0 => Sigma<List<&2, Bool>, oks => Only(Low.src(f0, c, i, rs, m, oks), o)>>) -> X:
  (+f0, (+oks, d)) = q
  status.never(Low.src(f0, c, i, rs, m, oks), none, tr, X, only(f0, oks),
    only.said(Low.src(f0, c, i, rs, m, oks), o, tr, d, k => not.wrong(Low.src(f0, c, i, rs, m, oks), none, again(f0, oks), k), h))

def quits.at(+none: Bool, +c: Rup.Source, +most: U32, +w: Bytes(),
  q: {Ls.Source.bytes(c, most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}, +ds: List<&2, Nat>,
  val: {Nt.Program.is_valid(Rup.Source.program(c), ds) == True{} : Bool},
  +f: Nat, +i: Bytes(), +rs: List<&2, Bytes()>, d: Sv.Spirv.Driver, +tr: Sn.Session.Trace, -X: Type,
  only: @+f0: Nat -> @+m: Word(64n) -> @+oks: List<&2, Bool> -> Quits(Low.src(f0, c, i, rs, m, oks), none),
  again: @+f0: Nat -> @+m: Word(64n) -> @+oks: List<&2, Bool> -> Quits(Low.src(f0, c, i, rs, m, oks), none),
  h: {Sv.Spirv.run(f, w, i, rs, d) == Sp.Outcome.of(tr) : Sv.Spirv.Outcome}) -> X:
  match d:
    case Sv.Spirv.Driver{+m, +grows, +acc, +turns, +k, +order}:
      quits.in(none, c, i, rs, m, Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, acc, turns, k, order}), tr, X,
        f0 => oks => only(f0, m, oks), f0 => oks => again(f0, m, oks), h,
        Ls.a_run_ends_only_as_its_program_does(c, ds, most, w, val, q, f, i, rs, m, grows, acc, turns, k, order))

def status.right.of(+none: Bool, +most: U32, +w: Bytes(),
  +q: {Ls.Source.bytes(Ss.Status.source(none), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>},
  -r: Maybe<List<&2, Bk.Def>>, v: Valued(Ss.Status.source(none))) -> Right(w, r):
  (+ds, val) = v
  f => i => rs => d => tr => h =>
    quits.at(none, Ss.Status.source(none), most, w, q, ds, val, f, i, rs, d, tr,
      Sigma<List<&2, Nat>, ns => {Sn.Session.gives.of(r, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>,
      f0 => m => oks => status.only(none, i, rs, f0, m, oks),
      f0 => m => oks => status.only(none, i, rs, f0, m, oks), h)

def status.right(+none: Bool, +most: U32, +w: Bytes(),
  +q: {Ls.Source.bytes(Ss.Status.source(none), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>},
  -r: Maybe<List<&2, Bk.Def>>) -> Right(w, r):
  status.right.of(none, most, w, q, r, valued(Ss.Status.source(none), Ss.a_status_is_valid(none)))

def status.says(-e: Nt.End, +tr: Sn.Session.Trace, d: {e == Ss.Status.end(False{}) : Nt.End} | {e == Nt.End.memory{} : Nt.End}) -> Co.Says(e, tr):
  match d:
    case Inl{a}:
      Inr{a}
    case Inr{a}:
      Inr{a}

def status.runs(+c: Rup.Source, +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace,
  h: &n: Nat -> @+max: Nat -> @few: Ss.Pages.fit(max) -> @+oks: List<&2, Bool> ->
    {Nt.Program.run(n, Rup.Source.program(c), i, rs, max, oks) == Ss.Status.end(False{}) : Nt.End} |
    {Nt.Program.run(n, Rup.Source.program(c), i, rs, max, oks) == Nt.End.memory{} : Nt.End}) -> Runs(c, i, rs, tr):
  (+n, q) = h
  (n, m => oks => status.says(Low.src(n, c, i, rs, m, oks), tr, q(Ls.Pages(m), pages.fit(m), oks)))

def status.fine(+most: U32, +w: Bytes(),
  +q: {Ls.Source.bytes(Ss.Status.source(False{}), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>},
  -r: Maybe<List<&2, Bk.Def>>) -> Fine(w, r):
  i => rs => ns => tr => m => k => h =>
    fine.of(Ss.Status.source(False{}), most, w, q, i, rs, tr, m, k,
      valued(Ss.Status.source(False{}), Ss.a_status_is_valid(False{})), status.runs(Ss.Status.source(False{}), i, rs, tr, Ss.a_status_ends(False{}, i, rs)))

def status.inside.of(+none: Bool, +c: Rup.Source, +most: U32, +w: Bytes(),
  +q: {Ls.Source.bytes(c, most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>},
  v: Valued(c),
  only: @+i: Bytes() -> @+rs: List<&2, Bytes()> -> @+m: Word(64n) -> @+f0: Nat -> @+oks: List<&2, Bool> -> Quits(Low.src(f0, c, i, rs, m, oks), none)) -> Inside(w):
  inside.of(c, most, w, q, v,
    i => rs => m => f0 => oks => k => not.wrong(Low.src(f0, c, i, rs, m, oks), none, only(i, rs, m, f0, oks), k))

def status.inside(+none: Bool, +most: U32, +w: Bytes(),
  +q: {Ls.Source.bytes(Ss.Status.source(none), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) -> Inside(w):
  status.inside.of(none, Ss.Status.source(none), most, w, q, valued(Ss.Status.source(none), Ss.a_status_is_valid(none)),
    i => rs => m => f0 => oks => status.only(none, i, rs, f0, m, oks))
