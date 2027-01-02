# Naive: the laws of sessions
# ===========================
#
# Turn by turn, from the lemmas on one turn (turn.bend) and on its end (request.bend).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../../Session/impl.bend as Sn
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../impl.bend as Nv
import ../spec.bend as Sp
import ../turns.bend as Nu
import ./kit.bend as K
import ../../../Shared/proofs/kit.bend as Kt
import ../../../Shared/proofs/lin.bend as L
import ./size.bend as Si
import ./peak.bend as Pk
import ./eval.bend as E
import ./fwd.bend as Fw
import ./turn.bend as Tn
import ./request.bend as Rq
import ./final.bend as Fi
import ../../../Shared/proofs/split.bend as By

# where Eval's run is after m steps from t, as a step of a session
def At(+ds: List<&2, Bk.Def>, +m: Nat, t: Bk.Term) -> Maybe<&2, Sn.Session.Step>:
  Sn.Session.step_of(ds, El.Eval.steps(m, ds, t))

# a value of Eval is what it is as a step
def at.val(+ds: List<&2, Bk.Def>, -m: Nat, -t: Bk.Term, +u: Bk.Term, e: {El.Eval.steps(m, ds, t) == Some{u} : Maybe<Bk.Term>}, hv: E.Vl(ds, u)) -> {At(ds, m, t) == Sn.Session.unstep(u) : Maybe<&2, Sn.Session.Step>}:
  %Equal.sym(Maybe<Bk.Term>, El.Eval.steps(m, ds, t), Some{u}, e) : {Sn.Session.step_of(ds, _) == Sn.Session.unstep(u) : Maybe<&2, Sn.Session.Step>}
  %Equal.sym(Bool, El.Eval.vals(ds, u, False{}), True{}, hv) : {Sn.Session.step_of.if(_, u) == Sn.Session.unstep(u) : Maybe<&2, Sn.Session.Step>}
  {==}

# What K says, Eval says
# ----------------------

# Eval's run from t ends a turn as T does, when T is a result or a request
def Snd(+ds: List<&2, Bk.Def>, +t: Bk.Term, T: Nu.Turn) -> Data:
  match T:
    case Nu.Turn.halt{o}:
      Sigma<&2, &2, Nat, m => {At(ds, m, t) == Some{Sn.Session.Step.halt{o}} : Maybe<&2, Sn.Session.Step>}>
    case Nu.Turn.ask{r, k}:
      Sigma<&2, &2, Nat, m => Sigma<&2, &2, Bk.Term, tk => K.P2({At(ds, m, t) == Some{Sn.Session.Step.do{r, tk}} : Maybe<&2, Sn.Session.Step>}, Tn.Of(ds, k, tk))>>
    case _:
      Rq.Tt()

def snd.rel(+ds: List<&2, Bk.Def>, +t: Bk.Term, +m: Nat, T: Nu.Turn, s: Maybe<&2, Sn.Session.Step>, +e: {At(ds, m, t) == s : Maybe<&2, Sn.Session.Step>}, h: Rq.TurnRel(ds, T, s)) -> Snd(ds, t, T):
  match T s:
    case Nu.Turn.halt{o} Some{Sn.Session.Step.halt{p}}:
      (m, (%Equal.sym(List<&2, Word(8n)>, o, p, h) : {At(ds, m, t) == Some{Sn.Session.Step.halt{_}} : Maybe<&2, Sn.Session.Step>}; e : {At(ds, m, t) == Some{Sn.Session.Step.halt{o}} : Maybe<&2, Sn.Session.Step>}))
    case Nu.Turn.ask{r, _} Some{Sn.Session.Step.do{p, +tk}}:
      (hr, ho) = h
      (m, tk, (%Equal.sym(List<&2, Word(8n)>, r, p, hr) : {At(ds, m, t) == Some{Sn.Session.Step.do{_, tk}} : Maybe<&2, Sn.Session.Step>}; e : {At(ds, m, t) == Some{Sn.Session.Step.do{r, tk}} : Maybe<&2, Sn.Session.Step>}), ho)
    case Nu.Turn.none{} None{}:
      {==}
    case Nu.Turn.halt{_} None{}:
      Empty.absurd(Snd(ds, t, T), h)
    case Nu.Turn.halt{_} Some{Sn.Session.Step.do{_, _}}:
      Empty.absurd(Snd(ds, t, T), h)
    case Nu.Turn.ask{_, _} None{}:
      Empty.absurd(Snd(ds, t, T), h)
    case Nu.Turn.ask{_, _} Some{Sn.Session.Step.halt{_}}:
      Empty.absurd(Snd(ds, t, T), h)
    case Nu.Turn.none{} Some{_}:
      {==}
    case Nu.Turn.wrong{} _:
      {==}
    case Nu.Turn.more{} _:
      {==}

def snd.val(+ds: List<&2, Bk.Def>, +t: Bk.Term, +v: Cd.Val, h: Sigma<&2, &2, Bk.Term, u => K.P2(Tn.Gets(ds, t, u), Tn.Of(ds, v, u))>) -> Snd(ds, t, Nu.Val.turn(v)):
  (+u, (+m, em), +hv) = h
  snd.rel(ds, t, m, Nu.Val.turn(v), Sn.Session.unstep(u), at.val(ds, m, t, u, em, Tn.vl(ds, v, u, hv)), Rq.ends(ds, v, u, hv))

def snd(+ds: List<&2, Bk.Def>, +s: Cd.Step, +t: Bk.Term, +h: Tn.Same(ds, Nil{}, s, t), +n: Nat) -> Snd(ds, t, Nu.Step.turn(Cd.State.run(n, Nv.Book.code(ds), s))):
  {\{Cd.Step.next: _ => e2 => {==}; \{Cd.Step.done: +v => e2 => snd.val(ds, t, v, Tn.sound(ds, s, t, h, n, v, e2)); \{Cd.Step.stuck: e2 => {==}; \{Cd.Step.wrong: e2 => {==}; \{}}}}} : @r2: Cd.Step -> @e2: {Cd.State.run(n, Nv.Book.code(ds), s) == r2 : Cd.Step} -> Snd(ds, t, Nu.Step.turn(r2))}(Cd.State.run(n, Nv.Book.code(ds), s), {==})

# Traces
# ------

def tr.of(e: Nt.End) -> Maybe<&2, Sn.Session.Trace>:
  match e:
    case Nt.End.halt{rs, o}:
      Some{Sn.Session.Trace.halt{rs, o}}
    case Nt.End.yield{rs}:
      Some{Sn.Session.Trace.yield{rs}}
    case _:
      None{}

def tr.end(tr: Sn.Session.Trace) -> {tr.of(Nu.Trace.end(tr)) == Some{tr} : Maybe<&2, Sn.Session.Trace>}:
  match tr:
    case Sn.Session.Trace.halt{_, _}:
      {==}
    case Sn.Session.Trace.yield{_}:
      {==}

def tr.no(-X: Type, -tr: Sn.Session.Trace, e: {None{} == Some{tr} : Maybe<&2, Sn.Session.Trace>}) -> X:
  K.ff(X, Equal.cong(Maybe<&2, Sn.Session.Trace>, Bool, z => By.maybe(Sn.Session.Trace, z, m => Bool, False{}, _ => True{}), None{}, Some{tr}, e))

def Cons(-q: List<&2, Word(8n)>, -m: Maybe<&2, Sn.Session.Trace>, -tr: Sn.Session.Trace) -> Data:
  Sigma<&2, &2, Sn.Session.Trace, p => K.P2({m == Some{p} : Maybe<&2, Sn.Session.Trace>}, {Sn.Session.trace.cons(q, Some{p}) == Some{tr} : Maybe<&2, Sn.Session.Trace>})>

def cons.inv(-q: List<&2, Word(8n)>, m: Maybe<&2, Sn.Session.Trace>, -tr: Sn.Session.Trace, h: {Sn.Session.trace.cons(q, m) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) -> Cons(q, m, tr):
  match m:
    case None{}:
      tr.no(Cons(q, m, tr), tr, h)
    case Some{+p}:
      (p, {==}, h)

# Eval gives the trace tr from t on, for the answers rs
def Ok(+ds: List<&2, Bk.Def>, +rs: List<&2, List<&2, Word(8n)>>, +t: Bk.Term, -tr: Sn.Session.Trace) -> Data:
  Sigma<&2, &2, Nat, m => Sigma<&2, &2, List<&2, Nat>, ns => {Sn.Session.gives.turn(ds, rs, At(ds, m, t), ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>>

# K: the turns after the answer r, when the turn before asked for q
def Next(+ds: List<&2, Bk.Def>, +n: Nat, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, k: Cd.Val) -> Maybe<&2, Sn.Session.Trace>:
  tr.of(Nu.Book.turns(rest, Nu.Book.turn(n, ds, Some{k}, r), n, ds))

# the start of the turn that calls k with the answer r
def next.same(+ds: List<&2, Bk.Def>, -k: Cd.Val, -tk: Bk.Term, +r: List<&2, Word(8n)>, +ho: Tn.Of(ds, k, tk)) -> Tn.Same(ds, Nil{}, Nu.Turn.start(Some{k}, ds, r), Sn.Session.resume(tk, r)):
  Tn.call(ds, k, tk, Sp.Val.of(Pg.Program.bytes(r)), Pg.Program.bytes(r), ho, Tn.input(ds, r))

def sound.go(rs: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +n: Nat, T: Nu.Turn, +t: Bk.Term, hT: Snd(ds, t, T), -tr: Sn.Session.Trace, h: {tr.of(Nu.Book.turns(rs, T, n, ds)) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) -> Ok(ds, rs, t, tr):
  match rs T:
    case Nil{} Nu.Turn.halt{o}:
      (+m, e) = hT
      (m, rs, (%Equal.sym(Maybe<&2, Sn.Session.Step>, At(ds, m, t), Some{Sn.Session.Step.halt{o}}, e) : {Sn.Session.gives.turn(ds, rs, _, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}; h
        : {Sn.Session.gives.turn(ds, rs, At(ds, m, t), rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}))
    case Con{+r, +rest} Nu.Turn.halt{o}:
      (+m, e) = hT
      (m, Nil{}, (%Equal.sym(Maybe<&2, Sn.Session.Step>, At(ds, m, t), Some{Sn.Session.Step.halt{o}}, e) : {Sn.Session.gives.turn(ds, rs, _, Nil{}) == Some{tr} : Maybe<&2, Sn.Session.Trace>}; h
        : {Sn.Session.gives.turn(ds, rs, At(ds, m, t), Nil{}) == Some{tr} : Maybe<&2, Sn.Session.Trace>}))
    case Nil{} Nu.Turn.ask{q, _}:
      (+m, +tk, e, _) = hT
      (m, rs, (%Equal.sym(Maybe<&2, Sn.Session.Step>, At(ds, m, t), Some{Sn.Session.Step.do{q, tk}}, e) : {Sn.Session.gives.turn(ds, rs, _, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}; h
        : {Sn.Session.gives.turn(ds, rs, At(ds, m, t), rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}))
    case Con{+r, +rest} Nu.Turn.ask{+q, +k}:
      +X = Nu.Book.turns(rest, Nu.Book.turn(n, ds, Some{k}, r), n, ds)
      {\{Tuple: +m3 => \{Tuple: +tk2 => \{Tuple: e3 => +ho2 => \{Tuple: p2 => \{Tuple: g3 => c => {\{Tuple: +m2 => \{Tuple: +ns => g2 => (m3, Con{m2, ns}, (%Equal.sym(Maybe<&2, Sn.Session.Step>, At(ds, m3, t), Some{Sn.Session.Step.do{q, tk2}}, e3) : {Sn.Session.gives.turn(ds, Con{r, rest}, _, Con{m2, ns}) == Some{tr} : Maybe<&2, Sn.Session.Trace>}; (%Equal.sym(Maybe<&2, Sn.Session.Trace>, Sn.Session.gives.turn(ds, rest, At(ds, m2, Sn.Session.resume(tk2, r)), ns), Some{p2}, g2) : {Sn.Session.trace.cons(q, _) == Some{tr} : Maybe<&2, Sn.Session.Trace>}; c : {Sn.Session.gives.turn(ds, Con{r, rest}, Some{Sn.Session.Step.do{q, tk2}}, Con{m2, ns}) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) : {Sn.Session.gives.turn(ds, Con{r, rest}, At(ds, m3, t), Con{m2, ns}) == Some{tr} : Maybe<&2, Sn.Session.Trace>})); \{}}; \{}} : @h2: Ok(ds, rest, Sn.Session.resume(tk2, r), p2) -> Ok(ds, Con{r, rest}, t, tr)}(sound.go(rest, ds, n, Nu.Book.turn(n, ds, Some{k}, r), Sn.Session.resume(tk2, r), snd(ds, Nu.Turn.start(Some{k}, ds, r), Sn.Session.resume(tk2, r), next.same(ds, k, tk2, r, ho2), n), p2, g3)); \{}}; \{}}; \{}}; \{}}; \{}} : @hT2: Snd(ds, t, Nu.Turn.ask{q, k}) -> @hc2: Cons(q, Next(ds, n, r, rest, k), tr) -> Ok(ds, Con{r, rest}, t, tr)}(hT, cons.inv(q, Next(ds, n, r, rest, k), tr, (%{\{Nt.End.halt: _ => _ => {==}; \{Nt.End.yield: _ => {==}; \{Nt.End.memory: {==}; \{Nt.End.none: {==}; \{Nt.End.trap: {==}; \{Nt.End.wrong: {==}; \{Nt.End.more: {==}; \{}}}}}}}} : @e2: Nt.End -> {tr.of(Nt.End.after(q, e2)) == Sn.Session.trace.cons(q, tr.of(e2)) : Maybe<&2, Sn.Session.Trace>}}(X) : {_ == Some{tr} : Maybe<&2, Sn.Session.Trace>}; h : {Sn.Session.trace.cons(q, tr.of(X)) == Some{tr} : Maybe<&2, Sn.Session.Trace>})))
    case Nil{} Nu.Turn.none{}:
      tr.no(Ok(ds, rs, t, tr), tr, h)
    case Con{_, _} Nu.Turn.none{}:
      tr.no(Ok(ds, rs, t, tr), tr, h)
    case Nil{} Nu.Turn.wrong{}:
      tr.no(Ok(ds, rs, t, tr), tr, h)
    case Con{_, _} Nu.Turn.wrong{}:
      tr.no(Ok(ds, rs, t, tr), tr, h)
    case Nil{} Nu.Turn.more{}:
      tr.no(Ok(ds, rs, t, tr), tr, h)
    case Con{_, _} Nu.Turn.more{}:
      tr.no(Ok(ds, rs, t, tr), tr, h)

# the first turn
def snd0(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +n: Nat, r: Cd.Step, e: {Sp.Book.run(n, ds, i) == r : Cd.Step}) -> Snd(ds, Pg.Program.start(i), Nu.Step.turn(r)):
  match r:
    case Cd.Step.next{_}:
      {==}
    case Cd.Step.done{+v}:
      snd.val(ds, Pg.Program.start(i), v, Tn.sound(ds, Cd.State.run(2n, Nv.Book.code(ds), Sp.Book.begin(ds, i)), Pg.Program.start(i), Tn.first(ds, i), n, v, Fi.run0(i, ds, n, r, {==}, e)))
    case Cd.Step.stuck{}:
      {==}
    case Cd.Step.wrong{}:
      {==}

def sound.end(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, -tr: Sn.Session.Trace, h: Ok(ds, rs, Pg.Program.start(i), tr)) -> &ns: List<&2, Nat> -> {Sn.Session.gives.of(Some{ds}, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}:
  (+m, +ns, g) = h
  (Con{m, ns}, g)

def Nu.session.sound(ds, i, rs, n, tr, h):
  sound.end(ds, i, rs, tr, sound.go(rs, ds, n, Nu.Book.turn(n, ds, None{}, i), Pg.Program.start(i), snd0(ds, i, n, Sp.Book.run(n, ds, i), {==}), tr,
    (%Equal.sym(Nt.End, Nu.Book.session(n, ds, i, rs), Nu.Trace.end(tr), h) : {tr.of(_) == Some{tr} : Maybe<&2, Sn.Session.Trace>}; tr.end(tr) : {tr.of(Nu.Book.session(n, ds, i, rs)) == Some{tr} : Maybe<&2, Sn.Session.Trace>})))

# No turn goes wrong
# ------------------

def Fnd(+ds: List<&2, Bk.Def>, k: Maybe<&2, Cd.Val>) -> Data:
  match k:
    case None{}:
      Rq.Tt()
    case Some{f}:
      Sigma<&2, &2, Bk.Term, tf => Tn.Of(ds, f, tf)>

def waits.fnd(js: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, -k: Maybe<&2, Cd.Val>, w: Nu.Waits(js, k, ds)) -> Fnd(ds, k):
  match js:
    case Nil{}:
      %Equal.sym(Maybe<&2, Cd.Val>, k, None{}, w) : Fnd(ds, _)
      {==}
    case Con{+i, rest}:
      (+k0, +n, q, f, w0, e, ek) = w
      %Equal.sym(Maybe<&2, Cd.Val>, k, Some{f}, ek) : Fnd(ds, _)
      {\{Tuple: t => g => {\{Tuple: _ => \{Tuple: tk => \{Tuple: _ => ho => (tk, ho); \{}}; \{}}; \{}} : @h2: Snd(ds, t, Nu.Turn.ask{q, f}) -> Fnd(ds, Some{f})}((%e : Snd(ds, t, _); g : Snd(ds, t, Nu.Turn.ask{q, f}))); \{}} : @h3: Sigma<&2, &2, Bk.Term, t2 => Snd(ds, t2, Nu.Book.turn(n, ds, k0, i))> -> Fnd(ds, Some{f})}({\{None: h4 => (Pg.Program.start(i), snd0(ds, i, n, Sp.Book.run(n, ds, i), {==})); \{Some: +f2 => \{Tuple: +tf => +ho2 => (Sn.Session.resume(tf, i), snd(ds, Nu.Turn.start(Some{f2}, ds, i), Sn.Session.resume(tf, i), next.same(ds, f2, tf, i, ho2), n)); \{}}; \{}}} : @k2: Maybe<&2, Cd.Val> -> @h4: Fnd(ds, k2) -> Sigma<&2, &2, Bk.Term, t4 => Snd(ds, t4, Nu.Book.turn(n, ds, k2, i))>}(k0, waits.fnd(rest, ds, k0, w0)))

def never.of(+ds: List<&2, Bk.Def>, k: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +n: Nat, h: Fnd(ds, k), g: {Cd.State.run(n, Nv.Book.code(ds), Nu.Turn.start(k, ds, i)) == Cd.Step.wrong{} : Cd.Step}) -> Empty:
  match k:
    case None{}:
      Sp.naive.never_wrong(ds, i, n, g)
    case Some{+f}:
      (+tf, +ho) = h
      Tn.never_wrong(ds, Nu.Turn.start(k, ds, i), Sn.Session.resume(tf, i), next.same(ds, f, tf, i, ho), n, g)

def Nu.turn.never_wrong(ds, js, k, w, i, n, h):
  never.of(ds, k, i, n, waits.fnd(js, ds, k, w), h)

# What Eval says, K says
# ----------------------

# the run r of Eval as a step of a session: a value, or none
type AI<-ds: List<&2, Bk.Def>, -r: Maybe<Bk.Term>> is Data:
  AI.val{u: Bk.Term, e: {r == Some{u} : Maybe<Bk.Term>}, hv: E.Vl(ds, u)}
  AI.no{e: {Sn.Session.step_of(ds, r) == None{} : Maybe<&2, Sn.Session.Step>}}

def ai(r: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>) -> AI<ds, r>:
  match r:
    case None{}:
      AI.no{{==}}
    case Some{+u}:
      By.bool.of(El.Eval.vals(ds, u, False{}), b => AI<ds, Some{u}>, e => AI.val{u, {==}, e}, e => AI.no{(%Equal.sym(Bool, El.Eval.vals(ds, u, False{}), False{}, e) : {Sn.Session.step_of.if(_, u) == None{} : Maybe<&2, Sn.Session.Step>}; {==} : {Sn.Session.step_of(ds, Some{u}) == None{} : Maybe<&2, Sn.Session.Step>})})

# no trace comes after a step that is none
def gives.no(rs: List<&2, List<&2, Word(8n)>>, -X: Type, -ds: List<&2, Bk.Def>, -s: Maybe<&2, Sn.Session.Step>, -ns: List<&2, Nat>, -tr: Sn.Session.Trace, e: {s == None{} : Maybe<&2, Sn.Session.Step>},
  h: {Sn.Session.gives.turn(ds, rs, s, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) -> X:
  match rs:
    case Nil{}:
      tr.no(X, tr, (%e : {Sn.Session.gives.turn(ds, rs, _, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}; h : {None{} == Some{tr} : Maybe<&2, Sn.Session.Trace>}))
    case Con{_, _}:
      tr.no(X, tr, (%e : {Sn.Session.gives.turn(ds, rs, _, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}; h : {None{} == Some{tr} : Maybe<&2, Sn.Session.Trace>}))

# K ends the turns for the answers rs with the trace tr, in any number of steps for each
# turn from N on; the turn at hand ended with T
def Gv(+ds: List<&2, Bk.Def>, +rs: List<&2, List<&2, Word(8n)>>, +T: Nu.Turn, -tr: Sn.Session.Trace) -> Type:
  &N: Nat -> @+x: Nat -> @+h: L.D(N, x) -> {Nu.Book.turns(rs, T, x, ds) == Nu.Trace.end(tr) : Nt.End}

def tr.some.inj(+a: Sn.Session.Trace, +b: Sn.Session.Trace, e: {Some{a} == Some{b} : Maybe<&2, Sn.Session.Trace>}) -> {a == b : Sn.Session.Trace}:
  Equal.cong(Maybe<&2, Sn.Session.Trace>, Sn.Session.Trace, m => By.maybe(Sn.Session.Trace, m, m2 => Sn.Session.Trace, a, t => t), Some{a}, Some{b}, e)

def tr.end.of(t: Sn.Session.Trace, +tr: Sn.Session.Trace, +q: List<&2, Word(8n)>, e: {Sn.Session.trace.cons(q, Some{t}) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) -> {Nt.End.after(q, Nu.Trace.end(t)) == Nu.Trace.end(tr) : Nt.End}:
  match t:
    case Sn.Session.Trace.halt{+rs, +o}:
      %tr.some.inj(Sn.Session.Trace.halt{Con{q, rs}, o}, tr, e) : {Nt.End.halt{Con{q, rs}, o} == Nu.Trace.end(_) : Nt.End}
      {==}
    case Sn.Session.Trace.yield{+rs}:
      %tr.some.inj(Sn.Session.Trace.yield{Con{q, rs}}, tr, e) : {Nt.End.yield{Con{q, rs}} == Nu.Trace.end(_) : Nt.End}
      {==}

def done.at(+ds: List<&2, Bk.Def>, +s: Cd.Step, +v: Cd.Val, +n: Nat, -x: Nat, h: L.D(n, x), e: {Cd.State.run(n, Nv.Book.code(ds), s) == Cd.Step.done{v} : Cd.Step}) -> {Cd.State.run(x, Nv.Book.code(ds), s) == Cd.Step.done{v} : Cd.Step}:
  (+d, ex) = h
  %ex : {Cd.State.run(_, Nv.Book.code(ds), s) == Cd.Step.done{v} : Cd.Step}
  +kd = Nv.Book.code(ds)
  Equal.trans(Cd.Step, Cd.State.run(Nat.add(n, d), kd, s), Cd.State.run(d, kd, Cd.State.run(n, kd, s)), Cd.Step.done{v}, K.run_add(n, d, kd, s), (%Equal.sym(Cd.Step, Cd.State.run(n, kd, s), Cd.Step.done{v}, e) : {Cd.State.run(d, kd, _) == Cd.Step.done{v} : Cd.Step}; K.run_done(d, kd, v) : {Cd.State.run(d, kd, Cd.State.run(n, kd, s)) == Cd.Step.done{v} : Cd.Step}))

# the turn that calls k with r ends with v, and the turns after it give t
def Stp(+ds: List<&2, Bk.Def>, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +k: Cd.Val, -t: Sn.Session.Trace) -> Type:
  &v: Cd.Val -> &n: Nat -> {Cd.State.run(n, Nv.Book.code(ds), Nu.Turn.start(Some{k}, ds, r)) == Cd.Step.done{v} : Cd.Step} & Gv(ds, rest, Nu.Val.turn(v), t)

def comp.ask(+ds: List<&2, Bk.Def>, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +q: List<&2, Word(8n)>, +k: Cd.Val, +t: Sn.Session.Trace, +tr: Sn.Session.Trace, +c: {Sn.Session.trace.cons(q, Some{t}) == Some{tr} : Maybe<&2, Sn.Session.Trace>},
  h: Stp(ds, r, rest, k, t)) -> Gv(ds, Con{r, rest}, Nu.Turn.ask{q, k}, tr):
  (+v, +n, +e, +N, f) = h
  +s = Nu.Turn.start(Some{k}, ds, r)
  +kd = Nv.Book.code(ds)
  (Nat.max(n, N), x => hx =>
    %Equal.sym(Cd.Step, Cd.State.run(x, kd, s), Cd.Step.done{v}, done.at(ds, s, v, n, x, L.d.trans(n, Nat.max(n, N), x, L.d.of(n, Nat.max(n, N), Pk.mx.l(n, N)), hx), e)) :
      {Nt.End.after(q, Nu.Book.turns(rest, Nu.Step.turn(_), x, ds)) == Nu.Trace.end(tr) : Nt.End}
    %Equal.sym(Nt.End, Nu.Book.turns(rest, Nu.Val.turn(v), x, ds), Nu.Trace.end(t), f(x, L.d.trans(N, Nat.max(n, N), x, L.d.of(N, Nat.max(n, N), Pk.mx.r(n, N)), hx))) : {Nt.End.after(q, _) == Nu.Trace.end(tr) : Nt.End}
    tr.end.of(t, tr, q, c))

# T and S: how the turn at hand ended, for K and for Eval
def comp.go(rs: List<&2, List<&2, Word(8n)>>, ns: List<&2, Nat>, +ds: List<&2, Bk.Def>, T: Nu.Turn, S: Maybe<&2, Sn.Session.Step>, rel: Rq.TurnRel(ds, T, S), +tr: Sn.Session.Trace,
  g: {Sn.Session.gives.turn(ds, rs, S, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) -> Gv(ds, rs, T, tr):
  match rs ns T S:
    case rs0 ns0 Nu.Turn.halt{+o} Some{Sn.Session.Step.halt{+p}}:
      {\{Nil: g3 => (0n, x => hx => %tr.some.inj(Sn.Session.Trace.halt{Nil{}, p}, tr, g3) : {Nt.End.halt{Nil{}, o} == Nu.Trace.end(_) : Nt.End} %rel : {Nt.End.halt{Nil{}, o} == Nt.End.halt{Nil{}, _} : Nt.End} {==}); \{Con: _ => _ => g3 => (0n, x => hx => %tr.some.inj(Sn.Session.Trace.halt{Nil{}, p}, tr, g3) : {Nt.End.halt{Nil{}, o} == Nu.Trace.end(_) : Nt.End} %rel : {Nt.End.halt{Nil{}, o} == Nt.End.halt{Nil{}, _} : Nt.End} {==}); \{}}} : @rs2: List<&2, List<&2, Word(8n)>> -> @g3: {Sn.Session.gives.turn(ds, rs2, Some{Sn.Session.Step.halt{p}}, ns0) == Some{tr} : Maybe<&2, Sn.Session.Trace>} -> Gv(ds, rs2, Nu.Turn.halt{o}, tr)}(rs0, g)
    case Nil{} ns0 Nu.Turn.ask{+q, k} Some{Sn.Session.Step.do{+p, tk}}:
      (hq, _) = rel
      (0n, x2 => hx2 => %tr.some.inj(Sn.Session.Trace.yield{[p]}, tr, g) : {Nt.End.yield{[q]} == Nu.Trace.end(_) : Nt.End} %hq : {Nt.End.yield{[q]} == Nt.End.yield{[_]} : Nt.End} {==})
    case Con{_, _} Nil{} Nu.Turn.ask{_, _} Some{Sn.Session.Step.do{_, _}}:
      tr.no(Gv(ds, rs, T, tr), tr, g)
    case Con{+r, +rest} Con{+m, +ns2} Nu.Turn.ask{+q, +k} Some{Sn.Session.Step.do{+p, +tk}}:
      (hq, +ho) = rel
      {\{Tuple: +t2 => \{Tuple: g2 => +c => comp.ask(ds, r, rest, q, k, t2, tr, c, {\{AI.val: +u2 => +e => +hv => {\{Tuple: +v2 => \{Tuple: \{Tuple: +n => e2 => +hv2 => (v2, n, e2, comp.go(rest, ns2, ds, Nu.Val.turn(v2), Sn.Session.unstep(u2), Rq.ends(ds, v2, u2, hv2), t2, (%at.val(ds, m, Sn.Session.resume(tk, r), u2, e, hv) : {Sn.Session.gives.turn(ds, rest, _, ns2) == Some{t2} : Maybe<&2, Sn.Session.Trace>}; g2 : {Sn.Session.gives.turn(ds, rest, Sn.Session.unstep(u2), ns2) == Some{t2} : Maybe<&2, Sn.Session.Trace>}))); \{}}; \{}}; \{}} : @h2: Sigma<&2, &2, Cd.Val, v3 => K.P2(Tn.Ends(ds, Nu.Turn.start(Some{k}, ds, r), v3), Tn.Of(ds, v3, u2))> -> Stp(ds, r, rest, k, t2)}(Tn.complete(ds, Nu.Turn.start(Some{k}, ds, r), Sn.Session.resume(tk, r), next.same(ds, k, tk, r, ho), m, u2, hv, e)); \{AI.no: e => gives.no(rest, Stp(ds, r, rest, k, t2), ds, At(ds, m, Sn.Session.resume(tk, r)), ns2, t2, e, g2); \{}}} : @a2: AI<ds, El.Eval.steps(m, ds, Sn.Session.resume(tk, r))> -> Stp(ds, r, rest, k, t2)}(ai(El.Eval.steps(m, ds, Sn.Session.resume(tk, r)), ds))); \{}}; \{}} : @hc2: Cons(q, Sn.Session.gives.turn(ds, rest, At(ds, m, Sn.Session.resume(tk, r)), ns2), tr) -> Gv(ds, Con{r, rest}, Nu.Turn.ask{q, k}, tr)}(cons.inv(q, Sn.Session.gives.turn(ds, rest, At(ds, m, Sn.Session.resume(tk, r)), ns2), tr, (%Equal.sym(List<&2, Word(8n)>, q, p, hq) : {Sn.Session.trace.cons(_, Sn.Session.gives.turn(ds, rest, At(ds, m, Sn.Session.resume(tk, r)), ns2)) == Some{tr} : Maybe<&2, Sn.Session.Trace>}; g : {Sn.Session.trace.cons(q, Sn.Session.gives.turn(ds, rest, At(ds, m, Sn.Session.resume(tk, r)), ns2)) == Some{tr} : Maybe<&2, Sn.Session.Trace>})))
    case rs0 ns0 Nu.Turn.none{} None{}:
      gives.no(rs0, Gv(ds, rs0, T, tr), ds, S, ns0, tr, {==}, g)
    case rs0 _ Nu.Turn.halt{_} None{}:
      Empty.absurd(Gv(ds, rs0, T, tr), rel)
    case rs0 _ Nu.Turn.halt{_} Some{Sn.Session.Step.do{_, _}}:
      Empty.absurd(Gv(ds, rs0, T, tr), rel)
    case rs0 _ Nu.Turn.ask{_, _} None{}:
      Empty.absurd(Gv(ds, rs0, T, tr), rel)
    case rs0 _ Nu.Turn.ask{_, _} Some{Sn.Session.Step.halt{_}}:
      Empty.absurd(Gv(ds, rs0, T, tr), rel)
    case rs0 _ Nu.Turn.none{} Some{_}:
      Empty.absurd(Gv(ds, rs0, T, tr), rel)
    case rs0 _ Nu.Turn.wrong{} _:
      Empty.absurd(Gv(ds, rs0, T, tr), rel)
    case rs0 _ Nu.Turn.more{} _:
      Empty.absurd(Gv(ds, rs0, T, tr), rel)

# the first turn ends with v, and the turns after it give tr
def first.end(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, -tr: Sn.Session.Trace, +v: Cd.Val, +n: Nat, +e: {Sp.Book.run(n, ds, i) == Cd.Step.done{v} : Cd.Step}, h: Gv(ds, rs, Nu.Val.turn(v), tr)) ->
  &n: Nat -> {Nu.Book.session(n, ds, i, rs) == Nu.Trace.end(tr) : Nt.End}:
  (+N, f) = h
  +x = Nat.max(n, N)
  (x, (%Equal.sym(Cd.Step, Sp.Book.run(x, ds, i), Cd.Step.done{v}, done.at(ds, Sp.Book.begin(ds, i), v, n, x, L.d.of(n, x, Pk.mx.l(n, N)), e)) : {Nu.Book.turns(rs, Nu.Step.turn(_), x, ds) == Nu.Trace.end(tr) : Nt.End};
    f(x, L.d.of(N, x, Pk.mx.r(n, N))) : {Nu.Book.session(x, ds, i, rs) == Nu.Trace.end(tr) : Nt.End}))

def first.val(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +m: Nat, +ns: List<&2, Nat>, +tr: Sn.Session.Trace, a: AI<ds, El.Eval.steps(m, ds, Pg.Program.start(i))>,
  g: {Sn.Session.gives.turn(ds, rs, At(ds, m, Pg.Program.start(i)), ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) -> &n: Nat -> {Nu.Book.session(n, ds, i, rs) == Nu.Trace.end(tr) : Nt.End}:
  match a:
    case AI.val{+u, +e, +hv}:
      {\{Tuple: +v => \{Tuple: \{Tuple: +n2 => e2 => +hv2 => first.end(ds, i, rs, tr, v, 2n+n2, Equal.trans(Cd.Step, Sp.Book.run(2n+n2, ds, i), Cd.State.run(n2, Nv.Book.code(ds), Cd.State.run(2n, Nv.Book.code(ds), Sp.Book.begin(ds, i))), Cd.Step.done{v}, K.run_add(2n, n2, Nv.Book.code(ds), Sp.Book.begin(ds, i)), e2), comp.go(rs, ns, ds, Nu.Val.turn(v), Sn.Session.unstep(u), Rq.ends(ds, v, u, hv2), tr, (%at.val(ds, m, Pg.Program.start(i), u, e, hv) : {Sn.Session.gives.turn(ds, rs, _, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}; g : {Sn.Session.gives.turn(ds, rs, Sn.Session.unstep(u), ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}))); \{}}; \{}}; \{}} : @h2: Sigma<&2, &2, Cd.Val, v2 => K.P2(Tn.Ends(ds, Cd.State.run(2n, Nv.Book.code(ds), Sp.Book.begin(ds, i)), v2), Tn.Of(ds, v2, u))> -> &n3: Nat -> {Nu.Book.session(n3, ds, i, rs) == Nu.Trace.end(tr) : Nt.End}}(Tn.complete(ds, Cd.State.run(2n, Nv.Book.code(ds), Sp.Book.begin(ds, i)), Pg.Program.start(i), Tn.first(ds, i), m, u, hv, e))
    case AI.no{e}:
      gives.no(rs, &n: Nat -> {Nu.Book.session(n, ds, i, rs) == Nu.Trace.end(tr) : Nt.End}, ds, At(ds, m, Pg.Program.start(i)), ns, tr, e, g)

def Nu.session.complete(ds, i, rs, ns, tr, h):
  match ns:
    case Nil{}:
      tr.no(&n: Nat -> {Nu.Book.session(n, ds, i, rs) == Nu.Trace.end(tr) : Nt.End}, tr, h)
    case Con{+m, +ns2}:
      first.val(ds, i, rs, m, ns2, tr, ai(El.Eval.steps(m, ds, Pg.Program.start(i)), ds), h)

# Memory
# ------

# K holds 5/2 words for each of G nodes at most
def Hd(-w: Nat, -G: Nat) -> Data:
  L.Le(Nat.mul(2n, w), Nat.mul(5n, G))

def hd.up(+w: Nat, +G: Nat, +H: Nat, h: Hd(w, G), g: L.Le(G, H)) -> Hd(w, H):
  Si.le.trans(Nat.mul(2n, w), Nat.mul(5n, G), Nat.mul(5n, H), h, L.le.times(5n, G, H, g))

def hd.max(+v: Nat, +w: Nat, +G: Nat, +H: Nat, hv: Hd(v, G), hw: Hd(w, H)) -> Hd(Nat.max(v, w), Nat.max(G, H)):
  Pk.hw.max(v, w, Nat.mul(5n, Nat.max(G, H)), hd.up(v, G, Nat.max(G, H), hv, Pk.mx.l(G, H)), hd.up(w, H, Nat.max(G, H), hw, Pk.mx.r(G, H)))

def hd.zero(G: Nat) -> Hd(0n, G):
  Kt.le.of_zero(Nat.mul(5n, G))

# a term is at most the largest one of its run
def largest.size(n: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term) -> L.Le(Pg.Term.size(t), Pg.Program.largest.go(n, ds, t)):
  match n:
    case 0n:
      Si.le.refl(Pg.Term.size(t))
    case 1n+m:
      Pk.mx.l(Pg.Term.size(t), Pg.Program.largest.next(El.Eval.step(ds, t), u => Pg.Program.largest.go(m, ds, u)))

def words.or(m: Maybe<&2, Nat>, +G: Nat, h: @+w: Nat -> @e: {m == Some{w} : Maybe<&2, Nat>} -> Hd(w, G)) -> Hd(Nu.Words.or(m), G):
  match m:
    case Some{+w}:
      h(w, {==})
    case None{}:
      hd.zero(G)

# one step more
def run.next(+j: Nat, +kd: List<&2, Cd.Def>, +s: Cd.Step, +x: Cd.State, e: {Cd.State.run(j, kd, s) == Cd.Step.next{x} : Cd.Step}) -> {Cd.State.run(1n+j, kd, s) == Cd.State.step(kd, x) : Cd.Step}:
  %Fw.comm(1n, j) : {Cd.State.run(_, kd, s) == Cd.State.step(kd, x) : Cd.Step}
  Equal.trans(Cd.Step, Cd.State.run(Nat.add(j, 1n), kd, s), Cd.State.run(1n, kd, Cd.State.run(j, kd, s)), Cd.State.step(kd, x), K.run_add(j, 1n, kd, s),
    (%Equal.sym(Cd.Step, Cd.State.run(j, kd, s), Cd.Step.next{x}, e) : {Cd.State.run(1n, kd, _) == Cd.State.step(kd, x) : Cd.Step}; {==} : {Cd.State.run(1n, kd, Cd.State.run(j, kd, s)) == Cd.State.step(kd, x) : Cd.Step}))

# the words where a block ends, in the n steps after the j-th one, which gets to q. t, m
# and u: the run of Eval that the run from s follows
def run.few(n: Nat, +j: Nat, +ds: List<&2, Bk.Def>, +s: Cd.Step, +t: Bk.Term, +h: Tn.Same(ds, Nil{}, s, t), +m: Nat, +u: Bk.Term, +hv: E.Vl(ds, u), +r: {El.Eval.steps(m, ds, t) == Some{u} : Maybe<Bk.Term>},
  q: Cd.Step, +e: {Cd.State.run(j, Nv.Book.code(ds), s) == q : Cd.Step}) -> Hd(Nu.Run.words(n, Nv.Book.code(ds), q), Pg.Program.largest.go(m, ds, t)):
  match n q:
    case 0n _:
      hd.zero(Pg.Program.largest.go(m, ds, t))
    case 1n++k Cd.Step.next{+x}:
      +kd = Nv.Book.code(ds)
      +G = Pg.Program.largest.go(m, ds, t)
      Pk.hw.max(Nu.Words.or(Sp.State.words(kd, x)), Nu.Run.words(k, kd, Cd.State.step(kd, x)), Nat.mul(5n, G), words.or(Sp.State.words(kd, x), G, w => ew => Tn.memory(ds, s, t, h, m, u, hv, r, j, x, w, e, ew)),
        run.few(k, 1n+j, ds, s, t, h, m, u, hv, r, Cd.State.step(kd, x), run.next(j, kd, s, x, e)))
    case 1n+_ Cd.Step.done{_}:
      hd.zero(Pg.Program.largest.go(m, ds, t))
    case 1n+_ Cd.Step.stuck{}:
      hd.zero(Pg.Program.largest.go(m, ds, t))
    case 1n+_ Cd.Step.wrong{}:
      hd.zero(Pg.Program.largest.go(m, ds, t))

# the same for the first turn
def run.few0(n: Nat, +j: Nat, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: Nat, +u: Bk.Term, +hv: E.Vl(ds, u), +r: {El.Eval.steps(m, ds, Pg.Program.start(i)) == Some{u} : Maybe<Bk.Term>},
  q: Cd.Step, +e: {Sp.Book.run(j, ds, i) == q : Cd.Step}) -> Hd(Nu.Run.words(n, Nv.Book.code(ds), q), Pg.Program.largest.go(m, ds, Pg.Program.start(i))):
  match n q:
    case 0n _:
      hd.zero(Pg.Program.largest.go(m, ds, Pg.Program.start(i)))
    case 1n++k Cd.Step.next{+x}:
      +kd = Nv.Book.code(ds)
      +G = Pg.Program.largest.go(m, ds, Pg.Program.start(i))
      Pk.hw.max(Nu.Words.or(Sp.State.words(kd, x)), Nu.Run.words(k, kd, Cd.State.step(kd, x)), Nat.mul(5n, G), words.or(Sp.State.words(kd, x), G, w => ew => Fi.memory.of(j, ds, i, m, u, hv, r, x, w, e, ew)),
        run.few0(k, 1n+j, ds, i, m, u, hv, r, Cd.State.step(kd, x), run.next(j, kd, Sp.Book.begin(ds, i), x, e)))
    case 1n+_ Cd.Step.done{_}:
      hd.zero(Pg.Program.largest.go(m, ds, Pg.Program.start(i)))
    case 1n+_ Cd.Step.stuck{}:
      hd.zero(Pg.Program.largest.go(m, ds, Pg.Program.start(i)))
    case 1n+_ Cd.Step.wrong{}:
      hd.zero(Pg.Program.largest.go(m, ds, Pg.Program.start(i)))

# K's end T of a turn is a request only when Eval's S is the same one
def MRel(+ds: List<&2, Bk.Def>, T: Nu.Turn, S: Maybe<&2, Sn.Session.Step>) -> Data:
  match T S:
    case Nu.Turn.ask{_, k} Some{Sn.Session.Step.do{_, tk}}:
      Tn.Of(ds, k, tk)
    case Nu.Turn.ask{_, _} _:
      Empty
    case _ _:
      Rq.Tt()

# K's run from s, which ends with the value of u, is at q after n steps
def mrel.run(+ds: List<&2, Bk.Def>, +s: Cd.Step, +u: Bk.Term, +n: Nat, q: Cd.Step, e: {Cd.State.run(n, Nv.Book.code(ds), s) == q : Cd.Step}, h: Sigma<&2, &2, Cd.Val, v => K.P2(Tn.Ends(ds, s, v), Tn.Of(ds, v, u))>) -> MRel(ds, Nu.Step.turn(q), Sn.Session.unstep(u)):
  match q:
    case Cd.Step.done{+w}:
      (+v, (+m, g), hv) = h
      {\{Nu.Turn.ask: _ => _ => \{Some: \{Sn.Session.Step.do: _ => _ => \{Tuple: _ => ho => ho; \{}}; \{Sn.Session.Step.halt: _ => h2 => h2; \{}}}; \{None: h2 => h2; \{}}}; \{Nu.Turn.halt: _ => _ => h2 => {==}; \{Nu.Turn.none: _ => h2 => {==}; \{Nu.Turn.wrong: _ => h2 => {==}; \{Nu.Turn.more: _ => h2 => {==}; \{}}}}}} : @T2: Nu.Turn -> @S2: Maybe<&2, Sn.Session.Step> -> @h2: Rq.TurnRel(ds, T2, S2) -> MRel(ds, T2, S2)}(Nu.Val.turn(w), Sn.Session.unstep(u), Rq.ends(ds, w, u, (%{(+x = Nat.max(m, n); Tn.done.inj(v, w, Equal.trans(Cd.Step, Cd.Step.done{v}, Cd.State.run(x, Nv.Book.code(ds), s), Cd.Step.done{w}, Equal.sym(Cd.Step, Cd.State.run(x, Nv.Book.code(ds), s), Cd.Step.done{v}, done.at(ds, s, v, m, x, L.d.of(m, x, Pk.mx.l(m, n)), g)), done.at(ds, s, w, n, x, L.d.of(n, x, Pk.mx.r(m, n)), e)))) : {v == w : Cd.Val}} : Tn.Of(ds, _, u); hv : Tn.Of(ds, w, u))))
    case Cd.Step.next{_}:
      {==}
    case Cd.Step.stuck{}:
      {==}
    case Cd.Step.wrong{}:
      {==}

# the words of the turns after one that ended with T
def Ms(+ds: List<&2, Bk.Def>, +n: Nat, +rs: List<&2, List<&2, Word(8n)>>, +ns: List<&2, Nat>, +T: Nu.Turn, +S: Maybe<&2, Sn.Session.Step>) -> Data:
  Hd(Nu.Book.turns.words(rs, T, n, ds), Sn.Session.largest.turn(ds, rs, S, ns))

# T and S: how the turn at hand ended, for K in at most n steps and for Eval
def mem.go(rs: List<&2, List<&2, Word(8n)>>, ns: List<&2, Nat>, +ds: List<&2, Bk.Def>, +n: Nat, T: Nu.Turn, S: Maybe<&2, Sn.Session.Step>, +rel: MRel(ds, T, S), -tr: Sn.Session.Trace,
  g: {Sn.Session.gives.turn(ds, rs, S, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) -> Ms(ds, n, rs, ns, T, S):
  match rs ns T S:
    case Nil{} ns0 T0 S0:
      hd.zero(Sn.Session.largest.turn(ds, rs, S0, ns0))
    case Con{_, _} ns0 Nu.Turn.halt{_} S0:
      hd.zero(Sn.Session.largest.turn(ds, rs, S0, ns0))
    case Con{_, _} ns0 Nu.Turn.none{} S0:
      hd.zero(Sn.Session.largest.turn(ds, rs, S0, ns0))
    case Con{_, _} ns0 Nu.Turn.wrong{} S0:
      hd.zero(Sn.Session.largest.turn(ds, rs, S0, ns0))
    case Con{_, _} ns0 Nu.Turn.more{} S0:
      hd.zero(Sn.Session.largest.turn(ds, rs, S0, ns0))
    case Con{_, _} ns0 Nu.Turn.ask{_, _} None{}:
      Empty.absurd(Ms(ds, n, rs, ns0, T, S), rel)
    case Con{_, _} ns0 Nu.Turn.ask{_, _} Some{Sn.Session.Step.halt{_}}:
      Empty.absurd(Ms(ds, n, rs, ns0, T, S), rel)
    case Con{_, _} Nil{} Nu.Turn.ask{_, _} Some{Sn.Session.Step.do{_, _}}:
      tr.no(Ms(ds, n, rs, ns, T, S), tr, g)
    case Con{+r, +rest} Con{+m, +ns2} Nu.Turn.ask{+q, +k} Some{Sn.Session.Step.do{+p, +tk}}:
      {\{Tuple: +t2 => \{Tuple: +g2 => _ => {\{AI.val: +u => +e => +hv => (+s = Nu.Turn.start(Some{k}, ds, r); +x = Sn.Session.resume(tk, r); +G = Pg.Program.largest.go(m, ds, x); +sm = next.same(ds, k, tk, r, rel); hd.max(Nu.Turn.words(n, ds, Some{k}, r), Nu.Book.turns.words(rest, Nu.Book.turn(n, ds, Some{k}, r), n, ds), G, Sn.Session.largest.turn(ds, rest, At(ds, m, x), ns2), Pk.hw.max(Nu.Start.words(Some{k}, r), Nu.Run.words(n, Nv.Book.code(ds), s), Nat.mul(5n, G), (+b = Pg.Program.bytes(r); +wk = Sp.Val.words(k, False{}); +wb = Sp.Val.words(Sp.Val.of(b), False{}); hd.up(Nat.add(wk, wb), Pg.Term.size(Sn.Session.resume(tk, r)), Pg.Program.largest.go(m, ds, Sn.Session.resume(tk, r)), L.le([wk, wb, Pg.Term.size(tk), Pg.Term.size(b)], [L.F{L.P{L.M{2n, L.V{0n}}, L.C{5n}}, L.M{5n, L.V{2n}}}, L.F{L.P{L.M{2n, L.V{1n}}, L.C{5n}}, L.M{5n, L.V{3n}}}], L.M{2n, L.P{L.V{0n}, L.V{1n}}}, L.M{5n, L.P{L.C{1n}, L.P{L.V{2n}, L.V{3n}}}}, (Tn.room(ds, k, tk, rel), (Tn.room(ds, Sp.Val.of(b), b, Tn.input(ds, r)), {==}))), largest.size(m, ds, Sn.Session.resume(tk, r)))), run.few(n, 0n, ds, s, x, sm, m, u, hv, e, s, {==})), mem.go(rest, ns2, ds, n, Nu.Book.turn(n, ds, Some{k}, r), At(ds, m, Sn.Session.resume(tk, r)), (%Equal.sym(Maybe<&2, Sn.Session.Step>, At(ds, m, x), Sn.Session.unstep(u), at.val(ds, m, x, u, e, hv)) : MRel(ds, Nu.Book.turn(n, ds, Some{k}, r), _); mrel.run(ds, s, u, n, Cd.State.run(n, Nv.Book.code(ds), s), {==}, Tn.complete(ds, s, x, sm, m, u, hv, e)) : MRel(ds, Nu.Book.turn(n, ds, Some{k}, r), At(ds, m, x))), t2, g2))); \{AI.no: e => gives.no(rest, Ms(ds, n, Con{r, rest}, Con{m, ns2}, Nu.Turn.ask{q, k}, Some{Sn.Session.Step.do{q, tk}}), ds, At(ds, m, Sn.Session.resume(tk, r)), ns2, t2, e, g2); \{}}} : @a2: AI<ds, El.Eval.steps(m, ds, Sn.Session.resume(tk, r))> -> Ms(ds, n, Con{r, rest}, Con{m, ns2}, Nu.Turn.ask{q, k}, Some{Sn.Session.Step.do{q, tk}})}(ai(El.Eval.steps(m, ds, Sn.Session.resume(tk, r)), ds)); \{}}; \{}} : @hc2: Cons(p, Sn.Session.gives.turn(ds, rest, At(ds, m, Sn.Session.resume(tk, r)), ns2), tr) -> Ms(ds, n, Con{r, rest}, Con{m, ns2}, Nu.Turn.ask{q, k}, Some{Sn.Session.Step.do{p, tk}})}(cons.inv(p, Sn.Session.gives.turn(ds, rest, At(ds, m, Sn.Session.resume(tk, r)), ns2), tr, g))

def mem.first(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +n: Nat, +m: Nat, +ns: List<&2, Nat>, -tr: Sn.Session.Trace, a: AI<ds, El.Eval.steps(m, ds, Pg.Program.start(i))>,
  g: {Sn.Session.gives.turn(ds, rs, At(ds, m, Pg.Program.start(i)), ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) -> Hd(Nu.Book.words(n, ds, i, rs), Sn.Session.largest.of(Some{ds}, Con{m, ns}, i, rs)):
  match a:
    case AI.val{+u, +e, +hv}:
      +s = Sp.Book.begin(ds, i)
      +x = Pg.Program.start(i)
      +G = Pg.Program.largest.go(m, ds, x)
      hd.max(Nu.Turn.words(n, ds, None{}, i), Nu.Book.turns.words(rs, Nu.Book.turn(n, ds, None{}, i), n, ds), G, Sn.Session.largest.turn(ds, rs, At(ds, m, x), ns),
        Pk.hw.max(Nu.Start.words(None{}, i), Nu.Run.words(n, Nv.Book.code(ds), s), Nat.mul(5n, G), (+b = Pg.Program.bytes(i); +wb = Sp.Val.words(Sp.Val.of(b), False{}); hd.up(wb, Pg.Term.size(Pg.Program.start(i)), Pg.Program.largest.go(m, ds, Pg.Program.start(i)), L.le([wb, Pg.Term.size(b)], [L.F{L.P{L.M{2n, L.V{0n}}, L.C{5n}}, L.M{5n, L.V{1n}}}], L.M{2n, L.V{0n}}, L.M{5n, L.P{L.C{1n}, L.P{L.C{1n}, L.V{1n}}}}, (Tn.room(ds, Sp.Val.of(b), b, Tn.input(ds, i)), {==})), largest.size(m, ds, Pg.Program.start(i)))), run.few0(n, 0n, ds, i, m, u, hv, e, s, {==})),
        mem.go(rs, ns, ds, n, Nu.Book.turn(n, ds, None{}, i), At(ds, m, x),
          (%Equal.sym(Maybe<&2, Sn.Session.Step>, At(ds, m, x), Sn.Session.unstep(u), at.val(ds, m, x, u, e, hv)) : MRel(ds, Nu.Book.turn(n, ds, None{}, i), _);
            mrel.run(ds, s, u, n, Cd.State.run(n, Nv.Book.code(ds), s), {==}, {\{Tuple: +v => \{Tuple: \{Tuple: +n2 => e2 => hv2 => (v, (2n+n2, Equal.trans(Cd.Step, Sp.Book.run(2n+n2, ds, i), Cd.State.run(n2, Nv.Book.code(ds), Cd.State.run(2n, Nv.Book.code(ds), Sp.Book.begin(ds, i))), Cd.Step.done{v}, K.run_add(2n, n2, Nv.Book.code(ds), Sp.Book.begin(ds, i)), e2)), hv2); \{}}; \{}}; \{}} : @h2: Sigma<&2, &2, Cd.Val, v2 => K.P2(Tn.Ends(ds, Cd.State.run(2n, Nv.Book.code(ds), Sp.Book.begin(ds, i)), v2), Tn.Of(ds, v2, u))> -> Sigma<&2, &2, Cd.Val, v2 => K.P2(Tn.Ends(ds, Sp.Book.begin(ds, i), v2), Tn.Of(ds, v2, u))>}(Tn.complete(ds, Cd.State.run(2n, Nv.Book.code(ds), s), x, Tn.first(ds, i), m, u, hv, e))) : MRel(ds, Nu.Book.turn(n, ds, None{}, i), At(ds, m, x))), tr, g))
    case AI.no{e}:
      gives.no(rs, Hd(Nu.Book.words(n, ds, i, rs), Sn.Session.largest.of(Some{ds}, Con{m, ns}, i, rs)), ds, At(ds, m, Pg.Program.start(i)), ns, tr, e, g)

def Nu.session.memory(ds, i, rs, ns, tr, h, n):
  match ns:
    case Nil{}:
      tr.no(Hd(Nu.Book.words(n, ds, i, rs), Sn.Session.largest.of(Some{ds}, ns, i, rs)), tr, h)
    case Con{+m, +ns2}:
      mem.first(ds, i, rs, n, m, ns2, tr, ai(El.Eval.steps(m, ds, Pg.Program.start(i)), ds), h)
