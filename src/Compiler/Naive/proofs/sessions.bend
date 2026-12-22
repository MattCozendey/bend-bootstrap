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
import ./lin.bend as Li
import ./size.bend as Si
import ./eval.bend as E
import ./state3.bend as S3
import ./fwd.bend as Fw
import ./turn.bend as Tn
import ./request.bend as Rq
import ./final.bend as Fi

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
    case Nu.Turn.ask{r, k} Some{Sn.Session.Step.do{p, +tk}}:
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

# r: where K is after n steps from s
def snd.at(+ds: List<&2, Bk.Def>, +s: Cd.Step, +t: Bk.Term, +h: Tn.Same(ds, Nil{}, s, t), +n: Nat, r: Cd.Step, e: {Cd.State.run(n, Nv.Book.code(ds), s) == r : Cd.Step}) -> Snd(ds, t, Nu.Step.turn(r)):
  match r:
    case Cd.Step.next{_}:
      {==}
    case Cd.Step.done{+v}:
      snd.val(ds, t, v, Tn.sound(ds, s, t, h, n, v, e))
    case Cd.Step.stuck{}:
      {==}
    case Cd.Step.wrong{}:
      {==}

def snd(+ds: List<&2, Bk.Def>, +s: Cd.Step, +t: Bk.Term, +h: Tn.Same(ds, Nil{}, s, t), +n: Nat) -> Snd(ds, t, Nu.Step.turn(Cd.State.run(n, Nv.Book.code(ds), s))):
  snd.at(ds, s, t, h, n, Cd.State.run(n, Nv.Book.code(ds), s), {==})

# Traces
# ------

def tr.is_halt(e: Nt.End) -> Bool:
  match e:
    case Nt.End.halt{_, _}:
      True{}
    case _:
      False{}

def tr.is_yield(e: Nt.End) -> Bool:
  match e:
    case Nt.End.yield{_}:
      True{}
    case _:
      False{}

def tr.is(e: Nt.End) -> Bool:
  match e:
    case Nt.End.halt{_, _}:
      True{}
    case Nt.End.yield{_}:
      True{}
    case _:
      False{}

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

def tr.after(req: List<&2, Word(8n)>, e: Nt.End) -> {tr.of(Nt.End.after(req, e)) == Sn.Session.trace.cons(req, tr.of(e)) : Maybe<&2, Sn.Session.Trace>}:
  match e:
    case Nt.End.halt{_, _}:
      {==}
    case Nt.End.yield{_}:
      {==}
    case Nt.End.memory{}:
      {==}
    case Nt.End.none{}:
      {==}
    case Nt.End.trap{}:
      {==}
    case Nt.End.wrong{}:
      {==}
    case Nt.End.more{}:
      {==}

# a trace that starts with the request q
def tr.is_some(m: Maybe<&2, Sn.Session.Trace>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

def tr.no(-X: Type, -tr: Sn.Session.Trace, e: {None{} == Some{tr} : Maybe<&2, Sn.Session.Trace>}) -> X:
  K.ff(X, Equal.cong(Maybe<&2, Sn.Session.Trace>, Bool, z => tr.is_some(z), None{}, Some{tr}, e))

def Cons(-q: List<&2, Word(8n)>, -m: Maybe<&2, Sn.Session.Trace>, -tr: Sn.Session.Trace) -> Data:
  Sigma<&2, &2, Sn.Session.Trace, p => K.P2({m == Some{p} : Maybe<&2, Sn.Session.Trace>}, {Sn.Session.trace.cons(q, Some{p}) == Some{tr} : Maybe<&2, Sn.Session.Trace>})>

def cons.inv(-q: List<&2, Word(8n)>, m: Maybe<&2, Sn.Session.Trace>, -tr: Sn.Session.Trace, h: {Sn.Session.trace.cons(q, m) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) -> Cons(q, m, tr):
  match m:
    case None{}:
      tr.no(Cons(q, None{}, tr), tr, h)
    case Some{+p}:
      (p, {==}, h)

# Eval gives the trace tr from t on, for the answers rs
def Ok(+ds: List<&2, Bk.Def>, +rs: List<&2, List<&2, Word(8n)>>, +t: Bk.Term, -tr: Sn.Session.Trace) -> Data:
  Sigma<&2, &2, Nat, m => Sigma<&2, &2, List<&2, Nat>, ns => {Sn.Session.gives.turn(ds, rs, At(ds, m, t), ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>>

# the turns after the answer r
def sound.con(+ds: List<&2, Bk.Def>, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +t: Bk.Term, +m: Nat, +q: List<&2, Word(8n)>, +tk: Bk.Term, -tr: Sn.Session.Trace, -p: Sn.Session.Trace,
  e: {At(ds, m, t) == Some{Sn.Session.Step.do{q, tk}} : Maybe<&2, Sn.Session.Step>}, c: {Sn.Session.trace.cons(q, Some{p}) == Some{tr} : Maybe<&2, Sn.Session.Trace>}, h: Ok(ds, rest, Sn.Session.resume(tk, r), p)) -> Ok(ds, Con{r, rest}, t, tr):
  (+m2, +ns, g) = h
  (m, Con{m2, ns}, (%Equal.sym(Maybe<&2, Sn.Session.Step>, At(ds, m, t), Some{Sn.Session.Step.do{q, tk}}, e) : {Sn.Session.gives.turn(ds, Con{r, rest}, _, Con{m2, ns}) == Some{tr} : Maybe<&2, Sn.Session.Trace>};
    (%Equal.sym(Maybe<&2, Sn.Session.Trace>, Sn.Session.gives.turn(ds, rest, At(ds, m2, Sn.Session.resume(tk, r)), ns), Some{p}, g) : {Sn.Session.trace.cons(q, _) == Some{tr} : Maybe<&2, Sn.Session.Trace>}; c
      : {Sn.Session.gives.turn(ds, Con{r, rest}, Some{Sn.Session.Step.do{q, tk}}, Con{m2, ns}) == Some{tr} : Maybe<&2, Sn.Session.Trace>})
    : {Sn.Session.gives.turn(ds, Con{r, rest}, At(ds, m, t), Con{m2, ns}) == Some{tr} : Maybe<&2, Sn.Session.Trace>}))

# K: the turns after the answer r, when the turn before asked for q
def Next(+ds: List<&2, Bk.Def>, +n: Nat, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, k: Cd.Val) -> Maybe<&2, Sn.Session.Trace>:
  tr.of(Nu.Book.turns(rest, Nu.Book.turn(n, ds, Some{k}, r), n, ds))

def sound.ask(+ds: List<&2, Bk.Def>, +n: Nat, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +t: Bk.Term, +q: List<&2, Word(8n)>, +k: Cd.Val, -tr: Sn.Session.Trace, hT: Snd(ds, t, Nu.Turn.ask{q, k}), hc: Cons(q, Next(ds, n, r, rest, k), tr),
  ih: @+tk: Bk.Term -> @+ho: Tn.Of(ds, k, tk) -> @-p: Sn.Session.Trace -> @h: {Next(ds, n, r, rest, k) == Some{p} : Maybe<&2, Sn.Session.Trace>} -> Ok(ds, rest, Sn.Session.resume(tk, r), p)) -> Ok(ds, Con{r, rest}, t, tr):
  (+m, +tk, e, +ho) = hT
  (p, g, c) = hc
  sound.con(ds, r, rest, t, m, q, tk, tr, p, e, c, ih(tk, ho, p, g))

# the start of the turn that calls k with the answer r
def next.same(+ds: List<&2, Bk.Def>, -k: Cd.Val, -tk: Bk.Term, +r: List<&2, Word(8n)>, +ho: Tn.Of(ds, k, tk)) -> Tn.Same(ds, Nil{}, Nu.Turn.start(Some{k}, ds, r), Sn.Session.resume(tk, r)):
  Tn.call(ds, k, tk, Sp.Val.of(Pg.Program.bytes(r)), Pg.Program.bytes(r), ho, Tn.input(ds, r))

def sound.go(rs: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +n: Nat, T: Nu.Turn, +t: Bk.Term, hT: Snd(ds, t, T), -tr: Sn.Session.Trace, h: {tr.of(Nu.Book.turns(rs, T, n, ds)) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) -> Ok(ds, rs, t, tr):
  match rs T:
    case Nil{} Nu.Turn.halt{o}:
      (+m, e) = hT
      (m, Nil{}, (%Equal.sym(Maybe<&2, Sn.Session.Step>, At(ds, m, t), Some{Sn.Session.Step.halt{o}}, e) : {Sn.Session.gives.turn(ds, Nil{}, _, Nil{}) == Some{tr} : Maybe<&2, Sn.Session.Trace>}; h
        : {Sn.Session.gives.turn(ds, Nil{}, At(ds, m, t), Nil{}) == Some{tr} : Maybe<&2, Sn.Session.Trace>}))
    case Con{+r, +rest} Nu.Turn.halt{o}:
      (+m, e) = hT
      (m, Nil{}, (%Equal.sym(Maybe<&2, Sn.Session.Step>, At(ds, m, t), Some{Sn.Session.Step.halt{o}}, e) : {Sn.Session.gives.turn(ds, Con{r, rest}, _, Nil{}) == Some{tr} : Maybe<&2, Sn.Session.Trace>}; h
        : {Sn.Session.gives.turn(ds, Con{r, rest}, At(ds, m, t), Nil{}) == Some{tr} : Maybe<&2, Sn.Session.Trace>}))
    case Nil{} Nu.Turn.ask{q, k}:
      (+m, +tk, e, _) = hT
      (m, Nil{}, (%Equal.sym(Maybe<&2, Sn.Session.Step>, At(ds, m, t), Some{Sn.Session.Step.do{q, tk}}, e) : {Sn.Session.gives.turn(ds, Nil{}, _, Nil{}) == Some{tr} : Maybe<&2, Sn.Session.Trace>}; h
        : {Sn.Session.gives.turn(ds, Nil{}, At(ds, m, t), Nil{}) == Some{tr} : Maybe<&2, Sn.Session.Trace>}))
    case Con{+r, +rest} Nu.Turn.ask{+q, +k}:
      +X = Nu.Book.turns(rest, Nu.Book.turn(n, ds, Some{k}, r), n, ds)
      sound.ask(ds, n, r, rest, t, q, k, tr, hT, cons.inv(q, Next(ds, n, r, rest, k), tr, (%tr.after(q, X) : {_ == Some{tr} : Maybe<&2, Sn.Session.Trace>}; h : {Sn.Session.trace.cons(q, tr.of(X)) == Some{tr} : Maybe<&2, Sn.Session.Trace>})),
        tk => ho => p => g => sound.go(rest, ds, n, Nu.Book.turn(n, ds, Some{k}, r), Sn.Session.resume(tk, r), snd(ds, Nu.Turn.start(Some{k}, ds, r), Sn.Session.resume(tk, r), next.same(ds, k, tk, r, ho), n), p, g))
    case Nil{} Nu.Turn.none{}:
      tr.no(Ok(ds, Nil{}, t, tr), tr, h)
    case Con{_, _} Nu.Turn.none{}:
      tr.no(Ok(ds, rs, t, tr), tr, h)
    case Nil{} Nu.Turn.wrong{}:
      tr.no(Ok(ds, Nil{}, t, tr), tr, h)
    case Con{_, _} Nu.Turn.wrong{}:
      tr.no(Ok(ds, rs, t, tr), tr, h)
    case Nil{} Nu.Turn.more{}:
      tr.no(Ok(ds, Nil{}, t, tr), tr, h)
    case Con{_, _} Nu.Turn.more{}:
      tr.no(Ok(ds, rs, t, tr), tr, h)

# the first turn
def snd0(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +n: Nat, r: Cd.Step, e: {Sp.Book.run(n, ds, i) == r : Cd.Step}) -> Snd(ds, Pg.Program.start(i), Nu.Step.turn(r)):
  match r:
    case Cd.Step.next{_}:
      {==}
    case Cd.Step.done{+v}:
      snd.val(ds, Pg.Program.start(i), v, Tn.sound(ds, Cd.State.run(2n, Nv.Book.code(ds), Sp.Book.begin(ds, i)), Pg.Program.start(i), Tn.first(ds, i), n, v, Fi.run0(i, ds, n, Cd.Step.done{v}, {==}, e)))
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

# the function that a request came with
def fnd.of(+ds: List<&2, Bk.Def>, -t: Bk.Term, -q: List<&2, Word(8n)>, -f: Cd.Val, h: Snd(ds, t, Nu.Turn.ask{q, f})) -> Fnd(ds, Some{f}):
  (_, tk, _, ho) = h
  (tk, ho)

def fnd.ask(+ds: List<&2, Bk.Def>, -T: Nu.Turn, -q: List<&2, Word(8n)>, -f: Cd.Val, e: {T == Nu.Turn.ask{q, f} : Nu.Turn}, h: Sigma<&2, &2, Bk.Term, t => Snd(ds, t, T)>) -> Fnd(ds, Some{f}):
  (t, g) = h
  fnd.of(ds, t, q, f, (%e : Snd(ds, t, _); g : Snd(ds, t, Nu.Turn.ask{q, f})))

# the turn of the function k with the input i
def fnd.turn(+ds: List<&2, Bk.Def>, k: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +n: Nat, h: Fnd(ds, k)) -> Sigma<&2, &2, Bk.Term, t => Snd(ds, t, Nu.Book.turn(n, ds, k, i))>:
  match k:
    case None{}:
      (Pg.Program.start(i), snd0(ds, i, n, Sp.Book.run(n, ds, i), {==}))
    case Some{+f}:
      (+tf, +ho) = h
      (Sn.Session.resume(tf, i), snd(ds, Nu.Turn.start(Some{f}, ds, i), Sn.Session.resume(tf, i), next.same(ds, f, tf, i, ho), n))

def waits.fnd(js: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, -k: Maybe<&2, Cd.Val>, w: Nu.Waits(js, k, ds)) -> Fnd(ds, k):
  match js:
    case Nil{}:
      %Equal.sym(Maybe<&2, Cd.Val>, k, None{}, w) : Fnd(ds, _)
      {==}
    case Con{+i, rest}:
      (+k0, +n, q, f, w0, e, ek) = w
      %Equal.sym(Maybe<&2, Cd.Val>, k, Some{f}, ek) : Fnd(ds, _)
      fnd.ask(ds, Nu.Book.turn(n, ds, k0, i), q, f, e, fnd.turn(ds, k0, i, n, waits.fnd(rest, ds, k0, w0)))

def never.of(+ds: List<&2, Bk.Def>, k: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +n: Nat, h: Fnd(ds, k), g: {Cd.State.run(n, Nv.Book.code(ds), Nu.Turn.start(k, ds, i)) == Cd.Step.wrong{} : Cd.Step}) -> Empty:
  match k:
    case None{}:
      Sp.naive.never_wrong(ds, i, n, g)
    case Some{+f}:
      (+tf, +ho) = h
      Tn.never_wrong(ds, Nu.Turn.start(Some{f}, ds, i), Sn.Session.resume(tf, i), next.same(ds, f, tf, i, ho), n, g)

def Nu.turn.never_wrong(ds, js, k, w, i, n, h):
  never.of(ds, k, i, n, waits.fnd(js, ds, k, w), h)

# What Eval says, K says
# ----------------------

# the run r of Eval as a step of a session: a value, or none
type AI<-ds: List<&2, Bk.Def>, -r: Maybe<Bk.Term>> is Data:
  AI.val{u: Bk.Term, e: {r == Some{u} : Maybe<Bk.Term>}, hv: E.Vl(ds, u)}
  AI.no{e: {Sn.Session.step_of(ds, r) == None{} : Maybe<&2, Sn.Session.Step>}}

def ai.if(b: Bool, -ds: List<&2, Bk.Def>, +u: Bk.Term, e: {El.Eval.vals(ds, u, False{}) == b : Bool}) -> AI<ds, Some{u}>:
  match b:
    case True{}:
      AI.val{u, {==}, e}
    case False{}:
      AI.no{(%Equal.sym(Bool, El.Eval.vals(ds, u, False{}), False{}, e) : {Sn.Session.step_of.if(_, u) == None{} : Maybe<&2, Sn.Session.Step>}; {==} : {Sn.Session.step_of(ds, Some{u}) == None{} : Maybe<&2, Sn.Session.Step>})}

def ai(r: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>) -> AI<ds, r>:
  match r:
    case None{}:
      AI.no{{==}}
    case Some{+u}:
      ai.if(El.Eval.vals(ds, u, False{}), ds, u, {==})

# no trace comes after a step that is none
def gives.no(rs: List<&2, List<&2, Word(8n)>>, -X: Type, -ds: List<&2, Bk.Def>, -s: Maybe<&2, Sn.Session.Step>, -ns: List<&2, Nat>, -tr: Sn.Session.Trace, e: {s == None{} : Maybe<&2, Sn.Session.Step>},
  h: {Sn.Session.gives.turn(ds, rs, s, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) -> X:
  match rs:
    case Nil{}:
      tr.no(X, tr, (%e : {Sn.Session.gives.turn(ds, Nil{}, _, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}; h : {None{} == Some{tr} : Maybe<&2, Sn.Session.Trace>}))
    case Con{r, rest}:
      tr.no(X, tr, (%e : {Sn.Session.gives.turn(ds, Con{r, rest}, _, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}; h : {None{} == Some{tr} : Maybe<&2, Sn.Session.Trace>}))
