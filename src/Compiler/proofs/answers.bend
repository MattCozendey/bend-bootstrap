# compiler: the answers that a session uses
# =========================================
#
# The host may have more answers than the program asks for. A session that says tr uses one
# answer for each request but the last one of a yield; the others change nothing.

import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../../Session/impl.bend as Sn
import ../Naive/turns.bend as Nu
import ../Naive/proofs/kit.bend as K
import ../../Shared/proofs/kit.bend as Kt
import ../../Shared/proofs/lin.bend as L
import ../Naive/proofs/size.bend as Si
import ../Naive/proofs/peak.bend as Pk
import ../Naive/proofs/sessions.bend as Se
import ../Native/impl.bend as Nt
import ../Flow/spec.bend as Fs
import ../../Shared/proofs/split.bend as By

def Bytes() -> Data:
  List<&2, Word(8n)>

def reqs(tr: Sn.Session.Trace) -> List<&2, Bytes()>:
  match tr:
    case Sn.Session.Trace.halt{rs, _}:
      rs
    case Sn.Session.Trace.yield{rs}:
      rs

# the answers among rs that a session with the requests qs uses
def used(rs: List<&2, Bytes()>, qs: List<&2, Bytes()>) -> List<&2, Bytes()>:
  match rs qs:
    case Con{r, rest} Con{_, qs2}:
      Con{r, used(rest, qs2)}
    case _ _:
      Nil{}

def no.nil(-X: Type, -q: Bytes(), -qs: List<&2, Bytes()>, h: {Nil{} == Con{q, qs} : List<&2, Bytes()>}) -> X:
  K.ft(X, Equal.cong(List<&2, Bytes()>, Bool, xs => {\{Nil: True{}; \{Con: _ => _ => False{}; \{}}} : @xs2: List<&2, Bytes()> -> Bool}(xs), Nil{}, Con{q, qs}, h))

# the requests of a trace that starts with q
def reqs.cons(q: Bytes(), p: Sn.Session.Trace, +tr: Sn.Session.Trace, e: {Sn.Session.trace.cons(q, Some{p}) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) -> {Con{q, reqs(p)} == reqs(tr) : List<&2, Bytes()>}:
  match p:
    case Sn.Session.Trace.halt{+rs, +o}:
      Equal.cong(Sn.Session.Trace, List<&2, Bytes()>, t => reqs(t), Sn.Session.Trace.halt{Con{q, rs}, o}, tr, Se.tr.some.inj(Sn.Session.Trace.halt{Con{q, rs}, o}, tr, e))
    case Sn.Session.Trace.yield{+rs}:
      Equal.cong(Sn.Session.Trace, List<&2, Bytes()>, t => reqs(t), Sn.Session.Trace.yield{Con{q, rs}}, tr, Se.tr.some.inj(Sn.Session.Trace.yield{Con{q, rs}}, tr, e))

# The program
# -----------

# e says tr, after the request q
def End.cons(-q: Bytes(), -e: Nt.End, -tr: Sn.Session.Trace) -> Data:
  Sigma<&2, &2, Sn.Session.Trace, p => K.P2({e == Nu.Trace.end(p) : Nt.End}, {Sn.Session.trace.cons(q, Some{p}) == Some{tr} : Maybe<&2, Sn.Session.Trace>})>

def end.no(-X: Type, tr: Sn.Session.Trace, -e: Nt.End, n: {Se.tr.of(e) == None{} : Maybe<&2, Sn.Session.Trace>}, h: {e == Nu.Trace.end(tr) : Nt.End}) -> X:
  Se.tr.no(X, tr, Equal.trans(Maybe<&2, Sn.Session.Trace>, None{}, Se.tr.of(e), Some{tr}, Equal.sym(Maybe<&2, Sn.Session.Trace>, Se.tr.of(e), None{}, n),
    (%Equal.sym(Nt.End, e, Nu.Trace.end(tr), h) : {Se.tr.of(_) == Some{tr} : Maybe<&2, Sn.Session.Trace>}; Se.tr.end(tr) : {Se.tr.of(e) == Some{tr} : Maybe<&2, Sn.Session.Trace>})))

def some.of(+e: Nt.End, +tr: Sn.Session.Trace, h: {e == Nu.Trace.end(tr) : Nt.End}) -> {Se.tr.of(e) == Some{tr} : Maybe<&2, Sn.Session.Trace>}:
  %Equal.sym(Nt.End, e, Nu.Trace.end(tr), h) : {Se.tr.of(_) == Some{tr} : Maybe<&2, Sn.Session.Trace>}
  Se.tr.end(tr)

def end.cons(e: Nt.End, +q: Bytes(), +tr: Sn.Session.Trace, h: {Nt.End.after(q, e) == Nu.Trace.end(tr) : Nt.End}) -> End.cons(q, e, tr):
  match e:
    case Nt.End.halt{+rs, +o}:
      (Sn.Session.Trace.halt{rs, o}, {==}, some.of(Nt.End.halt{Con{q, rs}, o}, tr, h))
    case Nt.End.yield{+rs}:
      (Sn.Session.Trace.yield{rs}, {==}, some.of(Nt.End.yield{Con{q, rs}}, tr, h))
    case Nt.End.memory{}:
      end.no(End.cons(q, e, tr), tr, e, {==}, h)
    case Nt.End.none{}:
      end.no(End.cons(q, e, tr), tr, e, {==}, h)
    case Nt.End.trap{}:
      end.no(End.cons(q, e, tr), tr, e, {==}, h)
    case Nt.End.wrong{}:
      end.no(End.cons(q, e, tr), tr, e, {==}, h)
    case Nt.End.more{}:
      end.no(End.cons(q, e, tr), tr, e, {==}, h)

# the requests of the trace p, when those of tr are q and qs
def reqs.tail(q: Bytes(), +p: Sn.Session.Trace, +tr: Sn.Session.Trace, e: {Sn.Session.trace.cons(q, Some{p}) == Some{tr} : Maybe<&2, Sn.Session.Trace>}, -q0: Bytes(), +qs: List<&2, Bytes()>, n: {Con{q0, qs} == reqs(tr) : List<&2, Bytes()>}) -> {qs == reqs(p) : List<&2, Bytes()>}:
  Equal.cong(List<&2, Bytes()>, List<&2, Bytes()>, xs => {\{Nil: Nil{}; \{Con: _ => rest => rest; \{}}} : @xs2: List<&2, Bytes()> -> List<&2, Bytes()>}(xs), Con{q0, qs}, Con{q, reqs(p)},
    Equal.trans(List<&2, Bytes()>, Con{q0, qs}, reqs(tr), Con{q, reqs(p)}, n, Equal.sym(List<&2, Bytes()>, Con{q, reqs(p)}, reqs(tr), reqs.cons(q, p, tr, e))))

# rs: the answers of the host; qs: the requests of tr
def same.go(rs: List<&2, Bytes()>, qs: List<&2, Bytes()>, t: Nt.Turn, +n: Nat, +p: Nt.Program, +tr: Sn.Session.Trace, +e: {qs == reqs(tr) : List<&2, Bytes()>}, h: {Nt.Program.turns(used(rs, qs), t, n, p) == Nu.Trace.end(tr) : Nt.End}) ->
  {Nt.Program.turns(rs, t, n, p) == Nu.Trace.end(tr) : Nt.End}:
  match rs qs t:
    case Nil{} _ _:
      h
    case Con{_, _} Nil{} Nt.Turn.halt{_}:
      h
    case Con{_, _} Nil{} Nt.Turn.memory{}:
      h
    case Con{_, _} Nil{} Nt.Turn.none{}:
      h
    case Con{_, _} Nil{} Nt.Turn.trap{}:
      h
    case Con{_, _} Nil{} Nt.Turn.wrong{}:
      h
    case Con{_, _} Nil{} Nt.Turn.more{}:
      h
    case Con{+r, +rest} Nil{} Nt.Turn.ask{+q, +s}:
      no.nil({Nt.End.after(q, Nt.Program.turns(rest, Nt.Program.turn(n, p, r, s), n, p)) == Nu.Trace.end(tr) : Nt.End}, q, qs,
        Equal.trans(List<&2, Bytes()>, qs, reqs(tr), [q], e, Equal.sym(List<&2, Bytes()>, [q], reqs(tr), Equal.cong(Sn.Session.Trace, List<&2, Bytes()>, t2 => reqs(t2), Sn.Session.Trace.yield{[q]}, tr, Se.tr.some.inj(Sn.Session.Trace.yield{[q]}, tr, some.of(Nt.End.yield{[q]}, tr, h))))))
    case Con{_, _} Con{_, _} Nt.Turn.halt{_}:
      h
    case Con{_, _} Con{_, _} Nt.Turn.memory{}:
      h
    case Con{_, _} Con{_, _} Nt.Turn.none{}:
      h
    case Con{_, _} Con{_, _} Nt.Turn.trap{}:
      h
    case Con{_, _} Con{_, _} Nt.Turn.wrong{}:
      h
    case Con{_, _} Con{_, _} Nt.Turn.more{}:
      h
    case Con{+r, +rest} Con{+q0, +qs2} Nt.Turn.ask{+q, +s}:
      {\{Tuple: +p2 => \{Tuple: k2 => +c => (%Equal.sym(Nt.End, Nt.Program.turns(rest, Nt.Program.turn(n, p, r, s), n, p), Nu.Trace.end(p2), same.go(rest, qs2, Nt.Program.turn(n, p, r, s), n, p, p2, reqs.tail(q, p2, tr, c, q0, qs2, e), k2)) : {Nt.End.after(q, _) == Nu.Trace.end(tr) : Nt.End}; Se.tr.end.of(p2, tr, q, c)); \{}}; \{}} : @h2: End.cons(q, Nt.Program.turns(used(rest, qs2), Nt.Program.turn(n, p, r, s), n, p), tr) -> {Nt.End.after(q, Nt.Program.turns(rest, Nt.Program.turn(n, p, r, s), n, p)) == Nu.Trace.end(tr) : Nt.End}}(end.cons(Nt.Program.turns(used(rest, qs2), Nt.Program.turn(n, p, r, s), n, p), q, tr, h))

# a program that says tr with the answers that it uses says it with all of them
def same.run(+n: Nat, +p: Nt.Program, +i: Bytes(), +rs: List<&2, Bytes()>, +max: Nat, +oks: List<&2, Bool>, +tr: Sn.Session.Trace, h: {Nt.Program.run(n, p, i, used(rs, reqs(tr)), max, oks) == Nu.Trace.end(tr) : Nt.End}) ->
  {Nt.Program.run(n, p, i, rs, max, oks) == Nu.Trace.end(tr) : Nt.End}:
  match p:
    case Nt.Program{+ps, +alloc, +run, +gs, +pages}:
      By.bool(Nat.is_le(pages, max), ok => @h2: {Nt.Program.run.if(ok, u => Nt.Program.turns(used(rs, reqs(tr)), Nt.Program.turn(n, p, i, Nt.State{Nil{}, gs, pages, max, oks}), n, p)) == Nu.Trace.end(tr) : Nt.End} -> {Nt.Program.run.if(ok, u => Nt.Program.turns(rs, Nt.Program.turn(n, p, i, Nt.State{Nil{}, gs, pages, max, oks}), n, p)) == Nu.Trace.end(tr) : Nt.End}, h2 => same.go(rs, reqs(tr), Nt.Program.turn(n, p, i, Nt.State{Nil{}, gs, pages, max, oks}), n, p, tr, {==}, h2), h2 => h2)(h)

# What Eval says
# --------------

# eight times the room for the inputs us is at most G
def Few(-us: List<&2, Bytes()>, -G: Nat) -> Data:
  L.Le(Nat.mul(8n, Fs.Inputs.room(us)), G)

# the bytes of an input are in words
def words.le(n: Nat) -> L.Le(Nt.Byte.words(n), n):
  match n:
    case 0n:
      {==}
    case 8n+(+p):
      Si.le.trans(Nt.Byte.words(p), p, 7n+p, words.le(p), L.le([p], Nil{}, L.V{0n}, L.P{L.C{7n}, L.V{0n}}, {==}))
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}

def double.le(n: Nat) -> L.Le(Nat.double(n), Nat.mul(2n, n)):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      L.le([p, Nat.double(p)], [L.F{L.V{1n}, L.M{2n, L.V{0n}}}], L.P{L.C{2n}, L.V{1n}}, L.M{2n, L.P{L.C{1n}, L.V{0n}}}, (double.le(p), {==}))

def word.size(n: Nat, w: Word(n)) -> L.Le(Nat.mul(8n, n), Pg.Term.size(Pg.Program.word(n, w))):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      match w:
        case WCon{+b, +t}:
          L.le([p, Pg.Term.size(Pg.Program.word(p, t)), Pg.Term.size(Pg.Program.bit(b))], [L.F{L.M{8n, L.V{0n}}, L.V{1n}}, L.F{L.C{3n}, L.V{2n}}], L.M{8n, L.P{L.C{1n}, L.V{0n}}}, L.P{L.C{3n}, L.P{L.V{2n}, L.P{L.C{1n}, L.P{L.V{1n}, L.C{1n}}}}}, (word.size(p, t), (By.bool(b, b2 => L.Le(3n, Pg.Term.size(Pg.Program.bit(b2))), {==}, {==}), {==})))

def bytes.size(i: Bytes()) -> L.Le(Nat.mul(24n, List.length(&2, Word(8n), i)), Pg.Term.size(Pg.Program.bytes(i))):
  match i:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      L.le([List.length(&2, Word(8n), rest), Pg.Term.size(Pg.Program.bytes(rest)), Pg.Term.size(Pg.Program.word(8n, b))], [L.F{L.M{24n, L.V{0n}}, L.V{1n}}, L.F{L.C{64n}, L.V{2n}}], L.M{24n, L.P{L.C{1n}, L.V{0n}}}, L.P{L.C{3n}, L.P{L.V{2n}, L.P{L.C{1n}, L.P{L.V{1n}, L.C{1n}}}}}, (bytes.size(rest), (word.size(8n, b), {==})))

# the input of a turn is in its first term
def turn.few(+n: Nat, +ds: List<&2, Bk.Def>, +f: Bk.Term, +i: Bytes()) -> L.Le(Nat.mul(8n, Fs.Input.room(i)), Pg.Program.largest.go(n, ds, Bk.Term.App{Bk.Quan.Q1{}, f, Pg.Program.bytes(i)})):
  +t = {Bk.Term.App{Bk.Quan.Q1{}, f, Pg.Program.bytes(i)} : Bk.Term}
  Si.le.trans(Nat.mul(8n, Fs.Input.room(i)), Pg.Term.size(t), Pg.Program.largest.go(n, ds, t),
    L.le([Nat.mul(8n, Fs.Input.room(i)), Pg.Term.size(Pg.Program.bytes(i)), Pg.Term.size(f)], [L.F{L.V{0n}, L.V{1n}}], L.V{0n}, L.P{L.C{1n}, L.P{L.V{2n}, L.V{1n}}}, ((+n2 = List.length(&2, Word(8n), i); L.le([n2, Nat.double(n2), Nt.Byte.words(n2), Pg.Term.size(Pg.Program.bytes(i))], [L.W{8n, L.V{1n}, L.M{2n, L.V{0n}}}, L.W{8n, L.V{2n}, L.V{0n}}, L.F{L.M{24n, L.V{0n}}, L.V{3n}}], L.M{8n, L.P{L.V{1n}, L.V{2n}}}, L.V{3n}, (double.le(n2), (words.le(n2), (bytes.size(i), {==}))))), {==})), Se.largest.size(n, ds, t))

# The turns of Eval
# -----------------

# with the answers us, Eval says the trace o too; its terms are as large as with all
# answers (G), and have room for the answers
def Kept(+ds: List<&2, Bk.Def>, +us: List<&2, Bytes()>, +st: Maybe<&2, Sn.Session.Step>, +ns: List<&2, Nat>, +tr: Sn.Session.Trace, +G: Nat) -> Data:
  K.P2({Sn.Session.gives.turn(ds, us, st, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}, K.P2({Sn.Session.largest.turn(ds, us, st, ns) == G : Nat}, Few(us, G)))

def few.max(+a: Nat, +b: Nat, +G: Nat, +H: Nat, ha: L.Le(Nat.mul(8n, a), G), hb: L.Le(Nat.mul(8n, b), H)) -> L.Le(Nat.mul(8n, Nat.max(a, b)), Nat.max(G, H)):
  {\{Pk.Mx.l: e => (%e : L.Le(Nat.mul(8n, _), Nat.max(G, H)); Si.le.trans(Nat.mul(8n, a), G, Nat.max(G, H), ha, Pk.mx.l(G, H))); \{Pk.Mx.r: e => (%e : L.Le(Nat.mul(8n, _), Nat.max(G, H)); Si.le.trans(Nat.mul(8n, b), H, Nat.max(G, H), hb, Pk.mx.r(G, H))); \{}}} : @m2: Pk.Mx<a, b> -> L.Le(Nat.mul(8n, Nat.max(a, b)), Nat.max(G, H))}(Pk.mx(a, b))

# the step after the answer r, which goes to k
def Next(+ds: List<&2, Bk.Def>, +n: Nat, +k: Bk.Term, +r: Bytes()) -> Maybe<&2, Sn.Session.Step>:
  Sn.Session.step_of(ds, El.Eval.steps(n, ds, Sn.Session.resume(k, r)))

def Then(+ds: List<&2, Bk.Def>, +q: Bytes(), +k: Bk.Term, +r: Bytes(), +us: List<&2, Bytes()>, +n: Nat, +ns: List<&2, Nat>, +tr: Sn.Session.Trace, +H: Nat) -> Data:
  Kept(ds, Con{r, us}, Some{Sn.Session.Step.do{q, k}}, Con{n, ns}, tr, Nat.max(Pg.Program.largest.go(n, ds, Sn.Session.resume(k, r)), H))

# rs: the answers of the host; qs: the requests of tr
def eval.go(+rs: List<&2, Bytes()>, +qs: List<&2, Bytes()>, +st: Maybe<&2, Sn.Session.Step>, +ns: List<&2, Nat>, +ds: List<&2, Bk.Def>, +tr: Sn.Session.Trace, +e: {qs == reqs(tr) : List<&2, Bytes()>},
  +h: {Sn.Session.gives.turn(ds, rs, st, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) -> Kept(ds, used(rs, qs), st, ns, tr, Sn.Session.largest.turn(ds, rs, st, ns)):
  match rs qs st ns:
    case Nil{} _ +st0 +ns0:
      (h, ({==}, Kt.le.of_zero(Sn.Session.largest.turn(ds, rs, st0, ns0))))
    case Con{+r, +rest} +qs0 None{} +ns0:
      Se.tr.no(Kept(ds, used(rs, qs0), st, ns0, tr, Sn.Session.largest.turn(ds, rs, st, ns0)), tr, h)
    case Con{_, _} Nil{} Some{Sn.Session.Step.halt{_}} +ns0:
      (h, ({==}, {==}))
    case Con{+r, +rest} Con{+q0, +qs2} Some{Sn.Session.Step.halt{+o}} +ns0:
      no.nil(Kept(ds, Con{r, used(rest, qs2)}, st, ns0, tr, Sn.Session.largest.turn(ds, rs, st, ns0)), q0, qs2,
        Equal.trans(List<&2, Bytes()>, Nil{}, reqs(tr), qs, Equal.cong(Sn.Session.Trace, List<&2, Bytes()>, t => reqs(t), Sn.Session.Trace.halt{Nil{}, o}, tr, Se.tr.some.inj(Sn.Session.Trace.halt{Nil{}, o}, tr, h)), Equal.sym(List<&2, Bytes()>, qs, reqs(tr), e)))
    case Con{+r, +rest} +qs0 Some{Sn.Session.Step.do{+q, +k}} Nil{}:
      Se.tr.no(Kept(ds, used(rs, qs0), st, ns, tr, Sn.Session.largest.turn(ds, rs, st, ns)), tr, h)
    case Con{+r, +rest} Nil{} Some{Sn.Session.Step.do{+q, +k}} Con{+n, +ns2}:
      By.maybe(Sn.Session.Trace, Sn.Session.gives.turn(ds, rest, Next(ds, n, k, r), ns2), p2 => @e2: {Sn.Session.trace.cons(q, p2) == Some{tr} : Maybe<&2, Sn.Session.Trace>} -> Kept(ds, qs, st, ns, tr, Sn.Session.largest.turn(ds, rs, st, ns)), e2 => Se.tr.no(Kept(ds, qs, st, ns, tr, Sn.Session.largest.turn(ds, rs, st, ns)), tr, e2), +p0 => e2 => no.nil(Kept(ds, qs, st, ns, tr, Sn.Session.largest.turn(ds, rs, st, ns)), q, reqs(p0), Equal.trans(List<&2, Bytes()>, Nil{}, reqs(tr), Con{q, reqs(p0)}, e, Equal.sym(List<&2, Bytes()>, Con{q, reqs(p0)}, reqs(tr), reqs.cons(q, p0, tr, e2)))))(h)
    case Con{+r, +rest} Con{+q0, +qs2} Some{Sn.Session.Step.do{+q, +k}} Con{+n, +ns2}:
      {\{Tuple: +p3 => \{Tuple: +a2 => +c => {\{Tuple: b => \{Tuple: +l => f => (+G = Pg.Program.largest.go(n, ds, Sn.Session.resume(k, r)); ((%Equal.sym(Maybe<&2, Sn.Session.Trace>, Sn.Session.gives.turn(ds, used(rest, qs2), Next(ds, n, k, r), ns2), Some{p3}, b) : {Sn.Session.trace.cons(q, _) == Some{tr} : Maybe<&2, Sn.Session.Trace>}; c : {Sn.Session.trace.cons(q, Sn.Session.gives.turn(ds, used(rest, qs2), Next(ds, n, k, r), ns2)) == Some{tr} : Maybe<&2, Sn.Session.Trace>}), (Equal.cong(Nat, Nat, x => Nat.max(G, x), Sn.Session.largest.turn(ds, used(rest, qs2), Next(ds, n, k, r), ns2), Sn.Session.largest.turn(ds, rest, Next(ds, n, k, r), ns2), l), few.max(Fs.Input.room(r), Fs.Inputs.room(used(rest, qs2)), G, Sn.Session.largest.turn(ds, rest, Next(ds, n, k, r), ns2), turn.few(n, ds, k, r), f)))); \{}}; \{}} : @h2: Kept(ds, used(rest, qs2), Next(ds, n, k, r), ns2, p3, Sn.Session.largest.turn(ds, rest, Next(ds, n, k, r), ns2)) -> Then(ds, q, k, r, used(rest, qs2), n, ns2, tr, Sn.Session.largest.turn(ds, rest, Next(ds, n, k, r), ns2))}(eval.go(rest, qs2, Next(ds, n, k, r), ns2, ds, p3, reqs.tail(q, p3, tr, c, q0, qs2, e), a2)); \{}}; \{}} : @h3: Se.Cons(q, Sn.Session.gives.turn(ds, rest, Next(ds, n, k, r), ns2), tr) -> Then(ds, q, k, r, used(rest, qs2), n, ns2, tr, Sn.Session.largest.turn(ds, rest, Next(ds, n, k, r), ns2))}(Se.cons.inv(q, Sn.Session.gives.turn(ds, rest, Next(ds, n, k, r), ns2), tr, h))

# The run of Eval
# ---------------

# with the answers us, Eval says tr too; its terms are as large as with all answers rs, and
# have room for the inputs
def Used(+ds: List<&2, Bk.Def>, +ns: List<&2, Nat>, +i: Bytes(), +rs: List<&2, Bytes()>, +us: List<&2, Bytes()>, +tr: Sn.Session.Trace) -> Data:
  K.P2({Sn.Session.gives.of(Some{ds}, ns, i, us) == Some{tr} : Maybe<&2, Sn.Session.Trace>}, K.P2({Sn.Session.largest.of(Some{ds}, ns, i, us) == Sn.Session.largest.of(Some{ds}, ns, i, rs) : Nat},
    Few(Con{i, us}, Sn.Session.largest.of(Some{ds}, ns, i, rs))))

def First(+ds: List<&2, Bk.Def>, +n: Nat, +i: Bytes()) -> Maybe<&2, Sn.Session.Step>:
  Sn.Session.step_of(ds, El.Eval.steps(n, ds, Pg.Program.start(i)))

def eval.used(+ds: List<&2, Bk.Def>, ns: List<&2, Nat>, +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace, h: {Sn.Session.gives.of(Some{ds}, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) -> Used(ds, ns, i, rs, used(rs, reqs(tr)), tr):
  match ns:
    case Nil{}:
      Se.tr.no(Used(ds, ns, i, rs, used(rs, reqs(tr)), tr), tr, h)
    case Con{+n, +ns2}:
      {\{Tuple: a => \{Tuple: b => f => (+G = Pg.Program.largest.go(n, ds, Pg.Program.start(i)); +H = Sn.Session.largest.turn(ds, rs, First(ds, n, i), ns2); (a, (Equal.cong(Nat, Nat, x => Nat.max(G, x), Sn.Session.largest.turn(ds, used(rs, reqs(tr)), First(ds, n, i), ns2), H, b), few.max(Fs.Input.room(i), Fs.Inputs.room(used(rs, reqs(tr))), G, H, turn.few(n, ds, Bk.Term.Ref{Pg.Program.name.main()}, i), f)))); \{}}; \{}} : @h2: Kept(ds, used(rs, reqs(tr)), First(ds, n, i), ns2, tr, Sn.Session.largest.turn(ds, rs, First(ds, n, i), ns2)) -> Used(ds, Con{n, ns2}, i, rs, used(rs, reqs(tr)), tr)}(eval.go(rs, reqs(tr), First(ds, n, i), ns2, ds, tr, {==}, h))
