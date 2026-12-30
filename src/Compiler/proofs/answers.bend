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
import ../../Shared/proofs/lin.bend as Li
import ../Naive/proofs/size.bend as Si
import ../Naive/proofs/peak.bend as Pk
import ../Naive/proofs/sessions.bend as Se
import ../Native/impl.bend as Nt
import ../Flow/spec.bend as Fs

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

def is_nil(xs: List<&2, Bytes()>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def no.nil(-X: Type, -q: Bytes(), -qs: List<&2, Bytes()>, h: {Nil{} == Con{q, qs} : List<&2, Bytes()>}) -> X:
  K.ft(X, Equal.cong(List<&2, Bytes()>, Bool, xs => is_nil(xs), Nil{}, Con{q, qs}, h))

def tail(xs: List<&2, Bytes()>) -> List<&2, Bytes()>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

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
      end.no(End.cons(q, Nt.End.memory{}, tr), tr, Nt.End.memory{}, {==}, h)
    case Nt.End.none{}:
      end.no(End.cons(q, Nt.End.none{}, tr), tr, Nt.End.none{}, {==}, h)
    case Nt.End.trap{}:
      end.no(End.cons(q, Nt.End.trap{}, tr), tr, Nt.End.trap{}, {==}, h)
    case Nt.End.wrong{}:
      end.no(End.cons(q, Nt.End.wrong{}, tr), tr, Nt.End.wrong{}, {==}, h)
    case Nt.End.more{}:
      end.no(End.cons(q, Nt.End.more{}, tr), tr, Nt.End.more{}, {==}, h)

# the first request
def reqs.head(q: Bytes(), p: Maybe<&2, Sn.Session.Trace>, +tr: Sn.Session.Trace, e: {Sn.Session.trace.cons(q, p) == Some{tr} : Maybe<&2, Sn.Session.Trace>}, +n: {Nil{} == reqs(tr) : List<&2, Bytes()>}, -X: Type) -> X:
  match p:
    case None{}:
      Se.tr.no(X, tr, e)
    case Some{+p0}:
      no.nil(X, q, reqs(p0), Equal.trans(List<&2, Bytes()>, Nil{}, reqs(tr), Con{q, reqs(p0)}, n, Equal.sym(List<&2, Bytes()>, Con{q, reqs(p0)}, reqs(tr), reqs.cons(q, p0, tr, e))))

# the requests of the trace p, when those of tr are q and qs
def reqs.tail(q: Bytes(), +p: Sn.Session.Trace, +tr: Sn.Session.Trace, e: {Sn.Session.trace.cons(q, Some{p}) == Some{tr} : Maybe<&2, Sn.Session.Trace>}, -q0: Bytes(), +qs: List<&2, Bytes()>, n: {Con{q0, qs} == reqs(tr) : List<&2, Bytes()>}) -> {qs == reqs(p) : List<&2, Bytes()>}:
  Equal.cong(List<&2, Bytes()>, List<&2, Bytes()>, xs => tail(xs), Con{q0, qs}, Con{q, reqs(p)},
    Equal.trans(List<&2, Bytes()>, Con{q0, qs}, reqs(tr), Con{q, reqs(p)}, n, Equal.sym(List<&2, Bytes()>, Con{q, reqs(p)}, reqs(tr), reqs.cons(q, p, tr, e))))

# The run of a program
# --------------------

# e: how the run ends after the request q with the answers that are used; E: with all
def same.con(+q: Bytes(), +e: Nt.End, +E: Nt.End, +tr: Sn.Session.Trace, -q0: Bytes(), +qs: List<&2, Bytes()>, +n: {Con{q0, qs} == reqs(tr) : List<&2, Bytes()>}, h: End.cons(q, e, tr),
  ih: @+p: Sn.Session.Trace -> @g: {qs == reqs(p) : List<&2, Bytes()>} -> @k: {e == Nu.Trace.end(p) : Nt.End} -> {E == Nu.Trace.end(p) : Nt.End}) -> {Nt.End.after(q, E) == Nu.Trace.end(tr) : Nt.End}:
  (+p, (k, +c)) = h
  %Equal.sym(Nt.End, E, Nu.Trace.end(p), ih(p, reqs.tail(q, p, tr, c, q0, qs, n), k)) : {Nt.End.after(q, _) == Nu.Trace.end(tr) : Nt.End}
  Se.tr.end.of(p, tr, q, c)

# a program asked with no answer: it says the request
def asked(+q: Bytes(), +tr: Sn.Session.Trace, h: {Nt.End.yield{[q]} == Nu.Trace.end(tr) : Nt.End}) -> {[q] == reqs(tr) : List<&2, Bytes()>}:
  Equal.cong(Sn.Session.Trace, List<&2, Bytes()>, t => reqs(t), Sn.Session.Trace.yield{[q]}, tr, Se.tr.some.inj(Sn.Session.Trace.yield{[q]}, tr, some.of(Nt.End.yield{[q]}, tr, h)))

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
      no.nil({Nt.End.after(q, Nt.Program.turns(rest, Nt.Program.turn(n, p, r, s), n, p)) == Nu.Trace.end(tr) : Nt.End}, q, Nil{},
        Equal.trans(List<&2, Bytes()>, Nil{}, reqs(tr), [q], e, Equal.sym(List<&2, Bytes()>, [q], reqs(tr), asked(q, tr, h))))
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
      same.con(q, Nt.Program.turns(used(rest, qs2), Nt.Program.turn(n, p, r, s), n, p), Nt.Program.turns(rest, Nt.Program.turn(n, p, r, s), n, p), tr, q0, qs2, e,
        end.cons(Nt.Program.turns(used(rest, qs2), Nt.Program.turn(n, p, r, s), n, p), q, tr, h), u => g => k => same.go(rest, qs2, Nt.Program.turn(n, p, r, s), n, p, u, g, k))

def same.if(ok: Bool, +rs: List<&2, Bytes()>, +t: Nt.Turn, +n: Nat, +p: Nt.Program, +tr: Sn.Session.Trace, h: {Nt.Program.run.if(ok, u => Nt.Program.turns(used(rs, reqs(tr)), t, n, p)) == Nu.Trace.end(tr) : Nt.End}) ->
  {Nt.Program.run.if(ok, u => Nt.Program.turns(rs, t, n, p)) == Nu.Trace.end(tr) : Nt.End}:
  match ok:
    case True{}:
      same.go(rs, reqs(tr), t, n, p, tr, {==}, h)
    case False{}:
      h

# a program that says tr with the answers that it uses says it with all of them
def same.run(+n: Nat, p: Nt.Program, +i: Bytes(), +rs: List<&2, Bytes()>, +max: Nat, +oks: List<&2, Bool>, +tr: Sn.Session.Trace, h: {Nt.Program.run(n, p, i, used(rs, reqs(tr)), max, oks) == Nu.Trace.end(tr) : Nt.End}) ->
  {Nt.Program.run(n, p, i, rs, max, oks) == Nu.Trace.end(tr) : Nt.End}:
  match p:
    case Nt.Program{+ps, +alloc, +run, +gs, +pages}:
      same.if(Nat.is_le(pages, max), rs, Nt.Program.turn(n, Nt.Program{ps, alloc, run, gs, pages}, i, Nt.State{Nil{}, gs, pages, max, oks}), n, Nt.Program{ps, alloc, run, gs, pages}, tr, h)

# What Eval says
# --------------

# eight times the room for the inputs us is at most G
def Few(-us: List<&2, Bytes()>, -G: Nat) -> Data:
  Li.Le(Nat.mul(8n, Fs.Inputs.room(us)), G)

def few.up(+us: List<&2, Bytes()>, +G: Nat, +H: Nat, h: Few(us, G), g: Li.Le(G, H)) -> Few(us, H):
  Si.le.trans(Nat.mul(8n, Fs.Inputs.room(us)), G, H, h, g)

# the bytes of an input are in words
def words.le(n: Nat) -> Li.Le(Nt.Byte.words(n), n):
  match n:
    case 0n:
      {==}
    case 8n+(+p):
      Si.le.trans(Nt.Byte.words(p), p, 7n+p, words.le(p), Li.lin([p], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.v{0n}}, {==}, {==}))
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

def double.le(n: Nat) -> Li.Le(Nat.double(n), Nat.mul(2n, n)):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Li.lin([p, Nat.double(p)], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==}, (double.le(p), {==}))

# The terms of bytes are large
# ----------------------------

def bit.size(b: Bool) -> Li.Le(3n, Pg.Term.size(Pg.Program.bit(b))):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def word.size(n: Nat, w: Word(n)) -> Li.Le(Nat.mul(8n, n), Pg.Term.size(Pg.Program.word(n, w))):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      match w:
        case WCon{+b, +t}:
          Li.lin([p, Pg.Term.size(Pg.Program.word(p, t)), Pg.Term.size(Pg.Program.bit(b))], [Li.Hy{1n, Li.Ex.mul{8n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.k{3n}, Li.Ex.v{2n}}],
            Li.Ex.mul{8n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}},
            Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{1n}}}}}, {==}, (word.size(p, t), (bit.size(b), {==})))

def bytes.size(i: Bytes()) -> Li.Le(Nat.mul(24n, List.length(&2, Word(8n), i)), Pg.Term.size(Pg.Program.bytes(i))):
  match i:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      Li.lin([List.length(&2, Word(8n), rest), Pg.Term.size(Pg.Program.bytes(rest)), Pg.Term.size(Pg.Program.word(8n, b))], [Li.Hy{1n, Li.Ex.mul{24n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.k{64n}, Li.Ex.v{2n}}],
        Li.Ex.mul{24n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}},
        Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{1n}}}}}, {==}, (bytes.size(rest), (word.size(8n, b), {==})))

def input.few(+i: Bytes()) -> Li.Le(Nat.mul(8n, Fs.Input.room(i)), Pg.Term.size(Pg.Program.bytes(i))):
  +n = List.length(&2, Word(8n), i)
  Li.lin([n, Nat.double(n), Nt.Byte.words(n), Pg.Term.size(Pg.Program.bytes(i))],
    [Li.Hy{8n, Li.Ex.v{1n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Hy{8n, Li.Ex.v{2n}, Li.Ex.v{0n}}, Li.Hy{1n, Li.Ex.mul{24n, Li.Ex.v{0n}}, Li.Ex.v{3n}}],
    Li.Ex.mul{8n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}, {==}, (double.le(n), (words.le(n), (bytes.size(i), {==}))))

# the input of a turn is in its first term
def turn.few(+n: Nat, +ds: List<&2, Bk.Def>, +f: Bk.Term, +i: Bytes()) -> Li.Le(Nat.mul(8n, Fs.Input.room(i)), Pg.Program.largest.go(n, ds, Bk.Term.App{Bk.Quan.Q1{}, f, Pg.Program.bytes(i)})):
  +t = {Bk.Term.App{Bk.Quan.Q1{}, f, Pg.Program.bytes(i)} : Bk.Term}
  Si.le.trans(Nat.mul(8n, Fs.Input.room(i)), Pg.Term.size(t), Pg.Program.largest.go(n, ds, t),
    Li.lin([Nat.mul(8n, Fs.Input.room(i)), Pg.Term.size(Pg.Program.bytes(i)), Pg.Term.size(f)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}}, {==}, (input.few(i), {==})), Se.largest.size(n, ds, t))

# The turns of Eval
# -----------------

# with the answers us, Eval says the trace o too; its terms are as large as with all
# answers (G), and have room for the answers
def Kept(+ds: List<&2, Bk.Def>, +us: List<&2, Bytes()>, +st: Maybe<&2, Sn.Session.Step>, +ns: List<&2, Nat>, +tr: Sn.Session.Trace, +G: Nat) -> Data:
  K.P2({Sn.Session.gives.turn(ds, us, st, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}, K.P2({Sn.Session.largest.turn(ds, us, st, ns) == G : Nat}, Few(us, G)))

def eval.asked(+q: Bytes(), +tr: Sn.Session.Trace, h: {Some{Sn.Session.Trace.yield{[q]}} == Some{tr} : Maybe<&2, Sn.Session.Trace>}) -> {[q] == reqs(tr) : List<&2, Bytes()>}:
  Equal.cong(Sn.Session.Trace, List<&2, Bytes()>, t => reqs(t), Sn.Session.Trace.yield{[q]}, tr, Se.tr.some.inj(Sn.Session.Trace.yield{[q]}, tr, h))

def eval.halted(+o: Bytes(), +tr: Sn.Session.Trace, h: {Some{Sn.Session.Trace.halt{Nil{}, o}} == Some{tr} : Maybe<&2, Sn.Session.Trace>}) -> {Nil{} == reqs(tr) : List<&2, Bytes()>}:
  Equal.cong(Sn.Session.Trace, List<&2, Bytes()>, t => reqs(t), Sn.Session.Trace.halt{Nil{}, o}, tr, Se.tr.some.inj(Sn.Session.Trace.halt{Nil{}, o}, tr, h))

def few.mx(-a: Nat, -b: Nat, -G: Nat, m: Pk.Mx<a, b>, ha: Li.Le(Nat.mul(8n, a), G), hb: Li.Le(Nat.mul(8n, b), G)) -> Li.Le(Nat.mul(8n, Nat.max(a, b)), G):
  match m:
    case Pk.Mx.l{e}:
      %e : Li.Le(Nat.mul(8n, _), G)
      ha
    case Pk.Mx.r{e}:
      %e : Li.Le(Nat.mul(8n, _), G)
      hb

def few.max(+a: Nat, +b: Nat, +G: Nat, +H: Nat, ha: Li.Le(Nat.mul(8n, a), G), hb: Li.Le(Nat.mul(8n, b), H)) -> Li.Le(Nat.mul(8n, Nat.max(a, b)), Nat.max(G, H)):
  few.mx(a, b, Nat.max(G, H), Pk.mx(a, b), Si.le.trans(Nat.mul(8n, a), G, Nat.max(G, H), ha, Pk.mx.l(G, H)), Si.le.trans(Nat.mul(8n, b), H, Nat.max(G, H), hb, Pk.mx.r(G, H)))

# the step after the answer r, which goes to k
def Next(+ds: List<&2, Bk.Def>, +n: Nat, +k: Bk.Term, +r: Bytes()) -> Maybe<&2, Sn.Session.Step>:
  Sn.Session.step_of(ds, El.Eval.steps(n, ds, Sn.Session.resume(k, r)))

def Then(+ds: List<&2, Bk.Def>, +q: Bytes(), +k: Bk.Term, +r: Bytes(), +us: List<&2, Bytes()>, +n: Nat, +ns: List<&2, Nat>, +tr: Sn.Session.Trace, +H: Nat) -> Data:
  Kept(ds, Con{r, us}, Some{Sn.Session.Step.do{q, k}}, Con{n, ns}, tr, Nat.max(Pg.Program.largest.go(n, ds, Sn.Session.resume(k, r)), H))

def eval.kept(+ds: List<&2, Bk.Def>, +q: Bytes(), +k: Bk.Term, +r: Bytes(), +us: List<&2, Bytes()>, +n: Nat, +ns: List<&2, Nat>, +tr: Sn.Session.Trace, +p: Sn.Session.Trace, +c: {Sn.Session.trace.cons(q, Some{p}) == Some{tr} : Maybe<&2, Sn.Session.Trace>}, +H: Nat,
  h: Kept(ds, us, Next(ds, n, k, r), ns, p, H)) -> Then(ds, q, k, r, us, n, ns, tr, H):
  (b, (+l, f)) = h
  +G = Pg.Program.largest.go(n, ds, Sn.Session.resume(k, r))
  ((%Equal.sym(Maybe<&2, Sn.Session.Trace>, Sn.Session.gives.turn(ds, us, Next(ds, n, k, r), ns), Some{p}, b) : {Sn.Session.trace.cons(q, _) == Some{tr} : Maybe<&2, Sn.Session.Trace>}; c
    : {Sn.Session.trace.cons(q, Sn.Session.gives.turn(ds, us, Next(ds, n, k, r), ns)) == Some{tr} : Maybe<&2, Sn.Session.Trace>}),
    (Equal.cong(Nat, Nat, x => Nat.max(G, x), Sn.Session.largest.turn(ds, us, Next(ds, n, k, r), ns), H, l), few.max(Fs.Input.room(r), Fs.Inputs.room(us), G, H, turn.few(n, ds, k, r), f)))

def eval.con(+ds: List<&2, Bk.Def>, +q: Bytes(), +k: Bk.Term, +r: Bytes(), +rest: List<&2, Bytes()>, +n: Nat, +ns: List<&2, Nat>, +tr: Sn.Session.Trace, -q0: Bytes(), +qs: List<&2, Bytes()>, +e: {Con{q0, qs} == reqs(tr) : List<&2, Bytes()>},
  h: Se.Cons(q, Sn.Session.gives.turn(ds, rest, Next(ds, n, k, r), ns), tr),
  ih: @+p: Sn.Session.Trace -> @+g: {qs == reqs(p) : List<&2, Bytes()>} -> @+a: {Sn.Session.gives.turn(ds, rest, Next(ds, n, k, r), ns) == Some{p} : Maybe<&2, Sn.Session.Trace>} -> Kept(ds, used(rest, qs), Next(ds, n, k, r), ns, p, Sn.Session.largest.turn(ds, rest, Next(ds, n, k, r), ns))) ->
  Then(ds, q, k, r, used(rest, qs), n, ns, tr, Sn.Session.largest.turn(ds, rest, Next(ds, n, k, r), ns)):
  (+p, (+a, +c)) = h
  eval.kept(ds, q, k, r, used(rest, qs), n, ns, tr, p, c, Sn.Session.largest.turn(ds, rest, Next(ds, n, k, r), ns), ih(p, reqs.tail(q, p, tr, c, q0, qs, e), a))

# rs: the answers of the host; qs: the requests of tr
def eval.go(rs: List<&2, Bytes()>, qs: List<&2, Bytes()>, st: Maybe<&2, Sn.Session.Step>, ns: List<&2, Nat>, +ds: List<&2, Bk.Def>, +tr: Sn.Session.Trace, +e: {qs == reqs(tr) : List<&2, Bytes()>},
  +h: {Sn.Session.gives.turn(ds, rs, st, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) -> Kept(ds, used(rs, qs), st, ns, tr, Sn.Session.largest.turn(ds, rs, st, ns)):
  match rs qs st ns:
    case Nil{} _ +st0 +ns0:
      (h, ({==}, Li.le.zero(Sn.Session.largest.turn(ds, Nil{}, st0, ns0))))
    case Con{+r, +rest} +qs0 None{} +ns0:
      Se.tr.no(Kept(ds, used(Con{r, rest}, qs0), None{}, ns0, tr, Sn.Session.largest.turn(ds, Con{r, rest}, None{}, ns0)), tr, h)
    case Con{+r, +rest} Nil{} Some{Sn.Session.Step.halt{+o}} +ns0:
      (h, ({==}, {==}))
    case Con{+r, +rest} Con{+q0, +qs2} Some{Sn.Session.Step.halt{+o}} +ns0:
      no.nil(Kept(ds, Con{r, used(rest, qs2)}, Some{Sn.Session.Step.halt{o}}, ns0, tr, Sn.Session.largest.turn(ds, Con{r, rest}, Some{Sn.Session.Step.halt{o}}, ns0)), q0, qs2,
        Equal.trans(List<&2, Bytes()>, Nil{}, reqs(tr), Con{q0, qs2}, eval.halted(o, tr, h), Equal.sym(List<&2, Bytes()>, Con{q0, qs2}, reqs(tr), e)))
    case Con{+r, +rest} +qs0 Some{Sn.Session.Step.do{+q, +k}} Nil{}:
      Se.tr.no(Kept(ds, used(Con{r, rest}, qs0), Some{Sn.Session.Step.do{q, k}}, Nil{}, tr, Sn.Session.largest.turn(ds, Con{r, rest}, Some{Sn.Session.Step.do{q, k}}, Nil{})), tr, h)
    case Con{+r, +rest} Nil{} Some{Sn.Session.Step.do{+q, +k}} Con{+n, +ns2}:
      reqs.head(q, Sn.Session.gives.turn(ds, rest, Next(ds, n, k, r), ns2), tr, h, e, Kept(ds, Nil{}, Some{Sn.Session.Step.do{q, k}}, Con{n, ns2}, tr, Sn.Session.largest.turn(ds, Con{r, rest}, Some{Sn.Session.Step.do{q, k}}, Con{n, ns2})))
    case Con{+r, +rest} Con{+q0, +qs2} Some{Sn.Session.Step.do{+q, +k}} Con{+n, +ns2}:
      eval.con(ds, q, k, r, rest, n, ns2, tr, q0, qs2, e, Se.cons.inv(q, Sn.Session.gives.turn(ds, rest, Next(ds, n, k, r), ns2), tr, h), p => g => a => eval.go(rest, qs2, Next(ds, n, k, r), ns2, ds, p, g, a))

# The run of Eval
# ---------------

# with the answers us, Eval says tr too; its terms are as large as with all answers rs, and
# have room for the inputs
def Used(+ds: List<&2, Bk.Def>, +ns: List<&2, Nat>, +i: Bytes(), +rs: List<&2, Bytes()>, +us: List<&2, Bytes()>, +tr: Sn.Session.Trace) -> Data:
  K.P2({Sn.Session.gives.of(Some{ds}, ns, i, us) == Some{tr} : Maybe<&2, Sn.Session.Trace>}, K.P2({Sn.Session.largest.of(Some{ds}, ns, i, us) == Sn.Session.largest.of(Some{ds}, ns, i, rs) : Nat},
    Few(Con{i, us}, Sn.Session.largest.of(Some{ds}, ns, i, rs))))

def First(+ds: List<&2, Bk.Def>, +n: Nat, +i: Bytes()) -> Maybe<&2, Sn.Session.Step>:
  Sn.Session.step_of(ds, El.Eval.steps(n, ds, Pg.Program.start(i)))

def eval.first(+ds: List<&2, Bk.Def>, +n: Nat, +ns: List<&2, Nat>, +i: Bytes(), +rs: List<&2, Bytes()>, +us: List<&2, Bytes()>, +tr: Sn.Session.Trace,
  h: Kept(ds, us, First(ds, n, i), ns, tr, Sn.Session.largest.turn(ds, rs, First(ds, n, i), ns))) -> Used(ds, Con{n, ns}, i, rs, us, tr):
  (a, (b, f)) = h
  +G = Pg.Program.largest.go(n, ds, Pg.Program.start(i))
  +H = Sn.Session.largest.turn(ds, rs, First(ds, n, i), ns)
  (a, (Equal.cong(Nat, Nat, x => Nat.max(G, x), Sn.Session.largest.turn(ds, us, First(ds, n, i), ns), H, b), few.max(Fs.Input.room(i), Fs.Inputs.room(us), G, H, turn.few(n, ds, Bk.Term.Ref{Pg.Program.name.main()}, i), f)))

def eval.used(+ds: List<&2, Bk.Def>, ns: List<&2, Nat>, +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace, h: {Sn.Session.gives.of(Some{ds}, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) -> Used(ds, ns, i, rs, used(rs, reqs(tr)), tr):
  match ns:
    case Nil{}:
      Se.tr.no(Used(ds, Nil{}, i, rs, used(rs, reqs(tr)), tr), tr, h)
    case Con{+n, +ns2}:
      eval.first(ds, n, ns2, i, rs, used(rs, reqs(tr)), tr, eval.go(rs, reqs(tr), First(ds, n, i), ns2, ds, tr, {==}, h))
