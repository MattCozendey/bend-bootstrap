# selection: the turns of a joined program
# ========================================
#
# A turn of a joined program ends as the turn of p, in no more words (join_spec.bend). So all
# turns of a run do. Each turn has its own number of steps: a run that ended stays so with more
# steps, so the sum of these numbers serves all turns.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Recode/proofs/turn.bend as Rt
import ../../Recode/proofs/twin.bend as Rj
import ../impl.bend as Sl
import ./better.bend as Be
import ./join_ok.bend as Jo
import ./join_spec.bend as J
import ./join_turn.bend as Jt
import ./run_flow.bend as Rf
import ./spec.bend as Ss
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/arith.bend as A1


def Bls() -> Data:
  List<&2, Fl.Block>

def In() -> Data:
  List<&2, Word(8n)>

def Rs() -> Data:
  List<&2, In()>

def Fun() -> Data:
  Maybe<&2, Fl.Val>

# More steps
# ----------

# a run that ended holds no more words
def words.stays(n: Nat, +k: Nat, +bs: Bls(), t: Fl.Step, +h: K.No(Rf.is_next(Fl.State.run(n, bs, t)))) -> {Fs.Run.words(Nat.add(n, k), bs, t) == Fs.Run.words(n, bs, t) : Nat}:
  match n k t:
    case 0n _ Fl.Step.next{_}:
      K.ft({Fs.Run.words(k, bs, t) == 0n : Nat}, h)
    case 0n 0n Fl.Step.done{_}:
      {==}
    case 0n 1n+_ Fl.Step.done{_}:
      {==}
    case 0n _ Fl.Step.stuck{}:
      {==}
    case 0n _ Fl.Step.wrong{}:
      {==}
    case 1n+(+m) +k0 Fl.Step.next{+s}:
      %words.stays(m, k0, bs, Fl.State.step(bs, s), h) : {Nat.max(Fs.State.words(s), Fs.Run.words(Nat.add(m, k0), bs, Fl.State.step(bs, s))) == Nat.max(Fs.State.words(s), _) : Nat}
      {==}
    case 1n+_ _ Fl.Step.done{_}:
      {==}
    case 1n+_ _ Fl.Step.stuck{}:
      {==}
    case 1n+_ _ Fl.Step.wrong{}:
      {==}

def turn.words(+n: Nat, +j: Nat, +bs: Bls(), +k: Fun(), +i: In(), h: K.No(Rf.is_next(J.Goes(n, bs, k, i)))) -> {Fs.Turn.words(Nat.add(n, j), bs, k, i) == Fs.Turn.words(n, bs, k, i) : Nat}:
  words.stays(n, j, bs, Fl.Step.next{Fs.Turn.start(k, i)}, h)

def turn.goes(+n: Nat, +j: Nat, +bs: Bls(), +k: Fun(), +i: In(), h: K.No(Rf.is_next(J.Goes(n, bs, k, i)))) -> {J.Goes(Nat.add(n, j), bs, k, i) == J.Goes(n, bs, k, i) : Fl.Step}:
  Rf.run.stays(n, j, bs, Fl.Step.next{Fs.Turn.start(k, i)}, h)

# the same for the words of the turns after one that ended with t
def turns.words(rs: Rs(), t: Fs.Turn, +n: Nat, +j: Nat, +bs: Bls(), +h: K.No(Rf.End.is_more(Fs.Flow.turns(rs, t, n, bs)))) -> {Fs.Flow.turns.words(rs, t, Nat.add(n, j), bs) == Fs.Flow.turns.words(rs, t, n, bs) : Nat}:
  match rs t:
    case _ Fs.Turn.halt{_}:
      {==}
    case Nil{} Fs.Turn.ask{_, _}:
      {==}
    case _ Fs.Turn.none{}:
      {==}
    case _ Fs.Turn.wrong{}:
      {==}
    case _ Fs.Turn.more{}:
      {==}
    case Con{+r, +rest} Fs.Turn.ask{+q, +f}:
      +t2 = Fs.Flow.turn(n, bs, Some{f}, r)
      -t1 = Nat.max(Fs.Turn.words(n, bs, Some{f}, r), Fs.Flow.turns.words(rest, t2, n, bs))
      +h2 = {Rf.after.more(q, Fs.Flow.turns(rest, t2, n, bs), h) : K.No(Rf.End.is_more(Fs.Flow.turns(rest, t2, n, bs)))}
      +m2 = {Rf.turns.more(rest, t2, n, bs, h2) : K.No(Rf.Turn.is_more(t2))}
      %Equal.sym(Fs.Turn, Fs.Flow.turn(Nat.add(n, j), bs, Some{f}, r), t2, Rf.turn.stays(n, j, bs, Some{f}, r, m2)) :
        {Nat.max(Fs.Turn.words(Nat.add(n, j), bs, Some{f}, r), Fs.Flow.turns.words(rest, _, Nat.add(n, j), bs)) == t1 : Nat}
      %Equal.sym(Nat, Fs.Turn.words(Nat.add(n, j), bs, Some{f}, r), Fs.Turn.words(n, bs, Some{f}, r), turn.words(n, j, bs, Some{f}, r, Rf.step.next(J.Goes(n, bs, Some{f}, r), m2))) :
        {Nat.max(_, Fs.Flow.turns.words(rest, t2, Nat.add(n, j), bs)) == t1 : Nat}
      Equal.cong(Nat, Nat, x => Nat.max(Fs.Turn.words(n, bs, Some{f}, r), x), Fs.Flow.turns.words(rest, t2, Nat.add(n, j), bs), Fs.Flow.turns.words(rest, t2, n, bs), turns.words(rest, t2, n, j, bs, h2))

# One turn
# --------

# a turn of A, with the blocks A, goes wrong; or it ends with s in the blocks A, and in B in at
# most w words
def One(+A: Bls(), +B: Bls(), +k: Fun(), +i: In(), +s: Fl.Step, +w: Nat) -> Data:
  Either<&2, &2, Sigma<&2, &2, Nat, m => {J.Goes(m, A, k, i) == Fl.Step.wrong{} : Fl.Step}>,
    Sigma<&2, &2, Nat, a => Sigma<&2, &2, Nat, b => K.P2({J.Goes(a, A, k, i) == s : Fl.Step}, K.P2({J.Goes(b, B, k, i) == s : Fl.Step}, Jo.Le(Fs.Turn.words(b, B, k, i), w)))>>>

# ends that are the same are equal, but for runs that go on
def ends.eq(s: Fl.Step, t: Fl.Step, e: J.Ends(s, t), h: K.No(Rf.is_next(s))) -> {s == t : Fl.Step}:
  match s t:
    case Fl.Step.next{_} _:
      K.ft({s == t : Fl.Step}, h)
    case Fl.Step.done{_} Fl.Step.next{_}:
      Empty.absurd({s == t : Fl.Step}, e)
    case Fl.Step.done{+x} Fl.Step.done{+y}:
      Equal.cong(Fl.Val, Fl.Step, z => Fl.Step.done{z}, x, y, e)
    case Fl.Step.done{_} Fl.Step.stuck{}:
      Empty.absurd({s == t : Fl.Step}, e)
    case Fl.Step.done{_} Fl.Step.wrong{}:
      Empty.absurd({s == t : Fl.Step}, e)
    case Fl.Step.stuck{} Fl.Step.next{_}:
      Empty.absurd({s == t : Fl.Step}, e)
    case Fl.Step.stuck{} Fl.Step.done{_}:
      Empty.absurd({s == t : Fl.Step}, e)
    case Fl.Step.stuck{} Fl.Step.stuck{}:
      {==}
    case Fl.Step.stuck{} Fl.Step.wrong{}:
      Empty.absurd({s == t : Fl.Step}, e)
    case Fl.Step.wrong{} Fl.Step.next{_}:
      Empty.absurd({s == t : Fl.Step}, e)
    case Fl.Step.wrong{} Fl.Step.done{_}:
      Empty.absurd({s == t : Fl.Step}, e)
    case Fl.Step.wrong{} Fl.Step.stuck{}:
      Empty.absurd({s == t : Fl.Step}, e)
    case Fl.Step.wrong{} Fl.Step.wrong{}:
      {==}

def ends.sym(s: Fl.Step, t: Fl.Step, e: J.Ends(s, t)) -> J.Ends(t, s):
  match s t:
    case Fl.Step.next{_} Fl.Step.next{_}:
      Unit{}
    case Fl.Step.next{_} Fl.Step.done{_}:
      Empty.absurd(J.Ends(t, s), e)
    case Fl.Step.next{_} Fl.Step.stuck{}:
      Empty.absurd(J.Ends(t, s), e)
    case Fl.Step.next{_} Fl.Step.wrong{}:
      Empty.absurd(J.Ends(t, s), e)
    case Fl.Step.done{_} Fl.Step.next{_}:
      Empty.absurd(J.Ends(t, s), e)
    case Fl.Step.done{+x} Fl.Step.done{+y}:
      Equal.sym(Fl.Val, x, y, e)
    case Fl.Step.done{_} Fl.Step.stuck{}:
      Empty.absurd(J.Ends(t, s), e)
    case Fl.Step.done{_} Fl.Step.wrong{}:
      Empty.absurd(J.Ends(t, s), e)
    case Fl.Step.stuck{} Fl.Step.next{_}:
      Empty.absurd(J.Ends(t, s), e)
    case Fl.Step.stuck{} Fl.Step.done{_}:
      Empty.absurd(J.Ends(t, s), e)
    case Fl.Step.stuck{} Fl.Step.stuck{}:
      Unit{}
    case Fl.Step.stuck{} Fl.Step.wrong{}:
      Empty.absurd(J.Ends(t, s), e)
    case Fl.Step.wrong{} Fl.Step.next{_}:
      Empty.absurd(J.Ends(t, s), e)
    case Fl.Step.wrong{} Fl.Step.done{_}:
      Empty.absurd(J.Ends(t, s), e)
    case Fl.Step.wrong{} Fl.Step.stuck{}:
      Empty.absurd(J.Ends(t, s), e)
    case Fl.Step.wrong{} Fl.Step.wrong{}:
      Unit{}

# what the law of a turn says
def Law(+A: Bls(), +B: Bls(), +k: Fun(), +i: In(), +n: Nat) -> Data:
  Either<&2, &2, Sigma<&2, &2, Nat, m => {J.Goes(m, A, k, i) == Fl.Step.wrong{} : Fl.Step}>,
    Sigma<&2, &2, Nat, +a => Sigma<&2, &2, Nat, +b => Sigma<&2, &2, J.Ends(J.Goes(Nat.add(n, a), A, k, i), J.Goes(Nat.add(n, b), B, k, i)), _ =>
      Jo.Le(Fs.Turn.words(Nat.add(n, b), B, k, i), Fs.Turn.words(Nat.add(n, a), A, k, i))>>>>

# Two steps
# ---------
#
# Sl.Home.blocks joins the blocks of a home, and then gives them better codes. A turn goes as the
# turn of p through both steps.

def words.more(n: Nat, +k: Nat, +bs: Bls(), t: Fl.Step) -> Jo.Le(Fs.Run.words(n, bs, t), Fs.Run.words(Nat.add(n, k), bs, t)):
  match n t:
    case 0n _:
      K.le.of_zero(Fs.Run.words(k, bs, t))
    case 1n+(+m) Fl.Step.next{+s}:
      +a = Fs.State.words(s)
      +x = Fs.Run.words(m, bs, Fl.State.step(bs, s))
      +y = Fs.Run.words(Nat.add(m, k), bs, Fl.State.step(bs, s))
      Jo.max.le(a, x, Nat.max(a, y), A1.max.l(a, y), Jo.le.trans(x, y, Nat.max(a, y), words.more(m, k, bs, Fl.State.step(bs, s)), A1.max.r(a, y)))
    case 1n+_ Fl.Step.done{_}:
      {==}
    case 1n+_ Fl.Step.stuck{}:
      {==}
    case 1n+_ Fl.Step.wrong{}:
      {==}

def ends.is(s: Fl.Step, t: Fl.Step, e: J.Ends(s, t)) -> {Rf.is_next(s) == Rf.is_next(t) : Bool}:
  match s t:
    case Fl.Step.next{_} Fl.Step.next{_}:
      {==}
    case Fl.Step.next{_} Fl.Step.done{_}:
      Empty.absurd({Rf.is_next(s) == Rf.is_next(t) : Bool}, e)
    case Fl.Step.next{_} Fl.Step.stuck{}:
      Empty.absurd({Rf.is_next(s) == Rf.is_next(t) : Bool}, e)
    case Fl.Step.next{_} Fl.Step.wrong{}:
      Empty.absurd({Rf.is_next(s) == Rf.is_next(t) : Bool}, e)
    case Fl.Step.done{_} Fl.Step.next{_}:
      Empty.absurd({Rf.is_next(s) == Rf.is_next(t) : Bool}, e)
    case Fl.Step.done{_} Fl.Step.done{_}:
      {==}
    case Fl.Step.done{_} Fl.Step.stuck{}:
      Empty.absurd({Rf.is_next(s) == Rf.is_next(t) : Bool}, e)
    case Fl.Step.done{_} Fl.Step.wrong{}:
      Empty.absurd({Rf.is_next(s) == Rf.is_next(t) : Bool}, e)
    case Fl.Step.stuck{} Fl.Step.next{_}:
      Empty.absurd({Rf.is_next(s) == Rf.is_next(t) : Bool}, e)
    case Fl.Step.stuck{} Fl.Step.done{_}:
      Empty.absurd({Rf.is_next(s) == Rf.is_next(t) : Bool}, e)
    case Fl.Step.stuck{} Fl.Step.stuck{}:
      {==}
    case Fl.Step.stuck{} Fl.Step.wrong{}:
      Empty.absurd({Rf.is_next(s) == Rf.is_next(t) : Bool}, e)
    case Fl.Step.wrong{} Fl.Step.next{_}:
      Empty.absurd({Rf.is_next(s) == Rf.is_next(t) : Bool}, e)
    case Fl.Step.wrong{} Fl.Step.done{_}:
      Empty.absurd({Rf.is_next(s) == Rf.is_next(t) : Bool}, e)
    case Fl.Step.wrong{} Fl.Step.stuck{}:
      Empty.absurd({Rf.is_next(s) == Rf.is_next(t) : Bool}, e)
    case Fl.Step.wrong{} Fl.Step.wrong{}:
      {==}

def ends.next(s: Fl.Step, t: Fl.Step, h: K.Yes(Rf.is_next(s)), g: K.Yes(Rf.is_next(t))) -> J.Ends(s, t):
  match s t:
    case Fl.Step.next{_} Fl.Step.next{_}:
      Unit{}
    case Fl.Step.next{_} Fl.Step.done{_}:
      K.ff(J.Ends(s, t), g)
    case Fl.Step.next{_} Fl.Step.stuck{}:
      K.ff(J.Ends(s, t), g)
    case Fl.Step.next{_} Fl.Step.wrong{}:
      K.ff(J.Ends(s, t), g)
    case Fl.Step.done{_} _:
      K.ff(J.Ends(s, t), h)
    case Fl.Step.stuck{} Fl.Step.next{_}:
      K.ff(J.Ends(s, t), h)
    case Fl.Step.stuck{} Fl.Step.done{_}:
      K.ff(J.Ends(s, t), h)
    case Fl.Step.stuck{} Fl.Step.stuck{}:
      K.ff(J.Ends(s, s), h)
    case Fl.Step.stuck{} Fl.Step.wrong{}:
      K.ff(J.Ends(s, t), h)
    case Fl.Step.wrong{} Fl.Step.next{_}:
      K.ff(J.Ends(s, t), h)
    case Fl.Step.wrong{} Fl.Step.done{_}:
      K.ff(J.Ends(s, t), h)
    case Fl.Step.wrong{} Fl.Step.stuck{}:
      K.ff(J.Ends(s, t), h)
    case Fl.Step.wrong{} Fl.Step.wrong{}:
      K.ff(J.Ends(s, s), h)

# what recoding does to a turn (Recode/proofs/turn.bend)
def Twin(+p: Fs.Prog) -> Rj.Twin:
  Rj.Twin{J.Mid(p), J.New(p)}

def two(+p: Fs.Prog, +k: Fun(), +i: In(), +n: Nat) -> Law(J.Mid(p), J.New(p), k, i, n):
  +t1: Fl.Step = Fl.Step.next{Fs.Turn.start(k, i)}
  {\{Inl: w1660 => Inl{w1660}; \{Inr: \{Tuple: a => \{Tuple: b => \{Tuple: e => w => Inr{(a, (b, (e, w)))}; \{}}; \{}}; \{}}; \{}}} : @h2: Rt.Goal(Twin(p), n, t1, t1) -> Law(J.Mid(p), J.New(p), k, i, n)}(Rt.goes(n, Twin(p), Be.each(J.Mid(p), J.New(p), Sl.Join.room(), Be.all(J.Prog.mid(p))), t1, t1, Inl{{==}}))

def wrong(+p: Fs.Prog, +ok: K.Yes(Fs.Prog.is_ok(p)), +k: Fun(), +i: In(), +n: Nat, +nn: Nat, +e: {J.Goes(n, J.Mid(p), k, i) == Fl.Step.wrong{} : Fl.Step}) -> Law(J.Raw(p), J.New(p), k, i, nn):
  +t2: Fl.Step = Fl.Step.wrong{}
  {\{Inl: w1661 => Inl{w1661}; \{Inr: \{Tuple: +a => (+t1 = J.Goes(Nat.add(n, a), J.Raw(p), k, i); \{Tuple: b => \{Tuple: d => _ => (+s = {(%Equal.sym(Fl.Step, J.Goes(n, J.Mid(p), k, i), t2, e) : K.No(Rf.is_next(_)); {==}) : K.No(Rf.is_next(J.Goes(n, J.Mid(p), k, i)))}; +t = {(%e : J.Ends(t1, _); (%turn.goes(n, b, J.Mid(p), k, i, s) : J.Ends(t1, _); d)) : J.Ends(t1, t2)}; Inl{(Nat.add(n, a), Equal.sym(Fl.Step, t2, t1, ends.eq(t2, t1, ends.sym(t1, t2, t), {==})))}); \{}}; \{}}); \{}}; \{}}} : @l2: Law(J.Raw(p), J.Mid(p), k, i, n) -> Law(J.Raw(p), J.New(p), k, i, nn)}(J.a_joined_turn_goes_the_same(p, ok, k, i, n))

# FACT: a turn of what Select compiles goes as the turn of p
def step(+p: Fs.Prog, +ok: K.Yes(Fs.Prog.is_ok(p)), +k: Fun(), +i: In(), +n: Nat) -> Law(J.Raw(p), J.New(p), k, i, n):
  -t6 = Law(J.Raw(p), J.New(p), k, i, n)
  {\{Inl: \{Tuple: m => x => wrong(p, ok, k, i, m, n, x); \{}}; \{Inr: \{Tuple: +c => (+t4 = J.Goes(Nat.add(n, c), J.Mid(p), k, i); \{Tuple: +d => (+t5 = J.Goes(Nat.add(n, d), J.New(p), k, i); \{Tuple: e => w => {\{Inl: w1662 => Inl{w1662}; \{Inr: \{Tuple: +a => (+t7 = K.add.assoc(n, c, a); (+t1 = J.Goes(Nat.add(Nat.add(n, c), a), J.Raw(p), k, i); \{Tuple: +b => (+t2 = J.Goes(Nat.add(Nat.add(n, c), b), J.Mid(p), k, i); \{Tuple: +e3 => +w3 => By.bool.of(Rf.is_next(t2), z => t6, +q => (+x3 = {By.bool.of(Rf.is_next(t4), z2 => K.Yes(Rf.is_next(t4)), +q2 => q2, q2 => (%turn.goes(Nat.add(n, c), b, J.Mid(p), k, i, q2) : K.Yes(Rf.is_next(_)); q)) : K.Yes(Rf.is_next(t4))}; +y = {(%ends.is(t4, t5, e) : K.Yes(_); x3) : K.Yes(Rf.is_next(t5))}; +v = {(%Equal.sym(Bool, Rf.is_next(t1), Rf.is_next(t2), ends.is(t1, t2, e3)) : K.Yes(_); q) : K.Yes(Rf.is_next(t1))}; Inr{(Nat.add(c, a), (d, (%t7 : J.Ends(J.Goes(_, J.Raw(p), k, i), t5); ends.next(t1, t5, v, y), (%t7 : Jo.Le(Fs.Turn.words(Nat.add(n, d), J.New(p), k, i), Fs.Turn.words(_, J.Raw(p), k, i)); Jo.le.trans(Fs.Turn.words(Nat.add(n, d), J.New(p), k, i), Fs.Turn.words(Nat.add(n, c), J.Mid(p), k, i), Fs.Turn.words(Nat.add(Nat.add(n, c), a), J.Raw(p), k, i), w, Jo.le.trans(Fs.Turn.words(Nat.add(n, c), J.Mid(p), k, i), Fs.Turn.words(Nat.add(Nat.add(n, c), b), J.Mid(p), k, i), Fs.Turn.words(Nat.add(Nat.add(n, c), a), J.Raw(p), k, i), words.more(Nat.add(n, c), b, J.Mid(p), Fl.Step.next{Fs.Turn.start(k, i)}), w3))))))}), +q => {\{Inl: \{Tuple: m2 => x2 => wrong(p, ok, k, i, m2, n, x2); \{}}; \{Inr: \{Tuple: +a2 => \{Tuple: +b2 => (-t3 = J.Goes(Nat.add(Nat.add(Nat.add(n, c), b), b2), J.New(p), k, i); \{Tuple: f => v2 => (+q3 = {ends.eq(t2, t1, ends.sym(t1, t2, e3), q) : {t2 == t1 : Fl.Step}}; +r = {(%turn.goes(Nat.add(Nat.add(n, c), b), a2, J.Mid(p), k, i, q) : J.Ends(_, t3); f) : J.Ends(t2, t3)}; +u = {(%turn.words(Nat.add(Nat.add(n, c), b), a2, J.Mid(p), k, i, q) : Jo.Le(Fs.Turn.words(Nat.add(Nat.add(Nat.add(n, c), b), b2), J.New(p), k, i), _); v2) : Jo.Le(Fs.Turn.words(Nat.add(Nat.add(Nat.add(n, c), b), b2), J.New(p), k, i), Fs.Turn.words(Nat.add(Nat.add(n, c), b), J.Mid(p), k, i))}; Inr{(Nat.add(c, a), (Nat.add(c, Nat.add(b, b2)), (%t7 : J.Ends(J.Goes(_, J.Raw(p), k, i), J.Goes(Nat.add(n, Nat.add(c, Nat.add(b, b2))), J.New(p), k, i)); %K.add.assoc(n, c, Nat.add(b, b2)) : J.Ends(t1, J.Goes(_, J.New(p), k, i)); %K.add.assoc(Nat.add(n, c), b, b2) : J.Ends(t1, J.Goes(_, J.New(p), k, i)); %q3 : J.Ends(_, t3); r, (%t7 : Jo.Le(Fs.Turn.words(Nat.add(n, Nat.add(c, Nat.add(b, b2))), J.New(p), k, i), Fs.Turn.words(_, J.Raw(p), k, i)); %K.add.assoc(n, c, Nat.add(b, b2)) : Jo.Le(Fs.Turn.words(_, J.New(p), k, i), Fs.Turn.words(Nat.add(Nat.add(n, c), a), J.Raw(p), k, i)); %K.add.assoc(Nat.add(n, c), b, b2) : Jo.Le(Fs.Turn.words(_, J.New(p), k, i), Fs.Turn.words(Nat.add(Nat.add(n, c), a), J.Raw(p), k, i)); Jo.le.trans(Fs.Turn.words(Nat.add(Nat.add(Nat.add(n, c), b), b2), J.New(p), k, i), Fs.Turn.words(Nat.add(Nat.add(n, c), b), J.Mid(p), k, i), Fs.Turn.words(Nat.add(Nat.add(n, c), a), J.Raw(p), k, i), u, w3)))))}); \{}}); \{}}; \{}}; \{}}} : @l2: Law(J.Mid(p), J.New(p), k, i, Nat.add(Nat.add(n, c), b)) -> t6}(two(p, k, i, Nat.add(Nat.add(n, c), b)))); \{}}); \{}})); \{}}; \{}}} : @l3: Law(J.Raw(p), J.Mid(p), k, i, Nat.add(n, c)) -> t6}(J.a_joined_turn_goes_the_same(p, ok, k, i, Nat.add(n, c))); \{}}); \{}}); \{}}; \{}}} : @l4: Law(J.Mid(p), J.New(p), k, i, n) -> t6}(two(p, k, i, n))

# All turns
# ---------

# the same as One, for the turns after one that ended with t
def All(+A: Bls(), +B: Bls(), +rs: Rs(), +t: Fs.Turn, +e: Nt.End, +w: Nat) -> Data:
  Either<&2, &2, Sigma<&2, &2, Nat, m => {Fs.Flow.turns(rs, t, m, A) == Nt.End.wrong{} : Nt.End}>,
    Sigma<&2, &2, Nat, a => Sigma<&2, &2, Nat, b => K.P2({Fs.Flow.turns(rs, t, a, A) == e : Nt.End}, K.P2({Fs.Flow.turns(rs, t, b, B) == e : Nt.End}, Jo.Le(Fs.Flow.turns.words(rs, t, b, B), w)))>>>

# and for a turn and those after it
def Whole(+A: Bls(), +B: Bls(), +k: Fun(), +i: In(), +rs: Rs(), +e: Nt.End, +w: Nat) -> Data:
  Either<&2, &2, Sigma<&2, &2, Nat, m => {Fs.Flow.turns(rs, Fs.Flow.turn(m, A, k, i), m, A) == Nt.End.wrong{} : Nt.End}>,
    Sigma<&2, &2, Nat, a => Sigma<&2, &2, Nat, b => K.P2({Fs.Flow.turns(rs, Fs.Flow.turn(a, A, k, i), a, A) == e : Nt.End}, K.P2({Fs.Flow.turns(rs, Fs.Flow.turn(b, B, k, i), b, B) == e : Nt.End},
      Jo.Le(Nat.max(Fs.Turn.words(b, B, k, i), Fs.Flow.turns.words(rs, Fs.Flow.turn(b, B, k, i), b, B)), w)))>>>

def not.next(+t: Fl.Step, +s: Fl.Step, e: {t == s : Fl.Step}, h: K.No(Rf.is_next(s))) -> K.No(Rf.is_next(t)):
  %Equal.sym(Fl.Step, t, s, e) : K.No(Rf.is_next(_))
  h

def not.more(+t: Nt.End, +s: Nt.End, e: {t == s : Nt.End}, h: K.No(Rf.End.is_more(s))) -> K.No(Rf.End.is_more(t)):
  %Equal.sym(Nt.End, t, s, e) : K.No(Rf.End.is_more(_))
  h

# a turn of a steps, and those after it of b steps: a + b steps serve both
def sum(+A: Bls(), +k: Fun(), +i: In(), +rs: Rs(), +s: Fl.Step, +e: Nt.End, +a: Nat, +b: Nat, +hs: K.No(Rf.is_next(s)), +he: K.No(Rf.End.is_more(e)), +x: {J.Goes(a, A, k, i) == s : Fl.Step}, +y: {Fs.Flow.turns(rs, Fs.Step.turn(s), b, A) == e : Nt.End}) ->
  {Fs.Flow.turns(rs, Fs.Flow.turn(Nat.add(a, b), A, k, i), Nat.add(a, b), A) == e : Nt.End}:
  +t1 = Fs.Step.turn(s)
  %Equal.sym(Fl.Step, J.Goes(Nat.add(a, b), A, k, i), s, (%x : {J.Goes(Nat.add(a, b), A, k, i) == _ : Fl.Step}; turn.goes(a, b, A, k, i, not.next(J.Goes(a, A, k, i), s, x, hs)))) :
    {Fs.Flow.turns(rs, Fs.Step.turn(_), Nat.add(a, b), A) == e : Nt.End}
  %K.add.comm(b, a) : {Fs.Flow.turns(rs, t1, _, A) == e : Nt.End}
  %y : {Fs.Flow.turns(rs, t1, Nat.add(b, a), A) == _ : Nt.End}
  Rf.turns.stays(rs, t1, b, a, A, not.more(Fs.Flow.turns(rs, t1, b, A), e, y, he))

# one turn that ends with s, and then those after it
def both(+A: Bls(), +B: Bls(), +k: Fun(), +i: In(), +rs: Rs(), +s: Fl.Step, +e: Nt.End, +v: Nat, +w: Nat, +hs: K.No(Rf.is_next(s)), +he: K.No(Rf.End.is_more(e)), one: One(A, B, k, i, s, v), all: All(A, B, rs, Fs.Step.turn(s), e, w)) -> Whole(A, B, k, i, rs, e, Nat.max(v, w)):
  match one all:
    case Inl{x} _:
      (+m, q) = x
      Inl{(m, (%Equal.sym(Fl.Step, J.Goes(m, A, k, i), Fl.Step.wrong{}, q) : {Fs.Flow.turns(rs, Fs.Step.turn(_), m, A) == Nt.End.wrong{} : Nt.End}; {\{Nil: {==}; \{Con: _ => _ => {==}; \{}}} : @rs2: Rs() -> {Fs.Flow.turns(rs2, Fs.Turn.wrong{}, m, A) == Nt.End.wrong{} : Nt.End}}(rs)))}
    case Inr{Tuple{+a, Tuple{_, Tuple{q, _}}}} Inl{Tuple{+n, r}}:
      Inl{(Nat.add(a, n), sum(A, k, i, rs, s, Nt.End.wrong{}, a, n, hs, {==}, q, r))}
    case Inr{Tuple{+a, Tuple{+b, Tuple{q, Tuple{+q2, lv}}}}} Inr{Tuple{+c, Tuple{+d, Tuple{r, Tuple{+r2, lw}}}}}:
      +t1 = Fs.Step.turn(s)
      Inr{(Nat.add(a, c), (Nat.add(b, d), (sum(A, k, i, rs, s, e, a, c, hs, he, q, r), (sum(B, k, i, rs, s, e, b, d, hs, he, q2, r2), (+nx = not.next(J.Goes(b, B, k, i), s, q2, hs); %Equal.sym(Fl.Step, J.Goes(Nat.add(b, d), B, k, i), s, (%q2 : {J.Goes(Nat.add(b, d), B, k, i) == _ : Fl.Step}; turn.goes(b, d, B, k, i, nx))) : Jo.Le(Nat.max(Fs.Turn.words(Nat.add(b, d), B, k, i), Fs.Flow.turns.words(rs, Fs.Step.turn(_), Nat.add(b, d), B)), Nat.max(v, w)); %Equal.sym(Nat, Fs.Turn.words(Nat.add(b, d), B, k, i), Fs.Turn.words(b, B, k, i), turn.words(b, d, B, k, i, nx)) : Jo.Le(Nat.max(_, Fs.Flow.turns.words(rs, t1, Nat.add(b, d), B)), Nat.max(v, w)); %K.add.comm(d, b) : Jo.Le(Nat.max(Fs.Turn.words(b, B, k, i), Fs.Flow.turns.words(rs, t1, _, B)), Nat.max(v, w)); %Equal.sym(Nat, Fs.Flow.turns.words(rs, t1, Nat.add(d, b), B), Fs.Flow.turns.words(rs, t1, d, B), turns.words(rs, t1, d, b, B, not.more(Fs.Flow.turns(rs, t1, d, B), e, r2, he))) : Jo.Le(Nat.max(Fs.Turn.words(b, B, k, i), _), Nat.max(v, w)); Jo.max.le(Fs.Turn.words(b, B, k, i), Fs.Flow.turns.words(rs, t1, d, B), Nat.max(v, w), Jo.le.trans(Fs.Turn.words(b, B, k, i), v, Nat.max(v, w), lv, A1.max.l(v, w)), Jo.le.trans(Fs.Flow.turns.words(rs, t1, d, B), w, Nat.max(v, w), lw, A1.max.r(v, w))))))))}

# the host has the answer r to the request q
def ask(+A: Bls(), +B: Bls(), +q: In(), +f: Fl.Val, +r: In(), +rest: Rs(), +e: Nt.End, +w: Nat, h: Whole(A, B, Some{f}, r, rest, e, w)) -> All(A, B, Con{r, rest}, Fs.Turn.ask{q, f}, Nt.End.after(q, e), w):
  match h:
    case Inl{x}:
      (+m, y) = x
      Inl{(m, (%y : {Nt.End.after(q, Fs.Flow.turns(rest, Fs.Flow.turn(m, A, Some{f}, r), m, A)) == Nt.End.after(q, _) : Nt.End}; {==}))}
    case Inr{x}:
      (+a, x1) = x
      (+b, x2) = x1
      (y, x3) = x2
      (z, l) = x3
      Inr{(a, (b, (Equal.cong(Nt.End, Nt.End, u => Nt.End.after(q, u), Fs.Flow.turns(rest, Fs.Flow.turn(a, A, Some{f}, r), a, A), e, y), (Equal.cong(Nt.End, Nt.End, u => Nt.End.after(q, u), Fs.Flow.turns(rest, Fs.Flow.turn(b, B, Some{f}, r), b, B), e, z), l))))}

# no answer is asked for: then no turn follows
def same(+A: Bls(), +B: Bls(), +rs: Rs(), +t: Fs.Turn, +e: Nt.End, x: {Fs.Flow.turns(rs, t, 0n, A) == e : Nt.End}, y: {Fs.Flow.turns(rs, t, 0n, B) == e : Nt.End}, l: {Fs.Flow.turns.words(rs, t, 0n, B) == 0n : Nat}) -> All(A, B, rs, t, e, 0n):
  Inr{(0n, (0n, (x, (y, (%Equal.sym(Nat, Fs.Flow.turns.words(rs, t, 0n, B), 0n, l) : Jo.Le(_, 0n); {==})))))}

# from the runs of p
def fwd.one(+p: Fs.Prog, +ok: K.Yes(Fs.Prog.is_ok(p)), +k: Fun(), +i: In(), +n: Nat, +h: K.No(Rf.is_next(J.Goes(n, J.Raw(p), k, i)))) -> One(J.Raw(p), J.New(p), k, i, J.Goes(n, J.Raw(p), k, i), Fs.Turn.words(n, J.Raw(p), k, i)):
  +t2 = J.Goes(n, J.Raw(p), k, i)
  {\{Inl: w1643 => Inl{w1643}; \{Inr: \{Tuple: +a => \{Tuple: +b => (+t1 = J.Goes(Nat.add(n, b), J.New(p), k, i); \{Tuple: e => w => Inr{(n, (Nat.add(n, b), ({==}, (Equal.sym(Fl.Step, t2, t1, ends.eq(t2, t1, (%turn.goes(n, a, J.Raw(p), k, i, h) : J.Ends(_, t1); e), h)), (%turn.words(n, a, J.Raw(p), k, i, h) : Jo.Le(Fs.Turn.words(Nat.add(n, b), J.New(p), k, i), _); w)))))}; \{}}); \{}}; \{}}; \{}}} : @l2: Law(J.Raw(p), J.New(p), k, i, n) -> One(J.Raw(p), J.New(p), k, i, t2, Fs.Turn.words(n, J.Raw(p), k, i))}(step(p, ok, k, i, n))

def fwd.turns(rs: Rs(), t: Fs.Turn, +p: Fs.Prog, +ok: K.Yes(Fs.Prog.is_ok(p)), +m: Nat, +h: K.No(Rf.End.is_more(Fs.Flow.turns(rs, t, m, J.Raw(p))))) -> All(J.Raw(p), J.New(p), rs, t, Fs.Flow.turns(rs, t, m, J.Raw(p)), Fs.Flow.turns.words(rs, t, m, J.Raw(p))):
  match rs t:
    case _ Fs.Turn.halt{+o}:
      same(J.Raw(p), J.New(p), rs, t, Fs.Flow.turns(rs, t, m, J.Raw(p)), {==}, {==}, {==})
    case Nil{} Fs.Turn.ask{+q, +f}:
      same(J.Raw(p), J.New(p), rs, t, Fs.Flow.turns(rs, t, m, J.Raw(p)), {==}, {==}, {==})
    case _ Fs.Turn.none{}:
      same(J.Raw(p), J.New(p), rs, t, Fs.Flow.turns(rs, t, m, J.Raw(p)), {==}, {==}, {==})
    case _ Fs.Turn.wrong{}:
      same(J.Raw(p), J.New(p), rs, t, Fs.Flow.turns(rs, t, m, J.Raw(p)), {==}, {==}, {==})
    case _ Fs.Turn.more{}:
      same(J.Raw(p), J.New(p), rs, t, Fs.Flow.turns(rs, t, m, J.Raw(p)), {==}, {==}, {==})
    case Con{+r, +rest} Fs.Turn.ask{+q, +f}:
      +s = J.Goes(m, J.Raw(p), Some{f}, r)
      +t1 = Fs.Step.turn(s)
      +e = Fs.Flow.turns(rest, t1, m, J.Raw(p))
      +he = {Rf.after.more(q, e, h) : K.No(Rf.End.is_more(e))}
      +hs = {Rf.step.next(s, Rf.turns.more(rest, t1, m, J.Raw(p), he)) : K.No(Rf.is_next(s))}
      ask(J.Raw(p), J.New(p), q, f, r, rest, e, Nat.max(Fs.Turn.words(m, J.Raw(p), Some{f}, r), Fs.Flow.turns.words(rest, t1, m, J.Raw(p))),
        both(J.Raw(p), J.New(p), Some{f}, r, rest, s, e, Fs.Turn.words(m, J.Raw(p), Some{f}, r), Fs.Flow.turns.words(rest, t1, m, J.Raw(p)), hs, he, fwd.one(p, ok, Some{f}, r, m, hs), fwd.turns(rest, t1, p, ok, m, he)))
# from the runs of p joined
def bwd.one(+p: Fs.Prog, +ok: K.Yes(Fs.Prog.is_ok(p)), +k: Fun(), +i: In(), +n: Nat, +h: K.No(Rf.is_next(J.Goes(n, J.New(p), k, i)))) -> One(J.Raw(p), J.New(p), k, i, J.Goes(n, J.New(p), k, i), Fs.Turn.words(n, J.New(p), k, i)):
  +t2 = J.Goes(n, J.New(p), k, i)
  {\{Inl: w1645 => Inl{w1645}; \{Inr: \{Tuple: +a => (+t1 = J.Goes(Nat.add(n, a), J.Raw(p), k, i); \{Tuple: +b => \{Tuple: e => _ => Inr{(Nat.add(n, a), (n, (Equal.sym(Fl.Step, t2, t1, ends.eq(t2, t1, (%turn.goes(n, b, J.New(p), k, i, h) : J.Ends(_, t1); ends.sym(t1, J.Goes(Nat.add(n, b), J.New(p), k, i), e)), h)), ({==}, K.le.refl(Fs.Turn.words(n, J.New(p), k, i))))))}; \{}}; \{}}); \{}}; \{}}} : @l2: Law(J.Raw(p), J.New(p), k, i, n) -> One(J.Raw(p), J.New(p), k, i, t2, Fs.Turn.words(n, J.New(p), k, i))}(step(p, ok, k, i, n))

def bwd.turns(rs: Rs(), t: Fs.Turn, +p: Fs.Prog, +ok: K.Yes(Fs.Prog.is_ok(p)), +m: Nat, +h: K.No(Rf.End.is_more(Fs.Flow.turns(rs, t, m, J.New(p))))) -> All(J.Raw(p), J.New(p), rs, t, Fs.Flow.turns(rs, t, m, J.New(p)), Fs.Flow.turns.words(rs, t, m, J.New(p))):
  match rs t:
    case _ Fs.Turn.halt{+o}:
      same(J.Raw(p), J.New(p), rs, t, Fs.Flow.turns(rs, t, m, J.New(p)), {==}, {==}, {==})
    case Nil{} Fs.Turn.ask{+q, +f}:
      same(J.Raw(p), J.New(p), rs, t, Fs.Flow.turns(rs, t, m, J.New(p)), {==}, {==}, {==})
    case _ Fs.Turn.none{}:
      same(J.Raw(p), J.New(p), rs, t, Fs.Flow.turns(rs, t, m, J.New(p)), {==}, {==}, {==})
    case _ Fs.Turn.wrong{}:
      same(J.Raw(p), J.New(p), rs, t, Fs.Flow.turns(rs, t, m, J.New(p)), {==}, {==}, {==})
    case _ Fs.Turn.more{}:
      same(J.Raw(p), J.New(p), rs, t, Fs.Flow.turns(rs, t, m, J.New(p)), {==}, {==}, {==})
    case Con{+r, +rest} Fs.Turn.ask{+q, +f}:
      +s = J.Goes(m, J.New(p), Some{f}, r)
      +t1 = Fs.Step.turn(s)
      +e = Fs.Flow.turns(rest, t1, m, J.New(p))
      +he = {Rf.after.more(q, e, h) : K.No(Rf.End.is_more(e))}
      +hs = {Rf.step.next(s, Rf.turns.more(rest, t1, m, J.New(p), he)) : K.No(Rf.is_next(s))}
      ask(J.Raw(p), J.New(p), q, f, r, rest, e, Nat.max(Fs.Turn.words(m, J.New(p), Some{f}, r), Fs.Flow.turns.words(rest, t1, m, J.New(p))),
        both(J.Raw(p), J.New(p), Some{f}, r, rest, s, e, Fs.Turn.words(m, J.New(p), Some{f}, r), Fs.Flow.turns.words(rest, t1, m, J.New(p)), hs, he, bwd.one(p, ok, Some{f}, r, m, hs), bwd.turns(rest, t1, p, ok, m, he)))
def whole.bwd(+p: Fs.Prog, +ok: K.Yes(Fs.Prog.is_ok(p)), +i: In(), +rs: Rs(), +m: Nat, +h: K.No(Rf.End.is_more(Fs.Flow.run(m, J.Prog.join(p), i, rs)))) -> Whole(J.Raw(p), J.New(p), None{}, i, rs, Fs.Flow.run(m, J.Prog.join(p), i, rs), Fs.Flow.words(m, J.Prog.join(p), i, rs)):
  +s = J.Goes(m, J.New(p), None{}, i)
  +t1 = Fs.Step.turn(s)
  +hs = {Rf.step.next(s, Rf.turns.more(rs, t1, m, J.New(p), h)) : K.No(Rf.is_next(s))}
  both(J.Raw(p), J.New(p), None{}, i, rs, s, Fs.Flow.turns(rs, t1, m, J.New(p)), Fs.Turn.words(m, J.New(p), None{}, i), Fs.Flow.turns.words(rs, t1, m, J.New(p)), hs, h, bwd.one(p, ok, None{}, i, m, hs), bwd.turns(rs, t1, p, ok, m, h))

def said.more(e: Nt.End, h: K.Yes(Ss.End.is_said(e))) -> K.No(Rf.End.is_more(e)):
  match e:
    case Nt.End.halt{_, _}:
      {==}
    case Nt.End.yield{_}:
      {==}
    case Nt.End.none{}:
      {==}
    case Nt.End.trap{}:
      {==}
    case Nt.End.memory{}:
      {==}
    case Nt.End.wrong{}:
      {==}
    case Nt.End.more{}:
      K.ff(K.No(True{}), h)

def Says(+p: Fs.Prog, +i: In(), +rs: Rs(), +m: Nat) -> Data:
  Sigma<&2, &2, Nat, n => K.P2({Fs.Flow.run(n, J.Prog.join(p), i, rs) == Fs.Flow.run(m, p, i, rs) : Nt.End}, Jo.Le(Fs.Flow.words(n, J.Prog.join(p), i, rs), Fs.Flow.words(m, p, i, rs)))>

# LAW: what a run of p says, a run of p joined says too, in no more words
def says(+p: Fs.Prog, +ok: K.Yes(Fs.Prog.is_ok(p)), +i: In(), +rs: Rs(), +m: Nat, +said: K.Yes(Ss.End.is_said(Fs.Flow.run(m, p, i, rs)))) -> Says(p, i, rs, m):
  +t2 = Fs.Flow.run(m, p, i, rs)
  +t1 = said.more(t2, said)
  {\{Inl: \{Tuple: +n => +w => K.ff(Says(p, i, rs, m), (%{(+bs = Fs.Prog.blocks(p); (%Rf.flow.stays(m, n, bs, None{}, i, rs, t1) : {_ == Nt.End.wrong{} : Nt.End}; (%K.add.comm(n, m) : {Fs.Flow.run(_, p, i, rs) == Nt.End.wrong{} : Nt.End}; (%w : {Fs.Flow.run(Nat.add(n, m), p, i, rs) == _ : Nt.End}; Rf.flow.stays(n, m, bs, None{}, i, rs, not.more(Fs.Flow.run(n, p, i, rs), Nt.End.wrong{}, w, {==})))))) : {t2 == Nt.End.wrong{} : Nt.End}} : K.Yes(Ss.End.is_said(_)); said)); \{}}; \{Inr: \{Tuple: _ => \{Tuple: b => \{Tuple: _ => x3 => (b, x3); \{}}; \{}}; \{}}; \{}}} : @h2: Whole(J.Raw(p), J.New(p), None{}, i, rs, t2, Fs.Flow.words(m, p, i, rs)) -> Says(p, i, rs, m)}((+s = J.Goes(m, J.Raw(p), None{}, i); +t3 = Fs.Step.turn(s); +hs = {Rf.step.next(s, Rf.turns.more(rs, t3, m, J.Raw(p), t1)) : K.No(Rf.is_next(s))}; both(J.Raw(p), J.New(p), None{}, i, rs, s, Fs.Flow.turns(rs, t3, m, J.Raw(p)), Fs.Turn.words(m, J.Raw(p), None{}, i), Fs.Flow.turns.words(rs, t3, m, J.Raw(p)), hs, t1, fwd.one(p, ok, None{}, i, m, hs), fwd.turns(rs, t3, p, ok, m, t1))))

def Back(+p: Fs.Prog, +i: In(), +rs: Rs(), +m: Nat) -> Data:
  Sigma<&2, &2, Nat, n => {Fs.Flow.run(n, p, i, rs) == Fs.Flow.run(m, J.Prog.join(p), i, rs) : Nt.End}>

def never(+p: Fs.Prog, +ok: K.Yes(Fs.Prog.is_ok(p)), +i: In(), +rs: Rs(), +m: Nat, s: Fs.Safe(p, i, rs), +w: {Fs.Flow.run(m, J.Prog.join(p), i, rs) == Nt.End.wrong{} : Nt.End}) -> Empty:
  {\{Inl: \{Tuple: n => v => s(n, v); \{}}; \{Inr: \{Tuple: +a => \{Tuple: _ => \{Tuple: y => _ => s(a, (%w : {Fs.Flow.run(a, p, i, rs) == _ : Nt.End}; y)); \{}}; \{}}; \{}}; \{}}} : @h2: Whole(J.Raw(p), J.New(p), None{}, i, rs, Fs.Flow.run(m, J.Prog.join(p), i, rs), Fs.Flow.words(m, J.Prog.join(p), i, rs)) -> Empty}(whole.bwd(p, ok, i, rs, m, not.more(Fs.Flow.run(m, J.Prog.join(p), i, rs), Nt.End.wrong{}, w, {==})))
