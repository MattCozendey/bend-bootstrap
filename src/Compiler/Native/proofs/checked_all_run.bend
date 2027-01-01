# The rule that allows everything
# ================================
#
# LEMMA run: the run that keeps this rule (Rule.all of ./checked.bend) is the plain run. LEMMA passes: what the plain run passes, it passes too. So what the link says of each run that keeps a rule, it says of the plain one.
# Made by handover/inside/checked_all.py

import Base
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as Nt
import ./checked.bend as Ck
import ./passes.bend as P
import ./checked_passes.bend as Pc

def All() -> Ck.Rule:
  Ck.Rule.all()

# What comes next
# ---------------

def same.word(w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -g: Nt.Wd -> Nt.Res, next: @+x: Nt.Wd -> {f(x) == g(x) : Nt.Res}) -> {Nt.Res.word(w, f) == Nt.Res.word(w, g) : Nt.Res}:
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      {==}

def by.word(+a: Maybe<&2, Nt.Wd>, +b: Maybe<&2, Nt.Wd>, +e: {a == b : Maybe<&2, Nt.Wd>}, -f: Nt.Wd -> Nt.Res, -g: Nt.Wd -> Nt.Res, next: @+x: Nt.Wd -> {f(x) == g(x) : Nt.Res}) -> {Nt.Res.word(a, f) == Nt.Res.word(b, g) : Nt.Res}:
  %e : {Nt.Res.word(a, f) == Nt.Res.word(_, g) : Nt.Res}
  same.word(a, f, g, next)

def in.word(w: Maybe<&2, Nt.Wd>, -P: Nt.Wd -> Data, -Q: Nt.Wd -> Data, h: P.In.word(w, P), next: @+x: Nt.Wd -> P(x) -> Q(x)) -> P.In.word(w, Q):
  match w:
    case Some{+x}:
      next(x)(h)
    case None{}:
      h

def to.word(+a: Maybe<&2, Nt.Wd>, +b: Maybe<&2, Nt.Wd>, +e: {b == a : Maybe<&2, Nt.Wd>}, -P: Nt.Wd -> Data, -Q: Nt.Wd -> Data, h: P.In.word(a, P), next: @+x: Nt.Wd -> P(x) -> Q(x)) -> P.In.word(b, Q):
  %Equal.sym(Maybe<&2, Nt.Wd>, b, a, e) : P.In.word(_, Q)
  in.word(a, P, Q, h, next)

def same.words(w: Maybe<&2, List<&2, Nt.Wd>>, -f: List<&2, Nt.Wd> -> Nt.Res, -g: List<&2, Nt.Wd> -> Nt.Res, next: @+x: List<&2, Nt.Wd> -> {f(x) == g(x) : Nt.Res}) -> {Nt.Res.words(w, f) == Nt.Res.words(w, g) : Nt.Res}:
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      {==}

def by.words(+a: Maybe<&2, List<&2, Nt.Wd>>, +b: Maybe<&2, List<&2, Nt.Wd>>, +e: {a == b : Maybe<&2, List<&2, Nt.Wd>>}, -f: List<&2, Nt.Wd> -> Nt.Res, -g: List<&2, Nt.Wd> -> Nt.Res, next: @+x: List<&2, Nt.Wd> -> {f(x) == g(x) : Nt.Res}) -> {Nt.Res.words(a, f) == Nt.Res.words(b, g) : Nt.Res}:
  %e : {Nt.Res.words(a, f) == Nt.Res.words(_, g) : Nt.Res}
  same.words(a, f, g, next)

def in.words(w: Maybe<&2, List<&2, Nt.Wd>>, -P: List<&2, Nt.Wd> -> Data, -Q: List<&2, Nt.Wd> -> Data, h: P.In.words(w, P), next: @+x: List<&2, Nt.Wd> -> P(x) -> Q(x)) -> P.In.words(w, Q):
  match w:
    case Some{+x}:
      next(x)(h)
    case None{}:
      h

def to.words(+a: Maybe<&2, List<&2, Nt.Wd>>, +b: Maybe<&2, List<&2, Nt.Wd>>, +e: {b == a : Maybe<&2, List<&2, Nt.Wd>>}, -P: List<&2, Nt.Wd> -> Data, -Q: List<&2, Nt.Wd> -> Data, h: P.In.words(a, P), next: @+x: List<&2, Nt.Wd> -> P(x) -> Q(x)) -> P.In.words(b, Q):
  %Equal.sym(Maybe<&2, List<&2, Nt.Wd>>, b, a, e) : P.In.words(_, Q)
  in.words(a, P, Q, h, next)

def same.state(w: Maybe<&2, Nt.State>, -f: Nt.State -> Nt.Res, -g: Nt.State -> Nt.Res, next: @+x: Nt.State -> {f(x) == g(x) : Nt.Res}) -> {Nt.Res.state(w, f) == Nt.Res.state(w, g) : Nt.Res}:
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      {==}

def by.state(+a: Maybe<&2, Nt.State>, +b: Maybe<&2, Nt.State>, +e: {a == b : Maybe<&2, Nt.State>}, -f: Nt.State -> Nt.Res, -g: Nt.State -> Nt.Res, next: @+x: Nt.State -> {f(x) == g(x) : Nt.Res}) -> {Nt.Res.state(a, f) == Nt.Res.state(b, g) : Nt.Res}:
  %e : {Nt.Res.state(a, f) == Nt.Res.state(_, g) : Nt.Res}
  same.state(a, f, g, next)

def in.state(w: Maybe<&2, Nt.State>, -P: Nt.State -> Data, -Q: Nt.State -> Data, h: P.In.state(w, P), next: @+x: Nt.State -> P(x) -> Q(x)) -> P.In.state(w, Q):
  match w:
    case Some{+x}:
      next(x)(h)
    case None{}:
      h

def to.state(+a: Maybe<&2, Nt.State>, +b: Maybe<&2, Nt.State>, +e: {b == a : Maybe<&2, Nt.State>}, -P: Nt.State -> Data, -Q: Nt.State -> Data, h: P.In.state(a, P), next: @+x: Nt.State -> P(x) -> Q(x)) -> P.In.state(b, Q):
  %Equal.sym(Maybe<&2, Nt.State>, b, a, e) : P.In.state(_, Q)
  in.state(a, P, Q, h, next)

def same.place(w: Maybe<&2, Nt.Place>, -f: Nt.Place -> Nt.Res, -g: Nt.Place -> Nt.Res, next: @+x: Nt.Place -> {f(x) == g(x) : Nt.Res}) -> {Nt.Res.place(w, f) == Nt.Res.place(w, g) : Nt.Res}:
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      {==}

def by.place(+a: Maybe<&2, Nt.Place>, +b: Maybe<&2, Nt.Place>, +e: {a == b : Maybe<&2, Nt.Place>}, -f: Nt.Place -> Nt.Res, -g: Nt.Place -> Nt.Res, next: @+x: Nt.Place -> {f(x) == g(x) : Nt.Res}) -> {Nt.Res.place(a, f) == Nt.Res.place(b, g) : Nt.Res}:
  %e : {Nt.Res.place(a, f) == Nt.Res.place(_, g) : Nt.Res}
  same.place(a, f, g, next)

def in.place(w: Maybe<&2, Nt.Place>, -P: Nt.Place -> Data, -Q: Nt.Place -> Data, h: P.In.place(w, P), next: @+x: Nt.Place -> P(x) -> Q(x)) -> P.In.place(w, Q):
  match w:
    case Some{+x}:
      next(x)(h)
    case None{}:
      h

def to.place(+a: Maybe<&2, Nt.Place>, +b: Maybe<&2, Nt.Place>, +e: {b == a : Maybe<&2, Nt.Place>}, -P: Nt.Place -> Data, -Q: Nt.Place -> Data, h: P.In.place(a, P), next: @+x: Nt.Place -> P(x) -> Q(x)) -> P.In.place(b, Q):
  %Equal.sym(Maybe<&2, Nt.Place>, b, a, e) : P.In.place(_, Q)
  in.place(a, P, Q, h, next)

def same.adr(w: Maybe<&2, Nat>, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, next: @+x: Nat -> {f(x) == g(x) : Nt.Res}) -> {Nt.Res.adr(w, f) == Nt.Res.adr(w, g) : Nt.Res}:
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      {==}

def by.adr(+a: Maybe<&2, Nat>, +b: Maybe<&2, Nat>, +e: {a == b : Maybe<&2, Nat>}, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, next: @+x: Nat -> {f(x) == g(x) : Nt.Res}) -> {Nt.Res.adr(a, f) == Nt.Res.adr(b, g) : Nt.Res}:
  %e : {Nt.Res.adr(a, f) == Nt.Res.adr(_, g) : Nt.Res}
  same.adr(a, f, g, next)

def in.adr(w: Maybe<&2, Nat>, -P: Nat -> Data, -Q: Nat -> Data, h: P.In.adr(w, P), next: @+x: Nat -> P(x) -> Q(x)) -> P.In.adr(w, Q):
  match w:
    case Some{+x}:
      next(x)(h)
    case None{}:
      h

def to.adr(+a: Maybe<&2, Nat>, +b: Maybe<&2, Nat>, +e: {b == a : Maybe<&2, Nat>}, -P: Nat -> Data, -Q: Nat -> Data, h: P.In.adr(a, P), next: @+x: Nat -> P(x) -> Q(x)) -> P.In.adr(b, Q):
  %Equal.sym(Maybe<&2, Nat>, b, a, e) : P.In.adr(_, Q)
  in.adr(a, P, Q, h, next)

def same.code(w: Maybe<&2, Nt.Ins>, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, next: @+x: Nt.Ins -> {f(x) == g(x) : Nt.Res}) -> {Nt.Res.code(w, f) == Nt.Res.code(w, g) : Nt.Res}:
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      {==}

def by.code(+a: Maybe<&2, Nt.Ins>, +b: Maybe<&2, Nt.Ins>, +e: {a == b : Maybe<&2, Nt.Ins>}, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, next: @+x: Nt.Ins -> {f(x) == g(x) : Nt.Res}) -> {Nt.Res.code(a, f) == Nt.Res.code(b, g) : Nt.Res}:
  %e : {Nt.Res.code(a, f) == Nt.Res.code(_, g) : Nt.Res}
  same.code(a, f, g, next)

def in.code(w: Maybe<&2, Nt.Ins>, -P: Nt.Ins -> Data, -Q: Nt.Ins -> Data, h: P.In.code(w, P), next: @+x: Nt.Ins -> P(x) -> Q(x)) -> P.In.code(w, Q):
  match w:
    case Some{+x}:
      next(x)(h)
    case None{}:
      h

def to.code(+a: Maybe<&2, Nt.Ins>, +b: Maybe<&2, Nt.Ins>, +e: {b == a : Maybe<&2, Nt.Ins>}, -P: Nt.Ins -> Data, -Q: Nt.Ins -> Data, h: P.In.code(a, P), next: @+x: Nt.Ins -> P(x) -> Q(x)) -> P.In.code(b, Q):
  %Equal.sym(Maybe<&2, Nt.Ins>, b, a, e) : P.In.code(_, Q)
  in.code(a, P, Q, h, next)

def same.made(r: Nt.Made, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, next: @+w: Nt.Wd -> @+s: Nt.State -> {f(w)(s) == g(w)(s) : Nt.Res}) -> {Nt.Res.made(r, f) == Nt.Res.made(r, g) : Nt.Res}:
  match r:
    case Nt.Made{+w, +s}:
      next(w)(s)
    case Nt.Made.wrong{}:
      {==}

def by.made(+a: Nt.Made, +b: Nt.Made, +e: {a == b : Nt.Made}, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, next: @+w: Nt.Wd -> @+s: Nt.State -> {f(w)(s) == g(w)(s) : Nt.Res}) -> {Nt.Res.made(a, f) == Nt.Res.made(b, g) : Nt.Res}:
  %e : {Nt.Res.made(a, f) == Nt.Res.made(_, g) : Nt.Res}
  same.made(a, f, g, next)

def same.then(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, next: @+w: Nt.Wd -> @+s: Nt.State -> {f(w)(s) == g(w)(s) : Nt.Res}) -> {Nt.Res.then(r, f) == Nt.Res.then(r, g) : Nt.Res}:
  match r:
    case Nt.Res.ret{+w, +s}:
      next(w)(s)
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      {==}

def by.then(+a: Nt.Res, +b: Nt.Res, +e: {a == b : Nt.Res}, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, next: @+w: Nt.Wd -> @+s: Nt.State -> {f(w)(s) == g(w)(s) : Nt.Res}) -> {Nt.Res.then(a, f) == Nt.Res.then(b, g) : Nt.Res}:
  %e : {Nt.Res.then(a, f) == Nt.Res.then(_, g) : Nt.Res}
  same.then(a, f, g, next)

def same.need.if(b: Maybe<&2, Bool>, +w: Nt.Wd, +s: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, next: {f(w)(s) == g(w)(s) : Nt.Res}) -> {Nt.Res.need.if(b, w, s, f) == Nt.Res.need.if(b, w, s, g) : Nt.Res}:
  match b:
    case Some{True{}}:
      {==}
    case Some{False{}}:
      next
    case None{}:
      {==}

def same.need(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, next: @+w: Nt.Wd -> @+s: Nt.State -> {f(w)(s) == g(w)(s) : Nt.Res}) -> {Nt.Res.need(r, f) == Nt.Res.need(r, g) : Nt.Res}:
  match r:
    case Nt.Res.ret{+w, +s}:
      same.need.if(Nt.Test.run(Nt.Test.none{}, w, w), w, s, f, g, next(w)(s))
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      {==}

def by.need(+a: Nt.Res, +b: Nt.Res, +e: {a == b : Nt.Res}, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, next: @+w: Nt.Wd -> @+s: Nt.State -> {f(w)(s) == g(w)(s) : Nt.Res}) -> {Nt.Res.need(a, f) == Nt.Res.need(b, g) : Nt.Res}:
  %e : {Nt.Res.need(a, f) == Nt.Res.need(_, g) : Nt.Res}
  same.need(a, f, g, next)

def same.if(b: Maybe<&2, Bool>, -f: Unit -> Nt.Res, -g: Unit -> Nt.Res, -F: Unit -> Nt.Res, -G: Unit -> Nt.Res, yes: {f(Unit{}) == F(Unit{}) : Nt.Res}, no: {g(Unit{}) == G(Unit{}) : Nt.Res}) -> {Nt.Res.if(b, f, g) == Nt.Res.if(b, F, G) : Nt.Res}:
  match b:
    case Some{True{}}:
      yes
    case Some{False{}}:
      no
    case None{}:
      {==}

def by.if(+a: Maybe<&2, Bool>, +b: Maybe<&2, Bool>, +e: {a == b : Maybe<&2, Bool>}, -f: Unit -> Nt.Res, -g: Unit -> Nt.Res, -F: Unit -> Nt.Res, -G: Unit -> Nt.Res, yes: {f(Unit{}) == F(Unit{}) : Nt.Res}, no: {g(Unit{}) == G(Unit{}) : Nt.Res}) -> {Nt.Res.if(a, f, g) == Nt.Res.if(b, F, G) : Nt.Res}:
  %e : {Nt.Res.if(a, f, g) == Nt.Res.if(_, F, G) : Nt.Res}
  same.if(a, f, g, F, G, yes, no)

def same.fix(b: Maybe<&2, Bool>, w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -g: Unit -> Nt.Res, -F: Nt.Wd -> Nt.Res, -G: Unit -> Nt.Res, yes: @+x: Nt.Wd -> {f(x) == F(x) : Nt.Res}, no: {g(Unit{}) == G(Unit{}) : Nt.Res}) -> {Nt.Res.fix(b, w, f, g) == Nt.Res.fix(b, w, F, G) : Nt.Res}:
  match b:
    case Some{True{}}:
      same.word(w, f, F, yes)
    case Some{False{}}:
      no
    case None{}:
      {==}

def by.fix(+a: Maybe<&2, Bool>, +b: Maybe<&2, Bool>, +e: {a == b : Maybe<&2, Bool>}, +v: Maybe<&2, Nt.Wd>, +w: Maybe<&2, Nt.Wd>, +d: {v == w : Maybe<&2, Nt.Wd>}, -f: Nt.Wd -> Nt.Res, -g: Unit -> Nt.Res, -F: Nt.Wd -> Nt.Res, -G: Unit -> Nt.Res, yes: @+x: Nt.Wd -> {f(x) == F(x) : Nt.Res}, no: {g(Unit{}) == G(Unit{}) : Nt.Res}) -> {Nt.Res.fix(a, v, f, g) == Nt.Res.fix(b, w, F, G) : Nt.Res}:
  %e : {Nt.Res.fix(a, v, f, g) == Nt.Res.fix(_, w, F, G) : Nt.Res}
  %d : {Nt.Res.fix(a, v, f, g) == Nt.Res.fix(a, _, F, G) : Nt.Res}
  same.fix(a, v, f, g, F, G, yes, no)

def same.num(w: Maybe<&2, Nt.Wd>, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, next: @+x: Nat -> {f(x) == g(x) : Nt.Res}) -> {Nt.Res.num(w, f) == Nt.Res.num(w, g) : Nt.Res}:
  match w:
    case Some{Nt.Wd.num{+x}}:
      next(x)
    case Some{Nt.Wd.word{_, _}}:
      {==}
    case Some{Nt.Wd.ptr{_,_,_,_}}:
      {==}
    case Some{Nt.Wd.ctor{_}}:
      {==}
    case Some{Nt.Wd.odd{_}}:
      {==}
    case Some{Nt.Wd.lab{_}}:
      {==}
    case Some{Nt.Wd.rfl{}}:
      {==}
    case Some{Nt.Wd.opq{}}:
      {==}
    case Some{Nt.Wd.nil{}}:
      {==}
    case Some{Nt.Wd.nat{_}}:
      {==}
    case Some{Nt.Wd.u32{_}}:
      {==}
    case Some{Nt.Wd.fun{_}}:
      {==}
    case Some{Nt.Wd.exp{_}}:
      {==}
    case Some{Nt.Wd.none{}}:
      {==}
    case Some{Nt.Wd.hdr{_,_}}:
      {==}
    case Some{Nt.Wd.fwd{_}}:
      {==}
    case Some{Nt.Wd.adr{_}}:
      {==}
    case Some{Nt.Wd.arr{_,_,_,_}}:
      {==}
    case Some{Nt.Wd.flat{_,_}}:
      {==}
    case Some{Nt.Wd.slot{_,_}}:
      {==}
    case Some{Nt.Wd.raw{_}}:
      {==}
    case None{}:
      {==}

def by.num(+a: Maybe<&2, Nt.Wd>, +b: Maybe<&2, Nt.Wd>, +e: {a == b : Maybe<&2, Nt.Wd>}, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, next: @+x: Nat -> {f(x) == g(x) : Nt.Res}) -> {Nt.Res.num(a, f) == Nt.Res.num(b, g) : Nt.Res}:
  %e : {Nt.Res.num(a, f) == Nt.Res.num(_, g) : Nt.Res}
  same.num(a, f, g, next)

def same.byte.n(n: Nat, +b: Word(n), -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Nt.Res, next: @+x: Word(8n) -> {f(x) == g(x) : Nt.Res}) -> {Nt.Res.byte(Some{Nt.Wd.word{n, b}}, f) == Nt.Res.byte(Some{Nt.Wd.word{n, b}}, g) : Nt.Res}:
  match n b:
    case 0n _:
      {==}
    case 1n _:
      {==}
    case 2n _:
      {==}
    case 3n _:
      {==}
    case 4n _:
      {==}
    case 5n _:
      {==}
    case 6n _:
      {==}
    case 7n _:
      {==}
    case 8n +b0:
      next(b0)
    case 9n+_ _:
      {==}

def same.byte(w: Maybe<&2, Nt.Wd>, -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Nt.Res, next: @+x: Word(8n) -> {f(x) == g(x) : Nt.Res}) -> {Nt.Res.byte(w, f) == Nt.Res.byte(w, g) : Nt.Res}:
  match w:
    case Some{Nt.Wd.word{+n, +b}}:
      same.byte.n(n, b, f, g, next)
    case Some{Nt.Wd.num{_}}:
      {==}
    case Some{Nt.Wd.ptr{_,_,_,_}}:
      {==}
    case Some{Nt.Wd.ctor{_}}:
      {==}
    case Some{Nt.Wd.odd{_}}:
      {==}
    case Some{Nt.Wd.lab{_}}:
      {==}
    case Some{Nt.Wd.rfl{}}:
      {==}
    case Some{Nt.Wd.opq{}}:
      {==}
    case Some{Nt.Wd.nil{}}:
      {==}
    case Some{Nt.Wd.nat{_}}:
      {==}
    case Some{Nt.Wd.u32{_}}:
      {==}
    case Some{Nt.Wd.fun{_}}:
      {==}
    case Some{Nt.Wd.exp{_}}:
      {==}
    case Some{Nt.Wd.none{}}:
      {==}
    case Some{Nt.Wd.hdr{_,_}}:
      {==}
    case Some{Nt.Wd.fwd{_}}:
      {==}
    case Some{Nt.Wd.adr{_}}:
      {==}
    case Some{Nt.Wd.arr{_,_,_,_}}:
      {==}
    case Some{Nt.Wd.flat{_,_}}:
      {==}
    case Some{Nt.Wd.slot{_,_}}:
      {==}
    case Some{Nt.Wd.raw{_}}:
      {==}
    case None{}:
      {==}

def by.byte(+a: Maybe<&2, Nt.Wd>, +b: Maybe<&2, Nt.Wd>, +e: {a == b : Maybe<&2, Nt.Wd>}, -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Nt.Res, next: @+x: Word(8n) -> {f(x) == g(x) : Nt.Res}) -> {Nt.Res.byte(a, f) == Nt.Res.byte(b, g) : Nt.Res}:
  %e : {Nt.Res.byte(a, f) == Nt.Res.byte(_, g) : Nt.Res}
  same.byte(a, f, g, next)

def in.made(r: Nt.Made, -P: Nt.Wd -> Nt.State -> Data, -Q: Nt.Wd -> Nt.State -> Data, h: P.In.made(r, P), next: @+w: Nt.Wd -> @+s: Nt.State -> P(w)(s) -> Q(w)(s)) -> P.In.made(r, Q):
  match r:
    case Nt.Made{+w, +s}:
      next(w)(s)(h)
    case Nt.Made.wrong{}:
      h

def to.made(+a: Nt.Made, +b: Nt.Made, +e: {b == a : Nt.Made}, -P: Nt.Wd -> Nt.State -> Data, -Q: Nt.Wd -> Nt.State -> Data, h: P.In.made(a, P), next: @+w: Nt.Wd -> @+s: Nt.State -> P(w)(s) -> Q(w)(s)) -> P.In.made(b, Q):
  %Equal.sym(Nt.Made, b, a, e) : P.In.made(_, Q)
  in.made(a, P, Q, h, next)

def in.then(r: Nt.Res, -P: Nt.Wd -> Nt.State -> Data, -Q: Nt.Wd -> Nt.State -> Data, h: P.In.then(r, P), next: @+w: Nt.Wd -> @+s: Nt.State -> P(w)(s) -> Q(w)(s)) -> P.In.then(r, Q):
  match r:
    case Nt.Res.ret{+w, +s}:
      next(w)(s)(h)
    case Nt.Res.trap{}:
      h
    case Nt.Res.wrong{}:
      h
    case Nt.Res.more{}:
      h

def to.then(+a: Nt.Res, +b: Nt.Res, +e: {b == a : Nt.Res}, -P: Nt.Wd -> Nt.State -> Data, -Q: Nt.Wd -> Nt.State -> Data, h: P.In.then(a, P), next: @+w: Nt.Wd -> @+s: Nt.State -> P(w)(s) -> Q(w)(s)) -> P.In.then(b, Q):
  %Equal.sym(Nt.Res, b, a, e) : P.In.then(_, Q)
  in.then(a, P, Q, h, next)

def in.if(b: Maybe<&2, Bool>, -P: Unit -> Data, -Q: Unit -> Data, -P2: Unit -> Data, -Q2: Unit -> Data, h: P.In.if(b, P, Q), yes: P(Unit{}) -> P2(Unit{}), no: Q(Unit{}) -> Q2(Unit{})) -> P.In.if(b, P2, Q2):
  match b:
    case Some{True{}}:
      yes(h)
    case Some{False{}}:
      no(h)
    case None{}:
      h

def to.if(+a: Maybe<&2, Bool>, +b: Maybe<&2, Bool>, +e: {b == a : Maybe<&2, Bool>}, -P: Unit -> Data, -Q: Unit -> Data, -P2: Unit -> Data, -Q2: Unit -> Data, h: P.In.if(a, P, Q), yes: P(Unit{}) -> P2(Unit{}), no: Q(Unit{}) -> Q2(Unit{})) -> P.In.if(b, P2, Q2):
  %Equal.sym(Maybe<&2, Bool>, b, a, e) : P.In.if(_, P2, Q2)
  in.if(a, P, Q, P2, Q2, h, yes, no)

def to.byte(+a: Maybe<&2, Nt.Wd>, +b: Maybe<&2, Nt.Wd>, +e: {b == a : Maybe<&2, Nt.Wd>}, -P: Word(8n) -> Data, -Q: Word(8n) -> Data, h: P.In.byte(a, P), next: @+x: Word(8n) -> P(x) -> Q(x)) -> P.In.byte(b, Q):
  (+n, (d, i)) = h
  (n, (Equal.trans(Maybe<&2, Nt.Wd>, b, a, Some{Nt.Wd.word{8n, n}}, e, d), next(n)(i)))

def to.num(+a: Maybe<&2, Nt.Wd>, +b: Maybe<&2, Nt.Wd>, +e: {b == a : Maybe<&2, Nt.Wd>}, -P: Nat -> Data, -Q: Nat -> Data, h: P.In.num(a, P), next: @+x: Nat -> P(x) -> Q(x)) -> P.In.num(b, Q):
  (+n, (d, i)) = h
  (n, (Equal.trans(Maybe<&2, Nt.Wd>, b, a, Some{Nt.Wd.num{n}}, e, d), next(n)(i)))

def to.need(+a: Nt.Res, +b: Nt.Res, +e: {b == a : Nt.Res}, -P: Nt.Wd -> Nt.State -> Data, -Q: Nt.Wd -> Nt.State -> Data, h: P.In.need(a, P), next: @+w: Nt.Wd -> @+s: Nt.State -> P(w)(s) -> Q(w)(s)) -> P.In.need(b, Q):
  (+w, (+s, (d, (t, i)))) = h
  (w, (s, (Equal.trans(Nt.Res, b, a, Nt.Res.ret{w, s}, e, d), (t, next(w)(s)(i)))))

def in.fix(b: Maybe<&2, Bool>, w: Maybe<&2, Nt.Wd>, -P: Nt.Wd -> Data, -Q: Unit -> Data, -P2: Nt.Wd -> Data, -Q2: Unit -> Data, h: P.In.fix(b, w, P, Q), yes: @+x: Nt.Wd -> P(x) -> P2(x), no: Q(Unit{}) -> Q2(Unit{})) -> P.In.fix(b, w, P2, Q2):
  match b:
    case Some{True{}}:
      in.word(w, P, P2, h, yes)
    case Some{False{}}:
      no(h)
    case None{}:
      h

def to.fix(+a: Maybe<&2, Bool>, +b: Maybe<&2, Bool>, +e: {b == a : Maybe<&2, Bool>}, +v: Maybe<&2, Nt.Wd>, +w: Maybe<&2, Nt.Wd>, +d: {w == v : Maybe<&2, Nt.Wd>}, -P: Nt.Wd -> Data, -Q: Unit -> Data, -P2: Nt.Wd -> Data, -Q2: Unit -> Data, h: P.In.fix(a, v, P, Q), yes: @+x: Nt.Wd -> P(x) -> P2(x), no: Q(Unit{}) -> Q2(Unit{})) -> P.In.fix(b, w, P2, Q2):
  %Equal.sym(Maybe<&2, Bool>, b, a, e) : P.In.fix(_, w, P2, Q2)
  %Equal.sym(Maybe<&2, Nt.Wd>, w, v, d) : P.In.fix(a, _, P2, Q2)
  in.fix(a, v, P, Q, P2, Q2, h, yes, no)

def alt(b: Bool, -A: Data, -B: Data, -C: Data, h: P.Pick(b, A, B), next: B -> C) -> P.Pick(b, A, C):
  match b:
    case True{}:
      h
    case False{}:
      next(h)

def to.enter(+p: Nat, +f: Nt.Fn, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop, -P: Nt.Ins -> Data, -Q: Nt.Ins -> Data, h: P.Enter(p, f, ws, s, fs, g, P), next: @+b: Nt.Ins -> P(b) -> Q(b)) -> P.Enter(p, f, ws, s, fs, g, Q):
  (+b, (e, (+k, i))) = h
  (b, (e, (k, alt(k, {P.Stop{p, f, ws, s} == g : P.Stop}, P(b), Q(b), i, next(b)))))

def same.goto.if(ok: Bool, +c: Nt.Ins, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, next: @+x: Nt.Ins -> {f(x) == g(x) : Nt.Res}) -> {Nt.Res.goto.if(ok, c, f) == Nt.Res.goto.if(ok, c, g) : Nt.Res}:
  match ok:
    case True{}:
      next(c)
    case False{}:
      {==}

def same.goto(d: Maybe<&2, Nt.Fun>, +n: Nat, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, next: @+x: Nt.Ins -> {f(x) == g(x) : Nt.Res}) -> {Nt.Res.goto(d, n, f) == Nt.Res.goto(d, n, g) : Nt.Res}:
  match d:
    case Some{Nt.Fun{_, +m, +c}}:
      same.goto.if(Nat.is_eq(m, n), c, f, g, next)
    case None{}:
      {==}

# Expressions
# -----------

def ok(+x: Nat) -> {Ck.Ok(All(), x) == True{} : Bool}:
  %Equal.sym(Bool, Nat.is_le(0n, x), True{}, K.le.of_zero(x)) : {Bool.or(Bool.and(_, True{}), False{}) == True{} : Bool}
  {==}

def put.ok(+x: Nat) -> {Ck.Put.ok(All(), x) == True{} : Bool}:
  %Equal.sym(Bool, Nat.is_le(0n, x), True{}, K.le.of_zero(x)) : {Bool.and(_, True{}) == True{} : Bool}
  {==}

def mem.load(+m: P.Wds(), +pg: Nat, +w: Nt.Wd, +i: Nat) -> {Ck.Mem.load(All(), m, pg, w, i) == Nt.Mem.load(m, pg, w, i) : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Bool, Ck.Ok(All(), Ck.Adr(w, i)), True{}, ok(Ck.Adr(w, i))) : {Bool.pick(Maybe<&2, Nt.Wd>, _, Nt.Mem.load(m, pg, w, i), None{}) == Nt.Mem.load(m, pg, w, i) : Maybe<&2, Nt.Wd>}
  {==}

def load(w: Maybe<&2, Nt.Wd>, +m: P.Wds(), +pg: Nat, +i: Nat) -> {Ck.Exp.load.run(All(), m, pg, w, i) == Nt.Exp.load.run(m, pg, w, i) : Maybe<&2, Nt.Wd>}:
  match w:
    case Some{+x}:
      mem.load(m, pg, x, i)
    case None{}:
      {==}

def field.if(ok: Bool, w: Nt.Wd, +m: P.Wds(), +pg: Nat, +i: Nat) -> {Ck.Exp.field.if(All(), ok, m, pg, w, i) == Nt.Exp.field.if(ok, m, pg, w, i) : Maybe<&2, Nt.Wd>}:
  match ok w:
    case True{} Nt.Wd.ptr{+t, +d, +a, +u}:
      mem.load(m, pg, Nt.Wd.ptr{t, d, a, u}, i)
    case True{} Nt.Wd.num{_}:
      {==}
    case True{} Nt.Wd.word{_, _}:
      {==}
    case True{} Nt.Wd.ctor{_}:
      {==}
    case True{} Nt.Wd.odd{_}:
      {==}
    case True{} Nt.Wd.lab{_}:
      {==}
    case True{} Nt.Wd.rfl{}:
      {==}
    case True{} Nt.Wd.opq{}:
      {==}
    case True{} Nt.Wd.nil{}:
      {==}
    case True{} Nt.Wd.nat{_}:
      {==}
    case True{} Nt.Wd.u32{_}:
      {==}
    case True{} Nt.Wd.fun{_}:
      {==}
    case True{} Nt.Wd.exp{_}:
      {==}
    case True{} Nt.Wd.none{}:
      {==}
    case True{} Nt.Wd.hdr{_,_}:
      {==}
    case True{} Nt.Wd.fwd{_}:
      {==}
    case True{} Nt.Wd.adr{_}:
      {==}
    case True{} Nt.Wd.arr{_,_,_,_}:
      {==}
    case True{} Nt.Wd.flat{_,_}:
      {==}
    case True{} Nt.Wd.slot{_,_}:
      {==}
    case True{} Nt.Wd.raw{_}:
      {==}
    case False{} _:
      {==}

def field(w: Maybe<&2, Nt.Wd>, +m: P.Wds(), +pg: Nat, +k: List<&2, Word(8n)>, +i: Nat) -> {Ck.Exp.field.run(All(), m, pg, k, w, i) == Nt.Exp.field.run(m, pg, k, w, i) : Maybe<&2, Nt.Wd>}:
  match w:
    case Some{+x}:
      field.if(Nt.Label.is(Nt.Wd.label(x), k) && Nat.is_lt(i, Nt.Wd.count(x)), x, m, pg, i)
    case None{}:
      {==}

def byte.at(p: Nt.Place, +m: P.Wds(), +pg: Nat) -> {Ck.Mem.byte(All(), m, pg, p) == Nt.Mem.byte(m, pg, p) : Maybe<&2, Nt.Wd>}:
  match p:
    case Nt.Place{+a, +i}:
      Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Wd>, z => Nt.Raw.get(z, i), Ck.Mem.load(All(), m, pg, Nt.Wd.adr{a}, 0n), Nt.Mem.load(m, pg, Nt.Wd.adr{a}, 0n), mem.load(m, pg, Nt.Wd.adr{a}, 0n))

def byte.of(b: Maybe<&2, Nt.Wd>, +a: Nat, +m: P.Wds(), +pg: Nat) -> {Ck.Exp.byte.run(All(), m, pg, Some{Nt.Wd.adr{a}}, b) == Nt.Exp.byte.run(m, pg, Some{Nt.Wd.adr{a}}, b) : Maybe<&2, Nt.Wd>}:
  match b:
    case Some{Nt.Wd.num{+n}}:
      byte.at(Nt.Place.of(n, a), m, pg)
    case Some{Nt.Wd.word{_, _}}:
      {==}
    case Some{Nt.Wd.ptr{_,_,_,_}}:
      {==}
    case Some{Nt.Wd.ctor{_}}:
      {==}
    case Some{Nt.Wd.odd{_}}:
      {==}
    case Some{Nt.Wd.lab{_}}:
      {==}
    case Some{Nt.Wd.rfl{}}:
      {==}
    case Some{Nt.Wd.opq{}}:
      {==}
    case Some{Nt.Wd.nil{}}:
      {==}
    case Some{Nt.Wd.nat{_}}:
      {==}
    case Some{Nt.Wd.u32{_}}:
      {==}
    case Some{Nt.Wd.fun{_}}:
      {==}
    case Some{Nt.Wd.exp{_}}:
      {==}
    case Some{Nt.Wd.none{}}:
      {==}
    case Some{Nt.Wd.hdr{_,_}}:
      {==}
    case Some{Nt.Wd.fwd{_}}:
      {==}
    case Some{Nt.Wd.adr{_}}:
      {==}
    case Some{Nt.Wd.arr{_,_,_,_}}:
      {==}
    case Some{Nt.Wd.flat{_,_}}:
      {==}
    case Some{Nt.Wd.slot{_,_}}:
      {==}
    case Some{Nt.Wd.raw{_}}:
      {==}
    case None{}:
      {==}

def byte(a: Maybe<&2, Nt.Wd>, +b: Maybe<&2, Nt.Wd>, +m: P.Wds(), +pg: Nat) -> {Ck.Exp.byte.run(All(), m, pg, a, b) == Nt.Exp.byte.run(m, pg, a, b) : Maybe<&2, Nt.Wd>}:
  match a:
    case Some{Nt.Wd.adr{+n}}:
      byte.of(b, n, m, pg)
    case Some{Nt.Wd.num{_}}:
      {==}
    case Some{Nt.Wd.word{_, _}}:
      {==}
    case Some{Nt.Wd.ptr{_,_,_,_}}:
      {==}
    case Some{Nt.Wd.ctor{_}}:
      {==}
    case Some{Nt.Wd.odd{_}}:
      {==}
    case Some{Nt.Wd.lab{_}}:
      {==}
    case Some{Nt.Wd.rfl{}}:
      {==}
    case Some{Nt.Wd.opq{}}:
      {==}
    case Some{Nt.Wd.nil{}}:
      {==}
    case Some{Nt.Wd.nat{_}}:
      {==}
    case Some{Nt.Wd.u32{_}}:
      {==}
    case Some{Nt.Wd.fun{_}}:
      {==}
    case Some{Nt.Wd.exp{_}}:
      {==}
    case Some{Nt.Wd.none{}}:
      {==}
    case Some{Nt.Wd.hdr{_,_}}:
      {==}
    case Some{Nt.Wd.fwd{_}}:
      {==}
    case Some{Nt.Wd.arr{_,_,_,_}}:
      {==}
    case Some{Nt.Wd.flat{_,_}}:
      {==}
    case Some{Nt.Wd.slot{_,_}}:
      {==}
    case Some{Nt.Wd.raw{_}}:
      {==}
    case None{}:
      {==}

def exp(e: Nt.Exp, +ls: P.Wds(), +m: P.Wds(), +gs: P.Wds(), +pg: Nat) -> {Ck.Exp.run(All(), e, ls, m, gs, pg) == Nt.Exp.run(e, ls, m, gs, pg) : Maybe<&2, Nt.Wd>}:
  match e:
    case Nt.Exp.loc{_}:
      {==}
    case Nt.Exp.imm{_}:
      {==}
    case Nt.Exp.reg{_}:
      {==}
    case Nt.Exp.load{+x, +i}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Ck.Exp.run(All(), x, ls, m, gs, pg), Nt.Exp.run(x, ls, m, gs, pg), exp(x, ls, m, gs, pg)) : {Ck.Exp.load.run(All(), m, pg, _, i) == Nt.Exp.load.run(m, pg, Nt.Exp.run(x, ls, m, gs, pg), i) : Maybe<&2, Nt.Wd>}
      load(Nt.Exp.run(x, ls, m, gs, pg), m, pg, i)
    case Nt.Exp.field{+k, +x, +i}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Ck.Exp.run(All(), x, ls, m, gs, pg), Nt.Exp.run(x, ls, m, gs, pg), exp(x, ls, m, gs, pg)) : {Ck.Exp.field.run(All(), m, pg, k, _, i) == Nt.Exp.field.run(m, pg, k, Nt.Exp.run(x, ls, m, gs, pg), i) : Maybe<&2, Nt.Wd>}
      field(Nt.Exp.run(x, ls, m, gs, pg), m, pg, k, i)
    case Nt.Exp.byte{+x, +y}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Ck.Exp.run(All(), x, ls, m, gs, pg), Nt.Exp.run(x, ls, m, gs, pg), exp(x, ls, m, gs, pg)) : {Ck.Exp.byte.run(All(), m, pg, _, Ck.Exp.run(All(), y, ls, m, gs, pg)) == Nt.Exp.byte.run(m, pg, Nt.Exp.run(x, ls, m, gs, pg), Nt.Exp.run(y, ls, m, gs, pg)) : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Ck.Exp.run(All(), y, ls, m, gs, pg), Nt.Exp.run(y, ls, m, gs, pg), exp(y, ls, m, gs, pg)) : {Ck.Exp.byte.run(All(), m, pg, Nt.Exp.run(x, ls, m, gs, pg), _) == Nt.Exp.byte.run(m, pg, Nt.Exp.run(x, ls, m, gs, pg), Nt.Exp.run(y, ls, m, gs, pg)) : Maybe<&2, Nt.Wd>}
      byte(Nt.Exp.run(x, ls, m, gs, pg), Nt.Exp.run(y, ls, m, gs, pg), m, pg)
    case Nt.Exp.op{+o, +x, +y}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Ck.Exp.run(All(), x, ls, m, gs, pg), Nt.Exp.run(x, ls, m, gs, pg), exp(x, ls, m, gs, pg)) : {Nt.Exp.op.run(o, _, Ck.Exp.run(All(), y, ls, m, gs, pg)) == Nt.Exp.op.run(o, Nt.Exp.run(x, ls, m, gs, pg), Nt.Exp.run(y, ls, m, gs, pg)) : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Ck.Exp.run(All(), y, ls, m, gs, pg), Nt.Exp.run(y, ls, m, gs, pg), exp(y, ls, m, gs, pg)) : {Nt.Exp.op.run(o, Nt.Exp.run(x, ls, m, gs, pg), _) == Nt.Exp.op.run(o, Nt.Exp.run(x, ls, m, gs, pg), Nt.Exp.run(y, ls, m, gs, pg)) : Maybe<&2, Nt.Wd>}
      {==}
    case Nt.Exp.if{+o, +x, +y, +a, +b}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Ck.Exp.run(All(), x, ls, m, gs, pg), Nt.Exp.run(x, ls, m, gs, pg), exp(x, ls, m, gs, pg)) : {Nt.Exp.if.run(Nt.Exp.test.run(o, _, Ck.Exp.run(All(), y, ls, m, gs, pg)), Ck.Exp.run(All(), a, ls, m, gs, pg), Ck.Exp.run(All(), b, ls, m, gs, pg)) == Nt.Exp.if.run(Nt.Exp.test.run(o, Nt.Exp.run(x, ls, m, gs, pg), Nt.Exp.run(y, ls, m, gs, pg)), Nt.Exp.run(a, ls, m, gs, pg), Nt.Exp.run(b, ls, m, gs, pg)) : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Ck.Exp.run(All(), y, ls, m, gs, pg), Nt.Exp.run(y, ls, m, gs, pg), exp(y, ls, m, gs, pg)) : {Nt.Exp.if.run(Nt.Exp.test.run(o, Nt.Exp.run(x, ls, m, gs, pg), _), Ck.Exp.run(All(), a, ls, m, gs, pg), Ck.Exp.run(All(), b, ls, m, gs, pg)) == Nt.Exp.if.run(Nt.Exp.test.run(o, Nt.Exp.run(x, ls, m, gs, pg), Nt.Exp.run(y, ls, m, gs, pg)), Nt.Exp.run(a, ls, m, gs, pg), Nt.Exp.run(b, ls, m, gs, pg)) : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Ck.Exp.run(All(), a, ls, m, gs, pg), Nt.Exp.run(a, ls, m, gs, pg), exp(a, ls, m, gs, pg)) : {Nt.Exp.if.run(Nt.Exp.test.run(o, Nt.Exp.run(x, ls, m, gs, pg), Nt.Exp.run(y, ls, m, gs, pg)), _, Ck.Exp.run(All(), b, ls, m, gs, pg)) == Nt.Exp.if.run(Nt.Exp.test.run(o, Nt.Exp.run(x, ls, m, gs, pg), Nt.Exp.run(y, ls, m, gs, pg)), Nt.Exp.run(a, ls, m, gs, pg), Nt.Exp.run(b, ls, m, gs, pg)) : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Ck.Exp.run(All(), b, ls, m, gs, pg), Nt.Exp.run(b, ls, m, gs, pg), exp(b, ls, m, gs, pg)) : {Nt.Exp.if.run(Nt.Exp.test.run(o, Nt.Exp.run(x, ls, m, gs, pg), Nt.Exp.run(y, ls, m, gs, pg)), Nt.Exp.run(a, ls, m, gs, pg), _) == Nt.Exp.if.run(Nt.Exp.test.run(o, Nt.Exp.run(x, ls, m, gs, pg), Nt.Exp.run(y, ls, m, gs, pg)), Nt.Exp.run(a, ls, m, gs, pg), Nt.Exp.run(b, ls, m, gs, pg)) : Maybe<&2, Nt.Wd>}
      {==}

def exps(es: List<&2, Nt.Exp>, +ls: P.Wds(), +m: P.Wds(), +gs: P.Wds(), +pg: Nat) -> {Ck.Exp.runs(All(), es, ls, m, gs, pg) == Nt.Exp.runs(es, ls, m, gs, pg) : Maybe<&2, List<&2, Nt.Wd>>}:
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Ck.Exp.run(All(), e, ls, m, gs, pg), Nt.Exp.run(e, ls, m, gs, pg), exp(e, ls, m, gs, pg)) : {Nt.Wds.cons(_, Ck.Exp.runs(All(), rest, ls, m, gs, pg)) == Nt.Wds.cons(Nt.Exp.run(e, ls, m, gs, pg), Nt.Exp.runs(rest, ls, m, gs, pg)) : Maybe<&2, List<&2, Nt.Wd>>}
      %Equal.sym(Maybe<&2, List<&2, Nt.Wd>>, Ck.Exp.runs(All(), rest, ls, m, gs, pg), Nt.Exp.runs(rest, ls, m, gs, pg), exps(rest, ls, m, gs, pg)) : {Nt.Wds.cons(Nt.Exp.run(e, ls, m, gs, pg), _) == Nt.Wds.cons(Nt.Exp.run(e, ls, m, gs, pg), Nt.Exp.runs(rest, ls, m, gs, pg)) : Maybe<&2, List<&2, Nt.Wd>>}
      {==}

# The state
# ---------

def E(s: Nt.State, +e: Nt.Exp, +ls: P.Wds()) -> {Ck.State.exp(All(), s, e, ls) == Nt.State.exp(s, e, ls) : Maybe<&2, Nt.Wd>}:
  match s:
    case Nt.State{+m, +gs, +pg, _, _}:
      exp(e, ls, m, gs, pg)

def Es(s: Nt.State, +es: List<&2, Nt.Exp>, +ls: P.Wds()) -> {Ck.State.exps(All(), s, es, ls) == Nt.State.exps(s, es, ls) : Maybe<&2, List<&2, Nt.Wd>>}:
  match s:
    case Nt.State{+m, +gs, +pg, _, _}:
      exps(es, ls, m, gs, pg)

def Te(+s: Nt.State, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +ls: P.Wds()) -> {Ck.State.test(All(), s, o, x, y, ls) == Nt.State.test(s, o, x, y, ls) : Maybe<&2, Bool>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Ck.State.exp(All(), s, x, ls), Nt.State.exp(s, x, ls), E(s, x, ls)) : {Nt.Exp.test.run(o, _, Ck.State.exp(All(), s, y, ls)) == Nt.State.test(s, o, x, y, ls) : Maybe<&2, Bool>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Ck.State.exp(All(), s, y, ls), Nt.State.exp(s, y, ls), E(s, y, ls)) : {Nt.Exp.test.run(o, Nt.State.exp(s, x, ls), _) == Nt.State.test(s, o, x, y, ls) : Maybe<&2, Bool>}
  {==}

def Pl(+s: Nt.State, +a: Nt.Exp, +x: Nt.Exp, +ls: P.Wds()) -> {Nt.Wd.place(Ck.State.exp(All(), s, a, ls), Ck.State.exp(All(), s, x, ls)) == Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)) : Maybe<&2, Nt.Place>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Ck.State.exp(All(), s, a, ls), Nt.State.exp(s, a, ls), E(s, a, ls)) : {Nt.Wd.place(_, Ck.State.exp(All(), s, x, ls)) == Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)) : Maybe<&2, Nt.Place>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Ck.State.exp(All(), s, x, ls), Nt.State.exp(s, x, ls), E(s, x, ls)) : {Nt.Wd.place(Nt.State.exp(s, a, ls), _) == Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)) : Maybe<&2, Nt.Place>}
  {==}

def St(+s: Nt.State, +a: Nat, +w: Nt.Wd) -> {Ck.State.store(All(), s, a, w) == Nt.State.store(s, a, w) : Maybe<&2, Nt.State>}:
  %Equal.sym(Bool, Ck.Put.ok(All(), a), True{}, put.ok(a)) : {Bool.pick(Maybe<&2, Nt.State>, _, Nt.State.store(s, a, w), None{}) == Nt.State.store(s, a, w) : Maybe<&2, Nt.State>}
  {==}

def put.of(w: Maybe<&2, Nt.Wd>, +s: Nt.State, +a: Nat) -> {Ck.State.put.of(All(), w, s, a) == Nt.State.put.of(w, s, a) : Maybe<&2, Nt.State>}:
  match w:
    case Some{+x}:
      St(s, a, x)
    case None{}:
      {==}

def Pu(+s: Nt.State, p: Nt.Place, +b: Word(8n)) -> {Ck.State.put(All(), s, p, b) == Nt.State.put(s, p, b) : Maybe<&2, Nt.State>}:
  match p:
    case Nt.Place{+a, +i}:
      put.of(Nt.Raw.put(i, Nt.State.get(s, a), b), s, a)

def puts(n: Nat, +a: Nat) -> {Ck.Puts.ok(All(), a, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Bool, Ck.Put.ok(All(), Nat.add(p, a)), True{}, put.ok(Nat.add(p, a))) : {Bool.and(_, Ck.Puts.ok(All(), a, p)) == True{} : Bool}
      puts(p, a)

def Ce(+s: Nt.State, +t: Nt.Cell, +ws: P.Wds()) -> {Ck.State.cell(All(), s, t, ws) == Nt.State.cell(s, t, ws) : Nt.Made}:
  %Equal.sym(Bool, Ck.Puts.ok(All(), Ck.State.next(s), List.length(&2, Nt.Wd, ws)), True{}, puts(List.length(&2, Nt.Wd, ws), Ck.State.next(s))) : {Bool.pick(Nt.Made, _, Nt.State.cell(s, t, ws), Nt.Made.wrong{}) == Nt.State.cell(s, t, ws) : Nt.Made}
  {==}

# The run
# -------

# this rule asks about no mark
def named.all(+fs: List<&2, Nt.Fun>, m: Maybe<&2, Nt.Fn>) -> {Ck.Plain.named(All(), fs, m) == Nt.Fun.named(fs, m) : Maybe<&2, Nt.Fun>}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      {==}

# LEMMA run
def run(n: Nat, c: Nt.Ins, +ls: P.Wds(), +s: Nt.State, +fs: P.Fs()) -> {Ck.Ins.run(All(), n, c, ls, s, fs) == Nt.Ins.run(n, c, ls, s, fs) : Nt.Res}:
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      by.word(Ck.State.exp(All(), s, e, ls), Nt.State.exp(s, e, ls), E(s, e, ls), w => Ck.Ins.run(All(), n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s, fs), +w => run(n0, d, Nt.Wds.snoc(ls, w), s, fs))
    case +n0 Nt.Ins.if{+o, +x, +y, +a, +b}:
      by.if(Ck.State.test(All(), s, o, x, y, ls), Nt.State.test(s, o, x, y, ls), Te(s, o, x, y, ls), _ => Ck.Ins.run(All(), n0, a, ls, s, fs), _ => Ck.Ins.run(All(), n0, b, ls, s, fs), _ => Nt.Ins.run(n0, a, ls, s, fs), _ => Nt.Ins.run(n0, b, ls, s, fs), run(n0, a, ls, s, fs), run(n0, b, ls, s, fs))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      by.words(Ck.State.exps(All(), s, es, ls), Nt.State.exps(s, es, ls), Es(s, es, ls), ws => Nt.Res.made(Ck.State.cell(All(), s, t, ws), w => s2 => Ck.Ins.run(All(), n0, d, Nt.Wds.snoc(ls, w), s2, fs)), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), +ws => by.made(Ck.State.cell(All(), s, t, ws), Nt.State.cell(s, t, ws), Ce(s, t, ws), w => s2 => Ck.Ins.run(All(), n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.store{+a, +i, +e, +d}:
      by.adr(Nt.Wd.plus(Ck.State.exp(All(), s, a, ls), i), Nt.Wd.plus(Nt.State.exp(s, a, ls), i), Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nat>, z => Nt.Wd.plus(z, i), Ck.State.exp(All(), s, a, ls), Nt.State.exp(s, a, ls), E(s, a, ls)), b => Nt.Res.word(Ck.State.exp(All(), s, e, ls), w => Nt.Res.state(Ck.State.store(All(), s, b, w), s2 => Ck.Ins.run(All(), n0, d, ls, s2, fs))), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(n0, d, ls, s2, fs))), +b => by.word(Ck.State.exp(All(), s, e, ls), Nt.State.exp(s, e, ls), E(s, e, ls), w => Nt.Res.state(Ck.State.store(All(), s, b, w), s2 => Ck.Ins.run(All(), n0, d, ls, s2, fs)), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(n0, d, ls, s2, fs)), +w => by.state(Ck.State.store(All(), s, b, w), Nt.State.store(s, b, w), St(s, b, w), s2 => Ck.Ins.run(All(), n0, d, ls, s2, fs), s2 => Nt.Ins.run(n0, d, ls, s2, fs), +s2 => run(n0, d, ls, s2, fs))))
    case +n0 Nt.Ins.set{+i, +e, +d}:
      by.word(Ck.State.exp(All(), s, e, ls), Nt.State.exp(s, e, ls), E(s, e, ls), w => Ck.Ins.run(All(), n0, d, ls, Nt.State.set(s, i, w), fs), w => Nt.Ins.run(n0, d, ls, Nt.State.set(s, i, w), fs), +w => run(n0, d, ls, Nt.State.set(s, i, w), fs))
    case +n0 Nt.Ins.put{+a, +x, +e, +d}:
      by.place(Nt.Wd.place(Ck.State.exp(All(), s, a, ls), Ck.State.exp(All(), s, x, ls)), Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), Pl(s, a, x, ls), q => Nt.Res.byte(Ck.State.exp(All(), s, e, ls), b => Nt.Res.state(Ck.State.put(All(), s, q, b), s2 => Ck.Ins.run(All(), n0, d, ls, s2, fs))), q => Nt.Res.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => Nt.Ins.run(n0, d, ls, s2, fs))), +q => by.byte(Ck.State.exp(All(), s, e, ls), Nt.State.exp(s, e, ls), E(s, e, ls), b => Nt.Res.state(Ck.State.put(All(), s, q, b), s2 => Ck.Ins.run(All(), n0, d, ls, s2, fs)), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => Nt.Ins.run(n0, d, ls, s2, fs)), +b => by.state(Ck.State.put(All(), s, q, b), Nt.State.put(s, q, b), Pu(s, q, b), s2 => Ck.Ins.run(All(), n0, d, ls, s2, fs), s2 => Nt.Ins.run(n0, d, ls, s2, fs), +s2 => run(n0, d, ls, s2, fs))))
    case +n0 Nt.Ins.grow{+e, +d}:
      by.num(Ck.State.exp(All(), s, e, ls), Nt.State.exp(s, e, ls), E(s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Ck.Ins.run(All(), n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), +k => by.made(Nt.State.grow(s, k), Nt.State.grow(s, k), {==}, w => s2 => Ck.Ins.run(All(), n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      by.num(Ck.State.exp(All(), s, e, ls), Nt.State.exp(s, e, ls), E(s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Ck.Ins.run(All(), n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), +k => by.made(Nt.State.flat.grow(s, k), Nt.State.flat.grow(s, k), {==}, w => s2 => Ck.Ins.run(All(), n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      by.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(All(), s, e, ls)), Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Wd>, z => Nt.Flat.get(Nt.State.flat(s), z), Ck.State.exp(All(), s, e, ls), Nt.State.exp(s, e, ls), E(s, e, ls)), w => Ck.Ins.run(All(), n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s, fs), +w => run(n0, d, Nt.Wds.snoc(ls, w), s, fs))
    case +n0 Nt.Ins.flat_set{+a, +e, +d}:
      by.word(Ck.State.exp(All(), s, e, ls), Nt.State.exp(s, e, ls), E(s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(All(), s, a, ls), w), s), s2 => Ck.Ins.run(All(), n0, d, ls, s2, fs)), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Nt.Ins.run(n0, d, ls, s2, fs)), +w => by.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(All(), s, a, ls), w), s), Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.State>, z => Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), z, w), s), Ck.State.exp(All(), s, a, ls), Nt.State.exp(s, a, ls), E(s, a, ls)), s2 => Ck.Ins.run(All(), n0, d, ls, s2, fs), s2 => Nt.Ins.run(n0, d, ls, s2, fs), +s2 => run(n0, d, ls, s2, fs)))
    case 0n Nt.Ins.call{+f, +es, +d}:
      {==}
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      by.words(Ck.State.exps(All(), s, es, ls), Nt.State.exps(s, es, ls), Es(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Ck.Ins.run(All(), p, b, ws, s, fs), w => s2 => Ck.Ins.run(All(), 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => by.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), {==}, b => Nt.Res.then(Ck.Ins.run(All(), p, b, ws, s, fs), w => s2 => Ck.Ins.run(All(), 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), +b => by.then(Ck.Ins.run(All(), p, b, ws, s, fs), Nt.Ins.run(p, b, ws, s, fs), run(p, b, ws, s, fs), w => s2 => Ck.Ins.run(All(), 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      by.fix(Ck.State.test(All(), s, o, x, y, ls), Nt.State.test(s, o, x, y, ls), Te(s, o, x, y, ls), Ck.State.exp(All(), s, a, ls), Nt.State.exp(s, a, ls), E(s, a, ls), w => Ck.Ins.run(All(), 0n, d, Nt.Wds.snoc(ls, w), s, fs), _ => Nt.Res.more{}, w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), _ => Nt.Res.more{}, +w => run(0n, d, Nt.Wds.snoc(ls, w), s, fs), {==})
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      by.fix(Ck.State.test(All(), s, o, x, y, ls), Nt.State.test(s, o, x, y, ls), Te(s, o, x, y, ls), Ck.State.exp(All(), s, a, ls), Nt.State.exp(s, a, ls), E(s, a, ls), w => Ck.Ins.run(All(), 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), _ => Nt.Res.words(Ck.State.exps(All(), s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(All(), p, b, ws, s, fs), w => s2 => Ck.Ins.run(All(), 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), _ => Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), +w => run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), by.words(Ck.State.exps(All(), s, es, ls), Nt.State.exps(s, es, ls), Es(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(All(), p, b, ws, s, fs), w => s2 => Ck.Ins.run(All(), 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => by.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), {==}, b => Nt.Res.need(Ck.Ins.run(All(), p, b, ws, s, fs), w => s2 => Ck.Ins.run(All(), 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), +b => by.need(Ck.Ins.run(All(), p, b, ws, s, fs), Nt.Ins.run(p, b, ws, s, fs), run(p, b, ws, s, fs), w => s2 => Ck.Ins.run(All(), 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), +w => +s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))))
    case 0n Nt.Ins.jump{+f, +es}:
      {==}
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      by.words(Ck.State.exps(All(), s, es, ls), Nt.State.exps(s, es, ls), Es(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), b => Ck.Ins.run(All(), p, b, ws, s, fs)), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, s, fs)), +ws => by.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), {==}, b => Ck.Ins.run(All(), p, b, ws, s, fs), b => Nt.Ins.run(p, b, ws, s, fs), +b => run(p, b, ws, s, fs)))
    case 0n Nt.Ins.goto{+i, +es}:
      {==}
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      by.words(Ck.State.exps(All(), s, es, ls), Nt.State.exps(s, es, ls), Es(s, es, ls), +ws => Nt.Res.word(Ck.State.exp(All(), s, i, ls), +x => Nt.Res.goto(Ck.Plain.named(All(), fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(All(), p, b, ws, s, fs))), +ws => Nt.Res.word(Nt.State.exp(s, i, ls), +x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, s, fs))), +ws => by.word(Ck.State.exp(All(), s, i, ls), Nt.State.exp(s, i, ls), E(s, i, ls), +x => Nt.Res.goto(Ck.Plain.named(All(), fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(All(), p, b, ws, s, fs)), +x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, s, fs)), +x => (%named.all(fs, Nt.Wd.fn(x)) : {Nt.Res.goto(Ck.Plain.named(All(), fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(All(), p, b, ws, s, fs)) == Nt.Res.goto(_, List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, s, fs)) : Nt.Res}; same.goto(Ck.Plain.named(All(), fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(All(), p, b, ws, s, fs), b => Nt.Ins.run(p, b, ws, s, fs), +b => run(p, b, ws, s, fs)))))
    case 0n Nt.Ins.ret{+e}:
      by.word(Ck.State.exp(All(), s, e, ls), Nt.State.exp(s, e, ls), E(s, e, ls), w => Nt.Res.ret{w, s}, w => Nt.Res.ret{w, s}, +w => {==})
    case 0n Nt.Ins.trap{}:
      {==}
    case 1n+_ Nt.Ins.ret{+e}:
      by.word(Ck.State.exp(All(), s, e, ls), Nt.State.exp(s, e, ls), E(s, e, ls), w => Nt.Res.ret{w, s}, w => Nt.Res.ret{w, s}, +w => {==})
    case 1n+_ Nt.Ins.trap{}:
      {==}

# LEMMA passes
def passes(n: Nat, c: Nt.Ins, +ls: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop, h: P.Passes(n, c, ls, s, fs, g)) -> Pc.Passes(All(), n, c, ls, s, fs, g):
  match n c h:
    case +n0 Nt.Ins.let{+e, +d} h0:
      to.word(Nt.State.exp(s, e, ls), Ck.State.exp(All(), s, e, ls), E(s, e, ls), w => P.Passes(n0, d, Nt.Wds.snoc(ls, w), s, fs, g), w => Pc.Passes(All(), n0, d, Nt.Wds.snoc(ls, w), s, fs, g), h0, +w => h0 => passes(n0, d, Nt.Wds.snoc(ls, w), s, fs, g, h0))
    case +n0 Nt.Ins.if{+o, +x, +y, +a, +b} h0:
      to.if(Nt.State.test(s, o, x, y, ls), Ck.State.test(All(), s, o, x, y, ls), Te(s, o, x, y, ls), _ => P.Passes(n0, a, ls, s, fs, g), _ => P.Passes(n0, b, ls, s, fs, g), _ => Pc.Passes(All(), n0, a, ls, s, fs, g), _ => Pc.Passes(All(), n0, b, ls, s, fs, g), h0, h0 => passes(n0, a, ls, s, fs, g, h0), h0 => passes(n0, b, ls, s, fs, g, h0))
    case +n0 Nt.Ins.cell{+t, +es, +d} h0:
      to.words(Nt.State.exps(s, es, ls), Ck.State.exps(All(), s, es, ls), Es(s, es, ls), ws => P.In.made(Nt.State.cell(s, t, ws), w => s2 => P.Passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), ws => P.In.made(Ck.State.cell(All(), s, t, ws), w => s2 => Pc.Passes(All(), n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), h0, +ws => h0 => to.made(Nt.State.cell(s, t, ws), Ck.State.cell(All(), s, t, ws), Ce(s, t, ws), w => s2 => P.Passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), w => s2 => Pc.Passes(All(), n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), h0, +w => +s2 => h0 => passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g, h0)))
    case +n0 Nt.Ins.store{+a, +i, +e, +d} h0:
      to.adr(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), Nt.Wd.plus(Ck.State.exp(All(), s, a, ls), i), Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nat>, z => Nt.Wd.plus(z, i), Ck.State.exp(All(), s, a, ls), Nt.State.exp(s, a, ls), E(s, a, ls)), b => P.In.word(Nt.State.exp(s, e, ls), w => P.In.state(Nt.State.store(s, b, w), s2 => P.Passes(n0, d, ls, s2, fs, g))), b => P.In.word(Ck.State.exp(All(), s, e, ls), w => P.In.state(Ck.State.store(All(), s, b, w), s2 => Pc.Passes(All(), n0, d, ls, s2, fs, g))), h0, +b => h0 => to.word(Nt.State.exp(s, e, ls), Ck.State.exp(All(), s, e, ls), E(s, e, ls), w => P.In.state(Nt.State.store(s, b, w), s2 => P.Passes(n0, d, ls, s2, fs, g)), w => P.In.state(Ck.State.store(All(), s, b, w), s2 => Pc.Passes(All(), n0, d, ls, s2, fs, g)), h0, +w => h0 => to.state(Nt.State.store(s, b, w), Ck.State.store(All(), s, b, w), St(s, b, w), s2 => P.Passes(n0, d, ls, s2, fs, g), s2 => Pc.Passes(All(), n0, d, ls, s2, fs, g), h0, +s2 => h0 => passes(n0, d, ls, s2, fs, g, h0))))
    case +n0 Nt.Ins.set{+i, +e, +d} h0:
      to.word(Nt.State.exp(s, e, ls), Ck.State.exp(All(), s, e, ls), E(s, e, ls), w => P.Passes(n0, d, ls, Nt.State.set(s, i, w), fs, g), w => Pc.Passes(All(), n0, d, ls, Nt.State.set(s, i, w), fs, g), h0, +w => h0 => passes(n0, d, ls, Nt.State.set(s, i, w), fs, g, h0))
    case +n0 Nt.Ins.put{+a, +x, +e, +d} h0:
      to.place(Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), Nt.Wd.place(Ck.State.exp(All(), s, a, ls), Ck.State.exp(All(), s, x, ls)), Pl(s, a, x, ls), q => P.In.byte(Nt.State.exp(s, e, ls), b => P.In.state(Nt.State.put(s, q, b), s2 => P.Passes(n0, d, ls, s2, fs, g))), q => P.In.byte(Ck.State.exp(All(), s, e, ls), b => P.In.state(Ck.State.put(All(), s, q, b), s2 => Pc.Passes(All(), n0, d, ls, s2, fs, g))), h0, +q => h0 => to.byte(Nt.State.exp(s, e, ls), Ck.State.exp(All(), s, e, ls), E(s, e, ls), b => P.In.state(Nt.State.put(s, q, b), s2 => P.Passes(n0, d, ls, s2, fs, g)), b => P.In.state(Ck.State.put(All(), s, q, b), s2 => Pc.Passes(All(), n0, d, ls, s2, fs, g)), h0, +b => h0 => to.state(Nt.State.put(s, q, b), Ck.State.put(All(), s, q, b), Pu(s, q, b), s2 => P.Passes(n0, d, ls, s2, fs, g), s2 => Pc.Passes(All(), n0, d, ls, s2, fs, g), h0, +s2 => h0 => passes(n0, d, ls, s2, fs, g, h0))))
    case +n0 Nt.Ins.grow{+e, +d} h0:
      to.num(Nt.State.exp(s, e, ls), Ck.State.exp(All(), s, e, ls), E(s, e, ls), k => P.In.made(Nt.State.grow(s, k), w => s2 => P.Passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), k => P.In.made(Nt.State.grow(s, k), w => s2 => Pc.Passes(All(), n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), h0, +k => h0 => to.made(Nt.State.grow(s, k), Nt.State.grow(s, k), {==}, w => s2 => P.Passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), w => s2 => Pc.Passes(All(), n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), h0, +w => +s2 => h0 => passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g, h0)))
    case +n0 Nt.Ins.flat_grow{+e, +d} h0:
      to.num(Nt.State.exp(s, e, ls), Ck.State.exp(All(), s, e, ls), E(s, e, ls), k => P.In.made(Nt.State.flat.grow(s, k), w => s2 => P.Passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), k => P.In.made(Nt.State.flat.grow(s, k), w => s2 => Pc.Passes(All(), n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), h0, +k => h0 => to.made(Nt.State.flat.grow(s, k), Nt.State.flat.grow(s, k), {==}, w => s2 => P.Passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), w => s2 => Pc.Passes(All(), n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), h0, +w => +s2 => h0 => passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g, h0)))
    case +n0 Nt.Ins.flat_get{+e, +d} h0:
      to.word(Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(All(), s, e, ls)), Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Wd>, z => Nt.Flat.get(Nt.State.flat(s), z), Ck.State.exp(All(), s, e, ls), Nt.State.exp(s, e, ls), E(s, e, ls)), w => P.Passes(n0, d, Nt.Wds.snoc(ls, w), s, fs, g), w => Pc.Passes(All(), n0, d, Nt.Wds.snoc(ls, w), s, fs, g), h0, +w => h0 => passes(n0, d, Nt.Wds.snoc(ls, w), s, fs, g, h0))
    case +n0 Nt.Ins.flat_set{+a, +e, +d} h0:
      to.word(Nt.State.exp(s, e, ls), Ck.State.exp(All(), s, e, ls), E(s, e, ls), w => P.In.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => P.Passes(n0, d, ls, s2, fs, g)), w => P.In.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(All(), s, a, ls), w), s), s2 => Pc.Passes(All(), n0, d, ls, s2, fs, g)), h0, +w => h0 => to.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(All(), s, a, ls), w), s), Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.State>, z => Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), z, w), s), Ck.State.exp(All(), s, a, ls), Nt.State.exp(s, a, ls), E(s, a, ls)), s2 => P.Passes(n0, d, ls, s2, fs, g), s2 => Pc.Passes(All(), n0, d, ls, s2, fs, g), h0, +s2 => h0 => passes(n0, d, ls, s2, fs, g, h0)))
    case 0n Nt.Ins.call{+f, +es, +d} h0:
      h0
    case 1n+(+p) Nt.Ins.call{+f, +es, +d} h0:
      to.words(Nt.State.exps(s, es, ls), Ck.State.exps(All(), s, es, ls), Es(s, es, ls), +ws => P.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => P.In.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))), +ws => P.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => P.In.then(Ck.Ins.run(All(), p, b, ws, s, fs), w => s2 => Pc.Passes(All(), 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))), h0, +ws => h0 => to.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), {==}, b => P.In.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), b => P.In.then(Ck.Ins.run(All(), p, b, ws, s, fs), w => s2 => Pc.Passes(All(), 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), h0, +b => h0 => to.then(Nt.Ins.run(p, b, ws, s, fs), Ck.Ins.run(All(), p, b, ws, s, fs), run(p, b, ws, s, fs), w => s2 => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), w => s2 => Pc.Passes(All(), 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), h0, +w => +s2 => h0 => passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g, h0))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d} h0:
      to.fix(Nt.State.test(s, o, x, y, ls), Ck.State.test(All(), s, o, x, y, ls), Te(s, o, x, y, ls), Nt.State.exp(s, a, ls), Ck.State.exp(All(), s, a, ls), E(s, a, ls), w => P.Passes(0n, d, Nt.Wds.snoc(ls, w), s, fs, g), _ => Empty, w => Pc.Passes(All(), 0n, d, Nt.Wds.snoc(ls, w), s, fs, g), _ => Empty, h0, +w => h0 => passes(0n, d, Nt.Wds.snoc(ls, w), s, fs, g, h0), h0 => h0)
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d} h0:
      to.fix(Nt.State.test(s, o, x, y, ls), Ck.State.test(All(), s, o, x, y, ls), Te(s, o, x, y, ls), Nt.State.exp(s, a, ls), Ck.State.exp(All(), s, a, ls), E(s, a, ls), w => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g), _ => P.In.words(Nt.State.exps(s, es, ls), +ws => P.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => P.In.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)))), w => Pc.Passes(All(), 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g), _ => P.In.words(Ck.State.exps(All(), s, es, ls), +ws => P.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => P.In.need(Ck.Ins.run(All(), p, b, ws, s, fs), w => s2 => Pc.Passes(All(), 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)))), h0, +w => h0 => passes(1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g, h0), h0 => to.words(Nt.State.exps(s, es, ls), Ck.State.exps(All(), s, es, ls), Es(s, es, ls), +ws => P.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => P.In.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))), +ws => P.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => P.In.need(Ck.Ins.run(All(), p, b, ws, s, fs), w => s2 => Pc.Passes(All(), 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))), h0, +ws => h0 => to.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), {==}, b => P.In.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), b => P.In.need(Ck.Ins.run(All(), p, b, ws, s, fs), w => s2 => Pc.Passes(All(), 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), h0, +b => h0 => to.need(Nt.Ins.run(p, b, ws, s, fs), Ck.Ins.run(All(), p, b, ws, s, fs), run(p, b, ws, s, fs), w => s2 => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), w => s2 => Pc.Passes(All(), 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), h0, +w => +s2 => h0 => passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g, h0)))))
    case 0n Nt.Ins.jump{+f, +es} h0:
      h0
    case 1n+(+p) Nt.Ins.jump{+f, +es} h0:
      to.words(Nt.State.exps(s, es, ls), Ck.State.exps(All(), s, es, ls), Es(s, es, ls), +ws => P.Enter(p, f, ws, s, fs, g, b => P.Passes(p, b, ws, s, fs, g)), +ws => P.Enter(p, f, ws, s, fs, g, b => Pc.Passes(All(), p, b, ws, s, fs, g)), h0, +ws => h0 => to.enter(p, f, ws, s, fs, g, b => P.Passes(p, b, ws, s, fs, g), b => Pc.Passes(All(), p, b, ws, s, fs, g), h0, +b => h0 => passes(p, b, ws, s, fs, g, h0)))
    case 0n Nt.Ins.goto{+i, +es} h0:
      h0
    case 1n+(+p) Nt.Ins.goto{+i, +es} h0:
      to.words(Nt.State.exps(s, es, ls), Ck.State.exps(All(), s, es, ls), Es(s, es, ls), +ws => P.In.word(Nt.State.exp(s, i, ls), x => Sigma<&2, &2, Nt.Fn, f => P.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, P.Enter(p, f, ws, s, fs, g, b => P.Passes(p, b, ws, s, fs, g)))>), +ws => P.In.word(Ck.State.exp(All(), s, i, ls), x => Sigma<&2, &2, Nt.Fn, f => P.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, P.Enter(p, f, ws, s, fs, g, b => Pc.Passes(All(), p, b, ws, s, fs, g)))>), h0, +ws => h0 => to.word(Nt.State.exp(s, i, ls), Ck.State.exp(All(), s, i, ls), E(s, i, ls), x => Sigma<&2, &2, Nt.Fn, f => P.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, P.Enter(p, f, ws, s, fs, g, b => P.Passes(p, b, ws, s, fs, g)))>, x => Sigma<&2, &2, Nt.Fn, f => P.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, P.Enter(p, f, ws, s, fs, g, b => Pc.Passes(All(), p, b, ws, s, fs, g)))>, h0, +x => \{Tuple: +f => \{Tuple: e => h0 => (f, (e, to.enter(p, f, ws, s, fs, g, b => P.Passes(p, b, ws, s, fs, g), b => Pc.Passes(All(), p, b, ws, s, fs, g), h0, +b => h0 => passes(p, b, ws, s, fs, g, h0)))); \{}}; \{}}))
    case 0n Nt.Ins.ret{+e} h0:
      h0
    case 0n Nt.Ins.trap{} h0:
      h0
    case 1n+_ Nt.Ins.ret{+e} h0:
      h0
    case 1n+_ Nt.Ins.trap{} h0:
      h0
