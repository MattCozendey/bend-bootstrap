# A passage that keeps a rule is a plain one
# ==========================================
#
# FACT plain: when a run that keeps the rule q (./checked_passes.bend) goes on with the function of g, so does the run of ../impl.bend. Made by handover/inside/checked_pass.py

import Base
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as Nt
import ./passes.bend as P
import ./checked.bend as Ck
import ./checked_same.bend as Cs
import ./checked_passes.bend as Pc

def is_ret(r: Nt.Res) -> Bool:
  match r:
    case Nt.Res.ret{_, _}:
      True{}
    case _:
      False{}

def word.same(x: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Data, -g: Nt.Wd -> Data, h: P.In.word(x, f), next: @+a: Nt.Wd -> f(a) -> g(a)) -> P.In.word(x, g):
  match x:
    case Some{+a}:
      next(a)(h)
    case None{}:
      h

def word(+x: Maybe<&2, Nt.Wd>, -y: Maybe<&2, Nt.Wd>, u: Cs.Un(Nt.Wd, x, y), -f: Nt.Wd -> Data, -g: Nt.Wd -> Data, h: P.In.word(x, f), next: @+a: Nt.Wd -> f(a) -> g(a)) -> P.In.word(y, g):
  match u:
    case Inl{e}:
      Empty.absurd(P.In.word(y, g), (%e : P.In.word(_, f); h))
    case Inr{e}:
      %e : P.In.word(_, g)
      word.same(x, f, g, h, next)

def words.same(x: Maybe<&2, List<&2, Nt.Wd>>, -f: List<&2, Nt.Wd> -> Data, -g: List<&2, Nt.Wd> -> Data, h: P.In.words(x, f), next: @+a: List<&2, Nt.Wd> -> f(a) -> g(a)) -> P.In.words(x, g):
  match x:
    case Some{+a}:
      next(a)(h)
    case None{}:
      h

def words(+x: Maybe<&2, List<&2, Nt.Wd>>, -y: Maybe<&2, List<&2, Nt.Wd>>, u: Cs.Un(List<&2, Nt.Wd>, x, y), -f: List<&2, Nt.Wd> -> Data, -g: List<&2, Nt.Wd> -> Data, h: P.In.words(x, f), next: @+a: List<&2, Nt.Wd> -> f(a) -> g(a)) -> P.In.words(y, g):
  match u:
    case Inl{e}:
      Empty.absurd(P.In.words(y, g), (%e : P.In.words(_, f); h))
    case Inr{e}:
      %e : P.In.words(_, g)
      words.same(x, f, g, h, next)

def state.same(x: Maybe<&2, Nt.State>, -f: Nt.State -> Data, -g: Nt.State -> Data, h: P.In.state(x, f), next: @+a: Nt.State -> f(a) -> g(a)) -> P.In.state(x, g):
  match x:
    case Some{+a}:
      next(a)(h)
    case None{}:
      h

def state(+x: Maybe<&2, Nt.State>, -y: Maybe<&2, Nt.State>, u: Cs.Un(Nt.State, x, y), -f: Nt.State -> Data, -g: Nt.State -> Data, h: P.In.state(x, f), next: @+a: Nt.State -> f(a) -> g(a)) -> P.In.state(y, g):
  match u:
    case Inl{e}:
      Empty.absurd(P.In.state(y, g), (%e : P.In.state(_, f); h))
    case Inr{e}:
      %e : P.In.state(_, g)
      state.same(x, f, g, h, next)

def place.same(x: Maybe<&2, Nt.Place>, -f: Nt.Place -> Data, -g: Nt.Place -> Data, h: P.In.place(x, f), next: @+a: Nt.Place -> f(a) -> g(a)) -> P.In.place(x, g):
  match x:
    case Some{+a}:
      next(a)(h)
    case None{}:
      h

def place(+x: Maybe<&2, Nt.Place>, -y: Maybe<&2, Nt.Place>, u: Cs.Un(Nt.Place, x, y), -f: Nt.Place -> Data, -g: Nt.Place -> Data, h: P.In.place(x, f), next: @+a: Nt.Place -> f(a) -> g(a)) -> P.In.place(y, g):
  match u:
    case Inl{e}:
      Empty.absurd(P.In.place(y, g), (%e : P.In.place(_, f); h))
    case Inr{e}:
      %e : P.In.place(_, g)
      place.same(x, f, g, h, next)

def adr.same(x: Maybe<&2, Nat>, -f: Nat -> Data, -g: Nat -> Data, h: P.In.adr(x, f), next: @+a: Nat -> f(a) -> g(a)) -> P.In.adr(x, g):
  match x:
    case Some{+a}:
      next(a)(h)
    case None{}:
      h

def adr(+x: Maybe<&2, Nat>, -y: Maybe<&2, Nat>, u: Cs.Un(Nat, x, y), -f: Nat -> Data, -g: Nat -> Data, h: P.In.adr(x, f), next: @+a: Nat -> f(a) -> g(a)) -> P.In.adr(y, g):
  match u:
    case Inl{e}:
      Empty.absurd(P.In.adr(y, g), (%e : P.In.adr(_, f); h))
    case Inr{e}:
      %e : P.In.adr(_, g)
      adr.same(x, f, g, h, next)

def code.same(x: Maybe<&2, Nt.Ins>, -f: Nt.Ins -> Data, -g: Nt.Ins -> Data, h: P.In.code(x, f), next: @+a: Nt.Ins -> f(a) -> g(a)) -> P.In.code(x, g):
  match x:
    case Some{+a}:
      next(a)(h)
    case None{}:
      h

def code(+x: Maybe<&2, Nt.Ins>, -y: Maybe<&2, Nt.Ins>, u: Cs.Un(Nt.Ins, x, y), -f: Nt.Ins -> Data, -g: Nt.Ins -> Data, h: P.In.code(x, f), next: @+a: Nt.Ins -> f(a) -> g(a)) -> P.In.code(y, g):
  match u:
    case Inl{e}:
      Empty.absurd(P.In.code(y, g), (%e : P.In.code(_, f); h))
    case Inr{e}:
      %e : P.In.code(_, g)
      code.same(x, f, g, h, next)

def byte(+x: Maybe<&2, Nt.Wd>, -y: Maybe<&2, Nt.Wd>, u: Cs.Un(Nt.Wd, x, y), -f: Word(8n) -> Data, -g: Word(8n) -> Data, h: P.In.byte(x, f), next: @+a: Word(8n) -> f(a) -> g(a)) -> P.In.byte(y, g):
  match u h:
    case Inl{e} Tuple{+b, Tuple{+a, i}}:
      K.none.some(Nt.Wd, P.In.byte(y, g), Nt.Wd.word{8n, b}, Equal.trans(Maybe<&2, Nt.Wd>, None{}, x, Some{Nt.Wd.word{8n, b}}, Equal.sym(Maybe<&2, Nt.Wd>, x, None{}, e), a))
    case Inr{e} Tuple{+b, Tuple{+a, i}}:
      (b, ((%e : {_ == Some{Nt.Wd.word{8n, b}} : Maybe<&2, Nt.Wd>}; a), next(b)(i)))

def num(+x: Maybe<&2, Nt.Wd>, -y: Maybe<&2, Nt.Wd>, u: Cs.Un(Nt.Wd, x, y), -f: Nat -> Data, -g: Nat -> Data, h: P.In.num(x, f), next: @+a: Nat -> f(a) -> g(a)) -> P.In.num(y, g):
  match u h:
    case Inl{e} Tuple{+b, Tuple{+a, i}}:
      K.none.some(Nt.Wd, P.In.num(y, g), Nt.Wd.num{b}, Equal.trans(Maybe<&2, Nt.Wd>, None{}, x, Some{Nt.Wd.num{b}}, Equal.sym(Maybe<&2, Nt.Wd>, x, None{}, e), a))
    case Inr{e} Tuple{+b, Tuple{+a, i}}:
      (b, ((%e : {_ == Some{Nt.Wd.num{b}} : Maybe<&2, Nt.Wd>}; a), next(b)(i)))

def made.same(r: Nt.Made, -f: Nt.Wd -> Nt.State -> Data, -g: Nt.Wd -> Nt.State -> Data, h: P.In.made(r, f), next: @+a: Nt.Wd -> @+b: Nt.State -> f(a)(b) -> g(a)(b)) -> P.In.made(r, g):
  match r:
    case Nt.Made{+a, +b}:
      next(a)(b)(h)
    case Nt.Made.wrong{}:
      h

def made(+r: Nt.Made, -p: Nt.Made, u: Cs.Mub(r, p), -f: Nt.Wd -> Nt.State -> Data, -g: Nt.Wd -> Nt.State -> Data, h: P.In.made(r, f), next: @+a: Nt.Wd -> @+b: Nt.State -> f(a)(b) -> g(a)(b)) -> P.In.made(p, g):
  match u:
    case Inl{e}:
      Empty.absurd(P.In.made(p, g), (%e : P.In.made(_, f); h))
    case Inr{e}:
      %e : P.In.made(_, g)
      made.same(r, f, g, h, next)

def then.same(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Data, -g: Nt.Wd -> Nt.State -> Data, h: P.In.then(r, f), next: @+a: Nt.Wd -> @+b: Nt.State -> f(a)(b) -> g(a)(b)) -> P.In.then(r, g):
  match r:
    case Nt.Res.ret{+a, +b}:
      next(a)(b)(h)
    case Nt.Res.trap{}:
      h
    case Nt.Res.wrong{}:
      h
    case Nt.Res.more{}:
      h

def then.bad(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Data, e: {Cs.Bad(r) == True{} : Bool}, h: P.In.then(r, f)) -> Empty:
  match r:
    case Nt.Res.ret{+w, +s}:
      K.ff(Empty, e)
    case Nt.Res.trap{}:
      h
    case Nt.Res.wrong{}:
      h
    case Nt.Res.more{}:
      h

def then(+r: Nt.Res, -p: Nt.Res, u: Cs.Sub(r, p), -f: Nt.Wd -> Nt.State -> Data, -g: Nt.Wd -> Nt.State -> Data, h: P.In.then(r, f), next: @+a: Nt.Wd -> @+b: Nt.State -> f(a)(b) -> g(a)(b)) -> P.In.then(p, g):
  match u:
    case Inl{e}:
      Empty.absurd(P.In.then(p, g), then.bad(r, f, e, h))
    case Inr{e}:
      %e : P.In.then(_, g)
      then.same(r, f, g, h, next)

def need(+r: Nt.Res, -p: Nt.Res, u: Cs.Sub(r, p), -f: Nt.Wd -> Nt.State -> Data, -g: Nt.Wd -> Nt.State -> Data, h: P.In.need(r, f), next: @+a: Nt.Wd -> @+b: Nt.State -> f(a)(b) -> g(a)(b)) -> P.In.need(p, g):
  match u h:
    case Inl{e} Tuple{+w, Tuple{+s, Tuple{+a, Tuple{+b, i}}}}:
      K.ff(P.In.need(p, g), (%a : {Cs.Bad(_) == True{} : Bool}; e))
    case Inr{e} Tuple{+w, Tuple{+s, Tuple{+a, Tuple{+b, i}}}}:
      (w, (s, ((%e : {_ == Nt.Res.ret{w, s} : Nt.Res}; a), (b, next(w)(s)(i)))))

def if.same(x: Maybe<&2, Bool>, -f: Unit -> Data, -g: Unit -> Data, -f2: Unit -> Data, -g2: Unit -> Data, h: P.In.if(x, f, g), yes: f(Unit{}) -> f2(Unit{}), no: g(Unit{}) -> g2(Unit{})) -> P.In.if(x, f2, g2):
  match x:
    case Some{True{}}:
      yes(h)
    case Some{False{}}:
      no(h)
    case None{}:
      h

def if(+x: Maybe<&2, Bool>, -y: Maybe<&2, Bool>, u: Cs.Un(Bool, x, y), -f: Unit -> Data, -g: Unit -> Data, -f2: Unit -> Data, -g2: Unit -> Data, h: P.In.if(x, f, g), yes: f(Unit{}) -> f2(Unit{}), no: g(Unit{}) -> g2(Unit{})) -> P.In.if(y, f2, g2):
  match u:
    case Inl{e}:
      Empty.absurd(P.In.if(y, f2, g2), (%e : P.In.if(_, f, g); h))
    case Inr{e}:
      %e : P.In.if(_, f2, g2)
      if.same(x, f, g, f2, g2, h, yes, no)

def fix.same(x: Maybe<&2, Bool>, +w: Maybe<&2, Nt.Wd>, -v: Maybe<&2, Nt.Wd>, u: Cs.Un(Nt.Wd, w, v), -f: Nt.Wd -> Data, -g: Unit -> Data, -f2: Nt.Wd -> Data, -g2: Unit -> Data, h: P.In.fix(x, w, f, g), yes: @+a: Nt.Wd -> f(a) -> f2(a), no: g(Unit{}) -> g2(Unit{})) -> P.In.fix(x, v, f2, g2):
  match x:
    case Some{True{}}:
      word(w, v, u, f, f2, h, yes)
    case Some{False{}}:
      no(h)
    case None{}:
      h

def fix(+x: Maybe<&2, Bool>, -y: Maybe<&2, Bool>, t: Cs.Un(Bool, x, y), +w: Maybe<&2, Nt.Wd>, -v: Maybe<&2, Nt.Wd>, u: Cs.Un(Nt.Wd, w, v), -f: Nt.Wd -> Data, -g: Unit -> Data, -f2: Nt.Wd -> Data, -g2: Unit -> Data, h: P.In.fix(x, w, f, g), yes: @+a: Nt.Wd -> f(a) -> f2(a), no: g(Unit{}) -> g2(Unit{})) -> P.In.fix(y, v, f2, g2):
  match t:
    case Inl{e}:
      Empty.absurd(P.In.fix(y, v, f2, g2), (%e : P.In.fix(_, w, f, g); h))
    case Inr{e}:
      %e : P.In.fix(_, v, f2, g2)
      fix.same(x, w, v, u, f, g, f2, g2, h, yes, no)

# a function that is found by a run that keeps a rule
def code.up(+x: Maybe<&2, Nt.Ins>, -y: Maybe<&2, Nt.Ins>, u: Cs.Un(Nt.Ins, x, y), +c: Nt.Ins, h: {x == Some{c} : Maybe<&2, Nt.Ins>}) -> {y == Some{c} : Maybe<&2, Nt.Ins>}:
  match u:
    case Inl{e}:
      K.none.some(Nt.Ins, {y == Some{c} : Maybe<&2, Nt.Ins>}, c, Equal.trans(Maybe<&2, Nt.Ins>, None{}, x, Some{c}, Equal.sym(Maybe<&2, Nt.Ins>, x, None{}, e), h))
    case Inr{e}:
      %e : {_ == Some{c} : Maybe<&2, Nt.Ins>}
      h

def enter(+q: Ck.Rule, +p: Nat, +f: Nt.Fn, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop, -A: Nt.Ins -> Data, -B: Nt.Ins -> Data, h: Pc.Enter(q, p, f, ws, s, fs, g, A), next: @+c: Nt.Ins -> A(c) -> B(c)) -> P.Enter(p, f, ws, s, fs, g, B):
  match h:
    case Tuple{+c, Tuple{e, Tuple{True{}, i}}}:
      (c, (code.up(Nt.Fun.code(Ck.Plain.find(q, fs, f), List.length(&2, Nt.Wd, ws)), Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), Cs.s.code(q, fs, f, List.length(&2, Nt.Wd, ws)), c, e), (True{}, i)))
    case Tuple{+c, Tuple{e, Tuple{False{}, i}}}:
      (c, (code.up(Nt.Fun.code(Ck.Plain.find(q, fs, f), List.length(&2, Nt.Wd, ws)), Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), Cs.s.code(q, fs, f, List.length(&2, Nt.Wd, ws)), c, e), (False{}, next(c)(i))))

def named(+q: Ck.Rule, x: Maybe<&2, Nt.Fn>, +p: Nat, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop, -A: Nt.Ins -> Data, -B: Nt.Ins -> Data, h: Sigma<&2, &2, Nt.Fn, f => P.And({x == Some{f} : Maybe<&2, Nt.Fn>}, Pc.Enter(q, p, f, ws, s, fs, g, A))>, next: @+c: Nt.Ins -> A(c) -> B(c)) -> Sigma<&2, &2, Nt.Fn, f => P.And({x == Some{f} : Maybe<&2, Nt.Fn>}, P.Enter(p, f, ws, s, fs, g, B))>:
  (+f, (e, i)) = h
  (f, (e, enter(q, p, f, ws, s, fs, g, A, B, i, next)))

# FACT
def plain(+q: Ck.Rule, n: Nat, c: Nt.Ins, +ls: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop, h: Pc.Passes(q, n, c, ls, s, fs, g)) -> P.Passes(n, c, ls, s, fs, g):
  match n c:
    case 0n Nt.Ins.let{+e, +d}:
      word(Ck.State.exp(q, s, e, ls), Nt.State.exp(s, e, ls), Cs.s.exp(q, s, e, ls), w => Pc.Passes(q, 0n, d, Nt.Wds.snoc(ls, w), s, fs, g), w => P.Passes(0n, d, Nt.Wds.snoc(ls, w), s, fs, g), h, +w => h => plain(q, 0n, d, Nt.Wds.snoc(ls, w), s, fs, g, h))
    case 0n Nt.Ins.if{+t, +x, +y, +h1, +h2}:
      if(Ck.State.test(q, s, t, x, y, ls), Nt.State.test(s, t, x, y, ls), Cs.s.test(q, s, t, x, y, ls), z => Pc.Passes(q, 0n, h1, ls, s, fs, g), z => Pc.Passes(q, 0n, h2, ls, s, fs, g), z => P.Passes(0n, h1, ls, s, fs, g), z => P.Passes(0n, h2, ls, s, fs, g), h, h => plain(q, 0n, h1, ls, s, fs, g, h), h => plain(q, 0n, h2, ls, s, fs, g, h))
    case 0n Nt.Ins.cell{+t, +es, +d}:
      words(Ck.State.exps(q, s, es, ls), Nt.State.exps(s, es, ls), Cs.s.exps(q, s, es, ls), ws => P.In.made(Ck.State.cell(q, s, t, ws), w => s2 => Pc.Passes(q, 0n, d, Nt.Wds.snoc(ls, w), s2, fs, g)), ws => P.In.made(Nt.State.cell(s, t, ws), w => s2 => P.Passes(0n, d, Nt.Wds.snoc(ls, w), s2, fs, g)), h, +ws => h => made(Ck.State.cell(q, s, t, ws), Nt.State.cell(s, t, ws), Cs.s.cell(q, s, t, ws), w => s2 => Pc.Passes(q, 0n, d, Nt.Wds.snoc(ls, w), s2, fs, g), w => s2 => P.Passes(0n, d, Nt.Wds.snoc(ls, w), s2, fs, g), h, +w => +s2 => h => plain(q, 0n, d, Nt.Wds.snoc(ls, w), s2, fs, g, h)))
    case 0n Nt.Ins.store{+a, +i, +e, +d}:
      adr(Nt.Wd.plus(Ck.State.exp(q, s, a, ls), i), Nt.Wd.plus(Nt.State.exp(s, a, ls), i), Cs.s.adr(q, s, a, ls, i), b => P.In.word(Ck.State.exp(q, s, e, ls), w => P.In.state(Ck.State.store(q, s, b, w), s2 => Pc.Passes(q, 0n, d, ls, s2, fs, g))), b => P.In.word(Nt.State.exp(s, e, ls), w => P.In.state(Nt.State.store(s, b, w), s2 => P.Passes(0n, d, ls, s2, fs, g))), h, +b => h => word(Ck.State.exp(q, s, e, ls), Nt.State.exp(s, e, ls), Cs.s.exp(q, s, e, ls), w => P.In.state(Ck.State.store(q, s, b, w), s2 => Pc.Passes(q, 0n, d, ls, s2, fs, g)), w => P.In.state(Nt.State.store(s, b, w), s2 => P.Passes(0n, d, ls, s2, fs, g)), h, +w => h => state(Ck.State.store(q, s, b, w), Nt.State.store(s, b, w), Cs.s.store(q, s, b, w), s2 => Pc.Passes(q, 0n, d, ls, s2, fs, g), s2 => P.Passes(0n, d, ls, s2, fs, g), h, +s2 => h => plain(q, 0n, d, ls, s2, fs, g, h))))
    case 0n Nt.Ins.set{+i, +e, +d}:
      word(Ck.State.exp(q, s, e, ls), Nt.State.exp(s, e, ls), Cs.s.exp(q, s, e, ls), w => Pc.Passes(q, 0n, d, ls, Nt.State.set(s, i, w), fs, g), w => P.Passes(0n, d, ls, Nt.State.set(s, i, w), fs, g), h, +w => h => plain(q, 0n, d, ls, Nt.State.set(s, i, w), fs, g, h))
    case 0n Nt.Ins.put{+a, +x, +e, +d}:
      place(Nt.Wd.place(Ck.State.exp(q, s, a, ls), Ck.State.exp(q, s, x, ls)), Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), Cs.place.un(Ck.State.exp(q, s, a, ls), Nt.State.exp(s, a, ls), Ck.State.exp(q, s, x, ls), Nt.State.exp(s, x, ls), Cs.s.exp(q, s, a, ls), Cs.s.exp(q, s, x, ls)), p9 => P.In.byte(Ck.State.exp(q, s, e, ls), b => P.In.state(Ck.State.put(q, s, p9, b), s2 => Pc.Passes(q, 0n, d, ls, s2, fs, g))), p9 => P.In.byte(Nt.State.exp(s, e, ls), b => P.In.state(Nt.State.put(s, p9, b), s2 => P.Passes(0n, d, ls, s2, fs, g))), h, +p9 => h => byte(Ck.State.exp(q, s, e, ls), Nt.State.exp(s, e, ls), Cs.s.exp(q, s, e, ls), b => P.In.state(Ck.State.put(q, s, p9, b), s2 => Pc.Passes(q, 0n, d, ls, s2, fs, g)), b => P.In.state(Nt.State.put(s, p9, b), s2 => P.Passes(0n, d, ls, s2, fs, g)), h, +b => h => state(Ck.State.put(q, s, p9, b), Nt.State.put(s, p9, b), Cs.s.put(q, s, p9, b), s2 => Pc.Passes(q, 0n, d, ls, s2, fs, g), s2 => P.Passes(0n, d, ls, s2, fs, g), h, +s2 => h => plain(q, 0n, d, ls, s2, fs, g, h))))
    case 0n Nt.Ins.grow{+e, +d}:
      num(Ck.State.exp(q, s, e, ls), Nt.State.exp(s, e, ls), Cs.s.exp(q, s, e, ls), k => P.In.made(Nt.State.grow(s, k), w => s2 => Pc.Passes(q, 0n, d, Nt.Wds.snoc(ls, w), s2, fs, g)), k => P.In.made(Nt.State.grow(s, k), w => s2 => P.Passes(0n, d, Nt.Wds.snoc(ls, w), s2, fs, g)), h, +k => h => made.same(Nt.State.grow(s, k), w => s2 => Pc.Passes(q, 0n, d, Nt.Wds.snoc(ls, w), s2, fs, g), w => s2 => P.Passes(0n, d, Nt.Wds.snoc(ls, w), s2, fs, g), h, +w => +s2 => h => plain(q, 0n, d, Nt.Wds.snoc(ls, w), s2, fs, g, h)))
    case 0n Nt.Ins.flat_get{+e, +d}:
      word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(q, s, e, ls)), Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), Cs.s.flat(q, s, e, ls), w => Pc.Passes(q, 0n, d, Nt.Wds.snoc(ls, w), s, fs, g), w => P.Passes(0n, d, Nt.Wds.snoc(ls, w), s, fs, g), h, +w => h => plain(q, 0n, d, Nt.Wds.snoc(ls, w), s, fs, g, h))
    case 0n Nt.Ins.flat_set{+a, +e, +d}:
      word(Ck.State.exp(q, s, e, ls), Nt.State.exp(s, e, ls), Cs.s.exp(q, s, e, ls), w => P.In.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(q, s, a, ls), w), s), s2 => Pc.Passes(q, 0n, d, ls, s2, fs, g)), w => P.In.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => P.Passes(0n, d, ls, s2, fs, g)), h, +w => h => state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(q, s, a, ls), w), s), Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), Cs.s.set(q, s, a, ls, w), s2 => Pc.Passes(q, 0n, d, ls, s2, fs, g), s2 => P.Passes(0n, d, ls, s2, fs, g), h, +s2 => h => plain(q, 0n, d, ls, s2, fs, g, h)))
    case 0n Nt.Ins.flat_grow{+e, +d}:
      num(Ck.State.exp(q, s, e, ls), Nt.State.exp(s, e, ls), Cs.s.exp(q, s, e, ls), k => P.In.made(Nt.State.flat.grow(s, k), w => s2 => Pc.Passes(q, 0n, d, Nt.Wds.snoc(ls, w), s2, fs, g)), k => P.In.made(Nt.State.flat.grow(s, k), w => s2 => P.Passes(0n, d, Nt.Wds.snoc(ls, w), s2, fs, g)), h, +k => h => made.same(Nt.State.flat.grow(s, k), w => s2 => Pc.Passes(q, 0n, d, Nt.Wds.snoc(ls, w), s2, fs, g), w => s2 => P.Passes(0n, d, Nt.Wds.snoc(ls, w), s2, fs, g), h, +w => +s2 => h => plain(q, 0n, d, Nt.Wds.snoc(ls, w), s2, fs, g, h)))
    case 0n Nt.Ins.call{+f, +es, +d}:
      h
    case 0n Nt.Ins.jump{+f, +es}:
      h
    case 0n Nt.Ins.goto{+i, +es}:
      h
    case 0n Nt.Ins.ret{+e}:
      h
    case 0n Nt.Ins.trap{}:
      h
    case 0n Nt.Ins.fix{+t, +x, +y, +a, +f, +es, +d}:
      fix(Ck.State.test(q, s, t, x, y, ls), Nt.State.test(s, t, x, y, ls), Cs.s.test(q, s, t, x, y, ls), Ck.State.exp(q, s, a, ls), Nt.State.exp(s, a, ls), Cs.s.exp(q, s, a, ls), w => Pc.Passes(q, 0n, d, Nt.Wds.snoc(ls, w), s, fs, g), u => Empty, w => P.Passes(0n, d, Nt.Wds.snoc(ls, w), s, fs, g), u => Empty, h, +w => h => plain(q, 0n, d, Nt.Wds.snoc(ls, w), s, fs, g, h), h => h)
    case 1n+(+p) Nt.Ins.let{+e, +d}:
      word(Ck.State.exp(q, s, e, ls), Nt.State.exp(s, e, ls), Cs.s.exp(q, s, e, ls), w => Pc.Passes(q, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g), w => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g), h, +w => h => plain(q, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g, h))
    case 1n+(+p) Nt.Ins.if{+t, +x, +y, +h1, +h2}:
      if(Ck.State.test(q, s, t, x, y, ls), Nt.State.test(s, t, x, y, ls), Cs.s.test(q, s, t, x, y, ls), z => Pc.Passes(q, 1n+p, h1, ls, s, fs, g), z => Pc.Passes(q, 1n+p, h2, ls, s, fs, g), z => P.Passes(1n+p, h1, ls, s, fs, g), z => P.Passes(1n+p, h2, ls, s, fs, g), h, h => plain(q, 1n+p, h1, ls, s, fs, g, h), h => plain(q, 1n+p, h2, ls, s, fs, g, h))
    case 1n+(+p) Nt.Ins.cell{+t, +es, +d}:
      words(Ck.State.exps(q, s, es, ls), Nt.State.exps(s, es, ls), Cs.s.exps(q, s, es, ls), ws => P.In.made(Ck.State.cell(q, s, t, ws), w => s2 => Pc.Passes(q, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), ws => P.In.made(Nt.State.cell(s, t, ws), w => s2 => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), h, +ws => h => made(Ck.State.cell(q, s, t, ws), Nt.State.cell(s, t, ws), Cs.s.cell(q, s, t, ws), w => s2 => Pc.Passes(q, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), w => s2 => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), h, +w => +s2 => h => plain(q, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g, h)))
    case 1n+(+p) Nt.Ins.store{+a, +i, +e, +d}:
      adr(Nt.Wd.plus(Ck.State.exp(q, s, a, ls), i), Nt.Wd.plus(Nt.State.exp(s, a, ls), i), Cs.s.adr(q, s, a, ls, i), b => P.In.word(Ck.State.exp(q, s, e, ls), w => P.In.state(Ck.State.store(q, s, b, w), s2 => Pc.Passes(q, 1n+p, d, ls, s2, fs, g))), b => P.In.word(Nt.State.exp(s, e, ls), w => P.In.state(Nt.State.store(s, b, w), s2 => P.Passes(1n+p, d, ls, s2, fs, g))), h, +b => h => word(Ck.State.exp(q, s, e, ls), Nt.State.exp(s, e, ls), Cs.s.exp(q, s, e, ls), w => P.In.state(Ck.State.store(q, s, b, w), s2 => Pc.Passes(q, 1n+p, d, ls, s2, fs, g)), w => P.In.state(Nt.State.store(s, b, w), s2 => P.Passes(1n+p, d, ls, s2, fs, g)), h, +w => h => state(Ck.State.store(q, s, b, w), Nt.State.store(s, b, w), Cs.s.store(q, s, b, w), s2 => Pc.Passes(q, 1n+p, d, ls, s2, fs, g), s2 => P.Passes(1n+p, d, ls, s2, fs, g), h, +s2 => h => plain(q, 1n+p, d, ls, s2, fs, g, h))))
    case 1n+(+p) Nt.Ins.set{+i, +e, +d}:
      word(Ck.State.exp(q, s, e, ls), Nt.State.exp(s, e, ls), Cs.s.exp(q, s, e, ls), w => Pc.Passes(q, 1n+p, d, ls, Nt.State.set(s, i, w), fs, g), w => P.Passes(1n+p, d, ls, Nt.State.set(s, i, w), fs, g), h, +w => h => plain(q, 1n+p, d, ls, Nt.State.set(s, i, w), fs, g, h))
    case 1n+(+p) Nt.Ins.put{+a, +x, +e, +d}:
      place(Nt.Wd.place(Ck.State.exp(q, s, a, ls), Ck.State.exp(q, s, x, ls)), Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), Cs.place.un(Ck.State.exp(q, s, a, ls), Nt.State.exp(s, a, ls), Ck.State.exp(q, s, x, ls), Nt.State.exp(s, x, ls), Cs.s.exp(q, s, a, ls), Cs.s.exp(q, s, x, ls)), p9 => P.In.byte(Ck.State.exp(q, s, e, ls), b => P.In.state(Ck.State.put(q, s, p9, b), s2 => Pc.Passes(q, 1n+p, d, ls, s2, fs, g))), p9 => P.In.byte(Nt.State.exp(s, e, ls), b => P.In.state(Nt.State.put(s, p9, b), s2 => P.Passes(1n+p, d, ls, s2, fs, g))), h, +p9 => h => byte(Ck.State.exp(q, s, e, ls), Nt.State.exp(s, e, ls), Cs.s.exp(q, s, e, ls), b => P.In.state(Ck.State.put(q, s, p9, b), s2 => Pc.Passes(q, 1n+p, d, ls, s2, fs, g)), b => P.In.state(Nt.State.put(s, p9, b), s2 => P.Passes(1n+p, d, ls, s2, fs, g)), h, +b => h => state(Ck.State.put(q, s, p9, b), Nt.State.put(s, p9, b), Cs.s.put(q, s, p9, b), s2 => Pc.Passes(q, 1n+p, d, ls, s2, fs, g), s2 => P.Passes(1n+p, d, ls, s2, fs, g), h, +s2 => h => plain(q, 1n+p, d, ls, s2, fs, g, h))))
    case 1n+(+p) Nt.Ins.grow{+e, +d}:
      num(Ck.State.exp(q, s, e, ls), Nt.State.exp(s, e, ls), Cs.s.exp(q, s, e, ls), k => P.In.made(Nt.State.grow(s, k), w => s2 => Pc.Passes(q, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), k => P.In.made(Nt.State.grow(s, k), w => s2 => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), h, +k => h => made.same(Nt.State.grow(s, k), w => s2 => Pc.Passes(q, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), w => s2 => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), h, +w => +s2 => h => plain(q, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g, h)))
    case 1n+(+p) Nt.Ins.flat_get{+e, +d}:
      word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(q, s, e, ls)), Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), Cs.s.flat(q, s, e, ls), w => Pc.Passes(q, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g), w => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g), h, +w => h => plain(q, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g, h))
    case 1n+(+p) Nt.Ins.flat_set{+a, +e, +d}:
      word(Ck.State.exp(q, s, e, ls), Nt.State.exp(s, e, ls), Cs.s.exp(q, s, e, ls), w => P.In.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(q, s, a, ls), w), s), s2 => Pc.Passes(q, 1n+p, d, ls, s2, fs, g)), w => P.In.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => P.Passes(1n+p, d, ls, s2, fs, g)), h, +w => h => state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(q, s, a, ls), w), s), Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), Cs.s.set(q, s, a, ls, w), s2 => Pc.Passes(q, 1n+p, d, ls, s2, fs, g), s2 => P.Passes(1n+p, d, ls, s2, fs, g), h, +s2 => h => plain(q, 1n+p, d, ls, s2, fs, g, h)))
    case 1n+(+p) Nt.Ins.flat_grow{+e, +d}:
      num(Ck.State.exp(q, s, e, ls), Nt.State.exp(s, e, ls), Cs.s.exp(q, s, e, ls), k => P.In.made(Nt.State.flat.grow(s, k), w => s2 => Pc.Passes(q, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), k => P.In.made(Nt.State.flat.grow(s, k), w => s2 => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), h, +k => h => made.same(Nt.State.flat.grow(s, k), w => s2 => Pc.Passes(q, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), w => s2 => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), h, +w => +s2 => h => plain(q, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g, h)))
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      words(Ck.State.exps(q, s, es, ls), Nt.State.exps(s, es, ls), Cs.s.exps(q, s, es, ls), ws => P.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => P.In.then(Ck.Call.run(q, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(q, p, b, ws2, s0, fs)), w => s2 => Pc.Passes(q, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))), ws => P.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => P.In.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))), h, +ws => h => code.same(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => P.In.then(Ck.Call.run(q, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(q, p, b, ws2, s0, fs)), w => s2 => Pc.Passes(q, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), b => P.In.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), h, +b => h => then(Ck.Call.run(q, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(q, p, b, ws2, s0, fs)), Nt.Ins.run(p, b, ws, s, fs), Cs.call(q, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(q, p, b, ws2, s0, fs), Cs.ins(q, p, b, ws, s, fs)), w => s2 => Pc.Passes(q, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), w => s2 => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), h, +w => +s2 => h => plain(q, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g, h))))
    case 1n+(+p) Nt.Ins.fix{+t, +x, +y, +a, +f, +es, +d}:
      fix(Ck.State.test(q, s, t, x, y, ls), Nt.State.test(s, t, x, y, ls), Cs.s.test(q, s, t, x, y, ls), Ck.State.exp(q, s, a, ls), Nt.State.exp(s, a, ls), Cs.s.exp(q, s, a, ls), w => Pc.Passes(q, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g), u => P.In.words(Ck.State.exps(q, s, es, ls), ws => P.In.code(Nt.Fun.code(Ck.Plain.find(q, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => P.In.need(Ck.Ins.run(q, p, b, ws, s, fs), w => s2 => Pc.Passes(q, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)))), w => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g), u => P.In.words(Nt.State.exps(s, es, ls), ws => P.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => P.In.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)))), h, +w => h => plain(q, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g, h), h => words(Ck.State.exps(q, s, es, ls), Nt.State.exps(s, es, ls), Cs.s.exps(q, s, es, ls), ws => P.In.code(Nt.Fun.code(Ck.Plain.find(q, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => P.In.need(Ck.Ins.run(q, p, b, ws, s, fs), w => s2 => Pc.Passes(q, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))), ws => P.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => P.In.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))), h, +ws => h => code(Nt.Fun.code(Ck.Plain.find(q, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), Cs.s.code(q, fs, Nt.Fn.rt{f}, List.length(&2, Nt.Wd, ws)), b => P.In.need(Ck.Ins.run(q, p, b, ws, s, fs), w => s2 => Pc.Passes(q, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), b => P.In.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), h, +b => h => need(Ck.Ins.run(q, p, b, ws, s, fs), Nt.Ins.run(p, b, ws, s, fs), Cs.ins(q, p, b, ws, s, fs), w => s2 => Pc.Passes(q, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), w => s2 => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), h, +w => +s2 => h => plain(q, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g, h)))))
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      words(Ck.State.exps(q, s, es, ls), Nt.State.exps(s, es, ls), Cs.s.exps(q, s, es, ls), ws => Pc.Enter(q, p, f, ws, s, fs, g, b => Pc.Passes(q, p, b, ws, s, fs, g)), ws => P.Enter(p, f, ws, s, fs, g, b => P.Passes(p, b, ws, s, fs, g)), h, +ws => h => enter(q, p, f, ws, s, fs, g, b => Pc.Passes(q, p, b, ws, s, fs, g), b => P.Passes(p, b, ws, s, fs, g), h, +b => h => plain(q, p, b, ws, s, fs, g, h)))
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      words(Ck.State.exps(q, s, es, ls), Nt.State.exps(s, es, ls), Cs.s.exps(q, s, es, ls), ws => P.In.word(Ck.State.exp(q, s, i, ls), x => Sigma<&2, &2, Nt.Fn, f => P.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Pc.Enter(q, p, f, ws, s, fs, g, b => Pc.Passes(q, p, b, ws, s, fs, g)))>), ws => P.In.word(Nt.State.exp(s, i, ls), x => Sigma<&2, &2, Nt.Fn, f => P.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, P.Enter(p, f, ws, s, fs, g, b => P.Passes(p, b, ws, s, fs, g)))>), h, +ws => h => word(Ck.State.exp(q, s, i, ls), Nt.State.exp(s, i, ls), Cs.s.exp(q, s, i, ls), x => Sigma<&2, &2, Nt.Fn, f => P.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Pc.Enter(q, p, f, ws, s, fs, g, b => Pc.Passes(q, p, b, ws, s, fs, g)))>, x => Sigma<&2, &2, Nt.Fn, f => P.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, P.Enter(p, f, ws, s, fs, g, b => P.Passes(p, b, ws, s, fs, g)))>, h, +x => h => named(q, Nt.Wd.fn(x), p, ws, s, fs, g, b => Pc.Passes(q, p, b, ws, s, fs, g), b => P.Passes(p, b, ws, s, fs, g), h, +b => h => plain(q, p, b, ws, s, fs, g, h))))
    case 1n+(+p) Nt.Ins.ret{+e}:
      h
    case 1n+(+p) Nt.Ins.trap{}:
      h
