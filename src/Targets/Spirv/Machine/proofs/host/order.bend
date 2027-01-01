import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../Model/shared/memory.bend as Mm
import ../../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../Shader/proofs/meaning.bend as Me
import ../../impl.bend as Ma
import ../may.bend as My
import ../may_memory.bend as Mz
import ../together.bend as T
import ../writes.bend as W
import ../../../../../Shared/proofs/u32.bend as Ue
import ./kept.bend as Kt
import ./mark.bend as Mk
import ./may.bend as May
import ./model.bend as Md
import ./rule.bend as Qr
import ./sure.bend as Su

# The forks of some steps, in their order
# =======================================
#
# A rule of ./rule.bend says where forks may be pushed, for all the steps alike. Ord says it step by step: each of k steps pushes no fork, or one at the next address of a list, and the list is used up. LEMMA up: steps of a rule that allows no fork
# are steps of each rule with the same words, and in order with no address.

def Lows() -> Data:
  List<&2, U32>

# A rule that allows more
# -----------------------

# the rule with other forks
def With(a: Ck.Rule, f: Maybe<&2, List<&2, Nat>>) -> Ck.Rule:
  match a:
    case Ck.Rule{lo, seen, off, shut, _, mk}:
      Ck.Rule{lo, seen, off, shut, f, mk}

def touch.same(a: Ck.Rule, t: T.Touch, +f: Maybe<&2, List<&2, Nat>>) -> {Mz.Touch.may(a, t) == Mz.Touch.may(With(a, f), t) : Bool}:
  match a t:
    case Ck.Rule{_, _, _, _, _, _} T.Touch{False{}, _, _}:
      {==}
    case Ck.Rule{_, _, _, _, _, _} T.Touch{True{}, _, _}:
      {==}

def touches.same(ts: T.Touches(), +a: Ck.Rule, +f: Maybe<&2, List<&2, Nat>>) -> {Mz.Touches.may(a, ts) == Mz.Touches.may(With(a, f), ts) : Bool}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      %touch.same(a, t, f) : {(Mz.Touch.may(a, t) && Mz.Touches.may(a, rest)) == (_ && Mz.Touches.may(With(a, f), rest)) : Bool}
      %touches.same(rest, a, f) : {(Mz.Touch.may(a, t) && Mz.Touches.may(a, rest)) == (Mz.Touch.may(a, t) && _) : Bool}
      {==}

def put.same(a: Ck.Rule, +x: Nat, +f: Maybe<&2, List<&2, Nat>>) -> {Ck.Put.ok(a, x) == Ck.Put.ok(With(a, f), x) : Bool}:
  match a:
    case Ck.Rule{_, _, _, _, _, _}:
      {==}

def words.same(n: Nat, +a: Ck.Rule, +f: Maybe<&2, List<&2, Nat>>, +size: Nat, +m: Mm.Buffers, +u: Mm.Buffers) -> {Mk.Words.kept(n, a, size, m, u) == Mk.Words.kept(n, With(a, f), size, m, u) : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      +y = Mk.Half.kept(Nat.add(p, p), size, m, u) && Mk.Half.kept(1n+Nat.add(p, p), size, m, u)
      %put.same(a, p, f) : {((Ck.Put.ok(a, p) || y) && Mk.Words.kept(p, a, size, m, u)) == ((_ || y) && Mk.Words.kept(p, With(a, f), size, m, u)) : Bool}
      %words.same(p, a, f, size, m, u) : {((Ck.Put.ok(a, p) || y) && Mk.Words.kept(p, a, size, m, u)) == ((Ck.Put.ok(a, p) || y) && _) : Bool}
      {==}

def mark.same(+a: Ck.Rule, +f: Maybe<&2, List<&2, Nat>>, c: Md.Cfg, d: Md.Cfg) -> {Mk.Mark.may(a, c, d) == Mk.Mark.may(With(a, f), c, d) : Bool}:
  match c d:
    case Md.Cfg.on{+vs, +m, _, _} Md.Cfg.on{_, +u, _, _}:
      Equal.cong(Bool, Bool, z => z && Mk.Touches.may(Mk.Turn.touches(vs, m)), Mk.Mem.kept(a, m, u), Mk.Mem.kept(With(a, f), m, u), words.same(Mk.Size(W.Size(m, 1)), a, f, Mk.Size(W.Size(m, 1)), m, u))
    case Md.Cfg.on{_, _, _, _} Md.Cfg.end{_}:
      {==}
    case Md.Cfg.on{_, _, _, _} Md.Cfg.bad{}:
      {==}
    case Md.Cfg.end{_} _:
      {==}
    case Md.Cfg.bad{} _:
      {==}

# each address of fs is one of the rule q
def All(fs: Lows(), +q: Qr.Rule) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{+a, r}:
      Qr.Rule.has(q, a) && All(r, q)

def has.if(b: Bool, +x: U32, +a: U32, +r: Lows(), +q: Qr.Rule, +e: {U32.is_eq(a, x) == b : Bool}, h: {(b || My.Among(r, x)) == True{} : Bool}, +g: {(Qr.Rule.has(q, a) && All(r, q)) == True{} : Bool},
  ih: {My.Among(r, x) == True{} : Bool} -> {All(r, q) == True{} : Bool} -> {Qr.Rule.has(q, x) == True{} : Bool}) -> {Qr.Rule.has(q, x) == True{} : Bool}:
  match b:
    case True{}:
      %Ue.u32.eq(a, x, e) : {Qr.Rule.has(q, _) == True{} : Bool}
      K.and.l(Qr.Rule.has(q, a), All(r, q), g)
    case False{}:
      ih(h)(K.and.r(Qr.Rule.has(q, a), All(r, q), g))

def has(fs: Lows(), +x: U32, +q: Qr.Rule, h: {My.Among(fs, x) == True{} : Bool}, +g: {All(fs, q) == True{} : Bool}) -> {Qr.Rule.has(q, x) == True{} : Bool}:
  match fs h g:
    case Nil{} h0 _:
      K.ff({Qr.Rule.has(q, x) == True{} : Bool}, h0)
    case Con{+a, +r} h0 +g0:
      has.if(U32.is_eq(a, x), x, a, r, q, {==}, h0, g0, h1 => g1 => has(r, x, q, h1, g1))

def low.has(x: Maybe<&2, U32>, +fs: Lows(), +zo: Ck.Rule, +b: Bool, +q: Qr.Rule, h: {Qr.Low.has(Qr.Rule{Some{fs}, zo, b}, x) == True{} : Bool}, +g: {All(fs, q) == True{} : Bool}) -> {Qr.Low.has(q, x) == True{} : Bool}:
  match x:
    case Some{+n}:
      has(fs, n, q, h, g)
    case None{}:
      h

def or.up(a: Bool, +b: Bool, +c: Bool, h: {Bool.or(a, b) == True{} : Bool}, f: {b == True{} : Bool} -> {c == True{} : Bool}) -> {Bool.or(a, c) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      f(h)

def cfg.fine(d: Md.Cfg, +fs: Lows(), +zo: Ck.Rule, +b: Bool, +q: Qr.Rule, h: {Qr.Cfg.fine(Qr.Rule{Some{fs}, zo, b}, d) == True{} : Bool}, +g: {All(fs, q) == True{} : Bool}) -> {Qr.Cfg.fine(q, d) == True{} : Bool}:
  match d:
    case Md.Cfg.on{+vs, +m, _, _}:
      +x = Me.At(U32, vs, Ma.RL(), 0)
      or.up(Bool.not(Qr.Is.fork(Me.Exp.eval(Qr.Forks(), 0, vs, m))), Qr.Low.has(Qr.Rule{Some{fs}, zo, b}, x), Qr.Low.has(q, x), h, e => low.has(x, fs, zo, b, q, e, g))
    case Md.Cfg.end{_}:
      {==}
    case Md.Cfg.bad{}:
      {==}

def or.in(b2: Bool, +f2: Maybe<&2, Lows()>, +zo2: Ck.Rule, +vs: List<&2, U32>, +u: Mm.Buffers, h: {Qr.Hop.may(Qr.Rule{f2, zo2, False{}}, vs, u) == True{} : Bool}) -> {Qr.Hop.may(Qr.Rule{f2, zo2, b2}, vs, u) == True{} : Bool}:
  match b2:
    case True{}:
      {==}
    case False{}:
      h

def hop.may(b: Bool, +f: Maybe<&2, Lows()>, +zo: Ck.Rule, +b2: Bool, +f2: Maybe<&2, Lows()>, +zo2: Ck.Rule, +vs: List<&2, U32>, +u: Mm.Buffers, +up: {Bool.or(Bool.not(b), b2) == True{} : Bool}, h: {Qr.Hop.may(Qr.Rule{f, zo, b}, vs, u) == True{} : Bool}) -> {Qr.Hop.may(Qr.Rule{f2, zo2, b2}, vs, u) == True{} : Bool}:
  match b up:
    case True{} e:
      %Equal.sym(Bool, b2, True{}, e) : {Qr.Hop.may(Qr.Rule{f2, zo2, _}, vs, u) == True{} : Bool}
      {==}
    case False{} _:
      or.in(b2, f2, zo2, vs, u, h)

# the rule f, zo, b and one that allows more: other forks, each word, and jumps
def mem.may(+b: Bool, +fs: Lows(), +zo: Ck.Rule, +b2: Bool, +f2: Maybe<&2, Lows()>, +g: Maybe<&2, List<&2, Nat>>, +vs: List<&2, U32>, +u: Mm.Buffers, +up: {Bool.or(Bool.not(b), b2) == True{} : Bool}, +h: {Qr.Mem.may(Qr.Rule{Some{fs}, zo, b}, vs, u) == True{} : Bool}) -> {Qr.Mem.may(Qr.Rule{f2, With(zo, g), b2}, vs, u) == True{} : Bool}:
  +ts = T.Code.touches(Ma.Turn(), 0, 0, 0, vs, u)
  +x = Mz.Touches.may(zo, ts)
  +y = Qr.Hop.may(Qr.Rule{Some{fs}, zo, b}, vs, u)
  K.and.i(Mz.Touches.may(With(zo, g), ts), Qr.Hop.may(Qr.Rule{f2, With(zo, g), b2}, vs, u),
    (%touches.same(ts, zo, g) : {_ == True{} : Bool}; K.and.l(x, y, h)), hop.may(b, Some{fs}, zo, b2, f2, With(zo, g), vs, u, up, K.and.r(x, y, h)))

def vars.may(+b: Bool, +fs: Lows(), +zo: Ck.Rule, +b2: Bool, +f2: Maybe<&2, Lows()>, +g: Maybe<&2, List<&2, Nat>>, +ch: Bool, +vs: List<&2, U32>, +u: Mm.Buffers, +up: {Bool.or(Bool.not(b), b2) == True{} : Bool}, +h: {Qr.Vars.may(Qr.Rule{Some{fs}, zo, b}, ch, vs, u) == True{} : Bool}) -> {Qr.Vars.may(Qr.Rule{f2, With(zo, g), b2}, ch, vs, u) == True{} : Bool}:
  +a = Bool.not(Mk.Vars.mark(vs, u) && ch)
  +s = Mk.Sure.of(u, Mk.Two.of(vs), Me.At(U32, vs, Ma.Pc(), 0))
  +m = Qr.Mem.may(Qr.Rule{Some{fs}, zo, b}, vs, u)
  +m2 = Qr.Mem.may(Qr.Rule{f2, With(zo, g), b2}, vs, u)
  +o = Qr.Owns(vs, u)
  +r = {K.and.r(a, (s && m) && o, h) : {((s && m) && o) == True{} : Bool}}
  +l = {K.and.l(s && m, o, r) : {(s && m) == True{} : Bool}}
  K.and.i(a, (s && m2) && o, K.and.l(a, (s && m) && o, h), K.and.i(s && m2, o, K.and.i(s, m2, K.and.l(s, m, l), mem.may(b, fs, zo, b2, f2, g, vs, u, up, K.and.r(s, m, l))), K.and.r(s && m, o, r)))

def run.pick(z: Bool, +k: Bool, +x: Bool, +y: Bool, +x2: Bool, +y2: Bool, h: {Bool.pick(Bool, z, k, x && y) == True{} : Bool}, f: {(x && y) == True{} : Bool} -> {(x2 && y2) == True{} : Bool}) -> {Bool.pick(Bool, z, k, x2 && y2) == True{} : Bool}:
  match z:
    case True{}:
      h
    case False{}:
      f(h)

def run.fine(run: Maybe<&2, U32>, +k: Bool, +b: Bool, +fs: Lows(), +zo: Ck.Rule, +b2: Bool, +f2: Maybe<&2, Lows()>, +g: Maybe<&2, List<&2, Nat>>, +ch: Bool, +vs: List<&2, U32>, +u: Mm.Buffers, +d: Md.Cfg, +up: {Bool.or(Bool.not(b), b2) == True{} : Bool},
  +al: {All(fs, Qr.Rule{f2, With(zo, g), b2}) == True{} : Bool}, h: {Qr.Run.fine(run, k, Qr.Vars.may(Qr.Rule{Some{fs}, zo, b}, ch, vs, u), Qr.Rule{Some{fs}, zo, b}, d) == True{} : Bool}) ->
  {Qr.Run.fine(run, k, Qr.Vars.may(Qr.Rule{f2, With(zo, g), b2}, ch, vs, u), Qr.Rule{f2, With(zo, g), b2}, d) == True{} : Bool}:
  match run:
    case None{}:
      {==}
    case Some{+x}:
      +v = Qr.Vars.may(Qr.Rule{Some{fs}, zo, b}, ch, vs, u)
      +w = Qr.Cfg.fine(Qr.Rule{Some{fs}, zo, b}, d)
      +v2 = Qr.Vars.may(Qr.Rule{f2, With(zo, g), b2}, ch, vs, u)
      +w2 = Qr.Cfg.fine(Qr.Rule{f2, With(zo, g), b2}, d)
      run.pick(U32.is_eq(x, 0), k, v, w, v2, w2, h, +e => K.and.i(v2, w2, vars.may(b, fs, zo, b2, f2, g, ch, vs, u, up, K.and.l(v, w, e)), cfg.fine(d, fs, zo, b, Qr.Rule{f2, With(zo, g), b2}, K.and.r(v, w, e), al)))

def guard(c: Md.Cfg, +d: Md.Cfg, +most: U32, +b: Bool, +fs: Lows(), +zo: Ck.Rule, +b2: Bool, +f2: Maybe<&2, Lows()>, +g: Maybe<&2, List<&2, Nat>>, +up: {Bool.or(Bool.not(b), b2) == True{} : Bool},
  +al: {All(fs, Qr.Rule{f2, With(zo, g), b2}) == True{} : Bool}, h: {Qr.Guard(Qr.Rule{Some{fs}, zo, b}, c, d, most) == True{} : Bool}) -> {Qr.Guard(Qr.Rule{f2, With(zo, g), b2}, c, d, most) == True{} : Bool}:
  match c:
    case Md.Cfg.on{+vs, +m, _, +r}:
      +us = Su.Full(Su.Short(vs, most), vs)
      run.fine(Me.At(U32, vs, 0, 0), Qr.Asks.fine(vs, m), b, fs, zo, b2, f2, g, Mk.Chosen(vs, m, r), us, Su.Turn.sees(us, m, r, most), d, up, al, h)
    case Md.Cfg.end{_}:
      {==}
    case Md.Cfg.bad{}:
      {==}

def kept.if(mark: Bool, +c: Md.Cfg, +most: U32, +b: Bool, +fs: Lows(), +zo: Ck.Rule, +b2: Bool, +f2: Maybe<&2, Lows()>, +g: Maybe<&2, List<&2, Nat>>, +up: {Bool.or(Bool.not(b), b2) == True{} : Bool},
  +al: {All(fs, Qr.Rule{f2, With(zo, g), b2}) == True{} : Bool}, h: {Bool.pick(Bool, mark, Mk.Mark.may(zo, c, Mk.Mark(c)), Qr.Guard(Qr.Rule{Some{fs}, zo, b}, c, Su.Step(c, most), most)) == True{} : Bool}) ->
  {Bool.pick(Bool, mark, Mk.Mark.may(With(zo, g), c, Mk.Mark(c)), Qr.Guard(Qr.Rule{f2, With(zo, g), b2}, c, Su.Step(c, most), most)) == True{} : Bool}:
  match mark:
    case True{}:
      %mark.same(zo, g, c, Mk.Mark(c)) : {_ == True{} : Bool}
      h
    case False{}:
      guard(c, Su.Step(c, most), most, b, fs, zo, b2, f2, g, up, al, h)

# LEMMA: a step that keeps a rule keeps one that allows more
def kept.more(+c: Md.Cfg, +most: U32, +b: Bool, +fs: Lows(), +zo: Ck.Rule, +b2: Bool, +f2: Maybe<&2, Lows()>, +g: Maybe<&2, List<&2, Nat>>, +up: {Bool.or(Bool.not(b), b2) == True{} : Bool},
  +al: {All(fs, Qr.Rule{f2, With(zo, g), b2}) == True{} : Bool}, h: {Kt.Step.kept(Qr.Rule{Some{fs}, zo, b}, c, most) == True{} : Bool}) -> {Kt.Step.kept(Qr.Rule{f2, With(zo, g), b2}, c, most) == True{} : Bool}:
  kept.if(Mk.Cfg.mark(c), c, most, b, fs, zo, b2, f2, g, up, al, h)

# The order
# ---------

# the step from c pushes no fork, or one at an address of fs
def One(+fs: Lows(), +c: Md.Cfg, +most: U32) -> Data:
  Sigma<&2, &2, Ck.Rule, zo => Sigma<&2, &2, Bool, b => {Kt.Step.kept(Qr.Rule{Some{fs}, zo, b}, c, most) == True{} : Bool}>>

# the k steps from c, each with no fork or with the next address of as
def Ord(k: Nat, +as: Lows(), +c: Md.Cfg, +most: U32) -> Data:
  match k:
    case 0n:
      {as == Nil{} : Lows()}
    case 1n+p:
      Either<&2, &2, K.P2(One(Nil{}, c, most), Ord(p, as, Mk.Step(c, most), most)),
        Sigma<&2, &2, U32, a => Sigma<&2, &2, Lows(), r => K.P2({as == Con{a, r} : Lows()}, K.P2(One(Con{a, Nil{}}, c, most), Ord(p, r, Mk.Step(c, most), most)))>>>

def ord.add(j: Nat, +k: Nat, +as: Lows(), +bs: Lows(), +c: Md.Cfg, +most: U32, h: Ord(j, as, c, most), g: Ord(k, bs, Mk.Steps(j, c, most), most)) -> Ord(Nat.add(j, k), List.append(&2, U32, as, bs), c, most):
  match j h:
    case 0n e:
      %Equal.sym(Lows(), as, Nil{}, e) : Ord(k, List.append(&2, U32, _, bs), c, most)
      g
    case 1n+(+p) Inl{Tuple{o, r}}:
      Inl{(o, ord.add(p, k, as, bs, Mk.Step(c, most), most, r, g))}
    case 1n+(+p) Inr{Tuple{+a, Tuple{+r, Tuple{e, Tuple{o, t}}}}}:
      Inr{(a, (List.append(&2, U32, r, bs), (Equal.cong(Lows(), Lows(), z => List.append(&2, U32, z, bs), as, Con{a, r}, e), (o, ord.add(p, k, r, bs, Mk.Step(c, most), most, t, g)))))}

# steps of a rule that allows no fork
def ord.nil(k: Nat, +zo: Ck.Rule, +b: Bool, +c: Md.Cfg, +most: U32, +h: {Kt.Steps.kept(Qr.Rule{Some{Nil{}}, zo, b}, k, c, most) == True{} : Bool}) -> Ord(k, Nil{}, c, most):
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +q : Qr.Rule = Qr.Rule{Some{Nil{}}, zo, b}
      +x = Kt.Step.kept(q, c, most)
      +y = Kt.Steps.kept(q, p, Mk.Step(c, most), most)
      Inl{((zo, (b, K.and.l(x, y, h))), ord.nil(p, zo, b, Mk.Step(c, most), most, K.and.r(x, y, h)))}

def steps.more(k: Nat, +c: Md.Cfg, +most: U32, +b: Bool, +fs: Lows(), +zo: Ck.Rule, +b2: Bool, +f2: Maybe<&2, Lows()>, +g: Maybe<&2, List<&2, Nat>>, +up: {Bool.or(Bool.not(b), b2) == True{} : Bool},
  +al: {All(fs, Qr.Rule{f2, With(zo, g), b2}) == True{} : Bool}, +h: {Kt.Steps.kept(Qr.Rule{Some{fs}, zo, b}, k, c, most) == True{} : Bool}) -> {Kt.Steps.kept(Qr.Rule{f2, With(zo, g), b2}, k, c, most) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +q : Qr.Rule = Qr.Rule{Some{fs}, zo, b}
      +q2 : Qr.Rule = Qr.Rule{f2, With(zo, g), b2}
      +d = Mk.Step(c, most)
      +x = Kt.Step.kept(q, c, most)
      +y = Kt.Steps.kept(q, p, d, most)
      K.and.i(Kt.Step.kept(q2, c, most), Kt.Steps.kept(q2, p, d, most), kept.more(c, most, b, fs, zo, b2, f2, g, up, al, K.and.l(x, y, h)), steps.more(p, d, most, b, fs, zo, b2, f2, g, up, al, K.and.r(x, y, h)))

# steps that keep a rule are steps of the rule
def steps.kept(k: Nat, +q: Qr.Rule, +c: Md.Cfg, +most: U32, +h: {Kt.Steps.kept(q, k, c, most) == True{} : Bool}) -> {Qr.Steps(q, k, c, most) == Mk.Steps(k, c, most) : Md.Cfg}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +d = Mk.Step(c, most)
      +x = Kt.Step.kept(q, c, most)
      +y = Kt.Steps.kept(q, p, d, most)
      +e1 = {(%K.and.l(x, y, h) : {Qr.Step(q, c, most) == Su.Turn.if(_, d) : Md.Cfg}; Kt.step.of(q, c, most)) : {Qr.Step(q, c, most) == d : Md.Cfg}}
      %Equal.sym(Md.Cfg, Qr.Step(q, c, most), d, e1) : {Qr.Steps(q, p, _, most) == Mk.Steps(p, d, most) : Md.Cfg}
      steps.kept(p, q, d, most, K.and.r(x, y, h))

# LEMMA
def up(+k: Nat, +c: Md.Cfg, +most: U32, +b: Bool, +zo: Ck.Rule, +b2: Bool, +f2: Maybe<&2, Lows()>, +g: Maybe<&2, List<&2, Nat>>, +d: Md.Cfg, +u: {Bool.or(Bool.not(b), b2) == True{} : Bool}, s: May.Sound(d), +e: {Qr.Steps(Qr.Rule{Some{Nil{}}, zo, b}, k, c, most) == d : Md.Cfg}) ->
  K.P2(K.P2({Qr.Steps(Qr.Rule{f2, With(zo, g), b2}, k, c, most) == d : Md.Cfg}, {Mk.Steps(k, c, most) == d : Md.Cfg}), Ord(k, Nil{}, c, most)):
  +q : Qr.Rule = Qr.Rule{Some{Nil{}}, zo, b}
  +q2 : Qr.Rule = Qr.Rule{f2, With(zo, g), b2}
  +h = {Kt.kept(q, k, c, most, (%Equal.sym(Md.Cfg, Qr.Steps(q, k, c, most), d, e) : May.Sound(_); s)) : {Kt.Steps.kept(q, k, c, most) == True{} : Bool}}
  +m = {Equal.trans(Md.Cfg, Mk.Steps(k, c, most), Qr.Steps(q, k, c, most), d, Equal.sym(Md.Cfg, Qr.Steps(q, k, c, most), Mk.Steps(k, c, most), steps.kept(k, q, c, most, h)), e) : {Mk.Steps(k, c, most) == d : Md.Cfg}}
  ((Equal.trans(Md.Cfg, Qr.Steps(q2, k, c, most), Mk.Steps(k, c, most), d, steps.kept(k, q2, c, most, steps.more(k, c, most, b, Nil{}, zo, b2, f2, g, u, {==}, h)), m), m), ord.nil(k, zo, b, c, most, h))

# The same words
# --------------

def Forks.of(a: Ck.Rule) -> Maybe<&2, List<&2, Nat>>:
  match a:
    case Ck.Rule{_, _, _, _, f, _}:
      f

def with.same(a: Ck.Rule) -> {With(a, Forks.of(a)) == a : Ck.Rule}:
  match a:
    case Ck.Rule{_, _, _, _, _, _}:
      {==}

# the rule with the forks at fs alone
def Only(+zo: Ck.Rule, +fs: Lows()) -> Qr.Rule:
  Qr.Rule{Some{fs}, zo, False{}}

def steps.same(+k: Nat, +c: Md.Cfg, +most: U32, +b: Bool, +fs: Lows(), +zo: Ck.Rule, +b2: Bool, +f2: Maybe<&2, Lows()>, +u: {Bool.or(Bool.not(b), b2) == True{} : Bool},
  +al: {All(fs, Qr.Rule{f2, zo, b2}) == True{} : Bool}, +h: {Kt.Steps.kept(Qr.Rule{Some{fs}, zo, b}, k, c, most) == True{} : Bool}) -> {Kt.Steps.kept(Qr.Rule{f2, zo, b2}, k, c, most) == True{} : Bool}:
  %with.same(zo) : {Kt.Steps.kept(Qr.Rule{f2, _, b2}, k, c, most) == True{} : Bool}
  steps.more(k, c, most, b, fs, zo, b2, f2, Forks.of(zo), u, (%Equal.sym(Ck.Rule, With(zo, Forks.of(zo)), zo, with.same(zo)) : {All(fs, Qr.Rule{f2, _, b2}) == True{} : Bool}; al), h)

# steps of the rule q to a place that is fine are those of the model, and each one keeps it
def sound.kept(+q: Qr.Rule, +k: Nat, +c: Md.Cfg, +most: U32, s: May.Sound(Qr.Steps(q, k, c, most))) -> K.P2({Kt.Steps.kept(q, k, c, most) == True{} : Bool}, {Qr.Steps(q, k, c, most) == Mk.Steps(k, c, most) : Md.Cfg}):
  +h = {Kt.kept(q, k, c, most, s) : {Kt.Steps.kept(q, k, c, most) == True{} : Bool}}
  (h, steps.kept(k, q, c, most, h))

# j1 steps without a fork, and j2 more with those at as
def Joined(+zo: Ck.Rule, +as: Lows(), +j1: Nat, +j2: Nat, +c: Md.Cfg, +most: U32) -> Data:
  K.P2({Qr.Steps(Only(zo, as), Nat.add(j1, j2), c, most) == Qr.Steps(Only(zo, as), j2, Qr.Steps(Only(zo, Nil{}), j1, c, most), most) : Md.Cfg}, Ord(Nat.add(j1, j2), as, c, most))

def join.cfg(+zo: Ck.Rule, +as: Lows(), +j1: Nat, +j2: Nat, +c: Md.Cfg, +most: U32, h: Joined(zo, as, j1, j2, c, most)) -> {Qr.Steps(Only(zo, as), Nat.add(j1, j2), c, most) == Qr.Steps(Only(zo, as), j2, Qr.Steps(Only(zo, Nil{}), j1, c, most), most) : Md.Cfg}:
  (e, _) = h
  e

def join.ord(+zo: Ck.Rule, +as: Lows(), +j1: Nat, +j2: Nat, +c: Md.Cfg, +most: U32, h: Joined(zo, as, j1, j2, c, most)) -> Ord(Nat.add(j1, j2), as, c, most):
  (_, o) = h
  o

def join.of(+zo: Ck.Rule, +as: Lows(), +j1: Nat, +j2: Nat, +c: Md.Cfg, +most: U32, k: K.P2({Kt.Steps.kept(Only(zo, Nil{}), j1, c, most) == True{} : Bool}, {Qr.Steps(Only(zo, Nil{}), j1, c, most) == Mk.Steps(j1, c, most) : Md.Cfg}),
  o: Ord(j2, as, Qr.Steps(Only(zo, Nil{}), j1, c, most), most)) -> Joined(zo, as, j1, j2, c, most):
  (+h, +e) = k
  +qa : Qr.Rule = Only(zo, as)
  +d = Qr.Steps(Only(zo, Nil{}), j1, c, most)
  +ha = {steps.same(j1, c, most, False{}, Nil{}, zo, False{}, Some{as}, {==}, {==}, h) : {Kt.Steps.kept(qa, j1, c, most) == True{} : Bool}}
  +ea = {Equal.trans(Md.Cfg, Qr.Steps(qa, j1, c, most), Mk.Steps(j1, c, most), d, steps.kept(j1, qa, c, most, ha), Equal.sym(Md.Cfg, d, Mk.Steps(j1, c, most), e)) : {Qr.Steps(qa, j1, c, most) == d : Md.Cfg}}
  ((%ea : {Qr.Steps(qa, Nat.add(j1, j2), c, most) == Qr.Steps(qa, j2, _, most) : Md.Cfg}; Qr.steps.add(j1, qa, j2, c, most)),
    ord.add(j1, j2, Nil{}, as, c, most, ord.nil(j1, zo, False{}, c, most, h), (%e : Ord(j2, as, _, most); o)))

def join(+zo: Ck.Rule, +as: Lows(), +j1: Nat, +j2: Nat, +c: Md.Cfg, +most: U32, s: May.Sound(Qr.Steps(Only(zo, Nil{}), j1, c, most)), o: Ord(j2, as, Qr.Steps(Only(zo, Nil{}), j1, c, most), most)) -> Joined(zo, as, j1, j2, c, most):
  join.of(zo, as, j1, j2, c, most, sound.kept(Only(zo, Nil{}), j1, c, most, s), o)
