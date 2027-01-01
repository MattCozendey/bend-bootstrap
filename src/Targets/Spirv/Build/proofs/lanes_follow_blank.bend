# A turn that asks without a look at its pages
# ============================================
#
# For Tail.law of ./lanes_follow_way.bend. Behind the last round the model finds its pages by what the turn does on the buffers before they come (Blind of ../../Machine/proofs/host/sure.bend). LEMMA up: a turn that asks and does not
# read the word 34 asks with the pages too. LEMMA down: a turn that looks, and that does not read the word with the pages, asks before they come.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../Model/shared/shared/tree.bend as Tt
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_exp.bend as Xt
import ../../Machine/proofs/together_law.bend as Tl
import ../../Machine/proofs/together_marks.bend as Mz
import ../../Machine/proofs/touched_there.bend as Th
import ../../Machine/proofs/loose_same.bend as Lo2
import ../../Machine/proofs/may_loose.bend as Ls
import ../../Machine/proofs/shorter_same.bend as Sh2
import ../../Machine/proofs/like_same.bend as Sa
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/sure.bend as Su
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_follow.bend as F
import ./lanes_follow_gave.bend as Fv
import ./lanes_follow_grant.bend as Gt
import ./lanes_follow_hat.bend as Fh
import ./lanes_follow_blind.bend as Fb
import ./lanes_follow_host.bend as Fo
import ./lanes_follow_any.bend as Fa

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Off(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Mbu() -> Data:
  Maybe<&2, Mm.Buffer>

# The buffers of the turn, place by place
# ---------------------------------------

def paged.other(+m: Mm.Buffers, +d: Mm.Buffer, +q: U32, +c: U32, +b: Lo.Big(m), +n0: Off(U32.is_eq(c, 0)), +n1: Off(U32.is_eq(c, 1))) -> {Mm.Buffers.at(Su.Paged(m, d, q), c) == Mm.Buffers.at(m, c) : Mbu()}:
  %Equal.sym(Mm.Buffers, Su.Paged(m, d, q), Fh.Put(Gt.Given(m, 1, q, d), q), Fh.paged.made(d, m, q)) : {Mm.Buffers.at(_, c) == Mm.Buffers.at(m, c) : Mbu()}
  +g = Gt.Given(m, 1, q, d)
  +e0 = {Gt.given.other(d, m, 1, q, 0, {==}) : {Mm.Buffers.at(g, 0) == Mm.Buffers.at(m, 0) : Mbu()}}
  +bg = {Lo.big.move(m, g, b, Equal.cong(Mbu(), Mu(), x => W.Size.of(x), Mm.Buffers.at(g, 0), Mm.Buffers.at(m, 0), e0)) : Lo.Big(g)}
  +w1 = {Lo.wrote(g, 34, q, bg, {==}) : Fv.Wrote(g, 34, q, Sv.Spirv.with_control(g, 34, q))}
  +a = Sv.Spirv.with_control(g, 34, q)
  +w2 = {Lo.wrote(a, 35, 0, Lo.big.move(g, a, bg, W.size(g, 0, 34, q, a, 0, w1)), {==}) : Fv.Wrote(a, 35, 0, Fh.Put(g, q))}
  Equal.trans(Mbu(), Mm.Buffers.at(Fh.Put(g, q), c), Mm.Buffers.at(g, c), Mm.Buffers.at(m, c), Fh.put.at(g, q, c, n0, w1, w2), Gt.given.other(d, m, 1, q, c, n1))

def other.at(a: Mbu(), +m: Mm.Buffers, +g: Nat, +most: U32, +c: U32, +b: Lo.Big(m), +n0: Off(U32.is_eq(c, 0)), +n1: Off(U32.is_eq(c, 1))) -> {Mm.Buffers.at(Su.Given.at(a, m, g, most), c) == Mm.Buffers.at(m, c) : Mbu()}:
  match a:
    case None{}:
      {==}
    case Some{+d}:
      paged.other(m, d, Sv.Spirv.grown(Some{g}, Sv.Spirv.pages(d), 0, Md.Cap(most)), c, b, n0, n1)

def other.if(ok: Bool, +m: Mm.Buffers, +g: Nat, +most: U32, +c: U32, +b: Lo.Big(m), +n0: Off(U32.is_eq(c, 0)), +n1: Off(U32.is_eq(c, 1))) -> {Mm.Buffers.at(Su.Given.if(ok, m, g, most), c) == Mm.Buffers.at(m, c) : Mbu()}:
  match ok:
    case True{}:
      other.at(Mm.Buffers.at(m, 1), m, g, most, c, b, n0, n1)
    case False{}:
      {==}

def not.or(s: Bool) -> Yes(Bool.not(s) || s):
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def or.yes(s: Bool) -> Yes(s || True{}):
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def same(w: Bool, +r: Mu(), +q: Mu(), e: {r == q : Mu()}) -> Lo2.Two(w, r, q):
  match w:
    case False{}:
      Inr{e}
    case True{}:
      %e : Yes(Bool.not(Maybe.is_some(&2, U32, r)) || Maybe.is_some(&2, U32, _))
      not.or(Maybe.is_some(&2, U32, r))

def less(w: Bool, +r: Mu(), +q: Mu(), h: Lo2.Alt({r == None{} : Mu()}, {r == q : Mu()})) -> Lo2.Two(w, r, q):
  match w h:
    case False{} h0:
      h0
    case True{} Inl{e}:
      %Equal.sym(Mu(), r, None{}, e) : Yes(Bool.not(Maybe.is_some(&2, U32, _)) || Maybe.is_some(&2, U32, q))
      {==}
    case True{} Inr{e}:
      same(True{}, r, q, e)

# The memory: it has the same words, and is not shorter
def lt.more(a: Bool, +i: U32, +n: U32, +k: U32, +e: {U32.is_lt(i, n) == a : Bool}, +l: Yes(U32.is_le(n, k))) -> Lo2.Alt(Off(U32.is_lt(i, n)), K.P2(Yes(U32.is_lt(i, n)), Yes(U32.is_lt(i, k)))):
  match a:
    case False{}:
      Inl{e}
    case True{}:
      Inr{(e, Q.lt.le.trans(i, n, k, e, l))}

def Read.in(+a: Bool, +ws: Tt.Tree<Word(32n)>, +i: U32) -> Mu():
  Bool.pick(Mu(), a, Some{U32{Maybe.default(&2, Word(32n), Tt.Tree.get(Word(32n), ws, i), Word.zero(32n))}}, None{})

def read.more(h30: Bool, +a: Bool, +b: Bool, +ws: Tt.Tree<Word(32n)>, +i: U32, h: Lo2.Alt(Off(a), K.P2(Yes(a), Yes(b)))) -> Lo2.Alt({Read.in(h30 && a, ws, i) == None{} : Mu()}, {Read.in(h30 && a, ws, i) == Read.in(h30 && b, ws, i) : Mu()}):
  match h30 h:
    case False{} _:
      Inl{{==}}
    case True{} Inl{e}:
      Inl{(%Equal.sym(Bool, a, False{}, e) : {Read.in(_, ws, i) == None{} : Mu()}; {==})}
    case True{} Inr{Tuple{e, f}}:
      Inr{(%Equal.sym(Bool, a, True{}, e) : {Read.in(_, ws, i) == Read.in(b, ws, i) : Mu()}; (%Equal.sym(Bool, b, True{}, f) : {Read.in(True{}, ws, i) == Read.in(_, ws, i) : Mu()}; {==}))}

def mem.of(a: Mbu(), b: Mbu(), +i: U32, +x: U32, +y: U32, e: {Sa.Words.of(a) == Sa.Words.of(b) : Sa.Ws()}, sa: {W.Size.of(a) == Some{x} : Mu()}, sb: {W.Size.of(b) == Some{y} : Mu()}, +l: Yes(U32.is_le(x, y))) -> Lo2.Alt({Mz.Reads(a, i) == None{} : Mu()}, {Mz.Reads(a, i) == Mz.Reads(b, i) : Mu()}):
  match a b:
    case None{} _:
      Inl{{==}}
    case Some{Mm.Buffer{_, _, _}} None{}:
      K.none.some(U32, Lo2.Alt({Mz.Reads(a, i) == None{} : Mu()}, {Mz.Reads(a, i) == Mz.Reads(None{}, i) : Mu()}), y, sb)
    case Some{Mm.Buffer{+n, +ws, +cs}} Some{Mm.Buffer{+k, +zs, +ds}}:
      %K.some.inj(Tt.Tree<Word(32n)>, ws, zs, e) : Lo2.Alt({Mz.Reads(Some{Mm.Buffer{n, ws, cs}}, i) == None{} : Mu()}, {Mz.Reads(Some{Mm.Buffer{n, ws, cs}}, i) == Mz.Reads(Some{Mm.Buffer{k, _, ds}}, i) : Mu()})
      read.more(U32.is_lt(i, 1073741824), U32.is_lt(i, n), U32.is_lt(i, k), ws, i, lt.more(U32.is_lt(i, n), i, n, k, {==}, (%Equal.sym(U32, n, x, K.some.inj(U32, n, x, sa)) : Yes(U32.is_le(_, k)); (%Equal.sym(U32, k, y, K.some.inj(U32, k, y, sb)) : Yes(U32.is_le(x, _)); l))))

def mem(+two: Nat, +m: Mm.Buffers, +z: Mm.Buffers, +p: U32, +q: U32, +i: U32, +l: Yes(U32.is_le(p, q)), pm: F.Pages(m, 1, p), h: Fh.Hatted(two, m, z, q)) -> Lo2.Alt({Me.Read(m, 1, i) == None{} : Mu()}, {Me.Read(m, 1, i) == Me.Read(z, 1, i) : Mu()}):
  (+lp, sm) = pm
  (_, h1) = h
  (_, h2) = h1
  (pz, h3) = h2
  (+lq, sz) = pz
  (_, h4) = h3
  (_, h5) = h4
  (_, t) = h5
  mem.of(Mm.Buffers.at(m, 1), Mm.Buffers.at(z, 1), i, U32.mul(p, 16384), U32.mul(q, 16384), Equal.sym(Sa.Ws(), Sa.Words.of(Mm.Buffers.at(z, 1)), Sa.Words.of(Mm.Buffers.at(m, 1)), t), sm, sz, Fh.pages.le(p, q, lp, lq, l))

# Control
def hat.w34(+two: Nat, +m: Mm.Buffers, +z: Mm.Buffers, +q: U32, h: Fh.Hatted(two, m, z, q)) -> S.Control.is(z, 34, q):
  (_, h1) = h
  (a, _) = h1
  a

def hat.w35(+two: Nat, +m: Mm.Buffers, +z: Mm.Buffers, +q: U32, h: Fh.Hatted(two, m, z, q)) -> Sa.Is(z, m, 0, 35):
  (a, _) = h
  Fh.wo.not(m, z, 35, {==}, Sa.all.at(~Fh.Pr, ~Fh.Wo, Fh.Pr{m, z}, Sl.Slice.size(two), 35, a, {==}))

def there(w: Bool, +m: Mm.Buffers, +z: Mm.Buffers, +q: U32, +n: Off(Ls.Touch.pages(T.Touch{w, 0, 34})), +e: S.Control.is(z, 34, q)) -> Lo2.Two(w, Me.Read(m, 0, 34), Me.Read(z, 0, 34)):
  match w:
    case False{}:
      K.ft(Lo2.Two(False{}, Me.Read(m, 0, 34), Me.Read(z, 0, 34)), n)
    case True{}:
      %Equal.sym(Mu(), Me.Read(z, 0, 34), Some{q}, e) : Yes(Bool.not(Maybe.is_some(&2, U32, Me.Read(m, 0, 34))) || Maybe.is_some(&2, U32, _))
      or.yes(Bool.not(Maybe.is_some(&2, U32, Me.Read(m, 0, 34))))

def zero(a: Bool, c: Bool, +w: Bool, +i: U32, +two: Nat, +m: Mm.Buffers, +g: Nat, +most: U32, +q: U32, +ea: {U32.is_eq(i, 34) == a : Bool}, +ec: {U32.is_eq(i, 35) == c : Bool}, +b: Lo.Big(m), +h: Fh.Hatted(two, m, Su.Given(m, g, most), q), +n: Off(Ls.Touch.pages(T.Touch{w, 0, i}))) -> Lo2.Two(w, Me.Read(m, 0, i), Me.Read(Su.Given(m, g, most), 0, i)):
  match a c:
    case True{} _:
      %Equal.sym(U32, i, 34, Q.eq.of(i, 34, ea)) : Lo2.Two(w, Me.Read(m, 0, _), Me.Read(Su.Given(m, g, most), 0, _))
      there(w, m, Su.Given(m, g, most), q, (%Q.eq.of(i, 34, ea) : Off(Ls.Touch.pages(T.Touch{w, 0, _})); n), hat.w34(two, m, Su.Given(m, g, most), q, h))
    case False{} True{}:
      %Equal.sym(U32, i, 35, Q.eq.of(i, 35, ec)) : Lo2.Two(w, Me.Read(m, 0, _), Me.Read(Su.Given(m, g, most), 0, _))
      same(w, Me.Read(m, 0, 35), Me.Read(Su.Given(m, g, most), 0, 35), Equal.sym(Mu(), Me.Read(Su.Given(m, g, most), 0, 35), Me.Read(m, 0, 35), hat.w35(two, m, Su.Given(m, g, most), q, h)))
    case False{} False{}:
      same(w, Me.Read(m, 0, i), Me.Read(Su.Given(m, g, most), 0, i), Equal.sym(Mu(), Me.Read(Su.Given(m, g, most), 0, i), Me.Read(m, 0, i), Fa.given.if(Bool.not(Nat.is_eq(g, 0n)), m, g, most, i, b, ea, ec)))

def one(k0: Bool, k1: Bool, +w: Bool, +b: U32, +i: U32, +two: Nat, +m: Mm.Buffers, +g: Nat, +most: U32, +p: U32, +q: U32, +e0: {U32.is_eq(b, 0) == k0 : Bool}, +e1: {U32.is_eq(b, 1) == k1 : Bool}, +bg: Lo.Big(m), +l: Yes(U32.is_le(p, q)), +pm: F.Pages(m, 1, p), +h: Fh.Hatted(two, m, Su.Given(m, g, most), q), +n: Off(Ls.Touch.pages(T.Touch{w, b, i}))) -> Lo2.One(w, b, i, m, Su.Given(m, g, most)):
  match k0 k1:
    case True{} _:
      %Equal.sym(U32, b, 0, Q.eq.of(b, 0, e0)) : Lo2.One(w, _, i, m, Su.Given(m, g, most))
      zero(U32.is_eq(i, 34), U32.is_eq(i, 35), w, i, two, m, g, most, q, {==}, {==}, bg, h, (%Q.eq.of(b, 0, e0) : Off(Ls.Touch.pages(T.Touch{w, _, i})); n))
    case False{} True{}:
      %Equal.sym(U32, b, 1, Q.eq.of(b, 1, e1)) : Lo2.One(w, _, i, m, Su.Given(m, g, most))
      less(w, Me.Read(m, 1, i), Me.Read(Su.Given(m, g, most), 1, i), mem(two, m, Su.Given(m, g, most), p, q, i, l, pm, h))
    case False{} False{}:
      same(w, Me.Read(m, b, i), Me.Read(Su.Given(m, g, most), b, i), Equal.cong(Mbu(), Mu(), x => Mz.Reads(x, i), Mm.Buffers.at(m, b), Mm.Buffers.at(Su.Given(m, g, most), b), Equal.sym(Mbu(), Mm.Buffers.at(Su.Given(m, g, most), b), Mm.Buffers.at(m, b), other.if(Bool.not(Nat.is_eq(g, 0n)), m, g, most, b, bg, e0, e1))))

def agree(ts: T.Touches(), +two: Nat, +m: Mm.Buffers, +g: Nat, +most: U32, +p: U32, +q: U32, +bg: Lo.Big(m), +l: Yes(U32.is_le(p, q)), +pm: F.Pages(m, 1, p), +h: Fh.Hatted(two, m, Su.Given(m, g, most), q), n: Off(Ls.Touches.pages(ts))) -> Lo2.Agree(ts, m, Su.Given(m, g, most)):
  match ts:
    case Nil{}:
      Unit{}
    case Con{T.Touch{+w, +b, +i}, +rest}:
      +o = {Fo.or.offs(Ls.Touch.pages(T.Touch{w, b, i}), Ls.Touches.pages(rest), n) : K.P2(Off(Ls.Touch.pages(T.Touch{w, b, i})), Off(Ls.Touches.pages(rest)))}
      (one(U32.is_eq(b, 0), U32.is_eq(b, 1), w, b, i, two, m, g, most, p, q, {==}, {==}, bg, l, pm, h, K.p2.fst(Off(Ls.Touch.pages(T.Touch{w, b, i})), Off(Ls.Touches.pages(rest)), o)), agree(rest, two, m, g, most, p, q, bg, l, pm, h, K.p2.snd(Off(Ls.Touch.pages(T.Touch{w, b, i})), Off(Ls.Touches.pages(rest)), o)))

# The turn
# --------

def Extra(+ts: T.Touches()) -> T.Touches():
  Con{T.Touch{False{}, 0, 0}, Con{T.Touch{False{}, 0, 3}, ts}}

def big.after(+us: Tr.Vs(), +m: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +b: Lo.Big(m), +run: {Me.Code.run(Ma.Turn(), 0, 0, 0, us, m) == Some{Me.St{ws, m2}} : Maybe<&2, Me.St>}) -> Lo.Big(m2):
  Lo.big.move(m, m2, b, K.trans3(Mu(), W.Size(m2, 0), Tt.Tree.get(U32, Mz.Sizes(m2), 0), Tt.Tree.get(U32, Mz.Sizes(m), 0), W.Size(m, 0), Equal.sym(Mu(), Tt.Tree.get(U32, Mz.Sizes(m2), 0), W.Size(m2, 0), Mz.size.at(m2, 0)),
    Equal.cong(Tt.Tree<U32>, Mu(), x => Tt.Tree.get(U32, x, 0), Mz.Sizes(m2), Mz.Sizes(m), Th.sizes(Ma.Turn(), 0, 0, 0, us, m, Mz.Sizes(m), Me.St{ws, m2}, run, {==})), Mz.size.at(m, 0)))

def same.ask(+ws: Tr.Vs(), +m2: Mm.Buffers, +z2: Mm.Buffers, +b: Lo.Big(m2), +e0: Lo2.One(False{}, 0, 0, m2, z2), +e3: Lo2.One(False{}, 0, 3, m2, z2), +a: Yes(Su.Asks.of(Some{Me.St{ws, m2}}))) -> Yes(Su.Asks.of(Some{Me.St{ws, z2}})):
  +q = {Fb.asked.of(m2, b, K.and.r(U32.is_eq(Su.Var(ws, Ma.Run()), 0), Su.Question(m2), a)) : Fb.Asked(m2)}
  K.and.i(U32.is_eq(Su.Var(ws, Ma.Run()), 0), Su.Question(z2), K.and.l(U32.is_eq(Su.Var(ws, Ma.Run()), 0), Su.Question(m2), a),
    Fb.asked.to(z2, (Lo2.word.is(m2, z2, 0, 0, 4, e0, K.p2.fst(S.Control.is(m2, 0, 4), S.Control.is(m2, 3, 1), q)), Lo2.word.is(m2, z2, 0, 3, 1, e3, K.p2.snd(S.Control.is(m2, 0, 4), S.Control.is(m2, 3, 1), q)))))

def up.res(+us: Tr.Vs(), +m: Mm.Buffers, +z: Mm.Buffers, +ws: Tr.Vs(), +m2: Mm.Buffers, +ts: T.Touches(), +b: Lo.Big(m2), +a: Yes(Su.Asks.of(Some{Me.St{ws, m2}})), r: Lo2.Res(Extra(ts), Me.Code.run(Ma.Turn(), 0, 0, 0, us, z), Me.St{ws, m2})) -> Yes(Su.Asks(us, z)):
  (+z2, r1) = r
  (+e, r2) = r1
  (+e0, r3) = r2
  (+e3, _) = r3
  %Equal.sym(Maybe<&2, Me.St>, Me.Code.run(Ma.Turn(), 0, 0, 0, us, z), Some{Me.St{ws, z2}}, e) : Yes(Su.Asks.of(_))
  same.ask(ws, m2, z2, b, e0, e3, a)

def up.run(s: Maybe<&2, Me.St>, +us: Tr.Vs(), +two: Nat, +m: Mm.Buffers, +g: Nat, +most: U32, +p: U32, +q: U32, +bg: Lo.Big(m), +l: Yes(U32.is_le(p, q)), +pm: F.Pages(m, 1, p), +h: Fh.Hatted(two, m, Su.Given(m, g, most), q), +n: Off(Ls.Touches.pages(Su.Turn.touches(us, m))), +e: {Me.Code.run(Ma.Turn(), 0, 0, 0, us, m) == s : Maybe<&2, Me.St>}, +a: Yes(Su.Asks.of(s))) -> Yes(Su.Asks(us, Su.Given(m, g, most))):
  match s:
    case None{}:
      K.ff(Yes(Su.Asks(us, Su.Given(m, g, most))), a)
    case Some{Me.St{+ws, +m2}}:
      +ts = Su.Turn.touches(us, m)
      up.res(us, m, Su.Given(m, g, most), ws, m2, ts, big.after(us, m, ws, m2, bg, e), a, Lo2.code(Ma.Turn(), 0, 0, 0, us, Extra(ts), m, Su.Given(m, g, most), Me.St{ws, m2}, e, Tl.subs.more(ts, T.Touch{False{}, 0, 0}, Con{T.Touch{False{}, 0, 3}, ts}, Tl.subs.more(ts, T.Touch{False{}, 0, 3}, ts, Tl.subs.all(ts))),
        agree(Extra(ts), two, m, g, most, p, q, bg, l, pm, h, n)))

# LEMMA
def up(+us: Tr.Vs(), +two: Nat, +m: Mm.Buffers, +g: Nat, +most: U32, +p: U32, +q: U32, +bg: Lo.Big(m), +l: Yes(U32.is_le(p, q)), +pm: F.Pages(m, 1, p), +h: Fh.Hatted(two, m, Su.Given(m, g, most), q), +n: Off(Ls.Touches.pages(Su.Turn.touches(us, m))), +a: Yes(Su.Asks(us, m))) -> Yes(Su.Asks(us, Su.Given(m, g, most))):
  up.run(Me.Code.run(Ma.Turn(), 0, 0, 0, us, m), us, two, m, g, most, p, q, bg, l, pm, h, n, {==}, a)

# The other way
# -------------

def if.mk(s: Bool, +w: Bool, +b: U32, +i: U32, +two: Nat, +m: Mm.Buffers, +g: Nat, +most: U32, +p: U32, +q: U32, +es: {Ls.Touch.pages(T.Touch{w, b, i}) == s : Bool}, +bg: Lo.Big(m), +l: Yes(U32.is_le(p, q)), +pm: F.Pages(m, 1, p), +h: Fh.Hatted(two, m, Su.Given(m, g, most), q)) -> Sh2.If(s, Lo2.One(w, b, i, m, Su.Given(m, g, most))):
  match s:
    case True{}:
      Unit{}
    case False{}:
      one(U32.is_eq(b, 0), U32.is_eq(b, 1), w, b, i, two, m, g, most, p, q, {==}, {==}, bg, l, pm, h, es)

def agree.all(ts: T.Touches(), +two: Nat, +m: Mm.Buffers, +g: Nat, +most: U32, +p: U32, +q: U32, +bg: Lo.Big(m), +l: Yes(U32.is_le(p, q)), +pm: F.Pages(m, 1, p), +h: Fh.Hatted(two, m, Su.Given(m, g, most), q)) -> Sh2.Agree(ts, m, Su.Given(m, g, most)):
  match ts:
    case Nil{}:
      Unit{}
    case Con{T.Touch{+w, +b, +i}, +rest}:
      (if.mk(Ls.Touch.pages(T.Touch{w, b, i}), w, b, i, two, m, g, most, p, q, {==}, bg, l, pm, h), agree.all(rest, two, m, g, most, p, q, bg, l, pm, h))

def blind.of(a: Bool, b: Bool, n: Off(a), h: Yes(a || b)) -> Yes(b && Bool.not(a)):
  match a b:
    case True{} _:
      K.ft(Yes(b && False{}), n)
    case False{} True{}:
      {==}
    case False{} False{}:
      h

# LEMMA
def down(+us: Tr.Vs(), +two: Nat, +m: Mm.Buffers, +g: Nat, +most: U32, +p: U32, +q: U32, +bg: Lo.Big(m), +l: Yes(U32.is_le(p, q)), +pm: F.Pages(m, 1, p), +h: Fh.Hatted(two, m, Su.Given(m, g, most), q), +lk: Yes(Su.Looks(us, m)), +n: Off(Ls.Touches.pages(Su.Turn.touches(us, Su.Given(m, g, most))))) -> Yes(Su.Blind(us, m)):
  +ts = Su.Turn.touches(us, m)
  +r = {Sh2.code(Ma.Turn(), 0, 0, 0, us, ts, m, Su.Given(m, g, most), n, Tl.subs.all(ts), agree.all(ts, two, m, g, most, p, q, bg, l, pm, h)) : Sh2.Out(ts, ts, Me.Code.run(Ma.Turn(), 0, 0, 0, us, m), Me.Code.run(Ma.Turn(), 0, 0, 0, us, Su.Given(m, g, most)))}
  blind.of(Ls.Touches.pages(ts), Su.Asks(us, m), K.p2.fst(Sh2.Calm(ts), Lo2.Alt({Me.Code.run(Ma.Turn(), 0, 0, 0, us, m) == None{} : Maybe<&2, Me.St>}, Sh2.Both(ts, Me.Code.run(Ma.Turn(), 0, 0, 0, us, m), Me.Code.run(Ma.Turn(), 0, 0, 0, us, Su.Given(m, g, most)))), r), lk)
