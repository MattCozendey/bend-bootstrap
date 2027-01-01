# What a pass in the call leaves of the links
# ===========================================
#
# As ./lanes_shows_same.bend, for a lane that goes on in its call: the links 96 to 99 are those of the machine and may change, and frames may be noted since the call. LEMMA words: so the words of the task hold on both views.
# LEMMA out: two views have these links the same after the save, when they have them before it and the variables of the lane (Vars.same) are the same.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_steps.bend as T
import ./lanes_save_sees.bend as Sv
import ./lanes_known_on.bend as Ko
import ./lanes_saves_on.bend as So
import ./lanes_start_saved.bend as Ns
import ./lanes_shows_same.bend as Sh
import ./lanes_inside_links.bend as Il
import ./lanes_save_plain.bend as Sp
import ../../Machine/proofs/park_words.bend as Pw
import ./lanes_run_sizes.bend as Ra

def Bs() -> Data:
  Mm.Buffers

def Mu() -> Data:
  Maybe<&2, U32>

def Vs() -> Data:
  List<&2, U32>

# those that the task reads
def Links() -> List<&2, U32>:
  [47, 17, 119, 104, 103, 102, 49, 55, 44, 45, 20, 21, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 89, 123]

def Ls(+two: Nat, +v: Bs(), +u: Bs()) -> Data:
  Sh.Same(Links(), two, v, u)

def link(+q: U32, +x: U32, +two: Nat, +v: Bs(), +u: Bs(), +s: Ls(two, v, u), +w: {Bt.Numbers.has(Links(), q) == True{} : Bool}, h: S.Link.is(v, two, q, x)) -> S.Link.is(u, two, q, x):
  Equal.trans(Mu(), S.Link(u, two, q), S.Link(v, two, q), Some{x}, Sh.at(Links(), q, two, v, u, s, w), h)

# The clauses
# -----------

def own.at(o: Maybe<&2, S.Own>, +two: Nat, +v: Bs(), +u: Bs(), +s: Ls(two, v, u), h: S.Own.at(o, v, two)) -> S.Own.at(o, u, two):
  match o h:
    case None{} _:
      Unit{}
    case Some{S.Own{+id, _, _}} Tuple{a, Tuple{b, c}}:
      (link(64, S.Bytes(id), two, v, u, s, {==}, a), (link(65, 3, two, v, u, s, {==}, b), link(G.At.own(), S.Bytes(id), two, v, u, s, {==}, c)))

def place(o: Maybe<&2, S.Own>, +two: Nat, +v: Bs(), +u: Bs(), +s: Ls(two, v, u), h: N.Own.place(o, v, two)) -> N.Own.place(o, u, two):
  match o h:
    case None{} a:
      link(G.At.park(), 0, two, v, u, s, {==}, a)
    case Some{_} a:
      link(G.At.echo(), 0, two, v, u, s, {==}, a)

def ready(+two: Nat, +v: Bs(), +u: Bs(), +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +said: List<&2, Nat>, +s: Ls(two, v, u), h: N.Ready.of(v, two, own, es, said)) -> N.Ready.of(u, two, own, es, said):
  match h:
    case (+rs, (a, b)):
      (rs, (link(G.At.ready(), rs, two, v, u, s, {==}, a), b))

def alt(+two: Nat, +v: Bs(), +u: Bs(), +s: Ls(two, v, u), +c: Nat, +x: U32, h: Gc.Alt({x == Gr.U(c) : U32}, Gc.And({c == N.Offers.most() : Nat}, Hp.Ex(U32, y => Gc.And(S.Link.is(v, two, 20, y), Gc.And(S.Yes(U32.is_le(8, x)), S.Yes(U32.is_le(x, y)))))))) ->
  Gc.Alt({x == Gr.U(c) : U32}, Gc.And({c == N.Offers.most() : Nat}, Hp.Ex(U32, y => Gc.And(S.Link.is(u, two, 20, y), Gc.And(S.Yes(U32.is_le(8, x)), S.Yes(U32.is_le(x, y))))))):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{(a, (+y, (b, c)))}:
      Inr{(a, (y, (link(20, y, two, v, u, s, {==}, b), c)))}

def count(+two: Nat, +v: Bs(), +u: Bs(), +o: Nat, +es: List<&2, S.Entry>, +s: Ls(two, v, u), h: N.Entries.count(v, two, o, es)) -> N.Entries.count(u, two, o, es):
  match h:
    case (+ds, (+os, (a, (b, (c, (d, (e, (+x, (f, g))))))))):
      (ds, (os, (a, (b, (c, (d, (link(44, Gr.U(Nat.add(o, List.length(&2, S.Entry, ds))), two, v, u, s, {==}, e), (x, (link(45, x, two, v, u, s, {==}, f), alt(two, v, u, s, Nat.add(o, List.length(&2, S.Entry, es)), x, g))))))))))

def join(+two: Nat, +v: Bs(), +u: Bs(), +c: Ss.Call, +own: Bool, +fs: List<&2, S.Frames()>, +s: Ls(two, v, u), h: N.Join.now(v, two, c, own, fs)) -> N.Join.now(u, two, c, own, fs):
  match h:
    case Inl{(a, ((+x, (b, (d, e))), f))}:
      Inl{(link(21, 1, two, v, u, s, {==}, a), ((x, (link(20, x, two, v, u, s, {==}, b), (link(44, x, two, v, u, s, {==}, d), e))), f))}
    case Inr{(a, b)}:
      Inr{(link(21, 0, two, v, u, s, {==}, a), b)}

def given(+two: Nat, +v: Bs(), +u: Bs(), +es: List<&2, S.Entry>, +s: Ls(two, v, u), h: N.Join.given(v, two, es)) -> N.Join.given(u, two, es):
  match h:
    case Inl{x}:
      Inl{link(21, 0, two, v, u, s, {==}, x)}
    case Inr{y}:
      Inr{y}

# the two words of an offer
def Entry(+two: Nat, +v: Bs(), +u: Bs(), +i: U32) -> Data:
  Gc.And({S.Link(u, two, i) == S.Link(v, two, i) : Mu()}, {S.Link(u, two, U32.inc(i)) == S.Link(v, two, U32.inc(i)) : Mu()})

def Entries(n: Nat, +two: Nat, +v: Bs(), +u: Bs(), +i: U32) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Gc.And(Entry(two, v, u, i), Entries(p, two, v, u, U32.add(i, 2)))

def one(+i: U32, +two: Nat, +v: Bs(), +u: Bs(), +s: Ls(two, v, u), +a: {Bt.Numbers.has(Links(), i) == True{} : Bool}, +b: {Bt.Numbers.has(Links(), U32.inc(i)) == True{} : Bool}) -> Entry(two, v, u, i):
  (Sh.at(Links(), i, two, v, u, s, a), Sh.at(Links(), U32.inc(i), two, v, u, s, b))

# from 64 or 66 on
def eight(o: Maybe<&2, S.Own>, +two: Nat, +v: Bs(), +u: Bs(), +s: Ls(two, v, u)) -> Entries(Nat.sub(8n, S.Own.count(o)), two, v, u, Gr.U(Nat.add(64n, Nat.double(S.Own.count(o))))):
  match o:
    case None{}:
      (one(64, two, v, u, s, {==}, {==}), (one(66, two, v, u, s, {==}, {==}), (one(68, two, v, u, s, {==}, {==}), (one(70, two, v, u, s, {==}, {==}), (one(72, two, v, u, s, {==}, {==}), (one(74, two, v, u, s, {==}, {==}), (one(76, two, v, u, s, {==}, {==}), (one(78, two, v, u, s, {==}, {==}), Unit{}))))))))
    case Some{_}:
      (one(66, two, v, u, s, {==}, {==}), (one(68, two, v, u, s, {==}, {==}), (one(70, two, v, u, s, {==}, {==}), (one(72, two, v, u, s, {==}, {==}), (one(74, two, v, u, s, {==}, {==}), (one(76, two, v, u, s, {==}, {==}), (one(78, two, v, u, s, {==}, {==}), Unit{})))))))

def is.of(+two: Nat, +v: Bs(), +u: Bs(), +i: U32, +x: U32, e: {S.Link(u, two, i) == S.Link(v, two, i) : Mu()}, h: S.Link.is(v, two, i, x)) -> S.Link.is(u, two, i, x):
  Equal.trans(Mu(), S.Link(u, two, i), S.Link(v, two, i), Some{x}, e, h)

def offers(es: List<&2, S.Entry>, +n: Nat, +two: Nat, +v: Bs(), +u: Bs(), +i: U32, l: Gc.Le(List.length(&2, S.Entry, es), n), s: Entries(n, two, v, u, i), h: S.Offers.at(es, v, two, i)) -> S.Offers.at(es, u, two, i):
  match es n l s h:
    case Nil{} _ _ _ _:
      Unit{}
    case Con{+x, +rest} 0n l _ _:
      K.ff(S.Offers.at(Con{x, rest}, u, two, i), l)
    case Con{S.Entry.closed{+a, +b}, +rest} 1n+p l Tuple{Tuple{e1, e2}, more} Tuple{Tuple{h1, h2}, g}:
      ((is.of(two, v, u, i, 0, e1, h1), is.of(two, v, u, U32.inc(i), 4, e2, h2)), offers(rest, p, two, v, u, U32.add(i, 2), l, more, g))
    case Con{S.Entry{+id, +o, +ph, +fs}, +rest} 1n+p l Tuple{Tuple{e1, e2}, more} Tuple{Tuple{h1, h2}, g}:
      ((is.of(two, v, u, i, S.Bytes(id), e1, h1), is.of(two, v, u, U32.inc(i), S.Phase.number(ph), e2, h2)), offers(rest, p, two, v, u, U32.add(i, 2), l, more, g))

def most(+v: Bs(), +two: Nat, +o: Nat, +es: List<&2, S.Entry>, h: N.Entries.count(v, two, o, es)) -> Gc.Le(Nat.add(o, List.length(&2, S.Entry, es)), 8n):
  match h:
    case (_, (_, (_, (_, (_, (d, _)))))):
      d

def rest.le(o: Maybe<&2, S.Own>, +n: Nat, h: Gc.Le(Nat.add(S.Own.count(o), n), 8n)) -> Gc.Le(n, Nat.sub(8n, S.Own.count(o))):
  match o:
    case None{}:
      h
    case Some{_}:
      h

def words(+own: Maybe<&2, S.Own>, +c: Ss.Call, +w: Nt.Wd, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +ys: N.Halfs(), +two: Nat, +v: Bs(), +u: Bs(), cs: S.Cells, +p: S.Space, +s: Ls(two, v, u), h: N.Task.words(own, c, w, es, xs, ys, v, two, cs, p)) -> N.Task.words(own, c, w, es, xs, ys, u, two, cs, p):
  match cs h:
    case S.Cells{+m, +shown, _, _} Tuple{+a, Tuple{b, Tuple{d, Tuple{e, Tuple{Tuple{f, f2}, g}}}}}:
      (count(two, v, u, S.Own.count(own), es, s, a), (link(20, Gr.U(Nat.add(N.Task.count(own, es, xs), List.length(&2, N.Half, ys))), two, v, u, s, {==}, b), (own.at(own, two, v, u, s, d),
        (offers(es, Nat.sub(8n, S.Own.count(own)), two, v, u, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own)))), rest.le(own, List.length(&2, S.Entry, es), most(v, two, S.Own.count(own), es, a)), eight(own, two, v, u, s), e),
          ((join(two, v, u, c, S.Call.is_own(own, c), S.Watched.own(own, S.Call.is_own(own, c), S.Watched.entries(es, S.Watched.noted(xs))), s, f), given(two, v, u, es, s, f2)), g)))))

# After the save
# --------------

def Var.same(+vs: Vs(), +ws: Vs(), +i: U32) -> Data:
  {T.D(ws, i) == T.D(vs, i) : U32}

# the variables that the save writes, but for those of the machine and the word of a guess
def Vars.same(+vs: Vs(), +ws: Vs()) -> Data:
  Gc.And(Gc.And(Var.same(vs, ws, G.Ready()), Gc.And(Var.same(vs, ws, G.Ent()), Var.same(vs, ws, G.Join()))), Gc.And(Var.same(vs, ws, G.Fc()), Var.same(vs, ws, G.Ripe())))

# the first call that is not offered
def rec(m: Nat, +two: Nat, +v: Bs(), +u: Bs(), +l: Gc.Le(1n+m, 8n), +s: Ls(two, v, u)) -> {S.Link(u, two, Gr.U(Nat.add(64n, Nat.double(m)))) == S.Link(v, two, Gr.U(Nat.add(64n, Nat.double(m)))) : Mu()}:
  match m:
    case 0n:
      Sh.at(Links(), 64, two, v, u, s, {==})
    case 1n:
      Sh.at(Links(), 66, two, v, u, s, {==})
    case 2n:
      Sh.at(Links(), 68, two, v, u, s, {==})
    case 3n:
      Sh.at(Links(), 70, two, v, u, s, {==})
    case 4n:
      Sh.at(Links(), 72, two, v, u, s, {==})
    case 5n:
      Sh.at(Links(), 74, two, v, u, s, {==})
    case 6n:
      Sh.at(Links(), 76, two, v, u, s, {==})
    case 7n:
      Sh.at(Links(), 78, two, v, u, s, {==})
    case 8n+p:
      K.ff({S.Link(u, two, Gr.U(Nat.add(64n, Nat.double(8n+p)))) == S.Link(v, two, Gr.U(Nat.add(64n, Nat.double(8n+p)))) : Mu()}, l)

def rec.read(+two: Nat, +v: Bs(), +u: Bs(), +m: Nat, +l: Gc.Le(1n+m, 8n), +s: Ls(two, v, u)) -> {Me.Read(u, 0, So.At.rec(two, Gr.U(m))) == Me.Read(v, 0, So.At.rec(two, Gr.U(m))) : Mu()}:
  %So.rec.link(two, m, K.le.trans(m, 1n+m, 8n, K.le.succ(m, m, K.le.refl(m)), l)) : {Me.Read(u, 0, _) == Me.Read(v, 0, _) : Mu()}
  rec(m, two, v, u, l, s)

# the values that the save looks at, when fc calls are offered and the one of number ripe is not
def Over.of(+fc: U32, +ripe: U32, +two: Nat, +v: Bs()) -> Bool:
  Bool.and(Bool.and(U32.is_lt(fc, ripe), U32.is_lt(fc, 8)), U32.is_eq(Pw.Val(Me.Read(v, 0, So.At.rec(two, fc))), 0))

def over.at(+fc: U32, +two: Nat, +v: Bs(), +u: Bs(), +s: Ls(two, v, u), +l: {U32.is_lt(fc, 8) == True{} : Bool}) -> {Me.Read(u, 0, So.At.rec(two, fc)) == Me.Read(v, 0, So.At.rec(two, fc)) : Mu()}:
  %Ra.as.nat(fc) : {Me.Read(u, 0, So.At.rec(two, _)) == Me.Read(v, 0, So.At.rec(two, _)) : Mu()}
  rec.read(two, v, u, U32.to_nat(fc), K.lt.le(U32.to_nat(fc), 8n, Q.lt.nat(fc, 8, l)), s)

def over(b: Bool, +fc: U32, +ripe: U32, +two: Nat, +v: Bs(), +u: Bs(), +s: Ls(two, v, u), +e: {Bool.and(U32.is_lt(fc, ripe), U32.is_lt(fc, 8)) == b : Bool}) -> {Over.of(fc, ripe, two, u) == Over.of(fc, ripe, two, v) : Bool}:
  match b:
    case True{}:
      Equal.cong(Mu(), Bool, m => Bool.and(Bool.and(U32.is_lt(fc, ripe), U32.is_lt(fc, 8)), U32.is_eq(Pw.Val(m), 0)), Me.Read(u, 0, So.At.rec(two, fc)), Me.Read(v, 0, So.At.rec(two, fc)), over.at(fc, two, v, u, s, K.and.r(U32.is_lt(fc, ripe), U32.is_lt(fc, 8), e)))
    case False{}:
      %Equal.sym(Bool, Bool.and(U32.is_lt(fc, ripe), U32.is_lt(fc, 8)), False{}, e) : {Bool.and(_, U32.is_eq(Pw.Val(Me.Read(u, 0, So.At.rec(two, fc))), 0)) == Bool.and(_, U32.is_eq(Pw.Val(Me.Read(v, 0, So.At.rec(two, fc))), 0)) : Bool}
      {==}

def Fc.of(+fc: U32, +ripe: U32, +two: Nat, +v: Bs()) -> U32:
  Sp.Fc.now(Over.of(fc, ripe, two, v), fc)

def fc.same(+vs: Vs(), +ws: Vs(), +two: Nat, +v: Bs(), +u: Bs(), +s: Ls(two, v, u), +ef: Var.same(vs, ws, G.Fc()), +er: Var.same(vs, ws, G.Ripe())) -> {So.Fc.on(two, ws, u) == So.Fc.on(two, vs, v) : U32}:
  +f = T.D(vs, G.Fc())
  +r = T.D(vs, G.Ripe())
  %Equal.sym(U32, T.D(ws, G.Fc()), f, ef) : {Fc.of(_, T.D(ws, G.Ripe()), two, u) == Fc.of(f, r, two, v) : U32}
  %Equal.sym(U32, T.D(ws, G.Ripe()), r, er) : {Fc.of(f, _, two, u) == Fc.of(f, r, two, v) : U32}
  Equal.cong(Bool, U32, b => Sp.Fc.now(b, f), Over.of(f, r, two, u), Over.of(f, r, two, v), over(Bool.and(U32.is_lt(f, r), U32.is_lt(f, 8)), f, r, two, v, u, s, {==}))

def Link.out(+vs: Vs(), +ws: Vs(), +two: Nat, +v: Bs(), +u: Bs(), +q: U32) -> Data:
  {S.Link(So.Out(two, ws, u), two, q) == S.Link(So.Out(two, vs, v), two, q) : Mu()}

def plain(+vs: Vs(), +ws: Vs(), +two: Nat, +v: Bs(), +u: Bs(), +q: Nat, +sv: So.Sized(two, v), +su: So.Sized(two, u), +l: Gc.Le(1n+q, 128n), +o: Sv.Other(Gr.U(q)), +s: Ls(two, v, u), +h: {Bt.Numbers.has(Links(), Gr.U(q)) == True{} : Bool}) -> Link.out(vs, ws, two, v, u, Gr.U(q)):
  Equal.trans(Mu(), S.Link(So.Out(two, ws, u), two, Gr.U(q)), S.Link(u, two, Gr.U(q)), S.Link(So.Out(two, vs, v), two, Gr.U(q)), Ns.stays(two, ws, u, q, su, l, o),
    Equal.trans(Mu(), S.Link(u, two, Gr.U(q)), S.Link(v, two, Gr.U(q)), S.Link(So.Out(two, vs, v), two, Gr.U(q)), Sh.at(Links(), Gr.U(q), two, v, u, s, h), Equal.sym(Mu(), S.Link(So.Out(two, vs, v), two, Gr.U(q)), S.Link(v, two, Gr.U(q)), Ns.stays(two, vs, v, q, sv, l, o))))

def value(+vs: Vs(), +ws: Vs(), +two: Nat, +v: Bs(), +u: Bs(), +q: U32, +x: U32, +y: U32, e: {y == x : U32}, a: S.Link.is(So.Out(two, vs, v), two, q, x), b: S.Link.is(So.Out(two, ws, u), two, q, y)) -> Link.out(vs, ws, two, v, u, q):
  Equal.trans(Mu(), S.Link(So.Out(two, ws, u), two, q), Some{y}, S.Link(So.Out(two, vs, v), two, q), b, Equal.trans(Mu(), Some{y}, Some{x}, S.Link(So.Out(two, vs, v), two, q), Equal.cong(U32, Mu(), z => Some{z}, y, x, e), Equal.sym(Mu(), S.Link(So.Out(two, vs, v), two, q), Some{x}, a)))

# LEMMA
def out(+vs: Vs(), +ws: Vs(), +two: Nat, +v: Bs(), +u: Bs(), +sv: So.Sized(two, v), +su: So.Sized(two, u), +s: Ls(two, v, u), e: Vars.same(vs, ws)) -> Ls(two, So.Out(two, vs, v), So.Out(two, ws, u)):
  match e:
    case Tuple{Tuple{+e1, Tuple{+e2, +e3}}, Tuple{+e4, +e5}}:
      +a = Ns.written(two, vs, v, sv)
      +b = Ns.written(two, ws, u, su)
      (plain(vs, ws, two, v, u, 47n, sv, su, {==}, Ns.six(47, {==}, {==}, {==}, {==}, {==}, {==}), s, {==}),
        (plain(vs, ws, two, v, u, 17n, sv, su, {==}, Ns.six(17, {==}, {==}, {==}, {==}, {==}, {==}), s, {==}),
        (plain(vs, ws, two, v, u, 119n, sv, su, {==}, Ns.six(119, {==}, {==}, {==}, {==}, {==}, {==}), s, {==}),
        (plain(vs, ws, two, v, u, 104n, sv, su, {==}, Ns.six(104, {==}, {==}, {==}, {==}, {==}, {==}), s, {==}),
        (value(vs, ws, two, v, u, 103, T.D(vs, G.Ready()), T.D(ws, G.Ready()), e1, Ns.six.ready(two, vs, v, a), Ns.six.ready(two, ws, u, b)),
        (plain(vs, ws, two, v, u, 102n, sv, su, {==}, Ns.six(102, {==}, {==}, {==}, {==}, {==}, {==}), s, {==}),
        (plain(vs, ws, two, v, u, 49n, sv, su, {==}, Ns.six(49, {==}, {==}, {==}, {==}, {==}, {==}), s, {==}),
        (plain(vs, ws, two, v, u, 55n, sv, su, {==}, Ns.six(55, {==}, {==}, {==}, {==}, {==}, {==}), s, {==}),
        (value(vs, ws, two, v, u, 44, So.Fc.on(two, vs, v), So.Fc.on(two, ws, u), fc.same(vs, ws, two, v, u, s, e4, e5), Ns.six.fc(two, vs, v, a), Ns.six.fc(two, ws, u, b)),
        (value(vs, ws, two, v, u, 45, T.D(vs, G.Ripe()), T.D(ws, G.Ripe()), e5, Ns.six.ripe(two, vs, v, a), Ns.six.ripe(two, ws, u, b)),
        (value(vs, ws, two, v, u, 20, T.D(vs, G.Ent()), T.D(ws, G.Ent()), e2, Ns.six.ent(two, vs, v, a), Ns.six.ent(two, ws, u, b)),
        (value(vs, ws, two, v, u, 21, T.D(vs, G.Join()), T.D(ws, G.Join()), e3, Ns.six.join(two, vs, v, a), Ns.six.join(two, ws, u, b)),
        (plain(vs, ws, two, v, u, 64n, sv, su, {==}, Ns.six(64, {==}, {==}, {==}, {==}, {==}, {==}), s, {==}),
        (plain(vs, ws, two, v, u, 65n, sv, su, {==}, Ns.six(65, {==}, {==}, {==}, {==}, {==}, {==}), s, {==}),
        (plain(vs, ws, two, v, u, 66n, sv, su, {==}, Ns.six(66, {==}, {==}, {==}, {==}, {==}, {==}), s, {==}),
        (plain(vs, ws, two, v, u, 67n, sv, su, {==}, Ns.six(67, {==}, {==}, {==}, {==}, {==}, {==}), s, {==}),
        (plain(vs, ws, two, v, u, 68n, sv, su, {==}, Ns.six(68, {==}, {==}, {==}, {==}, {==}, {==}), s, {==}),
        (plain(vs, ws, two, v, u, 69n, sv, su, {==}, Ns.six(69, {==}, {==}, {==}, {==}, {==}, {==}), s, {==}),
        (plain(vs, ws, two, v, u, 70n, sv, su, {==}, Ns.six(70, {==}, {==}, {==}, {==}, {==}, {==}), s, {==}),
        (plain(vs, ws, two, v, u, 71n, sv, su, {==}, Ns.six(71, {==}, {==}, {==}, {==}, {==}, {==}), s, {==}),
        (plain(vs, ws, two, v, u, 72n, sv, su, {==}, Ns.six(72, {==}, {==}, {==}, {==}, {==}, {==}), s, {==}),
        (plain(vs, ws, two, v, u, 73n, sv, su, {==}, Ns.six(73, {==}, {==}, {==}, {==}, {==}, {==}), s, {==}),
        (plain(vs, ws, two, v, u, 74n, sv, su, {==}, Ns.six(74, {==}, {==}, {==}, {==}, {==}, {==}), s, {==}),
        (plain(vs, ws, two, v, u, 75n, sv, su, {==}, Ns.six(75, {==}, {==}, {==}, {==}, {==}, {==}), s, {==}),
        (plain(vs, ws, two, v, u, 76n, sv, su, {==}, Ns.six(76, {==}, {==}, {==}, {==}, {==}, {==}), s, {==}),
        (plain(vs, ws, two, v, u, 77n, sv, su, {==}, Ns.six(77, {==}, {==}, {==}, {==}, {==}, {==}), s, {==}),
        (plain(vs, ws, two, v, u, 78n, sv, su, {==}, Ns.six(78, {==}, {==}, {==}, {==}, {==}, {==}), s, {==}),
        (plain(vs, ws, two, v, u, 79n, sv, su, {==}, Ns.six(79, {==}, {==}, {==}, {==}, {==}, {==}), s, {==}),
        (plain(vs, ws, two, v, u, 89n, sv, su, {==}, Ns.six(89, {==}, {==}, {==}, {==}, {==}, {==}), s, {==}),
        (plain(vs, ws, two, v, u, 123n, sv, su, {==}, Ns.six(123, {==}, {==}, {==}, {==}, {==}, {==}), s, {==}),
        Unit{}))))))))))))))))))))))))))))))

# LEMMA. All links are the same
def of.links(+two: Nat, +v: Bs(), +u: Bs(), +h: Il.Links(two, v, u)) -> Ls(two, v, u):
  (Il.link(two, v, u, 47n, Inl{{==}}, h), (Il.link(two, v, u, 17n, Inl{{==}}, h), (Il.link(two, v, u, 119n, Inr{(19n, ({==}, {==}))}, h), (Il.link(two, v, u, 104n, Inr{(4n, ({==}, {==}))}, h), (Il.link(two, v, u, 103n, Inr{(3n, ({==}, {==}))}, h), (Il.link(two, v, u, 102n, Inr{(2n, ({==}, {==}))}, h), (Il.link(two, v, u, 49n, Inl{{==}}, h), (Il.link(two, v, u, 55n, Inl{{==}}, h), (Il.link(two, v, u, 44n, Inl{{==}}, h), (Il.link(two, v, u, 45n, Inl{{==}}, h), (Il.link(two, v, u, 20n, Inl{{==}}, h), (Il.link(two, v, u, 21n, Inl{{==}}, h), (Il.link(two, v, u, 64n, Inl{{==}}, h), (Il.link(two, v, u, 65n, Inl{{==}}, h), (Il.link(two, v, u, 66n, Inl{{==}}, h), (Il.link(two, v, u, 67n, Inl{{==}}, h), (Il.link(two, v, u, 68n, Inl{{==}}, h), (Il.link(two, v, u, 69n, Inl{{==}}, h), (Il.link(two, v, u, 70n, Inl{{==}}, h), (Il.link(two, v, u, 71n, Inl{{==}}, h), (Il.link(two, v, u, 72n, Inl{{==}}, h), (Il.link(two, v, u, 73n, Inl{{==}}, h), (Il.link(two, v, u, 74n, Inl{{==}}, h), (Il.link(two, v, u, 75n, Inl{{==}}, h), (Il.link(two, v, u, 76n, Inl{{==}}, h), (Il.link(two, v, u, 77n, Inl{{==}}, h), (Il.link(two, v, u, 78n, Inl{{==}}, h), (Il.link(two, v, u, 79n, Inl{{==}}, h), (Il.link(two, v, u, 89n, Inl{{==}}, h), (Il.link(two, v, u, 123n, Inr{(23n, ({==}, {==}))}, h), Unit{}))))))))))))))))))))))))))))))
