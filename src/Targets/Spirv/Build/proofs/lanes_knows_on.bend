# After a turn that changes no entry of the lane
# ==============================================
#
# LEMMA knows: L.Knows of ./lanes_lane.bend holds after a pass that sets none of the variables in it, and leaves the few words that it speaks of. For any kind of turn. LEMMA watches: so does L.Watches, when the entries, the watched
# frame and its phase stay. LEMMA value: a turn that writes only a value in its frames leaves all these words.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/floats/numbers.bend as Fn
import ./lanes_state.bend as S
import ./lanes_now.bend as Nw
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_lane.bend as L
import ./lanes_main.bend as M
import ./lanes_turn_end.bend as Te
import ./lanes_pops_turn.bend as Pt
import ./lanes_known_on.bend as Ko

def Vs() -> Data:
  List<&2, U32>

# The variables
# -------------

# the pass sets none of is
def Nos(qs: Vs(), +js: Vs()) -> Data:
  match qs:
    case Nil{}:
      Unit
    case Con{+i, rest}:
      Gc.And({Bt.Numbers.has(js, i) == False{} : Bool}, Nos(rest, js))

def Wants.vars() -> Vs():
  [G.Allowed(), G.Mode(), G.Wish(), G.Early.var(), G.Flat()]

def var(+x: Me.St, +y: Me.St, +js: Vs(), +i: U32, +a: U32, +r: Le.Room(C.St.vs(x)), +j: J.Sets(C.St.vs(x), C.St.vs(y), js), +no: {Bt.Numbers.has(js, i) == False{} : Bool}, h: L.Var(x, i, a)) -> L.Var(y, i, a):
  T.sets.stay(C.St.vs(x), C.St.vs(y), js, i, a, r, no, j, h)

# what a lane wants. l: the lane. The first one reads whether there is a checkpoint, and whether there are arrays
def Asks(l: Nat, +tw: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  L.Either.lane(l, Gc.And({S.Link(cs, tw, G.At.ground()) == S.Link(bs, tw, G.At.ground()) : Maybe<&2, U32>}, {Me.Read(cs, 2, 0) == Me.Read(bs, 2, 0) : Maybe<&2, U32>}), Unit)

def alt.var(+x: Me.St, +y: Me.St, +js: Vs(), +i: U32, +a: U32, +k: U32, +b: U32, +r: Le.Room(C.St.vs(x)), +j: J.Sets(C.St.vs(x), C.St.vs(y), js), +n1: {Bt.Numbers.has(js, i) == False{} : Bool}, +n2: {Bt.Numbers.has(js, k) == False{} : Bool}, h: Gc.Alt(L.Var(x, i, a), L.Var(x, k, b))) -> Gc.Alt(L.Var(y, i, a), L.Var(y, k, b)):
  match h:
    case Inl{p}:
      Inl{var(x, y, js, i, a, r, j, n1, p)}
    case Inr{q}:
      Inr{var(x, y, js, k, b, r, j, n2, q)}

def wish(+tw: Nat, +x: Me.St, +y: Me.St, +js: Vs(), +r: Le.Room(C.St.vs(x)), +j: J.Sets(C.St.vs(x), C.St.vs(y), js), +n1: {Bt.Numbers.has(js, G.Wish()) == False{} : Bool}, +n2: {Bt.Numbers.has(js, G.Early.var()) == False{} : Bool}, +e: {S.Link(C.St.bs(y), tw, G.At.ground()) == S.Link(C.St.bs(x), tw, G.At.ground()) : Maybe<&2, U32>},
  h: Gc.Alt(Gc.And(L.Var(x, G.Wish(), 0), L.Var(x, G.Early.var(), 0)), Hp.Ex(U32, a => Gc.And(S.Link.is(C.St.bs(x), tw, G.At.ground(), a), {U32.is_eq(a, 0) == False{} : Bool})))) -> Gc.Alt(Gc.And(L.Var(y, G.Wish(), 0), L.Var(y, G.Early.var(), 0)), Hp.Ex(U32, a => Gc.And(S.Link.is(C.St.bs(y), tw, G.At.ground(), a), {U32.is_eq(a, 0) == False{} : Bool}))):
  match h:
    case Inl{Tuple{a, b}}:
      Inl{(var(x, y, js, G.Wish(), 0, r, j, n1, a), var(x, y, js, G.Early.var(), 0, r, j, n2, b))}
    case Inr{Tuple{+a, Tuple{b, c}}}:
      Inr{(a, (Equal.trans(Maybe<&2, U32>, S.Link(C.St.bs(y), tw, G.At.ground()), S.Link(C.St.bs(x), tw, G.At.ground()), Some{a}, e, b), c))}

def flat(+x: Me.St, +y: Me.St, +js: Vs(), +r: Le.Room(C.St.vs(x)), +j: J.Sets(C.St.vs(x), C.St.vs(y), js), +n1: {Bt.Numbers.has(js, G.Flat()) == False{} : Bool}, +e: {Me.Read(C.St.bs(y), 2, 0) == Me.Read(C.St.bs(x), 2, 0) : Maybe<&2, U32>},
  h: Gc.Alt({Me.Read(C.St.bs(x), 2, 0) == Some{0} : Maybe<&2, U32>}, Hp.Ex(U32, f => Gc.And(L.Var(x, G.Flat(), f), {U32.is_eq(f, 0) == False{} : Bool})))) -> Gc.Alt({Me.Read(C.St.bs(y), 2, 0) == Some{0} : Maybe<&2, U32>}, Hp.Ex(U32, f => Gc.And(L.Var(y, G.Flat(), f), {U32.is_eq(f, 0) == False{} : Bool}))):
  match h:
    case Inl{a}:
      Inl{Equal.trans(Maybe<&2, U32>, Me.Read(C.St.bs(y), 2, 0), Me.Read(C.St.bs(x), 2, 0), Some{0}, e, a)}
    case Inr{Tuple{+f, Tuple{b, c}}}:
      Inr{(f, (var(x, y, js, G.Flat(), f, r, j, n1, b), c))}

def wishing(+x: Me.St, +y: Me.St, +js: Vs(), +r: Le.Room(C.St.vs(x)), +j: J.Sets(C.St.vs(x), C.St.vs(y), js), +n1: {Bt.Numbers.has(js, G.Mode()) == False{} : Bool}, +n2: {Bt.Numbers.has(js, G.Wish()) == False{} : Bool}, h: L.Wishing(x)) -> L.Wishing(y):
  match h:
    case Inl{a}:
      Inl{var(x, y, js, G.Mode(), G.Mode.many(), r, j, n1, a)}
    case Inr{Inl{a}}:
      Inr{Inl{var(x, y, js, G.Wish(), 0, r, j, n2, a)}}
    case Inr{Inr{Tuple{a, b}}}:
      Inr{Inr{(var(x, y, js, G.Wish(), 2, r, j, n2, a), var(x, y, js, G.Mode(), G.Mode.none(), r, j, n1, b))}}

def wants(l: Nat, +tw: Nat, +x: Me.St, +y: Me.St, +js: Vs(), +r: Le.Room(C.St.vs(x)), +j: J.Sets(C.St.vs(x), C.St.vs(y), js), n: Nos(Wants.vars(), js), e: Asks(l, tw, C.St.bs(x), C.St.bs(y)), h: L.Wants(l, tw, x)) -> L.Wants(l, tw, y):
  match l n e h:
    case 0n Tuple{+n1, Tuple{+n2, Tuple{+n3, Tuple{+n4, Tuple{+n5, _}}}}} Tuple{e1, e2} Tuple{a, Tuple{b, Tuple{c, d}}}:
      (alt.var(x, y, js, G.Allowed(), 0, G.Mode(), G.Mode.many(), r, j, n1, n2, a), (wish(tw, x, y, js, r, j, n3, n4, e1, b), (flat(x, y, js, r, j, n5, e2, c), wishing(x, y, js, r, j, n2, n3, d))))
    case 1n+_ Tuple{_, Tuple{_, Tuple{+n3, Tuple{_, Tuple{+n5, _}}}}} _ Tuple{a, b}:
      (var(x, y, js, G.Wish(), 0, r, j, n3, a), var(x, y, js, G.Flat(), 0, r, j, n5, b))

# the marks of the turn after it, and what the lane knows besides: ./lanes_ends_on.bend gives it for the turns that write one value
def Ends(+h: L.Here, +y: Me.St) -> Data:
  +l = L.Here.l(h)
  +n = L.Here.n(h)
  +t = L.Here.t(h)
  Gc.And(L.Var(y, G.Fail(), 0), Gc.And(L.Var(y, G.Goes(), 0), Gc.And(L.Var(y, G.Again(), 0), Gc.And(L.Learns(y), Gc.And(Nw.Lane.link(C.St.bs(y), L.Here.two(h), l, G.At.epoch(), L.Turn.e(t)), Gc.And(L.Stays(L.Phase.code(), n, y), Gc.And(L.Stops(l, L.Turn.e(t)), Gc.And(L.Sound(n, y), L.Alone(l, L.Here.two(h), C.St.bs(y))))))))))

def merge(+h: L.Here, +y: Me.St, a: Gc.And(L.Known(h, y), L.Stays(L.Lo.code(L.Here.l(h)), L.Here.n(h), y)), b: L.Wants(L.Here.l(h), L.Here.two(h), y), c: Ends(h, y)) -> L.Knows(h, y):
  match a:
    case Tuple{k, lo}:
      (k, (lo, (b, c)))

# LEMMA
def knows(+h: L.Here, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +js: Vs(), +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, js), +f: Fn.Fits(Nat.add(Nat.mul(L.Here.l(h), Ko.Size(L.Here.two(h))), Ko.Size(L.Here.two(h)))), +fr: Le.Yes(Ko.Free(Ko.Codes(), js)), n: Nos(Wants.vars(), js), +hr: S.Vars.has(vs, G.Rel(), Ko.Rel(L.Here.two(h))), +hb: Ko.Banked(vs),
  +e: Ko.Left(L.Here.l(h), L.Here.two(h), v, w), ak: Asks(L.Here.l(h), L.Here.two(h), bs, cs), +p: Ko.Passed(L.Here.l(h), L.Here.two(h), vs, bs, ws, cs, v, w), en: Ends(h, Me.St{ws, cs}), k: L.Knows(h, Me.St{vs, bs})) -> L.Knows(h, Me.St{ws, cs}):
  match k:
    case Tuple{a, Tuple{b, Tuple{c, _}}}:
      merge(h, Me.St{ws, cs}, Ko.known(h, vs, bs, ws, cs, v, w, js, r, r2, j, f, fr, hr, hb, e, p, a, b), wants(L.Here.l(h), L.Here.two(h), Me.St{vs, bs}, Me.St{ws, cs}, js, r, j, n, ak, c), en)

# The watched frame
# -----------------

def Watch.vars() -> Vs():
  [G.Ent(), G.Fc(), G.Watch(), G.Phase()]

def snoc(j: Nat, +n: U32, +x: Me.St, +y: Me.St, +z: Me.St, h: L.Passes(j, n, x, y), +p: L.Pass(n, y, z)) -> L.Passes(1n+j, n, x, z):
  match j h:
    case 0n e:
      (z, ((%Equal.sym(Me.St, x, y, e) : L.Pass(n, _, z); p), {==}))
    case 1n+(+i) Tuple{+k, Tuple{q, more}}:
      (k, (q, snoc(i, n, k, y, z, more, p)))

def same.var(+u: Me.St, +x: Me.St, +y: Me.St, +js: Vs(), +i: U32, +r: Le.Room(C.St.vs(x)), +j: J.Sets(C.St.vs(x), C.St.vs(y), js), +no: {Bt.Numbers.has(js, i) == False{} : Bool}, h: L.Same.var(u, x, i)) -> L.Same.var(u, y, i):
  (+a, (b, c)) = h
  (a, (b, var(x, y, js, i, a, r, j, no, c)))

# LEMMA
def watches(+n: U32, +x: Me.St, +y: Me.St, +js: Vs(), +r: Le.Room(C.St.vs(x)), +j: J.Sets(C.St.vs(x), C.St.vs(y), js), no: Nos(Watch.vars(), js), +p: L.Pass(n, x, y), h: L.Watches(n, x)) -> L.Watches(n, y):
  match no h:
    case Tuple{+n1, Tuple{+n2, Tuple{+n3, Tuple{+n4, _}}}} Tuple{+k, Tuple{+u, Tuple{ps, Tuple{st, Tuple{a, Tuple{b, Tuple{c, d}}}}}}}:
      (1n+k, (u, (snoc(k, n, u, x, y, ps, p), (st, (same.var(u, x, y, js, G.Ent(), r, j, n1, a), (same.var(u, x, y, js, G.Fc(), r, j, n2, b), (same.var(u, x, y, js, G.Watch(), r, j, n3, c), same.var(u, x, y, js, G.Phase(), r, j, n4, d))))))))

# A turn that writes a value
# --------------------------

def Value(+v: Mm.Buffers, +w: Mm.Buffers, +alt: U32, +e: U32) -> Data:
  J.Writes(v, w, [Te.Spot(alt, e), U32.add(Te.Spot(alt, e), 1)], Nil{})

def ne(+a: Nat, +b: Nat, +fa: Fn.Fits(a), +fb: Fn.Fits(b), o: Gc.Alt(Gc.Le(1n+a, b), Gc.Le(1n+b, a))) -> {U32.is_eq(Gr.U(a), Gr.U(b)) == False{} : Bool}:
  match o:
    case Inl{p}:
      Equal.trans(Bool, U32.is_eq(Gr.U(a), Gr.U(b)), Nat.is_eq(a, b), False{}, Fn.eq(a, b, fa, fb), K.lt.ne(a, b, K.le.lt(a, b, p)))
    case Inr{p}:
      Equal.trans(Bool, U32.is_eq(Gr.U(a), Gr.U(b)), Nat.is_eq(a, b), False{}, Fn.eq(a, b, fa, fb), Equal.trans(Bool, Nat.is_eq(a, b), Nat.is_eq(b, a), False{}, Q.neq.sym(a, b), K.lt.ne(b, a, K.le.lt(b, a, p))))

def yes(b: Bool, h: {b == False{} : Bool}) -> Le.Yes(Bool.not(b)):
  match b:
    case True{}:
      K.ft(Le.Yes(False{}), h)
    case False{}:
      {==}

def side(+i: Nat, +tw: Nat, +p: Nat, +a: Gc.Le(64n, i), +b: Gc.Le(2n+i, Sl.Slice.links(tw)), o: Gc.Alt(Gc.Le(1n+p, 64n), Gc.Le(Sl.Slice.links(tw), p))) -> Gc.And(Gc.Alt(Gc.Le(1n+i, p), Gc.Le(1n+p, i)), Gc.Alt(Gc.Le(2n+i, p), Gc.Le(1n+p, 1n+i))):
  match o:
    case Inl{+c}:
      +d = {K.le.trans(1n+p, 64n, i, c, a) : Gc.Le(1n+p, i)}
      (Inr{d}, Inr{K.le.trans(1n+p, i, 1n+i, d, K.le.succ(i, i, K.le.refl(i)))})
    case Inr{+c}:
      +d = {K.le.trans(2n+i, Sl.Slice.links(tw), p, b, c) : Gc.Le(2n+i, p)}
      (Inl{K.le.trans(1n+i, 2n+i, p, K.le.succ(1n+i, 1n+i, K.le.refl(1n+i)), d)}, Inl{d})

def left.at(+i: Nat, +tw: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +alt: U32, +e: U32, +p: Nat, +q: {Te.Spot(alt, e) == Gr.U(i) : U32}, +fs: Fn.Fits(Ko.Size(tw)), +a: Gc.Le(64n, i), +b: Gc.Le(2n+i, Sl.Slice.links(tw)), +lp: Gc.Le(1n+p, Ko.Size(tw)), o: Gc.Alt(Gc.Le(1n+p, 64n), Gc.Le(Sl.Slice.links(tw), p)), +h: Value(v, w, alt, e)) -> Ko.Reads(w, v, 0, Gr.U(p)):
  +z = Ko.Size(tw)
  +lz = {K.le.trans(2n+i, Sl.Slice.links(tw), z, b, K.le.right(128n, Sl.Slice.links(tw))) : Gc.Le(2n+i, z)}
  +f1 = {N.fits.le(Nu.n32(), 1n+i, z, K.le.trans(1n+i, 2n+i, z, K.le.succ(1n+i, 1n+i, K.le.refl(1n+i)), lz), fs) : Fn.Fits(1n+i)}
  +f0 = {N.fits.le(Nu.n32(), i, 1n+i, K.le.succ(i, i, K.le.refl(i)), f1) : Fn.Fits(i)}
  +fp = {N.fits.le(Nu.n32(), p, z, K.le.trans(p, 1n+p, z, K.le.succ(p, p, K.le.refl(p)), lp), fs) : Fn.Fits(p)}
  +sd = {side(i, tw, p, a, b, o) : Gc.And(Gc.Alt(Gc.Le(1n+i, p), Gc.Le(1n+p, i)), Gc.Alt(Gc.Le(2n+i, p), Gc.Le(1n+p, 1n+i)))}
  +n0 = {yes(U32.is_eq(Te.Spot(alt, e), Gr.U(p)), (%Equal.sym(U32, Te.Spot(alt, e), Gr.U(i), q) : {U32.is_eq(_, Gr.U(p)) == False{} : Bool}; ne(i, p, f0, fp, K.p2.fst(Gc.Alt(Gc.Le(1n+i, p), Gc.Le(1n+p, i)), Gc.Alt(Gc.Le(2n+i, p), Gc.Le(1n+p, 1n+i)), sd)))) : Le.Yes(Bool.not(U32.is_eq(Te.Spot(alt, e), Gr.U(p))))}
  +n1 = {yes(U32.is_eq(U32.add(Te.Spot(alt, e), 1), Gr.U(p)), (%Equal.sym(U32, Te.Spot(alt, e), Gr.U(i), q) : {U32.is_eq(U32.add(_, 1), Gr.U(p)) == False{} : Bool}; %Equal.sym(U32, U32.add(Gr.U(i), 1), Gr.U(1n+i), Pt.next(i)) : {U32.is_eq(_, Gr.U(p)) == False{} : Bool}; ne(1n+i, p, f1, fp, K.p2.snd(Gc.Alt(Gc.Le(1n+i, p), Gc.Le(1n+p, i)), Gc.Alt(Gc.Le(2n+i, p), Gc.Le(1n+p, 1n+i)), sd)))) : Le.Yes(Bool.not(U32.is_eq(U32.add(Te.Spot(alt, e), 1), Gr.U(p))))}
  T.stay(v, w, [Te.Spot(alt, e), U32.add(Te.Spot(alt, e), 1)], Nil{}, 0, Gr.U(p), (K.and.i(Bool.not(U32.is_eq(Te.Spot(alt, e), Gr.U(p))), Bool.not(U32.is_eq(U32.add(Te.Spot(alt, e), 1), Gr.U(p))) && True{}, n0, K.and.i(Bool.not(U32.is_eq(U32.add(Te.Spot(alt, e), 1), Gr.U(p))), True{}, n1, {==})), {==}), h)

# LEMMA: a word of control before the frames, or behind them
def left(+tw: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +alt: U32, +e: U32, +p: Nat, +lp: Gc.Le(1n+p, Ko.Size(tw)), +o: Gc.Alt(Gc.Le(1n+p, 64n), Gc.Le(Sl.Slice.links(tw), p)), sl: Pt.Slot(v, tw, alt, e), +h: Value(v, w, alt, e)) -> Ko.Reads(w, v, 0, Gr.U(p)):
  match sl:
    case Tuple{Tuple{+i, Tuple{+q, Tuple{+a, +b}}}, Tuple{+fs, _}}:
      left.at(i, tw, v, w, alt, e, p, q, fs, K.le.trans(64n, 66n, i, {==}, a), b, lp, o, h)

def link(+tw: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +alt: U32, +e: U32, +k: Nat, +le: Gc.Le(1n+k, 128n), +sl: Pt.Slot(v, tw, alt, e), +h: Value(v, w, alt, e)) -> Ko.Same.link(v, w, tw, Gr.U(k)):
  +n = Sl.Slice.links(tw)
  +lt = {(%K.add.succ(n, k) : Gc.Le(_, Ko.Size(tw)); (%K.add.comm(n, 128n) : Gc.Le(Nat.add(n, 1n+k), _); K.le.mono(n, 1n+k, 128n, le))) : Gc.Le(1n+Nat.add(n, k), Ko.Size(tw))}
  %Gr.nat(n, k) : Ko.Reads(w, v, 0, _)
  left(tw, v, w, alt, e, Nat.add(n, k), lt, Inr{K.le.add(n, k)}, sl, h)

# another buffer
def zero(+c: U32, +i: U32, +js: Vs(), o: Gc.Alt(Gc.And({c == 0 : U32}, J.Word.in(js, i)), Gc.And({c == 1 : U32}, J.Word.in(Nil{}, i)))) -> {c == 0 : U32}:
  match o:
    case Inl{Tuple{a, _}}:
      a
    case Inr{Tuple{_, b}}:
      Empty.absurd({c == 0 : U32}, b)

def other.of(cs: St.Stores(), +v: Mm.Buffers, +js: Vs(), +b: U32, +n0: {U32.is_eq(b, 0) == False{} : Bool}, t: St.There(cs, v), s: J.Stores.in(cs, js, Nil{})) -> Sc.Buffer.same(St.After(cs, v), v, b):
  match cs t s:
    case Nil{} _ _:
      {==}
    case Con{St.Store{+c, +i, +x}, +rest} Tuple{+at, +tr} Tuple{o, sr}:
      +u = {St.After(rest, v) : Mm.Buffers}
      Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(St.Do(u, c, i, x), b), Mm.Buffers.at(u, b), Mm.Buffers.at(v, b), Sc.buffer.keep(u, c, i, x, St.Do(u, c, i, x), b, (%Equal.sym(U32, c, 0, zero(c, i, js, o)) : {U32.is_eq(b, _) == False{} : Bool}; n0), St.do.is(u, c, i, x, St.after.in(rest, v, c, i, tr, at))), other.of(rest, v, js, b, n0, tr, sr))

def other(+v: Mm.Buffers, +w: Mm.Buffers, +js: Vs(), +b: U32, +n0: {U32.is_eq(b, 0) == False{} : Bool}, h: J.Writes(v, w, js, Nil{})) -> Sc.Buffer.same(w, v, b):
  (+cs, (+e, (t, s))) = h
  %Equal.sym(Mm.Buffers, w, St.After(cs, v), e) : Sc.Buffer.same(_, v, b)
  other.of(cs, v, js, b, n0, t, s)

# LEMMA
def kept(l: Nat, +tw: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +alt: U32, +e: U32, +sl: Pt.Slot(v, tw, alt, e), +h: Value(v, w, alt, e)) -> Ko.Left(l, tw, v, w):
  match l:
    case 0n:
      (other(v, w, [Te.Spot(alt, e), U32.add(Te.Spot(alt, e), 1)], 3, {==}, h), (left(tw, v, w, alt, e, 2n, {==}, Inl{{==}}, sl, h), (link(tw, v, w, alt, e, 48n, {==}, sl, h), (link(tw, v, w, alt, e, 49n, {==}, sl, h), (link(tw, v, w, alt, e, 119n, {==}, sl, h), link(tw, v, w, alt, e, 100n, {==}, sl, h))))))
    case 1n+_:
      (other(v, w, [Te.Spot(alt, e), U32.add(Te.Spot(alt, e), 1)], 3, {==}, h), Unit{})

def arrays(+l: Nat, +tw: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +e: Sc.Buffer.same(w, v, 2), h: Ko.Passed(l, tw, vs, bs, ws, cs, v, w)) -> {Me.Read(cs, 2, 0) == Me.Read(bs, 2, 0) : Maybe<&2, U32>}:
  match h:
    case Tuple{Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+a, _}}}}}}, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+b, _}}}}}}}, _}:
      Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, m => Maybe.bind(&2, Mm.Buffer, U32, m, c => Me.Read.of(c, 0)), Mm.Buffers.at(cs, 2), Mm.Buffers.at(bs, 2), Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(cs, 2), Mm.Buffers.at(w, 2), Mm.Buffers.at(bs, 2), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w, 2), Mm.Buffers.at(cs, 2), b), Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w, 2), Mm.Buffers.at(v, 2), Mm.Buffers.at(bs, 2), e, a)))

def first(+q: U32) -> {U32.add(0, q) == q : U32}:
  Equal.trans(U32, U32.add(0, q), U32.add(q, 0), q, Gr.comm(0, q), Gr.zero(q))

# LEMMA
def asks(l: Nat, +tw: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +alt: U32, +e: U32, +sl: Pt.Slot(v, tw, alt, e), +h: Value(v, w, alt, e), +p: Ko.Passed(l, tw, vs, bs, ws, cs, v, w)) -> Asks(l, tw, bs, cs):
  match l:
    case 0n:
      +q = {U32.add(Ko.Rel(tw), 124) : U32}
      ((%first(q) : Ko.Reads(cs, bs, 0, _); Ko.own(0n, tw, vs, bs, ws, cs, v, w, q, Ko.link.lt(tw, 124n, Ko.fits.of(0n, tw, vs, bs, ws, cs, v, w, p), {==}), link(tw, v, w, alt, e, 124n, {==}, sl, h), p)),
        arrays(0n, tw, vs, bs, ws, cs, v, w, other(v, w, [Te.Spot(alt, e), U32.add(Te.Spot(alt, e), 1)], 2, {==}, h), p))
    case 1n+_:
      Unit{}
