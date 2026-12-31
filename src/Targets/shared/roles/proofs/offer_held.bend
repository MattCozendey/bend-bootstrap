# The offer of a frame that waits is right
# ========================================
#
# The table of a main says that the frame function f has the cut g with a mask, and the frame of f with the values vs is a place of the run. FACT held: then
# the offer of this frame is right (Held.fine of state.bend): it is the call that the place needs, or its frame gets stuck before. Held: with some values
# the program goes on from this frame, and it is never wrong (never_held.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/acts.bend as Ac
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/terms.bend as Te
import ../../../../Compiler/Native/proofs/walk.bend as Wa
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../../target.bend as Tg
import ../cut.bend as Cu
import ./call_spec.bend as C
import ./cut_entry.bend as Ce
import ./cut_holes.bend as Ch
import ./cut_offer.bend as O
import ./cut_real.bend as Cr
import ./mask_bits.bend as Mb
import ./never_held.bend as Nh
import ./role_fine.bend as Rf
import ./state.bend as Sa
import ./steps.bend as Sp
import ./stick_or.bend as So
import ./stick_same.bend as Sk
import ./talk_held.bend as Th

def Bls() -> Data:
  List<&2, Fl.Block>

def Place(+f: Nt.Fn, +vs: Fl.Val) -> Pa.Place:
  Pa.Place{Fl.Frame{f, vs}, [0n]}

# The two lists of values
# -----------------------

def in.first(+hs: Nc.Holes(), i: Nat, h: A.F(Nc.Holes.has(Con{0n, hs}, i))) -> A.F(Nc.Holes.has([0n], i)):
  match i:
    case 0n:
      K.ft(A.F(Nc.Holes.has([0n], 0n)), h)
    case 1n+_:
      {==}

def same(+hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +h: A.Same([0n], e, u)) -> A.Same(Con{0n, hs}, e, u):
  A.same.of(Con{0n, hs}, e, u, (A.same.length([0n], e, u, h), +i => +no => A.same.at([0n], e, u, i, h, in.first(hs, i, no))))

def term.at(i: Nat, +vs: Fl.Val, +y: Fl.Val, +ws: Fl.Val, +h: A.Same([0n], Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{y, ws}), t: A.T(A.Term(Fl.Val.con{y, ws}, i))) -> A.T(A.Term(Fl.Val.con{Fl.Val.opq{}, vs}, i)):
  match i:
    case 0n:
      {==}
    case 1n+(+j):
      %Equal.sym(A.MV(), Fl.Val.at(Fl.Val.con{Fl.Val.opq{}, vs}, 1n+j), Fl.Val.at(Fl.Val.con{y, ws}, 1n+j), A.same.at([0n], Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{y, ws}, 1n+j, h, {==})) : A.T(Te.May.term(_))
      t

def terms(+vs: Fl.Val, +y: Fl.Val, +ws: Fl.Val, +h: A.Same([0n], Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{y, ws})) -> Te.Terms(True{}, Fl.Val.con{y, ws}, Fl.Val.con{Fl.Val.opq{}, vs}):
  Te.terms.of(True{}, Fl.Val.con{y, ws}, Fl.Val.con{Fl.Val.opq{}, vs}, +i => _ => t => term.at(i, vs, y, ws, h, t))

# The place
# ---------

def levels.same(vs: Fl.Val, +m: U32, +i: Nat) -> Sa.Levels.same(O.Row.values(vs, m, i), O.Row.values(vs, m, i)):
  match vs:
    case Fl.Val.con{+x, +rest}:
      (Inl{{==}}, levels.same(rest, m, 1n+i))
    case Fl.Val.lab{_}: Unit{}
    case Fl.Val.rfl{}: Unit{}
    case Fl.Val.opq{}: Unit{}
    case Fl.Val.tup{_, _, _}: Unit{}
    case Fl.Val.ctor{_, _}: Unit{}
    case Fl.Val.nat{_}: Unit{}
    case Fl.Val.u32{_}: Unit{}
    case Fl.Val.word{_, _}: Unit{}
    case Fl.Val.odd{_}: Unit{}
    case Fl.Val.fun{_, _}: Unit{}
    case Fl.Val.exp{_, _}: Unit{}
    case Fl.Val.nil{}: Unit{}

# the holes of the offer are the levels that do not go over, so what goes over is what is left with them
def Low(pre: Nc.Holes(), +i: Nat) -> Data:
  match pre:
    case Nil{}:
      Unit
    case Con{+j, rest}:
      K.P2({Nat.is_lt(j, i) == True{} : Bool}, Low(rest, i))

def Pre.on(xs: Nc.Holes(), +ys: Nc.Holes()) -> Nc.Holes():
  List.append(&2, Nat, xs, ys)

def lt.ne(j: Nat, i: Nat, h: {Nat.is_lt(j, i) == True{} : Bool}) -> {Nat.is_eq(j, i) == False{} : Bool}:
  match j i:
    case 0n 0n:
      K.ff({Nat.is_eq(0n, 0n) == False{} : Bool}, h)
    case 0n 1n+_:
      {==}
    case 1n+(+a) 0n:
      {==}
    case 1n+(+a) 1n+(+b):
      lt.ne(a, b, h)

def ne.sym(j: Nat, i: Nat, h: {Nat.is_eq(j, i) == False{} : Bool}) -> {Nat.is_eq(i, j) == False{} : Bool}:
  match j i:
    case 0n 0n:
      h
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+(+a) 1n+(+b):
      ne.sym(a, b, h)

def low.up(pre: Nc.Holes(), +i: Nat, h: Low(pre, i)) -> Low(pre, 1n+i):
  match pre h:
    case Nil{} _:
      Unit{}
    case Con{+j, +rest} Tuple{+a, b}:
      (K.lt.succ(j, i, a), low.up(rest, i, b))

def low.end(pre: Nc.Holes(), +i: Nat, h: Low(pre, i)) -> Low(Pre.on(pre, [i]), 1n+i):
  match pre h:
    case Nil{} _:
      (K.le.lt(i, 1n+i, K.le.refl(1n+i)), Unit{})
    case Con{+j, +rest} Tuple{+a, b}:
      (K.lt.succ(j, i, a), low.end(rest, i, b))

def low.app(pre: Nc.Holes(), +i: Nat, +hs: Nc.Holes(), h: Low(pre, i)) -> {Nc.Holes.has(Pre.on(pre, hs), i) == Nc.Holes.has(hs, i) : Bool}:
  match pre h:
    case Nil{} _:
      {==}
    case Con{+j, +rest} Tuple{+a, b}:
      %Equal.sym(Bool, Nat.is_eq(j, i), False{}, lt.ne(j, i, a)) : {Bool.or(_, Nc.Holes.has(Pre.on(rest, hs), i)) == Nc.Holes.has(hs, i) : Bool}
      low.app(rest, i, hs, b)

def add.below(g: Bool, +i: Nat, +j: Nat, +hs: Nc.Holes(), +l: {Nat.is_lt(j, i) == True{} : Bool}, h: {Nc.Holes.has(hs, j) == False{} : Bool}) -> {Nc.Holes.has(Nc.Holes.add(g, i, hs), j) == False{} : Bool}:
  match g:
    case True{}:
      h
    case False{}:
      %Equal.sym(Bool, Nat.is_eq(i, j), False{}, ne.sym(j, i, lt.ne(j, i, l))) : {Bool.or(_, Nc.Holes.has(hs, j)) == False{} : Bool}
      h

# the holes from the level i on are not below it
def below(vs: Fl.Val, +m: U32, +i: Nat, +j: Nat, +l: {Nat.is_lt(j, i) == True{} : Bool}) -> {Nc.Holes.has(O.Row.holes(vs, m, i), j) == False{} : Bool}:
  match vs:
    case Fl.Val.con{+x, +rest}:
      add.below(Mb.Goes(m, i), i, j, O.Row.holes(rest, m, 1n+i), l, below(rest, m, 1n+i, j, K.lt.succ(j, i, l)))
    case Fl.Val.lab{_}: {==}
    case Fl.Val.rfl{}: {==}
    case Fl.Val.opq{}: {==}
    case Fl.Val.tup{_, _, _}: {==}
    case Fl.Val.ctor{_, _}: {==}
    case Fl.Val.nat{_}: {==}
    case Fl.Val.u32{_}: {==}
    case Fl.Val.word{_, _}: {==}
    case Fl.Val.odd{_}: {==}
    case Fl.Val.fun{_, _}: {==}
    case Fl.Val.exp{_, _}: {==}
    case Fl.Val.nil{}: {==}

def Left(+vs: Fl.Val, +m: U32, +i: Nat, +hs: Nc.Holes()) -> Data:
  {O.Row.values(vs, m, i) == Ro.Values.left(vs, hs, i) : Fl.Val}

def left.con(g: Bool, +x: Fl.Val, +rest: Fl.Val, +m: U32, +i: Nat, +pre: Nc.Holes(), +low: Low(pre, i), +e: {Mb.Goes(m, i) == g : Bool}, ih: @+p: Nc.Holes() -> Low(p, 1n+i) -> Left(rest, m, 1n+i, Pre.on(p, O.Row.holes(rest, m, 1n+i)))) ->
  {Fl.Val.con{Bool.pick(Fl.Val, g, x, Fl.Val.opq{}), O.Row.values(rest, m, 1n+i)} == Ro.Values.left(Fl.Val.con{x, rest}, Pre.on(pre, Nc.Holes.add(g, i, O.Row.holes(rest, m, 1n+i))), i) : Fl.Val}:
  match g:
    case True{}:
      +H = O.Row.holes(rest, m, 1n+i)
      +z = {Equal.trans(Bool, Nc.Holes.has(Pre.on(pre, H), i), Nc.Holes.has(H, i), False{}, low.app(pre, i, H, low), below(rest, m, 1n+i, i, K.le.lt(i, 1n+i, K.le.refl(1n+i)))) : {Nc.Holes.has(Pre.on(pre, H), i) == False{} : Bool}}
      %Equal.sym(Bool, Nc.Holes.has(Pre.on(pre, H), i), False{}, z) : {Fl.Val.con{x, O.Row.values(rest, m, 1n+i)} == Fl.Val.con{Bool.pick(Fl.Val, _, Fl.Val.opq{}, x), Ro.Values.left(rest, Pre.on(pre, H), 1n+i)} : Fl.Val}
      Equal.cong(Fl.Val, Fl.Val, y => Fl.Val.con{x, y}, O.Row.values(rest, m, 1n+i), Ro.Values.left(rest, Pre.on(pre, H), 1n+i), ih(pre)(low.up(pre, i, low)))
    case False{}:
      +H = O.Row.holes(rest, m, 1n+i)
      +z = {Equal.trans(Bool, Nc.Holes.has(Pre.on(pre, Con{i, H}), i), Bool.or(Nat.is_eq(i, i), Nc.Holes.has(H, i)), True{}, low.app(pre, i, Con{i, H}, low), (%Equal.sym(Bool, Nat.is_eq(i, i), True{}, K.eq.refl(i)) : {Bool.or(_, Nc.Holes.has(H, i)) == True{} : Bool}; {==})) : {Nc.Holes.has(Pre.on(pre, Con{i, H}), i) == True{} : Bool}}
      %Equal.sym(Bool, Nc.Holes.has(Pre.on(pre, Con{i, H}), i), True{}, z) : {Fl.Val.con{Fl.Val.opq{}, O.Row.values(rest, m, 1n+i)} == Fl.Val.con{Bool.pick(Fl.Val, _, Fl.Val.opq{}, x), Ro.Values.left(rest, Pre.on(pre, Con{i, H}), 1n+i)} : Fl.Val}
      %K.app.assoc(Nat, pre, [i], H) : {Fl.Val.con{Fl.Val.opq{}, O.Row.values(rest, m, 1n+i)} == Fl.Val.con{Fl.Val.opq{}, Ro.Values.left(rest, _, 1n+i)} : Fl.Val}
      Equal.cong(Fl.Val, Fl.Val, y => Fl.Val.con{Fl.Val.opq{}, y}, O.Row.values(rest, m, 1n+i), Ro.Values.left(rest, Pre.on(Pre.on(pre, [i]), H), 1n+i), ih(Pre.on(pre, [i]))(low.end(pre, i, low)))

def left(vs: Fl.Val, +m: U32, +i: Nat, +pre: Nc.Holes(), +low: Low(pre, i)) -> Left(vs, m, i, Pre.on(pre, O.Row.holes(vs, m, i))):
  match vs:
    case Fl.Val.con{+x, +rest}:
      left.con(Mb.Goes(m, i), x, rest, m, i, pre, low, {==}, +p => l => left(rest, m, 1n+i, p, l))
    case Fl.Val.lab{_}: {==}
    case Fl.Val.rfl{}: {==}
    case Fl.Val.opq{}: {==}
    case Fl.Val.tup{_, _, _}: {==}
    case Fl.Val.ctor{_, _}: {==}
    case Fl.Val.nat{_}: {==}
    case Fl.Val.u32{_}: {==}
    case Fl.Val.word{_, _}: {==}
    case Fl.Val.odd{_}: {==}
    case Fl.Val.fun{_, _}: {==}
    case Fl.Val.exp{_, _}: {==}
    case Fl.Val.nil{}: {==}

# what the run needs there
# ------------------------

def Has(+bs: Bls(), +f: Nt.Fn, +vs: Fl.Val, +m: U32) -> Data:
  A.Ex(Nat, j => Sa.Place.has(bs, Place(f, vs), j, O.Row.offer(f, vs, m)))

def starts(+bs: Bls(), +f: Nt.Fn, +y: Fl.Val, +vs: Fl.Val, +c: Fl.Code, +fs: Ac.Fs(), +b: {Fl.Block.find(bs, f) == Some{Fl.Block{f, Fl.Way.frame{}, 1n+Fl.Val.length(vs), c}} : Maybe<&2, Fl.Block>}) -> {Nh.On(bs, f, vs, y, fs) == Wa.St(c, Fl.Val.con{y, vs}, fs) : Fl.Step}:
  +n = {1n+Fl.Val.length(vs) : Nat}
  %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(bs, f), Some{Fl.Block{f, Fl.Way.frame{}, n, c}}, b) : {Fl.Step.enter(_, Fl.Way.frame{}, Fl.Val.con{y, vs}, fs) == Wa.St(c, Fl.Val.con{y, vs}, fs) : Fl.Step}
  %Equal.sym(Bool, Nat.is_eq(n, n), True{}, K.eq.refl(n)) : {Fl.Step.start(_, c, Fl.Val.con{y, vs}, fs) == Wa.St(c, Fl.Val.con{y, vs}, fs) : Fl.Step}
  {==}

# c: the code of the frame. The program goes on with the values ws and y
def has.of(+bs: Bls(), +f: Nt.Fn, +vs: Fl.Val, +c: Fl.Code, +m: U32, +r: Fl.Code, +r2: Fl.Code, +y: Fl.Val, +ws: Fl.Val, +fs: Ac.Fs(), +b: {Fl.Block.find(bs, f) == Some{Fl.Block{f, Fl.Way.frame{}, 1n+Fl.Val.length(vs), c}} : Maybe<&2, Fl.Block>},
  +em: {m == Cu.Mask.of(Fl.Val.length(vs), c, 1n+Fl.Val.length(vs), Cu.End.value{}) : U32}, +few: O.T(Nat.is_lt(Fl.Val.length(vs), 32n)), +q: {Cu.Code.cut(c, 1n+Fl.Val.length(vs), [0n], Cu.End.value{}) == Some{r} : O.MC()},
  +w: {Nh.On(bs, f, ws, y, fs) == Wa.St(c, Fl.Val.con{y, ws}, fs) : Fl.Step}, safe: Nh.Safe(bs, Nh.On(bs, f, ws, y, fs)),
  h: So.Out(O.depth(c), bs, Wa.St(c, O.Env(vs), Nil{}), Con{0n, O.Row.holes(vs, m, 1n)}, Wa.St(c, Fl.Val.con{y, ws}, fs))) -> Has(bs, f, vs, m):
  match h:
    case Inl{+x}:
      (O.depth(c), Inl{(%Equal.sym(U32, m, Cu.Mask.of(Fl.Val.length(vs), c, 1n+Fl.Val.length(vs), Cu.End.value{}), em) : {Pa.Place.offer(O.depth(c), bs, Place(f, vs)) == Some{O.Row.offer(f, vs, _)} : Maybe<&2, Pa.Offer>}; O.offer(O.At{bs, f, vs, c}, ((starts(bs, f, Fl.Val.opq{}, vs, c, Nil{}, b), x), (few, (r, q)))))})
    case Inr{Inl{Tuple{+k, +x}}}:
      (k, Inr{(({==}, {==}), (left(vs, m, 1n, [0n], ({==}, Unit{})), (%Equal.sym(Fl.Step, Fl.Step.ret(bs, Fl.Val.opq{}, [Fl.Frame{f, vs}]), Wa.St(c, O.Env(vs), Nil{}), starts(bs, f, Fl.Val.opq{}, vs, c, Nil{}, b)) : {Ro.Step.sticks(k, bs, _, Con{0n, O.Row.holes(vs, m, 1n)}) == True{} : Bool}; x)))})
    case Inr{Inr{Tuple{+k, +x}}}:
      Empty.absurd(Has(bs, f, vs, m), safe(k)((%Equal.sym(Fl.Step, Nh.On(bs, f, ws, y, fs), Wa.St(c, Fl.Val.con{y, ws}, fs), w) : {Fl.State.run(k, bs, _) == Fl.Step.wrong{} : Fl.Step}; x)))

# The cut of the table
# --------------------

def at.has(cs: List<&2, Cu.Cut>, +f: Nt.Fn, +g: Nt.Fn, +k: Nat, +m: U32, h: Sp.Cuts.at(cs, f, g, k, m)) -> C.Cuts.has(cs, f, g, k):
  match cs h:
    case Nil{} h:
      h
    case Con{Cu.Cut{+u, +n, +w, Fl.Block{+v, _, _, _}}, +rest} Inl{Tuple{Tuple{a, b}, Tuple{c, _}}}:
      Inl{(a, (b, c))}
    case Con{Cu.Cut{+u, +n, +w, Fl.Block{+v, _, _, _}}, +rest} Inr{h}:
      Inr{at.has(rest, f, g, k, m, h)}

def some.of(z: O.MC(), h: O.T(Maybe.is_some(&2, Fl.Code, z))) -> A.Ex(Fl.Code, r => {z == Some{r} : O.MC()}):
  match z:
    case Some{+r}:
      (r, {==})
    case None{}:
      K.ff(A.Ex(Fl.Code, r => {None{} == Some{r} : O.MC()}), h)

# the code c of the frame, its cut r with the hole of the value, and the cut r2 with all holes of the offer
def coded(+bs: Bls(), +f: Nt.Fn, +vs: Fl.Val, +c: Fl.Code, +m: U32, +r: Fl.Code, +b: {Fl.Block.find(bs, f) == Some{Fl.Block{f, Fl.Way.frame{}, 1n+Fl.Val.length(vs), c}} : Maybe<&2, Fl.Block>},
  +em: {m == Cu.Mask.of(Fl.Val.length(vs), c, 1n+Fl.Val.length(vs), Cu.End.value{}) : U32}, +few: O.T(Nat.is_lt(Fl.Val.length(vs), 32n)), +q: {Cu.Code.cut(c, 1n+Fl.Val.length(vs), [0n], Cu.End.value{}) == Some{r} : O.MC()},
  +y: Fl.Val, +ws: Fl.Val, +fs: Ac.Fs(), +s: A.Same([0n], O.Env(vs), Fl.Val.con{y, ws}), safe: Nh.Safe(bs, Nh.On(bs, f, ws, y, fs)), z: A.Ex(Fl.Code, r2 => {Cu.Code.cut(c, 1n+Fl.Val.length(vs), Con{0n, O.Row.holes(vs, m, 1n)}, Cu.End.value{}) == Some{r2} : O.MC()})) -> Has(bs, f, vs, m):
  (+r2, +q2) = z
  +hs = {Con{0n, O.Row.holes(vs, m, 1n)} : Nc.Holes()}
  +u = {Fl.Val.con{y, ws} : Fl.Val}
  +l = {K.succ.inj(Fl.Val.length(vs), Fl.Val.length(ws), A.same.length([0n], O.Env(vs), u, s)) : {Fl.Val.length(vs) == Fl.Val.length(ws) : Nat}}
  has.of(bs, f, vs, c, m, r, r2, y, ws, fs, b, em, few, q, starts(bs, f, y, ws, c, fs, (%l : {Fl.Block.find(bs, f) == Some{Fl.Block{f, Fl.Way.frame{}, 1n+_, c}} : Maybe<&2, Fl.Block>}; b)), safe,
    So.walk(c, bs, hs, O.Env(vs), u, Nil{}, fs, 1n+Fl.Val.length(vs), {==}, Cu.End.value{}, r2, same(O.Row.holes(vs, m, 1n), O.Env(vs), u, s), terms(vs, y, ws, s), q2))

def Site(+bs: Bls(), +f: Nt.Fn, +n: Nat, +m: U32) -> Data:
  A.Ex(Fl.Code, c => A.Ex(Fl.Code, r => Cr.Site(bs, f, n, m, c, r)))

# with as many values as the block takes
def sited(+bs: Bls(), +f: Nt.Fn, +vs: Fl.Val, +m: U32, +y: Fl.Val, +ws: Fl.Val, +fs: Ac.Fs(), +s: A.Same([0n], O.Env(vs), Fl.Val.con{y, ws}), safe: Nh.Safe(bs, Nh.On(bs, f, ws, y, fs)),
  all: O.T(Sa.Block.is_cut(Fl.Block.find(bs, f), 1n+Fl.Val.length(vs), Sa.Offer.holes(O.Row.offer(f, vs, m)))), h: Site(bs, f, 1n+Fl.Val.length(vs), m)) -> Has(bs, f, vs, m):
  (+c, (+r, (+b, (+q, (+few, +em))))) = h
  +l = Fl.Val.length(vs)
  coded(bs, f, vs, c, m, r, b, (%Cr.sub.one(l) : {m == Cu.Mask.of(_, c, 1n+l, Cu.End.value{}) : U32}; em), K.lt.succ(l, 31n, K.le.lt(l, 31n, few)), q, y, ws, fs, s, safe,
    some.of(Cu.Code.cut(c, 1n+l, Con{0n, O.Row.holes(vs, m, 1n)}, Cu.End.value{}), (%b : O.T(Sa.Block.is_cut(_, 1n+l, Con{0n, O.Row.holes(vs, m, 1n)})); all)))

def Entry(x: Cu.Cut, +f: Nt.Fn, +g: Nt.Fn, +k: Nat, +m: U32) -> Data:
  match x:
    case Cu.Cut{h, n, w, Fl.Block{u, _, _, _}}:
      Gc.And(Gc.And({h == f : Nt.Fn}, {u == g : Nt.Fn}), Gc.And({Nat.sub(n, 1n) == k : Nat}, {w == m : U32}))

# an entry of the table, for a frame with k values more
def at.of(cs: List<&2, Cu.Cut>, +f: Nt.Fn, +g: Nt.Fn, +n: Nat, +k: Nat, +m: U32, +w: Fl.Way, +l: Nat, +c: Fl.Code, +en: {Nat.sub(n, 1n) == k : Nat}, h: Cr.Is.in(cs, Cu.Cut{f, n, m, Fl.Block{g, w, l, c}})) -> Sp.Cuts.at(cs, f, g, k, m):
  match cs h:
    case Nil{} h:
      h
    case Con{Cu.Cut{+f1, +n1, +m1, Fl.Block{+g1, +w1, +l1, +c1}}, +rest} Inl{+e}:
      Inl{(%Equal.sym(Cu.Cut, Cu.Cut{f1, n1, m1, Fl.Block{g1, w1, l1, c1}}, Cu.Cut{f, n, m, Fl.Block{g, w, l, c}}, e) : Entry(_, f, g, k, m); (({==}, {==}), (en, {==})))}
    case Con{Cu.Cut{+f1, +n1, +m1, Fl.Block{+g1, +w1, +l1, +c1}}, +rest} Inr{h}:
      Inr{at.of(rest, f, g, n, k, m, w, l, c, en, h)}

def prog.at(q: Fs.Prog, +f: Nt.Fn, +g: Nt.Fn, +n: Nat, +k: Nat, +m: U32, +w: Fl.Way, +l: Nat, +c: Fl.Code, +en: {Nat.sub(n, 1n) == k : Nat}, h: Cr.Is.in(Cr.Prog.cuts(q), Cu.Cut{f, n, m, Fl.Block{g, w, l, c}})) -> Sp.Cuts.at(Rf.Prog.cuts(q, Cu.End.value{}), f, g, k, m):
  match q:
    case Fs.Prog{+st, +ps}:
      at.of(Cu.Parts.cuts(ps, 0n, Cu.End.value{}), f, g, n, k, m, w, l, c, en, h)

# all that is right of the frame f with the values vs
def Right(+q: Fs.Prog, +f: Nt.Fn, +g: Nt.Fn, +vs: Fl.Val, +m: U32) -> Data:
  Gc.And(Sp.Cuts.at(Rf.Prog.cuts(q, Cu.End.value{}), f, g, Fl.Val.length(vs), m), Gc.And(Has(Fs.Prog.blocks(q), f, vs, m), O.T(Sa.Block.is_cut(Fl.Block.find(Fs.Prog.blocks(q), f), 1n+Fl.Val.length(vs), Sa.Offer.holes(O.Row.offer(f, vs, m))))))

def by.long(t: Bool, +q: Fs.Prog, +ok: O.T(Fs.Prog.is_ok(q)), +f: Nt.Fn, +g: Nt.Fn, +vs: Fl.Val, +n: Nat, +m: U32, +w: Fl.Way, +l0: Nat, +c0: Fl.Code, +y: Fl.Val, +ws: Fl.Val, +fs: Ac.Fs(), +c: Fl.Code, +r: Fl.Code, +inn: Cr.Is.in(Cr.Prog.cuts(q), Cu.Cut{f, n, m, Fl.Block{g, w, l0, c0}}), +l: {Fl.Val.length(vs) == Fl.Val.length(ws) : Nat},
  +e: {Nat.is_eq(n, 1n+Fl.Val.length(ws)) == t : Bool}, +s: A.Same([0n], O.Env(vs), Fl.Val.con{y, ws}), safe: Nh.Safe(Fs.Prog.blocks(q), Nh.On(Fs.Prog.blocks(q), f, ws, y, fs)), +h: Cr.Site(Fs.Prog.blocks(q), f, n, m, c, r)) -> Right(q, f, g, vs, m):
  match t:
    case True{}:
      +bs = Fs.Prog.blocks(q)
      +k = Fl.Val.length(vs)
      +en = {Equal.trans(Nat, n, 1n+Fl.Val.length(ws), 1n+k, K.eq.nat(n, 1n+Fl.Val.length(ws), e), Equal.cong(Nat, Nat, z => 1n+z, Fl.Val.length(ws), k, Equal.sym(Nat, k, Fl.Val.length(ws), l))) : {n == 1n+k : Nat}}
      +at = {prog.at(q, f, g, n, k, m, w, l0, c0, (%Equal.sym(Nat, n, 1n+k, en) : {Nat.sub(_, 1n) == k : Nat}; Cr.sub.one(k)), inn) : Sp.Cuts.at(Rf.Prog.cuts(q, Cu.End.value{}), f, g, k, m)}
      +b = {K.p2.fst({Fl.Block.find(bs, f) == Some{Fl.Block{f, Fl.Way.frame{}, n, c}} : Maybe<&2, Fl.Block>}, K.P2({Cu.Code.cut(c, n, [0n], Cu.End.value{}) == Some{r} : O.MC()}, K.P2(O.T(Nat.is_le(n, 31n)), {m == Cu.End.mask(Cu.End.value{}, c, n) : U32})), h) : {Fl.Block.find(bs, f) == Some{Fl.Block{f, Fl.Way.frame{}, n, c}} : Maybe<&2, Fl.Block>}}
      +long = {(%Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(bs, f), Some{Fl.Block{f, Fl.Way.frame{}, n, c}}, b) : {Ch.Arity(_) == 1n+k : Nat}; en) : {Ch.Arity(Fl.Block.find(bs, f)) == 1n+k : Nat}}
      +all = {Ce.entry(q, ok, f, g, m, vs, at, long) : O.T(Sa.Block.is_cut(Fl.Block.find(bs, f), 1n+k, Sa.Offer.holes(O.Row.offer(f, vs, m))))}
      (at, (sited(bs, f, vs, m, y, ws, fs, s, safe, all, (c, (r, (%en : Cr.Site(bs, f, _, m, c, r); h)))), all))
    case False{}:
      (+b, _) = h
      Empty.absurd(Right(q, f, g, vs, m), safe(0n)(
        (%Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(Fs.Prog.blocks(q), f), Some{Fl.Block{f, Fl.Way.frame{}, n, c}}, b) : {Fl.Step.enter(_, Fl.Way.frame{}, Fl.Val.con{y, ws}, fs) == Fl.Step.wrong{} : Fl.Step};
          %Equal.sym(Bool, Nat.is_eq(n, 1n+Fl.Val.length(ws)), False{}, e) : {Fl.Step.start(_, c, Fl.Val.con{y, ws}, fs) == Fl.Step.wrong{} : Fl.Step}; {==})))

def has.at(+q: Fs.Prog, +ok: O.T(Fs.Prog.is_ok(q)), +f: Nt.Fn, +g: Nt.Fn, +vs: Fl.Val, +n: Nat, +m: U32, +w: Fl.Way, +l: Nat, +c0: Fl.Code, +inn: Cr.Is.in(Cr.Prog.cuts(q), Cu.Cut{f, n, m, Fl.Block{g, w, l, c0}}), held: Nh.Held(Fs.Prog.blocks(q), f, vs, [0n]), z: Site(Fs.Prog.blocks(q), f, n, m)) -> Right(q, f, g, vs, m):
  (+y, (+ws, (+fs, (a, safe)))) = held
  (+c, (+r, +h)) = z
  +s = {A.same.of([0n], O.Env(vs), Fl.Val.con{y, ws}, a) : A.Same([0n], O.Env(vs), Fl.Val.con{y, ws})}
  by.long(Nat.is_eq(n, 1n+Fl.Val.length(ws)), q, ok, f, g, vs, n, m, w, l, c0, y, ws, fs, c, r, inn, K.succ.inj(Fl.Val.length(vs), Fl.Val.length(ws), A.same.length([0n], O.Env(vs), Fl.Val.con{y, ws}, s)), {==}, s, safe, h)

def Offered(+q: Fs.Prog, +p: Tg.Bytes(), +i: Tg.Bytes(), +rs: List<&2, Tg.Bytes()>, +f: Nt.Fn, +g: Nt.Fn, +vs: Fl.Val, +m: U32, +path: Pa.Path) -> Data:
  Gc.And(Sp.Cuts.at(Rf.Prog.cuts(q, Cu.End.value{}), f, g, Fl.Val.length(vs), m),
    A.Ex(Nat, j => Sa.Held.fine(Rf.Prog.cuts(q, Cu.End.value{}), Ro.Run{q, p, i, rs}, Fl.Frame{f, vs}, Sa.Held{g, path, j, O.Row.offer(f, vs, m), Th.Mine{O.Row.offer(f, vs, m), Th.Now.open{}}})))

def held.with(+q: Fs.Prog, +p: Tg.Bytes(), +i: Tg.Bytes(), +rs: List<&2, Tg.Bytes()>, +f: Nt.Fn, +g: Nt.Fn, +vs: Fl.Val, +m: U32, +path: Pa.Path,
  +pl: {Pa.Path.fork(Fs.Prog.blocks(q), path, i, rs) == Some{Place(f, vs)} : Maybe<&2, Pa.Place>}, h: Right(q, f, g, vs, m)) -> Offered(q, p, i, rs, f, g, vs, m, path):
  (+at, ((+j, +has), +all)) = h
  (at, (j, (at.has(Rf.Prog.cuts(q, Cu.End.value{}), f, g, Fl.Val.length(vs), m, at), (pl, (has, (({==}, ({==}, levels.same(vs, m, 1n))), all))))))

# FACT
def held(+q: Fs.Prog, +ok: O.T(Fs.Prog.is_ok(q)), +p: Tg.Bytes(), +i: Tg.Bytes(), +rs: List<&2, Tg.Bytes()>, +f: Nt.Fn, +g: Nt.Fn, +vs: Fl.Val, +n: Nat, +m: U32, +w: Fl.Way, +l: Nat, +c: Fl.Code, +path: Pa.Path, +inn: Cr.Is.in(Cr.Prog.cuts(q), Cu.Cut{f, n, m, Fl.Block{g, w, l, c}}),
  +pl: {Pa.Path.fork(Fs.Prog.blocks(q), path, i, rs) == Some{Place(f, vs)} : Maybe<&2, Pa.Place>}, all: Nh.All(Fs.Prog.blocks(q), i, rs)) -> Offered(q, p, i, rs, f, g, vs, m, path):
  held.with(q, p, i, rs, f, g, vs, m, path, pl, has.at(q, ok, f, g, vs, n, m, w, l, c, inn, all(path)(f)(vs)([0n])(pl), Cr.from(q, ok, Cu.Cut{f, n, m, Fl.Block{g, w, l, c}}, inn)))
