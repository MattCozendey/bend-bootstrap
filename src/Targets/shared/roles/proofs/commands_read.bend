# roles: the reader of a block, for main and for a helper
# =======================================================
#
# Main has the reader that takes no call, a helper the one that knows the frames. Both give a word that has the item of the row,
# or none, and leave the row and the words below the cells alone.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ../names.bend as Nm
import ../cut.bend as Cu
import ../block.bend as Bl
import ../worker.bend as Wk
import ./names_spec.bend as Ns
import ./block_spec.bend as Bs
import ./block_row.bend as Rw
import ./block_put.bend as Pu
import ./block_state.bend as Bt
import ./call_spec.bend as Cs
import ./read_state.bend as St
import ./read_step.bend as Sp
import ./block_read.bend as Br
import ./call_read.bend as Cr
import ./field_spec.bend as S
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./talk_held.bend as H
import ./commands_held.bend as C

# The two readers
# ---------------

# frame: the function d knows the frames
type Taker is Data:
  Taker.none{}
  Taker.frame{d: Nat}

def Taker.ins(t: Taker) -> Nt.Ins:
  match t:
    case Taker.none{}: Bl.No()
    case Taker.frame{d}: Wk.Read.call(d)

# the reader bl is in the program fs, for the names ns and the cuts cs of a program with the functions us
def Taker.in(t: Taker, +bl: Nat, +ns: Nm.Names, +us: List<&2, B.Func>, +cs: C.Cuts(), +fs: R.Funs()) -> Data:
  match t:
    case Taker.none{}: Gc.And({cs == Nil{} : C.Cuts()}, Gc.Funs.in(Bl.Block.funs(bl, ns, Bl.No()), fs))
    case Taker.frame{+d}: Gc.And(Gc.Funs.in(Con{Cs.Part.fun(d, cs, ns), Bl.Block.funs(bl, ns, Wk.Read.call(d))}, fs), Cs.Cuts.named(cs, ns, us))

# What a block means
# ------------------

def pick.good(b: Bool, +i: B.Item, +x: B.Item, +e: {B.Item.is_good(i) == b : Bool}, h: {Bool.pick(Maybe<&2, B.Item>, b, Some{i}, None{}) == Some{x} : Maybe<&2, B.Item>}) -> {B.Item.is_good(x) == True{} : Bool}:
  match b:
    case True{}: (%K.some.inj(B.Item, i, x, h) : {B.Item.is_good(_) == True{} : Bool}; e)
    case False{}: K.none.some(B.Item, {B.Item.is_good(x) == True{} : Bool}, x, h)

def end.good(g: Maybe<&2, B.Got>, +x: B.Item, h: {B.Got.end(g) == Some{x} : Maybe<&2, B.Item>}) -> {B.Item.is_good(x) == True{} : Bool}:
  match g h:
    case Some{B.Got{Con{+i, Nil{}}, Nil{}}} h: pick.good(B.Item.is_good(i), i, x, {==}, h)
    case Some{B.Got{Con{_, Nil{}}, Con{_, _}}} h: K.none.some(B.Item, {B.Item.is_good(x) == True{} : Bool}, x, h)
    case Some{B.Got{Con{_, Con{_, _}}, _}} h: K.none.some(B.Item, {B.Item.is_good(x) == True{} : Bool}, x, h)
    case Some{B.Got{Nil{}, _}} h: K.none.some(B.Item, {B.Item.is_good(x) == True{} : Bool}, x, h)
    case None{} h: K.none.some(B.Item, {B.Item.is_good(x) == True{} : Bool}, x, h)

def go.good(left: B.Cells(), +bn: B.Names, +kids: B.Vals(), g: Maybe<&2, B.Got>, +x: B.Item, h: {B.Body.go(left, bn, kids, g) == Some{x} : Maybe<&2, B.Item>}) -> {B.Item.is_good(x) == True{} : Bool}:
  match left g h:
    case Nil{} Some{B.Got{+st, +rest}} h: end.good(Some{B.Got{st, rest}}, x, h)
    case Nil{} None{} h: K.none.some(B.Item, {B.Item.is_good(x) == True{} : Bool}, x, h)
    case Con{_, _} None{} h: K.none.some(B.Item, {B.Item.is_good(x) == True{} : Bool}, x, h)
    case Con{_, _} Some{B.Got{+st, Nil{}}} h: end.good(Some{B.Got{st, Nil{}}}, x, h)
    case Con{_, +more} Some{B.Got{+st, Con{B.Cell{+lo, +hi}, +rest}}} h: go.good(more, bn, kids, B.Word.read(bn, kids, B.Word.tag(hi), B.Word.count(hi), lo, st, rest), x, h)

def Size(+bs: S.Bytes()) -> Data:
  Hp.Ex(Nat, n => {By.len(bs) == Nat.mul(8n, n) : Nat})

def size.more(+a: S.Bytes(), +l: Nat, h: Hp.Ex(Nat, n => {l == Nat.mul(8n, n) : Nat}), +e: {By.len(a) == 8n+l : Nat}) -> Size(a):
  match h:
    case Tuple{+n, +en}: (1n+n, Equal.trans(Nat, By.len(a), 8n+l, Nat.mul(8n, 1n+n), e, Equal.trans(Nat, 8n+l, 8n+Nat.mul(8n, n), Nat.mul(8n, 1n+n), Equal.cong(Nat, Nat, k => 8n+k, l, Nat.mul(8n, n), en), Equal.sym(Nat, Nat.mul(8n, 1n+n), 8n+Nat.mul(8n, n), Sp.eight(n)))))

def map.some(+m: Maybe<&2, B.Cells()>, +c: B.Cell, +xs: B.Cells(), h: {Maybe.map(&2, B.Cells(), B.Cells(), ws => Con{c, ws}, m) == Some{xs} : Maybe<&2, B.Cells()>}) -> Hp.Ex(B.Cells(), ws => {m == Some{ws} : Maybe<&2, B.Cells()>}):
  match m:
    case Some{+ws}: (ws, {==})
    case None{}: K.none.some(B.Cells(), Hp.Ex(B.Cells(), ws => {None{} == Some{ws} : Maybe<&2, B.Cells()>}), xs, h)

# a block has whole words
def cells.size(bs: S.Bytes(), h: Hp.Ex(B.Cells(), xs => {B.Cells.of(bs) == Some{xs} : Maybe<&2, B.Cells()>})) -> Size(bs):
  match bs h:
    case Nil{} _: (0n, {==})
    case Con{+a, Nil{}} Tuple{+xs, h}: K.none.some(B.Cells(), Size(Con{a, Nil{}}), xs, h)
    case Con{+a, Con{+b, Nil{}}} Tuple{+xs, h}: K.none.some(B.Cells(), Size(Con{a, Con{b, Nil{}}}), xs, h)
    case Con{+a, Con{+b, Con{+c, Nil{}}}} Tuple{+xs, h}: K.none.some(B.Cells(), Size(Con{a, Con{b, Con{c, Nil{}}}}), xs, h)
    case Con{+a, Con{+b, Con{+c, Con{+d, Nil{}}}}} Tuple{+xs, h}: K.none.some(B.Cells(), Size(Con{a, Con{b, Con{c, Con{d, Nil{}}}}}), xs, h)
    case Con{+a, Con{+b, Con{+c, Con{+d, Con{+e, Nil{}}}}}} Tuple{+xs, h}: K.none.some(B.Cells(), Size(Con{a, Con{b, Con{c, Con{d, Con{e, Nil{}}}}}}), xs, h)
    case Con{+a, Con{+b, Con{+c, Con{+d, Con{+e, Con{+f, Nil{}}}}}}} Tuple{+xs, h}: K.none.some(B.Cells(), Size(Con{a, Con{b, Con{c, Con{d, Con{e, Con{f, Nil{}}}}}}}), xs, h)
    case Con{+a, Con{+b, Con{+c, Con{+d, Con{+e, Con{+f, Con{+g, Nil{}}}}}}}} Tuple{+xs, h}: K.none.some(B.Cells(), Size(Con{a, Con{b, Con{c, Con{d, Con{e, Con{f, Con{g, Nil{}}}}}}}}), xs, h)
    case Con{+a, Con{+b, Con{+c, Con{+d, Con{+e, Con{+f, Con{+g, Con{+w, +rest}}}}}}}} Tuple{+xs, h}: size.more(Con{a, Con{b, Con{c, Con{d, Con{e, Con{f, Con{g, Con{w, rest}}}}}}}}, By.len(rest), cells.size(rest, map.some(B.Cells.of(rest), B.Cell{B.Bytes.word(a, b, c, d), B.Bytes.word(e, f, g, w)}, xs, h)), {==})

def read.cells(+ws: Maybe<&2, B.Cells()>, +bn: B.Names, +kids: B.Vals(), +x: B.Item, h: {B.Body.read(bn, kids, ws) == Some{x} : Maybe<&2, B.Item>}) -> Gc.And({B.Item.is_good(x) == True{} : Bool}, Hp.Ex(B.Cells(), xs => {ws == Some{xs} : Maybe<&2, B.Cells()>})):
  match ws:
    case Some{+xs}: (go.good(xs, bn, kids, Some{B.Got{Nil{}, xs}}, x, h), (xs, {==}))
    case None{}: K.none.some(B.Item, Gc.And({B.Item.is_good(x) == True{} : Bool}, Hp.Ex(B.Cells(), xs => {None{} == Some{xs} : Maybe<&2, B.Cells()>})), x, h)

def Count(+bs: S.Bytes()) -> Nat:
  Nt.Byte.words(By.len(bs))

def count.of(+bs: S.Bytes(), h: Size(bs)) -> {By.len(bs) == Nat.mul(8n, Count(bs)) : Nat}:
  (+n, +e) = h
  %Equal.sym(Nat, By.len(bs), Nat.mul(8n, n), e) : {_ == Nat.mul(8n, Nt.Byte.words(_)) : Nat}
  %Equal.sym(Nat, Nt.Byte.words(Nat.mul(8n, n)), n, Equal.trans(Nat, Nt.Byte.words(Nat.mul(8n, n)), Nt.Byte.words(Pu.At(n, 0n)), n, Equal.cong(Nat, Nat, k => Nt.Byte.words(k), Nat.mul(8n, n), Pu.At(n, 0n), Bt.at.zero(n)), Bt.words.at(n))) : {Nat.mul(8n, n) == Nat.mul(8n, _) : Nat}
  {==}

# FACT: a row that means something has whole words, and means something good
def means.good(+bn: B.Names, +kids: B.Vals(), +bs: S.Bytes(), +x: B.Item, h: {B.Body.is(bn, kids, bs) == Some{x} : Maybe<&2, B.Item>}) -> Gc.And({B.Item.is_good(x) == True{} : Bool}, {By.len(bs) == Nat.mul(8n, Count(bs)) : Nat}):
  +p = {read.cells(B.Cells.of(bs), bn, kids, x, h) : Gc.And({B.Item.is_good(x) == True{} : Bool}, Hp.Ex(B.Cells(), xs => {B.Cells.of(bs) == Some{xs} : Maybe<&2, B.Cells()>}))}
  (L.fst({B.Item.is_good(x) == True{} : Bool}, Hp.Ex(B.Cells(), xs => {B.Cells.of(bs) == Some{xs} : Maybe<&2, B.Cells()>}), p),
    count.of(bs, cells.size(bs, L.snd({B.Item.is_good(x) == True{} : Bool}, Hp.Ex(B.Cells(), xs => {B.Cells.of(bs) == Some{xs} : Maybe<&2, B.Cells()>}), p))))

# What a reader gives
# -------------------

# the word w has the item x
def Shown(x: B.Item, +cs: C.Cuts(), +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +w: Nt.Wd) -> Data:
  Hp.Ex(Fl.Val, u => Gc.And(H.Item.made(x, cs, u), Gc.And({Re.Val.is_good(u, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(u), m, new, old, w))))

# the run z starts with the cells up to h, and with the stack at s. all: the row, at the address a
def Reads(x: B.Item, +cs: C.Cuts(), +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +all: S.Bytes(), +a: Nat, +h: Nat, +s: Nat, +top: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +z: Nt.Res) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(T.Mem(), o => Hp.Ex(Nat, i => Hp.Ex(C.Spots(), new2 => Hp.Ex(C.Spots(), old2 =>
    Gc.And({z == Nt.Res.ret{w, Hp.State.of(o, Hp.Regs.at(r, i), g)} : Nt.Res}, Gc.And(Gc.And(Gc.Le(h, i), Gc.Le(i, top)), Gc.And(Hp.Live(y, q, max, Hp.Regs.at(r, i), g, new2, old2), Gc.And(Ah.Keeps(m, new, old, o, new2, old2),
      Gc.And(Gc.Alt({w == Nt.Wd.none{} : Nt.Wd}, Shown(x, cs, o, new2, old2, w)), Gc.And(By.words(all, o, a), C.First(Nat.min(h, s), m, o))))))))))))

# a value needs no cuts
def Same(x: B.Item, +ds: C.Cuts(), +cs: C.Cuts()) -> Data:
  match x:
    case B.Item.val{_}: Unit
    case B.Item.hole{}: Unit
    case B.Item.call{_}: {ds == cs : C.Cuts()}

def shown.of(x: B.Item, +ds: C.Cuts(), +cs: C.Cuts(), +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +w: Nt.Wd, same: Same(x, ds, cs), good: {B.Item.is_good(x) == True{} : Bool}, h: Sp.Shows(x, ds, m, new, old, w)) -> Shown(x, cs, m, new, old, w):
  match x same good h:
    case B.Item.val{+v} _ good h: (v, ({==}, (good, h)))
    case B.Item.hole{} _ _ h: Empty.absurd(Shown(B.Item.hole{}, cs, m, new, old, w), h)
    case B.Item.call{Pa.Offer{+f, +vs, +hs}} +e good Tuple{+k, Tuple{has, h}}: (Fl.Val.fun{k, vs}, ((k, ((%e : Cs.Cuts.has(_, f, k, Fl.Val.length(vs)); has), {==})), (good, h)))

def shown.alt(+x: B.Item, +ds: C.Cuts(), +cs: C.Cuts(), +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +w: Nt.Wd, same: Same(x, ds, cs), good: {B.Item.is_good(x) == True{} : Bool}, h: Gc.Alt({w == Nt.Wd.none{} : Nt.Wd}, Sp.Shows(x, ds, m, new, old, w))) -> Gc.Alt({w == Nt.Wd.none{} : Nt.Wd}, Shown(x, cs, m, new, old, w)):
  match h:
    case Inl{e}: Inl{e}
    case Inr{h}: Inr{shown.of(x, ds, cs, m, new, old, w, same, good, h)}

# the reader starts in the state c, with the cells up to h
def Starts(+c: St.Ctx, +r: Gc.Regs, +h: Nat) -> Data:
  {St.C.r(c) == Hp.Regs.at(r, h) : Gc.Regs}

def At(+c: St.Ctx, +r: Gc.Regs, +h: Nat, +x: B.Item, +cs: C.Cuts(), +to: Nat, +z: Nt.Res) -> Data:
  Reads(x, cs, St.C.y(c), St.C.l(c), St.C.max(c), r, St.C.g(c), St.C.all(c), St.C.a(c), h, St.C.s(c), to, St.C.m0(c), St.C.new(c), St.C.old(c), z)

def hp.is(+c: St.Ctx, +r: Gc.Regs, +h: Nat, +e: Starts(c, r, h)) -> {St.C.hp(c) == h : Nat}:
  Equal.trans(Nat, Gc.Regs.hp(St.C.r(c)), Gc.Regs.hp(Hp.Regs.at(r, h)), h, Equal.cong(Gc.Regs, Nat, z => Gc.Regs.hp(z), St.C.r(c), Hp.Regs.at(r, h), e), St.at.hp(r, h))

def regs.is(+c: St.Ctx, +r: Gc.Regs, +h: Nat, +i: Nat, +e: Starts(c, r, h)) -> {Hp.Regs.at(St.C.r(c), i) == Hp.Regs.at(r, i) : Gc.Regs}:
  Equal.trans(Gc.Regs, Hp.Regs.at(St.C.r(c), i), Hp.Regs.at(Hp.Regs.at(r, h), i), Hp.Regs.at(r, i), Equal.cong(Gc.Regs, Gc.Regs, z => Hp.Regs.at(z, i), St.C.r(c), Hp.Regs.at(r, h), e), St.at.at(r, h, i))

def reads.of(+c: St.Ctx, +r: Gc.Regs, +h: Nat, +x: B.Item, +cs: C.Cuts(), +low: Nat, +to: Nat, +z: Nt.Res, +e: Starts(c, r, h), +up: Gc.Le(low, to), same: Same(x, St.C.cs(c), cs), good: {B.Item.is_good(x) == True{} : Bool}, f: Sp.Full.at(c, x, low, z)) -> At(c, r, h, x, cs, to, z):
  match f:
    case Tuple{+w, Tuple{+o, Tuple{+i, Tuple{+new2, Tuple{+old2, Tuple{er, Tuple{Tuple{lo, le}, Tuple{live, Tuple{keeps, Tuple{alt, Tuple{row, first}}}}}}}}}}}:
      (w, (o, (i, (new2, (old2, ((%regs.is(c, r, h, i, e) : {z == Nt.Res.ret{w, Hp.State.of(o, _, St.C.g(c))} : Nt.Res}; er), (((%hp.is(c, r, h, e) : Gc.Le(_, i); lo), K.le.trans(i, low, to, le, up)), ((%regs.is(c, r, h, i, e) : Hp.Live(St.C.y(c), St.C.l(c), St.C.max(c), _, St.C.g(c), new2, old2); live),
        (keeps, (shown.alt(x, St.C.cs(c), cs, o, new2, old2, w, same, good, alt), (row, (%hp.is(c, r, h, e) : C.First(Nat.min(_, St.C.s(c)), St.C.m0(c), o); first))))))))))))

def reads.quit(+c: St.Ctx, +r: Gc.Regs, +h: Nat, +x: B.Item, +cs: C.Cuts(), +to: Nat, +z: Nt.Res, +e: Starts(c, r, h), +up: Gc.Le(Nat.add(St.C.n(c), St.C.hp(c)), to), f: Cr.Quit(c, z)) -> At(c, r, h, x, cs, to, z):
  match f:
    case Tuple{+o, Tuple{+i, Tuple{+new2, Tuple{+old2, Tuple{er, Tuple{Tuple{lo, le}, Tuple{live, Tuple{keeps, Tuple{row, first}}}}}}}}}:
      (Nt.Wd.none{}, (o, (i, (new2, (old2, ((%regs.is(c, r, h, i, e) : {z == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(o, _, St.C.g(c))} : Nt.Res}; er), (((%hp.is(c, r, h, e) : Gc.Le(_, i); lo), K.le.trans(i, Nat.add(St.C.n(c), St.C.hp(c)), to, le, up)), ((%regs.is(c, r, h, i, e) : Hp.Live(St.C.y(c), St.C.l(c), St.C.max(c), _, St.C.g(c), new2, old2); live),
        (keeps, (Inl{{==}}, (row, (%hp.is(c, r, h, e) : C.First(Nat.min(_, St.C.s(c)), St.C.m0(c), o); first))))))))))))

# The run
# -------

def more.top(+n: Nat, +r: Gc.Regs, +h: Nat) -> Gc.Le(Nat.add(n, Gc.Regs.hp(Hp.Regs.at(r, h))), Nat.add(n, Nat.add(n, h))):
  %Equal.sym(Nat, Gc.Regs.hp(Hp.Regs.at(r, h)), h, St.at.hp(r, h)) : Gc.Le(Nat.add(n, _), Nat.add(n, Nat.add(n, h)))
  L.lin([n, h], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{0n}, L.P{L.V{0n}, L.V{1n}}}, [], Unit{}, {==})

def read.val(+fs: R.Funs(), +bl: Nat, +ns: Nm.Names, +fine: Ns.Names.fine(ns), +us: List<&2, B.Func>, +kids: B.Vals(), +y: Rt.Layout, +fit: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: T.Mem(), +r: Gc.Regs, +h: Nat, +g: Hp.Eng, +new: C.Spots(), +old: C.Spots(),
  +live: Hp.Live(y, q, max, Hp.Regs.at(r, h), g, new, old), +xs: S.Bytes(), +bs: S.Bytes(), +zs: S.Bytes(), +a: Nat, +n: Nat, +size: {By.len(bs) == Nat.mul(8n, n) : Nat}, +there: By.words(S.Plus(xs, S.Plus(bs, zs)), m, a), +t: Nat, +places: Bs.Places(y, m, Hp.Regs.at(r, h), new, old, n, a, By.len(S.Plus(xs, S.Plus(bs, zs))), Nat.add(n, h), t, List.length(&2, Fl.Val, kids)),
  +held: Bs.Kids.at(kids, m, new, old, t), +cs: C.Cuts(), +k: Nat, +steps: Gc.Le(Nat.add(Nat.mul(16n, n), 32n), k),
  +o: Nt.Ins, +linked: Gc.Funs.in(Bl.Block.funs(bl, ns, o), fs), +v: Fl.Val, +means: {B.Body.is(Ns.Names.of(ns, us), kids, bs) == Some{B.Item.val{v}} : Maybe<&2, B.Item>}, +good: {B.Item.is_good(B.Item.val{v}) == True{} : Bool}) ->
  Reads(B.Item.val{v}, cs, y, q, max, r, g, S.Plus(xs, S.Plus(bs, zs)), a, h, Nat.add(n, h), Nat.add(n, Nat.add(n, h)), m, new, old, Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.read(bl)}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(xs)}, Nt.Wd.num{Nat.add(By.len(xs), By.len(bs))}, Nt.Wd.adr{Nat.add(n, h)}], Hp.State.of(m, Hp.Regs.at(r, h), g), fs)):
  +c = Br.ctx(fs, bl, ns, o, linked, fine, us, kids, y, fit, q, max, m, Hp.Regs.at(r, h), g, new, old, live, xs, bs, zs, a, n, size, there, Nat.add(n, h), t, places, held, B.Item.val{v}, means, False{}, 0n, Nil{}, Unit{})
  reads.of(c, r, h, B.Item.val{v}, cs, Nat.add(n, Gc.Regs.hp(Hp.Regs.at(r, h))), Nat.add(n, Nat.add(n, h)), Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.read(bl)}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(xs)}, Nt.Wd.num{Nat.add(By.len(xs), By.len(bs))}, Nt.Wd.adr{Nat.add(n, h)}], Hp.State.of(m, Hp.Regs.at(r, h), g), fs), {==}, more.top(n, r, h), Unit{}, good, Br.full(fs, bl, ns, o, linked, fine, us, kids, y, fit, q, max, m, Hp.Regs.at(r, h), g, new, old, live, xs, bs, zs, a, n, size, there, Nat.add(n, h), t, places, held, v, means, k, steps))

def read.none(+fs: R.Funs(), +bl: Nat, +ns: Nm.Names, +fine: Ns.Names.fine(ns), +us: List<&2, B.Func>, +kids: B.Vals(), +y: Rt.Layout, +fit: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: T.Mem(), +r: Gc.Regs, +h: Nat, +g: Hp.Eng, +new: C.Spots(), +old: C.Spots(),
  +live: Hp.Live(y, q, max, Hp.Regs.at(r, h), g, new, old), +xs: S.Bytes(), +bs: S.Bytes(), +zs: S.Bytes(), +a: Nat, +n: Nat, +size: {By.len(bs) == Nat.mul(8n, n) : Nat}, +there: By.words(S.Plus(xs, S.Plus(bs, zs)), m, a), +t: Nat, +places: Bs.Places(y, m, Hp.Regs.at(r, h), new, old, n, a, By.len(S.Plus(xs, S.Plus(bs, zs))), Nat.add(n, h), t, List.length(&2, Fl.Val, kids)),
  +held: Bs.Kids.at(kids, m, new, old, t), +cs: C.Cuts(), +k: Nat, +steps: Gc.Le(Nat.add(Nat.mul(16n, n), 32n), k),
  +linked: Gc.Funs.in(Bl.Block.funs(bl, ns, Bl.No()), fs), +o: Pa.Offer, +means: {B.Body.is(Ns.Names.of(ns, us), kids, bs) == Some{B.Item.call{o}} : Maybe<&2, B.Item>}) ->
  Reads(B.Item.call{o}, cs, y, q, max, r, g, S.Plus(xs, S.Plus(bs, zs)), a, h, Nat.add(n, h), Nat.add(n, Nat.add(n, h)), m, new, old, Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.read(bl)}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(xs)}, Nt.Wd.num{Nat.add(By.len(xs), By.len(bs))}, Nt.Wd.adr{Nat.add(n, h)}], Hp.State.of(m, Hp.Regs.at(r, h), g), fs)):
  +c = Br.ctx(fs, bl, ns, Bl.No(), linked, fine, us, kids, y, fit, q, max, m, Hp.Regs.at(r, h), g, new, old, live, xs, bs, zs, a, n, size, there, Nat.add(n, h), t, places, held, B.Item.call{o}, means, False{}, 0n, Nil{}, Inl{({==}, {==})})
  reads.quit(c, r, h, B.Item.call{o}, cs, Nat.add(n, Nat.add(n, h)), Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.read(bl)}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(xs)}, Nt.Wd.num{Nat.add(By.len(xs), By.len(bs))}, Nt.Wd.adr{Nat.add(n, h)}], Hp.State.of(m, Hp.Regs.at(r, h), g), fs), {==}, more.top(n, r, h), Cr.main(fs, bl, ns, linked, fine, us, kids, y, fit, q, max, m, Hp.Regs.at(r, h), g, new, old, live, xs, bs, zs, a, n, size, there, Nat.add(n, h), t, places, held, o, means, k, steps))

def read.call(+fs: R.Funs(), +bl: Nat, +ns: Nm.Names, +fine: Ns.Names.fine(ns), +us: List<&2, B.Func>, +kids: B.Vals(), +y: Rt.Layout, +fit: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: T.Mem(), +r: Gc.Regs, +h: Nat, +g: Hp.Eng, +new: C.Spots(), +old: C.Spots(),
  +live: Hp.Live(y, q, max, Hp.Regs.at(r, h), g, new, old), +xs: S.Bytes(), +bs: S.Bytes(), +zs: S.Bytes(), +a: Nat, +n: Nat, +size: {By.len(bs) == Nat.mul(8n, n) : Nat}, +there: By.words(S.Plus(xs, S.Plus(bs, zs)), m, a), +t: Nat, +places: Bs.Places(y, m, Hp.Regs.at(r, h), new, old, n, a, By.len(S.Plus(xs, S.Plus(bs, zs))), Nat.add(n, h), t, List.length(&2, Fl.Val, kids)),
  +held: Bs.Kids.at(kids, m, new, old, t), +cs: C.Cuts(), +k: Nat, +steps: Gc.Le(Nat.add(Nat.mul(16n, n), 32n), k),
  +d: Nat, +linked: Gc.Funs.in(Con{Cs.Part.fun(d, cs, ns), Bl.Block.funs(bl, ns, Wk.Read.call(d))}, fs), +named: Cs.Cuts.named(cs, ns, us), +room: Cs.Room(y, Hp.Regs.at(r, h), n, Nat.add(n, h)), +f: Nt.Fn, +vs: Fl.Val, +hs: Nc.Holes(), +means: {B.Body.is(Ns.Names.of(ns, us), kids, bs) == Some{B.Item.call{Pa.Offer{f, vs, hs}}} : Maybe<&2, B.Item>},
  +good: {B.Item.is_good(B.Item.call{Pa.Offer{f, vs, hs}}) == True{} : Bool}) ->
  Reads(B.Item.call{Pa.Offer{f, vs, hs}}, cs, y, q, max, r, g, S.Plus(xs, S.Plus(bs, zs)), a, h, Nat.add(n, h), Nat.add(n, Nat.add(n, h)), m, new, old, Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.read(bl)}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(xs)}, Nt.Wd.num{Nat.add(By.len(xs), By.len(bs))}, Nt.Wd.adr{Nat.add(n, h)}], Hp.State.of(m, Hp.Regs.at(r, h), g), fs)):
  +one = {L.fst({Nt.Fun.find(fs, Nt.Fn.rt{Wk.Code.part(d)}) == Some{Cs.Part.fun(d, cs, ns)} : Maybe<&2, Nt.Fun>}, Gc.Funs.in(Bl.Block.funs(bl, ns, Wk.Read.call(d)), fs), linked) : {Nt.Fun.find(fs, Nt.Fn.rt{Wk.Code.part(d)}) == Some{Cs.Part.fun(d, cs, ns)} : Maybe<&2, Nt.Fun>}}
  +two = {L.snd({Nt.Fun.find(fs, Nt.Fn.rt{Wk.Code.part(d)}) == Some{Cs.Part.fun(d, cs, ns)} : Maybe<&2, Nt.Fun>}, Gc.Funs.in(Bl.Block.funs(bl, ns, Wk.Read.call(d)), fs), linked) : Gc.Funs.in(Bl.Block.funs(bl, ns, Wk.Read.call(d)), fs)}
  +c = Br.ctx(fs, bl, ns, Wk.Read.call(d), two, fine, us, kids, y, fit, q, max, m, Hp.Regs.at(r, h), g, new, old, live, xs, bs, zs, a, n, size, there, Nat.add(n, h), t, places, held, B.Item.call{Pa.Offer{f, vs, hs}}, means, False{}, d, cs, Inr{(room, ({==}, (one, named)))})
  reads.of(c, r, h, B.Item.call{Pa.Offer{f, vs, hs}}, cs, Nat.add(n, Nat.add(n, h)), Nat.add(n, Nat.add(n, h)), Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.read(bl)}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(xs)}, Nt.Wd.num{Nat.add(By.len(xs), By.len(bs))}, Nt.Wd.adr{Nat.add(n, h)}], Hp.State.of(m, Hp.Regs.at(r, h), g), fs), {==}, K.le.refl(Nat.add(n, Nat.add(n, h))), {==}, good, Cr.full(fs, bl, ns, d, cs, linked, fine, us, named, kids, y, fit, q, max, m, Hp.Regs.at(r, h), g, new, old, live, xs, bs, zs, a, n, size, there, Nat.add(n, h), t, places, held, room, f, vs, hs, means, k, steps))

def room.of(+y: Rt.Layout, +r: Gc.Regs, +h: Nat, +n: Nat, +most: Gc.Le(Nat.add(n, Nat.add(n, h)), Hp.Regs.most(y, r))) -> Cs.Room(y, Hp.Regs.at(r, h), n, Nat.add(n, h)):
  (Equal.cong(Nat, Nat, z => Nat.add(n, z), Gc.Regs.hp(Hp.Regs.at(r, h)), h, St.at.hp(r, h)), (%Equal.sym(Nat, Hp.Regs.most(y, Hp.Regs.at(r, h)), Hp.Regs.most(y, r), St.at.most(r, y, h)) : Gc.Le(Nat.add(n, Nat.add(n, h)), _); most))

# FACT: both readers read a row that means x
def read(x: B.Item, p: Taker, +fs: R.Funs(), +bl: Nat, +ns: Nm.Names, +fine: Ns.Names.fine(ns), +us: List<&2, B.Func>, +kids: B.Vals(), +y: Rt.Layout, +fit: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: T.Mem(), +r: Gc.Regs, +h: Nat, +g: Hp.Eng, +new: C.Spots(), +old: C.Spots(),
  +live: Hp.Live(y, q, max, Hp.Regs.at(r, h), g, new, old), +xs: S.Bytes(), +bs: S.Bytes(), +zs: S.Bytes(), +a: Nat, +n: Nat, +size: {By.len(bs) == Nat.mul(8n, n) : Nat}, +there: By.words(S.Plus(xs, S.Plus(bs, zs)), m, a), +t: Nat, +places: Bs.Places(y, m, Hp.Regs.at(r, h), new, old, n, a, By.len(S.Plus(xs, S.Plus(bs, zs))), Nat.add(n, h), t, List.length(&2, Fl.Val, kids)),
  +held: Bs.Kids.at(kids, m, new, old, t), +cs: C.Cuts(), +k: Nat, +steps: Gc.Le(Nat.add(Nat.mul(16n, n), 32n), k),
  +in: Taker.in(p, bl, ns, us, cs, fs), +most: Gc.Le(Nat.add(n, Nat.add(n, h)), Hp.Regs.most(y, r)), +means: {B.Body.is(Ns.Names.of(ns, us), kids, bs) == Some{x} : Maybe<&2, B.Item>}, +good: {B.Item.is_good(x) == True{} : Bool}) ->
  Reads(x, cs, y, q, max, r, g, S.Plus(xs, S.Plus(bs, zs)), a, h, Nat.add(n, h), Nat.add(n, Nat.add(n, h)), m, new, old, Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.read(bl)}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(xs)}, Nt.Wd.num{Nat.add(By.len(xs), By.len(bs))}, Nt.Wd.adr{Nat.add(n, h)}], Hp.State.of(m, Hp.Regs.at(r, h), g), fs)):
  match x p in means good:
    case B.Item.hole{} +p _ _ good: K.ff(Reads(B.Item.hole{}, cs, y, q, max, r, g, S.Plus(xs, S.Plus(bs, zs)), a, h, Nat.add(n, h), Nat.add(n, Nat.add(n, h)), m, new, old, Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.read(bl)}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(xs)}, Nt.Wd.num{Nat.add(By.len(xs), By.len(bs))}, Nt.Wd.adr{Nat.add(n, h)}], Hp.State.of(m, Hp.Regs.at(r, h), g), fs)), good)
    case B.Item.val{+v} Taker.none{} Tuple{_, +linked} +means +good: read.val(fs, bl, ns, fine, us, kids, y, fit, q, max, m, r, h, g, new, old, live, xs, bs, zs, a, n, size, there, t, places, held, cs, k, steps, Bl.No(), linked, v, means, good)
    case B.Item.val{+v} Taker.frame{+d} Tuple{+linked, _} +means +good: read.val(fs, bl, ns, fine, us, kids, y, fit, q, max, m, r, h, g, new, old, live, xs, bs, zs, a, n, size, there, t, places, held, cs, k, steps, Wk.Read.call(d), L.snd({Nt.Fun.find(fs, Nt.Fn.rt{Wk.Code.part(d)}) == Some{Cs.Part.fun(d, cs, ns)} : Maybe<&2, Nt.Fun>}, Gc.Funs.in(Bl.Block.funs(bl, ns, Wk.Read.call(d)), fs), linked), v, means, good)
    case B.Item.call{+o} Taker.none{} Tuple{_, +linked} +means _: read.none(fs, bl, ns, fine, us, kids, y, fit, q, max, m, r, h, g, new, old, live, xs, bs, zs, a, n, size, there, t, places, held, cs, k, steps, linked, o, means)
    case B.Item.call{Pa.Offer{+f, +vs, +hs}} Taker.frame{+d} Tuple{+linked, +named} +means +good: read.call(fs, bl, ns, fine, us, kids, y, fit, q, max, m, r, h, g, new, old, live, xs, bs, zs, a, n, size, there, t, places, held, cs, k, steps, d, linked, named, room.of(y, r, h, n, most), f, vs, hs, means, good)
