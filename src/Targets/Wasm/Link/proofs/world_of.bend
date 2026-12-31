# Link: the world of a linked module
# ==================================
#
# linked: the module of a linked program (Sl.Good) has each function of the program at its
# number, as the simulation asks (Wl.World). Labs: the program uses the labels of its code.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../Model/shared/shared/memory.bend as Mm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Module/proof.bend as Mp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../shared/proofs/fixed.bend as Fx
import ../../shared/proofs/func.bend as F
import ../../shared/proofs/items.bend as It
import ../../shared/proofs/inst.bend as In
import ../../shared/proofs/funs.bend as Fu
import ./nums.bend as Nu
import ./low.bend as Lo
import ./adds.bend as Ad
import ./rel.bend as Re
import ./fits.bend as Fi
import ./codes.bend as Cd
import ./bodies.bend as Bo
import ./slots.bend as Sl
import ./valid.bend as Va
import ./fine.bend as Fn
import ./world.bend as Wl
import ./host.bend as Ho
import ./subset.bend as Su
import ./arity.bend as Ar
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/nums.bend as Nms

def Bs() -> Data:
  List<&2, Word(8n)>

def Labs(gs: List<&2, Nt.Fun>, +n: Nu.Nums) -> Data:
  match gs:
    case Nil{}:
      Unit
    case Con{Nt.Fun{_, _, c}, rest}:
      K.P2(Wl.Ins.labs(c, n), Labs(rest, n))

# Numbers
# -------

def cut.bits(w: Word(Nms.n27())) -> {Fx.Cut(U32{Sd.Word.pad(Nms.n27(), 5n, w)}) == U32{Sd.Word.pad(Nms.n27(), 5n, w)} : U32}:
  match w:
    case WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WCon{+a8, WCon{+a9, WCon{+a10, WCon{+a11, WCon{+a12, WCon{+a13, WCon{+a14, WCon{+a15, WCon{+a16, WCon{+a17, WCon{+a18, WCon{+a19, WCon{+a20, WCon{+a21, WCon{+a22, WCon{+a23, WCon{+a24, WCon{+a25, WCon{+a26, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

# a word has all of a number below 2^27
def cut(+x: U32, +f: {N.fits(Nms.n27(), U32.to_nat(x)) == True{} : Bool}) -> {Fx.Cut(x) == x : U32}:
  +i = U32.to_nat(x)
  %U321.back(x) : {Fx.Cut(_) == _ : U32}
  %Equal.sym(U32, U32.from_nat(i), U32{N.from(Nms.n32(), i)}, N.u32.from(i)) : {Fx.Cut(_) == _ : U32}
  %N.pad(i, Nms.n27(), 5n, f) : {Fx.Cut(U32{_}) == U32{_} : U32}
  cut.bits(N.from(Nms.n27(), i))

# the word of a function has its number
def number(f: Nt.Fn, +n: Nu.Nums, +h: {N.fits(Nms.n27(), Sl.Num(n, f)) == True{} : Bool}) -> {Re.Lw(n, Nt.Wd.fun{f}) == U32.from_nat(Sl.Num(n, f)) : U32}:
  match f:
    case Nt.Fn.def{+s, +k, +u}:
      +x = Nu.Fun(n, s, k, u)
      Equal.trans(U32, Fx.Cut(x), x, U32.from_nat(U32.to_nat(x)), cut(x, h), Equal.sym(U32, U32.from_nat(U32.to_nat(x)), x, U321.back(x)))
    case Nt.Fn.rt{_}:
      {==}

# Functions
# ---------

# 32 bits hold the size of each function
def size(ss: Ho.Ss(), i: Nat, +s: Sl.Slot, +n: Nu.Nums, +e: {Sl.At(ss, i) == Some{s} : Maybe<&2, Sl.Slot>}, +h: {N.fits(Nms.n32(), F.len(F.Fns.bytes(Sl.Slots.fns(ss, n), Nil{}))) == True{} : Bool}) -> {N.fits(Nms.n32(), F.len(F.Fn.body(Lo.Low.fn(Sl.Slot.body(s), n), Nil{}))) == True{} : Bool}:
  match ss i:
    case Nil{} _:
      K.none.some(Sl.Slot, {N.fits(Nms.n32(), F.len(F.Fn.body(Lo.Low.fn(Sl.Slot.body(s), n), Nil{}))) == True{} : Bool}, s, e)
    case Con{+t, +rest} 0n:
      +f = Lo.Low.fn(Sl.Slot.body(t), n)
      +fs = Sl.Slots.fns(rest, n)
      %K.some.inj(Sl.Slot, t, s, e) : {N.fits(Nms.n32(), F.len(F.Fn.body(Lo.Low.fn(Sl.Slot.body(_), n), Nil{}))) == True{} : Bool}
      K.p2.fst({N.fits(Nms.n32(), F.len(F.Fn.body(f, Nil{}))) == True{} : Bool}, {N.fits(Nms.n32(), F.len(F.Fns.bytes(fs, Nil{}))) == True{} : Bool}, Va.size.one(f, fs, h))
    case Con{+t, +rest} 1n+j:
      +f = Lo.Low.fn(Sl.Slot.body(t), n)
      +fs = Sl.Slots.fns(rest, n)
      size(rest, j, s, n, e, K.p2.snd({N.fits(Nms.n32(), F.len(F.Fn.body(f, Nil{}))) == True{} : Bool}, {N.fits(Nms.n32(), F.len(F.Fns.bytes(fs, Nil{}))) == True{} : Bool}, Va.size.one(f, fs, h)))

def parts(b: Em.Body, -n: Nu.Nums) -> {Lo.Low.fn(b, n) == F.Fn{Va.Body.t(b), Wl.Body.ls(b), Lo.Low.code(Bo.Body.xs(b), n)} : F.Fn}:
  match b:
    case Em.Body{_, _, _}:
      {==}

# the function d in the list of the module
def has(+f: Nt.Fn, +k: Nat, +c: Nt.Ins, +ss: Ho.Ss(), +n: Nu.Nums, +i: Nat, +e: {Sl.At(ss, i) == Some{Sl.Slot.fun{Nt.Fun{f, k, c}}} : Maybe<&2, Sl.Slot>}) ->
  {List.get(&2, F.Fn, Sl.Slots.fns(ss, n), i) == Some{F.Fn{Em.Type.words(k), Wl.Body.ls(Em.Fun.put(Nt.Fun{f, k, c})), Wl.Code(Nt.Fun{f, k, c}, n)}} : Maybe<&2, F.Fn>}:
  +d = {Nt.Fun{f, k, c} : Nt.Fun}
  +b = Em.Fun.put(d)
  %Va.put.type(f, k, c) : {List.get(&2, F.Fn, Sl.Slots.fns(ss, n), i) == Some{F.Fn{_, Wl.Body.ls(b), Wl.Code(d, n)}} : Maybe<&2, F.Fn>}
  %parts(b, n) : {List.get(&2, F.Fn, Sl.Slots.fns(ss, n), i) == Some{_} : Maybe<&2, F.Fn>}
  Ho.fns.at(ss, i, n, Sl.Slot.fun{d}, e)

# what each part of Good gives: the program is fs, and all its functions are in the module
def Of(+fs: List<&2, Nt.Fun>, +ss: Ho.Ss(), +n: Nu.Nums, +w: Nat, +a: Nat, +r: Nat, +ns: Bs()) -> Data:
  K.P2({N.fits(Nms.n27(), List.length(&2, Sl.Slot, ss)) == True{} : Bool}, K.P2({Fi.Below(fs, w) == True{} : Bool}, K.P2({Nat.is_le(w, Nt.Fun.limit()) == True{} : Bool},
    K.P2({N.fits(Nms.n32(), F.len(F.Fns.bytes(Sl.Slots.fns(ss, n), Nil{}))) == True{} : Bool}, Bo.Here(Va.Cn(w, Sl.Slots.fns(ss, n), a, r, ns), n, fs, w)))))

def here(+f: Nt.Fn, +k: Nat, +c: Nt.Ins, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +ss: Ho.Ss(), +n: Nu.Nums, +w: Nat, +a: Nat, +r: Nat, +ns: Bs(), -lim: Word(Nms.n64()), +bits: List<&2, Bool>, h: Of(fs, ss, n, w, a, r, ns),
  +e: {Sl.At(ss, Sl.Num(n, f)) == Some{Sl.Slot.fun{Nt.Fun{f, k, c}}} : Maybe<&2, Sl.Slot>}, +hl: {Nat.is_lt(k, Nt.Fun.limit()) == True{} : Bool}, +hk: {Nat.is_lt(k, w) == True{} : Bool}, +v: {Nt.Ins.is_valid(c, k, fs, ds, Nt.Fn.depth(f, ds)) == True{} : Bool}, lb: Wl.Ins.labs(c, n)) ->
  Wl.Here(Nt.Fun{f, k, c}, In.Fx(Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns), lim, bits), In.Out(Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns), bits), n, fs, ds):
  (+h1, g1) = h
  (+h2, g2) = g1
  (+h3, g3) = g2
  (+h4, h5) = g3
  +i = Sl.Num(n, f)
  +d = {Nt.Fun{f, k, c} : Nt.Fun}
  +s = {Sl.Slot.fun{d} : Sl.Slot}
  +gs = Sl.Slots.fns(ss, n)
  +m = Mp.Mod(w, gs, a, r, ns)
  +cn = Va.Cn(w, gs, a, r, ns)
  +j = List.length(&2, Sl.Slot, ss)
  +lt = {Va.at.lt(ss, i, s, e) : {Nat.is_lt(i, j) == True{} : Bool}}
  +fi = {Su.number.fits(ss, i, s, h1, e) : {N.fits(Nms.n32(), i) == True{} : Bool}}
  +ht = {Va.types(w, gs, a, r, ns, n, h3) : Fi.Types(Ad.Cx{cn, n, Ad.Lim.none{}, Nil{}}, w)}
  +fw = {K.p2.snd({Fi.Cn.ts(cn) == Mp.Types(w) : List<&2, It.Ty>}, {N.fits(Nms.n32(), 2n+w) == True{} : Bool}, ht) : {N.fits(Nms.n32(), 2n+w) == True{} : Bool}}
  (Fu.fun(m, lim, bits, i, Em.Type.words(k), Wl.Body.ls(Em.Fun.put(d)), Wl.Code(d, n), k, fi, has(f, k, c, ss, n, i, e), Fi.type.at(Ad.Cx{cn, n, Ad.Lim.none{}, Nil{}}, w, k, ht, hk)),
    ((Fu.entry(m, bits, Nil{}, 0n, In.Zero(), Nil{}, i, Su.count(w, ss, n, a, r, ns, h1), (%Equal.sym(Nat, List.length(&2, F.Fn, gs), j, Fn.fns.len(ss, n)) : {Nat.is_lt(i, _) == True{} : Bool}; lt : {Nat.is_lt(i, In.Mod.count(m)) == True{} : Bool})),
      number(f, n, N.fits.le(Nms.n27(), i, j, K.lt.weak(i, j, lt), h1))),
      (Ar.kinds(fs, w, gs, a, r, ns, lim, bits, k, fw, hk, h2), (v, (Bo.fits.sum(Cd.Ins.binds(c), 2n+k, Nms.n31(), Bo.few(f, c, k, cn, n, fs, ds, Nt.Fn.depth(f, ds), w, h5, v, size(ss, i, s, n, e, h4)), Bo.words.fit(k, hl)), lb)))))

# all of them
def world(gs: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +ss: Ho.Ss(), +n: Nu.Nums, +w: Nat, +a: Nat, +r: Nat, +ns: Bs(), -lim: Word(Nms.n64()), +bits: List<&2, Bool>, +h: Of(fs, ss, n, w, a, r, ns), hp: Sl.Placed(gs, ss, n),
  +hv: {Nt.Fun.all_valid(gs, fs, ds) == True{} : Bool}, +hb: {Fi.Below(gs, w) == True{} : Bool}, lb: Labs(gs, n)) -> Wl.World(gs, In.Fx(Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns), lim, bits), In.Out(Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns), bits), n, fs, ds):
  match gs:
    case Nil{}:
      Unit{}
    case Con{Nt.Fun{+f, +k, +c}, +rest}:
      (p1, p2) = hp
      (l1, l2) = lb
      +x = Nat.is_lt(k, Nt.Fun.limit())
      +y = Nt.Ins.is_valid(c, k, fs, ds, Nt.Fn.depth(f, ds))
      +z = Nt.Fun.all_valid(rest, fs, ds)
      +xy = K.and.l(x && y, z, hv)
      (here(f, k, c, fs, ds, ss, n, w, a, r, ns, lim, bits, h, p1, K.and.l(x, y, xy), K.and.l(Nat.is_lt(k, w), Fi.Below(rest, w), hb), K.and.r(x, y, xy), l1),
        world(rest, fs, ds, ss, n, w, a, r, ns, lim, bits, h, p2, K.and.r(x && y, z, hv), K.and.r(Nat.is_lt(k, w), Fi.Below(rest, w), hb), l2))

# A linked program
# ----------------

def Nums(l: Sl.Linked) -> Nu.Nums:
  match l:
    case Sl.Linked{_, n, _, _, _, _}:
      n

def linked(l: Sl.Linked, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, -lim: Word(Nms.n64()), +bits: List<&2, Bool>, h: Sl.Good(l, fs), v: Fn.Valid(fs, ds), lb: Labs(fs, Nums(l))) -> Wl.World(fs, In.Fx(Sl.Linked.mod(l), lim, bits), In.Out(Sl.Linked.mod(l), bits), Nums(l), fs, ds):
  match l:
    case Sl.Linked{+ss, +n, +w, +a, +r, +ns}:
      (h1, k2) = h
      (+h2, k3) = k2
      (_, k4) = k3
      (_, k5) = k4
      (_, k6) = k5
      (+h6, k7) = k6
      (+h7, k8) = k7
      (+h8, k9) = k8
      (h9, _) = k9
      (v1, _) = v
      +gs = Sl.Slots.fns(ss, n)
      +cn = Va.Cn(w, gs, a, r, ns)
      +ht = {Va.types(w, gs, a, r, ns, n, h8) : Fi.Types(Ad.Cx{cn, n, Ad.Lim.none{}, Nil{}}, w)}
      +o = {(h6, (h7, (h8, (N.fits.part(5n, Nms.n32(), F.len(F.Fns.bytes(gs, Nil{})), h9), (h1, (Va.cn.regs(w, gs, a, r, ns), (Va.placed(fs, w, ss, a, r, ns, n, ht, h2, h7, h6), (ht, h7)))))))) : Of(fs, ss, n, w, a, r, ns)}
      world(fs, fs, ds, ss, n, w, a, r, ns, lim, bits, o, h2, v1, h7, lb)
