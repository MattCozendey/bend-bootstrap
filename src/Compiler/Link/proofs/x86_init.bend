# Link: static SlotInv and SlotsInv from Sl.Good
# ===============================================
#
# Proves Wd.SlotsInv(ss, n, cn) from Sl.Good(l, fs) and Fn.Valid(fs, ds):
# 1. num_lab.is_cut & num_fn.is_cut: every label and function number fits in 28 bits.
# 2. peak_sets.le_ps: Ob.Depth.peak + Ad.Sets <= Ob.Depth.ps < 2^31.
# 3. def_init.fun: Wd.DefInit holds for every Em.Fun.put(d) (and exports).
# 4. call_arity.fun: Wd.CallArityOk holds for every Em.Fun.put(d) (and exports).
# 5. slots_inv.of_good: Wd.SlotsInv(ss, n, cn) for the full slot list.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Object/impl.bend as Ob
import ../../Runtime/impl.bend as Rt
import ../../Module/impl.bend as Md
import ../../Module/proof.bend as Mp
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/word.bend as W
import ../../shared/wasm/half.bend as H
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/numop.bend as Q
import ../../shared/wasm/index.bend as I
import ../../shared/wasm/fixed.bend as Fx
import ../../shared/wasm/code.bend as C
import ../../shared/wasm/func.bend as F
import ../../shared/wasm/items.bend as It
import ../../shared/wasm/valid.bend as V
import ../../shared/wasm/typed.bend as T
import ../../shared/wasm/modvalid.bend as Mv
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ./nums.bend as Nu
import ./low.bend as Lo
import ./adds.bend as Ad
import ./fits.bend as Fi
import ./codes.bend as Co
import ./locals.bend as Lc
import ./bodies.bend as Bo
import ./slots.bend as Sl
import ./valid.bend as Va
import ./fine.bend as Fn
import ./world_of.bend as Wo
import ./num_func.bend as NF
import ./num_hash.bend as NH
import ./num_edit.bend as NE
import ./num_slots.bend as NL
import ./num_parts.bend as NP
import ./num_pages.bend as NPa
import ./num_state.bend as NS
import ./num_step.bend as NSp
import ./num_first.bend as NFi
import ./num_whole.bend as NW
import ./num_new.bend as NNe
import ./num_nat.bend as NN
import ./num_mem.bend as NMe
import ./num_members.bend as NM
import ./num_reg.bend as NRe
import ./module_laws.bend as ML
import ./x86_emit.bend as Xe
import ./x86_mem.bend as XMm
import ./x86_op.bend as Op
import ./x86_call.bend as Ca
import ./x86_world.bend as Wd
import ./x86_step.bend as Xs
import ./x86_sim.bend as Sm

def Bs() -> Data:
  List<&2, Word(8n)>

def Is() -> Data:
  List<&2, Em.Instr>

# ---------------------------------------------------------------------------
# 1. Fx.is_cut for all Nu.Lab and Nu.Fun from Nu.Made(n)
# ---------------------------------------------------------------------------

def is_cut.pad27(w: Word(27n)) -> {Fx.is_cut(U32{Sd.Word.pad(27n, 5n, w)}) == True{} : Bool}:
  match w:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def is_cut.of_small(+x: U32, h: {Fx.small(x) == True{} : Bool}) -> {Fx.is_cut(x) == True{} : Bool}:
  +w = Sd.Word.low(27n, 5n, H.bits(x))
  %Fx.small.eq(x, h) : {Fx.is_cut(_) == True{} : Bool}
  is_cut.pad27(w)

def num_lab.is_cut(+n: Nu.Nums, +k: Bs(), hm: Nu.Made(n)) -> {Fx.is_cut(Nu.Lab(n, k)) == True{} : Bool}:
  is_cut.of_small(Nu.Lab(n, k), Nu.small(n, k, hm))

def fns.go.zero(t: Ob.Fns) -> {Ob.Fns.go(t, 0) == 0 : U32}:
  match t:
    case Ob.Fns.none{}: {==}
    case Ob.Fns.node{_, lo, _}: fns.go.zero(lo)

def word.full.eq_fill(k: Nat, w: Word(k), h: {N.full(k, w) == True{} : Bool}) -> {w == Sd.Word.fill(k, True{}) : Word(k)}:
  match k w h:
    case 0n WNil{} _: {==}
    case 1n+p WCon{True{}, +t} h0:
      Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z}, t, Sd.Word.fill(p, True{}), word.full.eq_fill(p, t, h0))
    case 1n+p WCon{False{}, +t} hf:
      K.ff({WCon{False{}, t} == WCon{True{}, Sd.Word.fill(p, True{})} : Word(1n+p)}, hf)

def u32.not_full_of_ne_max.go(b: Bool, +w: Word(32n),
  eb: {N.full(32n, w) == b : Bool}, hne: {U32.is_eq(U32{w}, 4294967295) == False{} : Bool}) -> {b == False{} : Bool}:
  match b eb:
    case False{} _: {==}
    case True{} ef:
      +ew: {w == Sd.Word.fill(32n, True{}) : Word(32n)} = word.full.eq_fill(32n, w, ef)
      +ex: {U32{w} == 4294967295 : U32} = Equal.cong(Word(32n), U32, z => U32{z}, w, Sd.Word.fill(32n, True{}), ew)
      +ht: {U32.is_eq(U32{w}, 4294967295) == True{} : Bool} = Wd.u32.eq.true_of_eq(U32{w}, 4294967295, ex)
      Equal.trans(Bool, True{}, U32.is_eq(U32{w}, 4294967295), False{}, Equal.sym(Bool, U32.is_eq(U32{w}, 4294967295), True{}, ht), hne)

def u32.to_nat_lt_max_fits(x: U32, hne: {U32.is_eq(x, 4294967295) == False{} : Bool}) ->
  {N.fits(32n, 1n+U32.to_nat(x)) == True{} : Bool}:
  match x hne:
    case U32{+w} hne0:
      +hnf: {N.full(32n, w) == False{} : Bool} = u32.not_full_of_ne_max.go(N.full(32n, w), w, {==}, hne0)
      +e1: {N.from(32n, 1n+N.to(32n, w)) == Word.inc(32n, w) : Word(32n)} =
        Equal.cong(Word(32n), Word(32n), z => Word.inc(32n, z), N.from(32n, N.to(32n, w)), w, Q.inc.to(32n, w))
      +e2: {N.to(32n, Word.inc(32n, w)) == 1n+N.to(32n, w) : Nat} =
        Equal.trans(Nat, N.to(32n, Word.inc(32n, w)), N.bump(N.full(32n, w), N.to(32n, w)), 1n+N.to(32n, w),
          N.inc.nat(32n, w), (%Equal.sym(Bool, N.full(32n, w), False{}, hnf) : {N.bump(_, N.to(32n, w)) == 1n+N.to(32n, w) : Nat}; {==}))
      N.eq.fits(32n, 1n+N.to(32n, w),
        Equal.trans(Nat, N.to(32n, N.from(32n, 1n+N.to(32n, w))), N.to(32n, Word.inc(32n, w)), 1n+N.to(32n, w),
          Equal.cong(Word(32n), Nat, z => N.to(32n, z), N.from(32n, 1n+N.to(32n, w)), Word.inc(32n, w), e1), e2))

def u32.inc.from_nat(+k: Nat) -> {U32.inc(U32.from_nat(k)) == U32.from_nat(1n+k) : U32}:
  Equal.trans(U32, U32.inc(U32.from_nat(k)), U32.inc(U32{N.from(32n, k)}), U32.from_nat(1n+k),
    Equal.cong(U32, U32, z => U32.inc(z), U32.from_nat(k), U32{N.from(32n, k)}, N.u32.from(k)),
    Equal.sym(U32, U32.from_nat(1n+k), U32{N.from(32n, 1n+k)}, N.u32.from(1n+k)))

def slots.where.lt.if(here: Bool, +i: U32, +rest: Maybe<&2, U32>, +idx: U32, +n: Nat, +m: Nat,
  +ei: {i == U32.from_nat(n) : U32}, +hf: {N.fits(32n, Nat.add(n, 1n+m)) == True{} : Bool},
  e: {NS.Where.if(here, i, rest) == Some{idx} : Maybe<&2, U32>},
  hr: {rest == Some{idx} : Maybe<&2, U32>} -> {Nat.is_lt(U32.to_nat(idx), Nat.add(1n+n, m)) == True{} : Bool}) ->
  {Nat.is_lt(U32.to_nat(idx), Nat.add(n, 1n+m)) == True{} : Bool}:
  match here e:
    case True{} e0:
      +eidx: {i == idx : U32} = K.some.inj(U32, i, idx, e0)
      +hfn: {N.fits(32n, n) == True{} : Bool} = N.fits.le(32n, n, Nat.add(n, 1n+m), K.le.add(n, 1n+m), hf)
      +etn: {U32.to_nat(idx) == n : Nat} =
        Equal.trans(Nat, U32.to_nat(idx), U32.to_nat(U32.from_nat(n)), n,
          Equal.cong(U32, Nat, z => U32.to_nat(z), idx, U32.from_nat(n), Equal.trans(U32, idx, i, U32.from_nat(n), Equal.sym(U32, i, idx, eidx), ei)),
          I.to.from(n, hfn))
      %Equal.sym(Nat, U32.to_nat(idx), n, etn) : {Nat.is_lt(_, Nat.add(n, 1n+m)) == True{} : Bool}
      K.le.lt(n, Nat.add(n, 1n+m),
        (%Equal.sym(Nat, Nat.add(n, 1n+m), 1n+Nat.add(n, m), K.add.succ(n, m)) : {Nat.is_le(1n+n, _) == True{} : Bool};
         K.le.add(n, m)))
    case False{} e0:
      %Equal.sym(Nat, Nat.add(n, 1n+m), 1n+Nat.add(n, m), K.add.succ(n, m)) : {Nat.is_lt(U32.to_nat(idx), _) == True{} : Bool}
      hr(e0)

def slots.where.lt(ss: List<&2, Lk.Slot>, +i: U32, +n: Nat, +z: Lk.Func, +idx: U32,
  +ei: {i == U32.from_nat(n) : U32},
  +hf: {N.fits(32n, Nat.add(n, NL.Len(ss))) == True{} : Bool},
  e: {NS.Slots.where(ss, i, z) == Some{idx} : Maybe<&2, U32>}) ->
  {Nat.is_lt(U32.to_nat(idx), Nat.add(n, NL.Len(ss))) == True{} : Bool}:
  match ss e hf:
    case Nil{} e0 _: K.none.some(U32, {Nat.is_lt(U32.to_nat(idx), Nat.add(n, 0n)) == True{} : Bool}, idx, e0)
    case Con{+s, +rest} e0 hf0:
      +einc: {U32.inc(i) == U32.from_nat(1n+n) : U32} =
        Equal.trans(U32, U32.inc(i), U32.inc(U32.from_nat(n)), U32.from_nat(1n+n),
          Equal.cong(U32, U32, q => U32.inc(q), i, U32.from_nat(n), ei), u32.inc.from_nat(n))
      +hfr: {N.fits(32n, Nat.add(1n+n, NL.Len(rest))) == True{} : Bool} =
        (%K.add.succ(n, NL.Len(rest)) : {N.fits(32n, _) == True{} : Bool}; hf0)
      slots.where.lt.if(NS.Slot.is(s, z), i, NS.Slots.where(rest, U32.inc(i), z), idx, n, NL.Len(rest), ei, hf0, e0,
        er => slots.where.lt(rest, U32.inc(i), 1n+n, z, idx, einc, hfr, er))

def first.elim(a: Maybe<&2, U32>, +b: Maybe<&2, U32>, +idx: U32, -R: Type,
  e: {NE.First(U32, a, b) == Some{idx} : Maybe<&2, U32>},
  fa: {a == Some{idx} : Maybe<&2, U32>} -> R,
  fb: {b == Some{idx} : Maybe<&2, U32>} -> R) -> R:
  match a e:
    case Some{+x} e0: fa(e0)
    case None{} e0: fb(e0)

def parts.where.lt(ps: NP.Ps(), +n: Nat, +z: Lk.Func, +idx: U32,
  ch: NP.Chain(ps, n),
  +hf: {N.fits(32n, Nat.add(n, NP.Total(ps))) == True{} : Bool},
  e: {NS.Parts.where(ps, z) == Some{idx} : Maybe<&2, U32>}) ->
  {Nat.is_lt(U32.to_nat(idx), Nat.add(n, NP.Total(ps))) == True{} : Bool}:
  match ps ch hf e:
    case Nil{} _ _ e0: K.none.some(U32, {Nat.is_lt(U32.to_nat(idx), Nat.add(n, 0n)) == True{} : Bool}, idx, e0)
    case Con{Lk.Part{_, +i, +ss}, +rest} ch0 hf0 e0:
      (ei, chr) = ch0
      +eassoc: {Nat.add(n, Nat.add(NL.Len(ss), NP.Total(rest))) == Nat.add(Nat.add(n, NL.Len(ss)), NP.Total(rest)) : Nat} =
        Equal.sym(Nat, Nat.add(Nat.add(n, NL.Len(ss)), NP.Total(rest)), Nat.add(n, Nat.add(NL.Len(ss), NP.Total(rest))), K.add.assoc(n, NL.Len(ss), NP.Total(rest)))
      +hfs: {N.fits(32n, Nat.add(n, NL.Len(ss))) == True{} : Bool} =
        N.fits.le(32n, Nat.add(n, NL.Len(ss)), Nat.add(n, Nat.add(NL.Len(ss), NP.Total(rest))),
          (%Equal.sym(Nat, Nat.add(n, Nat.add(NL.Len(ss), NP.Total(rest))), Nat.add(Nat.add(n, NL.Len(ss)), NP.Total(rest)), eassoc) : {Nat.is_le(Nat.add(n, NL.Len(ss)), _) == True{} : Bool};
           K.le.add(Nat.add(n, NL.Len(ss)), NP.Total(rest))), hf0)
      +hfr: {N.fits(32n, Nat.add(Nat.add(n, NL.Len(ss)), NP.Total(rest))) == True{} : Bool} =
        (%eassoc : {N.fits(32n, _) == True{} : Bool}; hf0)
      first.elim(NS.Slots.where(ss, i, z), NS.Parts.where(rest, z), idx,
        {Nat.is_lt(U32.to_nat(idx), Nat.add(n, Nat.add(NL.Len(ss), NP.Total(rest)))) == True{} : Bool}, e0,
        es => K.le.lt(U32.to_nat(idx), Nat.add(n, Nat.add(NL.Len(ss), NP.Total(rest))),
          K.le.trans(1n+U32.to_nat(idx), Nat.add(n, NL.Len(ss)), Nat.add(n, Nat.add(NL.Len(ss), NP.Total(rest))),
            K.lt.le(U32.to_nat(idx), Nat.add(n, NL.Len(ss)), slots.where.lt(ss, i, n, z, idx, ei, hfs, es)),
            (%Equal.sym(Nat, Nat.add(n, Nat.add(NL.Len(ss), NP.Total(rest))), Nat.add(Nat.add(n, NL.Len(ss)), NP.Total(rest)), eassoc) : {Nat.is_le(Nat.add(n, NL.Len(ss)), _) == True{} : Bool};
             K.le.add(Nat.add(n, NL.Len(ss)), NP.Total(rest))))),
        er => (%Equal.sym(Nat, Nat.add(n, Nat.add(NL.Len(ss), NP.Total(rest))), Nat.add(Nat.add(n, NL.Len(ss)), NP.Total(rest)), eassoc) : {Nat.is_lt(U32.to_nat(idx), _) == True{} : Bool};
               parts.where.lt(rest, Nat.add(n, NL.Len(ss)), z, idx, chr, hfr, er)))

def where.is_cut.go(m: Maybe<&2, U32>, +l: Lk.Linked, +z: Lk.Func,
  ch: NP.Chain(Lk.Linked.parts(l), 0n),
  +esz: {Lk.Linked.size(l) == NP.Total(Lk.Linked.parts(l)) : Nat},
  +hf27: {N.fits(27n, Lk.Linked.size(l)) == True{} : Bool},
  em: {NS.Parts.where(Lk.Linked.parts(l), z) == m : Maybe<&2, U32>}) ->
  {Fx.is_cut(Maybe.default(&2, U32, m, 0)) == True{} : Bool}:
  match m em:
    case None{} _: {==}
    case Some{+idx} e0:
      +hf32: {N.fits(32n, NP.Total(Lk.Linked.parts(l))) == True{} : Bool} =
        (%esz : {N.fits(32n, _) == True{} : Bool}; N.fits.more(27n, 5n, Lk.Linked.size(l), hf27))
      +hlt_tot: {Nat.is_lt(U32.to_nat(idx), NP.Total(Lk.Linked.parts(l))) == True{} : Bool} =
        parts.where.lt(Lk.Linked.parts(l), 0n, z, idx, ch, hf32, e0)
      +hlt_sz: {Nat.is_lt(U32.to_nat(idx), Lk.Linked.size(l)) == True{} : Bool} =
        (%Equal.sym(Nat, Lk.Linked.size(l), NP.Total(Lk.Linked.parts(l)), esz) : {Nat.is_lt(U32.to_nat(idx), _) == True{} : Bool}; hlt_tot)
      is_cut.of_small(idx, Va.small(idx, Lk.Linked.size(l), hlt_sz, hf27))

def where.is_cut(+deep: Nat, +g: NRe.Reg(), +l: Lk.Linked, +z: Lk.Func,
  +pa: {Lk.Linked.parts(l) == NW.All(deep, l) : NP.Ps()},
  +hf27: {N.fits(27n, Lk.Linked.size(l)) == True{} : Bool},
  h: NW.Facts(deep, g, l)) ->
  {Fx.is_cut(NS.Where(l, z)) == True{} : Bool}:
  (c, h1) = h
  (_, h2) = h1
  (_, h3) = h2
  (hn, _) = h3
  +ep = Equal.sym(NP.Ps(), Lk.Linked.parts(l), NW.All(deep, l), pa)
  +ch: NP.Chain(Lk.Linked.parts(l), 0n) = (%ep : NP.Chain(_, 0n); c)
  +esz: {Lk.Linked.size(l) == NP.Total(Lk.Linked.parts(l)) : Nat} = (%ep : {Lk.Linked.size(l) == NP.Total(_) : Nat}; hn)
  where.is_cut.go(NS.Parts.where(Lk.Linked.parts(l), z), l, z, ch, esz, hf27, {==})

def num_fn.zero_of_max(+l: Lk.Linked, +s: Nt.Side, +k: Bs(), +u: Nat,
  e0: {U32.is_eq(U32.from_nat(u), 4294967295) == True{} : Bool}) ->
  {Nb.Num.fn(l, Nt.Home.def{s, k}, u) == 0 : U32}:
  +tf = Lk.Member.fns(Lk.Homes.get(Lk.Member, Nt.Home.def{s, k}, Lk.Linked.members(l)))
  +emax: {U32.from_nat(u) == 4294967295 : U32} = Q.eq.of(U32.from_nat(u), 4294967295, e0)
  +einc: {U32.inc(U32.from_nat(u)) == 0 : U32} =
    (%Equal.sym(U32, U32.from_nat(u), 4294967295, emax) : {U32.inc(_) == 0 : U32}; {==})
  %NM.num.of(Nt.Home.def{s, k}, l, u, {==}) : {_ == 0 : U32}
  %Equal.sym(U32, U32.inc(U32.from_nat(u)), 0, einc) : {Ob.Fns.go(tf, _) == 0 : U32}
  fns.go.zero(tf)

def num_fn.mod_u32(+l: Lk.Linked, +s: Nt.Side, +k: Bs(), +u: Nat) ->
  {Nb.Num.fn(l, Nt.Home.def{s, k}, u) == Nb.Num.fn(l, Nt.Home.def{s, k}, U32.to_nat(U32.from_nat(u))) : U32}:
  +u1 = U32.to_nat(U32.from_nat(u))
  +tf = Lk.Member.fns(Lk.Homes.get(Lk.Member, Nt.Home.def{s, k}, Lk.Linked.members(l)))
  %NM.num.of(Nt.Home.def{s, k}, l, u, {==}) : {_ == Nb.Num.fn(l, Nt.Home.def{s, k}, u1) : U32}
  %NM.num.of(Nt.Home.def{s, k}, l, u1, {==}) : {NMe.Num(Lk.Linked.members(l), Nt.Home.def{s, k}, u) == _ : U32}
  Equal.cong(U32, U32, x => Ob.Fns.go(tf, U32.inc(x)), U32.from_nat(u), U32.from_nat(u1),
    Equal.sym(U32, U32.from_nat(u1), U32.from_nat(u), Op.u32.from_to_nat(U32.from_nat(u))))

def num_fn.is_cut.if(eq: Bool, +rt: Ob.Obj, +ps: List<&2, Nb.Part>, +s: Nt.Side, +k: Bs(), +u: Nat,
  +new: {Nb.Parts.are_new(ps, [Nb.Part{Nt.Home.rt{}, rt}]) == True{} : Bool},
  +fits: {Lk.Linked.fits(Nb.Parts.linked(rt, ps)) == True{} : Bool},
  eeq: {U32.is_eq(U32.from_nat(u), 4294967295) == eq : Bool}) ->
  {Fx.is_cut(Nb.Num.fn(Nb.Parts.linked(rt, ps), Nt.Home.def{s, k}, u)) == True{} : Bool}:
  match eq eeq:
    case True{} e0:
      +l0 = Nb.Parts.linked(rt, ps)
      %Equal.sym(U32, Nb.Num.fn(l0, Nt.Home.def{s, k}, u), 0, num_fn.zero_of_max(l0, s, k, u, e0)) : {Fx.is_cut(_) == True{} : Bool}
      {==}
    case False{} e0:
      +l0 = Nb.Parts.linked(rt, ps)
      +u1 = U32.to_nat(U32.from_nat(u))
      +hfit_u1: {N.fits(32n, 1n+u1) == True{} : Bool} = u32.to_nat_lt_max_fits(U32.from_nat(u), e0)
      +efn: {Nb.Num.fn(l0, Nt.Home.def{s, k}, u) == Nb.Num.fn(l0, Nt.Home.def{s, k}, u1) : U32} =
        num_fn.mod_u32(l0, s, k, u)
      +z = NF.Fn(Nt.Home.def{s, k}, u1, Ob.Body.filler())
      +ewh: {Nb.Num.fn(l0, Nt.Home.def{s, k}, u1) == NS.Where(l0, z) : U32} =
        NM.parts.number(rt, ps, Nt.Home.def{s, k}, u1, Ob.Body.filler(), new, fits, {==}, hfit_u1)
      %Equal.sym(U32, Nb.Num.fn(l0, Nt.Home.def{s, k}, u), NS.Where(l0, z), Equal.trans(U32, Nb.Num.fn(l0, Nt.Home.def{s, k}, u), Nb.Num.fn(l0, Nt.Home.def{s, k}, u1), NS.Where(l0, z), efn, ewh)) :
        {Fx.is_cut(_) == True{} : Bool}
      where.is_cut(Lk.Pages.depth(), NS.Homes.of(ps), l0, z, ML.linked.parts(l0), NFi.fits.size(l0, fits), ML.facts(rt, ps, new, fits))

def num_fn.is_cut(n: Nu.Nums, +s: Nt.Side, +k: Bs(), +u: Nat, hm: Nu.Made(n)) -> {Fx.is_cut(Nu.Fun(n, s, k, u)) == True{} : Bool}:
  match n hm:
    case Nu.Nums{+rt, +ps, +l} hm0:
      (+el, (new, fits)) = hm0
      +fits0: {Lk.Linked.fits(Nb.Parts.linked(rt, ps)) == True{} : Bool} = (%el : {Lk.Linked.fits(_) == True{} : Bool}; fits)
      %Equal.sym(Lk.Linked, l, Nb.Parts.linked(rt, ps), el) : {Fx.is_cut(Nb.Num.fn(_, Nt.Home.def{s, k}, u)) == True{} : Bool}
      num_fn.is_cut.if(U32.is_eq(U32.from_nat(u), 4294967295), rt, ps, s, k, u, new, fits0, {==})

# ---------------------------------------------------------------------------
# 2. peak_sets.le_ps: Ob.Depth.peak + Ad.Sets <= Ob.Depth.ps < 2^31
# ---------------------------------------------------------------------------

def nat.le.cancel_add_l(k: Nat, +a: Nat, +b: Nat, h: {Nat.is_le(Nat.add(k, a), Nat.add(k, b)) == True{} : Bool}) ->
  {Nat.is_le(a, b) == True{} : Bool}:
  match k h:
    case 0n h0: h0
    case 1n+p h0: nat.le.cancel_add_l(p, a, b, h0)

def nat.le.add_both(+a: Nat, +b: Nat, +c: Nat, +d: Nat,
  hab: {Nat.is_le(a, b) == True{} : Bool}, hcd: {Nat.is_le(c, d) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(a, c), Nat.add(b, d)) == True{} : Bool}:
  K.le.trans(Nat.add(a, c), Nat.add(a, d), Nat.add(b, d), K.le.mono(a, c, d, hcd),
    (%K.add.comm(d, a) : {Nat.is_le(_, Nat.add(b, d)) == True{} : Bool};
     %K.add.comm(d, b) : {Nat.is_le(Nat.add(d, a), _) == True{} : Bool};
     K.le.mono(d, a, b, hab)))

def nat.add.swap3(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(a, Nat.add(b, c)) == Nat.add(b, Nat.add(a, c)) : Nat}:
  Equal.trans(Nat, Nat.add(a, Nat.add(b, c)), Nat.add(Nat.add(a, b), c), Nat.add(b, Nat.add(a, c)),
    Equal.sym(Nat, Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)), K.add.assoc(a, b, c)),
    Equal.trans(Nat, Nat.add(Nat.add(a, b), c), Nat.add(Nat.add(b, a), c), Nat.add(b, Nat.add(a, c)),
      Equal.cong(Nat, Nat, z => Nat.add(z, c), Nat.add(a, b), Nat.add(b, a), K.add.comm(a, b)),
      K.add.assoc(b, a, c)))

def telescope2(+ps: Nat, +p: Nat, +p1: Nat, +ps1: Nat, +p2: Nat, +ps2: Nat, +s1: Nat, +s2: Nat,
  h1: {Nat.is_le(Nat.add(ps, Nat.add(p1, s1)), Nat.add(p, ps1)) == True{} : Bool},
  h2: {Nat.is_le(Nat.add(ps1, Nat.add(p2, s2)), Nat.add(p1, ps2)) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(ps, Nat.add(p2, Nat.add(s1, s2))), Nat.add(p, ps2)) == True{} : Bool}:
  +hsum = nat.le.add_both(Nat.add(ps, Nat.add(p1, s1)), Nat.add(p, ps1), Nat.add(ps1, Nat.add(p2, s2)), Nat.add(p1, ps2), h1, h2)
  +elhs: {Nat.add(Nat.add(ps, Nat.add(p1, s1)), Nat.add(ps1, Nat.add(p2, s2))) ==
          Nat.add(Nat.add(p1, ps1), Nat.add(ps, Nat.add(p2, Nat.add(s1, s2)))) : Nat} =
    Equal.trans(Nat,
      Nat.add(Nat.add(ps, Nat.add(p1, s1)), Nat.add(ps1, Nat.add(p2, s2))),
      Nat.add(Nat.add(p1, Nat.add(ps, s1)), Nat.add(ps1, Nat.add(p2, s2))),
      Nat.add(Nat.add(p1, ps1), Nat.add(ps, Nat.add(p2, Nat.add(s1, s2)))),
      Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(ps1, Nat.add(p2, s2))), Nat.add(ps, Nat.add(p1, s1)), Nat.add(p1, Nat.add(ps, s1)), nat.add.swap3(ps, p1, s1)),
      Equal.trans(Nat,
        Nat.add(Nat.add(p1, Nat.add(ps, s1)), Nat.add(ps1, Nat.add(p2, s2))),
        Nat.add(p1, Nat.add(Nat.add(ps, s1), Nat.add(ps1, Nat.add(p2, s2)))),
        Nat.add(Nat.add(p1, ps1), Nat.add(ps, Nat.add(p2, Nat.add(s1, s2)))),
        K.add.assoc(p1, Nat.add(ps, s1), Nat.add(ps1, Nat.add(p2, s2))),
        Equal.trans(Nat,
          Nat.add(p1, Nat.add(Nat.add(ps, s1), Nat.add(ps1, Nat.add(p2, s2)))),
          Nat.add(p1, Nat.add(ps1, Nat.add(Nat.add(ps, s1), Nat.add(p2, s2)))),
          Nat.add(Nat.add(p1, ps1), Nat.add(ps, Nat.add(p2, Nat.add(s1, s2)))),
          Equal.cong(Nat, Nat, z => Nat.add(p1, z), Nat.add(Nat.add(ps, s1), Nat.add(ps1, Nat.add(p2, s2))), Nat.add(ps1, Nat.add(Nat.add(ps, s1), Nat.add(p2, s2))), nat.add.swap3(Nat.add(ps, s1), ps1, Nat.add(p2, s2))),
          Equal.trans(Nat,
            Nat.add(p1, Nat.add(ps1, Nat.add(Nat.add(ps, s1), Nat.add(p2, s2)))),
            Nat.add(Nat.add(p1, ps1), Nat.add(Nat.add(ps, s1), Nat.add(p2, s2))),
            Nat.add(Nat.add(p1, ps1), Nat.add(ps, Nat.add(p2, Nat.add(s1, s2)))),
            Equal.sym(Nat, Nat.add(Nat.add(p1, ps1), Nat.add(Nat.add(ps, s1), Nat.add(p2, s2))), Nat.add(p1, Nat.add(ps1, Nat.add(Nat.add(ps, s1), Nat.add(p2, s2)))), K.add.assoc(p1, ps1, Nat.add(Nat.add(ps, s1), Nat.add(p2, s2)))),
            Equal.cong(Nat, Nat, z => Nat.add(Nat.add(p1, ps1), z),
              Nat.add(Nat.add(ps, s1), Nat.add(p2, s2)),
              Nat.add(ps, Nat.add(p2, Nat.add(s1, s2))),
              Equal.trans(Nat,
                Nat.add(Nat.add(ps, s1), Nat.add(p2, s2)),
                Nat.add(ps, Nat.add(s1, Nat.add(p2, s2))),
                Nat.add(ps, Nat.add(p2, Nat.add(s1, s2))),
                K.add.assoc(ps, s1, Nat.add(p2, s2)),
                Equal.cong(Nat, Nat, z => Nat.add(ps, z), Nat.add(s1, Nat.add(p2, s2)), Nat.add(p2, Nat.add(s1, s2)), nat.add.swap3(s1, p2, s2))))))))
  +erhs: {Nat.add(Nat.add(p, ps1), Nat.add(p1, ps2)) == Nat.add(Nat.add(p1, ps1), Nat.add(p, ps2)) : Nat} =
    Equal.trans(Nat,
      Nat.add(Nat.add(p, ps1), Nat.add(p1, ps2)),
      Nat.add(Nat.add(ps1, p), Nat.add(p1, ps2)),
      Nat.add(Nat.add(p1, ps1), Nat.add(p, ps2)),
      Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(p1, ps2)), Nat.add(p, ps1), Nat.add(ps1, p), K.add.comm(p, ps1)),
      Equal.trans(Nat,
        Nat.add(Nat.add(ps1, p), Nat.add(p1, ps2)),
        Nat.add(ps1, Nat.add(p, Nat.add(p1, ps2))),
        Nat.add(Nat.add(p1, ps1), Nat.add(p, ps2)),
        K.add.assoc(ps1, p, Nat.add(p1, ps2)),
        Equal.trans(Nat,
          Nat.add(ps1, Nat.add(p, Nat.add(p1, ps2))),
          Nat.add(ps1, Nat.add(p1, Nat.add(p, ps2))),
          Nat.add(Nat.add(p1, ps1), Nat.add(p, ps2)),
          Equal.cong(Nat, Nat, z => Nat.add(ps1, z), Nat.add(p, Nat.add(p1, ps2)), Nat.add(p1, Nat.add(p, ps2)), nat.add.swap3(p, p1, ps2)),
          Equal.trans(Nat,
            Nat.add(ps1, Nat.add(p1, Nat.add(p, ps2))),
            Nat.add(Nat.add(ps1, p1), Nat.add(p, ps2)),
            Nat.add(Nat.add(p1, ps1), Nat.add(p, ps2)),
            Equal.sym(Nat, Nat.add(Nat.add(ps1, p1), Nat.add(p, ps2)), Nat.add(ps1, Nat.add(p1, Nat.add(p, ps2))), K.add.assoc(ps1, p1, Nat.add(p, ps2))),
            Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(p, ps2)), Nat.add(ps1, p1), Nat.add(p1, ps1), K.add.comm(ps1, p1))))))
  nat.le.cancel_add_l(Nat.add(p1, ps1), Nat.add(ps, Nat.add(p2, Nat.add(s1, s2))), Nat.add(p, ps2),
    (%elhs : {Nat.is_le(_, Nat.add(Nat.add(p1, ps1), Nat.add(p, ps2))) == True{} : Bool};
     %erhs : {Nat.is_le(Nat.add(Nat.add(ps, Nat.add(p1, s1)), Nat.add(ps1, Nat.add(p2, s2))), _) == True{} : Bool}; hsum))

def nat.eq_of_le_not_lt(a: Nat, b: Nat, hle: {Nat.is_le(a, b) == True{} : Bool}, hnl: {Nat.is_lt(a, b) == False{} : Bool}) -> {a == b : Nat}:
  match a b hle hnl:
    case 0n 0n _ _: {==}
    case 0n 1n++q _ h0: K.ff({0n == 1n+q : Nat}, Equal.sym(Bool, True{}, False{}, h0))
    case 1n++p 0n h0 _: K.ff({1n+p == 0n : Nat}, h0)
    case 1n++p 1n++q h0 h1: Equal.cong(Nat, Nat, z => 1n+z, p, q, nat.eq_of_le_not_lt(p, q, h0, h1))

def u32.max.le_1.if(lt: Bool, +a: U32, +b: U32, +p: U32, e: {U32.is_lt(a, b) == lt : Bool},
  ha: {Nat.is_le(U32.to_nat(a), 1n+U32.to_nat(p)) == True{} : Bool},
  hb: {Nat.is_le(U32.to_nat(b), 1n+U32.to_nat(p)) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(Bool.pick(U32, lt, b, a)), 1n+U32.to_nat(p)) == True{} : Bool}:
  match lt:
    case True{}: hb
    case False{}: ha

def u32.max.le_1(a: U32, b: U32, +p: U32, ha: {Nat.is_le(U32.to_nat(a), 1n+U32.to_nat(p)) == True{} : Bool}, hb: {Nat.is_le(U32.to_nat(b), 1n+U32.to_nat(p)) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(U32.max(a, b)), 1n+U32.to_nat(p)) == True{} : Bool}:
  match a b ha hb:
    case U32{+wa} U32{+wb} ha0 hb0:
      u32.max.le_1.if(U32.is_lt(U32{wa}, U32{wb}), U32{wa}, U32{wb}, p, {==}, ha0, hb0)

def u32.max.of_le_l.if(lt: Bool, +a: U32, +b: U32,
  elt: {U32.is_lt(a, b) == lt : Bool}, hle: {U32.is_le(a, b) == True{} : Bool}) ->
  {Bool.pick(U32, lt, b, a) == b : U32}:
  match lt elt:
    case True{} _: {==}
    case False{} ef:
      Ca.u32.to_nat.inj(a, b,
        nat.eq_of_le_not_lt(U32.to_nat(a), U32.to_nat(b),
          (%Wd.u32.le.to_nat_eq(a, b) : {_ == True{} : Bool}; hle),
          (%Wd.u32.lt.to_nat_eq(a, b) : {_ == False{} : Bool}; ef)))

def u32.max.of_le_l(a: U32, b: U32, hle: {U32.is_le(a, b) == True{} : Bool}) -> {U32.max(a, b) == b : U32}:
  match a b hle:
    case U32{+wa} U32{+wb} h0:
      u32.max.of_le_l.if(U32.is_lt(U32{wa}, U32{wb}), U32{wa}, U32{wb}, {==}, h0)

def u32.inc_of_lt(+x: U32, +y: U32, hlt: {U32.is_lt(x, y) == True{} : Bool}) ->
  {U32.to_nat(U32.inc(x)) == 1n+U32.to_nat(x) : Nat}:
  +hnat: {Nat.is_lt(U32.to_nat(x), U32.to_nat(y)) == True{} : Bool} = (%Wd.u32.lt.to_nat_eq(x, y) : {_ == True{} : Bool}; hlt)
  Wd.u32.inc.to_nat_of_fits(x, N.fits.le(32n, 1n+U32.to_nat(x), U32.to_nat(y), K.lt.le(U32.to_nat(x), U32.to_nat(y), hnat), NN.to.fits(y)))

def ps.inc_to_nat(+ps: U32, +hps_lt: {U32.is_lt(ps, 2147483648) == True{} : Bool}) ->
  {U32.to_nat(Ob.Ps.inc(ps)) == 1n+U32.to_nat(ps) : Nat}:
  +eeq: {Ob.Ps.inc(ps) == U32.inc(ps) : U32} =
    (%Equal.sym(Bool, U32.is_lt(ps, 2147483648), True{}, hps_lt) : {Ob.If.u32(_, u => U32.inc(ps), u => ps) == U32.inc(ps) : U32}; {==})
  Equal.trans(Nat, U32.to_nat(Ob.Ps.inc(ps)), U32.to_nat(U32.inc(ps)), 1n+U32.to_nat(ps),
    Equal.cong(U32, Nat, z => U32.to_nat(z), Ob.Ps.inc(ps), U32.inc(ps), eeq),
    u32.inc_of_lt(ps, 2147483648, hps_lt))

def ps.inc_ge.if(lt: Bool, +ps: U32, elt: {U32.is_lt(ps, 2147483648) == lt : Bool}) ->
  {U32.is_le(ps, Ob.If.u32(lt, u => U32.inc(ps), u => ps)) == True{} : Bool}:
  match lt elt:
    case False{} _: Op.u32.le.refl(ps)
    case True{} e0:
      %Equal.sym(Bool, U32.is_le(ps, U32.inc(ps)), Nat.is_le(U32.to_nat(ps), U32.to_nat(U32.inc(ps))), Wd.u32.le.to_nat_eq(ps, U32.inc(ps))) : {_ == True{} : Bool}
      %Equal.sym(Nat, U32.to_nat(U32.inc(ps)), 1n+U32.to_nat(ps), u32.inc_of_lt(ps, 2147483648, e0)) : {Nat.is_le(U32.to_nat(ps), _) == True{} : Bool}
      K.le.succ(U32.to_nat(ps), U32.to_nat(ps), K.le.refl(U32.to_nat(ps)))

def ps.inc_ge(+ps: U32) -> {U32.is_le(ps, Ob.Ps.inc(ps)) == True{} : Bool}:
  ps.inc_ge.if(U32.is_lt(ps, 2147483648), ps, {==})

def ps.push_step(+p: U32, +ps: U32, +p_end: U32, +ps_end: U32, +sets: Nat, +d1: U32,
  +hd1_le: {Nat.is_le(U32.to_nat(d1), 1n+U32.to_nat(p)) == True{} : Bool},
  +hps_lt: {U32.is_lt(ps, 2147483648) == True{} : Bool},
  ih: {Nat.is_le(Nat.add(U32.to_nat(Ob.Ps.inc(ps)), Nat.add(U32.to_nat(p_end), sets)),
                 Nat.add(U32.to_nat(U32.max(d1, p)), U32.to_nat(ps_end))) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(p_end), sets)),
             Nat.add(U32.to_nat(p), U32.to_nat(ps_end))) == True{} : Bool}:
  +ep1: {Nat.is_le(U32.to_nat(U32.max(d1, p)), 1n+U32.to_nat(p)) == True{} : Bool} =
    u32.max.le_1(d1, p, p, hd1_le, K.le.succ(U32.to_nat(p), U32.to_nat(p), K.le.refl(U32.to_nat(p))))
  +eps1: {U32.to_nat(Ob.Ps.inc(ps)) == 1n+U32.to_nat(ps) : Nat} = ps.inc_to_nat(ps, hps_lt)
  K.le.trans(1n+Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(p_end), sets)),
    Nat.add(U32.to_nat(U32.max(d1, p)), U32.to_nat(ps_end)),
    1n+Nat.add(U32.to_nat(p), U32.to_nat(ps_end)),
    (%eps1 : {Nat.is_le(Nat.add(_, Nat.add(U32.to_nat(p_end), sets)), Nat.add(U32.to_nat(U32.max(d1, p)), U32.to_nat(ps_end))) == True{} : Bool}; ih),
    (%K.add.comm(U32.to_nat(ps_end), U32.to_nat(U32.max(d1, p))) : {Nat.is_le(_, 1n+Nat.add(U32.to_nat(p), U32.to_nat(ps_end))) == True{} : Bool};
     %K.add.comm(U32.to_nat(ps_end), 1n+U32.to_nat(p)) : {Nat.is_le(Nat.add(U32.to_nat(ps_end), U32.to_nat(U32.max(d1, p))), _) == True{} : Bool};
     K.le.mono(U32.to_nat(ps_end), U32.to_nat(U32.max(d1, p)), 1n+U32.to_nat(p), ep1)))

def u32.max.le.if(lt: Bool, +a: U32, +b: U32, +c: U32,
  ha: {U32.is_le(a, c) == True{} : Bool}, hb: {U32.is_le(b, c) == True{} : Bool}) ->
  {U32.is_le(Bool.pick(U32, lt, b, a), c) == True{} : Bool}:
  match lt:
    case True{}: hb
    case False{}: ha

def u32.max.le(a: U32, b: U32, +c: U32, ha: {U32.is_le(a, c) == True{} : Bool}, hb: {U32.is_le(b, c) == True{} : Bool}) ->
  {U32.is_le(U32.max(a, b), c) == True{} : Bool}:
  match a b ha hb:
    case U32{+wa} U32{+wb} ha0 hb0:
      u32.max.le.if(U32.is_lt(U32{wa}, U32{wb}), U32{wa}, U32{wb}, c, ha0, hb0)

def ps.push_helper(+d: U32, +p: U32, +ps: U32, +rest: Is(), +vs: List<&2, Bool>, +v: Bool,
  +hl: {U32.to_nat(d) == List.length(&2, Bool, vs) : Nat},
  +hd_p: {U32.is_le(d, p) == True{} : Bool},
  +hp_ps: {U32.is_le(p, ps) == True{} : Bool},
  +hlt: {U32.is_lt(Ob.Depth.ps(Ob.Code.depth(rest, Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps)))), 2147483648) == True{} : Bool},
  k: ({U32.to_nat(U32.inc(d)) == List.length(&2, Bool, Con{v, vs}) : Nat} ->
      {U32.is_le(U32.inc(d), U32.max(U32.inc(d), p)) == True{} : Bool} ->
      {U32.is_le(U32.max(U32.inc(d), p), Ob.Ps.inc(ps)) == True{} : Bool} ->
      {Nat.is_le(Nat.add(U32.to_nat(Ob.Ps.inc(ps)), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))))), Ad.Sets(rest))),
                 Nat.add(U32.to_nat(U32.max(U32.inc(d), p)), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))))))) == True{} : Bool})) ->
  {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))))), Ad.Sets(rest))),
             Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))))))) == True{} : Bool}:
  +hd_ps = Op.u32.le.trans(d, p, ps, hd_p, hp_ps)
  +hps1_lt = Op.u32.le_lt_lt(Ob.Ps.inc(ps), Ob.Depth.ps(Ob.Code.depth(rest, Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps)))), 2147483648,
    Sm.depth.ps.mono(rest, Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))), hlt)
  +hps_lt = Op.u32.le_lt_lt(ps, Ob.Ps.inc(ps), 2147483648, ps.inc_ge(ps), hps1_lt)
  +hd_lt = Op.u32.le_lt_lt(d, ps, 2147483648, hd_ps, hps_lt)
  +einc: {U32.to_nat(U32.inc(d)) == 1n+U32.to_nat(d) : Nat} = u32.inc_of_lt(d, 2147483648, hd_lt)
  +eps1: {U32.to_nat(Ob.Ps.inc(ps)) == 1n+U32.to_nat(ps) : Nat} = ps.inc_to_nat(ps, hps_lt)
  +hl1: {U32.to_nat(U32.inc(d)) == List.length(&2, Bool, Con{v, vs}) : Nat} =
    Equal.trans(Nat, U32.to_nat(U32.inc(d)), 1n+U32.to_nat(d), 1n+List.length(&2, Bool, vs), einc,
      Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(d), List.length(&2, Bool, vs), hl))
  +hd1_le: {Nat.is_le(U32.to_nat(U32.inc(d)), 1n+U32.to_nat(p)) == True{} : Bool} =
    (%Equal.sym(Nat, U32.to_nat(U32.inc(d)), 1n+U32.to_nat(d), einc) : {Nat.is_le(_, 1n+U32.to_nat(p)) == True{} : Bool};
     (%Wd.u32.le.to_nat_eq(d, p) : {_ == True{} : Bool}; hd_p))
  +hd1_ps1: {U32.is_le(U32.inc(d), Ob.Ps.inc(ps)) == True{} : Bool} =
    (%Equal.sym(Bool, U32.is_le(U32.inc(d), Ob.Ps.inc(ps)), Nat.is_le(U32.to_nat(U32.inc(d)), U32.to_nat(Ob.Ps.inc(ps))), Wd.u32.le.to_nat_eq(U32.inc(d), Ob.Ps.inc(ps))) : {_ == True{} : Bool};
     %Equal.sym(Nat, U32.to_nat(U32.inc(d)), 1n+U32.to_nat(d), einc) : {Nat.is_le(_, U32.to_nat(Ob.Ps.inc(ps))) == True{} : Bool};
     %Equal.sym(Nat, U32.to_nat(Ob.Ps.inc(ps)), 1n+U32.to_nat(ps), eps1) : {Nat.is_le(1n+U32.to_nat(d), _) == True{} : Bool};
     (%Wd.u32.le.to_nat_eq(d, ps) : {_ == True{} : Bool}; hd_ps))
  +hp_ps1: {U32.is_le(p, Ob.Ps.inc(ps)) == True{} : Bool} = Op.u32.le.trans(p, ps, Ob.Ps.inc(ps), hp_ps, ps.inc_ge(ps))
  +hp1: {U32.is_le(U32.max(U32.inc(d), p), Ob.Ps.inc(ps)) == True{} : Bool} = u32.max.le(U32.inc(d), p, Ob.Ps.inc(ps), hd1_ps1, hp_ps1)
  +s_end = Ob.Code.depth(rest, Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps)))
  ps.push_step(p, ps, Ob.Depth.peak(s_end), Ob.Depth.ps(s_end), Ad.Sets(rest), U32.inc(d), hd1_le, hps_lt,
    k(hl1, Wd.u32.max.ge_l(U32.inc(d), p), hp1))

def ps.nil_le(+p: U32, +ps: U32) ->
  {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(p), 0n)), Nat.add(U32.to_nat(p), U32.to_nat(ps))) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(U32.to_nat(p), 0n), U32.to_nat(p), K.add.zero(U32.to_nat(p))) :
    {Nat.is_le(Nat.add(U32.to_nat(ps), _), Nat.add(U32.to_nat(p), U32.to_nat(ps))) == True{} : Bool}
  %K.add.comm(U32.to_nat(p), U32.to_nat(ps)) : {Nat.is_le(_, Nat.add(U32.to_nat(p), U32.to_nat(ps))) == True{} : Bool}
  K.le.refl(Nat.add(U32.to_nat(p), U32.to_nat(ps)))

def op_cur.indep_ps(op: Em.Opcode, +d: U32, +p: U32, +ps1: U32, +ps2: U32) ->
  {Sm.Depth.cur(Ob.Opcode.depth(op, d, p, ps1)) == Sm.Depth.cur(Ob.Opcode.depth(op, d, p, ps2)) : U32}:
  match op:
    case Em.Opcode.unreachable{}: {==}
    case Em.Opcode.return{}: {==}
    case Em.Opcode.select{}: {==}
    case Em.Opcode.add{}: {==}
    case Em.Opcode.sub{}: {==}
    case Em.Opcode.mul{}: {==}
    case Em.Opcode.div{}: {==}
    case Em.Opcode.rem{}: {==}
    case Em.Opcode.and{}: {==}
    case Em.Opcode.or{}: {==}
    case Em.Opcode.xor{}: {==}
    case Em.Opcode.shl{}: {==}
    case Em.Opcode.shr{}: {==}
    case Em.Opcode.eq{}: {==}
    case Em.Opcode.lt{}: {==}
    case Em.Opcode.ge{}: {==}
    case Em.Opcode.ge_s{}: {==}
    case Em.Opcode.eqz{}: {==}
    case Em.Opcode.add32{}: {==}
    case Em.Opcode.sub32{}: {==}
    case Em.Opcode.mul32{}: {==}
    case Em.Opcode.and32{}: {==}
    case Em.Opcode.or32{}: {==}
    case Em.Opcode.shl32{}: {==}
    case Em.Opcode.shr32{}: {==}
    case Em.Opcode.eqz32{}: {==}
    case Em.Opcode.wrap{}: {==}
    case Em.Opcode.extend{}: {==}
    case Em.Opcode.extend_s{}: {==}

def peak_sets.le_ps(xs: Is(), +d: U32, +p: U32, +ps: U32, +n: Nu.Nums, +cn: V.Cn, +tw: Bool,
  vs: List<&2, Bool>, +tout: T.Out,
  +hd_len: {U32.to_nat(d) == List.length(&2, Bool, vs) : Nat},
  +hd_p: {U32.is_le(d, p) == True{} : Bool},
  +hp_ps: {U32.is_le(p, ps) == True{} : Bool},
  +hps_lt: {U32.is_lt(Ob.Depth.ps(Ob.Code.depth(xs, Ob.Depth{d, p, ps})), 2147483648) == True{} : Bool},
  +htyp: {T.As.typed(Lo.Low.code(xs, n), cn, tw, vs) == Some{tout} : Maybe<&2, T.Out>},
  +hca: {Wd.CallArityOk(xs, n, cn) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(xs, Ob.Depth{d, p, ps}))), Ad.Sets(xs))),
             Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(xs, Ob.Depth{d, p, ps}))))) == True{} : Bool}:
  match xs vs hd_len hps_lt htyp hca:
    case Nil{} _ _ _ _ _: ps.nil_le(p, ps)
    case Con{Em.Instr.op{+op}, +rest} +vs0 hl hlt ht hca0:
      +s1 = Ob.Opcode.depth(op, d, p, ps)
      +c1 = Sm.Depth.cur(Ob.Opcode.depth(op, d, p, p))
      +ecur: {Sm.Depth.cur(s1) == c1 : U32} = op_cur.indep_ps(op, d, p, ps, p)
      +es1: {s1 == Ob.Depth{c1, p, ps} : Ob.Depth} =
        Equal.trans(Ob.Depth, s1, Ob.Depth{Sm.Depth.cur(s1), Ob.Depth.peak(s1), Ob.Depth.ps(s1)}, Ob.Depth{c1, p, ps},
          Sm.depth.eta(s1),
          (%Equal.sym(U32, Sm.Depth.cur(s1), c1, ecur) : {Ob.Depth{_, Ob.Depth.peak(s1), Ob.Depth.ps(s1)} == Ob.Depth{c1, p, ps} : Ob.Depth};
           %Equal.sym(U32, Ob.Depth.peak(s1), p, Wd.depth.op.peak(op, d, p, ps)) : {Ob.Depth{c1, _, Ob.Depth.ps(s1)} == Ob.Depth{c1, p, ps} : Ob.Depth};
           %Equal.sym(U32, Ob.Depth.ps(s1), ps, Sm.depth.op.ps(op, d, p, ps)) : {Ob.Depth{c1, p, _} == Ob.Depth{c1, p, ps} : Ob.Depth}; {==}))
      %Equal.sym(Ob.Depth, s1, Ob.Depth{c1, p, ps}, es1) :
        {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(rest, _))), Ad.Sets(rest))),
                   Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, _))))) == True{} : Bool}
      Sm.depth.op_le_ps.use(
        {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{c1, p, ps}))), Ad.Sets(rest))),
                   Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, Ob.Depth{c1, p, ps}))))) == True{} : Bool},
        c1, p, rest, n, cn, tw, Sm.OpOut(op, tout),
        Sm.depth.op_le_ps(op, rest, d, p, p, n, cn, tw, vs0, tout, hl, hd_p, ht),
        +vs2 => hd2_len => hd2_p => ht2 =>
          peak_sets.le_ps(rest, c1, p, ps, n, cn, tw, vs2, Sm.OpOut(op, tout), hd2_len, hd2_p, hp_ps,
            (%es1 : {U32.is_lt(Ob.Depth.ps(Ob.Code.depth(rest, _)), 2147483648) == True{} : Bool}; hlt), ht2, hca0))
    case Con{Em.Instr.i64{_, _}, +rest} +vs0 hl hlt ht hca0:
      ps.push_helper(d, p, ps, rest, vs0, True{}, hl, hd_p, hp_ps, hlt,
        hl1 => hd1 => hp1 => peak_sets.le_ps(rest, U32.inc(d), U32.max(U32.inc(d), p), Ob.Ps.inc(ps), n, cn, tw, Con{True{}, vs0}, tout, hl1, hd1, hp1, hlt, ht, hca0))
    case Con{Em.Instr.mask{_}, +rest} +vs0 hl hlt ht hca0:
      ps.push_helper(d, p, ps, rest, vs0, True{}, hl, hd_p, hp_ps, hlt,
        hl1 => hd1 => hp1 => peak_sets.le_ps(rest, U32.inc(d), U32.max(U32.inc(d), p), Ob.Ps.inc(ps), n, cn, tw, Con{True{}, vs0}, tout, hl1, hd1, hp1, hlt, ht, hca0))
    case Con{Em.Instr.ctor{_, _, _}, +rest} +vs0 hl hlt ht hca0:
      ps.push_helper(d, p, ps, rest, vs0, True{}, hl, hd_p, hp_ps, hlt,
        hl1 => hd1 => hp1 => peak_sets.le_ps(rest, U32.inc(d), U32.max(U32.inc(d), p), Ob.Ps.inc(ps), n, cn, tw, Con{True{}, vs0}, tout, hl1, hd1, hp1, hlt, ht, hca0))
    case Con{Em.Instr.kind{_}, +rest} +vs0 hl hlt ht hca0:
      ps.push_helper(d, p, ps, rest, vs0, True{}, hl, hd_p, hp_ps, hlt,
        hl1 => hd1 => hp1 => peak_sets.le_ps(rest, U32.inc(d), U32.max(U32.inc(d), p), Ob.Ps.inc(ps), n, cn, tw, Con{True{}, vs0}, tout, hl1, hd1, hp1, hlt, ht, hca0))
    case Con{Em.Instr.lab{+k}, +rest} +vs0 hl hlt ht hca0:
      ps.push_helper(d, p, ps, rest, vs0, True{}, hl, hd_p, hp_ps, hlt,
        hl1 => hd1 => hp1 => peak_sets.le_ps(rest, U32.inc(d), U32.max(U32.inc(d), p), Ob.Ps.inc(ps), n, cn, tw, Con{True{}, vs0}, tout, hl1, hd1, hp1, hlt, ht,
          Xs.bool.and_snd(Fx.is_cut(Nu.Lab(n, k)), Wd.CallArityOk(rest, n, cn), hca0)))
    case Con{Em.Instr.ref{_, +s, +k, +u}, +rest} +vs0 hl hlt ht hca0:
      ps.push_helper(d, p, ps, rest, vs0, True{}, hl, hd_p, hp_ps, hlt,
        hl1 => hd1 => hp1 => peak_sets.le_ps(rest, U32.inc(d), U32.max(U32.inc(d), p), Ob.Ps.inc(ps), n, cn, tw, Con{True{}, vs0}, tout, hl1, hd1, hp1, hlt, ht,
          Xs.bool.and_snd(Fx.is_cut(Nu.Fun(n, s, k, u)), Wd.CallArityOk(rest, n, cn), hca0)))
    case Con{Em.Instr.i32{_}, +rest} +vs0 hl hlt ht hca0:
      ps.push_helper(d, p, ps, rest, vs0, False{}, hl, hd_p, hp_ps, hlt,
        hl1 => hd1 => hp1 => peak_sets.le_ps(rest, U32.inc(d), U32.max(U32.inc(d), p), Ob.Ps.inc(ps), n, cn, tw, Con{False{}, vs0}, tout, hl1, hd1, hp1, hlt, ht, hca0))
    case Con{Em.Instr.get{_}, +rest} +vs0 hl hlt ht hca0:
      ps.push_helper(d, p, ps, rest, vs0, tw, hl, hd_p, hp_ps, hlt,
        hl1 => hd1 => hp1 => peak_sets.le_ps(rest, U32.inc(d), U32.max(U32.inc(d), p), Ob.Ps.inc(ps), n, cn, tw, Con{tw, vs0}, tout, hl1, hd1, hp1, hlt, ht, hca0))
    case Con{Em.Instr.set{_}, +rest} Con{+v0, +vr} hl hlt ht hca0:
      +hps1_lt = Op.u32.le_lt_lt(Ob.Ps.inc(ps), Ob.Depth.ps(Ob.Code.depth(rest, Ob.Depth{U32.sub(d, 1), p, Ob.Ps.inc(ps)})), 2147483648,
        Sm.depth.ps.mono(rest, Ob.Depth{U32.sub(d, 1), p, Ob.Ps.inc(ps)}), hlt)
      +hps_lt = Op.u32.le_lt_lt(ps, Ob.Ps.inc(ps), 2147483648, ps.inc_ge(ps), hps1_lt)
      +eps1: {U32.to_nat(Ob.Ps.inc(ps)) == 1n+U32.to_nat(ps) : Nat} = ps.inc_to_nat(ps, hps_lt)
      +ih = peak_sets.le_ps(rest, U32.sub(d, 1), p, Ob.Ps.inc(ps), n, cn, tw, vr, tout,
        Xs.u32.sub1.to_nat(d, List.length(&2, Bool, vr), hl),
        Op.u32.le.trans(U32.sub(d, 1), d, p, Wd.u32.lt.to_le(U32.sub(d, 1), d, Xs.u32.sub1.lt(d, List.length(&2, Bool, vr), hl)), hd_p),
        Op.u32.le.trans(p, ps, Ob.Ps.inc(ps), hp_ps, ps.inc_ge(ps)),
        hlt, T.when.r(V.same(v0, tw), T.As.typed(Lo.Low.code(rest, n), cn, tw, vr), tout, ht), hca0)
      +s_end = Ob.Code.depth(rest, Ob.Depth{U32.sub(d, 1), p, Ob.Ps.inc(ps)})
      +esw: {Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(s_end)), 1n+Ad.Sets(rest))) ==
             Nat.add(1n+U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(s_end)), Ad.Sets(rest))) : Nat} =
        Equal.trans(Nat,
          Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(s_end)), 1n+Ad.Sets(rest))),
          Nat.add(U32.to_nat(ps), 1n+Nat.add(U32.to_nat(Ob.Depth.peak(s_end)), Ad.Sets(rest))),
          1n+Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(s_end)), Ad.Sets(rest))),
          Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(ps), z), Nat.add(U32.to_nat(Ob.Depth.peak(s_end)), 1n+Ad.Sets(rest)), 1n+Nat.add(U32.to_nat(Ob.Depth.peak(s_end)), Ad.Sets(rest)), K.add.succ(U32.to_nat(Ob.Depth.peak(s_end)), Ad.Sets(rest))),
          K.add.succ(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(s_end)), Ad.Sets(rest))))
      %Equal.sym(Nat, Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(s_end)), 1n+Ad.Sets(rest))),
        Nat.add(1n+U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(s_end)), Ad.Sets(rest))), esw) :
        {Nat.is_le(_, Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(s_end)))) == True{} : Bool}
      %eps1 : {Nat.is_le(Nat.add(_, Nat.add(U32.to_nat(Ob.Depth.peak(s_end)), Ad.Sets(rest))), Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(s_end)))) == True{} : Bool}
      ih
    case Con{Em.Instr.set{+i}, +rest} Nil{} _ _ ht _:
      K.none.some(T.Out, {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.set{i}, rest}, Ob.Depth{d, p, ps}))), 1n+Ad.Sets(rest))), Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.set{i}, rest}, Ob.Depth{d, p, ps}))))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.tee{_}, +rest} Con{+v0, +vr} hl hlt ht hca0:
      peak_sets.le_ps(rest, d, p, ps, n, cn, tw, Con{tw, vr}, tout, hl, hd_p, hp_ps, hlt,
        T.when.r(V.same(v0, tw), T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{tw, vr}), tout, ht), hca0)
    case Con{Em.Instr.tee{+i}, +rest} Nil{} _ _ ht _:
      K.none.some(T.Out, {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.tee{i}, rest}, Ob.Depth{d, p, ps}))), Ad.Sets(rest))), Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.tee{i}, rest}, Ob.Depth{d, p, ps}))))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.reg{_}, +rest} +vs0 hl hlt ht hca0:
      ps.push_helper(d, p, ps, rest, vs0, True{}, hl, hd_p, hp_ps, hlt,
        hl1 => hd1 => hp1 => peak_sets.le_ps(rest, U32.inc(d), U32.max(U32.inc(d), p), Ob.Ps.inc(ps), n, cn, tw, Con{True{}, vs0}, tout, hl1, hd1, hp1, hlt, ht, hca0))
    case Con{Em.Instr.reg_set{_}, +rest} Con{True{}, +vr} hl hlt ht hca0:
      peak_sets.le_ps(rest, U32.sub(d, 1), p, ps, n, cn, tw, vr, tout,
        Xs.u32.sub1.to_nat(d, List.length(&2, Bool, vr), hl),
        Op.u32.le.trans(U32.sub(d, 1), d, p, Wd.u32.lt.to_le(U32.sub(d, 1), d, Xs.u32.sub1.lt(d, List.length(&2, Bool, vr), hl)), hd_p), hp_ps, hlt, ht, hca0)
    case Con{Em.Instr.reg_set{+i}, +rest} Nil{} _ _ ht _:
      K.none.some(T.Out, {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.reg_set{i}, rest}, Ob.Depth{d, p, ps}))), Ad.Sets(rest))), Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.reg_set{i}, rest}, Ob.Depth{d, p, ps}))))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.reg_set{+i}, +rest} Con{False{}, _} _ _ ht _:
      K.none.some(T.Out, {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.reg_set{i}, rest}, Ob.Depth{d, p, ps}))), Ad.Sets(rest))), Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.reg_set{i}, rest}, Ob.Depth{d, p, ps}))))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.load{_}, +rest} Con{False{}, +vr} hl hlt ht hca0:
      peak_sets.le_ps(rest, d, p, ps, n, cn, tw, Con{True{}, vr}, tout, hl, hd_p, hp_ps, hlt, ht, hca0)
    case Con{Em.Instr.load{+off}, +rest} Nil{} _ _ ht _:
      K.none.some(T.Out, {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.load{off}, rest}, Ob.Depth{d, p, ps}))), Ad.Sets(rest))), Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.load{off}, rest}, Ob.Depth{d, p, ps}))))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.load{+off}, +rest} Con{True{}, _} _ _ ht _:
      K.none.some(T.Out, {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.load{off}, rest}, Ob.Depth{d, p, ps}))), Ad.Sets(rest))), Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.load{off}, rest}, Ob.Depth{d, p, ps}))))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.store{_}, +rest} Con{True{}, Con{False{}, +vr}} hl hlt ht hca0:
      peak_sets.le_ps(rest, U32.sub(d, 2), p, ps, n, cn, tw, vr, tout,
        Xs.u32.sub2.to_nat(d, List.length(&2, Bool, vr), hl),
        Op.u32.le.trans(U32.sub(d, 2), d, p, Xs.u32.sub2.le(d, List.length(&2, Bool, vr), hl), hd_p), hp_ps, hlt, ht, hca0)
    case Con{Em.Instr.store{+off}, +rest} Nil{} _ _ ht _:
      K.none.some(T.Out, {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.store{off}, rest}, Ob.Depth{d, p, ps}))), Ad.Sets(rest))), Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.store{off}, rest}, Ob.Depth{d, p, ps}))))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.store{+off}, +rest} Con{False{}, _} _ _ ht _:
      K.none.some(T.Out, {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.store{off}, rest}, Ob.Depth{d, p, ps}))), Ad.Sets(rest))), Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.store{off}, rest}, Ob.Depth{d, p, ps}))))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.store{+off}, +rest} Con{True{}, Nil{}} _ _ ht _:
      K.none.some(T.Out, {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.store{off}, rest}, Ob.Depth{d, p, ps}))), Ad.Sets(rest))), Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.store{off}, rest}, Ob.Depth{d, p, ps}))))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.store{+off}, +rest} Con{True{}, Con{True{}, _}} _ _ ht _:
      K.none.some(T.Out, {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.store{off}, rest}, Ob.Depth{d, p, ps}))), Ad.Sets(rest))), Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.store{off}, rest}, Ob.Depth{d, p, ps}))))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.load8{}, +rest} Con{False{}, +vr} hl hlt ht hca0:
      peak_sets.le_ps(rest, d, p, ps, n, cn, tw, Con{True{}, vr}, tout, hl, hd_p, hp_ps, hlt, ht, hca0)
    case Con{Em.Instr.load8{}, +rest} Nil{} _ _ ht _:
      K.none.some(T.Out, {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.load8{}, rest}, Ob.Depth{d, p, ps}))), Ad.Sets(rest))), Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.load8{}, rest}, Ob.Depth{d, p, ps}))))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.load8{}, +rest} Con{True{}, _} _ _ ht _:
      K.none.some(T.Out, {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.load8{}, rest}, Ob.Depth{d, p, ps}))), Ad.Sets(rest))), Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.load8{}, rest}, Ob.Depth{d, p, ps}))))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.store8{}, +rest} Con{True{}, Con{False{}, +vr}} hl hlt ht hca0:
      peak_sets.le_ps(rest, U32.sub(d, 2), p, ps, n, cn, tw, vr, tout,
        Xs.u32.sub2.to_nat(d, List.length(&2, Bool, vr), hl),
        Op.u32.le.trans(U32.sub(d, 2), d, p, Xs.u32.sub2.le(d, List.length(&2, Bool, vr), hl), hd_p), hp_ps, hlt, ht, hca0)
    case Con{Em.Instr.store8{}, +rest} Nil{} _ _ ht _:
      K.none.some(T.Out, {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.store8{}, rest}, Ob.Depth{d, p, ps}))), Ad.Sets(rest))), Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.store8{}, rest}, Ob.Depth{d, p, ps}))))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.store8{}, +rest} Con{False{}, _} _ _ ht _:
      K.none.some(T.Out, {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.store8{}, rest}, Ob.Depth{d, p, ps}))), Ad.Sets(rest))), Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.store8{}, rest}, Ob.Depth{d, p, ps}))))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.store8{}, +rest} Con{True{}, Nil{}} _ _ ht _:
      K.none.some(T.Out, {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.store8{}, rest}, Ob.Depth{d, p, ps}))), Ad.Sets(rest))), Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.store8{}, rest}, Ob.Depth{d, p, ps}))))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.store8{}, +rest} Con{True{}, Con{True{}, _}} _ _ ht _:
      K.none.some(T.Out, {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.store8{}, rest}, Ob.Depth{d, p, ps}))), Ad.Sets(rest))), Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.store8{}, rest}, Ob.Depth{d, p, ps}))))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.grow{}, +rest} Con{False{}, +vr} hl hlt ht hca0:
      peak_sets.le_ps(rest, d, p, ps, n, cn, tw, Con{False{}, vr}, tout, hl, hd_p, hp_ps, hlt, ht, hca0)
    case Con{Em.Instr.grow{}, +rest} Nil{} _ _ ht _:
      K.none.some(T.Out, {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.grow{}, rest}, Ob.Depth{d, p, ps}))), Ad.Sets(rest))), Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.grow{}, rest}, Ob.Depth{d, p, ps}))))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.grow{}, +rest} Con{True{}, _} _ _ ht _:
      K.none.some(T.Out, {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.grow{}, rest}, Ob.Depth{d, p, ps}))), Ad.Sets(rest))), Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.grow{}, rest}, Ob.Depth{d, p, ps}))))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.flat_load{}, +rest} Con{False{}, +vr} hl hlt ht hca0:
      peak_sets.le_ps(rest, d, p, ps, n, cn, tw, Con{True{}, vr}, tout, hl, hd_p, hp_ps, hlt, ht, hca0)
    case Con{Em.Instr.flat_load{}, +rest} Nil{} _ _ ht _:
      K.none.some(T.Out, {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.flat_load{}, rest}, Ob.Depth{d, p, ps}))), Ad.Sets(rest))), Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.flat_load{}, rest}, Ob.Depth{d, p, ps}))))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.flat_load{}, +rest} Con{True{}, _} _ _ ht _:
      K.none.some(T.Out, {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.flat_load{}, rest}, Ob.Depth{d, p, ps}))), Ad.Sets(rest))), Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.flat_load{}, rest}, Ob.Depth{d, p, ps}))))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.flat_store{}, +rest} Con{True{}, Con{False{}, +vr}} hl hlt ht hca0:
      peak_sets.le_ps(rest, U32.sub(d, 2), p, ps, n, cn, tw, vr, tout,
        Xs.u32.sub2.to_nat(d, List.length(&2, Bool, vr), hl),
        Op.u32.le.trans(U32.sub(d, 2), d, p, Xs.u32.sub2.le(d, List.length(&2, Bool, vr), hl), hd_p), hp_ps, hlt, ht, hca0)
    case Con{Em.Instr.flat_store{}, +rest} Nil{} _ _ ht _:
      K.none.some(T.Out, {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.flat_store{}, rest}, Ob.Depth{d, p, ps}))), Ad.Sets(rest))), Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.flat_store{}, rest}, Ob.Depth{d, p, ps}))))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.flat_store{}, +rest} Con{False{}, _} _ _ ht _:
      K.none.some(T.Out, {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.flat_store{}, rest}, Ob.Depth{d, p, ps}))), Ad.Sets(rest))), Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.flat_store{}, rest}, Ob.Depth{d, p, ps}))))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.flat_store{}, +rest} Con{True{}, Nil{}} _ _ ht _:
      K.none.some(T.Out, {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.flat_store{}, rest}, Ob.Depth{d, p, ps}))), Ad.Sets(rest))), Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.flat_store{}, rest}, Ob.Depth{d, p, ps}))))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.flat_store{}, +rest} Con{True{}, Con{True{}, _}} _ _ ht _:
      K.none.some(T.Out, {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.flat_store{}, rest}, Ob.Depth{d, p, ps}))), Ad.Sets(rest))), Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.flat_store{}, rest}, Ob.Depth{d, p, ps}))))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.flat_grow{}, +rest} Con{False{}, +vr} hl hlt ht hca0:
      peak_sets.le_ps(rest, d, p, ps, n, cn, tw, Con{False{}, vr}, tout, hl, hd_p, hp_ps, hlt, ht, hca0)
    case Con{Em.Instr.flat_grow{}, +rest} Nil{} _ _ ht _:
      K.none.some(T.Out, {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.flat_grow{}, rest}, Ob.Depth{d, p, ps}))), Ad.Sets(rest))), Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.flat_grow{}, rest}, Ob.Depth{d, p, ps}))))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.flat_grow{}, +rest} Con{True{}, _} _ _ ht _:
      K.none.some(T.Out, {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.flat_grow{}, rest}, Ob.Depth{d, p, ps}))), Ad.Sets(rest))), Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.flat_grow{}, rest}, Ob.Depth{d, p, ps}))))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.call{+f, +k}, +rest} +vs0 hl hlt ht hca0:
      +har = Xs.bool.and_fst(Wd.Ty.arity_eq(V.Cn.sig(cn, f), k), Wd.CallArityOk(rest, n, cn), hca0)
      +hca_r = Xs.bool.and_snd(Wd.Ty.arity_eq(V.Cn.sig(cn, f), k), Wd.CallArityOk(rest, n, cn), hca0)
      Sm.depth.call_pop.use(
        {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth.set(U32.inc(U32.sub(d, k)), p, Ob.Ps.inc(ps))))), Ad.Sets(rest))),
                   Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, Ob.Depth.set(U32.inc(U32.sub(d, k)), p, Ob.Ps.inc(ps))))))) == True{} : Bool},
        U32.sub(d, k), p, rest, n, cn, tw, tout,
        Sm.depth.call_pop(V.Cn.sig(cn, f), k, rest, d, p, n, cn, tw, vs0, tout, hl, hd_p, har, ht),
        +vr => +v => hdk_len => hdk_p => ht_r =>
          ps.push_helper(U32.sub(d, k), p, ps, rest, vr, v, hdk_len, hdk_p, hp_ps, hlt,
            hl1 => hd1 => hp1 => peak_sets.le_ps(rest, U32.inc(U32.sub(d, k)), U32.max(U32.inc(U32.sub(d, k)), p), Ob.Ps.inc(ps), n, cn, tw, Con{v, vr}, tout, hl1, hd1, hp1, hlt, ht_r, hca_r)))
    case Con{Em.Instr.jump{_, _}, Nil{}} _ _ _ _ _: ps.nil_le(p, ps)
    case Con{Em.Instr.jump{Nt.Fn.def{+s, +k0, +u}, +k}, Con{+rx, +rxs}} +vs0 _ _ ht _:
      Sm.low.code.non_nil(rx, rxs, n,
        {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.jump{Nt.Fn.def{s, k0, u}, k}, Con{rx, rxs}}, Ob.Depth{d, p, ps}))), Ad.Sets(Con{rx, rxs}))), Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.jump{Nt.Fn.def{s, k0, u}, k}, Con{rx, rxs}}, Ob.Depth{d, p, ps}))))) == True{} : Bool},
        +c => +cs => eq => K.none.some(T.Out,
          {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.jump{Nt.Fn.def{s, k0, u}, k}, Con{rx, rxs}}, Ob.Depth{d, p, ps}))), Ad.Sets(Con{rx, rxs}))), Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.jump{Nt.Fn.def{s, k0, u}, k}, Con{rx, rxs}}, Ob.Depth{d, p, ps}))))) == True{} : Bool},
          tout, (%eq : {T.As.typed(Con{C.As.tail{True{}, Nu.Fun(n, s, k0, u)}, _}, cn, tw, vs0) == Some{tout} : Maybe<&2, T.Out>}; ht)))
    case Con{Em.Instr.jump{Nt.Fn.rt{+u}, +k}, Con{+rx, +rxs}} +vs0 _ _ ht _:
      Sm.low.code.non_nil(rx, rxs, n,
        {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.jump{Nt.Fn.rt{u}, k}, Con{rx, rxs}}, Ob.Depth{d, p, ps}))), Ad.Sets(Con{rx, rxs}))), Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.jump{Nt.Fn.rt{u}, k}, Con{rx, rxs}}, Ob.Depth{d, p, ps}))))) == True{} : Bool},
        +c => +cs => eq => K.none.some(T.Out,
          {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.jump{Nt.Fn.rt{u}, k}, Con{rx, rxs}}, Ob.Depth{d, p, ps}))), Ad.Sets(Con{rx, rxs}))), Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.jump{Nt.Fn.rt{u}, k}, Con{rx, rxs}}, Ob.Depth{d, p, ps}))))) == True{} : Bool},
          tout, (%eq : {T.As.typed(Con{C.As.tail{False{}, U32.from_nat(u)}, _}, cn, tw, vs0) == Some{tout} : Maybe<&2, T.Out>}; ht)))
    case Con{Em.Instr.goto{_}, Nil{}} _ _ _ _ _: ps.nil_le(p, ps)
    case Con{Em.Instr.goto{+t}, Con{+rx, +rxs}} +vs0 _ _ ht _:
      Sm.low.code.non_nil(rx, rxs, n,
        {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.goto{t}, Con{rx, rxs}}, Ob.Depth{d, p, ps}))), Ad.Sets(Con{rx, rxs}))), Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.goto{t}, Con{rx, rxs}}, Ob.Depth{d, p, ps}))))) == True{} : Bool},
        +c => +cs => eq => K.none.some(T.Out,
          {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.goto{t}, Con{rx, rxs}}, Ob.Depth{d, p, ps}))), Ad.Sets(Con{rx, rxs}))), Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.goto{t}, Con{rx, rxs}}, Ob.Depth{d, p, ps}))))) == True{} : Bool},
          tout, (%eq : {T.As.typed(Con{C.As.goto{t}, _}, cn, tw, vs0) == Some{tout} : Maybe<&2, T.Out>}; ht)))
    case Con{Em.Instr.if{+a, +b}, +rest} Con{False{}, +vr} hl hlt ht hca0:
      +d0 = U32.sub(d, 1)
      +s1 = Ob.Code.depth(a, Ob.Depth{d0, p, ps})
      +s2 = Ob.Code.depth(b, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)})
      +s3 = Ob.Depth.set(d, Ob.Depth.peak(s2), Ob.Depth.ps(s2))
      +hd0_len = Xs.u32.sub1.to_nat(d, List.length(&2, Bool, vr), hl)
      +hd0_p = Op.u32.le.trans(d0, d, p, Wd.u32.lt.to_le(d0, d, Xs.u32.sub1.lt(d, List.length(&2, Bool, vr), hl)), hd_p)
      +he_a = T.when.ok(T.Ends.one(T.As.typed(Lo.Low.code(a, n), cn, tw, Nil{}), True{}), T.when(T.Ends.one(T.As.typed(Lo.Low.code(b, n), cn, tw, Nil{}), True{}), T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{True{}, vr})), tout, ht)
      +ht_br = T.when.r(T.Ends.one(T.As.typed(Lo.Low.code(a, n), cn, tw, Nil{}), True{}), T.when(T.Ends.one(T.As.typed(Lo.Low.code(b, n), cn, tw, Nil{}), True{}), T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{True{}, vr})), tout, ht)
      +he_b = T.when.ok(T.Ends.one(T.As.typed(Lo.Low.code(b, n), cn, tw, Nil{}), True{}), T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{True{}, vr}), tout, ht_br)
      +ht_r = T.when.r(T.Ends.one(T.As.typed(Lo.Low.code(b, n), cn, tw, Nil{}), True{}), T.As.typed(Lo.Low.code(rest, n), cn, tw, Con{True{}, vr}), tout, ht_br)
      +hca_a = Xs.bool.and_fst(Wd.CallArityOk(a, n, cn), Bool.and(Wd.CallArityOk(b, n, cn), Wd.CallArityOk(rest, n, cn)), hca0)
      +hca_br = Xs.bool.and_snd(Wd.CallArityOk(a, n, cn), Bool.and(Wd.CallArityOk(b, n, cn), Wd.CallArityOk(rest, n, cn)), hca0)
      +hca_b = Xs.bool.and_fst(Wd.CallArityOk(b, n, cn), Wd.CallArityOk(rest, n, cn), hca_br)
      +hca_r = Xs.bool.and_snd(Wd.CallArityOk(b, n, cn), Wd.CallArityOk(rest, n, cn), hca_br)
      +hps2_le_end = Sm.depth.ps.mono(rest, s3)
      +hps1_le_2 = Sm.depth.ps.mono(b, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)})
      +hps2_lt = Op.u32.le_lt_lt(Ob.Depth.ps(s2), Ob.Depth.ps(Ob.Code.depth(rest, s3)), 2147483648, hps2_le_end, hlt)
      +hps1_lt = Op.u32.le_lt_lt(Ob.Depth.ps(s1), Ob.Depth.ps(s2), 2147483648, hps1_le_2, hps2_lt)
      +hp_p1 = Wd.depth.peak.mono(a, Ob.Depth{d0, p, ps})
      +hp1_p2 = Wd.depth.peak.mono(b, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)})
      +hd_p2 = Op.u32.le.trans(d, p, Ob.Depth.peak(s2), hd_p, Op.u32.le.trans(p, Ob.Depth.peak(s1), Ob.Depth.peak(s2), hp_p1, hp1_p2))
      +emax_p2: {U32.max(d, Ob.Depth.peak(s2)) == Ob.Depth.peak(s2) : U32} = u32.max.of_le_l(d, Ob.Depth.peak(s2), hd_p2)
      Sm.ends_one.some(
        {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(rest, s3))), Nat.add(Nat.add(Ad.Sets(a), Ad.Sets(b)), Ad.Sets(rest)))), Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s3))))) == True{} : Bool},
        T.As.typed(Lo.Low.code(a, n), cn, tw, Nil{}), True{}, he_a, +ta => eta =>
        +hwa = Sm.typed.weaken(Lo.Low.code(a, n), cn, tw, Nil{}, vr, ta, eta)
        Sm.ends_one.some(
          {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(rest, s3))), Nat.add(Nat.add(Ad.Sets(a), Ad.Sets(b)), Ad.Sets(rest)))), Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s3))))) == True{} : Bool},
          T.As.typed(Lo.Low.code(b, n), cn, tw, Nil{}), True{}, he_b, +tb => etb =>
          +hwb = Sm.typed.weaken(Lo.Low.code(b, n), cn, tw, Nil{}, vr, tb, etb)
          +hp1_ps1 = Sm.depth.peak_le_ps(a, d0, p, ps, n, cn, tw, vr, Sm.Out.app(ta, vr), hd0_len, Op.u32.le.trans(d0, p, ps, hd0_p, hp_ps), hp_ps, hps1_lt, hwa, hca_a)
          +hd0_p1 = Op.u32.le.trans(d0, p, Ob.Depth.peak(s1), hd0_p, hp_p1)
          +hp2_ps2 = Sm.depth.peak_le_ps(b, d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1), n, cn, tw, vr, Sm.Out.app(tb, vr), hd0_len, Op.u32.le.trans(d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1), hd0_p1, hp1_ps1), hp1_ps1, hps2_lt, hwb, hca_b)
          +h_a = peak_sets.le_ps(a, d0, p, ps, n, cn, tw, vr, Sm.Out.app(ta, vr), hd0_len, hd0_p, hp_ps, hps1_lt, hwa, hca_a)
          +h_b = peak_sets.le_ps(b, d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1), n, cn, tw, vr, Sm.Out.app(tb, vr), hd0_len, hd0_p1, hp1_ps1, hps2_lt, hwb, hca_b)
          +h_ab = telescope2(U32.to_nat(ps), U32.to_nat(p), U32.to_nat(Ob.Depth.peak(s1)), U32.to_nat(Ob.Depth.ps(s1)), U32.to_nat(Ob.Depth.peak(s2)), U32.to_nat(Ob.Depth.ps(s2)), Ad.Sets(a), Ad.Sets(b), h_a, h_b)
          +h_r_raw = peak_sets.le_ps(rest, d, U32.max(d, Ob.Depth.peak(s2)), Ob.Depth.ps(s2), n, cn, tw, Con{True{}, vr}, tout, hl, Wd.u32.max.ge_l(d, Ob.Depth.peak(s2)),
            (%Equal.sym(U32, U32.max(d, Ob.Depth.peak(s2)), Ob.Depth.peak(s2), emax_p2) : {U32.is_le(_, Ob.Depth.ps(s2)) == True{} : Bool}; hp2_ps2), hlt, ht_r, hca_r)
          +h_r: {Nat.is_le(Nat.add(U32.to_nat(Ob.Depth.ps(s2)), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(rest, s3))), Ad.Sets(rest))), Nat.add(U32.to_nat(Ob.Depth.peak(s2)), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s3))))) == True{} : Bool} =
            (%emax_p2 : {Nat.is_le(Nat.add(U32.to_nat(Ob.Depth.ps(s2)), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(rest, s3))), Ad.Sets(rest))), Nat.add(U32.to_nat(_), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s3))))) == True{} : Bool}; h_r_raw)
          telescope2(U32.to_nat(ps), U32.to_nat(p), U32.to_nat(Ob.Depth.peak(s2)), U32.to_nat(Ob.Depth.ps(s2)), U32.to_nat(Ob.Depth.peak(Ob.Code.depth(rest, s3))), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s3))), Nat.add(Ad.Sets(a), Ad.Sets(b)), Ad.Sets(rest), h_ab, h_r)))
    case Con{Em.Instr.if{+a, +b}, +rest} Nil{} _ _ ht _:
      K.none.some(T.Out, {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.if{a, b}, rest}, Ob.Depth{d, p, ps}))), Nat.add(Nat.add(Ad.Sets(a), Ad.Sets(b)), Ad.Sets(rest)))), Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.if{a, b}, rest}, Ob.Depth{d, p, ps}))))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.if{+a, +b}, +rest} Con{True{}, _} _ _ ht _:
      K.none.some(T.Out, {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.if{a, b}, rest}, Ob.Depth{d, p, ps}))), Nat.add(Nat.add(Ad.Sets(a), Ad.Sets(b)), Ad.Sets(rest)))), Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.if{a, b}, rest}, Ob.Depth{d, p, ps}))))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.when{+a}, +rest} Con{False{}, +vr} hl hlt ht hca0:
      +d0 = U32.sub(d, 1)
      +s1 = Ob.Code.depth(a, Ob.Depth{d0, p, ps})
      +hd0_len = Xs.u32.sub1.to_nat(d, List.length(&2, Bool, vr), hl)
      +hd0_p = Op.u32.le.trans(d0, d, p, Wd.u32.lt.to_le(d0, d, Xs.u32.sub1.lt(d, List.length(&2, Bool, vr), hl)), hd_p)
      +he_a = T.when.ok(T.Ends.none(T.As.typed(Lo.Low.code(a, n), cn, tw, Nil{})), T.As.typed(Lo.Low.code(rest, n), cn, tw, vr), tout, ht)
      +ht_r = T.when.r(T.Ends.none(T.As.typed(Lo.Low.code(a, n), cn, tw, Nil{})), T.As.typed(Lo.Low.code(rest, n), cn, tw, vr), tout, ht)
      +hca_a = Xs.bool.and_fst(Wd.CallArityOk(a, n, cn), Wd.CallArityOk(rest, n, cn), hca0)
      +hca_r = Xs.bool.and_snd(Wd.CallArityOk(a, n, cn), Wd.CallArityOk(rest, n, cn), hca0)
      +hps1_lt = Op.u32.le_lt_lt(Ob.Depth.ps(s1), Ob.Depth.ps(Ob.Code.depth(rest, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)})), 2147483648, Sm.depth.ps.mono(rest, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)}), hlt)
      +hp_p1 = Wd.depth.peak.mono(a, Ob.Depth{d0, p, ps})
      +hd0_p1 = Op.u32.le.trans(d0, p, Ob.Depth.peak(s1), hd0_p, hp_p1)
      Sm.ends_none.some(
        {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)}))), Nat.add(Ad.Sets(a), Ad.Sets(rest)))), Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)}))))) == True{} : Bool},
        T.As.typed(Lo.Low.code(a, n), cn, tw, Nil{}), he_a, +ta => eta =>
        +hwa = Sm.typed.weaken(Lo.Low.code(a, n), cn, tw, Nil{}, vr, ta, eta)
        +hp1_ps1 = Sm.depth.peak_le_ps(a, d0, p, ps, n, cn, tw, vr, Sm.Out.app(ta, vr), hd0_len, Op.u32.le.trans(d0, p, ps, hd0_p, hp_ps), hp_ps, hps1_lt, hwa, hca_a)
        +h_a = peak_sets.le_ps(a, d0, p, ps, n, cn, tw, vr, Sm.Out.app(ta, vr), hd0_len, hd0_p, hp_ps, hps1_lt, hwa, hca_a)
        +h_r = peak_sets.le_ps(rest, d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1), n, cn, tw, vr, tout, hd0_len, hd0_p1, hp1_ps1, hlt, ht_r, hca_r)
        telescope2(U32.to_nat(ps), U32.to_nat(p), U32.to_nat(Ob.Depth.peak(s1)), U32.to_nat(Ob.Depth.ps(s1)),
          U32.to_nat(Ob.Depth.peak(Ob.Code.depth(rest, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)}))),
          U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)}))),
          Ad.Sets(a), Ad.Sets(rest), h_a, h_r))
    case Con{Em.Instr.when{+a}, +rest} Nil{} _ _ ht _:
      K.none.some(T.Out, {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.when{a}, rest}, Ob.Depth{d, p, ps}))), Nat.add(Ad.Sets(a), Ad.Sets(rest)))), Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.when{a}, rest}, Ob.Depth{d, p, ps}))))) == True{} : Bool}, tout, ht)
    case Con{Em.Instr.when{+a}, +rest} Con{True{}, _} _ _ ht _:
      K.none.some(T.Out, {Nat.is_le(Nat.add(U32.to_nat(ps), Nat.add(U32.to_nat(Ob.Depth.peak(Ob.Code.depth(Con{Em.Instr.when{a}, rest}, Ob.Depth{d, p, ps}))), Nat.add(Ad.Sets(a), Ad.Sets(rest)))), Nat.add(U32.to_nat(p), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(Con{Em.Instr.when{a}, rest}, Ob.Depth{d, p, ps}))))) == True{} : Bool}, tout, ht)

# ---------------------------------------------------------------------------
# 3. DefInit for Em.Fun.put(d)
# ---------------------------------------------------------------------------

def pick.elim(b: Bool, -A: Data, x: Bool.pick(Data, b, A, Unit), eb: {b == True{} : Bool}) -> A:
  match b x eb:
    case True{} x0 _: x0
    case False{} _ hf: K.ff(A, hf)

def pick.mk(b: Bool, -A: Data, f: @+h: {b == True{} : Bool} -> A) -> Bool.pick(Data, b, A, Unit):
  match b f:
    case True{} f0: f0({==})
    case False{} _: Unit{}

def OpGen(+o: Nt.Op, +x: Nt.Exp, +y: Nt.Exp, +at: Em.At, +ps: Is()) -> Is():
  Em.Exp.put(x, at, Em.Op.mid(o, Em.Second.put(Em.Op.is_two(o), qs => Em.Exp.put(y, at, qs), Em.Op.fin(o, Em.At.tmp(at), ps))))

def op_put.plus.wd(-P: Is() -> Type, +x: Nt.Exp, w: Nt.Wd, +at: Em.At, +ps: Is(),
  f_plus: @+k: Nat -> P(Em.Exp.put(x, at, Em.Eight.put(k, Em.Put.add(ps)))),
  f_gen: P(OpGen(Nt.Op.plus{}, x, Nt.Exp.imm{w}, at, ps))) ->
  P(Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, Nt.Exp.imm{w}}, at, ps)):
  match w f_gen:
    case Nt.Wd.num{+k} _: f_plus(k)
    case Nt.Wd.ptr{_, _, _} fg: fg
    case Nt.Wd.ctor{_} fg: fg
    case Nt.Wd.odd{_} fg: fg
    case Nt.Wd.lab{_} fg: fg
    case Nt.Wd.rfl{} fg: fg
    case Nt.Wd.opq{} fg: fg
    case Nt.Wd.nil{} fg: fg
    case Nt.Wd.nat{_} fg: fg
    case Nt.Wd.word{_, _} fg: fg
    case Nt.Wd.u32{_} fg: fg
    case Nt.Wd.fun{_} fg: fg
    case Nt.Wd.exp{_} fg: fg
    case Nt.Wd.none{} fg: fg
    case Nt.Wd.hdr{_, _} fg: fg
    case Nt.Wd.fwd{_} fg: fg
    case Nt.Wd.adr{_} fg: fg
    case Nt.Wd.slot{_, _} fg: fg
    case Nt.Wd.raw{_} fg: fg
    case Nt.Wd.arr{_, _, _} fg: fg
    case Nt.Wd.flat{_, _} fg: fg

def op_put.plus(-P: Is() -> Type, +x: Nt.Exp, y: Nt.Exp, +at: Em.At, +ps: Is(),
  f_plus: @+k: Nat -> P(Em.Exp.put(x, at, Em.Eight.put(k, Em.Put.add(ps)))),
  f_gen: P(OpGen(Nt.Op.plus{}, x, y, at, ps))) ->
  P(Em.Exp.put(Nt.Exp.op{Nt.Op.plus{}, x, y}, at, ps)):
  match y f_gen:
    case Nt.Exp.imm{w} fg: op_put.plus.wd(P, x, w, at, ps, f_plus, fg)
    case Nt.Exp.loc{_} fg: fg
    case Nt.Exp.reg{_} fg: fg
    case Nt.Exp.load{_, _} fg: fg
    case Nt.Exp.field{_, _, _} fg: fg
    case Nt.Exp.byte{_, _} fg: fg
    case Nt.Exp.op{_, _, _} fg: fg
    case Nt.Exp.if{_, _, _, _, _} fg: fg

def op_put.minus.wd(-P: Is() -> Type, +x: Nt.Exp, w: Nt.Wd, +at: Em.At, +ps: Is(),
  f_minus: @+k: Nat -> P(Em.Exp.put(x, at, Em.Eight.put(k, Em.Put.sub(ps)))),
  f_gen: P(OpGen(Nt.Op.minus{}, x, Nt.Exp.imm{w}, at, ps))) ->
  P(Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, Nt.Exp.imm{w}}, at, ps)):
  match w f_gen:
    case Nt.Wd.num{+k} _: f_minus(k)
    case Nt.Wd.ptr{_, _, _} fg: fg
    case Nt.Wd.ctor{_} fg: fg
    case Nt.Wd.odd{_} fg: fg
    case Nt.Wd.lab{_} fg: fg
    case Nt.Wd.rfl{} fg: fg
    case Nt.Wd.opq{} fg: fg
    case Nt.Wd.nil{} fg: fg
    case Nt.Wd.nat{_} fg: fg
    case Nt.Wd.word{_, _} fg: fg
    case Nt.Wd.u32{_} fg: fg
    case Nt.Wd.fun{_} fg: fg
    case Nt.Wd.exp{_} fg: fg
    case Nt.Wd.none{} fg: fg
    case Nt.Wd.hdr{_, _} fg: fg
    case Nt.Wd.fwd{_} fg: fg
    case Nt.Wd.adr{_} fg: fg
    case Nt.Wd.slot{_, _} fg: fg
    case Nt.Wd.raw{_} fg: fg
    case Nt.Wd.arr{_, _, _} fg: fg
    case Nt.Wd.flat{_, _} fg: fg

def op_put.minus(-P: Is() -> Type, +x: Nt.Exp, y: Nt.Exp, +at: Em.At, +ps: Is(),
  f_minus: @+k: Nat -> P(Em.Exp.put(x, at, Em.Eight.put(k, Em.Put.sub(ps)))),
  f_gen: P(OpGen(Nt.Op.minus{}, x, y, at, ps))) ->
  P(Em.Exp.put(Nt.Exp.op{Nt.Op.minus{}, x, y}, at, ps)):
  match y f_gen:
    case Nt.Exp.imm{w} fg: op_put.minus.wd(P, x, w, at, ps, f_minus, fg)
    case Nt.Exp.loc{_} fg: fg
    case Nt.Exp.reg{_} fg: fg
    case Nt.Exp.load{_, _} fg: fg
    case Nt.Exp.field{_, _, _} fg: fg
    case Nt.Exp.byte{_, _} fg: fg
    case Nt.Exp.op{_, _, _} fg: fg
    case Nt.Exp.if{_, _, _, _, _} fg: fg

def op_put.shln.wd(-P: Is() -> Type, +x: Nt.Exp, w: Nt.Wd, +at: Em.At, +ps: Is(),
  f_shln: @+k: Nat -> P(Em.Exp.put(x, at, Em.Shift.by(Nat.is_lt(k, 32n), Em.Opcode.shl32{}, U32.from_nat(k), ps))),
  f_gen: P(OpGen(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{w}, at, ps))) ->
  P(Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, Nt.Exp.imm{w}}, at, ps)):
  match w f_gen:
    case Nt.Wd.nat{+k} _: f_shln(k)
    case Nt.Wd.ptr{_, _, _} fg: fg
    case Nt.Wd.ctor{_} fg: fg
    case Nt.Wd.odd{_} fg: fg
    case Nt.Wd.lab{_} fg: fg
    case Nt.Wd.rfl{} fg: fg
    case Nt.Wd.opq{} fg: fg
    case Nt.Wd.nil{} fg: fg
    case Nt.Wd.word{_, _} fg: fg
    case Nt.Wd.u32{_} fg: fg
    case Nt.Wd.fun{_} fg: fg
    case Nt.Wd.exp{_} fg: fg
    case Nt.Wd.none{} fg: fg
    case Nt.Wd.hdr{_, _} fg: fg
    case Nt.Wd.fwd{_} fg: fg
    case Nt.Wd.adr{_} fg: fg
    case Nt.Wd.num{_} fg: fg
    case Nt.Wd.slot{_, _} fg: fg
    case Nt.Wd.raw{_} fg: fg
    case Nt.Wd.arr{_, _, _} fg: fg
    case Nt.Wd.flat{_, _} fg: fg

def op_put.shln(-P: Is() -> Type, +x: Nt.Exp, y: Nt.Exp, +at: Em.At, +ps: Is(),
  f_shln: @+k: Nat -> P(Em.Exp.put(x, at, Em.Shift.by(Nat.is_lt(k, 32n), Em.Opcode.shl32{}, U32.from_nat(k), ps))),
  f_gen: P(OpGen(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, y, at, ps))) ->
  P(Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shln{}}, x, y}, at, ps)):
  match y f_gen:
    case Nt.Exp.imm{w} fg: op_put.shln.wd(P, x, w, at, ps, f_shln, fg)
    case Nt.Exp.loc{_} fg: fg
    case Nt.Exp.reg{_} fg: fg
    case Nt.Exp.load{_, _} fg: fg
    case Nt.Exp.field{_, _, _} fg: fg
    case Nt.Exp.byte{_, _} fg: fg
    case Nt.Exp.op{_, _, _} fg: fg
    case Nt.Exp.if{_, _, _, _, _} fg: fg

def op_put.shrn.wd(-P: Is() -> Type, +x: Nt.Exp, w: Nt.Wd, +at: Em.At, +ps: Is(),
  f_shrn: @+k: Nat -> P(Em.Exp.put(x, at, Em.Shift.by(Nat.is_lt(k, 32n), Em.Opcode.shr32{}, U32.from_nat(k), ps))),
  f_gen: P(OpGen(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{w}, at, ps))) ->
  P(Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, Nt.Exp.imm{w}}, at, ps)):
  match w f_gen:
    case Nt.Wd.nat{+k} _: f_shrn(k)
    case Nt.Wd.ptr{_, _, _} fg: fg
    case Nt.Wd.ctor{_} fg: fg
    case Nt.Wd.odd{_} fg: fg
    case Nt.Wd.lab{_} fg: fg
    case Nt.Wd.rfl{} fg: fg
    case Nt.Wd.opq{} fg: fg
    case Nt.Wd.nil{} fg: fg
    case Nt.Wd.word{_, _} fg: fg
    case Nt.Wd.u32{_} fg: fg
    case Nt.Wd.fun{_} fg: fg
    case Nt.Wd.exp{_} fg: fg
    case Nt.Wd.none{} fg: fg
    case Nt.Wd.hdr{_, _} fg: fg
    case Nt.Wd.fwd{_} fg: fg
    case Nt.Wd.adr{_} fg: fg
    case Nt.Wd.num{_} fg: fg
    case Nt.Wd.slot{_, _} fg: fg
    case Nt.Wd.raw{_} fg: fg
    case Nt.Wd.arr{_, _, _} fg: fg
    case Nt.Wd.flat{_, _} fg: fg

def op_put.shrn(-P: Is() -> Type, +x: Nt.Exp, y: Nt.Exp, +at: Em.At, +ps: Is(),
  f_shrn: @+k: Nat -> P(Em.Exp.put(x, at, Em.Shift.by(Nat.is_lt(k, 32n), Em.Opcode.shr32{}, U32.from_nat(k), ps))),
  f_gen: P(OpGen(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, y, at, ps))) ->
  P(Em.Exp.put(Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, y}, at, ps)):
  match y f_gen:
    case Nt.Exp.imm{w} fg: op_put.shrn.wd(P, x, w, at, ps, f_shrn, fg)
    case Nt.Exp.loc{_} fg: fg
    case Nt.Exp.reg{_} fg: fg
    case Nt.Exp.load{_, _} fg: fg
    case Nt.Exp.field{_, _, _} fg: fg
    case Nt.Exp.byte{_, _} fg: fg
    case Nt.Exp.op{_, _, _} fg: fg
    case Nt.Exp.if{_, _, _, _, _} fg: fg

def op_put.prim(-P: Is() -> Type, p: Nt.Prim, +x: Nt.Exp, y: Nt.Exp, +at: Em.At, +ps: Is(),
  f_shln: @+k: Nat -> P(Em.Exp.put(x, at, Em.Shift.by(Nat.is_lt(k, 32n), Em.Opcode.shl32{}, U32.from_nat(k), ps))),
  f_shrn: @+k: Nat -> P(Em.Exp.put(x, at, Em.Shift.by(Nat.is_lt(k, 32n), Em.Opcode.shr32{}, U32.from_nat(k), ps))),
  f_gen: P(OpGen(Nt.Op.prim{p}, x, y, at, ps))) ->
  P(Em.Exp.put(Nt.Exp.op{Nt.Op.prim{p}, x, y}, at, ps)):
  match p f_gen:
    case Nt.Prim.u32_shln{} fg: op_put.shln(P, x, y, at, ps, f_shln, fg)
    case Nt.Prim.u32_shrn{} fg: op_put.shrn(P, x, y, at, ps, f_shrn, fg)
    case Nt.Prim.nat_add{} fg: fg
    case Nt.Prim.nat_double{} fg: fg
    case Nt.Prim.nat_pred{} fg: fg
    case Nt.Prim.nat_sub{} fg: fg
    case Nt.Prim.nat_mul{} fg: fg
    case Nt.Prim.u32_add{} fg: fg
    case Nt.Prim.u32_sub{} fg: fg
    case Nt.Prim.u32_mul{} fg: fg
    case Nt.Prim.u32_div{} fg: fg
    case Nt.Prim.u32_mod{} fg: fg
    case Nt.Prim.nat_div{} fg: fg
    case Nt.Prim.nat_mod{} fg: fg
    case Nt.Prim.u32_and{} fg: fg
    case Nt.Prim.u32_or{} fg: fg
    case Nt.Prim.u32_xor{} fg: fg
    case Nt.Prim.u32_not{} fg: fg
    case Nt.Prim.u32_inc{} fg: fg
    case Nt.Prim.u32_shl{} fg: fg
    case Nt.Prim.u32_shr{} fg: fg
    case Nt.Prim.u32_to_nat{} fg: fg
    case Nt.Prim.u32_from_nat{} fg: fg
    case Nt.Prim.u32_fit{_} fg: fg
    case Nt.Prim.word_u32{_} fg: fg
    case Nt.Prim.word_nat{_} fg: fg
    case Nt.Prim.u32_word{} fg: fg
    case Nt.Prim.word_tail{_} fg: fg

def op_put.elim(-P: Is() -> Type, o: Nt.Op, +x: Nt.Exp, y: Nt.Exp, +at: Em.At, +ps: Is(),
  f_plus: @+k: Nat -> P(Em.Exp.put(x, at, Em.Eight.put(k, Em.Put.add(ps)))),
  f_minus: @+k: Nat -> P(Em.Exp.put(x, at, Em.Eight.put(k, Em.Put.sub(ps)))),
  f_shln: @+k: Nat -> P(Em.Exp.put(x, at, Em.Shift.by(Nat.is_lt(k, 32n), Em.Opcode.shl32{}, U32.from_nat(k), ps))),
  f_shrn: @+k: Nat -> P(Em.Exp.put(x, at, Em.Shift.by(Nat.is_lt(k, 32n), Em.Opcode.shr32{}, U32.from_nat(k), ps))),
  f_gen: P(OpGen(o, x, y, at, ps))) ->
  P(Em.Exp.put(Nt.Exp.op{o, x, y}, at, ps)):
  match o f_gen:
    case Nt.Op.plus{} fg: op_put.plus(P, x, y, at, ps, f_plus, fg)
    case Nt.Op.minus{} fg: op_put.minus(P, x, y, at, ps, f_minus, fg)
    case Nt.Op.prim{p} fg: op_put.prim(P, p, x, y, at, ps, f_shln, f_shrn, fg)
    case Nt.Op.q1{} fg: fg
    case Nt.Op.succ{} fg: fg
    case Nt.Op.cons{} fg: fg
    case Nt.Op.snoc{} fg: fg
    case Nt.Op.to_u32{} fg: fg
    case Nt.Op.label{} fg: fg
    case Nt.Op.build{} fg: fg
    case Nt.Op.odd{} fg: fg
    case Nt.Op.data{} fg: fg
    case Nt.Op.move{} fg: fg
    case Nt.Op.adr{} fg: fg
    case Nt.Op.fwd{} fg: fg
    case Nt.Op.size{} fg: fg
    case Nt.Op.at{} fg: fg
    case Nt.Op.span{} fg: fg
    case Nt.Op.add{} fg: fg
    case Nt.Op.sub{} fg: fg
    case Nt.Op.half{} fg: fg
    case Nt.Op.words{} fg: fg
    case Nt.Op.slot{} fg: fg
    case Nt.Op.left{} fg: fg
    case Nt.Op.right{} fg: fg
    case Nt.Op.from{} fg: fg
    case Nt.Op.count{} fg: fg
    case Nt.Op.arr{} fg: fg
    case Nt.Op.num{} fg: fg
    case Nt.Op.mul{} fg: fg

def HpMaskOk(hp: Em.Hp, +mt: U32, +hh: Bool) -> Data:
  match hp:
    case Em.Hp.global{}: Unit
    case Em.Hp.local{h, _}: K.P2({h == U32.inc(mt) : U32}, {hh == True{} : Bool})

def MaskOk(m: Wd.InitMask, +n: Nat, +t_nat: Nat, +hp: Em.Hp) -> Data:
  match m:
    case Wd.InitMask{mn, mt, _, hh}:
      K.P2({mt == U32.from_nat(t_nat) : U32},
      K.P2({U32.is_le(U32.from_nat(n), mn) == True{} : Bool},
      K.P2(Bool.pick(Data, Nat.is_lt(n, t_nat), {mn == U32.from_nat(n) : U32}, Unit),
           HpMaskOk(hp, mt, hh))))

def mask_ok.has_lt(m: Wd.InitMask, +n: Nat, +t_nat: Nat, +hp: Em.Hp, +i: Nat,
  +hf: {N.fits(32n, 2n+t_nat) == True{} : Bool}, +hn_le: {Nat.is_le(n, t_nat) == True{} : Bool},
  +hi: {Nat.is_lt(i, n) == True{} : Bool}, +hm: MaskOk(m, n, t_nat, hp)) ->
  {Wd.InitMask.has(m, U32.from_nat(i)) == True{} : Bool}:
  match m hm:
    case Wd.InitMask{+mn, +mt, +ht, +hh} p:
      (_, (hle_n, _)) = p
      +hfn: {N.fits(32n, n) == True{} : Bool} = N.fits.le(32n, n, 2n+t_nat, K.le.trans(n, t_nat, 2n+t_nat, hn_le, K.le.succ(t_nat, 1n+t_nat, K.le.succ(t_nat, t_nat, K.le.refl(t_nat)))), hf)
      +hfi: {N.fits(32n, i) == True{} : Bool} = N.fits.le(32n, i, n, K.lt.weak(i, n, hi), hfn)
      +hlt_in: {U32.is_lt(U32.from_nat(i), U32.from_nat(n)) == True{} : Bool} =
        (%Equal.sym(Bool, U32.is_lt(U32.from_nat(i), U32.from_nat(n)), Nat.is_lt(U32.to_nat(U32.from_nat(i)), U32.to_nat(U32.from_nat(n))), Wd.u32.lt.to_nat_eq(U32.from_nat(i), U32.from_nat(n))) : {_ == True{} : Bool};
         %Equal.sym(Nat, U32.to_nat(U32.from_nat(i)), i, I.to.from(i, hfi)) : {Nat.is_lt(_, U32.to_nat(U32.from_nat(n))) == True{} : Bool};
         %Equal.sym(Nat, U32.to_nat(U32.from_nat(n)), n, I.to.from(n, hfn)) : {Nat.is_lt(i, _) == True{} : Bool}; hi)
      +hlt_mn: {U32.is_lt(U32.from_nat(i), mn) == True{} : Bool} = Op.u32.lt_le_lt(U32.from_nat(i), U32.from_nat(n), mn, hlt_in, hle_n)
      %Equal.sym(Bool, U32.is_lt(U32.from_nat(i), mn), True{}, hlt_mn) :
        {Bool.or(_, Bool.or(Bool.and(ht, U32.is_eq(U32.from_nat(i), mt)), Bool.and(hh, U32.is_eq(U32.from_nat(i), U32.inc(mt))))) == True{} : Bool}
      {==}

def mask_ok.has_h(m: Wd.InitMask, +n: Nat, +t_nat: Nat, +h: U32, +off: U32,
  +hm: MaskOk(m, n, t_nat, Em.Hp.local{h, off})) ->
  {Wd.InitMask.has(m, h) == True{} : Bool}:
  match m hm:
    case Wd.InitMask{+mn, +mt, +ht, +hh} p:
      (_, (_, (_, (eh, ehh)))) = p
      +eeq: {U32.is_eq(h, U32.inc(mt)) == True{} : Bool} = Wd.u32.eq.true_of_eq(h, U32.inc(mt), eh)
      +h2: {Bool.and(hh, U32.is_eq(h, U32.inc(mt))) == True{} : Bool} = K.and.i(hh, U32.is_eq(h, U32.inc(mt)), ehh, eeq)
      Wd.bool.or_true_r(U32.is_lt(h, mn), Bool.or(Bool.and(ht, U32.is_eq(h, mt)), Bool.and(hh, U32.is_eq(h, U32.inc(mt)))),
        Wd.bool.or_true_r(Bool.and(ht, U32.is_eq(h, mt)), Bool.and(hh, U32.is_eq(h, U32.inc(mt))), h2))

def mask_ok.set_t.pick(eq: Bool, +mn: U32, +mt: U32, +un: U32,
  +eeq: {U32.is_eq(mt, mn) == eq : Bool},
  +hle: {U32.is_le(un, mn) == True{} : Bool},
  +hmt_lt: {U32.is_lt(mt, 4294967295) == True{} : Bool}) ->
  {U32.is_le(un, Bool.pick(U32, eq, U32.inc(mn), mn)) == True{} : Bool}:
  match eq eeq:
    case False{} _: hle
    case True{} e0:
      +emt_mn: {mt == mn : U32} = Q.eq.of(mt, mn, e0)
      +hmn_lt: {U32.is_lt(mn, 4294967295) == True{} : Bool} = (%emt_mn : {U32.is_lt(_, 4294967295) == True{} : Bool}; hmt_lt)
      Op.u32.le.trans(un, mn, U32.inc(mn), hle, Wd.u32.lt.to_le(mn, U32.inc(mn), Wd.u32.lt.inc(mn, hmn_lt)))

def u32.eq.false_of_lt(+a: U32, +b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.is_eq(b, a) == False{} : Bool}:
  Wd.u32.eq.sym_false(a, b, Op.u32.lt.ne(a, b, h))

def nat.lt.to_u32_lt(+a: Nat, +b: Nat, +hfb: {N.fits(32n, b) == True{} : Bool}, +h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {U32.is_lt(U32.from_nat(a), U32.from_nat(b)) == True{} : Bool}:
  +hfa: {N.fits(32n, a) == True{} : Bool} = N.fits.le(32n, a, b, K.lt.weak(a, b, h), hfb)
  %Equal.sym(Bool, U32.is_lt(U32.from_nat(a), U32.from_nat(b)), Nat.is_lt(U32.to_nat(U32.from_nat(a)), U32.to_nat(U32.from_nat(b))), Wd.u32.lt.to_nat_eq(U32.from_nat(a), U32.from_nat(b))) : {_ == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(a)), a, I.to.from(a, hfa)) : {Nat.is_lt(_, U32.to_nat(U32.from_nat(b))) == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(b)), b, I.to.from(b, hfb)) : {Nat.is_lt(a, _) == True{} : Bool}
  h

def fits32_add2.lt_max(+t: Nat, +hf: {N.fits(32n, 2n+t) == True{} : Bool}) ->
  K.P2({U32.is_lt(U32.from_nat(t), 4294967295) == True{} : Bool},
       {U32.is_lt(U32.inc(U32.from_nat(t)), 4294967295) == True{} : Bool}):
  +hft1: {N.fits(32n, 1n+t) == True{} : Bool} = N.fits.pred(32n, 1n+t, hf)
  +hft0: {N.fits(32n, t) == True{} : Bool} = N.fits.pred(32n, t, hft1)
  +h2le: {Nat.is_le(2n+t, U32.to_nat(4294967295)) == True{} : Bool} =
    (%I.to.from(2n+t, hf) : {Nat.is_le(_, U32.to_nat(4294967295)) == True{} : Bool};
     (%Wd.u32.le.to_nat_eq(U32.from_nat(2n+t), 4294967295) : {_ == True{} : Bool};
      Ca.u32.le_max(U32.from_nat(2n+t))))
  +h1lt: {Nat.is_lt(1n+t, U32.to_nat(4294967295)) == True{} : Bool} = K.le.lt(1n+t, U32.to_nat(4294967295), h2le)
  +h0lt: {Nat.is_lt(t, U32.to_nat(4294967295)) == True{} : Bool} = K.lt.pred(t, U32.to_nat(4294967295), h1lt)
  +hu0: {U32.is_lt(U32.from_nat(t), 4294967295) == True{} : Bool} =
    (%Equal.sym(Bool, U32.is_lt(U32.from_nat(t), 4294967295), Nat.is_lt(U32.to_nat(U32.from_nat(t)), U32.to_nat(4294967295)), Wd.u32.lt.to_nat_eq(U32.from_nat(t), 4294967295)) : {_ == True{} : Bool};
     %Equal.sym(Nat, U32.to_nat(U32.from_nat(t)), t, I.to.from(t, hft0)) : {Nat.is_lt(_, U32.to_nat(4294967295)) == True{} : Bool}; h0lt)
  +hu1: {U32.is_lt(U32.inc(U32.from_nat(t)), 4294967295) == True{} : Bool} =
    (%Equal.sym(U32, U32.inc(U32.from_nat(t)), U32.from_nat(1n+t), u32.inc.from_nat(t)) : {U32.is_lt(_, 4294967295) == True{} : Bool};
     %Equal.sym(Bool, U32.is_lt(U32.from_nat(1n+t), 4294967295), Nat.is_lt(U32.to_nat(U32.from_nat(1n+t)), U32.to_nat(4294967295)), Wd.u32.lt.to_nat_eq(U32.from_nat(1n+t), 4294967295)) : {_ == True{} : Bool};
     %Equal.sym(Nat, U32.to_nat(U32.from_nat(1n+t)), 1n+t, I.to.from(1n+t, hft1)) : {Nat.is_lt(_, U32.to_nat(4294967295)) == True{} : Bool}; h1lt)
  (hu0, hu1)

def hp_mask.or(hp: Em.Hp, +mt: U32, +hh: Bool, +b: Bool, +h: HpMaskOk(hp, mt, hh)) -> HpMaskOk(hp, mt, Bool.or(hh, b)):
  match hp h:
    case Em.Hp.global{} _: Unit{}
    case Em.Hp.local{_, _} p:
      (eh, ehh) = p
      (eh, (%Equal.sym(Bool, hh, True{}, ehh) : {Bool.or(_, b) == True{} : Bool}; {==}))

def mask_ok.set_t.ok(m: Wd.InitMask, +n: Nat, +t_nat: Nat, +hp: Em.Hp,
  +hf: {N.fits(32n, 2n+t_nat) == True{} : Bool},
  +hm: MaskOk(m, n, t_nat, hp)) ->
  MaskOk(Wd.InitMask.set(m, U32.from_nat(t_nat)), n, t_nat, hp):
  match m hm:
    case Wd.InitMask{+mn, +mt, +ht, +hh} p:
      (emt, (hle_n, (h_lt, hhp))) = p
      +hmt_lt = K.p2.fst({U32.is_lt(U32.from_nat(t_nat), 4294967295) == True{} : Bool}, {U32.is_lt(U32.inc(U32.from_nat(t_nat)), 4294967295) == True{} : Bool}, fits32_add2.lt_max(t_nat, hf))
      +hft0: {N.fits(32n, t_nat) == True{} : Bool} = N.fits.pred(32n, t_nat, N.fits.pred(32n, 1n+t_nat, hf))
      (emt,
      (mask_ok.set_t.pick(U32.is_eq(U32.from_nat(t_nat), mn), mn, U32.from_nat(t_nat), U32.from_nat(n), {==}, hle_n, hmt_lt),
      (pick.mk(Nat.is_lt(n, t_nat), {Bool.pick(U32, U32.is_eq(U32.from_nat(t_nat), mn), U32.inc(mn), mn) == U32.from_nat(n) : U32}, +hlt_nt =>
        +emn_eq = pick.elim(Nat.is_lt(n, t_nat), {mn == U32.from_nat(n) : U32}, h_lt, hlt_nt)
        +hne: {U32.is_eq(U32.from_nat(t_nat), mn) == False{} : Bool} =
          (%Equal.sym(U32, mn, U32.from_nat(n), emn_eq) : {U32.is_eq(U32.from_nat(t_nat), _) == False{} : Bool};
           u32.eq.false_of_lt(U32.from_nat(n), U32.from_nat(t_nat), nat.lt.to_u32_lt(n, t_nat, hft0, hlt_nt)))
        %Equal.sym(Bool, U32.is_eq(U32.from_nat(t_nat), mn), False{}, hne) : {Bool.pick(U32, _, U32.inc(mn), mn) == U32.from_nat(n) : U32}
        emn_eq),
       hp_mask.or(hp, mt, hh, U32.is_eq(U32.from_nat(t_nat), U32.inc(mt)), hhp))))

def mask_ok.set_t.has(m: Wd.InitMask, +n: Nat, +t_nat: Nat, +hp: Em.Hp,
  +hm: MaskOk(m, n, t_nat, hp)) ->
  {Wd.InitMask.has(Wd.InitMask.set(m, U32.from_nat(t_nat)), U32.from_nat(t_nat)) == True{} : Bool}:
  match m hm:
    case Wd.InitMask{+mn, +mt, +ht, +hh} p:
      (emt, _) = p
      +eeq: {U32.is_eq(U32.from_nat(t_nat), mt) == True{} : Bool} = Wd.u32.eq.true_of_eq(U32.from_nat(t_nat), mt, Equal.sym(U32, mt, U32.from_nat(t_nat), emt))
      +hor_t: {Bool.or(ht, U32.is_eq(U32.from_nat(t_nat), mt)) == True{} : Bool} = Wd.bool.or_true_r(ht, U32.is_eq(U32.from_nat(t_nat), mt), eeq)
      +hand: {Bool.and(Bool.or(ht, U32.is_eq(U32.from_nat(t_nat), mt)), U32.is_eq(U32.from_nat(t_nat), mt)) == True{} : Bool} =
        K.and.i(Bool.or(ht, U32.is_eq(U32.from_nat(t_nat), mt)), U32.is_eq(U32.from_nat(t_nat), mt), hor_t, eeq)
      Wd.bool.or_true_r(U32.is_lt(U32.from_nat(t_nat), Bool.pick(U32, U32.is_eq(U32.from_nat(t_nat), mn), U32.inc(mn), mn)),
        Bool.or(Bool.and(Bool.or(ht, U32.is_eq(U32.from_nat(t_nat), mt)), U32.is_eq(U32.from_nat(t_nat), mt)),
          Bool.and(Bool.or(hh, U32.is_eq(U32.from_nat(t_nat), U32.inc(mt))), U32.is_eq(U32.from_nat(t_nat), U32.inc(mt)))),
        (%Equal.sym(Bool, Bool.and(Bool.or(ht, U32.is_eq(U32.from_nat(t_nat), mt)), U32.is_eq(U32.from_nat(t_nat), mt)), True{}, hand) :
          {Bool.or(_, Bool.and(Bool.or(hh, U32.is_eq(U32.from_nat(t_nat), U32.inc(mt))), U32.is_eq(U32.from_nat(t_nat), U32.inc(mt)))) == True{} : Bool}; {==}))

def mask_ok.set_h(m: Wd.InitMask, +n: Nat, +t_nat: Nat, +h: U32, +off: U32,
  +hf: {N.fits(32n, 2n+t_nat) == True{} : Bool},
  +hm: MaskOk(m, n, t_nat, Em.Hp.local{h, off})) ->
  MaskOk(Wd.InitMask.set(m, h), n, t_nat, Em.Hp.local{h, off}):
  match m hm:
    case Wd.InitMask{+mn, +mt, +ht, +hh} p:
      (emt, (hle_n, (h_lt, (eh, ehh)))) = p
      +hh_lt0 = K.p2.snd({U32.is_lt(U32.from_nat(t_nat), 4294967295) == True{} : Bool}, {U32.is_lt(U32.inc(U32.from_nat(t_nat)), 4294967295) == True{} : Bool}, fits32_add2.lt_max(t_nat, hf))
      +eh_u: {h == U32.inc(U32.from_nat(t_nat)) : U32} = Equal.trans(U32, h, U32.inc(mt), U32.inc(U32.from_nat(t_nat)), eh, Equal.cong(U32, U32, z => U32.inc(z), mt, U32.from_nat(t_nat), emt))
      +hh_lt: {U32.is_lt(h, 4294967295) == True{} : Bool} = (%Equal.sym(U32, h, U32.inc(U32.from_nat(t_nat)), eh_u) : {U32.is_lt(_, 4294967295) == True{} : Bool}; hh_lt0)
      +hft1: {N.fits(32n, 1n+t_nat) == True{} : Bool} = N.fits.pred(32n, 1n+t_nat, hf)
      (emt,
      (mask_ok.set_t.pick(U32.is_eq(h, mn), mn, h, U32.from_nat(n), {==}, hle_n, hh_lt),
      (pick.mk(Nat.is_lt(n, t_nat), {Bool.pick(U32, U32.is_eq(h, mn), U32.inc(mn), mn) == U32.from_nat(n) : U32}, +hlt_nt =>
        +emn_eq = pick.elim(Nat.is_lt(n, t_nat), {mn == U32.from_nat(n) : U32}, h_lt, hlt_nt)
        +hlt_n1: {Nat.is_lt(n, 1n+t_nat) == True{} : Bool} = K.lt.succ(n, t_nat, hlt_nt)
        +hlt_uh: {U32.is_lt(U32.from_nat(n), h) == True{} : Bool} =
          (%Equal.sym(U32, h, U32.inc(U32.from_nat(t_nat)), eh_u) : {U32.is_lt(U32.from_nat(n), _) == True{} : Bool};
           %Equal.sym(U32, U32.inc(U32.from_nat(t_nat)), U32.from_nat(1n+t_nat), u32.inc.from_nat(t_nat)) : {U32.is_lt(U32.from_nat(n), _) == True{} : Bool};
           nat.lt.to_u32_lt(n, 1n+t_nat, hft1, hlt_n1))
        +hne: {U32.is_eq(h, mn) == False{} : Bool} =
          (%Equal.sym(U32, mn, U32.from_nat(n), emn_eq) : {U32.is_eq(h, _) == False{} : Bool}; u32.eq.false_of_lt(U32.from_nat(n), h, hlt_uh))
        %Equal.sym(Bool, U32.is_eq(h, mn), False{}, hne) : {Bool.pick(U32, _, U32.inc(mn), mn) == U32.from_nat(n) : U32}
        emn_eq),
       (eh, (%Equal.sym(Bool, hh, True{}, ehh) : {Bool.or(_, U32.is_eq(h, U32.inc(mt))) == True{} : Bool}; {==})))))

def mask_ok.set_n(m: Wd.InitMask, +n: Nat, +t_nat: Nat, +hp: Em.Hp,
  +hlt: {Nat.is_lt(n, t_nat) == True{} : Bool},
  +hm: MaskOk(m, n, t_nat, hp)) ->
  MaskOk(Wd.InitMask.set(m, U32.from_nat(n)), 1n+n, t_nat, hp):
  match m hm:
    case Wd.InitMask{+mn, +mt, +ht, +hh} p:
      (emt, (_, (h_lt, hhp))) = p
      +emn: {mn == U32.from_nat(n) : U32} = pick.elim(Nat.is_lt(n, t_nat), {mn == U32.from_nat(n) : U32}, h_lt, hlt)
      +eeq: {U32.is_eq(U32.from_nat(n), mn) == True{} : Bool} = Wd.u32.eq.true_of_eq(U32.from_nat(n), mn, Equal.sym(U32, mn, U32.from_nat(n), emn))
      +enext: {Bool.pick(U32, U32.is_eq(U32.from_nat(n), mn), U32.inc(mn), mn) == U32.from_nat(1n+n) : U32} =
        (%Equal.sym(Bool, U32.is_eq(U32.from_nat(n), mn), True{}, eeq) : {Bool.pick(U32, _, U32.inc(mn), mn) == U32.from_nat(1n+n) : U32};
         Equal.trans(U32, U32.inc(mn), U32.inc(U32.from_nat(n)), U32.from_nat(1n+n),
           Equal.cong(U32, U32, z => U32.inc(z), mn, U32.from_nat(n), emn), u32.inc.from_nat(n)))
      (emt,
      ((%Equal.sym(U32, Bool.pick(U32, U32.is_eq(U32.from_nat(n), mn), U32.inc(mn), mn), U32.from_nat(1n+n), enext) : {U32.is_le(U32.from_nat(1n+n), _) == True{} : Bool};
        Op.u32.le.refl(U32.from_nat(1n+n))),
      (pick.mk(Nat.is_lt(1n+n, t_nat), {Bool.pick(U32, U32.is_eq(U32.from_nat(n), mn), U32.inc(mn), mn) == U32.from_nat(1n+n) : U32}, +_ => enext),
       hp_mask.or(hp, mt, hh, U32.is_eq(U32.from_nat(n), U32.inc(mt)), hhp))))

def mask_ok.hp_past(m: Wd.InitMask, +n: Nat, +t_nat: Nat, +hp: Em.Hp, +k: Nat, +hm: MaskOk(m, n, t_nat, hp)) ->
  MaskOk(m, n, t_nat, Em.Hp.past(hp, k)):
  match m hp hm:
    case Wd.InitMask{_, _, _, _} Em.Hp.global{} p: p
    case Wd.InitMask{_, _, _, _} Em.Hp.local{_, _} p: p

def mask_ok.hp_whole(m: Wd.InitMask, +n: Nat, +t_nat: Nat, +hp: Em.Hp, +hm: MaskOk(m, n, t_nat, hp)) ->
  MaskOk(m, n, t_nat, Em.Hp.whole(hp)):
  match m hp hm:
    case Wd.InitMask{_, _, _, _} Em.Hp.global{} p: p
    case Wd.InitMask{_, _, _, _} Em.Hp.local{_, _} p: p

# Pure-op / constant helpers preserve DefInit directly
def def_init.wd(w: Nt.Wd, +ps: Is(), +m: Wd.InitMask, h: {Wd.DefInit(ps, m) == True{} : Bool}) ->
  {Wd.DefInit(Em.Wd.put(w, ps), m) == True{} : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _}: h
    case Nt.Wd.ptr{Nt.Cell.pair{_}, _, _}: h
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _}: h
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _}: h
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _}: h
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _}: h
    case Nt.Wd.ctor{_}: h
    case Nt.Wd.odd{_}: h
    case Nt.Wd.lab{_}: h
    case Nt.Wd.rfl{}: h
    case Nt.Wd.opq{}: h
    case Nt.Wd.nil{}: h
    case Nt.Wd.nat{_}: h
    case Nt.Wd.word{_, _}: h
    case Nt.Wd.u32{_}: h
    case Nt.Wd.fun{Nt.Fn.def{_, _, _}}: h
    case Nt.Wd.fun{Nt.Fn.rt{_}}: h
    case Nt.Wd.exp{Nt.Fn.def{_, _, _}}: h
    case Nt.Wd.exp{Nt.Fn.rt{_}}: h
    case Nt.Wd.none{}: h
    case Nt.Wd.hdr{_, Nt.Fn.def{_, _, _}}: h
    case Nt.Wd.hdr{_, Nt.Fn.rt{_}}: h
    case Nt.Wd.fwd{_}: h
    case Nt.Wd.adr{_}: h
    case Nt.Wd.num{_}: h
    case Nt.Wd.slot{_, _}: h
    case Nt.Wd.raw{_}: h
    case Nt.Wd.arr{_, _, _}: h
    case Nt.Wd.flat{_, _}: h

def def_init.ptr(t: Nt.Cell, +d: Bool, +a: U32, +ps: Is(), +m: Wd.InitMask, h: {Wd.DefInit(ps, m) == True{} : Bool}) ->
  {Wd.DefInit(Em.Ptr.put(t, d, a, ps), m) == True{} : Bool}:
  match t:
    case Nt.Cell.ctor{_, _}: h
    case Nt.Cell.pair{_}: h
    case Nt.Cell.con{}: h
    case Nt.Cell.fun{}: h
    case Nt.Cell.exp{}: h
    case Nt.Cell.frame{}: h

def def_init.put_more(z: Bool, +off: U32, +ps: Is(), +m: Wd.InitMask, h: {Wd.DefInit(ps, m) == True{} : Bool}) ->
  {Wd.DefInit(Em.Put.more.if(z, off, ps), m) == True{} : Bool}:
  match z:
    case True{}: h
    case False{}: h

def def_init.shift_by(ok: Bool, +o: Em.Opcode, +sh: U32, +ps: Is(), +m: Wd.InitMask, h: {Wd.DefInit(ps, m) == True{} : Bool}) ->
  {Wd.DefInit(Em.Shift.by(ok, o, sh, ps), m) == True{} : Bool}:
  match ok:
    case True{}: h
    case False{}: h

def def_init.is_count.if(lt: Bool, +p: Nat, +ps: Is(), +m: Wd.InitMask, h: {Wd.DefInit(ps, m) == True{} : Bool}) ->
  {Wd.DefInit(Em.Is.count.if(lt, p, ps), m) == True{} : Bool}:
  match lt:
    case True{}: h
    case False{}: h

def def_init.is_count(k: Nat, +ps: Is(), +m: Wd.InitMask, h: {Wd.DefInit(ps, m) == True{} : Bool}) ->
  {Wd.DefInit(Em.Is.count(k, ps), m) == True{} : Bool}:
  match k:
    case 0n: h
    case 1n++p: def_init.is_count.if(Nat.is_lt(p, 15n), 1n+p, ps, m, h)

def def_init.is_cell.if(lt: Bool, +p: Nat, +nm: Bs(), +ps: Is(), +m: Wd.InitMask, h: {Wd.DefInit(ps, m) == True{} : Bool}) ->
  {Wd.DefInit(Em.Is.cell.if(lt, p, nm, ps), m) == True{} : Bool}:
  match lt:
    case True{}: h
    case False{}: h

def def_init.is_cell(k: Nat, +nm: Bs(), +ps: Is(), +m: Wd.InitMask, h: {Wd.DefInit(ps, m) == True{} : Bool}) ->
  {Wd.DefInit(Em.Is.cell(k, nm, ps), m) == True{} : Bool}:
  match k:
    case 0n: h
    case 1n++p: def_init.is_cell.if(Nat.is_lt(p, 15n), 1n+p, nm, ps, m, h)

# Helpers that tee/set t (U32.from_nat(t_nat)) then possibly get t
def def_init.get_t(+t: U32, +ps: Is(), +m: Wd.InitMask,
  ht: {Wd.InitMask.has(m, t) == True{} : Bool}, hps: {Wd.DefInit(ps, m) == True{} : Bool}) ->
  {Wd.DefInit(Em.Put.get(t, ps), m) == True{} : Bool}:
  K.and.i(Wd.InitMask.has(m, t), Wd.DefInit(ps, m), ht, hps)

def def_init.is_ctor(sp: Nt.Special, +k: Bs(), +n: Nat, +t_nat: Nat, +hp: Em.Hp, +ps: Is(), +m: Wd.InitMask,
  +hf: {N.fits(32n, 2n+t_nat) == True{} : Bool}, +hm: MaskOk(m, n, t_nat, hp),
  hps: @+m2: Wd.InitMask -> @+hm2: MaskOk(m2, n, t_nat, hp) -> {Wd.DefInit(ps, m2) == True{} : Bool}) ->
  {Wd.DefInit(Em.Is.ctor(sp, k, U32.from_nat(t_nat), ps), m) == True{} : Bool}:
  match sp:
    case Nt.Special.zero{}:
      def_init.get_t(U32.from_nat(t_nat), Em.Is.label(k, Em.Put.either(ps)), Wd.InitMask.set(m, U32.from_nat(t_nat)),
        mask_ok.set_t.has(m, n, t_nat, hp, hm), hps(Wd.InitMask.set(m, U32.from_nat(t_nat)), mask_ok.set_t.ok(m, n, t_nat, hp, hf, hm)))
    case Nt.Special.succ{}:
      def_init.get_t(U32.from_nat(t_nat), Em.Is.label(k, Em.Put.either(ps)), Wd.InitMask.set(m, U32.from_nat(t_nat)),
        mask_ok.set_t.has(m, n, t_nat, hp, hm), hps(Wd.InitMask.set(m, U32.from_nat(t_nat)), mask_ok.set_t.ok(m, n, t_nat, hp, hf, hm)))
    case Nt.Special.wnil{}:
      def_init.get_t(U32.from_nat(t_nat), Em.Is.label(k, Em.Put.either(ps)), Wd.InitMask.set(m, U32.from_nat(t_nat)),
        mask_ok.set_t.has(m, n, t_nat, hp, hm), hps(Wd.InitMask.set(m, U32.from_nat(t_nat)), mask_ok.set_t.ok(m, n, t_nat, hp, hf, hm)))
    case Nt.Special.wcon{}:
      def_init.get_t(U32.from_nat(t_nat), Em.Is.label(k, Em.Put.either(ps)), Wd.InitMask.set(m, U32.from_nat(t_nat)),
        mask_ok.set_t.has(m, n, t_nat, hp, hm), hps(Wd.InitMask.set(m, U32.from_nat(t_nat)), mask_ok.set_t.ok(m, n, t_nat, hp, hf, hm)))
    case Nt.Special.u32{}:
      def_init.get_t(U32.from_nat(t_nat), Em.Is.label(k, Em.Put.either(ps)), Wd.InitMask.set(m, U32.from_nat(t_nat)),
        mask_ok.set_t.has(m, n, t_nat, hp, hm), hps(Wd.InitMask.set(m, U32.from_nat(t_nat)), mask_ok.set_t.ok(m, n, t_nat, hp, hf, hm)))
    case Nt.Special.none{}: hps(m, hm)

def def_init.is_fields.if(same: Bool, +k: Nat, +n: Nat, +t_nat: Nat, +hp: Em.Hp, +ps: Is(), +m: Wd.InitMask,
  +hf: {N.fits(32n, 2n+t_nat) == True{} : Bool}, +hm: MaskOk(m, n, t_nat, hp),
  hps: @+m2: Wd.InitMask -> @+hm2: MaskOk(m2, n, t_nat, hp) -> {Wd.DefInit(ps, m2) == True{} : Bool}) ->
  {Wd.DefInit(Em.Is.fields.if(same, k, U32.from_nat(t_nat), ps), m) == True{} : Bool}:
  match same:
    case True{}:
      +t = U32.from_nat(t_nat)
      +m1 = Wd.InitMask.set(m, t)
      def_init.get_t(t, Em.Is.count(k, Em.Put.either(ps)), m1, mask_ok.set_t.has(m, n, t_nat, hp, hm),
        def_init.is_count(k, Em.Put.either(ps), m1, hps(m1, mask_ok.set_t.ok(m, n, t_nat, hp, hf, hm))))
    case False{}:
      +t = U32.from_nat(t_nat)
      +m1 = Wd.InitMask.set(m, t)
      def_init.get_t(t, Em.Is.count(k, Em.Put.both(ps)), m1, mask_ok.set_t.has(m, n, t_nat, hp, hm),
        def_init.is_count(k, Em.Put.both(ps), m1, hps(m1, mask_ok.set_t.ok(m, n, t_nat, hp, hf, hm))))

def def_init.is_fields(sp: Nt.Special, +k: Nat, +n: Nat, +t_nat: Nat, +hp: Em.Hp, +ps: Is(), +m: Wd.InitMask,
  +hf: {N.fits(32n, 2n+t_nat) == True{} : Bool}, +hm: MaskOk(m, n, t_nat, hp),
  hps: @+m2: Wd.InitMask -> @+hm2: MaskOk(m2, n, t_nat, hp) -> {Wd.DefInit(ps, m2) == True{} : Bool}) ->
  {Wd.DefInit(Em.Is.fields(sp, k, U32.from_nat(t_nat), ps), m) == True{} : Bool}:
  match sp:
    case Nt.Special.none{}: def_init.is_count(k, ps, m, hps(m, hm))
    case Nt.Special.zero{}: def_init.is_fields.if(Nat.is_eq(Em.Special.count(Nt.Special.zero{}), k), k, n, t_nat, hp, ps, m, hf, hm, hps)
    case Nt.Special.succ{}: def_init.is_fields.if(Nat.is_eq(Em.Special.count(Nt.Special.succ{}), k), k, n, t_nat, hp, ps, m, hf, hm, hps)
    case Nt.Special.wnil{}: def_init.is_fields.if(Nat.is_eq(Em.Special.count(Nt.Special.wnil{}), k), k, n, t_nat, hp, ps, m, hf, hm, hps)
    case Nt.Special.wcon{}: def_init.is_fields.if(Nat.is_eq(Em.Special.count(Nt.Special.wcon{}), k), k, n, t_nat, hp, ps, m, hf, hm, hps)
    case Nt.Special.u32{}: def_init.is_fields.if(Nat.is_eq(Em.Special.count(Nt.Special.u32{}), k), k, n, t_nat, hp, ps, m, hf, hm, hps)

def special.not_none(sp: Nt.Special) -> Bool:
  match sp:
    case Nt.Special.none{}: False{}
    case _: True{}

def def_init.is_exact.branch(+nm: Bs(), +k: Nat, +n: Nat, +t_nat: Nat, +hp: Em.Hp, +ps: Is(), +m: Wd.InitMask,
  +hf: {N.fits(32n, 2n+t_nat) == True{} : Bool}, +hm: MaskOk(m, n, t_nat, hp),
  hps: @+m2: Wd.InitMask -> @+hm2: MaskOk(m2, n, t_nat, hp) -> {Wd.DefInit(ps, m2) == True{} : Bool}) ->
  {Wd.DefInit(Em.Put.get(U32.from_nat(t_nat), Em.Is.label(nm, Em.Put.either(Em.Put.get(U32.from_nat(t_nat), Em.Is.packed(Em.Put.get(U32.from_nat(t_nat), Em.Is.cell(k, nm, Em.Put.either(Em.Put.both(ps))))))))), Wd.InitMask.set(m, U32.from_nat(t_nat))) == True{} : Bool}:
  +t = U32.from_nat(t_nat)
  +m1 = Wd.InitMask.set(m, t)
  +hm1 = mask_ok.set_t.ok(m, n, t_nat, hp, hf, hm)
  +ht1 = mask_ok.set_t.has(m, n, t_nat, hp, hm)
  +after: Is() = Em.Put.get(t, Em.Is.packed(Em.Put.get(t, Em.Is.cell(k, nm, Em.Put.either(Em.Put.both(ps))))))
  +h_after: {Wd.DefInit(after, m1) == True{} : Bool} =
    def_init.get_t(t, Em.Is.packed(Em.Put.get(t, Em.Is.cell(k, nm, Em.Put.either(Em.Put.both(ps))))), m1, ht1,
      def_init.get_t(t, Em.Is.cell(k, nm, Em.Put.either(Em.Put.both(ps))), m1, ht1,
        def_init.is_cell(k, nm, Em.Put.either(Em.Put.both(ps)), m1, hps(m1, hm1))))
  def_init.get_t(t, Em.Is.label(nm, Em.Put.either(after)), m1, ht1, h_after)

def def_init.is_exact.if(same: Bool, sp: Nt.Special, +nm: Bs(), +k: Nat, +n: Nat, +t_nat: Nat, +hp: Em.Hp, +ps: Is(), +m: Wd.InitMask,
  +hf: {N.fits(32n, 2n+t_nat) == True{} : Bool}, +hm: MaskOk(m, n, t_nat, hp),
  hnn: {special.not_none(sp) == True{} : Bool},
  hps: @+m2: Wd.InitMask -> @+hm2: MaskOk(m2, n, t_nat, hp) -> {Wd.DefInit(ps, m2) == True{} : Bool}) ->
  {Wd.DefInit(Em.Is.exact.if(same, sp, nm, k, U32.from_nat(t_nat), ps), m) == True{} : Bool}:
  match same sp hnn:
    case False{} _ _: def_init.is_cell(k, nm, ps, m, hps(m, hm))
    case True{} Nt.Special.zero{} _: def_init.is_exact.branch(nm, k, n, t_nat, hp, ps, m, hf, hm, hps)
    case True{} Nt.Special.succ{} _: def_init.is_exact.branch(nm, k, n, t_nat, hp, ps, m, hf, hm, hps)
    case True{} Nt.Special.wnil{} _: def_init.is_exact.branch(nm, k, n, t_nat, hp, ps, m, hf, hm, hps)
    case True{} Nt.Special.wcon{} _: def_init.is_exact.branch(nm, k, n, t_nat, hp, ps, m, hf, hm, hps)
    case True{} Nt.Special.u32{} _: def_init.is_exact.branch(nm, k, n, t_nat, hp, ps, m, hf, hm, hps)
    case True{} Nt.Special.none{} h0:
      K.ff({Wd.DefInit(Em.Is.exact.if(True{}, Nt.Special.none{}, nm, k, U32.from_nat(t_nat), ps), m) == True{} : Bool}, h0)

def def_init.is_exact(sp: Nt.Special, +nm: Bs(), +k: Nat, +n: Nat, +t_nat: Nat, +hp: Em.Hp, +ps: Is(), +m: Wd.InitMask,
  +hf: {N.fits(32n, 2n+t_nat) == True{} : Bool}, +hm: MaskOk(m, n, t_nat, hp),
  hps: @+m2: Wd.InitMask -> @+hm2: MaskOk(m2, n, t_nat, hp) -> {Wd.DefInit(ps, m2) == True{} : Bool}) ->
  {Wd.DefInit(Em.Is.exact(sp, nm, k, U32.from_nat(t_nat), ps), m) == True{} : Bool}:
  match sp:
    case Nt.Special.none{}: def_init.is_cell(k, nm, ps, m, hps(m, hm))
    case Nt.Special.zero{}: def_init.is_exact.if(Nat.is_eq(Em.Special.count(Nt.Special.zero{}), k), Nt.Special.zero{}, nm, k, n, t_nat, hp, ps, m, hf, hm, {==}, hps)
    case Nt.Special.succ{}: def_init.is_exact.if(Nat.is_eq(Em.Special.count(Nt.Special.succ{}), k), Nt.Special.succ{}, nm, k, n, t_nat, hp, ps, m, hf, hm, {==}, hps)
    case Nt.Special.wnil{}: def_init.is_exact.if(Nat.is_eq(Em.Special.count(Nt.Special.wnil{}), k), Nt.Special.wnil{}, nm, k, n, t_nat, hp, ps, m, hf, hm, {==}, hps)
    case Nt.Special.wcon{}: def_init.is_exact.if(Nat.is_eq(Em.Special.count(Nt.Special.wcon{}), k), Nt.Special.wcon{}, nm, k, n, t_nat, hp, ps, m, hf, hm, {==}, hps)
    case Nt.Special.u32{}: def_init.is_exact.if(Nat.is_eq(Em.Special.count(Nt.Special.u32{}), k), Nt.Special.u32{}, nm, k, n, t_nat, hp, ps, m, hf, hm, {==}, hps)

def def_init.special_field(sp: Nt.Special, i: Nat, +t: U32, +m: Wd.InitMask, +ht: {Wd.InitMask.has(m, t) == True{} : Bool}) ->
  {Wd.DefInit(Em.Special.field(sp, i, t, Nil{}), m) == True{} : Bool}:
  match sp i:
    case Nt.Special.succ{} _: def_init.get_t(t, Em.I64(0, 1, Em.Put.sub(Nil{})), m, ht, {==})
    case Nt.Special.wcon{} 0n: def_init.get_t(t, Em.Is.odd(Em.Put.select(Nil{})), m, ht, {==})
    case Nt.Special.wcon{} 1n+_:
      def_init.get_t(t, Em.Put.high(Em.I64(Em.Hi(1, 0), 0, Em.Put.sub(Em.Put.get(t, Em.Put.low(Em.Put.shr(1, Em.Put.or(Nil{}))))))), m, ht,
        def_init.get_t(t, Em.Put.low(Em.Put.shr(1, Em.Put.or(Nil{}))), m, ht, {==}))
    case Nt.Special.zero{} _: def_init.get_t(t, Em.I64(Em.Hi(33, 0), 0, Em.Put.add(Nil{})), m, ht, {==})
    case Nt.Special.wnil{} _: def_init.get_t(t, Em.I64(Em.Hi(33, 0), 0, Em.Put.add(Nil{})), m, ht, {==})
    case Nt.Special.u32{} _: def_init.get_t(t, Em.I64(Em.Hi(33, 0), 0, Em.Put.add(Nil{})), m, ht, {==})
    case Nt.Special.none{} _: def_init.get_t(t, Em.I64(Em.Hi(33, 0), 0, Em.Put.add(Nil{})), m, ht, {==})

def def_init.field.sp(+s0: Nt.Special, +i: Nat, +n: Nat, +t_nat: Nat, +hp: Em.Hp, +ps: Is(), +m: Wd.InitMask,
  +hf: {N.fits(32n, 2n+t_nat) == True{} : Bool}, +hm: MaskOk(m, n, t_nat, hp),
  hps: @+m2: Wd.InitMask -> @+hm2: MaskOk(m2, n, t_nat, hp) -> {Wd.DefInit(ps, m2) == True{} : Bool}) ->
  {Wd.DefInit(Em.Put.tee(U32.from_nat(t_nat), Em.Is.packed(Em.Put.if(Em.Special.field(s0, i, U32.from_nat(t_nat), Nil{}), Em.Put.get(U32.from_nat(t_nat), Em.Put.load(i, Nil{})), ps))), m) == True{} : Bool}:
  +t = U32.from_nat(t_nat)
  +m1 = Wd.InitMask.set(m, t)
  +hm1 = mask_ok.set_t.ok(m, n, t_nat, hp, hf, hm)
  +ht1 = mask_ok.set_t.has(m, n, t_nat, hp, hm)
  K.and.i(Wd.DefInit(Em.Special.field(s0, i, t, Nil{}), m1),
    Bool.and(Wd.DefInit(Em.Put.get(t, Em.Put.load(i, Nil{})), m1), Wd.DefInit(ps, m1)),
    def_init.special_field(s0, i, t, m1, ht1),
    K.and.i(Wd.DefInit(Em.Put.get(t, Em.Put.load(i, Nil{})), m1), Wd.DefInit(ps, m1),
      def_init.get_t(t, Em.Put.load(i, Nil{}), m1, ht1, {==}), hps(m1, hm1)))

def def_init.field(sp: Nt.Special, +i: Nat, +n: Nat, +t_nat: Nat, +hp: Em.Hp, +ps: Is(), +m: Wd.InitMask,
  +hf: {N.fits(32n, 2n+t_nat) == True{} : Bool}, +hm: MaskOk(m, n, t_nat, hp),
  hps: @+m2: Wd.InitMask -> @+hm2: MaskOk(m2, n, t_nat, hp) -> {Wd.DefInit(ps, m2) == True{} : Bool}) ->
  {Wd.DefInit(Em.Field.put(sp, i, U32.from_nat(t_nat), ps), m) == True{} : Bool}:
  match sp:
    case Nt.Special.none{}: hps(m, hm)
    case Nt.Special.zero{}: def_init.field.sp(Nt.Special.zero{}, i, n, t_nat, hp, ps, m, hf, hm, hps)
    case Nt.Special.succ{}: def_init.field.sp(Nt.Special.succ{}, i, n, t_nat, hp, ps, m, hf, hm, hps)
    case Nt.Special.wnil{}: def_init.field.sp(Nt.Special.wnil{}, i, n, t_nat, hp, ps, m, hf, hm, hps)
    case Nt.Special.wcon{}: def_init.field.sp(Nt.Special.wcon{}, i, n, t_nat, hp, ps, m, hf, hm, hps)
    case Nt.Special.u32{}: def_init.field.sp(Nt.Special.u32{}, i, n, t_nat, hp, ps, m, hf, hm, hps)

def def_init.test_mid(o: Nt.Test, +n: Nat, +t_nat: Nat, +hp: Em.Hp, +ps: Is(), +m: Wd.InitMask,
  +hf: {N.fits(32n, 2n+t_nat) == True{} : Bool}, +hm: MaskOk(m, n, t_nat, hp),
  hps: @+m2: Wd.InitMask -> @+hm2: MaskOk(m2, n, t_nat, hp) -> {Wd.DefInit(ps, m2) == True{} : Bool}) ->
  {Wd.DefInit(Em.Test.mid(o, U32.from_nat(t_nat), ps), m) == True{} : Bool}:
  match o:
    case Nt.Test.bits{}:
      +t = U32.from_nat(t_nat)
      +m1 = Wd.InitMask.set(m, t)
      +hm1 = mask_ok.set_t.ok(m, n, t_nat, hp, hf, hm)
      +ht1 = mask_ok.set_t.has(m, n, t_nat, hp, hm)
      def_init.get_t(t, Em.Is.word(Nt.Wd.ctor{Nt.Name.bool(False{})}, Em.Put.either(ps)), m1, ht1, hps(m1, hm1))
    case Nt.Test.rel{_}: hps(m, hm)
    case Nt.Test.num{_}: hps(m, hm)
    case Nt.Test.eq{}: hps(m, hm)
    case Nt.Test.lt{}: hps(m, hm)
    case Nt.Test.is_ctor{}: hps(m, hm)
    case Nt.Test.ctor{_}: hps(m, hm)
    case Nt.Test.count{_, _}: hps(m, hm)
    case Nt.Test.exact{_, _}: hps(m, hm)
    case Nt.Test.is_pair{}: hps(m, hm)
    case Nt.Test.pair{_}: hps(m, hm)
    case Nt.Test.live{}: hps(m, hm)
    case Nt.Test.fun{}: hps(m, hm)
    case Nt.Test.exp{}: hps(m, hm)
    case Nt.Test.is_lab{}: hps(m, hm)
    case Nt.Test.lab{_}: hps(m, hm)
    case Nt.Test.same{}: hps(m, hm)
    case Nt.Test.rfl{}: hps(m, hm)
    case Nt.Test.nil{}: hps(m, hm)
    case Nt.Test.con{}: hps(m, hm)
    case Nt.Test.none{}: hps(m, hm)
    case Nt.Test.small{}: hps(m, hm)
    case Nt.Test.ptr{}: hps(m, hm)
    case Nt.Test.data{}: hps(m, hm)
    case Nt.Test.fwd{}: hps(m, hm)
    case Nt.Test.arr{}: hps(m, hm)

def def_init.test_fin(o: Nt.Test, +n: Nat, +t_nat: Nat, +hp: Em.Hp, +ps: Is(), +m: Wd.InitMask,
  +hf: {N.fits(32n, 2n+t_nat) == True{} : Bool}, +hm: MaskOk(m, n, t_nat, hp),
  hps: @+m2: Wd.InitMask -> @+hm2: MaskOk(m2, n, t_nat, hp) -> {Wd.DefInit(ps, m2) == True{} : Bool}) ->
  {Wd.DefInit(Em.Test.fin(o, U32.from_nat(t_nat), ps), m) == True{} : Bool}:
  match o:
    case Nt.Test.rel{Nt.Rel.eq{}}: hps(m, hm)
    case Nt.Test.rel{Nt.Rel.lt{}}: hps(m, hm)
    case Nt.Test.rel{Nt.Rel.bit{}}: hps(m, hm)
    case Nt.Test.num{_}: hps(m, hm)
    case Nt.Test.eq{}: hps(m, hm)
    case Nt.Test.lt{}: hps(m, hm)
    case Nt.Test.is_ctor{}: hps(m, hm)
    case Nt.Test.ctor{+k}: def_init.is_ctor(Nt.Special.of(k), k, n, t_nat, hp, ps, m, hf, hm, hps)
    case Nt.Test.count{+k, +cnt}: def_init.is_fields(Nt.Special.of(k), cnt, n, t_nat, hp, ps, m, hf, hm, hps)
    case Nt.Test.exact{+k, +cnt}: def_init.is_exact(Nt.Special.of(k), k, cnt, n, t_nat, hp, ps, m, hf, hm, hps)
    case Nt.Test.is_pair{}: hps(m, hm)
    case Nt.Test.pair{_}: hps(m, hm)
    case Nt.Test.live{}: hps(m, hm)
    case Nt.Test.fun{}: hps(m, hm)
    case Nt.Test.exp{}: hps(m, hm)
    case Nt.Test.is_lab{}: hps(m, hm)
    case Nt.Test.lab{_}: hps(m, hm)
    case Nt.Test.same{}: hps(m, hm)
    case Nt.Test.rfl{}: hps(m, hm)
    case Nt.Test.nil{}: hps(m, hm)
    case Nt.Test.con{}: hps(m, hm)
    case Nt.Test.none{}: hps(m, hm)
    case Nt.Test.small{}: hps(m, hm)
    case Nt.Test.bits{}: hps(m, hm)
    case Nt.Test.ptr{}: hps(m, hm)
    case Nt.Test.data{}: hps(m, hm)
    case Nt.Test.fwd{}: hps(m, hm)
    case Nt.Test.arr{}: hps(m, hm)

def def_init.prim_mid(p: Nt.Prim, +ps: Is(), +m: Wd.InitMask, h: {Wd.DefInit(ps, m) == True{} : Bool}) ->
  {Wd.DefInit(Em.Prim.mid(p, ps), m) == True{} : Bool}:
  match p:
    case Nt.Prim.nat_add{}: h
    case Nt.Prim.nat_double{}: h
    case Nt.Prim.nat_pred{}: h
    case Nt.Prim.nat_sub{}: h
    case Nt.Prim.nat_mul{}: h
    case Nt.Prim.nat_div{}: h
    case Nt.Prim.nat_mod{}: h
    case Nt.Prim.u32_div{}: h
    case Nt.Prim.u32_mod{}: h
    case Nt.Prim.u32_add{}: h
    case Nt.Prim.u32_sub{}: h
    case Nt.Prim.u32_mul{}: h
    case Nt.Prim.u32_and{}: h
    case Nt.Prim.u32_or{}: h
    case Nt.Prim.u32_xor{}: h
    case Nt.Prim.u32_not{}: h
    case Nt.Prim.u32_inc{}: h
    case Nt.Prim.u32_shl{}: h
    case Nt.Prim.u32_shr{}: h
    case Nt.Prim.u32_shln{}: h
    case Nt.Prim.u32_shrn{}: h
    case Nt.Prim.u32_to_nat{}: h
    case Nt.Prim.u32_from_nat{}: h
    case Nt.Prim.u32_fit{_}: h
    case Nt.Prim.word_u32{_}: h
    case Nt.Prim.word_nat{_}: h
    case Nt.Prim.u32_word{}: h
    case Nt.Prim.word_tail{_}: h

def def_init.op_mid(o: Nt.Op, +ps: Is(), +m: Wd.InitMask, h: {Wd.DefInit(ps, m) == True{} : Bool}) ->
  {Wd.DefInit(Em.Op.mid(o, ps), m) == True{} : Bool}:
  match o:
    case Nt.Op.prim{p}: def_init.prim_mid(p, ps, m, h)
    case Nt.Op.q1{}: h
    case Nt.Op.succ{}: h
    case Nt.Op.cons{}: h
    case Nt.Op.snoc{}: h
    case Nt.Op.to_u32{}: h
    case Nt.Op.label{}: h
    case Nt.Op.build{}: h
    case Nt.Op.odd{}: h
    case Nt.Op.data{}: h
    case Nt.Op.move{}: h
    case Nt.Op.adr{}: h
    case Nt.Op.fwd{}: h
    case Nt.Op.size{}: h
    case Nt.Op.plus{}: h
    case Nt.Op.minus{}: h
    case Nt.Op.at{}: h
    case Nt.Op.span{}: h
    case Nt.Op.add{}: h
    case Nt.Op.sub{}: h
    case Nt.Op.half{}: h
    case Nt.Op.words{}: h
    case Nt.Op.slot{}: h
    case Nt.Op.left{}: h
    case Nt.Op.right{}: h
    case Nt.Op.from{}: h
    case Nt.Op.count{}: h
    case Nt.Op.arr{}: h
    case Nt.Op.num{}: h
    case Nt.Op.mul{}: h

def def_init.sum_nat(+n: Nat, +t_nat: Nat, +hp: Em.Hp, +ps: Is(), +m: Wd.InitMask,
  +hf: {N.fits(32n, 2n+t_nat) == True{} : Bool}, +hm: MaskOk(m, n, t_nat, hp),
  hps: @+m2: Wd.InitMask -> @+hm2: MaskOk(m2, n, t_nat, hp) -> {Wd.DefInit(ps, m2) == True{} : Bool}) ->
  {Wd.DefInit(Em.Sum.nat(U32.from_nat(t_nat), ps), m) == True{} : Bool}:
  +t = U32.from_nat(t_nat)
  +m1 = Wd.InitMask.set(m, t)
  +hm1 = mask_ok.set_t.ok(m, n, t_nat, hp, hf, hm)
  +ht1 = mask_ok.set_t.has(m, n, t_nat, hp, hm)
  def_init.get_t(t, Em.Put.shr(32, Em.I64(0, Em.Hi(Em.Kind.nat(), Em.Flag.data()), Em.Put.eq(Em.Put.select(ps)))), m1, ht1, hps(m1, hm1))

def def_init.prim_fin(p: Nt.Prim, +n: Nat, +t_nat: Nat, +hp: Em.Hp, +ps: Is(), +m: Wd.InitMask,
  +hf: {N.fits(32n, 2n+t_nat) == True{} : Bool}, +hm: MaskOk(m, n, t_nat, hp),
  hps: @+m2: Wd.InitMask -> @+hm2: MaskOk(m2, n, t_nat, hp) -> {Wd.DefInit(ps, m2) == True{} : Bool}) ->
  {Wd.DefInit(Em.Prim.fin(p, U32.from_nat(t_nat), ps), m) == True{} : Bool}:
  match p:
    case Nt.Prim.nat_add{}: def_init.sum_nat(n, t_nat, hp, ps, m, hf, hm, hps)
    case Nt.Prim.nat_double{}:
      +t = U32.from_nat(t_nat)
      +m1 = Wd.InitMask.set(m, t)
      def_init.get_t(t, Em.Put.low(Em.Sum.nat(t, ps)), m1, mask_ok.set_t.has(m, n, t_nat, hp, hm),
        def_init.sum_nat(n, t_nat, hp, ps, m1, hf, mask_ok.set_t.ok(m, n, t_nat, hp, hf, hm), hps))
    case Nt.Prim.nat_pred{}: hps(m, hm)
    case Nt.Prim.nat_sub{}:
      +t = U32.from_nat(t_nat)
      +m1 = Wd.InitMask.set(m, t)
      def_init.get_t(t, Em.I64(0, 0, Em.Put.op(Em.Opcode.ge_s{}, Em.Put.select(Em.High.nat(ps)))), m1, mask_ok.set_t.has(m, n, t_nat, hp, hm), hps(m1, mask_ok.set_t.ok(m, n, t_nat, hp, hf, hm)))
    case Nt.Prim.nat_mul{}:
      +t = U32.from_nat(t_nat)
      +m1 = Wd.InitMask.set(m, t)
      def_init.get_t(t, Em.Put.shr(32, Em.Put.op(Em.Opcode.eqz{}, Em.Put.select(ps))), m1, mask_ok.set_t.has(m, n, t_nat, hp, hm), hps(m1, mask_ok.set_t.ok(m, n, t_nat, hp, hf, hm)))
    case Nt.Prim.u32_add{}: hps(m, hm)
    case Nt.Prim.u32_sub{}: hps(m, hm)
    case Nt.Prim.u32_mul{}: hps(m, hm)
    case Nt.Prim.u32_div{}:
      +t = U32.from_nat(t_nat)
      +m1 = Wd.InitMask.set(m, t)
      def_init.get_t(t, Em.Put.wrap(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.op(Em.Opcode.eqz32{}, Em.Put.select(Em.Put.op(Em.Opcode.div{}, Em.I64(Em.Hi(Em.Kind.u32(), Em.Flag.data()), 0, Em.Put.or(ps))))))), m1, mask_ok.set_t.has(m, n, t_nat, hp, hm), hps(m1, mask_ok.set_t.ok(m, n, t_nat, hp, hf, hm)))
    case Nt.Prim.u32_mod{}:
      +t = U32.from_nat(t_nat)
      +m1 = Wd.InitMask.set(m, t)
      def_init.get_t(t, Em.Put.wrap(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.op(Em.Opcode.eqz32{}, Em.Put.select(Em.Put.op(Em.Opcode.rem{}, Em.I64(Em.Hi(Em.Kind.u32(), Em.Flag.data()), 0, Em.Put.or(ps))))))), m1, mask_ok.set_t.has(m, n, t_nat, hp, hm), hps(m1, mask_ok.set_t.ok(m, n, t_nat, hp, hf, hm)))
    case Nt.Prim.nat_div{}:
      +t = U32.from_nat(t_nat)
      +m1 = Wd.InitMask.set(m, t)
      def_init.get_t(t, Em.Put.wrap(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.op(Em.Opcode.eqz32{}, Em.Put.select(Em.Put.op(Em.Opcode.div{}, Em.I64(Em.Hi(Em.Kind.nat(), Em.Flag.data()), 0, Em.Put.or(ps))))))), m1, mask_ok.set_t.has(m, n, t_nat, hp, hm), hps(m1, mask_ok.set_t.ok(m, n, t_nat, hp, hf, hm)))
    case Nt.Prim.nat_mod{}:
      +t = U32.from_nat(t_nat)
      +m1 = Wd.InitMask.set(m, t)
      def_init.get_t(t, Em.Put.wrap(Em.Put.op(Em.Opcode.eqz32{}, Em.Put.op(Em.Opcode.eqz32{}, Em.Put.select(Em.Put.op(Em.Opcode.rem{}, Em.I64(Em.Hi(Em.Kind.nat(), Em.Flag.data()), 0, Em.Put.or(ps))))))), m1, mask_ok.set_t.has(m, n, t_nat, hp, hm), hps(m1, mask_ok.set_t.ok(m, n, t_nat, hp, hf, hm)))
    case Nt.Prim.u32_and{}: hps(m, hm)
    case Nt.Prim.u32_or{}: hps(m, hm)
    case Nt.Prim.u32_xor{}: hps(m, hm)
    case Nt.Prim.u32_not{}: hps(m, hm)
    case Nt.Prim.u32_inc{}: hps(m, hm)
    case Nt.Prim.u32_shl{}: hps(m, hm)
    case Nt.Prim.u32_shr{}: hps(m, hm)
    case Nt.Prim.u32_shln{}:
      +t = U32.from_nat(t_nat)
      +m1 = Wd.InitMask.set(m, t)
      def_init.get_t(t, Em.Put.low(Em.I64(0, 64, Em.Put.lt(Em.Put.select(Em.Put.wrap(Em.Low.u32(ps)))))), m1, mask_ok.set_t.has(m, n, t_nat, hp, hm), hps(m1, mask_ok.set_t.ok(m, n, t_nat, hp, hf, hm)))
    case Nt.Prim.u32_shrn{}:
      +t = U32.from_nat(t_nat)
      +m1 = Wd.InitMask.set(m, t)
      def_init.get_t(t, Em.Put.low(Em.I64(0, 64, Em.Put.lt(Em.Put.select(Em.Put.wrap(Em.Low.u32(ps)))))), m1, mask_ok.set_t.has(m, n, t_nat, hp, hm), hps(m1, mask_ok.set_t.ok(m, n, t_nat, hp, hf, hm)))
    case Nt.Prim.u32_to_nat{}: hps(m, hm)
    case Nt.Prim.u32_from_nat{}: hps(m, hm)
    case Nt.Prim.u32_fit{_}: hps(m, hm)
    case Nt.Prim.word_u32{_}: hps(m, hm)
    case Nt.Prim.word_nat{_}: hps(m, hm)
    case Nt.Prim.u32_word{}: hps(m, hm)
    case Nt.Prim.word_tail{_}: hps(m, hm)

def def_init.op_fin(o: Nt.Op, +n: Nat, +t_nat: Nat, +hp: Em.Hp, +ps: Is(), +m: Wd.InitMask,
  +hf: {N.fits(32n, 2n+t_nat) == True{} : Bool}, +hm: MaskOk(m, n, t_nat, hp),
  hps: @+m2: Wd.InitMask -> @+hm2: MaskOk(m2, n, t_nat, hp) -> {Wd.DefInit(ps, m2) == True{} : Bool}) ->
  {Wd.DefInit(Em.Op.fin(o, U32.from_nat(t_nat), ps), m) == True{} : Bool}:
  match o:
    case Nt.Op.prim{p}: def_init.prim_fin(p, n, t_nat, hp, ps, m, hf, hm, hps)
    case Nt.Op.q1{}: hps(m, hm)
    case Nt.Op.succ{}: hps(m, hm)
    case Nt.Op.cons{}:
      +t = U32.from_nat(t_nat)
      +m1 = Wd.InitMask.set(m, t)
      def_init.get_t(t, Em.Put.low(Em.Put.add(Em.I64(Em.Hi(1, 0), 0, Em.Put.add(ps)))), m1, mask_ok.set_t.has(m, n, t_nat, hp, hm), hps(m1, mask_ok.set_t.ok(m, n, t_nat, hp, hf, hm)))
    case Nt.Op.snoc{}:
      +t = U32.from_nat(t_nat)
      +m1 = Wd.InitMask.set(m, t)
      def_init.get_t(t, Em.Put.add(Em.I64(Em.Hi(1, 0), 0, Em.Put.add(ps))), m1, mask_ok.set_t.has(m, n, t_nat, hp, hm), hps(m1, mask_ok.set_t.ok(m, n, t_nat, hp, hf, hm)))
    case Nt.Op.to_u32{}: hps(m, hm)
    case Nt.Op.label{}: hps(m, hm)
    case Nt.Op.build{}:
      +t = U32.from_nat(t_nat)
      +m1 = Wd.InitMask.set(m, t)
      def_init.get_t(t, Em.Put.op(Em.Opcode.eqz{}, Em.Put.select(Em.Put.or(ps))), m1, mask_ok.set_t.has(m, n, t_nat, hp, hm), hps(m1, mask_ok.set_t.ok(m, n, t_nat, hp, hf, hm)))
    case Nt.Op.odd{}: hps(m, hm)
    case Nt.Op.data{}: hps(m, hm)
    case Nt.Op.move{}: hps(m, hm)
    case Nt.Op.adr{}: hps(m, hm)
    case Nt.Op.fwd{}: hps(m, hm)
    case Nt.Op.size{}:
      +t = U32.from_nat(t_nat)
      +m1 = Wd.InitMask.set(m, t)
      def_init.get_t(t, Em.Put.op(Em.Opcode.eqz{}, Em.Put.select(ps)), m1, mask_ok.set_t.has(m, n, t_nat, hp, hm), hps(m1, mask_ok.set_t.ok(m, n, t_nat, hp, hf, hm)))
    case Nt.Op.plus{}: hps(m, hm)
    case Nt.Op.minus{}: hps(m, hm)
    case Nt.Op.at{}: hps(m, hm)
    case Nt.Op.span{}: hps(m, hm)
    case Nt.Op.add{}: hps(m, hm)
    case Nt.Op.sub{}: hps(m, hm)
    case Nt.Op.half{}: hps(m, hm)
    case Nt.Op.words{}: hps(m, hm)
    case Nt.Op.slot{}: hps(m, hm)
    case Nt.Op.left{}:
      +t = U32.from_nat(t_nat)
      +m1 = Wd.InitMask.set(m, t)
      +hm1 = mask_ok.set_t.ok(m, n, t_nat, hp, hf, hm)
      +ht1 = mask_ok.set_t.has(m, n, t_nat, hp, hm)
      def_init.get_t(t, Em.Put.shr(38, Em.Flat.rest(t, Em.Put.sub(Em.Put.shl(37, Em.Put.sub(ps))))), m1, ht1,
        def_init.get_t(t, Em.Put.shr(38, Em.Flat.code(t, Em.I64(0, 1, Em.Put.sub(Em.Put.and(Em.Put.sub(Em.Put.shl(37, Em.Put.sub(ps)))))))), m1, ht1,
          def_init.get_t(t, Em.Put.shr(38, Em.I64(0, 1, Em.Put.sub(Em.Put.and(Em.Put.sub(Em.Put.shl(37, Em.Put.sub(ps))))))), m1, ht1, hps(m1, hm1))))
    case Nt.Op.right{}:
      +t = U32.from_nat(t_nat)
      +m1 = Wd.InitMask.set(m, t)
      +hm1 = mask_ok.set_t.ok(m, n, t_nat, hp, hf, hm)
      +ht1 = mask_ok.set_t.has(m, n, t_nat, hp, hm)
      def_init.get_t(t, Em.Put.shr(38, Em.Flat.rest(t, Em.Put.sub(Em.Put.shl(37, Em.Put.add(ps))))), m1, ht1,
        def_init.get_t(t, Em.Put.shr(38, Em.Flat.code(t, Em.I64(0, 1, Em.Put.sub(Em.Put.and(Em.Put.sub(Em.Put.shl(37, Em.Put.add(ps)))))))), m1, ht1,
          def_init.get_t(t, Em.Put.shr(38, Em.I64(0, 1, Em.Put.sub(Em.Put.and(Em.Put.sub(Em.Put.shl(37, Em.Put.add(ps))))))), m1, ht1, hps(m1, hm1))))
    case Nt.Op.from{}:
      +t = U32.from_nat(t_nat)
      +m1 = Wd.InitMask.set(m, t)
      +hm1 = mask_ok.set_t.ok(m, n, t_nat, hp, hf, hm)
      +ht1 = mask_ok.set_t.has(m, n, t_nat, hp, hm)
      def_init.get_t(t, Em.Put.shr(38, Em.Flat.code(t, Em.I64(0, 1, Em.Put.sub(Em.Put.and(Em.Put.shr(1, Em.I64(0, 4194303, Em.Put.and(ps)))))))), m1, ht1,
        def_init.get_t(t, Em.Put.shr(38, Em.I64(0, 1, Em.Put.sub(Em.Put.and(Em.Put.shr(1, Em.I64(0, 4194303, Em.Put.and(ps))))))), m1, ht1, hps(m1, hm1)))
    case Nt.Op.count{}:
      +t = U32.from_nat(t_nat)
      +m1 = Wd.InitMask.set(m, t)
      +hm1 = mask_ok.set_t.ok(m, n, t_nat, hp, hf, hm)
      +ht1 = mask_ok.set_t.has(m, n, t_nat, hp, hm)
      def_init.get_t(t, Em.Put.shr(38, Em.Flat.rest(t, Em.Put.sub(Em.I64(Em.Hi(Em.Kind.u32(), Em.Flag.data()), 0, Em.Put.or(ps))))), m1, ht1,
        def_init.get_t(t, Em.Put.shr(38, Em.Flat.code(t, Em.I64(0, 1, Em.Put.sub(Em.Put.and(Em.Put.sub(Em.I64(Em.Hi(Em.Kind.u32(), Em.Flag.data()), 0, Em.Put.or(ps)))))))), m1, ht1,
          def_init.get_t(t, Em.Put.shr(38, Em.I64(0, 1, Em.Put.sub(Em.Put.and(Em.Put.sub(Em.I64(Em.Hi(Em.Kind.u32(), Em.Flag.data()), 0, Em.Put.or(ps))))))), m1, ht1, hps(m1, hm1))))
    case Nt.Op.arr{}: hps(m, hm)
    case Nt.Op.num{}: hps(m, hm)
    case Nt.Op.mul{}: hps(m, hm)

def def_init.second(two: Bool, +y: Nt.Exp, +n: Nat, +t_nat: Nat, +hp: Em.Hp, +ps: Is(), +m: Wd.InitMask,
  hy: (@+qs: Is() -> @+m0: Wd.InitMask -> @+hm0: MaskOk(m0, n, t_nat, hp) ->
       (@+m2: Wd.InitMask -> @+hm2: MaskOk(m2, n, t_nat, hp) -> {Wd.DefInit(qs, m2) == True{} : Bool}) ->
       {Wd.DefInit(Em.Exp.put(y, Em.At{U32.from_nat(t_nat), hp}, qs), m0) == True{} : Bool}),
  +hm: MaskOk(m, n, t_nat, hp),
  hps: @+m2: Wd.InitMask -> @+hm2: MaskOk(m2, n, t_nat, hp) -> {Wd.DefInit(ps, m2) == True{} : Bool}) ->
  {Wd.DefInit(Em.Second.put(two, qs => Em.Exp.put(y, Em.At{U32.from_nat(t_nat), hp}, qs), ps), m) == True{} : Bool}:
  match two:
    case True{}: hy(ps, m, hm, hps)
    case False{}: hps(m, hm)

def def_init.reg(i: Nat, +n: Nat, +t_nat: Nat, +hp: Em.Hp, +ps: Is(), +m: Wd.InitMask,
  +hm: MaskOk(m, n, t_nat, hp),
  hps: @+m2: Wd.InitMask -> @+hm2: MaskOk(m2, n, t_nat, hp) -> {Wd.DefInit(ps, m2) == True{} : Bool}) ->
  {Wd.DefInit(Em.Reg.put(i, hp, ps), m) == True{} : Bool}:
  match i hp hm:
    case 0n Em.Hp.global{} hm0: hps(m, hm0)
    case 0n Em.Hp.local{+h, +off} hm0:
      K.and.i(Wd.InitMask.has(m, h), Wd.DefInit(Em.Put.more(off, ps), m),
        mask_ok.has_h(m, n, t_nat, h, off, hm0),
        def_init.put_more(U32.is_zero(off), off, ps, m, hps(m, hm0)))
    case 1n+_ _ hm0: hps(m, hm0)

def def_init.exp(e: Nt.Exp, +n: Nat, +t_nat: Nat, +hp: Em.Hp, +ps: Is(), +m: Wd.InitMask,
  +hf: {N.fits(32n, 2n+t_nat) == True{} : Bool}, +hn_le: {Nat.is_le(n, t_nat) == True{} : Bool},
  +hv: {Nt.Exp.is_valid(e, n) == True{} : Bool}, +hm: MaskOk(m, n, t_nat, hp),
  hps: @+m2: Wd.InitMask -> @+hm2: MaskOk(m2, n, t_nat, hp) -> {Wd.DefInit(ps, m2) == True{} : Bool}) ->
  {Wd.DefInit(Em.Exp.put(e, Em.At{U32.from_nat(t_nat), hp}, ps), m) == True{} : Bool}:
  match e hv:
    case Nt.Exp.loc{+i} hv0:
      K.and.i(Wd.InitMask.has(m, U32.from_nat(i)), Wd.DefInit(ps, m), mask_ok.has_lt(m, n, t_nat, hp, i, hf, hn_le, hv0, hm), hps(m, hm))
    case Nt.Exp.imm{+w} _: def_init.wd(w, ps, m, hps(m, hm))
    case Nt.Exp.reg{+i} _: def_init.reg(i, n, t_nat, hp, ps, m, hm, hps)
    case Nt.Exp.load{+x, +i} hv0:
      def_init.exp(x, n, t_nat, hp, Em.Put.load(i, ps), m, hf, hn_le, hv0, hm, +m1 => +hm1 => hps(m1, hm1))
    case Nt.Exp.field{+k, +x, +i} hv0:
      def_init.exp(x, n, t_nat, hp, Em.Field.put(Nt.Special.of(k), i, U32.from_nat(t_nat), ps), m, hf, hn_le, hv0, hm,
        +m1 => +hm1 => def_init.field(Nt.Special.of(k), i, n, t_nat, hp, ps, m1, hf, hm1, hps))
    case Nt.Exp.byte{+x, +y} hv0:
      +at: Em.At = Em.At{U32.from_nat(t_nat), hp}
      +hvx = K.and.l(Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(y, n), hv0)
      +hvy = K.and.r(Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(y, n), hv0)
      +after: Is() = Em.Put.add(Em.Put.wrap(Con{Em.Instr.load8{}, Em.I64(Em.Hi(Em.Kind.word(8n), Em.Flag.data()), 0, Em.Put.or(ps))}))
      def_init.exp(x, n, t_nat, hp, Em.Exp.put(y, at, after), m, hf, hn_le, hvx, hm,
        +m1 => +hm1 => def_init.exp(y, n, t_nat, hp, after, m1, hf, hn_le, hvy, hm1, +m2 => +hm2 => hps(m2, hm2)))
    case Nt.Exp.op{+o, +x, +y} hv0:
      +at: Em.At = Em.At{U32.from_nat(t_nat), hp}
      +hox = K.and.l(Nt.Op.is_valid(o) && Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(y, n), hv0)
      +hvx = K.and.r(Nt.Op.is_valid(o), Nt.Exp.is_valid(x, n), hox)
      +hvy = K.and.r(Nt.Op.is_valid(o) && Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(y, n), hv0)
      +fin: Is() = Em.Op.fin(o, U32.from_nat(t_nat), ps)
      +mid: Is() = Em.Op.mid(o, Em.Second.put(Em.Op.is_two(o), qs => Em.Exp.put(y, at, qs), fin))
      op_put.elim(
        code => (@+m2: Wd.InitMask -> @+hm2: MaskOk(m2, n, t_nat, hp) -> {Wd.DefInit(ps, m2) == True{} : Bool}) -> {Wd.DefInit(code, m) == True{} : Bool},
        o, x, y, at, ps,
        +k => hps0 => def_init.exp(x, n, t_nat, hp, Em.Eight.put(k, Em.Put.add(ps)), m, hf, hn_le, hvx, hm, +m1 => +hm1 => hps0(m1, hm1)),
        +k => hps0 => def_init.exp(x, n, t_nat, hp, Em.Eight.put(k, Em.Put.sub(ps)), m, hf, hn_le, hvx, hm, +m1 => +hm1 => hps0(m1, hm1)),
        +k => hps0 => def_init.exp(x, n, t_nat, hp, Em.Shift.by(Nat.is_lt(k, 32n), Em.Opcode.shl32{}, U32.from_nat(k), ps), m, hf, hn_le, hvx, hm,
          +m1 => +hm1 => def_init.shift_by(Nat.is_lt(k, 32n), Em.Opcode.shl32{}, U32.from_nat(k), ps, m1, hps0(m1, hm1))),
        +k => hps0 => def_init.exp(x, n, t_nat, hp, Em.Shift.by(Nat.is_lt(k, 32n), Em.Opcode.shr32{}, U32.from_nat(k), ps), m, hf, hn_le, hvx, hm,
          +m1 => +hm1 => def_init.shift_by(Nat.is_lt(k, 32n), Em.Opcode.shr32{}, U32.from_nat(k), ps, m1, hps0(m1, hm1))),
        hps0 => def_init.exp(x, n, t_nat, hp, mid, m, hf, hn_le, hvx, hm,
          +m1 => +hm1 => def_init.op_mid(o, Em.Second.put(Em.Op.is_two(o), qs => Em.Exp.put(y, at, qs), fin), m1,
            def_init.second(Em.Op.is_two(o), y, n, t_nat, hp, fin, m1,
              +qs => +m0 => +hm0 => hqs => def_init.exp(y, n, t_nat, hp, qs, m0, hf, hn_le, hvy, hm0, hqs),
              hm1, +m2 => +hm2 => def_init.op_fin(o, n, t_nat, hp, ps, m2, hf, hm2, hps0)))))(hps)
    case Nt.Exp.if{+o, +x, +y, +a, +b} hv0:
      +at: Em.At = Em.At{U32.from_nat(t_nat), hp}
      +vo = Nt.Test.is_valid(o)
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +va = Nt.Exp.is_valid(a, n)
      +vb = Nt.Exp.is_valid(b, n)
      +v1 = K.and.l(vo && vx && vy && va, vb, hv0)
      +v2 = K.and.l(vo && vx && vy, va, v1)
      +v3 = K.and.l(vo && vx, vy, v2)
      +hvx = K.and.r(vo, vx, v3)
      +hvy = K.and.r(vo && vx, vy, v2)
      +hva = K.and.r(vo && vx && vy, va, v1)
      +hvb = K.and.r(vo && vx && vy && va, vb, hv0)
      +pif: Is() = Em.Put.if(Em.Exp.put(a, at, Nil{}), Em.Exp.put(b, at, Nil{}), ps)
      +tfin: Is() = Em.Test.fin(o, U32.from_nat(t_nat), pif)
      +tmid: Is() = Em.Test.mid(o, U32.from_nat(t_nat), Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), tfin))
      def_init.exp(x, n, t_nat, hp, tmid, m, hf, hn_le, hvx, hm,
        +m1 => +hm1 => def_init.test_mid(o, n, t_nat, hp, Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), tfin), m1, hf, hm1,
          +m2 => +hm2 => def_init.second(Em.Test.is_two(o), y, n, t_nat, hp, tfin, m2,
            +qs => +m0 => +hm0 => hqs => def_init.exp(y, n, t_nat, hp, qs, m0, hf, hn_le, hvy, hm0, hqs), hm2,
            +m3 => +hm3 => def_init.test_fin(o, n, t_nat, hp, pif, m3, hf, hm3,
              +m4 => +hm4 => K.and.i(Wd.DefInit(Em.Exp.put(a, at, Nil{}), m4),
                Bool.and(Wd.DefInit(Em.Exp.put(b, at, Nil{}), m4), Wd.DefInit(ps, m4)),
                def_init.exp(a, n, t_nat, hp, Nil{}, m4, hf, hn_le, hva, hm4, +_ => +_ => {==}),
                K.and.i(Wd.DefInit(Em.Exp.put(b, at, Nil{}), m4), Wd.DefInit(ps, m4),
                  def_init.exp(b, n, t_nat, hp, Nil{}, m4, hf, hn_le, hvb, hm4, +_ => +_ => {==}), hps(m4, hm4)))))))

def def_init.exps(es: List<&2, Nt.Exp>, +n: Nat, +t_nat: Nat, +hp: Em.Hp, +ps: Is(), +m: Wd.InitMask,
  +hf: {N.fits(32n, 2n+t_nat) == True{} : Bool}, +hn_le: {Nat.is_le(n, t_nat) == True{} : Bool},
  +hv: {Nt.Exp.all_valid(es, n) == True{} : Bool}, +hm: MaskOk(m, n, t_nat, hp),
  hps: @+m2: Wd.InitMask -> @+hm2: MaskOk(m2, n, t_nat, hp) -> {Wd.DefInit(ps, m2) == True{} : Bool}) ->
  {Wd.DefInit(Em.Exp.puts(es, Em.At{U32.from_nat(t_nat), hp}, ps), m) == True{} : Bool}:
  match es hv:
    case Nil{} _: hps(m, hm)
    case Con{+e, +rest} hv0:
      +hve = K.and.l(Nt.Exp.is_valid(e, n), Nt.Exp.all_valid(rest, n), hv0)
      +hvr = K.and.r(Nt.Exp.is_valid(e, n), Nt.Exp.all_valid(rest, n), hv0)
      def_init.exp(e, n, t_nat, hp, Em.Exp.puts(rest, Em.At{U32.from_nat(t_nat), hp}, ps), m, hf, hn_le, hve, hm,
        +m1 => +hm1 => def_init.exps(rest, n, t_nat, hp, ps, m1, hf, hn_le, hvr, hm1, hps))

def def_init.test(+o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +n: Nat, +t_nat: Nat, +hp: Em.Hp, +ps: Is(), +m: Wd.InitMask,
  +hf: {N.fits(32n, 2n+t_nat) == True{} : Bool}, +hn_le: {Nat.is_le(n, t_nat) == True{} : Bool},
  +hvx: {Nt.Exp.is_valid(x, n) == True{} : Bool}, +hvy: {Nt.Exp.is_valid(y, n) == True{} : Bool}, +hm: MaskOk(m, n, t_nat, hp),
  hps: @+m2: Wd.InitMask -> @+hm2: MaskOk(m2, n, t_nat, hp) -> {Wd.DefInit(ps, m2) == True{} : Bool}) ->
  {Wd.DefInit(Em.Test.put(o, x, y, Em.At{U32.from_nat(t_nat), hp}, ps), m) == True{} : Bool}:
  +at: Em.At = Em.At{U32.from_nat(t_nat), hp}
  +tfin: Is() = Em.Test.fin(o, U32.from_nat(t_nat), ps)
  +tmid: Is() = Em.Test.mid(o, U32.from_nat(t_nat), Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), tfin))
  def_init.exp(x, n, t_nat, hp, tmid, m, hf, hn_le, hvx, hm,
    +m1 => +hm1 => def_init.test_mid(o, n, t_nat, hp, Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), tfin), m1, hf, hm1,
      +m2 => +hm2 => def_init.second(Em.Test.is_two(o), y, n, t_nat, hp, tfin, m2,
        +qs => +m0 => +hm0 => hqs => def_init.exp(y, n, t_nat, hp, qs, m0, hf, hn_le, hvy, hm0, hqs), hm2,
        +m3 => +hm3 => def_init.test_fin(o, n, t_nat, hp, ps, m3, hf, hm3, hps))))

def def_init.flags(es: List<&2, Nt.Exp>, +h: U32, +off: U32, +n: Nat, +t_nat: Nat, +h_off: U32, +ps: Is(), +m: Wd.InitMask,
  +hf: {N.fits(32n, 2n+t_nat) == True{} : Bool}, +hn_le: {Nat.is_le(n, t_nat) == True{} : Bool},
  +hv: {Nt.Exp.all_valid(es, n) == True{} : Bool}, +hm: MaskOk(m, n, t_nat, Em.Hp.local{h, h_off}),
  hps: {Wd.DefInit(ps, m) == True{} : Bool}) ->
  {Wd.DefInit(Em.Flags.put(es, h, off, ps), m) == True{} : Bool}:
  match es hv:
    case Nil{} _: hps
    case Con{Nt.Exp.imm{+w}, +rest} hv0:
      def_init.flags(rest, h, U32.add(off, 8), n, t_nat, h_off, ps, m, hf, hn_le, K.and.r(Nt.Wd.is_const(w), Nt.Exp.all_valid(rest, n), hv0), hm, hps)
    case Con{Nt.Exp.loc{+j}, +rest} hv0:
      +hvj = K.and.l(Nat.is_lt(j, n), Nt.Exp.all_valid(rest, n), hv0)
      +hvr = K.and.r(Nat.is_lt(j, n), Nt.Exp.all_valid(rest, n), hv0)
      K.and.i(Wd.InitMask.has(m, U32.from_nat(j)), Wd.DefInit(Em.Put.and(Em.Flags.put(rest, h, U32.add(off, 8), ps)), m),
        mask_ok.has_lt(m, n, t_nat, Em.Hp.local{h, h_off}, j, hf, hn_le, hvj, hm),
        def_init.flags(rest, h, U32.add(off, 8), n, t_nat, h_off, ps, m, hf, hn_le, hvr, hm, hps))
    case Con{Nt.Exp.reg{+i}, +rest} hv0:
      +hvr = K.and.r(Nat.is_lt(i, 8n), Nt.Exp.all_valid(rest, n), hv0)
      K.and.i(Wd.InitMask.has(m, h), Wd.DefInit(Em.Put.wrap(Con{Em.Instr.load{off}, Em.Put.and(Em.Flags.put(rest, h, U32.add(off, 8), ps))}), m),
        mask_ok.has_h(m, n, t_nat, h, h_off, hm),
        def_init.flags(rest, h, U32.add(off, 8), n, t_nat, h_off, ps, m, hf, hn_le, hvr, hm, hps))
    case Con{Nt.Exp.load{+x, +i}, +rest} hv0:
      +hvr = K.and.r(Nt.Exp.is_valid(x, n), Nt.Exp.all_valid(rest, n), hv0)
      K.and.i(Wd.InitMask.has(m, h), Wd.DefInit(Em.Put.wrap(Con{Em.Instr.load{off}, Em.Put.and(Em.Flags.put(rest, h, U32.add(off, 8), ps))}), m),
        mask_ok.has_h(m, n, t_nat, h, h_off, hm),
        def_init.flags(rest, h, U32.add(off, 8), n, t_nat, h_off, ps, m, hf, hn_le, hvr, hm, hps))
    case Con{Nt.Exp.field{+k, +x, +i}, +rest} hv0:
      +hvr = K.and.r(Nt.Exp.is_valid(x, n), Nt.Exp.all_valid(rest, n), hv0)
      K.and.i(Wd.InitMask.has(m, h), Wd.DefInit(Em.Put.wrap(Con{Em.Instr.load{off}, Em.Put.and(Em.Flags.put(rest, h, U32.add(off, 8), ps))}), m),
        mask_ok.has_h(m, n, t_nat, h, h_off, hm),
        def_init.flags(rest, h, U32.add(off, 8), n, t_nat, h_off, ps, m, hf, hn_le, hvr, hm, hps))
    case Con{Nt.Exp.byte{+x, +y}, +rest} hv0:
      +hvr = K.and.r(Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n), Nt.Exp.all_valid(rest, n), hv0)
      K.and.i(Wd.InitMask.has(m, h), Wd.DefInit(Em.Put.wrap(Con{Em.Instr.load{off}, Em.Put.and(Em.Flags.put(rest, h, U32.add(off, 8), ps))}), m),
        mask_ok.has_h(m, n, t_nat, h, h_off, hm),
        def_init.flags(rest, h, U32.add(off, 8), n, t_nat, h_off, ps, m, hf, hn_le, hvr, hm, hps))
    case Con{Nt.Exp.op{+o, +x, +y}, +rest} hv0:
      +hvr = K.and.r(Nt.Op.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n), Nt.Exp.all_valid(rest, n), hv0)
      K.and.i(Wd.InitMask.has(m, h), Wd.DefInit(Em.Put.wrap(Con{Em.Instr.load{off}, Em.Put.and(Em.Flags.put(rest, h, U32.add(off, 8), ps))}), m),
        mask_ok.has_h(m, n, t_nat, h, h_off, hm),
        def_init.flags(rest, h, U32.add(off, 8), n, t_nat, h_off, ps, m, hf, hn_le, hvr, hm, hps))
    case Con{Nt.Exp.if{+o, +x, +y, +a, +b}, +rest} hv0:
      +hvr = K.and.r(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(b, n), Nt.Exp.all_valid(rest, n), hv0)
      K.and.i(Wd.InitMask.has(m, h), Wd.DefInit(Em.Put.wrap(Con{Em.Instr.load{off}, Em.Put.and(Em.Flags.put(rest, h, U32.add(off, 8), ps))}), m),
        mask_ok.has_h(m, n, t_nat, h, h_off, hm),
        def_init.flags(rest, h, U32.add(off, 8), n, t_nat, h_off, ps, m, hf, hn_le, hvr, hm, hps))

def def_init.flags_of(t: Nt.Cell, es: List<&2, Nt.Exp>, +h: U32, +off: U32, +n: Nat, +t_nat: Nat, +h_off: U32, +ps: Is(), +m: Wd.InitMask,
  +hf: {N.fits(32n, 2n+t_nat) == True{} : Bool}, +hn_le: {Nat.is_le(n, t_nat) == True{} : Bool},
  +hv: {Nt.Exp.all_valid(es, n) == True{} : Bool}, +hm: MaskOk(m, n, t_nat, Em.Hp.local{h, h_off}),
  hps: {Wd.DefInit(ps, m) == True{} : Bool}) ->
  {Wd.DefInit(Em.Flags.of(t, es, h, off, ps), m) == True{} : Bool}:
  match t es hv:
    case Nt.Cell.pair{Bk.Quan.Q0{}} Con{+e, +rest} hv0:
      def_init.flags(rest, h, U32.add(off, 8), n, t_nat, h_off, ps, m, hf, hn_le, K.and.r(Nt.Exp.is_valid(e, n), Nt.Exp.all_valid(rest, n), hv0), hm, hps)
    case Nt.Cell.pair{Bk.Quan.Q0{}} Nil{} hv0:
      def_init.flags(Nil{}, h, off, n, t_nat, h_off, ps, m, hf, hn_le, hv0, hm, hps)
    case Nt.Cell.pair{Bk.Quan.Q1{}} +es0 hv0:
      def_init.flags(es0, h, off, n, t_nat, h_off, ps, m, hf, hn_le, hv0, hm, hps)
    case Nt.Cell.pair{Bk.Quan.Q2{}} +es0 hv0:
      def_init.flags(es0, h, off, n, t_nat, h_off, ps, m, hf, hn_le, hv0, hm, hps)
    case Nt.Cell.ctor{_, _} +es0 hv0:
      def_init.flags(es0, h, off, n, t_nat, h_off, ps, m, hf, hn_le, hv0, hm, hps)
    case Nt.Cell.con{} +es0 hv0:
      def_init.flags(es0, h, off, n, t_nat, h_off, ps, m, hf, hn_le, hv0, hm, hps)
    case Nt.Cell.fun{} +es0 hv0:
      def_init.flags(es0, h, off, n, t_nat, h_off, ps, m, hf, hn_le, hv0, hm, hps)
    case Nt.Cell.exp{} +es0 hv0:
      def_init.flags(es0, h, off, n, t_nat, h_off, ps, m, hf, hn_le, hv0, hm, hps)
    case Nt.Cell.frame{} +es0 hv0:
      def_init.flags(es0, h, off, n, t_nat, h_off, ps, m, hf, hn_le, hv0, hm, hps)

def def_init.new_put(kn: Em.Known, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +h: U32, +off: U32, +n: Nat, +t_nat: Nat, +ps: Is(), +m: Wd.InitMask,
  +hf: {N.fits(32n, 2n+t_nat) == True{} : Bool}, +hn_le: {Nat.is_le(n, t_nat) == True{} : Bool},
  +hv: {Nt.Exp.all_valid(es, n) == True{} : Bool}, +hm: MaskOk(m, n, t_nat, Em.Hp.local{h, off}),
  hps: {Wd.DefInit(ps, m) == True{} : Bool}) ->
  {Wd.DefInit(Em.New.put(kn, t, es, h, off, ps), m) == True{} : Bool}:
  match kn:
    case Em.Known.no{}:
      K.and.i(Wd.InitMask.has(m, h), Wd.DefInit(Em.Ptr.put(t, False{}, off, Em.Put.add(ps)), m),
        mask_ok.has_h(m, n, t_nat, h, off, hm), def_init.ptr(t, False{}, off, Em.Put.add(ps), m, hps))
    case Em.Known.yes{}:
      K.and.i(Wd.InitMask.has(m, h), Wd.DefInit(Em.Ptr.put(t, True{}, off, Em.Put.add(ps)), m),
        mask_ok.has_h(m, n, t_nat, h, off, hm), def_init.ptr(t, True{}, off, Em.Put.add(ps), m, hps))
    case Em.Known.part{}:
      K.and.i(Wd.InitMask.has(m, h), Wd.DefInit(Em.Ptr.put(t, False{}, off, Em.Put.add(Em.I64(Em.Flag.data(), 0, Em.Flags.of(t, es, h, off, Em.Put.or(ps))))), m),
        mask_ok.has_h(m, n, t_nat, h, off, hm),
        def_init.ptr(t, False{}, off, Em.Put.add(Em.I64(Em.Flag.data(), 0, Em.Flags.of(t, es, h, off, Em.Put.or(ps)))), m,
          def_init.flags_of(t, es, h, off, n, t_nat, off, Em.Put.or(ps), m, hf, hn_le, hv, hm, hps)))

def def_init.stores(es: List<&2, Nt.Exp>, +off: U32, +ps: Is(), +m: Wd.InitMask, hps: {Wd.DefInit(ps, m) == True{} : Bool}) ->
  {Wd.DefInit(Em.Stores.put(es, off, ps), m) == True{} : Bool}:
  match es:
    case Nil{}: hps
    case Con{_, +rest}: def_init.stores(rest, U32.add(off, 8), Con{Em.Instr.store{off}, ps}, m, hps)

def def_init.args(es: List<&2, Nt.Exp>, +h: U32, +off: U32, +n: Nat, +t_nat: Nat, +ps: Is(), +m: Wd.InitMask,
  +hf: {N.fits(32n, 2n+t_nat) == True{} : Bool}, +hn_le: {Nat.is_le(n, t_nat) == True{} : Bool},
  +hv: {Nt.Exp.all_valid(es, n) == True{} : Bool}, +hm: MaskOk(m, n, t_nat, Em.Hp.local{h, off}),
  hps: @+m2: Wd.InitMask -> @+hm2: MaskOk(m2, n, t_nat, Em.Hp.local{h, off}) -> {Wd.DefInit(ps, m2) == True{} : Bool}) ->
  {Wd.DefInit(Em.Args.put(es, h, Em.At{U32.from_nat(t_nat), Em.Hp.local{h, off}}, ps), m) == True{} : Bool}:
  match es hv:
    case Nil{} _: hps(m, hm)
    case Con{+e, +rest} hv0:
      +hve = K.and.l(Nt.Exp.is_valid(e, n), Nt.Exp.all_valid(rest, n), hv0)
      +hvr = K.and.r(Nt.Exp.is_valid(e, n), Nt.Exp.all_valid(rest, n), hv0)
      K.and.i(Wd.InitMask.has(m, h),
        Wd.DefInit(Em.Put.wrap(Em.Exp.put(e, Em.At{U32.from_nat(t_nat), Em.Hp.local{h, off}}, Em.Args.put(rest, h, Em.At{U32.from_nat(t_nat), Em.Hp.local{h, off}}, ps))), m),
        mask_ok.has_h(m, n, t_nat, h, off, hm),
        def_init.exp(e, n, t_nat, Em.Hp.local{h, off}, Em.Args.put(rest, h, Em.At{U32.from_nat(t_nat), Em.Hp.local{h, off}}, ps), m, hf, hn_le, hve, hm,
          +m1 => +hm1 => def_init.args(rest, h, off, n, t_nat, ps, m1, hf, hn_le, hvr, hm1, hps)))

def def_init.cell(hp: Em.Hp, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +n: Nat, +t_nat: Nat, +ps: Is(), +m: Wd.InitMask,
  +hf: {N.fits(32n, 2n+t_nat) == True{} : Bool}, +hn_le: {Nat.is_le(n, t_nat) == True{} : Bool},
  +hv: {Nt.Exp.all_valid(es, n) == True{} : Bool}, +hm: MaskOk(m, n, t_nat, hp),
  hps: @+m2: Wd.InitMask -> @+hm2: MaskOk(m2, n, t_nat, hp) -> {Wd.DefInit(ps, m2) == True{} : Bool}) ->
  {Wd.DefInit(Em.Cell.put.of(hp, t, es, Em.At{U32.from_nat(t_nat), hp}, ps), m) == True{} : Bool}:
  match hp hm:
    case Em.Hp.global{} hm0: hps(m, hm0)
    case Em.Hp.local{+h, +off} hm0:
      +after: Is() = Em.Stores.put(es, off, Em.New.put(Em.Cell.seen(t, es), t, es, h, off, ps))
      def_init.args(es, h, off, n, t_nat, after, m, hf, hn_le, hv, hm0,
        +m1 => +hm1 => def_init.stores(es, off, Em.New.put(Em.Cell.seen(t, es), t, es, h, off, ps), m1,
          def_init.new_put(Em.Cell.seen(t, es), t, es, h, off, n, t_nat, ps, m1, hf, hn_le, hv, hm1, hps(m1, hm1))))

def def_init.hp_save.if(z: Bool, +h: U32, +off: U32, +n: Nat, +t_nat: Nat, +ps: Is(), +m: Wd.InitMask,
  +hm: MaskOk(m, n, t_nat, Em.Hp.local{h, off}),
  hps: {Wd.DefInit(ps, m) == True{} : Bool}) ->
  {Wd.DefInit(Em.Hp.save.if(z, h, off, ps), m) == True{} : Bool}:
  match z:
    case True{}: hps
    case False{}: K.and.i(Wd.InitMask.has(m, h), Wd.DefInit(Em.I64(0, off, Em.Put.add(Con{Em.Instr.reg_set{0}, ps})), m), mask_ok.has_h(m, n, t_nat, h, off, hm), hps)

def def_init.hp_save(hp: Em.Hp, +n: Nat, +t_nat: Nat, +ps: Is(), +m: Wd.InitMask,
  +hm: MaskOk(m, n, t_nat, hp), hps: {Wd.DefInit(ps, m) == True{} : Bool}) ->
  {Wd.DefInit(Em.Hp.save(hp, ps), m) == True{} : Bool}:
  match hp hm:
    case Em.Hp.global{} _: hps
    case Em.Hp.local{+h, +off} hm0: def_init.hp_save.if(U32.is_zero(off), h, off, n, t_nat, ps, m, hm0, hps)

def def_init.hp_load(hp: Em.Hp, +n: Nat, +t_nat: Nat, +ps: Is(), +m: Wd.InitMask,
  +hf: {N.fits(32n, 2n+t_nat) == True{} : Bool}, +hm: MaskOk(m, n, t_nat, hp),
  hps: @+m2: Wd.InitMask -> @+hm2: MaskOk(m2, n, t_nat, hp) -> {Wd.DefInit(ps, m2) == True{} : Bool}) ->
  {Wd.DefInit(Em.Hp.load(hp, ps), m) == True{} : Bool}:
  match hp hm:
    case Em.Hp.global{} hm0: hps(m, hm0)
    case Em.Hp.local{+h, +off} hm0: hps(Wd.InitMask.set(m, h), mask_ok.set_h(m, n, t_nat, h, off, hf, hm0))

def def_init.hp_set(hp: Em.Hp, +n: Nat, +t_nat: Nat, +ps: Is(), +m: Wd.InitMask,
  +hf: {N.fits(32n, 2n+t_nat) == True{} : Bool}, +hm: MaskOk(m, n, t_nat, hp),
  hps: @+m2: Wd.InitMask -> @+hm2: MaskOk(m2, n, t_nat, hp) -> {Wd.DefInit(ps, m2) == True{} : Bool}) ->
  {Wd.DefInit(Em.Hp.set(hp, ps), m) == True{} : Bool}:
  match hp hm:
    case Em.Hp.global{} hm0: hps(m, hm0)
    case Em.Hp.local{+h, +off} hm0: hps(Wd.InitMask.set(m, h), mask_ok.set_h(m, n, t_nat, h, off, hf, hm0))

def def_init.hp_fill.if(z: Bool, +h: U32, +off: U32, +n: Nat, +t_nat: Nat, +ps: Is(), +m: Wd.InitMask,
  +hf: {N.fits(32n, 2n+t_nat) == True{} : Bool}, +hm: MaskOk(m, n, t_nat, Em.Hp.local{h, off}),
  hps: @+m2: Wd.InitMask -> @+hm2: MaskOk(m2, n, t_nat, Em.Hp.local{h, off}) -> {Wd.DefInit(ps, m2) == True{} : Bool}) ->
  {Wd.DefInit(Em.Hp.fill.if(z, h, off, ps), m) == True{} : Bool}:
  match z:
    case True{}: hps(m, hm)
    case False{}:
      K.and.i(Wd.InitMask.has(m, h), Wd.DefInit(Em.I64(0, off, Em.Put.add(Em.Put.tee(h, Con{Em.Instr.reg_set{0}, ps}))), m),
        mask_ok.has_h(m, n, t_nat, h, off, hm),
        hps(Wd.InitMask.set(m, h), mask_ok.set_h(m, n, t_nat, h, off, hf, hm)))

def def_init.hp_fill(hp: Em.Hp, +n: Nat, +t_nat: Nat, +ps: Is(), +m: Wd.InitMask,
  +hf: {N.fits(32n, 2n+t_nat) == True{} : Bool}, +hm: MaskOk(m, n, t_nat, hp),
  hps: @+m2: Wd.InitMask -> @+hm2: MaskOk(m2, n, t_nat, hp) -> {Wd.DefInit(ps, m2) == True{} : Bool}) ->
  {Wd.DefInit(Em.Hp.fill(hp, ps), m) == True{} : Bool}:
  match hp hm:
    case Em.Hp.global{} hm0: hps(m, hm0)
    case Em.Hp.local{+h, +off} hm0: def_init.hp_fill.if(U32.is_zero(off), h, off, n, t_nat, ps, m, hf, hm0, hps)

def def_init.need(+n: Nat, +t_nat: Nat, +hp: Em.Hp, +ps: Is(), +m: Wd.InitMask,
  +hf: {N.fits(32n, 2n+t_nat) == True{} : Bool}, +hm: MaskOk(m, n, t_nat, hp),
  hps: @+m2: Wd.InitMask -> @+hm2: MaskOk(m2, n, t_nat, hp) -> {Wd.DefInit(ps, m2) == True{} : Bool}) ->
  {Wd.DefInit(Em.Need.put(U32.from_nat(t_nat), ps), m) == True{} : Bool}:
  +t = U32.from_nat(t_nat)
  +m1 = Wd.InitMask.set(m, t)
  +hm1 = mask_ok.set_t.ok(m, n, t_nat, hp, hf, hm)
  +ht1 = mask_ok.set_t.has(m, n, t_nat, hp, hm)
  def_init.get_t(t, ps, m1, ht1, hps(m1, hm1))

def def_init.call(+u: Nat, +es: List<&2, Nt.Exp>, +n: Nat, +t_nat: Nat, +hp: Em.Hp, +ps: Is(), +m: Wd.InitMask,
  +hf: {N.fits(32n, 2n+t_nat) == True{} : Bool}, +hn_le: {Nat.is_le(n, t_nat) == True{} : Bool},
  +hv: {Nt.Exp.all_valid(es, n) == True{} : Bool}, +hm: MaskOk(m, n, t_nat, hp),
  hps: @+m2: Wd.InitMask -> @+hm2: MaskOk(m2, n, t_nat, hp) -> {Wd.DefInit(ps, m2) == True{} : Bool}) ->
  {Wd.DefInit(Em.Call.put(u, es, Em.At{U32.from_nat(t_nat), hp}, ps), m) == True{} : Bool}:
  +after: Is() = Con{Em.Instr.call{U32.from_nat(u), U32.from_nat(List.length(&2, Nt.Exp, es))}, Em.Hp.load(hp, ps)}
  def_init.hp_save(hp, n, t_nat, Em.Exp.puts(es, Em.At{U32.from_nat(t_nat), hp}, after), m, hm,
    def_init.exps(es, n, t_nat, hp, after, m, hf, hn_le, hv, hm,
      +m1 => +hm1 => def_init.hp_load(hp, n, t_nat, ps, m1, hf, hm1, hps)))

def last.le_succ(+c: Nt.Ins, +n: Nat, +t_nat: Nat, h: {Nat.is_le(Lc.Last(c, 1n+n, 0n), t_nat) == True{} : Bool}) ->
  {Nat.is_lt(n, t_nat) == True{} : Bool}:
  K.le.lt(n, t_nat, K.le.trans(1n+n, Lc.Last(c, 1n+n, 0n), t_nat, Lc.last.n(c, 1n+n, 0n), h))

def nat.max.ge_l(a: Nat, b: Nat) -> {Nat.is_le(a, Nat.max(a, b)) == True{} : Bool}:
  match a b:
    case 0n _: K.le.of_zero(Nat.max(0n, b))
    case 1n++pa 0n: K.le.refl(pa)
    case 1n++pa 1n++pb: nat.max.ge_l(pa, pb)

def nat.max.mono_r(a: Nat, b: Nat, c: Nat, h: {Nat.is_le(b, c) == True{} : Bool}) ->
  {Nat.is_le(Nat.max(a, b), Nat.max(a, c)) == True{} : Bool}:
  match a b c h:
    case 0n _ _ h0: h0
    case 1n++pa 0n 0n _: K.le.refl(pa)
    case 1n++pa 0n 1n++pc _: nat.max.ge_l(pa, pc)
    case 1n++pa 1n++pb 0n h0: K.ff({Nat.is_le(Nat.max(pa, pb), pa) == True{} : Bool}, h0)
    case 1n++pa 1n++pb 1n++pc h0: nat.max.mono_r(pa, pb, pc, h0)

def last.mono(c: Nt.Ins, +n: Nat, +m1: Nat, +m2: Nat, h: {Nat.is_le(m1, m2) == True{} : Bool}) ->
  {Nat.is_le(Lc.Last(c, n, m1), Lc.Last(c, n, m2)) == True{} : Bool}:
  match c:
    case Nt.Ins.let{_, +c2}: last.mono(c2, 1n+n, m1, m2, h)
    case Nt.Ins.if{_, _, _, +h1, +k1}: last.mono(k1, n, Lc.Last(h1, n, m1), Lc.Last(h1, n, m2), last.mono(h1, n, m1, m2, h))
    case Nt.Ins.cell{_, _, +c2}: last.mono(c2, 1n+n, m1, m2, h)
    case Nt.Ins.call{_, _, +c2}: last.mono(c2, 1n+n, m1, m2, h)
    case Nt.Ins.fix{_, _, _, _, _, _, +c2}: last.mono(c2, 1n+n, m1, m2, h)
    case Nt.Ins.store{_, _, _, +c2}: last.mono(c2, n, m1, m2, h)
    case Nt.Ins.set{_, _, +c2}: last.mono(c2, n, m1, m2, h)
    case Nt.Ins.put{_, _, _, +c2}: last.mono(c2, n, m1, m2, h)
    case Nt.Ins.grow{_, +c2}: last.mono(c2, 1n+n, m1, m2, h)
    case Nt.Ins.flat_get{_, +c2}: last.mono(c2, 1n+n, m1, m2, h)
    case Nt.Ins.flat_set{_, _, +c2}: last.mono(c2, n, m1, m2, h)
    case Nt.Ins.flat_grow{_, +c2}: last.mono(c2, 1n+n, m1, m2, h)
    case Nt.Ins.jump{_, _}: nat.max.mono_r(n, m1, m2, h)
    case Nt.Ins.goto{_, _}: nat.max.mono_r(n, m1, m2, h)
    case Nt.Ins.ret{_}: nat.max.mono_r(n, m1, m2, h)
    case Nt.Ins.trap{}: nat.max.mono_r(n, m1, m2, h)

def def_init.ins.go(c: Nt.Ins, +n: Nat, +t_nat: Nat, +hp: Em.Hp, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +dp: Nat, +m: Wd.InitMask,
  +hf: {N.fits(32n, 2n+t_nat) == True{} : Bool},
  +hn_le: {Nat.is_le(n, t_nat) == True{} : Bool},
  +hlast: {Nat.is_le(Lc.Last(c, n, 0n), t_nat) == True{} : Bool},
  +hv: {Nt.Ins.is_valid(c, n, fs, ds, dp) == True{} : Bool},
  +hm: MaskOk(m, n, t_nat, hp)) ->
  {Wd.DefInit(Em.Ins.put(c, U32.from_nat(n), Em.At{U32.from_nat(t_nat), hp}), m) == True{} : Bool}:
  match c hlast hv:
    case Nt.Ins.let{+e, +c2} hl0 hv0:
      +at: Em.At = Em.At{U32.from_nat(t_nat), hp}
      +hve = K.and.l(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, dp), hv0)
      +hvc = K.and.r(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, dp), hv0)
      +hlt = last.le_succ(c2, n, t_nat, hl0)
      +ps: Is() = Em.Put.set(U32.from_nat(n), Em.Ins.put(c2, U32.inc(U32.from_nat(n)), at))
      def_init.exp(e, n, t_nat, hp, ps, m, hf, hn_le, hve, hm,
        +m1 => +hm1 =>
          %Equal.sym(U32, U32.inc(U32.from_nat(n)), U32.from_nat(1n+n), u32.inc.from_nat(n)) : {Wd.DefInit(Em.Ins.put(c2, _, at), Wd.InitMask.set(m1, U32.from_nat(n))) == True{} : Bool}
          def_init.ins.go(c2, 1n+n, t_nat, hp, fs, ds, dp, Wd.InitMask.set(m1, U32.from_nat(n)), hf, K.lt.le(n, t_nat, hlt), hl0, hvc, mask_ok.set_n(m1, n, t_nat, hp, hlt, hm1)))
    case Nt.Ins.if{+o, +x, +y, +h1, +m1_i} hl0 hv0:
      +at: Em.At = Em.At{U32.from_nat(t_nat), hp}
      +vo = Nt.Test.is_valid(o)
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +vh = Nt.Ins.is_valid(h1, n, fs, ds, dp)
      +vm = Nt.Ins.is_valid(m1_i, n, fs, ds, dp)
      +v1 = K.and.l(vo && vx && vy && vh, vm, hv0)
      +v2 = K.and.l(vo && vx && vy, vh, v1)
      +v3 = K.and.l(vo && vx, vy, v2)
      +hvx = K.and.r(vo, vx, v3)
      +hvy = K.and.r(vo && vx, vy, v2)
      +hvh = K.and.r(vo && vx && vy, vh, v1)
      +hvm = K.and.r(vo && vx && vy && vh, vm, hv0)
      +hlh = K.le.trans(Lc.Last(h1, n, 0n), Lc.Last(m1_i, n, Lc.Last(h1, n, 0n)), t_nat, Lc.last.m(m1_i, n, Lc.Last(h1, n, 0n)), hl0)
      +hlm = K.le.trans(Lc.Last(m1_i, n, 0n), Lc.Last(m1_i, n, Lc.Last(h1, n, 0n)), t_nat, last.mono(m1_i, n, 0n, Lc.Last(h1, n, 0n), K.le.of_zero(Lc.Last(h1, n, 0n))), hl0)
      +pif: Is() = Em.Put.if(Em.Ins.put(h1, U32.from_nat(n), at), Em.Ins.put(m1_i, U32.from_nat(n), at), Nil{})
      def_init.test(o, x, y, n, t_nat, hp, pif, m, hf, hn_le, hvx, hvy, hm,
        +m2 => +hm2 => K.and.i(Wd.DefInit(Em.Ins.put(h1, U32.from_nat(n), at), m2),
          Bool.and(Wd.DefInit(Em.Ins.put(m1_i, U32.from_nat(n), at), m2), True{}),
          def_init.ins.go(h1, n, t_nat, hp, fs, ds, dp, m2, hf, hn_le, hlh, hvh, hm2),
          K.and.i(Wd.DefInit(Em.Ins.put(m1_i, U32.from_nat(n), at), m2), True{},
            def_init.ins.go(m1_i, n, t_nat, hp, fs, ds, dp, m2, hf, hn_le, hlm, hvm, hm2), {==})))
    case Nt.Ins.cell{+t, +es, +c2} hl0 hv0:
      +hves = K.and.l(Nt.Exp.all_valid(es, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, dp), hv0)
      +hvc = K.and.r(Nt.Exp.all_valid(es, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, dp), hv0)
      +hlt = last.le_succ(c2, n, t_nat, hl0)
      +hp2 = Em.Hp.past(hp, List.length(&2, Nt.Exp, es))
      +ps: Is() = Em.Put.set(U32.from_nat(n), Em.Ins.put(c2, U32.inc(U32.from_nat(n)), Em.At{U32.from_nat(t_nat), hp2}))
      def_init.cell(hp, t, es, n, t_nat, ps, m, hf, hn_le, hves, hm,
        +m1 => +hm1 =>
          %Equal.sym(U32, U32.inc(U32.from_nat(n)), U32.from_nat(1n+n), u32.inc.from_nat(n)) : {Wd.DefInit(Em.Ins.put(c2, _, Em.At{U32.from_nat(t_nat), hp2}), Wd.InitMask.set(m1, U32.from_nat(n))) == True{} : Bool}
          def_init.ins.go(c2, 1n+n, t_nat, hp2, fs, ds, dp, Wd.InitMask.set(m1, U32.from_nat(n)), hf, K.lt.le(n, t_nat, hlt), hl0, hvc,
            mask_ok.hp_past(Wd.InitMask.set(m1, U32.from_nat(n)), 1n+n, t_nat, hp, List.length(&2, Nt.Exp, es), mask_ok.set_n(m1, n, t_nat, hp, hlt, hm1))))
    case Nt.Ins.call{+u, +es, +c2} hl0 hv0:
      +ves = Nt.Exp.all_valid(es, n)
      +vcal = Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, dp)
      +vc2 = Nt.Ins.is_valid(c2, 1n+n, fs, ds, dp)
      +hves = K.and.l(ves, vcal, K.and.l(ves && vcal, vc2, hv0))
      +hvc = K.and.r(ves && vcal, vc2, hv0)
      +hlt = last.le_succ(c2, n, t_nat, hl0)
      +hp2 = Em.Hp.whole(hp)
      +ps: Is() = Em.Put.set(U32.from_nat(n), Em.Ins.put(c2, U32.inc(U32.from_nat(n)), Em.At{U32.from_nat(t_nat), hp2}))
      def_init.call(u, es, n, t_nat, hp, ps, m, hf, hn_le, hves, hm,
        +m1 => +hm1 =>
          %Equal.sym(U32, U32.inc(U32.from_nat(n)), U32.from_nat(1n+n), u32.inc.from_nat(n)) : {Wd.DefInit(Em.Ins.put(c2, _, Em.At{U32.from_nat(t_nat), hp2}), Wd.InitMask.set(m1, U32.from_nat(n))) == True{} : Bool}
          def_init.ins.go(c2, 1n+n, t_nat, hp2, fs, ds, dp, Wd.InitMask.set(m1, U32.from_nat(n)), hf, K.lt.le(n, t_nat, hlt), hl0, hvc,
            mask_ok.hp_whole(Wd.InitMask.set(m1, U32.from_nat(n)), 1n+n, t_nat, hp, mask_ok.set_n(m1, n, t_nat, hp, hlt, hm1))))
    case Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +c2} hl0 hv0:
      +at: Em.At = Em.At{U32.from_nat(t_nat), hp}
      +vo = Nt.Test.is_valid(o)
      +vx = Nt.Exp.is_valid(x, n)
      +vy = Nt.Exp.is_valid(y, n)
      +va = Nt.Exp.is_valid(a, n)
      +ves = Nt.Exp.all_valid(es, n)
      +vcal = Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, dp)
      +vc2 = Nt.Ins.is_valid(c2, 1n+n, fs, ds, dp)
      +v1 = K.and.l(vo && vx && vy && va && ves && vcal, vc2, hv0)
      +v2 = K.and.l(vo && vx && vy && va && ves, vcal, v1)
      +v3 = K.and.l(vo && vx && vy && va, ves, v2)
      +v4 = K.and.l(vo && vx && vy, va, v3)
      +v5 = K.and.l(vo && vx, vy, v4)
      +hvx = K.and.r(vo, vx, v5)
      +hvy = K.and.r(vo && vx, vy, v4)
      +hva = K.and.r(vo && vx && vy, va, v3)
      +hves = K.and.r(vo && vx && vy && va, ves, v2)
      +hvc = K.and.r(vo && vx && vy && va && ves && vcal, vc2, hv0)
      +hlt = last.le_succ(c2, n, t_nat, hl0)
      +hp2 = Em.Hp.whole(hp)
      +ba: Is() = Em.Exp.put(a, at, Em.Hp.fill(hp, Nil{}))
      +bb: Is() = Em.Call.put(u, es, at, Em.Need.put(U32.from_nat(t_nat), Nil{}))
      +rest: Is() = Em.Put.set(U32.from_nat(n), Em.Ins.put(c2, U32.inc(U32.from_nat(n)), Em.At{U32.from_nat(t_nat), hp2}))
      def_init.test(o, x, y, n, t_nat, hp, Em.Put.if(ba, bb, rest), m, hf, hn_le, hvx, hvy, hm,
        +m2 => +hm2 => K.and.i(Wd.DefInit(ba, m2), Bool.and(Wd.DefInit(bb, m2), Wd.DefInit(rest, m2)),
          def_init.exp(a, n, t_nat, hp, Em.Hp.fill(hp, Nil{}), m2, hf, hn_le, hva, hm2,
            +m3 => +hm3 => def_init.hp_fill(hp, n, t_nat, Nil{}, m3, hf, hm3, +_ => +_ => {==})),
          K.and.i(Wd.DefInit(bb, m2), Wd.DefInit(rest, m2),
            def_init.call(u, es, n, t_nat, hp, Em.Need.put(U32.from_nat(t_nat), Nil{}), m2, hf, hn_le, hves, hm2,
              +m3 => +hm3 => def_init.need(n, t_nat, hp, Nil{}, m3, hf, hm3, +_ => +_ => {==})),
            (%Equal.sym(U32, U32.inc(U32.from_nat(n)), U32.from_nat(1n+n), u32.inc.from_nat(n)) : {Wd.DefInit(Em.Ins.put(c2, _, Em.At{U32.from_nat(t_nat), hp2}), Wd.InitMask.set(m2, U32.from_nat(n))) == True{} : Bool};
             def_init.ins.go(c2, 1n+n, t_nat, hp2, fs, ds, dp, Wd.InitMask.set(m2, U32.from_nat(n)), hf, K.lt.le(n, t_nat, hlt), hl0, hvc,
               mask_ok.hp_whole(Wd.InitMask.set(m2, U32.from_nat(n)), 1n+n, t_nat, hp, mask_ok.set_n(m2, n, t_nat, hp, hlt, hm2)))))))
    case Nt.Ins.store{+a, +i, +e, +c2} hl0 hv0:
      +at: Em.At = Em.At{U32.from_nat(t_nat), hp}
      +va = Nt.Exp.is_valid(a, n)
      +ve = Nt.Exp.is_valid(e, n)
      +vc = Nt.Ins.is_valid(c2, n, fs, ds, dp)
      +v1 = K.and.l(va && ve, vc, hv0)
      +hva = K.and.l(va, ve, v1)
      +hve = K.and.r(va, ve, v1)
      +hvc = K.and.r(va && ve, vc, hv0)
      +after: Is() = Con{Em.Instr.store{Em.Eight(i)}, Em.Ins.put(c2, U32.from_nat(n), at)}
      def_init.exp(a, n, t_nat, hp, Em.Put.wrap(Em.Exp.put(e, at, after)), m, hf, hn_le, hva, hm,
        +m1 => +hm1 => def_init.exp(e, n, t_nat, hp, after, m1, hf, hn_le, hve, hm1,
          +m2 => +hm2 => def_init.ins.go(c2, n, t_nat, hp, fs, ds, dp, m2, hf, hn_le, hl0, hvc, hm2)))
    case Nt.Ins.set{0n, +e, +c2} hl0 hv0:
      +ve = Nt.Exp.is_valid(e, n)
      +vc = Nt.Ins.is_valid(c2, n, fs, ds, dp)
      +v1 = K.and.l(Nat.is_lt(0n, 8n) && ve, vc, hv0)
      +hve = K.and.r(Nat.is_lt(0n, 8n), ve, v1)
      +hvc = K.and.r(Nat.is_lt(0n, 8n) && ve, vc, hv0)
      +hp2 = Em.Hp.whole(hp)
      def_init.exp(e, n, t_nat, hp, Em.Hp.set(hp, Em.Ins.put(c2, U32.from_nat(n), Em.At{U32.from_nat(t_nat), hp2})), m, hf, hn_le, hve, hm,
        +m1 => +hm1 => def_init.hp_set(hp, n, t_nat, Em.Ins.put(c2, U32.from_nat(n), Em.At{U32.from_nat(t_nat), hp2}), m1, hf, hm1,
          +m2 => +hm2 => def_init.ins.go(c2, n, t_nat, hp2, fs, ds, dp, m2, hf, hn_le, hl0, hvc, mask_ok.hp_whole(m2, n, t_nat, hp, hm2))))
    case Nt.Ins.set{1n++p, +e, +c2} hl0 hv0:
      +at: Em.At = Em.At{U32.from_nat(t_nat), hp}
      +ve = Nt.Exp.is_valid(e, n)
      +vc = Nt.Ins.is_valid(c2, n, fs, ds, dp)
      +v1 = K.and.l(Nat.is_lt(1n+p, 8n) && ve, vc, hv0)
      +hve = K.and.r(Nat.is_lt(1n+p, 8n), ve, v1)
      +hvc = K.and.r(Nat.is_lt(1n+p, 8n) && ve, vc, hv0)
      def_init.exp(e, n, t_nat, hp, Con{Em.Instr.reg_set{U32.from_nat(1n+p)}, Em.Ins.put(c2, U32.from_nat(n), at)}, m, hf, hn_le, hve, hm,
        +m1 => +hm1 => def_init.ins.go(c2, n, t_nat, hp, fs, ds, dp, m1, hf, hn_le, hl0, hvc, hm1))
    case Nt.Ins.put{+a, +x, +e, +c2} hl0 hv0:
      +at: Em.At = Em.At{U32.from_nat(t_nat), hp}
      +va = Nt.Exp.is_valid(a, n)
      +vx = Nt.Exp.is_valid(x, n)
      +ve = Nt.Exp.is_valid(e, n)
      +vc = Nt.Ins.is_valid(c2, n, fs, ds, dp)
      +v1 = K.and.l(va && vx && ve, vc, hv0)
      +v2 = K.and.l(va && vx, ve, v1)
      +hva = K.and.l(va, vx, v2)
      +hvx = K.and.r(va, vx, v2)
      +hve = K.and.r(va && vx, ve, v1)
      +hvc = K.and.r(va && vx && ve, vc, hv0)
      +after: Is() = Con{Em.Instr.store8{}, Em.Ins.put(c2, U32.from_nat(n), at)}
      def_init.exp(a, n, t_nat, hp, Em.Exp.put(x, at, Em.Put.add(Em.Put.wrap(Em.Exp.put(e, at, after)))), m, hf, hn_le, hva, hm,
        +m1 => +hm1 => def_init.exp(x, n, t_nat, hp, Em.Put.add(Em.Put.wrap(Em.Exp.put(e, at, after))), m1, hf, hn_le, hvx, hm1,
          +m2 => +hm2 => def_init.exp(e, n, t_nat, hp, after, m2, hf, hn_le, hve, hm2,
            +m3 => +hm3 => def_init.ins.go(c2, n, t_nat, hp, fs, ds, dp, m3, hf, hn_le, hl0, hvc, hm3))))
    case Nt.Ins.grow{+e, +c2} hl0 hv0:
      +at: Em.At = Em.At{U32.from_nat(t_nat), hp}
      +hve = K.and.l(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, dp), hv0)
      +hvc = K.and.r(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, dp), hv0)
      +hlt = last.le_succ(c2, n, t_nat, hl0)
      +ps: Is() = Em.Put.wrap(Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(n), Em.Ins.put(c2, U32.inc(U32.from_nat(n)), at)))})
      def_init.exp(e, n, t_nat, hp, ps, m, hf, hn_le, hve, hm,
        +m1 => +hm1 =>
          %Equal.sym(U32, U32.inc(U32.from_nat(n)), U32.from_nat(1n+n), u32.inc.from_nat(n)) : {Wd.DefInit(Em.Ins.put(c2, _, at), Wd.InitMask.set(m1, U32.from_nat(n))) == True{} : Bool}
          def_init.ins.go(c2, 1n+n, t_nat, hp, fs, ds, dp, Wd.InitMask.set(m1, U32.from_nat(n)), hf, K.lt.le(n, t_nat, hlt), hl0, hvc, mask_ok.set_n(m1, n, t_nat, hp, hlt, hm1)))
    case Nt.Ins.flat_get{+e, +c2} hl0 hv0:
      +at: Em.At = Em.At{U32.from_nat(t_nat), hp}
      +hve = K.and.l(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, dp), hv0)
      +hvc = K.and.r(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, dp), hv0)
      +hlt = last.le_succ(c2, n, t_nat, hl0)
      +ps: Is() = Em.Put.wrap(Con{Em.Instr.flat_load{}, Em.Put.set(U32.from_nat(n), Em.Ins.put(c2, U32.inc(U32.from_nat(n)), at))})
      def_init.exp(e, n, t_nat, hp, ps, m, hf, hn_le, hve, hm,
        +m1 => +hm1 =>
          %Equal.sym(U32, U32.inc(U32.from_nat(n)), U32.from_nat(1n+n), u32.inc.from_nat(n)) : {Wd.DefInit(Em.Ins.put(c2, _, at), Wd.InitMask.set(m1, U32.from_nat(n))) == True{} : Bool}
          def_init.ins.go(c2, 1n+n, t_nat, hp, fs, ds, dp, Wd.InitMask.set(m1, U32.from_nat(n)), hf, K.lt.le(n, t_nat, hlt), hl0, hvc, mask_ok.set_n(m1, n, t_nat, hp, hlt, hm1)))
    case Nt.Ins.flat_set{+a, +e, +c2} hl0 hv0:
      +at: Em.At = Em.At{U32.from_nat(t_nat), hp}
      +va = Nt.Exp.is_valid(a, n)
      +ve = Nt.Exp.is_valid(e, n)
      +vc = Nt.Ins.is_valid(c2, n, fs, ds, dp)
      +v1 = K.and.l(va && ve, vc, hv0)
      +hva = K.and.l(va, ve, v1)
      +hve = K.and.r(va, ve, v1)
      +hvc = K.and.r(va && ve, vc, hv0)
      +after: Is() = Con{Em.Instr.flat_store{}, Em.Ins.put(c2, U32.from_nat(n), at)}
      def_init.exp(a, n, t_nat, hp, Em.Put.wrap(Em.Exp.put(e, at, after)), m, hf, hn_le, hva, hm,
        +m1 => +hm1 => def_init.exp(e, n, t_nat, hp, after, m1, hf, hn_le, hve, hm1,
          +m2 => +hm2 => def_init.ins.go(c2, n, t_nat, hp, fs, ds, dp, m2, hf, hn_le, hl0, hvc, hm2)))
    case Nt.Ins.flat_grow{+e, +c2} hl0 hv0:
      +at: Em.At = Em.At{U32.from_nat(t_nat), hp}
      +hve = K.and.l(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, dp), hv0)
      +hvc = K.and.r(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, dp), hv0)
      +hlt = last.le_succ(c2, n, t_nat, hl0)
      +ps: Is() = Em.Put.wrap(Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(n), Em.Ins.put(c2, U32.inc(U32.from_nat(n)), at)))})
      def_init.exp(e, n, t_nat, hp, ps, m, hf, hn_le, hve, hm,
        +m1 => +hm1 =>
          %Equal.sym(U32, U32.inc(U32.from_nat(n)), U32.from_nat(1n+n), u32.inc.from_nat(n)) : {Wd.DefInit(Em.Ins.put(c2, _, at), Wd.InitMask.set(m1, U32.from_nat(n))) == True{} : Bool}
          def_init.ins.go(c2, 1n+n, t_nat, hp, fs, ds, dp, Wd.InitMask.set(m1, U32.from_nat(n)), hf, K.lt.le(n, t_nat, hlt), hl0, hvc, mask_ok.set_n(m1, n, t_nat, hp, hlt, hm1)))
    case Nt.Ins.jump{+f, +es} _ hv0:
      +at: Em.At = Em.At{U32.from_nat(t_nat), hp}
      +ves = Nt.Exp.all_valid(es, n)
      +vin = Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es))
      +hves = K.and.l(ves, vin, K.and.l(ves && vin, Nat.is_le(Nt.Fn.depth(f, ds), dp), hv0))
      +after: Is() = Con{Em.Instr.jump{f, U32.from_nat(List.length(&2, Nt.Exp, es))}, Nil{}}
      def_init.hp_save(hp, n, t_nat, Em.Exp.puts(es, at, after), m, hm,
        def_init.exps(es, n, t_nat, hp, after, m, hf, hn_le, hves, hm, +_ => +_ => {==}))
    case Nt.Ins.goto{+e, +es} _ hv0:
      +at: Em.At = Em.At{U32.from_nat(t_nat), hp}
      +ve = Nt.Exp.is_valid(e, n)
      +ves = Nt.Exp.all_valid(es, n)
      +vtk = Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es))
      +v1 = K.and.l(ve && ves && vtk, Nat.is_le(Nt.Call.limit(), dp), hv0)
      +v2 = K.and.l(ve && ves, vtk, v1)
      +hve = K.and.l(ve, ves, v2)
      +hves = K.and.r(ve, ves, v2)
      +after: Is() = Em.Exp.put(e, at, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}))
      def_init.hp_save(hp, n, t_nat, Em.Exp.puts(es, at, after), m, hm,
        def_init.exps(es, n, t_nat, hp, after, m, hf, hn_le, hves, hm,
          +m1 => +hm1 => def_init.exp(e, n, t_nat, hp, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(List.length(&2, Nt.Exp, es))}, Nil{}}), m1, hf, hn_le, hve, hm1, +_ => +_ => {==})))
    case Nt.Ins.ret{+e} _ hv0:
      +at: Em.At = Em.At{U32.from_nat(t_nat), hp}
      def_init.hp_save(hp, n, t_nat, Em.Exp.put(e, at, Nil{}), m, hm,
        def_init.exp(e, n, t_nat, hp, Nil{}, m, hf, hn_le, hv0, hm, +_ => +_ => {==}))
    case Nt.Ins.trap{} _ _: {==}

def def_init.ins(+c: Nt.Ins, +n: Nat, +t_nat: Nat, +hp: Em.Hp, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +dp: Nat, +m: Wd.InitMask,
  +hf: {N.fits(32n, 2n+t_nat) == True{} : Bool},
  +hlast: {Nat.is_le(Lc.Last(c, n, 0n), t_nat) == True{} : Bool},
  +hv: {Nt.Ins.is_valid(c, n, fs, ds, dp) == True{} : Bool},
  +hm: MaskOk(m, n, t_nat, hp)) ->
  {Wd.DefInit(Em.Ins.put(c, U32.from_nat(n), Em.At{U32.from_nat(t_nat), hp}), m) == True{} : Bool}:
  def_init.ins.go(c, n, t_nat, hp, fs, ds, dp, m, hf, K.le.trans(n, Lc.Last(c, n, 0n), t_nat, Lc.last.n(c, n, 0n), hlast), hlast, hv, hm)

def def_init.fun_body(cells: Bool, +c: Nt.Ins, +n: Nat, +m_nat: Nat, +ty: U32, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +dp: Nat,
  +hf: {N.fits(32n, 2n+m_nat) == True{} : Bool},
  +hlast: {Lc.Last(c, n, 0n) == m_nat : Nat},
  +hv: {Nt.Ins.is_valid(c, n, fs, ds, dp) == True{} : Bool}) ->
  {Wd.DefInit(Wd.Body.xs(Em.Fun.body(Em.Seen{U32.from_nat(m_nat), cells}, ty, U32.from_nat(n), c)),
              Wd.InitMask{U32.from_nat(n), U32.from_nat(m_nat), False{}, False{}}) == True{} : Bool}:
  match cells:
    case False{}:
      +hlast_le: {Nat.is_le(Lc.Last(c, n, 0n), m_nat) == True{} : Bool} = (%Equal.sym(Nat, Lc.Last(c, n, 0n), m_nat, hlast) : {Nat.is_le(_, m_nat) == True{} : Bool}; K.le.refl(m_nat))
      def_init.ins(c, n, m_nat, Em.Hp.global{}, fs, ds, dp, Wd.InitMask{U32.from_nat(n), U32.from_nat(m_nat), False{}, False{}}, hf, hlast_le, hv,
        ({==}, (Op.u32.le.refl(U32.from_nat(n)), (pick.mk(Nat.is_lt(n, m_nat), {U32.from_nat(n) == U32.from_nat(n) : U32}, +_ => {==}), Unit{}))))
    case True{}:
      +hlast_le: {Nat.is_le(Lc.Last(c, n, 0n), m_nat) == True{} : Bool} = (%Equal.sym(Nat, Lc.Last(c, n, 0n), m_nat, hlast) : {Nat.is_le(_, m_nat) == True{} : Bool}; K.le.refl(m_nat))
      +mt = U32.from_nat(m_nat)
      +h = U32.inc(mt)
      +m0: Wd.InitMask = Wd.InitMask{U32.from_nat(n), mt, False{}, False{}}
      +m1 = Wd.InitMask.set(m0, h)
      +hh_lt = K.p2.snd({U32.is_lt(mt, 4294967295) == True{} : Bool}, {U32.is_lt(h, 4294967295) == True{} : Bool}, fits32_add2.lt_max(m_nat, hf))
      +hft1: {N.fits(32n, 1n+m_nat) == True{} : Bool} = N.fits.pred(32n, 1n+m_nat, hf)
      +hm1: MaskOk(m1, n, m_nat, Em.Hp.local{h, 0}) =
        ({==},
        (mask_ok.set_t.pick(U32.is_eq(h, U32.from_nat(n)), U32.from_nat(n), h, U32.from_nat(n), {==}, Op.u32.le.refl(U32.from_nat(n)), hh_lt),
        (pick.mk(Nat.is_lt(n, m_nat), {Bool.pick(U32, U32.is_eq(h, U32.from_nat(n)), U32.inc(U32.from_nat(n)), U32.from_nat(n)) == U32.from_nat(n) : U32}, +hlt_nm =>
          +hlt_n1: {Nat.is_lt(n, 1n+m_nat) == True{} : Bool} = K.lt.succ(n, m_nat, hlt_nm)
          +hlt_uh: {U32.is_lt(U32.from_nat(n), h) == True{} : Bool} =
            (%Equal.sym(U32, h, U32.from_nat(1n+m_nat), u32.inc.from_nat(m_nat)) : {U32.is_lt(U32.from_nat(n), _) == True{} : Bool};
             nat.lt.to_u32_lt(n, 1n+m_nat, hft1, hlt_n1))
          +hne: {U32.is_eq(h, U32.from_nat(n)) == False{} : Bool} = u32.eq.false_of_lt(U32.from_nat(n), h, hlt_uh)
          %Equal.sym(Bool, U32.is_eq(h, U32.from_nat(n)), False{}, hne) : {Bool.pick(U32, _, U32.inc(U32.from_nat(n)), U32.from_nat(n)) == U32.from_nat(n) : U32}
          {==}),
         ({==}, Op.u32.eq.refl(h)))))
      def_init.ins(c, n, m_nat, Em.Hp.local{h, 0}, fs, ds, dp, m1, hf, hlast_le, hv, hm1)

# ---------------------------------------------------------------------------
# 4. CallArityOk for Em.Fun.put(d)
# ---------------------------------------------------------------------------

def call_arity.wd(w: Nt.Wd, +ps: Is(), +n: Nu.Nums, +cn: V.Cn, +hm: Nu.Made(n),
  hps: {Wd.CallArityOk(ps, n, cn) == True{} : Bool}) -> {Wd.CallArityOk(Em.Wd.put(w, ps), n, cn) == True{} : Bool}:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _}: hps
    case Nt.Wd.ptr{Nt.Cell.pair{_}, _, _}: hps
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _}: hps
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _}: hps
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _}: hps
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _}: hps
    case Nt.Wd.ctor{_}: hps
    case Nt.Wd.odd{_}: hps
    case Nt.Wd.lab{+k}: K.and.i(Fx.is_cut(Nu.Lab(n, k)), Wd.CallArityOk(ps, n, cn), num_lab.is_cut(n, k, hm), hps)
    case Nt.Wd.rfl{}: hps
    case Nt.Wd.opq{}: hps
    case Nt.Wd.nil{}: hps
    case Nt.Wd.nat{_}: hps
    case Nt.Wd.word{_, _}: hps
    case Nt.Wd.u32{_}: hps
    case Nt.Wd.fun{Nt.Fn.def{+s, +k, +u}}: K.and.i(Fx.is_cut(Nu.Fun(n, s, k, u)), Wd.CallArityOk(ps, n, cn), num_fn.is_cut(n, s, k, u, hm), hps)
    case Nt.Wd.fun{Nt.Fn.rt{_}}: hps
    case Nt.Wd.exp{Nt.Fn.def{+s, +k, +u}}: K.and.i(Fx.is_cut(Nu.Fun(n, s, k, u)), Wd.CallArityOk(ps, n, cn), num_fn.is_cut(n, s, k, u, hm), hps)
    case Nt.Wd.exp{Nt.Fn.rt{_}}: hps
    case Nt.Wd.none{}: hps
    case Nt.Wd.hdr{_, Nt.Fn.def{+s, +k, +u}}: K.and.i(Fx.is_cut(Nu.Fun(n, s, k, u)), Wd.CallArityOk(ps, n, cn), num_fn.is_cut(n, s, k, u, hm), hps)
    case Nt.Wd.hdr{_, Nt.Fn.rt{_}}: hps
    case Nt.Wd.fwd{_}: hps
    case Nt.Wd.adr{_}: hps
    case Nt.Wd.num{_}: hps
    case Nt.Wd.slot{_, _}: hps
    case Nt.Wd.raw{_}: hps
    case Nt.Wd.arr{_, _, _}: hps
    case Nt.Wd.flat{_, _}: hps

def call_arity.ptr(t: Nt.Cell, +d: Bool, +a: U32, +ps: Is(), +n: Nu.Nums, +cn: V.Cn, hps: {Wd.CallArityOk(ps, n, cn) == True{} : Bool}) ->
  {Wd.CallArityOk(Em.Ptr.put(t, d, a, ps), n, cn) == True{} : Bool}:
  match t:
    case Nt.Cell.ctor{_, _}: hps
    case Nt.Cell.pair{_}: hps
    case Nt.Cell.con{}: hps
    case Nt.Cell.fun{}: hps
    case Nt.Cell.exp{}: hps
    case Nt.Cell.frame{}: hps

def call_arity.put_more(z: Bool, +off: U32, +ps: Is(), +n: Nu.Nums, +cn: V.Cn, hps: {Wd.CallArityOk(ps, n, cn) == True{} : Bool}) ->
  {Wd.CallArityOk(Em.Put.more.if(z, off, ps), n, cn) == True{} : Bool}:
  match z:
    case True{}: hps
    case False{}: hps

def call_arity.shift_by(ok: Bool, +o: Em.Opcode, +sh: U32, +ps: Is(), +n: Nu.Nums, +cn: V.Cn, hps: {Wd.CallArityOk(ps, n, cn) == True{} : Bool}) ->
  {Wd.CallArityOk(Em.Shift.by(ok, o, sh, ps), n, cn) == True{} : Bool}:
  match ok:
    case True{}: hps
    case False{}: hps

def call_arity.is_count.if(lt: Bool, +p: Nat, +ps: Is(), +n: Nu.Nums, +cn: V.Cn, hps: {Wd.CallArityOk(ps, n, cn) == True{} : Bool}) ->
  {Wd.CallArityOk(Em.Is.count.if(lt, p, ps), n, cn) == True{} : Bool}:
  match lt:
    case True{}: hps
    case False{}: hps

def call_arity.is_count(k: Nat, +ps: Is(), +n: Nu.Nums, +cn: V.Cn, hps: {Wd.CallArityOk(ps, n, cn) == True{} : Bool}) ->
  {Wd.CallArityOk(Em.Is.count(k, ps), n, cn) == True{} : Bool}:
  match k:
    case 0n: hps
    case 1n++p: call_arity.is_count.if(Nat.is_lt(p, 15n), 1n+p, ps, n, cn, hps)

def call_arity.is_cell.if(lt: Bool, +p: Nat, +nm: Bs(), +ps: Is(), +n: Nu.Nums, +cn: V.Cn, hps: {Wd.CallArityOk(ps, n, cn) == True{} : Bool}) ->
  {Wd.CallArityOk(Em.Is.cell.if(lt, p, nm, ps), n, cn) == True{} : Bool}:
  match lt:
    case True{}: hps
    case False{}: hps

def call_arity.is_cell(k: Nat, +nm: Bs(), +ps: Is(), +n: Nu.Nums, +cn: V.Cn, hps: {Wd.CallArityOk(ps, n, cn) == True{} : Bool}) ->
  {Wd.CallArityOk(Em.Is.cell(k, nm, ps), n, cn) == True{} : Bool}:
  match k:
    case 0n: hps
    case 1n++p: call_arity.is_cell.if(Nat.is_lt(p, 15n), 1n+p, nm, ps, n, cn, hps)

def call_arity.is_ctor(sp: Nt.Special, +k: Bs(), +t: U32, +ps: Is(), +n: Nu.Nums, +cn: V.Cn, hps: {Wd.CallArityOk(ps, n, cn) == True{} : Bool}) ->
  {Wd.CallArityOk(Em.Is.ctor(sp, k, t, ps), n, cn) == True{} : Bool}:
  match sp:
    case Nt.Special.zero{}: hps
    case Nt.Special.succ{}: hps
    case Nt.Special.wnil{}: hps
    case Nt.Special.wcon{}: hps
    case Nt.Special.u32{}: hps
    case Nt.Special.none{}: hps

def call_arity.is_fields.if(same: Bool, +k: Nat, +t: U32, +ps: Is(), +n: Nu.Nums, +cn: V.Cn, hps: {Wd.CallArityOk(ps, n, cn) == True{} : Bool}) ->
  {Wd.CallArityOk(Em.Is.fields.if(same, k, t, ps), n, cn) == True{} : Bool}:
  match same:
    case True{}: call_arity.is_count(k, Em.Put.either(ps), n, cn, hps)
    case False{}: call_arity.is_count(k, Em.Put.both(ps), n, cn, hps)

def call_arity.is_fields(sp: Nt.Special, +k: Nat, +t: U32, +ps: Is(), +n: Nu.Nums, +cn: V.Cn, hps: {Wd.CallArityOk(ps, n, cn) == True{} : Bool}) ->
  {Wd.CallArityOk(Em.Is.fields(sp, k, t, ps), n, cn) == True{} : Bool}:
  match sp:
    case Nt.Special.none{}: call_arity.is_count(k, ps, n, cn, hps)
    case Nt.Special.zero{}: call_arity.is_fields.if(Nat.is_eq(Em.Special.count(Nt.Special.zero{}), k), k, t, ps, n, cn, hps)
    case Nt.Special.succ{}: call_arity.is_fields.if(Nat.is_eq(Em.Special.count(Nt.Special.succ{}), k), k, t, ps, n, cn, hps)
    case Nt.Special.wnil{}: call_arity.is_fields.if(Nat.is_eq(Em.Special.count(Nt.Special.wnil{}), k), k, t, ps, n, cn, hps)
    case Nt.Special.wcon{}: call_arity.is_fields.if(Nat.is_eq(Em.Special.count(Nt.Special.wcon{}), k), k, t, ps, n, cn, hps)
    case Nt.Special.u32{}: call_arity.is_fields.if(Nat.is_eq(Em.Special.count(Nt.Special.u32{}), k), k, t, ps, n, cn, hps)

def call_arity.is_exact.if(same: Bool, +s0: Nt.Special, +nm: Bs(), +k: Nat, +t: U32, +ps: Is(), +n: Nu.Nums, +cn: V.Cn, hps: {Wd.CallArityOk(ps, n, cn) == True{} : Bool}) ->
  {Wd.CallArityOk(Em.Is.exact.if(same, s0, nm, k, t, ps), n, cn) == True{} : Bool}:
  match same:
    case True{}:
      call_arity.is_ctor(s0, nm, t, Em.Put.get(t, Em.Is.packed(Em.Put.get(t, Em.Is.cell(k, nm, Em.Put.either(Em.Put.both(ps)))))), n, cn,
        call_arity.is_cell(k, nm, Em.Put.either(Em.Put.both(ps)), n, cn, hps))
    case False{}: call_arity.is_cell(k, nm, ps, n, cn, hps)

def call_arity.is_exact(sp: Nt.Special, +nm: Bs(), +k: Nat, +t: U32, +ps: Is(), +n: Nu.Nums, +cn: V.Cn, hps: {Wd.CallArityOk(ps, n, cn) == True{} : Bool}) ->
  {Wd.CallArityOk(Em.Is.exact(sp, nm, k, t, ps), n, cn) == True{} : Bool}:
  match sp:
    case Nt.Special.none{}: call_arity.is_cell(k, nm, ps, n, cn, hps)
    case Nt.Special.zero{}: call_arity.is_exact.if(Nat.is_eq(Em.Special.count(Nt.Special.zero{}), k), Nt.Special.zero{}, nm, k, t, ps, n, cn, hps)
    case Nt.Special.succ{}: call_arity.is_exact.if(Nat.is_eq(Em.Special.count(Nt.Special.succ{}), k), Nt.Special.succ{}, nm, k, t, ps, n, cn, hps)
    case Nt.Special.wnil{}: call_arity.is_exact.if(Nat.is_eq(Em.Special.count(Nt.Special.wnil{}), k), Nt.Special.wnil{}, nm, k, t, ps, n, cn, hps)
    case Nt.Special.wcon{}: call_arity.is_exact.if(Nat.is_eq(Em.Special.count(Nt.Special.wcon{}), k), Nt.Special.wcon{}, nm, k, t, ps, n, cn, hps)
    case Nt.Special.u32{}: call_arity.is_exact.if(Nat.is_eq(Em.Special.count(Nt.Special.u32{}), k), Nt.Special.u32{}, nm, k, t, ps, n, cn, hps)

def call_arity.special_field(sp: Nt.Special, i: Nat, +t: U32, +n: Nu.Nums, +cn: V.Cn) ->
  {Wd.CallArityOk(Em.Special.field(sp, i, t, Nil{}), n, cn) == True{} : Bool}:
  match sp i:
    case Nt.Special.succ{} _: {==}
    case Nt.Special.wcon{} 0n: {==}
    case Nt.Special.wcon{} 1n+_: {==}
    case Nt.Special.zero{} _: {==}
    case Nt.Special.wnil{} _: {==}
    case Nt.Special.u32{} _: {==}
    case Nt.Special.none{} _: {==}

def call_arity.field.sp(+s0: Nt.Special, +i: Nat, +t: U32, +ps: Is(), +n: Nu.Nums, +cn: V.Cn, hps: {Wd.CallArityOk(ps, n, cn) == True{} : Bool}) ->
  {Wd.CallArityOk(Em.Put.tee(t, Em.Is.packed(Em.Put.if(Em.Special.field(s0, i, t, Nil{}), Em.Put.get(t, Em.Put.load(i, Nil{})), ps))), n, cn) == True{} : Bool}:
  K.and.i(Wd.CallArityOk(Em.Special.field(s0, i, t, Nil{}), n, cn), Bool.and(True{}, Wd.CallArityOk(ps, n, cn)),
    call_arity.special_field(s0, i, t, n, cn), hps)

def call_arity.field(sp: Nt.Special, +i: Nat, +t: U32, +ps: Is(), +n: Nu.Nums, +cn: V.Cn, hps: {Wd.CallArityOk(ps, n, cn) == True{} : Bool}) ->
  {Wd.CallArityOk(Em.Field.put(sp, i, t, ps), n, cn) == True{} : Bool}:
  match sp:
    case Nt.Special.none{}: hps
    case Nt.Special.zero{}: call_arity.field.sp(Nt.Special.zero{}, i, t, ps, n, cn, hps)
    case Nt.Special.succ{}: call_arity.field.sp(Nt.Special.succ{}, i, t, ps, n, cn, hps)
    case Nt.Special.wnil{}: call_arity.field.sp(Nt.Special.wnil{}, i, t, ps, n, cn, hps)
    case Nt.Special.wcon{}: call_arity.field.sp(Nt.Special.wcon{}, i, t, ps, n, cn, hps)
    case Nt.Special.u32{}: call_arity.field.sp(Nt.Special.u32{}, i, t, ps, n, cn, hps)

def call_arity.test_mid(o: Nt.Test, +t: U32, +ps: Is(), +n: Nu.Nums, +cn: V.Cn, hps: {Wd.CallArityOk(ps, n, cn) == True{} : Bool}) ->
  {Wd.CallArityOk(Em.Test.mid(o, t, ps), n, cn) == True{} : Bool}:
  match o:
    case Nt.Test.bits{}: hps
    case Nt.Test.rel{_}: hps
    case Nt.Test.num{_}: hps
    case Nt.Test.eq{}: hps
    case Nt.Test.lt{}: hps
    case Nt.Test.is_ctor{}: hps
    case Nt.Test.ctor{_}: hps
    case Nt.Test.count{_, _}: hps
    case Nt.Test.exact{_, _}: hps
    case Nt.Test.is_pair{}: hps
    case Nt.Test.pair{_}: hps
    case Nt.Test.live{}: hps
    case Nt.Test.fun{}: hps
    case Nt.Test.exp{}: hps
    case Nt.Test.is_lab{}: hps
    case Nt.Test.lab{_}: hps
    case Nt.Test.same{}: hps
    case Nt.Test.rfl{}: hps
    case Nt.Test.nil{}: hps
    case Nt.Test.con{}: hps
    case Nt.Test.none{}: hps
    case Nt.Test.small{}: hps
    case Nt.Test.ptr{}: hps
    case Nt.Test.data{}: hps
    case Nt.Test.fwd{}: hps
    case Nt.Test.arr{}: hps

def call_arity.test_fin(o: Nt.Test, +t: U32, +ps: Is(), +n: Nu.Nums, +cn: V.Cn, +hm: Nu.Made(n), hps: {Wd.CallArityOk(ps, n, cn) == True{} : Bool}) ->
  {Wd.CallArityOk(Em.Test.fin(o, t, ps), n, cn) == True{} : Bool}:
  match o:
    case Nt.Test.rel{Nt.Rel.eq{}}: hps
    case Nt.Test.rel{Nt.Rel.lt{}}: hps
    case Nt.Test.rel{Nt.Rel.bit{}}: hps
    case Nt.Test.num{_}: hps
    case Nt.Test.eq{}: hps
    case Nt.Test.lt{}: hps
    case Nt.Test.is_ctor{}: hps
    case Nt.Test.ctor{+k}: call_arity.is_ctor(Nt.Special.of(k), k, t, ps, n, cn, hps)
    case Nt.Test.count{+k, +cnt}: call_arity.is_fields(Nt.Special.of(k), cnt, t, ps, n, cn, hps)
    case Nt.Test.exact{+k, +cnt}: call_arity.is_exact(Nt.Special.of(k), k, cnt, t, ps, n, cn, hps)
    case Nt.Test.is_pair{}: hps
    case Nt.Test.pair{_}: hps
    case Nt.Test.live{}: hps
    case Nt.Test.fun{}: hps
    case Nt.Test.exp{}: hps
    case Nt.Test.is_lab{}: hps
    case Nt.Test.lab{+k}: K.and.i(Fx.is_cut(Nu.Lab(n, k)), Wd.CallArityOk(ps, n, cn), num_lab.is_cut(n, k, hm), hps)
    case Nt.Test.same{}: hps
    case Nt.Test.rfl{}: hps
    case Nt.Test.nil{}: hps
    case Nt.Test.con{}: hps
    case Nt.Test.none{}: hps
    case Nt.Test.small{}: hps
    case Nt.Test.bits{}: hps
    case Nt.Test.ptr{}: hps
    case Nt.Test.data{}: hps
    case Nt.Test.fwd{}: hps
    case Nt.Test.arr{}: hps

def call_arity.prim_mid(p: Nt.Prim, +ps: Is(), +n: Nu.Nums, +cn: V.Cn, hps: {Wd.CallArityOk(ps, n, cn) == True{} : Bool}) ->
  {Wd.CallArityOk(Em.Prim.mid(p, ps), n, cn) == True{} : Bool}:
  match p:
    case Nt.Prim.nat_add{}: hps
    case Nt.Prim.nat_double{}: hps
    case Nt.Prim.nat_pred{}: hps
    case Nt.Prim.nat_sub{}: hps
    case Nt.Prim.nat_mul{}: hps
    case Nt.Prim.nat_div{}: hps
    case Nt.Prim.nat_mod{}: hps
    case Nt.Prim.u32_div{}: hps
    case Nt.Prim.u32_mod{}: hps
    case Nt.Prim.u32_add{}: hps
    case Nt.Prim.u32_sub{}: hps
    case Nt.Prim.u32_mul{}: hps
    case Nt.Prim.u32_and{}: hps
    case Nt.Prim.u32_or{}: hps
    case Nt.Prim.u32_xor{}: hps
    case Nt.Prim.u32_not{}: hps
    case Nt.Prim.u32_inc{}: hps
    case Nt.Prim.u32_shl{}: hps
    case Nt.Prim.u32_shr{}: hps
    case Nt.Prim.u32_shln{}: hps
    case Nt.Prim.u32_shrn{}: hps
    case Nt.Prim.u32_to_nat{}: hps
    case Nt.Prim.u32_from_nat{}: hps
    case Nt.Prim.u32_fit{_}: hps
    case Nt.Prim.word_u32{_}: hps
    case Nt.Prim.word_nat{_}: hps
    case Nt.Prim.u32_word{}: hps
    case Nt.Prim.word_tail{_}: hps

def call_arity.op_mid(o: Nt.Op, +ps: Is(), +n: Nu.Nums, +cn: V.Cn, hps: {Wd.CallArityOk(ps, n, cn) == True{} : Bool}) ->
  {Wd.CallArityOk(Em.Op.mid(o, ps), n, cn) == True{} : Bool}:
  match o:
    case Nt.Op.prim{p}: call_arity.prim_mid(p, ps, n, cn, hps)
    case Nt.Op.q1{}: hps
    case Nt.Op.succ{}: hps
    case Nt.Op.cons{}: hps
    case Nt.Op.snoc{}: hps
    case Nt.Op.to_u32{}: hps
    case Nt.Op.label{}: hps
    case Nt.Op.build{}: hps
    case Nt.Op.odd{}: hps
    case Nt.Op.data{}: hps
    case Nt.Op.move{}: hps
    case Nt.Op.adr{}: hps
    case Nt.Op.fwd{}: hps
    case Nt.Op.size{}: hps
    case Nt.Op.plus{}: hps
    case Nt.Op.minus{}: hps
    case Nt.Op.at{}: hps
    case Nt.Op.span{}: hps
    case Nt.Op.add{}: hps
    case Nt.Op.sub{}: hps
    case Nt.Op.half{}: hps
    case Nt.Op.words{}: hps
    case Nt.Op.slot{}: hps
    case Nt.Op.left{}: hps
    case Nt.Op.right{}: hps
    case Nt.Op.from{}: hps
    case Nt.Op.count{}: hps
    case Nt.Op.arr{}: hps
    case Nt.Op.num{}: hps
    case Nt.Op.mul{}: hps

def call_arity.prim_fin(p: Nt.Prim, +t: U32, +ps: Is(), +n: Nu.Nums, +cn: V.Cn, hps: {Wd.CallArityOk(ps, n, cn) == True{} : Bool}) ->
  {Wd.CallArityOk(Em.Prim.fin(p, t, ps), n, cn) == True{} : Bool}:
  match p:
    case Nt.Prim.nat_add{}: hps
    case Nt.Prim.nat_double{}: hps
    case Nt.Prim.nat_pred{}: hps
    case Nt.Prim.nat_sub{}: hps
    case Nt.Prim.nat_mul{}: hps
    case Nt.Prim.u32_add{}: hps
    case Nt.Prim.u32_sub{}: hps
    case Nt.Prim.u32_mul{}: hps
    case Nt.Prim.u32_div{}: hps
    case Nt.Prim.u32_mod{}: hps
    case Nt.Prim.nat_div{}: hps
    case Nt.Prim.nat_mod{}: hps
    case Nt.Prim.u32_and{}: hps
    case Nt.Prim.u32_or{}: hps
    case Nt.Prim.u32_xor{}: hps
    case Nt.Prim.u32_not{}: hps
    case Nt.Prim.u32_inc{}: hps
    case Nt.Prim.u32_shl{}: hps
    case Nt.Prim.u32_shr{}: hps
    case Nt.Prim.u32_shln{}: hps
    case Nt.Prim.u32_shrn{}: hps
    case Nt.Prim.u32_to_nat{}: hps
    case Nt.Prim.u32_from_nat{}: hps
    case Nt.Prim.u32_fit{_}: hps
    case Nt.Prim.word_u32{_}: hps
    case Nt.Prim.word_nat{_}: hps
    case Nt.Prim.u32_word{}: hps
    case Nt.Prim.word_tail{_}: hps

def call_arity.op_fin(o: Nt.Op, +t: U32, +ps: Is(), +n: Nu.Nums, +cn: V.Cn, hps: {Wd.CallArityOk(ps, n, cn) == True{} : Bool}) ->
  {Wd.CallArityOk(Em.Op.fin(o, t, ps), n, cn) == True{} : Bool}:
  match o:
    case Nt.Op.prim{p}: call_arity.prim_fin(p, t, ps, n, cn, hps)
    case Nt.Op.q1{}: hps
    case Nt.Op.succ{}: hps
    case Nt.Op.cons{}: hps
    case Nt.Op.snoc{}: hps
    case Nt.Op.to_u32{}: hps
    case Nt.Op.label{}: hps
    case Nt.Op.build{}: hps
    case Nt.Op.odd{}: hps
    case Nt.Op.data{}: hps
    case Nt.Op.move{}: hps
    case Nt.Op.adr{}: hps
    case Nt.Op.fwd{}: hps
    case Nt.Op.size{}: hps
    case Nt.Op.plus{}: hps
    case Nt.Op.minus{}: hps
    case Nt.Op.at{}: hps
    case Nt.Op.span{}: hps
    case Nt.Op.add{}: hps
    case Nt.Op.sub{}: hps
    case Nt.Op.half{}: hps
    case Nt.Op.words{}: hps
    case Nt.Op.slot{}: hps
    case Nt.Op.left{}: hps
    case Nt.Op.right{}: hps
    case Nt.Op.from{}: hps
    case Nt.Op.count{}: hps
    case Nt.Op.arr{}: hps
    case Nt.Op.num{}: hps
    case Nt.Op.mul{}: hps

def call_arity.second(two: Bool, +y: Nt.Exp, +at: Em.At, +ps: Is(), +n: Nu.Nums, +cn: V.Cn,
  hy: (@+qs: Is() -> {Wd.CallArityOk(qs, n, cn) == True{} : Bool} -> {Wd.CallArityOk(Em.Exp.put(y, at, qs), n, cn) == True{} : Bool}),
  hps: {Wd.CallArityOk(ps, n, cn) == True{} : Bool}) ->
  {Wd.CallArityOk(Em.Second.put(two, qs => Em.Exp.put(y, at, qs), ps), n, cn) == True{} : Bool}:
  match two:
    case True{}: hy(ps, hps)
    case False{}: hps

def call_arity.reg(i: Nat, +hp: Em.Hp, +ps: Is(), +n: Nu.Nums, +cn: V.Cn, hps: {Wd.CallArityOk(ps, n, cn) == True{} : Bool}) ->
  {Wd.CallArityOk(Em.Reg.put(i, hp, ps), n, cn) == True{} : Bool}:
  match i hp:
    case 0n Em.Hp.global{}: hps
    case 0n Em.Hp.local{_, +off}: call_arity.put_more(U32.is_zero(off), off, ps, n, cn, hps)
    case 1n+_ _: hps

def call_arity.exp(e: Nt.Exp, +at: Em.At, +ps: Is(), +n: Nu.Nums, +cn: V.Cn, +hm: Nu.Made(n),
  +hps: {Wd.CallArityOk(ps, n, cn) == True{} : Bool}) ->
  {Wd.CallArityOk(Em.Exp.put(e, at, ps), n, cn) == True{} : Bool}:
  match e:
    case Nt.Exp.loc{_}: hps
    case Nt.Exp.imm{+w}: call_arity.wd(w, ps, n, cn, hm, hps)
    case Nt.Exp.reg{+i}: call_arity.reg(i, Em.At.hp(at), ps, n, cn, hps)
    case Nt.Exp.load{+x, +i}: call_arity.exp(x, at, Em.Put.load(i, ps), n, cn, hm, hps)
    case Nt.Exp.field{+k, +x, +i}:
      call_arity.exp(x, at, Em.Field.put(Nt.Special.of(k), i, Em.At.tmp(at), ps), n, cn, hm,
        call_arity.field(Nt.Special.of(k), i, Em.At.tmp(at), ps, n, cn, hps))
    case Nt.Exp.byte{+x, +y}:
      +after: Is() = Em.Put.add(Em.Put.wrap(Con{Em.Instr.load8{}, Em.I64(Em.Hi(Em.Kind.word(8n), Em.Flag.data()), 0, Em.Put.or(ps))}))
      call_arity.exp(x, at, Em.Exp.put(y, at, after), n, cn, hm, call_arity.exp(y, at, after, n, cn, hm, hps))
    case Nt.Exp.op{+o, +x, +y}:
      +fin: Is() = Em.Op.fin(o, Em.At.tmp(at), ps)
      +mid: Is() = Em.Op.mid(o, Em.Second.put(Em.Op.is_two(o), qs => Em.Exp.put(y, at, qs), fin))
      op_put.elim(code => {Wd.CallArityOk(code, n, cn) == True{} : Bool}, o, x, y, at, ps,
        +k => call_arity.exp(x, at, Em.Eight.put(k, Em.Put.add(ps)), n, cn, hm, hps),
        +k => call_arity.exp(x, at, Em.Eight.put(k, Em.Put.sub(ps)), n, cn, hm, hps),
        +k => call_arity.exp(x, at, Em.Shift.by(Nat.is_lt(k, 32n), Em.Opcode.shl32{}, U32.from_nat(k), ps), n, cn, hm,
          call_arity.shift_by(Nat.is_lt(k, 32n), Em.Opcode.shl32{}, U32.from_nat(k), ps, n, cn, hps)),
        +k => call_arity.exp(x, at, Em.Shift.by(Nat.is_lt(k, 32n), Em.Opcode.shr32{}, U32.from_nat(k), ps), n, cn, hm,
          call_arity.shift_by(Nat.is_lt(k, 32n), Em.Opcode.shr32{}, U32.from_nat(k), ps, n, cn, hps)),
        call_arity.exp(x, at, mid, n, cn, hm,
          call_arity.op_mid(o, Em.Second.put(Em.Op.is_two(o), qs => Em.Exp.put(y, at, qs), fin), n, cn,
            call_arity.second(Em.Op.is_two(o), y, at, fin, n, cn, +qs => hqs => call_arity.exp(y, at, qs, n, cn, hm, hqs),
              call_arity.op_fin(o, Em.At.tmp(at), ps, n, cn, hps)))))
    case Nt.Exp.if{+o, +x, +y, +a, +b}:
      +pif: Is() = Em.Put.if(Em.Exp.put(a, at, Nil{}), Em.Exp.put(b, at, Nil{}), ps)
      +tfin: Is() = Em.Test.fin(o, Em.At.tmp(at), pif)
      +tmid: Is() = Em.Test.mid(o, Em.At.tmp(at), Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), tfin))
      call_arity.exp(x, at, tmid, n, cn, hm,
        call_arity.test_mid(o, Em.At.tmp(at), Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), tfin), n, cn,
          call_arity.second(Em.Test.is_two(o), y, at, tfin, n, cn, +qs => hqs => call_arity.exp(y, at, qs, n, cn, hm, hqs),
            call_arity.test_fin(o, Em.At.tmp(at), pif, n, cn, hm,
              K.and.i(Wd.CallArityOk(Em.Exp.put(a, at, Nil{}), n, cn), Bool.and(Wd.CallArityOk(Em.Exp.put(b, at, Nil{}), n, cn), Wd.CallArityOk(ps, n, cn)),
                call_arity.exp(a, at, Nil{}, n, cn, hm, {==}),
                K.and.i(Wd.CallArityOk(Em.Exp.put(b, at, Nil{}), n, cn), Wd.CallArityOk(ps, n, cn),
                  call_arity.exp(b, at, Nil{}, n, cn, hm, {==}), hps))))))

def call_arity.exps(es: List<&2, Nt.Exp>, +at: Em.At, +ps: Is(), +n: Nu.Nums, +cn: V.Cn, +hm: Nu.Made(n),
  hps: {Wd.CallArityOk(ps, n, cn) == True{} : Bool}) ->
  {Wd.CallArityOk(Em.Exp.puts(es, at, ps), n, cn) == True{} : Bool}:
  match es:
    case Nil{}: hps
    case Con{+e, +rest}: call_arity.exp(e, at, Em.Exp.puts(rest, at, ps), n, cn, hm, call_arity.exps(rest, at, ps, n, cn, hm, hps))

def call_arity.test(+o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +at: Em.At, +ps: Is(), +n: Nu.Nums, +cn: V.Cn, +hm: Nu.Made(n),
  hps: {Wd.CallArityOk(ps, n, cn) == True{} : Bool}) ->
  {Wd.CallArityOk(Em.Test.put(o, x, y, at, ps), n, cn) == True{} : Bool}:
  +tfin: Is() = Em.Test.fin(o, Em.At.tmp(at), ps)
  +tmid: Is() = Em.Test.mid(o, Em.At.tmp(at), Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), tfin))
  call_arity.exp(x, at, tmid, n, cn, hm,
    call_arity.test_mid(o, Em.At.tmp(at), Em.Second.put(Em.Test.is_two(o), qs => Em.Exp.put(y, at, qs), tfin), n, cn,
      call_arity.second(Em.Test.is_two(o), y, at, tfin, n, cn, +qs => hqs => call_arity.exp(y, at, qs, n, cn, hm, hqs),
        call_arity.test_fin(o, Em.At.tmp(at), ps, n, cn, hm, hps))))

def call_arity.flags(es: List<&2, Nt.Exp>, +h: U32, +off: U32, +ps: Is(), +n: Nu.Nums, +cn: V.Cn, hps: {Wd.CallArityOk(ps, n, cn) == True{} : Bool}) ->
  {Wd.CallArityOk(Em.Flags.put(es, h, off, ps), n, cn) == True{} : Bool}:
  match es:
    case Nil{}: hps
    case Con{Nt.Exp.imm{_}, +rest}: call_arity.flags(rest, h, U32.add(off, 8), ps, n, cn, hps)
    case Con{Nt.Exp.loc{_}, +rest}: call_arity.flags(rest, h, U32.add(off, 8), ps, n, cn, hps)
    case Con{Nt.Exp.reg{_}, +rest}: call_arity.flags(rest, h, U32.add(off, 8), ps, n, cn, hps)
    case Con{Nt.Exp.load{_, _}, +rest}: call_arity.flags(rest, h, U32.add(off, 8), ps, n, cn, hps)
    case Con{Nt.Exp.field{_, _, _}, +rest}: call_arity.flags(rest, h, U32.add(off, 8), ps, n, cn, hps)
    case Con{Nt.Exp.byte{_, _}, +rest}: call_arity.flags(rest, h, U32.add(off, 8), ps, n, cn, hps)
    case Con{Nt.Exp.op{_, _, _}, +rest}: call_arity.flags(rest, h, U32.add(off, 8), ps, n, cn, hps)
    case Con{Nt.Exp.if{_, _, _, _, _}, +rest}: call_arity.flags(rest, h, U32.add(off, 8), ps, n, cn, hps)

def call_arity.flags_of(t: Nt.Cell, es: List<&2, Nt.Exp>, +h: U32, +off: U32, +ps: Is(), +n: Nu.Nums, +cn: V.Cn, hps: {Wd.CallArityOk(ps, n, cn) == True{} : Bool}) ->
  {Wd.CallArityOk(Em.Flags.of(t, es, h, off, ps), n, cn) == True{} : Bool}:
  match t es:
    case Nt.Cell.pair{Bk.Quan.Q0{}} Con{_, +rest}: call_arity.flags(rest, h, U32.add(off, 8), ps, n, cn, hps)
    case Nt.Cell.pair{Bk.Quan.Q0{}} Nil{}: call_arity.flags(Nil{}, h, off, ps, n, cn, hps)
    case Nt.Cell.pair{Bk.Quan.Q1{}} +es0: call_arity.flags(es0, h, off, ps, n, cn, hps)
    case Nt.Cell.pair{Bk.Quan.Q2{}} +es0: call_arity.flags(es0, h, off, ps, n, cn, hps)
    case Nt.Cell.ctor{_, _} +es0: call_arity.flags(es0, h, off, ps, n, cn, hps)
    case Nt.Cell.con{} +es0: call_arity.flags(es0, h, off, ps, n, cn, hps)
    case Nt.Cell.fun{} +es0: call_arity.flags(es0, h, off, ps, n, cn, hps)
    case Nt.Cell.exp{} +es0: call_arity.flags(es0, h, off, ps, n, cn, hps)
    case Nt.Cell.frame{} +es0: call_arity.flags(es0, h, off, ps, n, cn, hps)

def call_arity.new_put(kn: Em.Known, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +h: U32, +off: U32, +ps: Is(), +n: Nu.Nums, +cn: V.Cn, hps: {Wd.CallArityOk(ps, n, cn) == True{} : Bool}) ->
  {Wd.CallArityOk(Em.New.put(kn, t, es, h, off, ps), n, cn) == True{} : Bool}:
  match kn:
    case Em.Known.no{}: call_arity.ptr(t, False{}, off, Em.Put.add(ps), n, cn, hps)
    case Em.Known.yes{}: call_arity.ptr(t, True{}, off, Em.Put.add(ps), n, cn, hps)
    case Em.Known.part{}: call_arity.ptr(t, False{}, off, Em.Put.add(Em.I64(Em.Flag.data(), 0, Em.Flags.of(t, es, h, off, Em.Put.or(ps)))), n, cn, call_arity.flags_of(t, es, h, off, Em.Put.or(ps), n, cn, hps))

def call_arity.stores(es: List<&2, Nt.Exp>, +off: U32, +ps: Is(), +n: Nu.Nums, +cn: V.Cn, hps: {Wd.CallArityOk(ps, n, cn) == True{} : Bool}) ->
  {Wd.CallArityOk(Em.Stores.put(es, off, ps), n, cn) == True{} : Bool}:
  match es:
    case Nil{}: hps
    case Con{_, +rest}: call_arity.stores(rest, U32.add(off, 8), Con{Em.Instr.store{off}, ps}, n, cn, hps)

def call_arity.args(es: List<&2, Nt.Exp>, +h: U32, +at: Em.At, +ps: Is(), +n: Nu.Nums, +cn: V.Cn, +hm: Nu.Made(n), hps: {Wd.CallArityOk(ps, n, cn) == True{} : Bool}) ->
  {Wd.CallArityOk(Em.Args.put(es, h, at, ps), n, cn) == True{} : Bool}:
  match es:
    case Nil{}: hps
    case Con{+e, +rest}: call_arity.exp(e, at, Em.Args.put(rest, h, at, ps), n, cn, hm, call_arity.args(rest, h, at, ps, n, cn, hm, hps))

def call_arity.cell(hp: Em.Hp, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +at: Em.At, +ps: Is(), +n: Nu.Nums, +cn: V.Cn, +hm: Nu.Made(n), hps: {Wd.CallArityOk(ps, n, cn) == True{} : Bool}) ->
  {Wd.CallArityOk(Em.Cell.put.of(hp, t, es, at, ps), n, cn) == True{} : Bool}:
  match hp:
    case Em.Hp.global{}: hps
    case Em.Hp.local{+h, +off}:
      call_arity.args(es, h, at, Em.Stores.put(es, off, Em.New.put(Em.Cell.seen(t, es), t, es, h, off, ps)), n, cn, hm,
        call_arity.stores(es, off, Em.New.put(Em.Cell.seen(t, es), t, es, h, off, ps), n, cn,
          call_arity.new_put(Em.Cell.seen(t, es), t, es, h, off, ps, n, cn, hps)))

def call_arity.hp_save.if(z: Bool, +h: U32, +off: U32, +ps: Is(), +n: Nu.Nums, +cn: V.Cn, hps: {Wd.CallArityOk(ps, n, cn) == True{} : Bool}) ->
  {Wd.CallArityOk(Em.Hp.save.if(z, h, off, ps), n, cn) == True{} : Bool}:
  match z:
    case True{}: hps
    case False{}: hps

def call_arity.hp_save(hp: Em.Hp, +ps: Is(), +n: Nu.Nums, +cn: V.Cn, hps: {Wd.CallArityOk(ps, n, cn) == True{} : Bool}) ->
  {Wd.CallArityOk(Em.Hp.save(hp, ps), n, cn) == True{} : Bool}:
  match hp:
    case Em.Hp.global{}: hps
    case Em.Hp.local{+h, +off}: call_arity.hp_save.if(U32.is_zero(off), h, off, ps, n, cn, hps)

def call_arity.hp_load(hp: Em.Hp, +ps: Is(), +n: Nu.Nums, +cn: V.Cn, hps: {Wd.CallArityOk(ps, n, cn) == True{} : Bool}) ->
  {Wd.CallArityOk(Em.Hp.load(hp, ps), n, cn) == True{} : Bool}:
  match hp:
    case Em.Hp.global{}: hps
    case Em.Hp.local{_, _}: hps

def call_arity.hp_set(hp: Em.Hp, +ps: Is(), +n: Nu.Nums, +cn: V.Cn, hps: {Wd.CallArityOk(ps, n, cn) == True{} : Bool}) ->
  {Wd.CallArityOk(Em.Hp.set(hp, ps), n, cn) == True{} : Bool}:
  match hp:
    case Em.Hp.global{}: hps
    case Em.Hp.local{_, _}: hps

def call_arity.hp_fill.if(z: Bool, +h: U32, +off: U32, +ps: Is(), +n: Nu.Nums, +cn: V.Cn, hps: {Wd.CallArityOk(ps, n, cn) == True{} : Bool}) ->
  {Wd.CallArityOk(Em.Hp.fill.if(z, h, off, ps), n, cn) == True{} : Bool}:
  match z:
    case True{}: hps
    case False{}: hps

def call_arity.hp_fill(hp: Em.Hp, +ps: Is(), +n: Nu.Nums, +cn: V.Cn, hps: {Wd.CallArityOk(ps, n, cn) == True{} : Bool}) ->
  {Wd.CallArityOk(Em.Hp.fill(hp, ps), n, cn) == True{} : Bool}:
  match hp:
    case Em.Hp.global{}: hps
    case Em.Hp.local{+h, +off}: call_arity.hp_fill.if(U32.is_zero(off), h, off, ps, n, cn, hps)

def fun_in.below.if(eq: Bool, +g: Nt.Fn, +f: Nt.Fn, +m: Nat, +k: Nat, +c: Nt.Ins, -rest: List<&2, Nt.Fun>, +w: Nat,
  hv: {Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Nt.Fun.find.if(eq, Nt.Fun{g, m, c}, u => Nt.Fun.find(rest, f)), k)) == True{} : Bool},
  +hb: {Fi.Below(Con{Nt.Fun{g, m, c}, rest}, w) == True{} : Bool},
  hr: {Nt.Fun.is_in(rest, f, k) == True{} : Bool} -> {Nat.is_lt(k, w) == True{} : Bool}) ->
  {Nat.is_lt(k, w) == True{} : Bool}:
  match eq hv:
    case True{} hv0:
      +emk: {m == k : Nat} = K.eq.nat(m, k, Fi.in.if(Nat.is_eq(m, k), c, hv0))
      %emk : {Nat.is_lt(_, w) == True{} : Bool}
      K.and.l(Nat.is_lt(m, w), Fi.Below(rest, w), hb)
    case False{} hv0: hr(hv0)

def fun_in.below(fs: List<&2, Nt.Fun>, +f: Nt.Fn, +k: Nat, +w: Nat,
  hv: {Nt.Fun.is_in(fs, f, k) == True{} : Bool},
  +hb: {Fi.Below(fs, w) == True{} : Bool}) -> {Nat.is_lt(k, w) == True{} : Bool}:
  match fs hv hb:
    case Nil{} hf _: K.ff({Nat.is_lt(k, w) == True{} : Bool}, hf)
    case Con{Nt.Fun{+g, +m, +c}, +rest} hv0 hb0:
      fun_in.below.if(Nt.Fn.is_eq(g, f), g, f, m, k, c, rest, w, hv0, hb0,
        hr => fun_in.below(rest, f, k, w, hr, K.and.r(Nat.is_lt(m, w), Fi.Below(rest, w), hb0)))

def typed.sig(f: Nt.Fn, +k: Nat, +n: Nu.Nums, +cn: V.Cn, h: Fi.Typed(f, k, Ad.Cx{cn, n, Ad.Lim.none{}})) ->
  {V.Cn.sig(cn, Wd.Jump.idx(f, n)) == Some{It.Ty{k, True{}}} : Maybe<&2, It.Ty>}:
  match f h:
    case Nt.Fn.def{_, _, _} p:
      (hs, _) = p
      hs
    case Nt.Fn.rt{_} hs: hs

def ty.arity_eq_of(+mt: Maybe<&2, It.Ty>, +k: Nat, +w: Nat,
  esig: {mt == Some{It.Ty{k, True{}}} : Maybe<&2, It.Ty>},
  +hkw: {Nat.is_lt(k, w) == True{} : Bool},
  +hw: {Nat.is_le(w, Nt.Fun.limit()) == True{} : Bool}) ->
  {Wd.Ty.arity_eq(mt, U32.from_nat(k)) == True{} : Bool}:
  %Equal.sym(Maybe<&2, It.Ty>, mt, Some{It.Ty{k, True{}}}, esig) : {Wd.Ty.arity_eq(_, U32.from_nat(k)) == True{} : Bool}
  +hfk: {N.fits(32n, k) == True{} : Bool} = N.fits.le(32n, k, 2n+Nt.Fun.limit(),
    K.le.trans(k, w, 2n+Nt.Fun.limit(), K.lt.weak(k, w, hkw), K.le.trans(w, Nt.Fun.limit(), 2n+Nt.Fun.limit(), hw, K.le.succ(Nt.Fun.limit(), 1n+Nt.Fun.limit(), K.le.succ(Nt.Fun.limit(), Nt.Fun.limit(), K.le.refl(Nt.Fun.limit()))))), Va.limit.fits())
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(k)), k, I.to.from(k, hfk)) : {Nat.is_eq(k, _) == True{} : Bool}
  K.eq.refl(k)

def type_words.ge2(+k: Nat, +w: Nat, +hkw: {Nat.is_lt(k, w) == True{} : Bool}, +hw: {Nat.is_le(w, Nt.Fun.limit()) == True{} : Bool}) ->
  {U32.is_le(2, Em.Type.words(k)) == True{} : Bool}:
  +hf2k: {N.fits(32n, 2n+k) == True{} : Bool} = N.fits.le(32n, 2n+k, 2n+Nt.Fun.limit(),
    K.le.trans(k, w, Nt.Fun.limit(), K.lt.weak(k, w, hkw), hw), Va.limit.fits())
  %Equal.sym(U32, Em.Type.words(k), U32.from_nat(2n+k), Fi.type.nat(k)) : {U32.is_le(2, _) == True{} : Bool}
  %Equal.sym(Bool, U32.is_le(2, U32.from_nat(2n+k)), Nat.is_le(2n, U32.to_nat(U32.from_nat(2n+k))), Wd.u32.le.to_nat_eq(2, U32.from_nat(2n+k))) : {_ == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(2n+k)), 2n+k, I.to.from(2n+k, hf2k)) : {Nat.is_le(2n, _) == True{} : Bool}
  K.le.of_zero(k)

def call_arity.call(+u: Nat, +es: List<&2, Nt.Exp>, +at: Em.At, +ps: Is(), +n: Nu.Nums, +cn: V.Cn, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +dp: Nat, +w: Nat,
  +hm: Nu.Made(n), +hg: Co.Good(fs, Ad.Cx{cn, n, Ad.Lim.none{}}, w), +hw: {Nat.is_le(w, Nt.Fun.limit()) == True{} : Bool},
  +hc: {Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, dp) == True{} : Bool},
  hps: {Wd.CallArityOk(ps, n, cn) == True{} : Bool}) ->
  {Wd.CallArityOk(Em.Call.put(u, es, at, ps), n, cn) == True{} : Bool}:
  (hfuns, (_, hbelow)) = hg
  +len = List.length(&2, Nt.Exp, es)
  +hin = K.and.l(Nt.Fun.is_in(fs, Nt.Fn.rt{u}, len), Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, ds), dp), hc)
  +esig = Fi.funs(fs, Nt.Fn.rt{u}, len, Ad.Cx{cn, n, Ad.Lim.none{}}, hfuns, hin)
  +hkw = fun_in.below(fs, Nt.Fn.rt{u}, len, w, hin, hbelow)
  +har = ty.arity_eq_of(V.Cn.sig(cn, U32.from_nat(u)), len, w, esig, hkw, hw)
  call_arity.hp_save(Em.At.hp(at), Em.Exp.puts(es, at, Con{Em.Instr.call{U32.from_nat(u), U32.from_nat(len)}, Em.Hp.load(Em.At.hp(at), ps)}), n, cn,
    call_arity.exps(es, at, Con{Em.Instr.call{U32.from_nat(u), U32.from_nat(len)}, Em.Hp.load(Em.At.hp(at), ps)}, n, cn, hm,
      K.and.i(Wd.Ty.arity_eq(V.Cn.sig(cn, U32.from_nat(u)), U32.from_nat(len)), Wd.CallArityOk(Em.Hp.load(Em.At.hp(at), ps), n, cn),
        har, call_arity.hp_load(Em.At.hp(at), ps, n, cn, hps))))

def call_arity.ins(c: Nt.Ins, +lv: U32, +k_n: Nat, +at: Em.At, +n: Nu.Nums, +cn: V.Cn, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +dp: Nat, +w: Nat,
  +hm: Nu.Made(n), +hg: Co.Good(fs, Ad.Cx{cn, n, Ad.Lim.none{}}, w), +hw: {Nat.is_le(w, Nt.Fun.limit()) == True{} : Bool},
  +hv: {Nt.Ins.is_valid(c, k_n, fs, ds, dp) == True{} : Bool}) ->
  {Wd.CallArityOk(Em.Ins.put(c, lv, at), n, cn) == True{} : Bool}:
  match c hv:
    case Nt.Ins.let{+e, +c2} hv0:
      +hvc = K.and.r(Nt.Exp.is_valid(e, k_n), Nt.Ins.is_valid(c2, 1n+k_n, fs, ds, dp), hv0)
      call_arity.exp(e, at, Em.Put.set(lv, Em.Ins.put(c2, U32.inc(lv), at)), n, cn, hm,
        call_arity.ins(c2, U32.inc(lv), 1n+k_n, at, n, cn, fs, ds, dp, w, hm, hg, hw, hvc))
    case Nt.Ins.if{+o, +x, +y, +h1, +m1_i} hv0:
      +vo = Nt.Test.is_valid(o)
      +vx = Nt.Exp.is_valid(x, k_n)
      +vy = Nt.Exp.is_valid(y, k_n)
      +vh = Nt.Ins.is_valid(h1, k_n, fs, ds, dp)
      +vm = Nt.Ins.is_valid(m1_i, k_n, fs, ds, dp)
      +v1 = K.and.l(vo && vx && vy && vh, vm, hv0)
      +hvh = K.and.r(vo && vx && vy, vh, v1)
      +hvm = K.and.r(vo && vx && vy && vh, vm, hv0)
      call_arity.test(o, x, y, at, Em.Put.if(Em.Ins.put(h1, lv, at), Em.Ins.put(m1_i, lv, at), Nil{}), n, cn, hm,
        K.and.i(Wd.CallArityOk(Em.Ins.put(h1, lv, at), n, cn), Bool.and(Wd.CallArityOk(Em.Ins.put(m1_i, lv, at), n, cn), True{}),
          call_arity.ins(h1, lv, k_n, at, n, cn, fs, ds, dp, w, hm, hg, hw, hvh),
          K.and.i(Wd.CallArityOk(Em.Ins.put(m1_i, lv, at), n, cn), True{},
            call_arity.ins(m1_i, lv, k_n, at, n, cn, fs, ds, dp, w, hm, hg, hw, hvm), {==})))
    case Nt.Ins.cell{+t, +es, +c2} hv0:
      +hvc = K.and.r(Nt.Exp.all_valid(es, k_n), Nt.Ins.is_valid(c2, 1n+k_n, fs, ds, dp), hv0)
      +at2 = Em.At.past(at, List.length(&2, Nt.Exp, es))
      call_arity.cell(Em.At.hp(at), t, es, at, Em.Put.set(lv, Em.Ins.put(c2, U32.inc(lv), at2)), n, cn, hm,
        call_arity.ins(c2, U32.inc(lv), 1n+k_n, at2, n, cn, fs, ds, dp, w, hm, hg, hw, hvc))
    case Nt.Ins.call{+u, +es, +c2} hv0:
      +ves = Nt.Exp.all_valid(es, k_n)
      +vcal = Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, dp)
      +vc2 = Nt.Ins.is_valid(c2, 1n+k_n, fs, ds, dp)
      +hcal = K.and.r(ves, vcal, K.and.l(ves && vcal, vc2, hv0))
      +hvc = K.and.r(ves && vcal, vc2, hv0)
      +at2 = Em.At.whole(at)
      call_arity.call(u, es, at, Em.Put.set(lv, Em.Ins.put(c2, U32.inc(lv), at2)), n, cn, fs, ds, dp, w, hm, hg, hw, hcal,
        call_arity.ins(c2, U32.inc(lv), 1n+k_n, at2, n, cn, fs, ds, dp, w, hm, hg, hw, hvc))
    case Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +c2} hv0:
      +vo = Nt.Test.is_valid(o)
      +vx = Nt.Exp.is_valid(x, k_n)
      +vy = Nt.Exp.is_valid(y, k_n)
      +va = Nt.Exp.is_valid(a, k_n)
      +ves = Nt.Exp.all_valid(es, k_n)
      +vcal = Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, dp)
      +vc2 = Nt.Ins.is_valid(c2, 1n+k_n, fs, ds, dp)
      +v1 = K.and.l(vo && vx && vy && va && ves && vcal, vc2, hv0)
      +hcal = K.and.r(vo && vx && vy && va && ves, vcal, v1)
      +hvc = K.and.r(vo && vx && vy && va && ves && vcal, vc2, hv0)
      +at2 = Em.At.whole(at)
      +ba: Is() = Em.Exp.put(a, at, Em.Hp.fill(Em.At.hp(at), Nil{}))
      +bb: Is() = Em.Call.put(u, es, at, Em.Need.put(Em.At.tmp(at), Nil{}))
      +rest: Is() = Em.Put.set(lv, Em.Ins.put(c2, U32.inc(lv), at2))
      call_arity.test(o, x, y, at, Em.Put.if(ba, bb, rest), n, cn, hm,
        K.and.i(Wd.CallArityOk(ba, n, cn), Bool.and(Wd.CallArityOk(bb, n, cn), Wd.CallArityOk(rest, n, cn)),
          call_arity.exp(a, at, Em.Hp.fill(Em.At.hp(at), Nil{}), n, cn, hm, call_arity.hp_fill(Em.At.hp(at), Nil{}, n, cn, {==})),
          K.and.i(Wd.CallArityOk(bb, n, cn), Wd.CallArityOk(rest, n, cn),
            call_arity.call(u, es, at, Em.Need.put(Em.At.tmp(at), Nil{}), n, cn, fs, ds, dp, w, hm, hg, hw, hcal, {==}),
            call_arity.ins(c2, U32.inc(lv), 1n+k_n, at2, n, cn, fs, ds, dp, w, hm, hg, hw, hvc))))
    case Nt.Ins.store{+a, +i, +e, +c2} hv0:
      +hvc = K.and.r(Nt.Exp.is_valid(a, k_n) && Nt.Exp.is_valid(e, k_n), Nt.Ins.is_valid(c2, k_n, fs, ds, dp), hv0)
      +after: Is() = Con{Em.Instr.store{Em.Eight(i)}, Em.Ins.put(c2, lv, at)}
      call_arity.exp(a, at, Em.Put.wrap(Em.Exp.put(e, at, after)), n, cn, hm,
        call_arity.exp(e, at, after, n, cn, hm, call_arity.ins(c2, lv, k_n, at, n, cn, fs, ds, dp, w, hm, hg, hw, hvc)))
    case Nt.Ins.set{0n, +e, +c2} hv0:
      +hvc = K.and.r(Nat.is_lt(0n, 8n) && Nt.Exp.is_valid(e, k_n), Nt.Ins.is_valid(c2, k_n, fs, ds, dp), hv0)
      +at2 = Em.At.whole(at)
      call_arity.exp(e, at, Em.Hp.set(Em.At.hp(at), Em.Ins.put(c2, lv, at2)), n, cn, hm,
        call_arity.hp_set(Em.At.hp(at), Em.Ins.put(c2, lv, at2), n, cn, call_arity.ins(c2, lv, k_n, at2, n, cn, fs, ds, dp, w, hm, hg, hw, hvc)))
    case Nt.Ins.set{1n++p, +e, +c2} hv0:
      +hvc = K.and.r(Nat.is_lt(1n+p, 8n) && Nt.Exp.is_valid(e, k_n), Nt.Ins.is_valid(c2, k_n, fs, ds, dp), hv0)
      call_arity.exp(e, at, Con{Em.Instr.reg_set{U32.from_nat(1n+p)}, Em.Ins.put(c2, lv, at)}, n, cn, hm,
        call_arity.ins(c2, lv, k_n, at, n, cn, fs, ds, dp, w, hm, hg, hw, hvc))
    case Nt.Ins.put{+a, +x, +e, +c2} hv0:
      +hvc = K.and.r(Nt.Exp.is_valid(a, k_n) && Nt.Exp.is_valid(x, k_n) && Nt.Exp.is_valid(e, k_n), Nt.Ins.is_valid(c2, k_n, fs, ds, dp), hv0)
      +after: Is() = Con{Em.Instr.store8{}, Em.Ins.put(c2, lv, at)}
      call_arity.exp(a, at, Em.Exp.put(x, at, Em.Put.add(Em.Put.wrap(Em.Exp.put(e, at, after)))), n, cn, hm,
        call_arity.exp(x, at, Em.Put.add(Em.Put.wrap(Em.Exp.put(e, at, after))), n, cn, hm,
          call_arity.exp(e, at, after, n, cn, hm, call_arity.ins(c2, lv, k_n, at, n, cn, fs, ds, dp, w, hm, hg, hw, hvc))))
    case Nt.Ins.grow{+e, +c2} hv0:
      +hvc = K.and.r(Nt.Exp.is_valid(e, k_n), Nt.Ins.is_valid(c2, 1n+k_n, fs, ds, dp), hv0)
      call_arity.exp(e, at, Em.Put.wrap(Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(lv, Em.Ins.put(c2, U32.inc(lv), at)))}), n, cn, hm,
        call_arity.ins(c2, U32.inc(lv), 1n+k_n, at, n, cn, fs, ds, dp, w, hm, hg, hw, hvc))
    case Nt.Ins.flat_get{+e, +c2} hv0:
      +hvc = K.and.r(Nt.Exp.is_valid(e, k_n), Nt.Ins.is_valid(c2, 1n+k_n, fs, ds, dp), hv0)
      call_arity.exp(e, at, Em.Put.wrap(Con{Em.Instr.flat_load{}, Em.Put.set(lv, Em.Ins.put(c2, U32.inc(lv), at))}), n, cn, hm,
        call_arity.ins(c2, U32.inc(lv), 1n+k_n, at, n, cn, fs, ds, dp, w, hm, hg, hw, hvc))
    case Nt.Ins.flat_set{+a, +e, +c2} hv0:
      +hvc = K.and.r(Nt.Exp.is_valid(a, k_n) && Nt.Exp.is_valid(e, k_n), Nt.Ins.is_valid(c2, k_n, fs, ds, dp), hv0)
      +after: Is() = Con{Em.Instr.flat_store{}, Em.Ins.put(c2, lv, at)}
      call_arity.exp(a, at, Em.Put.wrap(Em.Exp.put(e, at, after)), n, cn, hm,
        call_arity.exp(e, at, after, n, cn, hm, call_arity.ins(c2, lv, k_n, at, n, cn, fs, ds, dp, w, hm, hg, hw, hvc)))
    case Nt.Ins.flat_grow{+e, +c2} hv0:
      +hvc = K.and.r(Nt.Exp.is_valid(e, k_n), Nt.Ins.is_valid(c2, 1n+k_n, fs, ds, dp), hv0)
      call_arity.exp(e, at, Em.Put.wrap(Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(lv, Em.Ins.put(c2, U32.inc(lv), at)))}), n, cn, hm,
        call_arity.ins(c2, U32.inc(lv), 1n+k_n, at, n, cn, fs, ds, dp, w, hm, hg, hw, hvc))
    case Nt.Ins.jump{+f, +es} hv0:
      (hfuns, (_, hbelow)) = hg
      +len = List.length(&2, Nt.Exp, es)
      +ves = Nt.Exp.all_valid(es, k_n)
      +vin = Nt.Fun.is_in(fs, f, len)
      +hin = K.and.r(ves, vin, K.and.l(ves && vin, Nat.is_le(Nt.Fn.depth(f, ds), dp), hv0))
      +esig = typed.sig(f, len, n, cn, Fi.funs(fs, f, len, Ad.Cx{cn, n, Ad.Lim.none{}}, hfuns, hin))
      +hkw = fun_in.below(fs, f, len, w, hin, hbelow)
      +har = ty.arity_eq_of(V.Cn.sig(cn, Wd.Jump.idx(f, n)), len, w, esig, hkw, hw)
      call_arity.hp_save(Em.At.hp(at), Em.Exp.puts(es, at, Con{Em.Instr.jump{f, U32.from_nat(len)}, Nil{}}), n, cn,
        call_arity.exps(es, at, Con{Em.Instr.jump{f, U32.from_nat(len)}, Nil{}}, n, cn, hm,
          K.and.i(Wd.Ty.arity_eq(V.Cn.sig(cn, Wd.Jump.idx(f, n)), U32.from_nat(len)), True{}, har, {==})))
    case Nt.Ins.goto{+e, +es} hv0:
      (_, (_, hbelow)) = hg
      +len = List.length(&2, Nt.Exp, es)
      +ve = Nt.Exp.is_valid(e, k_n)
      +ves = Nt.Exp.all_valid(es, k_n)
      +vtk = Nt.Fun.any_takes(fs, len)
      +htk = K.and.r(ve && ves, vtk, K.and.l(ve && ves && vtk, Nat.is_le(Nt.Call.limit(), dp), hv0))
      +hkw = Fi.takes(fs, len, w, htk, hbelow)
      +hge2 = type_words.ge2(len, w, hkw, hw)
      +after: Is() = Em.Exp.put(e, at, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(len)}, Nil{}}))
      call_arity.hp_save(Em.At.hp(at), Em.Exp.puts(es, at, after), n, cn,
        call_arity.exps(es, at, after, n, cn, hm,
          call_arity.exp(e, at, Em.Put.wrap(Con{Em.Instr.goto{Em.Type.words(len)}, Nil{}}), n, cn, hm,
            K.and.i(U32.is_le(2, Em.Type.words(len)), True{}, hge2, {==}))))
    case Nt.Ins.ret{+e} _:
      call_arity.hp_save(Em.At.hp(at), Em.Exp.put(e, at, Nil{}), n, cn, call_arity.exp(e, at, Nil{}, n, cn, hm, {==}))
    case Nt.Ins.trap{} _: {==}

def call_arity.fun_body(r: Em.Seen, +ty: U32, +k_n: Nat, +c: Nt.Ins, +n: Nu.Nums, +cn: V.Cn, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +dp: Nat, +w: Nat,
  +hm: Nu.Made(n), +hg: Co.Good(fs, Ad.Cx{cn, n, Ad.Lim.none{}}, w), +hw: {Nat.is_le(w, Nt.Fun.limit()) == True{} : Bool},
  +hv: {Nt.Ins.is_valid(c, k_n, fs, ds, dp) == True{} : Bool}) ->
  {Wd.CallArityOk(Wd.Body.xs(Em.Fun.body(r, ty, U32.from_nat(k_n), c)), n, cn) == True{} : Bool}:
  match r:
    case Em.Seen{+m, False{}}: call_arity.ins(c, U32.from_nat(k_n), k_n, Em.At{m, Em.Hp.global{}}, n, cn, fs, ds, dp, w, hm, hg, hw, hv)
    case Em.Seen{+m, True{}}: call_arity.ins(c, U32.from_nat(k_n), k_n, Em.At{m, Em.Hp.local{U32.inc(m), 0}}, n, cn, fs, ds, dp, w, hm, hg, hw, hv)

# ---------------------------------------------------------------------------
# 5. Arithmetic bounds & SlotsInv from Sl.Good
# ---------------------------------------------------------------------------

def spills_of.le_self.if(lt: Bool, +a: U32, elt: {U32.is_lt(8, a) == lt : Bool}) ->
  {U32.is_le(Ob.If.u32(lt, u => U32.sub(a, 8), u => 0), a) == True{} : Bool}:
  match lt elt:
    case False{} _: Sm.u32.zero_le(a)
    case True{} e0: Xs.u32.sub.le_self(a, 8, Wd.u32.lt.to_le(8, a, e0))

def spills_of.le_self(+a: U32) -> {U32.is_le(Ob.Spills.of(a), a) == True{} : Bool}:
  spills_of.le_self.if(U32.is_lt(8, a), a, {==})

def u32.const_add2_eq(+a: U32, +b: U32,
  hnc: {H.carry(2, a) == False{} : Bool},
  heq: {U32.add(2, a) == b : U32}) ->
  {U32.to_nat(b) == 2n+U32.to_nat(a) : Nat}:
  %heq : {U32.to_nat(_) == 2n+U32.to_nat(a) : Nat}
  Sm.u32.add.to_nat_u32(2, a, hnc)

def u32.add_const_lt(+a: U32, +b: U32, +c: U32,
  hnc: {H.carry(a, b) == False{} : Bool},
  hlt: {U32.is_lt(U32.add(a, b), c) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(U32.to_nat(a), U32.to_nat(b)), U32.to_nat(c)) == True{} : Bool}:
  %Sm.u32.add.to_nat_u32(a, b, hnc) : {Nat.is_lt(_, U32.to_nat(c)) == True{} : Bool}
  %Wd.u32.lt.to_nat_eq(U32.add(a, b), c) : {_ == True{} : Bool}
  hlt

def limit_lt_32770(+k: Nat, +hkl: {Nat.is_lt(k, Nt.Fun.limit()) == True{} : Bool}) ->
  {U32.is_lt(U32.from_nat(2n+k), 32770) == True{} : Bool}:
  +hf2k: {N.fits(32n, 2n+k) == True{} : Bool} =
    N.fits.le(32n, 2n+k, 2n+Nt.Fun.limit(), K.lt.weak(k, Nt.Fun.limit(), hkl), Va.limit.fits())
  +e32770: {U32.to_nat(32770) == 2n+Nt.Fun.limit() : Nat} = u32.const_add2_eq(32768, 32770, {==}, {==})
  %Equal.sym(Bool, U32.is_lt(U32.from_nat(2n+k), 32770), Nat.is_lt(U32.to_nat(U32.from_nat(2n+k)), U32.to_nat(32770)), Wd.u32.lt.to_nat_eq(U32.from_nat(2n+k), 32770)) : {_ == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(2n+k)), 2n+k, I.to.from(2n+k, hf2k)) : {Nat.is_lt(_, U32.to_nat(32770)) == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(32770), 2n+Nt.Fun.limit(), e32770) : {Nat.is_lt(2n+k, _) == True{} : Bool}
  hkl

def ctx_bounds.of_u32_bound(+a: U32, +b: U32, +k: Nat, +ps: U32, +lim_k: U32, +lim_ps: U32, +cap: U32,
  +hsum_le: {Nat.is_le(Nat.add(U32.to_nat(a), U32.to_nat(b)), Nat.add(2n+k, U32.to_nat(ps))) == True{} : Bool},
  +hk_lt: {U32.is_lt(U32.from_nat(2n+k), lim_k) == True{} : Bool},
  +hfk: {N.fits(32n, 2n+k) == True{} : Bool},
  +hps_lt: {U32.is_lt(ps, lim_ps) == True{} : Bool},
  +hnc_lim: {H.carry(lim_k, lim_ps) == False{} : Bool},
  +hlim_lt: {U32.is_lt(U32.add(lim_k, lim_ps), cap) == True{} : Bool}) ->
  K.P2({H.carry(a, b) == False{} : Bool},
  K.P2({U32.is_lt(U32.add(a, b), cap) == True{} : Bool},
       {U32.is_lt(a, cap) == True{} : Bool})):
  +hk_nat: {Nat.is_le(2n+k, U32.to_nat(lim_k)) == True{} : Bool} =
    K.lt.weak(2n+k, U32.to_nat(lim_k),
      (%I.to.from(2n+k, hfk) : {Nat.is_lt(_, U32.to_nat(lim_k)) == True{} : Bool};
       %Wd.u32.lt.to_nat_eq(U32.from_nat(2n+k), lim_k) : {_ == True{} : Bool}; hk_lt))
  +hps_nat: {Nat.is_le(U32.to_nat(ps), U32.to_nat(lim_ps)) == True{} : Bool} =
    K.lt.weak(U32.to_nat(ps), U32.to_nat(lim_ps), (%Wd.u32.lt.to_nat_eq(ps, lim_ps) : {_ == True{} : Bool}; hps_lt))
  +hsum_lim: {Nat.is_le(Nat.add(U32.to_nat(a), U32.to_nat(b)), Nat.add(U32.to_nat(lim_k), U32.to_nat(lim_ps))) == True{} : Bool} =
    K.le.trans(Nat.add(U32.to_nat(a), U32.to_nat(b)), Nat.add(2n+k, U32.to_nat(ps)), Nat.add(U32.to_nat(lim_k), U32.to_nat(lim_ps)),
      hsum_le, nat.le.add_both(2n+k, U32.to_nat(lim_k), U32.to_nat(ps), U32.to_nat(lim_ps), hk_nat, hps_nat))
  +hbig_lt: {Nat.is_lt(Nat.add(U32.to_nat(lim_k), U32.to_nat(lim_ps)), U32.to_nat(cap)) == True{} : Bool} =
    u32.add_const_lt(lim_k, lim_ps, cap, hnc_lim, hlim_lt)
  +hsum: {Nat.is_lt(Nat.add(U32.to_nat(a), U32.to_nat(b)), U32.to_nat(cap)) == True{} : Bool} =
    K.le.lt(Nat.add(U32.to_nat(a), U32.to_nat(b)), U32.to_nat(cap),
      K.le.trans(1n+Nat.add(U32.to_nat(a), U32.to_nat(b)), 1n+Nat.add(U32.to_nat(lim_k), U32.to_nat(lim_ps)), U32.to_nat(cap),
        hsum_lim, K.lt.le(Nat.add(U32.to_nat(lim_k), U32.to_nat(lim_ps)), U32.to_nat(cap), hbig_lt)))
  +hfsum: {N.fits(32n, Nat.add(U32.to_nat(a), U32.to_nat(b))) == True{} : Bool} =
    N.fits.le(32n, Nat.add(U32.to_nat(a), U32.to_nat(b)), U32.to_nat(cap), K.lt.weak(Nat.add(U32.to_nat(a), U32.to_nat(b)), U32.to_nat(cap), hsum), NN.to.fits(cap))
  +hnc: {H.carry(a, b) == False{} : Bool} = Sm.u32.fits.carry_u32(a, b, hfsum)
  +eadd: {U32.to_nat(U32.add(a, b)) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat} = Sm.u32.add.to_nat_u32(a, b, hnc)
  +hlt_ab: {U32.is_lt(U32.add(a, b), cap) == True{} : Bool} =
    (%Equal.sym(Bool, U32.is_lt(U32.add(a, b), cap), Nat.is_lt(U32.to_nat(U32.add(a, b)), U32.to_nat(cap)), Wd.u32.lt.to_nat_eq(U32.add(a, b), cap)) : {_ == True{} : Bool};
     %Equal.sym(Nat, U32.to_nat(U32.add(a, b)), Nat.add(U32.to_nat(a), U32.to_nat(b)), eadd) : {Nat.is_lt(_, U32.to_nat(cap)) == True{} : Bool}; hsum)
  +hlt_a: {U32.is_lt(a, cap) == True{} : Bool} = Op.u32.le_lt_lt(a, U32.add(a, b), cap, Op.u32.ge.to_le(U32.add(a, b), a, XMm.u32.add.ge_l(a, b, hnc)), hlt_ab)
  (hnc, (hlt_ab, hlt_a))

def add2.ne_bounds(+k: Nat, +hkl: {Nat.is_lt(k, Nt.Fun.limit()) == True{} : Bool}) ->
  K.P2({U32.is_eq(U32.add(2, U32.from_nat(k)), 4294967295) == False{} : Bool},
  K.P2({U32.is_zero(U32.add(2, U32.from_nat(k))) == False{} : Bool},
       {U32.is_eq(U32.add(2, U32.from_nat(k)), 1) == False{} : Bool})):
  +hf2k: {N.fits(32n, 2n+k) == True{} : Bool} =
    N.fits.le(32n, 2n+k, 2n+Nt.Fun.limit(), K.lt.weak(k, Nt.Fun.limit(), hkl), Va.limit.fits())
  +e2k: {U32.add(2, U32.from_nat(k)) == U32.from_nat(2n+k) : U32} = Fi.type.nat(k)
  +hlt32770: {U32.is_lt(U32.from_nat(2n+k), 32770) == True{} : Bool} = limit_lt_32770(k, hkl)
  +hlt_max: {U32.is_lt(U32.add(2, U32.from_nat(k)), 4294967295) == True{} : Bool} =
    (%Equal.sym(U32, U32.add(2, U32.from_nat(k)), U32.from_nat(2n+k), e2k) : {U32.is_lt(_, 4294967295) == True{} : Bool};
     Q.lt.trans(U32.from_nat(2n+k), 32770, 4294967295, hlt32770, {==}))
  +hgt1: {U32.is_lt(1, U32.add(2, U32.from_nat(k))) == True{} : Bool} =
    (%Equal.sym(U32, U32.add(2, U32.from_nat(k)), U32.from_nat(2n+k), e2k) : {U32.is_lt(1, _) == True{} : Bool};
     %Equal.sym(Bool, U32.is_lt(1, U32.from_nat(2n+k)), Nat.is_lt(1n, U32.to_nat(U32.from_nat(2n+k))), Wd.u32.lt.to_nat_eq(1, U32.from_nat(2n+k))) : {_ == True{} : Bool};
     %Equal.sym(Nat, U32.to_nat(U32.from_nat(2n+k)), 2n+k, I.to.from(2n+k, hf2k)) : {Nat.is_lt(1n, _) == True{} : Bool}; {==})
  +hgt0: {U32.is_lt(0, U32.add(2, U32.from_nat(k))) == True{} : Bool} = Q.lt.trans(0, 1, U32.add(2, U32.from_nat(k)), {==}, hgt1)
  (Op.u32.lt.ne(U32.add(2, U32.from_nat(k)), 4294967295, hlt_max),
   (u32.eq.false_of_lt(0, U32.add(2, U32.from_nat(k)), hgt0),
    u32.eq.false_of_lt(1, U32.add(2, U32.from_nat(k)), hgt1)))

def fn.xs(f: F.Fn) -> List<&2, C.As>:
  match f:
    case F.Fn{_, _, xs}: xs

def body_xs.eq(b: Em.Body) -> {Wd.Body.xs(b) == Bo.Body.xs(b) : Is()}:
  match b:
    case Em.Body{_, _, _}: {==}

def binds.eq(c: Nt.Ins) -> {Lc.Ins.binds(c) == Co.Ins.binds(c) : Nat}:
  match c:
    case Nt.Ins.let{_, +c2}: Equal.cong(Nat, Nat, z => 1n+z, Lc.Ins.binds(c2), Co.Ins.binds(c2), binds.eq(c2))
    case Nt.Ins.if{_, _, _, +h, +m}:
      Equal.trans(Nat, Nat.add(Lc.Ins.binds(h), Lc.Ins.binds(m)), Nat.add(Co.Ins.binds(h), Lc.Ins.binds(m)), Nat.add(Co.Ins.binds(h), Co.Ins.binds(m)),
        Equal.cong(Nat, Nat, z => Nat.add(z, Lc.Ins.binds(m)), Lc.Ins.binds(h), Co.Ins.binds(h), binds.eq(h)),
        Equal.cong(Nat, Nat, z => Nat.add(Co.Ins.binds(h), z), Lc.Ins.binds(m), Co.Ins.binds(m), binds.eq(m)))
    case Nt.Ins.cell{_, _, +c2}: Equal.cong(Nat, Nat, z => 1n+z, Lc.Ins.binds(c2), Co.Ins.binds(c2), binds.eq(c2))
    case Nt.Ins.call{_, _, +c2}: Equal.cong(Nat, Nat, z => 1n+z, Lc.Ins.binds(c2), Co.Ins.binds(c2), binds.eq(c2))
    case Nt.Ins.fix{_, _, _, _, _, _, +c2}: Equal.cong(Nat, Nat, z => 1n+z, Lc.Ins.binds(c2), Co.Ins.binds(c2), binds.eq(c2))
    case Nt.Ins.store{_, _, _, +c2}: binds.eq(c2)
    case Nt.Ins.set{_, _, +c2}: binds.eq(c2)
    case Nt.Ins.put{_, _, _, +c2}: binds.eq(c2)
    case Nt.Ins.grow{_, +c2}: Equal.cong(Nat, Nat, z => 1n+z, Lc.Ins.binds(c2), Co.Ins.binds(c2), binds.eq(c2))
    case Nt.Ins.flat_get{_, +c2}: Equal.cong(Nat, Nat, z => 1n+z, Lc.Ins.binds(c2), Co.Ins.binds(c2), binds.eq(c2))
    case Nt.Ins.flat_set{_, _, +c2}: binds.eq(c2)
    case Nt.Ins.flat_grow{_, +c2}: Equal.cong(Nat, Nat, z => 1n+z, Lc.Ins.binds(c2), Co.Ins.binds(c2), binds.eq(c2))
    case Nt.Ins.jump{_, _}: {==}
    case Nt.Ins.goto{_, _}: {==}
    case Nt.Ins.ret{_}: {==}
    case Nt.Ins.trap{}: {==}

def fn_valid.to_typed(+f: F.Fn, +cn: V.Cn, +n_par: Nat, +tw: Bool,
  +et: {V.Cn.type(cn, F.Fn.type(f)) == Some{It.Ty{n_par, tw}} : Maybe<&2, It.Ty>},
  hv: {Mv.Fn.valid(f, cn) == True{} : Bool}) ->
  Sigma<&2, &2, T.Out, tout => {T.As.typed(fn.xs(f), cn, tw, Nil{}) == Some{tout} : Maybe<&2, T.Out>}>:
  match f et hv:
    case F.Fn{+ty, +ls, +cs} et0 hv0:
      +hsig: {Mv.Sig.valid(Some{It.Ty{n_par, tw}}, ls, cs, cn) == True{} : Bool} =
        (%et0 : {Mv.Sig.valid(_, ls, cs, cn) == True{} : Bool}; hv0)
      +hv1: {Mv.Code.valid(cs, cn, tw, Nat.add(n_par, Mv.Locals.count(ls))) == True{} : Bool} =
        K.and.r(Mv.Locals.fine(ls, tw), Mv.Code.valid(cs, cn, tw, Nat.add(n_par, Mv.Locals.count(ls))), hsig)
      +he1 = K.and.l(T.Ends.one(T.As.typed(cs, cn, tw, Nil{}), tw), T.As.seen(cs, cn, Nat.add(n_par, Mv.Locals.count(ls))), hv1)
      Sm.ends_one.some(Sigma<&2, &2, T.Out, tout => {T.As.typed(cs, cn, tw, Nil{}) == Some{tout} : Maybe<&2, T.Out>}>,
        T.As.typed(cs, cn, tw, Nil{}), tw, he1, +tout => etout => (tout, etout))

def body.eta(b: Em.Body) -> {Em.Body{Wd.Body.t(b), Wd.Body.ls(b), Wd.Body.xs(b)} == b : Em.Body}:
  match b:
    case Em.Body{_, _, _}: {==}

def body.xs_low(b: Em.Body, -n: Nu.Nums) -> {fn.xs(Lo.Low.fn(b, n)) == Lo.Low.code(Wd.Body.xs(b), n) : List<&2, C.As>}:
  match b:
    case Em.Body{_, _, _}: {==}

def body.ty_low(b: Em.Body, -n: Nu.Nums) -> {F.Fn.type(Lo.Low.fn(b, n)) == Wd.Body.t(b) : U32}:
  match b:
    case Em.Body{_, _, _}: {==}

def ctx_bounds.use(R: Type, +a: U32, +b: U32,
  p: K.P2({H.carry(a, b) == False{} : Bool}, K.P2({U32.is_lt(U32.add(a, b), 4294967294) == True{} : Bool}, {U32.is_lt(a, 4294967294) == True{} : Bool})),
  k: {H.carry(a, b) == False{} : Bool} -> {U32.is_lt(U32.add(a, b), 4294967294) == True{} : Bool} -> {U32.is_lt(a, 4294967294) == True{} : Bool} -> R) -> R:
  (hnc, (hlt_ab, hlt_a)) = p
  k(hnc, hlt_ab, hlt_a)

def add2.ne_bounds.use(R: Type, +k: Nat,
  p: K.P2({U32.is_eq(U32.add(2, U32.from_nat(k)), 4294967295) == False{} : Bool}, K.P2({U32.is_zero(U32.add(2, U32.from_nat(k))) == False{} : Bool}, {U32.is_eq(U32.add(2, U32.from_nat(k)), 1) == False{} : Bool})),
  f: {U32.is_eq(U32.add(2, U32.from_nat(k)), 4294967295) == False{} : Bool} -> {U32.is_zero(U32.add(2, U32.from_nat(k))) == False{} : Bool} -> {U32.is_eq(U32.add(2, U32.from_nat(k)), 1) == False{} : Bool} -> R) -> R:
  (h1, (h2, h3)) = p
  f(h1, h2, h3)

def fn_valid.to_typed.use(R: Type, +f: F.Fn, +cn: V.Cn, +tw: Bool,
  p: Sigma<&2, &2, T.Out, tout => {T.As.typed(fn.xs(f), cn, tw, Nil{}) == Some{tout} : Maybe<&2, T.Out>}>,
  k: @+tout: T.Out -> {T.As.typed(fn.xs(f), cn, tw, Nil{}) == Some{tout} : Maybe<&2, T.Out>} -> R) -> R:
  (+tout, et) = p
  k(tout, et)

def all_at.use(R: Type, +d: Nt.Fun, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +w: Nat,
  p: K.P2({Nt.Fun.all_valid([d], fs, ds) == True{} : Bool}, {Fi.Below([d], w) == True{} : Bool}),
  k: {Nt.Fun.all_valid([d], fs, ds) == True{} : Bool} -> {Fi.Below([d], w) == True{} : Bool} -> R) -> R:
  (hd, hbd) = p
  k(hd, hbd)

def slot_inv.fun(d: Nt.Fun, +fs: List<&2, Nt.Fun>, +cn: V.Cn, +n: Nu.Nums, +ds: List<&2, Nat>, +w: Nat,
  +hh: Bo.Here(cn, n, fs, w), +hw: {Nat.is_le(w, Nt.Fun.limit()) == True{} : Bool},
  +hd: {Nt.Fun.all_valid([d], fs, ds) == True{} : Bool}, +hb: {Fi.Below([d], w) == True{} : Bool},
  +hps: {Sl.Body.ps_ok(Em.Fun.put(d)) == True{} : Bool}) ->
  Wd.SlotInv(Sl.Slot.fun{d}, n, cn):
  match d hd hb hps:
    case Nt.Fun{+f, +k, +c} hd0 hb0 hps0:
      (hmade, (_, hgood)) = hh
      +dp = Nt.Fn.depth(f, ds)
      +h1 = K.and.l(Nat.is_lt(k, Nt.Fun.limit()) && Nt.Ins.is_valid(c, k, fs, ds, dp), True{}, hd0)
      +hkl = K.and.l(Nat.is_lt(k, Nt.Fun.limit()), Nt.Ins.is_valid(c, k, fs, ds, dp), h1)
      +hv = K.and.r(Nat.is_lt(k, Nt.Fun.limit()), Nt.Ins.is_valid(c, k, fs, ds, dp), h1)
      +hkw = K.and.l(Nat.is_lt(k, w), True{}, hb0)
      +ty = Em.Type.words(k)
      +ht = Bo.here.type(cn, n, fs, w, k, hh, hkw)
      +b = Em.Fun.put(Nt.Fun{f, k, c})
      +xs = Wd.Body.xs(b)
      +exs_bo: {xs == Bo.Body.xs(b) : Is()} = body_xs.eq(b)
      +hps_bo: {U32.is_lt(Ob.Depth.ps(Ob.Code.depth(Bo.Body.xs(b), Ob.Depth{0, 0, 0})), 2147483648) == True{} : Bool} =
        (%Wo.ps_ok.eq(b) : {_ == True{} : Bool}; hps0)
      +hps_xs: {U32.is_lt(Ob.Depth.ps(Ob.Code.depth(xs, Ob.Depth{0, 0, 0})), 2147483648) == True{} : Bool} =
        (%Equal.sym(Is(), xs, Bo.Body.xs(b), exs_bo) : {U32.is_lt(Ob.Depth.ps(Ob.Code.depth(_, Ob.Depth{0, 0, 0})), 2147483648) == True{} : Bool}; hps_bo)
      +binds_c = Co.Ins.binds(c)
      +ebinds: {Lc.Ins.binds(c) == binds_c : Nat} = binds.eq(c)
      +x_nat = Nat.add(binds_c, k)
      +hlc_le_x: {Nat.is_le(Nat.add(Lc.Ins.binds(c), k), x_nat) == True{} : Bool} =
        (%Equal.sym(Nat, Lc.Ins.binds(c), binds_c, ebinds) : {Nat.is_le(Nat.add(_, k), x_nat) == True{} : Bool}; K.le.refl(x_nat))
      +fb = Wo.few.ps(c, k, ty, cn, n, fs, ds, dp, w, hh, hv, hps_bo)
      +m_nat = Lc.Last(c, k, 0n)
      +z_nat = Nat.add(binds_c, 2n+k)
      +fz = Bo.fits.sum(binds_c, 2n+k, 31n, fb, Bo.words.fit(k, hkl))
      +ml = Lc.last.le(c, k, 0n, x_nat, hlc_le_x, K.le.of_zero(x_nat))
      +fm: {N.fits(32n, 2n+m_nat) == True{} : Bool} =
        N.fits.le(32n, 2n+m_nat, z_nat, (%Equal.sym(Nat, z_nat, 2n+x_nat, Bo.two(binds_c, k)) : {Nat.is_le(2n+m_nat, _) == True{} : Bool}; ml), fz)
      +fx: {N.fits(32n, x_nat) == True{} : Bool} =
        N.fits.le(32n, x_nat, z_nat, (%Equal.sym(Nat, z_nat, 2n+x_nat, Bo.two(binds_c, k)) : {Nat.is_le(x_nat, _) == True{} : Bool}; K.le.succ(x_nat, 1n+x_nat, K.le.succ(x_nat, x_nat, K.le.refl(x_nat)))), fz)
      +eseen: {Em.Ins.seen(c, U32.from_nat(k), Em.Seen{0, False{}}) == Em.Seen{U32.from_nat(m_nat), Lc.Cells(c, False{})} : Em.Seen} =
        Lc.count(c, k, 0n, False{}, x_nat, hlc_le_x, K.le.of_zero(x_nat), fx)
      +ebody: {b == Em.Fun.body(Em.Seen{U32.from_nat(m_nat), Lc.Cells(c, False{})}, ty, U32.from_nat(k), c) : Em.Body} =
        Equal.cong(Em.Seen, Em.Body, r => Em.Fun.body(r, ty, U32.from_nat(k), c), Em.Ins.seen(c, U32.from_nat(k), Em.Seen{0, False{}}), Em.Seen{U32.from_nat(m_nat), Lc.Cells(c, False{})}, eseen)
      +hfine = Bo.body.if(Lc.Cells(c, False{}), c, k, m_nat, ty, cn, n, fs, ds, dp, w, hh, hv, ht, {==}, {==}, fm, Lc.last.n(c, k, 0n))
      +hval: {Mv.Fn.valid(Lo.Low.fn(b, n), cn) == True{} : Bool} =
        (%Equal.sym(Em.Body, b, Em.Fun.body(Em.Seen{U32.from_nat(m_nat), Lc.Cells(c, False{})}, ty, U32.from_nat(k), c), ebody) : {Mv.Fn.valid(Lo.Low.fn(_, n), cn) == True{} : Bool};
         K.p2.fst({Mv.Fn.valid(Lo.Low.fn(Em.Fun.body(Em.Seen{U32.from_nat(m_nat), Lc.Cells(c, False{})}, ty, U32.from_nat(k), c), n), cn) == True{} : Bool},
                  {F.Fn.ok(Lo.Low.fn(Em.Fun.body(Em.Seen{U32.from_nat(m_nat), Lc.Cells(c, False{})}, ty, U32.from_nat(k), c), n)) == True{} : Bool}, hfine))
      +hdef: {Wd.DefInit(xs, Wd.Slot.init_mask(Sl.Slot.fun{Nt.Fun{f, k, c}})) == True{} : Bool} =
        (%Equal.sym(Em.Seen, Em.Ins.seen(c, U32.from_nat(k), Em.Seen{0, False{}}), Em.Seen{U32.from_nat(m_nat), Lc.Cells(c, False{})}, eseen) :
          {Wd.DefInit(Wd.Body.xs(Em.Fun.body(_, ty, U32.from_nat(k), c)), Wd.InitMask{U32.from_nat(k), Wd.Seen.locals(_), False{}, False{}}) == True{} : Bool};
         def_init.fun_body(Lc.Cells(c, False{}), c, k, m_nat, ty, fs, ds, dp, fm, {==}, hv))
      +hca: {Wd.CallArityOk(xs, n, cn) == True{} : Bool} =
        call_arity.fun_body(Em.Ins.seen(c, U32.from_nat(k), Em.Seen{0, False{}}), ty, k, c, n, cn, fs, ds, dp, w, hmade, hgood, hw, hv)
      +et_b: {Wd.Body.t(b) == ty : U32} = Sm.fun_body.t_eq(Em.Ins.seen(c, U32.from_nat(k), Em.Seen{0, False{}}), ty, U32.from_nat(k), c)
      +els_b: {Wd.Body.ls(b) == Some{U32.add(2, U32.sub(U32.from_nat(m_nat), U32.from_nat(k)))} : Maybe<&2, U32>} =
        Equal.trans(Maybe<&2, U32>, Wd.Body.ls(b), Some{U32.add(2, U32.sub(Wd.Seen.locals(Em.Ins.seen(c, U32.from_nat(k), Em.Seen{0, False{}})), U32.from_nat(k)))},
          Some{U32.add(2, U32.sub(U32.from_nat(m_nat), U32.from_nat(k)))},
          Sm.fun_body.ls_eq(Em.Ins.seen(c, U32.from_nat(k), Em.Seen{0, False{}}), ty, U32.from_nat(k), c),
          Equal.cong(Em.Seen, Maybe<&2, U32>, r => Some{U32.add(2, U32.sub(Wd.Seen.locals(r), U32.from_nat(k)))}, Em.Ins.seen(c, U32.from_nat(k), Em.Seen{0, False{}}), Em.Seen{U32.from_nat(m_nat), Lc.Cells(c, False{})}, eseen))
      add2.ne_bounds.use(Wd.SlotInv(Sl.Slot.fun{Nt.Fun{f, k, c}}, n, cn), k, add2.ne_bounds(k, hkl), hne_max => hne0 => hne1 =>
        +earity: {Ob.Body.arity(Wd.Body.t(b)) == U32.from_nat(k) : U32} =
          Equal.trans(U32, Ob.Body.arity(Wd.Body.t(b)), Ob.Body.arity(ty), U32.from_nat(k),
            Equal.cong(U32, U32, z => Ob.Body.arity(z), Wd.Body.t(b), ty, et_b),
            Sm.body_arity.of_add2(U32.from_nat(k), hne_max, hne0, hne1))
        +l_u32 = U32.add(2, U32.sub(U32.from_nat(m_nat), U32.from_nat(k)))
        +hfk: {N.fits(32n, k) == True{} : Bool} = N.fits.le(32n, k, Nt.Fun.limit(), K.lt.weak(k, Nt.Fun.limit(), hkl), Fn.limit.fits())
        +edecl: {Nat.add(k, U32.to_nat(l_u32)) == 2n+m_nat : Nat} = Bo.declared(m_nat, k, Lc.last.n(c, k, 0n), fm)
        +ctx_m = Op.Ctx.m(Wd.Body.ctx(b))
        +ectx_m: {ctx_m == U32.add(U32.from_nat(k), l_u32) : U32} =
          (%body.eta(b) :
            {Op.Ctx.m(Wd.Body.ctx(_)) == U32.add(U32.from_nat(k), l_u32) : U32};
           %Equal.sym(U32, Ob.Body.arity(Wd.Body.t(b)), U32.from_nat(k), earity) : {Ob.Locals.total(_, Wd.Body.ls(b)) == U32.add(U32.from_nat(k), l_u32) : U32};
           %Equal.sym(Maybe<&2, U32>, Wd.Body.ls(b), Some{l_u32}, els_b) : {Ob.Locals.total(U32.from_nat(k), _) == U32.add(U32.from_nat(k), l_u32) : U32}; {==})
        +hnc_kl: {H.carry(U32.from_nat(k), l_u32) == False{} : Bool} =
          Sm.u32.fits.carry_u32(U32.from_nat(k), l_u32,
            (%Equal.sym(Nat, U32.to_nat(U32.from_nat(k)), k, I.to.from(k, hfk)) : {N.fits(32n, Nat.add(_, U32.to_nat(l_u32))) == True{} : Bool};
             %Equal.sym(Nat, Nat.add(k, U32.to_nat(l_u32)), 2n+m_nat, edecl) : {N.fits(32n, _) == True{} : Bool}; fm))
        +em_nat: {U32.to_nat(ctx_m) == 2n+m_nat : Nat} =
          Equal.trans(Nat, U32.to_nat(ctx_m), U32.to_nat(U32.add(U32.from_nat(k), l_u32)), 2n+m_nat,
            Equal.cong(U32, Nat, z => U32.to_nat(z), ctx_m, U32.add(U32.from_nat(k), l_u32), ectx_m),
            Equal.trans(Nat, U32.to_nat(U32.add(U32.from_nat(k), l_u32)), Nat.add(U32.to_nat(U32.from_nat(k)), U32.to_nat(l_u32)), 2n+m_nat,
              Sm.u32.add.to_nat_u32(U32.from_nat(k), l_u32, hnc_kl),
              (%Equal.sym(Nat, U32.to_nat(U32.from_nat(k)), k, I.to.from(k, hfk)) : {Nat.add(_, U32.to_nat(l_u32)) == 2n+m_nat : Nat}; edecl)))
        +em_eq: {U32.to_nat(ctx_m) == Nat.add(U32.to_nat(Ob.Body.arity(Wd.Body.t(b))), Mv.Locals.count(Wd.Body.ls(b))) : Nat} =
          Equal.trans(Nat, U32.to_nat(ctx_m), 2n+m_nat, Nat.add(U32.to_nat(Ob.Body.arity(Wd.Body.t(b))), Mv.Locals.count(Wd.Body.ls(b))),
            em_nat,
            (%Equal.sym(U32, Ob.Body.arity(Wd.Body.t(b)), U32.from_nat(k), earity) : {2n+m_nat == Nat.add(U32.to_nat(_), Mv.Locals.count(Wd.Body.ls(b))) : Nat};
             %Equal.sym(Maybe<&2, U32>, Wd.Body.ls(b), Some{l_u32}, els_b) : {2n+m_nat == Nat.add(U32.to_nat(U32.from_nat(k)), Mv.Locals.count(_)) : Nat};
             %Equal.sym(Nat, U32.to_nat(U32.from_nat(k)), k, I.to.from(k, hfk)) : {2n+m_nat == Nat.add(_, U32.to_nat(l_u32)) : Nat};
             Equal.sym(Nat, Nat.add(k, U32.to_nat(l_u32)), 2n+m_nat, edecl)))
        +et_low: {V.Cn.type(cn, F.Fn.type(Lo.Low.fn(b, n))) == Some{It.Ty{k, True{}}} : Maybe<&2, It.Ty>} =
          (%Equal.sym(U32, F.Fn.type(Lo.Low.fn(b, n)), ty, Equal.trans(U32, F.Fn.type(Lo.Low.fn(b, n)), Wd.Body.t(b), ty, body.ty_low(b, n), et_b)) :
            {V.Cn.type(cn, _) == Some{It.Ty{k, True{}}} : Maybe<&2, It.Ty>}; ht)
        fn_valid.to_typed.use(Wd.SlotInv(Sl.Slot.fun{Nt.Fun{f, k, c}}, n, cn), Lo.Low.fn(b, n), cn, True{},
          fn_valid.to_typed(Lo.Low.fn(b, n), cn, k, True{}, et_low, hval), +tout => etout0 =>
          +etout: {T.As.typed(Lo.Low.code(xs, n), cn, True{}, Nil{}) == Some{tout} : Maybe<&2, T.Out>} =
            (%body.xs_low(b, n) : {T.As.typed(_, cn, True{}, Nil{}) == Some{tout} : Maybe<&2, T.Out>}; etout0)
          +d_end = Ob.Code.depth(xs, Ob.Depth{0, 0, 0})
          +hpks: {Nat.is_le(Nat.add(U32.to_nat(Ob.Depth.peak(d_end)), Ad.Sets(xs)), U32.to_nat(Ob.Depth.ps(d_end))) == True{} : Bool} =
            peak_sets.le_ps(xs, 0, 0, 0, n, cn, True{}, Nil{}, tout, {==}, {==}, {==}, hps_xs, etout, hca)
          +hbinds_sets: {Nat.is_le(binds_c, Ad.Sets(xs)) == True{} : Bool} =
            (%Equal.sym(Is(), xs, Bo.Body.xs(b), exs_bo) : {Nat.is_le(binds_c, Ad.Sets(_)) == True{} : Bool};
             Bo.binds(Em.Ins.seen(c, U32.from_nat(k), Em.Seen{0, False{}}), c, k, ty, cn, n, fs, ds, dp, w, hh, hv, Lc.seen.cells(c, U32.from_nat(k), Em.Seen{0, False{}})))
          +hsp_le_pk: {Nat.is_le(U32.to_nat(Ob.Spills.of(Ob.Depth.peak(d_end))), U32.to_nat(Ob.Depth.peak(d_end))) == True{} : Bool} =
            (%Wd.u32.le.to_nat_eq(Ob.Spills.of(Ob.Depth.peak(d_end)), Ob.Depth.peak(d_end)) : {_ == True{} : Bool}; spills_of.le_self(Ob.Depth.peak(d_end)))
          +hm_le_ks: {Nat.is_le(2n+m_nat, 2n+Nat.add(k, Ad.Sets(xs))) == True{} : Bool} =
            K.le.trans(m_nat, Nat.add(binds_c, k), Nat.add(k, Ad.Sets(xs)), ml,
              (%K.add.comm(k, binds_c) : {Nat.is_le(_, Nat.add(k, Ad.Sets(xs))) == True{} : Bool}; K.le.mono(k, binds_c, Ad.Sets(xs), hbinds_sets)))
          +hs1 = nat.le.add_both(2n+m_nat, 2n+Nat.add(k, Ad.Sets(xs)), U32.to_nat(Ob.Spills.of(Ob.Depth.peak(d_end))), U32.to_nat(Ob.Depth.peak(d_end)), hm_le_ks, hsp_le_pk)
          +erearr: {Nat.add(2n+Nat.add(k, Ad.Sets(xs)), U32.to_nat(Ob.Depth.peak(d_end))) == Nat.add(2n+k, Nat.add(U32.to_nat(Ob.Depth.peak(d_end)), Ad.Sets(xs))) : Nat} =
            Equal.trans(Nat,
              Nat.add(2n+Nat.add(k, Ad.Sets(xs)), U32.to_nat(Ob.Depth.peak(d_end))),
              2n+Nat.add(k, Nat.add(Ad.Sets(xs), U32.to_nat(Ob.Depth.peak(d_end)))),
              Nat.add(2n+k, Nat.add(U32.to_nat(Ob.Depth.peak(d_end)), Ad.Sets(xs))),
              Equal.cong(Nat, Nat, z => 2n+z, Nat.add(Nat.add(k, Ad.Sets(xs)), U32.to_nat(Ob.Depth.peak(d_end))), Nat.add(k, Nat.add(Ad.Sets(xs), U32.to_nat(Ob.Depth.peak(d_end)))),
                K.add.assoc(k, Ad.Sets(xs), U32.to_nat(Ob.Depth.peak(d_end)))),
              Equal.cong(Nat, Nat, z => 2n+Nat.add(k, z), Nat.add(Ad.Sets(xs), U32.to_nat(Ob.Depth.peak(d_end))), Nat.add(U32.to_nat(Ob.Depth.peak(d_end)), Ad.Sets(xs)), K.add.comm(Ad.Sets(xs), U32.to_nat(Ob.Depth.peak(d_end)))))
          +hsum_le1: {Nat.is_le(Nat.add(2n+m_nat, U32.to_nat(Ob.Spills.of(Ob.Depth.peak(d_end)))), Nat.add(2n+k, Nat.add(U32.to_nat(Ob.Depth.peak(d_end)), Ad.Sets(xs)))) == True{} : Bool} =
            (%erearr : {Nat.is_le(Nat.add(2n+m_nat, U32.to_nat(Ob.Spills.of(Ob.Depth.peak(d_end)))), _) == True{} : Bool}; hs1)
          +esp_b: {Op.Ctx.sp(Wd.Body.ctx(b)) == Ob.Spills.of(Ob.Depth.peak(d_end)) : U32} =
            (%body.eta(b) : {Op.Ctx.sp(Wd.Body.ctx(_)) == Ob.Spills.of(Ob.Depth.peak(d_end)) : U32}; {==})
          +hsum_le_ps: {Nat.is_le(Nat.add(U32.to_nat(ctx_m), U32.to_nat(Op.Ctx.sp(Wd.Body.ctx(b)))), Nat.add(2n+k, U32.to_nat(Ob.Depth.ps(d_end)))) == True{} : Bool} =
            (%Equal.sym(Nat, U32.to_nat(ctx_m), 2n+m_nat, em_nat) : {Nat.is_le(Nat.add(_, U32.to_nat(Op.Ctx.sp(Wd.Body.ctx(b)))), Nat.add(2n+k, U32.to_nat(Ob.Depth.ps(d_end)))) == True{} : Bool};
             %Equal.sym(U32, Op.Ctx.sp(Wd.Body.ctx(b)), Ob.Spills.of(Ob.Depth.peak(d_end)), esp_b) : {Nat.is_le(Nat.add(2n+m_nat, U32.to_nat(_)), Nat.add(2n+k, U32.to_nat(Ob.Depth.ps(d_end)))) == True{} : Bool};
             K.le.trans(Nat.add(2n+m_nat, U32.to_nat(Ob.Spills.of(Ob.Depth.peak(d_end)))), Nat.add(2n+k, Nat.add(U32.to_nat(Ob.Depth.peak(d_end)), Ad.Sets(xs))), Nat.add(2n+k, U32.to_nat(Ob.Depth.ps(d_end))),
               hsum_le1, K.le.mono(2n+k, Nat.add(U32.to_nat(Ob.Depth.peak(d_end)), Ad.Sets(xs)), U32.to_nat(Ob.Depth.ps(d_end)), hpks)))
          +hf2k: {N.fits(32n, 2n+k) == True{} : Bool} =
            N.fits.le(32n, 2n+k, 2n+Nt.Fun.limit(), K.lt.weak(k, Nt.Fun.limit(), hkl), Va.limit.fits())
          ctx_bounds.use(Wd.SlotInv(Sl.Slot.fun{Nt.Fun{f, k, c}}, n, cn), ctx_m, Op.Ctx.sp(Wd.Body.ctx(b)),
            ctx_bounds.of_u32_bound(ctx_m, Op.Ctx.sp(Wd.Body.ctx(b)), k, Ob.Depth.ps(d_end), 32770, 2147483648, 4294967294,
              hsum_le_ps, limit_lt_32770(k, hkl), hf2k, hps_xs, {==}, {==}), hnc => hlt_ab => hlt_m =>
            (hps0, (hval, (hdef, (hca, (hnc, (hlt_ab, (hlt_m, em_eq))))))))))

def slot_inv.alloc(+w: Nat, +gs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs(), +n: Nu.Nums,
  +h: {V.Cn.sig(Va.Cn(w, gs, a, r, ns), U32.from_nat(Rt.Rt.alloc())) == Some{It.Ty{1n, True{}}} : Maybe<&2, It.Ty>}) ->
  Wd.SlotInv(Sl.Slot.alloc{}, n, Va.Cn(w, gs, a, r, ns)):
  +cn = Va.Cn(w, gs, a, r, ns)
  +hval = K.p2.fst({Mv.Fn.valid(Lo.Low.fn(Md.Export.alloc(), n), cn) == True{} : Bool}, {F.Fn.ok(Lo.Low.fn(Md.Export.alloc(), n)) == True{} : Bool}, Va.alloc.fine(w, gs, a, r, ns, n, h))
  +hca: {Wd.CallArityOk(Wd.Body.xs(Md.Export.alloc()), n, cn) == True{} : Bool} =
    (%Equal.sym(Maybe<&2, It.Ty>, V.Cn.sig(cn, U32.from_nat(Rt.Rt.alloc())), Some{It.Ty{1n, True{}}}, h) : {Bool.and(Wd.Ty.arity_eq(_, 1), True{}) == True{} : Bool}; {==})
  ({==}, (hval, ({==}, (hca, ({==}, ({==}, ({==}, {==})))))))

def slot_inv.run(+w: Nat, +gs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs(), +n: Nu.Nums,
  +h: {V.Cn.sig(Va.Cn(w, gs, a, r, ns), U32.from_nat(Rt.Rt.run())) == Some{It.Ty{2n, True{}}} : Maybe<&2, It.Ty>}) ->
  Wd.SlotInv(Sl.Slot.run{}, n, Va.Cn(w, gs, a, r, ns)):
  +cn = Va.Cn(w, gs, a, r, ns)
  +hval = K.p2.fst({Mv.Fn.valid(Lo.Low.fn(Md.Export.run(), n), cn) == True{} : Bool}, {F.Fn.ok(Lo.Low.fn(Md.Export.run(), n)) == True{} : Bool}, Va.run.fine(w, gs, a, r, ns, n, h))
  +hca: {Wd.CallArityOk(Wd.Body.xs(Md.Export.run()), n, cn) == True{} : Bool} =
    (%Equal.sym(Maybe<&2, It.Ty>, V.Cn.sig(cn, U32.from_nat(Rt.Rt.run())), Some{It.Ty{2n, True{}}}, h) : {Bool.and(Wd.Ty.arity_eq(_, 2), True{}) == True{} : Bool}; {==})
  ({==}, (hval, ({==}, (hca, ({==}, ({==}, ({==}, {==})))))))

def slot_inv.save(+w: Nat, +gs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs(), +n: Nu.Nums) ->
  Wd.SlotInv(Sl.Slot.save{}, n, Va.Cn(w, gs, a, r, ns)):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))))

def slot_inv.load(+w: Nat, +gs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs(), +n: Nu.Nums) ->
  Wd.SlotInv(Sl.Slot.load{}, n, Va.Cn(w, gs, a, r, ns)):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))))

def slots_inv.go(ss: List<&2, Sl.Slot>, +fs: List<&2, Nt.Fun>, +cn: V.Cn, +n: Nu.Nums, +ds: List<&2, Nat>, +w: Nat,
  hf: Sl.From(ss, fs), +hh: Bo.Here(cn, n, fs, w), +hv: {Nt.Fun.all_valid(fs, fs, ds) == True{} : Bool},
  +hb: {Fi.Below(fs, w) == True{} : Bool}, +hw: {Nat.is_le(w, Nt.Fun.limit()) == True{} : Bool},
  +hps: {Sl.Ps.ok(ss) == True{} : Bool},
  +ha: Wd.SlotInv(Sl.Slot.alloc{}, n, cn), +hr: Wd.SlotInv(Sl.Slot.run{}, n, cn),
  +hs: Wd.SlotInv(Sl.Slot.save{}, n, cn), +hl: Wd.SlotInv(Sl.Slot.load{}, n, cn)) ->
  Wd.SlotsInv(ss, n, cn):
  match ss hf hps:
    case Nil{} _ _: Unit{}
    case Con{Sl.Slot.empty{}, +rest} hf0 hps0:
      (Unit{}, slots_inv.go(rest, fs, cn, n, ds, w, hf0, hh, hv, hb, hw, K.and.r(Sl.Body.ps_ok(Sl.Slot.body(Sl.Slot.empty{})), Sl.Ps.ok(rest), hps0), ha, hr, hs, hl))
    case Con{Sl.Slot.alloc{}, +rest} hf0 hps0:
      (ha, slots_inv.go(rest, fs, cn, n, ds, w, hf0, hh, hv, hb, hw, K.and.r(Sl.Body.ps_ok(Md.Export.alloc()), Sl.Ps.ok(rest), hps0), ha, hr, hs, hl))
    case Con{Sl.Slot.run{}, +rest} hf0 hps0:
      (hr, slots_inv.go(rest, fs, cn, n, ds, w, hf0, hh, hv, hb, hw, K.and.r(Sl.Body.ps_ok(Md.Export.run()), Sl.Ps.ok(rest), hps0), ha, hr, hs, hl))
    case Con{Sl.Slot.save{}, +rest} hf0 hps0:
      (hs, slots_inv.go(rest, fs, cn, n, ds, w, hf0, hh, hv, hb, hw, K.and.r(Sl.Body.ps_ok(Md.Export.save()), Sl.Ps.ok(rest), hps0), ha, hr, hs, hl))
    case Con{Sl.Slot.load{}, +rest} hf0 hps0:
      (hl, slots_inv.go(rest, fs, cn, n, ds, w, hf0, hh, hv, hb, hw, K.and.r(Sl.Body.ps_ok(Md.Export.load()), Sl.Ps.ok(rest), hps0), ha, hr, hs, hl))
    case Con{Sl.Slot.fun{+d}, +rest} hf0 hps0:
      (hin, hfr) = hf0
      (+i, ei) = hin
      +hp1 = K.and.l(Sl.Body.ps_ok(Em.Fun.put(d)), Sl.Ps.ok(rest), hps0)
      +hpr = K.and.r(Sl.Body.ps_ok(Em.Fun.put(d)), Sl.Ps.ok(rest), hps0)
      all_at.use(Wd.SlotsInv(Con{Sl.Slot.fun{d}, rest}, n, cn), d, fs, ds, w, Va.all.at(fs, i, d, fs, ds, w, ei, hv, hb), hd => hbd =>
        (slot_inv.fun(d, fs, cn, n, ds, w, hh, hw, hd, hbd, hp1),
         slots_inv.go(rest, fs, cn, n, ds, w, hfr, hh, hv, hb, hw, hpr, ha, hr, hs, hl)))

def LinkedSlotsInv(l: Sl.Linked) -> Data:
  match l:
    case Sl.Linked{+ss, +n, +w, +a, +r, +ns}:
      Wd.SlotsInv(ss, n, Va.Cn(w, Sl.Slots.fns(ss, n), a, r, ns))

def slots_inv.of_good.go(+ss: List<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +a: Nat, +r: Nat, +ns: Bs(), +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>,
  +h1: Nu.Made(n), +h2: Sl.Placed(fs, ss, n), h3: Sl.From(ss, fs),
  +h6: {N.fits(27n, List.length(&2, Sl.Slot, ss)) == True{} : Bool},
  +h7: {Fi.Below(fs, w) == True{} : Bool},
  +h8: {Nat.is_le(w, Nt.Fun.limit()) == True{} : Bool},
  +h9: {Sl.Ps.ok(ss) == True{} : Bool},
  +v1: {Nt.Fun.all_valid(fs, fs, ds) == True{} : Bool},
  +v3: {Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.alloc()}, 1n) == True{} : Bool},
  +v4: {Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.run()}, 2n) == True{} : Bool}) ->
  Wd.SlotsInv(ss, n, Va.Cn(w, Sl.Slots.fns(ss, n), a, r, ns)):
  +gs = Sl.Slots.fns(ss, n)
  +cn = Va.Cn(w, gs, a, r, ns)
  +cx: Ad.Cx = Ad.Cx{cn, n, Ad.Lim.none{}}
  +ht = Va.types(w, gs, a, r, ns, n, h8)
  +fu = Va.placed(fs, w, ss, a, r, ns, n, ht, h2, h7, h6)
  +hh: Bo.Here(cn, n, fs, w) = (h1, (Va.cn.regs(w, gs, a, r, ns), (fu, (ht, h7))))
  +ha = slot_inv.alloc(w, gs, a, r, ns, n, Fi.funs(fs, Nt.Fn.rt{Rt.Rt.alloc()}, 1n, cx, fu, v3))
  +hr = slot_inv.run(w, gs, a, r, ns, n, Fi.funs(fs, Nt.Fn.rt{Rt.Rt.run()}, 2n, cx, fu, v4))
  +hs = slot_inv.save(w, gs, a, r, ns, n)
  +hl = slot_inv.load(w, gs, a, r, ns, n)
  slots_inv.go(ss, fs, cn, n, ds, w, h3, hh, v1, h7, h8, h9, ha, hr, hs, hl)

def slots_inv.of_good(l: Sl.Linked, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>,
  h: Sl.Good(l, fs), v: Fn.Valid(fs, ds)) -> LinkedSlotsInv(l):
  match l h:
    case Sl.Linked{+ss, +n, +w, +a, +r, +ns} h0:
      (h1, r1) = h0
      (h2, r2) = r1
      (h3, r3) = r2
      (_, r4) = r3
      (_, r5) = r4
      (h6, r6) = r5
      (h7, r7) = r6
      (h8, r8) = r7
      (h9, _) = r8
      (v1, vr) = v
      (v3, v4) = vr
      slots_inv.of_good.go(ss, n, w, a, r, ns, fs, ds, h1, h2, h3, h6, h7, h8, h9, v1, v3, v4)

