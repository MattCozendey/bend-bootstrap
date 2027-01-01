# What a turn of the lane does beyond its rule
# ============================================
#
# For Both of ./lanes_hops.bend. Turn.more of ../../Machine/proofs/host/more.bend reads few words of control: the word 28, and in a helper the words of the registers that Stands names. LEMMA more: when these are the same in the buffers of the model and in those of the lane, then what the turn of the model does beyond its rule the one of the lane does too.
#
# The word 28 is the same in both. The words 34 and 38 are the same only without a host (Pages.like of ./lanes_follow.bend), so a helper must have none (Alone of ./lanes_hops.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Model/impl.bend as Sv
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/like_same.bend as Sa
import ../../Machine/proofs/may_loose.bend as Ls
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/more.bend as Mo
import ../../Machine/proofs/host/sure.bend as Su
import ./lanes_follow.bend as F
import ./lanes_host.bend as Lh
import ./lanes_hops.bend as Ho
import ./lanes_like.bend as L
import ./lanes_now.bend as N
import ./lanes_track.bend as Tr

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

# The registers
# -------------

def Same(+m: Mm.Buffers, +v: Mm.Buffers, +i: U32) -> Data:
  {Me.Read(v, 0, i) == Me.Read(m, 0, i) : Mu()}

# the words of the registers 16 to 19, 21 and 22
def Six(+m: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Same(m, v, 32), Gc.And(Same(m, v, 34), Gc.And(Same(m, v, 36), Same(m, v, 38)))), Gc.And(Same(m, v, 42), Same(m, v, 44)))

def Regs(helper: Bool, +m: Mm.Buffers, +v: Mm.Buffers) -> Data:
  match helper:
    case True{}:
      Six(m, v)
    case False{}:
      Same(m, v, 28)

def lt.no(p: Nat) -> {Nat.is_lt(1n+p, 1n) == False{} : Bool}:
  match p:
    case 0n:
      {==}
    case 1n+_:
      {==}

def Fours(+s: U32) -> Data:
  Gc.Alt({0 == s : U32}, Gc.Alt({1 == s : U32}, Gc.Alt({2 == s : U32}, {3 == s : U32})))

def four.three(n: Nat, +s: U32, e: {U32.from_nat(3n+n) == s : U32}, h: Yes(Nat.is_lt(n, 1n))) -> Fours(s):
  match n e h:
    case 0n e0 _:
      Inr{Inr{Inr{e0}}}
    case 1n+(+p) _ h0:
      K.ff(Fours(s), Equal.trans(Bool, False{}, Nat.is_lt(1n+p, 1n), True{}, Equal.sym(Bool, Nat.is_lt(1n+p, 1n), False{}, lt.no(p)), h0))

def four.two(n: Nat, +s: U32, e: {U32.from_nat(2n+n) == s : U32}, h: Yes(Nat.is_lt(n, 2n))) -> Fours(s):
  match n e h:
    case 0n e0 _:
      Inr{Inr{Inl{e0}}}
    case 1n+(+p) e0 h0:
      four.three(p, s, e0, h0)

def four.one(n: Nat, +s: U32, e: {U32.from_nat(1n+n) == s : U32}, h: Yes(Nat.is_lt(n, 3n))) -> Fours(s):
  match n e h:
    case 0n e0 _:
      Inr{Inl{e0}}
    case 1n+(+p) e0 h0:
      four.two(p, s, e0, h0)

def four.at(n: Nat, +s: U32, e: {U32.from_nat(n) == s : U32}, h: Yes(Nat.is_lt(n, 4n))) -> Fours(s):
  match n e h:
    case 0n e0 _:
      Inl{e0}
    case 1n+(+p) e0 h0:
      four.one(p, s, e0, h0)

def four(+s: U32, +h: Yes(U32.is_lt(s, 4))) -> Gc.Alt({0 == s : U32}, Gc.Alt({1 == s : U32}, Gc.Alt({2 == s : U32}, {3 == s : U32}))):
  four.at(U32.to_nat(s), s, U321.back(s), Q.lt.nat(s, 4, h))

def At(+m: Mm.Buffers, +v: Mm.Buffers, +r: U32) -> Data:
  Same(m, v, U32.shln(r, 1n))

def from.sub(+r: U32, +k: U32, +e: {k == U32.sub(r, 16) : U32}) -> {U32.add(k, 16) == r : U32}:
  %Equal.sym(U32, k, U32.sub(r, 16), e) : {U32.add(_, 16) == r : U32}
  Gr.back(r, 16)

def counts(+m: Mm.Buffers, +v: Mm.Buffers, +r: U32, h: Gc.And(Same(m, v, 32), Gc.And(Same(m, v, 34), Gc.And(Same(m, v, 36), Same(m, v, 38)))), c: Gc.Alt({0 == U32.sub(r, 16) : U32}, Gc.Alt({1 == U32.sub(r, 16) : U32}, Gc.Alt({2 == U32.sub(r, 16) : U32}, {3 == U32.sub(r, 16) : U32})))) -> At(m, v, r):
  (+a, (+b, (+c0, +d))) = h
  match c:
    case Inl{+e}:
      (%from.sub(r, 0, e) : At(m, v, _); a)
    case Inr{Inl{+e}}:
      (%from.sub(r, 1, e) : At(m, v, _); b)
    case Inr{Inr{Inl{+e}}}:
      (%from.sub(r, 2, e) : At(m, v, _); c0)
    case Inr{Inr{Inr{+e}}}:
      (%from.sub(r, 3, e) : At(m, v, _); d)

def either(a: Bool, b: Bool, h: Yes(a || b)) -> Gc.Alt(Yes(a), Yes(b)):
  match a h:
    case True{} _:
      Inl{{==}}
    case False{} h0:
      Inr{h0}

def stands.two(+m: Mm.Buffers, +v: Mm.Buffers, +r: U32, +h: Gc.And(Same(m, v, 42), Same(m, v, 44)), c: Gc.Alt(Yes(U32.is_eq(r, 21)), Yes(U32.is_eq(r, 22)))) -> At(m, v, r):
  (+a, +b) = h
  match c:
    case Inl{+e}:
      (%Equal.sym(U32, r, 21, U321.u32.eq(r, 21, e)) : At(m, v, _); a)
    case Inr{+e}:
      (%Equal.sym(U32, r, 22, U321.u32.eq(r, 22, e)) : At(m, v, _); b)

def stands.of(+m: Mm.Buffers, +v: Mm.Buffers, +r: U32, h: Six(m, v), c: Gc.Alt(Yes(U32.is_lt(U32.sub(r, 16), 4)), Yes(U32.is_eq(r, 21) || U32.is_eq(r, 22)))) -> At(m, v, r):
  (+a, +b) = h
  match c:
    case Inl{+e}:
      counts(m, v, r, a, four(U32.sub(r, 16), e))
    case Inr{+e}:
      stands.two(m, v, r, b, either(U32.is_eq(r, 21), U32.is_eq(r, 22), e))

def stands(+m: Mm.Buffers, +v: Mm.Buffers, +r: U32, +h: Six(m, v), +s: Yes(Mo.Stands(r))) -> At(m, v, r):
  stands.of(m, v, r, h, either(U32.is_lt(U32.sub(r, 16), 4), U32.is_eq(r, 21) || U32.is_eq(r, 22), s))

# What is asked
# -------------

def same.if(b: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +r: U32, +x: Mu(), +h: Six(m, v), +e: {Mo.Stands(r) == b : Bool}) -> {Mo.Then(b, Mo.Same(Me.Read(v, 0, U32.shln(r, 1n)), x)) == Mo.Then(b, Mo.Same(Me.Read(m, 0, U32.shln(r, 1n)), x)) : Bool}:
  match b:
    case True{}:
      Equal.cong(Mu(), Bool, z => Mo.Same(z, x), Me.Read(v, 0, U32.shln(r, 1n)), Me.Read(m, 0, U32.shln(r, 1n)), stands(m, v, r, h, e))
    case False{}:
      {==}

def set.one(d: Mu(), +m: Mm.Buffers, +v: Mm.Buffers, +x: Mu(), +hi: Mu(), +h: Six(m, v)) -> {Mo.Set.one(v, d, x, hi) == Mo.Set.one(m, d, x, hi) : Bool}:
  match d:
    case Some{+r}:
      Equal.cong(Bool, Bool, z => (Bool.not(U32.is_eq(r, 15)) && U32.is_lt(r, 29)) && (Mo.Is(hi, 0) && z), Mo.Then(Mo.Stands(r), Mo.Same(Me.Read(v, 0, U32.shln(r, 1n)), x)), Mo.Then(Mo.Stands(r), Mo.Same(Me.Read(m, 0, U32.shln(r, 1n)), x)), same.if(Mo.Stands(r), m, v, r, x, h, {==}))
    case None{}:
      {==}

def sets(+ws: Tr.Vs(), +m: Mm.Buffers, +v: Mm.Buffers, +h: Six(m, v)) -> {Mo.Sets(ws, v) == Mo.Sets(ws, m) : Bool}:
  Equal.cong(Bool, Bool, z => Mo.Then(Mo.Op.is(ws, Ma.Op.set{}), z), Mo.Set.one(v, Mo.Var(ws, Ma.PD()), Mo.Var(ws, Ma.XL()), Mo.Var(ws, Ma.XHi())), Mo.Set.one(m, Mo.Var(ws, Ma.PD()), Mo.Var(ws, Ma.XL()), Mo.Var(ws, Ma.XHi())), set.one(Mo.Var(ws, Ma.PD()), m, v, Mo.Var(ws, Ma.XL()), Mo.Var(ws, Ma.XHi()), h))

def ends(+ws: Tr.Vs(), +m: Mm.Buffers, +v: Mm.Buffers, +h: Same(m, v, 28)) -> {Mo.Ends(ws, v) == Mo.Ends(ws, m) : Bool}:
  Equal.cong(Mu(), Bool, z => Mo.Then(Mo.Op.is(ws, Ma.Op.set{}) && Mo.Is(Mo.Var(ws, Ma.PD()), 14), Mo.Is(Mo.Var(ws, Ma.XHi()), 0) && Mo.Up(z, Mo.Var(ws, Ma.XL()))), Me.Read(v, 0, 28), Me.Read(m, 0, 28), h)

def Helper(a: Mo.Asks) -> Bool:
  match a:
    case Mo.Asks{_, h, _, _, _}:
      h

def ask(a: Mo.Asks, +vs: Tr.Vs(), +m: Mm.Buffers, +v: Mm.Buffers, +ws: Tr.Vs(), +ts: T.Touches(), h: Regs(Helper(a), m, v)) -> {Mo.Ask(a, vs, v, ws, ts) == Mo.Ask(a, vs, m, ws, ts) : Bool}:
  match a h:
    case Mo.Asks{+zo, True{}, +count, _, +words} +h0:
      Equal.cong(Bool, Bool, z => ((Mo.Low(ts) && Mo.Host(ws)) && Mo.Marks(vs, ws)) && Mo.Then(words, (Mo.Frames(zo, ws) && Mo.Counts(count, ts, ws)) && ((Mo.First(ts) && z) && Mo.Then(Bool.not(True{}), Mo.Ends(ws, v)))), Mo.Sets(ws, v), Mo.Sets(ws, m), sets(ws, m, v, h0))
    case Mo.Asks{+zo, False{}, +count, _, +words} +h0:
      Equal.cong(Bool, Bool, z => ((Mo.Low(ts) && Mo.Host(ws)) && Mo.Marks(vs, ws)) && Mo.Then(words, (Mo.Frames(zo, ws) && Mo.Counts(count, ts, ws)) && z), Mo.Ends(ws, v), Mo.Ends(ws, m), ends(ws, m, v, h0))

# the turn from us with v, which gives ws
def told(+ak: Mo.Asks, +us: Tr.Vs(), +v: Mm.Buffers, +ws: Tr.Vs(), +u: Mm.Buffers, +e: {R.Run(Ma.Turn(), 0, 0, us, v) == Some{Me.St{ws, u}} : R.End()}) -> {Mo.Turn.more(ak, us, v) == Mo.Ask(ak, us, v, ws, F.Turn.touches(us, v)) : Bool}:
  Equal.cong(R.End(), Bool, z => Mo.Ask.end(z, ak, us, v), R.Run(Ma.Turn(), 0, 0, us, v), Some{Me.St{ws, u}}, e)

# LEMMA
def more(+ak: Mo.Asks, +two: Nat, +us: Tr.Vs(), +m: Mm.Buffers, +m2: Mm.Buffers, +v: Mm.Buffers, +ws: Tr.Vs(), +u: Mm.Buffers, tm: N.Turned(two, us, m, ws, m2), tv: N.Turned(two, us, v, ws, u), +te: {F.Turn.touches(us, v) == F.Turn.touches(us, m) : T.Touches()}, +h: Regs(Helper(ak), m, v), +mo: Yes(Mo.Turn.more(ak, us, m))) -> Yes(Mo.Turn.more(ak, us, v)):
  (_, +em) = tm
  (_, +ev) = tv
  Equal.trans(Bool, Mo.Turn.more(ak, us, v), Mo.Ask(ak, us, v, ws, F.Turn.touches(us, v)), True{}, told(ak, us, v, ws, u, ev),
    (%Equal.sym(T.Touches(), F.Turn.touches(us, v), F.Turn.touches(us, m), te) : Yes(Mo.Ask(ak, us, v, ws, _));
      Equal.trans(Bool, Mo.Ask(ak, us, v, ws, F.Turn.touches(us, m)), Mo.Ask(ak, us, m, ws, F.Turn.touches(us, m)), True{}, ask(ak, us, m, v, ws, F.Turn.touches(us, m), h),
        Equal.trans(Bool, Mo.Ask(ak, us, m, ws, F.Turn.touches(us, m)), Mo.Turn.more(ak, us, m), True{}, Equal.sym(Bool, Mo.Turn.more(ak, us, m), Mo.Ask(ak, us, m, ws, F.Turn.touches(us, m)), told(ak, us, m, ws, m2, em)), mo))))

# The words are the same
# ----------------------

def word(+two: Nat, +most: U32, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +i: U32, +f: {F.Free(i, F.Asked(v), waits) == False{} : Bool}, +l: Yes(U32.is_lt(i, 127)), +bg: Lo.Big(m), al: F.Alike(two, most, waits, m, v)) -> Same(m, v, i):
  (+e, (+w, _)) = al
  Equal.sym(Mu(), Me.Read(m, 0, i), Me.Read(v, 0, i), L.word.is(two, F.Asked(v), waits, m, v, i, L.of.like(Sl.Slice.size(two), F.Asked(v), waits, m, v, w), e, Lo.big.in(m, i, bg, l), f))

def like.no(host: Bool, +m: Mm.Buffers, +v: Mm.Buffers, e: {host == False{} : Bool}, h: F.Pages.like(host, m, v)) -> Gc.And(Same(m, v, 34), Same(m, v, 38)):
  match host e h:
    case True{} e0 _:
      K.ft(Gc.And(Same(m, v, 34), Same(m, v, 38)), e0)
    case False{} _ h0:
      h0

def six.of(+two: Nat, +most: U32, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +bg: Lo.Big(m), +al: F.Alike(two, most, waits, m, v), h: Gc.And(Same(m, v, 34), Same(m, v, 38))) -> Six(m, v):
  (+a, +b) = h
  ((word(two, most, waits, m, v, 32, {==}, {==}, bg, al), (a, (word(two, most, waits, m, v, 36, {==}, {==}, bg, al), b))), (word(two, most, waits, m, v, 42, {==}, {==}, bg, al), word(two, most, waits, m, v, 44, {==}, {==}, bg, al)))

def pages(+two: Nat, +most: U32, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers, al: F.Alike(two, most, waits, m, v)) -> F.Pages.like(Md.Has.host(most), m, v):
  (_, (_, (p, _))) = al
  p

# the model sees in front of a turn what it has, when nobody gives it pages
def gives.no(p: Bool, g: Bool, h: {(p || g) == False{} : Bool}) -> {g == False{} : Bool}:
  match p h:
    case True{} h0:
      K.ft({g == False{} : Bool}, h0)
    case False{} h0:
      h0

def and.no(a: Bool, b: Bool, h: {b == False{} : Bool}) -> {(a && b) == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

def sees.same(+us: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest, +most: U32, +h: {Md.Has.host(most) == False{} : Bool}) -> {F.Sees(us, m, r, most) == m : Mm.Buffers}:
  Equal.cong(Bool, Mm.Buffers, b => Bool.pick(Mm.Buffers, b, Su.Given(m, Su.Gift(m, Su.Blind(F.Full(us, most), m), r), most), m), Su.Looks(F.Full(us, most), m) && Md.Gives(most), False{}, and.no(Su.Looks(F.Full(us, most), m), Md.Gives(most), gives.no(Md.Plain(most), Md.Gives(most), h)))

def sight(+z: Mm.Buffers, +v: Mm.Buffers, +y: Mm.Buffers, +vs: Tr.Vs(), +s: Same(z, y, 28), h: Gc.Alt({y == v : Mm.Buffers}, Hp.Ex(U32, x => Gc.And({y == Sv.Spirv.with_control(v, 34, x) : Mm.Buffers}, {Ls.Touches.pages(F.Turn.touches(vs, v)) == False{} : Bool})))) -> Same(z, v, 28):
  match h:
    case Inl{+e}:
      (%e : Same(z, _, 28); s)
    case Inr{Tuple{+x, Tuple{+e, _}}}:
      Equal.trans(Mu(), Me.Read(v, 0, 28), Me.Read(Sv.Spirv.with_control(v, 34, x), 0, 28), Me.Read(z, 0, 28), Equal.sym(Mu(), Me.Read(Sv.Spirv.with_control(v, 34, x), 0, 28), Me.Read(v, 0, 28), Lh.put.other(v, 34, x, 28, {==})), (%e : Same(z, _, 28); s))

def end(+two: Nat, +most: U32, +vs: Tr.Vs(), +z: Mm.Buffers, +v: Mm.Buffers, +bg: Lo.Big(z), h: F.Sights(two, most, vs, z, v)) -> Same(z, v, 28):
  (+y, (+c, +al)) = h
  sight(z, v, y, vs, word(two, most, False{}, z, y, 28, {==}, {==}, bg, al), c)

def size(+two: Nat, +most: U32, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers, al: F.Alike(two, most, waits, m, v)) -> {W.Size(m, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}:
  (e, _) = al
  e

def big.of(+two: Nat, +most: U32, +vs: Tr.Vs(), +m: Mm.Buffers, +z: Mm.Buffers, +v: Mm.Buffers, +bg: Lo.Big(m), +em: {W.Size(m, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, h: F.Sights(two, most, vs, z, v)) -> Lo.Big(z):
  (+y, (_, +al)) = h
  Lo.big.move(m, z, bg, Equal.trans(Mu(), W.Size(z, 0), Some{Gr.U(Sl.Slice.size(two))}, W.Size(m, 0), size(two, most, False{}, z, y, al), Equal.sym(Mu(), W.Size(m, 0), Some{Gr.U(Sl.Slice.size(two))}, em)))

def not.true(b: Bool, h: Yes(Bool.not(b))) -> {b == False{} : Bool}:
  match b h:
    case True{} h0:
      Equal.sym(Bool, False{}, True{}, h0)
    case False{} _:
      {==}

def regs(helper: Bool, +two: Nat, +most: U32, +waits: Bool, +us: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest, +v: Mm.Buffers, +bm: Lo.Big(m), +al: F.Alike(two, most, waits, m, v), +si: F.Sights(two, most, F.Full(us, most), F.Sees(us, m, r, most), v), h: Yes(Mo.Then(helper, Bool.not(Md.Has.host(most))))) -> Regs(helper, F.Sees(us, m, r, most), v):
  match helper h:
    case True{} +h0:
      +no = {not.true(Md.Has.host(most), h0) : {Md.Has.host(most) == False{} : Bool}}
      (%Equal.sym(Mm.Buffers, F.Sees(us, m, r, most), m, sees.same(us, m, r, most, no)) : Six(_, v); six.of(two, most, waits, m, v, bm, al, like.no(Md.Has.host(most), m, v, no, pages(two, most, waits, m, v, al))))
    case False{} _:
      end(two, most, F.Full(us, most), F.Sees(us, m, r, most), v, big.of(two, most, F.Full(us, most), m, F.Sees(us, m, r, most), v, bm, size(two, most, waits, m, v, al), si), si)

def alone(ak: Mo.Asks, +host: Bool, h: Yes(Ho.Alone(ak, host))) -> Yes(Mo.Then(Helper(ak), Bool.not(host))):
  match ak h:
    case Mo.Asks{_, _, _, _, _} h0:
      h0

# LEMMA: of the turn of the model, which sees the buffers with the pages that come before it
def lane(+ak: Mo.Asks, +two: Nat, +most: U32, +waits: Bool, +us: Tr.Vs(), +m: Mm.Buffers, +r: Md.Rest, +m2: Mm.Buffers, +v: Mm.Buffers, +ws: Tr.Vs(), +u: Mm.Buffers, +bm: Lo.Big(m), +al: F.Alike(two, most, waits, m, v), +si: F.Sights(two, most, F.Full(us, most), F.Sees(us, m, r, most), v), +tm: N.Turned(two, F.Full(us, most), F.Sees(us, m, r, most), ws, m2), +tv: N.Turned(two, F.Full(us, most), v, ws, u),
  +te: {F.Turn.touches(F.Full(us, most), v) == F.Turn.touches(F.Full(us, most), F.Sees(us, m, r, most)) : T.Touches()}, +ao: Yes(Ho.Alone(ak, Md.Has.host(most))), +mo: Yes(Mo.Turn.more(ak, F.Full(us, most), F.Sees(us, m, r, most)))) -> Yes(Mo.Turn.more(ak, F.Full(us, most), v)):
  more(ak, two, F.Full(us, most), F.Sees(us, m, r, most), m2, v, ws, u, tm, tv, te, regs(Helper(ak), two, most, waits, us, m, r, v, bm, al, si, alone(ak, Md.Has.host(most), ao)), mo)
