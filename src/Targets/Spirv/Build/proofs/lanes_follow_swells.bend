# The model loses no pages of the memory
# ======================================
#
# LEMMAS swells, par.swells: a step of the model (../../Machine/proofs/host/mark.bend) leaves the memory as long as it is, or makes it longer. A run keeps the sizes, and the host only gives pages (../../Model/proofs/pages.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Link/proofs/boot.bend as Bo
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/impl.bend as Sv
import ../../Model/proofs/pages.bend as Pg
import ../../Model/proofs/up.bend as Up
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/shader.bend as Sr
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/checks.bend as Ck
import ../../Machine/proofs/together_marks.bend as Mz
import ../../Machine/proofs/touched_there.bend as Th
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/serve.bend as Se
import ../../Machine/proofs/host/sure.bend as Su
import ../../Machine/proofs/host/mark.bend as Mk
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots_host.bend as H
import ./lanes_boots_kept.bend as Bk
import ./lanes_done_told.bend as Td
import ./lanes_x2_pages.bend as Xp
import ./lanes_like_host.bend as Lh
import ./lanes_follow.bend as F
import ./lanes_follow_serves.bend as Fs

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def MS() -> Data:
  Maybe<&2, Mm.Buffers>

def Vs() -> Data:
  List<&2, U32>

def Byte() -> Data:
  List<&2, Word(8n)>

def Less(+n: U32, +k: U32) -> Data:
  Yes(Nat.is_le(U32.to_nat(n), U32.to_nat(k)))

# the memory has whole pages, and at least n words
def Fine(+n: U32, +w: Mm.Buffers) -> Data:
  Sigma<&2, &2, U32, k => K.P2({W.Size(w, 1) == Some{k} : Mu()}, K.P2(Less(n, k), Up.Paged(k)))>

def at(+n: U32, +u: Mm.Buffers, +w: Mm.Buffers, e: {W.Size(w, 1) == W.Size(u, 1) : Mu()}, h: Fine(n, u)) -> Fine(n, w):
  (+k, (s, r)) = h
  (k, (Equal.trans(Mu(), W.Size(w, 1), W.Size(u, 1), Some{k}, e, s), r))

def word(+n: U32, +u: Mm.Buffers, +i: U32, +x: U32, h: Fine(n, u)) -> Fine(n, Sv.Spirv.with_control(u, i, x)):
  at(n, u, Sv.Spirv.with_control(u, i, x), Bk.size.other(u, i, x, 1, {==}), h)

# The host gives pages
# --------------------
def size.of(+n: U32, +u: Mm.Buffers, +b: Mm.Buffer, +eb: {Mm.Buffers.at(u, 1) == Some{b} : MB()}, h: Fine(n, u)) -> K.P2(Less(n, Mm.Buffer.size(b)), Up.Paged(Mm.Buffer.size(b))):
  (+k, (s, r)) = h
  %K.some.inj(U32, k, Mm.Buffer.size(b), Equal.trans(Mu(), Some{k}, W.Size(u, 1), Some{Mm.Buffer.size(b)}, Equal.sym(Mu(), W.Size(u, 1), Some{k}, s), H.size.at(u, 1, b, eb))) : K.P2(Less(n, _), Up.Paged(_))
  r

def more.of(+n: U32, +k: U32, +u: Mm.Buffers, +b: Mm.Buffer, +p: U32, +l: Less(n, k), g: K.P2(Less(k, U32.mul(p, 16384)), Up.Paged(U32.mul(p, 16384)))) -> Fine(n, Mm.Buffers.with(u, 1, H.Page(b, p))):
  (a, pg) = g
  +w = Mm.Buffers.with(u, 1, H.Page(b, p))
  (U32.mul(p, 16384), (Equal.trans(Mu(), W.Size(w, 1), Some{Mm.Buffer.size(H.Page(b, p))}, Some{U32.mul(p, 16384)}, H.size.at(w, 1, H.Page(b, p), W.with.same(u, 1, H.Page(b, p))), Equal.cong(U32, Mu(), y => Some{y}, Mm.Buffer.size(H.Page(b, p)), U32.mul(p, 16384), H.page.size(b, p))),
    (K.le.trans(U32.to_nat(n), U32.to_nat(k), U32.to_nat(U32.mul(p, 16384)), l, a), pg)))

def more.at(+n: U32, +u: Mm.Buffers, +b: Mm.Buffer, +x: Maybe<&2, Nat>, +i: U32, +cap: U32, +hm: Yes(U32.is_lt(cap, 65536)), h: K.P2(Less(n, Mm.Buffer.size(b)), Up.Paged(Mm.Buffer.size(b)))) -> Fine(n, Mm.Buffers.with(u, 1, H.Page(b, H.Grown(x, i, cap, b)))):
  (l, +pg) = h
  more.of(n, Mm.Buffer.size(b), u, b, H.Grown(x, i, cap, b), l, Pg.grown(x, Mm.Buffer.size(b), i, cap, pg, hm))

def more(+n: U32, +u: Mm.Buffers, +b: Mm.Buffer, +x: Maybe<&2, Nat>, +i: U32, +cap: U32, +hm: Yes(U32.is_lt(cap, 65536)), +eb: {Mm.Buffers.at(u, 1) == Some{b} : MB()}, h: Fine(n, u)) -> Fine(n, Mm.Buffers.with(u, 1, H.Page(b, H.Grown(x, i, cap, b)))):
  more.at(n, u, b, x, i, cap, hm, size.of(n, u, b, eb, h))

def pages.of(b: Mm.Buffer, +n: U32, +u: Mm.Buffers, +a: U32, +p: U32, h: Fine(n, Mm.Buffers.with(u, a, H.Page(b, p)))) -> Fine(n, Sv.Spirv.with_pages(u, a, b, p)):
  match b h:
    case Mm.Buffer{+z, +ws, +cs} h0:
      word(n, Mm.Buffers.with(u, a, H.Page(Mm.Buffer{z, ws, cs}, p)), 4, p, h0)

def Each(+n: U32, m: MS()) -> Data:
  match m:
    case None{}:
      Unit
    case Some{u}:
      Fine(n, u)

def grow.other(m: MB(), +n: U32, +u: Mm.Buffers, +a: U32, +i: U32, +x: Maybe<&2, Nat>, +cap: U32, +o: {U32.is_eq(1, a) == False{} : Bool}, h: Fine(n, u)) -> Each(n, H.Grow(u, a, i, x, cap, m)):
  match m:
    case None{}:
      Unit{}
    case Some{+b}:
      +d = H.Page(b, H.Grown(x, i, cap, b))
      pages.of(b, n, u, a, H.Grown(x, i, cap, b), at(n, u, Mm.Buffers.with(u, a, d), Bk.with.size(u, a, d, 1, o), h))

def grow.one(m: MB(), +n: U32, +u: Mm.Buffers, +i: U32, +x: Maybe<&2, Nat>, +cap: U32, +hm: Yes(U32.is_lt(cap, 65536)), +em: {Mm.Buffers.at(u, 1) == m : MB()}, h: Fine(n, u)) -> Each(n, H.Grow(u, 1, i, x, cap, m)):
  match m em:
    case None{} _:
      Unit{}
    case Some{+b} +eb:
      pages.of(b, n, u, 1, H.Grown(x, i, cap, b), more(n, u, b, x, i, cap, hm, eb, h))

def grow.is(q: Bool, +n: U32, +u: Mm.Buffers, +a: U32, +i: U32, +x: Maybe<&2, Nat>, +cap: U32, +hm: Yes(U32.is_lt(cap, 65536)), +e: {U32.is_eq(1, a) == q : Bool}, +h: Fine(n, u)) -> Each(n, H.Grow(u, a, i, x, cap, Mm.Buffers.at(u, a))):
  match q e:
    case True{} +e1:
      %Q.eq.of(1, a, e1) : Each(n, H.Grow(u, _, i, x, cap, Mm.Buffers.at(u, _)))
      grow.one(Mm.Buffers.at(u, 1), n, u, i, x, cap, hm, {==}, h)
    case False{} +o:
      grow.other(Mm.Buffers.at(u, a), n, u, a, i, x, cap, o, h)

def grow.if(q: Bool, +n: U32, +u: Mm.Buffers, +a: U32, +i: U32, +x: Maybe<&2, Nat>, +cap: U32, +hm: Yes(U32.is_lt(cap, 65536)), +h: Fine(n, u)) -> Each(n, Bool.pick(MS(), q, H.Grow(u, a, i, x, cap, Mm.Buffers.at(u, a)), None{})):
  match q:
    case True{}:
      grow.is(U32.is_eq(1, a), n, u, a, i, x, cap, hm, {==}, h)
    case False{}:
      Unit{}

def granted(+n: U32, +u: Mm.Buffers, +a: U32, +i: U32, +x: Maybe<&2, Nat>, +most: U32, +eh: {Md.Has.host(most) == True{} : Bool}, +hm: Yes(U32.is_lt(Md.Cap(most), 65536)), +h: Fine(n, u)) -> Each(n, Md.Granted(u, a, i, x, most)):
  %Equal.sym(MS(), Md.Granted(u, a, i, x, most), Sv.Spirv.grow(u, a, i, x, Md.Cap(most)), Md.granted.cap(u, a, i, x, most, eh)) : Each(n, _)
  grow.if(U32.is_lt(a, 3), n, u, a, i, x, Md.Cap(most), hm, h)

# unasked
def given.page(b: Mm.Buffer, +n: U32, +u: Mm.Buffers, +p: U32, h: Fine(n, Mm.Buffers.with(u, 1, H.Page(b, p)))) -> Fine(n, Su.Paged(u, b, p)):
  match b h:
    case Mm.Buffer{+z, +ws, +cs} h0:
      +w = Mm.Buffers.with(u, 1, H.Page(Mm.Buffer{z, ws, cs}, p))
      word(n, Sv.Spirv.with_control(w, 34, p), 35, 0, word(n, w, 34, p, h0))

def given.at(m: MB(), +n: U32, +u: Mm.Buffers, +g: Nat, +most: U32, +hm: Yes(U32.is_lt(Md.Cap(most), 65536)), +em: {Mm.Buffers.at(u, 1) == m : MB()}, h: Fine(n, u)) -> Fine(n, Su.Given.at(m, u, g, most)):
  match m em:
    case None{} _:
      h
    case Some{+b} +eb:
      given.page(b, n, u, H.Grown(Some{g}, 0, Md.Cap(most), b), more(n, u, b, Some{g}, 0, Md.Cap(most), hm, eb, h))

def given.if(ok: Bool, +n: U32, +u: Mm.Buffers, +g: Nat, +most: U32, +hm: Yes(U32.is_lt(Md.Cap(most), 65536)), h: Fine(n, u)) -> Fine(n, Su.Given.if(ok, u, g, most)):
  match ok:
    case True{}:
      given.at(Mm.Buffers.at(u, 1), n, u, g, most, hm, {==}, h)
    case False{}:
      h

def sees.if(q: Bool, +n: U32, +u: Mm.Buffers, +g: Nat, +most: U32, +hm: Yes(U32.is_lt(Md.Cap(most), 65536)), h: Fine(n, u)) -> Fine(n, Bool.pick(Mm.Buffers, q, Su.Given(u, g, most), u)):
  match q:
    case True{}:
      given.if(Bool.not(Nat.is_eq(g, 0n)), n, u, g, most, hm, h)
    case False{}:
      h

# An input
# --------
def put.has(q: Bool, +n: U32, +c1: Mm.Buffers, +d: Mm.Buffer, +z: {Some{Mm.Buffer.size(d)} == W.Size(c1, 1) : Mu()}, h: Fine(n, c1)) -> Each(n, Bool.pick(MS(), q, Some{Mm.Buffers.with(c1, 1, d)}, None{})):
  match q:
    case True{}:
      +w = Mm.Buffers.with(c1, 1, d)
      at(n, c1, w, Equal.trans(Mu(), W.Size(w, 1), Some{Mm.Buffer.size(d)}, W.Size(c1, 1), H.size.at(w, 1, d, W.with.same(c1, 1, d)), z), h)
    case False{}:
      Unit{}

def put.of(m: MB(), +n: U32, +c1: Mm.Buffers, +a: U32, +k: U32, +xs: Byte(), +em: {Mm.Buffers.at(c1, 1) == m : MB()}, h: Fine(n, c1)) -> Each(n, H.Input(c1, a, k, xs, m)):
  match m em:
    case None{} _:
      Unit{}
    case Some{+b} +eb:
      +d = Sv.Spirv.write(xs, Ln.U32.div4(a), b)
      put.has(Sv.Spirv.has(b, a, k), n, c1, d, Equal.trans(Mu(), Some{Mm.Buffer.size(d)}, Some{Mm.Buffer.size(b)}, W.Size(c1, 1), Equal.cong(U32, Mu(), i => Some{i}, Mm.Buffer.size(d), Mm.Buffer.size(b), H.write.size(xs, Ln.U32.div4(a), b)), Equal.sym(Mu(), W.Size(c1, 1), Some{Mm.Buffer.size(b)}, H.size.at(c1, 1, b, eb))), h)

def put.if(q: Bool, +n: U32, +c1: Mm.Buffers, +a: U32, +k: U32, +xs: Byte(), h: Fine(n, c1)) -> Each(n, Bool.pick(MS(), q, Some{c1}, H.Input(c1, a, k, xs, Mm.Buffers.at(c1, 1)))):
  match q:
    case True{}:
      h
    case False{}:
      put.of(Mm.Buffers.at(c1, 1), n, c1, a, k, xs, {==}, h)

def put(+n: U32, +u: Mm.Buffers, +a: U32, +i: U32, +xs: Byte(), h: Fine(n, u)) -> Each(n, Sv.Spirv.put(u, a, i, xs)):
  +k = U32.from_nat(List.length(&2, Word(8n), xs))
  put.if(U32.is_lt(i, k), n, Sv.Spirv.with_control(u, 4, k), a, k, xs, word(n, u, 4, k, h))

# The step
# --------
def Cf(+n: U32, c: Md.Cfg) -> Data:
  match c:
    case Md.Cfg.on{_, m, _, _}:
      Fine(n, m)
    case _:
      Unit

# a run changes no size
def ran(+c: Sh.Code, +us: Vs(), +m: Mm.Buffers, +ws: Vs(), +m2: Mm.Buffers, +e: {Me.Code.run(c, 0, 0, 0, us, m) == Some{Me.St{ws, m2}} : Maybe<&2, Me.St>}) -> {W.Size(m2, 1) == W.Size(m, 1) : Mu()}:
  Xp.size(m, m2, 1, Th.sizes(c, 0, 0, 0, us, m, Mz.Sizes(m), Me.St{ws, m2}, e, {==}))

def on(s: Maybe<&2, Me.St>, +n: U32, +c: Sh.Code, +us: Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +e: {Me.Code.run(c, 0, 0, 0, us, m) == s : Maybe<&2, Me.St>}, h: Fine(n, m)) -> Cf(n, Md.On(s, b, r)):
  match s e:
    case Some{Me.St{+ws, +m2}} +e1:
      at(n, m, m2, ran(c, us, m, ws, m2, e1), h)
    case None{} _:
      Unit{}

def next.if(q: Bool, +n: U32, +m: Mm.Buffers, +t: Nat, +r: Md.Rest, h: Fine(n, m)) -> Cf(n, Bool.pick(Md.Cfg, q, Md.On(Md.Load(Md.Ready(m, t)), 1n+t, r), Md.Cfg.bad{})):
  match q:
    case True{}:
      on(Md.Load(Md.Ready(m, t)), n, Ck.A(Ma.Machine.shader()), Sr.Zeros(28n), Md.Ready(m, t), 1n+t, r, {==}, word(n, Sv.Spirv.with_control(m, 0, 0), 2, U32.from_nat(t), word(n, m, 0, 0, h)))
    case False{}:
      Unit{}

def next(+n: U32, +m: Mm.Buffers, r: Md.Rest, h: Fine(n, m)) -> Cf(n, Md.Next(m, r)):
  match r:
    case Md.Rest{+ts, +gs, +xs, +qs}:
      next.if(U32.is_eq(Sv.Spirv.control(m, 1), 0), n, m, Sv.Spirv.turn(ts), Md.Rest{Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs}, h)

def next.each(m: MS(), +n: U32, +r: Md.Rest, h: Each(n, m)) -> Cf(n, Md.Next.if(m, r)):
  match m h:
    case Some{+d} h0:
      next(n, d, r, h0)
    case None{} _:
      Unit{}

def input.if(ok: Bool, +n: U32, +m: Mm.Buffers, +a: U32, +k: U32, +x: Byte(), +xs: Md.Bytes(), +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), h: Fine(n, m)) -> Cf(n, Md.Input.if(ok, m, a, k, x, xs, ts, gs, qs)):
  match ok:
    case True{}:
      next.each(Sv.Spirv.put(m, a, k, x), n, Md.Rest{ts, gs, Bool.pick(Md.Bytes(), Sv.Spirv.is_short(x, k), Con{x, xs}, xs), qs}, put(n, m, a, k, x, h))
    case False{}:
      Unit{}

def input(+n: U32, +m: Mm.Buffers, +a: U32, +k: U32, r: Md.Rest, h: Fine(n, m)) -> Cf(n, Md.Input(m, a, k, r)):
  match r:
    case Md.Rest{_, _, Nil{}, _}:
      Unit{}
    case Md.Rest{+ts, +gs, Con{+x, +xs}, +qs}:
      input.if(Sv.Spirv.input.fits(List.length(&2, Word(8n), x)), n, m, a, k, x, xs, ts, gs, qs, h)

def halt(x: Maybe<&2, Byte()>, +n: U32, r: Md.Rest) -> Cf(n, Md.Halt(x, r)):
  match x r:
    case Some{_} Md.Rest{_, _, _, _}:
      Unit{}
    case None{} _:
      Unit{}

def asked(x: Maybe<&2, Byte()>, +n: U32, +m: Mm.Buffers, r: Md.Rest, h: Fine(n, m)) -> Cf(n, Md.Ask(x, m, r)):
  match x r:
    case Some{+y} Md.Rest{+ts, +gs, +xs, +qs}:
      next(n, m, Md.Rest{ts, gs, xs, Con{y, qs}}, h)
    case None{} _:
      Unit{}

def pages(+n: U32, +m: Mm.Buffers, +a: U32, +k: U32, r: Md.Rest, +most: U32, +eh: {Md.Has.host(most) == True{} : Bool}, +hm: Yes(U32.is_lt(Md.Cap(most), 65536)), +h: Fine(n, m)) -> Cf(n, Md.Pages(m, a, k, r, most)):
  match r:
    case Md.Rest{+ts, +gs, +xs, +qs}:
      next.each(Md.Granted(m, a, k, Sv.Spirv.answer(gs), most), n, Md.Rest{ts, Sv.Spirv.rest(Maybe<&2, Nat>, gs), xs, qs}, granted(n, m, a, k, Sv.Spirv.answer(gs), most, eh, hm, h))

def idle(g: Bool, +n: U32, c: Md.Cfg, h: Cf(n, c)) -> Cf(n, Su.Idle(g, c)):
  match g c h:
    case True{} Md.Cfg.on{+vs, +m, +b, +r} h0:
      h0
    case True{} Md.Cfg.end{_} _:
      Unit{}
    case True{} Md.Cfg.bad{} _:
      Unit{}
    case False{} _ h0:
      h0

def stale(g: Bool, +n: U32, +a: U32, c: Md.Cfg, h: Cf(n, c)) -> Cf(n, Su.Stale(g, a, c)):
  match g c h:
    case True{} Md.Cfg.on{+vs, +m, +b, +r} h0:
      +i = Su.Count(a)
      word(n, Sv.Spirv.with_control(m, i, 65536), U32.add(i, 1), Sv.Spirv.control(m, U32.add(i, 1)), word(n, m, i, 65536, h0))
    case True{} Md.Cfg.end{_} _:
      Unit{}
    case True{} Md.Cfg.bad{} _:
      Unit{}
    case False{} _ h0:
      h0

# what the host does, by the number that the machine asks
def Served(+s: U32, +m: Mm.Buffers, +a: U32, +k: U32, +r: Md.Rest, +most: U32) -> Md.Cfg:
  Su.After(s, a, Md.Serve(s, m, a, k, r, most), most)

def served.low(b0: Bool, b1: Bool, b2: Bool, +n: U32, +m: Mm.Buffers, +a: U32, +k: U32, +r: Md.Rest, +most: U32, +eh: {Md.Has.host(most) == True{} : Bool}, +hm: Yes(U32.is_lt(Md.Cap(most), 65536)), +h: Fine(n, m)) -> Cf(n, Served(Fs.Bits(b0, b1, b2, Word.zero(Nu.n29())), m, a, k, r, most)):
  match b0 b1 b2:
    case False{} False{} False{}:
      idle(Md.Shared(most), n, Md.Next(m, r), next(n, m, r, h))
    case True{} False{} False{}:
      input(n, m, a, k, r, h)
    case False{} True{} False{}:
      halt(Sv.Spirv.said(m, a, k), n, r)
    case True{} True{} False{}:
      asked(Sv.Spirv.said(m, a, k), n, m, r, h)
    case False{} False{} True{}:
      stale(Md.Gives(most), n, a, Md.Pages(m, a, k, r, most), pages(n, m, a, k, r, most, eh, hm, h))
    case True{} False{} True{}:
      Unit{}
    case False{} True{} True{}:
      Unit{}
    case True{} True{} True{}:
      Unit{}

def served.by(z: Bool, +b0: Bool, +b1: Bool, +b2: Bool, +w: Word(Nu.n29()), +n: U32, +m: Mm.Buffers, +a: U32, +k: U32, +r: Md.Rest, +most: U32, +eh: {Md.Has.host(most) == True{} : Bool}, +hm: Yes(U32.is_lt(Md.Cap(most), 65536)), +h: Fine(n, m), +e: {Se.Zero(Nu.n29(), w) == z : Bool}) -> Cf(n, Served(Fs.Bits(b0, b1, b2, w), m, a, k, r, most)):
  match z:
    case True{}:
      %Equal.sym(Word(Nu.n29()), w, Word.zero(Nu.n29()), Se.zero.is(Nu.n29(), w, e)) : Cf(n, Served(Fs.Bits(b0, b1, b2, _), m, a, k, r, most))
      served.low(b0, b1, b2, n, m, a, k, r, most, eh, hm, h)
    case False{}:
      %Equal.sym(Md.Cfg, Md.Serve(Fs.Bits(b0, b1, b2, w), m, a, k, r, most), Md.Cfg.bad{}, Se.high(b0, b1, b2, w, m, a, k, r, most, e)) : Cf(n, Su.After(Fs.Bits(b0, b1, b2, w), a, _, most))
      %Equal.sym(Md.Cfg, Su.After(Fs.Bits(b0, b1, b2, w), a, Md.Cfg.bad{}, most), Md.Cfg.bad{}, Fs.after.high(b0, b1, b2, w, a, most, e)) : Cf(n, _)
      Unit{}

def served(s: U32, +n: U32, +m: Mm.Buffers, +a: U32, +k: U32, +r: Md.Rest, +most: U32, +eh: {Md.Has.host(most) == True{} : Bool}, +hm: Yes(U32.is_lt(Md.Cap(most), 65536)), +h: Fine(n, m)) -> Cf(n, Served(s, m, a, k, r, most)):
  match s:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, +w}}}}:
      served.by(Se.Zero(Nu.n29(), w), b0, b1, b2, w, n, m, a, k, r, most, eh, hm, h, {==})

def over(s: Maybe<&2, Me.St>, +n: U32, +c: Sh.Code, +us: Vs(), +m: Mm.Buffers, +r: Md.Rest, +most: U32, +eh: {Md.Has.host(most) == True{} : Bool}, +hm: Yes(U32.is_lt(Md.Cap(most), 65536)), +e: {Me.Code.run(c, 0, 0, 0, us, m) == s : Maybe<&2, Me.St>}, +h: Fine(n, m)) -> Cf(n, Su.Over(s, r, most)):
  match s e:
    case Some{Me.St{+ws, +u}} +e1:
      +st = Sv.Spirv.control(u, 0)
      +a = Sv.Spirv.control(u, 3)
      +k = Sv.Spirv.control(u, 4)
      served(st, n, u, a, k, r, most, eh, hm, at(n, m, u, ran(c, us, m, ws, u, e1), h))
    case None{} _:
      Unit{}

def turned(b: Nat, +n: U32, +us: Vs(), +m: Mm.Buffers, +r: Md.Rest, h: Fine(n, m)) -> Cf(n, Md.Turn(b, us, m, r)):
  match b:
    case 0n:
      Unit{}
    case 1n++p:
      on(Me.Code.run(Ma.Turn(), 0, 0, 0, us, m), n, Ma.Turn(), us, m, p, r, {==}, h)

def may(q: Bool, +n: U32, c: Md.Cfg, h: Cf(n, c)) -> Cf(n, Su.Turn.if(q, c)):
  match q:
    case True{}:
      h
    case False{}:
      Unit{}

def shut(q: Bool, +n: U32, c: Md.Cfg, h: Cf(n, c)) -> Cf(n, Su.Shut(q, c)):
  match q c h:
    case True{} Md.Cfg.on{+vs, +m, +b, +r} h0:
      h0
    case True{} Md.Cfg.end{_} _:
      Unit{}
    case True{} Md.Cfg.bad{} _:
      Unit{}
    case False{} _ h0:
      h0

def turns(q: Bool, +n: U32, +us: Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +hm: Yes(U32.is_lt(Md.Cap(most), 65536)), h: Fine(n, m)) -> Cf(n, Su.Turns.on(q, us, m, b, r, most)):
  +u = Su.Turn.sees(us, m, r, most)
  shut(q, n, Su.Turn.on(us, m, u, b, r, most), may(Su.Turn.fits(us, m, u, most) && Su.Turn.may(us, u, r), n, Md.Turn(b, us, u, r), turned(b, n, us, u, r, sees.if(Su.Looks(us, m) && Md.Gives(most), n, m, Su.Gift(m, Su.Blind(us, m), r), most, hm, h))))

def another(w: Word(Nu.n32()), +us: Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, z: {Se.Zero(Nu.n32(), w) == False{} : Bool}) -> {Su.Step.on(Some{U32{w}}, us, m, b, r, most) == Su.Turns.on(Su.Short(us, most), Su.Full(Su.Short(us, most), us), m, b, r, most) : Md.Cfg}:
  Se.lowest(Nu.n32(), x => {Su.Step.on(Some{U32{x}}, us, m, b, r, most) == Su.Turns.on(Su.Short(us, most), Su.Full(Su.Short(us, most), us), m, b, r, most) : Md.Cfg}, w, z, Se.constant(Nu.n32(), Su.Turns.on(Su.Short(us, most), Su.Full(Su.Short(us, most), us), m, b, r, most)))

def sure.by(z: Bool, +w: Word(Nu.n32()), +n: U32, +us: Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +eh: {Md.Has.host(most) == True{} : Bool}, +hm: Yes(U32.is_lt(Md.Cap(most), 65536)), +h: Fine(n, m), +e: {Se.Zero(Nu.n32(), w) == z : Bool}) -> Cf(n, Su.Step.on(Some{U32{w}}, us, m, b, r, most)):
  match z:
    case True{}:
      %Equal.sym(Word(Nu.n32()), w, Word.zero(Nu.n32()), Se.zero.is(Nu.n32(), w, e)) : Cf(n, Su.Step.on(Some{U32{_}}, us, m, b, r, most))
      over(Me.Code.run(Ck.Z(Ma.Machine.shader()), 0, 0, 0, us, m), n, Ck.Z(Ma.Machine.shader()), us, m, r, most, eh, hm, {==}, h)
    case False{}:
      %Equal.sym(Md.Cfg, Su.Step.on(Some{U32{w}}, us, m, b, r, most), Su.Turns.on(Su.Short(us, most), Su.Full(Su.Short(us, most), us), m, b, r, most), another(w, us, m, b, r, most, e)) : Cf(n, _)
      turns(Su.Short(us, most), n, Su.Full(Su.Short(us, most), us), m, b, r, most, hm, h)

def sure(run: Mu(), +n: U32, +us: Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +eh: {Md.Has.host(most) == True{} : Bool}, +hm: Yes(U32.is_lt(Md.Cap(most), 65536)), +h: Fine(n, m)) -> Cf(n, Su.Step.on(run, us, m, b, r, most)):
  match run:
    case Some{U32{+w}}:
      sure.by(Se.Zero(Nu.n32(), w), w, n, us, m, b, r, most, eh, hm, h, {==})
    case None{}:
      Unit{}

def ends(s: Maybe<&2, Me.St>, +n: U32, +c: Sh.Code, +us: Vs(), +vs: Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +e: {Me.Code.run(c, 0, 0, 0, vs, m) == s : Maybe<&2, Me.St>}, h: Fine(n, m)) -> Cf(n, Mk.Ends(s, us, b, r)):
  match s e:
    case Some{Me.St{+ws, +m2}} +e1:
      at(n, m, m2, ran(c, vs, m, ws, m2, e1), h)
    case None{} _:
      Unit{}

def step.if(q: Bool, +n: U32, +us: Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +eh: {Md.Has.host(most) == True{} : Bool}, +hm: Yes(U32.is_lt(Md.Cap(most), 65536)), +h: Fine(n, m)) -> Cf(n, Bool.pick(Md.Cfg, q, Mk.Mark(Md.Cfg.on{us, m, b, r}), Su.Step(Md.Cfg.on{us, m, b, r}, most))):
  match q:
    case True{}:
      may(Mk.Calm(Me.Read(m, 0, 0)), n, Mk.Ends(Mk.Turn(us, m), us, b, Mk.Taken(r)), ends(Mk.Turn(us, m), n, G.Group.turn(), us, List.append(&2, U32, us, Mk.Owns(Mk.Two(us))), m, b, Mk.Taken(r), {==}, h))
    case False{}:
      sure(Me.At(U32, us, 0, 0), n, us, m, b, r, most, eh, hm, h)

def step(+n: U32, +us: Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +eh: {Md.Has.host(most) == True{} : Bool}, +hm: Yes(U32.is_lt(Md.Cap(most), 65536)), +h: Fine(n, m)) -> Cf(n, Mk.Step(Md.Cfg.on{us, m, b, r}, most)):
  step.if(Mk.Cfg.mark(Md.Cfg.on{us, m, b, r}), n, us, m, b, r, most, eh, hm, h)

# In pages
# --------
def cap.plain(b: Bool, +most: U32, +e: {Md.Plain(most) == b : Bool}, h: {(b || False{}) == True{} : Bool}) -> Yes(U32.is_lt(most, 65536)):
  match b e h:
    case True{} e0 _:
      e0
    case False{} _ no:
      K.ff(Yes(U32.is_lt(most, 65536)), no)

def cap.if(b: Bool, +most: U32, +e: {Md.Gives(most) == b : Bool}, +eh: {(Md.Plain(most) || b) == True{} : Bool}) -> Yes(U32.is_lt(Bool.pick(U32, b, 65535, most), 65536)):
  match b e eh:
    case True{} _ _:
      {==}
    case False{} _ h0:
      cap.plain(Md.Plain(most), most, {==}, h0)

def le.pages.if(b: Bool, +p: U32, +q: U32, +lp: Yes(U32.is_lt(p, 65536)), +lq: Yes(U32.is_lt(q, 65536)), +eb: {U32.is_lt(q, p) == b : Bool}, +l: Less(U32.mul(p, 16384), U32.mul(q, 16384))) -> Yes(U32.is_le(p, q)):
  match b:
    case False{}:
      Lh.big(q, p, eb)
    case True{}:
      +a = {Q.le.nat(U32.mul(q, 16384), U32.mul(p, 16384), Bo.u32.mul.page.le(q, p, Lh.le.of.nat(q, p, K.le.trans(U32.to_nat(q), 1n+U32.to_nat(q), U32.to_nat(p), K.le.succ(U32.to_nat(q), U32.to_nat(q), K.le.refl(U32.to_nat(q))), K.lt.le(U32.to_nat(q), U32.to_nat(p), Q.lt.nat(q, p, eb)))), lp)) : Less(U32.mul(q, 16384), U32.mul(p, 16384))}
      +e = {Td.same.nat(U32.mul(p, 16384), U32.mul(q, 16384), Li.le.eq(U32.to_nat(U32.mul(p, 16384)), U32.to_nat(U32.mul(q, 16384)), l, a)) : {U32.mul(p, 16384) == U32.mul(q, 16384) : U32}}
      %Td.one(p, q, lp, lq, Some{U32.mul(p, 16384)}, {==}, Equal.cong(U32, Mu(), x => Some{x}, U32.mul(p, 16384), U32.mul(q, 16384), e)) : Yes(U32.is_le(p, _))
      Lh.le.of.nat(p, p, K.le.refl(U32.to_nat(p)))

def le.pages(+p: U32, +q: U32, +m1: Mm.Buffers, +lp: Yes(U32.is_lt(p, 65536)), pq: F.Pages(m1, 1, q), h: Fine(U32.mul(p, 16384), m1)) -> Yes(U32.is_le(p, q)):
  (+lq, sq) = pq
  (+k, (sk, r)) = h
  (l, _) = r
  le.pages.if(U32.is_lt(q, p), p, q, lp, lq, {==}, (%K.some.inj(U32, k, U32.mul(q, 16384), Equal.trans(Mu(), Some{k}, W.Size(m1, 1), Some{U32.mul(q, 16384)}, Equal.sym(Mu(), W.Size(m1, 1), Some{k}, sk), sq)) : Less(U32.mul(p, 16384), _); l))

def whole(+m: Mm.Buffers, +p: U32, h: F.Pages(m, 1, p)) -> Fine(U32.mul(p, 16384), m):
  (+lp, s) = h
  (U32.mul(p, 16384), (s, (K.le.refl(U32.to_nat(U32.mul(p, 16384))), Pg.paged(p, lp))))

def model.pages(+m: Mm.Buffers, +v: Mm.Buffers, h: F.Pages.like(True{}, m, v)) -> Hp.Ex(U32, p => F.Pages(m, 1, p)):
  (_, h1) = h
  (+p, h2) = h1
  (+q, h3) = h2
  (_, h4) = h3
  (h5, _) = h4
  (a, _) = h5
  (p, a)

def lt.of(+m: Mm.Buffers, +p: U32, h: F.Pages(m, 1, p)) -> Yes(U32.is_lt(p, 65536)):
  (l, _) = h
  l

def both(+most: U32, +m: Mm.Buffers, +m1: Mm.Buffers, +p: U32, +pm: F.Pages(m, 1, p), g: Hp.Ex(U32, q => F.Pages(m1, 1, q)), h: Fine(U32.mul(p, 16384), m1)) -> Hp.Ex(U32, p => Hp.Ex(U32, q => Gc.And(Gc.And(F.Pages(m, 1, p), F.Pages(m1, 1, q)), Yes(U32.is_le(p, q))))):
  (+q, +pq) = g
  (p, (q, ((pm, pq), le.pages(p, q, m1, lt.of(m, p, pm), pq, h))))

def hosted(+us: Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +eh: {Md.Has.host(most) == True{} : Bool}, +us1: Vs(), +m1: Mm.Buffers, +b1: Nat, +r1: Md.Rest, e: {Mk.Step(Md.Cfg.on{us, m, b, r}, most) == Md.Cfg.on{us1, m1, b1, r1} : Md.Cfg},
  a: Hp.Ex(U32, p => F.Pages(m, 1, p)), g: Hp.Ex(U32, q => F.Pages(m1, 1, q))) -> Hp.Ex(U32, p => Hp.Ex(U32, q => Gc.And(Gc.And(F.Pages(m, 1, p), F.Pages(m1, 1, q)), Yes(U32.is_le(p, q))))):
  (+p, +pm) = a
  both(most, m, m1, p, pm, g, (%e : Cf(U32.mul(p, 16384), _); step(U32.mul(p, 16384), us, m, b, r, most, eh, cap.if(Md.Gives(most), most, {==}, eh), whole(m, p, pm))))

def swells.if(t: Bool, +us: Vs(), +m: Mm.Buffers, +b: Nat, +r: Md.Rest, +most: U32, +us1: Vs(), +m1: Mm.Buffers, +b1: Nat, +r1: Md.Rest, +v: Mm.Buffers, +u: Mm.Buffers, e: {Mk.Step(Md.Cfg.on{us, m, b, r}, most) == Md.Cfg.on{us1, m1, b1, r1} : Md.Cfg},
  +et: {Md.Has.host(most) == t : Bool}, a: F.Pages.like(t, m, v), g: F.Pages.like(t, m1, u)) -> F.Swells(most, Md.Cfg.on{us, m, b, r}, Md.Cfg.on{us1, m1, b1, r1}):
  match t et a g:
    case False{} +et0 _ _:
      Inl{et0}
    case True{} +et0 a0 g0:
      Inr{hosted(us, m, b, r, most, et0, us1, m1, b1, r1, e, model.pages(m, v, a0), model.pages(m1, u, g0))}

def like.of(+two: Nat, +most: U32, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers, h: F.Alike(two, most, waits, m, v)) -> F.Pages.like(Md.Has.host(most), m, v):
  (_, h1) = h
  (_, h2) = h1
  (p, _) = h2
  p

# LEMMA
def swells(c: Md.Cfg, c1: Md.Cfg, +two: Nat, +most: U32, +waits: Bool, +wt: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, e: {Mk.Step(c, most) == c1 : Md.Cfg}, me: F.Meets(two, most, waits, c, d, v), ne: F.Meets(two, most, wt, c1, d1, u)) -> F.Swells(most, c, c1):
  match c c1 e me ne:
    case Md.Cfg.on{+us, +m, +b, +r} Md.Cfg.on{+us1, +m1, +b1, +r1} e0 Tuple{_, a} Tuple{_, g}:
      swells.if(Md.Has.host(most), us, m, b, r, most, us1, m1, b1, r1, v, u, e0, {==}, like.of(two, most, waits, m, v, a), like.of(two, most, wt, m1, u, g))
    case Md.Cfg.on{_, _, _, _} Md.Cfg.end{_} _ _ no:
      Empty.absurd(F.Swells(most, c, c1), no)
    case Md.Cfg.on{_, _, _, _} Md.Cfg.bad{} _ _ no:
      Empty.absurd(F.Swells(most, c, c1), no)
    case Md.Cfg.end{_} _ _ no _:
      Empty.absurd(F.Swells(most, c, c1), no)
    case Md.Cfg.bad{} _ _ no _:
      Empty.absurd(F.Swells(most, c, c1), no)

# the first part of each Par: the two meet at its start
def par.meets(ss: F.Sides(), +two: Nat, +most: U32, +waits: Bool, +last: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +c2: Md.Cfg, +d2: S.Cpu, +w: Mm.Buffers, h: F.Par(ss, two, most, waits, last, c, d, v, c2, d2, w)) -> F.Meets(two, most, waits, c, d, v):
  match ss h:
    case Nil{} Tuple{a, _}:
      a
    case Con{F.Side.turn{}, _} Tuple{a, _}:
      a
    case Con{F.Side.bulk{_, _}, _} Tuple{a, _}:
      a
    case Con{F.Side.front{_, _}, _} Tuple{a, _}:
      a
    case Con{F.Side.end{}, _} Tuple{a, _}:
      a
    case Con{F.Side.ask{_, _}, _} Tuple{a, _}:
      a
    case Con{F.Side.rest{_}, _} Tuple{a, _}:
      a

# LEMMA
def par.swells(ss: F.Sides(), +two: Nat, +most: U32, +waits: Bool, +wt: Bool, +last: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +c2: Md.Cfg, +d2: S.Cpu, +w: Mm.Buffers, me: F.Meets(two, most, waits, c, d, v), h: F.Par(ss, two, most, wt, last, Mk.Step(c, most), d1, u, c2, d2, w)) -> F.Swells(most, c, Mk.Step(c, most)):
  swells(c, Mk.Step(c, most), two, most, waits, wt, d, v, d1, u, {==}, me, par.meets(ss, two, most, wt, last, Mk.Step(c, most), d1, u, c2, d2, w, h))

# Each side in front
# -----------------
def turn(+ss: F.Sides(), +two: Nat, +most: U32, +waits: Bool, +last: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +c2: Md.Cfg, +d2: S.Cpu, +w: Mm.Buffers, +me: F.Meets(two, most, waits, c, d, v), bo: F.Turn.both(two, most, c, d, v, d1, u), hd: F.Heeds(waits, c), +h: F.Par(ss, two, most, False{}, last, Mk.Step(c, most), d1, u, c2, d2, w)) -> F.Par(Con{F.Side.turn{}, ss}, two, most, waits, last, c, d, v, c2, d2, w):
  (me, (d1, (u, (((bo, hd), par.swells(ss, two, most, waits, False{}, last, c, d, v, d1, u, c2, d2, w, me, h)), h))))

def bulk(+ss: F.Sides(), +two: Nat, +most: U32, +waits: Bool, +last: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +c2: Md.Cfg, +d2: S.Cpu, +w: Mm.Buffers, +me: F.Meets(two, most, waits, c, d, v), bo: F.Bulk.both(two, most, c, d, v, d1, u), +h: F.Par(ss, two, most, False{}, last, Mk.Step(c, most), d1, u, c2, d2, w)) -> F.Par(Con{F.Side.bulk{d1, u}, ss}, two, most, waits, last, c, d, v, c2, d2, w):
  (me, ((bo, par.swells(ss, two, most, waits, False{}, last, c, d, v, d1, u, c2, d2, w, me, h)), h))

def front(+ss: F.Sides(), +two: Nat, +most: U32, +waits: Bool, +last: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +c2: Md.Cfg, +d2: S.Cpu, +w: Mm.Buffers, +me: F.Meets(two, most, waits, c, d, v), bo: F.Front.both(two, most, c, d, v, d1, u), +h: F.Par(ss, two, most, False{}, last, Mk.Step(c, most), d1, u, c2, d2, w)) -> F.Par(Con{F.Side.front{d1, u}, ss}, two, most, waits, last, c, d, v, c2, d2, w):
  (me, ((bo, par.swells(ss, two, most, waits, False{}, last, c, d, v, d1, u, c2, d2, w, me, h)), h))

def end(+ss: F.Sides(), +two: Nat, +most: U32, +waits: Bool, +last: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +c2: Md.Cfg, +d2: S.Cpu, +w: Mm.Buffers, +me: F.Meets(two, most, waits, c, d, v), ov: F.Over(c, 0), wf: {waits == False{} : Bool}, +h: F.Par(ss, two, most, waits, last, Mk.Step(c, most), d, v, c2, d2, w)) -> F.Par(Con{F.Side.end{}, ss}, two, most, waits, last, c, d, v, c2, d2, w):
  (me, ((ov, (wf, par.swells(ss, two, most, waits, waits, last, c, d, v, d, v, c2, d2, w, me, h))), h))

def ask(+ss: F.Sides(), +lots: Bool, +two: Nat, +most: U32, +waits: Bool, +last: Bool, +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +u: Mm.Buffers, +c2: Md.Cfg, +d2: S.Cpu, +w: Mm.Buffers, +me: F.Meets(two, most, waits, c, d, v), ov: F.Over(c, 4), v0: S.Control.is(v, 0, 4), bp: N.Break.puts(v, u, two), lo: F.Lots(lots, most, v, u), fd: F.Fed(most, Mk.Step(c, most), v, u), +h: F.Par(ss, two, most, True{}, last, Mk.Step(c, most), d, u, c2, d2, w)) -> F.Par(Con{F.Side.ask{u, lots}, ss}, two, most, waits, last, c, d, v, c2, d2, w):
  (me, ((ov, v0), (((bp, (lo, fd)), par.swells(ss, two, most, waits, True{}, last, c, d, v, d, u, c2, d2, w, me, h)), h)))
