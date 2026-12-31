# Link: a write of a byte
# =======================
#
# put: Ins.put does what Native says, when the code after it does (ih).

import Base
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/shared/memory.bend as Mm
import ../../Model/shared/exec.bend as Ex
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/list.bend as Ls
import ../../shared/proofs/access.bend as A
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/step.bend as S
import ../../shared/proofs/run.bend as R
import ../../shared/proofs/memw.bend as Mw
import ../../shared/proofs/memstep.bend as Ms
import ../../shared/proofs/grow.bend as Gw
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./rel.bend as Re
import ./compare.bend as Cm
import ./place.bend as Pc
import ./state.bend as Sa
import ./sim_op.bend as Op
import ./sim_read.bend as Sr
import ./sim_load.bend as Sl
import ./sim_part.bend as Pa
import ./does.bend as Do
import ./moves.bend as Mo
import ./live.bend as Li
import ./ends.bend as En
import ./writes.bend as Wr
import ../../../../Shared/proofs/nums.bend as Nms

# The byte that Native puts
# -------------------------

def raw.zero(+b: Word(8n), +w: Nt.Wd, -n: Nu.Nums, +v: Word(Nms.n64()), +l: {Nat.is_lt(0n, 8n) == True{} : Bool}, e: {Some{Nt.Wd.raw{[b]}} == Some{w} : Maybe<&2, Nt.Wd>}) ->
  Re.Is(n, w, H.hi(Mw.nth.put(0n, 8n, v, b)), H.lo(Mw.nth.put(0n, 8n, v, b))):
  +x = Mw.nth.put(0n, 8n, v, b)
  %K.some.inj(Nt.Wd, Nt.Wd.raw{[b]}, w, e) : Re.Is(n, _, H.hi(x), H.lo(x))
  ({==}, ((%Equal.sym(Word(Nms.n64()), H.W64(H.hi(x), H.lo(x)), x, H.eta(x)) : {Mw.nth(0n, 8n, _) == b : Word(8n)}; Mw.nth.same(0n, 8n, v, b, l) : {Mw.nth(0n, 8n, H.W64(H.hi(x), H.lo(x))) == b : Word(8n)}), Unit{}))

def raw.next(c: Bool, +bs: Re.Bs(), +k: Nat, +b: Word(8n), +w: Nt.Wd, -n: Nu.Nums, +v: Word(Nms.n64()), +ec: {Nat.is_eq(List.length(&2, Word(8n), bs), 1n+k) == c : Bool}, +l: {Nat.is_lt(1n+k, 8n) == True{} : Bool}, h: Re.Bytes(bs, 0n, v), e: {Nt.Raw.put.if(c, bs, b) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  Re.Is(n, w, H.hi(Mw.nth.put(1n+k, 8n, v, b)), H.lo(Mw.nth.put(1n+k, 8n, v, b))):
  match c:
    case True{}:
      +x = Mw.nth.put(1n+k, 8n, v, b)
      +el = {K.eq.nat(List.length(&2, Word(8n), bs), 1n+k, ec) : {List.length(&2, Word(8n), bs) == 1n+k : Nat}}
      %K.some.inj(Nt.Wd, Nt.Wd.raw{List.append(&2, Word(8n), bs, [b])}, w, e) : Re.Is(n, _, H.hi(x), H.lo(x))
      ((%Equal.sym(Nat, List.length(&2, Word(8n), List.append(&2, Word(8n), bs, [b])), 1n+List.length(&2, Word(8n), bs), Ls.snoc.len(Word(8n), bs, b)) : {Nat.is_le(_, 8n) == True{} : Bool};
          %Equal.sym(Nat, List.length(&2, Word(8n), bs), 1n+k, el) : {Nat.is_le(1n+_, 8n) == True{} : Bool}; K.lt.le(1n+k, 8n, l)
          : {Nat.is_le(List.length(&2, Word(8n), List.append(&2, Word(8n), bs, [b])), 8n) == True{} : Bool}),
        (%Equal.sym(Word(Nms.n64()), H.W64(H.hi(x), H.lo(x)), x, H.eta(x)) : Re.Bytes(List.append(&2, Word(8n), bs, [b]), 0n, _);
         Wr.bytes.snoc(bs, 0n, 1n+k, v, b, Equal.trans(Nat, Nat.add(List.length(&2, Word(8n), bs), 0n), List.length(&2, Word(8n), bs), 1n+k, K.add.zero(List.length(&2, Word(8n), bs)), el), l, h)
         : Re.Bytes(List.append(&2, Word(8n), bs, [b]), 0n, H.W64(H.hi(x), H.lo(x)))))
    case False{}:
      K.none.some(Nt.Wd, Re.Is(n, w, H.hi(Mw.nth.put(1n+k, 8n, v, b)), H.lo(Mw.nth.put(1n+k, 8n, v, b))), w, e)

# the word g with the byte b in the place i
def raw.new(i: Nat, g: Nt.Wd, +b: Word(8n), +w: Nt.Wd, -n: Nu.Nums, +v: Word(Nms.n64()), +l: {Nat.is_lt(i, 8n) == True{} : Bool}, h: Re.Is(n, g, H.hi(v), H.lo(v)), e: {Nt.Raw.put(i, g, b) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  Re.Is(n, w, H.hi(Mw.nth.put(i, 8n, v, b)), H.lo(Mw.nth.put(i, 8n, v, b))):
  match i:
    case 0n:
      Nv.wd.at.f(Nms.n20(), Maybe<&2, Nt.Wd>, g, u => Nt.Raw.put(0n, u, b), _ => Some{Nt.Wd.raw{[b]}},
        _ => r => {r == Some{w} : Maybe<&2, Nt.Wd>} -> Re.Is(n, w, H.hi(Mw.nth.put(0n, 8n, v, b)), H.lo(Mw.nth.put(0n, 8n, v, b))),
        _ => e0 => raw.zero(b, w, n, v, l, e0), {==}, _ => e0 => raw.zero(b, w, n, v, l, e0))(e)
    case 1n++k:
      Nv.wd.at.f(Nms.n20(), Maybe<&2, Nt.Wd>, g, u => Nt.Raw.put(1n+k, u, b), _ => None{},
        u => r => Re.Is(n, u, H.hi(v), H.lo(v)) -> {r == Some{w} : Maybe<&2, Nt.Wd>} -> Re.Is(n, w, H.hi(Mw.nth.put(1n+k, 8n, v, b)), H.lo(Mw.nth.put(1n+k, 8n, v, b))),
        _ => _ => e0 => K.none.some(Nt.Wd, Re.Is(n, w, H.hi(Mw.nth.put(1n+k, 8n, v, b)), H.lo(Mw.nth.put(1n+k, 8n, v, b))), w, e0), {==},
        bs => h0 => e0 => raw.next(Nat.is_eq(List.length(&2, Word(8n), bs), 1n+k), bs, k, b, w, n, v, {==}, l,
          (%H.eta(v) : Re.Bytes(bs, 0n, _); K.p2.snd({Nat.is_le(List.length(&2, Word(8n), bs), 8n) == True{} : Bool}, Re.Bytes(bs, 0n, H.W64(H.hi(v), H.lo(v))), h0) : Re.Bytes(bs, 0n, v)), e0))(h, e)

# The code
# --------

def StoreCont(+x: En.Run, +ys: Pc.Is(), f: Nt.State -> Nt.Res) -> Type:
  @+m2: Sa.Wds() -> @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: En.Run.live(En.Run.with_m(x, mem2, m2)) -> En.Run.code(En.Run.with_m(x, mem2, m2), f(En.Run.state.m(x, m2)), h2, l2, ys)

def ByteGet(+x: En.Run, -d0: Maybe<&2, Nt.Wd>, +e: Nt.Exp, +ys: Pc.Is(), +y: U32) -> Type:
  @+c: Nt.Wd -> @ec: {d0 == Some{c} : Maybe<&2, Nt.Wd>} -> @+h2: U32 -> @+l2: U32 -> Sr.Gets(En.Run.pl(x), Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.store8{}, ys}), Con{Fg.El.u{y}, Nil{}}, h2, l2, Con{Em.Instr.store8{}, ys}, Con{Fg.El.u{y}, Nil{}}, c)

def run.word(x: En.Run, +j: Nat, lv: En.Run.live(x)) -> Re.Is(En.Run.n(x), Nt.Mem.get(En.Run.m(x), j), H.hi(Ms.Mem.word(j, En.Run.mem(x))), H.lo(Ms.Mem.word(j, En.Run.mem(x)))):
  match x:
    case En.Run{_, +fx, +o, +n, +z, +bs, +callers, +cs, +base, +ls, +t, +gl, +mem, +ws, +m, +gs, +pages, +max, +oks, +hp}:
      Sa.sees.word(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, hp, ws, m, gs, pages, j, Li.sees(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, o, z, S.Env{bs, 1n, callers, cs}, base, oks, lv))

# the byte is on the stack, after its address
def put.byte(x: En.Run, +b0: Bool, +b1: Bool, +b2: Bool, +y: U32, +j: Nat, +b: Word(8n), +w: Nt.Wd, +r: Nt.Res, +h: U32, +l: U32, +ys: Pc.Is(), +lv: En.Run.live(x), +c0: R.Cfg, +q0: Nat, +hi: U32, +lo: U32, +has: A.Has(En.Run.pages(x), j), +ne: {Nat.is_eq(j, Nt.Flat.at()) == False{} : Bool},
  hw: Re.Is(En.Run.n(x), w, H.hi(Wr.New(b0, b1, b2, j, Ms.Two.b(En.Run.mem(x)), b)), H.lo(Wr.New(b0, b1, b2, j, Ms.Two.b(En.Run.mem(x)), b))),
  ey: @has: A.Has(En.Run.pages(x), j) -> {y == U32.from_nat(A.Addr(b0, b1, b2, j)) : U32},
  rb: Re.Is(En.Run.n(x), Nt.Wd.word{8n, b}, hi, lo),
  pre: R.Goes(En.Run.fx(x), c0, En.Run.pos(x, Con{Em.Instr.store8{}, ys}, Con{Fg.El.w{hi, lo}, Con{Fg.El.u{y}, Nil{}}}, h, l), q0, En.Run.cost(x, Con{Em.Instr.store8{}, ys})),
  ih: @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: En.Run.live(En.Run.with_m(x, mem2, Nt.Wds.set(En.Run.m(x), j, w))) -> En.Run.code(En.Run.with_m(x, mem2, Nt.Wds.set(En.Run.m(x), j, w)), r, h2, l2, ys)) -> En.Run.does(x, r, c0, q0):
  match x:
    case En.Run{+k, +fx, +o, +n, +z, +bs, +callers, +cs, +base, +ls, +t, +gl, +mem, +ws, +m, +gs, +pages, +max, +oks, +hp}:
      (_, (e1, e2)) = rb
      +mem2 = {Ms.Mem.byte.set(b0, b1, b2, j, mem, b) : Ms.Two}
      +few = Li.is_few(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)
      +pre2 = {(%ey(has) : R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.store8{}, ys}, Con{Fg.El.w{3344, Ms.Byte(b)}, Con{Fg.El.u{_}, Nil{}}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Con{Em.Instr.store8{}, ys}, n, z)); %e1 : R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.store8{}, ys}, Con{Fg.El.w{_, Ms.Byte(b)}, Con{Fg.El.u{y}, Nil{}}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Con{Em.Instr.store8{}, ys}, n, z)); %e2 : R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.store8{}, ys}, Con{Fg.El.w{hi, _}, Con{Fg.El.u{y}, Nil{}}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Con{Em.Instr.store8{}, ys}, n, z)); pre : R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.store8{}, ys}, Con{Fg.El.w{hi, lo}, Con{Fg.El.u{y}, Nil{}}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Con{Em.Instr.store8{}, ys}, n, z))) : R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.store8{}, ys}, Con{Fg.El.w{3344, Ms.Byte(b)}, Con{Fg.El.u{U32.from_nat(A.Addr(b0, b1, b2, j))}, Nil{}}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Con{Em.Instr.store8{}, ys}, n, z))}
      En.go(r, k, fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.store8{}, ys}, Con{Fg.El.w{3344, Ms.Byte(b)}, Con{Fg.El.u{U32.from_nat(A.Addr(b0, b1, b2, j))}, Nil{}}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), En.Depth(bs), q0, Mo.Cost(Con{Em.Instr.store8{}, ys}, n, z), o, n, callers, cs, pre2,
        En.go(r, k, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.store8{}, ys}, Con{Fg.El.w{3344, Ms.Byte(b)}, Con{Fg.El.u{U32.from_nat(A.Addr(b0, b1, b2, j))}, Nil{}}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ys, Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem2, oks)), En.Depth(bs), Mo.Cost(Con{Em.Instr.store8{}, ys}, n, z), Mo.Cost(ys, n, z), o, n, callers, cs,
          Mo.store8(fx, S.Env{bs, 1n, callers, cs}, n, z, base, ls, t, h, l, o, gl, pages, mem, oks, b0, b1, b2, j, 3344, b, ys, Nil{}, few, has),
          ih(mem2, h, l, Li.make(fx, n, hp, ws, ls, t, gl, mem2, Nt.Wds.set(m, j, w), gs, pages, max, Li.locs(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Li.regs(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), (%K.add.zero(j) : Sa.Mems(Nt.Wds.set(m, j, w), 0n, A.Mem.byte.set(b0, b1, b2, _, Ms.Two.b(mem), b), n); Wr.mems.byte(m, j, 0n, pages, Ms.Two.b(mem), w, b, b0, b1, b2, n, few, (%Equal.sym(Nat, Nat.add(j, 0n), j, K.add.zero(j)) : A.Has(pages, _); has : A.Has(pages, Nat.add(j, 0n))), Li.in.first(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Li.mems(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), (%Equal.sym(Nat, Nat.add(j, 0n), j, K.add.zero(j)) : Re.Is(n, w, H.hi(Wr.New(b0, b1, b2, _, Ms.Two.b(mem), b)), H.lo(Wr.New(b0, b1, b2, _, Ms.Two.b(mem), b))); hw : Re.Is(n, w, H.hi(Wr.New(b0, b1, b2, Nat.add(j, 0n), Ms.Two.b(mem), b)), H.lo(Wr.New(b0, b1, b2, Nat.add(j, 0n), Ms.Two.b(mem), b))))) : Sa.Mems(Nt.Wds.set(m, j, w), 0n, A.Mem.byte.set(b0, b1, b2, j, Ms.Two.b(mem), b), n)), Wr.within.set(m, j, w, pages, max, mem, A.Mem.byte.set(b0, b1, b2, j, Ms.Two.b(mem), b), n, has, ne, Li.in(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)), K.p2.fst({Nat.is_le(pages, max) == True{} : Bool}, {max == Gw.Limit(Ex.Wasm.Fixed.pages(fx)) : Nat}, Li.most(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)), Li.fixed(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Li.shape(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)))))

def store.is(c: Bool, +x: En.Run, +b0: Bool, +b1: Bool, +b2: Bool, +y: U32, +j: Nat, +b: Word(8n), +w: Nt.Wd, f: Nt.State -> Nt.Res, +h: U32, +l: U32, +ys: Pc.Is(), +lv: En.Run.live(x), +c0: R.Cfg, +q0: Nat, +hi: U32, +lo: U32,
  +ec: {(Nt.Mem.has(j, En.Run.pages(x)) && Bool.not(Nat.is_eq(j, Nt.Flat.at()))) == c : Bool},
  hw: Re.Is(En.Run.n(x), w, H.hi(Wr.New(b0, b1, b2, j, Ms.Two.b(En.Run.mem(x)), b)), H.lo(Wr.New(b0, b1, b2, j, Ms.Two.b(En.Run.mem(x)), b))),
  ey: @has: A.Has(En.Run.pages(x), j) -> {y == U32.from_nat(A.Addr(b0, b1, b2, j)) : U32},
  rb: Re.Is(En.Run.n(x), Nt.Wd.word{8n, b}, hi, lo),
  pre: R.Goes(En.Run.fx(x), c0, En.Run.pos(x, Con{Em.Instr.store8{}, ys}, Con{Fg.El.w{hi, lo}, Con{Fg.El.u{y}, Nil{}}}, h, l), q0, En.Run.cost(x, Con{Em.Instr.store8{}, ys})),
  ih: StoreCont(x, ys, f)) -> En.Run.does(x, Nt.Res.state(Nt.State.store.if(c, j, w, En.Run.m(x), En.Run.gs(x), En.Run.pages(x), En.Run.max(x), En.Run.oks(x)), f), c0, q0):
  match c:
    case True{}:
      put.byte(x, b0, b1, b2, y, j, b, w, f(En.Run.state.m(x, Nt.Wds.set(En.Run.m(x), j, w))), h, l, ys, lv, c0, q0, hi, lo,
        (%Sr.has.eq(j, En.Run.pages(x)) : {_ == True{} : Bool}; K.and.l(Nt.Mem.has(j, En.Run.pages(x)), Bool.not(Nat.is_eq(j, Nt.Flat.at())), ec) : A.Has(En.Run.pages(x), j)),
        K.not.t(Nat.is_eq(j, Nt.Flat.at()), K.and.r(Nt.Mem.has(j, En.Run.pages(x)), Bool.not(Nat.is_eq(j, Nt.Flat.at())), ec)), hw, ey, rb, pre, ih(Nt.Wds.set(En.Run.m(x), j, w)))
    case False{}:
      Unit{}

def put.word(a: Maybe<&2, Nt.Wd>, +x: En.Run, +b0: Bool, +b1: Bool, +b2: Bool, +y: U32, +j: Nat, +b: Word(8n), f: Nt.State -> Nt.Res, +h: U32, +l: U32, +ys: Pc.Is(), +lv: En.Run.live(x), +c0: R.Cfg, +q0: Nat, +hi: U32, +lo: U32,
  +ea: {Nt.Raw.put(Mw.place(b0, b1, b2), Nt.Mem.get(En.Run.m(x), j), b) == a : Maybe<&2, Nt.Wd>}, +li: {Nat.is_lt(Mw.place(b0, b1, b2), 8n) == True{} : Bool},
  +hg: Re.Is(En.Run.n(x), Nt.Mem.get(En.Run.m(x), j), H.hi(Ms.Mem.word(j, En.Run.mem(x))), H.lo(Ms.Mem.word(j, En.Run.mem(x)))),
  ey: @has: A.Has(En.Run.pages(x), j) -> {y == U32.from_nat(A.Addr(b0, b1, b2, j)) : U32},
  rb: Re.Is(En.Run.n(x), Nt.Wd.word{8n, b}, hi, lo),
  pre: R.Goes(En.Run.fx(x), c0, En.Run.pos(x, Con{Em.Instr.store8{}, ys}, Con{Fg.El.w{hi, lo}, Con{Fg.El.u{y}, Nil{}}}, h, l), q0, En.Run.cost(x, Con{Em.Instr.store8{}, ys})),
  ih: StoreCont(x, ys, f)) -> En.Run.does(x, Nt.Res.state(Nt.State.put.of(a, En.Run.state(x), j), f), c0, q0):
  match a:
    case Some{+w}:
      store.is(Nt.Mem.has(j, En.Run.pages(x)) && Bool.not(Nat.is_eq(j, Nt.Flat.at())), x, b0, b1, b2, y, j, b, w, f, h, l, ys, lv, c0, q0, hi, lo, {==},
        raw.new(Mw.place(b0, b1, b2), Nt.Mem.get(En.Run.m(x), j), b, w, En.Run.n(x), Ms.Mem.word(j, En.Run.mem(x)), li, hg, ea), ey, rb, pre, ih)
    case None{}:
      Unit{}

# the word of the last expression must be a byte
def put.len(q: Nat, +b: Word(q), +x: En.Run, +b0: Bool, +b1: Bool, +b2: Bool, +y: U32, +j: Nat, f: Nt.State -> Nt.Res, +h: U32, +l: U32, +ys: Pc.Is(), +lv: En.Run.live(x), +c0: R.Cfg, +q0: Nat, +hi: U32, +lo: U32,
  +li: {Nat.is_lt(Mw.place(b0, b1, b2), 8n) == True{} : Bool},
  +hg: Re.Is(En.Run.n(x), Nt.Mem.get(En.Run.m(x), j), H.hi(Ms.Mem.word(j, En.Run.mem(x))), H.lo(Ms.Mem.word(j, En.Run.mem(x)))),
  ey: @has: A.Has(En.Run.pages(x), j) -> {y == U32.from_nat(A.Addr(b0, b1, b2, j)) : U32},
  rb: Re.Is(En.Run.n(x), Nt.Wd.word{q, b}, hi, lo),
  pre: R.Goes(En.Run.fx(x), c0, En.Run.pos(x, Con{Em.Instr.store8{}, ys}, Con{Fg.El.w{hi, lo}, Con{Fg.El.u{y}, Nil{}}}, h, l), q0, En.Run.cost(x, Con{Em.Instr.store8{}, ys})),
  ih: StoreCont(x, ys, f)) -> En.Run.does(x, Nt.Res.byte(Some{Nt.Wd.word{q, b}}, by => Nt.Res.state(Nt.State.put(En.Run.state(x), Nt.Place{j, Mw.place(b0, b1, b2)}, by), f)), c0, q0):
  match q:
    case 8n:
      put.word(Nt.Raw.put(Mw.place(b0, b1, b2), Nt.Mem.get(En.Run.m(x), j), b), x, b0, b1, b2, y, j, b, f, h, l, ys, lv, c0, q0, hi, lo, {==}, li, hg, ey, rb, pre, ih)
    case 0n: Unit{}
    case 1n: Unit{}
    case 2n: Unit{}
    case 3n: Unit{}
    case 4n: Unit{}
    case 5n: Unit{}
    case 6n: Unit{}
    case 7n: Unit{}
    case 9n+_: Unit{}

def put.at(c: Nt.Wd, +x: En.Run, +b0: Bool, +b1: Bool, +b2: Bool, +y: U32, +j: Nat, f: Nt.State -> Nt.Res, +h: U32, +l: U32, +ys: Pc.Is(), +lv: En.Run.live(x), +c0: R.Cfg, +q0: Nat, +hi: U32, +lo: U32,
  +li: {Nat.is_lt(Mw.place(b0, b1, b2), 8n) == True{} : Bool},
  +hg: Re.Is(En.Run.n(x), Nt.Mem.get(En.Run.m(x), j), H.hi(Ms.Mem.word(j, En.Run.mem(x))), H.lo(Ms.Mem.word(j, En.Run.mem(x)))),
  ey: @has: A.Has(En.Run.pages(x), j) -> {y == U32.from_nat(A.Addr(b0, b1, b2, j)) : U32},
  rb: Re.Is(En.Run.n(x), c, hi, lo),
  pre: R.Goes(En.Run.fx(x), c0, En.Run.pos(x, Con{Em.Instr.store8{}, ys}, Con{Fg.El.w{hi, lo}, Con{Fg.El.u{y}, Nil{}}}, h, l), q0, En.Run.cost(x, Con{Em.Instr.store8{}, ys})),
  ih: StoreCont(x, ys, f)) -> En.Run.does(x, Nt.Res.byte(Some{c}, by => Nt.Res.state(Nt.State.put(En.Run.state(x), Nt.Place{j, Mw.place(b0, b1, b2)}, by), f)), c0, q0):
  Nv.wd.at.f(8n, Nt.Res, c, u => Nt.Res.byte(Some{u}, by => Nt.Res.state(Nt.State.put(En.Run.state(x), Nt.Place{j, Mw.place(b0, b1, b2)}, by), f)), _ => Nt.Res.wrong{},
    u => res => Re.Is(En.Run.n(x), u, hi, lo) -> En.Run.does(x, res, c0, q0),
    _ => _ => Unit{}, {==},
    q => b => rb0 => put.len(q, b, x, b0, b1, b2, y, j, f, h, l, ys, lv, c0, q0, hi, lo, li, hg, ey, rb0, pre, ih))(rb)

def put.got(+c: Nt.Wd, +x: En.Run, +b0: Bool, +b1: Bool, +b2: Bool, +y: U32, +j: Nat, f: Nt.State -> Nt.Res, +e: Nt.Exp, +h: U32, +l: U32, +ys: Pc.Is(), +lv: En.Run.live(x), +c0: R.Cfg, +q0: Nat,
  +li: {Nat.is_lt(Mw.place(b0, b1, b2), 8n) == True{} : Bool},
  +hg: Re.Is(En.Run.n(x), Nt.Mem.get(En.Run.m(x), j), H.hi(Ms.Mem.word(j, En.Run.mem(x))), H.lo(Ms.Mem.word(j, En.Run.mem(x)))),
  ey: @has: A.Has(En.Run.pages(x), j) -> {y == U32.from_nat(A.Addr(b0, b1, b2, j)) : U32},
  pre: R.Goes(En.Run.fx(x), c0, En.Run.pos(x, Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.store8{}, ys}), Con{Fg.El.u{y}, Nil{}}, h, l), q0, En.Run.cost(x, Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.store8{}, ys}))),
  ih: StoreCont(x, ys, f),
  q: Sr.Gets(En.Run.pl(x), Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.store8{}, ys}), Con{Fg.El.u{y}, Nil{}}, h, l, Con{Em.Instr.store8{}, ys}, Con{Fg.El.u{y}, Nil{}}, c)) ->
  En.Run.does(x, Nt.Res.byte(Some{c}, by => Nt.Res.state(Nt.State.put(En.Run.state(x), Nt.Place{j, Mw.place(b0, b1, b2)}, by), f)), c0, q0):
  (+hi, (+lo, (ri, (+h2, (+l2, to))))) = q
  put.at(c, x, b0, b1, b2, y, j, f, h2, l2, ys, lv, c0, q0, hi, lo, li, hg, ey, ri,
    R.trans(En.Run.fx(x), c0, En.Run.pos(x, Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.store8{}, ys}), Con{Fg.El.u{y}, Nil{}}, h, l), En.Run.pos(x, Con{Em.Instr.store8{}, ys}, Con{Fg.El.w{hi, lo}, Con{Fg.El.u{y}, Nil{}}}, h2, l2), q0, En.Run.cost(x, Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.store8{}, ys})), En.Run.cost(x, Con{Em.Instr.store8{}, ys}), pre, to), ih)

def put.val(d: Maybe<&2, Nt.Wd>, -d0: Maybe<&2, Nt.Wd>, +ed: {d0 == d : Maybe<&2, Nt.Wd>}, +x: En.Run, +b0: Bool, +b1: Bool, +b2: Bool, +y: U32, +j: Nat, f: Nt.State -> Nt.Res, +e: Nt.Exp, +h: U32, +l: U32, +ys: Pc.Is(), +lv: En.Run.live(x), +c0: R.Cfg, +q0: Nat,
  +li: {Nat.is_lt(Mw.place(b0, b1, b2), 8n) == True{} : Bool},
  +hg: Re.Is(En.Run.n(x), Nt.Mem.get(En.Run.m(x), j), H.hi(Ms.Mem.word(j, En.Run.mem(x))), H.lo(Ms.Mem.word(j, En.Run.mem(x)))),
  ey: @has: A.Has(En.Run.pages(x), j) -> {y == U32.from_nat(A.Addr(b0, b1, b2, j)) : U32},
  ge: ByteGet(x, d0, e, ys, y),
  pre: R.Goes(En.Run.fx(x), c0, En.Run.pos(x, Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.store8{}, ys}), Con{Fg.El.u{y}, Nil{}}, h, l), q0, En.Run.cost(x, Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.store8{}, ys}))),
  ih: StoreCont(x, ys, f)) -> En.Run.does(x, Nt.Res.byte(d, by => Nt.Res.state(Nt.State.put(En.Run.state(x), Nt.Place{j, Mw.place(b0, b1, b2)}, by), f)), c0, q0):
  match d:
    case Some{+c}:
      put.got(c, x, b0, b1, b2, y, j, f, e, h, l, ys, lv, c0, q0, li, hg, ey, pre, ih, ge(c, ed, h, l))
    case None{}:
      Unit{}

def put.nth.at(+b0: Bool, +b1: Bool, +b2: Bool, +x: En.Run, +j: Nat, +a0: Nat, +c0: Nat, +d: Maybe<&2, Nt.Wd>, -d0: Maybe<&2, Nt.Wd>, +ed: {d0 == d : Maybe<&2, Nt.Wd>}, f: Nt.State -> Nt.Res, +e: Nt.Exp, +h: U32, +l: U32, +ys: Pc.Is(), +lv: En.Run.live(x), +c1: R.Cfg, +q1: Nat,
  +fb: {N.fits(Nms.n32(), a0) == True{} : Bool}, +fc: {N.fits(Nms.n32(), c0) == True{} : Bool},
  +es: {Nat.add(c0, Q.times2(3n, a0)) == A.Addr(b0, b1, b2, j) : Nat},
  +li: {Nat.is_lt(Mw.place(b0, b1, b2), 8n) == True{} : Bool},
  +hg: Re.Is(En.Run.n(x), Nt.Mem.get(En.Run.m(x), j), H.hi(Ms.Mem.word(j, En.Run.mem(x))), H.lo(Ms.Mem.word(j, En.Run.mem(x)))),
  ge: ByteGet(x, d0, e, ys, U32.add(Op.Al(a0), U32.from_nat(c0))),
  pre: R.Goes(En.Run.fx(x), c1, En.Run.pos(x, Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.store8{}, ys}), Con{Fg.El.u{U32.add(Op.Al(a0), U32.from_nat(c0))}, Nil{}}, h, l), q1, En.Run.cost(x, Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.store8{}, ys}))),
  ih: StoreCont(x, ys, f)) -> En.Run.does(x, Nt.Res.place(Some{Nt.Place{j, Mw.place(b0, b1, b2)}}, p => Nt.Res.byte(d, by => Nt.Res.state(Nt.State.put(En.Run.state(x), p, by), f))), c1, q1):
  put.val(d, d0, ed, x, b0, b1, b2, U32.add(Op.Al(a0), U32.from_nat(c0)), j, f, e, h, l, ys, lv, c1, q1, li, hg,
    has => Sl.byte.low(b0, b1, b2, j, a0, c0, fb, fc, Ms.has.byte(b0, b1, b2, En.Run.pages(x), j, En.Run.few(x, lv), has), es), ge, pre, ih)

# the byte i of the word j
def put.nth(i: Nat, +x: En.Run, +j: Nat, +a0: Nat, +c0: Nat, +d: Maybe<&2, Nt.Wd>, -d0: Maybe<&2, Nt.Wd>, +ed: {d0 == d : Maybe<&2, Nt.Wd>}, f: Nt.State -> Nt.Res, +e: Nt.Exp, +h: U32, +l: U32, +ys: Pc.Is(), +lv: En.Run.live(x), +c1: R.Cfg, +q1: Nat,
  +fb: {N.fits(Nms.n32(), a0) == True{} : Bool}, +fc: {N.fits(Nms.n32(), c0) == True{} : Bool},
  +es: {Nat.add(c0, Q.times2(3n, a0)) == Nat.add(i, Q.times2(3n, j)) : Nat}, +li: {Nat.is_lt(i, 8n) == True{} : Bool},
  +hg: Re.Is(En.Run.n(x), Nt.Mem.get(En.Run.m(x), j), H.hi(Ms.Mem.word(j, En.Run.mem(x))), H.lo(Ms.Mem.word(j, En.Run.mem(x)))),
  ge: ByteGet(x, d0, e, ys, U32.add(Op.Al(a0), U32.from_nat(c0))),
  pre: R.Goes(En.Run.fx(x), c1, En.Run.pos(x, Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.store8{}, ys}), Con{Fg.El.u{U32.add(Op.Al(a0), U32.from_nat(c0))}, Nil{}}, h, l), q1, En.Run.cost(x, Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.store8{}, ys}))),
  ih: StoreCont(x, ys, f)) -> En.Run.does(x, Nt.Res.place(Some{Nt.Place{j, i}}, p => Nt.Res.byte(d, by => Nt.Res.state(Nt.State.put(En.Run.state(x), p, by), f))), c1, q1):
  match i:
    case 0n: put.nth.at(False{}, False{}, False{}, x, j, a0, c0, d, d0, ed, f, e, h, l, ys, lv, c1, q1, fb, fc, es, {==}, hg, ge, pre, ih)
    case 1n: put.nth.at(True{}, False{}, False{}, x, j, a0, c0, d, d0, ed, f, e, h, l, ys, lv, c1, q1, fb, fc, es, {==}, hg, ge, pre, ih)
    case 2n: put.nth.at(False{}, True{}, False{}, x, j, a0, c0, d, d0, ed, f, e, h, l, ys, lv, c1, q1, fb, fc, es, {==}, hg, ge, pre, ih)
    case 3n: put.nth.at(True{}, True{}, False{}, x, j, a0, c0, d, d0, ed, f, e, h, l, ys, lv, c1, q1, fb, fc, es, {==}, hg, ge, pre, ih)
    case 4n: put.nth.at(False{}, False{}, True{}, x, j, a0, c0, d, d0, ed, f, e, h, l, ys, lv, c1, q1, fb, fc, es, {==}, hg, ge, pre, ih)
    case 5n: put.nth.at(True{}, False{}, True{}, x, j, a0, c0, d, d0, ed, f, e, h, l, ys, lv, c1, q1, fb, fc, es, {==}, hg, ge, pre, ih)
    case 6n: put.nth.at(False{}, True{}, True{}, x, j, a0, c0, d, d0, ed, f, e, h, l, ys, lv, c1, q1, fb, fc, es, {==}, hg, ge, pre, ih)
    case 7n: put.nth.at(True{}, True{}, True{}, x, j, a0, c0, d, d0, ed, f, e, h, l, ys, lv, c1, q1, fb, fc, es, {==}, hg, ge, pre, ih)
    case 8n++i0:
      K.lt.zero(En.Run.does(x, Nt.Res.place(Some{Nt.Place{j, 8n+i0}}, p => Nt.Res.byte(d, by => Nt.Res.state(Nt.State.put(En.Run.state(x), p, by), f))), c1, q1), i0, li)

def put.place(pl: Nt.Place, +x: En.Run, +a0: Nat, +c0: Nat, +d: Maybe<&2, Nt.Wd>, -d0: Maybe<&2, Nt.Wd>, +ed: {d0 == d : Maybe<&2, Nt.Wd>}, f: Nt.State -> Nt.Res, +e: Nt.Exp, +h: U32, +l: U32, +ys: Pc.Is(), +lv: En.Run.live(x), +c1: R.Cfg, +q1: Nat,
  +fb: {N.fits(Nms.n32(), a0) == True{} : Bool}, +fc: {N.fits(Nms.n32(), c0) == True{} : Bool}, +ep: {Nt.Place.of(c0, a0) == pl : Nt.Place},
  ge: ByteGet(x, d0, e, ys, U32.add(Op.Al(a0), U32.from_nat(c0))),
  pre: R.Goes(En.Run.fx(x), c1, En.Run.pos(x, Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.store8{}, ys}), Con{Fg.El.u{U32.add(Op.Al(a0), U32.from_nat(c0))}, Nil{}}, h, l), q1, En.Run.cost(x, Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.store8{}, ys}))),
  ih: StoreCont(x, ys, f)) -> En.Run.does(x, Nt.Res.place(Some{pl}, p => Nt.Res.byte(d, by => Nt.Res.state(Nt.State.put(En.Run.state(x), p, by), f))), c1, q1):
  match pl:
    case Nt.Place{+j, +i}:
      put.nth(i, x, j, a0, c0, d, d0, ed, f, e, h, l, ys, lv, c1, q1, fb, fc,
        (%ep : {Nat.add(c0, Q.times2(3n, a0)) == Nat.add(Op.Place.rest(_), Q.times2(3n, Op.Place.word(_))) : Nat}; Op.place.sum(c0, a0) : {Nat.add(c0, Q.times2(3n, a0)) == Nat.add(i, Q.times2(3n, j)) : Nat}),
        (%ep : {Nat.is_lt(Op.Place.rest(_), 8n) == True{} : Bool}; Op.place.few(c0, a0) : {Nat.is_lt(i, 8n) == True{} : Bool}),
        run.word(x, j, lv), ge, pre, ih)

# the code adds the two words
def put.num(+x: En.Run, +a0: Nat, +c0: Nat, +d: Maybe<&2, Nt.Wd>, -d0: Maybe<&2, Nt.Wd>, +ed: {d0 == d : Maybe<&2, Nt.Wd>}, f: Nt.State -> Nt.Res, +e: Nt.Exp, +h: U32, +l: U32, +ys: Pc.Is(), +lv: En.Run.live(x), +c1: R.Cfg, +q1: Nat,
  +hx: U32, +lx: U32, +hy: U32, +ly: U32, rx: Re.Is(En.Run.n(x), Nt.Wd.adr{a0}, hx, lx), ry: Re.Is(En.Run.n(x), Nt.Wd.num{c0}, hy, ly),
  ge: @+y: U32 -> ByteGet(x, d0, e, ys, y),
  pre: R.Goes(En.Run.fx(x), c1, En.Run.pos(x, Em.Put.add(Em.Put.wrap(Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.store8{}, ys}))), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, Nil{}}}, h, l), q1, En.Run.cost(x, Em.Put.add(Em.Put.wrap(Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.store8{}, ys}))))),
  ih: StoreCont(x, ys, f)) -> En.Run.does(x, Nt.Res.place(Nt.Wd.place(Some{Nt.Wd.adr{a0}}, Some{Nt.Wd.num{c0}}), p => Nt.Res.byte(d, by => Nt.Res.state(Nt.State.put(En.Run.state(x), p, by), f))), c1, q1):
  (+ox, (qx1, qx2)) = rx
  (+oy, (qy1, qy2)) = ry
  +cd = Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.store8{}, ys})
  +cd0 = Em.Put.add(Em.Put.wrap(cd))
  +pre2 = {(%qx1 : R.Goes(En.Run.fx(x), c1, En.Run.pos(x, cd0, Con{Fg.El.w{0, U32.from_nat(c0)}, Con{Fg.El.w{_, Op.Al(a0)}, Nil{}}}, h, l), q1, En.Run.cost(x, cd0)); %qx2 : R.Goes(En.Run.fx(x), c1, En.Run.pos(x, cd0, Con{Fg.El.w{0, U32.from_nat(c0)}, Con{Fg.El.w{hx, _}, Nil{}}}, h, l), q1, En.Run.cost(x, cd0)); %qy1 : R.Goes(En.Run.fx(x), c1, En.Run.pos(x, cd0, Con{Fg.El.w{_, U32.from_nat(c0)}, Con{Fg.El.w{hx, lx}, Nil{}}}, h, l), q1, En.Run.cost(x, cd0)); %qy2 : R.Goes(En.Run.fx(x), c1, En.Run.pos(x, cd0, Con{Fg.El.w{hy, _}, Con{Fg.El.w{hx, lx}, Nil{}}}, h, l), q1, En.Run.cost(x, cd0)); pre : R.Goes(En.Run.fx(x), c1, En.Run.pos(x, cd0, Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, Nil{}}}, h, l), q1, En.Run.cost(x, cd0))) : R.Goes(En.Run.fx(x), c1, En.Run.pos(x, cd0, Con{Fg.El.w{0, U32.from_nat(c0)}, Con{Fg.El.w{Op.Ah(a0), Op.Al(a0)}, Nil{}}}, h, l), q1, En.Run.cost(x, cd0))}
  put.place(Nt.Place.of(c0, a0), x, a0, c0, d, d0, ed, f, e, h, l, ys, lv, c1, q1, Cm.adr.fits(a0, En.Run.n(x), ox), Cm.num.fits(c0, En.Run.n(x), oy), {==}, ge(U32.add(Op.Al(a0), U32.from_nat(c0))),
    R.trans(En.Run.fx(x), c1, En.Run.pos(x, cd0, Con{Fg.El.w{0, U32.from_nat(c0)}, Con{Fg.El.w{Op.Ah(a0), Op.Al(a0)}, Nil{}}}, h, l), En.Run.pos(x, cd, Con{Fg.El.u{U32.add(Op.Al(a0), U32.from_nat(c0))}, Nil{}}, h, l), q1, En.Run.cost(x, cd0), En.Run.cost(x, cd), pre2,
      Pa.frag(En.Run.pl(x), cd0, cd, [Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.add{}}}}, Fg.Fr.as{C.As.op{C.Op.wrap{}}}], Con{Fg.El.w{0, U32.from_nat(c0)}, Con{Fg.El.w{Op.Ah(a0), Op.Al(a0)}, Nil{}}}, h, l, Con{Fg.El.u{U32.add(Op.Al(a0), U32.from_nat(c0))}, Nil{}}, h, l, En.Run.ready(x, lv), {==}, {==})), ih)

def put.y(b: Nt.Wd, +x: En.Run, +a0: Nat, +d: Maybe<&2, Nt.Wd>, -d0: Maybe<&2, Nt.Wd>, +ed: {d0 == d : Maybe<&2, Nt.Wd>}, f: Nt.State -> Nt.Res, +e: Nt.Exp, +h: U32, +l: U32, +ys: Pc.Is(), +lv: En.Run.live(x), +c1: R.Cfg, +q1: Nat,
  +hx: U32, +lx: U32, +hy: U32, +ly: U32, rx: Re.Is(En.Run.n(x), Nt.Wd.adr{a0}, hx, lx), ry: Re.Is(En.Run.n(x), b, hy, ly),
  ge: @+y: U32 -> ByteGet(x, d0, e, ys, y),
  pre: R.Goes(En.Run.fx(x), c1, En.Run.pos(x, Em.Put.add(Em.Put.wrap(Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.store8{}, ys}))), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, Nil{}}}, h, l), q1, En.Run.cost(x, Em.Put.add(Em.Put.wrap(Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.store8{}, ys}))))),
  ih: StoreCont(x, ys, f)) -> En.Run.does(x, Nt.Res.place(Nt.Wd.place(Some{Nt.Wd.adr{a0}}, Some{b}), p => Nt.Res.byte(d, by => Nt.Res.state(Nt.State.put(En.Run.state(x), p, by), f))), c1, q1):
  Nv.wd.at.f(Nms.n16(), Nt.Res, b, u => Nt.Res.place(Nt.Wd.place(Some{Nt.Wd.adr{a0}}, Some{u}), p => Nt.Res.byte(d, by => Nt.Res.state(Nt.State.put(En.Run.state(x), p, by), f))), _ => Nt.Res.wrong{},
    u => res => Re.Is(En.Run.n(x), u, hy, ly) -> En.Run.does(x, res, c1, q1),
    _ => _ => Unit{}, {==},
    c0 => ry0 => put.num(x, a0, c0, d, d0, ed, f, e, h, l, ys, lv, c1, q1, hx, lx, hy, ly, rx, ry0, ge, pre, ih))(ry)

def put.yw(+b: Nt.Wd, +x: En.Run, +a0: Nat, +d: Maybe<&2, Nt.Wd>, -d0: Maybe<&2, Nt.Wd>, +ed: {d0 == d : Maybe<&2, Nt.Wd>}, f: Nt.State -> Nt.Res, +e: Nt.Exp, +h: U32, +l: U32, +xs: Pc.Is(), +ys: Pc.Is(), +lv: En.Run.live(x), +c1: R.Cfg, +q1: Nat,
  +hx: U32, +lx: U32, rx: Re.Is(En.Run.n(x), Nt.Wd.adr{a0}, hx, lx),
  ge: @+y: U32 -> ByteGet(x, d0, e, ys, y),
  pre: R.Goes(En.Run.fx(x), c1, En.Run.pos(x, xs, Con{Fg.El.w{hx, lx}, Nil{}}, h, l), q1, En.Run.cost(x, xs)),
  ih: StoreCont(x, ys, f),
  u: Sr.Gets(En.Run.pl(x), xs, Con{Fg.El.w{hx, lx}, Nil{}}, h, l, Em.Put.add(Em.Put.wrap(Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.store8{}, ys}))), Con{Fg.El.w{hx, lx}, Nil{}}, b)) ->
  En.Run.does(x, Nt.Res.place(Nt.Wd.place(Some{Nt.Wd.adr{a0}}, Some{b}), p => Nt.Res.byte(d, by => Nt.Res.state(Nt.State.put(En.Run.state(x), p, by), f))), c1, q1):
  (+hi, (+lo, (ri, (+h2, (+l2, to))))) = u
  +cd0 = Em.Put.add(Em.Put.wrap(Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.store8{}, ys})))
  put.y(b, x, a0, d, d0, ed, f, e, h2, l2, ys, lv, c1, q1, hx, lx, hi, lo, rx, ri, ge,
    R.trans(En.Run.fx(x), c1, En.Run.pos(x, xs, Con{Fg.El.w{hx, lx}, Nil{}}, h, l), En.Run.pos(x, cd0, Con{Fg.El.w{hi, lo}, Con{Fg.El.w{hx, lx}, Nil{}}}, h2, l2), q1, En.Run.cost(x, xs), En.Run.cost(x, cd0), pre, to), ih)

def put.yo(b: Maybe<&2, Nt.Wd>, -y0: Maybe<&2, Nt.Wd>, +eb: {y0 == b : Maybe<&2, Nt.Wd>}, +x: En.Run, +a0: Nat, +d: Maybe<&2, Nt.Wd>, -d0: Maybe<&2, Nt.Wd>, +ed: {d0 == d : Maybe<&2, Nt.Wd>}, f: Nt.State -> Nt.Res, +e: Nt.Exp, +h: U32, +l: U32, +xs: Pc.Is(), +ys: Pc.Is(), +lv: En.Run.live(x), +c1: R.Cfg, +q1: Nat,
  +hx: U32, +lx: U32, rx: Re.Is(En.Run.n(x), Nt.Wd.adr{a0}, hx, lx),
  gy: @+w: Nt.Wd -> @ew: {y0 == Some{w} : Maybe<&2, Nt.Wd>} -> @+st: Pc.Els() -> @+h2: U32 -> @+l2: U32 -> Sr.Gets(En.Run.pl(x), xs, st, h2, l2, Em.Put.add(Em.Put.wrap(Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.store8{}, ys}))), st, w),
  ge: @+y: U32 -> ByteGet(x, d0, e, ys, y),
  pre: R.Goes(En.Run.fx(x), c1, En.Run.pos(x, xs, Con{Fg.El.w{hx, lx}, Nil{}}, h, l), q1, En.Run.cost(x, xs)),
  ih: StoreCont(x, ys, f)) -> En.Run.does(x, Nt.Res.place(Nt.Wd.place(Some{Nt.Wd.adr{a0}}, b), p => Nt.Res.byte(d, by => Nt.Res.state(Nt.State.put(En.Run.state(x), p, by), f))), c1, q1):
  match b:
    case Some{+w}:
      put.yw(w, x, a0, d, d0, ed, f, e, h, l, xs, ys, lv, c1, q1, hx, lx, rx, ge, pre, ih, gy(w, eb, Con{Fg.El.w{hx, lx}, Nil{}}, h, l))
    case None{}:
      Unit{}

def put.x(a: Nt.Wd, +b: Maybe<&2, Nt.Wd>, -y0: Maybe<&2, Nt.Wd>, +eb: {y0 == b : Maybe<&2, Nt.Wd>}, +d: Maybe<&2, Nt.Wd>, -d0: Maybe<&2, Nt.Wd>, +ed: {d0 == d : Maybe<&2, Nt.Wd>}, f: Nt.State -> Nt.Res, +e: Nt.Exp, +x: En.Run, +h: U32, +l: U32, +xs: Pc.Is(), +ys: Pc.Is(), +lv: En.Run.live(x), +c1: R.Cfg, +q1: Nat,
  +hx: U32, +lx: U32, rx: Re.Is(En.Run.n(x), a, hx, lx),
  gy: @+w: Nt.Wd -> @ew: {y0 == Some{w} : Maybe<&2, Nt.Wd>} -> @+st: Pc.Els() -> @+h2: U32 -> @+l2: U32 -> Sr.Gets(En.Run.pl(x), xs, st, h2, l2, Em.Put.add(Em.Put.wrap(Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.store8{}, ys}))), st, w),
  ge: @+y: U32 -> ByteGet(x, d0, e, ys, y),
  pre: R.Goes(En.Run.fx(x), c1, En.Run.pos(x, xs, Con{Fg.El.w{hx, lx}, Nil{}}, h, l), q1, En.Run.cost(x, xs)),
  ih: StoreCont(x, ys, f)) -> En.Run.does(x, Nt.Res.place(Nt.Wd.place(Some{a}, b), p => Nt.Res.byte(d, by => Nt.Res.state(Nt.State.put(En.Run.state(x), p, by), f))), c1, q1):
  Nv.wd.at.f(15n, Nt.Res, a, u => Nt.Res.place(Nt.Wd.place(Some{u}, b), p => Nt.Res.byte(d, by => Nt.Res.state(Nt.State.put(En.Run.state(x), p, by), f))), _ => Nt.Res.wrong{},
    u => res => Re.Is(En.Run.n(x), u, hx, lx) -> En.Run.does(x, res, c1, q1),
    _ => _ => Unit{}, {==},
    a0 => rx0 => put.yo(b, y0, eb, x, a0, d, d0, ed, f, e, h, l, xs, ys, lv, c1, q1, hx, lx, rx0, gy, ge, pre, ih))(rx)

def put.xw(+a: Nt.Wd, +b: Maybe<&2, Nt.Wd>, -y0: Maybe<&2, Nt.Wd>, +eb: {y0 == b : Maybe<&2, Nt.Wd>}, +d: Maybe<&2, Nt.Wd>, -d0: Maybe<&2, Nt.Wd>, +ed: {d0 == d : Maybe<&2, Nt.Wd>}, f: Nt.State -> Nt.Res, +e: Nt.Exp, +x: En.Run, +h: U32, +l: U32, +us: Pc.Is(), +xs: Pc.Is(), +ys: Pc.Is(), +lv: En.Run.live(x),
  gy: @+w: Nt.Wd -> @ew: {y0 == Some{w} : Maybe<&2, Nt.Wd>} -> @+st: Pc.Els() -> @+h2: U32 -> @+l2: U32 -> Sr.Gets(En.Run.pl(x), xs, st, h2, l2, Em.Put.add(Em.Put.wrap(Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.store8{}, ys}))), st, w),
  ge: @+y: U32 -> ByteGet(x, d0, e, ys, y),
  ih: StoreCont(x, ys, f),
  q: Sr.Gets(En.Run.pl(x), us, Nil{}, h, l, xs, Nil{}, a)) -> En.Run.code(x, Nt.Res.place(Nt.Wd.place(Some{a}, b), p => Nt.Res.byte(d, by => Nt.Res.state(Nt.State.put(En.Run.state(x), p, by), f))), h, l, us):
  (+hi, (+lo, (ri, (+h2, (+l2, to))))) = q
  put.x(a, b, y0, eb, d, d0, ed, f, e, x, h2, l2, xs, ys, lv, En.Run.pos(x, us, Nil{}, h, l), En.Run.cost(x, us), hi, lo, ri, gy, ge, to, ih)

# Ins.put. a, b, d: the words of its expressions; f: what comes after it
def put(a: Maybe<&2, Nt.Wd>, -x0: Maybe<&2, Nt.Wd>, +ea: {x0 == a : Maybe<&2, Nt.Wd>}, +b: Maybe<&2, Nt.Wd>, -y0: Maybe<&2, Nt.Wd>, +eb: {y0 == b : Maybe<&2, Nt.Wd>}, +d: Maybe<&2, Nt.Wd>, -d0: Maybe<&2, Nt.Wd>, +ed: {d0 == d : Maybe<&2, Nt.Wd>}, f: Nt.State -> Nt.Res, +e: Nt.Exp, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +us: Pc.Is(), +xs: Pc.Is(), +ys: Pc.Is(), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), gx: @+w: Nt.Wd -> @ew: {x0 == Some{w} : Maybe<&2, Nt.Wd>} -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, us, Nil{}, h, l, xs, Nil{}, w), gy: @+w: Nt.Wd -> @ew: {y0 == Some{w} : Maybe<&2, Nt.Wd>} -> @+st: Pc.Els() -> @+h2: U32 -> @+l2: U32 -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, xs, st, h2, l2, Em.Put.add(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}))), st, w), ge: @+c: Nt.Wd -> @ec: {d0 == Some{c} : Maybe<&2, Nt.Wd>} -> @+y: U32 -> @+h2: U32 -> @+l2: U32 -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, ys}), Con{Fg.El.u{y}, Nil{}}, h2, l2, Con{Em.Instr.store8{}, ys}, Con{Fg.El.u{y}, Nil{}}, c), ih: @+m2: Sa.Wds() -> @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, ws, ls, t, gl, mem2, m2, gs, pages, max) -> En.Code(f(Nt.State{m2, gs, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, pages, oks, ys)) -> En.Code(Nt.Res.place(Nt.Wd.place(a, b), p => Nt.Res.byte(d, b => Nt.Res.state(Nt.State.put(Nt.State{m, gs, pages, max, oks}, p, b), f))), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, us):
  match a:
    case Some{+w}:
      put.xw(w, b, y0, eb, d, d0, ed, f, e, En.Run{k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, ws, m, gs, pages, max, oks, hp}, h, l, us, xs, ys, lv, gy, y => c => ec => h2 => l2 => ge(c, ec, y, h2, l2), ih, gx(w, ea))
    case None{}:
      Unit{}
