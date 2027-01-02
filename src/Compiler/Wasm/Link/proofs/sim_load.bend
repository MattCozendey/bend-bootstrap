# Link: loads and bytes
# =====================
#
# When Native gives the word of a cell or a byte of the host, the code pushes it.

import Base
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./rel.bend as Re
import ./compare.bend as Cm
import ./place.bend as Pc
import ./sim_op.bend as Op
import ./good.bend as Go
import ./steps.bend as Ps
import ./state.bend as Sa
import ./sim_read.bend as Sr
import ./ops_tag.bend as Ot
import ../../shared/proofs/access.bend as A
import ../../shared/proofs/memw.bend as Mw
import ../../shared/proofs/memstep.bend as Ms
import ../../shared/proofs/code.bend as C
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Shared/proofs/split.bend as By
import ./low.bend as Low
import ../../shared/proofs/run.bend as Run
import ../../shared/proofs/cost.bend as Cos
import ../../shared/proofs/step.bend as Ste
import ../../../../Wasm/shared/exec.bend as Exe
import ../../../../Wasm/shared/shared/memory.bend as Mem
import ../../../../Shared/shared.bend as Sha
import ../../shared/proofs/mem.bend as Mem2

# Loads
# -----

def low.is(-n: Nu.Nums, -x: Nt.Wd, -hx: U32, -lx: U32, -a: Nat, w: Re.Whole(n, x, hx, lx), e: {Re.Lw(n, x) == Em.Eight(a) : U32}) -> {lx == Em.Eight(a) : U32}:
  (_, q) = w
  (_, b) = q
  %e : {lx == _ : U32}
  b

# the word i of the cell at the word x
def load(x: Nt.Wd, +p: Pc.Pl, +i: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hx: U32, +lx: U32, +r: Pc.Ready(p), +w: Nt.Wd, +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Mem.load(m, pages, x, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  match x:
    case Nt.Wd.ptr{+t, +d, +a, +uw1669}:
      Sr.load.adr(p, a, i, ps, st, h, l, hx, lx, r, w, hp, ws, m, gs, pages, few, s, low.is(Pc.Pl.n(p), x, hx, lx, a, rx, Ot.cell.lo(t, d, a, uw1669, Pc.Pl.n(p))), e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.adr{+a}:
      Sr.load.adr(p, a, i, ps, st, h, l, hx, lx, r, w, hp, ws, m, gs, pages, few, s, low.is(Pc.Pl.n(p), x, hx, lx, a, rx, {==}), e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)

# Bytes
# -----

# the byte i of a word whose bytes from j on are bs
def bytes.get(bs: Re.Bs(), i: Nat, +j: Nat, +v: Word(64n), +b: Word(8n), h: Re.Bytes(bs, j, v), e: {List.get(&2, Word(8n), bs, i) == Some{b} : Maybe<&2, Word(8n)>}) -> {Mw.nth(Nat.add(i, j), 8n, v) == b : Word(8n)}:
  match bs i:
    case Nil{} +i0:
      K.none.some(Word(8n), {Mw.nth(Nat.add(i0, j), 8n, v) == b : Word(8n)}, b, e)
    case Con{+c, _} 0n:
      (a, _) = h
      %K.some.inj(Word(8n), c, b, e) : {Mw.nth(j, 8n, v) == _ : Word(8n)}
      a
    case Con{_, +rest} 1n++k:
      (_, d) = h
      %K.add.succ(k, j) : {Mw.nth(_, 8n, v) == b : Word(8n)}
      bytes.get(rest, k, 1n+j, v, b, d, e)

# what Native reads: the byte i of a word of bytes
def raw.is(g: Nt.Wd, +i: Nat, -w: Nt.Wd, -n: Nu.Nums, +v: Word(64n), h: Re.Is(n, g, H.hi(v), H.lo(v)), e: {Nt.Raw.get(Some{g}, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Some{Mw.word.nth(i, v)} == Some{w} : Maybe<&2, Nt.Wd>}:
  match g:
    case Nt.Wd.ptr{_, _, _, _}:
      K.none.some(Nt.Wd, {Some{Mw.word.nth(i, v)} == Some{w} : Maybe<&2, Nt.Wd>}, w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, {Some{Mw.word.nth(i, v)} == Some{w} : Maybe<&2, Nt.Wd>}, w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, {Some{Mw.word.nth(i, v)} == Some{w} : Maybe<&2, Nt.Wd>}, w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, {Some{Mw.word.nth(i, v)} == Some{w} : Maybe<&2, Nt.Wd>}, w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, {Some{Mw.word.nth(i, v)} == Some{w} : Maybe<&2, Nt.Wd>}, w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, {Some{Mw.word.nth(i, v)} == Some{w} : Maybe<&2, Nt.Wd>}, w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, {Some{Mw.word.nth(i, v)} == Some{w} : Maybe<&2, Nt.Wd>}, w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, {Some{Mw.word.nth(i, v)} == Some{w} : Maybe<&2, Nt.Wd>}, w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, {Some{Mw.word.nth(i, v)} == Some{w} : Maybe<&2, Nt.Wd>}, w, e)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, {Some{Mw.word.nth(i, v)} == Some{w} : Maybe<&2, Nt.Wd>}, w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, {Some{Mw.word.nth(i, v)} == Some{w} : Maybe<&2, Nt.Wd>}, w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, {Some{Mw.word.nth(i, v)} == Some{w} : Maybe<&2, Nt.Wd>}, w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, {Some{Mw.word.nth(i, v)} == Some{w} : Maybe<&2, Nt.Wd>}, w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, {Some{Mw.word.nth(i, v)} == Some{w} : Maybe<&2, Nt.Wd>}, w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, {Some{Mw.word.nth(i, v)} == Some{w} : Maybe<&2, Nt.Wd>}, w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, {Some{Mw.word.nth(i, v)} == Some{w} : Maybe<&2, Nt.Wd>}, w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, {Some{Mw.word.nth(i, v)} == Some{w} : Maybe<&2, Nt.Wd>}, w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, {Some{Mw.word.nth(i, v)} == Some{w} : Maybe<&2, Nt.Wd>}, w, e)
    case Nt.Wd.raw{+bs}:
      (_, q) = h
      By.maybe.of(Word(8n), List.get(&2, Word(8n), bs, i), m => @e2: {Maybe.map(&2, Word(8n), Nt.Wd, b => Nt.Wd.word{8n, b}, m) == Some{w} : Maybe<&2, Nt.Wd>} -> {Some{Mw.word.nth(i, v)} == Some{w} : Maybe<&2, Nt.Wd>}, +em => e2 => K.none.some(Nt.Wd, {Some{Mw.word.nth(i, v)} == Some{w} : Maybe<&2, Nt.Wd>}, w, e2), +b => em => e2 => (%K.add.zero(i) : {Some{Nt.Wd.word{8n, Mw.nth(_, 8n, v)}} == Some{w} : Maybe<&2, Nt.Wd>}; %Equal.sym(Word(8n), Mw.nth(Nat.add(i, 0n), 8n, v), b, bytes.get(bs, i, 0n, v, b, (%H.eta(v) : Re.Bytes(bs, 0n, _); q : Re.Bytes(bs, 0n, v)), em)) : {Some{Nt.Wd.word{8n, _}} == Some{w} : Maybe<&2, Nt.Wd>}; e2))(e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, {Some{Mw.word.nth(i, v)} == Some{w} : Maybe<&2, Nt.Wd>}, w, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Nt.Wd, {Some{Mw.word.nth(i, v)} == Some{w} : Maybe<&2, Nt.Wd>}, w, e)

# the code after the two words of Nt.Exp.byte
def Byte.put(ps: Pc.Is()) -> Pc.Is():
  Em.Put.add(Em.Put.wrap(Con{Em.Instr.load8{}, Em.I64(3344, 0, Em.Put.or(ps))}))

def byte.low(+b0: Bool, +b1: Bool, +b2: Bool, +a: Nat, +b: Nat, +c: Nat, +fb: K.Yes(N.fits(32n, b)), +fc: K.Yes(N.fits(32n, c)), +f: K.Yes(N.fits(32n, A.Addr(b0, b1, b2, a))), +es: {Nat.add(c, Q.times2(3n, b)) == A.Addr(b0, b1, b2, a) : Nat}) ->
  {Op.add.of2(b, c) == U32.from_nat(A.Addr(b0, b1, b2, a)) : U32}:
  +n = A.Addr(b0, b1, b2, a)
  +hi = H.plus(Op.Ah(b), 0, H.carry(Op.Al(b), U32.from_nat(c)))
  +lo = Op.add.of2(b, c)
  K.p2.snd({hi == 0 : U32}, {lo == U.U(n) : U32}, H.inj(hi, lo, 0, U.U(n), Op.to.num(n, H.W64(hi, lo), f,
    (%es : {H.W64(hi, lo) == N.from(64n, _) : Word(64n)}; %K.add.comm(Q.times2(3n, b), c) : {H.W64(hi, lo) == N.from(64n, _) : Word(64n)};
     Op.sum(Op.Ah(b), Op.Al(b), Q.times2(3n, b), 0, U32.from_nat(c), c, Op.eight(b, fb), Op.num(c, fc))
     : {H.W64(hi, lo) == N.from(64n, n) : Word(64n)}))))

def byte.bits(+b0: Bool, +b1: Bool, +b2: Bool, +p: Pc.Pl, +a: Nat, +b: Nat, +c: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +w: Nt.Wd, +fb: K.Yes(N.fits(32n, b)), +fc: K.Yes(N.fits(32n, c)), +few: A.Few(Ps.Pl.pages(p)), +has: A.Has(Ps.Pl.pages(p), a), +es: {Nat.add(c, Q.times2(3n, b)) == A.Addr(b0, b1, b2, a) : Nat}, +e: {Some{Nt.Wd.word{8n, Mw.nth(Mw.place(b0, b1, b2), 8n, Ps.Pl.word(p, a))}} == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{0, U32.from_nat(c)}, Con{Fg.El.w{Op.Ah(b), Op.Al(b)}, st}}, h, l, ps, st, w):
  -t7: Fg.El = Fg.El.u{U32.from_nat(A.Addr(b0, b1, b2, a))}
  +t6: Fg.El = Fg.El.w{Op.Ah(b), Op.Al(b)}
  +t5: Fg.El = Fg.El.w{0, U32.from_nat(c)}
  +x = Mw.nth(Mw.place(b0, b1, b2), 8n, Ps.Pl.word(p, a))
  +t4: Fg.El = Fg.El.w{0, Ms.Byte(x)}
  %K.some.inj(Nt.Wd, Nt.Wd.word{8n, x}, w, e) : Sr.Gets(p, Byte.put(ps), Con{t5, Con{t6, st}}, h, l, ps, st, _)
  (3344, (Ms.Byte(x), ((({==}, Unit{}), ({==}, {==})), (+f = Ms.has.byte(b0, b1, b2, Ps.Pl.pages(p), a, few, has); +ys = {Em.I64(3344, 0, Em.Put.or(ps)) : Pc.Is()}; +xs = {Con{Em.Instr.load8{}, ys} : Pc.Is()}; +n = A.Addr(b0, b1, b2, a); Pc.then(p, Byte.put(ps), Con{t5, Con{t6, st}}, h, l, xs, Con{Fg.El.u{U32.from_nat(n)}, st}, ps, Con{Fg.El.w{3344, Ms.Byte(x)}, st}, (%byte.low(b0, b1, b2, a, b, c, fb, fc, f, es) : Pc.Runs(p, Byte.put(ps), Con{t5, Con{t6, st}}, h, l, xs, Con{Fg.El.u{_}, st}); Pc.frag(p, Byte.put(ps), xs, [Fg.as.add(), Fg.as.wrap()], Con{t5, Con{t6, st}}, h, l, Con{Fg.El.u{Op.add.of2(b, c)}, st}, h, l, r, {==}, {==}) : Pc.Runs(p, Byte.put(ps), Con{t5, Con{t6, st}}, h, l, xs, Con{Fg.El.u{U32.from_nat(n)}, st})), h2 => l2 => Pc.then(p, xs, Con{Fg.El.u{U32.from_nat(n)}, st}, h2, l2, ys, Con{t4, st}, ps, Con{Fg.El.w{3344, Ms.Byte(x)}, st}, {\{Pc.Pl: +fx => +o => n => z => +en => +base => +ls => +t => +gl => +pages => +mem => +gr => +eq2 => eb2 => (-t9 = Fg.Vals(st, base); (+s = Ms.St(o, gl, pages, mem, gr); +k = Low.Low.code(ys, n); -t8 = C.As.code(k, Nil{}); +vs = Fg.put(ls, t, Ps.Value(h2, l2)); -t3 = Ste.At(en, C.As.code(Con{C.As.load8{}, k}, Nil{}), Fg.Vals(Con{t7, st}, base), vs, s); -t2 = Ste.At(en, t8, Fg.Vals(Con{t4, st}, base), vs, s); -t1 = Ste.At(en, Con{C.load.i64(), t8}, Con{Ms.Num(A.Addr(b0, b1, b2, a)), t9}, vs, s); (h2, (l2, Run.one(fx, Fg.Pos(en, Con{C.As.load8{}, k}, Con{t7, st}, base, ls, t, h2, l2, s), Fg.Pos(en, k, Con{t4, st}, base, ls, t, h2, l2, s), Cos.Cost(k, z), (%{{==} : {t1 == t3 : Run.Cfg}} : {Run.Cfg.step(fx, _) == t2 : Run.Cfg}; %{{==} : {Ste.At(en, t8, Con{Ste.V(H.W64(0, Ms.Byte(x))), t9}, vs, s) == t2 : Run.Cfg}} : {Run.Cfg.step(fx, t1) == _ : Run.Cfg}; %eb2 : {Run.Cfg.step(fx, t1) == Ste.At(en, t8, Con{Ste.V(H.W64(0, Ms.Byte(_))), t9}, vs, s) : Run.Cfg}; (-t82 = N.from(64n, 0n); +t6 = N.from(64n, A.Addr(b0, b1, b2, a)); +t5 = Ms.Mem.byte(b0, b1, b2, a, mem); -t3 = Ms.Num(A.Addr(b0, b1, b2, a)); -t2 = A.Mem.byte(b0, b1, b2, a, Ms.Two.b(mem)); Ms.plain(fx, en, C.load.i64(), Exe.Wasm.exec.load(Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{8n, False{}}}, C.arg1(), Con{t3, t9}, Ms.St(o, gl, pages, mem, gr)), t8, Con{t3, t9}, Con{Ste.V(H.W64(0, Ms.Byte(t5))), t9}, vs, Ms.St(o, gl, pages, mem, gr), Ms.St(o, gl, pages, mem, gr), {==}, labels => results => {==}, {\{Ms.Out: +ts => +es => +ds => +xs => +bits => (-t1 = Ms.St(Ms.Out{ts, es, ds, xs, bits}, gl, pages, mem, gr); (%Ms.byte.wide(t5) : {Exe.Wasm.exec.load(Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{8n, False{}}}, C.arg1(), Con{t3, t9}, t1) == Exe.Wasm.Plain.ok{Con{Ste.V(_), t9}, t1} : Exe.Wasm.Plain}; %Equal.sym(Word(64n), Exe.Wasm.addr(t3), t6, Ms.addr(A.Addr(b0, b1, b2, a), Ms.has.byte(b0, b1, b2, pages, a, (%Equal.sym(Nat, pages, Ps.Pl.pages(p), eq2) : A.Few(_); few : A.Few(pages)), (%Equal.sym(Nat, pages, Ps.Pl.pages(p), eq2) : A.Has(_, a); has : A.Has(pages, a))))) : {Exe.Wasm.loaded(8n, Mem.Wasm.Mem.load(1n, A.Pages(pages, Ms.Two.b(mem)), _, H.W64(0, 0)), w => Sx.Wasm.Value.i64{Sha.Word.extend(8n, 56n, False{}, w)}, t9, t1) == Exe.Wasm.Plain.ok{Con{Ste.V(Sha.Word.extend(8n, 56n, False{}, t5)), t9}, t1} : Exe.Wasm.Plain}; Equal.cong(Maybe<&2, Word(8n)>, Exe.Wasm.Plain, r => Exe.Wasm.loaded(8n, r, w => Sx.Wasm.Value.i64{Sha.Word.extend(8n, 56n, False{}, w)}, t9, t1), Mem.Wasm.Mem.load(1n, A.Pages(pages, Ms.Two.b(mem)), t6, t82), Some{t2}, (+a2 = t6; +t7 = Mem.Wasm.Bytes.get.go(32n, 32n, a2, Ms.Two.b(mem)); -t4 = Mem.Wasm.Bytes.read(1n, False{}, Ms.Two.b(mem), a2); %Equal.sym(Bool, Mem.Wasm.Mem.fits(N.from(64n, pages), Word.add(80n, Mem.Wasm.Mem.wide(a2), Mem.Wasm.Mem.wide(t82)), N.from(64n, 1n)), True{}, A.inside(pages, A.Addr(b0, b1, b2, a), 0n, 1n, Ms.few.fits(pages, (%Equal.sym(Nat, pages, Ps.Pl.pages(p), eq2) : A.Few(_); few : A.Few(pages))), N.fits.more(32n, 32n, A.Addr(b0, b1, b2, a), Ms.has.byte(b0, b1, b2, pages, a, (%Equal.sym(Nat, pages, Ps.Pl.pages(p), eq2) : A.Few(_); few : A.Few(pages)), (%Equal.sym(Nat, pages, Ps.Pl.pages(p), eq2) : A.Has(_, a); has : A.Has(pages, a)))), {==}, {==}, A.bound.byte(b0, b1, b2, a, pages, (%Equal.sym(Nat, pages, Ps.Pl.pages(p), eq2) : A.Has(_, a); has : A.Has(pages, a))))) : {Mem.Wasm.Mem.load.if(_, 1n, False{}, Ms.Two.b(mem), Word.add(64n, a2, t82)) == Some{t2} : Maybe<&2, Word(8n)>}; %Equal.sym(Word(64n), Word.add(64n, a2, t82), a2, A.sum.zero(A.Addr(b0, b1, b2, a))) : {Some{Mem.Wasm.Bytes.read(1n, False{}, Ms.Two.b(mem), _)} == Some{t2} : Maybe<&2, Word(8n)>}; %Equal.sym(Word(8n), t2, Mem2.Tree.get(32n, Mw.addr(b0, b1, b2, N.from(29n, a)), Ms.Two.b(mem)), Mw.get.nth(b0, b1, b2, N.from(29n, a), Ms.Two.b(mem))) : {Some{t4} == Some{_} : Maybe<&2, Word(8n)>}; %A.addr.bits(b0, b1, b2, a) : {Some{t4} == Some{Mem2.Tree.get(32n, _, Ms.Two.b(mem))} : Maybe<&2, Word(8n)>}; %Mem2.get.eq(32n, 32n, a2, Ms.Two.b(mem)) : {Some{t4} == Some{_} : Maybe<&2, Word(8n)>}; %A.alone(t7) : {Some{Sha.Word.cat(8n, 0n, t7, WNil{})} == Some{_} : Maybe<&2, Word(8n)>}; {==})))); \{}} : @o2: Ms.Out -> {Exe.Wasm.exec.load(Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{8n, False{}}}, C.arg1(), Con{t3, t9}, Ms.St(o2, gl, pages, mem, gr)) == Exe.Wasm.Plain.ok{Con{Ste.V(H.W64(0, Ms.Byte(t5))), t9}, Ms.St(o2, gl, pages, mem, gr)} : Exe.Wasm.Plain}}(o))) : {Run.Cfg.step(fx, t3) == t2 : Run.Cfg})))))); \{}} : @p22: Pc.Pl -> @+eq2: {Ps.Pl.pages(p22) == Ps.Pl.pages(p) : Nat} -> @eb2: {Ps.Byte.at(p22, b0, b1, b2, a) == x : Word(8n)} -> Pc.Runs(p22, Con{Em.Instr.load8{}, ys}, Con{t7, st}, h2, l2, ys, Con{t4, st})}(p, {==}, ({\{Pc.Pl: _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => {==}; \{}} : @p2: Pc.Pl -> {Ps.Byte.at(p2, b0, b1, b2, a) == Mw.nth(Mw.place(b0, b1, b2), 8n, Ps.Pl.word(p2, a)) : Word(8n)}}(p))), h3 => l3 => (%H.u32.or.zero(Ms.Byte(x)) : Pc.Runs(p, ys, Con{t4, st}, h3, l3, ps, Con{Fg.El.w{3344, _}, st}); Pc.frag(p, ys, ps, [Fg.Fr.as{C.As.i64{3344, 0}}, Fg.as.bin()], Con{t4, st}, h3, l3, Con{Fg.El.w{3344, U32.or(Ms.Byte(x), 0)}, st}, h3, l3, r, {==}, {==}) : Pc.Runs(p, ys, Con{t4, st}, h3, l3, ps, Con{Fg.El.w{3344, Ms.Byte(x)}, st}))))))))

# the byte i of the word a
def byte.nth(i: Nat, +p: Pc.Pl, +a: Nat, +b: Nat, +c: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +w: Nt.Wd, +fb: K.Yes(N.fits(32n, b)), +fc: K.Yes(N.fits(32n, c)), +few: A.Few(Ps.Pl.pages(p)), +has: A.Has(Ps.Pl.pages(p), a), +es: {Nat.add(c, Q.times2(3n, b)) == Nat.add(i, Q.times2(3n, a)) : Nat}, +e: {Some{Nt.Wd.word{8n, Mw.nth(i, 8n, Ps.Pl.word(p, a))}} == Some{w} : Maybe<&2, Nt.Wd>}, +li: K.Yes(Nat.is_lt(i, 8n))) -> Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{0, U32.from_nat(c)}, Con{Fg.El.w{Op.Ah(b), Op.Al(b)}, st}}, h, l, ps, st, w):
  match i:
    case 0n:
      byte.bits(False{}, False{}, False{}, p, a, b, c, ps, st, h, l, r, w, fb, fc, few, has, es, e)
    case 1n:
      byte.bits(True{}, False{}, False{}, p, a, b, c, ps, st, h, l, r, w, fb, fc, few, has, es, e)
    case 2n:
      byte.bits(False{}, True{}, False{}, p, a, b, c, ps, st, h, l, r, w, fb, fc, few, has, es, e)
    case 3n:
      byte.bits(True{}, True{}, False{}, p, a, b, c, ps, st, h, l, r, w, fb, fc, few, has, es, e)
    case 4n:
      byte.bits(False{}, False{}, True{}, p, a, b, c, ps, st, h, l, r, w, fb, fc, few, has, es, e)
    case 5n:
      byte.bits(True{}, False{}, True{}, p, a, b, c, ps, st, h, l, r, w, fb, fc, few, has, es, e)
    case 6n:
      byte.bits(False{}, True{}, True{}, p, a, b, c, ps, st, h, l, r, w, fb, fc, few, has, es, e)
    case 7n:
      byte.bits(True{}, True{}, True{}, p, a, b, c, ps, st, h, l, r, w, fb, fc, few, has, es, e)
    case 8n++j:
      K.lt.zero(Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{0, U32.from_nat(c)}, Con{Fg.El.w{Op.Ah(b), Op.Al(b)}, st}}, h, l, ps, st, w), j, li)

def byte.if(b: Bool, -m: Sa.Wds(), -a: Nat, -i: Nat, -w: Nt.Wd, e: {Nt.Raw.get(Nt.Mem.load.if(b, m, a), i) == Some{w} : Maybe<&2, Nt.Wd>}) -> K.P2(K.Yes(b), {Nt.Raw.get(Some{Nt.Mem.get(m, a)}, i) == Some{w} : Maybe<&2, Nt.Wd>}):
  match b:
    case True{}:
      ({==}, e)
    case False{}:
      K.none.some(Nt.Wd, K.P2(K.Yes(b), {Nt.Raw.get(Some{Nt.Mem.get(m, a)}, i) == Some{w} : Maybe<&2, Nt.Wd>}), w, e)

# the byte y after the address x
def byte(x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hx: U32, +lx: U32, +hy: U32, +ly: U32, +r: Pc.Ready(p), +w: Nt.Wd, +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Exp.byte.run(m, pages, Some{x}, Some{y}) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w):
  match x:
    case Nt.Wd.ptr{_, _, _, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.adr{+a}:
      match y:
        case Nt.Wd.ptr{_, _, _, _}:
          K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
        case Nt.Wd.ctor{_}:
          K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
        case Nt.Wd.odd{_}:
          K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
        case Nt.Wd.lab{_}:
          K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
        case Nt.Wd.rfl{}:
          K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
        case Nt.Wd.opq{}:
          K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
        case Nt.Wd.nil{}:
          K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
        case Nt.Wd.nat{_}:
          K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
        case Nt.Wd.word{_, _}:
          K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
        case Nt.Wd.u32{_}:
          K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
        case Nt.Wd.fun{_}:
          K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
        case Nt.Wd.exp{_}:
          K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
        case Nt.Wd.none{}:
          K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
        case Nt.Wd.hdr{_, _}:
          K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
        case Nt.Wd.fwd{_}:
          K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
        case Nt.Wd.adr{_}:
          K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
        case Nt.Wd.num{+c}:
          (+ox, qx) = rx
          (+oy, qy) = ry
          Go.one(x2 => y2 => Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{x2, y2}, st}}, h, l, ps, st, w), hx, lx, Op.Ah(a), Op.Al(a), qx, Go.one(x2 => y2 => Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{x2, y2}, Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}}, h, l, ps, st, w), hy, ly, 0, U32.from_nat(c), qy, {\{Nt.Place: +a2 => +i => +ep2 => e2 => (-t2 = Nt.Raw.get(Some{Nt.Mem.get(m, a2)}, i); (+t1 = Nt.Mem.has(a2, pages); (+n = Pc.Pl.n(p); +v = Ps.Pl.word(p, a2); +ee = {e2 : {Nt.Raw.get(Nt.Mem.load.if(t1, m, a2), i) == Some{w} : Maybe<&2, Nt.Wd>}}; +q = {byte.if(t1, m, a2, i, w, ee) : K.P2(K.Yes(t1), {t2 == Some{w} : Maybe<&2, Nt.Wd>})}; +ha = {(%Sr.has.eq(a2, pages) : K.Yes(_); K.p2.fst(K.Yes(t1), {t2 == Some{w} : Maybe<&2, Nt.Wd>}, q) : A.Has(pages, a2)) : A.Has(pages, a2)}; +eg = Sa.sees.pages(p, hp, ws, m, gs, pages, s); byte.nth(i, p, a2, a, c, ps, st, h, l, r, w, Cm.adr.fits(a, Pc.Pl.n(p), ox), Cm.num.fits(c, Pc.Pl.n(p), oy), (%Equal.sym(Nat, Ps.Pl.pages(p), pages, eg) : A.Few(_); few : A.Few(Ps.Pl.pages(p))), (%Equal.sym(Nat, Ps.Pl.pages(p), pages, eg) : A.Has(_, a2); ha : A.Has(Ps.Pl.pages(p), a2)), (%ep2 : {Nat.add(c, Q.times2(3n, a)) == Nat.add(Op.Place.rest(_), Q.times2(3n, Op.Place.word(_))) : Nat}; Op.place.sum(c, a) : {Nat.add(c, Q.times2(3n, a)) == Nat.add(i, Q.times2(3n, a2)) : Nat}), raw.is(Nt.Mem.get(m, a2), i, w, n, v, Sa.sees.word(p, hp, ws, m, gs, pages, a2, s), K.p2.snd(K.Yes(t1), {t2 == Some{w} : Maybe<&2, Nt.Wd>}, q)), (%ep2 : K.Yes(Nat.is_lt(Op.Place.rest(_), 8n)); Op.place.few(c, a) : K.Yes(Nat.is_lt(i, 8n))))))); \{}} : @pl2: Nt.Place -> @+ep2: {Nt.Place.of(c, a) == pl2 : Nt.Place} -> @+e2: {Nt.Mem.byte(m, pages, pl2) == Some{w} : Maybe<&2, Nt.Wd>} -> Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{0, U32.from_nat(c)}, Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}}, h, l, ps, st, w)}(Nt.Place.of(c, a), {==}, e)))
        case Nt.Wd.slot{_, _}:
          K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
        case Nt.Wd.raw{_}:
          K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
        case Nt.Wd.flat{_, _}:
          K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
        case Nt.Wd.arr{_, _, _, _}:
          K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Byte.put(ps), Con{Fg.El.w{hy, ly}, Con{Fg.El.w{hx, lx}, st}}, h, l, ps, st, w), w, e)
