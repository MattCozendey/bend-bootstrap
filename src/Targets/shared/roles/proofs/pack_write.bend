# roles: a helper writes the block of a value
# ===========================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_locals.bend as Gl
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/arr_ops.bend as Ao
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../Pair/body.bend as B
import ../names.bend as Nm
import ../block.bend as Bl
import ../main.bend as Ma
import ../worker.bend as Wk
import ./names_spec.bend as Ns
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./block_spec.bend as S
import ./block_items.bend as I
import ./block_laws.bend as Lw
import ./fits_spec.bend as Fi
import ./block_fits.bend as Bf
import ./fits_laws.bend as Fl2
import ./offer_levels.bend as Lv
import ./offer_off.bend as Oo
import ./said_put.bend as Sp
import ./said_item.bend as Si
import ./field_spec.bend as Fs3
import ./slots_number.bend as Sn
import ./offer_write.bend as Ow
import ./pack_spec.bend as Ps

# Places
# ------

def V() -> Nat:
  1n+Wk.Value.words()

# the words that Fun.pack asks for
def Want() -> Nat:
  Nat.add(4n, Nat.mul(3n, Wk.Value.words()))

def in.want(+k: Nat, +p: Nat, +end: Nat, +le: Gc.Le(Nat.add(Want(), p), end), +h: Gc.Le(k, Want())) -> Gc.Le(Nat.add(k, p), end):
  K.le.trans(Nat.add(k, p), Nat.add(Want(), p), end, L.le.right(k, Want(), p, h), le)

# where the stack of the writer is
def At(+p: Nat) -> Nat:
  Nat.add(V(), p)

# the memory with the value w on the stack
def Mem(+m: T.Mem(), +p: Nat, +w: Nt.Wd) -> T.Mem():
  Lv.Two(m, At(p), w, Nt.Wd.num{0n})

def Most(+k: Nat) -> Nat:
  k

def Writer(+c: Nat, +q: Nat, +p: Nat, +n: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +fs: R.Funs()) -> Nt.Res:
  Gc.Fn.run(q, Nt.Fn.rt{Bl.Code.next(c)}, [Nt.Wd.adr{p}, Nt.Wd.num{0n}, Nt.Wd.adr{2n+At(p)}, Nt.Wd.adr{At(p)}, Nt.Wd.num{n}], R.St(m, r, g), fs)

# Words
# -----

# the word i of the frame that the local 0 points to
def load.exp(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +a: Nat, +u: Bool, +i: Nat, +tl: T.Mem(), +le: Gc.Le(1n+Nat.add(i, a), end)) ->
  {Nt.State.exp(R.St(m, r, g), Nt.Exp.load{Rt.L(0n), i}, Con{Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u}, tl}) == Some{Nt.Mem.get(m, Nat.add(i, a))} : Maybe<&2, Nt.Wd>}:
  O.load.ptr(m, Hp.Eng.pages(g), end, Nt.Cell.frame{}, False{}, a, u, i, pg, le)

def num.exp(-l: Maybe<&2, Nt.Wd>, v: U32, +k: Nat, +hv: {U32.to_nat(v) == k : Nat}, +he: {l == Some{Fs3.Wd.u32(v)} : Maybe<&2, Nt.Wd>}) -> {Nt.Exp.op.run(Nt.Op.num{}, l, Some{Nt.Wd.none{}}) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}:
  match v hv he:
    case U32{+w} +hv +he:
      Ao.op.at(Nt.Op.num{}, l, Some{Nt.Wd.none{}}, Nt.Wd.u32{w}, Nt.Wd.none{}, Some{Nt.Wd.num{k}}, he, {==}, (%hv : {Nt.Op.run(Nt.Op.num{}, Nt.Wd.u32{w}, Nt.Wd.none{}) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}; Sn.num.run(w, Nt.Wd.none{})))

def worth.fits(+k: Nat, +le: Gc.Le(k, Wk.Value.words())) -> {U32.to_nat(U32.from_nat(k)) == k : Nat}:
  Sp.fits.of(k, Sp.fits.few(k, Wk.Value.words(), le, ({==}, {==})))

# The run
# -------

# the locals of Fun.pack once there is memory
def Locs(+a: Nat, +u: Bool, +h: Nat, +e: Nat, +p: Nat, +mid: Nat, +k: Nat) -> T.Mem():
  [Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u}, Nt.Wd.adr{h}, Nt.Wd.adr{e}, Nt.Wd.adr{p}, Nt.Wd.adr{mid}, Nt.Wd.num{k}, Nt.Wd.num{0n}]

def Z() -> Nt.Exp:
  Rt.Plus(Rt.L(3n), Rt.N(V()))

def z.plus(+p: Nat, +i: Nat, +f: {Nt.Nat.fits(At(p)) == True{} : Bool}) -> {Nt.Wd.plus(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{p}, Nt.Wd.num{V()}), i) == Some{Nat.add(i, At(p))} : Maybe<&2, Nat>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{p}, Nt.Wd.num{V()}), Some{Nt.Wd.adr{At(p)}}, O.plus(p, V(), f)) : {Nt.Wd.plus(_, i) == Some{Nat.add(i, At(p))} : Maybe<&2, Nat>}
  {==}

# LEMMA: the code that puts the value w of the frame on the stack and calls the writer, which gives v and leaves mb
def most.does(+c: Nat, +d: Nt.Ins, +a: Nat, +u: Bool, +h: Nat, +e: Nat, +p: Nat, +mid: Nat, +k: Nat, +w: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +before: Gc.Le(5n+a, p), +two: Gc.Le(2n, p), +want: Gc.Le(Nat.add(Want(), p), end),
  +hw: Ps.Worth(Nt.Mem.get(m, 4n+a), w), +q: Nat, +fs: R.Funs(), +z: Nt.Res, +v: Nt.Wd, +mb: T.Mem(), +run: {Writer(c, q, p, Most(w), Mem(m, p, Nt.Mem.get(m, 3n+a)), r, g, fs) == Nt.Res.ret{v, R.St(mb, r, g)} : Nt.Res},
  next: Do.Does(d, q, Nt.Wds.snoc(Locs(a, u, h, e, p, mid, k), v), R.St(mb, r, g), fs, z)) ->
  Do.Does(Bl.Block.write.most(c, Rt.L(3n), Nt.Exp.load{Rt.L(0n), 3n}, Wk.Value.words(), Rt.Op1(Nt.Op.num{}, Nt.Exp.load{Rt.L(0n), 4n}), d), q, Locs(a, u, h, e, p, mid, k), R.St(m, r, g), fs, z):
  +ls = Locs(a, u, h, e, p, mid, k)
  +tl = {[Nt.Wd.adr{h}, Nt.Wd.adr{e}, Nt.Wd.adr{p}, Nt.Wd.adr{mid}, Nt.Wd.num{k}, Nt.Wd.num{0n}] : T.Mem()}
  +s = {At(p) : Nat}
  +x = Nt.Mem.get(m, 3n+a)
  +mA = {Nt.Wds.set(m, s, x) : T.Mem()}
  +m2 = Mem(m, p, x)
  +se = {in.want(2n+V(), p, end, want, {==}) : Gc.Le(2n+s, end)}
  +s1 = {K.le.trans(1n+s, 2n+s, end, L.le.up(1n, 1n+s), se) : Gc.Le(1n+s, end)}
  +ps = {L.le.up(V(), p) : Gc.Le(p, s)}
  +s2 = {K.le.trans(2n, p, s, two, ps) : Gc.Le(2n, s)}
  +pe = {K.le.trans(p, 2n+s, end, K.le.trans(p, s, 2n+s, ps, L.le.up(2n, s)), se) : Gc.Le(p, end)}
  +ae = {K.le.trans(5n+a, p, end, before, pe) : Gc.Le(5n+a, end)}
  +fz = {Ft.below(s, end, cap, K.le.trans(s, 2n+s, end, L.le.up(2n, s), se)) : {Nt.Nat.fits(s) == True{} : Bool}}
  +zz = {O.plus(p, V(), fz) : {Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{p}, Nt.Wd.num{V()}) == Some{Nt.Wd.adr{s}} : Maybe<&2, Nt.Wd>}}
  +hk = {L.snd({Nt.Mem.get(m, 4n+a) == Fs3.Wd.u32(U32.from_nat(w)) : Nt.Wd}, Gc.Le(w, Wk.Value.words()), hw) : Gc.Le(w, Wk.Value.words())}
  +hw2 = {Equal.trans(Nt.Wd, Nt.Mem.get(m2, 4n+a), Nt.Mem.get(m, 4n+a), Fs3.Wd.u32(U32.from_nat(w)), Ow.two.low(m, s, x, Nt.Wd.num{0n}, 4n+a, K.le.trans(5n+a, p, s, before, ps)), L.fst({Nt.Mem.get(m, 4n+a) == Fs3.Wd.u32(U32.from_nat(w)) : Nt.Wd}, Gc.Le(w, Wk.Value.words()), hw)) : {Nt.Mem.get(m2, 4n+a) == Fs3.Wd.u32(U32.from_nat(w)) : Nt.Wd}}
  +lw = {num.exp(Nt.State.exp(R.St(m2, r, g), Nt.Exp.load{Rt.L(0n), 4n}, ls), U32.from_nat(w), w, worth.fits(w, hk), (%hw2 : {Nt.State.exp(R.St(m2, r, g), Nt.Exp.load{Rt.L(0n), 4n}, ls) == Some{_} : Maybe<&2, Nt.Wd>}; load.exp(m2, r, g, end, pg, a, u, 4n, tl, ae))) : R.Num(m2, r, g, ls, Rt.Op1(Nt.Op.num{}, Nt.Exp.load{Rt.L(0n), 4n}), w)}
  (s, (x, (R.St(mA, r, g), (z.plus(p, 0n, fz), (load.exp(m, r, g, end, pg, a, u, 3n, tl, K.le.trans(4n+a, 5n+a, end, L.le.up(1n, 4n+a), ae)), (O.store(m, r, g, end, s, x, pg, s1, s2),
    (1n+s, (Nt.Wd.num{0n}, (R.St(m2, r, g), (z.plus(p, 1n, fz), ({==}, (O.store(mA, r, g, end, 1n+s, Nt.Wd.num{0n}, pg, se, K.le.trans(2n, s, 1n+s, s2, L.le.up(1n, s))),
      ([Nt.Wd.adr{p}, Nt.Wd.num{0n}, Nt.Wd.adr{2n+s}, Nt.Wd.adr{s}, Nt.Wd.num{Most(w)}], (v, (R.St(mb, r, g),
        (Gl.cons.to(Some{Nt.Wd.adr{p}}, Nt.State.exps(R.St(m2, r, g), [Rt.N(0n), Rt.Plus(Z(), Rt.N(2n)), Z(), Rt.Op1(Nt.Op.num{}, Nt.Exp.load{Rt.L(0n), 4n})], ls), Nt.Wd.adr{p}, [Nt.Wd.num{0n}, Nt.Wd.adr{2n+s}, Nt.Wd.adr{s}, Nt.Wd.num{Most(w)}], {==},
          Gl.cons.to(Some{Nt.Wd.num{0n}}, Nt.State.exps(R.St(m2, r, g), [Rt.Plus(Z(), Rt.N(2n)), Z(), Rt.Op1(Nt.Op.num{}, Nt.Exp.load{Rt.L(0n), 4n})], ls), Nt.Wd.num{0n}, [Nt.Wd.adr{2n+s}, Nt.Wd.adr{s}, Nt.Wd.num{Most(w)}], {==},
            Gl.cons.to(Nt.State.exp(R.St(m2, r, g), Rt.Plus(Z(), Rt.N(2n)), ls), Nt.State.exps(R.St(m2, r, g), [Z(), Rt.Op1(Nt.Op.num{}, Nt.Exp.load{Rt.L(0n), 4n})], ls), Nt.Wd.adr{2n+s}, [Nt.Wd.adr{s}, Nt.Wd.num{Most(w)}],
              Ao.op.at(Nt.Op.plus{}, Nt.State.exp(R.St(m2, r, g), Z(), ls), Some{Nt.Wd.num{2n}}, Nt.Wd.adr{s}, Nt.Wd.num{2n}, Some{Nt.Wd.adr{2n+s}}, zz, {==}, O.plus(s, 2n, Ft.below(2n+s, end, cap, se))),
              Gl.cons.to(Nt.State.exp(R.St(m2, r, g), Z(), ls), Nt.State.exps(R.St(m2, r, g), [Rt.Op1(Nt.Op.num{}, Nt.Exp.load{Rt.L(0n), 4n})], ls), Nt.Wd.adr{s}, [Nt.Wd.num{Most(w)}], zz,
                Gl.cons.to(Nt.State.exp(R.St(m2, r, g), Rt.Op1(Nt.Op.num{}, Nt.Exp.load{Rt.L(0n), 4n}), ls), Some{Nil{}}, Nt.Wd.num{Most(w)}, Nil{}, lw, {==}))))),
        (run, next)))))))))))))))))

# The law of the writer
# ---------------------

def far.sub(+p: Nat) -> {Nat.sub(At(p), p) == V() : Nat}:
  %K.add.comm(p, V()) : {Nat.sub(_, p) == V() : Nat}
  K.sub.add(p, V())

def room.le(+n: Nat, +p: Nat, +end: Nat, +h: Gc.Le(n, Wk.Value.words()), +le: Gc.Le(Nat.add(Want(), p), end)) -> Gc.Le(Nat.add(Nat.add(Nat.double(1n+n), Nat.sub(At(p), p)), p), end):
  %Equal.sym(Nat, Nat.sub(At(p), p), V(), far.sub(p)) : Gc.Le(Nat.add(Nat.add(Nat.double(1n+n), _), p), end)
  in.want(Nat.add(Nat.double(1n+n), V()), p, end, le, K.le.trans(Nat.add(Nat.double(1n+n), V()), Nat.add(Nat.double(V()), V()), Want(), L.le.right(Nat.double(1n+n), Nat.double(V()), V(), K.double.le(1n+n, V(), h)), {==}))

def free.of(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +r1: Gc.Regs, +new: Lv.Spots(), +old: Lv.Spots(), +fit: Gc.Regs.fit(y, r1, new, old), +z: Nat, +past: Gc.Le(Hp.Regs.free(y, r1), z), +end: Nat) -> I.Free(z, end, new, old, end):
  +n1 = {Nat.sub(end, z) : Nat}
  +ap = {Hp.apart.free(y, fine, r1, new, old, fit, z, n1, past) : Gc.And(Gc.Le(4n, z), Gc.And(Hp.Spots.apart(new, z, n1), Hp.Spots.apart(old, z, n1)))}
  (L.fst(Gc.Le(4n, z), Gc.And(Hp.Spots.apart(new, z, n1), Hp.Spots.apart(old, z, n1)), ap), (K.le.refl(end), L.snd(Gc.Le(4n, z), Gc.And(Hp.Spots.apart(new, z, n1), Hp.Spots.apart(old, z, n1)), ap)))

# LEMMA: what the writer gives for the value x, in the free memory from p on. r1: the registers before the memory grew
def value.wrote(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +l: Gc.Lim, +max: Nat, +c: Nat, +fs: R.Funs(), +ns: Nm.Names, +o: Nt.Ins, +linked: Gc.Funs.in(Bl.Block.funs(c, ns, o), fs), +nf: Ns.Names.fine(ns), +us: List<&2, B.Func>, +x: Fl.Val, +w: Nt.Wd, +good: {Re.Val.is_good(x, Re.Place.value{}) == True{} : Bool}, +m: T.Mem(),
  +r1: Gc.Regs, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +ee: {Gc.Regs.end(r) == end : Nat}, +new: Lv.Spots(), +old: Lv.Spots(), +live: Hp.Live(y, l, max, r, g, new, old), +fit: Gc.Regs.fit(y, r1, new, old), +p: Nat, +past: Gc.Le(Hp.Regs.free(y, r1), p), +hold: Ah.Holds(Re.Tree.of(x), m, new, old, w), +n: Nat, +hn: Gc.Le(n, Wk.Value.words()), +want: Gc.Le(Nat.add(Want(), p), end),
  +q: Nat, +steps: Gc.Le(S.Steps(1n+n, ns), q)) -> Gc.And(S.Wrote(Some{B.Item.val{S.Val.sent(x)}}, Ns.Names.of(ns, us), Nil{}, Mem(m, p, w), new, old, r, g, p, 1n+n, Writer(c, q, p, n, Mem(m, p, w), r, g, fs)), Ah.Keeps(m, new, old, Mem(m, p, w), new, old)):
  +s = {At(p) : Nat}
  +mA = {Nt.Wds.set(m, s, w) : T.Mem()}
  +m2 = Mem(m, p, w)
  +ps = {L.le.up(V(), p) : Gc.Le(p, s)}
  +se = {in.want(2n+V(), p, end, want, {==}) : Gc.Le(2n+s, end)}
  +free = free.of(y, fine, r1, new, old, fit, s, K.le.trans(Hp.Regs.free(y, r1), p, s, past, ps), end)
  +k1 = {I.write.keeps(m, s, w, s, end, new, old, end, free, K.le.refl(s), K.le.trans(1n+s, 2n+s, end, L.le.up(1n, 1n+s), se)) : Ah.Keeps(m, new, old, mA, new, old)}
  +k2 = {I.write.keeps(mA, 1n+s, Nt.Wd.num{0n}, s, end, new, old, end, free, L.le.up(1n, s), se) : Ah.Keeps(mA, new, old, m2, new, old)}
  +kk = {Ah.keeps.trans(m, new, old, mA, new, old, m2, new, old, k1, k2) : Ah.Keeps(m, new, old, m2, new, old)}
  +gs = {Equal.trans(Nt.Wd, Nt.Mem.get(m2, s), Nt.Mem.get(mA, s), w, Me.get.other(mA, 1n+s, s, Nt.Wd.num{0n}, Me.ne.gt(1n+s, s, K.le.refl(1n+s))), Me.get.same(m, s, w)) : {Nt.Mem.get(m2, s) == w : Nt.Wd}}
  +n0 = {Nat.add(Nat.double(1n+n), Nat.sub(s, p)) : Nat}
  +ap = {Hp.apart.free(y, fine, r1, new, old, fit, p, n0, past) : Gc.And(Gc.Le(4n, p), Gc.And(Hp.Spots.apart(new, p, n0), Hp.Spots.apart(old, p, n0)))}
  (Si.write.item(fs, c, ns, o, linked, nf, us, y, fine, l, max, m2, r, g, new, old, live, [S.Entry.val{x}], n, p, s,
      (((good, (%Equal.sym(Nt.Wd, Nt.Mem.get(m2, s), w, gs) : Ah.Holds(Re.Tree.of(x), m2, new, old, _); Ah.keep(Re.Tree.of(x), m, new, old, m2, new, old, kk, w, hold))), Me.get.same(mA, 1n+s, Nt.Wd.num{0n})), {==}),
      L.le.right(1n+n, V(), p, hn), (L.fst(Gc.Le(4n, p), Gc.And(Hp.Spots.apart(new, p, n0), Hp.Spots.apart(old, p, n0)), ap), ((%Equal.sym(Nat, Gc.Regs.end(r), end, ee) : Gc.Le(Nat.add(n0, p), _); room.le(n, p, end, hn, want)), L.snd(Gc.Le(4n, p), Gc.And(Hp.Spots.apart(new, p, n0), Hp.Spots.apart(old, p, n0)), ap))), q, steps, B.Item.val{S.Val.sent(x)}, ({==}, Unit{})), kk)

# FACT: a value that gets a block has no function
def Owned(+x: Fl.Val, +run: Nt.Res) -> Data:
  Gc.Alt(Hp.Ex(Nt.State, t => {run == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}), Fi.Entries.fit([S.Entry.val{x}]))

def value.own(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +l: Gc.Lim, +max: Nat, +c: Nat, +fs: R.Funs(), +ns: Nm.Names, +o: Nt.Ins, +linked: Gc.Funs.in(Bl.Block.funs(c, ns, o), fs), +nf: Ns.Names.fine(ns), +us: List<&2, B.Func>, +x: Fl.Val, +w: Nt.Wd, +good: {Re.Val.is_good(x, Re.Place.value{}) == True{} : Bool}, +m: T.Mem(),
  +r1: Gc.Regs, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +ee: {Gc.Regs.end(r) == end : Nat}, +new: Lv.Spots(), +old: Lv.Spots(), +live: Hp.Live(y, l, max, r, g, new, old), +fit: Gc.Regs.fit(y, r1, new, old), +p: Nat, +past: Gc.Le(Hp.Regs.free(y, r1), p), +hold: Ah.Holds(Re.Tree.of(x), m, new, old, w), +n: Nat, +hn: Gc.Le(n, Wk.Value.words()), +want: Gc.Le(Nat.add(Want(), p), end),
  +q: Nat, +steps: Gc.Le(S.Steps(1n+n, ns), q)) -> Owned(x, Writer(c, q, p, n, Mem(m, p, w), r, g, fs)):
  +s = {At(p) : Nat}
  +mA = {Nt.Wds.set(m, s, w) : T.Mem()}
  +m2 = Mem(m, p, w)
  +ps = {L.le.up(V(), p) : Gc.Le(p, s)}
  +se = {in.want(2n+V(), p, end, want, {==}) : Gc.Le(2n+s, end)}
  +free = free.of(y, fine, r1, new, old, fit, s, K.le.trans(Hp.Regs.free(y, r1), p, s, past, ps), end)
  +k1 = {I.write.keeps(m, s, w, s, end, new, old, end, free, K.le.refl(s), K.le.trans(1n+s, 2n+s, end, L.le.up(1n, 1n+s), se)) : Ah.Keeps(m, new, old, mA, new, old)}
  +k2 = {I.write.keeps(mA, 1n+s, Nt.Wd.num{0n}, s, end, new, old, end, free, L.le.up(1n, s), se) : Ah.Keeps(mA, new, old, m2, new, old)}
  +kk = {Ah.keeps.trans(m, new, old, mA, new, old, m2, new, old, k1, k2) : Ah.Keeps(m, new, old, m2, new, old)}
  +gs = {Equal.trans(Nt.Wd, Nt.Mem.get(m2, s), Nt.Mem.get(mA, s), w, Me.get.other(mA, 1n+s, s, Nt.Wd.num{0n}, Me.ne.gt(1n+s, s, K.le.refl(1n+s))), Me.get.same(m, s, w)) : {Nt.Mem.get(m2, s) == w : Nt.Wd}}
  +n0 = {Nat.add(Nat.double(1n+n), Nat.sub(s, p)) : Nat}
  +ap = {Hp.apart.free(y, fine, r1, new, old, fit, p, n0, past) : Gc.And(Gc.Le(4n, p), Gc.And(Hp.Spots.apart(new, p, n0), Hp.Spots.apart(old, p, n0)))}
  Fl2.block.fits(fs, c, ns, o, linked, nf, us, Nil{}, y, fine, l, max, m2, r, g, new, old, live, [S.Entry.val{x}], n, p, s,
    (((good, (%Equal.sym(Nt.Wd, Nt.Mem.get(m2, s), w, gs) : Ah.Holds(Re.Tree.of(x), m2, new, old, _); Ah.keep(Re.Tree.of(x), m, new, old, m2, new, old, kk, w, hold))), Me.get.same(mA, 1n+s, Nt.Wd.num{0n})), {==}),
    L.le.right(1n+n, V(), p, hn), (L.fst(Gc.Le(4n, p), Gc.And(Hp.Spots.apart(new, p, n0), Hp.Spots.apart(old, p, n0)), ap), ((%Equal.sym(Nat, Gc.Regs.end(r), end, ee) : Gc.Le(Nat.add(n0, p), _); room.le(n, p, end, hn, want)), L.snd(Gc.Le(4n, p), Gc.And(Hp.Spots.apart(new, p, n0), Hp.Spots.apart(old, p, n0)), ap))), q, steps, [B.Item.val{S.Val.sent(x)}], {==})

def is.num(r: Nt.Res) -> Bool:
  match r:
    case Nt.Res.ret{Nt.Wd.num{_}, _}:
      True{}
    case _:
      False{}

def owned.yes(+x: Fl.Val, +run: Nt.Res, +n: Nat, +s: Nt.State, +e: {run == Nt.Res.ret{Nt.Wd.num{n}, s} : Nt.Res}, h: Owned(x, run)) -> {Fi.Val.is_own(x) == True{} : Bool}:
  match h:
    case Inl{Tuple{+t, +e2}}:
      K.ff({Fi.Val.is_own(x) == True{} : Bool}, (%e : {False{} == is.num(_) : Bool}; Equal.sym(Bool, is.num(run), False{}, Equal.cong(Nt.Res, Bool, r => is.num(r), run, Nt.Res.ret{Nt.Wd.none{}, t}, e2))))
    case Inr{Tuple{Tuple{_, own}, _}}:
      own
