# collector: a full collection, and a sweep of the arrays after it
# ================================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
import ./gc_mem.bend as M
import ./gc_list.bend as Li
import ./gc_does.bend as D
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./gc_write.bend as Wr
import ./gc_young.bend as Yo
import ./gc_ensure.bend as En
import ./gc_reach.bend as Re
import ./gc_room.bend as Rm
import ./gc_major.bend as Mj
import ./gc_gather.bend as Ga
import ./gc_funs.bend as Fu
import ./arr_spec.bend as A
import ./arr_state.bend as As
import ./arr_ops.bend as Ao
import ./arr_heap.bend as Ah
import ./arr_heal.bend as He
import ./arr_mem.bend as Am
import ./arr_sweep.bend as Sw
import ./gc_kept.bend as Ke
import ./gc_olds.bend as Gw
import ./arr_copy.bend as Ac
import ./gc_inv.bend as In
import ./arr_marks.bend as Mk
import ./arr_walk.bend as Wa

# Words 0 and 4 of the memory of arrays
# -------------------------------------

def is.zero(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.num{0n}:
      True{}
    case _:
      False{}

def zero.one(-P: Data, +p: Nat, h: {Nt.Wd.num{0n} == Nt.Wd.num{1n+p} : Nt.Wd}) -> P:
  K.ft(P, Equal.cong(Nt.Wd, Bool, w => is.zero(w), Nt.Wd.num{0n}, Nt.Wd.num{1n+p}, h))

# a memory with a directory has pages
def Real(+f: Nt.Wd) -> Data:
  {f == Nt.Wd.flat{Nt.Flat.ws(f), Nt.Flat.pages(f)} : Nt.Wd}

def real.one(f: Nt.Wd, +p: Nat, h: A.Is(Nt.Flat.ws(f), 0n, Nt.Wd.num{1n+p})) -> Real(f):
  match f h:
    case Nt.Wd.flat{_, _} _:
      {==}
    case Nt.Wd.ptr{+t, +d, +a, +uw1748} h0:
      zero.one(Real(f), p, h0)
    case Nt.Wd.ctor{+k} h0:
      zero.one(Real(f), p, h0)
    case Nt.Wd.odd{+k} h0:
      zero.one(Real(f), p, h0)
    case Nt.Wd.lab{+k} h0:
      zero.one(Real(f), p, h0)
    case Nt.Wd.rfl{} h0:
      zero.one(Real(f), p, h0)
    case Nt.Wd.opq{} h0:
      zero.one(Real(f), p, h0)
    case Nt.Wd.nil{} h0:
      zero.one(Real(f), p, h0)
    case Nt.Wd.nat{+n} h0:
      zero.one(Real(f), p, h0)
    case Nt.Wd.word{+n, +w} h0:
      zero.one(Real(f), p, h0)
    case Nt.Wd.u32{+w} h0:
      zero.one(Real(f), p, h0)
    case Nt.Wd.fun{+u} h0:
      zero.one(Real(f), p, h0)
    case Nt.Wd.exp{+u} h0:
      zero.one(Real(f), p, h0)
    case Nt.Wd.none{} h0:
      zero.one(Real(f), p, h0)
    case Nt.Wd.hdr{+n, +u} h0:
      zero.one(Real(f), p, h0)
    case Nt.Wd.fwd{+a} h0:
      zero.one(Real(f), p, h0)
    case Nt.Wd.adr{+a} h0:
      zero.one(Real(f), p, h0)
    case Nt.Wd.num{+n} h0:
      zero.one(Real(f), p, h0)
    case Nt.Wd.arr{+a, +s, +k, +uw1749} h0:
      zero.one(Real(f), p, h0)
    case Nt.Wd.slot{+a, +n} h0:
      zero.one(Real(f), p, h0)
    case Nt.Wd.raw{+bs} h0:
      zero.one(Real(f), p, h0)

# no sweep is due: arrays may still take words, or there are few of them
def Small(+f: Nt.Wd, +z: Nat) -> Data:
  Sp.Alt(Hp.Ex(Nat, p => A.Is(Nt.Flat.ws(f), 4n, Nt.Wd.num{1n+p})),
    Sp.And(A.Is(Nt.Flat.ws(f), 4n, Nt.Wd.num{0n}), Hp.Ex(Nat, j => Sp.And(A.Is(Nt.Flat.ws(f), 0n, Nt.Wd.num{j}), Sp.Le(1n+j, z)))))

def Big(+f: Nt.Wd, +z: Nat, +ds: List<&2, A.Blk>) -> Data:
  Sp.And(A.Is(Nt.Flat.ws(f), 4n, Nt.Wd.num{0n}), Sp.And(A.Is(Nt.Flat.ws(f), 0n, Nt.Wd.num{A.Dir.end(ds)}), Sp.Le(z, A.Dir.end(ds))))

def due(+f: Nt.Wd, +z: Nat, +some: Sp.Le(1n, z), +ds: List<&2, A.Blk>, +max: Nat, flat: A.Flat.is(f, ds, max)) -> Sp.Alt(Small(f, z), Big(f, z, ds)):
  (_, ((e, (_, ((+k, (w4, _)), _))), _)) = flat
  {\{Zero: +w => \{Inl: \{Tuple: w0 => _ => Inl{Inr{(w, (0n, (w0, some)))}}; \{}}; \{Inr: +w0 => {\{Inl: le => Inr{(w, (w0, le))}; \{Inr: lt => Inl{Inr{(w, (A.Dir.end(ds), (w0, lt)))}}; \{}}} : @o2: Sp.Alt(Sp.Le(z, A.Dir.end(ds)), Sp.Le(1n+A.Dir.end(ds), z)) -> Sp.Alt(Small(f, z), Big(f, z, ds))}(M.le.or(z, A.Dir.end(ds))); \{}}}; \{Succ: p => w => e2 => Inl{Inl{(p, w)}}; \{}}} : @k2: Nat -> @w42: A.Is(Nt.Flat.ws(f), 4n, Nt.Wd.num{k2}) -> @e2: A.Ends.at(ds, Nt.Flat.ws(f)) -> Sp.Alt(Small(f, z), Big(f, z, ds))}(k, w4, e)

def flat.eight(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, flat: A.Flat.is(f, ds, max)) -> Sp.Le(8n, A.Flat.end(f)):
  (_, (_, (_, (le, _)))) = flat
  K.le.trans(8n, A.Dir.end(ds), A.Flat.end(f), Am.end.low(ds), le)

# The law
# -------

def Words(+r: Nat, +n: Nat, +a: Nat, +u: Nat) -> List<&2, Nt.Wd>:
  [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}, Nt.Wd.adr{u}]

def Tidy(+k: Nat, +r: Nat, +n: Nat, +a: Nat, +u: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.tidy()}, Words(r, n, a, u), s, fs)

# a collection ends as e, and the roots hold ys then, which stand for what xs did
def Got.kept(+y: Rt.Layout, +lq: Sp.Lim, +max: Nat, +ds: List<&2, A.Blk>, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +res: Nt.Res) -> Data:
  Hp.Ex(Rm.Got, e => Hp.Ex(Nt.Wd, f => Hp.Ex(Sp.Tree, ys => Sp.And({res == Rm.Got.res(e) : Nt.Res}, Sp.And(Rm.Got.is(y, lq, f, False{}, g, ys, a, e), Ke.Flat.kept(f, max, ds, xs, ys))))))

# Without a sweep
# ---------------

def Body(+y: Rt.Layout, +z: Nat) -> Nt.Ins:
  D.Fun.body(Rt.Fun.tidy(y, z))

def St(+y: Rt.Layout, +m: List<&2, Nt.Wd>, +hp: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng) -> Nt.State:
  Hp.State.of(m, Sp.Regs{hp, Rt.Layout.lim(y), Nt.Wd.adr{b}, Nt.Wd.adr{c}, top, full, end, next}, g)

# With a sweep
# ------------

def Much(+g: Hp.Eng, +k: Nat) -> Data:
  Sp.Le(8n+Nat.double(Nat.double(Nat.mul(Hp.Eng.max(g), Nt.Page.words()))), k)

# the sweep ends in a state in which the roots at r hold the same trees
def Swept(+y: Rt.Layout, +lq: Sp.Lim, +max: Nat, +ds: List<&2, A.Blk>, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +r: Nat, +res: Nt.Res) -> Data:
  Hp.Ex(Nt.State, t => Sp.And({res == Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res}, Got.kept(y, lq, max, ds, g, xs, a, Nt.Res.ret{Nt.Wd.adr{r}, t})))

def drops.app(oks: List<&2, Bool>, +ans: List<&2, Bool>, h: As.Drops(oks, ans)) -> Hp.Ex(List<&2, Bool>, ks => {oks == En.Oks.app(ks, ans) : List<&2, Bool>}):
  match oks h:
    case Nil{} e:
      (oks, Equal.sym(List<&2, Bool>, ans, oks, e))
    case Con{+x, +rest} Inl{e}:
      (Nil{}, Equal.sym(List<&2, Bool>, ans, oks, e))
    case Con{+x, +rest} Inr{d}:
      {\{Tuple: +ks2 => e2 => (Con{x, ks2}, Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{x, l}, rest, En.Oks.app(ks2, ans), e2)); \{}} : @h2: Hp.Ex(List<&2, Bool>, ks3 => {rest == En.Oks.app(ks3, ans) : List<&2, Bool>}) -> Hp.Ex(List<&2, Bool>, ks3 => {Con{x, rest} == En.Oks.app(ks3, ans) : List<&2, Bool>})}(drops.app(rest, ans, d))

# the state t is one of the heap
def Parts(+o: Nat, +m: List<&2, Nt.Wd>, +rg: Sp.Regs, +h: Hp.Eng, +t: Nt.State) -> Data:
  Hp.Ex(List<&2, Nt.Wd>, n => Hp.Ex(List<&2, Bool>, ans => Sp.And({t == Hp.State.of(n, rg, Hp.Eng{Hp.Eng.pages(h), Hp.Eng.max(h), ans}) : Nt.State}, Sp.And(Ah.Low(o, m, n), As.Drops(Hp.Eng.oks(h), ans)))))

# what the collection before the sweep gives
def Full(+y: Rt.Layout, +lq: Sp.Lim, +fl: Nt.Wd, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +r: Nat, +m: List<&2, Nt.Wd>, +rg: Sp.Regs, +h: Hp.Eng, +cs: List<&2, Sp.Spot>) -> Data:
  Rm.Got.is(y, lq, fl, True{}, g, xs, a, Rm.Got.goes{r, m, rg, h, cs})

# the arrays es after the sweep, and the k words of the old space
def Clean(+y: Rt.Layout, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +max: Nat, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +k: Nat, +top: Nat) -> Data:
  Gw.Swept(ds, es, Nt.Mem.get(n, Nt.Flat.at()), max, m, n, k, Rt.Layout.old(y), top)

# The steps of a sweep
# --------------------

def double.le(n: Nat) -> Sp.Le(n, Nat.double(n)):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      K.le.succ(p, Nat.double(p), double.le(p))

def twice.le(n: Nat) -> Sp.Le(Nat.add(n, n), Nat.double(n)):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      L.le([p, Nat.double(p)], [L.F{L.P{L.V{0n}, L.V{0n}}, L.V{1n}}], L.P{L.V{0n}, L.P{L.C{1n}, L.V{0n}}}, L.P{L.C{1n}, L.V{1n}}, (twice.le(p), {==}))

# All of it
# ---------

# the body of Rt.tidy ends as Got.kept says
def Bodied(+y: Rt.Layout, +z: Nat, +q: Nat, +lq: Sp.Lim, +max: Nat, +ds: List<&2, A.Blk>, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +r: Nat, +n: Nat, +u: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Nt.Res, res => Sp.And(D.Does(Body(y, z), q, Words(r, n, a, u), s, fs, res), Got.kept(y, lq, max, ds, g, xs, a, res)))

def big.does(+y: Rt.Layout, +z: Nat, +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +q: Nat, +r: Nat, +n: Nat, +a: Nat, +u: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +res: Nt.Res, +f: Nt.Wd, +hf: {Nt.Mem.get(m, Nt.Flat.at()) == f : Nt.Wd},
  +t8: Sp.Le(8n, A.Flat.end(f)), +ds: List<&2, A.Blk>, big: Big(f, Ft.Words(z), ds), +w: Nt.Wd, +t: Nt.State, +run: {Sp.Fn.run(q, Nt.Fn.rt{Rt.Rt.gather()}, Ga.Gather.words(r, n, a, 0n), St(y, m, hp, Rt.Layout.old(y), Rt.Layout.old(y), top, full, end, next, g), fs) == Nt.Res.ret{w, t} : Nt.Res},
  rest: D.Does(Rt.If1(Nt.Test.none{}, Rt.L(6n), Rt.Ret(Nt.Wd.none{}), Nt.Ins.call{Rt.Rt.tidy.sweep(), [], Nt.Ins.ret{Rt.L(6n)}}), q, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}, Nt.Wd.adr{u}, Nt.Wd.num{0n}, Nt.Wd.num{A.Dir.end(ds)}, w], t, fs, res)) ->
  D.Does(Body(y, z), q, Words(r, n, a, u), St(y, m, hp, b, c, top, full, end, next, g), fs, res):
  (w4, (w0, le)) = big
  +s = St(y, m, hp, b, c, top, full, end, next, g)
  +e = A.Dir.end(ds)
  (Nt.Wd.num{0n}, (Ao.fetch(s, f, Some{Nt.Wd.adr{4n}}, 4n, Nt.Wd.num{0n}, hf, {==}, K.le.trans(5n, 8n, A.Flat.end(f), {==}, t8), w4),
    Inl{({==}, (Nt.Wd.num{e}, (Ao.fetch(s, f, Some{Nt.Wd.adr{0n}}, 0n, Nt.Wd.num{e}, hf, {==}, K.le.trans(1n, 8n, A.Flat.end(f), {==}, t8), w0),
      Inr{((%Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.mul{}, Nt.Wd.num{Nt.Page.words()}, Nt.Wd.num{z}), Some{Nt.Wd.num{Ft.Words(z)}}, Ao.mul(Nt.Page.words(), z, fz)) : {Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.num{e}}, _) == Some{False{}} : Maybe<&2, Bool>}; O.less.no(e, Ft.Words(z), le)), (Nt.Wd.adr{Rt.Layout.old(y)}, ({==}, (Nt.Wd.adr{Rt.Layout.old(y)}, ({==}, (Ga.Gather.words(r, n, a, 0n), (w, (t, ({==}, (run, rest))))))))))})))}))

def local.at(u: Nt.State, +i: Nat, +ls: List<&2, Nt.Wd>) -> {Nt.State.exp(u, Rt.L(i), ls) == Nt.Wds.get(ls, i) : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      {==}

def bodied(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +z: Nat, +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +k: Nat, +r: Nat, +a: Nat, +u: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: Sw.Sweep.found(y, z, fs), +f: Nt.Wd, +hf: {Nt.Mem.get(m, Nt.Flat.at()) == f : Nt.Wd},
  +much: Much(g, k), +ds: List<&2, A.Blk>, +flat: A.Flat.is(f, ds, Hp.Eng.max(g)), +lq: Sp.Lim, +xs: Sp.Tree, +valid: Ke.Valid(xs, ds), one: Ga.Gathered(y, lq, f, False{}, 3n+k, r, Sp.Tree.count(xs), a, u, m, Sp.Regs{hp, Rt.Layout.lim(y), Nt.Wd.adr{b}, Nt.Wd.adr{c}, top, full, end, next}, g, xs, fs),
  all: Ga.Gathered(y, lq, f, True{}, 3n+k, r, Sp.Tree.count(xs), a, 0n, m, Sp.Regs{hp, Rt.Layout.lim(y), Nt.Wd.adr{Rt.Layout.old(y)}, Nt.Wd.adr{Rt.Layout.old(y)}, top, full, end, next}, g, xs, fs), o: Sp.Alt(Small(f, Ft.Words(z)), Big(f, Ft.Words(z), ds))) ->
  Bodied(y, z, 3n+k, lq, Hp.Eng.max(g), ds, g, xs, a, r, Sp.Tree.count(xs), u, St(y, m, hp, b, c, top, full, end, next, g), fs):
  match one all o:
    case Tuple{+e, Tuple{+run, got}} _ Inl{sm}:
      +res = Rm.Got.res(e)
      (res, ({\{Inl: \{Tuple: +p => w4 => (Nt.Wd.num{1n+p}, (Ao.fetch(St(y, m, hp, b, c, top, full, end, next, g), f, Some{Nt.Wd.adr{4n}}, 4n, Nt.Wd.num{1n+p}, hf, {==}, K.le.trans(5n, 8n, A.Flat.end(f), {==}, flat.eight(f, ds, Hp.Eng.max(g), flat)), w4), Inr{(O.some(Bool, Nat.is_eq(1n+p, 0n), False{}, {==}), (Ga.Gather.words(r, Sp.Tree.count(xs), a, u), ({==}, run)))})); \{}}; \{Inr: \{Tuple: w4 => \{Tuple: +j => \{Tuple: w0 => lt => (Nt.Wd.num{0n}, (Ao.fetch(St(y, m, hp, b, c, top, full, end, next, g), f, Some{Nt.Wd.adr{4n}}, 4n, Nt.Wd.num{0n}, hf, {==}, K.le.trans(5n, 8n, A.Flat.end(f), {==}, flat.eight(f, ds, Hp.Eng.max(g), flat)), w4), Inl{({==}, (Nt.Wd.num{j}, (Ao.fetch(St(y, m, hp, b, c, top, full, end, next, g), f, Some{Nt.Wd.adr{0n}}, 0n, Nt.Wd.num{j}, hf, {==}, K.le.trans(1n, 8n, A.Flat.end(f), {==}, flat.eight(f, ds, Hp.Eng.max(g), flat)), w0), Inl{((%Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.mul{}, Nt.Wd.num{Nt.Page.words()}, Nt.Wd.num{z}), Some{Nt.Wd.num{Ft.Words(z)}}, Ao.mul(Nt.Page.words(), z, fz)) : {Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.num{j}}, _) == Some{True{}} : Maybe<&2, Bool>}; O.less.yes(j, Ft.Words(z), lt)), (Ga.Gather.words(r, Sp.Tree.count(xs), a, u), ({==}, run)))})))})); \{}}; \{}}; \{}}; \{}}} : @sm2: Small(f, Ft.Words(z)) -> D.Does(Body(y, z), 3n+k, Words(r, Sp.Tree.count(xs), a, u), St(y, m, hp, b, c, top, full, end, next, g), fs, res)}(sm), (e, (f, (xs, ({==}, (got, (ds, (flat, Gw.sims.refl(xs, ds, valid))))))))))
    case +_ Tuple{+e, Tuple{+run, got}} Inr{big}:
      +bg = {big : Big(f, Ft.Words(z), ds)}
      {\{Rm.Got.goes: +r2 => +m2 => +rg => +h => +cs => +run2 => +got2 => {\{Tuple: +v => \{Tuple: +sr => got5 => (Nt.Res.ret{Nt.Wd.adr{r2}, v}, (big.does(y, z, fz, 3n+k, r, Sp.Tree.count(xs), a, u, m, hp, b, c, top, full, end, next, g, fs, Nt.Res.ret{Nt.Wd.adr{r2}, v}, f, hf, flat.eight(f, ds, Hp.Eng.max(g), flat), ds, bg, Nt.Wd.adr{r2}, Hp.State.of(m2, rg, h), run2, Inr{({==}, ([], (Nt.Wd.num{0n}, (v, ({==}, (sr, (Nt.Wd.adr{r2}, (local.at(v, 6n, [Nt.Wd.adr{r}, Nt.Wd.num{Sp.Tree.count(xs)}, Nt.Wd.num{a}, Nt.Wd.adr{u}, Nt.Wd.num{0n}, Nt.Wd.num{A.Dir.end(ds)}, Nt.Wd.adr{r2}, Nt.Wd.num{0n}]), {==}))))))))}), got5)); \{}}; \{}} : @sw2: Swept(y, lq, Hp.Eng.max(g), ds, g, xs, a, r2, Sw.Sweep.run(3n+k, Hp.State.of(m2, rg, h), fs)) -> Bodied(y, z, 3n+k, lq, Hp.Eng.max(g), ds, g, xs, a, r, Sp.Tree.count(xs), u, St(y, m, hp, b, c, top, full, end, next, g), fs)}({\{Tuple: +fm => \{Tuple: +w1060 => \{Tuple: +pg => \{Tuple: +ok => \{Tuple: +gr => \{Tuple: +w1061 => \{Tuple: +w1062 => \{Tuple: +w1063 => \{Tuple: +w1064 => \{Tuple: +topped => \{Tuple: +te => \{Tuple: +zs => \{Tuple: +hz => \{Tuple: +ez => \{Tuple: +w1065 => \{Tuple: +w1066 => +parts => (+old = Rt.Layout.old(y); +n4 = Sp.Tree.count(zs); +vs = Hp.Mem.words(n4, m2, old); +s = Hp.State.of(m2, rg, h); +pw = Nt.Page.words(); +max = Hp.Eng.max(g); +em = Re.max.later(g, h, gr); +mo = K.p2.snd(Sp.Le(Hp.Eng.pages(h), Hp.Eng.max(h)), Sp.Le(Hp.Eng.max(h), U32.to_nat(Sp.Pages.most())), En.engine.split(h, ok)); +el = Re.engine.le(h, ok); +len = Li.len.words(n4, m2, old); +tp = {(%pg : Sp.Le(Rm.Top(rg), _); te) : Sp.Le(Rm.Top(rg), Nat.mul(Hp.Eng.pages(h), pw))}; +tm = {(%em : Sp.Le(Rm.Top(rg), Nat.mul(_, pw)); K.le.trans(Rm.Top(rg), Nat.mul(Hp.Eng.pages(h), pw), Nat.mul(Hp.Eng.max(h), pw), tp, L.le.mul(Hp.Eng.pages(h), Hp.Eng.max(h), pw, el))) : Sp.Le(Rm.Top(rg), Nat.mul(max, pw))}; +nm = {K.le.trans(n4, Rm.Top(rg), Nat.mul(max, pw), (%ez : Sp.Le(n4, _); K.le.add(n4, old)), tm) : Sp.Le(n4, Nat.mul(max, pw))}; +ln = {(%Equal.sym(Nat, M.len(vs), n4, len) : Sp.Le(_, Nat.mul(max, pw)); nm) : Sp.Le(M.len(vs), Nat.mul(max, pw))}; +e2 = {(%Equal.sym(Nat, M.len(vs), n4, len) : {Nat.add(_, old) == Rm.Top(rg) : Nat}; ez) : {Nat.add(M.len(vs), old) == Rm.Top(rg) : Nat}}; +wv = {(%Equal.sym(Nat, M.len(vs), n4, len) : {Hp.Mem.words(_, m2, old) == vs : List<&2, Nt.Wd>}; {==}) : {Hp.Mem.words(M.len(vs), m2, old) == vs : List<&2, Nt.Wd>}}; +tw = {K.le.trans(2n, 4n, Rt.Layout.old(y), {==}, K.le.trans(4n, Rt.Layout.start(y), Rt.Layout.old(y), Mj.fine.start(y, fine), K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y)))) : Sp.Le(2n, old)}; +o3 = Nat.sub(old, 2n); +eo = {K.le.sub(2n, old, tw) : {2n+o3 == old : Nat}}; +wo = {(%Equal.sym(Nat, 2n+o3, old, eo) : {Hp.Mem.words(M.len(vs), m2, _) == vs : List<&2, Nt.Wd>}; wv) : {Hp.Mem.words(M.len(vs), m2, 2n+o3) == vs : List<&2, Nt.Wd>}}; +eq = {(%Equal.sym(Nat, 2n+o3, old, eo) : {Nat.add(M.len(vs), _) == Rm.Top(rg) : Nat}; e2) : {Nat.add(M.len(vs), 2n+o3) == Rm.Top(rg) : Nat}}; +mx = {(%em : Sp.Le(_, U32.to_nat(Sp.Pages.most())); mo) : Sp.Le(max, U32.to_nat(Sp.Pages.most()))}; {\{Tuple: +t3 => \{Tuple: +es => \{Tuple: +ns => \{Tuple: run3 => \{Tuple: mv => \{Tuple: flat3 => \{Tuple: +en => sv0 => (+old2 = Rt.Layout.old(y); +vs2 = Hp.Mem.words(n4, m2, old2); +e1 = {(%eo : {Hp.Mem.words(M.len(vs2), Sp.State.mem(t3), _) == ns : List<&2, Nt.Wd>}; en) : {Hp.Mem.words(M.len(vs2), Sp.State.mem(t3), old2) == ns : List<&2, Nt.Wd>}}; +e24 = {(%Li.len.words(n4, m2, old2) : {Hp.Mem.words(_, Sp.State.mem(t3), old2) == ns : List<&2, Nt.Wd>}; e1) : {Hp.Mem.words(n4, Sp.State.mem(t3), old2) == ns : List<&2, Nt.Wd>}}; {\{Tuple: +n2 => \{Tuple: +ans2 => \{Tuple: +et => \{Tuple: +low => dr0 => (+dr = {dr0 : As.Drops(Hp.Eng.oks(h), ans2)}; +u2 = Hp.State.of(n2, rg, Hp.Eng{Hp.Eng.pages(h), Hp.Eng.max(h), ans2}); +cl = {((ez, (%et : He.Sames(ds, es, Hp.Mem.words(n4, m2, Rt.Layout.old(y)), Hp.Mem.words(n4, Sp.State.mem(_), Rt.Layout.old(y))); (%Equal.sym(List<&2, Nt.Wd>, Hp.Mem.words(n4, Sp.State.mem(t3), old2), ns, e24) : He.Sames(ds, es, vs2, _); sv0))), ({\{Zero: t0 => _ => K.ff(Gw.Stay(2n, m2, n2, Rt.Bottom.frame()), t0); \{Succ: \{Zero: t0 => _ => K.ff(Gw.Stay(2n, m2, n2, Rt.Bottom.frame()), t0); \{Succ: +p2 => _ => +l0 => (+l = {Ah.low.drop(p2, 2n, m2, n2, (%L.eq([p2], [], L.P{L.C{2n}, L.V{0n}}, L.P{L.V{0n}, L.C{2n}}, {==}) : Ah.Low(_, m2, n2); l0)) : Ah.Low(2n, m2, n2)}; {\{Tuple: a2 => \{Tuple: b2 => _ => (b2, (a2, Unit{})); \{}}; \{}} : @h23: Ah.Low(2n, m2, n2) -> Gw.Stay(2n, m2, n2, Rt.Bottom.frame())}(l)); \{}}}; \{}}} : @o2: Nat -> @two2: Sp.Le(2n, o2) -> @h32: Ah.Low(o2, m2, n2) -> Gw.Stay(2n, m2, n2, Rt.Bottom.frame())}(o3, (%Equal.sym(Nat, 2n+o3, Rt.Layout.old(y), eo) : Sp.Le(4n, _); K.le.trans(4n, Rt.Layout.start(y), Rt.Layout.old(y), Mj.fine.start(y, fine), K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y)))), low), (mx, (%et : A.Flat.is(Nt.State.flat(_), es, Hp.Eng.max(g)); flat3)))) : Clean(y, ds, es, Hp.Eng.max(g), m2, n2, n4, Rm.Top(rg))}; (u2, ((%et : {Sw.Sweep.run(3n+k, s, fs) == Nt.Res.ret{Nt.Wd.num{0n}, _} : Nt.Res}; run3), {\{Tuple: _ => \{Tuple: fit => \{Tuple: pg2 => \{Tuple: ok2 => \{Tuple: gr3 => \{Tuple: _ => \{Tuple: room => \{Tuple: lims => \{Tuple: le => \{Tuple: topped2 => \{Tuple: te2 => _ => \{Tuple: +ys => \{Tuple: hy => +sm3 => (+e4 = {Equal.sym(Nat, Sp.Tree.count(ys), Sp.Tree.count(xs), Gw.sims.count(xs, ys, ds, es, sm3)) : {Sp.Tree.count(xs) == Sp.Tree.count(ys) : Nat}}; (Rm.Got.goes{r2, n2, rg, Hp.Eng{Hp.Eng.pages(h), Hp.Eng.max(h), ans2}, cs}, (Nt.Mem.get(n2, Nt.Flat.at()), (ys, ({==}, (({==}, (fit, (pg2, ((+g2 = {Hp.Eng{Hp.Eng.pages(h), Hp.Eng.max(h), ans2} : Hp.Eng}; En.engine.of(g2, En.engine.named(Hp.Eng.pages(h), Hp.Eng.max(h), Hp.Eng.pages(g2), Hp.Eng.max(g2), {==}, {==}, En.engine.split(h, ok2)))), ({\{Tuple: a22 => \{Tuple: b22 => \{Tuple: c2 => \{Tuple: +ks => e23 => \{Tuple: +js => f2 => ((a22, (b22, (c2, (En.Oks.app(ks, js), Equal.trans(List<&2, Bool>, Hp.Eng.oks(g), En.Oks.app(ks, Hp.Eng.oks(h)), En.Oks.app(En.Oks.app(ks, js), ans2), e23, (%Equal.sym(List<&2, Bool>, Hp.Eng.oks(h), En.Oks.app(js, ans2), f2) : {En.Oks.app(ks, _) == En.Oks.app(En.Oks.app(ks, js), ans2) : List<&2, Bool>}; Equal.sym(List<&2, Bool>, En.Oks.app(En.Oks.app(ks, js), ans2), En.Oks.app(ks, En.Oks.app(js, ans2)), K.app.assoc(Bool, ks, js, ans2)))))))) ); \{}}; \{}}; \{}}; \{}}; \{}} : @gr2: En.Grown(g, h) -> @d2: Hp.Ex(List<&2, Bool>, ks2 => {Hp.Eng.oks(h) == En.Oks.app(ks2, ans2) : List<&2, Bool>}) -> En.Grown(g, Hp.Eng{Hp.Eng.pages(h), Hp.Eng.max(h), ans2})}(gr3, drops.app(Hp.Eng.oks(h), ans2, dr)), (hy, (room, (lims, ((%e4 : Sp.Le(Nat.add(_, r2), Sp.Regs.end(rg)); le), (topped2, (te2, Unit{}))))))))))), (es, ({\{Tuple: _ => \{Tuple: _ => \{Tuple: _ => flat2 => flat2; \{}}; \{}}; \{}} : @h22: Clean(y, ds, es, Hp.Eng.max(g), m2, n2, n4, Rm.Top(rg)) -> A.Flat.is(Nt.Mem.get(n2, Nt.Flat.at()), es, Hp.Eng.max(g))}(cl), sm3)))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @got22: Full(y, lq, f, g, xs, a, r2, m2, rg, h, cs) -> @b3: Gw.Became(xs, n2, cs, ds, es, Sp.At.list{r2}) -> Got.kept(y, lq, Hp.Eng.max(g), ds, g, xs, a, Nt.Res.ret{Nt.Wd.adr{r2}, Hp.State.of(n2, rg, Hp.Eng{Hp.Eng.pages(h), Hp.Eng.max(h), ans2})})}((fm, (w1060, (pg, (ok, (gr, (w1061, (w1062, (w1063, (w1064, (topped, (te, (zs, (hz, (ez, (w1065, (w1066, parts)))))))))))))))), {\{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: hx => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: lo => \{Tuple: hi => _ => \{Tuple: +b4 => ag0 => Gw.tree.same(xs, m2, n2, cs, ds, es, Nt.Mem.get(n2, Nt.Flat.at()), Hp.Eng.max(g), n4, Rt.Layout.old(y), Rm.Top(rg), cl, Gw.within.aged(cs, Rt.Layout.old(y), Rm.Top(rg), b4, Rm.Top(rg), K.le.refl(Rm.Top(rg)), ag0), Nt.Wd.none{}, Sp.At.list{r2}, hx, (lo, hi)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @got3: Full(y, lq, f, g, xs, a, r2, m2, rg, h, cs) -> @ag2: Hp.Ex(Nat, b5 => Sp.Spots.aged(cs, Rt.Layout.old(y), Rm.Top(rg), b5)) -> Gw.Became(xs, n2, cs, ds, es, Sp.At.list{r2})}((fm, (w1060, (pg, (ok, (gr, (w1061, (w1062, (w1063, (w1064, (topped, (te, (zs, (hz, (ez, (w1065, (w1066, parts)))))))))))))))), {\{Sp.Regs: _ => _ => +from => +to => +top2 => _ => _ => _ => \{Tuple: ag => _ => (Sp.Wd.place(from), Wr.old.aged(from, to, cs, Rt.Layout.old(y), top2, ag)); \{}}; \{}} : @rg3: Sp.Regs -> @h3: Rm.Topped(y, rg3, cs) -> Hp.Ex(Nat, b6 => Sp.Spots.aged(cs, Rt.Layout.old(y), Rm.Top(rg3), b6))}(rg, topped)))))); \{}}; \{}}; \{}}; \{}} : @ps2: Parts(o3, m2, rg, h, t3) -> Swept(y, lq, Hp.Eng.max(g), ds, g, xs, a, r2, Sw.Sweep.run(3n+k, s, fs))}({\{Nt.State: +n3 => +hs => +p3 => +x => +ans => \{Tuple: on => \{Tuple: e12 => \{Tuple: e22 => \{Tuple: e32 => d => (n3, (ans, ((%Equal.sym(List<&2, Nt.Wd>, hs, Sp.Regs.words(rg), e12) : {Nt.State{n3, _, p3, x, ans} == Hp.State.of(n3, rg, Hp.Eng{Hp.Eng.pages(h), Hp.Eng.max(h), ans}) : Nt.State}; %Equal.sym(Nat, p3, Hp.Eng.pages(h), e22) : {Nt.State{n3, Sp.Regs.words(rg), _, x, ans} == Hp.State.of(n3, rg, Hp.Eng{Hp.Eng.pages(h), Hp.Eng.max(h), ans}) : Nt.State}; %Equal.sym(Nat, x, Hp.Eng.max(h), e32) : {Nt.State{n3, Sp.Regs.words(rg), Hp.Eng.pages(h), _, ans} == Hp.State.of(n3, rg, Hp.Eng{Hp.Eng.pages(h), Hp.Eng.max(h), ans}) : Nt.State}; {==} : {Nt.State{n3, hs, p3, x, ans} == Hp.State.of(n3, rg, Hp.Eng{Hp.Eng.pages(h), Hp.Eng.max(h), ans}) : Nt.State}), (on, d)))); \{}}; \{}}; \{}}; \{}}; \{}} : @t2: Nt.State -> @mv2: Ah.Shift(o3, Hp.State.of(m2, rg, h), t2) -> Parts(o3, m2, rg, h, t2)}(t3, mv))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @td2: Sw.Tidied(ds, Hp.Mem.words(n4, m2, Rt.Layout.old(y)), o3, Hp.Eng.max(g), Hp.State.of(m2, rg, h), Sw.Sweep.run(3n+k, s, fs)) -> Swept(y, lq, Hp.Eng.max(g), ds, g, xs, a, r2, Sw.Sweep.run(3n+k, s, fs))}(Sw.sweep.run(y, z, 2n+k, o3, Rm.Top(rg), Hp.Eng.pages(h), max, ds, vs, s, Nt.Flat.ws(f), Nt.Flat.pages(f), fs, found, ((Equal.trans(Nt.Wd, Nt.Mem.get(m2, Nt.Flat.at()), f, Nt.Wd.flat{Nt.Flat.ws(f), Nt.Flat.pages(f)}, fm, {\{Zero: low0 => _ => K.ff(Real(f), low0); \{Succ: +p4 => _ => h0 => real.one(f, p4, h0); \{}}} : @e3: Nat -> @low2: Sp.Le(1n, e3) -> @h2: A.Is(Nt.Flat.ws(f), 0n, Nt.Wd.num{e3}) -> Real(f)}(A.Dir.end(ds), K.le.trans(1n, 8n, A.Dir.end(ds), {==}, Am.end.low(ds)), {\{Tuple: _ => \{Tuple: w02 => _ => w02; \{}}; \{}} : @big2: Big(f, Ft.Words(z), ds) -> A.Is(Nt.Flat.ws(f), 0n, Nt.Wd.num{A.Dir.end(ds)})}(bg))), ({\{Tuple: _ => \{Tuple: w02 => _ => w02; \{}}; \{}} : @big2: Big(f, Ft.Words(z), ds) -> A.Is(Nt.Flat.ws(f), 0n, Nt.Wd.num{A.Dir.end(ds)})}(bg), ((wo, (eq, ({==}, (em, (%Equal.sym(Nt.Wd, Nt.Mem.get(m2, Nt.Flat.at()), f, fm) : A.Flat.is(_, ds, max); flat))))), Gw.old.fine(zs, xs, ds, valid, m2, cs, old, parts, hz)))), ((mx, (K.le.trans(Hp.Eng.pages(h), Hp.Eng.max(h), U32.to_nat(Sp.Pages.most()), el, mo), (tp, ({\{Sp.Regs: _ => _ => _ => _ => _ => _ => _ => _ => {==}; \{}} : @rg2: Sp.Regs -> {Nt.Wds.get(Sp.Regs.words(rg2), Nt.Reg.top()) == Some{Nt.Wd.adr{Rm.Top(rg2)}} : Maybe<&2, Nt.Wd>}}(rg), eo)))), (fz, L.le([M.len(vs), Nat.mul(max, pw), Nat.double(Nat.mul(max, pw)), Nat.double(Nat.double(Nat.mul(max, pw))), k], [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.V{1n}, L.V{1n}}, L.V{2n}}, L.F{L.P{L.V{1n}, L.V{1n}}, L.V{2n}}, L.F{L.P{L.V{2n}, L.V{2n}}, L.V{3n}}, L.F{L.P{L.C{8n}, L.V{3n}}, L.V{4n}}], L.P{L.V{0n}, L.P{L.C{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.C{8n}}}}}, L.P{L.C{2n}, L.V{4n}}, (ln, (twice.le(Nat.mul(max, pw)), (twice.le(Nat.mul(max, pw)), (twice.le(Nat.double(Nat.mul(max, pw))), (much, {==})))))))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @+got4: Full(y, lq, f, g, xs, a, r2, m2, rg, h, cs) -> Swept(y, lq, Hp.Eng.max(g), ds, g, xs, a, r2, Sw.Sweep.run(3n+k, Hp.State.of(m2, rg, h), fs))}(got2)); \{Rm.Got.full: +m2 => +rg => +h => +run2 => +got2 => (+t = Hp.State.of(m2, rg, h); +res2 = {Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}; (res2, (big.does(y, z, fz, 3n+k, r, Sp.Tree.count(xs), a, u, m, hp, b, c, top, full, end, next, g, fs, res2, f, hf, flat.eight(f, ds, Hp.Eng.max(g), flat), ds, bg, Nt.Wd.none{}, t, run2, Inl{({==}, (Nt.Wd.none{}, ({==}, {==})))}), (Rm.Got.full{m2, rg, h}, (f, (xs, ({==}, (got2, (ds, (flat, Gw.sims.refl(xs, ds, valid))))))))))); \{}}} : @e5: Rm.Got -> @+run4: {Sp.Fn.run(3n+k, Nt.Fn.rt{Rt.Rt.gather()}, Ga.Gather.words(r, Sp.Tree.count(xs), a, 0n), St(y, m, hp, Rt.Layout.old(y), Rt.Layout.old(y), top, full, end, next, g), fs) == Rm.Got.res(e5) : Nt.Res} -> @+got6: Rm.Got.is(y, lq, f, True{}, g, xs, a, e5) -> Bodied(y, z, 3n+k, lq, Hp.Eng.max(g), ds, g, xs, a, r, Sp.Tree.count(xs), u, St(y, m, hp, b, c, top, full, end, next, g), fs)}(e, run, got)

# how Rt.tidy ends
def Tidied(+y: Rt.Layout, +k: Nat, +lq: Sp.Lim, +ds: List<&2, A.Blk>, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +r: Nat, +u: Nat, +m: List<&2, Nt.Wd>, +rg: Sp.Regs, +fs: List<&2, Nt.Fun>) -> Data:
  Got.kept(y, lq, Hp.Eng.max(g), ds, g, xs, a, Tidy(k, r, Sp.Tree.count(xs), a, u, Hp.State.of(m, rg, g), fs))

def enough.much(+g: Hp.Eng, +k: Nat, +much: Much(g, k)) -> Rm.Enough(g, k):
  +p = Nat.mul(Hp.Eng.max(g), Nt.Page.words())
  +d = Nat.double(p)
  K.le.trans(4n+p, 8n+Nat.double(d), k, K.le.trans(p, d, 4n+Nat.double(d), double.le(p), K.le.trans(d, Nat.double(d), 4n+Nat.double(d), double.le(d), L.le.up(4n, Nat.double(d)))), much)

def sweep.found(+y: Rt.Layout, +z: Nat, +fs: List<&2, Nt.Fun>, +linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs), +in: Sp.Funs.in(Rt.Runtime.funs.with(y, z), fs)) -> Sw.Sweep.found(y, z, fs):
  (Fu.tidy.sweep.of(y, z, fs, in), ((Fu.tidy.heal(y, fs, linked), (Fu.array.copy(y, fs, linked), ((Fu.array.room(y, fs, linked), (Fu.array.find.gap(y, fs, linked), (Fu.tidy.next(y, fs, linked), Fu.high(y, fs, linked)))), ((Fu.array.all(y, fs, linked), ((Fu.array.find(y, fs, linked), Fu.array.old(y, fs, linked)), Fu.array.move(y, fs, linked))), (Fu.array.put(y, fs, linked), (Fu.array.seal(y, fs, linked), Fu.array.take(y, fs, linked))))))), (Fu.high(y, fs, linked), (Fu.tidy.clear(y, fs, linked), (Fu.tidy.scan(y, fs, linked), (Fu.tidy.walk.of(y, z, fs, in), (Fu.tidy.next(y, fs, linked), Fu.tidy.live(y, fs, linked))))))))

# LAW: Rt.tidy gives the roots at r the trees that they hold, and room, as Rt.gather does; and it keeps
# the arrays that these trees need
def tidy.run(+k: Nat, +y: Rt.Layout, +lq: Sp.Lim, +f: Nt.Wd, +ds: List<&2, A.Blk>, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +good: Mj.Good(y, lq, fs, xs, a), +r: Nat, +u: Nat, +m: List<&2, Nt.Wd>, +b: Nat, +c: Nat, +hp: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>,
  +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g), +much: Much(g, k), +fn: Sp.Spots.fit(new, Rt.Layout.start(y), hp), +fo: Sp.Spots.aged(old, Rt.Layout.old(y), r, b), +ho: Sp.Le(hp, Rt.Layout.old(y)),
  +ee: Sp.Le(Ga.Gather.arg(y, hp, Sp.Tree.count(xs), r), end), +bd: Re.Bound(y, lq, g, full), +rt: Ga.Rooted(y, lq, Nat.sub(hp, Rt.Layout.start(y)), r, full, end), +hx: Sp.Holds.list(xs, m, new, old, r), +wf: {Nt.Mem.get(m, Nt.Flat.at()) == f : Nt.Wd}, +flat: A.Flat.is(f, ds, Hp.Eng.max(g)), +valid: Ke.Valid(xs, ds), +uf: Sp.Le(u, full)) ->
  Tidied(y, 4n+k, lq, ds, g, xs, a, r, u, m, Sp.Regs{hp, Rt.Layout.lim(y), Nt.Wd.adr{b}, Nt.Wd.adr{c}, Nat.add(Sp.Tree.count(xs), r), full, end, next}, fs):
  {\{Tuple: +z => \{Tuple: +in => \{Tuple: +some => fz0 => (+fz = {fz0 : {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}}; +lo = Rt.Layout.old(y); +fp = Yo.plain.fit(old, lo, r, b, fo); +en = enough.much(g, k, much); {\{Tuple: +res => \{Tuple: does => got => (%Equal.sym(Nt.Res, Tidy(1n+(3n+k), r, Sp.Tree.count(xs), a, u, Hp.State.of(m, Sp.Regs{hp, Rt.Layout.lim(y), Nt.Wd.adr{b}, Nt.Wd.adr{c}, Nat.add(Sp.Tree.count(xs), r), full, end, next}, g), fs), res, D.fun.run(Rt.Fun.tidy(y, z), 3n+k, Words(r, Sp.Tree.count(xs), a, u), Hp.State.of(m, Sp.Regs{hp, Rt.Layout.lim(y), Nt.Wd.adr{b}, Nt.Wd.adr{c}, Nat.add(Sp.Tree.count(xs), r), full, end, next}, g), fs, res, Fu.tidy.of(y, z, fs, in), {==}, does)) : Got.kept(y, lq, Hp.Eng.max(g), ds, g, xs, a, _); got); \{}}; \{}} : @h2: Bodied(y, z, 3n+k, lq, Hp.Eng.max(g), ds, g, xs, a, r, Sp.Tree.count(xs), u, Hp.State.of(m, Sp.Regs{hp, Rt.Layout.lim(y), Nt.Wd.adr{b}, Nt.Wd.adr{c}, Nat.add(Sp.Tree.count(xs), r), full, end, next}, g), fs) -> Tidied(y, 1n+(3n+k), lq, ds, g, xs, a, r, u, m, Sp.Regs{hp, Rt.Layout.lim(y), Nt.Wd.adr{b}, Nt.Wd.adr{c}, Nat.add(Sp.Tree.count(xs), r), full, end, next}, fs)}(bodied(y, Mj.good.fine(y, lq, fs, xs, a, good), z, fz, k, r, a, u, m, hp, b, c, Nat.add(Sp.Tree.count(xs), r), full, end, next, g, fs, sweep.found(y, z, fs, Mj.good.linked(y, lq, fs, xs, a, good), in), f, wf, much, ds, flat, lq, xs, valid, Ga.gather.run(k, y, lq, f, False{}, fs, xs, a, good, r, m, u, b, c, hp, full, end, next, g, new, old, pg, ok, en, fn, fo, ho, ee, bd, rt, uf, hx, wf, Unit{}), Ga.gather.run(k, y, lq, f, True{}, fs, xs, a, good, r, m, 0n, lo, lo, hp, full, end, next, g, new, Yo.Plain(old), pg, ok, en, fn, Yo.fit.aged(Yo.Plain(old), lo, r, fp), ho, ee, bd, rt, K.le.of_zero(full), Yo.plain(xs, m, new, old, lo, r, fp, Sp.At.list{r}, hx), wf, ({==}, ({==}, {==}))), due(f, Ft.Words(z), some, ds, Hp.Eng.max(g), flat)))); \{}}; \{}}; \{}} : @h3: Hp.Ex(Nat, z2 => Fu.Sized(y, fs, z2)) -> Tidied(y, 4n+k, lq, ds, g, xs, a, r, u, m, Sp.Regs{hp, Rt.Layout.lim(y), Nt.Wd.adr{b}, Nt.Wd.adr{c}, Nat.add(Sp.Tree.count(xs), r), full, end, next}, fs)}(Fu.sized(y, fs, Mj.good.linked(y, lq, fs, xs, a, good)))
