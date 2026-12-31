# collector: a full collection, and a sweep of the arrays after it
# ================================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./gc_list.bend as Li
import ./gc_keep.bend as Kp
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
import ./arr_walk.bend as Wa
import ./arr_sweep.bend as Sw
import ./gc_kept.bend as Ke
import ./gc_olds.bend as Gw
import ./gc_core.bend as Cr
import ./gc_lows.bend as Lws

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
      zero.one(Real(Nt.Wd.ptr{t, d, a, uw1748}), p, h0)
    case Nt.Wd.ctor{+k} h0:
      zero.one(Real(Nt.Wd.ctor{k}), p, h0)
    case Nt.Wd.odd{+k} h0:
      zero.one(Real(Nt.Wd.odd{k}), p, h0)
    case Nt.Wd.lab{+k} h0:
      zero.one(Real(Nt.Wd.lab{k}), p, h0)
    case Nt.Wd.rfl{} h0:
      zero.one(Real(Nt.Wd.rfl{}), p, h0)
    case Nt.Wd.opq{} h0:
      zero.one(Real(Nt.Wd.opq{}), p, h0)
    case Nt.Wd.nil{} h0:
      zero.one(Real(Nt.Wd.nil{}), p, h0)
    case Nt.Wd.nat{+n} h0:
      zero.one(Real(Nt.Wd.nat{n}), p, h0)
    case Nt.Wd.word{+n, +w} h0:
      zero.one(Real(Nt.Wd.word{n, w}), p, h0)
    case Nt.Wd.u32{+w} h0:
      zero.one(Real(Nt.Wd.u32{w}), p, h0)
    case Nt.Wd.fun{+u} h0:
      zero.one(Real(Nt.Wd.fun{u}), p, h0)
    case Nt.Wd.exp{+u} h0:
      zero.one(Real(Nt.Wd.exp{u}), p, h0)
    case Nt.Wd.none{} h0:
      zero.one(Real(Nt.Wd.none{}), p, h0)
    case Nt.Wd.hdr{+n, +u} h0:
      zero.one(Real(Nt.Wd.hdr{n, u}), p, h0)
    case Nt.Wd.fwd{+a} h0:
      zero.one(Real(Nt.Wd.fwd{a}), p, h0)
    case Nt.Wd.adr{+a} h0:
      zero.one(Real(Nt.Wd.adr{a}), p, h0)
    case Nt.Wd.num{+n} h0:
      zero.one(Real(Nt.Wd.num{n}), p, h0)
    case Nt.Wd.arr{+a, +s, +k, +uw1749} h0:
      zero.one(Real(Nt.Wd.arr{a, s, k, uw1749}), p, h0)
    case Nt.Wd.slot{+a, +n} h0:
      zero.one(Real(Nt.Wd.slot{a, n}), p, h0)
    case Nt.Wd.raw{+bs} h0:
      zero.one(Real(Nt.Wd.raw{bs}), p, h0)

def real(+f: Nt.Wd, e: Nat, low: Sp.Le(1n, e), h: A.Is(Nt.Flat.ws(f), 0n, Nt.Wd.num{e})) -> Real(f):
  match e low h:
    case 0n low0 _:
      K.ff(Real(f), low0)
    case 1n+(+p) _ h0:
      real.one(f, p, h0)

# no sweep is due: arrays may still take words, or there are few of them
def Small(+f: Nt.Wd, +z: Nat) -> Data:
  Sp.Alt(Hp.Ex(Nat, p => A.Is(Nt.Flat.ws(f), 4n, Nt.Wd.num{1n+p})),
    Sp.And(A.Is(Nt.Flat.ws(f), 4n, Nt.Wd.num{0n}), Hp.Ex(Nat, j => Sp.And(A.Is(Nt.Flat.ws(f), 0n, Nt.Wd.num{j}), Sp.Le(1n+j, z)))))

def Big(+f: Nt.Wd, +z: Nat, +ds: List<&2, A.Blk>) -> Data:
  Sp.And(A.Is(Nt.Flat.ws(f), 4n, Nt.Wd.num{0n}), Sp.And(A.Is(Nt.Flat.ws(f), 0n, Nt.Wd.num{A.Dir.end(ds)}), Sp.Le(z, A.Dir.end(ds))))

def due.far(+f: Nt.Wd, +z: Nat, +ds: List<&2, A.Blk>, +w4: A.Is(Nt.Flat.ws(f), 4n, Nt.Wd.num{0n}), +w0: A.Is(Nt.Flat.ws(f), 0n, Nt.Wd.num{A.Dir.end(ds)}), o: Sp.Alt(Sp.Le(z, A.Dir.end(ds)), Sp.Le(1n+A.Dir.end(ds), z))) -> Sp.Alt(Small(f, z), Big(f, z, ds)):
  match o:
    case Inl{le}:
      Inr{(w4, (w0, le))}
    case Inr{lt}:
      Inl{Inr{(w4, (A.Dir.end(ds), (w0, lt)))}}

def due.zero(+f: Nt.Wd, +z: Nat, +some: Sp.Le(1n, z), +ds: List<&2, A.Blk>, +w4: A.Is(Nt.Flat.ws(f), 4n, Nt.Wd.num{0n}), e: A.Ends.at(ds, Nt.Flat.ws(f))) -> Sp.Alt(Small(f, z), Big(f, z, ds)):
  match e:
    case Inl{Tuple{w0, _}}:
      Inl{Inr{(w4, (0n, (w0, some)))}}
    case Inr{w0}:
      due.far(f, z, ds, w4, w0, M.le.or(z, A.Dir.end(ds)))

def due.of(+f: Nt.Wd, +z: Nat, +some: Sp.Le(1n, z), +ds: List<&2, A.Blk>, k: Nat, w4: A.Is(Nt.Flat.ws(f), 4n, Nt.Wd.num{k}), e: A.Ends.at(ds, Nt.Flat.ws(f))) -> Sp.Alt(Small(f, z), Big(f, z, ds)):
  match k w4:
    case 0n w:
      due.zero(f, z, some, ds, w, e)
    case 1n+p w:
      Inl{Inl{(p, w)}}

def due(+f: Nt.Wd, +z: Nat, +some: Sp.Le(1n, z), +ds: List<&2, A.Blk>, +max: Nat, flat: A.Flat.is(f, ds, max)) -> Sp.Alt(Small(f, z), Big(f, z, ds)):
  (_, ((e, (_, ((+k, (w4, _)), _))), _)) = flat
  due.of(f, z, some, ds, k, w4, e)

def flat.eight(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, flat: A.Flat.is(f, ds, max)) -> Sp.Le(8n, A.Flat.end(f)):
  (_, (_, (_, (le, _)))) = flat
  K.le.trans(8n, A.Dir.end(ds), A.Flat.end(f), Am.end.low(ds), le)

# The law
# -------

def Words(+r: Nat, +n: Nat, +a: Nat, +u: Nat) -> List<&2, Nt.Wd>:
  [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}, Nt.Wd.adr{u}]

def Tidy(+k: Nat, +r: Nat, +n: Nat, +a: Nat, +u: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.tidy()}, Words(r, n, a, u), s, fs)

def word.same(n: Nat, i: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +m0: List<&2, Nt.Wd>, le: Sp.Le(1n+i, n), +e: {Hp.Mem.words(n, m, a) == Hp.Mem.words(n, m0, a) : List<&2, Nt.Wd>}) -> {Nt.Mem.get(m, Nat.add(i, a)) == Nt.Mem.get(m0, Nat.add(i, a)) : Nt.Wd}:
  match n i le:
    case 0n +j l:
      K.ff({Nt.Mem.get(m, Nat.add(j, a)) == Nt.Mem.get(m0, Nat.add(j, a)) : Nt.Wd}, l)
    case 1n+(+p) 0n _:
      Equal.cong(List<&2, Nt.Wd>, Nt.Wd, ws => Nt.Mem.get(ws, 0n), Hp.Mem.words(1n+p, m, a), Hp.Mem.words(1n+p, m0, a), e)
    case 1n+(+p) 1n+(+j) l:
      %K.add.succ(j, a) : {Nt.Mem.get(m, _) == Nt.Mem.get(m0, _) : Nt.Wd}
      word.same(p, j, 1n+a, m, m0, l, Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, ws => Kp.tail(ws), Hp.Mem.words(1n+p, m, a), Hp.Mem.words(1n+p, m0, a), e))

# the words 2 to the nursery are those of m0
def Stays(+y: Rt.Layout, +m0: List<&2, Nt.Wd>, e: Rm.Got) -> Data:
  match e:
    case Rm.Got.goes{_, +m, _, _, _}:
      Ah.Low(Nat.sub(Rt.Layout.start(y), 2n), m0, m)
    case Rm.Got.full{_, _, _}:
      Unit

def stays.go(q: Nat, +n: Nat, +m: List<&2, Nt.Wd>, +m0: List<&2, Nt.Wd>, +le: Sp.Le(2n+q, n), +e: {Hp.Mem.words(n, m, 0n) == Hp.Mem.words(n, m0, 0n) : List<&2, Nt.Wd>}) -> Ah.Low(q, m0, m):
  match q le:
    case 0n _:
      Unit{}
    case 1n+(+p) +le:
      ((%K.add.zero(2n+p) : {Nt.Mem.get(m, _) == Nt.Mem.get(m0, _) : Nt.Wd}; word.same(n, 2n+p, 0n, m, m0, le, e)), stays.go(p, n, m, m0, K.le.trans(2n+p, 3n+p, n, L.le.up(1n, 2n+p), le), e))

# the words that a collection keeps
def All(+y: Rt.Layout, +m0: List<&2, Nt.Wd>) -> Lws.Low:
  Lws.Low{m0, Rt.Layout.start(y)}

def stays(+y: Rt.Layout, +m0: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, h: Lws.Low.below(y, m, All(y, m0))) -> Ah.Low(Nat.sub(Rt.Layout.start(y), 2n), m0, m):
  ((+two, e), _) = h
  +st = Rt.Layout.start(y)
  stays.go(Nat.sub(st, 2n), st, m, m0, (%Equal.sym(Nat, 2n+Nat.sub(st, 2n), st, K.le.sub(2n, st, two)) : Sp.Le(_, st); K.le.refl(st)), e)

def low.two(+y: Rt.Layout, +m0: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, h: Lws.Low.below(y, m, All(y, m0))) -> Sp.Le(2n, Rt.Layout.start(y)):
  ((two, _), _) = h
  two

def low.word(+y: Rt.Layout, +m0: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, h: Lws.Low.below(y, m, All(y, m0))) -> {Nt.Mem.get(m, Nt.Flat.at()) == Nt.Mem.get(m0, Nt.Flat.at()) : Nt.Wd}:
  (l, _) = h
  Lws.flat(m, All(y, m0), l)

def all.refl(+y: Rt.Layout, +m: List<&2, Nt.Wd>, two: Sp.Le(2n, Rt.Layout.start(y))) -> Lws.Low.below(y, m, All(y, m)):
  ((two, {==}), K.le.refl(Rt.Layout.start(y)))

def stays.of(+y: Rt.Layout, +lq: Sp.Lim, +dn: Bool, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +m0: List<&2, Nt.Wd>, e: Rm.Got, h: Rm.Got.is(y, lq, All(y, m0), dn, g, xs, a, e)) -> Stays(y, m0, e):
  match e h:
    case Rm.Got.goes{_, +m, _, _, _} Tuple{Tuple{Tuple{l, _}, _}, _}:
      stays(y, m0, m, l)
    case Rm.Got.full{_, _, _} _:
      Unit{}

# a collection ends as e, and the roots hold ys then, which stand for what xs did
def Got.kept(+y: Rt.Layout, +lq: Sp.Lim, +max: Nat, +ds: List<&2, A.Blk>, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +m0: List<&2, Nt.Wd>, +res: Nt.Res) -> Data:
  Hp.Ex(Rm.Got, e => Hp.Ex(Lws.Low, f => Hp.Ex(Sp.Tree, ys => Sp.And({res == Rm.Got.res(e) : Nt.Res}, Sp.And(Rm.Got.is(y, lq, f, False{}, g, ys, a, e), Sp.And(Stays(y, m0, e), Ke.Flat.kept(Lws.Low.flat(f), max, ds, xs, ys)))))))

# Without a sweep
# ---------------

def Body(+y: Rt.Layout, +z: Nat) -> Nt.Ins:
  D.Fun.body(Rt.Fun.tidy(y, z))

def St(+y: Rt.Layout, +m: List<&2, Nt.Wd>, +hp: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng) -> Nt.State:
  Hp.State.of(m, Sp.Regs{hp, Rt.Layout.lim(y), Nt.Wd.adr{b}, Nt.Wd.adr{c}, top, full, end, next}, g)

def small.does(+y: Rt.Layout, +z: Nat, +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +q: Nat, +r: Nat, +n: Nat, +a: Nat, +u: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +res: Nt.Res, +f: Nt.Wd, +hf: {Nt.Mem.get(m, Nt.Flat.at()) == f : Nt.Wd},
  +t8: Sp.Le(8n, A.Flat.end(f)), sm: Small(f, Ft.Words(z)), run: {Sp.Fn.run(q, Nt.Fn.rt{Rt.Rt.gather()}, Ga.Gather.words(r, n, a, u), St(y, m, hp, b, c, top, full, end, next, g), fs) == res : Nt.Res}) ->
  D.Does(Body(y, z), q, Words(r, n, a, u), St(y, m, hp, b, c, top, full, end, next, g), fs, res):
  match sm:
    case Inl{Tuple{+p, w4}}:
      (Nt.Wd.num{1n+p}, (Ao.fetch(St(y, m, hp, b, c, top, full, end, next, g), f, Some{Nt.Wd.adr{4n}}, 4n, Nt.Wd.num{1n+p}, hf, {==}, K.le.trans(5n, 8n, A.Flat.end(f), {==}, t8), w4),
        Inr{(O.some(Bool, Nat.is_eq(1n+p, 0n), False{}, {==}), (Ga.Gather.words(r, n, a, u), ({==}, run)))}))
    case Inr{Tuple{w4, Tuple{+j, Tuple{w0, lt}}}}:
      (Nt.Wd.num{0n}, (Ao.fetch(St(y, m, hp, b, c, top, full, end, next, g), f, Some{Nt.Wd.adr{4n}}, 4n, Nt.Wd.num{0n}, hf, {==}, K.le.trans(5n, 8n, A.Flat.end(f), {==}, t8), w4),
        Inl{({==}, (Nt.Wd.num{j}, (Ao.fetch(St(y, m, hp, b, c, top, full, end, next, g), f, Some{Nt.Wd.adr{0n}}, 0n, Nt.Wd.num{j}, hf, {==}, K.le.trans(1n, 8n, A.Flat.end(f), {==}, t8), w0),
          Inl{((%Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.mul{}, Nt.Wd.num{Nt.Page.words()}, Nt.Wd.num{z}), Some{Nt.Wd.num{Ft.Words(z)}}, Ao.mul(Nt.Page.words(), z, fz)) : {Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.num{j}}, _) == Some{True{}} : Maybe<&2, Bool>}; O.less.yes(j, Ft.Words(z), lt)), (Ga.Gather.words(r, n, a, u), ({==}, run)))})))}))

# With a sweep
# ------------

def Much(+g: Hp.Eng, +k: Nat) -> Data:
  Sp.Le(8n+Nat.double(Nat.double(Nat.mul(Hp.Eng.max(g), Nt.Page.words()))), k)

# the sweep ends in a state in which the roots at r hold the same trees
def Swept(+y: Rt.Layout, +lq: Sp.Lim, +max: Nat, +ds: List<&2, A.Blk>, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +m0: List<&2, Nt.Wd>, +r: Nat, +res: Nt.Res) -> Data:
  Hp.Ex(Nt.State, t => Sp.And({res == Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res}, Got.kept(y, lq, max, ds, g, xs, a, m0, Nt.Res.ret{Nt.Wd.adr{r}, t})))

def old.two(+y: Rt.Layout, +fine: Sp.Layout.fine(y)) -> Sp.Le(2n, Rt.Layout.old(y)):
  K.le.trans(2n, 4n, Rt.Layout.old(y), {==}, K.le.trans(4n, Rt.Layout.start(y), Rt.Layout.old(y), Mj.fine.start(y, fine), K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y))))

def old.more(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +o: Nat, +eo: {2n+o == Rt.Layout.old(y) : Nat}) -> Sp.Le(2n, o):
  %Equal.sym(Nat, 2n+o, Rt.Layout.old(y), eo) : Sp.Le(4n, _)
  K.le.trans(4n, Rt.Layout.start(y), Rt.Layout.old(y), Mj.fine.start(y, fine), K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y)))

def top.of(rg: Sp.Regs) -> {Nt.Wds.get(Sp.Regs.words(rg), Nt.Reg.top()) == Some{Nt.Wd.adr{Rm.Top(rg)}} : Maybe<&2, Nt.Wd>}:
  match rg:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      {==}

def topped.aged(+y: Rt.Layout, rg: Sp.Regs, +cs: List<&2, Sp.Spot>, h: Rm.Topped(y, rg, cs)) -> Hp.Ex(Nat, b => Sp.Spots.aged(cs, Rt.Layout.old(y), Rm.Top(rg), b)):
  match rg h:
    case Sp.Regs{+hp, +lim, +from, +to, +top, _, _, _} Tuple{ag, _}:
      (Sp.Wd.place(from), Wr.old.aged(from, to, cs, Rt.Layout.old(y), top, ag))

def drops.more(+x: Bool, +rest: List<&2, Bool>, +ans: List<&2, Bool>, h: Hp.Ex(List<&2, Bool>, ks => {rest == En.Oks.app(ks, ans) : List<&2, Bool>})) -> Hp.Ex(List<&2, Bool>, ks => {Con{x, rest} == En.Oks.app(ks, ans) : List<&2, Bool>}):
  (+ks, e) = h
  (Con{x, ks}, Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{x, l}, rest, En.Oks.app(ks, ans), e))

def drops.app(oks: List<&2, Bool>, +ans: List<&2, Bool>, h: As.Drops(oks, ans)) -> Hp.Ex(List<&2, Bool>, ks => {oks == En.Oks.app(ks, ans) : List<&2, Bool>}):
  match oks h:
    case Nil{} e:
      (Nil{}, Equal.sym(List<&2, Bool>, ans, Nil{}, e))
    case Con{+x, +rest} Inl{e}:
      (Nil{}, Equal.sym(List<&2, Bool>, ans, Con{x, rest}, e))
    case Con{+x, +rest} Inr{d}:
      drops.more(x, rest, ans, drops.app(rest, ans, d))

# the engine after a sweep
def grown.drops(+g: Hp.Eng, +h: Hp.Eng, +ans: List<&2, Bool>, gr: En.Grown(g, h), d: Hp.Ex(List<&2, Bool>, ks => {Hp.Eng.oks(h) == En.Oks.app(ks, ans) : List<&2, Bool>})) -> En.Grown(g, Hp.Eng{Hp.Eng.pages(h), Hp.Eng.max(h), ans}):
  (a, (b, (c, (+ks, e)))) = gr
  (+js, f) = d
  (a, (b, (c, (En.Oks.app(ks, js), Equal.trans(List<&2, Bool>, Hp.Eng.oks(g), En.Oks.app(ks, Hp.Eng.oks(h)), En.Oks.app(En.Oks.app(ks, js), ans), e,
    (%Equal.sym(List<&2, Bool>, Hp.Eng.oks(h), En.Oks.app(js, ans), f) : {En.Oks.app(ks, _) == En.Oks.app(En.Oks.app(ks, js), ans) : List<&2, Bool>};
      Equal.sym(List<&2, Bool>, En.Oks.app(En.Oks.app(ks, js), ans), En.Oks.app(ks, En.Oks.app(js, ans)), K.app.assoc(Bool, ks, js, ans))))))))

def grown.swept(+g: Hp.Eng, +h: Hp.Eng, +ans: List<&2, Bool>, gr: En.Grown(g, h), d: As.Drops(Hp.Eng.oks(h), ans)) -> En.Grown(g, Hp.Eng{Hp.Eng.pages(h), Hp.Eng.max(h), ans}):
  grown.drops(g, h, ans, gr, drops.app(Hp.Eng.oks(h), ans, d))

def engine.swept(+h: Hp.Eng, +ans: List<&2, Bool>, ok: En.Engine(h)) -> En.Engine(Hp.Eng{Hp.Eng.pages(h), Hp.Eng.max(h), ans}):
  +g = {Hp.Eng{Hp.Eng.pages(h), Hp.Eng.max(h), ans} : Hp.Eng}
  En.engine.of(g, En.engine.named(Hp.Eng.pages(h), Hp.Eng.max(h), Hp.Eng.pages(g), Hp.Eng.max(g), {==}, {==}, En.engine.split(h, ok)))

# the state t is one of the heap
def Parts(+o: Nat, +m: List<&2, Nt.Wd>, +rg: Sp.Regs, +h: Hp.Eng, +t: Nt.State) -> Data:
  Hp.Ex(List<&2, Nt.Wd>, n => Hp.Ex(List<&2, Bool>, ans => Sp.And({t == Hp.State.of(n, rg, Hp.Eng{Hp.Eng.pages(h), Hp.Eng.max(h), ans}) : Nt.State}, Sp.And(Ah.Low(o, m, n), As.Drops(Hp.Eng.oks(h), ans)))))

def parts.of(+o: Nat, +hi: Nat, +m: List<&2, Nt.Wd>, +rg: Sp.Regs, +h: Hp.Eng, t: Nt.State, mv: Ah.Shift(o, hi, Hp.State.of(m, rg, h), t)) -> Parts(o, m, rg, h, t):
  match t mv:
    case Nt.State{+n, +hs, +p, +x, +ans} Tuple{Tuple{on, _}, Tuple{e1, Tuple{e2, Tuple{e3, d}}}}:
      (n, (ans, ((%Equal.sym(List<&2, Nt.Wd>, hs, Sp.Regs.words(rg), e1) : {Nt.State{n, _, p, x, ans} == Hp.State.of(n, rg, Hp.Eng{Hp.Eng.pages(h), Hp.Eng.max(h), ans}) : Nt.State};
        %Equal.sym(Nat, p, Hp.Eng.pages(h), e2) : {Nt.State{n, Sp.Regs.words(rg), _, x, ans} == Hp.State.of(n, rg, Hp.Eng{Hp.Eng.pages(h), Hp.Eng.max(h), ans}) : Nt.State};
        %Equal.sym(Nat, x, Hp.Eng.max(h), e3) : {Nt.State{n, Sp.Regs.words(rg), Hp.Eng.pages(h), _, ans} == Hp.State.of(n, rg, Hp.Eng{Hp.Eng.pages(h), Hp.Eng.max(h), ans}) : Nt.State};
        {==} : {Nt.State{n, hs, p, x, ans} == Hp.State.of(n, rg, Hp.Eng{Hp.Eng.pages(h), Hp.Eng.max(h), ans}) : Nt.State}), (on, d))))

# the bottom frame stays
def frame.low(+m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, h: Ah.Low(2n, m, n)) -> Gw.Stay(2n, m, n, Rt.Bottom.frame()):
  (a, (b, _)) = h
  (b, (a, Unit{}))

def frame.stay(o: Nat, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, two: Sp.Le(2n, o), h: Ah.Low(o, m, n)) -> Gw.Stay(2n, m, n, Rt.Bottom.frame()):
  match o two h:
    case 0n t0 _:
      K.ff(Gw.Stay(2n, m, n, Rt.Bottom.frame()), t0)
    case 1n+0n t0 _:
      K.ff(Gw.Stay(2n, m, n, Rt.Bottom.frame()), t0)
    case 1n+(1n+(+p)) _ +l0:
      +l = {Ah.low.drop(p, 2n, m, n, (%L.ring([p], L.P{L.C{2n}, L.V{0n}}, L.P{L.V{0n}, L.C{2n}}, {==}, {==}) : Ah.Low(_, m, n); l0)) : Ah.Low(2n, m, n)}
      frame.low(m, n, l)

# what the collection before the sweep gives
def Full(+y: Rt.Layout, +lq: Sp.Lim, +m0: List<&2, Nt.Wd>, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +r: Nat, +m: List<&2, Nt.Wd>, +rg: Sp.Regs, +h: Hp.Eng, +cs: List<&2, Sp.Spot>) -> Data:
  Rm.Got.is(y, lq, All(y, m0), True{}, g, xs, a, Rm.Got.goes{r, m, rg, h, cs})

# the arrays es after the sweep, and the k words of the old space
def Clean(+y: Rt.Layout, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +max: Nat, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +k: Nat, +top: Nat) -> Data:
  Gw.Swept(ds, es, Nt.Mem.get(n, Nt.Flat.at()), max, m, n, k, Rt.Layout.old(y), top)

def clean.flat(-y: Rt.Layout, -ds: List<&2, A.Blk>, -es: List<&2, A.Blk>, -max: Nat, -m: List<&2, Nt.Wd>, -n: List<&2, Nt.Wd>, -k: Nat, -top: Nat, h: Clean(y, ds, es, max, m, n, k, top)) -> A.Flat.is(Nt.Mem.get(n, Nt.Flat.at()), es, max):
  (_, (_, (_, flat))) = h
  flat

def low.less(+q: Nat, +o: Nat, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +le: Sp.Le(q, o), h: Ah.Low(o, m, n)) -> Ah.Low(q, m, n):
  Ah.low.drop(Nat.sub(o, q), q, m, n, (%Equal.sym(Nat, Nat.add(Nat.sub(o, q), q), o, Equal.trans(Nat, Nat.add(Nat.sub(o, q), q), Nat.add(q, Nat.sub(o, q)), o, K.add.comm(Nat.sub(o, q), q), K.le.sub(q, o, le))) : Ah.Low(_, m, n); h))

def swept.goes(+y: Rt.Layout, +lq: Sp.Lim, +m0: List<&2, Nt.Wd>, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +r: Nat, +m: List<&2, Nt.Wd>, +rg: Sp.Regs, +h: Hp.Eng, +cs: List<&2, Sp.Spot>, got: Full(y, lq, m0, g, xs, a, r, m, rg, h, cs),
  +n: List<&2, Nt.Wd>, +ans: List<&2, Bool>, +es: List<&2, A.Blk>, +dr: As.Drops(Hp.Eng.oks(h), ans), +k: Nat, +cl: Clean(y, ds, es, Hp.Eng.max(g), m, n, k, Rm.Top(rg)), +two: Sp.Le(2n, Rt.Layout.start(y)), +st: Ah.Low(Nat.sub(Rt.Layout.start(y), 2n), m, n), b: Gw.Became(xs, n, cs, ds, es, Sp.At.list{r})) ->
  Got.kept(y, lq, Hp.Eng.max(g), ds, g, xs, a, m0, Nt.Res.ret{Nt.Wd.adr{r}, Hp.State.of(n, rg, Hp.Eng{Hp.Eng.pages(h), Hp.Eng.max(h), ans})}):
  (((l0, lr), wd), (fit, (pg, (ok, (gr, (_, (room, (lims, (le, (topped, (te, _))))))))))) = got
  (+ys, (hy, +sm)) = b
  +e = {Equal.sym(Nat, Sp.Tree.count(ys), Sp.Tree.count(xs), Gw.sims.count(xs, ys, ds, es, sm)) : {Sp.Tree.count(xs) == Sp.Tree.count(ys) : Nat}}
  (Rm.Got.goes{r, n, rg, Hp.Eng{Hp.Eng.pages(h), Hp.Eng.max(h), ans}, cs}, (All(y, n), (ys, ({==},
    ((((all.refl(y, n, two), lr), wd), (fit, (pg, (engine.swept(h, ans, ok), (grown.swept(g, h, ans, gr, dr), (hy, (room, (lims, ((%e : Sp.Le(Nat.add(_, r), Sp.Regs.end(rg)); le), (topped, (te, Unit{}))))))))))),
      (Ah.low.trans(Nat.sub(Rt.Layout.start(y), 2n), m0, m, n, stays(y, m0, m, l0), st), (es, (clean.flat(y, ds, es, Hp.Eng.max(g), m, n, k, Rm.Top(rg), cl), sm))))))))

def got.tree(+y: Rt.Layout, +lq: Sp.Lim, +m0: List<&2, Nt.Wd>, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +r: Nat, +m: List<&2, Nt.Wd>, +rg: Sp.Regs, +h: Hp.Eng, +cs: List<&2, Sp.Spot>, got: Full(y, lq, m0, g, xs, a, r, m, rg, h, cs),
  +n: List<&2, Nt.Wd>, +es: List<&2, A.Blk>, +k: Nat, +cl: Clean(y, ds, es, Hp.Eng.max(g), m, n, k, Rm.Top(rg)), ag: Hp.Ex(Nat, b => Sp.Spots.aged(cs, Rt.Layout.old(y), Rm.Top(rg), b))) -> Gw.Became(xs, n, cs, ds, es, Sp.At.list{r}):
  (_, (_, (_, (_, (_, (hx, (_, (_, (_, (_, (_, (_, (_, (_, (lo, (hi, _)))))))))))))))) = got
  (+b, ag0) = ag
  Gw.tree.same(xs, m, n, cs, ds, es, Nt.Mem.get(n, Nt.Flat.at()), Hp.Eng.max(g), k, Rt.Layout.old(y), Rm.Top(rg), cl, Gw.within.aged(cs, Rt.Layout.old(y), Rm.Top(rg), b, Rm.Top(rg), K.le.refl(Rm.Top(rg)), ag0), Nt.Wd.none{}, Sp.At.list{r}, hx, (lo, hi))

def swept.end(+y: Rt.Layout, +lq: Sp.Lim, +m0: List<&2, Nt.Wd>, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +r: Nat, +m: List<&2, Nt.Wd>, +rg: Sp.Regs, +h: Hp.Eng, +cs: List<&2, Sp.Spot>, +got: Full(y, lq, m0, g, xs, a, r, m, rg, h, cs),
  +ag: Hp.Ex(Nat, b => Sp.Spots.aged(cs, Rt.Layout.old(y), Rm.Top(rg), b)), +o: Nat, +two: Sp.Le(2n, o), +sl: Sp.Le(2n, Rt.Layout.start(y)), +nu: Sp.Le(Nat.sub(Rt.Layout.start(y), 2n), o), +mo: Sp.Le(Hp.Eng.max(g), U32.to_nat(Sp.Pages.most())), +k: Nat, +ek: {Nat.add(k, Rt.Layout.old(y)) == Rm.Top(rg) : Nat}, +res: Nt.Res, +t: Nt.State, +es: List<&2, A.Blk>, +run: {res == Nt.Res.ret{Nt.Wd.num{0n}, t} : Nt.Res},
  +flat: A.Flat.is(Nt.State.flat(t), es, Hp.Eng.max(g)), +sv: He.Sames(ds, es, Hp.Mem.words(k, m, Rt.Layout.old(y)), Hp.Mem.words(k, Sp.State.mem(t), Rt.Layout.old(y))), ps: Parts(o, m, rg, h, t)) -> Swept(y, lq, Hp.Eng.max(g), ds, g, xs, a, m0, r, res):
  (+n, (+ans, (+et, (+low, dr0)))) = ps
  +dr = {dr0 : As.Drops(Hp.Eng.oks(h), ans)}
  +u = Hp.State.of(n, rg, Hp.Eng{Hp.Eng.pages(h), Hp.Eng.max(h), ans})
  +cl = {((ek, (%et : He.Sames(ds, es, Hp.Mem.words(k, m, Rt.Layout.old(y)), Hp.Mem.words(k, Sp.State.mem(_), Rt.Layout.old(y))); sv)), (frame.stay(o, m, n, two, low), (mo, (%et : A.Flat.is(Nt.State.flat(_), es, Hp.Eng.max(g)); flat)))) : Clean(y, ds, es, Hp.Eng.max(g), m, n, k, Rm.Top(rg))}
  (u, ((%et : {res == Nt.Res.ret{Nt.Wd.num{0n}, _} : Nt.Res}; run), swept.goes(y, lq, m0, g, xs, a, ds, r, m, rg, h, cs, got, n, ans, es, dr, k, cl, sl, low.less(Nat.sub(Rt.Layout.start(y), 2n), o, m, n, nu, low), got.tree(y, lq, m0, g, xs, a, ds, r, m, rg, h, cs, got, n, es, k, cl, ag))))

def swept.of(+y: Rt.Layout, +lq: Sp.Lim, +m0: List<&2, Nt.Wd>, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +r: Nat, +m: List<&2, Nt.Wd>, +rg: Sp.Regs, +h: Hp.Eng, +cs: List<&2, Sp.Spot>, +got: Full(y, lq, m0, g, xs, a, r, m, rg, h, cs),
  +ag: Hp.Ex(Nat, b => Sp.Spots.aged(cs, Rt.Layout.old(y), Rm.Top(rg), b)), +o: Nat, +eo: {2n+o == Rt.Layout.old(y) : Nat}, +two: Sp.Le(2n, o), +sl: Sp.Le(2n, Rt.Layout.start(y)), +nu: Sp.Le(Nat.sub(Rt.Layout.start(y), 2n), o), +mo: Sp.Le(Hp.Eng.max(g), U32.to_nat(Sp.Pages.most())), +k: Nat, +ek: {Nat.add(k, Rt.Layout.old(y)) == Rm.Top(rg) : Nat}, +res: Nt.Res,
  td: Sw.Tidied(ds, Hp.Mem.words(k, m, Rt.Layout.old(y)), o, Rm.Top(rg), Hp.Eng.max(g), Hp.State.of(m, rg, h), res)) -> Swept(y, lq, Hp.Eng.max(g), ds, g, xs, a, m0, r, res):
  (+t, (+es, (+ns, (run, (mv, (flat, (+en, sv0))))))) = td
  +old = Rt.Layout.old(y)
  +vs = Hp.Mem.words(k, m, old)
  +e1 = {(%eo : {Hp.Mem.words(M.len(vs), Sp.State.mem(t), _) == ns : List<&2, Nt.Wd>}; en) : {Hp.Mem.words(M.len(vs), Sp.State.mem(t), old) == ns : List<&2, Nt.Wd>}}
  +e2 = {(%Li.len.words(k, m, old) : {Hp.Mem.words(_, Sp.State.mem(t), old) == ns : List<&2, Nt.Wd>}; e1) : {Hp.Mem.words(k, Sp.State.mem(t), old) == ns : List<&2, Nt.Wd>}}
  swept.end(y, lq, m0, g, xs, a, ds, r, m, rg, h, cs, got, ag, o, two, sl, nu, mo, k, ek, res, t, es, run, flat, (%Equal.sym(List<&2, Nt.Wd>, Hp.Mem.words(k, Sp.State.mem(t), old), ns, e2) : He.Sames(ds, es, vs, _); sv0), parts.of(o, Rm.Top(rg), m, rg, h, t, mv))

# The steps of a sweep
# --------------------

def double.le(n: Nat) -> Sp.Le(n, Nat.double(n)):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      K.le.succ(p, Nat.double(p), double.le(p))

def twice.next(+p: Nat, h: Sp.Le(Nat.add(p, p), Nat.double(p))) -> Sp.Le(Nat.add(p, 1n+p), 1n+Nat.double(p)):
  L.lin([p, Nat.double(p)], L.P{L.V{0n}, L.P{L.C{1n}, L.V{0n}}}, L.P{L.C{1n}, L.V{1n}}, [L.F{L.P{L.V{0n}, L.V{0n}}, L.V{1n}}], (h, Unit{}), {==})

def twice.le(n: Nat) -> Sp.Le(Nat.add(n, n), Nat.double(n)):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      twice.next(p, twice.le(p))

def fuel.le(+x: Nat, +p: Nat, +k: Nat, +much: Sp.Le(8n+Nat.double(Nat.double(p)), k), +le: Sp.Le(x, p)) -> Sp.Le(Nat.add(x, 1n+Nat.add(p, Nat.add(p, 8n))), 2n+k):
  L.lin([x, p, Nat.double(p), Nat.double(Nat.double(p)), k], L.P{L.V{0n}, L.P{L.C{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.C{8n}}}}}, L.P{L.C{2n}, L.V{4n}}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.V{1n}, L.V{1n}}, L.V{2n}}, L.F{L.P{L.V{1n}, L.V{1n}}, L.V{2n}}, L.F{L.P{L.V{2n}, L.V{2n}}, L.V{3n}}, L.F{L.P{L.C{8n}, L.V{3n}}, L.V{4n}}], (le, (twice.le(p), (twice.le(p), (twice.le(Nat.double(p)), (much, Unit{}))))), {==})

def engine.most(h: Hp.Eng, ok: En.Engine(h)) -> Sp.Le(Hp.Eng.max(h), U32.to_nat(Sp.Pages.most())):
  L.snd(Sp.Le(Hp.Eng.pages(h), Hp.Eng.max(h)), Sp.Le(Hp.Eng.max(h), U32.to_nat(Sp.Pages.most())), En.engine.split(h, ok))

# the sweep, after the collection
def start.old(+y: Rt.Layout, +two: Sp.Le(2n, Rt.Layout.start(y))) -> Sp.Le(Nat.sub(Rt.Layout.start(y), 2n), Nat.sub(Rt.Layout.old(y), 2n)):
  +st = Rt.Layout.start(y)
  +old = Rt.Layout.old(y)
  +le = K.le.add(st, Rt.Layout.nursery(y))
  +e = {K.le.sub(2n, st, two) : {2n+Nat.sub(st, 2n) == st : Nat}}
  +f = {K.le.sub(2n, old, K.le.trans(2n, st, old, two, le)) : {2n+Nat.sub(old, 2n) == old : Nat}}
  +g = {(%Equal.sym(Nat, 2n+Nat.sub(st, 2n), st, e) : Sp.Le(_, 2n+Nat.sub(old, 2n)); %Equal.sym(Nat, 2n+Nat.sub(old, 2n), old, f) : Sp.Le(st, _); le) : Sp.Le(2n+Nat.sub(st, 2n), 2n+Nat.sub(old, 2n))}
  g

def swept.run(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +z: Nat, +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +fs: List<&2, Nt.Fun>, +found: Sw.Sweep.found(y, z, fs), +lq: Sp.Lim, +m0: List<&2, Nt.Wd>, +fl: Nt.Wd, +hf: {Nt.Mem.get(m0, Nt.Flat.at()) == fl : Nt.Wd}, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +k: Nat, +much: Much(g, k),
  +flat: A.Flat.is(fl, ds, Hp.Eng.max(g)), +valid: Ke.Valid(xs, ds), +w0: A.Is(Nt.Flat.ws(fl), 0n, Nt.Wd.num{A.Dir.end(ds)}), +r: Nat, +m: List<&2, Nt.Wd>, +rg: Sp.Regs, +h: Hp.Eng, +cs: List<&2, Sp.Spot>, +got: Full(y, lq, m0, g, xs, a, r, m, rg, h, cs)) ->
  Swept(y, lq, Hp.Eng.max(g), ds, g, xs, a, m0, r, Sw.Sweep.run(3n+k, Hp.State.of(m, rg, h), fs)):
  (((+l0, _), _), (_, (+pg, (+ok, (+gr, (_, (_, (_, (_, (+topped, (+te, (+zs, (+hz, (+ez, (_, (_, parts)))))))))))))))) = got
  +old = Rt.Layout.old(y)
  +w = low.two(y, m0, m, l0)
  +fm = Equal.trans(Nt.Wd, Nt.Mem.get(m, Nt.Flat.at()), Nt.Mem.get(m0, Nt.Flat.at()), fl, low.word(y, m0, m, l0), hf)
  +n = Sp.Tree.count(zs)
  +vs = Hp.Mem.words(n, m, old)
  +s = Hp.State.of(m, rg, h)
  +pw = Nt.Page.words()
  +max = Hp.Eng.max(g)
  +em = Re.max.later(g, h, gr)
  +mo = engine.most(h, ok)
  +el = Re.engine.le(h, ok)
  +len = Li.len.words(n, m, old)
  +tp = {(%pg : Sp.Le(Rm.Top(rg), _); te) : Sp.Le(Rm.Top(rg), Nat.mul(Hp.Eng.pages(h), pw))}
  +tm = {(%em : Sp.Le(Rm.Top(rg), Nat.mul(_, pw)); K.le.trans(Rm.Top(rg), Nat.mul(Hp.Eng.pages(h), pw), Nat.mul(Hp.Eng.max(h), pw), tp, L.le.mul(Hp.Eng.pages(h), Hp.Eng.max(h), pw, el))) : Sp.Le(Rm.Top(rg), Nat.mul(max, pw))}
  +nm = {K.le.trans(n, Rm.Top(rg), Nat.mul(max, pw), (%ez : Sp.Le(n, _); K.le.add(n, old)), tm) : Sp.Le(n, Nat.mul(max, pw))}
  +ln = {(%Equal.sym(Nat, M.len(vs), n, len) : Sp.Le(_, Nat.mul(max, pw)); nm) : Sp.Le(M.len(vs), Nat.mul(max, pw))}
  +e2 = {(%Equal.sym(Nat, M.len(vs), n, len) : {Nat.add(_, old) == Rm.Top(rg) : Nat}; ez) : {Nat.add(M.len(vs), old) == Rm.Top(rg) : Nat}}
  +wv = {(%Equal.sym(Nat, M.len(vs), n, len) : {Hp.Mem.words(_, m, old) == vs : List<&2, Nt.Wd>}; {==}) : {Hp.Mem.words(M.len(vs), m, old) == vs : List<&2, Nt.Wd>}}
  +tw = {old.two(y, fine) : Sp.Le(2n, old)}
  +o = Nat.sub(old, 2n)
  +eo = {K.le.sub(2n, old, tw) : {2n+o == old : Nat}}
  +wo = {(%Equal.sym(Nat, 2n+o, old, eo) : {Hp.Mem.words(M.len(vs), m, _) == vs : List<&2, Nt.Wd>}; wv) : {Hp.Mem.words(M.len(vs), m, 2n+o) == vs : List<&2, Nt.Wd>}}
  +eq = {(%Equal.sym(Nat, 2n+o, old, eo) : {Nat.add(M.len(vs), _) == Rm.Top(rg) : Nat}; e2) : {Nat.add(M.len(vs), 2n+o) == Rm.Top(rg) : Nat}}
  +mx = {(%em : Sp.Le(_, U32.to_nat(Sp.Pages.most())); mo) : Sp.Le(max, U32.to_nat(Sp.Pages.most()))}
  swept.of(y, lq, m0, g, xs, a, ds, r, m, rg, h, cs, got, topped.aged(y, rg, cs, topped), o, eo, old.more(y, fine, o, eo), w, start.old(y, w), mx, n, ez, Sw.Sweep.run(3n+k, s, fs),
    Sw.sweep.run(y, z, 2n+k, o, Rm.Top(rg), Hp.Eng.pages(h), max, ds, vs, s, Nt.Flat.ws(fl), Nt.Flat.pages(fl), fs, found,
      ((Equal.trans(Nt.Wd, Nt.Mem.get(m, Nt.Flat.at()), fl, Nt.Wd.flat{Nt.Flat.ws(fl), Nt.Flat.pages(fl)}, fm, real(fl, A.Dir.end(ds), K.le.trans(1n, 8n, A.Dir.end(ds), {==}, Am.end.low(ds)), w0)),
        (w0, ((wo, (eq, ({==}, (em, (%Equal.sym(Nt.Wd, Nt.Mem.get(m, Nt.Flat.at()), fl, fm) : A.Flat.is(_, ds, max); flat))))), Gw.old.fine(zs, xs, ds, valid, m, cs, old, parts, hz)))),
        ((mx, (K.le.trans(Hp.Eng.pages(h), Hp.Eng.max(h), U32.to_nat(Sp.Pages.most()), el, mo), (tp, (top.of(rg), eo)))), (fz, fuel.le(M.len(vs), Nat.mul(max, pw), k, much, ln))))))

# All of it
# ---------

# the body of Rt.tidy ends as Got.kept says
def Bodied(+m0: List<&2, Nt.Wd>, +y: Rt.Layout, +z: Nat, +q: Nat, +lq: Sp.Lim, +max: Nat, +ds: List<&2, A.Blk>, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +r: Nat, +n: Nat, +u: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Nt.Res, res => Sp.And(D.Does(Body(y, z), q, Words(r, n, a, u), s, fs, res), Got.kept(y, lq, max, ds, g, xs, a, m0, res)))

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

def big.zero(+f: Nt.Wd, +z: Nat, +ds: List<&2, A.Blk>, big: Big(f, z, ds)) -> A.Is(Nt.Flat.ws(f), 0n, Nt.Wd.num{A.Dir.end(ds)}):
  (_, (w0, _)) = big
  w0

def local.at(u: Nt.State, +i: Nat, +ls: List<&2, Nt.Wd>) -> {Nt.State.exp(u, Rt.L(i), ls) == Nt.Wds.get(ls, i) : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      {==}

def big.swept(+y: Rt.Layout, +z: Nat, +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +q: Nat, +r: Nat, +n: Nat, +a: Nat, +u: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +f: Nt.Wd, +hf: {Nt.Mem.get(m, Nt.Flat.at()) == f : Nt.Wd},
  +t8: Sp.Le(8n, A.Flat.end(f)), +ds: List<&2, A.Blk>, +big: Big(f, Ft.Words(z), ds), +lq: Sp.Lim, +xs: Sp.Tree, +r2: Nat, +m2: List<&2, Nt.Wd>, +rg: Sp.Regs, +h: Hp.Eng, +run: {Sp.Fn.run(q, Nt.Fn.rt{Rt.Rt.gather()}, Ga.Gather.words(r, n, a, 0n), St(y, m, hp, Rt.Layout.old(y), Rt.Layout.old(y), top, full, end, next, g), fs) == Nt.Res.ret{Nt.Wd.adr{r2}, Hp.State.of(m2, rg, h)} : Nt.Res},
  sw: Swept(y, lq, Hp.Eng.max(g), ds, g, xs, a, m, r2, Sw.Sweep.run(q, Hp.State.of(m2, rg, h), fs))) -> Bodied(m, y, z, q, lq, Hp.Eng.max(g), ds, g, xs, a, r, n, u, St(y, m, hp, b, c, top, full, end, next, g), fs):
  (+v, (+sr, got)) = sw
  (Nt.Res.ret{Nt.Wd.adr{r2}, v}, (big.does(y, z, fz, q, r, n, a, u, m, hp, b, c, top, full, end, next, g, fs, Nt.Res.ret{Nt.Wd.adr{r2}, v}, f, hf, t8, ds, big, Nt.Wd.adr{r2}, Hp.State.of(m2, rg, h), run,
    Inr{({==}, ([], (Nt.Wd.num{0n}, (v, ({==}, (sr, (Nt.Wd.adr{r2}, (local.at(v, 6n, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}, Nt.Wd.adr{u}, Nt.Wd.num{0n}, Nt.Wd.num{A.Dir.end(ds)}, Nt.Wd.adr{r2}, Nt.Wd.num{0n}]), {==}))))))))}), got))

def big.of(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +z: Nat, +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +k: Nat, +r: Nat, +n: Nat, +a: Nat, +u: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: Sw.Sweep.found(y, z, fs), +f: Nt.Wd, +hf: {Nt.Mem.get(m, Nt.Flat.at()) == f : Nt.Wd},
  +much: Much(g, k), +ds: List<&2, A.Blk>, +flat: A.Flat.is(f, ds, Hp.Eng.max(g)), +w0: A.Is(Nt.Flat.ws(f), 0n, Nt.Wd.num{A.Dir.end(ds)}), +big: Big(f, Ft.Words(z), ds), +lq: Sp.Lim, +xs: Sp.Tree, +valid: Ke.Valid(xs, ds), e: Rm.Got,
  +run: {Sp.Fn.run(3n+k, Nt.Fn.rt{Rt.Rt.gather()}, Ga.Gather.words(r, n, a, 0n), St(y, m, hp, Rt.Layout.old(y), Rt.Layout.old(y), top, full, end, next, g), fs) == Rm.Got.res(e) : Nt.Res}, +got: Rm.Got.is(y, lq, All(y, m), True{}, g, xs, a, e)) ->
  Bodied(m, y, z, 3n+k, lq, Hp.Eng.max(g), ds, g, xs, a, r, n, u, St(y, m, hp, b, c, top, full, end, next, g), fs):
  match e run got:
    case Rm.Got.goes{+r2, +m2, +rg, +h, +cs} +run2 +got2:
      big.swept(y, z, fz, 3n+k, r, n, a, u, m, hp, b, c, top, full, end, next, g, fs, f, hf, flat.eight(f, ds, Hp.Eng.max(g), flat), ds, big, lq, xs, r2, m2, rg, h, run2, swept.run(y, fine, z, fz, fs, found, lq, m, f, hf, g, xs, a, ds, k, much, flat, valid, w0, r2, m2, rg, h, cs, got2))
    case Rm.Got.full{+m2, +rg, +h} +run2 +got2:
      +t = Hp.State.of(m2, rg, h)
      +res = {Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}
      (res, (big.does(y, z, fz, 3n+k, r, n, a, u, m, hp, b, c, top, full, end, next, g, fs, res, f, hf, flat.eight(f, ds, Hp.Eng.max(g), flat), ds, big, Nt.Wd.none{}, t, run2, Inl{({==}, (Nt.Wd.none{}, ({==}, {==})))}),
        (Rm.Got.full{m2, rg, h}, (All(y, m), (xs, ({==}, (got2, (Unit{}, (ds, ((%Equal.sym(Nt.Wd, Nt.Mem.get(m, Nt.Flat.at()), f, hf) : A.Flat.is(_, ds, Hp.Eng.max(g)); flat), Gw.sims.refl(xs, ds, valid)))))))))))

def bodied(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +z: Nat, +fz: {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}, +k: Nat, +r: Nat, +a: Nat, +u: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: Sw.Sweep.found(y, z, fs), +f: Nt.Wd, +hf: {Nt.Mem.get(m, Nt.Flat.at()) == f : Nt.Wd},
  +much: Much(g, k), +ds: List<&2, A.Blk>, +flat: A.Flat.is(f, ds, Hp.Eng.max(g)), +lq: Sp.Lim, +xs: Sp.Tree, +valid: Ke.Valid(xs, ds), one: Ga.Gathered(y, lq, All(y, m), False{}, 3n+k, r, Sp.Tree.count(xs), a, u, m, Sp.Regs{hp, Rt.Layout.lim(y), Nt.Wd.adr{b}, Nt.Wd.adr{c}, top, full, end, next}, g, xs, fs),
  all: Ga.Gathered(y, lq, All(y, m), True{}, 3n+k, r, Sp.Tree.count(xs), a, 0n, m, Sp.Regs{hp, Rt.Layout.lim(y), Nt.Wd.adr{Rt.Layout.old(y)}, Nt.Wd.adr{Rt.Layout.old(y)}, top, full, end, next}, g, xs, fs), o: Sp.Alt(Small(f, Ft.Words(z)), Big(f, Ft.Words(z), ds))) ->
  Bodied(m, y, z, 3n+k, lq, Hp.Eng.max(g), ds, g, xs, a, r, Sp.Tree.count(xs), u, St(y, m, hp, b, c, top, full, end, next, g), fs):
  match one all o:
    case Tuple{+e, Tuple{+run, +got}} _ Inl{sm}:
      +res = Rm.Got.res(e)
      (res, (small.does(y, z, fz, 3n+k, r, Sp.Tree.count(xs), a, u, m, hp, b, c, top, full, end, next, g, fs, res, f, hf, flat.eight(f, ds, Hp.Eng.max(g), flat), sm, run), (e, (All(y, m), (xs, ({==}, (got, (stays.of(y, lq, False{}, g, xs, a, m, e, got), (ds, ((%Equal.sym(Nt.Wd, Nt.Mem.get(m, Nt.Flat.at()), f, hf) : A.Flat.is(_, ds, Hp.Eng.max(g)); flat), Gw.sims.refl(xs, ds, valid)))))))))))
    case _ Tuple{+e, Tuple{+run, got}} Inr{big}:
      +bg = {big : Big(f, Ft.Words(z), ds)}
      big.of(y, fine, z, fz, k, r, Sp.Tree.count(xs), a, u, m, hp, b, c, top, full, end, next, g, fs, found, f, hf, much, ds, flat, big.zero(f, Ft.Words(z), ds, bg), bg, lq, xs, valid, e, run, got)

# how Rt.tidy ends
def Tidied(+y: Rt.Layout, +k: Nat, +lq: Sp.Lim, +ds: List<&2, A.Blk>, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +r: Nat, +u: Nat, +m: List<&2, Nt.Wd>, +rg: Sp.Regs, +fs: List<&2, Nt.Fun>) -> Data:
  Got.kept(y, lq, Hp.Eng.max(g), ds, g, xs, a, m, Tidy(k, r, Sp.Tree.count(xs), a, u, Hp.State.of(m, rg, g), fs))

def tidied.of(+y: Rt.Layout, +z: Nat, +q: Nat, +lq: Sp.Lim, +ds: List<&2, A.Blk>, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +r: Nat, +u: Nat, +m: List<&2, Nt.Wd>, +rg: Sp.Regs, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy()}) == Some{Rt.Fun.tidy(y, z)} : Maybe<&2, Nt.Fun>},
  h: Bodied(m, y, z, q, lq, Hp.Eng.max(g), ds, g, xs, a, r, Sp.Tree.count(xs), u, Hp.State.of(m, rg, g), fs)) -> Tidied(y, 1n+q, lq, ds, g, xs, a, r, u, m, rg, fs):
  (+res, (does, got)) = h
  %Equal.sym(Nt.Res, Tidy(1n+q, r, Sp.Tree.count(xs), a, u, Hp.State.of(m, rg, g), fs), res, D.fun.run(Rt.Fun.tidy(y, z), q, Words(r, Sp.Tree.count(xs), a, u), Hp.State.of(m, rg, g), fs, res, found, {==}, does)) : Got.kept(y, lq, Hp.Eng.max(g), ds, g, xs, a, m, _)
  got

def enough.much(+g: Hp.Eng, +k: Nat, +much: Much(g, k)) -> Rm.Enough(g, k):
  +p = Nat.mul(Hp.Eng.max(g), Nt.Page.words())
  +d = Nat.double(p)
  K.le.trans(4n+p, 8n+Nat.double(d), k, K.le.trans(p, d, 4n+Nat.double(d), double.le(p), K.le.trans(d, Nat.double(d), 4n+Nat.double(d), double.le(d), L.le.up(4n, Nat.double(d)))), much)

def sweep.found(+y: Rt.Layout, +z: Nat, +fs: List<&2, Nt.Fun>, +linked: Cr.Core(y, fs), +in: Sp.Funs.in(Cr.Core.funs(y, z), fs)) -> Sw.Sweep.found(y, z, fs):
  (Cr.tidy.sweep.of(y, z, fs, in), ((Cr.tidy.heal(y, fs, linked), (Cr.array.copy(y, fs, linked), ((Cr.array.room(y, fs, linked), (Cr.array.find.gap(y, fs, linked), (Cr.tidy.next(y, fs, linked), Cr.high(y, fs, linked)))), ((Cr.array.all(y, fs, linked), ((Cr.array.find(y, fs, linked), Cr.array.old(y, fs, linked)), Cr.array.move(y, fs, linked))), (Cr.array.put(y, fs, linked), (Cr.array.seal(y, fs, linked), Cr.array.take(y, fs, linked))))))), (Cr.high(y, fs, linked), (Cr.tidy.clear(y, fs, linked), (Cr.tidy.scan(y, fs, linked), (Cr.tidy.walk.of(y, z, fs, in), (Cr.tidy.next(y, fs, linked), Cr.tidy.live(y, fs, linked))))))))

# the arguments are those of Ga.gather.run; the memory f has the arrays ds
def tidy.go(+k: Nat, +y: Rt.Layout, +lq: Sp.Lim, +f: Nt.Wd, +ds: List<&2, A.Blk>, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +good: Mj.Good(y, lq, fs, xs, a), +r: Nat, +u: Nat, +m: List<&2, Nt.Wd>, +b: Nat, +c: Nat, +hp: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>,
  +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g), +much: Much(g, k), +fn: Sp.Spots.fit(new, Rt.Layout.start(y), hp), +fo: Sp.Spots.aged(old, Rt.Layout.old(y), r, b), +ho: Sp.Le(hp, Rt.Layout.old(y)),
  +ee: Sp.Le(Ga.Gather.arg(y, hp, Sp.Tree.count(xs), r), end), +bd: Re.Bound(y, lq, g, full), +rt: Ga.Rooted(y, lq, Nat.sub(hp, Rt.Layout.start(y)), r, full, end), +hx: Sp.Holds.list(xs, m, new, old, r), +wf: {Nt.Mem.get(m, Nt.Flat.at()) == f : Nt.Wd}, +flat: A.Flat.is(f, ds, Hp.Eng.max(g)), +valid: Ke.Valid(xs, ds), +uf: Sp.Le(u, full), h: Hp.Ex(Nat, z => Cr.Sized(y, fs, z))) ->
  Tidied(y, 4n+k, lq, ds, g, xs, a, r, u, m, Sp.Regs{hp, Rt.Layout.lim(y), Nt.Wd.adr{b}, Nt.Wd.adr{c}, Nat.add(Sp.Tree.count(xs), r), full, end, next}, fs):
  (+z, (+in, (+some, fz0))) = h
  +fz = {fz0 : {Nt.Nat.fits(Ft.Words(z)) == True{} : Bool}}
  +lo = Rt.Layout.old(y)
  +fp = Yo.plain.fit(old, lo, r, b, fo)
  +en = enough.much(g, k, much)
  +wl = {all.refl(y, m, K.le.trans(2n, 4n, Rt.Layout.start(y), {==}, Mj.fine.start(y, Mj.good.fine(y, lq, fs, xs, a, good)))) : Lws.Low.below(y, m, All(y, m))}
  tidied.of(y, z, 3n+k, lq, ds, g, xs, a, r, u, m, Sp.Regs{hp, Rt.Layout.lim(y), Nt.Wd.adr{b}, Nt.Wd.adr{c}, Nat.add(Sp.Tree.count(xs), r), full, end, next}, fs, Cr.tidy.of(y, z, fs, in),
    bodied(y, Mj.good.fine(y, lq, fs, xs, a, good), z, fz, k, r, a, u, m, hp, b, c, Nat.add(Sp.Tree.count(xs), r), full, end, next, g, fs, sweep.found(y, z, fs, Mj.good.linked(y, lq, fs, xs, a, good), in), f, wf, much, ds, flat, lq, xs, valid,
      Ga.gather.run(k, y, lq, All(y, m), False{}, fs, xs, a, good, r, m, u, b, c, hp, full, end, next, g, new, old, pg, ok, en, fn, fo, ho, ee, bd, rt, uf, hx, wl, Unit{}),
      Ga.gather.run(k, y, lq, All(y, m), True{}, fs, xs, a, good, r, m, 0n, lo, lo, hp, full, end, next, g, new, Yo.Plain(old), pg, ok, en, fn, Yo.fit.aged(Yo.Plain(old), lo, r, fp), ho, ee, bd, rt, K.le.of_zero(full), Yo.plain(xs, m, new, old, lo, r, fp, Sp.At.list{r}, hx), wl, ({==}, ({==}, {==}))),
      due(f, Ft.Words(z), some, ds, Hp.Eng.max(g), flat)))

# LAW: Rt.tidy gives the roots at r the trees that they hold, and room, as Rt.gather does; and it keeps
# the arrays that these trees need
def tidy.run(+k: Nat, +y: Rt.Layout, +lq: Sp.Lim, +f: Nt.Wd, +ds: List<&2, A.Blk>, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +good: Mj.Good(y, lq, fs, xs, a), +r: Nat, +u: Nat, +m: List<&2, Nt.Wd>, +b: Nat, +c: Nat, +hp: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>,
  +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g), +much: Much(g, k), +fn: Sp.Spots.fit(new, Rt.Layout.start(y), hp), +fo: Sp.Spots.aged(old, Rt.Layout.old(y), r, b), +ho: Sp.Le(hp, Rt.Layout.old(y)),
  +ee: Sp.Le(Ga.Gather.arg(y, hp, Sp.Tree.count(xs), r), end), +bd: Re.Bound(y, lq, g, full), +rt: Ga.Rooted(y, lq, Nat.sub(hp, Rt.Layout.start(y)), r, full, end), +hx: Sp.Holds.list(xs, m, new, old, r), +wf: {Nt.Mem.get(m, Nt.Flat.at()) == f : Nt.Wd}, +flat: A.Flat.is(f, ds, Hp.Eng.max(g)), +valid: Ke.Valid(xs, ds), +uf: Sp.Le(u, full)) ->
  Tidied(y, 4n+k, lq, ds, g, xs, a, r, u, m, Sp.Regs{hp, Rt.Layout.lim(y), Nt.Wd.adr{b}, Nt.Wd.adr{c}, Nat.add(Sp.Tree.count(xs), r), full, end, next}, fs):
  tidy.go(k, y, lq, f, ds, fs, xs, a, good, r, u, m, b, c, hp, full, end, next, g, new, old, pg, ok, much, fn, fo, ho, ee, bd, rt, hx, wf, flat, valid, uf, Mj.good.linked(y, lq, fs, xs, a, good))
