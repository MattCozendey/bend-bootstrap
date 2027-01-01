# collector of a lane: Rt.tidy
# ============================
#
# As gc_tidy.bend, with the place of the old space in a register. It gathers, and it sweeps the arrays when a sweep is due.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/nums.bend as Nu
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ../lanes.bend as Rl
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_write.bend as Wr
import ./gc_does.bend as D
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./gc_funs.bend as Fu
import ./gc_gather.bend as Ga
import ./gc_tidy.bend as Ti
import ./arr_spec.bend as A
import ./arr_ops.bend as Ao
import ./lane_regs.bend as R
import ./lane_low.bend as Lo
import ./lane_base.bend as Lb
import ./lane_room.bend as Lm
import ./lane_gather.bend as G
import ./lane_sweep.bend as Sw

def Words() -> Data:
  List<&2, Nt.Wd>

# The code
# --------

# Rt.tidy, with a name for each address
def Tidy.code(+z: Nat, +c4: Nt.Exp, +c0: Nt.Exp, +old: Nt.Exp) -> Nt.Ins:
  +only = {Rt.Go(Rt.Rt.gather(), [Rt.L(0n), Rt.L(1n), Rt.L(2n), Rt.L(3n)]) : Nt.Ins}
  Rt.Get(c4, Rt.Eq(Rt.L(4n), Rt.N(0n), Rt.Get(c0, Rt.Lt(Rt.L(5n), Rt.Exp.pages(z), only, Nt.Ins.set{Nt.Reg.from(), old, Nt.Ins.set{Nt.Reg.to(), old,
    Nt.Ins.call{Rt.Rt.gather(), [Rt.L(0n), Rt.L(1n), Rt.L(2n), c0], Rt.If1(Nt.Test.none{}, Rt.L(6n), Rt.Ret(Nt.Wd.none{}), Nt.Ins.call{Rt.Rt.tidy.sweep(), [], Nt.Ins.ret{Rt.L(6n)}})}}})), only))

# that of a lane
def Code() -> Nt.Ins:
  Tidy.code(Rt.Sweep.pages(), Rt.A(4n), Rt.A(0n), Nt.Exp.reg{Rl.Reg.old()})

def Tidy.fun() -> Nt.Fun:
  Nt.Fun{Nt.Fn.rt{Rt.Rt.tidy()}, 4n, Code()}

# the place of the old space is the register
def place.old(+y: Rt.Layout, +fine: Sp.Layout.fine(y)) -> {Rl.Place.of(y, Rt.Layout.old(y)) == Nt.Exp.reg{Rl.Reg.old()} : Nt.Exp}:
  +o = Rt.Layout.old(y)
  %Equal.sym(Bool, Nat.is_eq(o, Rt.Layout.start(y)), False{}, Sw.eq.not(o, Rt.Layout.start(y), Sw.old.start(y, fine))) : {Rl.Place.if(_, Nat.is_eq(o, Rt.Layout.lim(y)), Nat.is_eq(o, o), o) == Nt.Exp.reg{Rl.Reg.old()} : Nt.Exp}
  %Equal.sym(Bool, Nat.is_eq(o, Rt.Layout.lim(y)), False{}, Sw.eq.not(o, Rt.Layout.lim(y), Wr.lim.lt(y, fine))) : {Rl.Place.if(False{}, _, Nat.is_eq(o, o), o) == Nt.Exp.reg{Rl.Reg.old()} : Nt.Exp}
  %Equal.sym(Bool, Nat.is_eq(o, o), True{}, K.eq.refl(o)) : {Rl.Place.if(False{}, False{}, _, o) == Nt.Exp.reg{Rl.Reg.old()} : Nt.Exp}
  {==}

def code.at(+y: Rt.Layout, +fine: Sp.Layout.fine(y)) -> {Rl.Ins.at(D.Fun.body(Rt.Fun.tidy(y, Rt.Sweep.pages())), y) == Code() : Nt.Ins}:
  +z = Rt.Sweep.pages()
  +hi = Lo.fine.high(y, fine)
  %Equal.sym(Nt.Exp, Rl.Place.of(y, 4n), Rt.A(4n), Lo.place.low(4n, y, 9n, {==}, hi)) : {Tidy.code(z, _, Rl.Place.of(y, 0n), Rl.Place.of(y, Rt.Layout.old(y))) == Code() : Nt.Ins}
  %Equal.sym(Nt.Exp, Rl.Place.of(y, 0n), Rt.A(0n), Lo.place.low(0n, y, 9n, {==}, hi)) : {Tidy.code(z, Rt.A(4n), _, Rl.Place.of(y, Rt.Layout.old(y))) == Code() : Nt.Ins}
  %Equal.sym(Nt.Exp, Rl.Place.of(y, Rt.Layout.old(y)), Nt.Exp.reg{Rl.Reg.old()}, place.old(y, fine)) : {Tidy.code(z, Rt.A(4n), Rt.A(0n), _) == Code() : Nt.Ins}
  {==}

def found.tidy(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +fs: List<&2, Nt.Fun>, +room: Nt.Fun, +major: Nt.Fun, +linked: Sp.Funs.in(Lb.Lane.funs(y, room, major), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy()}) == Some{Tidy.fun()} : Maybe<&2, Nt.Fun>}:
  %code.at(y, fine) : {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.tidy()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.tidy()}, 4n, _}} : Maybe<&2, Nt.Fun>}
  Fu.find(Lb.Lane.funs(y, room, major), Rt.Rt.tidy(), Rl.Fun.of(Rt.Fun.tidy(y, Rt.Sweep.pages()), y), fs, linked, {==})

# No sweep is due
# ---------------

def Pages() -> Nat:
  Ft.Words(Rt.Sweep.pages())

def Now(+q: R.Places, +us: Words(), +m: Words(), +b: Nat, +c: Nat, +hp: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng) -> Nt.State:
  Lm.St(m, G.Gather.regs(q, b, c, hp, top, full, end, next), g, us)

# x, the number of words that the arrays take, against the pages of a sweep
def test.pages(+x: Nat, +b: Bool, h: {Nt.Test.run(Nt.Test.lt{}, Nt.Wd.num{x}, Nt.Wd.num{Pages()}) == Some{b} : Maybe<&2, Bool>}, +fz: {Nt.Nat.fits(Pages()) == True{} : Bool}) ->
  {Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.num{x}}, Nt.Op.run(Nt.Op.mul{}, Nt.Wd.num{Nt.Page.words()}, Nt.Wd.num{Rt.Sweep.pages()})) == Some{b} : Maybe<&2, Bool>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.mul{}, Nt.Wd.num{Nt.Page.words()}, Nt.Wd.num{Rt.Sweep.pages()}), Some{Nt.Wd.num{Pages()}}, Ao.mul(Nt.Page.words(), Rt.Sweep.pages(), fz)) : {Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.num{x}}, _) == Some{b} : Maybe<&2, Bool>}
  h

def small.does(+q: R.Places, +us: Words(), +k: Nat, +r: Nat, +n: Nat, +a: Nat, +u: Nat, +m: Words(), +hp: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +res: Nt.Res, +f: Nt.Wd, +hf: {Nt.Mem.get(m, Nt.Flat.at()) == f : Nt.Wd},
  +fz: {Nt.Nat.fits(Pages()) == True{} : Bool}, +t8: Sp.Le(8n, A.Flat.end(f)), sm: Ti.Small(f, Pages()), run: {Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.gather()}, Ga.Gather.words(r, n, a, u), Now(q, us, m, b, c, hp, top, full, end, next, g), fs) == res : Nt.Res}) ->
  D.Does(Code(), k, Ti.Words(r, n, a, u), Now(q, us, m, b, c, hp, top, full, end, next, g), fs, res):
  match sm:
    case Inl{Tuple{+p, w4}}:
      (Nt.Wd.num{1n+p}, (Ao.fetch(Now(q, us, m, b, c, hp, top, full, end, next, g), f, Some{Nt.Wd.adr{4n}}, 4n, Nt.Wd.num{1n+p}, hf, {==}, K.le.trans(5n, 8n, A.Flat.end(f), {==}, t8), w4),
        Inr{(O.some(Bool, Nat.is_eq(1n+p, 0n), False{}, {==}), (Ga.Gather.words(r, n, a, u), ({==}, run)))}))
    case Inr{Tuple{w4, Tuple{+j, Tuple{w0, lt}}}}:
      (Nt.Wd.num{0n}, (Ao.fetch(Now(q, us, m, b, c, hp, top, full, end, next, g), f, Some{Nt.Wd.adr{4n}}, 4n, Nt.Wd.num{0n}, hf, {==}, K.le.trans(5n, 8n, A.Flat.end(f), {==}, t8), w4),
        Inl{({==}, (Nt.Wd.num{j}, (Ao.fetch(Now(q, us, m, b, c, hp, top, full, end, next, g), f, Some{Nt.Wd.adr{0n}}, 0n, Nt.Wd.num{j}, hf, {==}, K.le.trans(1n, 8n, A.Flat.end(f), {==}, t8), w0),
          Inl{(test.pages(j, True{}, O.less.yes(j, Pages(), lt), fz), (Ga.Gather.words(r, n, a, u), ({==}, run)))})))}))

# A sweep is due
# --------------

# the code after the collection of all cells
def Code.sweep() -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.L(6n), Rt.Ret(Nt.Wd.none{}), Nt.Ins.call{Rt.Rt.tidy.sweep(), [], Nt.Ins.ret{Rt.L(6n)}})

def big.does(+q: R.Places, +us: Words(), +placed: R.Placed(us, q), +k: Nat, +r: Nat, +n: Nat, +a: Nat, +u: Nat, +m: Words(), +hp: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +res: Nt.Res, +f: Nt.Wd, +hf: {Nt.Mem.get(m, Nt.Flat.at()) == f : Nt.Wd},
  +fz: {Nt.Nat.fits(Pages()) == True{} : Bool}, +t8: Sp.Le(8n, A.Flat.end(f)), +ds: List<&2, A.Blk>, big: Ti.Big(f, Pages(), ds), +w: Nt.Wd, +t: Nt.State,
  +run: {Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.gather()}, Ga.Gather.words(r, n, a, 0n), Now(q, us, m, Lm.Old(q), Lm.Old(q), hp, top, full, end, next, g), fs) == Nt.Res.ret{w, t} : Nt.Res},
  rest: D.Does(Code.sweep(), k, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}, Nt.Wd.adr{u}, Nt.Wd.num{0n}, Nt.Wd.num{A.Dir.end(ds)}, w], t, fs, res)) ->
  D.Does(Code(), k, Ti.Words(r, n, a, u), Now(q, us, m, b, c, hp, top, full, end, next, g), fs, res):
  (w4, (w0, le)) = big
  +s = Now(q, us, m, b, c, hp, top, full, end, next, g)
  +e = A.Dir.end(ds)
  +eo = G.get.old(us, q, placed)
  (Nt.Wd.num{0n}, (Ao.fetch(s, f, Some{Nt.Wd.adr{4n}}, 4n, Nt.Wd.num{0n}, hf, {==}, K.le.trans(5n, 8n, A.Flat.end(f), {==}, t8), w4),
    Inl{({==}, (Nt.Wd.num{e}, (Ao.fetch(s, f, Some{Nt.Wd.adr{0n}}, 0n, Nt.Wd.num{e}, hf, {==}, K.le.trans(1n, 8n, A.Flat.end(f), {==}, t8), w0),
      Inr{(test.pages(e, False{}, O.less.no(e, Pages(), le), fz), (Nt.Wd.adr{Lm.Old(q)}, (eo, (Nt.Wd.adr{Lm.Old(q)}, (eo, (Ga.Gather.words(r, n, a, 0n), (w, (t, ({==}, (run, rest))))))))))})))}))

def full.rest(t: Nt.State, +k: Nat, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +fs: List<&2, Nt.Fun>) -> D.Does(Code.sweep(), k, [w0, w1, w2, w3, w4, w5, Nt.Wd.none{}], t, fs, Nt.Res.ret{Nt.Wd.none{}, t}):
  match t:
    case Nt.State{_, _, _, _, _}:
      Inl{({==}, (Nt.Wd.none{}, ({==}, {==})))}

def swept.rest(t: Nt.State, v: Nt.State, +k: Nat, +w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +r2: Nat, +fs: List<&2, Nt.Fun>, sw: {Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.tidy.sweep()}, Nil{}, t, fs) == Nt.Res.ret{Nt.Wd.num{0n}, v} : Nt.Res}) ->
  D.Does(Code.sweep(), k, [w0, w1, w2, w3, w4, w5, Nt.Wd.adr{r2}], t, fs, Nt.Res.ret{Nt.Wd.adr{r2}, v}):
  match t v sw:
    case Nt.State{_, _, _, _, _} Nt.State{+n, +hs, +p, +x, +ans} e:
      Inr{({==}, (Nil{}, (Nt.Wd.num{0n}, (Nt.State{n, hs, p, x, ans}, ({==}, (e, (Nt.Wd.adr{r2}, ({==}, {==}))))))))}

# both ends of it: there was no memory, or the sweep ran
def big.full(+q: R.Places, +us: Words(), +placed: R.Placed(us, q), +k: Nat, +r: Nat, +n: Nat, +a: Nat, +u: Nat, +m: Words(), +hp: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +f: Nt.Wd, +hf: {Nt.Mem.get(m, Nt.Flat.at()) == f : Nt.Wd},
  +fz: {Nt.Nat.fits(Pages()) == True{} : Bool}, +t8: Sp.Le(8n, A.Flat.end(f)), +ds: List<&2, A.Blk>, big: Ti.Big(f, Pages(), ds), +t: Nt.State,
  +run: {Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.gather()}, Ga.Gather.words(r, n, a, 0n), Now(q, us, m, Lm.Old(q), Lm.Old(q), hp, top, full, end, next, g), fs) == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}) ->
  D.Does(Code(), k, Ti.Words(r, n, a, u), Now(q, us, m, b, c, hp, top, full, end, next, g), fs, Nt.Res.ret{Nt.Wd.none{}, t}):
  big.does(q, us, placed, k, r, n, a, u, m, hp, b, c, top, full, end, next, g, fs, Nt.Res.ret{Nt.Wd.none{}, t}, f, hf, fz, t8, ds, big, Nt.Wd.none{}, t, run, full.rest(t, k, Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}, Nt.Wd.adr{u}, Nt.Wd.num{0n}, Nt.Wd.num{A.Dir.end(ds)}, fs))

def big.swept(+q: R.Places, +us: Words(), +placed: R.Placed(us, q), +k: Nat, +r: Nat, +n: Nat, +a: Nat, +u: Nat, +m: Words(), +hp: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +f: Nt.Wd, +hf: {Nt.Mem.get(m, Nt.Flat.at()) == f : Nt.Wd},
  +fz: {Nt.Nat.fits(Pages()) == True{} : Bool}, +t8: Sp.Le(8n, A.Flat.end(f)), +ds: List<&2, A.Blk>, big: Ti.Big(f, Pages(), ds), +r2: Nat, +t: Nt.State, +v: Nt.State,
  +run: {Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.gather()}, Ga.Gather.words(r, n, a, 0n), Now(q, us, m, Lm.Old(q), Lm.Old(q), hp, top, full, end, next, g), fs) == Nt.Res.ret{Nt.Wd.adr{r2}, t} : Nt.Res},
  +sw: {Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.tidy.sweep()}, Nil{}, t, fs) == Nt.Res.ret{Nt.Wd.num{0n}, v} : Nt.Res}) ->
  D.Does(Code(), k, Ti.Words(r, n, a, u), Now(q, us, m, b, c, hp, top, full, end, next, g), fs, Nt.Res.ret{Nt.Wd.adr{r2}, v}):
  big.does(q, us, placed, k, r, n, a, u, m, hp, b, c, top, full, end, next, g, fs, Nt.Res.ret{Nt.Wd.adr{r2}, v}, f, hf, fz, t8, ds, big, Nt.Wd.adr{r2}, t, run,
    swept.rest(t, v, k, Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}, Nt.Wd.adr{u}, Nt.Wd.num{0n}, Nt.Wd.num{A.Dir.end(ds)}, r2, fs, sw))
