# collector: Rt.ensure
# ====================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./gc_does.bend as D
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./gc_pass.bend as Ps
import ./gc_sim.bend as Se

# What it does
# ------------

def Oks.app(xs: List<&2, Bool>, ys: List<&2, Bool>) -> List<&2, Bool>:
  K.app(Bool, xs, ys)

# the engine h is the engine g after some grows
def Grown(+g: Hp.Eng, +h: Hp.Eng) -> Data:
  Sp.And({Hp.Eng.max(h) == Hp.Eng.max(g) : Nat}, Sp.And(Sp.Le(Hp.Eng.pages(g), Hp.Eng.pages(h)), Sp.And(Sp.Le(Hp.Eng.pages(h), Hp.Eng.max(h)),
    Hp.Ex(List<&2, Bool>, ks => {Hp.Eng.oks(g) == Oks.app(ks, Hp.Eng.oks(h)) : List<&2, Bool>}))))

# why there was no grow more: the engine refused one, or its limit is reached
def Stopped(+y: Rt.Layout, +g: Hp.Eng, +h: Hp.Eng) -> Data:
  Sp.Alt({Sp.Answers.refuse(Hp.Eng.oks(g)) == True{} : Bool}, Sp.Le(1n+Hp.Eng.max(g), Nat.add(Rt.Layout.grow(y), Hp.Eng.pages(h))))

def Ensure(+k: Nat, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], Hp.State.of(m, r, g), fs)

def Ensured(+y: Rt.Layout, +k: Nat, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Hp.Eng, h => Hp.Ex(Nat, end => Hp.Ex(Bool, ok => Sp.And({Ensure(k, e, m, r, g, fs) == Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end), h)} : Nt.Res},
    Sp.And({end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, Sp.And(Grown(g, h), Sp.And(Sp.Le(Sp.Regs.end(r), end),
      Sp.Alt(Sp.And({ok == True{} : Bool}, Sp.Le(e, end)), Sp.And({ok == False{} : Bool}, Sp.And(Sp.Le(1n+end, e), Stopped(y, g, h)))))))))))

# the pages of g, and the most
def Engine(g: Hp.Eng) -> Data:
  match g:
    case Hp.Eng{+pages, +max, _}:
      Sp.And(Sp.Le(pages, max), Sp.Le(max, U32.to_nat(Sp.Pages.most())))

# the numbers of an engine, by their names: Bend compares no Pages.most() here
def engine.named(+p: Nat, +m: Nat, +p2: Nat, +m2: Nat, +ep: {p == p2 : Nat}, +em: {m == m2 : Nat}, h: Sp.And(Sp.Le(p, m), Sp.Le(m, U32.to_nat(Sp.Pages.most())))) -> Sp.And(Sp.Le(p2, m2), Sp.Le(m2, U32.to_nat(Sp.Pages.most()))):
  %ep : Sp.And(Sp.Le(_, m2), Sp.Le(m2, U32.to_nat(Sp.Pages.most())))
  %em : Sp.And(Sp.Le(p, _), Sp.Le(_, U32.to_nat(Sp.Pages.most())))
  h

def engine.split(h: Hp.Eng, ok: Engine(h)) -> Sp.And(Sp.Le(Hp.Eng.pages(h), Hp.Eng.max(h)), Sp.Le(Hp.Eng.max(h), U32.to_nat(Sp.Pages.most()))):
  match h ok:
    case Hp.Eng{+p, +m, +a} Tuple{le, most}:
      +g = {Hp.Eng{p, m, a} : Hp.Eng}
      engine.named(p, m, Hp.Eng.pages(g), Hp.Eng.max(g), {==}, {==}, (le, most))

def most.heap(+p: Nat, +m: Nat, h: Sp.And(Sp.Le(p, m), Sp.Le(m, U32.to_nat(Sp.Pages.most())))) -> Sp.And(Sp.Le(p, m), Sp.Upto(m, Sp.Pages.most())):
  (le, most) = h
  (le, Ft.upto.of(m, Sp.Pages.most(), most))

# the same, as Sp.Heap has it
def engine.heap(+h: Hp.Eng, ok: Engine(h)) -> Sp.And(Sp.Le(Hp.Eng.pages(h), Hp.Eng.max(h)), Sp.Upto(Hp.Eng.max(h), Sp.Pages.most())):
  most.heap(Hp.Eng.pages(h), Hp.Eng.max(h), engine.split(h, ok))

def engine.pack(+p: Nat, +m: Nat, +a: List<&2, Bool>, h: Sp.And(Sp.Le(p, m), Sp.Le(m, U32.to_nat(Sp.Pages.most())))) -> Engine(Hp.Eng{p, m, a}):
  (le, most) = h
  (le, most)

def engine.of(g: Hp.Eng, h: Sp.And(Sp.Le(Hp.Eng.pages(g), Hp.Eng.max(g)), Sp.Le(Hp.Eng.max(g), U32.to_nat(Sp.Pages.most())))) -> Engine(g):
  match g h:
    case Hp.Eng{+p, +m, +a} o:
      +g = {Hp.Eng{p, m, a} : Hp.Eng}
      engine.pack(p, m, a, engine.named(Hp.Eng.pages(g), Hp.Eng.max(g), p, m, {==}, {==}, o))

def grown.refl(+g: Hp.Eng, +le: Sp.Le(Hp.Eng.pages(g), Hp.Eng.max(g))) -> Grown(g, g):
  ({==}, (K.le.refl(Hp.Eng.pages(g)), (le, (Nil{}, {==}))))

# One round
# ---------

# the memory reaches e
def round.done(+q: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.ensure()}) == Some{Rt.Fun.ensure(y)} : Maybe<&2, Nt.Fun>}, +e: Nat, +m: List<&2, Nt.Wd>, r: Sp.Regs, +g: Hp.Eng,
  +pg: {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Sp.Le(Hp.Eng.pages(g), Hp.Eng.max(g)), +h: Sp.Le(e, Sp.Regs.end(r))) -> Ensured(y, 1n+q, e, m, r, g, fs):
  match r:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next}:
      +r0 = {Sp.Regs{hp, lim, from, to, top, full, end, next} : Sp.Regs}
      (g, (end, (True{}, (D.fun.run(Rt.Fun.ensure(y), q, [Nt.Wd.adr{e}], Hp.State.of(m, r0, g), fs, Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m, r0, g)}, found, {==}, Inr{(O.lt.no(end, e, h), (Nt.Wd.num{0n}, ({==}, {==})))}),
        (pg, (grown.refl(g, le), (K.le.refl(end), Inl{({==}, h)})))))))

# the memory after a grow
def end.up(+n: Nat, +end: Nat, +pages: Nat, pg: {end == Nat.mul(pages, Nt.Page.words()) : Nat}) -> {Nat.add(Nat.mul(n, Nt.Page.words()), end) == Nat.mul(Nat.add(n, pages), Nt.Page.words()) : Nat}:
  %Equal.sym(Nat, end, Nat.mul(pages, Nt.Page.words()), pg) : {Nat.add(Nat.mul(n, Nt.Page.words()), _) == Nat.mul(Nat.add(n, pages), Nt.Page.words()) : Nat}
  Equal.sym(Nat, Nat.mul(Nat.add(n, pages), Nt.Page.words()), Nat.add(Nat.mul(n, Nt.Page.words()), Nat.mul(pages, Nt.Page.words())), L.mul.add(n, pages, Nt.Page.words()))

def cap.up(+n: Nat, +end: Nat, +max: Nat, e: {end == Nat.mul(n, Nt.Page.words()) : Nat}, +le: Sp.Le(n, max), +most: Sp.Le(max, U32.to_nat(Sp.Pages.most()))) -> Ft.Cap(Sp.Pages.most(), end):
  %Equal.sym(Nat, end, Nat.mul(n, Nt.Page.words()), e) : Ft.Cap(Sp.Pages.most(), _)
  Ft.cap.of(Sp.Pages.most(), n, L.tr(n, max, U32.to_nat(Sp.Pages.most()), le, most))

# One try
# -------

# the code that asks for n pages when nothing was asked for before, and after a first try that failed
def First(+y: Rt.Layout) -> Nt.Ins:
  Rt.Grow.by(Rt.Layout.leap(y), 1n, Rt.Grow.by(Rt.Layout.grow(y), 2n, Rt.Ret(Nt.Wd.none{})))

def Second(+y: Rt.Layout) -> Nt.Ins:
  Rt.Grow.by(Rt.Layout.grow(y), 2n, Rt.Ret(Nt.Wd.none{}))

# the engine grants the n pages: then the next round
def Next(+q: Nat, +n: Nat, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +pages: Nat, +max: Nat, +oks2: List<&2, Bool>, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Ensure(q, e, m, Hp.Regs.ended(r, Nat.add(Nat.mul(n, Nt.Page.words()), Sp.Regs.end(r))), Hp.Eng{Nat.add(n, pages), max, oks2}, fs)

def first.yes(+q: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +e: Nat, +m: List<&2, Nt.Wd>, r: Sp.Regs, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +oks2: List<&2, Bool>,
  +pg: {Sp.Regs.end(r) == Nat.mul(pages, Nt.Page.words()) : Nat}, +le: Sp.Le(Nat.add(Rt.Layout.leap(y), pages), max), +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +grow: {Nt.State.grow(Hp.State.of(m, r, Hp.Eng{pages, max, oks}), Rt.Layout.leap(y)) == Nt.Made{Nt.Wd.num{pages}, Hp.State.of(m, r, Hp.Eng{Nat.add(Rt.Layout.leap(y), pages), max, oks2})} : Nt.Made}) ->
  D.Does(First(y), q, [Nt.Wd.adr{e}], Hp.State.of(m, r, Hp.Eng{pages, max, oks}), fs, Next(q, Rt.Layout.leap(y), e, m, r, pages, max, oks2, fs)):
  match r:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next}:
      +r0 = {Sp.Regs{hp, lim, from, to, top, full, end, next} : Sp.Regs}
      +end2 = Nat.add(Nat.mul(Rt.Layout.leap(y), Nt.Page.words()), end)
      (Rt.Layout.leap(y), (Nt.Wd.num{pages}, (Hp.State.of(m, r0, Hp.Eng{Nat.add(Rt.Layout.leap(y), pages), max, oks2}), ({==}, (grow, Inr{({==},
        (Nt.Wd.adr{end2}, (O.plus(end, Nat.mul(Rt.Layout.leap(y), Nt.Page.words()), Ft.below(end2, end2, cap.up(Nat.add(Rt.Layout.leap(y), pages), end2, max, end.up(Rt.Layout.leap(y), end, pages, pg), le, most), K.le.refl(end2))),
          ([Nt.Wd.adr{e}], ({==}, {==})))))})))))

def second.yes(+q: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +e: Nat, +m: List<&2, Nt.Wd>, r: Sp.Regs, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +oks2: List<&2, Bool>,
  +pg: {Sp.Regs.end(r) == Nat.mul(pages, Nt.Page.words()) : Nat}, +le: Sp.Le(Nat.add(Rt.Layout.grow(y), pages), max), +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +grow: {Nt.State.grow(Hp.State.of(m, r, Hp.Eng{pages, max, oks}), Rt.Layout.grow(y)) == Nt.Made{Nt.Wd.num{pages}, Hp.State.of(m, r, Hp.Eng{Nat.add(Rt.Layout.grow(y), pages), max, oks2})} : Nt.Made}) ->
  D.Does(Second(y), q, [Nt.Wd.adr{e}, Nt.Wd.none{}], Hp.State.of(m, r, Hp.Eng{pages, max, oks}), fs, Next(q, Rt.Layout.grow(y), e, m, r, pages, max, oks2, fs)):
  match r:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next}:
      +r0 = {Sp.Regs{hp, lim, from, to, top, full, end, next} : Sp.Regs}
      +end2 = Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), end)
      (Rt.Layout.grow(y), (Nt.Wd.num{pages}, (Hp.State.of(m, r0, Hp.Eng{Nat.add(Rt.Layout.grow(y), pages), max, oks2}), ({==}, (grow, Inr{({==},
        (Nt.Wd.adr{end2}, (O.plus(end, Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), Ft.below(end2, end2, cap.up(Nat.add(Rt.Layout.grow(y), pages), end2, max, end.up(Rt.Layout.grow(y), end, pages, pg), le, most), K.le.refl(end2))),
          ([Nt.Wd.adr{e}], ({==}, {==})))))})))))

# it refuses the first try: then there is a second one
def first.no(+q: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +oks1: List<&2, Bool>, +res: Nt.Res, +grow: {Nt.State.grow(Hp.State.of(m, r, Hp.Eng{pages, max, oks}), Rt.Layout.leap(y)) == Nt.Made{Nt.Wd.none{}, Hp.State.of(m, r, Hp.Eng{pages, max, oks1})} : Nt.Made},
  h: D.Does(Second(y), q, [Nt.Wd.adr{e}, Nt.Wd.none{}], Hp.State.of(m, r, Hp.Eng{pages, max, oks1}), fs, res)) -> D.Does(First(y), q, [Nt.Wd.adr{e}], Hp.State.of(m, r, Hp.Eng{pages, max, oks}), fs, res):
  (Rt.Layout.leap(y), (Nt.Wd.none{}, (Hp.State.of(m, r, Hp.Eng{pages, max, oks1}), ({==}, (grow, Inl{({==}, h)})))))

def second.no(+q: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +oks2: List<&2, Bool>, +grow: {Nt.State.grow(Hp.State.of(m, r, Hp.Eng{pages, max, oks}), Rt.Layout.grow(y)) == Nt.Made{Nt.Wd.none{}, Hp.State.of(m, r, Hp.Eng{pages, max, oks2})} : Nt.Made}) ->
  D.Does(Second(y), q, [Nt.Wd.adr{e}, Nt.Wd.none{}], Hp.State.of(m, r, Hp.Eng{pages, max, oks}), fs, Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, r, Hp.Eng{pages, max, oks2})}):
  (Rt.Layout.grow(y), (Nt.Wd.none{}, (Hp.State.of(m, r, Hp.Eng{pages, max, oks2}), ({==}, (grow, Inl{({==}, (Nt.Wd.none{}, ({==}, {==})))})))))

# the memory does not reach e: the first try
def round(+q: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.ensure()}) == Some{Rt.Fun.ensure(y)} : Maybe<&2, Nt.Fun>}, +e: Nat, +m: List<&2, Nt.Wd>, r: Sp.Regs, +g: Hp.Eng, +res: Nt.Res,
  +lt: Sp.Le(1n+Sp.Regs.end(r), e), h: D.Does(First(y), q, [Nt.Wd.adr{e}], Hp.State.of(m, r, g), fs, res)) -> {Ensure(1n+q, e, m, r, g, fs) == res : Nt.Res}:
  match r:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next}:
      D.fun.run(Rt.Fun.ensure(y), q, [Nt.Wd.adr{e}], Hp.State.of(m, Sp.Regs{hp, lim, from, to, top, full, end, next}, g), fs, res, found, {==}, Inl{(O.lt.yes(end, e, lt), h)})

# the engine gives no more memory: its next answers are oks2
def ended.same(r: Sp.Regs) -> {r == Hp.Regs.ended(r, Sp.Regs.end(r)) : Sp.Regs}:
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      {==}

def round.none(+q: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +ks: List<&2, Bool>, +oks2: List<&2, Bool>, +ek: {oks == Oks.app(ks, oks2) : List<&2, Bool>},
  +pg: {Sp.Regs.end(r) == Nat.mul(pages, Nt.Page.words()) : Nat}, +le: Sp.Le(pages, max), +lt: Sp.Le(1n+Sp.Regs.end(r), e), +why: Stopped(y, Hp.Eng{pages, max, oks}, Hp.Eng{pages, max, oks2}),
  run: {Ensure(1n+q, e, m, r, Hp.Eng{pages, max, oks}, fs) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, r, Hp.Eng{pages, max, oks2})} : Nt.Res}) -> Ensured(y, 1n+q, e, m, r, Hp.Eng{pages, max, oks}, fs):
  +end = Sp.Regs.end(r)
  +h = {Hp.Eng{pages, max, oks2} : Hp.Eng}
  (h, (end, (False{}, ((%ended.same(r) : {Ensure(1n+q, e, m, r, Hp.Eng{pages, max, oks}, fs) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, _, h)} : Nt.Res}; run : {Ensure(1n+q, e, m, r, Hp.Eng{pages, max, oks}, fs) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, Hp.Regs.ended(r, end), h)} : Nt.Res}),
    (pg, (({==}, (K.le.refl(pages), (le, (ks, ek)))), (K.le.refl(end), Inr{({==}, (lt, why))})))))))

# All rounds
# ----------

def ended.twice(r: Sp.Regs, +a: Nat, +b: Nat) -> {Hp.Regs.ended(Hp.Regs.ended(r, a), b) == Hp.Regs.ended(r, b) : Sp.Regs}:
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      {==}

def ended.end(r: Sp.Regs, +a: Nat) -> {Sp.Regs.end(Hp.Regs.ended(r, a)) == a : Nat}:
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      {==}

def grown.trans(+pages: Nat, +max: Nat, +oks: List<&2, Bool>, +ks: List<&2, Bool>, +n: Nat, +oks2: List<&2, Bool>, +h: Hp.Eng, le: Sp.Le(pages, n), e: {oks == Oks.app(ks, oks2) : List<&2, Bool>}, g: Grown(Hp.Eng{n, max, oks2}, h)) -> Grown(Hp.Eng{pages, max, oks}, h):
  (a, (b, (c, (+js, d)))) = g
  (a, (K.le.trans(pages, n, Hp.Eng.pages(h), le, b), (c, (Oks.app(ks, js), Equal.trans(List<&2, Bool>, oks, Oks.app(ks, oks2), Oks.app(Oks.app(ks, js), Hp.Eng.oks(h)), e,
    (%Equal.sym(List<&2, Bool>, oks2, Oks.app(js, Hp.Eng.oks(h)), d) : {Oks.app(ks, _) == Oks.app(Oks.app(ks, js), Hp.Eng.oks(h)) : List<&2, Bool>};
      Equal.sym(List<&2, Bool>, Oks.app(Oks.app(ks, js), Hp.Eng.oks(h)), Oks.app(ks, Oks.app(js, Hp.Eng.oks(h))), K.app.assoc(Bool, ks, js, Hp.Eng.oks(h)))
      : {Oks.app(ks, oks2) == Oks.app(Oks.app(ks, js), Hp.Eng.oks(h)) : List<&2, Bool>}))))))

def refuse.app(ks: List<&2, Bool>, +oks2: List<&2, Bool>, h: {Sp.Answers.refuse(oks2) == True{} : Bool}) -> {Sp.Answers.refuse(Oks.app(ks, oks2)) == True{} : Bool}:
  match ks:
    case Nil{}:
      h
    case Con{False{}, _}:
      {==}
    case Con{True{}, +rest}:
      refuse.app(rest, oks2, h)

def refuse.back(-oks: List<&2, Bool>, +ks: List<&2, Bool>, +oks2: List<&2, Bool>, ek: {oks == Oks.app(ks, oks2) : List<&2, Bool>}, h: {Sp.Answers.refuse(oks2) == True{} : Bool}) -> {Sp.Answers.refuse(oks) == True{} : Bool}:
  %Equal.sym(List<&2, Bool>, oks, Oks.app(ks, oks2), ek) : {Sp.Answers.refuse(_) == True{} : Bool}
  refuse.app(ks, oks2, h)

def stopped.back(+y: Rt.Layout, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +ks: List<&2, Bool>, +n: Nat, +oks2: List<&2, Bool>, +h: Hp.Eng, ek: {oks == Oks.app(ks, oks2) : List<&2, Bool>}, s: Stopped(y, Hp.Eng{n, max, oks2}, h)) -> Stopped(y, Hp.Eng{pages, max, oks}, h):
  match s:
    case Inl{e}:
      Inl{refuse.back(oks, ks, oks2, ek, e)}
    case Inr{e}:
      Inr{e}

def Reached(+y: Rt.Layout, +e: Nat, +end: Nat, +ok: Bool, +g: Hp.Eng, +h: Hp.Eng) -> Data:
  Sp.Alt(Sp.And({ok == True{} : Bool}, Sp.Le(e, end)), Sp.And({ok == False{} : Bool}, Sp.And(Sp.Le(1n+end, e), Stopped(y, g, h))))

def alt.back(+y: Rt.Layout, +e: Nat, +end: Nat, +ok: Bool, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +ks: List<&2, Bool>, +n: Nat, +oks2: List<&2, Bool>, +h: Hp.Eng, ek: {oks == Oks.app(ks, oks2) : List<&2, Bool>}, a: Reached(y, e, end, ok, Hp.Eng{n, max, oks2}, h)) ->
  Reached(y, e, end, ok, Hp.Eng{pages, max, oks}, h):
  match a:
    case Inl{b}:
      Inl{b}
    case Inr{(b, (c, d))}:
      Inr{(b, (c, stopped.back(y, pages, max, oks, ks, n, oks2, h, ek, d)))}

def onward(+y: Rt.Layout, +q: Nat, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +ks: List<&2, Bool>, +n: Nat, +oks2: List<&2, Bool>, +end2: Nat, +fs: List<&2, Nt.Fun>,
  +le: Sp.Le(pages, n), +ek: {oks == Oks.app(ks, oks2) : List<&2, Bool>}, +up: Sp.Le(Sp.Regs.end(r), end2),
  +step: {Ensure(1n+q, e, m, r, Hp.Eng{pages, max, oks}, fs) == Ensure(q, e, m, Hp.Regs.ended(r, end2), Hp.Eng{n, max, oks2}, fs) : Nt.Res}, s: Ensured(y, q, e, m, Hp.Regs.ended(r, end2), Hp.Eng{n, max, oks2}, fs)) ->
  Ensured(y, 1n+q, e, m, r, Hp.Eng{pages, max, oks}, fs):
  (+h, (+end3, (+ok, (run, (pg, (g, (+up2, alt))))))) = s
  (h, (end3, (ok, (Equal.trans(Nt.Res, Ensure(1n+q, e, m, r, Hp.Eng{pages, max, oks}, fs), Ensure(q, e, m, Hp.Regs.ended(r, end2), Hp.Eng{n, max, oks2}, fs), Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end3), h)}, step,
      (%ended.twice(r, end2, end3) : {Ensure(q, e, m, Hp.Regs.ended(r, end2), Hp.Eng{n, max, oks2}, fs) == Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, _, h)} : Nt.Res}; run
        : {Ensure(q, e, m, Hp.Regs.ended(r, end2), Hp.Eng{n, max, oks2}, fs) == Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end3), h)} : Nt.Res})),
    (pg, (grown.trans(pages, max, oks, ks, n, oks2, h, le, ek, g),
      (K.le.trans(Sp.Regs.end(r), end2, end3, up, (%ended.end(r, end2) : Sp.Le(_, end3); up2 : Sp.Le(end2, end3))), alt.back(y, e, end3, ok, pages, max, oks, ks, n, oks2, h, ek, alt))))))))

# what the engine does with a grow
def grow.yes(+m: List<&2, Nt.Wd>, +r: Sp.Regs, +n: Nat, +pages: Nat, +max: Nat, le: Sp.Le(Nat.add(n, pages), max), +oks: List<&2, Bool>, +oks2: List<&2, Bool>, o: Sp.Alt(Sp.And({oks == Nil{} : List<&2, Bool>}, {oks2 == Nil{} : List<&2, Bool>}), {oks == Con{True{}, oks2} : List<&2, Bool>})) ->
  {Nt.State.grow(Hp.State.of(m, r, Hp.Eng{pages, max, oks}), n) == Nt.Made{Nt.Wd.num{pages}, Hp.State.of(m, r, Hp.Eng{Nat.add(n, pages), max, oks2})} : Nt.Made}:
  match o:
    case Inl{(e, g)}:
      %Equal.sym(List<&2, Bool>, oks, Nil{}, e) : {Nt.State.grow(Hp.State.of(m, r, Hp.Eng{pages, max, _}), n) == Nt.Made{Nt.Wd.num{pages}, Hp.State.of(m, r, Hp.Eng{Nat.add(n, pages), max, oks2})} : Nt.Made}
      %Equal.sym(List<&2, Bool>, oks2, Nil{}, g) : {Nt.State.grow(Hp.State.of(m, r, Hp.Eng{pages, max, Nil{}}), n) == Nt.Made{Nt.Wd.num{pages}, Hp.State.of(m, r, Hp.Eng{Nat.add(n, pages), max, _})} : Nt.Made}
      %Equal.sym(Bool, Nat.is_le(Nat.add(n, pages), max), True{}, le) : {Nt.State.grow.if(_, n, m, Sp.Regs.words(r), pages, max, Nil{}) == Nt.Made{Nt.Wd.num{pages}, Hp.State.of(m, r, Hp.Eng{Nat.add(n, pages), max, Nil{}})} : Nt.Made}
      {==}
    case Inr{e}:
      %Equal.sym(List<&2, Bool>, oks, Con{True{}, oks2}, e) : {Nt.State.grow(Hp.State.of(m, r, Hp.Eng{pages, max, _}), n) == Nt.Made{Nt.Wd.num{pages}, Hp.State.of(m, r, Hp.Eng{Nat.add(n, pages), max, oks2})} : Nt.Made}
      %Equal.sym(Bool, Nat.is_le(Nat.add(n, pages), max), True{}, le) : {Nt.State.grow.if(_, n, m, Sp.Regs.words(r), pages, max, Con{True{}, oks2}) == Nt.Made{Nt.Wd.num{pages}, Hp.State.of(m, r, Hp.Eng{Nat.add(n, pages), max, oks2})} : Nt.Made}
      {==}

def not.le(a: Nat, b: Nat, h: Sp.Le(1n+b, a)) -> {Nat.is_le(a, b) == False{} : Bool}:
  match a b:
    case 0n +b0:
      K.ff({Nat.is_le(0n, b0) == False{} : Bool}, h)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      not.le(p, q, h)

def grow.top.of(+m: List<&2, Nt.Wd>, +r: Sp.Regs, +n: Nat, +pages: Nat, +max: Nat, oks: List<&2, Bool>) ->
  {Nt.State.grow.if(False{}, n, m, Sp.Regs.words(r), pages, max, oks) == Nt.Made{Nt.Wd.none{}, Hp.State.of(m, r, Hp.Eng{pages, max, oks})} : Nt.Made}:
  match oks:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# its limit is reached
def grow.top(+m: List<&2, Nt.Wd>, +r: Sp.Regs, +n: Nat, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, lt: Sp.Le(1n+max, Nat.add(n, pages))) ->
  {Nt.State.grow(Hp.State.of(m, r, Hp.Eng{pages, max, oks}), n) == Nt.Made{Nt.Wd.none{}, Hp.State.of(m, r, Hp.Eng{pages, max, oks})} : Nt.Made}:
  %Equal.sym(Bool, Nat.is_le(Nat.add(n, pages), max), False{}, not.le(Nat.add(n, pages), max, lt)) : {Nt.State.grow.if(_, n, m, Sp.Regs.words(r), pages, max, oks) == Nt.Made{Nt.Wd.none{}, Hp.State.of(m, r, Hp.Eng{pages, max, oks})} : Nt.Made}
  grow.top.of(m, r, n, pages, max, oks)

# it says no
def grow.no(+m: List<&2, Nt.Wd>, +r: Sp.Regs, +n: Nat, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, le: Sp.Le(Nat.add(n, pages), max)) ->
  {Nt.State.grow(Hp.State.of(m, r, Hp.Eng{pages, max, Con{False{}, oks}}), n) == Nt.Made{Nt.Wd.none{}, Hp.State.of(m, r, Hp.Eng{pages, max, oks})} : Nt.Made}:
  %Equal.sym(Bool, Nat.is_le(Nat.add(n, pages), max), True{}, le) : {Nt.State.grow.if(_, n, m, Sp.Regs.words(r), pages, max, Con{False{}, oks}) == Nt.Made{Nt.Wd.none{}, Hp.State.of(m, r, Hp.Eng{pages, max, oks})} : Nt.Made}
  {==}

# all that it can do with one for n pages. Its next answers are oks2 then
def Tries(+n: Nat, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +oks2: List<&2, Bool>, +m: List<&2, Nt.Wd>, +r: Sp.Regs) -> Data:
  Sp.Alt(Sp.And(Sp.Le(Nat.add(n, pages), max), {Nt.State.grow(Hp.State.of(m, r, Hp.Eng{pages, max, oks}), n) == Nt.Made{Nt.Wd.num{pages}, Hp.State.of(m, r, Hp.Eng{Nat.add(n, pages), max, oks2})} : Nt.Made}),
    Sp.And(Sp.Alt({Sp.Answers.refuse(oks) == True{} : Bool}, Sp.Le(1n+max, Nat.add(n, pages))), {Nt.State.grow(Hp.State.of(m, r, Hp.Eng{pages, max, oks}), n) == Nt.Made{Nt.Wd.none{}, Hp.State.of(m, r, Hp.Eng{pages, max, oks2})} : Nt.Made}))

def Tried(+n: Nat, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +m: List<&2, Nt.Wd>, +r: Sp.Regs) -> Data:
  Hp.Ex(List<&2, Bool>, ks => Hp.Ex(List<&2, Bool>, oks2 => Sp.And({oks == Oks.app(ks, oks2) : List<&2, Bool>}, Tries(n, pages, max, oks, oks2, m, r))))

def tried(+n: Nat, +pages: Nat, +max: Nat, oks: List<&2, Bool>, +m: List<&2, Nt.Wd>, +r: Sp.Regs, p: Sp.Alt(Sp.Le(Nat.add(n, pages), max), Sp.Le(1n+max, Nat.add(n, pages)))) -> Tried(n, pages, max, oks, m, r):
  match oks p:
    case +oks0 Inr{+t}:
      (Nil{}, (oks0, ({==}, Inr{(Inr{t}, grow.top(m, r, n, pages, max, oks0, t))})))
    case Nil{} Inl{+t}:
      (Nil{}, (Nil{}, ({==}, Inl{(t, grow.yes(m, r, n, pages, max, t, Nil{}, Nil{}, Inl{({==}, {==})}))})))
    case Con{True{}, +rest} Inl{+t}:
      ([True{}], (rest, ({==}, Inl{(t, grow.yes(m, r, n, pages, max, t, Con{True{}, rest}, rest, Inr{{==}}))})))
    case Con{False{}, +rest} Inl{+t}:
      ([False{}], (rest, ({==}, Inr{(Inl{{==}}, grow.no(m, r, n, pages, max, rest, t))})))

def fuel.up(+q: Nat, +pages: Nat, +n: Nat, +max: Nat, +some: Sp.Le(1n, n), +fuel: Sp.Le(2n+max, 1n+Nat.add(q, pages))) -> Sp.Le(2n+max, Nat.add(q, Nat.add(n, pages))):
  L.lin([q, pages, n, max], L.P{L.C{2n}, L.V{3n}}, L.P{L.V{0n}, L.P{L.V{2n}, L.V{1n}}}, [L.F{L.P{L.C{2n}, L.V{3n}}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}}, L.F{L.C{1n}, L.V{2n}}], (fuel, (some, Unit{})), {==})

# the registers after a grow of n pages
def Up(+n: Nat, +r: Sp.Regs) -> Sp.Regs:
  Hp.Regs.ended(r, Nat.add(Nat.mul(n, Nt.Page.words()), Sp.Regs.end(r)))

# the rounds after it
def Again(+q: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +pages: Nat, +max: Nat) -> Type:
  @+n: Nat -> @+oks2: List<&2, Bool> -> @+some: Sp.Le(1n, n) -> @+t: Sp.Le(Nat.add(n, pages), max) -> Ensured(y, q, e, m, Up(n, r), Hp.Eng{Nat.add(n, pages), max, oks2}, fs)

def again(+q: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +ks: List<&2, Bool>, +n: Nat, +oks2: List<&2, Bool>, +ek: {oks == Oks.app(ks, oks2) : List<&2, Bool>},
  run: {Ensure(1n+q, e, m, r, Hp.Eng{pages, max, oks}, fs) == Next(q, n, e, m, r, pages, max, oks2, fs) : Nt.Res}, s: Ensured(y, q, e, m, Up(n, r), Hp.Eng{Nat.add(n, pages), max, oks2}, fs)) ->
  Ensured(y, 1n+q, e, m, r, Hp.Eng{pages, max, oks}, fs):
  onward(y, q, e, m, r, pages, max, oks, ks, Nat.add(n, pages), oks2, Nat.add(Nat.mul(n, Nt.Page.words()), Sp.Regs.end(r)), fs, L.le.up(n, pages), ek, L.le.up(Nat.mul(n, Nt.Page.words()), Sp.Regs.end(r)), run, s)

def two.apps(+ks: List<&2, Bool>, +js: List<&2, Bool>, +oks: List<&2, Bool>, +oks1: List<&2, Bool>, +oks2: List<&2, Bool>, e: {oks == Oks.app(ks, oks1) : List<&2, Bool>}, g: {oks1 == Oks.app(js, oks2) : List<&2, Bool>}) -> {oks == Oks.app(Oks.app(ks, js), oks2) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, oks, Oks.app(ks, oks1), Oks.app(Oks.app(ks, js), oks2), e,
    (%Equal.sym(List<&2, Bool>, oks1, Oks.app(js, oks2), g) : {Oks.app(ks, _) == Oks.app(Oks.app(ks, js), oks2) : List<&2, Bool>};
      Equal.sym(List<&2, Bool>, Oks.app(Oks.app(ks, js), oks2), Oks.app(ks, Oks.app(js, oks2)), K.app.assoc(Bool, ks, js, oks2)) : {Oks.app(ks, oks1) == Oks.app(Oks.app(ks, js), oks2) : List<&2, Bool>}))

# after a first try that failed
def second.by(+q: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.ensure()}) == Some{Rt.Fun.ensure(y)} : Maybe<&2, Nt.Fun>}, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +ks: List<&2, Bool>, +oks1: List<&2, Bool>, +js: List<&2, Bool>, +oks2: List<&2, Bool>, +ek: {oks == Oks.app(ks, oks1) : List<&2, Bool>}, +ej: {oks1 == Oks.app(js, oks2) : List<&2, Bool>},
  +some: Sp.Le(1n, Rt.Layout.grow(y)), +pg: {Sp.Regs.end(r) == Nat.mul(pages, Nt.Page.words()) : Nat}, +le: Sp.Le(pages, max), +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +h: Sp.Le(1n+Sp.Regs.end(r), e), +no: {Nt.State.grow(Hp.State.of(m, r, Hp.Eng{pages, max, oks}), Rt.Layout.leap(y)) == Nt.Made{Nt.Wd.none{}, Hp.State.of(m, r, Hp.Eng{pages, max, oks1})} : Nt.Made}, +u: Tries(Rt.Layout.grow(y), pages, max, oks1, oks2, m, r), next: Again(q, y, fs, e, m, r, pages, max)) -> Ensured(y, 1n+q, e, m, r, Hp.Eng{pages, max, oks}, fs):
  match u:
    case Inl{Tuple{+t1, +yes}}:
      again(q, y, fs, e, m, r, pages, max, oks, Oks.app(ks, js), Rt.Layout.grow(y), oks2, two.apps(ks, js, oks, oks1, oks2, ek, ej),
        round(q, y, fs, found, e, m, r, Hp.Eng{pages, max, oks}, Next(q, Rt.Layout.grow(y), e, m, r, pages, max, oks2, fs), h,
          first.no(q, y, fs, e, m, r, pages, max, oks, oks1, Next(q, Rt.Layout.grow(y), e, m, r, pages, max, oks2, fs), no, second.yes(q, y, fs, e, m, r, pages, max, oks1, oks2, pg, t1, most, yes))),
        next(Rt.Layout.grow(y), oks2, some, t1))
    case Inr{Tuple{+why, +no2}}:
      +res = {Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, r, Hp.Eng{pages, max, oks2})} : Nt.Res}
      round.none(q, y, fs, e, m, r, pages, max, oks, Oks.app(ks, js), oks2, two.apps(ks, js, oks, oks1, oks2, ek, ej), pg, le, h, stopped.back(y, pages, max, oks, ks, pages, oks1, Hp.Eng{pages, max, oks2}, ek, why),
        round(q, y, fs, found, e, m, r, Hp.Eng{pages, max, oks}, res, h, first.no(q, y, fs, e, m, r, pages, max, oks, oks1, res, no, second.no(q, y, fs, e, m, r, pages, max, oks1, oks2, no2))))

def ensure.second(+q: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.ensure()}) == Some{Rt.Fun.ensure(y)} : Maybe<&2, Nt.Fun>}, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +ks: List<&2, Bool>, +oks1: List<&2, Bool>, +ek: {oks == Oks.app(ks, oks1) : List<&2, Bool>}, +some: Sp.Le(1n, Rt.Layout.grow(y)),
  +pg: {Sp.Regs.end(r) == Nat.mul(pages, Nt.Page.words()) : Nat}, +le: Sp.Le(pages, max), +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +h: Sp.Le(1n+Sp.Regs.end(r), e), +no: {Nt.State.grow(Hp.State.of(m, r, Hp.Eng{pages, max, oks}), Rt.Layout.leap(y)) == Nt.Made{Nt.Wd.none{}, Hp.State.of(m, r, Hp.Eng{pages, max, oks1})} : Nt.Made}, t: Tried(Rt.Layout.grow(y), pages, max, oks1, m, r), next: Again(q, y, fs, e, m, r, pages, max)) -> Ensured(y, 1n+q, e, m, r, Hp.Eng{pages, max, oks}, fs):
  (+js, (+oks2, (+ej, u))) = t
  second.by(q, y, fs, found, e, m, r, pages, max, oks, ks, oks1, js, oks2, ek, ej, some, pg, le, most, h, no, u, next)

def first.by(+q: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.ensure()}) == Some{Rt.Fun.ensure(y)} : Maybe<&2, Nt.Fun>}, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +ks: List<&2, Bool>, +oks1: List<&2, Bool>, +ek: {oks == Oks.app(ks, oks1) : List<&2, Bool>}, +some: Sp.Le(1n, Rt.Layout.grow(y)), +pg: {Sp.Regs.end(r) == Nat.mul(pages, Nt.Page.words()) : Nat}, +le: Sp.Le(pages, max), +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +h: Sp.Le(1n+Sp.Regs.end(r), e), +u: Tries(Rt.Layout.leap(y), pages, max, oks, oks1, m, r), next: Again(q, y, fs, e, m, r, pages, max)) ->
  Ensured(y, 1n+q, e, m, r, Hp.Eng{pages, max, oks}, fs):
  match u:
    case Inl{Tuple{+t1, +yes}}:
      +n = Rt.Layout.leap(y)
      again(q, y, fs, e, m, r, pages, max, oks, ks, n, oks1, ek,
        round(q, y, fs, found, e, m, r, Hp.Eng{pages, max, oks}, Next(q, n, e, m, r, pages, max, oks1, fs), h, first.yes(q, y, fs, e, m, r, pages, max, oks, oks1, pg, t1, most, yes)),
        next(n, oks1, K.le.trans(1n, Rt.Layout.grow(y), n, some, K.le.add(Rt.Layout.grow(y), Nat.mul(Rt.Layout.extra(y), Rt.Layout.grow(y)))), t1))
    case Inr{Tuple{_, +no}}:
      ensure.second(q, y, fs, found, e, m, r, pages, max, oks, ks, oks1, ek, some, pg, le, most, h, no, tried(Rt.Layout.grow(y), pages, max, oks1, m, r, M.le.or(Nat.add(Rt.Layout.grow(y), pages), max)), next)

def ensure.first(+q: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.ensure()}) == Some{Rt.Fun.ensure(y)} : Maybe<&2, Nt.Fun>}, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +some: Sp.Le(1n, Rt.Layout.grow(y)), +pg: {Sp.Regs.end(r) == Nat.mul(pages, Nt.Page.words()) : Nat}, +le: Sp.Le(pages, max), +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +h: Sp.Le(1n+Sp.Regs.end(r), e), t: Tried(Rt.Layout.leap(y), pages, max, oks, m, r), next: Again(q, y, fs, e, m, r, pages, max)) ->
  Ensured(y, 1n+q, e, m, r, Hp.Eng{pages, max, oks}, fs):
  (+ks, (+oks1, (+ek, u))) = t
  first.by(q, y, fs, found, e, m, r, pages, max, oks, ks, oks1, ek, some, pg, le, most, h, u, next)

# with a step for each page that the memory may still get, and two more, Rt.ensure ends
def ensure.run(k: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.ensure()}) == Some{Rt.Fun.ensure(y)} : Maybe<&2, Nt.Fun>}, +some: Sp.Le(1n, Rt.Layout.grow(y)), +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +pages: Nat, +max: Nat,
  o: Sp.Alt(Sp.Le(e, Sp.Regs.end(r)), Sp.Le(1n+Sp.Regs.end(r), e)), +oks: List<&2, Bool>,
  +pg: {Sp.Regs.end(r) == Nat.mul(pages, Nt.Page.words()) : Nat}, +le: Sp.Le(pages, max), +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +fuel: Sp.Le(2n+max, Nat.add(k, pages))) -> Ensured(y, k, e, m, r, Hp.Eng{pages, max, oks}, fs):
  match k o:
    case 0n _:
      K.ff(Ensured(y, 0n, e, m, r, Hp.Eng{pages, max, oks}, fs), Se.no.both({False{} == True{} : Bool}, 1n+max, pages, fuel, K.le.succ(pages, max, le)))
    case 1n+(+q) Inl{h}:
      round.done(q, y, fs, found, e, m, r, Hp.Eng{pages, max, oks}, pg, le, h)
    case 1n+(+q) Inr{+h}:
      ensure.first(q, y, fs, found, e, m, r, pages, max, oks, some, pg, le, most, h, tried(Rt.Layout.leap(y), pages, max, oks, m, r, M.le.or(Nat.add(Rt.Layout.leap(y), pages), max)),
        +n => +oks2 => +some2 => +t => ensure.run(q, y, fs, found, some, e, m, Up(n, r), Nat.add(n, pages), max, M.le.or(e, Sp.Regs.end(Up(n, r))), oks2,
          Equal.trans(Nat, Sp.Regs.end(Up(n, r)), Nat.add(Nat.mul(n, Nt.Page.words()), Sp.Regs.end(r)), Nat.mul(Nat.add(n, pages), Nt.Page.words()), ended.end(r, Nat.add(Nat.mul(n, Nt.Page.words()), Sp.Regs.end(r))), end.up(n, Sp.Regs.end(r), pages, pg)), t, most, fuel.up(q, pages, n, max, some2, fuel)))

def cap.of(g: Hp.Eng, +end: Nat, ok: Engine(g), pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}) -> Ft.Cap(Sp.Pages.most(), end):
  match g ok:
    case Hp.Eng{+pages, +max, _} Tuple{le, most}:
      cap.up(pages, end, max, pg, le, most)
