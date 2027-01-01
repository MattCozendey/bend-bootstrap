# gc_ensure.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ./plain_gc_spec.bend as Sp0
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ../../../../../Compiler/Runtime/proofs/gc_ensure.bend as Me0
import ./plain_gc_does.bend as D0
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../../Compiler/Runtime/proofs/gc_sim.bend as Se

def Ensure(+own9: Gv9.Low, +k: Nat, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], Hp.State.of(m, r, g), fs)

def Ensured(+own9: Gv9.Low, +y: Rt.Layout, +k: Nat, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Hp.Eng, h => Hp.Ex(Nat, end => Hp.Ex(Bool, ok => Sp.And({Ensure(own9, k, e, m, r, g, fs) == Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end), h)} : Nt.Res},
    Sp.And({end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, Sp.And(Me0.Grown(g, h), Sp.And(Sp.Le(Sp.Regs.end(r), end),
      Sp.Alt(Sp.And({ok == True{} : Bool}, Sp.Le(e, end)), Sp.And({ok == False{} : Bool}, Sp.And(Sp.Le(1n+end, e), Me0.Stopped(y, g, h)))))))))))

def round.done(+own9: Gv9.Low, +q: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.ensure()}) == Some{Rt.Fun.ensure(y)} : Maybe<&2, Nt.Fun>}, +e: Nat, +m: List<&2, Nt.Wd>, r: Sp.Regs, +g: Hp.Eng,
  +pg: {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Sp.Le(Hp.Eng.pages(g), Hp.Eng.max(g)), +h: Sp.Le(e, Sp.Regs.end(r))) -> Ensured(own9, y, 1n+q, e, m, r, g, fs):
  match r:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next}:
      +r0 = {Sp.Regs{hp, lim, from, to, top, full, end, next} : Sp.Regs}
      (g, (end, (True{}, (D0.fun.run(own9, Rt.Fun.ensure(y), q, [Nt.Wd.adr{e}], Hp.State.of(m, r0, g), fs, Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m, r0, g)}, found, {==}, Inr{(O.lt.no(end, e, h), (Nt.Wd.num{0n}, ({==}, {==})))}, {==}),
        (pg, (Me0.grown.refl(g, le), (K.le.refl(end), Inl{({==}, h)})))))))

def Next(+own9: Gv9.Low, +q: Nat, +n: Nat, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +pages: Nat, +max: Nat, +oks2: List<&2, Bool>, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Ensure(own9, q, e, m, Hp.Regs.ended(r, Nat.add(Nat.mul(n, Nt.Page.words()), Sp.Regs.end(r))), Hp.Eng{Nat.add(n, pages), max, oks2}, fs)

def first.yes(+own9: Gv9.Low, +q: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +e: Nat, +m: List<&2, Nt.Wd>, r: Sp.Regs, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +oks2: List<&2, Bool>,
  +pg: {Sp.Regs.end(r) == Nat.mul(pages, Nt.Page.words()) : Nat}, +le: Sp.Le(Nat.add(Rt.Layout.leap(y), pages), max), +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +grow: {Nt.State.grow(Hp.State.of(m, r, Hp.Eng{pages, max, oks}), Rt.Layout.leap(y)) == Nt.Made{Nt.Wd.num{pages}, Hp.State.of(m, r, Hp.Eng{Nat.add(Rt.Layout.leap(y), pages), max, oks2})} : Nt.Made}) ->
  D0.Does(own9, Me0.First(y), q, [Nt.Wd.adr{e}], Hp.State.of(m, r, Hp.Eng{pages, max, oks}), fs, Next(own9, q, Rt.Layout.leap(y), e, m, r, pages, max, oks2, fs)):
  match r:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next}:
      +r0 = {Sp.Regs{hp, lim, from, to, top, full, end, next} : Sp.Regs}
      +end2 = Nat.add(Nat.mul(Rt.Layout.leap(y), Nt.Page.words()), end)
      (Rt.Layout.leap(y), (Nt.Wd.num{pages}, (Hp.State.of(m, r0, Hp.Eng{Nat.add(Rt.Layout.leap(y), pages), max, oks2}), ({==}, (grow, Inr{({==},
        (Nt.Wd.adr{end2}, (O.plus(end, Nat.mul(Rt.Layout.leap(y), Nt.Page.words()), Ft.below(end2, end2, Me0.cap.up(Nat.add(Rt.Layout.leap(y), pages), end2, max, Me0.end.up(Rt.Layout.leap(y), end, pages, pg), le, most), K.le.refl(end2))),
          ([Nt.Wd.adr{e}], ({==}, {==})))))})))))

def second.yes(+own9: Gv9.Low, +q: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +e: Nat, +m: List<&2, Nt.Wd>, r: Sp.Regs, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +oks2: List<&2, Bool>,
  +pg: {Sp.Regs.end(r) == Nat.mul(pages, Nt.Page.words()) : Nat}, +le: Sp.Le(Nat.add(Rt.Layout.grow(y), pages), max), +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +grow: {Nt.State.grow(Hp.State.of(m, r, Hp.Eng{pages, max, oks}), Rt.Layout.grow(y)) == Nt.Made{Nt.Wd.num{pages}, Hp.State.of(m, r, Hp.Eng{Nat.add(Rt.Layout.grow(y), pages), max, oks2})} : Nt.Made}) ->
  D0.Does(own9, Me0.Second(y), q, [Nt.Wd.adr{e}, Nt.Wd.none{}], Hp.State.of(m, r, Hp.Eng{pages, max, oks}), fs, Next(own9, q, Rt.Layout.grow(y), e, m, r, pages, max, oks2, fs)):
  match r:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next}:
      +r0 = {Sp.Regs{hp, lim, from, to, top, full, end, next} : Sp.Regs}
      +end2 = Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), end)
      (Rt.Layout.grow(y), (Nt.Wd.num{pages}, (Hp.State.of(m, r0, Hp.Eng{Nat.add(Rt.Layout.grow(y), pages), max, oks2}), ({==}, (grow, Inr{({==},
        (Nt.Wd.adr{end2}, (O.plus(end, Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), Ft.below(end2, end2, Me0.cap.up(Nat.add(Rt.Layout.grow(y), pages), end2, max, Me0.end.up(Rt.Layout.grow(y), end, pages, pg), le, most), K.le.refl(end2))),
          ([Nt.Wd.adr{e}], ({==}, {==})))))})))))

def first.no(+own9: Gv9.Low, +q: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +oks1: List<&2, Bool>, +res: Nt.Res, +grow: {Nt.State.grow(Hp.State.of(m, r, Hp.Eng{pages, max, oks}), Rt.Layout.leap(y)) == Nt.Made{Nt.Wd.none{}, Hp.State.of(m, r, Hp.Eng{pages, max, oks1})} : Nt.Made},
  h: D0.Does(own9, Me0.Second(y), q, [Nt.Wd.adr{e}, Nt.Wd.none{}], Hp.State.of(m, r, Hp.Eng{pages, max, oks1}), fs, res)) -> D0.Does(own9, Me0.First(y), q, [Nt.Wd.adr{e}], Hp.State.of(m, r, Hp.Eng{pages, max, oks}), fs, res):
  (Rt.Layout.leap(y), (Nt.Wd.none{}, (Hp.State.of(m, r, Hp.Eng{pages, max, oks1}), ({==}, (grow, Inl{({==}, h)})))))

def second.no(+own9: Gv9.Low, +q: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +oks2: List<&2, Bool>, +grow: {Nt.State.grow(Hp.State.of(m, r, Hp.Eng{pages, max, oks}), Rt.Layout.grow(y)) == Nt.Made{Nt.Wd.none{}, Hp.State.of(m, r, Hp.Eng{pages, max, oks2})} : Nt.Made}) ->
  D0.Does(own9, Me0.Second(y), q, [Nt.Wd.adr{e}, Nt.Wd.none{}], Hp.State.of(m, r, Hp.Eng{pages, max, oks}), fs, Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, r, Hp.Eng{pages, max, oks2})}):
  (Rt.Layout.grow(y), (Nt.Wd.none{}, (Hp.State.of(m, r, Hp.Eng{pages, max, oks2}), ({==}, (grow, Inl{({==}, (Nt.Wd.none{}, ({==}, {==})))})))))

def round(+own9: Gv9.Low, +q: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.ensure()}) == Some{Rt.Fun.ensure(y)} : Maybe<&2, Nt.Fun>}, +e: Nat, +m: List<&2, Nt.Wd>, r: Sp.Regs, +g: Hp.Eng, +res: Nt.Res,
  +lt: Sp.Le(1n+Sp.Regs.end(r), e), h: D0.Does(own9, Me0.First(y), q, [Nt.Wd.adr{e}], Hp.State.of(m, r, g), fs, res)) -> {Ensure(own9, 1n+q, e, m, r, g, fs) == res : Nt.Res}:
  match r:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next}:
      D0.fun.run(own9, Rt.Fun.ensure(y), q, [Nt.Wd.adr{e}], Hp.State.of(m, Sp.Regs{hp, lim, from, to, top, full, end, next}, g), fs, res, found, {==}, Inl{(O.lt.yes(end, e, lt), h)}, {==})

def round.none(+own9: Gv9.Low, +q: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +ks: List<&2, Bool>, +oks2: List<&2, Bool>, +ek: {oks == Me0.Oks.app(ks, oks2) : List<&2, Bool>},
  +pg: {Sp.Regs.end(r) == Nat.mul(pages, Nt.Page.words()) : Nat}, +le: Sp.Le(pages, max), +lt: Sp.Le(1n+Sp.Regs.end(r), e), +why: Me0.Stopped(y, Hp.Eng{pages, max, oks}, Hp.Eng{pages, max, oks2}),
  run: {Ensure(own9, 1n+q, e, m, r, Hp.Eng{pages, max, oks}, fs) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, r, Hp.Eng{pages, max, oks2})} : Nt.Res}) -> Ensured(own9, y, 1n+q, e, m, r, Hp.Eng{pages, max, oks}, fs):
  +end = Sp.Regs.end(r)
  +h = {Hp.Eng{pages, max, oks2} : Hp.Eng}
  (h, (end, (False{}, ((%Me0.ended.same(r) : {Ensure(own9, 1n+q, e, m, r, Hp.Eng{pages, max, oks}, fs) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, _, h)} : Nt.Res}; run : {Ensure(own9, 1n+q, e, m, r, Hp.Eng{pages, max, oks}, fs) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, Hp.Regs.ended(r, end), h)} : Nt.Res}),
    (pg, (({==}, (K.le.refl(pages), (le, (ks, ek)))), (K.le.refl(end), Inr{({==}, (lt, why))})))))))

def onward(+own9: Gv9.Low, +y: Rt.Layout, +q: Nat, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +ks: List<&2, Bool>, +n: Nat, +oks2: List<&2, Bool>, +end2: Nat, +fs: List<&2, Nt.Fun>,
  +le: Sp.Le(pages, n), +ek: {oks == Me0.Oks.app(ks, oks2) : List<&2, Bool>}, +up: Sp.Le(Sp.Regs.end(r), end2),
  +step: {Ensure(own9, 1n+q, e, m, r, Hp.Eng{pages, max, oks}, fs) == Ensure(own9, q, e, m, Hp.Regs.ended(r, end2), Hp.Eng{n, max, oks2}, fs) : Nt.Res}, s: Ensured(own9, y, q, e, m, Hp.Regs.ended(r, end2), Hp.Eng{n, max, oks2}, fs)) ->
  Ensured(own9, y, 1n+q, e, m, r, Hp.Eng{pages, max, oks}, fs):
  (+h, (+end3, (+ok, (run, (pg, (g, (+up2, alt))))))) = s
  (h, (end3, (ok, (Equal.trans(Nt.Res, Ensure(own9, 1n+q, e, m, r, Hp.Eng{pages, max, oks}, fs), Ensure(own9, q, e, m, Hp.Regs.ended(r, end2), Hp.Eng{n, max, oks2}, fs), Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end3), h)}, step,
      (%Me0.ended.twice(r, end2, end3) : {Ensure(own9, q, e, m, Hp.Regs.ended(r, end2), Hp.Eng{n, max, oks2}, fs) == Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, _, h)} : Nt.Res}; run
        : {Ensure(own9, q, e, m, Hp.Regs.ended(r, end2), Hp.Eng{n, max, oks2}, fs) == Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end3), h)} : Nt.Res})),
    (pg, (Me0.grown.trans(pages, max, oks, ks, n, oks2, h, le, ek, g),
      (K.le.trans(Sp.Regs.end(r), end2, end3, up, (%Me0.ended.end(r, end2) : Sp.Le(_, end3); up2 : Sp.Le(end2, end3))), Me0.alt.back(y, e, end3, ok, pages, max, oks, ks, n, oks2, h, ek, alt))))))))

def Again(+own9: Gv9.Low, +q: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +pages: Nat, +max: Nat) -> Type:
  @+n: Nat -> @+oks2: List<&2, Bool> -> @+some: Sp.Le(1n, n) -> @+t: Sp.Le(Nat.add(n, pages), max) -> Ensured(own9, y, q, e, m, Me0.Up(n, r), Hp.Eng{Nat.add(n, pages), max, oks2}, fs)

def again(+own9: Gv9.Low, +q: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +ks: List<&2, Bool>, +n: Nat, +oks2: List<&2, Bool>, +ek: {oks == Me0.Oks.app(ks, oks2) : List<&2, Bool>},
  run: {Ensure(own9, 1n+q, e, m, r, Hp.Eng{pages, max, oks}, fs) == Next(own9, q, n, e, m, r, pages, max, oks2, fs) : Nt.Res}, s: Ensured(own9, y, q, e, m, Me0.Up(n, r), Hp.Eng{Nat.add(n, pages), max, oks2}, fs)) ->
  Ensured(own9, y, 1n+q, e, m, r, Hp.Eng{pages, max, oks}, fs):
  onward(own9, y, q, e, m, r, pages, max, oks, ks, Nat.add(n, pages), oks2, Nat.add(Nat.mul(n, Nt.Page.words()), Sp.Regs.end(r)), fs, L.le.up(n, pages), ek, L.le.up(Nat.mul(n, Nt.Page.words()), Sp.Regs.end(r)), run, s)

def second.by(+own9: Gv9.Low, +q: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.ensure()}) == Some{Rt.Fun.ensure(y)} : Maybe<&2, Nt.Fun>}, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +ks: List<&2, Bool>, +oks1: List<&2, Bool>, +js: List<&2, Bool>, +oks2: List<&2, Bool>, +ek: {oks == Me0.Oks.app(ks, oks1) : List<&2, Bool>}, +ej: {oks1 == Me0.Oks.app(js, oks2) : List<&2, Bool>},
  +some: Sp.Le(1n, Rt.Layout.grow(y)), +pg: {Sp.Regs.end(r) == Nat.mul(pages, Nt.Page.words()) : Nat}, +le: Sp.Le(pages, max), +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +h: Sp.Le(1n+Sp.Regs.end(r), e), +no: {Nt.State.grow(Hp.State.of(m, r, Hp.Eng{pages, max, oks}), Rt.Layout.leap(y)) == Nt.Made{Nt.Wd.none{}, Hp.State.of(m, r, Hp.Eng{pages, max, oks1})} : Nt.Made}, +u: Me0.Tries(Rt.Layout.grow(y), pages, max, oks1, oks2, m, r), next: Again(own9, q, y, fs, e, m, r, pages, max)) -> Ensured(own9, y, 1n+q, e, m, r, Hp.Eng{pages, max, oks}, fs):
  match u:
    case Inl{Tuple{+t1, +yes}}:
      again(own9, q, y, fs, e, m, r, pages, max, oks, Me0.Oks.app(ks, js), Rt.Layout.grow(y), oks2, Me0.two.apps(ks, js, oks, oks1, oks2, ek, ej),
        round(own9, q, y, fs, found, e, m, r, Hp.Eng{pages, max, oks}, Next(own9, q, Rt.Layout.grow(y), e, m, r, pages, max, oks2, fs), h,
          first.no(own9, q, y, fs, e, m, r, pages, max, oks, oks1, Next(own9, q, Rt.Layout.grow(y), e, m, r, pages, max, oks2, fs), no, second.yes(own9, q, y, fs, e, m, r, pages, max, oks1, oks2, pg, t1, most, yes))),
        next(Rt.Layout.grow(y), oks2, some, t1))
    case Inr{Tuple{+why, +no2}}:
      +res = {Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, r, Hp.Eng{pages, max, oks2})} : Nt.Res}
      round.none(own9, q, y, fs, e, m, r, pages, max, oks, Me0.Oks.app(ks, js), oks2, Me0.two.apps(ks, js, oks, oks1, oks2, ek, ej), pg, le, h, Me0.stopped.back(y, pages, max, oks, ks, pages, oks1, Hp.Eng{pages, max, oks2}, ek, why),
        round(own9, q, y, fs, found, e, m, r, Hp.Eng{pages, max, oks}, res, h, first.no(own9, q, y, fs, e, m, r, pages, max, oks, oks1, res, no, second.no(own9, q, y, fs, e, m, r, pages, max, oks1, oks2, no2))))

def ensure.second(+own9: Gv9.Low, +q: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.ensure()}) == Some{Rt.Fun.ensure(y)} : Maybe<&2, Nt.Fun>}, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +ks: List<&2, Bool>, +oks1: List<&2, Bool>, +ek: {oks == Me0.Oks.app(ks, oks1) : List<&2, Bool>}, +some: Sp.Le(1n, Rt.Layout.grow(y)),
  +pg: {Sp.Regs.end(r) == Nat.mul(pages, Nt.Page.words()) : Nat}, +le: Sp.Le(pages, max), +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +h: Sp.Le(1n+Sp.Regs.end(r), e), +no: {Nt.State.grow(Hp.State.of(m, r, Hp.Eng{pages, max, oks}), Rt.Layout.leap(y)) == Nt.Made{Nt.Wd.none{}, Hp.State.of(m, r, Hp.Eng{pages, max, oks1})} : Nt.Made}, t: Me0.Tried(Rt.Layout.grow(y), pages, max, oks1, m, r), next: Again(own9, q, y, fs, e, m, r, pages, max)) -> Ensured(own9, y, 1n+q, e, m, r, Hp.Eng{pages, max, oks}, fs):
  (+js, (+oks2, (+ej, u))) = t
  second.by(own9, q, y, fs, found, e, m, r, pages, max, oks, ks, oks1, js, oks2, ek, ej, some, pg, le, most, h, no, u, next)

def first.by(+own9: Gv9.Low, +q: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.ensure()}) == Some{Rt.Fun.ensure(y)} : Maybe<&2, Nt.Fun>}, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +ks: List<&2, Bool>, +oks1: List<&2, Bool>, +ek: {oks == Me0.Oks.app(ks, oks1) : List<&2, Bool>}, +some: Sp.Le(1n, Rt.Layout.grow(y)), +pg: {Sp.Regs.end(r) == Nat.mul(pages, Nt.Page.words()) : Nat}, +le: Sp.Le(pages, max), +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +h: Sp.Le(1n+Sp.Regs.end(r), e), +u: Me0.Tries(Rt.Layout.leap(y), pages, max, oks, oks1, m, r), next: Again(own9, q, y, fs, e, m, r, pages, max)) ->
  Ensured(own9, y, 1n+q, e, m, r, Hp.Eng{pages, max, oks}, fs):
  match u:
    case Inl{Tuple{+t1, +yes}}:
      +n = Rt.Layout.leap(y)
      again(own9, q, y, fs, e, m, r, pages, max, oks, ks, n, oks1, ek,
        round(own9, q, y, fs, found, e, m, r, Hp.Eng{pages, max, oks}, Next(own9, q, n, e, m, r, pages, max, oks1, fs), h, first.yes(own9, q, y, fs, e, m, r, pages, max, oks, oks1, pg, t1, most, yes)),
        next(n, oks1, K.le.trans(1n, Rt.Layout.grow(y), n, some, K.le.add(Rt.Layout.grow(y), Nat.mul(Rt.Layout.extra(y), Rt.Layout.grow(y)))), t1))
    case Inr{Tuple{_, +no}}:
      ensure.second(own9, q, y, fs, found, e, m, r, pages, max, oks, ks, oks1, ek, some, pg, le, most, h, no, Me0.tried(Rt.Layout.grow(y), pages, max, oks1, m, r, M.le.or(Nat.add(Rt.Layout.grow(y), pages), max)), next)

def ensure.first(+own9: Gv9.Low, +q: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.ensure()}) == Some{Rt.Fun.ensure(y)} : Maybe<&2, Nt.Fun>}, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +some: Sp.Le(1n, Rt.Layout.grow(y)), +pg: {Sp.Regs.end(r) == Nat.mul(pages, Nt.Page.words()) : Nat}, +le: Sp.Le(pages, max), +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +h: Sp.Le(1n+Sp.Regs.end(r), e), t: Me0.Tried(Rt.Layout.leap(y), pages, max, oks, m, r), next: Again(own9, q, y, fs, e, m, r, pages, max)) ->
  Ensured(own9, y, 1n+q, e, m, r, Hp.Eng{pages, max, oks}, fs):
  (+ks, (+oks1, (+ek, u))) = t
  first.by(own9, q, y, fs, found, e, m, r, pages, max, oks, ks, oks1, ek, some, pg, le, most, h, u, next)

def ensure.run(+own9: Gv9.Low, k: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.ensure()}) == Some{Rt.Fun.ensure(y)} : Maybe<&2, Nt.Fun>}, +some: Sp.Le(1n, Rt.Layout.grow(y)), +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +pages: Nat, +max: Nat,
  o: Sp.Alt(Sp.Le(e, Sp.Regs.end(r)), Sp.Le(1n+Sp.Regs.end(r), e)), +oks: List<&2, Bool>,
  +pg: {Sp.Regs.end(r) == Nat.mul(pages, Nt.Page.words()) : Nat}, +le: Sp.Le(pages, max), +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +fuel: Sp.Le(2n+max, Nat.add(k, pages))) -> Ensured(own9, y, k, e, m, r, Hp.Eng{pages, max, oks}, fs):
  match k o:
    case 0n _:
      K.ff(Ensured(own9, y, 0n, e, m, r, Hp.Eng{pages, max, oks}, fs), Se.no.both({False{} == True{} : Bool}, 1n+max, pages, fuel, K.le.succ(pages, max, le)))
    case 1n+(+q) Inl{h}:
      round.done(own9, q, y, fs, found, e, m, r, Hp.Eng{pages, max, oks}, pg, le, h)
    case 1n+(+q) Inr{+h}:
      ensure.first(own9, q, y, fs, found, e, m, r, pages, max, oks, some, pg, le, most, h, Me0.tried(Rt.Layout.leap(y), pages, max, oks, m, r, M.le.or(Nat.add(Rt.Layout.leap(y), pages), max)),
        +n => +oks2 => +some2 => +t => ensure.run(own9, q, y, fs, found, some, e, m, Me0.Up(n, r), Nat.add(n, pages), max, M.le.or(e, Sp.Regs.end(Me0.Up(n, r))), oks2,
          Equal.trans(Nat, Sp.Regs.end(Me0.Up(n, r)), Nat.add(Nat.mul(n, Nt.Page.words()), Sp.Regs.end(r)), Nat.mul(Nat.add(n, pages), Nt.Page.words()), Me0.ended.end(r, Nat.add(Nat.mul(n, Nt.Page.words()), Sp.Regs.end(r))), Me0.end.up(n, Sp.Regs.end(r), pages, pg)), t, most, Me0.fuel.up(q, pages, n, max, some2, fuel)))
