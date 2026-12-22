# collector: Rt.ensure
# ====================

import Base
import ../../shared/wasm/kit.bend as K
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

# the engine gives no more memory: its next answers are oks2
def round.none(+q: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.ensure()}) == Some{Rt.Fun.ensure(y)} : Maybe<&2, Nt.Fun>}, +e: Nat, +m: List<&2, Nt.Wd>, r: Sp.Regs,
  +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +ks: List<&2, Bool>, +oks2: List<&2, Bool>, +ek: {oks == Oks.app(ks, oks2) : List<&2, Bool>},
  +pg: {Sp.Regs.end(r) == Nat.mul(pages, Nt.Page.words()) : Nat}, +le: Sp.Le(pages, max), +lt: Sp.Le(1n+Sp.Regs.end(r), e), +why: Stopped(y, Hp.Eng{pages, max, oks}, Hp.Eng{pages, max, oks2}),
  +grow: {Nt.State.grow(Hp.State.of(m, r, Hp.Eng{pages, max, oks}), Rt.Layout.grow(y)) == Nt.Made{Nt.Wd.none{}, Hp.State.of(m, r, Hp.Eng{pages, max, oks2})} : Nt.Made}) -> Ensured(y, 1n+q, e, m, r, Hp.Eng{pages, max, oks}, fs):
  match r:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next}:
      +r0 = {Sp.Regs{hp, lim, from, to, top, full, end, next} : Sp.Regs}
      +h = {Hp.Eng{pages, max, oks2} : Hp.Eng}
      (h, (end, (False{}, (D.fun.run(Rt.Fun.ensure(y), q, [Nt.Wd.adr{e}], Hp.State.of(m, r0, Hp.Eng{pages, max, oks}), fs, Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, r0, h)}, found, {==},
          Inl{(O.lt.yes(end, e, lt), (Rt.Layout.grow(y), (Nt.Wd.none{}, (Hp.State.of(m, r0, h), ({==}, (grow, Inl{({==}, (Nt.Wd.none{}, ({==}, {==})))}))))))}),
        (pg, (({==}, (K.le.refl(pages), (le, (ks, ek)))), (K.le.refl(end), Inr{({==}, (lt, why))})))))))

# the memory after a grow
def end.up(+y: Rt.Layout, +end: Nat, +pages: Nat, pg: {end == Nat.mul(pages, Nt.Page.words()) : Nat}) ->
  {Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), end) == Nat.mul(Nat.add(Rt.Layout.grow(y), pages), Nt.Page.words()) : Nat}:
  %Equal.sym(Nat, end, Nat.mul(pages, Nt.Page.words()), pg) : {Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), _) == Nat.mul(Nat.add(Rt.Layout.grow(y), pages), Nt.Page.words()) : Nat}
  Equal.sym(Nat, Nat.mul(Nat.add(Rt.Layout.grow(y), pages), Nt.Page.words()), Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), Nat.mul(pages, Nt.Page.words())), L.mul.add(Rt.Layout.grow(y), pages, Nt.Page.words()))

def cap.up(+n: Nat, +end: Nat, +max: Nat, e: {end == Nat.mul(n, Nt.Page.words()) : Nat}, +le: Sp.Le(n, max), +most: Sp.Le(max, U32.to_nat(Sp.Pages.most()))) -> Ft.Cap(Sp.Pages.most(), end):
  %Equal.sym(Nat, end, Nat.mul(n, Nt.Page.words()), e) : Ft.Cap(Sp.Pages.most(), _)
  Ft.cap.of(Sp.Pages.most(), n, L.tr(n, max, U32.to_nat(Sp.Pages.most()), le, most))

# the engine grants the grow: then the next round
def round.more(+q: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.ensure()}) == Some{Rt.Fun.ensure(y)} : Maybe<&2, Nt.Fun>}, +e: Nat, +m: List<&2, Nt.Wd>, r: Sp.Regs,
  +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +oks2: List<&2, Bool>, +pg: {Sp.Regs.end(r) == Nat.mul(pages, Nt.Page.words()) : Nat}, +le: Sp.Le(Nat.add(Rt.Layout.grow(y), pages), max), +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +lt: Sp.Le(1n+Sp.Regs.end(r), e),
  +grow: {Nt.State.grow(Hp.State.of(m, r, Hp.Eng{pages, max, oks}), Rt.Layout.grow(y)) == Nt.Made{Nt.Wd.num{pages}, Hp.State.of(m, r, Hp.Eng{Nat.add(Rt.Layout.grow(y), pages), max, oks2})} : Nt.Made}) ->
  {Ensure(1n+q, e, m, r, Hp.Eng{pages, max, oks}, fs) == Ensure(q, e, m, Hp.Regs.ended(r, Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), Sp.Regs.end(r))), Hp.Eng{Nat.add(Rt.Layout.grow(y), pages), max, oks2}, fs) : Nt.Res}:
  match r:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next}:
      +r0 = {Sp.Regs{hp, lim, from, to, top, full, end, next} : Sp.Regs}
      +end2 = Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), end)
      +r2 = {Sp.Regs{hp, lim, from, to, top, full, end2, next} : Sp.Regs}
      +h = {Hp.Eng{Nat.add(Rt.Layout.grow(y), pages), max, oks2} : Hp.Eng}
      D.fun.run(Rt.Fun.ensure(y), q, [Nt.Wd.adr{e}], Hp.State.of(m, r0, Hp.Eng{pages, max, oks}), fs, Ensure(q, e, m, r2, h, fs), found, {==},
        Inl{(O.lt.yes(end, e, lt), (Rt.Layout.grow(y), (Nt.Wd.num{pages}, (Hp.State.of(m, r0, h), ({==}, (grow, Inr{({==},
          (Nt.Wd.adr{end2}, (O.plus(end, Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), Ft.below(end2, end2, cap.up(Nat.add(Rt.Layout.grow(y), pages), end2, max, end.up(y, end, pages, pg), le, most), K.le.refl(end2))),
            ([Nt.Wd.adr{e}], ({==}, {==})))))}))))))})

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

def stopped.back(+y: Rt.Layout, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +n: Nat, +oks2: List<&2, Bool>, +h: Hp.Eng, rf: {Sp.Answers.refuse(oks) == Sp.Answers.refuse(oks2) : Bool}, s: Stopped(y, Hp.Eng{n, max, oks2}, h)) -> Stopped(y, Hp.Eng{pages, max, oks}, h):
  match s:
    case Inl{e}:
      Inl{Equal.trans(Bool, Sp.Answers.refuse(oks), Sp.Answers.refuse(oks2), True{}, rf, e)}
    case Inr{e}:
      Inr{e}

def Reached(+y: Rt.Layout, +e: Nat, +end: Nat, +ok: Bool, +g: Hp.Eng, +h: Hp.Eng) -> Data:
  Sp.Alt(Sp.And({ok == True{} : Bool}, Sp.Le(e, end)), Sp.And({ok == False{} : Bool}, Sp.And(Sp.Le(1n+end, e), Stopped(y, g, h))))

def alt.back(+y: Rt.Layout, +e: Nat, +end: Nat, +ok: Bool, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +n: Nat, +oks2: List<&2, Bool>, +h: Hp.Eng, rf: {Sp.Answers.refuse(oks) == Sp.Answers.refuse(oks2) : Bool}, a: Reached(y, e, end, ok, Hp.Eng{n, max, oks2}, h)) ->
  Reached(y, e, end, ok, Hp.Eng{pages, max, oks}, h):
  match a:
    case Inl{b}:
      Inl{b}
    case Inr{(b, (c, d))}:
      Inr{(b, (c, stopped.back(y, pages, max, oks, n, oks2, h, rf, d)))}

def onward(+y: Rt.Layout, +q: Nat, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +ks: List<&2, Bool>, +n: Nat, +oks2: List<&2, Bool>, +end2: Nat, +fs: List<&2, Nt.Fun>,
  +le: Sp.Le(pages, n), +ek: {oks == Oks.app(ks, oks2) : List<&2, Bool>}, +rf: {Sp.Answers.refuse(oks) == Sp.Answers.refuse(oks2) : Bool}, +up: Sp.Le(Sp.Regs.end(r), end2),
  +step: {Ensure(1n+q, e, m, r, Hp.Eng{pages, max, oks}, fs) == Ensure(q, e, m, Hp.Regs.ended(r, end2), Hp.Eng{n, max, oks2}, fs) : Nt.Res}, s: Ensured(y, q, e, m, Hp.Regs.ended(r, end2), Hp.Eng{n, max, oks2}, fs)) ->
  Ensured(y, 1n+q, e, m, r, Hp.Eng{pages, max, oks}, fs):
  (+h, (+end3, (+ok, (run, (pg, (g, (+up2, alt))))))) = s
  (h, (end3, (ok, (Equal.trans(Nt.Res, Ensure(1n+q, e, m, r, Hp.Eng{pages, max, oks}, fs), Ensure(q, e, m, Hp.Regs.ended(r, end2), Hp.Eng{n, max, oks2}, fs), Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end3), h)}, step,
      (%ended.twice(r, end2, end3) : {Ensure(q, e, m, Hp.Regs.ended(r, end2), Hp.Eng{n, max, oks2}, fs) == Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, _, h)} : Nt.Res}; run
        : {Ensure(q, e, m, Hp.Regs.ended(r, end2), Hp.Eng{n, max, oks2}, fs) == Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end3), h)} : Nt.Res})),
    (pg, (grown.trans(pages, max, oks, ks, n, oks2, h, le, ek, g),
      (K.le.trans(Sp.Regs.end(r), end2, end3, up, (%ended.end(r, end2) : Sp.Le(_, end3); up2 : Sp.Le(end2, end3))), alt.back(y, e, end3, ok, pages, max, oks, n, oks2, h, rf, alt))))))))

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

def fuel.up(+q: Nat, +pages: Nat, +n: Nat, +max: Nat, +some: Sp.Le(1n, n), +fuel: Sp.Le(2n+max, 1n+Nat.add(q, pages))) -> Sp.Le(2n+max, Nat.add(q, Nat.add(n, pages))):
  L.lin([q, pages, n, max], L.P{L.C{2n}, L.V{3n}}, L.P{L.V{0n}, L.P{L.V{2n}, L.V{1n}}}, [L.F{L.P{L.C{2n}, L.V{3n}}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}}, L.F{L.C{1n}, L.V{2n}}], (fuel, (some, Unit{})), {==})

# with a step for each page that the memory may still get, and two more, Rt.ensure ends
def ensure.run(k: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.ensure()}) == Some{Rt.Fun.ensure(y)} : Maybe<&2, Nt.Fun>}, +some: Sp.Le(1n, Rt.Layout.grow(y)), +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +pages: Nat, +max: Nat,
  o: Sp.Alt(Sp.Le(e, Sp.Regs.end(r)), Sp.Le(1n+Sp.Regs.end(r), e)), p: Sp.Alt(Sp.Le(Nat.add(Rt.Layout.grow(y), pages), max), Sp.Le(1n+max, Nat.add(Rt.Layout.grow(y), pages))), oks: List<&2, Bool>,
  +pg: {Sp.Regs.end(r) == Nat.mul(pages, Nt.Page.words()) : Nat}, +le: Sp.Le(pages, max), +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +fuel: Sp.Le(2n+max, Nat.add(k, pages))) -> Ensured(y, k, e, m, r, Hp.Eng{pages, max, oks}, fs):
  match k o p oks:
    case 0n _ _ +oks0:
      K.ff(Ensured(y, 0n, e, m, r, Hp.Eng{pages, max, oks0}, fs), Se.no.both({False{} == True{} : Bool}, 1n+max, pages, fuel, K.le.succ(pages, max, le)))
    case 1n+(+q) Inl{h} _ +oks0:
      round.done(q, y, fs, found, e, m, r, Hp.Eng{pages, max, oks0}, pg, le, h)
    case 1n+(+q) Inr{+h} Inr{+t} +oks0:
      round.none(q, y, fs, found, e, m, r, pages, max, oks0, Nil{}, oks0, {==}, pg, le, h, Inr{t}, grow.top(m, r, Rt.Layout.grow(y), pages, max, oks0, t))
    case 1n+(+q) Inr{+h} Inl{+t} Con{False{}, +rest}:
      round.none(q, y, fs, found, e, m, r, pages, max, Con{False{}, rest}, [False{}], rest, {==}, pg, le, h, Inl{{==}}, grow.no(m, r, Rt.Layout.grow(y), pages, max, rest, t))
    case 1n+(+q) Inr{+h} Inl{+t} Con{True{}, +rest}:
      +n = Nat.add(Rt.Layout.grow(y), pages)
      +end = Sp.Regs.end(r)
      +end2 = Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), end)
      +r2 = Hp.Regs.ended(r, end2)
      +ee = ended.end(r, end2)
      onward(y, q, e, m, r, pages, max, Con{True{}, rest}, [True{}], n, rest, end2, fs, L.le.up(Rt.Layout.grow(y), pages), {==}, {==}, L.le.up(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), end),
        round.more(q, y, fs, found, e, m, r, pages, max, Con{True{}, rest}, rest, pg, t, most, h, grow.yes(m, r, Rt.Layout.grow(y), pages, max, t, Con{True{}, rest}, rest, Inr{{==}})),
        ensure.run(q, y, fs, found, some, e, m, r2, n, max, M.le.or(e, Sp.Regs.end(r2)), M.le.or(Nat.add(Rt.Layout.grow(y), n), max), rest, Equal.trans(Nat, Sp.Regs.end(r2), end2, Nat.mul(n, Nt.Page.words()), ee, end.up(y, end, pages, pg)), t, most,
          fuel.up(q, pages, Rt.Layout.grow(y), max, some, fuel)))
    case 1n+(+q) Inr{+h} Inl{+t} Nil{}:
      +n = Nat.add(Rt.Layout.grow(y), pages)
      +end = Sp.Regs.end(r)
      +end2 = Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), end)
      +r2 = Hp.Regs.ended(r, end2)
      +ee = ended.end(r, end2)
      onward(y, q, e, m, r, pages, max, Nil{}, Nil{}, n, Nil{}, end2, fs, L.le.up(Rt.Layout.grow(y), pages), {==}, {==}, L.le.up(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), end),
        round.more(q, y, fs, found, e, m, r, pages, max, Nil{}, Nil{}, pg, t, most, h, grow.yes(m, r, Rt.Layout.grow(y), pages, max, t, Nil{}, Nil{}, Inl{({==}, {==})})),
        ensure.run(q, y, fs, found, some, e, m, r2, n, max, M.le.or(e, Sp.Regs.end(r2)), M.le.or(Nat.add(Rt.Layout.grow(y), n), max), Nil{}, Equal.trans(Nat, Sp.Regs.end(r2), end2, Nat.mul(n, Nt.Page.words()), ee, end.up(y, end, pages, pg)), t, most,
          fuel.up(q, pages, Rt.Layout.grow(y), max, some, fuel)))

def cap.of(g: Hp.Eng, +end: Nat, ok: Engine(g), pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}) -> Ft.Cap(Sp.Pages.most(), end):
  match g ok:
    case Hp.Eng{+pages, +max, _} Tuple{le, most}:
      cap.up(pages, end, max, pg, le, most)
