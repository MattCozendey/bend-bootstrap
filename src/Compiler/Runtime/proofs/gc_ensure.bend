# collector: Rt.ensure
# ====================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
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
      +g = {h : Hp.Eng}
      engine.named(p, m, Hp.Eng.pages(g), Hp.Eng.max(g), {==}, {==}, (le, most))

def most.heap(+p: Nat, +m: Nat, h: Sp.And(Sp.Le(p, m), Sp.Le(m, U32.to_nat(Sp.Pages.most())))) -> Sp.And(Sp.Le(p, m), Sp.Upto(m, Sp.Pages.most())):
  (le, most) = h
  (le, Ft.upto.of(m, Sp.Pages.most(), most))

# the same, as Sp.Heap has it
def engine.heap(+h: Hp.Eng, ok: Engine(h)) -> Sp.And(Sp.Le(Hp.Eng.pages(h), Hp.Eng.max(h)), Sp.Upto(Hp.Eng.max(h), Sp.Pages.most())):
  most.heap(Hp.Eng.pages(h), Hp.Eng.max(h), engine.split(h, ok))

def engine.of(g: Hp.Eng, h: Sp.And(Sp.Le(Hp.Eng.pages(g), Hp.Eng.max(g)), Sp.Le(Hp.Eng.max(g), U32.to_nat(Sp.Pages.most())))) -> Engine(g):
  match g h:
    case Hp.Eng{+p, +m, +a} o:
      +g = {Hp.Eng{p, m, a} : Hp.Eng}
      {\{Tuple: le => most => (le, most); \{}} : @h2: Sp.And(Sp.Le(p, m), Sp.Le(m, U32.to_nat(Sp.Pages.most()))) -> Engine(Hp.Eng{p, m, a})}(engine.named(Hp.Eng.pages(g), Hp.Eng.max(g), p, m, {==}, {==}, o))

def grown.refl(+g: Hp.Eng, +le: Sp.Le(Hp.Eng.pages(g), Hp.Eng.max(g))) -> Grown(g, g):
  ({==}, (K.le.refl(Hp.Eng.pages(g)), (le, (Nil{}, {==}))))

# the memory after a grow
def end.up(+n: Nat, +end: Nat, +pages: Nat, pg: {end == Nat.mul(pages, Nt.Page.words()) : Nat}) -> {Nat.add(Nat.mul(n, Nt.Page.words()), end) == Nat.mul(Nat.add(n, pages), Nt.Page.words()) : Nat}:
  %Equal.sym(Nat, end, Nat.mul(pages, Nt.Page.words()), pg) : {Nat.add(Nat.mul(n, Nt.Page.words()), _) == Nat.mul(Nat.add(n, pages), Nt.Page.words()) : Nat}
  Equal.sym(Nat, Nat.mul(Nat.add(n, pages), Nt.Page.words()), Nat.add(Nat.mul(n, Nt.Page.words()), Nat.mul(pages, Nt.Page.words())), L.mul.add(n, pages, Nt.Page.words()))

def cap.up(+n: Nat, +end: Nat, +max: Nat, e: {end == Nat.mul(n, Nt.Page.words()) : Nat}, +le: Sp.Le(n, max), +most: Sp.Le(max, U32.to_nat(Sp.Pages.most()))) -> Ft.Cap(Sp.Pages.most(), end):
  %Equal.sym(Nat, end, Nat.mul(n, Nt.Page.words()), e) : Ft.Cap(Sp.Pages.most(), _)
  Ft.cap.of(Sp.Pages.most(), n, K.le.trans(n, max, U32.to_nat(Sp.Pages.most()), le, most))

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

# it refuses the first try: then there is a second one
def first.no(+q: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +oks1: List<&2, Bool>, +res: Nt.Res, +grow: {Nt.State.grow(Hp.State.of(m, r, Hp.Eng{pages, max, oks}), Rt.Layout.leap(y)) == Nt.Made{Nt.Wd.none{}, Hp.State.of(m, r, Hp.Eng{pages, max, oks1})} : Nt.Made},
  h: D.Does(Second(y), q, [Nt.Wd.adr{e}, Nt.Wd.none{}], Hp.State.of(m, r, Hp.Eng{pages, max, oks1}), fs, res)) -> D.Does(First(y), q, [Nt.Wd.adr{e}], Hp.State.of(m, r, Hp.Eng{pages, max, oks}), fs, res):
  (Rt.Layout.leap(y), (Nt.Wd.none{}, (Hp.State.of(m, r, Hp.Eng{pages, max, oks1}), ({==}, (grow, Inl{({==}, h)})))))

# the memory does not reach e: the first try
def round(+q: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.ensure()}) == Some{Rt.Fun.ensure(y)} : Maybe<&2, Nt.Fun>}, +e: Nat, +m: List<&2, Nt.Wd>, r: Sp.Regs, +g: Hp.Eng, +res: Nt.Res,
  +lt: Sp.Le(1n+Sp.Regs.end(r), e), h: D.Does(First(y), q, [Nt.Wd.adr{e}], Hp.State.of(m, r, g), fs, res)) -> {Ensure(1n+q, e, m, r, g, fs) == res : Nt.Res}:
  match r:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next}:
      D.fun.run(Rt.Fun.ensure(y), q, [Nt.Wd.adr{e}], Hp.State.of(m, r, g), fs, res, found, {==}, Inl{(O.lt.yes(end, e, lt), h)})

def ended.end(r: Sp.Regs, +a: Nat) -> {Sp.Regs.end(Hp.Regs.ended(r, a)) == a : Nat}:
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      {==}

def refuse.app(ks: List<&2, Bool>, +oks2: List<&2, Bool>, h: {Sp.Answers.refuse(oks2) == True{} : Bool}) -> {Sp.Answers.refuse(Oks.app(ks, oks2)) == True{} : Bool}:
  match ks:
    case Nil{}:
      h
    case Con{False{}, _}:
      {==}
    case Con{True{}, +rest}:
      refuse.app(rest, oks2, h)

def stopped.back(+y: Rt.Layout, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +ks: List<&2, Bool>, +n: Nat, +oks2: List<&2, Bool>, +h: Hp.Eng, ek: {oks == Oks.app(ks, oks2) : List<&2, Bool>}, s: Stopped(y, Hp.Eng{n, max, oks2}, h)) -> Stopped(y, Hp.Eng{pages, max, oks}, h):
  match s:
    case Inl{e}:
      Inl{(%Equal.sym(List<&2, Bool>, oks, Oks.app(ks, oks2), ek) : {Sp.Answers.refuse(_) == True{} : Bool}; refuse.app(ks, oks2, e))}
    case Inr{_}:
      s

def Reached(+y: Rt.Layout, +e: Nat, +end: Nat, +ok: Bool, +g: Hp.Eng, +h: Hp.Eng) -> Data:
  Sp.Alt(Sp.And({ok == True{} : Bool}, Sp.Le(e, end)), Sp.And({ok == False{} : Bool}, Sp.And(Sp.Le(1n+end, e), Stopped(y, g, h))))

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

# all that it can do with one for n pages. Its next answers are oks2 then
def Tries(+n: Nat, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +oks2: List<&2, Bool>, +m: List<&2, Nt.Wd>, +r: Sp.Regs) -> Data:
  Sp.Alt(Sp.And(Sp.Le(Nat.add(n, pages), max), {Nt.State.grow(Hp.State.of(m, r, Hp.Eng{pages, max, oks}), n) == Nt.Made{Nt.Wd.num{pages}, Hp.State.of(m, r, Hp.Eng{Nat.add(n, pages), max, oks2})} : Nt.Made}),
    Sp.And(Sp.Alt({Sp.Answers.refuse(oks) == True{} : Bool}, Sp.Le(1n+max, Nat.add(n, pages))), {Nt.State.grow(Hp.State.of(m, r, Hp.Eng{pages, max, oks}), n) == Nt.Made{Nt.Wd.none{}, Hp.State.of(m, r, Hp.Eng{pages, max, oks2})} : Nt.Made}))

def Tried(+n: Nat, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +m: List<&2, Nt.Wd>, +r: Sp.Regs) -> Data:
  Hp.Ex(List<&2, Bool>, ks => Hp.Ex(List<&2, Bool>, oks2 => Sp.And({oks == Oks.app(ks, oks2) : List<&2, Bool>}, Tries(n, pages, max, oks, oks2, m, r))))

def tried(+n: Nat, +pages: Nat, +max: Nat, oks: List<&2, Bool>, +m: List<&2, Nt.Wd>, +r: Sp.Regs, p: Sp.Alt(Sp.Le(Nat.add(n, pages), max), Sp.Le(1n+max, Nat.add(n, pages)))) -> Tried(n, pages, max, oks, m, r):
  match oks p:
    case +oks0 Inr{+t}:
      (Nil{}, (oks0, ({==}, Inr{(p, (%Equal.sym(Bool, Nat.is_le(Nat.add(n, pages), max), False{}, not.le(Nat.add(n, pages), max, t)) : {Nt.State.grow.if(_, n, m, Sp.Regs.words(r), pages, max, oks0) == Nt.Made{Nt.Wd.none{}, Hp.State.of(m, r, Hp.Eng{pages, max, oks0})} : Nt.Made}; {\{Nil: {==}; \{Con: _ => _ => {==}; \{}}} : @oks2: List<&2, Bool> -> {Nt.State.grow.if(False{}, n, m, Sp.Regs.words(r), pages, max, oks2) == Nt.Made{Nt.Wd.none{}, Hp.State.of(m, r, Hp.Eng{pages, max, oks2})} : Nt.Made}}(oks0)))})))
    case Nil{} Inl{+t}:
      (oks, (oks, ({==}, Inl{(t, grow.yes(m, r, n, pages, max, t, oks, oks, Inl{({==}, {==})}))})))
    case Con{True{}, +rest} Inl{+t}:
      ([True{}], (rest, ({==}, Inl{(t, grow.yes(m, r, n, pages, max, t, oks, rest, Inr{{==}}))})))
    case Con{False{}, +rest} Inl{+t}:
      ([False{}], (rest, ({==}, Inr{(Inl{{==}}, (%Equal.sym(Bool, Nat.is_le(Nat.add(n, pages), max), True{}, t) : {Nt.State.grow.if(_, n, m, Sp.Regs.words(r), pages, max, Con{False{}, rest}) == Nt.Made{Nt.Wd.none{}, Hp.State.of(m, r, Hp.Eng{pages, max, rest})} : Nt.Made}; {==}))})))

# the registers after a grow of n pages
def Up(+n: Nat, +r: Sp.Regs) -> Sp.Regs:
  Hp.Regs.ended(r, Nat.add(Nat.mul(n, Nt.Page.words()), Sp.Regs.end(r)))

# the rounds after it
def Again(+q: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +pages: Nat, +max: Nat) -> Type:
  @+n: Nat -> @+oks2: List<&2, Bool> -> @+some: Sp.Le(1n, n) -> @+t: Sp.Le(Nat.add(n, pages), max) -> Ensured(y, q, e, m, Up(n, r), Hp.Eng{Nat.add(n, pages), max, oks2}, fs)

def again(+q: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +ks: List<&2, Bool>, +n: Nat, +oks2: List<&2, Bool>, +ek: {oks == Oks.app(ks, oks2) : List<&2, Bool>},
  run: {Ensure(1n+q, e, m, r, Hp.Eng{pages, max, oks}, fs) == Next(q, n, e, m, r, pages, max, oks2, fs) : Nt.Res}, s: Ensured(y, q, e, m, Up(n, r), Hp.Eng{Nat.add(n, pages), max, oks2}, fs)) ->
  Ensured(y, 1n+q, e, m, r, Hp.Eng{pages, max, oks}, fs):
  (+h, (+end3, (+ok, (run2, (pg, (g, (+up2, alt))))))) = s
  (h, (end3, (ok, (Equal.trans(Nt.Res, Ensure(1n+q, e, m, r, Hp.Eng{pages, max, oks}, fs), Ensure(q, e, m, Hp.Regs.ended(r, Nat.add(Nat.mul(n, Nt.Page.words()), Sp.Regs.end(r))), Hp.Eng{Nat.add(n, pages), max, oks2}, fs), Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end3), h)}, run, (%{\{Sp.Regs: _ => _ => _ => _ => _ => _ => _ => _ => {==}; \{}} : @r2: Sp.Regs -> {Hp.Regs.ended(Hp.Regs.ended(r2, Nat.add(Nat.mul(n, Nt.Page.words()), Sp.Regs.end(r))), end3) == Hp.Regs.ended(r2, end3) : Sp.Regs}}(r) : {Ensure(q, e, m, Hp.Regs.ended(r, Nat.add(Nat.mul(n, Nt.Page.words()), Sp.Regs.end(r))), Hp.Eng{Nat.add(n, pages), max, oks2}, fs) == Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, _, h)} : Nt.Res}; run2 : {Ensure(q, e, m, Hp.Regs.ended(r, Nat.add(Nat.mul(n, Nt.Page.words()), Sp.Regs.end(r))), Hp.Eng{Nat.add(n, pages), max, oks2}, fs) == Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end3), h)} : Nt.Res})), (pg, ({\{Tuple: a => \{Tuple: b => \{Tuple: c => \{Tuple: +js => d => (a, (K.le.trans(pages, Nat.add(n, pages), Hp.Eng.pages(h), L.le.up(n, pages), b), (c, (Oks.app(ks, js), Equal.trans(List<&2, Bool>, oks, Oks.app(ks, oks2), Oks.app(Oks.app(ks, js), Hp.Eng.oks(h)), ek, (%Equal.sym(List<&2, Bool>, oks2, Oks.app(js, Hp.Eng.oks(h)), d) : {Oks.app(ks, _) == Oks.app(Oks.app(ks, js), Hp.Eng.oks(h)) : List<&2, Bool>}; Equal.sym(List<&2, Bool>, Oks.app(Oks.app(ks, js), Hp.Eng.oks(h)), Oks.app(ks, Oks.app(js, Hp.Eng.oks(h))), K.app.assoc(Bool, ks, js, Hp.Eng.oks(h))) : {Oks.app(ks, oks2) == Oks.app(Oks.app(ks, js), Hp.Eng.oks(h)) : List<&2, Bool>})))))); \{}}; \{}}; \{}}; \{}} : @g2: Grown(Hp.Eng{Nat.add(n, pages), max, oks2}, h) -> Grown(Hp.Eng{pages, max, oks}, h)}(g), (K.le.trans(Sp.Regs.end(r), Nat.add(Nat.mul(n, Nt.Page.words()), Sp.Regs.end(r)), end3, L.le.up(Nat.mul(n, Nt.Page.words()), Sp.Regs.end(r)), (%ended.end(r, Nat.add(Nat.mul(n, Nt.Page.words()), Sp.Regs.end(r))) : Sp.Le(_, end3); up2 : Sp.Le(Nat.add(Nat.mul(n, Nt.Page.words()), Sp.Regs.end(r)), end3))), {\{Inl: +w1053 => Inl{w1053}; \{Inr: \{Tuple: b2 => \{Tuple: c2 => d2 => Inr{(b2, (c2, stopped.back(y, pages, max, oks, ks, Nat.add(n, pages), oks2, h, ek, d2)))}; \{}}; \{}}; \{}}} : @a2: Reached(y, e, end3, ok, Hp.Eng{Nat.add(n, pages), max, oks2}, h) -> Reached(y, e, end3, ok, Hp.Eng{pages, max, oks}, h)}(alt))))))))

def two.apps(+ks: List<&2, Bool>, +js: List<&2, Bool>, +oks: List<&2, Bool>, +oks1: List<&2, Bool>, +oks2: List<&2, Bool>, e: {oks == Oks.app(ks, oks1) : List<&2, Bool>}, g: {oks1 == Oks.app(js, oks2) : List<&2, Bool>}) -> {oks == Oks.app(Oks.app(ks, js), oks2) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, oks, Oks.app(ks, oks1), Oks.app(Oks.app(ks, js), oks2), e,
    (%Equal.sym(List<&2, Bool>, oks1, Oks.app(js, oks2), g) : {Oks.app(ks, _) == Oks.app(Oks.app(ks, js), oks2) : List<&2, Bool>};
      Equal.sym(List<&2, Bool>, Oks.app(Oks.app(ks, js), oks2), Oks.app(ks, Oks.app(js, oks2)), K.app.assoc(Bool, ks, js, oks2)) : {Oks.app(ks, oks1) == Oks.app(Oks.app(ks, js), oks2) : List<&2, Bool>}))

def ensure.first(+q: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.ensure()}) == Some{Rt.Fun.ensure(y)} : Maybe<&2, Nt.Fun>}, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +some: Sp.Le(1n, Rt.Layout.grow(y)), +pg: {Sp.Regs.end(r) == Nat.mul(pages, Nt.Page.words()) : Nat}, +le: Sp.Le(pages, max), +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +h: Sp.Le(1n+Sp.Regs.end(r), e), t: Tried(Rt.Layout.leap(y), pages, max, oks, m, r), next: Again(q, y, fs, e, m, r, pages, max)) ->
  Ensured(y, 1n+q, e, m, r, Hp.Eng{pages, max, oks}, fs):
  (+ks, (+oks1, (+ek, u))) = t
  match u:
    case Inl{Tuple{+t1, +yes}}:
      +n = Rt.Layout.leap(y)
      again(q, y, fs, e, m, r, pages, max, oks, ks, n, oks1, ek,
        round(q, y, fs, found, e, m, r, Hp.Eng{pages, max, oks}, Next(q, n, e, m, r, pages, max, oks1, fs), h, {\{Sp.Regs: +hp => +lim => +from => +to => +top => +full => +end => +next2 => +pg2 => +grow2 => (+r0 = {Sp.Regs{hp, lim, from, to, top, full, end, next2} : Sp.Regs}; +end2 = Nat.add(Nat.mul(Rt.Layout.leap(y), Nt.Page.words()), end); (Rt.Layout.leap(y), (Nt.Wd.num{pages}, (Hp.State.of(m, r0, Hp.Eng{Nat.add(Rt.Layout.leap(y), pages), max, oks1}), ({==}, (grow2, Inr{({==}, (Nt.Wd.adr{end2}, (O.plus(end, Nat.mul(Rt.Layout.leap(y), Nt.Page.words()), Ft.below(end2, end2, cap.up(Nat.add(Rt.Layout.leap(y), pages), end2, max, end.up(Rt.Layout.leap(y), end, pages, pg2), t1, most), K.le.refl(end2))), ([Nt.Wd.adr{e}], ({==}, {==})))))})))))); \{}} : @r2: Sp.Regs -> @+pg2: {Sp.Regs.end(r2) == Nat.mul(pages, Nt.Page.words()) : Nat} -> @+grow2: {Nt.State.grow(Hp.State.of(m, r2, Hp.Eng{pages, max, oks}), Rt.Layout.leap(y)) == Nt.Made{Nt.Wd.num{pages}, Hp.State.of(m, r2, Hp.Eng{Nat.add(Rt.Layout.leap(y), pages), max, oks1})} : Nt.Made} -> D.Does(First(y), q, [Nt.Wd.adr{e}], Hp.State.of(m, r2, Hp.Eng{pages, max, oks}), fs, Next(q, Rt.Layout.leap(y), e, m, r2, pages, max, oks1, fs))}(r, pg, yes)),
        next(n, oks1, K.le.trans(1n, Rt.Layout.grow(y), n, some, K.le.add(Rt.Layout.grow(y), Nat.mul(7n, Rt.Layout.grow(y)))), t1))
    case Inr{Tuple{_, +no}}:
      {\{Tuple: +js => \{Tuple: +oks2 => \{Tuple: +ej => \{Inl: \{Tuple: +t12 => +yes2 => again(q, y, fs, e, m, r, pages, max, oks, Oks.app(ks, js), Rt.Layout.grow(y), oks2, two.apps(ks, js, oks, oks1, oks2, ek, ej), round(q, y, fs, found, e, m, r, Hp.Eng{pages, max, oks}, Next(q, Rt.Layout.grow(y), e, m, r, pages, max, oks2, fs), h, first.no(q, y, fs, e, m, r, pages, max, oks, oks1, Next(q, Rt.Layout.grow(y), e, m, r, pages, max, oks2, fs), no, {\{Sp.Regs: +hp2 => +lim2 => +from2 => +to2 => +top2 => +full2 => +end4 => +next22 => +pg22 => +grow22 => (+r02 = {Sp.Regs{hp2, lim2, from2, to2, top2, full2, end4, next22} : Sp.Regs}; +end22 = Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), end4); (Rt.Layout.grow(y), (Nt.Wd.num{pages}, (Hp.State.of(m, r02, Hp.Eng{Nat.add(Rt.Layout.grow(y), pages), max, oks2}), ({==}, (grow22, Inr{({==}, (Nt.Wd.adr{end22}, (O.plus(end4, Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), Ft.below(end22, end22, cap.up(Nat.add(Rt.Layout.grow(y), pages), end22, max, end.up(Rt.Layout.grow(y), end4, pages, pg22), t12, most), K.le.refl(end22))), ([Nt.Wd.adr{e}], ({==}, {==})))))})))))); \{}} : @r23: Sp.Regs -> @+pg22: {Sp.Regs.end(r23) == Nat.mul(pages, Nt.Page.words()) : Nat} -> @+grow22: {Nt.State.grow(Hp.State.of(m, r23, Hp.Eng{pages, max, oks1}), Rt.Layout.grow(y)) == Nt.Made{Nt.Wd.num{pages}, Hp.State.of(m, r23, Hp.Eng{Nat.add(Rt.Layout.grow(y), pages), max, oks2})} : Nt.Made} -> D.Does(Second(y), q, [Nt.Wd.adr{e}, Nt.Wd.none{}], Hp.State.of(m, r23, Hp.Eng{pages, max, oks1}), fs, Next(q, Rt.Layout.grow(y), e, m, r23, pages, max, oks2, fs))}(r, pg, yes2))), next(Rt.Layout.grow(y), oks2, some, t12)); \{}}; \{Inr: \{Tuple: +why => +no2 => (+res = {Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, r, Hp.Eng{pages, max, oks2})} : Nt.Res}; +end3 = Sp.Regs.end(r); +h2 = {Hp.Eng{pages, max, oks2} : Hp.Eng}; (h2, (end3, (False{}, ((%{\{Sp.Regs: _ => _ => _ => _ => _ => _ => _ => _ => {==}; \{}} : @r22: Sp.Regs -> {r22 == Hp.Regs.ended(r22, Sp.Regs.end(r22)) : Sp.Regs}}(r) : {Ensure(1n+q, e, m, r, Hp.Eng{pages, max, oks}, fs) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, _, h2)} : Nt.Res}; round(q, y, fs, found, e, m, r, Hp.Eng{pages, max, oks}, res, h, first.no(q, y, fs, e, m, r, pages, max, oks, oks1, res, no, (Rt.Layout.grow(y), (Nt.Wd.none{}, (Hp.State.of(m, r, Hp.Eng{pages, max, oks2}), ({==}, (no2, Inl{({==}, (Nt.Wd.none{}, ({==}, {==})))}))))))) : {Ensure(1n+q, e, m, r, Hp.Eng{pages, max, oks}, fs) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, Hp.Regs.ended(r, end3), h2)} : Nt.Res}), (pg, (({==}, (K.le.refl(pages), (le, (Oks.app(ks, js), two.apps(ks, js, oks, oks1, oks2, ek, ej))))), (K.le.refl(end3), Inr{({==}, (h, stopped.back(y, pages, max, oks, ks, pages, oks1, Hp.Eng{pages, max, oks2}, ek, why)))})))))))); \{}}; \{}}}; \{}}; \{}}; \{}} : @t2: Tried(Rt.Layout.grow(y), pages, max, oks1, m, r) -> Ensured(y, 1n+q, e, m, r, Hp.Eng{pages, max, oks}, fs)}(tried(Rt.Layout.grow(y), pages, max, oks1, m, r, M.le.or(Nat.add(Rt.Layout.grow(y), pages), max)))

# with a step for each page that the memory may still get, and two more, Rt.ensure ends
def ensure.run(k: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.ensure()}) == Some{Rt.Fun.ensure(y)} : Maybe<&2, Nt.Fun>}, +some: Sp.Le(1n, Rt.Layout.grow(y)), +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +pages: Nat, +max: Nat,
  o: Sp.Alt(Sp.Le(e, Sp.Regs.end(r)), Sp.Le(1n+Sp.Regs.end(r), e)), +oks: List<&2, Bool>,
  +pg: {Sp.Regs.end(r) == Nat.mul(pages, Nt.Page.words()) : Nat}, +le: Sp.Le(pages, max), +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +fuel: Sp.Le(2n+max, Nat.add(k, pages))) -> Ensured(y, k, e, m, r, Hp.Eng{pages, max, oks}, fs):
  match k o:
    case 0n _:
      K.ff(Ensured(y, 0n, e, m, r, Hp.Eng{pages, max, oks}, fs), Se.no.both({False{} == True{} : Bool}, 1n+max, pages, fuel, K.le.succ(pages, max, le)))
    case 1n+(+q) Inl{+h}:
      {\{Sp.Regs: +hp => +lim => +from => +to => +top => +full => +end => +next => +pg2 => +h2 => (+r0 = {Sp.Regs{hp, lim, from, to, top, full, end, next} : Sp.Regs}; (Hp.Eng{pages, max, oks}, (end, (True{}, (D.fun.run(Rt.Fun.ensure(y), q, [Nt.Wd.adr{e}], Hp.State.of(m, r0, Hp.Eng{pages, max, oks}), fs, Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m, r0, Hp.Eng{pages, max, oks})}, found, {==}, Inr{(O.lt.no(end, e, h2), (Nt.Wd.num{0n}, ({==}, {==})))}), (pg2, (grown.refl(Hp.Eng{pages, max, oks}, le), (K.le.refl(end), Inl{({==}, h2)})))))))); \{}} : @r2: Sp.Regs -> @+pg2: {Sp.Regs.end(r2) == Nat.mul(Hp.Eng.pages(Hp.Eng{pages, max, oks}), Nt.Page.words()) : Nat} -> @+h2: Sp.Le(e, Sp.Regs.end(r2)) -> Ensured(y, 1n+q, e, m, r2, Hp.Eng{pages, max, oks}, fs)}(r, pg, h)
    case 1n+(+q) Inr{+h}:
      ensure.first(q, y, fs, found, e, m, r, pages, max, oks, some, pg, le, most, h, tried(Rt.Layout.leap(y), pages, max, oks, m, r, M.le.or(Nat.add(Rt.Layout.leap(y), pages), max)),
        +n => +oks2 => +some2 => +t => ensure.run(q, y, fs, found, some, e, m, Up(n, r), Nat.add(n, pages), max, M.le.or(e, Sp.Regs.end(Up(n, r))), oks2,
          Equal.trans(Nat, Sp.Regs.end(Up(n, r)), Nat.add(Nat.mul(n, Nt.Page.words()), Sp.Regs.end(r)), Nat.mul(Nat.add(n, pages), Nt.Page.words()), ended.end(r, Nat.add(Nat.mul(n, Nt.Page.words()), Sp.Regs.end(r))), end.up(n, Sp.Regs.end(r), pages, pg)), t, most, L.le([q, pages, n, max], [L.F{L.P{L.C{2n}, L.V{3n}}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}}, L.F{L.C{1n}, L.V{2n}}], L.P{L.C{2n}, L.V{3n}}, L.P{L.V{0n}, L.P{L.V{2n}, L.V{1n}}}, (fuel, (some2, {==})))))

def cap.of(g: Hp.Eng, +end: Nat, ok: Engine(g), pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}) -> Ft.Cap(Sp.Pages.most(), end):
  match g ok:
    case Hp.Eng{+pages, +max, _} Tuple{le, most}:
      cap.up(pages, end, max, pg, le, most)
