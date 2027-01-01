# X2: the host answers a program whose control has no slices yet
# ==============================================================
#
# The first lane is before the first call of the turn, and control is as the program of one lane has it. LEMMA early: the host gives what the program asked for, and the program goes on. It is the same state again, or a way begins.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fsp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Link/proofs/cells.bend as Ce
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/wait_host.bend as Wh
import ../../Machine/proofs/host/fresh.bend as Hf
import ../../Machine/proofs/host/model.bend as Md
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as Br
import ./lanes_boots_act.bend as A
import ./lanes_boots_host.bend as Bh
import ./lanes_boots_mids.bend as Bm
import ./lanes_control_zero.bend as Ze
import ./lanes_first.bend as Fi
import ./lanes_solo.bend as So
import ./lanes_solo_host.bend as Sh
import ./lanes_x2.bend as X
import ./lanes_x2_ask.bend as Ask
import ./lanes_x2_ask_blank.bend as Bl
import ./lanes_x2_ask_does.bend as Do
import ./lanes_x2_ask_grows.bend as Gs
import ./lanes_x2_ask_stays.bend as St
import ./lanes_x2_ask_twin.bend as Tw
import ./lanes_x2_early.bend as Ea
import ./lanes_x2_early_moves.bend as Mo
import ./lanes_x2_pages.bend as Pg
import ./lanes_x2_word.bend as Wo
import ./lanes_x2_zeros.bend as Zs

def MU() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def MS() -> Data:
  Maybe<&2, Mm.Buffers>

def MT() -> Data:
  Maybe<&2, X.Told>

def By() -> Data:
  Maybe<&2, List<&2, Word(8n)>>

# A word that the host writes
# ---------------------------

def words(k: Nat, +two: Nat, +u: Mm.Buffers, +i: U32, +x: U32, +l: S.Yes(U32.is_lt(i, 5)), +o: Nat, +five: Gc.Le(5n, o), +le: Gc.Le(Nat.add(o, k), Sl.Slice.size(two)), +f: A.Fits(two), +h: W.In(u, 0, i)) -> S.Words.both(k, u, 0, o, Sv.Spirv.with_control(u, i, x), 0, o):
  match k:
    case 0n:
      Unit{}
    case 1n++p:
      +j = Nat.add(o, p)
      +w = Sv.Spirv.with_control(u, i, x)
      +lj = {(%K.add.succ(o, p) : Gc.Le(_, Sl.Slice.size(two)); le) : Gc.Le(1n+j, Sl.Slice.size(two))}
      +lw = {K.le.trans(j, 1n+j, Sl.Slice.size(two), K.le.right(1n, j), lj) : Gc.Le(j, Sl.Slice.size(two))}
      +fa = {A.num.far(j, Nm.fits.le(Nu.n32(), j, Sl.Slice.size(two), lw, A.size.fits(two, f)), K.le.trans(5n, o, j, five, K.le.add(o, p))) : {U32.is_lt(Gr.U(j), 5) == False{} : Bool}}
      (Equal.sym(MU(), Me.Read(w, 0, Gr.U(j)), Me.Read(u, 0, Gr.U(j)), Wh.kept(u, i, x, Gr.U(j), h, A.far.ne(U32.is_eq(Gr.U(j), i), Gr.U(j), i, {==}, l, fa))), words(p, two, u, i, x, l, o, five, lw, f, h))

def beside(+u: Mm.Buffers, +i: U32, +x: U32) -> Tw.Beside(u, Sv.Spirv.with_control(u, i, x)):
  +w = Sv.Spirv.with_control(u, i, x)
  (Equal.sym(MB(), Mm.Buffers.at(w, 1), Mm.Buffers.at(u, 1), Bh.other(u, i, x, 1, {==})), (Equal.sym(MB(), Mm.Buffers.at(w, 2), Mm.Buffers.at(u, 2), Bh.other(u, i, x, 2, {==})), Equal.sym(MB(), Mm.Buffers.at(w, 3), Mm.Buffers.at(u, 3), Bh.other(u, i, x, 3, {==}))))

def far(+two: Nat, +f: A.Fits(two), +u: Mm.Buffers, +i: U32, +x: U32, +l: S.Yes(U32.is_lt(i, 5)), +h: W.In(u, 0, i)) -> Tw.Far(two, u, Sv.Spirv.with_control(u, i, x)):
  words(Nat.sub(Sl.Slice.size(two), 5n), two, u, i, x, l, 5n, {==}, (%Equal.sym(Nat, Nat.add(5n, Nat.sub(Sl.Slice.size(two), 5n)), Sl.Slice.size(two), K.le.sub(5n, Sl.Slice.size(two), K.le.trans(5n, Sl.Slice.links(two), Sl.Slice.size(two), {==}, A.link.all(two)))) : Gc.Le(_, Sl.Slice.size(two)); K.le.refl(Sl.Slice.size(two))), f, h)

def back(+u: Mm.Buffers, +i: U32, +x: U32, +j: U32, +h: W.In(u, 0, i), +n: {U32.is_eq(j, i) == False{} : Bool}) -> {Me.Read(u, 0, j) == Me.Read(Sv.Spirv.with_control(u, i, x), 0, j) : MU()}:
  Equal.sym(MU(), Me.Read(Sv.Spirv.with_control(u, i, x), 0, j), Me.Read(u, 0, j), Wh.kept(u, i, x, j, h, n))

def in.at(+u: Mm.Buffers, +i: U32, +l: S.Yes(U32.is_lt(i, 5)), h: Pg.First(u)) -> W.In(u, 0, i):
  (+n, (s, (r, _))) = h
  St.there(u, n, i, l, s, r)

# the status, when it is 0 already
def zero.twin(+keep: Bool, +two: Nat, +f: A.Fits(two), +u: Mm.Buffers, +z: S.Control.is(u, 0, 0), +h: W.In(u, 0, 0)) -> Tw.Twin(keep, two, u, Sv.Spirv.with_control(u, 0, 0)):
  +w = Sv.Spirv.with_control(u, 0, 0)
  (Equal.trans(MU(), Me.Read(u, 0, 0), Some{0}, Me.Read(w, 0, 0), z, Equal.sym(MU(), Me.Read(w, 0, 0), Some{0}, W.there(u, 0, 0, 0, w, Wh.puts(u, 0, 0, h)))),
    (Inr{(back(u, 0, 0, 4, h, {==}), (back(u, 0, 0, 3, h, {==}), Unit{}))}, (far(two, f, u, 0, 0, {==}, h), beside(u, 0, 0))))

# how many turns come
def turns.twin(+keep: Bool, +two: Nat, +f: A.Fits(two), +u: Mm.Buffers, +x: U32, +h: W.In(u, 0, 2)) -> Tw.Twin(keep, two, u, Sv.Spirv.with_control(u, 2, x)):
  (back(u, 2, x, 0, h, {==}), (Inr{(back(u, 2, x, 4, h, {==}), (back(u, 2, x, 3, h, {==}), Unit{}))}, (far(two, f, u, 2, x, {==}, h), beside(u, 2, x))))

# the word 1 stays, and nothing comes behind the end of control
def early.twin(+two: Nat, +u: Mm.Buffers, +i: U32, +x: U32, +h: W.In(u, 0, i), +n: {U32.is_eq(1, i) == False{} : Bool}, tw: Tw.Twin(True{}, two, u, Sv.Spirv.with_control(u, i, x))) -> Tw.Early.twin(two, u, Sv.Spirv.with_control(u, i, x)):
  ((tw, back(u, i, x, 1, h, n)), z => Ze.write(u, 0, i, x, Sv.Spirv.with_control(u, i, x), Wh.puts(u, i, x, h), z))

# The program goes on from the answer
# -----------------------------------

def Early(+j: Nat, +start: Bool, +z: X.Fixed, +s: Fl.Step, +keep: Bool, +o: Br.Says, +xs: X.Bs(), +x: S.Cpu, +v: Mm.Buffers) -> Type:
  So.Early(j, start, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, keep, o, xs, x, v)

# u: what the host has after its answer
def On(+k: Nat, +start: Bool, +z: X.Fixed, +s: Fl.Step, +o: Br.Says, +x: S.Cpu, +xs: X.Bs(), +u: Mm.Buffers) -> Type:
  So.Early.count(u) & Sigma<Nat, j => Gc.Le(j, k) & Sigma<Bool, keep => Early(j, start, z, s, keep, o, xs, x, Br.Served(u))>>

def Out(y: MT(), +k: Nat, +start: Bool, +z: X.Fixed, +s: Fl.Step, +o: Br.Says, +x: S.Cpu) -> Type:
  match y:
    case None{}:
      Unit
    case Some{X.Told{u, xs, _}}:
      On(k, start, z, s, o, x, xs, u)

# the program asked for nothing
def none(+k: Nat, +start: Bool, +z: X.Fixed, +s: Fl.Step, +keep: Bool, +o: Br.Says, +xs: X.Bs(), +x: S.Cpu, +m: Mm.Buffers, +fw: A.Fits(N.Prog.two(X.Fixed.g(z))), +st: S.Control.is(m, 0, 0), +i: W.In(m, 0, 0), +c: So.Early.count(m), e: Early(k, start, z, s, keep, o, xs, x, m)) -> On(k, start, z, s, o, x, xs, m):
  (c, (k, (K.le.refl(k), (keep, Tw.early(k, start, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, keep, o, xs, x, m, Br.Served(m), fw, Hf.size(m, 0, 0), early.twin(N.Prog.two(X.Fixed.g(z)), m, 0, 0, i, {==}, zero.twin(True{}, N.Prog.two(X.Fixed.g(z)), fw, m, st, i)), e)))))

def step(+p: Nat, +start: Bool, +z: X.Fixed, +s: Fl.Step, +keep: Bool, +o: Br.Says, +xs: X.Bs(), +x: S.Cpu, +u: Mm.Buffers, +c: So.Early.count(u), e: Early(p, start, z, s, keep, o, xs, x, Br.Served(u))) -> On(1n+p, start, z, s, o, x, xs, u):
  (c, (p, (K.le.right(1n, p), (keep, e))))

def counted(+u: Mm.Buffers, c: Br.Count.zero(u)) -> So.Early.count(u):
  Inr{c}

def named(+m: Mm.Buffers, +i: U32, +a: U32, h: S.Control.is(m, i, a)) -> {a == Sv.Spirv.control(m, i) : U32}:
  Equal.sym(U32, Sv.Spirv.control(m, i), a, Bh.control(m, i, a, h))

# the steps behind the answer
def Later(+p: Nat, +start: Bool, +z: X.Fixed, +s: Fl.Step) -> Br.Later():
  keep => o => xs => x => w => So.Early(p, start, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, keep, o, xs, x, w)

# input
def input.asked(+p: Nat, +start: Bool, +z: X.Fixed, +s: Fl.Step, +x: S.Cpu, +m: Mm.Buffers, +y: List<&2, Word(8n)>, +rest: X.Bs(), +qs: X.Bs(),
  t: Sigma<U32, a => Sigma<U32, n => Sigma<Mm.Buffers, w => Gc.And(Br.Asked(m, a, n), Gc.And({Sv.Spirv.put(m, a, n, y) == Some{w} : MS()}, Br.Count.zero(w))) & Later(p, start, z, s)(True{})(Br.Wants(y, n))(Br.Inputs(y, n, rest))(x)(Br.Served(w))>>>) ->
  Out(X.Told.with(Sv.Spirv.put(m, Sv.Spirv.control(m, 3), Sv.Spirv.control(m, 4), y), Br.Inputs(y, Sv.Spirv.control(m, 4), rest), qs), 1n+p, start, z, s, Br.Wants(y, Sv.Spirv.control(m, 4)), x):
  (+a, (+n, (+w, (((h3, h4), (e, c)), r)))) = t
  %named(m, 3, a, h3) : Out(X.Told.with(Sv.Spirv.put(m, _, Sv.Spirv.control(m, 4), y), Br.Inputs(y, Sv.Spirv.control(m, 4), rest), qs), 1n+p, start, z, s, Br.Wants(y, Sv.Spirv.control(m, 4)), x)
  %named(m, 4, n, h4) : Out(X.Told.with(Sv.Spirv.put(m, a, _, y), Br.Inputs(y, _, rest), qs), 1n+p, start, z, s, Br.Wants(y, _), x)
  %Equal.sym(MS(), Sv.Spirv.put(m, a, n, y), Some{w}, e) : Out(X.Told.with(_, Br.Inputs(y, n, rest), qs), 1n+p, start, z, s, Br.Wants(y, n), x)
  step(p, start, z, s, True{}, Br.Wants(y, n), Br.Inputs(y, n, rest), x, w, counted(w, c), r)

def input.fits(ok: Bool, +p: Nat, +start: Bool, +z: X.Fixed, +s: Fl.Step, +x: S.Cpu, +m: Mm.Buffers, +y: List<&2, Word(8n)>, +rest: X.Bs(), +qs: X.Bs(), +eb: {Sv.Spirv.input.fits(List.length(&2, Word(8n), y)) == ok : Bool},
  f: Br.Road.input(Later(p, start, z, s), Con{y, rest}, x, m)) -> Out(X.Told.input(ok, m, Sv.Spirv.control(m, 3), Sv.Spirv.control(m, 4), y, rest, qs), 1n+p, start, z, s, Br.Wants(y, Sv.Spirv.control(m, 4)), x):
  match ok:
    case True{}:
      input.asked(p, start, z, s, x, m, y, rest, qs, f(eb))
    case False{}:
      Unit{}

def input(+p: Nat, +start: Bool, +z: X.Fixed, +s: Fl.Step, +x: S.Cpu, +m: Mm.Buffers, xs: X.Bs(), +qs: X.Bs(), +most: U32, f: Br.Road.input(Later(p, start, z, s), xs, x, m)) -> Out(X.Served(X.Asking.input{}, m, xs, qs, most), 1n+p, start, z, s, Ask.After(X.Asking.input{}, Br.Says.wants{}, m, xs), x):
  match xs f:
    case Nil{} _:
      Unit{}
    case Con{+y, +rest} g:
      input.fits(Sv.Spirv.input.fits(List.length(&2, Word(8n), y)), p, start, z, s, x, m, y, rest, qs, {==}, g)

# a question
def said.fits(+m: Mm.Buffers, +r: List<&2, Word(8n)>, h: Br.Saying(m, r)) -> {Br.Host.said(m) == Some{r} : By()}:
  (+a, (+n, ((h3, h4), e))) = h
  %named(m, 3, a, h3) : {Sv.Spirv.said(m, _, Sv.Spirv.control(m, 4)) == Some{r} : By()}
  %named(m, 4, n, h4) : {Sv.Spirv.said(m, a, _) == Some{r} : By()}
  e

def said.out(y: By(), +p: Nat, +start: Bool, +z: X.Fixed, +s: Fl.Step, +x: S.Cpu, +m: Mm.Buffers, +xs: X.Bs(), +qs: X.Bs(), h: On(1n+p, start, z, s, Br.Says.wants{}, x, xs, m)) -> Out(X.Told.ask(y, m, xs, qs), 1n+p, start, z, s, Br.Says.wants{}, x):
  match y:
    case Some{_}:
      h
    case None{}:
      Unit{}

# pages
def pages(+p: Nat, +start: Bool, +z: X.Fixed, +s: Fl.Step, +o: Br.Says, +x: S.Cpu, +m: Mm.Buffers, +xs: X.Bs(), +qs: X.Bs(), +y: Maybe<&2, Nat>, +hm: S.Yes(U32.is_lt(X.Fixed.most(z), 65536)),
  t: Sigma<U32, a => Sigma<U32, n => Sigma<Mm.Buffers, w => Gc.And(Gc.And(S.Yes(U32.is_lt(a, 3)), Br.Asked(m, a, n)), Gc.And({Sv.Spirv.grow(m, a, n, y, X.Fixed.most(z)) == Some{w} : MS()}, Br.Count.zero(w))) & Later(p, start, z, s)(True{})(o)(xs)(x)(Br.Served(w))>>>) ->
  Out(X.Served(X.Asking.pages{y}, m, xs, qs, X.Fixed.most(z)), 1n+p, start, z, s, o, x):
  (+a, (+n, (+w, (((_, (h3, h4)), (e, c)), r)))) = t
  %named(m, 3, a, h3) : Out(X.Told.with(Md.Granted(m, _, Sv.Spirv.control(m, 4), y, X.Fixed.most(z)), xs, qs), 1n+p, start, z, s, o, x)
  %named(m, 4, n, h4) : Out(X.Told.with(Md.Granted(m, a, _, y, X.Fixed.most(z)), xs, qs), 1n+p, start, z, s, o, x)
  %Equal.sym(MS(), Md.Granted(m, a, n, y, X.Fixed.most(z)), Sv.Spirv.grow(m, a, n, y, X.Fixed.most(z)), Md.granted.host(m, a, n, y, X.Fixed.most(z), hm)) : Out(X.Told.with(_, xs, qs), 1n+p, start, z, s, o, x)
  %Equal.sym(MS(), Sv.Spirv.grow(m, a, n, y, X.Fixed.most(z)), Some{w}, e) : Out(X.Told.with(_, xs, qs), 1n+p, start, z, s, o, x)
  step(p, start, z, s, True{}, o, xs, x, w, counted(w, c), r)

# what the program does at the status q
def At(+p: Nat, +start: Bool, +z: X.Fixed, +s: Fl.Step, +o: Br.Says, +x: S.Cpu, +m: Mm.Buffers, +xs: X.Bs(), +q: X.Asking) -> Type:
  So.Early.at(Later(p, start, z, s), X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, xs, x, m, U32.to_nat(X.Asking.status(q)), o)

def Told(+k: Nat, +start: Bool, +z: X.Fixed, +s: Fl.Step, +o: Br.Says, +x: S.Cpu, +m: Mm.Buffers, +xs: X.Bs(), +qs: X.Bs(), +q: X.Asking) -> Type:
  Ask.Fits(z, q, o, s, m) & Out(X.Served(q, m, xs, qs, X.Fixed.most(z)), k, start, z, s, Ask.After(q, o, m, xs), x)

def at.ask(+p: Nat, +start: Bool, +z: X.Fixed, +s: Fl.Step, +x: S.Cpu, +m: Mm.Buffers, +xs: X.Bs(), +qs: X.Bs(), +c: So.Early.count(m), +r: List<&2, Word(8n)>, h: Br.Saying(m, r) & Later(p, start, z, s)(False{})(Br.Says.wants{})(xs)(x)(Br.Served(m))) ->
  {Br.Host.said(m) == Some{r} : By()} & Out(X.Served(X.Asking.said{}, m, xs, qs, X.Fixed.most(z)), 1n+p, start, z, s, Br.Says.wants{}, x):
  (a, e) = h
  (said.fits(m, r, a), said.out(Sv.Spirv.said(m, Sv.Spirv.control(m, 3), Sv.Spirv.control(m, 4)), p, start, z, s, x, m, xs, qs, step(p, start, z, s, False{}, Br.Says.wants{}, xs, x, m, c, e)))

def at.input(o: Br.Says, +p: Nat, +start: Bool, +z: X.Fixed, +s: Fl.Step, +x: S.Cpu, +m: Mm.Buffers, +xs: X.Bs(), +qs: X.Bs(), h: At(p, start, z, s, o, x, m, xs, X.Asking.input{})) -> Told(1n+p, start, z, s, o, x, m, xs, qs, X.Asking.input{}):
  match o h:
    case Br.Says.wants{} g:
      (Unit{}, input(p, start, z, s, x, m, xs, qs, X.Fixed.most(z), g))
    case Br.Says.has{} no:
      Empty.absurd(Told(1n+p, start, z, s, Br.Says.has{}, x, m, xs, qs, X.Asking.input{}), no)
    case Br.Says.gives{+t} no:
      Empty.absurd(Told(1n+p, start, z, s, Br.Says.gives{t}, x, m, xs, qs, X.Asking.input{}), no)

def at.gives(y: Fsp.Turn, +p: Nat, +start: Bool, +z: X.Fixed, +s: Fl.Step, +x: S.Cpu, +m: Mm.Buffers, +xs: X.Bs(), +qs: X.Bs(), +c: So.Early.count(m), h: At(p, start, z, s, Br.Says.gives{y}, x, m, xs, X.Asking.said{})) -> Told(1n+p, start, z, s, Br.Says.gives{y}, x, m, xs, qs, X.Asking.said{}):
  match y h:
    case Fsp.Turn.halt{+t} no:
      Empty.absurd(Told(1n+p, start, z, s, Br.Says.gives{Fsp.Turn.halt{t}}, x, m, xs, qs, X.Asking.said{}), no)
    case Fsp.Turn.none{} no:
      Empty.absurd(Told(1n+p, start, z, s, Br.Says.gives{Fsp.Turn.none{}}, x, m, xs, qs, X.Asking.said{}), no)
    case Fsp.Turn.wrong{} no:
      Empty.absurd(Told(1n+p, start, z, s, Br.Says.gives{Fsp.Turn.wrong{}}, x, m, xs, qs, X.Asking.said{}), no)
    case Fsp.Turn.more{} no:
      Empty.absurd(Told(1n+p, start, z, s, Br.Says.gives{Fsp.Turn.more{}}, x, m, xs, qs, X.Asking.said{}), no)
    case Fsp.Turn.ask{+r, +k} g:
      at.ask(p, start, z, s, x, m, xs, qs, c, r, g)

def at.said(o: Br.Says, +p: Nat, +start: Bool, +z: X.Fixed, +s: Fl.Step, +x: S.Cpu, +m: Mm.Buffers, +xs: X.Bs(), +qs: X.Bs(), +c: So.Early.count(m), h: At(p, start, z, s, o, x, m, xs, X.Asking.said{})) -> Told(1n+p, start, z, s, o, x, m, xs, qs, X.Asking.said{}):
  match o h:
    case Br.Says.wants{} no:
      Empty.absurd(Told(1n+p, start, z, s, Br.Says.wants{}, x, m, xs, qs, X.Asking.said{}), no)
    case Br.Says.has{} no:
      Empty.absurd(Told(1n+p, start, z, s, Br.Says.has{}, x, m, xs, qs, X.Asking.said{}), no)
    case Br.Says.gives{+y} g:
      at.gives(y, p, start, z, s, x, m, xs, qs, c, g)

def at.pages(+y: Maybe<&2, Nat>, +o: Br.Says, +p: Nat, +start: Bool, +z: X.Fixed, +s: Fl.Step, +x: S.Cpu, +m: Mm.Buffers, +xs: X.Bs(), +qs: X.Bs(), +hm: S.Yes(U32.is_lt(X.Fixed.most(z), 65536)), +gv: Br.Driver.gives(X.Fixed.driver(z), y), h: At(p, start, z, s, o, x, m, xs, X.Asking.pages{y})) -> Told(1n+p, start, z, s, o, x, m, xs, qs, X.Asking.pages{y}):
  (Unit{}, pages(p, start, z, s, o, x, m, xs, qs, y, hm, h(y)(gv)))

# one step of Early, without the slices
def Deed(+p: Nat, +start: Bool, +z: X.Fixed, +s: Fl.Step, +keep: Bool, +o: Br.Says, +xs: X.Bs(), +x: S.Cpu, +m: Mm.Buffers) -> Type:
  Gc.And(S.Control.is(m, G.Wait.wide(), 0), S.Placed(x)) & (@+u: Mm.Buffers -> So.Early.near(N.Prog.two(X.Fixed.g(z)), m, u) -> So.Early.at(Later(p, start, z, s), X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, xs, x, u, Br.Status(u), o))

def deed(+p: Nat, +start: Bool, +z: X.Fixed, +s: Fl.Step, +keep: Bool, +o: Br.Says, +xs: X.Bs(), +x: S.Cpu, +m: Mm.Buffers, +q: X.Asking, +cq: {Sv.Spirv.control(m, 0) == X.Asking.status(q) : U32}, +five: S.Control.is(m, 5, 0), h: Deed(p, start, z, s, keep, o, xs, x, m)) -> At(p, start, z, s, o, x, m, xs, q):
  (_, f) = h
  %cq : So.Early.at(Later(p, start, z, s), X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, xs, x, m, U32.to_nat(_), o)
  f(m)(Sh.early.refl(N.Prog.two(X.Fixed.g(z)), m, five))

# LEMMA: what the host does, and the program behind it
def does(q: X.Asking, +o: Br.Says, +p: Nat, +start: Bool, +z: X.Fixed, +s: Fl.Step, +keep: Bool, +x: S.Cpu, +m: Mm.Buffers, +xs: X.Bs(), +qs: X.Bs(), +fw: A.Fits(N.Prog.two(X.Fixed.g(z))), +hm: S.Yes(U32.is_lt(X.Fixed.most(z), 65536)), +i: W.In(m, 0, 0), +st: S.Control.is(m, 0, Sv.Spirv.control(m, 0)), +c: So.Early.count(m), +five: S.Control.is(m, 5, 0),
  cq: {Sv.Spirv.control(m, 0) == X.Asking.status(q) : U32}, gv: Br.Driver.gives(X.Fixed.driver(z), Do.Grant(q)), h: Deed(p, start, z, s, keep, o, xs, x, m)) -> Told(1n+p, start, z, s, o, x, m, xs, qs, q):
  match q cq gv h:
    case X.Asking.none{} +e _ g:
      (Unit{}, none(1n+p, start, z, s, keep, o, xs, x, m, fw, (%e : S.Control.is(m, 0, _); st), i, c, Inr{g}))
    case X.Asking.input{} +e _ g:
      at.input(o, p, start, z, s, x, m, xs, qs, deed(p, start, z, s, keep, o, xs, x, m, X.Asking.input{}, e, five, g))
    case X.Asking.said{} +e _ g:
      at.said(o, p, start, z, s, x, m, xs, qs, c, deed(p, start, z, s, keep, o, xs, x, m, X.Asking.said{}, e, five, g))
    case X.Asking.pages{+y} +e +gy g:
      at.pages(y, o, p, start, z, s, x, m, xs, qs, hm, gy, deed(p, start, z, s, keep, o, xs, x, m, X.Asking.pages{y}, e, five, g))

# The lanes begin
# ---------------

def saved.of(+two: Nat, x: S.Cpu, +m: Mm.Buffers, +v: Mm.Buffers, +vw: S.View.of(m, 0n, two, v), h: S.Cpu.saved(x, m)) -> S.Cpu.saved(x, v):
  match x h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} g:
      Bm.saved.view(two, pc, fp, alt, sp, acc, m, v, vw, g)

def status.of(+m: Mm.Buffers, h: Sigma<&2, &2, U32, x => {Me.Read(m, 0, 0) == Some{x} : MU()}>) -> Hp.Ex(U32, q => S.Control.is(m, 0, q)):
  (+q, +r) = h
  (q, r)

def status(+m: Mm.Buffers, h: W.In(m, 0, 0)) -> Hp.Ex(U32, q => S.Control.is(m, 0, q)):
  status.of(m, Ce.buf.in.read(m, 0, 0, h))

def asked.at(+k: Nat, +z: X.Fixed, +s: Fl.Step, +o: Br.Says, +xs: X.Bs(), +x: S.Cpu, +m: Mm.Buffers, +q: U32, +cq: S.Control.is(m, 0, q), +sv: S.Cpu.saved(x, m), +fine: Hp.Ex(U32, n => Fi.Fine(m, N.Prog.two(X.Fixed.g(z)), n)), +be: Fi.Behind(m, N.Prog.two(X.Fixed.g(z))), +five: S.Control.is(m, 5, 0), +c: Br.Count.zero(m), +me: Br.Memory(m),
  h: So.Way(k, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, X.Nonzero(Sv.Spirv.control(m, 0)), o, xs, x, Fi.Slice(m, 0n, N.Prog.two(X.Fixed.g(z))))) -> X.Ahead.way(False{}, k, X.Fixed.driver(z), o, X.Fixed.g(z), X.Fixed.x(z), s, xs, m):
  +two = N.Prog.two(X.Fixed.g(z))
  +v = Fi.Slice(m, 0n, two)
  +vw = {Zs.view(m, two, fine) : S.View.of(m, 0n, two, v)}
  +sh = Mo.shared(two, v, m, vw)
  +cv = {Mo.word(two, v, m, 0n, q, vw, {==}, cq) : S.Control.is(v, 0, q)}
  (v, (x, (((vw, saved.of(two, x, m, v, vw, sv)), ((Zs.blank(v, two, Zs.zeros(m, two, fine, be)), Zs.rest(X.Fixed.g(z), m, fine, be)), (((q, cv), Mo.five(two, v, m, vw, five)), (Mo.memory(v, m, sh, me), Mo.count(two, v, m, vw, sh, c))))),
    (%Equal.trans(U32, Sv.Spirv.control(m, 0), q, Sv.Spirv.control(v, 0), Bh.control(m, 0, q, cq), Equal.sym(U32, Sv.Spirv.control(v, 0), q, Bh.control(v, 0, q, cv))) : So.Way(k, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, Bh.Keep(_), o, xs, x, v); h))))

# LEMMA: the program has got the slices, and no call was there yet
def begins(start: Bool, +k: Nat, +z: X.Fixed, +s: Fl.Step, +o: Br.Says, +xs: X.Bs(), +x: S.Cpu, +m: Mm.Buffers, +fw: A.Fits(N.Prog.two(X.Fixed.g(z))), +q: U32, +cq: S.Control.is(m, 0, q), +sv: S.Cpu.saved(x, m), +five: S.Control.is(m, 5, 0), b: X.Blanks(start, X.Fixed.g(z), m),
  h: So.Begins.if(start, k, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, X.Nonzero(Sv.Spirv.control(m, 0)), o, xs, x, m)) -> X.Slices(N.Prog.two(X.Fixed.g(z)), m) & X.Ahead.way(False{}, k, X.Fixed.driver(z), o, X.Fixed.g(z), X.Fixed.x(z), s, xs, m):
  match start b h:
    case True{} +bl Tuple{Tuple{Tuple{+c, +sl}, +me}, w}:
      +two = N.Prog.two(X.Fixed.g(z))
      +fine = {Ea.fine(two, m, fw, sl) : Hp.Ex(U32, n => Fi.Fine(m, two, n))}
      +be = {Ea.behind(X.Fixed.g(z), m, bl, fine) : Fi.Behind(m, two)}
      (((fine, sl), be), asked.at(k, z, s, o, xs, x, m, q, cq, sv, fine, be, five, c, me, w(Fi.Slice(m, 0n, two))(Zs.view(m, two, fine))))
    case False{} _ no:
      Empty.absurd(X.Slices(N.Prog.two(X.Fixed.g(z)), m) & X.Ahead.way(False{}, k, X.Fixed.driver(z), o, X.Fixed.g(z), X.Fixed.x(z), s, xs, m), no)

# The next dispatch finds the program
# -----------------------------------

def move.at(+m: Mm.Buffers, +u: Mm.Buffers, +j: U32, +x: U32, +n: U32, +s: {W.Size(m, 0) == Some{n} : MU()}, +r: S.Yes(U32.is_le(16384, n)), +l: S.Yes(U32.is_lt(j, 16384)), +g: Gs.Grown(m, j, u), c: S.Control.is(m, j, x)) -> S.Control.is(u, j, x):
  Equal.trans(MU(), Me.Read(u, 0, j), Me.Read(m, 0, j), Some{x}, Equal.sym(MU(), Me.Read(m, 0, j), Me.Read(u, 0, j), Gs.same(m, j, u, n, s, Q.lt.le.trans(j, 16384, n, l, r), g)), c)

def move(+m: Mm.Buffers, +u: Mm.Buffers, +j: U32, +x: U32, +l: S.Yes(U32.is_lt(j, 16384)), +fi: Pg.First(m), +g: Gs.Grown(m, j, u), +c: S.Control.is(m, j, x)) -> S.Control.is(u, j, x):
  (+n, (+s, (+r, _))) = fi
  move.at(m, u, j, x, n, s, r, l, g, c)

def word(+q: X.Asking, +m: Mm.Buffers, +most: U32, +m1: Mm.Buffers, +n: Nat, +h: Gs.Serves(q, m, most, m1), +fi: Pg.First(m), +j: U32, +x: U32, +f: St.Far(j), +l: S.Yes(U32.is_lt(j, 16384)), +c: S.Control.is(m, j, x)) -> S.Control.is(Md.Ready(m1, n), j, x):
  move(m, Md.Ready(m1, n), j, x, l, fi, Gs.ready(q, m, most, m1, n, j, f, h), c)

def saved.on(x: S.Cpu, +q: X.Asking, +m: Mm.Buffers, +most: U32, +m1: Mm.Buffers, +n: Nat, +h: Gs.Serves(q, m, most, m1), +fi: Pg.First(m), c: S.Cpu.saved(x, m)) -> S.Cpu.saved(x, Md.Ready(m1, n)):
  match x c:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{+a, Tuple{+b, Tuple{+d, Tuple{+e, +f}}}}:
      (word(q, m, most, m1, n, h, fi, 6, pc, {==}, {==}, a), (word(q, m, most, m1, n, h, fi, 7, fp, {==}, {==}, b), (word(q, m, most, m1, n, h, fi, 8, alt, {==}, {==}, d), (word(q, m, most, m1, n, h, fi, 9, sp, {==}, {==}, e), word(q, m, most, m1, n, h, fi, 10, acc, {==}, {==}, f)))))

def zero(+u: Mm.Buffers, +t: Nat, +fi: Pg.First(u)) -> S.Control.is(Md.Ready(u, t), 0, 0):
  +w = Sv.Spirv.with_control(u, 0, 0)
  +f1 = {Pg.first.at(u, w, Hf.size(u, 0, 0), fi) : Pg.First(w)}
  Equal.trans(MU(), Me.Read(Md.Ready(u, t), 0, 0), Me.Read(w, 0, 0), Some{0}, Wh.kept(w, 2, U32.from_nat(t), 0, in.at(w, 2, {==}, f1), {==}), W.there(u, 0, 0, 0, w, Wh.puts(u, 0, 0, in.at(u, 0, {==}, fi))))

def count(+two: Nat, +u: Mm.Buffers, +t: Nat, +f: A.Fits(two), +fi: Pg.First(u), c: So.Early.count(u)) -> So.Early.count(Md.Ready(u, t)):
  +w = Sv.Spirv.with_control(u, 0, 0)
  +f1 = {Pg.first.at(u, w, Hf.size(u, 0, 0), fi) : Pg.First(w)}
  Tw.early.count(two, w, Md.Ready(u, t), far(two, f, w, 2, U32.from_nat(t), {==}, in.at(w, 2, {==}, f1)), beside(w, 2, U32.from_nat(t)), Tw.early.count(two, u, w, far(two, f, u, 0, 0, {==}, in.at(u, 0, {==}, fi)), beside(u, 0, 0), c))

def turns(+j: Nat, +start: Bool, +z: X.Fixed, +s: Fl.Step, +keep: Bool, +o: Br.Says, +xs: X.Bs(), +x: S.Cpu, +u: Mm.Buffers, +t: Nat, +f: A.Fits(N.Prog.two(X.Fixed.g(z))), +fi: Pg.First(u), h: Early(j, start, z, s, keep, o, xs, x, Br.Served(u))) -> Early(j, start, z, s, keep, o, xs, x, Md.Ready(u, t)):
  +w = Sv.Spirv.with_control(u, 0, 0)
  +f1 = {Pg.first.at(u, w, Hf.size(u, 0, 0), fi) : Pg.First(w)}
  Tw.early(j, start, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, keep, o, xs, x, w, Md.Ready(u, t), f, Hf.size(w, 2, U32.from_nat(t)), early.twin(N.Prog.two(X.Fixed.g(z)), w, 2, U32.from_nat(t), in.at(w, 2, {==}, f1), {==}, turns.twin(True{}, N.Prog.two(X.Fixed.g(z)), f, w, U32.from_nat(t), in.at(w, 2, {==}, f1))), h)

# the state behind the answer
def Next(+k: Nat, +z: X.Fixed, +b: Bool, +o: Br.Says, +s: Fl.Step, +xs1: X.Bs(), +m1: Mm.Buffers) -> Type:
  @+n: Nat -> Sigma<Nat, j => Gc.Le(j, k) & X.Ahead(True{}, b, j, z, o, s, xs1, Md.Ready(m1, n))>

# what stays in control: no slices, the registers, the word 5, and nothing behind the machines
def Stays(+start: Bool, +b: Bool, +z: X.Fixed, +x: S.Cpu, +m: Mm.Buffers) -> Data:
  Gc.And(Gc.And(S.Control.is(m, G.Wait.wide(), 0), {b == False{} : Bool}), Gc.And(S.Cpu.saved(x, m), Gc.And(S.Control.is(m, 5, 0), Gc.And(X.Blanks(start, X.Fixed.g(z), m), Ze.Zeros(m)))))

def next(+k: Nat, +z: X.Fixed, +b: Bool, +o: Br.Says, +s: Fl.Step, +xs1: X.Bs(), +m: Mm.Buffers, +m1: Mm.Buffers, +q: X.Asking, +start: Bool, +x: S.Cpu, +n: Nat, +fw: A.Fits(N.Prog.two(X.Fixed.g(z))), +sv: Gs.Serves(q, m, X.Fixed.most(z), m1), +fi: Pg.First(m), +st: Stays(start, b, z, x, m), h: On(k, start, z, s, o, x, xs1, m1)) ->
  Sigma<Nat, j => Gc.Le(j, k) & X.Ahead(True{}, b, j, z, o, s, xs1, Md.Ready(m1, n))>:
  ((+wi, +bf), (+r, (+five, (+bl, +zm)))) = st
  (+c, (+j, (+le, (+keep, e)))) = h
  +most = X.Fixed.most(z)
  +f1 = {Gs.first(q, m, most, m1, sv) : Pg.First(m1)}
  (j, (le, Inr{(x, (keep, (start, ((((word(q, m, most, m1, n, sv, fi, G.Wait.wide(), 0, {==}, {==}, wi), bf), (Inl{saved.on(x, q, m, most, m1, n, sv, fi, r)}, zero(m1, n, f1))), (word(q, m, most, m1, n, sv, fi, 5, 0, {==}, {==}, five), (count(N.Prog.two(X.Fixed.g(z)), m1, n, fw, f1, c), Bl.blanks(start, X.Fixed.g(z), q, m, most, m1, n, zm, sv, bl)))),
    turns(j, start, z, s, keep, o, xs1, x, m1, n, fw, f1, e)))))}))
