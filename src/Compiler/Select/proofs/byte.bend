# selection: Rt.byte
# ==================
#
# Law byte (done_spec.bend). Rt.bits reads a constructor for each bit (ctor_open.bend), and
# Rt.bit another one for the bit itself. byte_read.bend says that Flow reads the same.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Program/impl.bend as Pg
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
import ../../Runtime/proofs/gc_fits.bend as Ft
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_arm.bend as Sm
import ./sim_good.bend as Sg
import ./rt_kit.bend as Rk
import ./rt_fields.bend as Rf
import ./turn_input.bend as Ti
import ./done_spec.bend as Ds
import ./done_read.bend as Dr
import ./ctor_open.bend as Co
import ./byte_read.bend as Rd
import ../../../Shared/proofs/split.bend as By

# Heaps with a new memory
# -----------------------

# the run r of n steps ends with the word w, and only the memory of h is new; or it takes more
# steps, and n is below b
def Ends(+h: Ss.Here, +a: Nat, +k: Nat, +b: Nat, +n: Nat, +w: Nt.Wd, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(b, n, r), Hp.Ex(List<&2, Nt.Wd>, m => Gc.And({r == Nt.Res.ret{w, Ss.Here.state(Ds.Here.with(h, m))} : Nt.Res}, Ds.Here.keeps(h, m, a, k))))

def ends.eq(-h: Ss.Here, -a: Nat, -k: Nat, -b: Nat, -n: Nat, -w: Nt.Wd, -r: Nt.Res, -q: Nt.Res, e: {r == q : Nt.Res}, g: Ends(h, a, k, b, n, w, q)) -> Ends(h, a, k, b, n, w, r):
  %Equal.sym(Nt.Res, r, q, e) : Ends(h, a, k, b, n, w, _)
  g

def ends.word(-h: Ss.Here, -a: Nat, -k: Nat, -b: Nat, -n: Nat, -w: Nt.Wd, -v: Nt.Wd, -r: Nt.Res, e: {v == w : Nt.Wd}, g: Ends(h, a, k, b, n, v, r)) -> Ends(h, a, k, b, n, w, r):
  %e : Ends(h, a, k, b, n, _, r)
  g

def ends.less(-h: Ss.Here, -a: Nat, -k: Nat, +b: Nat, +c: Nat, +le: Gc.Le(b, c), +n: Nat, -w: Nt.Wd, -r: Nt.Res, g: Ends(h, a, k, b, n, w, r)) -> Ends(h, a, k, c, n, w, r):
  match g:
    case Inl{Tuple{e, lt}}:
      Inl{(e, K.lt.le.lt(n, b, c, lt, le))}
    case Inr{_}:
      g

# one step before
def ends.step(-h: Ss.Here, -a: Nat, -k: Nat, -b: Nat, -n: Nat, -w: Nt.Wd, -r: Nt.Res, g: Ends(h, a, k, b, n, w, r)) -> Ends(h, a, k, 1n+b, 1n+n, w, r):
  match g:
    case Inl{Tuple{e, lt}}:
      Inl{(e, lt)}
    case Inr{_}:
      g

# a run from the heap with the memory m
def ends.after(+h: Ss.Here, +m: List<&2, Nt.Wd>, +a: Nat, +k: Nat, -b: Nat, -n: Nat, +w: Nt.Wd, +r: Nt.Res, +one: Ds.Here.keeps(h, m, a, k), g: Ends(Ds.Here.with(h, m), a, k, b, n, w, r)) -> Ends(h, a, k, b, n, w, r):
  match g:
    case Inl{_}:
      g
    case Inr{Tuple{+m2, Tuple{e, two}}}:
      Inr{(m2, ((%{\{Ss.Here: _ => _ => _ => _ => _ => {==}; \{}} : @h3: Ss.Here -> {Ds.Here.with(Ds.Here.with(h3, m), m2) == Ds.Here.with(h3, m2) : Ss.Here}}(h) : {r == Nt.Res.ret{w, Ss.Here.state(_)} : Nt.Res}; e : {r == Nt.Res.ret{w, Ss.Here.state(Ds.Here.with(h, m2))} : Nt.Res}), {\{Ss.Here: +m0 => _ => _ => +new => +old => \{Tuple: ka => \{Tuple: wa => _ => \{Tuple: kb => \{Tuple: wb => fb => (Ah.keeps.trans(m0, new, old, m, new, old, m2, new, old, ka, kb), (Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(k, m2, a), Hp.Mem.words(k, m, a), Hp.Mem.words(k, m0, a), wb, wa), fb)); \{}}; \{}}; \{}}; \{}}; \{}} : @h2: Ss.Here -> @one2: Ds.Here.keeps(h2, m, a, k) -> @two2: Ds.Here.keeps(Ds.Here.with(h2, m), m2, a, k) -> Ds.Here.keeps(h2, m2, a, k)}(h, one, two)))}

def with.live(x: Ss.Fix, h: Ss.Here, +m: List<&2, Nt.Wd>, -a: Nat, -k: Nat, keeps: Ds.Here.keeps(h, m, a, k), live: Ss.Here.live(x, h)) -> Ss.Here.live(x, Ds.Here.with(h, m)):
  match h keeps:
    case Ss.Here{m0, r, g, new, old} Tuple{_, Tuple{_, flats}}:
      Sh.flats.in(x, m0, m, r, g, new, old, live, flats)

def with.spare(x: Ss.Fix, h: Ss.Here, -m: List<&2, Nt.Wd>, spare: Ds.Here.spare(x, h)) -> Ds.Here.spare(x, Ds.Here.with(h, m)):
  match x h:
    case Ss.Fix{_, _, _, _, _} Ss.Here{_, _, _, _, _}:
      spare

def with.past(h: Ss.Here, -m: List<&2, Nt.Wd>, -a: Nat, past: Ds.Here.past(h, a)) -> Ds.Here.past(Ds.Here.with(h, m), a):
  match h:
    case Ss.Here{_, _, _, _, _}:
      past

# Instructions
# ------------

def No() -> Nt.Ins:
  Rt.Ret(Nt.Wd.none{})

def no.run(+x: Ss.Fix, +n: Nat, +ls: List<&2, Nt.Wd>, +c: Ss.Here) -> {Rf.Runs(x, n, No(), ls, c) == Nt.Res.ret{Nt.Wd.none{}, Ss.Here.state(c)} : Nt.Res}:
  Sr.run.ret(n, Nt.Exp.imm{Nt.Wd.none{}}, ls, Ss.Here.state(c), Ss.Fix.fs(x), Nt.Wd.none{}, Rk.exp.imm(c, Nt.Wd.none{}, ls))

# the word w in the heap with the memory m
def ret.ends(+h: Ss.Here, +m: List<&2, Nt.Wd>, +a: Nat, +k: Nat, -b: Nat, -n: Nat, +w: Nt.Wd, +r: Nt.Res, keeps: Ds.Here.keeps(h, m, a, k), e: {r == Nt.Res.ret{w, Ss.Here.state(Ds.Here.with(h, m))} : Nt.Res}) -> Ends(h, a, k, b, n, w, r):
  Inr{(m, (e, keeps))}

# whether the constructor u in the local i has the name j and l fields
def exact.if(+x: Ss.Fix, +n: Nat, +j: List<&2, Word(8n)>, +l: Nat, +i: Nat, +e: Nt.Ins, +f: Nt.Ins, +ls: List<&2, Nt.Wd>, +c: Ss.Here, +u: Fl.Val, +w: Nt.Wd, g: {Nt.Wds.get(ls, i) == Some{w} : Maybe<&2, Nt.Wd>}, +nn: {Sl.Tree.named(j) == Sl.Tree.none{} : Sl.Tree}, o: Co.Opened(c, u, w)) ->
  {Rf.Runs(x, n, Rt.If.ctor(j, l, Rt.L(i), e, f), ls, c) == Rf.Runs(x, n, Sr.Pick(Co.Is.exact(Fl.Val.view(u), j, l), e, f), ls, c) : Nt.Res}:
  Sr.run.if(n, Co.Is.exact(Fl.Val.view(u), j, l), Nt.Test.exact{j, l}, Rt.L(i), Sl.Exp.any(), e, f, ls, Ss.Here.state(c), Ss.Fix.fs(x), Rk.test.one(c, Nt.Test.exact{j, l}, Rt.L(i), ls, w, Co.Is.exact(Fl.Val.view(u), j, l), Rk.exp.loc(c, i, ls, w, g), Co.open.exact(u, c, w, j, l, nn, o)))

# Rt.bit
# ------

def Bit.name(b: Bool) -> List<&2, Word(8n)>:
  Nt.Name.bool(b)

def Bit.no() -> Nt.Ins:
  Rt.If.ctor(Bit.name(False{}), 0n, Rt.L(1n), Rt.Ret(Nt.Wd.ctor{Bit.name(False{})}), No())

def Bit.test() -> Nt.Ins:
  Rt.If.ctor(Bit.name(True{}), 0n, Rt.L(1n), Rt.Ret(Nt.Wd.ctor{Bit.name(True{})}), Bit.no())

def Bit.code() -> Nt.Ins:
  Rt.Ctor(Rt.L(0n), Bit.test())

def Bit.word(b: Maybe<&2, Bool>) -> Nt.Wd:
  match b:
    case Some{b0}:
      Nt.Wd.ctor{Bit.name(b0)}
    case None{}:
      Nt.Wd.none{}

def ctor.ret(+x: Ss.Fix, +n: Nat, +j: List<&2, Word(8n)>, +ls: List<&2, Nt.Wd>, +c: Ss.Here) -> {Rf.Runs(x, n, Rt.Ret(Nt.Wd.ctor{j}), ls, c) == Nt.Res.ret{Nt.Wd.ctor{j}, Ss.Here.state(c)} : Nt.Res}:
  Sr.run.ret(n, Nt.Exp.imm{Nt.Wd.ctor{j}}, ls, Ss.Here.state(c), Ss.Fix.fs(x), Nt.Wd.ctor{j}, Rk.exp.imm(c, Nt.Wd.ctor{j}, ls))

# The bits
# --------

# the bits acc, then the bits u
def Glue(l: Nat, +j: Nat, acc: Word(j), u: Word(l)) -> Nt.Wd:
  match l u:
    case 0n WNil{}:
      Nt.Wd.word{j, acc}
    case 1n+p WCon{c, t}:
      Glue(p, 1n+j, Nt.Word.snoc(j, acc, c), t)

# the word that Rt.bits gives after the bits acc, when m are the bits left
def Out(+l: Nat, +j: Nat, acc: Word(j), m: Maybe<&2, Word(l)>) -> Nt.Wd:
  match m:
    case Some{u}:
      Glue(l, j, acc, u)
    case None{}:
      Nt.Wd.none{}

def glue.all(u: Word(8n)) -> {Glue(8n, 0n, WNil{}, u) == Nt.Wd.word{8n, u} : Nt.Wd}:
  match u:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def bits.fit(+p: Nat, +j: Nat, +le: Gc.Le(Nat.add(1n+p, j), 8n)) -> {Nat.is_le(1n+j, 32n) == True{} : Bool}:
  L.le([p, j], [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.C{8n}}], L.P{L.C{1n}, L.V{1n}}, L.C{32n}, (le, {==}))

# The code of Rt.bits
# -------------------

# after Rt.bit, whose word is in the local 6
def Bits.more() -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.L(6n), No(), Rt.Go(Rt.Rt.bits(), [Rt.L(5n), Nt.Exp.op{Nt.Op.snoc{}, Rt.L(6n), Rt.L(1n)}, Rt.Sub(Rt.L(2n), Rt.N(1n))]))

def Bits.call() -> Nt.Ins:
  Nt.Ins.call{Rt.Rt.bit(), [Rt.L(4n)], Bits.more()}

def Bits.rest() -> Nt.Ins:
  Nt.Ins.let{Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(3n), 1n}, Bits.call()}

def Bits.con() -> Nt.Ins:
  Nt.Ins.let{Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(3n), 0n}, Bits.rest()}

def Bits.step() -> Nt.Ins:
  Rt.If.ctor(Pg.Program.name.wcon(), 2n, Rt.L(3n), Bits.con(), No())

def Bits.last() -> Nt.Ins:
  Rt.If.ctor(Pg.Program.name.wnil(), 0n, Rt.L(3n), Nt.Ins.ret{Rt.L(1n)}, No())

def Bits.code() -> Nt.Ins:
  Rt.Eq(Rt.L(2n), Rt.N(0n), Rt.Ctor(Rt.L(0n), Bits.last()), Rt.Ctor(Rt.L(0n), Bits.step()))

def bits.found(x: Ss.Fix) -> {Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{Rt.Rt.bits()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.bits()}, 3n, Bits.code()}} : Maybe<&2, Nt.Fun>}:
  match x:
    case Ss.Fix{_, _, _, _, _}:
      {==}

# w: the bits that are left, l of them; acc: the j bits before
def Args(+w: Nt.Wd, +j: Nat, +acc: Word(j), +l: Nat) -> List<&2, Nt.Wd>:
  [w, Nt.Wd.word{j, acc}, Nt.Wd.num{l}]

# the run r ends with the word w in the heap h
def ends.self(+h: Ss.Here, +a: Nat, +k: Nat, -b: Nat, -n: Nat, +w: Nt.Wd, +r: Nt.Res, e: {r == Nt.Res.ret{w, Ss.Here.state(h)} : Nt.Res}, s: Hp.Ex(List<&2, Nt.Wd>, m => Gc.And({Ds.Here.with(h, m) == h : Ss.Here}, Ds.Here.keeps(h, m, a, k)))) -> Ends(h, a, k, b, n, w, r):
  (+m, (+eh, keeps)) = s
  Inr{(m, ((%Equal.sym(Ss.Here, Ds.Here.with(h, m), h, eh) : {r == Nt.Res.ret{w, Ss.Here.state(_)} : Nt.Res}; e : {r == Nt.Res.ret{w, Ss.Here.state(Ds.Here.with(h, m))} : Nt.Res}), keeps))}

# A constructor of two fields
# ---------------------------

# the constructor t is no wcon of two fields, or it is one with the fields b and r
def Two(+p: Nat, +t: Maybe<&2, Fl.View>) -> Data:
  Gc.Alt(Gc.And({Co.Is.exact(t, Pg.Program.name.wcon(), 2n) == False{} : Bool}, {Rd.Step.of(p, t) == None{} : Maybe<&2, Word(1n+p)>}),
    Hp.Ex(List<&2, Word(8n)>, k => Hp.Ex(Fl.Val, b => Hp.Ex(Fl.Val, r => Gc.And({t == Some{Fl.View{k, Fl.Val.con{b, Fl.Val.con{r, Fl.Val.nil{}}}}} : Maybe<&2, Fl.View>}, {Sd.Name.is_eq(k, Pg.Program.name.wcon()) == True{} : Bool})))))

def two.end(vs: Fl.Val, +p: Nat, +k: List<&2, Word(8n)>, +b: Fl.Val, +r: Fl.Val, good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> Two(p, Some{Fl.View{k, Fl.Val.con{b, Fl.Val.con{r, vs}}}}):
  match vs:
    case Fl.Val.lab{_}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, Fl.Val.con{r, vs}}}}), good)
    case Fl.Val.rfl{}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, Fl.Val.con{r, vs}}}}), good)
    case Fl.Val.opq{}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, Fl.Val.con{r, vs}}}}), good)
    case Fl.Val.tup{_, _, _}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, Fl.Val.con{r, vs}}}}), good)
    case Fl.Val.ctor{_, _}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, Fl.Val.con{r, vs}}}}), good)
    case Fl.Val.nat{_}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, Fl.Val.con{r, vs}}}}), good)
    case Fl.Val.u32{_}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, Fl.Val.con{r, vs}}}}), good)
    case Fl.Val.word{_, _}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, Fl.Val.con{r, vs}}}}), good)
    case Fl.Val.odd{_}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, Fl.Val.con{r, vs}}}}), good)
    case Fl.Val.fun{_, _}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, Fl.Val.con{r, vs}}}}), good)
    case Fl.Val.exp{_, _}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, Fl.Val.con{r, vs}}}}), good)
    case Fl.Val.nil{}:
      By.bool.of(Sd.Name.is_eq(k, Pg.Program.name.wcon()), e => Two(p, Some{Fl.View{k, Fl.Val.con{b, Fl.Val.con{r, Fl.Val.nil{}}}}}), +ek => Inr{(k, (b, (r, ({==}, ek))))}, +ek => Inl{((%Equal.sym(Bool, Sd.Name.is_eq(k, Pg.Program.name.wcon()), False{}, ek) : {Bool.and(_, True{}) == False{} : Bool}; {==}), (%Equal.sym(Bool, Sd.Name.is_eq(k, Pg.Program.name.wcon()), False{}, ek) : {Pg.Program.unword.con(p, _, Rd.Bit.of(Dr.Read(b)), Pg.Program.unword(p, Fs.Val.term(r, False{}))) == None{} : Maybe<&2, Word(1n+p)>}; {==}))})
    case Fl.Val.con{_, _}:
      Inl{(K.and.f(Sd.Name.is_eq(k, Pg.Program.name.wcon())), {==})}

def two.rest(vs: Fl.Val, +p: Nat, +k: List<&2, Word(8n)>, +b: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> Two(p, Some{Fl.View{k, Fl.Val.con{b, vs}}}):
  match vs:
    case Fl.Val.lab{_}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, vs}}}), good)
    case Fl.Val.rfl{}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, vs}}}), good)
    case Fl.Val.opq{}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, vs}}}), good)
    case Fl.Val.tup{_, _, _}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, vs}}}), good)
    case Fl.Val.ctor{_, _}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, vs}}}), good)
    case Fl.Val.nat{_}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, vs}}}), good)
    case Fl.Val.u32{_}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, vs}}}), good)
    case Fl.Val.word{_, _}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, vs}}}), good)
    case Fl.Val.odd{_}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, vs}}}), good)
    case Fl.Val.fun{_, _}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, vs}}}), good)
    case Fl.Val.exp{_, _}:
      K.ff(Two(p, Some{Fl.View{k, Fl.Val.con{b, vs}}}), good)
    case Fl.Val.nil{}:
      Inl{(K.and.f(Sd.Name.is_eq(k, Pg.Program.name.wcon())), {==})}
    case Fl.Val.con{+a0, +b0}:
      two.end(b0, p, k, b, a0, Rk.field.rest(a0, b0, good))

def two.of(t: Maybe<&2, Fl.View>, +p: Nat, +good: Ss.T(Sg.Fields.good(t))) -> Two(p, t):
  match t:
    case Some{Fl.View{+k, +vs}}:
      match vs:
        case Fl.Val.lab{_}:
          K.ff(Two(p, Some{Fl.View{k, vs}}), good)
        case Fl.Val.rfl{}:
          K.ff(Two(p, Some{Fl.View{k, vs}}), good)
        case Fl.Val.opq{}:
          K.ff(Two(p, Some{Fl.View{k, vs}}), good)
        case Fl.Val.tup{_, _, _}:
          K.ff(Two(p, Some{Fl.View{k, vs}}), good)
        case Fl.Val.ctor{_, _}:
          K.ff(Two(p, Some{Fl.View{k, vs}}), good)
        case Fl.Val.nat{_}:
          K.ff(Two(p, Some{Fl.View{k, vs}}), good)
        case Fl.Val.u32{_}:
          K.ff(Two(p, Some{Fl.View{k, vs}}), good)
        case Fl.Val.word{_, _}:
          K.ff(Two(p, Some{Fl.View{k, vs}}), good)
        case Fl.Val.odd{_}:
          K.ff(Two(p, Some{Fl.View{k, vs}}), good)
        case Fl.Val.fun{_, _}:
          K.ff(Two(p, Some{Fl.View{k, vs}}), good)
        case Fl.Val.exp{_, _}:
          K.ff(Two(p, Some{Fl.View{k, vs}}), good)
        case Fl.Val.nil{}:
          Inl{(K.and.f(Sd.Name.is_eq(k, Pg.Program.name.wcon())), {==})}
        case Fl.Val.con{+a0, +b0}:
          two.rest(b0, p, k, a0, Rk.field.rest(a0, b0, good))
    case None{}:
      Inl{({==}, {==})}

def made.good(u: Fl.Val, c: Ss.Here, +j: Nat, m: Co.Made(u, c, j)) -> Ss.T(Sg.Fields.good(Fl.Val.view(u))):
  match u c m:
    case Fl.Val.ctor{_, _} Ss.Here{_, _, _, _, _} Tuple{good, _}:
      good
    case Fl.Val.odd{_} Ss.Here{_, _, _, _, _} _:
      {==}
    case Fl.Val.lab{_} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Ss.T(Sg.Fields.good(Fl.Val.view(u))), no)
    case Fl.Val.rfl{} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Ss.T(Sg.Fields.good(Fl.Val.view(u))), no)
    case Fl.Val.opq{} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Ss.T(Sg.Fields.good(Fl.Val.view(u))), no)
    case Fl.Val.tup{_, _, _} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Ss.T(Sg.Fields.good(Fl.Val.view(u))), no)
    case Fl.Val.nat{_} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Ss.T(Sg.Fields.good(Fl.Val.view(u))), no)
    case Fl.Val.u32{_} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Ss.T(Sg.Fields.good(Fl.Val.view(u))), no)
    case Fl.Val.word{_, _} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Ss.T(Sg.Fields.good(Fl.Val.view(u))), no)
    case Fl.Val.fun{_, _} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Ss.T(Sg.Fields.good(Fl.Val.view(u))), no)
    case Fl.Val.exp{_, _} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Ss.T(Sg.Fields.good(Fl.Val.view(u))), no)
    case Fl.Val.nil{} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Ss.T(Sg.Fields.good(Fl.Val.view(u))), no)
    case Fl.Val.con{_, _} Ss.Here{_, _, _, _, _} no:
      Empty.absurd(Ss.T(Sg.Fields.good(Fl.Val.view(u))), no)

# the fields of a constructor in a local are good
def opened.good(+u: Fl.Val, +c: Ss.Here, +w: Nt.Wd, o: Co.Opened(c, u, w)) -> Ss.T(Sg.Fields.good(Fl.Val.view(u))):
  match o:
    case Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{good, _}}}}}:
      Sg.view.good(u, good)
    case Inr{Tuple{+j, Tuple{_, m}}}:
      made.good(u, c, j, m)

# The step
# --------

# what Rt.bits does with p bits left, in any heap
def Again(+x: Ss.Fix, +a: Nat, +k: Nat, +p: Nat) -> Type:
  @+c: Ss.Here -> @+live: Ss.Here.live(x, c) -> @+spare: Ds.Here.spare(x, c) -> @+past: Ds.Here.past(c, a) -> @+v: Fl.Val -> @+term: Ss.T(Fl.Val.is_term(v)) -> @+good: Ss.T(Re.Val.is_good(v, Re.Place.value{})) -> @+w: Nt.Wd -> @+holds: Ss.Here.holds(c, Re.Tree.of(v), w) ->
    @+j: Nat -> @+acc: Word(j) -> @+fit: Gc.Le(Nat.add(p, j), 8n) -> @+n: Nat ->
      Ends(c, a, k, Nat.add(p, 2n+Ss.Helper.steps(x)), n, Out(p, j, acc, Pg.Program.unword(p, Fs.Val.term(v, False{}))), Ss.Helper.run(x, n, Rt.Rt.bits(), Args(w, j, acc, p), c))

# the test of the number of the bits left
def bits.pick(l: Nat, +x: Ss.Fix, +n: Nat, +c: Ss.Here, +w: Nt.Wd, +j: Nat, +acc: Word(j)) ->
  {Ss.Helper.run(x, n, Rt.Rt.bits(), Args(w, j, acc, l), c) == Rf.Runs(x, n, Rt.Ctor(Rt.L(0n), Bool.pick(Nt.Ins, Nat.is_eq(l, 0n), Bits.last(), Bits.step())), Args(w, j, acc, l), c) : Nt.Res}:
  match l:
    case 0n:
      +ls = Args(w, j, acc, 0n)
      +one = Rt.Ctor(Rt.L(0n), Bits.last())
      +two = Rt.Ctor(Rt.L(0n), Bits.step())
      Equal.trans(Nt.Res, Ss.Helper.run(x, n, Rt.Rt.bits(), ls, c), Rf.Runs(x, n, Bits.code(), ls, c), Rf.Runs(x, n, one, ls, c), Rk.fn.run(n, Nt.Fn.rt{Rt.Rt.bits()}, 3n, Bits.code(), ls, Ss.Here.state(c), Ss.Fix.fs(x), bits.found(x), {==}),
        Sr.run.if(n, True{}, Nt.Test.eq{}, Rt.L(2n), Rt.N(0n), one, two, ls, Ss.Here.state(c), Ss.Fix.fs(x), Rk.test.two(c, Nt.Test.eq{}, Rt.L(2n), Rt.N(0n), ls, Nt.Wd.num{0n}, Nt.Wd.num{0n}, Some{True{}}, Rk.exp.loc(c, 2n, ls, Nt.Wd.num{0n}, {==}), Rk.exp.imm(c, Nt.Wd.num{0n}, ls), {==})))
    case 1n+(+p):
      +ls = Args(w, j, acc, 1n+p)
      +one = Rt.Ctor(Rt.L(0n), Bits.last())
      +two = Rt.Ctor(Rt.L(0n), Bits.step())
      Equal.trans(Nt.Res, Ss.Helper.run(x, n, Rt.Rt.bits(), ls, c), Rf.Runs(x, n, Bits.code(), ls, c), Rf.Runs(x, n, two, ls, c), Rk.fn.run(n, Nt.Fn.rt{Rt.Rt.bits()}, 3n, Bits.code(), ls, Ss.Here.state(c), Ss.Fix.fs(x), bits.found(x), {==}),
        Sr.run.if(n, False{}, Nt.Test.eq{}, Rt.L(2n), Rt.N(0n), one, two, ls, Ss.Here.state(c), Ss.Fix.fs(x), Rk.test.two(c, Nt.Test.eq{}, Rt.L(2n), Rt.N(0n), ls, Nt.Wd.num{1n+p}, Nt.Wd.num{0n}, Some{False{}}, Rk.exp.loc(c, 2n, ls, Nt.Wd.num{1n+p}, {==}), Rk.exp.imm(c, Nt.Wd.num{0n}, ls), {==})))

# LEMMA: Rt.bits gives the bits acc and then the l bits that v is, or none
def bits.ends(l: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +a: Nat, +k: Nat, +c: Ss.Here, +live: Ss.Here.live(x, c), +spare: Ds.Here.spare(x, c), +past: Ds.Here.past(c, a), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: Ss.Here.holds(c, Re.Tree.of(v), w), +j: Nat, +acc: Word(j), +fit: Gc.Le(Nat.add(l, j), 8n), +n: Nat) ->
  Ends(c, a, k, Nat.add(l, 2n+Ss.Helper.steps(x)), n, Out(l, j, acc, Pg.Program.unword(l, Fs.Val.term(v, False{}))), Ss.Helper.run(x, n, Rt.Rt.bits(), Args(w, j, acc, l), c)):
  match l:
    case 0n:
      +ls = Args(w, j, acc, 0n)
      +run = Rf.Runs(x, n, Rt.Ctor(Rt.L(0n), Bits.last()), ls, c)
      +out = Out(0n, j, acc, Pg.Program.unword(0n, Fs.Val.term(v, False{})))
      +old = Out(0n, j, acc, Rd.Zero.of(Dr.Read(v)))
      ends.eq(c, a, k, 2n+Ss.Helper.steps(x), n, out, Ss.Helper.run(x, n, Rt.Rt.bits(), ls, c), run, bits.pick(0n, x, n, c, w, j, acc), ends.less(c, a, k, 1n+Ss.Helper.steps(x), 2n+Ss.Helper.steps(x), L.le([Ss.Helper.steps(x)], Nil{}, L.P{L.C{1n}, L.V{0n}}, L.P{L.C{2n}, L.V{0n}}, {==}), n, out, run,
        ends.word(c, a, k, 1n+Ss.Helper.steps(x), n, out, old, run, (%Rd.zero.read(v, good) : {Out(0n, j, acc, _) == out : Nt.Wd}; {==} : {old == out : Nt.Wd}), {\{Inl: +w1565 => Inl{w1565}; \{Inr: \{Tuple: +m => \{Tuple: +w3 => \{Tuple: e => \{Tuple: keeps => o1 => (+c3 = Ds.Here.with(c, m); +ls2 = {[w, Nt.Wd.word{j, acc}, Nt.Wd.num{0n}, w3] : List<&2, Nt.Wd>}; +u = Dr.Val.read(v); ret.ends(c, m, a, k, 1n+Ss.Helper.steps(x), n, Out(0n, j, acc, Rd.Zero.of(Dr.Read(v))), run, keeps, Equal.trans(Nt.Res, run, Rf.Runs(x, n, Bits.last(), ls2, c3), Nt.Res.ret{Out(0n, j, acc, Rd.Zero.of(Dr.Read(v))), Ss.Here.state(c3)}, e, By.bool(Co.Is.exact(Fl.Val.view(u), Pg.Program.name.wnil(), 0n), b => @one: {Rf.Runs(x, n, Bits.last(), ls2, c3) == Rf.Runs(x, n, Sr.Pick(b, Nt.Ins.ret{Rt.L(1n)}, No()), ls2, c3) : Nt.Res} -> {Rf.Runs(x, n, Bits.last(), ls2, c3) == Nt.Res.ret{Out(0n, j, acc, Pg.Program.unword.nil(b)), Ss.Here.state(c3)} : Nt.Res}, one => Equal.trans(Nt.Res, Rf.Runs(x, n, Bits.last(), ls2, c3), Rf.Runs(x, n, Nt.Ins.ret{Rt.L(1n)}, ls2, c3), Nt.Res.ret{Nt.Wd.word{j, acc}, Ss.Here.state(c3)}, one, Sr.run.ret(n, Rt.L(1n), ls2, Ss.Here.state(c3), Ss.Fix.fs(x), Nt.Wd.word{j, acc}, Rk.exp.loc(c3, 1n, ls2, Nt.Wd.word{j, acc}, {==}))), one => Equal.trans(Nt.Res, Rf.Runs(x, n, Bits.last(), ls2, c3), Rf.Runs(x, n, No(), ls2, c3), Nt.Res.ret{Nt.Wd.none{}, Ss.Here.state(c3)}, one, no.run(x, n, ls2, c3)))(exact.if(x, n, Pg.Program.name.wnil(), 0n, 3n, Nt.Ins.ret{Rt.L(1n)}, No(), ls2, c3, u, w3, {==}, {==}, o1))))); \{}}; \{}}; \{}}; \{}}; \{}}} : @g2: Co.Goes(x, c, a, k, n, Bits.last(), Args(w, j, acc, 0n), Dr.Val.read(v), run) -> Ends(c, a, k, 1n+Ss.Helper.steps(x), n, Out(0n, j, acc, Rd.Zero.of(Dr.Read(v))), run)}(Co.open.run(x, fine, c, live, spare, v, term, good, w, holds, a, past, k, n, Rt.L(0n), Bits.last(), Args(w, j, acc, 0n), Rk.exp.loc(c, 0n, Args(w, j, acc, 0n), w, {==}))))))
    case 1n+(+p):
      +ls = Args(w, j, acc, 1n+p)
      +run = Rf.Runs(x, n, Rt.Ctor(Rt.L(0n), Bits.step()), ls, c)
      +out = Out(1n+p, j, acc, Pg.Program.unword(1n+p, Fs.Val.term(v, False{})))
      +old = Out(1n+p, j, acc, Rd.Step.of(p, Dr.Read(v)))
      ends.eq(c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, out, Ss.Helper.run(x, n, Rt.Rt.bits(), ls, c), run, bits.pick(1n+p, x, n, c, w, j, acc),
        ends.word(c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, out, old, run, (%Rd.step.read(v, p, good) : {Out(1n+p, j, acc, _) == out : Nt.Wd}; {==} : {old == out : Nt.Wd}),
          {\{Inl: o => ends.less(c, a, k, 1n+Ss.Helper.steps(x), 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), L.le([p, Ss.Helper.steps(x)], Nil{}, L.P{L.C{1n}, L.V{1n}}, L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}}, {==}), n, Out(1n+p, j, acc, Rd.Step.of(p, Dr.Read(v))), run, Inl{o}); \{Inr: \{Tuple: +m4 => \{Tuple: +w33 => \{Tuple: e6 => \{Tuple: +keeps5 => o13 => (+c1 = Ds.Here.with(c, m4); +u4 = Dr.Val.read(v); +o = {o13 : Co.Opened(c1, u4, w33)}; +run5 = Rf.Runs(x, n, Bits.step(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w33], c1); ends.eq(c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Out(1n+p, j, acc, Rd.Step.of(p, Dr.Read(v))), run, run5, e6, ends.after(c, m4, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Out(1n+p, j, acc, Rd.Step.of(p, Dr.Read(v))), run5, keeps5, {\{Inl: \{Tuple: e1 => e2 => (+ls7 = {[w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w33] : List<&2, Nt.Wd>}; +run4 = Rf.Runs(x, n, Bits.step(), ls7, c1); %Equal.sym(Maybe<&2, Word(1n+p)>, Rd.Step.of(p, Fl.Val.view(u4)), None{}, e2) : Ends(c1, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Out(1n+p, j, acc, _), run4); ends.self(c1, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Nt.Wd.none{}, run4, Equal.trans(Nt.Res, run4, Rf.Runs(x, n, Sr.Pick(Co.Is.exact(Fl.Val.view(u4), Pg.Program.name.wcon(), 2n), Bits.con(), No()), ls7, c1), Nt.Res.ret{Nt.Wd.none{}, Ss.Here.state(c1)}, exact.if(x, n, Pg.Program.name.wcon(), 2n, 3n, Bits.con(), No(), ls7, c1, u4, w33, {==}, {==}, o), (%Equal.sym(Bool, Co.Is.exact(Fl.Val.view(u4), Pg.Program.name.wcon(), 2n), False{}, e1) : {Rf.Runs(x, n, Sr.Pick(_, Bits.con(), No()), ls7, c1) == Nt.Res.ret{Nt.Wd.none{}, Ss.Here.state(c1)} : Nt.Res}; no.run(x, n, ls7, c1))), Co.with.self(x, c1, with.live(x, c, m4, a, k, keeps5, live), a, k))); \{}}; \{Inr: \{Tuple: +k0 => \{Tuple: +b4 => \{Tuple: +r2 => \{Tuple: +ev => +ek => (+t2 = {Some{Fl.View{k0, Fl.Val.con{b4, Fl.Val.con{r2, Fl.Val.nil{}}}}} : Maybe<&2, Fl.View>}; +ls6 = {[w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w33] : List<&2, Nt.Wd>}; +vs = {Fl.Val.con{r2, Fl.Val.nil{}} : Fl.Val}; +label = {(%Equal.sym(Maybe<&2, Fl.View>, Fl.Val.view(u4), t2, ev) : Ss.T(Nt.Label.is(Sv.View.label(_), Pg.Program.name.wcon())); ek) : Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(u4)), Pg.Program.name.wcon()))}; +ab = {(%Equal.sym(Maybe<&2, Fl.View>, Fl.Val.view(u4), t2, ev) : {Fl.Val.at(Sm.View.fields(_), 0n) == Some{b4} : Maybe<&2, Fl.Val>}; {==}) : {Fl.Val.at(Sm.Val.fields(u4), 0n) == Some{b4} : Maybe<&2, Fl.Val>}}; +ar = {(%Equal.sym(Maybe<&2, Fl.View>, Fl.Val.view(u4), t2, ev) : {Fl.Val.at(Sm.View.fields(_), 1n) == Some{r2} : Maybe<&2, Fl.Val>}; {==}) : {Fl.Val.at(Sm.Val.fields(u4), 1n) == Some{r2} : Maybe<&2, Fl.Val>}}; +good3 = {(%ev : Ss.T(Sg.Fields.good(_)); opened.good(u4, c1, w33, o)) : Ss.T(Re.Val.is_good(Fl.Val.con{b4, vs}, Re.Place.fields{}))}; +gv = Rk.field.rest(b4, vs, good3); +is2 = {(%Equal.sym(Maybe<&2, Fl.View>, Fl.Val.view(u4), t2, ev) : {Co.Is.exact(_, Pg.Program.name.wcon(), 2n) == True{} : Bool}; (%Equal.sym(Bool, Sd.Name.is_eq(k0, Pg.Program.name.wcon()), True{}, ek) : {Bool.and(_, True{}) == True{} : Bool}; {==})) : {Co.Is.exact(Fl.Val.view(u4), Pg.Program.name.wcon(), 2n) == True{} : Bool}}; +run3 = {Equal.trans(Nt.Res, Rf.Runs(x, n, Bits.step(), ls6, c1), Rf.Runs(x, n, Sr.Pick(Co.Is.exact(Fl.Val.view(u4), Pg.Program.name.wcon(), 2n), Bits.con(), No()), ls6, c1), Rf.Runs(x, n, Bits.con(), ls6, c1), exact.if(x, n, Pg.Program.name.wcon(), 2n, 3n, Bits.con(), No(), ls6, c1, u4, w33, {==}, {==}, o), (%Equal.sym(Bool, Co.Is.exact(Fl.Val.view(u4), Pg.Program.name.wcon(), 2n), True{}, is2) : {Rf.Runs(x, n, Sr.Pick(_, Bits.con(), No()), ls6, c1) == Rf.Runs(x, n, Bits.con(), ls6, c1) : Nt.Res}; {==})) : {Rf.Runs(x, n, Bits.step(), ls6, c1) == Rf.Runs(x, n, Bits.con(), ls6, c1) : Nt.Res}}; %Equal.sym(Maybe<&2, Fl.View>, Fl.Val.view(u4), t2, ev) : Ends(c1, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Out(1n+p, j, acc, Rd.Step.of(p, _)), Rf.Runs(x, n, Bits.step(), ls6, c1)); %Equal.sym(Bool, Sd.Name.is_eq(k0, Pg.Program.name.wcon()), True{}, ek) : Ends(c1, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Out(1n+p, j, acc, Pg.Program.unword.con(p, _, Rd.Bit.of(Dr.Read(b4)), Pg.Program.unword(p, Fs.Val.term(r2, False{})))), Rf.Runs(x, n, Bits.step(), ls6, c1)); ends.eq(c1, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, Rd.Bit.of(Dr.Read(b4)), Pg.Program.unword(p, Fs.Val.term(r2, False{})))), Rf.Runs(x, n, Bits.step(), ls6, c1), Rf.Runs(x, n, Bits.con(), ls6, c1), run3, {\{Tuple: +w4 => \{Tuple: e5 => h1 => (+hb = {h1 : Ss.Here.holds(c1, Re.Tree.of(b4), w4)}; +ls5 = {[w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w33, w4] : List<&2, Nt.Wd>}; ends.eq(c1, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, Rd.Bit.of(Dr.Read(b4)), Pg.Program.unword(p, Fs.Val.term(r2, False{})))), Rf.Runs(x, n, Bits.con(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w33], c1), Rf.Runs(x, n, Bits.rest(), ls5, c1), Sr.run.let(n, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(3n), 0n}, Bits.rest(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w33], Ss.Here.state(c1), Ss.Fix.fs(x), w4, e5), {\{Tuple: +w5 => \{Tuple: e4 => h12 => (+hr = {h12 : Ss.Here.holds(c1, Re.Tree.of(r2), w5)}; ends.eq(c1, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, Rd.Bit.of(Dr.Read(b4)), Pg.Program.unword(p, Fs.Val.term(r2, False{})))), Rf.Runs(x, n, Bits.rest(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w33, w4], c1), Rf.Runs(x, n, Bits.call(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w33, w4, w5], c1), Sr.run.let(n, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(3n), 1n}, Bits.call(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w33, w4], Ss.Here.state(c1), Ss.Fix.fs(x), w5, e4), By.nat(n, n22 => Ends(c1, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n22, Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, Rd.Bit.of(Dr.Read(b4)), Pg.Program.unword(p, Fs.Val.term(r2, False{})))), Rf.Runs(x, n22, Bits.call(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w33, w4, w5], c1)), Inl{({==}, {==})}, +q => (+ls4 = {[w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w33, w4, w5] : List<&2, Nt.Wd>}; +r1 = Ss.Helper.run(x, q, Rt.Rt.bit(), [w4], c1); ends.eq(c1, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), 1n+q, Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, Rd.Bit.of(Dr.Read(b4)), Pg.Program.unword(p, Fs.Val.term(r2, False{})))), Rf.Runs(x, 1n+q, Bits.call(), ls4, c1), Nt.Res.then(r1, v0 => s2 => Nt.Ins.run(1n+q, Bits.more(), Nt.Wds.snoc([w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w33, w4, w5], v0), s2, Ss.Fix.fs(x))), Sr.run.call(q, Rt.Rt.bit(), [Rt.L(4n)], Bits.more(), ls4, Ss.Here.state(c1), Ss.Fix.fs(x), [w4], r1, Rk.exps.con(c1, Rt.L(4n), Nil{}, ls4, w4, Nil{}, Rk.exp.loc(c1, 4n, ls4, w4, {==}), Rk.exps.nil(c1, ls4)), {==}), {\{Inl: \{Tuple: e3 => lt => (%Equal.sym(Nt.Res, r1, Nt.Res.more{}, e3) : Ends(c1, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), 1n+q, Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, Rd.Bit.of(Dr.Read(b4)), Pg.Program.unword(p, Fs.Val.term(r2, False{})))), Nt.Res.then(_, v02 => s22 => Nt.Ins.run(1n+q, Bits.more(), Nt.Wds.snoc([w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w33, w4, w5], v02), s22, Ss.Fix.fs(x)))); Inl{({==}, K.lt.le.lt(q, 1n+Ss.Helper.steps(x), Nat.add(p, 2n+Ss.Helper.steps(x)), lt, L.le([p, Ss.Helper.steps(x)], Nil{}, L.P{L.C{1n}, L.V{1n}}, L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}, {==})))}); \{}}; \{Inr: \{Tuple: +m2 => \{Tuple: e3 => keeps1 => (+keeps3 = {keeps1 : Ds.Here.keeps(c1, m2, a, k)}; +c22 = Ds.Here.with(c1, m2); %Equal.sym(Nt.Res, r1, Nt.Res.ret{Bit.word(Rd.Bit.of(Dr.Read(b4))), Ss.Here.state(c22)}, e3) : Ends(c1, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), 1n+q, Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, Rd.Bit.of(Dr.Read(b4)), Pg.Program.unword(p, Fs.Val.term(r2, False{})))), Nt.Res.then(_, v02 => s22 => Nt.Ins.run(1n+q, Bits.more(), Nt.Wds.snoc([w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w33, w4, w5], v02), s22, Ss.Fix.fs(x)))); ends.after(c1, m2, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), 1n+q, Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, Rd.Bit.of(Dr.Read(b4)), Pg.Program.unword(p, Fs.Val.term(r2, False{})))), Rf.Runs(x, 1n+q, Bits.more(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w33, w4, w5, Bit.word(Rd.Bit.of(Dr.Read(b4)))], c22), keeps3, By.maybe(Bool, Rd.Bit.of(Dr.Read(b4)), mb2 => Ends(c22, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), 1n+q, Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, mb2, Pg.Program.unword(p, Fs.Val.term(r2, False{})))), Rf.Runs(x, 1n+q, Bits.more(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w33, w4, w5, Bit.word(mb2)], c22)), (+ls3 = {[w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w33, w4, w5, Nt.Wd.none{}] : List<&2, Nt.Wd>}; +go = Rt.Go(Rt.Rt.bits(), [Rt.L(5n), Nt.Exp.op{Nt.Op.snoc{}, Rt.L(6n), Rt.L(1n)}, Rt.Sub(Rt.L(2n), Rt.N(1n))]); +run2 = Rf.Runs(x, 1n+q, Bits.more(), ls3, c22); ends.word(c22, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), 1n+q, Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, None{}, Pg.Program.unword(p, Fs.Val.term(r2, False{})))), Nt.Wd.none{}, run2, (%Rd.con.nobit(p, True{}, Pg.Program.unword(p, Fs.Val.term(r2, False{}))) : {Nt.Wd.none{} == Out(1n+p, j, acc, _) : Nt.Wd}; {==}), ends.self(c22, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), 1n+q, Nt.Wd.none{}, run2, Equal.trans(Nt.Res, run2, Rf.Runs(x, 1n+q, No(), ls3, c22), Nt.Res.ret{Nt.Wd.none{}, Ss.Here.state(c22)}, Sr.run.if(1n+q, True{}, Nt.Test.none{}, Rt.L(6n), Sl.Exp.any(), No(), go, ls3, Ss.Here.state(c22), Ss.Fix.fs(x), Rk.test.one(c22, Nt.Test.none{}, Rt.L(6n), ls3, Nt.Wd.none{}, True{}, Rk.exp.loc(c22, 6n, ls3, Nt.Wd.none{}, {==}), {==})), no.run(x, 1n+q, ls3, c22)), Co.with.self(x, c22, with.live(x, c1, m2, a, k, keeps3, with.live(x, c, m4, a, k, keeps5, live)), a, k)))), +b3 => (+y = {Nt.Word.snoc(j, acc, b3) : Word(1n+j)}; +u2 = Pg.Program.unword(p, Fs.Val.term(r2, False{})); +out2 = Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, Some{b3}, u2)); +run2 = Ss.Helper.run(x, q, Rt.Rt.bits(), Args(w5, 1n+j, y, p), c22); ends.eq(c22, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), 1n+q, out2, Rf.Runs(x, 1n+q, Bits.more(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w33, w4, w5, Nt.Wd.ctor{Bit.name(b3)}], c22), run2, (+v22 = {Nt.Wd.ctor{Bit.name(b3)} : Nt.Wd}; +ls22 = {[w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w33, w4, w5, v22] : List<&2, Nt.Wd>}; +e12 = {Nt.Exp.op{Nt.Op.snoc{}, Rt.L(6n), Rt.L(1n)} : Nt.Exp}; +e22 = Rt.Sub(Rt.L(2n), Rt.N(1n)); +go2 = Rt.Go(Rt.Rt.bits(), [Rt.L(5n), e12, e22]); +y2 = {Nt.Wd.word{1n+j, Nt.Word.snoc(j, acc, b3)} : Nt.Wd}; +z = {Nt.Wd.num{p} : Nt.Wd}; Equal.trans(Nt.Res, Rf.Runs(x, 1n+q, Bits.more(), ls22, c22), Rf.Runs(x, 1n+q, go2, ls22, c22), Ss.Helper.run(x, q, Rt.Rt.bits(), Args(w5, 1n+j, Nt.Word.snoc(j, acc, b3), p), c22), Sr.run.if(1n+q, False{}, Nt.Test.none{}, Rt.L(6n), Sl.Exp.any(), No(), go2, ls22, Ss.Here.state(c22), Ss.Fix.fs(x), Rk.test.one(c22, Nt.Test.none{}, Rt.L(6n), ls22, v22, False{}, Rk.exp.loc(c22, 6n, ls22, v22, {==}), {==})), Sr.run.jump(q, Nt.Fn.rt{Rt.Rt.bits()}, [Rt.L(5n), e12, e22], ls22, Ss.Here.state(c22), Ss.Fix.fs(x), [w5, y2, z], Rk.exps.con(c22, Rt.L(5n), [e12, e22], ls22, w5, [y2, z], Rk.exp.loc(c22, 5n, ls22, w5, {==}), Rk.exps.con(c22, e12, [e22], ls22, y2, [z], Rk.exp.op(c22, Nt.Op.snoc{}, Rt.L(6n), Rt.L(1n), ls22, v22, Nt.Wd.word{j, acc}, Some{y2}, Rk.exp.loc(c22, 6n, ls22, v22, {==}), Rk.exp.loc(c22, 1n, ls22, Nt.Wd.word{j, acc}, {==}), By.bool(b3, b2 => {Nt.Op.run(Nt.Op.snoc{}, Nt.Wd.ctor{Bit.name(b2)}, Nt.Wd.word{j, acc}) == Some{Nt.Wd.word{1n+j, Nt.Word.snoc(j, acc, b2)}} : Maybe<&2, Nt.Wd>}, (%Equal.sym(Bool, Nat.is_le(1n+j, 32n), True{}, bits.fit(p, j, fit)) : {Nt.Op.fit(_, Nt.Wd.word{1n+j, Nt.Word.snoc(j, acc, True{})}) == Some{Nt.Wd.word{1n+j, Nt.Word.snoc(j, acc, True{})}} : Maybe<&2, Nt.Wd>}; {==}), (%Equal.sym(Bool, Nat.is_le(1n+j, 32n), True{}, bits.fit(p, j, fit)) : {Nt.Op.fit(_, Nt.Wd.word{1n+j, Nt.Word.snoc(j, acc, False{})}) == Some{Nt.Wd.word{1n+j, Nt.Word.snoc(j, acc, False{})}} : Maybe<&2, Nt.Wd>}; {==}))), Rk.exps.con(c22, e22, Nil{}, ls22, z, Nil{}, Rk.exp.op(c22, Nt.Op.sub{}, Rt.L(2n), Rt.N(1n), ls22, Nt.Wd.num{1n+p}, Nt.Wd.num{1n}, Some{z}, Rk.exp.loc(c22, 2n, ls22, Nt.Wd.num{1n+p}, {==}), Rk.exp.imm(c22, Nt.Wd.num{1n}, ls22), Ti.one.less(p, Ft.fits.le(p, 8, L.le([p, j], [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.C{8n}}], L.V{0n}, L.C{8n}, (fit, {==}))))), Rk.exps.nil(c22, ls22))))))), ends.step(c22, a, k, Nat.add(p, 2n+Ss.Helper.steps(x)), q, out2, run2, ends.word(c22, a, k, Nat.add(p, 2n+Ss.Helper.steps(x)), q, out2, Out(p, 1n+j, y, u2), run2, By.maybe(Word(p), u2, w22 => {Out(p, 1n+j, Nt.Word.snoc(j, acc, b3), w22) == Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, Some{b3}, w22)) : Nt.Wd}, {==}, _ => {==}), bits.ends(p, x, fine, a, k, c22, with.live(x, c1, m2, a, k, keeps3, with.live(x, c, m4, a, k, keeps5, live)), with.spare(x, c1, m2, with.spare(x, c, m4, spare)), with.past(c1, m2, a, with.past(c, m4, a, past)), r2, Rk.field.term(r2, Fl.Val.nil{}, gv), Rk.field.good(r2, Fl.Val.nil{}, gv), w5, {\{Ss.Here: +m0 => _ => _ => +new => +old2 => \{Tuple: +ks => _ => +hw2 => Ah.keep(Re.Tree.of(r2), m0, new, old2, m2, new, old2, ks, w5, hw2); \{}}; \{}} : @h2: Ss.Here -> @keeps2: Ds.Here.keeps(h2, m2, a, k) -> @+hw2: Ss.Here.holds(h2, Re.Tree.of(r2), w5) -> Ss.Here.holds(Ds.Here.with(h2, m2), Re.Tree.of(r2), w5)}(c1, keeps3, hr), 1n+j, y, L.le([p, j], [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.C{8n}}], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.C{8n}, (fit, {==})), q)))))))); \{}}; \{}}; \{}}} : @s3: Ends(c1, a, k, 1n+Ss.Helper.steps(x), q, Bit.word(Rd.Bit.of(Dr.Read(b4))), r1) -> Ends(c1, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), 1n+q, Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, Rd.Bit.of(Dr.Read(b4)), Pg.Program.unword(p, Fs.Val.term(r2, False{})))), Nt.Res.then(r1, v03 => s23 => Nt.Ins.run(1n+q, Bits.more(), Nt.Wds.snoc([w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w33, w4, w5], v03), s23, Ss.Fix.fs(x))))}(ends.eq(c1, a, k, 1n+Ss.Helper.steps(x), q, Bit.word(Rd.Bit.of(Dr.Read(b4))), Ss.Helper.run(x, q, Rt.Rt.bit(), [w4], c1), Rf.Runs(x, q, Bit.code(), [w4], c1), Rk.fn.run(q, Nt.Fn.rt{Rt.Rt.bit()}, 1n, Bit.code(), [w4], Ss.Here.state(c1), Ss.Fix.fs(x), {\{Ss.Fix: _ => _ => _ => _ => _ => {==}; \{}} : @x2: Ss.Fix -> {Nt.Fun.find(Ss.Fix.fs(x2), Nt.Fn.rt{Rt.Rt.bit()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.bit()}, 1n, Bit.code()}} : Maybe<&2, Nt.Fun>}}(x), {==}), {\{Inl: o2 => Inl{o2}; \{Inr: \{Tuple: +m3 => \{Tuple: +w32 => \{Tuple: e23 => \{Tuple: keeps4 => o12 => (+c23 = Ds.Here.with(c1, m3); +ls23 = {[w4, w32] : List<&2, Nt.Wd>}; +u3 = Dr.Val.read(b4); +o2 = {o12 : Co.Opened(c23, u3, w32)}; ret.ends(c1, m3, a, k, 1n+Ss.Helper.steps(x), q, Bit.word(Rd.Bit.of(Dr.Read(b4))), Rf.Runs(x, q, Bit.code(), [w4], c1), keeps4, Equal.trans(Nt.Res, Rf.Runs(x, q, Bit.code(), [w4], c1), Rf.Runs(x, q, Bit.test(), ls23, c23), Nt.Res.ret{Bit.word(Rd.Bit.of(Dr.Read(b4))), Ss.Here.state(c23)}, e23, {\{True: _ => one2 => two2 => Equal.trans(Nt.Res, Rf.Runs(x, q, Bit.test(), ls23, c23), Rf.Runs(x, q, Rt.Ret(Nt.Wd.ctor{Bit.name(True{})}), ls23, c23), Nt.Res.ret{Nt.Wd.ctor{Bit.name(True{})}, Ss.Here.state(c23)}, one2, ctor.ret(x, q, Bit.name(True{}), ls23, c23)); \{False: \{True: one2 => two2 => Equal.trans(Nt.Res, Rf.Runs(x, q, Bit.test(), ls23, c23), Rf.Runs(x, q, Bit.no(), ls23, c23), Nt.Res.ret{Nt.Wd.ctor{Bit.name(False{})}, Ss.Here.state(c23)}, one2, Equal.trans(Nt.Res, Rf.Runs(x, q, Bit.no(), ls23, c23), Rf.Runs(x, q, Rt.Ret(Nt.Wd.ctor{Bit.name(False{})}), ls23, c23), Nt.Res.ret{Nt.Wd.ctor{Bit.name(False{})}, Ss.Here.state(c23)}, two2, ctor.ret(x, q, Bit.name(False{}), ls23, c23))); \{False: one2 => two2 => Equal.trans(Nt.Res, Rf.Runs(x, q, Bit.test(), ls23, c23), Rf.Runs(x, q, Bit.no(), ls23, c23), Nt.Res.ret{Nt.Wd.none{}, Ss.Here.state(c23)}, one2, Equal.trans(Nt.Res, Rf.Runs(x, q, Bit.no(), ls23, c23), Rf.Runs(x, q, No(), ls23, c23), Nt.Res.ret{Nt.Wd.none{}, Ss.Here.state(c23)}, two2, no.run(x, q, ls23, c23))); \{}}}; \{}}} : @b12: Bool -> @b22: Bool -> @one2: {Rf.Runs(x, q, Bit.test(), ls23, c23) == Rf.Runs(x, q, Sr.Pick(b12, Rt.Ret(Nt.Wd.ctor{Bit.name(True{})}), Bit.no()), ls23, c23) : Nt.Res} -> @two2: {Rf.Runs(x, q, Bit.no(), ls23, c23) == Rf.Runs(x, q, Sr.Pick(b22, Rt.Ret(Nt.Wd.ctor{Bit.name(False{})}), No()), ls23, c23) : Nt.Res} -> {Rf.Runs(x, q, Bit.test(), ls23, c23) == Nt.Res.ret{Bit.word(Pg.Program.unbit.if(b12, b22)), Ss.Here.state(c23)} : Nt.Res}}(Co.Is.exact(Fl.Val.view(u3), Bit.name(True{}), 0n), Co.Is.exact(Fl.Val.view(u3), Bit.name(False{}), 0n), exact.if(x, q, Bit.name(True{}), 0n, 1n, Rt.Ret(Nt.Wd.ctor{Bit.name(True{})}), Bit.no(), ls23, c23, u3, w32, {==}, {==}, o2), exact.if(x, q, Bit.name(False{}), 0n, 1n, Rt.Ret(Nt.Wd.ctor{Bit.name(False{})}), No(), ls23, c23, u3, w32, {==}, {==}, o2))))); \{}}; \{}}; \{}}; \{}}; \{}}} : @g22: Co.Goes(x, c1, a, k, q, Bit.test(), [w4], Dr.Val.read(b4), Rf.Runs(x, q, Bit.code(), [w4], c1)) -> Ends(c1, a, k, 1n+Ss.Helper.steps(x), q, Bit.word(Rd.Bit.of(Dr.Read(b4))), Rf.Runs(x, q, Bit.code(), [w4], c1))}(Co.open.run(x, fine, c1, with.live(x, c, m4, a, k, keeps5, live), with.spare(x, c, m4, spare), b4, Rk.field.term(b4, vs, good3), Rk.field.good(b4, vs, good3), w4, hb, a, with.past(c, m4, a, past), k, q, Rt.L(0n), Bit.test(), [w4], Rk.exp.loc(c1, 0n, [w4], w4, {==})))))))))); \{}}; \{}} : @f2: Sm.Field(c1, [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w33, w4], Rt.L(3n), Pg.Program.name.wcon(), 1n, r2) -> Ends(c1, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, Rd.Bit.of(Dr.Read(b4)), Pg.Program.unword(p, Fs.Val.term(r2, False{})))), Rf.Runs(x, n, Bits.rest(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w33, w4], c1))}(Co.open.field(u4, 1n, x, fine, c1, with.live(x, c, m4, a, k, keeps5, live), ls5, Rt.L(3n), Pg.Program.name.wcon(), r2, w33, Rk.exp.loc(c1, 3n, ls5, w33, {==}), label, ar, {==}, o)))); \{}}; \{}} : @f3: Sm.Field(c1, [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w33], Rt.L(3n), Pg.Program.name.wcon(), 0n, b4) -> Ends(c1, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, Rd.Bit.of(Dr.Read(b4)), Pg.Program.unword(p, Fs.Val.term(r2, False{})))), Rf.Runs(x, n, Bits.con(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w33], c1))}(Co.open.field(u4, 0n, x, fine, c1, with.live(x, c, m4, a, k, keeps5, live), ls6, Rt.L(3n), Pg.Program.name.wcon(), b4, w33, Rk.exp.loc(c1, 3n, ls6, w33, {==}), label, ab, {==}, o)))); \{}}; \{}}; \{}}; \{}}; \{}}} : @t3: Two(p, Fl.Val.view(u4)) -> Ends(c1, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Out(1n+p, j, acc, Rd.Step.of(p, Fl.Val.view(u4))), Rf.Runs(x, n, Bits.step(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w33], c1))}(two.of(Fl.Val.view(u4), p, opened.good(u4, c1, w33, o)))))); \{}}; \{}}; \{}}; \{}}; \{}}} : @g3: Co.Goes(x, c, a, k, n, Bits.step(), Args(w, j, acc, 1n+p), Dr.Val.read(v), run) -> Ends(c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Out(1n+p, j, acc, Rd.Step.of(p, Dr.Read(v))), run)}(Co.open.run(x, fine, c, live, spare, v, term, good, w, holds, a, past, k, n, Rt.L(0n), Bits.step(), Args(w, j, acc, 1n+p), Rk.exp.loc(c, 0n, Args(w, j, acc, 1n+p), w, {==})))))

# Rt.byte
# -------

def Byte.code() -> Nt.Ins:
  Rt.Go(Rt.Rt.bits(), [Rt.L(0n), Rt.W(Nt.Wd.word{0n, WNil{}}), Rt.N(8n)])

def byte.found(x: Ss.Fix) -> {Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{Rt.Rt.byte()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.byte()}, 1n, Byte.code()}} : Maybe<&2, Nt.Fun>}:
  match x:
    case Ss.Fix{_, _, _, _, _}:
      {==}

def byte.ends(n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +a: Nat, +k: Nat, +c: Ss.Here, +live: Ss.Here.live(x, c), +spare: Ds.Here.spare(x, c), +past: Ds.Here.past(c, a), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: Ss.Here.holds(c, Re.Tree.of(v), w)) -> Ends(c, a, k, Ds.Byte.steps(x), n, Ds.Byte.word(Ds.Val.byte(v)), Rf.Runs(x, n, Byte.code(), [w], c)):
  match n:
    case 0n:
      Inl{({==}, {==})}
    case 1n+(+q):
      +out = Ds.Byte.word(Ds.Val.byte(v))
      +run = Ss.Helper.run(x, q, Rt.Rt.bits(), Args(w, 0n, WNil{}, 8n), c)
      ends.eq(c, a, k, Ds.Byte.steps(x), 1n+q, out, Rf.Runs(x, 1n+q, Byte.code(), [w], c), run, (+y = {Nt.Wd.word{0n, WNil{}} : Nt.Wd}; +z = {Nt.Wd.num{8n} : Nt.Wd}; Sr.run.jump(q, Nt.Fn.rt{Rt.Rt.bits()}, [Rt.L(0n), Rt.W(y), Rt.N(8n)], [w], Ss.Here.state(c), Ss.Fix.fs(x), [w, y, z], Rk.exps.con(c, Rt.L(0n), [Rt.W(y), Rt.N(8n)], [w], w, [y, z], Rk.exp.loc(c, 0n, [w], w, {==}), Rk.exps.two(c, Rt.W(y), Rt.N(8n), [w], y, z, Rk.exp.imm(c, y, [w]), Rk.exp.imm(c, z, [w]))))), ends.less(c, a, k, 11n+Ss.Helper.steps(x), Ds.Byte.steps(x), L.le([Ss.Helper.steps(x)], Nil{}, L.P{L.C{11n}, L.V{0n}}, L.P{L.C{64n}, L.V{0n}}, {==}), 1n+q, out, run, ends.step(c, a, k, 10n+Ss.Helper.steps(x), q, out, run,
        ends.word(c, a, k, 10n+Ss.Helper.steps(x), q, out, Out(8n, 0n, WNil{}, Ds.Val.byte(v)), run, By.maybe(Word(8n), Ds.Val.byte(v), m => {Out(8n, 0n, WNil{}, m) == Ds.Byte.word(m) : Nt.Wd}, {==}, u => glue.all(u)), bits.ends(8n, x, fine, a, k, c, live, spare, past, v, term, good, w, holds, 0n, WNil{}, {==}, q)))))

# LAW: Rt.byte gives the byte that v is, or none
def Ds.byte(x, fine, h, live, spare, v, term, good, w, holds, a, past, k, n):
  ends.eq(h, a, k, Ds.Byte.steps(x), n, Ds.Byte.word(Ds.Val.byte(v)), Ss.Helper.run(x, n, Rt.Rt.byte(), [w], h), Rf.Runs(x, n, Byte.code(), [w], h), Rk.fn.run(n, Nt.Fn.rt{Rt.Rt.byte()}, 1n, Byte.code(), [w], Ss.Here.state(h), Ss.Fix.fs(x), byte.found(x), {==}),
    byte.ends(n, x, fine, a, k, h, live, spare, past, v, term, good, w, holds))
