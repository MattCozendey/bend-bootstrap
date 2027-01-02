# selection: the loop of Rt.output
# ================================
#
# Each round reads the list as a constructor, puts one byte past the cells, and calls Rt.output
# for the rest. The proof is by induction on the steps, for any bytes that are there already.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Program/impl.bend as Pg
import ../../../Session/impl.bend as Sn
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
import ../../Runtime/proofs/gc_mem.bend as M
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_run.bend as Sr
import ./sim_test.bend as St
import ./sim_val.bend as Sv
import ./sim_pt.bend as Sp
import ./sim_arm.bend as Sm
import ./rt_kit.bend as Rk
import ./rt_fields.bend as Rf
import ./done_spec.bend as Ds
import ./done_read.bend as Dr
import ./done_parts.bend as Dp
import ./done_cases.bend as Dc
import ./done_bytes.bend as Db
import ./done_byte.bend as Dy
import ./done_later.bend as Dl
import ./done_put.bend as P
import ./done_grow.bend as Dg
import ./done_slot.bend as Dz
import ./done_goal.bend as Dn
import ./ctor_open.bend as Co
import ./sim_heap.bend as Sh
import ../../../Shared/proofs/split.bend as Sz
import ./byte.bend as Sbyte
import ../../Runtime/proofs/gc_write.bend as Gcw
import ./turn_bytes.bend as Tur
import ../../Runtime/proofs/gc_cells.bend as Gcc
import ../../Runtime/proofs/gc_ops.bend as Gco
import ../../Runtime/proofs/gc_grow.bend as Gcg
import ../../Runtime/proofs/arr_hold.bend as Arr
import ./strict_fields.bend as Str
import ../../Runtime/proofs/gc_keep.bend as Gck
import ../../Runtime/proofs/gc_free.bend as Gcf
import ../../Runtime/proofs/gc_num.bend as Gcn
import ../../../Shared/proofs/limits.bend as Lim
import ../../../Shared/proofs/arith.bend as Ari
import ../../Runtime/proofs/gc_ensure.bend as Gce
import ./sim_call.bend as Sim
import ./sim_rstart.bend as Sim2
import ./terms.bend as Te

# The code
# --------

def Last.code() -> Nt.Ins:
  Rt.If.ctor(Pg.Program.name.nil(), 0n, Rt.L(4n), Dz.Nil.code(), Sl.Ins.stuck())

def Rest.code() -> Nt.Ins:
  Nt.Ins.let{Nt.Exp.field{Pg.Program.name.con(), Rt.L(4n), 1n}, Dy.Byte.ins(Dg.Put.code())}

def Con.code() -> Nt.Ins:
  Nt.Ins.let{Nt.Exp.field{Pg.Program.name.con(), Rt.L(4n), 0n}, Rest.code()}

def Read.code() -> Nt.Ins:
  Rt.If.ctor(Pg.Program.name.con(), 2n, Rt.L(4n), Con.code(), Last.code())

def Out.code() -> Nt.Ins:
  Rt.Ctor(Rt.L(0n), Read.code())

def out.run(+x: Ss.Fix, +n: Nat, +h: Ss.Here, +w: Nt.Wd, +a: Nat, +c: Nat, +st1: Nt.Wd) -> {Ss.Helper.run(x, n, Rt.Rt.output(), P.Next(w, a, c, st1), h) == Rf.Runs(x, n, Out.code(), P.Next(w, a, c, st1), h) : Nt.Res}:
  Sr.fn.run(n, Nt.Fn.rt{Rt.Rt.output()}, 4n, Out.code(), P.Next(w, a, c, st1), Ss.Here.state(h), Ss.Fix.fs(x), {\{Ss.Fix: _ => _ => _ => _ => _ => {==}; \{}} : @x2: Ss.Fix -> {Nt.Fun.find(Ss.Fix.fs(x2), Nt.Fn.rt{Rt.Rt.output()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.output()}, 4n, Out.code()}} : Maybe<&2, Nt.Fun>}}(x), {==})

# the locals with the two fields
def Six(+w: Nt.Wd, +a: Nat, +c: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd) -> List<&2, Nt.Wd>:
  [w, Nt.Wd.adr{a}, Nt.Wd.num{c}, st1, w4, w5]

def Seven(+w: Nt.Wd, +a: Nat, +c: Nat, +st1: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd) -> List<&2, Nt.Wd>:
  [w, Nt.Wd.adr{a}, Nt.Wd.num{c}, st1, w4, w5, w6]

# a test of the local 4
def step.if(+x: Ss.Fix, +n: Nat, +b: Bool, +k: List<&2, Word(8n)>, +c: Nat, +i: Nt.Ins, +j: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +u: Fl.Val, +w4: Nt.Wd, get: {Nt.Wds.get(ls, 4n) == Some{w4} : Maybe<&2, Nt.Wd>}, +nn: {Sl.Tree.named(k) == Sl.Tree.none{} : Sl.Tree}, opn: Co.Opened(h, u, w4), e: {Co.Is.exact(Fl.Val.view(u), k, c) == b : Bool}) ->
  {Rf.Runs(x, n, Rt.If.ctor(k, c, Rt.L(4n), i, j), ls, h) == Rf.Runs(x, n, Sr.Pick(b, i, j), ls, h) : Nt.Res}:
  St.run.one(n, b, Nt.Test.exact{k, c}, Rt.L(4n), i, j, ls, h, Ss.Fix.fs(x), w4, Rk.exp.loc(h, 4n, ls, w4, get), (%e : {Nt.Test.run(Nt.Test.exact{k, c}, w4, Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Co.open.exact(u, h, w4, k, c, nn, opn)))

# the field f of the local 4 in a new local
def Loads(+x: Ss.Fix, +n: Nat, +i: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +f: Fl.Val) -> Data:
  Hp.Ex(Nt.Wd, w5 => Gc.And({Rf.Runs(x, n, Nt.Ins.let{Nt.Exp.field{Pg.Program.name.con(), Rt.L(4n), i}, d}, ls, h) == Rf.Runs(x, n, d, Nt.Wds.snoc(ls, w5), h) : Nt.Res}, Ss.holds.of(h, f, w5)))

def loads.of(+x: Ss.Fix, +n: Nat, +i: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +f: Fl.Val, s: Sm.Field(h, ls, Rt.L(4n), Pg.Program.name.con(), i, f)) -> Loads(x, n, i, d, ls, h, f):
  match s:
    case Tuple{+w5, Tuple{e, holds}}:
      (w5, (Sr.run.let(n, Nt.Exp.field{Pg.Program.name.con(), Rt.L(4n), i}, d, ls, Ss.Here.state(h), Ss.Fix.fs(x), w5, e), holds))

# Steps
# -----

def lt.far(+n: Nat, +k: Nat, +s: Nat, +t: Nat, lt: Gc.Lt(n, k), few: Gc.Le(k, Nat.add(255n, t))) -> Gc.Lt(n, Nat.add(s, Nat.add(255n, t))):
  M.lt.of(n, Nat.add(s, Nat.add(255n, t)), L.le([n, k, s, t], [L.f.P(), L.F{L.V{1n}, L.P{L.C{255n}, L.V{3n}}}], L.P{L.C{1n}, L.V{0n}}, L.P{L.V{2n}, L.P{L.C{255n}, L.V{3n}}}, (M.lt.to(n, k, lt), (few, {==}))))

def lt.grow(+n: Nat, +s: Nat, +t: Nat, lt: Gc.Lt(n, Nat.add(2n, t))) -> Gc.Lt(n, Nat.add(s, Nat.add(255n, t))):
  M.lt.of(n, Nat.add(s, Nat.add(255n, t)), L.le([n, s, t], [L.F{L.P{L.C{1n}, L.V{0n}}, L.P{L.C{2n}, L.V{2n}}}], L.P{L.C{1n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.C{255n}, L.V{2n}}}, (M.lt.to(n, Nat.add(2n, t), lt), {==})))

# Memory
# ------

def need.less(q: Gc.Lim, +a: Nat, +b: Nat, +le: Gc.Le(b, a), need: Dg.Need(q, a)) -> Dg.Need(q, b):
  match q:
    case Gc.Lim.none{}:
      Unit{}
    case Gc.Lim.most{+l, _}:
      K.le.trans(b, a, l, le, need)

# the heap after a run that changes only the words of Rt.strict
def ready.with(+x: Ss.Fix, +h: Ss.Here, +m: List<&2, Nt.Wd>, +a: Nat, +z: Maybe<&2, Gc.Tree>, +bs: List<&2, Word(8n)>, +keeps: Ds.Here.keeps(h, m, a, Te.words.len(bs)), ready: Dn.Ready(x, h, a, z, bs)) -> Dn.Ready(x, Ds.Here.with(h, m), a, z, bs):
  match ready:
    case Tuple{live, Tuple{frame, bytes}}:
      (Sbyte.with.live(x, h, m, a, Te.words.len(bs), keeps, live), (Dl.later.frame(x, h, Ds.Here.with(h, m), a, z, Dl.later.same(h, m, a, Te.words.len(bs), keeps), frame), Dl.bytes.with(h, m, a, bs, keeps, bytes)))

# The rounds
# ----------

# Rt.output with n steps, for any list and any bytes before it
def Loop(+x: Ss.Fix, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +n: Nat) -> Type:
  @+h: Ss.Here -> @+v: Fl.Val -> @+w: Nt.Wd -> @+bs: List<&2, Word(8n)> -> @+good: Re.Yes.is_term(v) -> @+holds: Ss.holds.of(h, v, w) -> @+ready: Dn.Ready(x, h, a, z, bs) -> @+need: Dg.Need(Ss.Fix.q(x), Nat.add(Sd.Name.len(bs), Gc.Tree.words(Re.Tree.of(v)))) ->
    Dn.Goal(x, z, st1, bs, v, n, Ss.Helper.run(x, n, Rt.Rt.output(), P.Next(w, a, Sd.Name.len(bs), st1), h))

# the rounds after one with n steps
def Prev(+x: Ss.Fix, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, n: Nat) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+(+p):
      Loop(x, a, z, st1, p)

# the fields of a list are fields of v
def fields.at(+v: Fl.Val, +good: K.Yes(Re.is_good.value(v)), +k: List<&2, Word(8n)>, +f0: Fl.Val, +f1: Fl.Val, +ec: {Dr.Read(v) == Some{Fl.View{k, Te.con.con(f0, f1)}} : Maybe<&2, Fl.View>}, +known: K.Yes(Dp.Is.known(k))) -> Gc.And(Dp.Field(f0, v), Dp.Field(f1, v)):
  +h = {(%ec : Dp.Read.fields(_, v); Dp.read.fields(v, good)) : Dp.Fields.of(Dp.Is.known(k), Te.con.con(f0, f1), v)}
  (%known : Dp.Fields.of(_, Te.con.con(f0, f1), v); h)

def read.goal(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, +bs: List<&2, Word(8n)>, +v: Fl.Val, +w: Nt.Wd, +w4: Nt.Wd, +good: K.Yes(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +h: Ss.Here, +ready: Dn.Ready(x, h, a, z, bs), +need: Dg.Need(Ss.Fix.q(x), Nat.add(Sd.Name.len(bs), Gc.Tree.words(Re.Tree.of(v)))), +opn: Co.Opened(h, Dr.Val.read(v), w4), prev: Prev(x, a, z, st1, n), c: Dc.List.case(Dr.Read(v))) -> Dn.Goal(x, z, st1, bs, v, n, Rf.Runs(x, n, Read.code(), Dz.Args(w, a, Sd.Name.len(bs), st1, w4), h)):
  match c:
    case Inl{Tuple{+k, Tuple{+f0, Tuple{+f1, Tuple{+ec, +ek}}}}}:
      +u2 = Dr.Val.read(v)
      +exact = {(%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : K.Yes(Co.Is.exact(_, Pg.Program.name.con(), 2n)); Dc.two.exact(k, Pg.Program.name.con(), f0, f1, ek)) : K.Yes(Co.Is.exact(Fl.Val.view(u2), Pg.Program.name.con(), 2n))}
      +label = {(%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : K.Yes(Nt.Label.is(Sv.View.label(_), Pg.Program.name.con())); ek) : K.Yes(Nt.Label.is(Sv.View.label(Fl.Val.view(u2)), Pg.Program.name.con()))}
      +at0 = {(%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : {Fl.Val.at(Sm.View.fields(_), 0n) == Some{f0} : Maybe<&2, Fl.Val>}; {==}) : {Fl.Val.at(Sm.Val.fields(u2), 0n) == Some{f0} : Maybe<&2, Fl.Val>}}
      +at1 = {(%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : {Fl.Val.at(Sm.View.fields(_), 1n) == Some{f1} : Maybe<&2, Fl.Val>}; {==}) : {Fl.Val.at(Sm.Val.fields(u2), 1n) == Some{f1} : Maybe<&2, Fl.Val>}}
      +eb2 = Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Fs.Val.bytes(v), Dr.List.of(Dr.Read(v)), Pg.Program.unbytes.con(True{}, Ds.Val.byte(f0), Fs.Val.bytes(f1)), Dr.bytes.read(v), (%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : {Dr.List.of(_) == Pg.Program.unbytes.con(True{}, Ds.Val.byte(f0), Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>}; Dc.con.bytes(k, f0, f1, ek)))
      +both = fields.at(v, K.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good), k, f0, f1, ec, (%Equal.sym(Bool, Sd.Name.is_eq(k, Pg.Program.name.con()), True{}, ek) : K.Yes(Bool.or(_, Sd.Name.is_eq(k, Sn.Session.name.do()))); {==}))
      +live6 = K.p2.fst(Ss.Here.live(x, h), Gc.And(Dl.Frame(x, h, a, z), Dl.Here.bytes(h, a, bs)), ready)
      %Equal.sym(Nt.Res, Rf.Runs(x, n, Read.code(), Dz.Args(w, a, Sd.Name.len(bs), st1, w4), h), Rf.Runs(x, n, Con.code(), Dz.Args(w, a, Sd.Name.len(bs), st1, w4), h), step.if(x, n, True{}, Pg.Program.name.con(), 2n, Con.code(), Last.code(), Dz.Args(w, a, Sd.Name.len(bs), st1, w4), h, u2, w4, {==}, {==}, opn, exact)) : Dn.Goal(x, z, st1, bs, v, n, _)
      {\{Tuple: +w5 => \{Tuple: e => +one => (%Equal.sym(Nt.Res, Rf.Runs(x, n, Con.code(), Dz.Args(w, a, Sd.Name.len(bs), st1, w4), h), Rf.Runs(x, n, Rest.code(), Six(w, a, Sd.Name.len(bs), st1, w4, w5), h), e) : Dn.Goal(x, z, st1, bs, v, n, _); +live5 = K.p2.fst(Ss.Here.live(x, h), Gc.And(Dl.Frame(x, h, a, z), Dl.Here.bytes(h, a, bs)), ready); {\{Tuple: +w6 => \{Tuple: e6 => two => (%Equal.sym(Nt.Res, Rf.Runs(x, n, Rest.code(), Six(w, a, Sd.Name.len(bs), st1, w4, w5), h), Rf.Runs(x, n, Dy.Byte.ins(Dg.Put.code()), Seven(w, a, Sd.Name.len(bs), st1, w4, w5, w6), h), e6) : Dn.Goal(x, z, st1, bs, v, n, _); +good0 = K.p2.fst(K.Yes(Fl.Val.is_term(f0) && Re.Val.is_good(f0, Re.Place.value{})), Gc.And(Gc.Le(1n+Ds.Val.size(f0), Ds.Val.size(v)), Gc.Le(1n+Gc.Tree.words(Re.Tree.of(f0)), Gc.Tree.words(Re.Tree.of(v)))), K.p2.fst(Dp.Field(f0, v), Dp.Field(f1, v), both)); +good1 = K.p2.fst(K.Yes(Fl.Val.is_term(f1) && Re.Val.is_good(f1, Re.Place.value{})), Gc.And(Gc.Le(1n+Ds.Val.size(f1), Ds.Val.size(v)), Gc.Le(1n+Gc.Tree.words(Re.Tree.of(f1)), Gc.Tree.words(Re.Tree.of(v)))), K.p2.snd(Dp.Field(f0, v), Dp.Field(f1, v), both)); +bounds = K.p2.snd(K.Yes(Fl.Val.is_term(f1) && Re.Val.is_good(f1, Re.Place.value{})), Gc.And(Gc.Le(1n+Ds.Val.size(f1), Ds.Val.size(v)), Gc.Le(1n+Gc.Tree.words(Re.Tree.of(f1)), Gc.Tree.words(Re.Tree.of(v)))), K.p2.snd(Dp.Field(f0, v), Dp.Field(f1, v), both)); +live4 = K.p2.fst(Ss.Here.live(x, h), Gc.And(Dl.Frame(x, h, a, z), Dl.Here.bytes(h, a, bs)), ready); +frame = K.p2.fst(Dl.Frame(x, h, a, z), Dl.Here.bytes(h, a, bs), K.p2.snd(Ss.Here.live(x, h), Gc.And(Dl.Frame(x, h, a, z), Dl.Here.bytes(h, a, bs)), ready)); {\{Inl: \{Tuple: e5 => lt => Inl{(e5, lt.far(n, 1n+Ds.Byte.steps(x), Ds.Val.size(v), Gc.Steps(Ss.Fix.max(x)), lt, L.le([Ss.Far(x)], Nil{}, L.P{L.C{129n}, L.V{0n}}, L.P{L.C{255n}, L.P{L.C{64n}, L.V{0n}}}, {==})))}; \{}}; \{Inr: \{Tuple: +m3 => \{Tuple: +keeps => t => Sz.maybe.of(Word(8n), Ds.Val.byte(f0), o => @t2: Dy.Then(o, x, n, Dg.Put.code(), Seven(w, a, Sd.Name.len(bs), st1, w4, w5, w6), Ds.Here.with(h, m3), Rf.Runs(x, n, Dy.Byte.ins(Dg.Put.code()), Seven(w, a, Sd.Name.len(bs), st1, w4, w5, w6), h)) -> Dn.Goal(x, z, st1, bs, v, n, Rf.Runs(x, n, Dy.Byte.ins(Dg.Put.code()), Seven(w, a, Sd.Name.len(bs), st1, w4, w5, w6), h)), +eo => t2 => (+no2 = {(%eo : {Fs.Val.bytes(v) == Pg.Program.unbytes.con(True{}, _, Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>}; eb2) : {Fs.Val.bytes(v) == None{} : Maybe<&2, List<&2, Word(8n)>>}}; Inr{Inr{(%Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Fs.Val.bytes(v), None{}, no2) : Dn.Out(x, z, st1, bs, _, Rf.Runs(x, n, Dy.Byte.ins(Dg.Put.code()), Seven(w, a, Sd.Name.len(bs), st1, w4, w5, w6), h)); (Ss.Here.state(Ds.Here.with(h, m3)), t2))}}), +b => +eo => t2 => (%Equal.sym(Nt.Res, Rf.Runs(x, n, Dy.Byte.ins(Dg.Put.code()), Seven(w, a, Sd.Name.len(bs), st1, w4, w5, w6), h), Rf.Runs(x, n, Dg.Put.code(), P.Args(w, a, Sd.Name.len(bs), st1, w4, w5, w6, b, Nil{}), Ds.Here.with(h, m3)), t2) : Dn.Goal(x, z, st1, bs, v, n, _); {\{Inl: \{Tuple: e4 => lt3 => Inl{(e4, lt.grow(n, Ds.Val.size(v), Gc.Steps(Ss.Fix.max(x)), lt3))}; \{}}; \{Inr: \{Inl: +w1794 => Inr{Inl{w1794}}; \{Inr: \{Tuple: +k32 => \{Tuple: e4 => \{Tuple: live2 => \{Tuple: +later => bytes => (%Equal.sym(Nt.Res, Rf.Runs(x, n, Dg.Put.code(), P.Args(w, a, Sd.Name.len(bs), st1, w4, w5, w6, b, Nil{}), Ds.Here.with(h, m3)), P.Round(x, n, P.Next(w6, a, 1n+Sd.Name.len(bs), st1), k32), e4) : Dn.Goal(x, z, st1, bs, v, n, _); Sz.nat(n, n2 => @prev2: Prev(x, a, z, st1, n2) -> Dn.Goal(x, z, st1, bs, v, n2, P.Round(x, n2, P.Next(w6, a, 1n+Sd.Name.len(bs), st1), k32)), prev2 => Inl{({==}, lt.grow(0n, Ds.Val.size(v), Gc.Steps(Ss.Fix.max(x)), {==}))}, +p2 => prev2 => {\{Inl: \{Tuple: e3 => lt2 => Inl{(e3, M.lt.of(1n+p2, Nat.add(Ds.Val.size(v), Nat.add(255n, Gc.Steps(Ss.Fix.max(x)))), L.le([p2, Ds.Val.size(f1), Ds.Val.size(v), Gc.Steps(Ss.Fix.max(x))], [L.F{L.P{L.C{1n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.C{255n}, L.V{3n}}}}, L.F{L.P{L.C{1n}, L.V{1n}}, L.V{2n}}], L.P{L.C{2n}, L.V{0n}}, L.P{L.V{2n}, L.P{L.C{255n}, L.V{3n}}}, (M.lt.to(p2, Nat.add(Ds.Val.size(f1), Nat.add(255n, Gc.Steps(Ss.Fix.max(x)))), lt2), (K.p2.fst(Gc.Le(1n+Ds.Val.size(f1), Ds.Val.size(v)), Gc.Le(1n+Gc.Tree.words(Re.Tree.of(f1)), Gc.Tree.words(Re.Tree.of(v))), bounds), {==})))))}; \{}}; \{Inr: \{Inl: +w1793 => Inr{Inl{w1793}}; \{Inr: out => Inr{Inr{(%Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Fs.Val.bytes(v), Pg.Program.unbytes.con(True{}, Some{b}, Fs.Val.bytes(f1)), (%eo : {Fs.Val.bytes(v) == Pg.Program.unbytes.con(True{}, _, Fs.Val.bytes(f1)) : Maybe<&2, List<&2, Word(8n)>>}; eb2)) : Dn.Out(x, z, st1, bs, _, Ss.Helper.run(x, p2, Rt.Rt.output(), P.Next(w6, a, 1n+Sd.Name.len(bs), st1), k32)); {\{Some: +cs => \{Tuple: +k2 => \{Tuple: e2 => \{Tuple: read => rest => (k2, (e2, ((%K.app.assoc(Word(8n), bs, [b], cs) : {Nt.State.read(Ss.Here.state(k2)) == Some{_} : Maybe<&2, List<&2, Word(8n)>>}; read), rest))); \{}}; \{}}; \{}}; \{None: h0 => h0; \{}}} : @o2: Maybe<&2, List<&2, Word(8n)>> -> @h22: Dn.Out(x, z, st1, Db.snoc(bs, b), o2, Ss.Helper.run(x, p2, Rt.Rt.output(), P.Next(w6, a, 1n+Sd.Name.len(bs), st1), k32)) -> Dn.Out(x, z, st1, bs, Pg.Program.unbytes.con(True{}, Some{b}, o2), Ss.Helper.run(x, p2, Rt.Rt.output(), P.Next(w6, a, 1n+Sd.Name.len(bs), st1), k32))}(Fs.Val.bytes(f1), out))}}; \{}}}; \{}}} : @h3: Dn.Goal(x, z, st1, Db.snoc(bs, b), f1, p2, Ss.Helper.run(x, p2, Rt.Rt.output(), P.Next(w6, a, 1n+Sd.Name.len(bs), st1), k32)) -> Dn.Goal(x, z, st1, bs, v, 1n+p2, Ss.Helper.run(x, p2, Rt.Rt.output(), P.Next(w6, a, 1n+Sd.Name.len(bs), st1), k32))}((%Db.snoc.len(bs, b) : Dn.Goal(x, z, st1, Db.snoc(bs, b), f1, p2, Ss.Helper.run(x, p2, Rt.Rt.output(), P.Next(w6, a, _, st1), k32)); prev2(k32, f1, w6, Db.snoc(bs, b), good1, Dl.later.holds(Ds.Here.with(h, m3), k32, Re.Tree.of(f1), w6, later, Dl.later.holds(h, Ds.Here.with(h, m3), Re.Tree.of(f1), w6, Dl.later.same(h, m3, a, Nt.Byte.words(Sd.Name.len(bs)), keeps), two)), (live2, (Dl.later.frame(x, Ds.Here.with(h, m3), k32, a, z, later, K.p2.fst(Dl.Frame(x, Ds.Here.with(h, m3), a, z), Dl.Here.bytes(Ds.Here.with(h, m3), a, bs), K.p2.snd(Ss.Here.live(x, Ds.Here.with(h, m3)), Gc.And(Dl.Frame(x, Ds.Here.with(h, m3), a, z), Dl.Here.bytes(Ds.Here.with(h, m3), a, bs)), ready.with(x, h, m3, a, z, bs, keeps, ready)))), bytes)), need.less(Ss.Fix.q(x), Nat.add(Sd.Name.len(bs), Gc.Tree.words(Re.Tree.of(v))), Nat.add(Sd.Name.len(Db.snoc(bs, b)), Gc.Tree.words(Re.Tree.of(f1))), (%Equal.sym(Nat, Sd.Name.len(Db.snoc(bs, b)), 1n+Sd.Name.len(bs), Db.snoc.len(bs, b)) : Gc.Le(Nat.add(_, Gc.Tree.words(Re.Tree.of(f1))), Nat.add(Sd.Name.len(bs), Gc.Tree.words(Re.Tree.of(v)))); L.le([Sd.Name.len(bs), Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(f1))], [L.F{L.P{L.C{1n}, L.V{2n}}, L.V{1n}}], L.P{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}, L.P{L.V{0n}, L.V{1n}}, (K.p2.snd(Gc.Le(1n+Ds.Val.size(f1), Ds.Val.size(v)), Gc.Le(1n+Gc.Tree.words(Re.Tree.of(f1)), Gc.Tree.words(Re.Tree.of(v))), bounds), {==}))), need)))))(prev)); \{}}; \{}}; \{}}; \{}}; \{}}}; \{}}} : @p3: Dg.Puts(x, Ds.Here.with(h, m3), a, bs, b, n, w6, st1, Rf.Runs(x, n, Dg.Put.code(), P.Args(w, a, Sd.Name.len(bs), st1, w4, w5, w6, b, Nil{}), Ds.Here.with(h, m3))) -> Dn.Goal(x, z, st1, bs, v, n, Rf.Runs(x, n, Dg.Put.code(), P.Args(w, a, Sd.Name.len(bs), st1, w4, w5, w6, b, Nil{}), Ds.Here.with(h, m3)))}({\{Ss.Fix: +y2 => +q2 => +max2 => +st2 => +ps2 => \{Ss.Here: +m2 => +r2 => +g2 => +new2 => +old2 => \{Tuple: +layout2 => _ => \{Tuple: +live3 => \{Tuple: \{Tuple: _ => \{Tuple: _ => \{Tuple: +free2 => _ => \{Tuple: +ws2 => bound2 => need2 => Dg.put.goes(n, y2, layout2, q2, max2, st2, ps2, m2, r2, g2, new2, old2, Sh.live.out(y2, q2, max2, st2, ps2, m2, r2, g2, new2, old2, live3), Sh.live.flats(y2, q2, max2, st2, ps2, m2, r2, g2, new2, old2, live3), a, free2, bs, ws2, bound2, need2, w, st1, w4, w5, w6, b); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @x22: Ss.Fix -> @h23: Ss.Here -> @fine22: Ss.Fix.fine(x22) -> @ready22: Dn.Ready(x22, h23, a, z, bs) -> @need2: Dg.Need(Ss.Fix.q(x22), 1n+Sd.Name.len(bs)) -> Dg.Puts(x22, h23, a, bs, b, n, w6, st1, Rf.Runs(x22, n, Dg.Put.code(), P.Args(w, a, Sd.Name.len(bs), st1, w4, w5, w6, b, Nil{}), h23))}(x, Ds.Here.with(h, m3), fine, ready.with(x, h, m3, a, z, bs, keeps, ready), need.less(Ss.Fix.q(x), Nat.add(Sd.Name.len(bs), Gc.Tree.words(Re.Tree.of(v))), 1n+Sd.Name.len(bs), L.le([Sd.Name.len(bs), Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(f1))], [L.F{L.P{L.C{1n}, L.V{2n}}, L.V{1n}}], L.P{L.C{1n}, L.V{0n}}, L.P{L.V{0n}, L.V{1n}}, (K.p2.snd(Gc.Le(1n+Ds.Val.size(f1), Ds.Val.size(v)), Gc.Le(1n+Gc.Tree.words(Re.Tree.of(f1)), Gc.Tree.words(Re.Tree.of(v))), bounds), {==})), need)))))(t); \{}}; \{}}; \{}}} : @g3: Dy.Goes(x, h, a, Nt.Byte.words(Sd.Name.len(bs)), n, Dg.Put.code(), Seven(w, a, Sd.Name.len(bs), st1, w4, w5, w6), f0, Rf.Runs(x, n, Dy.Byte.ins(Dg.Put.code()), Seven(w, a, Sd.Name.len(bs), st1, w4, w5, w6), h)) -> Dn.Goal(x, z, st1, bs, v, n, Rf.Runs(x, n, Dy.Byte.ins(Dg.Put.code()), Seven(w, a, Sd.Name.len(bs), st1, w4, w5, w6), h))}(Dy.goes(x, fine, h, live4, Dl.frame.spare(x, h, a, z, frame), f0, K.and.l(Fl.Val.is_term(f0), Re.Val.is_good(f0, Re.Place.value{}), good0), K.and.r(Fl.Val.is_term(f0), Re.Val.is_good(f0, Re.Place.value{}), good0), a, Dl.frame.past(x, h, a, z, frame), Nt.Byte.words(Sd.Name.len(bs)), n, Dg.Put.code(), Seven(w, a, Sd.Name.len(bs), st1, w4, w5, w6), w5, one, Rk.exp.loc(h, 5n, Seven(w, a, Sd.Name.len(bs), st1, w4, w5, w6), w5, {==}), Sv.tree.word(Re.Tree.of(f0), h, w5, Sp.tree.value(f0), one)))); \{}}; \{}} : @s2: Loads(x, n, 1n, Dy.Byte.ins(Dg.Put.code()), Six(w, a, Sd.Name.len(bs), st1, w4, w5), h, f1) -> Dn.Goal(x, z, st1, bs, v, n, Rf.Runs(x, n, Rest.code(), Six(w, a, Sd.Name.len(bs), st1, w4, w5), h))}(loads.of(x, n, 1n, Dy.Byte.ins(Dg.Put.code()), Six(w, a, Sd.Name.len(bs), st1, w4, w5), h, f1, Co.open.field(Dr.Val.read(v), 1n, x, fine, h, live5, Six(w, a, Sd.Name.len(bs), st1, w4, w5), Rt.L(4n), Pg.Program.name.con(), f1, w4, Rk.exp.loc(h, 4n, Six(w, a, Sd.Name.len(bs), st1, w4, w5), w4, {==}), label, at1, {==}, opn)))); \{}}; \{}} : @s3: Loads(x, n, 0n, Rest.code(), Dz.Args(w, a, Sd.Name.len(bs), st1, w4), h, f0) -> Dn.Goal(x, z, st1, bs, v, n, Rf.Runs(x, n, Con.code(), Dz.Args(w, a, Sd.Name.len(bs), st1, w4), h))}(loads.of(x, n, 0n, Rest.code(), Dz.Args(w, a, Sd.Name.len(bs), st1, w4), h, f0, Co.open.field(u2, 0n, x, fine, h, live6, Dz.Args(w, a, Sd.Name.len(bs), st1, w4), Rt.L(4n), Pg.Program.name.con(), f0, w4, Rk.exp.loc(h, 4n, Dz.Args(w, a, Sd.Name.len(bs), st1, w4), w4, {==}), label, at0, {==}, opn)))
    case Inr{Tuple{+no, Inl{Tuple{+yes, eb}}}}:
      +u = Dr.Val.read(v)
      %Equal.sym(Nt.Res, Rf.Runs(x, n, Read.code(), Dz.Args(w, a, Sd.Name.len(bs), st1, w4), h), Rf.Runs(x, n, Last.code(), Dz.Args(w, a, Sd.Name.len(bs), st1, w4), h), step.if(x, n, False{}, Pg.Program.name.con(), 2n, Con.code(), Last.code(), Dz.Args(w, a, Sd.Name.len(bs), st1, w4), h, u, w4, {==}, {==}, opn, no)) : Dn.Goal(x, z, st1, bs, v, n, _)
      %Equal.sym(Nt.Res, Rf.Runs(x, n, Last.code(), Dz.Args(w, a, Sd.Name.len(bs), st1, w4), h), Rf.Runs(x, n, Dz.Nil.code(), Dz.Args(w, a, Sd.Name.len(bs), st1, w4), h), step.if(x, n, True{}, Pg.Program.name.nil(), 0n, Dz.Nil.code(), Sl.Ins.stuck(), Dz.Args(w, a, Sd.Name.len(bs), st1, w4), h, u, w4, {==}, {==}, opn, yes)) : Dn.Goal(x, z, st1, bs, v, n, _)
      {\{Tuple: +k4 => \{Tuple: e7 => \{Tuple: read2 => rest2 => Inr{Inr{(%Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Fs.Val.bytes(v), Some{Nil{}}, Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Fs.Val.bytes(v), Dr.List.of(Dr.Read(v)), Some{Nil{}}, Dr.bytes.read(v), eb)) : Dn.Out(x, z, st1, bs, _, Rf.Runs(x, n, Dz.Nil.code(), Dz.Args(w, a, Sd.Name.len(bs), st1, w4), h)); (k4, (e7, ((%Equal.sym(List<&2, Word(8n)>, List.append(&2, Word(8n), bs, Nil{}), bs, K.app.nil(Word(8n), bs)) : {Nt.State.read(Ss.Here.state(k4)) == Some{_} : Maybe<&2, List<&2, Word(8n)>>}; read2), rest2))))}}; \{}}; \{}}; \{}} : @s4: Hp.Ex(Ss.Here, k5 => Gc.And({Rf.Runs(x, n, Dz.Nil.code(), Dz.Args(w, a, Sd.Name.len(bs), st1, w4), h) == Nt.Res.ret{st1, Ss.Here.state(k5)} : Nt.Res}, Gc.And({Nt.State.read(Ss.Here.state(k5)) == Some{bs} : Maybe<&2, List<&2, Word(8n)>>}, Gc.And(Ss.Here.live(x, k5), Dl.Here.next(k5, z))))) -> Dn.Goal(x, z, st1, bs, v, n, Rf.Runs(x, n, Dz.Nil.code(), Dz.Args(w, a, Sd.Name.len(bs), st1, w4), h))}({\{Ss.Fix: +y => +q => +max => +st => +ps => \{Ss.Here: +m => +r => +g => +new => +old => \{Tuple: +layout => _ => \{Tuple: +live => \{Tuple: \{Tuple: _ => \{Tuple: _ => \{Tuple: +free => next => \{Tuple: +ws => bound => Dz.nil.goes(n, y, layout, q, max, st, ps, m, r, g, new, old, Sh.live.out(y, q, max, st, ps, m, r, g, new, old, live), Sh.live.flats(y, q, max, st, ps, m, r, g, new, old, live), a, free, bs, ws, bound, z, next, w, st1, w4); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @x2: Ss.Fix -> @h2: Ss.Here -> @fine2: Ss.Fix.fine(x2) -> @ready2: Dn.Ready(x2, h2, a, z, bs) -> Hp.Ex(Ss.Here, k3 => Gc.And({Rf.Runs(x2, n, Dz.Nil.code(), Dz.Args(w, a, Sd.Name.len(bs), st1, w4), h2) == Nt.Res.ret{st1, Ss.Here.state(k3)} : Nt.Res}, Gc.And({Nt.State.read(Ss.Here.state(k3)) == Some{bs} : Maybe<&2, List<&2, Word(8n)>>}, Gc.And(Ss.Here.live(x2, k3), Dl.Here.next(k3, z)))))}(x, h, fine, ready))
    case Inr{Tuple{+no, Inr{Tuple{+not, eb}}}}:
      +u = Dr.Val.read(v)
      %Equal.sym(Nt.Res, Rf.Runs(x, n, Read.code(), Dz.Args(w, a, Sd.Name.len(bs), st1, w4), h), Rf.Runs(x, n, Last.code(), Dz.Args(w, a, Sd.Name.len(bs), st1, w4), h), step.if(x, n, False{}, Pg.Program.name.con(), 2n, Con.code(), Last.code(), Dz.Args(w, a, Sd.Name.len(bs), st1, w4), h, u, w4, {==}, {==}, opn, no)) : Dn.Goal(x, z, st1, bs, v, n, _)
      %Equal.sym(Nt.Res, Rf.Runs(x, n, Last.code(), Dz.Args(w, a, Sd.Name.len(bs), st1, w4), h), Rf.Runs(x, n, Sl.Ins.stuck(), Dz.Args(w, a, Sd.Name.len(bs), st1, w4), h), step.if(x, n, False{}, Pg.Program.name.nil(), 0n, Dz.Nil.code(), Sl.Ins.stuck(), Dz.Args(w, a, Sd.Name.len(bs), st1, w4), h, u, w4, {==}, {==}, opn, not)) : Dn.Goal(x, z, st1, bs, v, n, _)
      Inr{Inr{(%Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Fs.Val.bytes(v), None{}, Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Fs.Val.bytes(v), Dr.List.of(Dr.Read(v)), None{}, Dr.bytes.read(v), eb)) : Dn.Out(x, z, st1, bs, _, Rf.Runs(x, n, Sl.Ins.stuck(), Dz.Args(w, a, Sd.Name.len(bs), st1, w4), h)); (Ss.Here.state(h), St.stuck.run(n, Dz.Args(w, a, Sd.Name.len(bs), st1, w4), h, Ss.Fix.fs(x))))}}

# LEMMA: one round
def round(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd, prev: Prev(x, a, z, st1, n), +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +bs: List<&2, Word(8n)>, +good: Re.Yes.is_term(v), +holds: Ss.holds.of(h, v, w), +ready: Dn.Ready(x, h, a, z, bs), +need: Dg.Need(Ss.Fix.q(x), Nat.add(Sd.Name.len(bs), Gc.Tree.words(Re.Tree.of(v))))) -> Dn.Goal(x, z, st1, bs, v, n, Ss.Helper.run(x, n, Rt.Rt.output(), P.Next(w, a, Sd.Name.len(bs), st1), h)):
  +t4 = K.and.r(Fl.Val.is_term(v), Re.is_good.value(v), good)
  -t3 = Gc.And(Dl.Frame(x, h, a, z), Dl.Here.bytes(h, a, bs))
  +t1 = P.Next(w, a, Sd.Name.len(bs), st1)
  -t2 = Rf.Runs(x, n, Out.code(), t1, h)
  +live = K.p2.fst(Ss.Here.live(x, h), t3, ready)
  +frame = K.p2.fst(Dl.Frame(x, h, a, z), Dl.Here.bytes(h, a, bs), K.p2.snd(Ss.Here.live(x, h), t3, ready))
  %Equal.sym(Nt.Res, Ss.Helper.run(x, n, Rt.Rt.output(), t1, h), t2, out.run(x, n, h, w, a, Sd.Name.len(bs), st1)) : Dn.Goal(x, z, st1, bs, v, n, _)
  {\{Inl: \{Tuple: e => lt => Inl{(e, lt.far(n, 1n+Ss.Helper.steps(x), Ds.Val.size(v), Gc.Steps(Ss.Fix.max(x)), lt, L.le([Ss.Far(x)], Nil{}, L.P{L.C{65n}, L.V{0n}}, L.P{L.C{255n}, L.P{L.C{64n}, L.V{0n}}}, {==})))}; \{}}; \{Inr: \{Tuple: +m => \{Tuple: +w4 => \{Tuple: e => \{Tuple: keeps => opn => (%Equal.sym(Nt.Res, t2, Rf.Runs(x, n, Read.code(), Dz.Args(w, a, Sd.Name.len(bs), st1, w4), Ds.Here.with(h, m)), e) : Dn.Goal(x, z, st1, bs, v, n, _); read.goal(x, fine, n, a, z, st1, bs, v, w, w4, good, Ds.Here.with(h, m), ready.with(x, h, m, a, z, bs, keeps, ready), need, opn, prev, Dc.list.case(Dr.Read(v), Dc.read.good(v, t4)))); \{}}; \{}}; \{}}; \{}}; \{}}} : @g2: Co.Goes(x, h, a, Te.words.len(bs), n, Read.code(), t1, Dr.Val.read(v), t2) -> Dn.Goal(x, z, st1, bs, v, n, t2)}(Co.open.run(x, fine, h, live, Dl.frame.spare(x, h, a, z, frame), v, K.and.l(Fl.Val.is_term(v), Re.is_good.value(v), good), t4, w, holds, a, Dl.frame.past(x, h, a, z, frame), Te.words.len(bs), n, Rt.L(0n), Read.code(), t1, Rk.exp.loc(h, 0n, t1, w, {==})))

def loop(n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +a: Nat, +z: Maybe<&2, Gc.Tree>, +st1: Nt.Wd) -> Loop(x, a, z, st1, n):
  match n:
    case 0n:
      +h => +v => +w => +bs => +good => +holds => +ready => +need => round(x, fine, 0n, a, z, st1, Unit{}, h, v, w, bs, good, holds, ready, need)
    case 1n+(+p):
      h => v => w => bs => good => holds => ready => need => round(x, fine, 1n+p, a, z, st1, loop(p, x, fine, a, z, st1), h, v, w, bs, good, holds, ready, need)

def Dn.output(x, fine, a, z, st1, h, ready, v, good, w, holds, need, n):
  loop(n, x, fine, a, z, st1)(h, v, w, Nil{}, good, holds, ready, need)
