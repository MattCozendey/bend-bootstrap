# The engine: one compile
# =======================
#
# From the parts of law 1 (laws.bend): after a compile the host has the module of a fresh
# compile, and its pieces are again those of the turns of the engine (compile.good).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/numbers.bend as Nb
import ../../../Compiler/Wasm/Link/proofs/num_reg.bend as G
import ../../../Compiler/Wasm/Link/proofs/num_edit.bend as E
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as En
import ../spec.bend as Sp
import ./ops.bend as Op
import ./turns.bend as Tn
import ./laws.bend as La
import ./session.bend as Se
import ./tab_fresh.bend as Fr
# the proofs of the laws that are used here
import ./turn_next.bend as Ne
import ./host_module.bend as Ho
import ../../../Compiler/Wasm/Build/impl.bend as Bui
import ../../../Shared/proofs/split.bend as By
import ./terms.bend as Te

# Pieces
# ------

# what the host had before the turns us, when it had bs before the turns ts
def Before(us: Tn.Turns(), +ts: Tn.Turns(), +bs: Se.Pieces()) -> Se.Pieces():
  match us:
    case Nil{}:
      Tn.Turns.pieces(ts, bs)
    case Con{_, _}:
      bs

# FACT: the pieces after the turn t, which comes after ts or starts anew
def pieces.after(+t: Tn.Turn, +us: Tn.Turns(), +ts: Tn.Turns(), +bs: Se.Pieces(), a: La.After(us, ts)) -> {Sp.Host.patches(Tn.Turn.patches(t, us), Tn.Turns.pieces(ts, bs)) == Tn.Turns.pieces(Con{t, us}, Before(us, ts, bs)) : Se.Pieces()}:
  %{\{Nil: a2 => {==}; \{Con: w2851 => w2852 => a2 => (%a2 : {Tn.Turns.pieces(Con{w2851, w2852}, bs) == Tn.Turns.pieces(_, bs) : Se.Pieces()}; {==}); \{}}} : @us2: Tn.Turns() -> @a2: La.After(us2, ts) -> {Tn.Turns.pieces(us2, Before(us2, ts, bs)) == Tn.Turns.pieces(ts, bs) : Se.Pieces()}}(us, a) : {Sp.Host.patches(Tn.Turn.patches(t, us), _) == Tn.Turns.pieces(Con{t, us}, Before(us, ts, bs)) : Se.Pieces()}
  {==}

# the module that the host has. m: the module that a fresh compile gives
def host.has(+t: Tn.Turn, +us: Tn.Turns(), +ts: Tn.Turns(), +bs: Se.Pieces(), +r: Tn.Right(Con{t, us}), a: La.After(us, ts), +p: Se.Bytes(), e: {Lk.Linked.bytes(Tn.Turns.linked(Con{t, us})) == p : Se.Bytes()}) -> {Sp.Host.join(Sp.Host.patches(Tn.Turn.patches(t, us), Tn.Turns.pieces(ts, bs))) == p : Se.Bytes()}:
  -t1 = Tn.Turns.pieces(Con{t, us}, Before(us, ts, bs))
  %Equal.sym(Se.Pieces(), Sp.Host.patches(Tn.Turn.patches(t, us), Tn.Turns.pieces(ts, bs)), t1, pieces.after(t, us, ts, bs, a)) : {Sp.Host.join(_) == p : Se.Bytes()}
  %e : {Sp.Host.join(t1) == _ : Se.Bytes()}
  La.the_host_has_the_module(t, us, r, Before(us, ts, bs))

# the module of the turn t is that of a fresh compile
def turn.module(+t: Tn.Turn, +us: Tn.Turns(), +rt: Ob.Obj, +f: Nat, +ds: List<&2, Bk.Def>, r: Tn.Right(us), fr: E.Fair(Tn.Turn.edits(t), Tn.Turns.homes(us)),
  er: {Tn.Turn.runtime(t) == La.Start(rt, f, ds) : Ob.Obj}, eh: {Tn.Turns.homes(Con{t, us}) == La.Fresh.homes(rt, f, ds) : G.Reg()}) ->
  {Op.module.of(rt, ds, f) == Lk.Linked.module(Tn.Turns.linked(Con{t, us})) : Se.Mod()}:
  -t2 = Lk.Linked.module(Nb.Parts.linked(Tn.Turn.runtime(t), Tn.Turns.homes(Con{t, us})))
  -t1 = Lk.Linked.module(Tn.Turns.linked(Con{t, us}))
  Equal.trans(Se.Mod(), Op.module.of(rt, ds, f), Lk.Linked.module(Nb.Parts.linked(La.Start(rt, f, ds), La.Fresh.homes(rt, f, ds))), t1, Se.fresh.module(rt, f, ds),
    (%er : {Lk.Linked.module(Nb.Parts.linked(_, La.Fresh.homes(rt, f, ds))) == t1 : Se.Mod()};
     %eh : {Lk.Linked.module(Nb.Parts.linked(Tn.Turn.runtime(t), _)) == t1 : Se.Mod()};
     Equal.sym(Se.Mod(), t1, t2,
       Se.as.mod(t1, t2, La.one_module(t, us, r, fr)))))

def Goes(+qs: List<&2, Lk.Patch>, +st: En.Engine, +n: Op.Seed, +h: Op.Ops(), +ps: Se.Pieces()) -> Data:
  Sigma<&2, &2, Op.Ops(), g => Sigma<&2, &2, Tn.Turns(), us => Sigma<&2, &2, Se.Pieces(), bs => K.P2({st == Op.run(g, n) : En.Engine}, K.P2({Op.book(g) == Op.book(h) : List<&2, Bk.Def>}, K.P2({Sp.Host.patches(qs, ps) == Tn.Turns.pieces(us, bs) : Se.Pieces()}, La.Kept(n, g, us))))>>>

# the compile c, after which the host has the module of a fresh compile of ds
def Good(c: En.Compiled, +n: Op.Seed, +h: Op.Ops(), +ds: List<&2, Bk.Def>, +ps: Se.Pieces()) -> Data:
  match c:
    case En.Compiled{+qs, +st, _}:
      K.P2({Sp.Host.join(Sp.Host.patches(qs, ps)) == Op.build.runtime(n, ds) : Se.Bytes()}, Goes(qs, st, n, h, ps))

# the operations g, and then a compile that ends with the program la
def Last(+pl: Bool, +la: En.Last, +g: Op.Ops()) -> Op.Ops():
  Con{Op.Op.last{pl, la}, g}

# la: the program that was too large
def plain.goes(+qs: List<&2, Lk.Patch>, +n: Op.Seed, +h: Op.Ops(), +g: Op.Ops(), +la: En.Last, +ps: Se.Pieces(), eb: {Op.book(g) == Op.book(h) : List<&2, Bk.Def>}) -> Goes(qs, En.Engine.linked(En.Engine.with(Op.with.run(g, n, la), En.Last.none()), True{}), n, h, ps):
  +t1 = En.Last.none()
  %Equal.sym(En.Engine, En.Engine.with(Op.with.run(g, n, la), t1), En.Engine.with(Op.run(g, n), t1), Se.with.with(Op.run(g, n), la, t1)) : Goes(qs, En.Engine.linked(_, True{}), n, h, ps)
  (Last(True{}, t1, g), (Nil{}, (Sp.Host.patches(qs, ps), ({==}, (eb, ({==}, (%Equal.sym(En.Last, En.Engine.last(En.Engine.linked(En.Engine.with(Op.run(g, n), t1), True{})), t1, Se.with.last(Op.run(g, n), t1, True{})) : {En.Last.rank(_) == 0n : Nat}; {==})))))))

# the first turn of a program from nothing, whatever the host had
def first.has(+rt: Ob.Obj, +es: List<&2, Lk.Edit>, +ps: Se.Pieces(), f: E.Fair(es, Nil{}), e: K.Yes(Lk.Linked.fits(Tn.Turns.linked(Con{Se.First(rt, es), Nil{}}))), +p: Se.Bytes(), eb: {Lk.Linked.bytes(Tn.Turns.linked(Con{Se.First(rt, es), Nil{}})) == p : Se.Bytes()}) ->
  {Sp.Host.join(Sp.Host.patches(En.Step.whole(Lk.Linked.step(Lk.Linked.empty(), rt, es)), ps)) == p : Se.Bytes()}:
  -t1 = Tn.Turn.patches(Se.First(rt, es), Nil{})
  %Equal.sym(List<&2, Lk.Patch>, En.Step.whole(Lk.Linked.step(Lk.Linked.empty(), rt, es)), t1, Se.whole.first(rt, es)) : {Sp.Host.join(Sp.Host.patches(_, ps)) == p : Se.Bytes()}
  %Equal.sym(Se.Pieces(), ps, Tn.Turns.pieces(Nil{}, ps), {==}) : {Sp.Host.join(Sp.Host.patches(t1, _)) == p : Se.Bytes()}
  host.has(Se.First(rt, es), Nil{}, Nil{}, ps, (f, (e, (Unit{}, Unit{}))), Unit{}, p, eb)

# FACT: a program that ends at once is one too
def status.step(+rt: Ob.Obj, +s: Nt.Wd) -> {Bui.Status.step(rt, s) == Lk.Linked.step(Lk.Linked.empty(), Bui.Status.runtime(rt, s), Nil{}) : Lk.Step}:
  {==}

# The plain program
# -----------------

# rt: the runtime of the engine; r0: it with the start of the plain program, whose edits
# are es
def Bares(+rt: Ob.Obj, +ds: List<&2, Bk.Def>, +es: List<&2, Lk.Edit>) -> Data:
  K.P2(E.Fair(es, Nil{}), {G.Reg.edits(es, Nil{}) == La.Fresh.homes(rt, 0n, ds) : G.Reg()})

# the module of the plain program is that of a fresh compile
def bare.module(+rt: Ob.Obj, +ds: List<&2, Bk.Def>, +es: List<&2, Lk.Edit>, b: Bares(rt, ds, es)) -> {Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(0n, ds)) == Lk.Linked.module(Tn.Turns.linked(Con{Se.First(La.Start(rt, 0n, ds), es), Nil{}})) : Se.Mod()}:
  (f, e) = b
  +t2 = La.Start(rt, 0n, ds)
  -t1 = Lk.Linked.module(Tn.Turns.linked(Con{Se.First(t2, es), Nil{}}))
  Equal.trans(Se.Mod(), Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(0n, ds)), Lk.Linked.module(Nb.Parts.linked(t2, La.Fresh.homes(rt, 0n, ds))), t1, Se.fresh.module(rt, 0n, ds),
    (%e : {Lk.Linked.module(Nb.Parts.linked(t2, _)) == t1 : Se.Mod()};
     Equal.sym(Se.Mod(), t1, Lk.Linked.module(Nb.Parts.linked(t2, G.Reg.edits(es, Nil{}))), Se.first.module(t2, es, f))))

def bare.fits(+s: Lk.Step, +rt: Ob.Obj, +ds: List<&2, Bk.Def>, +es: List<&2, Lk.Edit>, +b: Bool, e: {s == Lk.Linked.step(Lk.Linked.empty(), La.Start(rt, 0n, ds), es) : Lk.Step}, eb: {Lk.Linked.fits(Lk.Step.linked(s)) == b : Bool}) -> {Lk.Linked.fits(Tn.Turns.linked(Con{Se.First(La.Start(rt, 0n, ds), es), Nil{}})) == b : Bool}:
  -t2 = Lk.Linked.step(Lk.Linked.empty(), La.Start(rt, 0n, ds), es)
  -t1 = Tn.Turns.linked(Con{Se.First(La.Start(rt, 0n, ds), es), Nil{}})
  %{(%Equal.sym(Lk.Step, s, t2, e) : {Lk.Step.linked(_) == t1 : Lk.Linked}; Equal.sym(Lk.Linked, t1, Lk.Step.linked(t2), Se.first.linked(La.Start(rt, 0n, ds), es))) : {Lk.Step.linked(s) == t1 : Lk.Linked}} : {Lk.Linked.fits(_) == b : Bool}
  eb

# the program that ends at once, as a first turn
def ends.linked(+rt: Ob.Obj, +s: Nt.Wd) -> {Bui.Status.linked(rt, s) == Tn.Turns.linked(Con{Se.First(Bui.Status.runtime(rt, s), Nil{}), Nil{}}) : Lk.Linked}:
  +t1 = Bui.Status.runtime(rt, s)
  %Equal.sym(Lk.Linked, Tn.Turns.linked(Con{Se.First(t1, Nil{}), Nil{}}), Lk.Step.linked(Lk.Linked.step(Lk.Linked.empty(), t1, Nil{})), Se.first.linked(t1, Nil{})) : {Bui.Status.linked(rt, s) == _ : Lk.Linked}
  %status.step(rt, s) : {Bui.Status.linked(rt, s) == Lk.Step.linked(_) : Lk.Linked}
  {==}

# A compile
# ---------

def Room(+n: Op.Seed) -> Data:
  K.Yes(Lk.Linked.fits(Bui.Status.linked(Op.Seed.runtime(n), Nt.Status.memory())))

def with.run(+n: Op.Seed, +g: Op.Ops(), +la: En.Last) -> {En.Engine.runtime(Op.with.run(g, n, la)) == Op.Seed.runtime(n) : Ob.Obj}:
  %Fr.runtime.ok(g, n) : {En.Engine.runtime(Op.with.run(g, n, la)) == _ : Ob.Obj}
  Se.with.runtime(Op.run(g, n), la)

def bare.of(+st: En.Engine, -s: Lk.Step, e: {Bui.Book.step(En.Engine.runtime(st), En.Engine.defs(st), Bd.Known.plain(En.Engine.known(st))) == s : Lk.Step}) -> {Se.Bare(st) == s : Lk.Step}:
  e

def end.true(+qs: List<&2, Lk.Patch>, +st: En.Engine) -> {En.Compiled{qs, En.Engine.linked(st, False{}), True{}} == En.Compiled.end(En.Compiled{qs, st, True{}}) : En.Compiled}:
  {==}

def end.false(+qs: List<&2, Lk.Patch>, +st: En.Engine) -> {En.Compiled.plain(Lk.Linked.fits(Lk.Step.linked(Se.Bare(st))), Se.Bare(st), st) == En.Compiled.end(En.Compiled{qs, st, False{}}) : En.Compiled}:
  {==}

def same.book(-ds: List<&2, Bk.Def>, -g: Op.Ops(), -h: Op.Ops(), e: {Op.book(g) == Op.book(h) : List<&2, Bk.Def>}, s: Op.Same(ds, h)) -> Op.Same(ds, g):
  %Equal.sym(List<&2, Bk.Def>, Op.book(g), Op.book(h), e) : Sp.Books.same(ds, _)
  s

def compile.is(+st: En.Engine) -> {En.Compiled.end(En.Engine.try(st)) == En.Engine.compile(st) : En.Compiled}:
  {==}

# FACT: after a compile the host has the module of a fresh compile of ds, and its pieces are
# those of the turns of the engine again
def compile.good(+n: Op.Seed, +h: Op.Ops(), +ds: List<&2, Bk.Def>, +ts: Tn.Turns(), +bs: Se.Pieces(), +room: Room(n), +same: Op.Same(ds, h), +kept: La.Kept(n, h, ts)) -> Good(Op.compile.run(h, n), n, h, ds, Tn.Turns.pieces(ts, bs)):
  +t6 = Nt.Status.memory()
  +t5 = Op.build.runtime(n, ds)
  +t2 = Tn.Turns.pieces(ts, bs)
  +t1 = Op.Seed.runtime(n)
  +t11 = Bui.Status.module(t1, t6)
  -t8 = Bui.Book.module(t1, Bd.Defs.of(ds), Op.Fresh(0n, ds))
  %compile.is(Op.run(h, n)) : Good(_, n, h, ds, t2)
  {\{En.Compiled: +qs => +st => ok => \{Tuple: +g => \{Tuple: +la => (+t4 = Op.with.run(g, n, la); \{Tuple: +t => \{Tuple: +us => (+t9 = Tn.Turns.linked(Con{t, us}); (-t3 = Lk.Linked.fits(t9); \{Tuple: +e1 => \{Tuple: +ek => \{Tuple: +a => \{Tuple: eq => \{Tuple: eo => \{Tuple: +fr => \{Tuple: ch => \{Tuple: +r => \{Tuple: +er => \{Tuple: +eh => \{Tuple: _ => kept3 => {\{True: +eo2 => kept2 => (%end.true(qs, st) : Good(_, n, h, ds, t2); %Equal.sym(List<&2, Lk.Patch>, qs, Tn.Turn.patches(t, us), eq) : Good(En.Compiled{_, En.Engine.linked(st, False{}), True{}}, n, h, ds, t2); %Equal.sym(En.Engine, st, t4, e1) : Good(En.Compiled{Tn.Turn.patches(t, us), En.Engine.linked(_, False{}), True{}}, n, h, ds, t2); +rt = t1; +f = Op.Seed.fuel(n); +l = t9; +t10 = Lk.Linked.bytes(l); (host.has(t, us, ts, bs, (fr, (Equal.sym(Bool, True{}, t3, eo2), (ch, r))), a, t5, (%Se.build.fresh(rt, f, ds) : {t10 == _ : Se.Bytes()}; %Equal.sym(Se.Mod(), Op.module.of(rt, ds, f), Some{t10}, (%Se.module.some(l, Equal.sym(Bool, True{}, t3, eo2)) : {Op.module.of(rt, ds, f) == _ : Se.Mod()}; turn.module(t, us, rt, f, ds, r, fr, er, eh))) : {t10 == Bd.Module.first(_, u => Op.first.module(rt, ds)) : Se.Bytes()}; Se.first.has(t10, u => Op.first.module(rt, ds)))), (Last(False{}, la, g), (Con{t, us}, (Before(us, ts, bs), ({==}, (ek, (pieces.after(t, us, ts, bs, a), kept2)))))))); \{False: +eo2 => kept2 => (%end.false(qs, st) : Good(_, n, h, ds, t2); %Equal.sym(En.Engine, st, t4, e1) : Good(En.Compiled.plain(Lk.Linked.fits(Lk.Step.linked(Se.Bare(_))), Se.Bare(_), _), n, h, ds, t2); {\{Tuple: +es => (-t7 = La.step.empty(n, ds, es); \{Tuple: +p1 => +p2 => (+rt2 = t1; +f2 = Op.Seed.fuel(n); +t12 = turn.module(t, us, rt2, f2, ds, r, fr, er, eh); +l2 = t9; +s = Se.Bare(t4); By.bool.of(Lk.Linked.fits(Lk.Step.linked(s)), b => Good(En.Compiled.plain(b, s, t4), n, h, ds, t2), +eb => ((-t32 = Bui.Book.module(t1, Bd.Defs.of(ds), Op.Fresh(0n, ds)); +t13 = Tn.Turns.linked(Con{Se.First(La.Start(t1, 0n, ds), es), Nil{}}); +t22 = Lk.Linked.bytes(t13); +fits = {bare.fits(s, t1, ds, es, True{}, (%Se.bare.with(Op.run(g, n), la) : {_ == t7 : Lk.Step}; bare.of(Op.run(g, n), t7, p1)), eb) : K.Yes(Lk.Linked.fits(t13))}; %Equal.sym(Lk.Step, s, Lk.Linked.step(Lk.Linked.empty(), La.Start(t1, 0n, ds), es), (%Se.bare.with(Op.run(g, n), la) : {_ == t7 : Lk.Step}; bare.of(Op.run(g, n), t7, p1))) : {Sp.Host.join(Sp.Host.patches(En.Step.whole(_), t2)) == Bui.Book.build(t1, Op.Seed.fuel(n), ds) : Se.Bytes()}; first.has(La.Start(t1, 0n, ds), es, t2, K.p2.fst(E.Fair(es, Nil{}), {G.Reg.edits(es, Nil{}) == La.Fresh.homes(t1, 0n, ds) : G.Reg()}, p2), fits, Bui.Book.build(t1, Op.Seed.fuel(n), ds), (%Se.build.none(t1, Op.Seed.fuel(n), ds, (%Se.module.none(l2, Equal.sym(Bool, False{}, t3, eo2)) : {Op.module.of(rt2, ds, f2) == _ : Se.Mod()}; t12)) : {t22 == _ : Se.Bytes()}; (%Equal.sym(Se.Mod(), t32, Some{t22}, (%Se.module.some(t13, fits) : {t32 == _ : Se.Mod()}; bare.module(t1, ds, es, p2))) : {t22 == Bd.Module.first(_, v => Te.module.memory(t1)) : Se.Bytes()}; Se.first.has(t22, v => Te.module.memory(t1)))))), plain.goes(En.Step.whole(s), n, h, g, la, t2, ek)), eb => ((%Equal.sym(Ob.Obj, En.Engine.runtime(t4), t1, with.run(n, g, la)) : {Sp.Host.join(Sp.Host.patches(En.Step.whole(Bui.Status.step(_, t6)), t2)) == t5 : Se.Bytes()}; (+w = t6; %Equal.sym(Lk.Step, Bui.Status.step(t1, w), Lk.Linked.step(Lk.Linked.empty(), Bui.Status.runtime(t1, w), Nil{}), status.step(t1, w)) : {Sp.Host.join(Sp.Host.patches(En.Step.whole(_), t2)) == t5 : Se.Bytes()}; first.has(Bui.Status.runtime(t1, w), Nil{}, t2, Unit{}, (%ends.linked(t1, w) : K.Yes(Lk.Linked.fits(_)); room), t5, (%ends.linked(t1, w) : {Lk.Linked.bytes(_) == t5 : Se.Bytes()}; %K.heads.eq(Word(8n), Bui.Status.module(t1, w), Lk.Linked.bytes(Bui.Status.linked(t1, w)), {==}) : {_ == t5 : Se.Bytes()}; (%Se.build.none(t1, Op.Seed.fuel(n), ds, (%Se.module.none(l2, Equal.sym(Bool, False{}, t3, eo2)) : {Op.module.of(rt2, ds, f2) == _ : Se.Mod()}; t12)) : {Bui.Status.module(t1, w) == _ : Se.Bytes()}; (%Equal.sym(Se.Mod(), t8, None{}, (%Se.module.none(Tn.Turns.linked(Con{Se.First(La.Start(t1, 0n, ds), es), Nil{}}), bare.fits(s, t1, ds, es, False{}, (%Se.bare.with(Op.run(g, n), la) : {_ == t7 : Lk.Step}; bare.of(Op.run(g, n), t7, p1)), eb)) : {t8 == _ : Se.Mod()}; bare.module(t1, ds, es, p2))) : {t11 == Bd.Module.first(_, v => t11) : Se.Bytes()}; Se.first.lacks(t11))))))), plain.goes(En.Step.whole(Bui.Status.step(En.Engine.runtime(t4), t6)), n, h, g, la, t2, ek)))); \{}}); \{}} : @pl2: Sigma<&2, &2, List<&2, Lk.Edit>, es2 => La.Plain(Op.run(g, n), n, ds, es2)> -> Good(En.Compiled.plain(Lk.Linked.fits(Lk.Step.linked(Se.Bare(t4))), Se.Bare(t4), t4), n, h, ds, t2)}(La.the_plain_program(n, g, ds, same.book(ds, g, h, ek, same)))); \{}}} : @+ok2: Bool -> @+eo2: {ok2 == t3 : Bool} -> @kept2: La.Unless(Bool.not(ok2), La.Kept(n, Last(False{}, la, g), Con{t, us})) -> Good(En.Compiled.end(En.Compiled{qs, st, ok2}), n, h, ds, t2)}(ok, eo, kept3); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}})); \{}}; \{}}); \{}}; \{}}; \{}} : @c2: En.Compiled -> @e2: La.Ends(c2, n, h, ds, ts) -> Good(En.Compiled.end(c2), n, h, ds, t2)}(En.Engine.try(Op.run(h, n)), La.a_compile_is_a_turn(n, h, ds, same, ts, kept))
