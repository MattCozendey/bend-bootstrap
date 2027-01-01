# The engine: one compile
# =======================
#
# From the parts of law 1 (laws.bend): after a compile the host has the module of a fresh
# compile, and its pieces are again those of the turns of the engine (compile.good).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/Wasm/Link/numbers.bend as Nb
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Targets/Wasm/Link/proofs/num_edit.bend as E
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as En
import ../core.bend as Co
import ../spec.bend as Sp
import ./ops.bend as Op
import ./turns.bend as Tn
import ./laws.bend as La
import ./link_turns.bend as Lt
import ./link_laws.bend as Li
import ./session.bend as Se
import ./tab_fresh.bend as Fr
# the proofs of the laws that are used here
import ./turn_next.bend as Ne
import ./host_module.bend as Ho
import ../../../Targets/Wasm/Build/impl.bend as Bui
import ../../../Targets/shared/backend.bend as Be
import ../../../Targets/shared/proofs/turns.bend as Tu
import ../../../Targets/Wasm/tuning.bend as Tune

# Pieces
# ------

def pieces.con(+t: Tn.Turn(Ob.Obj, Ob.Obj), +us: Tn.Turns(Ob.Obj, Ob.Obj), +ps: Se.Pieces()) -> {Sp.Host.patches(Tn.Turn.patches(t, us), Tn.Turns.pieces(us, ps)) == Tn.Turns.pieces(Con{t, us}, ps) : Se.Pieces()}:
  {==}

def pieces.nil(-ps: Se.Pieces()) -> {ps == Tn.Turns.pieces(Nil{}, ps) : Se.Pieces()}:
  {==}

# what the host had before the turns us, when it had bs before the turns ts
def Before(us: Tn.Turns(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +bs: Se.Pieces()) -> Se.Pieces():
  match us:
    case Nil{}:
      Tn.Turns.pieces(ts, bs)
    case Con{_, _}:
      bs

def before.is(us: Tn.Turns(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +bs: Se.Pieces(), a: La.After(Ob.Obj, Ob.Obj, us, ts)) -> {Tn.Turns.pieces(us, Before(us, ts, bs)) == Tn.Turns.pieces(ts, bs) : Se.Pieces()}:
  match us:
    case Nil{}:
      {==}
    case Con{+u, +rest}:
      %a : {Tn.Turns.pieces(Con{u, rest}, bs) == Tn.Turns.pieces(_, bs) : Se.Pieces()}
      {==}

# FACT: the pieces after the turn t, which comes after ts or starts anew
def pieces.after(+t: Tn.Turn(Ob.Obj, Ob.Obj), +us: Tn.Turns(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +bs: Se.Pieces(), a: La.After(Ob.Obj, Ob.Obj, us, ts)) -> {Sp.Host.patches(Tn.Turn.patches(t, us), Tn.Turns.pieces(ts, bs)) == Tn.Turns.pieces(Con{t, us}, Before(us, ts, bs)) : Se.Pieces()}:
  %before.is(us, ts, bs, a) : {Sp.Host.patches(Tn.Turn.patches(t, us), _) == Tn.Turns.pieces(Con{t, us}, Before(us, ts, bs)) : Se.Pieces()}
  pieces.con(t, us, Before(us, ts, bs))

# Modules
# -------

def as.bytes(-a: Se.Bytes(), -b: Se.Bytes(), h: {a == b : La.Bytes()}) -> {a == b : Se.Bytes()}:
  h

# the module that the host has. m: the module that a fresh compile gives
def host.has(+t: Tn.Turn(Ob.Obj, Ob.Obj), +us: Tn.Turns(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +bs: Se.Pieces(), +r: Tn.Right(Con{t, us}), a: La.After(Ob.Obj, Ob.Obj, us, ts), +p: Se.Bytes(), e: {Lk.Linked.bytes(Tn.Turns.linked(Con{t, us})) == p : Se.Bytes()}) -> {Sp.Host.join(Sp.Host.patches(Tn.Turn.patches(t, us), Tn.Turns.pieces(ts, bs))) == p : Se.Bytes()}:
  %Equal.sym(Se.Pieces(), Sp.Host.patches(Tn.Turn.patches(t, us), Tn.Turns.pieces(ts, bs)), Tn.Turns.pieces(Con{t, us}, Before(us, ts, bs)), pieces.after(t, us, ts, bs, a)) : {Sp.Host.join(_) == p : Se.Bytes()}
  Equal.trans(Se.Bytes(), Sp.Host.join(Tn.Turns.pieces(Con{t, us}, Before(us, ts, bs))), Lk.Linked.bytes(Tn.Turns.linked(Con{t, us})), p,
    as.bytes(Sp.Host.join(Tn.Turns.pieces(Con{t, us}, Before(us, ts, bs))), Lk.Linked.bytes(Tn.Turns.linked(Con{t, us})), Li.the_host_has_the_module(t, us, r, Before(us, ts, bs))), e)

# the module of the turn t is that of a fresh compile
def turn.module(+t: Tn.Turn(Ob.Obj, Ob.Obj), +us: Tn.Turns(Ob.Obj, Ob.Obj), +rt: Ob.Obj, +f: Nat, +ds: List<&2, Bk.Def>, r: Tn.Right(us), fr: Tu.Fair(Ob.Obj, Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, us)),
  er: {Tn.Turn.runtime(Ob.Obj, Ob.Obj, t) == La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, f, ds) : Ob.Obj}, eh: {Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, us}) == La.Fresh.homes(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, rt, f, ds) : G.Reg(Ob.Obj)}) ->
  {Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), f, ds)) == Lk.Linked.module(Tn.Turns.linked(Con{t, us})) : Se.Mod()}:
  Equal.trans(Se.Mod(), Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), f, ds)), Lk.Linked.module(Nb.Parts.linked(La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, f, ds), La.Fresh.homes(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, rt, f, ds))), Lk.Linked.module(Tn.Turns.linked(Con{t, us})), Se.fresh.module(rt, f, ds),
    (%er : {Lk.Linked.module(Nb.Parts.linked(_, La.Fresh.homes(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, rt, f, ds))) == Lk.Linked.module(Tn.Turns.linked(Con{t, us})) : Se.Mod()};
     %eh : {Lk.Linked.module(Nb.Parts.linked(Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), _)) == Lk.Linked.module(Tn.Turns.linked(Con{t, us})) : Se.Mod()};
     Equal.sym(Se.Mod(), Lk.Linked.module(Tn.Turns.linked(Con{t, us})), Lk.Linked.module(Nb.Parts.linked(Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, us}))),
       Se.as.mod(Lk.Linked.module(Tn.Turns.linked(Con{t, us})), Lk.Linked.module(Nb.Parts.linked(Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, us}))), Li.one_module(t, us, r, fr)))))

# What a compile gives
# --------------------

# the engine st and its host, which had the pieces ps before it got the patches qs, are
# those of the operations g and the turns us
def Next(+qs: List<&2, Lk.Patch>, +st: En.Engine, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ps: Se.Pieces(), +g: Op.Ops(Ob.Obj, Lk.Linked), +us: Tn.Turns(Ob.Obj, Ob.Obj), +bs: Se.Pieces()) -> Data:
  K.P2({st == Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n) : En.Engine}, K.P2({Op.book(Ob.Obj, Lk.Linked, g) == Op.book(Ob.Obj, Lk.Linked, h) : List<&2, Bk.Def>}, K.P2({Sp.Host.patches(qs, ps) == Tn.Turns.pieces(us, bs) : Se.Pieces()}, La.Kept(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, ~En.Link.step, n, g, us))))

def Goes(+qs: List<&2, Lk.Patch>, +st: En.Engine, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ps: Se.Pieces()) -> Data:
  Sigma<&2, &2, Op.Ops(Ob.Obj, Lk.Linked), g => Sigma<&2, &2, Tn.Turns(Ob.Obj, Ob.Obj), us => Sigma<&2, &2, Se.Pieces(), bs => Next(qs, st, n, h, ps, g, us, bs)>>>

# the compile c, after which the host has the module of a fresh compile of ds
def Good(c: En.Compiled, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +ps: Se.Pieces()) -> Data:
  match c:
    case En.Compiled{+qs, +st, _}:
      K.P2({Sp.Host.join(Sp.Host.patches(qs, ps)) == Bui.Book.build(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds) : Se.Bytes()}, Goes(qs, st, n, h, ps))

# the operations g, and then a compile that ends with the program la
def Last(+pl: Bool, +la: Co.Last<Ob.Obj, Lk.Linked>, +g: Op.Ops(Ob.Obj, Lk.Linked)) -> Op.Ops(Ob.Obj, Lk.Linked):
  Con{Op.Op.last{pl, la}, g}

# the engine keeps nothing of a program without the optimizer
def plain.kept(+n: Op.Seed<Ob.Obj>, +g: Op.Ops(Ob.Obj, Lk.Linked)) -> La.Kept(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, ~En.Link.step, n, Last(True{}, En.Last.none(), g), Nil{}):
  %Equal.sym(Co.Last<Ob.Obj, Lk.Linked>, En.Engine.last(En.Engine.linked(En.Engine.with(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), En.Last.none()), True{})), En.Last.none(), Se.with.last(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), En.Last.none(), True{})) : {En.Last.rank(_) == 0n : Nat}
  {==}

# la: the program that was too large
def plain.goes(+qs: List<&2, Lk.Patch>, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +g: Op.Ops(Ob.Obj, Lk.Linked), +la: Co.Last<Ob.Obj, Lk.Linked>, +ps: Se.Pieces(), eb: {Op.book(Ob.Obj, Lk.Linked, g) == Op.book(Ob.Obj, Lk.Linked, h) : List<&2, Bk.Def>}) -> Goes(qs, En.Engine.linked(En.Engine.with(En.Engine.with(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), la), En.Last.none()), True{}), n, h, ps):
  %Equal.sym(En.Engine, En.Engine.with(En.Engine.with(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), la), En.Last.none()), En.Engine.with(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), En.Last.none()), Se.with.with(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), la, En.Last.none())) : Goes(qs, En.Engine.linked(_, True{}), n, h, ps)
  (Last(True{}, En.Last.none(), g), (Nil{}, (Sp.Host.patches(qs, ps), ({==}, (eb, ({==}, plain.kept(n, g)))))))

def right.one(+t: Tn.Turn(Ob.Obj, Ob.Obj), f: Tu.Fair(Ob.Obj, Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Nil{}), e: {Lk.Linked.fits(Tn.Turns.linked(Con{t, Nil{}})) == True{} : Bool}) -> Tn.Right(Con{t, Nil{}}):
  (f, (e, (Unit{}, Unit{})))

# the first turn of a program from nothing, whatever the host had
def first.has(+rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +ps: Se.Pieces(), f: Tu.Fair(Ob.Obj, es, Nil{}), e: {Lk.Linked.fits(Tn.Turns.linked(Con{Se.First(rt, es), Nil{}})) == True{} : Bool}, +p: Se.Bytes(), eb: {Lk.Linked.bytes(Tn.Turns.linked(Con{Se.First(rt, es), Nil{}})) == p : Se.Bytes()}) ->
  {Sp.Host.join(Sp.Host.patches(En.Step.whole(Lk.Linked.step(Lk.Linked.empty(), rt, es)), ps)) == p : Se.Bytes()}:
  %Equal.sym(List<&2, Lk.Patch>, En.Step.whole(Lk.Linked.step(Lk.Linked.empty(), rt, es)), Tn.Turn.patches(Se.First(rt, es), Nil{}), Se.whole.first(rt, es)) : {Sp.Host.join(Sp.Host.patches(_, ps)) == p : Se.Bytes()}
  %Equal.sym(Se.Pieces(), ps, Tn.Turns.pieces(Nil{}, ps), pieces.nil(ps)) : {Sp.Host.join(Sp.Host.patches(Tn.Turn.patches(Se.First(rt, es), Nil{}), _)) == p : Se.Bytes()}
  host.has(Se.First(rt, es), Nil{}, Nil{}, ps, right.one(Se.First(rt, es), f, e), Unit{}, p, eb)

# FACT: a program that ends at once is one too
def status.step(+rt: Ob.Obj, +s: Nt.Wd) -> {Bui.Status.step(rt, s) == Lk.Linked.step(Lk.Linked.empty(), Bui.Status.runtime(rt, s), Nil{}) : Lk.Step}:
  {==}

def status.linked(+rt: Ob.Obj, +s: Nt.Wd) -> {Bui.Status.linked(rt, s) == Lk.Step.linked(Bui.Status.step(rt, s)) : Lk.Linked}:
  {==}

def status.module(+rt: Ob.Obj, +s: Nt.Wd) -> {Bui.Status.module(rt, s) == Lk.Linked.bytes(Bui.Status.linked(rt, s)) : List<&2, Word(8n)>}:
  K.heads.eq(Word(8n), Bui.Status.module(rt, s), Lk.Linked.bytes(Bui.Status.linked(rt, s)), {==})

# The plain program
# -----------------

# rt: the runtime of the engine; r0: it with the start of the plain program, whose edits
# are es
def Bares(+rt: Ob.Obj, +ds: List<&2, Bk.Def>, +es: List<&2, Be.Edit<Ob.Obj>>) -> Data:
  K.P2(Tu.Fair(Ob.Obj, es, Nil{}), {G.Reg.edits(Ob.Obj, es, Nil{}) == La.Fresh.homes(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, rt, 0n, ds) : G.Reg(Ob.Obj)})

# the module of the plain program is that of a fresh compile
def bare.module(+rt: Ob.Obj, +ds: List<&2, Bk.Def>, +es: List<&2, Be.Edit<Ob.Obj>>, b: Bares(rt, ds, es)) -> {Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), 0n, ds)) == Lk.Linked.module(Tn.Turns.linked(Con{Se.First(La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, 0n, ds), es), Nil{}})) : Se.Mod()}:
  (f, e) = b
  Equal.trans(Se.Mod(), Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), 0n, ds)), Lk.Linked.module(Nb.Parts.linked(La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, 0n, ds), La.Fresh.homes(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, rt, 0n, ds))), Lk.Linked.module(Tn.Turns.linked(Con{Se.First(La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, 0n, ds), es), Nil{}})), Se.fresh.module(rt, 0n, ds),
    (%e : {Lk.Linked.module(Nb.Parts.linked(La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, 0n, ds), _)) == Lk.Linked.module(Tn.Turns.linked(Con{Se.First(La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, 0n, ds), es), Nil{}})) : Se.Mod()};
     Equal.sym(Se.Mod(), Lk.Linked.module(Tn.Turns.linked(Con{Se.First(La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, 0n, ds), es), Nil{}})), Lk.Linked.module(Nb.Parts.linked(La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, 0n, ds), G.Reg.edits(Ob.Obj, es, Nil{}))), Se.first.module(La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, 0n, ds), es, f))))

# s: the step to the plain program
def bare.linked(+s: Lk.Step, +rt: Ob.Obj, +ds: List<&2, Bk.Def>, +es: List<&2, Be.Edit<Ob.Obj>>, e: {s == Lk.Linked.step(Lk.Linked.empty(), La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, 0n, ds), es) : Lk.Step}) -> {Lk.Step.linked(s) == Tn.Turns.linked(Con{Se.First(La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, 0n, ds), es), Nil{}}) : Lk.Linked}:
  %Equal.sym(Lk.Step, s, Lk.Linked.step(Lk.Linked.empty(), La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, 0n, ds), es), e) : {Lk.Step.linked(_) == Tn.Turns.linked(Con{Se.First(La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, 0n, ds), es), Nil{}}) : Lk.Linked}
  Equal.sym(Lk.Linked, Tn.Turns.linked(Con{Se.First(La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, 0n, ds), es), Nil{}}), Lk.Step.linked(Lk.Linked.step(Lk.Linked.empty(), La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, 0n, ds), es)), Se.first.linked(La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, 0n, ds), es))

def bare.fits(+s: Lk.Step, +rt: Ob.Obj, +ds: List<&2, Bk.Def>, +es: List<&2, Be.Edit<Ob.Obj>>, +b: Bool, e: {s == Lk.Linked.step(Lk.Linked.empty(), La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, 0n, ds), es) : Lk.Step}, eb: {Lk.Linked.fits(Lk.Step.linked(s)) == b : Bool}) -> {Lk.Linked.fits(Tn.Turns.linked(Con{Se.First(La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, 0n, ds), es), Nil{}})) == b : Bool}:
  %bare.linked(s, rt, ds, es, e) : {Lk.Linked.fits(_) == b : Bool}
  eb

# what the host has when the plain program fits
def bare.some(+s: Lk.Step, +rt: Ob.Obj, +f: Nat, +ds: List<&2, Bk.Def>, +es: List<&2, Be.Edit<Ob.Obj>>, +ps: Se.Pieces(), +e: {s == Lk.Linked.step(Lk.Linked.empty(), La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, 0n, ds), es) : Lk.Step}, +bs: Bares(rt, ds, es), eb: {Lk.Linked.fits(Lk.Step.linked(s)) == True{} : Bool}, no: {Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), f, ds)) == None{} : Se.Mod()}) ->
  {Sp.Host.join(Sp.Host.patches(En.Step.whole(s), ps)) == Bui.Book.build(rt, f, ds) : Se.Bytes()}:
  +fits = {bare.fits(s, rt, ds, es, True{}, e, eb) : {Lk.Linked.fits(Tn.Turns.linked(Con{Se.First(La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, 0n, ds), es), Nil{}})) == True{} : Bool}}
  %Equal.sym(Lk.Step, s, Lk.Linked.step(Lk.Linked.empty(), La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, 0n, ds), es), e) : {Sp.Host.join(Sp.Host.patches(En.Step.whole(_), ps)) == Bui.Book.build(rt, f, ds) : Se.Bytes()}
  first.has(La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, 0n, ds), es, ps, K.p2.fst(Tu.Fair(Ob.Obj, es, Nil{}), {G.Reg.edits(Ob.Obj, es, Nil{}) == La.Fresh.homes(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, rt, 0n, ds) : G.Reg(Ob.Obj)}, bs), fits, Bui.Book.build(rt, f, ds), Equal.trans(Se.Bytes(), Lk.Linked.bytes(Tn.Turns.linked(Con{Se.First(La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, 0n, ds), es), Nil{}})), Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), 0n, ds)), v => Bui.Status.module(rt, Nt.Status.memory())), Bui.Book.build(rt, f, ds),
      Se.first.some(rt, Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), 0n, ds)), Lk.Linked.bytes(Tn.Turns.linked(Con{Se.First(La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, 0n, ds), es), Nil{}})), Equal.trans(Se.Mod(), Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), 0n, ds)), Lk.Linked.module(Tn.Turns.linked(Con{Se.First(La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, 0n, ds), es), Nil{}})), Some{Lk.Linked.bytes(Tn.Turns.linked(Con{Se.First(La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, 0n, ds), es), Nil{}}))}, bare.module(rt, ds, es, bs), Se.module.some(Tn.Turns.linked(Con{Se.First(La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, 0n, ds), es), Nil{}}), fits))),
      Se.build.none(rt, f, ds, no)))

# the program that ends at once, as a first turn
def ends.linked(+rt: Ob.Obj, +s: Nt.Wd) -> {Bui.Status.linked(rt, s) == Tn.Turns.linked(Con{Se.First(Bui.Status.runtime(rt, s), Nil{}), Nil{}}) : Lk.Linked}:
  %Equal.sym(Lk.Linked, Tn.Turns.linked(Con{Se.First(Bui.Status.runtime(rt, s), Nil{}), Nil{}}), Lk.Step.linked(Lk.Linked.step(Lk.Linked.empty(), Bui.Status.runtime(rt, s), Nil{})), Se.first.linked(Bui.Status.runtime(rt, s), Nil{})) : {Bui.Status.linked(rt, s) == _ : Lk.Linked}
  %status.step(rt, s) : {Bui.Status.linked(rt, s) == Lk.Step.linked(_) : Lk.Linked}
  status.linked(rt, s)

# what it has when not even that one fits. rt: the runtime of the engine
def bare.none(+s: Lk.Step, +rt: Ob.Obj, +f: Nat, +ds: List<&2, Bk.Def>, +es: List<&2, Be.Edit<Ob.Obj>>, +ps: Se.Pieces(), +e: {s == Lk.Linked.step(Lk.Linked.empty(), La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, 0n, ds), es) : Lk.Step}, +bs: Bares(rt, ds, es), eb: {Lk.Linked.fits(Lk.Step.linked(s)) == False{} : Bool}, no: {Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), f, ds)) == None{} : Se.Mod()},
  room: {Lk.Linked.fits(Bui.Status.linked(rt, Nt.Status.memory())) == True{} : Bool}) ->
  {Sp.Host.join(Sp.Host.patches(En.Step.whole(Bui.Status.step(rt, Nt.Status.memory())), ps)) == Bui.Book.build(rt, f, ds) : Se.Bytes()}:
  +w = Nt.Status.memory()
  %Equal.sym(Lk.Step, Bui.Status.step(rt, w), Lk.Linked.step(Lk.Linked.empty(), Bui.Status.runtime(rt, w), Nil{}), status.step(rt, w)) : {Sp.Host.join(Sp.Host.patches(En.Step.whole(_), ps)) == Bui.Book.build(rt, f, ds) : Se.Bytes()}
  first.has(Bui.Status.runtime(rt, w), Nil{}, ps, Unit{}, (%ends.linked(rt, w) : {Lk.Linked.fits(_) == True{} : Bool}; room), Bui.Book.build(rt, f, ds), (%ends.linked(rt, w) : {Lk.Linked.bytes(_) == Bui.Book.build(rt, f, ds) : Se.Bytes()};
     %status.module(rt, w) : {_ == Bui.Book.build(rt, f, ds) : Se.Bytes()};
     Equal.trans(Se.Bytes(), Bui.Status.module(rt, w), Bd.Module.first(Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), 0n, ds)), v => Bui.Status.module(rt, Nt.Status.memory())), Bui.Book.build(rt, f, ds),
       Se.first.none(rt, Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), 0n, ds)), Equal.trans(Se.Mod(), Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), 0n, ds)), Lk.Linked.module(Tn.Turns.linked(Con{Se.First(La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, 0n, ds), es), Nil{}})), None{}, bare.module(rt, ds, es, bs), Se.module.none(Tn.Turns.linked(Con{Se.First(La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, 0n, ds), es), Nil{}}), bare.fits(s, rt, ds, es, False{}, e, eb)))),
       Se.build.none(rt, f, ds, no))))

# A compile
# ---------

def Room(+n: Op.Seed<Ob.Obj>) -> Data:
  {Lk.Linked.fits(Bui.Status.linked(Op.Seed.runtime(Ob.Obj, n), Nt.Status.memory())) == True{} : Bool}

# the engine st, whose program was too large, makes the plain one, s. la: the large program
def plain.good(b: Bool, +s: Lk.Step, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +g: Op.Ops(Ob.Obj, Lk.Linked), +la: Co.Last<Ob.Obj, Lk.Linked>, +es: List<&2, Be.Edit<Ob.Obj>>, +ps: Se.Pieces(), +e: {s == Lk.Linked.step(Lk.Linked.empty(), La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, Op.Seed.runtime(Ob.Obj, n), 0n, ds), es) : Lk.Step}, +bs: Bares(Op.Seed.runtime(Ob.Obj, n), ds, es),
  +eb: {Lk.Linked.fits(Lk.Step.linked(s)) == b : Bool}, +no: {Bui.Book.module(Op.Seed.runtime(Ob.Obj, n), Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds)) == None{} : Se.Mod()}, +room: Room(n), +ek: {Op.book(Ob.Obj, Lk.Linked, g) == Op.book(Ob.Obj, Lk.Linked, h) : List<&2, Bk.Def>},
  +er: {En.Engine.runtime(En.Engine.with(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), la)) == Op.Seed.runtime(Ob.Obj, n) : Ob.Obj}) -> Good(Se.Plain(b, s, En.Engine.with(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), la)), n, h, ds, ps):
  match b:
    case True{}:
      (bare.some(s, Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds, es, ps, e, bs, eb, no), plain.goes(En.Step.whole(s), n, h, g, la, ps, ek))
    case False{}:
      ((%Equal.sym(Ob.Obj, En.Engine.runtime(En.Engine.with(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), la)), Op.Seed.runtime(Ob.Obj, n), er) : {Sp.Host.join(Sp.Host.patches(En.Step.whole(Bui.Status.step(_, Nt.Status.memory())), ps)) == Bui.Book.build(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds) : Se.Bytes()};
        bare.none(s, Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds, es, ps, e, bs, eb, no, room)),
       plain.goes(En.Step.whole(Bui.Status.step(En.Engine.runtime(En.Engine.with(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), la)), Nt.Status.memory())), n, h, g, la, ps, ek))

def with.run(+n: Op.Seed<Ob.Obj>, +g: Op.Ops(Ob.Obj, Lk.Linked), +la: Co.Last<Ob.Obj, Lk.Linked>) -> {En.Engine.runtime(En.Engine.with(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), la)) == Op.Seed.runtime(Ob.Obj, n) : Ob.Obj}:
  Equal.trans(Ob.Obj, En.Engine.runtime(En.Engine.with(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), la)), En.Engine.runtime(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n)), Op.Seed.runtime(Ob.Obj, n), Se.with.runtime(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), la), Fr.runtime.ok(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n))

def bare.of(+st: En.Engine, -s: Lk.Step, e: {Bui.Book.step(En.Engine.runtime(st), En.Engine.defs(st), Bd.Known.plain(En.Engine.known(st))) == s : Lk.Step}) -> {Se.Bare(st) == s : Lk.Step}:
  e

def right.more(+t: Tn.Turn(Ob.Obj, Ob.Obj), +us: Tn.Turns(Ob.Obj, Ob.Obj), f: Tu.Fair(Ob.Obj, Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, us)), e: {Lk.Linked.fits(Tn.Turns.linked(Con{t, us})) == True{} : Bool}, c: Tn.Chosen(t, us), r: Tn.Right(us)) -> Tn.Right(Con{t, us}):
  (f, (e, (c, r)))

def end.true(+qs: List<&2, Lk.Patch>, +st: En.Engine) -> {En.Compiled{qs, En.Engine.linked(st, False{}), True{}} == En.Compiled.end(Co.Compiled{qs, st, True{}}) : En.Compiled}:
  {==}

def end.false(+qs: List<&2, Lk.Patch>, +st: En.Engine) -> {Se.Plain(Lk.Linked.fits(Lk.Step.linked(Se.Bare(st))), Se.Bare(st), st) == En.Compiled.end(Co.Compiled{qs, st, False{}}) : En.Compiled}:
  {==}

def same.book(-ds: List<&2, Bk.Def>, -g: Op.Ops(Ob.Obj, Lk.Linked), -h: Op.Ops(Ob.Obj, Lk.Linked), e: {Op.book(Ob.Obj, Lk.Linked, g) == Op.book(Ob.Obj, Lk.Linked, h) : List<&2, Bk.Def>}, s: Op.Same(Ob.Obj, Lk.Linked, ds, h)) -> Op.Same(Ob.Obj, Lk.Linked, ds, g):
  %Equal.sym(List<&2, Bk.Def>, Op.book(Ob.Obj, Lk.Linked, g), Op.book(Ob.Obj, Lk.Linked, h), e) : Sp.Books.same(ds, _)
  s

# the program of the turn t fits
def turned.true(+n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +ts: Tn.Turns(Ob.Obj, Ob.Obj), +bs: Se.Pieces(), +g: Op.Ops(Ob.Obj, Lk.Linked), +la: Co.Last<Ob.Obj, Lk.Linked>, +t: Tn.Turn(Ob.Obj, Ob.Obj), +us: Tn.Turns(Ob.Obj, Ob.Obj), +ek: {Op.book(Ob.Obj, Lk.Linked, g) == Op.book(Ob.Obj, Lk.Linked, h) : List<&2, Bk.Def>}, +a: La.After(Ob.Obj, Ob.Obj, us, ts),
  +fits: {Lk.Linked.fits(Tn.Turns.linked(Con{t, us})) == True{} : Bool}, +fr: Tu.Fair(Ob.Obj, Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, us)), +ch: Tn.Chosen(t, us), +r: Tn.Right(us),
  +er: {Tn.Turn.runtime(Ob.Obj, Ob.Obj, t) == La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds) : Ob.Obj}, +eh: {Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, us}) == La.Fresh.homes(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds) : G.Reg(Ob.Obj)}, kept: La.Kept(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, ~En.Link.step, n, Last(False{}, la, g), Con{t, us})) ->
  Good(En.Compiled{Tn.Turn.patches(t, us), En.Engine.linked(En.Engine.with(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), la), False{}), True{}}, n, h, ds, Tn.Turns.pieces(ts, bs)):
  +rt = Op.Seed.runtime(Ob.Obj, n)
  +f = Op.Seed.fuel(Ob.Obj, n)
  +l = Tn.Turns.linked(Con{t, us})
  (host.has(t, us, ts, bs, right.more(t, us, fr, fits, ch, r), a, Bui.Book.build(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds), Se.build.some(rt, f, ds, Lk.Linked.bytes(l), Equal.trans(Se.Mod(), Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), f, ds)), Lk.Linked.module(l), Some{Lk.Linked.bytes(l)}, turn.module(t, us, rt, f, ds, r, fr, er, eh), Se.module.some(l, fits)))),
   (Last(False{}, la, g), (Con{t, us}, (Before(us, ts, bs), ({==}, (ek, (pieces.after(t, us, ts, bs, a), kept)))))))

# it does not
def turned.false(+n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +ts: Tn.Turns(Ob.Obj, Ob.Obj), +bs: Se.Pieces(), +g: Op.Ops(Ob.Obj, Lk.Linked), +la: Co.Last<Ob.Obj, Lk.Linked>, +t: Tn.Turn(Ob.Obj, Ob.Obj), +us: Tn.Turns(Ob.Obj, Ob.Obj), +ek: {Op.book(Ob.Obj, Lk.Linked, g) == Op.book(Ob.Obj, Lk.Linked, h) : List<&2, Bk.Def>},
  +fits: {Lk.Linked.fits(Tn.Turns.linked(Con{t, us})) == False{} : Bool}, +fr: Tu.Fair(Ob.Obj, Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, us)), +r: Tn.Right(us),
  +er: {Tn.Turn.runtime(Ob.Obj, Ob.Obj, t) == La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds) : Ob.Obj}, +eh: {Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, us}) == La.Fresh.homes(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds) : G.Reg(Ob.Obj)}, +room: Room(n),
  pl: Sigma<&2, &2, List<&2, Be.Edit<Ob.Obj>>, es => Li.Plain(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), n, ds, es)>) ->
  Good(Se.Plain(Lk.Linked.fits(Lk.Step.linked(Se.Bare(En.Engine.with(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), la)))), Se.Bare(En.Engine.with(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), la)), En.Engine.with(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), la)), n, h, ds, Tn.Turns.pieces(ts, bs)):
  (+es, p) = pl
  (p1, p2) = p
  +rt = Op.Seed.runtime(Ob.Obj, n)
  +f = Op.Seed.fuel(Ob.Obj, n)
  +l = Tn.Turns.linked(Con{t, us})
  +s = Se.Bare(En.Engine.with(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), la))
  plain.good(Lk.Linked.fits(Lk.Step.linked(s)), s, n, h, ds, g, la, es, Tn.Turns.pieces(ts, bs), Equal.trans(Lk.Step, s, Se.Bare(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n)), Lk.Linked.step(Lk.Linked.empty(), La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, Op.Seed.runtime(Ob.Obj, n), 0n, ds), es), Equal.sym(Lk.Step, Se.Bare(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n)), s, Se.bare.with(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), la)), bare.of(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), Lk.Linked.step(Lk.Linked.empty(), La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, Op.Seed.runtime(Ob.Obj, n), 0n, ds), es), p1)), p2, {==}, Equal.trans(Se.Mod(), Bui.Book.module(rt, Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), f, ds)), Lk.Linked.module(l), None{}, turn.module(t, us, rt, f, ds, r, fr, er, eh), Se.module.none(l, fits)), room, ek, with.run(n, g, la))

def end.if(ok: Bool, +qs: List<&2, Lk.Patch>, +st: En.Engine, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +ts: Tn.Turns(Ob.Obj, Ob.Obj), +bs: Se.Pieces(), +g: Op.Ops(Ob.Obj, Lk.Linked), +la: Co.Last<Ob.Obj, Lk.Linked>, +t: Tn.Turn(Ob.Obj, Ob.Obj), +us: Tn.Turns(Ob.Obj, Ob.Obj), +e1: {st == En.Engine.with(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), la) : En.Engine}, +ek: {Op.book(Ob.Obj, Lk.Linked, g) == Op.book(Ob.Obj, Lk.Linked, h) : List<&2, Bk.Def>}, +a: La.After(Ob.Obj, Ob.Obj, us, ts),
  +eq: {qs == Tn.Turn.patches(t, us) : List<&2, Lk.Patch>}, +eo: {ok == Lk.Linked.fits(Tn.Turns.linked(Con{t, us})) : Bool}, +fr: Tu.Fair(Ob.Obj, Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, us)), +ch: Tn.Chosen(t, us), +r: Tn.Right(us),
  +er: {Tn.Turn.runtime(Ob.Obj, Ob.Obj, t) == La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds) : Ob.Obj}, +eh: {Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, us}) == La.Fresh.homes(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds) : G.Reg(Ob.Obj)}, kept: La.Unless(Bool.not(ok), La.Kept(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, ~En.Link.step, n, Last(False{}, la, g), Con{t, us})),
  +room: Room(n), same: Op.Same(Ob.Obj, Lk.Linked, ds, h)) -> Good(En.Compiled.end(Co.Compiled{qs, st, ok}), n, h, ds, Tn.Turns.pieces(ts, bs)):
  match ok:
    case True{}:
      %end.true(qs, st) : Good(_, n, h, ds, Tn.Turns.pieces(ts, bs))
      %Equal.sym(List<&2, Lk.Patch>, qs, Tn.Turn.patches(t, us), eq) : Good(En.Compiled{_, En.Engine.linked(st, False{}), True{}}, n, h, ds, Tn.Turns.pieces(ts, bs))
      %Equal.sym(En.Engine, st, En.Engine.with(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), la), e1) : Good(En.Compiled{Tn.Turn.patches(t, us), En.Engine.linked(_, False{}), True{}}, n, h, ds, Tn.Turns.pieces(ts, bs))
      turned.true(n, h, ds, ts, bs, g, la, t, us, ek, a, Equal.sym(Bool, True{}, Lk.Linked.fits(Tn.Turns.linked(Con{t, us})), eo), fr, ch, r, er, eh, kept)
    case False{}:
      %end.false(qs, st) : Good(_, n, h, ds, Tn.Turns.pieces(ts, bs))
      %Equal.sym(En.Engine, st, En.Engine.with(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), la), e1) : Good(Se.Plain(Lk.Linked.fits(Lk.Step.linked(Se.Bare(_))), Se.Bare(_), _), n, h, ds, Tn.Turns.pieces(ts, bs))
      turned.false(n, h, ds, ts, bs, g, la, t, us, ek, Equal.sym(Bool, False{}, Lk.Linked.fits(Tn.Turns.linked(Con{t, us})), eo), fr, r, er, eh, room, Li.the_plain_program(n, g, ds, same.book(ds, g, h, ek, same)))

def end.good(c: La.Tried(Ob.Obj, Ob.Obj, Lk.Linked, Lk.Patch), +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +ts: Tn.Turns(Ob.Obj, Ob.Obj), +bs: Se.Pieces(), +room: Room(n), +same: Op.Same(Ob.Obj, Lk.Linked, ds, h), e: Lt.Ends(c, n, h, ds, ts)) -> Good(En.Compiled.end(c), n, h, ds, Tn.Turns.pieces(ts, bs)):
  match c:
    case Co.Compiled{+qs, +st, +ok}:
      (+g, x1) = e
      (+la, x2) = x1
      (+t, x3) = x2
      (+us, x4) = x3
      (+e1, y1) = x4
      (+ek, y2) = y1
      (+a, y3) = y2
      (+eq, y4) = y3
      (+eo, y5) = y4
      (+fr, y6) = y5
      (+ch, y7) = y6
      (+r, y8) = y7
      (+er, y9) = y8
      (+eh, z0) = y9
      (_, kept) = z0
      end.if(ok, qs, st, n, h, ds, ts, bs, g, la, t, us, e1, ek, a, eq, eo, fr, ch, r, er, eh, kept, room, same)

def compile.is(+st: En.Engine) -> {En.Compiled.end(En.Engine.try(st)) == En.Engine.compile(st) : En.Compiled}:
  {==}

# FACT: after a compile the host has the module of a fresh compile of ds, and its pieces are
# those of the turns of the engine again
def compile.good(+n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +ts: Tn.Turns(Ob.Obj, Ob.Obj), +bs: Se.Pieces(), +room: Room(n), +same: Op.Same(Ob.Obj, Lk.Linked, ds, h), +kept: La.Kept(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, ~En.Link.step, n, h, ts)) -> Good(En.Engine.compile(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)), n, h, ds, Tn.Turns.pieces(ts, bs)):
  %compile.is(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)) : Good(_, n, h, ds, Tn.Turns.pieces(ts, bs))
  end.good(En.Engine.try(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)), n, h, ds, ts, bs, room, same, Lt.compile.turn(n, h, ds, same, ts, kept))
