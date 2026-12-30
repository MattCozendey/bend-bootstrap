# The compile server: what its engine knows of a side
# ===================================================
#
# After a compile the engine has the objects of the whole program, and each one is that of a
# fresh compile, with its log. So it knows a log, or the program has no such side (tells).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Naive/impl.bend as Nv
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Drive/impl.bend as Dr
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/Wasm/Link/proofs/num_reg.bend as G
import ../../../Targets/Wasm/Link/proofs/num_edit.bend as E
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Shared/proofs/kit.bend as K
import ../../../Incremental/Engine/impl.bend as En
import ../../../Incremental/Engine/core.bend as Co
import ../../../Incremental/Engine/proofs/ops.bend as Op
import ../../../Incremental/Engine/proofs/turns.bend as Tn
import ../../../Incremental/Engine/proofs/laws.bend as La
import ../../../Incremental/Engine/proofs/session.bend as Se
import ../../../Incremental/Engine/proofs/tab_history.bend as Hi
import ../../../Incremental/Engine/proofs/tab_objects.bend as Oj
import ../../../Incremental/Engine/proofs/tab_laws.bend as Tl
import ../../../Incremental/Engine/proofs/again.bend as Ag
import ../../../Incremental/Engine/proofs/prog_one.bend as Po
import ../../../Incremental/Engine/proofs/prog_held.bend as Ph
import ../../../Incremental/Engine/proofs/law_compile.bend as Lc
import ../impl.bend as Sv
import ../core.bend as Sc
import ../spec.bend as Sp
import ../../../Targets/Wasm/Build/impl.bend as Bui
import ../../../Targets/shared/walk.bend as Wk
import ../../../Targets/Wasm/Build/spec.bend as BuiSpec
import ../../../Targets/Wasm/Build/proof.bend as BuiProof

# A compile leaves no changes
# ---------------------------

def Compiled.engine(c: En.Compiled) -> En.Engine:
  match c:
    case En.Compiled{_, st, _}:
      st

def Calm(st: En.Engine) -> Data:
  {En.Last.changes(En.Engine.last(st)) == En.Picked.empty() : Co.Picked}

# A pair, so that Bend compares the engines as they are written, and does not evaluate them
def Quiet(c: En.Compiled) -> Data:
  match c:
    case En.Compiled{_, st, _}:
      K.P2(Unit, Calm(st))

def with.last(st: En.Engine, -la: Co.Last<Ob.Obj, Lk.Linked>) -> {En.Engine.last(En.Engine.with(st, la)) == la : Co.Last<Ob.Obj, Lk.Linked>}:
  match st:
    case En.Engine{_, _, _, _, _, _, _, _, _}:
      {==}

def with.calm(+st: En.Engine, +la: Co.Last<Ob.Obj, Lk.Linked>, e: {En.Last.changes(la) == En.Picked.empty() : Co.Picked}) -> Calm(En.Engine.with(st, la)):
  %Equal.sym(Co.Last<Ob.Obj, Lk.Linked>, En.Engine.last(En.Engine.with(st, la)), la, with.last(st, la)) : {En.Last.changes(_) == En.Picked.empty() : Co.Picked}
  e

def walked.quiet(w: Wk.Walk<En.Engine, Ob.Obj>, +rt: Ob.Obj, +ss: List<&2, Nt.Home>) -> Quiet(En.Compiled.walked(w, rt, ss)):
  match w:
    case Wk.Walk{_, +hs, +k, +ts, +st}:
      (Unit{}, with.calm(st, Co.Last{Lk.Step.linked(Lk.Linked.step(Lk.Linked.empty(), rt, Bui.Edits.new(ts, hs, Nil{}))), hs, k, ss, En.Edits.odd(Bui.Edits.new(ts, hs, Nil{}), Nil{}), En.Picked.empty()}, {==}))

def fresh.quiet(+st: En.Engine, +rt: Ob.Obj, +ss: List<&2, Nt.Home>) -> Quiet(En.Compiled.fresh(st, rt, ss)):
  walked.quiet(Wk.Program.walk(~En.Engine, ~Ob.Obj, ~Bui.Obj.homes, ~En.Engine.get, En.Engine.defs(st), ss, st), rt, ss)

def if.quiet(fine: Bool, +ts: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +k: Nat, +st: En.Engine, +la: Co.Last<Ob.Obj, Lk.Linked>, +rt: Ob.Obj, +ss: List<&2, Nt.Home>) -> Quiet(En.Compiled.if(fine, ts, hs, k, st, la, rt, ss)):
  match fine:
    case True{}:
      +es = En.Edits.of(ts, En.Last.homes(la), hs, En.Last.changes(la), Nil{})
      (Unit{}, with.calm(st, Co.Last{Lk.Step.linked(Lk.Linked.step(En.Last.linked(la), rt, es)), hs, k, ss, En.Edits.odd(es, En.Last.odd(la)), En.Picked.empty()}, {==}))
    case False{}:
      fresh.quiet(st, rt, ss)

def reach.quiet(r: Wk.Walk<En.Engine, Ob.Obj>, +la: Co.Last<Ob.Obj, Lk.Linked>, +rt: Ob.Obj, +ss: List<&2, Nt.Home>) -> Quiet(En.Compiled.reach(r, la, rt, ss)):
  match r:
    case Wk.Walk{_, +ns, +k, +ts, +st}:
      +us = Lk.Homes.once(En.Names.homes(En.Picked.names(En.Last.changes(la)), ts), Hm.Homes.none(Unit))
      +hs = En.Homes.renew(us, ns, st, En.Last.homes(la))
      if.quiet(En.Homes.are_program(us, hs, En.Last.homes(la), En.Last.start(la), ss, st), us, hs, k, st, la, rt, ss)

def start.quiet(k: Nat, +st: En.Engine, +rt: Ob.Obj, +ss: List<&2, Nt.Home>) -> Quiet(En.Compiled.start(k, st, rt, ss)):
  match k:
    case 0n:
      fresh.quiet(st, rt, ss)
    case 1n+_:
      reach.quiet(En.Engine.reach(st, ss), En.Engine.last(st), rt, ss)

# FACT: a compile ends with a program without changes
def try.quiet(+st: En.Engine) -> Quiet(En.Engine.try(st)):
  +rt = Lk.Runtime.with(En.Engine.runtime(st), Bd.Start.funs(En.Engine.known(st)))
  start.quiet(En.Last.rank(En.Engine.last(st)), st, rt, Ob.Obj.homes(rt, Nil{}))

# What the engine keeps of a compile
# ----------------------------------

# fits: whether the program of the book ds is not too large with the optimizer
def Keeps(fits: Bool, +st: En.Engine, +n: Op.Seed, +ds: Sp.Book()) -> Data:
  match fits:
    case True{}:
      K.P2({En.Engine.is_plain(st) == False{} : Bool}, K.P2({En.Last.changes(En.Engine.last(st)) == En.Picked.empty() : Co.Picked}, La.Stay(La.Fresh.homes(Op.Seed.runtime(n), Op.Seed.fuel(n), ds), En.Engine.last(st), st)))
    case False{}:
      {En.Engine.is_plain(st) == True{} : Bool}

# the engine st has made the program of the book ds, and nothing changed since then
def Has(+st: En.Engine, +n: Op.Seed, +ds: Sp.Book()) -> Data:
  Sigma<&2, &2, Op.Ops(), g => K.P2({st == Op.run(g, n) : En.Engine}, K.P2(Op.Same(ds, g), Keeps(Maybe.is_some(&2, Sp.Bytes(), Bui.Book.module(Op.Seed.runtime(n), Bd.Defs.of(ds), Op.Fresh(Op.Seed.fuel(n), ds))), st, n, ds)))>

def fits.some(+n: Op.Seed, +ds: Sp.Book(), +l: Lk.Linked, e: {Bui.Book.module(Op.Seed.runtime(n), Bd.Defs.of(ds), Op.Fresh(Op.Seed.fuel(n), ds)) == Lk.Linked.module(l) : Se.Mod()}, f: {Lk.Linked.fits(l) == True{} : Bool}) -> {Maybe.is_some(&2, Sp.Bytes(), Bui.Book.module(Op.Seed.runtime(n), Bd.Defs.of(ds), Op.Fresh(Op.Seed.fuel(n), ds))) == True{} : Bool}:
  %Equal.sym(Se.Mod(), Bui.Book.module(Op.Seed.runtime(n), Bd.Defs.of(ds), Op.Fresh(Op.Seed.fuel(n), ds)), Some{Lk.Linked.bytes(l)}, Equal.trans(Se.Mod(), Bui.Book.module(Op.Seed.runtime(n), Bd.Defs.of(ds), Op.Fresh(Op.Seed.fuel(n), ds)), Lk.Linked.module(l), Some{Lk.Linked.bytes(l)}, e, Se.module.some(l, f))) :
    {Maybe.is_some(&2, Sp.Bytes(), _) == True{} : Bool}
  {==}

def fits.none(+n: Op.Seed, +ds: Sp.Book(), +l: Lk.Linked, e: {Bui.Book.module(Op.Seed.runtime(n), Bd.Defs.of(ds), Op.Fresh(Op.Seed.fuel(n), ds)) == Lk.Linked.module(l) : Se.Mod()}, f: {Lk.Linked.fits(l) == False{} : Bool}) -> {Maybe.is_some(&2, Sp.Bytes(), Bui.Book.module(Op.Seed.runtime(n), Bd.Defs.of(ds), Op.Fresh(Op.Seed.fuel(n), ds))) == False{} : Bool}:
  %Equal.sym(Se.Mod(), Bui.Book.module(Op.Seed.runtime(n), Bd.Defs.of(ds), Op.Fresh(Op.Seed.fuel(n), ds)), None{}, Equal.trans(Se.Mod(), Bui.Book.module(Op.Seed.runtime(n), Bd.Defs.of(ds), Op.Fresh(Op.Seed.fuel(n), ds)), Lk.Linked.module(l), None{}, e, Se.module.none(l, f))) :
    {Maybe.is_some(&2, Sp.Bytes(), _) == False{} : Bool}
  {==}

def linked.plain(st: En.Engine, -pl: Bool) -> {En.Engine.is_plain(En.Engine.linked(st, pl)) == pl : Bool}:
  match st:
    case En.Engine{_, _, _, _, _, _, Co.Notes{_, _, _, _}, _, _}:
      {==}

def plain.engine(b: Bool, +s: Lk.Step, +st: En.Engine) -> {Compiled.engine(En.Compiled.plain(b, s, st)) == En.Engine.linked(En.Engine.with(st, En.Last.none()), True{}) : En.Engine}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# the engine after the last operation, with its two names
def run.last(+b: Bool, +la: Co.Last<Ob.Obj, Lk.Linked>, +g: Op.Ops(), +n: Op.Seed) -> {En.Engine.linked(En.Engine.with(Op.run(g, n), la), b) == Op.run(Lc.Last(b, la, g), n) : En.Engine}:
  {==}

# what Keeps says when the program fits, for a variable engine
def true.keeps(+st: En.Engine, +n: Op.Seed, +ds: Sp.Book(), a: {En.Engine.is_plain(st) == False{} : Bool}, r: K.P2({En.Last.changes(En.Engine.last(st)) == En.Picked.empty() : Co.Picked}, La.Stay(La.Fresh.homes(Op.Seed.runtime(n), Op.Seed.fuel(n), ds), En.Engine.last(st), st))) -> Keeps(True{}, st, n, ds):
  (a, r)

# a program with the optimizer: la, after the operations g
def true.has(+n: Op.Seed, +ds: Sp.Book(), +g: Op.Ops(), +la: Co.Last<Ob.Obj, Lk.Linked>, +t: Tn.Turn, +us: Tn.Turns(), same: Op.Same(ds, g), +fit: {Maybe.is_some(&2, Sp.Bytes(), Bui.Book.module(Op.Seed.runtime(n), Bd.Defs.of(ds), Op.Fresh(Op.Seed.fuel(n), ds))) == True{} : Bool}, eh: {Tn.Turns.homes(Con{t, us}) == La.Fresh.homes(Op.Seed.runtime(n), Op.Seed.fuel(n), ds) : G.Reg()},
  +q: {En.Last.changes(la) == En.Picked.empty() : Co.Picked}, kept: La.Kept(n, Lc.Last(False{}, la, g), Con{t, us})) -> Has(Op.run(Lc.Last(False{}, la, g), n), n, ds):
  +st = Op.run(Lc.Last(False{}, la, g), n)
  (Lc.Last(False{}, la, g), ({==}, (same,
    (%Equal.sym(Bool, Maybe.is_some(&2, Sp.Bytes(), Bui.Book.module(Op.Seed.runtime(n), Bd.Defs.of(ds), Op.Fresh(Op.Seed.fuel(n), ds))), True{}, fit) : Keeps(_, st, n, ds);
     true.keeps(st, n, ds, (%run.last(False{}, la, g, n) : {En.Engine.is_plain(_) == False{} : Bool}; linked.plain(En.Engine.with(Op.run(g, n), la), False{})),
      ((%run.last(False{}, la, g, n) : {En.Last.changes(En.Engine.last(_)) == En.Picked.empty() : Co.Picked};
        %Equal.sym(Co.Last<Ob.Obj, Lk.Linked>, En.Engine.last(En.Engine.linked(En.Engine.with(Op.run(g, n), la), False{})), la, Se.with.last(Op.run(g, n), la, False{})) : {En.Last.changes(_) == En.Picked.empty() : Co.Picked}; q),
       (%eh : La.Stay(_, En.Engine.last(st), st); Ph.kept.stay(t, us, En.Engine.last(st), st, kept))))))))

# the plain program, or one that ends at once
def false.has(+n: Op.Seed, +ds: Sp.Book(), +g: Op.Ops(), same: Op.Same(ds, g), +fit: {Maybe.is_some(&2, Sp.Bytes(), Bui.Book.module(Op.Seed.runtime(n), Bd.Defs.of(ds), Op.Fresh(Op.Seed.fuel(n), ds))) == False{} : Bool}) -> Has(Op.run(Lc.Last(True{}, En.Last.none(), g), n), n, ds):
  +st = Op.run(Lc.Last(True{}, En.Last.none(), g), n)
  (Lc.Last(True{}, En.Last.none(), g), ({==}, (same,
    (%Equal.sym(Bool, Maybe.is_some(&2, Sp.Bytes(), Bui.Book.module(Op.Seed.runtime(n), Bd.Defs.of(ds), Op.Fresh(Op.Seed.fuel(n), ds))), False{}, fit) : Keeps(_, st, n, ds);
     linked.plain(En.Engine.with(Op.run(g, n), En.Last.none()), True{})))))

def calm.with(+st: En.Engine, +la: Co.Last<Ob.Obj, Lk.Linked>, h: Calm(En.Engine.with(st, la))) -> {En.Last.changes(la) == En.Picked.empty() : Co.Picked}:
  %with.last(st, la) : {En.Last.changes(_) == En.Picked.empty() : Co.Picked}
  h

def engine.of(-qs: List<&2, Lk.Patch>, +st: En.Engine, -ok: Bool) -> {st == Compiled.engine(En.Compiled{qs, st, ok}) : En.Engine}:
  {==}

def when.true(-A: Data, a: La.Unless(Bool.not(True{}), A)) -> A:
  a

def quiet.calm(+qs: List<&2, Lk.Patch>, +st: En.Engine, +ok: Bool, q: Quiet(En.Compiled{qs, st, ok})) -> Calm(st):
  K.p2.snd(Unit, Calm(st), q)

def end.if(ok: Bool, +qs: List<&2, Lk.Patch>, +st: En.Engine, +n: Op.Seed, +ds: Sp.Book(), +g: Op.Ops(), +la: Co.Last<Ob.Obj, Lk.Linked>, +t: Tn.Turn, +us: Tn.Turns(), +e1: {st == En.Engine.with(Op.run(g, n), la) : En.Engine}, same: Op.Same(ds, g),
  eo: {ok == Lk.Linked.fits(Tn.Turns.linked(Con{t, us})) : Bool}, em: {Bui.Book.module(Op.Seed.runtime(n), Bd.Defs.of(ds), Op.Fresh(Op.Seed.fuel(n), ds)) == Lk.Linked.module(Tn.Turns.linked(Con{t, us})) : Se.Mod()},
  eh: {Tn.Turns.homes(Con{t, us}) == La.Fresh.homes(Op.Seed.runtime(n), Op.Seed.fuel(n), ds) : G.Reg()}, kept: La.Unless(Bool.not(ok), La.Kept(n, Lc.Last(False{}, la, g), Con{t, us})), q: Quiet(En.Compiled{qs, st, ok})) ->
  Has(Compiled.engine(En.Compiled.end(En.Compiled{qs, st, ok})), n, ds):
  match ok:
    case True{}:
      %Lc.end.true(qs, st) : Has(Compiled.engine(_), n, ds)
      %engine.of(qs, En.Engine.linked(st, False{}), True{}) : Has(_, n, ds)
      %Equal.sym(En.Engine, st, En.Engine.with(Op.run(g, n), la), e1) : Has(En.Engine.linked(_, False{}), n, ds)
      %Equal.sym(En.Engine, En.Engine.linked(En.Engine.with(Op.run(g, n), la), False{}), Op.run(Lc.Last(False{}, la, g), n), run.last(False{}, la, g, n)) : Has(_, n, ds)
      true.has(n, ds, g, la, t, us, same, fits.some(n, ds, Tn.Turns.linked(Con{t, us}), em, Equal.sym(Bool, True{}, Lk.Linked.fits(Tn.Turns.linked(Con{t, us})), eo)), eh,
        calm.with(Op.run(g, n), la, (%e1 : Calm(_); quiet.calm(qs, st, True{}, q))), when.true(La.Kept(n, Lc.Last(False{}, la, g), Con{t, us}), kept))
    case False{}:
      %Lc.end.false(qs, st) : Has(Compiled.engine(_), n, ds)
      %Equal.sym(En.Engine, Compiled.engine(En.Compiled.plain(Lk.Linked.fits(Lk.Step.linked(Se.Bare(st))), Se.Bare(st), st)), En.Engine.linked(En.Engine.with(st, En.Last.none()), True{}), plain.engine(Lk.Linked.fits(Lk.Step.linked(Se.Bare(st))), Se.Bare(st), st)) : Has(_, n, ds)
      %Equal.sym(En.Engine, st, En.Engine.with(Op.run(g, n), la), e1) : Has(En.Engine.linked(En.Engine.with(_, En.Last.none()), True{}), n, ds)
      %Equal.sym(En.Engine, En.Engine.with(En.Engine.with(Op.run(g, n), la), En.Last.none()), En.Engine.with(Op.run(g, n), En.Last.none()), Se.with.with(Op.run(g, n), la, En.Last.none())) : Has(En.Engine.linked(_, True{}), n, ds)
      %Equal.sym(En.Engine, En.Engine.linked(En.Engine.with(Op.run(g, n), En.Last.none()), True{}), Op.run(Lc.Last(True{}, En.Last.none(), g), n), run.last(True{}, En.Last.none(), g, n)) : Has(_, n, ds)
      false.has(n, ds, g, same, fits.none(n, ds, Tn.Turns.linked(Con{t, us}), em, Equal.sym(Bool, False{}, Lk.Linked.fits(Tn.Turns.linked(Con{t, us})), eo)))

def end.has(c: En.Compiled, +n: Op.Seed, +h: Op.Ops(), +ds: Sp.Book(), +ts: Tn.Turns(), +same: Op.Same(ds, h), e: La.Ends(c, n, h, ds, ts), q: Quiet(c)) -> Has(Compiled.engine(En.Compiled.end(c)), n, ds):
  match c:
    case En.Compiled{+qs, +st, +ok}:
      (+g, x1) = e
      (+la, x2) = x1
      (+t, x3) = x2
      (+us, x4) = x3
      (+e1, y1) = x4
      (+ek, y2) = y1
      (_, y3) = y2
      (_, y4) = y3
      (+eo, y5) = y4
      (+fr, y6) = y5
      (_, y7) = y6
      (+r, y8) = y7
      (+er, y9) = y8
      (+eh, z0) = y9
      (_, kept) = z0
      end.if(ok, qs, st, n, ds, g, la, t, us, e1, Lc.same.book(ds, g, h, ek, same), eo, Lc.turn.module(t, us, Op.Seed.runtime(n), Op.Seed.fuel(n), ds, r, fr, er, eh), eh, kept, q)

# FACT: a compile of the book ds
def compile.has(+n: Op.Seed, +h: Op.Ops(), +ds: Sp.Book(), +ts: Tn.Turns(), +same: Op.Same(ds, h), kept: La.Kept(n, h, ts)) -> Has(Compiled.engine(En.Engine.compile(Op.run(h, n))), n, ds):
  %Lc.compile.is(Op.run(h, n)) : Has(Compiled.engine(_), n, ds)
  end.has(En.Engine.try(Op.run(h, n)), n, h, ds, ts, same, La.a_compile_is_a_turn(n, h, ds, same, ts, kept), try.quiet(Op.run(h, n)))

# Programs
# --------

def got.some(m: G.Obj(), -G: Type, has: {Maybe.is_some(&2, Ob.Obj, m) == True{} : Bool}, f: @+o: Ob.Obj -> {m == Some{o} : G.Obj()} -> G) -> G:
  match m:
    case Some{+o}:
      f(o, {==})
    case None{}:
      K.ff(G, has)

def has.table(w: Wk.Walk<Bd.Book, Ob.Obj>, +h: Nt.Home) -> {Sp.Walk.has(w, h) == Wk.Homes.has(Wk.Seen<Ob.Obj>, h, La.Walk.table(Bd.Book, w)) : Bool}:
  match w:
    case Wk.Walk{_, _, _, _, _}:
      {==}

def Prog.walk(+rt: Ob.Obj, +kn: Bd.Known, +ds: Sp.Book()) -> Wk.Walk<Bd.Book, Ob.Obj>:
  Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, Bd.Defs.of(ds), Ob.Obj.homes(Lk.Runtime.with(rt, Bd.Start.funs(kn)), Nil{}), Bd.Book{Bd.Defs.of(ds), kn})

# one program with two names. kn: a variable, else Bend opens the book in each place
def prog.has(+h: Nt.Home, +rt: Ob.Obj, +kn: Bd.Known, +ds: Sp.Book()) -> {Sp.Program.has(h, rt, kn, ds) == Sp.Walk.has(Prog.walk(rt, kn, ds), h) : Bool}:
  {==}

def prog.walk(+rt: Ob.Obj, +f: Nat, +ds: Sp.Book()) -> {Prog.walk(rt, Op.Fresh(f, ds), ds) == La.Fresh.walk(rt, f, ds) : Wk.Walk<Bd.Book, Ob.Obj>}:
  {==}

def walk.has(+n: Op.Seed, +f: Nat, +ds: Sp.Book(), +h: Nt.Home, has: {Sp.Program.has(h, Op.Seed.runtime(n), Op.Fresh(f, ds), ds) == True{} : Bool}) -> {Wk.Homes.has(Wk.Seen<Ob.Obj>, h, La.Walk.table(Bd.Book, La.Fresh.walk(Op.Seed.runtime(n), f, ds))) == True{} : Bool}:
  %has.table(La.Fresh.walk(Op.Seed.runtime(n), f, ds), h) : {_ == True{} : Bool}
  %prog.walk(Op.Seed.runtime(n), f, ds) : {Sp.Walk.has(_, h) == True{} : Bool}
  %prog.has(h, Op.Seed.runtime(n), Op.Fresh(f, ds), ds) : {_ == True{} : Bool}
  has

def prog.table(-g: G.Reg(), -t: Hm.Homes<Wk.Seen<Ob.Obj>>, -ss: List<&2, Nt.Home>, -f: Nat, -ds: Sp.Book(), p: La.Program(g, t, ss, f, ds)) -> La.Table(t, g):
  (_, (a, _)) = p
  a

def prog.reached(-g: G.Reg(), -t: Hm.Homes<Wk.Seen<Ob.Obj>>, -ss: List<&2, Nt.Home>, -f: Nat, -ds: Sp.Book(), p: La.Program(g, t, ss, f, ds)) -> La.Reached(g, g, t, ss, f, ds):
  (_, (_, (_, a))) = p
  a

def table.some(+h: Nt.Home, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +g: G.Reg(), +has: {Wk.Homes.has(Wk.Seen<Ob.Obj>, h, hs) == True{} : Bool}, t: La.Table(hs, g)) -> {Maybe.is_some(&2, Ob.Obj, G.Get(g, h)) == True{} : Bool}:
  Po.table.at(h, hs, g, has, t)

# FACT: a home of the program has the object of a fresh compile. f: its fuel
def has.object(+n: Op.Seed, +f: Nat, +ds: Sp.Book(), +h: Nt.Home, -G: Type, has: {Sp.Program.has(h, Op.Seed.runtime(n), Op.Fresh(f, ds), ds) == True{} : Bool},
  go: @+o: Ob.Obj -> {G.Get(La.Fresh.homes(Op.Seed.runtime(n), f, ds), h) == Some{o} : G.Obj()} -> G) -> G:
  +rt = Op.Seed.runtime(n)
  +t = La.Walk.table(Bd.Book, La.Fresh.walk(rt, f, ds))
  got.some(G.Get(La.Fresh.homes(Op.Seed.runtime(n), f, ds), h), G, table.some(h, t, La.Fresh.homes(Op.Seed.runtime(n), f, ds), walk.has(n, f, ds, h, has), prog.table(La.Fresh.homes(Op.Seed.runtime(n), f, ds), t, Ob.Obj.homes(La.Start(rt, f, ds), Nil{}), f, ds, La.the_fresh_program(rt, f, ds))), go)

# Logs
# ----

def Side(s: Nt.Side) -> Bool:
  match s:
    case Nt.Side.tree{}:
      False{}
    case _:
      True{}

# what the server says when it knows x
def Says(x: Maybe<&2, Maybe<&2, List<&2, Dr.Choice>>>) -> Sp.Bytes():
  Sv.Reply.put(Sv.Reply.of(x))

def Log() -> Data:
  Maybe<&2, List<&2, Dr.Choice>>

# the plain code of a def has no log
def plain.log(s: Nt.Side, +ds: Sp.Book(), +d: Bk.Def, side: {Side(s) == True{} : Bool}) -> {Wk.Out.log(Ob.Obj, Bui.Known.out(Op.Fresh(0n, ds), s, d)) == None{} : Log()}:
  match s:
    case Nt.Side.call{}:
      {==}
    case Nt.Side.value{}:
      {==}
    case Nt.Side.tree{}:
      K.ff({Wk.Out.log(Ob.Obj, Bui.Known.out(Op.Fresh(0n, ds), Nt.Side.tree{}, d)) == None{} : Log()}, side)

# what Tells says of a side that is not in the program, for a variable kn
def not.tells(+r: Sp.Bytes(), -rt: Ob.Obj, +kn: Bd.Known, +ds: Sp.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, e: {r == Sv.Reply.put(Sc.Reply.unknown{}) : Sp.Bytes()}, h: {Sp.Program.has(Nt.Home.def{s, k}, rt, kn, ds) == False{} : Bool}) -> Sp.Tells(r, rt, kn, ds, s, k):
  Inr{(e, h)}

def log_perm_refl(lg: Log()) -> BuiSpec.Log.Perm(lg, lg):
  match lg:
    case None{}:
      Unit{}
    case Some{_}:
      BuiSpec.Choices.Perm.refl{{==}}

def fresh.replays(+f: Nat, +ds: Sp.Book(), +s: Nt.Side, +d: Bk.Def) ->
  {BuiSpec.Known.replay(Bd.Known.of(0n, ds), s, Wk.Out.log(Ob.Obj, Bui.Known.out(Op.Fresh(f, ds), s, d)), d) == Some{Wk.Out.obj(Ob.Obj, Bui.Known.out(Op.Fresh(f, ds), s, d))} : Maybe<&2, Ob.Obj>}:
  BuiProof.known.ok(f, Nv.Sigs.of(ds), Bd.Defs.ifaces(ds, Bd.Known.found(Bd.Known.of(f, ds)), Nv.Sigs.of(ds), Bd.Defs.of(ds)), Bd.Known.found(Bd.Known.of(f, ds)), s, d)

def made.tells(m: Maybe<&2, Bk.Def>, +f: Nat, +ds: Sp.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, +o: Wk.Out<Ob.Obj>, -rt: Ob.Obj, em: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == m : Maybe<&2, Bk.Def>}, e: {Some{o} == Bui.Known.made(m, Op.Fresh(f, ds), s) : Maybe<&2, Wk.Out<Ob.Obj>>}) ->
  Sp.Tells(Says(Some{Wk.Out.log(Ob.Obj, o)}), rt, Op.Fresh(f, ds), ds, s, k):
  match m:
    case Some{+d}:
      %Equal.sym(Wk.Out<Ob.Obj>, o, Bui.Known.out(Op.Fresh(f, ds), s, d), K.some.inj(Wk.Out<Ob.Obj>, o, Bui.Known.out(Op.Fresh(f, ds), s, d), e)) : Sp.Tells(Says(Some{Wk.Out.log(Ob.Obj, _)}), rt, Op.Fresh(f, ds), ds, s, k)
      Inl{(d, (em, (Wk.Out.log(Ob.Obj, Bui.Known.out(Op.Fresh(f, ds), s, d)), (log_perm_refl(Wk.Out.log(Ob.Obj, Bui.Known.out(Op.Fresh(f, ds), s, d))), (fresh.replays(f, ds, s, d), {==})))))}
    case None{}:
      K.none.some(Wk.Out<Ob.Obj>, Sp.Tells(Says(Some{Wk.Out.log(Ob.Obj, o)}), rt, Op.Fresh(f, ds), ds, s, k), o, Equal.sym(Maybe<&2, Wk.Out<Ob.Obj>>, Some{o}, None{}, e))

# FACT: the log of a side that the engine has
def some.tells(+o: Wk.Out<Ob.Obj>, +n: Op.Seed, +g: Op.Ops(), +ds: Sp.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, same: Op.Same(ds, g), e: {Some{o} == Hi.Made(Op.run(g, n), s, k) : Maybe<&2, Wk.Out<Ob.Obj>>}) ->
  Sp.Tells(Says(Some{Wk.Out.log(Ob.Obj, o)}), Op.Seed.runtime(n), Op.Fresh(Op.Seed.fuel(n), ds), ds, s, k):
  made.tells(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Op.Seed.fuel(n), ds, s, k, o, Op.Seed.runtime(n), {==},
    Equal.trans(Maybe<&2, Wk.Out<Ob.Obj>>, Some{o}, Hi.Made(Op.run(g, n), s, k), Bui.Known.made(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Op.Fresh(Op.Seed.fuel(n), ds), s), e, Tl.made.fresh(n, g, ds, same, s, k)))

# the object of a side whose def has no entry for it
def none.object(+g: Op.Ops(), +n: Op.Seed, +s: Nt.Side, +k: List<&2, Word(8n)>, e: {En.Entry.out(Ag.Entry.at(Op.run(g, n), k), s) == None{} : Maybe<&2, Wk.Out<Ob.Obj>>}) -> {En.Engine.object(Nt.Home.def{s, k}, Op.run(g, n)) == None{} : G.Obj()}:
  %Equal.sym(Maybe<&2, Wk.Out<Ob.Obj>>, En.Entry.out(Ag.Entry.at(Op.run(g, n), k), s), None{}, e) : {Maybe.map(&2, Wk.Out<Ob.Obj>, Ob.Obj, o => Wk.Out.obj(Ob.Obj, o), _) == None{} : G.Obj()}
  {==}

def no.mark(-la: Co.Last<Ob.Obj, Lk.Linked>, +k: List<&2, Word(8n)>, e: {En.Last.changes(la) == En.Picked.empty() : Co.Picked}) -> {En.Picked.has(En.Last.changes(la), k) == False{} : Bool}:
  %Equal.sym(Co.Picked, En.Last.changes(la), En.Picked.empty(), e) : {En.Picked.has(_, k) == False{} : Bool}
  {==}

# FACT: a side that the engine does not have is not in the program
def not.has(b: Bool, +n: Op.Seed, +g: Op.Ops(), +ds: Sp.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, +e: {En.Entry.out(Ag.Entry.at(Op.run(g, n), k), s) == None{} : Maybe<&2, Wk.Out<Ob.Obj>>}, +calm: Calm(Op.run(g, n)),
  +stay: La.Stay(La.Fresh.homes(Op.Seed.runtime(n), Op.Seed.fuel(n), ds), En.Engine.last(Op.run(g, n)), Op.run(g, n)), eb: {Sp.Program.has(Nt.Home.def{s, k}, Op.Seed.runtime(n), Op.Fresh(Op.Seed.fuel(n), ds), ds) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +h = {Nt.Home.def{s, k} : Nt.Home}
      +st = Op.run(g, n)
      +la = En.Engine.last(st)
      has.object(n, Op.Seed.fuel(n), ds, h, {True{} == False{} : Bool}, eb, o => i =>
        K.none.some(Ob.Obj, {True{} == False{} : Bool}, o, Equal.trans(G.Obj(), None{}, En.Engine.object(h, st), Some{o}, Equal.sym(G.Obj(), En.Engine.object(h, st), None{}, none.object(g, n, s, k, e)),
          K.p2.fst({En.Engine.object(h, st) == Some{o} : G.Obj()}, {En.Homes.are_there(Ob.Obj.homes(o, Nil{}), En.Last.homes(la), En.Engine.defs(st)) == True{} : Bool},
            Ph.stays.quiet(h, o, la, st, no.mark(la, k, calm), Ph.stay.at(La.Fresh.homes(Op.Seed.runtime(n), Op.Seed.fuel(n), ds), h, o, i, la, st, stay))))))

def some.log(+o: Wk.Out<Ob.Obj>) -> {Some{Wk.Out.log(Ob.Obj, o)} == Maybe.map(&2, Wk.Out<Ob.Obj>, Log(), o => Wk.Out.log(Ob.Obj, o), Some{o}) : Maybe<&2, Log()>}:
  {==}

# FACT: what the engine says of a program with the optimizer
def linked.tells(x: Maybe<&2, Wk.Out<Ob.Obj>>, +n: Op.Seed, +g: Op.Ops(), +ds: Sp.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, same: Op.Same(ds, g), +calm: Calm(Op.run(g, n)), +stay: La.Stay(La.Fresh.homes(Op.Seed.runtime(n), Op.Seed.fuel(n), ds), En.Engine.last(Op.run(g, n)), Op.run(g, n)),
  e: {En.Entry.out(Ag.Entry.at(Op.run(g, n), k), s) == x : Maybe<&2, Wk.Out<Ob.Obj>>}, r: Oj.Right(x, Hi.Made(Op.run(g, n), s, k), En.Entry.names(Ag.Entry.at(Op.run(g, n), k)))) ->
  Sp.Tells(Says(Maybe.map(&2, Wk.Out<Ob.Obj>, Log(), o => Wk.Out.log(Ob.Obj, o), x)), Op.Seed.runtime(n), Op.Fresh(Op.Seed.fuel(n), ds), ds, s, k):
  match x:
    case Some{+o}:
      (a, _) = r
      %some.log(o) : Sp.Tells(Says(_), Op.Seed.runtime(n), Op.Fresh(Op.Seed.fuel(n), ds), ds, s, k)
      some.tells(o, n, g, ds, s, k, same, a)
    case None{}:
      not.tells(Says(Maybe.map(&2, Wk.Out<Ob.Obj>, Log(), o => Wk.Out.log(Ob.Obj, o), None{})), Op.Seed.runtime(n), Op.Fresh(Op.Seed.fuel(n), ds), ds, s, k, {==}, not.has(Sp.Program.has(Nt.Home.def{s, k}, Op.Seed.runtime(n), Op.Fresh(Op.Seed.fuel(n), ds), ds), n, g, ds, s, k, e, calm, stay, {==}))

def no.object(+ds: Sp.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, e: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == None{} : Maybe<&2, Bk.Def>}) -> {La.Object(0n, ds, Nt.Home.def{s, k}) == None{} : G.Obj()}:
  %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), None{}, e) : {La.Got.obj(Bd.Book, Wk.Got{Bui.Known.made(_, Op.Fresh(0n, ds), s), Op.Fresh.book(0n, ds)}) == None{} : G.Obj()}
  {==}

# FACT: a def that is not in the book has no home in the program
def no.def(b: Bool, +n: Op.Seed, +ds: Sp.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, +e: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == None{} : Maybe<&2, Bk.Def>},
  eb: {Sp.Program.has(Nt.Home.def{s, k}, Op.Seed.runtime(n), Op.Fresh(0n, ds), ds) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +h = {Nt.Home.def{s, k} : Nt.Home}
      +rt = Op.Seed.runtime(n)
      +g = La.Fresh.homes(Op.Seed.runtime(n), 0n, ds)
      +t = La.Walk.table(Bd.Book, La.Fresh.walk(rt, 0n, ds))
      +ss = Ob.Obj.homes(La.Start(rt, 0n, ds), Nil{})
      has.object(n, 0n, ds, h, {True{} == False{} : Bool}, eb, o => i =>
        K.none.some(Ob.Obj, {True{} == False{} : Bool}, o, Equal.trans(G.Obj(), None{}, La.Object(0n, ds, h), Some{o}, Equal.sym(G.Obj(), La.Object(0n, ds, h), None{}, no.object(ds, s, k, e)),
          Po.home.made(h, o, g, t, ss, 0n, ds, Po.reached.at(g, h, o, i, g, t, ss, 0n, ds, prog.reached(g, t, ss, 0n, ds, La.the_fresh_program(rt, 0n, ds)))))))

# FACT: what the engine says of a plain program
def plain.tells(m: Maybe<&2, Bk.Def>, +n: Op.Seed, +ds: Sp.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, side: {Side(s) == True{} : Bool}, +e: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == m : Maybe<&2, Bk.Def>}) ->
  Sp.Tells(Says(Maybe.map(&2, Bk.Def, Log(), d => None{}, m)), Op.Seed.runtime(n), Op.Fresh(0n, ds), ds, s, k):
  match m:
    case Some{+d}:
      +pl = plain.log(s, ds, d, side)
      Inl{(d, (e, (None{}, ((%Equal.sym(Log(), Wk.Out.log(Ob.Obj, Bui.Known.out(Op.Fresh(0n, ds), s, d)), None{}, pl) : BuiSpec.Log.Perm(_, None{}); Unit{}),
        ((%pl : {BuiSpec.Known.replay(Bd.Known.of(0n, ds), s, _, d) == Some{Wk.Out.obj(Ob.Obj, Bui.Known.out(Op.Fresh(0n, ds), s, d))} : Maybe<&2, Ob.Obj>}; fresh.replays(0n, ds, s, d)), {==})))))}
    case None{}:
      not.tells(Says(Maybe.map(&2, Bk.Def, Log(), d => None{}, None{})), Op.Seed.runtime(n), Op.Fresh(0n, ds), ds, s, k, {==}, no.def(Sp.Program.has(Nt.Home.def{s, k}, Op.Seed.runtime(n), Op.Fresh(0n, ds), ds), n, ds, s, k, e, {==}))

def log.linked(+st: En.Engine, +s: Nt.Side, +k: List<&2, Word(8n)>, e: {En.Engine.is_plain(st) == False{} : Bool}) -> {Maybe.map(&2, Wk.Out<Ob.Obj>, Log(), o => Wk.Out.log(Ob.Obj, o), En.Entry.out(Ag.Entry.at(st, k), s)) == En.Engine.log(st, s, k) : Maybe<&2, Log()>}:
  %Equal.sym(Bool, En.Engine.is_plain(st), False{}, e) : {Maybe.map(&2, Wk.Out<Ob.Obj>, Log(), o => Wk.Out.log(Ob.Obj, o), En.Entry.out(Ag.Entry.at(st, k), s)) == En.Engine.log.of(_, s, k, st) : Maybe<&2, Log()>}
  {==}

def log.plain(+st: En.Engine, +s: Nt.Side, +k: List<&2, Word(8n)>, e: {En.Engine.is_plain(st) == True{} : Bool}) -> {Maybe.map(&2, Bk.Def, Log(), d => None{}, Ag.Def.at(st, k)) == En.Engine.log(st, s, k) : Maybe<&2, Log()>}:
  %Equal.sym(Bool, En.Engine.is_plain(st), True{}, e) : {Maybe.map(&2, Bk.Def, Log(), d => None{}, Ag.Def.at(st, k)) == En.Engine.log.of(_, s, k, st) : Maybe<&2, Log()>}
  {==}

# whether the program fits, as the law asks it
def Kn(fits: Bool, +n: Op.Seed, +ds: Sp.Book()) -> Bd.Known:
  Sp.Used.if(fits, Op.Seed.fuel(n), ds)

def kn.true(+n: Op.Seed, +ds: Sp.Book()) -> {Op.Fresh(Op.Seed.fuel(n), ds) == Kn(True{}, n, ds) : Bd.Known}:
  {==}

def kn.false(+n: Op.Seed, +ds: Sp.Book()) -> {Op.Fresh(0n, ds) == Kn(False{}, n, ds) : Bd.Known}:
  {==}

def true.linked(+st: En.Engine, +n: Op.Seed, +ds: Sp.Book(), r: Keeps(True{}, st, n, ds)) -> {En.Engine.is_plain(st) == False{} : Bool}:
  (a, _) = r
  a

def true.calm(+st: En.Engine, +n: Op.Seed, +ds: Sp.Book(), r: Keeps(True{}, st, n, ds)) -> Calm(st):
  (_, (a, _)) = r
  a

def true.stay(+st: En.Engine, +n: Op.Seed, +ds: Sp.Book(), r: Keeps(True{}, st, n, ds)) -> La.Stay(La.Fresh.homes(Op.Seed.runtime(n), Op.Seed.fuel(n), ds), En.Engine.last(st), st):
  (_, (_, a)) = r
  a

def true.tells(+n: Op.Seed, +g: Op.Ops(), +ds: Sp.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, same: Op.Same(ds, g),
  +r: Keeps(True{}, Op.run(g, n), n, ds)) ->
  Sp.Tells(Says(En.Engine.log(Op.run(g, n), s, k)), Op.Seed.runtime(n), Op.Fresh(Op.Seed.fuel(n), ds), ds, s, k):
  +st = Op.run(g, n)
  %log.linked(st, s, k, true.linked(st, n, ds, r)) : Sp.Tells(Says(_), Op.Seed.runtime(n), Op.Fresh(Op.Seed.fuel(n), ds), ds, s, k)
  linked.tells(En.Entry.out(Ag.Entry.at(st, k), s), n, g, ds, s, k, same, true.calm(st, n, ds, r), true.stay(st, n, ds, r), {==}, Oj.objects.ok(g, n, k, s))

def keeps.tells(fits: Bool, +n: Op.Seed, +g: Op.Ops(), +ds: Sp.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, side: {Side(s) == True{} : Bool}, +same: Op.Same(ds, g), r: Keeps(fits, Op.run(g, n), n, ds)) ->
  Sp.Tells(Says(En.Engine.log(Op.run(g, n), s, k)), Op.Seed.runtime(n), Kn(fits, n, ds), ds, s, k):
  match fits:
    case True{}:
      %kn.true(n, ds) : Sp.Tells(Says(En.Engine.log(Op.run(g, n), s, k)), Op.Seed.runtime(n), _, ds, s, k)
      true.tells(n, g, ds, s, k, same, r)
    case False{}:
      +st = Op.run(g, n)
      %kn.false(n, ds) : Sp.Tells(Says(En.Engine.log(st, s, k)), Op.Seed.runtime(n), _, ds, s, k)
      %log.plain(st, s, k, r) : Sp.Tells(Says(_), Op.Seed.runtime(n), Op.Fresh(0n, ds), ds, s, k)
      %Equal.sym(Maybe<&2, Bk.Def>, Ag.Def.at(st, k), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), La.the_defs(n, g, ds, same, k)) : Sp.Tells(Says(Maybe.map(&2, Bk.Def, Log(), d => None{}, _)), Op.Seed.runtime(n), Op.Fresh(0n, ds), ds, s, k)
      plain.tells(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), n, ds, s, k, side, {==})

# FACT: what the engine says after a compile of the book ds
def tells(+st: En.Engine, +n: Op.Seed, +ds: Sp.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, side: {Side(s) == True{} : Bool}, h: Has(st, n, ds)) -> Sp.Tells(Says(En.Engine.log(st, s, k)), Op.Seed.runtime(n), Kn(Maybe.is_some(&2, Sp.Bytes(), Bui.Book.module(Op.Seed.runtime(n), Bd.Defs.of(ds), Op.Fresh(Op.Seed.fuel(n), ds))), n, ds), ds, s, k):
  (+g, x) = h
  (+e, y) = x
  (same, r) = y
  %Equal.sym(En.Engine, st, Op.run(g, n), e) : Sp.Tells(Says(En.Engine.log(_, s, k)), Op.Seed.runtime(n), Kn(Maybe.is_some(&2, Sp.Bytes(), Bui.Book.module(Op.Seed.runtime(n), Bd.Defs.of(ds), Op.Fresh(Op.Seed.fuel(n), ds))), n, ds), ds, s, k)
  keeps.tells(Maybe.is_some(&2, Sp.Bytes(), Bui.Book.module(Op.Seed.runtime(n), Bd.Defs.of(ds), Op.Fresh(Op.Seed.fuel(n), ds))), n, g, ds, s, k, side, same, (%e : Keeps(Maybe.is_some(&2, Sp.Bytes(), Bui.Book.module(Op.Seed.runtime(n), Bd.Defs.of(ds), Op.Fresh(Op.Seed.fuel(n), ds))), _, n, ds); r))
