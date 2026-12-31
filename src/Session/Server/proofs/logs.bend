# The compile server: what its engine knows of a side
# ===================================================
#
# After a compile the engine has the objects of the whole program, and each one is that of a
# fresh compile, with its log. So it knows a log, or the program has no such side (tells).

import Base
import ../../../Targets/Wasm/tuning.bend as Tune
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Drive/impl.bend as Dr
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Targets/Wasm/Link/proofs/num_edit.bend as E
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Shared/proofs/kit.bend as K
import ../../../Incremental/Engine/impl.bend as En
import ../../../Incremental/Engine/core.bend as Co
import ../../../Incremental/Engine/proofs/ops.bend as Op
import ../../../Incremental/Engine/proofs/turns.bend as Tn
import ../../../Incremental/Engine/proofs/laws.bend as La
import ../../../Incremental/Engine/proofs/link_turns.bend as Lt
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
import ../../../Targets/shared/proofs/log.bend as Logs
import ../../../Incremental/Engine/proofs/any.bend as An
import ../../../Targets/shared/proofs/turns.bend as Tu
import ../../../Targets/shared/backend.bend as Be
import ../../../Targets/Wasm/Build/proof.bend as Bup
import ../../../Compiler/Naive/impl.bend as Nv
import ../../../Incremental/Engine/proofs/wasm_after.bend as Wf
import ../../../Incremental/Engine/proofs/prog_names.bend as Pn
import ../../../Incremental/Engine/proofs/walk_get.bend as Wg

# A compile leaves no changes
# ---------------------------

def Calm(st: En.Engine) -> Data:
  {En.Last.changes(En.Engine.last(st)) == Co.Picked.empty() : Co.Picked}

def with.last(st: En.Engine, -la: Co.Last<Ob.Obj, Lk.Linked>) -> {En.Engine.last(En.Engine.with(st, la)) == la : Co.Last<Ob.Obj, Lk.Linked>}:
  match st:
    case Co.Engine{_, _, _, _, _, _, _, _, _}:
      {==}

def try.is(+st: En.Engine) -> {Co.Engine.try(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Lk.Runtime.with, ~Bui.Obj.homes, ~En.Link.none, ~En.Link.step, st) == En.Engine.try(st) : La.Tried(Ob.Obj, Ob.Obj, Lk.Linked, Lk.Patch)}:
  {==}

# FACT: a compile ends with a program without changes
def try.quiet(+st: En.Engine) -> An.Quiet(Ob.Obj, Ob.Obj, Lk.Linked, Lk.Patch, En.Engine.try(st)):
  %try.is(st) : An.Quiet(Ob.Obj, Ob.Obj, Lk.Linked, Lk.Patch, _)
  An.try.quiet(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Lk.Runtime.with, ~Bui.Obj.homes, ~En.Link.none, ~En.Link.step, st)

# What the engine keeps of a compile
# ----------------------------------

# fits: whether the program of the book ds is not too large with the optimizer
def Keeps(fits: Bool, +st: En.Engine, +n: Op.Seed<Ob.Obj>, +ds: Sp.Book()) -> Data:
  match fits:
    case True{}:
      K.P2({En.Engine.is_plain(st) == False{} : Bool}, K.P2({En.Last.changes(En.Engine.last(st)) == Co.Picked.empty() : Co.Picked}, La.Stay(~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Bui.Obj.homes, ~En.Obj.names, La.Fresh.homes(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds), En.Engine.last(st), st)))
    case False{}:
      {En.Engine.is_plain(st) == True{} : Bool}

# the engine st has made the program of the book ds, and nothing changed since then
def Has(+st: En.Engine, +n: Op.Seed<Ob.Obj>, +ds: Sp.Book()) -> Data:
  Sigma<&2, &2, Op.Ops(Ob.Obj, Lk.Linked), g => K.P2({st == Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n) : En.Engine}, K.P2(Op.Same(Ob.Obj, Lk.Linked, ds, g), Keeps(Maybe.is_some(&2, Sp.Bytes(), Bui.Book.module(Op.Seed.runtime(Ob.Obj, n), Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds))), st, n, ds)))>

def fits.some(+n: Op.Seed<Ob.Obj>, +ds: Sp.Book(), +l: Lk.Linked, e: {Bui.Book.module(Op.Seed.runtime(Ob.Obj, n), Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds)) == Lk.Linked.module(l) : Se.Mod()}, f: {Lk.Linked.fits(l) == True{} : Bool}) -> {Maybe.is_some(&2, Sp.Bytes(), Bui.Book.module(Op.Seed.runtime(Ob.Obj, n), Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds))) == True{} : Bool}:
  %Equal.sym(Se.Mod(), Bui.Book.module(Op.Seed.runtime(Ob.Obj, n), Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds)), Some{Lk.Linked.bytes(l)}, Equal.trans(Se.Mod(), Bui.Book.module(Op.Seed.runtime(Ob.Obj, n), Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds)), Lk.Linked.module(l), Some{Lk.Linked.bytes(l)}, e, Se.module.some(l, f))) :
    {Maybe.is_some(&2, Sp.Bytes(), _) == True{} : Bool}
  {==}

def fits.none(+n: Op.Seed<Ob.Obj>, +ds: Sp.Book(), +l: Lk.Linked, e: {Bui.Book.module(Op.Seed.runtime(Ob.Obj, n), Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds)) == Lk.Linked.module(l) : Se.Mod()}, f: {Lk.Linked.fits(l) == False{} : Bool}) -> {Maybe.is_some(&2, Sp.Bytes(), Bui.Book.module(Op.Seed.runtime(Ob.Obj, n), Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds))) == False{} : Bool}:
  %Equal.sym(Se.Mod(), Bui.Book.module(Op.Seed.runtime(Ob.Obj, n), Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds)), None{}, Equal.trans(Se.Mod(), Bui.Book.module(Op.Seed.runtime(Ob.Obj, n), Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds)), Lk.Linked.module(l), None{}, e, Se.module.none(l, f))) :
    {Maybe.is_some(&2, Sp.Bytes(), _) == False{} : Bool}
  {==}

def linked.plain(st: En.Engine, -pl: Bool) -> {En.Engine.is_plain(En.Engine.linked(st, pl)) == pl : Bool}:
  match st:
    case Co.Engine{_, _, _, _, _, _, Co.Notes{_, _, _, _}, _, _}:
      {==}

# the engine after the last operation, with its two names
def run.last(+b: Bool, +la: Co.Last<Ob.Obj, Lk.Linked>, +g: Op.Ops(Ob.Obj, Lk.Linked), +n: Op.Seed<Ob.Obj>) -> {En.Engine.linked(En.Engine.with(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), la), b) == Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Lc.Last(b, la, g), n) : En.Engine}:
  {==}

# what Keeps says when the program fits, for a variable engine
def true.keeps(+st: En.Engine, +n: Op.Seed<Ob.Obj>, +ds: Sp.Book(), a: {En.Engine.is_plain(st) == False{} : Bool}, r: K.P2({En.Last.changes(En.Engine.last(st)) == Co.Picked.empty() : Co.Picked}, La.Stay(~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Bui.Obj.homes, ~En.Obj.names, La.Fresh.homes(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds), En.Engine.last(st), st))) -> Keeps(True{}, st, n, ds):
  (a, r)

# a program with the optimizer: la, after the operations g
def true.has(+n: Op.Seed<Ob.Obj>, +ds: Sp.Book(), +g: Op.Ops(Ob.Obj, Lk.Linked), +la: Co.Last<Ob.Obj, Lk.Linked>, +t: Tn.Turn(Ob.Obj, Ob.Obj), +us: Tn.Turns(Ob.Obj, Ob.Obj), same: Op.Same(Ob.Obj, Lk.Linked, ds, g), +fit: {Maybe.is_some(&2, Sp.Bytes(), Bui.Book.module(Op.Seed.runtime(Ob.Obj, n), Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds))) == True{} : Bool}, eh: {Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, us}) == La.Fresh.homes(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds) : G.Reg(Ob.Obj)},
  +q: {En.Last.changes(la) == Co.Picked.empty() : Co.Picked}, kept: La.Kept(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, ~En.Link.step, n, Lc.Last(False{}, la, g), Con{t, us})) -> Has(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Lc.Last(False{}, la, g), n), n, ds):
  +st = Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Lc.Last(False{}, la, g), n)
  (Lc.Last(False{}, la, g), ({==}, (same,
    (%Equal.sym(Bool, Maybe.is_some(&2, Sp.Bytes(), Bui.Book.module(Op.Seed.runtime(Ob.Obj, n), Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds))), True{}, fit) : Keeps(_, st, n, ds);
     true.keeps(st, n, ds, (%run.last(False{}, la, g, n) : {En.Engine.is_plain(_) == False{} : Bool}; linked.plain(En.Engine.with(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), la), False{})), ((%run.last(False{}, la, g, n) : {En.Last.changes(En.Engine.last(_)) == Co.Picked.empty() : Co.Picked};
        %Equal.sym(Co.Last<Ob.Obj, Lk.Linked>, En.Engine.last(En.Engine.linked(En.Engine.with(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), la), False{})), la, Se.with.last(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), la, False{})) : {En.Last.changes(_) == Co.Picked.empty() : Co.Picked}; q),
       (%eh : La.Stay(~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Bui.Obj.homes, ~En.Obj.names, _, En.Engine.last(st), st); Ph.kept.stay(~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, ~En.Link.step, t, us, En.Engine.last(st), st, Op.Seed.runtime(Ob.Obj, n), kept))))))))

# the plain program, or one that ends at once
def false.has(+n: Op.Seed<Ob.Obj>, +ds: Sp.Book(), +g: Op.Ops(Ob.Obj, Lk.Linked), same: Op.Same(Ob.Obj, Lk.Linked, ds, g), +fit: {Maybe.is_some(&2, Sp.Bytes(), Bui.Book.module(Op.Seed.runtime(Ob.Obj, n), Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds))) == False{} : Bool}) -> Has(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Lc.Last(True{}, En.Last.none(), g), n), n, ds):
  +st = Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Lc.Last(True{}, En.Last.none(), g), n)
  (Lc.Last(True{}, En.Last.none(), g), ({==}, (same,
    (%Equal.sym(Bool, Maybe.is_some(&2, Sp.Bytes(), Bui.Book.module(Op.Seed.runtime(Ob.Obj, n), Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds))), False{}, fit) : Keeps(_, st, n, ds);
     linked.plain(En.Engine.with(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), En.Last.none()), True{})))))

def calm.with(+st: En.Engine, +la: Co.Last<Ob.Obj, Lk.Linked>, h: Calm(En.Engine.with(st, la))) -> {En.Last.changes(la) == Co.Picked.empty() : Co.Picked}:
  %with.last(st, la) : {En.Last.changes(_) == Co.Picked.empty() : Co.Picked}
  h

def engine.of(-qs: List<&2, Lk.Patch>, +st: En.Engine, -ok: Bool) -> {st == Wf.Compiled.engine(En.Compiled{qs, st, ok}) : En.Engine}:
  {==}

def when.true(-A: Data, a: La.Unless(Bool.not(True{}), A)) -> A:
  a

def quiet.calm(+qs: List<&2, Lk.Patch>, +st: En.Engine, +ok: Bool, q: An.Quiet(Ob.Obj, Ob.Obj, Lk.Linked, Lk.Patch, Co.Compiled{qs, st, ok})) -> Calm(st):
  K.p2.snd(Unit, Calm(st), q)

def end.if(ok: Bool, +qs: List<&2, Lk.Patch>, +st: En.Engine, +n: Op.Seed<Ob.Obj>, +ds: Sp.Book(), +g: Op.Ops(Ob.Obj, Lk.Linked), +la: Co.Last<Ob.Obj, Lk.Linked>, +t: Tn.Turn(Ob.Obj, Ob.Obj), +us: Tn.Turns(Ob.Obj, Ob.Obj), +e1: {st == En.Engine.with(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), la) : En.Engine}, same: Op.Same(Ob.Obj, Lk.Linked, ds, g),
  eo: {ok == Lk.Linked.fits(Tn.Turns.linked(Con{t, us})) : Bool}, em: {Bui.Book.module(Op.Seed.runtime(Ob.Obj, n), Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds)) == Lk.Linked.module(Tn.Turns.linked(Con{t, us})) : Se.Mod()},
  eh: {Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, us}) == La.Fresh.homes(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds) : G.Reg(Ob.Obj)}, kept: La.Unless(Bool.not(ok), La.Kept(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, ~En.Link.step, n, Lc.Last(False{}, la, g), Con{t, us})), q: An.Quiet(Ob.Obj, Ob.Obj, Lk.Linked, Lk.Patch, Co.Compiled{qs, st, ok})) ->
  Has(Wf.Compiled.engine(En.Compiled.end(Co.Compiled{qs, st, ok})), n, ds):
  match ok:
    case True{}:
      %Lc.end.true(qs, st) : Has(Wf.Compiled.engine(_), n, ds)
      %engine.of(qs, En.Engine.linked(st, False{}), True{}) : Has(_, n, ds)
      %Equal.sym(En.Engine, st, En.Engine.with(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), la), e1) : Has(En.Engine.linked(_, False{}), n, ds)
      %Equal.sym(En.Engine, En.Engine.linked(En.Engine.with(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), la), False{}), Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Lc.Last(False{}, la, g), n), run.last(False{}, la, g, n)) : Has(_, n, ds)
      true.has(n, ds, g, la, t, us, same, fits.some(n, ds, Tn.Turns.linked(Con{t, us}), em, Equal.sym(Bool, True{}, Lk.Linked.fits(Tn.Turns.linked(Con{t, us})), eo)), eh, calm.with(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), la, (%e1 : Calm(_); quiet.calm(qs, st, True{}, q))), when.true(La.Kept(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, ~En.Link.step, n, Lc.Last(False{}, la, g), Con{t, us}), kept))
    case False{}:
      %Lc.end.false(qs, st) : Has(Wf.Compiled.engine(_), n, ds)
      %Equal.sym(En.Engine, st, En.Engine.with(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), la), e1) : Has(En.Engine.linked(En.Engine.with(_, En.Last.none()), True{}), n, ds)
      %Equal.sym(En.Engine, En.Engine.with(En.Engine.with(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), la), En.Last.none()), En.Engine.with(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), En.Last.none()), Se.with.with(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), la, En.Last.none())) : Has(En.Engine.linked(_, True{}), n, ds)
      %Equal.sym(En.Engine, En.Engine.linked(En.Engine.with(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), En.Last.none()), True{}), Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, Lc.Last(True{}, En.Last.none(), g), n), run.last(True{}, En.Last.none(), g, n)) : Has(_, n, ds)
      false.has(n, ds, g, same, fits.none(n, ds, Tn.Turns.linked(Con{t, us}), em, Equal.sym(Bool, False{}, Lk.Linked.fits(Tn.Turns.linked(Con{t, us})), eo)))

def end.has(c: La.Tried(Ob.Obj, Ob.Obj, Lk.Linked, Lk.Patch), +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: Sp.Book(), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +same: Op.Same(Ob.Obj, Lk.Linked, ds, h), e: Lt.Ends(c, n, h, ds, ts), q: An.Quiet(Ob.Obj, Ob.Obj, Lk.Linked, Lk.Patch, c)) -> Has(Wf.Compiled.engine(En.Compiled.end(c)), n, ds):
  match c:
    case Co.Compiled{+qs, +st, +ok}:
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
      end.if(ok, qs, st, n, ds, g, la, t, us, e1, Lc.same.book(ds, g, h, ek, same), eo, Lc.turn.module(t, us, Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds, r, fr, er, eh), eh, kept, q)

# FACT: a compile of the book ds
def compile.has(+n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: Sp.Book(), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +same: Op.Same(Ob.Obj, Lk.Linked, ds, h), kept: La.Kept(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, ~En.Link.step, n, h, ts)) -> Has(Wf.Compiled.engine(En.Engine.compile(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n))), n, ds):
  %Lc.compile.is(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)) : Has(Wf.Compiled.engine(_), n, ds)
  end.has(En.Engine.try(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)), n, h, ds, ts, same, Lt.compile.turn(n, h, ds, same, ts, kept), try.quiet(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n)))

# Programs
# --------

def got.some(m: Maybe<&2, Ob.Obj>, -G: Type, has: {Maybe.is_some(&2, Ob.Obj, m) == True{} : Bool}, f: @+o: Ob.Obj -> {m == Some{o} : Maybe<&2, Ob.Obj>} -> G) -> G:
  match m:
    case Some{+o}:
      f(o, {==})
    case None{}:
      K.ff(G, has)

def has.table(w: Wk.Walk<Bd.Book, Ob.Obj>, +h: Nt.Home) -> {Sp.Walk.has(w, h) == Wk.Homes.has(Wk.Seen<Ob.Obj>, h, La.Walk.table(Ob.Obj, Bd.Book, w)) : Bool}:
  match w:
    case Wk.Walk{_, _, _, _, _}:
      {==}

def Prog.walk(+rt: Ob.Obj, +kn: Bd.Known, +ds: Sp.Book()) -> Wk.Walk<Bd.Book, Ob.Obj>:
  Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, Bd.Defs.of(ds), Ob.Obj.homes(Lk.Runtime.with(rt, Bd.Start.funs(kn)), Nil{}), Bd.Book{Bd.Defs.of(ds), kn})

# one program with two names. kn: a variable, else Bend opens the book in each place
def prog.has(+h: Nt.Home, +rt: Ob.Obj, +kn: Bd.Known, +ds: Sp.Book()) -> {Sp.Program.has(h, rt, kn, ds) == Sp.Walk.has(Prog.walk(rt, kn, ds), h) : Bool}:
  {==}

def prog.walk(+rt: Ob.Obj, +f: Nat, +ds: Sp.Book()) -> {Prog.walk(rt, Op.Fresh(~Tune.limits(), f, ds), ds) == La.Fresh.walk(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, rt, f, ds) : Wk.Walk<Bd.Book, Ob.Obj>}:
  Wg.walk.same(Bd.Defs.of(ds), Ob.Obj.homes(Lk.Runtime.with(rt, Bd.Start.funs(Op.Fresh(~Tune.limits(), f, ds))), Nil{}), Op.Fresh.book(~Tune.limits(), f, ds))

def walk.has(+n: Op.Seed<Ob.Obj>, +f: Nat, +ds: Sp.Book(), +h: Nt.Home, has: {Sp.Program.has(h, Op.Seed.runtime(Ob.Obj, n), Op.Fresh(~Tune.limits(), f, ds), ds) == True{} : Bool}) -> {Wk.Homes.has(Wk.Seen<Ob.Obj>, h, La.Walk.table(Ob.Obj, Bd.Book, La.Fresh.walk(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, Op.Seed.runtime(Ob.Obj, n), f, ds))) == True{} : Bool}:
  %has.table(La.Fresh.walk(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, Op.Seed.runtime(Ob.Obj, n), f, ds), h) : {_ == True{} : Bool}
  %prog.walk(Op.Seed.runtime(Ob.Obj, n), f, ds) : {Sp.Walk.has(_, h) == True{} : Bool}
  %prog.has(h, Op.Seed.runtime(Ob.Obj, n), Op.Fresh(~Tune.limits(), f, ds), ds) : {_ == True{} : Bool}
  has

def prog.table(-g: G.Reg(Ob.Obj), -t: Hm.Homes<Wk.Seen<Ob.Obj>>, -ss: List<&2, Nt.Home>, -f: Nat, -ds: Sp.Book(), p: La.Program(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, g, t, ss, f, ds)) -> La.Table(Ob.Obj, t, g):
  (_, (a, _)) = p
  a

def prog.reached(-g: G.Reg(Ob.Obj), -t: Hm.Homes<Wk.Seen<Ob.Obj>>, -ss: List<&2, Nt.Home>, -f: Nat, -ds: Sp.Book(), p: La.Program(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, g, t, ss, f, ds)) -> La.Reached(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, g, g, t, ss, f, ds):
  (_, (_, (_, a))) = p
  a

def table.some(+h: Nt.Home, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +g: G.Reg(Ob.Obj), +has: {Wk.Homes.has(Wk.Seen<Ob.Obj>, h, hs) == True{} : Bool}, t: La.Table(Ob.Obj, hs, g)) -> {Maybe.is_some(&2, Ob.Obj, G.Get(Ob.Obj, g, h)) == True{} : Bool}:
  Po.table.at(Ob.Obj, h, hs, g, has, t)

# FACT: a home of the program has the object of a fresh compile. f: its fuel
def has.object(+n: Op.Seed<Ob.Obj>, +f: Nat, +ds: Sp.Book(), +h: Nt.Home, -G: Type, has: {Sp.Program.has(h, Op.Seed.runtime(Ob.Obj, n), Op.Fresh(~Tune.limits(), f, ds), ds) == True{} : Bool},
  go: @+o: Ob.Obj -> {G.Get(Ob.Obj, La.Fresh.homes(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, Op.Seed.runtime(Ob.Obj, n), f, ds), h) == Some{o} : Maybe<&2, Ob.Obj>} -> G) -> G:
  +rt = Op.Seed.runtime(Ob.Obj, n)
  +t = La.Walk.table(Ob.Obj, Bd.Book, La.Fresh.walk(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, rt, f, ds))
  got.some(G.Get(Ob.Obj, La.Fresh.homes(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, Op.Seed.runtime(Ob.Obj, n), f, ds), h), G, table.some(h, t, La.Fresh.homes(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, Op.Seed.runtime(Ob.Obj, n), f, ds), walk.has(n, f, ds, h, has), prog.table(La.Fresh.homes(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, Op.Seed.runtime(Ob.Obj, n), f, ds), t, Ob.Obj.homes(La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, f, ds), Nil{}), f, ds, La.the_fresh_program(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, ~Pn.names.found, rt, f, ds))), go)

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
def plain.log(s: Nt.Side, +ds: Sp.Book(), +d: Bk.Def, side: {Side(s) == True{} : Bool}) -> {Wk.Out.log(Ob.Obj, Bui.Known.out(Op.Fresh(~Tune.limits(), 0n, ds), s, d)) == None{} : Log()}:
  match s:
    case Nt.Side.call{}:
      {==}
    case Nt.Side.value{}:
      {==}
    case Nt.Side.tree{}:
      K.ff({Wk.Out.log(Ob.Obj, Bui.Known.out(Op.Fresh(~Tune.limits(), 0n, ds), Nt.Side.tree{}, d)) == None{} : Log()}, side)

# what Tells says of a side that is not in the program, for a variable kn
def not.tells(+r: Sp.Bytes(), -rt: Ob.Obj, +kn: Bd.Known, +ds: Sp.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, e: {r == Sv.Reply.put(Sc.Reply.unknown{}) : Sp.Bytes()}, h: {Sp.Program.has(Nt.Home.def{s, k}, rt, kn, ds) == False{} : Bool}) -> Sp.Tells(r, rt, kn, ds, s, k):
  Inr{(e, h)}

# the replay in the words of this target. Its book goes in as four parts, so that a checker need not
# compute what is known of it
def fresh.replays(+f: Nat, +ds: Sp.Book(), +s: Nt.Side, +d: Bk.Def) ->
  {BuiSpec.Known.replay(Bui.Known.fresh(0n, ds), s, Wk.Out.log(Ob.Obj, Bui.Known.out(Op.Fresh(~Tune.limits(), f, ds), s, d)), d) == Some{Wk.Out.obj(Ob.Obj, Bui.Known.out(Op.Fresh(~Tune.limits(), f, ds), s, d))} : Maybe<&2, Ob.Obj>}:
  Bup.known.ok(f, Nv.Sigs.of(ds), Bd.Defs.ifaces(~Tune.limits(), ds, Bd.Known.found(Op.Fresh(~Tune.limits(), f, ds)), Nv.Sigs.of(ds), Bd.Defs.of(ds)), Bd.Known.found(Op.Fresh(~Tune.limits(), f, ds)), s, d)

def made.tells(m: Maybe<&2, Bk.Def>, +f: Nat, +ds: Sp.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, +o: Wk.Out<Ob.Obj>, -rt: Ob.Obj, em: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == m : Maybe<&2, Bk.Def>}, e: {Some{o} == Bui.Known.made(m, Op.Fresh(~Tune.limits(), f, ds), s) : Maybe<&2, Wk.Out<Ob.Obj>>}) ->
  Sp.Tells(Says(Some{Wk.Out.log(Ob.Obj, o)}), rt, Op.Fresh(~Tune.limits(), f, ds), ds, s, k):
  match m:
    case Some{+d}:
      %Equal.sym(Wk.Out<Ob.Obj>, o, Bui.Known.out(Op.Fresh(~Tune.limits(), f, ds), s, d), K.some.inj(Wk.Out<Ob.Obj>, o, Bui.Known.out(Op.Fresh(~Tune.limits(), f, ds), s, d), e)) : Sp.Tells(Says(Some{Wk.Out.log(Ob.Obj, _)}), rt, Op.Fresh(~Tune.limits(), f, ds), ds, s, k)
      Inl{(d, (em, (Wk.Out.log(Ob.Obj, Bui.Known.out(Op.Fresh(~Tune.limits(), f, ds), s, d)), (Logs.log_perm_refl(Wk.Out.log(Ob.Obj, Bui.Known.out(Op.Fresh(~Tune.limits(), f, ds), s, d))), (fresh.replays(f, ds, s, d), {==})))))}
    case None{}:
      K.none.some(Wk.Out<Ob.Obj>, Sp.Tells(Says(Some{Wk.Out.log(Ob.Obj, o)}), rt, Op.Fresh(~Tune.limits(), f, ds), ds, s, k), o, Equal.sym(Maybe<&2, Wk.Out<Ob.Obj>>, Some{o}, None{}, e))

# FACT: the log of a side that the engine has
def some.tells(+o: Wk.Out<Ob.Obj>, +n: Op.Seed<Ob.Obj>, +g: Op.Ops(Ob.Obj, Lk.Linked), +ds: Sp.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, same: Op.Same(Ob.Obj, Lk.Linked, ds, g), e: {Some{o} == Hi.Made(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), s, k) : Maybe<&2, Wk.Out<Ob.Obj>>}) ->
  Sp.Tells(Says(Some{Wk.Out.log(Ob.Obj, o)}), Op.Seed.runtime(Ob.Obj, n), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds), ds, s, k):
  made.tells(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Op.Seed.fuel(Ob.Obj, n), ds, s, k, o, Op.Seed.runtime(Ob.Obj, n), {==}, Equal.trans(Maybe<&2, Wk.Out<Ob.Obj>>, Some{o}, Hi.Made(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), s, k), Bui.Known.made(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds), s), e, Tl.made.fresh(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, n, g, ds, same, s, k)))

# the object of a side whose def has no entry for it
def none.object(+g: Op.Ops(Ob.Obj, Lk.Linked), +n: Op.Seed<Ob.Obj>, +s: Nt.Side, +k: List<&2, Word(8n)>, e: {En.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), k), s) == None{} : Maybe<&2, Wk.Out<Ob.Obj>>}) -> {En.Engine.object(Nt.Home.def{s, k}, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n)) == None{} : Maybe<&2, Ob.Obj>}:
  %Equal.sym(Maybe<&2, Wk.Out<Ob.Obj>>, En.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), k), s), None{}, e) : {Maybe.map(&2, Wk.Out<Ob.Obj>, Ob.Obj, o => Wk.Out.obj(Ob.Obj, o), _) == None{} : Maybe<&2, Ob.Obj>}
  {==}

def no.mark(-la: Co.Last<Ob.Obj, Lk.Linked>, +k: List<&2, Word(8n)>, e: {En.Last.changes(la) == Co.Picked.empty() : Co.Picked}) -> {Co.Picked.has(En.Last.changes(la), k) == False{} : Bool}:
  %Equal.sym(Co.Picked, En.Last.changes(la), Co.Picked.empty(), e) : {Co.Picked.has(_, k) == False{} : Bool}
  {==}

# FACT: a side that the engine does not have is not in the program
def not.has(b: Bool, +n: Op.Seed<Ob.Obj>, +g: Op.Ops(Ob.Obj, Lk.Linked), +ds: Sp.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, +e: {En.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), k), s) == None{} : Maybe<&2, Wk.Out<Ob.Obj>>}, +calm: Calm(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n)),
  +stay: La.Stay(~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Bui.Obj.homes, ~En.Obj.names, La.Fresh.homes(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds), En.Engine.last(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n)), Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n)), eb: {Sp.Program.has(Nt.Home.def{s, k}, Op.Seed.runtime(Ob.Obj, n), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds), ds) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +h = {Nt.Home.def{s, k} : Nt.Home}
      +st = Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n)
      +la = En.Engine.last(st)
      has.object(n, Op.Seed.fuel(Ob.Obj, n), ds, h, {True{} == False{} : Bool}, eb, o => i =>
        K.none.some(Ob.Obj, {True{} == False{} : Bool}, o, Equal.trans(Maybe<&2, Ob.Obj>, None{}, En.Engine.object(h, st), Some{o}, Equal.sym(Maybe<&2, Ob.Obj>, En.Engine.object(h, st), None{}, none.object(g, n, s, k, e)),
          K.p2.fst({En.Engine.object(h, st) == Some{o} : Maybe<&2, Ob.Obj>}, {En.Homes.are_there(Ob.Obj.homes(o, Nil{}), En.Last.homes(la), En.Engine.defs(st)) == True{} : Bool}, Ph.stays.quiet(~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Bui.Obj.homes, ~En.Obj.names, h, o, la, st, no.mark(la, k, calm), Ph.stay.at(~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Bui.Obj.homes, ~En.Obj.names, La.Fresh.homes(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds), h, o, i, la, st, stay))))))

def some.log(+o: Wk.Out<Ob.Obj>) -> {Some{Wk.Out.log(Ob.Obj, o)} == Maybe.map(&2, Wk.Out<Ob.Obj>, Log(), o => Wk.Out.log(Ob.Obj, o), Some{o}) : Maybe<&2, Log()>}:
  {==}

# FACT: what the engine says of a program with the optimizer
def linked.tells(x: Maybe<&2, Wk.Out<Ob.Obj>>, +n: Op.Seed<Ob.Obj>, +g: Op.Ops(Ob.Obj, Lk.Linked), +ds: Sp.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, same: Op.Same(Ob.Obj, Lk.Linked, ds, g), +calm: Calm(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n)), +stay: La.Stay(~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Bui.Obj.homes, ~En.Obj.names, La.Fresh.homes(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds), En.Engine.last(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n)), Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n)),
  e: {En.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), k), s) == x : Maybe<&2, Wk.Out<Ob.Obj>>}, r: Oj.Right(~Ob.Obj, ~Bui.Obj.homes, x, Hi.Made(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), s, k), En.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), k)))) ->
  Sp.Tells(Says(Maybe.map(&2, Wk.Out<Ob.Obj>, Log(), o => Wk.Out.log(Ob.Obj, o), x)), Op.Seed.runtime(Ob.Obj, n), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds), ds, s, k):
  match x:
    case Some{+o}:
      (a, _) = r
      %some.log(o) : Sp.Tells(Says(_), Op.Seed.runtime(Ob.Obj, n), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds), ds, s, k)
      some.tells(o, n, g, ds, s, k, same, a)
    case None{}:
      not.tells(Says(Maybe.map(&2, Wk.Out<Ob.Obj>, Log(), o => Wk.Out.log(Ob.Obj, o), None{})), Op.Seed.runtime(Ob.Obj, n), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds), ds, s, k, {==}, not.has(Sp.Program.has(Nt.Home.def{s, k}, Op.Seed.runtime(Ob.Obj, n), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds), ds), n, g, ds, s, k, e, calm, stay, {==}))

def no.object(+ds: Sp.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, e: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == None{} : Maybe<&2, Bk.Def>}) -> {La.Object(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, 0n, ds, Nt.Home.def{s, k}) == None{} : Maybe<&2, Ob.Obj>}:
  %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), None{}, e) : {La.Got.obj(Ob.Obj, Bd.Book, Wk.Got{Bui.Known.made(_, Op.Fresh(~Tune.limits(), 0n, ds), s), Op.Fresh.book(~Tune.limits(), 0n, ds)}) == None{} : Maybe<&2, Ob.Obj>}
  {==}

# FACT: a def that is not in the book has no home in the program
def no.def(b: Bool, +n: Op.Seed<Ob.Obj>, +ds: Sp.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, +e: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == None{} : Maybe<&2, Bk.Def>},
  eb: {Sp.Program.has(Nt.Home.def{s, k}, Op.Seed.runtime(Ob.Obj, n), Op.Fresh(~Tune.limits(), 0n, ds), ds) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +h = {Nt.Home.def{s, k} : Nt.Home}
      +rt = Op.Seed.runtime(Ob.Obj, n)
      +g = La.Fresh.homes(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, Op.Seed.runtime(Ob.Obj, n), 0n, ds)
      +t = La.Walk.table(Ob.Obj, Bd.Book, La.Fresh.walk(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, rt, 0n, ds))
      +ss = Ob.Obj.homes(La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, rt, 0n, ds), Nil{})
      has.object(n, 0n, ds, h, {True{} == False{} : Bool}, eb, o => i =>
        K.none.some(Ob.Obj, {True{} == False{} : Bool}, o, Equal.trans(Maybe<&2, Ob.Obj>, None{}, La.Object(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, 0n, ds, h), Some{o}, Equal.sym(Maybe<&2, Ob.Obj>, La.Object(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, 0n, ds, h), None{}, no.object(ds, s, k, e)),
          Po.home.made(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, h, o, g, t, ss, 0n, ds, Po.reached.at(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, g, h, o, i, g, t, ss, 0n, ds, prog.reached(g, t, ss, 0n, ds, La.the_fresh_program(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Obj.names, ~Bui.Obj.homes, ~Lk.Runtime.with, ~En.Link.none, ~Pn.names.found, rt, 0n, ds)))))))

# FACT: what the engine says of a plain program
def plain.tells(m: Maybe<&2, Bk.Def>, +n: Op.Seed<Ob.Obj>, +ds: Sp.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, side: {Side(s) == True{} : Bool}, +e: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == m : Maybe<&2, Bk.Def>}) ->
  Sp.Tells(Says(Maybe.map(&2, Bk.Def, Log(), d => None{}, m)), Op.Seed.runtime(Ob.Obj, n), Op.Fresh(~Tune.limits(), 0n, ds), ds, s, k):
  match m:
    case Some{+d}:
      +pl = plain.log(s, ds, d, side)
      Inl{(d, (e, (None{}, ((%Equal.sym(Log(), Wk.Out.log(Ob.Obj, Bui.Known.out(Op.Fresh(~Tune.limits(), 0n, ds), s, d)), None{}, pl) : BuiSpec.Log.Perm(_, None{}); Unit{}),
        ((%pl : {BuiSpec.Known.replay(Bui.Known.fresh(0n, ds), s, _, d) == Some{Wk.Out.obj(Ob.Obj, Bui.Known.out(Op.Fresh(~Tune.limits(), 0n, ds), s, d))} : Maybe<&2, Ob.Obj>}; fresh.replays(0n, ds, s, d)), {==})))))}
    case None{}:
      not.tells(Says(Maybe.map(&2, Bk.Def, Log(), d => None{}, None{})), Op.Seed.runtime(Ob.Obj, n), Op.Fresh(~Tune.limits(), 0n, ds), ds, s, k, {==}, no.def(Sp.Program.has(Nt.Home.def{s, k}, Op.Seed.runtime(Ob.Obj, n), Op.Fresh(~Tune.limits(), 0n, ds), ds), n, ds, s, k, e, {==}))

def log.linked(+st: En.Engine, +s: Nt.Side, +k: List<&2, Word(8n)>, e: {En.Engine.is_plain(st) == False{} : Bool}) -> {Maybe.map(&2, Wk.Out<Ob.Obj>, Log(), o => Wk.Out.log(Ob.Obj, o), En.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, k), s)) == En.Engine.log(st, s, k) : Maybe<&2, Log()>}:
  %Equal.sym(Bool, En.Engine.is_plain(st), False{}, e) : {Maybe.map(&2, Wk.Out<Ob.Obj>, Log(), o => Wk.Out.log(Ob.Obj, o), En.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, k), s)) == Co.Engine.log.of(Ob.Obj, Ob.Obj, Lk.Linked, _, s, k, st) : Maybe<&2, Log()>}
  {==}

def log.plain(+st: En.Engine, +s: Nt.Side, +k: List<&2, Word(8n)>, e: {En.Engine.is_plain(st) == True{} : Bool}) -> {Maybe.map(&2, Bk.Def, Log(), d => None{}, Ag.Def.at(Ob.Obj, Ob.Obj, Lk.Linked, st, k)) == En.Engine.log(st, s, k) : Maybe<&2, Log()>}:
  %Equal.sym(Bool, En.Engine.is_plain(st), True{}, e) : {Maybe.map(&2, Bk.Def, Log(), d => None{}, Ag.Def.at(Ob.Obj, Ob.Obj, Lk.Linked, st, k)) == Co.Engine.log.of(Ob.Obj, Ob.Obj, Lk.Linked, _, s, k, st) : Maybe<&2, Log()>}
  {==}

# whether the program fits, as the law asks it
def Kn(fits: Bool, +n: Op.Seed<Ob.Obj>, +ds: Sp.Book()) -> Bd.Known:
  Sp.Used.if(fits, Op.Seed.fuel(Ob.Obj, n), ds)

def kn.true(+n: Op.Seed<Ob.Obj>, +ds: Sp.Book()) -> {Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds) == Kn(True{}, n, ds) : Bd.Known}:
  {==}

def kn.false(+n: Op.Seed<Ob.Obj>, +ds: Sp.Book()) -> {Op.Fresh(~Tune.limits(), 0n, ds) == Kn(False{}, n, ds) : Bd.Known}:
  {==}

def true.linked(+st: En.Engine, +n: Op.Seed<Ob.Obj>, +ds: Sp.Book(), r: Keeps(True{}, st, n, ds)) -> {En.Engine.is_plain(st) == False{} : Bool}:
  (a, _) = r
  a

def true.calm(+st: En.Engine, +n: Op.Seed<Ob.Obj>, +ds: Sp.Book(), r: Keeps(True{}, st, n, ds)) -> Calm(st):
  (_, (a, _)) = r
  a

def true.stay(+st: En.Engine, +n: Op.Seed<Ob.Obj>, +ds: Sp.Book(), r: Keeps(True{}, st, n, ds)) -> La.Stay(~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Bui.Obj.homes, ~En.Obj.names, La.Fresh.homes(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds), En.Engine.last(st), st):
  (_, (_, a)) = r
  a

def true.tells(+n: Op.Seed<Ob.Obj>, +g: Op.Ops(Ob.Obj, Lk.Linked), +ds: Sp.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, same: Op.Same(Ob.Obj, Lk.Linked, ds, g),
  +r: Keeps(True{}, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), n, ds)) ->
  Sp.Tells(Says(En.Engine.log(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), s, k)), Op.Seed.runtime(Ob.Obj, n), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds), ds, s, k):
  +st = Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n)
  %log.linked(st, s, k, true.linked(st, n, ds, r)) : Sp.Tells(Says(_), Op.Seed.runtime(Ob.Obj, n), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds), ds, s, k)
  linked.tells(En.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk.Linked, st, k), s), n, g, ds, s, k, same, true.calm(st, n, ds, r), true.stay(st, n, ds, r), {==}, Oj.objects.ok(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n, k, s))

def keeps.tells(fits: Bool, +n: Op.Seed<Ob.Obj>, +g: Op.Ops(Ob.Obj, Lk.Linked), +ds: Sp.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, side: {Side(s) == True{} : Bool}, +same: Op.Same(Ob.Obj, Lk.Linked, ds, g), r: Keeps(fits, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), n, ds)) ->
  Sp.Tells(Says(En.Engine.log(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), s, k)), Op.Seed.runtime(Ob.Obj, n), Kn(fits, n, ds), ds, s, k):
  match fits:
    case True{}:
      %kn.true(n, ds) : Sp.Tells(Says(En.Engine.log(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), s, k)), Op.Seed.runtime(Ob.Obj, n), _, ds, s, k)
      true.tells(n, g, ds, s, k, same, r)
    case False{}:
      +st = Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n)
      %kn.false(n, ds) : Sp.Tells(Says(En.Engine.log(st, s, k)), Op.Seed.runtime(Ob.Obj, n), _, ds, s, k)
      %log.plain(st, s, k, r) : Sp.Tells(Says(_), Op.Seed.runtime(Ob.Obj, n), Op.Fresh(~Tune.limits(), 0n, ds), ds, s, k)
      %Equal.sym(Maybe<&2, Bk.Def>, Ag.Def.at(Ob.Obj, Ob.Obj, Lk.Linked, st, k), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), La.the_defs(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, n, g, ds, same, k)) : Sp.Tells(Says(Maybe.map(&2, Bk.Def, Log(), d => None{}, _)), Op.Seed.runtime(Ob.Obj, n), Op.Fresh(~Tune.limits(), 0n, ds), ds, s, k)
      plain.tells(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), n, ds, s, k, side, {==})

# FACT: what the engine says after a compile of the book ds
def tells(+st: En.Engine, +n: Op.Seed<Ob.Obj>, +ds: Sp.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, side: {Side(s) == True{} : Bool}, h: Has(st, n, ds)) -> Sp.Tells(Says(En.Engine.log(st, s, k)), Op.Seed.runtime(Ob.Obj, n), Kn(Maybe.is_some(&2, Sp.Bytes(), Bui.Book.module(Op.Seed.runtime(Ob.Obj, n), Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds))), n, ds), ds, s, k):
  (+g, x) = h
  (+e, y) = x
  (same, r) = y
  %Equal.sym(En.Engine, st, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, g, n), e) : Sp.Tells(Says(En.Engine.log(_, s, k)), Op.Seed.runtime(Ob.Obj, n), Kn(Maybe.is_some(&2, Sp.Bytes(), Bui.Book.module(Op.Seed.runtime(Ob.Obj, n), Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds))), n, ds), ds, s, k)
  keeps.tells(Maybe.is_some(&2, Sp.Bytes(), Bui.Book.module(Op.Seed.runtime(Ob.Obj, n), Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds))), n, g, ds, s, k, side, same, (%e : Keeps(Maybe.is_some(&2, Sp.Bytes(), Bui.Book.module(Op.Seed.runtime(Ob.Obj, n), Bd.Defs.of(ds), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ob.Obj, n), ds))), _, n, ds); r))
