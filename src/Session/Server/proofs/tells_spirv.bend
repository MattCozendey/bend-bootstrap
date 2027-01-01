# The SPIR-V compile server: what its engine knows of a side
# ==========================================================
#
# After a compile the engine has the objects of the whole program, and each one is that of a fresh compile, with its log. So it
# knows a log, or the program has no such side (tells). Whether it has the program with the optimizer is what the linker says
# (S6 of Targets/Spirv/Link/proofs/border_laws.bend).

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Drive/impl.bend as Dr
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Incremental/Engine/core.bend as Co
import ../../../Incremental/Engine/spirv.bend as Es
import ../../../Incremental/Engine/proofs/ops.bend as Op
import ../../../Incremental/Engine/proofs/turns.bend as Tn
import ../../../Incremental/Engine/proofs/laws.bend as La
import ../../../Incremental/Engine/proofs/any.bend as An
import ../../../Incremental/Engine/proofs/again.bend as Ag
import ../../../Incremental/Engine/proofs/session.bend as Se
import ../../../Incremental/Engine/proofs/tab_history.bend as Hi
import ../../../Incremental/Engine/proofs/tab_objects.bend as Oj
import ../../../Incremental/Engine/proofs/tab_laws.bend as Tl
import ../../../Incremental/Engine/proofs/prog_one.bend as Po
import ../../../Incremental/Engine/proofs/prog_held.bend as Ph
import ../../../Incremental/Engine/proofs/spirv_after.bend as Wf
import ../../../Incremental/Engine/proofs/host_spirv.bend as He
import ../../../Targets/shared/log.bend as Logs
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/shared/walk.bend as Wk
import ../../../Targets/shared/proofs/log.bend as Lgp
import ../../../Targets/shared/proofs/registry.bend as Rg
import ../../../Targets/shared/proofs/turns.bend as Tu
import ../../../Targets/Spirv/tuning.bend as Tune
import ../../../Targets/Spirv/Build/impl.bend as C
import ../../../Targets/Spirv/Link/edit.bend as Ed
import ../../../Targets/Spirv/Link/proofs/border.bend as Bo
import ../../../Targets/Spirv/Link/proofs/border_laws.bend as Bw
import ../core.bend as Sc
import ../contract.bend as G
import ./spirv_words.bend as W
import ./logs_spirv.bend as Lg
import ../../../Incremental/Engine/proofs/facts_spirv.bend as Fs

# the program of the def k has the log lg, or no such side
def Tells(+r: G.Bytes(), rt: Ed.Runtime, +kn: Bd.Known, +ds: G.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>) -> Data:
  Either<&2, &2,
    Sigma<&2, &2, Bk.Def, d => Sigma<&2, &2, {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == Some{d} : Maybe<&2, Bk.Def>}, _ =>
      Sigma<&2, &2, Maybe<&2, List<&2, Dr.Choice>>, lg =>
        Sigma<&2, &2, Logs.Log.Perm(Wk.Out.log(Es.Obj(), Wk.Known.out(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, kn, s, d)), lg), _ =>
          Sigma<&2, &2, {Logs.Known.replay(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, Bd.Known.of(~Tune.limits(), 0n, ds), s, lg, d) ==
              Some{Wk.Out.obj(Es.Obj(), Wk.Known.out(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, kn, s, d))} : Maybe<&2, Es.Obj()>}, _ =>
            {r == W.Reply.put(Sc.Reply.log{lg}) : G.Bytes()}>>>>>,
    Sigma<&2, &2, {r == W.Reply.put(Sc.Reply.unknown{}) : G.Bytes()}, _ => {W.Program.has(Nt.Home.def{s, k}, rt, kn, ds) == False{} : Bool}>>

def Last(+pl: Bool, +la: Co.Last<Es.Obj(), Ed.Linked>, +g: He.Ops()) -> He.Ops():
  Con{Op.Op.last{pl, la}, g}

# whether the program with the optimizer fits
def Fit(+o: Bd.Own, +f: Nat, +ds: G.Book()) -> Bool:
  Maybe.is_some(&2, He.Bytes(), He.Fast(He.Funs(o, Bd.Defs.of(ds), He.Known.of(f, ds))))

# FACT: the linker says it
def fit.is(+o: Bd.Own, +f: Nat, +ds: G.Book(), +t: Bo.Turn(), +us: He.Turns(), +ok: Bool, eo: {ok == Tu.Out.fits(Ed.Linked, Ed.Patch, He.Out(t, us, Bo.Own(o))) : Bool}, asked: Bo.Asked(t, us, Bo.Own(o)), r: He.Right(us, Bo.Own(o)),
  er: {Tn.Turn.runtime(Ed.Runtime, Es.Obj(), t) == La.Start(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Runtime.with, Bo.Own(o), f, ds) : Ed.Runtime}, eh: {Tn.Turns.homes(Ed.Runtime, Es.Obj(), Con{t, us}) == He.Homes(Bo.Own(o), f, ds) : Rg.Reg(Es.Obj())}, s6: Bw.S6()) ->
  {Fit(o, f, ds) == ok : Bool}:
  +fe = He.First(o, f, ds)
  +ef = {(%Equal.sym(Ed.Runtime, Tn.Turn.runtime(Ed.Runtime, Es.Obj(), t), La.Start(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Runtime.with, Bo.Own(o), f, ds), er) : {Bo.Bodies(fe, _) == He.Funs(o, Bd.Defs.of(ds), He.Known.of(f, ds)) : He.O()}; He.first.funs(o, f, ds)) :
    {Bo.Bodies(fe, Tu.Turn.runtime(Ed.Runtime, He.O(), t)) == He.Funs(o, Bd.Defs.of(ds), He.Known.of(f, ds)) : He.O()}}
  %ef : {Maybe.is_some(&2, He.Bytes(), He.Fast(_)) == ok : Bool}
  %Equal.sym(Bool, ok, Tu.Out.fits(Ed.Linked, Ed.Patch, Bo.Out(t, us, Bo.Own(o))), (%He.out.is(t, us, Bo.Own(o)) : {ok == Tu.Out.fits(Ed.Linked, Ed.Patch, _) : Bool}; eo)) :
    {Maybe.is_some(&2, He.Bytes(), He.Fast(Bo.Bodies(fe, Tu.Turn.runtime(Ed.Runtime, He.O(), t)))) == _ : Bool}
  Equal.sym(Bool, Tu.Out.fits(Ed.Linked, Ed.Patch, Bo.Out(t, us, Bo.Own(o))), Maybe.is_some(&2, He.Bytes(), He.Fast(Bo.Bodies(fe, Tu.Turn.runtime(Ed.Runtime, He.O(), t)))),
    s6(o, t, us, fe, He.right.is(us, Bo.Own(o), r), asked, He.first.fresh(o, f, ds, Con{t, us}, eh)))

def Calm(st: Es.Engine()) -> Data:
  {Co.Last.changes(Es.Obj(), Ed.Linked, Co.Engine.last(Ed.Runtime, Es.Obj(), Ed.Linked, st)) == Co.Picked.empty() : Co.Picked}

def with.last(st: Es.Engine(), -la: Co.Last<Es.Obj(), Ed.Linked>) -> {Co.Engine.last(Ed.Runtime, Es.Obj(), Ed.Linked, Co.Engine.with(Ed.Runtime, Es.Obj(), Ed.Linked, st, la)) == la : Co.Last<Es.Obj(), Ed.Linked>}:
  match st:
    case Co.Engine{_, _, _, _, _, _, _, _, _}:
      {==}

def try.quiet(+st: Es.Engine()) -> An.Quiet(Ed.Runtime, Es.Obj(), Ed.Linked, Ed.Patch, Wf.try(st)):
  An.try.quiet(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~Ed.Patch, ~C.Obj.of, ~C.Bodies.homes, ~Es.Obj.names, ~Ed.Runtime.with, ~Ed.Runtime.homes, ~Es.Link.none, ~Es.Link.step, st)

def Keeps(fits: Bool, +st: Es.Engine(), +n: Op.Seed<Ed.Runtime>, +ds: G.Book()) -> Data:
  match fits:
    case True{}:
      K.P2({Co.Engine.is_plain(Ed.Runtime, Es.Obj(), Ed.Linked, st) == False{} : Bool}, K.P2({Co.Last.changes(Es.Obj(), Ed.Linked, Co.Engine.last(Ed.Runtime, Es.Obj(), Ed.Linked, st)) == Co.Picked.empty() : Co.Picked}, La.Stay(~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Bodies.homes, ~Es.Obj.names, La.Fresh.homes(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~C.Obj.of, ~C.Bodies.homes, ~Ed.Runtime.homes, ~Ed.Runtime.with, Op.Seed.runtime(Ed.Runtime, n), Op.Seed.fuel(Ed.Runtime, n), ds), Co.Engine.last(Ed.Runtime, Es.Obj(), Ed.Linked, st), st)))
    case False{}:
      {Co.Engine.is_plain(Ed.Runtime, Es.Obj(), Ed.Linked, st) == True{} : Bool}

def Has(+fit: Bool, +st: Es.Engine(), +n: Op.Seed<Ed.Runtime>, +ds: G.Book()) -> Data:
  Sigma<&2, &2, Op.Ops(Es.Obj(), Ed.Linked), g => K.P2({st == Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, g, n) : Es.Engine()}, K.P2(Op.Same(Es.Obj(), Ed.Linked, ds, g), Keeps(fit, st, n, ds)))>

def linked.last(st: Es.Engine(), -la: Co.Last<Es.Obj(), Ed.Linked>, -pl: Bool) -> {Co.Engine.last(Ed.Runtime, Es.Obj(), Ed.Linked, Co.Engine.linked(Ed.Runtime, Es.Obj(), Ed.Linked, Co.Engine.with(Ed.Runtime, Es.Obj(), Ed.Linked, st, la), pl)) == la : Co.Last<Es.Obj(), Ed.Linked>}:
  match st:
    case Co.Engine{_, _, _, _, _, _, _, _, _}:
      {==}

def linked.plain(st: Es.Engine(), -pl: Bool) -> {Co.Engine.is_plain(Ed.Runtime, Es.Obj(), Ed.Linked, Co.Engine.linked(Ed.Runtime, Es.Obj(), Ed.Linked, st, pl)) == pl : Bool}:
  match st:
    case Co.Engine{_, _, _, _, _, _, Co.Notes{_, _, _, _}, _, _}:
      {==}

def run.last(+b: Bool, +la: Co.Last<Es.Obj(), Ed.Linked>, +g: Op.Ops(Es.Obj(), Ed.Linked), +n: Op.Seed<Ed.Runtime>) -> {Co.Engine.linked(Ed.Runtime, Es.Obj(), Ed.Linked, Co.Engine.with(Ed.Runtime, Es.Obj(), Ed.Linked, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, g, n), la), b) == Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, Last(b, la, g), n) : Es.Engine()}:
  {==}

def true.keeps(+st: Es.Engine(), +n: Op.Seed<Ed.Runtime>, +ds: G.Book(), a: {Co.Engine.is_plain(Ed.Runtime, Es.Obj(), Ed.Linked, st) == False{} : Bool}, r: K.P2({Co.Last.changes(Es.Obj(), Ed.Linked, Co.Engine.last(Ed.Runtime, Es.Obj(), Ed.Linked, st)) == Co.Picked.empty() : Co.Picked}, La.Stay(~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Bodies.homes, ~Es.Obj.names, La.Fresh.homes(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~C.Obj.of, ~C.Bodies.homes, ~Ed.Runtime.homes, ~Ed.Runtime.with, Op.Seed.runtime(Ed.Runtime, n), Op.Seed.fuel(Ed.Runtime, n), ds), Co.Engine.last(Ed.Runtime, Es.Obj(), Ed.Linked, st), st))) -> Keeps(True{}, st, n, ds):
  (a, r)

def true.has(+n: Op.Seed<Ed.Runtime>, +ds: G.Book(), +g: Op.Ops(Es.Obj(), Ed.Linked), +la: Co.Last<Es.Obj(), Ed.Linked>, +t: Tn.Turn(Ed.Runtime, Es.Obj()), +us: Tn.Turns(Ed.Runtime, Es.Obj()), same: Op.Same(Es.Obj(), Ed.Linked, ds, g), +fit: Bool, ef: {fit == True{} : Bool}, eh: {Tn.Turns.homes(Ed.Runtime, Es.Obj(), Con{t, us}) == La.Fresh.homes(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~C.Obj.of, ~C.Bodies.homes, ~Ed.Runtime.homes, ~Ed.Runtime.with, Op.Seed.runtime(Ed.Runtime, n), Op.Seed.fuel(Ed.Runtime, n), ds) : Rg.Reg(Es.Obj())},
  +q: {Co.Last.changes(Es.Obj(), Ed.Linked, la) == Co.Picked.empty() : Co.Picked}, kept: La.Kept(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~Ed.Patch, ~C.Obj.of, ~C.Bodies.homes, ~Es.Obj.names, ~Ed.Runtime.homes, ~Ed.Runtime.with, ~Es.Link.none, ~Es.Link.step, n, Last(False{}, la, g), Con{t, us})) -> Has(fit, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, Last(False{}, la, g), n), n, ds):
  +st = Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, Last(False{}, la, g), n)
  (Last(False{}, la, g), ({==}, (same,
    (%Equal.sym(Bool, fit, True{}, ef) : Keeps(_, st, n, ds);
     true.keeps(st, n, ds, (%run.last(False{}, la, g, n) : {Co.Engine.is_plain(Ed.Runtime, Es.Obj(), Ed.Linked, _) == False{} : Bool}; linked.plain(Co.Engine.with(Ed.Runtime, Es.Obj(), Ed.Linked, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, g, n), la), False{})), ((%run.last(False{}, la, g, n) : {Co.Last.changes(Es.Obj(), Ed.Linked, Co.Engine.last(Ed.Runtime, Es.Obj(), Ed.Linked, _)) == Co.Picked.empty() : Co.Picked};
        %Equal.sym(Co.Last<Es.Obj(), Ed.Linked>, Co.Engine.last(Ed.Runtime, Es.Obj(), Ed.Linked, Co.Engine.linked(Ed.Runtime, Es.Obj(), Ed.Linked, Co.Engine.with(Ed.Runtime, Es.Obj(), Ed.Linked, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, g, n), la), False{})), la, linked.last(Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, g, n), la, False{})) : {Co.Last.changes(Es.Obj(), Ed.Linked, _) == Co.Picked.empty() : Co.Picked}; q),
       (%eh : La.Stay(~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Bodies.homes, ~Es.Obj.names, _, Co.Engine.last(Ed.Runtime, Es.Obj(), Ed.Linked, st), st); Ph.kept.stay(~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~Ed.Patch, ~C.Obj.of, ~C.Bodies.homes, ~Es.Obj.names, ~Ed.Runtime.homes, ~Ed.Runtime.with, ~Es.Link.none, ~Es.Link.step, t, us, Co.Engine.last(Ed.Runtime, Es.Obj(), Ed.Linked, st), st, Op.Seed.runtime(Ed.Runtime, n), kept))))))))

def false.has(+no: Co.Last<Es.Obj(), Ed.Linked>, +n: Op.Seed<Ed.Runtime>, +ds: G.Book(), +g: Op.Ops(Es.Obj(), Ed.Linked), same: Op.Same(Es.Obj(), Ed.Linked, ds, g), +fit: Bool, ef: {fit == False{} : Bool}) -> Has(fit, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, Last(True{}, no, g), n), n, ds):
  +st = Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, Last(True{}, no, g), n)
  (Last(True{}, no, g), ({==}, (same,
    (%Equal.sym(Bool, fit, False{}, ef) : Keeps(_, st, n, ds);
     linked.plain(Co.Engine.with(Ed.Runtime, Es.Obj(), Ed.Linked, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, g, n), no), True{})))))

def calm.with(+st: Es.Engine(), +la: Co.Last<Es.Obj(), Ed.Linked>, h: Calm(Co.Engine.with(Ed.Runtime, Es.Obj(), Ed.Linked, st, la))) -> {Co.Last.changes(Es.Obj(), Ed.Linked, la) == Co.Picked.empty() : Co.Picked}:
  %with.last(st, la) : {Co.Last.changes(Es.Obj(), Ed.Linked, _) == Co.Picked.empty() : Co.Picked}
  h

def engine.of(-qs: List<&2, Ed.Patch>, +st: Es.Engine(), -ok: Bool) -> {st == Wf.Compiled.engine(Co.Compiled{qs, st, ok}) : Es.Engine()}:
  {==}

def when.true(-A: Data, a: La.Unless(Bool.not(True{}), A)) -> A:
  a

def end.false(+qs: List<&2, Ed.Patch>, +st: Es.Engine()) ->
  {Co.Engine.linked(Ed.Runtime, Es.Obj(), Ed.Linked, Co.Engine.with(Ed.Runtime, Es.Obj(), Ed.Linked, st, Co.Last.none(Es.Obj(), Ed.Linked, Es.Link.none(Co.Engine.runtime(Ed.Runtime, Es.Obj(), Ed.Linked, st)))), True{}) == Wf.Compiled.engine(Wf.end(Co.Compiled{qs, st, False{}})) : Es.Engine()}:
  {==}

def quiet.calm(+qs: List<&2, Ed.Patch>, +st: Es.Engine(), +ok: Bool, q: An.Quiet(Ed.Runtime, Es.Obj(), Ed.Linked, Ed.Patch, Co.Compiled{qs, st, ok})) -> Calm(st):
  K.p2.snd(Unit, Calm(st), q)

def end.if(ok: Bool, +fit: Bool, +qs: List<&2, Ed.Patch>, +st: Es.Engine(), +n: Op.Seed<Ed.Runtime>, +ds: G.Book(), +g: He.Ops(), +la: Co.Last<Es.Obj(), Ed.Linked>, +t: Bo.Turn(), +us: He.Turns(), +e1: {st == Co.Engine.with(Ed.Runtime, Es.Obj(), Ed.Linked, Wf.run(g, n), la) : Es.Engine()},
  same: Op.Same(Es.Obj(), Ed.Linked, ds, g), ef: {fit == ok : Bool}, eh: {Tn.Turns.homes(Ed.Runtime, Es.Obj(), Con{t, us}) == He.Homes(Op.Seed.runtime(Ed.Runtime, n), Op.Seed.fuel(Ed.Runtime, n), ds) : Rg.Reg(Es.Obj())},
  kept: La.Unless(Bool.not(ok), Wf.Kept(n, Last(False{}, la, g), Con{t, us})), q: An.Quiet(Ed.Runtime, Es.Obj(), Ed.Linked, Ed.Patch, Co.Compiled{qs, st, ok})) ->
  Has(fit, Wf.Compiled.engine(Wf.end(Co.Compiled{qs, st, ok})), n, ds):
  match ok:
    case True{}:
      +w = Co.Engine.with(Ed.Runtime, Es.Obj(), Ed.Linked, Wf.run(g, n), la)
      %engine.of(qs, Co.Engine.linked(Ed.Runtime, Es.Obj(), Ed.Linked, st, False{}), True{}) : Has(fit, _, n, ds)
      %Equal.sym(Es.Engine(), st, w, e1) : Has(fit, Co.Engine.linked(Ed.Runtime, Es.Obj(), Ed.Linked, _, False{}), n, ds)
      %Equal.sym(Es.Engine(), Co.Engine.linked(Ed.Runtime, Es.Obj(), Ed.Linked, w, False{}), Wf.run(Last(False{}, la, g), n), run.last(False{}, la, g, n)) : Has(fit, _, n, ds)
      true.has(n, ds, g, la, t, us, same, fit, ef, eh, calm.with(Wf.run(g, n), la, (%e1 : Calm(_); quiet.calm(qs, st, True{}, q))), when.true(Wf.Kept(n, Last(False{}, la, g), Con{t, us}), kept))
    case False{}:
      +w = Co.Engine.with(Ed.Runtime, Es.Obj(), Ed.Linked, Wf.run(g, n), la)
      +no = Co.Last.none(Es.Obj(), Ed.Linked, Es.Link.none(Co.Engine.runtime(Ed.Runtime, Es.Obj(), Ed.Linked, st)))
      +v = Co.Engine.with(Ed.Runtime, Es.Obj(), Ed.Linked, Wf.run(g, n), no)
      %end.false(qs, st) : Has(fit, _, n, ds)
      %Equal.sym(Es.Engine(), st, w, e1) : Has(fit, Co.Engine.linked(Ed.Runtime, Es.Obj(), Ed.Linked, Co.Engine.with(Ed.Runtime, Es.Obj(), Ed.Linked, _, no), True{}), n, ds)
      %Equal.sym(Es.Engine(), Co.Engine.with(Ed.Runtime, Es.Obj(), Ed.Linked, w, no), v, Se.with.with(Ed.Runtime, Es.Obj(), Ed.Linked, Wf.run(g, n), la, no)) : Has(fit, Co.Engine.linked(Ed.Runtime, Es.Obj(), Ed.Linked, _, True{}), n, ds)
      %Equal.sym(Es.Engine(), Co.Engine.linked(Ed.Runtime, Es.Obj(), Ed.Linked, v, True{}), Wf.run(Last(True{}, no, g), n), run.last(True{}, no, g, n)) : Has(fit, _, n, ds)
      false.has(no, n, ds, g, same, fit, ef)

def end.has(c: He.Tried(), +o: Bd.Own, +f: Nat, +h: He.Ops(), +ds: G.Book(), +ts: He.Turns(), +same: Op.Same(Es.Obj(), Ed.Linked, ds, h), e: He.Ends(c, He.Seeded(o, f), h, ds, ts), q: An.Quiet(Ed.Runtime, Es.Obj(), Ed.Linked, Ed.Patch, c), s6: Bw.S6()) ->
  Has(Fit(o, f, ds), Wf.Compiled.engine(Wf.end(c)), He.Seeded(o, f), ds):
  match c:
    case Co.Compiled{+qs, +st, +ok}:
      (+g, (+la, (+t, (+us, (+e1, (eb, (_, (_, (eo, (asked, (r, (_, (er, (+eh, (_, kept))))))))))))))) = e
      end.if(ok, Fit(o, f, ds), qs, st, He.Seeded(o, f), ds, g, la, t, us, e1, He.same.book(ds, g, h, eb, same), fit.is(o, f, ds, t, us, ok, eo, asked, r, er, eh, s6), eh, kept, q)

def compile.has(+o: Bd.Own, +f: Nat, +h: He.Ops(), +ds: G.Book(), +ts: He.Turns(), +same: Op.Same(Es.Obj(), Ed.Linked, ds, h), kept: Wf.Kept(He.Seeded(o, f), h, ts), s6: Bw.S6()) -> Has(Fit(o, f, ds), Wf.Compiled.engine(Es.Engine.compile(Wf.run(h, He.Seeded(o, f)))), He.Seeded(o, f), ds):
  +n = He.Seeded(o, f)
  %Wf.compile.is(Wf.run(h, n)) : Has(Fit(o, f, ds), Wf.Compiled.engine(_), n, ds)
  end.has(Wf.try(Wf.run(h, n)), o, f, h, ds, ts, same, He.turned(n, h, ds, ts, same, kept), try.quiet(Wf.run(h, n)), s6)

def Side(s: Nt.Side) -> Bool:
  match s:
    case Nt.Side.tree{}:
      False{}
    case _:
      True{}

def Says(x: Maybe<&2, Maybe<&2, List<&2, Dr.Choice>>>) -> G.Bytes():
  W.Reply.put(W.Reply.of(x))

def Log() -> Data:
  Maybe<&2, List<&2, Dr.Choice>>

def plain.log(s: Nt.Side, +ds: G.Book(), +d: Bk.Def, side: {Side(s) == True{} : Bool}) -> {Wk.Out.log(Es.Obj(), Wk.Known.out(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, Op.Fresh(~Tune.limits(), 0n, ds), s, d)) == None{} : Log()}:
  match s:
    case Nt.Side.call{}:
      {==}
    case Nt.Side.value{}:
      {==}
    case Nt.Side.tree{}:
      K.ff({Wk.Out.log(Es.Obj(), Wk.Known.out(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, Op.Fresh(~Tune.limits(), 0n, ds), Nt.Side.tree{}, d)) == None{} : Log()}, side)

def not.tells(+r: G.Bytes(), -rt: Ed.Runtime, +kn: Bd.Known, +ds: G.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, e: {r == W.Reply.put(Sc.Reply.unknown{}) : G.Bytes()}, h: {W.Program.has(Nt.Home.def{s, k}, rt, kn, ds) == False{} : Bool}) -> Tells(r, rt, kn, ds, s, k):
  Inr{(e, h)}

def fresh.replays(+f: Nat, +ds: G.Book(), +s: Nt.Side, +d: Bk.Def) ->
  {Logs.Known.replay(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, Bd.Known.of(~Tune.limits(), 0n, ds), s, Wk.Out.log(Es.Obj(), Wk.Known.out(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, Op.Fresh(~Tune.limits(), f, ds), s, d)), d) == Some{Wk.Out.obj(Es.Obj(), Wk.Known.out(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, Op.Fresh(~Tune.limits(), f, ds), s, d))} : Maybe<&2, Es.Obj()>}:
  Lgp.fresh.replays(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, f, ds, s, d)

def made.tells(m: Maybe<&2, Bk.Def>, +f: Nat, +ds: G.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, +o: Wk.Out<Es.Obj()>, -rt: Ed.Runtime, em: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == m : Maybe<&2, Bk.Def>}, e: {Some{o} == Wk.Known.made(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, m, Op.Fresh(~Tune.limits(), f, ds), s) : Maybe<&2, Wk.Out<Es.Obj()>>}) ->
  Tells(Says(Some{Wk.Out.log(Es.Obj(), o)}), rt, Op.Fresh(~Tune.limits(), f, ds), ds, s, k):
  match m:
    case Some{+d}:
      %Equal.sym(Wk.Out<Es.Obj()>, o, Wk.Known.out(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, Op.Fresh(~Tune.limits(), f, ds), s, d), K.some.inj(Wk.Out<Es.Obj()>, o, Wk.Known.out(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, Op.Fresh(~Tune.limits(), f, ds), s, d), e)) : Tells(Says(Some{Wk.Out.log(Es.Obj(), _)}), rt, Op.Fresh(~Tune.limits(), f, ds), ds, s, k)
      Inl{(d, (em, (Wk.Out.log(Es.Obj(), Wk.Known.out(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, Op.Fresh(~Tune.limits(), f, ds), s, d)), (Lgp.log_perm_refl(Wk.Out.log(Es.Obj(), Wk.Known.out(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, Op.Fresh(~Tune.limits(), f, ds), s, d))), (fresh.replays(f, ds, s, d), {==})))))}
    case None{}:
      K.none.some(Wk.Out<Es.Obj()>, Tells(Says(Some{Wk.Out.log(Es.Obj(), o)}), rt, Op.Fresh(~Tune.limits(), f, ds), ds, s, k), o, Equal.sym(Maybe<&2, Wk.Out<Es.Obj()>>, Some{o}, None{}, e))

def some.tells(+o: Wk.Out<Es.Obj()>, +n: Op.Seed<Ed.Runtime>, +g: Op.Ops(Es.Obj(), Ed.Linked), +ds: G.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, same: Op.Same(Es.Obj(), Ed.Linked, ds, g), e: {Some{o} == Hi.Made(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, g, n), s, k) : Maybe<&2, Wk.Out<Es.Obj()>>}) ->
  Tells(Says(Some{Wk.Out.log(Es.Obj(), o)}), Op.Seed.runtime(Ed.Runtime, n), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ed.Runtime, n), ds), ds, s, k):
  made.tells(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Op.Seed.fuel(Ed.Runtime, n), ds, s, k, o, Op.Seed.runtime(Ed.Runtime, n), {==}, Equal.trans(Maybe<&2, Wk.Out<Es.Obj()>>, Some{o}, Hi.Made(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, g, n), s, k), Wk.Known.made(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ed.Runtime, n), ds), s), e, Tl.made.fresh(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, n, g, ds, same, s, k)))

def none.object(+g: Op.Ops(Es.Obj(), Ed.Linked), +n: Op.Seed<Ed.Runtime>, +s: Nt.Side, +k: List<&2, Word(8n)>, e: {Co.Entry.out(Es.Obj(), Ag.Entry.at(Ed.Runtime, Es.Obj(), Ed.Linked, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, g, n), k), s) == None{} : Maybe<&2, Wk.Out<Es.Obj()>>}) -> {Co.Engine.object(Ed.Runtime, Es.Obj(), Ed.Linked, Nt.Home.def{s, k}, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, g, n)) == None{} : Maybe<&2, Es.Obj()>}:
  %Equal.sym(Maybe<&2, Wk.Out<Es.Obj()>>, Co.Entry.out(Es.Obj(), Ag.Entry.at(Ed.Runtime, Es.Obj(), Ed.Linked, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, g, n), k), s), None{}, e) : {Maybe.map(&2, Wk.Out<Es.Obj()>, Es.Obj(), o => Wk.Out.obj(Es.Obj(), o), _) == None{} : Maybe<&2, Es.Obj()>}
  {==}

def no.mark(-la: Co.Last<Es.Obj(), Ed.Linked>, +k: List<&2, Word(8n)>, e: {Co.Last.changes(Es.Obj(), Ed.Linked, la) == Co.Picked.empty() : Co.Picked}) -> {Co.Picked.has(Co.Last.changes(Es.Obj(), Ed.Linked, la), k) == False{} : Bool}:
  %Equal.sym(Co.Picked, Co.Last.changes(Es.Obj(), Ed.Linked, la), Co.Picked.empty(), e) : {Co.Picked.has(_, k) == False{} : Bool}
  {==}

def not.has(b: Bool, +n: Op.Seed<Ed.Runtime>, +g: Op.Ops(Es.Obj(), Ed.Linked), +ds: G.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, +e: {Co.Entry.out(Es.Obj(), Ag.Entry.at(Ed.Runtime, Es.Obj(), Ed.Linked, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, g, n), k), s) == None{} : Maybe<&2, Wk.Out<Es.Obj()>>}, +calm: Calm(Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, g, n)),
  +stay: La.Stay(~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Bodies.homes, ~Es.Obj.names, La.Fresh.homes(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~C.Obj.of, ~C.Bodies.homes, ~Ed.Runtime.homes, ~Ed.Runtime.with, Op.Seed.runtime(Ed.Runtime, n), Op.Seed.fuel(Ed.Runtime, n), ds), Co.Engine.last(Ed.Runtime, Es.Obj(), Ed.Linked, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, g, n)), Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, g, n)), eb: {W.Program.has(Nt.Home.def{s, k}, Op.Seed.runtime(Ed.Runtime, n), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ed.Runtime, n), ds), ds) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +h = {Nt.Home.def{s, k} : Nt.Home}
      +st = Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, g, n)
      +la = Co.Engine.last(Ed.Runtime, Es.Obj(), Ed.Linked, st)
      Lg.has.object(n, Op.Seed.fuel(Ed.Runtime, n), ds, h, {True{} == False{} : Bool}, eb, o => i =>
        K.none.some(Es.Obj(), {True{} == False{} : Bool}, o, Equal.trans(Maybe<&2, Es.Obj()>, None{}, Co.Engine.object(Ed.Runtime, Es.Obj(), Ed.Linked, h, st), Some{o}, Equal.sym(Maybe<&2, Es.Obj()>, Co.Engine.object(Ed.Runtime, Es.Obj(), Ed.Linked, h, st), None{}, none.object(g, n, s, k, e)),
          K.p2.fst({Co.Engine.object(Ed.Runtime, Es.Obj(), Ed.Linked, h, st) == Some{o} : Maybe<&2, Es.Obj()>}, {Co.Homes.are_there(Es.Obj(), C.Bodies.homes(o), Co.Last.homes(Es.Obj(), Ed.Linked, la), Co.Engine.defs(Ed.Runtime, Es.Obj(), Ed.Linked, st)) == True{} : Bool}, Ph.stays.quiet(~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Bodies.homes, ~Es.Obj.names, h, o, la, st, no.mark(la, k, calm), Ph.stay.at(~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Bodies.homes, ~Es.Obj.names, La.Fresh.homes(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~C.Obj.of, ~C.Bodies.homes, ~Ed.Runtime.homes, ~Ed.Runtime.with, Op.Seed.runtime(Ed.Runtime, n), Op.Seed.fuel(Ed.Runtime, n), ds), h, o, i, la, st, stay))))))

def some.log(+o: Wk.Out<Es.Obj()>) -> {Some{Wk.Out.log(Es.Obj(), o)} == Maybe.map(&2, Wk.Out<Es.Obj()>, Log(), o => Wk.Out.log(Es.Obj(), o), Some{o}) : Maybe<&2, Log()>}:
  {==}

def linked.tells(x: Maybe<&2, Wk.Out<Es.Obj()>>, +n: Op.Seed<Ed.Runtime>, +g: Op.Ops(Es.Obj(), Ed.Linked), +ds: G.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, same: Op.Same(Es.Obj(), Ed.Linked, ds, g), +calm: Calm(Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, g, n)), +stay: La.Stay(~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Bodies.homes, ~Es.Obj.names, La.Fresh.homes(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~C.Obj.of, ~C.Bodies.homes, ~Ed.Runtime.homes, ~Ed.Runtime.with, Op.Seed.runtime(Ed.Runtime, n), Op.Seed.fuel(Ed.Runtime, n), ds), Co.Engine.last(Ed.Runtime, Es.Obj(), Ed.Linked, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, g, n)), Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, g, n)),
  e: {Co.Entry.out(Es.Obj(), Ag.Entry.at(Ed.Runtime, Es.Obj(), Ed.Linked, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, g, n), k), s) == x : Maybe<&2, Wk.Out<Es.Obj()>>}, r: Oj.Right(~Es.Obj(), ~C.Bodies.homes, x, Hi.Made(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, g, n), s, k), Co.Entry.names(Es.Obj(), Ag.Entry.at(Ed.Runtime, Es.Obj(), Ed.Linked, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, g, n), k)))) ->
  Tells(Says(Maybe.map(&2, Wk.Out<Es.Obj()>, Log(), o => Wk.Out.log(Es.Obj(), o), x)), Op.Seed.runtime(Ed.Runtime, n), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ed.Runtime, n), ds), ds, s, k):
  match x:
    case Some{+o}:
      (a, _) = r
      %some.log(o) : Tells(Says(_), Op.Seed.runtime(Ed.Runtime, n), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ed.Runtime, n), ds), ds, s, k)
      some.tells(o, n, g, ds, s, k, same, a)
    case None{}:
      not.tells(Says(Maybe.map(&2, Wk.Out<Es.Obj()>, Log(), o => Wk.Out.log(Es.Obj(), o), None{})), Op.Seed.runtime(Ed.Runtime, n), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ed.Runtime, n), ds), ds, s, k, {==}, not.has(W.Program.has(Nt.Home.def{s, k}, Op.Seed.runtime(Ed.Runtime, n), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ed.Runtime, n), ds), ds), n, g, ds, s, k, e, calm, stay, {==}))

def no.object(+ds: G.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, e: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == None{} : Maybe<&2, Bk.Def>}) -> {La.Object(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, 0n, ds, Nt.Home.def{s, k}) == None{} : Maybe<&2, Es.Obj()>}:
  %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), None{}, e) : {La.Got.obj(Es.Obj(), Bd.Book, Wk.Got{Wk.Known.made(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, _, Op.Fresh(~Tune.limits(), 0n, ds), s), Op.Fresh.book(~Tune.limits(), 0n, ds)}) == None{} : Maybe<&2, Es.Obj()>}
  {==}

def prog.reached(-g: Rg.Reg(Es.Obj()), -t: Hm.Homes<Wk.Seen<Es.Obj()>>, -ss: List<&2, Nt.Home>, -f: Nat, -ds: G.Book(), p: La.Program(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, ~C.Bodies.homes, ~Es.Obj.names, g, t, ss, f, ds)) -> La.Reached(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, ~C.Bodies.homes, ~Es.Obj.names, g, g, t, ss, f, ds):
  (_, (_, (_, a))) = p
  a

def no.def(b: Bool, +n: Op.Seed<Ed.Runtime>, +ds: G.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, +e: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == None{} : Maybe<&2, Bk.Def>},
  eb: {W.Program.has(Nt.Home.def{s, k}, Op.Seed.runtime(Ed.Runtime, n), Op.Fresh(~Tune.limits(), 0n, ds), ds) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +h = {Nt.Home.def{s, k} : Nt.Home}
      +rt = Op.Seed.runtime(Ed.Runtime, n)
      +g = La.Fresh.homes(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~C.Obj.of, ~C.Bodies.homes, ~Ed.Runtime.homes, ~Ed.Runtime.with, Op.Seed.runtime(Ed.Runtime, n), 0n, ds)
      +t = La.Walk.table(Es.Obj(), Bd.Book, La.Fresh.walk(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~C.Obj.of, ~C.Bodies.homes, ~Ed.Runtime.homes, ~Ed.Runtime.with, rt, 0n, ds))
      +ss = Ed.Runtime.homes(La.Start(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Runtime.with, rt, 0n, ds))
      Lg.has.object(n, 0n, ds, h, {True{} == False{} : Bool}, eb, o => i =>
        K.none.some(Es.Obj(), {True{} == False{} : Bool}, o, Equal.trans(Maybe<&2, Es.Obj()>, None{}, La.Object(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, 0n, ds, h), Some{o}, Equal.sym(Maybe<&2, Es.Obj()>, La.Object(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, 0n, ds, h), None{}, no.object(ds, s, k, e)),
          Po.home.made(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, ~C.Bodies.homes, ~Es.Obj.names, h, o, g, t, ss, 0n, ds, Po.reached.at(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, ~C.Bodies.homes, ~Es.Obj.names, g, h, o, i, g, t, ss, 0n, ds, prog.reached(g, t, ss, 0n, ds, La.the_fresh_program(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Obj.names, ~Ed.Runtime.homes, ~Ed.Runtime.with, ~Es.Link.none, ~Fs.names.found, rt, 0n, ds)))))))

def plain.tells(m: Maybe<&2, Bk.Def>, +n: Op.Seed<Ed.Runtime>, +ds: G.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, side: {Side(s) == True{} : Bool}, +e: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == m : Maybe<&2, Bk.Def>}) ->
  Tells(Says(Maybe.map(&2, Bk.Def, Log(), d => None{}, m)), Op.Seed.runtime(Ed.Runtime, n), Op.Fresh(~Tune.limits(), 0n, ds), ds, s, k):
  match m:
    case Some{+d}:
      +pl = plain.log(s, ds, d, side)
      Inl{(d, (e, (None{}, ((%Equal.sym(Log(), Wk.Out.log(Es.Obj(), Wk.Known.out(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, Op.Fresh(~Tune.limits(), 0n, ds), s, d)), None{}, pl) : Logs.Log.Perm(_, None{}); Unit{}),
        ((%pl : {Logs.Known.replay(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, Bd.Known.of(~Tune.limits(), 0n, ds), s, _, d) == Some{Wk.Out.obj(Es.Obj(), Wk.Known.out(~Tune.limits(), ~Es.Obj(), ~C.Obj.of, Op.Fresh(~Tune.limits(), 0n, ds), s, d))} : Maybe<&2, Es.Obj()>}; fresh.replays(0n, ds, s, d)), {==})))))}
    case None{}:
      not.tells(Says(Maybe.map(&2, Bk.Def, Log(), d => None{}, None{})), Op.Seed.runtime(Ed.Runtime, n), Op.Fresh(~Tune.limits(), 0n, ds), ds, s, k, {==}, no.def(W.Program.has(Nt.Home.def{s, k}, Op.Seed.runtime(Ed.Runtime, n), Op.Fresh(~Tune.limits(), 0n, ds), ds), n, ds, s, k, e, {==}))

def log.linked(+st: Es.Engine(), +s: Nt.Side, +k: List<&2, Word(8n)>, e: {Co.Engine.is_plain(Ed.Runtime, Es.Obj(), Ed.Linked, st) == False{} : Bool}) -> {Maybe.map(&2, Wk.Out<Es.Obj()>, Log(), o => Wk.Out.log(Es.Obj(), o), Co.Entry.out(Es.Obj(), Ag.Entry.at(Ed.Runtime, Es.Obj(), Ed.Linked, st, k), s)) == Es.Engine.log(st, s, k) : Maybe<&2, Log()>}:
  %Equal.sym(Bool, Co.Engine.is_plain(Ed.Runtime, Es.Obj(), Ed.Linked, st), False{}, e) : {Maybe.map(&2, Wk.Out<Es.Obj()>, Log(), o => Wk.Out.log(Es.Obj(), o), Co.Entry.out(Es.Obj(), Ag.Entry.at(Ed.Runtime, Es.Obj(), Ed.Linked, st, k), s)) == Co.Engine.log.of(Ed.Runtime, Es.Obj(), Ed.Linked, _, s, k, st) : Maybe<&2, Log()>}
  {==}

def log.plain(+st: Es.Engine(), +s: Nt.Side, +k: List<&2, Word(8n)>, e: {Co.Engine.is_plain(Ed.Runtime, Es.Obj(), Ed.Linked, st) == True{} : Bool}) -> {Maybe.map(&2, Bk.Def, Log(), d => None{}, Ag.Def.at(Ed.Runtime, Es.Obj(), Ed.Linked, st, k)) == Es.Engine.log(st, s, k) : Maybe<&2, Log()>}:
  %Equal.sym(Bool, Co.Engine.is_plain(Ed.Runtime, Es.Obj(), Ed.Linked, st), True{}, e) : {Maybe.map(&2, Bk.Def, Log(), d => None{}, Ag.Def.at(Ed.Runtime, Es.Obj(), Ed.Linked, st, k)) == Co.Engine.log.of(Ed.Runtime, Es.Obj(), Ed.Linked, _, s, k, st) : Maybe<&2, Log()>}
  {==}

def Kn(fits: Bool, +n: Op.Seed<Ed.Runtime>, +ds: G.Book()) -> Bd.Known:
  G.Used.if(~Tune.limits(), fits, Op.Seed.fuel(Ed.Runtime, n), ds)

def kn.true(+n: Op.Seed<Ed.Runtime>, +ds: G.Book()) -> {Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ed.Runtime, n), ds) == Kn(True{}, n, ds) : Bd.Known}:
  {==}

def kn.false(+n: Op.Seed<Ed.Runtime>, +ds: G.Book()) -> {Op.Fresh(~Tune.limits(), 0n, ds) == Kn(False{}, n, ds) : Bd.Known}:
  {==}

def true.linked(+st: Es.Engine(), +n: Op.Seed<Ed.Runtime>, +ds: G.Book(), r: Keeps(True{}, st, n, ds)) -> {Co.Engine.is_plain(Ed.Runtime, Es.Obj(), Ed.Linked, st) == False{} : Bool}:
  (a, _) = r
  a

def true.calm(+st: Es.Engine(), +n: Op.Seed<Ed.Runtime>, +ds: G.Book(), r: Keeps(True{}, st, n, ds)) -> Calm(st):
  (_, (a, _)) = r
  a

def true.stay(+st: Es.Engine(), +n: Op.Seed<Ed.Runtime>, +ds: G.Book(), r: Keeps(True{}, st, n, ds)) -> La.Stay(~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Bodies.homes, ~Es.Obj.names, La.Fresh.homes(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~C.Obj.of, ~C.Bodies.homes, ~Ed.Runtime.homes, ~Ed.Runtime.with, Op.Seed.runtime(Ed.Runtime, n), Op.Seed.fuel(Ed.Runtime, n), ds), Co.Engine.last(Ed.Runtime, Es.Obj(), Ed.Linked, st), st):
  (_, (_, a)) = r
  a

def true.tells(+n: Op.Seed<Ed.Runtime>, +g: Op.Ops(Es.Obj(), Ed.Linked), +ds: G.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, same: Op.Same(Es.Obj(), Ed.Linked, ds, g),
  +r: Keeps(True{}, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, g, n), n, ds)) ->
  Tells(Says(Es.Engine.log(Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, g, n), s, k)), Op.Seed.runtime(Ed.Runtime, n), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ed.Runtime, n), ds), ds, s, k):
  +st = Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, g, n)
  %log.linked(st, s, k, true.linked(st, n, ds, r)) : Tells(Says(_), Op.Seed.runtime(Ed.Runtime, n), Op.Fresh(~Tune.limits(), Op.Seed.fuel(Ed.Runtime, n), ds), ds, s, k)
  linked.tells(Co.Entry.out(Es.Obj(), Ag.Entry.at(Ed.Runtime, Es.Obj(), Ed.Linked, st, k), s), n, g, ds, s, k, same, true.calm(st, n, ds, r), true.stay(st, n, ds, r), {==}, Oj.objects.ok(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, g, n, k, s))

def keeps.tells(fits: Bool, +n: Op.Seed<Ed.Runtime>, +g: Op.Ops(Es.Obj(), Ed.Linked), +ds: G.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, side: {Side(s) == True{} : Bool}, +same: Op.Same(Es.Obj(), Ed.Linked, ds, g), r: Keeps(fits, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, g, n), n, ds)) ->
  Tells(Says(Es.Engine.log(Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, g, n), s, k)), Op.Seed.runtime(Ed.Runtime, n), Kn(fits, n, ds), ds, s, k):
  match fits:
    case True{}:
      %kn.true(n, ds) : Tells(Says(Es.Engine.log(Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, g, n), s, k)), Op.Seed.runtime(Ed.Runtime, n), _, ds, s, k)
      true.tells(n, g, ds, s, k, same, r)
    case False{}:
      +st = Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, g, n)
      %kn.false(n, ds) : Tells(Says(Es.Engine.log(st, s, k)), Op.Seed.runtime(Ed.Runtime, n), _, ds, s, k)
      %log.plain(st, s, k, r) : Tells(Says(_), Op.Seed.runtime(Ed.Runtime, n), Op.Fresh(~Tune.limits(), 0n, ds), ds, s, k)
      %Equal.sym(Maybe<&2, Bk.Def>, Ag.Def.at(Ed.Runtime, Es.Obj(), Ed.Linked, st, k), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), La.the_defs(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, n, g, ds, same, k)) : Tells(Says(Maybe.map(&2, Bk.Def, Log(), d => None{}, _)), Op.Seed.runtime(Ed.Runtime, n), Op.Fresh(~Tune.limits(), 0n, ds), ds, s, k)
      plain.tells(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), n, ds, s, k, side, {==})

def tells(+fit: Bool, +st: Es.Engine(), +n: Op.Seed<Ed.Runtime>, +ds: G.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, side: {Side(s) == True{} : Bool}, h: Has(fit, st, n, ds)) -> Tells(Says(Es.Engine.log(st, s, k)), Op.Seed.runtime(Ed.Runtime, n), Kn(fit, n, ds), ds, s, k):
  (+g, x) = h
  (+e, y) = x
  (same, r) = y
  %Equal.sym(Es.Engine(), st, Op.run(~Tune.limits(), ~Ed.Runtime, ~Es.Obj(), ~Ed.Linked, ~C.Obj.of, ~C.Bodies.homes, ~Es.Link.none, g, n), e) : Tells(Says(Es.Engine.log(_, s, k)), Op.Seed.runtime(Ed.Runtime, n), Kn(fit, n, ds), ds, s, k)
  keeps.tells(fit, n, g, ds, s, k, side, same, (%e : Keeps(fit, _, n, ds); r))
