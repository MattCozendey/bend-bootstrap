# The compiler for many lanes, with no premise about its program
# ==============================================================
#
# lanes_made_runs.bend and lanes_loaded.bend ask that the source of each program of the book is valid. lanes_valid.bend says so for each program that Flow takes and whose functions have names of their own.
# The builder gives the first (../../../../Compiler/Drive/proofs/prog_whole.bend, for books below its number of nodes) and the linker tests the second. So here that premise is gone.

import Base
import ../../tuning.bend as Tune
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../../../Compiler/Build/program.bend as Bp
import ../../../../Compiler/Drive/proofs/prog_whole.bend as Ph
import ../../../../Compiler/Select/proofs/better.bend as Bt
import ../../../../Compiler/Select/proofs/valid.bend as V
import ../../Model/impl.bend as Sv
import ../../Machine/proofs/host/model.bend as Md
import ../../Code/impl.bend as Cd
import ../../Link/spec.bend as Ls
import ../../Link/proofs/rel.bend as Re
import ../../Link/proofs/layout.bend as Ly
import ../../Link/proofs/fronts.bend as Fr
import ../../Link/proofs/nums.bend as Nu
import ../../Link/proofs/valid.bend as Va
import ../../Link/proofs/boot_line.bend as Ln
import ../group.bend as Bg
import ./lanes_front.bend as Lf
import ./lanes_marks_host.bend as Ho
import ./lanes_linked.bend as Lk2
import ./lanes_session.bend as Se
import ./lanes_loaded.bend as Ld
import ./lanes_made_runs.bend as Mr
import ./lanes_valid.bend as Vl

# the book is below the number of nodes that the builder's law speaks of
def Small(+ds: List<&2, Bk.Def>) -> Data:
  {Nat.is_lt(Bp.Book.nodes(ds), U32.to_nat(33554432)) == True{} : Bool}

# Names
# -----

# LEMMA: the functions of the source have names of their own
def distinct(+c: Rp.Source, +bs: List<&2, Cd.Body>, +forks: Bool, +ms: Re.Marks(), +o: Se.Of(c, bs, forks, ms), d: Nu.DistinctKeys(Lk2.All(bs, forks))) -> Nu.DistinctKeys(Ls.Source.bodies(c)):
  +nn = Lk2.Nums(bs, forks, ms)
  +hs = Ly.Source.here(nn, c)
  +ss = Ls.Source.bodies(c)
  Fr.same.distinct(hs, ss, Fr.subs.same(hs, ss, nn, Fr.source.subs(c, nn, nn)), Fr.same.distinct(bs, hs, Fr.subs.same(bs, hs, nn, Fr.fronts.subs(hs, bs, nn, nn, o)), Se.distinct.of(Bg.Collects.body(), Lk2.Boot(Lk2.Top(bs), forks), Lk2.Turn(), bs, d)))

def names.code(+c: Rp.Source, +bs: List<&2, Cd.Body>, +forks: Bool, +ms: Re.Marks(), +code: List<&2, U32>, +o: Se.Of(c, bs, forks, ms), x: Lk2.Fits(bs, forks, code)) -> Nu.DistinctKeys(Ls.Source.bodies(c)):
  (_, (_, (d, _))) = x
  distinct(c, bs, forks, ms, o, d)

# Validity
# --------

def is_ok(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +small: Small(ds), +ok: Bp.Homes.are_ok(~Tune.limits(), n, ds, hs)) -> {Fs.Prog.is_ok(Fs.Prog{Ld.St(n, ds), Ld.Ps(n, ds, hs)}) == True{} : Bool}:
  Bt.ok(~Tune.limits(), Bp.Book.prog(~Tune.limits(), n, ds, hs), Ph.law.of(~Tune.limits(), n, ds, small, hs, ok))

def valid.ok(+st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +i: {Fs.Prog.is_ok(Fs.Prog{st, ps}) == True{} : Bool}, d: Nu.DistinctKeys(Ls.Source.bodies(Vl.Src(st, ps)))) -> {Va.Program.is_valid(True{}, Rp.Source.program(~Tune.layout(), Vl.Src(st, ps)), V.Depths()) == True{} : Bool}:
  +all = Fs.Prog.blocks(Fs.Prog{st, ps})
  +a = Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())
  +b = Fs.Parts.are_named(ps)
  +s = Fs.Block.takes(Fl.Block.find(all, Nt.Fn.rt{Fs.Prog.start()}), 1n)
  +j = Fs.Blocks.are_ok(List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps)), all)
  +i1 = K.and.l(a && b && s, j, i)
  +i2 = K.and.l(a && b, s, i1)
  Vl.valid(st, ps, ((K.and.l(a, b, i2), K.and.r(a, b, i2)), K.and.r(a && b && s, j, i)), K.and.r(a && b, s, i1), d)

# LEMMA: the source of the program hs of the book is valid, when the compiler makes code of it
def valid(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +small: Small(ds), +ok: Bp.Homes.are_ok(~Tune.limits(), n, ds, hs), +bs: List<&2, Cd.Body>, +forks: Bool, +ms: Re.Marks(), +code: List<&2, U32>, +o: Se.Of(Ld.Src(n, ds, hs), bs, forks, ms), +e: Lk2.Coded(bs, forks, code)) ->
  {Va.Program.is_valid(True{}, Se.Prog(Ld.Src(n, ds, hs)), V.Depths()) == True{} : Bool}:
  valid.ok(Ld.St(n, ds), Ld.Ps(n, ds, hs), is_ok(n, ds, hs, small, ok), names.code(Ld.Src(n, ds, hs), bs, forks, ms, code, o, Lk2.code.is(bs, forks, code, e)))

# The program with many lanes
# ---------------------------

def whole.of(+n: Nat, +ds: List<&2, Bk.Def>, +small: Small(ds), +code: List<&2, U32>, +nf: Nat, +rounds: List<&2, Sv.Spirv.Round>, +grows: Ln.Grants(), +i: Re.Bs(), +qs: Md.Bytes(), +most: U32, +hm: {U32.is_lt(most, 65536) == True{} : Bool}, +e: Lk2.Coded(Ld.Got(n, ds), True{}, code),
  w: Lf.Linked(Mr.Rts(), n, ds, Lk2.Places(Ld.Got(n, ds), True{}), Lk2.Labels(Ld.Got(n, ds), True{}), Nt.Fn.rt{0n})) -> Ld.Whole(n, ds, code, nf, rounds, grows, i, qs, most):
  (+hs, (+ok, f)) = w
  +o = {Ld.of(n, ds, hs, Mr.of(Mr.Rts(), n, ds, hs, True{}, Lf.runtime.of(Bg.Layout()), ok, f)) : Se.Of(Ld.Src(n, ds, hs), Ld.Got(n, ds), True{}, Ld.There(Ld.MarksOf(n, ds, hs)))}
  Ld.whole.at(n, ds, hs, V.Depths(), code, nf, rounds, grows, i, qs, most, ok, valid(n, ds, hs, small, ok, Ld.Got(n, ds), True{}, Ld.There(Ld.MarksOf(n, ds, hs)), code, o, e), hm, e, (Ld.Got(n, ds), ((e, o), (({==}, {==}), ({==}, {==})))), o)

# LAW: the code that the compiler for many lanes makes of a book is that of a program hs of this book (Linked), each memory that has it has this program (Loaded), and on one lane it comes to its first turn, or has no memory
# for its start, and then does what hs says in Native (Runs).
# small: the size of a book that the builder's law speaks of. most: the pages that the host allows
def whole(+n: Nat, +ds: List<&2, Bk.Def>, +small: Small(ds), +code: List<&2, U32>, +nf: Nat, +rounds: List<&2, Sv.Spirv.Round>, +grows: Ln.Grants(), +i: Re.Bs(), +qs: Md.Bytes(), +most: U32, +hm: {U32.is_lt(most, 65536) == True{} : Bool}, +e: Lk2.Coded(Ld.Got(n, ds), True{}, code)) ->
  Ld.Whole(n, ds, code, nf, rounds, grows, i, qs, most):
  whole.of(n, ds, small, code, nf, rounds, grows, i, qs, most, hm, e, Lf.linked(Mr.Rts(), n, ds, Lk2.Places(Ld.Got(n, ds), True{}), Lk2.Labels(Ld.Got(n, ds), True{}), Nt.Fn.rt{0n}, Lf.runtime.of(Bg.Layout())))

# With and without many lanes
# ---------------------------

def of.src(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +forks: Bool, +ms: Re.Marks(), h: Se.Of(Lf.Source(Mr.Rts(), n, ds, hs), Ld.Got(n, ds), forks, ms)) -> Se.Of(Ld.Src(n, ds, hs), Ld.Got(n, ds), forks, ms):
  %Ld.source(n, ds, hs) : Se.Of(_, Ld.Got(n, ds), forks, ms)
  h

def valid.src(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, h: {Va.Program.is_valid(True{}, Se.Prog(Ld.Src(n, ds, hs)), V.Depths()) == True{} : Bool}) -> {Va.Program.is_valid(True{}, Se.Prog(Lf.Source(Mr.Rts(), n, ds, hs)), V.Depths()) == True{} : Bool}:
  %Equal.sym(Rp.Source, Lf.Source(Mr.Rts(), n, ds, hs), Ld.Src(n, ds, hs), Ld.source(n, ds, hs)) : {Va.Program.is_valid(True{}, Se.Prog(_), V.Depths()) == True{} : Bool}
  h

def made.of(+n: Nat, +ds: List<&2, Bk.Def>, +small: Small(ds), +forks: Bool, +code: List<&2, U32>, +nf: Nat, +rounds: List<&2, Sv.Spirv.Round>, +grows: Ln.Grants(), +i: Re.Bs(), +qs: Md.Bytes(), +most: U32, +hm: {U32.is_lt(most, 65536) == True{} : Bool}, +e: Lk2.Coded(Ld.Got(n, ds), forks, code),
  w: Lf.Linked(Mr.Rts(), n, ds, Lk2.Places(Ld.Got(n, ds), forks), Lk2.Labels(Ld.Got(n, ds), forks), Nt.Fn.rt{0n})) -> Mr.Does(Mr.Rts(), n, ds, forks, code, nf, rounds, grows, i, qs, most):
  (+hs, (+ok, f)) = w
  +c = Lf.Source(Mr.Rts(), n, ds, hs)
  +ms = Mr.Marks(Mr.Rts(), n, ds, hs)
  +hh = Ho.homes(Lf.Plain(Mr.Rts(), n, ds, hs))
  +o = {Mr.of(Mr.Rts(), n, ds, hs, forks, Lf.runtime.of(Bg.Layout()), ok, f) : Se.Of(c, Ld.Got(n, ds), forks, ms)}
  (hs, (ok, Se.runs(c, V.Depths(), Ld.Got(n, ds), forks, ms, nf, rounds, grows, i, qs, most, code, hh, hm,
    Mr.valid.host(Se.Prog(c), V.Depths(), ms, hh, valid.src(n, ds, hs, valid(n, ds, hs, small, ok, Ld.Got(n, ds), forks, ms, code, of.src(n, ds, hs, forks, ms, o), e))), o, e)))

# LAW: `made` of lanes_made_runs.bend without its premise Valid: also for a program that gets the machine for one lane
def made(+n: Nat, +ds: List<&2, Bk.Def>, +small: Small(ds), +code: List<&2, U32>, +nf: Nat, +rounds: List<&2, Sv.Spirv.Round>, +grows: Ln.Grants(), +i: Re.Bs(), +qs: Md.Bytes(), +most: U32, +hm: {U32.is_lt(most, 65536) == True{} : Bool}, +e: Lk2.Coded(Ld.Got(n, ds), Mr.Many(Mr.Rts(), n, ds), code)) ->
  Mr.Does(Mr.Rts(), n, ds, Mr.Many(Mr.Rts(), n, ds), code, nf, rounds, grows, i, qs, most):
  +forks = Mr.Many(Mr.Rts(), n, ds)
  made.of(n, ds, small, forks, code, nf, rounds, grows, i, qs, most, hm, e, Lf.linked(Mr.Rts(), n, ds, Lk2.Places(Ld.Got(n, ds), forks), Lk2.Labels(Ld.Got(n, ds), forks), Nt.Fn.rt{0n}, Lf.runtime.of(Bg.Layout())))
