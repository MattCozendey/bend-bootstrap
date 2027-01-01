# lane_paged.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/wide_seen.bend). Made by handover/inside/seen_col.py

import Base
import ./plain_gc_spec.bend as Sp0
import ../../../../../Compiler/Runtime/proofs/lane_paged.bend as Me0
import ../../../../../Compiler/Runtime/proofs/wide_seen.bend as Gv9
import ./plain_lane_pages.bend as Pg0
import ../../../../../Compiler/Runtime/proofs/bulk_pages.bend as Bp
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/lane_pages.bend as Pg
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp

def call(+own9: Gv9.Wide, +n: Nat, +f: Nt.Fn, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +p: Nat, +q: Nat, +le: Sp.Le(p, q), +all: Pg.All(fs), +l: Pg.Full(s, p)) -> Sp.Alt({Sp0.Fn.run(own9, n, f, ws, s, fs) == Nt.Res.wrong{} : Nt.Res}, {Sp0.Fn.run(own9, n, f, ws, Pg.State.paged(s, q), fs) == Pg.Res.paged(Sp0.Fn.run(own9, n, f, ws, s, fs), q) : Nt.Res}):
  +d = Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws))
  Me0.not.wrong(Sp0.Fn.run(own9, n, f, ws, Pg.State.paged(s, q), fs), Sp0.Fn.run(own9, n, f, ws, s, fs), q, p,
    Pg.coded(d, +c => Gv9.Go(own9, n, f, c, ws, Pg.State.paged(s, q), fs), +c => Gv9.Go(own9, n, f, c, ws, s, fs), q, p, Pg.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws), Pg.find(fs, f, all)), +c => +ok =>
      Bp.paged(Gv9.rule(own9), f, ws, s, Nt.Ins.run(n, c, ws, s, fs), Nt.Ins.run(n, c, ws, Pg.State.paged(s, q), fs), +ws2 => +s0 => Gv9.Ins.run(own9, n, c, ws2, s0, fs), +ws2 => +s0 => Gv9.Ins.run(own9, n, c, ws2, s0, fs), p, q, le, l, Pg.run(n, c, ws, s, fs, p, q, le, all, ok, l), +ws2 => +t => +lt => Pg0.run(own9, n, c, ws2, t, fs, p, q, le, all, ok, lt))))
