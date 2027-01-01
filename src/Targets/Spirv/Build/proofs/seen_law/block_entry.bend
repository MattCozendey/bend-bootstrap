# block_entry.bend, for runs that keep the rule Wd of ../kept_here.bend. Made by handover/inside/kept_law.py

import Base
import ../../../../../Compiler/Runtime/proofs/wide_seen.bend as Gv9
import ../../../../shared/roles/proofs/block_entry.bend as Me0
import ./sim_spec.bend as Ss0
import ./sim_block.bend as Bk0
import ../../../../../Compiler/Select/proofs/sim_block.bend as Bk
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss

def trap.at(+own9: Gv9.Wide, +gs: Me0.Funs(), +f: Nt.Fn, +d: Bool, +d2: Bool, +f0: Nt.Fn, +m0: Nat, +c0: Nt.Ins, +vs: Fl.Val, +fs: Me0.Fms(), +no: {Nt.Bool.is_eq(d, d2) == False{} : Bool}, +found: {Nt.Fun.find(gs, f) == Some{Sl.Fun.of(m0, f0, Sl.Fun.words(d2), c0)} : Maybe<&2, Nt.Fun>},
  o: Ss.Go, +n: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, suits: Ss.T(Ss.Go.suits(o, Ss.Call.block{f, Fl.Way.fun{d}, vs, fs})), +len: {Nv.Wds.length(ws) == Sl.Fun.words(d) : Nat}, +nb: {Ck.Is.bulk(f) == False{} : Bool}) -> {Ss0.Go.run(own9, n, o, ws, s, gs) == Nt.Res.trap{} : Nt.Res}:
  match o:
    case Ss.Go.jump{+g}:
      K.ff({Ss0.Go.run(own9, n, Ss.Go.jump{g}, ws, s, gs) == Nt.Res.trap{} : Nt.Res}, suits)
    case Ss.Go.goto{+w0}:
      Bk0.trap.of(own9, m0, n, w0, f, f0, Sl.Fun.words(d2), c0, ws, s, gs, names, found, (%Equal.sym(Nat, Nv.Wds.length(ws), Sl.Fun.words(d), len) : {Nat.is_eq(Sl.Fun.words(d2), _) == False{} : Bool}; Bk.words.not(d, d2, no)), nb)
