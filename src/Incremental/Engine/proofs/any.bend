# The engine, for any target
# ==========================
#
# The target is a parameter here. Bend checks each proof again for each target, so no proof
# compares two steps from a program that it knows, such as the empty one: Bend would run the
# linker of the target on it.

import Base
import ../../../Compiler/shared.bend as Cfg
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Shared/proofs/kit.bend as K
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/shared/walk.bend as Wk
import ../../../Targets/shared/backend.bend as Be
import ../core.bend as Co

# A compile leaves no changes
# ---------------------------

def Calm(-R: Data, -O: Data, -L: Data, st: Co.Engine<R, O, L>) -> Data:
  {Co.Last.changes(O, L, Co.Engine.last(R, O, L, st)) == Co.Picked.empty() : Co.Picked}

# A pair, so that Bend compares the engines as they are written, and does not evaluate them
def Quiet(-R: Data, -O: Data, -L: Data, -P: Data, c: Co.Compiled<R, O, L, P>) -> Data:
  match c:
    case Co.Compiled{_, st, _}:
      K.P2(Unit, Calm(R, O, L, st))

def with.calm(-R: Data, -O: Data, -L: Data, st: Co.Engine<R, O, L>, -l: L, -hs: Hm.Homes<Wk.Seen<O>>, -k: Nat, -ss: List<&2, Nt.Home>, -os: List<&2, Nt.Home>) -> Calm(R, O, L, Co.Engine.with(R, O, L, st, Co.Last{l, hs, k, ss, os, Co.Picked.empty()})):
  match st:
    case Co.Engine{_, _, _, _, _, _, _, _, _}:
      {==}

def of.quiet(-R: Data, -O: Data, -L: Data, -P: Data, lo: Be.LinkOut<L, P>, -hs: Hm.Homes<Wk.Seen<O>>, -k: Nat, -ss: List<&2, Nt.Home>, st: Co.Engine<R, O, L>) -> Quiet(R, O, L, P, Co.Compiled.of(R, O, L, P, lo, hs, k, ss, st)):
  match lo:
    case Be.LinkOut{_, l, os, _}:
      (Unit{}, with.calm(R, O, L, st, l, hs, k, ss, os))

def walked.quiet(~R: Data, ~O: Data, ~L: Data, ~P: Data, ~E: Data, ~edit: Nt.Home -> Maybe<&2, O> -> Maybe<&2, O> -> E, ~link: L -> R -> List<&2, E> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>,
  w: Wk.Walk<Co.Engine<R, O, L>, O>, +l: L, +rt: R, +ss: List<&2, Nt.Home>) -> Quiet(R, O, L, P, Co.Compiled.walked(~R, ~O, ~L, ~P, ~E, ~edit, ~link, w, l, rt, ss)):
  match w:
    case Wk.Walk{_, +hs, +k, +ts, +st}:
      of.quiet(R, O, L, P, link(l, rt, Be.Edits.new(~O, ~E, ~edit, ts, hs, Nil{}), Co.Engine.users(R, O, L, st), Nil{}), hs, k, ss, st)

def fresh.quiet(~limits: Cfg.Limits, ~R: Data, ~O: Data, ~L: Data, ~P: Data, ~E: Data, ~obj_of: List<&2, Nt.Fun> -> O, ~obj_homes: O -> List<&2, Nt.Home>, ~empty: R -> L, ~edit: Nt.Home -> Maybe<&2, O> -> Maybe<&2, O> -> E, ~link: L -> R -> List<&2, E> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>,
  +st: Co.Engine<R, O, L>, +rt: R, +ss: List<&2, Nt.Home>) -> Quiet(R, O, L, P, Co.Compiled.fresh(~limits, ~R, ~O, ~L, ~P, ~E, ~obj_of, ~obj_homes, ~empty, ~edit, ~link, st, rt, ss)):
  walked.quiet(~R, ~O, ~L, ~P, ~E, ~edit, ~link, Wk.Program.walk(~Co.Engine<R, O, L>, ~O, ~obj_homes, ~(s => h => Co.Engine.get(~limits, ~R, ~O, ~L, ~obj_of, ~obj_homes, s, h)), Co.Engine.defs(R, O, L, st), ss, st), empty(rt), rt, ss)

def if.quiet(~limits: Cfg.Limits, ~R: Data, ~O: Data, ~L: Data, ~P: Data, ~E: Data, ~obj_of: List<&2, Nt.Fun> -> O, ~obj_homes: O -> List<&2, Nt.Home>, ~empty: R -> L, ~edit: Nt.Home -> Maybe<&2, O> -> Maybe<&2, O> -> E, ~link: L -> R -> List<&2, E> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>,
  fine: Bool, +ts: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<O>>, +k: Nat, +st: Co.Engine<R, O, L>, +la: Co.Last<O, L>, +rt: R, +ss: List<&2, Nt.Home>) -> Quiet(R, O, L, P, Co.Compiled.if(~limits, ~R, ~O, ~L, ~P, ~E, ~obj_of, ~obj_homes, ~empty, ~edit, ~link, fine, ts, hs, k, st, la, rt, ss)):
  match fine:
    case True{}:
      of.quiet(R, O, L, P, link(Co.Last.linked(O, L, la), rt, Be.Edits.of(~O, ~E, ~Co.Picked, ~edit, ~Co.Picked.has, ts, Co.Last.homes(O, L, la), hs, Co.Last.changes(O, L, la), Nil{}), Co.Engine.users(R, O, L, st), Co.Last.odd(O, L, la)), hs, k, ss, st)
    case False{}:
      fresh.quiet(~limits, ~R, ~O, ~L, ~P, ~E, ~obj_of, ~obj_homes, ~empty, ~edit, ~link, st, rt, ss)

def reach.quiet(~limits: Cfg.Limits, ~R: Data, ~O: Data, ~L: Data, ~P: Data, ~E: Data, ~obj_of: List<&2, Nt.Fun> -> O, ~obj_homes: O -> List<&2, Nt.Home>, ~obj_names: O -> Nt.Home -> Bool, ~empty: R -> L, ~edit: Nt.Home -> Maybe<&2, O> -> Maybe<&2, O> -> E, ~link: L -> R -> List<&2, E> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>,
  r: Wk.Walk<Co.Engine<R, O, L>, O>, +la: Co.Last<O, L>, +rt: R, +ss: List<&2, Nt.Home>) -> Quiet(R, O, L, P, Co.Compiled.reach(~limits, ~R, ~O, ~L, ~P, ~E, ~obj_of, ~obj_homes, ~obj_names, ~empty, ~edit, ~link, r, la, rt, ss)):
  match r:
    case Wk.Walk{_, +ns, +k, +ts, +st}:
      +us = Hm.Homes.once(Be.Names.homes(Co.Picked.names(Co.Last.changes(O, L, la)), ts), Hm.Homes.none(Unit))
      +hs = Co.Homes.renew(~Co.Engine<R, O, L>, ~O, ~(h => s => Co.Engine.object(R, O, L, h, s)), us, ns, st, Co.Last.homes(O, L, la))
      if.quiet(~limits, ~R, ~O, ~L, ~P, ~E, ~obj_of, ~obj_homes, ~empty, ~edit, ~link,
        Co.Homes.are_program(~O, ~obj_homes, ~obj_names, ~Nt.Home.is_eq, us, hs, Co.Last.homes(O, L, la), Co.Last.start(O, L, la), ss, Co.Engine.defs(R, O, L, st), Co.Engine.users(R, O, L, st)), us, hs, k, st, la, rt, ss)

def start.quiet(~limits: Cfg.Limits, ~R: Data, ~O: Data, ~L: Data, ~P: Data, ~E: Data, ~obj_of: List<&2, Nt.Fun> -> O, ~obj_homes: O -> List<&2, Nt.Home>, ~obj_names: O -> Nt.Home -> Bool, ~empty: R -> L, ~edit: Nt.Home -> Maybe<&2, O> -> Maybe<&2, O> -> E, ~link: L -> R -> List<&2, E> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>,
  k: Nat, +st: Co.Engine<R, O, L>, +rt: R, +ss: List<&2, Nt.Home>) -> Quiet(R, O, L, P, Co.Compiled.start(~limits, ~R, ~O, ~L, ~P, ~E, ~obj_of, ~obj_homes, ~obj_names, ~empty, ~edit, ~link, k, st, rt, ss)):
  match k:
    case 0n:
      fresh.quiet(~limits, ~R, ~O, ~L, ~P, ~E, ~obj_of, ~obj_homes, ~empty, ~edit, ~link, st, rt, ss)
    case 1n+_:
      reach.quiet(~limits, ~R, ~O, ~L, ~P, ~E, ~obj_of, ~obj_homes, ~obj_names, ~empty, ~edit, ~link, Co.Engine.reach(~limits, ~R, ~O, ~L, ~obj_of, ~obj_homes, ~obj_names, st, ss), Co.Engine.last(R, O, L, st), rt, ss)

# FACT: a compile ends with a program without changes, whatever the target
def try.quiet(~limits: Cfg.Limits, ~R: Data, ~O: Data, ~L: Data, ~P: Data, ~E: Data, ~obj_of: List<&2, Nt.Fun> -> O, ~obj_homes: O -> List<&2, Nt.Home>, ~obj_names: O -> Nt.Home -> Bool, ~start_rt: R -> List<&2, Nt.Fun> -> R, ~start_homes: R -> List<&2, Nt.Home>, ~empty: R -> L, ~edit: Nt.Home -> Maybe<&2, O> -> Maybe<&2, O> -> E, ~link: L -> R -> List<&2, E> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>,
  +st: Co.Engine<R, O, L>) -> Quiet(R, O, L, P, Co.Engine.try(~limits, ~R, ~O, ~L, ~P, ~E, ~obj_of, ~obj_homes, ~obj_names, ~start_rt, ~start_homes, ~empty, ~edit, ~link, st)):
  +rt = start_rt(Co.Engine.runtime(R, O, L, st), Bd.Start.funs(Co.Engine.known(R, O, L, st)))
  start.quiet(~limits, ~R, ~O, ~L, ~P, ~E, ~obj_of, ~obj_homes, ~obj_names, ~empty, ~edit, ~link, Co.Last.rank(O, L, Co.Engine.last(R, O, L, st)), st, rt, start_homes(rt))
