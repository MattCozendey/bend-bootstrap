# Drive: what the defs with the limit Dr.Abs.fuel are
# ===================================================
#
# The limit is a large number, and to compare a term that hides it with one that shows it
# takes the checker about a second. So each such equation is here once, and the proofs
# rewrite with it.

import Base
import ../../shared.bend as Cfg
import ../../Code/impl.bend as Cd
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./tab_spec.bend as T

def atoms.is(~limits: Cfg.Limits, +t: Dr.Tab, +e: List<&2, Dr.Sym>) -> {Dr.Env.atoms(~limits, t, e) == List.reverse(&2, Fl.Atom, Dr.AbsSyms.atoms(Dr.Abs.syms(~limits, Cfg.limit(~Dr.Abs.fuel(limits)), t, False{}, e, Dr.Abs.start()))) : List<&2, Fl.Atom>}:
  {==}

def kept.is(~limits: Cfg.Limits, +h: Dr.Tpl, +as: List<&2, Fl.Atom>, +t: Dr.Tab, +e: List<&2, Dr.Sym>) -> {T.Made.kept(~limits, Dr.Made.ok{h, as}, t, e) == T.Kept.if(Dr.Atoms.within(Dr.Tpl.env(h, as), Dr.Env.atoms(~limits, t, e)), Dr.Made.ok{h, as}) : Dr.Made}:
  {==}

def keeps.is(~limits: Cfg.Limits, +e: List<&2, Dr.Sym>, +t: Dr.Tab, +as: List<&2, Fl.Atom>) -> {Dr.St.keeps.of(~limits, Some{e}, t, as) == Dr.Atoms.within(as, Dr.Env.atoms(~limits, t, e)) : Bool}:
  {==}

def go.is(~limits: Cfg.Limits, +t: Dr.Tab, +w: Fl.Way, +b: Dr.Abs, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +sl: Bool) ->
  {Dr.Go.tpl(~limits, t, w, b, c, e, fs, sl) == Dr.Go.made.env(~limits, Dr.Abs.syms(~limits, Cfg.limit(~Dr.Abs.fuel(limits)), t, False{}, e, b), t, w, c, fs, sl) : Dr.Made}:
  {==}

def frs.is(~limits: Cfg.Limits, +t: Dr.Tab, +f: Cd.Code, +vs: List<&2, Dr.Sym>, +mk0: Dr.Mark, +rest: List<&2, Dr.Fr>, +mk: Dr.Mark, +b: Dr.Abs) ->
  {Dr.Abs.frs(~limits, t, Con{Dr.Fr{f, vs, mk0}, rest}, mk, b) == Dr.AbsFrs.then(Dr.Abs.syms(~limits, Cfg.limit(~Dr.Abs.fuel(limits)), t, False{}, vs, b), f, mk, b2 => Dr.Abs.frs(~limits, t, rest, Dr.Mark.some{}, b2)) : Dr.AbsFrs}:
  {==}

# the template of a state in code
def tpl.is(~limits: Cfg.Limits, +w: Fl.Way, +b: Dr.Abs, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode) ->
  {Dr.St.tpl(~limits, Dr.St{Dr.Run.code{c, e}, fs, t, o}, w, b) == Dr.Go.tpl(~limits, t, w, b, c, e, fs, Dr.Mode.is_slow(o)) : Dr.Made}:
  {==}

# a state ends with values that are there
def tail.is(~limits: Cfg.Limits, +as: List<&2, Fl.Atom>, +u: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +go: Bool, +f: Dr.Fin) ->
  {Dr.St.tail.got(~limits, Dr.Got.ok{as}, Dr.St{u, fs, t, o}, go, f) == Dr.St.end(Dr.Frs.pushes(~limits, Cfg.limit(~Dr.Abs.fuel(limits)), t, Dr.St.is_slow(Dr.St{u, fs, t, o}), fs), go, Dr.St{u, fs, t, o}, Dr.Fin.end(f, as)) : Dr.Act}:
  {==}

# While what a def looks at first is a variable, no comparison reaches the limit
# ------------------------------------------------------------------------------

def made.is(~limits: Cfg.Limits, +s: Dr.St) -> {Dr.St.made(~limits, s) == Dr.St.tpl(~limits, s, Fl.Way.run{}, T.Way.abs(Fl.Way.run{})) : Dr.Made}:
  {==}

def topped.is(~limits: Cfg.Limits, +u: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode) -> {Dr.St.topped(~limits, Dr.St{u, fs, t, o}) == Dr.St{u, Dr.Frs.top(~limits, fs), t, o} : Dr.St}:
  {==}

# with its first frames
def top.is(~limits: Cfg.Limits, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode) ->
  {Dr.St.made(~limits, Dr.St.topped(~limits, Dr.St{Dr.Run.code{c, e}, fs, t, o})) == Dr.Go.tpl(~limits, t, Fl.Way.run{}, T.Way.abs(Fl.Way.run{}), c, e, Dr.Frs.top(~limits, fs), Dr.Mode.is_slow(o)) : Dr.Made}:
  %tpl.is(~limits, Fl.Way.run{}, T.Way.abs(Fl.Way.run{}), c, e, Dr.Frs.top(~limits, fs), t, o) : {Dr.St.made(~limits, Dr.St.topped(~limits, Dr.St{Dr.Run.code{c, e}, fs, t, o})) == _ : Dr.Made}
  %topped.is(~limits, Dr.Run.code{c, e}, fs, t, o) : {Dr.St.made(~limits, Dr.St.topped(~limits, Dr.St{Dr.Run.code{c, e}, fs, t, o})) == Dr.St.tpl(~limits, _, Fl.Way.run{}, T.Way.abs(Fl.Way.run{})) : Dr.Made}
  made.is(~limits, Dr.St.topped(~limits, Dr.St{Dr.Run.code{c, e}, fs, t, o}))

# a state as the block of a frame, with its first i frames
def box.is(~limits: Cfg.Limits, +s: Dr.St, +g: Dr.Tpl, +as: List<&2, Fl.Atom>) ->
  {Dr.St.leave.if(~limits, False{}, s, g, as) == Dr.St.box.of(~limits, Dr.Frs.count(Dr.St.frames(s), False{}, Nat.sub(Cfg.limit(~Dr.Frs.room(limits)), Dr.St.weight(s))), s) : Maybe<&2, Dr.Act>}:
  {==}

def box.of.is(~limits: Cfg.Limits, +i: Nat, +s: Dr.St) -> {Dr.St.box.of(~limits, i, s) == Dr.St.box.made(~limits, Dr.St.tpl(~limits, Dr.St.with(s, List.take(&2, Dr.Fr, Dr.St.frames(s), i)), Fl.Way.frame{}, T.Way.abs(Fl.Way.frame{})), s, i) : Maybe<&2, Dr.Act>}:
  {==}

def with.is(+u: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +i: Nat) -> {Dr.St.with(Dr.St{u, fs, t, o}, List.take(&2, Dr.Fr, Dr.St.frames(Dr.St{u, fs, t, o}), i)) == Dr.St{u, List.take(&2, Dr.Fr, fs, i), t, o} : Dr.St}:
  {==}

def room.is(~limits: Cfg.Limits, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode) ->
  {Dr.Frs.count(Dr.St.frames(Dr.St{Dr.Run.code{c, e}, fs, t, o}), False{}, Nat.sub(Cfg.limit(~Dr.Frs.room(limits)), Dr.St.weight(Dr.St{Dr.Run.code{c, e}, fs, t, o}))) == Dr.Frs.count(fs, False{}, Nat.sub(Cfg.limit(~Dr.Frs.room(limits)), Dr.Syms.weight(e))) : Nat}:
  {==}

def recall.is(~limits: Cfg.Limits, +s: Dr.St, +r: Dr.St, +w: Dr.World) -> {Dr.Recall.of(~limits, True{}, s, r, w) == Dr.Recall.made(~limits, Dr.St.made(~limits, r), s, w) : Dr.Acted}:
  {==}

def join.is(~limits: Cfg.Limits, +as: List<&2, Fl.Atom>, +s: Dr.St, +x: Dr.Sym) -> {Dr.St.join.got(~limits, Dr.Got.ok{as}, s, x) == Dr.St.join.made(~limits, Dr.Frs.tpl(~limits, Dr.St.tab(s), Fl.Way.run{}, Dr.Frs.top(~limits, Dr.St.frames(s)), Dr.St.is_slow(s)), s, x, as) : Dr.Act}:
  {==}

def one.is(~limits: Cfg.Limits, +t: Dr.Tab, +w: Fl.Way, +fs: List<&2, Dr.Fr>, +sl: Bool) -> {Dr.Frs.tpl(~limits, t, w, fs, sl) == Dr.Frs.made(Dr.Abs.frs(~limits, t, fs, Dr.Mark.one{}, Dr.Abs.hole()), w, sl) : Dr.Made}:
  {==}

def push.is(~limits: Cfg.Limits, +m: Nat, +t: Dr.Tab, +sl: Bool, +f: Dr.Fr, +rest: List<&2, Dr.Fr>) ->
  {Dr.Frs.pushes(~limits, 1n+m, t, sl, Con{f, rest}) == Dr.Made.push(Dr.Frs.tpl(~limits, t, Fl.Way.frame{}, List.take(&2, Dr.Fr, Con{f, rest}, Dr.Frs.count(Con{f, rest}, True{}, Cfg.limit(~Dr.Frs.room(limits)))), sl), u => Dr.Frs.pushes(~limits, m, t, sl, List.drop(&2, Dr.Fr, Con{f, rest}, Dr.Frs.count(Con{f, rest}, True{}, Cfg.limit(~Dr.Frs.room(limits)))))) : Dr.Pushes}:
  {==}
