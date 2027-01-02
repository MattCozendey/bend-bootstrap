# Drive: what the defs with the limit Dr.Abs.fuel are
# ===================================================
#
# The limit is a large number, and to compare a term that hides it with one that shows it
# takes the checker about a second. So each such equation is here once, and the proofs
# rewrite with it.

import Base
import ../../Code/impl.bend as Cd
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./tab_spec.bend as T
import ./terms.bend as Te


def kept.is(+h: Dr.Tpl, +as: List<&2, Fl.Atom>, +t: Dr.Tab, +e: List<&2, Dr.Sym>) -> {T.Made.kept(Dr.Made.ok{h, as}, t, e) == T.Kept.if(Dr.Atoms.within(Dr.Tpl.env(h, as), Dr.Env.atoms(t, e)), Dr.Made.ok{h, as}) : Dr.Made}:
  {==}

def go.is(+t: Dr.Tab, +w: Fl.Way, +b: Dr.Abs, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +sl: Bool) ->
  {Dr.Go.tpl(t, w, b, c, e, fs, sl) == Dr.Go.made.env(Dr.Abs.syms(Dr.Abs.fuel(), t, False{}, e, b), t, w, c, fs, sl) : Dr.Made}:
  {==}

def frs.is(+t: Dr.Tab, +f: Cd.Code, +vs: List<&2, Dr.Sym>, +mk0: Dr.Mark, +rest: List<&2, Dr.Fr>, +mk: Dr.Mark, +b: Dr.Abs) ->
  {Dr.Abs.frs(t, Con{Dr.Fr{f, vs, mk0}, rest}, mk, b) == Dr.AbsFrs.then(Dr.Abs.syms(Dr.Abs.fuel(), t, False{}, vs, b), f, mk, b2 => Dr.Abs.frs(t, rest, Dr.Mark.some{}, b2)) : Dr.AbsFrs}:
  {==}

# the template of a state in code
def tpl.is(+w: Fl.Way, +b: Dr.Abs, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode) ->
  {Dr.St.tpl(Te.st.code(c, e, fs, t, o), w, b) == Dr.Go.tpl(t, w, b, c, e, fs, Dr.Mode.is_slow(o)) : Dr.Made}:
  {==}

# a state ends with values that are there
def tail.is(+as: List<&2, Fl.Atom>, +u: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +go: Bool, +f: Dr.Fin) ->
  {Dr.St.tail.got(Dr.Got.ok{as}, Dr.St{u, fs, t, o}, go, f) == Dr.St.end(Dr.Frs.pushes(Dr.Abs.fuel(), t, Dr.St.is_slow(Dr.St{u, fs, t, o}), fs), go, Dr.St{u, fs, t, o}, Dr.Fin.end(f, as)) : Dr.Act}:
  {==}

# with its first frames
def top.is(+c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode) ->
  {Dr.St.made(Dr.St.topped(Te.st.code(c, e, fs, t, o))) == Dr.Go.tpl(t, Fl.Way.run{}, T.Way.abs(Fl.Way.run{}), c, e, Dr.Frs.top(fs), Dr.Mode.is_slow(o)) : Dr.Made}:
  -t1 = Dr.St.topped(Te.st.code(c, e, fs, t, o))
  %tpl.is(Fl.Way.run{}, T.Way.abs(Fl.Way.run{}), c, e, Dr.Frs.top(fs), t, o) : {Dr.St.made(t1) == _ : Dr.Made}
  %{{==} : {t1 == Dr.St{Dr.Run.code{c, e}, Dr.Frs.top(fs), t, o} : Dr.St}} : {Dr.St.made(t1) == Dr.St.tpl(_, Fl.Way.run{}, T.Way.abs(Fl.Way.run{})) : Dr.Made}
  {==}
