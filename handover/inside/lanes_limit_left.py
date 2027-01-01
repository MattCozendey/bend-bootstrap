# Makes src/Targets/Spirv/Build/proofs/lanes_limit_left.bend from Compiler/Native/proofs/hop.bend: one predicate of the end of a run, in place of two runs
import re
src = open('src/Compiler/Native/proofs/hop.bend').read()
out = ['''# The steps of one hop
# ====================
#
# Made by handover/inside/lanes_limit_left.py from ../../../../Compiler/Native/proofs/hop.bend. LEMMA left: a run that goes over to a function has one step less.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Native/proofs/hop.bend as Ho
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc

def At(+m: Nat, w: Nt.Wd) -> Data:
  match w:
    case Nt.Wd.flat{_, 1n+(+p)}:
      {m == 1n+p : Nat}
    case _:
      Unit

def Left(+m: Nat, r: Nt.Res) -> Data:
  match r:
    case Nt.Res.ret{w, _}:
      At(m, w)
    case _:
      Unit
''']
N = "Unit{}"
def one(name, arg, ty, fn, cases, call):
    out.append(f"def {name}({arg}: {ty}, +m: Nat, -f: {fn} -> Nt.Res, next: {call}) -> Left(m, Nt.Res.{name.split('.at')[0]}({arg}, f)):\n  match {arg}:\n" + "".join(f"    case {a}:\n      {b}\n" for a, b in cases))
for name, ty, el in [("word", "Maybe<&2, Nt.Wd>", "Nt.Wd"), ("words", "Maybe<&2, List<&2, Nt.Wd>>", "List<&2, Nt.Wd>"), ("state", "Maybe<&2, Nt.State>", "Nt.State"), ("place", "Maybe<&2, Nt.Place>", "Nt.Place"), ("adr", "Maybe<&2, Nat>", "Nat"), ("code", "Maybe<&2, Nt.Ins>", "Nt.Ins")]:
    one(name, "w", ty, el, [("Some{+x}", "next(x)"), ("None{}", N)], f"@+x: {el} -> Left(m, f(x))")
two = "@+w: Nt.Wd -> @+s: Nt.State -> Left(m, f(w)(s))"
fn2 = "Nt.Wd -> Nt.State"
one("made", "r", "Nt.Made", fn2, [("Nt.Made{+w, +s}", "next(w)(s)"), ("Nt.Made.wrong{}", N)], two)
one("then", "r", "Nt.Res", fn2, [("Nt.Res.ret{+w, +s}", "next(w)(s)"), ("Nt.Res.trap{}", N), ("Nt.Res.wrong{}", N), ("Nt.Res.more{}", N)], two)
out.append('''def need.if(b: Maybe<&2, Bool>, +w: Nt.Wd, +s: Nt.State, +m: Nat, -f: Nt.Wd -> Nt.State -> Nt.Res, next: Left(m, f(w)(s))) -> Left(m, Ho.need.if(b, w, s, f)):
  match b:
    case Some{True{}}:
      Unit{}
    case Some{False{}}:
      next
    case None{}:
      Unit{}

def need(r: Nt.Res, +m: Nat, -f: Nt.Wd -> Nt.State -> Nt.Res, next: @+w: Nt.Wd -> @+s: Nt.State -> Left(m, f(w)(s))) -> Left(m, Ho.need(r, f)):
  match r:
    case Nt.Res.ret{+w, +s}:
      need.if(Nt.Test.run(Nt.Test.none{}, w, w), w, s, m, f, next(w)(s))
    case Nt.Res.trap{}:
      Unit{}
    case Nt.Res.wrong{}:
      Unit{}
    case Nt.Res.more{}:
      Unit{}

def if(b: Maybe<&2, Bool>, +m: Nat, -f: Unit -> Nt.Res, -g: Unit -> Nt.Res, yes: Left(m, f(Unit{})), no: Left(m, g(Unit{}))) -> Left(m, Nt.Res.if(b, f, g)):
  match b:
    case Some{True{}}:
      yes
    case Some{False{}}:
      no
    case None{}:
      Unit{}

def fix(b: Maybe<&2, Bool>, w: Maybe<&2, Nt.Wd>, +m: Nat, -f: Nt.Wd -> Nt.Res, -g: Unit -> Nt.Res, yes: @+x: Nt.Wd -> Left(m, f(x)), no: Left(m, g(Unit{}))) -> Left(m, Nt.Res.fix(b, w, f, g)):
  match b:
    FIX

def goto.if(ok: Bool, +c: Nt.Ins, +m: Nat, -f: Nt.Ins -> Nt.Res, next: @+x: Nt.Ins -> Left(m, f(x))) -> Left(m, Nt.Res.goto.if(ok, c, f)):
  match ok:
    case True{}:
      next(c)
    case False{}:
      Unit{}

def goto(d: Maybe<&2, Nt.Fun>, +n: Nat, +m: Nat, -f: Nt.Ins -> Nt.Res, next: @+x: Nt.Ins -> Left(m, f(x))) -> Left(m, Nt.Res.goto(d, n, f)):
  match d:
    case Some{Nt.Fun{_, +k, +c}}:
      goto.if(Nat.is_eq(k, n), c, m, f, next)
    case None{}:
      Unit{}
''')
def old(name):
    i = src.index(f"\ndef {name}(") + 1
    return src[i:src.index("\n\n", i)]
def cases(name):
    t = old(name); return t[t.index("\n    case")+1:]
fx = cases("two.fix").replace("{==}", N).replace("two.word(w, f, F, fs, yes)", "word(w, m, f, yes)")
out[-1] = out[-1].replace("    FIX", fx)
nm = cases("two.num").replace("{==}", N)
out.append("def num(w: Maybe<&2, Nt.Wd>, +m: Nat, -f: Nat -> Nt.Res, next: @+x: Nat -> Left(m, f(x))) -> Left(m, Nt.Res.num(w, f)):\n  match w:\n" + nm + "\n")
out.append("def byte.n(n: Nat, +b: Word(n), +m: Nat, -f: Word(8n) -> Nt.Res, next: @+x: Word(8n) -> Left(m, f(x))) -> Left(m, Nt.Res.byte(Some{Nt.Wd.word{n, b}}, f)):\n  match n b:\n" + cases("two.byte.n").replace("{==}", N) + "\n")
out.append("def byte(w: Maybe<&2, Nt.Wd>, +m: Nat, -f: Word(8n) -> Nt.Res, next: @+x: Word(8n) -> Left(m, f(x))) -> Left(m, Nt.Res.byte(w, f)):\n  match w:\n" + cases("two.byte").replace("{==}", N).replace("two.byte.n(n, b, f, g, fs, next)", "byte.n(n, b, m, f, next)") + "\n")
# the run, with the combinators in place of those of Res
def R(n, d, ls, s): return f"Ho.run({n}, {d}, {ls}, {s}, fs)"
def L(n, d, ls, s): return f"left({n}, {d}, {ls}, {s}, fs)"
sn = "Nt.Wds.snoc(ls, w)"
def made(r, n): return f"Nt.Res.made({r}, w => s2 => {R(n,'d',sn,'s2')})", f"made({r}, {n}, w => s2 => {R(n,'d',sn,'s2')}, +w => +s2 => {L(n,'d',sn,'s2')})"
def state(r, n): return f"Nt.Res.state({r}, s2 => {R(n,'d','ls','s2')})", f"state({r}, {n}, s2 => {R(n,'d','ls','s2')}, +s2 => {L(n,'d','ls','s2')})"
E = "Nt.State.exp(s, e, ls)"
b = ["# LEMMA", "def left(n: Nat, c: Nt.Ins, +ls: P.Wds(), +s: Nt.State, +fs: P.Fs()) -> Left(n, Ho.run(n, c, ls, s, fs)):", "  match n c:"]
def case(p, t): b.extend([f"    case {p}:", "      " + t])
case("+n0 Nt.Ins.let{+e, +d}", f"word({E}, n0, w => {R('n0','d',sn,'s')}, +w => {L('n0','d',sn,'s')})")
case("+n0 Nt.Ins.if{+o, +x, +y, +h, +k}", f"if(Nt.State.test(s, o, x, y, ls), n0, u => {R('n0','h','ls','s')}, u => {R('n0','k','ls','s')}, {L('n0','h','ls','s')}, {L('n0','k','ls','s')})")
r, p = made("Nt.State.cell(s, t, ws)", "n0"); case("+n0 Nt.Ins.cell{+t, +es, +d}", f"words(Nt.State.exps(s, es, ls), n0, ws => {r}, +ws => {p})")
r, p = state("Nt.State.store(s, b, w)", "n0"); case("+n0 Nt.Ins.store{+a, +i, +e, +d}", f"adr(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), n0, b => Nt.Res.word({E}, w => {r}), +b => word({E}, n0, w => {r}, +w => {p}))")
case("+n0 Nt.Ins.set{+i, +e, +d}", f"word({E}, n0, w => {R('n0','d','ls','Nt.State.set(s, i, w)')}, +w => {L('n0','d','ls','Nt.State.set(s, i, w)')})")
r, p = state("Nt.State.put(s, q, b)", "n0"); case("+n0 Nt.Ins.put{+a, +x, +e, +d}", f"place(Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), n0, q => Nt.Res.byte({E}, b => {r}), +q => byte({E}, n0, b => {r}, +b => {p}))")
r, p = made("Nt.State.grow(s, k)", "n0"); case("+n0 Nt.Ins.grow{+e, +d}", f"num({E}, n0, k => {r}, +k => {p})")
G = f"Nt.Flat.get(Nt.State.flat(s), {E})"; case("+n0 Nt.Ins.flat_get{+e, +d}", f"word({G}, n0, w => {R('n0','d',sn,'s')}, +w => {L('n0','d',sn,'s')})")
r, p = state("Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s)", "n0"); case("+n0 Nt.Ins.flat_set{+a, +e, +d}", f"word({E}, n0, w => {r}, +w => {p})")
r, p = made("Nt.State.flat.grow(s, k)", "n0"); case("+n0 Nt.Ins.flat_grow{+e, +d}", f"num({E}, n0, k => {r}, +k => {p})")
case("0n Nt.Ins.call{_, _, _}", N)
C = "Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws))"; I = "Nt.Ins.run(p, b, ws, s, fs)"; g = f"w => s2 => {R('1n+p','d',sn,'s2')}"; h = f"+w => +s2 => {L('1n+p','d',sn,'s2')}"
def call(k, t): return f"Nt.Res.words(Nt.State.exps(s, es, ls), ws => Nt.Res.code({C}, b => {k}({I}, {g})))", f"words(Nt.State.exps(s, es, ls), 1n+p, ws => Nt.Res.code({C}, b => {k}({I}, {g})), +ws => code({C}, 1n+p, b => {k}({I}, {g}), +b => {t}({I}, 1n+p, {g}, {h})))"
case("1n+(+p) Nt.Ins.call{+f, +es, +d}", call("Nt.Res.then", "then")[1])
T = "Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, a, ls)"
case("0n Nt.Ins.fix{+o, +x, +y, +a, _, _, +d}", f"fix({T}, 0n, w => {R('0n','d',sn,'s')}, u => Nt.Res.more{{}}, +w => {L('0n','d',sn,'s')}, {N})")
r, p = call("Ho.need", "need"); case("1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}", f"fix({T}, 1n+p, w => {R('1n+p','d',sn,'s')}, u => {r}, +w => {L('1n+p','d',sn,'s')}, {p})")
case("0n Nt.Ins.jump{_, _}", N)
C = "Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws))"
case("1n+(+p) Nt.Ins.jump{+f, +es}", f"words(Nt.State.exps(s, es, ls), 1n+p, ws => Nt.Res.code({C}, _ => Ho.tail(p, f, ws, s)), +ws => code({C}, 1n+p, _ => Ho.tail(p, f, ws, s), +b => {{==}}))")
case("0n Nt.Ins.goto{_, _}", N)
T = "Ho.tail(p, Ho.Name(Nt.Wd.fn(x)), ws, s)"; D = "Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws)"; X = "Nt.State.exp(s, i, ls)"
case("1n+(+p) Nt.Ins.goto{+i, +es}", f"words(Nt.State.exps(s, es, ls), 1n+p, ws => Nt.Res.word({X}, x => Nt.Res.goto({D}, _ => {T})), +ws => word({X}, 1n+p, x => Nt.Res.goto({D}, _ => {T}), +x => goto({D}, 1n+p, _ => {T}, +b => {{==}})))")
for z in ["0n", "1n+_"]:
    case(z + " Nt.Ins.ret{+e}", f"word({E}, {'0n' if z=='0n' else '1n+k'}, w => Ho.done(w, s), +w => {N})"); 
    case(z + " Nt.Ins.trap{}", N)
t = "\n".join(b).replace("case 1n+_ Nt.Ins.ret{+e}", "case 1n+(+k) Nt.Ins.ret{+e}")
out.append(t + "\n")
out.append('''# LEMMA
def less(+n: Nat, +c: Nt.Ins, +ls: P.Wds(), +s: Nt.State, +fs: P.Fs(), +p: Nat, +f: Nt.Fn, +us: P.Wds(), +t: Nt.State, e: {Ho.run(n, c, ls, s, fs) == Ho.tail(p, f, us, t) : Nt.Res}) -> {n == 1n+p : Nat}:
  (%e : Left(n, _); left(n, c, ls, s, fs))
''')
open('src/Targets/Spirv/Build/proofs/lanes_limit_left.bend', 'w').write("\n".join(out))
