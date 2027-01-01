# The runs of checked.bend at a function without a mark
# =====================================================
#
# There a call, a fix, a jump and a goto are what they are in ../impl.bend, but the runs in them keep the rule. LEMMAS call, fix, jump, goto for the whole run; leg.call, leg.fix for the run up to its first jump (Run of ./checked_same.bend).

import Base
import ../impl.bend as Nt
import ../../../Shared/proofs/kit.bend as K
import ./leg.bend as Leg
import ./checked.bend as Ck
import ./checked_same.bend as Cs

def No(+f: Nt.Fn) -> Data:
  {Ck.Is.bulk(f) == False{} : Bool}

def Fs() -> Data:
  List<&2, Nt.Fun>

def unmarked(o: Ck.Rule, +f: Nt.Fn, no: No(f)) -> {Ck.Marked(o, f) == False{} : Bool}:
  match o:
    case Ck.Rule{_, _, _, _, _, True{}}:
      no
    case Ck.Rule{_, _, _, _, _, False{}}:
      {==}

def find(+o: Ck.Rule, +fs: Fs(), +f: Nt.Fn, no: No(f)) -> {Ck.Plain.find(o, fs, f) == Nt.Fun.find(fs, f) : Maybe<&2, Nt.Fun>}:
  %Equal.sym(Bool, Ck.Marked(o, f), False{}, unmarked(o, f, no)) : {Bool.pick(Maybe<&2, Nt.Fun>, _, None{}, Nt.Fun.find(fs, f)) == Nt.Fun.find(fs, f) : Maybe<&2, Nt.Fun>}
  {==}

def found.at(b: Bool, +fs: Fs(), +f: Nt.Fn, +x: Nt.Fun, h: {Bool.pick(Maybe<&2, Nt.Fun>, b, None{}, Nt.Fun.find(fs, f)) == Some{x} : Maybe<&2, Nt.Fun>}) -> {Nt.Fun.find(fs, f) == Some{x} : Maybe<&2, Nt.Fun>}:
  match b:
    case False{}:
      h
    case True{}:
      K.none.some(Nt.Fun, {Nt.Fun.find(fs, f) == Some{x} : Maybe<&2, Nt.Fun>}, x, h)

# a function found under the rule is there
def found(+o: Ck.Rule, +fs: Fs(), +f: Nt.Fn, +x: Nt.Fun, h: {Ck.Plain.find(o, fs, f) == Some{x} : Maybe<&2, Nt.Fun>}) -> {Nt.Fun.find(fs, f) == Some{x} : Maybe<&2, Nt.Fun>}:
  found.at(Ck.Marked(o, f), fs, f, x, h)

def called(+o: Ck.Rule, +f: Nt.Fn, +ws: Ck.Words(), +s: Nt.State, +all: Nt.Res, go: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, no: No(f)) -> {Ck.Call.run(o, f, ws, s, all, go) == go(ws)(s) : Nt.Res}:
  %Equal.sym(Bool, Ck.Marked(o, f), False{}, unmarked(o, f, no)) : {Ck.Call.if(_, o, f, ws, s, all, go) == go(ws)(s) : Nt.Res}
  {==}

def words(w: Maybe<&2, List<&2, Nt.Wd>>, -f: List<&2, Nt.Wd> -> Nt.Res, -g: List<&2, Nt.Wd> -> Nt.Res, k: @+x: List<&2, Nt.Wd> -> {f(x) == g(x) : Nt.Res}) -> {Nt.Res.words(w, f) == Nt.Res.words(w, g) : Nt.Res}:
  match w:
    case Some{+x}:
      k(x)
    case None{}:
      {==}

def code(w: Maybe<&2, Nt.Ins>, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, k: @+x: Nt.Ins -> {f(x) == g(x) : Nt.Res}) -> {Nt.Res.code(w, f) == Nt.Res.code(w, g) : Nt.Res}:
  match w:
    case Some{+x}:
      k(x)
    case None{}:
      {==}

# LEMMA
def call(+o: Ck.Rule, +p: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: Ck.Words(), +s: Nt.State, +fs: Fs(), +no: No(Nt.Fn.rt{u})) ->
  {Ck.Ins.run(o, 1n+p, Nt.Ins.call{u, es, d}, ls, s, fs) == Nt.Res.words(Ck.State.exps(o, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Ck.Ins.run(o, p, b, ws, s, fs), w => s2 => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))) : Nt.Res}:
  words(Ck.State.exps(o, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), +b => Nt.Res.then(Ck.Call.run(o, Nt.Fn.rt{u}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, b, ws2, s0, fs)), w => s2 => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Ck.Ins.run(o, p, b, ws, s, fs), w => s2 => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), +b => Nt.Res.then(Ck.Call.run(o, Nt.Fn.rt{u}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, b, ws2, s0, fs)), w => s2 => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => Nt.Res.then(Ck.Ins.run(o, p, b, ws, s, fs), w => s2 => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)),
    +b => Equal.cong(Nt.Res, Nt.Res, r => Nt.Res.then(r, w => s2 => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), Ck.Call.run(o, Nt.Fn.rt{u}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, b, ws2, s0, fs)), Ck.Ins.run(o, p, b, ws, s, fs), called(o, Nt.Fn.rt{u}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, b, ws2, s0, fs), no))))

# LEMMA
def fix(+o: Ck.Rule, +p: Nat, +t: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: Ck.Words(), +s: Nt.State, +fs: Fs(), +no: No(Nt.Fn.rt{u})) ->
  {Ck.Ins.run(o, 1n+p, Nt.Ins.fix{t, x, y, a, u, es, d}, ls, s, fs) == Nt.Res.fix(Ck.State.test(o, s, t, x, y, ls), Ck.State.exp(o, s, a, ls), w => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.words(Ck.State.exps(o, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(o, p, b, ws, s, fs), w => s2 => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))))) : Nt.Res}:
  %find(o, fs, Nt.Fn.rt{u}, no) : {Ck.Ins.run(o, 1n+p, Nt.Ins.fix{t, x, y, a, u, es, d}, ls, s, fs) == Nt.Res.fix(Ck.State.test(o, s, t, x, y, ls), Ck.State.exp(o, s, a, ls), w => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.words(Ck.State.exps(o, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(_, List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(o, p, b, ws, s, fs), w => s2 => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))))) : Nt.Res}
  {==}

# LEMMA
def leg.call(+o: Ck.Rule, +p: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: Ck.Words(), +s: Nt.State, +fs: Fs(), +no: No(Nt.Fn.rt{u})) ->
  {Cs.Run(o, 1n+p, Nt.Ins.call{u, es, d}, ls, s, fs) == Nt.Res.words(Ck.State.exps(o, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Ck.Ins.run(o, p, b, ws, s, fs), w => s2 => Cs.Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))) : Nt.Res}:
  words(Ck.State.exps(o, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), +b => Nt.Res.then(Ck.Call.run(o, Nt.Fn.rt{u}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, b, ws2, s0, fs)), w => s2 => Cs.Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Ck.Ins.run(o, p, b, ws, s, fs), w => s2 => Cs.Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), +b => Nt.Res.then(Ck.Call.run(o, Nt.Fn.rt{u}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, b, ws2, s0, fs)), w => s2 => Cs.Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => Nt.Res.then(Ck.Ins.run(o, p, b, ws, s, fs), w => s2 => Cs.Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)),
    +b => Equal.cong(Nt.Res, Nt.Res, r => Nt.Res.then(r, w => s2 => Cs.Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), Ck.Call.run(o, Nt.Fn.rt{u}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, b, ws2, s0, fs)), Ck.Ins.run(o, p, b, ws, s, fs), called(o, Nt.Fn.rt{u}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, b, ws2, s0, fs), no))))

# LEMMA
def leg.fix(+o: Ck.Rule, +p: Nat, +t: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: Ck.Words(), +s: Nt.State, +fs: Fs(), +no: No(Nt.Fn.rt{u})) ->
  {Cs.Run(o, 1n+p, Nt.Ins.fix{t, x, y, a, u, es, d}, ls, s, fs) == Nt.Res.fix(Ck.State.test(o, s, t, x, y, ls), Ck.State.exp(o, s, a, ls), w => Cs.Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.words(Ck.State.exps(o, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Leg.need(Ck.Ins.run(o, p, b, ws, s, fs), w => s2 => Cs.Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))))) : Nt.Res}:
  %find(o, fs, Nt.Fn.rt{u}, no) : {Cs.Run(o, 1n+p, Nt.Ins.fix{t, x, y, a, u, es, d}, ls, s, fs) == Nt.Res.fix(Ck.State.test(o, s, t, x, y, ls), Ck.State.exp(o, s, a, ls), w => Cs.Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.words(Ck.State.exps(o, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(_, List.length(&2, Nt.Wd, ws)), b => Leg.need(Ck.Ins.run(o, p, b, ws, s, fs), w => s2 => Cs.Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))))) : Nt.Res}
  {==}

# LEMMA
def jump(+o: Ck.Rule, +p: Nat, +f: Nt.Fn, +es: List<&2, Nt.Exp>, +ls: Ck.Words(), +s: Nt.State, +fs: Fs(), +no: No(f)) ->
  {Ck.Ins.run(o, 1n+p, Nt.Ins.jump{f, es}, ls, s, fs) == Nt.Res.words(Ck.State.exps(o, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), b => Ck.Ins.run(o, p, b, ws, s, fs))) : Nt.Res}:
  %find(o, fs, f, no) : {Ck.Ins.run(o, 1n+p, Nt.Ins.jump{f, es}, ls, s, fs) == Nt.Res.words(Ck.State.exps(o, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(_, List.length(&2, Nt.Wd, ws)), b => Ck.Ins.run(o, p, b, ws, s, fs))) : Nt.Res}
  {==}

# a jump to a function that a run that keeps a rule may enter
def named(+o: Ck.Rule, +fs: Fs(), x: Maybe<&2, Nt.Fn>, +f: Nt.Fn, e: {x == Some{f} : Maybe<&2, Nt.Fn>}, +no: No(f)) -> {Ck.Plain.named(o, fs, x) == Nt.Fun.find(fs, f) : Maybe<&2, Nt.Fun>}:
  %Equal.sym(Maybe<&2, Nt.Fn>, x, Some{f}, e) : {Ck.Plain.named(o, fs, _) == Nt.Fun.find(fs, f) : Maybe<&2, Nt.Fun>}
  find(o, fs, f, no)
