# collector: running N code in a proof
# ====================================
#
# Does(c, ...) is what must hold so that the code c gives the result r. It computes
# from the code: so a proof that a function does something is the list of its words and
# tests, in the order of its instructions, and never repeats the code.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp

# r with 1 + q steps
def Does(c: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res) -> Data:
  match c:
    case Nt.Ins.let{+e, +d}:
      Hp.Ex(Nt.Wd, w => Sp.And({Nt.State.exp(s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, Does(d, q, Nt.Wds.snoc(ls, w), s, fs, r)))
    case Nt.Ins.if{+o, +x, +y, +h, +m}:
      Sp.Alt(Sp.And({Nt.State.test(s, o, x, y, ls) == Some{True{}} : Maybe<&2, Bool>}, Does(h, q, ls, s, fs, r)),
        Sp.And({Nt.State.test(s, o, x, y, ls) == Some{False{}} : Maybe<&2, Bool>}, Does(m, q, ls, s, fs, r)))
    case Nt.Ins.cell{+t, +es, +d}:
      Hp.Ex(List<&2, Nt.Wd>, ws => Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, u => Sp.And({Nt.State.exps(s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>},
        Sp.And({Nt.State.cell(s, t, ws) == Nt.Made{w, u} : Nt.Made}, Does(d, q, Nt.Wds.snoc(ls, w), u, fs, r))))))
    case Nt.Ins.call{+u, +es, +d}:
      Hp.Ex(List<&2, Nt.Wd>, ws => Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, t => Sp.And({Nt.State.exps(s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>},
        Sp.And({Sp.Fn.run(q, Nt.Fn.rt{u}, ws, s, fs) == Nt.Res.ret{w, t} : Nt.Res}, Does(d, q, Nt.Wds.snoc(ls, w), t, fs, r))))))
    case Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d}:
      Sp.Alt(Hp.Ex(Nt.Wd, w => Sp.And({Nt.State.test(s, o, x, y, ls) == Some{True{}} : Maybe<&2, Bool>},
          Sp.And({Nt.State.exp(s, a, ls) == Some{w} : Maybe<&2, Nt.Wd>}, Does(d, q, Nt.Wds.snoc(ls, w), s, fs, r)))),
        Hp.Ex(List<&2, Nt.Wd>, ws => Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, t => Sp.And({Nt.State.test(s, o, x, y, ls) == Some{False{}} : Maybe<&2, Bool>},
          Sp.And({Nt.State.exps(s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, Sp.And({Sp.Fn.run(q, Nt.Fn.rt{u}, ws, s, fs) == Nt.Res.ret{w, t} : Nt.Res},
            Sp.Alt(Sp.And({Nt.Test.run(Nt.Test.none{}, w, w) == Some{True{}} : Maybe<&2, Bool>}, {Nt.Res.ret{Nt.Status.none(), t} == r : Nt.Res}),
              Sp.And({Nt.Test.run(Nt.Test.none{}, w, w) == Some{False{}} : Maybe<&2, Bool>}, Does(d, q, Nt.Wds.snoc(ls, w), t, fs, r))))))))))
    case Nt.Ins.store{+a, +i, +e, +d}:
      Hp.Ex(Nat, b => Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, t => Sp.And({Nt.Wd.plus(Nt.State.exp(s, a, ls), i) == Some{b} : Maybe<&2, Nat>},
        Sp.And({Nt.State.exp(s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, Sp.And({Nt.State.store(s, b, w) == Some{t} : Maybe<&2, Nt.State>}, Does(d, q, ls, t, fs, r)))))))
    case Nt.Ins.set{+i, +e, +d}:
      Hp.Ex(Nt.Wd, w => Sp.And({Nt.State.exp(s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, Does(d, q, ls, Nt.State.set(s, i, w), fs, r)))
    case Nt.Ins.put{+a, +x, +e, +d}:
      Hp.Ex(Nt.Place, p => Hp.Ex(Word(8n), b => Hp.Ex(Nt.State, t => Sp.And({Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)) == Some{p} : Maybe<&2, Nt.Place>},
        Sp.And({Nt.State.exp(s, e, ls) == Some{Nt.Wd.word{8n, b}} : Maybe<&2, Nt.Wd>}, Sp.And({Nt.State.put(s, p, b) == Some{t} : Maybe<&2, Nt.State>}, Does(d, q, ls, t, fs, r)))))))
    case Nt.Ins.grow{+e, +d}:
      Hp.Ex(Nat, k => Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, t => Sp.And({Nt.State.exp(s, e, ls) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>},
        Sp.And({Nt.State.grow(s, k) == Nt.Made{w, t} : Nt.Made}, Does(d, q, Nt.Wds.snoc(ls, w), t, fs, r))))))
    case Nt.Ins.jump{+f, +es}:
      Hp.Ex(List<&2, Nt.Wd>, ws => Sp.And({Nt.State.exps(s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, {Sp.Fn.run(q, f, ws, s, fs) == r : Nt.Res}))
    case Nt.Ins.goto{+i, +es}:
      Hp.Ex(List<&2, Nt.Wd>, ws => Hp.Ex(Nt.Wd, x => Sp.And({Nt.State.exps(s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>},
        Sp.And({Nt.State.exp(s, i, ls) == Some{x} : Maybe<&2, Nt.Wd>}, {Sp.Wd.run(q, x, ws, s, fs) == r : Nt.Res}))))
    case Nt.Ins.ret{+e}:
      Hp.Ex(Nt.Wd, w => Sp.And({Nt.State.exp(s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Res.ret{w, s} == r : Nt.Res}))
    case Nt.Ins.trap{}:
      {Nt.Res.trap{} == r : Nt.Res}
    case Nt.Ins.flat_get{+e, +d}:
      Hp.Ex(Nt.Wd, w => Sp.And({Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)) == Some{w} : Maybe<&2, Nt.Wd>}, Does(d, q, Nt.Wds.snoc(ls, w), s, fs, r)))
    case Nt.Ins.flat_set{+a, +e, +d}:
      Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, t => Sp.And({Nt.State.exp(s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>},
        Sp.And({Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s) == Some{t} : Maybe<&2, Nt.State>}, Does(d, q, ls, t, fs, r)))))
    case Nt.Ins.flat_grow{+e, +d}:
      Hp.Ex(Nat, k => Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, t => Sp.And({Nt.State.exp(s, e, ls) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>},
        Sp.And({Nt.State.flat.grow(s, k) == Nt.Made{w, t} : Nt.Made}, Does(d, q, Nt.Wds.snoc(ls, w), t, fs, r))))))

# Parts of a run
# --------------

def word.to(-w: Maybe<&2, Nt.Wd>, -v: Nt.Wd, -f: Nt.Wd -> Nt.Res, -r: Nt.Res, e: {w == Some{v} : Maybe<&2, Nt.Wd>}, h: {f(v) == r : Nt.Res}) -> {Nt.Res.word(w, f) == r : Nt.Res}:
  %Equal.sym(Maybe<&2, Nt.Wd>, w, Some{v}, e) : {Nt.Res.word(_, f) == r : Nt.Res}
  h

def words.to(-w: Maybe<&2, List<&2, Nt.Wd>>, -v: List<&2, Nt.Wd>, -f: List<&2, Nt.Wd> -> Nt.Res, -r: Nt.Res, e: {w == Some{v} : Maybe<&2, List<&2, Nt.Wd>>}, h: {f(v) == r : Nt.Res}) ->
  {Nt.Res.words(w, f) == r : Nt.Res}:
  %Equal.sym(Maybe<&2, List<&2, Nt.Wd>>, w, Some{v}, e) : {Nt.Res.words(_, f) == r : Nt.Res}
  h

def adr.to(-w: Maybe<&2, Nat>, -v: Nat, -f: Nat -> Nt.Res, -r: Nt.Res, e: {w == Some{v} : Maybe<&2, Nat>}, h: {f(v) == r : Nt.Res}) -> {Nt.Res.adr(w, f) == r : Nt.Res}:
  %Equal.sym(Maybe<&2, Nat>, w, Some{v}, e) : {Nt.Res.adr(_, f) == r : Nt.Res}
  h

def place.to(-w: Maybe<&2, Nt.Place>, -v: Nt.Place, -f: Nt.Place -> Nt.Res, -r: Nt.Res, e: {w == Some{v} : Maybe<&2, Nt.Place>}, h: {f(v) == r : Nt.Res}) -> {Nt.Res.place(w, f) == r : Nt.Res}:
  %Equal.sym(Maybe<&2, Nt.Place>, w, Some{v}, e) : {Nt.Res.place(_, f) == r : Nt.Res}
  h

def state.to(-w: Maybe<&2, Nt.State>, -v: Nt.State, -f: Nt.State -> Nt.Res, -r: Nt.Res, e: {w == Some{v} : Maybe<&2, Nt.State>}, h: {f(v) == r : Nt.Res}) -> {Nt.Res.state(w, f) == r : Nt.Res}:
  %Equal.sym(Maybe<&2, Nt.State>, w, Some{v}, e) : {Nt.Res.state(_, f) == r : Nt.Res}
  h

def num.to(-w: Maybe<&2, Nt.Wd>, -v: Nat, -f: Nat -> Nt.Res, -r: Nt.Res, e: {w == Some{Nt.Wd.num{v}} : Maybe<&2, Nt.Wd>}, h: {f(v) == r : Nt.Res}) -> {Nt.Res.num(w, f) == r : Nt.Res}:
  %Equal.sym(Maybe<&2, Nt.Wd>, w, Some{Nt.Wd.num{v}}, e) : {Nt.Res.num(_, f) == r : Nt.Res}
  h

def byte.to(-w: Maybe<&2, Nt.Wd>, -v: Word(8n), -f: Word(8n) -> Nt.Res, -r: Nt.Res, e: {w == Some{Nt.Wd.word{8n, v}} : Maybe<&2, Nt.Wd>}, h: {f(v) == r : Nt.Res}) -> {Nt.Res.byte(w, f) == r : Nt.Res}:
  %Equal.sym(Maybe<&2, Nt.Wd>, w, Some{Nt.Wd.word{8n, v}}, e) : {Nt.Res.byte(_, f) == r : Nt.Res}
  h

def made.to(-w: Nt.Made, -v: Nt.Wd, -t: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, -r: Nt.Res, e: {w == Nt.Made{v, t} : Nt.Made}, h: {f(v, t) == r : Nt.Res}) -> {Nt.Res.made(w, f) == r : Nt.Res}:
  %Equal.sym(Nt.Made, w, Nt.Made{v, t}, e) : {Nt.Res.made(_, f) == r : Nt.Res}
  h

def then.to(-w: Nt.Res, -v: Nt.Wd, -t: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, -r: Nt.Res, e: {w == Nt.Res.ret{v, t} : Nt.Res}, h: {f(v, t) == r : Nt.Res}) -> {Nt.Res.then(w, f) == r : Nt.Res}:
  %Equal.sym(Nt.Res, w, Nt.Res.ret{v, t}, e) : {Nt.Res.then(_, f) == r : Nt.Res}
  h

def need.to(-w: Nt.Res, -v: Nt.Wd, -t: Nt.State, -b: Bool, -f: Nt.Wd -> Nt.State -> Nt.Res, -r: Nt.Res, e: {w == Nt.Res.ret{v, t} : Nt.Res}, g: {Nt.Test.run(Nt.Test.none{}, v, v) == Some{b} : Maybe<&2, Bool>},
  h: {Nt.Res.need.if(Some{b}, v, t, f) == r : Nt.Res}) -> {Nt.Res.need(w, f) == r : Nt.Res}:
  %Equal.sym(Nt.Res, w, Nt.Res.ret{v, t}, e) : {Nt.Res.need(_, f) == r : Nt.Res}
  %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.none{}, v, v), Some{b}, g) : {Nt.Res.need.if(_, v, t, f) == r : Nt.Res}
  h

def if.to(-w: Maybe<&2, Bool>, -b: Bool, -f: Unit -> Nt.Res, -g: Unit -> Nt.Res, -r: Nt.Res, e: {w == Some{b} : Maybe<&2, Bool>}, h: {Nt.Res.if(Some{b}, f, g) == r : Nt.Res}) -> {Nt.Res.if(w, f, g) == r : Nt.Res}:
  %Equal.sym(Maybe<&2, Bool>, w, Some{b}, e) : {Nt.Res.if(_, f, g) == r : Nt.Res}
  h

def fix.to(-w: Maybe<&2, Bool>, -b: Bool, -a: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -g: Unit -> Nt.Res, -r: Nt.Res, e: {w == Some{b} : Maybe<&2, Bool>}, h: {Nt.Res.fix(Some{b}, a, f, g) == r : Nt.Res}) ->
  {Nt.Res.fix(w, a, f, g) == r : Nt.Res}:
  %Equal.sym(Maybe<&2, Bool>, w, Some{b}, e) : {Nt.Res.fix(_, a, f, g) == r : Nt.Res}
  h

# a call: the run of the code that a function has, and what comes after it
def is_wrong(r: Nt.Res) -> Bool:
  match r:
    case Nt.Res.wrong{}:
      True{}
    case Nt.Res.ret{_, _}:
      False{}
    case Nt.Res.trap{}:
      False{}
    case Nt.Res.more{}:
      False{}

def code.then(m: Maybe<&2, Nt.Ins>, -g: Nt.Ins -> Nt.Res, -v: Nt.Wd, -t: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, -r: Nt.Res, e: {Nt.Res.code(m, g) == Nt.Res.ret{v, t} : Nt.Res}, h: {f(v, t) == r : Nt.Res}) ->
  {Nt.Res.code(m, b => Nt.Res.then(g(b), f)) == r : Nt.Res}:
  match m:
    case Some{+c}:
      then.to(g(c), v, t, f, r, e, h)
    case None{}:
      K.ft({Nt.Res.wrong{} == r : Nt.Res}, Equal.cong(Nt.Res, Bool, x => is_wrong(x), Nt.Res.wrong{}, Nt.Res.ret{v, t}, e))

def code.need(m: Maybe<&2, Nt.Ins>, -g: Nt.Ins -> Nt.Res, -v: Nt.Wd, -t: Nt.State, -b: Bool, -f: Nt.Wd -> Nt.State -> Nt.Res, -r: Nt.Res, e: {Nt.Res.code(m, g) == Nt.Res.ret{v, t} : Nt.Res},
  n: {Nt.Test.run(Nt.Test.none{}, v, v) == Some{b} : Maybe<&2, Bool>}, h: {Nt.Res.need.if(Some{b}, v, t, f) == r : Nt.Res}) -> {Nt.Res.code(m, c => Nt.Res.need(g(c), f)) == r : Nt.Res}:
  match m:
    case Some{+c}:
      need.to(g(c), v, t, b, f, r, e, n, h)
    case None{}:
      K.ft({Nt.Res.wrong{} == r : Nt.Res}, Equal.cong(Nt.Res, Bool, x => is_wrong(x), Nt.Res.wrong{}, Nt.Res.ret{v, t}, e))

# The run
# -------

def does.ok(c: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res, h: Does(c, q, ls, s, fs, r)) -> {Nt.Ins.run(1n+q, c, ls, s, fs) == r : Nt.Res}:
  match c h:
    case Nt.Ins.let{+e, +d} Tuple{+w, Tuple{g, k}}:
      word.to(Nt.State.exp(s, e, ls), w, w => Nt.Ins.run(1n+q, d, Nt.Wds.snoc(ls, w), s, fs), r, g, does.ok(d, q, Nt.Wds.snoc(ls, w), s, fs, r, k))
    case Nt.Ins.if{+o, +x, +y, +a, +b} Inl{Tuple{g, k}}:
      if.to(Nt.State.test(s, o, x, y, ls), True{}, u => Nt.Ins.run(1n+q, a, ls, s, fs), u => Nt.Ins.run(1n+q, b, ls, s, fs), r, g, does.ok(a, q, ls, s, fs, r, k))
    case Nt.Ins.if{+o, +x, +y, +a, +b} Inr{Tuple{g, k}}:
      if.to(Nt.State.test(s, o, x, y, ls), False{}, u => Nt.Ins.run(1n+q, a, ls, s, fs), u => Nt.Ins.run(1n+q, b, ls, s, fs), r, g, does.ok(b, q, ls, s, fs, r, k))
    case Nt.Ins.cell{+t, +es, +d} Tuple{+ws, Tuple{+w, Tuple{+u, Tuple{g1, Tuple{g2, k}}}}}:
      words.to(Nt.State.exps(s, es, ls), ws, ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => s2 => Nt.Ins.run(1n+q, d, Nt.Wds.snoc(ls, w), s2, fs)), r, g1,
        made.to(Nt.State.cell(s, t, ws), w, u, w => s2 => Nt.Ins.run(1n+q, d, Nt.Wds.snoc(ls, w), s2, fs), r, g2, does.ok(d, q, Nt.Wds.snoc(ls, w), u, fs, r, k)))
    case Nt.Ins.store{+a, +i, +e, +d} Tuple{+b, Tuple{+w, Tuple{+t, Tuple{g1, Tuple{g2, Tuple{g3, k}}}}}}:
      adr.to(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), b, b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(1n+q, d, ls, s2, fs))), r, g1,
        word.to(Nt.State.exp(s, e, ls), w, w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(1n+q, d, ls, s2, fs)), r, g2,
          state.to(Nt.State.store(s, b, w), t, s2 => Nt.Ins.run(1n+q, d, ls, s2, fs), r, g3, does.ok(d, q, ls, t, fs, r, k))))
    case Nt.Ins.set{+i, +e, +d} Tuple{+w, Tuple{g, k}}:
      word.to(Nt.State.exp(s, e, ls), w, w => Nt.Ins.run(1n+q, d, ls, Nt.State.set(s, i, w), fs), r, g, does.ok(d, q, ls, Nt.State.set(s, i, w), fs, r, k))
    case Nt.Ins.put{+a, +x, +e, +d} Tuple{+p, Tuple{+b, Tuple{+t, Tuple{g1, Tuple{g2, Tuple{g3, k}}}}}}:
      place.to(Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), p, p => Nt.Res.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, p, b), s2 => Nt.Ins.run(1n+q, d, ls, s2, fs))), r, g1,
        byte.to(Nt.State.exp(s, e, ls), b, b => Nt.Res.state(Nt.State.put(s, p, b), s2 => Nt.Ins.run(1n+q, d, ls, s2, fs)), r, g2,
          state.to(Nt.State.put(s, p, b), t, s2 => Nt.Ins.run(1n+q, d, ls, s2, fs), r, g3, does.ok(d, q, ls, t, fs, r, k))))
    case Nt.Ins.grow{+e, +d} Tuple{+n, Tuple{+w, Tuple{+t, Tuple{g1, Tuple{g2, k}}}}}:
      num.to(Nt.State.exp(s, e, ls), n, n => Nt.Res.made(Nt.State.grow(s, n), w => s2 => Nt.Ins.run(1n+q, d, Nt.Wds.snoc(ls, w), s2, fs)), r, g1,
        made.to(Nt.State.grow(s, n), w, t, w => s2 => Nt.Ins.run(1n+q, d, Nt.Wds.snoc(ls, w), s2, fs), r, g2, does.ok(d, q, Nt.Wds.snoc(ls, w), t, fs, r, k)))
    case Nt.Ins.call{+u, +es, +d} Tuple{+ws, Tuple{+w, Tuple{+t, Tuple{g1, Tuple{g2, k}}}}}:
      words.to(Nt.State.exps(s, es, ls), ws, +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(q, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+q, d, Nt.Wds.snoc(ls, w), s2, fs))), r, g1,
        code.then(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(q, b, ws, s, fs), w, t, w => s2 => Nt.Ins.run(1n+q, d, Nt.Wds.snoc(ls, w), s2, fs), r, g2, does.ok(d, q, Nt.Wds.snoc(ls, w), t, fs, r, k)))
    case Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d} Inl{Tuple{+w, Tuple{g1, Tuple{g2, k}}}}:
      fix.to(Nt.State.test(s, o, x, y, ls), True{}, Nt.State.exp(s, a, ls), w => Nt.Ins.run(1n+q, d, Nt.Wds.snoc(ls, w), s, fs),
        v => Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(q, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+q, d, Nt.Wds.snoc(ls, w), s2, fs)))), r, g1,
        word.to(Nt.State.exp(s, a, ls), w, w => Nt.Ins.run(1n+q, d, Nt.Wds.snoc(ls, w), s, fs), r, g2, does.ok(d, q, Nt.Wds.snoc(ls, w), s, fs, r, k)))
    case Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d} Inr{Tuple{+ws, Tuple{+w, Tuple{+t, Tuple{g1, Tuple{g2, Tuple{g3, Inl{Tuple{g4, k}}}}}}}}}:
      fix.to(Nt.State.test(s, o, x, y, ls), False{}, Nt.State.exp(s, a, ls), w => Nt.Ins.run(1n+q, d, Nt.Wds.snoc(ls, w), s, fs),
        v => Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(q, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+q, d, Nt.Wds.snoc(ls, w), s2, fs)))), r, g1,
        words.to(Nt.State.exps(s, es, ls), ws, +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(q, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+q, d, Nt.Wds.snoc(ls, w), s2, fs))), r, g2,
          code.need(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(q, b, ws, s, fs), w, t, True{}, w => s2 => Nt.Ins.run(1n+q, d, Nt.Wds.snoc(ls, w), s2, fs), r, g3, g4, k)))
    case Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d} Inr{Tuple{+ws, Tuple{+w, Tuple{+t, Tuple{g1, Tuple{g2, Tuple{g3, Inr{Tuple{g4, k}}}}}}}}}:
      fix.to(Nt.State.test(s, o, x, y, ls), False{}, Nt.State.exp(s, a, ls), w => Nt.Ins.run(1n+q, d, Nt.Wds.snoc(ls, w), s, fs),
        v => Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(q, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+q, d, Nt.Wds.snoc(ls, w), s2, fs)))), r, g1,
        words.to(Nt.State.exps(s, es, ls), ws, +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(q, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+q, d, Nt.Wds.snoc(ls, w), s2, fs))), r, g2,
          code.need(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(q, b, ws, s, fs), w, t, False{}, w => s2 => Nt.Ins.run(1n+q, d, Nt.Wds.snoc(ls, w), s2, fs), r, g3, g4, does.ok(d, q, Nt.Wds.snoc(ls, w), t, fs, r, k))))
    case Nt.Ins.jump{+f, +es} Tuple{+ws, Tuple{g, k}}:
      words.to(Nt.State.exps(s, es, ls), ws, +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(q, b, ws, s, fs)), r, g, k)
    case Nt.Ins.goto{+i, +es} Tuple{+ws, Tuple{+x, Tuple{g1, Tuple{g2, k}}}}:
      words.to(Nt.State.exps(s, es, ls), ws, +ws => Nt.Res.word(Nt.State.exp(s, i, ls), x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(q, b, ws, s, fs))), r, g1,
        word.to(Nt.State.exp(s, i, ls), x, x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(q, b, ws, s, fs)), r, g2, k))
    case Nt.Ins.ret{+e} Tuple{+w, Tuple{g, k}}:
      word.to(Nt.State.exp(s, e, ls), w, w => Nt.Res.ret{w, s}, r, g, k)
    case Nt.Ins.trap{} +h0:
      h0
    case Nt.Ins.flat_get{+e, +d} Tuple{+w, Tuple{g, k}}:
      word.to(Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), w, w => Nt.Ins.run(1n+q, d, Nt.Wds.snoc(ls, w), s, fs), r, g, does.ok(d, q, Nt.Wds.snoc(ls, w), s, fs, r, k))
    case Nt.Ins.flat_set{+a, +e, +d} Tuple{+w, Tuple{+t, Tuple{g1, Tuple{g2, k}}}}:
      word.to(Nt.State.exp(s, e, ls), w, w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Nt.Ins.run(1n+q, d, ls, s2, fs)), r, g1,
        state.to(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), t, s2 => Nt.Ins.run(1n+q, d, ls, s2, fs), r, g2, does.ok(d, q, ls, t, fs, r, k)))
    case Nt.Ins.flat_grow{+e, +d} Tuple{+n, Tuple{+w, Tuple{+t, Tuple{g1, Tuple{g2, k}}}}}:
      num.to(Nt.State.exp(s, e, ls), n, n => Nt.Res.made(Nt.State.flat.grow(s, n), w => s2 => Nt.Ins.run(1n+q, d, Nt.Wds.snoc(ls, w), s2, fs)), r, g1,
        made.to(Nt.State.flat.grow(s, n), w, t, w => s2 => Nt.Ins.run(1n+q, d, Nt.Wds.snoc(ls, w), s2, fs), r, g2, does.ok(d, q, Nt.Wds.snoc(ls, w), t, fs, r, k)))

# the code of a function
def Fun.body(d: Nt.Fun) -> Nt.Ins:
  match d:
    case Nt.Fun{_, _, c}:
      c

def Fun.name(d: Nt.Fun) -> Nt.Fn:
  match d:
    case Nt.Fun{f, _, _}:
      f

def Fun.takes(d: Nt.Fun) -> Nat:
  match d:
    case Nt.Fun{_, n, _}:
      n

# a function of the program is run by its code
def fun.run(d: Nt.Fun, +q: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res, find: {Nt.Fun.find(fs, Fun.name(d)) == Some{d} : Maybe<&2, Nt.Fun>},
  len: {Nat.is_eq(Fun.takes(d), List.length(&2, Nt.Wd, ws)) == True{} : Bool}, h: Does(Fun.body(d), q, ws, s, fs, r)) -> {Sp.Fn.run(1n+q, Fun.name(d), ws, s, fs) == r : Nt.Res}:
  match d:
    case Nt.Fun{+f, +n, +c}:
      %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f), Some{Nt.Fun{f, n, c}}, find) : {Nt.Res.code(Nt.Fun.code(_, List.length(&2, Nt.Wd, ws)), c => Nt.Ins.run(1n+q, c, ws, s, fs)) == r : Nt.Res}
      %Equal.sym(Bool, Nat.is_eq(n, List.length(&2, Nt.Wd, ws)), True{}, len) : {Nt.Res.code(Nt.Fun.code.if(_, c), c => Nt.Ins.run(1n+q, c, ws, s, fs)) == r : Nt.Res}
      does.ok(c, q, ws, s, fs, r, h)
