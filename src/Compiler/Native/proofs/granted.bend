# Native: a host that refuses nothing
# ===================================
#
# A run whose host grants each growth is the run that has no answers of the host: a growth with no
# answer is granted.

import Base
import ../impl.bend as Nt
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/split.bend as By
import ../../Runtime/proofs/terms.bend as Te
import ../../Spirv/Link/proofs/terms.bend as Te2
import ../../Wasm/Link/proofs/terms.bend as Te3

def call.adr(n: Nat, run: Nat, a: Nat, k: Nat, t2: Nt.State, fs: List<&2, Nt.Fun>) -> Nt.Turn:
  Nt.Turn.call(n, run, [Nt.Wd.adr{a}, Nt.Wd.num{k}], t2, fs, st => t3 => Nt.Turn.status(st, t3))

def AllTrue(bs: List<&2, Bool>) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{b, rest}:
      K.P2(K.Yes(b), AllTrue(rest))

def all_true.app(xs: List<&2, Bool>, +ys: List<&2, Bool>, hx: AllTrue(xs), hy: AllTrue(ys)) ->
  AllTrue(List.append(&2, Bool, xs, ys)):
  match xs hx:
    case Nil{} _:
      hy
    case Con{_, rest} Tuple{eb, hr}:
      (eb, all_true.app(rest, ys, hr, hy))

# r2 is the result r1, when the host refuses nothing in r1 (the answers that are left are all True),
# and it forgets these answers
def ResRel(r1: Nt.Res, r2: Nt.Res) -> Data:
  match r1:
    case Nt.Res.ret{w, Nt.State{m, gs, pg, max, oks}}:
      K.P2({Nt.Res.ret{w, Nt.State{m, gs, pg, max, Nil{}}} == r2 : Nt.Res}, AllTrue(oks))
    case Nt.Res.trap{}:
      {Nt.Res.trap{} == r2 : Nt.Res}
    case Nt.Res.wrong{}:
      {Nt.Res.wrong{} == r2 : Nt.Res}
    case Nt.Res.more{}:
      {Nt.Res.more{} == r2 : Nt.Res}

def res.word.rel(w: Maybe<&2, Nt.Wd>, -f1: Nt.Wd -> Nt.Res, -f2: Nt.Wd -> Nt.Res,
  go: @+x: Nt.Wd -> ResRel(f1(x), f2(x))) -> ResRel(Nt.Res.word(w, f1), Nt.Res.word(w, f2)):
  match w:
    case None{}:
      {==}
    case Some{+x}:
      go(x)

def res.words.rel(ws: Maybe<&2, List<&2, Nt.Wd>>, -f1: List<&2, Nt.Wd> -> Nt.Res, -f2: List<&2, Nt.Wd> -> Nt.Res,
  go: @+xs: List<&2, Nt.Wd> -> ResRel(f1(xs), f2(xs))) -> ResRel(Nt.Res.words(ws, f1), Nt.Res.words(ws, f2)):
  match ws:
    case None{}:
      {==}
    case Some{+xs}:
      go(xs)

def res.code.rel(c: Maybe<&2, Nt.Ins>, -f1: Nt.Ins -> Nt.Res, -f2: Nt.Ins -> Nt.Res,
  go: @+x: Nt.Ins -> ResRel(f1(x), f2(x))) -> ResRel(Nt.Res.code(c, f1), Nt.Res.code(c, f2)):
  match c:
    case None{}:
      {==}
    case Some{+x}:
      go(x)

def res.byte.rel.wd(w: Nt.Wd, -f1: Word(8n) -> Nt.Res, -f2: Word(8n) -> Nt.Res,
  go: @+b: Word(8n) -> ResRel(f1(b), f2(b))) -> ResRel(Nt.Res.byte(Some{w}, f1), Nt.Res.byte(Some{w}, f2)):
  match w:
    case Nt.Wd.word{0n, _}:
      {==}
    case Nt.Wd.word{1n, _}:
      {==}
    case Nt.Wd.word{2n, _}:
      {==}
    case Nt.Wd.word{3n, _}:
      {==}
    case Nt.Wd.word{4n, _}:
      {==}
    case Nt.Wd.word{5n, _}:
      {==}
    case Nt.Wd.word{6n, _}:
      {==}
    case Nt.Wd.word{7n, _}:
      {==}
    case Nt.Wd.word{8n, +b}:
      go(b)
    case Nt.Wd.word{9n+_, _}:
      {==}
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}
def res.num.rel(w: Maybe<&2, Nt.Wd>, -f1: Nat -> Nt.Res, -f2: Nat -> Nt.Res,
  go: @+k: Nat -> ResRel(f1(k), f2(k))) -> ResRel(Nt.Res.num(w, f1), Nt.Res.num(w, f2)):
  match w:
    case None{}:
      {==}
    case Some{w0}:
      match w0:
        case Nt.Wd.num{+k2}:
          go(k2)
        case Nt.Wd.ptr{_, _, _, _}:
          {==}
        case Nt.Wd.ctor{_}:
          {==}
        case Nt.Wd.odd{_}:
          {==}
        case Nt.Wd.lab{_}:
          {==}
        case Nt.Wd.rfl{}:
          {==}
        case Nt.Wd.opq{}:
          {==}
        case Nt.Wd.nil{}:
          {==}
        case Nt.Wd.nat{_}:
          {==}
        case Nt.Wd.word{_, _}:
          {==}
        case Nt.Wd.u32{_}:
          {==}
        case Nt.Wd.fun{_}:
          {==}
        case Nt.Wd.exp{_}:
          {==}
        case Nt.Wd.none{}:
          {==}
        case Nt.Wd.hdr{_, _}:
          {==}
        case Nt.Wd.fwd{_}:
          {==}
        case Nt.Wd.adr{_}:
          {==}
        case Nt.Wd.arr{_, _, _, _}:
          {==}
        case Nt.Wd.flat{_, _}:
          {==}
        case Nt.Wd.slot{_, _}:
          {==}
        case Nt.Wd.raw{_}:
          {==}
def res.fix.rel(b: Maybe<&2, Bool>, +w: Maybe<&2, Nt.Wd>, -f1: Nt.Wd -> Nt.Res, -f2: Nt.Wd -> Nt.Res,
  -g1: Unit -> Nt.Res, -g2: Unit -> Nt.Res,
  hf: @+x: Nt.Wd -> ResRel(f1(x), f2(x)), hg: ResRel(g1(Unit{}), g2(Unit{}))) ->
  ResRel(Nt.Res.fix(b, w, f1, g1), Nt.Res.fix(b, w, f2, g2)):
  match b:
    case Some{True{}}:
      res.word.rel(w, f1, f2, hf)
    case Some{False{}}:
      hg
    case None{}:
      {==}

def res.then.rel(r1: Nt.Res, r2: Nt.Res, -f1: Nt.Wd -> Nt.State -> Nt.Res, -f2: Nt.Wd -> Nt.State -> Nt.Res,
  hr: ResRel(r1, r2),
  go: @+w: Nt.Wd -> @+ws: List<&2, Nt.Wd> -> @+gs: List<&2, Nt.Wd> -> @+pg: Nat -> @+max: Nat -> @+oks: List<&2, Bool> ->
    AllTrue(oks) -> ResRel(f1(w)(Nt.State{ws, gs, pg, max, oks}), f2(w)(Nt.State{ws, gs, pg, max, Nil{}}))) ->
  ResRel(Nt.Res.then(r1, f1), Nt.Res.then(r2, f2)):
  match r1 hr:
    case Nt.Res.ret{+w, Nt.State{+m, +gs, +pg, +max, +oks}} Tuple{e, ho}:
      %e : ResRel(Nt.Res.then(Nt.Res.ret{w, Nt.State{m, gs, pg, max, oks}}, f1), Nt.Res.then(_, f2))
      go(w)(m)(gs)(pg)(max)(oks)(ho)
    case Nt.Res.trap{} e:
      %e : ResRel(Nt.Res.then(Nt.Res.trap{}, f1), Nt.Res.then(_, f2))
      {==}
    case Nt.Res.wrong{} e:
      %e : ResRel(Nt.Res.then(Nt.Res.wrong{}, f1), Nt.Res.then(_, f2))
      {==}
    case Nt.Res.more{} e:
      %e : ResRel(Nt.Res.then(Nt.Res.more{}, f1), Nt.Res.then(_, f2))
      {==}

def res.need.rel(r1: Nt.Res, r2: Nt.Res, -f1: Nt.Wd -> Nt.State -> Nt.Res, -f2: Nt.Wd -> Nt.State -> Nt.Res,
  hr: ResRel(r1, r2),
  go: @+w: Nt.Wd -> @+ws: List<&2, Nt.Wd> -> @+gs: List<&2, Nt.Wd> -> @+pg: Nat -> @+max: Nat -> @+oks: List<&2, Bool> ->
    AllTrue(oks) -> ResRel(f1(w)(Nt.State{ws, gs, pg, max, oks}), f2(w)(Nt.State{ws, gs, pg, max, Nil{}}))) ->
  ResRel(Nt.Res.need(r1, f1), Nt.Res.need(r2, f2)):
  match r1 hr:
    case Nt.Res.ret{+w, Nt.State{+m, +gs, +pg, +max, +oks}} Tuple{e, +ho}:
      %e : ResRel(Nt.Res.need(Nt.Res.ret{w, Nt.State{m, gs, pg, max, oks}}, f1), Nt.Res.need(_, f2))
      By.maybe(Bool, Nt.Test.run(Nt.Test.none{}, w, w), b => ResRel(Nt.Res.need.if(b, w, Nt.State{m, gs, pg, max, oks}, f1), Nt.Res.need.if(b, w, Nt.State{m, gs, pg, max, Nil{}}, f2)),
        {==}, +b => By.bool(b, b => ResRel(Nt.Res.need.if(Some{b}, w, Nt.State{m, gs, pg, max, oks}, f1), Nt.Res.need.if(Some{b}, w, Nt.State{m, gs, pg, max, Nil{}}, f2)),
          ({==}, ho), go(w)(m)(gs)(pg)(max)(oks)(ho)))
    case Nt.Res.trap{} e:
      %e : ResRel(Nt.Res.need(Nt.Res.trap{}, f1), Nt.Res.need(_, f2))
      {==}
    case Nt.Res.wrong{} e:
      %e : ResRel(Nt.Res.need(Nt.Res.wrong{}, f1), Nt.Res.need(_, f2))
      {==}
    case Nt.Res.more{} e:
      %e : ResRel(Nt.Res.need(Nt.Res.more{}, f1), Nt.Res.need(_, f2))
      {==}

def state.cell.rel(+t: Nt.Cell, +ws: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, gs: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +oks: List<&2, Bool>,
  -f1: Nt.Wd -> Nt.State -> Nt.Res, -f2: Nt.Wd -> Nt.State -> Nt.Res,
  go: @+w: Nt.Wd -> @+m2: List<&2, Nt.Wd> -> @+gs2: List<&2, Nt.Wd> ->
    ResRel(f1(w)(Nt.State{m2, gs2, pg, max, oks}), f2(w)(Nt.State{m2, gs2, pg, max, Nil{}}))) ->
  ResRel(Nt.Res.made(Nt.State.cell(Nt.State{m, gs, pg, max, oks}, t, ws), f1),
         Nt.Res.made(Nt.State.cell(Nt.State{m, gs, pg, max, Nil{}}, t, ws), f2)):
  match gs:
    case Nil{}:
      {==}
    case Con{w0, +rest}:
      match w0:
        case Nt.Wd.adr{+h}:
          +n = List.length(&2, Nt.Wd, ws)
          By.bool(Nat.is_lt(Nt.Flat.at(), h) && Nat.is_le(Nat.add(n, h), Nat.mul(pg, Nt.Page.words())) && Nt.Cell.fits(t, n, ws), ok => ResRel(Nt.Res.made(Nt.State.cell.if(ok, t, ws, h, m, rest, pg, max, oks), f1), Nt.Res.made(Nt.State.cell.if(ok, t, ws, h, m, rest, pg, max, Nil{}), f2)), go(Nt.Wd.ptr{t, Nt.Cell.is_data(t, ws), h, True{}})(Nt.Mem.put(ws, m, h))(Con{Nt.Wd.adr{Nat.add(n, h)}, rest}), {==})
        case Nt.Wd.ptr{_, _, _, _}:
          {==}
        case Nt.Wd.ctor{_}:
          {==}
        case Nt.Wd.odd{_}:
          {==}
        case Nt.Wd.lab{_}:
          {==}
        case Nt.Wd.rfl{}:
          {==}
        case Nt.Wd.opq{}:
          {==}
        case Nt.Wd.nil{}:
          {==}
        case Nt.Wd.nat{_}:
          {==}
        case Nt.Wd.word{_, _}:
          {==}
        case Nt.Wd.u32{_}:
          {==}
        case Nt.Wd.fun{_}:
          {==}
        case Nt.Wd.exp{_}:
          {==}
        case Nt.Wd.none{}:
          {==}
        case Nt.Wd.hdr{_, _}:
          {==}
        case Nt.Wd.fwd{_}:
          {==}
        case Nt.Wd.num{_}:
          {==}
        case Nt.Wd.arr{_, _, _, _}:
          {==}
        case Nt.Wd.flat{_, _}:
          {==}
        case Nt.Wd.slot{_, _}:
          {==}
        case Nt.Wd.raw{_}:
          {==}
def state.store.if.rel(ok: Bool, +a: Nat, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +oks: List<&2, Bool>,
  -f1: Nt.State -> Nt.Res, -f2: Nt.State -> Nt.Res,
  go: ResRel(f1(Nt.State{Nt.Wds.set(m, a, w), gs, pg, max, oks}), f2(Nt.State{Nt.Wds.set(m, a, w), gs, pg, max, Nil{}}))) ->
  ResRel(Nt.Res.state(Nt.State.store.if(ok, a, w, m, gs, pg, max, oks), f1),
         Nt.Res.state(Nt.State.store.if(ok, a, w, m, gs, pg, max, Nil{}), f2)):
  match ok:
    case True{}:
      go
    case False{}:
      {==}

# LAW: Nt.Ins.run under AllTrue(oks) matches Nt.Ins.run under Nil{}
def ins.run.all_true(n: Nat, c: Nt.Ins, +ls: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>,
  +ht: AllTrue(oks)) ->
  ResRel(Te3.run.State(n, c, ls, m, gs, pg, max, oks, fs), Nt.Ins.run(n, c, ls, Nt.State{m, gs, pg, max, Nil{}}, fs)):
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      res.word.rel(Nt.Exp.run(e, ls, m, gs, pg),
        w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), Nt.State{m, gs, pg, max, oks}, fs),
        w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), Nt.State{m, gs, pg, max, Nil{}}, fs),
        w => ins.run.all_true(n0, d, Nt.Wds.snoc(ls, w), m, gs, pg, max, oks, fs, ht))
    case +n0 Nt.Ins.if{+o, +x, +y, +h, +e}:
      {\{Some: \{True: ins.run.all_true(n0, h, ls, m, gs, pg, max, oks, fs, ht); \{False: ins.run.all_true(n0, e, ls, m, gs, pg, max, oks, fs, ht); \{}}}; \{None: {==}; \{}}} : @b2: Maybe<&2, Bool> -> ResRel(Nt.Res.if(b2, u => Te3.run.State(n0, h, ls, m, gs, pg, max, oks, fs), u => Te3.run.State(n0, e, ls, m, gs, pg, max, oks, fs)), Nt.Res.if(b2, u => Nt.Ins.run(n0, h, ls, Nt.State{m, gs, pg, max, Nil{}}, fs), u => Nt.Ins.run(n0, e, ls, Nt.State{m, gs, pg, max, Nil{}}, fs)))}(Te2.run.run(o, x, ls, m, gs, pg, y))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      res.words.rel(Nt.Exp.runs(es, ls, m, gs, pg),
        ws => Nt.Res.made(Nt.State.cell(Nt.State{m, gs, pg, max, oks}, t, ws), w => s2 => Te2.run.snoc(n0, d, ls, w, s2, fs)),
        ws => Nt.Res.made(Nt.State.cell(Nt.State{m, gs, pg, max, Nil{}}, t, ws), w => s2 => Te2.run.snoc(n0, d, ls, w, s2, fs)),
        ws => state.cell.rel(t, ws, m, gs, pg, max, oks,
          w => s2 => Te2.run.snoc(n0, d, ls, w, s2, fs),
          w => s2 => Te2.run.snoc(n0, d, ls, w, s2, fs),
          w => m2 => gs2 => ins.run.all_true(n0, d, Nt.Wds.snoc(ls, w), m2, gs2, pg, max, oks, fs, ht)))
    case +n0 Nt.Ins.store{+a, +i, +e, +d}:
      +t1 = Nt.Exp.run(e, ls, m, gs, pg)
      By.maybe(Nat, Nt.Wd.plus(Nt.Exp.run(a, ls, m, gs, pg), i), a2 => ResRel(Nt.Res.adr(a2, b => Nt.Res.word(t1, w => Nt.Res.state(Nt.State.store(Nt.State{m, gs, pg, max, oks}, b, w), s2 => Nt.Ins.run(n0, d, ls, s2, fs)))), Nt.Res.adr(a2, b => Nt.Res.word(t1, w => Nt.Res.state(Nt.State.store(Nt.State{m, gs, pg, max, Nil{}}, b, w), s2 => Nt.Ins.run(n0, d, ls, s2, fs))))), {==}, +x3 => res.word.rel(t1, w => Nt.Res.state(Nt.State.store(Nt.State{m, gs, pg, max, oks}, x3, w), s2 => Nt.Ins.run(n0, d, ls, s2, fs)), w => Nt.Res.state(Nt.State.store(Nt.State{m, gs, pg, max, Nil{}}, x3, w), s2 => Nt.Ins.run(n0, d, ls, s2, fs)), +w => state.store.if.rel(Nt.Mem.has(x3, pg) && Bool.not(Nat.is_eq(x3, Nt.Flat.at())), x3, w, m, gs, pg, max, oks, s2 => Nt.Ins.run(n0, d, ls, s2, fs), s2 => Nt.Ins.run(n0, d, ls, s2, fs), ins.run.all_true(n0, d, ls, Nt.Wds.set(m, x3, w), gs, pg, max, oks, fs, ht))))
    case +n0 Nt.Ins.set{+i, +e, +d}:
      res.word.rel(Nt.Exp.run(e, ls, m, gs, pg),
        w => Nt.Ins.run(n0, d, ls, Nt.State{m, Nt.Wds.set(gs, i, w), pg, max, oks}, fs),
        w => Nt.Ins.run(n0, d, ls, Nt.State{m, Nt.Wds.set(gs, i, w), pg, max, Nil{}}, fs),
        w => ins.run.all_true(n0, d, ls, m, Nt.Wds.set(gs, i, w), pg, max, oks, fs, ht))
    case +n0 Nt.Ins.put{+a, +x, +e, +d}:
      +t4 = Nt.Exp.run(e, ls, m, gs, pg)
      -t3: Nt.State = Nt.State{m, gs, pg, max, oks}
      -t2: Nt.State = Nt.State{m, gs, pg, max, Nil{}}
      By.maybe(Nt.Place, Te2.place.run(a, ls, m, gs, pg, x), p2 => ResRel(Nt.Res.place(p2, p => Nt.Res.byte(t4, b => Nt.Res.state(Nt.State.put(t3, p, b), s2 => Nt.Ins.run(n0, d, ls, s2, fs)))), Nt.Res.place(p2, p => Nt.Res.byte(t4, b => Nt.Res.state(Nt.State.put(t2, p, b), s2 => Nt.Ins.run(n0, d, ls, s2, fs))))), {==}, +x2 => By.maybe(Nt.Wd, t4, w2 => ResRel(Nt.Res.byte(w2, b => Nt.Res.state(Nt.State.put(t3, x2, b), s2 => Nt.Ins.run(n0, d, ls, s2, fs))), Nt.Res.byte(w2, b => Nt.Res.state(Nt.State.put(t2, x2, b), s2 => Nt.Ins.run(n0, d, ls, s2, fs)))), {==}, w0 => res.byte.rel.wd(w0, b => Nt.Res.state(Nt.State.put(t3, x2, b), s2 => Nt.Ins.run(n0, d, ls, s2, fs)), b => Nt.Res.state(Nt.State.put(t2, x2, b), s2 => Nt.Ins.run(n0, d, ls, s2, fs)), +b => {\{Nt.Place: +a3 => i2 => By.maybe(Nt.Wd, Nt.Raw.put(i2, Nt.Mem.get(m, a3), b), rw => ResRel(Nt.Res.state(Nt.State.put.of(rw, t3, a3), s2 => Nt.Ins.run(n0, d, ls, s2, fs)), Nt.Res.state(Nt.State.put.of(rw, t2, a3), s2 => Nt.Ins.run(n0, d, ls, s2, fs))), {==}, +w22 => state.store.if.rel(Nt.Mem.has(a3, pg) && Bool.not(Nat.is_eq(a3, Nt.Flat.at())), a3, w22, m, gs, pg, max, oks, s2 => Nt.Ins.run(n0, d, ls, s2, fs), s2 => Nt.Ins.run(n0, d, ls, s2, fs), ins.run.all_true(n0, d, ls, Nt.Wds.set(m, a3, w22), gs, pg, max, oks, fs, ht))); \{}} : @p3: Nt.Place -> ResRel(Nt.Res.state(Nt.State.put(t3, p3, b), s2 => Nt.Ins.run(n0, d, ls, s2, fs)), Nt.Res.state(Nt.State.put(t2, p3, b), s2 => Nt.Ins.run(n0, d, ls, s2, fs)))}(x2))))
    case +n0 Nt.Ins.grow{+e, +d}:
      res.num.rel(Nt.Exp.run(e, ls, m, gs, pg),
        k => Nt.Res.made(Nt.State.grow(Nt.State{m, gs, pg, max, oks}, k), w => s2 => Te2.run.snoc(n0, d, ls, w, s2, fs)),
        k => Nt.Res.made(Nt.State.grow(Nt.State{m, gs, pg, max, Nil{}}, k), w => s2 => Te2.run.snoc(n0, d, ls, w, s2, fs)),
        +k => {\{False: oks0 => ht0 => ins.run.all_true(n0, d, Nt.Wds.snoc(ls, Nt.Wd.none{}), m, gs, pg, max, oks0, fs, ht0); \{True: \{Nil: _ => ins.run.all_true(n0, d, Te2.snoc.num(ls, pg), m, gs, Nat.add(k, pg), max, Nil{}, fs, Unit{}); \{Con: ok2 => +rest => \{Tuple: eok => hrest => (%Equal.sym(Bool, ok2, True{}, eok) : ResRel(Nt.Res.made(Nt.State.grow.ok(_, k, m, gs, pg, max, rest), w => s2 => Te2.run.snoc(n0, d, ls, w, s2, fs)), Nt.Ins.run(n0, d, Te2.snoc.num(ls, pg), Nt.State{m, gs, Nat.add(k, pg), max, Nil{}}, fs)); ins.run.all_true(n0, d, Te2.snoc.num(ls, pg), m, gs, Nat.add(k, pg), max, rest, fs, hrest)); \{}}; \{}}}; \{}}} : @in2: Bool -> @oks3: List<&2, Bool> -> @ht3: AllTrue(oks3) -> ResRel(Nt.Res.made(Nt.State.grow.if(in2, k, m, gs, pg, max, oks3), w => s2 => Te2.run.snoc(n0, d, ls, w, s2, fs)), Nt.Res.made(Nt.State.grow.if(in2, k, m, gs, pg, max, Nil{}), w => s2 => Te2.run.snoc(n0, d, ls, w, s2, fs)))}(Nat.is_le(Nat.add(k, pg), max), oks, ht))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      res.word.rel(Nt.Flat.get(Nt.Mem.get(m, Nt.Flat.at()), Nt.Exp.run(e, ls, m, gs, pg)),
        w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), Nt.State{m, gs, pg, max, oks}, fs),
        w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), Nt.State{m, gs, pg, max, Nil{}}, fs),
        w => ins.run.all_true(n0, d, Nt.Wds.snoc(ls, w), m, gs, pg, max, oks, fs, ht))
    case +n0 Nt.Ins.flat_set{+a, +e, +d}:
      +t6 = Nt.Mem.get(m, Nt.Flat.at())
      +t5 = Nt.Exp.run(a, ls, m, gs, pg)
      res.word.rel(Nt.Exp.run(e, ls, m, gs, pg),
        w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(t6, t5, w), Nt.State{m, gs, pg, max, oks}), s2 => Nt.Ins.run(n0, d, ls, s2, fs)),
        w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(t6, t5, w), Nt.State{m, gs, pg, max, Nil{}}), s2 => Nt.Ins.run(n0, d, ls, s2, fs)),
        w => By.maybe(Nt.Wd, Nt.Flat.set(t6, t5, w), w3 => ResRel(Nt.Res.state(Nt.State.flat.of(w3, Nt.State{m, gs, pg, max, oks}), s2 => Nt.Ins.run(n0, d, ls, s2, fs)), Nt.Res.state(Nt.State.flat.of(w3, Nt.State{m, gs, pg, max, Nil{}}), s2 => Nt.Ins.run(n0, d, ls, s2, fs))), {==}, x4 => ins.run.all_true(n0, d, ls, Nt.Wds.set(m, Nt.Flat.at(), x4), gs, pg, max, oks, fs, ht)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      +fl = Nt.Mem.get(m, Nt.Flat.at())
      +t8 = Nt.Wds.snoc(ls, Nt.Wd.num{Nt.Flat.pages(fl)})
      res.num.rel(Nt.Exp.run(e, ls, m, gs, pg),
        k => Nt.Res.made(Nt.State.flat.grow(Nt.State{m, gs, pg, max, oks}, k), w => s2 => Te2.run.snoc(n0, d, ls, w, s2, fs)),
        k => Nt.Res.made(Nt.State.flat.grow(Nt.State{m, gs, pg, max, Nil{}}, k), w => s2 => Te2.run.snoc(n0, d, ls, w, s2, fs)),
        +k => (+t7 = Nt.Wds.set(m, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.ws(fl), Nat.add(k, Nt.Flat.pages(fl))}); {\{False: oks02 => ht02 => ins.run.all_true(n0, d, Nt.Wds.snoc(ls, Nt.Wd.none{}), m, gs, pg, max, oks02, fs, ht02); \{True: \{Nil: _ => ins.run.all_true(n0, d, t8, t7, gs, pg, max, Nil{}, fs, Unit{}); \{Con: ok3 => +rest2 => \{Tuple: eok2 => hrest2 => (%Equal.sym(Bool, ok3, True{}, eok2) : ResRel(Nt.Res.made(Nt.State.flat.grow.ok(_, k, fl, m, gs, pg, max, rest2), w => s2 => Te2.run.snoc(n0, d, ls, w, s2, fs)), Nt.Ins.run(n0, d, t8, Nt.State{t7, gs, pg, max, Nil{}}, fs)); ins.run.all_true(n0, d, t8, t7, gs, pg, max, rest2, fs, hrest2)); \{}}; \{}}}; \{}}} : @in3: Bool -> @oks4: List<&2, Bool> -> @ht4: AllTrue(oks4) -> ResRel(Nt.Res.made(Nt.State.flat.grow.if(in3, k, fl, m, gs, pg, max, oks4), w => s2 => Te2.run.snoc(n0, d, ls, w, s2, fs)), Nt.Res.made(Nt.State.flat.grow.if(in3, k, fl, m, gs, pg, max, Nil{}), w => s2 => Te2.run.snoc(n0, d, ls, w, s2, fs)))}(Nat.is_le(Nat.add(k, Nt.Flat.pages(fl)), max), oks, ht)))
    case 0n Nt.Ins.call{_, _, _}:
      {==}
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      +t9: Nt.State = Nt.State{m, gs, pg, max, Nil{}}
      res.words.rel(Nt.Exp.runs(es, ls, m, gs, pg),
        +ws => Nt.Res.code(Te.code.find(fs, f, ws),
          b => Nt.Res.then(Te3.run.State(p, b, ws, m, gs, pg, max, oks, fs), w => s2 => Te.run.snoc(p, d, ls, w, s2, fs))),
        +ws => Nt.Res.code(Te.code.find(fs, f, ws),
          b => Nt.Res.then(Nt.Ins.run(p, b, ws, t9, fs), w => s2 => Te.run.snoc(p, d, ls, w, s2, fs))),
        +ws => res.code.rel(Te.code.find(fs, f, ws),
          b => Nt.Res.then(Te3.run.State(p, b, ws, m, gs, pg, max, oks, fs), w => s2 => Te.run.snoc(p, d, ls, w, s2, fs)),
          b => Nt.Res.then(Nt.Ins.run(p, b, ws, t9, fs), w => s2 => Te.run.snoc(p, d, ls, w, s2, fs)),
          +b => res.then.rel(Te3.run.State(p, b, ws, m, gs, pg, max, oks, fs), Nt.Ins.run(p, b, ws, t9, fs),
            w => s2 => Te.run.snoc(p, d, ls, w, s2, fs),
            w => s2 => Te.run.snoc(p, d, ls, w, s2, fs),
            ins.run.all_true(p, b, ws, m, gs, pg, max, oks, fs, ht),
            w => m2 => gs2 => pg2 => max2 => oks2 => ht2 => ins.run.all_true(1n+p, d, Nt.Wds.snoc(ls, w), m2, gs2, pg2, max2, oks2, fs, ht2))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, _, _, +d}:
      res.fix.rel(Te2.run.run(o, x, ls, m, gs, pg, y), Nt.Exp.run(a, ls, m, gs, pg),
        w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), Nt.State{m, gs, pg, max, oks}, fs),
        w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), Nt.State{m, gs, pg, max, Nil{}}, fs),
        u => Nt.Res.more{}, u => Nt.Res.more{},
        w => ins.run.all_true(0n, d, Nt.Wds.snoc(ls, w), m, gs, pg, max, oks, fs, ht), {==})
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      +t11 = Nt.Exp.runs(es, ls, m, gs, pg)
      +t10: Nt.State = Nt.State{m, gs, pg, max, Nil{}}
      res.fix.rel(Te2.run.run(o, x, ls, m, gs, pg, y), Nt.Exp.run(a, ls, m, gs, pg),
        w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), Nt.State{m, gs, pg, max, oks}, fs),
        w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), t10, fs),
        u => Nt.Res.words(t11, +ws => Nt.Res.code(Te.code.find(fs, f, ws),
          b => Nt.Res.need(Te3.run.State(p, b, ws, m, gs, pg, max, oks, fs), w => s2 => Te.run.snoc(p, d, ls, w, s2, fs)))),
        u => Nt.Res.words(t11, +ws => Nt.Res.code(Te.code.find(fs, f, ws),
          b => Nt.Res.need(Nt.Ins.run(p, b, ws, t10, fs), w => s2 => Te.run.snoc(p, d, ls, w, s2, fs)))),
        +w => ins.run.all_true(1n+p, d, Nt.Wds.snoc(ls, w), m, gs, pg, max, oks, fs, ht),
        res.words.rel(t11,
          +ws => Nt.Res.code(Te.code.find(fs, f, ws),
            b => Nt.Res.need(Te3.run.State(p, b, ws, m, gs, pg, max, oks, fs), w => s2 => Te.run.snoc(p, d, ls, w, s2, fs))),
          +ws => Nt.Res.code(Te.code.find(fs, f, ws),
            b => Nt.Res.need(Nt.Ins.run(p, b, ws, t10, fs), w => s2 => Te.run.snoc(p, d, ls, w, s2, fs))),
          +ws => res.code.rel(Te.code.find(fs, f, ws),
            b => Nt.Res.need(Te3.run.State(p, b, ws, m, gs, pg, max, oks, fs), w => s2 => Te.run.snoc(p, d, ls, w, s2, fs)),
            b => Nt.Res.need(Nt.Ins.run(p, b, ws, t10, fs), w => s2 => Te.run.snoc(p, d, ls, w, s2, fs)),
            +b => res.need.rel(Te3.run.State(p, b, ws, m, gs, pg, max, oks, fs), Nt.Ins.run(p, b, ws, t10, fs),
              w => s2 => Te.run.snoc(p, d, ls, w, s2, fs),
              w => s2 => Te.run.snoc(p, d, ls, w, s2, fs),
              ins.run.all_true(p, b, ws, m, gs, pg, max, oks, fs, ht),
              w => m2 => gs2 => pg2 => max2 => oks2 => ht2 => ins.run.all_true(1n+p, d, Nt.Wds.snoc(ls, w), m2, gs2, pg2, max2, oks2, fs, ht2)))))
    case 0n Nt.Ins.jump{_, _}:
      {==}
    case 1n+p Nt.Ins.jump{+f, +es}:
      res.words.rel(Nt.Exp.runs(es, ls, m, gs, pg),
        +ws => Nt.Res.code(Te3.code.find(fs, f, ws), b => Te3.run.State(p, b, ws, m, gs, pg, max, oks, fs)),
        +ws => Nt.Res.code(Te3.code.find(fs, f, ws), b => Nt.Ins.run(p, b, ws, Nt.State{m, gs, pg, max, Nil{}}, fs)),
        +ws => res.code.rel(Te3.code.find(fs, f, ws),
          b => Te3.run.State(p, b, ws, m, gs, pg, max, oks, fs),
          b => Nt.Ins.run(p, b, ws, Nt.State{m, gs, pg, max, Nil{}}, fs),
          b => ins.run.all_true(p, b, ws, m, gs, pg, max, oks, fs, ht)))
    case 0n Nt.Ins.goto{_, _}:
      {==}
    case 1n+p Nt.Ins.goto{+i, +es}:
      +t13 = Nt.Exp.run(i, ls, m, gs, pg)
      -t12: Nt.State = Nt.State{m, gs, pg, max, Nil{}}
      res.words.rel(Nt.Exp.runs(es, ls, m, gs, pg),
        +ws => Nt.Res.word(t13, x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Te3.run.State(p, b, ws, m, gs, pg, max, oks, fs))),
        +ws => Nt.Res.word(t13, x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, t12, fs))),
        +ws => res.word.rel(t13,
          x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Te3.run.State(p, b, ws, m, gs, pg, max, oks, fs)),
          x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, t12, fs)),
          x => {\{None: {==}; \{Some: \{Nt.Fun: _ => m3 => +c2 => By.bool(Nat.is_eq(m3, List.length(&2, Nt.Wd, ws)), ok => ResRel(Nt.Res.goto.if(ok, c2, b => Te3.run.State(p, b, ws, m, gs, pg, max, oks, fs)), Nt.Res.goto.if(ok, c2, b => Nt.Ins.run(p, b, ws, t12, fs))), ins.run.all_true(p, c2, ws, m, gs, pg, max, oks, fs, ht), {==}); \{}}; \{}}} : @d2: Maybe<&2, Nt.Fun> -> ResRel(Nt.Res.goto(d2, List.length(&2, Nt.Wd, ws), b => Te3.run.State(p, b, ws, m, gs, pg, max, oks, fs)), Nt.Res.goto(d2, List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, t12, fs)))}(Nt.Fun.named(fs, Nt.Wd.fn(x)))))
    case _ Nt.Ins.ret{+e}:
      res.word.rel(Nt.Exp.run(e, ls, m, gs, pg),
        w => Nt.Res.ret{w, Nt.State{m, gs, pg, max, oks}},
        w => Nt.Res.ret{w, Nt.State{m, gs, pg, max, Nil{}}},
        w => ({==}, ht))
    case _ Nt.Ins.trap{}:
      {==}

def TurnRel(t1: Nt.Turn, t2: Nt.Turn) -> Data:
  match t1:
    case Nt.Turn.ask{q, Nt.State{m, gs, pg, max, oks}}:
      K.P2({Nt.Turn.ask{q, Nt.State{m, gs, pg, max, Nil{}}} == t2 : Nt.Turn}, AllTrue(oks))
    case Nt.Turn.halt{q}:
      {Nt.Turn.halt{q} == t2 : Nt.Turn}
    case Nt.Turn.memory{}:
      {Nt.Turn.memory{} == t2 : Nt.Turn}
    case Nt.Turn.none{}:
      {Nt.Turn.none{} == t2 : Nt.Turn}
    case Nt.Turn.trap{}:
      {Nt.Turn.trap{} == t2 : Nt.Turn}
    case Nt.Turn.wrong{}:
      {Nt.Turn.wrong{} == t2 : Nt.Turn}
    case Nt.Turn.more{}:
      {Nt.Turn.more{} == t2 : Nt.Turn}

def turn.then.rel(r1: Nt.Res, r2: Nt.Res, -f1: Nt.Wd -> Nt.State -> Nt.Turn, -f2: Nt.Wd -> Nt.State -> Nt.Turn,
  hr: ResRel(r1, r2),
  go: @+w: Nt.Wd -> @+ws: List<&2, Nt.Wd> -> @+gs: List<&2, Nt.Wd> -> @+pg: Nat -> @+max: Nat -> @+oks: List<&2, Bool> ->
    AllTrue(oks) -> TurnRel(f1(w)(Nt.State{ws, gs, pg, max, oks}), f2(w)(Nt.State{ws, gs, pg, max, Nil{}}))) ->
  TurnRel(Nt.Turn.then(r1, f1), Nt.Turn.then(r2, f2)):
  match r1 hr:
    case Nt.Res.ret{+w, Nt.State{+m, +gs, +pg, +max, +oks}} Tuple{e, ho}:
      %e : TurnRel(Nt.Turn.then(Nt.Res.ret{w, Nt.State{m, gs, pg, max, oks}}, f1), Nt.Turn.then(_, f2))
      go(w)(m)(gs)(pg)(max)(oks)(ho)
    case Nt.Res.trap{} e:
      %e : TurnRel(Nt.Turn.then(Nt.Res.trap{}, f1), Nt.Turn.then(_, f2))
      {==}
    case Nt.Res.wrong{} e:
      %e : TurnRel(Nt.Turn.then(Nt.Res.wrong{}, f1), Nt.Turn.then(_, f2))
      {==}
    case Nt.Res.more{} e:
      %e : TurnRel(Nt.Turn.then(Nt.Res.more{}, f1), Nt.Turn.then(_, f2))
      {==}

def turn.read.rel(bs: Maybe<&2, List<&2, Word(8n)>>, -f1: List<&2, Word(8n)> -> Nt.Turn, -f2: List<&2, Word(8n)> -> Nt.Turn,
  go: @+x: List<&2, Word(8n)> -> TurnRel(f1(x), f2(x))) -> TurnRel(Nt.Turn.read(bs, f1), Nt.Turn.read(bs, f2)):
  match bs:
    case None{}:
      {==}
    case Some{+x}:
      go(x)

def turn.status.rel(w: Nt.Wd, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +oks: List<&2, Bool>,
  ht: AllTrue(oks)) ->
  TurnRel(Nt.Turn.status(w, Nt.State{m, gs, pg, max, oks}), Nt.Turn.status(w, Nt.State{m, gs, pg, max, Nil{}})):
  match w:
    case Nt.Wd.num{0n}:
      turn.read.rel(Nt.Mem.read(m, pg, Nt.Mem.get(m, 0n)), bs => Nt.Turn.halt{bs}, bs => Nt.Turn.halt{bs}, +bs => {==})
    case Nt.Wd.num{1n}:
      {==}
    case Nt.Wd.num{2n}:
      {==}
    case Nt.Wd.num{3n}:
      turn.read.rel(Nt.Mem.read(m, pg, Nt.Mem.get(m, 0n)),
        bs => Nt.Turn.ask{bs, Nt.State{m, gs, pg, max, oks}},
        bs => Nt.Turn.ask{bs, Nt.State{m, gs, pg, max, Nil{}}},
        +bs => ({==}, ht))
    case Nt.Wd.num{4n+_}:
      {==}
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}
def turn.call.rel(+n: Nat, +u: Nat, +ws: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>,
  ht: AllTrue(oks), -f1: Nt.Wd -> Nt.State -> Nt.Turn, -f2: Nt.Wd -> Nt.State -> Nt.Turn,
  go: @+w: Nt.Wd -> @+m2: List<&2, Nt.Wd> -> @+gs2: List<&2, Nt.Wd> -> @+pg2: Nat -> @+max2: Nat -> @+oks2: List<&2, Bool> ->
    AllTrue(oks2) -> TurnRel(f1(w)(Nt.State{m2, gs2, pg2, max2, oks2}), f2(w)(Nt.State{m2, gs2, pg2, max2, Nil{}}))) ->
  TurnRel(Nt.Turn.call(n, u, ws, Nt.State{m, gs, pg, max, oks}, fs, f1),
          Nt.Turn.call(n, u, ws, Nt.State{m, gs, pg, max, Nil{}}, fs, f2)):
  +t1 = Te.code.find(fs, u, ws)
  turn.then.rel(
    Nt.Res.code(t1, c => Te3.run.State(n, c, ws, m, gs, pg, max, oks, fs)),
    Nt.Res.code(t1, c => Nt.Ins.run(n, c, ws, Nt.State{m, gs, pg, max, Nil{}}, fs)),
    f1, f2,
    res.code.rel(t1,
      c => Te3.run.State(n, c, ws, m, gs, pg, max, oks, fs),
      c => Nt.Ins.run(n, c, ws, Nt.State{m, gs, pg, max, Nil{}}, fs),
      c => ins.run.all_true(n, c, ws, m, gs, pg, max, oks, fs, ht)),
    go)

def program.turn.all_true(+n: Nat, p: Nt.Program, +i: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +oks: List<&2, Bool>,
  ht: AllTrue(oks)) ->
  TurnRel(Nt.Program.turn(n, p, i, Nt.State{m, gs, pg, max, oks}), Nt.Program.turn(n, p, i, Nt.State{m, gs, pg, max, Nil{}})):
  match p:
    case Nt.Program{+ps, +alloc, +run, _, _}:
      +fs = Nt.Parts.funs(ps)
      +k = List.length(&2, Word(8n), i)
      By.bool(Nt.Nat.fits(k), ok2 => TurnRel(Nt.Turn.sized(ok2, u => Nt.Turn.call(n, alloc, [Nt.Wd.num{k}], Nt.State{m, gs, pg, max, oks}, fs, w => t => Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, i), t2 => call.adr(n, run, a, k, t2, fs))))), Nt.Turn.sized(ok2, u => Nt.Turn.call(n, alloc, [Nt.Wd.num{k}], Nt.State{m, gs, pg, max, Nil{}}, fs, w => t => Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, i), t2 => call.adr(n, run, a, k, t2, fs)))))), turn.call.rel(n, alloc, [Nt.Wd.num{k}], m, gs, pg, max, oks, fs, ht, w => t => Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, i), t2 => call.adr(n, run, a, k, t2, fs))), w => t => Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, i), t2 => call.adr(n, run, a, k, t2, fs))), w => +m1 => +gs1 => +pg1 => +max1 => +oks1 => ht1 => {\{Nt.Wd.none: {==}; \{Nt.Wd.adr: +a2 => (+t1 = Nt.Mem.put(Nt.Bytes.words(i), m1, a2); By.bool(Nat.is_lt(Nt.Flat.at(), a2) && Nt.Mem.has_bytes(a2, k, pg1), ok => TurnRel(Nt.Turn.state(Nt.State.write.if(ok, Nt.State{t1, gs1, pg1, max1, oks1}), t2 => call.adr(n, run, a2, k, t2, fs)), Nt.Turn.state(Nt.State.write.if(ok, Nt.State{t1, gs1, pg1, max1, Nil{}}), t2 => call.adr(n, run, a2, k, t2, fs))), turn.call.rel(n, run, [Nt.Wd.adr{a2}, Nt.Wd.num{k}], t1, gs1, pg1, max1, oks1, fs, ht1, st => t3 => Nt.Turn.status(st, t3), st => t3 => Nt.Turn.status(st, t3), st => m2 => gs2 => pg2 => max2 => oks2 => ht2 => turn.status.rel(st, m2, gs2, pg2, max2, oks2, ht2)), {==})); \{Nt.Wd.ptr: _ => _ => _ => _ => {==}; \{Nt.Wd.ctor: _ => {==}; \{Nt.Wd.odd: _ => {==}; \{Nt.Wd.lab: _ => {==}; \{Nt.Wd.rfl: {==}; \{Nt.Wd.opq: {==}; \{Nt.Wd.nil: {==}; \{Nt.Wd.nat: _ => {==}; \{Nt.Wd.word: _ => _ => {==}; \{Nt.Wd.u32: _ => {==}; \{Nt.Wd.fun: _ => {==}; \{Nt.Wd.exp: _ => {==}; \{Nt.Wd.hdr: _ => _ => {==}; \{Nt.Wd.fwd: _ => {==}; \{Nt.Wd.num: _ => {==}; \{Nt.Wd.arr: _ => _ => _ => _ => {==}; \{Nt.Wd.flat: _ => _ => {==}; \{Nt.Wd.slot: _ => _ => {==}; \{Nt.Wd.raw: _ => {==}; \{}}}}}}}}}}}}}}}}}}}}}} : @w2: Nt.Wd -> TurnRel(Nt.Turn.alloced(w2, +a => Nt.Turn.state(Nt.State.write(Nt.State{m1, gs1, pg1, max1, oks1}, a, i), t2 => call.adr(n, run, a, k, t2, fs))), Nt.Turn.alloced(w2, +a => Nt.Turn.state(Nt.State.write(Nt.State{m1, gs1, pg1, max1, Nil{}}, a, i), t2 => call.adr(n, run, a, k, t2, fs))))}(w)), {==})

def program.turns.all_true(+rs: List<&2, List<&2, Word(8n)>>, t1: Nt.Turn, +t2: Nt.Turn, +n: Nat, +p: Nt.Program, hr: TurnRel(t1, t2)) ->
  {Nt.Program.turns(rs, t1, n, p) == Nt.Program.turns(rs, t2, n, p) : Nt.End}:
  match rs t1 hr:
    case Nil{} Nt.Turn.ask{+q, Nt.State{+m, +gs, +pg, +max, +oks}} Tuple{e, _}:
      %e : {Nt.Program.turns(Nil{}, Nt.Turn.ask{q, Nt.State{m, gs, pg, max, oks}}, n, p) == Nt.Program.turns(Nil{}, _, n, p) : Nt.End}
      {==}
    case Con{+r, +rest} Nt.Turn.ask{+q, Nt.State{+m, +gs, +pg, +max, +oks}} Tuple{e, ho}:
      +t3 = Nt.Program.turn(n, p, r, Nt.State{m, gs, pg, max, oks})
      %e : {Nt.Program.turns(Con{r, rest}, Nt.Turn.ask{q, Nt.State{m, gs, pg, max, oks}}, n, p) == Nt.Program.turns(Con{r, rest}, _, n, p) : Nt.End}
      %program.turns.all_true(rest, t3, Nt.Program.turn(n, p, r, Nt.State{m, gs, pg, max, Nil{}}), n, p,
          program.turn.all_true(n, p, r, m, gs, pg, max, oks, ho)) : {Nt.End.after(q, Nt.Program.turns(rest, t3, n, p)) == Nt.End.after(q, _) : Nt.End}
      {==}
    case _ Nt.Turn.halt{+q} e:
      %e : {Nt.Program.turns(rs, Nt.Turn.halt{q}, n, p) == Nt.Program.turns(rs, _, n, p) : Nt.End}
      {==}
    case _ Nt.Turn.memory{} e:
      %e : {Nt.Program.turns(rs, Nt.Turn.memory{}, n, p) == Nt.Program.turns(rs, _, n, p) : Nt.End}
      {==}
    case _ Nt.Turn.none{} e:
      %e : {Nt.Program.turns(rs, Nt.Turn.none{}, n, p) == Nt.Program.turns(rs, _, n, p) : Nt.End}
      {==}
    case _ Nt.Turn.trap{} e:
      %e : {Nt.Program.turns(rs, Nt.Turn.trap{}, n, p) == Nt.Program.turns(rs, _, n, p) : Nt.End}
      {==}
    case _ Nt.Turn.wrong{} e:
      %e : {Nt.Program.turns(rs, Nt.Turn.wrong{}, n, p) == Nt.Program.turns(rs, _, n, p) : Nt.End}
      {==}
    case _ Nt.Turn.more{} e:
      %e : {Nt.Program.turns(rs, Nt.Turn.more{}, n, p) == Nt.Program.turns(rs, _, n, p) : Nt.End}
      {==}

# LAW: When AllTrue(oks), Nt.Program.run gives the exact same result as with oks = Nil{}
def program.run.all_true(+n: Nat, p: Nt.Program, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +max: Nat, +oks: List<&2, Bool>,
  ht: AllTrue(oks)) ->
  {Nt.Program.run(n, p, i, rs, max, oks) == Nt.Program.run(n, p, i, rs, max, Nil{}) : Nt.End}:
  match p:
    case Nt.Program{+ps, +alloc, +run, +gs, +pages}:
      +pr : Nt.Program = p
      +t2 = Nt.Program.turn(n, pr, i, Nt.State{Nil{}, gs, pages, max, oks})
      +t1 = Nt.Program.turn(n, pr, i, Nt.State{Nil{}, gs, pages, max, Nil{}})
      By.bool(Nat.is_le(pages, max), ok => {Nt.Program.run.if(ok, u => Nt.Program.turns(rs, t2, n, pr)) == Nt.Program.run.if(ok, u => Nt.Program.turns(rs, t1, n, pr)) : Nt.End}, program.turns.all_true(rs, t2, t1, n, pr, program.turn.all_true(n, pr, i, Nil{}, gs, pages, max, oks, ht)), {==})
