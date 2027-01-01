# collector: a round of Rt.scan is some steps
# ============================================
#
# ./scan_code.bend for one round under a rule (./round_kit.bend): what Rt.follow does, what the round does for one word, and the round

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/checked.bend as Ck
import ../../Native/proofs/hop.bend as Ho
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_fits.bend as Ft
import ./gc_held.bend as Hd
import ./gc_move.bend as Mv0
import ./gc_pass.bend as Ps0
import ./scan_steps.bend as S
import ./scan_code.bend as Sd
import ./round_kit.bend as Rk
import ./round_does.bend as D0
import ./round_move.bend as Mv
import ./round_pass.bend as Ps

def Ws() -> Data:
  List<&2, Nt.Wd>

# the registers that a scan leaves, the engine, the program, and the end of the words that the steps reach
type Env is Data:
  Env{hp: Nt.Wd, lim: Nt.Wd, us: List<&2, Nt.Wd>, g: Hp.Eng, fs: List<&2, Nt.Fun>, end: Nat}

def Env.fine(v: Env) -> Data:
  match v:
    case Env{_, _, _, +g, +fs, +end}:
      Sp.And(Sp.Le(end, Nat.mul(Hp.Eng.pages(g), Nt.Page.words())), Sp.And(Ft.Cap(Sp.Pages.most(), end), Sp.And({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>},
        Sp.And({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.move()}) == Some{Rt.Fun.move()} : Maybe<&2, Nt.Fun>}, Sp.And({Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.copy()}) == Some{Rt.Fun.copy()} : Maybe<&2, Nt.Fun>},
          {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.follow()}) == Some{Rt.Fun.follow()} : Maybe<&2, Nt.Fun>})))))

def Env.end(v: Env) -> Nat:
  match v:
    case Env{_, _, _, _, _, end}:
      end

def Env.fs(v: Env) -> List<&2, Nt.Fun>:
  match v:
    case Env{_, _, _, _, fs, _}:
      fs

# the state with the words m while the cells from lo to hi move, up to top
def Env.state(v: Env, +lo: Nat, +hi: Nat, +m: Ws(), +top: Nat) -> Nt.State:
  match v:
    case Env{hp, lim, us, +g, _, _}:
      Rk.State.of(m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g)

def Move(+rl: Ck.Rule, +v: Env, +lo: Nat, +hi: Nat, +k: Nat, +w: Nt.Wd, +m: Ws(), +top: Nat) -> Nt.Res:
  D0.Fn.run(rl, k, Nt.Fn.rt{Rt.Rt.move()}, [w], Env.state(v, lo, hi, m, top), Env.fs(v))

def Follow(+rl: Ck.Rule, +v: Env, +lo: Nat, +hi: Nat, +k: Nat, +a: Nat, +m: Ws(), +top: Nat) -> Nt.Res:
  D0.Fn.run(rl, k, Nt.Fn.rt{Rt.Rt.follow()}, [Nt.Wd.adr{a}], Env.state(v, lo, hi, m, top), Env.fs(v))

def move.old(+rl: Ck.Rule, v: Env, +lo: Nat, +hi: Nat, +s: Nat, +m: Ws(), +top: Nat, +t: Nt.Cell, +d: Bool, +o: Bool, +b: Nat, +to: Nat, fv: Env.fine(v), +sz: Rk.Span(rl, lo, hi), +low: Sp.Le(2n, lo), +mark: {Nt.Mem.get(m, b) == Nt.Wd.fwd{to} : Nt.Wd}, +l: Sp.Le(lo, b), +h: Sp.Le(1n+b, hi), +lb: Sp.Le(1n+b, Env.end(v)), +lt: Sp.Le(1n+to, Env.end(v))) ->
  {Move(rl, v, lo, hi, 1n+s, Nt.Wd.ptr{t, d, b, o}, m, top) == Nt.Res.ret{Nt.Wd.ptr{t, d, to, o}, Env.state(v, lo, hi, m, top)} : Nt.Res}:
  match v fv:
    case Env{+hp, +lim, +us, +g, +fs, +end} Tuple{+e, Tuple{+c, Tuple{+fs1, Tuple{+fm, Tuple{+fc, +ff}}}}}:
      Mv.move.old(rl, s, t, d, o, b, to, m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g, fs, fm, end, e, c, mark, lb, lt, K.le.trans(2n, lo, b, low, l), Rk.span.at(rl, lo, hi, b, 1n, sz, l, h))

def move.new(+rl: Ck.Rule, v: Env, +lo: Nat, +hi: Nat, +s: Nat, +m: Ws(), +top: Nat, +t: Nt.Cell, +d: Bool, +o: Bool, +b: Nat, +k: Nat, fv: Env.fine(v), +sz: Rk.Span(rl, lo, hi), +quiet: {Nt.Test.run(Nt.Test.fwd{}, Nt.Mem.get(m, b), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}, +size: {Nt.Op.size.of(t, Nt.Mem.get(m, b)) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}, +some: Sp.Le(1n, k), +la: Sp.Le(Nat.add(k, b), top), +hi1: Sp.Le(Nat.add(k, top), Env.end(v)), +two: Sp.Le(2n, b), +l: Sp.Le(lo, b), +lh: Sp.Le(Nat.add(k, b), hi), +lp: Sp.Le(k, s), +fr: Rk.Free(rl, top, k)) ->
  {Move(rl, v, lo, hi, 1n+s, Nt.Wd.ptr{t, d, b, o}, m, top) == Nt.Res.ret{Nt.Wd.ptr{t, d, top, o}, Env.state(v, lo, hi, Mv0.Mem.moved(k, m, b, top), Nat.add(k, top))} : Nt.Res}:
  match v fv:
    case Env{+hp, +lim, +us, +g, +fs, +end} Tuple{+e, Tuple{+c, Tuple{+fs1, Tuple{+fm, Tuple{+fc, +ff}}}}}:
      Mv.move.cell(rl, s, t, d, o, b, k, m, hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us, g, fs, fm, fc, end, e, c, quiet, size, some, la, hi1, two, lp, fr, Rk.span.at(rl, lo, hi, b, k, sz, l, lh))

def env.plain(+rl: Ck.Rule, v: Env, +lo: Nat, +hi: Nat, +q: Nat, +a: Nat, +m: Ws(), +top: Nat, fv: Env.fine(v), +le: Sp.Le(1n+a, Env.end(v)), +no: {Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(m, a), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}, +two: Sp.Le(2n, a), +fr: Rk.Free(rl, a, 1n)) ->
  {Follow(rl, v, lo, hi, 1n+q, a, m, top) == Nt.Res.ret{Nt.Wd.num{0n}, Env.state(v, lo, hi, m, top)} : Nt.Res}:
  match v fv:
    case Env{+hp, +lim, +us, +g, +fs, +end} Tuple{+e, Tuple{+c, Tuple{+fs1, Tuple{+fm, Tuple{+fc, +ff}}}}}:
      Ps.follow.plain(rl, q, a, m, hp, lim, lo, hi, top, us, g, fs, ff, end, e, c, le, no, two, fr)

def env.out(+rl: Ck.Rule, v: Env, +lo: Nat, +hi: Nat, +q: Nat, +a: Nat, +m: Ws(), +top: Nat, fv: Env.fine(v), +le: Sp.Le(1n+a, Env.end(v)), +t: Nt.Cell, +d: Bool, +o: Bool, +b: Nat, +ew: {Nt.Mem.get(m, a) == Nt.Wd.ptr{t, d, b, o} : Nt.Wd}, +ord: Sp.Le(lo, hi), +fb: {Nt.Nat.fits(b) == True{} : Bool}, +out: Sp.Alt(Sp.Le(1n+b, lo), Sp.Le(hi, b)), +two: Sp.Le(2n, a), +fr: Rk.Free(rl, a, 1n)) ->
  {Follow(rl, v, lo, hi, 1n+q, a, m, top) == Nt.Res.ret{Nt.Wd.num{0n}, Env.state(v, lo, hi, m, top)} : Nt.Res}:
  match v fv:
    case Env{+hp, +lim, +us, +g, +fs, +end} Tuple{+e, Tuple{+c, Tuple{+fs1, Tuple{+fm, Tuple{+fc, +ff}}}}}:
      Ps.follow.out(rl, q, a, m, hp, lim, lo, hi, top, us, g, fs, ff, end, e, c, le, t, d, o, b, ew, ord, fb, out, two, fr)

def env.old(+rl: Ck.Rule, v: Env, +lo: Nat, +hi: Nat, +q: Nat, +a: Nat, +m: Ws(), +top: Nat, fv: Env.fine(v), +le: Sp.Le(1n+a, Env.end(v)), +two: Sp.Le(2n, a), +t: Nt.Cell, +d: Bool, +o: Bool, +b: Nat, +ew: {Nt.Mem.get(m, a) == Nt.Wd.ptr{t, d, b, o} : Nt.Wd}, +lb: Sp.Le(b, Env.end(v)), +z: Nat, +m2: Ws(), +call: {Move(rl, v, lo, hi, q, Nt.Wd.ptr{t, d, b, o}, m, top) == Nt.Res.ret{Nt.Wd.ptr{t, d, z, o}, Env.state(v, lo, hi, m2, top)} : Nt.Res}, +l: Sp.Le(lo, b), +h: Sp.Le(1n+b, hi), +fr: Rk.Free(rl, a, 1n)) ->
  {Follow(rl, v, lo, hi, 1n+q, a, m, top) == Nt.Res.ret{Nt.Wd.num{0n}, Env.state(v, lo, hi, Nt.Wds.set(m2, a, Nt.Wd.ptr{t, d, z, o}), top)} : Nt.Res}:
  match v fv:
    case Env{+hp, +lim, +us, +g, +fs, +end} Tuple{+e, Tuple{+c, Tuple{+fs1, Tuple{+fm, Tuple{+fc, +ff}}}}}:
      Ps.follow.old(rl, q, a, m, hp, lim, lo, hi, top, us, g, fs, ff, end, e, c, le, two, t, d, o, b, ew, l, h, lb, z, m2, top, call, K.le.refl(top), fr)

def env.new(+rl: Ck.Rule, v: Env, +lo: Nat, +hi: Nat, +q: Nat, +a: Nat, +m: Ws(), +top: Nat, fv: Env.fine(v), +le: Sp.Le(1n+a, Env.end(v)), +two: Sp.Le(2n, a), +t: Nt.Cell, +d: Bool, +o: Bool, +b: Nat, +ew: {Nt.Mem.get(m, a) == Nt.Wd.ptr{t, d, b, o} : Nt.Wd}, +lb: Sp.Le(b, Env.end(v)), +z: Nat, +m2: Ws(), +y: Nat, +call: {Move(rl, v, lo, hi, q, Nt.Wd.ptr{t, d, b, o}, m, top) == Nt.Res.ret{Nt.Wd.ptr{t, d, z, o}, Env.state(v, lo, hi, m2, 1n+y)} : Nt.Res}, +l: Sp.Le(lo, b), +h: Sp.Le(1n+b, hi), +more: Sp.Le(top, y), +ly: Sp.Le(y, Env.end(v)), +fr: Rk.Free(rl, a, 1n)) ->
  {Follow(rl, v, lo, hi, 1n+q, a, m, top) == Follow(rl, v, lo, hi, q, y, Nt.Wds.set(m2, a, Nt.Wd.ptr{t, d, z, o}), 1n+y) : Nt.Res}:
  match v fv:
    case Env{+hp, +lim, +us, +g, +fs, +end} Tuple{+e, Tuple{+c, Tuple{+fs1, Tuple{+fm, Tuple{+fc, +ff}}}}}:
      Ps.follow.new(rl, q, a, m, hp, lim, lo, hi, top, us, g, fs, ff, end, e, c, le, two, t, d, o, b, ew, l, h, lb, z, m2, y, call, more, ly, fr)

# a call of it has gone some of the n steps from s on, and gave r; the steps that are left begin at the word x
def Went(+rl: Ck.Rule, +v: Env, +lo: Nat, +hi: Nat, +n: Nat, +s: S.Pass, +x: Nat, +r: Nt.Res) -> Data:
  Hp.Ex(Nat, n2 => Hp.Ex(S.Ws(), ws => Hp.Ex(Nat, top => Sp.And({r == Nt.Res.ret{Nt.Wd.num{0n}, Env.state(v, lo, hi, ws, top)} : Nt.Res},
    Sp.And({S.Pass.steps(n, s, lo, hi) == S.Pass.steps(n2, S.Pass{ws, top, x, False{}}, lo, hi) : S.Pass}, Sp.And(S.Fine(n2, S.Pass{ws, top, x, False{}}, lo, hi, Env.end(v)), Sp.And(Sp.Le(n2, n), Sp.And(Sp.Le(x, top), Sp.Le(top, Env.end(v))))))))))

def went.end(+rl: Ck.Rule, +v: Env, +lo: Nat, +hi: Nat, +n: Nat, +ws: S.Ws(), +top: Nat, +x: Nat, +r: Nt.Res, e: {r == Nt.Res.ret{Nt.Wd.num{0n}, Env.state(v, lo, hi, ws, top)} : Nt.Res}, f: S.Fine(n, S.Pass{ws, top, x, False{}}, lo, hi, Env.end(v)), xt: Sp.Le(x, top), te: Sp.Le(top, Env.end(v))) ->
  Went(rl, v, lo, hi, n, S.Pass{ws, top, x, False{}}, x, r):
  (n, (ws, (top, (e, ({==}, (f, (K.le.refl(n), (xt, te))))))))

# one step first: from s, which has more, to s1
def went.step(+rl: Ck.Rule, +v: Env, +lo: Nat, +hi: Nat, +p: Nat, +s: S.Pass, +s1: S.Pass, +x: Nat, +r: Nt.Res, +r1: Nt.Res, +m: {S.Pass.more(s) == True{} : Bool}, +e: {S.Pass.step(s, lo, hi) == s1 : S.Pass}, +er: {r == r1 : Nt.Res}, h: Went(rl, v, lo, hi, p, s1, x, r1)) -> Went(rl, v, lo, hi, 1n+p, s, x, r):
  (+n2, h1) = h
  (+ws, h2) = h1
  (+top, h3) = h2
  (a, h4) = h3
  (b, h5) = h4
  (f, h6) = h5
  (c, le) = h6
  (n2, (ws, (top, (Equal.trans(Nt.Res, r, r1, Nt.Res.ret{Nt.Wd.num{0n}, Env.state(v, lo, hi, ws, top)}, er, a),
    ((%Equal.sym(Bool, S.Pass.more(s), True{}, m) : {Bool.pick(S.Pass, _, S.Pass.steps(p, S.Pass.step(s, lo, hi), lo, hi), s) == S.Pass.steps(n2, S.Pass{ws, top, x, False{}}, lo, hi) : S.Pass};
      %Equal.sym(S.Pass, S.Pass.step(s, lo, hi), s1, e) : {S.Pass.steps(p, _, lo, hi) == S.Pass.steps(n2, S.Pass{ws, top, x, False{}}, lo, hi) : S.Pass}; b),
      (f, (K.le.succ(n2, p, c), le)))))))

def Follows(+rl: Ck.Rule, +v: Env, +lo: Nat, +hi: Nat, +n: Nat, +k: Nat, +ws: S.Ws(), +y: Nat, +x: Nat) -> Data:
  Went(rl, v, lo, hi, n, S.Pass{ws, 1n+y, x, True{}}, x, Follow(rl, v, lo, hi, k, y, ws, 1n+y))

# the word of a step of Rt.follow. next: the lemma for the steps after it
def Later(+rl: Ck.Rule, +v: Env, +lo: Nat, +hi: Nat, +p: Nat, +k: Nat, +x: Nat) -> Type:
  @+ws: S.Ws() -> @+y: Nat -> @+xy: Sp.Le(x, y) -> @+te: Sp.Le(1n+y, Env.end(v)) -> @+f: S.Fine(p, S.Pass{ws, 1n+y, x, True{}}, lo, hi, Env.end(v)) -> @+g: {S.Pass.more(S.Pass.steps(p, S.Pass{ws, 1n+y, x, True{}}, lo, hi)) == False{} : Bool} -> Follows(rl, v, lo, hi, p, k, ws, y, x)

def follow.stay(+rl: Ck.Rule, +v: Env, +lo: Nat, +hi: Nat, +p: Nat, +s: Nat, +ws: S.Ws(), +y: Nat, +x: Nat, +fv: Env.fine(v), +sz: Rk.Span(rl, lo, hi), +sx: Rk.Span(rl, x, Env.end(v)), +low: Sp.Le(2n, lo), +ord: Sp.Le(lo, hi), +high: Sp.Le(hi, Env.end(v)), +two: Sp.Le(2n, x), +xy: Sp.Le(x, y), +te: Sp.Le(1n+y, Env.end(v)), +deep: Sp.Le(hi, s), +f: S.Fine(p, S.Pass.step(S.Pass{ws, 1n+y, x, True{}}, lo, hi), lo, hi, Env.end(v)), +g: {S.Pass.more(S.Pass.steps(p, S.Pass.step(S.Pass{ws, 1n+y, x, True{}}, lo, hi), lo, hi)) == False{} : Bool}, +e: {S.Pass.at(Nt.Mem.get(ws, y), ws, y, 1n+y, x, lo, hi) == S.Pass{ws, 1n+y, x, False{}} : S.Pass}, +er: {Follow(rl, v, lo, hi, 2n+s, y, ws, 1n+y) == Nt.Res.ret{Nt.Wd.num{0n}, Env.state(v, lo, hi, ws, 1n+y)} : Nt.Res}) -> Follows(rl, v, lo, hi, 1n+p, 2n+s, ws, y, x):
  went.step(rl, v, lo, hi, p, S.Pass{ws, 1n+y, x, True{}}, S.Pass{ws, 1n+y, x, False{}}, x, Follow(rl, v, lo, hi, 2n+s, y, ws, 1n+y), Follow(rl, v, lo, hi, 2n+s, y, ws, 1n+y), {==}, e, {==},
    went.end(rl, v, lo, hi, p, ws, 1n+y, x, Follow(rl, v, lo, hi, 2n+s, y, ws, 1n+y), er, (%e : S.Fine(p, _, lo, hi, Env.end(v)); f), K.le.succ(x, y, xy), te))

def follow.old(+rl: Ck.Rule, +v: Env, +lo: Nat, +hi: Nat, +p: Nat, +s: Nat, +ws: S.Ws(), +y: Nat, +x: Nat, +fv: Env.fine(v), +sz: Rk.Span(rl, lo, hi), +sx: Rk.Span(rl, x, Env.end(v)), +low: Sp.Le(2n, lo), +ord: Sp.Le(lo, hi), +high: Sp.Le(hi, Env.end(v)), +two: Sp.Le(2n, x), +xy: Sp.Le(x, y), +te: Sp.Le(1n+y, Env.end(v)), +deep: Sp.Le(hi, s), +f: S.Fine(p, S.Pass.step(S.Pass{ws, 1n+y, x, True{}}, lo, hi), lo, hi, Env.end(v)), +g: {S.Pass.more(S.Pass.steps(p, S.Pass.step(S.Pass{ws, 1n+y, x, True{}}, lo, hi), lo, hi)) == False{} : Bool}, +t: Nt.Cell, +d: Bool, +b: Nat, +o: Bool, +c: Nat, +ew: {Nt.Mem.get(ws, y) == Nt.Wd.ptr{t, d, b, o} : Nt.Wd}, +l: Sp.Le(lo, b), +h: Sp.Le(1n+b, hi), +ef: {Nt.Mem.get(ws, b) == Nt.Wd.fwd{c} : Nt.Wd}, +lc: Sp.Le(1n+c, Env.end(v))) -> Follows(rl, v, lo, hi, 1n+p, 2n+s, ws, y, x):
  +ws2 = Nt.Wds.set(ws, y, Nt.Wd.ptr{t, d, c, o})
  +e = Sd.at.old(Nt.Mem.get(ws, y), t, d, b, o, c, ws, y, 1n+y, x, lo, hi, ew, l, h, ef)
  +lb = K.le.trans(1n+b, hi, Env.end(v), h, high)
  went.step(rl, v, lo, hi, p, S.Pass{ws, 1n+y, x, True{}}, S.Pass{ws2, 1n+y, x, False{}}, x, Follow(rl, v, lo, hi, 2n+s, y, ws, 1n+y), Nt.Res.ret{Nt.Wd.num{0n}, Env.state(v, lo, hi, ws2, 1n+y)}, {==}, e,
    env.old(rl, v, lo, hi, 1n+s, y, ws, 1n+y, fv, te, K.le.trans(2n, x, y, two, xy), t, d, o, b, ew, K.le.trans(b, 1n+b, Env.end(v), K.le.succ(b, b, K.le.refl(b)), lb), c, ws,
      move.old(rl, v, lo, hi, s, ws, 1n+y, t, d, o, b, c, fv, sz, low, ef, l, h, lb, lc), l, h, Rk.span.at(rl, x, Env.end(v), y, 1n, sx, xy, te)),
    went.end(rl, v, lo, hi, p, ws2, 1n+y, x, Nt.Res.ret{Nt.Wd.num{0n}, Env.state(v, lo, hi, ws2, 1n+y)}, {==}, (%e : S.Fine(p, _, lo, hi, Env.end(v)); f), K.le.succ(x, y, xy), te))

def follow.new(+rl: Ck.Rule, +v: Env, +lo: Nat, +hi: Nat, +p: Nat, +s: Nat, +ws: S.Ws(), +y: Nat, +x: Nat, +fv: Env.fine(v), +sz: Rk.Span(rl, lo, hi), +sx: Rk.Span(rl, x, Env.end(v)), +low: Sp.Le(2n, lo), +ord: Sp.Le(lo, hi), +high: Sp.Le(hi, Env.end(v)), +two: Sp.Le(2n, x), +xy: Sp.Le(x, y), +te: Sp.Le(1n+y, Env.end(v)), +deep: Sp.Le(hi, s), +f: S.Fine(p, S.Pass.step(S.Pass{ws, 1n+y, x, True{}}, lo, hi), lo, hi, Env.end(v)), +g: {S.Pass.more(S.Pass.steps(p, S.Pass.step(S.Pass{ws, 1n+y, x, True{}}, lo, hi), lo, hi)) == False{} : Bool}, next: Later(rl, v, lo, hi, p, 1n+s, x), +t: Nt.Cell, +d: Bool, +b: Nat, +o: Bool, k: Nat, +ew: {Nt.Mem.get(ws, y) == Nt.Wd.ptr{t, d, b, o} : Nt.Wd}, +l: Sp.Le(lo, b), +h: Sp.Le(1n+b, hi), +ef: {Nt.Test.run(Nt.Test.fwd{}, Nt.Mem.get(ws, b), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>},
  +ez: {Nt.Op.size.of(t, Nt.Mem.get(ws, b)) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}, +some: Sp.Le(1n, k), +lh: Sp.Le(Nat.add(k, b), hi), +lt: Sp.Le(Nat.add(k, b), 1n+y), +le: Sp.Le(Nat.add(k, 1n+y), Env.end(v))) -> Follows(rl, v, lo, hi, 1n+p, 2n+s, ws, y, x):
  match k:
    case 0n:
      K.ff(Follows(rl, v, lo, hi, 1n+p, 2n+s, ws, y, x), some)
    case 1n+(+j):
      +y2 = Nat.add(j, 1n+y)
      +ws2 = Nt.Wds.set(Mv0.Mem.moved(1n+j, ws, b, 1n+y), y, Nt.Wd.ptr{t, d, 1n+y, o})
      +e = Sd.at.new(Nt.Mem.get(ws, y), t, d, b, o, 1n+j, ws, y, 1n+y, x, lo, hi, ew, l, h, ef, ez)
      +lb = K.le.trans(1n+b, hi, Env.end(v), h, high)
      +up = L.le.up(j, 1n+y)
      went.step(rl, v, lo, hi, p, S.Pass{ws, 1n+y, x, True{}}, S.Pass{ws2, 1n+y2, x, True{}}, x, Follow(rl, v, lo, hi, 2n+s, y, ws, 1n+y), Follow(rl, v, lo, hi, 1n+s, y2, ws2, 1n+y2), {==}, e,
        env.new(rl, v, lo, hi, 1n+s, y, ws, 1n+y, fv, te, K.le.trans(2n, x, y, two, xy), t, d, o, b, ew, K.le.trans(b, 1n+b, Env.end(v), K.le.succ(b, b, K.le.refl(b)), lb), 1n+y, Mv0.Mem.moved(1n+j, ws, b, 1n+y), y2,
          move.new(rl, v, lo, hi, s, ws, 1n+y, t, d, o, b, 1n+j, fv, sz, ef, ez, some, lt, le, K.le.trans(2n, lo, b, low, l), l, lh, K.le.trans(1n+j, hi, s, K.le.trans(1n+j, Nat.add(1n+j, b), hi, K.le.add(1n+j, b), lh), deep), Rk.span.at(rl, x, Env.end(v), 1n+y, 1n+j, sx, K.le.succ(x, y, xy), le)), l, h,
          up, K.le.trans(y2, 1n+y2, Env.end(v), K.le.succ(y2, y2, K.le.refl(y2)), le), Rk.span.at(rl, x, Env.end(v), y, 1n, sx, xy, te)),
        next(ws2, y2, K.le.trans(x, 1n+y, y2, K.le.succ(x, y, xy), up), le, (%e : S.Fine(p, _, lo, hi, Env.end(v)); f), (%e : {S.Pass.more(S.Pass.steps(p, _, lo, hi)) == False{} : Bool}; g)))

def follow.word(+rl: Ck.Rule, +v: Env, +lo: Nat, +hi: Nat, +p: Nat, +s: Nat, +ws: S.Ws(), +y: Nat, +x: Nat, +fv: Env.fine(v), +sz: Rk.Span(rl, lo, hi), +sx: Rk.Span(rl, x, Env.end(v)), +low: Sp.Le(2n, lo), +ord: Sp.Le(lo, hi), +high: Sp.Le(hi, Env.end(v)), +two: Sp.Le(2n, x), +xy: Sp.Le(x, y), +te: Sp.Le(1n+y, Env.end(v)), +deep: Sp.Le(hi, s), +f: S.Fine(p, S.Pass.step(S.Pass{ws, 1n+y, x, True{}}, lo, hi), lo, hi, Env.end(v)), +g: {S.Pass.more(S.Pass.steps(p, S.Pass.step(S.Pass{ws, 1n+y, x, True{}}, lo, hi), lo, hi)) == False{} : Bool}, next: Later(rl, v, lo, hi, p, 1n+s, x), h: S.Word.fine(Nt.Mem.get(ws, y), ws, 1n+y, lo, hi, Env.end(v))) -> Follows(rl, v, lo, hi, 1n+p, 2n+s, ws, y, x):
  match h:
    case Inl{+no}:
      follow.stay(rl, v, lo, hi, p, s, ws, y, x, fv, sz, sx, low, ord, high, two, xy, te, deep, f, g, Sd.at.plain(Nt.Mem.get(ws, y), ws, y, 1n+y, x, lo, hi, no), env.plain(rl, v, lo, hi, 1n+s, y, ws, 1n+y, fv, te, no, K.le.trans(2n, x, y, two, xy), Rk.span.at(rl, x, Env.end(v), y, 1n, sx, xy, te)))
    case Inr{(+t, (+d, (+b, (+o, (+ew, Inl{(+fb, +out)})))))}:
      follow.stay(rl, v, lo, hi, p, s, ws, y, x, fv, sz, sx, low, ord, high, two, xy, te, deep, f, g,
        (%Equal.sym(Nt.Wd, Nt.Mem.get(ws, y), Nt.Wd.ptr{t, d, b, o}, ew) : {S.Pass.at(_, ws, y, 1n+y, x, lo, hi) == S.Pass{ws, 1n+y, x, False{}} : S.Pass}; Sd.at.past(t, d, b, o, ws, y, 1n+y, x, lo, hi, out)),
        env.out(rl, v, lo, hi, 1n+s, y, ws, 1n+y, fv, te, t, d, o, b, ew, ord, fb, out, K.le.trans(2n, x, y, two, xy), Rk.span.at(rl, x, Env.end(v), y, 1n, sx, xy, te)))
    case Inr{(+t, (+d, (+b, (+o, (+ew, Inr{((+l, +h), Inl{(+c, (+ef, +lc))})})))))}:
      follow.old(rl, v, lo, hi, p, s, ws, y, x, fv, sz, sx, low, ord, high, two, xy, te, deep, f, g, t, d, b, o, c, ew, l, h, ef, K.le.trans(1n+c, 1n+y, Env.end(v), lc, te))
    case Inr{(+t, (+d, (+b, (+o, (+ew, Inr{((+l, +h), Inr{(+k, ((+ef, +ez), (+some, (+lh, (+lt, +le)))))})})))))}:
      follow.new(rl, v, lo, hi, p, s, ws, y, x, fv, sz, sx, low, ord, high, two, xy, te, deep, f, g, next, t, d, b, o, k, ew, l, h, ef, ez, some, lh, lt, le)

def follow.run(n: Nat, k: Nat, +rl: Ck.Rule, +v: Env, +lo: Nat, +hi: Nat, +ws: S.Ws(), +y: Nat, +x: Nat, +fv: Env.fine(v), +sz: Rk.Span(rl, lo, hi), +sx: Rk.Span(rl, x, Env.end(v)), +low: Sp.Le(2n, lo), +ord: Sp.Le(lo, hi), +high: Sp.Le(hi, Env.end(v)), +two: Sp.Le(2n, x), +xy: Sp.Le(x, y), +te: Sp.Le(1n+y, Env.end(v)), +fuel: Sp.Le(Nat.add(n, 1n+hi), k), +f: S.Fine(n, S.Pass{ws, 1n+y, x, True{}}, lo, hi, Env.end(v)), +g: {S.Pass.more(S.Pass.steps(n, S.Pass{ws, 1n+y, x, True{}}, lo, hi)) == False{} : Bool}) -> Follows(rl, v, lo, hi, n, k, ws, y, x):
  match n k:
    case 0n +k0:
      K.ft(Follows(rl, v, lo, hi, 0n, k0, ws, y, x), g)
    case 1n+(+p) 0n:
      K.ff(Follows(rl, v, lo, hi, 1n+p, 0n, ws, y, x), fuel)
    case 1n+(+p) 1n+0n:
      Sd.few(Follows(rl, v, lo, hi, 1n+p, 1n, ws, y, x), p, hi, fuel)
    case 1n+(+p) 2n+(+s):
      +fw = L.fst(S.Word.fine(Nt.Mem.get(ws, y), ws, 1n+y, lo, hi, Env.end(v)), S.Fine(p, S.Pass.step(S.Pass{ws, 1n+y, x, True{}}, lo, hi), lo, hi, Env.end(v)), f)
      +fs = L.snd(S.Word.fine(Nt.Mem.get(ws, y), ws, 1n+y, lo, hi, Env.end(v)), S.Fine(p, S.Pass.step(S.Pass{ws, 1n+y, x, True{}}, lo, hi), lo, hi, Env.end(v)), f)
      +fuel2 = {(%K.add.succ(p, hi) : Sp.Le(_, 1n+s); fuel) : Sp.Le(1n+Nat.add(p, hi), 1n+s)}
      follow.word(rl, v, lo, hi, p, s, ws, y, x, fv, sz, sx, low, ord, high, two, xy, te, K.le.trans(hi, Nat.add(p, hi), s, L.le.up(p, hi), fuel2), fs, g,
        +ws2 => +y2 => +xy2 => +te2 => +f2 => +g2 => follow.run(p, 1n+s, rl, v, lo, hi, ws2, y2, x, fv, sz, sx, low, ord, high, two, xy2, te2, fuel, f2, g2), fw)

# Rt.scan
# -------

def Run(+rl: Ck.Rule, v: Env, +lo: Nat, +hi: Nat, +u: Ps0.At, +q: Nat, +m: Ws(), +top: Nat) -> Nt.Res:
  match v:
    case Env{+hp, +lim, +us, +g, +fs, _}:
      Ps.Run(rl, u, q, m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g, fs)

# the round goes on at the word i, or it is the last one
def Tail(+v: Env, +lo: Nat, +hi: Nat, +k: Nat, +i: Nat, +m: Ws(), +top: Nat) -> Nt.Res:
  Ho.tail(k, Nt.Fn.rt{Rt.Rt.scan()}, [Nt.Wd.adr{i}], Env.state(v, lo, hi, m, top))

def Stop(+v: Env, +lo: Nat, +hi: Nat, +m: Ws(), +top: Nat) -> Nt.Res:
  Ho.done(Nt.Wd.num{0n}, Env.state(v, lo, hi, m, top))

def run.end(+rl: Ck.Rule, v: Env, +lo: Nat, +hi: Nat, +q: Nat, +m: Ws(), +top: Nat, fv: Env.fine(v), +u: Ps0.At, +il: Sp.Le(Ps0.At.at(u), Env.end(v)), +le: Sp.Le(top, Ps0.At.at(u))) ->
  {Run(rl, v, lo, hi, u, q, m, top) == Stop(v, lo, hi, m, top) : Nt.Res}:
  match v fv:
    case Env{+hp, +lim, +us, +g, +fs, +end} Tuple{+e, Tuple{+c, Tuple{+fs1, Tuple{+fm, Tuple{+fc, +ff}}}}}:
      Ps.pass.end(rl, u, q, m, hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us, g, fs, fs1, end, e, c, il, le)

def run.first(+rl: Ck.Rule, v: Env, +lo: Nat, +hi: Nat, +q: Nat, +m: Ws(), +top: Nat, fv: Env.fine(v), +a: Nat, +lt: Sp.Le(1n+a, top), +le: Sp.Le(1n+a, Env.end(v)), +two: Sp.Le(2n, a), +fr: Rk.Free(rl, a, 1n), no: {Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(m, a), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}) ->
  {Run(rl, v, lo, hi, Ps0.At.first{a}, q, m, top) == Run(rl, v, lo, hi, Ps0.At.second{a, Nt.Mem.get(m, a)}, q, m, top) : Nt.Res}:
  match v fv:
    case Env{+hp, +lim, +us, +g, +fs, +end} Tuple{+e, Tuple{+c, Tuple{+fs1, Tuple{+fm, Tuple{+fc, +ff}}}}}:
      Ps.plain.first(rl, q, a, m, hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us, g, fs, fs1, end, e, c, lt, le, no, two, fr)

def run.second(+rl: Ck.Rule, v: Env, +lo: Nat, +hi: Nat, +q: Nat, +m: Ws(), +top: Nat, fv: Env.fine(v), +a: Nat, +w: Nt.Wd, +lt: Sp.Le(1n+1n+a, top), +le: Sp.Le(1n+1n+a, Env.end(v)), +two: Sp.Le(2n, 1n+a), +fr: Rk.Free(rl, 1n+a, 1n), no: {Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(m, 1n+a), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}) ->
  {Run(rl, v, lo, hi, Ps0.At.second{a, w}, q, m, top) == Tail(v, lo, hi, q, 2n+a, m, top) : Nt.Res}:
  match v fv:
    case Env{+hp, +lim, +us, +g, +fs, +end} Tuple{+e, Tuple{+c, Tuple{+fs1, Tuple{+fm, Tuple{+fc, +ff}}}}}:
      Ps.plain.second(rl, q, a, w, m, hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us, g, fs, fs1, end, e, c, lt, le, no, two, fr)

def run.out(+rl: Ck.Rule, v: Env, +lo: Nat, +hi: Nat, +q: Nat, +m: Ws(), +top: Nat, fv: Env.fine(v), +u: Ps0.At, +lt: Sp.Le(1n+Ps0.At.at(u), top), +le: Sp.Le(1n+Ps0.At.at(u), Env.end(v)), +two: Sp.Le(2n, Ps0.At.at(u)), +t: Nt.Cell, +d: Bool, +o: Bool, +b: Nat, +ew: {Nt.Mem.get(m, Ps0.At.at(u)) == Nt.Wd.ptr{t, d, b, o} : Nt.Wd}, +ord: Sp.Le(lo, hi), +fb: {Nt.Nat.fits(b) == True{} : Bool}, +out: Sp.Alt(Sp.Le(1n+b, lo), Sp.Le(hi, b)), +fr: Rk.Free(rl, Ps0.At.at(u), 1n)) ->
  {Run(rl, v, lo, hi, u, q, m, top) == Tail(v, lo, hi, q, 1n+Ps0.At.at(u), m, top) : Nt.Res}:
  match v fv:
    case Env{+hp, +lim, +us, +g, +fs, +end} Tuple{+e, Tuple{+c, Tuple{+fs1, Tuple{+fm, Tuple{+fc, +ff}}}}}:
      Ps.pass.out(rl, u, q, m, hp, lim, lo, hi, top, us, g, fs, fs1, end, e, c, lt, le, t, d, o, b, ew, ord, fb, out, two, fr)

def run.old(+rl: Ck.Rule, v: Env, +lo: Nat, +hi: Nat, +q: Nat, +m: Ws(), +top: Nat, fv: Env.fine(v), +u: Ps0.At, +lt: Sp.Le(1n+Ps0.At.at(u), top), +le: Sp.Le(1n+Ps0.At.at(u), Env.end(v)), +two: Sp.Le(2n, Ps0.At.at(u)), +t: Nt.Cell, +d: Bool, +o: Bool, +b: Nat, +ew: {Nt.Mem.get(m, Ps0.At.at(u)) == Nt.Wd.ptr{t, d, b, o} : Nt.Wd}, +l: Sp.Le(lo, b), +h: Sp.Le(1n+b, hi), +lb: Sp.Le(b, Env.end(v)), +z: Nat, +m2: Ws(), +call: {Move(rl, v, lo, hi, q, Nt.Wd.ptr{t, d, b, o}, m, top) == Nt.Res.ret{Nt.Wd.ptr{t, d, z, o}, Env.state(v, lo, hi, m2, top)} : Nt.Res}, +fr: Rk.Free(rl, Ps0.At.at(u), 1n)) ->
  {Run(rl, v, lo, hi, u, q, m, top) == Tail(v, lo, hi, q, 1n+Ps0.At.at(u), Nt.Wds.set(m2, Ps0.At.at(u), Nt.Wd.ptr{t, d, z, o}), top) : Nt.Res}:
  match v fv:
    case Env{+hp, +lim, +us, +g, +fs, +end} Tuple{+e, Tuple{+c, Tuple{+fs1, Tuple{+fm, Tuple{+fc, +ff}}}}}:
      Ps.pass.old(rl, u, q, m, hp, lim, lo, hi, top, us, g, fs, fs1, end, e, c, lt, le, two, t, d, o, b, ew, l, h, lb, z, m2, top, call, K.le.refl(top), fr)

def run.new(+rl: Ck.Rule, v: Env, +lo: Nat, +hi: Nat, +q: Nat, +m: Ws(), +top: Nat, fv: Env.fine(v), +u: Ps0.At, +lt: Sp.Le(1n+Ps0.At.at(u), top), +le: Sp.Le(1n+Ps0.At.at(u), Env.end(v)), +two: Sp.Le(2n, Ps0.At.at(u)), +t: Nt.Cell, +d: Bool, +o: Bool, +b: Nat, +ew: {Nt.Mem.get(m, Ps0.At.at(u)) == Nt.Wd.ptr{t, d, b, o} : Nt.Wd}, +l: Sp.Le(lo, b), +h: Sp.Le(1n+b, hi), +lb: Sp.Le(b, Env.end(v)), +z: Nat, +m2: Ws(), +y: Nat, +call: {Move(rl, v, lo, hi, q, Nt.Wd.ptr{t, d, b, o}, m, top) == Nt.Res.ret{Nt.Wd.ptr{t, d, z, o}, Env.state(v, lo, hi, m2, 1n+y)} : Nt.Res}, +more: Sp.Le(top, y), +ly: Sp.Le(y, Env.end(v)), +m4: Ws(), +top4: Nat, +follow: {Follow(rl, v, lo, hi, q, y, Nt.Wds.set(m2, Ps0.At.at(u), Nt.Wd.ptr{t, d, z, o}), 1n+y) == Nt.Res.ret{Nt.Wd.num{0n}, Env.state(v, lo, hi, m4, top4)} : Nt.Res}, +fr: Rk.Free(rl, Ps0.At.at(u), 1n)) ->
  {Run(rl, v, lo, hi, u, q, m, top) == Tail(v, lo, hi, q, 1n+Ps0.At.at(u), m4, top4) : Nt.Res}:
  match v fv:
    case Env{+hp, +lim, +us, +g, +fs, +end} Tuple{+e, Tuple{+c, Tuple{+fs1, Tuple{+fm, Tuple{+fc, +ff}}}}}:
      Ps.pass.new(rl, u, q, m, hp, lim, lo, hi, top, us, g, fs, fs1, end, e, c, lt, le, two, t, d, o, b, ew, l, h, lb, z, m2, y, call, more, ly, m4, top4, follow, fr)

# r, what a round from s on gives: it has gone some of the n steps, at least one if it goes on
def Gone(+v: Env, +lo: Nat, +hi: Nat, +n: Nat, +s: S.Pass, +x: Nat, +q: Nat, +r: Nt.Res) -> Data:
  Hp.Ex(Nat, n2 => Hp.Ex(Ws(), ws => Hp.Ex(Nat, top => Hp.Ex(Nat, x2 => Sp.And({S.Pass.steps(n, s, lo, hi) == S.Pass.steps(n2, S.Pass{ws, top, x2, False{}}, lo, hi) : S.Pass}, Sp.And(S.Fine(n2, S.Pass{ws, top, x2, False{}}, lo, hi, Env.end(v)),
    Sp.And(Sp.And(Sp.Le(n2, n), Sp.Le(x, x2)), Sp.And(Sp.And(Sp.Le(x2, top), Sp.Le(top, Env.end(v))), Sp.Alt(Sp.And({r == Tail(v, lo, hi, q, x2, ws, top) : Nt.Res}, Sp.Le(1n+n2, n)), Sp.And({r == Stop(v, lo, hi, ws, top) : Nt.Res}, Sp.Le(top, x2)))))))))))

def steps.one(+lo: Nat, +hi: Nat, +p: Nat, +s: S.Pass, +s1: S.Pass, +m: {S.Pass.more(s) == True{} : Bool}, +e: {S.Pass.step(s, lo, hi) == s1 : S.Pass}) -> {S.Pass.steps(1n+p, s, lo, hi) == S.Pass.steps(p, s1, lo, hi) : S.Pass}:
  %Equal.sym(Bool, S.Pass.more(s), True{}, m) : {Bool.pick(S.Pass, _, S.Pass.steps(p, S.Pass.step(s, lo, hi), lo, hi), s) == S.Pass.steps(p, s1, lo, hi) : S.Pass}
  Equal.cong(S.Pass, S.Pass, t => S.Pass.steps(p, t, lo, hi), S.Pass.step(s, lo, hi), s1, e)

# after one step it goes on
def gone.on(+v: Env, +lo: Nat, +hi: Nat, +p: Nat, +s: S.Pass, +ws: Ws(), +top: Nat, +x1: Nat, +x: Nat, +q: Nat, +r: Nt.Res, +m: {S.Pass.more(s) == True{} : Bool}, +e: {S.Pass.step(s, lo, hi) == S.Pass{ws, top, x1, False{}} : S.Pass}, +er: {r == Tail(v, lo, hi, q, x1, ws, top) : Nt.Res}, +f: S.Fine(p, S.Pass.step(s, lo, hi), lo, hi, Env.end(v)), +xx: Sp.Le(x, x1), +xt: Sp.Le(x1, top), +te: Sp.Le(top, Env.end(v))) -> Gone(v, lo, hi, 1n+p, s, x, q, r):
  (p, (ws, (top, (x1, (steps.one(lo, hi, p, s, S.Pass{ws, top, x1, False{}}, m, e), ((%e : S.Fine(p, _, lo, hi, Env.end(v)); f), ((K.le.succ(p, p, K.le.refl(p)), xx), ((xt, te), Inl{(er, K.le.refl(1n+p))}))))))))

# one step first
def gone.step(+v: Env, +lo: Nat, +hi: Nat, +p: Nat, +s: S.Pass, +s1: S.Pass, +x1: Nat, +x: Nat, +q: Nat, +r: Nt.Res, +r1: Nt.Res, +m: {S.Pass.more(s) == True{} : Bool}, +e: {S.Pass.step(s, lo, hi) == s1 : S.Pass}, +er: {r == r1 : Nt.Res}, +xx: Sp.Le(x, x1), h: Gone(v, lo, hi, p, s1, x1, q, r1)) -> Gone(v, lo, hi, 1n+p, s, x, q, r):
  match h:
    case Tuple{+n2, Tuple{+ws, Tuple{+top, Tuple{+x2, Tuple{+b, Tuple{+f, Tuple{Tuple{+c, +y}, Tuple{+z, Inl{Tuple{+k, +l}}}}}}}}}}:
      (n2, (ws, (top, (x2, (Equal.trans(S.Pass, S.Pass.steps(1n+p, s, lo, hi), S.Pass.steps(p, s1, lo, hi), S.Pass.steps(n2, S.Pass{ws, top, x2, False{}}, lo, hi), steps.one(lo, hi, p, s, s1, m, e), b),
        (f, ((K.le.succ(n2, p, c), K.le.trans(x, x1, x2, xx, y)), (z, Inl{(Equal.trans(Nt.Res, r, r1, Tail(v, lo, hi, q, x2, ws, top), er, k), K.le.succ(1n+n2, p, l))}))))))))
    case Tuple{+n2, Tuple{+ws, Tuple{+top, Tuple{+x2, Tuple{+b, Tuple{+f, Tuple{Tuple{+c, +y}, Tuple{+z, Inr{Tuple{+k, +l}}}}}}}}}}:
      (n2, (ws, (top, (x2, (Equal.trans(S.Pass, S.Pass.steps(1n+p, s, lo, hi), S.Pass.steps(p, s1, lo, hi), S.Pass.steps(n2, S.Pass{ws, top, x2, False{}}, lo, hi), steps.one(lo, hi, p, s, s1, m, e), b),
        (f, ((K.le.succ(n2, p, c), K.le.trans(x, x1, x2, xx, y)), (z, Inr{(Equal.trans(Nt.Res, r, r1, Stop(v, lo, hi, ws, top), er, k), l)}))))))))

def sub.le(+a: Nat, +b: Nat, +h: Sp.Le(a, b)) -> Sp.Le(Nat.add(Nat.sub(b, a), a), b):
  %K.add.comm(a, Nat.sub(b, a)) : Sp.Le(_, b)
  %Equal.sym(Nat, Nat.add(a, Nat.sub(b, a)), b, K.le.sub(a, b, h)) : Sp.Le(_, b)
  K.le.refl(b)

# the cells of the list behind the word have moved in Rt.follow
def word.went(+rl: Ck.Rule, +v: Env, +lo: Nat, +hi: Nat, +p: Nat, +s: S.Pass, +s1: S.Pass, +a: Nat, +q: Nat, +run: Nt.Res, +r: Nt.Res, +m: {S.Pass.more(s) == True{} : Bool}, +e: {S.Pass.step(s, lo, hi) == s1 : S.Pass}, h: Went(rl, v, lo, hi, p, s1, 1n+a, r),
  go: @+ws: Ws() -> @+top: Nat -> @+e: {r == Nt.Res.ret{Nt.Wd.num{0n}, Env.state(v, lo, hi, ws, top)} : Nt.Res} -> {run == Tail(v, lo, hi, q, 1n+a, ws, top) : Nt.Res}) -> Gone(v, lo, hi, 1n+p, s, a, q, run):
  (+n2, h1) = h
  (+ws, h2) = h1
  (+top, h3) = h2
  (+er, h4) = h3
  (+b, h5) = h4
  (+f, h6) = h5
  (+c, h7) = h6
  (+xt, +te) = h7
  (n2, (ws, (top, (1n+a, (Equal.trans(S.Pass, S.Pass.steps(1n+p, s, lo, hi), S.Pass.steps(p, s1, lo, hi), S.Pass.steps(n2, S.Pass{ws, top, 1n+a, False{}}, lo, hi), steps.one(lo, hi, p, s, s1, m, e), b),
    (f, ((K.le.succ(n2, p, c), K.le.succ(a, a, K.le.refl(a))), ((xt, te), Inl{(go(ws, top, er), c)}))))))))

def word.new(+rl: Ck.Rule, +v: Env, +lo: Nat, +hi: Nat, +u: Ps0.At, +p: Nat, +r: Nat, +ws: Ws(), +top: Nat, +fv: Env.fine(v), +sz: Rk.Span(rl, lo, hi), +sx: Rk.Span(rl, Ps0.At.at(u), Env.end(v)), +low: Sp.Le(2n, lo), +ord: Sp.Le(lo, hi), +high: Sp.Le(hi, Env.end(v)), +two: Sp.Le(2n, Ps0.At.at(u)), +lt: Sp.Le(1n+Ps0.At.at(u), top), +te: Sp.Le(top, Env.end(v)), +deep: Sp.Le(Nat.add(p, 1n+hi), r),
  +f: S.Fine(p, S.Pass.step(S.Pass{ws, top, Ps0.At.at(u), False{}}, lo, hi), lo, hi, Env.end(v)), +g: {S.Pass.more(S.Pass.steps(p, S.Pass.step(S.Pass{ws, top, Ps0.At.at(u), False{}}, lo, hi), lo, hi)) == False{} : Bool}, +t: Nt.Cell, +d: Bool, +b: Nat, +o: Bool, k: Nat, +ew: {Nt.Mem.get(ws, Ps0.At.at(u)) == Nt.Wd.ptr{t, d, b, o} : Nt.Wd}, +l: Sp.Le(lo, b), +h: Sp.Le(1n+b, hi),
  +ef: {Nt.Test.run(Nt.Test.fwd{}, Nt.Mem.get(ws, b), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, +ez: {Nt.Op.size.of(t, Nt.Mem.get(ws, b)) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}, +some: Sp.Le(1n, k), +lh: Sp.Le(Nat.add(k, b), hi), +la: Sp.Le(Nat.add(k, b), top), +le: Sp.Le(Nat.add(k, top), Env.end(v))) ->
  Gone(v, lo, hi, 1n+p, S.Pass{ws, top, Ps0.At.at(u), False{}}, Ps0.At.at(u), 2n+r, Run(rl, v, lo, hi, u, 2n+r, ws, top)):
  match k:
    case 0n:
      K.ff(Gone(v, lo, hi, 1n+p, S.Pass{ws, top, Ps0.At.at(u), False{}}, Ps0.At.at(u), 2n+r, Run(rl, v, lo, hi, u, 2n+r, ws, top)), some)
    case 1n+(+j):
      +y = Nat.add(j, top)
      +m2 = Mv0.Mem.moved(1n+j, ws, b, top)
      +ws2 = Nt.Wds.set(m2, Ps0.At.at(u), Nt.Wd.ptr{t, d, top, o})
      +s1 = {S.Pass{ws2, 1n+y, 1n+Ps0.At.at(u), True{}} : S.Pass}
      +e = Sd.at.new(Nt.Mem.get(ws, Ps0.At.at(u)), t, d, b, o, 1n+j, ws, Ps0.At.at(u), top, 1n+Ps0.At.at(u), lo, hi, ew, l, h, ef, ez)
      +lb = K.le.trans(1n+b, hi, Env.end(v), h, high)
      +f1 = {(%e : S.Fine(p, _, lo, hi, Env.end(v)); f) : S.Fine(p, s1, lo, hi, Env.end(v))}
      +g1 = {(%e : {S.Pass.more(S.Pass.steps(p, _, lo, hi)) == False{} : Bool}; g) : {S.Pass.more(S.Pass.steps(p, s1, lo, hi)) == False{} : Bool}}
      +hr = K.le.trans(hi, Nat.add(p, 1n+hi), r, K.le.trans(hi, 1n+hi, Nat.add(p, 1n+hi), K.le.succ(hi, hi, K.le.refl(hi)), L.le.up(p, 1n+hi)), deep)
      +ly = K.le.trans(y, 1n+y, Env.end(v), K.le.succ(y, y, K.le.refl(y)), le)
      +ty = L.le.up(j, top)
      +ne = K.le.trans(1n+Ps0.At.at(u), top, Env.end(v), lt, te)
      +up = K.le.trans(Ps0.At.at(u), 1n+Ps0.At.at(u), top, K.le.succ(Ps0.At.at(u), Ps0.At.at(u), K.le.refl(Ps0.At.at(u))), lt)
      word.went(rl, v, lo, hi, p, S.Pass{ws, top, Ps0.At.at(u), False{}}, s1, Ps0.At.at(u), 2n+r, Run(rl, v, lo, hi, u, 2n+r, ws, top), Follow(rl, v, lo, hi, 2n+r, y, ws2, 1n+y), Sd.more.on(ws, top, Ps0.At.at(u), lt), e,
        follow.run(p, 2n+r, rl, v, lo, hi, ws2, y, 1n+Ps0.At.at(u), fv, sz, Rk.span.at(rl, Ps0.At.at(u), Env.end(v), 1n+Ps0.At.at(u), Nat.sub(Env.end(v), 1n+Ps0.At.at(u)), sx, K.le.succ(Ps0.At.at(u), Ps0.At.at(u), K.le.refl(Ps0.At.at(u))), sub.le(1n+Ps0.At.at(u), Env.end(v), ne)), low, ord, high, K.le.succ(2n, Ps0.At.at(u), two), K.le.trans(1n+Ps0.At.at(u), top, y, lt, ty), le, K.le.trans(Nat.add(p, 1n+hi), r, 2n+r, deep, K.le.succ(r, 1n+r, K.le.succ(r, r, K.le.refl(r)))), f1, g1),
        +ws4 => +top4 => +ef4 => run.new(rl, v, lo, hi, 2n+r, ws, top, fv, u, lt, ne, two, t, d, o, b, ew, l, h, K.le.trans(b, 1n+b, Env.end(v), K.le.succ(b, b, K.le.refl(b)), lb), top, m2, y,
          move.new(rl, v, lo, hi, 1n+r, ws, top, t, d, o, b, 1n+j, fv, sz, ef, ez, some, la, le, K.le.trans(2n, lo, b, low, l), l, lh, K.le.trans(1n+j, hi, 1n+r, K.le.trans(1n+j, Nat.add(1n+j, b), hi, K.le.add(1n+j, b), lh), K.le.succ(hi, r, hr)), Rk.span.at(rl, Ps0.At.at(u), Env.end(v), top, 1n+j, sx, up, le)),
          ty, ly, ws4, top4, ef4, Rk.span.at(rl, Ps0.At.at(u), Env.end(v), Ps0.At.at(u), 1n, sx, K.le.refl(Ps0.At.at(u)), ne)))

def word.case(+rl: Ck.Rule, +v: Env, +lo: Nat, +hi: Nat, +u: Ps0.At, +p: Nat, +r: Nat, +ws: Ws(), +top: Nat, +fv: Env.fine(v), +sz: Rk.Span(rl, lo, hi), +sx: Rk.Span(rl, Ps0.At.at(u), Env.end(v)), +low: Sp.Le(2n, lo), +ord: Sp.Le(lo, hi), +high: Sp.Le(hi, Env.end(v)), +two: Sp.Le(2n, Ps0.At.at(u)), +lt: Sp.Le(1n+Ps0.At.at(u), top), +te: Sp.Le(top, Env.end(v)), +deep: Sp.Le(Nat.add(p, 1n+hi), r),
  +f: S.Fine(p, S.Pass.step(S.Pass{ws, top, Ps0.At.at(u), False{}}, lo, hi), lo, hi, Env.end(v)), +g: {S.Pass.more(S.Pass.steps(p, S.Pass.step(S.Pass{ws, top, Ps0.At.at(u), False{}}, lo, hi), lo, hi)) == False{} : Bool}, +ne: Sp.Le(1n+Ps0.At.at(u), Env.end(v)), +fr: Rk.Free(rl, Ps0.At.at(u), 1n), +on: {S.Pass.more(S.Pass{ws, top, Ps0.At.at(u), False{}}) == True{} : Bool}, +xx: Sp.Le(Ps0.At.at(u), 1n+Ps0.At.at(u)), plain: @+no: {Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(ws, Ps0.At.at(u)), Hd.any()) == Some{False{}} : Maybe<&2, Bool>} -> Gone(v, lo, hi, 1n+p, S.Pass{ws, top, Ps0.At.at(u), False{}}, Ps0.At.at(u), 2n+r, Run(rl, v, lo, hi, u, 2n+r, ws, top)), h: S.Word.fine(Nt.Mem.get(ws, Ps0.At.at(u)), ws, top, lo, hi, Env.end(v))) ->
  Gone(v, lo, hi, 1n+p, S.Pass{ws, top, Ps0.At.at(u), False{}}, Ps0.At.at(u), 2n+r, Run(rl, v, lo, hi, u, 2n+r, ws, top)):
  match h:
    case Inl{+no}:
      plain(no)
    case Inr{(+t, (+d, (+b, (+o, (+ew, Inl{(+fb, +out)})))))}:
      gone.on(v, lo, hi, p, S.Pass{ws, top, Ps0.At.at(u), False{}}, ws, top, 1n+Ps0.At.at(u), Ps0.At.at(u), 2n+r, Run(rl, v, lo, hi, u, 2n+r, ws, top), on,
        (%Equal.sym(Nt.Wd, Nt.Mem.get(ws, Ps0.At.at(u)), Nt.Wd.ptr{t, d, b, o}, ew) : {S.Pass.at(_, ws, Ps0.At.at(u), top, 1n+Ps0.At.at(u), lo, hi) == S.Pass{ws, top, 1n+Ps0.At.at(u), False{}} : S.Pass}; Sd.at.past(t, d, b, o, ws, Ps0.At.at(u), top, 1n+Ps0.At.at(u), lo, hi, out)),
        run.out(rl, v, lo, hi, 2n+r, ws, top, fv, u, lt, ne, two, t, d, o, b, ew, ord, fb, out, fr), f, xx, lt, te)
    case Inr{(+t, (+d, (+b, (+o, (+ew, Inr{((+l, +h), Inl{(+c, (+ef, +lc))})})))))}:
      +lb = K.le.trans(1n+b, hi, Env.end(v), h, high)
      gone.on(v, lo, hi, p, S.Pass{ws, top, Ps0.At.at(u), False{}}, Nt.Wds.set(ws, Ps0.At.at(u), Nt.Wd.ptr{t, d, c, o}), top, 1n+Ps0.At.at(u), Ps0.At.at(u), 2n+r, Run(rl, v, lo, hi, u, 2n+r, ws, top), on,
        Sd.at.old(Nt.Mem.get(ws, Ps0.At.at(u)), t, d, b, o, c, ws, Ps0.At.at(u), top, 1n+Ps0.At.at(u), lo, hi, ew, l, h, ef),
        run.old(rl, v, lo, hi, 2n+r, ws, top, fv, u, lt, ne, two, t, d, o, b, ew, l, h, K.le.trans(b, 1n+b, Env.end(v), K.le.succ(b, b, K.le.refl(b)), lb), c, ws,
          move.old(rl, v, lo, hi, 1n+r, ws, top, t, d, o, b, c, fv, sz, low, ef, l, h, lb, K.le.trans(1n+c, top, Env.end(v), lc, te)), fr), f, xx, lt, te)
    case Inr{(+t, (+d, (+b, (+o, (+ew, Inr{((+l, +h), Inr{(+k, ((+ef, +ez), (+some, (+lh, (+la, +le)))))})})))))}:
      word.new(rl, v, lo, hi, u, p, r, ws, top, fv, sz, sx, low, ord, high, two, lt, te, deep, f, g, t, d, b, o, k, ew, l, h, ef, ez, some, lh, la, le)

# one word of a round. plain: what it does when the word is no pointer
def word(+rl: Ck.Rule, +v: Env, +lo: Nat, +hi: Nat, +u: Ps0.At, +p: Nat, +r: Nat, +ws: Ws(), +top: Nat, +fv: Env.fine(v), +sz: Rk.Span(rl, lo, hi), +sx: Rk.Span(rl, Ps0.At.at(u), Env.end(v)), +low: Sp.Le(2n, lo), +ord: Sp.Le(lo, hi), +high: Sp.Le(hi, Env.end(v)), +two: Sp.Le(2n, Ps0.At.at(u)), +lt: Sp.Le(1n+Ps0.At.at(u), top), +te: Sp.Le(top, Env.end(v)), +deep: Sp.Le(Nat.add(p, 1n+hi), r),
  +f: S.Fine(p, S.Pass.step(S.Pass{ws, top, Ps0.At.at(u), False{}}, lo, hi), lo, hi, Env.end(v)), +g: {S.Pass.more(S.Pass.steps(p, S.Pass.step(S.Pass{ws, top, Ps0.At.at(u), False{}}, lo, hi), lo, hi)) == False{} : Bool}, plain: @+no: {Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(ws, Ps0.At.at(u)), Hd.any()) == Some{False{}} : Maybe<&2, Bool>} -> Gone(v, lo, hi, 1n+p, S.Pass{ws, top, Ps0.At.at(u), False{}}, Ps0.At.at(u), 2n+r, Run(rl, v, lo, hi, u, 2n+r, ws, top)), h: S.Word.fine(Nt.Mem.get(ws, Ps0.At.at(u)), ws, top, lo, hi, Env.end(v))) ->
  Gone(v, lo, hi, 1n+p, S.Pass{ws, top, Ps0.At.at(u), False{}}, Ps0.At.at(u), 2n+r, Run(rl, v, lo, hi, u, 2n+r, ws, top)):
  +ne = {K.le.trans(1n+Ps0.At.at(u), top, Env.end(v), lt, te) : Sp.Le(1n+Ps0.At.at(u), Env.end(v))}
  +fr = {Rk.span.at(rl, Ps0.At.at(u), Env.end(v), Ps0.At.at(u), 1n, sx, K.le.refl(Ps0.At.at(u)), ne) : Rk.Free(rl, Ps0.At.at(u), 1n)}
  +on = {Sd.more.on(ws, top, Ps0.At.at(u), lt) : {S.Pass.more(S.Pass{ws, top, Ps0.At.at(u), False{}}) == True{} : Bool}}
  +xx = {K.le.succ(Ps0.At.at(u), Ps0.At.at(u), K.le.refl(Ps0.At.at(u))) : Sp.Le(Ps0.At.at(u), 1n+Ps0.At.at(u))}
  word.case(rl, v, lo, hi, u, p, r, ws, top, fv, sz, sx, low, ord, high, two, lt, te, deep, f, g, ne, fr, on, xx, plain, h)

# the word is no pointer: what the round does after it
def Plain(+rl: Ck.Rule, +v: Env, +lo: Nat, +hi: Nat, +u: Ps0.At, n: Nat, +r: Nat, +ws: Ws(), +top: Nat) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+(+p):
      @+lt: Sp.Le(1n+Ps0.At.at(u), top) -> @+no: {Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(ws, Ps0.At.at(u)), Hd.any()) == Some{False{}} : Maybe<&2, Bool>} -> Gone(v, lo, hi, 1n+p, S.Pass{ws, top, Ps0.At.at(u), False{}}, Ps0.At.at(u), 2n+r, Run(rl, v, lo, hi, u, 2n+r, ws, top))

def round.if(b: Bool, +rl: Ck.Rule, +v: Env, +lo: Nat, +hi: Nat, +u: Ps0.At, n: Nat, +r: Nat, +ws: Ws(), +top: Nat, +fv: Env.fine(v), +sz: Rk.Span(rl, lo, hi), +sx: Rk.Span(rl, Ps0.At.at(u), Env.end(v)), +low: Sp.Le(2n, lo), +ord: Sp.Le(lo, hi), +high: Sp.Le(hi, Env.end(v)), +two: Sp.Le(2n, Ps0.At.at(u)), +te: Sp.Le(top, Env.end(v)), +deep: Sp.Le(Nat.add(n, 1n+hi), r), +f: S.Fine(n, S.Pass{ws, top, Ps0.At.at(u), False{}}, lo, hi, Env.end(v)), +g: {S.Pass.more(S.Pass.steps(n, S.Pass{ws, top, Ps0.At.at(u), False{}}, lo, hi)) == False{} : Bool}, +e: {Nat.is_lt(Ps0.At.at(u), top) == b : Bool}, +xt: Sp.Le(Ps0.At.at(u), top), plain: Plain(rl, v, lo, hi, u, n, r, ws, top)) ->
  Gone(v, lo, hi, n, S.Pass{ws, top, Ps0.At.at(u), False{}}, Ps0.At.at(u), 2n+r, Run(rl, v, lo, hi, u, 2n+r, ws, top)):
  match b n:
    case False{} +m:
      (m, (ws, (top, (Ps0.At.at(u), ({==}, (f, ((K.le.refl(m), K.le.refl(Ps0.At.at(u))), ((xt, te), Inr{(run.end(rl, v, lo, hi, 2n+r, ws, top, fv, u, K.le.trans(Ps0.At.at(u), top, Env.end(v), xt, te), K.lt.not(Ps0.At.at(u), top, e)), K.lt.not(Ps0.At.at(u), top, e))}))))))))
    case True{} 0n:
      K.ft(Gone(v, lo, hi, 0n, S.Pass{ws, top, Ps0.At.at(u), False{}}, Ps0.At.at(u), 2n+r, Run(rl, v, lo, hi, u, 2n+r, ws, top)), Equal.trans(Bool, True{}, S.Pass.more(S.Pass{ws, top, Ps0.At.at(u), False{}}), False{}, Equal.sym(Bool, S.Pass.more(S.Pass{ws, top, Ps0.At.at(u), False{}}), True{}, e), g))
    case True{} 1n+(+p):
      +lt = K.lt.le(Ps0.At.at(u), top, e)
      +f2 = {(%e : S.If(_, Sp.And(S.Pass.fine(S.Pass{ws, top, Ps0.At.at(u), False{}}, lo, hi, Env.end(v)), S.Fine(p, S.Pass.step(S.Pass{ws, top, Ps0.At.at(u), False{}}, lo, hi), lo, hi, Env.end(v)))); f) : Sp.And(S.Pass.fine(S.Pass{ws, top, Ps0.At.at(u), False{}}, lo, hi, Env.end(v)), S.Fine(p, S.Pass.step(S.Pass{ws, top, Ps0.At.at(u), False{}}, lo, hi), lo, hi, Env.end(v)))}
      word(rl, v, lo, hi, u, p, r, ws, top, fv, sz, sx, low, ord, high, two, lt, te, K.le.trans(Nat.add(p, 1n+hi), 1n+Nat.add(p, 1n+hi), r, K.le.succ(Nat.add(p, 1n+hi), Nat.add(p, 1n+hi), K.le.refl(Nat.add(p, 1n+hi))), deep),
        L.snd(S.Pass.fine(S.Pass{ws, top, Ps0.At.at(u), False{}}, lo, hi, Env.end(v)), S.Fine(p, S.Pass.step(S.Pass{ws, top, Ps0.At.at(u), False{}}, lo, hi), lo, hi, Env.end(v)), f2), (%steps.one(lo, hi, p, S.Pass{ws, top, Ps0.At.at(u), False{}}, S.Pass.step(S.Pass{ws, top, Ps0.At.at(u), False{}}, lo, hi), e, {==}) : {S.Pass.more(_) == False{} : Bool}; g), +no => plain(lt)(no), L.fst(S.Pass.fine(S.Pass{ws, top, Ps0.At.at(u), False{}}, lo, hi, Env.end(v)), S.Fine(p, S.Pass.step(S.Pass{ws, top, Ps0.At.at(u), False{}}, lo, hi), lo, hi, Env.end(v)), f2))

def plain.second(+rl: Ck.Rule, +v: Env, +lo: Nat, +hi: Nat, +a: Nat, +w: Nt.Wd, n: Nat, +r: Nat, +ws: Ws(), +top: Nat, +fv: Env.fine(v), +two: Sp.Le(2n, 1n+a), +sx: Rk.Span(rl, 1n+a, Env.end(v)), +te: Sp.Le(top, Env.end(v)), +f: S.Fine(n, S.Pass{ws, top, 1n+a, False{}}, lo, hi, Env.end(v))) -> Plain(rl, v, lo, hi, Ps0.At.second{a, w}, n, r, ws, top):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      +lt => +no =>
        +on = Sd.more.on(ws, top, 1n+a, lt)
        +f2 = {(%on : S.If(_, Sp.And(S.Pass.fine(S.Pass{ws, top, 1n+a, False{}}, lo, hi, Env.end(v)), S.Fine(p, S.Pass.step(S.Pass{ws, top, 1n+a, False{}}, lo, hi), lo, hi, Env.end(v)))); f) : Sp.And(S.Pass.fine(S.Pass{ws, top, 1n+a, False{}}, lo, hi, Env.end(v)), S.Fine(p, S.Pass.step(S.Pass{ws, top, 1n+a, False{}}, lo, hi), lo, hi, Env.end(v)))}
        +ne = K.le.trans(2n+a, top, Env.end(v), lt, te)
        gone.on(v, lo, hi, p, S.Pass{ws, top, 1n+a, False{}}, ws, top, 2n+a, 1n+a, 2n+r, Run(rl, v, lo, hi, Ps0.At.second{a, w}, 2n+r, ws, top), on, Sd.at.plain(Nt.Mem.get(ws, 1n+a), ws, 1n+a, top, 2n+a, lo, hi, no),
          run.second(rl, v, lo, hi, 2n+r, ws, top, fv, a, w, lt, ne, two, Rk.span.at(rl, 1n+a, Env.end(v), 1n+a, 1n, sx, K.le.refl(1n+a), ne), no),
          L.snd(S.Pass.fine(S.Pass{ws, top, 1n+a, False{}}, lo, hi, Env.end(v)), S.Fine(p, S.Pass.step(S.Pass{ws, top, 1n+a, False{}}, lo, hi), lo, hi, Env.end(v)), f2), K.le.succ(1n+a, 1n+a, K.le.refl(1n+a)), lt, te)

def round.second(+rl: Ck.Rule, +v: Env, +lo: Nat, +hi: Nat, +a: Nat, +w: Nt.Wd, +n: Nat, +r: Nat, +ws: Ws(), +top: Nat, +fv: Env.fine(v), +sz: Rk.Span(rl, lo, hi), +sx: Rk.Span(rl, 1n+a, Env.end(v)), +low: Sp.Le(2n, lo), +ord: Sp.Le(lo, hi), +high: Sp.Le(hi, Env.end(v)), +two: Sp.Le(2n, 1n+a), +te: Sp.Le(top, Env.end(v)), +deep: Sp.Le(Nat.add(n, 1n+hi), r), +f: S.Fine(n, S.Pass{ws, top, 1n+a, False{}}, lo, hi, Env.end(v)), +g: {S.Pass.more(S.Pass.steps(n, S.Pass{ws, top, 1n+a, False{}}, lo, hi)) == False{} : Bool}, +xt: Sp.Le(1n+a, top)) ->
  Gone(v, lo, hi, n, S.Pass{ws, top, 1n+a, False{}}, 1n+a, 2n+r, Run(rl, v, lo, hi, Ps0.At.second{a, w}, 2n+r, ws, top)):
  round.if(Nat.is_lt(1n+a, top), rl, v, lo, hi, Ps0.At.second{a, w}, n, r, ws, top, fv, sz, sx, low, ord, high, two, te, deep, f, g, {==}, xt, plain.second(rl, v, lo, hi, a, w, n, r, ws, top, fv, two, sx, te, f))

def plain.first(+rl: Ck.Rule, +v: Env, +lo: Nat, +hi: Nat, +a: Nat, n: Nat, +r: Nat, +ws: Ws(), +top: Nat, +fv: Env.fine(v), +sz: Rk.Span(rl, lo, hi), +sx: Rk.Span(rl, a, Env.end(v)), +low: Sp.Le(2n, lo), +ord: Sp.Le(lo, hi), +high: Sp.Le(hi, Env.end(v)), +two: Sp.Le(2n, a), +te: Sp.Le(top, Env.end(v)), +deep: Sp.Le(Nat.add(n, 1n+hi), r), +f: S.Fine(n, S.Pass{ws, top, a, False{}}, lo, hi, Env.end(v)), +g: {S.Pass.more(S.Pass.steps(n, S.Pass{ws, top, a, False{}}, lo, hi)) == False{} : Bool}) -> Plain(rl, v, lo, hi, Ps0.At.first{a}, n, r, ws, top):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      +lt => +no =>
        +on = Sd.more.on(ws, top, a, lt)
        +st = Sd.at.plain(Nt.Mem.get(ws, a), ws, a, top, 1n+a, lo, hi, no)
        +f2 = {(%on : S.If(_, Sp.And(S.Pass.fine(S.Pass{ws, top, a, False{}}, lo, hi, Env.end(v)), S.Fine(p, S.Pass.step(S.Pass{ws, top, a, False{}}, lo, hi), lo, hi, Env.end(v)))); f) : Sp.And(S.Pass.fine(S.Pass{ws, top, a, False{}}, lo, hi, Env.end(v)), S.Fine(p, S.Pass.step(S.Pass{ws, top, a, False{}}, lo, hi), lo, hi, Env.end(v)))}
        +ne = K.le.trans(1n+a, top, Env.end(v), lt, te)
        +w = Nt.Mem.get(ws, a)
        gone.step(v, lo, hi, p, S.Pass{ws, top, a, False{}}, S.Pass{ws, top, 1n+a, False{}}, 1n+a, a, 2n+r, Run(rl, v, lo, hi, Ps0.At.first{a}, 2n+r, ws, top), Run(rl, v, lo, hi, Ps0.At.second{a, w}, 2n+r, ws, top), on, st,
          run.first(rl, v, lo, hi, 2n+r, ws, top, fv, a, lt, ne, two, Rk.span.at(rl, a, Env.end(v), a, 1n, sx, K.le.refl(a), ne), no), K.le.succ(a, a, K.le.refl(a)),
          round.second(rl, v, lo, hi, a, w, p, r, ws, top, fv, sz, Rk.span.at(rl, a, Env.end(v), 1n+a, Nat.sub(Env.end(v), 1n+a), sx, K.le.succ(a, a, K.le.refl(a)), sub.le(1n+a, Env.end(v), ne)), low, ord, high, K.le.succ(2n, a, two), te,
            K.le.trans(Nat.add(p, 1n+hi), 1n+Nat.add(p, 1n+hi), r, K.le.succ(Nat.add(p, 1n+hi), Nat.add(p, 1n+hi), K.le.refl(Nat.add(p, 1n+hi))), deep),
            (%st : S.Fine(p, _, lo, hi, Env.end(v)); L.snd(S.Pass.fine(S.Pass{ws, top, a, False{}}, lo, hi, Env.end(v)), S.Fine(p, S.Pass.step(S.Pass{ws, top, a, False{}}, lo, hi), lo, hi, Env.end(v)), f2)),
            (%steps.one(lo, hi, p, S.Pass{ws, top, a, False{}}, S.Pass{ws, top, 1n+a, False{}}, on, st) : {S.Pass.more(_) == False{} : Bool}; g), lt))

# LEMMA: a round of Rt.scan from the word a on goes some of the n steps that are left, at least one unless none is left
def round(+rl: Ck.Rule, +v: Env, +lo: Nat, +hi: Nat, +a: Nat, +n: Nat, +r: Nat, +ws: Ws(), +top: Nat, +fv: Env.fine(v), +sz: Rk.Span(rl, lo, hi), +sx: Rk.Span(rl, a, Env.end(v)), +low: Sp.Le(2n, lo), +ord: Sp.Le(lo, hi), +high: Sp.Le(hi, Env.end(v)), +two: Sp.Le(2n, a), +te: Sp.Le(top, Env.end(v)), +deep: Sp.Le(Nat.add(n, 1n+hi), r), +f: S.Fine(n, S.Pass{ws, top, a, False{}}, lo, hi, Env.end(v)), +g: {S.Pass.more(S.Pass.steps(n, S.Pass{ws, top, a, False{}}, lo, hi)) == False{} : Bool}, +xt: Sp.Le(a, top)) ->
  Gone(v, lo, hi, n, S.Pass{ws, top, a, False{}}, a, 2n+r, Run(rl, v, lo, hi, Ps0.At.first{a}, 2n+r, ws, top)):
  round.if(Nat.is_lt(a, top), rl, v, lo, hi, Ps0.At.first{a}, n, r, ws, top, fv, sz, sx, low, ord, high, two, te, deep, f, g, {==}, xt, plain.first(rl, v, lo, hi, a, n, r, ws, top, fv, sz, sx, low, ord, high, two, te, deep, f, g))
