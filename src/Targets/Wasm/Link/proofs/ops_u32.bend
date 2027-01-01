# Link: arithmetic on U32s and Words
# ==================================
#
# For each such operation: when Native gives a result, the code leaves its word (Go.Good).

import Base
import ./ops_case.bend as Oc
import ../../../../Shared/shared.bend as Sd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Compiler/Native/proofs/limits.bend as Lm
import ../../../shared/proofs/counts.bend as Ct
import ../../../shared/proofs/fit.bend as Fit
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./rel.bend as Re
import ./look.bend as Lk
import ./compare.bend as Cm
import ./place.bend as Pc
import ./rels.bend as Rl
import ./sim_op3.bend as Wo
import ./sim_prim2.bend as Pu
import ./good.bend as Go
import ./ops_nat.bend as Bt
import ../../../../Shared/proofs/u32.bend as U321
import ./ops_view.bend as Vw
import ../../../../Shared/proofs/nums.bend as Nms

# U32s
# ----

def halves(-n: Nu.Nums, -a: Word(Nms.n32()), -i: U32, -j: U32, r: Re.Is(n, Nt.Wd.u32{a}, i, j)) -> K.P2({i == 2192 : U32}, {j == U32{a} : U32}):
  (_, pair) = r
  pair

# Extract the two U32 operands once. Arithmetic wraps the first low half,
# while bitwise instructions retain its tag.
def binary(+q: Nt.Prim, +x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd,
  rx: Re.Is(Pc.Pl.n(p), x, hx, lx), ry: Re.Is(Pc.Pl.n(p), y, hy, ly), +e: {Nt.Op.calc(Nt.Op.prim{q}, x, y) == Some{w} : Maybe<&2, Nt.Wd>},
  -first: U32 -> U32 -> Fg.El, result: Word(Nms.n32()) -> Word(Nms.n32()) -> Nt.Wd,
  xn: @+n: Nat -> @+b: Nt.Number -> {Nt.Prim.run(q, Nt.Number.nat{n}, b) == None{} : Maybe<&2, Nt.Number>},
  xw: @+n: Nat -> @+v: Word(n) -> @+b: Nt.Number -> {Nt.Prim.run(q, Nt.Number.word{n, v}, b) == None{} : Maybe<&2, Nt.Number>},
  two: {Nt.Prim.is_two(q) == True{} : Bool},
  yn: @+a: Word(Nms.n32()) -> @+n: Nat -> {Nt.Prim.run(q, Nt.Number.u32{U32{a}}, Nt.Number.nat{n}) == None{} : Maybe<&2, Nt.Number>},
  yw: @+a: Word(Nms.n32()) -> @+n: Nat -> @+v: Word(n) -> {Nt.Prim.run(q, Nt.Number.u32{U32{a}}, Nt.Number.word{n, v}) == None{} : Maybe<&2, Nt.Number>},
  calc: @+a: Word(Nms.n32()) -> @+b: Word(Nms.n32()) -> {Nt.Op.calc(Nt.Op.prim{q}, Nt.Wd.u32{a}, Nt.Wd.u32{b}) == Some{result(a, b)} : Maybe<&2, Nt.Wd>},
  run: @+a: Word(Nms.n32()) -> @+b: Word(Nms.n32()) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{q}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, U32{b}}, Con{first(2192, U32{a}), st}}, h, l, ps, result(a, b), st)) ->
  Go.Good(p, Em.Op.fin(Nt.Op.prim{q}, Pc.Pl.t(p), ps), Con{Fg.El.w{hy, ly}, Con{first(hx, lx), st}}, h, l, ps, w, st):
  +code = Em.Op.fin(Nt.Op.prim{q}, Pc.Pl.t(p), ps)
  Vw.one.u32(x, y, w, q, v => Re.Is(Pc.Pl.n(p), v, hx, lx) -> @+ex: {Nt.Op.calc(Nt.Op.prim{q}, v, y) == Some{w} : Maybe<&2, Nt.Wd>} -> Go.Good(p, code, Con{Fg.El.w{hy, ly}, Con{first(hx, lx), st}}, h, l, ps, w, st),
    xn, xw, +a => ax => +ex =>
      Vw.two.u32(y, Nt.Number.u32{U32{a}}, w, q, v => Re.Is(Pc.Pl.n(p), v, hy, ly) -> {Nt.Op.calc(Nt.Op.prim{q}, Nt.Wd.u32{a}, v) == Some{w} : Maybe<&2, Nt.Wd>} -> Go.Good(p, code, Con{Fg.El.w{hy, ly}, Con{first(hx, lx), st}}, h, l, ps, w, st),
        two, yn(a), yw(a), +b => by => ey =>
          qx = halves(Pc.Pl.n(p), a, hx, lx, ax)
          qy = halves(Pc.Pl.n(p), b, hy, ly, by)
          Go.of(p, code, Con{Fg.El.w{hy, ly}, Con{first(hx, lx), st}}, h, l, ps, st, result(a, b), w, (%calc(a, b) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; ey),
            Go.one(i => j => Go.Good(p, code, Con{Fg.El.w{hy, ly}, Con{first(i, j), st}}, h, l, ps, result(a, b), st), hx, lx, 2192, U32{a}, qx,
              Go.one(i => j => Go.Good(p, code, Con{Fg.El.w{i, j}, Con{first(2192, U32{a}), st}}, h, l, ps, result(a, b), st), hy, ly, 2192, U32{b}, qy, run(a, b)))),
        ex)(ry, ex), e)(rx, e)

def unary(+q: Nt.Prim, +x: Nt.Wd, +y: Nt.Wd, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd,
  rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Op.calc(Nt.Op.prim{q}, x, y) == Some{w} : Maybe<&2, Nt.Wd>},
  result: Word(Nms.n32()) -> Nt.Wd,
  xn: @+n: Nat -> @+b: Nt.Number -> {Nt.Prim.run(q, Nt.Number.nat{n}, b) == None{} : Maybe<&2, Nt.Number>},
  xw: @+n: Nat -> @+v: Word(n) -> @+b: Nt.Number -> {Nt.Prim.run(q, Nt.Number.word{n, v}, b) == None{} : Maybe<&2, Nt.Number>},
  calc: @+a: Word(Nms.n32()) -> {Nt.Op.calc(Nt.Op.prim{q}, Nt.Wd.u32{a}, y) == Some{result(a)} : Maybe<&2, Nt.Wd>},
  run: @+a: Word(Nms.n32()) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{q}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, U32{a}}, st}, h, l, ps, result(a), st)) ->
  Go.Good(p, Em.Op.fin(Nt.Op.prim{q}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  +code = Em.Op.fin(Nt.Op.prim{q}, Pc.Pl.t(p), ps)
  Vw.one.u32(x, y, w, q, v => Re.Is(Pc.Pl.n(p), v, hx, lx) -> {Nt.Op.calc(Nt.Op.prim{q}, v, y) == Some{w} : Maybe<&2, Nt.Wd>} -> Go.Good(p, code, Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st),
    xn, xw, +a => ax => ex =>
      qx = halves(Pc.Pl.n(p), a, hx, lx, ax)
      Go.of(p, code, Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, result(a), w, (%calc(a) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; ex),
        Go.one(i => j => Go.Good(p, code, Con{Fg.El.w{i, j}, st}, h, l, ps, result(a), st), hx, lx, 2192, U32{a}, qx, run(a))),
    e)(rx, e)

def u32_shln(+x: Nt.Wd, +y: Nt.Wd) -> Oc.Proof(Nt.Op.prim{Nt.Prim.u32_shln{}}, x, y):
  Oc.first.u32(Nt.Prim.u32_shln{}, x, y, _ => _ => {==}, _ => _ => _ => {==}, +x0 =>
    Oc.right(7n, Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Wd.u32{x0}, y, {==}, +c =>
      Oc.run(Nt.Op.prim{Nt.Prim.u32_shln{}}, Nt.Wd.u32{x0}, Nt.Wd.nat{c}, True{}, Nt.Number.wd(Nt.Number.u32{U32.shln(U32{x0}, c)}), {==},
        _ => _ => {==},
        +p => +ps => +st => +h => +l => +r => _ => _ => +oy => _ => _ =>
          Go.u32(U32.shln(U32{x0}, c), p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shln{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2064, U32.from_nat(c)}, Con{Fg.El.w{0, U32{x0}}, st}}, h, l, ps, st, Pu.u32_shln(p, ps, U32{x0}, c, Cm.nat.fits(c, Pc.Pl.n(p), oy), st, h, l, r)))))

def u32_shrn(+x: Nt.Wd, +y: Nt.Wd) -> Oc.Proof(Nt.Op.prim{Nt.Prim.u32_shrn{}}, x, y):
  Oc.first.u32(Nt.Prim.u32_shrn{}, x, y, _ => _ => {==}, _ => _ => _ => {==}, +x0 =>
    Oc.right(7n, Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Wd.u32{x0}, y, {==}, +c =>
      Oc.run(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Nt.Wd.u32{x0}, Nt.Wd.nat{c}, True{}, Nt.Number.wd(Nt.Number.u32{U32.shrn(U32{x0}, c)}), {==},
        _ => _ => {==},
        +p => +ps => +st => +h => +l => +r => _ => _ => +oy => _ => _ =>
          Go.u32(U32.shrn(U32{x0}, c), p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_shrn{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2064, U32.from_nat(c)}, Con{Fg.El.w{0, U32{x0}}, st}}, h, l, ps, st, Pu.u32_shrn(p, ps, U32{x0}, c, Cm.nat.fits(c, Pc.Pl.n(p), oy), st, h, l, r)))))

# Other kinds
# -----------

def u32_to_nat(x: Nt.Wd, +y: Nt.Wd) -> Oc.Proof(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, x, y):
  Oc.left(9n, Nt.Op.prim{Nt.Prim.u32_to_nat{}}, x, y, {==}, +x0 =>
    +v = {Nt.Wd.nat{U32.to_nat(U32{x0})} : Nt.Wd}
    Oc.run(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Nt.Wd.u32{x0}, y, True{}, v, {==}, _ => _ => Bt.nat.some(U32.to_nat(U32{x0}), Lm.fits.u32(U32{x0})),
      +p => +ps => +st => +h => +l => +r => _ => _ => _ => _ => +fv =>
        Go.with(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_to_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, U32{x0}}, st}, h, l, ps, st, v, 2064, U32{x0}, (fv, Unit{}), {==}, Equal.sym(U32, U32.from_nat(U32.to_nat(U32{x0})), U32{x0}, U321.back(U32{x0})), Pu.u32_to_nat(p, ps, U32{x0}, st, h, l, r))))

def u32_count(x: Nt.Wd, +c: Nt.Count, +y: Nt.Wd) -> Oc.Proof(Nt.Op.prim{Nt.Prim.u32_count{c}}, x, y):
  Oc.left(9n, Nt.Op.prim{Nt.Prim.u32_count{c}}, x, y, {==}, +x0 =>
    Oc.run(Nt.Op.prim{Nt.Prim.u32_count{c}}, Nt.Wd.u32{x0}, y, True{}, Nt.Wd.nat{Nt.Count.get(c, U32{x0})}, {==},
      _ => _ => Bt.nat.some(Nt.Count.get(c, U32{x0}), Ct.fits(c, U32{x0})),
      +p => +ps => +st => +h => +l => +r => _ => _ => _ => _ => +fv =>
        ((fv, Unit{}), Pu.u32_count(c, p, ps, U32{x0}, st, h, l, r))))

def u32_from_nat(x: Nt.Wd, +y: Nt.Wd) -> Oc.Proof(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, x, y):
  Oc.left(7n, Nt.Op.prim{Nt.Prim.u32_from_nat{}}, x, y, {==}, +c =>
    Oc.run(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, Nt.Wd.nat{c}, y, True{}, Nt.Number.wd(Nt.Number.u32{U32.from_nat(c)}), {==}, _ => _ => {==},
      +p => +ps => +st => +h => +l => +r => _ => _ => _ => _ => _ =>
        Go.u32(U32.from_nat(c), p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_from_nat{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2064, U32.from_nat(c)}, st}, h, l, ps, st, Pu.u32_from_nat(p, ps, U32.from_nat(c), st, h, l, r))))

def u32_fit.of(+y: Nt.Wd, +c: Nat, +g: {Nat.is_le(c, Nms.n32()) == True{} : Bool}, +x0: Word(Nms.n32()), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{x0}, hx, lx), +e: {Some{Nt.Wd.word{c, Sd.Word.resize(Nms.n32(), c, x0)}} == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  Go.of(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, Nt.Wd.word{c, Sd.Word.resize(Nms.n32(), c, x0)}, w, e,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, Nt.Wd.word{c, Sd.Word.resize(Nms.n32(), c, x0)}, st), hx, lx, 2192, U32{x0}, qx,
        (((%Equal.sym(Bool, Nat.is_le(c, Nms.n32()), True{}, g) : {Nt.Op.fit(_, Nt.Wd.word{c, Sd.Word.resize(Nms.n32(), c, x0)}) == Some{Nt.Wd.word{c, Sd.Word.resize(Nms.n32(), c, x0)}} : Maybe<&2, Nt.Wd>}; {==} : {Nt.Wd.fit(Nt.Wd.word{c, Sd.Word.resize(Nms.n32(), c, x0)}) == Some{Nt.Wd.word{c, Sd.Word.resize(Nms.n32(), c, x0)}} : Maybe<&2, Nt.Wd>}), Unit{}), Pu.u32_fit(p, ps, x0, c, st, h, l, r))))

def u32_fit.if(b: Bool, +y: Nt.Wd, +c: Nat, +x0: Word(Nms.n32()), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{x0}, hx, lx), +ec: {Nat.is_le(c, Nms.n32()) == b : Bool}, +e: {Maybe.map(&2, Nt.Number, Nt.Wd, r => Nt.Number.wd(r), Nt.Number.if(b, Nt.Number.word{c, Sd.Word.resize(Nms.n32(), c, x0)})) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match b:
    case True{}:
      u32_fit.of(y, c, ec, x0, p, ps, hx, lx, st, h, l, w, r, rx, e)
    case False{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)

def u32_fit(x: Nt.Wd, +y: Nt.Wd, +j: Nat, frame: Oc.Step(Nt.Op.prim{Nt.Prim.u32_fit{j}}, x, y)) ->
  Oc.Done(Nt.Op.prim{Nt.Prim.u32_fit{j}}, x, y, frame):
  match frame:
    case Oc.Frame{+p, +ps, +hx, +lx, _, _, +st, +h, +l, +w, +r, +m, +rx, _, +e, +f}:
      Vw.one.u32(x, y, w, Nt.Prim.u32_fit{j}, v => @+rx: Re.Is(Pc.Pl.n(p), v, hx, lx) -> @+e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.u32_fit{j}}, v, y) == Some{w} : Maybe<&2, Nt.Wd>} -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_fit{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st),
        c => b => {==}, c => d => b => {==},
        +x0 => +rx => +e => u32_fit.if(Nat.is_le(j, Nms.n32()), y, j, x0, p, ps, hx, lx, st, h, l, w, r, rx, {==}, e), e)(rx, e)

def whole(n: Nat, w: Word(n)) -> {Sd.Word.resize(n, n, w) == w : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+b, +t}:
      Equal.cong(Word(p), Word(1n+p), x => WCon{b, x}, Sd.Word.resize(p, p, t), t, whole(p, t))

def u32_word(x: Nt.Wd, +y: Nt.Wd) -> Oc.Proof(Nt.Op.prim{Nt.Prim.u32_word{}}, x, y):
  Oc.left(9n, Nt.Op.prim{Nt.Prim.u32_word{}}, x, y, {==}, +x0 =>
    +v = {Nt.Wd.word{Nms.n32(), x0} : Nt.Wd}
    Oc.run(Nt.Op.prim{Nt.Prim.u32_word{}}, Nt.Wd.u32{x0}, y, True{}, v, {==}, _ => _ => {==},
      +p => +ps => +st => +h => +l => +r => _ => _ => _ => _ => _ =>
        Go.with(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_word{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, U32{x0}}, st}, h, l, ps, st, v, 6416, U32{x0}, ({==}, Unit{}), {==}, Equal.cong(Word(Nms.n32()), U32, x => U32{x}, x0, Sd.Word.resize(Nms.n32(), Nms.n32(), x0), Equal.sym(Word(Nms.n32()), Sd.Word.resize(Nms.n32(), Nms.n32(), x0), x0, whole(Nms.n32(), x0))), Pu.u32_word(p, ps, U32{x0}, st, h, l, r))))

def word_nat.of(+y: Nt.Wd, +c: Nat, +x0: Word(c), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.word{c, x0}, hx, lx), +e: {Some{Nt.Wd.nat.if(Nt.Nat.fits(N.to(c, x0)), N.to(c, x0))} == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  Go.of(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, Nt.Wd.nat{N.to(c, x0)}, w, (%Bt.nat.is(N.to(c, x0), Lm.fits.back(N.to(c, x0), Wo.fits(c, x0, Lk.word.fits(c, x0, Nt.Wd.word{c, x0}, K.p2.fst({Nt.Wd.fit(Nt.Wd.word{c, x0}) == Some{Nt.Wd.word{c, x0}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.word{c, x0}), ox))))) : {Some{_} == Some{w} : Maybe<&2, Nt.Wd>}; e : {Some{Nt.Wd.nat{N.to(c, x0)}} == Some{w} : Maybe<&2, Nt.Wd>}),
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, Nt.Wd.nat{N.to(c, x0)}, st), hx, lx, Rl.Hw(c), Wo.Low(c, x0), qx,
        Go.with(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{Rl.Hw(c), Wo.Low(c, x0)}, st}, h, l, ps, st, Nt.Wd.nat{N.to(c, x0)}, 2064, Wo.Low(c, x0), (Fit.nat(N.to(c, x0), Lm.fits.back(N.to(c, x0), Wo.fits(c, x0, Lk.word.fits(c, x0, Nt.Wd.word{c, x0}, K.p2.fst({Nt.Wd.fit(Nt.Wd.word{c, x0}) == Some{Nt.Wd.word{c, x0}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.word{c, x0}), ox))))), Unit{}), {==}, Wo.low(c, x0, Lk.word.fits(c, x0, Nt.Wd.word{c, x0}, K.p2.fst({Nt.Wd.fit(Nt.Wd.word{c, x0}) == Some{Nt.Wd.word{c, x0}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.word{c, x0}), ox))), Pu.word_nat(p, ps, Wo.Low(c, x0), c, Lk.word.fits(c, x0, Nt.Wd.word{c, x0}, K.p2.fst({Nt.Wd.fit(Nt.Wd.word{c, x0}) == Some{Nt.Wd.word{c, x0}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.word{c, x0}), ox)), st, h, l, r))))

def word_nat.if(b: Bool, +y: Nt.Wd, +j: Nat, +c: Nat, +x0: Word(c), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.word{c, x0}, hx, lx), +ec: {Nat.is_eq(j, c) == b : Bool}, +e: {Maybe.map(&2, Nt.Number, Nt.Wd, r => Nt.Number.wd(r), Nt.Number.if(b, Nt.Number.nat{Word.to_nat(c, x0)})) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match b:
    case True{}:
      %Equal.sym(Nat, j, c, K.eq.nat(j, c, ec)) : Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{_}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st)
      word_nat.of(y, c, x0, p, ps, hx, lx, st, h, l, w, r, rx, e)
    case False{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)

def word_nat(x: Nt.Wd, +y: Nt.Wd, +j: Nat, frame: Oc.Step(Nt.Op.prim{Nt.Prim.word_nat{j}}, x, y)) ->
  Oc.Done(Nt.Op.prim{Nt.Prim.word_nat{j}}, x, y, frame):
  match frame:
    case Oc.Frame{+p, +ps, +hx, +lx, _, _, +st, +h, +l, +w, +r, +m, +rx, _, +e, +f}:
      Vw.one.word(x, y, w, Nt.Prim.word_nat{j}, v => @+rx: Re.Is(Pc.Pl.n(p), v, hx, lx) -> @+e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.word_nat{j}}, v, y) == Some{w} : Maybe<&2, Nt.Wd>} -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_nat{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st),
        c => b => {==}, c => b => {==},
        +c => +x0 => +rx => +e => word_nat.if(Nat.is_eq(j, c), y, j, c, x0, p, ps, hx, lx, st, h, l, w, r, rx, {==}, e), e)(rx, e)

def word_u32.of(+y: Nt.Wd, +c: Nat, +x0: Word(c), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.word{c, x0}, hx, lx), +e: {Some{Nt.Wd.u32{Sd.Word.resize(c, Nms.n32(), x0)}} == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  Go.of(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, Nt.Wd.u32{Sd.Word.resize(c, Nms.n32(), x0)}, w, e,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, Nt.Wd.u32{Sd.Word.resize(c, Nms.n32(), x0)}, st), hx, lx, Rl.Hw(c), Wo.Low(c, x0), qx,
        (({==}, Unit{}), Pu.word_u32(p, ps, Wo.Low(c, x0), c, Lk.word.fits(c, x0, Nt.Wd.word{c, x0}, K.p2.fst({Nt.Wd.fit(Nt.Wd.word{c, x0}) == Some{Nt.Wd.word{c, x0}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.word{c, x0}), ox)), st, h, l, r))))

def word_u32.if(b: Bool, +y: Nt.Wd, +j: Nat, +c: Nat, +x0: Word(c), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.word{c, x0}, hx, lx), +ec: {Nat.is_eq(j, c) == b : Bool}, +e: {Maybe.map(&2, Nt.Number, Nt.Wd, r => Nt.Number.wd(r), Nt.Number.if(b, Nt.Number.u32{Wo.Low(c, x0)})) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match b:
    case True{}:
      %Equal.sym(Nat, j, c, K.eq.nat(j, c, ec)) : Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{_}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st)
      word_u32.of(y, c, x0, p, ps, hx, lx, st, h, l, w, r, rx, e)
    case False{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)

def word_u32(x: Nt.Wd, +y: Nt.Wd, +j: Nat, frame: Oc.Step(Nt.Op.prim{Nt.Prim.word_u32{j}}, x, y)) ->
  Oc.Done(Nt.Op.prim{Nt.Prim.word_u32{j}}, x, y, frame):
  match frame:
    case Oc.Frame{+p, +ps, +hx, +lx, _, _, +st, +h, +l, +w, +r, +m, +rx, _, +e, +f}:
      Vw.one.word(x, y, w, Nt.Prim.word_u32{j}, v => @+rx: Re.Is(Pc.Pl.n(p), v, hx, lx) -> @+e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.word_u32{j}}, v, y) == Some{w} : Maybe<&2, Nt.Wd>} -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_u32{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st),
        c => b => {==}, c => b => {==},
        +c => +x0 => +rx => +e => word_u32.if(Nat.is_eq(j, c), y, j, c, x0, p, ps, hx, lx, st, h, l, w, r, rx, {==}, e), e)(rx, e)

def word_tail.of(+y: Nt.Wd, +c: Nat, +b0: Bool, +x0: Word(c), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.word{1n+c, WCon{b0, x0}}, hx, lx), +e: {Some{Nt.Wd.word{c, x0}} == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  (+ox, +qx) = rx
  Go.of(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, Nt.Wd.word{c, x0}, w, e,
    Go.one(x => y => Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{x, y}, st}, h, l, ps, Nt.Wd.word{c, x0}, st), hx, lx, Rl.Hw(1n+c), Wo.Low(1n+c, WCon{b0, x0}), qx,
        Go.with(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{c}}, Pc.Pl.t(p), ps), Con{Fg.El.w{Rl.Hw(1n+c), Wo.Low(1n+c, WCon{b0, x0})}, st}, h, l, ps, st, Nt.Wd.word{c, x0}, Rl.Hw(c), U32.shr(Wo.Low(1n+c, WCon{b0, x0})), ((%Equal.sym(Bool, Nat.is_le(c, Nms.n32()), True{}, K.lt.weak(c, Nms.n32(), K.le.lt(c, Nms.n32(), Lk.word.fits(1n+c, WCon{b0, x0}, Nt.Wd.word{1n+c, WCon{b0, x0}}, K.p2.fst({Nt.Wd.fit(Nt.Wd.word{1n+c, WCon{b0, x0}}) == Some{Nt.Wd.word{1n+c, WCon{b0, x0}}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.word{1n+c, WCon{b0, x0}}), ox))))) : {Nt.Op.fit(_, Nt.Wd.word{c, x0}) == Some{Nt.Wd.word{c, x0}} : Maybe<&2, Nt.Wd>}; {==} : {Nt.Wd.fit(Nt.Wd.word{c, x0}) == Some{Nt.Wd.word{c, x0}} : Maybe<&2, Nt.Wd>}), Unit{}), {==}, Pu.tail.low(b0, c, x0, K.le.lt(c, Nms.n32(), Lk.word.fits(1n+c, WCon{b0, x0}, Nt.Wd.word{1n+c, WCon{b0, x0}}, K.p2.fst({Nt.Wd.fit(Nt.Wd.word{1n+c, WCon{b0, x0}}) == Some{Nt.Wd.word{1n+c, WCon{b0, x0}}} : Maybe<&2, Nt.Wd>}, Re.Sound(Pc.Pl.n(p), Nt.Wd.word{1n+c, WCon{b0, x0}}), ox)))), Pu.word_tail(p, ps, Rl.Hw(1n+c), Wo.Low(1n+c, WCon{b0, x0}), c, st, h, l, r))))

def word_tail.if(b: Bool, +y: Nt.Wd, +j: Nat, +c: Nat, +b0: Bool, +x0: Word(c), +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.word{1n+c, WCon{b0, x0}}, hx, lx), +ec: {Nat.is_eq(j, c) == b : Bool}, +e: {Maybe.map(&2, Nt.Number, Nt.Wd, r => Nt.Number.wd(r), Nt.Number.if(b, Nt.Number.word{c, x0})) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match b:
    case True{}:
      %Equal.sym(Nat, j, c, K.eq.nat(j, c, ec)) : Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{_}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st)
      word_tail.of(y, c, b0, x0, p, ps, hx, lx, st, h, l, w, r, rx, e)
    case False{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)

def word_tail.go(n: Nat, v: Word(n), +y: Nt.Wd, +j: Nat, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.word{n, v}, hx, lx), +e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.word_tail{j}}, Nt.Wd.word{n, v}, y) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st):
  match n v:
    case 0n WNil{}:
      K.none.some(Nt.Wd, Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st), w, e)
    case 1n++c WCon{+b0, +x0}:
      word_tail.if(Nat.is_eq(j, c), y, j, c, b0, x0, p, ps, hx, lx, st, h, l, w, r, rx, {==}, e)

def word_tail(x: Nt.Wd, +y: Nt.Wd, +j: Nat, frame: Oc.Step(Nt.Op.prim{Nt.Prim.word_tail{j}}, x, y)) ->
  Oc.Done(Nt.Op.prim{Nt.Prim.word_tail{j}}, x, y, frame):
  match frame:
    case Oc.Frame{+p, +ps, +hx, +lx, _, _, +st, +h, +l, +w, +r, +m, +rx, _, +e, +f}:
      Vw.one.word(x, y, w, Nt.Prim.word_tail{j}, v => @+rx: Re.Is(Pc.Pl.n(p), v, hx, lx) -> @+e: {Nt.Op.calc(Nt.Op.prim{Nt.Prim.word_tail{j}}, v, y) == Some{w} : Maybe<&2, Nt.Wd>} -> Go.Good(p, Em.Op.fin(Nt.Op.prim{Nt.Prim.word_tail{j}}, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, w, st),
        c => b => {==}, c => b => {==},
        +n => +v => +rx => +e => word_tail.go(n, v, y, j, p, ps, hx, lx, st, h, l, w, r, rx, e), e)(rx, e)
