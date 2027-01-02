# Drive: the state that a block starts with is right
# ==================================================
#
# Its names stand for what the values of the block give them (tab_right.bend). It stands at
# the place of its template.

import Base
import ../../../Shared/shared.bend as Sd
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Face/impl.bend as Fc
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./info_spec.bend as Is
import ./tab_spec.bend as T
import ./val_spec.bend as V
import ./val_kit.bend as Vk
import ./tab_kit.bend as K
import ./tab_less.bend as L
import ./tab_names.bend as N
import ./tab_nat.bend as W
import ./tab_known.bend as Kn
import ./tab_first.bend as Fi
import ./tab_start.bend as St
import ./tab_call.bend as C
import ./tab_right.bend as Ri
# the laws of other packages that the proofs use are filled in these files
import ./call_defs.bend as Cf
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/lin.bend as L1
import ../../../Shared/proofs/arith.bend as A
import ./code_sym.bend as Scode_s
import ./tab_view.bend as Tab
import ./terms.bend as Te

# Places
# ------

def two.use(m: Maybe<&2, Cd.Val>, n: Maybe<&2, Cd.Val>, -F: Cd.Val -> Cd.Val -> Cd.Step, -G: Type, -s: Cd.Step, h: L.StepIs(D.Step.map2(m, n, F), s), f: @+y: Cd.Val -> @+z: Cd.Val -> R.Is(m, y) -> R.Is(n, z) -> {F(y, z) == s : Cd.Step} -> G) -> G:
  match m n:
    case Some{+y} Some{+z}:
      f(y, z, {==}, {==}, K1.some.inj(Cd.Step, F(y, z), s, h))
    case Some{_} None{}:
      L.no.step(G, s, h)
    case None{} _:
      L.no.step(G, s, h)

def one.use(m: Maybe<&2, Cd.Val>, -F: Cd.Val -> Cd.Step, -G: Type, -s: Cd.Step, h: L.StepIs(D.Step.map(m, F), s), f: @+y: Cd.Val -> R.Is(m, y) -> {F(y) == s : Cd.Step} -> G) -> G:
  match m:
    case Some{+y}:
      f(y, {==}, K1.some.inj(Cd.Step, F(y), s, h))
    case None{}:
      L.no.step(G, s, h)

def frames.use(m: Maybe<&2, List<&2, Cd.Frame>>, -F: List<&2, Cd.Frame> -> Maybe<&2, Cd.Step>, -G: Type, -s: Cd.Step, h: L.StepIs(D.Frames.then(m, F), s), f: @+gs: List<&2, Cd.Frame> -> L.FramesAre(m, gs) -> L.StepIs(F(gs), s) -> G) -> G:
  match m:
    case Some{+gs}:
      f(gs, {==}, h)
    case None{}:
      L.no.step(G, s, h)

def when.use(ok: Bool, -v: Unit -> Maybe<&2, Cd.Step>, -s: Cd.Step, h: L.StepIs(D.Step.when(ok, v), s)) -> K1.P2(K1.Yes(ok), L.StepIs(v(Unit{}), s)):
  match ok:
    case True{}:
      ({==}, h)
    case False{}:
      L.no.step(K1.P2(K1.Yes(ok), L.StepIs(v(Unit{}), s)), s, h)

# what the state at hand says of its place and of what K holds there
def Stands(-u: Dr.Run, -fs: List<&2, Dr.Fr>, -ev: Maybe<&2, List<&2, Dr.Sym>>, -x: R.Cx, -r: D.Rho(), -n: Nat) -> Data:
  K1.P2(L.StepIs(D.Frames.then(R.den.frames(x, r, fs), gs => D.Run.pos(u, R.Cx.defs(x), r, gs)), R.Cx.at(x, n)), R.Room(u, fs, ev, x, r, n))

# the code c with the environment e, which is xs, for the frames gs; K holds zs, the values of ev
def code.stands(-c: Cd.Code, -e: List<&2, Dr.Sym>, -fs: List<&2, Dr.Fr>, -ev: List<&2, Dr.Sym>, -x: R.Cx, -r: D.Rho(), -n: Nat, -xs: Cd.Val, +gs: List<&2, Cd.Frame>, +zs: Cd.Val, +df: L.FramesAre(R.den.frames(x, r, fs), gs), de: R.Is(R.den.defs(x, r, e), xs),
  dv: R.is.defs2(x, r, ev, zs), p: {Te.next.State(c, xs, gs) == R.Cx.at(x, n) : Cd.Step}, g: R.Held(x, n, 4n, R.Gives(zs, gs))) -> Stands(Dr.Run.code{c, e}, fs, Some{ev}, x, r, n):
  ((%Equal.sym(Maybe<&2, List<&2, Cd.Frame>>, R.den.frames(x, r, fs), Some{gs}, df) : L.StepIs(D.Frames.then(_, js => D.Run.pos(Dr.Run.code{c, e}, R.Cx.defs(x), r, js)), R.Cx.at(x, n));
      (%Equal.sym(Maybe<&2, Cd.Val>, R.den.defs(x, r, e), Some{xs}, de) : L.StepIs(D.Step.map(_, z => Te.next.State(c, z, gs)), R.Cx.at(x, n));
        (%p : {Some{Te.next.State(c, xs, gs)} == Some{_} : Maybe<&2, Cd.Step>}; {==}))),
    (zs, (gs, (dv, (df, g)))))

# Bodies
# ------

# what K held at the start of the block b
def Words(-b: Dr.Body, -w: Fl.Way, -t: Dr.Tab, -x: R.Cx, -r: D.Rho(), -n: Nat) -> Data:
  R.Held(x, n, 4n, D.Body.words(b, w, t, R.Cx.defs(x), r, R.Cx.frames(x)))

def Place(-b: Dr.Body, -x: R.Cx, -r: D.Rho(), -n: Nat) -> Data:
  L.StepIs(D.Body.pos(b, R.Cx.defs(x), r, R.Cx.frames(x)), R.Cx.at(x, n))

def frs.stands(fs: List<&2, Dr.Fr>, -w: Fl.Way, -t: Dr.Tab, +x: R.Cx, +r: D.Rho(), -n: Nat, +h: Place(Dr.Body.frs{fs}, x, r, n), g: Words(Dr.Body.frs{fs}, w, t, x, r, n)) -> Stands(Dr.Run.val{Dr.Sym.nam{0n}}, fs, None{}, x, r, n):
  match fs:
    case Con{+f, +rest}:
      -t2 = Words(Dr.Body.frs{fs}, w, t, x, r, n)
      -t1 = Stands(Dr.Run.val{Dr.Sym.nam{0n}}, fs, None{}, x, r, n)
      {frames.use(R.den.frames(x, r, fs), +gs => D.Step.map(D.Rho.at(r, 0n), v => Cd.Step.ret(v, gs)), t2 -> t1, R.Cx.at(x, n), h,
        +gs => +df => i => one.use(D.Rho.at(r, 0n), v => Cd.Step.ret(v, gs), t2 -> t1, R.Cx.at(x, n), i,
          v => +dv => e => k => (h, (gs, (df, (%Equal.sym(Maybe<&2, Cd.Val>, D.Rho.at(r, 0n), Some{v}, dv) : R.Held(x, n, 4n, Nat.add(R.Maybe.words(_), Sp.Frames.words(gs))); (%dv : R.Held(x, n, 4n, Nat.add(D.Maybe.words(_, False{}), Sp.Frames.words(gs))); (%df : R.Held(x, n, 4n, Nat.add(D.Maybe.words(D.Rho.at(r, 0n), False{}), D.Frames.words(_))); k))))))))
        : t2 -> t1}(g)
    case Nil{}:
      L.no.step(Stands(Dr.Run.val{Dr.Sym.nam{0n}}, fs, None{}, x, r, n), R.Cx.at(x, n), h)

# the first values of a template stand for something
def Firsts(-ss: List<&2, Dr.Sym>, -x: R.Cx, -r: D.Rho()) -> Data:
  Sigma<&2, &2, Cd.Val, zs => R.is.defs2(x, r, ss, zs)>

# Calls of a def
# --------------

# what follows a value that is no list is the list itself
def append.clean(xs: Cd.Val, -ys: Cd.Val, h: K1.Yes(Ks.Val.is_clean(xs))) -> {Cd.Val.append(xs, ys) == ys : Cd.Val}:
  match xs:
    case Cd.Val.con{_, _}:
      K1.ff({Cd.Val.append(xs, ys) == ys : Cd.Val}, h)
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}

def append.imm(+u: Fl.Val, +E: D.Env, +xs: Cd.Val, -ys: Cd.Val, d: R.Is(D.Imm.den(D.Env.defs(E), u), xs), h: K1.Yes(Fl.Val.is_term(u))) -> {Cd.Val.append(xs, ys) == ys : Cd.Val}:
  {\{Cd.Val.con: w1023 => w1024 => h2 => K1.ff({Cd.Val.append(Cd.Val.con{w1023, w1024}, ys) == ys : Cd.Val}, h2); \{Cd.Val.nil: h2 => {==}; \{Cd.Val.lab: _ => h2 => {==}; \{Cd.Val.rfl: h2 => {==}; \{Cd.Val.opq: h2 => {==}; \{Cd.Val.tup: _ => _ => _ => h2 => {==}; \{Cd.Val.fun: _ => _ => _ => h2 => {==}; \{Cd.Val.exp: _ => _ => h2 => {==}; \{Cd.Val.pap: _ => _ => _ => h2 => {==}; \{}}}}}}}}}} : @xs2: Cd.Val -> @h2: K1.Yes(Ks.Val.is_term(xs2)) -> {Cd.Val.append(xs2, ys) == ys : Cd.Val}}(xs, (%V.val.term(E, u, xs, V.val.imm(E, u, xs, d)) : K1.Yes(_); h))

def append.const(u: Fl.Val, +E: D.Env, +xs: Cd.Val, -ys: Cd.Val, d: R.Is(D.Imm.den(D.Env.defs(E), u), xs)) -> {Cd.Val.append(xs, ys) == ys : Cd.Val}:
  match u:
    case Fl.Val.nil{}:
      %K1.some.inj(Cd.Val, Cd.Val.nil{}, xs, d) : {Cd.Val.append(_, ys) == ys : Cd.Val}
      {==}
    case Fl.Val.con{_, _}:
      K.no({Cd.Val.append(xs, ys) == ys : Cd.Val}, xs, d)
    case Fl.Val.odd{_}:
      K.no({Cd.Val.append(xs, ys) == ys : Cd.Val}, xs, d)
    case Fl.Val.lab{+k}:
      append.imm(u, E, xs, ys, d, {==})
    case Fl.Val.rfl{}:
      append.imm(u, E, xs, ys, d, {==})
    case Fl.Val.opq{}:
      append.imm(u, E, xs, ys, d, {==})
    case Fl.Val.tup{+q, +a, +b}:
      append.imm(u, E, xs, ys, d, {==})
    case Fl.Val.ctor{+k, +vs}:
      append.imm(u, E, xs, ys, d, {==})
    case Fl.Val.nat{+n}:
      append.imm(u, E, xs, ys, d, {==})
    case Fl.Val.u32{+z}:
      append.imm(u, E, xs, ys, d, {==})
    case Fl.Val.word{+n, +w}:
      append.imm(u, E, xs, ys, d, {==})
    case Fl.Val.fun{+f, +vs}:
      append.imm(u, E, xs, ys, d, {==})
    case Fl.Val.exp{+f, +vs}:
      append.imm(u, E, xs, ys, d, {==})

# the list of the arguments xs of a call, then the flag of the argument v, then v
def Args(d: Bool, xs: Cd.Val, v: Cd.Val) -> Cd.Val:
  Cd.Val.append(xs, Te.con.lab(d, v))

def args.end(-d: Bool, -kd: List<&2, Cd.Def>, -r: D.Rho(), -xs: Cd.Val, -v: Cd.Val, g: R.Is(D.Rho.at(r, 0n), v), e: {Args(d, xs, v) == Te.con.lab(d, v) : Cd.Val}) ->
  R.Is(D.Sym.den(kd, r, Dr.Sym.con{Dr.Sym.quan(d), Dr.Sym.con{Dr.Sym.nam{0n}, Dr.Sym.nil()}}), Args(d, xs, v)):
  %Equal.sym(Cd.Val, Args(d, xs, v), Te.con.lab(d, v), e) : R.Is(D.Sym.den(kd, r, Dr.Sym.con{Dr.Sym.quan(d), Dr.Sym.con{Dr.Sym.nam{0n}, Dr.Sym.nil()}}), _)
  %Equal.sym(Maybe<&2, Cd.Val>, D.Rho.at(r, 0n), Some{v}, g) : R.Is(Cd.Atom.vals.con(Some{Cd.Val.lab{Cd.Name.quan(d)}}, Cd.Atom.vals.con(_, Some{Cd.Val.nil{}})), Te.con.lab(d, v))
  {==}

def args.den(l: Dr.Sym, +d: Bool, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), +xs: Cd.Val, +v: Cd.Val, i: R.is.defs(x, r, l, xs), +g: R.Is(D.Rho.at(r, 0n), v)) ->
  R.Is(D.Sym.den(R.Cx.defs(x), r, Te.snoc.nam(l, d)), Args(d, xs, v)):
  match l:
    case Dr.Sym.nam{+j}:
      args.end(d, R.Cx.defs(x), r, xs, v, g, append.clean(xs, Te.con.lab(d, v), Ri.ent.clean(Dr.Tab.at(t, j), x, j, env, r, xs, N.tab.at(t, x, env, r, h, j, xs, i))))
    case Dr.Sym.imm{+u}:
      args.end(d, R.Cx.defs(x), r, xs, v, g, append.const(u, R.Cx.env(x), xs, Te.con.lab(d, v), i))
    case Dr.Sym.con{+a, +b}:
      -t1 = D.Sym.den(R.Cx.defs(x), r, Dr.Sym.con{a, Te.snoc.nam(b, d)})
      {N.cons.use(D.Sym.den(R.Cx.defs(x), r, a), D.Sym.den(R.Cx.defs(x), r, b), z => R.TabOk(t, x, env, r) -> R.Is(t1, Args(d, z, v)), xs, i,
        y => zs => j => k => e => Scode_s.con.mk(D.Sym.den(R.Cx.defs(x), r, a), D.Sym.den(R.Cx.defs(x), r, Te.snoc.nam(b, d)), y, Args(d, zs, v), j, args.den(b, d, t, x, env, r, e, zs, v, k, g)))
        : R.TabOk(t, x, env, r) -> R.Is(t1, Args(d, xs, v))}(h)

# the code of the def k that the optimizer has at hand is the one of K
def Found(-kd: List<&2, Cd.Def>, -k: List<&2, Word(8n)>, -c: Cd.Code) -> Data:
  Sigma<&2, &2, Cd.Def, d => K1.P2({Cd.Def.find(kd, k) == Some{d} : Maybe<&2, Cd.Def>}, {Dr.Fun.code(d) == Some{c} : Maybe<&2, Cd.Code>})>

def found.if(own: Bool, i: Maybe<&2, Fc.Info>, +d: Cd.Def, +E: D.Env, +k: List<&2, Word(8n)>, -c: Cd.Code, e: {Sd.Name.is_eq(Cd.Def.name(d), k) == own : Bool}, o: {Cd.Def.find(D.Env.defs(E), Cd.Def.name(d)) == Some{d} : Maybe<&2, Cd.Def>}, h: R.Info.part(i, D.Info.of(D.Env.book(E), k)),
  q: {Dr.Ctx.code.if(own, d, i) == Some{c} : Maybe<&2, Cd.Code>}) -> Found(D.Env.defs(E), k, c):
  match own i:
    case True{} _:
      (d, ((%Vk.name.eq(Cd.Def.name(d), k, e) : {Cd.Def.find(D.Env.defs(E), _) == Some{d} : Maybe<&2, Cd.Def>}; o), q))
    case False{} Some{Fc.Info{+ds, +w, Some{Fc.Body{+z, +f}}, +a, +il}}:
      (f, (Is.info.code(D.Env.book(E), k, Fc.Info{ds, w, Some{Fc.Body{z, f}}, a, il}, h, z, f, {==}), q))
    case False{} Some{Fc.Info{_, _, Some{Fc.Body.val{_}}, _, _}}:
      K1.none.some(Cd.Code, Found(D.Env.defs(E), k, c), c, q)
    case False{} Some{Fc.Info{_, _, Some{Fc.Body.rec{_, _}}, _, _}}:
      K1.none.some(Cd.Code, Found(D.Env.defs(E), k, c), c, q)
    case False{} Some{Fc.Info{_, _, None{}, _, _}}:
      K1.none.some(Cd.Code, Found(D.Env.defs(E), k, c), c, q)
    case False{} None{}:
      K1.none.some(Cd.Code, Found(D.Env.defs(E), k, c), c, q)

def found(+cx: Dr.Ctx, +E: D.Env, +k: List<&2, Word(8n)>, -c: Cd.Code, h: R.Ctx.fits(cx, E), q: {Dr.Ctx.code(cx, Dr.Ctx.info(cx, k), k) == Some{c} : Maybe<&2, Cd.Code>}) -> Found(D.Env.defs(E), k, c):
  (o, f) = h
  {\{Dr.Ctx: n => +d => ns => o2 => h2 => q2 => found.if(Sd.Name.is_eq(Cd.Def.name(d), k), Dr.Ctx.info(Dr.Ctx{n, d, ns}, k), d, E, k, c, {==}, o2, h2, q2); \{}} : @cx2: Dr.Ctx -> @o2: R.Ctx.own(cx2, E) -> @h2: R.Name.known(cx2, E, k) -> @q2: {Dr.Ctx.code(cx2, Dr.Ctx.info(cx2, k), k) == Some{c} : Maybe<&2, Cd.Code>} -> Found(D.Env.defs(E), k, c)}(cx, o, f(k), q)

def call.found(-kd: List<&2, Cd.Def>, -k: List<&2, Word(8n)>, -c: Cd.Code, -ys: Cd.Val, -kf: List<&2, Cd.Frame>, h: Found(kd, k, c)) -> {Cd.Step.call(Cd.Def.find(kd, k), ys, kf) == Cd.Step.next{Cd.State{c, Cd.Val.con{ys, Cd.Val.nil{}}, kf}} : Cd.Step}:
  (+d, (e, g)) = h
  -t2: Cd.Val = Cd.Val.con{ys, Cd.Val.nil{}}
  -t1: Cd.Step = Cd.Step.next{Cd.State{c, t2, kf}}
  %Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(kd, k), Some{d}, e) : {Cd.Step.call(_, ys, kf) == t1 : Cd.Step}
  {\{Cd.Def.fun: _ => _ => +c0 => h2 => (%K1.some.inj(Cd.Code, c0, c, h2) : {Cd.Step.next{Cd.State{c0, t2, kf}} == Cd.Step.next{Cd.State{_, t2, kf}} : Cd.Step}; {==}); \{Cd.Def.run: w1025 => w1026 => h2 => K1.none.some(Cd.Code, {Cd.Step.call(Some{Cd.Def.run{w1025, w1026}}, ys, kf) == t1 : Cd.Step}, c, h2); \{}}} : @d2: Cd.Def -> @h2: {Dr.Fun.code(d2) == Some{c} : Maybe<&2, Cd.Code>} -> {Cd.Step.call(Some{d2}, ys, kf) == t1 : Cd.Step}}(d, g)

# States
# ------

def right.of(+u: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +sl: Bool, +pl: Bool, +ev: Maybe<&2, List<&2, Dr.Sym>>, +x: R.Cx, -env: Fl.Val, +r: D.Rho(), tk: R.TabOk(t, x, env, r), p: {R.Cx.plain(x) == pl : Bool}, h: Stands(u, fs, ev, x, r, R.Cx.start(x))) ->
  R.Right(Dr.St{u, fs, t, Dr.Mode.new(sl, pl, ev)}, x, env):
  (a, b) = h
  (r, (R.Cx.start(x), (tk, (a, (K1.le.refl(R.Cx.start(x)), (b, (Unit{}, Equal.sym(Bool, R.Cx.plain(x), pl, p))))))))

# f: the first values of the template stand for something
def body.start(b: Dr.Body, +w: Fl.Way, +t: Dr.Tab, +sl: Bool, +pl: Bool, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +cx: Dr.Ctx, hc: R.Ctx.fits(cx, R.Cx.env(x)), +tk: R.TabOk(t, x, env, r), p: {R.Cx.plain(x) == pl : Bool}, f: @+k: Nat -> Firsts(Dr.Tab.first(t, w, k), x, r),
  h: Place(b, x, r, R.Cx.start(x)), g: Words(b, w, t, x, r, R.Cx.start(x)), +s: Dr.St, e: {Dr.Body.start(b, w, cx, t, sl, pl) == Some{s} : Maybe<&2, Dr.St>}) -> R.Right(s, x, env):
  match b:
    case Dr.Body.fun{+c, +vs}:
      -t4 = Words(Dr.Body.fun{c, vs}, w, t, x, r, R.Cx.start(x))
      +t1 = Dr.Syms.snoc(vs, Dr.Sym.nam{0n})
      -t3 = Stands(Dr.Run.code{c, t1}, Nil{}, Some{t1}, x, r, R.Cx.start(x))
      %K1.some.inj(Dr.St, Dr.Fun.start(c, t1, t, sl, pl), s, e) : R.Right(_, x, env)
      right.of(Dr.Run.code{c, t1}, Nil{}, t, sl, pl, Some{t1}, x, env, r, tk, p, {two.use(R.den.defs(x, r, vs), D.Rho.at(r, 0n), xs => v => Cd.Step.next{Cd.State{c, Cd.Val.snoc(xs, v), R.Cx.frames(x)}}, t4 -> t3, R.Cx.at(x, R.Cx.start(x)), h, +xs => +v => +i => +j => e4 => k2 => (+t2 = C.syms.snoc(vs, Dr.Sym.nam{0n}, R.Cx.defs(x), r, xs, v, i, j); code.stands(c, t1, Nil{}, t1, x, r, R.Cx.start(x), Cd.Val.snoc(xs, v), R.Cx.frames(x), Cd.Val.snoc(xs, v), {==}, t2, t2, e4, (%t2 : R.Held(x, R.Cx.start(x), 4n, Nat.add(D.Maybe.words(_, True{}), Sp.Frames.words(R.Cx.frames(x)))); k2)))) : t4 -> t3}(g))
    case Dr.Body.pap{+k, +d, +l}:
      -t8 = Words(Dr.Body.pap{k, d, l}, w, t, x, r, R.Cx.start(x))
      +t5 = Te.snoc.nam(l, d)
      By.maybe.of(Cd.Code, Dr.Ctx.code(cx, Dr.Ctx.info(cx, k), k), m => @e2: {Dr.Pap.start(m, t5, t, sl, pl) == Some{s} : Maybe<&2, Dr.St>} -> R.Right(s, x, env), q => e2 => K1.none.some(Dr.St, R.Right(s, x, env), s, e2), +c2 => q => e2 => (-t7 = Stands(Dr.Run.code{c2, [t5]}, Nil{}, Some{[t5]}, x, r, R.Cx.start(x)); (%K1.some.inj(Dr.St, Dr.Fun.start(c2, [t5], t, sl, pl), s, e2) : R.Right(_, x, env); right.of(Dr.Run.code{c2, [t5]}, Nil{}, t, sl, pl, Some{[t5]}, x, env, r, tk, p, {two.use(D.Sym.den(R.Cx.defs(x), r, l), D.Rho.at(r, 0n), xs3 => v2 => Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Args(d, xs3, v2), R.Cx.frames(x)), R.TabOk(t, x, env, r) -> Found(R.Cx.defs(x), k, c2) -> t8 -> t7, R.Cx.at(x, R.Cx.start(x)), h, +xs3 => +v2 => i3 => j2 => e5 => a2 => b3 => m3 => (+t6: Cd.Val = Cd.Val.con{Args(d, xs3, v2), Cd.Val.nil{}}; (+b22 = {Scode_s.con.mk(D.Sym.den(R.Cx.defs(x), r, t5), Some{Cd.Val.nil{}}, Args(d, xs3, v2), Cd.Val.nil{}, args.den(l, d, t, x, env, r, a2, xs3, v2, i3, j2), {==}) : R.Is(D.Syms.den(R.Cx.defs(x), r, [t5]), t6)}; code.stands(c2, [t5], Nil{}, [t5], x, r, R.Cx.start(x), t6, R.Cx.frames(x), t6, {==}, b22, b22, (%call.found(R.Cx.defs(x), k, c2, Args(d, xs3, v2), R.Cx.frames(x), b3) : {_ == R.Cx.at(x, R.Cx.start(x)) : Cd.Step}; e5), (%b22 : R.Held(x, R.Cx.start(x), 4n, Nat.add(D.Maybe.words(_, True{}), Sp.Frames.words(R.Cx.frames(x)))); m3))))) : R.TabOk(t, x, env, r) -> Found(R.Cx.defs(x), k, c2) -> t8 -> t7}(tk, found(cx, R.Cx.env(x), k, c2, hc, q), g)))))(e)
    case Dr.Body.args{+k, +l}:
      -t10 = Words(Dr.Body.args{k, l}, w, t, x, r, R.Cx.start(x))
      By.maybe.of(Cd.Code, Dr.Ctx.code(cx, Dr.Ctx.info(cx, k), k), m2 => @e3: {Dr.Pap.start(m2, l, t, sl, pl) == Some{s} : Maybe<&2, Dr.St>} -> R.Right(s, x, env), q2 => e3 => K1.none.some(Dr.St, R.Right(s, x, env), s, e3), +c3 => q2 => e3 => (-t9 = Stands(Dr.Run.code{c3, [l]}, Nil{}, Some{[l]}, x, r, R.Cx.start(x)); (%K1.some.inj(Dr.St, Dr.Fun.start(c3, [l], t, sl, pl), s, e3) : R.Right(_, x, env); right.of(Dr.Run.code{c3, [l]}, Nil{}, t, sl, pl, Some{[l]}, x, env, r, tk, p, {one.use(D.Sym.den(R.Cx.defs(x), r, l), xs4 => Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), xs4, R.Cx.frames(x)), Found(R.Cx.defs(x), k, c3) -> t10 -> t9, R.Cx.at(x, R.Cx.start(x)), h, +xs4 => i4 => e6 => a3 => b4 => (+t11: Cd.Val = Cd.Val.con{xs4, Cd.Val.nil{}}; (+b23 = {Scode_s.con.mk(D.Sym.den(R.Cx.defs(x), r, l), Some{Cd.Val.nil{}}, xs4, Cd.Val.nil{}, i4, {==}) : R.Is(D.Syms.den(R.Cx.defs(x), r, [l]), t11)}; code.stands(c3, [l], Nil{}, [l], x, r, R.Cx.start(x), t11, R.Cx.frames(x), t11, {==}, b23, b23, (%call.found(R.Cx.defs(x), k, c3, xs4, R.Cx.frames(x), a3) : {_ == R.Cx.at(x, R.Cx.start(x)) : Cd.Step}; e6), (%b23 : R.Held(x, R.Cx.start(x), 4n, Nat.add(D.Maybe.words(_, True{}), Sp.Frames.words(R.Cx.frames(x)))); b4))))) : Found(R.Cx.defs(x), k, c3) -> t10 -> t9}(found(cx, R.Cx.env(x), k, c3, hc, q2), g)))))(e)
    case Dr.Body.frs{+fs}:
      %K1.some.inj(Dr.St, Dr.St{Dr.Run.val{Dr.Sym.nam{0n}}, fs, t, Dr.Mode.new(sl, pl, None{})}, s, e) : R.Right(_, x, env)
      right.of(Dr.Run.val{Dr.Sym.nam{0n}}, fs, t, sl, pl, None{}, x, env, r, tk, p, frs.stands(fs, w, t, x, r, R.Cx.start(x), h, g))
    case Dr.Body.go{+c, +l, +fs, +k}:
      -t14 = Words(Dr.Body.go{c, l, fs, k}, w, t, x, r, R.Cx.start(x))
      +t13 = Dr.Tab.first(t, w, k)
      -t15 = Firsts(t13, x, r)
      -t12 = Stands(Dr.Run.code{c, l}, fs, Some{t13}, x, r, R.Cx.start(x))
      %K1.some.inj(Dr.St, Dr.Go.start(c, l, t13, fs, t, sl, pl), s, e) : R.Right(_, x, env)
      right.of(Dr.Run.code{c, l}, fs, t, sl, pl, Some{t13}, x, env, r, tk, p, {frames.use(R.den.frames(x, r, fs), gs => D.Step.map(R.den.defs(x, r, l), xs2 => Te.next.State(c, xs2, gs)), t15 -> t14 -> t12, R.Cx.at(x, R.Cx.start(x)), h, +gs => +df => i2 => one.use(R.den.defs(x, r, l), xs2 => Te.next.State(c, xs2, gs), t15 -> t14 -> t12, R.Cx.at(x, R.Cx.start(x)), i2, xs2 => de => p2 => a => b2 => {\{Tuple: +zs => dz => (+dv = {dz : R.Is(D.Syms.den(R.Cx.defs(x), r, t13), zs)}; code.stands(c, l, fs, t13, x, r, R.Cx.start(x), xs2, gs, zs, df, de, dv, p2, (%dv : R.Held(x, R.Cx.start(x), 4n, Nat.add(D.Maybe.words(_, True{}), Sp.Frames.words(gs))); (%df : R.Held(x, R.Cx.start(x), 4n, Nat.add(D.Maybe.words(D.Syms.den(R.Cx.defs(x), r, t13), True{}), D.Frames.words(_))); b2)))); \{}} : @z2: t15 -> t12}(a))) : t15 -> t14 -> t12}(f(k), g))

# The law
# -------

def few.some(-kd: List<&2, Cd.Def>, -r: D.Rho(), -ss: List<&2, Dr.Sym>, -w: Nat, h: Fi.Few(kd, r, ss, w)) -> Sigma<&2, &2, Cd.Val, zs => R.Is(D.Syms.den(kd, r, ss), zs)>:
  (zs, (d, _)) = h
  (zs, d)

def firsts.of(w: Fl.Way, +es: Dr.Ix, +m: Nat, +n: Nat, +k: Nat, +x: R.Cx, +ys: Cd.Val, a: K1.Yes(D.Ents.are_right(es, m, n)), e: {n == D.Rho.length(D.Rho.of(ys)) : Nat}) -> Firsts(Dr.Tab.first(Dr.Tab{es, m, n}, w, k), x, D.Ents.eval(R.Cx.defs(x), D.Ix.list(es, m), D.Rho.of(ys))):
  match w:
    case Fl.Way.frame{}:
      few.some(R.Cx.defs(x), D.Ents.eval(R.Cx.defs(x), D.Ix.list(es, m), D.Rho.of(ys)), Dr.Ents.first(es, m, 1n, 1n+k), W.cost(ys), Fi.first.one(es, m, n, 1n+k, R.Cx.defs(x), ys, a, e))
    case Fl.Way.run{}:
      few.some(R.Cx.defs(x), D.Ents.eval(R.Cx.defs(x), D.Ix.list(es, m), D.Rho.of(ys)), Dr.Ents.first(es, m, 0n, k), W.cost(ys), Fi.first.zero(es, m, n, k, R.Cx.defs(x), ys, a, e))
    case Fl.Way.exp{}:
      few.some(R.Cx.defs(x), D.Ents.eval(R.Cx.defs(x), D.Ix.list(es, m), D.Rho.of(ys)), Dr.Ents.first(es, m, 0n, k), W.cost(ys), Fi.first.zero(es, m, n, k, R.Cx.defs(x), ys, a, e))
    case Fl.Way.fun{_}:
      few.some(R.Cx.defs(x), D.Ents.eval(R.Cx.defs(x), D.Ix.list(es, m), D.Rho.of(ys)), Dr.Ents.first(es, m, 0n, k), W.cost(ys), Fi.first.zero(es, m, n, k, R.Cx.defs(x), ys, a, e))

def start.tpl(t: Dr.Tpl, +x: R.Cx, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +cx: Dr.Ctx, +s: Dr.St, p: {R.Cx.plain(x) == T.Tpl.has_plain(t) : Bool}, h: R.Starts(t, x, env, fs), hc: R.Ctx.fits(cx, R.Cx.env(x)), e: {Dr.Tpl.start(t, cx) == Some{s} : Maybe<&2, Dr.St>}) -> R.Right(s, x, env):
  match t:
    case Dr.Tpl{+w, +b, Dr.Tab{+es, +m, +n}, +sl}:
      (_, (a, (g, (+ys, (d0, l))))) = h
      +t3 = R.eval.defs(x, es, m, ys)
      +t2 = D.Vals.fit(D.Fit.terms{}, ys)
      +t1 = D.Tab.fits(False{}, Dr.Tab{es, m, n}, env)
      +d = {d0 : R.is.den(x, env, ys)}
      {\{Tuple: +f => h3 => {\{Tuple: _ => \{Tuple: +a2 => \{Tuple: +en => ef => (+c = W.cost(ys); +k = Sp.Frames.words(R.Cx.frames(x)); body.start(b, w, Dr.Tab{es, m, n}, sl, Dr.Plain.fits(sl, n), x, env, t3, cx, hc, (Tab.list.length(es, m), (Ri.names.length(es, m, n, R.Cx.defs(x), D.Rho.of(ys), a2), (en, Ri.ents.right(es, m, n, x, env, ys, Nat.add(c, k), (R.Cx.start(x), {\{Tuple: first => \{Tuple: +u2 => \{Tuple: c2 => k2 => (first, (u2, (c2, K1.le.trans(Nat.add(c, k), Nat.add(5n, u2), Nat.add(8n, u2), k2, L1.le.sum(5n, 8n, u2, u2, {==}, K1.le.refl(u2)))))); \{}}; \{}}; \{}} : @h2: R.Held(x, R.Cx.start(x), 5n, Nat.add(c, k)) -> R.Held(x, R.Cx.start(x), 8n, Nat.add(c, k))}(l)), A.le.to(c, Nat.add(k, c), Nat.add(c, k), L1.le.up(k, c), K1.add.comm(k, c)), d, K1.and.l(t2, t1, f), a2, ef)))), p, j => firsts.of(w, es, m, n, j, x, ys, a2, (%St.den.length(env, R.Cx.env(x), ys, d) : {n == _ : Nat}; en)), h3, (%d : R.Held(x, R.Cx.start(x), 4n, D.Tpl.words.of(_, w, b, Dr.Tab{es, m, n}, R.Cx.defs(x), R.Cx.frames(x))); g), s, e)); \{}}; \{}}; \{}} : @f2: Kn.Fit(False{}, es, m, n, env) -> R.Right(s, x, env)}(Kn.fit.parts(False{}, es, m, n, env, K1.and.r(t2, t1, f))); \{}} : @a3: K1.P2(K1.Yes(Bool.and(t2, t1)), Place(b, x, t3, R.Cx.start(x))) -> R.Right(s, x, env)}(when.use(Bool.and(t2, t1), u => D.Body.pos(b, R.Cx.defs(x), t3, R.Cx.frames(x)), R.Cx.at(x, R.Cx.start(x)), (%d : L.StepIs(D.Tpl.pos.of(_, D.Fit.terms{}, b, Dr.Tab{es, m, n}, R.Cx.defs(x), env, R.Cx.frames(x)), R.Cx.at(x, R.Cx.start(x))); a)))

def T.start.ok(t, x, p, env, fs, h, cx, hc, s, e):
  start.tpl(t, x, env, fs, cx, s, p, h, hc, e)
