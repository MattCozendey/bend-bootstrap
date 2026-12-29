# Drive: the state that a block starts with is right
# ==================================================
#
# Its names stand for what the values of the block give them (tab_right.bend). It stands at
# the place of its template.

import Base
import ../../../Shared/tree.bend as Tr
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

# Places
# ------

def two.use(m: Maybe<&2, Cd.Val>, n: Maybe<&2, Cd.Val>, -F: Cd.Val -> Cd.Val -> Cd.Step, -G: Type, -s: Cd.Step, h: L.StepIs(D.Step.map2(m, n, F), s), f: @+y: Cd.Val -> @+z: Cd.Val -> R.Is(m, y) -> R.Is(n, z) -> {F(y, z) == s : Cd.Step} -> G) -> G:
  match m n:
    case Some{+y} Some{+z}:
      f(y, z, {==}, {==}, K.some.inj(Cd.Step, F(y, z), s, h))
    case Some{_} None{}:
      L.no.step(G, s, h)
    case None{} _:
      L.no.step(G, s, h)

def one.use(m: Maybe<&2, Cd.Val>, -F: Cd.Val -> Cd.Step, -G: Type, -s: Cd.Step, h: L.StepIs(D.Step.map(m, F), s), f: @+y: Cd.Val -> R.Is(m, y) -> {F(y) == s : Cd.Step} -> G) -> G:
  match m:
    case Some{+y}:
      f(y, {==}, K.some.inj(Cd.Step, F(y), s, h))
    case None{}:
      L.no.step(G, s, h)

def frames.use(m: Maybe<&2, List<&2, Cd.Frame>>, -F: List<&2, Cd.Frame> -> Maybe<&2, Cd.Step>, -G: Type, -s: Cd.Step, h: L.StepIs(D.Frames.then(m, F), s), f: @+gs: List<&2, Cd.Frame> -> L.FramesAre(m, gs) -> L.StepIs(F(gs), s) -> G) -> G:
  match m:
    case Some{+gs}:
      f(gs, {==}, h)
    case None{}:
      L.no.step(G, s, h)

def when.use(ok: Bool, -v: Unit -> Maybe<&2, Cd.Step>, -s: Cd.Step, h: L.StepIs(D.Step.when(ok, v), s)) -> R.P2(R.True(ok), L.StepIs(v(Unit{}), s)):
  match ok:
    case True{}:
      ({==}, h)
    case False{}:
      L.no.step(R.P2(R.True(False{}), L.StepIs(v(Unit{}), s)), s, h)

# what the state at hand says of its place and of what K holds there
def Stands(-u: Dr.Run, -fs: List<&2, Dr.Fr>, -ev: Maybe<&2, List<&2, Dr.Sym>>, -x: R.Cx, -r: D.Rho(), -n: Nat) -> Data:
  R.P2(L.StepIs(D.Frames.then(D.Frs.den(R.Cx.defs(x), r, fs, R.Cx.frames(x)), +gs => D.Run.pos(u, R.Cx.defs(x), r, gs)), R.Cx.at(x, n)), R.Room(u, fs, ev, x, r, n))

# the code c with the environment e, which is xs, for the frames gs; K holds zs, the values of ev
def code.stands(-c: Cd.Code, -e: List<&2, Dr.Sym>, -fs: List<&2, Dr.Fr>, -ev: List<&2, Dr.Sym>, -x: R.Cx, -r: D.Rho(), -n: Nat, -xs: Cd.Val, +gs: List<&2, Cd.Frame>, +zs: Cd.Val, +df: L.FramesAre(D.Frs.den(R.Cx.defs(x), r, fs, R.Cx.frames(x)), gs), de: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs),
  dv: R.Is(D.Syms.den(R.Cx.defs(x), r, ev), zs), p: {Cd.Step.next{Cd.State{c, xs, gs}} == R.Cx.at(x, n) : Cd.Step}, g: R.Held(x, n, 4n, R.Gives(zs, gs))) -> Stands(Dr.Run.code{c, e}, fs, Some{ev}, x, r, n):
  ((%Equal.sym(Maybe<&2, List<&2, Cd.Frame>>, D.Frs.den(R.Cx.defs(x), r, fs, R.Cx.frames(x)), Some{gs}, df) : L.StepIs(D.Frames.then(_, +js => D.Run.pos(Dr.Run.code{c, e}, R.Cx.defs(x), r, js)), R.Cx.at(x, n));
      (%Equal.sym(Maybe<&2, Cd.Val>, D.Syms.den(R.Cx.defs(x), r, e), Some{xs}, de) : L.StepIs(D.Step.map(_, z => Cd.Step.next{Cd.State{c, z, gs}}), R.Cx.at(x, n));
        Equal.cong(Cd.Step, Maybe<&2, Cd.Step>, z => Some{z}, Cd.Step.next{Cd.State{c, xs, gs}}, R.Cx.at(x, n), p))),
    (zs, (gs, (dv, (df, g)))))

# Bodies
# ------

# what K held at the start of the block b
def Words(-b: Dr.Body, -w: Fl.Way, -t: Dr.Tab, -x: R.Cx, -r: D.Rho(), -n: Nat) -> Data:
  R.Held(x, n, 4n, D.Body.words(b, w, t, R.Cx.defs(x), r, R.Cx.frames(x)))

def Place(-b: Dr.Body, -x: R.Cx, -r: D.Rho(), -n: Nat) -> Data:
  L.StepIs(D.Body.pos(b, R.Cx.defs(x), r, R.Cx.frames(x)), R.Cx.at(x, n))

def fun.at(-f: Cd.Code, -vs: List<&2, Dr.Sym>, -w: Fl.Way, -t: Dr.Tab, +x: R.Cx, -r: D.Rho(), -n: Nat, +xs: Cd.Val, +v: Cd.Val, e: {Cd.Step.next{Cd.State{f, Cd.Val.snoc(xs, v), R.Cx.frames(x)}} == R.Cx.at(x, n) : Cd.Step},
  +d: R.Is(D.Syms.den(R.Cx.defs(x), r, Dr.Syms.snoc(vs, Dr.Sym.nam{0n})), Cd.Val.snoc(xs, v)), g: Words(Dr.Body.fun{f, vs}, w, t, x, r, n)) -> Stands(Dr.Run.code{f, Dr.Syms.snoc(vs, Dr.Sym.nam{0n})}, Nil{}, Some{Dr.Syms.snoc(vs, Dr.Sym.nam{0n})}, x, r, n):
  code.stands(f, Dr.Syms.snoc(vs, Dr.Sym.nam{0n}), Nil{}, Dr.Syms.snoc(vs, Dr.Sym.nam{0n}), x, r, n, Cd.Val.snoc(xs, v), R.Cx.frames(x), Cd.Val.snoc(xs, v), {==}, d, d, e,
    (%d : R.Held(x, n, 4n, Nat.add(D.Maybe.words(_, True{}), Sp.Frames.words(R.Cx.frames(x)))); g))

def fun.stands(+f: Cd.Code, +vs: List<&2, Dr.Sym>, -w: Fl.Way, -t: Dr.Tab, +x: R.Cx, +r: D.Rho(), -n: Nat, h: Place(Dr.Body.fun{f, vs}, x, r, n), g: Words(Dr.Body.fun{f, vs}, w, t, x, r, n)) ->
  Stands(Dr.Run.code{f, Dr.Syms.snoc(vs, Dr.Sym.nam{0n})}, Nil{}, Some{Dr.Syms.snoc(vs, Dr.Sym.nam{0n})}, x, r, n):
  {two.use(D.Syms.den(R.Cx.defs(x), r, vs), D.Rho.at(r, 0n), xs => v => Cd.Step.next{Cd.State{f, Cd.Val.snoc(xs, v), R.Cx.frames(x)}},
    Words(Dr.Body.fun{f, vs}, w, t, x, r, n) -> Stands(Dr.Run.code{f, Dr.Syms.snoc(vs, Dr.Sym.nam{0n})}, Nil{}, Some{Dr.Syms.snoc(vs, Dr.Sym.nam{0n})}, x, r, n), R.Cx.at(x, n), h,
    xs => v => i => j => e => k => fun.at(f, vs, w, t, x, r, n, xs, v, e, C.syms.snoc(vs, Dr.Sym.nam{0n}, R.Cx.defs(x), r, xs, v, i, j), k))
    : Words(Dr.Body.fun{f, vs}, w, t, x, r, n) -> Stands(Dr.Run.code{f, Dr.Syms.snoc(vs, Dr.Sym.nam{0n})}, Nil{}, Some{Dr.Syms.snoc(vs, Dr.Sym.nam{0n})}, x, r, n)}(g)

def frs.at(-f: Dr.Fr, -fs: List<&2, Dr.Fr>, -w: Fl.Way, -t: Dr.Tab, -x: R.Cx, -r: D.Rho(), -n: Nat, +gs: List<&2, Cd.Frame>, +v: Cd.Val, +df: L.FramesAre(D.Frs.den(R.Cx.defs(x), r, Con{f, fs}, R.Cx.frames(x)), gs), +dv: R.Is(D.Rho.at(r, 0n), v),
  h: Place(Dr.Body.frs{Con{f, fs}}, x, r, n), g: Words(Dr.Body.frs{Con{f, fs}}, w, t, x, r, n)) -> Stands(Dr.Run.val{Dr.Sym.nam{0n}}, Con{f, fs}, None{}, x, r, n):
  (h, (gs, (df,
    (%Equal.sym(Maybe<&2, Cd.Val>, D.Rho.at(r, 0n), Some{v}, dv) : R.Held(x, n, 4n, Nat.add(R.Maybe.words(_), Sp.Frames.words(gs)));
      (%dv : R.Held(x, n, 4n, Nat.add(D.Maybe.words(_, False{}), Sp.Frames.words(gs)));
        (%df : R.Held(x, n, 4n, Nat.add(D.Maybe.words(D.Rho.at(r, 0n), False{}), D.Frames.words(_))); g))))))

def frs.stands(fs: List<&2, Dr.Fr>, -w: Fl.Way, -t: Dr.Tab, +x: R.Cx, +r: D.Rho(), -n: Nat, +h: Place(Dr.Body.frs{fs}, x, r, n), g: Words(Dr.Body.frs{fs}, w, t, x, r, n)) -> Stands(Dr.Run.val{Dr.Sym.nam{0n}}, fs, None{}, x, r, n):
  match fs:
    case Con{+f, +rest}:
      {frames.use(D.Frs.den(R.Cx.defs(x), r, Con{f, rest}, R.Cx.frames(x)), +gs => D.Step.map(D.Rho.at(r, 0n), v => Cd.Step.ret(v, gs)), Words(Dr.Body.frs{Con{f, rest}}, w, t, x, r, n) -> Stands(Dr.Run.val{Dr.Sym.nam{0n}}, Con{f, rest}, None{}, x, r, n), R.Cx.at(x, n), h,
        gs => df => i => one.use(D.Rho.at(r, 0n), v => Cd.Step.ret(v, gs), Words(Dr.Body.frs{Con{f, rest}}, w, t, x, r, n) -> Stands(Dr.Run.val{Dr.Sym.nam{0n}}, Con{f, rest}, None{}, x, r, n), R.Cx.at(x, n), i,
          v => dv => e => k => frs.at(f, rest, w, t, x, r, n, gs, v, df, dv, h, k)))
        : Words(Dr.Body.frs{Con{f, rest}}, w, t, x, r, n) -> Stands(Dr.Run.val{Dr.Sym.nam{0n}}, Con{f, rest}, None{}, x, r, n)}(g)
    case Nil{}:
      L.no.step(Stands(Dr.Run.val{Dr.Sym.nam{0n}}, Nil{}, None{}, x, r, n), R.Cx.at(x, n), h)

# the first values of a template stand for something
def Firsts(-ss: List<&2, Dr.Sym>, -x: R.Cx, -r: D.Rho()) -> Data:
  Sigma<&2, &2, Cd.Val, zs => R.Is(D.Syms.den(R.Cx.defs(x), r, ss), zs)>

def go.at(-c: Cd.Code, -e: List<&2, Dr.Sym>, -fs: List<&2, Dr.Fr>, -k: Nat, -w: Fl.Way, -t: Dr.Tab, -x: R.Cx, -r: D.Rho(), -n: Nat, +gs: List<&2, Cd.Frame>, -xs: Cd.Val, +df: L.FramesAre(D.Frs.den(R.Cx.defs(x), r, fs, R.Cx.frames(x)), gs), de: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs),
  p: {Cd.Step.next{Cd.State{c, xs, gs}} == R.Cx.at(x, n) : Cd.Step}, z: Firsts(Dr.Tab.first(t, w, k), x, r), g: Words(Dr.Body.go{c, e, fs, k}, w, t, x, r, n)) -> Stands(Dr.Run.code{c, e}, fs, Some{Dr.Tab.first(t, w, k)}, x, r, n):
  (+zs, dz) = z
  +dv = {dz : R.Is(D.Syms.den(R.Cx.defs(x), r, Dr.Tab.first(t, w, k)), zs)}
  code.stands(c, e, fs, Dr.Tab.first(t, w, k), x, r, n, xs, gs, zs, df, de, dv, p,
    (%dv : R.Held(x, n, 4n, Nat.add(D.Maybe.words(_, True{}), Sp.Frames.words(gs)));
      (%df : R.Held(x, n, 4n, Nat.add(D.Maybe.words(D.Syms.den(R.Cx.defs(x), r, Dr.Tab.first(t, w, k)), True{}), D.Frames.words(_))); g)))

def go.stands(+c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +k: Nat, -w: Fl.Way, -t: Dr.Tab, +x: R.Cx, +r: D.Rho(), -n: Nat, h: Place(Dr.Body.go{c, e, fs, k}, x, r, n), z: Firsts(Dr.Tab.first(t, w, k), x, r), g: Words(Dr.Body.go{c, e, fs, k}, w, t, x, r, n)) ->
  Stands(Dr.Run.code{c, e}, fs, Some{Dr.Tab.first(t, w, k)}, x, r, n):
  {frames.use(D.Frs.den(R.Cx.defs(x), r, fs, R.Cx.frames(x)), gs => D.Step.map(D.Syms.den(R.Cx.defs(x), r, e), xs => Cd.Step.next{Cd.State{c, xs, gs}}),
    Firsts(Dr.Tab.first(t, w, k), x, r) -> Words(Dr.Body.go{c, e, fs, k}, w, t, x, r, n) -> Stands(Dr.Run.code{c, e}, fs, Some{Dr.Tab.first(t, w, k)}, x, r, n), R.Cx.at(x, n), h,
    gs => df => i => one.use(D.Syms.den(R.Cx.defs(x), r, e), xs => Cd.Step.next{Cd.State{c, xs, gs}}, Firsts(Dr.Tab.first(t, w, k), x, r) -> Words(Dr.Body.go{c, e, fs, k}, w, t, x, r, n) -> Stands(Dr.Run.code{c, e}, fs, Some{Dr.Tab.first(t, w, k)}, x, r, n), R.Cx.at(x, n), i,
      xs => de => p => a => b => go.at(c, e, fs, k, w, t, x, r, n, gs, xs, df, de, p, a, b)))
    : Firsts(Dr.Tab.first(t, w, k), x, r) -> Words(Dr.Body.go{c, e, fs, k}, w, t, x, r, n) -> Stands(Dr.Run.code{c, e}, fs, Some{Dr.Tab.first(t, w, k)}, x, r, n)}(z, g)

# Calls of a def
# --------------

# what follows a value that is no list is the list itself
def append.clean(xs: Cd.Val, -ys: Cd.Val, h: R.True(Ks.Val.is_clean(xs))) -> {Cd.Val.append(xs, ys) == ys : Cd.Val}:
  match xs:
    case Cd.Val.con{a, b}:
      K.ff({Cd.Val.append(Cd.Val.con{a, b}, ys) == ys : Cd.Val}, h)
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

def append.term(xs: Cd.Val, -ys: Cd.Val, h: R.True(Ks.Val.is_term(xs))) -> {Cd.Val.append(xs, ys) == ys : Cd.Val}:
  match xs:
    case Cd.Val.con{a, b}:
      K.ff({Cd.Val.append(Cd.Val.con{a, b}, ys) == ys : Cd.Val}, h)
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

def append.imm(+u: Fl.Val, +E: D.Env, +xs: Cd.Val, -ys: Cd.Val, d: R.Is(D.Imm.den(D.Env.defs(E), u), xs), h: R.True(Fl.Val.is_term(u))) -> {Cd.Val.append(xs, ys) == ys : Cd.Val}:
  append.term(xs, ys, (%V.val.term(E, u, xs, V.val.imm(E, u, xs, d)) : R.True(_); h))

def append.const(u: Fl.Val, +E: D.Env, +xs: Cd.Val, -ys: Cd.Val, d: R.Is(D.Imm.den(D.Env.defs(E), u), xs)) -> {Cd.Val.append(xs, ys) == ys : Cd.Val}:
  match u:
    case Fl.Val.nil{}:
      %K.some.inj(Cd.Val, Cd.Val.nil{}, xs, d) : {Cd.Val.append(_, ys) == ys : Cd.Val}
      {==}
    case Fl.Val.con{_, _}:
      K.no({Cd.Val.append(xs, ys) == ys : Cd.Val}, xs, d)
    case Fl.Val.odd{_}:
      K.no({Cd.Val.append(xs, ys) == ys : Cd.Val}, xs, d)
    case Fl.Val.lab{+k}:
      append.imm(Fl.Val.lab{k}, E, xs, ys, d, {==})
    case Fl.Val.rfl{}:
      append.imm(Fl.Val.rfl{}, E, xs, ys, d, {==})
    case Fl.Val.opq{}:
      append.imm(Fl.Val.opq{}, E, xs, ys, d, {==})
    case Fl.Val.tup{+q, +a, +b}:
      append.imm(Fl.Val.tup{q, a, b}, E, xs, ys, d, {==})
    case Fl.Val.ctor{+k, +vs}:
      append.imm(Fl.Val.ctor{k, vs}, E, xs, ys, d, {==})
    case Fl.Val.nat{+n}:
      append.imm(Fl.Val.nat{n}, E, xs, ys, d, {==})
    case Fl.Val.u32{+z}:
      append.imm(Fl.Val.u32{z}, E, xs, ys, d, {==})
    case Fl.Val.word{+n, +w}:
      append.imm(Fl.Val.word{n, w}, E, xs, ys, d, {==})
    case Fl.Val.fun{+f, +vs}:
      append.imm(Fl.Val.fun{f, vs}, E, xs, ys, d, {==})
    case Fl.Val.exp{+f, +vs}:
      append.imm(Fl.Val.exp{f, vs}, E, xs, ys, d, {==})

# the list of the arguments xs of a call, then the flag of the argument v, then v
def Args(d: Bool, xs: Cd.Val, v: Cd.Val) -> Cd.Val:
  Cd.Val.append(xs, Cd.Val.con{Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{v, Cd.Val.nil{}}})

def args.end(-d: Bool, -kd: List<&2, Cd.Def>, -r: D.Rho(), -xs: Cd.Val, -v: Cd.Val, g: R.Is(D.Rho.at(r, 0n), v), e: {Args(d, xs, v) == Cd.Val.con{Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{v, Cd.Val.nil{}}} : Cd.Val}) ->
  R.Is(D.Sym.den(kd, r, Dr.Sym.con{Dr.Sym.quan(d), Dr.Sym.con{Dr.Sym.nam{0n}, Dr.Sym.nil()}}), Args(d, xs, v)):
  %Equal.sym(Cd.Val, Args(d, xs, v), Cd.Val.con{Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{v, Cd.Val.nil{}}}, e) : R.Is(D.Sym.den(kd, r, Dr.Sym.con{Dr.Sym.quan(d), Dr.Sym.con{Dr.Sym.nam{0n}, Dr.Sym.nil()}}), _)
  %Equal.sym(Maybe<&2, Cd.Val>, D.Rho.at(r, 0n), Some{v}, g) : R.Is(Cd.Atom.vals.con(Some{Cd.Val.lab{Cd.Name.quan(d)}}, Cd.Atom.vals.con(_, Some{Cd.Val.nil{}})), Cd.Val.con{Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{v, Cd.Val.nil{}}})
  {==}

def args.den(l: Dr.Sym, +d: Bool, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), +xs: Cd.Val, +v: Cd.Val, i: R.Is(D.Sym.den(R.Cx.defs(x), r, l), xs), +g: R.Is(D.Rho.at(r, 0n), v)) ->
  R.Is(D.Sym.den(R.Cx.defs(x), r, Dr.Args.snoc(l, d, Dr.Sym.nam{0n})), Args(d, xs, v)):
  match l:
    case Dr.Sym.nam{+j}:
      args.end(d, R.Cx.defs(x), r, xs, v, g, append.clean(xs, Cd.Val.con{Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{v, Cd.Val.nil{}}}, Ri.ent.clean(Dr.Tab.at(t, j), x, j, env, r, xs, N.tab.at(t, x, env, r, h, j, xs, i))))
    case Dr.Sym.imm{+u}:
      args.end(d, R.Cx.defs(x), r, xs, v, g, append.const(u, R.Cx.env(x), xs, Cd.Val.con{Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{v, Cd.Val.nil{}}}, i))
    case Dr.Sym.con{+a, +b}:
      {N.cons.use(D.Sym.den(R.Cx.defs(x), r, a), D.Sym.den(R.Cx.defs(x), r, b), z => R.TabOk(t, x, env, r) -> R.Is(D.Sym.den(R.Cx.defs(x), r, Dr.Sym.con{a, Dr.Args.snoc(b, d, Dr.Sym.nam{0n})}), Args(d, z, v)), xs, i,
        y => zs => j => k => e => Vk.con.mk(D.Sym.den(R.Cx.defs(x), r, a), D.Sym.den(R.Cx.defs(x), r, Dr.Args.snoc(b, d, Dr.Sym.nam{0n})), y, Args(d, zs, v), j, args.den(b, d, t, x, env, r, e, zs, v, k, g)))
        : R.TabOk(t, x, env, r) -> R.Is(D.Sym.den(R.Cx.defs(x), r, Dr.Sym.con{a, Dr.Args.snoc(b, d, Dr.Sym.nam{0n})}), Args(d, xs, v))}(h)

# the code of the def k that the optimizer has at hand is the one of K
def Found(-kd: List<&2, Cd.Def>, -k: List<&2, Word(8n)>, -c: Cd.Code) -> Data:
  Sigma<&2, &2, Cd.Def, d => R.P2({Cd.Def.find(kd, k) == Some{d} : Maybe<&2, Cd.Def>}, {Dr.Fun.code(d) == Some{c} : Maybe<&2, Cd.Code>})>

def found.if(own: Bool, i: Maybe<&2, Fc.Info>, +d: Cd.Def, +E: D.Env, +k: List<&2, Word(8n)>, -c: Cd.Code, e: {Sd.Name.is_eq(Cd.Def.name(d), k) == own : Bool}, o: {Cd.Def.find(D.Env.defs(E), Cd.Def.name(d)) == Some{d} : Maybe<&2, Cd.Def>}, h: R.Info.part(i, D.Info.of(D.Env.book(E), k)),
  q: {Dr.Ctx.code.if(own, d, i) == Some{c} : Maybe<&2, Cd.Code>}) -> Found(D.Env.defs(E), k, c):
  match own i:
    case True{} _:
      (d, ((%Vk.name.eq(Cd.Def.name(d), k, e) : {Cd.Def.find(D.Env.defs(E), _) == Some{d} : Maybe<&2, Cd.Def>}; o), q))
    case False{} Some{Fc.Info{+ds, +w, Some{Fc.Body{+z, +f}}, +a, +il}}:
      (f, (Is.info.code(D.Env.book(E), k, Fc.Info{ds, w, Some{Fc.Body{z, f}}, a, il}, h, z, f, {==}), q))
    case False{} Some{Fc.Info{_, _, Some{Fc.Body.val{_}}, _, _}}:
      K.none.some(Cd.Code, Found(D.Env.defs(E), k, c), c, q)
    case False{} Some{Fc.Info{_, _, Some{Fc.Body.rec{_, _}}, _, _}}:
      K.none.some(Cd.Code, Found(D.Env.defs(E), k, c), c, q)
    case False{} Some{Fc.Info{_, _, None{}, _, _}}:
      K.none.some(Cd.Code, Found(D.Env.defs(E), k, c), c, q)
    case False{} None{}:
      K.none.some(Cd.Code, Found(D.Env.defs(E), k, c), c, q)

def found.of(cx: Dr.Ctx, +E: D.Env, +k: List<&2, Word(8n)>, -c: Cd.Code, o: R.Ctx.own(cx, E), h: R.Name.known(cx, E, k), q: {Dr.Ctx.code(cx, Dr.Ctx.info(cx, k), k) == Some{c} : Maybe<&2, Cd.Code>}) -> Found(D.Env.defs(E), k, c):
  match cx:
    case Dr.Ctx{+n, +d, +ns}:
      found.if(Sd.Name.is_eq(Cd.Def.name(d), k), Dr.Ctx.info(Dr.Ctx{n, d, ns}, k), d, E, k, c, {==}, o, h, q)

def found(+cx: Dr.Ctx, +E: D.Env, +k: List<&2, Word(8n)>, -c: Cd.Code, h: R.Ctx.fits(cx, E), q: {Dr.Ctx.code(cx, Dr.Ctx.info(cx, k), k) == Some{c} : Maybe<&2, Cd.Code>}) -> Found(D.Env.defs(E), k, c):
  (o, f) = h
  found.of(cx, E, k, c, o, f(k), q)

def call.def(d: Cd.Def, -c: Cd.Code, -ys: Cd.Val, -kf: List<&2, Cd.Frame>, h: {Dr.Fun.code(d) == Some{c} : Maybe<&2, Cd.Code>}) -> {Cd.Step.call(Some{d}, ys, kf) == Cd.Step.next{Cd.State{c, Cd.Val.con{ys, Cd.Val.nil{}}, kf}} : Cd.Step}:
  match d:
    case Cd.Def.fun{_, _, +c0}:
      %K.some.inj(Cd.Code, c0, c, h) : {Cd.Step.next{Cd.State{c0, Cd.Val.con{ys, Cd.Val.nil{}}, kf}} == Cd.Step.next{Cd.State{_, Cd.Val.con{ys, Cd.Val.nil{}}, kf}} : Cd.Step}
      {==}
    case Cd.Def.run{k, c0}:
      K.none.some(Cd.Code, {Cd.Step.call(Some{Cd.Def.run{k, c0}}, ys, kf) == Cd.Step.next{Cd.State{c, Cd.Val.con{ys, Cd.Val.nil{}}, kf}} : Cd.Step}, c, h)

def call.found(-kd: List<&2, Cd.Def>, -k: List<&2, Word(8n)>, -c: Cd.Code, -ys: Cd.Val, -kf: List<&2, Cd.Frame>, h: Found(kd, k, c)) -> {Cd.Step.call(Cd.Def.find(kd, k), ys, kf) == Cd.Step.next{Cd.State{c, Cd.Val.con{ys, Cd.Val.nil{}}, kf}} : Cd.Step}:
  (+d, (e, g)) = h
  %Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(kd, k), Some{d}, e) : {Cd.Step.call(_, ys, kf) == Cd.Step.next{Cd.State{c, Cd.Val.con{ys, Cd.Val.nil{}}, kf}} : Cd.Step}
  call.def(d, c, ys, kf, g)

def pap.at(+c: Cd.Code, -k: List<&2, Word(8n)>, +d: Bool, +l: Dr.Sym, -w: Fl.Way, +t: Dr.Tab, +x: R.Cx, -env: Fl.Val, +r: D.Rho(), -n: Nat, +xs: Cd.Val, +v: Cd.Val, e: {Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Args(d, xs, v), R.Cx.frames(x)) == R.Cx.at(x, n) : Cd.Step}, +a: R.Is(D.Sym.den(R.Cx.defs(x), r, Dr.Args.snoc(l, d, Dr.Sym.nam{0n})), Args(d, xs, v)),
  q: Found(R.Cx.defs(x), k, c), g: Words(Dr.Body.pap{k, d, l}, w, t, x, r, n)) -> Stands(Dr.Run.code{c, [Dr.Args.snoc(l, d, Dr.Sym.nam{0n})]}, Nil{}, Some{[Dr.Args.snoc(l, d, Dr.Sym.nam{0n})]}, x, r, n):
  +b = {Vk.con.mk(D.Sym.den(R.Cx.defs(x), r, Dr.Args.snoc(l, d, Dr.Sym.nam{0n})), Some{Cd.Val.nil{}}, Args(d, xs, v), Cd.Val.nil{}, a, {==}) : R.Is(D.Syms.den(R.Cx.defs(x), r, [Dr.Args.snoc(l, d, Dr.Sym.nam{0n})]), Cd.Val.con{Args(d, xs, v), Cd.Val.nil{}})}
  code.stands(c, [Dr.Args.snoc(l, d, Dr.Sym.nam{0n})], Nil{}, [Dr.Args.snoc(l, d, Dr.Sym.nam{0n})], x, r, n, Cd.Val.con{Args(d, xs, v), Cd.Val.nil{}}, R.Cx.frames(x), Cd.Val.con{Args(d, xs, v), Cd.Val.nil{}}, {==}, b, b,
    Equal.trans(Cd.Step, Cd.Step.next{Cd.State{c, Cd.Val.con{Args(d, xs, v), Cd.Val.nil{}}, R.Cx.frames(x)}}, Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Args(d, xs, v), R.Cx.frames(x)), R.Cx.at(x, n),
      Equal.sym(Cd.Step, Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Args(d, xs, v), R.Cx.frames(x)), Cd.Step.next{Cd.State{c, Cd.Val.con{Args(d, xs, v), Cd.Val.nil{}}, R.Cx.frames(x)}}, call.found(R.Cx.defs(x), k, c, Args(d, xs, v), R.Cx.frames(x), q)), e),
    (%b : R.Held(x, n, 4n, Nat.add(D.Maybe.words(_, True{}), Sp.Frames.words(R.Cx.frames(x)))); g))

def pap.stands(+c: Cd.Code, +k: List<&2, Word(8n)>, +d: Bool, +l: Dr.Sym, -w: Fl.Way, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), -n: Nat, tk: R.TabOk(t, x, env, r), q: Found(R.Cx.defs(x), k, c), h: Place(Dr.Body.pap{k, d, l}, x, r, n), g: Words(Dr.Body.pap{k, d, l}, w, t, x, r, n)) ->
  Stands(Dr.Run.code{c, [Dr.Args.snoc(l, d, Dr.Sym.nam{0n})]}, Nil{}, Some{[Dr.Args.snoc(l, d, Dr.Sym.nam{0n})]}, x, r, n):
  {two.use(D.Sym.den(R.Cx.defs(x), r, l), D.Rho.at(r, 0n), xs => v => Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Args(d, xs, v), R.Cx.frames(x)),
    R.TabOk(t, x, env, r) -> Found(R.Cx.defs(x), k, c) -> Words(Dr.Body.pap{k, d, l}, w, t, x, r, n) -> Stands(Dr.Run.code{c, [Dr.Args.snoc(l, d, Dr.Sym.nam{0n})]}, Nil{}, Some{[Dr.Args.snoc(l, d, Dr.Sym.nam{0n})]}, x, r, n), R.Cx.at(x, n), h,
    xs => v => i => j => e => a => b => m => pap.at(c, k, d, l, w, t, x, env, r, n, xs, v, e, args.den(l, d, t, x, env, r, a, xs, v, i, j), b, m))
    : R.TabOk(t, x, env, r) -> Found(R.Cx.defs(x), k, c) -> Words(Dr.Body.pap{k, d, l}, w, t, x, r, n) -> Stands(Dr.Run.code{c, [Dr.Args.snoc(l, d, Dr.Sym.nam{0n})]}, Nil{}, Some{[Dr.Args.snoc(l, d, Dr.Sym.nam{0n})]}, x, r, n)}(tk, q, g)

def args.at(+c: Cd.Code, -k: List<&2, Word(8n)>, +l: Dr.Sym, -w: Fl.Way, -t: Dr.Tab, +x: R.Cx, +r: D.Rho(), -n: Nat, +xs: Cd.Val, e: {Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), xs, R.Cx.frames(x)) == R.Cx.at(x, n) : Cd.Step}, a: R.Is(D.Sym.den(R.Cx.defs(x), r, l), xs),
  q: Found(R.Cx.defs(x), k, c), g: Words(Dr.Body.args{k, l}, w, t, x, r, n)) -> Stands(Dr.Run.code{c, [l]}, Nil{}, Some{[l]}, x, r, n):
  +b = {Vk.con.mk(D.Sym.den(R.Cx.defs(x), r, l), Some{Cd.Val.nil{}}, xs, Cd.Val.nil{}, a, {==}) : R.Is(D.Syms.den(R.Cx.defs(x), r, [l]), Cd.Val.con{xs, Cd.Val.nil{}})}
  code.stands(c, [l], Nil{}, [l], x, r, n, Cd.Val.con{xs, Cd.Val.nil{}}, R.Cx.frames(x), Cd.Val.con{xs, Cd.Val.nil{}}, {==}, b, b,
    Equal.trans(Cd.Step, Cd.Step.next{Cd.State{c, Cd.Val.con{xs, Cd.Val.nil{}}, R.Cx.frames(x)}}, Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), xs, R.Cx.frames(x)), R.Cx.at(x, n),
      Equal.sym(Cd.Step, Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), xs, R.Cx.frames(x)), Cd.Step.next{Cd.State{c, Cd.Val.con{xs, Cd.Val.nil{}}, R.Cx.frames(x)}}, call.found(R.Cx.defs(x), k, c, xs, R.Cx.frames(x), q)), e),
    (%b : R.Held(x, n, 4n, Nat.add(D.Maybe.words(_, True{}), Sp.Frames.words(R.Cx.frames(x)))); g))

def args.stands(+c: Cd.Code, +k: List<&2, Word(8n)>, +l: Dr.Sym, -w: Fl.Way, -t: Dr.Tab, +x: R.Cx, +r: D.Rho(), -n: Nat, q: Found(R.Cx.defs(x), k, c), h: Place(Dr.Body.args{k, l}, x, r, n), g: Words(Dr.Body.args{k, l}, w, t, x, r, n)) -> Stands(Dr.Run.code{c, [l]}, Nil{}, Some{[l]}, x, r, n):
  {one.use(D.Sym.den(R.Cx.defs(x), r, l), xs => Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), xs, R.Cx.frames(x)), Found(R.Cx.defs(x), k, c) -> Words(Dr.Body.args{k, l}, w, t, x, r, n) -> Stands(Dr.Run.code{c, [l]}, Nil{}, Some{[l]}, x, r, n), R.Cx.at(x, n), h,
    xs => i => e => a => b => args.at(c, k, l, w, t, x, r, n, xs, e, i, a, b)) : Found(R.Cx.defs(x), k, c) -> Words(Dr.Body.args{k, l}, w, t, x, r, n) -> Stands(Dr.Run.code{c, [l]}, Nil{}, Some{[l]}, x, r, n)}(q, g)

# States
# ------

def right.of(+u: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +sl: Bool, +pl: Bool, +ev: Maybe<&2, List<&2, Dr.Sym>>, +x: R.Cx, -env: Fl.Val, +r: D.Rho(), tk: R.TabOk(t, x, env, r), p: {R.Cx.plain(x) == pl : Bool}, h: Stands(u, fs, ev, x, r, R.Cx.start(x))) ->
  R.Right(Dr.St{u, fs, t, Dr.Mode.new(sl, pl, ev)}, x, env):
  (a, b) = h
  (r, (R.Cx.start(x), (tk, (a, (W.le.refl(R.Cx.start(x)), (b, (Unit{}, Equal.sym(Bool, R.Cx.plain(x), pl, p))))))))

def pap.start(m: Maybe<&2, Cd.Code>, +k: List<&2, Word(8n)>, +d: Bool, +l: Dr.Sym, -w: Fl.Way, +t: Dr.Tab, +sl: Bool, +pl: Bool, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +cx: Dr.Ctx, hc: R.Ctx.fits(cx, R.Cx.env(x)), +tk: R.TabOk(t, x, env, r), p: {R.Cx.plain(x) == pl : Bool},
  h: Place(Dr.Body.pap{k, d, l}, x, r, R.Cx.start(x)), g: Words(Dr.Body.pap{k, d, l}, w, t, x, r, R.Cx.start(x)), +s: Dr.St, q: {Dr.Ctx.code(cx, Dr.Ctx.info(cx, k), k) == m : Maybe<&2, Cd.Code>}, e: {Dr.Pap.start(m, Dr.Args.snoc(l, d, Dr.Sym.nam{0n}), t, sl, pl) == Some{s} : Maybe<&2, Dr.St>}) -> R.Right(s, x, env):
  match m:
    case Some{+c}:
      %K.some.inj(Dr.St, Dr.Fun.start(c, [Dr.Args.snoc(l, d, Dr.Sym.nam{0n})], t, sl, pl), s, e) : R.Right(_, x, env)
      right.of(Dr.Run.code{c, [Dr.Args.snoc(l, d, Dr.Sym.nam{0n})]}, Nil{}, t, sl, pl, Some{[Dr.Args.snoc(l, d, Dr.Sym.nam{0n})]}, x, env, r, tk, p, pap.stands(c, k, d, l, w, t, x, env, r, R.Cx.start(x), tk, found(cx, R.Cx.env(x), k, c, hc, q), h, g))
    case None{}:
      K.none.some(Dr.St, R.Right(s, x, env), s, e)

def args.start(m: Maybe<&2, Cd.Code>, +k: List<&2, Word(8n)>, +l: Dr.Sym, -w: Fl.Way, +t: Dr.Tab, +sl: Bool, +pl: Bool, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +cx: Dr.Ctx, hc: R.Ctx.fits(cx, R.Cx.env(x)), +tk: R.TabOk(t, x, env, r), p: {R.Cx.plain(x) == pl : Bool},
  h: Place(Dr.Body.args{k, l}, x, r, R.Cx.start(x)), g: Words(Dr.Body.args{k, l}, w, t, x, r, R.Cx.start(x)), +s: Dr.St, q: {Dr.Ctx.code(cx, Dr.Ctx.info(cx, k), k) == m : Maybe<&2, Cd.Code>}, e: {Dr.Pap.start(m, l, t, sl, pl) == Some{s} : Maybe<&2, Dr.St>}) -> R.Right(s, x, env):
  match m:
    case Some{+c}:
      %K.some.inj(Dr.St, Dr.Fun.start(c, [l], t, sl, pl), s, e) : R.Right(_, x, env)
      right.of(Dr.Run.code{c, [l]}, Nil{}, t, sl, pl, Some{[l]}, x, env, r, tk, p, args.stands(c, k, l, w, t, x, r, R.Cx.start(x), found(cx, R.Cx.env(x), k, c, hc, q), h, g))
    case None{}:
      K.none.some(Dr.St, R.Right(s, x, env), s, e)

# f: the first values of the template stand for something
def body.start(b: Dr.Body, +w: Fl.Way, +t: Dr.Tab, +sl: Bool, +pl: Bool, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +cx: Dr.Ctx, hc: R.Ctx.fits(cx, R.Cx.env(x)), +tk: R.TabOk(t, x, env, r), p: {R.Cx.plain(x) == pl : Bool}, f: @+k: Nat -> Firsts(Dr.Tab.first(t, w, k), x, r),
  h: Place(b, x, r, R.Cx.start(x)), g: Words(b, w, t, x, r, R.Cx.start(x)), +s: Dr.St, e: {Dr.Body.start(b, w, cx, t, sl, pl) == Some{s} : Maybe<&2, Dr.St>}) -> R.Right(s, x, env):
  match b:
    case Dr.Body.fun{+c, +vs}:
      %K.some.inj(Dr.St, Dr.Fun.start(c, Dr.Syms.snoc(vs, Dr.Sym.nam{0n}), t, sl, pl), s, e) : R.Right(_, x, env)
      right.of(Dr.Run.code{c, Dr.Syms.snoc(vs, Dr.Sym.nam{0n})}, Nil{}, t, sl, pl, Some{Dr.Syms.snoc(vs, Dr.Sym.nam{0n})}, x, env, r, tk, p, fun.stands(c, vs, w, t, x, r, R.Cx.start(x), h, g))
    case Dr.Body.pap{+k, +d, +l}:
      pap.start(Dr.Ctx.code(cx, Dr.Ctx.info(cx, k), k), k, d, l, w, t, sl, pl, x, env, r, cx, hc, tk, p, h, g, s, {==}, e)
    case Dr.Body.args{+k, +l}:
      args.start(Dr.Ctx.code(cx, Dr.Ctx.info(cx, k), k), k, l, w, t, sl, pl, x, env, r, cx, hc, tk, p, h, g, s, {==}, e)
    case Dr.Body.frs{+fs}:
      %K.some.inj(Dr.St, Dr.St{Dr.Run.val{Dr.Sym.nam{0n}}, fs, t, Dr.Mode.new(sl, pl, None{})}, s, e) : R.Right(_, x, env)
      right.of(Dr.Run.val{Dr.Sym.nam{0n}}, fs, t, sl, pl, None{}, x, env, r, tk, p, frs.stands(fs, w, t, x, r, R.Cx.start(x), h, g))
    case Dr.Body.go{+c, +l, +fs, +k}:
      %K.some.inj(Dr.St, Dr.Go.start(c, l, Dr.Tab.first(t, w, k), fs, t, sl, pl), s, e) : R.Right(_, x, env)
      right.of(Dr.Run.code{c, l}, fs, t, sl, pl, Some{Dr.Tab.first(t, w, k)}, x, env, r, tk, p, go.stands(c, l, fs, k, w, t, x, r, R.Cx.start(x), h, f(k), g))

# The law
# -------

def few.some(-kd: List<&2, Cd.Def>, -r: D.Rho(), -ss: List<&2, Dr.Sym>, -w: Nat, h: Fi.Few(kd, r, ss, w)) -> Sigma<&2, &2, Cd.Val, zs => R.Is(D.Syms.den(kd, r, ss), zs)>:
  (zs, (d, _)) = h
  (zs, d)

def firsts.of(w: Fl.Way, +es: Tr.Tree<Maybe<&2, Dr.Ent>>, +m: Nat, +n: Nat, +k: Nat, +x: R.Cx, +ys: Cd.Val, a: R.True(D.Ents.are_right(es, m, n)), e: {n == D.Rho.length(D.Rho.of(ys)) : Nat}) -> Firsts(Dr.Tab.first(Dr.Tab{es, m, n}, w, k), x, D.Ents.eval(R.Cx.defs(x), D.Ix.list(es, m), D.Rho.of(ys))):
  match w:
    case Fl.Way.frame{}:
      few.some(R.Cx.defs(x), D.Ents.eval(R.Cx.defs(x), D.Ix.list(es, m), D.Rho.of(ys)), Dr.Ents.first(es, m, 1n, 1n+k), W.cost(ys), Fi.first.one(es, m, n, 1n+k, R.Cx.defs(x), ys, a, e))
    case Fl.Way.run{}:
      few.some(R.Cx.defs(x), D.Ents.eval(R.Cx.defs(x), D.Ix.list(es, m), D.Rho.of(ys)), Dr.Ents.first(es, m, 0n, k), W.cost(ys), Fi.first.zero(es, m, n, k, R.Cx.defs(x), ys, a, e))
    case Fl.Way.exp{}:
      few.some(R.Cx.defs(x), D.Ents.eval(R.Cx.defs(x), D.Ix.list(es, m), D.Rho.of(ys)), Dr.Ents.first(es, m, 0n, k), W.cost(ys), Fi.first.zero(es, m, n, k, R.Cx.defs(x), ys, a, e))
    case Fl.Way.fun{_}:
      few.some(R.Cx.defs(x), D.Ents.eval(R.Cx.defs(x), D.Ix.list(es, m), D.Rho.of(ys)), Dr.Ents.first(es, m, 0n, k), W.cost(ys), Fi.first.zero(es, m, n, k, R.Cx.defs(x), ys, a, e))

def held.slack(-x: R.Cx, -n: Nat, +a: Nat, +b: Nat, +w: Nat, l: W.Le(a, b), h: R.Held(x, n, a, w)) -> R.Held(x, n, b, w):
  (first, (+u, (c, k))) = h
  (first, (u, (c, W.le.trans(w, Nat.add(a, u), Nat.add(b, u), k, W.le.add(a, b, u, u, l, W.le.refl(u))))))

def start.fit(+w: Fl.Way, +b: Dr.Body, +es: Tr.Tree<Maybe<&2, Dr.Ent>>, +m: Nat, +n: Nat, +sl: Bool, +x: R.Cx, +env: Fl.Val, +cx: Dr.Ctx, +s: Dr.St, +ys: Cd.Val, p: {R.Cx.plain(x) == Dr.Plain.fits(sl, n) : Bool}, hc: R.Ctx.fits(cx, R.Cx.env(x)), e: {Dr.Body.start(b, w, cx, Dr.Tab{es, m, n}, sl, Dr.Plain.fits(sl, n)) == Some{s} : Maybe<&2, Dr.St>},
  +d: R.Is(D.Val.den(R.Cx.env(x), env), ys), l: R.Held(x, R.Cx.start(x), 5n, R.Gives(ys, R.Cx.frames(x))), t: R.True(Ks.Val.are_terms(ys)), f: Kn.Fit(False{}, es, m, n, env), h: Place(b, x, D.Ents.eval(R.Cx.defs(x), D.Ix.list(es, m), D.Rho.of(ys)), R.Cx.start(x)),
  g: Words(b, w, Dr.Tab{es, m, n}, x, D.Ents.eval(R.Cx.defs(x), D.Ix.list(es, m), D.Rho.of(ys)), R.Cx.start(x))) -> R.Right(s, x, env):
  (_, (+a, (+en, ef))) = f
  +c = W.cost(ys)
  +k = Sp.Frames.words(R.Cx.frames(x))
  body.start(b, w, Dr.Tab{es, m, n}, sl, Dr.Plain.fits(sl, n), x, env, D.Ents.eval(R.Cx.defs(x), D.Ix.list(es, m), D.Rho.of(ys)), cx, hc,
    Ri.tab.right(es, m, n, x, env, ys, Nat.add(c, k), (R.Cx.start(x), held.slack(x, R.Cx.start(x), 5n, 8n, Nat.add(c, k), {==}, l)), W.le.to(c, Nat.add(k, c), Nat.add(c, k), W.le.more(k, c), W.add.comm(k, c)), d, t, a, ef, en), p,
    j => firsts.of(w, es, m, n, j, x, ys, a, Equal.trans(Nat, n, Fl.Val.length(env), D.Rho.length(D.Rho.of(ys)), en, St.den.length(env, R.Cx.env(x), ys, d))), h, g, s, e)

def start.when(+w: Fl.Way, +b: Dr.Body, +es: Tr.Tree<Maybe<&2, Dr.Ent>>, +m: Nat, +n: Nat, +sl: Bool, +x: R.Cx, +env: Fl.Val, +cx: Dr.Ctx, +s: Dr.St, +ys: Cd.Val, p: {R.Cx.plain(x) == Dr.Plain.fits(sl, n) : Bool}, hc: R.Ctx.fits(cx, R.Cx.env(x)), e: {Dr.Body.start(b, w, cx, Dr.Tab{es, m, n}, sl, Dr.Plain.fits(sl, n)) == Some{s} : Maybe<&2, Dr.St>},
  d: R.Is(D.Val.den(R.Cx.env(x), env), ys), l: R.Held(x, R.Cx.start(x), 5n, R.Gives(ys, R.Cx.frames(x))),
  a: R.P2(R.True(Bool.and(D.Vals.fit(D.Fit.terms{}, ys), D.Tab.fits(False{}, Dr.Tab{es, m, n}, env))), Place(b, x, D.Ents.eval(R.Cx.defs(x), D.Ix.list(es, m), D.Rho.of(ys)), R.Cx.start(x))), g: Words(b, w, Dr.Tab{es, m, n}, x, D.Ents.eval(R.Cx.defs(x), D.Ix.list(es, m), D.Rho.of(ys)), R.Cx.start(x))) -> R.Right(s, x, env):
  (+f, h) = a
  start.fit(w, b, es, m, n, sl, x, env, cx, s, ys, p, hc, e, d, l, K.and.l(D.Vals.fit(D.Fit.terms{}, ys), D.Tab.fits(False{}, Dr.Tab{es, m, n}, env), f),
    Kn.fit.parts(False{}, es, m, n, env, K.and.r(D.Vals.fit(D.Fit.terms{}, ys), D.Tab.fits(False{}, Dr.Tab{es, m, n}, env), f)), h, g)

def start.tpl(t: Dr.Tpl, +x: R.Cx, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +cx: Dr.Ctx, +s: Dr.St, p: {R.Cx.plain(x) == T.Tpl.has_plain(t) : Bool}, h: R.Starts(t, x, env, fs), hc: R.Ctx.fits(cx, R.Cx.env(x)), e: {Dr.Tpl.start(t, cx) == Some{s} : Maybe<&2, Dr.St>}) -> R.Right(s, x, env):
  match t:
    case Dr.Tpl{+w, +b, Dr.Tab{+es, +m, +n}, +sl}:
      (_, (a, (g, (+ys, (d0, l))))) = h
      +d = {d0 : R.Is(D.Val.den(R.Cx.env(x), env), ys)}
      start.when(w, b, es, m, n, sl, x, env, cx, s, ys, p, hc, e, d, l,
        when.use(Bool.and(D.Vals.fit(D.Fit.terms{}, ys), D.Tab.fits(False{}, Dr.Tab{es, m, n}, env)), u => D.Body.pos(b, R.Cx.defs(x), D.Ents.eval(R.Cx.defs(x), D.Ix.list(es, m), D.Rho.of(ys)), R.Cx.frames(x)), R.Cx.at(x, R.Cx.start(x)),
          (%d : L.StepIs(D.Tpl.pos.of(_, D.Fit.terms{}, b, Dr.Tab{es, m, n}, R.Cx.defs(x), env, R.Cx.frames(x)), R.Cx.at(x, R.Cx.start(x))); a)),
        (%d : R.Held(x, R.Cx.start(x), 4n, D.Tpl.words.of(_, w, b, Dr.Tab{es, m, n}, R.Cx.defs(x), R.Cx.frames(x))); g))

def T.start.ok(t, x, p, env, fs, h, cx, hc, s, e):
  start.tpl(t, x, env, fs, cx, s, p, h, hc, e)
