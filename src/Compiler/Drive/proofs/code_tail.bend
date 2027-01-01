# Drive, codes: how a block ends
# ==============================
#
# The frames that a block pushes, the values that it hands on, and where it jumps to.

import Base
import ../../shared.bend as Cfg
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./tab_fuel.bend as Fu
import ./act_spec.bend as A
import ./code_kit.bend as Ki
import ./code_run.bend as Ru
import ./code_sym.bend as Sy
import ./code_st.bend as St
import ./code_act.bend as Ac
# the laws of other packages that the proofs use are filled in these files
import ./tab_push.bend as Tp
import ./waits.bend as Wa

# Values at atoms
# ---------------

# the values xs of K are at the atoms as, one by one
def Each(as: List<&2, Fl.Atom>, -E: D.Env, -env: Fl.Val, xs: Cd.Val) -> Data:
  match as xs:
    case Nil{} Cd.Val.nil{}:
      Unit
    case Con{a, rest} Cd.Val.con{v, ys}:
      R.P2(R.Atom.is(E, env, a, v), Each(rest, E, env, ys))
    case _ _:
      Empty

def is_nil(v: Cd.Val) -> Bool:
  match v:
    case Cd.Val.nil{}:
      True{}
    case _:
      False{}

# what the lists of atoms and of their values give together
def vals.use(m: Maybe<&2, Fl.Val>, k: Maybe<&2, Fl.Val>, -G: Fl.Val -> Type, -vs: Fl.Val, h: {Fl.Atom.vals.con(m, k) == Some{vs} : Maybe<&2, Fl.Val>},
  f: @+u: Fl.Val -> @+us: Fl.Val -> @+a: {m == Some{u} : Maybe<&2, Fl.Val>} -> @+b: {k == Some{us} : Maybe<&2, Fl.Val>} -> G(Fl.Val.con{u, us})) -> G(vs):
  match m k:
    case Some{+u} Some{+us}:
      (%Ki.some.inj(Fl.Val, Fl.Val.con{u, us}, vs, h) : G(_); f(u, us, {==}, {==}))
    case Some{_} None{}:
      Ki.none.some(Fl.Val, G(vs), vs, h)
    case None{} _:
      Ki.none.some(Fl.Val, G(vs), vs, h)

def each.of(as: List<&2, Fl.Atom>, +E: D.Env, +env: Fl.Val, +vs: Fl.Val, +xs: Cd.Val, h: {Fl.Atom.vals(env, as) == Some{vs} : Maybe<&2, Fl.Val>}, g: R.Is(D.Val.den(E, vs), xs)) -> Each(as, E, env, xs):
  match as:
    case Nil{}:
      Sy.is.use(Cd.Val.nil{}, z => Each(Nil{}, E, env, z), xs, (%Equal.sym(Fl.Val, Fl.Val.nil{}, vs, Ki.some.inj(Fl.Val, Fl.Val.nil{}, vs, h)) : R.Is(D.Val.den(E, _), xs); g : R.Is(D.Val.den(E, Fl.Val.nil{}), xs)), Unit{})
    case Con{+a, +rest}:
      vals.use(Fl.Atom.val(env, a), Fl.Atom.vals(env, rest), w => @g: R.Is(D.Val.den(E, w), xs) -> Each(Con{a, rest}, E, env, xs), vs, h,
        u => us => p => q => g => Sy.con.use(D.Val.den(E, u), D.Val.den(E, us), z => Each(Con{a, rest}, E, env, z), xs, g,
          y => ys => d1 => d2 => ((%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{u}, p) : R.Is(D.Vals.den(_, E), y); d1), each.of(rest, E, env, us, ys, q, d2))))(g)

# the values at the atoms, when Drive finds them
def each.got(+as: List<&2, Fl.Atom>, +E: D.Env, +env: Fl.Val, +xs: Cd.Val, h: Sigma<&2, &2, Fl.Val, vs => R.Atoms.are(E, env, as, vs, xs)>) -> Each(as, E, env, xs):
  Ki.sig.use(Fl.Val, vs => R.Atoms.are(E, env, as, vs, xs), Each(as, E, env, xs), h,
    vs => p => Ki.p2.use({Fl.Atom.vals(env, as) == Some{vs} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(E, vs), xs), Each(as, E, env, xs), p, a => b => each.of(as, E, env, vs, xs, a, b)))

# Frames
# ------

def cons.use(m: Maybe<&2, Cd.Val>, k: Maybe<&2, List<&2, Cd.Frame>>, -f: Cd.Code, -G: List<&2, Cd.Frame> -> Type, -hs: List<&2, Cd.Frame>, h: {D.Frame.cons(f, m, k) == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>},
  q: @+ws: Cd.Val -> @+gs: List<&2, Cd.Frame> -> @+a: R.Is(m, ws) -> @+b: {k == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>} -> G(Con{Cd.Frame{f, ws}, gs})) -> G(hs):
  match m k:
    case Some{+ws} Some{+gs}:
      (%Ki.some.inj(List<&2, Cd.Frame>, Con{Cd.Frame{f, ws}, gs}, hs, h) : G(_); q(ws, gs, {==}, {==}))
    case Some{_} None{}:
      Ki.none.some(List<&2, Cd.Frame>, G(hs), hs, h)
    case None{} _:
      Ki.none.some(List<&2, Cd.Frame>, G(hs), hs, h)

def cons.mk(-m: Maybe<&2, Cd.Val>, -k: Maybe<&2, List<&2, Cd.Frame>>, -f: Cd.Code, -ws: Cd.Val, -gs: List<&2, Cd.Frame>, a: R.Is(m, ws), b: {k == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>}) ->
  {D.Frame.cons(f, m, k) == Some{Con{Cd.Frame{f, ws}, gs}} : Maybe<&2, List<&2, Cd.Frame>>}:
  %Equal.sym(Maybe<&2, Cd.Val>, m, Some{ws}, a) : {D.Frame.cons(f, _, k) == Some{Con{Cd.Frame{f, ws}, gs}} : Maybe<&2, List<&2, Cd.Frame>>}
  %Equal.sym(Maybe<&2, List<&2, Cd.Frame>>, k, Some{gs}, b) : {D.Frame.cons(f, Some{ws}, _) == Some{Con{Cd.Frame{f, ws}, gs}} : Maybe<&2, List<&2, Cd.Frame>>}
  {==}

# the frames fs are the first n ones on the others
def Parted(-fs: List<&2, Dr.Fr>, -n: Nat, -kd: List<&2, Cd.Def>, -r: D.Rho(), -kf: List<&2, Cd.Frame>, -hs: List<&2, Cd.Frame>) -> Data:
  Sigma<&2, &2, List<&2, Cd.Frame>, gs => R.P2({D.Frs.den(kd, r, List.drop(&2, Dr.Fr, fs, n), kf) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>},
    {D.Frs.den(kd, r, List.take(&2, Dr.Fr, fs, n), gs) == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>})>

def frs.part(fs: List<&2, Dr.Fr>, n: Nat, +kd: List<&2, Cd.Def>, +r: D.Rho(), +kf: List<&2, Cd.Frame>, +hs: List<&2, Cd.Frame>, h: {D.Frs.den(kd, r, fs, kf) == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>}) ->
  Parted(fs, n, kd, r, kf, hs):
  match fs n:
    case Nil{} _:
      (kf, ({==}, h))
    case Con{+f, +rest} 0n:
      (hs, (h, {==}))
    case Con{Dr.Fr{+f, +vs, +mk}, +rest} 1n+(+p):
      cons.use(D.Syms.den(kd, r, vs), D.Frs.den(kd, r, rest, kf), f, z => Parted(Con{Dr.Fr{f, vs, mk}, rest}, 1n+p, kd, r, kf, z), hs, h,
        ws => gs => a => b => Ki.sig.use(List<&2, Cd.Frame>, g => R.P2({D.Frs.den(kd, r, List.drop(&2, Dr.Fr, rest, p), kf) == Some{g} : Maybe<&2, List<&2, Cd.Frame>>},
          {D.Frs.den(kd, r, List.take(&2, Dr.Fr, rest, p), g) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>}), Parted(Con{Dr.Fr{f, vs, mk}, rest}, 1n+p, kd, r, kf, Con{Cd.Frame{f, ws}, gs}),
          frs.part(rest, p, kd, r, kf, gs, b),
          g => q => Ki.p2.use({D.Frs.den(kd, r, List.drop(&2, Dr.Fr, rest, p), kf) == Some{g} : Maybe<&2, List<&2, Cd.Frame>>}, {D.Frs.den(kd, r, List.take(&2, Dr.Fr, rest, p), g) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>},
            Parted(Con{Dr.Fr{f, vs, mk}, rest}, 1n+p, kd, r, kf, Con{Cd.Frame{f, ws}, gs}), q,
            c => d => (g, (c, cons.mk(D.Syms.den(kd, r, vs), D.Frs.den(kd, r, List.take(&2, Dr.Fr, rest, p), g), f, ws, gs, a, d))))))

# Ends
# ----

# the same for the pushes p
def First.of(p: Dr.Pushes, e: Dr.End, -gs: List<&2, Cd.Frame>) -> Data:
  match p:
    case Dr.Pushes.ok{ps}:
      R.First.plain(ps, e, gs)
    case _:
      Unit

def first.any(p: Dr.Pushes, +e: Dr.End, -gs: List<&2, Cd.Frame>, h: R.End.plain(e, gs)) -> First.of(p, e, gs):
  match p:
    case Dr.Pushes.ok{Nil{}}:
      Unit{}
    case Dr.Pushes.ok{Con{_, _}}:
      h
    case Dr.Pushes.miss{_}:
      Unit{}
    case Dr.Pushes.no{}:
      Unit{}

def first.of(~limits: Cfg.Limits, n: Nat, fs: List<&2, Dr.Fr>, +t: Dr.Tab, +sl: Bool, +e: Dr.End, -gs: List<&2, Cd.Frame>, h: Wa.Need(fs, e, gs)) -> First.of(Dr.Frs.pushes(~limits, n, t, sl, fs), e, gs):
  match n fs:
    case 0n Nil{}:
      Unit{}
    case 1n+_ Nil{}:
      Unit{}
    case 0n Con{+f, +rest}:
      first.any(Dr.Frs.pushes(~limits, 0n, t, sl, Con{f, rest}), e, gs, h)
    case 1n+(+m) Con{+f, +rest}:
      first.any(Dr.Frs.pushes(~limits, 1n+m, t, sl, Con{f, rest}), e, gs, h)

def end.if(p: Dr.Pushes, go: Bool, +s: Dr.St, +e: Dr.End, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, h: R.StOk(s, x, env, r, n), +gs: List<&2, Cd.Frame>, k: T.Pushes.make(p, x, env, r, R.Cx.frames(x), gs), f: First.of(p, e, gs),
  en: @q: {go == True{} : Bool} -> R.End.is(e, x, env, gs)) -> R.Act.is(Dr.St.end(p, go, s, e), x, env):
  match p go:
    case Dr.Pushes.ok{_} True{}:
      (k1, k2) = k
      (gs, (k1, (k2, (f, en({==})))))
    case Dr.Pushes.ok{_} False{}:
      Unit{}
    case Dr.Pushes.miss{+i} True{}:
      Ac.task.act(s, x, env, r, n, h, i, k)
    case Dr.Pushes.miss{+i} False{}:
      Ac.task.act(s, x, env, r, n, h, i, k)
    case Dr.Pushes.no{} True{}:
      Unit{}
    case Dr.Pushes.no{} False{}:
      Unit{}

# Drive's fuel (Dr.Abs.fuel) is large, and Bend compares it one by one when it unfolds a
# def that has it: so push.ok speaks of what Dr.St.push is, for any fuel, and each place
# that ends a block has one def that compares the two.

# end the state s with e, when the frames fs wait: this is Dr.St.push with the fuel fu
def push.ok(~limits: Cfg.Limits, +fu: Nat, +u: Dr.Run, +fs0: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +go: Bool, +fs: List<&2, Dr.Fr>, +e: Dr.End, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{u, fs0, t, o}, x, env, r, n),
  +gs: List<&2, Cd.Frame>, a: St.Below(fs, x, r, gs), tp: Wa.Need(fs, e, gs), en: @q: {go == True{} : Bool} -> R.End.is(e, x, env, gs)) ->
  R.Act.is(Dr.St.end(Dr.Frs.pushes(~limits, fu, t, Dr.St.is_slow(Dr.St{u, fs0, t, o}), fs), go, Dr.St{u, fs0, t, o}, e), x, env):
  end.if(Dr.Frs.pushes(~limits, fu, t, Dr.St.is_slow(Dr.St{u, fs0, t, o}), fs), go, Dr.St{u, fs0, t, o}, e, x, env, r, n, h, gs,
    T.pushes.ok(~limits, t, x, env, r, St.tab.of(u, fs0, t, o, x, env, r, n, h), fu, Dr.St.is_slow(Dr.St{u, fs0, t, o}), fs, R.Cx.frames(x), gs, a), first.of(~limits, fu, fs, t, Dr.St.is_slow(Dr.St{u, fs0, t, o}), e, gs, tp), en)

def tail.got(~limits: Cfg.Limits, g: Dr.Got, +u: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +go: Bool, +f: Dr.Fin, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{u, fs, t, o}, x, env, r, n),
  +gs: List<&2, Cd.Frame>, +a: St.Below(fs, x, r, gs), +xs: Cd.Val, k: T.Got.is(g, x, env, r, xs), +tp: Wa.Fin.plain(f, gs),
  en: @+as: List<&2, Fl.Atom> -> @+i: Each(as, R.Cx.env(x), env, xs) -> @+w: R.True(Ks.Val.are_terms(xs)) -> @q: {go == True{} : Bool} -> R.End.is(Dr.Fin.end(f, as), x, env, gs)) -> R.Act.is(Dr.St.tail.got(~limits, g, Dr.St{u, fs, t, o}, go, f), x, env):
  match g:
    case Dr.Got.ok{+as}:
      Ki.p2.use(Sigma<&2, &2, Fl.Val, vs => R.Atoms.are(R.Cx.env(x), env, as, vs, xs)>, R.True(Ks.Val.are_terms(xs)), R.Act.is(Dr.St.tail.got(~limits, Dr.Got.ok{as}, Dr.St{u, fs, t, o}, go, f), x, env), k,
        i => w => (%Equal.sym(Dr.Act, Dr.St.tail.got(~limits, Dr.Got.ok{as}, Dr.St{u, fs, t, o}, go, f), Dr.St.end(Dr.Frs.pushes(~limits, Cfg.limit(~Dr.Abs.fuel(limits)), t, Dr.St.is_slow(Dr.St{u, fs, t, o}), fs), go, Dr.St{u, fs, t, o}, Dr.Fin.end(f, as)), Fu.tail.is(~limits, as, u, fs, t, o, go, f)) : R.Act.is(_, x, env);
          push.ok(~limits, Cfg.limit(~Dr.Abs.fuel(limits)), u, fs, t, o, go, fs, Dr.Fin.end(f, as), x, env, r, n, h, gs, a, Wa.need.any(fs, Dr.Fin.end(f, as), gs, Wa.fin.any(f, as, gs, tp)), en(as, each.got(as, R.Cx.env(x), env, xs, i), w))))
    case Dr.Got.miss{+i}:
      Ac.task.act(Dr.St{u, fs, t, o}, x, env, r, n, h, i, k)
    case Dr.Got.no{}:
      Unit{}

# end the state s with f of the values xs of the symbols ss
def tail.ok(~limits: Cfg.Limits, +u: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +go: Bool, +ss: List<&2, Dr.Sym>, +f: Dr.Fin, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{u, fs, t, o}, x, env, r, n),
  +gs: List<&2, Cd.Frame>, +a: St.Below(fs, x, r, gs), +xs: Cd.Val, d: R.Is(D.Syms.den(R.Cx.defs(x), r, ss), xs), +tp: Wa.Fin.plain(f, gs),
  en: @+as: List<&2, Fl.Atom> -> @+i: Each(as, R.Cx.env(x), env, xs) -> @+w: R.True(Ks.Val.are_terms(xs)) -> @q: {go == True{} : Bool} -> R.End.is(Dr.Fin.end(f, as), x, env, gs)) -> R.Act.is(Dr.St.tail(~limits, Dr.St{u, fs, t, o}, go, ss, f), x, env):
  tail.got(~limits, Dr.Tab.atoms(t, ss), u, fs, t, o, go, f, x, env, r, n, h, gs, a, xs, T.atoms.ok(t, x, env, r, St.tab.of(u, fs, t, o, x, env, r, n, h), ss, xs, d), tp, en)

# Jumps
# -----

# a jump to the place where K is, when K held w words
def enters.of(+h: Dr.Tpl, +as: List<&2, Fl.Atom>, +first: Bool, +x: R.Cx, +env: Fl.Val, +gs: List<&2, Cd.Frame>, +p: Cd.Step, +w: Nat, j: T.Jumps(h, as, first, x, env, gs, p, w), +n: Nat, +l: Ki.Lt(R.Cx.start(x), n),
  +k: {R.Cx.at(x, n) == p : Cd.Step}, +m: R.Held(x, n, 4n, w)) -> Sigma<&2, &2, Fl.Val, vs => R.P2({Fl.Atom.vals(env, as) == Some{vs} : Maybe<&2, Fl.Val>}, R.Enters(h, x, T.First.of(first, vs), gs))>:
  (+us, q) = j
  (a, q2) = q
  (b, q3) = q2
  (c, q4) = q3
  (+ys, q5) = q4
  (d, e) = q5
  (us, (a, (n, (l, (Equal.trans(Maybe<&2, Cd.Step>, D.Tpl.pos(h, R.Cx.env(x), T.First.of(first, us), gs), Some{p}, Some{R.Cx.at(x, n)}, b,
    Equal.cong(Cd.Step, Maybe<&2, Cd.Step>, s => Some{s}, p, R.Cx.at(x, n), Equal.sym(Cd.Step, R.Cx.at(x, n), p, k))),
    (Ru.held.less(x, n, 4n, w, D.Tpl.words(h, R.Cx.env(x), T.First.of(first, us), gs), m, c),
      (ys, (d, Ru.held.one(x, n, 4n, w, R.Gives(ys, gs), m, e)))))))))
