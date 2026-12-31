# Calls: states that call
# =======================
#
# Where K is when a state calls a function (Dr.Run.app) or a def (Dr.Run.args), and how to
# show that such a state is right.

import Base
import ../../shared.bend as Cfg
import ../../Code/impl.bend as Cd
import ../../Naive/spec.bend as Sp
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./code_kit.bend as Ki
import ./code_st.bend as St
import ./call_words.bend as Wo

# Places
# ------

def one.of(m: Maybe<&2, List<&2, Cd.Frame>>, k: Maybe<&2, Cd.Val>, -F: Cd.Val -> List<&2, Cd.Frame> -> Cd.Step, +s: Cd.Step, -G: Type,
  h: {D.Frames.then(m, gs => D.Step.map(k, v => F(v, gs))) == Some{s} : Maybe<&2, Cd.Step>},
  f: @+v: Cd.Val -> @+gs: List<&2, Cd.Frame> -> @+a: {m == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>} -> @+b: R.Is(k, v) -> @+e: {s == F(v, gs) : Cd.Step} -> G) -> G:
  match m k:
    case Some{+gs} Some{+v}:
      f(v, gs, {==}, {==}, Equal.sym(Cd.Step, F(v, gs), s, Ki.some.inj(Cd.Step, F(v, gs), s, h)))
    case Some{_} None{}:
      Ki.none.some(Cd.Step, G, s, h)
    case None{} _:
      Ki.none.some(Cd.Step, G, s, h)

def two.of(m: Maybe<&2, List<&2, Cd.Frame>>, k: Maybe<&2, Cd.Val>, l: Maybe<&2, Cd.Val>, -F: Cd.Val -> Cd.Val -> List<&2, Cd.Frame> -> Cd.Step, +s: Cd.Step, -G: Type,
  h: {D.Frames.then(m, gs => D.Step.map2(k, l, u => v => F(u, v, gs))) == Some{s} : Maybe<&2, Cd.Step>},
  f: @+u: Cd.Val -> @+v: Cd.Val -> @+gs: List<&2, Cd.Frame> -> @+a: {m == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>} -> @+b: R.Is(k, u) -> @+c: R.Is(l, v) -> @+e: {s == F(u, v, gs) : Cd.Step} -> G) -> G:
  match m k l:
    case Some{+gs} Some{+u} Some{+v}:
      f(u, v, gs, {==}, {==}, {==}, Equal.sym(Cd.Step, F(u, v, gs), s, Ki.some.inj(Cd.Step, F(u, v, gs), s, h)))
    case Some{_} Some{_} None{}:
      Ki.none.some(Cd.Step, G, s, h)
    case Some{_} None{} _:
      Ki.none.some(Cd.Step, G, s, h)
    case None{} _ _:
      Ki.none.some(Cd.Step, G, s, h)

# what K held for a state that hands on w words, when the frames are gs
def room.at(-x: R.Cx, -n: Nat, -c: Nat, -w: Nat, -m: Maybe<&2, List<&2, Cd.Frame>>, +gs: List<&2, Cd.Frame>, a: {m == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>},
  h: Sigma<&2, &2, List<&2, Cd.Frame>, hs => R.P2({m == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>}, R.Held(x, n, c, Nat.add(w, Sp.Frames.words(hs))))>) -> R.Held(x, n, c, Nat.add(w, Sp.Frames.words(gs))):
  (+hs, p) = h
  (e, q) = p
  (%Ki.some.one(List<&2, Cd.Frame>, m, hs, gs, e, a) : R.Held(x, n, c, Nat.add(w, Sp.Frames.words(_))); q)

# the same of a state that calls a function
# the frames of a call get no list, and K had them
def Hads(-x: R.Cx, -p: Cd.Step, -gs: List<&2, Cd.Frame>) -> Data:
  R.P2(R.Plain(gs), R.Had(x, p, gs))

def Room.app(-x: R.Cx, +n: Nat, -w: Nat, -m: Maybe<&2, List<&2, Cd.Frame>>) -> Data:
  Sigma<&2, &2, List<&2, Cd.Frame>, hs => R.P3({m == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>}, R.Held(x, n, 0n, Nat.add(w, Sp.Frames.words(hs))), R.P2(R.Plain(hs), R.Had(x, R.Cx.at(x, n), hs)))>

def room.held(-x: R.Cx, +n: Nat, -w: Nat, -m: Maybe<&2, List<&2, Cd.Frame>>, h: Room.app(x, n, w, m)) -> Sigma<&2, &2, List<&2, Cd.Frame>, hs => R.P2({m == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>}, R.Held(x, n, 0n, Nat.add(w, Sp.Frames.words(hs))))>:
  (hs, (e, (q, _))) = h
  (hs, (e, q))

def room.had(-x: R.Cx, +n: Nat, -w: Nat, -m: Maybe<&2, List<&2, Cd.Frame>>, +gs: List<&2, Cd.Frame>, a: {m == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>}, h: Room.app(x, n, w, m)) -> Hads(x, R.Cx.at(x, n), gs):
  (+hs, (e, (_, q))) = h
  (%Ki.some.one(List<&2, Cd.Frame>, m, hs, gs, e, a) : Hads(x, R.Cx.at(x, n), _); q)

def Room.args(-x: R.Cx, +n: Nat, -w: Nat, -m: Maybe<&2, List<&2, Cd.Frame>>) -> Data:
  Sigma<&2, &2, List<&2, Cd.Frame>, hs => R.P3({m == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>}, R.Held(x, n, 2n, Nat.add(w, Sp.Frames.words(hs))), R.Plain(hs))>

def args.held(-x: R.Cx, +n: Nat, -w: Nat, -m: Maybe<&2, List<&2, Cd.Frame>>, h: Room.args(x, n, w, m)) -> Sigma<&2, &2, List<&2, Cd.Frame>, hs => R.P2({m == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>}, R.Held(x, n, 2n, Nat.add(w, Sp.Frames.words(hs))))>:
  (hs, (e, (q, _))) = h
  (hs, (e, q))

def args.gets(-x: R.Cx, +n: Nat, -w: Nat, -m: Maybe<&2, List<&2, Cd.Frame>>, +gs: List<&2, Cd.Frame>, a: {m == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>}, h: Room.args(x, n, w, m)) -> R.Plain(gs):
  (+hs, (e, (_, q))) = h
  (%Ki.some.one(List<&2, Cd.Frame>, m, hs, gs, e, a) : R.Plain(_); q)

# K calls the def k with the list xs of arguments
def args.use(+k: List<&2, Word(8n)>, +p: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, -env: Fl.Val, +r: D.Rho(), +n: Nat, -G: Type, h: R.StOk(Dr.St{Dr.Run.args{k, p}, fs, t, o}, x, env, r, n),
  f: @+xs: Cd.Val -> @+gs: List<&2, Cd.Frame> -> @+a: St.Below(fs, x, r, gs) -> @+b: R.Is(D.Sym.den(R.Cx.defs(x), r, p), xs) -> @+k0: {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), xs, gs) : Cd.Step} ->
    @+m: R.Held(x, n, 2n, R.Hands(xs, gs)) -> G) -> G:
  St.ok.use(Dr.Run.args{k, p}, fs, t, o, x, env, r, n, G, h,
    _ => at => _ => m => _ => _ => one.of(D.Frs.den(R.Cx.defs(x), r, fs, R.Cx.frames(x)), D.Sym.den(R.Cx.defs(x), r, p), v => gs => Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), v, gs), R.Cx.at(x, n), G, at,
      xs => gs => a => b => k0 => f(xs, gs, a, b, k0,
        (%b : R.Held(x, n, 2n, Nat.add(R.Maybe.words(_), Sp.Frames.words(gs))); room.at(x, n, 2n, R.Maybe.words(D.Sym.den(R.Cx.defs(x), r, p)), D.Frs.den(R.Cx.defs(x), r, fs, R.Cx.frames(x)), gs, a, args.held(x, n, R.Maybe.words(D.Sym.den(R.Cx.defs(x), r, p)), D.Frs.den(R.Cx.defs(x), r, fs, R.Cx.frames(x)), m))))))

# no list goes to its frames
def args.plain(+k: List<&2, Word(8n)>, +p: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, -env: Fl.Val, +r: D.Rho(), +n: Nat, h: R.StOk(Dr.St{Dr.Run.args{k, p}, fs, t, o}, x, env, r, n), +gs: List<&2, Cd.Frame>, a: St.Below(fs, x, r, gs)) -> R.Plain(gs):
  St.ok.use(Dr.Run.args{k, p}, fs, t, o, x, env, r, n, R.Plain(gs), h, _ => _ => _ => m => _ => _ => args.gets(x, n, R.Maybe.words(D.Sym.den(R.Cx.defs(x), r, p)), D.Frs.den(R.Cx.defs(x), r, fs, R.Cx.frames(x)), gs, a, m))

# K calls the function u with v
def app.use(+d: Bool, +g: Dr.Sym, +y: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, -env: Fl.Val, +r: D.Rho(), +n: Nat, -G: Type, h: R.StOk(Dr.St{Dr.Run.app{d, g, y}, fs, t, o}, x, env, r, n),
  f: @+u: Cd.Val -> @+v: Cd.Val -> @+gs: List<&2, Cd.Frame> -> @+a: St.Below(fs, x, r, gs) -> @+b: R.Is(D.Sym.den(R.Cx.defs(x), r, g), u) -> @+c: R.Is(D.Sym.den(R.Cx.defs(x), r, y), v) ->
    @+k0: {R.Cx.at(x, n) == Cd.Step.app(R.Cx.defs(x), d, u, v, gs) : Cd.Step} -> @+m: R.Held(x, n, 0n, Nat.add(Nat.add(Wo.one(u), Wo.one(v)), Sp.Frames.words(gs))) -> @+hd: Hads(x, Cd.Step.app(R.Cx.defs(x), d, u, v, gs), gs) -> G) -> G:
  St.ok.use(Dr.Run.app{d, g, y}, fs, t, o, x, env, r, n, G, h,
    _ => at => _ => m => _ => _ => two.of(D.Frs.den(R.Cx.defs(x), r, fs, R.Cx.frames(x)), D.Sym.den(R.Cx.defs(x), r, g), D.Sym.den(R.Cx.defs(x), r, y), u => v => gs => Cd.Step.app(R.Cx.defs(x), d, u, v, gs), R.Cx.at(x, n), G, at,
      u => v => gs => a => b => c => k0 => f(u, v, gs, a, b, c, k0,
        (%b : R.Held(x, n, 0n, Nat.add(Nat.add(R.Maybe.words(_), Wo.one(v)), Sp.Frames.words(gs)));
          (%c : R.Held(x, n, 0n, Nat.add(Nat.add(R.Maybe.words(D.Sym.den(R.Cx.defs(x), r, g)), R.Maybe.words(_)), Sp.Frames.words(gs)));
            room.at(x, n, 0n, Nat.add(R.Maybe.words(D.Sym.den(R.Cx.defs(x), r, g)), R.Maybe.words(D.Sym.den(R.Cx.defs(x), r, y))), D.Frs.den(R.Cx.defs(x), r, fs, R.Cx.frames(x)), gs, a, room.held(x, n, Nat.add(R.Maybe.words(D.Sym.den(R.Cx.defs(x), r, g)), R.Maybe.words(D.Sym.den(R.Cx.defs(x), r, y))), D.Frs.den(R.Cx.defs(x), r, fs, R.Cx.frames(x)), m))
            : R.Held(x, n, 0n, Nat.add(Nat.add(R.Maybe.words(D.Sym.den(R.Cx.defs(x), r, g)), Wo.one(v)), Sp.Frames.words(gs))))),
        (%k0 : Hads(x, _, gs); room.had(x, n, Nat.add(R.Maybe.words(D.Sym.den(R.Cx.defs(x), r, g)), R.Maybe.words(D.Sym.den(R.Cx.defs(x), r, y))), D.Frs.den(R.Cx.defs(x), r, fs, R.Cx.frames(x)), gs, a, m)))))

# States that are right
# ---------------------

def st.args(+k: List<&2, Word(8n)>, +p: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, tb: R.TabOk(t, x, env, r), +gs: List<&2, Cd.Frame>, +a: St.Below(fs, x, r, gs),
  +xs: Cd.Val, +b: R.Is(D.Sym.den(R.Cx.defs(x), r, p), xs), k0: {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), xs, gs) : Cd.Step}, w: R.Went(Dr.Mode.goes(o), x, n), m: R.Held(x, n, 2n, R.Hands(xs, gs)), tp: R.Plain(gs),
  tk: R.Tasks(St.tasks(o), r), pl: {Dr.Mode.has_plain(o) == R.Cx.plain(x) : Bool}) -> R.StOk(Dr.St{Dr.Run.args{k, p}, fs, t, o}, x, env, r, n):
  St.ok.out(Dr.Run.args{k, p}, fs, t, o, x, env, r, n, (tb, ((%Equal.sym(Maybe<&2, List<&2, Cd.Frame>>, D.Frs.den(R.Cx.defs(x), r, fs, R.Cx.frames(x)), Some{gs}, a) :
      {D.Frames.then(_, hs => D.Step.map(D.Sym.den(R.Cx.defs(x), r, p), z => Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), z, hs))) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>};
    (%Equal.sym(Maybe<&2, Cd.Val>, D.Sym.den(R.Cx.defs(x), r, p), Some{xs}, b) : {D.Step.map(_, z => Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), z, gs)) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>};
      Equal.cong(Cd.Step, Maybe<&2, Cd.Step>, s => Some{s}, Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), xs, gs), R.Cx.at(x, n), Equal.sym(Cd.Step, R.Cx.at(x, n), Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), xs, gs), k0))
      : {D.Step.map(D.Sym.den(R.Cx.defs(x), r, p), z => Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), z, gs)) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>})),
    (w, ((gs, (a, ((%Equal.sym(Maybe<&2, Cd.Val>, D.Sym.den(R.Cx.defs(x), r, p), Some{xs}, b) : R.Held(x, n, 2n, Nat.add(R.Maybe.words(_), Sp.Frames.words(gs))); m), tp))), (tk, pl))))))

def st.app(+d: Bool, +g: Dr.Sym, +y: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, tb: R.TabOk(t, x, env, r), +gs: List<&2, Cd.Frame>, +a: St.Below(fs, x, r, gs),
  +u: Cd.Val, +b: R.Is(D.Sym.den(R.Cx.defs(x), r, g), u), +v: Cd.Val, +c: R.Is(D.Sym.den(R.Cx.defs(x), r, y), v), +k0: {R.Cx.at(x, n) == Cd.Step.app(R.Cx.defs(x), d, u, v, gs) : Cd.Step}, w: R.Went(Dr.Mode.goes(o), x, n),
  m: R.Held(x, n, 0n, Nat.add(Nat.add(Wo.one(u), Wo.one(v)), Sp.Frames.words(gs))), hd: Hads(x, Cd.Step.app(R.Cx.defs(x), d, u, v, gs), gs), tk: R.Tasks(St.tasks(o), r), pl: {Dr.Mode.has_plain(o) == R.Cx.plain(x) : Bool}) -> R.StOk(Dr.St{Dr.Run.app{d, g, y}, fs, t, o}, x, env, r, n):
  St.ok.out(Dr.Run.app{d, g, y}, fs, t, o, x, env, r, n, (tb, ((%Equal.sym(Maybe<&2, List<&2, Cd.Frame>>, D.Frs.den(R.Cx.defs(x), r, fs, R.Cx.frames(x)), Some{gs}, a) :
      {D.Frames.then(_, hs => D.Step.map2(D.Sym.den(R.Cx.defs(x), r, g), D.Sym.den(R.Cx.defs(x), r, y), i => j => Cd.Step.app(R.Cx.defs(x), d, i, j, hs))) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>};
    (%Equal.sym(Maybe<&2, Cd.Val>, D.Sym.den(R.Cx.defs(x), r, g), Some{u}, b) : {D.Step.map2(_, D.Sym.den(R.Cx.defs(x), r, y), i => j => Cd.Step.app(R.Cx.defs(x), d, i, j, gs)) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>};
      (%Equal.sym(Maybe<&2, Cd.Val>, D.Sym.den(R.Cx.defs(x), r, y), Some{v}, c) : {D.Step.map2(Some{u}, _, i => j => Cd.Step.app(R.Cx.defs(x), d, i, j, gs)) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>};
        Equal.cong(Cd.Step, Maybe<&2, Cd.Step>, s => Some{s}, Cd.Step.app(R.Cx.defs(x), d, u, v, gs), R.Cx.at(x, n), Equal.sym(Cd.Step, R.Cx.at(x, n), Cd.Step.app(R.Cx.defs(x), d, u, v, gs), k0))
        : {D.Step.map2(Some{u}, D.Sym.den(R.Cx.defs(x), r, y), i => j => Cd.Step.app(R.Cx.defs(x), d, i, j, gs)) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>})
      : {D.Step.map2(D.Sym.den(R.Cx.defs(x), r, g), D.Sym.den(R.Cx.defs(x), r, y), i => j => Cd.Step.app(R.Cx.defs(x), d, i, j, gs)) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>})),
    (w, ((gs, (a, ((%Equal.sym(Maybe<&2, Cd.Val>, D.Sym.den(R.Cx.defs(x), r, g), Some{u}, b) : R.Held(x, n, 0n, Nat.add(Nat.add(R.Maybe.words(_), R.Maybe.words(D.Sym.den(R.Cx.defs(x), r, y))), Sp.Frames.words(gs)));
        (%Equal.sym(Maybe<&2, Cd.Val>, D.Sym.den(R.Cx.defs(x), r, y), Some{v}, c) : R.Held(x, n, 0n, Nat.add(Nat.add(Wo.one(u), R.Maybe.words(_)), Sp.Frames.words(gs))); m
          : R.Held(x, n, 0n, Nat.add(Nat.add(Wo.one(u), R.Maybe.words(D.Sym.den(R.Cx.defs(x), r, y))), Sp.Frames.words(gs))))),
        (%Equal.sym(Cd.Step, R.Cx.at(x, n), Cd.Step.app(R.Cx.defs(x), d, u, v, gs), k0) : Hads(x, _, gs); hd)))), (tk, pl))))))

# At the code of a function
# -------------------------

# the state goes on with the code c of a function, whose environment is e
def enter.ok(~limits: Cfg.Limits, -u: Dr.Run, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, tb: R.TabOk(t, x, env, r), +gs: List<&2, Cd.Frame>, +a: St.Below(fs, x, r, gs),
  +es: Cd.Val, +b: R.Is(D.Syms.den(R.Cx.defs(x), r, e), es), k0: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{c, es, gs}} : Cd.Step}, w: R.Went(Dr.Mode.goes(o), x, n), m: R.Held(x, n, 4n, R.Gives(es, gs)),
  tk: R.Tasks(St.tasks(o), r), pl: {Dr.Mode.has_plain(o) == R.Cx.plain(x) : Bool}) -> R.StOk(Dr.St.enter(~limits, Dr.St{u, fs, t, o}, c, e), x, env, r, n):
  match o:
    case Dr.Mode{+l, +sh, +no, +sl, +p, +go, +ev}:
      St.st.code(c, e, fs, t, Dr.Mode{l, Bool.or(sh, Bool.not(Dr.Code.is_small(~limits, c))), no, sl, p, go, Some{e}}, x, env, r, n, tb, gs, a, es, b, k0, w, (es, (gs, (b, (a, m)))), tk, pl)

# the call of the state stays
def stay.ok(s: Dr.St, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -n: Nat, h: R.StOk(s, x, env, r, n)) -> R.StOk(Dr.St.stay(s), x, env, r, n):
  match s:
    case Dr.St{_, _, _, Dr.Mode{_, _, _, _, _, _, _}}:
      h
