# Drive: the function that a def is on all its arguments but the last one
# ========================================================================
#
# Its block gets the last argument first, then the others, and jumps to the block of the
# def's calls. That one starts at the same place of K. The plain code has this block too.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Naive/proofs/kit.bend as K
import ../../Naive/proofs/nodes.bend as No
import ../../Native/impl.bend as Nt
import ../../Face/impl.bend as Fc
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Flat/impl.bend as Fa
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./run.bend as N
import ./run_kit.bend as Rk
import ./run_spec.bend as W
import ./code_kit.bend as Ki
import ./code_sym.bend as Sy
import ./name_fun.bend as Nf
import ./call_take.bend as Ta
import ./call_words.bend as Wo
import ./call_goes.bend as Go
import ./step_place.bend as Pl
import ./step_app.bend as Sa
import ./made_vals.bend as Mv
import ./made_arith.bend as Ma

# The values, with the argument last
# ----------------------------------
#
# vs: the u values that the block captured, which are zs in K; v: the argument, y in K.

def long.of(u: Nat, +vs: Fl.Val, +zs: Cd.Val, +E: D.Env, +d: R.Is(D.Val.den(E, vs), zs), +t: R.True(Ks.Val.are_terms(zs)), +l: {Fl.Val.length(vs) == u : Nat}) -> Nf.Long(u, zs):
  match u:
    case 0n:
      Mv.none.use(vs, zs, E, e => w => Nf.Long(0n, w), d, t, l, Unit{})
    case 1n+(+p):
      Mv.more.use(vs, zs, E, p, e => w => Nf.Long(1n+p, w), d, t, l, v => rest => y => ws => dv => dr => ty => tr => lr => long.of(p, rest, ws, E, dr, tr, lr))

def den.last(u: Nat, +vs: Fl.Val, +zs: Cd.Val, +v: Fl.Val, +y: Cd.Val, +E: D.Env, +d: R.Is(D.Val.den(E, vs), zs), +t: R.True(Ks.Val.are_terms(zs)), +l: {Fl.Val.length(vs) == u : Nat}, +dv: R.Is(D.Val.den(E, v), y)) -> R.Is(D.Val.den(E, Fl.Val.snoc(vs, v)), Cd.Val.snoc(zs, y)):
  match u:
    case 0n:
      Mv.none.use(vs, zs, E, e => w => R.Is(D.Val.den(E, Fl.Val.snoc(e, v)), Cd.Val.snoc(w, y)), d, t, l, Sy.con.mk(D.Val.den(E, v), D.Val.den(E, Fl.Val.nil{}), y, Cd.Val.nil{}, dv, {==}))
    case 1n+(+p):
      Mv.more.use(vs, zs, E, p, e => w => R.Is(D.Val.den(E, Fl.Val.snoc(e, v)), Cd.Val.snoc(w, y)), d, t, l,
        a => rest => b => ws => da => dr => ta => tr => lr => Sy.con.mk(D.Val.den(E, a), D.Val.den(E, Fl.Val.snoc(rest, v)), b, Cd.Val.snoc(ws, y), da, den.last(p, rest, ws, v, y, E, dr, tr, lr, dv)))

def terms.last(u: Nat, +zs: Cd.Val, +y: Cd.Val, lo: Nf.Long(u, zs), +t: R.True(Ks.Val.are_terms(zs)), +ty: R.True(Ks.Val.is_term(y))) -> R.True(Ks.Val.are_terms(Cd.Val.snoc(zs, y))):
  match u:
    case 0n:
      Nf.nil.long(zs, lo, w => R.True(Ks.Val.are_terms(Cd.Val.snoc(w, y))), K.and.i(Ks.Val.is_term(y), True{}, ty, {==}))
    case 1n+(+p):
      Nf.con.long(p, zs, lo, w => @+t: R.True(Ks.Val.are_terms(w)) -> R.True(Ks.Val.are_terms(Cd.Val.snoc(w, y))),
        a => b => l => t => K.and.i(Ks.Val.is_term(a), Ks.Val.are_terms(Cd.Val.snoc(b, y)), K.and.l(Ks.Val.is_term(a), Ks.Val.are_terms(b), t), terms.last(p, b, y, l, K.and.r(Ks.Val.is_term(a), Ks.Val.are_terms(b), t), ty)))(t)

# one value for each flag
def same.last(ds: List<&2, Bool>, u: Nat, +zs: Cd.Val, +y: Cd.Val, lo: Nf.Long(u, zs), +l: {List.length(&2, Bool, ds) == 1n+u : Nat}) -> Ta.Same(ds, Cd.Val.snoc(zs, y)):
  match ds u:
    case Nil{} +u:
      Mv.zero.no(Ta.Same(ds, Cd.Val.snoc(zs, y)), u, l)
    case Con{+e, Nil{}} 0n:
      Nf.nil.long(zs, lo, w => Ta.Same([e], Cd.Val.snoc(w, y)), Unit{})
    case Con{+e, Con{+f, +r}} 0n:
      Mv.succ.no(Ta.Same(ds, Cd.Val.snoc(zs, y)), List.length(&2, Bool, r), Equal.cong(Nat, Nat, m => Mv.pred(m), 2n+List.length(&2, Bool, r), 1n, l))
    case Con{+e, +r} 1n+(+p):
      Nf.con.long(p, zs, lo, w => Ta.Same(ds, Cd.Val.snoc(w, y)), a => b => k => same.last(r, p, b, y, k, Equal.cong(Nat, Nat, m => Mv.pred(m), 1n+List.length(&2, Bool, r), 2n+p, l)))

# the list of all arguments. d: the flag of the last one
def zip.last(ds: List<&2, Bool>, u: Nat, +zs: Cd.Val, +y: Cd.Val, +d: Bool, lo: Nf.Long(u, zs), +g: {List.get(&2, Bool, ds, u) == Some{d} : Maybe<&2, Bool>}) -> {Cd.Val.append(Ta.zip(ds, zs), No.ar(d, y, Cd.Val.nil{})) == Ta.zip(ds, Cd.Val.snoc(zs, y)) : Cd.Val}:
  match ds u:
    case Nil{} +u:
      Ki.none.some(Bool, {Cd.Val.append(Ta.zip(ds, zs), No.ar(d, y, Cd.Val.nil{})) == Ta.zip(ds, Cd.Val.snoc(zs, y)) : Cd.Val}, d, g)
    case Con{+e, +r} 0n:
      Nf.nil.long(zs, lo, w => {Cd.Val.append(Ta.zip(ds, w), No.ar(d, y, Cd.Val.nil{})) == Ta.zip(ds, Cd.Val.snoc(w, y)) : Cd.Val},
        (%Ki.some.inj(Bool, e, d, g) : {No.ar(_, y, Cd.Val.nil{}) == No.ar(e, y, Ta.zip(r, Cd.Val.nil{})) : Cd.Val}; Equal.cong(Cd.Val, Cd.Val, z => No.ar(e, y, z), Cd.Val.nil{}, Ta.zip(r, Cd.Val.nil{}), Equal.sym(Cd.Val, Ta.zip(r, Cd.Val.nil{}), Cd.Val.nil{}, {\{Nil: {==}; \{Con: _ => _ => {==}; \{}}} : @ds2: List<&2, Bool> -> {Ta.zip(ds2, Cd.Val.nil{}) == Cd.Val.nil{} : Cd.Val}}(r)))))
    case Con{+e, +r} 1n+(+p):
      Nf.con.long(p, zs, lo, w => {Cd.Val.append(Ta.zip(ds, w), No.ar(d, y, Cd.Val.nil{})) == Ta.zip(ds, Cd.Val.snoc(w, y)) : Cd.Val},
        a => b => l => Equal.cong(Cd.Val, Cd.Val, z => No.ar(e, a, z), Cd.Val.append(Ta.zip(r, b), No.ar(d, y, Cd.Val.nil{})), Ta.zip(r, Cd.Val.snoc(b, y)), zip.last(r, p, b, y, d, l, g)))

# The atoms of the jump
# ---------------------

# the values of e from the level i on
def skip(i: Nat, e: Fl.Val) -> Fl.Val:
  match i e:
    case 0n e0:
      e0
    case 1n+p Fl.Val.con{_, b}:
      skip(p, b)
    case _ _:
      Fl.Val.nil{}

def is_con(e: Fl.Val) -> Bool:
  match e:
    case Fl.Val.con{_, _}:
      True{}
    case _:
      False{}

def skip.at(i: Nat, e: Fl.Val, -v: Fl.Val, -q: Fl.Val, +h: {skip(i, e) == Fl.Val.con{v, q} : Fl.Val}) -> R.P2({Fl.Val.at(e, i) == Some{v} : Maybe<&2, Fl.Val>}, {skip(1n+i, e) == q : Fl.Val}):
  match i:
    case 0n:
      ((%Equal.sym(Fl.Val, e, Fl.Val.con{v, q}, h) : {Fl.Val.at(_, 0n) == Some{v} : Maybe<&2, Fl.Val>}; {==}), (%Equal.sym(Fl.Val, e, Fl.Val.con{v, q}, h) : {skip(1n, _) == q : Fl.Val}; {==}))
    case 1n+(+p):
      match e:
        case Fl.Val.con{_, +b}:
          skip.at(p, b, v, q, h)
        case Fl.Val.lab{_}:
          K.ff(R.P2({Fl.Val.at(e, 1n+p) == Some{v} : Maybe<&2, Fl.Val>}, {skip(2n+p, e) == q : Fl.Val}), Equal.cong(Fl.Val, Bool, z => is_con(z), Fl.Val.nil{}, Fl.Val.con{v, q}, h))
        case Fl.Val.rfl{}:
          K.ff(R.P2({Fl.Val.at(e, 1n+p) == Some{v} : Maybe<&2, Fl.Val>}, {skip(2n+p, e) == q : Fl.Val}), Equal.cong(Fl.Val, Bool, z => is_con(z), Fl.Val.nil{}, Fl.Val.con{v, q}, h))
        case Fl.Val.opq{}:
          K.ff(R.P2({Fl.Val.at(e, 1n+p) == Some{v} : Maybe<&2, Fl.Val>}, {skip(2n+p, e) == q : Fl.Val}), Equal.cong(Fl.Val, Bool, z => is_con(z), Fl.Val.nil{}, Fl.Val.con{v, q}, h))
        case Fl.Val.tup{_, _, _}:
          K.ff(R.P2({Fl.Val.at(e, 1n+p) == Some{v} : Maybe<&2, Fl.Val>}, {skip(2n+p, e) == q : Fl.Val}), Equal.cong(Fl.Val, Bool, z => is_con(z), Fl.Val.nil{}, Fl.Val.con{v, q}, h))
        case Fl.Val.ctor{_, _}:
          K.ff(R.P2({Fl.Val.at(e, 1n+p) == Some{v} : Maybe<&2, Fl.Val>}, {skip(2n+p, e) == q : Fl.Val}), Equal.cong(Fl.Val, Bool, z => is_con(z), Fl.Val.nil{}, Fl.Val.con{v, q}, h))
        case Fl.Val.nat{_}:
          K.ff(R.P2({Fl.Val.at(e, 1n+p) == Some{v} : Maybe<&2, Fl.Val>}, {skip(2n+p, e) == q : Fl.Val}), Equal.cong(Fl.Val, Bool, z => is_con(z), Fl.Val.nil{}, Fl.Val.con{v, q}, h))
        case Fl.Val.u32{_}:
          K.ff(R.P2({Fl.Val.at(e, 1n+p) == Some{v} : Maybe<&2, Fl.Val>}, {skip(2n+p, e) == q : Fl.Val}), Equal.cong(Fl.Val, Bool, z => is_con(z), Fl.Val.nil{}, Fl.Val.con{v, q}, h))
        case Fl.Val.word{_, _}:
          K.ff(R.P2({Fl.Val.at(e, 1n+p) == Some{v} : Maybe<&2, Fl.Val>}, {skip(2n+p, e) == q : Fl.Val}), Equal.cong(Fl.Val, Bool, z => is_con(z), Fl.Val.nil{}, Fl.Val.con{v, q}, h))
        case Fl.Val.odd{_}:
          K.ff(R.P2({Fl.Val.at(e, 1n+p) == Some{v} : Maybe<&2, Fl.Val>}, {skip(2n+p, e) == q : Fl.Val}), Equal.cong(Fl.Val, Bool, z => is_con(z), Fl.Val.nil{}, Fl.Val.con{v, q}, h))
        case Fl.Val.fun{_, _}:
          K.ff(R.P2({Fl.Val.at(e, 1n+p) == Some{v} : Maybe<&2, Fl.Val>}, {skip(2n+p, e) == q : Fl.Val}), Equal.cong(Fl.Val, Bool, z => is_con(z), Fl.Val.nil{}, Fl.Val.con{v, q}, h))
        case Fl.Val.exp{_, _}:
          K.ff(R.P2({Fl.Val.at(e, 1n+p) == Some{v} : Maybe<&2, Fl.Val>}, {skip(2n+p, e) == q : Fl.Val}), Equal.cong(Fl.Val, Bool, z => is_con(z), Fl.Val.nil{}, Fl.Val.con{v, q}, h))
        case Fl.Val.nil{}:
          K.ff(R.P2({Fl.Val.at(e, 1n+p) == Some{v} : Maybe<&2, Fl.Val>}, {skip(2n+p, e) == q : Fl.Val}), Equal.cong(Fl.Val, Bool, z => is_con(z), e, Fl.Val.con{v, q}, h))

# the levels from j on are the u values ws, and the level 0 is v
def atoms.last(u: Nat, +ws: Fl.Val, +zs: Cd.Val, +E: D.Env, +env: Fl.Val, +v: Fl.Val, +j: Nat, +d: R.Is(D.Val.den(E, ws), zs), +t: R.True(Ks.Val.are_terms(zs)), +l: {Fl.Val.length(ws) == u : Nat}, +h0: {Fl.Val.at(env, 0n) == Some{v} : Maybe<&2, Fl.Val>},
  +h: {skip(j, env) == ws : Fl.Val}) -> {Fl.Atom.vals(env, List.append(&2, Fl.Atom, Fa.Atoms.levels(u, j), [Fl.Atom.loc{0n}])) == Some{Fl.Val.snoc(ws, v)} : Maybe<&2, Fl.Val>}:
  match u:
    case 0n:
      Mv.none.use(ws, zs, E, e => w => {Fl.Atom.vals(env, [Fl.Atom.loc{0n}]) == Some{Fl.Val.snoc(e, v)} : Maybe<&2, Fl.Val>}, d, t, l,
        (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.at(env, 0n), Some{v}, h0) : {Fl.Atom.vals.con(_, Some{Fl.Val.nil{}}) == Some{Fl.Val.con{v, Fl.Val.nil{}}} : Maybe<&2, Fl.Val>}; {==}))
    case 1n+(+p):
      Mv.more.use(ws, zs, E, p, e => w => @+h: {skip(j, env) == e : Fl.Val} -> {Fl.Atom.vals(env, List.append(&2, Fl.Atom, Fa.Atoms.levels(1n+p, j), [Fl.Atom.loc{0n}])) == Some{Fl.Val.snoc(e, v)} : Maybe<&2, Fl.Val>}, d, t, l,
        a => rest => b => xs => da => dr => ta => tr => lr => h => Ki.p2.use({Fl.Val.at(env, j) == Some{a} : Maybe<&2, Fl.Val>}, {skip(1n+j, env) == rest : Fl.Val},
          {Fl.Atom.vals(env, List.append(&2, Fl.Atom, Fa.Atoms.levels(1n+p, j), [Fl.Atom.loc{0n}])) == Some{Fl.Val.snoc(Fl.Val.con{a, rest}, v)} : Maybe<&2, Fl.Val>}, skip.at(j, env, a, rest, h),
          x => y => (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.at(env, j), Some{a}, x) :
              {Fl.Atom.vals.con(_, Fl.Atom.vals(env, List.append(&2, Fl.Atom, Fa.Atoms.levels(p, 1n+j), [Fl.Atom.loc{0n}]))) == Some{Fl.Val.con{a, Fl.Val.snoc(rest, v)}} : Maybe<&2, Fl.Val>};
            %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.vals(env, List.append(&2, Fl.Atom, Fa.Atoms.levels(p, 1n+j), [Fl.Atom.loc{0n}])), Some{Fl.Val.snoc(rest, v)}, atoms.last(p, rest, xs, E, env, v, 1n+j, dr, tr, lr, h0, y)) :
              {Fl.Atom.vals.con(Some{a}, _) == Some{Fl.Val.con{a, Fl.Val.snoc(rest, v)}} : Maybe<&2, Fl.Val>};
            {==})))(h)

# What the block needs
# --------------------

def snoc.end(-kd: List<&2, Cd.Def>, -gs: D.Rho(), -d: Bool, -y: Cd.Val, h: {D.Rho.at(gs, 0n) == Some{y} : Maybe<&2, Cd.Val>}) -> R.Is(D.Sym.den(kd, gs, Dr.Args.snoc(Dr.Sym.nil(), d, Dr.Sym.nam{0n})), No.ar(d, y, Cd.Val.nil{})):
  Sy.con.mk(Some{Cd.Val.lab{Cd.Name.quan(d)}}, Cd.Atom.vals.con(D.Rho.at(gs, 0n), Some{Cd.Val.nil{}}), Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{y, Cd.Val.nil{}}, {==}, Sy.con.mk(D.Rho.at(gs, 0n), Some{Cd.Val.nil{}}, y, Cd.Val.nil{}, h, {==}))

# the list of the captured arguments, then the last one
def snoc.den(ds: List<&2, Bool>, u: Nat, +zs: Cd.Val, lo: Nf.Long(u, zs), +kd: List<&2, Cd.Def>, +gs: D.Rho(), +j: Nat, +e: {Go.past(gs, j) == D.Rho.of(zs) : D.Rho()}, +d: Bool, +y: Cd.Val, +h: {D.Rho.at(gs, 0n) == Some{y} : Maybe<&2, Cd.Val>}) ->
  R.Is(D.Sym.den(kd, gs, Dr.Args.snoc(Dr.Args.zip(ds, Dr.Sym.nams(u, j)), d, Dr.Sym.nam{0n})), Cd.Val.append(Ta.zip(ds, zs), No.ar(d, y, Cd.Val.nil{}))):
  match ds u:
    case Nil{} _:
      snoc.end(kd, gs, d, y, h)
    case Con{+f, +r} 0n:
      Nf.nil.long(zs, lo, z => R.Is(D.Sym.den(kd, gs, Dr.Args.snoc(Dr.Sym.nil(), d, Dr.Sym.nam{0n})), Cd.Val.append(Ta.zip(ds, z), No.ar(d, y, Cd.Val.nil{}))), snoc.end(kd, gs, d, y, h))
    case Con{+f, +r} 1n+(+p):
      Nf.con.long(p, zs, lo, z => @+e: {Go.past(gs, j) == D.Rho.of(z) : D.Rho()} -> R.Is(D.Sym.den(kd, gs, Dr.Args.snoc(Dr.Args.zip(ds, Dr.Sym.nams(1n+p, j)), d, Dr.Sym.nam{0n})), Cd.Val.append(Ta.zip(ds, z), No.ar(d, y, Cd.Val.nil{}))),
        a => b => l => e => Ki.p2.use({D.Rho.at(gs, j) == Some{a} : Maybe<&2, Cd.Val>}, {Go.past(gs, 1n+j) == D.Rho.of(b) : D.Rho()},
          R.Is(D.Sym.den(kd, gs, Dr.Args.snoc(Dr.Args.zip(ds, Dr.Sym.nams(1n+p, j)), d, Dr.Sym.nam{0n})), Cd.Val.append(Ta.zip(ds, Cd.Val.con{a, b}), No.ar(d, y, Cd.Val.nil{}))), Go.past.at(gs, j, Some{a}, D.Rho.of(b), e),
          x => q => Sy.con.mk(Some{Cd.Val.lab{Cd.Name.quan(f)}}, Cd.Atom.vals.con(D.Rho.at(gs, j), D.Sym.den(kd, gs, Dr.Args.snoc(Dr.Args.zip(r, Dr.Sym.nams(p, 1n+j)), d, Dr.Sym.nam{0n}))), Cd.Val.lab{Cd.Name.quan(f)},
            Cd.Val.con{a, Cd.Val.append(Ta.zip(r, b), No.ar(d, y, Cd.Val.nil{}))}, {==},
            Sy.con.mk(D.Rho.at(gs, j), D.Sym.den(kd, gs, Dr.Args.snoc(Dr.Args.zip(r, Dr.Sym.nams(p, 1n+j)), d, Dr.Sym.nam{0n})), a, Cd.Val.append(Ta.zip(r, b), No.ar(d, y, Cd.Val.nil{})), x, snoc.den(r, p, b, l, kd, gs, 1n+j, q, d, y, h)))))(e)

def tab(+u: Nat) -> Dr.Tab:
  Dr.Tab{Go.seq(1n+u), 1n+u, 1n+u}

def body(+k: List<&2, Word(8n)>, +d: Bool, +u: Nat, +ds: List<&2, Bool>) -> Dr.Body:
  Dr.Body.pap{k, d, Dr.Args.zip(ds, Dr.Sym.nams(u, 1n))}

# the names of the block stand for its values
def tab.eval(+u: Nat, +y: Cd.Val, +zs: Cd.Val, +lo: Nf.Long(u, zs), +kd: List<&2, Cd.Def>) -> {D.Tab.eval(kd, tab(u), D.Rho.of(Cd.Val.con{y, zs})) == D.Rho.of(Cd.Val.con{y, zs}) : D.Rho()}:
  Go.seq.all(1n+u, kd, D.Rho.of(Cd.Val.con{y, zs}), Equal.cong(Nat, Nat, n => 1n+n, D.Rho.length(D.Rho.of(zs)), u, Nf.long.rho(u, zs, lo)))

# the list of all arguments
def list(+ds: List<&2, Bool>, +d: Bool, +y: Cd.Val, +zs: Cd.Val) -> Cd.Val:
  Cd.Val.append(Ta.zip(ds, zs), No.ar(d, y, Cd.Val.nil{}))

# the block starts where K calls the def with all arguments
def part.pos(+ds: List<&2, Bool>, +k: List<&2, Word(8n)>, +d: Bool, +u: Nat, +E: D.Env, +env: Fl.Val, +y: Cd.Val, +zs: Cd.Val, +kf: List<&2, Cd.Frame>, +dy: R.Is(D.Val.den(E, env), Cd.Val.con{y, zs}), +lo: Nf.Long(u, zs), t: R.True(Ks.Val.are_terms(Cd.Val.con{y, zs})),
  l: {Fl.Val.length(env) == 1n+u : Nat}) -> {D.Tpl.pos(Dr.Def.part(k, d, u, ds), E, env, kf) == Some{Cd.Step.call(Cd.Def.find(D.Env.defs(E), k), list(ds, d, y, zs), kf)} : Maybe<&2, Cd.Step>}:
  +kd = D.Env.defs(E)
  +ys = {Cd.Val.con{y, zs} : Cd.Val}
  +z = {Some{Cd.Step.call(Cd.Def.find(kd, k), list(ds, d, y, zs), kf)} : Maybe<&2, Cd.Step>}
  %Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, env), Some{ys}, dy) : {D.Tpl.pos.of(_, D.Fit.terms{}, body(k, d, u, ds), Dr.Tab.args(1n+u), kd, env, kf) == z : Maybe<&2, Cd.Step>}
  %Equal.sym(Dr.Tab, Dr.Tab.args(1n+u), tab(u), Go.args.tab(1n+u)) : {D.Tpl.pos.of(Some{ys}, D.Fit.terms{}, body(k, d, u, ds), _, kd, env, kf) == z : Maybe<&2, Cd.Step>}
  %Equal.sym(Bool, Bool.and(D.Vals.fit(D.Fit.terms{}, ys), D.Tab.fits(False{}, tab(u), env)), True{}, K.and.i(D.Vals.fit(D.Fit.terms{}, ys), D.Tab.fits(False{}, tab(u), env), t, Go.seq.fits(1n+u, env, l))) :
    {D.Step.when(_, w => D.Body.pos(body(k, d, u, ds), kd, D.Tab.eval(kd, tab(u), D.Rho.of(ys)), kf)) == z : Maybe<&2, Cd.Step>}
  %Equal.sym(D.Rho(), D.Tab.eval(kd, tab(u), D.Rho.of(ys)), D.Rho.of(ys), tab.eval(u, y, zs, lo, kd)) : {D.Body.pos(body(k, d, u, ds), kd, _, kf) == z : Maybe<&2, Cd.Step>}
  %Equal.sym(Maybe<&2, Cd.Val>, D.Sym.den(kd, D.Rho.of(ys), Dr.Args.zip(ds, Dr.Sym.nams(u, 1n))), Some{Ta.zip(ds, zs)}, Nf.zip.den(ds, u, zs, lo, kd, D.Rho.of(ys), 1n, Go.past.zero(D.Rho.of(zs)))) :
    {D.Step.map2(_, Some{y}, xs => x => Cd.Step.call(Cd.Def.find(kd, k), Cd.Val.append(xs, Cd.Val.con{Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{x, Cd.Val.nil{}}}), kf)) == z : Maybe<&2, Cd.Step>}
  {==}

# and it needs the words of that list
def part.words(+ds: List<&2, Bool>, +k: List<&2, Word(8n)>, +d: Bool, +u: Nat, +E: D.Env, +env: Fl.Val, +y: Cd.Val, +zs: Cd.Val, +kf: List<&2, Cd.Frame>, +dy: R.Is(D.Val.den(E, env), Cd.Val.con{y, zs}), +lo: Nf.Long(u, zs)) ->
  {D.Tpl.words(Dr.Def.part(k, d, u, ds), E, env, kf) == Nat.add(Wo.all(Sy.one(list(ds, d, y, zs))), Sp.Frames.words(kf)) : Nat}:
  +kd = D.Env.defs(E)
  +ys = {Cd.Val.con{y, zs} : Cd.Val}
  +z = Nat.add(Wo.all(Sy.one(list(ds, d, y, zs))), Sp.Frames.words(kf))
  +ss = Dr.Args.snoc(Dr.Args.zip(ds, Dr.Sym.nams(u, 1n)), d, Dr.Sym.nam{0n})
  %Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, env), Some{ys}, dy) : {D.Tpl.words.of(_, Fl.Way.fun{d}, body(k, d, u, ds), Dr.Tab.args(1n+u), kd, kf) == z : Nat}
  %Equal.sym(Dr.Tab, Dr.Tab.args(1n+u), tab(u), Go.args.tab(1n+u)) : {D.Tpl.words.of(Some{ys}, Fl.Way.fun{d}, body(k, d, u, ds), _, kd, kf) == z : Nat}
  %Equal.sym(D.Rho(), D.Tab.eval(kd, tab(u), D.Rho.of(ys)), D.Rho.of(ys), tab.eval(u, y, zs, lo, kd)) : {Nat.add(D.Maybe.words(D.Syms.den(kd, _, [ss]), True{}), Sp.Frames.words(kf)) == z : Nat}
  %Equal.sym(Maybe<&2, Cd.Val>, D.Syms.den(kd, D.Rho.of(ys), [ss]), Some{Sy.one(list(ds, d, y, zs))}, Sy.syms.one(ss, kd, D.Rho.of(ys), list(ds, d, y, zs), snoc.den(ds, u, zs, lo, kd, D.Rho.of(ys), 1n, Go.past.zero(D.Rho.of(zs)), d, y, {==}))) :
    {Nat.add(D.Maybe.words(_, True{}), Sp.Frames.words(kf)) == z : Nat}
  {==}

# the block f gets what the template says, and gives a term
def gets.value(E: D.Env, -k: List<&2, Word(8n)>, -u: Nat) -> {D.Fn.gets(E, Nt.Fn.value(k, u)) == D.Fit.terms{} : D.Fit}:
  match E:
    case D.Env{_, _}:
      {==}

# LEMMA: the last block of the value of the def k does what K does, in the plain code too.
# ds: the arguments of k; u, d: the place and the flag of the last one; r is not used
def last.right(+E: D.Env, +ds: List<&2, Bool>, +k: List<&2, Word(8n)>, +d: Bool, +u: Nat, +dd: Cd.Def, +p: Fs.Prog, -r: List<&2, Bool>, +hd: {Cd.Def.find(D.Env.defs(E), k) == Some{dd} : Maybe<&2, Cd.Def>}, +na: {Fc.Info.args(D.Info.of(D.Env.book(E), k)) == ds : List<&2, Bool>},
  +g: {List.get(&2, Bool, ds, u) == Some{d} : Maybe<&2, Bool>}, +ln: {List.length(&2, Bool, ds) == 1n+u : Nat}, calls: W.Entries(E)) -> N.Block.right(p, E, Nt.Fn.value(k, u), Dr.Def.part(k, d, u, ds), Fa.Val.code(True{}, k, u, r)):
  +x => +n => +env => +fs => +kf => e => b => real => (+s = Equal.sym(D.Env, R.Cx.env(x), E, e); {\{Tuple: spec => \{Tuple: bl => \{Tuple: pl => _ => {\{Tuple: +at => \{Tuple: h => \{Tuple: +ys => \{Tuple: +dy => _ => {\{Tuple: t => l => Mv.more.use(env, ys, R.Cx.env(x), u, e4 => w => @+at2: {D.Tpl.pos(Dr.Def.part(k, d, u, ds), R.Cx.env(x), e4, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>} -> @+h3: R.Held(x, n, 4n, D.Tpl.words(Dr.Def.part(k, d, u, ds), R.Cx.env(x), e4, kf)) -> N.Runs(p, x, n, N.Rank.of(Nt.Fn.value(k, u), Dr.Def.part(k, d, u, ds)), Fl.State{Fl.Code.jump{Nt.Fn.call(k), Fa.Vals.atoms(u)}, e4, fs}), dy, t, Equal.trans(Nat, Fl.Val.length(env), Dr.Tpl.count(Dr.Def.part(k, d, u, ds)), 1n+u, l, Equal.cong(Dr.Tab, Nat, z => Dr.Tab.vals(z), Dr.Tab.args(1n+u), tab(u), Go.args.tab(1n+u))), +v => +vs => +y => +zs => +dv => +dr => +ty => +tr => +lr => at2 => h3 => {\{Tuple: spec2 => \{Tuple: gives => gets => (+lo = {long.of(u, vs, zs, R.Cx.env(x), dr, tr, lr) : Nf.Long(u, zs)}; +us = Fl.Val.snoc(vs, v); +ws = Cd.Val.snoc(zs, y); +f = Sp.Frames.words(kf); +dy2 = {Sy.con.mk(D.Val.den(R.Cx.env(x), v), D.Val.den(R.Cx.env(x), vs), y, zs, dv, dr) : R.Is(D.Val.den(R.Cx.env(x), Fl.Val.con{v, vs}), Cd.Val.con{y, zs})}; +e3 = {(%zip.last(ds, u, zs, y, d, lo, g) : {R.Cx.at(x, n) == Cd.Step.next{Cd.State{Dr.Def.code(dd), Sy.one(_), kf}} : Cd.Step}; Equal.trans(Cd.Step, R.Cx.at(x, n), Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), list(ds, d, y, zs), kf), Cd.Step.next{Cd.State{Dr.Def.code(dd), Sy.one(list(ds, d, y, zs)), kf}}, Ki.some.inj(Cd.Step, R.Cx.at(x, n), Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), list(ds, d, y, zs), kf), Equal.trans(Maybe<&2, Cd.Step>, Some{R.Cx.at(x, n)}, D.Tpl.pos(Dr.Def.part(k, d, u, ds), R.Cx.env(x), Fl.Val.con{v, vs}, kf), Some{Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), list(ds, d, y, zs), kf)}, Equal.sym(Maybe<&2, Cd.Step>, D.Tpl.pos(Dr.Def.part(k, d, u, ds), R.Cx.env(x), Fl.Val.con{v, vs}, kf), Some{R.Cx.at(x, n)}, at2), part.pos(ds, k, d, u, R.Cx.env(x), Fl.Val.con{v, vs}, y, zs, kf, dy2, lo, K.and.i(Ks.Val.is_term(y), Ks.Val.are_terms(zs), ty, tr), Equal.cong(Nat, Nat, m => 1n+m, Fl.Val.length(vs), u, lr)))), {\{Con: +e2 => +r2 => l2 => na2 => Ma.def.call(dd, R.Cx.env(x), k, list(ds, d, y, zs), kf, (%s : {Cd.Def.find(D.Env.defs(_), k) == Some{dd} : Maybe<&2, Cd.Def>}; hd), e2, r2, na2); \{Nil: l2 => na2 => Mv.zero.no({Cd.Step.call(Cd.Def.find(D.Env.defs(R.Cx.env(x)), k), list(ds, d, y, zs), kf) == Cd.Step.next{Cd.State{Dr.Def.code(dd), Sy.one(list(ds, d, y, zs)), kf}} : Cd.Step}, u, l2); \{}}} : @ds2: List<&2, Bool> -> @l2: {List.length(&2, Bool, ds2) == 1n+u : Nat} -> @na2: {Fc.Info.args(D.Info.of(D.Env.book(R.Cx.env(x)), k)) == ds2 : List<&2, Bool>} -> {Cd.Step.call(Cd.Def.find(D.Env.defs(R.Cx.env(x)), k), list(ds, d, y, zs), kf) == Cd.Step.next{Cd.State{Dr.Def.code(dd), Sy.one(list(ds, d, y, zs)), kf}} : Cd.Step}}(ds, ln, (%s : {Fc.Info.args(D.Info.of(D.Env.book(_), k)) == ds : List<&2, Bool>}; na)))) : {R.Cx.at(x, n) == Cd.Step.next{Cd.State{Dr.Def.code(dd), Sy.one(Ta.zip(ds, ws)), kf}} : Cd.Step}}; +h2 = {(%zip.last(ds, u, zs, y, d, lo, g) : R.Held(x, n, 4n, Nat.add(Wo.all(Sy.one(_)), f)); (%part.words(ds, k, d, u, R.Cx.env(x), Fl.Val.con{v, vs}, y, zs, kf, dy2, lo) : R.Held(x, n, 4n, _); h3)) : R.Held(x, n, 4n, Nat.add(Wo.all(Sy.one(Ta.zip(ds, ws))), f))}; Rk.end(p, x, n, N.Rank.of(Nt.Fn.value(k, u), Dr.Def.part(k, d, u, ds)), Fl.State{Fl.Code.jump{Nt.Fn.call(k), Fa.Vals.atoms(u)}, Fl.Val.con{v, vs}, fs}, (us, (atoms.last(u, vs, zs, R.Cx.env(x), Fl.Val.con{v, vs}, v, 1n, dr, tr, lr, {==}, {==}), (Dr.Def.entry(ds, Dr.Def.code(dd)), (n, (kf, ({==}, (Ma.later.same(n, N.Rank.of(Nt.Fn.value(k, u), Dr.Def.part(k, d, u, ds)), N.Rank.of(Nt.Fn.call(k), Dr.Def.entry(ds, Dr.Def.code(dd))), {==}), (spec2, ((%Equal.sym(Bool, N.Fn.gives(R.Cx.env(x), Nt.Fn.call(k)), False{}, gives) : N.Below(R.Cx.env(x), _, fs, kf); (%Sa.gives.fun(R.Cx.env(x), Nt.Fn.value(k, u), Dr.Def.part(k, d, u, ds), d, spec, {==}) : N.Below(R.Cx.env(x), _, fs, kf); bl)), ((%Equal.sym(D.Fit, D.Fn.gets(R.Cx.env(x), Nt.Fn.call(k)), D.Fit.terms{}, gets) : N.Place(_, Dr.Def.entry(ds, Dr.Def.code(dd)), x, n, us, kf); (+f2 = Sp.Frames.words(kf); +w2 = Nat.add(Wo.all(Sy.one(Ta.zip(ds, ws))), f2); +le = {Ki.le.plus(Wo.all(ws), Wo.all(Sy.one(Ta.zip(ds, ws))), f2, f2, Ki.le.trans(Wo.all(ws), Wo.one(Ta.zip(ds, ws)), Wo.all(Sy.one(Ta.zip(ds, ws))), Wo.all.zip(ds, ws, same.last(ds, u, zs, y, lo, ln)), Wo.all.first(Ta.zip(ds, ws), Cd.Val.nil{})), Ki.le.refl(f2)) : Ki.Le(Nat.add(Wo.all(ws), f2), w2)}; (Equal.trans(Maybe<&2, Cd.Step>, D.Tpl.pos(Dr.Def.entry(ds, Dr.Def.code(dd)), R.Cx.env(x), us, kf), Some{Cd.Step.next{Cd.State{Dr.Def.code(dd), Sy.one(Ta.zip(ds, ws)), kf}}}, Some{R.Cx.at(x, n)}, Go.pos.ok(ds, Dr.Def.code(dd), R.Cx.env(x), us, ws, kf, den.last(u, vs, zs, v, y, R.Cx.env(x), dr, tr, lr, dv), same.last(ds, u, zs, y, lo, ln), terms.last(u, zs, y, lo, tr, ty)), Equal.cong(Cd.Step, Maybe<&2, Cd.Step>, z2 => Some{z2}, Cd.Step.next{Cd.State{Dr.Def.code(dd), Sy.one(Ta.zip(ds, ws)), kf}}, R.Cx.at(x, n), Equal.sym(Cd.Step, R.Cx.at(x, n), Cd.Step.next{Cd.State{Dr.Def.code(dd), Sy.one(Ta.zip(ds, ws)), kf}}, e3))), (Rk.held.le(x, n, 4n, D.Tpl.words(Dr.Def.entry(ds, Dr.Def.code(dd)), R.Cx.env(x), us, kf), w2, Ki.le.trans(D.Tpl.words(Dr.Def.entry(ds, Dr.Def.code(dd)), R.Cx.env(x), us, kf), Nat.add(Wo.all(ws), f2), w2, Go.words.ok(ds, Dr.Def.code(dd), R.Cx.env(x), us, ws, kf, den.last(u, vs, zs, v, y, R.Cx.env(x), dr, tr, lr, dv), same.last(ds, u, zs, y, lo, ln)), le), h2), (ws, (den.last(u, vs, zs, v, y, R.Cx.env(x), dr, tr, lr, dv), Rk.held.more(x, n, 4n, 5n, R.Gives(ws, kf), {==}, Rk.held.le(x, n, 4n, R.Gives(ws, kf), w2, le, h2)))))))), (%Equal.sym(Cd.Step, R.Cx.at(x, n), Cd.Step.next{Cd.State{Dr.Def.code(dd), Sy.one(Ta.zip(ds, ws)), kf}}, e3) : R.Held(x, n, 4n, R.Step.size(_)); h2))))))))))))); \{}}; \{}} : @cp2: R.P3({D.Spec.at(R.Cx.env(x), Nt.Fn.call(k)) == Some{Dr.Def.entry(ds, Dr.Def.code(dd))} : Maybe<&2, Dr.Tpl>}, {N.Fn.gives(R.Cx.env(x), Nt.Fn.call(k)) == False{} : Bool}, {D.Fn.gets(R.Cx.env(x), Nt.Fn.call(k)) == D.Fit.terms{} : D.Fit}) -> N.Runs(p, x, n, N.Rank.of(Nt.Fn.value(k, u), Dr.Def.part(k, d, u, ds)), Fl.State{Fl.Code.jump{Nt.Fn.call(k), Fa.Vals.atoms(u)}, Fl.Val.con{v, vs}, fs})}((%s : R.P3({D.Spec.at(_, Nt.Fn.call(k)) == Some{Dr.Def.entry(ds, Dr.Def.code(dd))} : Maybe<&2, Dr.Tpl>}, {N.Fn.gives(_, Nt.Fn.call(k)) == False{} : Bool}, {D.Fn.gets(_, Nt.Fn.call(k)) == D.Fit.terms{} : D.Fit}); (%na : R.P3({D.Spec.at(E, Nt.Fn.call(k)) == Some{Dr.Def.entry(_, Dr.Def.code(dd))} : Maybe<&2, Dr.Tpl>}, {N.Fn.gives(E, Nt.Fn.call(k)) == False{} : Bool}, {D.Fn.gets(E, Nt.Fn.call(k)) == D.Fit.terms{} : D.Fit}); calls(k, dd, hd)))))(at, h); \{}} : @fit2: R.P2(R.True(D.Vals.fit(D.Fit.start(D.Fit.terms{}, R.Tpl.way(Dr.Def.part(k, d, u, ds))), ys)), {Fl.Val.length(env) == Dr.Tpl.count(Dr.Def.part(k, d, u, ds)) : Nat}) -> N.Runs(p, x, n, N.Rank.of(Nt.Fn.value(k, u), Dr.Def.part(k, d, u, ds)), Fl.State{Fl.Code.jump{Nt.Fn.call(k), Fa.Vals.atoms(u)}, env, fs})}(Pl.fits(Dr.Def.part(k, d, u, ds), D.Fit.terms{}, R.Cx.env(x), env, kf, ys, R.Cx.at(x, n), dy, at)); \{}}; \{}}; \{}}; \{}} : @pl2: N.Place(D.Fit.terms{}, Dr.Def.part(k, d, u, ds), x, n, env, kf) -> N.Runs(p, x, n, N.Rank.of(Nt.Fn.value(k, u), Dr.Def.part(k, d, u, ds)), Fl.State{Fl.Code.jump{Nt.Fn.call(k), Fa.Vals.atoms(u)}, env, fs})}((%gets.value(R.Cx.env(x), k, u) : N.Place(_, Dr.Def.part(k, d, u, ds), x, n, env, kf); pl)); \{}}; \{}}; \{}} : @b3: N.Begins(Nt.Fn.value(k, u), Dr.Def.part(k, d, u, ds), x, n, env, fs, kf) -> N.Runs(p, x, n, N.Rank.of(Nt.Fn.value(k, u), Dr.Def.part(k, d, u, ds)), Fl.State{Fl.Code.jump{Nt.Fn.call(k), Fa.Vals.atoms(u)}, env, fs})}(b))
