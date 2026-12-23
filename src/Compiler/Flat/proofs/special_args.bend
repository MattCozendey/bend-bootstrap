# flat: the arguments of a call become the list that K has
# ========================================================
#
# Laws entry.right and part.right. The block of the calls of a function, and those of its
# value but for the last one, get arguments one by one. Their code makes the list of them,
# each one after its label, and gives it to tree(k,0).

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Face/impl.bend as Fc
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Drive/impl.bend as Dr
import ../../Drive/proofs/den.bend as D
import ../../Drive/proofs/rel.bend as R
import ../../Drive/proofs/run.bend as N
import ../../Drive/proofs/run_kit.bend as Rk
import ../../Drive/proofs/code_kit.bend as Ki
import ../../Drive/proofs/code_sym.bend as Sy
import ../../Drive/proofs/tab_kit.bend as Tk
import ../../Drive/proofs/test_norm.bend as Tn
import ../../Drive/proofs/call_take.bend as Ta
import ../../Drive/proofs/call_goes.bend as Go
import ../../Drive/proofs/name_fun.bend as Nf
import ../../Drive/proofs/step_place.bend as Pl
import ../../Drive/proofs/step_app.bend as Sa
import ../../Drive/proofs/made_vals.bend as Mv
import ../../Drive/proofs/made_does.bend as Md
import ../../Drive/proofs/made_last.bend as Ml
import ../impl.bend as Fa
import ./special_join.bend as J
import ./special_list.bend as L
import ./special_tree.bend as Tr
import ./run_special.bend as S

# The values of a block stay
# --------------------------

def at.snoc(e: Fl.Val, i: Nat, -w: Fl.Val, +v: Fl.Val, +h: {Fl.Val.at(e, i) == Some{v} : Maybe<&2, Fl.Val>}) -> {Fl.Val.at(Fl.Val.snoc(e, w), i) == Some{v} : Maybe<&2, Fl.Val>}:
  match e:
    case Fl.Val.con{+a, +b}:
      match i:
        case 0n:
          h
        case 1n+(+j):
          at.snoc(b, j, w, v, h)
    case Fl.Val.lab{+r0}:
      Ki.none.some(Fl.Val, {Fl.Val.at(Fl.Val.con{w, Fl.Val.nil{}}, i) == Some{v} : Maybe<&2, Fl.Val>}, v, h)
    case Fl.Val.rfl{}:
      Ki.none.some(Fl.Val, {Fl.Val.at(Fl.Val.con{w, Fl.Val.nil{}}, i) == Some{v} : Maybe<&2, Fl.Val>}, v, h)
    case Fl.Val.opq{}:
      Ki.none.some(Fl.Val, {Fl.Val.at(Fl.Val.con{w, Fl.Val.nil{}}, i) == Some{v} : Maybe<&2, Fl.Val>}, v, h)
    case Fl.Val.tup{+r0, +r1, +r2}:
      Ki.none.some(Fl.Val, {Fl.Val.at(Fl.Val.con{w, Fl.Val.nil{}}, i) == Some{v} : Maybe<&2, Fl.Val>}, v, h)
    case Fl.Val.ctor{+r0, +r1}:
      Ki.none.some(Fl.Val, {Fl.Val.at(Fl.Val.con{w, Fl.Val.nil{}}, i) == Some{v} : Maybe<&2, Fl.Val>}, v, h)
    case Fl.Val.nat{+r0}:
      Ki.none.some(Fl.Val, {Fl.Val.at(Fl.Val.con{w, Fl.Val.nil{}}, i) == Some{v} : Maybe<&2, Fl.Val>}, v, h)
    case Fl.Val.u32{+r0}:
      Ki.none.some(Fl.Val, {Fl.Val.at(Fl.Val.con{w, Fl.Val.nil{}}, i) == Some{v} : Maybe<&2, Fl.Val>}, v, h)
    case Fl.Val.word{+r0, +r1}:
      Ki.none.some(Fl.Val, {Fl.Val.at(Fl.Val.con{w, Fl.Val.nil{}}, i) == Some{v} : Maybe<&2, Fl.Val>}, v, h)
    case Fl.Val.odd{+r0}:
      Ki.none.some(Fl.Val, {Fl.Val.at(Fl.Val.con{w, Fl.Val.nil{}}, i) == Some{v} : Maybe<&2, Fl.Val>}, v, h)
    case Fl.Val.fun{+r0, +r1}:
      Ki.none.some(Fl.Val, {Fl.Val.at(Fl.Val.con{w, Fl.Val.nil{}}, i) == Some{v} : Maybe<&2, Fl.Val>}, v, h)
    case Fl.Val.exp{+r0, +r1}:
      Ki.none.some(Fl.Val, {Fl.Val.at(Fl.Val.con{w, Fl.Val.nil{}}, i) == Some{v} : Maybe<&2, Fl.Val>}, v, h)
    case Fl.Val.nil{}:
      Ki.none.some(Fl.Val, {Fl.Val.at(Fl.Val.con{w, Fl.Val.nil{}}, i) == Some{v} : Maybe<&2, Fl.Val>}, v, h)

def atom.snoc(a: Fl.Atom, +e: Fl.Val, -w: Fl.Val, +v: Fl.Val, h: {Fl.Atom.val(e, a) == Some{v} : Maybe<&2, Fl.Val>}) -> {Fl.Atom.val(Fl.Val.snoc(e, w), a) == Some{v} : Maybe<&2, Fl.Val>}:
  match a:
    case Fl.Atom.loc{+i}:
      at.snoc(e, i, w, v, h)
    case Fl.Atom.imm{+u}:
      h

def vals.use(m: Maybe<&2, Fl.Val>, n: Maybe<&2, Fl.Val>, -G: Fl.Val -> Type, -us: Fl.Val, h: {Fl.Atom.vals.con(m, n) == Some{us} : Maybe<&2, Fl.Val>},
  f: @+v: Fl.Val -> @+r: Fl.Val -> @+a: {m == Some{v} : Maybe<&2, Fl.Val>} -> @+b: {n == Some{r} : Maybe<&2, Fl.Val>} -> G(Fl.Val.con{v, r})) -> G(us):
  match m n:
    case Some{+v} Some{+r}:
      %Ki.some.inj(Fl.Val, Fl.Val.con{v, r}, us, h) : G(_)
      f(v, r, {==}, {==})
    case Some{_} None{}:
      Ki.none.some(Fl.Val, G(us), us, h)
    case None{} _:
      Ki.none.some(Fl.Val, G(us), us, h)

def vals.mk(-m: Maybe<&2, Fl.Val>, -n: Maybe<&2, Fl.Val>, -v: Fl.Val, -r: Fl.Val, a: {m == Some{v} : Maybe<&2, Fl.Val>}, b: {n == Some{r} : Maybe<&2, Fl.Val>}) -> {Fl.Atom.vals.con(m, n) == Some{Fl.Val.con{v, r}} : Maybe<&2, Fl.Val>}:
  %Equal.sym(Maybe<&2, Fl.Val>, m, Some{v}, a) : {Fl.Atom.vals.con(_, n) == Some{Fl.Val.con{v, r}} : Maybe<&2, Fl.Val>}
  %Equal.sym(Maybe<&2, Fl.Val>, n, Some{r}, b) : {Fl.Atom.vals.con(Some{v}, _) == Some{Fl.Val.con{v, r}} : Maybe<&2, Fl.Val>}
  {==}

def vals.snoc(as: List<&2, Fl.Atom>, +e: Fl.Val, +w: Fl.Val, -us: Fl.Val, h: {Fl.Atom.vals(e, as) == Some{us} : Maybe<&2, Fl.Val>}) -> {Fl.Atom.vals(Fl.Val.snoc(e, w), as) == Some{us} : Maybe<&2, Fl.Val>}:
  match as:
    case Nil{}:
      h
    case Con{+a, +rest}:
      vals.use(Fl.Atom.val(e, a), Fl.Atom.vals(e, rest), z => {Fl.Atom.vals(Fl.Val.snoc(e, w), Con{a, rest}) == Some{z} : Maybe<&2, Fl.Val>}, us, h,
        v => r => i => j => vals.mk(Fl.Atom.val(Fl.Val.snoc(e, w), a), Fl.Atom.vals(Fl.Val.snoc(e, w), rest), v, r, atom.snoc(a, e, w, v, i), vals.snoc(rest, e, w, r, j)))

# The list, from its end
# ----------------------

# go on with the list a, before which come the atoms pre, the nearest one first
def Make(k: List<&2, Word(8n)>, pre: List<&2, Fl.Atom>, a: Fl.Atom, +m: Nat) -> Fl.Code:
  match pre:
    case Nil{}:
      Fl.Code.jump{Nt.Fn.tree(k), [a]}
    case Con{b, rest}:
      Fl.Code.op{Fl.Op.con{b, a}, Make(k, rest, Fl.Atom.loc{m}, 1n+m)}

# one value more
def make.next(+p: Fs.Prog, +c: Fl.Code, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +a: Fl.Atom, +b: Fl.Atom, +us: Fl.Val, +v: Fl.Val, +i: {Fl.Atom.val(env, b) == Some{v} : Maybe<&2, Fl.Val>}, at: {Fl.Atom.val(env, a) == Some{us} : Maybe<&2, Fl.Val>}, t: R.True(Fl.Val.is_term(v))) ->
  {Fl.State.step(Fs.Prog.blocks(p), Fl.State{Fl.Code.op{Fl.Op.con{b, a}, c}, env, fs}) == Fl.Step.next{Fl.State{c, Fl.Val.snoc(env, Fl.Val.con{v, us}), fs}} : Fl.Step}:
  Md.op.next(p, Fl.Op.con{b, a}, c, env, fs, Fl.Val.con{v, us},
    (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, b), Some{v}, i) : {Maybe.bind(&2, Fl.Val, Fl.Val, _, y => Maybe.bind(&2, Fl.Val, Fl.Val, Fl.Atom.val(env, a), z => Some{Fl.Val.con{y, z}})) == Some{Fl.Val.con{v, us}} : Maybe<&2, Fl.Val>};
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{us}, at) : {Maybe.bind(&2, Fl.Val, Fl.Val, _, z => Some{Fl.Val.con{v, z}}) == Some{Fl.Val.con{v, us}} : Maybe<&2, Fl.Val>};
      {==}),
    (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, b), Some{v}, i) : R.True(Fl.Val.is_term(Maybe.default(&2, Fl.Val, _, Fl.Val.nil{}))); t))

# ws: the values of pre; us: the list so far
def make.runs(pre: List<&2, Fl.Atom>, +k: List<&2, Word(8n)>, +p: Fs.Prog, +x: R.Cx, +n: Nat, +q: Nat, +fs: List<&2, Fl.Frame>, +env: Fl.Val, +ws: Fl.Val, +us: Fl.Val, +a: Fl.Atom, +m: Nat, e: {Fl.Atom.vals(env, pre) == Some{ws} : Maybe<&2, Fl.Val>}, +t: R.True(J.is_list(ws)), +at: {Fl.Atom.val(env, a) == Some{us} : Maybe<&2, Fl.Val>}, +l: {Fl.Val.length(env) == m : Nat},
  fin: @+env2: Fl.Val -> @+b: Fl.Atom -> @+at: {Fl.Atom.val(env2, b) == Some{J.rev(ws, us)} : Maybe<&2, Fl.Val>} -> N.Runs(p, x, n, q, Fl.State{Fl.Code.jump{Nt.Fn.tree(k), [b]}, env2, fs})) -> N.Runs(p, x, n, q, Fl.State{Make(k, pre, a, m), env, fs}):
  match pre:
    case Nil{}:
      fin(env, a, (%Ki.some.inj(Fl.Val, Fl.Val.nil{}, ws, e) : {Fl.Atom.val(env, a) == Some{J.rev(_, us)} : Maybe<&2, Fl.Val>}; at))
    case Con{+b, +rest}:
      vals.use(Fl.Atom.val(env, b), Fl.Atom.vals(env, rest), z => @+t: R.True(J.is_list(z)) -> @fin: (@+env2: Fl.Val -> @+b: Fl.Atom -> @+at: {Fl.Atom.val(env2, b) == Some{J.rev(z, us)} : Maybe<&2, Fl.Val>} -> N.Runs(p, x, n, q, Fl.State{Fl.Code.jump{Nt.Fn.tree(k), [b]}, env2, fs})) -> N.Runs(p, x, n, q, Fl.State{Make(k, Con{b, rest}, a, m), env, fs}), ws, e, v => r => i => j => t => fin =>
        Rk.step(p, x, n, q, Fl.State{Make(k, Con{b, rest}, a, m), env, fs}, Fl.State{Make(k, rest, Fl.Atom.loc{m}, 1n+m), Fl.Val.snoc(env, Fl.Val.con{v, us}), fs},
          make.next(p, Make(k, rest, Fl.Atom.loc{m}, 1n+m), env, fs, a, b, us, v, i, at, K.and.l(Fl.Val.is_term(v), J.is_list(r), t)), Rk.ever.zero(x),
          make.runs(rest, k, p, x, n, q, fs, Fl.Val.snoc(env, Fl.Val.con{v, us}), r, Fl.Val.con{v, us}, Fl.Atom.loc{m}, 1n+m, vals.snoc(rest, env, Fl.Val.con{v, us}, r, j), K.and.r(Fl.Val.is_term(v), J.is_list(r), t),
            Tn.last.val(env, Fl.Val.con{v, us}, m, Equal.sym(Nat, Fl.Val.length(env), m, l)), Equal.trans(Nat, Fl.Val.length(Fl.Val.snoc(env, Fl.Val.con{v, us})), 1n+Fl.Val.length(env), 1n+m, Tk.snoc.length(env, Fl.Val.con{v, us}), Equal.cong(Nat, Nat, z => 1n+z, Fl.Val.length(env), m, l)),
            fin)))(t)(fin)

# us: the values of as
def list.runs(as: List<&2, Fl.Atom>, +k: List<&2, Word(8n)>, +p: Fs.Prog, +x: R.Cx, +n: Nat, +q: Nat, +fs: List<&2, Fl.Frame>, +env: Fl.Val, +pre: List<&2, Fl.Atom>, +us: Fl.Val, +ws: Fl.Val, +m: Nat, e: {Fl.Atom.vals(env, as) == Some{us} : Maybe<&2, Fl.Val>}, +g: {Fl.Atom.vals(env, pre) == Some{ws} : Maybe<&2, Fl.Val>}, +t: R.True(J.is_list(us)), +u: R.True(J.is_list(ws)), +l: {Fl.Val.length(env) == m : Nat},
  fin: @+env2: Fl.Val -> @+b: Fl.Atom -> @+at: {Fl.Atom.val(env2, b) == Some{J.rev(J.rev(us, ws), Fl.Val.nil{})} : Maybe<&2, Fl.Val>} -> N.Runs(p, x, n, q, Fl.State{Fl.Code.jump{Nt.Fn.tree(k), [b]}, env2, fs})) -> N.Runs(p, x, n, q, Fl.State{Fa.Atoms.list(as, m, b => j => Make(k, pre, b, j)), env, fs}):
  match as:
    case Nil{}:
      make.runs(pre, k, p, x, n, q, fs, env, ws, Fl.Val.nil{}, Fl.Atom.imm{Fl.Val.nil{}}, m, g, u, {==}, l, env2 => b => at => fin(env2, b, (%Ki.some.inj(Fl.Val, Fl.Val.nil{}, us, e) : {Fl.Atom.val(env2, b) == Some{J.rev(J.rev(_, ws), Fl.Val.nil{})} : Maybe<&2, Fl.Val>}; at)))
    case Con{+a, +rest}:
      vals.use(Fl.Atom.val(env, a), Fl.Atom.vals(env, rest), z => @+t: R.True(J.is_list(z)) -> @fin: (@+env2: Fl.Val -> @+b: Fl.Atom -> @+at: {Fl.Atom.val(env2, b) == Some{J.rev(J.rev(z, ws), Fl.Val.nil{})} : Maybe<&2, Fl.Val>} -> N.Runs(p, x, n, q, Fl.State{Fl.Code.jump{Nt.Fn.tree(k), [b]}, env2, fs})) -> N.Runs(p, x, n, q, Fl.State{Fa.Atoms.list(Con{a, rest}, m, b => j => Make(k, pre, b, j)), env, fs}), us, e, v => r => i => j => t => fin =>
        list.runs(rest, k, p, x, n, q, fs, env, Con{a, pre}, r, Fl.Val.con{v, ws}, m, j, vals.mk(Fl.Atom.val(env, a), Fl.Atom.vals(env, pre), v, ws, i, g), K.and.r(Fl.Val.is_term(v), J.is_list(r), t),
          K.and.i(Fl.Val.is_term(v), J.is_list(ws), K.and.l(Fl.Val.is_term(v), J.is_list(r), t), u), l, fin))(t)(fin)

def zip.vals(ds: List<&2, Bool>, xs: List<&2, Fl.Atom>, +env: Fl.Val, -vs: Fl.Val, h: {Fl.Atom.vals(env, xs) == Some{vs} : Maybe<&2, Fl.Val>}) -> {Fl.Atom.vals(env, Fa.Args.zip(ds, xs)) == Some{L.zip(ds, vs)} : Maybe<&2, Fl.Val>}:
  match ds xs:
    case Nil{} _:
      {==}
    case Con{+d, +r} Nil{}:
      %Ki.some.inj(Fl.Val, Fl.Val.nil{}, vs, h) : {Some{Fl.Val.nil{}} == Some{L.zip(Con{d, r}, _)} : Maybe<&2, Fl.Val>}
      {==}
    case Con{+d, +r} Con{+a, +as}:
      vals.use(Fl.Atom.val(env, a), Fl.Atom.vals(env, as), z => {Fl.Atom.vals(env, Fa.Args.zip(Con{d, r}, Con{a, as})) == Some{L.zip(Con{d, r}, z)} : Maybe<&2, Fl.Val>}, vs, h,
        v => w => i => j => vals.mk(Some{Fl.Val.lab{Cd.Name.quan(d)}}, Fl.Atom.vals.con(Fl.Atom.val(env, a), Fl.Atom.vals(env, Fa.Args.zip(r, as))), Fl.Val.lab{Cd.Name.quan(d)}, Fl.Val.con{v, L.zip(r, w)}, {==},
          vals.mk(Fl.Atom.val(env, a), Fl.Atom.vals(env, Fa.Args.zip(r, as)), v, L.zip(r, w), i, zip.vals(r, as, env, w, j))))

# LEMMA: the arguments xs, whose values are vs, become the list of them
def args.runs(+ds: List<&2, Bool>, +xs: List<&2, Fl.Atom>, +k: List<&2, Word(8n)>, +p: Fs.Prog, +x: R.Cx, +n: Nat, +q: Nat, +fs: List<&2, Fl.Frame>, +env: Fl.Val, +vs: Fl.Val, +m: Nat, e: {Fl.Atom.vals(env, xs) == Some{vs} : Maybe<&2, Fl.Val>}, +t: R.True(J.is_list(L.zip(ds, vs))), l: {Fl.Val.length(env) == m : Nat}, fin: @+env2: Fl.Val -> @+b: Fl.Atom -> @+at: {Fl.Atom.val(env2, b) == Some{L.zip(ds, vs)} : Maybe<&2, Fl.Val>} -> N.Runs(p, x, n, q, Fl.State{Fl.Code.jump{Nt.Fn.tree(k), [b]}, env2, fs})) -> N.Runs(p, x, n, q, Fl.State{Fa.Args.code(k, ds, xs, m), env, fs}):
  list.runs(Fa.Args.zip(ds, xs), k, p, x, n, q, fs, env, Nil{}, L.zip(ds, vs), Fl.Val.nil{}, m, zip.vals(ds, xs, env, vs, e), {==}, t, {==}, l,
    env2 => b => at => fin(env2, b, (%L.rev.two(L.zip(ds, vs), t) : {Fl.Atom.val(env2, b) == Some{_} : Maybe<&2, Fl.Val>}; at)))

# K has the list of the arguments ys, which are the values vs: the block ends right
def args.end(+k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code, +ds: List<&2, Bool>, +p: Fs.Prog, +x: R.Cx, +n: Nat, +q: Nat, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +env: Fl.Val, +xs: List<&2, Fl.Atom>, +vs: Fl.Val, +ys: Cd.Val, +m: Nat, +w: Nat, +t: Tr.Zero(R.Cx.env(x), k, c), +b: N.Below(R.Cx.env(x), False{}, fs, kf),
  e: {Fl.Atom.vals(env, xs) == Some{vs} : Maybe<&2, Fl.Val>}, +dv: R.Is(D.Val.den(R.Cx.env(x), vs), ys), +lg: R.True(D.Val.is_long(1n, ys)), +ld: {List.length(&2, Bool, ds) == 1n+w : Nat}, l: {Fl.Val.length(env) == m : Nat}, +at: Tr.At.code(x, n, c, Ta.zip(ds, ys), kf),
  +h: R.Held(x, n, 4n, R.Gives(Tr.list(Ta.zip(ds, ys)), kf)), +r: R.True(Nat.is_lt(0n, q))) -> N.Runs(p, x, n, q, Fl.State{Fa.Args.code(k, ds, xs, m), env, fs}):
  +ty = {L.long.terms(ys, lg) : R.True(Ks.Val.are_terms(ys))}
  +dz = {L.zip.den(ds, vs, R.Cx.env(x), ys, dv, ty) : R.Is(D.Val.den(R.Cx.env(x), L.zip(ds, vs)), Ta.zip(ds, ys))}
  args.runs(ds, xs, k, p, x, n, q, fs, env, vs, m, e, L.list.of(L.zip(ds, vs), R.Cx.env(x), Ta.zip(ds, ys), dz, L.terms.zip(ds, ys, ty)), l,
    env2 => a => at2 => Tr.tree.end(k, c, p, x, n, q, env2, a, fs, kf, L.zip(ds, vs), Ta.zip(ds, ys), t, b, dz, L.long.zip(ds, w, ys, ld, lg), at, h, r, at2))

# The calls of a function
# -----------------------

# the levels from j on are the u values ws
def levels.vals(u: Nat, +ws: Fl.Val, +zs: Cd.Val, +E: D.Env, +env: Fl.Val, +j: Nat, +d: R.Is(D.Val.den(E, ws), zs), +t: R.True(Ks.Val.are_terms(zs)), +l: {Fl.Val.length(ws) == u : Nat}, +h: {Ml.skip(j, env) == ws : Fl.Val}) ->
  {Fl.Atom.vals(env, Fa.Atoms.levels(u, j)) == Some{ws} : Maybe<&2, Fl.Val>}:
  match u:
    case 0n:
      Mv.none.use(ws, zs, E, e => w => {Fl.Atom.vals(env, Nil{}) == Some{e} : Maybe<&2, Fl.Val>}, d, t, l, {==})
    case 1n+(+i):
      Mv.more.use(ws, zs, E, i, e => w => @+h: {Ml.skip(j, env) == e : Fl.Val} -> {Fl.Atom.vals(env, Fa.Atoms.levels(1n+i, j)) == Some{e} : Maybe<&2, Fl.Val>}, d, t, l, a => rest => b => xs => da => dr => ta => tr => lr => h =>
        Ki.p2.use({Fl.Val.at(env, j) == Some{a} : Maybe<&2, Fl.Val>}, {Ml.skip(1n+j, env) == rest : Fl.Val}, {Fl.Atom.vals(env, Fa.Atoms.levels(1n+i, j)) == Some{Fl.Val.con{a, rest}} : Maybe<&2, Fl.Val>}, Ml.skip.at(j, env, a, rest, h),
          x => y => vals.mk(Fl.Val.at(env, j), Fl.Atom.vals(env, Fa.Atoms.levels(i, 1n+j)), a, rest, x, levels.vals(i, rest, xs, E, env, 1n+j, dr, tr, lr, y))))(h)

def same.of(ds: List<&2, Bool>, +env: Fl.Val, +ys: Cd.Val, +E: D.Env, +d: R.Is(D.Val.den(E, env), ys), +t: R.True(Ks.Val.are_terms(ys)), +l: {Fl.Val.length(env) == List.length(&2, Bool, ds) : Nat}) -> Ta.Same(ds, ys):
  match ds:
    case Nil{}:
      Mv.none.use(env, ys, E, e => w => Ta.Same(Nil{}, w), d, t, l, Unit{})
    case Con{+a, +r}:
      Mv.more.use(env, ys, E, List.length(&2, Bool, r), e => w => Ta.Same(Con{a, r}, w), d, t, l, v => rest => y => zs => dv => dr => ty => tr => lr => same.of(r, rest, zs, E, dr, tr, lr))

def some.one(ds: List<&2, Bool>, h: R.True(Nat.is_lt(0n, List.length(&2, Bool, ds)))) -> Sigma<&2, &2, Nat, u => {List.length(&2, Bool, ds) == 1n+u : Nat}>:
  match ds:
    case Con{_, +r}:
      (List.length(&2, Bool, r), {==})
    case Nil{}:
      K.ff(Sigma<&2, &2, Nat, u => {0n == 1n+u : Nat}>, h)

def long.vals(+env: Fl.Val, +ys: Cd.Val, +E: D.Env, +u: Nat, +d: R.Is(D.Val.den(E, env), ys), +t: R.True(Ks.Val.are_terms(ys)), +l: {Fl.Val.length(env) == 1n+u : Nat}) -> R.True(D.Val.is_long(1n, ys)):
  Mv.more.use(env, ys, E, u, e => w => R.True(D.Val.is_long(1n, w)), d, t, l, v => rest => y => zs => dv => dr => ty => tr => lr => K.and.i(Ks.Val.is_term(y), Ks.Val.are_terms(zs), ty, tr))

def entry.run(+k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code, +ds: List<&2, Bool>, +p: Fs.Prog, +x: R.Cx, +n: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, t: Tr.Zero(R.Cx.env(x), k, c), b: N.Below(R.Cx.env(x), False{}, fs, kf), +ys: Cd.Val, +d: R.Is(D.Val.den(R.Cx.env(x), env), ys), at: {D.Tpl.pos(Dr.Def.entry(ds, c), R.Cx.env(x), env, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>},
  +ty: R.True(Ks.Val.are_terms(ys)), +l: {Fl.Val.length(env) == List.length(&2, Bool, ds) : Nat}, s: Sigma<&2, &2, Nat, u => {List.length(&2, Bool, ds) == 1n+u : Nat}>, h: R.Held(x, n, 4n, R.Step.size(R.Cx.at(x, n)))) -> N.Runs(p, x, n, N.Rank.of(Nt.Fn.call(k), Dr.Def.entry(ds, c)), Fl.State{Fa.Args.code(k, ds, Fa.Atoms.levels(List.length(&2, Bool, ds), 0n), List.length(&2, Bool, ds)), env, fs}):
  (+w, ld0) = s
  +ld = {ld0 : {List.length(&2, Bool, ds) == 1n+w : Nat}}
  +e = {Ki.some.inj(Cd.Step, R.Cx.at(x, n), Cd.Step.next{Cd.State{c, Tr.list(Ta.zip(ds, ys)), kf}}, Equal.trans(Maybe<&2, Cd.Step>, Some{R.Cx.at(x, n)}, D.Tpl.pos(Dr.Def.entry(ds, c), R.Cx.env(x), env, kf), Some{Cd.Step.next{Cd.State{c, Tr.list(Ta.zip(ds, ys)), kf}}},
    Equal.sym(Maybe<&2, Cd.Step>, D.Tpl.pos(Dr.Def.entry(ds, c), R.Cx.env(x), env, kf), Some{R.Cx.at(x, n)}, at), Go.pos.ok(ds, c, R.Cx.env(x), env, ys, kf, d, same.of(ds, env, ys, R.Cx.env(x), d, ty, l), ty))) : Tr.At.code(x, n, c, Ta.zip(ds, ys), kf)}
  args.end(k, dead, c, ds, p, x, n, N.Rank.of(Nt.Fn.call(k), Dr.Def.entry(ds, c)), fs, kf, env, Fa.Atoms.levels(List.length(&2, Bool, ds), 0n), env, ys, List.length(&2, Bool, ds), w, t, b, levels.vals(List.length(&2, Bool, ds), env, ys, R.Cx.env(x), env, 0n, d, ty, l, {==}), d,
    long.vals(env, ys, R.Cx.env(x), w, d, ty, Equal.trans(Nat, Fl.Val.length(env), List.length(&2, Bool, ds), 1n+w, l, ld)), ld, l, e, (%e : R.Held(x, n, 4n, R.Step.size(_)); h), {==})

def entry.fits(+k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code, +ds: List<&2, Bool>, +p: Fs.Prog, +x: R.Cx, +n: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, t: Tr.Zero(R.Cx.env(x), k, c), b: N.Below(R.Cx.env(x), False{}, fs, kf), pl: N.Place(D.Fit.terms{}, Dr.Def.entry(ds, c), x, n, env, kf), s: Sigma<&2, &2, Nat, u => {List.length(&2, Bool, ds) == 1n+u : Nat}>, h: R.Held(x, n, 4n, R.Step.size(R.Cx.at(x, n)))) -> N.Runs(p, x, n, N.Rank.of(Nt.Fn.call(k), Dr.Def.entry(ds, c)), Fl.State{Fa.Args.code(k, ds, Fa.Atoms.levels(List.length(&2, Bool, ds), 0n), List.length(&2, Bool, ds)), env, fs}):
  (+at, p1) = pl
  (_, p2) = p1
  (+ys, p3) = p2
  (+d, _) = p3
  +f = {Pl.fits(Dr.Def.entry(ds, c), D.Fit.terms{}, R.Cx.env(x), env, kf, ys, R.Cx.at(x, n), d, at) : R.P2(R.True(Ks.Val.are_terms(ys)), {Fl.Val.length(env) == Dr.Tab.vals(Dr.Tab.args(List.length(&2, Bool, ds))) : Nat})}
  entry.run(k, dead, c, ds, p, x, n, env, fs, kf, t, b, ys, d, at, Ki.fst(R.True(Ks.Val.are_terms(ys)), {Fl.Val.length(env) == Dr.Tab.vals(Dr.Tab.args(List.length(&2, Bool, ds))) : Nat}, f),
    Equal.trans(Nat, Fl.Val.length(env), Dr.Tab.vals(Dr.Tab.args(List.length(&2, Bool, ds))), List.length(&2, Bool, ds), Ki.snd(R.True(Ks.Val.are_terms(ys)), {Fl.Val.length(env) == Dr.Tab.vals(Dr.Tab.args(List.length(&2, Bool, ds))) : Nat}, f),
      Equal.cong(Dr.Tab, Nat, z => Dr.Tab.vals(z), Dr.Tab.args(List.length(&2, Bool, ds)), Dr.Tab{Go.seq(List.length(&2, Bool, ds)), List.length(&2, Bool, ds), List.length(&2, Bool, ds)}, Go.args.tab(List.length(&2, Bool, ds)))), s, h)

def entry.begins(+k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code, +ds: List<&2, Bool>, +p: Fs.Prog, +x: R.Cx, +n: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +E: D.Env, +e: {R.Cx.env(x) == E : D.Env}, tree: S.Fun.tree(E, k, dead, c), one: R.True(Nat.is_lt(0n, List.length(&2, Bool, ds))),
  o: R.P3({D.Spec.at(E, Nt.Fn.call(k)) == Some{R.Call.tpl(Cd.Def.fun{k, dead, c}, E, k)} : Maybe<&2, Dr.Tpl>}, {N.Fn.gives(E, Nt.Fn.call(k)) == False{} : Bool}, {D.Fn.gets(E, Nt.Fn.call(k)) == D.Fit.terms{} : D.Fit}), b: N.Begins(Nt.Fn.call(k), Dr.Def.entry(ds, c), x, n, env, fs, kf)) -> N.Runs(p, x, n, N.Rank.of(Nt.Fn.call(k), Dr.Def.entry(ds, c)), Fl.State{Fa.Args.code(k, ds, Fa.Atoms.levels(List.length(&2, Bool, ds), 0n), List.length(&2, Bool, ds)), env, fs}):
  (_, o1) = o
  (gives, gets) = o1
  (_, b1) = b
  (bl, b2) = b1
  (pl, h) = b2
  +i = {Equal.sym(D.Env, R.Cx.env(x), E, e) : {E == R.Cx.env(x) : D.Env}}
  +g1 = {(%i : {N.Fn.gives(_, Nt.Fn.call(k)) == False{} : Bool}; gives) : {N.Fn.gives(R.Cx.env(x), Nt.Fn.call(k)) == False{} : Bool}}
  +g2 = {(%i : {D.Fn.gets(_, Nt.Fn.call(k)) == D.Fit.terms{} : D.Fit}; gets) : {D.Fn.gets(R.Cx.env(x), Nt.Fn.call(k)) == D.Fit.terms{} : D.Fit}}
  entry.fits(k, dead, c, ds, p, x, n, env, fs, kf, Tr.zero.of(R.Cx.env(x), k, dead, c, (%i : S.Fun.tree(_, k, dead, c); tree)), (%g1 : N.Below(R.Cx.env(x), _, fs, kf); bl), (%g2 : N.Place(_, Dr.Def.entry(ds, c), x, n, env, kf); pl), some.one(ds, one), h)

def S.entry.right(E, k, dead, c, fun, tree, ds, args, one, calls, p):
  %Equal.sym(List<&2, Bool>, Fc.Info.args(D.Info.of(D.Env.book(E), k)), ds, args) : N.Block.right(p, E, Nt.Fn.call(k), Dr.Def.entry(_, c), Fa.Args.code(k, ds, Fa.Atoms.levels(List.length(&2, Bool, ds), 0n), List.length(&2, Bool, ds)))
  x => n => env => fs => kf => e => b => real => entry.begins(k, dead, c, ds, p, x, n, env, fs, kf, E, e, tree, one, calls(k, Cd.Def.fun{k, dead, c}, fun), b)

# The value of a function
# -----------------------

def some.get(ds: List<&2, Bool>, u: Nat, +d: Bool, h: {List.get(&2, Bool, ds, u) == Some{d} : Maybe<&2, Bool>}) -> Sigma<&2, &2, Nat, u => {List.length(&2, Bool, ds) == 1n+u : Nat}>:
  match ds:
    case Con{_, +r}:
      (List.length(&2, Bool, r), {==})
    case Nil{}:
      Ki.none.some(Bool, Sigma<&2, &2, Nat, u => {0n == 1n+u : Nat}>, d, h)

# v: the last argument that the function has now, vs: the u others
def part.run(+k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code, +ds: List<&2, Bool>, +p: Fs.Prog, +x: R.Cx, +n: Nat, +u: Nat, +d: Bool, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, fun: S.Fun.at(R.Cx.env(x), k, dead, c), t: Tr.Zero(R.Cx.env(x), k, c), b: N.Below(R.Cx.env(x), False{}, fs, kf), +g: {List.get(&2, Bool, ds, u) == Some{d} : Maybe<&2, Bool>},
  +v: Fl.Val, +vs: Fl.Val, +y: Cd.Val, +zs: Cd.Val, +dv: R.Is(D.Val.den(R.Cx.env(x), v), y), +dr: R.Is(D.Val.den(R.Cx.env(x), vs), zs), +ty: R.True(Ks.Val.is_term(y)), +tr: R.True(Ks.Val.are_terms(zs)), +lr: {Fl.Val.length(vs) == u : Nat}, s: Sigma<&2, &2, Nat, u => {List.length(&2, Bool, ds) == 1n+u : Nat}>,
  at: {D.Tpl.pos(Dr.Def.part(k, d, u, ds), R.Cx.env(x), Fl.Val.con{v, vs}, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>}, h: R.Held(x, n, 4n, D.Tpl.words(Dr.Def.part(k, d, u, ds), R.Cx.env(x), Fl.Val.con{v, vs}, kf))) -> N.Runs(p, x, n, N.Rank.of(Nt.Fn.value(k, u), Dr.Def.part(k, d, u, ds)), Fl.State{Fa.Val.code(False{}, k, u, ds), Fl.Val.con{v, vs}, fs}):
  (+w, ld0) = s
  +ld = {ld0 : {List.length(&2, Bool, ds) == 1n+w : Nat}}
  +lo = {Ml.long.of(u, vs, zs, R.Cx.env(x), dr, tr, lr) : Nf.Long(u, zs)}
  +dy = {Sy.con.mk(D.Val.den(R.Cx.env(x), v), D.Val.den(R.Cx.env(x), vs), y, zs, dv, dr) : R.Is(D.Val.den(R.Cx.env(x), Fl.Val.con{v, vs}), Cd.Val.con{y, zs})}
  +l1 = {Equal.cong(Nat, Nat, m => 1n+m, Fl.Val.length(vs), u, lr) : {Fl.Val.length(Fl.Val.con{v, vs}) == 1n+u : Nat}}
  +z = {Ml.zip.last(ds, u, zs, y, d, lo, g) : {Ml.list(ds, d, y, zs) == Ta.zip(ds, Cd.Val.snoc(zs, y)) : Cd.Val}}
  +e = {(%z : Tr.At.code(x, n, c, _, kf);
      Ki.some.inj(Cd.Step, R.Cx.at(x, n), Cd.Step.next{Cd.State{c, Tr.list(Ml.list(ds, d, y, zs)), kf}}, Equal.trans(Maybe<&2, Cd.Step>, Some{R.Cx.at(x, n)}, D.Tpl.pos(Dr.Def.part(k, d, u, ds), R.Cx.env(x), Fl.Val.con{v, vs}, kf), Some{Cd.Step.next{Cd.State{c, Tr.list(Ml.list(ds, d, y, zs)), kf}}}, Equal.sym(Maybe<&2, Cd.Step>, D.Tpl.pos(Dr.Def.part(k, d, u, ds), R.Cx.env(x), Fl.Val.con{v, vs}, kf), Some{R.Cx.at(x, n)}, at),
        (%fun : {D.Tpl.pos(Dr.Def.part(k, d, u, ds), R.Cx.env(x), Fl.Val.con{v, vs}, kf) == Some{Cd.Step.call(_, Ml.list(ds, d, y, zs), kf)} : Maybe<&2, Cd.Step>}; Ml.part.pos(ds, k, d, u, R.Cx.env(x), Fl.Val.con{v, vs}, y, zs, kf, dy, lo, K.and.i(Ks.Val.is_term(y), Ks.Val.are_terms(zs), ty, tr), l1))))) : Tr.At.code(x, n, c, Ta.zip(ds, Cd.Val.snoc(zs, y)), kf)}
  +h2 = {(%z : R.Held(x, n, 4n, R.Gives(Tr.list(_), kf)); (%Ml.part.words(ds, k, d, u, R.Cx.env(x), Fl.Val.con{v, vs}, y, zs, kf, dy, lo) : R.Held(x, n, 4n, _); h)) : R.Held(x, n, 4n, R.Gives(Tr.list(Ta.zip(ds, Cd.Val.snoc(zs, y))), kf))}
  args.end(k, dead, c, ds, p, x, n, N.Rank.of(Nt.Fn.value(k, u), Dr.Def.part(k, d, u, ds)), fs, kf, Fl.Val.con{v, vs}, Fa.Vals.atoms(u), Fl.Val.snoc(vs, v), Cd.Val.snoc(zs, y), 1n+u, w, t, b, Ml.atoms.last(u, vs, zs, R.Cx.env(x), Fl.Val.con{v, vs}, v, 1n, dr, tr, lr, {==}, {==}), Ml.den.last(u, vs, zs, v, y, R.Cx.env(x), dr, tr, lr, dv),
    L.long.snoc(zs, y, Ml.terms.last(u, zs, y, lo, tr, ty)), ld, l1, e, h2, {==})

def part.fits(+k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code, +ds: List<&2, Bool>, +p: Fs.Prog, +x: R.Cx, +n: Nat, +u: Nat, +d: Bool, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +fun: S.Fun.at(R.Cx.env(x), k, dead, c), +t: Tr.Zero(R.Cx.env(x), k, c), +b: N.Below(R.Cx.env(x), False{}, fs, kf), +g: {List.get(&2, Bool, ds, u) == Some{d} : Maybe<&2, Bool>}, pl: N.Place(D.Fit.terms{}, Dr.Def.part(k, d, u, ds), x, n, env, kf)) -> N.Runs(p, x, n, N.Rank.of(Nt.Fn.value(k, u), Dr.Def.part(k, d, u, ds)), Fl.State{Fa.Val.code(False{}, k, u, ds), env, fs}):
  (+at, p1) = pl
  (h, p2) = p1
  (+ys, p3) = p2
  (+dy, _) = p3
  +f = {Pl.fits(Dr.Def.part(k, d, u, ds), D.Fit.terms{}, R.Cx.env(x), env, kf, ys, R.Cx.at(x, n), dy, at) : R.P2(R.True(Ks.Val.are_terms(ys)), {Fl.Val.length(env) == Dr.Tab.vals(Dr.Tab.args(1n+u)) : Nat})}
  Mv.more.use(env, ys, R.Cx.env(x), u, e => w => @at: {D.Tpl.pos(Dr.Def.part(k, d, u, ds), R.Cx.env(x), e, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>} -> @h: R.Held(x, n, 4n, D.Tpl.words(Dr.Def.part(k, d, u, ds), R.Cx.env(x), e, kf)) -> N.Runs(p, x, n, N.Rank.of(Nt.Fn.value(k, u), Dr.Def.part(k, d, u, ds)), Fl.State{Fa.Val.code(False{}, k, u, ds), e, fs}), dy,
    Ki.fst(R.True(Ks.Val.are_terms(ys)), {Fl.Val.length(env) == Dr.Tab.vals(Dr.Tab.args(1n+u)) : Nat}, f),
    Equal.trans(Nat, Fl.Val.length(env), Dr.Tab.vals(Dr.Tab.args(1n+u)), 1n+u, Ki.snd(R.True(Ks.Val.are_terms(ys)), {Fl.Val.length(env) == Dr.Tab.vals(Dr.Tab.args(1n+u)) : Nat}, f), Equal.cong(Dr.Tab, Nat, z => Dr.Tab.vals(z), Dr.Tab.args(1n+u), Ml.tab(u), Go.args.tab(1n+u))),
    v => vs => y => zs => dv => dr => ty => tr => lr => at => h => part.run(k, dead, c, ds, p, x, n, u, d, fs, kf, fun, t, b, g, v, vs, y, zs, dv, dr, ty, tr, lr, some.get(ds, u, d, g), at, h))(at, h)

def part.begins(+k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code, +ds: List<&2, Bool>, +p: Fs.Prog, +x: R.Cx, +n: Nat, +u: Nat, +d: Bool, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +E: D.Env, +e: {R.Cx.env(x) == E : D.Env}, fun: S.Fun.at(E, k, dead, c), tree: S.Fun.tree(E, k, dead, c), g: {List.get(&2, Bool, ds, u) == Some{d} : Maybe<&2, Bool>},
  b: N.Begins(Nt.Fn.value(k, u), Dr.Def.part(k, d, u, ds), x, n, env, fs, kf)) -> N.Runs(p, x, n, N.Rank.of(Nt.Fn.value(k, u), Dr.Def.part(k, d, u, ds)), Fl.State{Fa.Val.code(False{}, k, u, ds), env, fs}):
  (spec, b1) = b
  (bl, b2) = b1
  (pl, _) = b2
  +i = {Equal.sym(D.Env, R.Cx.env(x), E, e) : {E == R.Cx.env(x) : D.Env}}
  part.fits(k, dead, c, ds, p, x, n, u, d, env, fs, kf, (%i : S.Fun.at(_, k, dead, c); fun), Tr.zero.of(R.Cx.env(x), k, dead, c, (%i : S.Fun.tree(_, k, dead, c); tree)), (%Sa.gives.fun(R.Cx.env(x), Nt.Fn.value(k, u), Dr.Def.part(k, d, u, ds), d, spec, {==}) : N.Below(R.Cx.env(x), _, fs, kf); bl), g,
    (%Ml.gets.value(R.Cx.env(x), k, u) : N.Place(_, Dr.Def.part(k, d, u, ds), x, n, env, kf); pl))

def S.part.right(E, k, dead, c, fun, tree, ds, args, u, d, next, more, p):
  x => n => env => fs => kf => e => b => real => part.begins(k, dead, c, ds, p, x, n, u, d, env, fs, kf, E, e, fun, tree, next, b)
