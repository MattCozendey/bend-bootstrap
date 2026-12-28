# selection: the words of a list of atoms, and new cells
# ======================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_good.bend as Sg
import ./sim_env.bend as Se
import ./sim_pt.bend as Sp
import ./sim_end.bend as Sn
import ./sim_test.bend as St
import ./sim_call.bend as Sc

# Points
# ------

def at.live(-x: Ss.Fix, -a: Nat, -env: Sl.Env, -k: Nt.Exp, -m: Nat, -ls: List<&2, Nt.Wd>, -h: Ss.Here, -e: Fl.Val, -fs: List<&2, Fl.Frame>, at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, a)) -> Ss.Here.live(x, h):
  match at:
    case Tuple{live, _}:
      live

def at.good(-x: Ss.Fix, -a: Nat, -env: Sl.Env, -k: Nt.Exp, -m: Nat, -ls: List<&2, Nt.Wd>, -h: Ss.Here, -e: Fl.Val, -fs: List<&2, Fl.Frame>, at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, a)) -> Ss.T(Re.Val.is_good(e, Re.Place.held{})):
  match at:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{ge, _}}}}}}:
      ge

def at.top(-x: Ss.Fix, -a: Nat, -env: Sl.Env, -k: Nt.Exp, -m: Nat, -ls: List<&2, Nt.Wd>, -h: Ss.Here, -e: Fl.Val, -fs: List<&2, Fl.Frame>, at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, a)) -> Ss.T(Re.Frames.are_good(fs)):
  match at:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, gs}}}}}}:
      gs

def sum.le(+a: Nat, +c: Nat, +b: Nat) -> Gc.Le(Nat.add(a, b), Nat.add(Nat.add(a, c), b)):
  %Equal.sym(Nat, Nat.add(Nat.add(a, c), b), Nat.add(a, Nat.add(c, b)), K.add.assoc(a, c, b)) : Gc.Le(Nat.add(a, b), _)
  K.le.mono(a, b, Nat.add(c, b), Sh.le.up(c, b))

def room.of(r: Gc.Regs, +a: Nat, +c: Nat, room: Gc.Regs.room(r, Nat.add(a, c))) -> Gc.Regs.room(r, a):
  match r:
    case Gc.Regs{+hp, +lim, _, _, _, _, _, _}:
      K.le.trans(Nat.add(a, hp), Nat.add(Nat.add(a, c), hp), lim, sum.le(a, c, hp), room)

# room for a words and c more is room for a words
def at.tight(+x: Ss.Fix, +a: Nat, -env: Sl.Env, -k: Nt.Exp, -m: Nat, -ls: List<&2, Nt.Wd>, h: Ss.Here, -e: Fl.Val, -fs: List<&2, Fl.Frame>, at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, a)) -> Ss.Here.tight(x, h):
  match h at:
    case Ss.Here{_, +r, _, _, _} Tuple{live, Tuple{room, _}}:
      (live, room.of(r, 0n, a, room))

def at.room(-x: Ss.Fix, a: Nat, +c: Nat, -env: Sl.Env, -k: Nt.Exp, -m: Nat, -ls: List<&2, Nt.Wd>, h: Ss.Here, -e: Fl.Val, -fs: List<&2, Fl.Frame>, at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(a, c)), some: Ss.T(Nat.is_lt(0n, a))) -> Ss.Here.room(h, a):
  match a h at:
    case 1n+(+p) Ss.Here{_, +r, _, _, _} Tuple{_, Tuple{room, _}}:
      room.of(r, 1n+p, c, room)
    case 0n +h0 _:
      K.ff(Ss.Here.room(h0, 0n), some)

# a code goes on with the value v in a new local, after at most a new words
def bind.point(+x: Ss.Fix, +n: Nat, +d: Fl.Code, +a: Nat, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(a, room)), +v: Fl.Val, +i: Ss.Here, live: Ss.Here.live(x, i), after: Ss.Here.after(a, h, i), +w: Nt.Wd,
  +holds: Ss.Here.holds(i, Re.Tree.of(v), w), good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Sn.Sim(x, n, d, Sp.Pt{Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m, Nt.Wds.snoc(ls, w), i, Fl.Val.snoc(e, v), fs}):
  +p0 = {Sp.Pt{env, k, m, ls, h, e, fs} : Sp.Pt}
  +p1 = Sp.Pt.local(p0, w, i)
  ih(Sp.Pt.value(p1, Nt.Exp.loc{m}, v), Sp.at.value(x, room, p1, Sp.at.local(x, a, room, p0, at, w, i, live, after), Nt.Exp.loc{m}, v, Sp.at.last(x, Nat.add(a, room), p0, at, w, i, Re.Tree.of(v), holds), good))

# New cells
# ---------

# what follows a new cell of the kind t with the words ws, which hold the trees zs
def Made.go(+x: Ss.Fix, +a: Nat, +h: Ss.Here, +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, -g: Nt.Wd -> Ss.Here -> Type) -> Type:
  @+w: Nt.Wd -> @+i: Ss.Here -> Ss.Here.live(x, i) -> Ss.Here.after(a, h, i) -> Ss.Here.holds(i, Gc.Tree.cell{t, Nt.Cell.is_data(t, ws), zs}, w) -> g(w, i)

def cell.use(-x: Ss.Fix, -y: Nat, -k: Nat, +n: Nat, -s: Fl.Step, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +ws: List<&2, Nt.Wd>, -zs: Gc.Tree,
  exps: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, made: Sh.Made.here(x, h, t, ws, zs),
  go: @+w: Nt.Wd -> @+i: Ss.Here -> Ss.Here.live(x, i) -> Ss.Here.after(List.length(&2, Nt.Wd, ws), h, i) -> Ss.Here.holds(i, Gc.Tree.cell{t, Nt.Cell.is_data(t, ws), zs}, w) ->
    Ss.Ends(x, y, k, n, s, Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), Ss.Here.state(i), fs))) -> Ss.Ends(x, y, k, n, s, Nt.Ins.run(n, Nt.Ins.cell{t, es, c}, ls, Ss.Here.state(h), fs)):
  match made:
    case Tuple{+w, Tuple{+i, Tuple{g, Tuple{live, Tuple{after, holds}}}}}:
      St.ends.same(x, y, k, n, s, Nt.Ins.run(n, Nt.Ins.cell{t, es, c}, ls, Ss.Here.state(h), fs), Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), Ss.Here.state(i), fs), Sr.run.cell(n, t, es, c, ls, Ss.Here.state(h), fs, ws, w, Ss.Here.state(i), exps, g), go(w, i, live, after, holds))

# Lists of atoms
# --------------

def Words(+h: Ss.Here, +ls: List<&2, Nt.Wd>, +es: List<&2, Nt.Exp>, +vs: Fl.Val, +ws: List<&2, Nt.Wd>) -> Data:
  Gc.And({Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, Ss.Here.all(h, Re.Val.tree(vs, True{}), ws))

# the words of the atoms as, whose values are vs
def Atoms.word(p: Sp.Pt, +as: List<&2, Fl.Atom>, +vs: Fl.Val) -> Data:
  match p:
    case Sp.Pt{env, _, _, +ls, +h, _, _}:
      Gc.And(Ss.T(Re.Val.is_good(vs, Re.Place.held{})), Hp.Ex(List<&2, Nt.Wd>, ws => Words(h, ls, Sl.Atom.exps(env, as), vs, ws)))

def Vals.con(+a: Maybe<&2, Fl.Val>, +b: Maybe<&2, Fl.Val>, +vs: Fl.Val) -> Data:
  Hp.Ex(Fl.Val, u => Hp.Ex(Fl.Val, us => Gc.And({a == Some{u} : Maybe<&2, Fl.Val>}, Gc.And({b == Some{us} : Maybe<&2, Fl.Val>}, {Fl.Val.con{u, us} == vs : Fl.Val}))))

def vals.con(a: Maybe<&2, Fl.Val>, b: Maybe<&2, Fl.Val>, +vs: Fl.Val, e: {Fl.Atom.vals.con(a, b) == Some{vs} : Maybe<&2, Fl.Val>}) -> Vals.con(a, b, vs):
  match a b:
    case Some{+u} Some{+us}:
      (u, (us, ({==}, ({==}, K.some.inj(Fl.Val, Fl.Val.con{u, us}, vs, e)))))
    case Some{+u} None{}:
      K.none.some(Fl.Val, Vals.con(Some{u}, None{}, vs), vs, e)
    case None{} +b0:
      K.none.some(Fl.Val, Vals.con(None{}, b0, vs), vs, e)

def words.nil(+p: Sp.Pt) -> Atoms.word(p, Nil{}, Fl.Val.nil{}):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, Ss.Here{+ms, +r, +g, +new, +old}, +e, +fs}:
      ({==}, (Nil{}, (Sc.exps.nil(Ss.Here{ms, r, g, new, old}, ls), Unit{})))

def all.con(h: Ss.Here, +z: Gc.Tree, +zs: Gc.Tree, +w: Nt.Wd, +ws: List<&2, Nt.Wd>, a: Ss.Here.holds(h, z, w), b: Ss.Here.all(h, zs, ws)) -> Ss.Here.all(h, Gc.Tree.con{z, zs}, Con{w, ws}):
  match h:
    case Ss.Here{_, _, _, _, _}:
      (a, b)

def words.con(p: Sp.Pt, +a: Fl.Atom, +rest: List<&2, Fl.Atom>, +u: Fl.Val, +us: Fl.Val, one: Sn.Atom.word(p, a, u), more: Atoms.word(p, rest, us)) -> Atoms.word(p, Con{a, rest}, Fl.Val.con{u, us}):
  match p one more:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs} Tuple{Tuple{+w, Tuple{g, holds}}, good} Tuple{goods, Tuple{+ws, Tuple{gs, all}}}:
      (K.and.i(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(us, Re.Place.held{}), good, goods),
        (Con{w, ws}, (Sc.exps.con(h, Sl.Atom.exp(env, a), Sl.Atom.exps(env, rest), ls, w, ws, g, gs), all.con(h, Re.Tree.of(u), Re.Val.tree(us, True{}), w, ws, holds, all))))

def atoms.con(+p: Sp.Pt, +a: Fl.Atom, +rest: List<&2, Fl.Atom>, +vs: Fl.Val, i: Vals.con(Fl.Atom.val(Sp.Pt.e(p), a), Fl.Atom.vals(Sp.Pt.e(p), rest), vs),
  one: @+u: Fl.Val -> {Fl.Atom.val(Sp.Pt.e(p), a) == Some{u} : Maybe<&2, Fl.Val>} -> Sn.Atom.word(p, a, u), more: @+us: Fl.Val -> {Fl.Atom.vals(Sp.Pt.e(p), rest) == Some{us} : Maybe<&2, Fl.Val>} -> Atoms.word(p, rest, us)) -> Atoms.word(p, Con{a, rest}, vs):
  match i:
    case Tuple{+u, Tuple{+us, Tuple{e1, Tuple{e2, e3}}}}:
      %e3 : Atoms.word(p, Con{a, rest}, _)
      words.con(p, a, rest, u, us, one(u, e1), more(us, e2))

def atoms.word(as: List<&2, Fl.Atom>, +p: Sp.Pt, +x: Ss.Fix, +fine: Ss.Fix.fine(x), -room: Nat, +at: Sp.At(x, p, room), +fits: Ss.T(Fl.Atoms.fit(as)), +vs: Fl.Val, e: {Fl.Atom.vals(Sp.Pt.e(p), as) == Some{vs} : Maybe<&2, Fl.Val>}) -> Atoms.word(p, as, vs):
  match as:
    case Nil{}:
      %K.some.inj(Fl.Val, Fl.Val.nil{}, vs, e) : Atoms.word(p, Nil{}, _)
      words.nil(p)
    case Con{+a, +rest}:
      atoms.con(p, a, rest, vs, vals.con(Fl.Atom.val(Sp.Pt.e(p), a), Fl.Atom.vals(Sp.Pt.e(p), rest), vs, e),
        +u => e1 => Sn.atom.word(a, p, x, fine, room, at, K.and.l(Fl.Atom.fits(a), Fl.Atoms.fit(rest), fits), u, e1),
        +us => e2 => atoms.word(rest, p, x, fine, room, at, K.and.r(Fl.Atom.fits(a), Fl.Atoms.fit(rest), fits), us, e2))

# their number
def exps.length(as: List<&2, Fl.Atom>, +env: Sl.Env) -> {List.length(&2, Nt.Exp, Sl.Atom.exps(env, as)) == List.length(&2, Fl.Atom, as) : Nat}:
  match as:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)), List.length(&2, Fl.Atom, rest), exps.length(rest, env))

def vals.length.of(+a: Maybe<&2, Fl.Val>, +b: Maybe<&2, Fl.Val>, +vs: Fl.Val, +n: Nat, i: Vals.con(a, b, vs), more: @+us: Fl.Val -> {b == Some{us} : Maybe<&2, Fl.Val>} -> {Fl.Val.length(us) == n : Nat}) -> {Fl.Val.length(vs) == 1n+n : Nat}:
  match i:
    case Tuple{+u, Tuple{+us, Tuple{_, Tuple{e2, e3}}}}:
      %e3 : {Fl.Val.length(_) == 1n+n : Nat}
      Equal.cong(Nat, Nat, m => 1n+m, Fl.Val.length(us), n, more(us, e2))

def vals.length(as: List<&2, Fl.Atom>, +e: Fl.Val, +vs: Fl.Val, h: {Fl.Atom.vals(e, as) == Some{vs} : Maybe<&2, Fl.Val>}) -> {Fl.Val.length(vs) == List.length(&2, Fl.Atom, as) : Nat}:
  match as:
    case Nil{}:
      %K.some.inj(Fl.Val, Fl.Val.nil{}, vs, h) : {Fl.Val.length(_) == 0n : Nat}
      {==}
    case Con{+a, +rest}:
      vals.length.of(Fl.Atom.val(e, a), Fl.Atom.vals(e, rest), vs, List.length(&2, Fl.Atom, rest), vals.con(Fl.Atom.val(e, a), Fl.Atom.vals(e, rest), vs, h), +us => e2 => vals.length(rest, e, us, e2))

# the words that hold the trees of the list vs are as many
def all.length.of(vs: Fl.Val, ws: List<&2, Nt.Wd>, +ms: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), all: Ah.Holds.all(Re.Val.tree(vs, True{}), ms, new, old, ws)) -> {List.length(&2, Nt.Wd, ws) == Fl.Val.length(vs) : Nat}:
  match vs ws all:
    case Fl.Val.con{+a, +b} Con{_, +more} Tuple{_, r}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Nt.Wd, more), Fl.Val.length(b), all.length.of(b, more, ms, new, old, K.and.r(Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.held{}), good), r))
    case Fl.Val.nil{} Nil{} _:
      {==}
    case Fl.Val.con{+a, +b} Nil{} r:
      Empty.absurd({0n == 1n+Fl.Val.length(b) : Nat}, r)
    case Fl.Val.nil{} Con{+w, +more} r:
      Empty.absurd({1n+List.length(&2, Nt.Wd, more) == 0n : Nat}, r)
    case Fl.Val.lab{+k1} +ws0 _:
      K.ff({List.length(&2, Nt.Wd, ws0) == Fl.Val.length(Fl.Val.lab{k1}) : Nat}, good)
    case Fl.Val.rfl{} +ws0 _:
      K.ff({List.length(&2, Nt.Wd, ws0) == Fl.Val.length(Fl.Val.rfl{}) : Nat}, good)
    case Fl.Val.opq{} +ws0 _:
      K.ff({List.length(&2, Nt.Wd, ws0) == Fl.Val.length(Fl.Val.opq{}) : Nat}, good)
    case Fl.Val.tup{+q1, +a1, +b1} +ws0 _:
      K.ff({List.length(&2, Nt.Wd, ws0) == Fl.Val.length(Fl.Val.tup{q1, a1, b1}) : Nat}, good)
    case Fl.Val.ctor{+k1, +vs1} +ws0 _:
      K.ff({List.length(&2, Nt.Wd, ws0) == Fl.Val.length(Fl.Val.ctor{k1, vs1}) : Nat}, good)
    case Fl.Val.nat{+n1} +ws0 _:
      K.ff({List.length(&2, Nt.Wd, ws0) == Fl.Val.length(Fl.Val.nat{n1}) : Nat}, good)
    case Fl.Val.u32{+u1} +ws0 _:
      K.ff({List.length(&2, Nt.Wd, ws0) == Fl.Val.length(Fl.Val.u32{u1}) : Nat}, good)
    case Fl.Val.word{+n1, +w1} +ws0 _:
      K.ff({List.length(&2, Nt.Wd, ws0) == Fl.Val.length(Fl.Val.word{n1, w1}) : Nat}, good)
    case Fl.Val.odd{+k1} +ws0 _:
      K.ff({List.length(&2, Nt.Wd, ws0) == Fl.Val.length(Fl.Val.odd{k1}) : Nat}, good)
    case Fl.Val.fun{+f1, +vs1} +ws0 _:
      K.ff({List.length(&2, Nt.Wd, ws0) == Fl.Val.length(Fl.Val.fun{f1, vs1}) : Nat}, good)
    case Fl.Val.exp{+f1, +vs1} +ws0 _:
      K.ff({List.length(&2, Nt.Wd, ws0) == Fl.Val.length(Fl.Val.exp{f1, vs1}) : Nat}, good)

def all.length(h: Ss.Here, +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), all: Ss.Here.all(h, Re.Val.tree(vs, True{}), ws)) -> {List.length(&2, Nt.Wd, ws) == Fl.Val.length(vs) : Nat}:
  match h:
    case Ss.Here{+ms, _, _, +new, +old}:
      all.length.of(vs, ws, ms, new, old, good, all)

# terms as the fields of a constructor
def fields.pair(+u: Fl.Val, +us: Fl.Val, +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, us}, Re.Place.held{})), +term: Ss.T(Fl.Val.is_term(u)), more: Ss.T(Re.Val.is_good(us, Re.Place.held{})) -> Ss.T(Re.Val.is_good(us, Re.Place.fields{}))) -> Ss.T(Re.Val.is_good(Fl.Val.con{u, us}, Re.Place.fields{})):
  K.and.i(Fl.Val.is_term(u) && Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(us, Re.Place.fields{}), K.and.i(Fl.Val.is_term(u), Re.Val.is_good(u, Re.Place.value{}), term, K.and.l(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(us, Re.Place.held{}), good)),
    more(K.and.r(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(us, Re.Place.held{}), good)))

def fields.con(+u: Fl.Val, +us: Fl.Val, +vs: Fl.Val, +e: {Fl.Val.con{u, us} == vs : Fl.Val}, good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +term: Ss.T(Fl.Val.is_term(u)), more: Ss.T(Re.Val.is_good(us, Re.Place.held{})) -> Ss.T(Re.Val.is_good(us, Re.Place.fields{}))) ->
  Ss.T(Re.Val.is_good(vs, Re.Place.fields{})):
  %e : Ss.T(Re.Val.is_good(_, Re.Place.fields{}))
  fields.pair(u, us, (%Equal.sym(Fl.Val, Fl.Val.con{u, us}, vs, e) : Ss.T(Re.Val.is_good(_, Re.Place.held{})); good), term, more)

def vals.fields.of(+a: Maybe<&2, Fl.Val>, +b: Maybe<&2, Fl.Val>, +vs: Fl.Val, i: Vals.con(a, b, vs), +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +term: Ss.T(Fl.Val.is_term(Maybe.default(&2, Fl.Val, a, Fl.Val.nil{}))),
  more: @+us: Fl.Val -> {b == Some{us} : Maybe<&2, Fl.Val>} -> Ss.T(Re.Val.is_good(us, Re.Place.held{})) -> Ss.T(Re.Val.is_good(us, Re.Place.fields{}))) -> Ss.T(Re.Val.is_good(vs, Re.Place.fields{})):
  match i:
    case Tuple{+u, Tuple{+us, Tuple{e1, Tuple{e2, e3}}}}:
      fields.con(u, us, vs, e3, good, (%e1 : Ss.T(Fl.Val.is_term(Maybe.default(&2, Fl.Val, _, Fl.Val.nil{}))); term), +g => more(us, e2, g))

def vals.fields(as: List<&2, Fl.Atom>, +e: Fl.Val, +vs: Fl.Val, h: {Fl.Atom.vals(e, as) == Some{vs} : Maybe<&2, Fl.Val>}, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +terms: Ss.T(Fl.Atoms.are_terms(e, as))) -> Ss.T(Re.Val.is_good(vs, Re.Place.fields{})):
  match as:
    case Nil{}:
      %K.some.inj(Fl.Val, Fl.Val.nil{}, vs, h) : Ss.T(Re.Val.is_good(_, Re.Place.fields{}))
      {==}
    case Con{+a, +rest}:
      vals.fields.of(Fl.Atom.val(e, a), Fl.Atom.vals(e, rest), vs, vals.con(Fl.Atom.val(e, a), Fl.Atom.vals(e, rest), vs, h), good, K.and.l(Fl.Atom.is_term(e, a), Fl.Atoms.are_terms(e, rest), terms),
        +us => e2 => +g => vals.fields(rest, e, us, e2, g, K.and.r(Fl.Atom.is_term(e, a), Fl.Atoms.are_terms(e, rest), terms)))

# Data
# ----

def word.data.of(+v: Fl.Val, +w: Nt.Wd, term: Ss.T(Fl.Val.is_term(v)), good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), i: Hp.Ex(Sv.Ad, a => {w == Sv.Tree.word(Re.Tree.of(v), a) : Nt.Wd})) -> {Nt.Wd.is_data(w) == Fl.Val.is_data(v) : Bool}:
  match i:
    case Tuple{+a, e}:
      %Equal.sym(Nt.Wd, w, Sv.Tree.word(Re.Tree.of(v), a), e) : {Nt.Wd.is_data(_) == Fl.Val.is_data(v) : Bool}
      Sv.word.data(v, a, term, good)

# the word of a value is Data as the value is
def word.is_data(+v: Fl.Val, +w: Nt.Wd, +h: Ss.Here, term: Ss.T(Fl.Val.is_term(v)), good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), holds: Ss.Here.holds(h, Re.Tree.of(v), w)) -> {Nt.Wd.is_data(w) == Fl.Val.is_data(v) : Bool}:
  word.data.of(v, w, term, good, Sv.tree.word(Re.Tree.of(v), h, w, Sp.tree.value(v), holds))

def and.eq(+a: Bool, +b: Bool, +c: Bool, +d: Bool, e: {a == b : Bool}, g: {c == d : Bool}) -> {Bool.and(a, c) == Bool.and(b, d) : Bool}:
  %Equal.sym(Bool, a, b, e) : {Bool.and(_, c) == Bool.and(b, d) : Bool}
  %Equal.sym(Bool, c, d, g) : {Bool.and(b, _) == Bool.and(b, d) : Bool}
  {==}

def all.data.of(vs: Fl.Val, ws: List<&2, Nt.Wd>, +ms: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), all: Ah.Holds.all(Re.Val.tree(vs, True{}), ms, new, old, ws)) ->
  {Nt.Wd.all_data(ws) == Fl.Val.is_data.go(vs, True{}) : Bool}:
  match vs ws all:
    case Fl.Val.con{+a, +b} Con{+w, +more} Tuple{one, rest}:
      and.eq(Nt.Wd.is_data(w), Fl.Val.is_data(a), Nt.Wd.all_data(more), Fl.Val.is_data.go(b, True{}),
        word.is_data(a, w, Ss.Here{ms, r, g, new, old}, K.and.l(Fl.Val.is_term(a), Re.Val.is_good(a, Re.Place.value{}), K.and.l(Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.fields{}), good)),
          K.and.r(Fl.Val.is_term(a), Re.Val.is_good(a, Re.Place.value{}), K.and.l(Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.fields{}), good)), one),
        all.data.of(b, more, ms, r, g, new, old, K.and.r(Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.fields{}), good), rest))
    case Fl.Val.nil{} Nil{} _:
      {==}
    case Fl.Val.con{+a, +b} Nil{} r0:
      Empty.absurd({True{} == Fl.Val.is_data.go(Fl.Val.con{a, b}, True{}) : Bool}, r0)
    case Fl.Val.nil{} Con{+w, +more} r0:
      Empty.absurd({Nt.Wd.all_data(Con{w, more}) == True{} : Bool}, r0)
    case Fl.Val.lab{+k1} +ws0 _:
      K.ff({Nt.Wd.all_data(ws0) == Fl.Val.is_data.go(Fl.Val.lab{k1}, True{}) : Bool}, good)
    case Fl.Val.rfl{} +ws0 _:
      K.ff({Nt.Wd.all_data(ws0) == Fl.Val.is_data.go(Fl.Val.rfl{}, True{}) : Bool}, good)
    case Fl.Val.opq{} +ws0 _:
      K.ff({Nt.Wd.all_data(ws0) == Fl.Val.is_data.go(Fl.Val.opq{}, True{}) : Bool}, good)
    case Fl.Val.tup{+q1, +a1, +b1} +ws0 _:
      K.ff({Nt.Wd.all_data(ws0) == Fl.Val.is_data.go(Fl.Val.tup{q1, a1, b1}, True{}) : Bool}, good)
    case Fl.Val.ctor{+k1, +vs1} +ws0 _:
      K.ff({Nt.Wd.all_data(ws0) == Fl.Val.is_data.go(Fl.Val.ctor{k1, vs1}, True{}) : Bool}, good)
    case Fl.Val.nat{+n1} +ws0 _:
      K.ff({Nt.Wd.all_data(ws0) == Fl.Val.is_data.go(Fl.Val.nat{n1}, True{}) : Bool}, good)
    case Fl.Val.u32{+u1} +ws0 _:
      K.ff({Nt.Wd.all_data(ws0) == Fl.Val.is_data.go(Fl.Val.u32{u1}, True{}) : Bool}, good)
    case Fl.Val.word{+n1, +w1} +ws0 _:
      K.ff({Nt.Wd.all_data(ws0) == Fl.Val.is_data.go(Fl.Val.word{n1, w1}, True{}) : Bool}, good)
    case Fl.Val.odd{+k1} +ws0 _:
      K.ff({Nt.Wd.all_data(ws0) == Fl.Val.is_data.go(Fl.Val.odd{k1}, True{}) : Bool}, good)
    case Fl.Val.fun{+f1, +vs1} +ws0 _:
      K.ff({Nt.Wd.all_data(ws0) == Fl.Val.is_data.go(Fl.Val.fun{f1, vs1}, True{}) : Bool}, good)
    case Fl.Val.exp{+f1, +vs1} +ws0 _:
      K.ff({Nt.Wd.all_data(ws0) == Fl.Val.is_data.go(Fl.Val.exp{f1, vs1}, True{}) : Bool}, good)

def all.data(h: Ss.Here, +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), all: Ss.Here.all(h, Re.Val.tree(vs, True{}), ws)) -> {Nt.Wd.all_data(ws) == Fl.Val.is_data.go(vs, True{}) : Bool}:
  match h:
    case Ss.Here{+ms, +r, +g, +new, +old}:
      all.data.of(vs, ws, ms, r, g, new, old, good, all)

# the cell of a pair is Data as the pair is
def and.true(b: Bool) -> {Bool.and(b, True{}) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def pair.words(q1: Bk.Quan, +w: Nt.Wd, +y: Nt.Wd) -> {Nt.Cell.is_data(Nt.Cell.pair{q1}, [w, y]) == Bool.and(Bool.or(Cd.Quan.is_dead(q1), Nt.Wd.is_data(w)), Nt.Wd.is_data(y)) : Bool}:
  match q1:
    case Bk.Quan.Q0{}:
      and.true(Nt.Wd.is_data(y))
    case Bk.Quan.Q1{}:
      Equal.cong(Bool, Bool, b => Bool.and(Nt.Wd.is_data(w), b), Bool.and(Nt.Wd.is_data(y), True{}), Nt.Wd.is_data(y), and.true(Nt.Wd.is_data(y)))
    case Bk.Quan.Q2{}:
      Equal.cong(Bool, Bool, b => Bool.and(Nt.Wd.is_data(w), b), Bool.and(Nt.Wd.is_data(y), True{}), Nt.Wd.is_data(y), and.true(Nt.Wd.is_data(y)))

def pair.data(+q1: Bk.Quan, +u: Fl.Val, +v: Fl.Val, +w: Nt.Wd, +y: Nt.Wd, eu: {Nt.Wd.is_data(w) == Fl.Val.is_data(u) : Bool}, ev: {Nt.Wd.is_data(y) == Fl.Val.is_data(v) : Bool}) ->
  {Nt.Cell.is_data(Nt.Cell.pair{q1}, [w, y]) == Fl.Val.is_data(Fl.Val.tup{q1, u, v}) : Bool}:
  %ev : {Nt.Cell.is_data(Nt.Cell.pair{q1}, [w, y]) == Bool.and(Bool.or(Cd.Quan.is_dead(q1), Fl.Val.is_data(u)), _) : Bool}
  %eu : {Nt.Cell.is_data(Nt.Cell.pair{q1}, [w, y]) == Bool.and(Bool.or(Cd.Quan.is_dead(q1), _), Nt.Wd.is_data(y)) : Bool}
  pair.words(q1, w, y)

# the word of a new local
def at.new(+x: Ss.Fix, +a: Nat, p: Sp.Pt, at: Sp.At(x, p, a), +w: Nt.Wd, +i: Ss.Here) -> {Nt.State.exp(Ss.Here.state(i), Nt.Exp.loc{Sp.Pt.n(p)}, Nt.Wds.snoc(Sp.Pt.ls(p), w)) == Some{w} : Maybe<&2, Nt.Wd>}:
  match p at:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs} Tuple{_, Tuple{_, Tuple{len, _}}}:
      Se.exp.loc(i, m, Nt.Wds.snoc(ls, w), w, (%len : {Nt.Wds.get(Nt.Wds.snoc(ls, w), _) == Some{w} : Maybe<&2, Nt.Wd>}; Se.get.last(ls, w)))
