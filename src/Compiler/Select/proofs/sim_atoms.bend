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
import ./sim_env.bend as Se
import ./sim_pt.bend as Sp
import ./sim_end.bend as Sn
import ./sim_test.bend as St
import ./sim_call.bend as Sc
import ./sim_good.bend as Sg

# Points
# ------

def at.live(-x: Ss.Fix, -a: Nat, -env: Sl.Env, -k: Nt.Exp, -m: Nat, -ls: List<&2, Nt.Wd>, -h: Ss.Here, -e: Fl.Val, -fs: List<&2, Fl.Frame>, at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, a)) -> Ss.Here.live(x, h):
  match at:
    case Tuple{live, _}:
      live

def at.top(-x: Ss.Fix, -a: Nat, -env: Sl.Env, -k: Nt.Exp, -m: Nat, -ls: List<&2, Nt.Wd>, -h: Ss.Here, -e: Fl.Val, -fs: List<&2, Fl.Frame>, at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, a)) -> Ss.T(Re.Frames.are_good(fs)):
  match at:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, gs}}}}}}:
      gs

def room.of(r: Gc.Regs, +a: Nat, +c: Nat, room: Gc.Regs.room(r, Nat.add(a, c))) -> Gc.Regs.room(r, a):
  match r:
    case Gc.Regs{+hp, +lim, _, _, _, _, _, _}:
      K.le.trans(Nat.add(a, hp), Nat.add(Nat.add(a, c), hp), lim, (%Equal.sym(Nat, Nat.add(Nat.add(a, c), hp), Nat.add(a, Nat.add(c, hp)), K.add.assoc(a, c, hp)) : Gc.Le(Nat.add(a, hp), _); K.le.mono(a, hp, Nat.add(c, hp), Sh.le.up(c, hp))), room)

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

def cell.use(-x: Ss.Fix, -y: Nat, -k: Nat, +n: Nat, -s: Fl.Step, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +ws: List<&2, Nt.Wd>, -zs: Gc.Tree,
  exps: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, made: Sh.Made.here(x, h, t, ws, zs),
  go: @+w: Nt.Wd -> @+i: Ss.Here -> Ss.Here.live(x, i) -> Ss.Here.after(List.length(&2, Nt.Wd, ws), h, i) -> Ss.Here.holds(i, Gc.Tree.cell{t, Nt.Cell.is_data(t, ws), zs}, w) ->
    Ss.Ends(x, y, k, n, s, Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), Ss.Here.state(i), fs))) -> Ss.Ends(x, y, k, n, s, Nt.Ins.run(n, Nt.Ins.cell{t, es, c}, ls, Ss.Here.state(h), fs)):
  match made:
    case Tuple{+w, Tuple{+i, Tuple{g, Tuple{live, Tuple{after, holds}}}}}:
      St.ends.same(x, y, k, n, s, Nt.Ins.run(n, Nt.Ins.cell{t, es, c}, ls, Ss.Here.state(h), fs), Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), Ss.Here.state(i), fs), Sr.run.cell(n, t, es, c, ls, Ss.Here.state(h), fs, ws, w, Ss.Here.state(i), exps, g), go(w, i, live, after, holds))

# the words of the atoms as, whose values are vs
def Atoms.word(p: Sp.Pt, +as: List<&2, Fl.Atom>, +vs: Fl.Val) -> Data:
  match p:
    case Sp.Pt{env, _, _, +ls, +h, _, _}:
      Gc.And(Ss.T(Re.Val.is_good(vs, Re.Place.held{})), Hp.Ex(List<&2, Nt.Wd>, +ws => Gc.And({Nt.State.exps(Ss.Here.state(h), Sl.Atom.exps(env, as), ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, Ss.Here.all(h, Re.Val.tree(vs, True{}), ws))))

def Vals.con(+a: Maybe<&2, Fl.Val>, +b: Maybe<&2, Fl.Val>, +vs: Fl.Val) -> Data:
  Hp.Ex(Fl.Val, u => Hp.Ex(Fl.Val, us => Gc.And({a == Some{u} : Maybe<&2, Fl.Val>}, Gc.And({b == Some{us} : Maybe<&2, Fl.Val>}, {Fl.Val.con{u, us} == vs : Fl.Val}))))

def vals.con(a: Maybe<&2, Fl.Val>, b: Maybe<&2, Fl.Val>, +vs: Fl.Val, e: {Fl.Atom.vals.con(a, b) == Some{vs} : Maybe<&2, Fl.Val>}) -> Vals.con(a, b, vs):
  match a b:
    case Some{+u} Some{+us}:
      (u, (us, ({==}, ({==}, K.some.inj(Fl.Val, Fl.Val.con{u, us}, vs, e)))))
    case Some{+u} None{}:
      K.none.some(Fl.Val, Vals.con(a, b, vs), vs, e)
    case None{} +b0:
      K.none.some(Fl.Val, Vals.con(a, b0, vs), vs, e)

def all.con(h: Ss.Here, +z: Gc.Tree, +zs: Gc.Tree, +w: Nt.Wd, +ws: List<&2, Nt.Wd>, a: Ss.Here.holds(h, z, w), b: Ss.Here.all(h, zs, ws)) -> Ss.Here.all(h, Gc.Tree.con{z, zs}, Con{w, ws}):
  match h:
    case Ss.Here{_, _, _, _, _}:
      (a, b)

def atoms.word(as: List<&2, Fl.Atom>, +p: Sp.Pt, +x: Ss.Fix, +fine: Ss.Fix.fine(x), -room: Nat, +at: Sp.At(x, p, room), +fits: Ss.T(Fl.Atoms.fit(as)), +vs: Fl.Val, e: {Fl.Atom.vals(Sp.Pt.e(p), as) == Some{vs} : Maybe<&2, Fl.Val>}) -> Atoms.word(p, as, vs):
  match as:
    case Nil{}:
      %K.some.inj(Fl.Val, Fl.Val.nil{}, vs, e) : Atoms.word(p, as, _)
      {\{Sp.Pt: _ => _ => _ => +ls => \{Ss.Here: +ms => +r => +g => +new => +old => _ => _ => ({==}, (Nil{}, (Sc.exps.nil(Ss.Here{ms, r, g, new, old}, ls), Unit{}))); \{}}; \{}} : @+p2: Sp.Pt -> Atoms.word(p2, Nil{}, Fl.Val.nil{})}(p)
    case Con{+a, +rest}:
      {\{Tuple: +u2 => \{Tuple: +us2 => \{Tuple: e12 => \{Tuple: e22 => e3 => (%e3 : Atoms.word(p, Con{a, rest}, _); {\{Sp.Pt: +env => _ => _ => +ls2 => +h => _ => _ => \{Tuple: \{Tuple: +w => \{Tuple: g2 => holds => good => \{Tuple: goods => \{Tuple: +ws => \{Tuple: gs => all => (K.and.i(Re.Val.is_good(u2, Re.Place.value{}), Re.Val.is_good(us2, Re.Place.held{}), good, goods), (Con{w, ws}, (Sc.exps.con(h, Sl.Atom.exp(env, a), Sl.Atom.exps(env, rest), ls2, w, ws, g2, gs), all.con(h, Re.Tree.of(u2), Re.Val.tree(us2, True{}), w, ws, holds, all)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @p22: Sp.Pt -> @one2: Sn.Atom.word(p22, a, u2) -> @more2: Atoms.word(p22, rest, us2) -> Atoms.word(p22, Con{a, rest}, Fl.Val.con{u2, us2})}(p, Sn.atom.word(a, p, x, fine, room, at, K.and.l(Fl.Atom.fits(a), Fl.Atoms.fit(rest), fits), u2, e12), atoms.word(rest, p, x, fine, room, at, K.and.r(Fl.Atom.fits(a), Fl.Atoms.fit(rest), fits), us2, e22))); \{}}; \{}}; \{}}; \{}} : @i2: Vals.con(Fl.Atom.val(Sp.Pt.e(p), a), Fl.Atom.vals(Sp.Pt.e(p), rest), vs) -> Atoms.word(p, Con{a, rest}, vs)}(vals.con(Fl.Atom.val(Sp.Pt.e(p), a), Fl.Atom.vals(Sp.Pt.e(p), rest), vs, e))

# their number
def exps.length(as: List<&2, Fl.Atom>, +env: Sl.Env) -> {List.length(&2, Nt.Exp, Sl.Atom.exps(env, as)) == List.length(&2, Fl.Atom, as) : Nat}:
  match as:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)), List.length(&2, Fl.Atom, rest), exps.length(rest, env))

def vals.length(as: List<&2, Fl.Atom>, +e: Fl.Val, +vs: Fl.Val, h: {Fl.Atom.vals(e, as) == Some{vs} : Maybe<&2, Fl.Val>}) -> {Fl.Val.length(vs) == List.length(&2, Fl.Atom, as) : Nat}:
  match as:
    case Nil{}:
      %K.some.inj(Fl.Val, Fl.Val.nil{}, vs, h) : {Fl.Val.length(_) == 0n : Nat}
      {==}
    case Con{+a, +rest}:
      {\{Tuple: _ => \{Tuple: +us2 => \{Tuple: _ => \{Tuple: e22 => e3 => (%e3 : {Fl.Val.length(_) == 1n+List.length(&2, Fl.Atom, rest) : Nat}; Equal.cong(Nat, Nat, m => 1n+m, Fl.Val.length(us2), List.length(&2, Fl.Atom, rest), vals.length(rest, e, us2, e22))); \{}}; \{}}; \{}}; \{}} : @i2: Vals.con(Fl.Atom.val(e, a), Fl.Atom.vals(e, rest), vs) -> {Fl.Val.length(vs) == 1n+List.length(&2, Fl.Atom, rest) : Nat}}(vals.con(Fl.Atom.val(e, a), Fl.Atom.vals(e, rest), vs, h))

# the words that hold the trees of the list vs are as many
def all.length.of(vs: Fl.Val, ws: List<&2, Nt.Wd>, +ms: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), all: Ah.Holds.all(Re.Val.tree(vs, True{}), ms, new, old, ws)) -> {List.length(&2, Nt.Wd, ws) == Fl.Val.length(vs) : Nat}:
  match vs ws all:
    case Fl.Val.con{+a, +b} Con{_, +more} Tuple{_, r}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Nt.Wd, more), Fl.Val.length(b), all.length.of(b, more, ms, new, old, K.and.r(Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.held{}), good), r))
    case Fl.Val.nil{} Nil{} _:
      {==}
    case Fl.Val.con{_, +b} Nil{} r:
      Empty.absurd({0n == 1n+Fl.Val.length(b) : Nat}, r)
    case Fl.Val.nil{} Con{_, +more} r:
      Empty.absurd({1n+List.length(&2, Nt.Wd, more) == 0n : Nat}, r)
    case Fl.Val.lab{_} +ws0 _:
      K.ff({List.length(&2, Nt.Wd, ws0) == Fl.Val.length(vs) : Nat}, good)
    case Fl.Val.rfl{} +ws0 _:
      K.ff({List.length(&2, Nt.Wd, ws0) == Fl.Val.length(vs) : Nat}, good)
    case Fl.Val.opq{} +ws0 _:
      K.ff({List.length(&2, Nt.Wd, ws0) == Fl.Val.length(vs) : Nat}, good)
    case Fl.Val.tup{_, _, _} +ws0 _:
      K.ff({List.length(&2, Nt.Wd, ws0) == Fl.Val.length(vs) : Nat}, good)
    case Fl.Val.ctor{_, _} +ws0 _:
      K.ff({List.length(&2, Nt.Wd, ws0) == Fl.Val.length(vs) : Nat}, good)
    case Fl.Val.nat{_} +ws0 _:
      K.ff({List.length(&2, Nt.Wd, ws0) == Fl.Val.length(vs) : Nat}, good)
    case Fl.Val.u32{_} +ws0 _:
      K.ff({List.length(&2, Nt.Wd, ws0) == Fl.Val.length(vs) : Nat}, good)
    case Fl.Val.word{_, _} +ws0 _:
      K.ff({List.length(&2, Nt.Wd, ws0) == Fl.Val.length(vs) : Nat}, good)
    case Fl.Val.odd{_} +ws0 _:
      K.ff({List.length(&2, Nt.Wd, ws0) == Fl.Val.length(vs) : Nat}, good)
    case Fl.Val.fun{_, _} +ws0 _:
      K.ff({List.length(&2, Nt.Wd, ws0) == Fl.Val.length(vs) : Nat}, good)
    case Fl.Val.exp{_, _} +ws0 _:
      K.ff({List.length(&2, Nt.Wd, ws0) == Fl.Val.length(vs) : Nat}, good)

def all.length(h: Ss.Here, +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), all: Ss.Here.all(h, Re.Val.tree(vs, True{}), ws)) -> {List.length(&2, Nt.Wd, ws) == Fl.Val.length(vs) : Nat}:
  match h:
    case Ss.Here{+ms, _, _, +new, +old}:
      all.length.of(vs, ws, ms, new, old, good, all)

def vals.fields(as: List<&2, Fl.Atom>, +e: Fl.Val, +vs: Fl.Val, h: {Fl.Atom.vals(e, as) == Some{vs} : Maybe<&2, Fl.Val>}, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +terms: Ss.T(Fl.Atoms.are_terms(e, as))) -> Ss.T(Re.Val.is_good(vs, Re.Place.fields{})):
  match as:
    case Nil{}:
      %K.some.inj(Fl.Val, Fl.Val.nil{}, vs, h) : Ss.T(Re.Val.is_good(_, Re.Place.fields{}))
      {==}
    case Con{+a, +rest}:
      {\{Tuple: +u => \{Tuple: +us2 => \{Tuple: e1 => \{Tuple: e22 => +e3 => (%e3 : Ss.T(Re.Val.is_good(_, Re.Place.fields{})); K.and.i(Fl.Val.is_term(u) && Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(us2, Re.Place.fields{}), K.and.i(Fl.Val.is_term(u), Re.Val.is_good(u, Re.Place.value{}), (%e1 : Ss.T(Fl.Val.is_term(Maybe.default(&2, Fl.Val, _, Fl.Val.nil{}))); K.and.l(Fl.Atom.is_term(e, a), Fl.Atoms.are_terms(e, rest), terms)), K.and.l(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(us2, Re.Place.held{}), (%Equal.sym(Fl.Val, Fl.Val.con{u, us2}, vs, e3) : Ss.T(Re.Val.is_good(_, Re.Place.held{})); good))), vals.fields(rest, e, us2, e22, K.and.r(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(us2, Re.Place.held{}), (%Equal.sym(Fl.Val, Fl.Val.con{u, us2}, vs, e3) : Ss.T(Re.Val.is_good(_, Re.Place.held{})); good)), K.and.r(Fl.Atom.is_term(e, a), Fl.Atoms.are_terms(e, rest), terms)))); \{}}; \{}}; \{}}; \{}} : @i2: Vals.con(Fl.Atom.val(e, a), Fl.Atom.vals(e, rest), vs) -> Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))}(vals.con(Fl.Atom.val(e, a), Fl.Atom.vals(e, rest), vs, h))

# the word of a value is Data as the value is
def word.is_data(+v: Fl.Val, +w: Nt.Wd, +h: Ss.Here, term: Ss.T(Fl.Val.is_term(v)), good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), holds: Ss.Here.holds(h, Re.Tree.of(v), w)) -> {Nt.Wd.is_data(w) == Fl.Val.is_data(v) : Bool}:
  {\{Tuple: +a => e => (%Equal.sym(Nt.Wd, w, Sv.Tree.word(Re.Tree.of(v), a), e) : {Nt.Wd.is_data(_) == Fl.Val.is_data(v) : Bool}; Sv.word.data(v, a, term, good)); \{}} : @i2: Hp.Ex(Sv.Ad, a2 => {w == Sv.Tree.word(Re.Tree.of(v), a2) : Nt.Wd}) -> {Nt.Wd.is_data(w) == Fl.Val.is_data(v) : Bool}}(Sv.tree.word(Re.Tree.of(v), h, w, Sp.tree.value(v), holds))

def all.data.of(vs: Fl.Val, ws: List<&2, Nt.Wd>, +ms: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), all: Ah.Holds.all(Re.Val.tree(vs, True{}), ms, new, old, ws)) ->
  {Nt.Wd.all_data(ws) == Fl.Val.is_data.go(vs, True{}) : Bool}:
  match vs ws all:
    case Fl.Val.con{+a, +b} Con{+w, +more} Tuple{one, rest}:
      %Equal.sym(Bool, Nt.Wd.is_data(w), Fl.Val.is_data(a), word.is_data(a, w, Ss.Here{ms, r, g, new, old}, K.and.l(Fl.Val.is_term(a), Re.Val.is_good(a, Re.Place.value{}), K.and.l(Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.fields{}), good)), K.and.r(Fl.Val.is_term(a), Re.Val.is_good(a, Re.Place.value{}), K.and.l(Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.fields{}), good)), one)) : {Bool.and(_, Nt.Wd.all_data(more)) == Bool.and(Fl.Val.is_data(a), Fl.Val.is_data.go(b, True{})) : Bool}
      %Equal.sym(Bool, Nt.Wd.all_data(more), Fl.Val.is_data.go(b, True{}), all.data.of(b, more, ms, r, g, new, old, K.and.r(Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.fields{}), good), rest)) : {Bool.and(Fl.Val.is_data(a), _) == Bool.and(Fl.Val.is_data(a), Fl.Val.is_data.go(b, True{})) : Bool}
      {==}
    case Fl.Val.nil{} Nil{} _:
      {==}
    case Fl.Val.con{_, _} Nil{} r0:
      Empty.absurd({True{} == Fl.Val.is_data.go(vs, True{}) : Bool}, r0)
    case Fl.Val.nil{} Con{_, _} r0:
      Empty.absurd({Nt.Wd.all_data(ws) == True{} : Bool}, r0)
    case Fl.Val.lab{_} +ws0 _:
      K.ff({Nt.Wd.all_data(ws0) == Fl.Val.is_data.go(vs, True{}) : Bool}, good)
    case Fl.Val.rfl{} +ws0 _:
      K.ff({Nt.Wd.all_data(ws0) == Fl.Val.is_data.go(vs, True{}) : Bool}, good)
    case Fl.Val.opq{} +ws0 _:
      K.ff({Nt.Wd.all_data(ws0) == Fl.Val.is_data.go(vs, True{}) : Bool}, good)
    case Fl.Val.tup{_, _, _} +ws0 _:
      K.ff({Nt.Wd.all_data(ws0) == Fl.Val.is_data.go(vs, True{}) : Bool}, good)
    case Fl.Val.ctor{_, _} +ws0 _:
      K.ff({Nt.Wd.all_data(ws0) == Fl.Val.is_data.go(vs, True{}) : Bool}, good)
    case Fl.Val.nat{_} +ws0 _:
      K.ff({Nt.Wd.all_data(ws0) == Fl.Val.is_data.go(vs, True{}) : Bool}, good)
    case Fl.Val.u32{_} +ws0 _:
      K.ff({Nt.Wd.all_data(ws0) == Fl.Val.is_data.go(vs, True{}) : Bool}, good)
    case Fl.Val.word{_, _} +ws0 _:
      K.ff({Nt.Wd.all_data(ws0) == Fl.Val.is_data.go(vs, True{}) : Bool}, good)
    case Fl.Val.odd{_} +ws0 _:
      K.ff({Nt.Wd.all_data(ws0) == Fl.Val.is_data.go(vs, True{}) : Bool}, good)
    case Fl.Val.fun{_, _} +ws0 _:
      K.ff({Nt.Wd.all_data(ws0) == Fl.Val.is_data.go(vs, True{}) : Bool}, good)
    case Fl.Val.exp{_, _} +ws0 _:
      K.ff({Nt.Wd.all_data(ws0) == Fl.Val.is_data.go(vs, True{}) : Bool}, good)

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

def pair.data(+q1: Bk.Quan, +u: Fl.Val, +v: Fl.Val, +w: Nt.Wd, +y: Nt.Wd, eu: {Nt.Wd.is_data(w) == Fl.Val.is_data(u) : Bool}, ev: {Nt.Wd.is_data(y) == Fl.Val.is_data(v) : Bool}) ->
  {Nt.Cell.is_data(Nt.Cell.pair{q1}, [w, y]) == Fl.Val.is_data(Fl.Val.tup{q1, u, v}) : Bool}:
  %ev : {Nt.Cell.is_data(Nt.Cell.pair{q1}, [w, y]) == Bool.and(Bool.or(Cd.Quan.is_dead(q1), Fl.Val.is_data(u)), _) : Bool}
  %eu : {Nt.Cell.is_data(Nt.Cell.pair{q1}, [w, y]) == Bool.and(Bool.or(Cd.Quan.is_dead(q1), _), Nt.Wd.is_data(y)) : Bool}
  {\{Bk.Quan.Q0: and.true(Nt.Wd.is_data(y)); \{Bk.Quan.Q1: Equal.cong(Bool, Bool, b => Bool.and(Nt.Wd.is_data(w), b), Bool.and(Nt.Wd.is_data(y), True{}), Nt.Wd.is_data(y), and.true(Nt.Wd.is_data(y))); \{Bk.Quan.Q2: Equal.cong(Bool, Bool, b => Bool.and(Nt.Wd.is_data(w), b), Bool.and(Nt.Wd.is_data(y), True{}), Nt.Wd.is_data(y), and.true(Nt.Wd.is_data(y))); \{}}}} : @q12: Bk.Quan -> {Nt.Cell.is_data(Nt.Cell.pair{q12}, [w, y]) == Bool.and(Bool.or(Cd.Quan.is_dead(q12), Nt.Wd.is_data(w)), Nt.Wd.is_data(y)) : Bool}}(q1)

# the word of a new local
def at.new(+x: Ss.Fix, +a: Nat, p: Sp.Pt, at: Sp.At(x, p, a), +w: Nt.Wd, +i: Ss.Here) -> {Nt.State.exp(Ss.Here.state(i), Nt.Exp.loc{Sp.Pt.n(p)}, Nt.Wds.snoc(Sp.Pt.ls(p), w)) == Some{w} : Maybe<&2, Nt.Wd>}:
  match p at:
    case Sp.Pt{_, _, +m, +ls, _, _, _} Tuple{_, Tuple{_, Tuple{len, _}}}:
      Se.exp.loc(i, m, Nt.Wds.snoc(ls, w), w, (%len : {Nt.Wds.get(Nt.Wds.snoc(ls, w), _) == Some{w} : Maybe<&2, Nt.Wd>}; Se.get.last(ls, w)))
