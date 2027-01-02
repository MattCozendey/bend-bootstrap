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
import ./good_list.bend as Gl
import ../../../Shared/proofs/lin.bend as L
import ./rt_kit.bend as Srt_kit
import ../../Spirv/Build/proofs/terms.bend as Te
import ./terms.bend as Te2

# Points
# ------

def at.live(-x: Ss.Fix, -a: Nat, -env: Sl.Env, -k: Nt.Exp, -m: Nat, -ls: List<&2, Nt.Wd>, -h: Ss.Here, -e: Fl.Val, -fs: List<&2, Fl.Frame>, at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, a)) -> Ss.Here.live(x, h):
  match at:
    case Tuple{live, _}:
      live

def at.top(-x: Ss.Fix, -a: Nat, -env: Sl.Env, -k: Nt.Exp, -m: Nat, -ls: List<&2, Nt.Wd>, -h: Ss.Here, -e: Fl.Val, -fs: List<&2, Fl.Frame>, at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, a)) -> K.Yes(Re.Frames.are_good(fs)):
  match at:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, gs}}}}}}:
      gs

# room for a words and c more is room for a words
def at.tight(+x: Ss.Fix, +a: Nat, -env: Sl.Env, -k: Nt.Exp, -m: Nat, -ls: List<&2, Nt.Wd>, h: Ss.Here, -e: Fl.Val, -fs: List<&2, Fl.Frame>, at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, a)) -> Ss.Here.tight(x, h):
  match h at:
    case Ss.Here{_, +r, _, _, _} Tuple{live, Tuple{room, _}}:
      (live, Sh.room.sum(r, 0n, a, room))

def at.room(-x: Ss.Fix, a: Nat, +c: Nat, -env: Sl.Env, -k: Nt.Exp, -m: Nat, -ls: List<&2, Nt.Wd>, h: Ss.Here, -e: Fl.Val, -fs: List<&2, Fl.Frame>, at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(a, c)), some: K.Yes(Nat.is_lt(0n, a))) -> Ss.Here.room(h, a):
  match a h at:
    case 1n+(+p) Ss.Here{_, +r, _, _, _} Tuple{_, Tuple{room, _}}:
      Sh.room.sum(r, 1n+p, c, room)
    case 0n +h0 _:
      K.ff(Ss.Here.room(h0, 0n), some)

# a code goes on with the value v in a new local, after at most a new words
def bind.point(+x: Ss.Fix, +n: Nat, +d: Fl.Code, +a: Nat, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(a, room)), +v: Fl.Val, +i: Ss.Here, live: Ss.Here.live(x, i), after: Ss.Here.after(a, h, i), +w: Nt.Wd,
  +holds: Ss.holds.of(i, v, w), good: K.Yes(Re.is_good.value(v)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Sn.Sim(x, n, d, Sp.Pt{Te.snoc.loc(env, m), k, 1n+m, Nt.Wds.snoc(ls, w), i, Fl.Val.snoc(e, v), fs}):
  +p0 = {Sp.Pt{env, k, m, ls, h, e, fs} : Sp.Pt}
  +p1 = Sp.Pt.local(p0, w, i)
  ih(Sp.Pt.value(p1, Nt.Exp.loc{m}, v), Sp.at.value(x, room, p1, Sp.at.local(x, a, room, p0, at, w, i, live, after), Nt.Exp.loc{m}, v, Sp.at.last(x, Nat.add(a, room), p0, at, w, i, Re.Tree.of(v), holds), good))

# New cells
# ---------

def cell.use(-x: Ss.Fix, -y: Nat, -k: Nat, +n: Nat, -s: Fl.Step, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +ws: List<&2, Nt.Wd>, -zs: Gc.Tree,
  exps: {Ss.exps.state(h, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, made: Sh.Made.here(x, h, t, ws, zs),
  go: @+w: Nt.Wd -> @+i: Ss.Here -> Ss.Here.live(x, i) -> Ss.Here.after(List.length(&2, Nt.Wd, ws), h, i) -> Ss.Here.holds(i, Gc.Tree.cell{t, Nt.Cell.is_data(t, ws), zs}, w) ->
    Ss.Ends(x, y, k, n, s, Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), Ss.Here.state(i), fs))) -> Ss.Ends(x, y, k, n, s, Nt.Ins.run(n, Nt.Ins.cell{t, es, c}, ls, Ss.Here.state(h), fs)):
  match made:
    case Tuple{+w, Tuple{+i, Tuple{g, Tuple{live, Tuple{after, holds}}}}}:
      St.ends.same(x, y, k, n, s, Nt.Ins.run(n, Nt.Ins.cell{t, es, c}, ls, Ss.Here.state(h), fs), Nt.Ins.run(n, c, Nt.Wds.snoc(ls, w), Ss.Here.state(i), fs), Sr.run.cell(n, t, es, c, ls, Ss.Here.state(h), fs, ws, w, Ss.Here.state(i), exps, g), go(w, i, live, after, holds))

# the words of the atoms as, whose values are vs
def Atoms.word(p: Sp.Pt, +as: List<&2, Fl.Atom>, +vs: Fl.Val) -> Data:
  match p:
    case Sp.Pt{env, _, _, +ls, +h, _, _}:
      Gc.And(K.Yes(Re.is_good.held(vs)), Hp.Ex(List<&2, Nt.Wd>, +ws => Gc.And({Nt.State.exps(Ss.Here.state(h), Sl.Atom.exps(env, as), ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, Ss.Here.all(h, Re.Val.tree(vs, True{}), ws))))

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

def atoms.word(as: List<&2, Fl.Atom>, +p: Sp.Pt, +x: Ss.Fix, +fine: Ss.Fix.fine(x), -room: Nat, +at: Sp.At(x, p, room), +fits: K.Yes(Fl.Atoms.fit(as)), +vs: Fl.Val, e: {Fl.Atom.vals(Sp.Pt.e(p), as) == Some{vs} : Maybe<&2, Fl.Val>}) -> Atoms.word(p, as, vs):
  match as:
    case Nil{}:
      %K.some.inj(Fl.Val, Fl.Val.nil{}, vs, e) : Atoms.word(p, as, _)
      {\{Sp.Pt: _ => _ => _ => ls => \{Ss.Here: ms => r => g => new => old => _ => _ => ({==}, (Nil{}, (Sc.exps.nil(Ss.Here{ms, r, g, new, old}, ls), Unit{}))); \{}}; \{}} : @+p2: Sp.Pt -> Atoms.word(p2, Nil{}, Fl.Val.nil{})}(p)
    case Con{+a, +rest}:
      {\{Tuple: +u2 => \{Tuple: +us2 => \{Tuple: e12 => \{Tuple: e22 => e3 => (%e3 : Atoms.word(p, Con{a, rest}, _); {\{Sp.Pt: +env => _ => _ => ls2 => +h => _ => _ => \{Tuple: \{Tuple: +w => \{Tuple: g2 => holds => good => \{Tuple: goods => \{Tuple: +ws => \{Tuple: gs => all => (K.and.i(Re.is_good.value(u2), Re.is_good.held(us2), good, goods), (Con{w, ws}, (Srt_kit.exps.con(h, Sl.Atom.exp(env, a), Sl.Atom.exps(env, rest), ls2, w, ws, g2, gs), all.con(h, Re.Tree.of(u2), Re.Val.tree(us2, True{}), w, ws, holds, all)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @p22: Sp.Pt -> @one2: Sn.Atom.word(p22, a, u2) -> @more2: Atoms.word(p22, rest, us2) -> Atoms.word(p22, Con{a, rest}, Fl.Val.con{u2, us2})}(p, Sn.atom.word(a, p, x, fine, room, at, K.and.l(Fl.Atom.fits(a), Fl.Atoms.fit(rest), fits), u2, e12), atoms.word(rest, p, x, fine, room, at, K.and.r(Fl.Atom.fits(a), Fl.Atoms.fit(rest), fits), us2, e22))); \{}}; \{}}; \{}}; \{}} : @i2: Vals.con(Fl.Atom.val(Sp.Pt.e(p), a), Fl.Atom.vals(Sp.Pt.e(p), rest), vs) -> Atoms.word(p, Con{a, rest}, vs)}(vals.con(Fl.Atom.val(Sp.Pt.e(p), a), Fl.Atom.vals(Sp.Pt.e(p), rest), vs, e))

# their number

def vals.length(as: List<&2, Fl.Atom>, +e: Fl.Val, +vs: Fl.Val, h: {Fl.Atom.vals(e, as) == Some{vs} : Maybe<&2, Fl.Val>}) -> {Fl.Val.length(vs) == List.length(&2, Fl.Atom, as) : Nat}:
  match as:
    case Nil{}:
      %K.some.inj(Fl.Val, Fl.Val.nil{}, vs, h) : {Fl.Val.length(_) == 0n : Nat}
      {==}
    case Con{+a, +rest}:
      {\{Tuple: _ => \{Tuple: +us2 => \{Tuple: _ => \{Tuple: e22 => e3 => (%e3 : {Fl.Val.length(_) == 1n+Te2.length.of3(rest) : Nat}; (%vals.length(rest, e, us2, e22) : {1n+Fl.Val.length(us2) == 1n+_ : Nat}; {==})); \{}}; \{}}; \{}}; \{}} : @i2: Vals.con(Fl.Atom.val(e, a), Fl.Atom.vals(e, rest), vs) -> {Fl.Val.length(vs) == 1n+Te2.length.of3(rest) : Nat}}(vals.con(Fl.Atom.val(e, a), Fl.Atom.vals(e, rest), vs, h))

# the words that hold the trees of the list vs are as many
def all.length.of(vs: Fl.Val, ws: List<&2, Nt.Wd>, +ms: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +good: K.Yes(Re.is_good.held(vs)), all: Ah.Holds.all(Re.Val.tree(vs, True{}), ms, new, old, ws)) -> {List.length(&2, Nt.Wd, ws) == Fl.Val.length(vs) : Nat}:
  match vs ws all:
    case Fl.Val.con{+a, +b} Con{_, +more} Tuple{_, r}:
      %all.length.of(b, more, ms, new, old, K.and.r(Re.is_good.value(a), Re.is_good.held(b), good), r) : {1n+List.length(&2, Nt.Wd, more) == 1n+_ : Nat}
      {==}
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

def all.length(h: Ss.Here, +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +good: K.Yes(Re.is_good.held(vs)), all: Ss.Here.all(h, Re.Val.tree(vs, True{}), ws)) -> {List.length(&2, Nt.Wd, ws) == Fl.Val.length(vs) : Nat}:
  match h:
    case Ss.Here{+ms, _, _, +new, +old}:
      all.length.of(vs, ws, ms, new, old, good, all)

def vals.fields(as: List<&2, Fl.Atom>, +e: Fl.Val, +vs: Fl.Val, h: {Fl.Atom.vals(e, as) == Some{vs} : Maybe<&2, Fl.Val>}, +good: K.Yes(Re.is_good.held(vs)), +terms: K.Yes(Fl.Atoms.are_terms(e, as))) -> K.Yes(Re.is_good.fields(vs)):
  match as:
    case Nil{}:
      %K.some.inj(Fl.Val, Fl.Val.nil{}, vs, h) : K.Yes(Re.Val.is_good(_, Re.Place.fields{}))
      {==}
    case Con{+a, +rest}:
      {\{Tuple: +u => \{Tuple: +us2 => \{Tuple: e1 => \{Tuple: e22 => e3_c => (+e3 = {e3_c : {Fl.Val.con{u, us2} == vs : Fl.Val}}; (%e3 : K.Yes(Re.Val.is_good(_, Re.Place.fields{})); K.and.i(Fl.Val.is_term(u) && Re.is_good.value(u), Re.is_good.fields(us2), K.and.i(Fl.Val.is_term(u), Re.is_good.value(u), (%e1 : K.Yes(Fl.Val.is_term(Maybe.default(&2, Fl.Val, _, Fl.Val.nil{}))); K.and.l(Fl.Atom.is_term(e, a), Fl.Atoms.are_terms(e, rest), terms)), Gl.held.good(u, us2, (%Equal.sym(Fl.Val, Fl.Val.con{u, us2}, vs, e3) : K.Yes(Re.Val.is_good(_, Re.Place.held{})); good))), vals.fields(rest, e, us2, e22, Gl.held.rest(u, us2, (%Equal.sym(Fl.Val, Fl.Val.con{u, us2}, vs, e3) : K.Yes(Re.Val.is_good(_, Re.Place.held{})); good)), K.and.r(Fl.Atom.is_term(e, a), Fl.Atoms.are_terms(e, rest), terms))))); \{}}; \{}}; \{}}; \{}} : @i2: Vals.con(Fl.Atom.val(e, a), Fl.Atom.vals(e, rest), vs) -> K.Yes(Re.is_good.fields(vs))}(vals.con(Fl.Atom.val(e, a), Fl.Atom.vals(e, rest), vs, h))

# the word of a value is Data as the value is
def word.is_data(+v: Fl.Val, +w: Nt.Wd, +h: Ss.Here, term: K.Yes(Fl.Val.is_term(v)), good: K.Yes(Re.is_good.value(v)), holds: Ss.holds.of(h, v, w)) -> {Nt.Wd.is_data(w) == Fl.Val.is_data(v) : Bool}:
  {\{Tuple: +a => e => (%Equal.sym(Nt.Wd, w, Sv.word.of(v, a), e) : {Nt.Wd.is_data(_) == Fl.Val.is_data(v) : Bool}; Sv.word.data(v, a, term, good)); \{}} : @i2: Hp.Ex(Sv.Ad, a2 => {w == Sv.word.of(v, a2) : Nt.Wd}) -> {Nt.Wd.is_data(w) == Fl.Val.is_data(v) : Bool}}(Sv.tree.word(Re.Tree.of(v), h, w, Sp.tree.value(v), holds))

def all.data.of(vs: Fl.Val, ws: List<&2, Nt.Wd>, +ms: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +good: K.Yes(Re.is_good.fields(vs)), all: Ah.Holds.all(Re.Val.tree(vs, True{}), ms, new, old, ws)) ->
  {Nt.Wd.all_data(ws) == Fl.Val.is_data.go(vs, True{}) : Bool}:
  match vs ws all:
    case Fl.Val.con{+a, +b} Con{+w, +more} Tuple{one, rest}:
      +t4 = Fl.Val.is_term(a)
      +t3 = Re.is_good.value(a)
      -t2 = Bool.and(Fl.Val.is_data(a), Fl.Val.is_data.go(b, True{}))
      +t1 = K.and.l(t4 && t3, Re.is_good.fields(b), good)
      %Equal.sym(Bool, Nt.Wd.is_data(w), Fl.Val.is_data(a), word.is_data(a, w, Ss.Here{ms, r, g, new, old}, K.and.l(t4, t3, t1), K.and.r(t4, t3, t1), one)) : {Bool.and(_, Nt.Wd.all_data(more)) == t2 : Bool}
      %Equal.sym(Bool, Nt.Wd.all_data(more), Fl.Val.is_data.go(b, True{}), all.data.of(b, more, ms, r, g, new, old, K.and.r(t4 && t3, Re.is_good.fields(b), good), rest)) : {Bool.and(Fl.Val.is_data(a), _) == t2 : Bool}
      {==}
    case Fl.Val.nil{} Nil{} _:
      {==}
    case Fl.Val.con{_, _} Nil{} r0:
      Empty.absurd({True{} == Fl.Val.is_data.go(vs, True{}) : Bool}, r0)
    case Fl.Val.nil{} Con{_, _} r0:
      Empty.absurd(K.Yes(Nt.Wd.all_data(ws)), r0)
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

def all.data(h: Ss.Here, +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +good: K.Yes(Re.is_good.fields(vs)), all: Ss.Here.all(h, Re.Val.tree(vs, True{}), ws)) -> {Nt.Wd.all_data(ws) == Fl.Val.is_data.go(vs, True{}) : Bool}:
  match h:
    case Ss.Here{+ms, +r, +g, +new, +old}:
      all.data.of(vs, ws, ms, r, g, new, old, good, all)

def pair.data(+q1: Bk.Quan, +u: Fl.Val, +v: Fl.Val, +w: Nt.Wd, +y: Nt.Wd, eu: {Nt.Wd.is_data(w) == Fl.Val.is_data(u) : Bool}, ev: {Nt.Wd.is_data(y) == Fl.Val.is_data(v) : Bool}) ->
  {Nt.Cell.is_data(Nt.Cell.pair{q1}, [w, y]) == Fl.Val.is_data(Fl.Val.tup{q1, u, v}) : Bool}:
  -t2 = Nt.Cell.is_data(Nt.Cell.pair{q1}, [w, y])
  +t1 = Nt.Wd.is_data(y)
  %ev : {t2 == Bool.and(Bool.or(Cd.Quan.is_dead(q1), Fl.Val.is_data(u)), _) : Bool}
  %eu : {t2 == Bool.and(Bool.or(Cd.Quan.is_dead(q1), _), t1) : Bool}
  {\{Bk.Quan.Q0: K.and.t(t1); \{Bk.Quan.Q1: Equal.cong(Bool, Bool, b => Bool.and(Nt.Wd.is_data(w), b), Bool.and(t1, True{}), t1, K.and.t(t1)); \{Bk.Quan.Q2: Equal.cong(Bool, Bool, b => Bool.and(Nt.Wd.is_data(w), b), Bool.and(t1, True{}), t1, K.and.t(t1)); \{}}}} : @q12: Bk.Quan -> {Nt.Cell.is_data(Nt.Cell.pair{q12}, [w, y]) == Bool.and(Bool.or(Cd.Quan.is_dead(q12), Nt.Wd.is_data(w)), t1) : Bool}}(q1)

# the word of a new local
def at.new(+x: Ss.Fix, +a: Nat, p: Sp.Pt, at: Sp.At(x, p, a), +w: Nt.Wd, +i: Ss.Here) -> {Nt.State.exp(Ss.Here.state(i), Nt.Exp.loc{Sp.Pt.n(p)}, Nt.Wds.snoc(Sp.Pt.ls(p), w)) == Some{w} : Maybe<&2, Nt.Wd>}:
  match p at:
    case Sp.Pt{_, _, +m, +ls, _, _, _} Tuple{_, Tuple{_, Tuple{len, _}}}:
      Srt_kit.exp.loc(i, m, Nt.Wds.snoc(ls, w), w, (%len : {Nt.Wds.get(Nt.Wds.snoc(ls, w), _) == Some{w} : Maybe<&2, Nt.Wd>}; Se.get.last(ls, w)))
