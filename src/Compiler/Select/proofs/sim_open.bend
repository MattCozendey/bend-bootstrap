# selection: the case of a constructor of arrays
# ===============================================
#
# The case of ANode has the two halves of the array in its environment, and the case of ALeaf
# its element in a new local: they are the words of a cell, or parts of a flat array.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_layout.bend as Y
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_row.bend as Sw
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_env.bend as Se
import ./sim_array.bend as Sy
import ../../Runtime/proofs/arr_half.bend as Af
import ./sim_pt.bend as Sp
import ./sim_end.bend as Sn
import ./sim_test.bend as St
import ./sim_call.bend as Sc
import ./sim_atoms.bend as Sa
import ./sim_flat.bend as Sf
import ./sim_node.bend as Nd

# Lists of fields
# ---------------

def append.snoc(e: Fl.Val, +u: Fl.Val, +vs: Fl.Val) -> {Fl.Val.append(Fl.Val.snoc(e, u), vs) == Fl.Val.append(e, Fl.Val.con{u, vs}) : Fl.Val}:
  match e:
    case Fl.Val.con{+a1, +b1}:
      Equal.cong(Fl.Val, Fl.Val, y => Fl.Val.con{a1, y}, Fl.Val.append(Fl.Val.snoc(b1, u), vs), Fl.Val.append(b1, Fl.Val.con{u, vs}), append.snoc(b1, u, vs))
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}

def append.nil(e: Fl.Val, h: Ss.T(Re.Val.is_good(e, Re.Place.held{}))) -> {Fl.Val.append(e, Fl.Val.nil{}) == e : Fl.Val}:
  match e:
    case Fl.Val.con{+a1, +b1}:
      Equal.cong(Fl.Val, Fl.Val, y => Fl.Val.con{a1, y}, Fl.Val.append(b1, Fl.Val.nil{}), b1, append.nil(b1, K.and.r(Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.held{}), h)))
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.lab{+k1}:
      K.ff({Fl.Val.append(Fl.Val.lab{k1}, Fl.Val.nil{}) == Fl.Val.lab{k1} : Fl.Val}, h)
    case Fl.Val.rfl{}:
      K.ff({Fl.Val.append(Fl.Val.rfl{}, Fl.Val.nil{}) == Fl.Val.rfl{} : Fl.Val}, h)
    case Fl.Val.opq{}:
      K.ff({Fl.Val.append(Fl.Val.opq{}, Fl.Val.nil{}) == Fl.Val.opq{} : Fl.Val}, h)
    case Fl.Val.tup{+q1, +a1, +b1}:
      K.ff({Fl.Val.append(Fl.Val.tup{q1, a1, b1}, Fl.Val.nil{}) == Fl.Val.tup{q1, a1, b1} : Fl.Val}, h)
    case Fl.Val.ctor{+k1, +vs1}:
      K.ff({Fl.Val.append(Fl.Val.ctor{k1, vs1}, Fl.Val.nil{}) == Fl.Val.ctor{k1, vs1} : Fl.Val}, h)
    case Fl.Val.nat{+n1}:
      K.ff({Fl.Val.append(Fl.Val.nat{n1}, Fl.Val.nil{}) == Fl.Val.nat{n1} : Fl.Val}, h)
    case Fl.Val.u32{+u1}:
      K.ff({Fl.Val.append(Fl.Val.u32{u1}, Fl.Val.nil{}) == Fl.Val.u32{u1} : Fl.Val}, h)
    case Fl.Val.word{+n1, +w1}:
      K.ff({Fl.Val.append(Fl.Val.word{n1, w1}, Fl.Val.nil{}) == Fl.Val.word{n1, w1} : Fl.Val}, h)
    case Fl.Val.odd{+k1}:
      K.ff({Fl.Val.append(Fl.Val.odd{k1}, Fl.Val.nil{}) == Fl.Val.odd{k1} : Fl.Val}, h)
    case Fl.Val.fun{+f1, +vs1}:
      K.ff({Fl.Val.append(Fl.Val.fun{f1, vs1}, Fl.Val.nil{}) == Fl.Val.fun{f1, vs1} : Fl.Val}, h)
    case Fl.Val.exp{+f1, +vs1}:
      K.ff({Fl.Val.append(Fl.Val.exp{f1, vs1}, Fl.Val.nil{}) == Fl.Val.exp{f1, vs1} : Fl.Val}, h)

# Fields from a cell
# ------------------

# each of the values us, which the cell in the local l has from the word i on, is a value of the environment

# end of lists

def append.one(+e: Fl.Val, +u: Fl.Val, +ge: Ss.T(Re.Val.is_good(e, Re.Place.held{})), g1: Ss.T(Re.Val.is_good(u, Re.Place.value{}))) -> {Fl.Val.snoc(e, u) == Fl.Val.append(e, Fl.Val.con{u, Fl.Val.nil{}}) : Fl.Val}:
  Equal.trans(Fl.Val, Fl.Val.snoc(e, u), Fl.Val.append(Fl.Val.snoc(e, u), Fl.Val.nil{}), Fl.Val.append(e, Fl.Val.con{u, Fl.Val.nil{}}), Equal.sym(Fl.Val, Fl.Val.append(Fl.Val.snoc(e, u), Fl.Val.nil{}), Fl.Val.snoc(e, u), append.nil(Fl.Val.snoc(e, u), Sp.good.snoc(e, u, ge, g1))), append.snoc(e, u, Fl.Val.nil{}))

def first.good(+u: Fl.Val, +us: Fl.Val, h: Ss.T(Re.Val.is_good(Fl.Val.con{u, us}, Re.Place.fields{}))) -> Ss.T(Re.Val.is_good(u, Re.Place.value{})):
  K.and.r(Fl.Val.is_term(u), Re.Val.is_good(u, Re.Place.value{}), K.and.l(Fl.Val.is_term(u) && Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(us, Re.Place.fields{}), h))

def first.term(+u: Fl.Val, +us: Fl.Val, h: Ss.T(Re.Val.is_good(Fl.Val.con{u, us}, Re.Place.fields{}))) -> Ss.T(Fl.Val.is_term(u)):
  K.and.l(Fl.Val.is_term(u), Re.Val.is_good(u, Re.Place.value{}), K.and.l(Fl.Val.is_term(u) && Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(us, Re.Place.fields{}), h))

def rest.good(+u: Fl.Val, +us: Fl.Val, h: Ss.T(Re.Val.is_good(Fl.Val.con{u, us}, Re.Place.fields{}))) -> Ss.T(Re.Val.is_good(us, Re.Place.fields{})):
  K.and.r(Fl.Val.is_term(u) && Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(us, Re.Place.fields{}), h)

def no.fields(us: Fl.Val, good: Ss.T(Re.Val.is_good(us, Re.Place.fields{})), len: {Fl.Val.length(us) == 0n : Nat}) -> {us == Fl.Val.nil{} : Fl.Val}:
  match us:
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a, +b}:
      K.zero.succ({Fl.Val.con{a, b} == Fl.Val.nil{} : Fl.Val}, Fl.Val.length(b), Equal.sym(Nat, 1n+Fl.Val.length(b), 0n, len))
    case Fl.Val.lab{+a}:
      K.ff({Fl.Val.lab{a} == Fl.Val.nil{} : Fl.Val}, good)
    case Fl.Val.rfl{}:
      K.ff({Fl.Val.rfl{} == Fl.Val.nil{} : Fl.Val}, good)
    case Fl.Val.opq{}:
      K.ff({Fl.Val.opq{} == Fl.Val.nil{} : Fl.Val}, good)
    case Fl.Val.tup{+a, +b, +c}:
      K.ff({Fl.Val.tup{a, b, c} == Fl.Val.nil{} : Fl.Val}, good)
    case Fl.Val.ctor{+a, +b}:
      K.ff({Fl.Val.ctor{a, b} == Fl.Val.nil{} : Fl.Val}, good)
    case Fl.Val.nat{+a}:
      K.ff({Fl.Val.nat{a} == Fl.Val.nil{} : Fl.Val}, good)
    case Fl.Val.u32{+a}:
      K.ff({Fl.Val.u32{a} == Fl.Val.nil{} : Fl.Val}, good)
    case Fl.Val.word{+a, +b}:
      K.ff({Fl.Val.word{a, b} == Fl.Val.nil{} : Fl.Val}, good)
    case Fl.Val.odd{+a}:
      K.ff({Fl.Val.odd{a} == Fl.Val.nil{} : Fl.Val}, good)
    case Fl.Val.fun{+a, +b}:
      K.ff({Fl.Val.fun{a, b} == Fl.Val.nil{} : Fl.Val}, good)
    case Fl.Val.exp{+a, +b}:
      K.ff({Fl.Val.exp{a, b} == Fl.Val.nil{} : Fl.Val}, good)

def some.field(+n: Nat, us: Fl.Val, +good: Ss.T(Re.Val.is_good(us, Re.Place.fields{})), len: {Fl.Val.length(us) == 1n+n : Nat}) -> Hp.Ex(Fl.Val, u => Hp.Ex(Fl.Val, vs => Gc.And({us == Fl.Val.con{u, vs} : Fl.Val}, Gc.And(Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), {Fl.Val.length(vs) == n : Nat})))):
  match us:
    case Fl.Val.con{+a, +b}:
      (a, (b, ({==}, (rest.good(a, b, good), K.succ.inj(Fl.Val.length(b), n, len)))))
    case Fl.Val.nil{}:
      K.zero.succ(Hp.Ex(Fl.Val, u => Hp.Ex(Fl.Val, vs => Gc.And({Fl.Val.nil{} == Fl.Val.con{u, vs} : Fl.Val}, Gc.And(Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), {Fl.Val.length(vs) == n : Nat})))), n, len)
    case Fl.Val.lab{+a}:
      K.ff(Hp.Ex(Fl.Val, u => Hp.Ex(Fl.Val, vs => Gc.And({Fl.Val.lab{a} == Fl.Val.con{u, vs} : Fl.Val}, Gc.And(Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), {Fl.Val.length(vs) == n : Nat})))), good)
    case Fl.Val.rfl{}:
      K.ff(Hp.Ex(Fl.Val, u => Hp.Ex(Fl.Val, vs => Gc.And({Fl.Val.rfl{} == Fl.Val.con{u, vs} : Fl.Val}, Gc.And(Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), {Fl.Val.length(vs) == n : Nat})))), good)
    case Fl.Val.opq{}:
      K.ff(Hp.Ex(Fl.Val, u => Hp.Ex(Fl.Val, vs => Gc.And({Fl.Val.opq{} == Fl.Val.con{u, vs} : Fl.Val}, Gc.And(Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), {Fl.Val.length(vs) == n : Nat})))), good)
    case Fl.Val.tup{+a, +b, +c}:
      K.ff(Hp.Ex(Fl.Val, u => Hp.Ex(Fl.Val, vs => Gc.And({Fl.Val.tup{a, b, c} == Fl.Val.con{u, vs} : Fl.Val}, Gc.And(Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), {Fl.Val.length(vs) == n : Nat})))), good)
    case Fl.Val.ctor{+a, +b}:
      K.ff(Hp.Ex(Fl.Val, u => Hp.Ex(Fl.Val, vs => Gc.And({Fl.Val.ctor{a, b} == Fl.Val.con{u, vs} : Fl.Val}, Gc.And(Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), {Fl.Val.length(vs) == n : Nat})))), good)
    case Fl.Val.nat{+a}:
      K.ff(Hp.Ex(Fl.Val, u => Hp.Ex(Fl.Val, vs => Gc.And({Fl.Val.nat{a} == Fl.Val.con{u, vs} : Fl.Val}, Gc.And(Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), {Fl.Val.length(vs) == n : Nat})))), good)
    case Fl.Val.u32{+a}:
      K.ff(Hp.Ex(Fl.Val, u => Hp.Ex(Fl.Val, vs => Gc.And({Fl.Val.u32{a} == Fl.Val.con{u, vs} : Fl.Val}, Gc.And(Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), {Fl.Val.length(vs) == n : Nat})))), good)
    case Fl.Val.word{+a, +b}:
      K.ff(Hp.Ex(Fl.Val, u => Hp.Ex(Fl.Val, vs => Gc.And({Fl.Val.word{a, b} == Fl.Val.con{u, vs} : Fl.Val}, Gc.And(Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), {Fl.Val.length(vs) == n : Nat})))), good)
    case Fl.Val.odd{+a}:
      K.ff(Hp.Ex(Fl.Val, u => Hp.Ex(Fl.Val, vs => Gc.And({Fl.Val.odd{a} == Fl.Val.con{u, vs} : Fl.Val}, Gc.And(Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), {Fl.Val.length(vs) == n : Nat})))), good)
    case Fl.Val.fun{+a, +b}:
      K.ff(Hp.Ex(Fl.Val, u => Hp.Ex(Fl.Val, vs => Gc.And({Fl.Val.fun{a, b} == Fl.Val.con{u, vs} : Fl.Val}, Gc.And(Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), {Fl.Val.length(vs) == n : Nat})))), good)
    case Fl.Val.exp{+a, +b}:
      K.ff(Hp.Ex(Fl.Val, u => Hp.Ex(Fl.Val, vs => Gc.And({Fl.Val.exp{a, b} == Fl.Val.con{u, vs} : Fl.Val}, Gc.And(Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), {Fl.Val.length(vs) == n : Nat})))), good)

def eq.con(+u: Fl.Val, +a: Fl.Val, +b: Fl.Val, e: {a == b : Fl.Val}) -> {Fl.Val.con{u, a} == Fl.Val.con{u, b} : Fl.Val}:
  Equal.cong(Fl.Val, Fl.Val, y => Fl.Val.con{u, y}, a, b, e)

def one.field.of(+us: Fl.Val, h: Hp.Ex(Fl.Val, u => Hp.Ex(Fl.Val, vs => Gc.And({us == Fl.Val.con{u, vs} : Fl.Val}, Gc.And(Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), {Fl.Val.length(vs) == 0n : Nat}))))) -> Hp.Ex(Fl.Val, u => {us == Fl.Val.con{u, Fl.Val.nil{}} : Fl.Val}):
  match h:
    case Tuple{+u, Tuple{+vs, Tuple{e, Tuple{good, len}}}}:
      (u, Equal.trans(Fl.Val, us, Fl.Val.con{u, vs}, Fl.Val.con{u, Fl.Val.nil{}}, e, eq.con(u, vs, Fl.Val.nil{}, no.fields(vs, good, len))))

def one.field(+us: Fl.Val, +good: Ss.T(Re.Val.is_good(us, Re.Place.fields{})), len: {Fl.Val.length(us) == 1n : Nat}) -> Hp.Ex(Fl.Val, u => {us == Fl.Val.con{u, Fl.Val.nil{}} : Fl.Val}):
  one.field.of(us, some.field(0n, us, good, len))

def two.fields.at(+us: Fl.Val, +u: Fl.Val, +vs: Fl.Val, e: {us == Fl.Val.con{u, vs} : Fl.Val}, h: Hp.Ex(Fl.Val, v => {vs == Fl.Val.con{v, Fl.Val.nil{}} : Fl.Val})) -> Hp.Ex(Fl.Val, u => Hp.Ex(Fl.Val, v => {us == Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}} : Fl.Val})):
  (+v, q) = h
  (u, (v, Equal.trans(Fl.Val, us, Fl.Val.con{u, vs}, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, e, eq.con(u, vs, Fl.Val.con{v, Fl.Val.nil{}}, q))))

def two.fields.of(+us: Fl.Val, h: Hp.Ex(Fl.Val, u => Hp.Ex(Fl.Val, vs => Gc.And({us == Fl.Val.con{u, vs} : Fl.Val}, Gc.And(Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), {Fl.Val.length(vs) == 1n : Nat}))))) -> Hp.Ex(Fl.Val, u => Hp.Ex(Fl.Val, v => {us == Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}} : Fl.Val})):
  match h:
    case Tuple{+u, Tuple{+vs, Tuple{e, Tuple{+good, len}}}}:
      two.fields.at(us, u, vs, e, one.field(vs, good, len))

def two.fields(+us: Fl.Val, +good: Ss.T(Re.Val.is_good(us, Re.Place.fields{})), len: {Fl.Val.length(us) == 2n : Nat}) -> Hp.Ex(Fl.Val, u => Hp.Ex(Fl.Val, v => {us == Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}} : Fl.Val})):
  two.fields.of(us, some.field(1n, us, good, len))

# The case of ANode
# -----------------

# the code i is that of the case c, whose fields are us
def Hit(+x: Ss.Fix, +n: Nat, +c: Fl.Code, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +us: Fl.Val, +i: Nt.Ins) -> Data:
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, us), fs}}, Nt.Ins.run(n, i, ls, Ss.Here.state(h), Ss.Fix.fs(x)))

def get.loc(h: Ss.Here, +l: Nat, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, g: {Nt.State.exp(Ss.Here.state(h), Nt.Exp.loc{l}, ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{_, _, _, _, _}:
      g

def append.two(+e: Fl.Val, +u: Fl.Val, +v: Fl.Val, +ge: Ss.T(Re.Val.is_good(e, Re.Place.held{})), g1: Ss.T(Re.Val.is_good(u, Re.Place.value{})), g2: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) -> {Fl.Val.snoc(Fl.Val.snoc(e, u), v) == Fl.Val.append(e, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}) : Fl.Val}:
  Equal.trans(Fl.Val, Fl.Val.snoc(Fl.Val.snoc(e, u), v), Fl.Val.append(Fl.Val.snoc(e, u), Fl.Val.con{v, Fl.Val.nil{}}), Fl.Val.append(e, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}),
    append.one(Fl.Val.snoc(e, u), v, Sp.good.snoc(e, u, ge, g1), g2), append.snoc(e, u, Fl.Val.con{v, Fl.Val.nil{}}))

# the value u of a new local
def one.at(+x: Ss.Fix, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +u: Fl.Val, +w1: Nt.Wd, holds: Ss.Here.holds(h, Re.Tree.of(u), w1), g1: Ss.T(Re.Val.is_good(u, Re.Place.value{}))) ->
  Sp.At(x, Sp.Pt{Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m, Nt.Wds.snoc(ls, w1), h, Fl.Val.snoc(e, u), fs}, room):
  +p1 = Sp.Pt.local(Sp.Pt{env, k, m, ls, h, e, fs}, w1, h)
  Sp.at.value(x, room, p1, Sp.at.local(x, 0n, room, Sp.Pt{env, k, m, ls, h, e, fs}, at, w1, h, Sa.at.live(x, room, env, k, m, ls, h, e, fs, at), Sh.after.refl(h)), Nt.Exp.loc{m}, u, Sp.at.last(x, room, Sp.Pt{env, k, m, ls, h, e, fs}, at, w1, h, Re.Tree.of(u), holds), g1)

# both halves are in new locals
def node.both(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +c: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +u: Fl.Val, +v: Fl.Val, +w1: Nt.Wd, +w2: Nt.Wd, h1: Ss.Here.holds(h, Re.Tree.of(u), w1), h2: Ss.Here.holds(h, Re.Tree.of(v), w2), +g1: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +g2: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +ge: Ss.T(Re.Val.is_good(e, Re.Place.held{})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}), fs}}, Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with([Nt.Exp.loc{m}, Nt.Exp.loc{1n+m}], env), k, 2n+m)), Nt.Wds.snoc(Nt.Wds.snoc(ls, w1), w2), Ss.Here.state(h), Ss.Fix.fs(x))):
  %append.two(e, u, v, ge, g1, g2) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, _, fs}}, Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with([Nt.Exp.loc{m}, Nt.Exp.loc{1n+m}], env), k, 2n+m)), Nt.Wds.snoc(Nt.Wds.snoc(ls, w1), w2), Ss.Here.state(h), Ss.Fix.fs(x)))
  ih(Sp.Pt{Sl.Env.with([Nt.Exp.loc{m}, Nt.Exp.loc{1n+m}], env), k, 2n+m, Nt.Wds.snoc(Nt.Wds.snoc(ls, w1), w2), h, Fl.Val.snoc(Fl.Val.snoc(e, u), v), fs},
    one.at(x, room, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m, Nt.Wds.snoc(ls, w1), h, Fl.Val.snoc(e, u), fs, one.at(x, room, env, k, m, ls, h, e, fs, at, u, w1, h1, g1), v, w2, h2, g2))

def node.second(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +c: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +u: Fl.Val, +v: Fl.Val, +l: Nat, +w1: Nt.Wd, h1: Ss.Here.holds(h, Re.Tree.of(u), w1), r: Se.Evals(Sl.Exp.half(l, False{}), Re.Tree.of(v), Nt.Wds.snoc(ls, w1), h), +g1: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +g2: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +ge: Ss.T(Re.Val.is_good(e, Re.Place.held{})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}), fs}}, Nt.Ins.run(n, Nt.Ins.let{Sl.Exp.half(l, False{}), Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with([Nt.Exp.loc{m}, Nt.Exp.loc{1n+m}], env), k, 2n+m))}, Nt.Wds.snoc(ls, w1), Ss.Here.state(h), Ss.Fix.fs(x))):
  match r:
    case Tuple{+w2, Tuple{b, h2}}:
      St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}), fs}}, Nt.Ins.run(n, Nt.Ins.let{Sl.Exp.half(l, False{}), Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with([Nt.Exp.loc{m}, Nt.Exp.loc{1n+m}], env), k, 2n+m))}, Nt.Wds.snoc(ls, w1), Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with([Nt.Exp.loc{m}, Nt.Exp.loc{1n+m}], env), k, 2n+m)), Nt.Wds.snoc(Nt.Wds.snoc(ls, w1), w2), Ss.Here.state(h), Ss.Fix.fs(x)),
        Sr.run.let(n, Sl.Exp.half(l, False{}), Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with([Nt.Exp.loc{m}, Nt.Exp.loc{1n+m}], env), k, 2n+m)), Nt.Wds.snoc(ls, w1), Ss.Here.state(h), Ss.Fix.fs(x), w2, b),
        node.both(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, v, w1, w2, h1, h2, g1, g2, ge, ih))

# the word of a half of the array w in the local l
def half.word(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +first: Bool, +l: Nat, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +u: Fl.Val, +v: Fl.Val, +z: Fl.Val, +g: {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}, holds: Ss.Here.holds(h, Re.Tree.of(Fl.Val.ctor{Sl.Name.node(), Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}}), w),
  +at: {Hp.Tree.at(Re.Val.tree(Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, True{}), Af.Half.i(first)) == Some{Re.Tree.of(z)} : Maybe<&2, Gc.Tree>}) -> Se.Evals(Sl.Exp.half(l, first), Re.Tree.of(z), ls, h):
  Sy.half(x, fine, h, live, first, l, ls, w, Fl.Val.is_data(Fl.Val.ctor{Sl.Name.node(), Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}}), Re.Val.tree(Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, True{}), Re.Tree.of(z), Sp.tree.value(z), g, holds, at)

def node.first(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +c: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +u: Fl.Val, +v: Fl.Val, +l: Nat, +w: Nt.Wd, +g: {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(Fl.Val.ctor{Sl.Name.node(), Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}}), w), r: Se.Evals(Sl.Exp.half(l, True{}), Re.Tree.of(u), ls, h), +g1: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +g2: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +ge: Ss.T(Re.Val.is_good(e, Re.Place.held{})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}), fs}}, Nt.Ins.run(n, Nt.Ins.let{Sl.Exp.half(l, True{}), Nt.Ins.let{Sl.Exp.half(l, False{}), Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with([Nt.Exp.loc{m}, Nt.Exp.loc{1n+m}], env), k, 2n+m))}}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match r:
    case Tuple{+w1, Tuple{b, h1}}:
      St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}), fs}}, Nt.Ins.run(n, Nt.Ins.let{Sl.Exp.half(l, True{}), Nt.Ins.let{Sl.Exp.half(l, False{}), Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with([Nt.Exp.loc{m}, Nt.Exp.loc{1n+m}], env), k, 2n+m))}}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Nt.Ins.let{Sl.Exp.half(l, False{}), Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with([Nt.Exp.loc{m}, Nt.Exp.loc{1n+m}], env), k, 2n+m))}, Nt.Wds.snoc(ls, w1), Ss.Here.state(h), Ss.Fix.fs(x)),
        Sr.run.let(n, Sl.Exp.half(l, True{}), Nt.Ins.let{Sl.Exp.half(l, False{}), Sn.Gen.code(Sl.Code.gen(c, Sl.Env.with([Nt.Exp.loc{m}, Nt.Exp.loc{1n+m}], env), k, 2n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x), w1, b),
        node.second(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, v, l, w1, h1,
          half.word(x, fine, h, Sa.at.live(x, room, env, k, m, ls, h, e, fs, at), False{}, l, Nt.Wds.snoc(ls, w1), w, u, v, v, Se.get.snoc(ls, l, w1, w, g), holds, {==}), g1, g2, ge, ih))

def node.at(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +c: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +u: Fl.Val, +v: Fl.Val, +l: Nat, +w: Nt.Wd, +g: {Nt.State.exp(Ss.Here.state(h), Nt.Exp.loc{l}, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(Fl.Val.ctor{Sl.Name.node(), Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}}), w), +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, Re.Place.fields{})), +ge: Ss.T(Re.Val.is_good(e, Re.Place.held{})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q)) -> Hit(x, n, c, ls, h, e, fs, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, Sn.Gen.code(Sl.Gen.with(Sl.Code.gen(c, Sl.Env.with([Nt.Exp.loc{m}, Nt.Exp.loc{1n+m}], env), k, 2n+m), 0n, i => Nt.Ins.let{Sl.Exp.half(l, True{}), Nt.Ins.let{Sl.Exp.half(l, False{}), i}}))):
  +g1 = first.good(u, Fl.Val.con{v, Fl.Val.nil{}}, good)
  +g2 = first.good(v, Fl.Val.nil{}, rest.good(u, Fl.Val.con{v, Fl.Val.nil{}}, good))
  +a = {get.loc(h, l, ls, w, g) : {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}}
  St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}), fs}}, Sl.Code.gen(c, Sl.Env.with([Nt.Exp.loc{m}, Nt.Exp.loc{1n+m}], env), k, 2n+m), 0n, i => Nt.Ins.let{Sl.Exp.half(l, True{}), Nt.Ins.let{Sl.Exp.half(l, False{}), i}}, ls, Ss.Here.state(h), Ss.Fix.fs(x),
    node.first(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, v, l, w, a, holds, half.word(x, fine, h, Sa.at.live(x, room, env, k, m, ls, h, e, fs, at), True{}, l, ls, w, u, v, u, a, holds, {==}), g1, g2, ge, ih))

# The case of ALeaf
# -----------------

def ptr.is(+t: Nt.Cell, +d: Bool, +w: Nt.Wd, h: Hp.Ex(Nat, a => Hp.Ex(Bool, u => {w == Nt.Wd.ptr{t, d, a, u} : Nt.Wd}))) -> {Nt.Test.run(Nt.Test.ptr{}, w, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}:
  (+a, (+u, e)) = h
  %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, u}, e) : {Nt.Test.run(Nt.Test.ptr{}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}
  {==}

def ptr.not(-z: Gc.Tree, -m: List<&2, Nt.Wd>, +w: Nt.Wd, h: Ah.Flat(z, m, w)) -> {Nt.Test.run(Nt.Test.ptr{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}:
  (_, (+a, (+s, (+k, (+u, (e, _)))))) = h
  %Equal.sym(Nt.Wd, w, Nt.Wd.arr{a, s, k, u}, e) : {Nt.Test.run(Nt.Test.ptr{}, _, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}
  {==}

# the element w is in a new local
def leaf.go(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +c: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Sl.Row.most(), room)), +u: Fl.Val, +i: Ss.Here, live: Ss.Here.live(x, i), after: Ss.Here.after(Sl.Row.most(), h, i), +w: Nt.Wd, holds: Ss.Here.holds(i, Re.Tree.of(u), w), +g1: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +ge: Ss.T(Re.Val.is_good(e, Re.Place.held{})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.con{u, Fl.Val.nil{}}), fs}}, Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), Nt.Wds.snoc(ls, w), Ss.Here.state(i), Ss.Fix.fs(x))):
  %append.one(e, u, ge, g1) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, _, fs}}, Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), Nt.Wds.snoc(ls, w), Ss.Here.state(i), Ss.Fix.fs(x)))
  Sa.bind.point(x, n, c, Sl.Row.most(), room, env, k, m, ls, h, e, fs, at, u, i, live, after, w, holds, g1, ih)

# from a cell
def leaf.cell(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +c: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Sl.Row.most(), room)), +u: Fl.Val, +l: Nat, +w: Nt.Wd, +g: {Nt.State.exp(Ss.Here.state(h), Nt.Exp.loc{l}, ls) == Some{w} : Maybe<&2, Nt.Wd>}, t: {Nt.Test.run(Nt.Test.ptr{}, w, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>},
  r: Hp.Ex(Nt.Wd, y => Gc.And({Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{Nt.Exp.loc{l}, 0n}, ls) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), y))), +g1: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +ge: Ss.T(Re.Val.is_good(e, Re.Place.held{})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q)) -> Hit(x, n, c, ls, h, e, fs, Fl.Val.con{u, Fl.Val.nil{}}, Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{l}], Sn.Gen.code(Sl.Code.gen(c, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}):
  match r:
    case Tuple{+y, Tuple{b, holds}}:
      St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.con{u, Fl.Val.nil{}}), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{l}], Sn.Gen.code(Sl.Code.gen(c, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), Nt.Wds.snoc(ls, y), Ss.Here.state(h), Ss.Fix.fs(x)),
        Sr.run.fix.has(n, Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{l}], Sn.Gen.code(Sl.Code.gen(c, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), ls, Ss.Here.state(h), Ss.Fix.fs(x), y, Sn.test.one(h, Nt.Test.ptr{}, Nt.Exp.loc{l}, ls, w, True{}, g, t), b),
        leaf.go(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, h, Sa.at.live(x, Nat.add(Sl.Row.most(), room), env, k, m, ls, h, e, fs, at), Sw.after.up(Sl.Row.most(), h, h, 0n, {==}, Sh.after.refl(h)), y, holds, g1, ge, ih))

def is.some(+u: Fl.Val, +w: Nt.Wd, term: Ss.T(Fl.Val.is_term(u)), h: Hp.Ex(Sv.Ad, a => {w == Sv.Tree.word(Re.Tree.of(u), a) : Nt.Wd})) -> {Nt.Test.run(Nt.Test.none{}, w, w) == Some{False{}} : Maybe<&2, Bool>}:
  (+a, e) = h
  %Equal.sym(Nt.Wd, w, Sv.Tree.word(Re.Tree.of(u), a), e) : {Nt.Test.run(Nt.Test.none{}, _, _) == Some{False{}} : Maybe<&2, Bool>}
  Sv.test.none(u, a, Sv.Tree.word(Re.Tree.of(u), a), term)

# from a flat array, p steps left
def leaf.flat(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +p: Nat, +c: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Sl.Row.most(), room)), +u: Fl.Val, +l: Nat, +w: Nt.Wd, +g: {Nt.State.exp(Ss.Here.state(h), Nt.Exp.loc{l}, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +t: {Nt.Test.run(Nt.Test.ptr{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>},
  +g1: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +t1: Ss.T(Fl.Val.is_term(u)), +ge: Ss.T(Re.Val.is_good(e, Re.Place.held{})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, 1n+p, c, q), r: Nd.Taken(x, h, Re.Tree.of(u), p, Ss.Helper.run(x, p, Sl.Rt.leaf(), [w], h))) -> Hit(x, 1n+p, c, ls, h, e, fs, Fl.Val.con{u, Fl.Val.nil{}}, Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{l}], Sn.Gen.code(Sl.Code.gen(c, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}):
  match r:
    case Inl{Tuple{b, lt}}:
      Sn.ends.more(x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.con{u, Fl.Val.nil{}}), fs}}, Nt.Ins.run(1n+p, Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{l}], Sn.Gen.code(Sl.Code.gen(c, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)),
        Sr.run.fix.call(p, Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{l}], Sn.Gen.code(Sl.Code.gen(c, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), ls, Ss.Here.state(h), Ss.Fix.fs(x), [w], Nt.Res.more{}, Sn.test.one(h, Nt.Test.ptr{}, Nt.Exp.loc{l}, ls, w, False{}, g, t), Sc.exps.one(h, Nt.Exp.loc{l}, ls, w, g), b),
        K.lt.le.lt(1n+p, Nat.add(12n, Nat.double(Nat.double(Nat.mul(Ss.Fix.max(x), Nt.Page.words())))), Sn.Code.steps(x), lt, Y.le.right(12n, 65n, Nat.double(Nat.double(Nat.mul(Ss.Fix.max(x), Nt.Page.words()))), {==})))
    case Inr{Tuple{+y, Tuple{+i, Tuple{b, Tuple{live, Tuple{after, holds0}}}}}}:
      +holds = {holds0 : Ss.Here.holds(i, Re.Tree.of(u), y)}
      St.ends.same(x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.con{u, Fl.Val.nil{}}), fs}}, Nt.Ins.run(1n+p, Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{l}], Sn.Gen.code(Sl.Code.gen(c, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(1n+p, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), Nt.Wds.snoc(ls, y), Ss.Here.state(i), Ss.Fix.fs(x)),
        Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{l}], Sn.Gen.code(Sl.Code.gen(c, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Res.need(Nt.Res.ret{y, Ss.Here.state(i)}, w => s2 => Nt.Ins.run(1n+p, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), Nt.Wds.snoc(ls, w), s2, Ss.Fix.fs(x))), Nt.Ins.run(1n+p, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), Nt.Wds.snoc(ls, y), Ss.Here.state(i), Ss.Fix.fs(x)),
          Sr.run.fix.call(p, Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{l}], Sn.Gen.code(Sl.Code.gen(c, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), ls, Ss.Here.state(h), Ss.Fix.fs(x), [w], Nt.Res.ret{y, Ss.Here.state(i)}, Sn.test.one(h, Nt.Test.ptr{}, Nt.Exp.loc{l}, ls, w, False{}, g, t), Sc.exps.one(h, Nt.Exp.loc{l}, ls, w, g), b),
          Sr.need.some(y, Ss.Here.state(i), w => s2 => Nt.Ins.run(1n+p, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), Nt.Wds.snoc(ls, w), s2, Ss.Fix.fs(x)), is.some(u, y, t1, Sv.tree.word(Re.Tree.of(u), i, y, Sp.tree.value(u), holds)))),
        leaf.go(x, fine, 1n+p, c, room, env, k, m, ls, h, e, fs, at, u, i, live, after, y, holds, g1, ge, ih))

def leaf.open(h: Ss.Here, +t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +w: Nt.Wd, holds: Ss.Here.holds(h, Gc.Tree.cell{t, d, zs}, w)) -> Gc.Alt(Ah.Flat(Gc.Tree.cell{t, d, zs}, Sf.Here.mem(h), w), Sh.Here.cell(h, t, d, zs, w)):
  match h:
    case Ss.Here{+mm, _, _, +new, +old}:
      Ah.open(t, d, zs, mm, new, old, w, holds)

def leaf.pointer(h: Ss.Here, +t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +w: Nt.Wd, c: Sh.Here.cell(h, t, d, zs, w)) -> {Nt.Test.run(Nt.Test.ptr{}, w, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}:
  match h:
    case Ss.Here{+mm, _, _, +new, +old}:
      ptr.is(t, d, w, Ah.pointer(t, d, zs, mm, new, old, w, c))

def leaf.steps(n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +c: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Sl.Row.most(), room)), +u: Fl.Val, +l: Nat, +w: Nt.Wd, +g: {Nt.State.exp(Ss.Here.state(h), Nt.Exp.loc{l}, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +t: {Nt.Test.run(Nt.Test.ptr{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>},
  +g1: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +t1: Ss.T(Fl.Val.is_term(u)), +ge: Ss.T(Re.Val.is_good(e, Re.Place.held{})), +d: Bool, +f: Ah.Flat(Gc.Tree.cell{Nd.Leaf(), d, Nd.One(Re.Tree.of(u))}, Sf.Here.mem(h), w), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q)) -> Hit(x, n, c, ls, h, e, fs, Fl.Val.con{u, Fl.Val.nil{}}, Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{l}], Sn.Gen.code(Sl.Code.gen(c, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}):
  match n:
    case 0n:
      Sn.ends.more(x, Sn.Code.steps(x), 1n, 0n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.con{u, Fl.Val.nil{}}), fs}}, Nt.Ins.run(0n, Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{l}], Sn.Gen.code(Sl.Code.gen(c, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)),
        Sr.res.fix(Nt.State.test(Ss.Here.state(h), Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), ls), False{}, Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{Nt.Exp.loc{l}, 0n}, ls), w => Nt.Ins.run(0n, Sn.Gen.code(Sl.Code.gen(c, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), Nt.Wds.snoc(ls, w), Ss.Here.state(h), Ss.Fix.fs(x)), u => Nt.Res.more{},
          Sn.test.one(h, Nt.Test.ptr{}, Nt.Exp.loc{l}, ls, w, False{}, g, t)), {==})
    case 1n+(+p):
      leaf.flat(x, fine, p, c, room, env, k, m, ls, h, e, fs, at, u, l, w, g, t, g1, t1, ge, ih, Nd.leaf(x, fine, h, Sa.at.live(x, Nat.add(Sl.Row.most(), room), env, k, m, ls, h, e, fs, at), Sa.at.room(x, Sl.Row.most(), room, env, k, m, ls, h, e, fs, at, {==}), d, Re.Tree.of(u), w, f, p))

def leaf.by(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +c: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Sl.Row.most(), room)), +u: Fl.Val, +l: Nat, +w: Nt.Wd, +g: {Nt.State.exp(Ss.Here.state(h), Nt.Exp.loc{l}, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.nil{}}, Re.Place.fields{})), +ge: Ss.T(Re.Val.is_good(e, Re.Place.held{})), +d: Bool, ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q), o: Gc.Alt(Ah.Flat(Gc.Tree.cell{Nd.Leaf(), d, Nd.One(Re.Tree.of(u))}, Sf.Here.mem(h), w), Sh.Here.cell(h, Nd.Leaf(), d, Nd.One(Re.Tree.of(u)), w))) -> Hit(x, n, c, ls, h, e, fs, Fl.Val.con{u, Fl.Val.nil{}}, Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{l}], Sn.Gen.code(Sl.Code.gen(c, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}):
  match o:
    case Inl{+f}:
      leaf.steps(n, x, fine, c, room, env, k, m, ls, h, e, fs, at, u, l, w, g, ptr.not(Gc.Tree.cell{Nd.Leaf(), d, Nd.One(Re.Tree.of(u))}, Sf.Here.mem(h), w, f), first.good(u, Fl.Val.nil{}, good), first.term(u, Fl.Val.nil{}, good), ge, d, f, ih)
    case Inr{+q}:
      leaf.cell(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, l, w, g, leaf.pointer(h, Nd.Leaf(), d, Nd.One(Re.Tree.of(u)), w, q),
        Sh.load.cell(x, fine, h, Sa.at.live(x, Nat.add(Sl.Row.most(), room), env, k, m, ls, h, e, fs, at), Nd.Leaf(), d, Nd.One(Re.Tree.of(u)), w, q, 0n, Re.Tree.of(u), {==}, Sp.tree.value(u), Nt.Exp.loc{l}, ls, g), first.good(u, Fl.Val.nil{}, good), ge, ih)

def leaf.at(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +c: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Sl.Row.most(), room)), +u: Fl.Val, +l: Nat, +w: Nt.Wd, +g: {Nt.State.exp(Ss.Here.state(h), Nt.Exp.loc{l}, ls) == Some{w} : Maybe<&2, Nt.Wd>}, holds: Ss.Here.holds(h, Re.Tree.of(Fl.Val.ctor{Sl.Name.leaf(), Fl.Val.con{u, Fl.Val.nil{}}}), w), +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.nil{}}, Re.Place.fields{})), +ge: Ss.T(Re.Val.is_good(e, Re.Place.held{})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q)) -> Hit(x, n, c, ls, h, e, fs, Fl.Val.con{u, Fl.Val.nil{}}, Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{l}], Sn.Gen.code(Sl.Code.gen(c, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}):
  +d = Fl.Val.is_data(Fl.Val.ctor{Sl.Name.leaf(), Fl.Val.con{u, Fl.Val.nil{}}})
  leaf.by(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, l, w, g, good, ge, d, ih, leaf.open(h, Nd.Leaf(), d, Nd.One(Re.Tree.of(u)), w, holds))

def get.new(+x: Ss.Fix, +a: Nat, p: Sp.Pt, at: Sp.At(x, p, a), +w: Nt.Wd, +i: Ss.Here) -> {Nt.State.exp(Ss.Here.state(i), Nt.Exp.loc{Sp.Pt.n(p)}, Sp.Pt.ls(Sp.Pt.local(p, w, i))) == Some{w} : Maybe<&2, Nt.Wd>}:
  match p at:
    case Sp.Pt{+env, +k, +n, +ls, +h, +e, +fs} Tuple{_, Tuple{_, Tuple{+len, _}}}:
      Se.exp.loc(i, n, Nt.Wds.snoc(ls, w), w, (%len : {Nt.Wds.get(Nt.Wds.snoc(ls, w), _) == Some{w} : Maybe<&2, Nt.Wd>}; Se.get.last(ls, w)))

# the word of ea, which is no local, gets one
def node.let(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +c: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +u: Fl.Val, +v: Fl.Val, +ea: Nt.Exp, +w: Nt.Wd, g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{w} : Maybe<&2, Nt.Wd>}, holds: Ss.Here.holds(h, Re.Tree.of(Fl.Val.ctor{Sl.Name.node(), Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}}), w), +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, Re.Place.fields{})), +ge: Ss.T(Re.Val.is_good(e, Re.Place.held{})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q)) -> Hit(x, n, c, ls, h, e, fs, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, Sn.Gen.code(Sl.Gen.with(Sl.Gen.with(Sl.Code.gen(c, Sl.Env.with([Nt.Exp.loc{1n+m}, Nt.Exp.loc{2n+m}], env), k, 3n+m), 0n, i => Nt.Ins.let{Sl.Exp.half(m, True{}), Nt.Ins.let{Sl.Exp.half(m, False{}), i}}), 0n, i => Nt.Ins.let{ea, i}))):
  St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}), fs}}, Sl.Gen.with(Sl.Code.gen(c, Sl.Env.with([Nt.Exp.loc{1n+m}, Nt.Exp.loc{2n+m}], env), k, 3n+m), 0n, i => Nt.Ins.let{Sl.Exp.half(m, True{}), Nt.Ins.let{Sl.Exp.half(m, False{}), i}}), 0n, i => Nt.Ins.let{ea, i}, ls, Ss.Here.state(h), Ss.Fix.fs(x),
    St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}), fs}}, Nt.Ins.run(n, Nt.Ins.let{ea, Sn.Gen.code(Sl.Gen.with(Sl.Code.gen(c, Sl.Env.with([Nt.Exp.loc{1n+m}, Nt.Exp.loc{2n+m}], env), k, 3n+m), 0n, i => Nt.Ins.let{Sl.Exp.half(m, True{}), Nt.Ins.let{Sl.Exp.half(m, False{}), i}}))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Sn.Gen.code(Sl.Gen.with(Sl.Code.gen(c, Sl.Env.with([Nt.Exp.loc{1n+m}, Nt.Exp.loc{2n+m}], env), k, 3n+m), 0n, i => Nt.Ins.let{Sl.Exp.half(m, True{}), Nt.Ins.let{Sl.Exp.half(m, False{}), i}})), Nt.Wds.snoc(ls, w), Ss.Here.state(h), Ss.Fix.fs(x)),
      Sr.run.let(n, ea, Sn.Gen.code(Sl.Gen.with(Sl.Code.gen(c, Sl.Env.with([Nt.Exp.loc{1n+m}, Nt.Exp.loc{2n+m}], env), k, 3n+m), 0n, i => Nt.Ins.let{Sl.Exp.half(m, True{}), Nt.Ins.let{Sl.Exp.half(m, False{}), i}})), ls, Ss.Here.state(h), Ss.Fix.fs(x), w, g),
      node.at(x, fine, n, c, room, env, k, 1n+m, Nt.Wds.snoc(ls, w), h, e, fs, Sp.at.local(x, 0n, room, Sp.Pt{env, k, m, ls, h, e, fs}, at, w, h, Sa.at.live(x, room, env, k, m, ls, h, e, fs, at), Sh.after.refl(h)), u, v, m, w, get.new(x, room, Sp.Pt{env, k, m, ls, h, e, fs}, at, w, h), holds, good, ge, ih)))

def node.hit(s: Sl.Fields, ea: Nt.Exp, +r: Nat, +j: List<&2, Word(8n)>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +c: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +u: Fl.Val, +v: Fl.Val, +w: Nt.Wd, +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(Fl.Val.ctor{Sl.Name.node(), Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}}), w), +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, Re.Place.fields{})), +ge: Ss.T(Re.Val.is_good(e, Re.Place.held{})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q)) -> Hit(x, n, c, ls, h, e, fs, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, Sn.Gen.code(Sl.Arm.gen(s, Sl.Tree.node{}, r, j, ea, m, env, env2 => n2 => Sl.Code.gen(c, env2, k, n2)))):
  match s ea:
    case Sl.Fields.load{} Nt.Exp.loc{+l}:
      node.at(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, v, l, w, g, holds, good, ge, ih)
    case Sl.Fields.load{} Nt.Exp.imm{+w1}:
      node.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, v, Nt.Exp.imm{w1}, w, g, holds, good, ge, ih)
    case Sl.Fields.load{} Nt.Exp.load{+x1, +i1}:
      node.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, v, Nt.Exp.load{x1, i1}, w, g, holds, good, ge, ih)
    case Sl.Fields.load{} Nt.Exp.reg{+i1}:
      node.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, v, Nt.Exp.reg{i1}, w, g, holds, good, ge, ih)
    case Sl.Fields.load{} Nt.Exp.field{+k1, +x1, +i1}:
      node.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, v, Nt.Exp.field{k1, x1, i1}, w, g, holds, good, ge, ih)
    case Sl.Fields.load{} Nt.Exp.byte{+x1, +y1}:
      node.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, v, Nt.Exp.byte{x1, y1}, w, g, holds, good, ge, ih)
    case Sl.Fields.load{} Nt.Exp.op{+o1, +x1, +y1}:
      node.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, v, Nt.Exp.op{o1, x1, y1}, w, g, holds, good, ge, ih)
    case Sl.Fields.load{} Nt.Exp.if{+o1, +x1, +y1, +u1, +v1}:
      node.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, v, Nt.Exp.if{o1, x1, y1, u1, v1}, w, g, holds, good, ge, ih)
    case Sl.Fields.let{} Nt.Exp.loc{+l}:
      node.at(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, v, l, w, g, holds, good, ge, ih)
    case Sl.Fields.let{} Nt.Exp.imm{+w1}:
      node.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, v, Nt.Exp.imm{w1}, w, g, holds, good, ge, ih)
    case Sl.Fields.let{} Nt.Exp.load{+x1, +i1}:
      node.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, v, Nt.Exp.load{x1, i1}, w, g, holds, good, ge, ih)
    case Sl.Fields.let{} Nt.Exp.reg{+i1}:
      node.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, v, Nt.Exp.reg{i1}, w, g, holds, good, ge, ih)
    case Sl.Fields.let{} Nt.Exp.field{+k1, +x1, +i1}:
      node.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, v, Nt.Exp.field{k1, x1, i1}, w, g, holds, good, ge, ih)
    case Sl.Fields.let{} Nt.Exp.byte{+x1, +y1}:
      node.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, v, Nt.Exp.byte{x1, y1}, w, g, holds, good, ge, ih)
    case Sl.Fields.let{} Nt.Exp.op{+o1, +x1, +y1}:
      node.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, v, Nt.Exp.op{o1, x1, y1}, w, g, holds, good, ge, ih)
    case Sl.Fields.let{} Nt.Exp.if{+o1, +x1, +y1, +u1, +v1}:
      node.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, v, Nt.Exp.if{o1, x1, y1, u1, v1}, w, g, holds, good, ge, ih)

# the word of ea, which is no local, gets one
def leaf.let(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +c: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Sl.Row.most(), room)), +u: Fl.Val, +ea: Nt.Exp, +w: Nt.Wd, g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{w} : Maybe<&2, Nt.Wd>}, holds: Ss.Here.holds(h, Re.Tree.of(Fl.Val.ctor{Sl.Name.leaf(), Fl.Val.con{u, Fl.Val.nil{}}}), w), +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.nil{}}, Re.Place.fields{})), +ge: Ss.T(Re.Val.is_good(e, Re.Place.held{})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q)) -> Hit(x, n, c, ls, h, e, fs, Fl.Val.con{u, Fl.Val.nil{}}, Sn.Gen.code(Sl.Gen.with(Sl.Gen.with(Sl.Code.gen(c, Sl.Env.snoc(env, Nt.Exp.loc{1n+m}), k, 1n+1n+m), Sl.Row.most(), i => Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{m}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{m}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{m}], i}), 0n, i => Nt.Ins.let{ea, i}))):
  St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.con{u, Fl.Val.nil{}}), fs}}, Sl.Gen.with(Sl.Code.gen(c, Sl.Env.snoc(env, Nt.Exp.loc{1n+m}), k, 1n+1n+m), Sl.Row.most(), i => Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{m}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{m}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{m}], i}), 0n, i => Nt.Ins.let{ea, i}, ls, Ss.Here.state(h), Ss.Fix.fs(x),
    St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.con{u, Fl.Val.nil{}}), fs}}, Nt.Ins.run(n, Nt.Ins.let{ea, Sn.Gen.code(Sl.Gen.with(Sl.Code.gen(c, Sl.Env.snoc(env, Nt.Exp.loc{1n+m}), k, 1n+1n+m), Sl.Row.most(), i => Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{m}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{m}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{m}], i}))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Sn.Gen.code(Sl.Gen.with(Sl.Code.gen(c, Sl.Env.snoc(env, Nt.Exp.loc{1n+m}), k, 1n+1n+m), Sl.Row.most(), i => Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{m}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{m}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{m}], i})), Nt.Wds.snoc(ls, w), Ss.Here.state(h), Ss.Fix.fs(x)),
      Sr.run.let(n, ea, Sn.Gen.code(Sl.Gen.with(Sl.Code.gen(c, Sl.Env.snoc(env, Nt.Exp.loc{1n+m}), k, 1n+1n+m), Sl.Row.most(), i => Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{m}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{m}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{m}], i})), ls, Ss.Here.state(h), Ss.Fix.fs(x), w, g),
      St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.con{u, Fl.Val.nil{}}), fs}}, Sl.Code.gen(c, Sl.Env.snoc(env, Nt.Exp.loc{1n+m}), k, 1n+1n+m), Sl.Row.most(), i => Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{m}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{m}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{m}], i}, Nt.Wds.snoc(ls, w), Ss.Here.state(h), Ss.Fix.fs(x), leaf.at(x, fine, n, c, room, env, k, 1n+m, Nt.Wds.snoc(ls, w), h, e, fs, Sp.at.local(x, 0n, Nat.add(Sl.Row.most(), room), Sp.Pt{env, k, m, ls, h, e, fs}, at, w, h, Sa.at.live(x, Nat.add(Sl.Row.most(), room), env, k, m, ls, h, e, fs, at), Sh.after.refl(h)), u, m, w, get.new(x, Nat.add(Sl.Row.most(), room), Sp.Pt{env, k, m, ls, h, e, fs}, at, w, h), holds, good, ge, ih))))

def leaf.hit(s: Sl.Fields, ea: Nt.Exp, +r: Nat, +j: List<&2, Word(8n)>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +c: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Sl.Row.most(), room)), +u: Fl.Val, +w: Nt.Wd, +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(Fl.Val.ctor{Sl.Name.leaf(), Fl.Val.con{u, Fl.Val.nil{}}}), w), +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.nil{}}, Re.Place.fields{})), +ge: Ss.T(Re.Val.is_good(e, Re.Place.held{})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q)) -> Hit(x, n, c, ls, h, e, fs, Fl.Val.con{u, Fl.Val.nil{}}, Sn.Gen.code(Sl.Arm.gen(s, Sl.Tree.leaf{}, r, j, ea, m, env, env2 => n2 => Sl.Code.gen(c, env2, k, n2)))):
  match s ea:
    case Sl.Fields.load{} Nt.Exp.loc{+l}:
      St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.con{u, Fl.Val.nil{}}), fs}}, Sl.Code.gen(c, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m), Sl.Row.most(), i => Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{l}], i}, ls, Ss.Here.state(h), Ss.Fix.fs(x), leaf.at(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, l, w, g, holds, good, ge, ih))
    case Sl.Fields.load{} Nt.Exp.imm{+w1}:
      leaf.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, Nt.Exp.imm{w1}, w, g, holds, good, ge, ih)
    case Sl.Fields.load{} Nt.Exp.load{+x1, +i1}:
      leaf.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, Nt.Exp.load{x1, i1}, w, g, holds, good, ge, ih)
    case Sl.Fields.load{} Nt.Exp.reg{+i1}:
      leaf.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, Nt.Exp.reg{i1}, w, g, holds, good, ge, ih)
    case Sl.Fields.load{} Nt.Exp.field{+k1, +x1, +i1}:
      leaf.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, Nt.Exp.field{k1, x1, i1}, w, g, holds, good, ge, ih)
    case Sl.Fields.load{} Nt.Exp.byte{+x1, +y1}:
      leaf.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, Nt.Exp.byte{x1, y1}, w, g, holds, good, ge, ih)
    case Sl.Fields.load{} Nt.Exp.op{+o1, +x1, +y1}:
      leaf.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, Nt.Exp.op{o1, x1, y1}, w, g, holds, good, ge, ih)
    case Sl.Fields.load{} Nt.Exp.if{+o1, +x1, +y1, +u1, +v1}:
      leaf.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, Nt.Exp.if{o1, x1, y1, u1, v1}, w, g, holds, good, ge, ih)
    case Sl.Fields.let{} Nt.Exp.loc{+l}:
      St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, Fl.Val.append(e, Fl.Val.con{u, Fl.Val.nil{}}), fs}}, Sl.Code.gen(c, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m), Sl.Row.most(), i => Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{l}], i}, ls, Ss.Here.state(h), Ss.Fix.fs(x), leaf.at(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, l, w, g, holds, good, ge, ih))
    case Sl.Fields.let{} Nt.Exp.imm{+w1}:
      leaf.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, Nt.Exp.imm{w1}, w, g, holds, good, ge, ih)
    case Sl.Fields.let{} Nt.Exp.load{+x1, +i1}:
      leaf.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, Nt.Exp.load{x1, i1}, w, g, holds, good, ge, ih)
    case Sl.Fields.let{} Nt.Exp.reg{+i1}:
      leaf.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, Nt.Exp.reg{i1}, w, g, holds, good, ge, ih)
    case Sl.Fields.let{} Nt.Exp.field{+k1, +x1, +i1}:
      leaf.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, Nt.Exp.field{k1, x1, i1}, w, g, holds, good, ge, ih)
    case Sl.Fields.let{} Nt.Exp.byte{+x1, +y1}:
      leaf.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, Nt.Exp.byte{x1, y1}, w, g, holds, good, ge, ih)
    case Sl.Fields.let{} Nt.Exp.op{+o1, +x1, +y1}:
      leaf.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, Nt.Exp.op{o1, x1, y1}, w, g, holds, good, ge, ih)
    case Sl.Fields.let{} Nt.Exp.if{+o1, +x1, +y1, +u1, +v1}:
      leaf.let(x, fine, n, c, room, env, k, m, ls, h, e, fs, at, u, Nt.Exp.if{o1, x1, y1, u1, v1}, w, g, holds, good, ge, ih)

