import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as Th
import ../live.bend as Lv
import ../claims.bend as Cl
import ../ends.bend as En
import ./run_live_alive.bend as A
import ./run_live_subst.bend as Sb
import ./run_live_steps.bend as St
import ./run_live.bend as Rl
import ./run_ends_size.bend as Z
import ./run_ends_call.bend as Ca
import ./run_ends_order.bend as O
import ./run_ends_labels.bend as L
import ./run_ends_leaf.bend as Le
import ./run_ends_walk.bend as Wa
import ./run_ends_value.bend as V

# A step lowers the labels
# ========================
#
# Lean: ev.

# Parts
# -----

def lt.zero(+a: List<&2, List<&2, Nat>>, +b: List<&2, List<&2, Nat>>, h: O.Lt(a, b)) -> O.Lt(Con{L.Label.zero(), a}, Con{L.Label.zero(), b}):
  O.lt.left(Con{L.Label.zero(), Nil{}}, a, b, h)

def part.lt(q: Bk.Quan, +a: List<&2, List<&2, Nat>>, +b: List<&2, List<&2, Nat>>, hq: {Ev.Quan.live(q) == True{} : Bool}, h: O.Lt(a, b)) -> O.Lt(L.Quan.part(q, a), L.Quan.part(q, b)):
  match q:
    case Bk.Quan.Q0{}:
      K.ff(O.Lt(Nil{}, Nil{}), hq)
    case Bk.Quan.Q1{}:
      h
    case Bk.Quan.Q2{}:
      h

# more arguments give no larger labels
def more.le(+t: Bk.Term, +ds: List<&2, Bk.Def>, +ys: List<&2, Maybe<&2, Nat>>) -> O.Le(L.Term.labels(t, ds, ys), L.Term.labels(t, ds, Nil{})):
  L.labels.le(t, ds, ys, Nil{}, L.nil.sizes(ys))

# an argument that has a step has no size
def size.none(q: Bk.Quan, +ds: List<&2, Bk.Def>, +x: Bk.Term, hq: {Ev.Quan.live(q) == True{} : Bool}, b: Bool, eb: {Ev.Eval.vals(ds, x, False{}) == b : Bool}, n: @z: {Ev.Eval.vals(ds, x, False{}) == True{} : Bool} -> {False{} == True{} : Bool}) -> {Z.Arg.size(ds, q, x) == None{} : Maybe<&2, Nat>}:
  match q b:
    case Bk.Quan.Q0{} _:
      K.ff({Some{0n} == None{} : Maybe<&2, Nat>}, hq)
    case Bk.Quan.Q1{} True{}:
      K.ff({Z.Arg.size(ds, Bk.Quan.Q1{}, x) == None{} : Maybe<&2, Nat>}, n(eb))
    case Bk.Quan.Q2{} True{}:
      K.ff({Z.Arg.size(ds, Bk.Quan.Q2{}, x) == None{} : Maybe<&2, Nat>}, n(eb))
    case Bk.Quan.Q1{} False{}:
      (%Equal.sym(Bool, Ev.Eval.vals(ds, x, False{}), False{}, eb) : {Z.Size.if(Bool.and(_, Th.Term.is_closed(x, 0n)), Z.Term.size(x)) == None{} : Maybe<&2, Nat>}; {==})
    case Bk.Quan.Q2{} False{}:
      (%Equal.sym(Bool, Ev.Eval.vals(ds, x, False{}), False{}, eb) : {Z.Size.if(Bool.and(_, Th.Term.is_closed(x, 0n)), Z.Term.size(x)) == None{} : Maybe<&2, Nat>}; {==})

def size.any(-a: Maybe<&2, Nat>, -b: Maybe<&2, Nat>, h: {b == None{} : Maybe<&2, Nat>}) -> L.Size.le(a, b):
  %Equal.sym(Maybe<&2, Nat>, b, None{}, h) : L.Size.le(a, _)
  Unit{}

# a term put in for the variable of a binder
def inst.le(+p: Bk.Quan, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +ds: List<&2, Bk.Def>, +ys: List<&2, Maybe<&2, Nat>>, +h: {Lv.Quan.allows(p, Lv.Term.uses(f, 0n)) == True{} : Bool}, +hb: {Bool.and(Ev.Quan.lives_as(p, q), Ev.Quan.fits(p, x)) == True{} : Bool}, +cx: {Th.Term.is_closed(x, 0n) == True{} : Bool}) -> O.Le(L.Term.labels(Ev.Term.inst(f, x), ds, ys), List.append(&2, List<&2, Nat>, L.Term.labels(f, ds, Nil{}), L.Quan.part(q, L.Term.labels(x, ds, Nil{})))):
  O.le.trans(L.Term.labels(Ev.Term.inst(f, x), ds, ys), List.append(&2, List<&2, Nat>, L.Term.own(f, ds, Con{x, Nil{}}, 0n, ys), L.Term.bud(f, ds, Con{x, Nil{}}, 0n)), List.append(&2, List<&2, Nat>, L.Term.labels(f, ds, Nil{}), L.Quan.part(q, L.Term.labels(x, ds, Nil{}))), L.subst.le(f, ds, Con{x, Nil{}}, 0n, ys, K.and.i(Th.Term.is_closed(x, 0n), True{}, cx, {==})),
    O.le.app(L.Term.own(f, ds, Con{x, Nil{}}, 0n, ys), L.Term.labels(f, ds, Nil{}), L.Term.bud(f, ds, Con{x, Nil{}}, 0n), L.Quan.part(q, L.Term.labels(x, ds, Nil{})), L.own.le(f, ds, Con{x, Nil{}}, 0n, ys, Nil{}, L.nil.sizes(ys)),
      (%L.bud.none(f, ds, 1n) : O.Le(L.Term.bud(f, ds, Con{x, Nil{}}, 0n), List.append(&2, List<&2, Nat>, _, L.Quan.part(q, L.Term.labels(x, ds, Nil{})))); Wa.bind.le(p, q, f, x, ds, Nil{}, h, hb))))

def tup.labels(r: Bk.Quan, q: Bk.Quan, +a: List<&2, List<&2, Nat>>, +b: List<&2, List<&2, Nat>>, hq: {Ev.Quan.live(q) == True{} : Bool}) -> O.Le(List.append(&2, List<&2, Nat>, L.Quan.part(Ev.Quan.fld(r, q), a), L.Quan.part(q, b)), L.Quan.part(q, List.append(&2, List<&2, Nat>, L.Quan.part(r, a), b))):
  match r q:
    case +r Bk.Quan.Q0{}:
      K.ff(O.Le(List.append(&2, List<&2, Nat>, L.Quan.part(Ev.Quan.fld(r, Bk.Quan.Q0{}), a), Nil{}), Nil{}), hq)
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      O.le.refl(b)
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      O.le.refl(b)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      O.le.refl(List.append(&2, List<&2, Nat>, a, b))
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      O.le.refl(List.append(&2, List<&2, Nat>, a, b))
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      O.le.refl(List.append(&2, List<&2, Nat>, a, b))
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      O.le.refl(List.append(&2, List<&2, Nat>, a, b))

# The def of a call
# -----------------

# the def of the name k, with the body v, is at the index j of rest, and it is short
type Place<-rest: List<&2, Bk.Def>, -ds: List<&2, Bk.Def>, -i: Nat, -k: List<&2, Word(8n)>, -v: Bk.Term> is Data:
  Place{j: Nat, ej: {Lv.Book.index(rest, k) == Some{j} : Maybe<&2, Nat>}, sh: {En.Term.is_short(v, 8n, Lv.Guard{ds, Nat.add(j, i), Nil{}, Nil{}, Nil{}}, Nil{}) == True{} : Bool}}

def place.next(-n1: List<&2, Word(8n)>, -T1: Bk.Term, -v1: Bk.Term, -o1: Bool, -tail: List<&2, Bk.Def>, -ds: List<&2, Bk.Def>, +i: Nat, -k: List<&2, Word(8n)>, -v: Bk.Term, eb: {Sd.Name.is_eq(n1, k) == False{} : Bool}, p: Place<tail, ds, 1n+i, k, v>) -> Place<Con{Bk.Def{n1, T1, v1, o1}, tail}, ds, i, k, v>:
  match p:
    case Place{+j, +ej, sh}:
      Place{1n+j, (%Equal.sym(Bool, Sd.Name.is_eq(n1, k), False{}, eb) : {Lv.Book.index.if(_, Lv.Book.index(tail, k)) == Some{1n+j} : Maybe<&2, Nat>}; %Equal.sym(Maybe<&2, Nat>, Lv.Book.index(tail, k), Some{j}, ej) : {Lv.Book.index.if(False{}, _) == Some{1n+j} : Maybe<&2, Nat>}; {==}),
        (%K.add.succ(j, i) : {En.Term.is_short(v, 8n, Lv.Guard{ds, _, Nil{}, Nil{}, Nil{}}, Nil{}) == True{} : Bool}; sh)}

def place.at(b: Bool, +n1: List<&2, Word(8n)>, +T1: Bk.Term, +v1: Bk.Term, +o1: Bool, +tail: List<&2, Bk.Def>, +i: Nat, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool, eb: {Sd.Name.is_eq(n1, k) == b : Bool}, h: {Bool.and(En.Term.is_short(v1, 8n, Lv.Guard{ds, i, Nil{}, Nil{}, Nil{}}, Nil{}), En.Defs.are_short(tail, 1n+i, ds)) == True{} : Bool}, e: {Ev.Book.get.if(b, Bk.Def{n1, T1, v1, o1}, Ev.Book.get(tail, k)) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}, r: @y: {En.Defs.are_short(tail, 1n+i, ds) == True{} : Bool} -> @z: {Ev.Book.get(tail, k) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>} -> Place<tail, ds, 1n+i, k, v>) -> Place<Con{Bk.Def{n1, T1, v1, o1}, tail}, ds, i, k, v>:
  match b:
    case True{}:
      %{(%e : {v1 == Rl.got.body(_, v1) : Bk.Term}; {==}) : {v1 == v : Bk.Term}} : Place<Con{Bk.Def{n1, T1, v1, o1}, tail}, ds, i, k, _>
      Place{0n, (%Equal.sym(Bool, Sd.Name.is_eq(n1, k), True{}, eb) : {Lv.Book.index.if(_, Lv.Book.index(tail, k)) == Some{0n} : Maybe<&2, Nat>}; {==}), K.and.l(En.Term.is_short(v1, 8n, Lv.Guard{ds, i, Nil{}, Nil{}, Nil{}}, Nil{}), En.Defs.are_short(tail, 1n+i, ds), h)}
    case False{}:
      place.next(n1, T1, v1, o1, tail, ds, i, k, v, eb, r(K.and.r(En.Term.is_short(v1, 8n, Lv.Guard{ds, i, Nil{}, Nil{}, Nil{}}, Nil{}), En.Defs.are_short(tail, 1n+i, ds), h), e))

def place(rest: List<&2, Bk.Def>, +i: Nat, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool, h: {En.Defs.are_short(rest, i, ds) == True{} : Bool}, e: {Ev.Book.get(rest, k) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}) -> Place<rest, ds, i, k, v>:
  match rest:
    case Nil{}:
      Rl.get.none(Place<Nil{}, ds, i, k, v>, Bk.Def{n, T, v, o}, e)
    case Con{Bk.Def{+n1, +T1, +v1, +o1}, +tail}:
      place.at(Sd.Name.is_eq(n1, k), n1, T1, v1, o1, tail, i, ds, k, n, T, v, o, {==}, h, e, y => z => place(tail, 1n+i, ds, k, n, T, v, o, y, z))

# The arguments of a call
# -----------------------

def good.closed(xs: List<&2, Ev.Arg>, +ds: List<&2, Bk.Def>, h: {Rl.Args.good(xs, ds) == True{} : Bool}) -> {Wa.Args.closed(xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{Ev.Arg{+q, +x}, +rest}:
      +hh = {h : {Bool.and(Bool.and(Th.Term.is_closed(x, 0n), A.Quan.when(q, A.Term.alive(x, ds, Nil{}))), Rl.Args.good(rest, ds)) == True{} : Bool}}
      K.and.i(Th.Term.is_closed(x, 0n), Wa.Args.closed(rest), K.and.l(Th.Term.is_closed(x, 0n), A.Quan.when(q, A.Term.alive(x, ds, Nil{})), K.and.l(Bool.and(Th.Term.is_closed(x, 0n), A.Quan.when(q, A.Term.alive(x, ds, Nil{}))), Rl.Args.good(rest, ds), hh)), good.closed(rest, ds, K.and.r(Bool.and(Th.Term.is_closed(x, 0n), A.Quan.when(q, A.Term.alive(x, ds, Nil{}))), Rl.Args.good(rest, ds), hh)))

def or.when(q: Bk.Quan, -b: Bool, h: {Bool.or(Bool.not(Ev.Quan.live(q)), b) == True{} : Bool}) -> {A.Quan.when(q, b) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      h
    case Bk.Quan.Q2{}:
      h

def args.vals(+t: Bk.Term, +xs: List<&2, Ev.Arg>, +ds: List<&2, Bk.Def>, +h: {Ev.Eval.vals(ds, t, True{}) == True{} : Bool}, +g: {Wa.Args.vals(xs, ds) == True{} : Bool}) -> {Wa.Args.vals(Ev.Term.args(t, xs), ds) == True{} : Bool}:
  match t:
    case Bk.Term.Var{+z0}:
      g
    case Bk.Term.Ref{+z0}:
      g
    case Bk.Term.Ann{+z0, +z1}:
      g
    case Bk.Term.Let{+z0, +z1, +z2}:
      g
    case Bk.Term.Typ{+z0}:
      g
    case Bk.Term.Min{+z0, +z1}:
      g
    case Bk.Term.All{+z0, +z1, +z2}:
      g
    case Bk.Term.Lam{+z0, +z1}:
      g
    case Bk.Term.App{+z0, +z1, +z2}:
      args.vals(z1, Con{Ev.Arg{z0, z2}, xs}, ds, K.and.l(Ev.Eval.vals(ds, z1, True{}), Bool.or(Bool.not(Ev.Quan.live(z0)), Ev.Eval.vals(ds, z2, False{})), h), K.and.i(A.Quan.when(z0, Ev.Eval.vals(ds, z2, False{})), Wa.Args.vals(xs, ds), or.when(z0, Ev.Eval.vals(ds, z2, False{}), K.and.r(Ev.Eval.vals(ds, z1, True{}), Bool.or(Bool.not(Ev.Quan.live(z0)), Ev.Eval.vals(ds, z2, False{})), h)), g))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      g
    case Bk.Term.Tup{+z0, +z1, +z2}:
      g
    case Bk.Term.Prj{+z0}:
      g
    case Bk.Term.Enu{+z0}:
      g
    case Bk.Term.Lab{+z0}:
      g
    case Bk.Term.Mat{+z0, +z1, +z2}:
      g
    case Bk.Term.Efq{}:
      g
    case Bk.Term.Eql{+z0, +z1, +z2}:
      g
    case Bk.Term.Rfl{}:
      g
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      g

def sizes.app(xs: List<&2, Ev.Arg>, +ys: List<&2, Ev.Arg>, +ds: List<&2, Bk.Def>) -> {Z.Args.sizes(ds, List.append(&2, Ev.Arg, xs, ys)) == List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, xs), Z.Args.sizes(ds, ys)) : List<&2, Maybe<&2, Nat>>}:
  match xs:
    case Nil{}:
      {==}
    case Con{Ev.Arg{+q, +x}, +rest}:
      %sizes.app(rest, ys, ds) : {Con{Z.Arg.size(ds, q, x), Z.Args.sizes(ds, List.append(&2, Ev.Arg, rest, ys))} == Con{Z.Arg.size(ds, q, x), _} : List<&2, Maybe<&2, Nat>>}
      {==}

# the labels of a call: its own, and those of its arguments
def call.le(+t: Bk.Term, +zs: List<&2, Ev.Arg>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +i: Nat, hh: {Ev.Term.head(t) == Bk.Term.Ref{k} : Bk.Term}, ei: {Lv.Book.index(ds, k) == Some{i} : Maybe<&2, Nat>}) -> O.Le(Con{Z.Label.of(i, Z.Args.sizes(ds, List.append(&2, Ev.Arg, Ev.Term.args(t, Nil{}), zs))), L.Args.labels(Ev.Term.args(t, Nil{}), ds)}, L.Term.labels(t, ds, Z.Args.sizes(ds, zs))):
  %Equal.sym(List<&2, Maybe<&2, Nat>>, Z.Args.sizes(ds, List.append(&2, Ev.Arg, Ev.Term.args(t, Nil{}), zs)), List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, Ev.Term.args(t, Nil{})), Z.Args.sizes(ds, zs)), sizes.app(Ev.Term.args(t, Nil{}), zs, ds)) : O.Le(Con{Z.Label.of(i, _), L.Args.labels(Ev.Term.args(t, Nil{}), ds)}, L.Term.labels(t, ds, Z.Args.sizes(ds, zs)))
  O.le.trans(List.append(&2, List<&2, Nat>, L.Ref.labels(Some{i}, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, Ev.Term.args(t, Nil{})), Z.Args.sizes(ds, zs))), L.Args.labels(Ev.Term.args(t, Nil{}), ds)), List.append(&2, List<&2, Nat>, L.Term.labels(t, ds, Z.Args.sizes(ds, zs)), Nil{}), L.Term.labels(t, ds, Z.Args.sizes(ds, zs)), (%ei : O.Le(List.append(&2, List<&2, Nat>, L.Ref.labels(_, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, Ev.Term.args(t, Nil{})), Z.Args.sizes(ds, zs))), L.Args.labels(Ev.Term.args(t, Nil{}), ds)), List.append(&2, List<&2, Nat>, L.Term.labels(t, ds, Z.Args.sizes(ds, zs)), Nil{})); %hh : O.Le(List.append(&2, List<&2, Nat>, L.Head.labels(_, ds, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, Ev.Term.args(t, Nil{})), Z.Args.sizes(ds, zs))), L.Args.labels(Ev.Term.args(t, Nil{}), ds)), List.append(&2, List<&2, Nat>, L.Term.labels(t, ds, Z.Args.sizes(ds, zs)), Nil{})); L.head.le(t, Nil{}, ds, Z.Args.sizes(ds, zs))), L.app.nil.le(L.Term.labels(t, ds, Z.Args.sizes(ds, zs))))

def call.below(+ds: List<&2, Bk.Def>, +u: Bk.Term, +t: Bk.Term, +zs: List<&2, Ev.Arg>, +k: List<&2, Word(8n)>, +i: Nat, +v: Bk.Term, w: St.Walk<v, Nil{}, Ev.Term.args(t, Nil{}), u>, hh: {Ev.Term.head(t) == Bk.Term.Ref{k} : Bk.Term}, ei: {Lv.Book.index(ds, k) == Some{i} : Maybe<&2, Nat>}, sh: {En.Term.is_short(v, 8n, Lv.Guard{ds, i, Nil{}, Nil{}, Nil{}}, Nil{}) == True{} : Bool}, +gv: {Rl.Term.good(v, ds) == True{} : Bool}, +ga: {Rl.Args.good(Ev.Term.args(t, Nil{}), ds) == True{} : Bool}, va: {Wa.Args.vals(Ev.Term.args(t, Nil{}), ds) == True{} : Bool}) -> O.Lt(L.Term.labels(u, ds, Z.Args.sizes(ds, zs)), L.Term.labels(t, ds, Z.Args.sizes(ds, zs))):
  O.lt.le(L.Term.labels(u, ds, Z.Args.sizes(ds, zs)), Con{Z.Label.of(i, Z.Args.sizes(ds, List.append(&2, Ev.Arg, Ev.Term.args(t, Nil{}), zs))), L.Args.labels(Ev.Term.args(t, Nil{}), ds)}, L.Term.labels(t, ds, Z.Args.sizes(ds, zs)),
    Wa.walk.below(v, Nil{}, Ev.Term.args(t, Nil{}), u, w, v, Nil{}, Ev.Term.args(t, Nil{}), {==}, {==}, {==}, ds, i, List.append(&2, Ev.Arg, Ev.Term.args(t, Nil{}), zs), zs, L.Args.labels(Ev.Term.args(t, Nil{}), ds),
      Wa.Inv{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, {==}, Rl.good.c(v, ds, gv), Rl.good.a(v, ds, gv), good.closed(Ev.Term.args(t, Nil{}), ds, ga), sh, Unit{}, Unit{}, Unit{},
        (Equal.sym(List<&2, Ev.Arg>, Ca.Args.drop(List.append(&2, Ev.Arg, Ev.Term.args(t, Nil{}), zs), 0n), List.append(&2, Ev.Arg, Ev.Term.args(t, Nil{}), zs), Ca.drop.zero(List.append(&2, Ev.Arg, Ev.Term.args(t, Nil{}), zs))), va), (%Equal.sym(List<&2, List<&2, Nat>>, L.Term.bud(v, ds, Nil{}, 0n), Nil{}, L.bud.none(v, ds, 0n)) : O.Le(List.append(&2, List<&2, Nat>, _, L.Args.labels(Ev.Term.args(t, Nil{}), ds)), L.Args.labels(Ev.Term.args(t, Nil{}), ds)); O.le.refl(L.Args.labels(Ev.Term.args(t, Nil{}), ds)))}),
    call.le(t, zs, ds, k, i, hh, ei))

def call.place(+ds: List<&2, Bk.Def>, +u: Bk.Term, +t: Bk.Term, +zs: List<&2, Ev.Arg>, +k: List<&2, Word(8n)>, +v: Bk.Term, w: St.Walk<v, Nil{}, Ev.Term.args(t, Nil{}), u>, hh: {Ev.Term.head(t) == Bk.Term.Ref{k} : Bk.Term}, p: Place<ds, ds, 0n, k, v>, +gv: {Rl.Term.good(v, ds) == True{} : Bool}, +ga: {Rl.Args.good(Ev.Term.args(t, Nil{}), ds) == True{} : Bool}, va: {Wa.Args.vals(Ev.Term.args(t, Nil{}), ds) == True{} : Bool}) -> O.Lt(L.Term.labels(u, ds, Z.Args.sizes(ds, zs)), L.Term.labels(t, ds, Z.Args.sizes(ds, zs))):
  match p:
    case Place{+j, ej, sh}:
      call.below(ds, u, t, zs, k, j, v, w, hh, ej, (%K.add.zero(j) : {En.Term.is_short(v, 8n, Lv.Guard{ds, _, Nil{}, Nil{}, Nil{}}, Nil{}) == True{} : Bool}; sh), gv, ga, va)

# Steps
# -----

def good.part(q: Bk.Quan, +x: Bk.Term, +ds: List<&2, Bk.Def>, hq: {Ev.Quan.live(q) == True{} : Bool}, c: {Th.Term.is_closed(x, 0n) == True{} : Bool}, a: {A.Quan.when(q, A.Term.alive(x, ds, Nil{})) == True{} : Bool}) -> {Rl.Term.good(x, ds) == True{} : Bool}:
  Rl.good.of(x, ds, c, Le.when.on(q, A.Term.alive(x, ds, Nil{}), hq, a))

def lives.self(q: Bk.Quan) -> {Ev.Quan.lives_as(q, q) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

# a step of a good term lowers its labels, on any more arguments
def step.lower(+ds: List<&2, Bk.Def>, +book: {Cl.Book.is_live(ds) == True{} : Bool}, +short: {En.Book.is_short(ds) == True{} : Bool}, -t0: Bk.Term, -u: Bk.Term, s: St.Step<ds, t0, u>, +t: Bk.Term, +st: {t == t0 : Bk.Term}, +gt: {Rl.Term.good(t, ds) == True{} : Bool}, +zs: List<&2, Ev.Arg>, +u1: Bk.Term, +su: {u1 == u : Bk.Term}) -> O.Lt(L.Term.labels(u1, ds, Z.Args.sizes(ds, zs)), L.Term.labels(t, ds, Z.Args.sizes(ds, zs))):
  match s:
    case St.Step.ann{+x, +T, +et, +eu}:
      +e = {Equal.trans(Bk.Term, t, t0, Bk.Term.Ann{x, T}, st, et) : {t == Bk.Term.Ann{x, T} : Bk.Term}}
      %Equal.sym(Bk.Term, u1, x, Equal.trans(Bk.Term, u1, u, x, su, eu)) : O.Lt(L.Term.labels(_, ds, Z.Args.sizes(ds, zs)), L.Term.labels(t, ds, Z.Args.sizes(ds, zs)))
      %Equal.sym(Bk.Term, t, Bk.Term.Ann{x, T}, e) : O.Lt(L.Term.labels(x, ds, Z.Args.sizes(ds, zs)), L.Term.labels(_, ds, Z.Args.sizes(ds, zs)))
      L.lt.cons(L.Label.zero(), L.Term.labels(x, ds, Z.Args.sizes(ds, zs)), L.Term.labels(x, ds, Nil{}), more.le(x, ds, Z.Args.sizes(ds, zs)))
    case St.Step.app_f{+q, +f, +g, +x, s, +et, +eu}:
      +e = {Equal.trans(Bk.Term, t, t0, Bk.Term.App{q, f, x}, st, et) : {t == Bk.Term.App{q, f, x} : Bk.Term}}
      +gl = {(%e : {Rl.Term.good(_, ds) == True{} : Bool}; gt) : {Rl.Term.good(Bk.Term.App{q, f, x}, ds) == True{} : Bool}}
      +cc = {Rl.good.c(Bk.Term.App{q, f, x}, ds, gl) : {Th.Term.is_closed(Bk.Term.App{q, f, x}, 0n) == True{} : Bool}}
      +aa = {Rl.good.a(Bk.Term.App{q, f, x}, ds, gl) : {A.Term.alive(Bk.Term.App{q, f, x}, ds, Nil{}) == True{} : Bool}}
      %Equal.sym(Bk.Term, u1, Bk.Term.App{q, g, x}, Equal.trans(Bk.Term, u1, u, Bk.Term.App{q, g, x}, su, eu)) : O.Lt(L.Term.labels(_, ds, Z.Args.sizes(ds, zs)), L.Term.labels(t, ds, Z.Args.sizes(ds, zs)))
      %Equal.sym(Bk.Term, t, Bk.Term.App{q, f, x}, e) : O.Lt(L.Term.labels(Bk.Term.App{q, g, x}, ds, Z.Args.sizes(ds, zs)), L.Term.labels(_, ds, Z.Args.sizes(ds, zs)))
      O.lt.right(L.Term.labels(g, ds, Con{Z.Arg.size(ds, q, x), Z.Args.sizes(ds, zs)}), L.Term.labels(f, ds, Con{Z.Arg.size(ds, q, x), Z.Args.sizes(ds, zs)}), L.Quan.part(q, L.Term.labels(x, ds, Nil{})), step.lower(ds, book, short, f, g, s, f, {==}, Rl.good.of(f, ds, K.and.l(Th.Term.is_closed(f, 0n), Th.Term.is_closed(x, 0n), cc), K.and.l(A.Term.alive(f, ds, Nil{}), A.Quan.when(q, A.Term.alive(x, ds, Nil{})), aa)), Con{Ev.Arg{q, x}, zs}, g, {==}))
    case St.Step.app_x{+q, +f, +x, +y, +vf, +hq, +s, +et, +eu}:
      +e = {Equal.trans(Bk.Term, t, t0, Bk.Term.App{q, f, x}, st, et) : {t == Bk.Term.App{q, f, x} : Bk.Term}}
      +gl = {(%e : {Rl.Term.good(_, ds) == True{} : Bool}; gt) : {Rl.Term.good(Bk.Term.App{q, f, x}, ds) == True{} : Bool}}
      +cc = {Rl.good.c(Bk.Term.App{q, f, x}, ds, gl) : {Th.Term.is_closed(Bk.Term.App{q, f, x}, 0n) == True{} : Bool}}
      +aa = {Rl.good.a(Bk.Term.App{q, f, x}, ds, gl) : {A.Term.alive(Bk.Term.App{q, f, x}, ds, Nil{}) == True{} : Bool}}
      %Equal.sym(Bk.Term, u1, Bk.Term.App{q, f, y}, Equal.trans(Bk.Term, u1, u, Bk.Term.App{q, f, y}, su, eu)) : O.Lt(L.Term.labels(_, ds, Z.Args.sizes(ds, zs)), L.Term.labels(t, ds, Z.Args.sizes(ds, zs)))
      %Equal.sym(Bk.Term, t, Bk.Term.App{q, f, x}, e) : O.Lt(L.Term.labels(Bk.Term.App{q, f, y}, ds, Z.Args.sizes(ds, zs)), L.Term.labels(_, ds, Z.Args.sizes(ds, zs)))
      O.lt.app(L.Term.labels(f, ds, Con{Z.Arg.size(ds, q, y), Z.Args.sizes(ds, zs)}), L.Term.labels(f, ds, Con{Z.Arg.size(ds, q, x), Z.Args.sizes(ds, zs)}), L.Quan.part(q, L.Term.labels(y, ds, Nil{})), L.Quan.part(q, L.Term.labels(x, ds, Nil{})), L.labels.le(f, ds, Con{Z.Arg.size(ds, q, y), Z.Args.sizes(ds, zs)}, Con{Z.Arg.size(ds, q, x), Z.Args.sizes(ds, zs)}, (size.any(Z.Arg.size(ds, q, y), Z.Arg.size(ds, q, x), size.none(q, ds, x, hq, Ev.Eval.vals(ds, x, False{}), {==}, z => V.value.stuck(ds, x, y, s, x, {==}, z))), L.sizes.refl(Z.Args.sizes(ds, zs)))), part.lt(q, L.Term.labels(y, ds, Nil{}), L.Term.labels(x, ds, Nil{}), hq, step.lower(ds, book, short, x, y, s, x, {==}, good.part(q, x, ds, hq, K.and.r(Th.Term.is_closed(f, 0n), Th.Term.is_closed(x, 0n), cc), K.and.r(A.Term.alive(f, ds, Nil{}), A.Quan.when(q, A.Term.alive(x, ds, Nil{})), aa)), Nil{}, y, {==})))
    case St.Step.beta{+p, +f, +q, +x, +vx, +hb, +et, +eu}:
      +e = {Equal.trans(Bk.Term, t, t0, Bk.Term.App{q, Bk.Term.Lam{p, f}, x}, st, et) : {t == Bk.Term.App{q, Bk.Term.Lam{p, f}, x} : Bk.Term}}
      +gl = {(%e : {Rl.Term.good(_, ds) == True{} : Bool}; gt) : {Rl.Term.good(Bk.Term.App{q, Bk.Term.Lam{p, f}, x}, ds) == True{} : Bool}}
      +cc = {Rl.good.c(Bk.Term.App{q, Bk.Term.Lam{p, f}, x}, ds, gl) : {Th.Term.is_closed(Bk.Term.App{q, Bk.Term.Lam{p, f}, x}, 0n) == True{} : Bool}}
      +aa = {Rl.good.a(Bk.Term.App{q, Bk.Term.Lam{p, f}, x}, ds, gl) : {A.Term.alive(Bk.Term.App{q, Bk.Term.Lam{p, f}, x}, ds, Nil{}) == True{} : Bool}}
      %Equal.sym(Bk.Term, u1, Ev.Term.inst(f, x), Equal.trans(Bk.Term, u1, u, Ev.Term.inst(f, x), su, eu)) : O.Lt(L.Term.labels(_, ds, Z.Args.sizes(ds, zs)), L.Term.labels(t, ds, Z.Args.sizes(ds, zs)))
      %Equal.sym(Bk.Term, t, Bk.Term.App{q, Bk.Term.Lam{p, f}, x}, e) : O.Lt(L.Term.labels(Ev.Term.inst(f, x), ds, Z.Args.sizes(ds, zs)), L.Term.labels(_, ds, Z.Args.sizes(ds, zs)))
      L.lt.cons(L.Label.zero(), L.Term.labels(Ev.Term.inst(f, x), ds, Z.Args.sizes(ds, zs)), List.append(&2, List<&2, Nat>, L.Term.labels(f, ds, Nil{}), L.Quan.part(q, L.Term.labels(x, ds, Nil{}))), inst.le(p, q, f, x, ds, Z.Args.sizes(ds, zs), K.and.l(Lv.Quan.allows(p, Lv.Term.uses(f, 0n)), A.Term.alive(f, ds, Con{True{}, Nil{}}), K.and.l(A.Term.alive(Bk.Term.Lam{p, f}, ds, Nil{}), A.Quan.when(q, A.Term.alive(x, ds, Nil{})), aa)), hb, K.and.r(Th.Term.is_closed(f, 1n), Th.Term.is_closed(x, 0n), cc)))
    case St.Step.split{+h, +q, +r, +a, +b, +vx, +hq, +et, +eu}:
      +e = {Equal.trans(Bk.Term, t, t0, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}, st, et) : {t == Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}} : Bk.Term}}
      %Equal.sym(Bk.Term, u1, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h, a}, b}, Equal.trans(Bk.Term, u1, u, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h, a}, b}, su, eu)) : O.Lt(L.Term.labels(_, ds, Z.Args.sizes(ds, zs)), L.Term.labels(t, ds, Z.Args.sizes(ds, zs)))
      %Equal.sym(Bk.Term, t, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}, e) : O.Lt(L.Term.labels(Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h, a}, b}, ds, Z.Args.sizes(ds, zs)), L.Term.labels(_, ds, Z.Args.sizes(ds, zs)))
      L.lt.cons(L.Label.zero(), List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, L.Term.labels(h, ds, Con{Z.Arg.size(ds, Ev.Quan.fld(r, q), a), Con{Z.Arg.size(ds, q, b), Z.Args.sizes(ds, zs)}}), L.Quan.part(Ev.Quan.fld(r, q), L.Term.labels(a, ds, Nil{}))), L.Quan.part(q, L.Term.labels(b, ds, Nil{}))), List.append(&2, List<&2, Nat>, L.Term.labels(h, ds, Nil{}), L.Quan.part(q, List.append(&2, List<&2, Nat>, L.Quan.part(r, L.Term.labels(a, ds, Nil{})), L.Term.labels(b, ds, Nil{})))), O.le.trans(List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, L.Term.labels(h, ds, Con{Z.Arg.size(ds, Ev.Quan.fld(r, q), a), Con{Z.Arg.size(ds, q, b), Z.Args.sizes(ds, zs)}}), L.Quan.part(Ev.Quan.fld(r, q), L.Term.labels(a, ds, Nil{}))), L.Quan.part(q, L.Term.labels(b, ds, Nil{}))), List.append(&2, List<&2, Nat>, L.Term.labels(h, ds, Con{Z.Arg.size(ds, Ev.Quan.fld(r, q), a), Con{Z.Arg.size(ds, q, b), Z.Args.sizes(ds, zs)}}), List.append(&2, List<&2, Nat>, L.Quan.part(Ev.Quan.fld(r, q), L.Term.labels(a, ds, Nil{})), L.Quan.part(q, L.Term.labels(b, ds, Nil{})))), List.append(&2, List<&2, Nat>, L.Term.labels(h, ds, Nil{}), L.Quan.part(q, List.append(&2, List<&2, Nat>, L.Quan.part(r, L.Term.labels(a, ds, Nil{})), L.Term.labels(b, ds, Nil{})))), L.le.assoc(L.Term.labels(h, ds, Con{Z.Arg.size(ds, Ev.Quan.fld(r, q), a), Con{Z.Arg.size(ds, q, b), Z.Args.sizes(ds, zs)}}), L.Quan.part(Ev.Quan.fld(r, q), L.Term.labels(a, ds, Nil{})), L.Quan.part(q, L.Term.labels(b, ds, Nil{}))), O.le.app(L.Term.labels(h, ds, Con{Z.Arg.size(ds, Ev.Quan.fld(r, q), a), Con{Z.Arg.size(ds, q, b), Z.Args.sizes(ds, zs)}}), L.Term.labels(h, ds, Nil{}), List.append(&2, List<&2, Nat>, L.Quan.part(Ev.Quan.fld(r, q), L.Term.labels(a, ds, Nil{})), L.Quan.part(q, L.Term.labels(b, ds, Nil{}))), L.Quan.part(q, List.append(&2, List<&2, Nat>, L.Quan.part(r, L.Term.labels(a, ds, Nil{})), L.Term.labels(b, ds, Nil{}))), more.le(h, ds, Con{Z.Arg.size(ds, Ev.Quan.fld(r, q), a), Con{Z.Arg.size(ds, q, b), Z.Args.sizes(ds, zs)}}), tup.labels(r, q, L.Term.labels(a, ds, Nil{}), L.Term.labels(b, ds, Nil{}), hq))))
    case St.Step.hit{+k, +h, +m, +q, +hq, +et, +eu}:
      +e = {Equal.trans(Bk.Term, t, t0, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}}, st, et) : {t == Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}} : Bk.Term}}
      %Equal.sym(Bk.Term, u1, h, Equal.trans(Bk.Term, u1, u, h, su, eu)) : O.Lt(L.Term.labels(_, ds, Z.Args.sizes(ds, zs)), L.Term.labels(t, ds, Z.Args.sizes(ds, zs)))
      %Equal.sym(Bk.Term, t, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}}, e) : O.Lt(L.Term.labels(h, ds, Z.Args.sizes(ds, zs)), L.Term.labels(_, ds, Z.Args.sizes(ds, zs)))
      L.lt.cons(L.Label.zero(), L.Term.labels(h, ds, Z.Args.sizes(ds, zs)), List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, L.Term.labels(h, ds, Nil{}), L.Term.labels(m, ds, Nil{})), L.Quan.part(q, Nil{})), O.le.trans(L.Term.labels(h, ds, Z.Args.sizes(ds, zs)), L.Term.labels(h, ds, Nil{}), List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, L.Term.labels(h, ds, Nil{}), L.Term.labels(m, ds, Nil{})), L.Quan.part(q, Nil{})), more.le(h, ds, Z.Args.sizes(ds, zs)), O.le.trans(L.Term.labels(h, ds, Nil{}), List.append(&2, List<&2, Nat>, L.Term.labels(h, ds, Nil{}), L.Term.labels(m, ds, Nil{})), List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, L.Term.labels(h, ds, Nil{}), L.Term.labels(m, ds, Nil{})), L.Quan.part(q, Nil{})), O.le.more(L.Term.labels(h, ds, Nil{}), L.Term.labels(m, ds, Nil{})), O.le.more(List.append(&2, List<&2, Nat>, L.Term.labels(h, ds, Nil{}), L.Term.labels(m, ds, Nil{})), L.Quan.part(q, Nil{})))))
    case St.Step.miss{+k, +h, +m, +q, +j, +hj, +hq, +et, +eu}:
      +e = {Equal.trans(Bk.Term, t, t0, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, st, et) : {t == Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}} : Bk.Term}}
      %Equal.sym(Bk.Term, u1, Bk.Term.App{q, m, Bk.Term.Lab{j}}, Equal.trans(Bk.Term, u1, u, Bk.Term.App{q, m, Bk.Term.Lab{j}}, su, eu)) : O.Lt(L.Term.labels(_, ds, Z.Args.sizes(ds, zs)), L.Term.labels(t, ds, Z.Args.sizes(ds, zs)))
      %Equal.sym(Bk.Term, t, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, e) : O.Lt(L.Term.labels(Bk.Term.App{q, m, Bk.Term.Lab{j}}, ds, Z.Args.sizes(ds, zs)), L.Term.labels(_, ds, Z.Args.sizes(ds, zs)))
      L.lt.cons(L.Label.zero(), List.append(&2, List<&2, Nat>, L.Term.labels(m, ds, Con{Z.Arg.size(ds, q, Bk.Term.Lab{j}), Z.Args.sizes(ds, zs)}), L.Quan.part(q, Nil{})), List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, L.Term.labels(h, ds, Nil{}), L.Term.labels(m, ds, Nil{})), L.Quan.part(q, Nil{})), O.le.right(L.Term.labels(m, ds, Con{Z.Arg.size(ds, q, Bk.Term.Lab{j}), Z.Args.sizes(ds, zs)}), List.append(&2, List<&2, Nat>, L.Term.labels(h, ds, Nil{}), L.Term.labels(m, ds, Nil{})), L.Quan.part(q, Nil{}), O.le.trans(L.Term.labels(m, ds, Con{Z.Arg.size(ds, q, Bk.Term.Lab{j}), Z.Args.sizes(ds, zs)}), L.Term.labels(m, ds, Nil{}), List.append(&2, List<&2, Nat>, L.Term.labels(h, ds, Nil{}), L.Term.labels(m, ds, Nil{})), more.le(m, ds, Con{Z.Arg.size(ds, q, Bk.Term.Lab{j}), Z.Args.sizes(ds, zs)}), O.le.more.left(L.Term.labels(m, ds, Nil{}), L.Term.labels(h, ds, Nil{})))))
    case St.Step.call{+k, +n, +T, +v, +o, +hh, +hd, +va, w}:
      call.place(ds, u1, t, zs, k, v, (%Equal.sym(Bk.Term, u1, u, su) : St.Walk<v, Nil{}, Ev.Term.args(t, Nil{}), _>; (%Equal.sym(Bk.Term, t, t0, st) : St.Walk<v, Nil{}, Ev.Term.args(_, Nil{}), u>; w)), (%Equal.sym(Bk.Term, t, t0, st) : {Ev.Term.head(_) == Bk.Term.Ref{k} : Bk.Term}; hh), place(ds, 0n, ds, k, n, T, v, o, short, hd), Rl.defs.good(ds, 0n, ds, k, n, T, v, o, book, hd),
        Rl.good.args(t, Nil{}, ds, Rl.good.c(t, ds, gt), Rl.good.a(t, ds, gt), {==}), args.vals(t, Nil{}, ds, (%Equal.sym(Bk.Term, t, t0, st) : {Ev.Eval.vals(ds, _, True{}) == True{} : Bool}; va), {==}))
    case St.Step.let_v{+q, +v, +w, +f, +hq, s, +et, +eu}:
      +e = {Equal.trans(Bk.Term, t, t0, Bk.Term.Let{q, v, f}, st, et) : {t == Bk.Term.Let{q, v, f} : Bk.Term}}
      +gl = {(%e : {Rl.Term.good(_, ds) == True{} : Bool}; gt) : {Rl.Term.good(Bk.Term.Let{q, v, f}, ds) == True{} : Bool}}
      +cc = {Rl.good.c(Bk.Term.Let{q, v, f}, ds, gl) : {Th.Term.is_closed(Bk.Term.Let{q, v, f}, 0n) == True{} : Bool}}
      +aa = {Rl.good.a(Bk.Term.Let{q, v, f}, ds, gl) : {A.Term.alive(Bk.Term.Let{q, v, f}, ds, Nil{}) == True{} : Bool}}
      %Equal.sym(Bk.Term, u1, Bk.Term.Let{q, w, f}, Equal.trans(Bk.Term, u1, u, Bk.Term.Let{q, w, f}, su, eu)) : O.Lt(L.Term.labels(_, ds, Z.Args.sizes(ds, zs)), L.Term.labels(t, ds, Z.Args.sizes(ds, zs)))
      %Equal.sym(Bk.Term, t, Bk.Term.Let{q, v, f}, e) : O.Lt(L.Term.labels(Bk.Term.Let{q, w, f}, ds, Z.Args.sizes(ds, zs)), L.Term.labels(_, ds, Z.Args.sizes(ds, zs)))
      lt.zero(List.append(&2, List<&2, Nat>, L.Quan.part(q, L.Term.labels(w, ds, Nil{})), L.Term.labels(f, ds, Nil{})), List.append(&2, List<&2, Nat>, L.Quan.part(q, L.Term.labels(v, ds, Nil{})), L.Term.labels(f, ds, Nil{})), O.lt.right(L.Quan.part(q, L.Term.labels(w, ds, Nil{})), L.Quan.part(q, L.Term.labels(v, ds, Nil{})), L.Term.labels(f, ds, Nil{}), part.lt(q, L.Term.labels(w, ds, Nil{}), L.Term.labels(v, ds, Nil{}), hq, step.lower(ds, book, short, v, w, s, v, {==}, good.part(q, v, ds, hq, K.and.l(Th.Term.is_closed(v, 0n), Th.Term.is_closed(f, 1n), cc), K.and.l(A.Quan.when(q, A.Term.alive(v, ds, Nil{})), A.Term.alive(f, ds, Con{True{}, Nil{}}), K.and.r(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Bool.and(A.Quan.when(q, A.Term.alive(v, ds, Nil{})), A.Term.alive(f, ds, Con{True{}, Nil{}})), aa))), Nil{}, w, {==}))))
    case St.Step.unlet{+q, +v, +f, +vv, +hf, +et, +eu}:
      +e = {Equal.trans(Bk.Term, t, t0, Bk.Term.Let{q, v, f}, st, et) : {t == Bk.Term.Let{q, v, f} : Bk.Term}}
      +gl = {(%e : {Rl.Term.good(_, ds) == True{} : Bool}; gt) : {Rl.Term.good(Bk.Term.Let{q, v, f}, ds) == True{} : Bool}}
      +cc = {Rl.good.c(Bk.Term.Let{q, v, f}, ds, gl) : {Th.Term.is_closed(Bk.Term.Let{q, v, f}, 0n) == True{} : Bool}}
      +aa = {Rl.good.a(Bk.Term.Let{q, v, f}, ds, gl) : {A.Term.alive(Bk.Term.Let{q, v, f}, ds, Nil{}) == True{} : Bool}}
      %Equal.sym(Bk.Term, u1, Ev.Term.inst(f, v), Equal.trans(Bk.Term, u1, u, Ev.Term.inst(f, v), su, eu)) : O.Lt(L.Term.labels(_, ds, Z.Args.sizes(ds, zs)), L.Term.labels(t, ds, Z.Args.sizes(ds, zs)))
      %Equal.sym(Bk.Term, t, Bk.Term.Let{q, v, f}, e) : O.Lt(L.Term.labels(Ev.Term.inst(f, v), ds, Z.Args.sizes(ds, zs)), L.Term.labels(_, ds, Z.Args.sizes(ds, zs)))
      L.lt.cons(L.Label.zero(), L.Term.labels(Ev.Term.inst(f, v), ds, Z.Args.sizes(ds, zs)), List.append(&2, List<&2, Nat>, L.Quan.part(q, L.Term.labels(v, ds, Nil{})), L.Term.labels(f, ds, Nil{})), O.le.trans(L.Term.labels(Ev.Term.inst(f, v), ds, Z.Args.sizes(ds, zs)), List.append(&2, List<&2, Nat>, L.Term.labels(f, ds, Nil{}), L.Quan.part(q, L.Term.labels(v, ds, Nil{}))), List.append(&2, List<&2, Nat>, L.Quan.part(q, L.Term.labels(v, ds, Nil{})), L.Term.labels(f, ds, Nil{})), inst.le(q, q, f, v, ds, Z.Args.sizes(ds, zs), K.and.l(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Bool.and(A.Quan.when(q, A.Term.alive(v, ds, Nil{})), A.Term.alive(f, ds, Con{True{}, Nil{}})), aa), K.and.i(Ev.Quan.lives_as(q, q), Ev.Quan.fits(q, v), lives.self(q), hf), K.and.l(Th.Term.is_closed(v, 0n), Th.Term.is_closed(f, 1n), cc)), O.le.comm(L.Term.labels(f, ds, Nil{}), L.Quan.part(q, L.Term.labels(v, ds, Nil{})))))
    case St.Step.tup_a{+q, +a, +c, +b, +hq, s, +et, +eu}:
      +e = {Equal.trans(Bk.Term, t, t0, Bk.Term.Tup{q, a, b}, st, et) : {t == Bk.Term.Tup{q, a, b} : Bk.Term}}
      +gl = {(%e : {Rl.Term.good(_, ds) == True{} : Bool}; gt) : {Rl.Term.good(Bk.Term.Tup{q, a, b}, ds) == True{} : Bool}}
      +cc = {Rl.good.c(Bk.Term.Tup{q, a, b}, ds, gl) : {Th.Term.is_closed(Bk.Term.Tup{q, a, b}, 0n) == True{} : Bool}}
      +aa = {Rl.good.a(Bk.Term.Tup{q, a, b}, ds, gl) : {A.Term.alive(Bk.Term.Tup{q, a, b}, ds, Nil{}) == True{} : Bool}}
      %Equal.sym(Bk.Term, u1, Bk.Term.Tup{q, c, b}, Equal.trans(Bk.Term, u1, u, Bk.Term.Tup{q, c, b}, su, eu)) : O.Lt(L.Term.labels(_, ds, Z.Args.sizes(ds, zs)), L.Term.labels(t, ds, Z.Args.sizes(ds, zs)))
      %Equal.sym(Bk.Term, t, Bk.Term.Tup{q, a, b}, e) : O.Lt(L.Term.labels(Bk.Term.Tup{q, c, b}, ds, Z.Args.sizes(ds, zs)), L.Term.labels(_, ds, Z.Args.sizes(ds, zs)))
      O.lt.right(L.Quan.part(q, L.Term.labels(c, ds, Nil{})), L.Quan.part(q, L.Term.labels(a, ds, Nil{})), L.Term.labels(b, ds, Nil{}), part.lt(q, L.Term.labels(c, ds, Nil{}), L.Term.labels(a, ds, Nil{}), hq, step.lower(ds, book, short, a, c, s, a, {==}, good.part(q, a, ds, hq, K.and.l(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n), cc), K.and.l(A.Quan.when(q, A.Term.alive(a, ds, Nil{})), A.Term.alive(b, ds, Nil{}), aa)), Nil{}, c, {==})))
    case St.Step.tup_b{+q, +a, +b, +c, +va, s, +et, +eu}:
      +e = {Equal.trans(Bk.Term, t, t0, Bk.Term.Tup{q, a, b}, st, et) : {t == Bk.Term.Tup{q, a, b} : Bk.Term}}
      +gl = {(%e : {Rl.Term.good(_, ds) == True{} : Bool}; gt) : {Rl.Term.good(Bk.Term.Tup{q, a, b}, ds) == True{} : Bool}}
      +cc = {Rl.good.c(Bk.Term.Tup{q, a, b}, ds, gl) : {Th.Term.is_closed(Bk.Term.Tup{q, a, b}, 0n) == True{} : Bool}}
      +aa = {Rl.good.a(Bk.Term.Tup{q, a, b}, ds, gl) : {A.Term.alive(Bk.Term.Tup{q, a, b}, ds, Nil{}) == True{} : Bool}}
      %Equal.sym(Bk.Term, u1, Bk.Term.Tup{q, a, c}, Equal.trans(Bk.Term, u1, u, Bk.Term.Tup{q, a, c}, su, eu)) : O.Lt(L.Term.labels(_, ds, Z.Args.sizes(ds, zs)), L.Term.labels(t, ds, Z.Args.sizes(ds, zs)))
      %Equal.sym(Bk.Term, t, Bk.Term.Tup{q, a, b}, e) : O.Lt(L.Term.labels(Bk.Term.Tup{q, a, c}, ds, Z.Args.sizes(ds, zs)), L.Term.labels(_, ds, Z.Args.sizes(ds, zs)))
      O.lt.left(L.Quan.part(q, L.Term.labels(a, ds, Nil{})), L.Term.labels(c, ds, Nil{}), L.Term.labels(b, ds, Nil{}), step.lower(ds, book, short, b, c, s, b, {==}, Rl.good.of(b, ds, K.and.r(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n), cc), K.and.r(A.Quan.when(q, A.Term.alive(a, ds, Nil{})), A.Term.alive(b, ds, Nil{}), aa)), Nil{}, c, {==}))
    case St.Step.rwt{+e1, +c, +P, +f, s, +et, +eu}:
      +e = {Equal.trans(Bk.Term, t, t0, Bk.Term.Rwt{e1, P, f}, st, et) : {t == Bk.Term.Rwt{e1, P, f} : Bk.Term}}
      +gl = {(%e : {Rl.Term.good(_, ds) == True{} : Bool}; gt) : {Rl.Term.good(Bk.Term.Rwt{e1, P, f}, ds) == True{} : Bool}}
      +cc = {Rl.good.c(Bk.Term.Rwt{e1, P, f}, ds, gl) : {Th.Term.is_closed(Bk.Term.Rwt{e1, P, f}, 0n) == True{} : Bool}}
      +aa = {Rl.good.a(Bk.Term.Rwt{e1, P, f}, ds, gl) : {A.Term.alive(Bk.Term.Rwt{e1, P, f}, ds, Nil{}) == True{} : Bool}}
      %Equal.sym(Bk.Term, u1, Bk.Term.Rwt{c, P, f}, Equal.trans(Bk.Term, u1, u, Bk.Term.Rwt{c, P, f}, su, eu)) : O.Lt(L.Term.labels(_, ds, Z.Args.sizes(ds, zs)), L.Term.labels(t, ds, Z.Args.sizes(ds, zs)))
      %Equal.sym(Bk.Term, t, Bk.Term.Rwt{e1, P, f}, e) : O.Lt(L.Term.labels(Bk.Term.Rwt{c, P, f}, ds, Z.Args.sizes(ds, zs)), L.Term.labels(_, ds, Z.Args.sizes(ds, zs)))
      lt.zero(List.append(&2, List<&2, Nat>, L.Term.labels(c, ds, Nil{}), L.Term.labels(f, ds, Nil{})), List.append(&2, List<&2, Nat>, L.Term.labels(e1, ds, Nil{}), L.Term.labels(f, ds, Nil{})), O.lt.right(L.Term.labels(c, ds, Nil{}), L.Term.labels(e1, ds, Nil{}), L.Term.labels(f, ds, Nil{}), step.lower(ds, book, short, e1, c, s, e1, {==}, Rl.good.of(e1, ds, K.and.l(Th.Term.is_closed(e1, 0n), Th.Term.is_closed(P, 2n), K.and.l(Bool.and(Th.Term.is_closed(e1, 0n), Th.Term.is_closed(P, 2n)), Th.Term.is_closed(f, 0n), cc)), K.and.l(A.Term.alive(e1, ds, Nil{}), A.Term.alive(f, ds, Nil{}), aa)), Nil{}, c, {==})))
    case St.Step.cast{+P, +f, +et, +eu}:
      +e = {Equal.trans(Bk.Term, t, t0, Bk.Term.Rwt{Bk.Term.Rfl{}, P, f}, st, et) : {t == Bk.Term.Rwt{Bk.Term.Rfl{}, P, f} : Bk.Term}}
      %Equal.sym(Bk.Term, u1, f, Equal.trans(Bk.Term, u1, u, f, su, eu)) : O.Lt(L.Term.labels(_, ds, Z.Args.sizes(ds, zs)), L.Term.labels(t, ds, Z.Args.sizes(ds, zs)))
      %Equal.sym(Bk.Term, t, Bk.Term.Rwt{Bk.Term.Rfl{}, P, f}, e) : O.Lt(L.Term.labels(f, ds, Z.Args.sizes(ds, zs)), L.Term.labels(_, ds, Z.Args.sizes(ds, zs)))
      L.lt.cons(L.Label.zero(), L.Term.labels(f, ds, Z.Args.sizes(ds, zs)), L.Term.labels(f, ds, Nil{}), more.le(f, ds, Z.Args.sizes(ds, zs)))
    case St.Step.min_a{+a, +c, +b, s, +et, +eu}:
      +e = {Equal.trans(Bk.Term, t, t0, Bk.Term.Min{a, b}, st, et) : {t == Bk.Term.Min{a, b} : Bk.Term}}
      +gl = {(%e : {Rl.Term.good(_, ds) == True{} : Bool}; gt) : {Rl.Term.good(Bk.Term.Min{a, b}, ds) == True{} : Bool}}
      +cc = {Rl.good.c(Bk.Term.Min{a, b}, ds, gl) : {Th.Term.is_closed(Bk.Term.Min{a, b}, 0n) == True{} : Bool}}
      +aa = {Rl.good.a(Bk.Term.Min{a, b}, ds, gl) : {A.Term.alive(Bk.Term.Min{a, b}, ds, Nil{}) == True{} : Bool}}
      %Equal.sym(Bk.Term, u1, Bk.Term.Min{c, b}, Equal.trans(Bk.Term, u1, u, Bk.Term.Min{c, b}, su, eu)) : O.Lt(L.Term.labels(_, ds, Z.Args.sizes(ds, zs)), L.Term.labels(t, ds, Z.Args.sizes(ds, zs)))
      %Equal.sym(Bk.Term, t, Bk.Term.Min{a, b}, e) : O.Lt(L.Term.labels(Bk.Term.Min{c, b}, ds, Z.Args.sizes(ds, zs)), L.Term.labels(_, ds, Z.Args.sizes(ds, zs)))
      lt.zero(List.append(&2, List<&2, Nat>, L.Term.labels(c, ds, Nil{}), L.Term.labels(b, ds, Nil{})), List.append(&2, List<&2, Nat>, L.Term.labels(a, ds, Nil{}), L.Term.labels(b, ds, Nil{})), O.lt.right(L.Term.labels(c, ds, Nil{}), L.Term.labels(a, ds, Nil{}), L.Term.labels(b, ds, Nil{}), step.lower(ds, book, short, a, c, s, a, {==}, Rl.good.of(a, ds, K.and.l(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n), cc), K.and.l(A.Term.alive(a, ds, Nil{}), A.Term.alive(b, ds, Nil{}), aa)), Nil{}, c, {==})))
    case St.Step.min_b{+a, +b, +c, +va, s, +et, +eu}:
      +e = {Equal.trans(Bk.Term, t, t0, Bk.Term.Min{a, b}, st, et) : {t == Bk.Term.Min{a, b} : Bk.Term}}
      +gl = {(%e : {Rl.Term.good(_, ds) == True{} : Bool}; gt) : {Rl.Term.good(Bk.Term.Min{a, b}, ds) == True{} : Bool}}
      +cc = {Rl.good.c(Bk.Term.Min{a, b}, ds, gl) : {Th.Term.is_closed(Bk.Term.Min{a, b}, 0n) == True{} : Bool}}
      +aa = {Rl.good.a(Bk.Term.Min{a, b}, ds, gl) : {A.Term.alive(Bk.Term.Min{a, b}, ds, Nil{}) == True{} : Bool}}
      %Equal.sym(Bk.Term, u1, Bk.Term.Min{a, c}, Equal.trans(Bk.Term, u1, u, Bk.Term.Min{a, c}, su, eu)) : O.Lt(L.Term.labels(_, ds, Z.Args.sizes(ds, zs)), L.Term.labels(t, ds, Z.Args.sizes(ds, zs)))
      %Equal.sym(Bk.Term, t, Bk.Term.Min{a, b}, e) : O.Lt(L.Term.labels(Bk.Term.Min{a, c}, ds, Z.Args.sizes(ds, zs)), L.Term.labels(_, ds, Z.Args.sizes(ds, zs)))
      lt.zero(List.append(&2, List<&2, Nat>, L.Term.labels(a, ds, Nil{}), L.Term.labels(c, ds, Nil{})), List.append(&2, List<&2, Nat>, L.Term.labels(a, ds, Nil{}), L.Term.labels(b, ds, Nil{})), O.lt.left(L.Term.labels(a, ds, Nil{}), L.Term.labels(c, ds, Nil{}), L.Term.labels(b, ds, Nil{}), step.lower(ds, book, short, b, c, s, b, {==}, Rl.good.of(b, ds, K.and.r(Th.Term.is_closed(a, 0n), Th.Term.is_closed(b, 0n), cc), K.and.r(A.Term.alive(a, ds, Nil{}), A.Term.alive(b, ds, Nil{}), aa)), Nil{}, c, {==})))
    case St.Step.meet{+i, +j, +p, +q, +hi, +hj, +et, +eu}:
      +e = {Equal.trans(Bk.Term, t, t0, Bk.Term.Min{Bk.Term.Lab{i}, Bk.Term.Lab{j}}, st, et) : {t == Bk.Term.Min{Bk.Term.Lab{i}, Bk.Term.Lab{j}} : Bk.Term}}
      %Equal.sym(Bk.Term, u1, Bk.Term.Lab{Ev.Quan.name(Ev.Quan.min(p, q))}, Equal.trans(Bk.Term, u1, u, Bk.Term.Lab{Ev.Quan.name(Ev.Quan.min(p, q))}, su, eu)) : O.Lt(L.Term.labels(_, ds, Z.Args.sizes(ds, zs)), L.Term.labels(t, ds, Z.Args.sizes(ds, zs)))
      %Equal.sym(Bk.Term, t, Bk.Term.Min{Bk.Term.Lab{i}, Bk.Term.Lab{j}}, e) : O.Lt(L.Term.labels(Bk.Term.Lab{Ev.Quan.name(Ev.Quan.min(p, q))}, ds, Z.Args.sizes(ds, zs)), L.Term.labels(_, ds, Z.Args.sizes(ds, zs)))
      {==}
