# selection: the atoms of the joined code
# =======================================
#
# The joined code makes the cells that its atoms need first. And what it knows of a walk's
# arguments holds.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Drive/proofs/call_does.bend as Cd
import ./join_env.bend as E
import ./join_sym.bend as Y

# Cells
# -----

def Is.ctor(o: Fl.Op) -> Data:
  match o:
    case Fl.Op.ctor{_, _}:
      Unit
    case _:
      Empty

def Oper() -> Data:
  List<&2, Fl.Op>

# the operations os make g1 of g
def Ops(os: List<&2, Fl.Op>, +g: Fl.Val, +g1: Fl.Val) -> Data:
  match os:
    case Nil{}:
      {g == g1 : Fl.Val}
    case Con{+o, rest}:
      Hp.Ex(Fl.Val, +v => K.P2({Fl.Op.run(o, g) == Some{v} : E.Mv()}, K.P2(E.T(Fl.Op.is_fine(o, g)), K.P2(Is.ctor(o), Ops(rest, Fl.Val.snoc(g, v), g1)))))

# r: the atoms bs for as, after some operations
def Ok(r: Sl.Got, +as: Y.Atms(), +e: Fl.Val, +g: Fl.Val) -> Data:
  match r:
    case Sl.Got{+bs, +os, +m}:
      Hp.Ex(Fl.Val, +g1 => K.P2(Ops(os, g, g1), K.P2(E.Ext(g, g1), K.P2({Fl.Val.length(g1) == m : Nat}, E.Vals(as, e, bs, g1)))))

def at.snoc(g: Fl.Val, +x: Fl.Val) -> {Fl.Val.at(Fl.Val.snoc(g, x), Fl.Val.length(g)) == Some{x} : E.Mv()}:
  match g:
    case Fl.Val.con{_, +g1}:
      at.snoc(g1, x)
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

def at.level(+g: Fl.Val, +x: Fl.Val, +n: Nat, l: {Fl.Val.length(g) == n : Nat}) -> {Fl.Val.at(Fl.Val.snoc(g, x), n) == Some{x} : E.Mv()}:
  %l : {Fl.Val.at(Fl.Val.snoc(g, x), _) == Some{x} : E.Mv()}
  at.snoc(g, x)

def len.level(+g: Fl.Val, +x: Fl.Val, +n: Nat, l: {Fl.Val.length(g) == n : Nat}) -> {Fl.Val.length(Fl.Val.snoc(g, x)) == 1n+n : Nat}:
  Equal.trans(Nat, Fl.Val.length(Fl.Val.snoc(g, x)), 1n+Fl.Val.length(g), 1n+n, E.len.snoc(g, x), Equal.cong(Nat, Nat, y => 1n+y, Fl.Val.length(g), n, l))

def first.atom(m: Maybe<&2, Fl.Val>, +a: Fl.Atom, +g: Fl.Val, h: Y.May(m, Sl.Sym.atom{a}, g)) -> E.Hold(m, g, a):
  match m:
    case Some{+v}:
      h
    case None{}:
      Unit{}

def Sym.is_atom(s: Sl.Sym) -> Bool:
  match s:
    case Sl.Sym.atom{_}:
      True{}
    case Sl.Sym.ctor{_, _}:
      False{}

def then.atom(r: Sl.Got, +a: Fl.Atom, +b: Fl.Atom, +as: Y.Atms(), +e: Fl.Val, +g: Fl.Val, +h: E.Hold(Fl.Atom.val(e, a), g, b), +y: E.Kept(a, b), k: Ok(r, as, e, g)) -> Ok(Sl.Got.before([b], Nil{}, r), Con{a, as}, e, g):
  match r:
    case Sl.Got{+bs, +os, +m}:
      match k:
        case Tuple{+g1, Tuple{p, Tuple{+x, Tuple{l, w}}}}:
          (g1, (p, (x, (l, ((E.hold.ext(Fl.Atom.val(e, a), g, g1, b, x, h), y), w)))))

def then.ctor(r: Sl.Got, +a: Fl.Atom, +o: Fl.Op, +n: Nat, +as: Y.Atms(), +e: Fl.Val, +g: Fl.Val, +v: Fl.Val, +l: {Fl.Val.length(g) == n : Nat}, +h: E.Hold(Fl.Atom.val(e, a), Fl.Val.snoc(g, v), Sl.Loc(n)), +y: E.Kept(a, Sl.Loc(n)), t: {Fl.Op.run(o, g) == Some{v} : E.Mv()}, f: E.T(Fl.Op.is_fine(o, g)), c: Is.ctor(o),
  k: Ok(r, as, e, Fl.Val.snoc(g, v))) -> Ok(Sl.Got.before([Sl.Loc(n)], [o], r), Con{a, as}, e, g):
  match r:
    case Sl.Got{+bs, +os, +m}:
      match k:
        case Tuple{+g1, Tuple{p, Tuple{+x, Tuple{q, w}}}}:
          (g1, ((v, (t, (f, (c, p)))), (E.ext.trans(g, Fl.Val.snoc(g, v), g1, E.ext.snoc(g, v), x), (q, ((E.hold.ext(Fl.Atom.val(e, a), Fl.Val.snoc(g, v), g1, Sl.Loc(n), x, h), y), w)))))

def pack.pair(+vs: Fl.Val) -> {Fl.Val.pack(Sl.Name.tuple(), vs) == Y.Tupled(vs) : Fl.Val}:
  {==}

def Pick() -> Type:
  Nat -> Sl.Got

# the atom a, when it holds the place of a size, is not in a cell
def Keeps(+a: Fl.Atom, s: Sl.Sym) -> Data:
  match s:
    case Sl.Sym.atom{+b}:
      E.Kept(a, b)
    case Sl.Sym.ctor{_, _}:
      {Fl.Atom.is_nil(a) == False{} : Bool}

def loc.keeps(s: Sl.Sym, +i: Nat) -> Keeps(Fl.Atom.loc{i}, s):
  match s:
    case Sl.Sym.atom{_}:
      {==}
    case Sl.Sym.ctor{_, _}:
      {==}

def keeps(a: Fl.Atom, +env: Y.Syms()) -> Keeps(a, Sl.Env.sym(env, a)):
  match a:
    case Fl.Atom.imm{+v}:
      E.kept.self(Fl.Atom.imm{v})
    case Fl.Atom.loc{+i}:
      loc.keeps(Sl.Env.sym(env, Fl.Atom.loc{i}), i)

# the cell of a pair
def gots.ctor(m: Maybe<&2, Fl.Val>, +a: Fl.Atom, +k: List<&2, Word(8n)>, +bs: Y.Atms(), +as: Y.Atms(), +env: Y.Syms(), +n: Nat, +e: Fl.Val, +g: Fl.Val, +q: {Fl.Atom.val(e, a) == m : E.Mv()}, h: Y.May(m, Sl.Sym.ctor{k, bs}, g), +o: Keeps(a, Sl.Sym.ctor{k, bs}), +l: {Fl.Val.length(g) == n : Nat},
  i: @+v: Fl.Val -> Ok(Sl.Gots.of(as, env, 1n+n), as, e, Fl.Val.snoc(g, v))) -> Ok(Sl.Got.before([Sl.Loc(n)], [Fl.Op.ctor{k, bs}], Sl.Gots.of(as, env, 1n+n)), Con{a, as}, e, g):
  match m:
    case Some{+v}:
      match h:
        case Tuple{+p, Tuple{+vs, Tuple{+y, Tuple{+r, t}}}}:
          then.ctor(Sl.Gots.of(as, env, 1n+n), a, Fl.Op.ctor{k, bs}, n, as, e, g, v, l, (%Equal.sym(E.Mv(), Fl.Atom.val(e, a), Some{v}, q) : E.Hold(_, Fl.Val.snoc(g, v), Sl.Loc(n)); at.level(g, v, n, l)), E.kept.no(Sl.Loc(n), a, o),
            (%Equal.sym(List<&2, Word(8n)>, k, Sl.Name.tuple(), p) : {Fl.Op.run(Fl.Op.ctor{_, bs}, g) == Some{v} : E.Mv()};
            %Equal.sym(E.Mv(), Fl.Atom.vals(g, bs), Some{vs}, y) : {Maybe.map(&2, Fl.Val, Fl.Val, x => Fl.Val.pack(Sl.Name.tuple(), x), _) == Some{v} : E.Mv()};
            %Equal.sym(Fl.Val, v, Y.Tupled(vs), r) : {Some{Fl.Val.pack(Sl.Name.tuple(), vs)} == Some{_} : E.Mv()};
            {==}), t, Unit{}, i(v))
    case None{}:
      K.ft(Ok(Sl.Got.before([Sl.Loc(n)], [Fl.Op.ctor{k, bs}], Sl.Gots.of(as, env, 1n+n)), Con{a, as}, e, g), Equal.sym(Bool, False{}, True{}, Equal.cong(Sl.Sym, Bool, s => Sym.is_atom(s), Sl.Sym.ctor{k, bs}, Sl.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}}, h)))

def gots.con(s: Sl.Sym, +a: Fl.Atom, +as: Y.Atms(), +env: Y.Syms(), +n: Nat, +e: Fl.Val, +g: Fl.Val, h: Y.May(Fl.Atom.val(e, a), s, g), o: Keeps(a, s), +l: {Fl.Val.length(g) == n : Nat}, +v: Y.Envs(env, g, e),
  i: @+g1: Fl.Val -> @+m: Nat -> @d: Y.Envs(env, g1, e) -> @x: {Fl.Val.length(g1) == m : Nat} -> Ok(Sl.Gots.of(as, env, m), as, e, g1)) -> Ok(Sl.Got.then(Sl.Sym.got(s, n), m => Sl.Gots.of(as, env, m)), Con{a, as}, e, g):
  match s:
    case Sl.Sym.atom{+b}:
      then.atom(Sl.Gots.of(as, env, n), a, b, as, e, g, first.atom(Fl.Atom.val(e, a), b, g, h), o, i(g, n, v, l))
    case Sl.Sym.ctor{+k, +bs}:
      gots.ctor(Fl.Atom.val(e, a), a, k, bs, as, env, n, e, g, {==}, h, o, l, +w => i(Fl.Val.snoc(g, w), 1n+n, Y.envs.ext(env, g, Fl.Val.snoc(g, w), e, E.ext.snoc(g, w), v), len.level(g, w, n, l)))

def gots(as: List<&2, Fl.Atom>, +env: Y.Syms(), +n: Nat, +e: Fl.Val, +g: Fl.Val, +v: Y.Envs(env, g, e), +l: {Fl.Val.length(g) == n : Nat}) -> Ok(Sl.Gots.of(as, env, n), as, e, g):
  match as:
    case Nil{}:
      (g, ({==}, (E.ext.refl(g), (l, Unit{}))))
    case Con{+a, +as1}:
      gots.con(Sl.Env.sym(env, a), a, as1, env, n, e, g, Y.level(a, env, e, g, v), keeps(a, env), l, v, +g1 => +m => d => x => gots(as1, env, m, e, g1, d, x))

# Facts
# -----

def find.if(b: Bool, +o: Fl.Op, +p: Fl.Op, -r: Maybe<&2, Fl.Op>, -G: Type, h: {Sl.Known.find.if(b, o, u => r) == Some{p} : Maybe<&2, Fl.Op>}, t: @x: {b == True{} : Bool} -> @y: {o == p : Fl.Op} -> G, f: {r == Some{p} : Maybe<&2, Fl.Op>} -> G) -> G:
  match b:
    case True{}:
      t({==}, K.some.inj(Fl.Op, o, p, h))
    case False{}:
      f(h)

def Got.op(+o: Fl.Op, +i: Nat, +g: Fl.Val) -> Data:
  Hp.Ex(Fl.Val, +v => K.P2({Fl.Val.at(g, i) == Some{v} : E.Mv()}, {Fl.Op.run(o, g) == Some{v} : E.Mv()}))

def found(ks: List<&2, Sl.Known>, +i: Nat, +o: Fl.Op, +g: Fl.Val, h: Y.Knowns(ks, g), e: {Sl.Known.find(ks, i) == Some{o} : Maybe<&2, Fl.Op>}) -> Got.op(o, i, g):
  match ks:
    case Nil{}:
      K.none.some(Fl.Op, Got.op(o, i, g), o, e)
    case Con{Sl.Known.op{+j, +p}, +rest}:
      (+a, b) = h
      find.if(Nat.is_eq(j, i), p, o, Sl.Known.find(rest, i), Got.op(o, i, g), e, x => y => (%K.eq.nat(j, i, x) : Got.op(o, _, g); %y : Got.op(_, j, g); a), z => found(rest, i, o, g, b, z))
    case Con{Sl.Known.u32{+j}, +rest}:
      (_, b) = h
      found(rest, i, o, g, b, e)

def Atom.op(+o: Fl.Op, +a: Fl.Atom, +g: Fl.Val) -> Data:
  Hp.Ex(Fl.Val, +v => K.P2({Fl.Atom.val(g, a) == Some{v} : E.Mv()}, {Fl.Op.run(o, g) == Some{v} : E.Mv()}))

def found.at(+ks: List<&2, Sl.Known>, a: Fl.Atom, +o: Fl.Op, +g: Fl.Val, h: Y.Knowns(ks, g), e: {Sl.Known.at(ks, a) == Some{o} : Maybe<&2, Fl.Op>}) -> Atom.op(o, a, g):
  match a:
    case Fl.Atom.loc{+i}:
      found(ks, i, o, g, h, e)
    case Fl.Atom.imm{+v}:
      K.none.some(Fl.Op, Atom.op(o, Fl.Atom.imm{v}, g), o, e)

def Num.at(+a: Fl.Atom, +g: Fl.Val) -> Data:
  Hp.Ex(U32, +x => {Fl.Atom.val(g, a) == Some{Fl.Val.u32{x}} : E.Mv()})

def or.go(a: Bool, -b: Bool, -G: Type, h: E.T(Bool.or(a, b)), l: {a == True{} : Bool} -> G, r: E.T(b) -> G) -> G:
  match a:
    case True{}:
      l({==})
    case False{}:
      r(h)

def num.u32(t: Nt.Num, h: E.T(Nt.Num.is_eq(t, Nt.Num.u32{}))) -> {t == Nt.Num.u32{} : Nt.Num}:
  match t:
    case Nt.Num.u32{}:
      {==}
    case Nt.Num.nat{}:
      K.ff({Nt.Num.nat{} == Nt.Num.u32{} : Nt.Num}, h)
    case Nt.Num.word{+n}:
      K.ff({Nt.Num.word{n} == Nt.Num.u32{} : Nt.Num}, h)

def Is.u32(+v: Fl.Val) -> Data:
  Hp.Ex(U32, +x => {v == Fl.Val.u32{x} : Fl.Val})

def number.u32(z: Nt.Number, h: E.T(Nt.Num.is_eq(Nt.Num.of(z), Nt.Num.u32{}))) -> Is.u32(Fl.Number.val(z)):
  match z:
    case Nt.Number.u32{+x}:
      (x, {==})
    case Nt.Number.nat{+n}:
      K.ff(Is.u32(Fl.Val.nat{n}), h)
    case Nt.Number.word{+n, +w}:
      K.ff(Is.u32(Fl.Val.word{n, w}), h)

def some.map(m: Maybe<&2, Nt.Number>, +v: Fl.Val, h: E.T(Cd.Gives(m, Nt.Num.u32{})), e: {Maybe.map(&2, Nt.Number, Fl.Val, z => Fl.Number.val(z), m) == Some{v} : E.Mv()}) -> Is.u32(v):
  match m:
    case Some{+z}:
      %K.some.inj(Fl.Val, Fl.Number.val(z), v, e) : Is.u32(_)
      number.u32(z, h)
    case None{}:
      E.none.at(Is.u32(v), v, e)

def prim.u32(+p: Nt.Prim, a: Maybe<&2, Nt.Number>, +b: Nt.Number, +v: Fl.Val, h: E.T(Nt.Num.is_eq(Nt.Prim.num(p), Nt.Num.u32{})), e: {Maybe.bind(&2, Nt.Number, Fl.Val, a, x => Maybe.map(&2, Nt.Number, Fl.Val, z => Fl.Number.val(z), Nt.Prim.run(p, x, b))) == Some{v} : E.Mv()}) -> Is.u32(v):
  match a:
    case Some{+x}:
      some.map(Nt.Prim.run(p, x, b), v, (%num.u32(Nt.Prim.num(p), h) : E.T(Cd.Gives(Nt.Prim.run(p, x, b), _)); Cd.prim.kind(p, x, b)), e)
    case None{}:
      E.none.at(Is.u32(v), v, e)

def U32.at(+j: Nat, +g: Fl.Val) -> Data:
  Hp.Ex(U32, +x => {Fl.Val.at(g, j) == Some{Fl.Val.u32{x}} : E.Mv()})

def u32.of(+v: Fl.Val, +j: Nat, +g: Fl.Val, q: {Fl.Val.at(g, j) == Some{v} : E.Mv()}, h: Is.u32(v)) -> U32.at(j, g):
  match h:
    case Tuple{+x, e}:
      (x, (%e : {Fl.Val.at(g, j) == Some{_} : E.Mv()}; q))

def op.u32(+p: Nt.Prim, +a: Fl.Atom, +b: Fl.Atom, +j: Nat, +g: Fl.Val, +h: E.T(Nt.Num.is_eq(Nt.Prim.num(p), Nt.Num.u32{})), o: Got.op(Fl.Op.prim{p, a, b}, j, g)) -> U32.at(j, g):
  match o:
    case Tuple{+v, Tuple{+q, +r}}:
      Y.val2(Fl.Atom.val(g, a), Fl.Atom.val(g, b), x => y => Fl.Prim.run(p, x, y), v, U32.at(j, g), r, x => y => +ex => +ey =>
        u32.of(v, j, g, q, prim.u32(p, Fl.Val.number(x), Fl.Number.or(Fl.Val.number(y)), v, h,
          (%ey : {Maybe.bind(&2, Fl.Val, Fl.Val, Some{x}, x0 => Maybe.bind(&2, Fl.Val, Fl.Val, _, y0 => Fl.Prim.run(p, x0, y0))) == Some{v} : E.Mv()};
          %ex : {Maybe.bind(&2, Fl.Val, Fl.Val, _, x0 => Maybe.bind(&2, Fl.Val, Fl.Val, Fl.Atom.val(g, b), y0 => Fl.Prim.run(p, x0, y0))) == Some{v} : E.Mv()}; r))))

def has.op(o: Fl.Op, +j: Nat, +i: Nat, +g: Fl.Val, -rest: Bool, -ks: List<&2, Sl.Known>, a: Got.op(o, j, g), e: E.T(Sl.Known.has_u32(Con{Sl.Known.op{j, o}, ks}, i)), k: E.T(Sl.Known.has_u32(ks, i)) -> U32.at(i, g)) -> U32.at(i, g):
  match o:
    case Fl.Op.prim{+p, +x, +y}:
      or.go(Nat.is_eq(j, i) && Nt.Num.is_eq(Nt.Prim.num(p), Nt.Num.u32{}), Sl.Known.has_u32(ks, i), U32.at(i, g), e,
        +t => (%K.eq.nat(j, i, K.and.l(Nat.is_eq(j, i), Nt.Num.is_eq(Nt.Prim.num(p), Nt.Num.u32{}), t)) : U32.at(_, g); op.u32(p, x, y, j, g, K.and.r(Nat.is_eq(j, i), Nt.Num.is_eq(Nt.Prim.num(p), Nt.Num.u32{}), t), a)), k)
    case Fl.Op.tup{_, _, _}:
      k(e)
    case Fl.Op.con{_, _}:
      k(e)
    case Fl.Op.whole{_}:
      k(e)
    case Fl.Op.ctor{_, _}:
      k(e)
    case Fl.Op.fun{_, _}:
      k(e)
    case Fl.Op.exp{_, _}:
      k(e)
    case Fl.Op.pick{_, _, _, _, _}:
      k(e)

def has.u32(ks: List<&2, Sl.Known>, +i: Nat, +g: Fl.Val, h: Y.Knowns(ks, g), e: E.T(Sl.Known.has_u32(ks, i))) -> U32.at(i, g):
  match ks:
    case Nil{}:
      K.ff(U32.at(i, g), e)
    case Con{Sl.Known.op{+j, +o}, +rest}:
      (a, b) = h
      has.op(o, j, i, g, True{}, rest, a, e, z => has.u32(rest, i, g, b, z))
    case Con{Sl.Known.u32{+j}, +rest}:
      (a, b) = h
      or.go(Nat.is_eq(j, i), Sl.Known.has_u32(rest, i), U32.at(i, g), e, t => (%K.eq.nat(j, i, t) : U32.at(_, g); a), z => has.u32(rest, i, g, b, z))

def is.u32(+ks: List<&2, Sl.Known>, a: Fl.Atom, +g: Fl.Val, h: Y.Knowns(ks, g), e: E.T(Sl.Atom.is_u32(ks, a))) -> Num.at(a, g):
  match a:
    case Fl.Atom.loc{+i}:
      has.u32(ks, i, g, h, e)
    case Fl.Atom.imm{+v}:
      K.ff(Num.at(Fl.Atom.imm{v}, g), e)

# The test of a half
# ------------------

def loc.same.imm(v: Fl.Val, +i: Nat, h: E.T(Sl.Atom.same(Fl.Atom.imm{v}, Fl.Atom.loc{i}))) -> {Fl.Atom.imm{v} == Fl.Atom.loc{i} : Fl.Atom}:
  match v:
    case Fl.Val.lab{+x}:
      K.ff({Fl.Atom.imm{Fl.Val.lab{x}} == Fl.Atom.loc{i} : Fl.Atom}, h)
    case Fl.Val.rfl{}:
      K.ff({Fl.Atom.imm{Fl.Val.rfl{}} == Fl.Atom.loc{i} : Fl.Atom}, h)
    case Fl.Val.opq{}:
      K.ff({Fl.Atom.imm{Fl.Val.opq{}} == Fl.Atom.loc{i} : Fl.Atom}, h)
    case Fl.Val.tup{+q, +x, +y}:
      K.ff({Fl.Atom.imm{Fl.Val.tup{q, x, y}} == Fl.Atom.loc{i} : Fl.Atom}, h)
    case Fl.Val.nat{+n}:
      K.ff({Fl.Atom.imm{Fl.Val.nat{n}} == Fl.Atom.loc{i} : Fl.Atom}, h)
    case Fl.Val.u32{+x}:
      K.ff({Fl.Atom.imm{Fl.Val.u32{x}} == Fl.Atom.loc{i} : Fl.Atom}, h)
    case Fl.Val.word{+n, +w}:
      K.ff({Fl.Atom.imm{Fl.Val.word{n, w}} == Fl.Atom.loc{i} : Fl.Atom}, h)
    case Fl.Val.odd{+x}:
      K.ff({Fl.Atom.imm{Fl.Val.odd{x}} == Fl.Atom.loc{i} : Fl.Atom}, h)
    case Fl.Val.fun{+f, +x}:
      K.ff({Fl.Atom.imm{Fl.Val.fun{f, x}} == Fl.Atom.loc{i} : Fl.Atom}, h)
    case Fl.Val.exp{+f, +x}:
      K.ff({Fl.Atom.imm{Fl.Val.exp{f, x}} == Fl.Atom.loc{i} : Fl.Atom}, h)
    case Fl.Val.nil{}:
      K.ff({Fl.Atom.imm{Fl.Val.nil{}} == Fl.Atom.loc{i} : Fl.Atom}, h)
    case Fl.Val.con{+x, +y}:
      K.ff({Fl.Atom.imm{Fl.Val.con{x, y}} == Fl.Atom.loc{i} : Fl.Atom}, h)
    case Fl.Val.ctor{+k, Fl.Val.lab{+x}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k, Fl.Val.lab{x}}} == Fl.Atom.loc{i} : Fl.Atom}, h)
    case Fl.Val.ctor{+k, Fl.Val.rfl{}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k, Fl.Val.rfl{}}} == Fl.Atom.loc{i} : Fl.Atom}, h)
    case Fl.Val.ctor{+k, Fl.Val.opq{}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k, Fl.Val.opq{}}} == Fl.Atom.loc{i} : Fl.Atom}, h)
    case Fl.Val.ctor{+k, Fl.Val.tup{+q, +x, +y}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k, Fl.Val.tup{q, x, y}}} == Fl.Atom.loc{i} : Fl.Atom}, h)
    case Fl.Val.ctor{+k, Fl.Val.nat{+n}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k, Fl.Val.nat{n}}} == Fl.Atom.loc{i} : Fl.Atom}, h)
    case Fl.Val.ctor{+k, Fl.Val.u32{+x}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k, Fl.Val.u32{x}}} == Fl.Atom.loc{i} : Fl.Atom}, h)
    case Fl.Val.ctor{+k, Fl.Val.word{+n, +w}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k, Fl.Val.word{n, w}}} == Fl.Atom.loc{i} : Fl.Atom}, h)
    case Fl.Val.ctor{+k, Fl.Val.odd{+x}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k, Fl.Val.odd{x}}} == Fl.Atom.loc{i} : Fl.Atom}, h)
    case Fl.Val.ctor{+k, Fl.Val.fun{+f, +x}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k, Fl.Val.fun{f, x}}} == Fl.Atom.loc{i} : Fl.Atom}, h)
    case Fl.Val.ctor{+k, Fl.Val.exp{+f, +x}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k, Fl.Val.exp{f, x}}} == Fl.Atom.loc{i} : Fl.Atom}, h)
    case Fl.Val.ctor{+k, Fl.Val.con{+x, +y}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k, Fl.Val.con{x, y}}} == Fl.Atom.loc{i} : Fl.Atom}, h)
    case Fl.Val.ctor{+k, Fl.Val.ctor{+j, +x}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k, Fl.Val.ctor{j, x}}} == Fl.Atom.loc{i} : Fl.Atom}, h)
    case Fl.Val.ctor{+k, Fl.Val.nil{}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k, Fl.Val.nil{}}} == Fl.Atom.loc{i} : Fl.Atom}, h)

def loc.same(a: Fl.Atom, +i: Nat, h: E.T(Sl.Atom.same(a, Fl.Atom.loc{i}))) -> {a == Fl.Atom.loc{i} : Fl.Atom}:
  match a:
    case Fl.Atom.loc{+j}:
      Equal.cong(Nat, Fl.Atom, n => Fl.Atom.loc{n}, j, i, K.eq.nat(j, i, h))
    case Fl.Atom.imm{+v}:
      loc.same.imm(v, i, h)

def bool.same.imm(v: Fl.Val, +b: Bool, h: E.T(Sl.Atom.same(Fl.Atom.imm{v}, Sl.Atom.bool(b)))) -> {Fl.Atom.imm{v} == Sl.Atom.bool(b) : Fl.Atom}:
  match v:
    case Fl.Val.lab{+x}:
      K.ff({Fl.Atom.imm{Fl.Val.lab{x}} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.rfl{}:
      K.ff({Fl.Atom.imm{Fl.Val.rfl{}} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.opq{}:
      K.ff({Fl.Atom.imm{Fl.Val.opq{}} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.tup{+q, +x, +y}:
      K.ff({Fl.Atom.imm{Fl.Val.tup{q, x, y}} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.nat{+n}:
      K.ff({Fl.Atom.imm{Fl.Val.nat{n}} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.u32{+x}:
      K.ff({Fl.Atom.imm{Fl.Val.u32{x}} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.word{+n, +w}:
      K.ff({Fl.Atom.imm{Fl.Val.word{n, w}} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.odd{+x}:
      K.ff({Fl.Atom.imm{Fl.Val.odd{x}} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.fun{+f, +x}:
      K.ff({Fl.Atom.imm{Fl.Val.fun{f, x}} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.exp{+f, +x}:
      K.ff({Fl.Atom.imm{Fl.Val.exp{f, x}} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.nil{}:
      K.ff({Fl.Atom.imm{Fl.Val.nil{}} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.con{+x, +y}:
      K.ff({Fl.Atom.imm{Fl.Val.con{x, y}} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.ctor{+k, Fl.Val.lab{+x}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k, Fl.Val.lab{x}}} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.ctor{+k, Fl.Val.rfl{}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k, Fl.Val.rfl{}}} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.ctor{+k, Fl.Val.opq{}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k, Fl.Val.opq{}}} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.ctor{+k, Fl.Val.tup{+q, +x, +y}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k, Fl.Val.tup{q, x, y}}} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.ctor{+k, Fl.Val.nat{+n}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k, Fl.Val.nat{n}}} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.ctor{+k, Fl.Val.u32{+x}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k, Fl.Val.u32{x}}} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.ctor{+k, Fl.Val.word{+n, +w}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k, Fl.Val.word{n, w}}} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.ctor{+k, Fl.Val.odd{+x}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k, Fl.Val.odd{x}}} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.ctor{+k, Fl.Val.fun{+f, +x}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k, Fl.Val.fun{f, x}}} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.ctor{+k, Fl.Val.exp{+f, +x}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k, Fl.Val.exp{f, x}}} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.ctor{+k, Fl.Val.con{+x, +y}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k, Fl.Val.con{x, y}}} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.ctor{+k, Fl.Val.ctor{+j, +x}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k, Fl.Val.ctor{j, x}}} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.ctor{+k, Fl.Val.nil{}}:
      Equal.cong(List<&2, Word(8n)>, Fl.Atom, j => Fl.Atom.imm{Fl.Val.ctor{j, Fl.Val.nil{}}}, k, Nt.Name.bool(b), Np.same.eq(k, Nt.Name.bool(b), h))

def bool.same(a: Fl.Atom, +b: Bool, h: E.T(Sl.Atom.same(a, Sl.Atom.bool(b)))) -> {a == Sl.Atom.bool(b) : Fl.Atom}:
  match a:
    case Fl.Atom.loc{+j}:
      K.ff({Fl.Atom.loc{j} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Atom.imm{+v}:
      bool.same.imm(v, b, h)

# the operations of two numbers
def shr.is(+c: Fl.Atom, +g: Fl.Val, +x: U32, +v: Fl.Val, +r: {Maybe.bind(&2, Fl.Val, Fl.Val, Some{Fl.Val.u32{x}}, x0 => Maybe.bind(&2, Fl.Val, Fl.Val, Fl.Atom.val(g, c), y0 => Fl.Prim.run(Nt.Prim.u32_shr{}, x0, y0))) == Some{v} : E.Mv()}) -> {Fl.Val.u32{U32.shr(x)} == v : Fl.Val}:
  Y.val2(Some{Fl.Val.u32{x}}, Fl.Atom.val(g, c), x0 => y0 => Fl.Prim.run(Nt.Prim.u32_shr{}, x0, y0), v, {Fl.Val.u32{U32.shr(x)} == v : Fl.Val}, r, u => w => eu => ew =>
    K.some.inj(Fl.Val, Fl.Val.u32{U32.shr(x)}, v, (%ew : {Maybe.bind(&2, Fl.Val, Fl.Val, _, y0 => Fl.Prim.run(Nt.Prim.u32_shr{}, Fl.Val.u32{x}, y0)) == Some{v} : E.Mv()}; r)))

# b is half of x
def Halved(+b: Fl.Atom, +g: Fl.Val, +x: U32) -> Data:
  {Fl.Atom.val(g, b) == Some{Fl.Val.u32{U32.shr(x)}} : E.Mv()}

def half.go(+a: Fl.Atom, +c: Fl.Atom, +b: Fl.Atom, +i: Nat, +g: Fl.Val, +x: U32, n: {Fl.Val.at(g, i) == Some{Fl.Val.u32{x}} : E.Mv()}, s: {a == Fl.Atom.loc{i} : Fl.Atom}, o: Atom.op(Fl.Op.prim{Nt.Prim.u32_shr{}, a, c}, b, g)) -> Halved(b, g, x):
  match o:
    case Tuple{+v, Tuple{+q, +r}}:
      %Equal.sym(Fl.Val, Fl.Val.u32{U32.shr(x)}, v, shr.is(c, g, x, v,
        (%n : {Maybe.bind(&2, Fl.Val, Fl.Val, _, x0 => Maybe.bind(&2, Fl.Val, Fl.Val, Fl.Atom.val(g, c), y0 => Fl.Prim.run(Nt.Prim.u32_shr{}, x0, y0))) == Some{v} : E.Mv()};
        %s : {Fl.Op.run(Fl.Op.prim{Nt.Prim.u32_shr{}, _, c}, g) == Some{v} : E.Mv()}; r))) : {Fl.Atom.val(g, b) == Some{_} : E.Mv()}
      q

def half.of(o: Maybe<&2, Fl.Op>, +ks: List<&2, Sl.Known>, +b: Fl.Atom, +i: Nat, +g: Fl.Val, +x: U32, +k: Y.Knowns(ks, g), +e: {Sl.Known.at(ks, b) == o : Maybe<&2, Fl.Op>}, +n: {Fl.Val.at(g, i) == Some{Fl.Val.u32{x}} : E.Mv()}, h: E.T(Sl.Op.is_half(o, Fl.Atom.loc{i}))) -> Halved(b, g, x):
  match o:
    case Some{Fl.Op.prim{+p, +a, +c}}:
      match p:
        case Nt.Prim.u32_shr{}:
          half.go(a, c, b, i, g, x, n, loc.same(a, i, h), found.at(ks, b, Fl.Op.prim{Nt.Prim.u32_shr{}, a, c}, g, k, e))
        case Nt.Prim.nat_add{}:
          K.ff(Halved(b, g, x), h)
        case Nt.Prim.nat_sub{}:
          K.ff(Halved(b, g, x), h)
        case Nt.Prim.nat_mul{}:
          K.ff(Halved(b, g, x), h)
        case Nt.Prim.nat_double{}:
          K.ff(Halved(b, g, x), h)
        case Nt.Prim.nat_pred{}:
          K.ff(Halved(b, g, x), h)
        case Nt.Prim.nat_div{}:
          K.ff(Halved(b, g, x), h)
        case Nt.Prim.nat_mod{}:
          K.ff(Halved(b, g, x), h)
        case Nt.Prim.u32_add{}:
          K.ff(Halved(b, g, x), h)
        case Nt.Prim.u32_sub{}:
          K.ff(Halved(b, g, x), h)
        case Nt.Prim.u32_mul{}:
          K.ff(Halved(b, g, x), h)
        case Nt.Prim.u32_div{}:
          K.ff(Halved(b, g, x), h)
        case Nt.Prim.u32_mod{}:
          K.ff(Halved(b, g, x), h)
        case Nt.Prim.u32_and{}:
          K.ff(Halved(b, g, x), h)
        case Nt.Prim.u32_or{}:
          K.ff(Halved(b, g, x), h)
        case Nt.Prim.u32_xor{}:
          K.ff(Halved(b, g, x), h)
        case Nt.Prim.u32_not{}:
          K.ff(Halved(b, g, x), h)
        case Nt.Prim.u32_inc{}:
          K.ff(Halved(b, g, x), h)
        case Nt.Prim.u32_shl{}:
          K.ff(Halved(b, g, x), h)
        case Nt.Prim.u32_shln{}:
          K.ff(Halved(b, g, x), h)
        case Nt.Prim.u32_shrn{}:
          K.ff(Halved(b, g, x), h)
        case Nt.Prim.u32_to_nat{}:
          K.ff(Halved(b, g, x), h)
        case Nt.Prim.u32_count{_}:
          K.ff(Halved(b, g, x), h)
        case Nt.Prim.u32_from_nat{}:
          K.ff(Halved(b, g, x), h)
        case Nt.Prim.u32_fit{_}:
          K.ff(Halved(b, g, x), h)
        case Nt.Prim.word_u32{_}:
          K.ff(Halved(b, g, x), h)
        case Nt.Prim.word_nat{_}:
          K.ff(Halved(b, g, x), h)
        case Nt.Prim.u32_word{}:
          K.ff(Halved(b, g, x), h)
        case Nt.Prim.word_tail{_}:
          K.ff(Halved(b, g, x), h)
        case Nt.Prim.f32{_}:
          K.ff(Halved(b, g, x), h)
    case Some{Fl.Op.tup{_, _, _}}:
      K.ff(Halved(b, g, x), h)
    case Some{Fl.Op.con{_, _}}:
      K.ff(Halved(b, g, x), h)
    case Some{Fl.Op.whole{_}}:
      K.ff(Halved(b, g, x), h)
    case Some{Fl.Op.ctor{_, _}}:
      K.ff(Halved(b, g, x), h)
    case Some{Fl.Op.fun{_, _}}:
      K.ff(Halved(b, g, x), h)
    case Some{Fl.Op.exp{_, _}}:
      K.ff(Halved(b, g, x), h)
    case Some{Fl.Op.pick{_, _, _, _, _}}:
      K.ff(Halved(b, g, x), h)
    case None{}:
      K.ff(Halved(b, g, x), h)

# what the walk gets: n and i are numbers, and z says if i is in the first half of n
def Fine(+n: Fl.Atom, +i: Fl.Atom, +z: Fl.Atom, +g: Fl.Val) -> Data:
  Hp.Ex(U32, +x => Hp.Ex(U32, +y => K.P2({Fl.Atom.val(g, n) == Some{Fl.Val.u32{x}} : E.Mv()}, K.P2({Fl.Atom.val(g, i) == Some{Fl.Val.u32{y}} : E.Mv()}, {Fl.Atom.val(g, z) == Some{Fl.Val.bool(U32.is_lt(y, U32.shr(x)))} : E.Mv()}))))

def bool.val(b: Bool, +g: Fl.Val, +v: Fl.Val, h: {Fl.Atom.val(g, Fl.Pick.atom(b, Sl.Atom.bool(True{}), Sl.Atom.bool(False{}))) == Some{v} : E.Mv()}) -> {Fl.Val.bool(b) == v : Fl.Val}:
  match b:
    case True{}:
      K.some.inj(Fl.Val, Fl.Val.bool(True{}), v, h)
    case False{}:
      K.some.inj(Fl.Val, Fl.Val.bool(False{}), v, h)

def first.go(+a: Fl.Atom, +b: Fl.Atom, +x0: Fl.Atom, +y0: Fl.Atom, +i: Nat, +z: Fl.Atom, +g: Fl.Val, +x: U32, +y: U32, ea: {a == Fl.Atom.loc{i} : Fl.Atom}, eb: Halved(b, g, x), ex: {x0 == Sl.Atom.bool(True{}) : Fl.Atom}, ey: {y0 == Sl.Atom.bool(False{}) : Fl.Atom},
  n: {Fl.Val.at(g, i) == Some{Fl.Val.u32{y}} : E.Mv()}, o: Atom.op(Fl.Op.pick{Nt.Rel.lt{}, a, b, x0, y0}, z, g)) -> {Fl.Atom.val(g, z) == Some{Fl.Val.bool(U32.is_lt(y, U32.shr(x)))} : E.Mv()}:
  match o:
    case Tuple{+v, Tuple{+q, +r}}:
      %Equal.sym(Fl.Val, Fl.Val.bool(U32.is_lt(y, U32.shr(x))), v, bool.val(U32.is_lt(y, U32.shr(x)), g, v,
        (%eb : {Maybe.bind(&2, Bool, Fl.Val, Fl.Rel.maybe(Nt.Rel.lt{}, Some{Fl.Val.u32{y}}, _), c => Fl.Atom.val(g, Fl.Pick.atom(c, Sl.Atom.bool(True{}), Sl.Atom.bool(False{})))) == Some{v} : E.Mv()};
        %n : {Maybe.bind(&2, Bool, Fl.Val, Fl.Rel.maybe(Nt.Rel.lt{}, _, Fl.Atom.val(g, b)), c => Fl.Atom.val(g, Fl.Pick.atom(c, Sl.Atom.bool(True{}), Sl.Atom.bool(False{})))) == Some{v} : E.Mv()};
        %ea : {Fl.Op.run(Fl.Op.pick{Nt.Rel.lt{}, _, b, Sl.Atom.bool(True{}), Sl.Atom.bool(False{})}, g) == Some{v} : E.Mv()};
        %ex : {Fl.Op.run(Fl.Op.pick{Nt.Rel.lt{}, a, b, _, Sl.Atom.bool(False{})}, g) == Some{v} : E.Mv()};
        %ey : {Fl.Op.run(Fl.Op.pick{Nt.Rel.lt{}, a, b, x0, _}, g) == Some{v} : E.Mv()}; r))) : {Fl.Atom.val(g, z) == Some{_} : E.Mv()}
      q

def Rels(o: Maybe<&2, Fl.Op>) -> Maybe<&2, Nt.Rel>:
  match o:
    case Some{Fl.Op.pick{r, _, _, _, _}}:
      Some{r}
    case _:
      None{}

def first.of(o: Maybe<&2, Fl.Op>, +ks: List<&2, Sl.Known>, +z: Fl.Atom, +i: Nat, +j: Nat, +g: Fl.Val, +x: U32, +y: U32, +k: Y.Knowns(ks, g), +e: {Sl.Known.at(ks, z) == o : Maybe<&2, Fl.Op>}, +nx: {Fl.Val.at(g, j) == Some{Fl.Val.u32{x}} : E.Mv()}, +ny: {Fl.Val.at(g, i) == Some{Fl.Val.u32{y}} : E.Mv()},
  +h: E.T(Sl.Op.is_first(o, Fl.Atom.loc{i}, Fl.Atom.loc{j}, ks))) -> {Fl.Atom.val(g, z) == Some{Fl.Val.bool(U32.is_lt(y, U32.shr(x)))} : E.Mv()}:
  match o:
    case Some{Fl.Op.pick{Nt.Rel.lt{}, +a, +b, +x0, +y0}}:
      +A = Sl.Atom.same(a, Fl.Atom.loc{i})
      +B = Sl.Atom.same(x0, Sl.Atom.bool(True{}))
      +C = Sl.Atom.same(y0, Sl.Atom.bool(False{}))
      +D = Sl.Op.is_half(Sl.Known.at(ks, b), Fl.Atom.loc{j})
      +h1 = {K.and.r(A, B && (C && D), h) : E.T(B && (C && D))}
      +h2 = {K.and.r(B, C && D, h1) : E.T(C && D)}
      first.go(a, b, x0, y0, i, z, g, x, y, loc.same(a, i, K.and.l(A, B && (C && D), h)), half.of(Sl.Known.at(ks, b), ks, b, j, g, x, k, {==}, nx, K.and.r(C, D, h2)), bool.same(x0, True{}, K.and.l(B, C && D, h1)), bool.same(y0, False{}, K.and.l(C, D, h2)), ny,
        found.at(ks, z, Fl.Op.pick{Nt.Rel.lt{}, a, b, x0, y0}, g, k, e))
    case Some{Fl.Op.pick{Nt.Rel.eq{}, _, _, _, _}}:
      K.ff({Fl.Atom.val(g, z) == Some{Fl.Val.bool(U32.is_lt(y, U32.shr(x)))} : E.Mv()}, h)
    case Some{Fl.Op.pick{Nt.Rel.bit{}, _, _, _, _}}:
      K.ff({Fl.Atom.val(g, z) == Some{Fl.Val.bool(U32.is_lt(y, U32.shr(x)))} : E.Mv()}, h)
    case Some{Fl.Op.tup{_, _, _}}:
      K.ff({Fl.Atom.val(g, z) == Some{Fl.Val.bool(U32.is_lt(y, U32.shr(x)))} : E.Mv()}, h)
    case Some{Fl.Op.con{_, _}}:
      K.ff({Fl.Atom.val(g, z) == Some{Fl.Val.bool(U32.is_lt(y, U32.shr(x)))} : E.Mv()}, h)
    case Some{Fl.Op.whole{_}}:
      K.ff({Fl.Atom.val(g, z) == Some{Fl.Val.bool(U32.is_lt(y, U32.shr(x)))} : E.Mv()}, h)
    case Some{Fl.Op.ctor{_, _}}:
      K.ff({Fl.Atom.val(g, z) == Some{Fl.Val.bool(U32.is_lt(y, U32.shr(x)))} : E.Mv()}, h)
    case Some{Fl.Op.fun{_, _}}:
      K.ff({Fl.Atom.val(g, z) == Some{Fl.Val.bool(U32.is_lt(y, U32.shr(x)))} : E.Mv()}, h)
    case Some{Fl.Op.exp{_, _}}:
      K.ff({Fl.Atom.val(g, z) == Some{Fl.Val.bool(U32.is_lt(y, U32.shr(x)))} : E.Mv()}, h)
    case Some{Fl.Op.prim{_, _, _}}:
      K.ff({Fl.Atom.val(g, z) == Some{Fl.Val.bool(U32.is_lt(y, U32.shr(x)))} : E.Mv()}, h)
    case None{}:
      K.ff({Fl.Atom.val(g, z) == Some{Fl.Val.bool(U32.is_lt(y, U32.shr(x)))} : E.Mv()}, h)

def fine.of(+z: Fl.Atom, +i: Nat, +j: Nat, +g: Fl.Val, +ks: List<&2, Sl.Known>, k: Y.Knowns(ks, g), h: E.T(Sl.Op.is_first(Sl.Known.at(ks, z), Fl.Atom.loc{i}, Fl.Atom.loc{j}, ks)), +x: U32, +y: U32,
  +p: {Fl.Val.at(g, j) == Some{Fl.Val.u32{x}} : E.Mv()}, +q: {Fl.Val.at(g, i) == Some{Fl.Val.u32{y}} : E.Mv()}) -> Fine(Fl.Atom.loc{j}, Fl.Atom.loc{i}, z, g):
  (x, (y, (p, (q, first.of(Sl.Known.at(ks, z), ks, z, i, j, g, x, y, k, {==}, p, q, h)))))

def fine.go(+z: Fl.Atom, +i: Nat, +j: Nat, +g: Fl.Val, +ks: List<&2, Sl.Known>, k: Y.Knowns(ks, g), h: E.T(Sl.Op.is_first(Sl.Known.at(ks, z), Fl.Atom.loc{i}, Fl.Atom.loc{j}, ks)), a: U32.at(j, g), b: U32.at(i, g)) -> Fine(Fl.Atom.loc{j}, Fl.Atom.loc{i}, z, g):
  (+x, p) = a
  (+y, q) = b
  fine.of(z, i, j, g, ks, k, h, x, y, p, q)

# LAW: the arguments are what the join looks for
def fine(n: Fl.Atom, i: Fl.Atom, +z: Fl.Atom, +g: Fl.Val, +ks: List<&2, Sl.Known>, +k: Y.Knowns(ks, g), +h: E.T(Sl.Args.are_fine(n, i, z, ks))) -> Fine(n, i, z, g):
  match n i:
    case Fl.Atom.loc{+j} Fl.Atom.loc{+l}:
      +A = Sl.Atom.is_u32(ks, Fl.Atom.loc{j})
      +B = Sl.Atom.is_u32(ks, Fl.Atom.loc{l})
      +C = Sl.Op.is_first(Sl.Known.at(ks, z), Fl.Atom.loc{l}, Fl.Atom.loc{j}, ks)
      +h1 = {K.and.r(A, B && C, h) : E.T(B && C)}
      fine.go(z, l, j, g, ks, k, K.and.r(B, C, h1), is.u32(ks, Fl.Atom.loc{j}, g, k, K.and.l(A, B && C, h)), is.u32(ks, Fl.Atom.loc{l}, g, k, K.and.l(B, C, h1)))
    case Fl.Atom.loc{+j} Fl.Atom.imm{+v}:
      K.ff(Fine(Fl.Atom.loc{j}, Fl.Atom.imm{v}, z, g), K.and.r(Sl.Atom.is_u32(ks, Fl.Atom.loc{j}), False{}, h))
    case Fl.Atom.imm{+v} +i0:
      K.ff(Fine(Fl.Atom.imm{v}, i0, z, g), h)
