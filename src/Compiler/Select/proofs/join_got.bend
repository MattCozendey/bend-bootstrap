# selection: the atoms of the joined code
# =======================================
#
# The joined code makes the cells that its atoms need first. And what it knows of a walk's
# arguments holds.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Names/proof.bend as Np
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Drive/proofs/call_does.bend as Cd
import ./join_env.bend as E
import ./join_sym.bend as Y
import ../../../Shared/proofs/split.bend as By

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

# the atom a, when it holds the place of a size, is not in a cell
def Keeps(+a: Fl.Atom, s: Sl.Sym) -> Data:
  match s:
    case Sl.Sym.atom{+b}:
      E.Kept(a, b)
    case Sl.Sym.ctor{_, _}:
      {Fl.Atom.is_nil(a) == False{} : Bool}

def gots(as: List<&2, Fl.Atom>, +env: Y.Syms(), +n: Nat, +e: Fl.Val, +g: Fl.Val, +v: Y.Envs(env, g, e), +l: {Fl.Val.length(g) == n : Nat}) -> Ok(Sl.Gots.of(as, env, n), as, e, g):
  match as:
    case Nil{}:
      (g, ({==}, (E.ext.refl(g), (l, Unit{}))))
    case Con{+a, +as1}:
      {\{Sl.Sym.atom: +b => h4 => o2 => {\{Sl.Got: _ => _ => _ => \{Tuple: +g12 => \{Tuple: p => \{Tuple: +x2 => \{Tuple: l2 => w2 => (g12, (p, (x2, (l2, ((E.hold.ext(Fl.Atom.val(e, a), g, g12, b, x2, By.maybe(Fl.Val, Fl.Atom.val(e, a), m2 => @h2: Y.May(m2, Sl.Sym.atom{b}, g) -> E.Hold(m2, g, b), h2 => Unit{}, _ => h2 => h2)(h4)), o2), w2))))); \{}}; \{}}; \{}}; \{}}; \{}} : @r2: Sl.Got -> @k2: Ok(r2, as1, e, g) -> Ok(Sl.Got.before([b], Nil{}, r2), Con{a, as1}, e, g)}(Sl.Gots.of(as1, env, n), gots(as1, env, n, e, g, v, l)); \{Sl.Sym.ctor: +k => +bs => h4 => o2 => {\{Some: +v22 => +q3 => \{Tuple: +p3 => \{Tuple: +vs => \{Tuple: +y => \{Tuple: +r => t => {\{Sl.Got: _ => _ => _ => \{Tuple: +g13 => \{Tuple: p2 => \{Tuple: +x22 => \{Tuple: q2 => w3 => (g13, ((v22, ((%Equal.sym(List<&2, Word(8n)>, k, Sl.Name.tuple(), p3) : {Fl.Op.run(Fl.Op.ctor{_, bs}, g) == Some{v22} : E.Mv()}; %Equal.sym(E.Mv(), Fl.Atom.vals(g, bs), Some{vs}, y) : {Maybe.map(&2, Fl.Val, Fl.Val, x3 => Fl.Val.pack(Sl.Name.tuple(), x3), _) == Some{v22} : E.Mv()}; %Equal.sym(Fl.Val, v22, Y.Tupled(vs), r) : {Some{Fl.Val.pack(Sl.Name.tuple(), vs)} == Some{_} : E.Mv()}; {==}), (t, (Unit{}, p2)))), (E.ext.trans(g, Fl.Val.snoc(g, v22), g13, E.ext.snoc(g, v22), x22), (q2, ((E.hold.ext(Fl.Atom.val(e, a), Fl.Val.snoc(g, v22), g13, Sl.Loc(n), x22, (%Equal.sym(E.Mv(), Fl.Atom.val(e, a), Some{v22}, q3) : E.Hold(_, Fl.Val.snoc(g, v22), Sl.Loc(n)); at.level(g, v22, n, l))), E.kept.no(Sl.Loc(n), a, o2)), w3))))); \{}}; \{}}; \{}}; \{}}; \{}} : @r22: Sl.Got -> @k22: Ok(r22, as1, e, Fl.Val.snoc(g, v22)) -> Ok(Sl.Got.before([Sl.Loc(n)], [Fl.Op.ctor{k, bs}], r22), Con{a, as1}, e, g)}(Sl.Gots.of(as1, env, 1n+n), gots(as1, env, 1n+n, e, Fl.Val.snoc(g, v22), Y.envs.ext(env, g, Fl.Val.snoc(g, v22), e, E.ext.snoc(g, v22), v), len.level(g, v22, n, l))); \{}}; \{}}; \{}}; \{}}; \{None: +q3 => h3 => K.ft(Ok(Sl.Got.before([Sl.Loc(n)], [Fl.Op.ctor{k, bs}], Sl.Gots.of(as1, env, 1n+n)), Con{a, as1}, e, g), Equal.sym(Bool, False{}, True{}, Equal.cong(Sl.Sym, Bool, s3 => {\{Sl.Sym.atom: _ => True{}; \{Sl.Sym.ctor: _ => _ => False{}; \{}}} : @s22: Sl.Sym -> Bool}(s3), Sl.Sym.ctor{k, bs}, Sl.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}}, h3))); \{}}} : @m3: Maybe<&2, Fl.Val> -> @+q3: {Fl.Atom.val(e, a) == m3 : E.Mv()} -> @h3: Y.May(m3, Sl.Sym.ctor{k, bs}, g) -> Ok(Sl.Got.before([Sl.Loc(n)], [Fl.Op.ctor{k, bs}], Sl.Gots.of(as1, env, 1n+n)), Con{a, as1}, e, g)}(Fl.Atom.val(e, a), {==}, h4); \{}}} : @s4: Sl.Sym -> @h4: Y.May(Fl.Atom.val(e, a), s4, g) -> @o2: Keeps(a, s4) -> Ok(Sl.Got.then(Sl.Sym.got(s4, n), m5 => Sl.Gots.of(as1, env, m5)), Con{a, as1}, e, g)}(Sl.Env.sym(env, a), Y.level(a, env, e, g, v), {\{Fl.Atom.imm: +v2 => E.kept.self(Fl.Atom.imm{v2}); \{Fl.Atom.loc: +i => {\{Sl.Sym.atom: _ => {==}; \{Sl.Sym.ctor: _ => _ => {==}; \{}}} : @s2: Sl.Sym -> Keeps(Fl.Atom.loc{i}, s2)}(Sl.Env.sym(env, Fl.Atom.loc{i})); \{}}} : @a2: Fl.Atom -> Keeps(a2, Sl.Env.sym(env, a2))}(a))

def Got.op(+o: Fl.Op, +i: Nat, +g: Fl.Val) -> Data:
  Hp.Ex(Fl.Val, +v => K.P2({Fl.Val.at(g, i) == Some{v} : E.Mv()}, {Fl.Op.run(o, g) == Some{v} : E.Mv()}))

def found(ks: List<&2, Sl.Known>, +i: Nat, +o: Fl.Op, +g: Fl.Val, h: Y.Knowns(ks, g), e: {Sl.Known.find(ks, i) == Some{o} : Maybe<&2, Fl.Op>}) -> Got.op(o, i, g):
  match ks:
    case Nil{}:
      K.none.some(Fl.Op, Got.op(o, i, g), o, e)
    case Con{Sl.Known.op{+j, +p}, +rest}:
      (+a, b) = h
      By.bool(Nat.is_eq(j, i), b2 => @h2: {Sl.Known.find.if(b2, p, u => Sl.Known.find(rest, i)) == Some{o} : Maybe<&2, Fl.Op>} -> @t: (@x: {b2 == True{} : Bool} -> @y: {p == o : Fl.Op} -> Got.op(o, i, g)) -> Got.op(o, i, g), h2 => t => t({==}, K.some.inj(Fl.Op, p, o, h2)), h2 => t => found(rest, i, o, g, b, h2))(e)(x => y => (%K.eq.nat(j, i, x) : Got.op(o, _, g); %y : Got.op(_, j, g); a))
    case Con{Sl.Known.u32{_}, +rest}:
      (_, b) = h
      found(rest, i, o, g, b, e)

def Atom.op(+o: Fl.Op, +a: Fl.Atom, +g: Fl.Val) -> Data:
  Hp.Ex(Fl.Val, +v => K.P2({Fl.Atom.val(g, a) == Some{v} : E.Mv()}, {Fl.Op.run(o, g) == Some{v} : E.Mv()}))

def found.at(+ks: List<&2, Sl.Known>, a: Fl.Atom, +o: Fl.Op, +g: Fl.Val, h: Y.Knowns(ks, g), e: {Sl.Known.at(ks, a) == Some{o} : Maybe<&2, Fl.Op>}) -> Atom.op(o, a, g):
  match a:
    case Fl.Atom.loc{+i}:
      found(ks, i, o, g, h, e)
    case Fl.Atom.imm{+v}:
      K.none.some(Fl.Op, Atom.op(o, a, g), o, e)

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
      K.ff({t == Nt.Num.u32{} : Nt.Num}, h)
    case Nt.Num.word{_}:
      K.ff({t == Nt.Num.u32{} : Nt.Num}, h)

def Is.u32(+v: Fl.Val) -> Data:
  Hp.Ex(U32, +x => {v == Fl.Val.u32{x} : Fl.Val})

def U32.at(+j: Nat, +g: Fl.Val) -> Data:
  Hp.Ex(U32, +x => {Fl.Val.at(g, j) == Some{Fl.Val.u32{x}} : E.Mv()})

def u32.of(+v: Fl.Val, +j: Nat, +g: Fl.Val, q: {Fl.Val.at(g, j) == Some{v} : E.Mv()}, h: Is.u32(v)) -> U32.at(j, g):
  match h:
    case Tuple{+x, e}:
      (x, (%e : {Fl.Val.at(g, j) == Some{_} : E.Mv()}; q))

def has.op(o: Fl.Op, +j: Nat, +i: Nat, +g: Fl.Val, -rest: Bool, -ks: List<&2, Sl.Known>, a: Got.op(o, j, g), e: E.T(Sl.Known.has_u32(Con{Sl.Known.op{j, o}, ks}, i)), k: E.T(Sl.Known.has_u32(ks, i)) -> U32.at(i, g)) -> U32.at(i, g):
  match o:
    case Fl.Op.prim{+p, +x, +y}:
      or.go(Nat.is_eq(j, i) && Nt.Num.is_eq(Nt.Prim.num(p), Nt.Num.u32{}), Sl.Known.has_u32(ks, i), U32.at(i, g), e,
        +t => (%K.eq.nat(j, i, K.and.l(Nat.is_eq(j, i), Nt.Num.is_eq(Nt.Prim.num(p), Nt.Num.u32{}), t)) : U32.at(_, g); {\{Tuple: +v => \{Tuple: +q => +r => Y.val2(Fl.Atom.val(g, x), Fl.Atom.val(g, y), x4 => y2 => Fl.Prim.run(p, x4, y2), v, U32.at(j, g), r, x4 => y2 => +ex => +ey => u32.of(v, j, g, q, By.maybe(Nt.Number, Fl.Val.number(x4), a2 => @e3: {Maybe.bind(&2, Nt.Number, Fl.Val, a2, x2 => Maybe.map(&2, Nt.Number, Fl.Val, z => Fl.Number.val(z), Nt.Prim.run(p, x2, Fl.Number.or(Fl.Val.number(y2))))) == Some{v} : E.Mv()} -> Is.u32(v), e3 => E.none.at(Is.u32(v), v, e3), +x2 => e3 => By.maybe(Nt.Number, Nt.Prim.run(p, x2, Fl.Number.or(Fl.Val.number(y2))), m => @h2: E.T(Cd.Gives(m, Nt.Num.u32{})) -> @e2: {Maybe.map(&2, Nt.Number, Fl.Val, z2 => Fl.Number.val(z2), m) == Some{v} : E.Mv()} -> Is.u32(v), h2 => e2 => E.none.at(Is.u32(v), v, e2), +z2 => h2 => e2 => (%K.some.inj(Fl.Val, Fl.Number.val(z2), v, e2) : Is.u32(_); {\{Nt.Number.u32: +x3 => h3 => (x3, {==}); \{Nt.Number.nat: +n => h3 => K.ff(Is.u32(Fl.Val.nat{n}), h3); \{Nt.Number.word: +n => +w => h3 => K.ff(Is.u32(Fl.Val.word{n, w}), h3); \{}}}} : @z3: Nt.Number -> @h3: E.T(Nt.Num.is_eq(Nt.Num.of(z3), Nt.Num.u32{})) -> Is.u32(Fl.Number.val(z3))}(z2, h2)))((%num.u32(Nt.Prim.num(p), K.and.r(Nat.is_eq(j, i), Nt.Num.is_eq(Nt.Prim.num(p), Nt.Num.u32{}), t)) : E.T(Cd.Gives(Nt.Prim.run(p, x2, Fl.Number.or(Fl.Val.number(y2))), _)); Cd.prim.kind(p, x2, Fl.Number.or(Fl.Val.number(y2)))))(e3))((%ey : {Maybe.bind(&2, Fl.Val, Fl.Val, Some{x4}, x0 => Maybe.bind(&2, Fl.Val, Fl.Val, _, y0 => Fl.Prim.run(p, x0, y0))) == Some{v} : E.Mv()}; %ex : {Maybe.bind(&2, Fl.Val, Fl.Val, _, x0 => Maybe.bind(&2, Fl.Val, Fl.Val, Fl.Atom.val(g, y), y0 => Fl.Prim.run(p, x0, y0))) == Some{v} : E.Mv()}; r)))); \{}}; \{}} : @o2: Got.op(Fl.Op.prim{p, x, y}, j, g) -> U32.at(j, g)}(a)), k)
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
    case Fl.Atom.imm{_}:
      K.ff(Num.at(a, g), e)

def loc.same(a: Fl.Atom, +i: Nat, h: E.T(Sl.Atom.same(a, Fl.Atom.loc{i}))) -> {a == Fl.Atom.loc{i} : Fl.Atom}:
  match a:
    case Fl.Atom.loc{+j}:
      Equal.cong(Nat, Fl.Atom, n => Fl.Atom.loc{n}, j, i, K.eq.nat(j, i, h))
    case Fl.Atom.imm{+v}:
      match v:
        case Fl.Val.lab{_}:
          K.ff({Fl.Atom.imm{v} == Fl.Atom.loc{i} : Fl.Atom}, h)
        case Fl.Val.rfl{}:
          K.ff({Fl.Atom.imm{v} == Fl.Atom.loc{i} : Fl.Atom}, h)
        case Fl.Val.opq{}:
          K.ff({Fl.Atom.imm{v} == Fl.Atom.loc{i} : Fl.Atom}, h)
        case Fl.Val.tup{_, _, _}:
          K.ff({Fl.Atom.imm{v} == Fl.Atom.loc{i} : Fl.Atom}, h)
        case Fl.Val.nat{_}:
          K.ff({Fl.Atom.imm{v} == Fl.Atom.loc{i} : Fl.Atom}, h)
        case Fl.Val.u32{_}:
          K.ff({Fl.Atom.imm{v} == Fl.Atom.loc{i} : Fl.Atom}, h)
        case Fl.Val.word{_, _}:
          K.ff({Fl.Atom.imm{v} == Fl.Atom.loc{i} : Fl.Atom}, h)
        case Fl.Val.odd{_}:
          K.ff({Fl.Atom.imm{v} == Fl.Atom.loc{i} : Fl.Atom}, h)
        case Fl.Val.fun{_, _}:
          K.ff({Fl.Atom.imm{v} == Fl.Atom.loc{i} : Fl.Atom}, h)
        case Fl.Val.exp{_, _}:
          K.ff({Fl.Atom.imm{v} == Fl.Atom.loc{i} : Fl.Atom}, h)
        case Fl.Val.nil{}:
          K.ff({Fl.Atom.imm{v} == Fl.Atom.loc{i} : Fl.Atom}, h)
        case Fl.Val.con{_, _}:
          K.ff({Fl.Atom.imm{v} == Fl.Atom.loc{i} : Fl.Atom}, h)
        case Fl.Val.ctor{_, Fl.Val.lab{_}}:
          K.ff({Fl.Atom.imm{v} == Fl.Atom.loc{i} : Fl.Atom}, h)
        case Fl.Val.ctor{_, Fl.Val.rfl{}}:
          K.ff({Fl.Atom.imm{v} == Fl.Atom.loc{i} : Fl.Atom}, h)
        case Fl.Val.ctor{_, Fl.Val.opq{}}:
          K.ff({Fl.Atom.imm{v} == Fl.Atom.loc{i} : Fl.Atom}, h)
        case Fl.Val.ctor{_, Fl.Val.tup{_, _, _}}:
          K.ff({Fl.Atom.imm{v} == Fl.Atom.loc{i} : Fl.Atom}, h)
        case Fl.Val.ctor{_, Fl.Val.nat{_}}:
          K.ff({Fl.Atom.imm{v} == Fl.Atom.loc{i} : Fl.Atom}, h)
        case Fl.Val.ctor{_, Fl.Val.u32{_}}:
          K.ff({Fl.Atom.imm{v} == Fl.Atom.loc{i} : Fl.Atom}, h)
        case Fl.Val.ctor{_, Fl.Val.word{_, _}}:
          K.ff({Fl.Atom.imm{v} == Fl.Atom.loc{i} : Fl.Atom}, h)
        case Fl.Val.ctor{_, Fl.Val.odd{_}}:
          K.ff({Fl.Atom.imm{v} == Fl.Atom.loc{i} : Fl.Atom}, h)
        case Fl.Val.ctor{_, Fl.Val.fun{_, _}}:
          K.ff({Fl.Atom.imm{v} == Fl.Atom.loc{i} : Fl.Atom}, h)
        case Fl.Val.ctor{_, Fl.Val.exp{_, _}}:
          K.ff({Fl.Atom.imm{v} == Fl.Atom.loc{i} : Fl.Atom}, h)
        case Fl.Val.ctor{_, Fl.Val.con{_, _}}:
          K.ff({Fl.Atom.imm{v} == Fl.Atom.loc{i} : Fl.Atom}, h)
        case Fl.Val.ctor{_, Fl.Val.ctor{_, _}}:
          K.ff({Fl.Atom.imm{v} == Fl.Atom.loc{i} : Fl.Atom}, h)
        case Fl.Val.ctor{_, Fl.Val.nil{}}:
          K.ff({Fl.Atom.imm{v} == Fl.Atom.loc{i} : Fl.Atom}, h)

def bool.same.imm(v: Fl.Val, +b: Bool, h: E.T(Sl.Atom.same(Fl.Atom.imm{v}, Sl.Atom.bool(b)))) -> {Fl.Atom.imm{v} == Sl.Atom.bool(b) : Fl.Atom}:
  match v:
    case Fl.Val.lab{_}:
      K.ff({Fl.Atom.imm{v} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.rfl{}:
      K.ff({Fl.Atom.imm{v} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.opq{}:
      K.ff({Fl.Atom.imm{v} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.tup{_, _, _}:
      K.ff({Fl.Atom.imm{v} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.nat{_}:
      K.ff({Fl.Atom.imm{v} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.u32{_}:
      K.ff({Fl.Atom.imm{v} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.word{_, _}:
      K.ff({Fl.Atom.imm{v} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.odd{_}:
      K.ff({Fl.Atom.imm{v} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.fun{_, _}:
      K.ff({Fl.Atom.imm{v} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.exp{_, _}:
      K.ff({Fl.Atom.imm{v} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.nil{}:
      K.ff({Fl.Atom.imm{v} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.con{_, _}:
      K.ff({Fl.Atom.imm{v} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.ctor{_, Fl.Val.lab{_}}:
      K.ff({Fl.Atom.imm{v} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.ctor{_, Fl.Val.rfl{}}:
      K.ff({Fl.Atom.imm{v} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.ctor{_, Fl.Val.opq{}}:
      K.ff({Fl.Atom.imm{v} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.ctor{_, Fl.Val.tup{_, _, _}}:
      K.ff({Fl.Atom.imm{v} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.ctor{_, Fl.Val.nat{_}}:
      K.ff({Fl.Atom.imm{v} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.ctor{_, Fl.Val.u32{_}}:
      K.ff({Fl.Atom.imm{v} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.ctor{_, Fl.Val.word{_, _}}:
      K.ff({Fl.Atom.imm{v} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.ctor{_, Fl.Val.odd{_}}:
      K.ff({Fl.Atom.imm{v} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.ctor{_, Fl.Val.fun{_, _}}:
      K.ff({Fl.Atom.imm{v} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.ctor{_, Fl.Val.exp{_, _}}:
      K.ff({Fl.Atom.imm{v} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.ctor{_, Fl.Val.con{_, _}}:
      K.ff({Fl.Atom.imm{v} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.ctor{+k, Fl.Val.ctor{+j, +x}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{k, Fl.Val.ctor{j, x}}} == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Val.ctor{+k, Fl.Val.nil{}}:
      Equal.cong(List<&2, Word(8n)>, Fl.Atom, j => Fl.Atom.imm{Fl.Val.ctor{j, Fl.Val.nil{}}}, k, Nt.Name.bool(b), Np.same.eq(k, Nt.Name.bool(b), h))

def bool.same(a: Fl.Atom, +b: Bool, h: E.T(Sl.Atom.same(a, Sl.Atom.bool(b)))) -> {a == Sl.Atom.bool(b) : Fl.Atom}:
  match a:
    case Fl.Atom.loc{_}:
      K.ff({a == Sl.Atom.bool(b) : Fl.Atom}, h)
    case Fl.Atom.imm{+v}:
      bool.same.imm(v, b, h)

# b is half of x
def Halved(+b: Fl.Atom, +g: Fl.Val, +x: U32) -> Data:
  {Fl.Atom.val(g, b) == Some{Fl.Val.u32{U32.shr(x)}} : E.Mv()}

def half.of(o: Maybe<&2, Fl.Op>, +ks: List<&2, Sl.Known>, +b: Fl.Atom, +i: Nat, +g: Fl.Val, +x: U32, +k: Y.Knowns(ks, g), +e: {Sl.Known.at(ks, b) == o : Maybe<&2, Fl.Op>}, +n: {Fl.Val.at(g, i) == Some{Fl.Val.u32{x}} : E.Mv()}, +h: E.T(Sl.Op.is_half(o, Fl.Atom.loc{i}))) -> Halved(b, g, x):
  match o:
    case Some{Fl.Op.prim{+p, +a, +c}}:
      match p:
        case Nt.Prim.u32_shr{}:
          {\{Tuple: +v => \{Tuple: +q => +r => (%Equal.sym(Fl.Val, Fl.Val.u32{U32.shr(x)}, v, Y.val2(Some{Fl.Val.u32{x}}, Fl.Atom.val(g, c), x02 => y02 => Fl.Prim.run(Nt.Prim.u32_shr{}, x02, y02), v, {Fl.Val.u32{U32.shr(x)} == v : Fl.Val}, (%n : {Maybe.bind(&2, Fl.Val, Fl.Val, _, x0 => Maybe.bind(&2, Fl.Val, Fl.Val, Fl.Atom.val(g, c), y0 => Fl.Prim.run(Nt.Prim.u32_shr{}, x0, y0))) == Some{v} : E.Mv()}; %loc.same(a, i, h) : {Fl.Op.run(Fl.Op.prim{Nt.Prim.u32_shr{}, _, c}, g) == Some{v} : E.Mv()}; r), u => w => eu => ew => K.some.inj(Fl.Val, Fl.Val.u32{U32.shr(x)}, v, (%ew : {Maybe.bind(&2, Fl.Val, Fl.Val, _, y02 => Fl.Prim.run(Nt.Prim.u32_shr{}, Fl.Val.u32{x}, y02)) == Some{v} : E.Mv()}; (%n : {Maybe.bind(&2, Fl.Val, Fl.Val, _, x0 => Maybe.bind(&2, Fl.Val, Fl.Val, Fl.Atom.val(g, c), y0 => Fl.Prim.run(Nt.Prim.u32_shr{}, x0, y0))) == Some{v} : E.Mv()}; %loc.same(a, i, h) : {Fl.Op.run(Fl.Op.prim{Nt.Prim.u32_shr{}, _, c}, g) == Some{v} : E.Mv()}; r))))) : {Fl.Atom.val(g, b) == Some{_} : E.Mv()}; q); \{}}; \{}} : @o2: Atom.op(Fl.Op.prim{Nt.Prim.u32_shr{}, a, c}, b, g) -> Halved(b, g, x)}(found.at(ks, b, Fl.Op.prim{p, a, c}, g, k, e))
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

# LAW: the arguments are what the join looks for
def fine(n: Fl.Atom, i: Fl.Atom, +z: Fl.Atom, +g: Fl.Val, +ks: List<&2, Sl.Known>, +k: Y.Knowns(ks, g), +h: E.T(Sl.Args.are_fine(n, i, z, ks))) -> Fine(n, i, z, g):
  match n i:
    case Fl.Atom.loc{+j} Fl.Atom.loc{+l}:
      +A = Sl.Atom.is_u32(ks, n)
      +B = Sl.Atom.is_u32(ks, i)
      +C = Sl.Op.is_first(Sl.Known.at(ks, z), i, n, ks)
      +h1 = {K.and.r(A, B && C, h) : E.T(B && C)}
      {\{Tuple: +x => +p => \{Tuple: +y => +q => (x, (y, (p, (q, {\{Some: \{Fl.Op.pick: \{Nt.Rel.lt: +a2 => +b3 => +x0 => +y0 => +e2 => +h4 => (+A = Sl.Atom.same(a2, Fl.Atom.loc{l}); +B = Sl.Atom.same(x0, Sl.Atom.bool(True{})); +C = Sl.Atom.same(y0, Sl.Atom.bool(False{})); +D = Sl.Op.is_half(Sl.Known.at(ks, b3), Fl.Atom.loc{j}); +h12 = {K.and.r(A, B && (C && D), h4) : E.T(B && (C && D))}; +h2 = {K.and.r(B, C && D, h12) : E.T(C && D)}; {\{Tuple: +v => \{Tuple: +q2 => +r => (%Equal.sym(Fl.Val, Fl.Val.bool(U32.is_lt(y, U32.shr(x))), v, By.bool(U32.is_lt(y, U32.shr(x)), b2 => @h3: {Fl.Atom.val(g, Fl.Pick.atom(b2, Sl.Atom.bool(True{}), Sl.Atom.bool(False{}))) == Some{v} : E.Mv()} -> {Fl.Val.bool(b2) == v : Fl.Val}, h3 => K.some.inj(Fl.Val, Fl.Val.bool(True{}), v, h3), h3 => K.some.inj(Fl.Val, Fl.Val.bool(False{}), v, h3))((%half.of(Sl.Known.at(ks, b3), ks, b3, j, g, x, k, {==}, p, K.and.r(C, D, h2)) : {Maybe.bind(&2, Bool, Fl.Val, Fl.Rel.maybe(Nt.Rel.lt{}, Some{Fl.Val.u32{y}}, _), c => Fl.Atom.val(g, Fl.Pick.atom(c, Sl.Atom.bool(True{}), Sl.Atom.bool(False{})))) == Some{v} : E.Mv()}; %q : {Maybe.bind(&2, Bool, Fl.Val, Fl.Rel.maybe(Nt.Rel.lt{}, _, Fl.Atom.val(g, b3)), c => Fl.Atom.val(g, Fl.Pick.atom(c, Sl.Atom.bool(True{}), Sl.Atom.bool(False{})))) == Some{v} : E.Mv()}; %loc.same(a2, l, K.and.l(A, B && (C && D), h4)) : {Fl.Op.run(Fl.Op.pick{Nt.Rel.lt{}, _, b3, Sl.Atom.bool(True{}), Sl.Atom.bool(False{})}, g) == Some{v} : E.Mv()}; %bool.same(x0, True{}, K.and.l(B, C && D, h12)) : {Fl.Op.run(Fl.Op.pick{Nt.Rel.lt{}, a2, b3, _, Sl.Atom.bool(False{})}, g) == Some{v} : E.Mv()}; %bool.same(y0, False{}, K.and.l(C, D, h2)) : {Fl.Op.run(Fl.Op.pick{Nt.Rel.lt{}, a2, b3, x0, _}, g) == Some{v} : E.Mv()}; r))) : {Fl.Atom.val(g, z) == Some{_} : E.Mv()}; q2); \{}}; \{}} : @o2: Atom.op(Fl.Op.pick{Nt.Rel.lt{}, a2, b3, x0, y0}, z, g) -> {Fl.Atom.val(g, z) == Some{Fl.Val.bool(U32.is_lt(y, U32.shr(x)))} : E.Mv()}}(found.at(ks, z, Fl.Op.pick{Nt.Rel.lt{}, a2, b3, x0, y0}, g, k, e2))); \{Nt.Rel.eq: _ => _ => _ => _ => +e2 => +h4 => K.ff({Fl.Atom.val(g, z) == Some{Fl.Val.bool(U32.is_lt(y, U32.shr(x)))} : E.Mv()}, h4); \{Nt.Rel.bit: _ => _ => _ => _ => +e2 => +h4 => K.ff({Fl.Atom.val(g, z) == Some{Fl.Val.bool(U32.is_lt(y, U32.shr(x)))} : E.Mv()}, h4); \{}}}}; \{Fl.Op.tup: _ => _ => _ => +e2 => +h4 => K.ff({Fl.Atom.val(g, z) == Some{Fl.Val.bool(U32.is_lt(y, U32.shr(x)))} : E.Mv()}, h4); \{Fl.Op.con: _ => _ => +e2 => +h4 => K.ff({Fl.Atom.val(g, z) == Some{Fl.Val.bool(U32.is_lt(y, U32.shr(x)))} : E.Mv()}, h4); \{Fl.Op.whole: _ => +e2 => +h4 => K.ff({Fl.Atom.val(g, z) == Some{Fl.Val.bool(U32.is_lt(y, U32.shr(x)))} : E.Mv()}, h4); \{Fl.Op.ctor: _ => _ => +e2 => +h4 => K.ff({Fl.Atom.val(g, z) == Some{Fl.Val.bool(U32.is_lt(y, U32.shr(x)))} : E.Mv()}, h4); \{Fl.Op.fun: _ => _ => +e2 => +h4 => K.ff({Fl.Atom.val(g, z) == Some{Fl.Val.bool(U32.is_lt(y, U32.shr(x)))} : E.Mv()}, h4); \{Fl.Op.exp: _ => _ => +e2 => +h4 => K.ff({Fl.Atom.val(g, z) == Some{Fl.Val.bool(U32.is_lt(y, U32.shr(x)))} : E.Mv()}, h4); \{Fl.Op.prim: _ => _ => _ => +e2 => +h4 => K.ff({Fl.Atom.val(g, z) == Some{Fl.Val.bool(U32.is_lt(y, U32.shr(x)))} : E.Mv()}, h4); \{}}}}}}}}}; \{None: +e2 => +h4 => K.ff({Fl.Atom.val(g, z) == Some{Fl.Val.bool(U32.is_lt(y, U32.shr(x)))} : E.Mv()}, h4); \{}}} : @o3: Maybe<&2, Fl.Op> -> @+e2: {Sl.Known.at(ks, z) == o3 : Maybe<&2, Fl.Op>} -> @+h4: E.T(Sl.Op.is_first(o3, Fl.Atom.loc{l}, Fl.Atom.loc{j}, ks)) -> {Fl.Atom.val(g, z) == Some{Fl.Val.bool(U32.is_lt(y, U32.shr(x)))} : E.Mv()}}(Sl.Known.at(ks, z), {==}, K.and.r(B, C, h1)))))); \{}}; \{}} : @a3: U32.at(j, g) -> @b4: U32.at(l, g) -> Fine(Fl.Atom.loc{j}, Fl.Atom.loc{l}, z, g)}(is.u32(ks, n, g, k, K.and.l(A, B && C, h)), is.u32(ks, i, g, k, K.and.l(B, C, h1)))
    case Fl.Atom.loc{+j} Fl.Atom.imm{_}:
      K.ff(Fine(n, i, z, g), K.and.r(Sl.Atom.is_u32(ks, n), False{}, h))
    case Fl.Atom.imm{_} +i0:
      K.ff(Fine(n, i0, z, g), h)
