# Drive, selects: what the way of a case ends with
# ================================================
#
# When Dr.Arm.end gives a symbol for the code c, this symbol stands for a value, and the
# code of K ends with this value. K runs the code only when the case goes that way (run).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Face/impl.bend as Fc
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./info_spec.bend as Is
import ./val_kit.bend as K
import ./val_num.bend as Nu
import ./code_sym.bend as Sy
import ./code_kit.bend as Ki
import ./code_run.bend as Ru
import ./name_lit.bend as Li
import ./call_on.bend as O
import ./call_const.bend as Co
import ../../../Shared/proofs/split.bend as By

# Kit
# ---

def bind.use(-A: Data, m: Maybe<&2, A>, -f: A -> Maybe<&2, Dr.Sym>, -y: Dr.Sym, h: {Maybe.bind(&2, A, Dr.Sym, m, f) == Some{y} : Maybe<&2, Dr.Sym>}, -G: Type,
  k: @+s: A -> @+e: {m == Some{s} : Maybe<&2, A>} -> @+g: {f(s) == Some{y} : Maybe<&2, Dr.Sym>} -> G) -> G:
  match m:
    case Some{+s}:
      k(s, {==}, h)
    case None{}:
      Ki.none.some(Dr.Sym, G, y, h)

def if.of(b: Bool, -A: Data, a: A) -> R.Data.if(b, A, Unit):
  match b:
    case True{}:
      a
    case False{}:
      Unit{}

def gets.next(+kd: List<&2, Cd.Def>, +a: Cd.State, +w: Cd.Val, +gs: List<&2, Cd.Frame>, h: O.Gets(kd, Cd.State.step(kd, a), w, gs)) -> O.Gets(kd, Cd.Step.next{a}, w, gs):
  (+m, p) = h
  (1n+m, p)

# the symbol y stands for a value, when it is no constant
def Loose(y: Dr.Sym, -kd: List<&2, Cd.Def>, -r: D.Rho()) -> Data:
  match y:
    case Dr.Sym.imm{_}:
      Unit
    case y0:
      Sigma<&2, &2, Cd.Val, w => R.Is(D.Sym.den(kd, r, y0), w)>

# b: K goes this way. Then the run from the step s ends with the value for which the
# symbol y stands
def Ends(b: Bool, +kd: List<&2, Cd.Def>, -r: D.Rho(), -s: Cd.Step, +y: Dr.Sym, +gs: List<&2, Cd.Frame>) -> Data:
  match b:
    case True{}:
      Sigma<&2, &2, Cd.Val, w => R.P2(R.Is(D.Sym.den(kd, r, y), w), O.Gets(kd, s, w, gs))>
    case False{}:
      Loose(y, kd, r)

def ends.of(b: Bool, +kd: List<&2, Cd.Def>, -r: D.Rho(), -s: Cd.Step, +y: Dr.Sym, +gs: List<&2, Cd.Frame>, +w: Cd.Val, d: R.Is(D.Sym.den(kd, r, y), w), g: O.Gets(kd, s, w, gs)) -> Ends(b, kd, r, s, y, gs):
  match b:
    case True{}:
      (w, (d, g))
    case False{}:
      match y:
        case Dr.Sym.imm{_}:
          Unit{}
        case Dr.Sym.nam{_}:
          (w, d)
        case Dr.Sym.con{_, _}:
          (w, d)

def ends.step(b: Bool, +kd: List<&2, Cd.Def>, -r: D.Rho(), +a: Cd.State, -s: Cd.Step, +y: Dr.Sym, +gs: List<&2, Cd.Frame>, e: R.Data.if(b, {Cd.State.step(kd, a) == s : Cd.Step}, Unit), h: Ends(b, kd, r, s, y, gs)) ->
  Ends(b, kd, r, Cd.Step.next{a}, y, gs):
  match b:
    case True{}:
      (+w, (d, g)) = h
      (w, (d, gets.next(kd, a, w, gs, (%Equal.sym(Cd.Step, Cd.State.step(kd, a), s, e) : O.Gets(kd, _, w, gs); g))))
    case False{}:
      h

# Atoms
# -----

# the atom has a value, and its symbol stands for it
def Atom.is(-kd: List<&2, Cd.Def>, -r: D.Rho(), -xs: Cd.Val, +a: Cd.Atom, +s: Dr.Sym) -> Data:
  Sigma<&2, &2, Cd.Val, v => R.P2({Cd.Atom.val(kd, xs, a) == Some{v} : Maybe<&2, Cd.Val>}, R.Is(D.Sym.den(kd, r, s), v))>

def loc.ok(e: List<&2, Dr.Sym>, i: Nat, +kd: List<&2, Cd.Def>, +r: D.Rho(), +xs: Cd.Val, he: R.Is(D.Syms.den(kd, r, e), xs), +s: Dr.Sym, h: {List.get(&2, Dr.Sym, e, i) == Some{s} : Maybe<&2, Dr.Sym>}) ->
  Atom.is(kd, r, xs, Cd.Atom.loc{i}, s):
  match e i:
    case Nil{} +i0:
      Ki.none.some(Dr.Sym, Atom.is(kd, r, xs, Cd.Atom.loc{i0}, s), s, h)
    case Con{+t, +rest} 0n:
      Sy.con.use(D.Sym.den(kd, r, t), D.Syms.den(kd, r, rest), z => Atom.is(kd, r, z, Cd.Atom.loc{0n}, s), xs, he,
        v => vs => d => _ => (%Ki.some.inj(Dr.Sym, t, s, h) : Atom.is(kd, r, Cd.Val.con{v, vs}, Cd.Atom.loc{0n}, _); (v, ({==}, d))))
    case Con{+t, +rest} 1n+(+p):
      Sy.con.use(D.Sym.den(kd, r, t), D.Syms.den(kd, r, rest), z => Atom.is(kd, r, z, Cd.Atom.loc{1n+p}, s), xs, he,
        v => vs => _ => d => loc.ok(rest, p, kd, r, vs, d, s, h))

def atom.ok(a: Cd.Atom, +e: List<&2, Dr.Sym>, +kd: List<&2, Cd.Def>, +r: D.Rho(), +xs: Cd.Val, he: R.Is(D.Syms.den(kd, r, e), xs), +s: Dr.Sym, h: {Dr.Arm.atom(e, a) == Some{s} : Maybe<&2, Dr.Sym>}) -> Atom.is(kd, r, xs, a, s):
  match a:
    case Cd.Atom.loc{+i}:
      loc.ok(e, i, kd, r, xs, he, s, h)
    case Cd.Atom.lab{+k}:
      (%Ki.some.inj(Dr.Sym, Dr.Sym.lab(k), s, h) : Atom.is(kd, r, xs, a, _); (Cd.Val.lab{k}, ({==}, {==})))
    case Cd.Atom.nil{}:
      (%Ki.some.inj(Dr.Sym, Dr.Sym.nil(), s, h) : Atom.is(kd, r, xs, a, _); (Cd.Val.nil{}, ({==}, {==})))
    case Cd.Atom.rfl{}:
      Ki.none.some(Dr.Sym, Atom.is(kd, r, xs, a, s), s, h)
    case Cd.Atom.opq{}:
      Ki.none.some(Dr.Sym, Atom.is(kd, r, xs, a, s), s, h)
    case Cd.Atom.glo{+k}:
      Ki.none.some(Dr.Sym, Atom.is(kd, r, xs, a, s), s, h)
    case Cd.Atom.bad{}:
      Ki.none.some(Dr.Sym, Atom.is(kd, r, xs, a, s), s, h)

def Atoms.is(+as: List<&2, Cd.Atom>, -kd: List<&2, Cd.Def>, -r: D.Rho(), -xs: Cd.Val, +ss: List<&2, Dr.Sym>) -> Data:
  Sigma<&2, &2, Cd.Val, vs => R.P2({Cd.Atom.vals(kd, xs, as) == Some{vs} : Maybe<&2, Cd.Val>}, R.Is(D.Syms.den(kd, r, ss), vs))>

def atoms.con(m: Maybe<&2, Dr.Sym>, n: Maybe<&2, List<&2, Dr.Sym>>, +a: Cd.Atom, +rest: List<&2, Cd.Atom>, -kd: List<&2, Cd.Def>, -r: D.Rho(), -xs: Cd.Val, -ss: List<&2, Dr.Sym>,
  h: {Maybe.bind(&2, Dr.Sym, List<&2, Dr.Sym>, m, s => Maybe.map(&2, List<&2, Dr.Sym>, List<&2, Dr.Sym>, zs => Con{s, zs}, n)) == Some{ss} : Maybe<&2, List<&2, Dr.Sym>>},
  f: @+s: Dr.Sym -> @q: {m == Some{s} : Maybe<&2, Dr.Sym>} -> Atom.is(kd, r, xs, a, s), g: @+zs: List<&2, Dr.Sym> -> @q: {n == Some{zs} : Maybe<&2, List<&2, Dr.Sym>>} -> Atoms.is(rest, kd, r, xs, zs)) ->
  Atoms.is(Con{a, rest}, kd, r, xs, ss):
  match m n:
    case Some{+s} Some{+zs}:
      (%Ki.some.inj(List<&2, Dr.Sym>, Con{s, zs}, ss, h) : Atoms.is(Con{a, rest}, kd, r, xs, _); {\{Tuple: +v => \{Tuple: p => q3 => \{Tuple: +vs => \{Tuple: p2 => q2 => (Cd.Val.con{v, vs}, (Sy.con.mk(Cd.Atom.val(kd, xs, a), Cd.Atom.vals(kd, xs, rest), v, vs, p, p2), Sy.con.mk(D.Sym.den(kd, r, s), D.Syms.den(kd, r, zs), v, vs, q3, q2))); \{}}; \{}}; \{}}; \{}} : @h2: Atom.is(kd, r, xs, a, s) -> @g2: Atoms.is(rest, kd, r, xs, zs) -> Atoms.is(Con{a, rest}, kd, r, xs, Con{s, zs})}(f(s, {==}), g(zs, {==})))
    case Some{_} None{}:
      Ki.none.some(List<&2, Dr.Sym>, Atoms.is(Con{a, rest}, kd, r, xs, ss), ss, h)
    case None{} _:
      Ki.none.some(List<&2, Dr.Sym>, Atoms.is(Con{a, rest}, kd, r, xs, ss), ss, h)

def atoms.ok(as: List<&2, Cd.Atom>, +e: List<&2, Dr.Sym>, +kd: List<&2, Cd.Def>, +r: D.Rho(), +xs: Cd.Val, +he: R.Is(D.Syms.den(kd, r, e), xs), +ss: List<&2, Dr.Sym>, h: {Dr.Arm.atoms(e, as) == Some{ss} : Maybe<&2, List<&2, Dr.Sym>>}) ->
  Atoms.is(as, kd, r, xs, ss):
  match as:
    case Nil{}:
      (%Ki.some.inj(List<&2, Dr.Sym>, as, ss, h) : Atoms.is(as, kd, r, xs, _); (Cd.Val.nil{}, ({==}, {==})))
    case Con{+a, +rest}:
      atoms.con(Dr.Arm.atom(e, a), Dr.Arm.atoms(e, rest), a, rest, kd, r, xs, ss, h, s => q => atom.ok(a, e, kd, r, xs, he, s, q), zs => q => atoms.ok(rest, e, kd, r, xs, he, zs, q))

# The ends
# --------

def with.eq(-m: Maybe<&2, Cd.Val>, +v: Cd.Val, -F: Cd.Val -> Cd.Step, e: {m == Some{v} : Maybe<&2, Cd.Val>}) -> {Cd.Step.with(m, F) == F(v) : Cd.Step}:
  %Equal.sym(Maybe<&2, Cd.Val>, m, Some{v}, e) : {Cd.Step.with(_, F) == F(v) : Cd.Step}
  {==}

# what the optimizer knows of the defs, when K goes this way
def Kn(b: Bool, +cx: Dr.Ctx, -E: D.Env) -> Type:
  match b:
    case True{}:
      @+k: List<&2, Word(8n)> -> R.Name.known(cx, E, k)
    case False{}:
      Unit

def jump.ok(i: Maybe<&2, Fc.Info>, +b: Bool, +k: List<&2, Word(8n)>, +E: D.Env, kn: R.Data.if(b, R.Info.part(i, D.Info.of(D.Env.book(E), k)), Unit), +r: D.Rho(), +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +y: Dr.Sym, h: {Dr.Arm.jump(Dr.Info.body(i)) == Some{y} : Maybe<&2, Dr.Sym>}) ->
  Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.jump{k}, xs, gs}}, y, gs):
  match i:
    case Some{Fc.Info{+ds, +w, Some{Fc.Body.val{+x}}, +a, +il}}:
      (%Ki.some.inj(Dr.Sym, Dr.Sym.imm{x}, y, h) : Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.jump{k}, xs, gs}}, _, gs);
        By.bool(b, b2 => @kn2: R.Data.if(b2, {D.Info.of(D.Env.book(E), k) == Some{Fc.Info{ds, w, Some{Fc.Body.val{x}}, a, il}} : Maybe<&2, Fc.Info>}, Unit) -> Ends(b2, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.jump{k}, xs, gs}}, Dr.Sym.imm{x}, gs), kn2 => {\{Tuple: +v => \{Tuple: \{Tuple: d => _ => g => (v, (d, gets.next(D.Env.defs(E), Cd.State{Cd.Code.jump{k}, xs, gs}, v, gs, g))); \{}}; \{}}; \{}} : @h2: Co.Const(D.Env.book(E), k, x, gs) -> Ends(True{}, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.jump{k}, xs, gs}}, Dr.Sym.imm{x}, gs)}(Co.const(D.Env.book(E), k, Fc.Info{ds, w, Some{Fc.Body.val{x}}, a, il}, kn2, x, {==}, gs)), kn2 => Unit{})(kn))
    case Some{Fc.Info{_, _, Some{Fc.Body{_, _}}, _, _}}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.jump{k}, xs, gs}}, y, gs), y, h)
    case Some{Fc.Info{_, _, Some{Fc.Body.rec{_, _}}, _, _}}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.jump{k}, xs, gs}}, y, gs), y, h)
    case Some{Fc.Info{_, _, None{}, _, _}}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.jump{k}, xs, gs}}, y, gs), y, h)
    case None{}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.jump{k}, xs, gs}}, y, gs), y, h)

# Steps
# -----

# what is known where the run is: the values xs of the environment, and that K goes this way
# only when the name i is the constant j
def Way(b: Bool, -r: D.Rho(), -i: Nat, +j: List<&2, Word(8n)>) -> Data:
  R.Data.if(b, R.Is(D.Rho.at(r, i), D.K.ctor(j, Cd.Val.nil{})), Unit)

# the code goes on as d with the environment e2
def Later(+b: Bool, +kd: List<&2, Cd.Def>, -r: D.Rho(), +gs: List<&2, Cd.Frame>, +y: Dr.Sym, -d: Cd.Code, -e2: List<&2, Dr.Sym>) -> Type:
  @+ys: Cd.Val -> @he: R.Is(D.Syms.den(kd, r, e2), ys) -> Ends(b, kd, r, Cd.Step.next{Cd.State{d, ys, gs}}, y, gs)

def atom.step(+b: Bool, +kd: List<&2, Cd.Def>, +r: D.Rho(), +a: Cd.State, -m: Maybe<&2, Cd.Val>, -F: Cd.Val -> Cd.Step, +v: Cd.Val, -s: Cd.Step, +y: Dr.Sym, +gs: List<&2, Cd.Frame>, e: {Cd.State.step(kd, a) == Cd.Step.with(m, F) : Cd.Step}, em: {m == Some{v} : Maybe<&2, Cd.Val>},
  ef: R.Data.if(b, {F(v) == s : Cd.Step}, Unit), h: Ends(b, kd, r, s, y, gs)) -> Ends(b, kd, r, Cd.Step.next{a}, y, gs):
  ends.step(b, kd, r, a, s, y, gs, By.bool(b, b2 => @g: R.Data.if(b2, {F(v) == s : Cd.Step}, Unit) -> R.Data.if(b2, {Cd.State.step(kd, a) == s : Cd.Step}, Unit), g => Equal.trans(Cd.Step, Cd.State.step(kd, a), F(v), s, Equal.trans(Cd.Step, Cd.State.step(kd, a), Cd.Step.with(m, F), F(v), e, with.eq(m, v, F, em)), g), g => Unit{})(ef), h)

# the way c goes on in the same place
def Same(+b: Bool, +kd: List<&2, Cd.Def>, -r: D.Rho(), -xs: Cd.Val, +gs: List<&2, Cd.Frame>, +y: Dr.Sym, -go: Cd.Code -> Maybe<&2, Dr.Sym>) -> Type:
  @+c: Cd.Code -> @q: {go(c) == Some{y} : Maybe<&2, Dr.Sym>} -> Ends(b, kd, r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs)

def more.ok(p: Dr.Sym, +b: Bool, +a: Cd.Atom, +c: Cd.Code, +m: Cd.Code, +kd: List<&2, Cd.Def>, +r: D.Rho(), +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +y: Dr.Sym, -go: Cd.Code -> Maybe<&2, Dr.Sym>, h: Atom.is(kd, r, xs, a, p),
  g: {Dr.Arm.more(p, c, m, go) == Some{y} : Maybe<&2, Dr.Sym>}, k: Same(b, kd, r, xs, gs, y, go)) -> Ends(b, kd, r, Cd.Step.next{Cd.State{Cd.Code.more{a, c, m}, xs, gs}}, y, gs):
  match p:
    case Dr.Sym.con{+s, +t}:
      (+v, (+e1, q)) = h
      Sy.con.use(D.Sym.den(kd, r, s), D.Sym.den(kd, r, t), z => @p: {Cd.Atom.val(kd, xs, a) == Some{z} : Maybe<&2, Cd.Val>} -> Ends(b, kd, r, Cd.Step.next{Cd.State{Cd.Code.more{a, c, m}, xs, gs}}, y, gs), v, q,
        u => w => _ => _ => p2 => atom.step(b, kd, r, Cd.State{Cd.Code.more{a, c, m}, xs, gs}, Cd.Atom.val(kd, xs, a), z => Cd.Step.more(z, c, m, xs, gs), Cd.Val.con{u, w}, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs, {==}, p2,
          if.of(b, {Cd.Step.more(Cd.Val.con{u, w}, c, m, xs, gs) == Cd.Step.next{Cd.State{c, xs, gs}} : Cd.Step}, {==}), k(c, g)))(e1)
    case Dr.Sym.imm{Fl.Val.nil{}}:
      (+v, (e1, q)) = h
      atom.step(b, kd, r, Cd.State{Cd.Code.more{a, c, m}, xs, gs}, Cd.Atom.val(kd, xs, a), z => Cd.Step.more(z, c, m, xs, gs), Cd.Val.nil{}, Cd.Step.next{Cd.State{m, xs, gs}}, y, gs, {==},
        Equal.trans(Maybe<&2, Cd.Val>, Cd.Atom.val(kd, xs, a), Some{v}, Some{Cd.Val.nil{}}, e1, Equal.sym(Maybe<&2, Cd.Val>, Some{Cd.Val.nil{}}, Some{v}, q)),
        if.of(b, {Cd.Step.more(Cd.Val.nil{}, c, m, xs, gs) == Cd.Step.next{Cd.State{m, xs, gs}} : Cd.Step}, {==}), k(m, g))
    case Dr.Sym.nam{_}:
      Ki.none.some(Dr.Sym, Ends(b, kd, r, Cd.Step.next{Cd.State{Cd.Code.more{a, c, m}, xs, gs}}, y, gs), y, g)
    case Dr.Sym.imm{Fl.Val.lab{_}}:
      Ki.none.some(Dr.Sym, Ends(b, kd, r, Cd.Step.next{Cd.State{Cd.Code.more{a, c, m}, xs, gs}}, y, gs), y, g)
    case Dr.Sym.imm{Fl.Val.rfl{}}:
      Ki.none.some(Dr.Sym, Ends(b, kd, r, Cd.Step.next{Cd.State{Cd.Code.more{a, c, m}, xs, gs}}, y, gs), y, g)
    case Dr.Sym.imm{Fl.Val.opq{}}:
      Ki.none.some(Dr.Sym, Ends(b, kd, r, Cd.Step.next{Cd.State{Cd.Code.more{a, c, m}, xs, gs}}, y, gs), y, g)
    case Dr.Sym.imm{Fl.Val.tup{_, _, _}}:
      Ki.none.some(Dr.Sym, Ends(b, kd, r, Cd.Step.next{Cd.State{Cd.Code.more{a, c, m}, xs, gs}}, y, gs), y, g)
    case Dr.Sym.imm{Fl.Val.ctor{_, _}}:
      Ki.none.some(Dr.Sym, Ends(b, kd, r, Cd.Step.next{Cd.State{Cd.Code.more{a, c, m}, xs, gs}}, y, gs), y, g)
    case Dr.Sym.imm{Fl.Val.nat{_}}:
      Ki.none.some(Dr.Sym, Ends(b, kd, r, Cd.Step.next{Cd.State{Cd.Code.more{a, c, m}, xs, gs}}, y, gs), y, g)
    case Dr.Sym.imm{Fl.Val.u32{_}}:
      Ki.none.some(Dr.Sym, Ends(b, kd, r, Cd.Step.next{Cd.State{Cd.Code.more{a, c, m}, xs, gs}}, y, gs), y, g)
    case Dr.Sym.imm{Fl.Val.word{_, _}}:
      Ki.none.some(Dr.Sym, Ends(b, kd, r, Cd.Step.next{Cd.State{Cd.Code.more{a, c, m}, xs, gs}}, y, gs), y, g)
    case Dr.Sym.imm{Fl.Val.odd{_}}:
      Ki.none.some(Dr.Sym, Ends(b, kd, r, Cd.Step.next{Cd.State{Cd.Code.more{a, c, m}, xs, gs}}, y, gs), y, g)
    case Dr.Sym.imm{Fl.Val.fun{_, _}}:
      Ki.none.some(Dr.Sym, Ends(b, kd, r, Cd.Step.next{Cd.State{Cd.Code.more{a, c, m}, xs, gs}}, y, gs), y, g)
    case Dr.Sym.imm{Fl.Val.exp{_, _}}:
      Ki.none.some(Dr.Sym, Ends(b, kd, r, Cd.Step.next{Cd.State{Cd.Code.more{a, c, m}, xs, gs}}, y, gs), y, g)
    case Dr.Sym.imm{Fl.Val.con{_, _}}:
      Ki.none.some(Dr.Sym, Ends(b, kd, r, Cd.Step.next{Cd.State{Cd.Code.more{a, c, m}, xs, gs}}, y, gs), y, g)

def pick.ok(same: Bool, +b: Bool, +c: Cd.Code, +m: Cd.Code, +kd: List<&2, Cd.Def>, +r: D.Rho(), +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +y: Dr.Sym, -go: Cd.Code -> Maybe<&2, Dr.Sym>,
  g: {Dr.Arm.pick(same, c, m, go) == Some{y} : Maybe<&2, Dr.Sym>}, k: Same(b, kd, r, xs, gs, y, go)) -> Ends(b, kd, r, Cd.Step.pick(same, c, m, xs, gs), y, gs):
  match same:
    case True{}:
      k(c, g)
    case False{}:
      k(m, g)

# The case of the name
# --------------------

def append.nil(e: List<&2, Dr.Sym>, +kd: List<&2, Cd.Def>, +r: D.Rho(), +xs: Cd.Val, he: R.Is(D.Syms.den(kd, r, e), xs)) -> {Cd.Val.append(xs, Cd.Val.nil{}) == xs : Cd.Val}:
  match e:
    case Nil{}:
      Sy.is.use(Cd.Val.nil{}, z => {Cd.Val.append(z, Cd.Val.nil{}) == z : Cd.Val}, xs, he, {==})
    case Con{+s, +rest}:
      Sy.con.use(D.Sym.den(kd, r, s), D.Syms.den(kd, r, rest), z => {Cd.Val.append(z, Cd.Val.nil{}) == z : Cd.Val}, xs, he,
        u => us => _ => d => Equal.cong(Cd.Val, Cd.Val, z => Cd.Val.con{u, z}, Cd.Val.append(us, Cd.Val.nil{}), us, append.nil(rest, kd, r, us, d)))

# The walk
# --------

def arm.ok(n: Nat, c: Cd.Code, +b: Bool, +cx: Dr.Ctx, +E: D.Env, kn: Kn(b, cx, E), +e: List<&2, Dr.Sym>, +i: Nat, +j: List<&2, Word(8n)>, +r: D.Rho(), +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +he: R.Is(D.Syms.den(D.Env.defs(E), r, e), xs),
  +w: Way(b, r, i, j), +y: Dr.Sym, h: {Dr.Arm.end(n, c, cx, e, i, j) == Some{y} : Maybe<&2, Dr.Sym>}) -> Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs):
  match n c:
    case 1n+_ Cd.Code.ret{+a}:
      {\{Tuple: +v2 => \{Tuple: +e3 => d3 => ends.of(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.ret{a}, xs, gs}}, y, gs, v2, d3, (0n, (Cd.State{Cd.Code.ret{a}, xs, gs}, ({==}, (with.eq(Cd.Atom.val(D.Env.defs(E), xs, a), v2, z => Cd.Step.ret(z, gs), e3), (%Equal.sym(Maybe<&2, Cd.Val>, Cd.Atom.val(D.Env.defs(E), xs, a), Some{v2}, e3) : O.Holds(Some{Nat.add(O.M(_), O.F(gs))}, v2, gs); (Nat.add(O.W(v2), O.F(gs)), ({==}, Ki.le.refl(Nat.add(O.W(v2), O.F(gs))))))))))); \{}}; \{}} : @h4: Atom.is(D.Env.defs(E), r, xs, a, y) -> Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.ret{a}, xs, gs}}, y, gs)}(atom.ok(a, e, D.Env.defs(E), r, xs, he, y, h))
    case 1n+_ Cd.Code.lit{+v}:
      By.maybe(Fl.Val, Fc.Lit.const(v, False{}), m => @h3: {Maybe.map(&2, Fl.Val, Dr.Sym, x => Dr.Sym.imm{x}, m) == Some{y} : Maybe<&2, Dr.Sym>} -> @d2: Li.Lit.is(m, False{}, D.Env.defs(E), v) -> Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.lit{v}, xs, gs}}, y, gs), h3 => d2 => Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.lit{v}, xs, gs}}, y, gs), y, h3), +x => h3 => d2 => (%Ki.some.inj(Dr.Sym, Dr.Sym.imm{x}, y, h3) : Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.lit{v}, xs, gs}}, _, gs); ends.of(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.lit{v}, xs, gs}}, Dr.Sym.imm{x}, gs, v, d2, {\{Tuple: +t2 => \{Tuple: \{Tuple: +j2 => g3 => \{Tuple: k2 => w2 => (j2, (t2, (g3, (k2, (R.Hands(v, gs), (w2, Ki.le.refl(R.Hands(v, gs)))))))); \{}}; \{}}; \{}}; \{}} : @h5: Ru.Ends(D.Env.defs(E), Cd.State{Cd.Code.lit{v}, xs, gs}, v, gs) -> O.Gets(D.Env.defs(E), Cd.Step.next{Cd.State{Cd.Code.lit{v}, xs, gs}}, v, gs)}(Ru.lit.run(v, D.Env.defs(E), xs, gs)))))(h)(Li.lit.const(v, False{}, D.Env.defs(E)))
    case 1n+_ Cd.Code.jump{+k}:
      jump.ok(Dr.Ctx.info(cx, k), b, k, E, By.bool(b, b2 => @kn2: Kn(b2, cx, E) -> R.Data.if(b2, R.Name.known(cx, E, k), Unit), kn2 => kn2(k), kn2 => Unit{})(kn), r, xs, gs, y, h)
    case 1n+(+p) Cd.Code.cut{+as, +d}:
      bind.use(List<&2, Dr.Sym>, Dr.Arm.atoms(e, as), e2 => Dr.Arm.end(p, d, cx, e2, i, j), y, h, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.cut{as, d}, xs, gs}}, y, gs),
        e2 => q => g => {\{Tuple: +vs => \{Tuple: p2 => q3 => atom.step(b, D.Env.defs(E), r, Cd.State{Cd.Code.cut{as, d}, xs, gs}, Cd.Atom.vals(D.Env.defs(E), xs, as), zs => Cd.Step.next{Cd.State{d, zs, gs}}, vs, Cd.Step.next{Cd.State{d, vs, gs}}, y, gs, {==}, p2, if.of(b, {Cd.Step.next{Cd.State{d, vs, gs}} == Cd.Step.next{Cd.State{d, vs, gs}} : Cd.Step}, {==}), arm.ok(p, d, b, cx, E, kn, e2, i, j, r, vs, gs, q3, w, y, g)); \{}}; \{}} : @h6: Atoms.is(as, D.Env.defs(E), r, xs, e2) -> Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.cut{as, d}, xs, gs}}, y, gs)}(atoms.ok(as, e, D.Env.defs(E), r, xs, he, e2, q)))
    case 1n+(+p) Cd.Code.con{+a1, +a2, +d}:
      bind.use(Dr.Sym, Dr.Arm.atom(e, a1), s => Maybe.bind(&2, Dr.Sym, Dr.Sym, Dr.Arm.atom(e, a2), t => Dr.Arm.end(p, d, cx, Dr.Syms.snoc(e, Dr.Sym.con{s, t}), i, j)), y, h, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.con{a1, a2, d}, xs, gs}}, y, gs),
        +s => q => h2 => bind.use(Dr.Sym, Dr.Arm.atom(e, a2), t => Dr.Arm.end(p, d, cx, Dr.Syms.snoc(e, Dr.Sym.con{s, t}), i, j), y, h2, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.con{a1, a2, d}, xs, gs}}, y, gs),
          +t => q2 => g => {\{Tuple: +u2 => \{Tuple: p3 => q4 => \{Tuple: +v3 => \{Tuple: p22 => q22 => (+n2 = {Cd.Step.next{Cd.State{d, Cd.Val.snoc(xs, Cd.Val.con{u2, v3}), gs}} : Cd.Step}; ends.step(b, D.Env.defs(E), r, Cd.State{Cd.Code.con{a1, a2, d}, xs, gs}, n2, y, gs, if.of(b, {Cd.State.step(D.Env.defs(E), Cd.State{Cd.Code.con{a1, a2, d}, xs, gs}) == n2 : Cd.Step}, (%Equal.sym(Maybe<&2, Cd.Val>, Cd.Atom.val(D.Env.defs(E), xs, a1), Some{u2}, p3) : {Cd.Step.with2(_, Cd.Atom.val(D.Env.defs(E), xs, a2), x0 => y0 => Cd.Step.next{Cd.State{d, Cd.Val.snoc(xs, Cd.Val.con{x0, y0}), gs}}) == n2 : Cd.Step}; (%Equal.sym(Maybe<&2, Cd.Val>, Cd.Atom.val(D.Env.defs(E), xs, a2), Some{v3}, p22) : {Cd.Step.with2(Some{u2}, _, x0 => y0 => Cd.Step.next{Cd.State{d, Cd.Val.snoc(xs, Cd.Val.con{x0, y0}), gs}}) == n2 : Cd.Step}; {==}))), arm.ok(p, d, b, cx, E, kn, Dr.Syms.snoc(e, Dr.Sym.con{s, t}), i, j, r, Cd.Val.snoc(xs, Cd.Val.con{u2, v3}), gs, Sy.syms.snoc(e, Dr.Sym.con{s, t}, D.Env.defs(E), r, xs, Cd.Val.con{u2, v3}, he, Sy.con.mk(D.Sym.den(D.Env.defs(E), r, s), D.Sym.den(D.Env.defs(E), r, t), u2, v3, q4, q22)), w, y, g))); \{}}; \{}}; \{}}; \{}} : @h7: Atom.is(D.Env.defs(E), r, xs, a1, s) -> @g4: Atom.is(D.Env.defs(E), r, xs, a2, t) -> Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.con{a1, a2, d}, xs, gs}}, y, gs)}(atom.ok(a1, e, D.Env.defs(E), r, xs, he, s, q), atom.ok(a2, e, D.Env.defs(E), r, xs, he, t, q2))))
    case 1n+(+p) Cd.Code.open{+a, +d}:
      bind.use(Dr.Sym, Dr.Arm.atom(e, a), s => Dr.Arm.open(s, u => t => Dr.Arm.end(p, d, cx, Dr.Syms.append(e, [u, t]), i, j)), y, h, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.open{a, d}, xs, gs}}, y, gs),
        s => q => g => {\{Dr.Sym.con: +s2 => +t3 => \{Tuple: +v4 => \{Tuple: +e1 => q5 => g5 => Sy.con.use(D.Sym.den(D.Env.defs(E), r, s2), D.Sym.den(D.Env.defs(E), r, t3), z2 => @p32: {Cd.Atom.val(D.Env.defs(E), xs, a) == Some{z2} : Maybe<&2, Cd.Val>} -> Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.open{a, d}, xs, gs}}, y, gs), v4, q5, u3 => w3 => q1 => q23 => p23 => atom.step(b, D.Env.defs(E), r, Cd.State{Cd.Code.open{a, d}, xs, gs}, Cd.Atom.val(D.Env.defs(E), xs, a), z2 => Cd.Step.open(z2, d, xs, gs), Cd.Val.con{u3, w3}, Cd.Step.next{Cd.State{d, Cd.Val.snoc(Cd.Val.snoc(xs, u3), w3), gs}}, y, gs, {==}, p23, if.of(b, {Cd.Step.open(Cd.Val.con{u3, w3}, d, xs, gs) == Cd.Step.next{Cd.State{d, Cd.Val.snoc(Cd.Val.snoc(xs, u3), w3), gs}} : Cd.Step}, {==}), arm.ok(p, d, b, cx, E, kn, Dr.Syms.append(e, [s2, t3]), i, j, r, Cd.Val.snoc(Cd.Val.snoc(xs, u3), w3), gs, Sy.syms.more2(e, s2, t3, D.Env.defs(E), r, xs, u3, w3, he, q1, q23), w, y, g5)))(e1); \{}}; \{}}; \{Dr.Sym.nam: _ => h8 => g5 => Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.open{a, d}, xs, gs}}, y, gs), y, g5); \{Dr.Sym.imm: _ => h8 => g5 => Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.open{a, d}, xs, gs}}, y, gs), y, g5); \{}}}} : @p4: Dr.Sym -> @h8: Atom.is(D.Env.defs(E), r, xs, a, p4) -> @g5: {Dr.Arm.open(p4, u => t => Dr.Arm.end(p, d, cx, Dr.Syms.append(e, [u, t]), i, j)) == Some{y} : Maybe<&2, Dr.Sym>} -> Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.open{a, d}, xs, gs}}, y, gs)}(s, atom.ok(a, e, D.Env.defs(E), r, xs, he, s, q), g))
    case 1n+(+p) Cd.Code.more{+a, +c1, +m1}:
      bind.use(Dr.Sym, Dr.Arm.atom(e, a), s => Dr.Arm.more(s, c1, m1, d => Dr.Arm.end(p, d, cx, e, i, j)), y, h, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs),
        s => q => g => more.ok(s, b, a, c1, m1, D.Env.defs(E), r, xs, gs, y, d => Dr.Arm.end(p, d, cx, e, i, j), atom.ok(a, e, D.Env.defs(E), r, xs, he, s, q), g,
          d => g2 => arm.ok(p, d, b, cx, E, kn, e, i, j, r, xs, gs, he, w, y, g2)))
    case 1n+(+p) Cd.Code.mat{+a, +k, +c1, +m1}:
      bind.use(Dr.Sym, Dr.Arm.atom(e, a), s => Dr.Arm.mat(s, k, c1, m1, d => Dr.Arm.end(p, d, cx, e, i, j)), y, h, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs),
        s => q => g => {\{Dr.Sym.imm: \{Fl.Val.lab: +j3 => \{Tuple: +v5 => \{Tuple: e12 => q6 => g6 => atom.step(b, D.Env.defs(E), r, Cd.State{Cd.Code.mat{a, k, c1, m1}, xs, gs}, Cd.Atom.val(D.Env.defs(E), xs, a), z3 => Cd.Step.mat(z3, k, c1, m1, xs, gs), Cd.Val.lab{j3}, Cd.Step.pick(Sd.Name.is_eq(j3, k), c1, m1, xs, gs), y, gs, {==}, Equal.trans(Maybe<&2, Cd.Val>, Cd.Atom.val(D.Env.defs(E), xs, a), Some{v5}, Some{Cd.Val.lab{j3}}, e12, Equal.sym(Maybe<&2, Cd.Val>, Some{Cd.Val.lab{j3}}, Some{v5}, q6)), if.of(b, {Cd.Step.mat(Cd.Val.lab{j3}, k, c1, m1, xs, gs) == Cd.Step.pick(Sd.Name.is_eq(j3, k), c1, m1, xs, gs) : Cd.Step}, {==}), pick.ok(Sd.Name.is_eq(j3, k), b, c1, m1, D.Env.defs(E), r, xs, gs, y, d => Dr.Arm.end(p, d, cx, e, i, j), g6, d => g2 => arm.ok(p, d, b, cx, E, kn, e, i, j, r, xs, gs, he, w, y, g2))); \{}}; \{}}; \{Fl.Val.rfl: h9 => g6 => Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.mat{a, k, c1, m1}, xs, gs}}, y, gs), y, g6); \{Fl.Val.opq: h9 => g6 => Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.mat{a, k, c1, m1}, xs, gs}}, y, gs), y, g6); \{Fl.Val.tup: _ => _ => _ => h9 => g6 => Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.mat{a, k, c1, m1}, xs, gs}}, y, gs), y, g6); \{Fl.Val.ctor: _ => _ => h9 => g6 => Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.mat{a, k, c1, m1}, xs, gs}}, y, gs), y, g6); \{Fl.Val.nat: _ => h9 => g6 => Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.mat{a, k, c1, m1}, xs, gs}}, y, gs), y, g6); \{Fl.Val.u32: _ => h9 => g6 => Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.mat{a, k, c1, m1}, xs, gs}}, y, gs), y, g6); \{Fl.Val.word: _ => _ => h9 => g6 => Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.mat{a, k, c1, m1}, xs, gs}}, y, gs), y, g6); \{Fl.Val.odd: _ => h9 => g6 => Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.mat{a, k, c1, m1}, xs, gs}}, y, gs), y, g6); \{Fl.Val.fun: _ => _ => h9 => g6 => Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.mat{a, k, c1, m1}, xs, gs}}, y, gs), y, g6); \{Fl.Val.exp: _ => _ => h9 => g6 => Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.mat{a, k, c1, m1}, xs, gs}}, y, gs), y, g6); \{Fl.Val.nil: h9 => g6 => Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.mat{a, k, c1, m1}, xs, gs}}, y, gs), y, g6); \{Fl.Val.con: _ => _ => h9 => g6 => Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.mat{a, k, c1, m1}, xs, gs}}, y, gs), y, g6); \{}}}}}}}}}}}}}}; \{Dr.Sym.con: _ => _ => h9 => g6 => Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.mat{a, k, c1, m1}, xs, gs}}, y, gs), y, g6); \{Dr.Sym.nam: _ => h9 => g6 => Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.mat{a, k, c1, m1}, xs, gs}}, y, gs), y, g6); \{}}}} : @p5: Dr.Sym -> @h9: Atom.is(D.Env.defs(E), r, xs, a, p5) -> @g6: {Dr.Arm.mat(p5, k, c1, m1, d => Dr.Arm.end(p, d, cx, e, i, j)) == Some{y} : Maybe<&2, Dr.Sym>} -> Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.mat{a, k, c1, m1}, xs, gs}}, y, gs)}(s, atom.ok(a, e, D.Env.defs(E), r, xs, he, s, q), g))
    case 1n+(+p) Cd.Code.case{+a, +k, 0n, +c1, +m1}:
      bind.use(Dr.Sym, Dr.Arm.atom(e, a), s => Dr.Arm.case(s, i, u => Dr.Arm.pick(Sd.Name.is_eq(j, k), c1, m1, d => Dr.Arm.end(p, d, cx, e, i, j))), y, h, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs),
        s => q => g => {\{Dr.Sym.nam: +l => h10 => g7 => {\{True: e22 => \{Tuple: +v6 => \{Tuple: e13 => q7 => g22 => atom.step(b, D.Env.defs(E), r, Cd.State{Cd.Code.case{a, k, 0n, c1, m1}, xs, gs}, Cd.Atom.val(D.Env.defs(E), xs, a), z4 => Cd.Step.case(z4, k, 0n, c1, m1, xs, gs), v6, Cd.Step.pick(Sd.Name.is_eq(j, k), c1, m1, xs, gs), y, gs, {==}, e13, By.bool(b, b22 => @w22: Way(b22, r, i, j) -> R.Data.if(b22, {Cd.Step.case(v6, k, 0n, c1, m1, xs, gs) == Cd.Step.pick(Sd.Name.is_eq(j, k), c1, m1, xs, gs) : Cd.Step}, Unit), w22 => (%Ki.some.inj(Cd.Val, D.K.ctor(j, Cd.Val.nil{}), v6, Equal.trans(Maybe<&2, Cd.Val>, Some{D.K.ctor(j, Cd.Val.nil{})}, D.Rho.at(r, i), Some{v6}, Equal.sym(Maybe<&2, Cd.Val>, D.Rho.at(r, i), Some{D.K.ctor(j, Cd.Val.nil{})}, w22), (%Nu.eq.nat(l, i, e22) : R.Is(D.Rho.at(r, _), v6); q7))) : {Cd.Step.case(_, k, 0n, c1, m1, xs, gs) == Cd.Step.pick(Sd.Name.is_eq(j, k), c1, m1, xs, gs) : Cd.Step}; By.bool(Sd.Name.is_eq(j, k), same => {Cd.Step.case.if(same, Some{Cd.Val.nil{}}, c1, m1, xs, gs) == Cd.Step.pick(same, c1, m1, xs, gs) : Cd.Step}, Equal.cong(Cd.Val, Cd.Step, z22 => Cd.Step.next{Cd.State{c1, z22, gs}}, Cd.Val.append(xs, Cd.Val.nil{}), xs, append.nil(e, D.Env.defs(E), r, xs, he)), {==})), w22 => Unit{})(w), pick.ok(Sd.Name.is_eq(j, k), b, c1, m1, D.Env.defs(E), r, xs, gs, y, d => Dr.Arm.end(p, d, cx, e, i, j), g22, d => g2 => arm.ok(p, d, b, cx, E, kn, e, i, j, r, xs, gs, he, w, y, g2))); \{}}; \{}}; \{False: e22 => h22 => g22 => Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.case{a, k, 0n, c1, m1}, xs, gs}}, y, gs), y, g22); \{}}} : @ok2: Bool -> @e22: {Nat.is_eq(l, i) == ok2 : Bool} -> @h22: Atom.is(D.Env.defs(E), r, xs, a, Dr.Sym.nam{l}) -> @g22: {Dr.Arm.if(ok2, u22 => Dr.Arm.pick(Sd.Name.is_eq(j, k), c1, m1, d => Dr.Arm.end(p, d, cx, e, i, j))) == Some{y} : Maybe<&2, Dr.Sym>} -> Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.case{a, k, 0n, c1, m1}, xs, gs}}, y, gs)}(Nat.is_eq(l, i), {==}, h10, g7); \{Dr.Sym.con: _ => _ => h10 => g7 => Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.case{a, k, 0n, c1, m1}, xs, gs}}, y, gs), y, g7); \{Dr.Sym.imm: _ => h10 => g7 => Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.case{a, k, 0n, c1, m1}, xs, gs}}, y, gs), y, g7); \{}}}} : @p6: Dr.Sym -> @h10: Atom.is(D.Env.defs(E), r, xs, a, p6) -> @g7: {Dr.Arm.case(p6, i, u4 => Dr.Arm.pick(Sd.Name.is_eq(j, k), c1, m1, d => Dr.Arm.end(p, d, cx, e, i, j))) == Some{y} : Maybe<&2, Dr.Sym>} -> Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.case{a, k, 0n, c1, m1}, xs, gs}}, y, gs)}(s, atom.ok(a, e, D.Env.defs(E), r, xs, he, s, q), g))
    case 0n Cd.Code.ret{+f0}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs), y, h)
    case 0n Cd.Code.lit{+f0}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs), y, h)
    case 0n Cd.Code.eval{+f0}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs), y, h)
    case 1n+_ Cd.Code.eval{+f0}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs), y, h)
    case 0n Cd.Code.app{+f0, +f1, +f2}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs), y, h)
    case 1n+_ Cd.Code.app{+f0, +f1, +f2}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs), y, h)
    case 0n Cd.Code.apply{+f0, +f1, +f2}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs), y, h)
    case 1n+_ Cd.Code.apply{+f0, +f1, +f2}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs), y, h)
    case 0n Cd.Code.call{+f0, +f1}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs), y, h)
    case 1n+_ Cd.Code.call{+f0, +f1}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs), y, h)
    case 0n Cd.Code.jump{+f0}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs), y, h)
    case 0n Cd.Code.push{+f0, +f1, +f2}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs), y, h)
    case 1n+_ Cd.Code.push{+f0, +f1, +f2}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs), y, h)
    case 0n Cd.Code.tup{+f0, +f1, +f2, +f3}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs), y, h)
    case 1n+_ Cd.Code.tup{+f0, +f1, +f2, +f3}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs), y, h)
    case 0n Cd.Code.con{+f0, +f1, +f2}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs), y, h)
    case 0n Cd.Code.clo{+f0, +f1, +f2, +f3}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs), y, h)
    case 1n+_ Cd.Code.clo{+f0, +f1, +f2, +f3}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs), y, h)
    case 0n Cd.Code.exp{+f0, +f1, +f2}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs), y, h)
    case 1n+_ Cd.Code.exp{+f0, +f1, +f2}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs), y, h)
    case 0n Cd.Code.pap{+f0, +f1, +f2, +f3}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs), y, h)
    case 1n+_ Cd.Code.pap{+f0, +f1, +f2, +f3}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs), y, h)
    case 0n Cd.Code.open{+f0, +f1}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs), y, h)
    case 0n Cd.Code.split{+f0, +f1, +f2}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs), y, h)
    case 1n+_ Cd.Code.split{+f0, +f1, +f2}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs), y, h)
    case 0n Cd.Code.unpair{+f0, +f1}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs), y, h)
    case 1n+_ Cd.Code.unpair{+f0, +f1}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs), y, h)
    case 0n Cd.Code.data{+f0, +f1}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs), y, h)
    case 1n+_ Cd.Code.data{+f0, +f1}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs), y, h)
    case 0n Cd.Code.mat{+f0, +f1, +f2, +f3}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs), y, h)
    case 0n Cd.Code.case{+f0, +f1, +f2, +f3, +f4}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs), y, h)
    case 1n+_ Cd.Code.case{+f0, +f1, 1n+(+f2), +f3, +f4}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{Cd.Code.case{f0, f1, 1n+f2, f3, f4}, xs, gs}}, y, gs), y, h)
    case 0n Cd.Code.rfl{+f0, +f1}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs), y, h)
    case 1n+_ Cd.Code.rfl{+f0, +f1}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs), y, h)
    case 0n Cd.Code.min{+f0, +f1}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs), y, h)
    case 1n+_ Cd.Code.min{+f0, +f1}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs), y, h)
    case 0n Cd.Code.cut{+f0, +f1}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs), y, h)
    case 0n Cd.Code.more{+f0, +f1, +f2}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs), y, h)
    case 0n Cd.Code.stuck{}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs), y, h)
    case 1n+_ Cd.Code.stuck{}:
      Ki.none.some(Dr.Sym, Ends(b, D.Env.defs(E), r, Cd.Step.next{Cd.State{c, xs, gs}}, y, gs), y, h)
