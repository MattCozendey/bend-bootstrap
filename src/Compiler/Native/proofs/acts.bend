# An instruction inside a block does one thing in all alike environments
# ======================================================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../../Code/impl.bend as Cd
import ../../Flow/impl.bend as Fl
import ../../Flow/proofs/vals.bend as Vs
import ../../Flow/proofs/view.bend as V
import ../impl.bend as Nt
import ../calls.bend as Nc
import ./alike.bend as A
import ./terms.bend as Te

def Fs() -> Data:
  List<&2, Fl.Frame>

# what an instruction does that stays in its block and leaves the frames alone
type Act is Data:
  Act.stay{c: Fl.Code}
  # it binds the values vs
  Act.bind{c: Fl.Code, vs: Fl.Val}
  Act.stuck{}
  Act.wrong{}

def Act.step(o: Act, e: Fl.Val, fs: Fs()) -> Fl.Step:
  match o:
    case Act.stay{c}:
      Fl.Step.next{Fl.State{c, e, fs}}
    case Act.bind{c, vs}:
      Fl.Step.next{Fl.State{c, Fl.Val.append(e, vs), fs}}
    case Act.stuck{}:
      Fl.Step.stuck{}
    case Act.wrong{}:
      Fl.Step.wrong{}

# the code that comes next, and how many values it has more, have the property p
def Act.ok(o: Act, p: Fl.Code -> Nat -> Data) -> Data:
  match o:
    case Act.stay{c}:
      p(c, 0n)
    case Act.bind{c, vs}:
      p(c, Fl.Val.length(vs))
    case _:
      Unit

# k is one act for all environments and frames
def Acts(-k: Fl.Val -> Fs() -> Fl.Step, -p: Fl.Code -> Nat -> Data) -> Type:
  Sigma<Act, o => (Act.ok(o, p) & (@+e: Fl.Val -> @+fs: Fs() -> {k(e, fs) == Act.step(o, e, fs) : Fl.Step}))>

def stay(-p: Fl.Code -> Nat -> Data, +c: Fl.Code, q: p(c, 0n)) -> Acts(e => fs => Fl.Step.next{Fl.State{c, e, fs}}, p):
  (Act.stay{c}, (q, +e => +fs => {==}))

def stuck(-p: Fl.Code -> Nat -> Data) -> Acts(e => fs => Fl.Step.stuck{}, p):
  (Act.stuck{}, (Unit{}, +e => +fs => {==}))

def wrong(-p: Fl.Code -> Nat -> Data) -> Acts(e => fs => Fl.Step.wrong{}, p):
  (Act.wrong{}, (Unit{}, +e => +fs => {==}))

def Two(+a: Fl.Val, +b: Fl.Val) -> Fl.Val:
  Fl.Val.con{a, A.One(b)}

def one.snoc(+e: Fl.Val, +a: Fl.Val) -> {Fl.Val.snoc(e, a) == Fl.Val.append(e, A.One(a)) : Fl.Val}:
  Equal.sym(Fl.Val, Fl.Val.append(e, A.One(a)), Fl.Val.snoc(e, a), Vs.append.one(e, a))

def two.snoc(+e: Fl.Val, +a: Fl.Val, +b: Fl.Val) -> {Fl.Val.snoc(Fl.Val.snoc(e, a), b) == Fl.Val.append(e, Two(a, b)) : Fl.Val}:
  Equal.trans(Fl.Val, Fl.Val.snoc(Fl.Val.snoc(e, a), b), Fl.Val.append(Fl.Val.snoc(e, a), A.One(b)), Fl.Val.append(e, Two(a, b)), one.snoc(Fl.Val.snoc(e, a), b), Vs.append.snoc(e, a, A.One(b)))

def three.snoc(+e: Fl.Val, +a: Fl.Val, +b: Fl.Val, +c: Fl.Val) -> {Fl.Val.snoc(Fl.Val.snoc(Fl.Val.snoc(e, a), b), c) == Fl.Val.append(e, Fl.Val.con{a, Two(b, c)}) : Fl.Val}:
  Equal.trans(Fl.Val, Fl.Val.snoc(Fl.Val.snoc(Fl.Val.snoc(e, a), b), c), Fl.Val.append(Fl.Val.snoc(e, a), Two(b, c)), Fl.Val.append(e, Fl.Val.con{a, Two(b, c)}),
    two.snoc(Fl.Val.snoc(e, a), b, c), Vs.append.snoc(e, a, Two(b, c)))

def bind.one(-p: Fl.Code -> Nat -> Data, +c: Fl.Code, +a: Fl.Val, q: p(c, 1n)) -> Acts(e => fs => Fl.Step.next{Fl.State{c, Fl.Val.snoc(e, a), fs}}, p):
  (Act.bind{c, A.One(a)}, (q, +e => +fs => Equal.cong(Fl.Val, Fl.Step, z => Fl.Step.next{Fl.State{c, z, fs}}, Fl.Val.snoc(e, a), Fl.Val.append(e, A.One(a)), one.snoc(e, a))))

def bind.two(-p: Fl.Code -> Nat -> Data, +c: Fl.Code, +a: Fl.Val, +b: Fl.Val, q: p(c, 2n)) -> Acts(e => fs => Fl.Step.next{Fl.State{c, Fl.Val.snoc(Fl.Val.snoc(e, a), b), fs}}, p):
  (Act.bind{c, Two(a, b)}, (q, +e => +fs => Equal.cong(Fl.Val, Fl.Step, z => Fl.Step.next{Fl.State{c, z, fs}}, Fl.Val.snoc(Fl.Val.snoc(e, a), b), Fl.Val.append(e, Two(a, b)), two.snoc(e, a, b))))

def bind.three(-p: Fl.Code -> Nat -> Data, +c: Fl.Code, +a: Fl.Val, +b: Fl.Val, +d: Fl.Val, q: p(c, 3n)) -> Acts(e => fs => Fl.Step.next{Fl.State{c, Fl.Val.snoc(Fl.Val.snoc(Fl.Val.snoc(e, a), b), d), fs}}, p):
  (Act.bind{c, Fl.Val.con{a, Two(b, d)}}, (q, +e => +fs => Equal.cong(Fl.Val, Fl.Step, z => Fl.Step.next{Fl.State{c, z, fs}}, Fl.Val.snoc(Fl.Val.snoc(Fl.Val.snoc(e, a), b), d),
    Fl.Val.append(e, Fl.Val.con{a, Two(b, d)}), three.snoc(e, a, b, d))))

# The steps
# ---------

def if.acts(b: Bool, -p: Fl.Code -> Nat -> Data, -k: Fl.Val -> Fl.Val, -c: Fl.Code, h: Acts(e => fs => Fl.Step.next{Fl.State{c, k(e), fs}}, p)) ->
  Acts(e => fs => Fl.Step.if(b, Fl.State{c, k(e), fs}), p):
  match b:
    case True{}:
      h
    case False{}:
      stuck(p)

def pick.acts(b: Bool, -p: Fl.Code -> Nat -> Data, +h: Fl.Code, +m: Fl.Code, qh: p(h, 0n), qm: p(m, 0n)) -> Acts(e => fs => Fl.Step.pick(b, h, m, e, fs), p):
  match b:
    case True{}:
      stay(p, h, qh)
    case False{}:
      stay(p, m, qm)

def open.acts(v: Fl.Val, -p: Fl.Code -> Nat -> Data, +c: Fl.Code, +q: p(c, 2n)) -> Acts(e => fs => Fl.Step.open(v, c, e, fs), p):
  V.val.at.f(12n, Fl.Val -> Fs() -> Fl.Step, v, u => e => fs => Fl.Step.open(u, c, e, fs), _ => e => fs => Fl.Step.wrong{}, _ => r => Acts(r, p), _ => wrong(p), {==},
    a => b => bind.two(p, c, a, b, q))

def split.acts(t: Maybe<&2, Fl.Two>, -p: Fl.Code -> Nat -> Data, +d: Bool, +c: Fl.Code, +q: p(c, 2n)) -> Acts(e => fs => Fl.Step.split(d, t, c, e, fs), p):
  match t:
    case Some{Fl.Two{+r, +a, +b}}:
      if.acts(Nt.Bool.is_eq(d, Cd.Quan.is_dead(r)), p, e => Fl.Val.snoc(Fl.Val.snoc(e, a), b), c, bind.two(p, c, a, b, q))
    case None{}:
      stuck(p)

def unpair.acts(t: Maybe<&2, Fl.Two>, -p: Fl.Code -> Nat -> Data, +c: Fl.Code, +q: p(c, 3n)) -> Acts(e => fs => Fl.Step.unpair(t, c, e, fs), p):
  match t:
    case Some{Fl.Two{+r, +a, +b}}:
      bind.three(p, c, Fl.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(r))}, a, b, q)
    case None{}:
      stuck(p)

def rfl.acts(v: Fl.Val, -p: Fl.Code -> Nat -> Data, +c: Fl.Code, +q: p(c, 0n)) -> Acts(e => fs => Fl.Step.rfl(v, Fl.State{c, e, fs}), p):
  V.val.at.f(1n, Fl.Val -> Fs() -> Fl.Step, v, u => e => fs => Fl.Step.rfl(u, Fl.State{c, e, fs}), _ => e => fs => Fl.Step.stuck{}, _ => r => Acts(r, p), _ => stuck(p), {==}, stay(p, c, q))

def mat.acts(v: Fl.Val, -p: Fl.Code -> Nat -> Data, +k: List<&2, Word(8n)>, +h: Fl.Code, +m: Fl.Code, +qh: p(h, 0n), +qm: p(m, 0n)) -> Acts(e => fs => Fl.Step.mat(v, k, h, m, e, fs), p):
  V.val.at.f(0n, Fl.Val -> Fs() -> Fl.Step, v, u => e => fs => Fl.Step.mat(u, k, h, m, e, fs), _ => e => fs => Fl.Step.stuck{}, _ => r => Acts(r, p), _ => stuck(p), {==},
    j => pick.acts(Sd.Name.is_eq(j, k), p, h, m, qh, qm))

def bind.acts(v: Maybe<&2, Fl.Val>, -p: Fl.Code -> Nat -> Data, +c: Fl.Code, q: p(c, 1n)) -> Acts(e => fs => Fl.Step.bind(v, c, e, fs), p):
  match v:
    case Some{+x}:
      bind.one(p, c, x, q)
    case None{}:
      stuck(p)

def more.acts(v: Fl.Val, -p: Fl.Code -> Nat -> Data, +h: Fl.Code, +m: Fl.Code, +qh: p(h, 0n), +qm: p(m, 0n)) -> Acts(e => fs => Fl.Step.more(v, h, m, e, fs), p):
  V.val.at.f2(11n, 12n, Fl.Val -> Fs() -> Fl.Step, v, u => e => fs => Fl.Step.more(u, h, m, e, fs), _ => e => fs => Fl.Step.wrong{}, _ => r => Acts(r, p), _ => wrong(p), {==},
    stay(p, m, qm), _ => _ => stay(p, h, qh))

def hit.acts(b: Bool, -p: Fl.Code -> Nat -> Data, +n: Nat, +vs: Fl.Val, +h: Fl.Code, +o: Fl.Code, e0: {Nat.is_eq(n, Fl.Val.length(vs)) == b : Bool}, qh: p(h, n), qo: p(o, 0n)) -> Acts(e => fs => Fl.Step.arm.hit(b, vs, h, o, e, fs), p):
  match b:
    case True{}:
      (Act.bind{h, vs}, ((%K.eq.nat(n, Fl.Val.length(vs), e0) : p(h, _); qh), +e => +fs => {==}))
    case False{}:
      stay(p, o, qo)

def arm.if.acts(b: Bool, -p: Fl.Code -> Nat -> Data, +n: Nat, +vs: Fl.Val, +h: Fl.Code, +o: Fl.Code, +m: Fl.Code, qh: p(h, n), qo: p(o, 0n), qm: p(m, 0n)) -> Acts(e => fs => Fl.Step.arm.if(b, n, vs, h, o, m, e, fs), p):
  match b:
    case True{}:
      hit.acts(Nat.is_eq(n, Fl.Val.length(vs)), p, n, vs, h, o, {==}, qh, qo)
    case False{}:
      stay(p, m, qm)

def arm.of.acts(v: Maybe<&2, Fl.View>, -p: Fl.Code -> Nat -> Data, +k: List<&2, Word(8n)>, +n: Nat, +h: Fl.Code, +o: Fl.Code, +m: Fl.Code, qh: p(h, n), qo: p(o, 0n), qm: p(m, 0n)) ->
  Acts(e => fs => Fl.Step.arm.of(v, k, n, h, o, m, e, fs), p):
  match v:
    case Some{Fl.View{+j, +vs}}:
      arm.if.acts(Sd.Name.is_eq(j, k), p, n, vs, h, o, m, qh, qo, qm)
    case None{}:
      wrong(p)

def arm.acts(v: Fl.Val, -p: Fl.Code -> Nat -> Data, +k: List<&2, Word(8n)>, +n: Nat, +h: Fl.Code, +o: Fl.Code, +m: Fl.Code, +qh: p(h, n), +qo: p(o, 0n), +qm: p(m, 0n)) ->
  Acts(e => fs => Fl.Step.arm(v, k, n, h, o, m, e, fs), p):
  V.val.at.f(8n, Fl.Val -> Fs() -> Fl.Step, v, u => e => fs => Fl.Step.arm(u, k, n, h, o, m, e, fs), u => e => fs => Fl.Step.arm.of(Fl.Val.view(u), k, n, h, o, m, e, fs), _ => r => Acts(r, p),
    u => arm.of.acts(Fl.Val.view(u), p, k, n, h, o, m, qh, qo, qm), {==}, j => pick.acts(Sd.Name.is_eq(j, k), p, o, m, qo, qm))

def test.acts(b: Maybe<&2, Bool>, -p: Fl.Code -> Nat -> Data, +h: Fl.Code, +m: Fl.Code, qh: p(h, 0n), qm: p(m, 0n)) -> Acts(e => fs => Fl.Step.test(b, h, m, e, fs), p):
  match b:
    case Some{c}:
      pick.acts(c, p, h, m, qh, qm)
    case None{}:
      wrong(p)

def found.acts(v: Maybe<&2, Fl.Val>, -p: Fl.Code -> Nat -> Data, +h: Fl.Code, +m: Fl.Code, qh: p(h, 1n), qm: p(m, 0n)) -> Acts(e => fs => Fl.Step.found(v, h, m, e, fs), p):
  match v:
    case Some{+x}:
      bind.one(p, h, x, qh)
    case None{}:
      stay(p, m, qm)

def array.acts(v: Maybe<&2, Maybe<&2, Fl.Val>>, -p: Fl.Code -> Nat -> Data, +h: Fl.Code, +m: Fl.Code, qh: p(h, 1n), qm: p(m, 0n)) -> Acts(e => fs => Fl.Step.array(v, h, m, e, fs), p):
  match v:
    case Some{x}:
      found.acts(x, p, h, m, qh, qm)
    case None{}:
      wrong(p)

# Values that are there
# ---------------------

def Gate(b: Bool, s: Fl.Step) -> Fl.Step:
  match b:
    case True{}:
      s
    case False{}:
      Fl.Step.wrong{}

def gate.if(b: Bool, -bs: List<&2, Fl.Block>, -s: Fl.State) -> {Fl.State.step.if(b, bs, s) == Gate(b, Fl.State.step.of(bs, s)) : Fl.Step}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def step.gate(-bs: List<&2, Fl.Block>, +s: Fl.State) -> {Fl.State.step(bs, s) == Gate(Fl.State.is_fine(s), Fl.State.step.of(bs, s)) : Fl.Step}:
  gate.if(Fl.State.is_fine(s), bs, s)

def gate.acts(b: Bool, -p: Fl.Code -> Nat -> Data, -k: Fl.Val -> Fs() -> Fl.Step, h: Acts(k, p)) -> Acts(e => fs => Gate(b, k(e, fs)), p):
  match b:
    case True{}:
      h
    case False{}:
      wrong(p)

def with.acts(m: A.MV(), -p: Fl.Code -> Nat -> Data, -k: Fl.Val -> Fl.Val -> Fs() -> Fl.Step, h: @+v: Fl.Val -> Acts(e => fs => k(v, e, fs), p)) ->
  Acts(e => fs => Fl.Step.with(m, v => k(v, e, fs)), p):
  match m:
    case Some{+v}:
      h(v)
    case None{}:
      wrong(p)

def with2.acts(m: A.MV(), n: A.MV(), -p: Fl.Code -> Nat -> Data, -k: Fl.Val -> Fl.Val -> Fl.Val -> Fs() -> Fl.Step, h: @+v: Fl.Val -> @+w: Fl.Val -> Acts(e => fs => k(v, w, e, fs), p)) ->
  Acts(e => fs => Fl.Step.with2(m, n, v => w => k(v, w, e, fs)), p):
  match m n:
    case Some{+v} Some{+w}:
      h(v, w)
    case Some{_} None{}:
      wrong(p)
    case None{} Some{_}:
      wrong(p)
    case None{} None{}:
      wrong(p)

# c is one act for all environments that are like e0
def Instr(+bs: List<&2, Fl.Block>, +c: Fl.Code, +hs: Nc.Holes(), +e0: Fl.Val, -p: Fl.Code -> Nat -> Data) -> Type:
  Sigma<Act, o => (Act.ok(o, p) & (@+e: Fl.Val -> A.Same(hs, e0, e) -> @+fs: Fs() -> {Fl.State.step(bs, Fl.State{c, e, fs}) == Act.step(o, e, fs) : Fl.Step}))>

def lift(-bs: List<&2, Fl.Block>, -c: Fl.Code, -hs: Nc.Holes(), -e0: Fl.Val, -p: Fl.Code -> Nat -> Data, -k: Fl.Val -> Fs() -> Fl.Step, h: Acts(k, p),
  g: @+e: Fl.Val -> A.Same(hs, e0, e) -> @+fs: Fs() -> {Fl.State.step(bs, Fl.State{c, e, fs}) == k(e, fs) : Fl.Step}) -> Instr(bs, c, hs, e0, p):
  (o, (q, f)) = h
  (o, (q, +e => s => +fs => Equal.trans(Fl.Step, Fl.State.step(bs, Fl.State{c, e, fs}), k(e, fs), Act.step(o, e, fs), g(e, s, fs), f(e, fs))))

# the value of an atom that is there, for e in place of e0
def atom.back(+hs: Nc.Holes(), +e0: Fl.Val, +e: Fl.Val, +a: Fl.Atom, s: A.Same(hs, e0, e), t: A.T(Nc.Atom.is_there(a, hs))) -> {Fl.Atom.val(e, a) == Fl.Atom.val(e0, a) : A.MV()}:
  Equal.sym(A.MV(), Fl.Atom.val(e0, a), Fl.Atom.val(e, a), Te.atom.same(hs, e0, e, a, s, t))

# an instruction that looks at one value
def lift1(-bs: List<&2, Fl.Block>, -c: Fl.Code, +hs: Nc.Holes(), +e0: Fl.Val, -p: Fl.Code -> Nat -> Data, +a: Fl.Atom, fine: A.MV() -> Bool, -k: Fl.Val -> Fl.Val -> Fs() -> Fl.Step,
  +t: A.T(Nc.Atom.is_there(a, hs)), h: @+v: Fl.Val -> Acts(e => fs => k(v, e, fs), p),
  g: @+e: Fl.Val -> @+fs: Fs() -> {Fl.State.step(bs, Fl.State{c, e, fs}) == Gate(fine(Fl.Atom.val(e, a)), Fl.Step.with(Fl.Atom.val(e, a), v => k(v, e, fs))) : Fl.Step}) ->
  Instr(bs, c, hs, e0, p):
  lift(bs, c, hs, e0, p, e => fs => Gate(fine(Fl.Atom.val(e0, a)), Fl.Step.with(Fl.Atom.val(e0, a), v => k(v, e, fs))),
    gate.acts(fine(Fl.Atom.val(e0, a)), p, e => fs => Fl.Step.with(Fl.Atom.val(e0, a), v => k(v, e, fs)), with.acts(Fl.Atom.val(e0, a), p, k, h)),
    +e => s => +fs => (%atom.back(hs, e0, e, a, s, t) : {Fl.State.step(bs, Fl.State{c, e, fs}) == Gate(fine(_), Fl.Step.with(_, v => k(v, e, fs))) : Fl.Step}; g(e, fs)))

def Yes(m: A.MV()) -> Bool:
  True{}

def op.step(+bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +e0: Fl.Val, +e: Fl.Val, +o: Fl.Op, +c: Fl.Code, +fs: Fs(), h: Te.Op.Same(o, e0, e)) ->
  {Fl.State.step(bs, Fl.State{Fl.Code.op{o, c}, e, fs}) == Gate(Fl.Op.is_fine(o, e0), Fl.Step.with(Fl.Op.run(o, e0), v => Fl.Step.next{Fl.State{c, Fl.Val.snoc(e, v), fs}})) : Fl.Step}:
  (r, f) = h
  %Equal.sym(A.MV(), Fl.Op.run(o, e0), Fl.Op.run(o, e), r) :
    {Fl.State.step(bs, Fl.State{Fl.Code.op{o, c}, e, fs}) == Gate(Fl.Op.is_fine(o, e0), Fl.Step.with(_, v => Fl.Step.next{Fl.State{c, Fl.Val.snoc(e, v), fs}})) : Fl.Step}
  %Equal.sym(Bool, Fl.Op.is_fine(o, e0), Fl.Op.is_fine(o, e), f) :
    {Fl.State.step(bs, Fl.State{Fl.Code.op{o, c}, e, fs}) == Gate(_, Fl.Step.with(Fl.Op.run(o, e), v => Fl.Step.next{Fl.State{c, Fl.Val.snoc(e, v), fs}})) : Fl.Step}
  step.gate(bs, Fl.State{Fl.Code.op{o, c}, e, fs})

def op.instr(+bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +e0: Fl.Val, -p: Fl.Code -> Nat -> Data, +o: Fl.Op, +c: Fl.Code, +t: A.T(Nc.Op.is_there(o, hs)), +q: p(c, 1n)) -> Instr(bs, Fl.Code.op{o, c}, hs, e0, p):
  lift(bs, Fl.Code.op{o, c}, hs, e0, p, e => fs => Gate(Fl.Op.is_fine(o, e0), Fl.Step.with(Fl.Op.run(o, e0), v => Fl.Step.next{Fl.State{c, Fl.Val.snoc(e, v), fs}})),
    gate.acts(Fl.Op.is_fine(o, e0), p, e => fs => Fl.Step.with(Fl.Op.run(o, e0), v => Fl.Step.next{Fl.State{c, Fl.Val.snoc(e, v), fs}}),
      with.acts(Fl.Op.run(o, e0), p, v => e => fs => Fl.Step.next{Fl.State{c, Fl.Val.snoc(e, v), fs}}, +v => bind.one(p, c, v, q))),
    +e => s => +fs => op.step(bs, hs, e0, e, o, c, fs, Te.op.same(hs, e0, e, o, s, t)))

def test.step(+bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +e0: Fl.Val, +e: Fl.Val, +r: Nt.Rel, +a: Fl.Atom, +b: Fl.Atom, +h: Fl.Code, +m: Fl.Code, +fs: Fs(), +s: A.Same(hs, e0, e),
  ta: A.T(Nc.Atom.is_there(a, hs)), tb: A.T(Nc.Atom.is_there(b, hs))) ->
  {Fl.State.step(bs, Fl.State{Fl.Code.test{r, a, b, h, m}, e, fs}) ==
    Gate(Te.Second(Nt.Rel.is_two(r), Fl.Atom.val(e0, b)), Fl.Step.with2(Fl.Atom.val(e0, a), Fl.Atom.val(e0, b), x => y => Fl.Step.test(Fl.Rel.run(r, x, y), h, m, e, fs))) : Fl.Step}:
  %atom.back(hs, e0, e, a, s, ta) : {Fl.State.step(bs, Fl.State{Fl.Code.test{r, a, b, h, m}, e, fs}) ==
    Gate(Te.Second(Nt.Rel.is_two(r), Fl.Atom.val(e0, b)), Fl.Step.with2(_, Fl.Atom.val(e0, b), x => y => Fl.Step.test(Fl.Rel.run(r, x, y), h, m, e, fs))) : Fl.Step}
  %atom.back(hs, e0, e, b, s, tb) : {Fl.State.step(bs, Fl.State{Fl.Code.test{r, a, b, h, m}, e, fs}) ==
    Gate(Te.Second(Nt.Rel.is_two(r), _), Fl.Step.with2(Fl.Atom.val(e, a), _, x => y => Fl.Step.test(Fl.Rel.run(r, x, y), h, m, e, fs))) : Fl.Step}
  %Equal.sym(Bool, Te.Second(Nt.Rel.is_two(r), Fl.Atom.val(e, b)), Fl.Second.is_fine(Nt.Rel.is_two(r), e, b), Te.second.same(Nt.Rel.is_two(r), e, b)) :
    {Fl.State.step(bs, Fl.State{Fl.Code.test{r, a, b, h, m}, e, fs}) == Gate(_, Fl.Step.with2(Fl.Atom.val(e, a), Fl.Atom.val(e, b), x => y => Fl.Step.test(Fl.Rel.run(r, x, y), h, m, e, fs))) : Fl.Step}
  step.gate(bs, Fl.State{Fl.Code.test{r, a, b, h, m}, e, fs})

def test.instr(+bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +e0: Fl.Val, -p: Fl.Code -> Nat -> Data, +r: Nt.Rel, +a: Fl.Atom, +b: Fl.Atom, +h: Fl.Code, +m: Fl.Code,
  +t: A.T(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(b, hs)), +qh: p(h, 0n), +qm: p(m, 0n)) -> Instr(bs, Fl.Code.test{r, a, b, h, m}, hs, e0, p):
  lift(bs, Fl.Code.test{r, a, b, h, m}, hs, e0, p,
    e => fs => Gate(Te.Second(Nt.Rel.is_two(r), Fl.Atom.val(e0, b)), Fl.Step.with2(Fl.Atom.val(e0, a), Fl.Atom.val(e0, b), x => y => Fl.Step.test(Fl.Rel.run(r, x, y), h, m, e, fs))),
    gate.acts(Te.Second(Nt.Rel.is_two(r), Fl.Atom.val(e0, b)), p, e => fs => Fl.Step.with2(Fl.Atom.val(e0, a), Fl.Atom.val(e0, b), x => y => Fl.Step.test(Fl.Rel.run(r, x, y), h, m, e, fs)),
      with2.acts(Fl.Atom.val(e0, a), Fl.Atom.val(e0, b), p, x => y => e => fs => Fl.Step.test(Fl.Rel.run(r, x, y), h, m, e, fs), +x => +y => test.acts(Fl.Rel.run(r, x, y), p, h, m, qh, qm))),
    +e => s => +fs => test.step(bs, hs, e0, e, r, a, b, h, m, fs, s, K.and.l(Nc.Atom.is_there(a, hs), Nc.Atom.is_there(b, hs), t), K.and.r(Nc.Atom.is_there(a, hs), Nc.Atom.is_there(b, hs), t)))

def Look(+near: Bool, +v: Fl.Val, y: Fl.Val, z: Fl.Val) -> Maybe<&2, Maybe<&2, Fl.Val>>:
  Fl.Val.index(near, v, y, z, n0 => i0 => Fl.Val.look(v, n0, i0))

def Write(+near: Bool, +v: Fl.Val, +w: Fl.Val, y: Fl.Val, z: Fl.Val) -> Maybe<&2, Maybe<&2, Fl.Val>>:
  Fl.Val.index(near, v, y, z, n0 => i0 => Fl.Val.write(v, n0, i0, w))

def At.step(+va: A.MV(), +vn: A.MV(), +vi: A.MV(), +near: Bool, +h: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: Fs()) -> Fl.Step:
  Gate(Te.May.term(va), Fl.Step.with(va, +v => Fl.Step.with2(vn, vi, y => z => Fl.Step.array(Look(near, v, y, z), h, m, e, fs))))

def at.step(+bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +e0: Fl.Val, +e: Fl.Val, +a: Fl.Atom, +n: Fl.Atom, +i: Fl.Atom, +h: Fl.Code, +m: Fl.Code, +fs: Fs(), +s: A.Same(hs, e0, e),
  ta: A.T(Nc.Atom.is_there(a, hs)), tn: A.T(Nc.Atom.is_there(n, hs)), ti: A.T(Nc.Atom.is_there(i, hs))) ->
  {Fl.State.step(bs, Fl.State{Fl.Code.at{a, n, i, h, m}, e, fs}) == At.step(Fl.Atom.val(e0, a), Fl.Atom.val(e0, n), Fl.Atom.val(e0, i), Fl.Atom.is_nil(n), h, m, e, fs) : Fl.Step}:
  %atom.back(hs, e0, e, a, s, ta) : {Fl.State.step(bs, Fl.State{Fl.Code.at{a, n, i, h, m}, e, fs}) == At.step(_, Fl.Atom.val(e0, n), Fl.Atom.val(e0, i), Fl.Atom.is_nil(n), h, m, e, fs) : Fl.Step}
  %atom.back(hs, e0, e, n, s, tn) : {Fl.State.step(bs, Fl.State{Fl.Code.at{a, n, i, h, m}, e, fs}) == At.step(Fl.Atom.val(e, a), _, Fl.Atom.val(e0, i), Fl.Atom.is_nil(n), h, m, e, fs) : Fl.Step}
  %atom.back(hs, e0, e, i, s, ti) : {Fl.State.step(bs, Fl.State{Fl.Code.at{a, n, i, h, m}, e, fs}) == At.step(Fl.Atom.val(e, a), Fl.Atom.val(e, n), _, Fl.Atom.is_nil(n), h, m, e, fs) : Fl.Step}
  step.gate(bs, Fl.State{Fl.Code.at{a, n, i, h, m}, e, fs})

def at.instr(+bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +e0: Fl.Val, -p: Fl.Code -> Nat -> Data, +a: Fl.Atom, +n: Fl.Atom, +i: Fl.Atom, +h: Fl.Code, +m: Fl.Code,
  +t: A.T(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(n, hs) && Nc.Atom.is_there(i, hs)), +qh: p(h, 1n), +qm: p(m, 0n)) -> Instr(bs, Fl.Code.at{a, n, i, h, m}, hs, e0, p):
  +t2 = K.and.l(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(n, hs), Nc.Atom.is_there(i, hs), t)
  lift(bs, Fl.Code.at{a, n, i, h, m}, hs, e0, p, e => fs => At.step(Fl.Atom.val(e0, a), Fl.Atom.val(e0, n), Fl.Atom.val(e0, i), Fl.Atom.is_nil(n), h, m, e, fs),
    gate.acts(Te.May.term(Fl.Atom.val(e0, a)), p,
      e => fs => Fl.Step.with(Fl.Atom.val(e0, a), v => Fl.Step.with2(Fl.Atom.val(e0, n), Fl.Atom.val(e0, i), y => z => Fl.Step.array(Look(Fl.Atom.is_nil(n), v, y, z), h, m, e, fs))),
      with.acts(Fl.Atom.val(e0, a), p, v => e => fs => Fl.Step.with2(Fl.Atom.val(e0, n), Fl.Atom.val(e0, i), y => z => Fl.Step.array(Look(Fl.Atom.is_nil(n), v, y, z), h, m, e, fs)),
        +v => with2.acts(Fl.Atom.val(e0, n), Fl.Atom.val(e0, i), p, y => z => e => fs => Fl.Step.array(Look(Fl.Atom.is_nil(n), v, y, z), h, m, e, fs),
          +y => +z => array.acts(Look(Fl.Atom.is_nil(n), v, y, z), p, h, m, qh, qm)))),
    +e => s => +fs => at.step(bs, hs, e0, e, a, n, i, h, m, fs, s, K.and.l(Nc.Atom.is_there(a, hs), Nc.Atom.is_there(n, hs), t2), K.and.r(Nc.Atom.is_there(a, hs), Nc.Atom.is_there(n, hs), t2),
      K.and.r(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(n, hs), Nc.Atom.is_there(i, hs), t)))

def Put.fine(+va: A.MV(), vx: A.MV(), vi: A.MV(), near: Bool) -> Bool:
  Te.May.term(va) && (Te.May.term(vx) || Fl.Val.skips(near, Maybe.default(&2, Fl.Val, va, Fl.Val.nil{}), vi))

def Put.step(+va: A.MV(), +vx: A.MV(), +vn: A.MV(), +vi: A.MV(), +near: Bool, +h: Fl.Code, +m: Fl.Code, +e: Fl.Val, +fs: Fs()) -> Fl.Step:
  Gate(Put.fine(va, vx, vi, near), Fl.Step.with2(va, vx, +v => +w => Fl.Step.with2(vn, vi, y => z => Fl.Step.array(Write(near, v, w, y, z), h, m, e, fs))))

def put.step(+bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +e0: Fl.Val, +e: Fl.Val, +a: Fl.Atom, +n: Fl.Atom, +i: Fl.Atom, +x: Fl.Atom, +h: Fl.Code, +m: Fl.Code, +fs: Fs(), +s: A.Same(hs, e0, e),
  ta: A.T(Nc.Atom.is_there(a, hs)), tn: A.T(Nc.Atom.is_there(n, hs)), ti: A.T(Nc.Atom.is_there(i, hs)), tx: A.T(Nc.Atom.is_there(x, hs))) ->
  {Fl.State.step(bs, Fl.State{Fl.Code.put{a, n, i, x, h, m}, e, fs}) == Put.step(Fl.Atom.val(e0, a), Fl.Atom.val(e0, x), Fl.Atom.val(e0, n), Fl.Atom.val(e0, i), Fl.Atom.is_nil(n), h, m, e, fs) : Fl.Step}:
  %atom.back(hs, e0, e, a, s, ta) : {Fl.State.step(bs, Fl.State{Fl.Code.put{a, n, i, x, h, m}, e, fs}) == Put.step(_, Fl.Atom.val(e0, x), Fl.Atom.val(e0, n), Fl.Atom.val(e0, i), Fl.Atom.is_nil(n), h, m, e, fs) : Fl.Step}
  %atom.back(hs, e0, e, x, s, tx) : {Fl.State.step(bs, Fl.State{Fl.Code.put{a, n, i, x, h, m}, e, fs}) == Put.step(Fl.Atom.val(e, a), _, Fl.Atom.val(e0, n), Fl.Atom.val(e0, i), Fl.Atom.is_nil(n), h, m, e, fs) : Fl.Step}
  %atom.back(hs, e0, e, n, s, tn) : {Fl.State.step(bs, Fl.State{Fl.Code.put{a, n, i, x, h, m}, e, fs}) == Put.step(Fl.Atom.val(e, a), Fl.Atom.val(e, x), _, Fl.Atom.val(e0, i), Fl.Atom.is_nil(n), h, m, e, fs) : Fl.Step}
  %atom.back(hs, e0, e, i, s, ti) : {Fl.State.step(bs, Fl.State{Fl.Code.put{a, n, i, x, h, m}, e, fs}) == Put.step(Fl.Atom.val(e, a), Fl.Atom.val(e, x), Fl.Atom.val(e, n), _, Fl.Atom.is_nil(n), h, m, e, fs) : Fl.Step}
  step.gate(bs, Fl.State{Fl.Code.put{a, n, i, x, h, m}, e, fs})

def put.instr(+bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +e0: Fl.Val, -p: Fl.Code -> Nat -> Data, +a: Fl.Atom, +n: Fl.Atom, +i: Fl.Atom, +x: Fl.Atom, +h: Fl.Code, +m: Fl.Code,
  +t: A.T(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(n, hs) && Nc.Atom.is_there(i, hs) && Nc.Atom.is_there(x, hs)), +qh: p(h, 1n), +qm: p(m, 0n)) -> Instr(bs, Fl.Code.put{a, n, i, x, h, m}, hs, e0, p):
  +t3 = K.and.l(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(n, hs) && Nc.Atom.is_there(i, hs), Nc.Atom.is_there(x, hs), t)
  +t2 = K.and.l(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(n, hs), Nc.Atom.is_there(i, hs), t3)
  lift(bs, Fl.Code.put{a, n, i, x, h, m}, hs, e0, p, e => fs => Put.step(Fl.Atom.val(e0, a), Fl.Atom.val(e0, x), Fl.Atom.val(e0, n), Fl.Atom.val(e0, i), Fl.Atom.is_nil(n), h, m, e, fs),
    gate.acts(Put.fine(Fl.Atom.val(e0, a), Fl.Atom.val(e0, x), Fl.Atom.val(e0, i), Fl.Atom.is_nil(n)), p,
      e => fs => Fl.Step.with2(Fl.Atom.val(e0, a), Fl.Atom.val(e0, x), v => w => Fl.Step.with2(Fl.Atom.val(e0, n), Fl.Atom.val(e0, i), y => z => Fl.Step.array(Write(Fl.Atom.is_nil(n), v, w, y, z), h, m, e, fs))),
      with2.acts(Fl.Atom.val(e0, a), Fl.Atom.val(e0, x), p, v => w => e => fs => Fl.Step.with2(Fl.Atom.val(e0, n), Fl.Atom.val(e0, i), y => z => Fl.Step.array(Write(Fl.Atom.is_nil(n), v, w, y, z), h, m, e, fs)),
        +v => +w => with2.acts(Fl.Atom.val(e0, n), Fl.Atom.val(e0, i), p, y => z => e => fs => Fl.Step.array(Write(Fl.Atom.is_nil(n), v, w, y, z), h, m, e, fs),
          +y => +z => array.acts(Write(Fl.Atom.is_nil(n), v, w, y, z), p, h, m, qh, qm)))),
    +e => s => +fs => put.step(bs, hs, e0, e, a, n, i, x, h, m, fs, s, K.and.l(Nc.Atom.is_there(a, hs), Nc.Atom.is_there(n, hs), t2), K.and.r(Nc.Atom.is_there(a, hs), Nc.Atom.is_there(n, hs), t2),
      K.and.r(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(n, hs), Nc.Atom.is_there(i, hs), t3), K.and.r(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(n, hs) && Nc.Atom.is_there(i, hs), Nc.Atom.is_there(x, hs), t)))

# Every instruction that stays in its block, but a push
# -----------------------------------------------------

# the values that c looks at now are there. False: c leaves the block or pushes a frame
def Head(c: Fl.Code, +hs: Nc.Holes()) -> Bool:
  match c:
    case Fl.Code.op{o, _}:
      Nc.Op.is_there(o, hs)
    case Fl.Code.open{a, _}:
      Nc.Atom.is_there(a, hs)
    case Fl.Code.split{_, a, _}:
      Nc.Atom.is_there(a, hs)
    case Fl.Code.unpair{a, _}:
      Nc.Atom.is_there(a, hs)
    case Fl.Code.pair{_, a, _}:
      Nc.Atom.is_there(a, hs)
    case Fl.Code.data{a, _}:
      Nc.Atom.is_there(a, hs)
    case Fl.Code.rfl{a, _}:
      Nc.Atom.is_there(a, hs)
    case Fl.Code.mat{a, _, _, _}:
      Nc.Atom.is_there(a, hs)
    case Fl.Code.norm{a, _}:
      Nc.Atom.is_there(a, hs)
    case Fl.Code.arm{a, _, _, _, _, _}:
      Nc.Atom.is_there(a, hs)
    case Fl.Code.more{a, _, _}:
      Nc.Atom.is_there(a, hs)
    case Fl.Code.num{_, a, _, _}:
      Nc.Atom.is_there(a, hs)
    case Fl.Code.len{a, _, _}:
      Nc.Atom.is_there(a, hs)
    case Fl.Code.test{_, a, b, _, _}:
      Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(b, hs)
    case Fl.Code.at{a, n, i, _, _}:
      Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(n, hs) && Nc.Atom.is_there(i, hs)
    case Fl.Code.put{a, n, i, x, _, _}:
      Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(n, hs) && Nc.Atom.is_there(i, hs) && Nc.Atom.is_there(x, hs)
    case _:
      False{}

# neither c nor the code after it in the block uses one of the holes hs
def Sees(c: Fl.Code, +hs: Nc.Holes()) -> Data:
  match c:
    case Fl.Code.push{_, as, d}:
      K.P2(A.T(Nc.Atoms.are_there(as, hs)), Sees(d, hs))
    case Fl.Code.op{o, d}:
      K.P2(A.T(Nc.Op.is_there(o, hs)), Sees(d, hs))
    case Fl.Code.open{a, d}:
      K.P2(A.T(Nc.Atom.is_there(a, hs)), Sees(d, hs))
    case Fl.Code.split{_, a, d}:
      K.P2(A.T(Nc.Atom.is_there(a, hs)), Sees(d, hs))
    case Fl.Code.unpair{a, d}:
      K.P2(A.T(Nc.Atom.is_there(a, hs)), Sees(d, hs))
    case Fl.Code.pair{_, a, d}:
      K.P2(A.T(Nc.Atom.is_there(a, hs)), Sees(d, hs))
    case Fl.Code.data{a, d}:
      K.P2(A.T(Nc.Atom.is_there(a, hs)), Sees(d, hs))
    case Fl.Code.rfl{a, d}:
      K.P2(A.T(Nc.Atom.is_there(a, hs)), Sees(d, hs))
    case Fl.Code.mat{a, _, h, m}:
      K.P2(A.T(Nc.Atom.is_there(a, hs)), K.P2(Sees(h, hs), Sees(m, hs)))
    case Fl.Code.norm{a, d}:
      K.P2(A.T(Nc.Atom.is_there(a, hs)), Sees(d, hs))
    case Fl.Code.arm{a, _, _, h, o, m}:
      K.P2(A.T(Nc.Atom.is_there(a, hs)), K.P2(Sees(h, hs), K.P2(Sees(o, hs), Sees(m, hs))))
    case Fl.Code.more{a, h, m}:
      K.P2(A.T(Nc.Atom.is_there(a, hs)), K.P2(Sees(h, hs), Sees(m, hs)))
    case Fl.Code.num{_, a, h, m}:
      K.P2(A.T(Nc.Atom.is_there(a, hs)), K.P2(Sees(h, hs), Sees(m, hs)))
    case Fl.Code.len{a, h, m}:
      K.P2(A.T(Nc.Atom.is_there(a, hs)), K.P2(Sees(h, hs), Sees(m, hs)))
    case Fl.Code.test{_, a, b, h, m}:
      K.P2(A.T(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(b, hs)), K.P2(Sees(h, hs), Sees(m, hs)))
    case Fl.Code.at{a, n, i, h, m}:
      K.P2(A.T(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(n, hs) && Nc.Atom.is_there(i, hs)), K.P2(Sees(h, hs), Sees(m, hs)))
    case Fl.Code.put{a, n, i, x, h, m}:
      K.P2(A.T(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(n, hs) && Nc.Atom.is_there(i, hs) && Nc.Atom.is_there(x, hs)), K.P2(Sees(h, hs), Sees(m, hs)))
    case Fl.Code.ret{a}:
      A.T(Nc.Atom.is_there(a, hs))
    case Fl.Code.eval{a}:
      A.T(Nc.Atom.is_there(a, hs))
    case Fl.Code.app{_, a, b}:
      A.T(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(b, hs))
    case Fl.Code.apply{_, a, b}:
      A.T(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(b, hs))
    case Fl.Code.jump{_, as}:
      A.T(Nc.Atoms.are_there(as, hs))
    case Fl.Code.min{a, b}:
      A.T(Nc.Atom.is_there(a, hs) && Nc.Atom.is_there(b, hs))
    case Fl.Code.stuck{}:
      Unit

# a code that an instruction goes on with, and how many values are new there
type Kid is Data:
  Kid{c: Fl.Code, n: Nat}

def Kid.at(c: Fl.Code, i: Nat) -> Maybe<&2, Kid>:
  match c i:
    case Fl.Code.op{_, d} 0n:
      Some{Kid{d, 1n}}
    case Fl.Code.open{_, d} 0n:
      Some{Kid{d, 2n}}
    case Fl.Code.split{_, _, d} 0n:
      Some{Kid{d, 2n}}
    case Fl.Code.unpair{_, d} 0n:
      Some{Kid{d, 3n}}
    case Fl.Code.pair{_, _, d} 0n:
      Some{Kid{d, 2n}}
    case Fl.Code.data{_, d} 0n:
      Some{Kid{d, 0n}}
    case Fl.Code.rfl{_, d} 0n:
      Some{Kid{d, 0n}}
    case Fl.Code.mat{_, _, h, _} 0n:
      Some{Kid{h, 0n}}
    case Fl.Code.mat{_, _, _, m} 1n:
      Some{Kid{m, 0n}}
    case Fl.Code.norm{_, d} 0n:
      Some{Kid{d, 1n}}
    case Fl.Code.arm{_, _, n, h, _, _} 0n:
      Some{Kid{h, n}}
    case Fl.Code.arm{_, _, _, _, o, _} 1n:
      Some{Kid{o, 0n}}
    case Fl.Code.arm{_, _, _, _, _, m} 2n:
      Some{Kid{m, 0n}}
    case Fl.Code.more{_, h, _} 0n:
      Some{Kid{h, 0n}}
    case Fl.Code.more{_, _, m} 1n:
      Some{Kid{m, 0n}}
    case Fl.Code.num{_, _, h, _} 0n:
      Some{Kid{h, 0n}}
    case Fl.Code.num{_, _, _, m} 1n:
      Some{Kid{m, 0n}}
    case Fl.Code.test{_, _, _, h, _} 0n:
      Some{Kid{h, 0n}}
    case Fl.Code.test{_, _, _, _, m} 1n:
      Some{Kid{m, 0n}}
    case Fl.Code.len{_, h, _} 0n:
      Some{Kid{h, 1n}}
    case Fl.Code.len{_, _, m} 1n:
      Some{Kid{m, 0n}}
    case Fl.Code.at{_, _, _, h, _} 0n:
      Some{Kid{h, 1n}}
    case Fl.Code.at{_, _, _, _, m} 1n:
      Some{Kid{m, 0n}}
    case Fl.Code.put{_, _, _, _, h, _} 0n:
      Some{Kid{h, 1n}}
    case Fl.Code.put{_, _, _, _, _, m} 1n:
      Some{Kid{m, 0n}}
    case _ _:
      None{}

# what a proof has to know of the next code
type Want is Data:
  Want.none{}
  # it uses no hole of hs
  Want.free{hs: Nc.Holes()}
  # c goes on with it
  Want.kid{c: Fl.Code}

def Good(q: Want, +c: Fl.Code, +k: Nat) -> Data:
  match q:
    case Want.free{+hs}:
      Sees(c, hs)
    case Want.kid{+d}:
      A.Ex(Nat, i => {Kid.at(d, i) == Some{Kid{c, k}} : Maybe<&2, Kid>})
    case Want.none{}:
      Unit

def Nexts(c: Fl.Code, +q: Want) -> Data:
  match c:
    case Fl.Code.op{_, d}:
      Good(q, d, 1n)
    case Fl.Code.open{_, d}:
      Good(q, d, 2n)
    case Fl.Code.split{_, _, d}:
      Good(q, d, 2n)
    case Fl.Code.unpair{_, d}:
      Good(q, d, 3n)
    case Fl.Code.pair{_, _, d}:
      Good(q, d, 2n)
    case Fl.Code.data{_, d}:
      Good(q, d, 0n)
    case Fl.Code.rfl{_, d}:
      Good(q, d, 0n)
    case Fl.Code.mat{_, _, h, m}:
      K.P2(Good(q, h, 0n), Good(q, m, 0n))
    case Fl.Code.norm{_, d}:
      Good(q, d, 1n)
    case Fl.Code.arm{_, _, n, h, o, m}:
      K.P2(Good(q, h, n), K.P2(Good(q, o, 0n), Good(q, m, 0n)))
    case Fl.Code.more{_, h, m}:
      K.P2(Good(q, h, 0n), Good(q, m, 0n))
    case Fl.Code.num{_, _, h, m}:
      K.P2(Good(q, h, 0n), Good(q, m, 0n))
    case Fl.Code.len{_, h, m}:
      K.P2(Good(q, h, 1n), Good(q, m, 0n))
    case Fl.Code.test{_, _, _, h, m}:
      K.P2(Good(q, h, 0n), Good(q, m, 0n))
    case Fl.Code.at{_, _, _, h, m}:
      K.P2(Good(q, h, 1n), Good(q, m, 0n))
    case Fl.Code.put{_, _, _, _, h, m}:
      K.P2(Good(q, h, 1n), Good(q, m, 0n))
    case _:
      Unit

def open.instr(+bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +e0: Fl.Val, +q: Want, +a: Fl.Atom, +d: Fl.Code, +t: A.T(Nc.Atom.is_there(a, hs)), +g: Good(q, d, 2n)) ->
  Instr(bs, Fl.Code.open{a, d}, hs, e0, c0 => k0 => Good(q, c0, k0)):
  lift1(bs, Fl.Code.open{a, d}, hs, e0, c0 => k0 => Good(q, c0, k0), a, m0 => Yes(m0), v => e => fs => Fl.Step.open(v, d, e, fs), t,
    +v => open.acts(v, c0 => k0 => Good(q, c0, k0), d, g),
    +e => +fs => step.gate(bs, Fl.State{Fl.Code.open{a, d}, e, fs}))

def split.instr(+bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +e0: Fl.Val, +q: Want, +z: Bool, +a: Fl.Atom, +d: Fl.Code, +t: A.T(Nc.Atom.is_there(a, hs)), +g: Good(q, d, 2n)) ->
  Instr(bs, Fl.Code.split{z, a, d}, hs, e0, c0 => k0 => Good(q, c0, k0)):
  lift1(bs, Fl.Code.split{z, a, d}, hs, e0, c0 => k0 => Good(q, c0, k0), a, m0 => Te.May.term(m0), v => e => fs => Fl.Step.split(z, Fl.Val.two(v), d, e, fs), t,
    +v => split.acts(Fl.Val.two(v), c0 => k0 => Good(q, c0, k0), z, d, g),
    +e => +fs => step.gate(bs, Fl.State{Fl.Code.split{z, a, d}, e, fs}))

def unpair.instr(+bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +e0: Fl.Val, +q: Want, +a: Fl.Atom, +d: Fl.Code, +t: A.T(Nc.Atom.is_there(a, hs)), +g: Good(q, d, 3n)) ->
  Instr(bs, Fl.Code.unpair{a, d}, hs, e0, c0 => k0 => Good(q, c0, k0)):
  lift1(bs, Fl.Code.unpair{a, d}, hs, e0, c0 => k0 => Good(q, c0, k0), a, m0 => Te.May.term(m0), v => e => fs => Fl.Step.unpair(Fl.Val.two(v), d, e, fs), t,
    +v => unpair.acts(Fl.Val.two(v), c0 => k0 => Good(q, c0, k0), d, g),
    +e => +fs => step.gate(bs, Fl.State{Fl.Code.unpair{a, d}, e, fs}))

def pair.instr(+bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +e0: Fl.Val, +q: Want, +z: Bool, +a: Fl.Atom, +d: Fl.Code, +t: A.T(Nc.Atom.is_there(a, hs)), +g: Good(q, d, 2n)) ->
  Instr(bs, Fl.Code.pair{z, a, d}, hs, e0, c0 => k0 => Good(q, c0, k0)):
  lift1(bs, Fl.Code.pair{z, a, d}, hs, e0, c0 => k0 => Good(q, c0, k0), a, m0 => Te.May.term(m0), v => e => fs => Fl.Step.split(z, Fl.Val.pair(v), d, e, fs), t,
    +v => split.acts(Fl.Val.pair(v), c0 => k0 => Good(q, c0, k0), z, d, g),
    +e => +fs => step.gate(bs, Fl.State{Fl.Code.pair{z, a, d}, e, fs}))

def data.instr(+bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +e0: Fl.Val, +q: Want, +a: Fl.Atom, +d: Fl.Code, +t: A.T(Nc.Atom.is_there(a, hs)), +g: Good(q, d, 0n)) ->
  Instr(bs, Fl.Code.data{a, d}, hs, e0, c0 => k0 => Good(q, c0, k0)):
  lift1(bs, Fl.Code.data{a, d}, hs, e0, c0 => k0 => Good(q, c0, k0), a, m0 => Te.May.term(m0), v => e => fs => Fl.Step.if(Fl.Val.is_data(v), Fl.State{d, e, fs}), t,
    +v => if.acts(Fl.Val.is_data(v), c0 => k0 => Good(q, c0, k0), e => e, d, stay(c0 => k0 => Good(q, c0, k0), d, g)),
    +e => +fs => step.gate(bs, Fl.State{Fl.Code.data{a, d}, e, fs}))

def rfl.instr(+bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +e0: Fl.Val, +q: Want, +a: Fl.Atom, +d: Fl.Code, +t: A.T(Nc.Atom.is_there(a, hs)), +g: Good(q, d, 0n)) ->
  Instr(bs, Fl.Code.rfl{a, d}, hs, e0, c0 => k0 => Good(q, c0, k0)):
  lift1(bs, Fl.Code.rfl{a, d}, hs, e0, c0 => k0 => Good(q, c0, k0), a, m0 => Te.May.term(m0), v => e => fs => Fl.Step.rfl(v, Fl.State{d, e, fs}), t,
    +v => rfl.acts(v, c0 => k0 => Good(q, c0, k0), d, g),
    +e => +fs => step.gate(bs, Fl.State{Fl.Code.rfl{a, d}, e, fs}))

def mat.instr(+bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +e0: Fl.Val, +q: Want, +a: Fl.Atom, +k: List<&2, Word(8n)>, +h: Fl.Code, +m: Fl.Code, +t: A.T(Nc.Atom.is_there(a, hs)), +g: K.P2(Good(q, h, 0n), Good(q, m, 0n))) ->
  Instr(bs, Fl.Code.mat{a, k, h, m}, hs, e0, c0 => k0 => Good(q, c0, k0)):
  lift1(bs, Fl.Code.mat{a, k, h, m}, hs, e0, c0 => k0 => Good(q, c0, k0), a, m0 => Te.May.term(m0), v => e => fs => Fl.Step.mat(v, k, h, m, e, fs), t,
    +v => mat.acts(v, c0 => k0 => Good(q, c0, k0), k, h, m, K.p2.fst(Good(q, h, 0n), Good(q, m, 0n), g), K.p2.snd(Good(q, h, 0n), Good(q, m, 0n), g)),
    +e => +fs => step.gate(bs, Fl.State{Fl.Code.mat{a, k, h, m}, e, fs}))

def norm.instr(+bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +e0: Fl.Val, +q: Want, +a: Fl.Atom, +d: Fl.Code, +t: A.T(Nc.Atom.is_there(a, hs)), +g: Good(q, d, 1n)) ->
  Instr(bs, Fl.Code.norm{a, d}, hs, e0, c0 => k0 => Good(q, c0, k0)):
  lift1(bs, Fl.Code.norm{a, d}, hs, e0, c0 => k0 => Good(q, c0, k0), a, m0 => Te.May.term(m0), v => e => fs => Fl.Step.bind(Fl.Val.norm(v), d, e, fs), t,
    +v => bind.acts(Fl.Val.norm(v), c0 => k0 => Good(q, c0, k0), d, g),
    +e => +fs => step.gate(bs, Fl.State{Fl.Code.norm{a, d}, e, fs}))

def arm.instr(+bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +e0: Fl.Val, +q: Want, +a: Fl.Atom, +k: List<&2, Word(8n)>, +n: Nat, +h: Fl.Code, +o: Fl.Code, +m: Fl.Code, +t: A.T(Nc.Atom.is_there(a, hs)), +g: K.P2(Good(q, h, n), K.P2(Good(q, o, 0n), Good(q, m, 0n)))) ->
  Instr(bs, Fl.Code.arm{a, k, n, h, o, m}, hs, e0, c0 => k0 => Good(q, c0, k0)):
  lift1(bs, Fl.Code.arm{a, k, n, h, o, m}, hs, e0, c0 => k0 => Good(q, c0, k0), a, m0 => Yes(m0), v => e => fs => Fl.Step.arm(v, k, n, h, o, m, e, fs), t,
    +v => arm.acts(v, c0 => k0 => Good(q, c0, k0), k, n, h, o, m, K.p2.fst(Good(q, h, n), K.P2(Good(q, o, 0n), Good(q, m, 0n)), g), K.p2.fst(Good(q, o, 0n), Good(q, m, 0n), K.p2.snd(Good(q, h, n), K.P2(Good(q, o, 0n), Good(q, m, 0n)), g)), K.p2.snd(Good(q, o, 0n), Good(q, m, 0n), K.p2.snd(Good(q, h, n), K.P2(Good(q, o, 0n), Good(q, m, 0n)), g))),
    +e => +fs => step.gate(bs, Fl.State{Fl.Code.arm{a, k, n, h, o, m}, e, fs}))

def more.instr(+bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +e0: Fl.Val, +q: Want, +a: Fl.Atom, +h: Fl.Code, +m: Fl.Code, +t: A.T(Nc.Atom.is_there(a, hs)), +g: K.P2(Good(q, h, 0n), Good(q, m, 0n))) ->
  Instr(bs, Fl.Code.more{a, h, m}, hs, e0, c0 => k0 => Good(q, c0, k0)):
  lift1(bs, Fl.Code.more{a, h, m}, hs, e0, c0 => k0 => Good(q, c0, k0), a, m0 => Yes(m0), v => e => fs => Fl.Step.more(v, h, m, e, fs), t,
    +v => more.acts(v, c0 => k0 => Good(q, c0, k0), h, m, K.p2.fst(Good(q, h, 0n), Good(q, m, 0n), g), K.p2.snd(Good(q, h, 0n), Good(q, m, 0n), g)),
    +e => +fs => step.gate(bs, Fl.State{Fl.Code.more{a, h, m}, e, fs}))

def num.instr(+bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +e0: Fl.Val, +q: Want, +z: Nt.Num, +a: Fl.Atom, +h: Fl.Code, +m: Fl.Code, +t: A.T(Nc.Atom.is_there(a, hs)), +g: K.P2(Good(q, h, 0n), Good(q, m, 0n))) ->
  Instr(bs, Fl.Code.num{z, a, h, m}, hs, e0, c0 => k0 => Good(q, c0, k0)):
  lift1(bs, Fl.Code.num{z, a, h, m}, hs, e0, c0 => k0 => Good(q, c0, k0), a, m0 => Te.May.term(m0), v => e => fs => Fl.Step.pick(Fl.Val.is_num(z, v), h, m, e, fs), t,
    +v => pick.acts(Fl.Val.is_num(z, v), c0 => k0 => Good(q, c0, k0), h, m, K.p2.fst(Good(q, h, 0n), Good(q, m, 0n), g), K.p2.snd(Good(q, h, 0n), Good(q, m, 0n), g)),
    +e => +fs => step.gate(bs, Fl.State{Fl.Code.num{z, a, h, m}, e, fs}))

def len.instr(+bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +e0: Fl.Val, +q: Want, +a: Fl.Atom, +h: Fl.Code, +m: Fl.Code, +t: A.T(Nc.Atom.is_there(a, hs)), +g: K.P2(Good(q, h, 1n), Good(q, m, 0n))) ->
  Instr(bs, Fl.Code.len{a, h, m}, hs, e0, c0 => k0 => Good(q, c0, k0)):
  lift1(bs, Fl.Code.len{a, h, m}, hs, e0, c0 => k0 => Good(q, c0, k0), a, m0 => Te.May.term(m0), v => e => fs => Fl.Step.found(Fl.Val.size(v), h, m, e, fs), t,
    +v => found.acts(Fl.Val.size(v), c0 => k0 => Good(q, c0, k0), h, m, K.p2.fst(Good(q, h, 1n), Good(q, m, 0n), g), K.p2.snd(Good(q, h, 1n), Good(q, m, 0n), g)),
    +e => +fs => step.gate(bs, Fl.State{Fl.Code.len{a, h, m}, e, fs}))

def inner(+bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +e0: Fl.Val, +q: Want, c: Fl.Code, t: A.T(Head(c, hs)), g: Nexts(c, q)) -> Instr(bs, c, hs, e0, c0 => k0 => Good(q, c0, k0)):
  match c:
    case Fl.Code.op{+o, +d}:
      op.instr(bs, hs, e0, c0 => k0 => Good(q, c0, k0), o, d, t, g)
    case Fl.Code.open{+a, +d}:
      open.instr(bs, hs, e0, q, a, d, t, g)
    case Fl.Code.split{+z, +a, +d}:
      split.instr(bs, hs, e0, q, z, a, d, t, g)
    case Fl.Code.unpair{+a, +d}:
      unpair.instr(bs, hs, e0, q, a, d, t, g)
    case Fl.Code.pair{+z, +a, +d}:
      pair.instr(bs, hs, e0, q, z, a, d, t, g)
    case Fl.Code.data{+a, +d}:
      data.instr(bs, hs, e0, q, a, d, t, g)
    case Fl.Code.rfl{+a, +d}:
      rfl.instr(bs, hs, e0, q, a, d, t, g)
    case Fl.Code.mat{+a, +k, +h, +m}:
      mat.instr(bs, hs, e0, q, a, k, h, m, t, g)
    case Fl.Code.norm{+a, +d}:
      norm.instr(bs, hs, e0, q, a, d, t, g)
    case Fl.Code.arm{+a, +k, +n, +h, +o, +m}:
      arm.instr(bs, hs, e0, q, a, k, n, h, o, m, t, g)
    case Fl.Code.more{+a, +h, +m}:
      more.instr(bs, hs, e0, q, a, h, m, t, g)
    case Fl.Code.num{+z, +a, +h, +m}:
      num.instr(bs, hs, e0, q, z, a, h, m, t, g)
    case Fl.Code.len{+a, +h, +m}:
      len.instr(bs, hs, e0, q, a, h, m, t, g)
    case Fl.Code.test{+r, +a, +b, +h, +m}:
      (qh, qm) = g
      test.instr(bs, hs, e0, c0 => k0 => Good(q, c0, k0), r, a, b, h, m, t, qh, qm)
    case Fl.Code.at{+a, +n, +i, +h, +m}:
      (qh, qm) = g
      at.instr(bs, hs, e0, c0 => k0 => Good(q, c0, k0), a, n, i, h, m, t, qh, qm)
    case Fl.Code.put{+a, +n, +i, +x, +h, +m}:
      (qh, qm) = g
      put.instr(bs, hs, e0, c0 => k0 => Good(q, c0, k0), a, n, i, x, h, m, t, qh, qm)
    case Fl.Code.push{+f, +as, +d}:
      K.ff(Instr(bs, Fl.Code.push{f, as, d}, hs, e0, c0 => k0 => Good(q, c0, k0)), t)
    case Fl.Code.ret{+a}:
      K.ff(Instr(bs, Fl.Code.ret{a}, hs, e0, c0 => k0 => Good(q, c0, k0)), t)
    case Fl.Code.eval{+a}:
      K.ff(Instr(bs, Fl.Code.eval{a}, hs, e0, c0 => k0 => Good(q, c0, k0)), t)
    case Fl.Code.app{+z, +a, +b}:
      K.ff(Instr(bs, Fl.Code.app{z, a, b}, hs, e0, c0 => k0 => Good(q, c0, k0)), t)
    case Fl.Code.apply{+z, +a, +b}:
      K.ff(Instr(bs, Fl.Code.apply{z, a, b}, hs, e0, c0 => k0 => Good(q, c0, k0)), t)
    case Fl.Code.jump{+f, +as}:
      K.ff(Instr(bs, Fl.Code.jump{f, as}, hs, e0, c0 => k0 => Good(q, c0, k0)), t)
    case Fl.Code.min{+a, +b}:
      K.ff(Instr(bs, Fl.Code.min{a, b}, hs, e0, c0 => k0 => Good(q, c0, k0)), t)
    case Fl.Code.stuck{}:
      K.ff(Instr(bs, Fl.Code.stuck{}, hs, e0, c0 => k0 => Good(q, c0, k0)), t)
