# flat: the instructions that take a value apart
# ==============================================
#
# K goes on or is stuck, and the block too.

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Drive/proofs/den.bend as D
import ../../Drive/proofs/rel.bend as R
import ../../Drive/proofs/run.bend as N
import ../../Drive/proofs/run_kit.bend as Kt
import ../../Drive/proofs/val_spec.bend as V
# the laws val.imm, val.two and val.clean are filled in these files
import ../../Drive/proofs/val_imm.bend as Vi
import ../../Drive/proofs/val_view.bend as Vw
import ../../Drive/proofs/val_den.bend as Vd
import ../../Drive/proofs/code_two.bend as Two
import ../../Drive/proofs/code_look.bend as Lo
import ../../Drive/proofs/tab_kit.bend as Tk
import ../impl.bend as Fa
import ./specs.bend as Ps
import ./run_kind.bend as K
import ./run_env.bend as Re
import ./run_code.bend as C
import ./run_step_env.bend as Se
import ./run_step_kit.bend as Sk
import ./run_step_ends.bend as En
import ./run_step_op.bend as Op
import ./run_step_needs.bend as Ne
import ./run_step_bind.bend as Bi
import ../../../Shared/proofs/split.bend as By

# Steps of Flow
# -------------
#
# The atom a has the value u of a term.

def split.step(+q: Bool, +a: Fl.Atom, -c: Fl.Code, +env: Fl.Val, -fs: List<&2, Fl.Frame>, -bs: List<&2, Fl.Block>, +u: Fl.Val, +e: {Fl.Atom.val(env, a) == Some{u} : Maybe<&2, Fl.Val>}, t: R.True(Fl.Val.is_term(u))) ->
  {Fl.State.step(bs, Fl.State{Fl.Code.split{q, a, c}, env, fs}) == Fl.Step.split(q, Fl.Val.two(u), c, env, fs) : Fl.Step}:
  %Equal.sym(Bool, Fl.Atom.is_term(env, a), True{}, Op.atom.fine(a, env, u, e, t)) :
    {Fl.State.step.if(_, bs, Fl.State{Fl.Code.split{q, a, c}, env, fs}) == Fl.Step.split(q, Fl.Val.two(u), c, env, fs) : Fl.Step}
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{u}, e) :
    {Fl.Step.with(_, v => Fl.Step.split(q, Fl.Val.two(v), c, env, fs)) == Fl.Step.split(q, Fl.Val.two(u), c, env, fs) : Fl.Step}
  {==}

def pair.step(+q: Bool, +a: Fl.Atom, -c: Fl.Code, +env: Fl.Val, -fs: List<&2, Fl.Frame>, -bs: List<&2, Fl.Block>, +u: Fl.Val, +e: {Fl.Atom.val(env, a) == Some{u} : Maybe<&2, Fl.Val>}, t: R.True(Fl.Val.is_term(u))) ->
  {Fl.State.step(bs, Fl.State{Fl.Code.pair{q, a, c}, env, fs}) == Fl.Step.split(q, Fl.Val.pair(u), c, env, fs) : Fl.Step}:
  %Equal.sym(Bool, Fl.Atom.is_term(env, a), True{}, Op.atom.fine(a, env, u, e, t)) :
    {Fl.State.step.if(_, bs, Fl.State{Fl.Code.pair{q, a, c}, env, fs}) == Fl.Step.split(q, Fl.Val.pair(u), c, env, fs) : Fl.Step}
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{u}, e) :
    {Fl.Step.with(_, v => Fl.Step.split(q, Fl.Val.pair(v), c, env, fs)) == Fl.Step.split(q, Fl.Val.pair(u), c, env, fs) : Fl.Step}
  {==}

def unpair.step(+a: Fl.Atom, -c: Fl.Code, +env: Fl.Val, -fs: List<&2, Fl.Frame>, -bs: List<&2, Fl.Block>, +u: Fl.Val, +e: {Fl.Atom.val(env, a) == Some{u} : Maybe<&2, Fl.Val>}, t: R.True(Fl.Val.is_term(u))) ->
  {Fl.State.step(bs, Fl.State{Fl.Code.unpair{a, c}, env, fs}) == Fl.Step.unpair(Fl.Val.two(u), c, env, fs) : Fl.Step}:
  %Equal.sym(Bool, Fl.Atom.is_term(env, a), True{}, Op.atom.fine(a, env, u, e, t)) :
    {Fl.State.step.if(_, bs, Fl.State{Fl.Code.unpair{a, c}, env, fs}) == Fl.Step.unpair(Fl.Val.two(u), c, env, fs) : Fl.Step}
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{u}, e) :
    {Fl.Step.with(_, v => Fl.Step.unpair(Fl.Val.two(v), c, env, fs)) == Fl.Step.unpair(Fl.Val.two(u), c, env, fs) : Fl.Step}
  {==}

def data.step(+a: Fl.Atom, -c: Fl.Code, +env: Fl.Val, -fs: List<&2, Fl.Frame>, -bs: List<&2, Fl.Block>, +u: Fl.Val, +e: {Fl.Atom.val(env, a) == Some{u} : Maybe<&2, Fl.Val>}, t: R.True(Fl.Val.is_term(u))) ->
  {Fl.State.step(bs, Fl.State{Fl.Code.data{a, c}, env, fs}) == Fl.Step.if(Fl.Val.is_data(u), Fl.State{c, env, fs}) : Fl.Step}:
  %Equal.sym(Bool, Fl.Atom.is_term(env, a), True{}, Op.atom.fine(a, env, u, e, t)) :
    {Fl.State.step.if(_, bs, Fl.State{Fl.Code.data{a, c}, env, fs}) == Fl.Step.if(Fl.Val.is_data(u), Fl.State{c, env, fs}) : Fl.Step}
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{u}, e) :
    {Fl.Step.with(_, v => Fl.Step.if(Fl.Val.is_data(v), Fl.State{c, env, fs})) == Fl.Step.if(Fl.Val.is_data(u), Fl.State{c, env, fs}) : Fl.Step}
  {==}

def rfl.step(+a: Fl.Atom, -c: Fl.Code, +env: Fl.Val, -fs: List<&2, Fl.Frame>, -bs: List<&2, Fl.Block>, +u: Fl.Val, +e: {Fl.Atom.val(env, a) == Some{u} : Maybe<&2, Fl.Val>}, t: R.True(Fl.Val.is_term(u))) ->
  {Fl.State.step(bs, Fl.State{Fl.Code.rfl{a, c}, env, fs}) == Fl.Step.rfl(u, Fl.State{c, env, fs}) : Fl.Step}:
  %Equal.sym(Bool, Fl.Atom.is_term(env, a), True{}, Op.atom.fine(a, env, u, e, t)) :
    {Fl.State.step.if(_, bs, Fl.State{Fl.Code.rfl{a, c}, env, fs}) == Fl.Step.rfl(u, Fl.State{c, env, fs}) : Fl.Step}
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{u}, e) :
    {Fl.Step.with(_, v => Fl.Step.rfl(v, Fl.State{c, env, fs})) == Fl.Step.rfl(u, Fl.State{c, env, fs}) : Fl.Step}
  {==}

def norm.step(+a: Fl.Atom, -c: Fl.Code, +env: Fl.Val, -fs: List<&2, Fl.Frame>, -bs: List<&2, Fl.Block>, +u: Fl.Val, +e: {Fl.Atom.val(env, a) == Some{u} : Maybe<&2, Fl.Val>}, t: R.True(Fl.Val.is_term(u))) ->
  {Fl.State.step(bs, Fl.State{Fl.Code.norm{a, c}, env, fs}) == Fl.Step.bind(Fl.Val.norm(u), c, env, fs) : Fl.Step}:
  %Equal.sym(Bool, Fl.Atom.is_term(env, a), True{}, Op.atom.fine(a, env, u, e, t)) :
    {Fl.State.step.if(_, bs, Fl.State{Fl.Code.norm{a, c}, env, fs}) == Fl.Step.bind(Fl.Val.norm(u), c, env, fs) : Fl.Step}
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{u}, e) :
    {Fl.Step.with(_, v => Fl.Step.bind(Fl.Val.norm(v), c, env, fs)) == Fl.Step.bind(Fl.Val.norm(u), c, env, fs) : Fl.Step}
  {==}

# K's environments
# ----------------

def two.eq(+xs: Cd.Val, +y: Cd.Val, +z: Cd.Val) -> {Cd.Val.snoc(Cd.Val.snoc(xs, y), z) == Cd.Val.append(xs, Cd.Val.con{y, Cd.Val.con{z, Cd.Val.nil{}}}) : Cd.Val}:
  match xs:
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{a1, b1}:
      %Equal.sym(Cd.Val, Cd.Val.snoc(Cd.Val.snoc(b1, y), z), Cd.Val.append(b1, Cd.Val.con{y, Cd.Val.con{z, Cd.Val.nil{}}}), two.eq(b1, y, z)) :
        {Cd.Val.con{a1, _} == Cd.Val.append(xs, Cd.Val.con{y, Cd.Val.con{z, Cd.Val.nil{}}}) : Cd.Val}
      {==}

def three.eq(+xs: Cd.Val, +w: Cd.Val, +y: Cd.Val, +z: Cd.Val) -> {Cd.Val.snoc(Cd.Val.snoc(Cd.Val.snoc(xs, w), y), z) == Cd.Val.append(xs, Cd.Val.con{w, Cd.Val.con{y, Cd.Val.con{z, Cd.Val.nil{}}}}) : Cd.Val}:
  match xs:
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{a1, b1}:
      %Equal.sym(Cd.Val, Cd.Val.snoc(Cd.Val.snoc(Cd.Val.snoc(b1, w), y), z), Cd.Val.append(b1, Cd.Val.con{w, Cd.Val.con{y, Cd.Val.con{z, Cd.Val.nil{}}}}), three.eq(b1, w, y, z)) :
        {Cd.Val.con{a1, _} == Cd.Val.append(xs, Cd.Val.con{w, Cd.Val.con{y, Cd.Val.con{z, Cd.Val.nil{}}}}) : Cd.Val}
      {==}

# Constants
# ---------

# none of the plain code's constants is a pair
def plain.two(v: Fl.Val, h: R.True(Re.Imm.is_plain(v))) -> {Fl.Val.two(v) == None{} : Maybe<&2, Fl.Two>}:
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.tup{_, _, _}:
      Tk.ff({Fl.Val.two(v) == None{} : Maybe<&2, Fl.Two>}, h)
    case Fl.Val.ctor{_, _}:
      Tk.ff({Fl.Val.two(v) == None{} : Maybe<&2, Fl.Two>}, h)
    case Fl.Val.nat{_}:
      Tk.ff({Fl.Val.two(v) == None{} : Maybe<&2, Fl.Two>}, h)
    case Fl.Val.u32{_}:
      Tk.ff({Fl.Val.two(v) == None{} : Maybe<&2, Fl.Two>}, h)
    case Fl.Val.word{_, _}:
      Tk.ff({Fl.Val.two(v) == None{} : Maybe<&2, Fl.Two>}, h)
    case Fl.Val.odd{_}:
      Tk.ff({Fl.Val.two(v) == None{} : Maybe<&2, Fl.Two>}, h)
    case Fl.Val.con{+a, _}:
      Tk.ff({Fl.Val.two(v) == None{} : Maybe<&2, Fl.Two>}, h)

# K is stuck where it wants a pair
def split.none(q: Bool, y: Cd.Val, -d: Cd.Code, -xs: Cd.Val, -kf: List<&2, Cd.Frame>, h: {R.K.is_pair(y) == False{} : Bool}) -> {Cd.Step.split(q, y, d, xs, kf) == Cd.Step.stuck{} : Cd.Step}:
  match y:
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      Empty.absurd({Cd.Step.split(q, y, d, xs, kf) == Cd.Step.stuck{} : Cd.Step}, {(%h : {\{False: Empty; \{True: Unit; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def unpair.none(y: Cd.Val, -d: Cd.Code, -xs: Cd.Val, -kf: List<&2, Cd.Frame>, h: {R.K.is_pair(y) == False{} : Bool}) -> {Cd.Step.unpair(y, d, xs, kf) == Cd.Step.stuck{} : Cd.Step}:
  match y:
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      Empty.absurd({Cd.Step.unpair(y, d, xs, kf) == Cd.Step.stuck{} : Cd.Step}, {(%h : {\{False: Empty; \{True: Unit; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

# Pairs
# -----

# the value u is a pair in two cells, or it is a constructor: then a label comes first. w:
# its two components
def Stored(-u: Fl.Val, w: Maybe<&2, Fl.Two>) -> Data:
  match w:
    case Some{Fl.Two{_, a, _}}:
      N.Alt({Fl.Val.pair(u) == w : Maybe<&2, Fl.Two>}, R.P2({Fl.Val.pair(u) == None{} : Maybe<&2, Fl.Two>}, Sigma<&2, &2, List<&2, Word(8n)>, k => {a == Fl.Val.lab{k} : Fl.Val}>))
    case None{}:
      {Fl.Val.pair(u) == w : Maybe<&2, Fl.Two>}

def stored.view(m: Maybe<&2, Fl.View>, -u: Fl.Val, e: {Fl.Val.pair(u) == None{} : Maybe<&2, Fl.Two>}) -> Stored(u, Fl.View.two(m)):
  match m:
    case Some{Fl.View{+k, _}}:
      (False{}, (e, (k, {==})))
    case None{}:
      e

def stored(u: Fl.Val) -> Stored(u, Fl.Val.two(u)):
  match u:
    case Fl.Val.tup{_, _, _}:
      (True{}, {==})
    case Fl.Val.lab{+k}:
      stored.view(Fl.Val.view(u), u, {==})
    case Fl.Val.rfl{}:
      stored.view(Fl.Val.view(u), u, {==})
    case Fl.Val.opq{}:
      stored.view(Fl.Val.view(u), u, {==})
    case Fl.Val.ctor{+k, +vs}:
      stored.view(Fl.Val.view(u), u, {==})
    case Fl.Val.nat{+n}:
      stored.view(Fl.Val.view(u), u, {==})
    case Fl.Val.u32{+x}:
      stored.view(Fl.Val.view(u), u, {==})
    case Fl.Val.word{+n, +w}:
      stored.view(Fl.Val.view(u), u, {==})
    case Fl.Val.odd{+k}:
      stored.view(Fl.Val.view(u), u, {==})
    case Fl.Val.fun{+f, +vs}:
      stored.view(Fl.Val.view(u), u, {==})
    case Fl.Val.exp{+f, +vs}:
      stored.view(Fl.Val.view(u), u, {==})
    case Fl.Val.nil{}:
      stored.view(Fl.Val.view(u), u, {==})
    case Fl.Val.con{+a, +b}:
      stored.view(Fl.Val.view(u), u, {==})

# the two components are values of terms
def comps(+E: D.Env, +u: Fl.Val, +q: Bk.Quan, +y: Cd.Val, +z: Cd.Val, d: R.Is(D.Val.den(E, u), Cd.Val.tup{q, y, z})) -> R.P2(Bi.IsTerm(y), Bi.IsTerm(z)):
  +h = {V.val.clean(E, u, Cd.Val.tup{q, y, z}, d, {==}) : R.True(Bool.and(Ks.Val.is_clean(y), Ks.Val.is_clean(z)))}
  (Lo.clean.term(y, Tk.and.l(Ks.Val.is_clean(y), Ks.Val.is_clean(z), h)), Lo.clean.term(z, Tk.and.r(Ks.Val.is_clean(y), Ks.Val.is_clean(z), h)))

# the block has the two values a and b more: that of a term, and one of the level l2
def two.are(+ls: List<&2, Ps.Lv>, +l2: Ps.Lv, +xs: Cd.Val, +y: Cd.Val, +z: Cd.Val, -E: D.Env, +env: Fl.Val, +a: Fl.Val, +b: Fl.Val, +n: Nat, +s: {Fl.Val.length(env) == n : Nat}, h: Re.Lvs.are(ls, E, env, xs), d: R.Is(D.Val.den(E, a), y), t: Bi.IsTerm(y),
  i2: Re.Lv.is(l2, E, Fl.Val.snoc(Fl.Val.snoc(env, a), b), z)) -> Re.Lvs.are(Ps.Lvs.append(ls, [Ps.Lv.term{Fl.Atom.loc{n}}, l2]), E, Fl.Val.snoc(Fl.Val.snoc(env, a), b), Cd.Val.append(xs, Cd.Val.con{y, Cd.Val.con{z, Cd.Val.nil{}}})):
  +e1 = {Fl.Val.snoc(env, a) : Fl.Val}
  +e2 = {Fl.Val.snoc(e1, b) : Fl.Val}
  Se.append.are(ls, [Ps.Lv.term{Fl.Atom.loc{n}}, l2], xs, Cd.Val.con{y, Cd.Val.con{z, Cd.Val.nil{}}}, E, e2, Se.levels.more(ls, E, env, e2, xs, Op.more.trans(env, e1, e2, Tk.snoc.more(env, a), Tk.snoc.more(e1, b)), h),
    ((Se.at.more(Fl.Atom.loc{n}, E, e1, e2, y, Tk.snoc.more(e1, b), Op.last.is(env, a, n, E, y, s, d)), t), (i2, Unit{})))

def two.length(+env: Fl.Val, +a: Fl.Val, +b: Fl.Val, +n: Nat, s: {Fl.Val.length(env) == n : Nat}) -> {Fl.Val.length(Fl.Val.snoc(Fl.Val.snoc(env, a), b)) == 2n+n : Nat}:
  Op.last.length(Fl.Val.snoc(env, a), b, 1n+n, Op.last.length(env, a, n, s))

# the atom is a value of the block, no constant
def Loc(a: Fl.Atom) -> Data:
  match a:
    case Fl.Atom.loc{_}:
      Unit
    case Fl.Atom.imm{_}:
      Empty

# K is stuck at a constant that it wants to take apart
def imm.none(+E: D.Env, +v: Fl.Val, +y: Cd.Val, i: Re.At.is(Fl.Atom.imm{v}, E, Fl.Val.nil{}, y)) -> {R.K.is_pair(y) == False{} : Bool}:
  match i:
    case Tuple{d, p}:
      (%plain.two(v, p) : V.Two.is(_, E, y); V.val.two(E, v, y, V.val.imm(E, v, y, d)))

# Splits
# ------
#
# Flat's code for a split is one of two instructions (Fa.Split.code): c2 comes after it.

def last.at(+env: Fl.Val, +v: Fl.Val, -n: Nat, s: {Fl.Val.length(env) == n : Nat}) -> {Fl.Val.at(Fl.Val.snoc(env, v), n) == Some{v} : Maybe<&2, Fl.Val>}:
  %s : {Fl.Val.at(Fl.Val.snoc(env, v), _) == Some{v} : Maybe<&2, Fl.Val>}
  Two.last.at(env, v)

def pair.none(w: Maybe<&2, Fl.Two>, +q0: Bool, -u: Fl.Val, -c2: Fl.Code, -env: Fl.Val, -fs: List<&2, Fl.Frame>, o: Stored(u, w), e: {Fl.Step.split(q0, w, c2, env, fs) == Fl.Step.stuck{} : Fl.Step}) -> {Fl.Step.split(q0, Fl.Val.pair(u), c2, env, fs) == Fl.Step.stuck{} : Fl.Step}:
  match w o:
    case None{} o0:
      %Equal.sym(Maybe<&2, Fl.Two>, Fl.Val.pair(u), w, o0) : {Fl.Step.split(q0, _, c2, env, fs) == Fl.Step.stuck{} : Fl.Step}
      {==}
    case Some{Fl.Two{+q1, +a, +b}} Tuple{True{}, o1}:
      %Equal.sym(Maybe<&2, Fl.Two>, Fl.Val.pair(u), w, o1) : {Fl.Step.split(q0, _, c2, env, fs) == Fl.Step.stuck{} : Fl.Step}
      e
    case Some{Fl.Two{_, _, _}} Tuple{False{}, Tuple{o1, _}}:
      %Equal.sym(Maybe<&2, Fl.Two>, Fl.Val.pair(u), None{}, o1) : {Fl.Step.split(q0, _, c2, env, fs) == Fl.Step.stuck{} : Fl.Step}
      {==}

# the block is stuck, as K is
def split.stops(cells: Bool, +q0: Bool, +i: Nat, +c2: Fl.Code, -p: Fs.Prog, +x: R.Cx, -n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +u: Fl.Val, +e2: {Fl.Atom.val(env, Fl.Atom.loc{i}) == Some{u} : Maybe<&2, Fl.Val>}, +tu: R.True(Fl.Val.is_term(u)),
  +eb: {Fl.Step.split(q0, Fl.Val.two(u), c2, env, fs) == Fl.Step.stuck{} : Fl.Step}, +st: R.Stuck(x)) -> N.Runs(p, x, n0, q, Fl.State{Fa.Split.code.if(cells, q0, Fl.Atom.loc{i}, c2), env, fs}):
  match cells:
    case True{}:
      Kt.end(p, x, n0, q, Fl.State{Fl.Code.pair{q0, Fl.Atom.loc{i}, c2}, env, fs}, (Equal.trans(Fl.Step, Fl.State.step(Nil{}, Fl.State{Fl.Code.pair{q0, Fl.Atom.loc{i}, c2}, env, fs}), Fl.Step.split(q0, Fl.Val.pair(u), c2, env, fs), Fl.Step.stuck{},
        pair.step(q0, Fl.Atom.loc{i}, c2, env, fs, Nil{}, u, e2, tu), pair.none(Fl.Val.two(u), q0, u, c2, env, fs, stored(u), eb)), st))
    case False{}:
      Kt.end(p, x, n0, q, Fl.State{Fl.Code.split{q0, Fl.Atom.loc{i}, c2}, env, fs}, (Equal.trans(Fl.Step, Fl.State.step(Nil{}, Fl.State{Fl.Code.split{q0, Fl.Atom.loc{i}, c2}, env, fs}), Fl.Step.split(q0, Fl.Val.two(u), c2, env, fs), Fl.Step.stuck{},
        split.step(q0, Fl.Atom.loc{i}, c2, env, fs, Nil{}, u, e2, tu), eb), st))

def quan.is(+a: Bool, +b: Bool, -v: Bool, e: {Cd.Bool.is_eq(a, b) == v : Bool}) -> {Nt.Bool.is_eq(a, b) == v : Bool}:
  Equal.trans(Bool, Nt.Bool.is_eq(a, b), Cd.Bool.is_eq(a, b), v, By.bool(a, a2 => {Nt.Bool.is_eq(a2, b) == Cd.Bool.is_eq(a2, b) : Bool}, By.bool(b, b2 => {Nt.Bool.is_eq(True{}, b2) == Cd.Bool.is_eq(True{}, b2) : Bool}, {==}, {==}), By.bool(b, b2 => {Nt.Bool.is_eq(False{}, b2) == Cd.Bool.is_eq(False{}, b2) : Bool}, {==}, {==})), e)

# LEMMA
def split.right(+q0: Bool, +a: Cd.Atom, +d: Cd.Code, +c2: Fl.Code, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, -g: Bool, +ka: R.True(K.Sh.is_term(K.Atom.sh(a, R.Cx.defs(x), Re.Lvs.shs(ls)))), +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>,
  hr: C.Here(Cd.Code.split{q0, a, d}, ls, n, g, x, n0, env, fs), k: @lo: Loc(C.Atom.at(ls, a)) -> @+env2: Fl.Val -> @here: C.Here(d, Ps.Lvs.append(ls, Ps.Lvs.terms(2n, n)), 2n+n, g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{c2, env2, fs})) ->
  N.Runs(p, x, n0, q, Fl.State{C.Apart.code(C.Atom.at(ls, a), z => Fa.Code.with(c2, c => Fa.Split.code(q0, C.Atom.at(ls, a), n, c))), env, fs}):
  En.here.use(Cd.Code.split{q0, a, d}, ls, n, g, x, n0, env, fs, N.Runs(p, x, n0, q, Fl.State{C.Apart.code(C.Atom.at(ls, a), z => Fa.Code.with(c2, c => Fa.Split.code(q0, C.Atom.at(ls, a), n, c))), env, fs}), hr, +m => +xs => +kf => l => +e => i => +s => b0 =>
    Bi.term.use(Cd.Atom.val(R.Cx.defs(x), xs, a), C.Atom.at(ls, a), R.Cx.env(x), env, N.Runs(p, x, n0, q, Fl.State{C.Apart.code(C.Atom.at(ls, a), z => Fa.Code.with(c2, c => Fa.Split.code(q0, C.Atom.at(ls, a), n, c))), env, fs}), Se.atom.term(a, ls, xs, R.Cx.env(x), env, i, ka), +y => +e1 => i1 => t1 =>
      {\{Fl.Atom.loc: +j => i12 => k4 => {\{Tuple: +u => \{Tuple: +e2 => \{Tuple: +d1 => +tu => {\{Some: \{Fl.Two: +q1 => +a1 => +b1 => +ew3 => \{Tuple: +y1 => \{Tuple: +z1 => \{Tuple: da => \{Tuple: db => +ey => (+cs = {comps(R.Cx.env(x), u, q1, y1, z1, (%ey : R.Is(D.Val.den(R.Cx.env(x), u), _); d1)) : R.P2(Bi.IsTerm(y1), Bi.IsTerm(z1))}; By.bool.of(Cd.Bool.is_eq(q0, Cd.Quan.is_dead(q1)), b => N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(c2, c3 => Fa.Split.code(q0, Fl.Atom.loc{j}, n, c3)), env, fs}), +eb => (+env23 = {Fl.Val.snoc(Fl.Val.snoc(env, a1), b1) : Fl.Val}; +xs2 = {Cd.Val.append(xs, Cd.Val.con{y1, Cd.Val.con{z1, Cd.Val.nil{}}}) : Cd.Val}; +h3 = {k4(Unit{})(env23)(Bi.here.next(d, Ps.Lvs.append(ls, Ps.Lvs.terms(2n, n)), 2n+n, g, x, n0, env23, fs, m, Cd.State{Cd.Code.split{q0, a, d}, xs, kf}, xs2, kf, l, e, Equal.trans(Cd.Step, Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.split{q0, a, d}, xs, kf}), Cd.Step.split(q0, Cd.Val.tup{q1, y1, z1}, d, xs, kf), Cd.Step.next{Cd.State{d, xs2, kf}}, (%ey : {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.split{q0, a, d}, xs, kf}) == Cd.Step.split(q0, _, d, xs, kf) : Cd.Step}; (Equal.cong(Maybe<&2, Cd.Val>, Cd.Step, z4 => Cd.Step.with(z4, w3 => Cd.Step.split(q0, w3, d, xs, kf)), Cd.Atom.val(R.Cx.defs(x), xs, a), Some{y}, e1) : {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.split{q0, a, d}, xs, kf}) == Cd.Step.split(q0, y, d, xs, kf) : Cd.Step})), (%Equal.sym(Bool, Cd.Bool.is_eq(q0, Cd.Quan.is_dead(q1)), True{}, eb) : {Cd.Step.if(_, Cd.State{d, Cd.Val.snoc(Cd.Val.snoc(xs, y1), z1), kf}) == Cd.Step.next{Cd.State{d, xs2, kf}} : Cd.Step}; Equal.cong(Cd.Val, Cd.Step, z3 => Cd.Step.next{Cd.State{d, z3, kf}}, Cd.Val.snoc(Cd.Val.snoc(xs, y1), z1), xs2, two.eq(xs, y1, z1)))), two.are(ls, Ps.Lv.term{Fl.Atom.loc{1n+n}}, xs, y1, z1, R.Cx.env(x), env, a1, b1, n, s, i, da, Tk.fst(Bi.IsTerm(y1), Bi.IsTerm(z1), cs), (Op.last.is(Fl.Val.snoc(env, a1), b1, 1n+n, R.Cx.env(x), z1, Op.last.length(env, a1, n, s), db), Tk.snd(Bi.IsTerm(y1), Bi.IsTerm(z1), cs))), two.length(env, a1, b1, n, s), b0)) : N.Runs(p, x, n0, q, Fl.State{c2, env23, fs})}; Sk.with.runs(c2, c3 => Fa.Split.code(q0, Fl.Atom.loc{j}, n, c3), p, x, n0, q, env, fs, env23, fs, h3, By.bool.of(Fa.Code.needs_pair(c2, n, 8n), cells => N.Runs(p, x, n0, q, Fl.State{Fa.Split.code.if(cells, q0, Fl.Atom.loc{j}, c2), env, fs}), +ew2 => {\{Tuple: \{True: e4 => (+env24 = {Fl.Val.snoc(Fl.Val.snoc(env, a1), b1) : Fl.Val}; Sk.quiet(p, x, n0, q, Fl.State{Fl.Code.pair{q0, Fl.Atom.loc{j}, c2}, env, fs}, Fl.State{c2, env24, fs}, Equal.trans(Fl.Step, Fl.State.step(Fs.Prog.blocks(p), Fl.State{Fl.Code.pair{q0, Fl.Atom.loc{j}, c2}, env, fs}), Fl.Step.split(q0, Fl.Val.pair(u), c2, env, fs), Fl.Step.next{Fl.State{c2, env24, fs}}, pair.step(q0, Fl.Atom.loc{j}, c2, env, fs, Fs.Prog.blocks(p), u, e2, tu), (%Equal.sym(Maybe<&2, Fl.Two>, Fl.Val.pair(u), Some{Fl.Two{q1, a1, b1}}, e4) : {Fl.Step.split(q0, _, c2, env, fs) == Fl.Step.next{Fl.State{c2, env24, fs}} : Fl.Step}; (%Equal.sym(Bool, Nt.Bool.is_eq(q0, Cd.Quan.is_dead(q1)), True{}, quan.is(q0, Cd.Quan.is_dead(q1), True{}, eb)) : {Fl.Step.if(_, Fl.State{c2, env24, fs}) == Fl.Step.next{Fl.State{c2, env24, fs}} : Fl.Step}; {==}))), {==}, h3)); \{False: \{Tuple: e4 => l3 => Kt.end(p, x, n0, q, Fl.State{Fl.Code.pair{q0, Fl.Atom.loc{j}, c2}, env, fs}, (Equal.trans(Fl.Step, Fl.State.step(Nil{}, Fl.State{Fl.Code.pair{q0, Fl.Atom.loc{j}, c2}, env, fs}), Fl.Step.split(q0, Fl.Val.pair(u), c2, env, fs), Fl.Step.stuck{}, pair.step(q0, Fl.Atom.loc{j}, c2, env, fs, Nil{}, u, e2, tu), Equal.cong(Maybe<&2, Fl.Two>, Fl.Step, z2 => Fl.Step.split(q0, z2, c2, env, fs), Fl.Val.pair(u), None{}, e4)), {\{Tuple: +k3 => ek => \{Tuple: +j2 => \{Tuple: +e3 => \{Tuple: r => \{Tuple: _ => g2 => Ne.needs.stuck(c2, j2, 8n, n, Fs.Prog.blocks(p), Fl.Val.snoc(Fl.Val.snoc(env, a1), b1), fs, x, n0, q, k3, e3, (%ek : {Fl.Val.at(Fl.Val.snoc(Fl.Val.snoc(env, a1), b1), n) == Some{_} : Maybe<&2, Fl.Val>}; Tk.at.grow(Fl.Val.snoc(env, a1), Fl.Val.snoc(Fl.Val.snoc(env, a1), b1), n, a1, Tk.snoc.more(Fl.Val.snoc(env, a1), b1), last.at(env, a1, n, s))), ew2, r, g2); \{}}; \{}}; \{}}; \{}}; \{}} : @l2: Sigma<&2, &2, List<&2, Word(8n)>, k2 => {a1 == Fl.Val.lab{k2} : Fl.Val}> -> @h2: N.Runs(p, x, n0, q, Fl.State{c2, Fl.Val.snoc(Fl.Val.snoc(env, a1), b1), fs}) -> R.Stuck(x)}(l3, h3))); \{}}; \{}}}; \{}} : @o2: Stored(u, Some{Fl.Two{q1, a1, b1}}) -> N.Runs(p, x, n0, q, Fl.State{Fl.Code.pair{q0, Fl.Atom.loc{j}, c2}, env, fs})}((%ew3 : Stored(u, _); stored(u))), +ew2 => (+env22 = {Fl.Val.snoc(Fl.Val.snoc(env, a1), b1) : Fl.Val}; Sk.quiet(p, x, n0, q, Fl.State{Fl.Code.split{q0, Fl.Atom.loc{j}, c2}, env, fs}, Fl.State{c2, env22, fs}, Equal.trans(Fl.Step, Fl.State.step(Fs.Prog.blocks(p), Fl.State{Fl.Code.split{q0, Fl.Atom.loc{j}, c2}, env, fs}), Fl.Step.split(q0, Fl.Val.two(u), c2, env, fs), Fl.Step.next{Fl.State{c2, env22, fs}}, split.step(q0, Fl.Atom.loc{j}, c2, env, fs, Fs.Prog.blocks(p), u, e2, tu), (%Equal.sym(Maybe<&2, Fl.Two>, Fl.Val.two(u), Some{Fl.Two{q1, a1, b1}}, ew3) : {Fl.Step.split(q0, _, c2, env, fs) == Fl.Step.next{Fl.State{c2, env22, fs}} : Fl.Step}; (%Equal.sym(Bool, Nt.Bool.is_eq(q0, Cd.Quan.is_dead(q1)), True{}, quan.is(q0, Cd.Quan.is_dead(q1), True{}, eb)) : {Fl.Step.if(_, Fl.State{c2, env22, fs}) == Fl.Step.next{Fl.State{c2, env22, fs}} : Fl.Step}; {==}))), {==}, h3))))), +eb => (+stk2 = {Sk.stuck.now(x, m, Cd.State{Cd.Code.split{q0, a, d}, xs, kf}, e, Equal.trans(Cd.Step, Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.split{q0, a, d}, xs, kf}), Cd.Step.split(q0, Cd.Val.tup{q1, y1, z1}, d, xs, kf), Cd.Step.stuck{}, (%ey : {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.split{q0, a, d}, xs, kf}) == Cd.Step.split(q0, _, d, xs, kf) : Cd.Step}; (Equal.cong(Maybe<&2, Cd.Val>, Cd.Step, z4 => Cd.Step.with(z4, w3 => Cd.Step.split(q0, w3, d, xs, kf)), Cd.Atom.val(R.Cx.defs(x), xs, a), Some{y}, e1) : {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.split{q0, a, d}, xs, kf}) == Cd.Step.split(q0, y, d, xs, kf) : Cd.Step})), (%Equal.sym(Bool, Cd.Bool.is_eq(q0, Cd.Quan.is_dead(q1)), False{}, eb) : {Cd.Step.if(_, Cd.State{d, Cd.Val.snoc(Cd.Val.snoc(xs, y1), z1), kf}) == Cd.Step.stuck{} : Cd.Step}; {==}))) : R.Stuck(x)}; Sk.with.stuck(c2, c3 => Fa.Split.code(q0, Fl.Atom.loc{j}, n, c3), p, x, n0, q, env, fs, stk2, split.stops(Fa.Code.needs_pair(c2, n, 8n), q0, j, c2, p, x, n0, q, env, fs, u, e2, tu, (%Equal.sym(Maybe<&2, Fl.Two>, Fl.Val.two(u), Some{Fl.Two{q1, a1, b1}}, ew3) : {Fl.Step.split(q0, _, c2, env, fs) == Fl.Step.stuck{} : Fl.Step}; (%Equal.sym(Bool, Nt.Bool.is_eq(q0, Cd.Quan.is_dead(q1)), False{}, quan.is(q0, Cd.Quan.is_dead(q1), False{}, eb)) : {Fl.Step.if(_, Fl.State{c2, Fl.Val.snoc(Fl.Val.snoc(env, a1), b1), fs}) == Fl.Step.stuck{} : Fl.Step}; {==})), stk2))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{None: +ew3 => no => (+stk = {Sk.stuck.now(x, m, Cd.State{Cd.Code.split{q0, a, d}, xs, kf}, e, Equal.trans(Cd.Step, Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.split{q0, a, d}, xs, kf}), Cd.Step.split(q0, y, d, xs, kf), Cd.Step.stuck{}, (Equal.cong(Maybe<&2, Cd.Val>, Cd.Step, z4 => Cd.Step.with(z4, w3 => Cd.Step.split(q0, w3, d, xs, kf)), Cd.Atom.val(R.Cx.defs(x), xs, a), Some{y}, e1) : {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.split{q0, a, d}, xs, kf}) == Cd.Step.split(q0, y, d, xs, kf) : Cd.Step}), split.none(q0, y, d, xs, kf, no))) : R.Stuck(x)}; Sk.with.stuck(c2, c4 => Fa.Split.code(q0, Fl.Atom.loc{j}, n, c4), p, x, n0, q, env, fs, stk, split.stops(Fa.Code.needs_pair(c2, n, 8n), q0, j, c2, p, x, n0, q, env, fs, u, e2, tu, (%Equal.sym(Maybe<&2, Fl.Two>, Fl.Val.two(u), None{}, ew3) : {Fl.Step.split(q0, _, c2, env, fs) == Fl.Step.stuck{} : Fl.Step}; {==}), stk))); \{}}} : @w2: Maybe<&2, Fl.Two> -> @+ew3: {Fl.Val.two(u) == w2 : Maybe<&2, Fl.Two>} -> @h4: V.Two.is(w2, R.Cx.env(x), y) -> N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(c2, c5 => Fa.Split.code(q0, Fl.Atom.loc{j}, n, c5)), env, fs})}(Fl.Val.two(u), {==}, V.val.two(R.Cx.env(x), u, y, d1)); \{}}; \{}}; \{}} : @h5: Sigma<&2, &2, Fl.Val, u2 => R.P3({Fl.Atom.val(env, Fl.Atom.loc{j}) == Some{u2} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(R.Cx.env(x), u2), y), R.True(Fl.Val.is_term(u2)))> -> N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(c2, c7 => Fa.Split.code(q0, Fl.Atom.loc{j}, n, c7)), env, fs})}(Op.term.val(Fl.Atom.loc{j}, R.Cx.env(x), env, y, i12, t1)); \{Fl.Atom.imm: +v => i12 => k4 => Sk.stuck.runs(p, x, n0, q, env, fs, Sk.stuck.now(x, m, Cd.State{Cd.Code.split{q0, a, d}, xs, kf}, e, Equal.trans(Cd.Step, Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.split{q0, a, d}, xs, kf}), Cd.Step.split(q0, y, d, xs, kf), Cd.Step.stuck{}, Equal.cong(Maybe<&2, Cd.Val>, Cd.Step, z5 => Cd.Step.with(z5, w => Cd.Step.split(q0, w, d, xs, kf)), Cd.Atom.val(R.Cx.defs(x), xs, a), Some{y}, e1), split.none(q0, y, d, xs, kf, imm.none(R.Cx.env(x), v, y, i12))))); \{}}} : @at2: Fl.Atom -> @i12: Re.At.is(at2, R.Cx.env(x), env, y) -> @k4: (@lo2: Loc(at2) -> @+env25: Fl.Val -> @here2: C.Here(d, Ps.Lvs.append(ls, Ps.Lvs.terms(2n, n)), 2n+n, g, x, n0, env25, fs) -> N.Runs(p, x, n0, q, Fl.State{c2, env25, fs})) -> N.Runs(p, x, n0, q, Fl.State{C.Apart.code(at2, z6 => Fa.Code.with(c2, c8 => Fa.Split.code(q0, at2, n, c8))), env, fs})}(C.Atom.at(ls, a), i1, k)))

# LEMMA
def unpair.right(+a: Cd.Atom, +d: Cd.Code, +c2: Fl.Code, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, -g: Bool, +ka: R.True(K.Sh.is_term(K.Atom.sh(a, R.Cx.defs(x), Re.Lvs.shs(ls)))), +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>,
  hr: C.Here(Cd.Code.unpair{a, d}, ls, n, g, x, n0, env, fs), k: @lo: Loc(C.Atom.at(ls, a)) -> @+env2: Fl.Val -> @here: C.Here(d, Ps.Lvs.append(ls, Ps.Lvs.terms(3n, n)), 3n+n, g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{c2, env2, fs})) ->
  N.Runs(p, x, n0, q, Fl.State{C.Apart.code(C.Atom.at(ls, a), z => Fa.Code.with(c2, c => Fl.Code.unpair{C.Atom.at(ls, a), c})), env, fs}):
  En.here.use(Cd.Code.unpair{a, d}, ls, n, g, x, n0, env, fs, N.Runs(p, x, n0, q, Fl.State{C.Apart.code(C.Atom.at(ls, a), z => Fa.Code.with(c2, c => Fl.Code.unpair{C.Atom.at(ls, a), c})), env, fs}), hr, +m => +xs => +kf => l => +e => i => +s => b0 =>
    Bi.term.use(Cd.Atom.val(R.Cx.defs(x), xs, a), C.Atom.at(ls, a), R.Cx.env(x), env, N.Runs(p, x, n0, q, Fl.State{C.Apart.code(C.Atom.at(ls, a), z => Fa.Code.with(c2, c => Fl.Code.unpair{C.Atom.at(ls, a), c})), env, fs}), Se.atom.term(a, ls, xs, R.Cx.env(x), env, i, ka), +y => +e1 => i1 => t1 =>
      {\{Fl.Atom.loc: +j => i12 => k2 => {\{Tuple: +u => \{Tuple: +e2 => \{Tuple: +d1 => +tu => {\{Some: \{Fl.Two: +q1 => +a1 => +b1 => +ew2 => \{Tuple: +y1 => \{Tuple: +z1 => \{Tuple: da => \{Tuple: db => +ey => (+cs = {comps(R.Cx.env(x), u, q1, y1, z1, (%ey : R.Is(D.Val.den(R.Cx.env(x), u), _); d1)) : R.P2(Bi.IsTerm(y1), Bi.IsTerm(z1))}; +k1 = {Cd.Name.quan(Cd.Quan.is_dead(q1)) : List<&2, Word(8n)>}; +env22 = {Fl.Val.snoc(Fl.Val.snoc(Fl.Val.snoc(env, Fl.Val.lab{k1}), a1), b1) : Fl.Val}; +xs2 = {Cd.Val.append(xs, Cd.Val.con{Cd.Val.lab{k1}, Cd.Val.con{y1, Cd.Val.con{z1, Cd.Val.nil{}}}}) : Cd.Val}; +h2 = {k2(Unit{})(env22)(Bi.here.next(d, Ps.Lvs.append(ls, Ps.Lvs.terms(3n, n)), 3n+n, g, x, n0, env22, fs, m, Cd.State{Cd.Code.unpair{a, d}, xs, kf}, xs2, kf, l, e, Equal.trans(Cd.Step, Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.unpair{a, d}, xs, kf}), Cd.Step.unpair(Cd.Val.tup{q1, y1, z1}, d, xs, kf), Cd.Step.next{Cd.State{d, xs2, kf}}, (%ey : {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.unpair{a, d}, xs, kf}) == Cd.Step.unpair(_, d, xs, kf) : Cd.Step}; (Equal.cong(Maybe<&2, Cd.Val>, Cd.Step, z4 => Cd.Step.with(z4, w3 => Cd.Step.unpair(w3, d, xs, kf)), Cd.Atom.val(R.Cx.defs(x), xs, a), Some{y}, e1) : {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.unpair{a, d}, xs, kf}) == Cd.Step.unpair(y, d, xs, kf) : Cd.Step})), Equal.cong(Cd.Val, Cd.Step, z2 => Cd.Step.next{Cd.State{d, z2, kf}}, Cd.Val.snoc(Cd.Val.snoc(Cd.Val.snoc(xs, Cd.Val.lab{k1}), y1), z1), xs2, three.eq(xs, Cd.Val.lab{k1}, y1, z1))), (+e12 = {Fl.Val.snoc(env, Fl.Val.lab{k1}) : Fl.Val}; +e22 = {Fl.Val.snoc(e12, a1) : Fl.Val}; +e3 = {Fl.Val.snoc(e22, b1) : Fl.Val}; +m1 = {Op.more.trans(e12, e22, e3, Tk.snoc.more(e12, a1), Tk.snoc.more(e22, b1)) : Tk.More(e12, e3)}; +s1 = {Op.last.length(env, Fl.Val.lab{k1}, n, s) : {Fl.Val.length(e12) == 1n+n : Nat}}; Se.append.are(ls, Ps.Lvs.terms(3n, n), xs, Cd.Val.con{Cd.Val.lab{k1}, Cd.Val.con{y1, Cd.Val.con{z1, Cd.Val.nil{}}}}, R.Cx.env(x), e3, Se.levels.more(ls, R.Cx.env(x), env, e3, xs, Op.more.trans(env, e12, e3, Tk.snoc.more(env, Fl.Val.lab{k1}), m1), i), ((Se.at.more(Fl.Atom.loc{n}, R.Cx.env(x), e12, e3, Cd.Val.lab{k1}, m1, Op.last.is(env, Fl.Val.lab{k1}, n, R.Cx.env(x), Cd.Val.lab{k1}, s, {==})), {==}), ((Se.at.more(Fl.Atom.loc{1n+n}, R.Cx.env(x), e22, e3, y1, Tk.snoc.more(e22, b1), Op.last.is(e12, a1, 1n+n, R.Cx.env(x), y1, s1, da)), Tk.fst(Bi.IsTerm(y1), Bi.IsTerm(z1), cs)), ((Op.last.is(e22, b1, 2n+n, R.Cx.env(x), z1, Op.last.length(e12, a1, 1n+n, s1), db), Tk.snd(Bi.IsTerm(y1), Bi.IsTerm(z1), cs)), Unit{}))))), two.length(Fl.Val.snoc(env, Fl.Val.lab{k1}), a1, b1, 1n+n, Op.last.length(env, Fl.Val.lab{k1}, n, s)), b0)) : N.Runs(p, x, n0, q, Fl.State{c2, env22, fs})}; Sk.with.runs(c2, c3 => Fl.Code.unpair{Fl.Atom.loc{j}, c3}, p, x, n0, q, env, fs, env22, fs, h2, Sk.quiet(p, x, n0, q, Fl.State{Fl.Code.unpair{Fl.Atom.loc{j}, c2}, env, fs}, Fl.State{c2, env22, fs}, Equal.trans(Fl.Step, Fl.State.step(Fs.Prog.blocks(p), Fl.State{Fl.Code.unpair{Fl.Atom.loc{j}, c2}, env, fs}), Fl.Step.unpair(Fl.Val.two(u), c2, env, fs), Fl.Step.next{Fl.State{c2, env22, fs}}, unpair.step(Fl.Atom.loc{j}, c2, env, fs, Fs.Prog.blocks(p), u, e2, tu), Equal.cong(Maybe<&2, Fl.Two>, Fl.Step, z2 => Fl.Step.unpair(z2, c2, env, fs), Fl.Val.two(u), Some{Fl.Two{q1, a1, b1}}, ew2)), {==}, h2))); \{}}; \{}}; \{}}; \{}}; \{}}; \{None: +ew2 => no => (+stk = {Sk.stuck.now(x, m, Cd.State{Cd.Code.unpair{a, d}, xs, kf}, e, Equal.trans(Cd.Step, Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.unpair{a, d}, xs, kf}), Cd.Step.unpair(y, d, xs, kf), Cd.Step.stuck{}, (Equal.cong(Maybe<&2, Cd.Val>, Cd.Step, z4 => Cd.Step.with(z4, w3 => Cd.Step.unpair(w3, d, xs, kf)), Cd.Atom.val(R.Cx.defs(x), xs, a), Some{y}, e1) : {Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.unpair{a, d}, xs, kf}) == Cd.Step.unpair(y, d, xs, kf) : Cd.Step}), unpair.none(y, d, xs, kf, no))) : R.Stuck(x)}; Sk.with.stuck(c2, c4 => Fl.Code.unpair{Fl.Atom.loc{j}, c4}, p, x, n0, q, env, fs, stk, Kt.end(p, x, n0, q, Fl.State{Fl.Code.unpair{Fl.Atom.loc{j}, c2}, env, fs}, (Equal.trans(Fl.Step, Fl.State.step(Nil{}, Fl.State{Fl.Code.unpair{Fl.Atom.loc{j}, c2}, env, fs}), Fl.Step.unpair(Fl.Val.two(u), c2, env, fs), Fl.Step.stuck{}, unpair.step(Fl.Atom.loc{j}, c2, env, fs, Nil{}, u, e2, tu), Equal.cong(Maybe<&2, Fl.Two>, Fl.Step, z3 => Fl.Step.unpair(z3, c2, env, fs), Fl.Val.two(u), None{}, ew2)), stk)))); \{}}} : @w2: Maybe<&2, Fl.Two> -> @+ew2: {Fl.Val.two(u) == w2 : Maybe<&2, Fl.Two>} -> @h3: V.Two.is(w2, R.Cx.env(x), y) -> N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(c2, c5 => Fl.Code.unpair{Fl.Atom.loc{j}, c5}), env, fs})}(Fl.Val.two(u), {==}, V.val.two(R.Cx.env(x), u, y, d1)); \{}}; \{}}; \{}} : @h4: Sigma<&2, &2, Fl.Val, u2 => R.P3({Fl.Atom.val(env, Fl.Atom.loc{j}) == Some{u2} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(R.Cx.env(x), u2), y), R.True(Fl.Val.is_term(u2)))> -> N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(c2, c7 => Fl.Code.unpair{Fl.Atom.loc{j}, c7}), env, fs})}(Op.term.val(Fl.Atom.loc{j}, R.Cx.env(x), env, y, i12, t1)); \{Fl.Atom.imm: +v => i12 => k2 => Sk.stuck.runs(p, x, n0, q, env, fs, Sk.stuck.now(x, m, Cd.State{Cd.Code.unpair{a, d}, xs, kf}, e, Equal.trans(Cd.Step, Cd.State.step(R.Cx.defs(x), Cd.State{Cd.Code.unpair{a, d}, xs, kf}), Cd.Step.unpair(y, d, xs, kf), Cd.Step.stuck{}, Equal.cong(Maybe<&2, Cd.Val>, Cd.Step, z5 => Cd.Step.with(z5, w => Cd.Step.unpair(w, d, xs, kf)), Cd.Atom.val(R.Cx.defs(x), xs, a), Some{y}, e1), unpair.none(y, d, xs, kf, imm.none(R.Cx.env(x), v, y, i12))))); \{}}} : @at2: Fl.Atom -> @i12: Re.At.is(at2, R.Cx.env(x), env, y) -> @k2: (@lo2: Loc(at2) -> @+env23: Fl.Val -> @here2: C.Here(d, Ps.Lvs.append(ls, Ps.Lvs.terms(3n, n)), 3n+n, g, x, n0, env23, fs) -> N.Runs(p, x, n0, q, Fl.State{c2, env23, fs})) -> N.Runs(p, x, n0, q, Fl.State{C.Apart.code(at2, z6 => Fa.Code.with(c2, c8 => Fl.Code.unpair{at2, c8})), env, fs})}(C.Atom.at(ls, a), i1, k)))
