# flat: the instructions that take a value apart
# ==============================================
#
# K goes on or is stuck, and the block too.

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/proofs/nodes3.bend as Nd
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
import ../../Drive/proofs/code_run.bend as Ru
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
    case Cd.Val.lab{k}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{q, a, b}:
      {==}
    case Cd.Val.fun{d, f, vs}:
      {==}
    case Cd.Val.exp{f1, vs1}:
      {==}
    case Cd.Val.pap{k1, d1, vs2}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{a1, b1}:
      %Equal.sym(Cd.Val, Cd.Val.snoc(Cd.Val.snoc(b1, y), z), Cd.Val.append(b1, Cd.Val.con{y, Cd.Val.con{z, Cd.Val.nil{}}}), two.eq(b1, y, z)) :
        {Cd.Val.con{a1, _} == Cd.Val.append(Cd.Val.con{a1, b1}, Cd.Val.con{y, Cd.Val.con{z, Cd.Val.nil{}}}) : Cd.Val}
      {==}

def three.eq(+xs: Cd.Val, +w: Cd.Val, +y: Cd.Val, +z: Cd.Val) -> {Cd.Val.snoc(Cd.Val.snoc(Cd.Val.snoc(xs, w), y), z) == Cd.Val.append(xs, Cd.Val.con{w, Cd.Val.con{y, Cd.Val.con{z, Cd.Val.nil{}}}}) : Cd.Val}:
  match xs:
    case Cd.Val.lab{k}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{q, a, b}:
      {==}
    case Cd.Val.fun{d, f, vs}:
      {==}
    case Cd.Val.exp{f1, vs1}:
      {==}
    case Cd.Val.pap{k1, d1, vs2}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{a1, b1}:
      %Equal.sym(Cd.Val, Cd.Val.snoc(Cd.Val.snoc(Cd.Val.snoc(b1, w), y), z), Cd.Val.append(b1, Cd.Val.con{w, Cd.Val.con{y, Cd.Val.con{z, Cd.Val.nil{}}}}), three.eq(b1, w, y, z)) :
        {Cd.Val.con{a1, _} == Cd.Val.append(Cd.Val.con{a1, b1}, Cd.Val.con{w, Cd.Val.con{y, Cd.Val.con{z, Cd.Val.nil{}}}}) : Cd.Val}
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
    case Fl.Val.tup{+q, +a, +b}:
      Tk.ff({Fl.Val.two(Fl.Val.tup{q, a, b}) == None{} : Maybe<&2, Fl.Two>}, h)
    case Fl.Val.ctor{+k, +vs}:
      Tk.ff({Fl.Val.two(Fl.Val.ctor{k, vs}) == None{} : Maybe<&2, Fl.Two>}, h)
    case Fl.Val.nat{+n}:
      Tk.ff({Fl.Val.two(Fl.Val.nat{n}) == None{} : Maybe<&2, Fl.Two>}, h)
    case Fl.Val.u32{+x}:
      Tk.ff({Fl.Val.two(Fl.Val.u32{x}) == None{} : Maybe<&2, Fl.Two>}, h)
    case Fl.Val.word{+n, +w}:
      Tk.ff({Fl.Val.two(Fl.Val.word{n, w}) == None{} : Maybe<&2, Fl.Two>}, h)
    case Fl.Val.odd{+k}:
      Tk.ff({Fl.Val.two(Fl.Val.odd{k}) == None{} : Maybe<&2, Fl.Two>}, h)
    case Fl.Val.con{+a, +b}:
      Tk.ff({Fl.Val.two(Fl.Val.con{a, b}) == None{} : Maybe<&2, Fl.Two>}, h)

# K is stuck where it wants a pair
def split.none(q: Bool, y: Cd.Val, -d: Cd.Code, -xs: Cd.Val, -kf: List<&2, Cd.Frame>, h: {R.K.is_pair(y) == False{} : Bool}) -> {Cd.Step.split(q, y, d, xs, kf) == Cd.Step.stuck{} : Cd.Step}:
  match y:
    case Cd.Val.lab{k}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{q1, a, b}:
      Empty.absurd({Cd.Step.split(q, Cd.Val.tup{q1, a, b}, d, xs, kf) == Cd.Step.stuck{} : Cd.Step}, {(%h : {\{False: Empty; \{True: Unit; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
    case Cd.Val.fun{d1, f, vs}:
      {==}
    case Cd.Val.exp{f1, vs1}:
      {==}
    case Cd.Val.pap{k1, d2, vs2}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{a1, b1}:
      {==}

def unpair.none(y: Cd.Val, -d: Cd.Code, -xs: Cd.Val, -kf: List<&2, Cd.Frame>, h: {R.K.is_pair(y) == False{} : Bool}) -> {Cd.Step.unpair(y, d, xs, kf) == Cd.Step.stuck{} : Cd.Step}:
  match y:
    case Cd.Val.lab{k}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{q, a, b}:
      Empty.absurd({Cd.Step.unpair(Cd.Val.tup{q, a, b}, d, xs, kf) == Cd.Step.stuck{} : Cd.Step}, {(%h : {\{False: Empty; \{True: Unit; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
    case Cd.Val.fun{d1, f, vs}:
      {==}
    case Cd.Val.exp{f1, vs1}:
      {==}
    case Cd.Val.pap{k1, d2, vs2}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{a1, b1}:
      {==}

# Pairs
# -----

# the value u is a pair in two cells, or it is a constructor: then a label comes first. w:
# its two components
def Stored(-u: Fl.Val, w: Maybe<&2, Fl.Two>) -> Data:
  match w:
    case Some{Fl.Two{q, a, b}}:
      N.Alt({Fl.Val.pair(u) == Some{Fl.Two{q, a, b}} : Maybe<&2, Fl.Two>}, R.P2({Fl.Val.pair(u) == None{} : Maybe<&2, Fl.Two>}, Sigma<&2, &2, List<&2, Word(8n)>, k => {a == Fl.Val.lab{k} : Fl.Val}>))
    case None{}:
      {Fl.Val.pair(u) == None{} : Maybe<&2, Fl.Two>}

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
      stored.view(Fl.Val.view(Fl.Val.lab{k}), Fl.Val.lab{k}, {==})
    case Fl.Val.rfl{}:
      stored.view(Fl.Val.view(Fl.Val.rfl{}), Fl.Val.rfl{}, {==})
    case Fl.Val.opq{}:
      stored.view(Fl.Val.view(Fl.Val.opq{}), Fl.Val.opq{}, {==})
    case Fl.Val.ctor{+k, +vs}:
      stored.view(Fl.Val.view(Fl.Val.ctor{k, vs}), Fl.Val.ctor{k, vs}, {==})
    case Fl.Val.nat{+n}:
      stored.view(Fl.Val.view(Fl.Val.nat{n}), Fl.Val.nat{n}, {==})
    case Fl.Val.u32{+x}:
      stored.view(Fl.Val.view(Fl.Val.u32{x}), Fl.Val.u32{x}, {==})
    case Fl.Val.word{+n, +w}:
      stored.view(Fl.Val.view(Fl.Val.word{n, w}), Fl.Val.word{n, w}, {==})
    case Fl.Val.odd{+k}:
      stored.view(Fl.Val.view(Fl.Val.odd{k}), Fl.Val.odd{k}, {==})
    case Fl.Val.fun{+f, +vs}:
      stored.view(Fl.Val.view(Fl.Val.fun{f, vs}), Fl.Val.fun{f, vs}, {==})
    case Fl.Val.exp{+f, +vs}:
      stored.view(Fl.Val.view(Fl.Val.exp{f, vs}), Fl.Val.exp{f, vs}, {==})
    case Fl.Val.nil{}:
      stored.view(Fl.Val.view(Fl.Val.nil{}), Fl.Val.nil{}, {==})
    case Fl.Val.con{+a, +b}:
      stored.view(Fl.Val.view(Fl.Val.con{a, b}), Fl.Val.con{a, b}, {==})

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
