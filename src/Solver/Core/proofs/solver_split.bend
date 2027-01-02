import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Shared/proofs/kit.bend as K
import ../solver_laws.bend as Sl
import ../proposal.bend as Pr
import ../shelf.bend as Sh
import ../solver.bend as V
import ../turns.bend as T
import ./solver_break.bend as Br
import ./solver_fuel.bend as Fu
import ./solver_grow.bend as G
import ./solver_turns.bend as Tu
import ../../../Shared/proofs/split.bend as By
import ./solver_seen.bend as Ssolver
import ./terms.bend as Te

# A turn of the search that is paid in two parts
# ==============================================

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Turns() -> Data:
  List<&2, V.Turn>

def Asks() -> Data:
  List<&2, List<&2, List<&2, Word(8n)>>>

# The turns of the questions
# --------------------------

def drop_twice(ts: Turns(), +ks: Names()) -> {T.Turns.drop(T.Turns.drop(ts, ks), ks) == T.Turns.drop(ts, ks) : Turns()}:
  match ts:
    case Nil{}:
      {==}
    case Con{+u, +rest}:
      -t1 = T.Turns.drop(rest, ks)
      By.bool.of(Te.same.ks(u, ks), b => {T.Turns.drop(T.Turns.drop.if(b, u, t1), ks) == T.Turns.drop.if(b, u, t1) : Turns()}, e => drop_twice(rest, ks), e => (%Equal.sym(Bool, Te.same.ks(u, ks), False{}, e) : {T.Turns.drop.if(_, u, T.Turns.drop(t1, ks)) == Con{u, t1} : Turns()}; (%drop_twice(rest, ks) : {Con{u, T.Turns.drop(t1, ks)} == Con{u, _} : Turns()}; {==})))

# the same, where only the names are at hand
def put_put_ks(+ts: Turns(), +ks: Names(), -u: V.Turn, -v: V.Turn, eu: {T.Turn.ks(u) == ks : Names()}, ev: {T.Turn.ks(v) == ks : Names()}) -> {T.Turns.put(T.Turns.put(ts, u), v) == T.Turns.put(ts, v) : Turns()}:
  -t1 = T.Turns.drop(ts, ks)
  %Equal.sym(Names(), T.Turn.ks(u), ks, eu) : {Con{v, T.Turns.drop.if(V.Names.same(_, T.Turn.ks(v)), u, T.Turns.drop(T.Turns.drop(ts, _), T.Turn.ks(v)))} == T.Turns.put(ts, v) : Turns()}
  %Equal.sym(Names(), T.Turn.ks(v), ks, ev) : {Con{v, T.Turns.drop.if(V.Names.same(ks, _), u, T.Turns.drop(t1, _))} == Con{v, T.Turns.drop(ts, _)} : Turns()}
  %Equal.sym(Bool, V.Names.same(ks, ks), True{}, Ssolver.same_refl(ks)) : {Con{v, T.Turns.drop.if(_, u, T.Turns.drop(t1, ks))} == Con{v, t1} : Turns()}
  %drop_twice(ts, ks) : {Con{v, T.Turns.drop(t1, ks)} == Con{v, _} : Turns()}
  {==}

def get_put_same(+ts: Turns(), +u: V.Turn, +ks: Names(), h: K.Yes(Te.same.ks(u, ks))) -> {T.Turns.get(T.Turns.put(ts, u), ks) == u : V.Turn}:
  %Equal.sym(Bool, Te.same.ks(u, ks), True{}, h) : {T.Turns.get.if(_, u, T.Turns.get(T.Turns.drop(ts, T.Turn.ks(u)), ks)) == u : V.Turn}
  {==}

def get_drop(ts: Turns(), +js: Names(), +ks: Names(), +hn: K.No(V.Names.same(js, ks))) -> {T.Turns.get(T.Turns.drop(ts, js), ks) == T.Turns.get(ts, ks) : V.Turn}:
  match ts:
    case Nil{}:
      {==}
    case Con{+u, +rest}:
      By.bool.of(Te.same.ks(u, js), b => {T.Turns.get(T.Turns.drop.if(b, u, T.Turns.drop(rest, js)), ks) == T.Turns.get(Con{u, rest}, ks) : V.Turn}, +e => (%Equal.sym(Bool, Te.same.ks(u, ks), False{}, Tu.no_same(T.Turn.ks(u), js, ks, G.same_eq(T.Turn.ks(u), js, e), hn)) : {T.Turns.get(T.Turns.drop(rest, js), ks) == T.Turns.get.if(_, u, T.Turns.get(rest, ks)) : V.Turn}; get_drop(rest, js, ks, hn)), e => Equal.cong(V.Turn, V.Turn, x => T.Turns.get.if(Te.same.ks(u, ks), u, x), T.Turns.get(T.Turns.drop(rest, js), ks), T.Turns.get(rest, ks), get_drop(rest, js, ks, hn)))

# Which one has the turn
# ----------------------

# the turns after f units were paid for the names js
def Pay(b: Bool, u: V.Turn, f: U32) -> V.Turn:
  match b:
    case True{}:
      T.Turn.pay(u, f)
    case False{}:
      u

def Paid(+u: V.Turn, js: Names(), f: U32) -> V.Turn:
  Pay(V.Names.same(js, T.Turn.ks(u)), u, f)

def Paid.maybe(m: Maybe<&2, V.Turn>, js: Names(), f: U32) -> Maybe<&2, V.Turn>:
  match m:
    case None{}:
      m
    case Some{+u}:
      Some{Paid(u, js, f)}

def pay_ks(u: V.Turn, -f: U32) -> {T.Turn.ks(T.Turn.pay(u, f)) == T.Turn.ks(u) : Names()}:
  match u:
    case V.Turn{_, _, _, _, _, _, _, _, _}:
      {==}

def pay_live(b: Bool, u: V.Turn, -f: U32) -> {T.Turn.is_live(Pay(b, u, f)) == T.Turn.is_live(u) : Bool}:
  match b u:
    case False{} _:
      {==}
    case True{} V.Turn{_, _, _, _, Con{_, _}, _, _, _, _}:
      {==}
    case True{} V.Turn{_, Con{_, _}, _, _, Nil{}, _, _, _, _}:
      {==}
    case True{} V.Turn{_, Nil{}, _, _, Nil{}, _, _, _, _}:
      {==}

def pay_n(b: Bool, u: V.Turn, -f: U32) -> {T.Turn.n(Pay(b, u, f)) == T.Turn.n(u) : U32}:
  match b u:
    case False{} _:
      {==}
    case True{} V.Turn{_, Con{_, _}, _, _, _, _, _, _, _}:
      {==}
    case True{} V.Turn{_, Nil{}, _, _, _, _, _, _, _}:
      {==}

def paid_ks(+ts: Turns(), +js: Names(), +f: U32) -> {T.Turn.ks(T.Turn.pay(T.Turns.get(ts, js), f)) == js : Names()}:
  %Tu.get_ks(ts, js) : {T.Turn.ks(T.Turn.pay(T.Turns.get(ts, js), f)) == _ : Names()}
  pay_ks(T.Turns.get(ts, js), f)

def get_put_other(+ts: Turns(), +u: V.Turn, +ks: Names(), +h: K.No(Te.same.ks(u, ks))) -> {T.Turns.get(T.Turns.put(ts, u), ks) == T.Turns.get(ts, ks) : V.Turn}:
  %Equal.sym(Bool, Te.same.ks(u, ks), False{}, h) : {T.Turns.get.if(_, u, T.Turns.get(T.Turns.drop(ts, T.Turn.ks(u)), ks)) == T.Turns.get(ts, ks) : V.Turn}
  get_drop(ts, T.Turn.ks(u), ks, h)

def pick_paid(asks: Asks(), +ts: Turns(), +js: Names(), +f: U32) -> {T.Turns.pick(asks, T.Turns.put(ts, T.Turn.pay(T.Turns.get(ts, js), f))) == Paid.maybe(T.Turns.pick(asks, ts), js, f) : Maybe<&2, V.Turn>}:
  match asks:
    case Nil{}:
      {==}
    case Con{+ks, +rest}:
      +t7 = T.Turns.get(ts, ks)
      -t4 = Paid.maybe(T.Turns.pick(asks, ts), js, f)
      +t1 = T.Turn.pay(T.Turns.get(ts, js), f)
      +t5 = T.Turns.put(ts, t1)
      +us = t5
      +u = t7
      -t2 = Paid(u, js, f)
      %Equal.sym(V.Turn, T.Turns.get(us, ks), t2, (%Equal.sym(Names(), T.Turn.ks(t7), ks, Tu.get_ks(ts, ks)) : {T.Turns.get(t5, ks) == Pay(V.Names.same(js, _), t7, f) : V.Turn}; By.bool.of(V.Names.same(js, ks), b => {T.Turns.get(t5, ks) == Pay(b, t7, f) : V.Turn}, +e => (%G.same_eq(js, ks, e) : {T.Turns.get(t5, _) == T.Turn.pay(T.Turns.get(ts, _), f) : V.Turn}; get_put_same(ts, t1, js, (%Equal.sym(Names(), T.Turn.ks(t1), js, paid_ks(ts, js, f)) : K.Yes(V.Names.same(_, js)); Ssolver.same_refl(js)))), e => get_put_other(ts, t1, ks, (%Equal.sym(Names(), T.Turn.ks(t1), js, paid_ks(ts, js, f)) : K.No(V.Names.same(_, ks)); e))))) : {T.Turn.least(T.Turn.is_live(_), _, T.Turns.pick(rest, us)) == t4 : Maybe<&2, V.Turn>}
      %Equal.sym(Maybe<&2, V.Turn>, T.Turns.pick(rest, us), Paid.maybe(T.Turns.pick(rest, ts), js, f), pick_paid(rest, ts, js, f)) : {T.Turn.least(T.Turn.is_live(t2), t2, _) == t4 : Maybe<&2, V.Turn>}
      %Equal.sym(Bool, T.Turn.is_live(t2), T.Turn.is_live(u), pay_live(V.Names.same(js, T.Turn.ks(u)), u, f)) : {T.Turn.least(_, t2, Paid.maybe(T.Turns.pick(rest, ts), js, f)) == t4 : Maybe<&2, V.Turn>}
      {\{False: m2 => {==}; \{True: \{None: {==}; \{Some: +v => (-t6 = Paid(v, js, f); (-t3 = Paid.maybe(Some{T.Turns.get.if(U32.is_le(T.Turn.n(u), T.Turn.n(v)), u, v)}, js, f); (%Equal.sym(U32, T.Turn.n(t2), T.Turn.n(u), pay_n(V.Names.same(js, T.Turn.ks(u)), u, f)) : {Some{T.Turns.get.if(U32.is_le(_, T.Turn.n(t6)), t2, t6)} == t3 : Maybe<&2, V.Turn>}; %Equal.sym(U32, T.Turn.n(t6), T.Turn.n(v), pay_n(V.Names.same(js, T.Turn.ks(v)), v, f)) : {Some{T.Turns.get.if(U32.is_le(T.Turn.n(u), _), t2, t6)} == t3 : Maybe<&2, V.Turn>}; By.bool(U32.is_le(T.Turn.n(u), T.Turn.n(v)), b2 => {Some{T.Turns.get.if(b2, t2, t6)} == Paid.maybe(Some{T.Turns.get.if(b2, u, v)}, js, f) : Maybe<&2, V.Turn>}, {==}, {==})))); \{}}}; \{}}} : @l2: Bool -> @m3: Maybe<&2, V.Turn> -> {T.Turn.least(l2, t2, Paid.maybe(m3, js, f)) == Paid.maybe(T.Turn.least(l2, u, m3), js, f) : Maybe<&2, V.Turn>}}(T.Turn.is_live(u), T.Turns.pick(rest, ts))

# the turn that is picked is the one that is kept for its names
def Kept(m: Maybe<&2, V.Turn>, +ts: Turns()) -> Data:
  match m:
    case None{}:
      Unit
    case Some{+t}:
      {T.Turns.get(ts, T.Turn.ks(t)) == t : V.Turn}

def kept_least(l: Bool, +u: V.Turn, m: Maybe<&2, V.Turn>, -ts: Turns(), hu: Kept(Some{u}, ts), hm: Kept(m, ts)) -> Kept(T.Turn.least(l, u, m), ts):
  match l m hm:
    case False{} m hm:
      hm
    case True{} None{} _:
      hu
    case True{} Some{+v} hm:
      By.bool(U32.is_le(T.Turn.n(u), T.Turn.n(v)), b => Kept(Some{T.Turns.get.if(b, u, v)}, ts), hu, hm)

def pick_kept(asks: Asks(), +ts: Turns()) -> Kept(T.Turns.pick(asks, ts), ts):
  match asks:
    case Nil{}:
      Unit{}
    case Con{+ks, +rest}:
      kept_least(T.Turn.is_live(T.Turns.get(ts, ks)), T.Turns.get(ts, ks), T.Turns.pick(rest, ts), ts, Equal.cong(Names(), V.Turn, x => T.Turns.get(ts, x), T.Turn.ks(T.Turns.get(ts, ks)), ks, Tu.get_ks(ts, ks)), pick_kept(rest, ts))
