import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../impl.bend as S
import ../../laws.bend as Old
import ../solver_laws.bend as Sl
import ../proposal.bend as Pr
import ../shelf.bend as Sh
import ../solver.bend as V
import ../turns.bend as T
import ./solver_break.bend as Br
import ./solver_fuel.bend as Fu
import ./solver_grow.bend as G
import ./solver_turns.bend as Tu

# A turn of the search that is paid in two parts
# ==============================================

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Turns() -> Data:
  List<&2, V.Turn>

def Asks() -> Data:
  List<&2, List<&2, List<&2, Word(8n)>>>

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# The turns of the questions
# --------------------------

def same_refl(+ks: Names()) -> Is(V.Names.same(ks, ks)):
  Br.names_same(ks)

def drop_same(+u: V.Turn, -ts: Turns(), -ks: Names(), h: Is(V.Names.same(T.Turn.ks(u), ks))) -> {T.Turns.drop(Con{u, ts}, ks) == T.Turns.drop(ts, ks) : Turns()}:
  %Equal.sym(Bool, V.Names.same(T.Turn.ks(u), ks), True{}, h) : {T.Turns.drop.if(_, u, T.Turns.drop(ts, ks)) == T.Turns.drop(ts, ks) : Turns()}
  {==}

def twice_if(b: Bool, +u: V.Turn, +ts: Turns(), +ks: Names(), e: {V.Names.same(T.Turn.ks(u), ks) == b : Bool}, ih: {T.Turns.drop(T.Turns.drop(ts, ks), ks) == T.Turns.drop(ts, ks) : Turns()}) ->
  {T.Turns.drop(T.Turns.drop.if(b, u, T.Turns.drop(ts, ks)), ks) == T.Turns.drop.if(b, u, T.Turns.drop(ts, ks)) : Turns()}:
  match b:
    case True{}:
      ih
    case False{}:
      %Equal.sym(Bool, V.Names.same(T.Turn.ks(u), ks), False{}, e) : {T.Turns.drop.if(_, u, T.Turns.drop(T.Turns.drop(ts, ks), ks)) == Con{u, T.Turns.drop(ts, ks)} : Turns()}
      Equal.cong(Turns(), Turns(), x => Con{u, x}, T.Turns.drop(T.Turns.drop(ts, ks), ks), T.Turns.drop(ts, ks), ih)

def drop_twice(ts: Turns(), +ks: Names()) -> {T.Turns.drop(T.Turns.drop(ts, ks), ks) == T.Turns.drop(ts, ks) : Turns()}:
  match ts:
    case Nil{}:
      {==}
    case Con{+u, +rest}:
      twice_if(V.Names.same(T.Turn.ks(u), ks), u, rest, ks, {==}, drop_twice(rest, ks))

# the last turn that is put for the names is the one that stays
def put_put(+ts: Turns(), +u: V.Turn, +v: V.Turn, e: {T.Turn.ks(u) == T.Turn.ks(v) : Names()}) -> {T.Turns.put(T.Turns.put(ts, u), v) == T.Turns.put(ts, v) : Turns()}:
  %Equal.sym(Names(), T.Turn.ks(u), T.Turn.ks(v), e) : {Con{v, T.Turns.drop.if(V.Names.same(_, T.Turn.ks(v)), u, T.Turns.drop(T.Turns.drop(ts, _), T.Turn.ks(v)))} == T.Turns.put(ts, v) : Turns()}
  %Equal.sym(Bool, V.Names.same(T.Turn.ks(v), T.Turn.ks(v)), True{}, same_refl(T.Turn.ks(v))) : {Con{v, T.Turns.drop.if(_, u, T.Turns.drop(T.Turns.drop(ts, T.Turn.ks(v)), T.Turn.ks(v)))} == T.Turns.put(ts, v) : Turns()}
  Equal.cong(Turns(), Turns(), x => Con{v, x}, T.Turns.drop(T.Turns.drop(ts, T.Turn.ks(v)), T.Turn.ks(v)), T.Turns.drop(ts, T.Turn.ks(v)), drop_twice(ts, T.Turn.ks(v)))

# the same, where only the names are at hand
def put_put_ks(+ts: Turns(), +ks: Names(), -u: V.Turn, -v: V.Turn, eu: {T.Turn.ks(u) == ks : Names()}, ev: {T.Turn.ks(v) == ks : Names()}) -> {T.Turns.put(T.Turns.put(ts, u), v) == T.Turns.put(ts, v) : Turns()}:
  %Equal.sym(Names(), T.Turn.ks(u), ks, eu) : {Con{v, T.Turns.drop.if(V.Names.same(_, T.Turn.ks(v)), u, T.Turns.drop(T.Turns.drop(ts, _), T.Turn.ks(v)))} == T.Turns.put(ts, v) : Turns()}
  %Equal.sym(Names(), T.Turn.ks(v), ks, ev) : {Con{v, T.Turns.drop.if(V.Names.same(ks, _), u, T.Turns.drop(T.Turns.drop(ts, ks), _))} == Con{v, T.Turns.drop(ts, _)} : Turns()}
  %Equal.sym(Bool, V.Names.same(ks, ks), True{}, same_refl(ks)) : {Con{v, T.Turns.drop.if(_, u, T.Turns.drop(T.Turns.drop(ts, ks), ks))} == Con{v, T.Turns.drop(ts, ks)} : Turns()}
  Equal.cong(Turns(), Turns(), x => Con{v, x}, T.Turns.drop(T.Turns.drop(ts, ks), ks), T.Turns.drop(ts, ks), drop_twice(ts, ks))

def get_put_same(+ts: Turns(), +u: V.Turn, +ks: Names(), h: Is(V.Names.same(T.Turn.ks(u), ks))) -> {T.Turns.get(T.Turns.put(ts, u), ks) == u : V.Turn}:
  %Equal.sym(Bool, V.Names.same(T.Turn.ks(u), ks), True{}, h) : {T.Turns.get.if(_, u, T.Turns.get(T.Turns.drop(ts, T.Turn.ks(u)), ks)) == u : V.Turn}
  {==}

def get_drop_if(b: Bool, +u: V.Turn, +ts: Turns(), +js: Names(), +ks: Names(), +e: {V.Names.same(T.Turn.ks(u), js) == b : Bool}, hn: No(V.Names.same(js, ks)), ih: {T.Turns.get(T.Turns.drop(ts, js), ks) == T.Turns.get(ts, ks) : V.Turn}) ->
  {T.Turns.get(T.Turns.drop.if(b, u, T.Turns.drop(ts, js)), ks) == T.Turns.get(Con{u, ts}, ks) : V.Turn}:
  match b:
    case True{}:
      %Equal.sym(Bool, V.Names.same(T.Turn.ks(u), ks), False{}, Tu.no_same(T.Turn.ks(u), js, ks, G.same_eq(T.Turn.ks(u), js, e), hn)) : {T.Turns.get(T.Turns.drop(ts, js), ks) == T.Turns.get.if(_, u, T.Turns.get(ts, ks)) : V.Turn}
      ih
    case False{}:
      Equal.cong(V.Turn, V.Turn, x => T.Turns.get.if(V.Names.same(T.Turn.ks(u), ks), u, x), T.Turns.get(T.Turns.drop(ts, js), ks), T.Turns.get(ts, ks), ih)

def get_drop(ts: Turns(), +js: Names(), +ks: Names(), +hn: No(V.Names.same(js, ks))) -> {T.Turns.get(T.Turns.drop(ts, js), ks) == T.Turns.get(ts, ks) : V.Turn}:
  match ts:
    case Nil{}:
      {==}
    case Con{+u, +rest}:
      get_drop_if(V.Names.same(T.Turn.ks(u), js), u, rest, js, ks, {==}, hn, get_drop(rest, js, ks, hn))

def get_put_other(+ts: Turns(), +u: V.Turn, +ks: Names(), +h: No(V.Names.same(T.Turn.ks(u), ks))) -> {T.Turns.get(T.Turns.put(ts, u), ks) == T.Turns.get(ts, ks) : V.Turn}:
  %Equal.sym(Bool, V.Names.same(T.Turn.ks(u), ks), False{}, h) : {T.Turns.get.if(_, u, T.Turns.get(T.Turns.drop(ts, T.Turn.ks(u)), ks)) == T.Turns.get(ts, ks) : V.Turn}
  get_drop(ts, T.Turn.ks(u), ks, h)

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
      None{}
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
  Equal.trans(Names(), T.Turn.ks(T.Turn.pay(T.Turns.get(ts, js), f)), T.Turn.ks(T.Turns.get(ts, js)), js, pay_ks(T.Turns.get(ts, js), f), Tu.get_ks(ts, js))

def get_paid_if(b: Bool, +ts: Turns(), +js: Names(), +ks: Names(), +f: U32, +e: {V.Names.same(js, ks) == b : Bool}) -> {T.Turns.get(T.Turns.put(ts, T.Turn.pay(T.Turns.get(ts, js), f)), ks) == Pay(b, T.Turns.get(ts, ks), f) : V.Turn}:
  match b:
    case True{}:
      %G.same_eq(js, ks, e) : {T.Turns.get(T.Turns.put(ts, T.Turn.pay(T.Turns.get(ts, js), f)), _) == T.Turn.pay(T.Turns.get(ts, _), f) : V.Turn}
      get_put_same(ts, T.Turn.pay(T.Turns.get(ts, js), f), js, (%Equal.sym(Names(), T.Turn.ks(T.Turn.pay(T.Turns.get(ts, js), f)), js, paid_ks(ts, js, f)) : Is(V.Names.same(_, js)); same_refl(js)))
    case False{}:
      get_put_other(ts, T.Turn.pay(T.Turns.get(ts, js), f), ks, (%Equal.sym(Names(), T.Turn.ks(T.Turn.pay(T.Turns.get(ts, js), f)), js, paid_ks(ts, js, f)) : No(V.Names.same(_, ks)); e))

def get_paid(+ts: Turns(), +js: Names(), +ks: Names(), +f: U32) -> {T.Turns.get(T.Turns.put(ts, T.Turn.pay(T.Turns.get(ts, js), f)), ks) == Paid(T.Turns.get(ts, ks), js, f) : V.Turn}:
  %Equal.sym(Names(), T.Turn.ks(T.Turns.get(ts, ks)), ks, Tu.get_ks(ts, ks)) : {T.Turns.get(T.Turns.put(ts, T.Turn.pay(T.Turns.get(ts, js), f)), ks) == Pay(V.Names.same(js, _), T.Turns.get(ts, ks), f) : V.Turn}
  get_paid_if(V.Names.same(js, ks), ts, js, ks, f, {==})

def some_paid(b: Bool, -u: V.Turn, -v: V.Turn, -js: Names(), -f: U32) -> {Some{T.Turns.get.if(b, Paid(u, js, f), Paid(v, js, f))} == Paid.maybe(Some{T.Turns.get.if(b, u, v)}, js, f) : Maybe<&2, V.Turn>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def least_paid(l: Bool, +u: V.Turn, m: Maybe<&2, V.Turn>, +js: Names(), +f: U32) -> {T.Turn.least(l, Paid(u, js, f), Paid.maybe(m, js, f)) == Paid.maybe(T.Turn.least(l, u, m), js, f) : Maybe<&2, V.Turn>}:
  match l m:
    case False{} m:
      {==}
    case True{} None{}:
      {==}
    case True{} Some{+v}:
      %Equal.sym(U32, T.Turn.n(Paid(u, js, f)), T.Turn.n(u), pay_n(V.Names.same(js, T.Turn.ks(u)), u, f)) : {Some{T.Turns.get.if(U32.is_le(_, T.Turn.n(Paid(v, js, f))), Paid(u, js, f), Paid(v, js, f))} == Paid.maybe(Some{T.Turns.get.if(U32.is_le(T.Turn.n(u), T.Turn.n(v)), u, v)}, js, f) : Maybe<&2, V.Turn>}
      %Equal.sym(U32, T.Turn.n(Paid(v, js, f)), T.Turn.n(v), pay_n(V.Names.same(js, T.Turn.ks(v)), v, f)) : {Some{T.Turns.get.if(U32.is_le(T.Turn.n(u), _), Paid(u, js, f), Paid(v, js, f))} == Paid.maybe(Some{T.Turns.get.if(U32.is_le(T.Turn.n(u), T.Turn.n(v)), u, v)}, js, f) : Maybe<&2, V.Turn>}
      some_paid(U32.is_le(T.Turn.n(u), T.Turn.n(v)), u, v, js, f)

def pick_paid(asks: Asks(), +ts: Turns(), +js: Names(), +f: U32) -> {T.Turns.pick(asks, T.Turns.put(ts, T.Turn.pay(T.Turns.get(ts, js), f))) == Paid.maybe(T.Turns.pick(asks, ts), js, f) : Maybe<&2, V.Turn>}:
  match asks:
    case Nil{}:
      {==}
    case Con{+ks, +rest}:
      +us = T.Turns.put(ts, T.Turn.pay(T.Turns.get(ts, js), f))
      +u = T.Turns.get(ts, ks)
      %Equal.sym(V.Turn, T.Turns.get(us, ks), Paid(u, js, f), get_paid(ts, js, ks, f)) : {T.Turn.least(T.Turn.is_live(_), _, T.Turns.pick(rest, us)) == Paid.maybe(T.Turns.pick(Con{ks, rest}, ts), js, f) : Maybe<&2, V.Turn>}
      %Equal.sym(Maybe<&2, V.Turn>, T.Turns.pick(rest, us), Paid.maybe(T.Turns.pick(rest, ts), js, f), pick_paid(rest, ts, js, f)) : {T.Turn.least(T.Turn.is_live(Paid(u, js, f)), Paid(u, js, f), _) == Paid.maybe(T.Turns.pick(Con{ks, rest}, ts), js, f) : Maybe<&2, V.Turn>}
      %Equal.sym(Bool, T.Turn.is_live(Paid(u, js, f)), T.Turn.is_live(u), pay_live(V.Names.same(js, T.Turn.ks(u)), u, f)) : {T.Turn.least(_, Paid(u, js, f), Paid.maybe(T.Turns.pick(rest, ts), js, f)) == Paid.maybe(T.Turns.pick(Con{ks, rest}, ts), js, f) : Maybe<&2, V.Turn>}
      least_paid(T.Turn.is_live(u), u, T.Turns.pick(rest, ts), js, f)

# the turn that is picked is the one that is kept for its names
def Kept(m: Maybe<&2, V.Turn>, +ts: Turns()) -> Data:
  match m:
    case None{}:
      Unit
    case Some{+t}:
      {T.Turns.get(ts, T.Turn.ks(t)) == t : V.Turn}

def kept_get(+ts: Turns(), +ks: Names()) -> {T.Turns.get(ts, T.Turn.ks(T.Turns.get(ts, ks))) == T.Turns.get(ts, ks) : V.Turn}:
  Equal.cong(Names(), V.Turn, x => T.Turns.get(ts, x), T.Turn.ks(T.Turns.get(ts, ks)), ks, Tu.get_ks(ts, ks))

def kept_some(b: Bool, -u: V.Turn, -v: V.Turn, -ts: Turns(), hu: Kept(Some{u}, ts), hv: Kept(Some{v}, ts)) -> Kept(Some{T.Turns.get.if(b, u, v)}, ts):
  match b:
    case True{}:
      hu
    case False{}:
      hv

def kept_least(l: Bool, +u: V.Turn, m: Maybe<&2, V.Turn>, -ts: Turns(), hu: Kept(Some{u}, ts), hm: Kept(m, ts)) -> Kept(T.Turn.least(l, u, m), ts):
  match l m hm:
    case False{} m hm:
      hm
    case True{} None{} _:
      hu
    case True{} Some{+v} hm:
      kept_some(U32.is_le(T.Turn.n(u), T.Turn.n(v)), u, v, ts, hu, hm)

def pick_kept(asks: Asks(), +ts: Turns()) -> Kept(T.Turns.pick(asks, ts), ts):
  match asks:
    case Nil{}:
      Unit{}
    case Con{+ks, +rest}:
      kept_least(T.Turn.is_live(T.Turns.get(ts, ks)), T.Turns.get(ts, ks), T.Turns.pick(rest, ts), ts, kept_get(ts, ks), pick_kept(rest, ts))

# after some units for the turn that is picked, it is picked again
def pick_again(+asks: Asks(), +ts: Turns(), +t: V.Turn, +f: U32, +e: {T.Turns.pick(asks, ts) == Some{t} : Maybe<&2, V.Turn>}) -> {T.Turns.pick(asks, T.Turns.put(ts, T.Turn.pay(t, f))) == Some{T.Turn.pay(t, f)} : Maybe<&2, V.Turn>}:
  +js = T.Turn.ks(t)
  +hg : {T.Turns.get(ts, js) == t : V.Turn} = (%e : Kept(_, ts); pick_kept(asks, ts))
  +p = pick_paid(asks, ts, js, f)
  +q : {T.Turns.pick(asks, T.Turns.put(ts, T.Turn.pay(t, f))) == Paid.maybe(T.Turns.pick(asks, ts), js, f) : Maybe<&2, V.Turn>} = (%hg : {T.Turns.pick(asks, T.Turns.put(ts, T.Turn.pay(_, f))) == Paid.maybe(T.Turns.pick(asks, ts), js, f) : Maybe<&2, V.Turn>}; p)
  %Equal.sym(Maybe<&2, V.Turn>, T.Turns.pick(asks, T.Turns.put(ts, T.Turn.pay(t, f))), Paid.maybe(T.Turns.pick(asks, ts), js, f), q) : {_ == Some{T.Turn.pay(t, f)} : Maybe<&2, V.Turn>}
  %Equal.sym(Maybe<&2, V.Turn>, T.Turns.pick(asks, ts), Some{t}, e) : {Paid.maybe(_, js, f) == Some{T.Turn.pay(t, f)} : Maybe<&2, V.Turn>}
  %Equal.sym(Bool, V.Names.same(js, js), True{}, same_refl(js)) : {Some{Pay(_, t, f)} == Some{T.Turn.pay(t, f)} : Maybe<&2, V.Turn>}
  {==}
