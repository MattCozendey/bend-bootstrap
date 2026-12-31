import Base
import ../../../src/Shared/shared.bend as Sd
import ../../../src/Book/impl.bend as Bk
import ../../../src/solver_contract/spec.bend as Contract
import ../../../src/Solver/spec.bend as D
import ../../../src/Solver/Core/impl.bend as C
import ../../../src/Solver/Core/laws.bend as L
import ../../../src/Solver/Core/solver_laws.bend as Sl
import ../../../src/Solver/Program/compact.bend as Cp
import ../../../src/Solver/Program/protocol.bend as P
import ../../../src/Solver/Program/reply.bend as R
import ../../../src/Solver/Program/spec.bend as W
import ./old.bend as O
import ./reads.bend as Rd

# The statements of laws 1 and 2: main's text of each def between Unpack.part and the two laws, and that it says the same as ours

def main.Cp.Unpack.part(i: Nat, ps: List<&2, Cp.Bytes()>) -> Maybe<&2, Cp.Bytes()>:
  O.Unpack.part(i, ps)

def main.Cp.Unpack.next(u: Cp.Unpack, +x: Word(8n)) -> Maybe<&2, Cp.Unpack>:
  match u:
    case Cp.Unpack{out, parts, opens, Cp.Mode.idle{}}:
      Cp.Unpack.idle(U32.is_eq(Sd.Byte.to_u32(x), 253), U32.is_eq(Sd.Byte.to_u32(x), 254), U32.is_eq(Sd.Byte.to_u32(x), 255), U32.is_eq(Sd.Byte.to_u32(x), 6), x, out, parts, opens)
    case Cp.Unpack{out, parts, opens, Cp.Mode.tag{+t}}:
      Some{Cp.Unpack{List.append(&2, Word(8n), out, [t, x]), parts, Cp.Unpack.add(opens, [t, x]), Cp.Mode.idle{}}}
    case Cp.Unpack{out, +parts, opens, Cp.Mode.ref{Con{a, Con{b, Nil{}}}}}:
      Cp.Unpack.copy(main.Cp.Unpack.part(U32.to_nat(Cp.Unpack.index(C.Num.next([Word.zero(8n), a, b, x]))), parts), out, parts, opens)
    case Cp.Unpack{out, parts, opens, Cp.Mode.ref{bs}}:
      Some{Cp.Unpack{out, parts, opens, Cp.Mode.ref{List.append(&2, Word(8n), bs, [x])}}}

def main.Cp.Unpack.go(xs: Cp.Bytes(), z: Maybe<&2, Cp.Unpack>) -> Maybe<&2, Cp.Unpack>:
  match xs z:
    case Nil{} z:
      z
    case Con{x, rest} Some{u}:
      main.Cp.Unpack.go(rest, main.Cp.Unpack.next(u, x))
    case Con{_, _} None{}:
      None{}

def main.Cp.Unpack.of(xs: Cp.Bytes()) -> Maybe<&2, Cp.Bytes()>:
  Cp.Unpack.text(main.Cp.Unpack.go(xs, Some{Cp.Unpack.start()}))

def main.Cp.Unpack.read(xs: Cp.Bytes()) -> Maybe<List<&2, Bk.Def>>:
  Cp.Unpack.book(main.Cp.Unpack.of(xs))

def main.P.Sent.next(x: P.Sent, c: P.Cmd) -> P.Sent:
  match x c:
    case _ P.Cmd.begin{}:
      P.Sent.bytes{Nil{}}
    case P.Sent.bytes{old} P.Cmd.more{bs}:
      P.Sent.bytes{List.append(&2, Word(8n), old, bs)}
    case P.Sent.bytes{bs} P.Cmd.open{_, ks}:
      P.Sent.read(main.Cp.Unpack.read(bs), ks)
    case P.Sent.book{i} P.Cmd.edit{c}:
      P.Sent.book{Sl.Instance.change(i, c)}
    case P.Sent.asked{i, _, _} P.Cmd.edit{c}:
      P.Sent.book{Sl.Instance.change(i, c)}
    case P.Sent.book{i} P.Cmd.ask{batch, implied}:
      P.Sent.asked{i, batch, implied}
    case P.Sent.asked{i, _, _} P.Cmd.ask{batch, implied}:
      P.Sent.asked{i, batch, implied}
    case x _:
      x

def main.P.Sent.after(cs: List<&2, P.Cmd>, x: P.Sent) -> P.Sent:
  match cs:
    case Nil{}:
      x
    case Con{c, rest}:
      main.P.Sent.after(rest, main.P.Sent.next(x, c))

def main.W.Law.Found.Seals(
  reply: Nat -> List<&2, P.Bytes()> -> P.Bytes() -> P.Bytes()
) -> Type:
  @n: Nat -> @cs: List<&2, P.Bytes()> -> @a: P.Bytes() -> @i: D.Instance -> @batch: List<&2, D.Question> -> @implied: Contract.ImpliedVerdict ->
    {main.P.Sent.after(P.Cmds.read(cs), P.Sent.bytes{Nil{}}) == P.Sent.asked{i, batch, implied} : P.Sent} ->
      @at: Nat -> @w: List<&2, Bk.Term> -> W.Page.Found(R.Reply.read(i, reply(n, cs, a)), at, w) ->
        @k: List<&2, Word(8n)> -> W.Asks(D.Instance.fill(i, w), batch, at, k) ->
          @es: List<&2, Bk.Def> -> L.Defs.Resealed(D.Instance.fill(i, w), es) -> W.Seals.Stay(es, D.Instance.fill(i, w), es) -> W.Found.Def(es, k)

def main.W.Told(reply: Nat -> List<&2, P.Bytes()> -> P.Bytes() -> P.Bytes(), +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Type:
  Sigma<Nat, n => Sigma<List<&2, P.Bytes()>, cs => Sigma<P.Bytes(), a => Sigma<D.Instance, i => Sigma<List<&2, D.Question>, batch =>
    Sigma<Contract.ImpliedVerdict, implied => Sigma<Nat, at => Sigma<List<&2, Bk.Term>, w =>
      Sigma<{main.P.Sent.after(P.Cmds.read(cs), P.Sent.bytes{Nil{}}) == P.Sent.asked{i, batch, implied} : P.Sent}, _ =>
        Sigma<{D.Instance.fill(i, w) == ds : List<&2, Bk.Def>}, _ =>
          Sigma<W.Page.Found(R.Reply.read(i, reply(n, cs, a)), at, w), _ => W.Asks(ds, batch, at, k)>>>>>>>>>>>

def main.W.Defs.Told(reply: Nat -> List<&2, P.Bytes()> -> P.Bytes() -> P.Bytes(), +ds: List<&2, Bk.Def>, ks: List<&2, List<&2, Word(8n)>>) -> Type:
  match ks:
    case Nil{}:
      Unit
    case Con{k, rest}:
      Sigma<main.W.Told(reply, ds, k), _ => main.W.Defs.Told(reply, ds, rest)>

def main.W.Law.Found.Part(reply: Nat -> List<&2, P.Bytes()> -> P.Bytes() -> P.Bytes()) -> Type:
  @+ds: List<&2, Bk.Def> -> @+ks: List<&2, List<&2, Word(8n)>> -> {Sl.Defs.within(D.Defs.keep(ds, ks), ks) == True{} : Bool} ->
    main.W.Defs.Told(reply, ds, Sl.Defs.names(D.Defs.keep(ds, ks))) ->
      Sigma<D.Defs.Good(D.Defs.keep(ds, ks), 0n, D.Defs.keep(ds, ks)), _ => L.Defs.Distinct(D.Defs.keep(ds, ks))>

def eq.next(u: Cp.Unpack, +x: Word(8n)) -> {main.Cp.Unpack.next(u, x) == Cp.Unpack.next(u, x) : Maybe<&2, Cp.Unpack>}:
  match u:
    case Cp.Unpack{_, _, _, Cp.Mode.idle{}}: {==}
    case Cp.Unpack{_, _, _, Cp.Mode.tag{_}}: {==}
    case Cp.Unpack{_, _, _, Cp.Mode.ref{Nil{}}}: {==}
    case Cp.Unpack{_, _, _, Cp.Mode.ref{Con{_, Nil{}}}}: {==}
    case Cp.Unpack{+out, +parts, +opens, Cp.Mode.ref{Con{+a, Con{+b, Nil{}}}}}:
      +i = {U32.to_nat(Cp.Unpack.index(C.Num.next([Word.zero(8n), a, b, x]))) : Nat}
      Equal.cong(Maybe<&2, Cp.Bytes()>, Maybe<&2, Cp.Unpack>, p => Cp.Unpack.copy(p, out, parts, opens), O.Unpack.part(i, parts), Cp.Unpack.part(i, parts), Rd.same_part(parts, i))
    case Cp.Unpack{_, _, _, Cp.Mode.ref{Con{_, Con{_, Con{_, _}}}}}: {==}

def eq.go(xs: Cp.Bytes(), +z: Maybe<&2, Cp.Unpack>) -> {main.Cp.Unpack.go(xs, z) == Cp.Unpack.go(xs, z) : Maybe<&2, Cp.Unpack>}:
  match xs z:
    case Nil{} _: {==}
    case Con{_, _} None{}: {==}
    case Con{+x, +rest} Some{+u}:
      %eq.next(u, x) : {main.Cp.Unpack.go(rest, main.Cp.Unpack.next(u, x)) == Cp.Unpack.go(rest, _) : Maybe<&2, Cp.Unpack>}
      eq.go(rest, main.Cp.Unpack.next(u, x))

def eq.read(+xs: Cp.Bytes()) -> {main.Cp.Unpack.read(xs) == Cp.Unpack.read(xs) : Maybe<List<&2, Bk.Def>>}:
  Equal.cong(Maybe<&2, Cp.Unpack>, Maybe<List<&2, Bk.Def>>, z => Cp.Unpack.book(Cp.Unpack.text(z)), main.Cp.Unpack.go(xs, Some{Cp.Unpack.start()}), Cp.Unpack.go(xs, Some{Cp.Unpack.start()}),
    eq.go(xs, Some{Cp.Unpack.start()}))

def eq.sent(x: P.Sent, c: P.Cmd) -> {main.P.Sent.next(x, c) == P.Sent.next(x, c) : P.Sent}:
  match x c:
    case P.Sent.bytes{_} P.Cmd.begin{}: {==}
    case P.Sent.bytes{_} P.Cmd.more{_}: {==}
    case P.Sent.bytes{+bs} P.Cmd.open{+f, +ks}:
      Equal.cong(Maybe<List<&2, Bk.Def>>, P.Sent, d => P.Sent.read(d, ks), main.Cp.Unpack.read(bs), Cp.Unpack.read(bs), eq.read(bs))
    case P.Sent.bytes{_} P.Cmd.edit{_}: {==}
    case P.Sent.bytes{_} P.Cmd.ask{_, _}: {==}
    case P.Sent.bytes{_} P.Cmd.page{_, _}: {==}
    case P.Sent.bytes{_} P.Cmd.bad{}: {==}
    case P.Sent.book{_} P.Cmd.begin{}: {==}
    case P.Sent.book{_} P.Cmd.more{_}: {==}
    case P.Sent.book{_} P.Cmd.open{_, _}: {==}
    case P.Sent.book{_} P.Cmd.edit{_}: {==}
    case P.Sent.book{_} P.Cmd.ask{_, _}: {==}
    case P.Sent.book{_} P.Cmd.page{_, _}: {==}
    case P.Sent.book{_} P.Cmd.bad{}: {==}
    case P.Sent.asked{_, _, _} P.Cmd.begin{}: {==}
    case P.Sent.asked{_, _, _} P.Cmd.more{_}: {==}
    case P.Sent.asked{_, _, _} P.Cmd.open{_, _}: {==}
    case P.Sent.asked{_, _, _} P.Cmd.edit{_}: {==}
    case P.Sent.asked{_, _, _} P.Cmd.ask{_, _}: {==}
    case P.Sent.asked{_, _, _} P.Cmd.page{_, _}: {==}
    case P.Sent.asked{_, _, _} P.Cmd.bad{}: {==}

# LAW: what was sent is the same, for all commands and from each state
def eq.after(cs: List<&2, P.Cmd>, +x: P.Sent) -> {main.P.Sent.after(cs, x) == P.Sent.after(cs, x) : P.Sent}:
  match cs:
    case Nil{}: {==}
    case Con{+c, +rest}:
      %eq.sent(x, c) : {main.P.Sent.after(rest, main.P.Sent.next(x, c)) == P.Sent.after(rest, _) : P.Sent}
      eq.after(rest, main.P.Sent.next(x, c))

def Reply() -> Type:
  Nat -> List<&2, P.Bytes()> -> P.Bytes() -> P.Bytes()

def Asked(+cs: List<&2, P.Bytes()>, i: D.Instance, batch: List<&2, D.Question>, implied: Contract.ImpliedVerdict) -> Type:
  {P.Sent.after(P.Cmds.read(cs), P.Sent.bytes{Nil{}}) == P.Sent.asked{i, batch, implied} : P.Sent}

def OldAsked(+cs: List<&2, P.Bytes()>, i: D.Instance, batch: List<&2, D.Question>, implied: Contract.ImpliedVerdict) -> Type:
  {main.P.Sent.after(P.Cmds.read(cs), P.Sent.bytes{Nil{}}) == P.Sent.asked{i, batch, implied} : P.Sent}

def ours(+cs: List<&2, P.Bytes()>, -i: D.Instance, -batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, e: OldAsked(cs, i, batch, implied)) -> Asked(cs, i, batch, implied):
  Equal.trans(P.Sent, P.Sent.after(P.Cmds.read(cs), P.Sent.bytes{Nil{}}), main.P.Sent.after(P.Cmds.read(cs), P.Sent.bytes{Nil{}}), P.Sent.asked{i, batch, implied},
    Equal.sym(P.Sent, main.P.Sent.after(P.Cmds.read(cs), P.Sent.bytes{Nil{}}), P.Sent.after(P.Cmds.read(cs), P.Sent.bytes{Nil{}}), eq.after(P.Cmds.read(cs), P.Sent.bytes{Nil{}})), e)

def mains(+cs: List<&2, P.Bytes()>, -i: D.Instance, -batch: List<&2, D.Question>, -implied: Contract.ImpliedVerdict, e: Asked(cs, i, batch, implied)) -> OldAsked(cs, i, batch, implied):
  Equal.trans(P.Sent, main.P.Sent.after(P.Cmds.read(cs), P.Sent.bytes{Nil{}}), P.Sent.after(P.Cmds.read(cs), P.Sent.bytes{Nil{}}), P.Sent.asked{i, batch, implied},
    eq.after(P.Cmds.read(cs), P.Sent.bytes{Nil{}}), e)

# LAWS 1 and 2, for each program: main's statement from ours, and ours from main's
def seals.old(-reply: Reply(), h: W.Law.Found.Seals(reply)) -> main.W.Law.Found.Seals(reply):
  n => +cs => a => +i => +batch => +implied => e => at => w => found => k => asks => es => sealed => stay =>
    h(n)(cs)(a)(i)(batch)(implied)(ours(cs, i, batch, implied, e))(at)(w)(found)(k)(asks)(es)(sealed)(stay)

def seals.new(-reply: Reply(), h: main.W.Law.Found.Seals(reply)) -> W.Law.Found.Seals(reply):
  n => +cs => a => +i => +batch => +implied => e => at => w => found => k => asks => es => sealed => stay =>
    h(n)(cs)(a)(i)(batch)(implied)(mains(cs, i, batch, implied, e))(at)(w)(found)(k)(asks)(es)(sealed)(stay)

def told.ours(-reply: Reply(), -ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, t: main.W.Told(reply, ds, k)) -> W.Told(reply, ds, k):
  match t:
    case Tuple{n, Tuple{+cs, Tuple{a, Tuple{+i, Tuple{+batch, Tuple{+implied, Tuple{at, Tuple{w, Tuple{e, more}}}}}}}}}:
      Tuple{n, Tuple{cs, Tuple{a, Tuple{i, Tuple{batch, Tuple{implied, Tuple{at, Tuple{w, Tuple{ours(cs, i, batch, implied, e), more}}}}}}}}}

def told.mains(-reply: Reply(), -ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, t: W.Told(reply, ds, k)) -> main.W.Told(reply, ds, k):
  match t:
    case Tuple{n, Tuple{+cs, Tuple{a, Tuple{+i, Tuple{+batch, Tuple{+implied, Tuple{at, Tuple{w, Tuple{e, more}}}}}}}}}:
      Tuple{n, Tuple{cs, Tuple{a, Tuple{i, Tuple{batch, Tuple{implied, Tuple{at, Tuple{w, Tuple{mains(cs, i, batch, implied, e), more}}}}}}}}}

def all.ours(-reply: Reply(), -ds: List<&2, Bk.Def>, ks: List<&2, List<&2, Word(8n)>>, t: main.W.Defs.Told(reply, ds, ks)) -> W.Defs.Told(reply, ds, ks):
  match ks t:
    case Nil{} _: Unit{}
    case Con{+k, +rest} Tuple{x, more}: Tuple{told.ours(reply, ds, k, x), all.ours(reply, ds, rest, more)}

def all.mains(-reply: Reply(), -ds: List<&2, Bk.Def>, ks: List<&2, List<&2, Word(8n)>>, t: W.Defs.Told(reply, ds, ks)) -> main.W.Defs.Told(reply, ds, ks):
  match ks t:
    case Nil{} _: Unit{}
    case Con{+k, +rest} Tuple{x, more}: Tuple{told.mains(reply, ds, k, x), all.mains(reply, ds, rest, more)}

def part.old(-reply: Reply(), h: W.Law.Found.Part(reply)) -> main.W.Law.Found.Part(reply):
  +ds => +ks => closed => t => h(ds)(ks)(closed)(all.ours(reply, ds, Sl.Defs.names(D.Defs.keep(ds, ks)), t))

def part.new(-reply: Reply(), h: main.W.Law.Found.Part(reply)) -> W.Law.Found.Part(reply):
  +ds => +ks => closed => t => h(ds)(ks)(closed)(all.mains(reply, ds, Sl.Defs.names(D.Defs.keep(ds, ks)), t))
