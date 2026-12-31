import Base
import ../../../shared/outcome.bend as Oc
import ../host.bend as Sh
import ../impl.bend as S
import ../shared/dispatch.bend as Ds
import ../shared/lane.bend as Ln
import ./guard.bend as Gu

def At(r: Ds.Run, c: Ln.Code, order: List<&2, Nat>, rounds: Gu.Rounds(), grows: Gu.Grows(), i: Gu.Bs(), q: Gu.Bs()) -> S.Spirv.Next:
  S.Spirv.Next.go{S.Spirv.State{r, c, order, rounds, grows, [i], [q]}}

def seen(rs: Gu.Bss(), +f: Nat, +h: S.Spirv.Host, +r: Ds.Run, +c: Ln.Code, +order: List<&2, Nat>, +rounds: Gu.Rounds(), +grows: Gu.Grows(), +i: Gu.Bs(), +q: Gu.Bs(), +saved: Gu.Bss(), +qs: Gu.Bss()) ->
  {Sh.Spirv.check(At(r, c, order, rounds, grows, i, q), rs, saved, qs, more => replies => due => had => Sh.Spirv.replay(f, h, more, replies, due, had)) == Oc.Outcome.unsupported{} : Oc.Outcome}:
  match rs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# the replay stops at a request that comes before the input is read
def early(+f: Nat, +h: S.Spirv.Host, +x: S.Spirv.State, +rs: Gu.Bss(), +r: Ds.Run, +c: Ln.Code, +order: List<&2, Nat>, +rounds: Gu.Rounds(), +grows: Gu.Grows(), +i: Gu.Bs(), +q: Gu.Bs(), +saved: Gu.Bss(), +qs: Gu.Bss(),
  e: {S.Spirv.step(x, h) == At(r, c, order, rounds, grows, i, q) : S.Spirv.Next}) -> {Sh.Spirv.replay(1n+f, h, S.Spirv.Next.go{x}, rs, saved, qs) == Oc.Outcome.unsupported{} : Oc.Outcome}:
  %Equal.sym(S.Spirv.Next, S.Spirv.step(x, h), At(r, c, order, rounds, grows, i, q), e) : {Sh.Spirv.check(_, rs, saved, qs, more => replies => due => had => Sh.Spirv.replay(f, h, more, replies, due, had)) == Oc.Outcome.unsupported{} : Oc.Outcome}
  seen(rs, f, h, r, c, order, rounds, grows, i, q, saved, qs)

# the ordinary machine goes on from there
def on(+f: Nat, +h: S.Spirv.Host, +x: S.Spirv.State, +r: Ds.Run, +c: Ln.Code, +order: List<&2, Nat>, +rounds: Gu.Rounds(), +grows: Gu.Grows(), +i: Gu.Bs(), +q: Gu.Bs(),
  e: {S.Spirv.step(x, h) == At(r, c, order, rounds, grows, i, q) : S.Spirv.Next}) -> {S.Spirv.go(1n+f, S.Spirv.Next.go{x}, h) == S.Spirv.go(f, At(r, c, order, rounds, grows, i, q), h) : Oc.Outcome}:
  Equal.cong(S.Spirv.Next, Oc.Outcome, n => S.Spirv.go(f, n, h), S.Spirv.step(x, h), At(r, c, order, rounds, grows, i, q), e)
