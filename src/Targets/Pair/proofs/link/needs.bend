# A call that needs no answer
# ===========================
#
# A call needs an answer when it is open and has none. Once it needs none, it stays so: no step that ends calls opens one again or takes an answer back.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/taut.bend as Tt
import ../../link.bend as L
import ./inv.bend as I
import ./atoms.bend as At
import ./tables.bend as Tb

def wants(x: L.Call) -> Bool:
  match x:
    case L.Call{_, _, _, _, _, is_open, _, answer, _, _}:
      is_open && L.Answer.is_none(answer)

# the call c needs no answer
def No(-l: L.Link, -c: U32) -> Data:
  {I.of(l, c, x => wants(x)) == False{} : Bool}

# From l to m
def Goes(-l: L.Link, -m: L.Link) -> Data:
  {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}

def same(-l: L.Link, -m: L.Link, -c: U32, e: Goes(l, m), h: No(l, c)) -> No(m, c):
  Equal.trans(Bool, I.of(m, c, x => wants(x)), I.of(l, c, x => wants(x)), False{}, At.of.to(l, m, c, x => wants(x), e), h)

def set(+l: L.Link, +w: L.Who, -s: L.Side, -c: U32, h: No(l, c)) -> No(L.Link.set(l, w, s), c):
  same(l, L.Link.set(l, w, s), c, At.set.calls(l, w, s), h)

# what is read of the call k
def of.read(m: Maybe<&2, L.Call>, h: {I.there(L.Call, m, x => wants(x)) == False{} : Bool}) -> {wants(Maybe.default(&2, L.Call, m, L.Call.none())) == False{} : Bool}:
  match m:
    case Some{_}:
      h
    case None{}:
      {==}

def read(+l: L.Link, +c: U32, h: No(l, c)) -> {wants(L.Link.call(l, c)) == False{} : Bool}:
  of.read(I.call(l, c), h)

# y needs no answer when x needs none
def Less(-x: L.Call, -y: L.Call) -> Data:
  {Tt.so(wants(y), wants(x)) == True{} : Bool}

def less.no(a: Bool, -b: Bool, h: {Tt.so(a, b) == True{} : Bool}, g: {b == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      Equal.trans(Bool, True{}, b, False{}, Equal.sym(Bool, b, True{}, h), g)

def put.if(b: Bool, +l: L.Link, +k: U32, +y: L.Call, +c: U32, e: {U32.is_eq(k, c) == b : Bool}, +f: Less(L.Link.call(l, k), y), +h: No(l, c)) -> {Tt.pick(b, wants(y), I.of(l, c, x => wants(x))) == False{} : Bool}:
  match b:
    case True{}:
      less.no(wants(y), wants(L.Link.call(l, k)), f, (%Equal.sym(U32, k, c, Q.eq.of(k, c, e)) : {wants(L.Link.call(l, _)) == False{} : Bool}; read(l, c, h)))
    case False{}:
      h

def put(+l: L.Link, +k: U32, +y: L.Call, +c: U32, +f: Less(L.Link.call(l, k), y), +h: No(l, c)) -> No(L.Link.put(l, k, y), c):
  Equal.trans(Bool, I.of(L.Link.put(l, k, y), c, x => wants(x)), Tt.pick(U32.is_eq(k, c), wants(y), I.of(l, c, x => wants(x))), False{}, At.of.put(l, k, y, c, x => wants(x)), put.if(U32.is_eq(k, c), l, k, y, c, {==}, f, h))

def so.same(b: Bool) -> {Tt.so(b, b) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def edit.if(b: Bool, +l: L.Link, +k: U32, +y: L.Call, +c: U32, +f: Less(L.Link.call(l, k), y), +h: No(l, c)) -> No(L.Link.edit.if(b, l, k, y), c):
  match b:
    case True{}:
      put(l, k, y, c, f, h)
    case False{}:
      h

def runs.less(x: L.Call, -r: L.Runs) -> Less(x, L.Call.with_runs(x, r)):
  match x:
    case L.Call{_, _, _, _, _, +o, _, +a, _, _}:
      so.same(o && L.Answer.is_none(a))

def parts.less(x: L.Call, -r: L.Marks()) -> Less(x, L.Call.with_parts(x, r)):
  match x:
    case L.Call{_, _, _, _, _, +o, _, +a, _, _}:
      so.same(o && L.Answer.is_none(a))

def away.less(x: L.Call, -r: L.Marks()) -> Less(x, L.Call.with_away(x, r)):
  match x:
    case L.Call{_, _, _, _, _, +o, _, +a, _, _}:
      so.same(o && L.Answer.is_none(a))

def and.false(a: Bool, -b: Bool) -> {Tt.so(a && False{}, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def local.less(x: L.Call) -> Less(x, L.Call.with_answer(x, L.Answer.local{})):
  match x:
    case L.Call{_, _, _, _, _, +o, _, +a, _, _}:
      and.false(o, o && L.Answer.is_none(a))

def closed.less(x: L.Call) -> Less(x, L.Call.closed(x)):
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      {==}

def push.if(b: Bool, +l: L.Link, +w: L.Who, -s: L.Side, -c: U32, h: No(l, c)) -> No(L.Link.push.if(b, l, w, s), c):
  match b:
    case True{}:
      h
    case False{}:
      set(l, w, s, c, h)

def push(+l: L.Link, +w: L.Who, +b: Bool, +x: L.What, +k: U32, +c: U32, h: No(l, c)) -> No(L.Link.push(l, w, b, x, k), c):
  push.if(L.Side.is_dead(L.Link.side(l, w)), l, w, L.Side.push(L.Link.side(l, w), b, x, k), c, h)

def far(+l: L.Link, +w: L.Who, +k: U32, +c: U32, h: No(l, c)) -> No(L.Link.far(l, w, k), c):
  set(l, w, L.Side.with_near(L.Link.side(l, w), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(l, w)), k)), c, h)

def local.if(b: Bool, +l: L.Link, +k: U32, +c: U32, +h: No(l, c)) -> No(L.Link.answer.if(b, l, k, L.Link.call(l, k), L.Answer.local{}), c):
  match b:
    case False{}:
      h
    case True{}:
      +x = {L.Link.call(l, k) : L.Call}
      +p = {L.Link.put(l, k, L.Call.with_answer(x, L.Answer.local{})) : L.Link}
      +m = {L.Link.far(p, L.Call.from(x), k) : L.Link}
      push(m, L.Call.from(x), L.Dict.has(~Unit, L.Side.awaits(L.Link.side(m, L.Call.from(x))), k), L.What.answer{}, k, c, far(p, L.Call.from(x), k, c, put(l, k, L.Call.with_answer(x, L.Answer.local{}), c, local.less(x), h)))

def local(+l: L.Link, +k: U32, +c: U32, +h: No(l, c)) -> No(L.Link.answer(l, k, L.Answer.local{}), c):
  local.if(L.Call.is_open(L.Link.call(l, k)) && L.Answer.is_none(L.Call.answer(L.Link.call(l, k))), l, k, c, h)

def del_work(+l: L.Link, +w: L.Who, +k: U32, +c: U32, h: No(l, c)) -> No(L.Link.del_work(l, w, k), c):
  set(l, w, L.Side.del_work(L.Link.side(l, w), k), c, h)

def Stop.link(s: L.Stop) -> L.Link:
  match s:
    case L.Stop{l, _}:
      l

def stop.by(r: L.Runs, +l: L.Link, +k: U32, +c: U32, +h: No(l, c)) -> No(Stop.link(L.Runs.stop_by(r, l, k, L.Link.call(l, k))), c):
  match r:
    case L.Runs.new{+w}:
      +y = {L.Call.with_runs(L.Link.call(l, k), L.Runs.none{}) : L.Call}
      del_work(L.Link.put(l, k, y), w, k, c, put(l, k, y, c, runs.less(L.Link.call(l, k), L.Runs.none{}), h))
    case L.Runs.at{+w}:
      +y = {L.Call.with_runs(L.Link.call(l, k), L.Runs.stop{w}) : L.Call}
      push(L.Link.put(l, k, y), w, False{}, L.What.cancel{}, k, c, put(l, k, y, c, runs.less(L.Link.call(l, k), L.Runs.stop{w}), h))
    case L.Runs.none{}:
      h
    case L.Runs.stop{_}:
      h

def stops.then(s: L.Stop, rest: L.Us(), -next: L.Us() -> L.Link -> L.Link, -c: U32, h: No(Stop.link(s), c), ih: @more: L.Us() -> @+k: L.Link -> No(k, c) -> No(next(more)(k), c)) -> No(L.Stop.then(s, rest, next), c):
  match s:
    case L.Stop{+m, more}:
      ih(List.append(&2, U32, more, rest))(m)(h)

def stops(n: Nat, cs: L.Us(), +l: L.Link, +c: U32, +h: No(l, c)) -> No(L.Link.stops(n, cs, l), c):
  match n cs:
    case 0n _:
      h
    case 1n+_ Nil{}:
      h
    case 1n+(+m) Con{+k, rest}:
      +a = {L.Link.answer(l, k, L.Answer.local{}) : L.Link}
      stops.then(L.Link.stop(a, k), rest, more => j => L.Link.stops(m, more, j), c, stop.by(L.Call.runs(L.Link.call(a, k)), a, k, c, local(l, k, c, h)), more => +j => g => stops(m, more, j, c, g))

def stop_all(+l: L.Link, cs: L.Us(), +c: U32, +h: No(l, c)) -> No(L.Link.stop_all(l, cs), c):
  stops(1n+U32.to_nat(L.Supply.top(L.Link.names(l))), cs, l, c, h)

def lose.calls(l: L.Link, -n: U32) -> Goes(l, L.Link.lose(l, n)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def answer.calls(a: L.Answer, l: L.Link) -> Goes(l, L.Answer.lose(a, l)):
  match a:
    case L.Answer.value{n}:
      lose.calls(l, n)
    case L.Answer.none{}:
      {==}
    case L.Answer.local{}:
      {==}

def tidy.calls(l: L.Link, +k: U32, +x: L.Call) -> {L.Link.calls(L.Link.tidy.if(True{}, l, k, x)) == Tr.Tree.del(~L.Call, L.Link.calls(l), k) : L.Dict(L.Call)}:
  match l:
    case L.Link{+main, +cap, +slots, +names, +shapes, +calls, +one, +two, +out, +places, +ask, +asked, +loose, +gone}:
      answer.calls(L.Call.answer(x), L.Link.lose(L.Link{main, cap, slots, L.Supply.give(names, k), shapes, Tr.Tree.del(~L.Call, calls, k), one, two, out, places, ask, asked, loose, gone}, L.Call.node(x)))

def gone(b: Bool, m: Maybe<&2, L.Call>, h: {I.there(L.Call, m, x => wants(x)) == False{} : Bool}) -> {I.there(L.Call, Tb.pick(L.Call, b, None{}, m), x => wants(x)) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      h

def tidy.if(b: Bool, +l: L.Link, +k: U32, +x: L.Call, +c: U32, h: No(l, c)) -> No(L.Link.tidy.if(b, l, k, x), c):
  match b:
    case False{}:
      h
    case True{}:
      %Equal.sym(L.Dict(L.Call), L.Link.calls(L.Link.tidy.if(True{}, l, k, x)), Tr.Tree.del(~L.Call, L.Link.calls(l), k), tidy.calls(l, k, x)) : {I.there(L.Call, Tr.Tree.get(~L.Call, _, c), x => wants(x)) == False{} : Bool}
      %Equal.sym(Maybe<&2, L.Call>, Tr.Tree.get(~L.Call, Tr.Tree.del(~L.Call, L.Link.calls(l), k), c), Tb.pick(L.Call, U32.is_eq(k, c), None{}, I.call(l, c)), Tb.dict.del(~L.Call, L.Link.calls(l), k, c)) : {I.there(L.Call, _, x => wants(x)) == False{} : Bool}
      gone(U32.is_eq(k, c), I.call(l, c), h)

def tidy(+l: L.Link, +k: U32, +c: U32, h: No(l, c)) -> No(L.Link.tidy(l, k), c):
  tidy.if(L.Dict.has(~L.Call, L.Link.calls(l), k) && Bool.not(L.Call.is_open(L.Link.call(l, k))) && L.Runs.is_none(L.Call.runs(L.Link.call(l, k))), l, k, L.Link.call(l, k), c, h)

def back(+l: L.Link, w: L.Who, root: Maybe<&2, U32>, +k: U32, +c: U32, +h: No(l, c)) -> No(L.Link.back(l, w, root, k), c):
  match w root:
    case L.Who.out{} Some{+r}:
      edit.if(L.Dict.has(~L.Call, L.Link.calls(l), r), l, r, L.Call.with_away(L.Link.call(l, r), Tr.Tree.del(~Unit, L.Call.away(L.Link.call(l, r)), k)), c, away.less(L.Link.call(l, r), Tr.Tree.del(~Unit, L.Call.away(L.Link.call(l, r)), k)), h)
    case L.Who.out{} None{}:
      h
    case L.Who.one{} _:
      h
    case L.Who.two{} _:
      h

def unrun(+l: L.Link, +k: U32, +w: L.Who, +root: Maybe<&2, U32>, +c: U32, +h: No(l, c)) -> No(L.Link.back(L.Link.del_work(L.Link.put(l, k, L.Call.with_runs(L.Link.call(l, k), L.Runs.none{})), w, k), w, root, k), c):
  +y = {L.Call.with_runs(L.Link.call(l, k), L.Runs.none{}) : L.Call}
  back(L.Link.del_work(L.Link.put(l, k, y), w, k), w, root, k, c, del_work(L.Link.put(l, k, y), w, k, c, put(l, k, y, c, runs.less(L.Link.call(l, k), L.Runs.none{}), h)))

def free.by(r: L.Runs, +l: L.Link, +k: U32, +c: U32, +h: No(l, c)) -> No(L.Runs.free(r, l, k, L.Link.call(l, k)), c):
  match r:
    case L.Runs.none{}:
      h
    case L.Runs.new{+w}:
      unrun(l, k, w, L.Call.root(L.Link.call(l, k)), c, h)
    case L.Runs.at{+w}:
      unrun(l, k, w, L.Call.root(L.Link.call(l, k)), c, h)
    case L.Runs.stop{+w}:
      unrun(l, k, w, L.Call.root(L.Link.call(l, k)), c, h)

def free(+l: L.Link, +k: U32, +c: U32, +h: No(l, c)) -> No(L.Link.free(l, k), c):
  free.by(L.Call.runs(L.Link.call(l, k)), l, k, c, h)

def free_all(cs: L.Us(), +l: L.Link, +c: U32, +h: No(l, c)) -> No(L.Link.free_all(cs, l), c):
  match cs:
    case Nil{}:
      h
    case Con{+k, rest}:
      free_all(rest, L.Link.tidy(L.Link.free(l, k), k), c, tidy(L.Link.free(l, k), k, c, free(l, k, c, h)))

def unpart(+l: L.Link, m: Maybe<&2, U32>, +k: U32, +c: U32, +h: No(l, c)) -> No(L.Link.unpart(l, m, k), c):
  match m:
    case Some{+r}:
      edit.if(L.Dict.has(~L.Call, L.Link.calls(l), r), l, r, L.Call.with_parts(L.Link.call(l, r), Tr.Tree.del(~Unit, L.Call.parts(L.Link.call(l, r)), k)), c, parts.less(L.Link.call(l, r), Tr.Tree.del(~Unit, L.Call.parts(L.Link.call(l, r)), k)), h)
    case None{}:
      h

def closed.wants(x: L.Call) -> {wants(L.Call.closed(x)) == False{} : Bool}:
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      {==}

def shut.less(-x: L.Call, +y: L.Call) -> Less(x, L.Call.closed(y)):
  %Equal.sym(Bool, wants(L.Call.closed(y)), False{}, closed.wants(y)) : {Tt.so(_, wants(x)) == True{} : Bool}
  {==}

def close.if(b: Bool, +l: L.Link, +k: U32, +x: L.Call, +c: U32, +h: No(l, c)) -> No(L.Link.close.if(b, l, k, x), c):
  match b:
    case False{}:
      h
    case True{}:
      +m1 = {L.Link.free_all(Tr.Tree.keys(~Unit, L.Call.away(x)), l) : L.Link}
      +m2 = {L.Link.put(m1, k, L.Call.closed(x)) : L.Link}
      +m3 = {L.Link.far(m2, L.Call.from(x), k) : L.Link}
      +m4 = {L.Link.unopen(m3, L.Call.from(x), L.Call.t(x)) : L.Link}
      +m5 = {L.Link.unpart(m4, L.Call.under(x), k) : L.Link}
      tidy(L.Link.stop_all(m5, [k]), k, c, stop_all(m5, [k], c, unpart(m4, L.Call.under(x), k, c, set(m3, L.Call.from(x), L.Side.with_open(L.Link.side(m3, L.Call.from(x)), Tr.Tree.del(~U32, L.Side.open(L.Link.side(m3, L.Call.from(x))), L.Call.t(x))), c,
        far(m2, L.Call.from(x), k, c, put(m1, k, L.Call.closed(x), c, shut.less(L.Link.call(m1, k), x), free_all(Tr.Tree.keys(~Unit, L.Call.away(x)), l, c, h)))))))

def close_all(cs: L.Us(), +l: L.Link, +c: U32, +h: No(l, c)) -> No(L.Link.close_all(cs, l), c):
  match cs:
    case Nil{}:
      h
    case Con{+k, rest}:
      close_all(rest, L.Link.close(l, k), c, close.if(L.Call.is_open(L.Link.call(l, k)), l, k, L.Link.call(l, k), c, h))

# LAW: the end of a call does not make another one need an answer
def over(+l: L.Link, +k: U32, +c: U32, +h: No(l, c)) -> No(L.Link.over(l, k), c):
  +m = {L.Link.edit(l, k, y => L.Call.with_parts(y, Tr.Tree.none{})) : L.Link}
  +n = {L.Link.close_all(Tr.Tree.keys(~Unit, L.Call.parts(L.Link.call(l, k))), m) : L.Link}
  free(n, k, c, close_all(Tr.Tree.keys(~Unit, L.Call.parts(L.Link.call(l, k))), m, c, edit.if(L.Dict.has(~L.Call, L.Link.calls(l), k), l, k, L.Call.with_parts(L.Link.call(l, k), Tr.Tree.none{}), c, parts.less(L.Link.call(l, k), Tr.Tree.none{}), h)))

def wants.is(m: Maybe<&2, L.Call>, h: {I.there(L.Call, m, x => L.Call.is_open(x)) && I.there(L.Call, m, x => L.Answer.is_none(L.Call.answer(x))) == False{} : Bool}) -> {I.there(L.Call, m, x => wants(x)) == False{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, _, _, _, _}}:
      h

def answer.is(b: Bool, -l: L.Link, -c: U32, -x: L.Call, h: {b == False{} : Bool}) -> {L.Link.answer.if(b, l, c, x, L.Answer.local{}) == l : L.Link}:
  match b:
    case False{}:
      {==}
    case True{}:
      K.ft({L.Link.answer.if(True{}, l, c, x, L.Answer.local{}) == l : L.Link}, h)

def wants.of(x: L.Call) -> {wants(x) == L.Call.is_open(x) && L.Answer.is_none(L.Call.answer(x)) : Bool}:
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      {==}

# LAW: such a call gets no answer
def answer(+l: L.Link, +c: U32, h: No(l, c)) -> {L.Link.answer(l, c, L.Answer.local{}) == l : L.Link}:
  answer.is(L.Call.is_open(L.Link.call(l, c)) && L.Answer.is_none(L.Call.answer(L.Link.call(l, c))), l, c, L.Link.call(l, c), (%wants.of(L.Link.call(l, c)) : {_ == False{} : Bool}; read(l, c, h)))
