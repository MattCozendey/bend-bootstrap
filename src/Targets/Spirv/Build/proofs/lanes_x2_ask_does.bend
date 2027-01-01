# X2: the answer of the host, as the machine alone has it and as the laws of the first module have it
# ===================================================================================================
#
# X.Served of ./lanes_x2.bend is what the machine with one lane gets. Host.does of ./lanes_boots_host.bend is the same answer in the laws of the first module. LEMMA does: both are one.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/host/model.bend as Md
import ./lanes_state.bend as S
import ./lanes_boots.bend as Br
import ./lanes_boots_host.bend as Bh
import ./lanes_x2.bend as X
import ./lanes_x2_ask.bend as Ask

def MS() -> Data:
  Maybe<&2, Mm.Buffers>

def MT() -> Data:
  Maybe<&2, X.Told>

def Served.as(+o: Br.Says, t: MT()) -> Br.Served.to:
  match t:
    case Some{X.Told{+m, +xs, _}}:
      Br.Served.on{o, xs, Br.Served(m)}
    case None{}:
      Br.Served.bad{}

# what the driver gives. Only a question for pages reads it
def Grant(q: X.Asking) -> Maybe<&2, Nat>:
  match q:
    case X.Asking.pages{+x}:
      x
    case _:
      Some{0n}

def with(m: MS(), +o: Br.Says, +ys: X.Bs(), +qs: X.Bs()) -> {Bh.Host.on(m, o, ys) == Served.as(o, X.Told.with(m, ys, qs)) : Br.Served.to}:
  match m:
    case Some{+d}:
      {==}
    case None{}:
      {==}

def input(ok: Bool, +m: Mm.Buffers, +a: U32, +n: U32, +x: List<&2, Word(8n)>, +ys: X.Bs(), +qs: X.Bs(), +t: X.Told, h: {X.Told.input(ok, m, a, n, x, ys, qs) == Some{t} : MT()}) ->
  {Bool.pick(Br.Served.to, ok, Bh.Host.on(Sv.Spirv.put(m, a, n, x), Br.Wants(x, n), Br.Inputs(x, n, ys)), Br.Served.end{}) == Served.as(Br.Wants(x, n), Some{t}) : Br.Served.to}:
  match ok h:
    case True{} +e:
      %e : {Bh.Host.on(Sv.Spirv.put(m, a, n, x), Br.Wants(x, n), Br.Inputs(x, n, ys)) == Served.as(Br.Wants(x, n), _) : Br.Served.to}
      with(Sv.Spirv.put(m, a, n, x), Br.Wants(x, n), Br.Inputs(x, n, ys), qs)
    case False{} e:
      K.none.some(X.Told, {Br.Served.end{} == Served.as(Br.Wants(x, n), Some{t}) : Br.Served.to}, t, e)

def said(y: Maybe<&2, List<&2, Word(8n)>>, +m: Mm.Buffers, +ys: X.Bs(), +qs: X.Bs(), +t: X.Told, h: {X.Told.ask(y, m, ys, qs) == Some{t} : MT()}) -> {Br.Served.on{Br.Says.wants{}, ys, Br.Served(m)} == Served.as(Br.Says.wants{}, Some{t}) : Br.Served.to}:
  match y h:
    case Some{+r} +e:
      %e : {Br.Served.on{Br.Says.wants{}, ys, Br.Served(m)} == Served.as(Br.Says.wants{}, _) : Br.Served.to}
      {==}
    case None{} e:
      K.none.some(X.Told, {Br.Served.on{Br.Says.wants{}, ys, Br.Served(m)} == Served.as(Br.Says.wants{}, Some{t}) : Br.Served.to}, t, e)

def pages(+m: Mm.Buffers, +a: U32, +n: U32, +x: Maybe<&2, Nat>, +o: Br.Says, +ys: X.Bs(), +qs: X.Bs(), +most: U32, +t: X.Told, +hm: S.Yes(U32.is_lt(most, 65536)), +h: {X.Told.with(Md.Granted(m, a, n, x, most), ys, qs) == Some{t} : MT()}) -> {Bh.Host.on(Sv.Spirv.grow(m, a, n, x, most), o, ys) == Served.as(o, Some{t}) : Br.Served.to}:
  %h : {Bh.Host.on(Sv.Spirv.grow(m, a, n, x, most), o, ys) == Served.as(o, _) : Br.Served.to}
  %Md.granted.host(m, a, n, x, most, hm) : {Bh.Host.on(_, o, ys) == Served.as(o, X.Told.with(Md.Granted(m, a, n, x, most), ys, qs)) : Br.Served.to}
  with(Md.Granted(m, a, n, x, most), o, ys, qs)

# LEMMA. Both answers are one
def does(q: X.Asking, +o: Br.Says, +m: Mm.Buffers, xs: X.Bs(), +qs: X.Bs(), +most: U32, +t: X.Told, +hm: S.Yes(U32.is_lt(most, 65536)), h: {X.Served(q, m, xs, qs, most) == Some{t} : MT()}) ->
  {Bh.Host.does(U32.to_nat(X.Asking.status(q)), m, o, xs, Grant(q), most) == Served.as(Ask.After(q, o, m, xs), Some{t}) : Br.Served.to}:
  match q xs h:
    case X.Asking.none{} +ys +e:
      %e : {Br.Served.on{o, ys, Br.Served(m)} == Served.as(o, _) : Br.Served.to}
      {==}
    case X.Asking.input{} Con{+x, +ys} e:
      input(Sv.Spirv.input.fits(List.length(&2, Word(8n), x)), m, Sv.Spirv.control(m, 3), Sv.Spirv.control(m, 4), x, ys, qs, t, e)
    case X.Asking.input{} Nil{} e:
      K.none.some(X.Told, {Br.Served.end{} == Served.as(o, Some{t}) : Br.Served.to}, t, e)
    case X.Asking.said{} +ys e:
      said(Sv.Spirv.said(m, Sv.Spirv.control(m, 3), Sv.Spirv.control(m, 4)), m, ys, qs, t, e)
    case X.Asking.pages{+x} +ys e:
      pages(m, Sv.Spirv.control(m, 3), Sv.Spirv.control(m, 4), x, o, ys, qs, most, t, hm, e)

# a driver that is free gives all pages that the program asks for
def grant.some(x: Maybe<&2, Nat>, h: {Sv.Spirv.grants([x]) == True{} : Bool}) -> S.Yes(Maybe.is_some(&2, Nat, x)):
  match x h:
    case Some{_} _:
      {==}
    case None{} e:
      e

def grant.if(free: Bool, q: X.Asking, +most: U32, h: X.Grants(free, X.Asking.grows(q, Nil{}))) -> Br.Driver.gives(Br.Driver{free, most}, Grant(q)):
  match free q h:
    case False{} _ _:
      Inl{{==}}
    case True{} X.Asking.none{} _:
      Inr{{==}}
    case True{} X.Asking.input{} _:
      Inr{{==}}
    case True{} X.Asking.said{} _:
      Inr{{==}}
    case True{} X.Asking.pages{+x} e:
      Inr{grant.some(x, e)}

def grant(+z: X.Fixed, +q: X.Asking, h: X.Grants(X.Run.free(X.Fixed.run(z)), X.Asking.grows(q, Nil{}))) -> Br.Driver.gives(X.Fixed.driver(z), Grant(q)):
  grant.if(X.Run.free(X.Fixed.run(z)), q, X.Fixed.most(z), h)
