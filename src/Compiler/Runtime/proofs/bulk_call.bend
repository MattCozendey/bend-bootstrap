# A call that comes to a mark, in two runs
# ========================================
#
# Call.run of ../../Native/proofs/checked.bend. LEMMAS: same.call with more steps, eq.call in two lists of functions, call.of from the plain run of the function and the run from the entry.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/checked.bend as Ck
import ../../Native/proofs/same_res.bend as Sm
import ./gc_spec.bend as Sp
import ./bulk_mark.bend as Bm

def Ws() -> Data:
  List<&2, Nt.Wd>

# b is a, or a took too few steps
def Same(a: Nt.Res, b: Nt.Res) -> Data:
  Sp.Alt({a == Nt.Res.more{} : Nt.Res}, {b == a : Nt.Res})

def Inner(+r: Nt.Res, +all: Nt.Res) -> Nt.Res:
  Bool.pick(Nt.Res, Sm.Same(all, r), r, Nt.Res.wrong{})

def meet.more(b: Bool, +q: Nt.Res) -> {Bool.pick(Nt.Res, b || True{}, Nt.Res.more{}, q) == Nt.Res.more{} : Nt.Res}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def same.meet(+a: Nt.Res, +a2: Nt.Res, +r: Nt.Res, +r2: Nt.Res, h: Same(a, a2), g: Same(r, r2)) -> Same(Ck.Meet(a, r), Ck.Meet(a2, r2)):
  match h g:
    case Inl{+e} _:
      %Equal.sym(Nt.Res, a, Nt.Res.more{}, e) : Same(Ck.Meet(_, r), Ck.Meet(a2, r2))
      Inl{{==}}
    case Inr{_} Inl{+e}:
      %Equal.sym(Nt.Res, r, Nt.Res.more{}, e) : Same(Ck.Meet(a, _), Ck.Meet(a2, r2))
      Inl{meet.more(Ck.Is.more(a), Inner(Nt.Res.more{}, a))}
    case Inr{+e} Inr{+f}:
      %Equal.sym(Nt.Res, a2, a, e) : Same(Ck.Meet(a, r), Ck.Meet(_, r2))
      %Equal.sym(Nt.Res, r2, r, f) : Same(Ck.Meet(a, r), Ck.Meet(a, _))
      Inr{{==}}

def same.run(e: Maybe<&2, Bm.Entry>, ok: Bool, +all: Nt.Res, +all2: Nt.Res, go: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, go2: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, a: Same(all, all2), h: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Same(go(ws)(s), go2(ws)(s))) ->
  Same(Ck.Mark.run(e, ok, all, go), Ck.Mark.run(e, ok, all2, go2)):
  match e ok:
    case Some{Bm.Entry{+ws, +s}} True{}:
      same.meet(all, all2, go(ws)(s), go2(ws)(s), a, h(ws)(s))
    case Some{Bm.Entry{+ws, +s}} False{}:
      Inr{{==}}
    case None{} _:
      Inr{{==}}

def same.if(b: Bool, +o: Ck.Rule, +f: Nt.Fn, +ws: Ws(), +s: Nt.State, +all: Nt.Res, +all2: Nt.Res, go: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, go2: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, a: Same(all, all2), h: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Same(go(ws)(s), go2(ws)(s))) ->
  Same(Ck.Call.if(b, o, f, ws, s, all, go), Ck.Call.if(b, o, f, ws, s, all2, go2)):
  match b:
    case True{}:
      same.run(Bm.Fn.entry(f, ws, s), Ck.Spots.ok(o, Bm.Fn.writes(f, ws, s)), all, all2, go, go2, a, h)
    case False{}:
      h(ws)(s)

# LEMMA
def same.call(+o: Ck.Rule, +f: Nt.Fn, +ws: Ws(), +s: Nt.State, +all: Nt.Res, +all2: Nt.Res, go: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, go2: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, a: Same(all, all2), h: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Same(go(ws)(s), go2(ws)(s))) ->
  Same(Ck.Call.run(o, f, ws, s, all, go), Ck.Call.run(o, f, ws, s, all2, go2)):
  same.if(Ck.Marked(o, f), o, f, ws, s, all, all2, go, go2, a, h)

def eq.run(e: Maybe<&2, Bm.Entry>, +ok: Bool, +all: Nt.Res, go: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, go2: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, h: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> {go(ws)(s) == go2(ws)(s) : Nt.Res}) ->
  {Ck.Mark.run(e, ok, all, go) == Ck.Mark.run(e, ok, all, go2) : Nt.Res}:
  match e:
    case Some{Bm.Entry{+ws, +s}}:
      Equal.cong(Nt.Res, Nt.Res, r => Bool.pick(Nt.Res, ok, Ck.Meet(all, r), Nt.Res.wrong{}), go(ws)(s), go2(ws)(s), h(ws)(s))
    case None{}:
      {==}

def eq.if(b: Bool, +o: Ck.Rule, +f: Nt.Fn, +ws: Ws(), +s: Nt.State, +all: Nt.Res, go: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, go2: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, h: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> {go(ws)(s) == go2(ws)(s) : Nt.Res}) ->
  {Ck.Call.if(b, o, f, ws, s, all, go) == Ck.Call.if(b, o, f, ws, s, all, go2) : Nt.Res}:
  match b:
    case True{}:
      eq.run(Bm.Fn.entry(f, ws, s), Ck.Spots.ok(o, Bm.Fn.writes(f, ws, s)), all, go, go2, h)
    case False{}:
      h(ws)(s)

# LEMMA
def eq.call(+o: Ck.Rule, +f: Nt.Fn, +ws: Ws(), +s: Nt.State, +all: Nt.Res, -all2: Nt.Res, go: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, go2: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, a: {all == all2 : Nt.Res}, h: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> {go(ws)(s) == go2(ws)(s) : Nt.Res}) ->
  {Ck.Call.run(o, f, ws, s, all, go) == Ck.Call.run(o, f, ws, s, all2, go2) : Nt.Res}:
  %a : {Ck.Call.run(o, f, ws, s, all, go) == Ck.Call.run(o, f, ws, s, _, go2) : Nt.Res}
  eq.if(Ck.Marked(o, f), o, f, ws, s, all, go, go2, h)

# LEMMA: what the run does at a mark, from the plain run of the whole code and the run from the entry
def call.of(+o: Ck.Rule, +f: Nt.Fn, +ws: Ws(), +s: Nt.State, +all: Nt.Res, go: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, +ws2: Ws(), +s2: Nt.State, +w: Nt.Wd, +t: Nt.State, b: {Ck.Marked(o, f) == True{} : Bool}, e: {Bm.Fn.entry(f, ws, s) == Some{Bm.Entry{ws2, s2}} : Maybe<&2, Bm.Entry>},
  ok: {Ck.Spots.ok(o, Bm.Fn.writes(f, ws, s)) == True{} : Bool}, a: {all == Nt.Res.ret{w, t} : Nt.Res}, g: {go(ws2)(s2) == Nt.Res.ret{w, t} : Nt.Res}) -> {Ck.Call.run(o, f, ws, s, all, go) == Nt.Res.ret{w, t} : Nt.Res}:
  %Equal.sym(Bool, Ck.Marked(o, f), True{}, b) : {Ck.Call.if(_, o, f, ws, s, all, go) == Nt.Res.ret{w, t} : Nt.Res}
  %Equal.sym(Maybe<&2, Bm.Entry>, Bm.Fn.entry(f, ws, s), Some{Bm.Entry{ws2, s2}}, e) : {Ck.Mark.run(_, Ck.Spots.ok(o, Bm.Fn.writes(f, ws, s)), all, go) == Nt.Res.ret{w, t} : Nt.Res}
  %Equal.sym(Bool, Ck.Spots.ok(o, Bm.Fn.writes(f, ws, s)), True{}, ok) : {Bool.pick(Nt.Res, _, Ck.Meet(all, go(ws2)(s2)), Nt.Res.wrong{}) == Nt.Res.ret{w, t} : Nt.Res}
  %Equal.sym(Nt.Res, all, Nt.Res.ret{w, t}, a) : {Ck.Meet(_, go(ws2)(s2)) == Nt.Res.ret{w, t} : Nt.Res}
  %Equal.sym(Nt.Res, go(ws2)(s2), Nt.Res.ret{w, t}, g) : {Ck.Meet(Nt.Res.ret{w, t}, _) == Nt.Res.ret{w, t} : Nt.Res}
  %Equal.sym(Bool, Sm.Same(Nt.Res.ret{w, t}, Nt.Res.ret{w, t}), True{}, Sm.same.ret(w, t)) : {Bool.pick(Nt.Res, _, Nt.Res.ret{w, t}, Nt.Res.wrong{}) == Nt.Res.ret{w, t} : Nt.Res}
  {==}
