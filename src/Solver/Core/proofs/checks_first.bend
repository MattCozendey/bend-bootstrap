import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../spec.bend as D
import ../ones.bend as On
import ../rest.bend as Y
import ../shelf.bend as Sh
import ../solver.bend as V
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ./checks_go.bend as Go
import ./checks_price.bend as Pc

# The first page of a session
# ===========================
#
# It asks for no more than each question needs: a question that has a hint of the core already gets no run. So after
# it, a question that rests on no hole is settled, or it has a failure.

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Fs() -> Data:
  List<&2, V.Failed>

def serves_one(b: Bool, +n: Nat, +r: Nat, h: {b == True{} : Bool}) -> Go.Le(1n, Nat.max(V.Nat.if(b, 1n+n, 0n), r)):
  match b:
    case True{}:
      K.le.trans(1n, 1n+n, Nat.max(1n+n, r), K.le.of_zero(n), Go.max_l(1n+n, r))
    case False{}:
      K.ff(Go.Le(1n, Nat.max(0n, r)), h)

def or_two(a: Bool, -b: Bool, -G: Type, h: {Bool.or(a, b) == True{} : Bool}, l: {a == True{} : Bool} -> G, r: {b == True{} : Bool} -> G) -> G:
  match a:
    case True{}:
      l({==})
    case False{}:
      r(h)

def told_step(fs: Fs(), +ks: Names(), +c: V.Part, +open: Names(), h: {V.Fails.told(fs, ks, c, open) == True{} : Bool}) -> Go.Le(1n, V.Fails.step(fs, ks, c, open)):
  match fs:
    case Nil{}:
      K.ff(Go.Le(1n, 0n), h)
    case Con{+f, +rest}:
      +r = V.Fails.step(rest, ks, c, open)
      +sv = V.Job.serves(V.Failed.j(f), ks, c, open)
      or_two(sv, V.Fails.told(rest, ks, c, open), Go.Le(1n, V.Fails.step(Con{f, rest}, ks, c, open)), h, e => serves_one(sv, V.Failed.step(f), r, e),
        e => K.le.trans(1n, r, Nat.max(V.Nat.if(sv, 1n+V.Failed.step(f), 0n), r), told_step(rest, ks, c, open, e), Go.max_r(V.Nat.if(sv, 1n+V.Failed.step(f), 0n), r)))

# what is known without a larger run comes of a run that serves
def enough_serves(same: Bool, fit: Bool, any: Bool, inside: Bool, m: Bool, -x: Bool, h: {Bool.and(Bool.and(fit, Bool.or(False{}, Bool.not(any))), Bool.and(inside, x)) == True{} : Bool}) ->
  {Bool.or(same, Bool.and(fit, Bool.and(inside, Bool.or(Bool.not(any), m)))) == True{} : Bool}:
  match same fit any inside:
    case True{} _ _ _:
      {==}
    case False{} False{} _ _:
      K.ff({False{} == True{} : Bool}, h)
    case False{} True{} True{} _:
      K.ff({Bool.and(inside, m) == True{} : Bool}, h)
    case False{} True{} False{} False{}:
      K.ff({False{} == True{} : Bool}, h)
    case False{} True{} False{} True{}:
      {==}

def enough_step(fs: Fs(), +ks: Names(), +c: V.Part, +open: Names(), h: {V.Fails.enough(False{}, fs, ks, False{}) == True{} : Bool}) -> Go.Le(1n, V.Fails.step(fs, ks, c, open)):
  match fs:
    case Nil{}:
      K.ff(Go.Le(1n, 0n), h)
    case Con{V.Failed{V.Job{+asked, +p, +old, +step, +choices, +fit}, +why, +sure}, +rest}:
      +r = V.Fails.step(rest, ks, c, open)
      +any = V.Choices.any(choices)
      +inside = Y.Names.in(ks, V.Part.s(p))
      +sv = V.Job.serves(V.Job{asked, p, old, step, choices, fit}, ks, c, open)
      +x = Bool.not(Bool.and(False{}, Bool.or(Bool.not(V.Part.is_empty(old)), V.Whys.give_up(why))))
      or_two(Bool.and(Bool.and(fit, Bool.or(False{}, Bool.not(any))), Bool.and(inside, x)), V.Fails.enough(False{}, rest, ks, False{}), Go.Le(1n, Nat.max(V.Nat.if(sv, 1n+step, 0n), r)), h,
        e => serves_one(sv, step, r, enough_serves(V.Names.same(asked, ks), fit, any, inside, V.Part.meets(c, open), x, e)),
        e => K.le.trans(1n, r, Nat.max(V.Nat.if(sv, 1n+step, 0n), r), enough_step(rest, ks, c, open, e), Go.max_r(V.Nat.if(sv, 1n+step, 0n), r)))

# What the first page wants
# -------------------------

type Start<-ws: List<&2, V.Want>, -ks: Names(), -out: Data> is Data:
  Start.none{e: {ws == Nil{} : List<&2, V.Want>}, o: out}
  Start.one{step: Nat, e: {ws == [V.Want{ks, step}] : List<&2, V.Want>}}

# settled, or there is a failure
type Out<-x: Sh.Shelf, -ps: List<&2, V.Part>, -os: Nm.Trie<On.One>, -fs: Fs(), -ks: Names(), -open: Names(), -over: Nm.Trie<Bool>> is Data:
  Out.all{e: {Go.Wanted(True{}, x, ps, os, fs, ks, open, over) == Nil{} : List<&2, V.Want>}}
  Out.some{h: Go.Le(1n, V.Fails.step(fs, ks, V.Names.part(ks, x), open))}

def clear_all(more: Bool, -near: Bool, +x: Sh.Shelf, +fs: Fs(), +ks: Names(), +open: Names(), en: {near == True{} : Bool}, ec: {V.Fails.clear(fs, ks, V.Names.part(ks, x)) == True{} : Bool}) ->
  {V.Want.read(more, near, True{}, x, fs, ks, open, Nil{}) == Nil{} : List<&2, V.Want>}:
  match more:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Bool, near, True{}, en) : {V.Want.read(False{}, _, True{}, x, fs, ks, open, Nil{}) == Nil{} : List<&2, V.Want>}
      %Equal.sym(Bool, V.Fails.clear(fs, ks, V.Names.part(ks, x)), True{}, ec) : {V.Want.if(Bool.or(_, V.Fails.are_done(True{}, fs, ks, V.Names.part(ks, x), open)), ks, V.Fails.step(fs, ks, V.Names.part(ks, x), open), Nil{}) == Nil{} : List<&2, V.Want>}
      {==}

def start_done(clear: Bool, told: Bool, +x: Sh.Shelf, +ps: List<&2, V.Part>, +os: Nm.Trie<On.One>, +fs: Fs(), +ks: Names(), +open: Names(), +over: Nm.Trie<Bool>, +en: {V.Fails.near(fs, ks) == True{} : Bool}, +ep: {V.Known.all(ks, ps, os) == False{} : Bool},
  ec: {V.Fails.clear(fs, ks, V.Names.part(ks, x)) == clear : Bool}, et: {V.Fails.told(fs, ks, V.Names.part(ks, x), open) == told : Bool}) ->
  Start<V.Want.if(Bool.or(clear, told), ks, V.Fails.step(fs, ks, V.Names.part(ks, x), open), Nil{}), ks, Out<x, ps, os, fs, ks, open, over>>:
  match clear told:
    case True{} _:
      Start.none{{==}, Out.all{(%Equal.sym(Bool, V.Known.all(ks, ps, os), False{}, ep) : {V.Want.look(_, True{}, x, fs, ks, open, over, Nil{}) == Nil{} : List<&2, V.Want>};
        clear_all(V.Fails.enough(True{}, fs, ks, Y.Names.meet(ks, over)), V.Fails.near(fs, ks), x, fs, ks, open, en, ec))}}
    case False{} True{}:
      Start.none{{==}, Out.some{told_step(fs, ks, V.Names.part(ks, x), open, et)}}
    case False{} False{}:
      Start.one{V.Fails.step(fs, ks, V.Names.part(ks, x), open), {==}}

def start_if(proven: Bool, enough: Bool, near: Bool, +x: Sh.Shelf, +ps: List<&2, V.Part>, +os: Nm.Trie<On.One>, +fs: Fs(), +ks: Names(), +open: Names(), +over: Nm.Trie<Bool>, +hm: {Y.Names.meet(ks, over) == False{} : Bool}, +ep: {V.Known.all(ks, ps, os) == proven : Bool},
  +ee: {V.Fails.enough(False{}, fs, ks, False{}) == enough : Bool}, +en: {V.Fails.near(fs, ks) == near : Bool}) -> Start<V.Want.look(proven, False{}, x, fs, ks, open, over, Nil{}), ks, Out<x, ps, os, fs, ks, open, over>>:
  match proven enough near:
    case True{} _ _:
      Start.none{{==}, Out.all{(%Equal.sym(Bool, V.Known.all(ks, ps, os), True{}, ep) : {V.Want.look(_, True{}, x, fs, ks, open, over, Nil{}) == Nil{} : List<&2, V.Want>}; {==})}}
    case False{} True{} _:
      %Equal.sym(Bool, Y.Names.meet(ks, over), False{}, hm) : Start<V.Want.read(V.Fails.enough(False{}, fs, ks, _), V.Fails.near(fs, ks), False{}, x, fs, ks, open, Nil{}), ks, Out<x, ps, os, fs, ks, open, over>>
      %Equal.sym(Bool, V.Fails.enough(False{}, fs, ks, False{}), True{}, ee) : Start<V.Want.read(_, V.Fails.near(fs, ks), False{}, x, fs, ks, open, Nil{}), ks, Out<x, ps, os, fs, ks, open, over>>
      Start.none{{==}, Out.some{enough_step(fs, ks, V.Names.part(ks, x), open, ee)}}
    case False{} False{} False{}:
      %Equal.sym(Bool, Y.Names.meet(ks, over), False{}, hm) : Start<V.Want.read(V.Fails.enough(False{}, fs, ks, _), V.Fails.near(fs, ks), False{}, x, fs, ks, open, Nil{}), ks, Out<x, ps, os, fs, ks, open, over>>
      %Equal.sym(Bool, V.Fails.enough(False{}, fs, ks, False{}), False{}, ee) : Start<V.Want.read(_, V.Fails.near(fs, ks), False{}, x, fs, ks, open, Nil{}), ks, Out<x, ps, os, fs, ks, open, over>>
      %Equal.sym(Bool, V.Fails.near(fs, ks), False{}, en) : Start<V.Want.read(False{}, _, False{}, x, fs, ks, open, Nil{}), ks, Out<x, ps, os, fs, ks, open, over>>
      Start.one{0n, {==}}
    case False{} False{} True{}:
      %Equal.sym(Bool, Y.Names.meet(ks, over), False{}, hm) : Start<V.Want.read(V.Fails.enough(False{}, fs, ks, _), V.Fails.near(fs, ks), False{}, x, fs, ks, open, Nil{}), ks, Out<x, ps, os, fs, ks, open, over>>
      %Equal.sym(Bool, V.Fails.enough(False{}, fs, ks, False{}), False{}, ee) : Start<V.Want.read(_, V.Fails.near(fs, ks), False{}, x, fs, ks, open, Nil{}), ks, Out<x, ps, os, fs, ks, open, over>>
      %Equal.sym(Bool, V.Fails.near(fs, ks), True{}, en) : Start<V.Want.read(False{}, _, False{}, x, fs, ks, open, Nil{}), ks, Out<x, ps, os, fs, ks, open, over>>
      start_done(V.Fails.clear(fs, ks, V.Names.part(ks, x)), V.Fails.told(fs, ks, V.Names.part(ks, x), open), x, ps, os, fs, ks, open, over, en, ep, {==}, {==})

def start(+x: Sh.Shelf, +ps: List<&2, V.Part>, +os: Nm.Trie<On.One>, +fs: Fs(), +ks: Names(), +open: Names(), +over: Nm.Trie<Bool>, +hm: {Y.Names.meet(ks, over) == False{} : Bool}) -> Start<Go.Wanted(False{}, x, ps, os, fs, ks, open, over), ks, Out<x, ps, os, fs, ks, open, over>>:
  start_if(V.Known.all(ks, ps, os), V.Fails.enough(False{}, fs, ks, False{}), V.Fails.near(fs, ks), x, ps, os, fs, ks, open, over, hm, {==}, {==}, {==})

# The first page
# --------------

def out_stage(+w: List<&2, Bk.Term>, +x: Sh.Shelf, +ps: List<&2, V.Part>, +os: Nm.Trie<On.One>, +fs: Fs(), +rs: List<&2, V.Run>, +g: Nm.Trie<V.Glance>, +ks: Names(), +open: Names(), +over: Nm.Trie<Bool>, e: {Go.Wanted(False{}, x, ps, os, fs, ks, open, over) == Nil{} : List<&2, V.Want>}, o: Out<x, ps, os, fs, ks, open, over>) ->
  Go.Stage<ks, open, over, 1n, V.Tried{w, x, ps, os, fs, rs, g}>:
  match o:
    case Out.all{f}:
      Go.Stage.done{Sp.And{e, f}}
    case Out.some{h}:
      Go.Stage.at{h}

