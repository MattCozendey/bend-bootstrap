# What a block of a role does, the source program does
# ====================================================
#
# The program of a role has the joined blocks of its source program, and more. The frames that wait below a block are those of
# the source program, with the frame of a join over some. A block does not look at them. So where a block of the role
# comes from one call to the next one, the source program does too, with its own frames below (joined_call.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/shared.bend as Sd
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/exits.bend as Ex
import ../../../../Compiler/Native/proofs/same.bend as Sam
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/proofs/join_end.bend as Je
import ../../../../Compiler/Select/proofs/join_spec.bend as Js
import ../../../../Compiler/Select/proofs/join_tail.bend as Ta
import ../../../../Compiler/Select/proofs/lanes_frames.bend as Fr
import ../../../../Compiler/Select/proofs/lanes_path.bend as Lp
import ../../../../Compiler/Select/proofs/lanes_spec.bend as L
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../Wasm/tuning.bend as Tune
import ./joined_call.bend as J
import ./more_run.bend as M
import ./state.bend as Sa
import ./value_joined.bend as Vj

def Rows() -> Data:
  List<&2, Sa.Row>

# More blocks
# -----------

# cs has the blocks as under their names, as bs has them
def Has.all(as: M.Bs(), +bs: M.Bs(), +cs: M.Bs()) -> Data:
  match as:
    case Nil{}:
      Unit
    case Con{Fl.Block{+f, _, _, _}, rest}:
      K.P2({Fl.Block.find(bs, f) == Fl.Block.find(cs, f) : Maybe<&2, Fl.Block>}, Has.all(rest, bs, cs))

# cs has the blocks of bs, and perhaps more
def Has(+bs: M.Bs(), +cs: M.Bs()) -> Data:
  Has.all(bs, bs, cs)

def Found(m: Maybe<&2, Fl.Block>, +bs: M.Bs(), +cs: M.Bs(), +f: Nt.Fn) -> Data:
  match m:
    case Some{_}:
      {Fl.Block.find(bs, f) == Fl.Block.find(cs, f) : Maybe<&2, Fl.Block>}
    case None{}:
      Unit

def found.if(z: Bool, +g: Nt.Fn, +b: Fl.Block, +bs: M.Bs(), +cs: M.Bs(), +f: Nt.Fn, +m: Maybe<&2, Fl.Block>, +q: {Nt.Fn.is_eq(g, f) == z : Bool}, e: {Fl.Block.find(bs, g) == Fl.Block.find(cs, g) : Maybe<&2, Fl.Block>}, h: Found(m, bs, cs, f)) ->
  Found(Fl.Block.find.if(z, b, u => m), bs, cs, f):
  match z:
    case True{}:
      %Sam.fn.eq(g, f, q) : {Fl.Block.find(bs, _) == Fl.Block.find(cs, _) : Maybe<&2, Fl.Block>}
      e
    case False{}:
      h

def found(as: M.Bs(), +bs: M.Bs(), +cs: M.Bs(), +f: Nt.Fn, h: Has.all(as, bs, cs)) -> Found(Fl.Block.find(as, f), bs, cs, f):
  match as:
    case Nil{}:
      Unit{}
    case Con{Fl.Block{+g, +w, +n, +c}, +rest}:
      (e, r) = h
      found.if(Nt.Fn.is_eq(g, f), g, Fl.Block{g, w, n, c}, bs, cs, f, Fl.Block.find(rest, f), {==}, e, found(rest, bs, cs, f, r))

def same.of(m: Maybe<&2, Fl.Block>, +bs: M.Bs(), +cs: M.Bs(), +f: Nt.Fn, +e: {Fl.Block.find(bs, f) == m : Maybe<&2, Fl.Block>}, h: Found(m, bs, cs, f)) -> M.Same(m, Fl.Block.find(cs, f)):
  match m:
    case Some{+x}:
      %e : {_ == Fl.Block.find(cs, f) : Maybe<&2, Fl.Block>}
      h
    case None{}:
      Unit{}

def grows(+bs: M.Bs(), +cs: M.Bs(), +h: Has(bs, cs)) -> M.Grows(bs, cs):
  +f => same.of(Fl.Block.find(bs, f), bs, cs, f, {==}, found(bs, bs, cs, f, h))

def agreed(-s: Fl.Step, -t: Fl.Step, a: M.Agrees(s, t), h: M.F(M.Step.is_wrong(s))) -> {s == t : Fl.Step}:
  a(h)

def run.more(n: Nat, +bs: M.Bs(), +cs: M.Bs(), +g: Has(bs, cs), t: Fl.Step) -> M.Agrees(Fl.State.run(n, bs, t), Fl.State.run(n, cs, t)):
  match n t:
    case 0n Fl.Step.next{_}:
      _ => {==}
    case 1n+(+m) Fl.Step.next{+s}:
      +h => (%agreed(Fl.State.step(bs, s), Fl.State.step(cs, s), M.step(bs, cs, grows(bs, cs, g), s), M.run.on(M.Step.is_wrong(Fl.State.step(bs, s)), m, bs, Fl.State.step(bs, s), {==}, h)) : {Fl.State.run(m, bs, Fl.State.step(bs, s)) == Fl.State.run(m, cs, _) : Fl.Step};
        run.more(m, bs, cs, g, Fl.State.step(bs, s), h))
    case 0n Fl.Step.done{_}:
      _ => {==}
    case 0n Fl.Step.stuck{}:
      _ => {==}
    case 0n Fl.Step.wrong{}:
      _ => {==}
    case 1n+_ Fl.Step.done{_}:
      _ => {==}
    case 1n+_ Fl.Step.stuck{}:
      _ => {==}
    case 1n+_ Fl.Step.wrong{}:
      _ => {==}

def block.more(w: Fl.Way, +bs: M.Bs(), +cs: M.Bs(), g: M.Grows(bs, cs), +f: Nt.Fn, +vs: Fl.Val, +fs: M.Fs()) -> M.Agrees(Ss.Call.step(bs, Ss.Call.block{f, w, vs, fs}), Ss.Call.step(cs, Ss.Call.block{f, w, vs, fs})):
  match w:
    case Fl.Way.fun{+d}:
      M.app.enter(Fl.Block.find(bs, f), Fl.Block.find(cs, f), g(f), d, vs, fs)
    case Fl.Way.run{}:
      M.enter(Fl.Block.find(bs, f), Fl.Block.find(cs, f), g(f), Fl.Way.run{}, vs, fs)
    case Fl.Way.exp{}:
      M.enter(Fl.Block.find(bs, f), Fl.Block.find(cs, f), g(f), Fl.Way.exp{}, vs, fs)
    case Fl.Way.frame{}:
      M.enter(Fl.Block.find(bs, f), Fl.Block.find(cs, f), g(f), Fl.Way.frame{}, vs, fs)

def call.more(c: Ss.Call, +bs: M.Bs(), +cs: M.Bs(), g: M.Grows(bs, cs)) -> M.Agrees(Ss.Call.step(bs, c), Ss.Call.step(cs, c)):
  match c:
    case Ss.Call.done{+v}:
      _ => {==}
    case Ss.Call.block{+f, +w, +vs, +fs}:
      block.more(w, bs, cs, g, f, vs, fs)
    case Ss.Call.eval{+v, +fs}:
      M.eval(Fl.Val.is_data(v), bs, cs, g, v, fs)
    case Ss.Call.apply{+t, +f, +xs, +fs}:
      M.apply(bs, cs, g, t, f, xs, fs)
    case Ss.Call.call{+t, +q, +f, +x, +fs}:
      M.apply.if(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, bs, cs, g, f, x, fs)

def is.wrong(s: Fl.Step, q: {M.Step.is_wrong(s) == True{} : Bool}) -> {s == Fl.Step.wrong{} : Fl.Step}:
  match s:
    case Fl.Step.wrong{}:
      {==}
    case Fl.Step.next{+u}:
      K.ff({Fl.Step.next{u} == Fl.Step.wrong{} : Fl.Step}, q)
    case Fl.Step.done{+v}:
      K.ff({Fl.Step.done{v} == Fl.Step.wrong{} : Fl.Step}, q)
    case Fl.Step.stuck{}:
      K.ff({Fl.Step.stuck{} == Fl.Step.wrong{} : Fl.Step}, q)

# bs is wrong from c, or it comes to the call d too
def Less(+bs: M.Bs(), +i: Nat, +c: Ss.Call, +d: Ss.Call) -> Data:
  Either<&2, &2, Vj.Wrong(bs, Ss.Call.step(bs, c)), J.At(i, bs, Ss.Call.step(bs, c), d)>

def less.if(z: Bool, +i: Nat, +bs: M.Bs(), +cs: M.Bs(), +g: Has(bs, cs), +c: Ss.Call, +d: Ss.Call, +q: {M.Step.is_wrong(Fl.State.run(i, bs, Ss.Call.step(bs, c))) == z : Bool}, +e: J.At(i, cs, Ss.Call.step(cs, c), d)) -> Less(bs, i, c, d):
  match z:
    case True{}:
      Inl{(i, is.wrong(Fl.State.run(i, bs, Ss.Call.step(bs, c)), q))}
    case False{}:
      +r = {run.more(i, bs, cs, g, Ss.Call.step(bs, c), q) : {Fl.State.run(i, bs, Ss.Call.step(bs, c)) == Fl.State.run(i, cs, Ss.Call.step(bs, c)) : Fl.Step}}
      +l = {call.more(c, bs, cs, grows(bs, cs, g), M.run.on(M.Step.is_wrong(Ss.Call.step(bs, c)), i, bs, Ss.Call.step(bs, c), {==}, q)) : {Ss.Call.step(bs, c) == Ss.Call.step(cs, c) : Fl.Step}}
      Inr{(%Equal.sym(Fl.Step, Fl.State.run(i, bs, Ss.Call.step(bs, c)), Fl.State.run(i, cs, Ss.Call.step(bs, c)), r) : {Ta.Step.tail(_) == Some{d} : Ta.MC()};
        %Equal.sym(Fl.Step, Ss.Call.step(bs, c), Ss.Call.step(cs, c), l) : {Ta.Step.tail(Fl.State.run(i, cs, _)) == Some{d} : Ta.MC()}; e)}

def less(+i: Nat, +bs: M.Bs(), +cs: M.Bs(), +g: Has(bs, cs), +c: Ss.Call, +d: Ss.Call, +e: J.At(i, cs, Ss.Call.step(cs, c), d)) -> Less(bs, i, c, d):
  less.if(M.Step.is_wrong(Fl.State.run(i, bs, Ss.Call.step(bs, c))), i, bs, cs, g, c, d, {==}, e)

# Other frames
# ------------

def start.above(z: Bool, +i: Nat, +bs: M.Bs(), +c: Fl.Code, +vs: Fl.Val, +fs: M.Fs(), a: Ss.Above(i, bs, Fl.Step.start(z, c, vs, fs), Ss.Step.frames(Fl.Step.start(z, c, vs, fs)))) -> Ss.Above(i, bs, Fl.Step.start(z, c, vs, fs), fs):
  match z:
    case True{}:
      a
    case False{}:
      P.above.wrong(i, bs, fs, a)

def enter.above(b: Maybe<&2, Fl.Block>, +i: Nat, +bs: M.Bs(), +w: Fl.Way, +vs: Fl.Val, +fs: M.Fs(), a: Ss.Above(i, bs, Fl.Step.enter(b, w, vs, fs), Ss.Step.frames(Fl.Step.enter(b, w, vs, fs)))) -> Ss.Above(i, bs, Fl.Step.enter(b, w, vs, fs), fs):
  match b:
    case Some{Fl.Block{_, +w2, +n, +c}}:
      start.above(Fl.Way.is_eq(w2, w) && Nat.is_eq(n, Fl.Val.length(vs)), i, bs, c, vs, fs, a)
    case None{}:
      P.above.wrong(i, bs, fs, a)

def app.above.if(y: Bool, z: Bool, +i: Nat, +bs: M.Bs(), +c: Fl.Code, +vs: Fl.Val, +fs: M.Fs(), a: Ss.Above(i, bs, Fl.Step.app.if(y, z, c, vs, fs), Ss.Step.frames(Fl.Step.app.if(y, z, c, vs, fs)))) -> Ss.Above(i, bs, Fl.Step.app.if(y, z, c, vs, fs), fs):
  match y:
    case True{}:
      start.above(z, i, bs, c, vs, fs, a)
    case False{}:
      P.above.stuck(i, bs, fs, a)

def app.above(b: Maybe<&2, Fl.Block>, +i: Nat, +bs: M.Bs(), +d: Bool, +vs: Fl.Val, +fs: M.Fs(), a: Ss.Above(i, bs, Fl.Step.app.enter(b, d, vs, fs), Ss.Step.frames(Fl.Step.app.enter(b, d, vs, fs)))) -> Ss.Above(i, bs, Fl.Step.app.enter(b, d, vs, fs), fs):
  match b:
    case Some{Fl.Block{_, Fl.Way.fun{+d2}, +n, +c}}:
      app.above.if(Nt.Bool.is_eq(d, d2), Nat.is_eq(n, Fl.Val.length(vs)), i, bs, c, vs, fs, a)
    case Some{Fl.Block{_, Fl.Way.run{}, _, _}}:
      P.above.wrong(i, bs, fs, a)
    case Some{Fl.Block{_, Fl.Way.exp{}, _, _}}:
      P.above.wrong(i, bs, fs, a)
    case Some{Fl.Block{_, Fl.Way.frame{}, _, _}}:
      P.above.wrong(i, bs, fs, a)
    case None{}:
      P.above.wrong(i, bs, fs, a)

# the path of a block (sim_spec.bend) stays above the frames of its call
def block.above(w: Fl.Way, +i: Nat, +bs: M.Bs(), +f: Nt.Fn, +vs: Fl.Val, +fs: M.Fs(), a: Ss.Above(i, bs, Ss.Call.step(bs, Ss.Call.block{f, w, vs, fs}), Ss.Step.frames(Ss.Call.step(bs, Ss.Call.block{f, w, vs, fs})))) ->
  Ss.Above(i, bs, Ss.Call.step(bs, Ss.Call.block{f, w, vs, fs}), fs):
  match w:
    case Fl.Way.fun{+d}:
      app.above(Fl.Block.find(bs, f), i, bs, d, vs, fs, a)
    case Fl.Way.run{}:
      enter.above(Fl.Block.find(bs, f), i, bs, Fl.Way.run{}, vs, fs, a)
    case Fl.Way.exp{}:
      enter.above(Fl.Block.find(bs, f), i, bs, Fl.Way.exp{}, vs, fs, a)
    case Fl.Way.frame{}:
      enter.above(Fl.Block.find(bs, f), i, bs, Fl.Way.frame{}, vs, fs, a)

# the program comes to the same call on the frames gs
def Moved(+bs: M.Bs(), +i: Nat, +c: Ss.Call, +d: Ss.Call, +fs: M.Fs(), +gs: M.Fs()) -> Data:
  J.Ex(Ss.Call, d0 => K.P2({d == L.Call.over(d0, fs) : Ss.Call}, J.At(i, bs, Ss.Call.step(bs, L.Call.over(c, gs)), L.Call.over(d0, gs))))

def moved.of(m: Ta.MC(), +bs: M.Bs(), +i: Nat, +c: Ss.Call, +d: Ss.Call, +fs: M.Fs(), +g: Fl.Frame, +gs: M.Fs(), +k: Fl.Code, +e: Fl.Val, +ks: M.Fs(), +em: {Ss.Tail.call(Fl.State{k, e, ks}) == m : Ta.MC()}, +o: {Lp.Over(m, fs) == Some{d} : Ta.MC()},
  +r: {Fl.State.run(i, bs, Ss.Call.step(bs, L.Call.over(c, Con{g, gs}))) == P.At(k, e, ks, Con{g, gs}) : Fl.Step}) -> Moved(bs, i, c, d, fs, Con{g, gs}):
  match m:
    case Some{+d0}:
      (d0, (Equal.sym(Ss.Call, L.Call.over(d0, fs), d, K.some.inj(Ss.Call, L.Call.over(d0, fs), d, o)),
        (%Equal.sym(Fl.Step, Fl.State.run(i, bs, Ss.Call.step(bs, L.Call.over(c, Con{g, gs}))), P.At(k, e, ks, Con{g, gs}), r) : {Ta.Step.tail(_) == Some{L.Call.over(d0, Con{g, gs})} : Ta.MC()};
          Equal.trans(Ta.MC(), Ss.Tail.call(Fl.State{k, e, P.On(ks, Con{g, gs})}), Lp.Over(Ss.Tail.call(Fl.State{k, e, ks}), Con{g, gs}), Some{L.Call.over(d0, Con{g, gs})}, Lp.tail.over(k, e, ks, Con{g, gs}),
            Equal.cong(Ta.MC(), Ta.MC(), z => Lp.Over(z, Con{g, gs}), Ss.Tail.call(Fl.State{k, e, ks}), Some{d0}, em)))))
    case None{}:
      K.none.some(Ss.Call, Moved(bs, i, c, d, fs, Con{g, gs}), d, o)

def moved.con(+bs: M.Bs(), +i: Nat, +c: Ss.Call, +d: Ss.Call, +f: Fl.Frame, +fs: M.Fs(), +g: Fl.Frame, +gs: M.Fs(), +k: Fl.Code, +e: Fl.Val, +hs: M.Fs(), +a: Ss.Above(i, bs, Ss.Call.step(bs, L.Call.over(c, Con{f, fs})), Con{f, fs}),
  +q: {Fl.State.run(i, bs, Ss.Call.step(bs, L.Call.over(c, Con{f, fs}))) == Fl.Step.next{Fl.State{k, e, hs}} : Fl.Step}, +t: {Ss.Tail.call(Fl.State{k, e, hs}) == Some{d} : Ta.MC()}, w: P.Over(hs, Con{f, fs})) -> Moved(bs, i, c, d, Con{f, fs}, Con{g, gs}):
  (+ks, +o) = w
  +z = Lp.starts.out(bs, c, Lp.starts(bs, c))
  +sf = {Lp.starts.at(bs, c, Lp.starts(bs, c), f, fs) : {Ss.Call.step(bs, L.Call.over(c, Con{f, fs})) == Ex.Out.step(bs, z, f, fs) : Fl.Step}}
  +sg = {Lp.starts.at(bs, c, Lp.starts(bs, c), g, gs) : {Ss.Call.step(bs, L.Call.over(c, Con{g, gs})) == Ex.Out.step(bs, z, g, gs) : Fl.Step}}
  +q2 = {(%o : {Fl.State.run(i, bs, Ss.Call.step(bs, L.Call.over(c, Con{f, fs}))) == Fl.Step.next{Fl.State{k, e, _}} : Fl.Step}; q) : {Fl.State.run(i, bs, Ss.Call.step(bs, L.Call.over(c, Con{f, fs}))) == P.At(k, e, ks, Con{f, fs}) : Fl.Step}}
  moved.of(Ss.Tail.call(Fl.State{k, e, ks}), bs, i, c, d, Con{f, fs}, g, gs, k, e, ks, {==},
    Equal.trans(Ta.MC(), Lp.Over(Ss.Tail.call(Fl.State{k, e, ks}), Con{f, fs}), Ss.Tail.call(Fl.State{k, e, P.On(ks, Con{f, fs})}), Some{d}, Equal.sym(Ta.MC(), Ss.Tail.call(Fl.State{k, e, P.On(ks, Con{f, fs})}), Lp.Over(Ss.Tail.call(Fl.State{k, e, ks}), Con{f, fs}), Lp.tail.over(k, e, ks, Con{f, fs})),
      (%o : {Ss.Tail.call(Fl.State{k, e, _}) == Some{d} : Ta.MC()}; t)),
    (%Equal.sym(Fl.Step, Ss.Call.step(bs, L.Call.over(c, Con{g, gs})), Ex.Out.step(bs, z, g, gs), sg) : {Fl.State.run(i, bs, _) == P.At(k, e, ks, Con{g, gs}) : Fl.Step};
      Lp.all(i, bs, z, k, e, ks, f, fs, (%sf : Ss.Above(i, bs, _, Con{f, fs}); a), (%sf : {Fl.State.run(i, bs, _) == P.At(k, e, ks, Con{f, fs}) : Fl.Step}; q2), g, gs)))

def over.nil(d: Ss.Call) -> {d == L.Call.over(d, Nil{}) : Ss.Call}:
  match d:
    case Ss.Call.done{+v}:
      {==}
    case Ss.Call.block{+f, +w, +vs, +js}:
      Equal.cong(M.Fs(), Ss.Call, x => Ss.Call.block{f, w, vs, x}, js, Fr.On(js, Nil{}), Equal.sym(M.Fs(), Fr.On(js, Nil{}), js, Fr.on.nil(js)))
    case Ss.Call.eval{+v, +js}:
      Equal.cong(M.Fs(), Ss.Call, x => Ss.Call.eval{v, x}, js, Fr.On(js, Nil{}), Equal.sym(M.Fs(), Fr.On(js, Nil{}), js, Fr.on.nil(js)))
    case Ss.Call.apply{+t, +f, +p, +js}:
      Equal.cong(M.Fs(), Ss.Call, x => Ss.Call.apply{t, f, p, x}, js, Fr.On(js, Nil{}), Equal.sym(M.Fs(), Fr.On(js, Nil{}), js, Fr.on.nil(js)))
    case Ss.Call.call{+t, +q, +f, +y, +js}:
      Equal.cong(M.Fs(), Ss.Call, x => Ss.Call.call{t, q, f, y, x}, js, Fr.On(js, Nil{}), Equal.sym(M.Fs(), Fr.On(js, Nil{}), js, Fr.on.nil(js)))

# a run that stays above the frames fs is the same on others. When fs is empty, so is gs
def moved(+bs: M.Bs(), +i: Nat, +c: Ss.Call, +d: Ss.Call, fs: M.Fs(), gs: M.Fs(), +n: {L.Frames.is_none(gs) == L.Frames.is_none(fs) : Bool}, +u: Fl.State, +a: Ss.Above(i, bs, Ss.Call.step(bs, L.Call.over(c, fs)), fs),
  +q: {Fl.State.run(i, bs, Ss.Call.step(bs, L.Call.over(c, fs))) == Fl.Step.next{u} : Fl.Step}, +t: {Ss.Tail.call(u) == Some{d} : Ta.MC()}) -> Moved(bs, i, c, d, fs, gs):
  match fs gs u:
    case Nil{} Nil{} +u0:
      (d, (over.nil(d), (%over.nil(d) : {Ta.Step.tail(Fl.State.run(i, bs, Ss.Call.step(bs, L.Call.over(c, Nil{})))) == Some{_} : Ta.MC()};
        %Equal.sym(Fl.Step, Fl.State.run(i, bs, Ss.Call.step(bs, L.Call.over(c, Nil{}))), Fl.Step.next{u0}, q) : {Ta.Step.tail(_) == Some{d} : Ta.MC()}; t)))
    case Con{+f, +fs0} Con{+g, +gs0} Fl.State{+k, +e, +hs}:
      moved.con(bs, i, c, d, f, fs0, g, gs0, k, e, hs, a, q, t, P.above.frames(i, bs, Ss.Call.step(bs, L.Call.over(c, Con{f, fs0})), k, e, hs, Con{f, fs0}, q, a))
    case Nil{} Con{+g, +gs0} +u0:
      K.ff(Moved(bs, i, c, d, Nil{}, Con{g, gs0}), n)
    case Con{+f, +fs0} Nil{} +u0:
      K.ft(Moved(bs, i, c, d, Con{f, fs0}, Nil{}), n)

# The source program
# ------------------

# what the source program does from c on the frames gs, where the role comes from c to d on the frames fs
def Source(+p: Fs.Prog, +c: Ss.Call, +d: Ss.Call, +fs: M.Fs(), +gs: M.Fs()) -> Data:
  Either<&2, &2, Vj.Wrong(Js.Raw(p), Ss.Call.step(Js.Raw(p), L.Call.over(c, gs))),
    J.Ex(Ss.Call, d0 => K.P2({d == L.Call.over(d0, fs) : Ss.Call}, J.Ex(Nat, m => {Fl.State.run(1n+m, Js.Raw(p), Ss.Call.step(Js.Raw(p), L.Call.over(c, gs))) == Ss.Call.step(Js.Raw(p), L.Call.over(d0, gs)) : Fl.Step})))>

def source.does(+p: Fs.Prog, +c: Ss.Call, +d: Ss.Call, +fs: M.Fs(), +gs: M.Fs(), +d0: Ss.Call, +e: {d == L.Call.over(d0, fs) : Ss.Call}, h: J.Does(Js.Raw(p), Ss.Call.step(Js.Raw(p), L.Call.over(c, gs)), L.Call.over(d0, gs))) -> Source(p, c, d, fs, gs):
  match h:
    case Inl{w}:
      Inl{w}
    case Inr{w}:
      Inr{(d0, (e, w))}

def source.wrong(+p: Fs.Prog, +c: Ss.Call, +d: Ss.Call, +fs: M.Fs(), +gs: M.Fs(), h: Vj.Else(Js.Raw(p), Ss.Call.step(Js.Raw(p), L.Call.over(c, gs)), Js.Raw(p), Ss.Call.step(Js.Raw(p), L.Call.over(c, gs)), Fl.Step.wrong{})) -> Source(p, c, d, fs, gs):
  match h:
    case Inl{w}:
      Inl{w}
    case Inr{w}:
      Inl{w}

def source.less(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Je.Ok(p), +i: Nat, +c: Ss.Call, +d: Ss.Call, +fs: M.Fs(), +gs: M.Fs(), +d0: Ss.Call, +e: {d == L.Call.over(d0, fs) : Ss.Call}, h: Less(Js.New(~limits, p), i, L.Call.over(c, gs), L.Call.over(d0, gs))) -> Source(p, c, d, fs, gs):
  match h:
    case Inl{w}:
      source.wrong(p, c, d, fs, gs, Vj.new.raw(~limits, p, Ss.Call.step(Js.Raw(p), L.Call.over(c, gs)), Ss.Call.step(Js.Mid(~limits, p), L.Call.over(c, gs)), Ss.Call.step(Js.New(~limits, p), L.Call.over(c, gs)), Fl.Step.wrong{}, {==},
        J.same.call(~limits, p, ok, L.Call.over(c, gs)), w))
    case Inr{w}:
      source.does(p, c, d, fs, gs, d0, e, J.comes.does(Js.Raw(p), Ss.Call.step(Js.Raw(p), L.Call.over(c, gs)), L.Call.over(d0, gs), J.both(~limits, p, ok, L.Call.over(c, gs), L.Call.over(d0, gs), i, w)))

def source.moved(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Je.Ok(p), +bs: M.Bs(), +has: Has(Js.New(~limits, p), bs), +i: Nat, +c: Ss.Call, +d: Ss.Call, +fs: M.Fs(), +gs: M.Fs(), h: Moved(bs, i, c, d, fs, gs)) -> Source(p, c, d, fs, gs):
  (+d0, r) = h
  (+e, +w) = r
  source.less(~limits, p, ok, i, c, d, fs, gs, d0, e, less(i, Js.New(~limits, p), bs, has, L.Call.over(c, gs), L.Call.over(d0, gs), w))

# LAW: a role with the blocks bs comes from the call c on the frames fs to the end u of a block that calls d, and does not touch fs.
# Then the source program comes from c on its frames gs to the same call on gs, or it is wrong
def the_source_does_it_too(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Je.Ok(p), +bs: M.Bs(), +has: Has(Js.New(~limits, p), bs), +i: Nat, +c: Ss.Call, +d: Ss.Call, +fs: M.Fs(), +gs: M.Fs(), +n: {L.Frames.is_none(gs) == L.Frames.is_none(fs) : Bool}, +u: Fl.State,
  +a: Ss.Above(i, bs, Ss.Call.step(bs, L.Call.over(c, fs)), fs), +q: {Fl.State.run(i, bs, Ss.Call.step(bs, L.Call.over(c, fs))) == Fl.Step.next{u} : Fl.Step}, +t: {Ss.Tail.call(u) == Some{d} : Ta.MC()}) -> Source(p, c, d, fs, gs):
  source.moved(~limits, p, ok, bs, has, i, c, d, fs, gs, moved(bs, i, c, d, fs, gs, n, u, a, q, t))

# The rows of a main
# ------------------

# the call c0 of n, and the rows that wait below it. None: n gives its value to the frame of a join
type Start is Data:
  Start{c: Ss.Call, rs: List<&2, Sa.Row>}

def Now.start(n: Sa.Now, rs: Rows()) -> Maybe<&2, Start>:
  match n rs:
    case Sa.Now.call{Ss.Call.done{v}} _:
      Some{Start{Ss.Call.done{v}, Nil{}}}
    case Sa.Now.call{c} rs0:
      Some{Start{L.Call.bare(c), rs0}}
    case Sa.Now.give{v} Nil{}:
      Some{Start{Ss.Call.done{v}, Nil{}}}
    case Sa.Now.give{v} Con{Sa.Row{Fl.Frame{f, vs}, None{}}, rest}:
      Some{Start{Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.con{v, vs}, Nil{}}, rest}}
    case Sa.Now.give{_} Con{Sa.Row{_, Some{_}}, _}:
      None{}

# frames that the block pushed: none has an offer yet
def Rows.push(js: M.Fs(), rs: Rows()) -> Rows():
  match js:
    case Nil{}:
      rs
    case Con{f, rest}:
      Con{Sa.Row{f, None{}}, Rows.push(rest, rs)}

# where the call d of a block is, above the rows rs
def Now.next(d: Ss.Call) -> Sa.Now:
  match d:
    case Ss.Call.done{v}:
      Sa.Now.give{v}
    case Ss.Call.block{f, w, vs, _}:
      Sa.Now.call{Ss.Call.block{f, w, vs, Nil{}}}
    case Ss.Call.eval{v, _}:
      Sa.Now.call{Ss.Call.eval{v, Nil{}}}
    case Ss.Call.apply{t, f, p, _}:
      Sa.Now.call{Ss.Call.apply{t, f, p, Nil{}}}
    case Ss.Call.call{t, q, f, x, _}:
      Sa.Now.call{Ss.Call.call{t, q, f, x, Nil{}}}

def push.role(js: M.Fs(), +b: Nat, +rs: Rows()) -> {Fr.On(js, Sa.Rows.role(b, rs)) == Sa.Rows.role(b, Rows.push(js, rs)) : M.Fs()}:
  match js:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      Equal.cong(M.Fs(), M.Fs(), x => Con{f, x}, Fr.On(rest, Sa.Rows.role(b, rs)), Sa.Rows.role(b, Rows.push(rest, rs)), push.role(rest, b, rs))

def push.real(js: M.Fs(), +rs: Rows()) -> {Fr.On(js, Sa.Rows.real(rs)) == Sa.Rows.real(Rows.push(js, rs)) : M.Fs()}:
  match js:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      Equal.cong(M.Fs(), M.Fs(), x => Con{f, x}, Fr.On(rest, Sa.Rows.real(rs)), Sa.Rows.real(Rows.push(rest, rs)), push.real(rest, rs))

# d above the frames fs, when gs are those that it pushed and fs
def next.on(d: Ss.Call, +fs: M.Fs(), +gs: M.Fs(), e: {Fr.On(L.Call.frames(d), fs) == gs : M.Fs()}) -> {L.Call.over(d, fs) == Sa.Now.on(Now.next(d), gs) : Ss.Call}:
  match d:
    case Ss.Call.done{+v}:
      Equal.cong(M.Fs(), Ss.Call, x => Ss.Give.call(v, x), fs, gs, e)
    case Ss.Call.block{+f, +w, +vs, +js}:
      Equal.cong(M.Fs(), Ss.Call, x => Ss.Call.block{f, w, vs, x}, Fr.On(js, fs), gs, e)
    case Ss.Call.eval{+v, +js}:
      Equal.cong(M.Fs(), Ss.Call, x => Ss.Call.eval{v, x}, Fr.On(js, fs), gs, e)
    case Ss.Call.apply{+t, +f, +p, +js}:
      Equal.cong(M.Fs(), Ss.Call, x => Ss.Call.apply{t, f, p, x}, Fr.On(js, fs), gs, e)
    case Ss.Call.call{+t, +q, +f, +y, +js}:
      Equal.cong(M.Fs(), Ss.Call, x => Ss.Call.call{t, q, f, y, x}, Fr.On(js, fs), gs, e)

def rows.none(+b: Nat, rs: Rows()) -> {L.Frames.is_none(Sa.Rows.real(rs)) == L.Frames.is_none(Sa.Rows.role(b, rs)) : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{Sa.Row{_, None{}}, _}:
      {==}
    case Con{Sa.Row{_, Some{Sa.Held{_, _, _, _, _}}}, _}:
      {==}

# n is the call c0 on the frames of rs0, for the role and for the source program
def Starts(+b: Nat, +n: Sa.Now, +rs: Rows(), +s: Start) -> Data:
  match s:
    case Start{+c, +rs0}:
      K.P2({Sa.Now.on(n, Sa.Rows.role(b, rs)) == L.Call.over(c, Sa.Rows.role(b, rs0)) : Ss.Call}, {Sa.Now.on(n, Sa.Rows.real(rs)) == L.Call.over(c, Sa.Rows.real(rs0)) : Ss.Call})

def May.start(m: Maybe<&2, Start>, +b: Nat, +n: Sa.Now, +rs: Rows()) -> Data:
  match m:
    case Some{+s}:
      Starts(b, n, rs, s)
    case None{}:
      Unit

def starts(+b: Nat, n: Sa.Now, rs: Rows()) -> May.start(Now.start(n, rs), b, n, rs):
  match n rs:
    case Sa.Now.call{Ss.Call.done{+v}} +rs0:
      ({==}, {==})
    case Sa.Now.call{Ss.Call.block{+f, +w, +vs, +js}} +rs0:
      ({==}, {==})
    case Sa.Now.call{Ss.Call.eval{+v, +js}} +rs0:
      ({==}, {==})
    case Sa.Now.call{Ss.Call.apply{+t, +f, +p, +js}} +rs0:
      ({==}, {==})
    case Sa.Now.call{Ss.Call.call{+t, +q, +f, +x, +js}} +rs0:
      ({==}, {==})
    case Sa.Now.give{+v} Nil{}:
      ({==}, {==})
    case Sa.Now.give{+v} Con{Sa.Row{Fl.Frame{+f, +vs}, None{}}, +rest}:
      ({==}, {==})
    case Sa.Now.give{+v} Con{Sa.Row{+f, Some{+h}}, +rest}:
      Unit{}

# the source program goes from n to the next call with the role, or it is wrong. js: the frames that the block pushed
def Next(+p: Fs.Prog, +b: Nat, +n: Sa.Now, +rs: Rows(), +rs0: Rows(), +d: Ss.Call) -> Data:
  Either<&2, &2, Vj.Wrong(Js.Raw(p), Ss.Call.step(Js.Raw(p), Sa.Now.on(n, Sa.Rows.real(rs)))),
    J.Ex(Sa.Now, n2 => J.Ex(M.Fs(), js => K.P2({d == Sa.Now.on(n2, Sa.Rows.role(b, Rows.push(js, rs0))) : Ss.Call},
      J.Ex(Nat, m => {Fl.State.run(1n+m, Js.Raw(p), Ss.Call.step(Js.Raw(p), Sa.Now.on(n, Sa.Rows.real(rs)))) == Ss.Call.step(Js.Raw(p), Sa.Now.on(n2, Sa.Rows.real(Rows.push(js, rs0)))) : Fl.Step}))))>

def next.of(+p: Fs.Prog, +b: Nat, +n: Sa.Now, +rs: Rows(), +rs0: Rows(), +c: Ss.Call, +d: Ss.Call, +e: {Sa.Now.on(n, Sa.Rows.real(rs)) == L.Call.over(c, Sa.Rows.real(rs0)) : Ss.Call}, h: Source(p, c, d, Sa.Rows.role(b, rs0), Sa.Rows.real(rs0))) -> Next(p, b, n, rs, rs0, d):
  match h:
    case Inl{w}:
      Inl{(%Equal.sym(Ss.Call, Sa.Now.on(n, Sa.Rows.real(rs)), L.Call.over(c, Sa.Rows.real(rs0)), e) : Vj.Wrong(Js.Raw(p), Ss.Call.step(Js.Raw(p), _)); w)}
    case Inr{Tuple{+d0, Tuple{+a, Tuple{+m, +w}}}}:
      +js = L.Call.frames(d0)
      Inr{(Now.next(d0), (js, (Equal.trans(Ss.Call, d, L.Call.over(d0, Sa.Rows.role(b, rs0)), Sa.Now.on(Now.next(d0), Sa.Rows.role(b, Rows.push(js, rs0))), a, next.on(d0, Sa.Rows.role(b, rs0), Sa.Rows.role(b, Rows.push(js, rs0)), push.role(js, b, rs0))),
        (m, (%Equal.sym(Ss.Call, Sa.Now.on(n, Sa.Rows.real(rs)), L.Call.over(c, Sa.Rows.real(rs0)), e) : {Fl.State.run(1n+m, Js.Raw(p), Ss.Call.step(Js.Raw(p), _)) == Ss.Call.step(Js.Raw(p), Sa.Now.on(Now.next(d0), Sa.Rows.real(Rows.push(js, rs0)))) : Fl.Step};
          %next.on(d0, Sa.Rows.real(rs0), Sa.Rows.real(Rows.push(js, rs0)), push.real(js, rs0)) : {Fl.State.run(1n+m, Js.Raw(p), Ss.Call.step(Js.Raw(p), L.Call.over(c, Sa.Rows.real(rs0)))) == Ss.Call.step(Js.Raw(p), _) : Fl.Step}; w)))))}

# LAW: a main is at n with the rows rs, and its block comes to its end u, which calls d. Then d is a call n2 with the rows of rs and
# those that the block pushed, and the source program comes to n2 with its own frames of these rows; or it is wrong
def a_block_goes_the_same(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Je.Ok(p), +bs: M.Bs(), +has: Has(Js.New(~limits, p), bs), +b: Nat, +n: Sa.Now, +rs: Rows(), +c: Ss.Call, +rs0: Rows(), +s: {Now.start(n, rs) == Some{Start{c, rs0}} : Maybe<&2, Start>}, +i: Nat, +d: Ss.Call, +u: Fl.State,
  +a: Ss.Above(i, bs, Ss.Call.step(bs, Sa.Now.on(n, Sa.Rows.role(b, rs))), Sa.Rows.role(b, rs0)), +q: {Fl.State.run(i, bs, Ss.Call.step(bs, Sa.Now.on(n, Sa.Rows.role(b, rs)))) == Fl.Step.next{u} : Fl.Step}, +t: {Ss.Tail.call(u) == Some{d} : Ta.MC()}) -> Next(p, b, n, rs, rs0, d):
  +g = {(%s : May.start(_, b, n, rs); starts(b, n, rs)) : Starts(b, n, rs, Start{c, rs0})}
  +e1 = {K.p2.fst({Sa.Now.on(n, Sa.Rows.role(b, rs)) == L.Call.over(c, Sa.Rows.role(b, rs0)) : Ss.Call}, {Sa.Now.on(n, Sa.Rows.real(rs)) == L.Call.over(c, Sa.Rows.real(rs0)) : Ss.Call}, g) : {Sa.Now.on(n, Sa.Rows.role(b, rs)) == L.Call.over(c, Sa.Rows.role(b, rs0)) : Ss.Call}}
  +e2 = {K.p2.snd({Sa.Now.on(n, Sa.Rows.role(b, rs)) == L.Call.over(c, Sa.Rows.role(b, rs0)) : Ss.Call}, {Sa.Now.on(n, Sa.Rows.real(rs)) == L.Call.over(c, Sa.Rows.real(rs0)) : Ss.Call}, g) : {Sa.Now.on(n, Sa.Rows.real(rs)) == L.Call.over(c, Sa.Rows.real(rs0)) : Ss.Call}}
  next.of(p, b, n, rs, rs0, c, d, e2, the_source_does_it_too(~limits, p, ok, bs, has, i, c, d, Sa.Rows.role(b, rs0), Sa.Rows.real(rs0), rows.none(b, rs0), u,
    (%e1 : Ss.Above(i, bs, Ss.Call.step(bs, _), Sa.Rows.role(b, rs0)); a), (%e1 : {Fl.State.run(i, bs, Ss.Call.step(bs, _)) == Fl.Step.next{u} : Fl.Step}; q), t))

# with the limits of a target, so that the solver sees it
def wasm.block(+p: Fs.Prog, +ok: Je.Ok(p), +bs: M.Bs(), +has: Has(Js.New(~Tune.limits(), p), bs), +b: Nat, +n: Sa.Now, +rs: Rows(), +c: Ss.Call, +rs0: Rows(), +s: {Now.start(n, rs) == Some{Start{c, rs0}} : Maybe<&2, Start>}, +i: Nat, +d: Ss.Call, +u: Fl.State,
  +a: Ss.Above(i, bs, Ss.Call.step(bs, Sa.Now.on(n, Sa.Rows.role(b, rs))), Sa.Rows.role(b, rs0)), +q: {Fl.State.run(i, bs, Ss.Call.step(bs, Sa.Now.on(n, Sa.Rows.role(b, rs)))) == Fl.Step.next{u} : Fl.Step}, +t: {Ss.Tail.call(u) == Some{d} : Ta.MC()}) -> Next(p, b, n, rs, rs0, d):
  a_block_goes_the_same(~Tune.limits(), p, ok, bs, has, b, n, rs, c, rs0, s, i, d, u, a, q, t)
