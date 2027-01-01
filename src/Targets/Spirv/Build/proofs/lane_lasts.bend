# The last function on the way of a lane
# ======================================
#
# What a noted run (./noted) says at its end, for Next.call and Next.end of ./lanes_block.bend. Said: a run ends with the jump that makes the call c, and its frames are frames of c. said.run: so the run that may make only these frames ends
# with the same jump. outs: a run without a word for a number ends in Rt.output.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Native/proofs/leg.bend as Leg
import ../../../../Compiler/Native/proofs/hop.bend as Ho
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/checked_hop.bend as Hc
import ../../../../Compiler/Native/proofs/logged.bend as Lg
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/done_slot.bend as Dz
import ../../../../Compiler/Select/proofs/done_loop.bend as Do
import ../../../../Program/impl.bend as Pg
import ../../../../Compiler/Select/proofs/sim_memory.bend as Sm
import ../../../../Compiler/Select/proofs/sim_entry.bend as E
import ../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Flow/proofs/view.bend as Vf
import ../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../Compiler/Select/proofs/own/sim_entry.bend as EQ
import ../../../../Compiler/Select/proofs/own/sim_env.bend as SeQ
import ../../../../Compiler/Select/proofs/own/sim_pt.bend as SpQ
import ../../../../Compiler/Select/proofs/own/frames_good.bend as SgQ
import ../../../shared/roles/proofs/any/fine.bend as Hv
import ./lane/since.bend as NwQ
import ./lane/sim_spec.bend as Ss9Q
import ./noted/sim_spec.bend as No
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_last.bend as La
import ./lane_tops.bend as Tp
import ./lane_new.bend as Nw
import ./lane_ruled.bend as Ru
import ./lane_mute.bend as Mu
import ./lane_comes.bend as Co

def Words() -> Data:
  List<&2, Nt.Wd>

def Funs() -> Data:
  List<&2, Nt.Fun>

def Adrs() -> Data:
  List<&2, Nat>

# The frames of the next call
# ---------------------------

# The run with the result nr made some frames of the call c, above the k ones that waited, and then the jump g. Its last frame, if it made one, is in no cell that h0 knows
def Said(+own9: Ow.Own, +h0: Ss.Here, +k: Nat, +nr: Nt.Res, +g: Nt.Res, +c: Ss.Call, +ws: Words(), +m: Words()) -> Data:
  Hp.Ex(Adrs(), as => Gc.And({nr == Lg.Logs(as, g) : Nt.Res}, Gc.And(Gc.Alt(Gc.Le(Tp.Len(S.Call.frames(c)), k), Nw.Fresh(own9, h0, N.Call.word(c, ws))), La.News(as, c, m, N.Call.word(c, ws), k))))

def top.new(as: Adrs(), +own9: Ow.Own, +h0: Ss.Here, +m: Words(), +v: Nt.Wd, +w: Nt.Wd, +l: Nat, +n: Nat, f: Nw.New(own9, h0, as, v), tr: Tp.Track(as, m, v, w, l, n)) -> Gc.Alt(Gc.Le(l, n), Nw.Fresh(own9, h0, v)):
  match as f tr:
    case Nil{} _ Tuple{_, e}:
      Inl{(%e : Gc.Le(l, _); K.le.refl(l))}
    case Con{+a, +rest} Inl{z} _:
      Nw.con.none(Gc.Alt(Gc.Le(l, n), Nw.Fresh(own9, h0, v)), a, rest, z)
    case Con{_, _} Inr{g} _:
      Inr{g}

def said.top(+own9: Ow.Own, +h0: Ss.Here, +t: Tp.Top, +k: Nat, +e9: {Tp.Top.len(t) == k : Nat}, +nr: Nt.Res, +g: Nt.Res, +c: Ss.Call, +ws: Words(), +h: Ss.Here, a: No.Made(own9, h0, t, nr, g, c, ws, h)) -> Said(own9, h0, k, nr, g, c, ws, Tp.Here.mem(h)):
  (+as, ((e, f), +tr)) = a
  %e9 : Said(own9, h0, _, nr, g, c, ws, Tp.Here.mem(h))
  (as, (e, (top.new(as, own9, h0, Tp.Here.mem(h), N.Call.word(c, ws), Tp.Top.word(t), Tp.Len(S.Call.frames(c)), Tp.Top.len(t), f, tr), Tp.news(as, c, Tp.Here.mem(h), N.Call.word(c, ws), Tp.Top.word(t), Tp.Top.len(t), Tp.Top.len(t), K.le.refl(Tp.Top.len(t)), tr))))

def Fms() -> Data:
  List<&2, Fl.Frame>

def Len(fs: Fms()) -> Nat:
  List.length(&2, Fl.Frame, fs)

def sub.self(n: Nat) -> {Nat.sub(n, n) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      sub.self(p)

def one.news(+c: Ss.Call, +m: Words(), +v: Nt.Wd, +f: Fl.Frame, +fs: Fms(), +e: {S.Call.frames(c) == Con{f, fs} : Fms()}) -> La.News([Ck.Adr(v, 0n)], c, m, v, Len(fs)):
  (f, (fs, ((Nil{}, e), (K.le.refl(Len(fs)), ((%Equal.sym(Fms(), S.Call.frames(c), Con{f, fs}, e) : {Ck.Adr(N.Frame.down(Nat.sub(Len(_), 1n+Len(fs)), m, v), 0n) == Ck.Adr(v, 0n) : Nat};
    %Equal.sym(Nat, Nat.sub(Len(fs), Len(fs)), 0n, sub.self(Len(fs))) : {Ck.Adr(N.Frame.down(_, m, v), 0n) == Ck.Adr(v, 0n) : Nat}; {==}), Unit{})))))

def said.one(+own9: Ow.Own, +h0: Ss.Here, +l: Fms(), +nr: Nt.Res, +g: Nt.Res, +c: Ss.Call, +ws: Words(), +m: Words(), a: No.Made.one(own9, h0, l, nr, g, c, ws)) -> Said(own9, h0, Len(l), nr, g, c, ws, m):
  match a:
    case Inl{Tuple{e, le}}:
      (Nil{}, (e, (Inl{le}, Unit{})))
    case Inr{Tuple{+w, Tuple{+e, Tuple{+n, Tuple{+q, Tuple{+f, +i}}}}}}:
      ([Ck.Adr(N.Call.word(c, ws), 0n)], ((%Equal.sym(Nt.Wd, N.Call.word(c, ws), w, q) : {nr == Lg.Logs([Ck.Adr(_, 0n)], g) : Nt.Res}; e), (Inr{(%Equal.sym(Nt.Wd, N.Call.word(c, ws), w, q) : Nw.Fresh(own9, h0, _); n)}, one.news(c, m, N.Call.word(c, ws), f, l, i))))

# Is.call and Is.callk of ./noted, with Said
def Is.said(+own9: Ow.Own, +h0: Ss.Here, +x: Ss.Fix, +k: Nat, +c: Ss.Call, +p: Nat, +nr: Nt.Res) -> Data:
  Hp.Ex(Ss.Go, o => Hp.Ex(Words(), ws => Hp.Ex(Ss.Here, h => Gc.And(Said(own9, h0, k, nr, Ss9Q.Go.leg(p, o, ws, SsQ.Here.state(own9, h)), c, ws, Tp.Here.mem(h)),
    Gc.And(Gc.And({Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, Ss.T(Ss.Go.suits(o, c))), Gc.And(SsQ.Here.tight(own9, x, h), Gc.And(SsQ.Here.all(own9, h, Ss.Call.trees(c), ws), Gc.And(Ss.T(SgQ.Call.good(own9, c)), NwQ.Since(own9, x, h0, h)))))))))

def is.top(+own9: Ow.Own, +t: Tp.Top, +k: Nat, +e9: {Tp.Top.len(t) == k : Nat}, +gs: Funs(), +h0: Ss.Here, +x: Ss.Fix, +c: Ss.Call, +p: Nat, +nr: Nt.Res, a: No.Is.callk(own9, t, gs, h0, x, c, p, nr)) -> Is.said(own9, h0, x, k, c, p, nr):
  (+o, (+ws, (+h, (m, r)))) = a
  (o, (ws, (h, (said.top(own9, h0, t, k, e9, nr, Ss9Q.Go.leg(p, o, ws, SsQ.Here.state(own9, h)), c, ws, h, m), r))))

def is.one(+own9: Ow.Own, +gs: Funs(), +h0: Ss.Here, +x: Ss.Fix, +l: Fms(), +c: Ss.Call, +p: Nat, +nr: Nt.Res, a: No.Is.call(own9, gs, h0, x, l, c, p, nr)) -> Is.said(own9, h0, x, Len(l), c, p, nr):
  (+o, (+ws, (+h, (m, r)))) = a
  (o, (ws, (h, (said.one(own9, h0, l, nr, Ss9Q.Go.leg(p, o, ws, SsQ.Here.state(own9, h)), c, ws, Tp.Here.mem(h), m), r))))

# The run that may make only these frames
# ---------------------------------------

# each address of xs is one of as
def Subs(xs: Adrs(), +as: Adrs()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+a, rest}:
      Gc.And(Ru.Yes(Ck.Among(as, a)), Subs(rest, as))

def or.right(a: Bool, +b: Bool, h: Ru.Yes(b)) -> Ru.Yes(Bool.or(a, b)):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def subs.more(xs: Adrs(), +as: Adrs(), +b: Nat, h: Subs(xs, as)) -> Subs(xs, Con{b, as}):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+a, +rest} Tuple{h1, h2}:
      (or.right(Nat.is_eq(b, a), Ck.Among(as, a), h1), subs.more(rest, as, b, h2))

def or.left(-a: Bool, +b: Bool, h: {a == True{} : Bool}) -> Ru.Yes(Bool.or(a, b)):
  %Equal.sym(Bool, a, True{}, h) : Ru.Yes(Bool.or(_, b))
  {==}

def subs.self(as: Adrs()) -> Subs(as, as):
  match as:
    case Nil{}:
      Unit{}
    case Con{+a, +rest}:
      (or.left(Nat.is_eq(a, a), Ck.Among(rest, a), K.eq.refl(a)), subs.more(rest, rest, a, subs.self(rest)))

def lands.at(n: Nat, +a: Nat, +ws: Words(), +as: Adrs(), +y: Ru.Yes(Ck.Among(as, a)), h: Ru.Lands.at(n, ws, as)) -> Ru.Lands.wd(Lg.Note.at(n, a, ws), as):
  match n:
    case 0n:
      h
    case 1n+_:
      (y, h)

def lands.wd(w: Nt.Wd, +a: Nat, +as: Adrs(), +y: Ru.Yes(Ck.Among(as, a)), h: Ru.Lands.wd(w, as)) -> Ru.Lands.wd(Lg.Note.wd(w, a), as):
  match w:
    case Nt.Wd.flat{+ws, +n}:
      lands.at(n, a, ws, as, y, h)
    case Nt.Wd.ptr{_, _, _, _}:
      h
    case Nt.Wd.ctor{_}:
      h
    case Nt.Wd.odd{_}:
      h
    case Nt.Wd.lab{_}:
      h
    case Nt.Wd.rfl{}:
      h
    case Nt.Wd.opq{}:
      h
    case Nt.Wd.nil{}:
      h
    case Nt.Wd.nat{_}:
      h
    case Nt.Wd.word{_, _}:
      h
    case Nt.Wd.u32{_}:
      h
    case Nt.Wd.fun{_}:
      h
    case Nt.Wd.exp{_}:
      h
    case Nt.Wd.none{}:
      h
    case Nt.Wd.hdr{_, _}:
      h
    case Nt.Wd.fwd{_}:
      h
    case Nt.Wd.adr{_}:
      h
    case Nt.Wd.num{_}:
      h
    case Nt.Wd.arr{_, _, _, _}:
      h
    case Nt.Wd.slot{_, _}:
      h
    case Nt.Wd.raw{_}:
      h

def lands.note(r: Nt.Res, +a: Nat, +as: Adrs(), +y: Ru.Yes(Ck.Among(as, a)), h: Ru.Lands(r, as)) -> Ru.Lands(Lg.Note(r, a), as):
  match r:
    case Nt.Res.ret{+w, _}:
      lands.wd(w, a, as, y, h)
    case Nt.Res.trap{}:
      h
    case Nt.Res.wrong{}:
      h
    case Nt.Res.more{}:
      h

def lands.logs(xs: Adrs(), +as: Adrs(), +g: Nt.Res, s: Subs(xs, as), +h: Ru.Lands(g, as)) -> Ru.Lands(Lg.Logs(xs, g), as):
  match xs s:
    case Nil{} _:
      h
    case Con{+a, +rest} Tuple{+y, s2}:
      lands.note(Lg.Logs(rest, g), a, as, y, lands.logs(rest, as, g, s2, h))

def leg.lands(o: Ss.Go, +j: Nat, +us: Words(), +s: Nt.State, +as: Adrs()) -> Ru.Lands(Ss9Q.Go.leg(j, o, us, s), as):
  match o:
    case Ss.Go.jump{_}:
      Unit{}
    case Ss.Go.goto{_}:
      Unit{}

def leg.strip(o: Ss.Go, +j: Nat, +us: Words(), +s: Nt.State) -> {Lg.Strip(Ss9Q.Go.leg(j, o, us, s)) == Ss9Q.Go.leg(j, o, us, s) : Nt.Res}:
  match o:
    case Ss.Go.jump{_}:
      {==}
    case Ss.Go.goto{_}:
      {==}

# the jump, when the program has the function f with the code b
def leg.hop(o: Ss.Go, +j: Nat, +f: Nt.Fn, +us: Words(), +s: Nt.State, +fs: Funs(), +b: Nt.Ins, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +code: {Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, us)) == Some{b} : Maybe<&2, Nt.Ins>}) ->
  {Ru.Hop(Ss9Q.Go.leg(j, o, us, s), fs) == Ho.tail(j, f, us, s) : Nt.Res}:
  match o:
    case Ss.Go.jump{+f1}:
      %Equal.sym(Nt.Fn, f1, f, K.some.inj(Nt.Fn, f1, f, names)) : {Ru.Hop(Ss9Q.Go.leg(j, Ss.Go.jump{_}, us, s), fs) == Ho.tail(j, f, us, s) : Nt.Res}
      %Equal.sym(Maybe<&2, Nt.Ins>, Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, us)), Some{b}, code) : {Nt.Res.code(_, c => Ho.tail(j, f, us, s)) == Ho.tail(j, f, us, s) : Nt.Res}
      {==}
    case Ss.Go.goto{+w}:
      %Equal.sym(Maybe<&2, Nt.Fn>, Nt.Wd.fn(w), Some{f}, names) : {Nt.Res.goto(Nt.Fun.named(fs, _), List.length(&2, Nt.Wd, us), c => Ho.tail(j, Ho.Name(_), us, s)) == Ho.tail(j, f, us, s) : Nt.Res}
      Equal.trans(Nt.Res, Nt.Res.goto(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, us), c => Ho.tail(j, f, us, s)), Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, us)), c => Ho.tail(j, f, us, s)), Ho.tail(j, f, us, s),
        P.goto(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, us), c => Ho.tail(j, f, us, s), b, code),
        (%Equal.sym(Maybe<&2, Nt.Ins>, Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, us)), Some{b}, code) : {Nt.Res.code(_, c => Ho.tail(j, f, us, s)) == Ho.tail(j, f, us, s) : Nt.Res}; {==}))

# FACT
def said.run(+n: Nat, +c0: Nt.Ins, +ls: Words(), +s: Nt.State, +fs: Funs(), +all: Ru.Stills(Lg.Helpers(), fs), +as: Adrs(), +o: Ss.Go, +j: Nat, +f: Nt.Fn, +us: Words(), +s2: Nt.State, +b: Nt.Ins, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +code: {Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, us)) == Some{b} : Maybe<&2, Nt.Ins>},
  +e: {Lg.run(n, c0, ls, s, fs) == Lg.Logs(as, Ss9Q.Go.leg(j, o, us, s2)) : Nt.Res}) -> {Hc.run(La.Frames.only(as), n, c0, ls, s, fs) == Ho.tail(j, f, us, s2) : Nt.Res}:
  +g = Ss9Q.Go.leg(j, o, us, s2)
  Equal.trans(Nt.Res, Hc.run(La.Frames.only(as), n, c0, ls, s, fs), Ru.Hopd(Lg.run(n, c0, ls, s, fs), fs), Ho.tail(j, f, us, s2),
    Ru.ruled(n, c0, as, fs, all, ls, s, (%Equal.sym(Nt.Res, Lg.run(n, c0, ls, s, fs), Lg.Logs(as, g), e) : Ru.Lands(_, as); lands.logs(as, as, g, subs.self(as), leg.lands(o, j, us, s2, as)))),
    (%Equal.sym(Nt.Res, Lg.run(n, c0, ls, s, fs), Lg.Logs(as, g), e) : {Ru.Hop(Lg.Strip(_), fs) == Ho.tail(j, f, us, s2) : Nt.Res};
      Equal.trans(Nt.Res, Ru.Hop(Lg.Strip(Lg.Logs(as, g)), fs), Ru.Hop(g, fs), Ho.tail(j, f, us, s2), Equal.cong(Nt.Res, Nt.Res, z => Ru.Hop(z, fs), Lg.Strip(Lg.Logs(as, g)), g, Equal.trans(Nt.Res, Lg.Strip(Lg.Logs(as, g)), Lg.Strip(g), g, Lg.strip.logs(as, g), leg.strip(o, j, us, s2))),
        leg.hop(o, j, f, us, s2, fs, b, names, code))))

# the plain run up to its jump
def said.leg(+n: Nat, +c0: Nt.Ins, +ls: Words(), +s: Nt.State, +fs: Funs(), +as: Adrs(), +o: Ss.Go, +j: Nat, +us: Words(), +s2: Nt.State, +e: {Lg.run(n, c0, ls, s, fs) == Lg.Logs(as, Ss9Q.Go.leg(j, o, us, s2)) : Nt.Res}) -> {Leg.run(n, c0, ls, s, fs) == Ss9Q.Go.leg(j, o, us, s2) : Nt.Res}:
  +g = Ss9Q.Go.leg(j, o, us, s2)
  Equal.trans(Nt.Res, Leg.run(n, c0, ls, s, fs), Lg.Strip(Lg.run(n, c0, ls, s, fs)), g, Lg.strip(n, c0, ls, s, fs), (%Equal.sym(Nt.Res, Lg.run(n, c0, ls, s, fs), Lg.Logs(as, g), e) : {Lg.Strip(_) == g : Nt.Res}; Equal.trans(Nt.Res, Lg.Strip(Lg.Logs(as, g)), Lg.Strip(g), g, Lg.strip.logs(as, g), leg.strip(o, j, us, s2))))

# The end in Rt.output
# --------------------

def Ls() -> Words():
  Nt.Wds.snoc(Sm.Args(), Nt.Wd.ctor{Pg.Program.name.nil()})

def Out(+c: Nt.Ins, +d: Nt.Ins) -> Nt.Ins:
  Rt.Ctor(Rt.L(0n), Hv.Read(c, d))

def out.nil(p: Nat, s: Nt.State, s2: Nt.State, +fs: Funs(), +e: {Nt.State.store(s, 0n, Sm.Slot()) == Some{s2} : Maybe<&2, Nt.State>}) -> {Ho.run(p, Dz.Nil.code(), Ls(), s, fs) == Ho.done(Nt.Status.memory(), s2) : Nt.Res}:
  match p s s2:
    case 0n Nt.State{+m, +g, +a, +b, +o} Nt.State{+m2, +g2, +a2, +b2, +o2}:
      %Equal.sym(Maybe<&2, Nt.State>, Nt.State.store(Nt.State{m, g, a, b, o}, 0n, Sm.Slot()), Some{Nt.State{m2, g2, a2, b2, o2}}, e) : {Nt.Res.state(_, u => Ho.run(0n, Nt.Ins.ret{Rt.L(3n)}, Ls(), u, fs)) == Ho.done(Nt.Status.memory(), Nt.State{m2, g2, a2, b2, o2}) : Nt.Res}
      {==}
    case 1n+(+q) Nt.State{+m, +g, +a, +b, +o} Nt.State{+m2, +g2, +a2, +b2, +o2}:
      %Equal.sym(Maybe<&2, Nt.State>, Nt.State.store(Nt.State{m, g, a, b, o}, 0n, Sm.Slot()), Some{Nt.State{m2, g2, a2, b2, o2}}, e) : {Nt.Res.state(_, u => Ho.run(1n+q, Nt.Ins.ret{Rt.L(3n)}, Ls(), u, fs)) == Ho.done(Nt.Status.memory(), Nt.State{m2, g2, a2, b2, o2}) : Nt.Res}
      {==}

def out.last(p: Nat, s: Nt.State, +fs: Funs(), +c: Nt.Ins) -> {Ho.run(p, Rt.If.ctor(Pg.Program.name.nil(), 0n, Rt.L(4n), c, Sl.Ins.stuck()), Ls(), s, fs) == Ho.run(p, c, Ls(), s, fs) : Nt.Res}:
  match p s:
    case 0n Nt.State{_, _, _, _, _}:
      {==}
    case 1n+_ Nt.State{_, _, _, _, _}:
      {==}

def out.more(p: Nat, s: Nt.State, +fs: Funs(), +q: Nt.Ins) -> {Ho.run(p, Rt.Eq(Rt.L(3n), Rt.W(Nt.Status.more()), q, Dz.Nil.code()), Ls(), s, fs) == Ho.run(p, Dz.Nil.code(), Ls(), s, fs) : Nt.Res}:
  match p s:
    case 0n Nt.State{_, _, _, _, _}:
      {==}
    case 1n+_ Nt.State{_, _, _, _, _}:
      {==}

def out.rest(+p: Nat, +s: Nt.State, +fs: Funs(), +d: Nt.Ins, t: Hv.Tail(d)) -> {Ho.run(p, d, Ls(), s, fs) == Ho.run(p, Dz.Nil.code(), Ls(), s, fs) : Nt.Res}:
  match t:
    case Inl{e}:
      %Equal.sym(Nt.Ins, d, Do.Last.code(), e) : {Ho.run(p, _, Ls(), s, fs) == Ho.run(p, Dz.Nil.code(), Ls(), s, fs) : Nt.Res}
      out.last(p, s, fs, Dz.Nil.code())
    case Inr{Tuple{+q, e}}:
      +c = {Rt.Eq(Rt.L(3n), Rt.W(Nt.Status.more()), q, Dz.Nil.code()) : Nt.Ins}
      %Equal.sym(Nt.Ins, d, Rt.If.ctor(Pg.Program.name.nil(), 0n, Rt.L(4n), c, Sl.Ins.stuck()), e) : {Ho.run(p, _, Ls(), s, fs) == Ho.run(p, Dz.Nil.code(), Ls(), s, fs) : Nt.Res}
      Equal.trans(Nt.Res, Ho.run(p, Rt.If.ctor(Pg.Program.name.nil(), 0n, Rt.L(4n), c, Sl.Ins.stuck()), Ls(), s, fs), Ho.run(p, c, Ls(), s, fs), Ho.run(p, Dz.Nil.code(), Ls(), s, fs), out.last(p, s, fs, c), out.more(p, s, fs, q))

def out.read(p: Nat, s: Nt.State, +fs: Funs(), +c: Nt.Ins, +d: Nt.Ins) -> {Ho.run(p, Out(c, d), Sm.Args(), s, fs) == Ho.run(p, d, Ls(), s, fs) : Nt.Res}:
  match p s:
    case 0n Nt.State{_, _, _, _, _}:
      {==}
    case 1n+_ Nt.State{_, _, _, _, _}:
      {==}

def out.run(+p: Nat, +s: Nt.State, +s2: Nt.State, +fs: Funs(), +c: Nt.Ins, +d: Nt.Ins, t: Hv.Tail(d), +e: {Nt.State.store(s, 0n, Sm.Slot()) == Some{s2} : Maybe<&2, Nt.State>}) -> {Ho.run(p, Out(c, d), Sm.Args(), s, fs) == Ho.done(Nt.Status.memory(), s2) : Nt.Res}:
  Equal.trans(Nt.Res, Ho.run(p, Out(c, d), Sm.Args(), s, fs), Ho.run(p, d, Ls(), s, fs), Ho.done(Nt.Status.memory(), s2), out.read(p, s, fs, c, d), Equal.trans(Nt.Res, Ho.run(p, d, Ls(), s, fs), Ho.run(p, Dz.Nil.code(), Ls(), s, fs), Ho.done(Nt.Status.memory(), s2), out.rest(p, s, fs, d, t), out.nil(p, s, s2, fs, e)))

def out.store(+own9: Ow.Own, x: Ss.Fix, h: Ss.Here, fine: SsQ.Fix.fine(own9, x), live: SsQ.Here.live(own9, x, h)) -> Hp.Ex(Nt.State, k => {Nt.State.store(SsQ.Here.state(own9, h), 0n, Sm.Slot()) == Some{k} : Maybe<&2, Nt.State>}):
  match x h fine live:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, +r, +g, +new, +old} Tuple{+yf, _} Tuple{+lv, _}:
      +end0 = Ow.Top(g)
      +ee = L.fst(Gc.Le(4n, end0), Gc.Le(Hp.Regs.most(y, r), end0), Ow.top.of(own9, y, yf, q, max, r, g, new, old, lv))
      +k = {Ss.Here{Nt.Wds.set(m, 0n, Sm.Slot()), r, g, new, old} : Ss.Here}
      (SsQ.Here.state(own9, k), Ow.store(own9, y, q, max, m, r, g, new, old, lv, 0n, Sm.Slot(), M.lt.of(0n, end0, K.le.trans(1n, 4n, end0, {==}, ee)), {==}))

# the run nr goes on with Rt.output, which ends in the state k
def Out.at(+own9: Ow.Own, +fs: Funs(), +x: Ss.Fix, +r: Nt.Res) -> Data:
  Hp.Ex(Nat, q => Hp.Ex(Ss.Here, h => Hp.Ex(Nt.Ins, d => Hp.Ex(Nt.State, k => Gc.And({r == Leg.jump(q, Nt.Fn.rt{Sl.Rt.output()}, Sm.Args(), SsQ.Here.state(own9, h)) : Nt.Res}, Gc.And(SsQ.Here.live(own9, x, h),
    Gc.And({Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.output()}), 4n) == Some{d} : Maybe<&2, Nt.Ins>}, {Ho.run(q, d, Sm.Args(), SsQ.Here.state(own9, h), fs) == Ho.done(Nt.Status.memory(), k) : Nt.Res})))))))

def out.of(+own9: Ow.Own, +fs: Funs(), +x: Ss.Fix, +r: Nt.Res, +q: Nat, +h: Ss.Here, +e: {r == Leg.jump(q, Nt.Fn.rt{Sl.Rt.output()}, Sm.Args(), SsQ.Here.state(own9, h)) : Nt.Res}, +live: SsQ.Here.live(own9, x, h), o: Hv.Output(fs), st: Hp.Ex(Nt.State, k => {Nt.State.store(SsQ.Here.state(own9, h), 0n, Sm.Slot()) == Some{k} : Maybe<&2, Nt.State>})) -> Out.at(own9, fs, x, r):
  match o st:
    case Tuple{+c, Tuple{+d, Tuple{+f, t}}} Tuple{+k, +g}:
      (q, (h, (Out(c, d), (k, (e, (live, ((%Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.output()}), Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.output()}, 4n, Out(c, d)}}, f) : {Nt.Fun.code(_, 4n) == Some{Out(c, d)} : Maybe<&2, Nt.Ins>}; {==}), out.run(q, SsQ.Here.state(own9, h), k, fs, c, d, t, g))))))))

# FACT
def outs(+own9: Ow.Own, +fs: Funs(), +ag: Hv.Fine(fs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +c0: Nt.Ins, +ls: Words(), +s: Nt.State, o: No.Outs(own9, x, Lg.run(n, c0, ls, s, fs))) -> Out.at(own9, fs, x, Leg.run(n, c0, ls, s, fs)):
  match o:
    case Tuple{+q, Tuple{+h, Tuple{+e, +live}}}:
      out.of(own9, fs, x, Leg.run(n, c0, ls, s, fs), q, h, Equal.trans(Nt.Res, Leg.run(n, c0, ls, s, fs), Lg.Strip(Lg.run(n, c0, ls, s, fs)), Leg.jump(q, Nt.Fn.rt{Sl.Rt.output()}, Sm.Args(), SsQ.Here.state(own9, h)), Lg.strip(n, c0, ls, s, fs), e), live, Hv.output(fs, ag), out.store(own9, x, h, fine, live))

# The word of the frames at the start of a block
# ----------------------------------------------

def Has.top(+own9: Ow.Own, +w: Fl.Way, +vs: Fl.Val, +ws: Words(), +h: Ss.Here, +fs: Fms()) -> Data:
  Hp.Ex(Tp.Top, t => Tp.Topped(own9, t, E.Way.frame(w, Fl.Val.length(vs)), ws, h, fs))

def top.loc(+own9: Ow.Own, +il: Tp.Is.lane(own9), +ws: Words(), +h: Ss.Here, +fs: Fms(), +i: Nat, a: SeQ.Exp.holds(own9, Nt.Exp.loc{i}, Re.Frames.tree(fs), ws, h)) -> Hp.Ex(Tp.Top, t => Tp.Topped(own9, t, Nt.Exp.loc{i}, ws, h, fs)):
  (+w, (g, _)) = a
  (Tp.Top{w, Len(fs)}, (il, (Inl{(i, ({==}, g))}, {==})))

def top.frame(+own9: Ow.Own, +il: Tp.Is.lane(own9), +ws: Words(), +h: Ss.Here, +fs: Fms(), +f: Nt.Fn, +v: Fl.Val, +hs: Fl.Val, a: EQ.Two(own9, h, Re.Tree.of(v), Re.Frames.tree(Con{Fl.Frame{f, hs}, fs}), ws)) -> Hp.Ex(Tp.Top, t => Tp.Topped(own9, t, Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, ws, h, fs)):
  match a:
    case Tuple{+w, Tuple{+y, Tuple{q, Tuple{_, b}}}}:
      (Tp.Top{N.Frame.next(Tp.Here.mem(h), y), Len(fs)}, (il, (Inr{(1n, (y, (Fl.Frame{f, hs}, ({==}, ((%Equal.sym(List<&2, Nt.Wd>, ws, [w, y], q) : {Nt.Wds.get(_, 1n) == Some{y} : Maybe<&2, Nt.Wd>}; {==}), (b, {==}))))))}, {==})))

def top.of(+own9: Ow.Own, +x: Ss.Fix, +p: Sp.Pt, +a: Nat, at: SpQ.At(own9, x, p, a)) -> SeQ.Exp.holds(own9, Sp.Pt.k(p), Re.Frames.tree(Sp.Pt.fs(p)), Sp.Pt.ls(p), Sp.Pt.h(p)):
  (_, (_, (_, (_, (e, _))))) = at
  e

# FACT
def top.start(+own9: Ow.Own, +il: Tp.Is.lane(own9), w: Fl.Way, vs: Fl.Val, +x: Ss.Fix, +room: Nat, +h: Ss.Here, +fs: Fms(), +f: Nt.Fn, +ws: Words(), suits: Ss.T(Ss.Way.suits(w, vs)), +all: SsQ.Here.all(own9, h, Re.Block.trees(w, f, vs, fs), ws),
  at: SpQ.At(own9, x, Sp.Pt{E.Way.env(w, Fl.Val.length(vs)), E.Way.frame(w, Fl.Val.length(vs)), E.Way.words(w, Fl.Val.length(vs)), ws, h, vs, fs}, room)) -> Has.top(own9, w, vs, ws, h, fs):
  match w vs:
    case Fl.Way.run{} +u:
      top.loc(own9, il, ws, h, fs, Fl.Val.length(u), top.of(own9, x, Sp.Pt{E.Way.env(Fl.Way.run{}, Fl.Val.length(u)), E.Way.frame(Fl.Way.run{}, Fl.Val.length(u)), E.Way.words(Fl.Way.run{}, Fl.Val.length(u)), ws, h, u, fs}, room, at))
    case Fl.Way.exp{} +u:
      top.loc(own9, il, ws, h, fs, 1n, top.of(own9, x, Sp.Pt{E.Way.env(Fl.Way.exp{}, Fl.Val.length(u)), E.Way.frame(Fl.Way.exp{}, Fl.Val.length(u)), E.Way.words(Fl.Way.exp{}, Fl.Val.length(u)), ws, h, u, fs}, room, at))
    case Fl.Way.fun{+d} +u:
      top.loc(own9, il, ws, h, fs, 2n, top.of(own9, x, Sp.Pt{E.Way.env(Fl.Way.fun{d}, Fl.Val.length(u)), E.Way.frame(Fl.Way.fun{d}, Fl.Val.length(u)), E.Way.words(Fl.Way.fun{d}, Fl.Val.length(u)), ws, h, u, fs}, room, at))
    case Fl.Way.frame{} +u:
      Vf.val.at(12n, u, z => Ss.Way.suits(Fl.Way.frame{}, z), z => SsQ.Here.all(own9, h, Re.Block.trees(Fl.Way.frame{}, f, z, fs), ws) -> Has.top(own9, Fl.Way.frame{}, z, ws, h, fs), suits, {==},
        v => hs => _ => a0 => top.frame(own9, il, ws, h, fs, f, v, hs, EQ.two(own9, h, Re.Tree.of(v), Re.Frames.tree(Con{Fl.Frame{f, hs}, fs}), ws, EQ.head(own9, h, Re.Tree.of(v), Gc.Tree.con{Re.Frames.tree(Con{Fl.Frame{f, hs}, fs}), Gc.Tree.nil{}}, ws, a0))))(all)

# The noted run over the test of the room
# ---------------------------------------

def log.if(n: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +d: Nt.Ins, +c0: Nt.Ins, +ls: Words(), +s: Nt.State, +fs: Funs(), +e: {Nt.State.test(s, o, x, y, ls) == Some{False{}} : Maybe<&2, Bool>}) -> {Lg.run(n, Nt.Ins.if{o, x, y, d, c0}, ls, s, fs) == Lg.run(n, c0, ls, s, fs) : Nt.Res}:
  match n:
    case 0n:
      %Equal.sym(Maybe<&2, Bool>, Nt.State.test(s, o, x, y, ls), Some{False{}}, e) : {Nt.Res.if(_, u => Lg.run(0n, d, ls, s, fs), u => Lg.run(0n, c0, ls, s, fs)) == Lg.run(0n, c0, ls, s, fs) : Nt.Res}
      {==}
    case 1n+(+p):
      %Equal.sym(Maybe<&2, Bool>, Nt.State.test(s, o, x, y, ls), Some{False{}}, e) : {Nt.Res.if(_, u => Lg.run(1n+p, d, ls, s, fs), u => Lg.run(1n+p, c0, ls, s, fs)) == Lg.run(1n+p, c0, ls, s, fs) : Nt.Res}
      {==}

def log(+c: Nt.Ins, +c0: Nt.Ins, +ls: Words(), +s: Nt.State, t: Co.Tested(c, c0, ls, s), +n: Nat, +fs: Funs()) -> {Lg.run(n, c, ls, s, fs) == Lg.run(n, c0, ls, s, fs) : Nt.Res}:
  match t:
    case Inl{e}:
      Equal.cong(Nt.Ins, Nt.Res, z => Lg.run(n, z, ls, s, fs), c, c0, e)
    case Inr{Tuple{+o, Tuple{+x, Tuple{+y, Tuple{+d, Tuple{e, +g}}}}}}:
      %Equal.sym(Nt.Ins, c, Nt.Ins.if{o, x, y, d, c0}, e) : {Lg.run(n, _, ls, s, fs) == Lg.run(n, c0, ls, s, fs) : Nt.Res}
      log.if(n, o, x, y, d, c0, ls, s, fs, g)

# FACT: Noted of ./lanes_block.bend
def said.noted(+c: Nt.Ins, +c0: Nt.Ins, +ls: Words(), +s: Nt.State, t: Co.Tested(c, c0, ls, s), +n: Nat, +fs: Funs(), +as: Adrs(), +o: Ss.Go, +j: Nat, +f: Nt.Fn, +us: Words(), +s2: Nt.State, +b: Nt.Ins, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +code: {Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, us)) == Some{b} : Maybe<&2, Nt.Ins>},
  +e: {Lg.run(n, c0, ls, s, fs) == Lg.Logs(as, Ss9Q.Go.leg(j, o, us, s2)) : Nt.Res}) -> Hp.Ex(Nt.Res, r => Gc.And({Lg.run(n, c, ls, s, fs) == Lg.Logs(as, r) : Nt.Res}, {Ru.Hop(r, fs) == Ho.tail(j, f, us, s2) : Nt.Res})):
  (Ss9Q.Go.leg(j, o, us, s2), (Equal.trans(Nt.Res, Lg.run(n, c, ls, s, fs), Lg.run(n, c0, ls, s, fs), Lg.Logs(as, Ss9Q.Go.leg(j, o, us, s2)), log(c, c0, ls, s, t, n, fs), e), leg.hop(o, j, f, us, s2, fs, b, names, code)))
