# A program of which some homes stay as they are
# ==============================================
#
# Select joins the start st and the homes ps, and it takes the homes qs as they are. The program is well formed then, too.
# So the cuts of a role need no joining.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/better.bend as Be
import ../../../../Compiler/Select/proofs/join_blocks.bend as Jb
import ../../../../Compiler/Select/proofs/join_ok.bend as Jo
import ../../../../Compiler/Select/proofs/join_spec.bend as J
import ../../../Wasm/tuning.bend as Tune

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def Bls() -> Data:
  List<&2, Fl.Block>

def Pts() -> Data:
  List<&2, Fs.Part>

def And(+ps: Pts(), +qs: Pts()) -> Pts():
  List.append(&2, Fs.Part, ps, qs)

def Cat(+as: Bls(), +bs: Bls()) -> Bls():
  List.append(&2, Fl.Block, as, bs)

# the blocks of the homes ps and qs
def Of(+ps: Pts(), +qs: Pts()) -> Bls():
  Fs.Parts.blocks(And(ps, qs))

# Joining
# -------

def mid.has(~limits: Cfg.Limits, ps: Pts(), +qs: Pts(), +h: Nt.Home) -> {Fs.Parts.has(And(ps, qs), h) == Fs.Parts.has(And(J.Parts.mid(~limits, ps), qs), h) : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+g, +bs}, +rest}:
      Equal.cong(Bool, Bool, x => Bool.or(Nt.Home.is_eq(g, h), x), Fs.Parts.has(And(rest, qs), h), Fs.Parts.has(And(J.Parts.mid(~limits, rest), qs), h), mid.has(~limits, rest, qs, h))

def mid.named(~limits: Cfg.Limits, ps: Pts(), +qs: Pts(), +n: T(Fs.Parts.are_named(And(ps, qs)))) -> T(Fs.Parts.are_named(And(J.Parts.mid(~limits, ps), qs))):
  match ps:
    case Nil{}:
      n
    case Con{Fs.Part{+h, +bs}, +rest}:
      +a = Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))
      +b = Bool.not(Fs.Parts.has(And(J.Parts.mid(~limits, rest), qs), h))
      K.and.i(Bool.and(Bool.and(a, b), Fs.Blocks.are_of(Sl.Home.joined(~limits, bs), h, 0n)), Fs.Parts.are_named(And(J.Parts.mid(~limits, rest), qs)),
        K.and.i(Bool.and(a, b), Fs.Blocks.are_of(Sl.Home.joined(~limits, bs), h, 0n), (%mid.has(~limits, rest, qs, h) : T(Bool.and(a, Bool.not(_))); Jb.named.two(h, bs, And(rest, qs), n)), Jo.home.of(~limits, bs, h, Jb.named.of(h, bs, And(rest, qs), n))),
        mid.named(~limits, rest, qs, Jb.named.rest(h, bs, And(rest, qs), n)))

def mid.each(~limits: Cfg.Limits, ps: Pts(), +qs: Pts(), +st: Bls(), +n: T(Fs.Parts.are_named(And(ps, qs)))) -> Jb.Each(~limits, Fs.Prog{st, And(ps, qs)}, Of(ps, qs), Of(J.Parts.mid(~limits, ps), qs)):
  match ps:
    case Nil{}:
      Jb.each.refl(~limits, Fs.Parts.blocks(qs), Fs.Prog{st, qs})
    case Con{Fs.Part{+h, +bs}, +rest}:
      Jb.each.app(~limits, bs, Sl.Home.joined(~limits, bs), Of(rest, qs), Of(J.Parts.mid(~limits, rest), qs), Fs.Prog{st, Con{Fs.Part{h, bs}, And(rest, qs)}},
        Jb.home.each(~limits, bs, Fs.Prog{st, Con{Fs.Part{h, bs}, And(rest, qs)}}, h, Jb.named.of(h, bs, And(rest, qs), n), Inl{({==}, {==})}),
        Jb.each.more(~limits, Of(rest, qs), Of(J.Parts.mid(~limits, rest), qs), st, Fs.Part{h, bs}, And(rest, qs), mid.each(~limits, rest, qs, st, Jb.named.rest(h, bs, And(rest, qs), n))))

def mid.whole(~limits: Cfg.Limits, +st: Bls(), +ps: Pts(), +qs: Pts(), +n: T(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), m: T(Fs.Parts.are_named(And(ps, qs)))) ->
  Jb.Each(~limits, Fs.Prog{st, And(ps, qs)}, J.Raw(Fs.Prog{st, And(ps, qs)}), J.Raw(Fs.Prog{Sl.Home.joined(~limits, st), And(J.Parts.mid(~limits, ps), qs)})):
  +p = {Fs.Prog{st, And(ps, qs)} : Fs.Prog}
  +a = Cat(st, Of(ps, qs))
  +b = Cat(Sl.Home.joined(~limits, st), Of(J.Parts.mid(~limits, ps), qs))
  +l = {Con{Fl.Rt.thunk(), Nil{}} : Bls()}
  Jb.each.app(~limits, Fl.Rt.blocks(), Fl.Rt.blocks(), Cat(Fl.Rt.lists(), Con{Fl.Rt.thunk(), a}), Cat(Fl.Rt.lists(), Con{Fl.Rt.thunk(), b}), p, Jb.each.refl(~limits, Fl.Rt.blocks(), p),
    Jb.each.app(~limits, Fl.Rt.lists(), Fl.Rt.lists(), Con{Fl.Rt.thunk(), a}, Con{Fl.Rt.thunk(), b}, p, Jb.each.refl(~limits, Fl.Rt.lists(), p),
      Jb.each.app(~limits, l, l, a, b, p, Jb.each.refl(~limits, l, p),
        Jb.each.app(~limits, st, Sl.Home.joined(~limits, st), Of(ps, qs), Of(J.Parts.mid(~limits, ps), qs), p,
          (%Jb.start.same(~limits, st, Fs.Prog.start(), n) : Jb.Each(~limits, p, st, _); Jb.each.refl(~limits, st, p)), mid.each(~limits, ps, qs, st, m)))))

def mid.oks(~limits: Cfg.Limits, ps: Pts(), +qs: Pts(), +B: Bls(), +w: T(Fs.Blocks.are_ok(Of(ps, qs), B))) -> T(Fs.Blocks.are_ok(Of(J.Parts.mid(~limits, ps), qs), B)):
  match ps:
    case Nil{}:
      w
    case Con{Fs.Part{+h, +bs}, +rest}:
      Jo.app.i(Sl.Home.joined(~limits, bs), Of(J.Parts.mid(~limits, rest), qs), B, Jo.home.ok(~limits, bs, B, Jo.app.l(bs, Of(rest, qs), B, w)), mid.oks(~limits, rest, qs, B, Jo.app.r(bs, Of(rest, qs), B, w)))

# FACT: with the homes ps joined and the homes qs as they are, it is well formed
def mid(~limits: Cfg.Limits, +st: Bls(), +ps: Pts(), +qs: Pts(), +ok: T(Fs.Prog.is_ok(Fs.Prog{st, And(ps, qs)}))) -> T(Fs.Prog.is_ok(Fs.Prog{Sl.Home.joined(~limits, st), And(J.Parts.mid(~limits, ps), qs)})):
  +us = And(ps, qs)
  +p = {Fs.Prog{st, us} : Fs.Prog}
  +s2 = Sl.Home.joined(~limits, st)
  +p2 = And(J.Parts.mid(~limits, ps), qs)
  +A = J.Raw(p)
  +B = J.Raw(Fs.Prog{s2, p2})
  +n = Jb.ok.start(st, us, A, ok)
  +m = Jb.ok.parts(st, us, A, ok)
  +l = Jb.ok.all(st, us, A, ok)
  +e = mid.whole(~limits, st, ps, qs, n, m)
  K.and.i(Bool.and(Jb.Ok.names(s2, p2), Jb.Ok.first(B)), Jb.Ok.all(s2, p2, B),
    K.and.i(Jb.Ok.names(s2, p2), Jb.Ok.first(B),
      K.and.i(Fs.Blocks.are_of(s2, Nt.Home.rt{}, Fs.Prog.start()), Fs.Parts.are_named(p2), (%Jb.start.same(~limits, st, Fs.Prog.start(), n) : T(Fs.Blocks.are_of(_, Nt.Home.rt{}, Fs.Prog.start())); n), mid.named(~limits, ps, qs, m)),
      (%Jo.takes(~limits, p, A, B, e, Nt.Fn.rt{Fs.Prog.start()}, 1n) : T(_); Jb.ok.first(st, us, A, ok))),
    Jo.move.all(~limits, Cat(s2, Fs.Parts.blocks(p2)), p, A, B, e, Jo.app.i(s2, Fs.Parts.blocks(p2), A, Jo.home.ok(~limits, st, A, Jo.app.l(st, Fs.Parts.blocks(us), A, l)), mid.oks(~limits, ps, qs, A, Jo.app.r(st, Fs.Parts.blocks(us), A, l)))))

# Better codes
# ------------

def new.has(ps: Pts(), +qs: Pts(), +h: Nt.Home) -> {Fs.Parts.has(And(ps, qs), h) == Fs.Parts.has(And(J.Parts.recode(ps), qs), h) : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+g, +bs}, +rest}:
      Equal.cong(Bool, Bool, x => Bool.or(Nt.Home.is_eq(g, h), x), Fs.Parts.has(And(rest, qs), h), Fs.Parts.has(And(J.Parts.recode(rest), qs), h), new.has(rest, qs, h))

def new.named(ps: Pts(), +qs: Pts(), +n: T(Fs.Parts.are_named(And(ps, qs)))) -> T(Fs.Parts.are_named(And(J.Parts.recode(ps), qs))):
  match ps:
    case Nil{}:
      n
    case Con{Fs.Part{+h, +bs}, +rest}:
      +a = Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))
      +b = Bool.not(Fs.Parts.has(And(J.Parts.recode(rest), qs), h))
      K.and.i(Bool.and(Bool.and(a, b), Fs.Blocks.are_of(Sl.Home.recode(bs), h, 0n)), Fs.Parts.are_named(And(J.Parts.recode(rest), qs)),
        K.and.i(Bool.and(a, b), Fs.Blocks.are_of(Sl.Home.recode(bs), h, 0n), (%new.has(rest, qs, h) : T(Bool.and(a, Bool.not(_))); Jb.named.two(h, bs, And(rest, qs), n)), Be.home.of(bs, h, 0n, Jb.named.of(h, bs, And(rest, qs), n))),
        new.named(rest, qs, Jb.named.rest(h, bs, And(rest, qs), n)))

def new.all(ps: Pts(), +qs: Pts()) -> Be.All(Of(ps, qs), Of(J.Parts.recode(ps), qs), Sl.Join.room()):
  match ps:
    case Nil{}:
      Be.all.self(Fs.Parts.blocks(qs), Sl.Join.room())
    case Con{Fs.Part{+h, +bs}, +rest}:
      Be.all.app(bs, Sl.Home.recode(bs), Of(rest, qs), Of(J.Parts.recode(rest), qs), Sl.Join.room(), Be.all.home(bs), new.all(rest, qs))

def new.own(+st: Bls(), +ps: Pts(), +qs: Pts()) -> Be.All(Cat(st, Of(ps, qs)), Cat(Sl.Home.recode(st), Of(J.Parts.recode(ps), qs)), Sl.Join.room()):
  Be.all.app(st, Sl.Home.recode(st), Of(ps, qs), Of(J.Parts.recode(ps), qs), Sl.Join.room(), Be.all.home(st), new.all(ps, qs))

def new.prog(+st: Bls(), +ps: Pts(), +qs: Pts()) -> Be.All(J.Raw(Fs.Prog{st, And(ps, qs)}), J.Raw(Fs.Prog{Sl.Home.recode(st), And(J.Parts.recode(ps), qs)}), Sl.Join.room()):
  +a = Cat(st, Of(ps, qs))
  +b = Cat(Sl.Home.recode(st), Of(J.Parts.recode(ps), qs))
  %Be.front(st, And(ps, qs)) : Be.All(_, J.Raw(Fs.Prog{Sl.Home.recode(st), And(J.Parts.recode(ps), qs)}), Sl.Join.room())
  %Be.front(Sl.Home.recode(st), And(J.Parts.recode(ps), qs)) : Be.All(Be.Front(a), _, Sl.Join.room())
  Be.all.front(a, b, Sl.Join.room(), new.own(st, ps, qs))

# FACT: with better codes in ps and the homes qs as they are, it is well formed
def new(+st: Bls(), +ps: Pts(), +qs: Pts(), +ok: T(Fs.Prog.is_ok(Fs.Prog{st, And(ps, qs)}))) -> T(Fs.Prog.is_ok(Fs.Prog{Sl.Home.recode(st), And(J.Parts.recode(ps), qs)})):
  +us = And(ps, qs)
  +s2 = Sl.Home.recode(st)
  +p2 = And(J.Parts.recode(ps), qs)
  +A = J.Raw(Fs.Prog{st, us})
  +B = J.Raw(Fs.Prog{s2, p2})
  +n = Jb.ok.start(st, us, A, ok)
  +m = Jb.ok.parts(st, us, A, ok)
  +e = {new.prog(st, ps, qs) : Be.All(A, B, Sl.Join.room())}
  +a1 = Cat(st, Of(ps, qs))
  +b1 = Cat(s2, Of(J.Parts.recode(ps), qs))
  K.and.i(Bool.and(Jb.Ok.names(s2, p2), Jb.Ok.first(B)), Jb.Ok.all(s2, p2, B),
    K.and.i(Jb.Ok.names(s2, p2), Jb.Ok.first(B),
      K.and.i(Fs.Blocks.are_of(s2, Nt.Home.rt{}, Fs.Prog.start()), Fs.Parts.are_named(p2), Be.home.of(st, Nt.Home.rt{}, Fs.Prog.start(), n), new.named(ps, qs, m)),
      (%Be.takes(A, B, Sl.Join.room(), e, Nt.Fn.rt{Fs.Prog.start()}, 1n) : T(_); Jb.ok.first(st, us, A, ok))),
    Be.move.all(b1, A, B, Sl.Join.room(), e, Be.blocks.ok(a1, b1, A, Sl.Join.room(), {==}, new.own(st, ps, qs), Jb.ok.all(st, us, A, ok))))

# Both
# ----

# FACT: a program p with the homes qs is well formed: so it is when Select compiles p, and qs as they are
def ok(~limits: Cfg.Limits, +st: Bls(), +ps: Pts(), +qs: Pts(), +w: T(Fs.Prog.is_ok(Fs.Prog{st, And(ps, qs)}))) -> T(Fs.Prog.is_ok(Fs.Prog{Sl.Home.blocks(~limits, st), And(J.Parts.join(~limits, ps), qs)})):
  new(Sl.Home.joined(~limits, st), J.Parts.mid(~limits, ps), qs, mid(~limits, st, ps, qs, w))

# with the limits of a target, so that the solver sees it
def ok.wasm(+st: Bls(), +ps: Pts(), +qs: Pts(), +w: T(Fs.Prog.is_ok(Fs.Prog{st, And(ps, qs)}))) -> T(Fs.Prog.is_ok(Fs.Prog{Sl.Home.blocks(~Tune.limits(), st), And(J.Parts.join(~Tune.limits(), ps), qs)})):
  ok(~Tune.limits(), st, ps, qs, w)
