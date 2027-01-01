# A program without a host
# ========================
#
# Mark.lane of ./rel.bend says that a lane among others reads the words. Only has_host looks at it: the words of a state are the same with it (words.near), and the code of the program is the same (env).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Model/shared/memory.bend as Mm
import ../../../shared/place.bend as Pl
import ../../../shared/label.bend as Lb
import ../../../shared/word.bend as Wo
import ../../Code/impl.bend as Cd
import ../../Build/group.bend as Bg
import ./rel.bend as Re
import ./state.bend as St
import ./frames.bend as Fr
import ./step.bend as Sp
import ../../../../Shared/proofs/nums.bend as Nms
import ./nums.bend as Ln
import ./layout.bend as Ly
import ./decode.bend as De
import ../../../../Compiler/Runtime/program.bend as Rp

import ./contracts.bend as Ic
import ../../tuning.bend as Tune
import ../spec.bend as Ls
import ./alike.bend as Al
import ./valid.bend as Va
import ../../../../Compiler/Runtime/impl.bend as Rt

# the marks of the flags
def Marks.bare(ms: Re.Marks()) -> Re.Marks():
  match ms:
    case Nil{}: Nil{}
    case Con{Re.Mark.at{_}, rest}: Marks.bare(rest)
    case Con{Re.Mark.lane{}, rest}: Marks.bare(rest)
    case Con{Re.Mark{c, f, a, b}, rest}: Con{Re.Mark{c, f, a, b}, Marks.bare(rest)}

def Near(+ms: Re.Marks(), +m2: Re.Marks()) -> Data:
  {Marks.bare(ms) == Marks.bare(m2) : Re.Marks()}

def find.of(ms: Re.Marks(), +c: Nt.Fn, +f: Nt.Fn, +o: U32) -> {Re.Marks.find(ms, c, f, o) == Re.Marks.find(Marks.bare(ms), c, f, o) : U32}:
  match ms:
    case Nil{}: {==}
    case Con{Re.Mark.at{_}, rest}: find.of(rest, c, f, o)
    case Con{Re.Mark.lane{}, rest}: find.of(rest, c, f, o)
    case Con{Re.Mark{+d, +g, +a, +b}, +rest}:
      +o2 = Bool.pick(U32, Nt.Fn.is_eq(g, f), Re.Bits(a, b), o)
      Equal.cong(U32, U32, v => Bool.pick(U32, Bool.and(Nt.Fn.is_eq(d, c), Nt.Fn.is_eq(g, f)), Re.Bits(a, b), v), Re.Marks.find(rest, c, f, o2), Re.Marks.find(Marks.bare(rest), c, f, o2), find.of(rest, c, f, o2))

def bits.of(ms: Re.Marks(), +c: Nt.Fn, +f: Nt.Fn) -> {Re.Marks.bits(ms, c, f) == Re.Marks.bits(Marks.bare(ms), c, f) : U32}:
  find.of(ms, c, f, 0)

def bits.near(+ms: Re.Marks(), +m2: Re.Marks(), e: Near(ms, m2), +c: Nt.Fn, +f: Nt.Fn) -> {Re.Marks.bits(ms, c, f) == Re.Marks.bits(m2, c, f) : U32}:
  Equal.trans(U32, Re.Marks.bits(ms, c, f), Re.Marks.bits(Marks.bare(ms), c, f), Re.Marks.bits(m2, c, f), bits.of(ms, c, f),
    Equal.trans(U32, Re.Marks.bits(Marks.bare(ms), c, f), Re.Marks.bits(Marks.bare(m2), c, f), Re.Marks.bits(m2, c, f),
      Equal.cong(Re.Marks(), U32, v => Re.Marks.bits(v, c, f), Marks.bare(ms), Marks.bare(m2), e), Equal.sym(U32, Re.Marks.bits(m2, c, f), Re.Marks.bits(Marks.bare(m2), c, f), bits.of(m2, c, f))))

# One word
# --------

def head.near(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +m2: Re.Marks(), +e: Near(ms, m2), +m: Nat, +f: Nt.Fn, +lo: U32, +hi: U32,
  h: Re.Header(Re.Nums{ps, ls, ms}, m, f, lo, hi)) -> Re.Header(Re.Nums{ps, ls, m2}, m, f, lo, hi):
  match h:
    case Tuple{+c, Tuple{ok, Tuple{el, eh}}}:
      +x = Wo.High.hdr(m)
      (c, (ok, (el, (%bits.near(ms, m2, e, c, f) : {hi == Bool.pick(U32, Bg.High.is_frame(x), U32.or(x, _), x) : U32}; eh))))

def is.near(w: Nt.Wd, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +m2: Re.Marks(), +e: Near(ms, m2), +lo: U32, +hi: U32,
  h: Re.Is(Re.Nums{ps, ls, ms}, w, lo, hi)) -> Re.Is(Re.Nums{ps, ls, m2}, w, lo, hi):
  match w h:
    case Nt.Wd.hdr{+m, +f} h0: head.near(ps, ls, ms, m2, e, m, f, lo, hi, h0)
    case Nt.Wd.ptr{Nt.Cell.pair{_}, _, _, _} h0: h0
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _} h0: h0
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _} h0: h0
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _} h0: h0
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _} h0: h0
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, _} h0: h0
    case Nt.Wd.ctor{_} h0: h0
    case Nt.Wd.odd{_} h0: h0
    case Nt.Wd.lab{_} h0: h0
    case Nt.Wd.rfl{} h0: h0
    case Nt.Wd.opq{} h0: h0
    case Nt.Wd.nil{} h0: h0
    case Nt.Wd.nat{_} h0: h0
    case Nt.Wd.word{_, _} h0: h0
    case Nt.Wd.u32{_} h0: h0
    case Nt.Wd.fun{_} h0: h0
    case Nt.Wd.exp{_} h0: h0
    case Nt.Wd.none{} h0: h0
    case Nt.Wd.fwd{_} h0: h0
    case Nt.Wd.adr{_} h0: h0
    case Nt.Wd.num{_} h0: h0
    case Nt.Wd.arr{_, _, _, _} h0: h0
    case Nt.Wd.slot{_, _} h0: h0
    case Nt.Wd.raw{_} h0: h0
    case Nt.Wd.flat{_, _} h0: h0

# The words of a state
# --------------------

def has.near(+w: Nt.Wd, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +m2: Re.Marks(), +e: Near(ms, m2), +m: Mm.Buffers, +b: U32, +i: Nat,
  h: St.Has(Re.Nums{ps, ls, ms}, w, m, b, i)) -> St.Has(Re.Nums{ps, ls, m2}, w, m, b, i):
  (+lo, (+hi, (r, holds))) = h
  (lo, (hi, (is.near(w, ps, ls, ms, m2, e, lo, hi, r), holds)))

def words.near(ws: List<&2, Nt.Wd>, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +m2: Re.Marks(), +e: Near(ms, m2), +m: Mm.Buffers, +b: U32, +i: Nat,
  h: St.Words(ws, Re.Nums{ps, ls, ms}, m, b, i)) -> St.Words(ws, Re.Nums{ps, ls, m2}, m, b, i):
  match ws h:
    case Nil{} _: Unit{}
    case Con{+w, +rest} Tuple{h0, hr}: (has.near(w, ps, ls, ms, m2, e, m, b, i, h0), words.near(rest, ps, ls, ms, m2, e, m, b, 1n+i, hr))

# The program
# -----------

def Nums() -> Data:
  Re.Nums

# the body of f runs, for a program with a host, and for a lane without one
def P(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +f: Nt.Fn) -> Nums():
  Re.Nums{ps, ls, Con{Re.Mark.at{f}, ms}}

def Q(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +f: Nt.Fn) -> Nums():
  Re.Nums{ps, ls, Con{Re.Mark.at{f}, Con{Re.Mark.lane{}, ms}}}

def hi.word(l: Cd.Word32, h: Cd.Word32, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +f: Nt.Fn) -> {Re.Hi.word(P(ps, ls, ms, f), l, h) == Re.Hi.word(Q(ps, ls, ms, f), l, h) : Cd.Word32}:
  match l h:
    case Cd.Word32.fn{_} Cd.Word32.k{_}: {==}
    case Cd.Word32.fn{_} Cd.Word32.label{_}: {==}
    case Cd.Word32.fn{_} Cd.Word32.high{_, _}: {==}
    case Cd.Word32.fn{_} Cd.Word32.fn{_}: {==}
    case Cd.Word32.k{_} _: {==}
    case Cd.Word32.label{_} _: {==}
    case Cd.Word32.high{_, _} _: {==}

def words(ws: List<&2, Cd.Word32>, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +f: Nt.Fn) -> {Re.Words.here(P(ps, ls, ms, f), ws) == Re.Words.here(Q(ps, ls, ms, f), ws) : List<&2, Cd.Word32>}:
  match ws:
    case Nil{}: {==}
    case Con{_, Nil{}}: {==}
    case Con{+l, Con{+h, +rest}}:
      %hi.word(l, h, ps, ls, ms, f) : {Con{l, Con{Re.Hi.word(P(ps, ls, ms, f), l, h), Re.Words.here(P(ps, ls, ms, f), rest)}} == Con{l, Con{_, Re.Words.here(Q(ps, ls, ms, f), rest)}} : List<&2, Cd.Word32>}
      Equal.cong(List<&2, Cd.Word32>, List<&2, Cd.Word32>, v => Con{l, Con{Re.Hi.word(P(ps, ls, ms, f), l, h), v}}, Re.Words.here(P(ps, ls, ms, f), rest), Re.Words.here(Q(ps, ls, ms, f), rest), words(rest, ps, ls, ms, f))

def body(ws: List<&2, Cd.Word32>, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +f: Nt.Fn) -> {Re.Body.here(P(ps, ls, ms, f), ws) == Re.Body.here(Q(ps, ls, ms, f), ws) : List<&2, Cd.Word32>}:
  match ws:
    case Nil{}: {==}
    case Con{+w, +rest}:
      Equal.cong(List<&2, Cd.Word32>, List<&2, Cd.Word32>, v => Con{w, v}, Re.Words.here(P(ps, ls, ms, f), rest), Re.Words.here(Q(ps, ls, ms, f), rest), words(rest, ps, ls, ms, f))

def on(f: Nt.Fn, +ms: Re.Marks()) -> {Re.Marks.on(Con{Re.Mark.at{f}, ms}) == Re.Marks.on(Con{Re.Mark.at{f}, Con{Re.Mark.lane{}, ms}}) : Bool}:
  match f:
    case Nt.Fn.def{_, _, _}: {==}
    case Nt.Fn.rt{_}: {==}

def instrs(xs: List<&2, Cd.Instr>, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +f: Nt.Fn) -> {Re.Instrs.here(P(ps, ls, ms, f), xs) == Re.Instrs.here(Q(ps, ls, ms, f), xs) : List<&2, Cd.Instr>}:
  match xs:
    case Nil{}: {==}
    case Con{Cd.Instr{+o, +x, +y, +e, +d}, +rest}:
      %on(f, ms) : {Con{Cd.Instr{Re.Op.here(P(ps, ls, ms, f), o, d), x, y, e, d}, Re.Instrs.here(P(ps, ls, ms, f), rest)} == Con{Cd.Instr{Bg.Op.to(o, d, _), x, y, e, d}, Re.Instrs.here(Q(ps, ls, ms, f), rest)} : List<&2, Cd.Instr>}
      Equal.cong(List<&2, Cd.Instr>, List<&2, Cd.Instr>, v => Con{Cd.Instr{Re.Op.here(P(ps, ls, ms, f), o, d), x, y, e, d}, v}, Re.Instrs.here(P(ps, ls, ms, f), rest), Re.Instrs.here(Q(ps, ls, ms, f), rest), instrs(rest, ps, ls, ms, f))

def out(o: Cd.Out, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +f: Nt.Fn) -> {Re.Out.here(P(ps, ls, ms, f), o) == Re.Out.here(Q(ps, ls, ms, f), o) : Cd.Out}:
  match o:
    case Cd.Out{+c, +top, +xs}:
      Equal.cong(List<&2, Cd.Instr>, Cd.Out, v => Cd.Out{c, top, v}, Re.Instrs.here(P(ps, ls, ms, f), xs), Re.Instrs.here(Q(ps, ls, ms, f), xs), instrs(xs, ps, ls, ms, f))

def fun(x: Nt.Fun, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +f: Nt.Fn) -> {Ly.Fun.here(P(ps, ls, ms, f), x) == Ly.Fun.here(Q(ps, ls, ms, f), x) : Cd.Body}:
  match x:
    case Nt.Fun{+g, +k, +c}:
      +o = Cd.Ins.code(c, k, Cd.Out{0, k, Nil{}})
      Equal.cong(Cd.Out, Cd.Body, v => Cd.Out.body(v, g, k), Re.Out.here(P(ps, ls, ms, g), o), Re.Out.here(Q(ps, ls, ms, g), o), out(o, ps, ls, ms, g))

def body.in(b: Cd.Body, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +f: Nt.Fn, +m: Mm.Buffers, h: Ly.BodyIn(P(ps, ls, ms, f), m, b)) -> Ly.BodyIn(Q(ps, ls, ms, f), m, b):
  match b h:
    case Cd.Body{+g, _, _, +ws} Tuple{+at, Tuple{hp, hc}}:
      (at, (hp, (%body(ws, ps, ls, ms, g) : Ly.Codes(g, Q(ps, ls, ms, g), m, at, _); hc)))

# BodiesIn of a list that stands in both programs: k says so of the rest
def funs(fs: List<&2, Nt.Fun>, +r: List<&2, Cd.Body>, +t: List<&2, Cd.Body>, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +f: Nt.Fn, +m: Mm.Buffers, h: Ly.BodiesIn(Ly.Funs.here(P(ps, ls, ms, f), fs, r), P(ps, ls, ms, f), m),
  k: Ly.BodiesIn(r, P(ps, ls, ms, f), m) -> Ly.BodiesIn(t, Q(ps, ls, ms, f), m)) -> Ly.BodiesIn(Ly.Funs.here(Q(ps, ls, ms, f), fs, t), Q(ps, ls, ms, f), m):
  match fs h:
    case Nil{} h0: k(h0)
    case Con{+x, +rest} Tuple{h0, hr}:
      ((%fun(x, ps, ls, ms, f) : Ly.BodyIn(Q(ps, ls, ms, f), m, _); body.in(Ly.Fun.here(P(ps, ls, ms, f), x), ps, ls, ms, f, m, h0)), funs(rest, r, t, ps, ls, ms, f, m, hr, k))

def parts(qs: List<&2, Nt.Part>, +r: List<&2, Cd.Body>, +t: List<&2, Cd.Body>, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +f: Nt.Fn, +m: Mm.Buffers, h: Ly.BodiesIn(Ly.Parts.here(P(ps, ls, ms, f), qs, r), P(ps, ls, ms, f), m),
  k: Ly.BodiesIn(r, P(ps, ls, ms, f), m) -> Ly.BodiesIn(t, Q(ps, ls, ms, f), m)) -> Ly.BodiesIn(Ly.Parts.here(Q(ps, ls, ms, f), qs, t), Q(ps, ls, ms, f), m):
  match qs h:
    case Nil{} h0: k(h0)
    case Con{Nt.Part{_, +fs}, +rest} h0:
      funs(fs, Ly.Parts.here(P(ps, ls, ms, f), rest, r), Ly.Parts.here(Q(ps, ls, ms, f), rest, t), ps, ls, ms, f, m, h0, hb => parts(rest, r, t, ps, ls, ms, f, m, hb, k))

def source(c: Rp.Source, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +f: Nt.Fn, +m: Mm.Buffers, h: Ly.BodiesIn(Ly.Source.here(P(ps, ls, ms, f), c), P(ps, ls, ms, f), m)) -> Ly.BodiesIn(Ly.Source.here(Q(ps, ls, ms, f), c), Q(ps, ls, ms, f), m):
  match c h:
    case Rp.Source{+rs, +ss, +qs} h0:
      +n = P(ps, ls, ms, f)
      +n2 = Q(ps, ls, ms, f)
      parts(qs, Ly.Funs.here(n, rs, Ly.Funs.here(n, ss, Nil{})), Ly.Funs.here(n2, rs, Ly.Funs.here(n2, ss, Nil{})), ps, ls, ms, f, m, h0,
        h1 => funs(rs, Ly.Funs.here(n, ss, Nil{}), Ly.Funs.here(n2, ss, Nil{}), ps, ls, ms, f, m, h1, h2 => funs(ss, Nil{}, Nil{}, ps, ls, ms, f, m, h2, _ => Unit{})))

# LEMMA: the program for a lane without a host. va: each of its functions asks for some pages, and a fixed count
def env(+c: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +f: Nt.Fn, +m: Mm.Buffers, va: {Va.Program.is_valid(False{}, Rp.Source.program(~Tune.layout(), c), ds) == True{} : Bool},
  h: Ic.ProgEnv(c, ds, top, ps, ls, Con{Re.Mark.at{f}, ms}, m)) -> Ic.ProgEnv(c, ds, top, ps, ls, Con{Re.Mark.at{f}, Con{Re.Mark.lane{}, ms}}, m):
  (_, (h1, (h2, (h3, (h4, (h5, (h6, h7))))))) = h
  (va, (h1, (h2, (h3, (h4, (Al.bodies.labels.like(Ls.Source.bodies(c), ps, ls, Con{Re.Mark.at{f}, ms}, Con{Re.Mark.at{f}, Con{Re.Mark.lane{}, ms}}, h5), (h6, source(c, ps, ls, ms, f, m, h7))))))))
