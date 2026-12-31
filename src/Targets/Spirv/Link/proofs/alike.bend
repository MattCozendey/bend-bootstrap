# The state does not depend on the body that runs
# ===============================================
#
# Nums{ps, ls, ms} and Nums{ps, ls, m2} have the same marks, but for the one that says which body runs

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

def Marks.all(ms: Re.Marks()) -> Re.Marks():
  match ms:
    case Nil{}: Nil{}
    case Con{Re.Mark.at{_}, rest}: Marks.all(rest)
    case Con{Re.Mark.lane{}, rest}: Con{Re.Mark.lane{}, Marks.all(rest)}
    case Con{Re.Mark{c, f, a, b}, rest}: Con{Re.Mark{c, f, a, b}, Marks.all(rest)}

def Like(+ms: Re.Marks(), +m2: Re.Marks()) -> Data:
  {Marks.all(ms) == Marks.all(m2) : Re.Marks()}

def like.at(ms: Re.Marks(), +f: Nt.Fn) -> Like(ms, Re.Marks.at(ms, f)):
  match ms:
    case Nil{}: {==}
    case Con{Re.Mark.at{_}, _}: {==}
    case Con{Re.Mark.lane{}, _}: {==}
    case Con{Re.Mark{_, _, _, _}, _}: {==}

def like.back(+ms: Re.Marks(), +f: Nt.Fn) -> Like(Re.Marks.at(ms, f), ms):
  Equal.sym(Re.Marks(), Marks.all(ms), Marks.all(Re.Marks.at(ms, f)), like.at(ms, f))

def at.at(ms: Re.Marks(), +f: Nt.Fn, +g: Nt.Fn) -> {Re.Marks.at(Re.Marks.at(ms, f), g) == Re.Marks.at(ms, g) : Re.Marks()}:
  match ms:
    case Nil{}: {==}
    case Con{Re.Mark.at{_}, _}: {==}
    case Con{Re.Mark.lane{}, _}: {==}
    case Con{Re.Mark{_, _, _, _}, _}: {==}

def find.of(ms: Re.Marks(), +c: Nt.Fn, +f: Nt.Fn, +o: U32) -> {Re.Marks.find(ms, c, f, o) == Re.Marks.find(Marks.all(ms), c, f, o) : U32}:
  match ms:
    case Nil{}: {==}
    case Con{Re.Mark.at{_}, rest}: find.of(rest, c, f, o)
    case Con{Re.Mark.lane{}, rest}: find.of(rest, c, f, o)
    case Con{Re.Mark{+d, +g, +a, +b}, +rest}:
      +o2 = Bool.pick(U32, Nt.Fn.is_eq(g, f), Re.Bits(a, b), o)
      Equal.cong(U32, U32, v => Bool.pick(U32, Bool.and(Nt.Fn.is_eq(d, c), Nt.Fn.is_eq(g, f)), Re.Bits(a, b), v), Re.Marks.find(rest, c, f, o2), Re.Marks.find(Marks.all(rest), c, f, o2), find.of(rest, c, f, o2))

def host.of(ms: Re.Marks()) -> {Re.Marks.has_host(ms) == Re.Marks.has_host(Marks.all(ms)) : Bool}:
  match ms:
    case Nil{}: {==}
    case Con{Re.Mark.at{_}, rest}: host.of(rest)
    case Con{Re.Mark.lane{}, _}: {==}
    case Con{Re.Mark{_, _, _, _}, rest}: host.of(rest)

def host.like(+ms: Re.Marks(), +m2: Re.Marks(), e: Like(ms, m2)) -> {Re.Marks.has_host(ms) == Re.Marks.has_host(m2) : Bool}:
  Equal.trans(Bool, Re.Marks.has_host(ms), Re.Marks.has_host(Marks.all(ms)), Re.Marks.has_host(m2), host.of(ms),
    Equal.trans(Bool, Re.Marks.has_host(Marks.all(ms)), Re.Marks.has_host(Marks.all(m2)), Re.Marks.has_host(m2), Equal.cong(Re.Marks(), Bool, v => Re.Marks.has_host(v), Marks.all(ms), Marks.all(m2), e),
      Equal.sym(Bool, Re.Marks.has_host(m2), Re.Marks.has_host(Marks.all(m2)), host.of(m2))))

def bits.of(ms: Re.Marks(), +c: Nt.Fn, +f: Nt.Fn) -> {Re.Marks.bits(ms, c, f) == Re.Marks.bits(Marks.all(ms), c, f) : U32}:
  find.of(ms, c, f, 0)

def bits.like(+ms: Re.Marks(), +m2: Re.Marks(), e: Like(ms, m2), +c: Nt.Fn, +f: Nt.Fn) -> {Re.Marks.bits(ms, c, f) == Re.Marks.bits(m2, c, f) : U32}:
  Equal.trans(U32, Re.Marks.bits(ms, c, f), Re.Marks.bits(Marks.all(ms), c, f), Re.Marks.bits(m2, c, f), bits.of(ms, c, f),
    Equal.trans(U32, Re.Marks.bits(Marks.all(ms), c, f), Re.Marks.bits(Marks.all(m2), c, f), Re.Marks.bits(m2, c, f),
      Equal.cong(Re.Marks(), U32, v => Re.Marks.bits(v, c, f), Marks.all(ms), Marks.all(m2), e), Equal.sym(U32, Re.Marks.bits(m2, c, f), Re.Marks.bits(Marks.all(m2), c, f), bits.of(m2, c, f))))

# One word
# --------

def head.like(+ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +m2: Re.Marks(), +e: Like(ms, m2), +m: Nat, +f: Nt.Fn, +lo: U32, +hi: U32,
  h: Re.Header(Re.Nums{ps, ls, ms}, m, f, lo, hi)) -> Re.Header(Re.Nums{ps, ls, m2}, m, f, lo, hi):
  match h:
    case Tuple{+c, Tuple{ok, Tuple{el, eh}}}:
      +x = Wo.High.hdr(m)
      (c, (ok, (el, (%bits.like(ms, m2, e, c, f) : {hi == Bool.pick(U32, Bg.High.is_frame(x), U32.or(x, _), x) : U32}; eh))))

def is.like(w: Nt.Wd, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +m2: Re.Marks(), +e: Like(ms, m2), +lo: U32, +hi: U32,
  h: Re.Is(Re.Nums{ps, ls, ms}, w, lo, hi)) -> Re.Is(Re.Nums{ps, ls, m2}, w, lo, hi):
  match w h:
    case Nt.Wd.hdr{+m, +f} h0: head.like(ps, ls, ms, m2, e, m, f, lo, hi, h0)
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

def has.like(+w: Nt.Wd, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +m2: Re.Marks(), +e: Like(ms, m2), +m: Mm.Buffers, +b: U32, +i: Nat,
  h: St.Has(Re.Nums{ps, ls, ms}, w, m, b, i)) -> St.Has(Re.Nums{ps, ls, m2}, w, m, b, i):
  (+lo, (+hi, (r, holds))) = h
  (lo, (hi, (is.like(w, ps, ls, ms, m2, e, lo, hi, r), holds)))

def words.like(ws: List<&2, Nt.Wd>, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +m2: Re.Marks(), +e: Like(ms, m2), +m: Mm.Buffers, +b: U32, +i: Nat,
  h: St.Words(ws, Re.Nums{ps, ls, ms}, m, b, i)) -> St.Words(ws, Re.Nums{ps, ls, m2}, m, b, i):
  match ws h:
    case Nil{} _: Unit{}
    case Con{+w, +rest} Tuple{h0, hr}: (has.like(w, ps, ls, ms, m2, e, m, b, i, h0), words.like(rest, ps, ls, ms, m2, e, m, b, 1n+i, hr))

def call.like(+top: Nat, +d: Nat, c: Fr.Saved, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +m2: Re.Marks(), +e: Like(ms, m2), +m: Mm.Buffers,
  h: Fr.Call.at(Re.Nums{ps, ls, ms}, top, d, c, m)) -> Fr.Call.at(Re.Nums{ps, ls, m2}, top, d, c, m):
  match c h:
    case Fr.Saved{_, +bank, +vs} Tuple{h0, Tuple{h1, h2}}:
      (h0, (h1, words.like(vs, ps, ls, ms, m2, e, m, 0, Fr.Fp(d, top, bank), h2)))
    case Fr.Floor{} _:
      Unit{}

def calls.like(cs: List<&2, Fr.Saved>, +top: Nat, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +m2: Re.Marks(), +e: Like(ms, m2), +m: Mm.Buffers,
  h: Fr.Calls(cs, Re.Nums{ps, ls, ms}, top, m)) -> Fr.Calls(cs, Re.Nums{ps, ls, m2}, top, m):
  match cs h:
    case Nil{} _: Unit{}
    case Con{+c, +rest} Tuple{h0, hr}:
      (call.like(top, List.length(&2, Fr.Saved, rest), c, ps, ls, ms, m2, e, m, h0), calls.like(rest, top, ps, ls, ms, m2, e, m, hr))

def state.like(s: Nt.State, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +m2: Re.Marks(), +e: Like(ms, m2), +m: Mm.Buffers,
  h: St.Is(Re.Nums{ps, ls, ms}, s, m)) -> St.Is(Re.Nums{ps, ls, m2}, s, m):
  match s h:
    case Nt.State{+ws, +gs, +pg, _, _} Tuple{hg, Tuple{hw, Tuple{hc, Tuple{ha, hp}}}}:
      +eh = host.like(ms, m2, e)
      (words.like(gs, ps, ls, ms, m2, e, m, 0, 8n, hg), (words.like(ws, ps, ls, ms, m2, e, m, 1, 0n, hw),
        ((%eh : St.Counts(_, m, 1, Nms.n16(), pg); hc), (words.like(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), ps, ls, ms, m2, e, m, 2, 0n, ha), (%eh : St.Counts(_, m, 2, Nms.n18(), Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))); hp)))))

def inv.like(+top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +m2: Re.Marks(), +e: Like(ms, m2), +m: Mm.Buffers,
  h: Sp.Inv(Re.Nums{ps, ls, ms}, top, two, s, vs, cs, bank, m)) -> Sp.Inv(Re.Nums{ps, ls, m2}, top, two, s, vs, cs, bank, m):
  (hc, (hr, (hs, (hw, hk)))) = h
  (hc, (hr, (state.like(s, ps, ls, ms, m2, e, m, hs), (words.like(vs, ps, ls, ms, m2, e, m, 0, Fr.Fp(Fr.Depth(cs), top, bank), hw), calls.like(cs, top, ps, ls, ms, m2, e, m, hk)))))

# What the program says of its bodies
# -----------------------------------

def labels.like(ws: List<&2, Cd.Word32>, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +m2: Re.Marks(), h: Ln.WordsLabels(ws, Re.Nums{ps, ls, ms})) -> Ln.WordsLabels(ws, Re.Nums{ps, ls, m2}):
  match ws h:
    case Nil{} _: Unit{}
    case Con{Cd.Word32.label{_}, +rest} Tuple{h0, hr}: (h0, labels.like(rest, ps, ls, ms, m2, hr))
    case Con{Cd.Word32.high{_, _}, +rest} Tuple{h0, hr}: (h0, labels.like(rest, ps, ls, ms, m2, hr))
    case Con{Cd.Word32.k{_}, +rest} hr: labels.like(rest, ps, ls, ms, m2, hr)
    case Con{Cd.Word32.fn{_}, +rest} hr: labels.like(rest, ps, ls, ms, m2, hr)

def bodies.labels.like(bs: List<&2, Cd.Body>, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +m2: Re.Marks(), h: Ln.BodiesLabels(bs, Re.Nums{ps, ls, ms})) -> Ln.BodiesLabels(bs, Re.Nums{ps, ls, m2}):
  match bs h:
    case Nil{} _: Unit{}
    case Con{Cd.Body{_, _, _, +ws}, +rest} Tuple{h0, hr}: (labels.like(ws, ps, ls, ms, m2, h0), bodies.labels.like(rest, ps, ls, ms, m2, hr))

# the bodies are the same ones when f runs
def out.like(o: Cd.Out, +g: Nt.Fn, +k: Nat, +f: Nt.Fn, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +m: Mm.Buffers,
  h: Ly.BodyIn(Re.Nums{ps, ls, ms}, m, Cd.Out.body(Re.Out.here(Re.Nums{ps, ls, Re.Marks.at(ms, g)}, o), g, k))) ->
  Ly.BodyIn(Re.Nums{ps, ls, Re.Marks.at(ms, f)}, m, Cd.Out.body(Re.Out.here(Re.Nums{ps, ls, Re.Marks.at(Re.Marks.at(ms, f), g)}, o), g, k)):
  match o h:
    case Cd.Out{+c, +top, +xs} Tuple{+at, Tuple{hp, hc}}:
      (at, (hp, (%Equal.sym(Re.Marks(), Re.Marks.at(Re.Marks.at(ms, f), g), Re.Marks.at(ms, g), at.at(ms, f, g)) :
        Ly.Codes(g, Re.Nums{ps, ls, _}, m, at, Re.Body.here(Re.Nums{ps, ls, _}, Ly.Body.ws(Cd.Out.body(Re.Out.here(Re.Nums{ps, ls, _}, Cd.Out{c, top, xs}), g, k)))); hc)))

def fun.like(x: Nt.Fun, +f: Nt.Fn, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +m: Mm.Buffers, h: Ly.BodyIn(Re.Nums{ps, ls, ms}, m, Ly.Fun.here(Re.Nums{ps, ls, ms}, x))) ->
  Ly.BodyIn(Re.Nums{ps, ls, Re.Marks.at(ms, f)}, m, Ly.Fun.here(Re.Nums{ps, ls, Re.Marks.at(ms, f)}, x)):
  match x h:
    case Nt.Fun{+g, +k, +c} h0: out.like(Cd.Ins.code(c, k, Cd.Out{0, k, Nil{}}), g, k, f, ps, ls, ms, m, h0)

def funs.like(fs: List<&2, Nt.Fun>, +r: List<&2, Cd.Body>, +t: List<&2, Cd.Body>, +f: Nt.Fn, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +m: Mm.Buffers, h: Ly.BodiesIn(Ly.Funs.here(Re.Nums{ps, ls, ms}, fs, r), Re.Nums{ps, ls, ms}, m),
  k: Ly.BodiesIn(r, Re.Nums{ps, ls, ms}, m) -> Ly.BodiesIn(t, Re.Nums{ps, ls, Re.Marks.at(ms, f)}, m)) -> Ly.BodiesIn(Ly.Funs.here(Re.Nums{ps, ls, Re.Marks.at(ms, f)}, fs, t), Re.Nums{ps, ls, Re.Marks.at(ms, f)}, m):
  match fs h:
    case Nil{} h0: k(h0)
    case Con{+x, +rest} Tuple{h0, hr}: (fun.like(x, f, ps, ls, ms, m, h0), funs.like(rest, r, t, f, ps, ls, ms, m, hr, k))

def parts.like(qs: List<&2, Nt.Part>, +r: List<&2, Cd.Body>, +t: List<&2, Cd.Body>, +f: Nt.Fn, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +m: Mm.Buffers, h: Ly.BodiesIn(Ly.Parts.here(Re.Nums{ps, ls, ms}, qs, r), Re.Nums{ps, ls, ms}, m),
  k: Ly.BodiesIn(r, Re.Nums{ps, ls, ms}, m) -> Ly.BodiesIn(t, Re.Nums{ps, ls, Re.Marks.at(ms, f)}, m)) -> Ly.BodiesIn(Ly.Parts.here(Re.Nums{ps, ls, Re.Marks.at(ms, f)}, qs, t), Re.Nums{ps, ls, Re.Marks.at(ms, f)}, m):
  match qs h:
    case Nil{} h0: k(h0)
    case Con{Nt.Part{_, +fs}, +rest} h0:
      funs.like(fs, Ly.Parts.here(Re.Nums{ps, ls, ms}, rest, r), Ly.Parts.here(Re.Nums{ps, ls, Re.Marks.at(ms, f)}, rest, t), f, ps, ls, ms, m, h0,
        hb => parts.like(rest, r, t, f, ps, ls, ms, m, hb, k))

def source.like(c: Rp.Source, +f: Nt.Fn, +ps: Pl.Places, +ls: Lb.Labels, +ms: Re.Marks(), +m: Mm.Buffers, h: Ly.BodiesIn(Ly.Source.here(Re.Nums{ps, ls, ms}, c), Re.Nums{ps, ls, ms}, m)) ->
  Ly.BodiesIn(Ly.Source.here(Re.Nums{ps, ls, Re.Marks.at(ms, f)}, c), Re.Nums{ps, ls, Re.Marks.at(ms, f)}, m):
  match c h:
    case Rp.Source{+rs, +ss, +qs} h0:
      +n : Re.Nums = Re.Nums{ps, ls, ms}
      +n2 : Re.Nums = Re.Nums{ps, ls, Re.Marks.at(ms, f)}
      parts.like(qs, Ly.Funs.here(n, rs, Ly.Funs.here(n, ss, Nil{})), Ly.Funs.here(n2, rs, Ly.Funs.here(n2, ss, Nil{})), f, ps, ls, ms, m, h0,
        h1 => funs.like(rs, Ly.Funs.here(n, ss, Nil{}), Ly.Funs.here(n2, ss, Nil{}), f, ps, ls, ms, m, h1,
          h2 => funs.like(ss, Nil{}, Nil{}, f, ps, ls, ms, m, h2, _ => Unit{})))
