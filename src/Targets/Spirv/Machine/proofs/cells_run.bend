import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./writes.bend as Wr
import ./lets.bend as L
import ./marks.bend as M
import ./rooms.bend as Ro

import ./cells.bend as C

# The run of a code is what C.Go computes
# =======================================

def Xs() -> Data:
  List<&2, U32>

def X(+c: Sh.Code) -> Sh.Code:
  G.Group.slice(c)

def Run(+c: Sh.Code, +n: U32, +us: L.Sets(), +vs: Xs(), +bs: Mm.Buffers) -> Maybe<&2, Me.St>:
  Me.Code.run(X(c), n, 0, 0, L.Puts(us, vs), bs)

# A write
# -------

def has.if(q: Bool, +y: U32, +x: U32, h: {Bool.pick(Maybe<&2, U32>, q, Some{y}, None{}) == Some{x} : Maybe<&2, U32>}) -> {q == True{} : Bool}:
  match q:
    case True{}:
      {==}
    case False{}:
      K.none.some(U32, ({False{} == True{} : Bool}), x, h)

def read.has(m: Maybe<&2, Mm.Buffer>, +i: U32, +x: U32, h: {Maybe.bind(&2, Mm.Buffer, U32, m, c => Me.Read.of(c, i)) == Some{x} : Maybe<&2, U32>}) -> Sigma<&2, &2, Mm.Buffer, d => K.P2({m == Some{d} : Maybe<&2, Mm.Buffer>}, {Me.Has(d, i) == True{} : Bool})>:
  match m:
    case None{}:
      K.none.some(U32, (Sigma<&2, &2, Mm.Buffer, d => K.P2({None{} == Some{d} : Maybe<&2, Mm.Buffer>}, {Me.Has(d, i) == True{} : Bool})>), x, h)
    case Some{+d}:
      (d, ({==}, has.if(Me.Has(d, i), U32{Mm.Buffer.word(d, i)}, x, h)))

# a word that can be read can be written
def can(+bs: Mm.Buffers, +i: U32, +y: U32, +x: U32, h: {Me.Read(bs, 0, i) == Some{y} : Maybe<&2, U32>}) -> Wr.Can(bs, 0, i, x):
  Wr.can.of(bs, 0, i, x, read.has(Mm.Buffers.at(bs, 0), i, y, h))

def upd.one(q: Bool, +g: Bool, +j: U32, +y: U32, +f: Bool, +i: U32, +x: U32, +s: U32, +k: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +fi: C.Fits(k), +hi: {U32.is_lt(i, 128) == True{} : Bool}, +w: {Me.Write(bs, 0, C.Addr(f, s, Gr.U(k), i), x) == Some{cs} : Maybe<&2, Mm.Buffers>},
    +e: {C.Same(g, j, f, i) == q : Bool}, a: C.Holds(g, j, y, s, Gr.U(k), bs)) -> C.Holds(g, j, Bool.pick(U32, q, x, y), s, Gr.U(k), cs):
  match q a:
    case True{} Tuple{_, l}:
      ((%Equal.sym(U32, C.Addr(g, s, Gr.U(k), j), C.Addr(f, s, Gr.U(k), i), C.same.addr(g, f, s, Gr.U(k), j, i, e)) : {Me.Read(cs, 0, _) == Some{x} : Maybe<&2, U32>}; Wr.there(bs, 0, C.Addr(f, s, Gr.U(k), i), x, cs, w)), l)
    case False{} Tuple{r, +l}:
      (Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, C.Addr(g, s, Gr.U(k), j)), Me.Read(bs, 0, C.Addr(g, s, Gr.U(k), j)), Some{y},
        Wr.other(bs, 0, C.Addr(f, s, Gr.U(k), i), x, cs, 0, C.Addr(g, s, Gr.U(k), j), w, (%Equal.sym(Bool, U32.is_eq(C.Addr(g, s, Gr.U(k), j), C.Addr(f, s, Gr.U(k), i)), False{}, C.addr(g, f, s, k, j, i, fi, hi, l, e)) : {Bool.or(False{}, Bool.not(_)) == True{} : Bool}; {==})), r), l)

def upd(ps: C.Cells(), +f: Bool, +i: U32, +x: U32, +s: U32, +k: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +fi: C.Fits(k), +hi: {U32.is_lt(i, 128) == True{} : Bool}, +w: {Me.Write(bs, 0, C.Addr(f, s, Gr.U(k), i), x) == Some{cs} : Maybe<&2, Mm.Buffers>}, a: C.All(ps, s, Gr.U(k), bs)) -> C.All(C.Upd(ps, f, i, x), s, Gr.U(k), cs):
  match ps a:
    case Nil{} _:
      Unit{}
    case Con{C.Cell{+g, +j, +y}, +rest} Tuple{b, more}:
      (upd.one(C.Same(g, j, f, i), g, j, y, f, i, x, s, k, bs, cs, fi, hi, w, {==}, b), upd(rest, f, i, x, s, k, bs, cs, fi, hi, w, more))

def miss.upd(ps: C.Cells(), +f: Bool, +i: U32, +x: U32, +s: U32, +k: U32, +b: U32, +j: U32, m: C.Miss(ps, s, k, b, j)) -> C.Miss(C.Upd(ps, f, i, x), s, k, b, j):
  match ps m:
    case Nil{} _:
      Unit{}
    case Con{C.Cell{+g, +h, +y}, +rest} Tuple{a, more}:
      (a, miss.upd(rest, f, i, x, s, k, b, j, more))

def miss.at(q: Bool, +g: Bool, +h: U32, +f: Bool, +i: U32, +s: U32, +k: U32, +b: U32, +j: U32, +e: {C.Same(g, h, f, i) == q : Bool}, a: {Wr.Apart(0, C.Addr(g, s, k, h), b, j) == True{} : Bool}, next: {C.Same(g, h, f, i) == False{} : Bool} -> {Wr.Apart(0, C.Addr(f, s, k, i), b, j) == True{} : Bool}) -> {Wr.Apart(0, C.Addr(f, s, k, i), b, j) == True{} : Bool}:
  match q:
    case True{}:
      %C.same.addr(g, f, s, k, h, i, e) : {Wr.Apart(0, _, b, j) == True{} : Bool}
      a
    case False{}:
      next(e)

# a word that is in the list is not the one that the list misses
def miss.found(ps: C.Cells(), +f: Bool, +i: U32, +y: U32, +s: U32, +k: U32, +b: U32, +j: U32, m: C.Miss(ps, s, k, b, j), h: {C.Find(ps, f, i) == Some{y} : Maybe<&2, U32>}) -> {Wr.Apart(0, C.Addr(f, s, k, i), b, j) == True{} : Bool}:
  match ps m:
    case Nil{} _:
      K.none.some(U32, ({Wr.Apart(0, C.Addr(f, s, k, i), b, j) == True{} : Bool}), y, h)
    case Con{C.Cell{+g, +l, +z}, +rest} Tuple{a, more}:
      miss.at(C.Same(g, l, f, i), g, l, f, i, s, k, b, j, {==}, a, e => miss.found(rest, f, i, y, s, k, b, j, more, (%e : {Bool.pick(Maybe<&2, U32>, _, Some{z}, C.Find(rest, f, i)) == Some{y} : Maybe<&2, U32>}; h)))

# The steps
# ---------

def ends.from(+r: Maybe<&2, Me.St>, +q: Maybe<&2, Me.St>, st: C.State, +vs: Xs(), +fs: L.Sets(), +bs: Mm.Buffers, +ds: Mm.Buffers, +s: U32, +k: Nat, +b: U32, +j: U32, +e: {r == q : Maybe<&2, Me.St>}, kp: C.Kept(bs, ds, b, j), x: C.Ends(q, st, vs, fs, ds, s, k, b, j)) -> C.Ends(r, st, vs, fs, bs, s, k, b, j):
  match st kp x:
    case C.State{+us, +ps} Tuple{a1, a2} Tuple{+cs, (run, (su, (mi, (b1, b2))))}:
      (cs, (Equal.trans(Maybe<&2, Me.St>, r, q, Some{Me.St{L.Puts(us, vs), cs}}, e, run), (su, (mi, (Equal.trans(Maybe<&2, U32>, Me.Read(cs, b, j), Me.Read(ds, b, j), Me.Read(bs, b, j), b1, a1), Equal.trans(Maybe<&2, U32>, Wr.Size(cs, b), Wr.Size(ds, b), Wr.Size(bs, b), b2, a2))))))

def kept.self(+bs: Mm.Buffers, +b: U32, +j: U32) -> C.Kept(bs, bs, b, j):
  ({==}, {==})

def not.true(b: Bool, e: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, e)
    case False{}:
      {==}

def look.set(+i: U32, +x: U32, +us: L.Sets(), +vs: Xs(), +j: U32, +e: {Bool.not(U32.is_eq(i, j)) == True{} : Bool}) -> {L.Look(us, vs, j) == L.Look(Con{L.Known{i, x}, us}, vs, j) : Maybe<&2, U32>}:
  %Equal.sym(Bool, U32.is_eq(i, j), False{}, not.true(U32.is_eq(i, j), e)) : {L.Look(us, vs, j) == Bool.pick(Maybe<&2, U32>, _, Some{x}, L.Look(us, vs, j)) : Maybe<&2, U32>}
  {==}

def sure.set(+i: U32, +x: U32, +us: L.Sets(), +vs: Xs(), +fs: L.Sets(), +ps: C.Cells(), +bs: Mm.Buffers, +s: U32, +k: Nat, +m: {C.May(i) == True{} : Bool}, su: C.Sure(us, vs, fs, ps, bs, s, k)) -> C.Sure(Con{L.Known{i, x}, us}, vs, fs, ps, bs, s, k):
  match su:
    case (ha, (g, (r, (ba, al)))):
      +a = Bool.not(U32.is_eq(i, G.Rel()))
      +b = Bool.not(U32.is_eq(i, G.Base()))
      +mm = {K.and.r(L.Ok(i), a && b, m) : {a && b == True{} : Bool}}
      (ha, (K.and.i(L.Ok(i), L.Sets.ok(us), K.and.l(L.Ok(i), a && b, m), g), ((%look.set(i, x, us, vs, G.Rel(), K.and.l(a, b, mm)) : {_ == Some{Gr.U(k)} : Maybe<&2, U32>}; r), ((%look.set(i, x, us, vs, G.Base(), K.and.r(a, b, mm)) : {_ == Some{s} : Maybe<&2, U32>}; ba), al))))

def value(+e: Sh.Exp, +n: U32, +us: L.Sets(), +vs: Xs(), +fs: L.Sets(), +ps: C.Cells(), +bs: Mm.Buffers, +s: U32, +k: Nat, +v: C.Val, +r: L.Room(vs), su: C.Sure(us, vs, fs, ps, bs, s, k), +h: {C.Sx(e, us, fs, ps) == Some{v} : Maybe<&2, C.Val>}) -> C.Yields(C.Num(e, n, us, vs, bs), v, Gr.U(k)):
  match su:
    case (+ha, (+g, (+hr, (hb, +al)))):
      C.ex(e, n, us, vs, fs, ps, bs, s, k, v, r, g, ha, hr, Equal.trans(Maybe<&2, U32>, Me.At(U32, L.Puts(us, vs), G.Base(), 0), L.Look(us, vs, G.Base()), Some{s}, L.look(us, vs, G.Base(), r, g), hb), al, h)

def number(+e: Sh.Exp, +n: U32, +us: L.Sets(), +vs: Xs(), +fs: L.Sets(), +ps: C.Cells(), +bs: Mm.Buffers, +s: U32, +k: Nat, +x: U32, +r: L.Room(vs), +su: C.Sure(us, vs, fs, ps, bs, s, k), +h: {C.Sn(e, us, fs, ps) == Some{x} : Maybe<&2, U32>}) -> {C.Num(e, n, us, vs, bs) == Some{x} : Maybe<&2, U32>}:
  C.as.num(e, n, us, vs, fs, ps, bs, Gr.U(k), x, C.sn.split(e, us, vs, fs, ps, x, h), +w => a => value(e, n, us, vs, fs, ps, bs, s, k, w, r, su, a))

# the next piece of code, from the state after this one
def Next(+c: Sh.Code, +n: U32, +vs: Xs(), +fs: L.Sets(), +st: C.State, +s: U32, +k: Nat, +b: U32, +j: U32) -> Type:
  @+us: L.Sets() -> @+ps: C.Cells() -> @+bs: Mm.Buffers -> C.Sure(us, vs, fs, ps, bs, s, k) -> C.Miss(ps, s, Gr.U(k), b, j) -> {C.Go(c, us, fs, ps) == Some{st} : Maybe<&2, C.State>} -> C.Ends(Run(c, n, us, vs, bs), st, vs, fs, bs, s, k, b, j)

def step.set(+i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: L.Sets(), +vs: Xs(), +fs: L.Sets(), +ps: C.Cells(), +bs: Mm.Buffers, +st: C.State, +s: U32, +k: Nat, +b: U32, +j: U32, +r: L.Room(vs), +su: C.Sure(us, vs, fs, ps, bs, s, k), +mi: C.Miss(ps, s, Gr.U(k), b, j), +m: {C.May(i) == True{} : Bool},
    t: Sigma<U32, x => {C.Sn(e, us, fs, ps) == Some{x} : Maybe<&2, U32>} & {C.Go(d, Con{L.Known{i, x}, us}, fs, ps) == Some{st} : Maybe<&2, C.State>}>, next: Next(d, n, vs, fs, st, s, k, b, j)) -> C.Ends(Run(Sh.Code.set{i, e, d}, n, us, vs, bs), st, vs, fs, bs, s, k, b, j):
  match t:
    case (+x, (+a, h)):
      ends.from(Run(Sh.Code.set{i, e, d}, n, us, vs, bs), Run(d, n, Con{L.Known{i, x}, us}, vs, bs), st, vs, fs, bs, bs, s, k, b, j,
        (%Equal.sym(Maybe<&2, U32>, C.Num(e, n, us, vs, bs), Some{x}, number(e, n, us, vs, fs, ps, bs, s, k, x, r, su, a)) : {Maybe.bind(&2, U32, Me.St, _, y => Me.Code.run(X(d), n, 0, 0, Me.With(U32, L.Puts(us, vs), i, 0, y), bs)) == Run(d, n, Con{L.Known{i, x}, us}, vs, bs) : Maybe<&2, Me.St>}; {==}),
        kept.self(bs, b, j), next(Con{L.Known{i, x}, us})(ps)(bs)(sure.set(i, x, us, vs, fs, ps, bs, s, k, m, su))(mi)(h))

def set.if(q: Bool, +i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: L.Sets(), +vs: Xs(), +fs: L.Sets(), +ps: C.Cells(), +bs: Mm.Buffers, +st: C.State, +s: U32, +k: Nat, +b: U32, +j: U32, +r: L.Room(vs), +su: C.Sure(us, vs, fs, ps, bs, s, k), +mi: C.Miss(ps, s, Gr.U(k), b, j), +m: {C.May(i) == q : Bool},
    h: {Bool.pick(Maybe<&2, C.State>, q, Maybe.bind(&2, U32, C.State, C.Sn(e, us, fs, ps), x => C.Go(d, Con{L.Known{i, x}, us}, fs, ps)), None{}) == Some{st} : Maybe<&2, C.State>}, next: Next(d, n, vs, fs, st, s, k, b, j)) -> C.Ends(Run(Sh.Code.set{i, e, d}, n, us, vs, bs), st, vs, fs, bs, s, k, b, j):
  match q:
    case True{}:
      step.set(i, e, d, n, us, vs, fs, ps, bs, st, s, k, b, j, r, su, mi, m, Ro.bind.split(U32, C.State, C.Sn(e, us, fs, ps), x => C.Go(d, Con{L.Known{i, x}, us}, fs, ps), st, h), next)
    case False{}:
      K.none.some(C.State, C.Ends(Run(Sh.Code.set{i, e, d}, n, us, vs, bs), st, vs, fs, bs, s, k, b, j), st, h)

# where a write goes
def Aim(+a: Maybe<&2, U32>, +at: Maybe<&2, U32>, +e: Maybe<&2, U32>, +bs: Mm.Buffers, f: Mm.Buffers -> Maybe<&2, Me.St>) -> Maybe<&2, Me.St>:
  Maybe.bind(&2, U32, Me.St, Maybe.bind(&2, U32, U32, a, +x => Maybe.bind(&2, U32, U32, at, y => Some{U32.add(x, y)})), +i => Maybe.bind(&2, U32, Me.St, e, y => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, 0, i, y), f)))

def Wrote(+bs: Mm.Buffers, +ds: Mm.Buffers, +us: L.Sets(), +vs: Xs(), +fs: L.Sets(), +ps: C.Cells(), +s: U32, +k: Nat, +b: U32, +j: U32) -> Data:
  K.P2(C.Sure(us, vs, fs, ps, ds, s, k), K.P2(C.Miss(ps, s, Gr.U(k), b, j), C.Kept(bs, ds, b, j)))

def wrote(v: C.Val, +y: U32, +x: U32, +us: L.Sets(), +vs: Xs(), +fs: L.Sets(), +ps: C.Cells(), +bs: Mm.Buffers, +ds: Mm.Buffers, +s: U32, +k: Nat, +b: U32, +j: U32, +fi: C.Fits(k), su: C.Sure(us, vs, fs, ps, bs, s, k), +mi: C.Miss(ps, s, Gr.U(k), b, j), +f: {C.Found(ps, v) == Some{y} : Maybe<&2, U32>},
    +w: {Me.Write(bs, 0, C.Addr.val(v, s, Gr.U(k)), x) == Some{ds} : Maybe<&2, Mm.Buffers>}) -> Wrote(bs, ds, us, vs, fs, C.Upd.at(ps, v, x), s, k, b, j):
  match v su:
    case C.Val{+g, +i} Tuple{ha, (o, (r, (ba, +al)))}:
      +ad = C.Addr(g, s, Gr.U(k), i)
      +hi = {K.p2.snd({Me.Read(bs, 0, ad) == Some{y} : Maybe<&2, U32>}, {U32.is_lt(i, 128) == True{} : Bool}, C.find(ps, g, i, y, s, Gr.U(k), bs, al, f)) : {U32.is_lt(i, 128) == True{} : Bool}}
      ((ha, (o, (r, (ba, upd(ps, g, i, x, s, k, bs, ds, fi, hi, w, al))))), (miss.upd(ps, g, i, x, s, Gr.U(k), b, j, mi), (Wr.other(bs, 0, ad, x, ds, b, j, w, miss.found(ps, g, i, y, s, Gr.U(k), b, j, mi, f)), Wr.size(bs, 0, ad, x, ds, b, w))))

def step.then(+r: Maybe<&2, Me.St>, +d: Sh.Code, +n: U32, +us: L.Sets(), +vs: Xs(), +fs: L.Sets(), +ps: C.Cells(), +bs: Mm.Buffers, +ds: Mm.Buffers, +st: C.State, +s: U32, +k: Nat, +b: U32, +j: U32, +e: {r == Run(d, n, us, vs, ds) : Maybe<&2, Me.St>}, wr: Wrote(bs, ds, us, vs, fs, ps, s, k, b, j), h: {C.Go(d, us, fs, ps) == Some{st} : Maybe<&2, C.State>}, next: Next(d, n, vs, fs, st, s, k, b, j)) -> C.Ends(r, st, vs, fs, bs, s, k, b, j):
  match wr:
    case (su, (mi, kp)):
      ends.from(r, Run(d, n, us, vs, ds), st, vs, fs, bs, ds, s, k, b, j, e, kp, next(us)(ps)(ds)(su)(mi)(h))

def aim(+a: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: L.Sets(), +vs: Xs(), +bs: Mm.Buffers, +ds: Mm.Buffers, +s: U32, +k: Nat, +v: C.Val, +x: U32, +hb: {Me.At(U32, L.Puts(us, vs), G.Base(), 0) == Some{s} : Maybe<&2, U32>}, +ha: C.Yields(C.Num(a, n, us, vs, bs), v, Gr.U(k)), +he: {C.Num(e, n, us, vs, bs) == Some{x} : Maybe<&2, U32>}, +w: {Me.Write(bs, 0, C.Addr.val(v, s, Gr.U(k)), x) == Some{ds} : Maybe<&2, Mm.Buffers>}) ->
    {Run(Sh.Code.put{0, a, e, d}, n, us, vs, bs) == Run(d, n, us, vs, ds) : Maybe<&2, Me.St>}:
  +kk = Gr.U(k)
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, L.Puts(us, vs), G.Base(), 0), Some{s}, hb) : {Aim(_, C.Num(a, n, us, vs, bs), C.Num(e, n, us, vs, bs), bs, cs => Run(d, n, us, vs, cs)) == Run(d, n, us, vs, ds) : Maybe<&2, Me.St>}
  %Equal.sym(Maybe<&2, U32>, C.Num(a, n, us, vs, bs), Some{C.Real(kk, v)}, ha) : {Aim(Some{s}, _, C.Num(e, n, us, vs, bs), bs, cs => Run(d, n, us, vs, cs)) == Run(d, n, us, vs, ds) : Maybe<&2, Me.St>}
  %Equal.sym(Maybe<&2, U32>, C.Num(e, n, us, vs, bs), Some{x}, he) : {Aim(Some{s}, Some{C.Real(kk, v)}, _, bs, cs => Run(d, n, us, vs, cs)) == Run(d, n, us, vs, ds) : Maybe<&2, Me.St>}
  %Equal.sym(U32, U32.add(s, C.Real(kk, v)), C.Addr.val(v, s, kk), C.place(v, s, kk)) : {Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, 0, _, x), cs => Run(d, n, us, vs, cs)) == Run(d, n, us, vs, ds) : Maybe<&2, Me.St>}
  %Equal.sym(Maybe<&2, Mm.Buffers>, Me.Write(bs, 0, C.Addr.val(v, s, kk), x), Some{ds}, w) : {Maybe.bind(&2, Mm.Buffers, Me.St, _, cs => Run(d, n, us, vs, cs)) == Run(d, n, us, vs, ds) : Maybe<&2, Me.St>}
  {==}

def step.write(+a: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: L.Sets(), +vs: Xs(), +fs: L.Sets(), +ps: C.Cells(), +bs: Mm.Buffers, +st: C.State, +s: U32, +k: Nat, +b: U32, +j: U32, +r: L.Room(vs), +fi: C.Fits(k), +su: C.Sure(us, vs, fs, ps, bs, s, k), +mi: C.Miss(ps, s, Gr.U(k), b, j), +v: C.Val, +y: U32, +x: U32, +ha: {C.Sx(a, us, fs, ps) == Some{v} : Maybe<&2, C.Val>}, +hf: {C.Found(ps, v) == Some{y} : Maybe<&2, U32>}, +he: {C.Sn(e, us, fs, ps) == Some{x} : Maybe<&2, U32>},
    +hb: {Me.At(U32, L.Puts(us, vs), G.Base(), 0) == Some{s} : Maybe<&2, U32>}, h: {C.Go(d, us, fs, C.Upd.at(ps, v, x)) == Some{st} : Maybe<&2, C.State>}, ca: Wr.Can(bs, 0, C.Addr.val(v, s, Gr.U(k)), x), next: Next(d, n, vs, fs, st, s, k, b, j)) -> C.Ends(Run(Sh.Code.put{0, a, e, d}, n, us, vs, bs), st, vs, fs, bs, s, k, b, j):
  match ca:
    case (+ds, +w):
      step.then(Run(Sh.Code.put{0, a, e, d}, n, us, vs, bs), d, n, us, vs, fs, C.Upd.at(ps, v, x), bs, ds, st, s, k, b, j,
        aim(a, e, d, n, us, vs, bs, ds, s, k, v, x, hb, value(a, n, us, vs, fs, ps, bs, s, k, v, r, su, ha), number(e, n, us, vs, fs, ps, bs, s, k, x, r, su, he), w),
        wrote(v, y, x, us, vs, fs, ps, bs, ds, s, k, b, j, fi, su, mi, hf, w), h, next)

def base(+us: L.Sets(), +vs: Xs(), +fs: L.Sets(), +ps: C.Cells(), +bs: Mm.Buffers, +s: U32, +k: Nat, +r: L.Room(vs), su: C.Sure(us, vs, fs, ps, bs, s, k)) -> {Me.At(U32, L.Puts(us, vs), G.Base(), 0) == Some{s} : Maybe<&2, U32>}:
  match su:
    case (_, (g, (_, (hb, _)))):
      Equal.trans(Maybe<&2, U32>, Me.At(U32, L.Puts(us, vs), G.Base(), 0), L.Look(us, vs, G.Base()), Some{s}, L.look(us, vs, G.Base(), r, g), hb)

def all.of(+us: L.Sets(), +vs: Xs(), +fs: L.Sets(), +ps: C.Cells(), +bs: Mm.Buffers, +s: U32, +k: Nat, su: C.Sure(us, vs, fs, ps, bs, s, k)) -> C.All(ps, s, Gr.U(k), bs):
  match su:
    case (_, (_, (_, (_, al)))):
      al

def Put.rest(+d: Sh.Code, +e: Sh.Exp, +us: L.Sets(), +fs: L.Sets(), +ps: C.Cells(), +v: C.Val) -> Maybe<&2, C.State>:
  Maybe.bind(&2, U32, C.State, C.Found(ps, v), _ => Maybe.bind(&2, U32, C.State, C.Sn(e, us, fs, ps), x => C.Go(d, us, fs, C.Upd.at(ps, v, x))))

def put.value(+a: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: L.Sets(), +vs: Xs(), +fs: L.Sets(), +ps: C.Cells(), +bs: Mm.Buffers, +st: C.State, +s: U32, +k: Nat, +b: U32, +j: U32, +r: L.Room(vs), +fi: C.Fits(k), +su: C.Sure(us, vs, fs, ps, bs, s, k), +mi: C.Miss(ps, s, Gr.U(k), b, j), +v: C.Val, +y: U32, +ha: {C.Sx(a, us, fs, ps) == Some{v} : Maybe<&2, C.Val>}, +hf: {C.Found(ps, v) == Some{y} : Maybe<&2, U32>},
    t: Sigma<U32, x => {C.Sn(e, us, fs, ps) == Some{x} : Maybe<&2, U32>} & {C.Go(d, us, fs, C.Upd.at(ps, v, x)) == Some{st} : Maybe<&2, C.State>}>, next: Next(d, n, vs, fs, st, s, k, b, j)) -> C.Ends(Run(Sh.Code.put{0, a, e, d}, n, us, vs, bs), st, vs, fs, bs, s, k, b, j):
  match t:
    case (+x, (+he, h)):
      step.write(a, e, d, n, us, vs, fs, ps, bs, st, s, k, b, j, r, fi, su, mi, v, y, x, ha, hf, he, base(us, vs, fs, ps, bs, s, k, r, su), h,
        can(bs, C.Addr.val(v, s, Gr.U(k)), y, x, C.found(v, ps, y, s, Gr.U(k), bs, all.of(us, vs, fs, ps, bs, s, k, su), hf)), next)

def put.place(+a: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: L.Sets(), +vs: Xs(), +fs: L.Sets(), +ps: C.Cells(), +bs: Mm.Buffers, +st: C.State, +s: U32, +k: Nat, +b: U32, +j: U32, +r: L.Room(vs), +fi: C.Fits(k), +su: C.Sure(us, vs, fs, ps, bs, s, k), +mi: C.Miss(ps, s, Gr.U(k), b, j), +v: C.Val, +ha: {C.Sx(a, us, fs, ps) == Some{v} : Maybe<&2, C.Val>},
    t: Sigma<U32, y => {C.Found(ps, v) == Some{y} : Maybe<&2, U32>} & {Maybe.bind(&2, U32, C.State, C.Sn(e, us, fs, ps), x => C.Go(d, us, fs, C.Upd.at(ps, v, x))) == Some{st} : Maybe<&2, C.State>}>, next: Next(d, n, vs, fs, st, s, k, b, j)) -> C.Ends(Run(Sh.Code.put{0, a, e, d}, n, us, vs, bs), st, vs, fs, bs, s, k, b, j):
  match t:
    case (+y, (+hf, h)):
      put.value(a, e, d, n, us, vs, fs, ps, bs, st, s, k, b, j, r, fi, su, mi, v, y, ha, hf, Ro.bind.split(U32, C.State, C.Sn(e, us, fs, ps), x => C.Go(d, us, fs, C.Upd.at(ps, v, x)), st, h), next)

def put.aim(+a: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: L.Sets(), +vs: Xs(), +fs: L.Sets(), +ps: C.Cells(), +bs: Mm.Buffers, +st: C.State, +s: U32, +k: Nat, +b: U32, +j: U32, +r: L.Room(vs), +fi: C.Fits(k), +su: C.Sure(us, vs, fs, ps, bs, s, k), +mi: C.Miss(ps, s, Gr.U(k), b, j),
    t: Sigma<C.Val, v => {C.Sx(a, us, fs, ps) == Some{v} : Maybe<&2, C.Val>} & {Put.rest(d, e, us, fs, ps, v) == Some{st} : Maybe<&2, C.State>}>, next: Next(d, n, vs, fs, st, s, k, b, j)) -> C.Ends(Run(Sh.Code.put{0, a, e, d}, n, us, vs, bs), st, vs, fs, bs, s, k, b, j):
  match t:
    case (+v, (+ha, h)):
      put.place(a, e, d, n, us, vs, fs, ps, bs, st, s, k, b, j, r, fi, su, mi, v, ha, Ro.bind.split(U32, C.State, C.Found(ps, v), _ => Maybe.bind(&2, U32, C.State, C.Sn(e, us, fs, ps), x => C.Go(d, us, fs, C.Upd.at(ps, v, x))), st, h), next)

def put.if(q: Bool, +u: U32, +a: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: L.Sets(), +vs: Xs(), +fs: L.Sets(), +ps: C.Cells(), +bs: Mm.Buffers, +st: C.State, +s: U32, +k: Nat, +b: U32, +j: U32, +r: L.Room(vs), +fi: C.Fits(k), +su: C.Sure(us, vs, fs, ps, bs, s, k), +mi: C.Miss(ps, s, Gr.U(k), b, j), +q0: {U32.is_eq(u, 0) == q : Bool},
    h: {Bool.pick(Maybe<&2, C.State>, q, Maybe.bind(&2, C.Val, C.State, C.Sx(a, us, fs, ps), +v => Put.rest(d, e, us, fs, ps, v)), None{}) == Some{st} : Maybe<&2, C.State>}, next: Next(d, n, vs, fs, st, s, k, b, j)) -> C.Ends(Run(Sh.Code.put{u, a, e, d}, n, us, vs, bs), st, vs, fs, bs, s, k, b, j):
  match q:
    case True{}:
      %Equal.sym(U32, u, 0, No.eq.of(u, 0, q0)) : C.Ends(Run(Sh.Code.put{_, a, e, d}, n, us, vs, bs), st, vs, fs, bs, s, k, b, j)
      put.aim(a, e, d, n, us, vs, fs, ps, bs, st, s, k, b, j, r, fi, su, mi, Ro.bind.split(C.Val, C.State, C.Sx(a, us, fs, ps), +v => Put.rest(d, e, us, fs, ps, v), st, h), next)
    case False{}:
      K.none.some(C.State, C.Ends(Run(Sh.Code.put{u, a, e, d}, n, us, vs, bs), st, vs, fs, bs, s, k, b, j), st, h)

def If.run(+x: U32, +a: Sh.Code, +e: Sh.Code, +d: Sh.Code, +n: U32, +ws: Xs(), +bs: Mm.Buffers) -> Maybe<&2, Me.St>:
  Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(X(a), n, 0, 0, ws, bs), Me.Code.run(X(e), n, 0, 0, ws, bs)), us => ds => Me.Code.run(X(d), n, 0, 0, us, ds))

# after one of the two pieces: m is its run
def if.rest(+m: Maybe<&2, Me.St>, s1: C.State, +d: Sh.Code, +n: U32, +vs: Xs(), +fs: L.Sets(), +bs: Mm.Buffers, +st: C.State, +s: U32, +k: Nat, +b: U32, +j: U32, x: C.Ends(m, s1, vs, fs, bs, s, k, b, j), h: {C.Go(d, C.State.us(s1), fs, C.State.ps(s1)) == Some{st} : Maybe<&2, C.State>}, next: Next(d, n, vs, fs, st, s, k, b, j)) ->
    C.Ends(Me.St.then(m, us => ds => Me.Code.run(X(d), n, 0, 0, us, ds)), st, vs, fs, bs, s, k, b, j):
  match s1 x:
    case C.State{+us, +ps} Tuple{+ds, (+run, (su, (mi, kp)))}:
      ends.from(Me.St.then(m, ws => cs => Me.Code.run(X(d), n, 0, 0, ws, cs)), Run(d, n, us, vs, ds), st, vs, fs, bs, ds, s, k, b, j,
        (%Equal.sym(Maybe<&2, Me.St>, m, Some{Me.St{L.Puts(us, vs), ds}}, run) : {Me.St.then(_, ws => cs => Me.Code.run(X(d), n, 0, 0, ws, cs)) == Run(d, n, us, vs, ds) : Maybe<&2, Me.St>}; {==}), kp, next(us)(ps)(ds)(su)(mi)(h))

def pick.ends(q: Bool, +ma: Maybe<&2, Me.St>, +mb: Maybe<&2, Me.St>, +ga: Maybe<&2, C.State>, +gb: Maybe<&2, C.State>, +s1: C.State, +vs: Xs(), +fs: L.Sets(), +bs: Mm.Buffers, +s: U32, +k: Nat, +b: U32, +j: U32, h: {Bool.pick(Maybe<&2, C.State>, q, ga, gb) == Some{s1} : Maybe<&2, C.State>},
    na: {ga == Some{s1} : Maybe<&2, C.State>} -> C.Ends(ma, s1, vs, fs, bs, s, k, b, j), nb: {gb == Some{s1} : Maybe<&2, C.State>} -> C.Ends(mb, s1, vs, fs, bs, s, k, b, j)) -> C.Ends(Bool.pick(Maybe<&2, Me.St>, q, ma, mb), s1, vs, fs, bs, s, k, b, j):
  match q:
    case True{}:
      na(h)
    case False{}:
      nb(h)

def If.split(+t: Sh.Exp, +a: Sh.Code, +e: Sh.Code, +d: Sh.Code, +us: L.Sets(), +fs: L.Sets(), +ps: C.Cells(), +st: C.State) -> Type:
  Sigma<U32, x => {C.Sn(t, us, fs, ps) == Some{x} : Maybe<&2, U32>} & {Maybe.bind(&2, C.State, C.State, Bool.pick(Maybe<&2, C.State>, U32.is_ne(x, 0), C.Go(a, us, fs, ps), C.Go(e, us, fs, ps)), +s1 => C.Go(d, C.State.us(s1), fs, C.State.ps(s1))) == Some{st} : Maybe<&2, C.State>}>

def if.state(+x: U32, +a: Sh.Code, +e: Sh.Code, +d: Sh.Code, +n: U32, +us: L.Sets(), +vs: Xs(), +fs: L.Sets(), +ps: C.Cells(), +bs: Mm.Buffers, +st: C.State, +s: U32, +k: Nat, +b: U32, +j: U32,
    t: Sigma<C.State, s1 => {Bool.pick(Maybe<&2, C.State>, U32.is_ne(x, 0), C.Go(a, us, fs, ps), C.Go(e, us, fs, ps)) == Some{s1} : Maybe<&2, C.State>} & {C.Go(d, C.State.us(s1), fs, C.State.ps(s1)) == Some{st} : Maybe<&2, C.State>}>,
    na: @+s1: C.State -> {C.Go(a, us, fs, ps) == Some{s1} : Maybe<&2, C.State>} -> C.Ends(Run(a, n, us, vs, bs), s1, vs, fs, bs, s, k, b, j), ne: @+s1: C.State -> {C.Go(e, us, fs, ps) == Some{s1} : Maybe<&2, C.State>} -> C.Ends(Run(e, n, us, vs, bs), s1, vs, fs, bs, s, k, b, j), nd: Next(d, n, vs, fs, st, s, k, b, j)) ->
    C.Ends(If.run(x, a, e, d, n, L.Puts(us, vs), bs), st, vs, fs, bs, s, k, b, j):
  match t:
    case (+s1, (h1, h2)):
      if.rest(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Run(a, n, us, vs, bs), Run(e, n, us, vs, bs)), s1, d, n, vs, fs, bs, st, s, k, b, j,
        pick.ends(U32.is_ne(x, 0), Run(a, n, us, vs, bs), Run(e, n, us, vs, bs), C.Go(a, us, fs, ps), C.Go(e, us, fs, ps), s1, vs, fs, bs, s, k, b, j, h1, na(s1), ne(s1)), h2, nd)

def if.all(+t: Sh.Exp, +a: Sh.Code, +e: Sh.Code, +d: Sh.Code, +n: U32, +us: L.Sets(), +vs: Xs(), +fs: L.Sets(), +ps: C.Cells(), +bs: Mm.Buffers, +st: C.State, +s: U32, +k: Nat, +b: U32, +j: U32, +r: L.Room(vs), +su: C.Sure(us, vs, fs, ps, bs, s, k), sp: If.split(t, a, e, d, us, fs, ps, st),
    na: @+s1: C.State -> {C.Go(a, us, fs, ps) == Some{s1} : Maybe<&2, C.State>} -> C.Ends(Run(a, n, us, vs, bs), s1, vs, fs, bs, s, k, b, j), ne: @+s1: C.State -> {C.Go(e, us, fs, ps) == Some{s1} : Maybe<&2, C.State>} -> C.Ends(Run(e, n, us, vs, bs), s1, vs, fs, bs, s, k, b, j), nd: Next(d, n, vs, fs, st, s, k, b, j)) ->
    C.Ends(Run(Sh.Code.if{t, a, e, d}, n, us, vs, bs), st, vs, fs, bs, s, k, b, j):
  match sp:
    case (+x, (+ht, h)):
      %Equal.sym(Maybe<&2, U32>, C.Num(t, n, us, vs, bs), Some{x}, number(t, n, us, vs, fs, ps, bs, s, k, x, r, su, ht)) : C.Ends(Maybe.bind(&2, U32, Me.St, _, y => If.run(y, a, e, d, n, L.Puts(us, vs), bs)), st, vs, fs, bs, s, k, b, j)
      if.state(x, a, e, d, n, us, vs, fs, ps, bs, st, s, k, b, j, Ro.bind.split(C.State, C.State, Bool.pick(Maybe<&2, C.State>, U32.is_ne(x, 0), C.Go(a, us, fs, ps), C.Go(e, us, fs, ps)), +s1 => C.Go(d, C.State.us(s1), fs, C.State.ps(s1)), st, h), na, ne, nd)

# THE THEOREM. b and j: any word that the list does not have
def go(c: Sh.Code, +n: U32, +us: L.Sets(), +vs: Xs(), +fs: L.Sets(), +ps: C.Cells(), +bs: Mm.Buffers, +st: C.State, +s: U32, +k: Nat, +b: U32, +j: U32, +r: L.Room(vs), +fi: C.Fits(k), +su: C.Sure(us, vs, fs, ps, bs, s, k), +mi: C.Miss(ps, s, Gr.U(k), b, j), h: {C.Go(c, us, fs, ps) == Some{st} : Maybe<&2, C.State>}) ->
    C.Ends(Run(c, n, us, vs, bs), st, vs, fs, bs, s, k, b, j):
  match c:
    case Sh.Code.end{}:
      %K.some.inj(C.State, C.State{us, ps}, st, h) : C.Ends(Run(Sh.Code.end{}, n, us, vs, bs), _, vs, fs, bs, s, k, b, j)
      (bs, ({==}, (su, (mi, ({==}, {==})))))
    case Sh.Code.set{+i, +e, +d}:
      set.if(C.May(i), i, e, d, n, us, vs, fs, ps, bs, st, s, k, b, j, r, su, mi, {==}, h, +u1 => +p1 => +b1 => +s1 => +m1 => g => go(d, n, u1, vs, fs, p1, b1, st, s, k, b, j, r, fi, s1, m1, g))
    case Sh.Code.put{+u, +a, +e, +d}:
      put.if(U32.is_eq(u, 0), u, a, e, d, n, us, vs, fs, ps, bs, st, s, k, b, j, r, fi, su, mi, {==}, h, +u1 => +p1 => +b1 => +s1 => +m1 => g => go(d, n, u1, vs, fs, p1, b1, st, s, k, b, j, r, fi, s1, m1, g))
    case Sh.Code.if{+t, +a, +e, +d}:
      if.all(t, a, e, d, n, us, vs, fs, ps, bs, st, s, k, b, j, r, su,
        Ro.bind.split(U32, C.State, C.Sn(t, us, fs, ps), +x => Maybe.bind(&2, C.State, C.State, Bool.pick(Maybe<&2, C.State>, U32.is_ne(x, 0), C.Go(a, us, fs, ps), C.Go(e, us, fs, ps)), +s1 => C.Go(d, C.State.us(s1), fs, C.State.ps(s1))), st, h),
        +s1 => g => go(a, n, us, vs, fs, ps, bs, s1, s, k, b, j, r, fi, su, mi, g), +s1 => g => go(e, n, us, vs, fs, ps, bs, s1, s, k, b, j, r, fi, su, mi, g), +u1 => +p1 => +b1 => +x1 => +m1 => g => go(d, n, u1, vs, fs, p1, b1, st, s, k, b, j, r, fi, x1, m1, g))
    case Sh.Code.switch{+e, +cs, +d}:
      K.none.some(C.State, C.Ends(Run(Sh.Code.switch{e, cs, d}, n, us, vs, bs), st, vs, fs, bs, s, k, b, j), st, h)
    case Sh.Code.case{+a, +d}:
      K.none.some(C.State, C.Ends(Run(Sh.Code.case{a, d}, n, us, vs, bs), st, vs, fs, bs, s, k, b, j), st, h)
