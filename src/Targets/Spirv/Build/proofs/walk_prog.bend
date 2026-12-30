# Build: the functions of a book are those of its program
# =======================================================
#
# The walk (Targets/shared/walk.bend) takes the newest home first. So the program has the homes of
# its items in this order, and its functions are the ones that Link takes (Ls.Source.bodies).

import Base
import ../../tuning.bend as Tune
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Boo
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/spec.bend as Ss
import ../../../../Compiler/Select/proofs/source.bend as So
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Build/impl.bend as Bd
import ../../../../Compiler/Build/program.bend as Bp
import ../../../../Compiler/Build/proofs/fun_names.bend as Fun
import ../../../shared/walk.bend as Wk
import ../../../shared/proofs/walk_homes.bend as H
import ../../../shared/proofs/walk_step.bend as S
import ../../../shared/proofs/walk_ok.bend as O
import ../../../shared/proofs/walk_book.bend as Wb
import ../../../shared/proofs/walk_prog.bend as P
import ../../../shared/homes.bend as Wl
import ../../Code/impl.bend as Cd
import ../../Link/impl.bend as Lk
import ../../Link/spec.bend as Ls
import ../../Link/proofs/prog_ok.bend as Po
import ../impl.bend as Sb
import ../program.bend as Spb
import ./code_names.bend as Cn

# Names
# -----

def Bs() -> Data:
  List<&2, Cd.Body>

# x, when one of the tests before it needs it
def names.if(a: Bool, b: Bool, c: Bool, -x: Bool, f: Boo.True(c) -> Boo.True(x)) -> Boo.True(Bool.or(Bool.not(a), Bool.or(b, Bool.or(Bool.not(c), x)))):
  match a b c:
    case False{} _ _:
      {==}
    case True{} True{} _:
      {==}
    case True{} False{} False{}:
      {==}
    case True{} False{} True{}:
      f({==})

def start.if(a: Bool, b: Bool, -x: Bool, f: Boo.True(b) -> Boo.True(x)) -> Boo.True(Bool.or(Bool.not(Bool.and(a, b)), x)):
  match a b:
    case False{} _:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      f({==})

# the functions of the blocks bs name what these blocks name
def names(+h: Nt.Home, +bs: List<&2, Fl.Block>, +s: Nt.Side, +k: List<&2, Word(8n)>) -> Boo.True(P.Names(~Tune.limits(), Bs(), b => Sb.Bodies.homes(b), fs => Sb.Obj.of(fs), h, bs, s, k)):
  names.if(Fs.Blocks.are_of(bs, h, 0n), Nt.Home.is_eq(h, Nt.Home.def{s, k}), Fun.Funs.has(Sl.Home.funs(~Tune.limits(), bs), s, k), Bp.Homes.has(Sb.Bodies.homes(Sb.Obj.of(Sl.Home.funs(~Tune.limits(), bs))), Nt.Home.def{s, k}),
    x => Cn.funs.homes.has(Sl.Home.funs(~Tune.limits(), bs), Nil{}, s, k, x))

# the functions of the start: rt has those of the runtime
def Start.of(rt: List<&2, Nt.Fun>, bs: List<&2, Fl.Block>) -> Bs():
  Sb.Funs.bodies(rt, Sb.Funs.bodies(Sl.Home.funs(~Tune.limits(), bs), Nil{}))

def start.names(+rt: List<&2, Nt.Fun>, +bs: List<&2, Fl.Block>, +s: Nt.Side, +k: List<&2, Word(8n)>) -> Boo.True(Bool.or(Bool.not(Bool.and(Fs.Blocks.are_of(bs, Nt.Home.rt{}, Fs.Prog.start()), Fun.Funs.has(Sl.Home.funs(~Tune.limits(), bs), s, k))), Bp.Homes.has(Sb.Bodies.homes(Start.of(rt, bs)), Nt.Home.def{s, k}))):
  start.if(Fs.Blocks.are_of(bs, Nt.Home.rt{}, Fs.Prog.start()), Fun.Funs.has(Sl.Home.funs(~Tune.limits(), bs), s, k), Bp.Homes.has(Sb.Bodies.homes(Start.of(rt, bs)), Nt.Home.def{s, k}), x => Cn.start.homes.has(rt, Sl.Home.funs(~Tune.limits(), bs), s, k, x))

# Functions
# ---------

def funs.bodies.app(fs: List<&2, Nt.Fun>, +r1: List<&2, Cd.Body>, +r2: List<&2, Cd.Body>) ->
  {List.append(&2, Cd.Body, Sb.Funs.bodies(fs, r1), r2) == Sb.Funs.bodies(fs, List.append(&2, Cd.Body, r1, r2)) : List<&2, Cd.Body>}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      Equal.cong(List<&2, Cd.Body>, List<&2, Cd.Body>, xs => Con{Cd.Fun.body(f), xs},
        List.append(&2, Cd.Body, Sb.Funs.bodies(rest, r1), r2), Sb.Funs.bodies(rest, List.append(&2, Cd.Body, r1, r2)),
        funs.bodies.app(rest, r1, r2))

def funs.bodies.same(fs: List<&2, Nt.Fun>, +r: List<&2, Cd.Body>) -> {Sb.Funs.bodies(fs, r) == Ls.Funs.bodies(fs, r) : List<&2, Cd.Body>}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      Equal.cong(List<&2, Cd.Body>, List<&2, Cd.Body>, xs => Con{Cd.Fun.body(f), xs}, Sb.Funs.bodies(rest, r), Ls.Funs.bodies(rest, r), funs.bodies.same(rest, r))

# the parts of the homes hs, as Link takes them
def Homes.native(+hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>) -> List<&2, Nt.Part>:
  Ss.Parts.native(~Tune.limits(), Bp.Homes.parts(~Tune.limits(), hs, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)))

# the object o of a home before the functions r
def part.bodies(m: Maybe<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +kn: Bd.Known, +o: Bs(), +ps: List<&2, Fs.Part>, +r: Bs(), e: {Wb.Def.obj(~Tune.limits(), ~List<&2, Cd.Body>, ~Sb.Obj.of, kn, s, m) == Some{o} : Maybe<&2, Bs()>}) ->
  {List.append(&2, Cd.Body, o, Ls.Parts.bodies(Ss.Parts.native(~Tune.limits(), ps), r)) == Ls.Parts.bodies(Ss.Parts.native(~Tune.limits(), Bp.Part.con(~Tune.limits(), m, Nt.Home.def{s, k}, s, kn, ps)), r) : Bs()}:
  match m:
    case Some{+d}:
      +fs = Sl.Home.funs(~Tune.limits(), Bp.Def.blocks(~Tune.limits(), kn, s, d))
      +q = Ls.Parts.bodies(Ss.Parts.native(~Tune.limits(), ps), r)
      %Equal.sym(Bs(), o, Sb.Obj.of(fs), Wb.obj.blocks(~Tune.limits(), ~List<&2, Cd.Body>, ~Sb.Obj.of, kn, s, d, o, e)) : {List.append(&2, Cd.Body, _, q) == Ls.Funs.bodies(fs, q) : Bs()}
      Equal.trans(Bs(), List.append(&2, Cd.Body, Sb.Funs.bodies(fs, Nil{}), q), Sb.Funs.bodies(fs, q), Ls.Funs.bodies(fs, q), funs.bodies.app(fs, Nil{}, q), funs.bodies.same(fs, q))
    case None{}:
      K.none.some(Bs(), {List.append(&2, Cd.Body, o, Ls.Parts.bodies(Ss.Parts.native(~Tune.limits(), ps), r)) == Ls.Parts.bodies(Ss.Parts.native(~Tune.limits(), Bp.Part.con(~Tune.limits(), None{}, Nt.Home.def{s, k}, s, kn, ps)), r) : Bs()}, o, e)

def seen.or(v: Wk.Seen<Bs()>) -> {Maybe.default(&2, Bs(), Wk.Seen.obj(Bs(), Some{v}), Nil{}) == S.Seen.obj(Bs(), v) : Bs()}:
  match v:
    case Wk.Seen{_, _, _}:
      {==}

# the functions of the items qs are those of their homes
def items.bodies(qs: List<&2, H.Item<Bs()>>, +all: List<&2, H.Item<Bs()>>, +n: Nat, +ds: List<&2, Bk.Def>, +r: Bs(), -ss: List<&2, Nt.Home>, h: S.Items.ok(Bs(), b => Sb.Bodies.homes(b), qs, ss, g => P.The(~Tune.limits(), ~List<&2, Cd.Body>, ~Sb.Obj.of, n, ds, g)), f: Wb.Found(Bs(), qs, all)) ->
  {Sb.Homes.bodies(H.Items.homes(Bs(), qs), H.Items.table(Bs(), all), r) == Ls.Parts.bodies(Homes.native(H.Items.homes(Bs(), qs), n, ds), r) : Bs()}:
  match qs:
    case Nil{}:
      {==}
    case Con{H.Item{+s, +k, +v}, +rest}:
      (e, (_, (_, (_, o)))) = h
      (a, b) = f
      +g = {Nt.Home.def{s, k} : Nt.Home}
      +hs = H.Items.homes(Bs(), rest)
      +t = H.Items.table(Bs(), all)
      %Equal.sym(Maybe<&2, Wk.Seen<Bs()>>, Wl.Homes.get(Wk.Seen<Bs()>, g, t), Some{v}, Equal.trans(Maybe<&2, Wk.Seen<Bs()>>, Wl.Homes.get(Wk.Seen<Bs()>, g, t), H.Items.find(Bs(), all, g), Some{v}, H.table.find(Bs(), all, g), a)) :
        {List.append(&2, Cd.Body, Maybe.default(&2, Bs(), Wk.Seen.obj(Bs(), _), Nil{}), Sb.Homes.bodies(hs, t, r)) == Ls.Parts.bodies(Homes.native(Con{g, hs}, n, ds), r) : Bs()}
      %Equal.sym(Bs(), Maybe.default(&2, Bs(), Wk.Seen.obj(Bs(), Some{v}), Nil{}), S.Seen.obj(Bs(), v), seen.or(v)) : {List.append(&2, Cd.Body, _, Sb.Homes.bodies(hs, t, r)) == Ls.Parts.bodies(Homes.native(Con{g, hs}, n, ds), r) : Bs()}
      %Equal.sym(Bs(), Sb.Homes.bodies(hs, t, r), Ls.Parts.bodies(Homes.native(hs, n, ds), r), items.bodies(rest, all, n, ds, r, ss, o, b)) : {List.append(&2, Cd.Body, S.Seen.obj(Bs(), v), _) == Ls.Parts.bodies(Homes.native(Con{g, hs}, n, ds), r) : Bs()}
      part.bodies(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), s, k, Bd.Known.of(~Tune.limits(), n, ds), S.Seen.obj(Bs(), v), Bp.Homes.parts(~Tune.limits(), hs, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)), r, e)

def walk.bodies(w: Wk.Walk<Bd.Book, Bs()>, +qs: List<&2, H.Item<Bs()>>, +n: Nat, +ds: List<&2, Bk.Def>, +r: Bs(), +ss: List<&2, Nt.Home>, -I: Bd.Book -> List<&2, H.Item<Bs()>> -> Data, h: O.Ended(Bs(), b => Sb.Bodies.homes(b), Bd.Book, w, ss, g => P.The(~Tune.limits(), ~List<&2, Cd.Body>, ~Sb.Obj.of, n, ds, g), I, qs)) ->
  {Sb.Walk.bodies(w, r) == Ls.Parts.bodies(Homes.native(H.Items.homes(Bs(), qs), n, ds), r) : Bs()}:
  match w:
    case Wk.Walk{+ns, +hs, +k, +ts, +st}:
      (e1, (_, (e3, (_, (+io, _))))) = h
      %Equal.sym(Wl.Homes<Wk.Seen<Bs()>>, hs, H.Items.table(Bs(), qs), e1) : {Sb.Homes.bodies(ts, _, r) == Ls.Parts.bodies(Homes.native(H.Items.homes(Bs(), qs), n, ds), r) : Bs()}
      %Equal.sym(List<&2, Nt.Home>, ts, H.Items.homes(Bs(), qs), e3) : {Sb.Homes.bodies(_, H.Items.table(Bs(), qs), r) == Ls.Parts.bodies(Homes.native(H.Items.homes(Bs(), qs), n, ds), r) : Bs()}
      items.bodies(qs, qs, n, ds, r, ss, io, Wb.found.all(Bs(), b => Sb.Bodies.homes(b), qs, ss, g => P.The(~Tune.limits(), ~List<&2, Cd.Body>, ~Sb.Obj.of, n, ds, g), io))

# The program
# -----------

def WalkFrom(+rt: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>) -> Data:
  Sigma<&2, &2, List<&2, Nt.Home>, hs =>
    K.P2(Bp.Homes.are_ok(~Tune.limits(), n, ds, hs),
      {Sb.Book.bodies.of(rt, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)) ==
       Ls.Source.bodies(Rup.Source{rt, Sl.Home.funs(~Tune.limits(), Bp.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), n, ds))), Ss.Parts.native(~Tune.limits(), Bp.Homes.parts(~Tune.limits(), hs, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)))}) : List<&2, Cd.Body>})>

def start.bodies(+rt: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>) -> {Sb.Funs.bodies(rt, Sb.Funs.bodies(fs, Nil{})) == Ls.Funs.bodies(rt, Ls.Funs.bodies(fs, Nil{})) : Bs()}:
  %funs.bodies.same(fs, Nil{}) : {Sb.Funs.bodies(rt, Sb.Funs.bodies(fs, Nil{})) == Ls.Funs.bodies(rt, _) : Bs()}
  funs.bodies.same(rt, Sb.Funs.bodies(fs, Nil{}))

def walked.from(+rt: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, +w: Wk.Walk<Bd.Book, Bs()>,
  h: O.Walked(Bs(), b => Sb.Bodies.homes(b), Bd.Book, w, Sb.Bodies.homes(Start.of(rt, Bp.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), n, ds)))), g => P.The(~Tune.limits(), ~List<&2, Cd.Body>, ~Sb.Obj.of, n, ds, g), y => q => {y == Bd.Book{Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)} : Bd.Book})) ->
  Sigma<&2, &2, List<&2, Nt.Home>, hs => K.P2(Bp.Homes.are_ok(~Tune.limits(), n, ds, hs), {Sb.Walk.bodies(w, Start.of(rt, Bp.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), n, ds)))) == Ls.Source.bodies(Rup.Source{rt, Sl.Home.funs(~Tune.limits(), Bp.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), n, ds))), Homes.native(hs, n, ds)}) : Bs()})>:
  (+qs, +e) = h
  +st = Bp.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), n, ds))
  +ss = Sb.Bodies.homes(Start.of(rt, st))
  (H.Items.homes(Bs(), qs), (P.new.ok(~Tune.limits(), ~List<&2, Cd.Body>, ~(b => Sb.Bodies.homes(b)), ~Sb.Obj.of, ~(+h => +bs => +s => +k => names(h, bs, s, k)), qs, n, ds, ss,
      P.start.named(~Tune.limits(), ~List<&2, Nt.Fun>, ~(x => bs => Sb.Bodies.homes(Start.of(x, bs))), ~(+x => +bs => +s => +k => start.names(x, bs, s, k)), rt, n, ds),
      Wb.ended.facts(Bs(), b => Sb.Bodies.homes(b), Bd.Book, w, ss, g => P.The(~Tune.limits(), ~List<&2, Cd.Body>, ~Sb.Obj.of, n, ds, g), y => q => {y == Bd.Book{Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)} : Bd.Book}, qs, e)),
    (%start.bodies(rt, Sl.Home.funs(~Tune.limits(), st)) : {Sb.Walk.bodies(w, Start.of(rt, st)) == Ls.Parts.bodies(Homes.native(H.Items.homes(Bs(), qs), n, ds), _) : Bs()};
      walk.bodies(w, qs, n, ds, Start.of(rt, st), ss, y => q => {y == Bd.Book{Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)} : Bd.Book}, e))))

# FACT: rt stays abstract here, so that Bend does not evaluate the runtime
def walk.from(+rt: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>) -> WalkFrom(rt, n, ds):
  +kn = Bd.Known.of(~Tune.limits(), n, ds)
  +b = {Bd.Book{Bd.Defs.of(ds), kn} : Bd.Book}
  %Equal.sym(List<&2, Nt.Fun>, Bd.Start.funs(kn), Sl.Home.funs(~Tune.limits(), Bp.Start.blocks(~Tune.limits(), kn)), P.start.same(~Tune.limits(), kn)) :
    Sigma<&2, &2, List<&2, Nt.Home>, hs => K.P2(Bp.Homes.are_ok(~Tune.limits(), n, ds, hs), {Sb.Start.bodies(Sb.Funs.bodies(rt, Sb.Funs.bodies(_, Nil{})), b) == Ls.Source.bodies(Rup.Source{rt, Sl.Home.funs(~Tune.limits(), Bp.Start.blocks(~Tune.limits(), kn)), Homes.native(hs, n, ds)}) : Bs()})>
  walked.from(rt, n, ds, Wk.Program.walk(~Bd.Book, ~List<&2, Cd.Body>, ~Sb.Bodies.homes, ~(st => h => Wk.Book.get(~Tune.limits(), ~List<&2, Cd.Body>, ~Sb.Obj.of, st, h)), Bd.Defs.of(ds), Sb.Bodies.homes(Start.of(rt, Bp.Start.blocks(~Tune.limits(), kn))), b),
    Wb.book.walk(~Tune.limits(), ~List<&2, Cd.Body>, ~Sb.Bodies.homes, ~Sb.Obj.of, b, Sb.Bodies.homes(Start.of(rt, Bp.Start.blocks(~Tune.limits(), kn)))))

# Bytes
# -----

def u32.bytes.same(x: U32, +r: List<&2, Word(8n)>) ->
  {Sb.U32.bytes(x, r) == Ls.U32.bytes(x, r) : List<&2, Word(8n)>}:
  match x:
    case U32{_}:
      {==}

def words.bytes.same(ws: List<&2, U32>, +r: List<&2, Word(8n)>) ->
  {Sb.Words.bytes(ws, r) == Ls.Words.bytes(ws, r) : List<&2, Word(8n)>}:
  match ws:
    case Nil{}:
      {==}
    case Con{U32{+w}, +rest}:
      Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, t => Ls.U32.bytes(U32{w}, t),
        Sb.Words.bytes(rest, r), Ls.Words.bytes(rest, r), words.bytes.same(rest, r))

def code.bytes.same(+ms: List<&2, U32>, ws: List<&2, U32>) ->
  {Sb.Code.bytes(ms, ws) == Ls.Code.bytes(ms, ws) : List<&2, Word(8n)>}:
  match ws:
    case Nil{}:
      +n = U32.from_nat(List.length(&2, U32, ms))
      +sw = Sb.Words.bytes(ms, Nil{})
      +lw = Ls.Words.bytes(ms, Nil{})
      Equal.trans(List<&2, Word(8n)>,
        Sb.U32.bytes(1, Sb.U32.bytes(n, sw)),
        Ls.U32.bytes(1, Ls.U32.bytes(n, sw)),
        Ls.U32.bytes(1, Ls.U32.bytes(n, lw)),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, t => Ls.U32.bytes(1, t),
          Sb.U32.bytes(n, sw), Ls.U32.bytes(n, sw), u32.bytes.same(n, sw)),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, t => Ls.U32.bytes(1, Ls.U32.bytes(n, t)), sw, lw, words.bytes.same(ms, Nil{})))
    case Con{+x, +rest}:
      +n = U32.from_nat(List.length(&2, U32, ms))
      +st = Sb.U32.bytes(x, Sb.Words.bytes(rest, Nil{}))
      +lt = Ls.U32.bytes(x, Ls.Words.bytes(rest, Nil{}))
      +et : {st == lt : List<&2, Word(8n)>} =
        Equal.trans(List<&2, Word(8n)>, st, Ls.U32.bytes(x, Sb.Words.bytes(rest, Nil{})), lt,
          u32.bytes.same(x, Sb.Words.bytes(rest, Nil{})),
          Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, t => Ls.U32.bytes(x, t),
            Sb.Words.bytes(rest, Nil{}), Ls.Words.bytes(rest, Nil{}), words.bytes.same(rest, Nil{})))
      +sw = Sb.Words.bytes(ms, st)
      +lw = Ls.Words.bytes(ms, lt)
      +ew : {sw == lw : List<&2, Word(8n)>} =
        Equal.trans(List<&2, Word(8n)>, sw, Sb.Words.bytes(ms, lt), lw,
          Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, t => Sb.Words.bytes(ms, t), st, lt, et),
          words.bytes.same(ms, lt))
      Equal.trans(List<&2, Word(8n)>,
        Sb.U32.bytes(1, Sb.U32.bytes(n, sw)),
        Ls.U32.bytes(1, Ls.U32.bytes(n, sw)),
        Ls.U32.bytes(1, Ls.U32.bytes(n, lw)),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, t => Ls.U32.bytes(1, t),
          Sb.U32.bytes(n, sw), Ls.U32.bytes(n, sw), u32.bytes.same(n, sw)),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, t => Ls.U32.bytes(1, Ls.U32.bytes(n, t)), sw, lw, ew))

def code.bytes.box.same(+b: Lk.Box, ws: List<&2, U32>) ->
  {Sb.Code.bytes.box(b, ws) == Ls.Code.bytes.box(b, ws) : List<&2, Word(8n)>}:
  match ws:
    case Nil{}:
      code.bytes.same(Lk.Box.words(b), Nil{})
    case Con{+x, +rest}:
      code.bytes.same(Lk.Box.words(b), Con{x, rest})

def map.code.bytes.eq(m: Maybe<&2, List<&2, U32>>, +b: Lk.Box) ->
  {Maybe.map(&2, List<&2, U32>, List<&2, Word(8n)>, ws => Sb.Code.bytes.box(b, ws), m) ==
   Maybe.map(&2, List<&2, U32>, List<&2, Word(8n)>, ws => Ls.Code.bytes.box(b, ws), m) : Maybe<&2, List<&2, Word(8n)>>}:
  match m:
    case None{}:
      {==}
    case Some{+ws}:
      Equal.cong(List<&2, Word(8n)>, Maybe<&2, List<&2, Word(8n)>>, t => Some{t},
        Sb.Code.bytes.box(b, ws), Ls.Code.bytes.box(b, ws), code.bytes.box.same(b, ws))

def bodies.bytes.eq(+b: Lk.Box, +bs: List<&2, Cd.Body>, +most: U32) ->
  {Sb.Bodies.bytes.of(b, bs, most) == Ls.Bodies.bytes.of(b, bs, most) : Maybe<&2, List<&2, Word(8n)>>}:
  map.code.bytes.eq(Lk.Program.code.box(b, bs, most), b)

def walk.from.subst(+rt1: List<&2, Nt.Fun>, +rt2: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>,
  e: {rt1 == rt2 : List<&2, Nt.Fun>}, h: WalkFrom(rt2, n, ds)) -> WalkFrom(rt1, n, ds):
  %Equal.sym(List<&2, Nt.Fun>, rt1, rt2, e) : WalkFrom(_, n, ds)
  h

def from.law.of(+b: Lk.Box, +rt: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Bp.Homes.are_ok(~Tune.limits(), n, ds, hs),
  +most: U32, +w: List<&2, Word(8n)>,
  eb: {Sb.Book.bodies.of(rt, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)) == Ls.Source.bodies(Rup.Source{rt, Sl.Home.funs(~Tune.limits(), Bp.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), n, ds))), Ss.Parts.native(~Tune.limits(), Bp.Homes.parts(~Tune.limits(), hs, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)))}) : List<&2, Cd.Body>},
  e: {Sb.Bodies.bytes.of(b, Sb.Book.bodies.of(rt, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {Ls.Bodies.bytes.of(b, Ls.Source.bodies(Rup.Source{rt, Sl.Home.funs(~Tune.limits(), Bp.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), n, ds))), Ss.Parts.native(~Tune.limits(), Bp.Homes.parts(~Tune.limits(), hs, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)))}), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}:
  +bs1 = Sb.Book.bodies.of(rt, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds))
  +bs2 = Ls.Source.bodies(Rup.Source{rt, Sl.Home.funs(~Tune.limits(), Bp.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), n, ds))), Ss.Parts.native(~Tune.limits(), Bp.Homes.parts(~Tune.limits(), hs, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)))})
  Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Ls.Bodies.bytes.of(b, bs2, most), Sb.Bodies.bytes.of(b, bs2, most), Some{w},
    Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Sb.Bodies.bytes.of(b, bs2, most), Ls.Bodies.bytes.of(b, bs2, most), bodies.bytes.eq(b, bs2, most)),
    Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Sb.Bodies.bytes.of(b, bs2, most), Sb.Bodies.bytes.of(b, bs1, most), Some{w},
      Equal.cong(List<&2, Cd.Body>, Maybe<&2, List<&2, Word(8n)>>, bs => Sb.Bodies.bytes.of(b, bs, most), bs2, bs1, Equal.sym(List<&2, Cd.Body>, bs1, bs2, eb)), e))

def bodies.bytes.def(+bs: List<&2, Cd.Body>, +most: U32) ->
  {Sb.Bodies.bytes(bs, most) == Sb.Bodies.bytes.of(Lk.Box{}, bs, most) : Maybe<&2, List<&2, Word(8n)>>}:
  {==}

def prog.of(+n: Nat, +ds: List<&2, Bk.Def>, +most: U32, +w: List<&2, Word(8n)>,
  h: WalkFrom(Rt.Runtime.funs(~Tune.layout()), n, ds),
  e: {Sb.Bodies.bytes(Sb.Book.bodies.of(Rt.Runtime.funs(~Tune.layout()), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) ->
  Spb.Program.of(n, ds, most, w):
  (+hs, (+ok, eb)) = h
  +c : Rup.Source = Rup.Source{Rt.Runtime.funs(~Tune.layout()), Sl.Home.funs(~Tune.limits(), Bp.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), n, ds))), Ss.Parts.native(~Tune.limits(), Bp.Homes.parts(~Tune.limits(), hs, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)))}
  +bs = Sb.Book.bodies.of(Rt.Runtime.funs(~Tune.layout()), Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds))
  (hs, (ok,
    (%P.prog.source(~Tune.layout(), ~Tune.limits(), n, ds, hs) : {Ls.Source.bytes(_, most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>};
     %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Ls.Source.bytes(c, most), Ls.Bodies.bytes.of(Lk.Box{}, Ls.Source.bodies(c), most), Po.source.bytes.def(c, most)) : {_ == Some{w} : Maybe<&2, List<&2, Word(8n)>>};
     from.law.of(Lk.Box{}, Rt.Runtime.funs(~Tune.layout()), n, ds, hs, ok, most, w, eb,
       (%bodies.bytes.def(bs, most) : {_ == Some{w} : Maybe<&2, List<&2, Word(8n)>>}; e)))))

# LAW: a compiled SPIR-V program of the book ds is that of its program with some closed homes hs
def Spb.program.prog(n, ds, most, w, e):
  prog.of(n, ds, most, w, walk.from.subst(Rt.Runtime.funs(~Tune.layout()), Rt.Runtime.funs.of(Tune.layout()), n, ds, So.runtime.eq(~Tune.layout()), walk.from(Rt.Runtime.funs.of(Tune.layout()), n, ds)), e)
