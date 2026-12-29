# SPIR-V Build: the program that ends at once with a status
# ==========================================================
#
# Proves that Status.source(none) compiles and links to Status.bytes(Status.word(none)),
# abstracting Rt.Layout.main() as a variable so no checker evaluates large runtime addresses.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Boo
import ../../../../Shared/proofs/nat.bend as Ta
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Np
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flat/proofs/asks.bend as As
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../../../Compiler/Select/proofs/spec.bend as Ss
import ../../../../Compiler/Select/proofs/source.bend as Se
import ../../Machine/impl.bend as Ma
import ../../Code/impl.bend as Cd
import ../../Link/impl.bend as Lk
import ../../Link/spec.bend as Ls
import ../../Link/proofs/nums.bend as Nu
import ../../Link/proofs/prog_ok.bend as Po
import ../impl.bend as Sb
import ../program.bend as Spb
import ./rt_labs.bend as Rl
import ./rt_len.bend as Rln
import ./rt_top_ok.bend as Rto

# Length of linked code
# ---------------------

def Bodies.len(bs: List<&2, Cd.Body>) -> Nat:
  match bs:
    case Nil{}:
      0n
    case Con{Cd.Body{_, _, _, ws}, rest}:
      Nat.add(List.length(&2, Cd.Word32, ws), Bodies.len(rest))

def words.link.len(ws: List<&2, Cd.Word32>, +ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +r: List<&2, U32>) ->
  {List.length(&2, U32, Lk.Words.link(ws, ps, ls, r)) == Nat.add(List.length(&2, Cd.Word32, ws), List.length(&2, U32, r)) : Nat}:
  match ws:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n,
        List.length(&2, U32, Lk.Words.link(rest, ps, ls, r)),
        Nat.add(List.length(&2, Cd.Word32, rest), List.length(&2, U32, r)),
        words.link.len(rest, ps, ls, r))

def bodies.link.len(bs: List<&2, Cd.Body>, +ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>) ->
  {List.length(&2, U32, Lk.Bodies.link(bs, ps, ls)) == Bodies.len(bs) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{Cd.Body{_, _, _, +ws}, +rest}:
      Equal.trans(Nat,
        List.length(&2, U32, Lk.Words.link(ws, ps, ls, Lk.Bodies.link(rest, ps, ls))),
        Nat.add(List.length(&2, Cd.Word32, ws), List.length(&2, U32, Lk.Bodies.link(rest, ps, ls))),
        Nat.add(List.length(&2, Cd.Word32, ws), Bodies.len(rest)),
        words.link.len(ws, ps, ls, Lk.Bodies.link(rest, ps, ls)),
        Equal.cong(Nat, Nat, n => Nat.add(List.length(&2, Cd.Word32, ws), n),
          List.length(&2, U32, Lk.Bodies.link(rest, ps, ls)), Bodies.len(rest),
          bodies.link.len(rest, ps, ls)))

# Bridging Nat <= U32.to_nat(lim) without expanding lim
# -----------------------------------------------------

def u32.to_nat.from(+k: Nat, h: {N.fits(32n, k) == True{} : Bool}) -> {U32.to_nat(U32.from_nat(k)) == k : Nat}:
  %Equal.sym(U32, U32.from_nat(k), U32{N.from(32n, k)}, N.u32.from(k)) : {U32.to_nat(_) == k : Nat}
  N.fits.eq(32n, k, h)

def nat.le.u32(+k: Nat, +lim: U32, hfits: {N.fits(32n, k) == True{} : Bool}, hle: {U32.is_le(U32.from_nat(k), lim) == True{} : Bool}) ->
  {Nat.is_le(k, U32.to_nat(lim)) == True{} : Bool}:
  %u32.to_nat.from(k, hfits) : {Nat.is_le(_, U32.to_nat(lim)) == True{} : Bool}
  Q.le.nat(U32.from_nat(k), lim, hle)

# General Program.code success lemma (never evaluates Boot.out or Code.limit)
# ---------------------------------------------------------------------------

def pick.true(-A: Data, b: Bool, +x: A, +y: A, h: {b == True{} : Bool}) -> {Bool.pick(A, b, x, y) == x : A}:
  match b h:
    case True{} _:
      {==}
    case False{} e:
      K.ft({y == x : A}, Equal.sym(Bool, False{}, True{}, e))

def and.not.true(a: Bool, b: Bool, ha: {a == False{} : Bool}, hb: {b == True{} : Bool}) -> {Bool.and(Bool.not(a), b) == True{} : Bool}:
  match a b ha hb:
    case False{} True{} _ _:
      {==}
    case True{} _ e _:
      K.ft({Bool.and(False{}, b) == True{} : Bool}, e)
    case False{} False{} _ e:
      K.ft({False{} == True{} : Bool}, Equal.sym(Bool, False{}, True{}, e))

def code.fit.of(+ws: List<&2, U32>, +lim: U32, +len: Nat,
  elen: {List.length(&2, U32, ws) == len : Nat},
  hlen: {Nat.is_le(len, U32.to_nat(lim)) == True{} : Bool}) ->
  {Lk.Code.fit.in(ws, lim) == Some{ws} : Maybe<&2, List<&2, U32>>}:
  pick.true(Maybe<&2, List<&2, U32>>, Nat.is_le(List.length(&2, U32, ws), U32.to_nat(lim)), Some{ws}, None{},
    (%Equal.sym(Nat, List.length(&2, U32, ws), len, elen) : {Nat.is_le(_, U32.to_nat(lim)) == True{} : Bool}; hlen))

def bind.some(-A: Data, -B: Data, +m: Maybe<&2, A>, +x: A, f: A -> Maybe<&2, B>, +r: B,
  hm: {m == Some{x} : Maybe<&2, A>}, hf: {f(x) == Some{r} : Maybe<&2, B>}) ->
  {Maybe.bind(&2, A, B, m, f) == Some{r} : Maybe<&2, B>}:
  %Equal.sym(Maybe<&2, A>, m, Some{x}, hm) : {Maybe.bind(&2, A, B, _, f) == Some{r} : Maybe<&2, B>}
  hf

def and.true(+a: Bool, +b: Bool, ha: {a == True{} : Bool}, hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, ha) : {Bool.and(_, b) == True{} : Bool}
  hb

def bodies.code.of(+as: List<&2, Cd.Body>, +n: U32,
  hlack: {Lk.Bodies.lack(as, Lk.Places.of(as, 5, Nm.Trie.empty{})) == False{} : Bool},
  hlab: {Lk.Labels.fit(Lk.Labels.of(as, Lk.Labels.new())) == True{} : Bool},
  hdis: {Lk.Places.distinct(as, Nm.Trie.empty{}) == True{} : Bool}) ->
  {Lk.Bodies.code(as, n) == Some{Con{U32.or(Ma.Op.number(Ma.Op.go{}), 1280), Con{0, Con{0, Con{6, Con{U32.mul(2, n), Lk.Bodies.link(as, Lk.Places.of(as, 5, Nm.Trie.empty{}), Lk.Labels.trie(Lk.Labels.of(as, Lk.Labels.new())))}}}}}} : Maybe<&2, List<&2, U32>>}:
  +ps = Lk.Places.of(as, 5, Nm.Trie.empty{})
  +ls = Lk.Labels.of(as, Lk.Labels.new())
  +ws : List<&2, U32> = Con{U32.or(Ma.Op.number(Ma.Op.go{}), 1280), Con{0, Con{0, Con{6, Con{U32.mul(2, n), Lk.Bodies.link(as, ps, Lk.Labels.trie(ls))}}}}}
  pick.true(Maybe<&2, List<&2, U32>>, Bool.and(Bool.and(Bool.not(Lk.Bodies.lack(as, ps)), Lk.Labels.fit(ls)), Lk.Places.distinct(as, Nm.Trie.empty{})), Some{ws}, None{},
    and.true(Bool.and(Bool.not(Lk.Bodies.lack(as, ps)), Lk.Labels.fit(ls)), Lk.Places.distinct(as, Nm.Trie.empty{}),
      and.not.true(Lk.Bodies.lack(as, ps), Lk.Labels.fit(ls), hlack, hlab), hdis))

def program.code.go.true(ok: Bool, +regs: List<&2, Nt.Wd>, +bs: List<&2, Cd.Body>, +n: U32, +lim: U32,
  h: {ok == True{} : Bool}) ->
  {Lk.Program.code.go(ok, regs, bs, n, lim) == Maybe.bind(&2, List<&2, U32>, List<&2, U32>, Lk.Bodies.code(Con{Cd.Out.body(Lk.Boot.out.of(regs, Lk.Frames.pages(n)), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), bs}}, n), w => Lk.Code.fit.in(w, lim)) : Maybe<&2, List<&2, U32>>}:
  match ok h:
    case True{} _:
      {==}
    case False{} e:
      K.ft({None{} == Maybe.bind(&2, List<&2, U32>, List<&2, U32>, Lk.Bodies.code(Con{Cd.Out.body(Lk.Boot.out.of(regs, Lk.Frames.pages(n)), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), bs}}, n), w => Lk.Code.fit.in(w, lim)) : Maybe<&2, List<&2, U32>>}, Equal.sym(Bool, False{}, True{}, e))

def program.code.finish(+regs: List<&2, Nt.Wd>, +bs: List<&2, Cd.Body>, +most: U32, +lim: U32, +ws: List<&2, U32>, +len: Nat,
  htop: {Nat.is_le(Lk.Bodies.top(bs, 8n), U32.to_nat(Bool.pick(U32, U32.is_lt(most, 16777216), most, 16777215))) == True{} : Bool},
  hbc: {Lk.Bodies.code(Con{Cd.Out.body(Lk.Boot.out.of(regs, Lk.Frames.pages(U32.from_nat(Lk.Bodies.top(bs, 8n)))), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), bs}}, U32.from_nat(Lk.Bodies.top(bs, 8n))) == Some{ws} : Maybe<&2, List<&2, U32>>},
  elen: {List.length(&2, U32, ws) == len : Nat},
  hlen: {Nat.is_le(len, U32.to_nat(lim)) == True{} : Bool}) ->
  {Lk.Program.code.with(regs, bs, most, lim) == Some{ws} : Maybe<&2, List<&2, U32>>}:
  +cap = Bool.pick(U32, U32.is_lt(most, 16777216), most, 16777215)
  +hfit = code.fit.of(ws, lim, len, elen, hlen)
  +hbind = bind.some(List<&2, U32>, List<&2, U32>,
    Lk.Bodies.code(Con{Cd.Out.body(Lk.Boot.out.of(regs, Lk.Frames.pages(U32.from_nat(Lk.Bodies.top(bs, 8n)))), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), bs}}, U32.from_nat(Lk.Bodies.top(bs, 8n))),
    ws, w => Lk.Code.fit.in(w, lim), ws, hbc, hfit)
  Equal.trans(Maybe<&2, List<&2, U32>>,
    Lk.Program.code.with(regs, bs, most, lim),
    Maybe.bind(&2, List<&2, U32>, List<&2, U32>,
      Lk.Bodies.code(Con{Cd.Out.body(Lk.Boot.out.of(regs, Lk.Frames.pages(U32.from_nat(Lk.Bodies.top(bs, 8n)))), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), bs}}, U32.from_nat(Lk.Bodies.top(bs, 8n))),
      w => Lk.Code.fit.in(w, lim)),
    Some{ws},
    program.code.go.true(Nat.is_le(Lk.Bodies.top(bs, 8n), U32.to_nat(cap)), regs, bs, U32.from_nat(Lk.Bodies.top(bs, 8n)), lim, htop),
    hbind)

def All(+regs: List<&2, Nt.Wd>, +bs: List<&2, Cd.Body>) -> List<&2, Cd.Body>:
  Con{Cd.Out.body(Lk.Boot.out.of(regs, Lk.Frames.pages(U32.from_nat(Lk.Bodies.top(bs, 8n)))), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), bs}}

def program.code.gen(+regs: List<&2, Nt.Wd>, +bs: List<&2, Cd.Body>, +most: U32, +lim: U32,
  htop: {Nat.is_le(Lk.Bodies.top(bs, 8n), U32.to_nat(Bool.pick(U32, U32.is_lt(most, 16777216), most, 16777215))) == True{} : Bool},
  hlack: {Lk.Bodies.lack(All(regs, bs), Lk.Places.of(All(regs, bs), 5, Nm.Trie.empty{})) == False{} : Bool},
  hlab: {Lk.Labels.fit(Lk.Labels.of(All(regs, bs), Lk.Labels.new())) == True{} : Bool},
  hdis: {Lk.Places.distinct(All(regs, bs), Nm.Trie.empty{}) == True{} : Bool},
  hlen: {Nat.is_le(Nat.add(Bodies.len(All(regs, bs)), 5n), U32.to_nat(lim)) == True{} : Bool}) ->
  Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with(regs, bs, most, lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>:
  +as = All(regs, bs)
  +n = U32.from_nat(Lk.Bodies.top(bs, 8n))
  +ps = Lk.Places.of(as, 5, Nm.Trie.empty{})
  +ls = Lk.Labels.of(as, Lk.Labels.new())
  +ws : List<&2, U32> = Con{U32.or(Ma.Op.number(Ma.Op.go{}), 1280), Con{0, Con{0, Con{6, Con{U32.mul(2, n), Lk.Bodies.link(as, ps, Lk.Labels.trie(ls))}}}}}
  +hbc = bodies.code.of(as, n, hlack, hlab, hdis)
  +elen : {List.length(&2, U32, ws) == Nat.add(Bodies.len(as), 5n) : Nat} =
    Equal.trans(Nat, List.length(&2, U32, ws), Nat.add(5n, Bodies.len(as)), Nat.add(Bodies.len(as), 5n),
      Equal.cong(Nat, Nat, k => 5n+k, List.length(&2, U32, Lk.Bodies.link(as, ps, Lk.Labels.trie(ls))), Bodies.len(as), bodies.link.len(as, ps, Lk.Labels.trie(ls))),
      K.add.comm(5n, Bodies.len(as)))
  (ws, program.code.finish(regs, bs, most, lim, ws, Nat.add(Bodies.len(as), 5n), htop, hbc, elen, hlen))

# Status bodies (abstracting Rt.Layout.main() and Rp.Start.regs() so big addresses are never evaluated)
# -----------------------------------------------------------------------------------------------------

def Regs8(r0: Nat, r1: Nat, r2: Nat, r3: Nat, r4: Nat, r5: Nat, r6: Nat) -> List<&2, Nt.Wd>:
  [Nt.Wd.adr{r0}, Nt.Wd.adr{r1}, Nt.Wd.adr{r2}, Nt.Wd.adr{r3}, Nt.Wd.adr{r4}, Nt.Wd.adr{r5}, Nt.Wd.adr{r6}, Nt.Wd.nil{}]

# Status.bytes matches Bodies.bytes(Source.bodies(Status.source(none)), Locals.few())
# -----------------------------------------------------------------------------------

def funs.bodies.same(fs: List<&2, Nt.Fun>, +r: List<&2, Cd.Body>) -> {Ls.Funs.bodies(fs, r) == Sb.Funs.bodies(fs, r) : List<&2, Cd.Body>}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      Equal.cong(List<&2, Cd.Body>, List<&2, Cd.Body>, xs => Con{Cd.Fun.body(f), xs}, Ls.Funs.bodies(rest, r), Sb.Funs.bodies(rest, r), funs.bodies.same(rest, r))

def source.bodies.same(+rs: List<&2, Nt.Fun>, +ss: List<&2, Nt.Fun>) ->
  {Ls.Source.bodies(Rp.Source{rs, ss, Nil{}}) == Sb.Funs.bodies(rs, Sb.Funs.bodies(ss, Nil{})) : List<&2, Cd.Body>}:
  Equal.trans(List<&2, Cd.Body>,
    Ls.Funs.bodies(rs, Ls.Funs.bodies(ss, Nil{})),
    Ls.Funs.bodies(rs, Sb.Funs.bodies(ss, Nil{})),
    Sb.Funs.bodies(rs, Sb.Funs.bodies(ss, Nil{})),
    Equal.cong(List<&2, Cd.Body>, List<&2, Cd.Body>, r => Ls.Funs.bodies(rs, r), Ls.Funs.bodies(ss, Nil{}), Sb.Funs.bodies(ss, Nil{}), funs.bodies.same(ss, Nil{})),
    funs.bodies.same(rs, Sb.Funs.bodies(ss, Nil{})))

def u32.bytes.same(x: U32, +r: List<&2, Word(8n)>) ->
  {Ls.U32.bytes(x, r) == Sb.U32.bytes(x, r) : List<&2, Word(8n)>}:
  match x:
    case U32{_}:
      {==}

def words.bytes.same(ws: List<&2, U32>, +r: List<&2, Word(8n)>) ->
  {Ls.Words.bytes(ws, r) == Sb.Words.bytes(ws, r) : List<&2, Word(8n)>}:
  match ws:
    case Nil{}:
      {==}
    case Con{U32{+w}, +rest}:
      Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, t => Sb.U32.bytes(U32{w}, t),
        Ls.Words.bytes(rest, r), Sb.Words.bytes(rest, r), words.bytes.same(rest, r))

def code.bytes.same(+ms: List<&2, U32>, ws: List<&2, U32>) ->
  {Ls.Code.bytes(ms, ws) == Sb.Code.bytes(ms, ws) : List<&2, Word(8n)>}:
  match ws:
    case Nil{}:
      +n = U32.from_nat(List.length(&2, U32, ms))
      +lw = Ls.Words.bytes(ms, Nil{})
      +sw = Sb.Words.bytes(ms, Nil{})
      Equal.trans(List<&2, Word(8n)>,
        Ls.U32.bytes(1, Ls.U32.bytes(n, lw)),
        Sb.U32.bytes(1, Sb.U32.bytes(n, lw)),
        Sb.U32.bytes(1, Sb.U32.bytes(n, sw)),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, t => Sb.U32.bytes(1, t),
          Ls.U32.bytes(n, lw), Sb.U32.bytes(n, lw), u32.bytes.same(n, lw)),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, t => Sb.U32.bytes(1, Sb.U32.bytes(n, t)), lw, sw, words.bytes.same(ms, Nil{})))
    case Con{+x, +rest}:
      +n = U32.from_nat(List.length(&2, U32, ms))
      +lt = Ls.U32.bytes(x, Ls.Words.bytes(rest, Nil{}))
      +st = Sb.U32.bytes(x, Sb.Words.bytes(rest, Nil{}))
      +et : {lt == st : List<&2, Word(8n)>} =
        Equal.trans(List<&2, Word(8n)>, lt, Sb.U32.bytes(x, Ls.Words.bytes(rest, Nil{})), st,
          u32.bytes.same(x, Ls.Words.bytes(rest, Nil{})),
          Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, t => Sb.U32.bytes(x, t),
            Ls.Words.bytes(rest, Nil{}), Sb.Words.bytes(rest, Nil{}), words.bytes.same(rest, Nil{})))
      +lw = Ls.Words.bytes(ms, lt)
      +sw = Sb.Words.bytes(ms, st)
      +ew : {lw == sw : List<&2, Word(8n)>} =
        Equal.trans(List<&2, Word(8n)>, lw, Ls.Words.bytes(ms, st), sw,
          Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, t => Ls.Words.bytes(ms, t), lt, st, et),
          words.bytes.same(ms, st))
      Equal.trans(List<&2, Word(8n)>,
        Ls.U32.bytes(1, Ls.U32.bytes(n, lw)),
        Sb.U32.bytes(1, Sb.U32.bytes(n, lw)),
        Sb.U32.bytes(1, Sb.U32.bytes(n, sw)),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, t => Sb.U32.bytes(1, t),
          Ls.U32.bytes(n, lw), Sb.U32.bytes(n, lw), u32.bytes.same(n, lw)),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, t => Sb.U32.bytes(1, Sb.U32.bytes(n, t)), lw, sw, ew))

def code.bytes.box.same(+b: Lk.Box, ws: List<&2, U32>) ->
  {Ls.Code.bytes.box(b, ws) == Sb.Code.bytes.box(b, ws) : List<&2, Word(8n)>}:
  match ws:
    case Nil{}:
      code.bytes.same(Lk.Box.words(b), Nil{})
    case Con{+x, +rest}:
      code.bytes.same(Lk.Box.words(b), Con{x, rest})

def map.code.bytes.some(m: Maybe<&2, List<&2, U32>>, +b: Lk.Box, +ws: List<&2, U32>,
  e: {m == Some{ws} : Maybe<&2, List<&2, U32>>}) ->
  {Maybe.map(&2, List<&2, U32>, List<&2, Word(8n)>, u => Ls.Code.bytes.box(b, u), m) ==
   Some{Maybe.default(&2, List<&2, Word(8n)>, Maybe.map(&2, List<&2, U32>, List<&2, Word(8n)>, u => Sb.Code.bytes.box(b, u), m), Nil{})} : Maybe<&2, List<&2, Word(8n)>>}:
  %Equal.sym(Maybe<&2, List<&2, U32>>, m, Some{ws}, e) :
    {Maybe.map(&2, List<&2, U32>, List<&2, Word(8n)>, u => Ls.Code.bytes.box(b, u), _) ==
     Some{Maybe.default(&2, List<&2, Word(8n)>, Maybe.map(&2, List<&2, U32>, List<&2, Word(8n)>, u => Sb.Code.bytes.box(b, u), _), Nil{})} : Maybe<&2, List<&2, Word(8n)>>}
  Equal.cong(List<&2, Word(8n)>, Maybe<&2, List<&2, Word(8n)>>, t => Some{t},
    Ls.Code.bytes.box(b, ws), Sb.Code.bytes.box(b, ws), code.bytes.box.same(b, ws))

def status.bytes.for(+b: Lk.Box, +rs: List<&2, Nt.Fun>, +none: Bool,
  h: Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.box(b, Sb.Funs.bodies(rs, Sb.Funs.bodies([Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{Ss.Status.word(none)}}}], Nil{})), Sb.Locals.few()) == Some{ws} : Maybe<&2, List<&2, U32>>}>) ->
  {Ls.Bodies.bytes.of(b, Ls.Source.bodies(Rp.Source{rs, [Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{Ss.Status.word(none)}}}], Nil{}}), Sb.Locals.few()) == Some{Sb.Status.bytes.of(b, rs, Ss.Status.word(none))} : Maybe<&2, List<&2, Word(8n)>>}:
  (+ws, e) = h
  +s : List<&2, Nt.Fun> = [Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{Ss.Status.word(none)}}}]
  +bs = Sb.Funs.bodies(rs, Sb.Funs.bodies(s, Nil{}))
  %Equal.sym(List<&2, Cd.Body>, Ls.Source.bodies(Rp.Source{rs, s, Nil{}}), bs, source.bodies.same(rs, s)) :
    {Ls.Bodies.bytes.of(b, _, Sb.Locals.few()) == Some{Sb.Status.bytes.of(b, rs, Ss.Status.word(none))} : Maybe<&2, List<&2, Word(8n)>>}
  map.code.bytes.some(Lk.Program.code.box(b, bs, Sb.Locals.few()), b, ws, e)

def status.bytes.subst(+b: Lk.Box, +rs1: List<&2, Nt.Fun>, +rs2: List<&2, Nt.Fun>, +none: Bool,
  e: {rs1 == rs2 : List<&2, Nt.Fun>},
  h: {Ls.Bodies.bytes.of(b, Ls.Source.bodies(Rp.Source{rs2, [Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{Ss.Status.word(none)}}}], Nil{}}), Sb.Locals.few()) == Some{Sb.Status.bytes.of(b, rs2, Ss.Status.word(none))} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {Ls.Bodies.bytes.of(b, Ls.Source.bodies(Rp.Source{rs1, [Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{Ss.Status.word(none)}}}], Nil{}}), Sb.Locals.few()) == Some{Sb.Status.bytes.of(b, rs1, Ss.Status.word(none))} : Maybe<&2, List<&2, Word(8n)>>}:
  %Equal.sym(List<&2, Nt.Fun>, rs1, rs2, e) :
    {Ls.Bodies.bytes.of(b, Ls.Source.bodies(Rp.Source{_, [Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{Ss.Status.word(none)}}}], Nil{}}), Sb.Locals.few()) == Some{Sb.Status.bytes.of(b, _, Ss.Status.word(none))} : Maybe<&2, List<&2, Word(8n)>>}
  h

def Wd.is_adr(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.adr{_}:
      True{}
    case _:
      False{}

def Wd.is_nil(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.nil{}:
      True{}
    case _:
      False{}

def wd.adr.of(w: Nt.Wd, h: {Wd.is_adr(w) == True{} : Bool}) -> Sigma<&2, &2, Nat, r => {w == Nt.Wd.adr{r} : Nt.Wd}>:
  match w:
    case Nt.Wd.ptr{a, b, c, d}:
      K.ff(Sigma<&2, &2, Nat, r => {Nt.Wd.ptr{a, b, c, d} == Nt.Wd.adr{r} : Nt.Wd}>, h)
    case Nt.Wd.ctor{a}:
      K.ff(Sigma<&2, &2, Nat, r => {Nt.Wd.ctor{a} == Nt.Wd.adr{r} : Nt.Wd}>, h)
    case Nt.Wd.odd{a}:
      K.ff(Sigma<&2, &2, Nat, r => {Nt.Wd.odd{a} == Nt.Wd.adr{r} : Nt.Wd}>, h)
    case Nt.Wd.lab{a}:
      K.ff(Sigma<&2, &2, Nat, r => {Nt.Wd.lab{a} == Nt.Wd.adr{r} : Nt.Wd}>, h)
    case Nt.Wd.rfl{}:
      K.ff(Sigma<&2, &2, Nat, r => {Nt.Wd.rfl{} == Nt.Wd.adr{r} : Nt.Wd}>, h)
    case Nt.Wd.opq{}:
      K.ff(Sigma<&2, &2, Nat, r => {Nt.Wd.opq{} == Nt.Wd.adr{r} : Nt.Wd}>, h)
    case Nt.Wd.nil{}:
      K.ff(Sigma<&2, &2, Nat, r => {Nt.Wd.nil{} == Nt.Wd.adr{r} : Nt.Wd}>, h)
    case Nt.Wd.nat{a}:
      K.ff(Sigma<&2, &2, Nat, r => {Nt.Wd.nat{a} == Nt.Wd.adr{r} : Nt.Wd}>, h)
    case Nt.Wd.word{a, b}:
      K.ff(Sigma<&2, &2, Nat, r => {Nt.Wd.word{a, b} == Nt.Wd.adr{r} : Nt.Wd}>, h)
    case Nt.Wd.u32{a}:
      K.ff(Sigma<&2, &2, Nat, r => {Nt.Wd.u32{a} == Nt.Wd.adr{r} : Nt.Wd}>, h)
    case Nt.Wd.fun{a}:
      K.ff(Sigma<&2, &2, Nat, r => {Nt.Wd.fun{a} == Nt.Wd.adr{r} : Nt.Wd}>, h)
    case Nt.Wd.exp{a}:
      K.ff(Sigma<&2, &2, Nat, r => {Nt.Wd.exp{a} == Nt.Wd.adr{r} : Nt.Wd}>, h)
    case Nt.Wd.none{}:
      K.ff(Sigma<&2, &2, Nat, r => {Nt.Wd.none{} == Nt.Wd.adr{r} : Nt.Wd}>, h)
    case Nt.Wd.hdr{a, b}:
      K.ff(Sigma<&2, &2, Nat, r => {Nt.Wd.hdr{a, b} == Nt.Wd.adr{r} : Nt.Wd}>, h)
    case Nt.Wd.fwd{a}:
      K.ff(Sigma<&2, &2, Nat, r => {Nt.Wd.fwd{a} == Nt.Wd.adr{r} : Nt.Wd}>, h)
    case Nt.Wd.adr{a}:
      (a, {==})
    case Nt.Wd.num{a}:
      K.ff(Sigma<&2, &2, Nat, r => {Nt.Wd.num{a} == Nt.Wd.adr{r} : Nt.Wd}>, h)
    case Nt.Wd.arr{a, b, c, d}:
      K.ff(Sigma<&2, &2, Nat, r => {Nt.Wd.arr{a, b, c, d} == Nt.Wd.adr{r} : Nt.Wd}>, h)
    case Nt.Wd.flat{a, b}:
      K.ff(Sigma<&2, &2, Nat, r => {Nt.Wd.flat{a, b} == Nt.Wd.adr{r} : Nt.Wd}>, h)
    case Nt.Wd.slot{a, b}:
      K.ff(Sigma<&2, &2, Nat, r => {Nt.Wd.slot{a, b} == Nt.Wd.adr{r} : Nt.Wd}>, h)
    case Nt.Wd.raw{a}:
      K.ff(Sigma<&2, &2, Nat, r => {Nt.Wd.raw{a} == Nt.Wd.adr{r} : Nt.Wd}>, h)

def wd.nil.of(w: Nt.Wd, h: {Wd.is_nil(w) == True{} : Bool}) -> {w == Nt.Wd.nil{} : Nt.Wd}:
  match w:
    case Nt.Wd.ptr{a, b, c, d}:
      K.ff({Nt.Wd.ptr{a, b, c, d} == Nt.Wd.nil{} : Nt.Wd}, h)
    case Nt.Wd.ctor{a}:
      K.ff({Nt.Wd.ctor{a} == Nt.Wd.nil{} : Nt.Wd}, h)
    case Nt.Wd.odd{a}:
      K.ff({Nt.Wd.odd{a} == Nt.Wd.nil{} : Nt.Wd}, h)
    case Nt.Wd.lab{a}:
      K.ff({Nt.Wd.lab{a} == Nt.Wd.nil{} : Nt.Wd}, h)
    case Nt.Wd.rfl{}:
      K.ff({Nt.Wd.rfl{} == Nt.Wd.nil{} : Nt.Wd}, h)
    case Nt.Wd.opq{}:
      K.ff({Nt.Wd.opq{} == Nt.Wd.nil{} : Nt.Wd}, h)
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{a}:
      K.ff({Nt.Wd.nat{a} == Nt.Wd.nil{} : Nt.Wd}, h)
    case Nt.Wd.word{a, b}:
      K.ff({Nt.Wd.word{a, b} == Nt.Wd.nil{} : Nt.Wd}, h)
    case Nt.Wd.u32{a}:
      K.ff({Nt.Wd.u32{a} == Nt.Wd.nil{} : Nt.Wd}, h)
    case Nt.Wd.fun{a}:
      K.ff({Nt.Wd.fun{a} == Nt.Wd.nil{} : Nt.Wd}, h)
    case Nt.Wd.exp{a}:
      K.ff({Nt.Wd.exp{a} == Nt.Wd.nil{} : Nt.Wd}, h)
    case Nt.Wd.none{}:
      K.ff({Nt.Wd.none{} == Nt.Wd.nil{} : Nt.Wd}, h)
    case Nt.Wd.hdr{a, b}:
      K.ff({Nt.Wd.hdr{a, b} == Nt.Wd.nil{} : Nt.Wd}, h)
    case Nt.Wd.fwd{a}:
      K.ff({Nt.Wd.fwd{a} == Nt.Wd.nil{} : Nt.Wd}, h)
    case Nt.Wd.adr{a}:
      K.ff({Nt.Wd.adr{a} == Nt.Wd.nil{} : Nt.Wd}, h)
    case Nt.Wd.num{a}:
      K.ff({Nt.Wd.num{a} == Nt.Wd.nil{} : Nt.Wd}, h)
    case Nt.Wd.arr{a, b, c, d}:
      K.ff({Nt.Wd.arr{a, b, c, d} == Nt.Wd.nil{} : Nt.Wd}, h)
    case Nt.Wd.flat{a, b}:
      K.ff({Nt.Wd.flat{a, b} == Nt.Wd.nil{} : Nt.Wd}, h)
    case Nt.Wd.slot{a, b}:
      K.ff({Nt.Wd.slot{a, b} == Nt.Wd.nil{} : Nt.Wd}, h)
    case Nt.Wd.raw{a}:
      K.ff({Nt.Wd.raw{a} == Nt.Wd.nil{} : Nt.Wd}, h)

def Regs.ok(xs: List<&2, Nt.Wd>) -> Bool:
  match xs:
    case Con{w0, Con{w1, Con{w2, Con{w3, Con{w4, Con{w5, Con{w6, Con{w7, Nil{}}}}}}}}}:
      Bool.and(Wd.is_adr(w0), Bool.and(Wd.is_adr(w1), Bool.and(Wd.is_adr(w2),
        Bool.and(Wd.is_adr(w3), Bool.and(Wd.is_adr(w4), Bool.and(Wd.is_adr(w5),
          Bool.and(Wd.is_adr(w6), Wd.is_nil(w7))))))))
    case _:
      False{}

def con.eq(-A: Data, +x1: A, +x2: A, +t1: List<&2, A>, +t2: List<&2, A>,
  ex: {x1 == x2 : A}, et: {t1 == t2 : List<&2, A>}) -> {Con{x1, t1} == Con{x2, t2} : List<&2, A>}:
  Equal.trans(List<&2, A>, Con{x1, t1}, Con{x2, t1}, Con{x2, t2},
    Equal.cong(A, List<&2, A>, x => Con{x, t1}, x1, x2, ex),
    Equal.cong(List<&2, A>, List<&2, A>, t => Con{x2, t}, t1, t2, et))

# Linear bounds for Status.bodies.of (never unfolds Cd.Fun.body on Rt.Runtime.funs.of)
# ------------------------------------------------------------------------------------

def Body.fn(b: Cd.Body) -> Nt.Fn:
  match b:
    case Cd.Body{f, _, _, _}:
      f

def Body.ws(b: Cd.Body) -> List<&2, Cd.Word32>:
  match b:
    case Cd.Body{_, _, _, ws}:
      ws

def Fun.fn(f: Nt.Fun) -> Nt.Fn:
  match f:
    case Nt.Fun{g, _, _}:
      g

def out.body.fn(o: Cd.Out, +f: Nt.Fn, +k: Nat) -> {Body.fn(Cd.Out.body(o, f, k)) == f : Nt.Fn}:
  match o:
    case Cd.Out{_, _, _}:
      {==}

def fun.body.fn(f: Nt.Fun) -> {Body.fn(Cd.Fun.body(f)) == Fun.fn(f) : Nt.Fn}:
  match f:
    case Nt.Fun{+g, +n, +c}:
      out.body.fn(Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}}), g, n)

def funs.bodies.app(fs: List<&2, Nt.Fun>, +r: List<&2, Cd.Body>) ->
  {Ls.Funs.bodies(fs, r) == List.append(&2, Cd.Body, Ls.Funs.bodies(fs, Nil{}), r) : List<&2, Cd.Body>}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      Equal.cong(List<&2, Cd.Body>, List<&2, Cd.Body>, xs => Con{Cd.Fun.body(f), xs},
        Ls.Funs.bodies(rest, r), List.append(&2, Cd.Body, Ls.Funs.bodies(rest, Nil{}), r), funs.bodies.app(rest, r))

def rt.are_of(+y: Rt.Layout) -> {Nt.Fun.are_of(Rt.Runtime.funs.of(y), Nt.Home.rt{}, 0n) == True{} : Bool}:
  {==}

def rt.cnt(+y: Rt.Layout) -> {List.length(&2, Nt.Fun, Rt.Runtime.funs.of(y)) == 127n : Nat}:
  {==}

def Status.start(none: Bool) -> Nt.Fun:
  Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{Ss.Status.word(none)}}}

# 1. Local-frame top bound (<= 328 <= 65536)

def bodies.top.mono(bs: List<&2, Cd.Body>, +m1: Nat, +m2: Nat, hm: {Nat.is_le(m1, m2) == True{} : Bool}) ->
  {Nat.is_le(Lk.Bodies.top(bs, m1), Lk.Bodies.top(bs, m2)) == True{} : Bool}:
  match bs:
    case Nil{}:
      hm
    case Con{Cd.Body{_, +t, _, _}, +rest}:
      bodies.top.mono(rest, Nat.max(t, m1), Nat.max(t, m2), As.max.two(t, m1, t, m2, K.le.refl(t), hm))

def bodies.top.bound(bs: List<&2, Cd.Body>, +m: Nat, +k: Nat,
  +hb: {Nat.is_le(Lk.Bodies.top(bs, 0n), k) == True{} : Bool},
  +hm: {Nat.is_le(m, k) == True{} : Bool}) ->
  {Nat.is_le(Lk.Bodies.top(bs, m), k) == True{} : Bool}:
  match bs hb:
    case Nil{} _:
      hm
    case Con{Cd.Body{_, +t, _, _}, +rest} +hb0:
      +ht : {Nat.is_le(t, k) == True{} : Bool} =
        K.le.trans(t, Nat.max(t, 0n), k, As.max.l(t, 0n),
          K.le.trans(Nat.max(t, 0n), Lk.Bodies.top(rest, Nat.max(t, 0n)), k, Po.bodies.top.ge(rest, Nat.max(t, 0n)), hb0))
      +hr : {Nat.is_le(Lk.Bodies.top(rest, 0n), k) == True{} : Bool} =
        K.le.trans(Lk.Bodies.top(rest, 0n), Lk.Bodies.top(rest, Nat.max(t, 0n)), k,
          bodies.top.mono(rest, 0n, Nat.max(t, 0n), K.le.of_zero(Nat.max(t, 0n))), hb0)
      bodies.top.bound(rest, Nat.max(t, m), k, hr, As.max.le(t, m, k, ht, hm))

def bodies.top.app(xs: List<&2, Cd.Body>, +ys: List<&2, Cd.Body>, +m: Nat) ->
  {Lk.Bodies.top(List.append(&2, Cd.Body, xs, ys), m) == Lk.Bodies.top(ys, Lk.Bodies.top(xs, m)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{Cd.Body{_, +t, _, _}, +rest}:
      bodies.top.app(rest, ys, Nat.max(t, m))

def start.top.le(none: Bool) -> {Nat.is_le(Lk.Bodies.top([Cd.Fun.body(Status.start(none))], 0n), 328n) == True{} : Bool}:
  match none:
    case True{}:
      {==}
    case False{}:
      {==}

def status.top.le(+rs: List<&2, Nt.Fun>, +none: Bool,
  hr_top: {Nat.is_le(Lk.Bodies.top(Ls.Funs.bodies(rs, Nil{}), 0n), 328n) == True{} : Bool}) ->
  {Nat.is_le(Lk.Bodies.top(Ls.Funs.bodies(rs, [Cd.Fun.body(Status.start(none))]), 8n), U32.to_nat(Bool.pick(U32, U32.is_lt(Sb.Locals.few(), 16777216), Sb.Locals.few(), 16777215))) == True{} : Bool}:
  +bs_rt = Ls.Funs.bodies(rs, Nil{})
  +bs_st : List<&2, Cd.Body> = [Cd.Fun.body(Status.start(none))]
  +etop : {Lk.Bodies.top(Ls.Funs.bodies(rs, bs_st), 8n) == Lk.Bodies.top(bs_st, Lk.Bodies.top(bs_rt, 8n)) : Nat} =
    Equal.trans(Nat,
      Lk.Bodies.top(Ls.Funs.bodies(rs, bs_st), 8n),
      Lk.Bodies.top(List.append(&2, Cd.Body, bs_rt, bs_st), 8n),
      Lk.Bodies.top(bs_st, Lk.Bodies.top(bs_rt, 8n)),
      Equal.cong(List<&2, Cd.Body>, Nat, cs => Lk.Bodies.top(cs, 8n), Ls.Funs.bodies(rs, bs_st), List.append(&2, Cd.Body, bs_rt, bs_st), funs.bodies.app(rs, bs_st)),
      bodies.top.app(bs_rt, bs_st, 8n))
  +hle328 : {Nat.is_le(Lk.Bodies.top(Ls.Funs.bodies(rs, bs_st), 8n), 328n) == True{} : Bool} =
    (%Equal.sym(Nat, Lk.Bodies.top(Ls.Funs.bodies(rs, bs_st), 8n), Lk.Bodies.top(bs_st, Lk.Bodies.top(bs_rt, 8n)), etop) : {Nat.is_le(_, 328n) == True{} : Bool};
     bodies.top.bound(bs_st, Lk.Bodies.top(bs_rt, 8n), 328n, start.top.le(none), bodies.top.bound(bs_rt, 8n, 328n, hr_top, {==})))
  K.le.trans(Lk.Bodies.top(Ls.Funs.bodies(rs, bs_st), 8n), 328n, U32.to_nat(Sb.Locals.few()),
    hle328, nat.le.u32(328n, Sb.Locals.few(), {==}, {==}))

# 2. Code-length bound (<= 51025 <= 65536 <= Code.limit)

def bodies.len.rln(bs: List<&2, Cd.Body>) -> {Bodies.len(bs) == Rln.Bodies.len(bs) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{Cd.Body{_, _, _, +ws}, +rest}:
      Equal.cong(Nat, Nat, n => Nat.add(List.length(&2, Cd.Word32, ws), n), Bodies.len(rest), Rln.Bodies.len(rest), bodies.len.rln(rest))

def bodies.len.con(b: Cd.Body, +rest: List<&2, Cd.Body>) -> {Bodies.len(Con{b, rest}) == Nat.add(Rln.Body.len(b), Bodies.len(rest)) : Nat}:
  match b:
    case Cd.Body{_, _, _, _}:
      {==}

def bodies.len.app(xs: List<&2, Cd.Body>, +ys: List<&2, Cd.Body>) ->
  {Bodies.len(List.append(&2, Cd.Body, xs, ys)) == Nat.add(Bodies.len(xs), Bodies.len(ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{Cd.Body{_, _, _, +ws}, +rest}:
      Equal.trans(Nat,
        Nat.add(List.length(&2, Cd.Word32, ws), Bodies.len(List.append(&2, Cd.Body, rest, ys))),
        Nat.add(List.length(&2, Cd.Word32, ws), Nat.add(Bodies.len(rest), Bodies.len(ys))),
        Nat.add(Nat.add(List.length(&2, Cd.Word32, ws), Bodies.len(rest)), Bodies.len(ys)),
        Equal.cong(Nat, Nat, n => Nat.add(List.length(&2, Cd.Word32, ws), n),
          Bodies.len(List.append(&2, Cd.Body, rest, ys)), Nat.add(Bodies.len(rest), Bodies.len(ys)), bodies.len.app(rest, ys)),
        Equal.sym(Nat, Nat.add(Nat.add(List.length(&2, Cd.Word32, ws), Bodies.len(rest)), Bodies.len(ys)),
          Nat.add(List.length(&2, Cd.Word32, ws), Nat.add(Bodies.len(rest), Bodies.len(ys))),
          K.add.assoc(List.length(&2, Cd.Word32, ws), Bodies.len(rest), Bodies.len(ys))))

def pages.ask.w(+b: U32, +n: U32, +k: U32, r: Cd.Out) ->
  {Rln.Out.w(Lk.Pages.ask(b, n, k, r)) == Nat.add(14n, Rln.Out.w(r)) : Nat}:
  match r:
    case Cd.Out{_, _, _}:
      {==}

def reg2.w(+i1: U32, +v: U32, +i2: U32, r: Cd.Out) ->
  {Rln.Out.w(Cd.Reg.put(i1, Cd.Const(v, 0), Cd.Reg.put(i2, Lk.Reg.answer(), r))) == Nat.add(10n, Rln.Out.w(r)) : Nat}:
  match r:
    case Cd.Out{_, _, _}:
      {==}

def boot.tail.w(+r0: Nat, +r1: Nat, +r2: Nat, +r3: Nat, +r4: Nat, +r5: Nat, +r6: Nat) ->
  {Rln.Out.w(Lk.Regs.fill(Regs8(r0, r1, r2, r3, r4, r5, r6), 8, Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End())))) == 56n : Nat}:
  {==}

def w.add.eq(+a: Nat, +x: Nat, +y: Nat, e: {x == y : Nat}) -> {Nat.add(a, x) == Nat.add(a, y) : Nat}:
  Equal.cong(Nat, Nat, k => Nat.add(a, k), x, y, e)

def pages.ask.w.of(+b: U32, +n: U32, +k: U32, +r: Cd.Out, +w: Nat, hr: {Rln.Out.w(r) == w : Nat}) ->
  {Rln.Out.w(Lk.Pages.ask(b, n, k, r)) == Nat.add(14n, w) : Nat}:
  Equal.trans(Nat, Rln.Out.w(Lk.Pages.ask(b, n, k, r)), Nat.add(14n, Rln.Out.w(r)), Nat.add(14n, w),
    pages.ask.w(b, n, k, r), w.add.eq(14n, Rln.Out.w(r), w, hr))

def reg2.w.of(+i1: U32, +v: U32, +i2: U32, +r: Cd.Out, +w: Nat, hr: {Rln.Out.w(r) == w : Nat}) ->
  {Rln.Out.w(Cd.Reg.put(i1, Cd.Const(v, 0), Cd.Reg.put(i2, Lk.Reg.answer(), r))) == Nat.add(10n, w) : Nat}:
  Equal.trans(Nat, Rln.Out.w(Cd.Reg.put(i1, Cd.Const(v, 0), Cd.Reg.put(i2, Lk.Reg.answer(), r))), Nat.add(10n, Rln.Out.w(r)), Nat.add(10n, w),
    reg2.w(i1, v, i2, r), w.add.eq(10n, Rln.Out.w(r), w, hr))

def boot.len.pick(b: Bool, +m: U32, +n: U32, +o2: Cd.Out, ho2: {Rln.Out.w(o2) == 104n : Nat}) ->
  {Nat.is_le(Rln.Body.len(Cd.Out.body(Bool.pick(Cd.Out, b, Lk.Pages.ask(0, m, n, o2), o2), Lk.Fn.boot(), 0n)), 500n) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(Nat, Rln.Body.len(Cd.Out.body(Lk.Pages.ask(0, m, n, o2), Lk.Fn.boot(), 0n)), 1n+Rln.Out.w(Lk.Pages.ask(0, m, n, o2)),
        Rln.out.body.len(Lk.Pages.ask(0, m, n, o2), Lk.Fn.boot(), 0n)) : {Nat.is_le(_, 500n) == True{} : Bool}
      %Equal.sym(Nat, Rln.Out.w(Lk.Pages.ask(0, m, n, o2)), 118n, pages.ask.w.of(0, m, n, o2, 104n, ho2)) : {Nat.is_le(1n+_, 500n) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Nat, Rln.Body.len(Cd.Out.body(o2, Lk.Fn.boot(), 0n)), 1n+Rln.Out.w(o2),
        Rln.out.body.len(o2, Lk.Fn.boot(), 0n)) : {Nat.is_le(_, 500n) == True{} : Bool}
      %Equal.sym(Nat, Rln.Out.w(o2), 104n, ho2) : {Nat.is_le(1n+_, 500n) == True{} : Bool}
      {==}

def boot.len.if(b: Bool, +r0: Nat, +r1: Nat, +r2: Nat, +r3: Nat, +r4: Nat, +r5: Nat, +r6: Nat, +m: U32, +n: U32) ->
  {Nat.is_le(Rln.Body.len(Cd.Out.body(Bool.pick(Cd.Out, b,
    Lk.Pages.ask(0, m, n,
      Lk.Pages.ask(1, U32.from_nat(Rt.Start.pages()), U32.from_nat(Rt.Start.pages()),
        Cd.Reg.put(16, Cd.Const(U32.from_nat(Rt.Start.pages()), 0), Cd.Reg.put(17, Lk.Reg.answer(),
          Lk.Pages.ask(2, 1, 1, Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(),
            Lk.Regs.fill(Regs8(r0, r1, r2, r3, r4, r5, r6), 8, Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End())))))))))),
    Lk.Pages.ask(1, U32.from_nat(Rt.Start.pages()), U32.from_nat(Rt.Start.pages()),
      Cd.Reg.put(16, Cd.Const(U32.from_nat(Rt.Start.pages()), 0), Cd.Reg.put(17, Lk.Reg.answer(),
        Lk.Pages.ask(2, 1, 1, Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(),
          Lk.Regs.fill(Regs8(r0, r1, r2, r3, r4, r5, r6), 8, Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End())))))))))),
    Lk.Fn.boot(), 0n)), 500n) == True{} : Bool}:
  +p = U32.from_nat(Rt.Start.pages())
  +o0 = Lk.Regs.fill(Regs8(r0, r1, r2, r3, r4, r5, r6), 8, Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End())))
  +o1 = Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(), o0))
  +o2 = Lk.Pages.ask(2, 1, 1, o1)
  +o3 = Cd.Reg.put(16, Cd.Const(p, 0), Cd.Reg.put(17, Lk.Reg.answer(), o2))
  +o4 = Lk.Pages.ask(1, p, p, o3)
  +h1 = reg2.w.of(18, 1, 19, o0, 56n, boot.tail.w(r0, r1, r2, r3, r4, r5, r6))
  +h2 = pages.ask.w.of(2, 1, 1, o1, 66n, h1)
  +h3 = reg2.w.of(16, p, 17, o2, 80n, h2)
  +h4 = pages.ask.w.of(1, p, p, o3, 90n, h3)
  boot.len.pick(b, m, n, o4, h4)

def boot.len.le(+r0: Nat, +r1: Nat, +r2: Nat, +r3: Nat, +r4: Nat, +r5: Nat, +r6: Nat, +n: U32) ->
  {Nat.is_le(Rln.Body.len(Cd.Out.body(Lk.Boot.out.of(Regs8(r0, r1, r2, r3, r4, r5, r6), n), Lk.Fn.boot(), 0n)), 500n) == True{} : Bool}:
  boot.len.if(U32.is_lt(1, n), r0, r1, r2, r3, r4, r5, r6, U32.sub(n, 1), n)

def test.w(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +k: U32, r: Cd.Out) ->
  {Rln.Out.w(Cd.Test(o, x, y, k, r)) == Nat.add(Nat.add(4n, Nat.add(Rln.Ref.w(x), Rln.Ref.w(y))), Rln.Out.w(r)) : Nat}:
  match r:
    case Cd.Out{_, _, _}:
      {==}

def test.w.of(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +k: U32, +r: Cd.Out, +w: Nat, hr: {Rln.Out.w(r) == w : Nat}) ->
  {Rln.Out.w(Cd.Test(o, x, y, k, r)) == Nat.add(Nat.add(4n, Nat.add(Rln.Ref.w(x), Rln.Ref.w(y))), w) : Nat}:
  Equal.trans(Nat, Rln.Out.w(Cd.Test(o, x, y, k, r)), Nat.add(Nat.add(4n, Nat.add(Rln.Ref.w(x), Rln.Ref.w(y))), Rln.Out.w(r)),
    Nat.add(Nat.add(4n, Nat.add(Rln.Ref.w(x), Rln.Ref.w(y))), w),
    test.w(o, x, y, k, r), w.add.eq(Nat.add(4n, Nat.add(Rln.Ref.w(x), Rln.Ref.w(y))), Rln.Out.w(r), w, hr))

def unless.w(+i: Nat, +n: Nat, +k: U32, r: Cd.Out) ->
  {Rln.Out.w(Lk.Unless(i, n, k, r)) == Nat.add(6n, Rln.Out.w(r)) : Nat}:
  match r:
    case Cd.Out{_, _, _}:
      {==}

def unless.w.of(+i: Nat, +n: Nat, +k: U32, +r: Cd.Out, +w: Nat, hr: {Rln.Out.w(r) == w : Nat}) ->
  {Rln.Out.w(Lk.Unless(i, n, k, r)) == Nat.add(6n, w) : Nat}:
  Equal.trans(Nat, Rln.Out.w(Lk.Unless(i, n, k, r)), Nat.add(6n, Rln.Out.w(r)), Nat.add(6n, w),
    unless.w(i, n, k, r), w.add.eq(6n, Rln.Out.w(r), w, hr))

def turn.runs.w(r: Cd.Out) ->
  {Rln.Out.w(Cd.Call.put([Nt.Exp.loc{1n}, Nt.Exp.loc{0n}], Lk.Runtime.ref(Rt.Rt.run()), 2n, 0n, 5n,
    Cd.Give(Ma.Op.load{}, Cd.Zero(), Cd.Zero(), 3n, Cd.Give(Ma.Op.load{}, Cd.Const(4, 0), Cd.Zero(), 4n, r)))) == Nat.add(26n, Rln.Out.w(r)) : Nat}:
  match r:
    case Cd.Out{_, _, _}:
      {==}

def turn.puts.body.w(r: Cd.Out) ->
  {Rln.Out.w(Cd.Give(Ma.Op.at{}, Cd.Local(0n), Cd.Const(7, 0), 4n, Cd.Host.put(1, Cd.Local(1n), Cd.Local(4n), r))) == Nat.add(10n, Rln.Out.w(r)) : Nat}:
  match r:
    case Cd.Out{_, _, _}:
      {==}

def turn.top.w(r: Cd.Out) ->
  {Rln.Out.w(Cd.Host.put(1, Cd.Zero(), Cd.Zero(), Cd.Give(Ma.Op.move{}, Lk.Reg.answer(), Cd.Ref.any{}, 0n,
    Cd.Call.put([Nt.Exp.loc{0n}], Lk.Runtime.ref(Rt.Rt.alloc()), 1n, 0n, 5n, r)))) == Nat.add(18n, Rln.Out.w(r)) : Nat}:
  match r:
    case Cd.Out{_, _, _}:
      {==}

def turn.w() -> {Rln.Out.w(Lk.Turn.out()) == 104n : Nat}:
  +none = Lk.Stop(6, Lk.Stop(5, Lk.End()))
  +halt = Cd.Host.put(2, Cd.Local(3n), Cd.Local(4n), none)
  +more = Cd.Host.put(3, Cd.Local(3n), Cd.Local(4n), Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, halt))
  +s0 = Cd.Test(Ma.Op.eq{}, Cd.Local(2n), Cd.Num(3n), Cd.Out.count(none), more)
  +s1 = Lk.Unless(2n, 1n, 1, s0)
  +said = Lk.Unless(2n, 0n, Cd.Out.count(halt), s1)
  +read = Cd.Give(Ma.Op.load{}, Cd.Zero(), Cd.Zero(), 3n, Cd.Give(Ma.Op.load{}, Cd.Const(4, 0), Cd.Zero(), 4n, said))
  +runs = Cd.Call.put([Nt.Exp.loc{1n}, Nt.Exp.loc{0n}], Lk.Runtime.ref(Rt.Rt.run()), 2n, 0n, 5n, read)
  +pb = Cd.Give(Ma.Op.at{}, Cd.Local(0n), Cd.Const(7, 0), 4n, Cd.Host.put(1, Cd.Local(1n), Cd.Local(4n), runs))
  +puts = Lk.Unless(0n, 0n, Cd.Out.count(runs), pb)
  +rt = Cd.Test(Ma.Op.no{Ma.Op.eq{}}, Cd.Local(1n), Cd.None64(), 1, puts)
  +hmore : {Rln.Out.w(more) == 20n : Nat} = {==}
  +hs0 : {Rln.Out.w(s0) == 26n : Nat} = test.w.of(Ma.Op.eq{}, Cd.Local(2n), Cd.Num(3n), Cd.Out.count(none), more, 20n, hmore)
  +hs1 : {Rln.Out.w(s1) == 32n : Nat} = unless.w.of(2n, 1n, 1, s0, 26n, hs0)
  +hsaid : {Rln.Out.w(said) == 38n : Nat} = unless.w.of(2n, 0n, Cd.Out.count(halt), s1, 32n, hs1)
  +hruns : {Rln.Out.w(runs) == 64n : Nat} =
    Equal.trans(Nat, Rln.Out.w(runs), Nat.add(26n, Rln.Out.w(said)), 64n,
      turn.runs.w(said), w.add.eq(26n, Rln.Out.w(said), 38n, hsaid))
  +hpb : {Rln.Out.w(pb) == 74n : Nat} =
    Equal.trans(Nat, Rln.Out.w(pb), Nat.add(10n, Rln.Out.w(runs)), 74n,
      turn.puts.body.w(runs), w.add.eq(10n, Rln.Out.w(runs), 64n, hruns))
  +hputs : {Rln.Out.w(puts) == 80n : Nat} = unless.w.of(0n, 0n, Cd.Out.count(runs), pb, 74n, hpb)
  +hrt : {Rln.Out.w(rt) == 86n : Nat} = test.w.of(Ma.Op.no{Ma.Op.eq{}}, Cd.Local(1n), Cd.None64(), 1, puts, 80n, hputs)
  Equal.trans(Nat, Rln.Out.w(Lk.Turn.out()), Nat.add(18n, Rln.Out.w(rt)), 104n,
    turn.top.w(rt), w.add.eq(18n, Rln.Out.w(rt), 86n, hrt))

def turn.len.le() -> {Nat.is_le(Rln.Body.len(Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n)), 500n) == True{} : Bool}:
  %Equal.sym(Nat, Rln.Body.len(Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n)), 1n+Rln.Out.w(Lk.Turn.out()),
    Rln.out.body.len(Lk.Turn.out(), Lk.Fn.turn(), 0n)) : {Nat.is_le(_, 500n) == True{} : Bool}
  %Equal.sym(Nat, Rln.Out.w(Lk.Turn.out()), 104n, turn.w()) : {Nat.is_le(1n+_, 500n) == True{} : Bool}
  {==}

def start.len.le(none: Bool) -> {Nat.is_le(Bodies.len([Cd.Fun.body(Status.start(none))]), 20n) == True{} : Bool}:
  match none:
    case True{}:
      {==}
    case False{}:
      {==}

def len.cap.le() -> {Nat.is_le(Nat.add(Nat.add(500n, Nat.add(500n, Nat.add(50000n, 20n))), 5n), U32.to_nat(Lk.Code.limit())) == True{} : Bool}:
  K.le.trans(Nat.add(Nat.add(500n, Nat.add(500n, Nat.add(50000n, 20n))), 5n), U32.to_nat(65536), U32.to_nat(Lk.Code.limit()),
    (%Equal.sym(Nat, U32.to_nat(65536), 65536n, K.most.number()) : {Nat.is_le(Nat.add(Nat.add(500n, Nat.add(500n, Nat.add(50000n, 20n))), 5n), _) == True{} : Bool}; {==}),
    Q.le.nat(65536, Lk.Code.limit(), {==}))

def status.len.le(+b_boot: Cd.Body, +b_turn: Cd.Body, +rs: List<&2, Nt.Fun>, +none: Bool,
  hboot: {Nat.is_le(Rln.Body.len(b_boot), 500n) == True{} : Bool},
  hturn: {Nat.is_le(Rln.Body.len(b_turn), 500n) == True{} : Bool},
  hr_len: {Nat.is_le(Rln.Bodies.len(Ls.Funs.bodies(rs, Nil{})), 50000n) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Bodies.len(Con{b_boot, Con{b_turn, Ls.Funs.bodies(rs, [Cd.Fun.body(Status.start(none))])}}), 5n), U32.to_nat(Lk.Code.limit())) == True{} : Bool}:
  +bs_rt = Ls.Funs.bodies(rs, Nil{})
  +bs_st : List<&2, Cd.Body> = [Cd.Fun.body(Status.start(none))]
  +bs = Ls.Funs.bodies(rs, bs_st)
  +hrt : {Nat.is_le(Bodies.len(bs_rt), 50000n) == True{} : Bool} =
    (%Equal.sym(Nat, Bodies.len(bs_rt), Rln.Bodies.len(bs_rt), bodies.len.rln(bs_rt)) : {Nat.is_le(_, 50000n) == True{} : Bool}; hr_len)
  +ebs : {Bodies.len(bs) == Nat.add(Bodies.len(bs_rt), Bodies.len(bs_st)) : Nat} =
    Equal.trans(Nat, Bodies.len(bs), Bodies.len(List.append(&2, Cd.Body, bs_rt, bs_st)), Nat.add(Bodies.len(bs_rt), Bodies.len(bs_st)),
      Equal.cong(List<&2, Cd.Body>, Nat, cs => Bodies.len(cs), bs, List.append(&2, Cd.Body, bs_rt, bs_st), funs.bodies.app(rs, bs_st)),
      bodies.len.app(bs_rt, bs_st))
  +hbs : {Nat.is_le(Bodies.len(bs), Nat.add(50000n, 20n)) == True{} : Bool} =
    (%Equal.sym(Nat, Bodies.len(bs), Nat.add(Bodies.len(bs_rt), Bodies.len(bs_st)), ebs) : {Nat.is_le(_, Nat.add(50000n, 20n)) == True{} : Bool};
     As.le.sum(Bodies.len(bs_rt), 50000n, Bodies.len(bs_st), 20n, hrt, start.len.le(none)))
  +eall : {Bodies.len(Con{b_boot, Con{b_turn, bs}}) == Nat.add(Rln.Body.len(b_boot), Nat.add(Rln.Body.len(b_turn), Bodies.len(bs))) : Nat} =
    Equal.trans(Nat, Bodies.len(Con{b_boot, Con{b_turn, bs}}), Nat.add(Rln.Body.len(b_boot), Bodies.len(Con{b_turn, bs})),
      Nat.add(Rln.Body.len(b_boot), Nat.add(Rln.Body.len(b_turn), Bodies.len(bs))),
      bodies.len.con(b_boot, Con{b_turn, bs}),
      Equal.cong(Nat, Nat, n => Nat.add(Rln.Body.len(b_boot), n), Bodies.len(Con{b_turn, bs}), Nat.add(Rln.Body.len(b_turn), Bodies.len(bs)), bodies.len.con(b_turn, bs)))
  +hle : {Nat.is_le(Nat.add(Bodies.len(Con{b_boot, Con{b_turn, bs}}), 5n), Nat.add(Nat.add(500n, Nat.add(500n, Nat.add(50000n, 20n))), 5n)) == True{} : Bool} =
    (%Equal.sym(Nat, Bodies.len(Con{b_boot, Con{b_turn, bs}}), Nat.add(Rln.Body.len(b_boot), Nat.add(Rln.Body.len(b_turn), Bodies.len(bs))), eall) :
      {Nat.is_le(Nat.add(_, 5n), Nat.add(Nat.add(500n, Nat.add(500n, Nat.add(50000n, 20n))), 5n)) == True{} : Bool};
     As.le.sum(Nat.add(Rln.Body.len(b_boot), Nat.add(Rln.Body.len(b_turn), Bodies.len(bs))), Nat.add(500n, Nat.add(500n, Nat.add(50000n, 20n))), 5n, 5n,
       As.le.sum(Rln.Body.len(b_boot), 500n, Nat.add(Rln.Body.len(b_turn), Bodies.len(bs)), Nat.add(500n, Nat.add(50000n, 20n)),
         hboot, As.le.sum(Rln.Body.len(b_turn), 500n, Bodies.len(bs), Nat.add(50000n, 20n), hturn, hbs)), {==}))
  K.le.trans(Nat.add(Bodies.len(Con{b_boot, Con{b_turn, bs}}), 5n), Nat.add(Nat.add(500n, Nat.add(500n, Nat.add(50000n, 20n))), 5n), U32.to_nat(Lk.Code.limit()),
    hle, len.cap.le())

# 3. Label-count bound (<= 66 + 2000 = 2066 < 2^24)

def Labels.len(ls: Lk.Labels) -> Nat:
  match ls:
    case Lk.Labels{_, n}:
      U32.to_nat(n)

def labels.add.one(old: Maybe<&2, U32>, +k: List<&2, Word(8n)>, +t: Nm.Trie<U32>, +n: U32, +lim: U32,
  hlt: {Nat.is_lt(U32.to_nat(n), U32.to_nat(lim)) == True{} : Bool}) ->
  {Nat.is_le(Labels.len(Lk.Labels.add(old, k, t, n)), 1n+U32.to_nat(n)) == True{} : Bool}:
  match old:
    case Some{_}:
      K.le.succ(U32.to_nat(n), U32.to_nat(n), K.le.refl(U32.to_nat(n)))
    case None{}:
      %Equal.sym(Nat, U32.to_nat(U32.inc(n)), 1n+U32.to_nat(n), Ta.inc.to(n, lim, Nu.nat.lt.u32(n, lim, hlt))) :
        {Nat.is_le(_, 1n+U32.to_nat(n)) == True{} : Bool}
      K.le.refl(1n+U32.to_nat(n))

def labels.with.one(ls: Lk.Labels, +k: List<&2, Word(8n)>, +lim: U32,
  hlt: {Nat.is_lt(Labels.len(ls), U32.to_nat(lim)) == True{} : Bool}) ->
  {Nat.is_le(Labels.len(Lk.Labels.with(ls, k)), 1n+Labels.len(ls)) == True{} : Bool}:
  match ls hlt:
    case Lk.Labels{+t, +n} h:
      labels.add.one(Nm.Trie.get(U32, k, t), k, t, n, lim, h)

def labels.words.count(ws: List<&2, Cd.Word32>, +ls: Lk.Labels, +bound: Nat, +lim: U32,
  +hlim: {Nat.is_lt(bound, U32.to_nat(lim)) == True{} : Bool},
  +hle: {Nat.is_le(Nat.add(Labels.len(ls), Rl.Ws.labs(ws)), bound) == True{} : Bool}) ->
  {Nat.is_le(Labels.len(Lk.Labels.words(ws, ls)), bound) == True{} : Bool}:
  match ws hle:
    case Nil{} h:
      %K.add.zero(Labels.len(ls)) : {Nat.is_le(_, bound) == True{} : Bool}
      h
    case Con{Cd.Word32.label{+k}, +rest} +h:
      +h1 : {Nat.is_le(1n+Labels.len(ls), bound) == True{} : Bool} =
        K.le.trans(1n+Labels.len(ls), Nat.add(Labels.len(ls), 1n+Rl.Ws.labs(rest)), bound,
          (%Equal.sym(Nat, Nat.add(Labels.len(ls), 1n+Rl.Ws.labs(rest)), 1n+Nat.add(Labels.len(ls), Rl.Ws.labs(rest)), K.add.succ(Labels.len(ls), Rl.Ws.labs(rest))) :
            {Nat.is_le(1n+Labels.len(ls), _) == True{} : Bool};
           K.le.add(Labels.len(ls), Rl.Ws.labs(rest))), h)
      +hlt : {Nat.is_lt(Labels.len(ls), U32.to_nat(lim)) == True{} : Bool} =
        K.le.lt(Labels.len(ls), U32.to_nat(lim), K.le.trans(1n+Labels.len(ls), bound, U32.to_nat(lim), h1, K.lt.weak(bound, U32.to_nat(lim), hlim)))
      +hw = labels.with.one(ls, k, lim, hlt)
      +hnext : {Nat.is_le(Nat.add(Labels.len(Lk.Labels.with(ls, k)), Rl.Ws.labs(rest)), bound) == True{} : Bool} =
        K.le.trans(Nat.add(Labels.len(Lk.Labels.with(ls, k)), Rl.Ws.labs(rest)), Nat.add(1n+Labels.len(ls), Rl.Ws.labs(rest)), bound,
          As.le.sum(Labels.len(Lk.Labels.with(ls, k)), 1n+Labels.len(ls), Rl.Ws.labs(rest), Rl.Ws.labs(rest), hw, K.le.refl(Rl.Ws.labs(rest))),
          (%K.add.succ(Labels.len(ls), Rl.Ws.labs(rest)) : {Nat.is_le(_, bound) == True{} : Bool}; h))
      labels.words.count(rest, Lk.Labels.with(ls, k), bound, lim, hlim, hnext)
    case Con{Cd.Word32.high{+k, _}, +rest} +h:
      +h1 : {Nat.is_le(1n+Labels.len(ls), bound) == True{} : Bool} =
        K.le.trans(1n+Labels.len(ls), Nat.add(Labels.len(ls), 1n+Rl.Ws.labs(rest)), bound,
          (%Equal.sym(Nat, Nat.add(Labels.len(ls), 1n+Rl.Ws.labs(rest)), 1n+Nat.add(Labels.len(ls), Rl.Ws.labs(rest)), K.add.succ(Labels.len(ls), Rl.Ws.labs(rest))) :
            {Nat.is_le(1n+Labels.len(ls), _) == True{} : Bool};
           K.le.add(Labels.len(ls), Rl.Ws.labs(rest))), h)
      +hlt : {Nat.is_lt(Labels.len(ls), U32.to_nat(lim)) == True{} : Bool} =
        K.le.lt(Labels.len(ls), U32.to_nat(lim), K.le.trans(1n+Labels.len(ls), bound, U32.to_nat(lim), h1, K.lt.weak(bound, U32.to_nat(lim), hlim)))
      +hw = labels.with.one(ls, k, lim, hlt)
      +hnext : {Nat.is_le(Nat.add(Labels.len(Lk.Labels.with(ls, k)), Rl.Ws.labs(rest)), bound) == True{} : Bool} =
        K.le.trans(Nat.add(Labels.len(Lk.Labels.with(ls, k)), Rl.Ws.labs(rest)), Nat.add(1n+Labels.len(ls), Rl.Ws.labs(rest)), bound,
          As.le.sum(Labels.len(Lk.Labels.with(ls, k)), 1n+Labels.len(ls), Rl.Ws.labs(rest), Rl.Ws.labs(rest), hw, K.le.refl(Rl.Ws.labs(rest))),
          (%K.add.succ(Labels.len(ls), Rl.Ws.labs(rest)) : {Nat.is_le(_, bound) == True{} : Bool}; h))
      labels.words.count(rest, Lk.Labels.with(ls, k), bound, lim, hlim, hnext)
    case Con{Cd.Word32.k{_}, +rest} h:
      labels.words.count(rest, ls, bound, lim, hlim, h)
    case Con{Cd.Word32.fn{_}, +rest} h:
      labels.words.count(rest, ls, bound, lim, hlim, h)

def labels.of.count(bs: List<&2, Cd.Body>, +ls: Lk.Labels, +bound: Nat, +lim: U32,
  +hlim: {Nat.is_lt(bound, U32.to_nat(lim)) == True{} : Bool},
  +hle: {Nat.is_le(Nat.add(Labels.len(ls), Rl.Bodies.labs(bs)), bound) == True{} : Bool}) ->
  {Nat.is_le(Labels.len(Lk.Labels.of(bs, ls)), bound) == True{} : Bool}:
  match bs hle:
    case Nil{} h:
      %K.add.zero(Labels.len(ls)) : {Nat.is_le(_, bound) == True{} : Bool}
      h
    case Con{Cd.Body{_, _, _, +ws}, +rest} +h:
      +b1 = Nat.add(Labels.len(ls), Rl.Ws.labs(ws))
      +hb1 : {Nat.is_le(b1, bound) == True{} : Bool} =
        K.le.trans(b1, Nat.add(b1, Rl.Bodies.labs(rest)), bound, K.le.add(b1, Rl.Bodies.labs(rest)),
          (%Equal.sym(Nat, Nat.add(b1, Rl.Bodies.labs(rest)), Nat.add(Labels.len(ls), Nat.add(Rl.Ws.labs(ws), Rl.Bodies.labs(rest))), K.add.assoc(Labels.len(ls), Rl.Ws.labs(ws), Rl.Bodies.labs(rest))) :
            {Nat.is_le(_, bound) == True{} : Bool}; h))
      +hlim1 : {Nat.is_lt(b1, U32.to_nat(lim)) == True{} : Bool} =
        K.le.lt(b1, U32.to_nat(lim), K.le.trans(1n+b1, 1n+bound, U32.to_nat(lim), hb1, K.lt.le(bound, U32.to_nat(lim), hlim)))
      +hw = labels.words.count(ws, ls, b1, lim, hlim1, K.le.refl(b1))
      +hnext : {Nat.is_le(Nat.add(Labels.len(Lk.Labels.words(ws, ls)), Rl.Bodies.labs(rest)), bound) == True{} : Bool} =
        K.le.trans(Nat.add(Labels.len(Lk.Labels.words(ws, ls)), Rl.Bodies.labs(rest)), Nat.add(b1, Rl.Bodies.labs(rest)), bound,
          As.le.sum(Labels.len(Lk.Labels.words(ws, ls)), b1, Rl.Bodies.labs(rest), Rl.Bodies.labs(rest), hw, K.le.refl(Rl.Bodies.labs(rest))),
          (%Equal.sym(Nat, Nat.add(b1, Rl.Bodies.labs(rest)), Nat.add(Labels.len(ls), Nat.add(Rl.Ws.labs(ws), Rl.Bodies.labs(rest))), K.add.assoc(Labels.len(ls), Rl.Ws.labs(ws), Rl.Bodies.labs(rest))) :
            {Nat.is_le(_, bound) == True{} : Bool}; h))
      labels.of.count(rest, Lk.Labels.words(ws, ls), bound, lim, hlim, hnext)

def bodies.labs.app(xs: List<&2, Cd.Body>, +ys: List<&2, Cd.Body>) ->
  {Rl.Bodies.labs(List.append(&2, Cd.Body, xs, ys)) == Nat.add(Rl.Bodies.labs(xs), Rl.Bodies.labs(ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{Cd.Body{_, _, _, +ws}, +rest}:
      Equal.trans(Nat,
        Nat.add(Rl.Ws.labs(ws), Rl.Bodies.labs(List.append(&2, Cd.Body, rest, ys))),
        Nat.add(Rl.Ws.labs(ws), Nat.add(Rl.Bodies.labs(rest), Rl.Bodies.labs(ys))),
        Nat.add(Nat.add(Rl.Ws.labs(ws), Rl.Bodies.labs(rest)), Rl.Bodies.labs(ys)),
        Equal.cong(Nat, Nat, n => Nat.add(Rl.Ws.labs(ws), n),
          Rl.Bodies.labs(List.append(&2, Cd.Body, rest, ys)), Nat.add(Rl.Bodies.labs(rest), Rl.Bodies.labs(ys)), bodies.labs.app(rest, ys)),
        Equal.sym(Nat, Nat.add(Nat.add(Rl.Ws.labs(ws), Rl.Bodies.labs(rest)), Rl.Bodies.labs(ys)),
          Nat.add(Rl.Ws.labs(ws), Nat.add(Rl.Bodies.labs(rest), Rl.Bodies.labs(ys))),
          K.add.assoc(Rl.Ws.labs(ws), Rl.Bodies.labs(rest), Rl.Bodies.labs(ys))))

def pages.ask.labs(+b: U32, +n: U32, +k: U32, r: Cd.Out) ->
  {Rl.Out.labs(Lk.Pages.ask(b, n, k, r)) == Rl.Out.labs(r) : Nat}:
  match r:
    case Cd.Out{_, _, _}:
      {==}

def reg2.labs(+i1: U32, +v: U32, +i2: U32, r: Cd.Out) ->
  {Rl.Out.labs(Cd.Reg.put(i1, Cd.Const(v, 0), Cd.Reg.put(i2, Lk.Reg.answer(), r))) == Rl.Out.labs(r) : Nat}:
  match r:
    case Cd.Out{_, _, _}:
      {==}

def boot.tail.labs(+r0: Nat, +r1: Nat, +r2: Nat, +r3: Nat, +r4: Nat, +r5: Nat, +r6: Nat) ->
  {Rl.Out.labs(Lk.Regs.fill(Regs8(r0, r1, r2, r3, r4, r5, r6), 8, Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End())))) == 0n : Nat}:
  {==}

def boot.labs.pick(b: Bool, +m: U32, +n: U32, +o2: Cd.Out, ho2: {Rl.Out.labs(o2) == 0n : Nat}) ->
  {Rl.Body.labs(Cd.Out.body(Bool.pick(Cd.Out, b, Lk.Pages.ask(0, m, n, o2), o2), Lk.Fn.boot(), 0n)) == 0n : Nat}:
  match b:
    case True{}:
      Equal.trans(Nat, Rl.Body.labs(Cd.Out.body(Lk.Pages.ask(0, m, n, o2), Lk.Fn.boot(), 0n)),
        Rl.Out.labs(Lk.Pages.ask(0, m, n, o2)), 0n,
        Rl.out.body.labs(Lk.Pages.ask(0, m, n, o2), Lk.Fn.boot(), 0n),
        Equal.trans(Nat, Rl.Out.labs(Lk.Pages.ask(0, m, n, o2)), Rl.Out.labs(o2), 0n,
          pages.ask.labs(0, m, n, o2), ho2))
    case False{}:
      Equal.trans(Nat, Rl.Body.labs(Cd.Out.body(o2, Lk.Fn.boot(), 0n)), Rl.Out.labs(o2), 0n,
        Rl.out.body.labs(o2, Lk.Fn.boot(), 0n), ho2)

def boot.labs.if(b: Bool, +r0: Nat, +r1: Nat, +r2: Nat, +r3: Nat, +r4: Nat, +r5: Nat, +r6: Nat, +m: U32, +n: U32) ->
  {Rl.Body.labs(Cd.Out.body(Bool.pick(Cd.Out, b,
    Lk.Pages.ask(0, m, n,
      Lk.Pages.ask(1, U32.from_nat(Rt.Start.pages()), U32.from_nat(Rt.Start.pages()),
        Cd.Reg.put(16, Cd.Const(U32.from_nat(Rt.Start.pages()), 0), Cd.Reg.put(17, Lk.Reg.answer(),
          Lk.Pages.ask(2, 1, 1, Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(),
            Lk.Regs.fill(Regs8(r0, r1, r2, r3, r4, r5, r6), 8, Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End())))))))))),
    Lk.Pages.ask(1, U32.from_nat(Rt.Start.pages()), U32.from_nat(Rt.Start.pages()),
      Cd.Reg.put(16, Cd.Const(U32.from_nat(Rt.Start.pages()), 0), Cd.Reg.put(17, Lk.Reg.answer(),
        Lk.Pages.ask(2, 1, 1, Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(),
          Lk.Regs.fill(Regs8(r0, r1, r2, r3, r4, r5, r6), 8, Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End())))))))))),
    Lk.Fn.boot(), 0n)) == 0n : Nat}:
  +p = U32.from_nat(Rt.Start.pages())
  +o0 = Lk.Regs.fill(Regs8(r0, r1, r2, r3, r4, r5, r6), 8, Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End())))
  +o1 = Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(), o0))
  +o2 = Lk.Pages.ask(2, 1, 1, o1)
  +o3 = Cd.Reg.put(16, Cd.Const(p, 0), Cd.Reg.put(17, Lk.Reg.answer(), o2))
  +o4 = Lk.Pages.ask(1, p, p, o3)
  +h1 = Equal.trans(Nat, Rl.Out.labs(o1), Rl.Out.labs(o0), 0n, reg2.labs(18, 1, 19, o0), boot.tail.labs(r0, r1, r2, r3, r4, r5, r6))
  +h2 = Equal.trans(Nat, Rl.Out.labs(o2), Rl.Out.labs(o1), 0n, pages.ask.labs(2, 1, 1, o1), h1)
  +h3 = Equal.trans(Nat, Rl.Out.labs(o3), Rl.Out.labs(o2), 0n, reg2.labs(16, p, 17, o2), h2)
  +h4 = Equal.trans(Nat, Rl.Out.labs(o4), Rl.Out.labs(o3), 0n, pages.ask.labs(1, p, p, o3), h3)
  boot.labs.pick(b, m, n, o4, h4)

def boot.labs.eq(+r0: Nat, +r1: Nat, +r2: Nat, +r3: Nat, +r4: Nat, +r5: Nat, +r6: Nat, +n: U32) ->
  {Rl.Body.labs(Cd.Out.body(Lk.Boot.out.of(Regs8(r0, r1, r2, r3, r4, r5, r6), n), Lk.Fn.boot(), 0n)) == 0n : Nat}:
  boot.labs.if(U32.is_lt(1, n), r0, r1, r2, r3, r4, r5, r6, U32.sub(n, 1), n)

def unless.labs(+i: Nat, +n: Nat, +k: U32, r: Cd.Out) ->
  {Rl.Out.labs(Lk.Unless(i, n, k, r)) == Rl.Out.labs(r) : Nat}:
  match r:
    case Cd.Out{_, _, _}:
      {==}

def turn.runs.labs(r: Cd.Out) ->
  {Rl.Out.labs(Cd.Call.put([Nt.Exp.loc{1n}, Nt.Exp.loc{0n}], Lk.Runtime.ref(Rt.Rt.run()), 2n, 0n, 5n,
    Cd.Give(Ma.Op.load{}, Cd.Zero(), Cd.Zero(), 3n, Cd.Give(Ma.Op.load{}, Cd.Const(4, 0), Cd.Zero(), 4n, r)))) == Rl.Out.labs(r) : Nat}:
  match r:
    case Cd.Out{_, _, _}:
      {==}

def turn.puts.body.labs(r: Cd.Out) ->
  {Rl.Out.labs(Cd.Give(Ma.Op.at{}, Cd.Local(0n), Cd.Const(7, 0), 4n, Cd.Host.put(1, Cd.Local(1n), Cd.Local(4n), r))) == Rl.Out.labs(r) : Nat}:
  match r:
    case Cd.Out{_, _, _}:
      {==}

def turn.top.labs(r: Cd.Out) ->
  {Rl.Out.labs(Cd.Host.put(1, Cd.Zero(), Cd.Zero(), Cd.Give(Ma.Op.move{}, Lk.Reg.answer(), Cd.Ref.any{}, 0n,
    Cd.Call.put([Nt.Exp.loc{0n}], Lk.Runtime.ref(Rt.Rt.alloc()), 1n, 0n, 5n, r)))) == Rl.Out.labs(r) : Nat}:
  match r:
    case Cd.Out{_, _, _}:
      {==}

def turn.labs.out() -> {Rl.Out.labs(Lk.Turn.out()) == 0n : Nat}:
  +none = Lk.Stop(6, Lk.Stop(5, Lk.End()))
  +halt = Cd.Host.put(2, Cd.Local(3n), Cd.Local(4n), none)
  +more = Cd.Host.put(3, Cd.Local(3n), Cd.Local(4n), Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, halt))
  +s0 = Cd.Test(Ma.Op.eq{}, Cd.Local(2n), Cd.Num(3n), Cd.Out.count(none), more)
  +s1 = Lk.Unless(2n, 1n, 1, s0)
  +said = Lk.Unless(2n, 0n, Cd.Out.count(halt), s1)
  +read = Cd.Give(Ma.Op.load{}, Cd.Zero(), Cd.Zero(), 3n, Cd.Give(Ma.Op.load{}, Cd.Const(4, 0), Cd.Zero(), 4n, said))
  +runs = Cd.Call.put([Nt.Exp.loc{1n}, Nt.Exp.loc{0n}], Lk.Runtime.ref(Rt.Rt.run()), 2n, 0n, 5n, read)
  +pb = Cd.Give(Ma.Op.at{}, Cd.Local(0n), Cd.Const(7, 0), 4n, Cd.Host.put(1, Cd.Local(1n), Cd.Local(4n), runs))
  +puts = Lk.Unless(0n, 0n, Cd.Out.count(runs), pb)
  +rt = Cd.Test(Ma.Op.no{Ma.Op.eq{}}, Cd.Local(1n), Cd.None64(), 1, puts)
  +hmore : {Rl.Out.labs(more) == 0n : Nat} = {==}
  +hs0 = Equal.trans(Nat, Rl.Out.labs(s0), Rl.Out.labs(more), 0n, Rl.test.labs(Ma.Op.eq{}, Cd.Local(2n), Cd.Num(3n), Cd.Out.count(none), more), hmore)
  +hs1 = Equal.trans(Nat, Rl.Out.labs(s1), Rl.Out.labs(s0), 0n, unless.labs(2n, 1n, 1, s0), hs0)
  +hsaid = Equal.trans(Nat, Rl.Out.labs(said), Rl.Out.labs(s1), 0n, unless.labs(2n, 0n, Cd.Out.count(halt), s1), hs1)
  +hruns = Equal.trans(Nat, Rl.Out.labs(runs), Rl.Out.labs(said), 0n, turn.runs.labs(said), hsaid)
  +hpb = Equal.trans(Nat, Rl.Out.labs(pb), Rl.Out.labs(runs), 0n, turn.puts.body.labs(runs), hruns)
  +hputs = Equal.trans(Nat, Rl.Out.labs(puts), Rl.Out.labs(pb), 0n, unless.labs(0n, 0n, Cd.Out.count(runs), pb), hpb)
  +hrt = Equal.trans(Nat, Rl.Out.labs(rt), Rl.Out.labs(puts), 0n, Rl.test.labs(Ma.Op.no{Ma.Op.eq{}}, Cd.Local(1n), Cd.None64(), 1, puts), hputs)
  Equal.trans(Nat, Rl.Out.labs(Lk.Turn.out()), Rl.Out.labs(rt), 0n, turn.top.labs(rt), hrt)

def turn.labs.eq() -> {Rl.Body.labs(Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n)) == 0n : Nat}:
  Equal.trans(Nat, Rl.Body.labs(Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n)), Rl.Out.labs(Lk.Turn.out()), 0n,
    Rl.out.body.labs(Lk.Turn.out(), Lk.Fn.turn(), 0n), turn.labs.out())

def start.labs.eq(none: Bool) -> {Rl.Bodies.labs([Cd.Fun.body(Status.start(none))]) == 0n : Nat}:
  match none:
    case True{}:
      {==}
    case False{}:
      {==}

def lt.cap.lab() -> {Nat.is_lt(2066n, U32.to_nat(16777216)) == True{} : Bool}:
  +e : {U32.to_nat(2066) == 2066n : Nat} = {==}
  %e : {Nat.is_lt(_, U32.to_nat(16777216)) == True{} : Bool}
  Q.lt.nat(2066, 16777216, {==})

def labels.fit.of(ls: Lk.Labels, +bound: Nat,
  hle: {Nat.is_le(Labels.len(ls), bound) == True{} : Bool},
  hlim: {Nat.is_lt(bound, U32.to_nat(16777216)) == True{} : Bool}) ->
  {Lk.Labels.fit(ls) == True{} : Bool}:
  match ls hle:
    case Lk.Labels{_, +n} h:
      Nu.nat.lt.u32(n, 16777216, K.le.lt(U32.to_nat(n), U32.to_nat(16777216),
        K.le.trans(1n+U32.to_nat(n), 1n+bound, U32.to_nat(16777216), h, K.lt.le(bound, U32.to_nat(16777216), hlim))))

def status.lab.go(+b_boot: Cd.Body, +b_turn: Cd.Body, +rs: List<&2, Nt.Fun>, +none: Bool,
  hboot: {Rl.Body.labs(b_boot) == 0n : Nat},
  hturn: {Rl.Body.labs(b_turn) == 0n : Nat},
  hr_lab: {Nat.is_le(Rl.Bodies.labs(Ls.Funs.bodies(rs, Nil{})), 2000n) == True{} : Bool}) ->
  {Lk.Labels.fit(Lk.Labels.of(Con{b_boot, Con{b_turn, Ls.Funs.bodies(rs, [Cd.Fun.body(Status.start(none))])}}, Lk.Labels.new())) == True{} : Bool}:
  +bs_rt = Ls.Funs.bodies(rs, Nil{})
  +bs_st : List<&2, Cd.Body> = [Cd.Fun.body(Status.start(none))]
  +bs = Ls.Funs.bodies(rs, bs_st)
  +all : List<&2, Cd.Body> = Con{b_boot, Con{b_turn, bs}}
  +ebs : {Rl.Bodies.labs(bs) == Rl.Bodies.labs(bs_rt) : Nat} =
    Equal.trans(Nat, Rl.Bodies.labs(bs), Rl.Bodies.labs(List.append(&2, Cd.Body, bs_rt, bs_st)), Rl.Bodies.labs(bs_rt),
      Equal.cong(List<&2, Cd.Body>, Nat, cs => Rl.Bodies.labs(cs), bs, List.append(&2, Cd.Body, bs_rt, bs_st), funs.bodies.app(rs, bs_st)),
      Equal.trans(Nat, Rl.Bodies.labs(List.append(&2, Cd.Body, bs_rt, bs_st)), Nat.add(Rl.Bodies.labs(bs_rt), Rl.Bodies.labs(bs_st)), Rl.Bodies.labs(bs_rt),
        bodies.labs.app(bs_rt, bs_st),
        (%Equal.sym(Nat, Rl.Bodies.labs(bs_st), 0n, start.labs.eq(none)) : {Nat.add(Rl.Bodies.labs(bs_rt), _) == Rl.Bodies.labs(bs_rt) : Nat};
         K.add.zero(Rl.Bodies.labs(bs_rt)))))
  +eall : {Rl.Bodies.labs(all) == Rl.Bodies.labs(bs_rt) : Nat} =
    Equal.trans(Nat, Rl.Bodies.labs(all), Nat.add(Rl.Body.labs(b_boot), Rl.Bodies.labs(Con{b_turn, bs})), Rl.Bodies.labs(bs_rt),
      Rl.bodies.labs.con(b_boot, Con{b_turn, bs}),
      (%Equal.sym(Nat, Rl.Body.labs(b_boot), 0n, hboot) : {Nat.add(_, Rl.Bodies.labs(Con{b_turn, bs})) == Rl.Bodies.labs(bs_rt) : Nat};
       Equal.trans(Nat, Rl.Bodies.labs(Con{b_turn, bs}), Nat.add(Rl.Body.labs(b_turn), Rl.Bodies.labs(bs)), Rl.Bodies.labs(bs_rt),
         Rl.bodies.labs.con(b_turn, bs),
         (%Equal.sym(Nat, Rl.Body.labs(b_turn), 0n, hturn) : {Nat.add(_, Rl.Bodies.labs(bs)) == Rl.Bodies.labs(bs_rt) : Nat}; ebs))))
  +hle : {Nat.is_le(Nat.add(Labels.len(Lk.Labels.new()), Rl.Bodies.labs(all)), 2066n) == True{} : Bool} =
    (%Equal.sym(Nat, Rl.Bodies.labs(all), Rl.Bodies.labs(bs_rt), eall) : {Nat.is_le(Nat.add(66n, _), 2066n) == True{} : Bool};
     K.le.mono(66n, Rl.Bodies.labs(bs_rt), 2000n, hr_lab))
  labels.fit.of(Lk.Labels.of(all, Lk.Labels.new()), 2066n,
    labels.of.count(all, Lk.Labels.new(), 2066n, 16777216, lt.cap.lab(), hle), lt.cap.lab())

# 4. Distinct function keys (boot=4000, turn=4001, rt=0..126, start=127)

def fn.rt.num(f: Nt.Fn) -> Nat:
  match f:
    case Nt.Fn.rt{u}:
      u
    case _:
      0n

def fn.rt.inj(+u1: Nat, +u2: Nat, e: {Nt.Fn.rt{u1} == Nt.Fn.rt{u2} : Nt.Fn}) -> {u1 == u2 : Nat}:
  Equal.cong(Nt.Fn, Nat, f => fn.rt.num(f), Nt.Fn.rt{u1}, Nt.Fn.rt{u2}, e)

def rt.key.ne.lt(+u1: Nat, +u2: Nat,
  +h1: {N.fits(24n, u1) == True{} : Bool},
  +h2: {N.fits(24n, u2) == True{} : Bool},
  +hlt: {Nat.is_lt(u1, u2) == True{} : Bool}) ->
  {Sd.Name.is_eq(Lk.Fn.key(Nt.Fn.rt{u1}), Lk.Fn.key(Nt.Fn.rt{u2})) == False{} : Bool}:
  Nu.fn.key.ne(Nt.Fn.rt{u1}, Nt.Fn.rt{u2}, h1, h2,
    e => K.ft(Empty, Equal.trans(Bool, True{}, Nat.is_eq(u1, u2), False{},
      Equal.sym(Bool, Nat.is_eq(u1, u2), True{},
        (%Equal.sym(Nat, u1, u2, fn.rt.inj(u1, u2, e)) : {Nat.is_eq(_, u2) == True{} : Bool}; K.eq.refl(u2))),
      K.lt.ne(u1, u2, hlt))))

def rt.key.ne.gt(+u1: Nat, +u2: Nat,
  +h1: {N.fits(24n, u1) == True{} : Bool},
  +h2: {N.fits(24n, u2) == True{} : Bool},
  +hlt: {Nat.is_lt(u2, u1) == True{} : Bool}) ->
  {Sd.Name.is_eq(Lk.Fn.key(Nt.Fn.rt{u1}), Lk.Fn.key(Nt.Fn.rt{u2})) == False{} : Bool}:
  Np.name.sym(Lk.Fn.key(Nt.Fn.rt{u2}), Lk.Fn.key(Nt.Fn.rt{u1}), rt.key.ne.lt(u2, u1, h2, h1, hlt))

def fn.eq.rt(f: Nt.Fn, +u: Nat, h: {Nt.Fn.is_eq(f, Nt.Fn.rt{u}) == True{} : Bool}) -> {f == Nt.Fn.rt{u} : Nt.Fn}:
  match f h:
    case Nt.Fn.def{_, _, _} hf:
      K.ff({f == Nt.Fn.rt{u} : Nt.Fn}, hf)
    case Nt.Fn.rt{+i} hi:
      Equal.cong(Nat, Nt.Fn, v => Nt.Fn.rt{v}, i, u, K.eq.nat(i, u, hi))

def fun.rt.head(f: Nt.Fun, +rest: List<&2, Nt.Fun>, +u: Nat,
  h: {Nt.Fun.are_of(Con{f, rest}, Nt.Home.rt{}, u) == True{} : Bool}) ->
  K.P2({Fun.fn(f) == Nt.Fn.rt{u} : Nt.Fn}, {Nt.Fun.are_of(rest, Nt.Home.rt{}, 1n+u) == True{} : Bool}):
  match f h:
    case Nt.Fun{+g, _, _} +h0:
      (fn.eq.rt(g, u, K.and.l(Nt.Fn.is_eq(g, Nt.Fn.rt{u}), Nt.Fun.are_of(rest, Nt.Home.rt{}, 1n+u), h0)),
       K.and.r(Nt.Fn.is_eq(g, Nt.Fn.rt{u}), Nt.Fun.are_of(rest, Nt.Home.rt{}, 1n+u), h0))

def body.key_absent.con(b: Cd.Body, +rest: List<&2, Cd.Body>, +k: List<&2, Word(8n)>, +f0: Nt.Fn,
  ef: {Body.fn(b) == f0 : Nt.Fn},
  hne: {Sd.Name.is_eq(k, Lk.Fn.key(f0)) == False{} : Bool},
  hrest: Nu.KeyAbsent(rest, k)) -> Nu.KeyAbsent(Con{b, rest}, k):
  match b ef:
    case Cd.Body{+f, _, _, _} ef0:
      ((%Equal.sym(Nt.Fn, f, f0, ef0) : {Sd.Name.is_eq(k, Lk.Fn.key(_)) == False{} : Bool}; hne), hrest)

def body.distinct.con(b: Cd.Body, +rest: List<&2, Cd.Body>, +f0: Nt.Fn,
  ef: {Body.fn(b) == f0 : Nt.Fn},
  habs: Nu.KeyAbsent(rest, Lk.Fn.key(f0)),
  hrest: Nu.DistinctKeys(rest)) -> Nu.DistinctKeys(Con{b, rest}):
  match b ef:
    case Cd.Body{+f, _, _, _} ef0:
      ((%Equal.sym(Nt.Fn, f, f0, ef0) : Nu.KeyAbsent(rest, Lk.Fn.key(_)); habs), hrest)

def body.distinct.one(b: Cd.Body) -> Nu.DistinctKeys([b]):
  match b:
    case Cd.Body{_, _, _, _}:
      (Unit{}, Unit{})

def funs.absent.lt(fs: List<&2, Nt.Fun>, +u0: Nat, +u: Nat, +b_st: Cd.Body,
  +hof: {Nt.Fun.are_of(fs, Nt.Home.rt{}, u0) == True{} : Bool},
  +hle: {Nat.is_le(Nat.add(u0, List.length(&2, Nt.Fun, fs)), 127n) == True{} : Bool},
  +est: {Body.fn(b_st) == Nt.Fn.rt{127n} : Nt.Fn},
  +hlt: {Nat.is_lt(u, u0) == True{} : Bool},
  +hu0_le: {Nat.is_le(u0, 127n) == True{} : Bool}) ->
  Nu.KeyAbsent(Ls.Funs.bodies(fs, [b_st]), Lk.Fn.key(Nt.Fn.rt{u})):
  match fs hof hle:
    case Nil{} _ _:
      +hlt127 : {Nat.is_lt(u, 127n) == True{} : Bool} = K.lt.le.lt(u, u0, 127n, hlt, hu0_le)
      +hfit_u : {N.fits(24n, u) == True{} : Bool} = N.fits.le(24n, u, 127n, K.lt.weak(u, 127n, hlt127), {==})
      body.key_absent.con(b_st, Nil{}, Lk.Fn.key(Nt.Fn.rt{u}), Nt.Fn.rt{127n}, est,
        rt.key.ne.lt(u, 127n, hfit_u, {==}, hlt127), Unit{})
    case Con{+f, +rest} +h0 +hl0:
      +hh = fun.rt.head(f, rest, u0, h0)
      +ef = K.p2.fst({Fun.fn(f) == Nt.Fn.rt{u0} : Nt.Fn}, {Nt.Fun.are_of(rest, Nt.Home.rt{}, 1n+u0) == True{} : Bool}, hh)
      +hr = K.p2.snd({Fun.fn(f) == Nt.Fn.rt{u0} : Nt.Fn}, {Nt.Fun.are_of(rest, Nt.Home.rt{}, 1n+u0) == True{} : Bool}, hh)
      +hfit_u0 : {N.fits(24n, u0) == True{} : Bool} = N.fits.le(24n, u0, 127n, hu0_le, {==})
      +hfit_u : {N.fits(24n, u) == True{} : Bool} = N.fits.le(24n, u, 127n, K.le.trans(u, u0, 127n, K.lt.weak(u, u0, hlt), hu0_le), {==})
      +hle1 : {Nat.is_le(Nat.add(1n+u0, List.length(&2, Nt.Fun, rest)), 127n) == True{} : Bool} =
        (%K.add.succ(u0, List.length(&2, Nt.Fun, rest)) : {Nat.is_le(_, 127n) == True{} : Bool}; hl0)
      +hu1_le : {Nat.is_le(1n+u0, 127n) == True{} : Bool} =
        K.le.trans(1n+u0, Nat.add(1n+u0, List.length(&2, Nt.Fun, rest)), 127n, K.le.add(1n+u0, List.length(&2, Nt.Fun, rest)), hle1)
      body.key_absent.con(Cd.Fun.body(f), Ls.Funs.bodies(rest, [b_st]), Lk.Fn.key(Nt.Fn.rt{u}), Nt.Fn.rt{u0},
        Equal.trans(Nt.Fn, Body.fn(Cd.Fun.body(f)), Fun.fn(f), Nt.Fn.rt{u0}, fun.body.fn(f), ef),
        rt.key.ne.lt(u, u0, hfit_u, hfit_u0, hlt),
        funs.absent.lt(rest, 1n+u0, u, b_st, hr, hle1, est, K.lt.succ(u, u0, hlt), hu1_le))

def funs.absent.gt(fs: List<&2, Nt.Fun>, +u0: Nat, +u: Nat, +b_st: Cd.Body,
  +hof: {Nt.Fun.are_of(fs, Nt.Home.rt{}, u0) == True{} : Bool},
  +hle: {Nat.is_le(Nat.add(u0, List.length(&2, Nt.Fun, fs)), 127n) == True{} : Bool},
  +est: {Body.fn(b_st) == Nt.Fn.rt{127n} : Nt.Fn},
  +hfit_u: {N.fits(24n, u) == True{} : Bool},
  +hgt: {Nat.is_lt(127n, u) == True{} : Bool}) ->
  Nu.KeyAbsent(Ls.Funs.bodies(fs, [b_st]), Lk.Fn.key(Nt.Fn.rt{u})):
  match fs hof hle:
    case Nil{} _ _:
      body.key_absent.con(b_st, Nil{}, Lk.Fn.key(Nt.Fn.rt{u}), Nt.Fn.rt{127n}, est,
        rt.key.ne.gt(u, 127n, hfit_u, {==}, hgt), Unit{})
    case Con{+f, +rest} +h0 +hl0:
      +hh = fun.rt.head(f, rest, u0, h0)
      +ef = K.p2.fst({Fun.fn(f) == Nt.Fn.rt{u0} : Nt.Fn}, {Nt.Fun.are_of(rest, Nt.Home.rt{}, 1n+u0) == True{} : Bool}, hh)
      +hr = K.p2.snd({Fun.fn(f) == Nt.Fn.rt{u0} : Nt.Fn}, {Nt.Fun.are_of(rest, Nt.Home.rt{}, 1n+u0) == True{} : Bool}, hh)
      +hle1 : {Nat.is_le(Nat.add(1n+u0, List.length(&2, Nt.Fun, rest)), 127n) == True{} : Bool} =
        (%K.add.succ(u0, List.length(&2, Nt.Fun, rest)) : {Nat.is_le(_, 127n) == True{} : Bool}; hl0)
      +hu0_lt127 : {Nat.is_lt(u0, 127n) == True{} : Bool} =
        K.le.lt(u0, 127n, K.le.trans(1n+u0, Nat.add(1n+u0, List.length(&2, Nt.Fun, rest)), 127n, K.le.add(1n+u0, List.length(&2, Nt.Fun, rest)), hle1))
      +hfit_u0 : {N.fits(24n, u0) == True{} : Bool} = N.fits.le(24n, u0, 127n, K.lt.weak(u0, 127n, hu0_lt127), {==})
      +hu0_lt_u : {Nat.is_lt(u0, u) == True{} : Bool} = K.lt.le.lt(u0, 127n, u, hu0_lt127, K.lt.weak(127n, u, hgt))
      body.key_absent.con(Cd.Fun.body(f), Ls.Funs.bodies(rest, [b_st]), Lk.Fn.key(Nt.Fn.rt{u}), Nt.Fn.rt{u0},
        Equal.trans(Nt.Fn, Body.fn(Cd.Fun.body(f)), Fun.fn(f), Nt.Fn.rt{u0}, fun.body.fn(f), ef),
        rt.key.ne.gt(u, u0, hfit_u, hfit_u0, hu0_lt_u),
        funs.absent.gt(rest, 1n+u0, u, b_st, hr, hle1, est, hfit_u, hgt))

def funs.distinct.go(fs: List<&2, Nt.Fun>, +u0: Nat, +b_st: Cd.Body,
  +hof: {Nt.Fun.are_of(fs, Nt.Home.rt{}, u0) == True{} : Bool},
  +hle: {Nat.is_le(Nat.add(u0, List.length(&2, Nt.Fun, fs)), 127n) == True{} : Bool},
  +est: {Body.fn(b_st) == Nt.Fn.rt{127n} : Nt.Fn}) ->
  Nu.DistinctKeys(Ls.Funs.bodies(fs, [b_st])):
  match fs hof hle:
    case Nil{} _ _:
      body.distinct.one(b_st)
    case Con{+f, +rest} +h0 +hl0:
      +hh = fun.rt.head(f, rest, u0, h0)
      +ef = K.p2.fst({Fun.fn(f) == Nt.Fn.rt{u0} : Nt.Fn}, {Nt.Fun.are_of(rest, Nt.Home.rt{}, 1n+u0) == True{} : Bool}, hh)
      +hr = K.p2.snd({Fun.fn(f) == Nt.Fn.rt{u0} : Nt.Fn}, {Nt.Fun.are_of(rest, Nt.Home.rt{}, 1n+u0) == True{} : Bool}, hh)
      +hle1 : {Nat.is_le(Nat.add(1n+u0, List.length(&2, Nt.Fun, rest)), 127n) == True{} : Bool} =
        (%K.add.succ(u0, List.length(&2, Nt.Fun, rest)) : {Nat.is_le(_, 127n) == True{} : Bool}; hl0)
      +hu1_le : {Nat.is_le(1n+u0, 127n) == True{} : Bool} =
        K.le.trans(1n+u0, Nat.add(1n+u0, List.length(&2, Nt.Fun, rest)), 127n, K.le.add(1n+u0, List.length(&2, Nt.Fun, rest)), hle1)
      body.distinct.con(Cd.Fun.body(f), Ls.Funs.bodies(rest, [b_st]), Nt.Fn.rt{u0},
        Equal.trans(Nt.Fn, Body.fn(Cd.Fun.body(f)), Fun.fn(f), Nt.Fn.rt{u0}, fun.body.fn(f), ef),
        funs.absent.lt(rest, 1n+u0, u0, b_st, hr, hle1, est, K.le.lt(u0, 1n+u0, K.le.refl(1n+u0)), hu1_le),
        funs.distinct.go(rest, 1n+u0, b_st, hr, hle1, est))

def status.distinct.go(+b_boot: Cd.Body, +b_turn: Cd.Body, +rs: List<&2, Nt.Fun>, +b_st: Cd.Body,
  eb: {Body.fn(b_boot) == Lk.Fn.boot() : Nt.Fn},
  +et: {Body.fn(b_turn) == Lk.Fn.turn() : Nt.Fn},
  +est: {Body.fn(b_st) == Nt.Fn.rt{127n} : Nt.Fn},
  +hr_of: {Nt.Fun.are_of(rs, Nt.Home.rt{}, 0n) == True{} : Bool},
  +hr_cnt: {List.length(&2, Nt.Fun, rs) == 127n : Nat}) ->
  {Lk.Places.distinct(Con{b_boot, Con{b_turn, Ls.Funs.bodies(rs, [b_st])}}, Nm.Trie.empty{}) == True{} : Bool}:
  +bs = Ls.Funs.bodies(rs, [b_st])
  +hle : {Nat.is_le(Nat.add(0n, List.length(&2, Nt.Fun, rs)), 127n) == True{} : Bool} =
    (%Equal.sym(Nat, List.length(&2, Nt.Fun, rs), 127n, hr_cnt) : {Nat.is_le(_, 127n) == True{} : Bool}; {==})
  +hdk_bs = funs.distinct.go(rs, 0n, b_st, hr_of, hle, est)
  +hab_turn = funs.absent.gt(rs, 0n, 4001n, b_st, hr_of, hle, est, {==}, {==})
  +hab_boot = funs.absent.gt(rs, 0n, 4000n, b_st, hr_of, hle, est, {==}, {==})
  +hdk_turn = body.distinct.con(b_turn, bs, Lk.Fn.turn(), et, hab_turn, hdk_bs)
  +hdk_all = body.distinct.con(b_boot, Con{b_turn, bs}, Lk.Fn.boot(), eb,
    body.key_absent.con(b_turn, bs, Lk.Fn.key(Lk.Fn.boot()), Lk.Fn.turn(), et, {==}, hab_boot), hdk_turn)
  Po.keys.to.places.distinct(Con{b_boot, Con{b_turn, bs}}, hdk_all)

# 5. No missing function references (Bodies.lack == False)

def FnIn(+f: Nt.Fn, +pt: Nm.Trie<U32>) -> Data:
  {Maybe.is_none(&2, U32, Nm.Trie.get(U32, Lk.Fn.key(f), pt)) == False{} : Bool}

def places.set.keep(eq: Bool, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +v: U32, +t: Nm.Trie<U32>,
  heq: {Sd.Name.is_eq(k, j) == eq : Bool},
  h: {Maybe.is_none(&2, U32, Nm.Trie.get(U32, k, t)) == False{} : Bool}) ->
  {Maybe.is_none(&2, U32, Nm.Trie.get(U32, k, Nm.Trie.set(U32, j, Some{v}, t))) == False{} : Bool}:
  match eq heq:
    case True{} e:
      %Np.name.eq(k, j, e) : {Maybe.is_none(&2, U32, Nm.Trie.get(U32, k, Nm.Trie.set(U32, _, Some{v}, t))) == False{} : Bool}
      %Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, k, Nm.Trie.set(U32, k, Some{v}, t)), Some{v}, Np.get.same(U32, k, Some{v}, t)) :
        {Maybe.is_none(&2, U32, _) == False{} : Bool}
      {==}
    case False{} e:
      %Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, k, Nm.Trie.set(U32, j, Some{v}, t)), Nm.Trie.get(U32, k, t),
        Np.get.other(U32, k, j, Some{v}, t, e)) : {Maybe.is_none(&2, U32, _) == False{} : Bool}
      h

def places.mono(bs: List<&2, Cd.Body>, +at: U32, +t: Nm.Trie<U32>, +f: Nt.Fn, h: FnIn(f, t)) ->
  FnIn(f, Lk.Places.of(bs, at, t)):
  match bs:
    case Nil{}:
      h
    case Con{Cd.Body{+g, _, +n, _}, +rest}:
      places.mono(rest, U32.add(at, n), Nm.Trie.set(U32, Lk.Fn.key(g), Some{at}, t), f,
        places.set.keep(Sd.Name.is_eq(Lk.Fn.key(f), Lk.Fn.key(g)), Lk.Fn.key(f), Lk.Fn.key(g), at, t, {==}, h))

def places.here(b: Cd.Body, +rest: List<&2, Cd.Body>, +at: U32, +t: Nm.Trie<U32>, +f0: Nt.Fn,
  ef: {Body.fn(b) == f0 : Nt.Fn}) -> FnIn(f0, Lk.Places.of(Con{b, rest}, at, t)):
  match b ef:
    case Cd.Body{+g, _, +n, _} ef0:
      places.mono(rest, U32.add(at, n), Nm.Trie.set(U32, Lk.Fn.key(g), Some{at}, t), f0,
        (%Equal.sym(Nt.Fn, g, f0, ef0) : {Maybe.is_none(&2, U32, Nm.Trie.get(U32, Lk.Fn.key(f0), Nm.Trie.set(U32, Lk.Fn.key(_), Some{at}, t))) == False{} : Bool};
         %Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, Lk.Fn.key(f0), Nm.Trie.set(U32, Lk.Fn.key(f0), Some{at}, t)), Some{at},
           Np.get.same(U32, Lk.Fn.key(f0), Some{at}, t)) : {Maybe.is_none(&2, U32, _) == False{} : Bool}; {==}))

def places.body.lift(b: Cd.Body, +rest: List<&2, Cd.Body>, +at: U32, +t: Nm.Trie<U32>, +f: Nt.Fn,
  h: @+a: U32 -> @+t0: Nm.Trie<U32> -> FnIn(f, Lk.Places.of(rest, a, t0))) ->
  FnIn(f, Lk.Places.of(Con{b, rest}, at, t)):
  match b:
    case Cd.Body{+g, _, +n, _}:
      h(U32.add(at, n), Nm.Trie.set(U32, Lk.Fn.key(g), Some{at}, t))

def places.funs.lift(fs: List<&2, Nt.Fun>, +rest: List<&2, Cd.Body>, +at: U32, +t: Nm.Trie<U32>, +f: Nt.Fn,
  h: @+a: U32 -> @+t0: Nm.Trie<U32> -> FnIn(f, Lk.Places.of(rest, a, t0))) ->
  FnIn(f, Lk.Places.of(Ls.Funs.bodies(fs, rest), at, t)):
  match fs:
    case Nil{}:
      h(at, t)
    case Con{+g, +gs}:
      places.body.lift(Cd.Fun.body(g), Ls.Funs.bodies(gs, rest), at, t, f,
        +a => +t0 => places.funs.lift(gs, rest, a, t0, f, h))

def le.ne.succ(a: Nat, b: Nat, hle: {Nat.is_le(a, b) == True{} : Bool}, hne: {Nat.is_eq(b, a) == False{} : Bool}) ->
  {Nat.is_le(1n+a, b) == True{} : Bool}:
  match a b hle hne:
    case 0n 0n _ e:
      K.ft({Nat.is_le(1n, 0n) == True{} : Bool}, e)
    case 0n 1n+(+q) _ _:
      K.le.of_zero(q)
    case 1n++p 0n e _:
      K.ff({Nat.is_le(2n+p, 0n) == True{} : Bool}, e)
    case 1n+p 1n+q h0 e0:
      le.ne.succ(p, q, h0, e0)

def nat.le.antisym(a: Nat, b: Nat, h1: {Nat.is_le(a, b) == True{} : Bool}, h2: {Nat.is_le(b, a) == True{} : Bool}) -> {a == b : Nat}:
  match a b h1 h2:
    case 0n 0n _ _:
      {==}
    case 0n 1n+q _ hf:
      K.ff({0n == 1n+q : Nat}, hf)
    case 1n+p 0n hf _:
      K.ff({1n+p == 0n : Nat}, hf)
    case 1n+p 1n+q h10 h20:
      Equal.cong(Nat, Nat, n => 1n+n, p, q, nat.le.antisym(p, q, h10, h20))

def funs.are_of.in.if(eq: Bool, +f: Nt.Fun, +rest: List<&2, Nt.Fun>, +u0: Nat, +u: Nat, +r: List<&2, Cd.Body>, +at: U32, +t: Nm.Trie<U32>,
  heq: {Nat.is_eq(u, u0) == eq : Bool},
  +heq_fn: {Fun.fn(f) == Nt.Fn.rt{u0} : Nt.Fn},
  +hge: {Nat.is_le(u0, u) == True{} : Bool},
  ih: @+a: U32 -> @+t0: Nm.Trie<U32> -> {Nat.is_le(1n+u0, u) == True{} : Bool} -> FnIn(Nt.Fn.rt{u}, Lk.Places.of(Ls.Funs.bodies(rest, r), a, t0))) ->
  FnIn(Nt.Fn.rt{u}, Lk.Places.of(Con{Cd.Fun.body(f), Ls.Funs.bodies(rest, r)}, at, t)):
  match eq heq:
    case True{} e:
      %Equal.sym(Nat, u, u0, K.eq.nat(u, u0, e)) : FnIn(Nt.Fn.rt{_}, Lk.Places.of(Con{Cd.Fun.body(f), Ls.Funs.bodies(rest, r)}, at, t))
      places.here(Cd.Fun.body(f), Ls.Funs.bodies(rest, r), at, t, Nt.Fn.rt{u0},
        Equal.trans(Nt.Fn, Body.fn(Cd.Fun.body(f)), Fun.fn(f), Nt.Fn.rt{u0}, fun.body.fn(f), heq_fn))
    case False{} e:
      +hge1 = le.ne.succ(u0, u, hge, e)
      places.body.lift(Cd.Fun.body(f), Ls.Funs.bodies(rest, r), at, t, Nt.Fn.rt{u},
        +a => +t0 => ih(a, t0, hge1))

def funs.are_of.in(fs: List<&2, Nt.Fun>, +u0: Nat, +u: Nat, +r: List<&2, Cd.Body>, +at: U32, +t: Nm.Trie<U32>,
  +hof: {Nt.Fun.are_of(fs, Nt.Home.rt{}, u0) == True{} : Bool},
  +hge: {Nat.is_le(u0, u) == True{} : Bool},
  +hlt: {Nat.is_lt(u, Nat.add(u0, List.length(&2, Nt.Fun, fs))) == True{} : Bool}) ->
  FnIn(Nt.Fn.rt{u}, Lk.Places.of(Ls.Funs.bodies(fs, r), at, t)):
  match fs hof hlt:
    case Nil{} _ hl0:
      +hl1 : {Nat.is_lt(u, u0) == True{} : Bool} =
        (%K.add.zero(u0) : {Nat.is_lt(u, _) == True{} : Bool}; hl0)
      K.ft(FnIn(Nt.Fn.rt{u}, Lk.Places.of(r, at, t)),
        Equal.trans(Bool, True{}, Nat.is_le(1n+u0, u0), False{},
          Equal.sym(Bool, Nat.is_le(1n+u0, u0), True{}, K.le.trans(1n+u0, 1n+u, u0, hge, K.lt.le(u, u0, hl1))),
          Ta.succ.not(u0)))
    case Con{+f, +rest} +h0 hl0:
      +hh = fun.rt.head(f, rest, u0, h0)
      +heq_fn = K.p2.fst({Fun.fn(f) == Nt.Fn.rt{u0} : Nt.Fn}, {Nt.Fun.are_of(rest, Nt.Home.rt{}, 1n+u0) == True{} : Bool}, hh)
      +hr = K.p2.snd({Fun.fn(f) == Nt.Fn.rt{u0} : Nt.Fn}, {Nt.Fun.are_of(rest, Nt.Home.rt{}, 1n+u0) == True{} : Bool}, hh)
      +hlt1 : {Nat.is_lt(u, Nat.add(1n+u0, List.length(&2, Nt.Fun, rest))) == True{} : Bool} =
        (%K.add.succ(u0, List.length(&2, Nt.Fun, rest)) : {Nat.is_lt(u, _) == True{} : Bool}; hl0)
      funs.are_of.in.if(Nat.is_eq(u, u0), f, rest, u0, u, r, at, t, {==}, heq_fn, hge,
        +a => +t0 => hge1 => funs.are_of.in(rest, 1n+u0, u, r, a, t0, hr, hge1, hlt1))

def rt.in.status.if(lt127: Bool, +u: Nat, +rs: List<&2, Nt.Fun>, +b_st: Cd.Body, +at: U32, +t: Nm.Trie<U32>,
  +elt: {Nat.is_lt(u, 127n) == lt127 : Bool},
  +est: {Body.fn(b_st) == Nt.Fn.rt{127n} : Nt.Fn},
  +hr_of: {Nt.Fun.are_of(rs, Nt.Home.rt{}, 0n) == True{} : Bool},
  +hr_cnt: {List.length(&2, Nt.Fun, rs) == 127n : Nat},
  +hlt128: {Nat.is_lt(u, 128n) == True{} : Bool}) ->
  FnIn(Nt.Fn.rt{u}, Lk.Places.of(Ls.Funs.bodies(rs, [b_st]), at, t)):
  match lt127 elt:
    case True{} elt0:
      +hlt_rs : {Nat.is_lt(u, Nat.add(0n, List.length(&2, Nt.Fun, rs))) == True{} : Bool} =
        (%Equal.sym(Nat, List.length(&2, Nt.Fun, rs), 127n, hr_cnt) : {Nat.is_lt(u, _) == True{} : Bool}; elt0)
      funs.are_of.in(rs, 0n, u, [b_st], at, t, hr_of, K.le.of_zero(u), hlt_rs)
    case False{} elt0:
      +eu : {u == 127n : Nat} = nat.le.antisym(u, 127n, K.lt.le(u, 128n, hlt128), Po.nat.not.lt.le(u, 127n, elt0))
      %Equal.sym(Nat, u, 127n, eu) : FnIn(Nt.Fn.rt{_}, Lk.Places.of(Ls.Funs.bodies(rs, [b_st]), at, t))
      places.funs.lift(rs, [b_st], at, t, Nt.Fn.rt{127n},
        +a => +t0 => places.here(b_st, Nil{}, a, t0, Nt.Fn.rt{127n}, est))

def or.false.i(+a: Bool, +b: Bool, ha: {a == False{} : Bool}, hb: {b == False{} : Bool}) ->
  {Bool.or(a, b) == False{} : Bool}:
  %Equal.sym(Bool, a, False{}, ha) : {Bool.or(_, b) == False{} : Bool}
  hb

def bodies.lack.con(b: Cd.Body, +rest: List<&2, Cd.Body>, +pt: Nm.Trie<U32>,
  hb: {Lk.Words.lack(Body.ws(b), pt) == False{} : Bool},
  hrest: {Lk.Bodies.lack(rest, pt) == False{} : Bool}) ->
  {Lk.Bodies.lack(Con{b, rest}, pt) == False{} : Bool}:
  match b hb:
    case Cd.Body{_, _, _, +ws} hb0:
      or.false.i(Lk.Words.lack(ws, pt), Lk.Bodies.lack(rest, pt), hb0, hrest)

def StatusPt(+b_boot: Cd.Body, +b_turn: Cd.Body, +rs: List<&2, Nt.Fun>, +b_st: Cd.Body) -> Nm.Trie<U32>:
  Lk.Places.of(Con{b_boot, Con{b_turn, Ls.Funs.bodies(rs, [b_st])}}, 5, Nm.Trie.empty{})

def StatusPtOk(+b_boot: Cd.Body, +b_turn: Cd.Body, +rs: List<&2, Nt.Fun>, +b_st: Cd.Body) -> Data:
  K.P2({Body.fn(b_boot) == Lk.Fn.boot() : Nt.Fn},
    K.P2({Body.fn(b_turn) == Lk.Fn.turn() : Nt.Fn},
      K.P2({Body.fn(b_st) == Nt.Fn.rt{127n} : Nt.Fn},
        K.P2({Nt.Fun.are_of(rs, Nt.Home.rt{}, 0n) == True{} : Bool},
          {List.length(&2, Nt.Fun, rs) == 127n : Nat}))))

def rt.fn.in(f: Nt.Fn, +b_boot: Cd.Body, +b_turn: Cd.Body, +rs: List<&2, Nt.Fun>, +b_st: Cd.Body,
  sp: StatusPtOk(b_boot, b_turn, rs, b_st),
  hrf: {Rto.RtFnAt(128n, f) == True{} : Bool}) -> FnIn(f, StatusPt(b_boot, b_turn, rs, b_st)):
  match f sp hrf:
    case Nt.Fn.def{_, _, _} _ hf:
      K.ff(FnIn(f, StatusPt(b_boot, b_turn, rs, b_st)), hf)
    case Nt.Fn.rt{+u} Tuple{eb, Tuple{et, Tuple{est, Tuple{hr_of, hr_cnt}}}} h0:
      +bs = Ls.Funs.bodies(rs, [b_st])
      Boo.or.case(Nat.is_lt(u, 128n), Bool.or(Nat.is_eq(u, 4000n), Nat.is_eq(u, 4001n)),
        FnIn(Nt.Fn.rt{u}, StatusPt(b_boot, b_turn, rs, b_st)), h0,
        hl => places.body.lift(b_boot, Con{b_turn, bs}, 5, Nm.Trie.empty{}, Nt.Fn.rt{u},
          +a1 => +t1 => places.body.lift(b_turn, bs, a1, t1, Nt.Fn.rt{u},
            +a2 => +t2 => rt.in.status.if(Nat.is_lt(u, 127n), u, rs, b_st, a2, t2, {==}, est, hr_of, hr_cnt, hl))),
        he => Boo.or.case(Nat.is_eq(u, 4000n), Nat.is_eq(u, 4001n),
          FnIn(Nt.Fn.rt{u}, StatusPt(b_boot, b_turn, rs, b_st)), he,
          e1 => (%Equal.sym(Nat, u, 4000n, K.eq.nat(u, 4000n, e1)) : FnIn(Nt.Fn.rt{_}, StatusPt(b_boot, b_turn, rs, b_st));
                 places.here(b_boot, Con{b_turn, bs}, 5, Nm.Trie.empty{}, Lk.Fn.boot(), eb)),
          e2 => (%Equal.sym(Nat, u, 4001n, K.eq.nat(u, 4001n, e2)) : FnIn(Nt.Fn.rt{_}, StatusPt(b_boot, b_turn, rs, b_st));
                 places.body.lift(b_boot, Con{b_turn, bs}, 5, Nm.Trie.empty{}, Lk.Fn.turn(),
                   +a => +t0 => places.here(b_turn, bs, a, t0, Lk.Fn.turn(), et)))))

def ws.rt_ok.lack(ws: List<&2, Cd.Word32>, +b_boot: Cd.Body, +b_turn: Cd.Body, +rs: List<&2, Nt.Fun>, +b_st: Cd.Body,
  hok: {Rto.WsRtOkAt(128n, ws) == True{} : Bool},
  +sp: StatusPtOk(b_boot, b_turn, rs, b_st)) ->
  {Lk.Words.lack(ws, StatusPt(b_boot, b_turn, rs, b_st)) == False{} : Bool}:
  match ws hok:
    case Nil{} _:
      {==}
    case Con{Cd.Word32.fn{+f}, +rest} +h0:
      or.false.i(Maybe.is_none(&2, U32, Nm.Trie.get(U32, Lk.Fn.key(f), StatusPt(b_boot, b_turn, rs, b_st))),
        Lk.Words.lack(rest, StatusPt(b_boot, b_turn, rs, b_st)),
        rt.fn.in(f, b_boot, b_turn, rs, b_st, sp, K.and.l(Rto.RtFnAt(128n, f), Rto.WsRtOkAt(128n, rest), h0)),
        ws.rt_ok.lack(rest, b_boot, b_turn, rs, b_st, K.and.r(Rto.RtFnAt(128n, f), Rto.WsRtOkAt(128n, rest), h0), sp))
    case Con{Cd.Word32.k{_}, +rest} h0:
      ws.rt_ok.lack(rest, b_boot, b_turn, rs, b_st, h0, sp)
    case Con{Cd.Word32.label{_}, +rest} h0:
      ws.rt_ok.lack(rest, b_boot, b_turn, rs, b_st, h0, sp)
    case Con{Cd.Word32.high{_, _}, +rest} h0:
      ws.rt_ok.lack(rest, b_boot, b_turn, rs, b_st, h0, sp)

def body.rt_ok.lack(b: Cd.Body, +b_boot: Cd.Body, +b_turn: Cd.Body, +rs: List<&2, Nt.Fun>, +b_st: Cd.Body,
  hok: {Rto.BodyRtOkAt(128n, b) == True{} : Bool},
  +sp: StatusPtOk(b_boot, b_turn, rs, b_st)) ->
  {Lk.Words.lack(Body.ws(b), StatusPt(b_boot, b_turn, rs, b_st)) == False{} : Bool}:
  match b hok:
    case Cd.Body{_, _, _, +ws} h0:
      ws.rt_ok.lack(ws, b_boot, b_turn, rs, b_st, h0, sp)

def funs.rt_ok.lack(fs: List<&2, Nt.Fun>, +rest: List<&2, Cd.Body>, +b_boot: Cd.Body, +b_turn: Cd.Body, +rs: List<&2, Nt.Fun>, +b_st: Cd.Body,
  hok: {Rto.FunsRtOkAt(128n, fs) == True{} : Bool},
  hrest: {Lk.Bodies.lack(rest, StatusPt(b_boot, b_turn, rs, b_st)) == False{} : Bool},
  +sp: StatusPtOk(b_boot, b_turn, rs, b_st)) ->
  {Lk.Bodies.lack(Ls.Funs.bodies(fs, rest), StatusPt(b_boot, b_turn, rs, b_st)) == False{} : Bool}:
  match fs hok:
    case Nil{} _:
      hrest
    case Con{+f, +gs} +h0:
      bodies.lack.con(Cd.Fun.body(f), Ls.Funs.bodies(gs, rest), StatusPt(b_boot, b_turn, rs, b_st),
        body.rt_ok.lack(Cd.Fun.body(f), b_boot, b_turn, rs, b_st, K.and.l(Rto.BodyRtOkAt(128n, Cd.Fun.body(f)), Rto.FunsRtOkAt(128n, gs), h0), sp),
        funs.rt_ok.lack(gs, rest, b_boot, b_turn, rs, b_st, K.and.r(Rto.BodyRtOkAt(128n, Cd.Fun.body(f)), Rto.FunsRtOkAt(128n, gs), h0), hrest, sp))

def pages.ask.rt_ok(+lim: Nat, +b: U32, +n: U32, +k: U32, r: Cd.Out,
  hr: {Rto.OutRtOk(lim, r) == True{} : Bool}) ->
  {Rto.OutRtOk(lim, Lk.Pages.ask(b, n, k, r)) == True{} : Bool}:
  match r hr:
    case Cd.Out{_, _, _} h:
      h

def reg2.rt_ok(+lim: Nat, +i1: U32, +v: U32, +i2: U32, r: Cd.Out,
  hr: {Rto.OutRtOk(lim, r) == True{} : Bool}) ->
  {Rto.OutRtOk(lim, Cd.Reg.put(i1, Cd.Const(v, 0), Cd.Reg.put(i2, Lk.Reg.answer(), r))) == True{} : Bool}:
  match r hr:
    case Cd.Out{_, _, _} h:
      h

def boot.tail.rt_ok(+r0: Nat, +r1: Nat, +r2: Nat, +r3: Nat, +r4: Nat, +r5: Nat, +r6: Nat) ->
  {Rto.OutRtOk(128n, Lk.Regs.fill(Regs8(r0, r1, r2, r3, r4, r5, r6), 8, Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End())))) == True{} : Bool}:
  {==}

def boot.rt_ok.pick(b: Bool, +nm1: U32, +n: U32, +o2: Cd.Out, ho2: {Rto.OutRtOk(128n, o2) == True{} : Bool}) ->
  {Rto.BodyRtOkAt(128n, Cd.Out.body(Bool.pick(Cd.Out, b, Lk.Pages.ask(0, nm1, n, o2), o2), Lk.Fn.boot(), 0n)) == True{} : Bool}:
  match b:
    case True{}:
      Rto.out.body.rt_ok(128n, Lk.Pages.ask(0, nm1, n, o2), Lk.Fn.boot(), 0n, pages.ask.rt_ok(128n, 0, nm1, n, o2, ho2))
    case False{}:
      Rto.out.body.rt_ok(128n, o2, Lk.Fn.boot(), 0n, ho2)

def boot.rt_ok.if(b: Bool, +r0: Nat, +r1: Nat, +r2: Nat, +r3: Nat, +r4: Nat, +r5: Nat, +r6: Nat, +nm1: U32, +n: U32) ->
  {Rto.BodyRtOkAt(128n, Cd.Out.body(Bool.pick(Cd.Out, b,
    Lk.Pages.ask(0, nm1, n,
      Lk.Pages.ask(1, U32.from_nat(Rt.Start.pages()), U32.from_nat(Rt.Start.pages()),
        Cd.Reg.put(16, Cd.Const(U32.from_nat(Rt.Start.pages()), 0), Cd.Reg.put(17, Lk.Reg.answer(),
          Lk.Pages.ask(2, 1, 1, Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(),
            Lk.Regs.fill(Regs8(r0, r1, r2, r3, r4, r5, r6), 8, Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End())))))))))),
    Lk.Pages.ask(1, U32.from_nat(Rt.Start.pages()), U32.from_nat(Rt.Start.pages()),
      Cd.Reg.put(16, Cd.Const(U32.from_nat(Rt.Start.pages()), 0), Cd.Reg.put(17, Lk.Reg.answer(),
        Lk.Pages.ask(2, 1, 1, Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(),
          Lk.Regs.fill(Regs8(r0, r1, r2, r3, r4, r5, r6), 8, Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End())))))))))),
    Lk.Fn.boot(), 0n)) == True{} : Bool}:
  +p = U32.from_nat(Rt.Start.pages())
  +o0 = Lk.Regs.fill(Regs8(r0, r1, r2, r3, r4, r5, r6), 8, Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End())))
  +o1 = Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(), o0))
  +o2 = Lk.Pages.ask(2, 1, 1, o1)
  +o3 = Cd.Reg.put(16, Cd.Const(p, 0), Cd.Reg.put(17, Lk.Reg.answer(), o2))
  +o4 = Lk.Pages.ask(1, p, p, o3)
  +h1 = reg2.rt_ok(128n, 18, 1, 19, o0, boot.tail.rt_ok(r0, r1, r2, r3, r4, r5, r6))
  +h2 = pages.ask.rt_ok(128n, 2, 1, 1, o1, h1)
  +h3 = reg2.rt_ok(128n, 16, p, 17, o2, h2)
  +h4 = pages.ask.rt_ok(128n, 1, p, p, o3, h3)
  boot.rt_ok.pick(b, nm1, n, o4, h4)

def boot.rt_ok(+r0: Nat, +r1: Nat, +r2: Nat, +r3: Nat, +r4: Nat, +r5: Nat, +r6: Nat, +n: U32) ->
  {Rto.BodyRtOkAt(128n, Cd.Out.body(Lk.Boot.out.of(Regs8(r0, r1, r2, r3, r4, r5, r6), n), Lk.Fn.boot(), 0n)) == True{} : Bool}:
  boot.rt_ok.if(U32.is_lt(1, n), r0, r1, r2, r3, r4, r5, r6, U32.sub(n, 1), n)

def unless.rt_ok(+lim: Nat, +i: Nat, +n: Nat, +k: U32, r: Cd.Out,
  hr: {Rto.OutRtOk(lim, r) == True{} : Bool}) ->
  {Rto.OutRtOk(lim, Lk.Unless(i, n, k, r)) == True{} : Bool}:
  match r hr:
    case Cd.Out{_, _, _} h:
      h

def turn.runs.rt_ok(r: Cd.Out, hr: {Rto.OutRtOk(128n, r) == True{} : Bool}) ->
  {Rto.OutRtOk(128n, Cd.Call.put([Nt.Exp.loc{1n}, Nt.Exp.loc{0n}], Lk.Runtime.ref(Rt.Rt.run()), 2n, 0n, 5n,
    Cd.Give(Ma.Op.load{}, Cd.Zero(), Cd.Zero(), 3n, Cd.Give(Ma.Op.load{}, Cd.Const(4, 0), Cd.Zero(), 4n, r)))) == True{} : Bool}:
  match r hr:
    case Cd.Out{_, _, _} h:
      h

def turn.puts.body.rt_ok(r: Cd.Out, hr: {Rto.OutRtOk(128n, r) == True{} : Bool}) ->
  {Rto.OutRtOk(128n, Cd.Give(Ma.Op.at{}, Cd.Local(0n), Cd.Const(7, 0), 4n, Cd.Host.put(1, Cd.Local(1n), Cd.Local(4n), r))) == True{} : Bool}:
  match r hr:
    case Cd.Out{_, _, _} h:
      h

def turn.top.rt_ok(r: Cd.Out, hr: {Rto.OutRtOk(128n, r) == True{} : Bool}) ->
  {Rto.OutRtOk(128n, Cd.Host.put(1, Cd.Zero(), Cd.Zero(), Cd.Give(Ma.Op.move{}, Lk.Reg.answer(), Cd.Ref.any{}, 0n,
    Cd.Call.put([Nt.Exp.loc{0n}], Lk.Runtime.ref(Rt.Rt.alloc()), 1n, 0n, 5n, r)))) == True{} : Bool}:
  match r hr:
    case Cd.Out{_, _, _} h:
      h

def turn.rt_ok.out() -> {Rto.OutRtOk(128n, Lk.Turn.out()) == True{} : Bool}:
  +none = Lk.Stop(6, Lk.Stop(5, Lk.End()))
  +halt = Cd.Host.put(2, Cd.Local(3n), Cd.Local(4n), none)
  +more = Cd.Host.put(3, Cd.Local(3n), Cd.Local(4n), Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, halt))
  +s0 = Cd.Test(Ma.Op.eq{}, Cd.Local(2n), Cd.Num(3n), Cd.Out.count(none), more)
  +s1 = Lk.Unless(2n, 1n, 1, s0)
  +said = Lk.Unless(2n, 0n, Cd.Out.count(halt), s1)
  +read = Cd.Give(Ma.Op.load{}, Cd.Zero(), Cd.Zero(), 3n, Cd.Give(Ma.Op.load{}, Cd.Const(4, 0), Cd.Zero(), 4n, said))
  +runs = Cd.Call.put([Nt.Exp.loc{1n}, Nt.Exp.loc{0n}], Lk.Runtime.ref(Rt.Rt.run()), 2n, 0n, 5n, read)
  +pb = Cd.Give(Ma.Op.at{}, Cd.Local(0n), Cd.Const(7, 0), 4n, Cd.Host.put(1, Cd.Local(1n), Cd.Local(4n), runs))
  +puts = Lk.Unless(0n, 0n, Cd.Out.count(runs), pb)
  +rt = Cd.Test(Ma.Op.no{Ma.Op.eq{}}, Cd.Local(1n), Cd.None64(), 1, puts)
  +hmore : {Rto.OutRtOk(128n, more) == True{} : Bool} = {==}
  +hs0 = Rto.test.rt_ok(128n, Ma.Op.eq{}, Cd.Local(2n), Cd.Num(3n), Cd.Out.count(none), more, {==}, {==}, hmore)
  +hs1 = unless.rt_ok(128n, 2n, 1n, 1, s0, hs0)
  +hsaid = unless.rt_ok(128n, 2n, 0n, Cd.Out.count(halt), s1, hs1)
  +hruns = turn.runs.rt_ok(said, hsaid)
  +hpb = turn.puts.body.rt_ok(runs, hruns)
  +hputs = unless.rt_ok(128n, 0n, 0n, Cd.Out.count(runs), pb, hpb)
  +hrt = Rto.test.rt_ok(128n, Ma.Op.no{Ma.Op.eq{}}, Cd.Local(1n), Cd.None64(), 1, puts, {==}, {==}, hputs)
  turn.top.rt_ok(rt, hrt)

def turn.rt_ok() -> {Rto.BodyRtOkAt(128n, Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n)) == True{} : Bool}:
  Rto.out.body.rt_ok(128n, Lk.Turn.out(), Lk.Fn.turn(), 0n, turn.rt_ok.out())

def start.rt_ok(none: Bool) -> {Rto.BodyRtOkAt(128n, Cd.Fun.body(Status.start(none))) == True{} : Bool}:
  match none:
    case True{}:
      {==}
    case False{}:
      {==}

def status.lack.go(+b_boot: Cd.Body, +b_turn: Cd.Body, +rs: List<&2, Nt.Fun>, +none: Bool,
  eb: {Body.fn(b_boot) == Lk.Fn.boot() : Nt.Fn},
  et: {Body.fn(b_turn) == Lk.Fn.turn() : Nt.Fn},
  hboot_ok: {Rto.BodyRtOkAt(128n, b_boot) == True{} : Bool},
  hturn_ok: {Rto.BodyRtOkAt(128n, b_turn) == True{} : Bool},
  +hr_of: {Nt.Fun.are_of(rs, Nt.Home.rt{}, 0n) == True{} : Bool},
  +hr_cnt: {List.length(&2, Nt.Fun, rs) == 127n : Nat},
  hr_ok: {Rto.FunsRtOkAt(128n, rs) == True{} : Bool}) ->
  {Lk.Bodies.lack(
    Con{b_boot, Con{b_turn, Ls.Funs.bodies(rs, [Cd.Fun.body(Status.start(none))])}},
    Lk.Places.of(Con{b_boot, Con{b_turn, Ls.Funs.bodies(rs, [Cd.Fun.body(Status.start(none))])}}, 5, Nm.Trie.empty{})) == False{} : Bool}:
  +b_st = Cd.Fun.body(Status.start(none))
  +est : {Body.fn(b_st) == Nt.Fn.rt{127n} : Nt.Fn} = fun.body.fn(Status.start(none))
  +bs = Ls.Funs.bodies(rs, [b_st])
  +all : List<&2, Cd.Body> = Con{b_boot, Con{b_turn, bs}}
  +pt = StatusPt(b_boot, b_turn, rs, b_st)
  +sp : StatusPtOk(b_boot, b_turn, rs, b_st) = (eb, (et, (est, (hr_of, hr_cnt))))
  +hst_lack : {Lk.Bodies.lack([b_st], pt) == False{} : Bool} =
    bodies.lack.con(b_st, Nil{}, pt, body.rt_ok.lack(b_st, b_boot, b_turn, rs, b_st, start.rt_ok(none), sp), {==})
  +hbs_lack : {Lk.Bodies.lack(bs, pt) == False{} : Bool} =
    funs.rt_ok.lack(rs, [b_st], b_boot, b_turn, rs, b_st, hr_ok, hst_lack, sp)
  bodies.lack.con(b_boot, Con{b_turn, bs}, pt, body.rt_ok.lack(b_boot, b_boot, b_turn, rs, b_st, hboot_ok, sp),
    bodies.lack.con(b_turn, bs, pt, body.rt_ok.lack(b_turn, b_boot, b_turn, rs, b_st, hturn_ok, sp), hbs_lack))

# Assembly (abstracting pages so Boot.out never forces Bodies.top, and rs so Runtime.funs never unfolds)

def status.code.with_pages(+regs: List<&2, Nt.Wd>, +bs: List<&2, Cd.Body>, +most: U32, +lim: U32,
  htop: {Nat.is_le(Lk.Bodies.top(bs, 8n), U32.to_nat(Bool.pick(U32, U32.is_lt(most, 16777216), most, 16777215))) == True{} : Bool},
  hlack: @+p: U32 -> {Lk.Bodies.lack(
    Con{Cd.Out.body(Lk.Boot.out.of(regs, p), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), bs}},
    Lk.Places.of(Con{Cd.Out.body(Lk.Boot.out.of(regs, p), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), bs}}, 5, Nm.Trie.empty{})) == False{} : Bool},
  hlab: @+p: U32 -> {Lk.Labels.fit(Lk.Labels.of(
    Con{Cd.Out.body(Lk.Boot.out.of(regs, p), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), bs}},
    Lk.Labels.new())) == True{} : Bool},
  hdis: @+p: U32 -> {Lk.Places.distinct(
    Con{Cd.Out.body(Lk.Boot.out.of(regs, p), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), bs}},
    Nm.Trie.empty{}) == True{} : Bool},
  hlen: @+p: U32 -> {Nat.is_le(Nat.add(Bodies.len(
    Con{Cd.Out.body(Lk.Boot.out.of(regs, p), Lk.Fn.boot(), 0n), Con{Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), bs}}), 5n), U32.to_nat(lim)) == True{} : Bool}) ->
  Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with(regs, bs, most, lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>:
  +p = Lk.Frames.pages(U32.from_nat(Lk.Bodies.top(bs, 8n)))
  program.code.gen(regs, bs, most, lim, htop, hlack(p), hlab(p), hdis(p), hlen(p))

def status.code.go(+r0: Nat, +r1: Nat, +r2: Nat, +r3: Nat, +r4: Nat, +r5: Nat, +r6: Nat, +rs: List<&2, Nt.Fun>, +none: Bool,
  hr_top: {Nat.is_le(Lk.Bodies.top(Ls.Funs.bodies(rs, Nil{}), 0n), 328n) == True{} : Bool},
  +hr_len: {Nat.is_le(Rln.Bodies.len(Ls.Funs.bodies(rs, Nil{})), 50000n) == True{} : Bool},
  +hr_lab: {Nat.is_le(Rl.Bodies.labs(Ls.Funs.bodies(rs, Nil{})), 2000n) == True{} : Bool},
  +hr_of: {Nt.Fun.are_of(rs, Nt.Home.rt{}, 0n) == True{} : Bool},
  +hr_cnt: {List.length(&2, Nt.Fun, rs) == 127n : Nat},
  +hr_ok: {Rto.FunsRtOkAt(128n, rs) == True{} : Bool}) ->
  Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with(Regs8(r0, r1, r2, r3, r4, r5, r6), Ls.Funs.bodies(rs, [Cd.Fun.body(Status.start(none))]), Sb.Locals.few(), Lk.Code.limit()) == Some{ws} : Maybe<&2, List<&2, U32>>}>:
  +regs = Regs8(r0, r1, r2, r3, r4, r5, r6)
  +b_st = Cd.Fun.body(Status.start(none))
  +bs = Ls.Funs.bodies(rs, [b_st])
  status.code.with_pages(regs, bs, Sb.Locals.few(), Lk.Code.limit(),
    status.top.le(rs, none, hr_top),
    +p => status.lack.go(Cd.Out.body(Lk.Boot.out.of(regs, p), Lk.Fn.boot(), 0n), Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), rs, none,
      out.body.fn(Lk.Boot.out.of(regs, p), Lk.Fn.boot(), 0n), out.body.fn(Lk.Turn.out(), Lk.Fn.turn(), 0n),
      boot.rt_ok(r0, r1, r2, r3, r4, r5, r6, p), turn.rt_ok(), hr_of, hr_cnt, hr_ok),
    +p => status.lab.go(Cd.Out.body(Lk.Boot.out.of(regs, p), Lk.Fn.boot(), 0n), Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), rs, none,
      boot.labs.eq(r0, r1, r2, r3, r4, r5, r6, p), turn.labs.eq(), hr_lab),
    +p => status.distinct.go(Cd.Out.body(Lk.Boot.out.of(regs, p), Lk.Fn.boot(), 0n), Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), rs, b_st,
      out.body.fn(Lk.Boot.out.of(regs, p), Lk.Fn.boot(), 0n), out.body.fn(Lk.Turn.out(), Lk.Fn.turn(), 0n),
      fun.body.fn(Status.start(none)), hr_of, hr_cnt),
    +p => status.len.le(Cd.Out.body(Lk.Boot.out.of(regs, p), Lk.Fn.boot(), 0n), Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n), rs, none,
      boot.len.le(r0, r1, r2, r3, r4, r5, r6, p), turn.len.le(), hr_len))

def sb.start.eq(+none: Bool) ->
  {Sb.Funs.bodies([Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{Ss.Status.word(none)}}}], Nil{}) ==
   [Cd.Fun.body(Status.start(none))] : List<&2, Cd.Body>}:
  {==}

def status.bodies.ls.of(+rs: List<&2, Nt.Fun>, +none: Bool) ->
  {Sb.Funs.bodies(rs, Sb.Funs.bodies([Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{Ss.Status.word(none)}}}], Nil{})) ==
   Ls.Funs.bodies(rs, [Cd.Fun.body(Status.start(none))]) : List<&2, Cd.Body>}:
  Equal.trans(List<&2, Cd.Body>,
    Sb.Funs.bodies(rs, Sb.Funs.bodies([Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{Ss.Status.word(none)}}}], Nil{})),
    Sb.Funs.bodies(rs, [Cd.Fun.body(Status.start(none))]),
    Ls.Funs.bodies(rs, [Cd.Fun.body(Status.start(none))]),
    Equal.cong(List<&2, Cd.Body>, List<&2, Cd.Body>, r => Sb.Funs.bodies(rs, r),
      Sb.Funs.bodies([Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{Ss.Status.word(none)}}}], Nil{}),
      [Cd.Fun.body(Status.start(none))], sb.start.eq(none)),
    Equal.sym(List<&2, Cd.Body>,
      Ls.Funs.bodies(rs, [Cd.Fun.body(Status.start(none))]),
      Sb.Funs.bodies(rs, [Cd.Fun.body(Status.start(none))]),
      funs.bodies.same(rs, [Cd.Fun.body(Status.start(none))])))

def status.code.rs(+r0: Nat, +r1: Nat, +r2: Nat, +r3: Nat, +r4: Nat, +r5: Nat, +r6: Nat, +rs: List<&2, Nt.Fun>, +none: Bool,
  hr_top: {Nat.is_le(Lk.Bodies.top(Ls.Funs.bodies(rs, Nil{}), 0n), 328n) == True{} : Bool},
  +hr_len: {Nat.is_le(Rln.Bodies.len(Ls.Funs.bodies(rs, Nil{})), 50000n) == True{} : Bool},
  +hr_lab: {Nat.is_le(Rl.Bodies.labs(Ls.Funs.bodies(rs, Nil{})), 2000n) == True{} : Bool},
  +hr_of: {Nt.Fun.are_of(rs, Nt.Home.rt{}, 0n) == True{} : Bool},
  +hr_cnt: {List.length(&2, Nt.Fun, rs) == 127n : Nat},
  +hr_ok: {Rto.FunsRtOkAt(128n, rs) == True{} : Bool}) ->
  Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with(Regs8(r0, r1, r2, r3, r4, r5, r6),
    Sb.Funs.bodies(rs, Sb.Funs.bodies([Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{Ss.Status.word(none)}}}], Nil{})),
    Sb.Locals.few(), Lk.Code.limit()) == Some{ws} : Maybe<&2, List<&2, U32>>}>:
  %Equal.sym(List<&2, Cd.Body>,
    Sb.Funs.bodies(rs, Sb.Funs.bodies([Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{Ss.Status.word(none)}}}], Nil{})),
    Ls.Funs.bodies(rs, [Cd.Fun.body(Status.start(none))]), status.bodies.ls.of(rs, none)) :
    Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with(Regs8(r0, r1, r2, r3, r4, r5, r6), _, Sb.Locals.few(), Lk.Code.limit()) == Some{ws} : Maybe<&2, List<&2, U32>>}>
  status.code.go(r0, r1, r2, r3, r4, r5, r6, rs, none, hr_top, hr_len, hr_lab, hr_of, hr_cnt, hr_ok)

def with.adr.go(+w: Nt.Wd, s: Sigma<&2, &2, Nat, r => {w == Nt.Wd.adr{r} : Nt.Wd}>, -P: Type,
  k: @r: Nat -> {w == Nt.Wd.adr{r} : Nt.Wd} -> P) -> P:
  (r, e) = s
  k(r, e)

def with.adr(+w: Nt.Wd, h: {Wd.is_adr(w) == True{} : Bool}, -P: Type,
  k: @r: Nat -> {w == Nt.Wd.adr{r} : Nt.Wd} -> P) -> P:
  with.adr.go(w, wd.adr.of(w, h), P, k)

def status.code.step(+w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +w7: Nt.Wd,
  +lim: U32, +rs: List<&2, Nt.Fun>, +none: Bool,
  elim: {lim == Lk.Code.limit() : U32},
  hr_top: {Nat.is_le(Lk.Bodies.top(Ls.Funs.bodies(rs, Nil{}), 0n), 328n) == True{} : Bool},
  +hr_len: {Nat.is_le(Rln.Bodies.len(Ls.Funs.bodies(rs, Nil{})), 50000n) == True{} : Bool},
  +hr_lab: {Nat.is_le(Rl.Bodies.labs(Ls.Funs.bodies(rs, Nil{})), 2000n) == True{} : Bool},
  +hr_of: {Nt.Fun.are_of(rs, Nt.Home.rt{}, 0n) == True{} : Bool},
  +hr_cnt: {List.length(&2, Nt.Fun, rs) == 127n : Nat},
  +hr_ok: {Rto.FunsRtOkAt(128n, rs) == True{} : Bool},
  h0: {Wd.is_adr(w0) == True{} : Bool}, h1: {Wd.is_adr(w1) == True{} : Bool}, h2: {Wd.is_adr(w2) == True{} : Bool},
  h3: {Wd.is_adr(w3) == True{} : Bool}, h4: {Wd.is_adr(w4) == True{} : Bool}, h5: {Wd.is_adr(w5) == True{} : Bool},
  h6: {Wd.is_adr(w6) == True{} : Bool}, h7: {Wd.is_nil(w7) == True{} : Bool}) ->
  Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with([w0, w1, w2, w3, w4, w5, w6, w7],
    Sb.Funs.bodies(rs, Sb.Funs.bodies([Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{Ss.Status.word(none)}}}], Nil{})),
    Sb.Locals.few(), lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>:
  +bs = Sb.Funs.bodies(rs, Sb.Funs.bodies([Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{Ss.Status.word(none)}}}], Nil{}))
  Goal = Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with([w0, w1, w2, w3, w4, w5, w6, w7], bs, Sb.Locals.few(), lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>
  with.adr(w0, h0, Goal, +r0 => e0 =>
    with.adr(w1, h1, Goal, +r1 => e1 =>
      with.adr(w2, h2, Goal, +r2 => e2 =>
        with.adr(w3, h3, Goal, +r3 => e3 =>
          with.adr(w4, h4, Goal, +r4 => e4 =>
            with.adr(w5, h5, Goal, +r5 => e5 =>
              with.adr(w6, h6, Goal, +r6 => e6 =>
                (%Equal.sym(List<&2, Nt.Wd>, [w0, w1, w2, w3, w4, w5, w6, w7], Regs8(r0, r1, r2, r3, r4, r5, r6),
                  con.eq(Nt.Wd, w0, Nt.Wd.adr{r0}, [w1, w2, w3, w4, w5, w6, w7], [Nt.Wd.adr{r1}, Nt.Wd.adr{r2}, Nt.Wd.adr{r3}, Nt.Wd.adr{r4}, Nt.Wd.adr{r5}, Nt.Wd.adr{r6}, Nt.Wd.nil{}], e0,
                    con.eq(Nt.Wd, w1, Nt.Wd.adr{r1}, [w2, w3, w4, w5, w6, w7], [Nt.Wd.adr{r2}, Nt.Wd.adr{r3}, Nt.Wd.adr{r4}, Nt.Wd.adr{r5}, Nt.Wd.adr{r6}, Nt.Wd.nil{}], e1,
                      con.eq(Nt.Wd, w2, Nt.Wd.adr{r2}, [w3, w4, w5, w6, w7], [Nt.Wd.adr{r3}, Nt.Wd.adr{r4}, Nt.Wd.adr{r5}, Nt.Wd.adr{r6}, Nt.Wd.nil{}], e2,
                        con.eq(Nt.Wd, w3, Nt.Wd.adr{r3}, [w4, w5, w6, w7], [Nt.Wd.adr{r4}, Nt.Wd.adr{r5}, Nt.Wd.adr{r6}, Nt.Wd.nil{}], e3,
                          con.eq(Nt.Wd, w4, Nt.Wd.adr{r4}, [w5, w6, w7], [Nt.Wd.adr{r5}, Nt.Wd.adr{r6}, Nt.Wd.nil{}], e4,
                            con.eq(Nt.Wd, w5, Nt.Wd.adr{r5}, [w6, w7], [Nt.Wd.adr{r6}, Nt.Wd.nil{}], e5,
                              con.eq(Nt.Wd, w6, Nt.Wd.adr{r6}, [w7], [Nt.Wd.nil{}], e6,
                                con.eq(Nt.Wd, w7, Nt.Wd.nil{}, Nil{}, Nil{}, wd.nil.of(w7, h7), {==}))))))))) :
                  Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with(_, bs, Sb.Locals.few(), lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>;
                 %Equal.sym(U32, lim, Lk.Code.limit(), elim) :
                  Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with(Regs8(r0, r1, r2, r3, r4, r5, r6), bs, Sb.Locals.few(), _) == Some{ws} : Maybe<&2, List<&2, U32>>}>;
                 status.code.rs(r0, r1, r2, r3, r4, r5, r6, rs, none, hr_top, hr_len, hr_lab, hr_of, hr_cnt, hr_ok)))))))))

def status.code.regs(xs: List<&2, Nt.Wd>, +lim: U32, +rs: List<&2, Nt.Fun>, +none: Bool,
  +h: {Regs.ok(xs) == True{} : Bool}, elim: {lim == Lk.Code.limit() : U32},
  hr_top: {Nat.is_le(Lk.Bodies.top(Ls.Funs.bodies(rs, Nil{}), 0n), 328n) == True{} : Bool},
  +hr_len: {Nat.is_le(Rln.Bodies.len(Ls.Funs.bodies(rs, Nil{})), 50000n) == True{} : Bool},
  +hr_lab: {Nat.is_le(Rl.Bodies.labs(Ls.Funs.bodies(rs, Nil{})), 2000n) == True{} : Bool},
  +hr_of: {Nt.Fun.are_of(rs, Nt.Home.rt{}, 0n) == True{} : Bool},
  +hr_cnt: {List.length(&2, Nt.Fun, rs) == 127n : Nat},
  +hr_ok: {Rto.FunsRtOkAt(128n, rs) == True{} : Bool}) ->
  Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with(xs,
    Sb.Funs.bodies(rs, Sb.Funs.bodies([Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{Ss.Status.word(none)}}}], Nil{})),
    Sb.Locals.few(), lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>:
  match xs:
    case Nil{}:
      K.ff(Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with(Nil{}, Sb.Funs.bodies(rs, Sb.Funs.bodies([Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{Ss.Status.word(none)}}}], Nil{})), Sb.Locals.few(), lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>, h)
    case Con{w0, Nil{}}:
      K.ff(Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with([w0], Sb.Funs.bodies(rs, Sb.Funs.bodies([Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{Ss.Status.word(none)}}}], Nil{})), Sb.Locals.few(), lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>, h)
    case Con{w0, Con{w1, Nil{}}}:
      K.ff(Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with([w0, w1], Sb.Funs.bodies(rs, Sb.Funs.bodies([Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{Ss.Status.word(none)}}}], Nil{})), Sb.Locals.few(), lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>, h)
    case Con{w0, Con{w1, Con{w2, Nil{}}}}:
      K.ff(Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with([w0, w1, w2], Sb.Funs.bodies(rs, Sb.Funs.bodies([Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{Ss.Status.word(none)}}}], Nil{})), Sb.Locals.few(), lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>, h)
    case Con{w0, Con{w1, Con{w2, Con{w3, Nil{}}}}}:
      K.ff(Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with([w0, w1, w2, w3], Sb.Funs.bodies(rs, Sb.Funs.bodies([Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{Ss.Status.word(none)}}}], Nil{})), Sb.Locals.few(), lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>, h)
    case Con{w0, Con{w1, Con{w2, Con{w3, Con{w4, Nil{}}}}}}:
      K.ff(Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with([w0, w1, w2, w3, w4], Sb.Funs.bodies(rs, Sb.Funs.bodies([Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{Ss.Status.word(none)}}}], Nil{})), Sb.Locals.few(), lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>, h)
    case Con{w0, Con{w1, Con{w2, Con{w3, Con{w4, Con{w5, Nil{}}}}}}}:
      K.ff(Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with([w0, w1, w2, w3, w4, w5], Sb.Funs.bodies(rs, Sb.Funs.bodies([Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{Ss.Status.word(none)}}}], Nil{})), Sb.Locals.few(), lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>, h)
    case Con{w0, Con{w1, Con{w2, Con{w3, Con{w4, Con{w5, Con{w6, Nil{}}}}}}}}:
      K.ff(Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with([w0, w1, w2, w3, w4, w5, w6], Sb.Funs.bodies(rs, Sb.Funs.bodies([Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{Ss.Status.word(none)}}}], Nil{})), Sb.Locals.few(), lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>, h)
    case Con{+w0, Con{+w1, Con{+w2, Con{+w3, Con{+w4, Con{+w5, Con{+w6, Con{+w7, Nil{}}}}}}}}}:
      +p1 = K.and.r(Wd.is_adr(w0), Bool.and(Wd.is_adr(w1), Bool.and(Wd.is_adr(w2), Bool.and(Wd.is_adr(w3), Bool.and(Wd.is_adr(w4), Bool.and(Wd.is_adr(w5), Bool.and(Wd.is_adr(w6), Wd.is_nil(w7))))))), h)
      +p2 = K.and.r(Wd.is_adr(w1), Bool.and(Wd.is_adr(w2), Bool.and(Wd.is_adr(w3), Bool.and(Wd.is_adr(w4), Bool.and(Wd.is_adr(w5), Bool.and(Wd.is_adr(w6), Wd.is_nil(w7)))))), p1)
      +p3 = K.and.r(Wd.is_adr(w2), Bool.and(Wd.is_adr(w3), Bool.and(Wd.is_adr(w4), Bool.and(Wd.is_adr(w5), Bool.and(Wd.is_adr(w6), Wd.is_nil(w7))))), p2)
      +p4 = K.and.r(Wd.is_adr(w3), Bool.and(Wd.is_adr(w4), Bool.and(Wd.is_adr(w5), Bool.and(Wd.is_adr(w6), Wd.is_nil(w7)))), p3)
      +p5 = K.and.r(Wd.is_adr(w4), Bool.and(Wd.is_adr(w5), Bool.and(Wd.is_adr(w6), Wd.is_nil(w7))), p4)
      +p6 = K.and.r(Wd.is_adr(w5), Bool.and(Wd.is_adr(w6), Wd.is_nil(w7)), p5)
      status.code.step(w0, w1, w2, w3, w4, w5, w6, w7, lim, rs, none, elim, hr_top, hr_len, hr_lab, hr_of, hr_cnt, hr_ok,
        K.and.l(Wd.is_adr(w0), Bool.and(Wd.is_adr(w1), Bool.and(Wd.is_adr(w2), Bool.and(Wd.is_adr(w3), Bool.and(Wd.is_adr(w4), Bool.and(Wd.is_adr(w5), Bool.and(Wd.is_adr(w6), Wd.is_nil(w7))))))), h),
        K.and.l(Wd.is_adr(w1), Bool.and(Wd.is_adr(w2), Bool.and(Wd.is_adr(w3), Bool.and(Wd.is_adr(w4), Bool.and(Wd.is_adr(w5), Bool.and(Wd.is_adr(w6), Wd.is_nil(w7)))))), p1),
        K.and.l(Wd.is_adr(w2), Bool.and(Wd.is_adr(w3), Bool.and(Wd.is_adr(w4), Bool.and(Wd.is_adr(w5), Bool.and(Wd.is_adr(w6), Wd.is_nil(w7))))), p2),
        K.and.l(Wd.is_adr(w3), Bool.and(Wd.is_adr(w4), Bool.and(Wd.is_adr(w5), Bool.and(Wd.is_adr(w6), Wd.is_nil(w7)))), p3),
        K.and.l(Wd.is_adr(w4), Bool.and(Wd.is_adr(w5), Bool.and(Wd.is_adr(w6), Wd.is_nil(w7))), p4),
        K.and.l(Wd.is_adr(w5), Bool.and(Wd.is_adr(w6), Wd.is_nil(w7)), p5),
        K.and.l(Wd.is_adr(w6), Wd.is_nil(w7), p6),
        K.and.r(Wd.is_adr(w6), Wd.is_nil(w7), p6))
    case Con{w0, Con{w1, Con{w2, Con{w3, Con{w4, Con{w5, Con{w6, Con{w7, Con{w8, rest}}}}}}}}}:
      K.ff(Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with(Con{w0, Con{w1, Con{w2, Con{w3, Con{w4, Con{w5, Con{w6, Con{w7, Con{w8, rest}}}}}}}}}, Sb.Funs.bodies(rs, Sb.Funs.bodies([Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{Ss.Status.word(none)}}}], Nil{})), Sb.Locals.few(), lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>, h)

def box.regs.ok(b: Lk.Box) -> {Regs.ok(Lk.Box.regs(b)) == True{} : Bool}:
  match b:
    case Lk.Box{}:
      {==}

def box.lim.eq(b: Lk.Box) -> {Lk.Box.limit(b) == Lk.Code.limit() : U32}:
  match b:
    case Lk.Box{}:
      {==}

def program.code.in.eq(b: Lk.Box, +regs: List<&2, Nt.Wd>, +bs: List<&2, Cd.Body>, +most: U32, +lim: U32) ->
  {Lk.Program.code.in(b, regs, bs, most, lim) == Lk.Program.code.with(regs, bs, most, lim) : Maybe<&2, List<&2, U32>>}:
  match b:
    case Lk.Box{}:
      {==}

def program.code.box.def(+b: Lk.Box, +bs: List<&2, Cd.Body>, +most: U32) ->
  {Lk.Program.code.box(b, bs, most) == Lk.Program.code.with(Lk.Box.regs(b), bs, most, Lk.Box.limit(b)) : Maybe<&2, List<&2, U32>>}:
  program.code.in.eq(b, Lk.Box.regs(b), bs, most, Lk.Box.limit(b))

def status.code.box.rs(+b: Lk.Box, +rs: List<&2, Nt.Fun>, +none: Bool,
  hr_top: {Nat.is_le(Lk.Bodies.top(Ls.Funs.bodies(rs, Nil{}), 0n), 328n) == True{} : Bool},
  +hr_len: {Nat.is_le(Rln.Bodies.len(Ls.Funs.bodies(rs, Nil{})), 50000n) == True{} : Bool},
  +hr_lab: {Nat.is_le(Rl.Bodies.labs(Ls.Funs.bodies(rs, Nil{})), 2000n) == True{} : Bool},
  +hr_of: {Nt.Fun.are_of(rs, Nt.Home.rt{}, 0n) == True{} : Bool},
  +hr_cnt: {List.length(&2, Nt.Fun, rs) == 127n : Nat},
  +hr_ok: {Rto.FunsRtOkAt(128n, rs) == True{} : Bool}) ->
  Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.box(b,
    Sb.Funs.bodies(rs, Sb.Funs.bodies([Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{Ss.Status.word(none)}}}], Nil{})),
    Sb.Locals.few()) == Some{ws} : Maybe<&2, List<&2, U32>>}>:
  +bs = Sb.Funs.bodies(rs, Sb.Funs.bodies([Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{Ss.Status.word(none)}}}], Nil{}))
  %Equal.sym(Maybe<&2, List<&2, U32>>,
    Lk.Program.code.box(b, bs, Sb.Locals.few()),
    Lk.Program.code.with(Lk.Box.regs(b), bs, Sb.Locals.few(), Lk.Box.limit(b)),
    program.code.box.def(b, bs, Sb.Locals.few())) :
    Sigma<&2, &2, List<&2, U32>, ws => {_ == Some{ws} : Maybe<&2, List<&2, U32>>}>
  status.code.regs(Lk.Box.regs(b), Lk.Box.limit(b), rs, none, box.regs.ok(b), box.lim.eq(b), hr_top, hr_len, hr_lab, hr_of, hr_cnt, hr_ok)

def status.bytes.at(+b: Lk.Box, +y: Rt.Layout, +none: Bool) ->
  {Ls.Bodies.bytes.of(b, Ls.Source.bodies(Rp.Source{Rt.Runtime.funs.of(y), [Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{Ss.Status.word(none)}}}], Nil{}}), Sb.Locals.few()) == Some{Sb.Status.bytes.of(b, Rt.Runtime.funs.of(y), Ss.Status.word(none))} : Maybe<&2, List<&2, Word(8n)>>}:
  status.bytes.for(b, Rt.Runtime.funs.of(y), none,
    status.code.box.rs(b, Rt.Runtime.funs.of(y), none,
      Rto.rt.top.le(y), Rln.rt.len.le(y), Rl.rt.labs.le(y), rt.are_of(y), rt.cnt(y), Rto.rt.ok.status(y)))

# FACT: Status.source(none) compiles and links to Status.bytes.of(Lk.Box{}, Rt.Runtime.funs(), Status.word(none))
def status.source(+none: Bool) ->
  {Rp.Source{Rt.Runtime.funs(), [Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{Ss.Status.word(none)}}}], Nil{}} == Ss.Status.source(none) : Rp.Source}:
  Se.source.same(Rp.Source{Rt.Runtime.funs(), [Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{Ss.Status.word(none)}}}], Nil{}}, Ss.Status.source(none), ({==}, ({==}, {==})))

def source.bytes.def(+c: Rp.Source, +most: U32) ->
  {Ls.Source.bytes(c, most) == Ls.Bodies.bytes.of(Lk.Box{}, Ls.Source.bodies(c), most) : Maybe<&2, List<&2, Word(8n)>>}:
  {==}

def status.bytes.eq(+none: Bool) ->
  {Ls.Source.bytes(Ss.Status.source(none), Sb.Locals.few()) == Some{Sb.Status.bytes.of(Lk.Box{}, Rt.Runtime.funs(), Ss.Status.word(none))} : Maybe<&2, List<&2, Word(8n)>>}:
  %status.source(none) : {Ls.Source.bytes(_, Sb.Locals.few()) == Some{Sb.Status.bytes.of(Lk.Box{}, Rt.Runtime.funs(), Ss.Status.word(none))} : Maybe<&2, List<&2, Word(8n)>>}
  %Equal.sym(Maybe<&2, List<&2, Word(8n)>>,
    Ls.Source.bytes(Rp.Source{Rt.Runtime.funs(), [Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{Ss.Status.word(none)}}}], Nil{}}, Sb.Locals.few()),
    Ls.Bodies.bytes.of(Lk.Box{}, Ls.Source.bodies(Rp.Source{Rt.Runtime.funs(), [Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{Ss.Status.word(none)}}}], Nil{}}), Sb.Locals.few()),
    source.bytes.def(Rp.Source{Rt.Runtime.funs(), [Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{Ss.Status.word(none)}}}], Nil{}}, Sb.Locals.few())) :
    {_ == Some{Sb.Status.bytes.of(Lk.Box{}, Rt.Runtime.funs(), Ss.Status.word(none))} : Maybe<&2, List<&2, Word(8n)>>}
  status.bytes.subst(Lk.Box{}, Rt.Runtime.funs(), Rt.Runtime.funs.of(Rt.Layout.main()), none, Se.runtime.eq(), status.bytes.at(Lk.Box{}, Rt.Layout.main(), none))

def Spb.program.status(none):
  status.bytes.eq(none)
