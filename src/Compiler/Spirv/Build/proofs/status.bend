# SPIR-V Build: the program that ends at once with a status
# ==========================================================
#
# Proves that Status.source(none) compiles and links to Status.bytes(Status.word(none)),
# abstracting Rt.Layout.main() as a variable so no checker evaluates large runtime addresses.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../Names/impl.bend as Nm
import ../../../Native/impl.bend as Nt
import ../../../Runtime/impl.bend as Rt
import ../../../Runtime/program.bend as Rp
import ../../../Select/proofs/spec.bend as Ss
import ../../../Select/proofs/source.bend as Se
import ../../Machine/impl.bend as Ma
import ../../Code/impl.bend as Cd
import ../../Link/impl.bend as Lk
import ../../Link/spec.bend as Ls
import ../impl.bend as Sb
import ../program.bend as Spb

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

def Status.bodies.of(+y: Rt.Layout, none: Bool) -> List<&2, Cd.Body>:
  Sb.Funs.bodies(Rt.Runtime.funs.of(y), Sb.Funs.bodies([Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{Ss.Status.word(none)}}}], Nil{}))

def status.top.fits(+y: Rt.Layout, none: Bool) -> {N.fits(32n, Lk.Bodies.top(Status.bodies.of(y, none), 8n)) == True{} : Bool}:
  match none:
    case True{}:
      {==}
    case False{}:
      {==}

def status.top.u32(+y: Rt.Layout, none: Bool) -> {U32.is_le(U32.from_nat(Lk.Bodies.top(Status.bodies.of(y, none), 8n)), Sb.Locals.few()) == True{} : Bool}:
  match none:
    case True{}:
      {==}
    case False{}:
      {==}

def status.lack.of(+r0: Nat, +r1: Nat, +r2: Nat, +r3: Nat, +r4: Nat, +r5: Nat, +r6: Nat, +y: Rt.Layout, none: Bool) ->
  {Lk.Bodies.lack(All(Regs8(r0, r1, r2, r3, r4, r5, r6), Status.bodies.of(y, none)), Lk.Places.of(All(Regs8(r0, r1, r2, r3, r4, r5, r6), Status.bodies.of(y, none)), 5, Nm.Trie.empty{})) == False{} : Bool}:
  match none:
    case True{}:
      {==}
    case False{}:
      {==}

def status.lab.of(+r0: Nat, +r1: Nat, +r2: Nat, +r3: Nat, +r4: Nat, +r5: Nat, +r6: Nat, +y: Rt.Layout, none: Bool) ->
  {Lk.Labels.fit(Lk.Labels.of(All(Regs8(r0, r1, r2, r3, r4, r5, r6), Status.bodies.of(y, none)), Lk.Labels.new())) == True{} : Bool}:
  match none:
    case True{}:
      {==}
    case False{}:
      {==}

def status.distinct.of(+r0: Nat, +r1: Nat, +r2: Nat, +r3: Nat, +r4: Nat, +r5: Nat, +r6: Nat, +y: Rt.Layout, none: Bool) ->
  {Lk.Places.distinct(All(Regs8(r0, r1, r2, r3, r4, r5, r6), Status.bodies.of(y, none)), Nm.Trie.empty{}) == True{} : Bool}:
  match none:
    case True{}:
      {==}
    case False{}:
      {==}

def status.len.fits(+r0: Nat, +r1: Nat, +r2: Nat, +r3: Nat, +r4: Nat, +r5: Nat, +r6: Nat, +y: Rt.Layout, none: Bool) ->
  {N.fits(32n, Nat.add(Bodies.len(All(Regs8(r0, r1, r2, r3, r4, r5, r6), Status.bodies.of(y, none))), 5n)) == True{} : Bool}:
  match none:
    case True{}:
      {==}
    case False{}:
      {==}

def status.len.u32(+r0: Nat, +r1: Nat, +r2: Nat, +r3: Nat, +r4: Nat, +r5: Nat, +r6: Nat, +y: Rt.Layout, none: Bool) ->
  {U32.is_le(U32.from_nat(Nat.add(Bodies.len(All(Regs8(r0, r1, r2, r3, r4, r5, r6), Status.bodies.of(y, none))), 5n)), Lk.Code.limit()) == True{} : Bool}:
  match none:
    case True{}:
      {==}
    case False{}:
      {==}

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

def status.code.lim(+r0: Nat, +r1: Nat, +r2: Nat, +r3: Nat, +r4: Nat, +r5: Nat, +r6: Nat, +y: Rt.Layout, +none: Bool, +most: U32, +lim: U32,
  htop: {U32.is_le(U32.from_nat(Lk.Bodies.top(Status.bodies.of(y, none), 8n)), Bool.pick(U32, U32.is_lt(most, 16777216), most, 16777215)) == True{} : Bool},
  hlen: {U32.is_le(U32.from_nat(Nat.add(Bodies.len(All(Regs8(r0, r1, r2, r3, r4, r5, r6), Status.bodies.of(y, none))), 5n)), lim) == True{} : Bool}) ->
  Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with(Regs8(r0, r1, r2, r3, r4, r5, r6), Status.bodies.of(y, none), most, lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>:
  +regs = Regs8(r0, r1, r2, r3, r4, r5, r6)
  +bs = Status.bodies.of(y, none)
  +cap = Bool.pick(U32, U32.is_lt(most, 16777216), most, 16777215)
  program.code.gen(regs, bs, most, lim,
    nat.le.u32(Lk.Bodies.top(bs, 8n), cap, status.top.fits(y, none), htop),
    status.lack.of(r0, r1, r2, r3, r4, r5, r6, y, none),
    status.lab.of(r0, r1, r2, r3, r4, r5, r6, y, none),
    status.distinct.of(r0, r1, r2, r3, r4, r5, r6, y, none),
    nat.le.u32(Nat.add(Bodies.len(All(regs, bs)), 5n), lim, status.len.fits(r0, r1, r2, r3, r4, r5, r6, y, none), hlen))

def with.adr.go(+w: Nt.Wd, s: Sigma<&2, &2, Nat, r => {w == Nt.Wd.adr{r} : Nt.Wd}>, -P: Type,
  k: @r: Nat -> {w == Nt.Wd.adr{r} : Nt.Wd} -> P) -> P:
  (r, e) = s
  k(r, e)

def with.adr(+w: Nt.Wd, h: {Wd.is_adr(w) == True{} : Bool}, -P: Type,
  k: @r: Nat -> {w == Nt.Wd.adr{r} : Nt.Wd} -> P) -> P:
  with.adr.go(w, wd.adr.of(w, h), P, k)

def status.code.step(+w0: Nt.Wd, +w1: Nt.Wd, +w2: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +w7: Nt.Wd,
  +lim: U32, +y: Rt.Layout, +none: Bool,
  elim: {lim == Lk.Code.limit() : U32},
  h0: {Wd.is_adr(w0) == True{} : Bool}, h1: {Wd.is_adr(w1) == True{} : Bool}, h2: {Wd.is_adr(w2) == True{} : Bool},
  h3: {Wd.is_adr(w3) == True{} : Bool}, h4: {Wd.is_adr(w4) == True{} : Bool}, h5: {Wd.is_adr(w5) == True{} : Bool},
  h6: {Wd.is_adr(w6) == True{} : Bool}, h7: {Wd.is_nil(w7) == True{} : Bool}) ->
  Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with([w0, w1, w2, w3, w4, w5, w6, w7], Status.bodies.of(y, none), Sb.Locals.few(), lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>:
  Goal = Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with([w0, w1, w2, w3, w4, w5, w6, w7], Status.bodies.of(y, none), Sb.Locals.few(), lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>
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
                  Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with(_, Status.bodies.of(y, none), Sb.Locals.few(), lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>;
                 %Equal.sym(U32, lim, Lk.Code.limit(), elim) :
                  Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with(Regs8(r0, r1, r2, r3, r4, r5, r6), Status.bodies.of(y, none), Sb.Locals.few(), _) == Some{ws} : Maybe<&2, List<&2, U32>>}>;
                 status.code.lim(r0, r1, r2, r3, r4, r5, r6, y, none, Sb.Locals.few(), Lk.Code.limit(),
                   status.top.u32(y, none), status.len.u32(r0, r1, r2, r3, r4, r5, r6, y, none))))))))))

def status.code.regs(xs: List<&2, Nt.Wd>, +lim: U32, +y: Rt.Layout, +none: Bool,
  +h: {Regs.ok(xs) == True{} : Bool}, elim: {lim == Lk.Code.limit() : U32}) ->
  Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with(xs, Status.bodies.of(y, none), Sb.Locals.few(), lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>:
  match xs:
    case Nil{}:
      K.ff(Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with(Nil{}, Status.bodies.of(y, none), Sb.Locals.few(), lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>, h)
    case Con{w0, Nil{}}:
      K.ff(Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with([w0], Status.bodies.of(y, none), Sb.Locals.few(), lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>, h)
    case Con{w0, Con{w1, Nil{}}}:
      K.ff(Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with([w0, w1], Status.bodies.of(y, none), Sb.Locals.few(), lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>, h)
    case Con{w0, Con{w1, Con{w2, Nil{}}}}:
      K.ff(Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with([w0, w1, w2], Status.bodies.of(y, none), Sb.Locals.few(), lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>, h)
    case Con{w0, Con{w1, Con{w2, Con{w3, Nil{}}}}}:
      K.ff(Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with([w0, w1, w2, w3], Status.bodies.of(y, none), Sb.Locals.few(), lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>, h)
    case Con{w0, Con{w1, Con{w2, Con{w3, Con{w4, Nil{}}}}}}:
      K.ff(Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with([w0, w1, w2, w3, w4], Status.bodies.of(y, none), Sb.Locals.few(), lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>, h)
    case Con{w0, Con{w1, Con{w2, Con{w3, Con{w4, Con{w5, Nil{}}}}}}}:
      K.ff(Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with([w0, w1, w2, w3, w4, w5], Status.bodies.of(y, none), Sb.Locals.few(), lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>, h)
    case Con{w0, Con{w1, Con{w2, Con{w3, Con{w4, Con{w5, Con{w6, Nil{}}}}}}}}:
      K.ff(Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with([w0, w1, w2, w3, w4, w5, w6], Status.bodies.of(y, none), Sb.Locals.few(), lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>, h)
    case Con{+w0, Con{+w1, Con{+w2, Con{+w3, Con{+w4, Con{+w5, Con{+w6, Con{+w7, Nil{}}}}}}}}}:
      +p1 = K.and.r(Wd.is_adr(w0), Bool.and(Wd.is_adr(w1), Bool.and(Wd.is_adr(w2), Bool.and(Wd.is_adr(w3), Bool.and(Wd.is_adr(w4), Bool.and(Wd.is_adr(w5), Bool.and(Wd.is_adr(w6), Wd.is_nil(w7))))))), h)
      +p2 = K.and.r(Wd.is_adr(w1), Bool.and(Wd.is_adr(w2), Bool.and(Wd.is_adr(w3), Bool.and(Wd.is_adr(w4), Bool.and(Wd.is_adr(w5), Bool.and(Wd.is_adr(w6), Wd.is_nil(w7)))))), p1)
      +p3 = K.and.r(Wd.is_adr(w2), Bool.and(Wd.is_adr(w3), Bool.and(Wd.is_adr(w4), Bool.and(Wd.is_adr(w5), Bool.and(Wd.is_adr(w6), Wd.is_nil(w7))))), p2)
      +p4 = K.and.r(Wd.is_adr(w3), Bool.and(Wd.is_adr(w4), Bool.and(Wd.is_adr(w5), Bool.and(Wd.is_adr(w6), Wd.is_nil(w7)))), p3)
      +p5 = K.and.r(Wd.is_adr(w4), Bool.and(Wd.is_adr(w5), Bool.and(Wd.is_adr(w6), Wd.is_nil(w7))), p4)
      +p6 = K.and.r(Wd.is_adr(w5), Bool.and(Wd.is_adr(w6), Wd.is_nil(w7)), p5)
      status.code.step(w0, w1, w2, w3, w4, w5, w6, w7, lim, y, none, elim,
        K.and.l(Wd.is_adr(w0), Bool.and(Wd.is_adr(w1), Bool.and(Wd.is_adr(w2), Bool.and(Wd.is_adr(w3), Bool.and(Wd.is_adr(w4), Bool.and(Wd.is_adr(w5), Bool.and(Wd.is_adr(w6), Wd.is_nil(w7))))))), h),
        K.and.l(Wd.is_adr(w1), Bool.and(Wd.is_adr(w2), Bool.and(Wd.is_adr(w3), Bool.and(Wd.is_adr(w4), Bool.and(Wd.is_adr(w5), Bool.and(Wd.is_adr(w6), Wd.is_nil(w7)))))), p1),
        K.and.l(Wd.is_adr(w2), Bool.and(Wd.is_adr(w3), Bool.and(Wd.is_adr(w4), Bool.and(Wd.is_adr(w5), Bool.and(Wd.is_adr(w6), Wd.is_nil(w7))))), p2),
        K.and.l(Wd.is_adr(w3), Bool.and(Wd.is_adr(w4), Bool.and(Wd.is_adr(w5), Bool.and(Wd.is_adr(w6), Wd.is_nil(w7)))), p3),
        K.and.l(Wd.is_adr(w4), Bool.and(Wd.is_adr(w5), Bool.and(Wd.is_adr(w6), Wd.is_nil(w7))), p4),
        K.and.l(Wd.is_adr(w5), Bool.and(Wd.is_adr(w6), Wd.is_nil(w7)), p5),
        K.and.l(Wd.is_adr(w6), Wd.is_nil(w7), p6),
        K.and.r(Wd.is_adr(w6), Wd.is_nil(w7), p6))
    case Con{w0, Con{w1, Con{w2, Con{w3, Con{w4, Con{w5, Con{w6, Con{w7, Con{w8, rest}}}}}}}}}:
      K.ff(Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with(Con{w0, Con{w1, Con{w2, Con{w3, Con{w4, Con{w5, Con{w6, Con{w7, Con{w8, rest}}}}}}}}}, Status.bodies.of(y, none), Sb.Locals.few(), lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>, h)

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

def status.code.at(+b: Lk.Box, +y: Rt.Layout, +none: Bool) ->
  Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.box(b, Status.bodies.of(y, none), Sb.Locals.few()) == Some{ws} : Maybe<&2, List<&2, U32>>}>:
  %Equal.sym(Maybe<&2, List<&2, U32>>,
    Lk.Program.code.box(b, Status.bodies.of(y, none), Sb.Locals.few()),
    Lk.Program.code.with(Lk.Box.regs(b), Status.bodies.of(y, none), Sb.Locals.few(), Lk.Box.limit(b)),
    program.code.box.def(b, Status.bodies.of(y, none), Sb.Locals.few())) :
    Sigma<&2, &2, List<&2, U32>, ws => {_ == Some{ws} : Maybe<&2, List<&2, U32>>}>
  status.code.regs(Lk.Box.regs(b), Lk.Box.limit(b), y, none, box.regs.ok(b), box.lim.eq(b))

def status.bytes.at(+b: Lk.Box, +y: Rt.Layout, +none: Bool) ->
  {Ls.Bodies.bytes.of(b, Ls.Source.bodies(Rp.Source{Rt.Runtime.funs.of(y), [Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{Ss.Status.word(none)}}}], Nil{}}), Sb.Locals.few()) == Some{Sb.Status.bytes.of(b, Rt.Runtime.funs.of(y), Ss.Status.word(none))} : Maybe<&2, List<&2, Word(8n)>>}:
  status.bytes.for(b, Rt.Runtime.funs.of(y), none, status.code.at(b, y, none))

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
