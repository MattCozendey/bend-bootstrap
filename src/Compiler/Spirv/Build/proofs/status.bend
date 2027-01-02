# SPIR-V Build: the program that ends at once with a status
# ==========================================================
#
# Proves that Status.source(none) compiles and links to Status.bytes(Status.word(none)),
# abstracting Rt.Layout.main() as a variable so no checker evaluates large runtime addresses.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Ta
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../Names/impl.bend as Nm
import ../../../Names/proof.bend as Np
import ../../../Native/impl.bend as Nt
import ../../../Flat/proofs/asks.bend as As
import ../../../Runtime/impl.bend as Rt
import ../../../Runtime/program.bend as Rp
import ../../../Select/proofs/spec.bend as Ss
import ../../../Select/proofs/source.bend as Se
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
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Shared/proofs/arith.bend as A1
import ../../../../Shared/proofs/lin.bend as L
import ../../Link/proofs/terms.bend as Te
import ./terms.bend as Te2
import ../../../Select/proofs/terms.bend as Te3

# Length of linked code
# ---------------------

def bodies.bodies(rs: List<&2, Nt.Fun>, none: Bool) -> List<&2, Cd.Body>:
  Sb.Funs.bodies(rs, Sb.Funs.bodies([Ss.Fun.rt(none)], Nil{}))

def add.of2() -> Nat:
  Nat.add(Nat.add(500n, Nat.add(500n, Nat.add(50000n, 20n))), 5n)

def Bodies.len(bs: List<&2, Cd.Body>) -> Nat:
  match bs:
    case Nil{}:
      0n
    case Con{Cd.Body{_, _, _, ws}, rest}:
      Nat.add(Te.length.of4(ws), Bodies.len(rest))

def words.link.len(ws: List<&2, Cd.Word32>, +ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +r: List<&2, U32>) ->
  {List.length(&2, U32, Lk.Words.link(ws, ps, ls, r)) == Nat.add(Te.length.of4(ws), List.length(&2, U32, r)) : Nat}:
  match ws:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      %words.link.len(rest, ps, ls, r) : {1n+List.length(&2, U32, Lk.Words.link(rest, ps, ls, r)) == 1n+_ : Nat}
      {==}

def bodies.link.len(bs: List<&2, Cd.Body>, +ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>) ->
  {List.length(&2, U32, Lk.Bodies.link(bs, ps, ls)) == Bodies.len(bs) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{Cd.Body{_, _, _, +ws}, +rest}:
      %bodies.link.len(rest, ps, ls) : {List.length(&2, U32, Lk.Words.link(ws, ps, ls, Lk.Bodies.link(rest, ps, ls))) == Nat.add(Te.length.of4(ws), _) : Nat}
      words.link.len(ws, ps, ls, Lk.Bodies.link(rest, ps, ls))
# General Program.code success lemma (never evaluates Boot.out or Code.limit)
# ---------------------------------------------------------------------------


def All(+regs: List<&2, Nt.Wd>, +bs: List<&2, Cd.Body>) -> List<&2, Cd.Body>:
  Con{Cd.Out.body(Lk.Boot.out.of(regs, Lk.Frames.pages(Te2.from_nat.of2(bs))), Lk.Fn.boot(), 0n), Con{Te2.body.out(), bs}}

def program.code.gen(+regs: List<&2, Nt.Wd>, +bs: List<&2, Cd.Body>, +most: U32, +lim: U32,
  htop: K.Yes(Nat.is_le(Lk.Bodies.top(bs, 8n), U32.to_nat(Te2.pick.of2(most)))),
  hlab: K.Yes(Lk.Labels.fit(Lk.Labels.of(All(regs, bs), Lk.Labels.new()))),
  hdis: K.Yes(Lk.Places.distinct(All(regs, bs), Nm.Trie.empty{})),
  hlen: K.Yes(Nat.is_le(Nat.add(Bodies.len(All(regs, bs)), 5n), U32.to_nat(lim)))) ->
  Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with(regs, bs, most, lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>:
  +t4 = Te2.from_nat.of2(bs)
  +t1 = Lk.Bodies.code(Con{Cd.Out.body(Lk.Boot.out.of(regs, Lk.Frames.pages(t4)), Lk.Fn.boot(), 0n), Con{Te2.body.out(), bs}}, t4)
  +as = All(regs, bs)
  +t2 = Lk.Places.of(as, 5, Nm.Trie.empty{})
  +n = t4
  +ps = t2
  +ls = Te.of.new(as)
  +t5 = Lk.Bodies.link(as, ps, Lk.Labels.trie(ls))
  +ws : List<&2, U32> = Con{Te.or.go(), Con{0, Con{0, Con{6, Con{U32.mul(2, n), t5}}}}}
  -t3 = List.length(&2, U32, ws)
  +hbc = {(+ps2 = t2; +ls2 = Te.of.new(as); +ws2 : List<&2, U32> = Con{Te.or.go(), Con{0, Con{0, Con{6, Con{U32.mul(2, n), Lk.Bodies.link(as, ps2, Lk.Labels.trie(ls2))}}}}}; Bo.pick.t(Maybe<&2, List<&2, U32>>, Bool.and(Lk.Labels.fit(ls2), Lk.Places.distinct(as, Nm.Trie.empty{})), Some{ws2}, None{}, (%Equal.sym(Bool, Lk.Labels.fit(ls2), True{}, hlab) : K.Yes(Bool.and(_, Lk.Places.distinct(as, Nm.Trie.empty{}))); hdis))) : {Lk.Bodies.code(as, n) == Some{Con{Te.or.go(), Con{0, Con{0, Con{6, Con{U32.mul(2, n), Lk.Bodies.link(as, t2, Lk.Labels.trie(Te.of.new(as)))}}}}}} : Maybe<&2, List<&2, U32>>}}
  +elen : {t3 == Nat.add(Bodies.len(as), 5n) : Nat} =
    %K.add.comm(5n, Bodies.len(as)) : {t3 == _ : Nat}
    %bodies.link.len(as, ps, Lk.Labels.trie(ls)) : {5n+List.length(&2, U32, t5) == 5n+_ : Nat}
    {==}
  (ws, (+cap = Te2.pick.of2(most); +hfit = Bo.pick.t(Maybe<&2, List<&2, U32>>, Nat.is_le(t3, U32.to_nat(lim)), Some{ws}, None{}, (%Equal.sym(Nat, t3, Nat.add(Bodies.len(as), 5n), elen) : K.Yes(Nat.is_le(_, U32.to_nat(lim))); hlen)); +hbind = {(%Equal.sym(Maybe<&2, (List<&2, U32>)>, t1, Some{ws}, hbc) : {Maybe.bind(&2, (List<&2, U32>), (List<&2, U32>), _, w => Lk.Code.fit.in(w, lim)) == Some{ws} : Maybe<&2, (List<&2, U32>)>}; hfit) : {Maybe.bind(&2, (List<&2, U32>), (List<&2, U32>), t1, w => Lk.Code.fit.in(w, lim)) == Some{ws} : Maybe<&2, (List<&2, U32>)>}}; (%hbind : {Lk.Program.code.with(regs, bs, most, lim) == _ : Maybe<&2, List<&2, U32>>}; {\{True: _ => {==}; \{False: e => K.ft({None{} == Maybe.bind(&2, List<&2, U32>, List<&2, U32>, t1, w2 => Lk.Code.fit.in(w2, lim)) : Maybe<&2, List<&2, U32>>}, Equal.sym(Bool, False{}, True{}, e)); \{}}} : @ok2: Bool -> @h2: K.Yes(ok2) -> {Lk.Program.code.go(ok2, regs, bs, t4, lim) == Maybe.bind(&2, List<&2, U32>, List<&2, U32>, t1, w3 => Lk.Code.fit.in(w3, lim)) : Maybe<&2, List<&2, U32>>}}(Nat.is_le(Lk.Bodies.top(bs, 8n), U32.to_nat(cap)), htop))))

# Status bodies (abstracting Rt.Layout.main() and Rp.Start.regs() so big addresses are never evaluated)
# -----------------------------------------------------------------------------------------------------

def Regs8(r0: Nat, r1: Nat, r2: Nat, r3: Nat, r4: Nat, r5: Nat, r6: Nat) -> List<&2, Nt.Wd>:
  [Nt.Wd.adr{r0}, Nt.Wd.adr{r1}, Nt.Wd.adr{r2}, Nt.Wd.adr{r3}, Nt.Wd.adr{r4}, Nt.Wd.adr{r5}, Nt.Wd.adr{r6}, Nt.Wd.nil{}]

def ask.pages(r0: Nat, r1: Nat, r2: Nat, r3: Nat, r4: Nat, r5: Nat, r6: Nat) -> Cd.Out:
  Lk.Pages.ask(1, U32.from_nat(Rt.Start.pages()), U32.from_nat(Rt.Start.pages()), Cd.Reg.put(16, Cd.Const(U32.from_nat(Rt.Start.pages()), 0), Cd.Reg.put(17, Lk.Reg.answer(), Lk.Pages.ask(2, 1, 1, Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(), Lk.Regs.fill(Regs8(r0, r1, r2, r3, r4, r5, r6), 8, Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End())))))))))


# Status.bytes matches Bodies.bytes(Source.bodies(Status.source(none)), Locals.few())
# -----------------------------------------------------------------------------------

def funs.bodies.same(fs: List<&2, Nt.Fun>, +r: List<&2, Cd.Body>) -> {Ls.Funs.bodies(fs, r) == Sb.Funs.bodies(fs, r) : List<&2, Cd.Body>}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      %funs.bodies.same(rest, r) : {Con{Cd.Fun.body(f), Ls.Funs.bodies(rest, r)} == Con{Cd.Fun.body(f), _} : List<&2, Cd.Body>}
      {==}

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
      %words.bytes.same(rest, r) : {Sb.U32.bytes(U32{w}, Ls.Words.bytes(rest, r)) == Sb.U32.bytes(U32{w}, _) : List<&2, Word(8n)>}
      {==}

def code.bytes.same(+ms: List<&2, U32>, ws: List<&2, U32>) ->
  {Ls.Code.bytes(ms, ws) == Sb.Code.bytes(ms, ws) : List<&2, Word(8n)>}:
  match ws:
    case Nil{}:
      +n = Te.from_nat.of5(ms)
      +lw = Ls.Words.bytes(ms, ws)
      +sw = Sb.Words.bytes(ms, ws)
      %words.bytes.same(ms, ws) : {Ls.U32.bytes(1, Ls.U32.bytes(n, lw)) == Sb.U32.bytes(1, Sb.U32.bytes(n, _)) : List<&2, Word(8n)>}
      %u32.bytes.same(n, lw) : {Sb.U32.bytes(1, Ls.U32.bytes(n, lw)) == Sb.U32.bytes(1, _) : List<&2, Word(8n)>}
      {==}
    case Con{+x, +rest}:
      +n = Te.from_nat.of5(ms)
      +lt = Ls.U32.bytes(x, Ls.Words.bytes(rest, Nil{}))
      +st = Sb.U32.bytes(x, Sb.Words.bytes(rest, Nil{}))
      +et : {lt == st : List<&2, Word(8n)>} =
        %words.bytes.same(rest, Nil{}) : {lt == Sb.U32.bytes(x, _) : List<&2, Word(8n)>}
        u32.bytes.same(x, Ls.Words.bytes(rest, Nil{}))
      +lw = Ls.Words.bytes(ms, lt)
      +sw = Sb.Words.bytes(ms, st)
      +ew : {lw == sw : List<&2, Word(8n)>} =
        %words.bytes.same(ms, st) : {lw == _ : List<&2, Word(8n)>}
        %et : {Ls.Words.bytes(ms, lt) == Ls.Words.bytes(ms, _) : List<&2, Word(8n)>}
        {==}
      %ew : {Ls.U32.bytes(1, Ls.U32.bytes(n, lw)) == Sb.U32.bytes(1, Sb.U32.bytes(n, _)) : List<&2, Word(8n)>}
      %u32.bytes.same(n, lw) : {Sb.U32.bytes(1, Ls.U32.bytes(n, lw)) == Sb.U32.bytes(1, _) : List<&2, Word(8n)>}
      {==}

def status.bytes.for(+b: Lk.Box, +rs: List<&2, Nt.Fun>, +none: Bool,
  h: Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.box(b, bodies.bodies(rs, none), Sb.Locals.few()) == Some{ws} : Maybe<&2, List<&2, U32>>}>) ->
  {Ls.Bodies.bytes.of(b, Ls.Source.bodies(Rp.Source{rs, [Ss.Fun.rt(none)], Nil{}}), Sb.Locals.few()) == Some{Sb.Status.bytes.of(b, rs, Ss.Status.word(none))} : Maybe<&2, List<&2, Word(8n)>>}:
  (+ws, e) = h
  +s : List<&2, Nt.Fun> = [Ss.Fun.rt(none)]
  +bs = Sb.Funs.bodies(rs, Sb.Funs.bodies(s, Nil{}))
  %Equal.sym(List<&2, Cd.Body>, Ls.Source.bodies(Rp.Source{rs, s, Nil{}}), bs, (%funs.bodies.same(rs, Sb.Funs.bodies(s, Nil{})) : {Te2.bodies.bodies(rs, s) == _ : List<&2, Cd.Body>}; %funs.bodies.same(s, Nil{}) : {Te2.bodies.bodies(rs, s) == Ls.Funs.bodies(rs, _) : List<&2, Cd.Body>}; {==})) :
    {Ls.Bodies.bytes.of(b, _, Sb.Locals.few()) == Some{Sb.Status.bytes.of(b, rs, Ss.Status.word(none))} : Maybe<&2, List<&2, Word(8n)>>}
  (%Equal.sym(Maybe<&2, List<&2, U32>>, Lk.Program.code.box(b, bs, Sb.Locals.few()), Some{ws}, e) : {Maybe.map(&2, List<&2, U32>, List<&2, Word(8n)>, u => Ls.Code.bytes.box(b, u), _) == Some{Maybe.default(&2, List<&2, Word(8n)>, Maybe.map(&2, List<&2, U32>, List<&2, Word(8n)>, u => Sb.Code.bytes.box(b, u), _), Nil{})} : Maybe<&2, List<&2, Word(8n)>>}; Equal.cong(List<&2, Word(8n)>, Maybe<&2, List<&2, Word(8n)>>, t => Some{t}, Ls.Code.bytes.box(b, ws), Sb.Code.bytes.box(b, ws), {\{Nil: code.bytes.same(Lk.Box.words(b), Nil{}); \{Con: x => rest => code.bytes.same(Lk.Box.words(b), Con{x, rest}); \{}}} : @ws2: List<&2, U32> -> {Ls.Code.bytes.box(b, ws2) == Sb.Code.bytes.box(b, ws2) : List<&2, Word(8n)>}}(ws)))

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

def and.is_adr(w4: Nt.Wd, w5: Nt.Wd, w6: Nt.Wd, w7: Nt.Wd) -> Bool:
  Bool.and(Wd.is_adr(w4), Bool.and(Wd.is_adr(w5), Bool.and(Wd.is_adr(w6), Wd.is_nil(w7))))


def wd.adr.of(w: Nt.Wd, h: K.Yes(Wd.is_adr(w))) -> Sigma<&2, &2, Nat, r => {w == Nt.Wd.adr{r} : Nt.Wd}>:
  match w:
    case Nt.Wd.ptr{_, _, _, _}:
      K.ff(Sigma<&2, &2, Nat, r => {w == Nt.Wd.adr{r} : Nt.Wd}>, h)
    case Nt.Wd.ctor{_}:
      K.ff(Sigma<&2, &2, Nat, r => {w == Nt.Wd.adr{r} : Nt.Wd}>, h)
    case Nt.Wd.odd{_}:
      K.ff(Sigma<&2, &2, Nat, r => {w == Nt.Wd.adr{r} : Nt.Wd}>, h)
    case Nt.Wd.lab{_}:
      K.ff(Sigma<&2, &2, Nat, r => {w == Nt.Wd.adr{r} : Nt.Wd}>, h)
    case Nt.Wd.rfl{}:
      K.ff(Sigma<&2, &2, Nat, r => {w == Nt.Wd.adr{r} : Nt.Wd}>, h)
    case Nt.Wd.opq{}:
      K.ff(Sigma<&2, &2, Nat, r => {w == Nt.Wd.adr{r} : Nt.Wd}>, h)
    case Nt.Wd.nil{}:
      K.ff(Sigma<&2, &2, Nat, r => {w == Nt.Wd.adr{r} : Nt.Wd}>, h)
    case Nt.Wd.nat{_}:
      K.ff(Sigma<&2, &2, Nat, r => {w == Nt.Wd.adr{r} : Nt.Wd}>, h)
    case Nt.Wd.word{_, _}:
      K.ff(Sigma<&2, &2, Nat, r => {w == Nt.Wd.adr{r} : Nt.Wd}>, h)
    case Nt.Wd.u32{_}:
      K.ff(Sigma<&2, &2, Nat, r => {w == Nt.Wd.adr{r} : Nt.Wd}>, h)
    case Nt.Wd.fun{_}:
      K.ff(Sigma<&2, &2, Nat, r => {w == Nt.Wd.adr{r} : Nt.Wd}>, h)
    case Nt.Wd.exp{_}:
      K.ff(Sigma<&2, &2, Nat, r => {w == Nt.Wd.adr{r} : Nt.Wd}>, h)
    case Nt.Wd.none{}:
      K.ff(Sigma<&2, &2, Nat, r => {w == Nt.Wd.adr{r} : Nt.Wd}>, h)
    case Nt.Wd.hdr{_, _}:
      K.ff(Sigma<&2, &2, Nat, r => {w == Nt.Wd.adr{r} : Nt.Wd}>, h)
    case Nt.Wd.fwd{_}:
      K.ff(Sigma<&2, &2, Nat, r => {w == Nt.Wd.adr{r} : Nt.Wd}>, h)
    case Nt.Wd.adr{a}:
      (a, {==})
    case Nt.Wd.num{_}:
      K.ff(Sigma<&2, &2, Nat, r => {w == Nt.Wd.adr{r} : Nt.Wd}>, h)
    case Nt.Wd.arr{_, _, _, _}:
      K.ff(Sigma<&2, &2, Nat, r => {w == Nt.Wd.adr{r} : Nt.Wd}>, h)
    case Nt.Wd.flat{_, _}:
      K.ff(Sigma<&2, &2, Nat, r => {w == Nt.Wd.adr{r} : Nt.Wd}>, h)
    case Nt.Wd.slot{_, _}:
      K.ff(Sigma<&2, &2, Nat, r => {w == Nt.Wd.adr{r} : Nt.Wd}>, h)
    case Nt.Wd.raw{_}:
      K.ff(Sigma<&2, &2, Nat, r => {w == Nt.Wd.adr{r} : Nt.Wd}>, h)

def wd.nil.of(w: Nt.Wd, h: K.Yes(Wd.is_nil(w))) -> {w == Nt.Wd.nil{} : Nt.Wd}:
  match w:
    case Nt.Wd.ptr{_, _, _, _}:
      K.ff({w == Nt.Wd.nil{} : Nt.Wd}, h)
    case Nt.Wd.ctor{_}:
      K.ff({w == Nt.Wd.nil{} : Nt.Wd}, h)
    case Nt.Wd.odd{_}:
      K.ff({w == Nt.Wd.nil{} : Nt.Wd}, h)
    case Nt.Wd.lab{_}:
      K.ff({w == Nt.Wd.nil{} : Nt.Wd}, h)
    case Nt.Wd.rfl{}:
      K.ff({w == Nt.Wd.nil{} : Nt.Wd}, h)
    case Nt.Wd.opq{}:
      K.ff({w == Nt.Wd.nil{} : Nt.Wd}, h)
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      K.ff({w == Nt.Wd.nil{} : Nt.Wd}, h)
    case Nt.Wd.word{_, _}:
      K.ff({w == Nt.Wd.nil{} : Nt.Wd}, h)
    case Nt.Wd.u32{_}:
      K.ff({w == Nt.Wd.nil{} : Nt.Wd}, h)
    case Nt.Wd.fun{_}:
      K.ff({w == Nt.Wd.nil{} : Nt.Wd}, h)
    case Nt.Wd.exp{_}:
      K.ff({w == Nt.Wd.nil{} : Nt.Wd}, h)
    case Nt.Wd.none{}:
      K.ff({w == Nt.Wd.nil{} : Nt.Wd}, h)
    case Nt.Wd.hdr{_, _}:
      K.ff({w == Nt.Wd.nil{} : Nt.Wd}, h)
    case Nt.Wd.fwd{_}:
      K.ff({w == Nt.Wd.nil{} : Nt.Wd}, h)
    case Nt.Wd.adr{_}:
      K.ff({w == Nt.Wd.nil{} : Nt.Wd}, h)
    case Nt.Wd.num{_}:
      K.ff({w == Nt.Wd.nil{} : Nt.Wd}, h)
    case Nt.Wd.arr{_, _, _, _}:
      K.ff({w == Nt.Wd.nil{} : Nt.Wd}, h)
    case Nt.Wd.flat{_, _}:
      K.ff({w == Nt.Wd.nil{} : Nt.Wd}, h)
    case Nt.Wd.slot{_, _}:
      K.ff({w == Nt.Wd.nil{} : Nt.Wd}, h)
    case Nt.Wd.raw{_}:
      K.ff({w == Nt.Wd.nil{} : Nt.Wd}, h)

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
  %et : {Con{x1, t1} == Con{x2, _} : List<&2, A>}
  Equal.cong(A, List<&2, A>, x => Con{x, t1}, x1, x2, ex)

# Linear bounds for Status.bodies.of (never unfolds Cd.Fun.body on Rt.Runtime.funs.of)
# ------------------------------------------------------------------------------------

def Body.fn(b: Cd.Body) -> Nt.Fn:
  match b:
    case Cd.Body{f, _, _, _}:
      f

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
      out.body.fn(Te.code.Out(c, n), g, n)

def funs.bodies.app(fs: List<&2, Nt.Fun>, +r: List<&2, Cd.Body>) ->
  {Ls.Funs.bodies(fs, r) == List.append(&2, Cd.Body, Ls.Funs.bodies(fs, Nil{}), r) : List<&2, Cd.Body>}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      %funs.bodies.app(rest, r) : {Con{Cd.Fun.body(f), Ls.Funs.bodies(rest, r)} == Con{Cd.Fun.body(f), _} : List<&2, Cd.Body>}
      {==}

def Status.start(none: Bool) -> Nt.Fun:
  Ss.Fun.rt(none)

# 1. Local-frame top bound (<= 328 <= 65536)

def bodies.top.mono(bs: List<&2, Cd.Body>, +m1: Nat, +m2: Nat, hm: K.Yes(Nat.is_le(m1, m2))) ->
  K.Yes(Nat.is_le(Lk.Bodies.top(bs, m1), Lk.Bodies.top(bs, m2))):
  match bs:
    case Nil{}:
      hm
    case Con{Cd.Body{_, +t, _, _}, +rest}:
      bodies.top.mono(rest, Nat.max(t, m1), Nat.max(t, m2), As.max.two(t, m1, t, m2, K.le.refl(t), hm))

def bodies.top.bound(bs: List<&2, Cd.Body>, +m: Nat, +k: Nat,
  +hb: K.Yes(Nat.is_le(Lk.Bodies.top(bs, 0n), k)),
  +hm: K.Yes(Nat.is_le(m, k))) ->
  K.Yes(Nat.is_le(Lk.Bodies.top(bs, m), k)):
  match bs hb:
    case Nil{} _:
      hm
    case Con{Cd.Body{_, +t, _, _}, +rest} +hb0:
      +ht : K.Yes(Nat.is_le(t, k)) =
        K.le.trans(t, Nat.max(t, 0n), k, A1.max.l(t, 0n),
          K.le.trans(Nat.max(t, 0n), Lk.Bodies.top(rest, Nat.max(t, 0n)), k, Po.bodies.top.ge(rest, Nat.max(t, 0n)), hb0))
      +hr : K.Yes(Nat.is_le(Lk.Bodies.top(rest, 0n), k)) =
        K.le.trans(Lk.Bodies.top(rest, 0n), Lk.Bodies.top(rest, Nat.max(t, 0n)), k,
          bodies.top.mono(rest, 0n, Nat.max(t, 0n), K.le.of_zero(Nat.max(t, 0n))), hb0)
      bodies.top.bound(rest, Nat.max(t, m), k, hr, A1.max.le(t, m, k, ht, hm))

def bodies.top.app(xs: List<&2, Cd.Body>, +ys: List<&2, Cd.Body>, +m: Nat) ->
  {Lk.Bodies.top(Te.append.of2(xs, ys), m) == Lk.Bodies.top(ys, Lk.Bodies.top(xs, m)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{Cd.Body{_, +t, _, _}, +rest}:
      bodies.top.app(rest, ys, Nat.max(t, m))

# 2. Code-length bound (<= 51025 <= 65536 <= Code.limit)

def bodies.len.rln(bs: List<&2, Cd.Body>) -> {Bodies.len(bs) == Rln.Bodies.len(bs) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{Cd.Body{_, _, _, +ws}, +rest}:
      Equal.cong(Nat, Nat, n => Nat.add(Te.length.of4(ws), n), Bodies.len(rest), Rln.Bodies.len(rest), bodies.len.rln(rest))

def bodies.len.con(b: Cd.Body, +rest: List<&2, Cd.Body>) -> {Bodies.len(Con{b, rest}) == Nat.add(Rln.Body.len(b), Bodies.len(rest)) : Nat}:
  match b:
    case Cd.Body{_, _, _, _}:
      {==}

def bodies.len.app(xs: List<&2, Cd.Body>, +ys: List<&2, Cd.Body>) ->
  {Bodies.len(Te.append.of2(xs, ys)) == Nat.add(Bodies.len(xs), Bodies.len(ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{Cd.Body{_, _, _, +ws}, +rest}:
      -t1 = Nat.add(Te.length.of4(ws), Bodies.len(Te.append.of2(rest, ys)))
      %Equal.sym(Nat, Nat.add(Nat.add(Te.length.of4(ws), Bodies.len(rest)), Bodies.len(ys)),
          Nat.add(Te.length.of4(ws), Nat.add(Bodies.len(rest), Bodies.len(ys))),
          K.add.assoc(Te.length.of4(ws), Bodies.len(rest), Bodies.len(ys))) : {t1 == _ : Nat}
      %bodies.len.app(rest, ys) : {t1 == Nat.add(Te.length.of4(ws), _) : Nat}
      {==}

def pages.ask.w.of(+b: U32, +n: U32, +k: U32, +r: Cd.Out, +w: Nat, hr: {Rln.Out.w(r) == w : Nat}) ->
  {Rln.Out.w(Lk.Pages.ask(b, n, k, r)) == Nat.add(14n, w) : Nat}:
  %A1.add.both(14n, Rln.Out.w(r), 14n, w, {==}, hr) : {Rln.Out.w(Lk.Pages.ask(b, n, k, r)) == _ : Nat}
  {\{Cd.Out: _ => _ => _ => {==}; \{}} : @r2: Cd.Out -> {Rln.Out.w(Lk.Pages.ask(b, n, k, r2)) == Nat.add(14n, Rln.Out.w(r2)) : Nat}}(r)

def reg2.w.of(+i1: U32, +v: U32, +i2: U32, +r: Cd.Out, +w: Nat, hr: {Rln.Out.w(r) == w : Nat}) ->
  {Rln.Out.w(Cd.Reg.put(i1, Cd.Const(v, 0), Cd.Reg.put(i2, Lk.Reg.answer(), r))) == Nat.add(10n, w) : Nat}:
  %A1.add.both(10n, Rln.Out.w(r), 10n, w, {==}, hr) : {Rln.Out.w(Cd.Reg.put(i1, Cd.Const(v, 0), Cd.Reg.put(i2, Lk.Reg.answer(), r))) == _ : Nat}
  {\{Cd.Out: _ => _ => _ => {==}; \{}} : @r2: Cd.Out -> {Rln.Out.w(Cd.Reg.put(i1, Cd.Const(v, 0), Cd.Reg.put(i2, Lk.Reg.answer(), r2))) == Nat.add(10n, Rln.Out.w(r2)) : Nat}}(r)

def boot.len.if(b: Bool, +r0: Nat, +r1: Nat, +r2: Nat, +r3: Nat, +r4: Nat, +r5: Nat, +r6: Nat, +m: U32, +n: U32) ->
  K.Yes(Nat.is_le(Rln.Body.len(Cd.Out.body(Bool.pick(Cd.Out, b,
    Lk.Pages.ask(0, m, n,
      Lk.Pages.ask(1, Te.from_nat.of3(), Te.from_nat.of3(),
        Cd.Reg.put(16, Cd.Const(Te.from_nat.of3(), 0), Cd.Reg.put(17, Lk.Reg.answer(),
          Lk.Pages.ask(2, 1, 1, Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(),
            Lk.Regs.fill(Regs8(r0, r1, r2, r3, r4, r5, r6), 8, Te.put.fn())))))))),
    Lk.Pages.ask(1, Te.from_nat.of3(), Te.from_nat.of3(),
      Cd.Reg.put(16, Cd.Const(Te.from_nat.of3(), 0), Cd.Reg.put(17, Lk.Reg.answer(),
        Lk.Pages.ask(2, 1, 1, Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(),
          Lk.Regs.fill(Regs8(r0, r1, r2, r3, r4, r5, r6), 8, Te.put.fn())))))))),
    Lk.Fn.boot(), 0n)), 500n)):
  +p = Te.from_nat.of3()
  +o0 = Lk.Regs.fill(Regs8(r0, r1, r2, r3, r4, r5, r6), 8, Te.put.fn())
  +o1 = Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(), o0))
  +o2 = Lk.Pages.ask(2, 1, 1, o1)
  +o3 = Cd.Reg.put(16, Cd.Const(p, 0), Cd.Reg.put(17, Lk.Reg.answer(), o2))
  +o4 = Lk.Pages.ask(1, p, p, o3)
  +t1 = Lk.Pages.ask(0, m, n, o4)
  +h1 = reg2.w.of(18, 1, 19, o0, 56n, {==})
  +h2 = pages.ask.w.of(2, 1, 1, o1, 66n, h1)
  +h3 = reg2.w.of(16, p, 17, o2, 80n, h2)
  +h4 = pages.ask.w.of(1, p, p, o3, 90n, h3)
  By.bool(b, b2 => K.Yes(Nat.is_le(Rln.Body.len(Cd.Out.body(Bool.pick(Cd.Out, b2, t1, o4), Lk.Fn.boot(), 0n)), 500n)), (%Equal.sym(Nat, Rln.Body.len(Cd.Out.body(t1, Lk.Fn.boot(), 0n)), 1n+Rln.Out.w(t1), Rln.out.body.len(t1, Lk.Fn.boot(), 0n)) : K.Yes(Nat.is_le(_, 500n)); %Equal.sym(Nat, Rln.Out.w(t1), 118n, pages.ask.w.of(0, m, n, o4, 104n, h4)) : K.Yes(Nat.is_le(1n+_, 500n)); {==}), (%Equal.sym(Nat, Rln.Body.len(Cd.Out.body(o4, Lk.Fn.boot(), 0n)), 1n+Rln.Out.w(o4), Rln.out.body.len(o4, Lk.Fn.boot(), 0n)) : K.Yes(Nat.is_le(_, 500n)); %Equal.sym(Nat, Rln.Out.w(o4), 104n, h4) : K.Yes(Nat.is_le(1n+_, 500n)); {==}))

def test.w.of(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +k: U32, +r: Cd.Out, +w: Nat, hr: {Rln.Out.w(r) == w : Nat}) ->
  {Rln.Out.w(Cd.Test(o, x, y, k, r)) == Nat.add(Rln.add.w(x, y), w) : Nat}:
  %A1.add.both(Rln.add.w(x, y), Rln.Out.w(r), Rln.add.w(x, y), w, {==}, hr) : {Rln.Out.w(Cd.Test(o, x, y, k, r)) == _ : Nat}
  {\{Cd.Out: _ => _ => _ => {==}; \{}} : @r2: Cd.Out -> {Rln.Out.w(Cd.Test(o, x, y, k, r2)) == Nat.add(Rln.add.w(x, y), Rln.Out.w(r2)) : Nat}}(r)

def unless.w.of(+i: Nat, +n: Nat, +k: U32, +r: Cd.Out, +w: Nat, hr: {Rln.Out.w(r) == w : Nat}) ->
  {Rln.Out.w(Lk.Unless(i, n, k, r)) == Nat.add(6n, w) : Nat}:
  %A1.add.both(6n, Rln.Out.w(r), 6n, w, {==}, hr) : {Rln.Out.w(Lk.Unless(i, n, k, r)) == _ : Nat}
  {\{Cd.Out: _ => _ => _ => {==}; \{}} : @r2: Cd.Out -> {Rln.Out.w(Lk.Unless(i, n, k, r2)) == Nat.add(6n, Rln.Out.w(r2)) : Nat}}(r)

def turn.len.le() -> K.Yes(Nat.is_le(Rln.Body.len(Te2.body.out()), 500n)):
  %Equal.sym(Nat, Rln.Body.len(Te2.body.out()), 1n+Rln.Out.w(Lk.Turn.out()),
    Rln.out.body.len(Lk.Turn.out(), Lk.Fn.turn(), 0n)) : K.Yes(Nat.is_le(_, 500n))
  %Equal.sym(Nat, Rln.Out.w(Lk.Turn.out()), 104n, (+none = Lk.Stop(6, Lk.Stop(5, Lk.End())); +halt = Cd.Host.put(2, Cd.Local(3n), Cd.Local(4n), none); +more = Cd.Host.put(3, Cd.Local(3n), Cd.Local(4n), Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, halt)); +s0 = Cd.Test(Ma.Op.eq{}, Cd.Local(2n), Cd.Num(3n), Cd.Out.count(none), more); +s1 = Lk.Unless(2n, 1n, 1, s0); +said = Lk.Unless(2n, 0n, Cd.Out.count(halt), s1); +read = Cd.Give(Ma.Op.load{}, Cd.Zero(), Cd.Zero(), 3n, Cd.Give(Ma.Op.load{}, Cd.Const(4, 0), Cd.Zero(), 4n, said)); +runs = Cd.Call.put([Nt.Exp.loc{1n}, Nt.Exp.loc{0n}], Lk.Runtime.ref(Rt.Rt.run()), 2n, 0n, 5n, read); +pb = Cd.Give(Ma.Op.at{}, Cd.Local(0n), Cd.Const(7, 0), 4n, Cd.Host.put(1, Cd.Local(1n), Cd.Local(4n), runs)); +puts = Lk.Unless(0n, 0n, Cd.Out.count(runs), pb); +rt = Cd.Test(Ma.Op.no{Ma.Op.eq{}}, Cd.Local(1n), Cd.None64(), 1, puts); +hmore : {Rln.Out.w(more) == 20n : Nat} = {==}; +hs0 : {Rln.Out.w(s0) == 26n : Nat} = test.w.of(Ma.Op.eq{}, Cd.Local(2n), Cd.Num(3n), Cd.Out.count(none), more, 20n, hmore); +hs1 : {Rln.Out.w(s1) == 32n : Nat} = unless.w.of(2n, 1n, 1, s0, 26n, hs0); +hsaid : {Rln.Out.w(said) == 38n : Nat} = unless.w.of(2n, 0n, Cd.Out.count(halt), s1, 32n, hs1); +hruns : {Rln.Out.w(runs) == 64n : Nat} = Equal.trans(Nat, Rln.Out.w(runs), Nat.add(26n, Rln.Out.w(said)), 64n, {\{Cd.Out: _ => _ => _ => {==}; \{}} : @r2: Cd.Out -> {Rln.Out.w(Cd.Call.put([Nt.Exp.loc{1n}, Nt.Exp.loc{0n}], Lk.Runtime.ref(Rt.Rt.run()), 2n, 0n, 5n, Cd.Give(Ma.Op.load{}, Cd.Zero(), Cd.Zero(), 3n, Cd.Give(Ma.Op.load{}, Cd.Const(4, 0), Cd.Zero(), 4n, r2)))) == Nat.add(26n, Rln.Out.w(r2)) : Nat}}(said), A1.add.both(26n, Rln.Out.w(said), 26n, 38n, {==}, hsaid)); +hpb : {Rln.Out.w(pb) == 74n : Nat} = Equal.trans(Nat, Rln.Out.w(pb), Nat.add(10n, Rln.Out.w(runs)), 74n, {\{Cd.Out: _ => _ => _ => {==}; \{}} : @r3: Cd.Out -> {Rln.Out.w(Cd.Give(Ma.Op.at{}, Cd.Local(0n), Cd.Const(7, 0), 4n, Cd.Host.put(1, Cd.Local(1n), Cd.Local(4n), r3))) == Nat.add(10n, Rln.Out.w(r3)) : Nat}}(runs), A1.add.both(10n, Rln.Out.w(runs), 10n, 64n, {==}, hruns)); +hputs : {Rln.Out.w(puts) == 80n : Nat} = unless.w.of(0n, 0n, Cd.Out.count(runs), pb, 74n, hpb); +hrt : {Rln.Out.w(rt) == 86n : Nat} = test.w.of(Ma.Op.no{Ma.Op.eq{}}, Cd.Local(1n), Cd.None64(), 1, puts, 80n, hputs); (%A1.add.both(18n, Rln.Out.w(rt), 18n, 86n, {==}, hrt) : {Rln.Out.w(Lk.Turn.out()) == _ : Nat}; {\{Cd.Out: _ => _ => _ => {==}; \{}} : @r4: Cd.Out -> {Rln.Out.w(Cd.Host.put(1, Cd.Zero(), Cd.Zero(), Cd.Give(Ma.Op.move{}, Lk.Reg.answer(), Cd.Ref.any{}, 0n, Cd.Call.put([Nt.Exp.loc{0n}], Lk.Runtime.ref(Rt.Rt.alloc()), 1n, 0n, 5n, r4)))) == Nat.add(18n, Rln.Out.w(r4)) : Nat}}(rt)))) : K.Yes(Nat.is_le(1n+_, 500n))
  {==}

# 3. Label-count bound (<= 66 + 2000 = 2066 < 2^24)

def Labels.len(ls: Lk.Labels) -> Nat:
  match ls:
    case Lk.Labels{_, n}:
      U32.to_nat(n)

def labels.with.one(ls: Lk.Labels, +k: List<&2, Word(8n)>, +lim: U32,
  hlt: K.Yes(Nat.is_lt(Labels.len(ls), U32.to_nat(lim)))) ->
  K.Yes(Nat.is_le(Labels.len(Lk.Labels.with(ls, k)), 1n+Labels.len(ls))):
  match ls hlt:
    case Lk.Labels{+t, +n} h:
      By.maybe(U32, Nm.Trie.get(U32, k, t), old => K.Yes(Nat.is_le(Labels.len(Lk.Labels.add(old, k, t, n)), 1n+U32.to_nat(n))), (%Equal.sym(Nat, U32.to_nat(U32.inc(n)), 1n+U32.to_nat(n), Ta.inc.to(n, lim, Nu.nat.lt.u32(n, lim, h))) : K.Yes(Nat.is_le(_, 1n+U32.to_nat(n))); K.le.refl(1n+U32.to_nat(n))), _ => K.le.succ(U32.to_nat(n), U32.to_nat(n), K.le.refl(U32.to_nat(n))))

def labels.words.count(ws: List<&2, Cd.Word32>, +ls: Lk.Labels, +bound: Nat, +lim: U32,
  +hlim: K.Yes.of7(bound, lim),
  +hle: K.Yes(Nat.is_le(Nat.add(Labels.len(ls), Rl.Ws.labs(ws)), bound))) ->
  K.Yes(Nat.is_le(Labels.len(Lk.Labels.words(ws, ls)), bound)):
  match ws hle:
    case Nil{} h:
      %K.add.zero(Labels.len(ls)) : K.Yes(Nat.is_le(_, bound))
      h
    case Con{Cd.Word32.label{+k}, +rest} +h:
      +t2 = K.add.succ(Labels.len(ls), Rl.Ws.labs(rest))
      +t1 = Lk.Labels.with(ls, k)
      +h1 : K.Yes(Nat.is_le(1n+Labels.len(ls), bound)) =
        K.le.trans(1n+Labels.len(ls), Nat.add(Labels.len(ls), 1n+Rl.Ws.labs(rest)), bound,
          (%Equal.sym(Nat, Nat.add(Labels.len(ls), 1n+Rl.Ws.labs(rest)), 1n+Nat.add(Labels.len(ls), Rl.Ws.labs(rest)), t2) :
            K.Yes(Nat.is_le(1n+Labels.len(ls), _));
           K.le.add(Labels.len(ls), Rl.Ws.labs(rest))), h)
      +hlt : K.Yes(Nat.is_lt(Labels.len(ls), U32.to_nat(lim))) =
        K.le.lt(Labels.len(ls), U32.to_nat(lim), K.le.trans(1n+Labels.len(ls), bound, U32.to_nat(lim), h1, K.lt.weak(bound, U32.to_nat(lim), hlim)))
      +hw = labels.with.one(ls, k, lim, hlt)
      +hnext : K.Yes(Nat.is_le(Nat.add(Labels.len(t1), Rl.Ws.labs(rest)), bound)) =
        K.le.trans(Nat.add(Labels.len(t1), Rl.Ws.labs(rest)), Nat.add(1n+Labels.len(ls), Rl.Ws.labs(rest)), bound,
          L.le.sum(Labels.len(t1), 1n+Labels.len(ls), Rl.Ws.labs(rest), Rl.Ws.labs(rest), hw, K.le.refl(Rl.Ws.labs(rest))),
          (%t2 : K.Yes(Nat.is_le(_, bound)); h))
      labels.words.count(rest, t1, bound, lim, hlim, hnext)
    case Con{Cd.Word32.high{+k, _}, +rest} +h:
      +t4 = K.add.succ(Labels.len(ls), Rl.Ws.labs(rest))
      +t3 = Lk.Labels.with(ls, k)
      +h1 : K.Yes(Nat.is_le(1n+Labels.len(ls), bound)) =
        K.le.trans(1n+Labels.len(ls), Nat.add(Labels.len(ls), 1n+Rl.Ws.labs(rest)), bound,
          (%Equal.sym(Nat, Nat.add(Labels.len(ls), 1n+Rl.Ws.labs(rest)), 1n+Nat.add(Labels.len(ls), Rl.Ws.labs(rest)), t4) :
            K.Yes(Nat.is_le(1n+Labels.len(ls), _));
           K.le.add(Labels.len(ls), Rl.Ws.labs(rest))), h)
      +hlt : K.Yes(Nat.is_lt(Labels.len(ls), U32.to_nat(lim))) =
        K.le.lt(Labels.len(ls), U32.to_nat(lim), K.le.trans(1n+Labels.len(ls), bound, U32.to_nat(lim), h1, K.lt.weak(bound, U32.to_nat(lim), hlim)))
      +hw = labels.with.one(ls, k, lim, hlt)
      +hnext : K.Yes(Nat.is_le(Nat.add(Labels.len(t3), Rl.Ws.labs(rest)), bound)) =
        K.le.trans(Nat.add(Labels.len(t3), Rl.Ws.labs(rest)), Nat.add(1n+Labels.len(ls), Rl.Ws.labs(rest)), bound,
          L.le.sum(Labels.len(t3), 1n+Labels.len(ls), Rl.Ws.labs(rest), Rl.Ws.labs(rest), hw, K.le.refl(Rl.Ws.labs(rest))),
          (%t4 : K.Yes(Nat.is_le(_, bound)); h))
      labels.words.count(rest, t3, bound, lim, hlim, hnext)
    case Con{Cd.Word32.k{_}, +rest} h:
      labels.words.count(rest, ls, bound, lim, hlim, h)
    case Con{Cd.Word32.fn{_}, +rest} h:
      labels.words.count(rest, ls, bound, lim, hlim, h)

def labels.of.count(bs: List<&2, Cd.Body>, +ls: Lk.Labels, +bound: Nat, +lim: U32,
  +hlim: K.Yes.of7(bound, lim),
  +hle: K.Yes(Nat.is_le(Nat.add(Labels.len(ls), Rl.Bodies.labs(bs)), bound))) ->
  K.Yes(Nat.is_le(Labels.len(Lk.Labels.of(bs, ls)), bound)):
  match bs hle:
    case Nil{} h:
      %K.add.zero(Labels.len(ls)) : K.Yes(Nat.is_le(_, bound))
      h
    case Con{Cd.Body{_, _, _, +ws}, +rest} +h:
      +t3 = Lk.Labels.words(ws, ls)
      +t2 = K.add.assoc(Labels.len(ls), Rl.Ws.labs(ws), Rl.Bodies.labs(rest))
      -t1 = Nat.add(Labels.len(ls), Nat.add(Rl.Ws.labs(ws), Rl.Bodies.labs(rest)))
      +b1 = Nat.add(Labels.len(ls), Rl.Ws.labs(ws))
      +hb1 : K.Yes(Nat.is_le(b1, bound)) =
        K.le.trans(b1, Nat.add(b1, Rl.Bodies.labs(rest)), bound, K.le.add(b1, Rl.Bodies.labs(rest)),
          (%Equal.sym(Nat, Nat.add(b1, Rl.Bodies.labs(rest)), t1, t2) :
            K.Yes(Nat.is_le(_, bound)); h))
      +hlim1 : K.Yes.of7(b1, lim) =
        K.le.lt(b1, U32.to_nat(lim), K.le.trans(1n+b1, 1n+bound, U32.to_nat(lim), hb1, K.lt.le(bound, U32.to_nat(lim), hlim)))
      +hw = labels.words.count(ws, ls, b1, lim, hlim1, K.le.refl(b1))
      +hnext : K.Yes(Nat.is_le(Nat.add(Labels.len(t3), Rl.Bodies.labs(rest)), bound)) =
        K.le.trans(Nat.add(Labels.len(t3), Rl.Bodies.labs(rest)), Nat.add(b1, Rl.Bodies.labs(rest)), bound,
          L.le.sum(Labels.len(t3), b1, Rl.Bodies.labs(rest), Rl.Bodies.labs(rest), hw, K.le.refl(Rl.Bodies.labs(rest))),
          (%Equal.sym(Nat, Nat.add(b1, Rl.Bodies.labs(rest)), t1, t2) :
            K.Yes(Nat.is_le(_, bound)); h))
      labels.of.count(rest, t3, bound, lim, hlim, hnext)

def bodies.labs.app(xs: List<&2, Cd.Body>, +ys: List<&2, Cd.Body>) ->
  {Rl.Bodies.labs(Te.append.of2(xs, ys)) == Nat.add(Rl.Bodies.labs(xs), Rl.Bodies.labs(ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{Cd.Body{_, _, _, +ws}, +rest}:
      -t1 = Nat.add(Rl.Ws.labs(ws), Rl.Bodies.labs(Te.append.of2(rest, ys)))
      %Equal.sym(Nat, Nat.add(Nat.add(Rl.Ws.labs(ws), Rl.Bodies.labs(rest)), Rl.Bodies.labs(ys)),
          Nat.add(Rl.Ws.labs(ws), Nat.add(Rl.Bodies.labs(rest), Rl.Bodies.labs(ys))),
          K.add.assoc(Rl.Ws.labs(ws), Rl.Bodies.labs(rest), Rl.Bodies.labs(ys))) : {t1 == _ : Nat}
      %bodies.labs.app(rest, ys) : {t1 == Nat.add(Rl.Ws.labs(ws), _) : Nat}
      {==}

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

def boot.labs.if(b: Bool, +r0: Nat, +r1: Nat, +r2: Nat, +r3: Nat, +r4: Nat, +r5: Nat, +r6: Nat, +m: U32, +n: U32) ->
  {Rl.Body.labs(Cd.Out.body(Bool.pick(Cd.Out, b,
    Lk.Pages.ask(0, m, n,
      Lk.Pages.ask(1, Te.from_nat.of3(), Te.from_nat.of3(),
        Cd.Reg.put(16, Cd.Const(Te.from_nat.of3(), 0), Cd.Reg.put(17, Lk.Reg.answer(),
          Lk.Pages.ask(2, 1, 1, Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(),
            Lk.Regs.fill(Regs8(r0, r1, r2, r3, r4, r5, r6), 8, Te.put.fn())))))))),
    Lk.Pages.ask(1, Te.from_nat.of3(), Te.from_nat.of3(),
      Cd.Reg.put(16, Cd.Const(Te.from_nat.of3(), 0), Cd.Reg.put(17, Lk.Reg.answer(),
        Lk.Pages.ask(2, 1, 1, Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(),
          Lk.Regs.fill(Regs8(r0, r1, r2, r3, r4, r5, r6), 8, Te.put.fn())))))))),
    Lk.Fn.boot(), 0n)) == 0n : Nat}:
  +p = Te.from_nat.of3()
  +o0 = Lk.Regs.fill(Regs8(r0, r1, r2, r3, r4, r5, r6), 8, Te.put.fn())
  +o1 = Cd.Reg.put(18, Cd.Const(1, 0), Cd.Reg.put(19, Lk.Reg.answer(), o0))
  +o2 = Lk.Pages.ask(2, 1, 1, o1)
  +o3 = Cd.Reg.put(16, Cd.Const(p, 0), Cd.Reg.put(17, Lk.Reg.answer(), o2))
  +o4 = Lk.Pages.ask(1, p, p, o3)
  +t1 = Lk.Pages.ask(0, m, n, o4)
  +h1 = Equal.trans(Nat, Rl.Out.labs(o1), Rl.Out.labs(o0), 0n, reg2.labs(18, 1, 19, o0), {==})
  +h2 = Equal.trans(Nat, Rl.Out.labs(o2), Rl.Out.labs(o1), 0n, pages.ask.labs(2, 1, 1, o1), h1)
  +h3 = Equal.trans(Nat, Rl.Out.labs(o3), Rl.Out.labs(o2), 0n, reg2.labs(16, p, 17, o2), h2)
  +h4 = Equal.trans(Nat, Rl.Out.labs(o4), Rl.Out.labs(o3), 0n, pages.ask.labs(1, p, p, o3), h3)
  By.bool(b, b2 => {Rl.Body.labs(Cd.Out.body(Bool.pick(Cd.Out, b2, t1, o4), Lk.Fn.boot(), 0n)) == 0n : Nat}, (%Equal.trans(Nat, Rl.Out.labs(t1), Rl.Out.labs(o4), 0n, pages.ask.labs(0, m, n, o4), h4) : {Rl.Body.labs(Cd.Out.body(t1, Lk.Fn.boot(), 0n)) == _ : Nat}; Rl.out.body.labs(t1, Lk.Fn.boot(), 0n)), (%h4 : {Rl.Body.labs(Cd.Out.body(o4, Lk.Fn.boot(), 0n)) == _ : Nat}; Rl.out.body.labs(o4, Lk.Fn.boot(), 0n)))

def unless.labs(+i: Nat, +n: Nat, +k: U32, r: Cd.Out) ->
  {Rl.Out.labs(Lk.Unless(i, n, k, r)) == Rl.Out.labs(r) : Nat}:
  match r:
    case Cd.Out{_, _, _}:
      {==}

def turn.labs.eq() -> {Rl.Body.labs(Te2.body.out()) == 0n : Nat}:
  Equal.trans(Nat, Rl.Body.labs(Te2.body.out()), Rl.Out.labs(Lk.Turn.out()), 0n,
    Rl.out.body.labs(Lk.Turn.out(), Lk.Fn.turn(), 0n), (+none = Lk.Stop(6, Lk.Stop(5, Lk.End())); +halt = Cd.Host.put(2, Cd.Local(3n), Cd.Local(4n), none); +more = Cd.Host.put(3, Cd.Local(3n), Cd.Local(4n), Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, halt)); +s0 = Cd.Test(Ma.Op.eq{}, Cd.Local(2n), Cd.Num(3n), Cd.Out.count(none), more); +s1 = Lk.Unless(2n, 1n, 1, s0); +said = Lk.Unless(2n, 0n, Cd.Out.count(halt), s1); +read = Cd.Give(Ma.Op.load{}, Cd.Zero(), Cd.Zero(), 3n, Cd.Give(Ma.Op.load{}, Cd.Const(4, 0), Cd.Zero(), 4n, said)); +runs = Cd.Call.put([Nt.Exp.loc{1n}, Nt.Exp.loc{0n}], Lk.Runtime.ref(Rt.Rt.run()), 2n, 0n, 5n, read); +pb = Cd.Give(Ma.Op.at{}, Cd.Local(0n), Cd.Const(7, 0), 4n, Cd.Host.put(1, Cd.Local(1n), Cd.Local(4n), runs)); +puts = Lk.Unless(0n, 0n, Cd.Out.count(runs), pb); +rt = Cd.Test(Ma.Op.no{Ma.Op.eq{}}, Cd.Local(1n), Cd.None64(), 1, puts); +hmore : {Rl.Out.labs(more) == 0n : Nat} = {==}; +hs0 = Equal.trans(Nat, Rl.Out.labs(s0), Rl.Out.labs(more), 0n, Rl.test.labs(Ma.Op.eq{}, Cd.Local(2n), Cd.Num(3n), Cd.Out.count(none), more), hmore); +hs1 = Equal.trans(Nat, Rl.Out.labs(s1), Rl.Out.labs(s0), 0n, unless.labs(2n, 1n, 1, s0), hs0); +hsaid = Equal.trans(Nat, Rl.Out.labs(said), Rl.Out.labs(s1), 0n, unless.labs(2n, 0n, Cd.Out.count(halt), s1), hs1); +hruns = Equal.trans(Nat, Rl.Out.labs(runs), Rl.Out.labs(said), 0n, {\{Cd.Out: _ => _ => _ => {==}; \{}} : @r2: Cd.Out -> {Rl.Out.labs(Cd.Call.put([Nt.Exp.loc{1n}, Nt.Exp.loc{0n}], Lk.Runtime.ref(Rt.Rt.run()), 2n, 0n, 5n, Cd.Give(Ma.Op.load{}, Cd.Zero(), Cd.Zero(), 3n, Cd.Give(Ma.Op.load{}, Cd.Const(4, 0), Cd.Zero(), 4n, r2)))) == Rl.Out.labs(r2) : Nat}}(said), hsaid); +hpb = Equal.trans(Nat, Rl.Out.labs(pb), Rl.Out.labs(runs), 0n, {\{Cd.Out: _ => _ => _ => {==}; \{}} : @r3: Cd.Out -> {Rl.Out.labs(Cd.Give(Ma.Op.at{}, Cd.Local(0n), Cd.Const(7, 0), 4n, Cd.Host.put(1, Cd.Local(1n), Cd.Local(4n), r3))) == Rl.Out.labs(r3) : Nat}}(runs), hruns); +hputs = Equal.trans(Nat, Rl.Out.labs(puts), Rl.Out.labs(pb), 0n, unless.labs(0n, 0n, Cd.Out.count(runs), pb), hpb); +hrt = Equal.trans(Nat, Rl.Out.labs(rt), Rl.Out.labs(puts), 0n, Rl.test.labs(Ma.Op.no{Ma.Op.eq{}}, Cd.Local(1n), Cd.None64(), 1, puts), hputs); (%hrt : {Rl.Out.labs(Lk.Turn.out()) == _ : Nat}; {\{Cd.Out: _ => _ => _ => {==}; \{}} : @r4: Cd.Out -> {Rl.Out.labs(Cd.Host.put(1, Cd.Zero(), Cd.Zero(), Cd.Give(Ma.Op.move{}, Lk.Reg.answer(), Cd.Ref.any{}, 0n, Cd.Call.put([Nt.Exp.loc{0n}], Lk.Runtime.ref(Rt.Rt.alloc()), 1n, 0n, 5n, r4)))) == Rl.Out.labs(r4) : Nat}}(rt))))

def lt.cap.lab() -> K.Yes(Nat.is_lt(2066n, U32.to_nat(16777216))):
  +e : {U32.to_nat(2066) == 2066n : Nat} = {==}
  %e : K.Yes(Nat.is_lt(_, U32.to_nat(16777216)))
  Q.lt.nat(2066, 16777216, {==})

# 4. Distinct function keys (boot=4000, turn=4001, rt=0..126, start=127)

def fn.rt.num(f: Nt.Fn) -> Nat:
  match f:
    case Nt.Fn.rt{u}:
      u
    case _:
      0n

def rt.key.ne.lt(+u1: Nat, +u2: Nat,
  +h1: K.Yes(N.fits(24n, u1)),
  +h2: K.Yes(N.fits(24n, u2)),
  +hlt: K.Yes(Nat.is_lt(u1, u2))) ->
  K.No(Sd.Name.is_eq(Lk.Fn.key(Nt.Fn.rt{u1}), Lk.Fn.key(Nt.Fn.rt{u2}))):
  Nu.fn.key.ne(Nt.Fn.rt{u1}, Nt.Fn.rt{u2}, h1, h2,
    e => K.ft(Empty, (%K.lt.ne(u1, u2, hlt) : {True{} == _ : Bool}; Equal.sym(Bool, Nat.is_eq(u1, u2), True{},
        (%Equal.sym(Nat, u1, u2, (%e : {fn.rt.num(Nt.Fn.rt{u1}) == fn.rt.num(_) : Nat}; {==})) : K.Yes(Nat.is_eq(_, u2)); K.eq.refl(u2))))))

def rt.key.ne.gt(+u1: Nat, +u2: Nat,
  +h1: K.Yes(N.fits(24n, u1)),
  +h2: K.Yes(N.fits(24n, u2)),
  +hlt: K.Yes(Nat.is_lt(u2, u1))) ->
  K.No(Sd.Name.is_eq(Lk.Fn.key(Nt.Fn.rt{u1}), Lk.Fn.key(Nt.Fn.rt{u2}))):
  Np.name.sym(Lk.Fn.key(Nt.Fn.rt{u2}), Lk.Fn.key(Nt.Fn.rt{u1}), rt.key.ne.lt(u2, u1, h2, h1, hlt))

def fn.eq.rt(f: Nt.Fn, +u: Nat, h: K.Yes(Nt.Fn.is_eq(f, Nt.Fn.rt{u}))) -> {f == Nt.Fn.rt{u} : Nt.Fn}:
  match f h:
    case Nt.Fn.def{_, _, _} hf:
      K.ff({f == Nt.Fn.rt{u} : Nt.Fn}, hf)
    case Nt.Fn.rt{+i} hi:
      Equal.cong(Nat, Nt.Fn, v => Nt.Fn.rt{v}, i, u, K.eq.nat(i, u, hi))

def fun.rt.head(f: Nt.Fun, +rest: List<&2, Nt.Fun>, +u: Nat,
  h: K.Yes(Nt.Fun.are_of(Con{f, rest}, Nt.Home.rt{}, u))) ->
  K.P2({Fun.fn(f) == Nt.Fn.rt{u} : Nt.Fn}, K.Yes(Te2.are_of.rt(rest, u))):
  match f h:
    case Nt.Fun{+g, _, _} +h0:
      (fn.eq.rt(g, u, K.and.l(Nt.Fn.is_eq(g, Nt.Fn.rt{u}), Te2.are_of.rt(rest, u), h0)),
       K.and.r(Nt.Fn.is_eq(g, Nt.Fn.rt{u}), Te2.are_of.rt(rest, u), h0))

def body.key_absent.con(b: Cd.Body, +rest: List<&2, Cd.Body>, +k: List<&2, Word(8n)>, +f0: Nt.Fn,
  ef: {Body.fn(b) == f0 : Nt.Fn},
  hne: K.No(Sd.Name.is_eq(k, Lk.Fn.key(f0))),
  hrest: Nu.KeyAbsent(rest, k)) -> Nu.KeyAbsent(Con{b, rest}, k):
  match b ef:
    case Cd.Body{+f, _, _, _} ef0:
      ((%Equal.sym(Nt.Fn, f, f0, ef0) : K.No(Sd.Name.is_eq(k, Lk.Fn.key(_))); hne), hrest)

def body.distinct.con(b: Cd.Body, +rest: List<&2, Cd.Body>, +f0: Nt.Fn,
  ef: {Body.fn(b) == f0 : Nt.Fn},
  habs: Nu.KeyAbsent(rest, Lk.Fn.key(f0)),
  hrest: Nu.DistinctKeys(rest)) -> Nu.DistinctKeys(Con{b, rest}):
  match b ef:
    case Cd.Body{+f, _, _, _} ef0:
      ((%Equal.sym(Nt.Fn, f, f0, ef0) : Nu.KeyAbsent(rest, Lk.Fn.key(_)); habs), hrest)

def funs.absent.lt(fs: List<&2, Nt.Fun>, +u0: Nat, +u: Nat, +b_st: Cd.Body,
  +hof: K.Yes(Nt.Fun.are_of(fs, Nt.Home.rt{}, u0)),
  +hle: K.Yes(Nat.is_le(Nat.add(u0, List.length(&2, Nt.Fun, fs)), 127n)),
  +est: {Body.fn(b_st) == Nt.Fn.rt{127n} : Nt.Fn},
  +hlt: K.Yes(Nat.is_lt(u, u0)),
  +hu0_le: K.Yes(Nat.is_le(u0, 127n))) ->
  Nu.KeyAbsent(Ls.Funs.bodies(fs, [b_st]), Lk.Fn.key(Nt.Fn.rt{u})):
  match fs hof hle:
    case Nil{} _ _:
      +hlt127 : K.Yes(Nat.is_lt(u, 127n)) = K.lt.le.lt(u, u0, 127n, hlt, hu0_le)
      +hfit_u : K.Yes(N.fits(24n, u)) = N.fits.le(24n, u, 127n, K.lt.weak(u, 127n, hlt127), {==})
      body.key_absent.con(b_st, fs, Lk.Fn.key(Nt.Fn.rt{u}), Nt.Fn.rt{127n}, est,
        rt.key.ne.lt(u, 127n, hfit_u, {==}, hlt127), Unit{})
    case Con{+f, +rest} +h0 +hl0:
      +hh = fun.rt.head(f, rest, u0, h0)
      +ef = K.p2.fst({Fun.fn(f) == Nt.Fn.rt{u0} : Nt.Fn}, K.Yes(Te2.are_of.rt(rest, u0)), hh)
      +hr = K.p2.snd({Fun.fn(f) == Nt.Fn.rt{u0} : Nt.Fn}, K.Yes(Te2.are_of.rt(rest, u0)), hh)
      +hfit_u0 : K.Yes(N.fits(24n, u0)) = N.fits.le(24n, u0, 127n, hu0_le, {==})
      +hfit_u : K.Yes(N.fits(24n, u)) = N.fits.le(24n, u, 127n, K.le.trans(u, u0, 127n, K.lt.weak(u, u0, hlt), hu0_le), {==})
      +hle1 : K.Yes(Nat.is_le(Nat.add(1n+u0, List.length(&2, Nt.Fun, rest)), 127n)) =
        (%K.add.succ(u0, List.length(&2, Nt.Fun, rest)) : K.Yes(Nat.is_le(_, 127n)); hl0)
      +hu1_le : K.Yes(Nat.is_le(1n+u0, 127n)) =
        K.le.trans(1n+u0, Nat.add(1n+u0, List.length(&2, Nt.Fun, rest)), 127n, K.le.add(1n+u0, List.length(&2, Nt.Fun, rest)), hle1)
      body.key_absent.con(Cd.Fun.body(f), Ls.Funs.bodies(rest, [b_st]), Lk.Fn.key(Nt.Fn.rt{u}), Nt.Fn.rt{u0},
        (%ef : {Body.fn(Cd.Fun.body(f)) == _ : Nt.Fn}; fun.body.fn(f)),
        rt.key.ne.lt(u, u0, hfit_u, hfit_u0, hlt),
        funs.absent.lt(rest, 1n+u0, u, b_st, hr, hle1, est, K.lt.succ(u, u0, hlt), hu1_le))

def funs.absent.gt(fs: List<&2, Nt.Fun>, +u0: Nat, +u: Nat, +b_st: Cd.Body,
  +hof: K.Yes(Nt.Fun.are_of(fs, Nt.Home.rt{}, u0)),
  +hle: K.Yes(Nat.is_le(Nat.add(u0, List.length(&2, Nt.Fun, fs)), 127n)),
  +est: {Body.fn(b_st) == Nt.Fn.rt{127n} : Nt.Fn},
  +hfit_u: K.Yes(N.fits(24n, u)),
  +hgt: K.Yes(Nat.is_lt(127n, u))) ->
  Nu.KeyAbsent(Ls.Funs.bodies(fs, [b_st]), Lk.Fn.key(Nt.Fn.rt{u})):
  match fs hof hle:
    case Nil{} _ _:
      body.key_absent.con(b_st, fs, Lk.Fn.key(Nt.Fn.rt{u}), Nt.Fn.rt{127n}, est,
        rt.key.ne.gt(u, 127n, hfit_u, {==}, hgt), Unit{})
    case Con{+f, +rest} +h0 +hl0:
      +hh = fun.rt.head(f, rest, u0, h0)
      +ef = K.p2.fst({Fun.fn(f) == Nt.Fn.rt{u0} : Nt.Fn}, K.Yes(Te2.are_of.rt(rest, u0)), hh)
      +hr = K.p2.snd({Fun.fn(f) == Nt.Fn.rt{u0} : Nt.Fn}, K.Yes(Te2.are_of.rt(rest, u0)), hh)
      +hle1 : K.Yes(Nat.is_le(Nat.add(1n+u0, List.length(&2, Nt.Fun, rest)), 127n)) =
        (%K.add.succ(u0, List.length(&2, Nt.Fun, rest)) : K.Yes(Nat.is_le(_, 127n)); hl0)
      +hu0_lt127 : K.Yes(Nat.is_lt(u0, 127n)) =
        K.le.lt(u0, 127n, K.le.trans(1n+u0, Nat.add(1n+u0, List.length(&2, Nt.Fun, rest)), 127n, K.le.add(1n+u0, List.length(&2, Nt.Fun, rest)), hle1))
      +hfit_u0 : K.Yes(N.fits(24n, u0)) = N.fits.le(24n, u0, 127n, K.lt.weak(u0, 127n, hu0_lt127), {==})
      +hu0_lt_u : K.Yes(Nat.is_lt(u0, u)) = K.lt.le.lt(u0, 127n, u, hu0_lt127, K.lt.weak(127n, u, hgt))
      body.key_absent.con(Cd.Fun.body(f), Ls.Funs.bodies(rest, [b_st]), Lk.Fn.key(Nt.Fn.rt{u}), Nt.Fn.rt{u0},
        (%ef : {Body.fn(Cd.Fun.body(f)) == _ : Nt.Fn}; fun.body.fn(f)),
        rt.key.ne.gt(u, u0, hfit_u, hfit_u0, hu0_lt_u),
        funs.absent.gt(rest, 1n+u0, u, b_st, hr, hle1, est, hfit_u, hgt))

def funs.distinct.go(fs: List<&2, Nt.Fun>, +u0: Nat, +b_st: Cd.Body,
  +hof: K.Yes(Nt.Fun.are_of(fs, Nt.Home.rt{}, u0)),
  +hle: K.Yes(Nat.is_le(Nat.add(u0, List.length(&2, Nt.Fun, fs)), 127n)),
  +est: {Body.fn(b_st) == Nt.Fn.rt{127n} : Nt.Fn}) ->
  Nu.DistinctKeys(Ls.Funs.bodies(fs, [b_st])):
  match fs hof hle:
    case Nil{} _ _:
      {\{Cd.Body: _ => _ => _ => _ => (Unit{}, Unit{}); \{}} : @b2: Cd.Body -> Nu.DistinctKeys([b2])}(b_st)
    case Con{+f, +rest} +h0 +hl0:
      +hh = fun.rt.head(f, rest, u0, h0)
      +ef = K.p2.fst({Fun.fn(f) == Nt.Fn.rt{u0} : Nt.Fn}, K.Yes(Te2.are_of.rt(rest, u0)), hh)
      +hr = K.p2.snd({Fun.fn(f) == Nt.Fn.rt{u0} : Nt.Fn}, K.Yes(Te2.are_of.rt(rest, u0)), hh)
      +hle1 : K.Yes(Nat.is_le(Nat.add(1n+u0, List.length(&2, Nt.Fun, rest)), 127n)) =
        (%K.add.succ(u0, List.length(&2, Nt.Fun, rest)) : K.Yes(Nat.is_le(_, 127n)); hl0)
      +hu1_le : K.Yes(Nat.is_le(1n+u0, 127n)) =
        K.le.trans(1n+u0, Nat.add(1n+u0, List.length(&2, Nt.Fun, rest)), 127n, K.le.add(1n+u0, List.length(&2, Nt.Fun, rest)), hle1)
      body.distinct.con(Cd.Fun.body(f), Ls.Funs.bodies(rest, [b_st]), Nt.Fn.rt{u0},
        (%ef : {Body.fn(Cd.Fun.body(f)) == _ : Nt.Fn}; fun.body.fn(f)),
        funs.absent.lt(rest, 1n+u0, u0, b_st, hr, hle1, est, K.lt.refl(u0), hu1_le),
        funs.distinct.go(rest, 1n+u0, b_st, hr, hle1, est))

def with.adr(+w: Nt.Wd, h: K.Yes(Wd.is_adr(w)), -P: Type,
  k: @r: Nat -> {w == Nt.Wd.adr{r} : Nt.Wd} -> P) -> P:
  {\{Tuple: r2 => e => k(r2, e); \{}} : @s2: Sigma<&2, &2, Nat, r3 => {w == Nt.Wd.adr{r3} : Nt.Wd}> -> P}(wd.adr.of(w, h))

def status.code.regs(xs: List<&2, Nt.Wd>, +lim: U32, +rs: List<&2, Nt.Fun>, +none: Bool,
  +h: K.Yes(Regs.ok(xs)), elim: {lim == Lk.Code.limit() : U32},
  hr_top: K.Yes(Nat.is_le(Te2.top.bodies(rs), 328n)),
  +hr_len: K.Yes(Nat.is_le(Rln.Bodies.len(Ls.Funs.bodies(rs, Nil{})), 50000n)),
  +hr_lab: K.Yes(Nat.is_le(Rl.Bodies.labs(Ls.Funs.bodies(rs, Nil{})), 2000n)),
  +hr_of: K.Yes(Nt.Fun.are_of(rs, Nt.Home.rt{}, 0n)),
  +hr_cnt: {List.length(&2, Nt.Fun, rs) == 127n : Nat},
  +hr_ok: K.Yes(Rto.FunsRtOkAt(128n, rs))) ->
  Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with(xs,
    bodies.bodies(rs, none),
    Sb.Locals.few(), lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>:
  match xs:
    case Nil{}:
      K.ff(Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with(xs, Sb.Funs.bodies(rs, Sb.Funs.bodies([Ss.Fun.rt(none)], xs)), Sb.Locals.few(), lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>, h)
    case Con{w0, Nil{}}:
      K.ff(Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with([w0], bodies.bodies(rs, none), Sb.Locals.few(), lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>, h)
    case Con{w0, Con{w1, Nil{}}}:
      K.ff(Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with([w0, w1], bodies.bodies(rs, none), Sb.Locals.few(), lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>, h)
    case Con{w0, Con{w1, Con{w2, Nil{}}}}:
      K.ff(Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with([w0, w1, w2], bodies.bodies(rs, none), Sb.Locals.few(), lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>, h)
    case Con{w0, Con{w1, Con{w2, Con{w3, Nil{}}}}}:
      K.ff(Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with([w0, w1, w2, w3], bodies.bodies(rs, none), Sb.Locals.few(), lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>, h)
    case Con{w0, Con{w1, Con{w2, Con{w3, Con{w4, Nil{}}}}}}:
      K.ff(Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with([w0, w1, w2, w3, w4], bodies.bodies(rs, none), Sb.Locals.few(), lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>, h)
    case Con{w0, Con{w1, Con{w2, Con{w3, Con{w4, Con{w5, Nil{}}}}}}}:
      K.ff(Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with([w0, w1, w2, w3, w4, w5], bodies.bodies(rs, none), Sb.Locals.few(), lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>, h)
    case Con{w0, Con{w1, Con{w2, Con{w3, Con{w4, Con{w5, Con{w6, Nil{}}}}}}}}:
      K.ff(Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with([w0, w1, w2, w3, w4, w5, w6], bodies.bodies(rs, none), Sb.Locals.few(), lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>, h)
    case Con{+w0, Con{+w1, Con{+w2, Con{+w3, Con{+w4, Con{+w5, Con{+w6, Con{+w7, Nil{}}}}}}}}}:
      +t13 = out.body.fn(Lk.Turn.out(), Lk.Fn.turn(), 0n)
      +t12 = bodies.bodies(rs, none)
      -t11 = and.is_adr(w4, w5, w6, w7)
      +t10 = fun.body.fn(Status.start(none))
      +t8 = Sb.Locals.few()
      -t6 = Bool.and(Wd.is_adr(w6), Wd.is_nil(w7))
      +t4 = Te2.body.out()
      +t3 = Cd.Fun.body(Status.start(none))
      -t2 = Bool.and(Wd.is_adr(w3), t11)
      -t9 = Bool.and(Wd.is_adr(w2), t2)
      +p1 = K.and.r(Wd.is_adr(w0), Bool.and(Wd.is_adr(w1), t9), h)
      +p2 = K.and.r(Wd.is_adr(w1), t9, p1)
      +p3 = K.and.r(Wd.is_adr(w2), t2, p2)
      +p4 = K.and.r(Wd.is_adr(w3), t11, p3)
      +p5 = K.and.r(Wd.is_adr(w4), Bool.and(Wd.is_adr(w5), t6), p4)
      +p6 = K.and.r(Wd.is_adr(w5), t6, p5)
      +bs = t12
      Goal = Sigma<&2, &2, List<&2, U32>, ws3 => {Lk.Program.code.with([w0, w1, w2, w3, w4, w5, w6, w7], bs, t8, lim) == Some{ws3} : Maybe<&2, List<&2, U32>>}>
      with.adr(w0, K.and.l(Wd.is_adr(w0), Bool.and(Wd.is_adr(w1), t9), h), Goal, +r0 => e0 => with.adr(w1, K.and.l(Wd.is_adr(w1), t9, p1), Goal, +r1 => e1 => with.adr(w2, K.and.l(Wd.is_adr(w2), t2, p2), Goal, +r2 => e2 => with.adr(w3, K.and.l(Wd.is_adr(w3), t11, p3), Goal, +r3 => e3 => with.adr(w4, K.and.l(Wd.is_adr(w4), Bool.and(Wd.is_adr(w5), t6), p4), Goal, +r4 => e4 => with.adr(w5, K.and.l(Wd.is_adr(w5), t6, p5), Goal, +r5 => e5 => with.adr(w6, K.and.l(Wd.is_adr(w6), Wd.is_nil(w7), p6), Goal, +r6 => e6 => (+t7 = Regs8(r0, r1, r2, r3, r4, r5, r6); (%Equal.sym(List<&2, Nt.Wd>, [w0, w1, w2, w3, w4, w5, w6, w7], t7, con.eq(Nt.Wd, w0, Nt.Wd.adr{r0}, [w1, w2, w3, w4, w5, w6, w7], [Nt.Wd.adr{r1}, Nt.Wd.adr{r2}, Nt.Wd.adr{r3}, Nt.Wd.adr{r4}, Nt.Wd.adr{r5}, Nt.Wd.adr{r6}, Nt.Wd.nil{}], e0, con.eq(Nt.Wd, w1, Nt.Wd.adr{r1}, [w2, w3, w4, w5, w6, w7], [Nt.Wd.adr{r2}, Nt.Wd.adr{r3}, Nt.Wd.adr{r4}, Nt.Wd.adr{r5}, Nt.Wd.adr{r6}, Nt.Wd.nil{}], e1, con.eq(Nt.Wd, w2, Nt.Wd.adr{r2}, [w3, w4, w5, w6, w7], [Nt.Wd.adr{r3}, Nt.Wd.adr{r4}, Nt.Wd.adr{r5}, Nt.Wd.adr{r6}, Nt.Wd.nil{}], e2, con.eq(Nt.Wd, w3, Nt.Wd.adr{r3}, [w4, w5, w6, w7], [Nt.Wd.adr{r4}, Nt.Wd.adr{r5}, Nt.Wd.adr{r6}, Nt.Wd.nil{}], e3, con.eq(Nt.Wd, w4, Nt.Wd.adr{r4}, [w5, w6, w7], [Nt.Wd.adr{r5}, Nt.Wd.adr{r6}, Nt.Wd.nil{}], e4, con.eq(Nt.Wd, w5, Nt.Wd.adr{r5}, [w6, w7], [Nt.Wd.adr{r6}, Nt.Wd.nil{}], e5, con.eq(Nt.Wd, w6, Nt.Wd.adr{r6}, [w7], [Nt.Wd.nil{}], e6, con.eq(Nt.Wd, w7, Nt.Wd.nil{}, Nil{}, Nil{}, wd.nil.of(w7, K.and.r(Wd.is_adr(w6), Wd.is_nil(w7), p6)), {==}))))))))) : Sigma<&2, &2, List<&2, U32>, ws3 => {Lk.Program.code.with(_, bs, t8, lim) == Some{ws3} : Maybe<&2, List<&2, U32>>}>; %Equal.sym(U32, lim, Lk.Code.limit(), elim) : Sigma<&2, &2, List<&2, U32>, ws3 => {Lk.Program.code.with(t7, bs, t8, _) == Some{ws3} : Maybe<&2, List<&2, U32>>}>; (%Equal.sym(List<&2, Cd.Body>, t12, Ls.Funs.bodies(rs, [t3]), (%Equal.sym(List<&2, Cd.Body>, Ls.Funs.bodies(rs, [t3]), Sb.Funs.bodies(rs, [t3]), funs.bodies.same(rs, [t3])) : {t12 == _ : List<&2, Cd.Body>}; Equal.cong(List<&2, Cd.Body>, List<&2, Cd.Body>, r => Sb.Funs.bodies(rs, r), Sb.Funs.bodies([Ss.Fun.rt(none)], Nil{}), [t3], {==}))) : Sigma<&2, &2, List<&2, U32>, ws2 => {Lk.Program.code.with(t7, _, t8, Lk.Code.limit()) == Some{ws2} : Maybe<&2, List<&2, U32>>}>; (+regs = t7; +b_st = t3; +bs4 = Ls.Funs.bodies(rs, [b_st]); +p22 = Lk.Frames.pages(Te2.from_nat.of2(bs4)); +t1 = Cd.Out.body(Lk.Boot.out.of(regs, p22), Lk.Fn.boot(), 0n); program.code.gen(regs, bs4, t8, Lk.Code.limit(), (+bs_rt = Ls.Funs.bodies(rs, Nil{}); +bs_st : List<&2, Cd.Body> = [t3]; +t5 = Ls.Funs.bodies(rs, bs_st); +etop : {Lk.Bodies.top(t5, 8n) == Lk.Bodies.top(bs_st, Lk.Bodies.top(bs_rt, 8n)) : Nat} = Equal.trans(Nat, Lk.Bodies.top(t5, 8n), Lk.Bodies.top(Te.append.of2(bs_rt, bs_st), 8n), Lk.Bodies.top(bs_st, Lk.Bodies.top(bs_rt, 8n)), (%funs.bodies.app(rs, bs_st) : {Lk.Bodies.top(t5, 8n) == Lk.Bodies.top(_, 8n) : Nat}; {==}), bodies.top.app(bs_rt, bs_st, 8n)); +hle328 : K.Yes(Nat.is_le(Lk.Bodies.top(t5, 8n), 328n)) = (%Equal.sym(Nat, Lk.Bodies.top(t5, 8n), Lk.Bodies.top(bs_st, Lk.Bodies.top(bs_rt, 8n)), etop) : K.Yes(Nat.is_le(_, 328n)); bodies.top.bound(bs_st, Lk.Bodies.top(bs_rt, 8n), 328n, By.bool(none, none2 => K.Yes(Nat.is_le(Lk.Bodies.top([Cd.Fun.body(Status.start(none2))], 0n), 328n)), {==}, {==}), bodies.top.bound(bs_rt, 8n, 328n, hr_top, {==}))); K.le.trans(Lk.Bodies.top(t5, 8n), 328n, U32.to_nat(t8), hle328, (%{(%Equal.sym(U32, U32.from_nat(328n), U32{N.from(32n, 328n)}, N.u32.from(328n)) : {U32.to_nat(_) == 328n : Nat}; N.fits.eq(32n, 328n, {==})) : {U32.to_nat(U32.from_nat(328n)) == 328n : Nat}} : K.Yes(Nat.is_le(_, U32.to_nat(t8))); Q.le.nat(U32.from_nat(328n), t8, {==})))), (+bs_rt2 = Ls.Funs.bodies(rs, Nil{}); +bs_st2 : List<&2, Cd.Body> = [t3]; +bs2 = Ls.Funs.bodies(rs, bs_st2); +all : List<&2, Cd.Body> = Con{t1, Con{t4, bs2}}; +ebs : {Rl.Bodies.labs(bs2) == Rl.Bodies.labs(bs_rt2) : Nat} = Equal.trans(Nat, Rl.Bodies.labs(bs2), Rl.Bodies.labs(Te.append.of2(bs_rt2, bs_st2)), Rl.Bodies.labs(bs_rt2), (%funs.bodies.app(rs, bs_st2) : {Rl.Bodies.labs(bs2) == Rl.Bodies.labs(_) : Nat}; {==}), Equal.trans(Nat, Rl.Bodies.labs(Te.append.of2(bs_rt2, bs_st2)), Nat.add(Rl.Bodies.labs(bs_rt2), Rl.Bodies.labs(bs_st2)), Rl.Bodies.labs(bs_rt2), bodies.labs.app(bs_rt2, bs_st2), (%Equal.sym(Nat, Rl.Bodies.labs(bs_st2), 0n, By.bool(none, none22 => {Rl.Bodies.labs([Cd.Fun.body(Status.start(none22))]) == 0n : Nat}, {==}, {==})) : {Nat.add(Rl.Bodies.labs(bs_rt2), _) == Rl.Bodies.labs(bs_rt2) : Nat}; K.add.zero(Rl.Bodies.labs(bs_rt2))))); +eall : {Rl.Bodies.labs(all) == Rl.Bodies.labs(bs_rt2) : Nat} = Equal.trans(Nat, Rl.Bodies.labs(all), Nat.add(Rl.Body.labs(t1), Rl.Bodies.labs(Con{t4, bs2})), Rl.Bodies.labs(bs_rt2), Rl.bodies.labs.con(t1, Con{t4, bs2}), (%Equal.sym(Nat, Rl.Body.labs(t1), 0n, boot.labs.if(U32.is_lt(1, p22), r0, r1, r2, r3, r4, r5, r6, U32.sub(p22, 1), p22)) : {Nat.add(_, Rl.Bodies.labs(Con{t4, bs2})) == Rl.Bodies.labs(bs_rt2) : Nat}; Equal.trans(Nat, Rl.Bodies.labs(Con{t4, bs2}), Nat.add(Rl.Body.labs(t4), Rl.Bodies.labs(bs2)), Rl.Bodies.labs(bs_rt2), Rl.bodies.labs.con(t4, bs2), (%Equal.sym(Nat, Rl.Body.labs(t4), 0n, turn.labs.eq()) : {Nat.add(_, Rl.Bodies.labs(bs2)) == Rl.Bodies.labs(bs_rt2) : Nat}; ebs)))); +hle : K.Yes(Nat.is_le(Nat.add(Labels.len(Lk.Labels.new()), Rl.Bodies.labs(all)), 2066n)) = (%Equal.sym(Nat, Rl.Bodies.labs(all), Rl.Bodies.labs(bs_rt2), eall) : K.Yes(Nat.is_le(Nat.add(66n, _), 2066n)); K.le.mono(66n, Rl.Bodies.labs(bs_rt2), 2000n, hr_lab)); {\{Lk.Labels: _ => +n => h8 => Nu.nat.lt.u32(n, 16777216, K.le.lt(U32.to_nat(n), U32.to_nat(16777216), K.le.trans(1n+U32.to_nat(n), 1n+2066n, U32.to_nat(16777216), h8, K.lt.le(2066n, U32.to_nat(16777216), lt.cap.lab())))); \{}} : @ls2: Lk.Labels -> @hle2: K.Yes(Nat.is_le(Labels.len(ls2), 2066n)) -> K.Yes(Lk.Labels.fit(ls2))}(Te.of.new(all), labels.of.count(all, Lk.Labels.new(), 2066n, 16777216, lt.cap.lab(), hle))), (+bs3 = Ls.Funs.bodies(rs, [b_st]); +hle3 : K.Yes(Nat.is_le(Nat.add(0n, List.length(&2, Nt.Fun, rs)), 127n)) = (%Equal.sym(Nat, List.length(&2, Nt.Fun, rs), 127n, hr_cnt) : K.Yes(Nat.is_le(_, 127n)); {==}); +hdk_bs = funs.distinct.go(rs, 0n, b_st, hr_of, hle3, t10); +hab_turn = funs.absent.gt(rs, 0n, 4001n, b_st, hr_of, hle3, t10, {==}, {==}); +hab_boot = funs.absent.gt(rs, 0n, 4000n, b_st, hr_of, hle3, t10, {==}, {==}); +hdk_turn = body.distinct.con(t4, bs3, Lk.Fn.turn(), t13, hab_turn, hdk_bs); +hdk_all = body.distinct.con(t1, Con{t4, bs3}, Lk.Fn.boot(), out.body.fn(Lk.Boot.out.of(regs, p22), Lk.Fn.boot(), 0n), body.key_absent.con(t4, bs3, Lk.Fn.key(Lk.Fn.boot()), Lk.Fn.turn(), t13, {==}, hab_boot), hdk_turn); Po.keys.to.places.distinct(Con{t1, Con{t4, bs3}}, hdk_all)), (+bs_rt = Ls.Funs.bodies(rs, Nil{}); +bs_st : List<&2, Cd.Body> = [Cd.Fun.body(Status.start(none))]; -t12 = Nat.add(Bodies.len(bs_rt), Bodies.len(bs_st)); +bs = Ls.Funs.bodies(rs, bs_st); +hrt : K.Yes(Nat.is_le(Bodies.len(bs_rt), 50000n)) = (%Equal.sym(Nat, Bodies.len(bs_rt), Rln.Bodies.len(bs_rt), bodies.len.rln(bs_rt)) : K.Yes(Nat.is_le(_, 50000n)); hr_len); +ebs : {Bodies.len(bs) == t12 : Nat} = %bodies.len.app(bs_rt, bs_st) : {Bodies.len(bs) == _ : Nat}; %funs.bodies.app(rs, bs_st) : {Bodies.len(bs) == Bodies.len(_) : Nat}; {==}; +hbs : K.Yes(Nat.is_le(Bodies.len(bs), Nat.add(50000n, 20n))) = (%Equal.sym(Nat, Bodies.len(bs), t12, ebs) : K.Yes(Nat.is_le(_, Nat.add(50000n, 20n))); L.le.sum(Bodies.len(bs_rt), 50000n, Bodies.len(bs_st), 20n, hrt, By.bool(none, none2 => K.Yes(Nat.is_le(Bodies.len([Cd.Fun.body(Status.start(none2))]), 20n)), {==}, {==}))); +eall : {Bodies.len(Con{t1, Con{t4, bs}}) == Nat.add(Rln.Body.len(t1), Nat.add(Rln.Body.len(t4), Bodies.len(bs))) : Nat} = %bodies.len.con(t4, bs) : {Bodies.len(Con{t1, Con{t4, bs}}) == Nat.add(Rln.Body.len(t1), _) : Nat}; bodies.len.con(t1, Con{t4, bs}); +hle : K.Yes(Nat.is_le(Nat.add(Bodies.len(Con{t1, Con{t4, bs}}), 5n), add.of2())) = (%Equal.sym(Nat, Bodies.len(Con{t1, Con{t4, bs}}), Nat.add(Rln.Body.len(t1), Nat.add(Rln.Body.len(t4), Bodies.len(bs))), eall) : K.Yes(Nat.is_le(Nat.add(_, 5n), add.of2())); L.le.sum(Nat.add(Rln.Body.len(t1), Nat.add(Rln.Body.len(t4), Bodies.len(bs))), Nat.add(500n, Nat.add(500n, Nat.add(50000n, 20n))), 5n, 5n, L.le.sum(Rln.Body.len(t1), 500n, Nat.add(Rln.Body.len(t4), Bodies.len(bs)), Nat.add(500n, Nat.add(50000n, 20n)), boot.len.if(U32.is_lt(1, p22), r0, r1, r2, r3, r4, r5, r6, U32.sub(p22, 1), p22), L.le.sum(Rln.Body.len(t4), 500n, Bodies.len(bs), Nat.add(50000n, 20n), turn.len.le(), hbs)), {==})); K.le.trans(Nat.add(Bodies.len(Con{t1, Con{t4, bs}}), 5n), add.of2(), U32.to_nat(Lk.Code.limit()), hle, K.le.trans(add.of2(), U32.to_nat(65536), U32.to_nat(Lk.Code.limit()), (%Equal.sym(Nat, U32.to_nat(65536), 65536n, K.most.number()) : K.Yes(Nat.is_le(add.of2(), _)); {==}), Q.le.nat(65536, Lk.Code.limit(), {==}))))))))))))))))
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, _}}}}}}}}}:
      K.ff(Sigma<&2, &2, List<&2, U32>, ws => {Lk.Program.code.with(xs, bodies.bodies(rs, none), Sb.Locals.few(), lim) == Some{ws} : Maybe<&2, List<&2, U32>>}>, h)

def box.regs.ok(b: Lk.Box) -> K.Yes(Regs.ok(Lk.Box.regs(b))):
  match b:
    case Lk.Box{}:
      {==}

def box.lim.eq(b: Lk.Box) -> {Lk.Box.limit(b) == Lk.Code.limit() : U32}:
  match b:
    case Lk.Box{}:
      {==}

def program.code.box.def(+b: Lk.Box, +bs: List<&2, Cd.Body>, +most: U32) ->
  {Lk.Program.code.box(b, bs, most) == Lk.Program.code.with(Lk.Box.regs(b), bs, most, Lk.Box.limit(b)) : Maybe<&2, List<&2, U32>>}:
  match b:
    case Lk.Box{}:
      {==}

def status.bytes.eq(+none: Bool) ->
  {Ls.Source.bytes(Ss.Status.source(none), Sb.Locals.few()) == Some{Sb.Status.bytes.of(Lk.Box{}, Rt.Runtime.funs(), Ss.Status.word(none))} : Maybe<&2, List<&2, Word(8n)>>}:
  -t3 = Sb.Status.bytes.of(Lk.Box{}, Rt.Runtime.funs(), Ss.Status.word(none))
  +t2 = Sb.Locals.few()
  +t1: Rp.Source = Rp.Source{Rt.Runtime.funs(), [Ss.Fun.rt(none)], Nil{}}
  %Se.source.same(t1, Ss.Status.source(none), ({==}, ({==}, {==}))) : {Ls.Source.bytes(_, t2) == Some{t3} : Maybe<&2, List<&2, Word(8n)>>}
  %Equal.sym(Maybe<&2, List<&2, Word(8n)>>,
    Ls.Source.bytes(t1, t2),
    Ls.Bodies.bytes.of(Lk.Box{}, Ls.Source.bodies(t1), t2),
    {==}) :
    {_ == Some{t3} : Maybe<&2, List<&2, Word(8n)>>}
  (%Equal.sym(List<&2, Nt.Fun>, Rt.Runtime.funs(), Te3.of.main(), Se.runtime.eq()) : {Ls.Bodies.bytes.of(Lk.Box{}, Ls.Source.bodies(Rp.Source{_, [Ss.Fun.rt(none)], Nil{}}), t2) == Some{Sb.Status.bytes.of(Lk.Box{}, _, Ss.Status.word(none))} : Maybe<&2, List<&2, Word(8n)>>}; status.bytes.for(Lk.Box{}, Te3.of.main(), none, (+bs = Sb.Funs.bodies(Te3.of.main(), Sb.Funs.bodies([Ss.Fun.rt(none)], Nil{})); %Equal.sym(Maybe<&2, List<&2, U32>>, Lk.Program.code.box(Lk.Box{}, bs, t2), Lk.Program.code.with(Lk.Box.regs(Lk.Box{}), bs, t2, Lk.Box.limit(Lk.Box{})), program.code.box.def(Lk.Box{}, bs, t2)) : Sigma<&2, &2, List<&2, U32>, ws => {_ == Some{ws} : Maybe<&2, List<&2, U32>>}>; status.code.regs(Lk.Box.regs(Lk.Box{}), Lk.Box.limit(Lk.Box{}), Te3.of.main(), none, box.regs.ok(Lk.Box{}), box.lim.eq(Lk.Box{}), Rto.rt.top.le(Rt.Layout.main()), Rln.rt.len.le(Rt.Layout.main()), Rl.rt.labs.le(Rt.Layout.main()), {==}, {==}, Rto.funs.rt_ok.from(128n, Te3.of.main(), {==})))))

def Spb.program.status(none):
  status.bytes.eq(none)
